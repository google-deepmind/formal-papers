module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.KatokCoverEntropy

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Shapira's Open-Cover Entropy Formula: Rokhlin–Kakutani Painting Infrastructure

This module develops the ergodic Kakutani–Rokhlin skyscraper / return-free base slicing and the
multi-scale painted tower coding machinery (`MeasureTheory.PaintedTowerFamily`) needed for
Shapira's open-cover entropy formula, along with the unconditional Shapira upper bound
(`MeasureTheory.katokOpenCoverUpperEntropy_le_openCoverMeasureEntropy`).

## Main declarations

- `MeasureTheory.katokOpenCoverLowerEntropy`, `MeasureTheory.katokOpenCoverUpperEntropy`:
  lower and upper exponential growth rates of `katokOpenCoverMincard μ f n 𝒰 δ` in `ℝ≥0∞`.
- `MeasureTheory.katokOpenCoverStrictUpperEntropy_le_openCoverMeasureEntropy`,
  `MeasureTheory.katokOpenCoverUpperEntropy_le_openCoverMeasureEntropy`:
  unconditional Shapira upper bound for any ergodic transformation.
- `MeasureTheory.katokUpperScaleEntropy_le_openCoverMeasureEntropy_of_diam_lt`:
  unconditional upper scale-to-cover bound under strict diameter margin (`ε₁ < ε₁'`).
- `MeasureTheory.PaintedTowerFamily`,
  `MeasureTheory.PaintedTowerFamily.exists_finpartition_entropy_le`:
  multi-scale painted Rokhlin tower family and its coding partition entropy bound.
-/

@[expose] public section

open Dynamics ExpGrowth Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section OpenCoverGrowthDefs

variable {X : Type*} [MeasurableSpace X]

/-- Lower exponential growth rate
$\liminf_{n \to \infty} \frac{1}{n} \log \mathcal{N}_\mu^\delta(\mathcal{U}^n)$ in `ℝ≥0∞`. -/
noncomputable def katokOpenCoverLowerEntropy (μ : Measure X) (f : X → X)
    (𝒰 : Set (Set X)) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  (expGrowthInf fun n ↦ (katokOpenCoverMincard μ f n 𝒰 δ : ℝ≥0∞)).toENNReal

/-- Definitional unfolding of `MeasureTheory.katokOpenCoverLowerEntropy`. -/
lemma katokOpenCoverLowerEntropy_def (μ : Measure X) (f : X → X) (𝒰 : Set (Set X)) (δ : ℝ≥0∞) :
    katokOpenCoverLowerEntropy μ f 𝒰 δ =
      (expGrowthInf fun n ↦ (katokOpenCoverMincard μ f n 𝒰 δ : ℝ≥0∞)).toENNReal := rfl

/-- Upper exponential growth rate
$\limsup_{n \to \infty} \frac{1}{n} \log \mathcal{N}_\mu^\delta(\mathcal{U}^n)$ in `ℝ≥0∞`. -/
noncomputable def katokOpenCoverUpperEntropy (μ : Measure X) (f : X → X)
    (𝒰 : Set (Set X)) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  (expGrowthSup fun n ↦ (katokOpenCoverMincard μ f n 𝒰 δ : ℝ≥0∞)).toENNReal

/-- Definitional unfolding of `MeasureTheory.katokOpenCoverUpperEntropy`. -/
lemma katokOpenCoverUpperEntropy_def (μ : Measure X) (f : X → X) (𝒰 : Set (Set X)) (δ : ℝ≥0∞) :
    katokOpenCoverUpperEntropy μ f 𝒰 δ =
      (expGrowthSup fun n ↦ (katokOpenCoverMincard μ f n 𝒰 δ : ℝ≥0∞)).toENNReal := rfl

/-- Lower open-cover growth rate is bounded by upper open-cover growth rate. -/
theorem katokOpenCoverLowerEntropy_le_upper (μ : Measure X) (f : X → X)
    (𝒰 : Set (Set X)) (δ : ℝ≥0∞) :
    katokOpenCoverLowerEntropy μ f 𝒰 δ ≤ katokOpenCoverUpperEntropy μ f 𝒰 δ :=
  EReal.toENNReal_le_toENNReal expGrowthInf_le_expGrowthSup

end OpenCoverGrowthDefs

/-! ### Section 1: Unconditional Shapira Upper Bound and Scale-to-Cover Bound -/

section ShapiraUpper

private lemma exists_subset_preimage_of_mem_dynRef' {X : Type*}
    {P : Finpartition (Set.univ : Set X)} {f : X → X} :
    ∀ {n k : ℕ}, k < n → ∀ {A : Set X}, A ∈ (P.dynamicalRefinement f n).parts →
      ∃ C ∈ P.parts, A ⊆ f^[k] ⁻¹' C
  | 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | _ + 1, k, hk, _, hA => by
      rw [Finpartition.dynamicalRefinement_succ] at hA
      obtain ⟨_, C, _, ⟨hC, _, hB⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hA
      cases k with
      | zero => exact ⟨C, hC, Set.inter_subset_left⟩
      | succ _ =>
        obtain ⟨C', hC', hBC'⟩ :=
          exists_subset_preimage_of_mem_dynRef' (Nat.lt_of_succ_lt_succ hk) hB
        refine ⟨C', hC', Set.inter_subset_right.trans fun x hx ↦ ?_⟩
        rw [Set.mem_preimage, Function.iterate_succ_apply]
        exact hBC' hx

private lemma exists_atom_mem_parts' {X : Type*} (P : Finpartition (Set.univ : Set X)) (x : X) :
    ∃ A ∈ P.parts, x ∈ A := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
  exact ⟨A, hA, hxA⟩

variable {X : Type*} [MeasurableSpace X]

/-- Disjointify a finite measurable cover `𝒰` of `Set.univ` into a `Finpartition Set.univ` with
measurable parts refining `𝒰`. -/
lemma exists_measurable_finpartition_refining {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    ∃ ξ : Finpartition (Set.univ : Set X),
      (∀ C ∈ ξ.parts, MeasurableSet C) ∧ IsCoverRefinement (ξ.parts : Set (Set X)) 𝒰 := by
  classical
  let s : Finset (Set X) := h𝒰_fin.toFinset
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let U : Fin s.card → Set X := fun r ↦ (e r).val
  let D : Fin s.card → Set X := fun r ↦ U r \ ⋃ (j : Fin s.card) (_ : j < r), U j
  have hD_disj : Pairwise (Disjoint on D) := fun r₁ r₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hx₁.1⟩)
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hgt, hx₂.1⟩)
  have hD_univ : (⋃ r : Fin s.card, D r) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨V, hV𝒰, hxV⟩ := Set.mem_sUnion.mp (h𝒰_cov (Set.mem_univ x))
    have hex : ∃ n : ℕ, ∃ hn : n < s.card, x ∈ U ⟨n, hn⟩ :=
      ⟨(e.symm ⟨V, h𝒰_fin.mem_toFinset.mpr hV𝒰⟩).val,
        (e.symm ⟨V, h𝒰_fin.mem_toFinset.mpr hV𝒰⟩).isLt, by simpa [U] using hxV⟩
    refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    exact fun j hj hxj ↦ Nat.not_lt.mpr (Nat.find_min' hex ⟨j.isLt, hxj⟩) hj
  let ξ : Finpartition (Set.univ : Set X) :=
    Finpartition.ofErase (Finset.univ.image D)
      (Finset.supIndep_iff_pairwiseDisjoint.mpr fun u hu v hv huv ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        exact hD_disj fun h ↦ huv (congrArg D h))
      (by rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.sUnion_range, hD_univ])
  refine ⟨ξ, fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hA).2
    exact (h𝒰_meas _ (h𝒰_fin.mem_toFinset.mp (e r).property)).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦
        h𝒰_meas _ (h𝒰_fin.mem_toFinset.mp (e j).property))
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_coe.mp hA)).2
    exact ⟨U r, h𝒰_fin.mem_toFinset.mp (e r).property, Set.sdiff_subset⟩

private lemma eventually_smb_good_atoms' {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hErg : Ergodic f μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {η : ℝ} (hη : 0 < η) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let 𝒢 := (P.dynamicalRefinement f n).parts.filter fun A ↦
        Real.exp (-(n : ℝ) * (dynamicalPartitionEntropy f μ P + η)) ≤ μ.real A
      1 - δ < μ (⋃ A ∈ 𝒢, A) ∧
        (𝒢.card : ℝ) ≤ Real.exp ((n : ℝ) * (dynamicalPartitionEntropy f μ P + η)) := by
  classical
  let h := dynamicalPartitionEntropy f μ P
  have hSMB := hErg.ae_tendsto_infoFun_dynamicalRefinement_div hP
  let Z : Set X := ⋃ (n : ℕ), ⋃ A ∈ (P.dynamicalRefinement f n).parts.filter (fun A ↦ μ A = 0), A
  have hZ0 : μ Z = 0 := measure_iUnion_null fun n ↦
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun _ hA ↦ (Finset.mem_filter.mp hA).2
  let E : ℕ → Set X := fun N ↦
    {x : X | x ∉ Z ∧ ∀ n ≥ N, (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement f n) x ≤ h + η}
  have hE_mono : Monotone E := fun _ _ hmn _ ⟨hxZ, hx⟩ ↦ ⟨hxZ, fun k hk ↦ hx k (hmn.trans hk)⟩
  have hE_union : μ (⋃ N : ℕ, E N) = 1 := by
    rw [← measure_univ (μ := μ)]
    refine measure_congr (Filter.EventuallyEqSet.symm ?_)
    have hnotZ : ∀ᵐ x ∂μ, x ∉ Z := mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hZ0)
    filter_upwards [hSMB, hnotZ] with x hx hxZ
    refine ⟨fun _ ↦ Set.mem_iUnion.mpr ?_, fun _ ↦ Set.mem_univ x⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds (lt_add_of_pos_right h hη)))
    exact ⟨N, hxZ, fun n hn ↦ (hN n hn).le⟩
  have htend : Tendsto (fun N ↦ μ (E N)) atTop (𝓝 1) :=
    hE_union ▸ tendsto_measure_iUnion_atTop hE_mono
  have hlt1 : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ.ne'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (lt_mem_nhds hlt1))
  refine eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
  let 𝒢 := (P.dynamicalRefinement f n).parts.filter fun A ↦
    Real.exp (-(n : ℝ) * (h + η)) ≤ μ.real A
  have hEsub : E N₀ ⊆ ⋃ A ∈ 𝒢, A := by
    intro x ⟨hxZ, hx⟩
    obtain ⟨A, hA, hxA⟩ := exists_atom_mem_parts' (P.dynamicalRefinement f n) x
    refine Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, ?_⟩, hxA⟩
    have hμA_ne : μ A ≠ 0 := fun h0 ↦
      hxZ (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, h0⟩, hxA⟩⟩)
    have hpos : 0 < μ.real A := ENNReal.toReal_pos hμA_ne (measure_ne_top μ A)
    have hinfo := hx n hn0
    rw [infoFun_apply_of_mem μ hA hxA] at hinfo
    have hlog : -Real.log (μ.real A) ≤ (n : ℝ) * (h + η) := by
      have := mul_le_mul_of_nonneg_left hinfo hn_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at this
    calc Real.exp (-(n : ℝ) * (h + η)) ≤ Real.exp (Real.log (μ.real A)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = μ.real A := Real.exp_log hpos
  have hmeas_gt : 1 - δ < μ (⋃ A ∈ 𝒢, A) := lt_of_lt_of_le (hN₀ N₀ le_rfl) (measure_mono hEsub)
  have hcard_le : (𝒢.card : ℝ) ≤ Real.exp ((n : ℝ) * (h + η)) := by
    have hsum_le : ∑ A ∈ 𝒢, μ.real A ≤ 1 := by
      have hdisj : (𝒢 : Set (Set X)).PairwiseDisjoint id := fun A hA B hB hne ↦
        (P.dynamicalRefinement f n).disjoint (Finset.mem_filter.mp hA).1
          (Finset.mem_filter.mp hB).1 hne
      have hmeas : ∀ A ∈ 𝒢, MeasurableSet A := fun A hA ↦
        P.measurableSet_of_mem_dynamicalRefinement hP hErg.measurable n (Finset.mem_filter.mp hA).1
      have hbi := measureReal_biUnion_finset (μ := μ) (f := id) hdisj (fun A hA ↦ hmeas A hA)
      simpa only [id_eq] using hbi.symm.le.trans
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hmul : (𝒢.card : ℝ) * Real.exp (-(n : ℝ) * (h + η)) ≤ 1 := by
      calc (𝒢.card : ℝ) * Real.exp (-(n : ℝ) * (h + η))
          = ∑ _A ∈ 𝒢, Real.exp (-(n : ℝ) * (h + η)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ 𝒢, μ.real A := Finset.sum_le_sum fun A hA ↦ (Finset.mem_filter.mp hA).2
        _ ≤ 1 := hsum_le
    calc (𝒢.card : ℝ) = ((𝒢.card : ℝ) * Real.exp (-(n : ℝ) * (h + η))) *
            Real.exp ((n : ℝ) * (h + η)) := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 1 * Real.exp ((n : ℝ) * (h + η)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * (h + η)) := one_mul _
  exact ⟨hmeas_gt, hcard_le⟩

private lemma expGrowthSup_le_of_eventually_le_exp' {u : ℕ → ℕ∞} {c : ℝ} (hc : 0 ≤ c)
    (hev : ∀ᶠ n : ℕ in atTop, (u n : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * n))) :
    (expGrowthSup fun n ↦ (u n : ℝ≥0∞)).toENNReal ≤ ENNReal.ofReal c := by
  have hle : expGrowthSup (fun n ↦ (u n : ℝ≥0∞)) ≤ (c : EReal) := by
    refine Eventually.expGrowthSup_le ?_
    filter_upwards [hev] with n hn
    calc (u n : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * n)) := hn
      _ = EReal.exp ((c : EReal) * n) := by
        rw [show (c : EReal) * (n : EReal) = ((c * (n : ℝ) : ℝ) : EReal) by norm_cast,
          EReal.exp_coe]
  calc (expGrowthSup fun n ↦ (u n : ℝ≥0∞)).toENNReal
      ≤ ((c : EReal)).toENNReal := EReal.toENNReal_le_toENNReal hle
    _ = ENNReal.ofReal c := by
        rw [show (c : EReal) = ((ENNReal.ofReal c : ℝ≥0∞) : EReal) by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hc], EReal.toENNReal_coe]

/-- Strict-threshold version of the unconditional Shapira upper bound: for any ergodic probability
system `(f, μ)`, any finite measurable cover `𝒰` of `Set.univ`, and any `δ > 0`,
$\limsup_{n \to \infty} \frac{1}{n} \log \mathcal{N}_\mu^{\delta,\mathrm{strict}}(\mathcal{U}^n)
\le h_\mu(f, \mathcal{U})$. -/
theorem katokOpenCoverStrictUpperEntropy_le_openCoverMeasureEntropy
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    (expGrowthSup fun n ↦ (katokOpenCoverMincardStrict μ f n 𝒰 δ : ℝ≥0∞)).toENNReal ≤
      ENNReal.ofReal (openCoverMeasureEntropy f μ 𝒰) := by
  classical
  have hpart : ∀ ξ : Finpartition (Set.univ : Set X),
      (∀ C ∈ ξ.parts, MeasurableSet C) → IsCoverRefinement (ξ.parts : Set (Set X)) 𝒰 →
      (expGrowthSup fun n ↦ (katokOpenCoverMincardStrict μ f n 𝒰 δ : ℝ≥0∞)).toENNReal ≤
        ENNReal.ofReal (dynamicalPartitionEntropy f μ ξ) := by
    intro ξ hξ href
    let h := dynamicalPartitionEntropy f μ ξ
    have hh_nn : 0 ≤ h := dynamicalPartitionEntropy_nonneg f ξ
    choose Uof hUof hCsub using fun (C : ξ.parts) ↦ href C.val (Finset.mem_coe.mpr C.property)
    refine ENNReal.le_of_forall_pos_le_add fun η_nn hη_pos _ ↦ ?_
    let η : ℝ := (η_nn : ℝ)
    have hη : 0 < η := NNReal.coe_pos.mpr hη_pos
    have hgoal : (expGrowthSup fun n ↦
        (katokOpenCoverMincardStrict μ f n 𝒰 δ : ℝ≥0∞)).toENNReal ≤ ENNReal.ofReal (h + η) := by
      refine expGrowthSup_le_of_eventually_le_exp' (by linarith) ?_
      filter_upwards [eventually_smb_good_atoms' hErg hξ hη hδ, eventually_ge_atTop 1]
        with n ⟨hcov, hcard⟩ hn1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1)
      let 𝒢 := (ξ.dynamicalRefinement f (m + 1)).parts.filter fun A ↦
        Real.exp (-((m + 1 : ℕ) : ℝ) * (h + η)) ≤ μ.real A
      have hA_it : ∀ A ∈ 𝒢, ∀ k : Fin (m + 1), ∃ C : ξ.parts, A ⊆ f^[k.val] ⁻¹' C.val :=
          fun A hA k ↦
        let ⟨C, hC, hAC⟩ := exists_subset_preimage_of_mem_dynRef' k.isLt (Finset.mem_filter.mp hA).1
        ⟨⟨C, hC⟩, hAC⟩
      choose Cfn hCfn using fun (A : {A // A ∈ 𝒢}) (k : Fin (m + 1)) ↦ hA_it A.val A.property k
      let Φ : {A // A ∈ 𝒢} → Set X := fun A ↦ ⋂ k : Fin (m + 1), f^[k.val] ⁻¹' Uof (Cfn A k)
      let ℋ : Finset (Set X) := 𝒢.attach.image Φ
      have hℋsub : (ℋ : Set (Set X)) ⊆ dynSetCover f 𝒰 (m + 1) := by
        intro E hE
        obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
        exact mem_dynSetCover_succ_iff.mpr ⟨fun k ↦ Uof (Cfn A k), fun k ↦ hUof _, rfl⟩
      have hunion : (⋃ A ∈ 𝒢, A) ⊆ ⋃ E ∈ ℋ, E := by
        intro x hx
        obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp hx
        refine Set.mem_iUnion₂.mpr ⟨Φ ⟨A, hA⟩,
          Finset.mem_image_of_mem Φ (Finset.mem_attach _ _), Set.mem_iInter.mpr fun k ↦ ?_⟩
        exact hCsub (Cfn ⟨A, hA⟩ k) (hCfn ⟨A, hA⟩ k hxA)
      have hcov_le : katokOpenCoverMincardStrict μ f (m + 1) 𝒰 δ ≤ 𝒢.card :=
        (katokOpenCoverMincardStrict_le_card hℋsub
          (lt_of_lt_of_le hcov (measure_mono hunion))).trans
          (Nat.cast_le.mpr (Finset.card_image_le.trans (by rw [Finset.card_attach])))
      calc (katokOpenCoverMincardStrict μ f (m + 1) 𝒰 δ : ℝ≥0∞)
          ≤ (𝒢.card : ℝ≥0∞) := ENat.toENNReal_mono hcov_le
        _ = ENNReal.ofReal (𝒢.card : ℝ) := (ENNReal.ofReal_natCast _).symm
        _ ≤ ENNReal.ofReal (Real.exp ((h + η) * (m + 1 : ℕ))) := by
            refine ENNReal.ofReal_le_ofReal (hcard.trans_eq ?_)
            dsimp only [h]; push_cast; ring_nf
    calc (expGrowthSup fun n ↦ (katokOpenCoverMincardStrict μ f n 𝒰 δ : ℝ≥0∞)).toENNReal
        ≤ ENNReal.ofReal (h + η) := hgoal
      _ = ENNReal.ofReal h + ENNReal.ofReal η := ENNReal.ofReal_add hh_nn hη.le
      _ = ENNReal.ofReal h + η_nn := by rw [ENNReal.ofReal_coe_nnreal]
  obtain ⟨ξ₀, hξ₀, href₀⟩ := exists_measurable_finpartition_refining h𝒰_fin h𝒰_meas h𝒰_cov
  let S : Set ℝ := {v | ∃ ξ : Finpartition (Set.univ : Set X),
    (∀ C ∈ ξ.parts, MeasurableSet C) ∧ IsCoverRefinement (ξ.parts : Set (Set X)) 𝒰 ∧
    v = dynamicalPartitionEntropy f μ ξ}
  have hSne : S.Nonempty := ⟨dynamicalPartitionEntropy f μ ξ₀, ξ₀, hξ₀, href₀, rfl⟩
  rw [openCoverMeasureEntropy_def]
  change _ ≤ ENNReal.ofReal (sInf S)
  refine ENNReal.le_of_forall_pos_le_add fun η_nn hη_pos _ ↦ ?_
  obtain ⟨v, ⟨ξ, hξ, href, rfl⟩, hv_lt⟩ := Real.lt_sInf_add_pos hSne (NNReal.coe_pos.mpr hη_pos)
  calc (expGrowthSup fun n ↦ (katokOpenCoverMincardStrict μ f n 𝒰 δ : ℝ≥0∞)).toENNReal
      ≤ ENNReal.ofReal (dynamicalPartitionEntropy f μ ξ) := hpart ξ hξ href
    _ ≤ ENNReal.ofReal (sInf S + (η_nn : ℝ)) := ENNReal.ofReal_le_ofReal hv_lt.le
    _ ≤ ENNReal.ofReal (sInf S) + ENNReal.ofReal (η_nn : ℝ) := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (sInf S) + η_nn := by rw [ENNReal.ofReal_coe_nnreal]

/-- **Unconditional Shapira upper bound**: for any ergodic probability system `(f, μ)`, any finite
measurable cover `𝒰` of `Set.univ`, and any `δ > 0`,
$\limsup_{n \to \infty} \frac{1}{n} \log \mathcal{N}_\mu^\delta(\mathcal{U}^n) \le
h_\mu(f, \mathcal{U})$. -/
theorem katokOpenCoverUpperEntropy_le_openCoverMeasureEntropy
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    katokOpenCoverUpperEntropy μ f 𝒰 δ ≤ ENNReal.ofReal (openCoverMeasureEntropy f μ 𝒰) := by
  have hmono : katokOpenCoverUpperEntropy μ f 𝒰 δ ≤
      (expGrowthSup fun n ↦ (katokOpenCoverMincardStrict μ f n 𝒰 δ : ℝ≥0∞)).toENNReal :=
    EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (katokOpenCoverMincard_le_strict μ f n 𝒰 δ)
  exact hmono.trans
    (katokOpenCoverStrictUpperEntropy_le_openCoverMeasureEntropy hErg h𝒰_fin h𝒰_meas h𝒰_cov hδ)

/-- **Upper scale-to-cover bound (unconditional)**: for any ergodic probability system `(f, μ)` on a
pseudometric space, any finite measurable cover `𝒰` of `Set.univ` whose members have diameter at
most `ε₁` (`0 ≤ ε₁`), any `ε₁' > ε₁`, and any `δ > 0`,
$\underline{h}_\mu(f, \varepsilon_1', \delta) \le \overline{h}_\mu(f, \varepsilon_1', \delta) \le
h_\mu(f, \mathcal{U})$. -/
theorem katokUpperScaleEntropy_le_openCoverMeasureEntropy_of_diam_lt {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {f : Y → Y}
    (hErg : Ergodic f μ) {𝒰 : Set (Set Y)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰)
    {ε₁ ε₁' : ℝ} (hε₁ : 0 ≤ ε₁) (hε_lt : ε₁ < ε₁')
    (hdiam : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ε₁) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    katokUpperScaleEntropy μ f ε₁' δ ≤ ENNReal.ofReal (openCoverMeasureEntropy f μ 𝒰) := by
  have hle : katokUpperScaleEntropy μ f ε₁' δ ≤
      (expGrowthSup fun n ↦ (katokOpenCoverMincardStrict μ f n 𝒰 δ : ℝ≥0∞)).toENNReal :=
    EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono <|
      (katokBallMincard_lt_le_katokDiamMincard μ f n hε_lt δ).trans
        (katokDiamMincard_le_katokOpenCoverMincardStrict μ f n hε₁ hdiam δ)
  exact hle.trans
    (katokOpenCoverStrictUpperEntropy_le_openCoverMeasureEntropy hErg h𝒰_fin h𝒰_meas h𝒰_cov hδ)

end ShapiraUpper

/-! ### Section 2: Ergodic Kakutani–Rokhlin Slicing and Painted Tower Coding -/

section RokhlinPainting

variable {X : Type*} [MeasurableSpace X]

/-- If an ergodic probability measure is supported on a finite measurable set `F` (`μ F = 1`),
every finite measurable partition `ξ` has `dynamicalPartitionEntropy f μ ξ = 0`. -/
lemma dynamicalPartitionEntropy_eq_zero_of_measure_finset_eq_one
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hmp : MeasurePreserving f μ μ)
    {F : Finset X} (hF_meas : MeasurableSet (F : Set X)) (hF : μ (F : Set X) = 1)
    (ξ : Finpartition (Set.univ : Set X)) (hξ : ∀ C ∈ ξ.parts, MeasurableSet C) :
    dynamicalPartitionEntropy f μ ξ = 0 := by
  classical
  have hFne : F.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.coe_empty, measure_empty] at hF
    exact zero_ne_one hF
  have hcompl0 : μ (F : Set X)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub hF_meas, hF, tsub_self]
  have hent_le : ∀ n ≥ 1,
      partitionEntropy μ (ξ.dynamicalRefinement f n) ≤ Real.log F.card := by
    intro n _
    let Q := ξ.dynamicalRefinement f n
    let posAtoms := Q.parts.filter fun A ↦ μ A ≠ 0
    have hsum_eq : partitionEntropy μ Q = ∑ A ∈ posAtoms, Real.negMulLog (μ.real A) := by
      rw [partitionEntropy_def, ← Finset.sum_filter_add_sum_filter_not Q.parts (fun A ↦ μ A ≠ 0)]
      have h0 : ∑ A ∈ Q.parts.filter (fun A ↦ ¬μ A ≠ 0), Real.negMulLog (μ.real A) = 0 :=
        Finset.sum_eq_zero fun A hA ↦ by
          have hm0 : μ A = 0 := not_not.mp (Finset.mem_filter.mp hA).2
          simp [Measure.real, hm0]
      rw [h0, add_zero]
    have hinterF : ∀ A ∈ posAtoms, (A ∩ (F : Set X)).Nonempty := fun A hA ↦ by
      by_contra hempty
      have hsub : A ⊆ (F : Set X)ᶜ := fun x hxA hxF ↦ hempty ⟨x, hxA, hxF⟩
      exact (Finset.mem_filter.mp hA).2 (measure_mono_null hsub hcompl0)
    choose pickF hpickF using fun (A : {A // A ∈ posAtoms}) ↦ hinterF A.val A.property
    have hinj : Function.Injective
        (fun A : {A // A ∈ posAtoms} ↦ (⟨pickF A, (hpickF A).2⟩ : F)) := by
      intro A₁ A₂ heq
      have hval : pickF A₁ = pickF A₂ := congrArg Subtype.val heq
      refine Subtype.ext ?_
      by_contra hne
      exact Set.disjoint_left.mp
        (Q.disjoint (Finset.mem_filter.mp A₁.property).1 (Finset.mem_filter.mp A₂.property).1 hne)
        (hpickF A₁).1 (hval ▸ (hpickF A₂).1)
    have hcard_le : posAtoms.card ≤ F.card := by
      simpa using Fintype.card_le_of_injective _ hinj
    by_cases hpos_ne : posAtoms.Nonempty
    · have hpos_card : 0 < (posAtoms.card : ℝ) := Nat.cast_pos.mpr hpos_ne.card_pos
      have hj := Real.concaveOn_negMulLog.le_map_sum (t := posAtoms)
        (p := fun A ↦ μ.real A) (w := fun _ ↦ (posAtoms.card : ℝ)⁻¹)
        (fun _ _ ↦ inv_nonneg.mpr hpos_card.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos_card.ne'])
        (fun _ _ ↦ measureReal_nonneg)
      have hsum_prob : ∑ A ∈ posAtoms, μ.real A = 1 := by
        have hdisj : (posAtoms : Set (Set X)).PairwiseDisjoint id := fun A hA B hB hne ↦
          Q.disjoint (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne
        have hmeas : ∀ A ∈ posAtoms, MeasurableSet A := fun A hA ↦
          ξ.measurableSet_of_mem_dynamicalRefinement hξ hmp.measurable n
            (Finset.mem_filter.mp hA).1
        have hbi := measureReal_biUnion_finset (μ := μ) (f := id) hdisj hmeas
        have hcompl_zero : μ (⋃ A ∈ posAtoms, A)ᶜ = 0 := by
          have hsub : (⋃ A ∈ posAtoms, A)ᶜ ⊆
              ⋃ A ∈ Q.parts.filter (fun A ↦ ¬μ A ≠ 0), A := fun x hx ↦ by
            obtain ⟨A, hA, hxA⟩ := exists_atom_mem_parts' Q x
            by_cases hm : μ A ≠ 0
            · exact absurd (Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hm⟩, hxA⟩) hx
            · exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hm⟩, hxA⟩
          exact measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
            fun A hA ↦ not_not.mp (Finset.mem_filter.mp hA).2)
        have hmeasU : MeasurableSet (⋃ A ∈ posAtoms, A) :=
          MeasurableSet.biUnion (Finset.countable_toSet _) hmeas
        have huniv1 : μ (⋃ A ∈ posAtoms, A) = 1 := by
          have := prob_compl_eq_one_sub (μ := μ) hmeasU
          rw [hcompl_zero] at this
          exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp this.symm)
        simpa only [id_eq, Measure.real, huniv1, ENNReal.toReal_one] using hbi.symm
      simp only [smul_eq_mul, ← mul_sum, hsum_prob, mul_one] at hj
      rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg] at hj
      have hle1 : ∑ A ∈ posAtoms, Real.negMulLog (μ.real A) ≤ Real.log posAtoms.card :=
        (mul_le_mul_iff_of_pos_left (inv_pos.mpr hpos_card)).mp hj
      rw [hsum_eq]
      exact hle1.trans (Real.log_le_log hpos_card (Nat.cast_le.mpr hcard_le))
    · rw [hsum_eq, Finset.not_nonempty_iff_eq_empty.mp hpos_ne, Finset.sum_empty]
      exact Real.log_nonneg (Nat.one_le_cast.mpr hFne.card_pos)
  refine le_antisymm ?_ (dynamicalPartitionEntropy_nonneg f ξ)
  have htend0 : Tendsto (fun n : ℕ ↦ Real.log F.card / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ge_of_tendsto htend0 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbnd : BddBelow ((fun k : ℕ ↦
      partitionEntropy μ (ξ.dynamicalRefinement f k) / (k : ℝ)) '' Set.Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)
  calc dynamicalPartitionEntropy f μ ξ
      ≤ partitionEntropy μ (ξ.dynamicalRefinement f n) / (n : ℝ) := by
        rw [dynamicalPartitionEntropy_def]; exact csInf_le hbnd ⟨n, hn, rfl⟩
    _ ≤ Real.log F.card / (n : ℝ) := div_le_div_of_nonneg_right (hent_le n hn) hn_pos.le

/-- If an ergodic probability measure on a space with measurable singletons has an atom
`μ {x₀} ≠ 0`, then `μ` is supported on a finite measurable set `F : Finset X` (`μ F = 1`). -/
lemma exists_finset_measure_eq_one_of_atom [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {x₀ : X} (hx₀ : μ {x₀} ≠ 0) :
    ∃ F : Finset X, MeasurableSet (F : Set X) ∧ μ (F : Set X) = 1 := by
  classical
  have hmp : MeasurePreserving f μ μ := hErg.toMeasurePreserving
  have hx₀_pos : 0 < μ.real {x₀} := ENNReal.toReal_pos hx₀ (measure_ne_top μ _)
  have horb_ge : ∀ k : ℕ, μ.real {x₀} ≤ μ.real {f^[k] x₀} := fun k ↦ by
    have hsub : ({x₀} : Set X) ⊆ f^[k] ⁻¹' {f^[k] x₀} := by simp
    have hpre : μ (f^[k] ⁻¹' {f^[k] x₀}) = μ {f^[k] x₀} :=
      (hmp.iterate k).measure_preimage (measurableSet_singleton _).nullMeasurableSet
    exact (measureReal_mono hsub).trans_eq (by simp [Measure.real, hpre])
  have hper_x₀ : ∃ i j : ℕ, i < j ∧ f^[i] x₀ = f^[j] x₀ := by
    by_contra hdist
    push Not at hdist
    let M : ℕ := Nat.floor (1 / μ.real {x₀}) + 2
    have hM_gt : 1 < (M : ℝ) * μ.real {x₀} := by
      have h1 : 1 / μ.real {x₀} < (M : ℝ) := by
        dsimp only [M]; push_cast; linarith [Nat.lt_floor_add_one (1 / μ.real {x₀})]
      rwa [div_lt_iff₀ hx₀_pos] at h1
    let S : Finset (Set X) := (Finset.range M).image fun k ↦ ({f^[k] x₀} : Set X)
    have hinj_orb : Set.InjOn (fun k : ℕ ↦ ({f^[k] x₀} : Set X)) (Finset.range M) := by
      intro i _ j _ heq
      have hfij : f^[i] x₀ = f^[j] x₀ := Set.singleton_eq_singleton_iff.mp heq
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact absurd hfij (hdist i j hij)
      · rfl
      · exact absurd hfij.symm (hdist j i hji)
    have hdisj : (S : Set (Set X)).PairwiseDisjoint id := fun A hA B hB hne ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hB
      exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
    have hmeas : ∀ A ∈ S, MeasurableSet A := fun A hA ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA; exact measurableSet_singleton _
    have hsum_le1 : ∑ A ∈ S, μ.real A ≤ 1 := by
      have hbi := measureReal_biUnion_finset (μ := μ) (f := id) hdisj hmeas
      simpa only [id_eq] using hbi.symm.le.trans
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hsum_ge : (M : ℝ) * μ.real {x₀} ≤ ∑ A ∈ S, μ.real A := by
      rw [Finset.sum_image hinj_orb]
      calc (M : ℝ) * μ.real {x₀}
          = ∑ _k ∈ Finset.range M, μ.real {x₀} := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range M, μ.real {f^[k] x₀} := Finset.sum_le_sum fun k _ ↦ horb_ge k
    linarith
  obtain ⟨i₀, j₀, hij₀, heq_ij⟩ := hper_x₀
  let F : Finset X := (Finset.range j₀).image fun k ↦ f^[k] x₀
  have hF_meas : MeasurableSet (F : Set X) := Finset.measurableSet F
  have hx₀_F : x₀ ∈ (F : Set X) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
  have hF_pos : μ (F : Set X) ≠ 0 :=
    fun h0 ↦ hx₀ (measure_mono_null (Set.singleton_subset_iff.mpr hx₀_F) h0)
  have hF_sub : (F : Set X) ⊆ f ⁻¹' (F : Set X) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [Finset.mem_range] at hk
    change f (f^[k] x₀) ∈ (F : Set X)
    rw [← Function.iterate_succ_apply' f k x₀]
    by_cases hk' : k + 1 < j₀
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk', rfl⟩)
    · have hkj : k.succ = j₀ := by omega
      rw [hkj, ← heq_ij]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr hij₀, rfl⟩)
  rcases hErg.ae_empty_or_univ_of_ae_le_preimage hF_meas.nullMeasurableSet
      (Filter.Eventually.of_forall hF_sub) with hemp | huniv
  · exact absurd (measure_mono_null (Set.Subset.refl _) (ae_eq_empty.mp hemp)) hF_pos
  · exact ⟨F, hF_meas, by rw [measure_congr huniv, measure_univ]⟩

private lemma exists_subset_pos_lt_of_nonatomic {μ : Measure X} [IsProbabilityMeasure μ]
    (hatom : ∀ x : X, μ {x} = 0) {φ : X → ℕ → Bool} (hφ_meas : Measurable φ)
    (hφ_inj : Function.Injective φ) {η : ℝ} (hη : 0 < η) :
    ∃ A : Set X, MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A < η := by
  classical
  let stepSet : Set X → ℕ → Set X := fun S n ↦
    let S_f := S ∩ {x : X | φ x n = false}
    let S_t := S ∩ {x : X | φ x n = true}
    if 0 < μ.real S_f ∧ 0 < μ.real S_t then
      if μ.real S_f ≤ μ.real S_t then S_f else S_t
    else if 0 < μ.real S_f then S_f else S_t
  let seq : ℕ → Set X := fun n ↦ Nat.rec Set.univ (fun k Sk ↦ stepSet Sk k) n
  have hseq_meas : ∀ n, MeasurableSet (seq n) := fun n ↦ by
    induction n with
    | zero => exact MeasurableSet.univ
    | succ k ih =>
      have hmf : MeasurableSet {x : X | φ x k = false} :=
        ((measurable_pi_apply k).comp hφ_meas) (measurableSet_singleton _)
      have hmt : MeasurableSet {x : X | φ x k = true} :=
        ((measurable_pi_apply k).comp hφ_meas) (measurableSet_singleton _)
      dsimp only [seq, stepSet]
      split_ifs
      · exact ih.inter hmf
      · exact ih.inter hmt
      · exact ih.inter hmf
      · exact ih.inter hmt
  have hseq_anti : Antitone seq := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [seq, stepSet]; split_ifs <;> exact Set.inter_subset_left
  have hpart_step : ∀ (S : Set X) (hS : MeasurableSet S) (k : ℕ),
      μ.real S = μ.real (S ∩ {x : X | φ x k = false}) + μ.real (S ∩ {x : X | φ x k = true}) := by
    intro S hS k
    have hdisj : Disjoint (S ∩ {x : X | φ x k = false}) (S ∩ {x : X | φ x k = true}) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ Bool.false_ne_true (hx1.2.symm.trans hx2.2)
    have hunion : (S ∩ {x : X | φ x k = false}) ∪ (S ∩ {x : X | φ x k = true}) = S := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      cases φ x k <;> simp
    conv_lhs => rw [← hunion]
    exact measureReal_union hdisj (hS.inter (((measurable_pi_apply k).comp hφ_meas)
      (measurableSet_singleton _)))
  have hseq_pos : ∀ n, 0 < μ.real (seq n) := fun n ↦ by
    induction n with
    | zero => simp [seq]
    | succ k ih =>
      have hsum := hpart_step (seq k) (hseq_meas k) k
      have hnn_f : 0 ≤ μ.real (seq k ∩ {x : X | φ x k = false}) := measureReal_nonneg
      have hnn_t : 0 ≤ μ.real (seq k ∩ {x : X | φ x k = true}) := measureReal_nonneg
      dsimp only [seq, stepSet]
      split_ifs with hboth _ hf
      · exact hboth.1
      · exact hboth.2
      · exact hf
      · push Not at hf; linarith
  have hinter_sub : ∀ x ∈ ⋂ n, seq n, ∀ y ∈ ⋂ n, seq n, x = y := by
    intro x hx y hy
    refine hφ_inj (funext fun k ↦ ?_)
    have hxk : x ∈ seq (k + 1) := Set.mem_iInter.mp hx (k + 1)
    have hyk : y ∈ seq (k + 1) := Set.mem_iInter.mp hy (k + 1)
    dsimp only [seq, stepSet] at hxk hyk
    split_ifs at hxk hyk <;> exact hxk.2.trans hyk.2.symm
  have hinter_zero : μ (⋂ n, seq n) = 0 := by
    by_cases hne : (⋂ n, seq n).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      exact measure_mono_null
        (fun y hy ↦ Set.mem_singleton_iff.mpr (hinter_sub y hy x₀ hx₀)) (hatom x₀)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  have htend0 : Tendsto (fun n ↦ μ (seq n)) atTop (𝓝 0) :=
    hinter_zero ▸ tendsto_measure_iInter_atTop (fun n ↦ (hseq_meas n).nullMeasurableSet)
      hseq_anti ⟨0, measure_ne_top μ _⟩
  obtain ⟨n₀, hn₀⟩ := (htend0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  refine ⟨seq n₀, hseq_meas n₀, hseq_pos n₀, ?_⟩
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hn₀).trans_eq
    (ENNReal.toReal_ofReal hη.le)

/-- **Ergodic `(n - 1)`-return-free positive-measure base inside any positive-measure set `G`**:
on a countably separated probability space, if `f` is ergodic and `μ` is non-atomic, then for any
measurable set `G` with `0 < μ.real G` and any `n ≥ 1`, there exists a measurable subset `S ⊆ G`
such that `S` is `(n - 1)`-return-free
(`Pairwise fun i j : Fin n ↦ Disjoint (f^[i.1] ⁻¹' S) (f^[j.1] ⁻¹' S)`) and
`μ.real G / (2 * n) ≤ μ.real S`. -/
lemma exists_returnFree_subset_ge_of_nonatomic
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hErg : Ergodic f μ) (hatom : ∀ x : X, μ {x} = 0)
    {G : Set X} (hG_meas : MeasurableSet G) (hG_pos : 0 < μ.real G) (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Set X, S ⊆ G ∧ MeasurableSet S ∧ μ.real G / (2 * (n : ℝ)) ≤ μ.real S ∧
      Pairwise (fun i j : Fin n ↦ Disjoint (f^[i.val] ⁻¹' S) (f^[j.val] ⁻¹' S)) := by
  classical
  have hmp : MeasurePreserving f μ μ := hErg.toMeasurePreserving
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨φ, hφ_meas, hφ_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨A, hA_meas, hA_pos, hA_lt⟩ :=
    exists_subset_pos_lt_of_nonatomic hatom hφ_meas hφ_inj
      (show 0 < μ.real G / (2 * n) by positivity)
  let D : ℕ → Set X := fun m ↦ (f^[m] ⁻¹' A) \ ⋃ (t : ℕ) (_ : t < m), f^[t] ⁻¹' A
  have hD_meas : ∀ m, MeasurableSet (D m) := fun m ↦
    (hErg.measurable.iterate m hA_meas).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun t _ ↦ hErg.measurable.iterate t hA_meas)
  have hD_disj : Pairwise (Disjoint on D) := fun m₁ m₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 (Set.mem_iUnion₂.mpr ⟨m₁, hlt, hx1.1⟩)
    · exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 (Set.mem_iUnion₂.mpr ⟨m₂, hgt, hx2.1⟩)
  have hD_shift : ∀ {m j : ℕ}, j ≤ m → ∀ {x : X}, x ∈ D m → f^[j] x ∈ D (m - j) := by
    intro m j hjm x ⟨hxm, hxnot⟩
    refine ⟨?_, fun hbad ↦ ?_⟩
    · change f^[m - j] (f^[j] x) ∈ A
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hjm]
    · obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hbad
      change f^[t] (f^[j] x) ∈ A at hxt
      rw [← Function.iterate_add_apply] at hxt
      exact hxnot (Set.mem_iUnion₂.mpr ⟨t + j, by omega, hxt⟩)
  let Slice : Fin n → Set X := fun r ↦ G ∩ ⋃ (q : ℕ) (_ : 1 ≤ q), D (q * n + r.val)
  have hSlice_meas : ∀ r : Fin n, MeasurableSet (Slice r) := fun r ↦
    hG_meas.inter (MeasurableSet.biUnion (Set.to_countable _) fun q _ ↦ hD_meas (q * n + r.val))
  have hSlice_disj_self : ∀ r : Fin n,
      Pairwise (fun i j : Fin n ↦ Disjoint (f^[i.val] ⁻¹' Slice r) (f^[j.val] ⁻¹' Slice r)) := by
    intro r i j hij
    wlog hlt : i.val < j.val generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))).symm
    refine Set.disjoint_left.mpr fun x ⟨_, hxiD⟩ ⟨_, hxjD⟩ ↦ ?_
    obtain ⟨q₁, hq₁, h1⟩ := Set.mem_iUnion₂.mp hxiD
    obtain ⟨q₂, _, h2⟩ := Set.mem_iUnion₂.mp hxjD
    let d : ℕ := j.val - i.val
    have hd_lt : d < n := by omega
    have hd_le : d ≤ q₁ * n + r.val := le_trans hd_lt.le
      (le_trans (Nat.le_mul_of_pos_left n hq₁) (Nat.le_add_right _ _))
    have hshift : f^[j.val] x ∈ D (q₁ * n + r.val - d) := by
      have hstep := hD_shift hd_le h1
      rwa [← Function.iterate_add_apply, show d + i.val = j.val by omega] at hstep
    have hneq : q₁ * n + r.val - d ≠ q₂ * n + r.val := by
      intro heq
      have h1' : n * q₁ = n * q₂ + d := by rw [Nat.mul_comm n q₁, Nat.mul_comm n q₂]; omega
      have hmod := congrArg (· % n) h1'
      rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_lt] at hmod
      omega
    exact Set.disjoint_left.mp (hD_disj hneq) hshift h2
  let U : Set X := ⋃ m : ℕ, f^[m] ⁻¹' A
  have hU_eq_D : (⋃ m : ℕ, D m) = U := by
    refine Set.Subset.antisymm (Set.iUnion_mono fun _ ↦ Set.sdiff_subset) fun x hx ↦ ?_
    have hex : ∃ m : ℕ, x ∈ f^[m] ⁻¹' A := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    exact fun t ht hxt ↦ Nat.find_min hex ht hxt
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun m ↦ hErg.measurable.iterate m hA_meas
  have hU_sub : f ⁻¹' U ⊆ U := fun x hx ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨m + 1, by simpa [Function.iterate_succ_apply] using hm⟩
  have hU_one : μ U = 1 := by
    rcases hErg.ae_empty_or_univ_of_preimage_ae_le hU_meas.nullMeasurableSet
        (Filter.Eventually.of_forall hU_sub) with hemp | huniv
    · exfalso
      have hA0 : μ A = 0 := measure_mono_null
        (fun x hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩) (ae_eq_empty.mp hemp)
      simp [Measure.real, hA0] at hA_pos
    · rw [measure_congr huniv, measure_univ]
  have hUcompl : μ Uᶜ = 0 := by rw [prob_compl_eq_one_sub (μ := μ) hU_meas, hU_one, tsub_self]
  have hGU_eq : μ.real (G ∩ U) = μ.real G := by
    have hdiff0 : μ.real (G \ U) = 0 := by
      have : μ (G \ U) = 0 := measure_mono_null (fun _ ⟨_, hx⟩ ↦ hx) hUcompl
      simp [Measure.real, this]
    have hunion : (G ∩ U) ∪ (G \ U) = G := Set.inter_union_sdiff G U
    have hdisj_gu : Disjoint (G ∩ U) (G \ U) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.2
    conv_rhs => rw [← hunion]
    rw [measureReal_union (μ := μ) hdisj_gu (hG_meas.diff hU_meas), hdiff0, add_zero]
  have hhead_lt : μ.real (⋃ m ∈ Finset.range n, D m) < μ.real G / 2 := by
    calc μ.real (⋃ m ∈ Finset.range n, D m)
        ≤ ∑ m ∈ Finset.range n, μ.real (D m) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ m ∈ Finset.range n, μ.real (f^[m] ⁻¹' A) :=
          Finset.sum_le_sum fun m _ ↦ measureReal_mono Set.sdiff_subset
      _ = ∑ _m ∈ Finset.range n, μ.real A := Finset.sum_congr rfl fun m _ ↦ by
          have hpre := (hmp.iterate m).measure_preimage hA_meas.nullMeasurableSet
          simp [Measure.real, hpre]
      _ = (n : ℝ) * μ.real A := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ < (n : ℝ) * (μ.real G / (2 * n)) := mul_lt_mul_of_pos_left hA_lt hn_pos
      _ = μ.real G / 2 := by field_simp
  have hG_split : G ∩ U ⊆ (⋃ m ∈ Finset.range n, D m) ∪ (⋃ r : Fin n, Slice r) := by
    rw [← hU_eq_D]
    intro x ⟨hxG, hxD⟩
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxD
    by_cases hm : m < n
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm, hxm⟩)
    · have hn0 : 0 < n := by omega
      let r : ℕ := m % n
      let q : ℕ := m / n
      have hr_lt : r < n := Nat.mod_lt m hn0
      have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hn0).mpr (by omega)
      have hmq : q * n + r = m := by
        have hdiv : n * q + r = m := Nat.div_add_mod m n
        rwa [Nat.mul_comm] at hdiv
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨r, hr_lt⟩, hxG,
        Set.mem_iUnion₂.mpr ⟨q, hq1, hmq.symm ▸ hxm⟩⟩)
  have hsum_ge : μ.real G / 2 ≤ ∑ r : Fin n, μ.real (Slice r) := by
    have h1 : μ.real G ≤ μ.real (⋃ m ∈ Finset.range n, D m) +
        ∑ r : Fin n, μ.real (Slice r) := by
      calc μ.real G = μ.real (G ∩ U) := hGU_eq.symm
        _ ≤ μ.real ((⋃ m ∈ Finset.range n, D m) ∪ (⋃ r : Fin n, Slice r)) :=
            measureReal_mono hG_split
        _ ≤ μ.real (⋃ m ∈ Finset.range n, D m) + μ.real (⋃ r : Fin n, Slice r) :=
            measureReal_union_le _ _
        _ ≤ μ.real (⋃ m ∈ Finset.range n, D m) + ∑ r : Fin n, μ.real (Slice r) :=
            add_le_add_right (measureReal_iUnion_fintype_le _) _
    linarith
  have hex_r : ∃ r : Fin n, μ.real G / (2 * (n : ℝ)) ≤ μ.real (Slice r) := by
    by_contra hall_lt
    push Not at hall_lt
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hlt_sum : ∑ r : Fin n, μ.real (Slice r) < μ.real G / 2 := by
      calc ∑ r : Fin n, μ.real (Slice r)
          < ∑ _r : Fin n, (μ.real G / (2 * (n : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ hall_lt r
        _ = (n : ℝ) * (μ.real G / (2 * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = μ.real G / 2 := by field_simp
    linarith
  obtain ⟨r, hr⟩ := hex_r
  exact ⟨Slice r, Set.inter_subset_left, hSlice_meas r, hr, hSlice_disj_self r⟩

/-- A finite collection of `K` pairwise disjoint Rokhlin towers for `e : X ≃ᵐ X` painted by `𝒰`. -/
structure PaintedTowerFamily (e : X ≃ᵐ X) (𝒰 : Set (Set X)) (K : ℕ) where
  /-- Tower height `n_s ≥ 1` at stage `s`. -/
  height : Fin K → ℕ
  /-- Positivity of tower heights. -/
  height_pos : ∀ s, 1 ≤ height s
  /-- Disjoint measurable base pieces at stage `s`. -/
  pieces : Fin K → Finset (Set X)
  /-- Measurability of base pieces. -/
  pieces_meas : ∀ s, ∀ P ∈ pieces s, MeasurableSet P
  /-- Pairwise disjointness of base pieces at stage `s`. -/
  pieces_disj : ∀ s, ((pieces s) : Set (Set X)).PairwiseDisjoint id
  /-- Cover word `j ↦ U_{s, P, j} ∈ 𝒰` assigned to piece `P` at stage `s`. -/
  word : ∀ (s : Fin K) (_ : pieces s), Fin (height s) → Set X
  /-- Every word entry belongs to `𝒰`. -/
  word_mem : ∀ s P j, word s P j ∈ 𝒰
  /-- Forward iterates of `P` lie in `word s P j`. -/
  piece_sub : ∀ s (P : pieces s) j, P.val ⊆ (e : X → X)^[j.val] ⁻¹' word s P j
  /-- Return-free disjointness of the `height s` rungs of tower `s`. -/
  base_returnFree : ∀ s,
    Pairwise fun i j : Fin (height s) ↦
      Disjoint ((e.symm : X → X)^[i.val] ⁻¹' (⋃ P ∈ pieces s, P))
               ((e.symm : X → X)^[j.val] ⁻¹' (⋃ P ∈ pieces s, P))
  /-- Pairwise disjointness between distinct towers `s₁ ≠ s₂`. -/
  towers_disj : Pairwise fun s₁ s₂ : Fin K ↦
    Disjoint (⋃ (j : Fin (height s₁)), (e.symm : X → X)^[j.val] ⁻¹' (⋃ P ∈ pieces s₁, P))
             (⋃ (j : Fin (height s₂)), (e.symm : X → X)^[j.val] ⁻¹' (⋃ P ∈ pieces s₂, P))

/-- Base `⋃ P ∈ T.pieces s, P` of stage `s` in a `PaintedTowerFamily`. -/
def PaintedTowerFamily.base {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) (s : Fin K) : Set X :=
  ⋃ P ∈ T.pieces s, P

/-- Definitional unfolding of `PaintedTowerFamily.base`. -/
lemma PaintedTowerFamily.base_def {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) (s : Fin K) :
    T.base s = ⋃ P ∈ T.pieces s, P := rfl

/-- Full tower `⋃ j < T.height s, (e.symm)^[j] ⁻¹' T.base s` of stage `s`. -/
def PaintedTowerFamily.tower {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) (s : Fin K) : Set X :=
  ⋃ j : Fin (T.height s), (e.symm : X → X)^[j.val] ⁻¹' T.base s

/-- Definitional unfolding of `PaintedTowerFamily.tower`. -/
lemma PaintedTowerFamily.tower_def {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) (s : Fin K) :
    T.tower s = ⋃ j : Fin (T.height s), (e.symm : X → X)^[j.val] ⁻¹' T.base s := rfl

/-- Union `⋃ s : Fin K, T.tower s` of all towers in `T`. -/
def PaintedTowerFamily.covered {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) : Set X :=
  ⋃ s : Fin K, T.tower s

/-- Definitional unfolding of `PaintedTowerFamily.covered`. -/
lemma PaintedTowerFamily.covered_def {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) :
    T.covered = ⋃ s : Fin K, T.tower s := rfl

/-- Measurability of `T.base s`. -/
lemma PaintedTowerFamily.measurableSet_base {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) (s : Fin K) : MeasurableSet (T.base s) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) (T.pieces_meas s)

/-- Measurability of `T.tower s`. -/
lemma PaintedTowerFamily.measurableSet_tower {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) (s : Fin K) : MeasurableSet (T.tower s) :=
  MeasurableSet.iUnion fun j ↦ e.symm.measurable.iterate j.val (T.measurableSet_base s)

/-- Measurability of `T.covered`. -/
lemma PaintedTowerFamily.measurableSet_covered {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) : MeasurableSet T.covered :=
  MeasurableSet.iUnion T.measurableSet_tower

/-- Empty painted tower family (`K = 0`). -/
def PaintedTowerFamily.empty (e : X ≃ᵐ X) (𝒰 : Set (Set X)) :
    PaintedTowerFamily e 𝒰 0 where
  height := Fin.elim0
  height_pos := fun s ↦ s.elim0
  pieces := Fin.elim0
  pieces_meas := fun s ↦ s.elim0
  pieces_disj := fun s ↦ s.elim0
  word := fun s ↦ s.elim0
  word_mem := fun s ↦ s.elim0
  piece_sub := fun s ↦ s.elim0
  base_returnFree := fun s ↦ s.elim0
  towers_disj := fun s ↦ s.elim0

@[simp] lemma PaintedTowerFamily.covered_empty (e : X ≃ᵐ X) (𝒰 : Set (Set X)) :
    (PaintedTowerFamily.empty e 𝒰).covered = ∅ := by
  ext x; simp [PaintedTowerFamily.covered]

@[simp, grind =] lemma PaintedTowerFamily.mem_base_iff {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) (s : Fin K) {x : X} :
    x ∈ T.base s ↔ ∃ P ∈ T.pieces s, x ∈ P := by
  simp [PaintedTowerFamily.base]

@[simp, grind =] lemma PaintedTowerFamily.mem_tower_iff {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) (s : Fin K) {x : X} :
    x ∈ T.tower s ↔ ∃ j : Fin (T.height s), (e.symm : X → X)^[j.val] x ∈ T.base s := by
  simp [PaintedTowerFamily.tower]

@[simp, grind =] lemma PaintedTowerFamily.mem_covered_iff {e : X ≃ᵐ X} {𝒰 : Set (Set X)} {K : ℕ}
    (T : PaintedTowerFamily e 𝒰 K) {x : X} :
    x ∈ T.covered ↔ ∃ s : Fin K, x ∈ T.tower s := by
  simp [PaintedTowerFamily.covered]

private lemma sum_negMulLog_le_mul_add_negMulLog {μ : Measure X}
    (Ps : Finset (Set X)) {B : ℝ} (hcard : (Ps.card : ℝ) ≤ Real.exp B) :
    ∑ P ∈ Ps, Real.negMulLog (μ.real P) ≤
      (∑ P ∈ Ps, μ.real P) * B + Real.negMulLog (∑ P ∈ Ps, μ.real P) := by
  set q := ∑ P ∈ Ps, μ.real P
  by_cases hq0 : q = 0
  · have hall0 : ∀ P ∈ Ps, μ.real P = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).mp hq0
    rw [Finset.sum_eq_zero fun P hP ↦ by rw [hall0 P hP, Real.negMulLog_zero],
      hq0, zero_mul, Real.negMulLog_zero, add_zero]
  · have hq_pos : 0 < q := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (Ne.symm hq0)
    have hPs_ne : Ps.Nonempty := Finset.nonempty_of_ne_empty fun he ↦ by simp [q, he] at hq0
    have hcard_pos : (0 : ℝ) < Ps.card := Nat.cast_pos.mpr hPs_ne.card_pos
    have hexp (P : Set X) (_ : P ∈ Ps) : Real.negMulLog (μ.real P) =
        (μ.real P / q) * Real.negMulLog q + q * Real.negMulLog (μ.real P / q) := by
      conv_lhs => rw [show μ.real P = q * (μ.real P / q) from (mul_div_cancel₀ _ hq0).symm]
      exact Real.negMulLog_mul _ _
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      div_self hq0, one_mul, ← Finset.mul_sum, add_comm]
    refine add_le_add_left ?_ _
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := Ps)
      (p := fun P ↦ μ.real P / q) (w := fun _ ↦ (Ps.card : ℝ)⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
      (fun _ _ ↦ div_nonneg measureReal_nonneg hq_pos.le)
    have hsum1 : ∑ P ∈ Ps, μ.real P / q = 1 := by rw [← Finset.sum_div, div_self hq0]
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum1, mul_one] at hj
    rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg] at hj
    have hlog : ∑ P ∈ Ps, Real.negMulLog (μ.real P / q) ≤ Real.log Ps.card :=
      (mul_le_mul_iff_of_pos_left (inv_pos.mpr hcard_pos)).mp hj
    have hlogB : Real.log Ps.card ≤ B :=
      (Real.log_le_log hcard_pos hcard).trans_eq (Real.log_exp B)
    exact mul_le_mul_of_nonneg_left (hlog.trans hlogB) hq_pos.le

private lemma finset_sum_union_le_nonneg {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ s₁ ∪ s₂, g a ≤ (∑ a ∈ s₁, g a) + ∑ a ∈ s₂, g a := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := g)
  have h2 : 0 ≤ ∑ a ∈ s₁ ∩ s₂, g a := Finset.sum_nonneg fun a _ ↦ hg a
  linarith

private lemma finset_sum_insert_le_nonneg {α : Type*} [DecidableEq α] (a : α) (s : Finset α)
    (g : α → ℝ) (ha : 0 ≤ g a) :
    ∑ x ∈ insert a s, g x ≤ g a + ∑ x ∈ s, g x := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; linarith
  · rw [Finset.sum_insert h]

private lemma finset_sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ s.biUnion t, g a ≤ ∑ i ∈ s, ∑ a ∈ t i, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s' hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (finset_sum_union_le_nonneg _ _ g hg).trans (add_le_add_right ih _)

/-- **Entropy bound for a painted tower family**: given a `PaintedTowerFamily e 𝒰 K` where each
stage `s` has `(T.pieces s).card ≤ exp(c * T.height s)` (`0 ≤ c`), there exists a finite measurable
partition `ξ` of `Set.univ` refining `𝒰` whose dynamical partition entropy is bounded by `c` plus
the base-marker and uncovered-region Shannon entropy terms. -/
theorem PaintedTowerFamily.exists_finpartition_entropy_le
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he_mp : MeasurePreserving e μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) {K : ℕ} (T : PaintedTowerFamily e 𝒰 K)
    {c : ℝ} (hc : 0 ≤ c)
    (hcard : ∀ s : Fin K, ((T.pieces s).card : ℝ) ≤ Real.exp (c * T.height s)) :
    ∃ ξ : Finpartition (Set.univ : Set X),
      (∀ C ∈ ξ.parts, MeasurableSet C) ∧ IsCoverRefinement (ξ.parts : Set (Set X)) 𝒰 ∧
      dynamicalPartitionEntropy e μ ξ ≤
        c + (∑ s : Fin K, Real.negMulLog (μ.real (T.base s))) +
          Real.negMulLog (μ.real (T.covered \ ⋃ s : Fin K, T.base s)) +
          μ.real T.coveredᶜ * Real.log (max h𝒰_fin.toFinset.card 1) +
          Real.negMulLog (μ.real T.coveredᶜ) := by
  classical
  obtain ⟨ξ₀, hξ₀_meas, hξ₀_ref⟩ := exists_measurable_finpartition_refining h𝒰_fin h𝒰_meas h𝒰_cov
  choose U₀ hU₀_mem hU₀_sub using fun (A : ξ₀.parts) ↦ hξ₀_ref A.val (Finset.mem_coe.mpr A.property)
  let Ulist : Finset (Set X) := h𝒰_fin.toFinset
  let idxType := Σ (s : Fin K) (_ : T.pieces s), Fin (T.height s)
  let Rung : idxType → Set X := fun ⟨s, P, j⟩ ↦ (e.symm : X → X)^[j.val] ⁻¹' P.val
  have hRung_meas : ∀ α : idxType, MeasurableSet (Rung α) := fun ⟨s, P, j⟩ ↦
    e.symm.measurable.iterate j.val (T.pieces_meas s P.val P.property)
  have hRung_sub_word : ∀ α : idxType, Rung α ⊆ T.word α.1 α.2.1 α.2.2 := by
    rintro ⟨s, P, j⟩ x hx
    have hP := T.piece_sub s P j hx
    rw [Set.mem_preimage] at hP
    have hinv : (e : X → X)^[j.val] ((e.symm : X → X)^[j.val] x) = x :=
      Function.LeftInverse.iterate e.right_inv j.val x
    rwa [hinv] at hP
  have hRung_disj : Pairwise (Disjoint on Rung) := by
    rintro ⟨s₁, P₁, j₁⟩ ⟨s₂, P₂, j₂⟩ hne
    by_cases hs : s₁ = s₂
    · subst hs
      by_cases hj : j₁ = j₂
      · subst hj
        have hPne : P₁.val ≠ P₂.val := fun hP ↦ hne (by congr; exact Subtype.ext hP)
        exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
          Set.disjoint_left.mp (T.pieces_disj s₁ P₁.property P₂.property hPne) hx1 hx2
      · refine (T.base_returnFree s₁ hj).mono ?_ ?_
        · exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨P₁.val, P₁.property, hx⟩
        · exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨P₂.val, P₂.property, hx⟩
    · refine (T.towers_disj hs).mono ?_ ?_
      · exact fun x hx ↦ Set.mem_iUnion.mpr ⟨j₁, Set.mem_iUnion₂.mpr ⟨P₁.val, P₁.property, hx⟩⟩
      · exact fun x hx ↦ Set.mem_iUnion.mpr ⟨j₂, Set.mem_iUnion₂.mpr ⟨P₂.val, P₂.property, hx⟩⟩
  have hRung_union : (⋃ α : idxType, Rung α) = T.covered := by
    refine Set.Subset.antisymm ?_ ?_
    · refine Set.iUnion_subset fun ⟨s, P, j⟩ x hx ↦ ?_
      exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨P.val, P.property,
          hx⟩⟩⟩
    · intro x hx
      obtain ⟨s, hxs⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxs
      obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp hxj
      exact Set.mem_iUnion.mpr ⟨⟨s, ⟨P, hP⟩, j⟩, hxP⟩
  let Cell : Set X → Set X := fun U ↦
    (⋃ (α : idxType) (_ : T.word α.1 α.2.1 α.2.2 = U), Rung α) ∪
    (⋃ (A : ξ₀.parts) (_ : U₀ A = U), T.coveredᶜ ∩ A.val)
  have hCell_meas : ∀ U ∈ Ulist, MeasurableSet (Cell U) := fun U _ ↦
    (MeasurableSet.iUnion fun α ↦ MeasurableSet.iUnion fun _ ↦ hRung_meas α).union
      (MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun _ ↦
        T.measurableSet_covered.compl.inter (hξ₀_meas A.val A.property))
  have hCell_sub : ∀ U ∈ Ulist, Cell U ⊆ U := by
    intro U _ x hx
    rcases hx with hx1 | hx2
    · obtain ⟨α, rfl, hxα⟩ := Set.mem_iUnion₂.mp hx1; exact hRung_sub_word α hxα
    · obtain ⟨A, rfl, -, hxA⟩ := Set.mem_iUnion₂.mp hx2; exact hU₀_sub A hxA
  have hCell_disj : (Ulist : Set (Set X)).PairwiseDisjoint Cell := by
    intro U₁ _ U₂ _ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ hne ?_
    rcases hx1 with h1R | h1C <;> rcases hx2 with h2R | h2C
    · obtain ⟨α₁, rfl, hxα₁⟩ := Set.mem_iUnion₂.mp h1R
      obtain ⟨α₂, rfl, hxα₂⟩ := Set.mem_iUnion₂.mp h2R
      have hαeq : α₁ = α₂ := by
        by_contra hαne; exact Set.disjoint_left.mp (hRung_disj hαne) hxα₁ hxα₂
      rw [hαeq]
    · obtain ⟨α₁, -, hxα₁⟩ := Set.mem_iUnion₂.mp h1R
      obtain ⟨_, -, hxc, -⟩ := Set.mem_iUnion₂.mp h2C
      exact absurd (hRung_union ▸ Set.mem_iUnion.mpr ⟨α₁, hxα₁⟩) hxc
    · obtain ⟨_, -, hxc, -⟩ := Set.mem_iUnion₂.mp h1C
      obtain ⟨α₂, -, hxα₂⟩ := Set.mem_iUnion₂.mp h2R
      exact absurd (hRung_union ▸ Set.mem_iUnion.mpr ⟨α₂, hxα₂⟩) hxc
    · obtain ⟨A₁, rfl, -, hxA₁⟩ := Set.mem_iUnion₂.mp h1C
      obtain ⟨A₂, rfl, -, hxA₂⟩ := Set.mem_iUnion₂.mp h2C
      have hAeq : A₁ = A₂ := Subtype.ext <| by
        by_contra hAne; exact Set.disjoint_left.mp
            (ξ₀.disjoint A₁.property A₂.property hAne) hxA₁ hxA₂
      rw [hAeq]
  have hCell_univ : (⋃ U ∈ Ulist, Cell U) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hcov : x ∈ T.covered
    · obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp (hRung_union.symm ▸ hcov)
      exact Set.mem_iUnion₂.mpr ⟨T.word α.1 α.2.1 α.2.2,
        h𝒰_fin.mem_toFinset.mpr (T.word_mem _ _ _),
        Or.inl (Set.mem_iUnion₂.mpr ⟨α, rfl, hxα⟩)⟩
    · obtain ⟨A, hA, hxA⟩ := exists_atom_mem_parts' ξ₀ x
      exact Set.mem_iUnion₂.mpr ⟨U₀ ⟨A, hA⟩,
        h𝒰_fin.mem_toFinset.mpr (hU₀_mem ⟨A, hA⟩),
        Or.inr (Set.mem_iUnion₂.mpr ⟨⟨A, hA⟩, rfl, hcov, hxA⟩)⟩
  let ξ : Finpartition (Set.univ : Set X) :=
    Finpartition.ofErase (Ulist.image Cell)
      (Finset.supIndep_iff_pairwiseDisjoint.mpr fun u hu v hv huv ↦ by
        obtain ⟨U₁, hU₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨U₂, hU₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        exact hCell_disj hU₁ hU₂ fun h ↦ huv (congrArg Cell h))
      (by rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image]
          ext x; simp only [Set.mem_sUnion, Set.mem_image, Finset.mem_coe]
          simpa [Set.mem_iUnion] using Set.ext_iff.mp hCell_univ x)
  have hξ_meas : ∀ C ∈ ξ.parts, MeasurableSet C := fun C hC ↦ by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hC).2
    exact hCell_meas U hU
  have hξ_ref : IsCoverRefinement (ξ.parts : Set (Set X)) 𝒰 := fun C hC ↦ by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_coe.mp hC)).2
    exact ⟨U, h𝒰_fin.mem_toFinset.mp hU, hCell_sub U hU⟩
  let Rest : Set X := T.covered \ ⋃ s : Fin K, T.base s
  let groupA : Finset (Set X) := Finset.univ.biUnion T.pieces
  let groupC : Finset (Set X) := ξ.parts.image fun C ↦ T.coveredᶜ ∩ C
  let allΨ : Finset (Set X) := insert Rest (groupA ∪ groupC)
  have hbase_sub_tower : ∀ s : Fin K, T.base s ⊆ T.tower s := fun s x hx ↦
    Set.mem_iUnion.mpr ⟨⟨0, T.height_pos s⟩, hx⟩
  have hallΨ_disj : (allΨ : Set (Set X)).PairwiseDisjoint id := by
    intro X₁ hX₁ X₂ hX₂ hne
    have hRest_A : ∀ Z ∈ groupA, Disjoint Rest Z := fun Z hZ ↦ by
      obtain ⟨s, -, hZs⟩ := Finset.mem_biUnion.mp hZ
      exact Set.disjoint_left.mpr fun _ hxR hxZ ↦
        hxR.2 (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion₂.mpr ⟨Z, hZs, hxZ⟩⟩)
    have hRest_C : ∀ Z ∈ groupC, Disjoint Rest Z := fun Z hZ ↦ by
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hZ
      exact Set.disjoint_left.mpr fun _ hxR hxC ↦ hxC.1 hxR.1
    have hA_C : ∀ Z₁ ∈ groupA, ∀ Z₂ ∈ groupC, Disjoint Z₁ Z₂ := fun Z₁ hZ₁ Z₂ hZ₂ ↦ by
      obtain ⟨s, -, hZs⟩ := Finset.mem_biUnion.mp hZ₁
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hZ₂
      exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦
        hx2.1 (Set.mem_iUnion.mpr ⟨s, hbase_sub_tower s (Set.mem_iUnion₂.mpr ⟨Z₁, hZs, hx1⟩)⟩)
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hX₁) with rfl | h1' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hX₂) with rfl | h2'
    · exact absurd rfl hne
    · rcases Finset.mem_union.mp h2' with h2A | h2C
      · exact hRest_A _ h2A
      · exact hRest_C _ h2C
    · rcases Finset.mem_union.mp h1' with h1A | h1C
      · exact (hRest_A _ h1A).symm
      · exact (hRest_C _ h1C).symm
    · rcases Finset.mem_union.mp h1' with h1A | h1C <;>
        rcases Finset.mem_union.mp h2' with h2A | h2C
      · obtain ⟨s₁, -, hP₁⟩ := Finset.mem_biUnion.mp h1A
        obtain ⟨s₂, -, hP₂⟩ := Finset.mem_biUnion.mp h2A
        by_cases hs : s₁ = s₂
        · subst hs; exact T.pieces_disj s₁ hP₁ hP₂ hne
        · exact (T.towers_disj hs).mono
            (fun _ hx ↦ hbase_sub_tower s₁ (Set.mem_iUnion₂.mpr ⟨X₁, hP₁, hx⟩))
            (fun _ hx ↦ hbase_sub_tower s₂ (Set.mem_iUnion₂.mpr ⟨X₂, hP₂, hx⟩))
      · exact hA_C _ h1A _ h2C
      · exact (hA_C _ h2A _ h1C).symm
      · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp h1C
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp h2C
        exact (ξ.disjoint hC₁ hC₂ fun h ↦ hne (congrArg _ h)).mono
          Set.inter_subset_right Set.inter_subset_right
  have hallΨ_univ : (⋃ Z ∈ allΨ, Z) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hcov : x ∈ T.covered
    · by_cases hb : x ∈ ⋃ s : Fin K, T.base s
      · obtain ⟨s, hxs⟩ := Set.mem_iUnion.mp hb
        obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp hxs
        exact Set.mem_iUnion₂.mpr ⟨P, Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hP⟩)), hxP⟩
      · exact Set.mem_iUnion₂.mpr ⟨Rest, Finset.mem_insert_self _ _, hcov, hb⟩
    · obtain ⟨C, hC, hxC⟩ := exists_atom_mem_parts' ξ x
      exact Set.mem_iUnion₂.mpr ⟨T.coveredᶜ ∩ C, Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC)), hcov, hxC⟩
  let Ψ : Finpartition (Set.univ : Set X) :=
    Finpartition.ofErase allΨ (Finset.supIndep_iff_pairwiseDisjoint.mpr hallΨ_disj)
      (by rw [Finset.sup_id_set_eq_sUnion]; simpa [Set.sUnion_eq_biUnion] using hallΨ_univ)
  have hΨ_meas : ∀ Z ∈ Ψ.parts, MeasurableSet Z := fun Z hZ ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_erase.mp hZ).2 with rfl | hZ'
    · exact T.measurableSet_covered.diff (MeasurableSet.iUnion T.measurableSet_base)
    · rcases Finset.mem_union.mp hZ' with hZA | hZC
      · obtain ⟨s, -, hP⟩ := Finset.mem_biUnion.mp hZA; exact T.pieces_meas s Z hP
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hZC
        exact T.measurableSet_covered.compl.inter (hξ_meas C hC)
  let M : ℕ := (∑ s : Fin K, T.height s) + 1
  have hheight_lt_M : ∀ s : Fin K, T.height s < M := fun s ↦
    Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s))
  have hsame_dynRef : ∀ {P : Finpartition (Set.univ : Set X)} {N : ℕ} {A : Set X},
      A ∈ (P.dynamicalRefinement e N).parts → ∀ {x y : X}, x ∈ A → y ∈ A →
      ∀ {t : ℕ}, t < N → ∀ {Z : Set X}, Z ∈ P.parts →
      ((e : X → X)^[t] x ∈ Z ↔ (e : X → X)^[t] y ∈ Z) := by
    intro P N A hA x y hx hy t ht Z hZ
    obtain ⟨C, hC, hAC⟩ := exists_subset_preimage_of_mem_dynRef' ht hA
    constructor <;> intro hmem
    · have hCZ : C = Z := by
        by_contra hne; exact Set.disjoint_left.mp (P.disjoint hC hZ hne) (hAC hx) hmem
      exact hCZ ▸ hAC hy
    · have hCZ : C = Z := by
        by_contra hne; exact Set.disjoint_left.mp (P.disjoint hC hZ hne) (hAC hy) hmem
      exact hCZ ▸ hAC hx
  have href_NM : ∀ N ≥ M,
      Ψ.dynamicalRefinement e N ⊓ ξ.dynamicalRefinement e M ≤ ξ.dynamicalRefinement e N := by
    intro N hNM B hB
    obtain ⟨hb_ne, B₁, B₂, ⟨hB₁, hB₂⟩, rfl⟩ := by
      simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hB
    obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hb_ne
    obtain ⟨D, hD, hx₀D⟩ := exists_atom_mem_parts' (ξ.dynamicalRefinement e N) x₀
    refine ⟨D, hD, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
    have hmem_dyn : ∀ {n : ℕ} {x' y' : X} {D' : Set X},
        D' ∈ (ξ.dynamicalRefinement e n).parts → x' ∈ D' →
        (∀ t < n, ∀ C ∈ ξ.parts, (e : X → X)^[t] x' ∈ C → (e : X → X)^[t] y' ∈ C) → y' ∈ D' := by
      intro n
      induction n with
      | zero =>
        intro _ y' D' hD' _ _
        rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD')]
        exact Set.mem_univ y'
      | succ n' ih =>
        intro x' y' D' hD' hx' hall
        rw [Finpartition.dynamicalRefinement_succ] at hD'
        obtain ⟨_, C₀, B', ⟨hC₀, _, hB'⟩, rfl⟩ := by
          simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hD'
        refine ⟨hall 0 (Nat.zero_lt_succ n') C₀ hC₀ hx'.1, ?_⟩
        change (e : X → X) y' ∈ B'
        refine ih hB' hx'.2 fun t ht C hC htx ↦ ?_
        have htx' : (e : X → X)^[t + 1] x' ∈ C := by simpa [Function.iterate_succ_apply] using htx
        simpa [Function.iterate_succ_apply] using hall (t + 1) (Nat.succ_lt_succ ht) C hC htx'
    refine hmem_dyn hD hx₀D fun t ht C hC htx₀ ↦ ?_
    have hlinv : Function.LeftInverse (e.symm : X → X) (e : X → X) := e.left_inv
    by_cases htM : t < M
    · exact (hsame_dynRef hB₂ hx₀₂ hy₂ htM hC).mp htx₀
    · have hMt : M ≤ t := not_lt.mp htM
      by_cases hcov_t : (e : X → X)^[t] x₀ ∈ T.covered
      · obtain ⟨⟨s, P, j⟩, hxα⟩ := Set.mem_iUnion.mp (hRung_union.symm ▸ hcov_t)
        have hj_le_t : j.val ≤ t := le_trans (le_of_lt (j.isLt.trans (hheight_lt_M s))) hMt
        have hstep_x₀ : (e : X → X)^[t - j.val] x₀ ∈ P.val := by
          have heq : (e : X → X)^[t] x₀ = (e : X → X)^[j.val] ((e : X → X)^[t - j.val] x₀) := by
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hj_le_t]
          have h1 : (e.symm : X → X)^[j.val] ((e : X → X)^[t] x₀) ∈ P.val := hxα
          rwa [heq, hlinv.iterate j.val ((e : X → X)^[t - j.val] x₀)] at h1
        have hP_ne : P.val ≠ ⊥ := Set.ne_empty_iff_nonempty.mpr ⟨_, hstep_x₀⟩
        have hP_Ψ : P.val ∈ Ψ.parts := Finset.mem_erase.mpr ⟨hP_ne, Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, P.property⟩))⟩
        have hstep_y : (e : X → X)^[t - j.val] y ∈ P.val :=
          (hsame_dynRef hB₁ hx₀₁ hy₁ (by omega : t - j.val < N) hP_Ψ).mp hstep_x₀
        have hyα : (e : X → X)^[t] y ∈ Rung ⟨s, P, j⟩ := by
          change (e.symm : X → X)^[j.val] ((e : X → X)^[t] y) ∈ P.val
          have heq : (e : X → X)^[t] y = (e : X → X)^[j.val] ((e : X → X)^[t - j.val] y) := by
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hj_le_t]
          rw [heq, hlinv.iterate j.val ((e : X → X)^[t - j.val] y)]
          exact hstep_y
        let U := T.word s P j
        have hxCell : (e : X → X)^[t] x₀ ∈ Cell U :=
          Or.inl (Set.mem_iUnion₂.mpr ⟨⟨s, P, j⟩, rfl, hxα⟩)
        have hyCell : (e : X → X)^[t] y ∈ Cell U :=
          Or.inl (Set.mem_iUnion₂.mpr ⟨⟨s, P, j⟩, rfl, hyα⟩)
        have hCell_ne : Cell U ≠ ⊥ := Set.ne_empty_iff_nonempty.mpr ⟨_, hxCell⟩
        have hCell_ξ : Cell U ∈ ξ.parts := Finset.mem_erase.mpr
          ⟨hCell_ne, Finset.mem_image_of_mem Cell (h𝒰_fin.mem_toFinset.mpr (T.word_mem s P j))⟩
        have hC_eq : Cell U = C := by
          by_contra hne; exact Set.disjoint_left.mp (ξ.disjoint hCell_ξ hC hne) hxCell htx₀
        exact hC_eq ▸ hyCell
      · have hZ_mem : (e : X → X)^[t] x₀ ∈ T.coveredᶜ ∩ C := ⟨hcov_t, htx₀⟩
        have hZ_ne : T.coveredᶜ ∩ C ≠ ⊥ := Set.ne_empty_iff_nonempty.mpr ⟨_, hZ_mem⟩
        have hZ_Ψ : T.coveredᶜ ∩ C ∈ Ψ.parts := Finset.mem_erase.mpr ⟨hZ_ne,
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC))⟩
        exact ((hsame_dynRef hB₁ hx₀₁ hy₁ ht hZ_Ψ).mp hZ_mem).2
  have hξ_le_Ψ : dynamicalPartitionEntropy e μ ξ ≤ partitionEntropy μ Ψ := by
    have hΨN_le : ∀ N : ℕ,
        partitionEntropy μ (Ψ.dynamicalRefinement e N) ≤ (N : ℝ) * partitionEntropy μ Ψ := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finpartition.dynamicalRefinement_succ]
        have h1 : ∀ A ∈ (Ψ.dynamicalRefinement e n).parts, MeasurableSet A :=
          fun _ ↦ Ψ.measurableSet_of_mem_dynamicalRefinement hΨ_meas e.measurable n
        have h2 : ∀ A ∈ ((Ψ.dynamicalRefinement e n).preimage e).parts, MeasurableSet A :=
          fun _ ↦ Finpartition.measurableSet_of_mem_preimage h1 e.measurable
        calc partitionEntropy μ (Ψ ⊓ (Ψ.dynamicalRefinement e n).preimage e)
            ≤ partitionEntropy μ Ψ +
              partitionEntropy μ ((Ψ.dynamicalRefinement e n).preimage e) :=
              partitionEntropy_inf_le_add hΨ_meas h2
          _ = partitionEntropy μ Ψ + partitionEntropy μ (Ψ.dynamicalRefinement e n) := by
              rw [he_mp.partitionEntropy_preimage h1]
          _ ≤ partitionEntropy μ Ψ + (n : ℝ) * partitionEntropy μ Ψ := by linarith
          _ = ((n + 1 : ℕ) : ℝ) * partitionEntropy μ Ψ := by push_cast; ring
    have htend : Tendsto (fun N : ℕ ↦
        partitionEntropy μ Ψ + partitionEntropy μ (ξ.dynamicalRefinement e M) / (N : ℝ))
        atTop (𝓝 (partitionEntropy μ Ψ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at htend
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (max M 1)] with N hN
    have hNM : M ≤ N := (le_max_left _ _).trans hN
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hinf_meas : ∀ Z ∈ (Ψ.dynamicalRefinement e N ⊓ ξ.dynamicalRefinement e M).parts,
        MeasurableSet Z := fun _ ↦ Finpartition.measurableSet_of_mem_inf
      (fun _ ↦ Ψ.measurableSet_of_mem_dynamicalRefinement hΨ_meas e.measurable N)
      (fun _ ↦ ξ.measurableSet_of_mem_dynamicalRefinement hξ_meas e.measurable M)
    have hHN : partitionEntropy μ (ξ.dynamicalRefinement e N) ≤
        (N : ℝ) * partitionEntropy μ Ψ + partitionEntropy μ (ξ.dynamicalRefinement e M) := by
      have h1 := partitionEntropy_anti (μ := μ) hinf_meas (href_NM N hNM)
      have h2 := partitionEntropy_inf_le_add (μ := μ)
        (fun _ ↦ Ψ.measurableSet_of_mem_dynamicalRefinement hΨ_meas e.measurable N)
        (fun _ ↦ ξ.measurableSet_of_mem_dynamicalRefinement hξ_meas e.measurable M)
      have h3 := hΨN_le N
      linarith
    have hbnd : BddBelow ((fun k : ℕ ↦
        partitionEntropy μ (ξ.dynamicalRefinement e k) / (k : ℝ)) '' Set.Ici 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨k, _, rfl⟩
      exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)
    calc dynamicalPartitionEntropy e μ ξ
        ≤ partitionEntropy μ (ξ.dynamicalRefinement e N) / (N : ℝ) := by
          rw [dynamicalPartitionEntropy_def]; exact csInf_le hbnd ⟨N, hN1, rfl⟩
      _ ≤ ((N : ℝ) * partitionEntropy μ Ψ +
            partitionEntropy μ (ξ.dynamicalRefinement e M)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hHN hN_pos.le
      _ = partitionEntropy μ Ψ + partitionEntropy μ (ξ.dynamicalRefinement e M) / (N : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne']
  have hΨ_sum_le : partitionEntropy μ Ψ ≤
      (∑ s : Fin K, ∑ P ∈ T.pieces s, Real.negMulLog (μ.real P)) +
      Real.negMulLog (μ.real Rest) +
      ∑ Z ∈ groupC, Real.negMulLog (μ.real Z) := by
    rw [partitionEntropy_def]
    have hnn : ∀ Z : Set X, 0 ≤ Real.negMulLog (μ.real Z) := fun _ ↦
      Real.negMulLog_nonneg measureReal_nonneg
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have h1 : ∑ Z ∈ Ψ.parts, Real.negMulLog (μ.real Z) ≤
        ∑ Z ∈ allΨ, Real.negMulLog (μ.real Z) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ⊥ allΨ) fun Z _ _ ↦ hnn Z
    have h2 := finset_sum_insert_le_nonneg Rest (groupA ∪ groupC)
      (fun Z ↦ Real.negMulLog (μ.real Z)) (hnn Rest)
    have h3 := finset_sum_union_le_nonneg groupA groupC (fun Z ↦ Real.negMulLog (μ.real Z)) hnn
    have h4 := finset_sum_biUnion_le_nonneg Finset.univ T.pieces
      (fun Z ↦ Real.negMulLog (μ.real Z)) hnn
    linarith
  have hbase_sum : ∀ s : Fin K, ∑ P ∈ T.pieces s, μ.real P = μ.real (T.base s) := fun s ↦
    (measureReal_biUnion_finset (T.pieces_disj s) (T.pieces_meas s)).symm
  have htower_meas_eq : ∀ s : Fin K,
      μ.real (T.tower s) = (T.height s : ℝ) * μ.real (T.base s) := by
    intro s
    have hmp_symm : MeasurePreserving e.symm μ μ := he_mp.symm e
    have hdisj_rungs :
        ((Finset.univ : Finset (Fin (T.height s))) : Set (Fin (T.height s))).PairwiseDisjoint
        (fun j : Fin (T.height s) ↦ (e.symm : X → X)^[j.val] ⁻¹' T.base s) :=
      fun _ _ _ _ hne ↦ T.base_returnFree s hne
    have hmeas_rungs : ∀ j ∈ (Finset.univ : Finset (Fin (T.height s))),
        MeasurableSet ((e.symm : X → X)^[j.val] ⁻¹' T.base s) := fun j _ ↦
      e.symm.measurable.iterate j.val (T.measurableSet_base s)
    have hbi := measureReal_biUnion_finset (μ := μ) hdisj_rungs hmeas_rungs
    have heq_u : (⋃ j ∈ (Finset.univ : Finset (Fin (T.height s))),
        (e.symm : X → X)^[j.val] ⁻¹' T.base s) = T.tower s := by
      ext x; simp [PaintedTowerFamily.tower]
    rw [heq_u] at hbi
    have hcongr : ∑ j : Fin (T.height s), μ.real ((e.symm : X → X)^[j.val] ⁻¹' T.base s) =
        ∑ _j : Fin (T.height s), μ.real (T.base s) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hpre := (hmp_symm.iterate j.val).measure_preimage
          (T.measurableSet_base s).nullMeasurableSet
        simp [Measure.real, hpre]
    rw [hbi, hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcov_sum_le1 : ∑ s : Fin K, (T.height s : ℝ) * μ.real (T.base s) ≤ 1 := by
    have hdisj_tow : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint T.tower :=
      fun _ _ _ _ hne ↦ T.towers_disj hne
    have hmeas_tow : ∀ s ∈ (Finset.univ : Finset (Fin K)), MeasurableSet (T.tower s) :=
      fun s _ ↦ T.measurableSet_tower s
    have hbi := measureReal_biUnion_finset (μ := μ) hdisj_tow hmeas_tow
    have heq_c : (⋃ s ∈ (Finset.univ : Finset (Fin K)), T.tower s) = T.covered := by
      ext x; simp [PaintedTowerFamily.covered]
    rw [heq_c] at hbi
    calc ∑ s : Fin K, (T.height s : ℝ) * μ.real (T.base s)
        = ∑ s : Fin K, μ.real (T.tower s) := Finset.sum_congr rfl fun s _ ↦ (htower_meas_eq s).symm
      _ = μ.real T.covered := hbi.symm
      _ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hGroupA_le : ∑ s : Fin K, ∑ P ∈ T.pieces s, Real.negMulLog (μ.real P) ≤
      c + ∑ s : Fin K, Real.negMulLog (μ.real (T.base s)) := by
    have hstep1 : ∑ s : Fin K, ∑ P ∈ T.pieces s, Real.negMulLog (μ.real P) ≤
        ∑ s : Fin K, (c * ((T.height s : ℝ) * μ.real (T.base s)) +
          Real.negMulLog (μ.real (T.base s))) :=
      Finset.sum_le_sum fun s _ ↦ by
        have h := sum_negMulLog_le_mul_add_negMulLog (μ := μ) (T.pieces s) (hcard s)
        rw [hbase_sum s] at h
        have heq_r : μ.real (T.base s) * (c * (T.height s : ℝ)) +
            Real.negMulLog (μ.real (T.base s)) =
            c * ((T.height s : ℝ) * μ.real (T.base s)) + Real.negMulLog (μ.real (T.base s)) := by
          ring
        exact h.trans_eq heq_r
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep1
    have hmul_c : c * ∑ s : Fin K, (T.height s : ℝ) * μ.real (T.base s) ≤ c :=
      (mul_le_mul_of_nonneg_left hcov_sum_le1 hc).trans_eq (mul_one c)
    linarith
  have hGroupC_sum : ∑ Z ∈ groupC, μ.real Z = μ.real T.coveredᶜ := by
    have hdisjC : (groupC : Set (Set X)).PairwiseDisjoint id := fun Z₁ h₁ Z₂ h₂ hne ↦ by
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp h₂
      exact (ξ.disjoint hC₁ hC₂ fun h ↦ hne (congrArg _ h)).mono
        Set.inter_subset_right Set.inter_subset_right
    have hmeasC : ∀ Z ∈ groupC, MeasurableSet Z := fun Z hZ ↦ by
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hZ
      exact T.measurableSet_covered.compl.inter (hξ_meas C hC)
    have hunionC : (⋃ Z ∈ groupC, Z) = T.coveredᶜ := by
      refine Set.Subset.antisymm (Set.iUnion₂_subset fun Z hZ ↦ by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hZ; exact Set.inter_subset_left) fun x hxc ↦ ?_
      obtain ⟨C, hC, hxC⟩ := exists_atom_mem_parts' ξ x
      exact Set.mem_iUnion₂.mpr ⟨T.coveredᶜ ∩ C, Finset.mem_image_of_mem _ hC, hxc, hxC⟩
    have hbi := measureReal_biUnion_finset (μ := μ) (f := id) hdisjC hmeasC
    simpa only [id_eq, hunionC] using hbi.symm
  have hGroupC_card : (groupC.card : ℝ) ≤ Real.exp (Real.log (max Ulist.card 1)) := by
    rw [Real.exp_log (by positivity)]
    have hc1 : groupC.card ≤ Ulist.card :=
      Finset.card_image_le.trans ((Finset.card_le_card (Finset.erase_subset _ _)).trans
        Finset.card_image_le)
    exact_mod_cast hc1.trans (le_max_left _ _)
  have hGroupC_le : ∑ Z ∈ groupC, Real.negMulLog (μ.real Z) ≤
      μ.real T.coveredᶜ * Real.log (max Ulist.card 1) + Real.negMulLog (μ.real T.coveredᶜ) := by
    have h1 := sum_negMulLog_le_mul_add_negMulLog (μ := μ) groupC hGroupC_card
    rwa [hGroupC_sum] at h1
  refine ⟨ξ, hξ_meas, hξ_ref, ?_⟩
  linarith [hξ_le_Ψ, hΨ_sum_le, hGroupA_le, hGroupC_le]

end RokhlinPainting

end MeasureTheory
