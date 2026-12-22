module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import PaperLib.Probability.Ergodic.ErgodicDecomposition

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Ergodic Disintegration of Partition Entropy and Open-Cover Measure Entropy

Jacobs' ergodic disintegration for Kolmogorov–Sinai partition entropy, the
Huang–Maass–Romagnoli–Ye (HMRY) ergodic disintegration for open-cover measure entropy, and the
finite-convex-combination ergodic approximation lemma.

## Main declarations

- `MeasureTheory.MeasurePreserving.dynamicalPartitionEntropy_eq_sum_cond_of_invariants`
- `MeasureTheory.measurable_invariants_dynamicalPartitionEntropy_ergodicComponent`,
  `MeasureTheory.integrable_dynamicalPartitionEntropy_ergodicComponent`
- `MeasureTheory.MeasurePreserving.dynamicalPartitionEntropy_eq_integral_ergodicComponent`,
  `MeasureTheory.MeasurePreserving.setIntegral_dynamicalPartitionEntropy_ergodicComponent`
- `MeasureTheory.openCoverMeasureEntropy`, `MeasureTheory.openCoverMeasureEntropy_def`,
  `MeasureTheory.openCoverMeasureEntropy_nonneg`,
  `MeasureTheory.openCoverMeasureEntropy_le_dynamicalPartitionEntropy`,
  `MeasureTheory.openCoverMeasureEntropy_le_log_card`
- `MeasureTheory.integrable_openCoverMeasureEntropy_ergodicComponent`,
  `MeasureTheory.MeasurePreserving.openCoverMeasureEntropy_eq_integral_ergodicComponent`
- `MeasureTheory.MeasurePreserving.exists_finset_convex_comb_ergodic_openCoverMeasureEntropy_le`
- `MeasureTheory.exists_nontrivial_openCoverMeasureEntropy_zero_and_pos`
-/

@[expose] public section

open Filter Finset Function Set ProbabilityTheory
open scoped ENNReal MeasureTheory Topology symmDiff

namespace MeasureTheory

section Helpers
variable {Ω : Type*}
private def disjointifyFin {m : ℕ} (f : Fin m → Set Ω) (r : Fin m) : Set Ω :=
  f r \ ⋃ (s : Fin m) (_ : s < r), f s

private lemma disjointifyFin_subset {m : ℕ} (f : Fin m → Set Ω) (r : Fin m) :
    disjointifyFin f r ⊆ f r := Set.sdiff_subset

private lemma disjointifyFin_pairwiseDisjoint {m : ℕ} (f : Fin m → Set Ω) :
    Pairwise (Disjoint on disjointifyFin f) := fun r₁ r₂ hne ↦ by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hx₁.1⟩)
  · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hgt, hx₂.1⟩)

private lemma iUnion_disjointifyFin {m : ℕ} (f : Fin m → Set Ω) :
    (⋃ r : Fin m, disjointifyFin f r) = ⋃ r : Fin m, f r := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_mono (disjointifyFin_subset f)) fun x hx ↦ ?_
  have hex : ∃ n : ℕ, ∃ hn : n < m, x ∈ f ⟨n, hn⟩ :=
    let ⟨r, hr⟩ := Set.mem_iUnion.mp hx; ⟨r.val, r.isLt, hr⟩
  refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
  simp only [Set.mem_iUnion, not_exists]
  exact fun s hs hxs ↦ Nat.not_lt.mpr (Nat.find_min' hex ⟨s.isLt, hxs⟩) hs

private lemma disjointifyFin_mem_algebra {m : ℕ} {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    {f : Fin m → Set Ω} (hf : ∀ r, f r ∈ 𝒜) (r : Fin m) : disjointifyFin f r ∈ 𝒜 := by
  classical
  refine h𝒜.sdiff_mem (hf r) ?_
  rw [show (⋃ (s : Fin m) (_ : s < r), f s) = ⋃ s ∈ Finset.univ.filter (· < r), f s by ext; simp]
  exact h𝒜.biUnion_mem (Finset.univ.filter (· < r)) fun s _ ↦ hf s

private noncomputable def finpartitionOfDisjoint {ι : Type*} [Fintype ι] (F : ι → Set Ω)
    (hdisj : Pairwise (Disjoint on F)) (huniv : (⋃ i : ι, F i) = Set.univ) :
    Finpartition (Set.univ : Set Ω) := by
  classical
  exact Finpartition.ofErase (Finset.univ.image F)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
      exact hdisj fun h ↦ hst (congrArg F h))
    (by rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.sUnion_range, huniv])

private lemma mem_parts_finpartitionOfDisjoint {ι : Type*} [Fintype ι] {F : ι → Set Ω}
    {hdisj : Pairwise (Disjoint on F)} {huniv : (⋃ i : ι, F i) = Set.univ} {E : Set Ω}
    (hE : E ∈ (finpartitionOfDisjoint F hdisj huniv).parts) : ∃ i : ι, F i = E := by
  classical
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hE).2; exact ⟨i, rfl⟩

private lemma sum_parts_finpartitionOfDisjoint {ι : Type*} [Fintype ι] {F : ι → Set Ω}
    {hdisj : Pairwise (Disjoint on F)} {huniv : (⋃ i : ι, F i) = Set.univ}
    (g : Set Ω → ℝ) (hg : g ∅ = 0) :
    ∑ E ∈ (finpartitionOfDisjoint F hdisj huniv).parts, g E = ∑ i : ι, g (F i) := by
  classical
  have heq : (finpartitionOfDisjoint F hdisj huniv).parts =
      (Finset.univ.filter fun i ↦ F i ≠ ∅).image F := by
    ext E
    change E ∈ (Finset.univ.image F).erase ∅ ↔ E ∈ (Finset.univ.filter fun i ↦ F i ≠ ∅).image F
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hE, i, h⟩ ↦ ⟨i, h ▸ hE, h⟩, fun ⟨i, hne, h⟩ ↦ ⟨h ▸ hne, i, h⟩⟩
  have hinj : Set.InjOn F ↑(Finset.univ.filter fun i ↦ F i ≠ ∅) := fun i h₁ j h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne; have hd : Disjoint (F i) (F j) := hdisj hne; rw [h12] at hd
    exact h₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hd)
  rw [heq, Finset.sum_image hinj]; symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ F i ≠ ∅),
    Finset.sum_eq_zero (s := Finset.univ.filter fun i ↦ ¬F i ≠ ∅) fun i hi ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp hi).2, hg], add_zero]

private noncomputable def binUnit (N : ℕ) (x : ℝ) : Fin (N + 1) :=
  ⟨min N ⌊(N : ℝ) * x⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

private lemma binUnit_bounds {N : ℕ} (hN : 0 < N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((binUnit N x).val : ℝ) / N ≤ x ∧ x ≤ (((binUnit N x).val : ℝ) + 1) / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  dsimp only [binUnit]; rcases le_or_gt N ⌊(N : ℝ) * x⌋₊ with hge | hlt
  · rw [min_eq_left hge]
    have hfl : (N : ℝ) ≤ (N : ℝ) * x := (Nat.cast_le.mpr hge).trans (Nat.floor_le (by positivity))
    rw [show x = 1 from le_antisymm hx1 (by nlinarith), div_self hNr.ne']
    exact ⟨le_rfl, (one_le_div hNr).mpr (by linarith)⟩
  · rw [min_eq_right hlt.le, div_le_iff₀ hNr, le_div_iff₀ hNr, mul_comm _ (N : ℝ)]
    exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩

private lemma measurable_binUnit {m : MeasurableSpace Ω} (N : ℕ) {f : Ω → ℝ}
    (hf : Measurable[m] f) : @Measurable Ω (Fin (N + 1)) m ⊤ (fun ω ↦ binUnit N (f ω)) := by
  intro s _
  have hpre : (fun ω ↦ binUnit N (f ω)) ⁻¹' s =
      ⋃ c ∈ s, (fun ω ↦ min N ⌊(N : ℝ) * f ω⌋₊) ⁻¹' {c.val} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨binUnit N (f ω), h, rfl⟩,
      fun ⟨c, hc, hval⟩ ↦ by convert hc; exact Fin.ext hval⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun c _ ↦
    ((measurable_from_top (f := fun k : ℕ ↦ min N k)).comp
      (Nat.measurable_floor.comp (measurable_const.mul hf))) (measurableSet_singleton c.val)

private lemma measurable_range_inf' {m : MeasurableSpace Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ k, Measurable[m] (f k)) (K : ℕ) :
    Measurable[m] (fun ω ↦ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one (f · ω)) := by
  induction K with
  | zero => simpa using hf 0
  | succ K ih =>
    have heq : (fun ω ↦ (Finset.range (K + 2)).inf' Finset.nonempty_range_add_one (f · ω)) =
        fun ω ↦ min (f (K + 1) ω)
          ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one (f · ω)) := by
      ext ω; refine le_antisymm
        (le_min (Finset.inf'_le _ (by simp)) (Finset.le_inf' _ _ fun k hk ↦
          Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))))
        (Finset.le_inf' _ _ fun k hk ↦ ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with h | rfl
      · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr h))
      · exact min_le_left _ _
    rw [heq]; exact (hf (K + 1)).min ih

private lemma sum_parts_inf_real (P Q : Finpartition (Set.univ : Set Ω)) (g : Set Ω → ℝ)
    (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  classical
  have hdisj : ((P.parts ×ˢ Q.parts : Finset (Set Ω × Set Ω)) :
      Set (Set Ω × Set Ω)).PairwiseDisjoint (fun bc ↦ bc.1 ∩ bc.2) := fun bc₁ h₁ bc₂ h₂ hne ↦ by
    rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
    · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
        Set.inter_subset_left Set.inter_subset_left
    · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
        fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
  have heq : (P ⊓ Q).parts = ((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅).image
      (fun bc ↦ bc.1 ∩ bc.2) := by
    ext C; simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty,
      Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hC, bc, hbc, h⟩ ↦ ⟨bc, ⟨hbc, h ▸ hC⟩, h⟩,
      fun ⟨bc, ⟨hbc, hne⟩, h⟩ ↦ ⟨h ▸ hne, bc, hbc, h⟩⟩
  have hinj : Set.InjOn (fun bc : Set Ω × Set Ω ↦ bc.1 ∩ bc.2)
      ↑((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅) := fun bc₁ h₁ bc₂ h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne; have hd : Disjoint (bc₁.1 ∩ bc₁.2) (bc₂.1 ∩ bc₂.2) := hdisj h₁.1 h₂.1 hne
    dsimp only at h12; rw [h12] at hd; exact h₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hd)
  rw [heq, Finset.sum_image hinj, ← Finset.sum_product']; symm
  rw [← Finset.sum_filter_add_sum_filter_not (P.parts ×ˢ Q.parts) (fun bc ↦ bc.1 ∩ bc.2 ≠ ∅),
    Finset.sum_eq_zero (s := (P.parts ×ˢ Q.parts).filter fun bc ↦ ¬bc.1 ∩ bc.2 ≠ ∅) fun bc hbc ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp hbc).2, hg], add_zero]

end Helpers
section FiniteInvariantDecomposition
variable {Ω : Type*} [MeasurableSpace Ω]
private lemma sum_measureReal_inter_parts {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {B : Set Ω} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private lemma cond_real_apply {μ : Measure Ω} {E A : Set Ω}
    (hE : MeasurableSet E) :
    (ProbabilityTheory.cond μ E).real A = μ.real (A ∩ E) / μ.real E := by
  rw [Measure.real, ProbabilityTheory.cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, ← Measure.real, div_eq_inv_mul, Set.inter_comm]

private lemma isProbabilityMeasure_cond_of_ne_zero {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set Ω}
    (hE0 : μ E ≠ 0) : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
  ⟨by rw [ProbabilityTheory.cond, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hE0 (measure_ne_top μ E)]⟩

private lemma measurePreserving_cond_of_invariants {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {E : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.invariants T] E) :
    MeasurePreserving T (ProbabilityTheory.cond μ E) (ProbabilityTheory.cond μ E) := by
  refine ⟨hT.measurable, ?_⟩
  ext A hA
  have hpre : E ∩ T ⁻¹' A = T ⁻¹' (E ∩ A) := by rw [Set.preimage_inter, hE.2]
  rw [Measure.map_apply hT.measurable hA, ProbabilityTheory.cond_apply hE.1,
    ProbabilityTheory.cond_apply hE.1, hpre,
    hT.measure_preimage (hE.1.inter hA).nullMeasurableSet]

private lemma condPartitionEntropy_eq_sum_cond {μ : Measure Ω} [IsFiniteMeasure μ]
    {P Q : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ E ∈ Q.parts, MeasurableSet E) :
    condPartitionEntropy μ P Q =
      ∑ E ∈ Q.parts, μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) P := by
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    sum_parts_inf_real P Q _ (by simp), Finset.sum_comm]
  have hterm (E : Set Ω) (hE : E ∈ Q.parts) :
      ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ E)) =
        Real.negMulLog (μ.real E) +
          μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) P := by
    rw [partitionEntropy_def, Finset.mul_sum]
    by_cases hE0 : μ.real E = 0
    · have hAE0 (A : Set Ω) : μ.real (A ∩ E) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hE0) measureReal_nonneg
      simp [hE0, hAE0]
    · have hexp (A : Set Ω) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ E)) =
          (μ.real (A ∩ E) / μ.real E) * Real.negMulLog (μ.real E) +
            μ.real E * Real.negMulLog ((ProbabilityTheory.cond μ E).real A) := by
        rw [cond_real_apply (hQ E hE)]
        conv_lhs => rw [show μ.real (A ∩ E) = μ.real E * (μ.real (A ∩ E) / μ.real E) from
          (mul_div_cancel₀ _ hE0).symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        sum_measureReal_inter_parts hP (hQ E hE), div_self hE0, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left]

private lemma condPartitionEntropy_eq_double_sum {ν : Measure Ω} [IsFiniteMeasure ν]
    {P Q : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ C ∈ Q.parts, MeasurableSet C) : condPartitionEntropy ν P Q =
      ∑ A ∈ P.parts, ∑ C ∈ Q.parts, ν.real C * Real.negMulLog (ν.real (A ∩ C) / ν.real C) := by
  rw [condPartitionEntropy_eq_sum_cond hP hQ]
  have h1 : ∑ C ∈ Q.parts, ν.real C * partitionEntropy (ProbabilityTheory.cond ν C) P =
      ∑ C ∈ Q.parts, ∑ A ∈ P.parts, ν.real C * Real.negMulLog (ν.real (A ∩ C) / ν.real C) :=
    Finset.sum_congr rfl fun C hC ↦ by
      rw [partitionEntropy_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ ↦ by rw [cond_real_apply (hQ C hC)]
  rw [h1, Finset.sum_comm]

/-- **Finite invariant-partition decomposition of dynamical partition entropy**: for any
measure-preserving transformation $T$ of a probability space, measurable finite partition $P$, and
finite $T$-invariant measurable partition $Q$,
$h_\mu(T, P) = \sum_{E \in Q} \mu_{\mathbb{R}}(E)\, h_{\mu[\cdot \mid E]}(T, P)$. -/
theorem MeasurePreserving.dynamicalPartitionEntropy_eq_sum_cond_of_invariants
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {P Q : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ E ∈ Q.parts, MeasurableSet[MeasurableSpace.invariants T] E) :
    dynamicalPartitionEntropy T μ P =
      ∑ E ∈ Q.parts, μ.real E * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P := by
  have hQ_meas : ∀ E ∈ Q.parts, MeasurableSet E := fun E hE ↦ (hQ E hE).1
  have hlim_sum : Tendsto (fun n : ℕ ↦
      condPartitionEntropy μ (P.dynamicalRefinement T n) Q / (n : ℝ)) atTop
      (𝓝 (∑ E ∈ Q.parts,
        μ.real E * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P)) := by
    refine (tendsto_finsetSum Q.parts fun E hE ↦ (by
      by_cases hE0 : μ E = 0
      · have hEr : μ.real E = 0 := by simp [Measure.real, hE0]
        simp [hEr]
      · have : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
          isProbabilityMeasure_cond_of_ne_zero hE0
        exact ((measurePreserving_cond_of_invariants hT (hQ E hE)).tendsto_partitionEntropy_div
          hP).const_mul (μ.real E) :
        Tendsto (fun n : ℕ ↦ μ.real E * (partitionEntropy (ProbabilityTheory.cond μ E)
          (P.dynamicalRefinement T n) / (n : ℝ))) atTop
          (𝓝 (μ.real E * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P)))).congr
      fun n ↦ by
        rw [condPartitionEntropy_eq_sum_cond
          (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC) hQ_meas,
          Finset.sum_div]
        exact Finset.sum_congr rfl fun E _ ↦ by ring
  have hlo : ∀ᶠ n : ℕ in atTop, condPartitionEntropy μ (P.dynamicalRefinement T n) Q / (n : ℝ) ≤
      partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ) :=
    (eventually_ge_atTop 1).mono fun n _ ↦ div_le_div_of_nonneg_right
      (condPartitionEntropy_le_partitionEntropy
        (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC) hQ_meas)
      (Nat.cast_nonneg n)
  have hhi : ∀ᶠ n : ℕ in atTop, partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ) ≤
      partitionEntropy μ Q / (n : ℝ) +
        condPartitionEntropy μ (P.dynamicalRefinement T n) Q / (n : ℝ) :=
    (eventually_ge_atTop 1).mono fun n _ ↦ by
      have hPn : ∀ C ∈ (P.dynamicalRefinement T n).parts, MeasurableSet C :=
        fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        ((partitionEntropy_anti (fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hPn hQ_meas hC)
          inf_le_left).trans_eq (partitionEntropy_inf_eq_add_condPartitionEntropy μ _ Q))
        (Nat.cast_nonneg n)
  have hlim_hi : Tendsto (fun n : ℕ ↦ partitionEntropy μ Q / (n : ℝ) +
      condPartitionEntropy μ (P.dynamicalRefinement T n) Q / (n : ℝ)) atTop
      (𝓝 (∑ E ∈ Q.parts,
        μ.real E * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P)) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hlim_sum
  exact le_antisymm (le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hP) hlim_hi hhi)
    (le_of_tendsto_of_tendsto hlim_sum (hT.tendsto_partitionEntropy_div hP) hlo)

end FiniteInvariantDecomposition

section JacobsDisintegration
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
private lemma measurable_invariants_partitionEntropy_ergodicComponent {μ : Measure Ω}
    [IsFiniteMeasure μ] (T : Ω → Ω) {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Measurable[MeasurableSpace.invariants T]
      (fun ω ↦ partitionEntropy (ergodicComponentKernel μ T ω) P) := by
  simp_rw [partitionEntropy_def]
  refine Finset.measurable_sum (m := MeasurableSpace.invariants T) P.parts fun A hA ↦ ?_
  exact Real.continuous_negMulLog.measurable.comp (ENNReal.measurable_toReal.comp
    (measurable_invariants_ergodicComponentKernel_apply μ T (hP A hA)))

private lemma integrable_ergodicComponent_real {μ : Measure Ω} [IsFiniteMeasure μ] (T : Ω → Ω)
    {B : Set Ω} (hB : MeasurableSet B) :
    Integrable (fun ω ↦ (ergodicComponentKernel μ T ω).real B) μ :=
  Integrable.of_bound ((ENNReal.measurable_toReal.comp
    (measurable_invariants_ergodicComponentKernel_apply μ T hB)).mono
    (MeasurableSpace.invariants_le T) le_rfl).aestronglyMeasurable 1 (Eventually.of_forall
      fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ)

private lemma integrable_partitionEntropy_ergodicComponent {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : Ω → Ω) {R : Finpartition (Set.univ : Set Ω)} (hR : ∀ B ∈ R.parts, MeasurableSet B) :
    Integrable (fun ω ↦ partitionEntropy (ergodicComponentKernel μ T ω) R) μ :=
  Integrable.of_bound ((measurable_invariants_partitionEntropy_ergodicComponent T hR).mono
    (MeasurableSpace.invariants_le T) le_rfl).aestronglyMeasurable (max 0 (Real.log R.parts.card))
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (partitionEntropy_nonneg _)]
      exact (partitionEntropy_le_log_card hR).trans (le_max_right _ _))

/-- For every measurable finite partition $P$ and measurable map $T$ on a standard Borel space,
$\omega \mapsto h_{\kappa_{\mu, T}(\omega)}(T, P)$ is measurable with respect to the invariant
$\sigma$-algebra `MeasurableSpace.invariants T`. -/
theorem measurable_invariants_dynamicalPartitionEntropy_ergodicComponent {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : Measurable T) {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Measurable[MeasurableSpace.invariants T]
      (fun ω ↦ dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P) := by
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (partitionEntropy (ergodicComponentKernel μ T ω)
      (P.dynamicalRefinement T (n + 1)) / ((n + 1 : ℕ) : ℝ))
  have hg_meas (n : ℕ) : Measurable[MeasurableSpace.invariants T] (g n) :=
    ENNReal.measurable_ofReal.comp ((measurable_invariants_partitionEntropy_ergodicComponent T
      (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT (n + 1) hC)).div_const _)
  have hinf_eq : (fun ω ↦ dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P) =
      fun ω ↦ (⨅ n : ℕ, g n ω).toReal := by
    ext ω; let ν := ergodicComponentKernel μ T ω
    have hnn (n : ℕ) :
        0 ≤ partitionEntropy ν (P.dynamicalRefinement T (n + 1)) / ((n + 1 : ℕ) : ℝ) :=
      div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg _)
    have hbdd : BddBelow ((fun n : ℕ ↦ partitionEntropy ν (P.dynamicalRefinement T n) / (n : ℝ)) ''
        Set.Ici 1) :=
      ⟨0, by rintro _ ⟨k, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)⟩
    have hof : ENNReal.ofReal (dynamicalPartitionEntropy T ν P) = ⨅ n : ℕ, g n ω := by
      refine le_antisymm (le_iInf fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · rw [dynamicalPartitionEntropy_def]
        exact csInf_le hbdd ⟨n + 1, Set.mem_Ici.mpr (Nat.le_add_left 1 n), rfl⟩
      · have hlt : (⨅ n : ℕ, g n ω) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le (fun n ↦ g n ω) 0)
        rw [← ENNReal.ofReal_toReal hlt]; refine ENNReal.ofReal_le_ofReal ?_
        rw [dynamicalPartitionEntropy_def]
        refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
        rintro _ ⟨m, hm, rfl⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Set.mem_Ici.mp hm)
        simpa only [g, Nat.add_comm 1 n] using
          ENNReal.toReal_le_of_le_ofReal (hnn n) (iInf_le (fun k ↦ g k ω) n)
    rw [← hof, ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg T P)]
  rw [hinf_eq]
  exact ENNReal.measurable_toReal.comp
    (Measurable.iInf (mδ := MeasurableSpace.invariants T) hg_meas)

/-- On a standard Borel probability space with a measure-preserving map $T$, the fiberwise dynamical
partition entropy $\omega \mapsto h_{\kappa_{\mu, T}(\omega)}(T, P)$ is integrable. -/
theorem integrable_dynamicalPartitionEntropy_ergodicComponent {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Integrable (fun ω ↦ dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P) μ := by
  have hmeas : Measurable (fun ω ↦ dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P) :=
    (measurable_invariants_dynamicalPartitionEntropy_ergodicComponent hT.measurable hP).mono
      (MeasurableSpace.invariants_le T) le_rfl
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max 0 (Real.log P.parts.card)) ?_
  filter_upwards [ae_measurePreserving_ergodicComponentKernel hT] with ω hmp
  rw [Real.norm_eq_abs, abs_of_nonneg (dynamicalPartitionEntropy_nonneg T P)]
  exact ((hmp.dynamicalPartitionEntropy_le_partitionEntropy hP).trans
    (partitionEntropy_le_log_card hP)).trans (le_max_right _ _)

private lemma tendsto_setIntegral_partitionEntropy_ergodicComponent_div {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A) (E : Set Ω) :
    Tendsto (fun m : ℕ ↦ ∫ ω in E, partitionEntropy (ergodicComponentKernel μ T ω)
          (P.dynamicalRefinement T m) / (m : ℝ) ∂μ) atTop
      (𝓝 (∫ ω in E, dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max 0 (Real.log P.parts.card))
    (fun m ↦ ((measurable_invariants_partitionEntropy_ergodicComponent T
      (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable m hC)).div_const
      (m : ℝ)).mono (MeasurableSpace.invariants_le T) le_rfl |>.aestronglyMeasurable)
    (integrable_const _) (fun m ↦ ?_) (by
      filter_upwards [ae_restrict_of_ae (ae_measurePreserving_ergodicComponentKernel hT)] with ω hmp
      exact hmp.tendsto_partitionEntropy_div hP)
  filter_upwards [ae_restrict_of_ae (ae_measurePreserving_ergodicComponentKernel hT)] with ω hmp
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg m))]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hsub : ∀ n : ℕ, partitionEntropy (ergodicComponentKernel μ T ω)
        (P.dynamicalRefinement T n) ≤
        (n : ℝ) * partitionEntropy (ergodicComponentKernel μ T ω) P := by
      have h := hmp.subadditive_partitionEntropy hP
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        have hstep := h k 1; dsimp only at hstep; rw [Finpartition.dynamicalRefinement_one] at hstep
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; exact hstep.trans (add_le_add ih le_rfl)
    exact ((div_le_iff₀ hm_pos).mpr ((hsub m).trans_eq (mul_comm _ _))).trans
      ((partitionEntropy_le_log_card hP).trans (le_max_right _ _))

private lemma setIntegral_ergodicComponentKernel_real {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → Ω} {B E : Set Ω} (hB : MeasurableSet B)
    (hE : MeasurableSet[MeasurableSpace.invariants T] E) :
    ∫ ω in E, (ergodicComponentKernel μ T ω).real B ∂μ = μ.real (B ∩ E) := by
  have hcongr : (fun ω ↦ (ergodicComponentKernel μ T ω).real B) =ᵐ[μ]
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.invariants T] := by
    filter_upwards [condExp_invariants_ae_eq_integral_ergodicComponentKernel (μ := μ) T
      ((integrable_const (1 : ℝ)).indicator hB)] with ω hω
    rw [hω, integral_indicator_const _ hB, smul_eq_mul, mul_one]
  rw [setIntegral_congr_ae hE.1 (hcongr.mono fun _ h _ ↦ h),
    setIntegral_condExp (MeasurableSpace.invariants_le T)
      ((integrable_const (1 : ℝ)).indicator hB) hE,
    setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]

private lemma setIntegral_partitionEntropy_ergodicComponent_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → Ω} {R : Finpartition (Set.univ : Set Ω)} (hR : ∀ B ∈ R.parts, MeasurableSet B)
    {E : Set Ω} (hE : MeasurableSet[MeasurableSpace.invariants T] E) :
    ∫ ω in E, partitionEntropy (ergodicComponentKernel μ T ω) R ∂μ ≤
      μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) R := by
  by_cases hE0 : μ E = 0
  · have hEr : μ.real E = 0 := by simp [Measure.real, hE0]
    rw [setIntegral_measure_zero _ hE0, hEr, zero_mul]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
      isProbabilityMeasure_cond_of_ne_zero hE0
    have hEr_pos : 0 < μ.real E := ENNReal.toReal_pos hE0 (measure_ne_top μ E)
    have hnml_bdd {B : Set Ω} (ω : Ω) :
        ‖Real.negMulLog ((ergodicComponentKernel μ T ω).real B)‖ ≤ 1 := by
      have h0 : 0 ≤ (ergodicComponentKernel μ T ω).real B := measureReal_nonneg
      have h1 : (ergodicComponentKernel μ T ω).real B ≤ 1 :=
        (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg h0 h1)]
      linarith [Real.negMulLog_le_one_sub_self h0]
    have hg_meas (B : Set Ω) (hB : B ∈ R.parts) :
        Measurable (fun ω ↦ (ergodicComponentKernel μ T ω).real B) :=
      (ENNReal.measurable_toReal.comp
        (measurable_invariants_ergodicComponentKernel_apply μ T (hR B hB))).mono
        (MeasurableSpace.invariants_le T) le_rfl
    have hpart (B : Set Ω) (hB : B ∈ R.parts) :
        ∫ ω in E, Real.negMulLog ((ergodicComponentKernel μ T ω).real B) ∂μ ≤
          μ.real E * Real.negMulLog ((ProbabilityTheory.cond μ E).real B) := by
      let g : Ω → ℝ := fun ω ↦ (ergodicComponentKernel μ T ω).real B
      have hg_int : Integrable g (ProbabilityTheory.cond μ E) :=
        Integrable.of_bound (hg_meas B hB).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ)
      have hng_int : Integrable (Real.negMulLog ∘ g) (ProbabilityTheory.cond μ E) :=
        Integrable.of_bound (Real.continuous_negMulLog.measurable.comp
          (hg_meas B hB)).aestronglyMeasurable 1 (Eventually.of_forall hnml_bdd)
      have hj := Real.concaveOn_negMulLog.le_map_integral
        Real.continuous_negMulLog.continuousOn isClosed_Ici
        (Eventually.of_forall fun ω ↦ (measureReal_nonneg : g ω ∈ Set.Ici (0 : ℝ))) hg_int hng_int
      have hcond_int (f : Ω → ℝ) :
          ∫ ω, f ω ∂(ProbabilityTheory.cond μ E) = (μ.real E)⁻¹ * ∫ ω in E, f ω ∂μ := by
        rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
          smul_eq_mul]
      rw [hcond_int, hcond_int, setIntegral_ergodicComponentKernel_real (hR B hB) hE] at hj
      simp_rw [← div_eq_inv_mul] at hj; rw [← cond_real_apply hE.1] at hj
      exact ((div_le_iff₀ hEr_pos).mp hj).trans_eq (mul_comm _ _)
    simp_rw [partitionEntropy_def]
    rw [integral_finsetSum R.parts (f := fun B ω ↦
      Real.negMulLog ((ergodicComponentKernel μ T ω).real B)) fun B hB ↦
      (Integrable.of_bound (Real.continuous_negMulLog.measurable.comp
        (hg_meas B hB)).aestronglyMeasurable 1 (Eventually.of_forall hnml_bdd)).integrableOn,
      Finset.mul_sum]
    exact Finset.sum_le_sum hpart

private lemma setIntegral_dynamicalPartitionEntropy_ergodicComponent_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {E : Set Ω} (hE : MeasurableSet[MeasurableSpace.invariants T] E) :
    ∫ ω in E, dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P ∂μ ≤
      μ.real E * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P := by
  by_cases hE0 : μ E = 0
  · rw [setIntegral_measure_zero _ hE0, show μ.real E = 0 by simp [Measure.real, hE0], zero_mul]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
      isProbabilityMeasure_cond_of_ne_zero hE0
    refine le_of_tendsto_of_tendsto
      (tendsto_setIntegral_partitionEntropy_ergodicComponent_div hT hP E)
      (((measurePreserving_cond_of_invariants hT hE).tendsto_partitionEntropy_div hP).const_mul
        (μ.real E)) (Eventually.of_forall fun m ↦ ?_)
    dsimp only; rw [integral_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (setIntegral_partitionEntropy_ergodicComponent_le
      (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable m hC) hE)
      (Nat.cast_nonneg m)

/-- **Jacobs' Ergodic Disintegration Theorem for Partition Entropy**: on a standard Borel
probability space $(\Omega, \mathcal{B}, \mu)$, for every measure-preserving transformation $T$ and
measurable finite partition $P$,
$h_\mu(T, P) = \int_\Omega h_{\kappa_{\mu, T}(\omega)}(T, P)\,d\mu(\omega)$. -/
theorem MeasurePreserving.dynamicalPartitionEntropy_eq_integral_ergodicComponent
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    dynamicalPartitionEntropy T μ P =
      ∫ ω, dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P ∂μ := by
  have hle_upper : ∫ ω, dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P ∂μ ≤
      dynamicalPartitionEntropy T μ P := by
    have h := setIntegral_dynamicalPartitionEntropy_ergodicComponent_le hT hP
      (E := Set.univ) ⟨MeasurableSet.univ, rfl⟩
    have hcond_univ : ProbabilityTheory.cond μ Set.univ = μ := by simp [ProbabilityTheory.cond]
    simpa only [Measure.restrict_univ, probReal_univ, one_mul, hcond_univ] using h
  refine le_antisymm ?_ hle_upper
  have hdom : Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * ∫ ω, partitionEntropy
      (ergodicComponentKernel μ T ω) (P.dynamicalRefinement T m) ∂μ + 1 / (m : ℝ)) atTop
      (𝓝 (∫ ω, dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P ∂μ)) := by
    have h1 := tendsto_setIntegral_partitionEntropy_ergodicComponent_div hT hP Set.univ
    simp only [Measure.restrict_univ] at h1
    simpa only [add_zero] using (h1.congr fun m ↦ by rw [integral_div]; ring).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine ge_of_tendsto hdom ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let R := P.dynamicalRefinement T m
  have hR : ∀ B ∈ R.parts, MeasurableSet B :=
    fun _ hB ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable m hB
  have huniv_ne : (Set.univ : Set Ω) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hk_pos : (0 : ℝ) < R.parts.card := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  have huc : UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (1 / (R.parts.card : ℝ)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0; simp at hN; linarith [one_div_pos.mpr hη_pos]
  have hN_inv_lt : (1 : ℝ) / N < η := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    exact ((div_lt_iff₀ hη_pos).mp hN).trans_eq (mul_comm _ _)
  let bin : Ω → (R.parts → Fin (N + 1)) := fun ω B ↦
    binUnit N ((ergodicComponentKernel μ T ω).real B.val)
  let Q : Finpartition (Set.univ : Set Ω) := Finpartition.ofFibers bin
  have hQ_inv : ∀ E ∈ Q.parts, MeasurableSet[MeasurableSpace.invariants T] E := fun E hE ↦ by
    obtain ⟨ω₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hE
    rw [show bin ⁻¹' {bin ω₀} = ⋂ B : R.parts,
      (fun ω ↦ binUnit N ((ergodicComponentKernel μ T ω).real B.val)) ⁻¹' {bin ω₀ B} by
        ext ω; simp [bin, funext_iff]]
    exact MeasurableSet.iInter fun B ↦ measurable_binUnit N (ENNReal.measurable_toReal.comp
      (measurable_invariants_ergodicComponentKernel_apply μ T (hR B.val B.property)))
      MeasurableSpace.measurableSet_top
  have hQ_meas : ∀ E ∈ Q.parts, MeasurableSet E := fun E hE ↦ (hQ_inv E hE).1
  rw [hT.dynamicalPartitionEntropy_eq_sum_cond_of_invariants hP hQ_inv]
  have hint_full := integrable_partitionEntropy_ergodicComponent (μ := μ) T hR
  have hcell_bound (E : Set Ω) (hE : E ∈ Q.parts) :
      μ.real E * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P ≤
        (1 / (m : ℝ)) * (∫ ω in E, partitionEntropy (ergodicComponentKernel μ T ω) R ∂μ +
          μ.real E) := by
    by_cases hE0 : μ E = 0
    · rw [setIntegral_measure_zero _ hE0, show μ.real E = 0 by simp [Measure.real, hE0]]; simp
    · have : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
        isProbabilityMeasure_cond_of_ne_zero hE0
      have hEr_pos : 0 < μ.real E := ENNReal.toReal_pos hE0 (measure_ne_top μ E)
      have hdyn_le : dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P ≤
          (1 / (m : ℝ)) * partitionEntropy (ProbabilityTheory.cond μ E) R := by
        rw [dynamicalPartitionEntropy_def, one_div_mul_eq_div]
        refine csInf_le ⟨0, ?_⟩ ⟨m, Set.mem_Ici.mpr hm, rfl⟩
        rintro _ ⟨k, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)
      obtain ⟨ω₀, hE_eq⟩ := Finpartition.mem_ofFibers_parts.mp hE
      have hH_on : ∀ ω ∈ E, partitionEntropy (ProbabilityTheory.cond μ E) R ≤
          partitionEntropy (ergodicComponentKernel μ T ω) R + 1 := fun ω hω ↦ by
        have hsum_le : ∑ B ∈ R.parts, Real.negMulLog ((ProbabilityTheory.cond μ E).real B) ≤
            ∑ B ∈ R.parts, (Real.negMulLog ((ergodicComponentKernel μ T ω).real B) +
              1 / (R.parts.card : ℝ)) := Finset.sum_le_sum fun B hB ↦ by
          let c : ℕ := (bin ω₀ ⟨B, hB⟩).val
          have hbounds (x : Ω) (hx : x ∈ E) : (c : ℝ) / N ≤ (ergodicComponentKernel μ T x).real B ∧
              (ergodicComponentKernel μ T x).real B ≤ ((c : ℝ) + 1) / N := by
            have hx' : bin x = bin ω₀ := by simpa [← hE_eq] using hx
            have hc_eq : (binUnit N ((ergodicComponentKernel μ T x).real B)).val = c :=
              congrArg Fin.val (congrFun hx' ⟨B, hB⟩)
            rw [← hc_eq]
            exact binUnit_bounds hN_pos measureReal_nonneg
              ((measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ)
          have hg_int :=
            (integrable_ergodicComponent_real (μ := μ) T (hR B hB)).integrableOn (s := E)
          have havg_lo : (c : ℝ) / N ≤ (ProbabilityTheory.cond μ E).real B := by
            rw [cond_real_apply (hQ_meas E hE), ← setIntegral_ergodicComponentKernel_real (hR B hB)
              (hQ_inv E hE), le_div_iff₀ hEr_pos]
            exact (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
                (c : ℝ) / N * μ.real E = ∫ _ in E, (c : ℝ) / N ∂μ).trans_le
              (setIntegral_mono_on (integrable_const _).integrableOn hg_int (hQ_meas E hE)
                fun x hx ↦ (hbounds x hx).1)
          have havg_hi : (ProbabilityTheory.cond μ E).real B ≤ ((c : ℝ) + 1) / N := by
            rw [cond_real_apply (hQ_meas E hE), ← setIntegral_ergodicComponentKernel_real (hR B hB)
              (hQ_inv E hE), div_le_iff₀ hEr_pos]
            exact (setIntegral_mono_on hg_int (integrable_const _).integrableOn (hQ_meas E hE)
              fun x hx ↦ (hbounds x hx).2).trans_eq
                (by rw [setIntegral_const, smul_eq_mul, mul_comm])
          have hωb := hbounds ω hω
          have hdiff : dist ((ProbabilityTheory.cond μ E).real B)
              ((ergodicComponentKernel μ T ω).real B) < η := by
            rw [Real.dist_eq]; refine (abs_le.mpr ?_).trans_lt hN_inv_lt
            have hsub : ((c : ℝ) + 1) / N - (c : ℝ) / N = 1 / (N : ℝ) := by ring
            constructor <;> linarith
          have hdist := hη _ ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ B)).trans_eq
            probReal_univ⟩ _ ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ B)).trans_eq
            probReal_univ⟩ hdiff
          rw [Real.dist_eq] at hdist; linarith [(le_abs_self _).trans hdist.le]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one_div_cancel hk_pos.ne'] at hsum_le
        exact hsum_le
      have hE_int : μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) R ≤
          (∫ ω in E, partitionEntropy (ergodicComponentKernel μ T ω) R ∂μ) + μ.real E :=
        (by rw [setIntegral_const, smul_eq_mul] :
            μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) R =
              ∫ _ in E, partitionEntropy (ProbabilityTheory.cond μ E) R ∂μ).trans_le <|
          (setIntegral_mono_on (integrable_const _).integrableOn
            (hint_full.integrableOn.add (integrable_const _).integrableOn) (hQ_meas E hE)
            hH_on).trans_eq (by
              dsimp only [Pi.add_apply]
              rw [integral_add hint_full.integrableOn (integrable_const _).integrableOn,
                setIntegral_const, smul_eq_mul, mul_one])
      calc μ.real E * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P
          ≤ μ.real E * ((1 / (m : ℝ)) * partitionEntropy (ProbabilityTheory.cond μ E) R) :=
            mul_le_mul_of_nonneg_left hdyn_le measureReal_nonneg
        _ = (1 / (m : ℝ)) * (μ.real E * partitionEntropy (ProbabilityTheory.cond μ E) R) := by ring
        _ ≤ (1 / (m : ℝ)) * ((∫ ω in E, partitionEntropy (ergodicComponentKernel μ T ω) R ∂μ) +
              μ.real E) := mul_le_mul_of_nonneg_left hE_int (one_div_nonneg.mpr hm_pos.le)
  have hQ_union : (⋃ E ∈ Q.parts, E) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
  have hsum_int : ∑ E ∈ Q.parts, ∫ ω in E, partitionEntropy (ergodicComponentKernel μ T ω) R ∂μ =
      ∫ ω, partitionEntropy (ergodicComponentKernel μ T ω) R ∂μ := by
    rw [← integral_biUnion_finset Q.parts hQ_meas (fun _ h₁ _ h₂ hne ↦ Q.disjoint h₁ h₂ hne)
      (fun _ _ ↦ hint_full.integrableOn), hQ_union, Measure.restrict_univ]
  have hsum_prob : ∑ E ∈ Q.parts, μ.real E = 1 := by
    simpa [Measure.real] using sum_measureReal_inter_parts (μ := μ) hQ_meas MeasurableSet.univ
  exact (Finset.sum_le_sum hcell_bound).trans_eq (by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_int, hsum_prob]; ring)

/-- **Invariant-set restriction of Jacobs' disintegration**: for any $T$-invariant measurable set
$E$, $\int_E h_{\kappa_{\mu, T}(\omega)}(T, P)\,d\mu(\omega) = \mu_{\mathbb{R}}(E)\,
h_{\mu[\cdot \mid E]}(T, P)$. -/
theorem MeasurePreserving.setIntegral_dynamicalPartitionEntropy_ergodicComponent
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {E : Set Ω} (hE : MeasurableSet[MeasurableSpace.invariants T] E) :
    ∫ ω in E, dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P ∂μ =
      μ.real E * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P := by
  have h1 := setIntegral_dynamicalPartitionEntropy_ergodicComponent_le hT hP hE
  have h2 := setIntegral_dynamicalPartitionEntropy_ergodicComponent_le hT hP hE.compl
  have hsum_lhs : (∫ ω in E, dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P ∂μ) +
        (∫ ω in Eᶜ, dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) P ∂μ) =
      dynamicalPartitionEntropy T μ P := by
    rw [integral_add_compl hE.1 (integrable_dynamicalPartitionEntropy_ergodicComponent hT hP),
      ← hT.dynamicalPartitionEntropy_eq_integral_ergodicComponent hP]
  have hsum_rhs : μ.real E * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ E) P +
        μ.real Eᶜ * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ Eᶜ) P =
      dynamicalPartitionEntropy T μ P := by
    let F : Bool → Set Ω := fun b ↦ bif b then E else Eᶜ
    have hF_disj : Pairwise (Disjoint on F) := by
      rintro (_ | _) (_ | _) hne
      · exact absurd rfl hne
      · exact disjoint_compl_left
      · exact disjoint_compl_right
      · exact absurd rfl hne
    have hF_univ : (⋃ b : Bool, F b) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      classical
      exact if hx : x ∈ E then Set.mem_iUnion.mpr ⟨true, hx⟩ else Set.mem_iUnion.mpr ⟨false, hx⟩
    let Q := finpartitionOfDisjoint F hF_disj hF_univ
    have hQ_inv : ∀ C ∈ Q.parts, MeasurableSet[MeasurableSpace.invariants T] C := fun C hC ↦
      let ⟨b, hb⟩ := mem_parts_finpartitionOfDisjoint hC; hb ▸ Bool.casesOn b hE.compl hE
    rw [hT.dynamicalPartitionEntropy_eq_sum_cond_of_invariants hP hQ_inv,
      sum_parts_finpartitionOfDisjoint (fun C ↦ μ.real C *
        dynamicalPartitionEntropy T (ProbabilityTheory.cond μ C) P) (by simp)]
    simp [F]
  linarith

end JacobsDisintegration

section OpenCoverMeasureEntropy

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Open-cover (or measurable-cover) measure entropy** $h_\mu(T, \mathcal{U})$: the infimum of
dynamical partition entropies $h_\mu(T, \xi)$ over all finite measurable partitions $\xi$ of
`Set.univ` refining the cover $\mathcal{U}$. -/
noncomputable def openCoverMeasureEntropy (T : Ω → Ω) (μ : Measure Ω) (𝒰 : Set (Set Ω)) : ℝ :=
  sInf {h : ℝ | ∃ ξ : Finpartition (Set.univ : Set Ω),
    (∀ C ∈ ξ.parts, MeasurableSet C) ∧
      Dynamics.IsCoverRefinement (ξ.parts : Set (Set Ω)) 𝒰 ∧
      h = dynamicalPartitionEntropy T μ ξ}

/-- Definitional expansion of `MeasureTheory.openCoverMeasureEntropy`. -/
lemma openCoverMeasureEntropy_def (T : Ω → Ω) (μ : Measure Ω) (𝒰 : Set (Set Ω)) :
    openCoverMeasureEntropy T μ 𝒰 =
      sInf {h : ℝ | ∃ ξ : Finpartition (Set.univ : Set Ω),
        (∀ C ∈ ξ.parts, MeasurableSet C) ∧
          Dynamics.IsCoverRefinement (ξ.parts : Set (Set Ω)) 𝒰 ∧
          h = dynamicalPartitionEntropy T μ ξ} := rfl

/-- Open-cover measure entropy is nonnegative on any probability space. -/
theorem openCoverMeasureEntropy_nonneg (T : Ω → Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒰 : Set (Set Ω)) : 0 ≤ openCoverMeasureEntropy T μ 𝒰 := by
  rw [openCoverMeasureEntropy_def]
  exact Real.sInf_nonneg fun h ⟨ξ, _, _, hξ⟩ ↦ hξ ▸ dynamicalPartitionEntropy_nonneg T ξ

/-- Any finite measurable partition $\xi$ refining $\mathcal{U}$ gives an upper bound
$h_\mu(T, \mathcal{U}) \le h_\mu(T, \xi)$. -/
theorem openCoverMeasureEntropy_le_dynamicalPartitionEntropy (T : Ω → Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {𝒰 : Set (Set Ω)} {ξ : Finpartition (Set.univ : Set Ω)}
    (hξ : ∀ C ∈ ξ.parts, MeasurableSet C)
    (href : Dynamics.IsCoverRefinement (ξ.parts : Set (Set Ω)) 𝒰) :
    openCoverMeasureEntropy T μ 𝒰 ≤ dynamicalPartitionEntropy T μ ξ := by
  rw [openCoverMeasureEntropy_def]
  exact csInf_le ⟨0, fun h ⟨η, _, _, hη⟩ ↦ hη ▸ dynamicalPartitionEntropy_nonneg T η⟩
    ⟨ξ, hξ, href, rfl⟩

private lemma exists_finpartition_refining_cover {𝒰 : Set (Set Ω)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : Dynamics.IsSetCover Set.univ 𝒰) :
    ∃ ξ : Finpartition (Set.univ : Set Ω), (∀ C ∈ ξ.parts, MeasurableSet C) ∧
      Dynamics.IsCoverRefinement (ξ.parts : Set (Set Ω)) 𝒰 ∧
      ξ.parts.card ≤ h𝒰_fin.toFinset.card := by
  classical
  let s := h𝒰_fin.toFinset
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let D : Fin s.card → Set Ω := disjointifyFin (fun r ↦ (e r).val)
  have hD_univ : (⋃ r : Fin s.card, D r) = Set.univ := by
    rw [iUnion_disjointifyFin]
    exact Set.eq_univ_of_forall fun x ↦
      let ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰_cov (Set.mem_univ x))
      Set.mem_iUnion.mpr ⟨e.symm ⟨U, h𝒰_fin.mem_toFinset.mpr hU⟩, by simpa using hxU⟩
  refine ⟨finpartitionOfDisjoint D (disjointifyFin_pairwiseDisjoint _) hD_univ,
    fun C hC ↦ let ⟨r, hr⟩ := mem_parts_finpartitionOfDisjoint hC; hr ▸
      (h𝒰_meas _ (h𝒰_fin.mem_toFinset.mp (e r).property)).diff (MeasurableSet.biUnion
          (Set.to_countable _)
        fun j _ ↦ h𝒰_meas _ (h𝒰_fin.mem_toFinset.mp (e j).property)),
    fun C hC ↦ let ⟨r, hr⟩ := mem_parts_finpartitionOfDisjoint hC; hr ▸
      ⟨(e r).val, h𝒰_fin.mem_toFinset.mp (e r).property, disjointifyFin_subset _ r⟩,
    (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (Finset.card_image_le.trans (by simp [s]))⟩

/-- For any finite measurable cover $\mathcal{U}$ of `Set.univ` and measure-preserving $T$ on a
probability space, $h_\mu(T, \mathcal{U}) \le \log |\mathcal{U}|$. -/
theorem openCoverMeasureEntropy_le_log_card {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {𝒰 : Set (Set Ω)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : Dynamics.IsSetCover Set.univ 𝒰) :
    openCoverMeasureEntropy T μ 𝒰 ≤ Real.log h𝒰_fin.toFinset.card := by
  obtain ⟨ξ, hξ, href, hcard⟩ := exists_finpartition_refining_cover h𝒰_fin h𝒰_meas h𝒰_cov
  have huniv_ne : (Set.univ : Set Ω) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hξ_pos : (0 : ℝ) < ξ.parts.card := Nat.cast_pos.mpr (ξ.parts_nonempty huniv_ne).card_pos
  exact ((openCoverMeasureEntropy_le_dynamicalPartitionEntropy T μ hξ href).trans
    ((hT.dynamicalPartitionEntropy_le_partitionEntropy hξ).trans
      (partitionEntropy_le_log_card hξ))).trans (Real.log_le_log hξ_pos (Nat.cast_le.mpr hcard))
end OpenCoverMeasureEntropy
section HMRYDisintegration
variable {Ω : Type*} [MeasurableSpace Ω]
private lemma sum_cond_term_le_negMulLog {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Q : Finpartition (Set.univ : Set Ω)} (hQ : ∀ C ∈ Q.parts, MeasurableSet C)
    {E : Set Ω} (hE : MeasurableSet E) :
    ∑ C ∈ Q.parts, ν.real C * Real.negMulLog (ν.real (E ∩ C) / ν.real C) ≤
      Real.negMulLog (ν.real E) := by
  have hw1 : ∑ C ∈ Q.parts, ν.real C = 1 := by
    simpa [Measure.real] using sum_measureReal_inter_parts (μ := ν) hQ MeasurableSet.univ
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (p := fun C ↦ ν.real (E ∩ C) / ν.real C) (fun _ _ ↦ measureReal_nonneg) hw1
    (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
  simp only [smul_eq_mul] at hj
  have hsum_EC : ∑ C ∈ Q.parts, ν.real C * (ν.real (E ∩ C) / ν.real C) = ν.real E := by
    rw [Finset.sum_congr rfl fun C _ ↦ (by
      by_cases hC0 : ν.real C = 0
      · have hEC0 : ν.real (E ∩ C) = 0 :=
          le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hC0) measureReal_nonneg
        rw [hC0, hEC0, zero_mul]
      · exact mul_div_cancel₀ _ hC0 : ν.real C * (ν.real (E ∩ C) / ν.real C) = ν.real (E ∩ C))]
    simpa only [Set.inter_comm] using sum_measureReal_inter_parts (μ := ν) hQ hE
  rwa [hsum_EC] at hj

private lemma sum_cond_term_le_symmDiff_add {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Q : Finpartition (Set.univ : Set Ω)} (hQ : ∀ C ∈ Q.parts, MeasurableSet C)
    {E C₀ : Set Ω} (hE : MeasurableSet E) (hC₀ : C₀ ∈ Q.parts) :
    ∑ C ∈ Q.parts, ν.real C * Real.negMulLog (ν.real (E ∩ C) / ν.real C) ≤
      ν.real (E ∆ C₀) + Real.negMulLog (ν.real (E \ C₀)) := by
  classical
  have hsplit : ∑ C ∈ Q.parts, ν.real C * Real.negMulLog (ν.real (E ∩ C) / ν.real C) =
      ν.real C₀ * Real.negMulLog (ν.real (E ∩ C₀) / ν.real C₀) +
        ∑ C ∈ Q.parts, ν.real C * Real.negMulLog (ν.real ((E \ C₀) ∩ C) / ν.real C) := by
    rw [← Finset.add_sum_erase _ _ hC₀, ← Finset.add_sum_erase _ _ hC₀,
      Set.sdiff_inter_self, measureReal_empty, zero_div, Real.negMulLog_zero, mul_zero, zero_add]
    congr 1; refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hdisj := Q.disjoint (Finset.mem_erase.mp hC).2 hC₀ (Finset.mem_erase.mp hC).1
    rw [show (E \ C₀) ∩ C = E ∩ C by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨⟨hxE, _⟩, hxC⟩ ↦ ⟨hxE, hxC⟩,
        fun ⟨hxE, hxC⟩ ↦ ⟨⟨hxE, Set.disjoint_left.mp hdisj hxC⟩, hxC⟩⟩]
  have hfirst : ν.real C₀ * Real.negMulLog (ν.real (E ∩ C₀) / ν.real C₀) ≤ ν.real (E ∆ C₀) := by
    by_cases hC0 : ν.real C₀ = 0
    · rw [hC0, zero_mul]; exact measureReal_nonneg
    · have h1 := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self
        (div_nonneg (measureReal_nonneg (μ := ν) (s := E ∩ C₀))
          (measureReal_nonneg (μ := ν) (s := C₀)))) (measureReal_nonneg (μ := ν) (s := C₀))
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hC0,
        show ν.real C₀ - ν.real (E ∩ C₀) = ν.real (C₀ \ E) by
          rw [← measureReal_inter_add_sdiff (μ := ν) (s := C₀) hE, Set.inter_comm,
            add_sub_cancel_left]] at h1
      exact h1.trans (measureReal_mono fun _ hx ↦ Or.inr hx)
  rw [hsplit]; exact add_le_add hfirst (sum_cond_term_le_negMulLog hQ (hE.diff (hQ C₀ hC₀)))

variable [StandardBorelSpace Ω]

private lemma exists_algebra_partition_approx {𝒰 : Set (Set Ω)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : Dynamics.IsSetCover Set.univ 𝒰)
    {ν : Measure Ω} [IsProbabilityMeasure ν] {T : Ω → Ω} (hT : MeasurePreserving T ν ν)
    {ξ : Finpartition (Set.univ : Set Ω)} (hξ : ∀ C ∈ ξ.parts, MeasurableSet C)
    (href : Dynamics.IsCoverRefinement (ξ.parts : Set (Set Ω)) 𝒰) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Finpartition (Set.univ : Set Ω),
      (η.parts : Set (Set Ω)) ⊆
        generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω ∪ 𝒰) ∧
      Dynamics.IsCoverRefinement (η.parts : Set (Set Ω)) 𝒰 ∧
      dynamicalPartitionEntropy T ν η ≤ dynamicalPartitionEntropy T ν ξ + ε := by
  classical
  let 𝒜 : Set (Set Ω) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω ∪ 𝒰)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω› := le_antisymm
    (by
      rw [generateFrom_generateSetAlgebra_eq]
      exact MeasurableSpace.generateFrom_le fun s hs ↦ hs.elim
        (fun h ↦ MeasurableSpace.generateFrom_countableGeneratingSet (α := Ω) ▸
          MeasurableSpace.measurableSet_generateFrom h) (h𝒰_meas s))
    (by
      rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := Ω),
        generateFrom_generateSetAlgebra_eq]
      exact MeasurableSpace.generateFrom_mono Set.subset_union_left)
  have h𝒜_meas : ∀ ⦃A : Set Ω⦄, A ∈ 𝒜 → MeasurableSet A := fun A hA ↦
    h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have h𝒰_sub : 𝒰 ⊆ 𝒜 := fun U hU ↦ self_subset_generateSetAlgebra (Or.inr hU)
  let k := ξ.parts.card
  let eξ : Fin k ≃ ξ.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe ξ.parts)).symm
  let s𝒰 := h𝒰_fin.toFinset; let m := s𝒰.card
  let e𝒰 : Fin m ≃ s𝒰 := (Fintype.equivFinOfCardEq (Fintype.card_coe s𝒰)).symm
  choose Uξ hUξ_mem hUξ_sub using fun i : Fin k ↦ href (eξ i).val (eξ i).property
  let D : Fin m → Set Ω := disjointifyFin (fun r ↦ (e𝒰 r).val)
  have hD_mem (r : Fin m) : D r ∈ 𝒜 :=
    disjointifyFin_mem_algebra h𝒜 (fun s ↦ h𝒰_sub (h𝒰_fin.mem_toFinset.mp (e𝒰 s).property)) r
  have hD_union : (⋃ r : Fin m, D r) = Set.univ := by
    rw [iUnion_disjointifyFin]
    exact Set.eq_univ_of_forall fun x ↦
      let ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰_cov (Set.mem_univ x))
      Set.mem_iUnion.mpr ⟨e𝒰.symm ⟨U, h𝒰_fin.mem_toFinset.mpr hU⟩, by simpa using hxU⟩
  have huniv_ne : (Set.univ : Set Ω) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := ν)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hk_pos : 0 < k := (ξ.parts_nonempty huniv_ne).card_pos
  have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hkm_pos : (0 : ℝ) < (k + m : ℕ) := Nat.cast_pos.mpr (by omega)
  let ε' : ℝ := ε / ((k + m : ℕ) : ℝ); have hε' : 0 < ε' := div_pos hε hkm_pos
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε')
  let δ₀ : ℝ := min (ε' / 2) δ₁; have hδ₀ : 0 < δ₀ := lt_min (half_pos hε') hδ₁
  let δ : ℝ := δ₀ / (k : ℝ)
  have hcov : ∃ D₀ : Set (Set Ω), D₀.Countable ∧ D₀ ⊆ 𝒜 ∧ ν (⋃₀ D₀)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
  choose A₀ hA₀_mem hA₀_lt using fun i : Fin k ↦
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing h𝒜.isSetRing hcov h𝒜_gen.symm
      (hξ (eξ i).val (eξ i).property) (ENNReal.ofReal_pos.mpr (div_pos hδ₀ hk_rpos))
  let A : Fin k → Set Ω := fun i ↦ A₀ i ∩ Uξ i
  have hA_mem (i : Fin k) : A i ∈ 𝒜 := h𝒜.inter_mem (hA₀_mem i) (h𝒰_sub (hUξ_mem i))
  have hA_lt (i : Fin k) : ν.real ((eξ i).val ∆ A i) < δ :=
    ENNReal.toReal_lt_of_lt_ofReal ((measure_mono (fun x hx ↦ by
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, A] at hx ⊢
      rcases hx with ⟨hxC, hnot⟩ | ⟨⟨hxA0, _⟩, hnotC⟩
      · exact Or.inr ⟨hxC, fun hxA0 ↦ hnot ⟨hxA0, hUξ_sub i hxC⟩⟩
      · exact Or.inl ⟨hxA0, hnotC⟩)).trans_lt (hA₀_lt i))
  let B : Fin k → Set Ω := disjointifyFin A; let Rrem : Set Ω := (⋃ i : Fin k, A i)ᶜ
  let F : Fin k ⊕ Fin m → Set Ω := Sum.elim B (fun r ↦ Rrem ∩ D r)
  have hB_mem (i : Fin k) : B i ∈ 𝒜 := disjointifyFin_mem_algebra h𝒜 hA_mem i
  have hR_mem : Rrem ∈ 𝒜 := h𝒜.compl_mem (by
    rw [show (⋃ i : Fin k, A i) = ⋃ i ∈ (Finset.univ : Finset (Fin k)), A i by ext x; simp]
    exact h𝒜.biUnion_mem Finset.univ fun i _ ↦ hA_mem i)
  have hF_mem (z : Fin k ⊕ Fin m) : F z ∈ 𝒜 :=
    Sum.casesOn z hB_mem (fun r ↦ h𝒜.inter_mem hR_mem (hD_mem r))
  have hF_disj : Pairwise (Disjoint on F) := by
    rintro (i₁ | r₁) (i₂ | r₂) hne
    · exact disjointifyFin_pairwiseDisjoint A fun h ↦ hne (congrArg Sum.inl h)
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hx₂.1 (Set.mem_iUnion.mpr ⟨i₁, disjointifyFin_subset A i₁ hx₁⟩)
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hx₁.1 (Set.mem_iUnion.mpr ⟨i₂, disjointifyFin_subset A i₂ hx₂⟩)
    · exact (disjointifyFin_pairwiseDisjoint _ fun h ↦ hne (congrArg Sum.inr h)).mono
        Set.inter_subset_right Set.inter_subset_right
  have hF_union : (⋃ z : Fin k ⊕ Fin m, F z) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    by_cases hxA : x ∈ ⋃ i : Fin k, A i
    · rw [← iUnion_disjointifyFin A] at hxA; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxA
      exact Set.mem_iUnion.mpr ⟨Sum.inl i, hi⟩
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hD_union.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨Sum.inr r, hxA, hr⟩
  let η := finpartitionOfDisjoint F hF_disj hF_union
  have hη_sub : (η.parts : Set (Set Ω)) ⊆ 𝒜 := fun E hE ↦
    let ⟨z, hz⟩ := mem_parts_finpartitionOfDisjoint hE; hz ▸ hF_mem z
  have hη_ref : Dynamics.IsCoverRefinement (η.parts : Set (Set Ω)) 𝒰 := fun E hE ↦ by
    obtain ⟨z, rfl⟩ := mem_parts_finpartitionOfDisjoint hE
    cases z with
    | inl i => exact ⟨Uξ i, hUξ_mem i, (disjointifyFin_subset A i).trans Set.inter_subset_right⟩
    | inr r => exact ⟨(e𝒰 r).val, h𝒰_fin.mem_toFinset.mp (e𝒰 r).property,
        Set.inter_subset_right.trans (disjointifyFin_subset _ r)⟩
  have hsum_symm_lt : ∑ j : Fin k, ν.real ((eξ j).val ∆ A j) < δ₀ :=
    ((Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩ fun j _ ↦ hA_lt j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])).trans_eq
      (mul_div_cancel₀ _ hk_rpos.ne')
  have hbiUnion_lt {S : Set Ω} (hS : S ⊆ ⋃ j : Fin k, ((eξ j).val ∆ A j)) : ν.real S < δ₀ := by
    have h1 : (⋃ j : Fin k, ((eξ j).val ∆ A j)) =
        ⋃ j ∈ (Finset.univ : Finset (Fin k)), ((eξ j).val ∆ A j) := by ext x; simp
    exact ((measureReal_mono hS).trans
      (h1 ▸ measureReal_biUnion_finset_le _ _)).trans_lt hsum_symm_lt
  have hB_symm (i : Fin k) : ν.real (B i ∆ (eξ i).val) < δ₀ := hbiUnion_lt fun x hx ↦ by
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_iUnion, B, disjointifyFin] at hx ⊢
    rcases hx with ⟨⟨hxAi, _⟩, hnotCi⟩ | ⟨hxCi, hnotBi⟩
    · exact ⟨i, Or.inr ⟨hxAi, hnotCi⟩⟩
    · by_cases hxAi : x ∈ A i
      · have hex : ∃ j : Fin k, j < i ∧ x ∈ A j := by
          by_contra hnone; push Not at hnone; exact hnotBi ⟨hxAi, by simpa using hnone⟩
        obtain ⟨j, hji, hxAj⟩ := hex
        exact ⟨j, Or.inr ⟨hxAj, Set.disjoint_left.mp (ξ.disjoint (eξ i).property (eξ j).property
          fun h ↦ (ne_of_lt hji).symm (eξ.injective (Subtype.ext h))) hxCi⟩⟩
      · exact ⟨i, Or.inl ⟨hxCi, hxAi⟩⟩
  have hR_lt : ν.real Rrem < δ₀ := hbiUnion_lt fun x hx ↦ by
    have hsup : (⋃ C ∈ ξ.parts, C) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using ξ.sup_parts
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    let i := eξ.symm ⟨C, hC⟩
    exact Set.mem_iUnion.mpr ⟨i, Or.inl ⟨by simpa [i] using hxC,
      fun h ↦ hx (Set.mem_iUnion.mpr ⟨i, h⟩)⟩⟩
  have hnml_small {E : Set Ω} (hE : ν.real E < δ₀) : Real.negMulLog (ν.real E) < ε' / 2 := by
    have hd := hcont (x := ν.real E) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact hE.trans_le (min_le_right _ _))
    rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
  have hterm_lt (z : Fin k ⊕ Fin m) :
      ∑ C ∈ ξ.parts, ν.real C * Real.negMulLog (ν.real (F z ∩ C) / ν.real C) < ε' := by
    cases z with
    | inl i =>
      dsimp only [F, Sum.elim_inl]
      have h1 := sum_cond_term_le_symmDiff_add (ν := ν) hξ (h𝒜_meas (hB_mem i)) (eξ i).property
      have hsub : B i \ (eξ i).val ⊆ B i ∆ (eξ i).val := fun _ hx ↦ Or.inl hx
      have h2 := hnml_small ((measureReal_mono hsub).trans_lt (hB_symm i))
      linarith [(hB_symm i).trans_le (min_le_left (ε' / 2) δ₁)]
    | inr r =>
      have h1 := sum_cond_term_le_negMulLog (ν := ν) hξ (h𝒜_meas (hF_mem (Sum.inr r)))
      dsimp only [F, Sum.elim_inr] at h1 ⊢
      have h2 := hnml_small ((measureReal_mono (Set.inter_subset_left (t := D r))).trans_lt hR_lt)
      linarith
  have hcond_lt : condPartitionEntropy ν η ξ < ε := by
    rw [condPartitionEntropy_eq_double_sum (fun _ hE ↦ h𝒜_meas (hη_sub hE)) hξ,
      sum_parts_finpartitionOfDisjoint _ (by simp)]
    exact (Finset.sum_lt_sum_of_nonempty ⟨Sum.inl ⟨0, hk_pos⟩, Finset.mem_univ _⟩
      fun z _ ↦ hterm_lt z).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hkm_pos.ne'])
  exact ⟨η, hη_sub, hη_ref, (hT.dynamicalPartitionEntropy_le_add hξ
    (fun _ hE ↦ h𝒜_meas (hη_sub hE))).trans (by linarith)⟩

private lemma exists_countable_dense_partitions {𝒰 : Set (Set Ω)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : Dynamics.IsSetCover Set.univ 𝒰) :
    ∃ η : ℕ → Finpartition (Set.univ : Set Ω),
      (∀ k C, C ∈ (η k).parts → MeasurableSet C) ∧
      (∀ k, Dynamics.IsCoverRefinement ((η k).parts : Set (Set Ω)) 𝒰) ∧
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Ω → Ω), MeasurePreserving T ν ν →
        openCoverMeasureEntropy T ν 𝒰 = ⨅ k : ℕ, dynamicalPartitionEntropy T ν (η k) := by
  let 𝒜 : Set (Set Ω) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω ∪ 𝒰)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_count : 𝒜.Countable := countable_generateSetAlgebra
    (MeasurableSpace.countable_countableGeneratingSet.union h𝒰_fin.countable)
  have h𝒜_meas : ∀ ⦃A : Set Ω⦄, A ∈ 𝒜 → MeasurableSet A := fun A hA ↦
    (by
      rw [generateFrom_generateSetAlgebra_eq]
      exact MeasurableSpace.generateFrom_le fun s hs ↦ hs.elim
        (fun h ↦ MeasurableSpace.generateFrom_countableGeneratingSet (α := Ω) ▸
          MeasurableSpace.measurableSet_generateFrom h) (h𝒰_meas s) :
      MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace Ω›) A
      (MeasurableSpace.measurableSet_generateFrom hA)
  let 𝒫₀ : Set (Finpartition (Set.univ : Set Ω)) :=
    {P | (P.parts : Set (Set Ω)) ⊆ 𝒜 ∧ Dynamics.IsCoverRefinement (P.parts : Set (Set Ω)) 𝒰}
  have h𝒫₀_count : 𝒫₀.Countable := by
    have hfin_count : ({s : Finset (Set Ω) | (s : Set (Set Ω)) ⊆ 𝒜}).Countable := by
      have : Countable 𝒜 := h𝒜_count.to_subtype
      let f : Finset 𝒜 → Finset (Set Ω) := fun s ↦ s.map ⟨Subtype.val, Subtype.val_injective⟩
      refine (Set.countable_range f).mono fun s (hs : (s : Set (Set Ω)) ⊆ 𝒜) ↦ ?_
      classical
      refine ⟨s.attach.image fun x ↦ ⟨x.val, hs x.property⟩, ?_⟩
      ext A; simp only [f, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨_, _, ⟨a, ha, h⟩, h2⟩ ↦ by subst h2; cases h; exact ha,
        fun hA ↦ ⟨A, hs hA, ⟨A, hA, rfl⟩, rfl⟩⟩
    exact (hfin_count.preimage_of_injOn (f := fun P : Finpartition (Set.univ : Set Ω) ↦ P.parts)
      fun _ _ _ _ h ↦ Finpartition.ext h).mono (fun P hP ↦ hP.1)
  have h𝒫₀_nonempty : 𝒫₀.Nonempty := by
    classical
    let s𝒰 := h𝒰_fin.toFinset
    let e𝒰 : Fin s𝒰.card ≃ s𝒰 := (Fintype.equivFinOfCardEq (Fintype.card_coe s𝒰)).symm
    let D : Fin s𝒰.card → Set Ω := disjointifyFin (fun r ↦ (e𝒰 r).val)
    have hD_univ : (⋃ r : Fin s𝒰.card, D r) = Set.univ := by
      rw [iUnion_disjointifyFin]
      exact Set.eq_univ_of_forall fun x ↦
        let ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰_cov (Set.mem_univ x))
        Set.mem_iUnion.mpr ⟨e𝒰.symm ⟨U, h𝒰_fin.mem_toFinset.mpr hU⟩, by simpa using hxU⟩
    refine ⟨finpartitionOfDisjoint D (disjointifyFin_pairwiseDisjoint _) hD_univ,
      fun E hE ↦ ?_, fun E hE ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := mem_parts_finpartitionOfDisjoint hE
      exact disjointifyFin_mem_algebra h𝒜
        (fun s ↦ self_subset_generateSetAlgebra (Or.inr (h𝒰_fin.mem_toFinset.mp (e𝒰 s).property))) r
    · obtain ⟨r, rfl⟩ := mem_parts_finpartitionOfDisjoint hE
      exact ⟨(e𝒰 r).val, h𝒰_fin.mem_toFinset.mp (e𝒰 r).property, disjointifyFin_subset _ r⟩
  obtain ⟨η, hη_surj⟩ := h𝒫₀_count.exists_eq_range h𝒫₀_nonempty
  have hη_mem (k : ℕ) : η k ∈ 𝒫₀ := hη_surj ▸ Set.mem_range_self k
  refine ⟨η, fun k C hC ↦ h𝒜_meas ((hη_mem k).1 hC), fun k ↦ (hη_mem k).2,
    fun ν _ T hT ↦ le_antisymm (le_ciInf fun k ↦
      openCoverMeasureEntropy_le_dynamicalPartitionEntropy T ν
        (fun C hC ↦ h𝒜_meas ((hη_mem k).1 hC)) (hη_mem k).2) ?_⟩
  rw [openCoverMeasureEntropy_def]
  obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover h𝒰_fin h𝒰_meas h𝒰_cov
  refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ ?_
  rintro _ ⟨ξ, hξ, href, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨P, hP_sub, hP_ref, hP_le⟩ :=
    exists_algebra_partition_approx h𝒰_fin h𝒰_meas h𝒰_cov hT hξ href hε
  have hP_mem : P ∈ 𝒫₀ := ⟨hP_sub, hP_ref⟩
  rw [hη_surj] at hP_mem; obtain ⟨k, rfl⟩ := hP_mem
  have hbdd : BddBelow (Set.range fun j : ℕ ↦ dynamicalPartitionEntropy T ν (η j)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact dynamicalPartitionEntropy_nonneg T (η j)⟩
  exact (ciInf_le hbdd k).trans hP_le

private lemma tendsto_range_inf'_ergodicComponent {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {𝒰 : Set (Set Ω)}
    {η : ℕ → Finpartition (Set.univ : Set Ω)}
    (hη_inf : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Ω → Ω), MeasurePreserving T ν ν →
      openCoverMeasureEntropy T ν 𝒰 = ⨅ k : ℕ, dynamicalPartitionEntropy T ν (η k)) :
    ∀ᵐ ω ∂μ, Tendsto (fun K : ℕ ↦ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) (η k))) atTop
      (𝓝 (openCoverMeasureEntropy T (ergodicComponentKernel μ T ω) 𝒰)) := by
  filter_upwards [ae_measurePreserving_ergodicComponentKernel hT] with ω hmp
  rw [hη_inf (ergodicComponentKernel μ T ω) T hmp]
  let g : ℕ → ℝ := fun K ↦ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
    (fun k ↦ dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) (η k))
  have hbdd : BddBelow (Set.range g) := ⟨0, (by
    rintro _ ⟨K, rfl⟩; exact Finset.le_inf' _ _ fun k _ ↦ dynamicalPartitionEntropy_nonneg T (η k))⟩
  have hbdd_k : BddBelow (Set.range fun k : ℕ ↦
      dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) (η k)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact dynamicalPartitionEntropy_nonneg T (η j)⟩
  rw [show (⨅ k : ℕ, dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) (η k)) =
      ⨅ K : ℕ, g K from le_antisymm
        (le_ciInf fun K ↦ Finset.le_inf' _ _ fun k _ ↦ ciInf_le hbdd_k k)
        (le_ciInf fun k ↦ (ciInf_le hbdd k).trans
          (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self k))))]
  exact tendsto_atTop_ciInf (antitone_nat_of_succ_le fun K ↦ Finset.inf'_mono _
    (Finset.range_mono (Nat.le_succ (K + 1))) Finset.nonempty_range_add_one) hbdd

/-- On a standard Borel probability space with a measure-preserving map $T$ and finite measurable
cover $\mathcal{U}$ of `Set.univ`, the fiberwise open-cover measure entropy
$\omega \mapsto h_{\kappa_{\mu, T}(\omega)}(T, \mathcal{U})$ is integrable. -/
theorem integrable_openCoverMeasureEntropy_ergodicComponent {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {𝒰 : Set (Set Ω)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : Dynamics.IsSetCover Set.univ 𝒰) :
    Integrable (fun ω ↦ openCoverMeasureEntropy T (ergodicComponentKernel μ T ω) 𝒰) μ := by
  obtain ⟨η, hη_meas, _, hη_inf⟩ := exists_countable_dense_partitions h𝒰_fin h𝒰_meas h𝒰_cov
  refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop (fun K ↦
      (measurable_range_inf' (fun k ↦
        (measurable_invariants_dynamicalPartitionEntropy_ergodicComponent hT.measurable
          (hη_meas k)).mono (MeasurableSpace.invariants_le T) le_rfl) K).aestronglyMeasurable)
      (tendsto_range_inf'_ergodicComponent hT hη_inf)) (max 0 (Real.log h𝒰_fin.toFinset.card)) ?_
  filter_upwards [ae_measurePreserving_ergodicComponentKernel hT] with ω hmp
  rw [Real.norm_eq_abs, abs_of_nonneg (openCoverMeasureEntropy_nonneg T _ 𝒰)]
  exact (openCoverMeasureEntropy_le_log_card hmp h𝒰_fin h𝒰_meas h𝒰_cov).trans (le_max_right _ _)

/-- **HMRY Ergodic Disintegration Theorem for Open-Cover Measure Entropy**: on a standard Borel
probability space $(\Omega, \mathcal{B}, \mu)$, for any measure-preserving transformation $T$ and
any finite measurable cover $\mathcal{U}$ of `Set.univ`,
$h_\mu(T, \mathcal{U}) = \int_\Omega h_{\kappa_{\mu, T}(\omega)}(T, \mathcal{U})\,d\mu(\omega)$. -/
theorem MeasurePreserving.openCoverMeasureEntropy_eq_integral_ergodicComponent
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {𝒰 : Set (Set Ω)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : Dynamics.IsSetCover Set.univ 𝒰) :
    openCoverMeasureEntropy T μ 𝒰 =
      ∫ ω, openCoverMeasureEntropy T (ergodicComponentKernel μ T ω) 𝒰 ∂μ := by
  have hint_oc := integrable_openCoverMeasureEntropy_ergodicComponent hT h𝒰_fin h𝒰_meas h𝒰_cov
  refine le_antisymm ?_ (by
    rw [openCoverMeasureEntropy_def]
    obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover h𝒰_fin h𝒰_meas h𝒰_cov
    refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ ?_
    rintro _ ⟨ξ, hξ, href, rfl⟩
    rw [hT.dynamicalPartitionEntropy_eq_integral_ergodicComponent hξ]
    exact integral_mono hint_oc (integrable_dynamicalPartitionEntropy_ergodicComponent hT hξ)
      fun ω ↦ openCoverMeasureEntropy_le_dynamicalPartitionEntropy T _ hξ href)
  obtain ⟨η, hη_meas, hη_ref, hη_inf⟩ := exists_countable_dense_partitions h𝒰_fin h𝒰_meas h𝒰_cov
  let g : ℕ → Ω → ℝ := fun K ω ↦ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
    (fun k ↦ dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) (η k))
  have hg_meas_inv (K : ℕ) : Measurable[MeasurableSpace.invariants T] (g K) :=
    measurable_range_inf' (fun k ↦
      measurable_invariants_dynamicalPartitionEntropy_ergodicComponent hT.measurable (hη_meas k)) K
  have hg_int_lim : Tendsto (fun K : ℕ ↦ ∫ ω, g K ω ∂μ) atTop
      (𝓝 (∫ ω, openCoverMeasureEntropy T (ergodicComponentKernel μ T ω) 𝒰 ∂μ)) :=
    tendsto_integral_of_dominated_convergence
      (fun ω ↦ dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) (η 0))
      (fun K ↦ ((hg_meas_inv K).mono (MeasurableSpace.invariants_le T) le_rfl).aestronglyMeasurable)
      (integrable_dynamicalPartitionEntropy_ergodicComponent hT (hη_meas 0))
      (fun K ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.le_inf' _ _ fun k _ ↦
          dynamicalPartitionEntropy_nonneg T (η k))]
        exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ K)))
      (tendsto_range_inf'_ergodicComponent hT hη_inf)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hg_int_lim ε hε
  have hK_le : ∫ ω, g K ω ∂μ ≤
      (∫ ω, openCoverMeasureEntropy T (ergodicComponentKernel μ T ω) 𝒰 ∂μ) + ε := by
    have hd := hK K le_rfl; rw [Real.dist_eq] at hd; linarith [(le_abs_self _).trans hd.le]
  classical
  let A : Fin (K + 1) → Set Ω := fun j ↦
    {ω : Ω | dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) (η j.val) = g K ω}
  let E : Fin (K + 1) → Set Ω := disjointifyFin A
  have hA_inv (j : Fin (K + 1)) : MeasurableSet[MeasurableSpace.invariants T] (A j) := by
    rw [show A j = (fun ω ↦ dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) (η j.val) -
      g K ω) ⁻¹' {0} by ext ω; simp [A, sub_eq_zero]]
    exact ((measurable_invariants_dynamicalPartitionEntropy_ergodicComponent hT.measurable
      (hη_meas j.val)).sub (hg_meas_inv K)) (measurableSet_singleton 0)
  have hE_inv (k : Fin (K + 1)) : MeasurableSet[MeasurableSpace.invariants T] (E k) :=
    (hA_inv k).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hA_inv j)
  have hE_disj : Pairwise (Disjoint on E) := disjointifyFin_pairwiseDisjoint A
  have hE_univ : (⋃ k : Fin (K + 1), E k) = Set.univ := by
    rw [iUnion_disjointifyFin]
    exact Set.eq_univ_of_forall fun ω ↦
      let ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
        (fun k ↦ dynamicalPartitionEntropy T (ergodicComponentKernel μ T ω) (η k))
      Set.mem_iUnion.mpr ⟨⟨k, Finset.mem_range.mp hk⟩, hkeq.symm⟩
  let Q := finpartitionOfDisjoint E hE_disj hE_univ
  have hQ_inv : ∀ C ∈ Q.parts, MeasurableSet[MeasurableSpace.invariants T] C := fun C hC ↦
    let ⟨k, hk⟩ := mem_parts_finpartitionOfDisjoint hC; hk ▸ hE_inv k
  let S_glue : Finset (Set Ω) :=
    Finset.univ.biUnion fun k : Fin (K + 1) ↦ (η k.val).parts.image fun C ↦ E k ∩ C
  have hS_indep : S_glue.SupIndep id :=
    Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
      obtain ⟨k₁, -, hmem₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hs)
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hmem₁
      obtain ⟨k₂, -, hmem₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht)
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hmem₂
      rcases eq_or_ne k₁ k₂ with rfl | hkne
      · exact ((η k₁.val).disjoint hC₁ hC₂ fun h ↦ hst (by rw [h])).mono
          Set.inter_subset_right Set.inter_subset_right
      · exact (hE_disj hkne).mono Set.inter_subset_left Set.inter_subset_left
  have hS_sup : S_glue.sup id = Set.univ := by
    rw [Finset.sup_id_set_eq_sUnion]; refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hE_univ.symm ▸ Set.mem_univ x)
    have hsup : (⋃ C ∈ (η k.val).parts, C) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using (η k.val).sup_parts
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    exact Set.mem_sUnion.mpr ⟨E k ∩ C,
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ⟨C, hC, rfl⟩⟩, hxk, hxC⟩
  let ξ_glue : Finpartition (Set.univ : Set Ω) := Finpartition.ofErase S_glue hS_indep hS_sup
  have hξ_meas : ∀ B ∈ ξ_glue.parts, MeasurableSet B := fun B hB ↦ by
    obtain ⟨k, -, hmem⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hB).2
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hmem; exact (hE_inv k).1.inter (hη_meas k.val C hC)
  have hξ_ref : Dynamics.IsCoverRefinement (ξ_glue.parts : Set (Set Ω)) 𝒰 := fun B hB ↦ by
    obtain ⟨k, -, hmem⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hB).2
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hmem; obtain ⟨U, hU, hCU⟩ := hη_ref k.val C hC
    exact ⟨U, hU, Set.inter_subset_right.trans hCU⟩
  have hglue_cell (k : Fin (K + 1)) :
      μ.real (E k) * dynamicalPartitionEntropy T (ProbabilityTheory.cond μ (E k)) ξ_glue ≤
        ∫ ω in E k, g K ω ∂μ := by
    by_cases hE0 : μ (E k) = 0
    · have hEr : μ.real (E k) = 0 := by simp [Measure.real, hE0]
      rw [setIntegral_measure_zero _ hE0, hEr, zero_mul]
    · have : IsProbabilityMeasure (ProbabilityTheory.cond μ (E k)) :=
        isProbabilityMeasure_cond_of_ne_zero hE0
      have hmpE := measurePreserving_cond_of_invariants hT (hE_inv k)
      have hcond0 : condPartitionEntropy (ProbabilityTheory.cond μ (E k)) ξ_glue (η k.val) = 0 := by
        rw [condPartitionEntropy_eq_double_sum hξ_meas (hη_meas k.val)]
        refine Finset.sum_eq_zero fun B hB ↦ Finset.sum_eq_zero fun C hC ↦ ?_
        obtain ⟨j, -, hmem⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hB).2
        obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hmem
        rcases eq_or_ne j k with rfl | hjk
        · rcases eq_or_ne C' C with rfl | hCC
          · by_cases hC0 : (ProbabilityTheory.cond μ (E j)).real C' = 0
            · simp [hC0]
            · rw [show (ProbabilityTheory.cond μ (E j)).real ((E j ∩ C') ∩ C') =
                  (ProbabilityTheory.cond μ (E j)).real C' by
                    rw [cond_real_apply (hE_inv j).1, cond_real_apply (hE_inv j).1]
                    congr 2; ext x; simp; tauto,
                div_self hC0, Real.negMulLog_one, mul_zero]
          · rw [show (E j ∩ C') ∩ C = ∅ by
                ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
                exact fun ⟨_, hxC'⟩ hxC ↦
                  Set.disjoint_left.mp ((η j.val).disjoint hC' hC hCC) hxC' hxC,
              measureReal_empty, zero_div, Real.negMulLog_zero, mul_zero]
        · rw [show (ProbabilityTheory.cond μ (E k)).real ((E j ∩ C') ∩ C) = 0 by
              rw [cond_real_apply (hE_inv k).1, show ((E j ∩ C') ∩ C) ∩ E k = ∅ by
                ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
                exact fun ⟨⟨hxj, _⟩, _⟩ hxk ↦ Set.disjoint_left.mp (hE_disj hjk) hxj hxk,
                measureReal_empty, zero_div], zero_div, Real.negMulLog_zero, mul_zero]
      have hle_k : dynamicalPartitionEntropy T (ProbabilityTheory.cond μ (E k)) ξ_glue ≤
          dynamicalPartitionEntropy T (ProbabilityTheory.cond μ (E k)) (η k.val) := by
        linarith [hmpE.dynamicalPartitionEntropy_le_add (hη_meas k.val) hξ_meas]
      exact (mul_le_mul_of_nonneg_left hle_k measureReal_nonneg).trans_eq
        ((hT.setIntegral_dynamicalPartitionEntropy_ergodicComponent (hη_meas k.val)
          (hE_inv k)).symm.trans (setIntegral_congr_fun (hE_inv k).1 fun ω hω ↦
            disjointifyFin_subset A k hω))
  have hgK_int : Integrable (g K) μ :=
    (integrable_dynamicalPartitionEntropy_ergodicComponent hT (hη_meas 0)).mono'
      ((hg_meas_inv K).mono (MeasurableSpace.invariants_le T) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.le_inf' _ _ fun k _ ↦
          dynamicalPartitionEntropy_nonneg T (η k))]
        exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ K)))
  calc openCoverMeasureEntropy T μ 𝒰
      ≤ dynamicalPartitionEntropy T μ ξ_glue :=
        openCoverMeasureEntropy_le_dynamicalPartitionEntropy T μ hξ_meas hξ_ref
    _ ≤ ∑ k : Fin (K + 1), ∫ ω in E k, g K ω ∂μ := by
        rw [hT.dynamicalPartitionEntropy_eq_sum_cond_of_invariants hξ_meas hQ_inv,
          sum_parts_finpartitionOfDisjoint _ (by simp)]
        exact Finset.sum_le_sum fun k _ ↦ hglue_cell k
    _ = ∫ ω, g K ω ∂μ := by
        rw [← integral_biUnion_finset Finset.univ (fun k _ ↦ (hE_inv k).1)
          (fun k₁ _ k₂ _ hne ↦ hE_disj hne) (fun _ _ ↦ hgK_int.integrableOn),
          show (⋃ k ∈ (Finset.univ : Finset (Fin (K + 1))), E k) = Set.univ by simpa using hE_univ,
          Measure.restrict_univ]
    _ ≤ (∫ ω, openCoverMeasureEntropy T (ergodicComponentKernel μ T ω) 𝒰 ∂μ) + ε := hK_le

end HMRYDisintegration

section ConvexCombinationApproximation

private lemma integral_finset_sum_smul_measure {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ν : ι → Measure Ω) (φ : Ω → ℝ)
    (hφ : ∀ i ∈ s, Integrable φ (ν i)) :
    ∫ x, φ x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • ν i) = ∑ i ∈ s, w i * ∫ x, φ x ∂(ν i) := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable φ (ν i)) →
      Integrable φ (∑ i ∈ t, ENNReal.ofReal (w i) • ν i) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp [integrable_zero_measure]
    | insert a t ha iht =>
      intro ht; rw [Finset.sum_insert ha]
      exact ((ht a (Finset.mem_insert_self a t)).smul_measure ENNReal.ofReal_ne_top).add_measure
        (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hφs : ∀ i ∈ s, Integrable φ (ν i) := fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure ((hφ a (Finset.mem_insert_self a s)).smul_measure ENNReal.ofReal_ne_top)
        (hint_sum s hφs),
      integral_smul_measure, ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)),
      smul_eq_mul, ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)) hφs]

/-- **Finite convex combination of ergodic measures approximating open-cover entropy and an
observable integral**: on a compact metric space with Borel $\sigma$-algebra, given a
$T$-invariant probability measure $\mu$, a finite open cover $\mathcal{U}$ of `Set.univ`, a
continuous observable $\varphi : \Omega \to \mathbb{R}$, and $\delta > 0$, there exist $j \in
\mathbb{N}$, strictly positive weights $w : \mathrm{Fin}\, j \to \mathbb{R}$ summing to $1$, and
$T$-ergodic probability measures $\nu : \mathrm{Fin}\, j \to \mathrm{ProbabilityMeasure}\, \Omega$
such that
1. $h_\mu(T, \mathcal{U}) \le \sum_i w_i\, h_{\nu_i}(T, \mathcal{U}) + \delta$, and
2. $\bigl|\int \varphi\, d(\sum_i w_i \nu_i) - \int \varphi\, d\mu\bigr| < \delta$. -/
theorem MeasurePreserving.exists_finset_convex_comb_ergodic_openCoverMeasureEntropy_le
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {𝒰 : Set (Set Ω)} (h𝒰_fin : 𝒰.Finite) (h𝒰_open : Dynamics.IsOpenCover Set.univ 𝒰)
    {φ : Ω → ℝ} (hφ : Continuous φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (j : ℕ) (w : Fin j → ℝ) (ν : Fin j → ProbabilityMeasure Ω),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Ergodic T (ν i : Measure Ω)) ∧
      openCoverMeasureEntropy T μ 𝒰 ≤
        (∑ i, w i * openCoverMeasureEntropy T (ν i : Measure Ω) 𝒰) + δ ∧
      |(∫ x, φ x ∂(∑ i : Fin j, ENNReal.ofReal (w i) • (ν i : Measure Ω))) -
        ∫ x, φ x ∂μ| < δ := by
  classical
  have h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U := fun U hU ↦ (h𝒰_open.isOpen hU).measurableSet
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x : Ω, |φ x| ≤ M := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
    refine ⟨max C 0 + 1, by positivity, fun x ↦ ?_⟩
    have hx := hC x (Set.mem_univ x); rw [Real.norm_eq_abs] at hx; linarith [le_max_left C 0]
  have hφ_int_any (τ : Measure Ω) [IsProbabilityMeasure τ] : Integrable φ τ :=
    Integrable.of_bound hφ.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
  let h : Ω → ℝ := fun ω ↦ openCoverMeasureEntropy T (ergodicComponentKernel μ T ω) 𝒰
  let f : Ω → ℝ := fun ω ↦ ∫ x, φ x ∂(ergodicComponentKernel μ T ω)
  have hh_int :=
    integrable_openCoverMeasureEntropy_ergodicComponent hT h𝒰_fin h𝒰_meas h𝒰_open.isSetCover
  have hf_ae : μ[φ | MeasurableSpace.invariants T] =ᵐ[μ] f :=
    condExp_invariants_ae_eq_integral_ergodicComponentKernel T (hφ_int_any μ)
  have hf_bound (ω : Ω) : |f ω| ≤ M := abs_integral_le_integral_abs.trans
    ((integral_mono (hφ_int_any _).abs (integrable_const M) hM).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
  have hf_integral : ∫ ω, f ω ∂μ = ∫ x, φ x ∂μ := by
    rw [← integral_congr_ae hf_ae, integral_condExp (MeasurableSpace.invariants_le T)]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0; simp at hN; linarith [div_pos (mul_pos two_pos hM_pos) hδ]
  have hwidth : 2 * M / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    exact ((div_lt_iff₀ hδ).mp hN).trans_eq (mul_comm _ _)
  let f₀ : Ω → ℝ := fun ω ↦ max (-M) (min M (μ[φ | MeasurableSpace.invariants T] ω))
  have hf₀_meas : Measurable f₀ := measurable_const.max (measurable_const.min
    ((stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le T)).measurable))
  have hf₀_ae : f₀ =ᵐ[μ] f := hf_ae.mono fun ω hω ↦ by
    dsimp only [f₀]; rw [hω]; have hb := abs_le.mp (hf_bound ω)
    rw [min_eq_right hb.2, max_eq_right hb.1]
  have hf₀_int : Integrable f₀ μ :=
    Integrable.of_bound hf₀_meas.aestronglyMeasurable M (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  let bin : Ω → Fin (N + 1) := fun ω ↦ binUnit N ((f₀ ω + M) / (2 * M))
  have hbin_meas : @Measurable Ω (Fin (N + 1)) _ ⊤ bin :=
    measurable_binUnit N ((hf₀_meas.add measurable_const).div_const _)
  let C : Fin (N + 1) → Set Ω := fun r ↦ bin ⁻¹' {r}
  have hC_meas (r : Fin (N + 1)) : MeasurableSet (C r) :=
    hbin_meas MeasurableSpace.measurableSet_top
  have hC_disj : Pairwise (Disjoint on C) := fun r₁ r₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦
    hne ((Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂))
  have hC_union : (⋃ r ∈ (Finset.univ : Finset (Fin (N + 1))), C r) = Set.univ := by
    ext ω; simp [C]
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun r ↦ 0 < μ.real (C r)
  have hint_pos_cells (u : Ω → ℝ) (hu : Integrable u μ) :
      ∫ ω, u ω ∂μ = ∑ r : S, ∫ ω in C r.val, u ω ∂μ := by
    conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← hC_union]
    rw [integral_biUnion_finset Finset.univ (fun r _ ↦ hC_meas r) (fun _ _ _ _ hne ↦ hC_disj hne)
        (fun _ _ ↦ hu.integrableOn),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r ↦ 0 < μ.real (C r)),
      Finset.sum_eq_zero (s := Finset.univ.filter fun r ↦ ¬0 < μ.real (C r)) fun r hr ↦ by
        have hEr0 : μ.real (C r) = 0 :=
          le_antisymm (not_lt.mp (Finset.mem_filter.mp hr).2) measureReal_nonneg
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hEr0
        exact setIntegral_measure_zero _ (hEr0.resolve_right (measure_ne_top μ _)),
      add_zero, ← Finset.sum_coe_sort S]
  have hpick (r : Fin (N + 1)) (hr : r ∈ S) :
      ∃ ω ∈ C r, Ergodic T (ergodicComponentKernel μ T ω) ∧ f₀ ω = f ω ∧
        (∫ x in C r, h x ∂μ) / μ.real (C r) ≤ h ω := by
    have hr_pos : 0 < μ.real (C r) := (Finset.mem_filter.mp hr).2
    have hμCr_ne : μ (C r) ≠ 0 := fun h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hr_pos; exact lt_irrefl 0 hr_pos
    let avg : ℝ := (∫ x in C r, h x ∂μ) / μ.real (C r)
    by_contra hnone; push Not at hnone
    have hdiff_pos : ∀ᵐ ω ∂(μ.restrict (C r)), 0 < avg - h ω := by
      filter_upwards [ae_restrict_mem (hC_meas r),
        ae_restrict_of_ae (ae_ergodic_ergodicComponentKernel hT),
        ae_restrict_of_ae hf₀_ae] with ω hωC herg hf0 using sub_pos.mpr (hnone ω hωC herg hf0)
    have hint_pos : 0 < ∫ ω in C r, (avg - h ω) ∂μ := by
      have : NeZero (μ.restrict (C r)) := ⟨fun h0 ↦ by
        have := congrArg (fun τ : Measure Ω ↦ τ Set.univ) h0
        simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at this
        exact hμCr_ne this⟩
      exact (integral_pos_iff_support_of_nonneg_ae (hdiff_pos.mono fun _ h ↦ h.le)
        ((integrable_const avg).sub hh_int.integrableOn)).mpr (by
          rw [measure_congr (hdiff_pos.mono fun ω hω ↦ by simp [Function.mem_support, hω.ne'] :
            Function.support (fun ω ↦ avg - h ω) =ᵐ[μ.restrict (C r)] Set.univ),
            Measure.restrict_apply_univ]
          exact pos_iff_ne_zero.mpr hμCr_ne)
    rw [integral_sub (integrable_const avg).integrableOn hh_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_div_cancel₀ _ hr_pos.ne', sub_self] at hint_pos
    exact lt_irrefl 0 hint_pos
  choose ωr hωr_mem hωr_erg hωr_f hωr_h using fun r : S ↦ hpick r.val r.property
  let j := S.card; let e : Fin j ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w : Fin j → ℝ := fun i ↦ μ.real (C (e i).val)
  let ν : Fin j → ProbabilityMeasure Ω := fun i ↦ ergodicComponentProbMeasure μ T (ωr (e i))
  have hw_pos (i : Fin j) : 0 < w i := (Finset.mem_filter.mp (e i).property).2
  have hsum_S : ∑ r : S, μ.real (C r.val) = 1 := by
    simpa [setIntegral_const, integral_const, probReal_univ] using
      (hint_pos_cells (fun _ ↦ (1 : ℝ)) (integrable_const 1)).symm
  have hw_sum : ∑ i : Fin j, w i = 1 := by
    change ∑ i : Fin j, μ.real (C (e i).val) = 1
    rw [Equiv.sum_comp e (fun r : S ↦ μ.real (C r.val)), hsum_S]
  have hν_erg (i : Fin j) : Ergodic T (ν i : Measure Ω) := by
    dsimp only [ν]; rw [coe_ergodicComponentProbMeasure]; exact hωr_erg (e i)
  have hent_le : openCoverMeasureEntropy T μ 𝒰 ≤
      (∑ i : Fin j, w i * openCoverMeasureEntropy T (ν i : Measure Ω) 𝒰) + δ := by
    have hrew : ∑ i : Fin j, w i * openCoverMeasureEntropy T (ν i : Measure Ω) 𝒰 =
        ∑ r : S, μ.real (C r.val) * h (ωr r) := by
      simp_rw [show ∀ i : Fin j, w i * openCoverMeasureEntropy T (ν i : Measure Ω) 𝒰 =
        μ.real (C (e i).val) * h (ωr (e i)) from fun i ↦ by
          dsimp only [w, ν, h]; rw [coe_ergodicComponentProbMeasure]]
      exact Equiv.sum_comp e (fun r : S ↦ μ.real (C r.val) * h (ωr r))
    have hle0 : ∫ ω, h ω ∂μ ≤ ∑ i : Fin j, w i * openCoverMeasureEntropy T (ν i : Measure Ω) 𝒰 := by
      rw [hint_pos_cells h hh_int, hrew]
      exact Finset.sum_le_sum fun r _ ↦
        ((div_le_iff₀ (Finset.mem_filter.mp r.property).2).mp (hωr_h r)).trans_eq (mul_comm _ _)
    rw [hT.openCoverMeasureEntropy_eq_integral_ergodicComponent h𝒰_fin h𝒰_meas h𝒰_open.isSetCover]
    exact hle0.trans (by linarith)
  have hbin_diff (r : S) : ∀ ω ∈ C r.val, |f₀ (ωr r) - f₀ ω| ≤ 2 * M / N := fun ω hω ↦ by
    have hbounds (x : Ω) (hx : x ∈ C r.val) : (r.val.val : ℝ) / N ≤ (f₀ x + M) / (2 * M) ∧
        (f₀ x + M) / (2 * M) ≤ ((r.val.val : ℝ) + 1) / N := by
      have hmin_eq : (binUnit N ((f₀ x + M) / (2 * M))).val = r.val.val := congrArg Fin.val hx
      have hf₀_lo : -M ≤ f₀ x := le_max_left _ _
      have hf₀_hi : f₀ x ≤ M := max_le (by linarith) (min_le_left _ _)
      rw [← hmin_eq]
      exact binUnit_bounds hN_pos (div_nonneg (by linarith) (by positivity))
        ((div_le_one (by positivity)).mpr (by linarith))
    have hb1 := hbounds (ωr r) (hωr_mem r); have hb2 := hbounds ω hω
    have hq_diff : |(f₀ (ωr r) - f₀ ω) / (2 * M)| ≤ 1 / (N : ℝ) := by
      rw [show (f₀ (ωr r) - f₀ ω) / (2 * M) =
        (f₀ (ωr r) + M) / (2 * M) - (f₀ ω + M) / (2 * M) by ring, abs_le]
      have hsub : ((r.val.val : ℝ) + 1) / N - (r.val.val : ℝ) / N = 1 / (N : ℝ) := by ring
      constructor <;> linarith
    rw [abs_div, abs_of_pos (mul_pos two_pos hM_pos), div_le_iff₀ (mul_pos two_pos hM_pos)]
      at hq_diff
    exact hq_diff.trans_eq (by ring)
  have hphi_lt :
      |(∫ x, φ x ∂(∑ i : Fin j, ENNReal.ofReal (w i) • (ν i : Measure Ω))) - ∫ x, φ x ∂μ| < δ := by
    rw [integral_finset_sum_smul_measure Finset.univ w (fun i _ ↦ (hw_pos i).le)
      (fun i ↦ (ν i : Measure Ω)) φ (fun i _ ↦ hφ_int_any _)]
    have hsum_lhs : ∑ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure Ω) =
        ∑ r : S, ∫ _ω in C r.val, f₀ (ωr r) ∂μ := by
      simp_rw [show ∀ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure Ω) =
        μ.real (C (e i).val) * f (ωr (e i)) from fun i ↦ by
          dsimp only [w, ν, f]; rw [coe_ergodicComponentProbMeasure]]
      rw [Equiv.sum_comp e (fun r : S ↦ μ.real (C r.val) * f (ωr r))]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [setIntegral_const, smul_eq_mul, hωr_f r]
    rw [hsum_lhs, ← hf_integral, ← integral_congr_ae hf₀_ae, hint_pos_cells f₀ hf₀_int,
      ← Finset.sum_sub_distrib]
    calc |∑ r : S, ((∫ _ω in C r.val, f₀ (ωr r) ∂μ) - ∫ ω in C r.val, f₀ ω ∂μ)|
        ≤ ∑ r : S, |(∫ _ω in C r.val, f₀ (ωr r) ∂μ) - ∫ ω in C r.val, f₀ ω ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : S, μ.real (C r.val) * (2 * M / N) := Finset.sum_le_sum fun r _ ↦ by
          rw [← integral_sub (integrable_const _).integrableOn hf₀_int.integrableOn]
          exact abs_integral_le_integral_abs.trans
            ((setIntegral_mono_on ((integrable_const _).sub hf₀_int).abs.integrableOn
              (integrable_const _).integrableOn (hC_meas r.val) (hbin_diff r)).trans_eq
              (by rw [setIntegral_const, smul_eq_mul]))
      _ = 2 * M / N := by rw [← Finset.sum_mul, hsum_S, one_mul]
      _ < δ := hwidth
  exact ⟨j, w, ν, hw_pos, hw_sum, hν_erg, hent_le, hphi_lt⟩

end ConvexCombinationApproximation
section Witnesses
/-- Nontrivial separation witnesses for open-cover measure entropy:
(i) a nontrivial probability dynamical system and finite measurable cover with open-cover measure
entropy `0`, and (ii) a nontrivial probability dynamical system and finite measurable cover with
strictly positive open-cover measure entropy. -/
theorem exists_nontrivial_openCoverMeasureEntropy_zero_and_pos :
    (∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (T : X → X) (𝒰 : Set (Set X)),
        MeasurePreserving T μ μ ∧ 𝒰.Finite ∧ (∀ U ∈ 𝒰, MeasurableSet U) ∧
          Dynamics.IsSetCover Set.univ 𝒰 ∧ openCoverMeasureEntropy T μ 𝒰 = 0) ∧
    (∃ (Y : Type) (_ : Nontrivial Y) (_ : MeasurableSpace Y) (ν : Measure Y)
        (_ : IsProbabilityMeasure ν) (S : Y → Y) (𝒱 : Set (Set Y)),
        MeasurePreserving S ν ν ∧ 𝒱.Finite ∧ (∀ U ∈ 𝒱, MeasurableSet U) ∧
          Dynamics.IsSetCover Set.univ 𝒱 ∧ 0 < openCoverMeasureEntropy S ν 𝒱) := by
  obtain ⟨⟨X, hX, hXm, μ, hμ, T, P, hT, hP, _, h0⟩,
    ⟨Y, hY, hYm, ν, hν, S, Q, hS, hQ, hpos⟩⟩ :=
    exists_nontrivial_infoFun_dynamicalRefinement_zero_and_pos
  refine ⟨⟨X, hX, hXm, μ, hμ, T, (P.parts : Set (Set X)), hT, P.parts.finite_toSet, hP,
      by rw [Dynamics.isSetCover_iff, ← Finset.sup_id_set_eq_sUnion, P.sup_parts],
      le_antisymm ((openCoverMeasureEntropy_le_dynamicalPartitionEntropy T μ hP
        (Dynamics.IsCoverRefinement.refl _)).trans_eq h0) (openCoverMeasureEntropy_nonneg T μ _)⟩,
    ⟨Y, hY, hYm, ν, hν, S, (Q.parts : Set (Set Y)), hS, Q.parts.finite_toSet, hQ,
      by rw [Dynamics.isSetCover_iff, ← Finset.sup_id_set_eq_sUnion, Q.sup_parts],
      hpos.trans_le (by
        rw [openCoverMeasureEntropy_def]
        refine le_csInf ⟨_, Q, hQ, Dynamics.IsCoverRefinement.refl _, rfl⟩ ?_
        rintro _ ⟨ξ, hξ, href, rfl⟩
        have hcond0 : condPartitionEntropy ν Q ξ = 0 :=
          condPartitionEntropy_eq_zero_of_le ν (fun C hC ↦ href C hC)
        linarith [hS.dynamicalPartitionEntropy_le_add hξ hQ])⟩⟩
end Witnesses
end MeasureTheory
