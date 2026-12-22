module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Topological.MeasureExpansive.Basic
public import Mathlib.Probability.ProductMeasure

import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Bilateral Product Shifts, Infinite Entropy, and Unit-Interval Homeomorphism Rigidity

This module establishes the ergodic, mixing, and Kolmogorov–Sinai entropy properties of bilateral
independent product shifts on `ℤ → α` under `MeasureTheory.Measure.infinitePi`, including the
divergence `kolmogorovSinaiEntropy = ⊤` for atomless Borel probability measures on separable metric
spaces, and proves that every self-homeomorphism `g : unitInterval ≃ₜ unitInterval` has zero Bowen
separated subset entropy (hence is entropy-expansive and upper/lower mmd-expansive) yet fails
topological two-sided expansivity.

## Main declarations

- `PaperLib.MeasureTheory.twoSidedShiftMeasurableEquiv`,
  `PaperLib.MeasureTheory.coe_twoSidedShiftMeasurableEquiv_eq_twoSidedShift`,
  `PaperLib.MeasureTheory.measurePreserving_twoSidedShiftMeasurableEquiv_infinitePi`,
  `PaperLib.MeasureTheory.isStronglyMixing_twoSidedShiftMeasurableEquiv_infinitePi`,
  `PaperLib.MeasureTheory.tendsto_measure_inter_preimage_twoSidedShiftMeasurableEquiv_infinitePi`,
  `PaperLib.MeasureTheory.isWeaklyMixing_twoSidedShiftMeasurableEquiv_infinitePi`,
  `PaperLib.MeasureTheory.ergodic_twoSidedShiftMeasurableEquiv_infinitePi`: bilateral shift
  measurable equivalence, shift invariance, strong/weak mixing, and ergodicity, together with
  topological specializations `PaperLib.Dynamics.isStronglyMixing_twoSidedShift_infinitePi`,
  `PaperLib.Dynamics.tendsto_measure_inter_preimage_twoSidedShift_infinitePi`,
  `PaperLib.Dynamics.isWeaklyMixing_twoSidedShift_infinitePi`, and
  `PaperLib.Dynamics.ergodic_twoSidedShift_infinitePi`.
- `PaperLib.MeasureTheory.dynamicalPartitionEntropy_twoSidedShiftMeasurableEquiv_coordZero`,
  `PaperLib.MeasureTheory.partitionEntropy_le_kolmogorovSinaiEntropy_twoSidedShiftMeasurableEquiv`,
  `PaperLib.MeasureTheory.kolmogorovSinaiEntropy_twoSidedShiftMeasurableEquiv_infinitePi_eq_top`,
  `PaperLib.Dynamics.dynamicalPartitionEntropy_twoSidedShift_coordZero`,
  `PaperLib.Dynamics.partitionEntropy_le_kolmogorovSinaiEntropy_twoSidedShift`,
  `PaperLib.Dynamics.kolmogorovSinaiEntropy_twoSidedShift_infinitePi_eq_top`: time-zero partition
  entropy and infinite Kolmogorov–Sinai entropy on separable metric spaces with atomless laws.
- `PaperLib.Dynamics.sepSubsetEntropy_homeomorph_unitInterval`,
  `PaperLib.Dynamics.isEntropyExpansive_homeomorph_unitInterval`,
  `PaperLib.Dynamics.isUpperMmdExpansive_homeomorph_unitInterval`,
  `PaperLib.Dynamics.isLowerMmdExpansive_homeomorph_unitInterval`,
  `PaperLib.Dynamics.not_isTwoSidedExpansive_homeomorph_unitInterval`: entropy/mmd-expansiveness
  vs. topological non-expansiveness on `unitInterval`.

## References

- Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.
- Anatole Katok and Boris Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications **54**, Cambridge University Press, Cambridge,
  1995, `doi:10.1017/cbo9780511809187`.
- Rufus Bowen, *Entropy for group endomorphisms and homogeneous spaces*, Trans. Amer. Math. Soc.
  (1971), `doi:10.1090/s0002-9947-1971-0274707-x`.
- Rufus Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. **164** (1972), 323–331,
  `doi:10.1090/s0002-9947-1972-0285689-x`.
* Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*, arXiv:2610.09482
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Set Topology TopologicalSpace
open scoped ENNReal NNReal

/-! ## Section 1: Bilateral Independent Product Shifts and Infinite Entropy -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section TwoSidedShiftMeasurableEquiv

/-- The bilateral left shift measurable equivalence `(ℤ → α) ≃ᵐ (ℤ → α)` sending `ω` to
`k ↦ ω (k + 1)` with inverse `k ↦ ω (k - 1)`, constructed via `MeasurableEquiv.piCongrLeft` along
`(Equiv.addRight (1 : ℤ)).symm`. -/
@[expose] def twoSidedShiftMeasurableEquiv (α : Type*) [MeasurableSpace α] :
    (ℤ → α) ≃ᵐ (ℤ → α) :=
  MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ α) (Equiv.addRight (1 : ℤ)).symm

/-- Definitional unfolding of `PaperLib.MeasureTheory.twoSidedShiftMeasurableEquiv`. -/
lemma twoSidedShiftMeasurableEquiv_def (α : Type*) [MeasurableSpace α] :
    twoSidedShiftMeasurableEquiv α =
      MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ α) (Equiv.addRight (1 : ℤ)).symm := rfl

@[simp, grind =]
lemma twoSidedShiftMeasurableEquiv_apply {α : Type*} [MeasurableSpace α] (ω : ℤ → α) (k : ℤ) :
    twoSidedShiftMeasurableEquiv α ω k = ω (k + 1) := by
  rw [twoSidedShiftMeasurableEquiv_def, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, cast_eq]; rfl

@[simp, grind =]
lemma twoSidedShiftMeasurableEquiv_symm_apply {α : Type*} [MeasurableSpace α]
    (ω : ℤ → α) (k : ℤ) :
    (twoSidedShiftMeasurableEquiv α).symm ω k = ω (k - 1) := by
  have h := congrFun ((twoSidedShiftMeasurableEquiv α).apply_symm_apply ω) (k - 1)
  rwa [twoSidedShiftMeasurableEquiv_apply, sub_add_cancel] at h

@[simp]
lemma twoSidedShiftMeasurableEquiv_iterate_apply {α : Type*} [MeasurableSpace α] (n : ℕ)
    (ω : ℤ → α) (k : ℤ) :
    (⇑(twoSidedShiftMeasurableEquiv α))^[n] ω k = ω (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', twoSidedShiftMeasurableEquiv_apply, ih]
    exact congrArg ω (by omega)

/-- When `α` carries a topology, the underlying map of
`PaperLib.MeasureTheory.twoSidedShiftMeasurableEquiv` coincides with `Dynamics.twoSidedShift α`. -/
theorem coe_twoSidedShiftMeasurableEquiv_eq_twoSidedShift (α : Type*) [TopologicalSpace α]
    [MeasurableSpace α] :
    (⇑(twoSidedShiftMeasurableEquiv α) : (ℤ → α) → (ℤ → α)) = ⇑(Dynamics.twoSidedShift α) :=
  funext fun ω ↦ funext fun k ↦
    (twoSidedShiftMeasurableEquiv_apply ω k).trans (Dynamics.twoSidedShift_apply ω k).symm

private lemma coe_twoSidedShiftMeasurableEquiv_eq_coordShift (α : Type*) [MeasurableSpace α] :
    (⇑(twoSidedShiftMeasurableEquiv α) : (ℤ → α) → (ℤ → α)) = coordShift (· + (1 : ℤ)) :=
  funext fun ω ↦ funext fun k ↦
    (twoSidedShiftMeasurableEquiv_apply ω k).trans (coordShift_apply (· + (1 : ℤ)) ω k).symm

/-- The bilateral shift `PaperLib.MeasureTheory.twoSidedShiftMeasurableEquiv α` preserves the
bilateral independent product probability measure
`MeasureTheory.Measure.infinitePi (fun _ : ℤ ↦ ν)`. -/
theorem measurePreserving_twoSidedShiftMeasurableEquiv_infinitePi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    MeasurePreserving (twoSidedShiftMeasurableEquiv α)
      (Measure.infinitePi fun _ : ℤ ↦ ν) (Measure.infinitePi fun _ : ℤ ↦ ν) where
  measurable := (twoSidedShiftMeasurableEquiv α).measurable
  map_eq := Measure.infinitePi_map_piCongrLeft (fun _ : ℤ ↦ ν) (Equiv.addRight (1 : ℤ)).symm

/-- **Strong mixing of bilateral independent product shifts**: for any probability space `(α, ν)`,
`PaperLib.MeasureTheory.twoSidedShiftMeasurableEquiv α` is strongly mixing with respect to
`MeasureTheory.Measure.infinitePi (fun _ : ℤ ↦ ν)`. -/
theorem isStronglyMixing_twoSidedShiftMeasurableEquiv_infinitePi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    IsStronglyMixing (twoSidedShiftMeasurableEquiv α) (Measure.infinitePi fun _ : ℤ ↦ ν) := by
  rw [coe_twoSidedShiftMeasurableEquiv_eq_coordShift]
  exact isStronglyMixing_coordShift_add_infinitePi ν (a := (1 : ℤ)) fun n hn ↦ by simp [hn]

/-- Explicit `ℝ≥0∞`-valued asymptotic independence for the bilateral independent product shift:
`𝔑(E₁ ∩ σ⁻ⁿ(E₂)) → 𝔑(E₁) * 𝔑(E₂)` as `n → ∞` for all measurable sets `E₁, E₂ ⊆ (ℤ → α)`. -/
theorem tendsto_measure_inter_preimage_twoSidedShiftMeasurableEquiv_infinitePi {α : Type*}
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] {E₁ E₂ : Set (ℤ → α)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℤ ↦ ν)
        (E₁ ∩ (⇑(twoSidedShiftMeasurableEquiv α))^[n] ⁻¹' E₂))
      atTop (𝓝 ((Measure.infinitePi fun _ : ℤ ↦ ν) E₁ *
        (Measure.infinitePi fun _ : ℤ ↦ ν) E₂)) := by
  let m : Measure (ℤ → α) := Measure.infinitePi fun _ : ℤ ↦ ν
  have hsm := (isStronglyMixing_prob_iff.mp
    (isStronglyMixing_twoSidedShiftMeasurableEquiv_infinitePi ν)).2 hE₂ hE₁
  have hreal : Tendsto (fun n : ℕ ↦ m.real (E₁ ∩ (⇑(twoSidedShiftMeasurableEquiv α))^[n] ⁻¹' E₂))
      atTop (𝓝 (m.real E₁ * m.real E₂)) := by
    rw [mul_comm (m.real E₁)]
    exact hsm.congr fun n ↦ by rw [Set.inter_comm]
  have hofReal := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_mul measureReal_nonneg] at hofReal
  simp only [Measure.real] at hofReal
  rw [ENNReal.ofReal_toReal (measure_ne_top m E₁),
    ENNReal.ofReal_toReal (measure_ne_top m E₂)] at hofReal
  exact hofReal.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top m _)

/-- Weak mixing of bilateral independent product shifts. -/
theorem isWeaklyMixing_twoSidedShiftMeasurableEquiv_infinitePi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    IsWeaklyMixing (twoSidedShiftMeasurableEquiv α) (Measure.infinitePi fun _ : ℤ ↦ ν) :=
  (isStronglyMixing_twoSidedShiftMeasurableEquiv_infinitePi ν).isWeaklyMixing

/-- **Ergodicity of bilateral independent product shifts**: for any probability space `(α, ν)`,
`PaperLib.MeasureTheory.twoSidedShiftMeasurableEquiv α` is ergodic with respect to
`MeasureTheory.Measure.infinitePi (fun _ : ℤ ↦ ν)`. -/
theorem ergodic_twoSidedShiftMeasurableEquiv_infinitePi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    Ergodic (twoSidedShiftMeasurableEquiv α) (Measure.infinitePi fun _ : ℤ ↦ ν) :=
  (isStronglyMixing_twoSidedShiftMeasurableEquiv_infinitePi ν).ergodic

end TwoSidedShiftMeasurableEquiv

section BilateralShiftEntropy

private lemma sum_erase_empty_image_prod {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  classical
  have heq : (P ⊓ Q).parts =
      ((P.parts ×ˢ Q.parts).filter fun ab ↦ ab.1 ∩ ab.2 ≠ ∅).image (fun ab ↦ ab.1 ∩ ab.2) := by
    ext C
    simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨hC, a, b, hab, h⟩ ↦ ⟨a, b, ⟨hab, h ▸ hC⟩, h⟩,
      fun ⟨a, b, ⟨hab, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, b, hab, h⟩⟩
  have hinj : Set.InjOn (fun ab : Set X × Set X ↦ ab.1 ∩ ab.2)
      ↑((P.parts ×ˢ Q.parts).filter fun ab ↦ ab.1 ∩ ab.2 ≠ ∅) := by
    intro ab₁ h₁ ab₂ h₂ h12
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
    by_contra hne
    have hdisj : Disjoint (ab₁.1 ∩ ab₁.2) (ab₂.1 ∩ ab₂.2) := by
      rcases ne_or_eq ab₁.1 ab₂.1 with hA | hA
      · exact (P.disjoint h₁.1.1 h₂.1.1 hA).mono Set.inter_subset_left Set.inter_subset_left
      · exact (Q.disjoint h₁.1.2 h₂.1.2 fun hB ↦ hne (Prod.ext hA hB)).mono
          Set.inter_subset_right Set.inter_subset_right
    change ab₁.1 ∩ ab₁.2 = ab₂.1 ∩ ab₂.2 at h12
    rw [← h12] at hdisj
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp hdisj)
  rw [heq, Finset.sum_image hinj, ← Finset.sum_product']
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ab _ hnot ↦ ?_
  simp only [Finset.mem_filter, not_and, Classical.not_not] at hnot
  rw [hnot ‹ab ∈ P.parts ×ˢ Q.parts›, hg]

private lemma sum_measureReal_parts {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∑ A ∈ P.parts, μ.real A = 1 := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have h := (congrArg μ.real hsup).symm.trans
    (measureReal_biUnion_finset (μ := μ) P.supIndep.pairwiseDisjoint hP)
  simpa [Measure.real] using h.symm

private lemma partitionEntropy_inf_of_indep {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    (hind : ∀ A ∈ P.parts, ∀ B ∈ Q.parts, μ (A ∩ B) = μ A * μ B) :
    partitionEntropy μ (P ⊓ Q) = partitionEntropy μ P + partitionEntropy μ Q := by
  rw [partitionEntropy_def, sum_erase_empty_image_prod P Q _ (by simp)]
  have hexp : ∑ A ∈ P.parts, ∑ B ∈ Q.parts, Real.negMulLog (μ.real (A ∩ B)) =
      ∑ A ∈ P.parts, ∑ B ∈ Q.parts,
        (μ.real B * Real.negMulLog (μ.real A) + μ.real A * Real.negMulLog (μ.real B)) :=
    Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ by
      have hmul : μ.real (A ∩ B) = μ.real A * μ.real B := by
        simp only [Measure.real, hind A hA B hB, ENNReal.toReal_mul]
      rw [hmul, Real.negMulLog_mul]
  rw [hexp]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_measureReal_parts μ hQ, one_mul]
  rw [← Finset.sum_mul, sum_measureReal_parts μ hP, one_mul,
    ← partitionEntropy_def, ← partitionEntropy_def]

private lemma measurable_blockSigma_shift {α : Type*} [MeasurableSpace α] {S T : Set ℤ}
    (hST : ∀ k ∈ T, k + 1 ∈ S) :
    @Measurable (ℤ → α) (ℤ → α)
      (TauCeti.Probability.blockSigma (fun k (ω : ℤ → α) ↦ ω k) S)
      (TauCeti.Probability.blockSigma (fun k (ω : ℤ → α) ↦ ω k) T)
      (twoSidedShiftMeasurableEquiv α) := by
  let Z : ℤ → (ℤ → α) → α := fun k ω ↦ ω k
  rw [measurable_iff_comap_le, TauCeti.Probability.blockSigma_def, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun k hk ↦ ?_
  have hcomp : Z k ∘ ⇑(twoSidedShiftMeasurableEquiv α) = Z (k + 1) :=
    funext fun ω ↦ twoSidedShiftMeasurableEquiv_apply ω k
  rw [hcomp]
  exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (hST k hk)).comap_le

private lemma measurableSet_blockSigma_dynamicalRefinement_coordZero {α : Type*}
    [MeasurableSpace α] {P : Finpartition (Set.univ : Set α)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (n : ℕ) :
    ∀ C ∈ ((P.preimage fun ω : ℤ → α ↦ ω 0).dynamicalRefinement
        (twoSidedShiftMeasurableEquiv α) n).parts,
      MeasurableSet[TauCeti.Probability.blockSigma (fun k (ω : ℤ → α) ↦ ω k)
        (Finset.Ico (0 : ℤ) n : Set ℤ)] C := by
  let Z : ℤ → (ℤ → α) → α := fun k ω ↦ ω k
  induction n with
  | zero =>
    exact fun C hC ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC)) ▸ .univ
  | succ n ih =>
    intro C hC; rw [Finpartition.dynamicalRefinement_succ] at hC
    obtain ⟨_, A, B, ⟨hA, hB⟩, rfl⟩ := by
      simpa only [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image, Finset.mem_product,
        Prod.exists] using hC
    obtain ⟨_, E, hE, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA
    obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
    exact ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (by simp)) (hP E hE)).inter
      ((measurable_blockSigma_shift fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk ⊢; omega) (ih D hD))

/-- **Time-zero partition entropy of a bilateral independent product shift**: for any probability
space `(α, ν)` and any finite measurable partition `P` of `α`, the pullback partition
`P.preimage (fun ω : ℤ → α ↦ ω 0)` has dynamical partition entropy equal to `partitionEntropy ν P`
under `PaperLib.MeasureTheory.twoSidedShiftMeasurableEquiv α`. -/
theorem dynamicalPartitionEntropy_twoSidedShiftMeasurableEquiv_coordZero {α : Type*}
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {P : Finpartition (Set.univ : Set α)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    dynamicalPartitionEntropy (twoSidedShiftMeasurableEquiv α)
        (Measure.infinitePi fun _ : ℤ ↦ ν) (P.preimage fun ω : ℤ → α ↦ ω 0) =
      partitionEntropy ν P := by
  let m : Measure (ℤ → α) := Measure.infinitePi fun _ : ℤ ↦ ν
  let σ : (ℤ → α) → (ℤ → α) := ⇑(twoSidedShiftMeasurableEquiv α)
  let P₀ : Finpartition (Set.univ : Set (ℤ → α)) := P.preimage fun ω : ℤ → α ↦ ω 0
  let Z : ℤ → (ℤ → α) → α := fun k ω ↦ ω k
  have hmp : MeasurePreserving σ m m := measurePreserving_twoSidedShiftMeasurableEquiv_infinitePi ν
  have hP₀_meas : ∀ A ∈ P₀.parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP (measurable_pi_apply 0)
  have hP₀_ent : partitionEntropy m P₀ = partitionEntropy ν P :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν) 0).partitionEntropy_preimage hP
  have hindep : ProbabilityTheory.iIndepFun Z m :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hn_ent (n : ℕ) :
      partitionEntropy m (P₀.dynamicalRefinement σ n) = (n : ℝ) * partitionEntropy ν P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finpartition.dynamicalRefinement_succ]
      let Q₂ := (P₀.dynamicalRefinement σ n).preimage σ
      have hRn_meas : ∀ D ∈ (P₀.dynamicalRefinement σ n).parts, MeasurableSet D :=
        fun _ ↦ P₀.measurableSet_of_mem_dynamicalRefinement hP₀_meas hmp.measurable n
      have hQ₂_meas : ∀ B ∈ Q₂.parts, MeasurableSet B :=
        fun _ ↦ Finpartition.measurableSet_of_mem_preimage hRn_meas hmp.measurable
      have hind_blk := TauCeti.Probability.indep_blockSigma_of_disjoint
        hindep (fun k ↦ measurable_pi_apply k)
        (by simp [Set.disjoint_singleton_left] :
          Disjoint ({(0 : ℤ)} : Set ℤ) (Finset.Ico (1 : ℤ) ((n + 1 : ℕ) : ℤ) : Set ℤ))
      have hind_parts (A) (hA : A ∈ P₀.parts) (B) (hB : B ∈ Q₂.parts) : m (A ∩ B) = m A * m B := by
        obtain ⟨_, E, hE, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA
        obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
        exact (ProbabilityTheory.Indep_iff _ _ m).mp hind_blk _ _
          ((TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (0 : ℤ))) (hP E hE))
          ((measurable_blockSigma_shift fun k hk ↦ by
            simp only [Finset.mem_coe, Finset.mem_Ico] at hk ⊢; omega)
            (measurableSet_blockSigma_dynamicalRefinement_coordZero hP n D hD))
      rw [partitionEntropy_inf_of_indep m hP₀_meas hQ₂_meas hind_parts, hP₀_ent,
        hmp.partitionEntropy_preimage hRn_meas, ih, Nat.cast_add, Nat.cast_one]; ring
  refine tendsto_nhds_unique (hmp.tendsto_partitionEntropy_div hP₀_meas)
    (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_))
  dsimp only; rw [hn_ent n, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- Lower bound `ENNReal.ofReal (partitionEntropy ν P) ≤ kolmogorovSinaiEntropy` for any finite
measurable partition `P` of the state space `(α, ν)` of a bilateral independent product shift. -/
theorem partitionEntropy_le_kolmogorovSinaiEntropy_twoSidedShiftMeasurableEquiv {α : Type*}
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {P : Finpartition (Set.univ : Set α)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ENNReal.ofReal (partitionEntropy ν P) ≤
      kolmogorovSinaiEntropy (twoSidedShiftMeasurableEquiv α)
        (Measure.infinitePi fun _ : ℤ ↦ ν) := by
  rw [← dynamicalPartitionEntropy_twoSidedShiftMeasurableEquiv_coordZero ν hP,
    kolmogorovSinaiEntropy_def]
  exact le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set (ℤ → α)))
      (_ : ∀ B ∈ Q.parts, MeasurableSet B) ↦
    ENNReal.ofReal (dynamicalPartitionEntropy (twoSidedShiftMeasurableEquiv α)
      (Measure.infinitePi fun _ : ℤ ↦ ν) Q))
    (P.preimage fun ω : ℤ → α ↦ ω 0)
    (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP (measurable_pi_apply 0))

private lemma exists_finpartition_measureReal_le_inv {α : Type*} [MetricSpace α]
    [SeparableSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {m : ℕ} (hm : 2 ≤ m) :
    ∃ P : Finpartition (Set.univ : Set α),
      (∀ B ∈ P.parts, MeasurableSet B) ∧ Real.log m ≤ partitionEntropy ν P := by
  classical
  have hm_pos : (0 : ℝ) < m := by positivity
  let η : ℝ := (m : ℝ)⁻¹
  have hη_pos : 0 < η := inv_pos.mpr hm_pos
  have hex_open : ∀ x : α, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧ ν U ≤ ENNReal.ofReal η := fun x ↦ by
    let B : ℕ → Set α := fun k ↦ Metric.ball x (1 / (k + 1 : ℝ))
    have hB_anti : Antitone B := fun k₁ k₂ hk ↦ Metric.ball_subset_ball <|
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hB_inter : (⋂ k : ℕ, B k) = {x} := Set.ext fun y ↦ by
      simp only [Set.mem_iInter, B, Metric.mem_ball, Set.mem_singleton_iff]
      refine ⟨fun hy ↦ dist_eq_zero.mp (le_antisymm ?_ dist_nonneg),
        fun h ↦ by subst h; intro k; rw [dist_self]; positivity⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; rw [zero_add]; exact (hy k).le.trans hk.le
    have htend : Tendsto (fun k : ℕ ↦ ν (B k)) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop
        (fun k ↦ (Metric.isOpen_ball (x := x)).measurableSet.nullMeasurableSet)
        hB_anti ⟨0, measure_ne_top ν _⟩
      rwa [hB_inter, measure_singleton] at h1
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      (htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos)))
    exact ⟨B k, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), (hk k le_rfl).le⟩
  choose U hU_open hxU hU_le using hex_open
  have hU_cov : (⋃ x : α, U x) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨t, ht_count, ht_cov⟩ := isOpen_iUnion_countable U hU_open
  rw [hU_cov] at ht_cov
  have : Nonempty α := nonempty_of_isProbabilityMeasure ν
  have ht_ne : t.Nonempty := by
    by_contra h_emp
    exact Set.empty_ne_univ
      (by rwa [Set.not_nonempty_iff_eq_empty.mp h_emp, Set.biUnion_empty] at ht_cov)
  obtain ⟨f, hf_surj⟩ := (Set.countable_iff_exists_surjective ht_ne).mp ht_count
  let V : ℕ → Set α := fun j ↦ U (f j).val
  have hV_cov : (⋃ j : ℕ, V j) = Set.univ := by
    rw [← ht_cov]; ext y; simp only [Set.mem_iUnion, V]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨(f j).val, (f j).property, hj⟩,
      fun ⟨z, hzt, hy⟩ ↦ let ⟨j, hj⟩ := hf_surj ⟨z, hzt⟩; ⟨j, by simpa [hj] using hy⟩⟩
  let A : ℕ → Set α := disjointed V
  have hA_meas : ∀ j : ℕ, MeasurableSet (A j) :=
    MeasurableSet.disjointed fun j ↦ (hU_open (f j).val).measurableSet
  have hA_disj : Pairwise (Disjoint on A) := disjoint_disjointed V
  have hA_cov : (⋃ j : ℕ, A j) = Set.univ := iUnion_disjointed.trans hV_cov
  have hA_le : ∀ j : ℕ, ν (A j) ≤ ENNReal.ofReal η :=
    fun j ↦ (measure_mono (disjointed_subset V j)).trans (hU_le (f j).val)
  obtain ⟨M, hM_tail⟩ : ∃ M : ℕ, ν (⋃ j ∈ Finset.range M, A j)ᶜ < ENNReal.ofReal η := by
    have hexh := @tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint α _ ν _
      A (fun j ↦ (hA_meas j).nullMeasurableSet) hA_disj
    simp only [tendsto_atTop_nhds, Function.comp_apply] at hexh
    obtain ⟨M, hM⟩ := hexh (Set.Iio (ENNReal.ofReal η)) (ENNReal.ofReal_pos.mpr hη_pos) isOpen_Iio
    have hcompl : (⋃ j, ⋃ (_ : M ≤ j), A j) = (⋃ j ∈ Finset.range M, A j)ᶜ := by
      simpa only [Finset.mem_range, Set.mem_Iio, Set.compl_Iio, Set.mem_Ici] using
        (biUnion_compl_eq_of_pairwise_disjoint_of_iUnion_eq_univ hA_cov hA_disj (Set.Iio M)).symm
    exact ⟨M, by simpa only [Set.mem_Iio, ← hcompl, gt_iff_lt] using hM M le_rfl⟩
  let R : Set α := (⋃ j ∈ Finset.range M, A j)ᶜ
  have hR_meas : MeasurableSet R := (Finset.measurableSet_biUnion _ fun j _ ↦ hA_meas j).compl
  let parts_raw : Finset (Set α) := insert R ((Finset.range M).image A)
  have hdisj_raw : (parts_raw : Set (Set α)).PairwiseDisjoint id := fun B₁ hB₁ B₂ hB₂ hne ↦ by
    simp only [parts_raw, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe, Finset.mem_range] at hB₁ hB₂
    rcases hB₁ with rfl | ⟨j₁, hj₁, rfl⟩ <;> rcases hB₂ with rfl | ⟨j₂, hj₂, rfl⟩
    · exact absurd rfl hne
    · exact Set.disjoint_left.mpr fun _ hxR hxA ↦
        hxR (Set.mem_iUnion₂.mpr ⟨j₂, Finset.mem_range.mpr hj₂, hxA⟩)
    · exact Set.disjoint_left.mpr fun _ hxA hxR ↦
        hxR (Set.mem_iUnion₂.mpr ⟨j₁, Finset.mem_range.mpr hj₁, hxA⟩)
    · exact hA_disj fun hj_eq ↦ hne (congrArg A hj_eq)
  have hsup_raw : parts_raw.sup id = Set.univ := by
    simp only [parts_raw, Finset.sup_insert, Finset.sup_image, Function.id_comp, id_eq,
      Finset.sup_set_eq_biUnion]
    exact Set.compl_union_self _
  let P : Finpartition (Set.univ : Set α) :=
    Finpartition.ofErase parts_raw (Finset.supIndep_iff_pairwiseDisjoint.mpr hdisj_raw) hsup_raw
  have hP_meas : ∀ B ∈ P.parts, MeasurableSet B := fun B hB ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_erase.mp hB).2 with rfl | himg
    · exact hR_meas
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp himg; exact hA_meas j
  have hP_le : ∀ B ∈ P.parts, ν.real B ≤ η := fun B hB ↦ by
    refine ENNReal.toReal_le_of_le_ofReal hη_pos.le ?_
    rcases Finset.mem_insert.mp (Finset.mem_erase.mp hB).2 with rfl | himg
    · exact hM_tail.le
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp himg; exact hA_le j
  refine ⟨P, hP_meas, ?_⟩
  rw [partitionEntropy_def]
  have hterm : ∀ B ∈ P.parts, ν.real B * Real.log m ≤ Real.negMulLog (ν.real B) := fun B hB ↦ by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := ν) (s := B)) with h0 | hpos
    · rw [← h0, zero_mul, Real.negMulLog_zero]
    · have hlog : Real.log (ν.real B) ≤ -Real.log m := by
        simpa only [η, Real.log_inv] using Real.log_le_log hpos (hP_le B hB)
      rw [Real.negMulLog]; nlinarith
  calc Real.log m = (∑ B ∈ P.parts, ν.real B) * Real.log m := by
        rw [sum_measureReal_parts ν hP_meas, one_mul]
    _ = ∑ B ∈ P.parts, ν.real B * Real.log m := Finset.sum_mul _ _ _
    _ ≤ ∑ B ∈ P.parts, Real.negMulLog (ν.real B) := Finset.sum_le_sum hterm

/-- **Infinite Kolmogorov–Sinai entropy of atomless bilateral product shifts**: on any separable
metric space `α` with an opens-measurable σ-algebra and any atomless probability measure `ν`,
`PaperLib.MeasureTheory.twoSidedShiftMeasurableEquiv α` has infinite Kolmogorov–Sinai entropy
(`= ⊤`) with respect to `Measure.infinitePi (fun _ : ℤ ↦ ν)`. -/
theorem kolmogorovSinaiEntropy_twoSidedShiftMeasurableEquiv_infinitePi_eq_top {α : Type*}
    [MetricSpace α] [SeparableSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    kolmogorovSinaiEntropy (twoSidedShiftMeasurableEquiv α)
        (Measure.infinitePi fun _ : ℤ ↦ ν) = ⊤ := by
  by_contra hne_top
  let h := kolmogorovSinaiEntropy (twoSidedShiftMeasurableEquiv α)
    (Measure.infinitePi fun _ : ℤ ↦ ν)
  let m : ℕ := max 2 ⌈Real.exp (h.toReal + 1)⌉₊
  obtain ⟨P, hP_meas, hP_ent⟩ := exists_finpartition_measureReal_le_inv ν (le_max_left 2 _)
  have hexp_le : Real.exp (h.toReal + 1) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hC1_le : h.toReal + 1 ≤ Real.log m := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have h_le_h : ENNReal.ofReal (Real.log m) ≤ ENNReal.ofReal h.toReal :=
    (ENNReal.ofReal_le_ofReal hP_ent).trans <|
      (partitionEntropy_le_kolmogorovSinaiEntropy_twoSidedShiftMeasurableEquiv ν hP_meas).trans_eq
        (ENNReal.ofReal_toReal hne_top).symm
  linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h_le_h]

end BilateralShiftEntropy

end PaperLib.MeasureTheory

/-! ## Section 2: Topological Specializations for `Dynamics.twoSidedShift` -/

namespace PaperLib.Dynamics

open _root_.Dynamics

section TwoSidedShiftProduct

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-- For any topological space `α` and probability measure `ν` on `α`, `Dynamics.twoSidedShift α` is
strongly mixing with respect to `MeasureTheory.Measure.infinitePi (fun _ : ℤ ↦ ν)`. -/
theorem isStronglyMixing_twoSidedShift_infinitePi (ν : _root_.MeasureTheory.Measure α)
    [_root_.MeasureTheory.IsProbabilityMeasure ν] :
    _root_.MeasureTheory.IsStronglyMixing (twoSidedShift α)
      (_root_.MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν) :=
  PaperLib.MeasureTheory.coe_twoSidedShiftMeasurableEquiv_eq_twoSidedShift α ▸
    PaperLib.MeasureTheory.isStronglyMixing_twoSidedShiftMeasurableEquiv_infinitePi ν

/-- Asymptotic independence `𝔑(E₁ ∩ σ⁻ⁿ(E₂)) → 𝔑(E₁) * 𝔑(E₂)` for `Dynamics.twoSidedShift α` under
`MeasureTheory.Measure.infinitePi (fun _ : ℤ ↦ ν)`. -/
theorem tendsto_measure_inter_preimage_twoSidedShift_infinitePi
    (ν : _root_.MeasureTheory.Measure α) [_root_.MeasureTheory.IsProbabilityMeasure ν]
    {E₁ E₂ : Set (ℤ → α)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    Tendsto (fun n : ℕ ↦ (_root_.MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν)
        (E₁ ∩ (⇑(twoSidedShift α))^[n] ⁻¹' E₂))
      atTop (𝓝 ((_root_.MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν) E₁ *
        (_root_.MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν) E₂)) :=
  PaperLib.MeasureTheory.coe_twoSidedShiftMeasurableEquiv_eq_twoSidedShift α ▸
    PaperLib.MeasureTheory.tendsto_measure_inter_preimage_twoSidedShiftMeasurableEquiv_infinitePi
      ν hE₁ hE₂

/-- Weak mixing of `Dynamics.twoSidedShift α` under `MeasureTheory.Measure.infinitePi`. -/
theorem isWeaklyMixing_twoSidedShift_infinitePi (ν : _root_.MeasureTheory.Measure α)
    [_root_.MeasureTheory.IsProbabilityMeasure ν] :
    _root_.MeasureTheory.IsWeaklyMixing (twoSidedShift α)
      (_root_.MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν) :=
  PaperLib.MeasureTheory.coe_twoSidedShiftMeasurableEquiv_eq_twoSidedShift α ▸
    PaperLib.MeasureTheory.isWeaklyMixing_twoSidedShiftMeasurableEquiv_infinitePi ν

/-- Ergodicity of `Dynamics.twoSidedShift α` under `MeasureTheory.Measure.infinitePi`. -/
theorem ergodic_twoSidedShift_infinitePi (ν : _root_.MeasureTheory.Measure α)
    [_root_.MeasureTheory.IsProbabilityMeasure ν] :
    Ergodic (twoSidedShift α) (_root_.MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν) :=
  PaperLib.MeasureTheory.coe_twoSidedShiftMeasurableEquiv_eq_twoSidedShift α ▸
    PaperLib.MeasureTheory.ergodic_twoSidedShiftMeasurableEquiv_infinitePi ν

/-- Time-zero partition entropy formula `h_𝔑(σ, π₀⁻¹(P)) = H_ν(P)` for `Dynamics.twoSidedShift α`.
-/
theorem dynamicalPartitionEntropy_twoSidedShift_coordZero (ν : _root_.MeasureTheory.Measure α)
    [_root_.MeasureTheory.IsProbabilityMeasure ν] {P : Finpartition (Set.univ : Set α)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    _root_.MeasureTheory.dynamicalPartitionEntropy (twoSidedShift α)
        (_root_.MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν)
        (P.preimage fun ω : ℤ → α ↦ ω 0) =
      _root_.MeasureTheory.partitionEntropy ν P :=
  PaperLib.MeasureTheory.coe_twoSidedShiftMeasurableEquiv_eq_twoSidedShift α ▸
    PaperLib.MeasureTheory.dynamicalPartitionEntropy_twoSidedShiftMeasurableEquiv_coordZero ν hP

/-- Lower bound `ENNReal.ofReal (partitionEntropy ν P) ≤ kolmogorovSinaiEntropy` for
`Dynamics.twoSidedShift α`. -/
theorem partitionEntropy_le_kolmogorovSinaiEntropy_twoSidedShift
    (ν : _root_.MeasureTheory.Measure α) [_root_.MeasureTheory.IsProbabilityMeasure ν]
    {P : Finpartition (Set.univ : Set α)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ENNReal.ofReal (_root_.MeasureTheory.partitionEntropy ν P) ≤
      _root_.MeasureTheory.kolmogorovSinaiEntropy (twoSidedShift α)
        (_root_.MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν) :=
  PaperLib.MeasureTheory.coe_twoSidedShiftMeasurableEquiv_eq_twoSidedShift α ▸
    PaperLib.MeasureTheory.partitionEntropy_le_kolmogorovSinaiEntropy_twoSidedShiftMeasurableEquiv
      ν hP

end TwoSidedShiftProduct

/-- **Infinite Kolmogorov–Sinai entropy for `Dynamics.twoSidedShift`**: on any separable metric
space `α` with an opens-measurable σ-algebra and any atomless probability measure `ν`,
`Dynamics.twoSidedShift α` has infinite Kolmogorov–Sinai entropy (`= ⊤`) with respect to
`MeasureTheory.Measure.infinitePi (fun _ : ℤ ↦ ν)`. -/
theorem kolmogorovSinaiEntropy_twoSidedShift_infinitePi_eq_top {α : Type*} [MetricSpace α]
    [SeparableSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (ν : _root_.MeasureTheory.Measure α) [_root_.MeasureTheory.IsProbabilityMeasure ν]
    [_root_.MeasureTheory.NullSingletonClass ν] :
    _root_.MeasureTheory.kolmogorovSinaiEntropy (twoSidedShift α)
        (_root_.MeasureTheory.Measure.infinitePi fun _ : ℤ ↦ ν) = ⊤ :=
  PaperLib.MeasureTheory.coe_twoSidedShiftMeasurableEquiv_eq_twoSidedShift α ▸
    PaperLib.MeasureTheory.kolmogorovSinaiEntropy_twoSidedShiftMeasurableEquiv_infinitePi_eq_top ν

/-! ## Section 3: Entropy-Expansiveness vs. Topological Non-Expansiveness on `unitInterval` -/

section UnitIntervalHomeomorphisms

private lemma sum_abs_sub_le_one_of_mono_or_anti {m : ℕ} (x : ℕ → unitInterval)
    (hx : ∀ j < m - 1, x j < x (j + 1)) {f : unitInterval → unitInterval}
    (hf : StrictMono f ∨ StrictAnti f) :
    (∑ j ∈ Finset.range (m - 1),
        |((f (x (j + 1)) : unitInterval) : ℝ) - ((f (x j) : unitInterval) : ℝ)|) ≤ 1 := by
  rcases hf with hmono | hanti
  · have hsum : (∑ j ∈ Finset.range (m - 1),
        |((f (x (j + 1)) : unitInterval) : ℝ) - ((f (x j) : unitInterval) : ℝ)|) =
        ∑ j ∈ Finset.range (m - 1),
          (((f (x (j + 1)) : unitInterval) : ℝ) - ((f (x j) : unitInterval) : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg <| sub_nonneg.mpr <|
        Subtype.coe_le_coe.mpr (hmono (hx j (Finset.mem_range.mp hj))).le
    rw [hsum, Finset.sum_range_sub (fun j ↦ ((f (x j) : unitInterval) : ℝ)) (m - 1)]
    linarith [(f (x (m - 1))).property.2, (f (x 0)).property.1]
  · have hsum : (∑ j ∈ Finset.range (m - 1),
        |((f (x (j + 1)) : unitInterval) : ℝ) - ((f (x j) : unitInterval) : ℝ)|) =
        ∑ j ∈ Finset.range (m - 1),
          (((f (x j) : unitInterval) : ℝ) - ((f (x (j + 1)) : unitInterval) : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [abs_sub_comm]
        exact abs_of_nonneg <| sub_nonneg.mpr <|
          Subtype.coe_le_coe.mpr (hanti (hx j (Finset.mem_range.mp hj))).le
    rw [hsum, Finset.sum_range_sub' (fun j ↦ ((f (x j) : unitInterval) : ℝ)) (m - 1)]
    linarith [(f (x 0)).property.2, (f (x (m - 1))).property.1]

private lemma expGrowthSup_natCast_le_zero :
    ExpGrowth.expGrowthSup (fun n : ℕ ↦ (n : ℝ≥0∞)) ≤ 0 := by
  rw [ExpGrowth.expGrowthSup_le_iff]; intro b hb; induction b with
  | bot => exact absurd hb not_lt_bot
  | top =>
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [EReal.top_mul_of_pos (by exact_mod_cast hn), EReal.exp_top]; exact le_top
  | coe r =>
    have hr : 0 < r := EReal.coe_pos.mp hb
    filter_upwards [eventually_ge_atTop (⌈2 / r ^ 2⌉₊ + 1)] with n hn
    have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left 1 _).trans hn
    have hN_ge : 2 / r ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
    have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ r * (n : ℝ))
    have h1 : 2 ≤ (n : ℝ) * r ^ 2 := (div_le_iff₀ (sq_pos_of_pos hr)).mp hN_ge
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Every self-homeomorphism `g : unitInterval ≃ₜ unitInterval` has zero Bowen separated subset
entropy on the full unit interval (`sepSubsetEntropy (⇑g) Set.univ = 0`). -/
theorem sepSubsetEntropy_homeomorph_unitInterval (g : unitInterval ≃ₜ unitInterval) :
    sepSubsetEntropy (⇑g) Set.univ = 0 := by
  rw [sepSubsetEntropy_def]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun ε (hε : 0 < ε) ↦ ?_)
  let C : ℕ := ⌈1 / ε⌉₊ + 1
  have hcard_le : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : Finset unitInterval},
      IsMetricSeparated (⇑g) Set.univ n ε s → s.card ≤ C * n := by
    intro n hn s hs
    by_cases hm : s.card ≤ 1
    · have hCn : 1 ≤ C * n := Nat.mul_pos (Nat.succ_pos _) hn; omega
    · push Not at hm
      let m : ℕ := s.card
      let e : Fin m ≃o s := s.orderIsoOfFin rfl
      let x : ℕ → unitInterval := fun j ↦ if hj : j < m then (e ⟨j, hj⟩).val else 0
      have hx_mem : ∀ j < m, x j ∈ s :=
          fun j hj ↦ by simp only [x, dite_eq_left hj]; exact (e _).property
      have hx_lt : ∀ j < m - 1, x j < x (j + 1) := fun j hj ↦ by
        have hj0 : j < m := by omega
        have hj1 : j + 1 < m := by omega
        simp only [x, dite_eq_left hj0, dite_eq_left hj1]
        exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hstep : ∀ j ∈ Finset.range (m - 1),
          ε ≤ ∑ k ∈ Finset.range n,
            |((((⇑g)^[k] (x (j + 1))) : unitInterval) : ℝ) -
              ((((⇑g)^[k] (x j)) : unitInterval) : ℝ)| := fun j hj ↦ by
        have hj_lt : j < m - 1 := Finset.mem_range.mp hj
        obtain ⟨k₀, hk₀, hdist⟩ := (isMetricSeparated_iff.mp hs).2
          (hx_mem j (by omega)) (hx_mem (j + 1) (by omega)) (hx_lt j hj_lt).ne
        have hd_eq : dist ((⇑g)^[k₀] (x j)) ((⇑g)^[k₀] (x (j + 1))) =
            |((((⇑g)^[k₀] (x (j + 1))) : unitInterval) : ℝ) -
              ((((⇑g)^[k₀] (x j)) : unitInterval) : ℝ)| := by
          rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
        exact (hd_eq ▸ hdist).trans <| Finset.single_le_sum
          (f := fun k ↦ |((((⇑g)^[k] (x (j + 1))) : unitInterval) : ℝ) -
            ((((⇑g)^[k] (x j)) : unitInterval) : ℝ)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk₀)
      have hsum_le : ((m - 1 : ℕ) : ℝ) * ε ≤ n :=
        calc ((m - 1 : ℕ) : ℝ) * ε = ∑ _ ∈ Finset.range (m - 1), ε := by simp
          _ ≤ ∑ j ∈ Finset.range (m - 1), ∑ k ∈ Finset.range n,
              |((((⇑g)^[k] (x (j + 1))) : unitInterval) : ℝ) -
                ((((⇑g)^[k] (x j)) : unitInterval) : ℝ)| := Finset.sum_le_sum hstep
          _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (m - 1),
              |((((⇑g)^[k] (x (j + 1))) : unitInterval) : ℝ) -
                ((((⇑g)^[k] (x j)) : unitInterval) : ℝ)| := Finset.sum_comm
          _ ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
              sum_abs_sub_le_one_of_mono_or_anti x hx_lt
                ((g.continuous.iterate k).strictMono_of_inj (g.injective.iterate k))
          _ = n := by simp
      have hm1_nat : m - 1 ≤ n * ⌈1 / ε⌉₊ := by
        have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (n : ℝ) * (1 / ε) := by
          rw [mul_one_div]; exact (le_div_iff₀ hε).mpr hsum_le
        have hceil : (n : ℝ) * (1 / ε) ≤ (n * ⌈1 / ε⌉₊ : ℕ) := by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg n)
        exact_mod_cast hm1_le.trans hceil
      have hCn : C * n = n * ⌈1 / ε⌉₊ + n := by dsimp only [C]; ring
      omega
  have hev : ∀ᶠ n : ℕ in atTop,
      (metricSepMaxcard (⇑g) Set.univ n ε : ℝ≥0∞) ≤ (C : ℝ≥0∞) * (n : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hmax : metricSepMaxcard (⇑g) Set.univ n ε ≤ (C * n : ℕ) := by
      rw [metricSepMaxcard_def]; exact iSup₂_le fun s hs ↦ by exact_mod_cast hcard_le hn hs
    exact_mod_cast hmax
  rw [scaleEntropySep_def, ← EReal.toENNReal_zero]
  exact EReal.toENNReal_le_toENNReal <|
    (ExpGrowth.expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top C) hev).trans
      expGrowthSup_natCast_le_zero

/-- Every self-homeomorphism `g : unitInterval ≃ₜ unitInterval` is Bowen entropy-expansive. -/
theorem isEntropyExpansive_homeomorph_unitInterval (g : unitInterval ≃ₜ unitInterval) :
    IsEntropyExpansive g :=
  ⟨1, zero_lt_one, fun x ↦ nonpos_iff_eq_zero.mp <|
    (sepSubsetEntropy_mono_subset (Set.subset_univ (twoSidedBowenClosedBall g 1 x))).trans_eq
      (sepSubsetEntropy_homeomorph_unitInterval g)⟩

/-- Every self-homeomorphism `g : unitInterval ≃ₜ unitInterval` is upper metric-mean-dimension
expansive. -/
theorem isUpperMmdExpansive_homeomorph_unitInterval (g : unitInterval ≃ₜ unitInterval) :
    IsUpperMmdExpansive g :=
  (isEntropyExpansive_homeomorph_unitInterval g).isUpperMmdExpansive

/-- Every self-homeomorphism `g : unitInterval ≃ₜ unitInterval` is lower metric-mean-dimension
expansive. -/
theorem isLowerMmdExpansive_homeomorph_unitInterval (g : unitInterval ≃ₜ unitInterval) :
    IsLowerMmdExpansive g :=
  (isUpperMmdExpansive_homeomorph_unitInterval g).isLowerMmdExpansive

private lemma unitInterval_le_one (x : unitInterval) : x ≤ 1 :=
  Subtype.coe_le_coe.mp (by simpa using x.property.2)

private lemma unitInterval_zero_le (x : unitInterval) : 0 ≤ x :=
  Subtype.coe_le_coe.mp (by simpa using x.property.1)

private lemma not_isTwoSidedExpansive_of_strictMono_Ioo {h : unitInterval ≃ₜ unitInterval}
    {a x₀ : unitInterval} (hax₀ : a < x₀) (hx₀1 : x₀ < 1) (hmono : StrictMono ⇑h)
    (ha_fix : h a = a) (h1_fix : h 1 = 1) (hnofix : ∀ z ∈ Set.Ioo a 1, h z ≠ z)
    (hx₀_lt : h x₀ < x₀) :
    ¬ IsTwoSidedExpansive h := by
  have hall_lt : ∀ z ∈ Set.Ioo a 1, h z < z := fun z hz ↦ by
    by_contra! hle
    have hz_lt : z < h z := lt_of_le_of_ne hle (hnofix z hz).symm
    let φ : unitInterval → ℝ := fun t ↦ (h t : ℝ) - (t : ℝ)
    have hφ_cont : Continuous φ :=
      (continuous_subtypeVal.comp h.continuous).sub continuous_subtypeVal
    have hφ_x₀ : φ x₀ < 0 := sub_lt_zero.mpr (Subtype.coe_lt_coe.mpr hx₀_lt)
    have hφ_z : 0 < φ z := sub_pos.mpr (Subtype.coe_lt_coe.mpr hz_lt)
    rcases le_total x₀ z with hxz | hzx
    · obtain ⟨w, hw_mem, hw0⟩ := intermediate_value_Icc hxz hφ_cont.continuousOn
        ⟨hφ_x₀.le, hφ_z.le⟩
      exact hnofix w ⟨hax₀.trans_le hw_mem.1, hw_mem.2.trans_lt hz.2⟩
        (Subtype.ext (sub_eq_zero.mp hw0))
    · obtain ⟨w, hw_mem, hw0⟩ := intermediate_value_Icc' hzx hφ_cont.continuousOn
        ⟨hφ_x₀.le, hφ_z.le⟩
      exact hnofix w ⟨hz.1.trans_le hw_mem.1, hw_mem.2.trans_lt hx₀1⟩
        (Subtype.ext (sub_eq_zero.mp hw0))
  have hmaps_fwd : ∀ z ∈ Set.Ioo a 1, h z ∈ Set.Ioo a 1 := fun z hz ↦
    ⟨ha_fix ▸ hmono hz.1, (hall_lt z hz).trans hz.2⟩
  have hsymm_mono : StrictMono ⇑h.symm := fun u v huv ↦ by
    by_contra! hge; exact huv.not_ge (by simpa using hmono.monotone hge)
  have ha_symm : h.symm a = a := h.injective (by rw [h.apply_symm_apply, ha_fix])
  have h1_symm : h.symm 1 = 1 := h.injective (by rw [h.apply_symm_apply, h1_fix])
  have hmaps_bwd : ∀ z ∈ Set.Ioo a 1, h.symm z ∈ Set.Ioo a 1 ∧ z < h.symm z := fun z hz ↦
    let hmem : h.symm z ∈ Set.Ioo a 1 := ⟨ha_symm ▸ hsymm_mono hz.1, h1_symm ▸ hsymm_mono hz.2⟩
    ⟨hmem, by simpa using hall_lt (h.symm z) hmem⟩
  have hiter_fwd_mem (z) (hz : z ∈ Set.Ioo a 1) (n : ℕ) : (⇑h)^[n] z ∈ Set.Ioo a 1 := by
    induction n with
    | zero => exact hz
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps_fwd _ ih
  have hiter_fwd_anti (z) (hz : z ∈ Set.Ioo a 1) : Antitone (fun n : ℕ ↦ (⇑h)^[n] z) :=
    antitone_nat_of_succ_le fun n ↦
      Function.iterate_succ_apply' (⇑h) n z ▸ (hall_lt _ (hiter_fwd_mem z hz n)).le
  have hiter_bwd_mem (z) (hz : z ∈ Set.Ioo a 1) (n : ℕ) : (⇑h.symm)^[n] z ∈ Set.Ioo a 1 := by
    induction n with
    | zero => exact hz
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hmaps_bwd _ ih).1
  have hiter_bwd_mono (z) (hz : z ∈ Set.Ioo a 1) : Monotone (fun n : ℕ ↦ (⇑h.symm)^[n] z) :=
    monotone_nat_of_le_succ fun n ↦
      Function.iterate_succ_apply' (⇑h.symm) n z ▸ (hmaps_bwd _ (hiter_bwd_mem z hz n)).2.le
  have hx₀_mem : x₀ ∈ Set.Ioo a 1 := ⟨hax₀, hx₀1⟩
  have htend_fwd : Tendsto (fun n : ℕ ↦ (⇑h)^[n] x₀) atTop (𝓝 a) := by
    let L : unitInterval := ⨅ n : ℕ, (⇑h)^[n] x₀
    have htL : Tendsto (fun n : ℕ ↦ (⇑h)^[n] x₀) atTop (𝓝 L) :=
      tendsto_atTop_ciInf (hiter_fwd_anti x₀ hx₀_mem) (OrderBot.bddBelow _)
    have hL_fix : h L = L := tendsto_nhds_unique ((h.continuous.tendsto L).comp htL)
      (by simpa only [Function.comp_def, ← Function.iterate_succ_apply' (⇑h)] using
        (tendsto_add_atTop_iff_nat 1).mpr htL)
    have ha_le_L : a ≤ L := le_ciInf fun n ↦ (hiter_fwd_mem x₀ hx₀_mem n).1.le
    have hL_lt_1 : L < 1 :=
      (ciInf_le (f := fun n : ℕ ↦ (⇑h)^[n] x₀) (OrderBot.bddBelow _) 0).trans_lt hx₀1
    rcases eq_or_lt_of_le ha_le_L with hLa | haL
    · rwa [← hLa] at htL
    · exact absurd hL_fix (hnofix L ⟨haL, hL_lt_1⟩)
  have htend_bwd : Tendsto (fun n : ℕ ↦ (⇑h.symm)^[n] x₀) atTop (𝓝 1) := by
    let R : unitInterval := ⨆ n : ℕ, (⇑h.symm)^[n] x₀
    have htR : Tendsto (fun n : ℕ ↦ (⇑h.symm)^[n] x₀) atTop (𝓝 R) :=
      tendsto_atTop_ciSup (hiter_bwd_mono x₀ hx₀_mem) (OrderTop.bddAbove _)
    have hR_fix : h R = R := (congrArg (⇑h) <| tendsto_nhds_unique
      ((h.symm.continuous.tendsto R).comp htR)
      (by simpa only [Function.comp_def, ← Function.iterate_succ_apply' (⇑h.symm)] using
        (tendsto_add_atTop_iff_nat 1).mpr htR)).symm.trans (h.apply_symm_apply R)
    have ha_lt_R : a < R :=
      hax₀.trans_le (le_ciSup (f := fun n : ℕ ↦ (⇑h.symm)^[n] x₀) (OrderTop.bddAbove _) 0)
    rcases eq_or_lt_of_le (unitInterval_le_one R) with hR1 | hR1'
    · exact hR1 ▸ htR
    · exact absurd hR_fix (hnofix R ⟨ha_lt_R, hR1'⟩)
  rintro ⟨δ, hδ, hexp⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp <|
    (htend_fwd.eventually (Metric.ball_mem_nhds a hδ)).and
      (htend_bwd.eventually (Metric.ball_mem_nhds 1 hδ))
  obtain ⟨hM_fwd, hM_bwd⟩ := hM M le_rfl
  let W : Set unitInterval := Set.Ioo a 1 ∩ ({y | dist ((⇑h)^[M] y) a < δ} ∩
    ({y | dist ((⇑h.symm)^[M] y) 1 < δ} ∩
      ⋂ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), {y | dist ((h ^ i) x₀) ((h ^ i) y) < δ}))
  have hW_open : IsOpen W := isOpen_Ioo.inter <|
    (isOpen_lt ((h.continuous.iterate M).dist continuous_const) continuous_const).inter <|
      (isOpen_lt ((h.symm.continuous.iterate M).dist continuous_const) continuous_const).inter <|
        isOpen_biInter_finset fun i _ ↦
          isOpen_lt (continuous_const.dist (h ^ i).continuous) continuous_const
  have hx₀W : x₀ ∈ W := ⟨hx₀_mem, Metric.mem_ball.mp hM_fwd, Metric.mem_ball.mp hM_bwd,
    Set.mem_iInter₂.mpr fun i _ ↦ by change dist ((h ^ i) x₀) ((h ^ i) x₀) < δ; simpa using hδ⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀W
  let ε : ℝ := min (r / 2) (((x₀ : ℝ) - (a : ℝ)) / 2)
  have hε_pos : 0 < ε :=
    lt_min (half_pos hr) (half_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hax₀)))
  let y : unitInterval := ⟨(x₀ : ℝ) - ε,
    ⟨by linarith [a.property.1, min_le_right (r / 2) (((x₀ : ℝ) - (a : ℝ)) / 2)],
      by linarith [x₀.property.2]⟩⟩
  have hy_ne : x₀ ≠ y := fun hxy ↦ by
    have := congrArg (Subtype.val : unitInterval → ℝ) hxy; dsimp only [y] at this; linarith
  have hyW : y ∈ W := hrW <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; dsimp only [y]
    rw [show (x₀ : ℝ) - ε - (x₀ : ℝ) = -ε by ring, abs_neg, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  obtain ⟨hy_Ioo, hy_fwd, hy_bwd, hy_mid⟩ := hyW
  refine hy_ne (hexp fun n ↦ ?_)
  by_cases hn_mid : -(M : ℤ) ≤ n ∧ n ≤ (M : ℤ)
  · exact (Set.mem_iInter₂.mp hy_mid n (Finset.mem_Icc.mpr hn_mid)).le
  · rcases lt_or_ge (M : ℤ) n with hn_gt | hn_le
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
      have hMk : M ≤ k := by omega
      rw [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate,
        Subtype.dist_eq, Real.dist_eq, abs_le]
      have hbd (z : unitInterval) (hz : z ∈ Set.Ioo a 1) (hMz : dist ((⇑h)^[M] z) a < δ) :
          (a : ℝ) < ((⇑h)^[k] z : ℝ) ∧ ((⇑h)^[k] z : ℝ) < (a : ℝ) + δ := by
        have h1 := Subtype.coe_le_coe.mpr (hiter_fwd_anti z hz hMk)
        have h2 : |(((⇑h)^[M] z) : ℝ) - (a : ℝ)| < δ := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hMz
        exact ⟨Subtype.coe_lt_coe.mpr (hiter_fwd_mem z hz k).1,
          by linarith [le_abs_self ((((⇑h)^[M] z) : ℝ) - (a : ℝ))]⟩
      obtain ⟨hx_lo, hx_hi⟩ := hbd x₀ hx₀_mem (Metric.mem_ball.mp hM_fwd)
      obtain ⟨hy_lo, hy_hi⟩ := hbd y hy_Ioo hy_fwd
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, -n = (k : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
      have hn_eq : n = -(k : ℤ) := by omega
      have hMk : M ≤ k := by omega
      rw [hn_eq, ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
        homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate,
        Subtype.dist_eq, Real.dist_eq, abs_le]
      have hbd (z : unitInterval) (hz : z ∈ Set.Ioo a 1) (hMz : dist ((⇑h.symm)^[M] z) 1 < δ) :
          1 - δ < ((⇑h.symm)^[k] z : ℝ) ∧ ((⇑h.symm)^[k] z : ℝ) < 1 := by
        have h1 := Subtype.coe_le_coe.mpr (hiter_bwd_mono z hz hMk)
        have h2 : |(1 : ℝ) - (((⇑h.symm)^[M] z) : ℝ)| < δ := by
          rw [abs_sub_comm]; simpa [Subtype.dist_eq, Real.dist_eq] using hMz
        exact ⟨by linarith [le_abs_self ((1 : ℝ) - (((⇑h.symm)^[M] z) : ℝ))],
          by simpa using Subtype.coe_lt_coe.mpr (hiter_bwd_mem z hz k).2⟩
      obtain ⟨hx_lo, hx_hi⟩ := hbd x₀ hx₀_mem (Metric.mem_ball.mp hM_bwd)
      obtain ⟨hy_lo, hy_hi⟩ := hbd y hy_Ioo hy_bwd
      exact ⟨by linarith, by linarith⟩

/-- **Non-existence of expansive homeomorphisms on `[0, 1]`**: no self-homeomorphism
`g : unitInterval ≃ₜ unitInterval` is topologically two-sided expansive. -/
theorem not_isTwoSidedExpansive_homeomorph_unitInterval (g : unitInterval ≃ₜ unitInterval) :
    ¬ IsTwoSidedExpansive g := by
  intro hg_exp
  let h : unitInterval ≃ₜ unitInterval := g ^ 2
  have hh_exp : IsTwoSidedExpansive h :=
    (isTwoSidedExpansive_pow_iff_of_compactSpace (f := g) (by norm_num : 0 < 2)).mpr hg_exp
  have hh_eq : (⇑h : unitInterval → unitInterval) = ⇑g ∘ ⇑g := funext fun x ↦ by
    change (g ^ 2) x = g (g x)
    rw [homeomorph_pow_eq_iterate, Function.iterate_succ_apply', Function.iterate_one]
  have hh_mono : StrictMono ⇑h := by
    rw [hh_eq]
    exact (g.continuous.strictMono_of_inj g.injective).elim (fun hm ↦ hm.comp hm) fun ha ↦
      ha.comp ha
  have hh0 : h 0 = 0 := by
    obtain ⟨z, hz⟩ := h.surjective 0
    exact le_antisymm ((hh_mono.monotone (unitInterval_zero_le z)).trans_eq hz)
      (unitInterval_zero_le _)
  have hh1 : h 1 = 1 := by
    obtain ⟨w, hw⟩ := h.surjective 1
    have hw1 : h w ≤ h 1 := hh_mono.monotone (unitInterval_le_one w)
    rw [hw] at hw1
    exact le_antisymm (unitInterval_le_one _) hw1
  have hfin : {x : unitInterval | Function.IsPeriodicPt (⇑h) 1 x}.Finite :=
    hh_exp.finite_isPeriodicPt zero_lt_one
  let F₀ : Finset unitInterval := hfin.toFinset.erase 1
  have h0_mem : (0 : unitInterval) ∈ F₀ := Finset.mem_erase.mpr
    ⟨zero_ne_one, hfin.mem_toFinset.mpr
      (by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hh0)⟩
  let a : unitInterval := F₀.max' ⟨0, h0_mem⟩
  have ha_mem : a ∈ F₀ := Finset.max'_mem F₀ ⟨0, h0_mem⟩
  have ha_fix : h a = a := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt] using
      hfin.mem_toFinset.mp (Finset.mem_erase.mp ha_mem).2
  have ha_lt_1 : a < 1 := lt_of_le_of_ne (unitInterval_le_one a) (Finset.mem_erase.mp ha_mem).1
  have ha1_real : (a : ℝ) < 1 := by simpa using Subtype.coe_lt_coe.mpr ha_lt_1
  have hnofix : ∀ z ∈ Set.Ioo a 1, h z ≠ z := fun z hz hfix ↦
    hz.1.not_ge <| Finset.le_max' F₀ z <| Finset.mem_erase.mpr
      ⟨hz.2.ne, hfin.mem_toFinset.mpr
        (by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hfix)⟩
  let x₀ : unitInterval :=
      ⟨((a : ℝ) + 1) / 2, ⟨by linarith [a.property.1], by linarith [a.property.2]⟩⟩
  have hax₀ : a < x₀ := Subtype.coe_lt_coe.mp (by dsimp only [x₀]; linarith)
  have hx₀1 : x₀ < 1 := Subtype.coe_lt_coe.mp (by dsimp only [x₀]; simpa using by linarith)
  rcases lt_trichotomy (h x₀) x₀ with hlt | heq | hgt
  · exact not_isTwoSidedExpansive_of_strictMono_Ioo hax₀ hx₀1 hh_mono ha_fix hh1 hnofix hlt hh_exp
  · exact hnofix x₀ ⟨hax₀, hx₀1⟩ heq
  · have hsymm_mono : StrictMono ⇑h.symm := fun u v huv ↦ by
      by_contra! hge; exact huv.not_ge (by simpa using hh_mono.monotone hge)
    have hnofix_symm : ∀ z ∈ Set.Ioo a 1, h.symm z ≠ z := fun z hz hfix ↦
      hnofix z hz ((congrArg (⇑h) hfix).symm.trans (h.apply_symm_apply z))
    exact not_isTwoSidedExpansive_of_strictMono_Ioo hax₀ hx₀1 hsymm_mono
      (h.injective (by rw [h.apply_symm_apply, ha_fix]))
      (h.injective (by rw [h.apply_symm_apply, hh1])) hnofix_symm
      (by have := hsymm_mono hgt; rwa [h.symm_apply_apply] at this)
      (isTwoSidedExpansive_symm_iff.mpr hh_exp)

end UnitIntervalHomeomorphisms

end PaperLib.Dynamics
