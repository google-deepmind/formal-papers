module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential

import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Two-Sided Natural-Extension Entropy Preservation and Sinai's Coboundary Reduction

Two-sided shift invariance, symmetric cylinder $\pi$-system generation, natural-extension
injectivity of $(\pi_+)_*$, Kolmogorov–Sinai entropy preservation
$h_{\hat{\mu}}(\sigma_T) = h_{(\pi_+)_*\hat{\mu}}(\sigma_T^+)$ with finiteness, and Sinai's
predecessor section and cohomological reduction from two-sided $\rho$-Hölder potentials on
`TwoSidedMarkovSpace T` to one-sided $\sqrt{\rho}$-Hölder potentials on `OneSidedMarkovSpace T`.

## Main declarations
- Shift invariance & cylinders: `Dynamics.measurePreserving_twoSidedMarkovShift_symm`,
  `Dynamics.measurePreserving_twoSidedMarkovShift_zpow`,
  `Dynamics.measurePreserving_map_twoSidedToOneSided`, `Dynamics.twoSidedSymmCylinder`,
  `Dynamics.isPiSystem_twoSidedSymmCylinder`, `Dynamics.generateFrom_twoSidedSymmCylinder`,
  `Dynamics.eq_of_map_twoSidedToOneSided_eq`.
- Entropy preservation: `Dynamics.kolmogorovSinaiEntropy_twoSidedMarkovShift_eq`,
  `Dynamics.kolmogorovSinaiEntropy_twoSidedMarkovShift_lt_top`.
- Sinai reduction: `Dynamics.exists_predecessor_of_isIrreducible`,
  `Dynamics.exists_predecessor_of_isPrimitive`, `Dynamics.sinaiPred`, `Dynamics.sinaiExtendLeft`,
  `Dynamics.sinaiProject`, `Dynamics.sinaiCoboundary`, `Dynamics.sinaiOneSided`,
  `Dynamics.sinaiHolderConst`, `Dynamics.sinaiCoboundary_cohomology_eq`,
  `Dynamics.isOneSidedHolder_sinaiOneSided`, `Dynamics.oneSidedHolderNorm_sinaiOneSided_le`,
  `Dynamics.integral_sinaiOneSided_map_eq`, `Dynamics.measureFreeEnergy_twoSided_eq_oneSided_sinai`,
  `Dynamics.exists_nontrivial_sinaiReduction_witness`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal symmDiff

namespace Dynamics

private lemma subtype_instMeasurableSpace_eq_iSup {α β : Type*} [MeasurableSpace β]
    {P : (α → β) → Prop} :
    (Subtype.instMeasurableSpace : MeasurableSpace (Subtype P)) =
      ⨆ k : α, MeasurableSpace.comap (fun ω : Subtype P ↦ ω.val k) ‹MeasurableSpace β› := by
  change MeasurableSpace.comap Subtype.val MeasurableSpace.pi = _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  exact iSup_congr fun _ ↦ MeasurableSpace.comap_comp

private lemma preimage_eq_biUnion_range {X ι : Type*} (f : X → ι) (s : Set ι) :
    f ⁻¹' s = ⋃ a ∈ s ∩ Set.range f, f ⁻¹' {a} := by
  ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨f x, ⟨h, x, rfl⟩, rfl⟩, fun ⟨_, ⟨ha, _⟩, hx⟩ ↦ hx ▸ ha⟩

/-! ### Two-Sided Shift Invariance, Symmetric Cylinders, and Natural-Extension Injectivity -/

section ShiftInvarianceAndCylinders
variable {ι : Type*}

@[simp, grind =] lemma twoSidedMarkovShift_symm_iterate_coe_apply [TopologicalSpace ι]
    (T : ι → ι → Prop) (n : ℕ) (ω : TwoSidedMarkovSpace T) (k : ℤ) :
    ((⇑(twoSidedMarkovShift T).symm)^[n] ω : ℤ → ι) k = ω.val (k - (n : ℤ)) := by
  induction n generalizing ω k with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih, twoSidedMarkovShift_symm_coe_apply]
                 exact congrArg ω.val (by omega)

lemma twoSidedMarkovShift_zpow_natCast [TopologicalSpace ι] (T : ι → ι → Prop) (n : ℕ)
    (ω : TwoSidedMarkovSpace T) :
    (twoSidedMarkovShift T ^ (n : ℤ)) ω = (⇑(twoSidedMarkovShift T))^[n] ω :=
  Subtype.ext (funext fun _ ↦ by
    rw [twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_iterate_coe_apply])

lemma twoSidedMarkovShift_zpow_neg_natCast [TopologicalSpace ι] (T : ι → ι → Prop) (n : ℕ)
    (ω : TwoSidedMarkovSpace T) :
    (twoSidedMarkovShift T ^ (-(n : ℤ))) ω = (⇑(twoSidedMarkovShift T).symm)^[n] ω :=
  Subtype.ext (funext fun _ ↦ by
    rw [twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_symm_iterate_coe_apply,
      sub_eq_add_neg])

section MeasurePreserving
variable [TopologicalSpace ι] [MeasurableSpace ι] {T : ι → ι → Prop}
  {μHat : Measure (TwoSidedMarkovSpace T)}
/-- Shift-invariant measures are preserved by the inverse shift `(twoSidedMarkovShift T).symm`. -/
theorem measurePreserving_twoSidedMarkovShift_symm
    (hμ : MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat) :
    MeasurePreserving ⇑(twoSidedMarkovShift T).symm μHat μHat :=
  hμ.symm ⟨(twoSidedMarkovShift T).toEquiv, measurable_twoSidedMarkovShift T,
    measurable_twoSidedMarkovShift_symm T⟩

/-- Iterates of `(twoSidedMarkovShift T).symm` preserve any shift-invariant measure. -/
theorem measurePreserving_twoSidedMarkovShift_symm_iterate
    (hμ : MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat) (n : ℕ) :
    MeasurePreserving ((⇑(twoSidedMarkovShift T).symm)^[n]) μHat μHat :=
  (measurePreserving_twoSidedMarkovShift_symm hμ).iterate n

/-- Every integer power `twoSidedMarkovShift T ^ k` preserves any shift-invariant measure. -/
theorem measurePreserving_twoSidedMarkovShift_zpow
    (hμ : MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat) (k : ℤ) :
    MeasurePreserving ⇑(twoSidedMarkovShift T ^ k) μHat μHat := by
  cases k with
  | ofNat n =>
    exact (show ⇑(twoSidedMarkovShift T ^ (Int.ofNat n)) = (⇑(twoSidedMarkovShift T))^[n] from
      funext fun ω ↦ twoSidedMarkovShift_zpow_natCast T n ω) ▸ hμ.iterate n
  | negSucc n =>
    exact (show ⇑(twoSidedMarkovShift T ^ (Int.negSucc n)) =
      (⇑(twoSidedMarkovShift T).symm)^[n + 1] from
        funext fun ω ↦ twoSidedMarkovShift_zpow_neg_natCast T (n + 1) ω) ▸
      measurePreserving_twoSidedMarkovShift_symm_iterate hμ (n + 1)

/-- Pushing a two-sided shift-invariant measure forward along `twoSidedToOneSided T` yields a
`oneSidedMarkovShift T`-invariant measure. -/
theorem measurePreserving_map_twoSidedToOneSided
    (hμ : MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat) :
    MeasurePreserving (oneSidedMarkovShift T)
      (μHat.map (twoSidedToOneSided T)) (μHat.map (twoSidedToOneSided T)) :=
  ⟨measurable_oneSidedMarkovShift T, by
    rw [Measure.map_map (measurable_oneSidedMarkovShift T) (measurable_twoSidedToOneSided T),
      show oneSidedMarkovShift T ∘ twoSidedToOneSided T =
        twoSidedToOneSided T ∘ ⇑(twoSidedMarkovShift T) from
        funext fun ω ↦ (twoSidedToOneSided_twoSidedMarkovShift T ω).symm,
      ← Measure.map_map (measurable_twoSidedToOneSided T) (measurable_twoSidedMarkovShift T),
      hμ.map_eq]⟩
end MeasurePreserving

/-- Symmetric cylinder cell of radius `N` around coordinate `0` in `TwoSidedMarkovSpace T`. -/
def twoSidedSymmCylinder (T : ι → ι → Prop) (N : ℕ) (w : Fin (2 * N + 1) → ι) :
    Set (TwoSidedMarkovSpace T) := {ω | ∀ j : Fin (2 * N + 1), ω.val (-(N : ℤ) + (j.val : ℤ)) = w j}

lemma twoSidedSymmCylinder_def (T : ι → ι → Prop) (N : ℕ) (w : Fin (2 * N + 1) → ι) :
    twoSidedSymmCylinder T N w =
      {ω | ∀ j : Fin (2 * N + 1), ω.val (-(N : ℤ) + (j.val : ℤ)) = w j} := rfl

@[simp, grind =] lemma mem_twoSidedSymmCylinder_iff {T : ι → ι → Prop} {N : ℕ}
    {w : Fin (2 * N + 1) → ι} {ω : TwoSidedMarkovSpace T} :
    ω ∈ twoSidedSymmCylinder T N w ↔
      ∀ j : Fin (2 * N + 1), ω.val (-(N : ℤ) + (j.val : ℤ)) = w j := Iff.rfl

/-- Every symmetric cylinder `twoSidedSymmCylinder T N w` is measurable. -/
theorem measurableSet_twoSidedSymmCylinder [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (T : ι → ι → Prop) (N : ℕ) (w : Fin (2 * N + 1) → ι) :
    MeasurableSet (twoSidedSymmCylinder T N w) := by
  rw [show twoSidedSymmCylinder T N w = ⋂ j : Fin (2 * N + 1),
      (fun ω : TwoSidedMarkovSpace T ↦ ω.val (-(N : ℤ) + (j.val : ℤ))) ⁻¹' {w j} by ext ω; simp]
  exact .iInter fun j ↦ (measurableSet_singleton _).preimage (measurable_val_apply_twoSided T _)

private lemma twoSidedSymmCylinder_subset_of_le {T : ι → ι → Prop} {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂)
    {w₁ : Fin (2 * N₁ + 1) → ι} {w₂ : Fin (2 * N₂ + 1) → ι} {ω₀ : TwoSidedMarkovSpace T}
    (h₁ : ω₀ ∈ twoSidedSymmCylinder T N₁ w₁) (h₂ : ω₀ ∈ twoSidedSymmCylinder T N₂ w₂) :
    twoSidedSymmCylinder T N₂ w₂ ⊆ twoSidedSymmCylinder T N₁ w₁ := fun ω hω j ↦ by
  let j' : Fin (2 * N₂ + 1) := ⟨j.val + (N₂ - N₁), by omega⟩
  have hj' : -(N₂ : ℤ) + (j'.val : ℤ) = -(N₁ : ℤ) + (j.val : ℤ) := by dsimp [j']; omega
  have hωj := hω j'; have hω₀j := h₂ j'; rw [hj'] at hωj hω₀j
  exact hωj.trans (hω₀j.symm.trans (h₁ j))

/-- The collection of symmetric cylinders `twoSidedSymmCylinder T N w` forms a $\pi$-system. -/
theorem isPiSystem_twoSidedSymmCylinder (T : ι → ι → Prop) :
    IsPiSystem {C : Set (TwoSidedMarkovSpace T) |
      ∃ (N : ℕ) (w : Fin (2 * N + 1) → ι), C = twoSidedSymmCylinder T N w} := by
  rintro _ ⟨N₁, w₁, rfl⟩ _ ⟨N₂, w₂, rfl⟩ ⟨_, h₁, h₂⟩
  rcases le_total N₁ N₂ with hle | hle
  · exact ⟨N₂, w₂, Set.inter_eq_right.mpr (twoSidedSymmCylinder_subset_of_le hle h₁ h₂)⟩
  · exact ⟨N₁, w₁, Set.inter_eq_left.mpr (twoSidedSymmCylinder_subset_of_le hle h₂ h₁)⟩

/-- Over a finite measurable-singleton alphabet, symmetric cylinders generate the subspace
product $\sigma$-algebra on `TwoSidedMarkovSpace T`. -/
theorem generateFrom_twoSidedSymmCylinder [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (T : ι → ι → Prop) :
    (Subtype.instMeasurableSpace : MeasurableSpace (TwoSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom {C : Set (TwoSidedMarkovSpace T) |
        ∃ (N : ℕ) (w : Fin (2 * N + 1) → ι), C = twoSidedSymmCylinder T N w} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨N, w, h⟩ ↦
    h ▸ measurableSet_twoSidedSymmCylinder T N w)
  rw [subtype_instMeasurableSpace_eq_iSup, iSup_le_iff]; rintro k _ ⟨s, _, rfl⟩
  let N := k.natAbs; have hkn : -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := abs_le.mp (by rw [Int.abs_eq_natAbs])
  let idx : Fin (2 * N + 1) := ⟨(k + (N : ℤ)).toNat, by omega⟩
  have hidx : -(N : ℤ) + (idx.val : ℤ) = k := by dsimp [idx]; omega
  rw [show (fun ω : TwoSidedMarkovSpace T ↦ ω.val k) ⁻¹' s =
      ⋃ (a : ι) (_ : a ∈ s) (w : Fin (2 * N + 1) → ι) (_ : w idx = a),
        twoSidedSymmCylinder T N w by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, mem_twoSidedSymmCylinder_iff]
    refine ⟨fun h ↦ ⟨ω.val k, h, fun j ↦ ω.val (-(N : ℤ) +
        (j.val : ℤ)), by simp [hidx], fun _ ↦ rfl⟩,
      fun ⟨_, ha, _, hw, hω⟩ ↦ by have h1 := hω idx; rw [hidx, hw] at h1; exact h1 ▸ ha⟩]
  have : Countable ι := Finite.to_countable
  have : Countable (Fin (2 * N + 1) → ι) := Finite.to_countable
  exact .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦
    MeasurableSpace.measurableSet_generateFrom ⟨N, _, rfl⟩

/-- **Natural-Extension Injectivity**: two finite `twoSidedMarkovShift T`-invariant measures on
`TwoSidedMarkovSpace T` with the same pushforward along `twoSidedToOneSided T` coincide. -/
theorem eq_of_map_twoSidedToOneSided_eq [Finite ι] [TopologicalSpace ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {T : ι → ι → Prop}
    {μ₁ μ₂ : Measure (TwoSidedMarkovSpace T)} [IsFiniteMeasure μ₁]
    (h₁ : MeasurePreserving ⇑(twoSidedMarkovShift T) μ₁ μ₁)
    (h₂ : MeasurePreserving ⇑(twoSidedMarkovShift T) μ₂ μ₂)
    (hmap : μ₁.map (twoSidedToOneSided T) = μ₂.map (twoSidedToOneSided T)) : μ₁ = μ₂ := by
  let σ := twoSidedMarkovShift T; let π := twoSidedToOneSided T
  refine ext_of_generate_finite _ (generateFrom_twoSidedSymmCylinder T)
    (isPiSystem_twoSidedSymmCylinder T) (fun _ ⟨N, w, hC⟩ ↦ ?_) (by
      simpa [Measure.map_apply (measurable_twoSidedToOneSided T) .univ] using
        congrArg (fun ν : Measure (OneSidedMarkovSpace T) ↦ ν Set.univ) hmap)
  subst hC; let S : Set (OneSidedMarkovSpace T) := {x | ∀ j : Fin (2 * N + 1), x.val j.val = w j}
  have hS_m : MeasurableSet S := by
    rw [show S = ⋂ j : Fin (2 * N + 1),
      (fun x : OneSidedMarkovSpace T ↦ x.val j.val) ⁻¹' {w j} by ext x; simp [S]]
    exact .iInter fun j ↦ (measurableSet_singleton _).preimage
        (measurable_val_apply_oneSided T j.val)
  have hpre : twoSidedSymmCylinder T N w = ((⇑σ.symm)^[N]) ⁻¹' (π ⁻¹' S) := by
    ext ω; simp only [mem_twoSidedSymmCylinder_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      twoSidedToOneSided_val_apply, twoSidedMarkovShift_symm_iterate_coe_apply, S, π, σ]
    exact forall_congr' fun j ↦ by rw [show -(N : ℤ) + (j.val : ℤ) = (j.val : ℤ) - (N : ℤ) by omega]
  have heval (μ : Measure (TwoSidedMarkovSpace T)) (hμ : MeasurePreserving ⇑σ μ μ) :
      μ (twoSidedSymmCylinder T N w) = (μ.map π) S := by
    rw [hpre, (measurePreserving_twoSidedMarkovShift_symm_iterate hμ N).measure_preimage
      (measurable_twoSidedToOneSided T hS_m).nullMeasurableSet,
      Measure.map_apply (measurable_twoSidedToOneSided T) hS_m]
  rw [heval μ₁ h₁, heval μ₂ h₂, hmap]
end ShiftInvarianceAndCylinders

/-! ### Two-Sided to One-Sided Kolmogorov–Sinai Entropy Preservation -/

section EntropyPreservation
private lemma negMulLog_sub_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    Real.negMulLog x - Real.negMulLog (x + y) ≤ y := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.negMulLog_zero, zero_add, zero_sub, neg_le]
    exact (neg_nonpos.mpr hy).trans (Real.negMulLog_nonneg hy (by linarith))
  · have hpos : 0 < x + y := by linarith
    have hmul : x * Real.log ((x + y) / x) ≤ y :=
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpos hxpos))
        hxpos.le).trans_eq (by field_simp [hxpos.ne']; ring)
    rw [show Real.negMulLog x - Real.negMulLog (x + y) =
      x * Real.log ((x + y) / x) + y * Real.log (x + y) by
        rw [Real.negMulLog, Real.negMulLog, Real.log_div hpos.ne' hxpos.ne']; ring]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hy (Real.log_nonpos hpos.le hxy)]

private lemma condPartitionEntropy_splitPartition_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {B A : Set X}
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    MeasureTheory.condPartitionEntropy μ (Finpartition.splitPartition Set.univ B)
      (Finpartition.splitPartition Set.univ A) ≤
      μ.real (B ∆ A) + Real.negMulLog (μ.real (A \ B)) + Real.negMulLog (μ.real (B \ A)) := by
  classical
  let f (E : Set X) := Real.negMulLog (μ.real E)
  have hnn (E : Set X) : 0 ≤ f E := Real.negMulLog_nonneg measureReal_nonneg
    ((measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ)
  have hins (C : Set X) (s : Finset (Set X)) : ∑ E ∈ insert C s, f E ≤ f C + ∑ E ∈ s, f E := by
    by_cases h : C ∈ s
    · rw [Finset.insert_eq_of_mem h]; exact le_add_of_nonneg_left (hnn C)
    · rw [Finset.sum_insert h]
  have hne : A ≠ Aᶜ := fun h ↦ one_ne_zero ((measure_univ (μ := μ)).symm.trans (by
    have h1 : A = ∅ := Set.subset_empty_iff.mp fun x hx ↦ (h ▸ hx) hx
    rw [show (Set.univ : Set X) = ∅ by rw [← Set.union_compl_self A, ← h, Set.union_self, h1],
      measure_empty]))
  have hpartA : MeasureTheory.partitionEntropy μ (Finpartition.splitPartition Set.univ A) =
      f A + f Aᶜ := by
    rw [MeasureTheory.partitionEntropy_def, Finpartition.parts_splitPartition, Set.bot_eq_empty,
      Set.univ_inter, ← Set.compl_eq_univ_sdiff]
    by_cases h : (∅ : Set X) ∈ ({A, Aᶜ} : Finset (Set X))
    · have h0 : f ∅ = 0 := by simp [f]
      rw [← zero_add (∑ E ∈ _, f E), ← h0, Finset.add_sum_erase {A, Aᶜ} f h, Finset.sum_pair hne]
    · rw [Finset.erase_eq_of_notMem h, Finset.sum_pair hne]
  have hsub : (Finpartition.splitPartition Set.univ B ⊓
      Finpartition.splitPartition Set.univ A).parts ⊆
      {B ∩ A, B \ A, A \ B, Bᶜ ∩ Aᶜ} := fun E hE ↦ by
    simp only [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image, Finset.mem_product,
      Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff,
      Finset.mem_insert, Finset.mem_singleton, Prod.exists] at hE
    rcases hE.2 with ⟨_, _, ⟨⟨_, rfl | rfl⟩, ⟨_, rfl | rfl⟩⟩, rfl⟩ <;>
      simp [Set.sdiff_eq, Set.inter_comm]
  have hinf_le : MeasureTheory.partitionEntropy μ
      (Finpartition.splitPartition Set.univ B ⊓ Finpartition.splitPartition Set.univ A) ≤
      f (B ∩ A) + f (B \ A) + f (A \ B) + f (Bᶜ ∩ Aᶜ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun E _ _ ↦ hnn E).trans (by
      linarith [hins (B ∩ A) {B \ A, A \ B, Bᶜ ∩ Aᶜ}, hins (B \ A) {A \ B, Bᶜ ∩ Aᶜ},
        hins (A \ B) {Bᶜ ∩ Aᶜ}, (Finset.sum_singleton f (Bᶜ ∩ Aᶜ)).le])
  have hstep {E F G : Set X} (h : μ.real E + μ.real F = μ.real G) : f E - f G ≤ μ.real F := by
    dsimp only [f]; rw [← h]
    exact negMulLog_sub_add_le measureReal_nonneg measureReal_nonneg
      (h.le.trans ((measureReal_mono (Set.subset_univ G)).trans_eq probReal_univ))
  have h1 := hstep (E := B ∩ A) (F := A \ B) (G := A)
    (by rw [Set.inter_comm, measureReal_inter_add_sdiff hB (s := A)])
  have h2 := hstep (E := Bᶜ ∩ Aᶜ) (F := B \ A) (G := Aᶜ)
    (by rw [show Bᶜ ∩ Aᶜ = Aᶜ \ B by ext; simp [and_comm],
      show B \ A = Aᶜ ∩ B by ext; simp [and_comm], add_comm,
      measureReal_inter_add_sdiff hB (s := Aᶜ)])
  have hsymm : μ.real (B \ A) + μ.real (A \ B) = μ.real (B ∆ A) := by
    rw [symmDiff_def, measureReal_union (μ := μ) disjoint_sdiff_sdiff (hA.diff hB)]
  rw [MeasureTheory.condPartitionEntropy_def, hpartA]; linarith

private lemma condPartitionEntropy_le_sum_splitPartition {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {R Q : Finpartition (Set.univ : Set X)}
    (hR : ∀ B ∈ R.parts, MeasurableSet B) (hQ : ∀ C ∈ Q.parts, MeasurableSet C) :
    MeasureTheory.condPartitionEntropy μ R Q ≤
      ∑ B ∈ R.parts,
        MeasureTheory.condPartitionEntropy μ (Finpartition.splitPartition Set.univ B) Q := by
  classical
  have hinf : ∀ S : Finset (Set X), (∀ B ∈ S, MeasurableSet B) →
      (∀ E ∈ (S.inf (Finpartition.splitPartition Set.univ)).parts, MeasurableSet E) ∧
        MeasureTheory.condPartitionEntropy μ (S.inf (Finpartition.splitPartition Set.univ)) Q ≤
          ∑ B ∈ S,
            MeasureTheory.condPartitionEntropy μ (Finpartition.splitPartition Set.univ B) Q :=
    fun S ↦ by
    induction S using Finset.induction with
    | empty => exact fun _ ↦ ⟨fun _ hE ↦
        Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hE) ▸ .univ,
        by simp [MeasureTheory.condPartitionEntropy_eq_zero_of_le μ le_top]⟩
    | @insert B S hBS ih =>
      intro hS; obtain ⟨hmS, hleS⟩ := ih fun D hD ↦ hS D (Finset.mem_insert_of_mem hD)
      have hmB : ∀ E ∈ (Finpartition.splitPartition Set.univ B).parts, MeasurableSet E := fun _ ↦
        Finpartition.measurableSet_of_mem_splitPartition .univ (hS B (Finset.mem_insert_self B S))
      rw [Finset.inf_insert, Finset.sum_insert hBS]
      exact ⟨fun _ ↦ Finpartition.measurableSet_of_mem_inf hmB hmS,
        (MeasureTheory.condPartitionEntropy_inf_le_add hmB hmS hQ).trans (add_le_add_right hleS _)⟩
  have hle_R : R.parts.inf (Finpartition.splitPartition Set.univ) ≤ R := fun C hC ↦ by
    obtain ⟨x, hxC⟩ := Set.ne_empty_iff_nonempty.mp
      (Set.bot_eq_empty ▸ (R.parts.inf (Finpartition.splitPartition Set.univ)).ne_bot hC)
    have hsup : (⋃ B ∈ R.parts, B) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
    obtain ⟨B, hBR, hxB⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    obtain ⟨E, hE, hCE⟩ := (Finset.inf_le (f := Finpartition.splitPartition Set.univ) hBR) hC
    rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE.2 with hEB | hEB
    · exact ⟨B, hBR, hEB ▸ hCE⟩
    · exact ((hEB ▸ hCE) hxC hxB).elim
  obtain ⟨hmR, hleR⟩ := hinf R.parts hR
  exact (sub_le_sub_right (MeasureTheory.partitionEntropy_anti
    (fun _ ↦ Finpartition.measurableSet_of_mem_inf hmR hQ) (inf_le_inf_right Q hle_R)) _).trans hleR

private lemma le_splitPartition_of_measurable_generateFrom {X : Type*}
    {P : Finpartition (Set.univ : Set X)} {A : Set X}
    (hA : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set X))] A) :
    P ≤ Finpartition.splitPartition Set.univ A := by
  classical
  rw [← Finpartition.comap_indexedPartition_index_top] at hA; obtain ⟨S, -, rfl⟩ := hA
  rw [Finpartition.le_splitPartition_iff]
  intro C hC
  have hidx (x : X) (hx : x ∈ C) : P.indexedPartition.index x = ⟨C, hC⟩ :=
    P.indexedPartition.mem_iff_index_eq.mp hx
  by_cases hmem : (⟨C, hC⟩ : P.parts) ∈ S
  · exact Or.inl fun x hx ↦ by simpa [hidx x hx] using hmem
  · exact Or.inr (Set.disjoint_left.mpr fun x hx ↦ by simpa [hidx x hx] using hmem)

private lemma preimage_ofFibers_eq {X Y κ : Type*} [Finite κ] (g : Y → κ) (f : X → Y) :
    (Finpartition.ofFibers g).preimage f = Finpartition.ofFibers (g ∘ f) := by
  ext B; simp only [Finpartition.mem_parts_preimage_iff, Finpartition.mem_ofFibers_parts,
    Function.comp_apply]
  refine ⟨fun ⟨hB, _, ⟨y, hy⟩, h⟩ ↦ ?_, fun ⟨x, h⟩ ↦
    ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, by simp [← h]⟩, _, ⟨f x, rfl⟩, h ▸ rfl⟩⟩
  subst hy h; obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
  exact ⟨x, by ext z; simp [show g (f x) = g y by simpa using hx]⟩

private lemma generateFrom_oneSidedAtom {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (T : ι → ι → Prop) :
    (Subtype.instMeasurableSpace : MeasurableSpace (OneSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom
        (⋃ j : ℕ, (((Finpartition.ofFibers fun x : OneSidedMarkovSpace T ↦ x.val 0).preimage
          ((oneSidedMarkovShift T)^[j])).parts : Set (Set (OneSidedMarkovSpace T)))) := by
  have hPj (j : ℕ) : (Finpartition.ofFibers fun x : OneSidedMarkovSpace T ↦ x.val 0).preimage
      ((oneSidedMarkovShift T)^[j]) =
          Finpartition.ofFibers fun x : OneSidedMarkovSpace T ↦ x.val j :=
    by rw [preimage_ofFibers_eq]; congr 1; funext x; simp
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun B hB ↦ ?_)
  · rw [subtype_instMeasurableSpace_eq_iSup, iSup_le_iff]; rintro j _ ⟨s, _, rfl⟩
    rw [preimage_eq_biUnion_range]; refine (Set.toFinite _).measurableSet_biUnion fun a ha ↦ ?_
    obtain ⟨x₀, hx₀⟩ := ha.2; dsimp only at hx₀
    exact MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j, by
      rw [hPj j, Finset.mem_coe, Finpartition.mem_ofFibers_parts]; exact ⟨x₀, by rw [hx₀]⟩⟩)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB
    rw [hPj j, Finset.mem_coe, Finpartition.mem_ofFibers_parts] at hj; obtain ⟨_, rfl⟩ := hj
    exact (measurableSet_singleton _).preimage (measurable_val_apply_oneSided T j)

private lemma isProbabilityMeasure_map_twoSidedToOneSided {ι : Type*} [MeasurableSpace ι]
    (T : ι → ι → Prop) (μHat : Measure (TwoSidedMarkovSpace T)) [IsProbabilityMeasure μHat] :
    IsProbabilityMeasure (μHat.map (twoSidedToOneSided T)) := ⟨by
  rw [Measure.map_apply (measurable_twoSidedToOneSided T) .univ, Set.preimage_univ, measure_univ]⟩

/-- **Two-Sided to One-Sided Kolmogorov–Sinai Entropy Preservation**: for every shift-invariant
probability measure $\hat{\mu}$ on `TwoSidedMarkovSpace T` over a finite measurable-singleton
alphabet, $h_{\hat{\mu}}(\sigma_T) = h_{(\pi_+)_*\hat{\mu}}(\sigma_T^+)$. -/
theorem kolmogorovSinaiEntropy_twoSidedMarkovShift_eq {ι : Type*} [Finite ι] [TopologicalSpace ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {T : ι → ι → Prop}
    {μHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure μHat]
    (hμ : MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat) :
    MeasureTheory.kolmogorovSinaiEntropy ⇑(twoSidedMarkovShift T) μHat =
      MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T)
        (μHat.map (twoSidedToOneSided T)) := by
  classical
  let σ := twoSidedMarkovShift T; let π := twoSidedToOneSided T; let μ := μHat.map π
  have := isProbabilityMeasure_map_twoSidedToOneSided T μHat
  have hμ₁ := measurePreserving_map_twoSidedToOneSided hμ
  have hπ : MeasurePreserving π μHat μ := ⟨measurable_twoSidedToOneSided T, rfl⟩
  refine le_antisymm ?_
    (hμ₁.kolmogorovSinaiEntropy_le_of_semiconj hπ (twoSidedToOneSided_twoSidedMarkovShift T))
  let Q₀ := Finpartition.ofFibers fun x : OneSidedMarkovSpace T ↦ x.val 0
  let P₀ := Finpartition.ofFibers fun ω : TwoSidedMarkovSpace T ↦ ω.val 0
  have hP₀_m : ∀ A ∈ P₀.parts, MeasurableSet A := fun _ hA ↦
    let ⟨_, h⟩ := Finpartition.mem_ofFibers_parts.mp hA
    h ▸ (measurableSet_singleton _).preimage (measurable_val_apply_twoSided T 0)
  have hks₁ : MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) μ =
      ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy ⇑σ μHat P₀) := by
    rw [hμ₁.kolmogorovSinaiEntropy_eq_of_generateFrom_eq (generateFrom_oneSidedAtom T),
      show P₀ = Q₀.preimage π from
        (preimage_ofFibers_eq (fun x : OneSidedMarkovSpace T ↦ x.val 0) π).symm,
      hμ₁.dynamicalPartitionEntropy_semiconj hπ (twoSidedToOneSided_twoSidedMarkovShift T)
        fun _ hA ↦ let ⟨_, h⟩ := Finpartition.mem_ofFibers_parts.mp hA
          h ▸ (measurableSet_singleton _).preimage (measurable_val_apply_oneSided T 0)]
  let S (N : ℕ) := (P₀.dynamicalRefinement ⇑σ (2 * N + 1)).preimage ((⇑σ.symm)^[N])
  have hS_m (N : ℕ) : ∀ C ∈ (S N).parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage (fun _ ↦ P₀.measurableSet_of_mem_dynamicalRefinement
      hP₀_m (measurable_twoSidedMarkovShift T) _)
      ((measurable_twoSidedMarkovShift_symm T).iterate N)
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun N ↦ by
    refine (Finpartition.preimage_mono (show P₀.dynamicalRefinement ⇑σ (2 * (N + 1) + 1) ≤
        (P₀.dynamicalRefinement ⇑σ (2 * N + 1)).preimage ⇑σ by
      rw [show 2 * (N + 1) + 1 = 1 + ((2 * N + 1) + 1) by omega,
        Finpartition.dynamicalRefinement_add, Function.iterate_one,
        Finpartition.dynamicalRefinement_add]
      exact inf_le_right.trans (Finpartition.preimage_mono inf_le_left _)) _).trans_eq ?_
    rw [← Finpartition.preimage_comp]; congr 1; funext ω; exact Subtype.ext (funext fun k ↦ by
      simp only [σ, Function.iterate_succ, Function.comp_apply, twoSidedMarkovShift_coe_apply,
        twoSidedMarkovShift_symm_iterate_coe_apply, twoSidedMarkovShift_symm_coe_apply]
      exact congrArg ω.val (by omega))
  have hS_ent (N : ℕ) : MeasureTheory.dynamicalPartitionEntropy ⇑σ μHat (S N) =
      MeasureTheory.dynamicalPartitionEntropy ⇑σ μHat P₀ := by
    rw [← hμ.dynamicalPartitionEntropy_semiconj
      (measurePreserving_twoSidedMarkovShift_symm_iterate hμ N) (fun ω ↦ Subtype.ext (funext fun k ↦
        by simp only [σ, twoSidedMarkovShift_symm_iterate_coe_apply, twoSidedMarkovShift_coe_apply]
           exact congrArg ω.val (by omega)))
      (fun _ ↦ P₀.measurableSet_of_mem_dynamicalRefinement hP₀_m
        (measurable_twoSidedMarkovShift T) _),
      hμ.dynamicalPartitionEntropy_dynamicalRefinement hP₀_m (by omega : 1 ≤ 2 * N + 1)]
  let mGen (N : ℕ) := MeasurableSpace.generateFrom ((S N).parts : Set (Set (TwoSidedMarkovSpace T)))
  have hm_mono : Monotone mGen := fun _ _ hle ↦ MeasurableSpace.generateFrom_le fun A hA ↦
    @Finpartition.measurableSet_of_mem_of_le _ (mGen _) Set.univ (S _) (S _)
      (fun _ hB ↦ MeasurableSpace.measurableSet_generateFrom hB) (hS_anti hle) A hA
  let 𝒞 : Set (Set (TwoSidedMarkovSpace T)) := ⋃ N : ℕ, {A | MeasurableSet[mGen N] A}
  have hop {op : Set (TwoSidedMarkovSpace T) → Set (TwoSidedMarkovSpace T) → _}
      (h : ∀ N s t, MeasurableSet[mGen N] s → MeasurableSet[mGen N] t →
        MeasurableSet[mGen N] (op s t)) ⦃s t⦄ (hs : s ∈ 𝒞) (ht : t ∈ 𝒞) : op s t ∈ 𝒞 :=
    let ⟨N₁, hs₁⟩ := Set.mem_iUnion.mp hs; let ⟨N₂, ht₂⟩ := Set.mem_iUnion.mp ht
    Set.mem_iUnion.mpr ⟨max N₁ N₂,
      h _ _ _ (hm_mono (le_max_left _ _) s hs₁) (hm_mono (le_max_right _ _) t ht₂)⟩
  have h𝒞_ring : IsSetRing 𝒞 := ⟨Set.mem_iUnion.mpr ⟨0, @MeasurableSet.empty _ (mGen 0)⟩,
    hop fun N _ _ ↦ @MeasurableSet.union _ (mGen N) _ _,
    hop fun N _ _ ↦ @MeasurableSet.diff _ (mGen N) _ _⟩
  have hmX_𝒞 : (Subtype.instMeasurableSpace : MeasurableSpace (TwoSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦
      let ⟨N, hAN⟩ := Set.mem_iUnion.mp hA; (MeasurableSpace.generateFrom_le (hS_m N)) A hAN)
    rw [subtype_instMeasurableSpace_eq_iSup, iSup_le_iff]; rintro k _ ⟨s, _, rfl⟩
    let N : ℕ := k.natAbs
    have hkn : -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := abs_le.mp (by rw [Int.abs_eq_natAbs])
    let j : ℕ := (k + (N : ℤ)).toNat
    have hle_fib : S N ≤ Finpartition.ofFibers (fun ω : TwoSidedMarkovSpace T ↦ ω.val k) := by
      refine (Finpartition.preimage_mono (show P₀.dynamicalRefinement ⇑σ (2 * N + 1) ≤
          P₀.preimage ((⇑σ)^[j]) by
        rw [show 2 * N + 1 = j + ((2 * N - j) + 1) by omega, Finpartition.dynamicalRefinement_add]
        exact inf_le_right.trans (Finpartition.preimage_mono inf_le_left _)) _).trans_eq ?_
      rw [← Finpartition.preimage_comp, preimage_ofFibers_eq]; congr 1; funext ω
      simp only [σ, Function.comp_apply, twoSidedMarkovShift_iterate_coe_apply,
        twoSidedMarkovShift_symm_iterate_coe_apply, zero_add]
      exact congrArg ω.val (by dsimp [j]; omega)
    rw [preimage_eq_biUnion_range]; refine (Set.toFinite _).measurableSet_biUnion fun a ha ↦ ?_
    obtain ⟨ω₀, hω₀⟩ := ha.2; dsimp only at hω₀
    exact MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨N,
      @Finpartition.measurableSet_of_mem_of_le _ (mGen N) Set.univ _ (S N)
        (fun _ hB ↦ MeasurableSpace.measurableSet_generateFrom hB) hle_fib _
        (Finpartition.mem_ofFibers_parts.mpr ⟨ω₀, by rw [hω₀]⟩)⟩)
  rw [hks₁, MeasureTheory.kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun R hR ↦ ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  have huniv_ne : (Set.univ : Set (TwoSidedMarkovSpace T)) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μHat)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hcard_pos : 0 < (R.parts.card : ℝ) := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  let ε' := ε / (R.parts.card : ℝ); have hε' : 0 < ε' := div_pos hε hcard_pos
  obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 3) (by positivity)
  let δ := min (ε' / 3) δ₁; have hδ : 0 < δ := lt_min (by positivity) hδ₁
  have hex (B : R.parts) : ∃ N A, MeasurableSet[mGen N] A ∧
      μHat (B.val ∆ A) < ENNReal.ofReal δ := by
    obtain ⟨A, hA𝒞, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μHat) h𝒞_ring
      ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
        (Set.mem_iUnion.mpr ⟨0, @MeasurableSet.univ _ (mGen 0)⟩), by simp⟩
      hmX_𝒞 (hR B.val B.property) (ENNReal.ofReal_pos.mpr hδ)
    obtain ⟨N, hAN⟩ := Set.mem_iUnion.mp hA𝒞; exact ⟨N, A, hAN, by rwa [symmDiff_comm]⟩
  choose NB AB hAB_m hAB_lt using hex; let N : ℕ := Finset.univ.sup NB
  have hlt_each (B : R.parts) :
      MeasureTheory.condPartitionEntropy μHat (Finpartition.splitPartition Set.univ B.val)
        (S N) < ε' := by
    have hcond_le := (MeasureTheory.condPartitionEntropy_mono_right
      (fun _ ↦ Finpartition.measurableSet_of_mem_splitPartition .univ (hR B.val B.property))
      (hS_m N)
      ((hS_anti (Finset.le_sup (Finset.mem_univ B))).trans
        (le_splitPartition_of_measurable_generateFrom (hAB_m B)))).trans
      (condPartitionEntropy_splitPartition_le (μ := μHat) (hR B.val B.property)
        ((MeasurableSpace.generateFrom_le (hS_m (NB B))) (AB B) (hAB_m B)))
    have hreal_lt : μHat.real (B.val ∆ AB B) < δ := ENNReal.toReal_lt_of_lt_ofReal (hAB_lt B)
    have hη_b {D : Set (TwoSidedMarkovSpace T)} (hD : D ⊆ B.val ∆ AB B) :
        Real.negMulLog (μHat.real D) < ε' / 3 := by
      have hd := hη (x := μHat.real D) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        exact ((measureReal_mono hD).trans_lt hreal_lt).trans_le (min_le_right _ _))
      rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
    linarith [hη_b (D := AB B \ B.val) fun _ hx ↦ Or.inr hx,
      hη_b (D := B.val \ AB B) fun _ hx ↦ Or.inl hx, hreal_lt.trans_le (min_le_left (ε' / 3) δ₁)]
  have hcond_lt : MeasureTheory.condPartitionEntropy μHat R (S N) < ε := by
    refine (condPartitionEntropy_le_sum_splitPartition hR (hS_m N)).trans_lt ?_
    rw [← Finset.sum_coe_sort R.parts]
    let _ : Nonempty R.parts := Finset.Nonempty.coe_sort (R.parts_nonempty huniv_ne)
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun B _ ↦ hlt_each B).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_pos.ne']
  linarith [hμ.dynamicalPartitionEntropy_le_add (hS_m N) hR, hS_ent N]

/-- Every `twoSidedMarkovShift T`-invariant probability measure over a finite measurable-singleton
alphabet has finite Kolmogorov–Sinai metric entropy. -/
theorem kolmogorovSinaiEntropy_twoSidedMarkovShift_lt_top {ι : Type*} [Finite ι]
    [TopologicalSpace ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {T : ι → ι → Prop}
    {μHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure μHat]
    (hμ : MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat) :
    MeasureTheory.kolmogorovSinaiEntropy ⇑(twoSidedMarkovShift T) μHat < ⊤ := by
  have := isProbabilityMeasure_map_twoSidedToOneSided T μHat
  rw [kolmogorovSinaiEntropy_twoSidedMarkovShift_eq hμ]
  exact (measurePreserving_map_twoSidedToOneSided
    hμ).kolmogorovSinaiEntropy_lt_top_of_generateFrom_eq (generateFrom_oneSidedAtom T)
end EntropyPreservation

/-! ### Sinai's Predecessor Section and Cohomological Reduction -/

section SinaiPredecessorAndSection
variable {ι : Type*} {T : ι → ι → Prop}
/-- For an irreducible `T`, every symbol `a` admits a predecessor `b` with `T b a`. -/
theorem exists_predecessor_of_isIrreducible
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (a : ι) : ∃ b : ι, T b a := by
  let : Quiver ι := (Matrix.transitionMatrix ℝ T).toQuiver
  obtain ⟨p, hp⟩ := hirr.connected a a
  cases p with
  | nil => simp at hp
  | @cons b _ _ e => exact ⟨b, (Matrix.transitionMatrix_pos_iff ℝ).mp e.down⟩

/-- For a primitive `T` over a finite alphabet, every symbol `a` admits `b` with `T b a`. -/
theorem exists_predecessor_of_isPrimitive [Fintype ι] [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (a : ι) : ∃ b : ι, T b a :=
  exists_predecessor_of_isIrreducible hprim.isIrreducible a

section PredecessorSection
variable (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
/-- Canonical admissible predecessor map `a ↦ b` satisfying `T b a` for an irreducible `T`. -/
noncomputable def sinaiPred (a : ι) : ι := (exists_predecessor_of_isIrreducible hirr a).choose

lemma sinaiPred_def (a : ι) :
    sinaiPred hirr a = (exists_predecessor_of_isIrreducible hirr a).choose := rfl

/-- Admissibility `T (sinaiPred hirr a) a` of the Sinai predecessor choice. -/
theorem sinaiPred_spec (a : ι) : T (sinaiPred hirr a) a :=
  (exists_predecessor_of_isIrreducible hirr a).choose_spec

/-- Sinai's left-extension section `OneSidedMarkovSpace T → TwoSidedMarkovSpace T`. -/
noncomputable def sinaiExtendLeft (x : OneSidedMarkovSpace T) : TwoSidedMarkovSpace T :=
  ⟨fun k ↦ match k with
    | Int.ofNat m => x.val m
    | Int.negSucc m => (sinaiPred hirr)^[m + 1] (x.val 0), fun k ↦ by
    cases k with
    | ofNat m => exact x.property m
    | negSucc m => cases m with
      | zero => exact sinaiPred_spec hirr (x.val 0)
      | succ j =>
        change T ((sinaiPred hirr)^[j + 1 + 1] (x.val 0)) ((sinaiPred hirr)^[j + 1] (x.val 0))
        rw [Function.iterate_succ_apply']; exact sinaiPred_spec hirr _⟩

lemma sinaiExtendLeft_def (x : OneSidedMarkovSpace T) :
    sinaiExtendLeft hirr x =
      ⟨fun k ↦ match k with
        | Int.ofNat m => x.val m
        | Int.negSucc m => (sinaiPred hirr)^[m +
            1] (x.val 0), (sinaiExtendLeft hirr x).property⟩ := rfl

@[simp, grind =] lemma sinaiExtendLeft_val_zero (x : OneSidedMarkovSpace T) :
    (sinaiExtendLeft hirr x).val 0 = x.val 0 := rfl

@[simp, grind =] lemma sinaiExtendLeft_val_natCast (x : OneSidedMarkovSpace T) (m : ℕ) :
    (sinaiExtendLeft hirr x).val (m : ℤ) = x.val m := rfl

@[simp, grind =] lemma sinaiExtendLeft_val_negSucc (x : OneSidedMarkovSpace T) (m : ℕ) :
    (sinaiExtendLeft hirr x).val (Int.negSucc m) = (sinaiPred hirr)^[m + 1] (x.val 0) := rfl

/-- `sinaiExtendLeft hirr` is a right inverse to `twoSidedToOneSided T`. -/
@[simp] theorem twoSidedToOneSided_sinaiExtendLeft (x : OneSidedMarkovSpace T) :
    twoSidedToOneSided T (sinaiExtendLeft hirr x) = x := Subtype.ext (funext fun _ ↦ rfl)

/-- If `x` and `y` agree on coordinates `< n` with `1 ≤ n`, then `sinaiExtendLeft hirr x` and
`sinaiExtendLeft hirr y` agree on all integer coordinates `k < n`. -/
theorem sinaiExtendLeft_twoSidedToOneSided_agrees {n : ℕ} (hn : 1 ≤ n)
    {x y : OneSidedMarkovSpace T} (hxy : OneSidedAgreesUpTo n x y) {k : ℤ} (hk : k < (n : ℤ)) :
    (sinaiExtendLeft hirr x).val k = (sinaiExtendLeft hirr y).val k := by
  cases k with
  | ofNat m => exact hxy m (Int.ofNat_lt.mp hk)
  | negSucc m => simp [hxy 0 (by omega)]

/-- Over a finite measurable-singleton alphabet, `sinaiExtendLeft hirr` is measurable. -/
theorem measurable_sinaiExtendLeft [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] :
    Measurable (sinaiExtendLeft hirr) := by
  have : DiscreteMeasurableSpace ι := ⟨fun s ↦ s.toFinite.measurableSet⟩
  refine .subtype_mk (Measurable.of_eval fun k ↦ ?_)
  cases k with
  | ofNat m => exact measurable_val_apply_oneSided T m
  | negSucc m =>
    exact (measurable_of_finite ((sinaiPred hirr)^[m + 1])).comp (measurable_val_apply_oneSided T 0)

/-- Over a discrete alphabet, `sinaiExtendLeft hirr` is continuous. -/
theorem continuous_sinaiExtendLeft [TopologicalSpace ι] [DiscreteTopology ι] :
    Continuous (sinaiExtendLeft hirr) := by
  refine continuous_induced_rng.mpr (continuous_pi fun k ↦ ?_)
  cases k with
  | ofNat m => exact (continuous_apply m).comp continuous_subtypeVal
  | negSucc m =>
    exact (continuous_of_discreteTopology (f := (sinaiPred hirr)^[m + 1])).comp
      ((continuous_apply 0).comp continuous_subtypeVal)

/-- Sinai's idempotent projection `ω ↦ sinaiExtendLeft hirr (twoSidedToOneSided T ω)`. -/
noncomputable def sinaiProject (ω : TwoSidedMarkovSpace T) : TwoSidedMarkovSpace T :=
  sinaiExtendLeft hirr (twoSidedToOneSided T ω)

lemma sinaiProject_def (ω : TwoSidedMarkovSpace T) :
    sinaiProject hirr ω = sinaiExtendLeft hirr (twoSidedToOneSided T ω) := rfl

@[simp, grind =] lemma twoSidedToOneSided_sinaiProject (ω : TwoSidedMarkovSpace T) :
    twoSidedToOneSided T (sinaiProject hirr ω) = twoSidedToOneSided T ω :=
  twoSidedToOneSided_sinaiExtendLeft hirr _

@[simp] lemma sinaiProject_sinaiExtendLeft (x : OneSidedMarkovSpace T) :
    sinaiProject hirr (sinaiExtendLeft hirr x) = sinaiExtendLeft hirr x := by
  rw [sinaiProject_def, twoSidedToOneSided_sinaiExtendLeft]

@[simp] lemma sinaiProject_idem (ω : TwoSidedMarkovSpace T) :
    sinaiProject hirr (sinaiProject hirr ω) = sinaiProject hirr ω :=
  sinaiProject_sinaiExtendLeft hirr _

/-- Over a finite measurable-singleton alphabet, `sinaiProject hirr` is measurable. -/
theorem measurable_sinaiProject [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] :
    Measurable (sinaiProject hirr) :=
  (measurable_sinaiExtendLeft hirr).comp (measurable_twoSidedToOneSided T)

/-- Over a discrete alphabet, `sinaiProject hirr` is continuous. -/
theorem continuous_sinaiProject [TopologicalSpace ι] [DiscreteTopology ι] :
    Continuous (sinaiProject hirr) :=
  (continuous_sinaiExtendLeft hirr).comp (continuous_twoSidedToOneSided T)
end PredecessorSection
end SinaiPredecessorAndSection

/-! ### Sinai's Coboundary Series and One-Sided Reduced Potential -/

section SinaiCoboundaryAndReduction
variable {ι : Type*} [TopologicalSpace ι] {T : ι → ι → Prop}
section SinaiDefs
variable (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
/-- Sinai's coboundary series `∑' n, (ψHat (σ_T^n ω) - ψHat (σ_T^n (sinaiProject hirr ω)))`. -/
noncomputable def sinaiCoboundary (ψHat : TwoSidedMarkovSpace T → ℝ)
    (ω : TwoSidedMarkovSpace T) : ℝ :=
  ∑' n : ℕ, (ψHat ((twoSidedMarkovShift T ^ (n : ℤ)) ω) -
    ψHat ((twoSidedMarkovShift T ^ (n : ℤ)) (sinaiProject hirr ω)))

lemma sinaiCoboundary_def (ψHat : TwoSidedMarkovSpace T → ℝ) (ω : TwoSidedMarkovSpace T) :
    sinaiCoboundary hirr ψHat ω = ∑' n : ℕ, (ψHat ((twoSidedMarkovShift T ^ (n : ℤ)) ω) -
      ψHat ((twoSidedMarkovShift T ^ (n : ℤ)) (sinaiProject hirr ω))) := rfl

@[simp] lemma sinaiCoboundary_sinaiExtendLeft (ψHat : TwoSidedMarkovSpace T → ℝ)
    (x : OneSidedMarkovSpace T) : sinaiCoboundary hirr ψHat (sinaiExtendLeft hirr x) = 0 := by
  simp [sinaiCoboundary_def]

@[simp] lemma sinaiCoboundary_zero (ω : TwoSidedMarkovSpace T) :
    sinaiCoboundary hirr 0 ω = 0 := by simp [sinaiCoboundary_def]

/-- Sinai's cohomologous one-sided potential on `OneSidedMarkovSpace T`. -/
noncomputable def sinaiOneSided (ψHat : TwoSidedMarkovSpace T → ℝ)
    (x : OneSidedMarkovSpace T) : ℝ :=
  ψHat (sinaiExtendLeft hirr x) +
    sinaiCoboundary hirr ψHat (twoSidedMarkovShift T (sinaiExtendLeft hirr x))

lemma sinaiOneSided_def (ψHat : TwoSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    sinaiOneSided hirr ψHat x = ψHat (sinaiExtendLeft hirr x) +
      sinaiCoboundary hirr ψHat (twoSidedMarkovShift T (sinaiExtendLeft hirr x)) := rfl

@[simp] lemma sinaiOneSided_zero (x : OneSidedMarkovSpace T) :
    sinaiOneSided hirr 0 x = 0 := by simp [sinaiOneSided_def]
end SinaiDefs
/-- Explicit operator-norm amplification constant `3 + 6 / ((1 - ρ) * ρ)` for Sinai's reduction. -/
noncomputable def sinaiHolderConst (ρ : ℝ) : ℝ := 3 + 6 / ((1 - ρ) * ρ)

lemma sinaiHolderConst_def (ρ : ℝ) : sinaiHolderConst ρ = 3 + 6 / ((1 - ρ) * ρ) := rfl

/-- Strict positivity of `sinaiHolderConst ρ` for `ρ ∈ (0, 1)`. -/
theorem sinaiHolderConst_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < sinaiHolderConst ρ := by
  rw [sinaiHolderConst_def]; have : 0 < 1 - ρ := sub_pos.mpr hρ1; positivity

private lemma abs_tsum_le_of_geom {ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, |u n| ≤ C * ρ ^ n) : |∑' n : ℕ, u n| ≤ C / (1 - ρ) := by
  have hgeom := (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
  have hnorm : Summable fun n : ℕ ↦ ‖u n‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (Real.norm_eq_abs _).trans_le (hu n)) hgeom
  exact ((Real.norm_eq_abs _).symm.trans_le ((norm_tsum_le_tsum_norm hnorm).trans
    (Summable.tsum_le_tsum (fun n ↦ (Real.norm_eq_abs _).trans_le (hu n)) hnorm hgeom))).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv])

private lemma twoSidedMarkovShift_zpow_succ_apply (η : TwoSidedMarkovSpace T) (n : ℕ) :
    (twoSidedMarkovShift T ^ ((n + 1 : ℕ) : ℤ)) η =
      (twoSidedMarkovShift T ^ (n : ℤ)) (twoSidedMarkovShift T η) :=
  Subtype.ext (funext fun k ↦ by
    rw [twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_zpow_coe_apply,
      twoSidedMarkovShift_coe_apply]; exact congrArg η.val (by push_cast; ring))

section SinaiBounds
variable (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) {ρ : ℝ}
  {ψHat : TwoSidedMarkovSpace T → ℝ}
private lemma abs_sinaiCoboundary_term_le (hψ : IsTwoSidedHolder ρ ψHat)
    (ω : TwoSidedMarkovSpace T) (n : ℕ) :
    |ψHat ((twoSidedMarkovShift T ^ (n : ℤ)) ω) -
      ψHat ((twoSidedMarkovShift T ^ (n : ℤ)) (sinaiProject hirr ω))| ≤
      twoSidedHolderSeminorm ρ ψHat * ρ ^ n := by
  refine abs_sub_le_twoSidedHolderSeminorm_mul_pow hψ fun k hk ↦ ?_
  rw [twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_zpow_coe_apply]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by linarith [(abs_le.mp hk).1] : 0 ≤ k + (n : ℤ))
  rw [hm, sinaiProject_def, sinaiExtendLeft_val_natCast, twoSidedToOneSided_val_apply]

/-- Geometric summability of the series defining `sinaiCoboundary hirr ψHat ω`. -/
theorem summable_sinaiCoboundary (hρ1 : ρ < 1) (hψ : IsTwoSidedHolder ρ ψHat)
    (ω : TwoSidedMarkovSpace T) :
    Summable fun n : ℕ ↦ ψHat ((twoSidedMarkovShift T ^ (n : ℤ)) ω) -
      ψHat ((twoSidedMarkovShift T ^ (n : ℤ)) (sinaiProject hirr ω)) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hψ.1.le hρ1).mul_left _) fun n ↦
    (Real.norm_eq_abs _).trans_le (abs_sinaiCoboundary_term_le hirr hψ ω n)

/-- Uniform supremum bound `|sinaiCoboundary hirr ψHat ω| ≤ |ψHat|_ρ / (1 - ρ)`. -/
theorem abs_sinaiCoboundary_le (hρ1 : ρ < 1) (hψ : IsTwoSidedHolder ρ ψHat)
    (ω : TwoSidedMarkovSpace T) :
    |sinaiCoboundary hirr ψHat ω| ≤ twoSidedHolderSeminorm ρ ψHat / (1 - ρ) :=
  abs_tsum_le_of_geom hψ.1.le hρ1 (abs_sinaiCoboundary_term_le hirr hψ ω)

/-- Over a finite measurable-singleton alphabet, `sinaiCoboundary hirr ψHat` is measurable. -/
theorem measurable_sinaiCoboundary [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hρ1 : ρ < 1) (hψ : IsTwoSidedHolder ρ ψHat) : Measurable (sinaiCoboundary hirr ψHat) := by
  have hshift (n : ℕ) : Measurable ⇑(twoSidedMarkovShift T ^ (n : ℤ)) := by
    rw [show ⇑(twoSidedMarkovShift T ^ (n : ℤ)) = (⇑(twoSidedMarkovShift T))^[n] from
      funext fun ω ↦ twoSidedMarkovShift_zpow_natCast T n ω]
    exact (measurable_twoSidedMarkovShift T).iterate n
  exact Measurable.tsum fun n ↦ ((hψ.measurable hρ1).comp (hshift n)).sub
    ((hψ.measurable hρ1).comp ((hshift n).comp (measurable_sinaiProject hirr)))

/-- **Sinai's Pointwise Cohomology Identity**: for `ρ < 1` and `IsTwoSidedHolder ρ ψHat`,
`ψHat ω = sinaiOneSided hirr ψHat (twoSidedToOneSided T ω) + u ω - u (σ_T ω)`. -/
theorem sinaiCoboundary_cohomology_eq (hρ1 : ρ < 1) (hψ : IsTwoSidedHolder ρ ψHat)
    (ω : TwoSidedMarkovSpace T) :
    ψHat ω = sinaiOneSided hirr ψHat (twoSidedToOneSided T ω) +
      sinaiCoboundary hirr ψHat ω - sinaiCoboundary hirr ψHat (twoSidedMarkovShift T ω) := by
  let σ := twoSidedMarkovShift T; let P := sinaiProject hirr
  let a (n : ℕ) := ψHat ((σ ^ (n : ℤ)) ω) - ψHat ((σ ^ (n : ℤ)) (P ω))
  let b (n : ℕ) := ψHat ((σ ^ (n : ℤ)) (σ ω)) - ψHat ((σ ^ (n : ℤ)) (P (σ ω)))
  have ha := summable_sinaiCoboundary hirr hρ1 hψ ω
  have hb := summable_sinaiCoboundary hirr hρ1 hψ (σ ω)
  have hP : sinaiProject hirr (σ (P ω)) = sinaiProject hirr (σ ω) := by
    simp only [σ, P, sinaiProject_def, twoSidedToOneSided_twoSidedMarkovShift,
      twoSidedToOneSided_sinaiExtendLeft]
  have hsub : (∑' n : ℕ, b n) - (∑' n : ℕ, a (n + 1)) = sinaiCoboundary hirr ψHat (σ (P ω)) := by
    rw [← hb.tsum_sub ((summable_nat_add_iff 1).mpr ha), sinaiCoboundary_def]
    exact tsum_congr fun n ↦ by
      rw [twoSidedMarkovShift_zpow_succ_apply ω n,
        twoSidedMarkovShift_zpow_succ_apply (P ω) n, hP]; ring
  have hω : sinaiCoboundary hirr ψHat ω = a 0 + ∑' n : ℕ, a (n + 1) := ha.tsum_eq_zero_add
  rw [sinaiOneSided_def, ← sinaiProject_def hirr ω, hω,
    show sinaiCoboundary hirr ψHat (σ ω) = ∑' n : ℕ, b n from rfl,
    show a 0 = ψHat ω - ψHat (P ω) by simp [a]]; linarith

private lemma abs_sinaiOneSided_le (hρ1 : ρ < 1) (hψ : IsTwoSidedHolder ρ ψHat)
    (x : OneSidedMarkovSpace T) :
    |sinaiOneSided hirr ψHat x| ≤
      twoSidedSupNorm ψHat + twoSidedHolderSeminorm ρ ψHat / (1 - ρ) :=
  sinaiOneSided_def hirr ψHat x ▸ (abs_add_le _ _).trans
    (add_le_add (abs_apply_le_twoSidedSupNorm hψ _) (abs_sinaiCoboundary_le hirr hρ1 hψ _))

private lemma abs_sub_sinaiExtendLeft_shift_le (hψ : IsTwoSidedHolder ρ ψHat) {M r : ℕ}
    {u v : OneSidedMarkovSpace T} (hM : 1 ≤ M) (hrM : r ≤ M - 1)
    (huv : OneSidedAgreesUpTo M u v) :
    |ψHat ((twoSidedMarkovShift T ^ (r : ℤ)) (sinaiExtendLeft hirr u)) -
      ψHat ((twoSidedMarkovShift T ^ (r : ℤ)) (sinaiExtendLeft hirr v))| ≤
      twoSidedHolderSeminorm ρ ψHat * ρ ^ (M - 1 - r) := by
  refine abs_sub_le_twoSidedHolderSeminorm_mul_pow hψ fun k hk ↦ ?_
  rw [twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_zpow_coe_apply]
  have := (abs_le.mp hk).2
  exact sinaiExtendLeft_twoSidedToOneSided_agrees hirr hM huv (by omega)

private lemma sum_range_pow_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {N m : ℕ} (hm : 2 * m ≤ N) :
    ∑ j ∈ Finset.range m, ρ ^ (N - 1 - j) ≤ ρ ^ m / (1 - ρ) :=
  calc ∑ j ∈ Finset.range m, ρ ^ (N - 1 - j)
      ≤ ∑ j ∈ Finset.range m, ρ ^ m * ρ ^ (m - 1 - j) := Finset.sum_le_sum fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [← pow_add]
        exact pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
    _ = ρ ^ m * ∑ i ∈ Finset.range m, ρ ^ i := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun i ↦ ρ ^ i) m]
    _ ≤ ρ ^ m * (∑' i : ℕ, ρ ^ i) := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hρ0 _)
        (pow_nonneg hρ0 m)
    _ = ρ ^ m / (1 - ρ) := by rw [tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

private lemma oneSidedVar_sinaiOneSided_div_pow_le (hρ1 : ρ < 1) (hψ : IsTwoSidedHolder ρ ψHat)
    (n : ℕ) : oneSidedVar n (sinaiOneSided hirr ψHat) / (Real.sqrt ρ) ^ n ≤
      2 * twoSidedSupNorm ψHat + (5 / ((1 - ρ) * ρ)) * twoSidedHolderSeminorm ρ ψHat := by
  let M := twoSidedSupNorm ψHat; let S := twoSidedHolderSeminorm ρ ψHat
  have hρ0 := hψ.1; have hsq0 := Real.sqrt_pos.mpr hρ0
  have hsq1 : Real.sqrt ρ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0.le hρ1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have hM_nn : 0 ≤ M := twoSidedSupNorm_nonneg ψHat
  have hS_nn : 0 ≤ S := twoSidedHolderSeminorm_nonneg hρ0 ψHat; have hpow := pow_pos hsq0 n
  rw [div_le_iff₀ hpow]; refine Real.sSup_le (fun _ ⟨x, y, hxy, hr⟩ ↦ ?_) (by positivity)
  rw [hr]; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [pow_zero, mul_one]
    have hdiv := div_le_div_of_nonneg_left hS_nn (by positivity)
      (mul_le_of_le_one_right h1ρ.le hρ1.le)
    have h1 : 2 * (S / (1 - ρ)) ≤ (5 / ((1 - ρ) * ρ)) * S := by
      rw [show (5 / ((1 - ρ) * ρ)) * S = 5 * (S / ((1 - ρ) * ρ)) by ring]
      nlinarith [div_nonneg hS_nn h1ρ.le]
    linarith [abs_sub (sinaiOneSided hirr ψHat x) (sinaiOneSided hirr ψHat y),
      abs_sinaiOneSided_le hirr hρ1 hψ x, abs_sinaiOneSided_le hirr hρ1 hψ y]
  · let N := n - 1; let m := N / 2; let E := sinaiExtendLeft hirr; let σ := twoSidedMarkovShift T
    let d (z : OneSidedMarkovSpace T) (j : ℕ) :=
      ψHat ((σ ^ (j : ℤ)) (σ (E z))) - ψHat ((σ ^ (j : ℤ)) (sinaiProject hirr (σ (E z))))
    have hlead0 : |ψHat (E x) - ψHat (E y)| ≤ S * ρ ^ N := by
      simpa [N, E, S] using abs_sub_sinaiExtendLeft_shift_le hirr hψ hn_pos (Nat.zero_le _) hxy
    have hlead : |ψHat (E x) - ψHat (E y)| ≤ S * ρ ^ m / (1 - ρ) :=
      hlead0.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1.le (by omega))
        hS_nn).trans (le_div_self (by positivity) h1ρ (by linarith)))
    have hP_sh (z : OneSidedMarkovSpace T) :
        sinaiProject hirr (σ (E z)) = E (oneSidedMarkovShift T z) := by
      rw [sinaiProject_def, twoSidedToOneSided_twoSidedMarkovShift,
        twoSidedToOneSided_sinaiExtendLeft]
    have hterm_j : ∀ j ∈ Finset.range m, |d x j - d y j| ≤ 2 * S * ρ ^ (N - 1 - j) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      let f₁ (z : OneSidedMarkovSpace T) := ψHat ((σ ^ (j : ℤ)) (σ (E z)))
      let f₂ (z : OneSidedMarkovSpace T) := ψHat ((σ ^ (j : ℤ)) (sinaiProject hirr (σ (E z))))
      have h1 : |f₁ x - f₁ y| ≤ S * ρ ^ (N - 1 - j) := by
        dsimp only [f₁]
        rw [← twoSidedMarkovShift_zpow_succ_apply, ← twoSidedMarkovShift_zpow_succ_apply]
        exact (show n - 1 - (j + 1) = N - 1 - j by omega) ▸
          abs_sub_sinaiExtendLeft_shift_le hirr hψ hn_pos (by omega) hxy
      have h2 : |f₂ x - f₂ y| ≤ S * ρ ^ (N - 1 - j) := by
        dsimp only [f₂]; rw [hP_sh, hP_sh]
        exact abs_sub_sinaiExtendLeft_shift_le hirr hψ (by omega) (by omega)
          fun r hr ↦ hxy (r + 1) (by omega)
      rw [show d x j - d y j = (f₁ x - f₁ y) - (f₂ x - f₂ y) by dsimp only [d, f₁, f₂]; ring]
      linarith [abs_sub (f₁ x - f₁ y) (f₂ x - f₂ y)]
    have hfin_le : |∑ j ∈ Finset.range m, (d x j - d y j)| ≤ 2 * (S * ρ ^ m / (1 - ρ)) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_j)).trans
        ((Finset.mul_sum _ _ _).symm.trans_le ((mul_le_mul_of_nonneg_left
          (sum_range_pow_sub_le hρ0.le hρ1 (by omega)) (by positivity)).trans_eq (by ring)))
    have htail (z : OneSidedMarkovSpace T) : |∑' k : ℕ, d z (k + m)| ≤ S * ρ ^ m / (1 - ρ) :=
      abs_tsum_le_of_geom hρ0.le hρ1 fun k ↦
        (abs_sinaiCoboundary_term_le hirr hψ _ (k + m)).trans_eq (by rw [pow_add]; ring)
    have hsp (z : OneSidedMarkovSpace T) : sinaiOneSided hirr ψHat z =
        ψHat (E z) + (∑ j ∈ Finset.range m, d z j + ∑' k : ℕ, d z (k + m)) := by
      rw [sinaiOneSided_def, sinaiCoboundary_def,
        (summable_sinaiCoboundary hirr hρ1 hψ (σ (E z))).sum_add_tsum_nat_add m]
    have htot_m : |sinaiOneSided hirr ψHat x - sinaiOneSided hirr ψHat y| ≤
        (5 / (1 - ρ)) * S * ρ ^ m := by
      let A := ψHat (E x) - ψHat (E y); let B := ∑ j ∈ Finset.range m, (d x j - d y j)
      let Cx := ∑' k : ℕ, d x (k + m); let Cy := ∑' k : ℕ, d y (k + m)
      have hsum := (Finset.sum_sub_distrib (s := Finset.range m) (f := d x) (g := d y)).symm
      rw [show sinaiOneSided hirr ψHat x - sinaiOneSided hirr ψHat y = A + B + Cx - Cy by
        linarith [hsp x, hsp y]]
      have h5 : 5 * (S * ρ ^ m / (1 - ρ)) = (5 / (1 - ρ)) * S * ρ ^ m := by ring
      linarith [abs_sub (A + B + Cx) Cy, abs_add_le (A + B) Cx, abs_add_le A B, htail x, htail y]
    have hpow_m : ρ ^ m ≤ ρ⁻¹ * (Real.sqrt ρ) ^ n := by
      rw [show ρ ^ m = ρ⁻¹ * (Real.sqrt ρ) ^ (2 * m + 2) by
        rw [pow_add, pow_mul, Real.sq_sqrt hρ0.le, mul_comm (ρ ^ m), inv_mul_cancel_left₀ hρ0.ne']]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hsq0.le hsq1.le (by omega : n ≤ 2 * m + 2)) (inv_nonneg.mpr hρ0.le)
    have hfinal : |sinaiOneSided hirr ψHat x - sinaiOneSided hirr ψHat y| ≤
        (5 / ((1 - ρ) * ρ)) * S * (Real.sqrt ρ) ^ n :=
      (htot_m.trans (mul_le_mul_of_nonneg_left hpow_m (by positivity))).trans_eq
        (by field_simp [h1ρ.ne', hρ0.ne'])
    nlinarith [mul_nonneg (mul_nonneg zero_le_two hM_nn) hpow.le]

/-- **Sinai's One-Sided $\sqrt{\rho}$-Hölder Regularity**: `sinaiOneSided hirr ψHat` is one-sided
$\sqrt{\rho}$-Hölder whenever `ρ < 1` and `IsTwoSidedHolder ρ ψHat`. -/
theorem isOneSidedHolder_sinaiOneSided (hρ1 : ρ < 1) (hψ : IsTwoSidedHolder ρ ψHat) :
    IsOneSidedHolder (Real.sqrt ρ) (sinaiOneSided hirr ψHat) :=
  ⟨Real.sqrt_pos.mpr hψ.1,
    ⟨twoSidedSupNorm ψHat + twoSidedHolderSeminorm ρ ψHat / (1 - ρ),
      fun _ ⟨x, hr⟩ ↦ hr ▸ abs_sinaiOneSided_le hirr hρ1 hψ x⟩,
    ⟨2 * twoSidedSupNorm ψHat + (5 / ((1 - ρ) * ρ)) * twoSidedHolderSeminorm ρ ψHat,
      fun _ ⟨n, hr⟩ ↦ hr ▸ oneSidedVar_sinaiOneSided_div_pow_le hirr hρ1 hψ n⟩⟩

/-- **Sinai's One-Sided $\sqrt{\rho}$-Hölder Operator Norm Bound**: the $\sqrt{\rho}$-Hölder
norm of `sinaiOneSided hirr ψHat` is bounded by `sinaiHolderConst ρ * twoSidedHolderNorm ρ ψHat`. -/
theorem oneSidedHolderNorm_sinaiOneSided_le (hρ1 : ρ < 1) (hψ : IsTwoSidedHolder ρ ψHat) :
    oneSidedHolderNorm (Real.sqrt ρ) (sinaiOneSided hirr ψHat) ≤
      sinaiHolderConst ρ * twoSidedHolderNorm ρ ψHat := by
  let M := twoSidedSupNorm ψHat; let S := twoSidedHolderSeminorm ρ ψHat
  have hρ0 := hψ.1; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hM_nn : 0 ≤ M := twoSidedSupNorm_nonneg ψHat
  have hS_nn : 0 ≤ S := twoSidedHolderSeminorm_nonneg hρ0 ψHat
  have hsup : oneSidedSupNorm (sinaiOneSided hirr ψHat) ≤ M + S / (1 - ρ) :=
    Real.sSup_le (fun _ ⟨x, hr⟩ ↦ hr ▸ abs_sinaiOneSided_le hirr hρ1 hψ x) (by positivity)
  have hsemi : oneSidedHolderSeminorm (Real.sqrt ρ) (sinaiOneSided hirr ψHat) ≤
      2 * M + (5 / ((1 - ρ) * ρ)) * S :=
    Real.sSup_le (fun _ ⟨n, hr⟩ ↦ hr ▸ oneSidedVar_sinaiOneSided_div_pow_le hirr hρ1 hψ n)
      (by positivity)
  have h1_div : S / (1 - ρ) ≤ (1 / ((1 - ρ) * ρ)) * S :=
    (div_le_div_of_nonneg_left hS_nn (by positivity)
      (mul_le_of_le_one_right h1ρ.le hρ1.le)).trans_eq (by ring)
  rw [oneSidedHolderNorm_def, sinaiHolderConst_def, twoSidedHolderNorm_def]
  have hprod_nn : 0 ≤ (6 / ((1 - ρ) * ρ)) * M := by positivity
  nlinarith [show (3 + 6 / ((1 - ρ) * ρ)) * (M + S) =
    3 * M + (6 / ((1 - ρ) * ρ)) * M + 3 * S + (1 / ((1 - ρ) * ρ)) * S +
      (5 / ((1 - ρ) * ρ)) * S by ring]

/-- Integral preservation under Sinai's coboundary reduction for finite shift-invariant measures. -/
theorem integral_sinaiOneSided_map_eq [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hρ1 : ρ < 1) (hψ : IsTwoSidedHolder ρ ψHat)
    {μHat : Measure (TwoSidedMarkovSpace T)} [IsFiniteMeasure μHat]
    (hμ : MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat) :
    ∫ x, sinaiOneSided hirr ψHat x ∂(μHat.map (twoSidedToOneSided T)) = ∫ ω, ψHat ω ∂μHat := by
  let σ := twoSidedMarkovShift T; let u := sinaiCoboundary hirr ψHat
  have hsq1 : Real.sqrt ρ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hψ.1.le hρ1
  rw [integral_map (measurable_twoSidedToOneSided T).aemeasurable
      ((isOneSidedHolder_sinaiOneSided hirr hρ1 hψ).measurable hsq1).aestronglyMeasurable,
    show (fun ω ↦ sinaiOneSided hirr ψHat (twoSidedToOneSided T ω)) =
      fun ω ↦ ψHat ω + (u (σ ω) - u ω) from
      funext fun ω ↦ by linarith [sinaiCoboundary_cohomology_eq hirr hρ1 hψ ω]]
  have hu_int : Integrable u μHat :=
    .of_bound (measurable_sinaiCoboundary hirr hρ1 hψ).aestronglyMeasurable
      (twoSidedHolderSeminorm ρ ψHat / (1 - ρ))
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (abs_sinaiCoboundary_le hirr hρ1 hψ ω))
  have hu' : Integrable u (μHat.map ⇑σ) := by rwa [hμ.map_eq]
  have hu_sh : Integrable (fun ω ↦ u (σ ω)) μHat :=
    (integrable_map_measure hu'.aestronglyMeasurable hμ.aemeasurable).mp hu'
  have hdiff : Integrable (fun ω ↦ u (σ ω) - u ω) μHat := hu_sh.sub hu_int
  have hint_sh := integral_map hμ.aemeasurable
    (measurable_sinaiCoboundary hirr hρ1 hψ).aestronglyMeasurable
  rw [hμ.map_eq] at hint_sh
  rw [integral_add (hψ.integrable hρ1 μHat) hdiff, integral_sub hu_sh hu_int,
    ← hint_sh, sub_self, add_zero]

/-- **Free-Energy Preservation under Sinai's Reduction**: two-sided free energy coincides with
one-sided free energy of `sinaiOneSided hirr ψHat` under `(μHat.map (twoSidedToOneSided T))`. -/
theorem measureFreeEnergy_twoSided_eq_oneSided_sinai [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hρ1 : ρ < 1) (hψ : IsTwoSidedHolder ρ ψHat)
    {μHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure μHat]
    (hμ : MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat) :
    measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat μHat =
      measureFreeEnergy (oneSidedMarkovShift T) (sinaiOneSided hirr ψHat)
        (μHat.map (twoSidedToOneSided T)) := by
  rw [measureFreeEnergy_def, measureFreeEnergy_def,
    kolmogorovSinaiEntropy_twoSidedMarkovShift_eq hμ, integral_sinaiOneSided_map_eq hirr hρ1 hψ hμ]
end SinaiBounds
end SinaiCoboundaryAndReduction

/-! ### Nontrivial Witness on the Full Two-Symbol Shift -/

section Witness
/-- Concrete nontrivial witness: on `TwoSidedMarkovSpace (FullRel (Fin 2))` with the Dirac mass
at `constTwoSidedFull 0`, entropy preservation and Sinai free-energy reduction hold actively. -/
theorem exists_nontrivial_sinaiReduction_witness :
    ∃ (T : Fin 2 → Fin 2 → Prop) (_ : Nontrivial (TwoSidedMarkovSpace T))
      (_ : TopologicalSpace (Fin 2)) (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
      (μHat : Measure (TwoSidedMarkovSpace T)) (_ : IsProbabilityMeasure μHat)
      (ψHat : TwoSidedMarkovSpace T → ℝ),
      MeasurePreserving ⇑(twoSidedMarkovShift T) μHat μHat ∧
      IsTwoSidedHolder (1 / 2) ψHat ∧ (∃ ω₁ ω₂, ψHat ω₁ ≠ ψHat ω₂) ∧
      measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat μHat =
        measureFreeEnergy (oneSidedMarkovShift T) (sinaiOneSided hirr ψHat)
          (μHat.map (twoSidedToOneSided T)) := by
  let _ : TopologicalSpace (Fin 2) := ⊥
  have hirr := (isPrimitive_transitionMatrix_fullRel (A := Fin 2)).isIrreducible
  have hmp : MeasurePreserving ⇑(twoSidedMarkovShift (FullRel (Fin 2)))
      (Measure.dirac (constTwoSidedFull 0)) (Measure.dirac (constTwoSidedFull 0)) :=
    ⟨measurable_twoSidedMarkovShift _, by
      rw [Measure.map_dirac' (measurable_twoSidedMarkovShift _)]; rfl⟩
  obtain ⟨ψHat, hne, hψ⟩ := exists_nontrivial_isTwoSidedHolder
  exact ⟨FullRel (Fin 2), inferInstance, ⊥, hirr, Measure.dirac (constTwoSidedFull 0),
    inferInstance, ψHat, hmp, hψ, hne,
    measureFreeEnergy_twoSided_eq_oneSided_sinai hirr (by norm_num) hψ hmp⟩
end Witness

end Dynamics
