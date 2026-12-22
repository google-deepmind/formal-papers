module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.KatokCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MeanDimVariational
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MisiurewiczFixedScale
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliNaturalExtension
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShapiraCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShapiraTower
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.UltrametricGroup
import Mathlib.Algebra.BigOperators.Field
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Kakutani Skyscraper Abramov Entropy Formula

This module proves the unconditional bounded-height Kakutani skyscraper entropy theorem:
for any probability-preserving transformation `R : A → A` on `(A, ν)` and any bounded positive
measurable height function `m : A → ℕ` (`1 ≤ m a ≤ M`), the Kolmogorov–Sinai entropy of the
Kakutani skyscraper map `F` over `(A, ν, R)` with height `m` satisfies
$$h_\mu(F) = \frac{h_\nu(R)}{\int_A m \, d\nu}.$$

Unlike proofs via ergodic decomposition or Rokhlin's theorem for invertible maps, this proof
applies to arbitrary (not necessarily ergodic or invertible) probability-preserving maps using
the top-level partition `P_top` and the convergence of conditional partition entropies
`H_μ(P | T⁻¹ P_T^{(r)}) → h_μ(T, P)`.

## Main declarations
- `Dynamics.tendsto_condPartitionEntropy_dynamicalRefinement`
- `Dynamics.skyscraperSpace`, `Dynamics.skyscraperMap`, `Dynamics.skyscraperMeasure`
- `Dynamics.isProbabilityMeasure_skyscraperMeasure`, `Dynamics.measurePreserving_skyscraperMap`
- `Dynamics.kolmogorovSinaiEntropy_skyscraperMap`
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### Conditional Entropy Convergence and Partition Helpers -/

private lemma sum_erase_empty_image_sky {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (φ : α → Set β)
    (hdisj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, a₁ ≠ a₂ → Disjoint (φ a₁) (φ a₂))
    (g : Set β → M) (hg : g ∅ = 0) :
    ∑ C ∈ (s.image φ).erase ∅, g C = ∑ a ∈ s, g (φ a) := by
  classical
  have h1 : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext C
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hC, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hC⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    by_contra hne
    have h₁' := Finset.mem_filter.mp h₁
    have h₂' := Finset.mem_filter.mp h₂
    have hbot := (hdisj a₁ h₁'.1 a₂ h₂'.1 hne).eq_bot
    rw [h12, Set.inter_self, Set.bot_eq_empty] at hbot
    exact h₂'.2 hbot
  have hzero : ∑ a ∈ s.filter (fun a ↦ ¬φ a ≠ ∅), g (φ a) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg]
  rw [h1, Finset.sum_image hinj, ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    hzero, add_zero]

private lemma sum_parts_inf_sky {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  classical
  rw [Finpartition.parts_inf, Set.bot_eq_empty,
    sum_erase_empty_image_sky (P.parts ×ˢ Q.parts) (fun bc ↦ bc.1 ∩ bc.2)
      (fun bc₁ h₁ bc₂ h₂ hne ↦ by
        rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
        · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
            Set.inter_subset_left Set.inter_subset_left
        · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
            fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right)
      g hg,
    ← Finset.sum_product']

private lemma sum_measureReal_inter_parts_sky {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B) :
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

private lemma condPartitionEntropy_eq_sum_fiber_sky {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q =
      ∑ B ∈ Q.parts, μ.real B * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    sum_parts_inf_sky P Q _ (by simp), Finset.sum_comm]
  have hterm (B : Set X) (hB : B ∈ Q.parts) :
      ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
        Real.negMulLog (μ.real B) +
          μ.real B * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · have hAB0 (A : Set X) : μ.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [Finset.sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero], hB0,
        Real.negMulLog_zero, zero_add, zero_mul]
    · have hexp (A : Set X) (_ : A ∈ P.parts) :
          Real.negMulLog (μ.real (A ∩ B)) =
            (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
              μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        conv_lhs =>
          rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
            (mul_div_cancel₀ _ hB0).symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        sum_measureReal_inter_parts_sky hP (hQ B hB), div_self hB0, one_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left]

private lemma dynRef_succ_right {X : Type*} (P : Finpartition (Set.univ : Set X))
    (T : X → X) (n : ℕ) :
    P.dynamicalRefinement T (n + 1) = P.dynamicalRefinement T n ⊓ P.preimage (T^[n]) := by
  rw [P.dynamicalRefinement_add T n 1, Finpartition.dynamicalRefinement_one]

private lemma dynRef_anti {X : Type*} (P : Finpartition (Set.univ : Set X)) (T : X → X) :
    Antitone (P.dynamicalRefinement T) :=
  antitone_nat_of_succ_le fun n ↦ by rw [dynRef_succ_right]; exact inf_le_left

private lemma dynRef_le_preimage {X : Type*} (P : Finpartition (Set.univ : Set X))
    (T : X → X) {j n : ℕ} (hjn : j < n) :
    P.dynamicalRefinement T n ≤ P.preimage (T^[j]) :=
  (dynRef_anti P T (Nat.succ_le_of_lt hjn)).trans (by rw [dynRef_succ_right]; exact inf_le_right)

private lemma ofReal_dynEnt_le_ks {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ENNReal.ofReal (dynamicalPartitionEntropy T μ P) ≤ kolmogorovSinaiEntropy T μ := by
  rw [kolmogorovSinaiEntropy_def]
  exact le_iSup₂ (f := fun Q (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
    ENNReal.ofReal (dynamicalPartitionEntropy T μ Q)) P hP

private lemma finpartition_le_of_same_part {X : Type*} {P Q : Finpartition (Set.univ : Set X)}
    (h : ∀ A ∈ P.parts, ∀ x ∈ A, ∀ y ∈ A, ∀ B ∈ Q.parts, x ∈ B → y ∈ B) : P ≤ Q := by
  intro A hA
  obtain ⟨x, hxA⟩ := Set.ne_empty_iff_nonempty.mp (P.ne_bot hA)
  have hQsup : (⋃ B ∈ Q.parts, B) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
  obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp (hQsup.symm ▸ Set.mem_univ x)
  exact ⟨B, hB, fun y hyA ↦ h A hA x hxA y hyA B hB hxB⟩

private lemma same_part_of_mem_preimage {X Y : Type*} {P : Finpartition (Set.univ : Set Y)}
    {f : X → Y} {C : Set X} (hC : C ∈ (P.preimage f).parts)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    {A : Set Y} (hA : A ∈ P.parts) (hxA : f x ∈ A) : f y ∈ A := by
  obtain ⟨_, A', hA', rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
  have hEq : A' = A := by
    by_contra hne
    exact Set.disjoint_left.mp (P.disjoint hA' hA hne) hx hxA
  exact hEq ▸ hy

private lemma same_part_of_mem_dynRef {X : Type*} {P : Finpartition (Set.univ : Set X)}
    {T : X → X} {n : ℕ} {C : Set X} (hC : C ∈ (P.dynamicalRefinement T n).parts)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) {j : ℕ} (hj : j < n)
    {A : Set X} (hA : A ∈ P.parts) (hxA : T^[j] x ∈ A) : T^[j] y ∈ A := by
  obtain ⟨D, hD, hCD⟩ := dynRef_le_preimage P T hj hC
  exact same_part_of_mem_preimage hD (hCD hx) (hCD hy) hA hxA

private lemma same_dynRef_of_forall_preimage {X : Type*} (P : Finpartition (Set.univ : Set X))
    (T : X → X) : ∀ (n : ℕ) (x y : X),
    (∀ j < n, ∀ W ∈ (P.preimage (T^[j])).parts, x ∈ W → y ∈ W) →
    ∀ U ∈ (P.dynamicalRefinement T n).parts, x ∈ U → y ∈ U := by
  intro n x y hxy
  induction n with
  | zero =>
    intro U hU _
    exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)) ▸ Set.mem_univ y
  | succ n ih =>
    intro U hU hxU
    rw [dynRef_succ_right, Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hU
    obtain ⟨_, ⟨U₁, W⟩, hmem, rfl⟩ := hU
    obtain ⟨hU₁, hW⟩ := Finset.mem_product.mp hmem
    exact ⟨ih (fun j hj ↦ hxy j (Nat.lt_succ_of_lt hj)) U₁ hU₁ hxU.1,
      hxy n (Nat.lt_succ_self n) W hW hxU.2⟩

private lemma finpartition_le_dynRef_of_forall {X : Type*}
    {P Q : Finpartition (Set.univ : Set X)} {T : X → X} {n : ℕ}
    (h : ∀ j < n, Q ≤ P.preimage (T^[j])) : Q ≤ P.dynamicalRefinement T n := by
  induction n with
  | zero => rw [Finpartition.dynamicalRefinement_zero]; exact le_top
  | succ n ih =>
    rw [dynRef_succ_right]
    exact le_inf (ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self n))

private lemma dynamicalPartitionEntropy_mono_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    (hPQ : P ≤ Q) :
    dynamicalPartitionEntropy T μ Q ≤ dynamicalPartitionEntropy T μ P := by
  have hle (n : ℕ) :
      partitionEntropy μ (Q.dynamicalRefinement T n) / (n : ℝ) ≤
        partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    refine partitionEntropy_anti (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP
      hT.measurable n) ?_
    exact finpartition_le_dynRef_of_forall fun j hj ↦
      (dynRef_le_preimage P T hj).trans (Finpartition.preimage_mono hPQ (T^[j]))
  exact le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hQ)
    (hT.tendsto_partitionEntropy_div hP) (Eventually.of_forall hle)

@[expose] public section

/-- For any measure-preserving map `T` on a probability space `(X, μ)` and any measurable finite
partition `P`, the conditional partition entropy `H_μ(P | T⁻¹ (P_T^{(r)}))` decreases to the
dynamical partition entropy `h_μ(T, P)` as `r → ∞`. -/
theorem tendsto_condPartitionEntropy_dynamicalRefinement {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Tendsto (fun r ↦ condPartitionEntropy μ P ((P.dynamicalRefinement T r).preimage T))
      atTop (nhds (dynamicalPartitionEntropy T μ P)) := by
  let a : ℕ → ℝ := fun n ↦ partitionEntropy μ (P.dynamicalRefinement T n)
  let d : ℕ → ℝ := fun r ↦ condPartitionEntropy μ P ((P.dynamicalRefinement T r).preimage T)
  have hPm (r : ℕ) : ∀ A ∈ (P.dynamicalRefinement T r).parts, MeasurableSet A := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable r
  have hPre (r : ℕ) : ∀ B ∈ ((P.dynamicalRefinement T r).preimage T).parts, MeasurableSet B :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hPm r) hT.measurable
  have hd_step (r : ℕ) : a (r + 1) = a r + d r := by
    dsimp only [a, d]
    rw [Finpartition.dynamicalRefinement_succ, partitionEntropy_inf_eq_add_condPartitionEntropy,
      hT.partitionEntropy_preimage (hPm r)]
  have hd_nn (r : ℕ) : 0 ≤ d r := condPartitionEntropy_nonneg hP (hPre r)
  have hd_anti : Antitone d := fun r₁ r₂ hr ↦
    condPartitionEntropy_mono_right hP (hPre r₂) (Finpartition.preimage_mono (dynRef_anti P T hr) T)
  have hbd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨r, rfl⟩; exact hd_nn r⟩
  let L : ℝ := ⨅ r, d r
  have htend : Tendsto d atTop (nhds L) := tendsto_atTop_ciInf hd_anti hbd
  have htel (m k : ℕ) : a (m + k) = a m + ∑ i ∈ Finset.range k, d (m + i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hd_step (m + k), ih, Finset.sum_range_succ, add_assoc]
  have hL_le : L ≤ dynamicalPartitionEntropy T μ P := by
    have hlow (n : ℕ) : (a 0 + (n : ℝ) * L) / (n : ℝ) ≤ a n / (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have h1 := htel 0 n
      rw [zero_add] at h1
      rw [h1]
      gcongr
      calc (n : ℝ) * L = ∑ _ ∈ Finset.range n, L := by simp
        _ ≤ ∑ i ∈ Finset.range n, d (0 + i) := Finset.sum_le_sum fun i _ ↦ ciInf_le hbd (0 + i)
    have hlim_low : Tendsto (fun n : ℕ ↦ (a 0 + (n : ℝ) * L) / (n : ℝ)) atTop (nhds L) := by
      have heq : (fun n : ℕ ↦ (a 0 + (n : ℝ) * L) / (n : ℝ)) =ᶠ[atTop]
          (fun n : ℕ ↦ a 0 / (n : ℝ) + L) := by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn0]
      refine Tendsto.congr' heq.symm ?_
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (a 0)).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlim_low (hT.tendsto_partitionEntropy_div hP)
      (Eventually.of_forall hlow)
  have hle_d (m : ℕ) : dynamicalPartitionEntropy T μ P ≤ d m := by
    have hhi : ∀ᶠ n : ℕ in atTop, a n / (n : ℝ) ≤ (a m + (n : ℝ) * d m) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop m] with n hn
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [htel m k]
      gcongr
      calc ∑ i ∈ Finset.range k, d (m + i)
          ≤ ∑ _ ∈ Finset.range k, d m :=
            Finset.sum_le_sum fun i _ ↦ hd_anti (Nat.le_add_right m i)
        _ = (k : ℝ) * d m := by simp
        _ ≤ ((m + k : ℕ) : ℝ) * d m :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left k m) (hd_nn m)
    have hlim_hi : Tendsto (fun n : ℕ ↦ (a m + (n : ℝ) * d m) / (n : ℝ)) atTop (nhds (d m)) := by
      have heq : (fun n : ℕ ↦ (a m + (n : ℝ) * d m) / (n : ℝ)) =ᶠ[atTop]
          (fun n : ℕ ↦ a m / (n : ℝ) + d m) := by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn0]
      refine Tendsto.congr' heq.symm ?_
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (a m)).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hP) hlim_hi hhi
  have hEq : L = dynamicalPartitionEntropy T μ P := le_antisymm hL_le (le_ciInf hle_d)
  rwa [← hEq]

/-! ### Kakutani Skyscraper Space, Map, and Measure -/

/-- Phase space of the Kakutani skyscraper over `A` with integer roof height `m : A → ℕ`. -/
def skyscraperSpace {A : Type*} (m : A → ℕ) : Set (A × ℕ) :=
  {p : A × ℕ | p.2 < m p.1}

/-- Membership characterization for `Dynamics.skyscraperSpace`. -/
@[simp]
lemma mem_skyscraperSpace_iff {A : Type*} (m : A → ℕ) (p : A × ℕ) :
    p ∈ skyscraperSpace m ↔ p.2 < m p.1 := Iff.rfl

/-- Kakutani skyscraper map over `(A, R)` with height `m : A → ℕ`. -/
def skyscraperMap {A : Type*} (R : A → A) (m : A → ℕ) : A × ℕ → A × ℕ :=
  fun p ↦ if p.2 + 1 < m p.1 then (p.1, p.2 + 1) else (R p.1, 0)

/-- Evaluation formula for `Dynamics.skyscraperMap`. -/
@[simp]
lemma skyscraperMap_apply {A : Type*} (R : A → A) (m : A → ℕ) (p : A × ℕ) :
    skyscraperMap R m p = if p.2 + 1 < m p.1 then (p.1, p.2 + 1) else (R p.1, 0) := rfl

/-- Normalized Kakutani skyscraper probability measure on `A × ℕ` supported on
`skyscraperSpace m`. -/
noncomputable def skyscraperMeasure {A : Type*} [MeasurableSpace A]
    (ν : Measure A) (m : A → ℕ) : Measure (A × ℕ) :=
  (ENNReal.ofReal (∫ a, (m a : ℝ) ∂ν))⁻¹ •
    (ν.prod Measure.count).restrict (skyscraperSpace m)

/-- Definitional equality for `Dynamics.skyscraperMeasure`. -/
lemma skyscraperMeasure_def {A : Type*} [MeasurableSpace A]
    (ν : Measure A) (m : A → ℕ) :
    skyscraperMeasure ν m =
      (ENNReal.ofReal (∫ a, (m a : ℝ) ∂ν))⁻¹ •
        (ν.prod Measure.count).restrict (skyscraperSpace m) := rfl

end

private lemma measurableSet_skyscraperSpace {A : Type*} [MeasurableSpace A]
    {m : A → ℕ} (hm : Measurable m) : MeasurableSet (skyscraperSpace m) :=
  measurableSet_lt measurable_snd (hm.comp measurable_fst)

private lemma measurable_snd_succ {A : Type*} [MeasurableSpace A] :
    Measurable (fun p : A × ℕ ↦ p.2 + 1) :=
  measurable_snd.add_const (1 : ℕ)

private lemma measurable_skyscraperMap {A : Type*} [MeasurableSpace A]
    {R : A → A} (hR : Measurable R) {m : A → ℕ} (hm : Measurable m) :
    Measurable (skyscraperMap R m) :=
  Measurable.ite (measurableSet_lt measurable_snd_succ (hm.comp measurable_fst))
    (measurable_fst.prodMk measurable_snd_succ)
    ((hR.comp measurable_fst).prodMk measurable_const)

private lemma skyscraperMap_mem_skyscraperSpace {A : Type*} {R : A → A} {m : A → ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) {p : A × ℕ} :
    skyscraperMap R m p ∈ skyscraperSpace m := by
  rw [skyscraperMap_apply, mem_skyscraperSpace_iff]
  split_ifs with h
  · exact h
  · exact hm_pos (R p.1)

private lemma integrable_height {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {m : A → ℕ} (hm_meas : Measurable m)
    {M : ℕ} (hm_le : ∀ a, m a ≤ M) :
    Integrable (fun a ↦ (m a : ℝ)) ν :=
  Integrable.of_bound ((measurable_from_top.comp hm_meas).aestronglyMeasurable) (M : ℝ)
    (Eventually.of_forall fun a ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hm_le a)

private lemma one_le_integral_height {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {m : A → ℕ} (hm_meas : Measurable m)
    {M : ℕ} (hm_pos : ∀ a, 1 ≤ m a) (hm_le : ∀ a, m a ≤ M) :
    (1 : ℝ) ≤ ∫ a, (m a : ℝ) ∂ν := by
  have h1 : (1 : ℝ) = ∫ _ : A, (1 : ℝ) ∂ν := by simp
  rw [h1]
  exact integral_mono (integrable_const (1 : ℝ)) (integrable_height hm_meas hm_le)
    fun a ↦ by exact_mod_cast hm_pos a

private lemma prod_count_skyscraperSpace {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {m : A → ℕ} (hm_meas : Measurable m)
    {M : ℕ} (hm_le : ∀ a, m a ≤ M) :
    (ν.prod Measure.count) (skyscraperSpace m) = ENNReal.ofReal (∫ a, (m a : ℝ) ∂ν) := by
  rw [Measure.prod_apply (measurableSet_skyscraperSpace hm_meas)]
  have hsec (a : A) :
      Measure.count (Prod.mk a ⁻¹' skyscraperSpace m) = ENNReal.ofReal (m a : ℝ) := by
    have hset : Prod.mk a ⁻¹' skyscraperSpace m = (Finset.range (m a) : Set ℕ) := by
      ext j; simp [skyscraperSpace]
    rw [hset, Measure.count_apply_finset, Finset.card_range, ENNReal.ofReal_natCast]
  simp_rw [hsec]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_height hm_meas hm_le)
    (Eventually.of_forall fun a ↦ Nat.cast_nonneg (m a))).symm

@[expose] public section

/-- For any bounded positive measurable height `m : A → ℕ` on a probability space `(A, ν)`,
`skyscraperMeasure ν m` is a probability measure. -/
theorem isProbabilityMeasure_skyscraperMeasure {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {m : A → ℕ} (hm_meas : Measurable m)
    {M : ℕ} (hm_pos : ∀ a, 1 ≤ m a) (hm_le : ∀ a, m a ≤ M) :
    IsProbabilityMeasure (skyscraperMeasure ν m) := by
  constructor
  have hpos : 0 < ∫ a, (m a : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_height hm_meas hm_pos hm_le)
  rw [skyscraperMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, prod_count_skyscraperSpace hm_meas hm_le,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

/-- The Kakutani skyscraper map preserves `skyscraperMeasure ν m`. -/
theorem measurePreserving_skyscraperMap {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {R : A → A} (hR : MeasurePreserving R ν ν)
    {m : A → ℕ} (hm_meas : Measurable m) {M : ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (hm_le : ∀ a, m a ≤ M) :
    MeasurePreserving (skyscraperMap R m) (skyscraperMeasure ν m) (skyscraperMeasure ν m) := by
  have hF_meas : Measurable (skyscraperMap R m) := measurable_skyscraperMap hR.measurable hm_meas
  refine ⟨hF_meas, ?_⟩
  ext S hS
  rw [Measure.map_apply hF_meas hS, skyscraperMeasure_def, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply (hF_meas hS),
    Measure.restrict_apply hS]
  congr 1
  let S1 : Set (A × ℕ) := {p : A × ℕ | p.2 + 1 < m p.1 ∧ (p.1, p.2 + 1) ∈ S}
  let S2 : Set (A × ℕ) := {p : A × ℕ | p.2 + 1 = m p.1 ∧ (R p.1, 0) ∈ S}
  have hpre_eq : skyscraperMap R m ⁻¹' S ∩ skyscraperSpace m = S1 ∪ S2 := by
    ext ⟨a, j⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, skyscraperMap_apply, mem_skyscraperSpace_iff,
      Set.mem_union, S1, S2, Set.mem_ofPred_eq]
    by_cases hlt : j + 1 < m a
    · simp only [hlt, ite_true, true_and]
      have hne : j + 1 ≠ m a := hlt.ne
      have hjm : j < m a := Nat.lt_of_succ_lt hlt
      simp [hne, hjm]
    · simp only [hlt, ite_false, false_and, false_or]
      exact ⟨fun ⟨hS', hjm⟩ ↦ ⟨by omega, hS'⟩, fun ⟨heq, hS'⟩ ↦ ⟨hS', by omega⟩⟩
  have hS1_meas : MeasurableSet S1 :=
    (measurableSet_lt measurable_snd_succ (hm_meas.comp measurable_fst)).inter
      ((measurable_fst.prodMk measurable_snd_succ) hS)
  have hS2_meas : MeasurableSet S2 :=
    (measurableSet_eq_fun measurable_snd_succ (hm_meas.comp measurable_fst)).inter
      (((hR.measurable.comp measurable_fst).prodMk measurable_const) hS)
  have hdisj : Disjoint S1 S2 := Set.disjoint_left.mpr fun p h1 h2 ↦ h1.1.ne h2.1
  rw [hpre_eq, measure_union hdisj hS2_meas]
  have hsum_prod (U : Set (A × ℕ)) (hU : MeasurableSet U) :
      (ν.prod Measure.count) U = ∑' j : ℕ, ν {a : A | (a, j) ∈ U} := by
    rw [Measure.prod_apply_symm hU, lintegral_count]; rfl
  rw [hsum_prod S1 hS1_meas, hsum_prod S2 hS2_meas,
    hsum_prod _ (hS.inter (measurableSet_skyscraperSpace hm_meas))]
  have hterm2 : ∑' j : ℕ, ν {a : A | (a, j) ∈ S2} = ν {a : A | (a, 0) ∈ S ∧ 0 < m a} := by
    have hdisj_j : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ {a : A | (a, j) ∈ S2}) := by
      intro j₁ j₂ hne
      exact Set.disjoint_left.mpr fun a h1 h2 ↦ hne (Nat.succ.inj (h1.1.trans h2.1.symm))
    have hmeas_j (j : ℕ) : MeasurableSet {a : A | (a, j) ∈ S2} :=
      (measurableSet_eq_fun (measurable_const (a := j + 1)) hm_meas).inter
        ((hR.measurable.prodMk (measurable_const (a := (0 : ℕ)))) hS)
    rw [← measure_iUnion hdisj_j hmeas_j]
    have hunion : (⋃ j : ℕ, {a : A | (a, j) ∈ S2}) = R ⁻¹' {a : A | (a, 0) ∈ S} := by
      ext a
      simp only [Set.mem_iUnion, S2, Set.mem_ofPred_eq, Set.mem_preimage]
      exact ⟨fun ⟨_, _, hSa⟩ ↦ hSa, fun hSa ↦ ⟨m a - 1, Nat.sub_add_cancel (hm_pos a), hSa⟩⟩
    have hS0 : MeasurableSet {a : A | (a, 0) ∈ S} :=
      (measurable_id.prodMk (measurable_const (a := (0 : ℕ)))) hS
    rw [hunion, hR.measure_preimage hS0.nullMeasurableSet]
    congr 1; ext a
    exact ⟨fun h ↦ ⟨h, hm_pos a⟩, And.left⟩
  have htsum_rhs :
      ∑' j : ℕ, ν {a : A | (a, j) ∈ S ∩ skyscraperSpace m} =
        ν {a : A | (a, 0) ∈ S ∧ 0 < m a} +
          ∑' j : ℕ, ν {a : A | (a, j) ∈ S1} := by
    rw [tsum_eq_sum (s := Finset.range (M + 1)) fun j hj ↦ by
      have hjM : M < j := by simp only [Finset.mem_range, not_lt] at hj; omega
      have hempty : {a : A | (a, j) ∈ S ∩ skyscraperSpace m} = ∅ := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_skyscraperSpace_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _; exact le_trans (hm_le a) hjM.le
      rw [hempty, measure_empty]]
    rw [tsum_eq_sum (s := Finset.range M) fun j hj ↦ by
      have hjM : M ≤ j := by simp only [Finset.mem_range, not_lt] at hj; omega
      have hempty : {a : A | (a, j) ∈ S1} = ∅ := by
        ext a; simp only [S1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hlt; exfalso; have := hm_le a; omega
      rw [hempty, measure_empty]]
    rw [Finset.sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
    · congr 1
    · congr 1; ext a
      simp only [S1, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_skyscraperSpace_iff, and_comm]
  rw [hterm2, add_comm, ← htsum_rhs]

end

/-! ### Top-Level Partition Proof of the Skyscraper Entropy Formula -/

private lemma skyscraperMeasure_liftTop_real {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {m : A → ℕ} (hm_meas : Measurable m)
    {M : ℕ} (hm_pos : ∀ a, 1 ≤ m a) (hm_le : ∀ a, m a ≤ M)
    {E : Set A} (hE : MeasurableSet E) :
    (skyscraperMeasure ν m).real {p : A × ℕ | p.1 ∈ E ∧ p.2 + 1 = m p.1} =
      (∫ a, (m a : ℝ) ∂ν)⁻¹ * ν.real E := by
  let U : Set (A × ℕ) := {p : A × ℕ | p.1 ∈ E ∧ p.2 + 1 = m p.1}
  have hU_meas : MeasurableSet U :=
    (measurable_fst hE).inter
      (measurableSet_eq_fun measurable_snd_succ (hm_meas.comp measurable_fst))
  have hU_sub : U ⊆ skyscraperSpace m := fun p hp ↦ by
    have hEq : p.2 + 1 = m p.1 := hp.2
    rw [mem_skyscraperSpace_iff]; omega
  have hprod : (ν.prod Measure.count) U = ν E := by
    rw [Measure.prod_apply hU_meas]
    have hsec (a : A) : Measure.count (Prod.mk a ⁻¹' U) = Set.indicator E (1 : A → ℝ≥0∞) a := by
      by_cases ha : a ∈ E
      · have hset : Prod.mk a ⁻¹' U = {m a - 1} := by
          ext j
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, U, ha, true_and]
          have hpos := hm_pos a
          omega
        rw [hset, Set.indicator_of_mem ha, Pi.one_apply, Measure.count_singleton]
      · have hset : Prod.mk a ⁻¹' U = ∅ := by ext j; simp [U, ha]
        rw [hset, Set.indicator_of_notMem ha, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator_one hE]
  have hIpos : 0 < ∫ a, (m a : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_height hm_meas hm_pos hm_le)
  rw [Measure.real, skyscraperMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply hU_meas, Set.inter_eq_left.mpr hU_sub, hprod,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hIpos.le]
  rfl

private lemma skyscraperMap_iterate_climb {A : Type*} (R : A → A) (m : A → ℕ)
    {a : A} {j t : ℕ} (hjt : j + t < m a) :
    (skyscraperMap R m)^[t] (a, j) = (a, j + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hjt), skyscraperMap_apply,
      show j + t + 1 = j + (t + 1) by omega]
    simp [hjt]

private lemma skyscraperMap_iterate_top {A : Type*} (R : A → A) (m : A → ℕ)
    (hm_pos : ∀ a, 1 ≤ m a) (a : A) :
    (skyscraperMap R m)^[m (R a)] (a, m a - 1) = (R a, m (R a) - 1) := by
  have h1 : (skyscraperMap R m)^[1] (a, m a - 1) = (R a, 0) := by
    rw [Function.iterate_one, skyscraperMap_apply, Nat.sub_add_cancel (hm_pos a)]
    simp
  have hsplit : m (R a) = (m (R a) - 1) + 1 := (Nat.sub_add_cancel (hm_pos (R a))).symm
  conv_lhs => rw [hsplit]
  rw [Function.iterate_add_apply, h1]
  simpa using skyscraperMap_iterate_climb R m (a := R a) (j := 0) (t := m (R a) - 1)
    (by have := hm_pos (R a); omega)

private lemma skyscraperMap_iterate_top_between {A : Type*} (R : A → A) (m : A → ℕ)
    (hm_pos : ∀ a, 1 ≤ m a) (a : A) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < m (R a)) :
    (skyscraperMap R m)^[t] (a, m a - 1) = (R a, t - 1) := by
  have h1 : (skyscraperMap R m)^[1] (a, m a - 1) = (R a, 0) := by
    rw [Function.iterate_one, skyscraperMap_apply, Nat.sub_add_cancel (hm_pos a)]
    simp
  have hsplit : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
  conv_lhs => rw [hsplit]
  rw [Function.iterate_add_apply, h1]
  simpa using skyscraperMap_iterate_climb R m (a := R a) (j := 0) (t := t - 1) (by omega)

private def returnSum {A : Type*} (R : A → A) (m : A → ℕ) (a : A) : ℕ → ℕ
  | 0 => 0
  | k + 1 => returnSum R m a k + m (R^[k + 1] a)

private lemma returnSum_ge {A : Type*} {R : A → A} {m : A → ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (a : A) (k : ℕ) : k ≤ returnSum R m a k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => simp only [returnSum]; have := hm_pos (R^[k + 1] a); omega

private lemma returnSum_le {A : Type*} {R : A → A} {m : A → ℕ} {M : ℕ}
    (hm_le : ∀ a, m a ≤ M) (a : A) (k : ℕ) : returnSum R m a k ≤ k * M := by
  induction k with
  | zero => simp [returnSum]
  | succ k ih => simp only [returnSum, Nat.succ_mul]; have := hm_le (R^[k + 1] a); omega

private lemma skyscraperMap_iterate_returnSum {A : Type*} (R : A → A) (m : A → ℕ)
    (hm_pos : ∀ a, 1 ≤ m a) (a : A) (k : ℕ) :
    (skyscraperMap R m)^[returnSum R m a k] (a, m a - 1) = (R^[k] a, m (R^[k] a) - 1) := by
  induction k with
  | zero => simp [returnSum]
  | succ k ih =>
    rw [returnSum, add_comm, Function.iterate_add_apply, ih, Function.iterate_succ_apply']
    exact skyscraperMap_iterate_top R m hm_pos (R^[k] a)

private lemma skyscraperMap_iterate_between_returnSum {A : Type*} (R : A → A) (m : A → ℕ)
    (hm_pos : ∀ a, 1 ≤ m a) (a : A) (k : ℕ) {t : ℕ}
    (h1 : returnSum R m a k < t) (h2 : t < returnSum R m a (k + 1)) :
    ((skyscraperMap R m)^[t] (a, m a - 1)).2 + 1 <
      m ((skyscraperMap R m)^[t] (a, m a - 1)).1 := by
  set d := t - returnSum R m a k
  have ht : t = d + returnSum R m a k := by omega
  have hd1 : 1 ≤ d := by omega
  have hd2 : d < m (R^[k + 1] a) := by simp only [returnSum] at h2; omega
  rw [ht, Function.iterate_add_apply, skyscraperMap_iterate_returnSum R m hm_pos a k]
  rw [Function.iterate_succ_apply'] at hd2
  rw [skyscraperMap_iterate_top_between R m hm_pos (R^[k] a) hd1 hd2]
  dsimp only; omega

private noncomputable def heightFinMap {A : Type*} (m : A → ℕ) (M : ℕ) (a : A) : Fin (M + 1) :=
  ⟨min (m a) M, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private lemma measurable_heightFinMap {A : Type*} [MeasurableSpace A]
    {m : A → ℕ} (hm : Measurable m) (M : ℕ) : Measurable (heightFinMap m M) := by
  intro s _
  have hpre : heightFinMap m M ⁻¹' s = (fun a ↦ min (m a) M) ⁻¹' (Fin.val '' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_image, heightFinMap]
    exact ⟨fun ha ↦ ⟨⟨min (m a) M, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ha, rfl⟩,
      fun ⟨k, hk, hkeq⟩ ↦ by convert hk using 1; exact Fin.ext hkeq.symm⟩
  rw [hpre]
  exact (hm.min measurable_const) (Set.to_countable _).measurableSet

private lemma heightPart_const {A : Type*} {m : A → ℕ} {M : ℕ} (hm_le : ∀ a, m a ≤ M)
    {P : Finpartition (Set.univ : Set A)} (hP_ref : P ≤ Finpartition.ofFibers (heightFinMap m M))
    {E : Set A} (hE : E ∈ P.parts) {a₁ a₂ : A} (h1 : a₁ ∈ E) (h2 : a₂ ∈ E) :
    m a₁ = m a₂ := by
  obtain ⟨F, hF, hEF⟩ := hP_ref hE
  have hval := congrArg Fin.val (Finpartition.apply_eq_of_mem_ofFibers_parts hF (hEF h1) (hEF h2))
  dsimp only [heightFinMap] at hval
  rwa [Nat.min_eq_left (hm_le a₁), Nat.min_eq_left (hm_le a₂)] at hval

private lemma exists_mem_part {A : Type*} (P : Finpartition (Set.univ : Set A)) (a : A) :
    ∃ E ∈ P.parts, a ∈ E := by
  have hsup : (⋃ E ∈ P.parts, E) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  obtain ⟨E, hE, haE⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ a)
  exact ⟨E, hE, haE⟩

private noncomputable def partIndex {A : Type*} (P : Finpartition (Set.univ : Set A))
    (a : A) : P.parts :=
  ⟨Classical.choose (exists_mem_part P a), (Classical.choose_spec (exists_mem_part P a)).1⟩

private lemma mem_partIndex {A : Type*} (P : Finpartition (Set.univ : Set A)) (a : A) :
    a ∈ (partIndex P a).val :=
  (Classical.choose_spec (exists_mem_part P a)).2

private lemma partIndex_eq_iff {A : Type*} (P : Finpartition (Set.univ : Set A))
    (a : A) (E : P.parts) :
    partIndex P a = E ↔ a ∈ E.val := by
  refine ⟨fun h ↦ h ▸ mem_partIndex P a, fun ha ↦ Subtype.ext ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (P.disjoint (partIndex P a).property E.property hne)
      (mem_partIndex P a) ha

private def skyMapSub {A : Type*} (R : A → A) (m : A → ℕ) (hm_pos : ∀ a, 1 ≤ m a) :
    skyscraperSpace m → skyscraperSpace m :=
  fun p ↦ ⟨skyscraperMap R m p.val, skyscraperMap_mem_skyscraperSpace hm_pos⟩

private lemma skyMapSub_iterate {A : Type*} (R : A → A) (m : A → ℕ) (hm_pos : ∀ a, 1 ≤ m a)
    (t : ℕ) (p : skyscraperSpace m) :
    ((skyMapSub R m hm_pos)^[t] p).val = (skyscraperMap R m)^[t] p.val := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', skyMapSub, ih]

private def topIncl {A : Type*} (m : A → ℕ) (hm_pos : ∀ a, 1 ≤ m a) : A → skyscraperSpace m :=
  fun a ↦ ⟨(a, m a - 1), Nat.sub_lt (hm_pos a) Nat.one_pos⟩

private lemma coe_topIncl {A : Type*} (m : A → ℕ) (hm_pos : ∀ a, 1 ≤ m a) (a : A) :
    (topIncl m hm_pos a).val = (a, m a - 1) := rfl

private lemma eq_topIncl_of_isTop {A : Type*} {m : A → ℕ} {hm_pos : ∀ a, 1 ≤ m a}
    {p : skyscraperSpace m} (h : p.val.2 + 1 = m p.val.1) : p = topIncl m hm_pos p.val.1 :=
  Subtype.ext (Prod.ext rfl (by dsimp only [topIncl]; omega))

private noncomputable def topLabel {A : Type*} (m : A → ℕ)
    (P : Finpartition (Set.univ : Set A)) (p : skyscraperSpace m) : Option P.parts :=
  by classical exact if p.val.2 + 1 = m p.val.1 then some (partIndex P p.val.1) else none

private lemma topLabel_of_isTop {A : Type*} {m : A → ℕ}
    {P : Finpartition (Set.univ : Set A)} {p : skyscraperSpace m}
    (h : p.val.2 + 1 = m p.val.1) : topLabel m P p = some (partIndex P p.val.1) := by
  classical simp [topLabel, h]

private lemma measurableSet_of_mem_topPart {A : Type*} [MeasurableSpace A]
    {m : A → ℕ} (hm_meas : Measurable m) {P : Finpartition (Set.univ : Set A)}
    (hP : ∀ E ∈ P.parts, MeasurableSet E)
    {C : Set (skyscraperSpace m)} (hC : C ∈ (Finpartition.ofFibers (topLabel m P)).parts) :
    MeasurableSet C := by
  classical
  obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
  have htop_meas : MeasurableSet {q : skyscraperSpace m | q.val.2 + 1 = m q.val.1} :=
    measurableSet_eq_fun (measurable_snd_succ.comp measurable_subtypeVal)
      (hm_meas.comp (measurable_fst.comp measurable_subtypeVal))
  by_cases hp : p.val.2 + 1 = m p.val.1
  · have hpre : topLabel m P ⁻¹' {topLabel m P p} =
        {q : skyscraperSpace m | q.val.1 ∈ (partIndex P p.val.1).val ∧
            q.val.2 + 1 = m q.val.1} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, topLabel, hp, ite_true]
      by_cases hq : q.val.2 + 1 = m q.val.1 <;> simp [hq, partIndex_eq_iff]
    rw [hpre]
    exact ((measurable_fst.comp measurable_subtypeVal) (hP _ (partIndex P p.val.1).property)).inter
      htop_meas
  · have hpre : topLabel m P ⁻¹' {topLabel m P p} =
        {q : skyscraperSpace m | ¬(q.val.2 + 1 = m q.val.1)} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, topLabel, hp,
        ite_false]
      by_cases hq : q.val.2 + 1 = m q.val.1 <;> simp [hq]
    rw [hpre]
    exact htop_meas.compl

private lemma topLabel_same_of_mem_preimage_dynRef {A : Type*} {R : A → A} {m : A → ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) {P : Finpartition (Set.univ : Set A)} {r : ℕ}
    {B : Set (skyscraperSpace m)}
    (hB : B ∈ (((Finpartition.ofFibers (topLabel m P)).dynamicalRefinement
      (skyMapSub R m hm_pos) r).preimage (skyMapSub R m hm_pos)).parts)
    {p₁ p₂ : skyscraperSpace m} (h1 : p₁ ∈ B) (h2 : p₂ ∈ B)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ r) :
    topLabel m P ((skyMapSub R m hm_pos)^[t] p₁) =
      topLabel m P ((skyMapSub R m hm_pos)^[t] p₂) := by
  let FS := skyMapSub R m hm_pos
  let Ptop := Finpartition.ofFibers (topLabel m P)
  obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
  have hpart : topLabel m P ⁻¹' {topLabel m P (FS^[t - 1] (FS p₁))} ∈ Ptop.parts :=
    Finpartition.mem_ofFibers_parts.mpr ⟨FS^[t - 1] (FS p₁), rfl⟩
  have hmem2 := same_part_of_mem_dynRef hD h1 h2 (j := t - 1) (by omega) hpart (Set.mem_singleton _)
  have heq : topLabel m P (FS^[t - 1] (FS p₂)) = topLabel m P (FS^[t - 1] (FS p₁)) :=
    Set.mem_singleton_iff.mp hmem2
  have hiter (q : skyscraperSpace m) : FS^[t - 1] (FS q) = FS^[t] q := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel ht1]
  rw [hiter p₁, hiter p₂] at heq
  exact heq.symm

private lemma topLabel_eq_iff_isTop {A : Type*} {m : A → ℕ}
    {P : Finpartition (Set.univ : Set A)} {p₁ p₂ : skyscraperSpace m}
    (hg : topLabel m P p₁ = topLabel m P p₂) :
    (p₁.val.2 + 1 = m p₁.val.1 ↔ p₂.val.2 + 1 = m p₂.val.1) := by
  classical
  by_cases h1 : p₁.val.2 + 1 = m p₁.val.1 <;> by_cases h2 : p₂.val.2 + 1 = m p₂.val.1 <;>
    simp [topLabel, h1, h2] at hg ⊢

private lemma topPart_dichotomy {A : Type*} {R : A → A} {m : A → ℕ} {M : ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (hm_le : ∀ a, m a ≤ M)
    {P : Finpartition (Set.univ : Set A)} (hP_ref : P ≤ Finpartition.ofFibers (heightFinMap m M))
    {r : ℕ} (hrM : M ≤ r) {B : Set (skyscraperSpace m)}
    (hB : B ∈ (((Finpartition.ofFibers (topLabel m P)).dynamicalRefinement
      (skyMapSub R m hm_pos) r).preimage (skyMapSub R m hm_pos)).parts) :
    B ⊆ {p : skyscraperSpace m | p.val.2 + 1 = m p.val.1} ∨
      Disjoint B {p : skyscraperSpace m | p.val.2 + 1 = m p.val.1} := by
  classical
  let FS := skyMapSub R m hm_pos
  let TopS : Set (skyscraperSpace m) := {p | p.val.2 + 1 = m p.val.1}
  by_cases hmeet : (B ∩ TopS).Nonempty
  · left
    obtain ⟨p₁, hp₁B, hp₁Top⟩ := hmeet
    intro p₂ hp₂B
    by_contra hp₂Not
    have hp₁_eq : p₁.val = (p₁.val.1, m p₁.val.1 - 1) := by
      have h1 : p₁.val.2 + 1 = m p₁.val.1 := hp₁Top
      exact Prod.ext rfl (by omega)
    have h2lt : p₂.val.2 < m p₂.val.1 := p₂.property
    have h2ne : p₂.val.2 + 1 ≠ m p₂.val.1 := hp₂Not
    set d₂ := m p₂.val.1 - 1 - p₂.val.2
    have hd₂_pos : 1 ≤ d₂ := by omega
    have hd₂_r : d₂ ≤ r := (le_trans (by omega) (hm_le p₂.val.1)).trans hrM
    have hF2_d₂ : (FS^[d₂] p₂).val = (p₂.val.1, m p₂.val.1 - 1) := by
      rw [skyMapSub_iterate,
        show (skyscraperMap R m)^[d₂] p₂.val =
            (skyscraperMap R m)^[d₂] (p₂.val.1, p₂.val.2) from rfl,
        skyscraperMap_iterate_climb R m (by omega)]
      exact Prod.ext rfl (by omega)
    have hF2_isTop : (FS^[d₂] p₂).val.2 + 1 = m (FS^[d₂] p₂).val.1 := by
      rw [hF2_d₂]; exact Nat.sub_add_cancel (hm_pos p₂.val.1)
    have hF2_lt (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < d₂) :
        (FS^[t] p₂).val.2 + 1 < m (FS^[t] p₂).val.1 := by
      rw [skyMapSub_iterate,
        show (skyscraperMap R m)^[t] p₂.val = (skyscraperMap R m)^[t] (p₂.val.1, p₂.val.2) from rfl,
        skyscraperMap_iterate_climb R m (by omega)]
      dsimp only; omega
    set d₁ := m (R p₁.val.1)
    have hd₁_pos : 1 ≤ d₁ := hm_pos (R p₁.val.1)
    have hd₁_r : d₁ ≤ r := (hm_le (R p₁.val.1)).trans hrM
    have hF1_d₁ : (FS^[d₁] p₁).val = (R p₁.val.1, m (R p₁.val.1) - 1) := by
      rw [skyMapSub_iterate, hp₁_eq]; exact skyscraperMap_iterate_top R m hm_pos p₁.val.1
    have hF1_isTop : (FS^[d₁] p₁).val.2 + 1 = m (FS^[d₁] p₁).val.1 := by
      rw [hF1_d₁]; exact Nat.sub_add_cancel (hm_pos (R p₁.val.1))
    have hF1_lt (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < d₁) :
        (FS^[t] p₁).val.2 + 1 < m (FS^[t] p₁).val.1 := by
      rw [skyMapSub_iterate, hp₁_eq, skyscraperMap_iterate_top_between R m hm_pos p₁.val.1 ht1 ht2]
      dsimp only; omega
    have hd_eq : d₁ = d₂ := by
      rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
      · exfalso
        have h2t := (topLabel_eq_iff_isTop
          (topLabel_same_of_mem_preimage_dynRef hm_pos hB hp₁B hp₂B hd₁_pos hd₁_r)).mp hF1_isTop
        exact (hF2_lt d₁ hd₁_pos hlt).ne h2t
      · exact heq
      · exfalso
        have h1t := (topLabel_eq_iff_isTop
          (topLabel_same_of_mem_preimage_dynRef hm_pos hB hp₁B hp₂B hd₂_pos hd₂_r)).mpr hF2_isTop
        exact (hF1_lt d₂ hd₂_pos hgt).ne h1t
    have hg_d := topLabel_same_of_mem_preimage_dynRef hm_pos hB hp₁B hp₂B hd₂_pos hd₂_r
    have hF1_d₂_top : (FS^[d₂] p₁).val.2 + 1 = m (FS^[d₂] p₁).val.1 := hd_eq ▸ hF1_isTop
    rw [topLabel_of_isTop hF1_d₂_top, topLabel_of_isTop hF2_isTop] at hg_d
    have hidx_eq : partIndex P (FS^[d₂] p₁).val.1 = partIndex P (FS^[d₂] p₂).val.1 :=
      Option.some.inj hg_d
    have hm_eq : m (FS^[d₂] p₁).val.1 = m (FS^[d₂] p₂).val.1 :=
      heightPart_const hm_le hP_ref (partIndex P (FS^[d₂] p₁).val.1).property
        (mem_partIndex P _) (hidx_eq ▸ mem_partIndex P _)
    have h1val : (FS^[d₂] p₁).val.1 = R p₁.val.1 := by rw [← hd_eq, hF1_d₁]
    have h2val : (FS^[d₂] p₂).val.1 = p₂.val.1 := by rw [hF2_d₂]
    rw [h1val, h2val] at hm_eq
    omega
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeet)

private lemma topPart_condEntropy_eq {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {R : A → A} (hR : MeasurePreserving R ν ν)
    {m : A → ℕ} (hm_meas : Measurable m) {M : ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (hm_le : ∀ a, m a ≤ M)
    {P : Finpartition (Set.univ : Set A)} (hP : ∀ E ∈ P.parts, MeasurableSet E)
    (hP_ref : P ≤ Finpartition.ofFibers (heightFinMap m M))
    {r : ℕ} (hrM : M ≤ r) :
    let μS : Measure (skyscraperSpace m) := (skyscraperMeasure ν m).comap Subtype.val
    let FS := skyMapSub R m hm_pos
    let Ptop := Finpartition.ofFibers (topLabel m P)
    condPartitionEntropy μS Ptop ((Ptop.dynamicalRefinement FS r).preimage FS) =
      (∫ a, (m a : ℝ) ∂ν)⁻¹ * condPartitionEntropy ν P
        (((Ptop.dynamicalRefinement FS r).preimage FS).preimage (topIncl m hm_pos)) := by
  classical
  intro μS FS Ptop
  let ι := topIncl m hm_pos
  let TopS : Set (skyscraperSpace m) := {p | p.val.2 + 1 = m p.val.1}
  let c : ℝ := (∫ a, (m a : ℝ) ∂ν)⁻¹
  have hval_emb : MeasurableEmbedding (Subtype.val : skyscraperSpace m → A × ℕ) :=
    MeasurableEmbedding.subtypeVal (measurableSet_skyscraperSpace hm_meas)
  have hFS_meas : Measurable FS :=
    ((measurable_skyscraperMap hR.measurable hm_meas).comp measurable_subtypeVal).subtype_mk
  have hι_meas : Measurable ι :=
    (measurable_id.prodMk (hm_meas.sub measurable_const)).subtype_mk
  have hPtop_meas : ∀ C ∈ Ptop.parts, MeasurableSet C :=
    fun _ ↦ measurableSet_of_mem_topPart hm_meas hP
  have hμ_prob : IsProbabilityMeasure (skyscraperMeasure ν m) :=
    isProbabilityMeasure_skyscraperMeasure hm_meas hm_pos hm_le
  have hμS_fin : IsFiniteMeasure μS := by
    constructor
    rw [hval_emb.comap_apply, Set.image_univ, Subtype.range_coe]
    exact measure_lt_top _ _
  have hμS_top {U : Set (skyscraperSpace m)} (hU : MeasurableSet U) (hU_top : U ⊆ TopS) :
      μS.real U = c * ν.real (ι ⁻¹' U) := by
    have himg : Subtype.val '' U = {p : A × ℕ | p.1 ∈ ι ⁻¹' U ∧ p.2 + 1 = m p.1} := by
      ext ⟨a, j⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨q, hqU, hqeq⟩
        have hqtop : q.val.2 + 1 = m q.val.1 := hU_top hqU
        have hqa : q.val.1 = a := congrArg Prod.fst hqeq
        have hqj : q.val.2 = j := congrArg Prod.snd hqeq
        have hj : j + 1 = m a := by rw [← hqj, ← hqa]; exact hqtop
        have hqι : q = ι a := Subtype.ext (by
          rw [hqeq]; exact Prod.ext rfl (by dsimp only [ι, topIncl]; omega))
        exact ⟨hqι ▸ hqU, hj⟩
      · rintro ⟨haU, hj⟩
        refine ⟨ι a, haU, Prod.ext rfl ?_⟩
        dsimp only [ι, topIncl]; omega
    rw [Measure.real, hval_emb.comap_apply, himg]
    exact skyscraperMeasure_liftTop_real hm_meas hm_pos hm_le (hι_meas hU)
  set Gr := (Ptop.dynamicalRefinement FS r).preimage FS
  have hGr_meas : ∀ B ∈ Gr.parts, MeasurableSet B := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage
      (fun _ ↦ Ptop.measurableSet_of_mem_dynamicalRefinement hPtop_meas hFS_meas r) hFS_meas
  have hGrι_meas : ∀ D ∈ (Gr.preimage ι).parts, MeasurableSet D := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage hGr_meas hι_meas
  rw [condPartitionEntropy_eq_sum_fiber_sky hPtop_meas hGr_meas,
    condPartitionEntropy_eq_sum_fiber_sky hP hGrι_meas, Finset.mul_sum]
  let GrTop := Gr.parts.filter fun B ↦ B ⊆ TopS
  have hsplit_sum :
      ∑ B ∈ Gr.parts, μS.real B *
        ∑ C ∈ Ptop.parts, Real.negMulLog (μS.real (C ∩ B) / μS.real B) =
      ∑ B ∈ GrTop, μS.real B *
        ∑ C ∈ Ptop.parts, Real.negMulLog (μS.real (C ∩ B) / μS.real B) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun B hB hBnot ↦ ?_
    have hdisjB : Disjoint B TopS := (topPart_dichotomy hm_pos hm_le hP_ref hrM hB).resolve_left
      fun hsub ↦ hBnot (Finset.mem_filter.mpr ⟨hB, hsub⟩)
    by_cases hB0 : μS.real B = 0
    · simp [hB0]
    · suffices h0 : ∑ C ∈ Ptop.parts, Real.negMulLog (μS.real (C ∩ B) / μS.real B) = 0 by
        rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun C hC ↦ ?_
      obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
      by_cases hp : p.val.2 + 1 = m p.val.1
      · have hempty : topLabel m P ⁻¹' {topLabel m P p} ∩ B = ∅ := by
          ext q
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hq hqB
          have hqnot : ¬(q.val.2 + 1 = m q.val.1) := Set.disjoint_left.mp hdisjB hqB
          exact hqnot ((topLabel_eq_iff_isTop hq).mpr hp)
        rw [hempty, measureReal_empty, zero_div, Real.negMulLog_zero]
      · have hBsub : B ⊆ topLabel m P ⁻¹' {topLabel m P p} := fun q hqB ↦ by
          have hqnot : ¬(q.val.2 + 1 = m q.val.1) := Set.disjoint_left.mp hdisjB hqB
          simp [topLabel, hp, hqnot]
        rw [Set.inter_eq_right.mpr hBsub, div_self hB0, Real.negMulLog_one]
  rw [hsplit_sum]
  have hc_pos : 0 < c := inv_pos.mpr
    (lt_of_lt_of_le zero_lt_one (one_le_integral_height hm_meas hm_pos hm_le))
  refine Finset.sum_bij (fun B _ ↦ ι ⁻¹' B) ?_ ?_ ?_ ?_
  · intro B hB
    have hB' := Finset.mem_filter.mp hB
    obtain ⟨p, hpB⟩ := Set.ne_empty_iff_nonempty.mp (Gr.ne_bot hB'.1)
    have hpTop : p.val.2 + 1 = m p.val.1 := hB'.2 hpB
    have hpι : p = ι p.val.1 := eq_topIncl_of_isTop hpTop
    exact Finpartition.mem_parts_preimage_iff.mpr
      ⟨Set.ne_empty_iff_nonempty.mpr ⟨p.val.1, hpι ▸ hpB⟩, B, hB'.1, rfl⟩
  · intro B₁ hB₁ B₂ hB₂ hEq
    have h1 := Finset.mem_filter.mp hB₁
    have h2 := Finset.mem_filter.mp hB₂
    ext p
    constructor
    · intro hp
      have hpTop : p.val.2 + 1 = m p.val.1 := h1.2 hp
      have hpι : p = ι p.val.1 := eq_topIncl_of_isTop hpTop
      have hmem : p.val.1 ∈ ι ⁻¹' B₁ := hpι ▸ hp
      rw [hEq] at hmem; exact hpι.symm ▸ hmem
    · intro hp
      have hpTop : p.val.2 + 1 = m p.val.1 := h2.2 hp
      have hpι : p = ι p.val.1 := eq_topIncl_of_isTop hpTop
      have hmem : p.val.1 ∈ ι ⁻¹' B₂ := hpι ▸ hp
      rw [← hEq] at hmem; exact hpι.symm ▸ hmem
  · intro D hD
    obtain ⟨hDne, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
    obtain ⟨a, haB⟩ := Set.ne_empty_iff_nonempty.mp hDne
    have hBsub : B ⊆ TopS := (topPart_dichotomy hm_pos hm_le hP_ref hrM hB).resolve_right
      fun hdisj ↦ Set.disjoint_left.mp hdisj haB (Nat.sub_add_cancel (hm_pos a))
    exact ⟨B, Finset.mem_filter.mpr ⟨hB, hBsub⟩, rfl⟩
  · intro B hB
    have hB' := Finset.mem_filter.mp hB
    rw [hμS_top (hGr_meas B hB'.1) hB'.2, mul_assoc]
    congr 1
    by_cases hν0 : ν.real (ι ⁻¹' B) = 0
    · simp [hν0]
    · congr 1
      let PtopTop := Ptop.parts.filter fun C ↦ C ⊆ TopS
      have hPtop_sum :
          ∑ C ∈ Ptop.parts, Real.negMulLog (μS.real (C ∩ B) / (c * ν.real (ι ⁻¹' B))) =
          ∑ C ∈ PtopTop, Real.negMulLog (μS.real (C ∩ B) / (c * ν.real (ι ⁻¹' B))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun C hC hCnot ↦ ?_
        obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
        have hpnot : ¬(p.val.2 + 1 = m p.val.1) := by
          intro hp
          refine hCnot (Finset.mem_filter.mpr ⟨hC, fun q hq ↦ ?_⟩)
          exact (topLabel_eq_iff_isTop hq).mpr hp
        have hempty : topLabel m P ⁻¹' {topLabel m P p} ∩ B = ∅ := by
          ext q
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hq hqB
          have hqtop : q.val.2 + 1 = m q.val.1 := hB'.2 hqB
          exact hpnot ((topLabel_eq_iff_isTop hq).mp hqtop)
        rw [hempty, measureReal_empty, zero_div, Real.negMulLog_zero]
      rw [hPtop_sum]
      refine Finset.sum_bij (fun C _ ↦ ι ⁻¹' C) ?_ ?_ ?_ ?_
      · intro C hC
        have hC' := Finset.mem_filter.mp hC
        obtain ⟨q, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC'.1
        have hqtop : q.val.2 + 1 = m q.val.1 := hC'.2 (Set.mem_singleton _)
        have hEq : ι ⁻¹' (topLabel m P ⁻¹' {topLabel m P q}) = (partIndex P q.val.1).val := by
          ext a
          simp only [Set.mem_preimage, Set.mem_singleton_iff, topLabel, hqtop, ite_true, ι,
            topIncl, Nat.sub_add_cancel (hm_pos a), Option.some.injEq, partIndex_eq_iff]
        rw [hEq]; exact (partIndex P q.val.1).property
      · intro C₁ hC₁ C₂ hC₂ hEq
        have h1 := Finset.mem_filter.mp hC₁
        have h2 := Finset.mem_filter.mp hC₂
        ext p
        constructor
        · intro hp
          have hpTop : p.val.2 + 1 = m p.val.1 := h1.2 hp
          have hpι : p = ι p.val.1 := eq_topIncl_of_isTop hpTop
          have hmem : p.val.1 ∈ ι ⁻¹' C₁ := hpι ▸ hp
          rw [hEq] at hmem; exact hpι.symm ▸ hmem
        · intro hp
          have hpTop : p.val.2 + 1 = m p.val.1 := h2.2 hp
          have hpι : p = ι p.val.1 := eq_topIncl_of_isTop hpTop
          have hmem : p.val.1 ∈ ι ⁻¹' C₂ := hpι ▸ hp
          rw [← hEq] at hmem; exact hpι.symm ▸ hmem
      · intro E hE
        obtain ⟨a, haE⟩ := Set.ne_empty_iff_nonempty.mp (P.ne_bot hE)
        let C := topLabel m P ⁻¹' {topLabel m P (ι a)}
        have hC_mem : C ∈ Ptop.parts := Finpartition.mem_ofFibers_parts.mpr ⟨ι a, rfl⟩
        have hC_sub : C ⊆ TopS := fun q hq ↦
          (topLabel_eq_iff_isTop hq).mpr (Nat.sub_add_cancel (hm_pos a))
        refine ⟨C, Finset.mem_filter.mpr ⟨hC_mem, hC_sub⟩, ?_⟩
        ext b
        simp only [C, Set.mem_preimage, Set.mem_singleton_iff, topLabel, ι, topIncl,
          Nat.sub_add_cancel (hm_pos a), Nat.sub_add_cancel (hm_pos b), ite_true,
          Option.some.injEq, partIndex_eq_iff, (partIndex_eq_iff P a ⟨E, hE⟩).mpr haE]
      · intro C hC
        have hC' := Finset.mem_filter.mp hC
        have hCB_real : μS.real (C ∩ B) = c * ν.real ((ι ⁻¹' C) ∩ (ι ⁻¹' B)) :=
          hμS_top ((hPtop_meas C hC'.1).inter (hGr_meas B hB'.1))
            (Set.inter_subset_right.trans hB'.2)
        rw [hCB_real, mul_div_mul_left _ _ hc_pos.ne']

private lemma topPart_low_part {A : Type*} {R : A → A} {m : A → ℕ} {M : ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (hm_le : ∀ a, m a ≤ M)
    {P : Finpartition (Set.univ : Set A)} (hP_ref : P ≤ Finpartition.ofFibers (heightFinMap m M))
    (r : ℕ) :
    (P.dynamicalRefinement R r).preimage R ≤
      (((Finpartition.ofFibers (topLabel m P)).dynamicalRefinement
        (skyMapSub R m hm_pos) r).preimage (skyMapSub R m hm_pos)).preimage
        (topIncl m hm_pos) := by
  classical
  let FS := skyMapSub R m hm_pos
  let ι := topIncl m hm_pos
  let Ptop := Finpartition.ofFibers (topLabel m P)
  refine finpartition_le_of_same_part fun D hD a₁ ha₁ a₂ ha₂ B hB ha₁B ↦ ?_
  obtain ⟨_, B₀, hB₀, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
  obtain ⟨_, U, hU, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB₀
  have hsame_R (k : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ r) :
      partIndex P (R^[k] a₁) = partIndex P (R^[k] a₂) := by
    obtain ⟨_, V, hV, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
    have hmem2 := same_part_of_mem_dynRef hV ha₁ ha₂ (j := k - 1) (by omega)
      (partIndex P (R^[k] a₁)).property (by
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
        exact mem_partIndex P _)
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1] at hmem2
    exact ((partIndex_eq_iff P (R^[k] a₂) (partIndex P (R^[k] a₁))).mpr hmem2).symm
  have hret_eq (k : ℕ) (hkr : k ≤ r) : returnSum R m a₁ k = returnSum R m a₂ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [returnSum]
      rw [ih (Nat.le_of_succ_le hkr)]
      congr 1
      exact heightPart_const hm_le hP_ref (partIndex P (R^[k + 1] a₁)).property
        (mem_partIndex P _) (hsame_R (k + 1) (Nat.succ_pos k) hkr ▸ mem_partIndex P _)
  have hg_same (t : ℕ) (ht1 : 1 ≤ t) (htr : t ≤ r) :
      topLabel m P (FS^[t] (ι a₁)) = topLabel m P (FS^[t] (ι a₂)) := by
    have hexk : ∃ k ≤ r, t ≤ returnSum R m a₁ k :=
      ⟨r, le_rfl, htr.trans (returnSum_ge hm_pos a₁ r)⟩
    let k := Nat.find hexk
    have hk_spec : k ≤ r ∧ t ≤ returnSum R m a₁ k := Nat.find_spec hexk
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hle0 := hk_spec.2
      rw [hk0, returnSum] at hle0; omega
    have hk_prev : returnSum R m a₁ (k - 1) < t := by
      by_contra hle
      exact Nat.find_min hexk (show k - 1 < k by omega) ⟨by omega, by omega⟩
    have hkm1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
    rcases lt_or_eq_of_le hk_spec.2 with hlt | heq
    · have h1not : ¬((FS^[t] (ι a₁)).val.2 + 1 = m (FS^[t] (ι a₁)).val.1) := by
        rw [skyMapSub_iterate, coe_topIncl]
        exact (skyscraperMap_iterate_between_returnSum R m hm_pos a₁ (k - 1) hk_prev
          (hkm1.symm ▸ hlt)).ne
      have h2not : ¬((FS^[t] (ι a₂)).val.2 + 1 = m (FS^[t] (ι a₂)).val.1) := by
        rw [skyMapSub_iterate, coe_topIncl]
        have h1' : returnSum R m a₂ (k - 1) < t := hret_eq (k - 1) (by omega) ▸ hk_prev
        have h2' : t < returnSum R m a₂ (k - 1 + 1) := by
          rw [hkm1, ← hret_eq k hk_spec.1]; exact hlt
        exact (skyscraperMap_iterate_between_returnSum R m hm_pos a₂ (k - 1) h1' h2').ne
      simp [topLabel, h1not, h2not]
    · have hF1 : (FS^[t] (ι a₁)).val = (R^[k] a₁, m (R^[k] a₁) - 1) := by
        rw [skyMapSub_iterate, coe_topIncl, heq]
        exact skyscraperMap_iterate_returnSum R m hm_pos a₁ k
      have hF2 : (FS^[t] (ι a₂)).val = (R^[k] a₂, m (R^[k] a₂) - 1) := by
        rw [skyMapSub_iterate, coe_topIncl, heq, hret_eq k hk_spec.1]
        exact skyscraperMap_iterate_returnSum R m hm_pos a₂ k
      have h1top : (FS^[t] (ι a₁)).val.2 + 1 = m (FS^[t] (ι a₁)).val.1 := by
        rw [hF1]; exact Nat.sub_add_cancel (hm_pos _)
      have h2top : (FS^[t] (ι a₂)).val.2 + 1 = m (FS^[t] (ι a₂)).val.1 := by
        rw [hF2]; exact Nat.sub_add_cancel (hm_pos _)
      rw [topLabel_of_isTop h1top, topLabel_of_isTop h2top, hF1, hF2]
      exact congrArg some (hsame_R k hk_pos hk_spec.1)
  refine same_dynRef_of_forall_preimage Ptop FS r (FS (ι a₁)) (FS (ι a₂))
    (fun j hj W hW h1W ↦ ?_) U hU ha₁B
  obtain ⟨_, C, hC, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hW
  obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
  change topLabel m P (FS^[j] (FS (ι a₂))) = topLabel m P p
  have h1' : topLabel m P (FS^[j] (FS (ι a₁))) = topLabel m P p := h1W
  rw [← Function.iterate_succ_apply] at h1' ⊢
  rw [← h1']
  exact (hg_same (j + 1) (Nat.succ_pos j) (Nat.succ_le_of_lt hj)).symm

private lemma topPart_hi_part {A : Type*} {R : A → A} {m : A → ℕ} {M : ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (hm_le : ∀ a, m a ≤ M)
    (P : Finpartition (Set.univ : Set A)) {q r : ℕ} (hqr : q * M ≤ r) :
    (((Finpartition.ofFibers (topLabel m P)).dynamicalRefinement
      (skyMapSub R m hm_pos) r).preimage (skyMapSub R m hm_pos)).preimage
      (topIncl m hm_pos) ≤ (P.dynamicalRefinement R q).preimage R := by
  classical
  let FS := skyMapSub R m hm_pos
  let ι := topIncl m hm_pos
  refine finpartition_le_of_same_part fun D hD a₁ ha₁ a₂ ha₂ B hB ha₁B ↦ ?_
  obtain ⟨_, B₀, hB₀, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
  have hret_and_idx : ∀ k ≤ q,
      returnSum R m a₁ k = returnSum R m a₂ k ∧
        (1 ≤ k → partIndex P (R^[k] a₁) = partIndex P (R^[k] a₂)) := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, fun h ↦ absurd h (by omega)⟩
    | succ k ih =>
      have hk_prev := ih (Nat.le_of_succ_le hk)
      have hS1_le : returnSum R m a₁ (k + 1) ≤ r :=
        (returnSum_le hm_le a₁ (k + 1)).trans ((Nat.mul_le_mul_right M hk).trans hqr)
      have hS2_le : returnSum R m a₂ (k + 1) ≤ r :=
        (returnSum_le hm_le a₂ (k + 1)).trans ((Nat.mul_le_mul_right M hk).trans hqr)
      have h1_top : (FS^[returnSum R m a₁ (k + 1)] (ι a₁)).val.2 + 1 =
          m (FS^[returnSum R m a₁ (k + 1)] (ι a₁)).val.1 := by
        rw [skyMapSub_iterate, coe_topIncl, skyscraperMap_iterate_returnSum R m hm_pos a₁ (k + 1)]
        exact Nat.sub_add_cancel (hm_pos _)
      have h2_top : (FS^[returnSum R m a₂ (k + 1)] (ι a₂)).val.2 + 1 =
          m (FS^[returnSum R m a₂ (k + 1)] (ι a₂)).val.1 := by
        rw [skyMapSub_iterate, coe_topIncl, skyscraperMap_iterate_returnSum R m hm_pos a₂ (k + 1)]
        exact Nat.sub_add_cancel (hm_pos _)
      have hS_eq : returnSum R m a₁ (k + 1) = returnSum R m a₂ (k + 1) := by
        rcases lt_trichotomy (returnSum R m a₁ (k + 1)) (returnSum R m a₂ (k + 1)) with
          hlt | heq | hgt
        · exfalso
          have h1_pos : 1 ≤ returnSum R m a₁ (k + 1) :=
            le_trans (Nat.succ_pos k) (returnSum_ge hm_pos a₁ (k + 1))
          have h2t := (topLabel_eq_iff_isTop
            (topLabel_same_of_mem_preimage_dynRef hm_pos hB₀ ha₁ ha₂ h1_pos hS1_le)).mp h1_top
          have hprev_lt : returnSum R m a₂ k < returnSum R m a₁ (k + 1) := by
            rw [← hk_prev.1, returnSum]; have := hm_pos (R^[k + 1] a₁); omega
          rw [skyMapSub_iterate, coe_topIncl] at h2t
          exact (skyscraperMap_iterate_between_returnSum R m hm_pos a₂ k hprev_lt hlt).ne h2t
        · exact heq
        · exfalso
          have h2_pos : 1 ≤ returnSum R m a₂ (k + 1) :=
            le_trans (Nat.succ_pos k) (returnSum_ge hm_pos a₂ (k + 1))
          have h1t := (topLabel_eq_iff_isTop
            (topLabel_same_of_mem_preimage_dynRef hm_pos hB₀ ha₁ ha₂ h2_pos hS2_le)).mpr h2_top
          have hprev_lt : returnSum R m a₁ k < returnSum R m a₂ (k + 1) := by
            rw [hk_prev.1, returnSum]; have := hm_pos (R^[k + 1] a₂); omega
          rw [skyMapSub_iterate, coe_topIncl] at h1t
          exact (skyscraperMap_iterate_between_returnSum R m hm_pos a₁ k hprev_lt hgt).ne h1t
      refine ⟨hS_eq, fun _ ↦ ?_⟩
      have h1_pos : 1 ≤ returnSum R m a₁ (k + 1) :=
        le_trans (Nat.succ_pos k) (returnSum_ge hm_pos a₁ (k + 1))
      have hg := topLabel_same_of_mem_preimage_dynRef hm_pos hB₀ ha₁ ha₂ h1_pos hS1_le
      have hF1 : (FS^[returnSum R m a₁ (k + 1)] (ι a₁)).val =
          (R^[k + 1] a₁, m (R^[k + 1] a₁) - 1) := by
        rw [skyMapSub_iterate, coe_topIncl]
        exact skyscraperMap_iterate_returnSum R m hm_pos a₁ (k + 1)
      have hF2 : (FS^[returnSum R m a₁ (k + 1)] (ι a₂)).val =
          (R^[k + 1] a₂, m (R^[k + 1] a₂) - 1) := by
        rw [skyMapSub_iterate, coe_topIncl, hS_eq]
        exact skyscraperMap_iterate_returnSum R m hm_pos a₂ (k + 1)
      have h2t' : (FS^[returnSum R m a₁ (k + 1)] (ι a₂)).val.2 + 1 =
          m (FS^[returnSum R m a₁ (k + 1)] (ι a₂)).val.1 := hS_eq.symm ▸ h2_top
      rw [topLabel_of_isTop h1_top, topLabel_of_isTop h2t', hF1, hF2] at hg
      exact Option.some.inj hg
  obtain ⟨_, U, hU, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
  refine same_dynRef_of_forall_preimage P R q (R a₁) (R a₂) (fun j hj W hW hxW ↦ ?_) U hU ha₁B
  obtain ⟨_, E, hE, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hW
  have hidx := (hret_and_idx (j + 1) (Nat.succ_le_of_lt hj)).2 (Nat.succ_pos j)
  change R^[j] (R a₂) ∈ E
  have hx' : R^[j + 1] a₁ ∈ E := by rwa [Function.iterate_succ_apply]
  rw [← Function.iterate_succ_apply]
  exact (partIndex_eq_iff P (R^[j + 1] a₂) ⟨E, hE⟩).mp
    (hidx.symm.trans ((partIndex_eq_iff P (R^[j + 1] a₁) ⟨E, hE⟩).mpr hx'))

private lemma dynamicalPartitionEntropy_topPart_eq {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {R : A → A} (hR : MeasurePreserving R ν ν)
    {m : A → ℕ} (hm_meas : Measurable m) {M : ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (hm_le : ∀ a, m a ≤ M)
    {P : Finpartition (Set.univ : Set A)} (hP : ∀ E ∈ P.parts, MeasurableSet E)
    (hP_ref : P ≤ Finpartition.ofFibers (heightFinMap m M))
    (hμS_prob : IsProbabilityMeasure ((skyscraperMeasure ν m).comap
      (Subtype.val : skyscraperSpace m → A × ℕ)))
    (hFS_mp : MeasurePreserving (skyMapSub R m hm_pos)
      ((skyscraperMeasure ν m).comap Subtype.val)
      ((skyscraperMeasure ν m).comap Subtype.val)) :
    dynamicalPartitionEntropy (skyMapSub R m hm_pos)
        ((skyscraperMeasure ν m).comap Subtype.val)
        (Finpartition.ofFibers (topLabel m P)) =
      (∫ a, (m a : ℝ) ∂ν)⁻¹ * dynamicalPartitionEntropy R ν P := by
  let μS := (skyscraperMeasure ν m).comap (Subtype.val : skyscraperSpace m → A × ℕ)
  let FS := skyMapSub R m hm_pos
  let ι := topIncl m hm_pos
  let Ptop := Finpartition.ofFibers (topLabel m P)
  let c : ℝ := (∫ a, (m a : ℝ) ∂ν)⁻¹
  have hPtop_meas : ∀ C ∈ Ptop.parts, MeasurableSet C :=
    fun _ ↦ measurableSet_of_mem_topPart hm_meas hP
  have hι_meas : Measurable ι :=
    (measurable_id.prodMk (hm_meas.sub measurable_const)).subtype_mk
  have hM_pos : 1 ≤ M := by
    obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure ν
    exact (hm_pos a₀).trans (hm_le a₀)
  have hmulM_tend : Tendsto (fun q : ℕ ↦ q * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun q hq ↦ le_trans hq (Nat.le_mul_of_pos_right q hM_pos)⟩
  have hlim_mid :=
    (tendsto_condPartitionEntropy_dynamicalRefinement hFS_mp hPtop_meas).comp hmulM_tend
  have hlim_low :=
    ((tendsto_condPartitionEntropy_dynamicalRefinement hR hP).comp hmulM_tend).const_mul c
  have hlim_hi := (tendsto_condPartitionEntropy_dynamicalRefinement hR hP).const_mul c
  have hc_nn : 0 ≤ c := inv_nonneg.mpr
    (le_trans zero_le_one (one_le_integral_height hm_meas hm_pos hm_le))
  have hlow_ev : ∀ᶠ q : ℕ in atTop,
      c * condPartitionEntropy ν P ((P.dynamicalRefinement R (q * M)).preimage R) ≤
        condPartitionEntropy μS Ptop ((Ptop.dynamicalRefinement FS (q * M)).preimage FS) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
    have hqM : M ≤ q * M := by simpa using Nat.mul_le_mul_right M hq
    rw [topPart_condEntropy_eq hR hm_meas hm_pos hm_le hP hP_ref hqM]
    refine mul_le_mul_of_nonneg_left ?_ hc_nn
    exact condPartitionEntropy_mono_right hP
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage
        (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hR.measurable (q * M))
        hR.measurable)
      (topPart_low_part hm_pos hm_le hP_ref (q * M))
  have hhi_ev : ∀ᶠ q : ℕ in atTop,
      condPartitionEntropy μS Ptop ((Ptop.dynamicalRefinement FS (q * M)).preimage FS) ≤
        c * condPartitionEntropy ν P ((P.dynamicalRefinement R q).preimage R) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
    have hqM : M ≤ q * M := by simpa using Nat.mul_le_mul_right M hq
    rw [topPart_condEntropy_eq hR hm_meas hm_pos hm_le hP hP_ref hqM]
    refine mul_le_mul_of_nonneg_left ?_ hc_nn
    exact condPartitionEntropy_mono_right hP
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage
          (fun _ ↦ Ptop.measurableSet_of_mem_dynamicalRefinement hPtop_meas hFS_mp.measurable
            (q * M)) hFS_mp.measurable) hι_meas)
      (topPart_hi_part hm_pos hm_le P le_rfl)
  exact le_antisymm (le_of_tendsto_of_tendsto hlim_mid hlim_hi hhi_ev)
    (le_of_tendsto_of_tendsto hlim_low hlim_mid hlow_ev)

private lemma kolmogorovSinaiEntropy_restrict_subtype_sky {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (hS : MeasurableSet S) (hSc : μ Sᶜ = 0)
    {T : X → X} (hT : MeasurePreserving T μ μ) (hTS : ∀ x ∈ S, T x ∈ S) :
    kolmogorovSinaiEntropy (fun p : S ↦ (⟨T p.val, hTS p.val p.property⟩ : S))
      (μ.comap Subtype.val) = kolmogorovSinaiEntropy T μ := by
  classical
  let μS : Measure S := μ.comap Subtype.val
  let TS : S → S := fun p ↦ ⟨T p.val, hTS p.val p.property⟩
  have hval : MeasurableEmbedding (Subtype.val : S → X) := MeasurableEmbedding.subtypeVal hS
  have hmap : μS.map Subtype.val = μ := by
    rw [hval.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hSc)]
  have hmp_val : MeasurePreserving (Subtype.val : S → X) μS μ := ⟨measurable_subtypeVal, hmap⟩
  have hsemi : Function.Semiconj (Subtype.val : S → X) TS T := fun _ ↦ rfl
  refine le_antisymm ?_ (hT.kolmogorovSinaiEntropy_le_of_semiconj hmp_val hsemi)
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun Q hQ ↦ ?_
  let g : X → Option Q.parts := fun x ↦ if hx : x ∈ S then some (partIndex Q ⟨x, hx⟩) else none
  let P : Finpartition (Set.univ : Set X) := Finpartition.ofFibers g
  have hP_meas : ∀ A ∈ P.parts, MeasurableSet A := by
    intro A hA
    obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
    by_cases hx : x ∈ S
    · have hEq : g ⁻¹' {g x} = Subtype.val '' (partIndex Q ⟨x, hx⟩).val := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, g, hx, dite_true]
        constructor
        · intro hy
          by_cases hyS : y ∈ S
          · simp only [hyS, dite_true, Option.some.injEq] at hy
            exact ⟨⟨y, hyS⟩, (partIndex_eq_iff Q ⟨y, hyS⟩ _).mp hy, rfl⟩
          · simp [hyS] at hy
        · rintro ⟨q, hq, rfl⟩
          simp only [q.property, dite_true, Option.some.injEq]
          exact (partIndex_eq_iff Q q _).mpr hq
      rw [hEq]
      exact hval.measurableSet_image.mpr (hQ _ (partIndex Q ⟨x, hx⟩).property)
    · have hEq : g ⁻¹' {g x} = Sᶜ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, g, hx, dite_false]
        by_cases hyS : y ∈ S <;> simp [hyS]
      rw [hEq]
      exact hS.compl
  have hpre : P.preimage Subtype.val = Q := by
    ext B
    rw [Finpartition.mem_parts_preimage_iff]
    constructor
    · rintro ⟨hBne, A, hA, rfl⟩
      obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
      by_cases hx : x ∈ S
      · have hEq : Subtype.val ⁻¹' (g ⁻¹' {g x}) = (partIndex Q ⟨x, hx⟩).val := by
          ext q
          simp only [Set.mem_preimage, Set.mem_singleton_iff, g, hx, q.property, dite_true,
            Option.some.injEq, partIndex_eq_iff]
        rw [hEq]
        exact (partIndex Q ⟨x, hx⟩).property
      · exfalso
        apply hBne
        ext q
        simp [g, hx, q.property]
    · intro hB
      obtain ⟨p, hpB⟩ := Set.ne_empty_iff_nonempty.mp (Q.ne_bot hB)
      refine ⟨Q.ne_bot hB, g ⁻¹' {g p.val}, Finpartition.mem_ofFibers_parts.mpr ⟨p.val, rfl⟩, ?_⟩
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, g, p.property, q.property, dite_true,
        Option.some.injEq, partIndex_eq_iff, (partIndex_eq_iff Q p ⟨B, hB⟩).mpr hpB]
  rw [← hpre, ← hT.dynamicalPartitionEntropy_semiconj hmp_val hsemi hP_meas]
  exact ofReal_dynEnt_le_ks hP_meas

@[expose] public section

/-- **Bounded-Height Kakutani Skyscraper Abramov Formula**: for any probability-preserving map
`R : A → A` on `(A, ν)` and any bounded positive measurable roof height `m : A → ℕ`, the
Kolmogorov–Sinai entropy of the Kakutani skyscraper equals `h_ν(R) / ∫ m dν`. -/
theorem kolmogorovSinaiEntropy_skyscraperMap {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {R : A → A} (hR : MeasurePreserving R ν ν)
    {m : A → ℕ} (hm_meas : Measurable m) {M : ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) (hm_le : ∀ a, m a ≤ M) :
    kolmogorovSinaiEntropy (skyscraperMap R m) (skyscraperMeasure ν m) =
      kolmogorovSinaiEntropy R ν / ENNReal.ofReal (∫ a, (m a : ℝ) ∂ν) := by
  classical
  let S := skyscraperSpace m
  let μS : Measure S := (skyscraperMeasure ν m).comap Subtype.val
  let FS := skyMapSub R m hm_pos
  have hS_meas : MeasurableSet S := measurableSet_skyscraperSpace hm_meas
  have hval_emb : MeasurableEmbedding (Subtype.val : S → A × ℕ) :=
    MeasurableEmbedding.subtypeVal hS_meas
  have hF_meas : Measurable (skyscraperMap R m) := measurable_skyscraperMap hR.measurable hm_meas
  have hFS_meas : Measurable FS := (hF_meas.comp measurable_subtypeVal).subtype_mk
  have hμ_prob : IsProbabilityMeasure (skyscraperMeasure ν m) :=
    isProbabilityMeasure_skyscraperMeasure hm_meas hm_pos hm_le
  have hS_full : skyscraperMeasure ν m Sᶜ = 0 := by
    rw [skyscraperMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply hS_meas.compl, Set.compl_inter_self, measure_empty, mul_zero]
  have hF_mp : MeasurePreserving (skyscraperMap R m) (skyscraperMeasure ν m)
      (skyscraperMeasure ν m) :=
    measurePreserving_skyscraperMap hR hm_meas hm_pos hm_le
  have hμS_prob : IsProbabilityMeasure μS := by
    constructor
    rw [hval_emb.comap_apply, Set.image_univ, Subtype.range_coe]
    have hadd := measure_add_measure_compl (μ := skyscraperMeasure ν m) hS_meas
    rwa [hS_full, add_zero, measure_univ] at hadd
  have hFS_mp : MeasurePreserving FS μS μS := by
    refine ⟨hFS_meas, hval_emb.map_injective ?_⟩
    rw [Measure.map_map measurable_subtypeVal hFS_meas,
      show (Subtype.val : S → A × ℕ) ∘ FS = skyscraperMap R m ∘ Subtype.val from rfl,
      ← Measure.map_map hF_meas measurable_subtypeVal, hval_emb.map_comap, Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hS_full), hF_mp.map_eq]
  rw [← kolmogorovSinaiEntropy_restrict_subtype_sky hS_meas hS_full hF_mp
    (fun _ _ ↦ skyscraperMap_mem_skyscraperSpace hm_pos)]
  let I : ℝ := ∫ a, (m a : ℝ) ∂ν
  have hI_pos : 0 < I := lt_of_lt_of_le zero_lt_one (one_le_integral_height hm_meas hm_pos hm_le)
  have hI_ne0 : ENNReal.ofReal I ≠ 0 := (ENNReal.ofReal_pos.mpr hI_pos).ne'
  have hI_top : ENNReal.ofReal I ≠ ⊤ := ENNReal.ofReal_ne_top
  let Hpart : Finpartition (Set.univ : Set A) := Finpartition.ofFibers (heightFinMap m M)
  have hHpart_meas : ∀ E ∈ Hpart.parts, MeasurableSet E := fun _ ↦
    Finpartition.measurableSet_of_mem_ofFibers (measurable_heightFinMap hm_meas M)
  have hM_pos : 1 ≤ M := by
    obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure ν
    exact (hm_pos a₀).trans (hm_le a₀)
  refine le_antisymm ?_ ?_
  · rw [kolmogorovSinaiEntropy_def]
    refine iSup₂_le fun Q hQ ↦ ?_
    let sliceSet (j : Fin M) (B : Q.parts) : Set A :=
      {a : A | ∃ h : (a, j.val) ∈ S, (⟨(a, j.val), h⟩ : S) ∈ B.val}
    have hslice_meas (j : Fin M) (B : Q.parts) : MeasurableSet (sliceSet j B) := by
      have hEq : sliceSet j B = (fun a : A ↦ (a, j.val)) ⁻¹' (Subtype.val '' B.val) := by
        ext a
        simp only [sliceSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
        exact ⟨fun ⟨h, hB⟩ ↦ ⟨⟨(a, j.val), h⟩, hB, rfl⟩,
          fun ⟨q, hqB, hqeq⟩ ↦ ⟨hqeq ▸ q.property, by
            convert hqB using 1
            exact Subtype.ext hqeq.symm⟩⟩
      rw [hEq]
      exact (measurable_id.prodMk measurable_const) (hval_emb.measurableSet_image.mpr
          (hQ B.val B.property))
    let P : Finpartition (Set.univ : Set A) :=
      Hpart ⊓ (Finset.univ : Finset (Fin M × Q.parts)).inf
        fun jb ↦ Finpartition.splitPartition Set.univ (sliceSet jb.1 jb.2)
    have hP_meas : ∀ E ∈ P.parts, MeasurableSet E := by
      have hinf_meas : ∀ s : Finset (Fin M × Q.parts),
          ∀ E ∈ (s.inf fun jb ↦ Finpartition.splitPartition Set.univ (sliceSet jb.1 jb.2)).parts,
            MeasurableSet E := fun s ↦ by
        induction s using Finset.induction with
        | empty =>
          intro E hE
          rw [Finset.inf_empty] at hE
          exact (Finset.mem_singleton.mp
            (Finpartition.parts_top_subset Set.univ hE)) ▸ MeasurableSet.univ
        | insert jb s _ ih =>
          intro E hE
          rw [Finset.inf_insert] at hE
          exact Finpartition.measurableSet_of_mem_inf
            (fun C hC ↦ Finpartition.measurableSet_of_mem_splitPartition .univ
              (hslice_meas jb.1 jb.2) hC) ih hE
      exact fun E hE ↦ Finpartition.measurableSet_of_mem_inf hHpart_meas (hinf_meas Finset.univ) hE
    let Ptop : Finpartition (Set.univ : Set S) := Finpartition.ofFibers (topLabel m P)
    have hPtop_meas : ∀ C ∈ Ptop.parts, MeasurableSet C :=
      fun _ ↦ measurableSet_of_mem_topPart hm_meas hP_meas
    have href_Q : Ptop.dynamicalRefinement FS M ≤ Q := by
      refine finpartition_le_of_same_part fun C hC p₁ hp₁ p₂ hp₂ B hB hp₁B ↦ ?_
      have hg_eq (t : ℕ) (ht : t < M) :
          topLabel m P (FS^[t] p₁) = topLabel m P (FS^[t] p₂) := by
        have hpart : topLabel m P ⁻¹' {topLabel m P (FS^[t] p₁)} ∈ Ptop.parts :=
          Finpartition.mem_ofFibers_parts.mpr ⟨FS^[t] p₁, rfl⟩
        have hmem2 : FS^[t] p₂ ∈ topLabel m P ⁻¹' {topLabel m P (FS^[t] p₁)} :=
          same_part_of_mem_dynRef hC hp₁ hp₂ ht hpart (Set.mem_singleton _)
        exact (Set.mem_singleton_iff.mp hmem2).symm
      set d₁ := m p₁.val.1 - 1 - p₁.val.2
      set d₂ := m p₂.val.1 - 1 - p₂.val.2
      have h1lt : p₁.val.2 < m p₁.val.1 := p₁.property
      have h2lt : p₂.val.2 < m p₂.val.1 := p₂.property
      have hd₁_lt : d₁ < M := by have := hm_le p₁.val.1; omega
      have hd₂_lt : d₂ < M := by have := hm_le p₂.val.1; omega
      have hF_climb (q : S) {t : ℕ} (ht : t ≤ m q.val.1 - 1 - q.val.2) :
          (FS^[t] q).val = (q.val.1, q.val.2 + t) := by
        rw [skyMapSub_iterate, show q.val = (q.val.1, q.val.2) from rfl]
        have hqlt : q.val.2 < m q.val.1 := q.property
        exact skyscraperMap_iterate_climb R m (by omega)
      have hd_eq : d₁ = d₂ := by
        rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
        · exfalso
          have h1top : (FS^[d₁] p₁).val.2 + 1 = m (FS^[d₁] p₁).val.1 := by
            rw [hF_climb p₁ le_rfl]; dsimp only; omega
          have h2top := (topLabel_eq_iff_isTop (hg_eq d₁ hd₁_lt)).mp h1top
          rw [hF_climb p₂ (le_of_lt hlt)] at h2top; dsimp only at h2top; omega
        · exact heq
        · exfalso
          have h2top : (FS^[d₂] p₂).val.2 + 1 = m (FS^[d₂] p₂).val.1 := by
            rw [hF_climb p₂ le_rfl]; dsimp only; omega
          have h1top := (topLabel_eq_iff_isTop (hg_eq d₂ hd₂_lt)).mpr h2top
          rw [hF_climb p₁ (le_of_lt hgt)] at h1top; dsimp only at h1top; omega
      have h1top : (FS^[d₁] p₁).val.2 + 1 = m (FS^[d₁] p₁).val.1 := by
        rw [hF_climb p₁ le_rfl]; dsimp only; omega
      have h2top : (FS^[d₁] p₂).val.2 + 1 = m (FS^[d₁] p₂).val.1 := by
        rw [hd_eq, hF_climb p₂ le_rfl]; dsimp only; omega
      have hgd := hg_eq d₁ hd₁_lt
      rw [topLabel_of_isTop h1top, topLabel_of_isTop h2top, hF_climb p₁ le_rfl, hd_eq,
        hF_climb p₂ le_rfl] at hgd
      have hidx_eq : partIndex P p₁.val.1 = partIndex P p₂.val.1 := Option.some.inj hgd
      have hm_eq : m p₁.val.1 = m p₂.val.1 :=
        heightPart_const hm_le inf_le_left (partIndex P p₁.val.1).property
          (mem_partIndex P p₁.val.1) (hidx_eq ▸ mem_partIndex P p₂.val.1)
      have hj_eq : p₁.val.2 = p₂.val.2 := by omega
      have hj_lt : p₁.val.2 < M := lt_of_lt_of_le p₁.property (hm_le p₁.val.1)
      let jb : Fin M × Q.parts := (⟨p₁.val.2, hj_lt⟩, ⟨B, hB⟩)
      have h2sl : p₂.val.1 ∈ sliceSet jb.1 jb.2 := by
        have hle_sp : P ≤ Finpartition.splitPartition Set.univ (sliceSet jb.1 jb.2) :=
          inf_le_right.trans (Finset.inf_le (Finset.mem_univ jb))
        rcases (Finpartition.le_splitPartition_iff.mp hle_sp) _ (partIndex P p₁.val.1).property with
          hsub | hdisj
        · exact hsub (hidx_eq ▸ mem_partIndex P p₂.val.1)
        · exact False.elim (Set.disjoint_left.mp hdisj (mem_partIndex P p₁.val.1)
            ⟨p₁.property, hp₁B⟩)
      obtain ⟨_, h2B⟩ := h2sl
      convert h2B using 1
      exact Subtype.ext (Prod.ext rfl hj_eq.symm)
    have hstep1 : dynamicalPartitionEntropy FS μS Q ≤ dynamicalPartitionEntropy FS μS Ptop := by
      calc dynamicalPartitionEntropy FS μS Q
          ≤ dynamicalPartitionEntropy FS μS (Ptop.dynamicalRefinement FS M) :=
            dynamicalPartitionEntropy_mono_le hFS_mp
              (fun _ ↦ Ptop.measurableSet_of_mem_dynamicalRefinement hPtop_meas hFS_meas M)
              hQ href_Q
        _ = dynamicalPartitionEntropy FS μS Ptop :=
            hFS_mp.dynamicalPartitionEntropy_dynamicalRefinement hPtop_meas hM_pos
    have hstep2 : dynamicalPartitionEntropy FS μS Ptop = I⁻¹ * dynamicalPartitionEntropy R ν P :=
      dynamicalPartitionEntropy_topPart_eq hR hm_meas hm_pos hm_le hP_meas inf_le_left
        hμS_prob hFS_mp
    calc ENNReal.ofReal (dynamicalPartitionEntropy FS μS Q)
        ≤ ENNReal.ofReal (I⁻¹ * dynamicalPartitionEntropy R ν P) :=
          ENNReal.ofReal_le_ofReal (hstep1.trans_eq hstep2)
      _ = ENNReal.ofReal (dynamicalPartitionEntropy R ν P) / ENNReal.ofReal I := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hI_pos.le), ENNReal.ofReal_inv_of_pos hI_pos,
            div_eq_mul_inv, mul_comm]
      _ ≤ kolmogorovSinaiEntropy R ν / ENNReal.ofReal I :=
          ENNReal.div_le_div_right (ofReal_dynEnt_le_ks hP_meas) _
  · rw [ENNReal.div_le_iff_le_mul (Or.inl hI_ne0) (Or.inl hI_top), kolmogorovSinaiEntropy_def]
    refine iSup₂_le fun P₀ hP₀ ↦ ?_
    let P := P₀ ⊓ Hpart
    have hP_meas : ∀ E ∈ P.parts, MeasurableSet E := fun _ ↦
      Finpartition.measurableSet_of_mem_inf hP₀ hHpart_meas
    let Ptop : Finpartition (Set.univ : Set S) := Finpartition.ofFibers (topLabel m P)
    have hPtop_meas : ∀ C ∈ Ptop.parts, MeasurableSet C :=
      fun _ ↦ measurableSet_of_mem_topPart hm_meas hP_meas
    have hstep : dynamicalPartitionEntropy FS μS Ptop = I⁻¹ * dynamicalPartitionEntropy R ν P :=
      dynamicalPartitionEntropy_topPart_eq hR hm_meas hm_pos hm_le hP_meas inf_le_right
        hμS_prob hFS_mp
    calc ENNReal.ofReal (dynamicalPartitionEntropy R ν P₀)
        ≤ ENNReal.ofReal (dynamicalPartitionEntropy R ν P) :=
          ENNReal.ofReal_le_ofReal (dynamicalPartitionEntropy_mono_le hR hP_meas hP₀ inf_le_left)
      _ = ENNReal.ofReal (I⁻¹ * dynamicalPartitionEntropy R ν P) * ENNReal.ofReal I := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hI_pos.le)
            (dynamicalPartitionEntropy_nonneg R P)),
            mul_comm (I⁻¹), mul_assoc, inv_mul_cancel₀ hI_pos.ne', mul_one]
      _ = ENNReal.ofReal (dynamicalPartitionEntropy FS μS Ptop) * ENNReal.ofReal I := by
          rw [hstep]
      _ ≤ kolmogorovSinaiEntropy FS μS * ENNReal.ofReal I :=
          mul_le_mul' (ofReal_dynEnt_le_ks hPtop_meas) le_rfl

end

end Dynamics
