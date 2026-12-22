module

public import PaperLib.Probability.MarkovChain.PotentialTheory
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.MarkovChain.Recurrence

import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence
import TauCeti.Probability.MarkovChain.Transient.Occupation

/-!
# Foster–Lyapunov Recurrence Criterion for Countable-State Markov Chains

This module develops the absorbed-set transition kernel `Kernel.absorbOn κ hA` on general
measurable state spaces and proves the Foster–Lyapunov recurrence criterion for irreducible
discrete-time Markov chains (Foster 1953; Norris; Levin–Peres–Wilmer).

Given an irreducible Markov kernel `κ : Kernel S S` on a state space with measurable singletons,
if there exist a finite exceptional set `A ⊆ S` and a finite-valued coercive Lyapunov function
`h : S → ℝ≥0∞` (finite sublevel sets `{x | h x ≤ M}` for every `M < ∞`) with non-positive drift
`κ.transitionOp h x ≤ h x` outside `A`, then every state of `κ` is recurrent. We also provide
the real-valued versions for nonnegative (`isRecurrent_of_lyapunov_real`) and bounded-below
(`isRecurrent_of_lyapunov_bddBelow`) Lyapunov functions, together with `[Nontrivial]` witnesses
on `ℤ` (recovering recurrence of the symmetric integer random walk via `h k = |k|` and showing
sharpness of coercivity via a biased walk with constant Lyapunov function).

## Main declarations

* `ProbabilityTheory.Kernel.absorbOn`: transition kernel absorbed on a measurable subset `A`, with
  `absorbOn_def`, `absorbOn_apply`, `absorbOn_apply_of_mem`, `absorbOn_apply_of_notMem`,
  `instIsMarkovKernelAbsorbOn`, `absorbOn_pow_apply_of_mem`, `absorbOn_pow_apply_le_of_disjoint`,
  `absorbOn_pow_apply_singleton_le_of_notMem`, `monotone_absorbOn_pow_apply`,
  `absorbOn_pow_apply_le_sum`, and `isSuperharmonic_absorbOn`.
* `ProbabilityTheory.Kernel.isRecurrent_of_lyapunov`: extended-nonnegative Foster–Lyapunov
  recurrence criterion for irreducible Markov chains.
* `ProbabilityTheory.Kernel.isRecurrent_of_lyapunov_real`,
  `ProbabilityTheory.Kernel.isRecurrent_of_lyapunov_bddBelow`: real-valued Foster–Lyapunov
  recurrence criteria for nonnegative and bounded-below coercive Lyapunov functions.
* `ProbabilityTheory.Kernel.isRecurrent_symmetric_integerWalk_of_lyapunov`,
  `ProbabilityTheory.Kernel.exists_superharmonic_noncoercive_transient_integerWalk`: explicit
  `[Nontrivial]` application and coercivity-sharpness witnesses on `ℤ`.

## References

* Luis Fredes, Jean-François Marckert, *Markov chains on trees: Almost lower and upper directed
  cases*, arXiv:2411.07158 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. Transition kernel absorbed on a subset -/

section AbsorbOn

variable {S : Type*} [MeasurableSpace S]

/-- The **absorbed-on-`A` transition kernel** `κ.absorbOn hA`: states in the measurable set `A`
are made absorbing (`Measure.dirac x`), while states outside `A` evolve according to `κ x`. -/
noncomputable def absorbOn (κ : Kernel S S) {A : Set S} (hA : MeasurableSet A) : Kernel S S := by
  classical
  exact Kernel.piecewise hA Kernel.id κ

/-- Pointwise evaluation of `ProbabilityTheory.Kernel.absorbOn`. -/
theorem absorbOn_apply (κ : Kernel S S) {A : Set S} (hA : MeasurableSet A) (x : S)
    [Decidable (x ∈ A)] :
    κ.absorbOn hA x = if x ∈ A then Measure.dirac x else κ x := by
  classical
  dsimp only [absorbOn]
  rw [Kernel.piecewise_apply, Kernel.id_apply]
  by_cases hx : x ∈ A <;> simp [hx]

/-- On states in `A`, `κ.absorbOn hA` is the Dirac mass at the state. -/
@[simp, grind =]
theorem absorbOn_apply_of_mem (κ : Kernel S S) {A : Set S} (hA : MeasurableSet A) {x : S}
    (hx : x ∈ A) : κ.absorbOn hA x = Measure.dirac x := by
  classical
  rw [absorbOn_apply]
  simp [hx]

/-- On states outside `A`, `κ.absorbOn hA` agrees with `κ`. -/
@[simp, grind =]
theorem absorbOn_apply_of_notMem (κ : Kernel S S) {A : Set S} (hA : MeasurableSet A) {x : S}
    (hx : x ∉ A) : κ.absorbOn hA x = κ x := by
  classical
  rw [absorbOn_apply]
  simp [hx]

/-- Definitional expansion of `ProbabilityTheory.Kernel.absorbOn`. -/
theorem absorbOn_def (κ : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] :
    κ.absorbOn hA = Kernel.piecewise hA Kernel.id κ := by
  ext x s
  rw [Kernel.piecewise_apply, Kernel.id_apply]
  by_cases hx : x ∈ A <;> simp [hx]

/-- Absorbing a Markov kernel on a measurable set `A` yields a Markov kernel. -/
instance instIsMarkovKernelAbsorbOn (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S}
    (hA : MeasurableSet A) : IsMarkovKernel (κ.absorbOn hA) := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : x ∈ A
  · rw [absorbOn_apply_of_mem κ hA hx]; infer_instance
  · rw [absorbOn_apply_of_notMem κ hA hx]; infer_instance

/-- Every power of `κ.absorbOn hA` fixes states inside `A` as Dirac masses. -/
theorem absorbOn_pow_apply_of_mem (κ : Kernel S S) {A : Set S} (hA : MeasurableSet A) {a : S}
    (ha : a ∈ A) (n : ℕ) : ((κ.absorbOn hA) ^ n) a = Measure.dirac a := by
  induction n with
  | zero =>
    simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply, absorbOn_apply_of_mem κ hA ha,
      Measure.dirac_bind ((κ.absorbOn hA) ^ n).measurable, ih]

/-- For every measurable set `B` disjoint from `A`, the `n`-step transition mass of
`κ.absorbOn hA` into `B` is bounded above by that of `κ`. -/
theorem absorbOn_pow_apply_le_of_disjoint (κ : Kernel S S) {A B : Set S} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hdisj : Disjoint A B) (n : ℕ) (x : S) :
    ((κ.absorbOn hA) ^ n) x B ≤ (κ ^ n) x B := by
  induction n generalizing x with
  | zero =>
    simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    by_cases hx : x ∈ A
    · rw [absorbOn_pow_apply_of_mem κ hA hx (n + 1), Measure.dirac_apply' _ hB]
      have hxB : x ∉ B := Set.disjoint_left.mp hdisj hx
      simp [hxB]
    · rw [Kernel.pow_add, pow_one, Kernel.comp_apply,
        Kernel.pow_add, pow_one, Kernel.comp_apply,
        absorbOn_apply_of_notMem κ hA hx,
        Measure.bind_apply hB ((κ.absorbOn hA) ^ n).aemeasurable,
        Measure.bind_apply hB (κ ^ n).aemeasurable]
      exact lintegral_mono fun z ↦ ih z

/-- For every target state `y ∉ A` on a space with measurable singletons, the `n`-step transition
mass of `κ.absorbOn hA` to `{y}` is bounded above by that of `κ`. -/
theorem absorbOn_pow_apply_singleton_le_of_notMem [MeasurableSingletonClass S] (κ : Kernel S S)
    {A : Set S} (hA : MeasurableSet A) {y : S} (hy : y ∉ A) (n : ℕ) (x : S) :
    ((κ.absorbOn hA) ^ n) x {y} ≤ (κ ^ n) x {y} :=
  absorbOn_pow_apply_le_of_disjoint κ hA (measurableSet_singleton y)
    (Set.disjoint_singleton_right.mpr hy) n x

/-- The probability `((κ.absorbOn hA) ^ n) x A` of having been absorbed into `A` by time `n` is
monotone nondecreasing in `n`. -/
theorem monotone_absorbOn_pow_apply (κ : Kernel S S) {A : Set S} (hA : MeasurableSet A) (x : S) :
    Monotone (fun n : ℕ ↦ ((κ.absorbOn hA) ^ n) x A) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply,
    Measure.bind_apply hA (κ.absorbOn hA).aemeasurable]
  calc
    ((κ.absorbOn hA) ^ n) x A
      = ∫⁻ _z in A, (1 : ℝ≥0∞) ∂(((κ.absorbOn hA) ^ n) x) := by simp
    _ ≤ ∫⁻ z in A, (κ.absorbOn hA) z A ∂(((κ.absorbOn hA) ^ n) x) := by
        refine setLIntegral_mono_ae ((κ.absorbOn hA).measurable_coe hA).aemeasurable
          (Filter.Eventually.of_forall fun z hz ↦ ?_)
        rw [absorbOn_apply_of_mem κ hA hz, Measure.dirac_apply' _ hA, Set.indicator_of_mem hz]
        rfl
    _ ≤ ∫⁻ z, (κ.absorbOn hA) z A ∂(((κ.absorbOn hA) ^ n) x) :=
        setLIntegral_le_lintegral A _

private lemma lintegral_finset_sum_aux {ι : Type*} (s : Finset ι) (μ : Measure S)
    (f : ι → S → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ z, (∑ i ∈ s, f i z) ∂μ = ∑ i ∈ s, ∫⁻ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The `n`-step absorption probability into `A` is bounded above by the expected number of visits
of `κ` to `A` during times `0, 1, …, n`. -/
theorem absorbOn_pow_apply_le_sum (κ : Kernel S S) {A : Set S} (hA : MeasurableSet A) (n : ℕ)
    (x : S) : ((κ.absorbOn hA) ^ n) x A ≤ ∑ k ∈ Finset.range (n + 1), (κ ^ k) x A := by
  induction n generalizing x with
  | zero =>
    simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    by_cases hx : x ∈ A
    · rw [absorbOn_pow_apply_of_mem κ hA hx (n + 1), Measure.dirac_apply' _ hA,
        Set.indicator_of_mem hx, Pi.one_apply]
      have h0 : (1 : ℝ≥0∞) = (κ ^ 0) x A := by
        simp [Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ hA, hx]
      rw [h0]
      exact Finset.single_le_sum (f := fun k ↦ (κ ^ k) x A) (fun _ _ ↦ zero_le)
        (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    · rw [Kernel.pow_add, pow_one, Kernel.comp_apply,
        absorbOn_apply_of_notMem κ hA hx,
        Measure.bind_apply hA ((κ.absorbOn hA) ^ n).aemeasurable]
      calc
        ∫⁻ z, ((κ.absorbOn hA) ^ n) z A ∂(κ x)
          ≤ ∫⁻ z, (∑ k ∈ Finset.range (n + 1), (κ ^ k) z A) ∂(κ x) :=
              lintegral_mono fun z ↦ ih z
        _ = ∑ k ∈ Finset.range (n + 1), ∫⁻ z, (κ ^ k) z A ∂(κ x) :=
              lintegral_finset_sum_aux _ (κ x) (fun k z ↦ (κ ^ k) z A)
                fun k _ ↦ (κ ^ k).measurable_coe hA
        _ = ∑ k ∈ Finset.range (n + 1), (κ ^ (k + 1)) x A := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Kernel.pow_add, pow_one, Kernel.comp_apply,
                Measure.bind_apply hA (κ ^ k).aemeasurable]
        _ ≤ ∑ k ∈ Finset.range (n + 2), (κ ^ k) x A := by
              rw [Finset.sum_range_succ' (fun k ↦ (κ ^ k) x A) (n + 1)]
              exact le_self_add

/-- If `h : S → ℝ≥0∞` is measurable and has non-positive `κ`-drift outside `A`, then `h` is
`(κ.absorbOn hA)`-superharmonic everywhere. -/
theorem isSuperharmonic_absorbOn (κ : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    {h : S → ℝ≥0∞} (hh : Measurable h) (hdrift : ∀ x, x ∉ A → κ.transitionOp h x ≤ h x) :
    (κ.absorbOn hA).IsSuperharmonic h := by
  refine ⟨hh, fun x ↦ ?_⟩
  rw [transitionOp_apply]
  by_cases hx : x ∈ A
  · rw [absorbOn_apply_of_mem κ hA hx, lintegral_dirac' _ hh]
  · rw [absorbOn_apply_of_notMem κ hA hx]
    exact hdrift x hx

end AbsorbOn

/-! ### 2. Foster–Lyapunov recurrence criterion -/

section LyapunovRecurrence

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma tendsto_tsum_nat_add_zero {c : ℕ → ℝ≥0∞} (hc : ∑' k : ℕ, c k ≠ ∞) :
    Tendsto (fun m : ℕ ↦ ∑' k : ℕ, c (m + k)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
  set total : ℝ≥0∞ := ∑' k : ℕ, c k
  by_cases h0 : total = 0
  · refine ⟨0, fun m _ ↦ ?_⟩
    have hle : ∑' k : ℕ, c (m + k) ≤ total :=
      tsum_comp_le_tsum_of_injective (add_right_injective m) c
    rw [h0] at hle
    exact hle.trans zero_le
  · have hlt : total - ε < total := ENNReal.sub_lt_self hc h0 hε.ne'
    have hsup : total = ⨆ N : ℕ, ∑ k ∈ Finset.range N, c k := ENNReal.tsum_eq_iSup_nat
    have hlt_sup : total - ε < ⨆ N : ℕ, ∑ k ∈ Finset.range N, c k := hsup ▸ hlt
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt_sup
    refine ⟨N, fun m hm ↦ ?_⟩
    have hmono : ∑ k ∈ Finset.range N, c k ≤ ∑ k ∈ Finset.range m, c k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hm)
    have hsplit_m : (∑ k ∈ Finset.range m, c k) + ∑' k : ℕ, c (m + k) = total := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup, hsup]
      refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun N ↦ ?_)
      · rw [← Finset.sum_range_add]
        exact le_iSup (fun M ↦ ∑ k ∈ Finset.range M, c k) (m + N)
      · refine (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N m))).trans ?_
        rw [Finset.sum_range_add]
        exact le_iSup (fun K ↦ ∑ k ∈ Finset.range m, c k + ∑ k ∈ Finset.range K, c (m + k)) N
    have hfin_part : ∑ k ∈ Finset.range m, c k ≠ ∞ :=
      ne_top_of_le_ne_top hc (hsplit_m ▸ le_self_add)
    have htail_eq : ∑' k : ℕ, c (m + k) = total - ∑ k ∈ Finset.range m, c k :=
      ENNReal.eq_sub_of_add_eq hfin_part (by rw [add_comm]; exact hsplit_m)
    rw [htail_eq]
    have htot_le : total ≤ ε + ∑ k ∈ Finset.range m, c k :=
      tsub_le_iff_left.mp (hN.le.trans hmono)
    exact tsub_le_iff_left.mpr (htot_le.trans_eq (add_comm _ _))

private lemma tendsto_finset_sum_zero_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    simpa only [zero_add] using
      (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measure_finite_eq_sum_singletons (μ : Measure S) {B : Set S}
    (hB : B.Finite) : μ B = ∑ y ∈ hB.toFinset, μ {y} := by
  have hEq : B = ⋃ y ∈ hB.toFinset, ({y} : Set S) := by
    ext y
    simp [Set.Finite.mem_toFinset]
  conv_lhs => rw [hEq]
  rw [measure_biUnion_finset]
  · intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  · intro y _
    exact measurableSet_singleton y

/-- **Foster–Lyapunov recurrence criterion (`ℝ≥0∞`-valued).** Let `κ` be an irreducible Markov
kernel on a state space with measurable singletons. If there exist a finite set `A : Set S` and a
finite-valued function `h : S → ℝ≥0∞` having non-positive drift `κ.transitionOp h x ≤ h x` for all
`x ∉ A` and finite sublevel sets `{x | h x ≤ M}` for every `M < ∞`, then every state of `κ` is
recurrent. -/
theorem isRecurrent_of_lyapunov
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (A : Set S) (hA : A.Finite) (h : S → ℝ≥0∞)
    (hfin : ∀ x, h x ≠ ∞)
    (hdrift : ∀ x, x ∉ A → κ.transitionOp h x ≤ h x)
    (hcoerc : ∀ M : ℝ≥0∞, M ≠ ∞ → {x | h x ≤ M}.Finite) (x₀ : S) :
    κ.IsRecurrent x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  by_contra hnot_rec
  have hall_trans : ∀ z : S, κ.IsTransient z := fun z ↦
    isTransient_iff.mpr fun hz ↦ hnot_rec ((isRecurrent_iff_isRecurrent x₀ z).mpr hz)
  have htend_zero : ∀ y z : S, Tendsto (fun n : ℕ ↦ (κ ^ n) y {z}) atTop (𝓝 0) := fun y z ↦ by
    have hlim := κ.tendsto_pow_comp_apply_singleton_zero_of_return_lt_one
      (isTransient_iff_return_probability_lt_one.mp (hall_trans z)) (Measure.dirac y)
    have hdir : ∀ n : ℕ, ((κ ^ n) ∘ₘ Measure.dirac y) {z} = (κ ^ n) y {z} := fun n ↦ by
      rw [Measure.dirac_bind (κ ^ n).measurable]
    simpa only [hdir] using hlim
  have htsum_ne_top : ∀ y z : S, ∑' n : ℕ, (κ ^ n) y {z} ≠ ∞ := fun y z ↦ by
    have hreaches : κ.Reaches z y :=
      (isIrreducible_count_iff_forall_reaches.mp inferInstance) z y
    obtain ⟨k, hk⟩ := (reaches_def z y).mp hreaches
    have hdiag : ∑' n : ℕ, (κ ^ n) y {y} ≠ ∞ :=
      (isRecurrent_iff_tsum_eq_top (κ := κ) (x := y)).not.mp (isTransient_iff.mp (hall_trans y))
    have hbound : (∑' n : ℕ, (κ ^ n) y {z}) * (κ ^ k) z {y} ≤ ∑' n : ℕ, (κ ^ n) y {y} := by
      rw [← ENNReal.tsum_mul_right]
      refine (tsum_le_tsum fun n ↦ ?_).trans
        (tsum_comp_le_tsum_of_injective (f := fun n : ℕ ↦ n + k)
          (add_left_injective k) (fun n ↦ (κ ^ n) y {y}))
      exact pow_apply_singleton_mul_le_pow_add_apply κ n k y z
    intro htop
    rw [htop, ENNReal.top_mul hk.ne'] at hbound
    exact hdiag (top_unique hbound)
  have hA_meas : MeasurableSet A := hA.countable.measurableSet
  set α : Kernel S S := κ.absorbOn hA_meas
  have hsuper : α.IsSuperharmonic h :=
    isSuperharmonic_absorbOn κ hA_meas Measurable.of_discrete hdrift
  have hlint_le : ∀ n : ℕ, ∀ y : S, ∫⁻ z, h z ∂((α ^ n) y) ≤ h y := fun n y ↦ by
    rw [← α.transitionOp_iterate_eq_lintegral_pow Measurable.of_discrete n y]
    exact α.antitone_transitionOp_iterate_of_isSuperharmonic hsuper y (Nat.zero_le n)
  set u : S → ℝ≥0∞ := fun y ↦ ⨆ n : ℕ, (α ^ n) y A
  have hu_eq_one : ∀ y : S, u y = 1 := by
    intro y
    have hu_le_one : u y ≤ 1 := iSup_le fun n ↦ prob_le_one
    refine le_antisymm hu_le_one ?_
    have hbound_nat : ∀ k : ℕ, (1 - u y) * (k : ℝ≥0∞) ≤ h y := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk_ne_zero : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        have hk_ne_top : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
        set K : Set S := {z | h z ≤ (k : ℝ≥0∞)}
        have hK_fin : K.Finite := hcoerc (k : ℝ≥0∞) hk_ne_top
        have hKA_fin : (K \ A).Finite := hK_fin.sdiff
        have hstep : ∀ n : ℕ,
            (1 : ℝ≥0∞) ≤
              u y + (∑ z ∈ hKA_fin.toFinset, (κ ^ n) y {z}) + h y / (k : ℝ≥0∞) := by
          intro n
          have huniv : (Set.univ : Set S) ⊆ A ∪ (K \ A) ∪ Kᶜ := fun z _ ↦ by
            by_cases hzK : z ∈ K
            · by_cases hzA : z ∈ A
              · exact Or.inl (Or.inl hzA)
              · exact Or.inl (Or.inr ⟨hzK, hzA⟩)
            · exact Or.inr hzK
          have h1 : (1 : ℝ≥0∞) ≤ (α ^ n) y A + (α ^ n) y (K \ A) + (α ^ n) y Kᶜ := by
            calc
              (1 : ℝ≥0∞) = (α ^ n) y Set.univ := (measure_univ).symm
              _ ≤ (α ^ n) y (A ∪ (K \ A) ∪ Kᶜ) := measure_mono huniv
              _ ≤ (α ^ n) y (A ∪ (K \ A)) + (α ^ n) y Kᶜ := measure_union_le _ _
              _ ≤ (α ^ n) y A + (α ^ n) y (K \ A) + (α ^ n) y Kᶜ :=
                    add_le_add_left (measure_union_le _ _) _
          have hterm1 : (α ^ n) y A ≤ u y := le_iSup (fun m ↦ (α ^ m) y A) n
          have hterm2 : (α ^ n) y (K \ A) ≤ ∑ z ∈ hKA_fin.toFinset, (κ ^ n) y {z} := by
            rw [measure_finite_eq_sum_singletons ((α ^ n) y) hKA_fin]
            refine Finset.sum_le_sum fun z hz ↦ ?_
            have hz_notA : z ∉ A := (hKA_fin.mem_toFinset.mp hz).2
            exact absorbOn_pow_apply_singleton_le_of_notMem κ hA_meas hz_notA n y
          have hterm3 : (α ^ n) y Kᶜ ≤ h y / (k : ℝ≥0∞) := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl hk_ne_zero) (Or.inl hk_ne_top), mul_comm]
            have hsub : Kᶜ ⊆ {z | (k : ℝ≥0∞) ≤ h z} := fun z hz ↦ by
              change (k : ℝ≥0∞) ≤ h z
              exact le_of_lt (not_le.mp hz)
            exact (mul_le_mul_right (measure_mono hsub) _).trans
              ((mul_meas_ge_le_lintegral Measurable.of_discrete (k : ℝ≥0∞)).trans (hlint_le n y))
          exact h1.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
        have hsum_zero :
            Tendsto (fun n : ℕ ↦ ∑ z ∈ hKA_fin.toFinset, (κ ^ n) y {z}) atTop (𝓝 0) :=
          tendsto_finset_sum_zero_ennreal hKA_fin.toFinset (fun z n ↦ (κ ^ n) y {z})
            fun z _ ↦ htend_zero y z
        have hrhs_tend :
            Tendsto (fun n : ℕ ↦ u y + (∑ z ∈ hKA_fin.toFinset, (κ ^ n) y {z}) +
                h y / (k : ℝ≥0∞)) atTop (𝓝 (u y + 0 + h y / (k : ℝ≥0∞))) :=
          ((tendsto_const_nhds.add hsum_zero).add tendsto_const_nhds)
        have hle_lim : (1 : ℝ≥0∞) ≤ u y + h y / (k : ℝ≥0∞) := by
          have hge := ge_of_tendsto hrhs_tend (Filter.Eventually.of_forall hstep)
          simpa only [add_zero] using hge
        have hsub : 1 - u y ≤ h y / (k : ℝ≥0∞) := tsub_le_iff_left.mpr hle_lim
        exact (ENNReal.le_div_iff_mul_le (Or.inl hk_ne_zero) (Or.inl hk_ne_top)).mp hsub
    by_contra hlt
    have hpos : 1 - u y ≠ 0 := tsub_pos_of_lt (lt_of_not_ge hlt) |>.ne'
    have htop_le : (1 - u y) * ∞ ≤ h y := by
      have hsup_nat : (⨆ k : ℕ, (k : ℝ≥0∞)) = ∞ := by
        rw [iSup_eq_top]
        intro b hb
        obtain ⟨k, hk⟩ := exists_nat_gt b.toReal
        refine ⟨k, ?_⟩
        rw [← ENNReal.ofReal_toReal hb.ne, ← ENNReal.ofReal_natCast]
        have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hk
        exact (ENNReal.ofReal_lt_ofReal_iff hk_pos).mpr hk
      rw [← hsup_nat, ENNReal.mul_iSup]
      exact iSup_le hbound_nat
    rw [ENNReal.mul_top hpos] at htop_le
    exact hfin y (top_unique htop_le)
  have htsum_A_ne_top : ∑' n : ℕ, (κ ^ n) x₀ A ≠ ∞ := by
    have hterm : ∀ n : ℕ, (κ ^ n) x₀ A = ∑ a ∈ hA.toFinset, (κ ^ n) x₀ {a} := fun n ↦
      measure_finite_eq_sum_singletons ((κ ^ n) x₀) hA
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    exact ENNReal.sum_ne_top.mpr fun a _ ↦ htsum_ne_top x₀ a
  have htail_ge_one : ∀ m : ℕ, (1 : ℝ≥0∞) ≤ ∑' k : ℕ, (κ ^ (m + k)) x₀ A := by
    intro m
    have h1 : (1 : ℝ≥0∞) = ⨆ n : ℕ, ∫⁻ y, (α ^ n) y A ∂((κ ^ m) x₀) := by
      calc
        (1 : ℝ≥0∞) = ∫⁻ _y, (1 : ℝ≥0∞) ∂((κ ^ m) x₀) := by simp
        _ = ∫⁻ y, u y ∂((κ ^ m) x₀) := lintegral_congr fun y ↦ (hu_eq_one y).symm
        _ = ⨆ n : ℕ, ∫⁻ y, (α ^ n) y A ∂((κ ^ m) x₀) := by
              refine lintegral_iSup (fun n ↦ (α ^ n).measurable_coe hA_meas) ?_
              intro n₁ n₂ hn y
              exact monotone_absorbOn_pow_apply κ hA_meas y hn
    rw [h1]
    refine iSup_le fun n ↦ ?_
    calc
      ∫⁻ y, (α ^ n) y A ∂((κ ^ m) x₀)
        ≤ ∫⁻ y, (∑ k ∈ Finset.range (n + 1), (κ ^ k) y A) ∂((κ ^ m) x₀) :=
            lintegral_mono fun y ↦ absorbOn_pow_apply_le_sum κ hA_meas n y
      _ = ∑ k ∈ Finset.range (n + 1), ∫⁻ y, (κ ^ k) y A ∂((κ ^ m) x₀) :=
            lintegral_finset_sum_aux _ ((κ ^ m) x₀) (fun k y ↦ (κ ^ k) y A)
              fun k _ ↦ (κ ^ k).measurable_coe hA_meas
      _ = ∑ k ∈ Finset.range (n + 1), (κ ^ (m + k)) x₀ A := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Nat.add_comm m k, Kernel.pow_add, Kernel.comp_apply,
              Measure.bind_apply hA_meas (κ ^ k).aemeasurable]
      _ ≤ ∑' k : ℕ, (κ ^ (m + k)) x₀ A := sum_le_tsum _
  have hlim_zero := tendsto_tsum_nat_add_zero htsum_A_ne_top
  have h1_le_0 : (1 : ℝ≥0∞) ≤ 0 :=
    ge_of_tendsto hlim_zero (Filter.Eventually.of_forall htail_ge_one)
  exact one_ne_zero (le_antisymm h1_le_0 zero_le)

/-- **Foster–Lyapunov recurrence criterion (real-valued nonnegative Lyapunov function).** If an
irreducible Markov chain admits a finite set `A : Set S` and a nonnegative function `h : S → ℝ`
with finite sublevel sets `{x | h x ≤ M}` and summable non-positive drift
`∑' y, (κ x).real {y} * h y ≤ h x` outside `A`, then every state is recurrent. -/
theorem isRecurrent_of_lyapunov_real
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (A : Set S) (hA : A.Finite) (h : S → ℝ)
    (hnonneg : ∀ x, 0 ≤ h x)
    (hdrift : ∀ x, x ∉ A →
      Summable (fun y ↦ (κ x).real {y} * h y) ∧ ∑' y, (κ x).real {y} * h y ≤ h x)
    (hcoerc : ∀ M : ℝ, {x | h x ≤ M}.Finite) (x₀ : S) :
    κ.IsRecurrent x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  refine isRecurrent_of_lyapunov κ A hA (fun x ↦ ENNReal.ofReal (h x))
    (fun _ ↦ ENNReal.ofReal_ne_top) ?_ ?_ x₀
  · intro x hx
    obtain ⟨hsumm, hle⟩ := hdrift x hx
    rw [transitionOp_apply, lintegral_countable']
    have hterm : ∀ y : S, ENNReal.ofReal (h y) * κ x {y} =
        ENNReal.ofReal ((κ x).real {y} * h y) := fun y ↦ by
      rw [mul_comm, Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top (κ x) {y})]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun y : S ↦ (κ x).real {y} * h y)
      (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hnonneg y)) hsumm]
    exact ENNReal.ofReal_le_ofReal hle
  · intro M hM
    refine (hcoerc M.toReal).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact (ENNReal.ofReal_le_iff_le_toReal hM).mp hx

/-- **Foster–Lyapunov recurrence criterion (bounded-below real Lyapunov function).** Generalization
of `isRecurrent_of_lyapunov_real` requiring only a uniform lower bound `∀ x, c ≤ h x`. -/
theorem isRecurrent_of_lyapunov_bddBelow
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (A : Set S) (hA : A.Finite) (h : S → ℝ) (c : ℝ)
    (hbdd : ∀ x, c ≤ h x)
    (hdrift : ∀ x, x ∉ A →
      Summable (fun y ↦ (κ x).real {y} * h y) ∧ ∑' y, (κ x).real {y} * h y ≤ h x)
    (hcoerc : ∀ M : ℝ, {x | h x ≤ M}.Finite) (x₀ : S) :
    κ.IsRecurrent x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  refine isRecurrent_of_lyapunov_real κ A hA (fun x ↦ h x - c)
    (fun x ↦ sub_nonneg.mpr (hbdd x)) ?_ ?_ x₀
  · intro x hx
    obtain ⟨hsumm, hle⟩ := hdrift x hx
    have h1 : ∑' y : S, κ x {y} = 1 := by
      have hind := Measure.tsum_indicator_apply_singleton (κ x) Set.univ MeasurableSet.univ
      simp only [Set.indicator_univ, measure_univ] at hind
      exact hind
    have hsumm_p : Summable (fun y : S ↦ (κ x).real {y}) :=
      ENNReal.summable_toReal (by rw [h1]; exact ENNReal.one_ne_top)
    have hprob_tsum : ∑' y : S, (κ x).real {y} = 1 := by
      have hof : ENNReal.ofReal (∑' y : S, (κ x).real {y}) = 1 := by
        rw [ENNReal.ofReal_tsum_of_nonneg (f := fun y : S ↦ (κ x).real {y})
          (fun _ ↦ ENNReal.toReal_nonneg) hsumm_p]
        have hconv : ∀ y : S, ENNReal.ofReal ((κ x).real {y}) = κ x {y} := fun y ↦ by
          rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (κ x) {y})]
        simp_rw [hconv]
        exact h1
      simpa only [ENNReal.ofReal_one, ENNReal.ofReal_eq_one] using hof
    have hsumm_c : Summable (fun y : S ↦ (κ x).real {y} * c) := hsumm_p.mul_right c
    have hfun : (fun y : S ↦ (κ x).real {y} * (h y - c)) =
        (fun y : S ↦ (κ x).real {y} * h y - (κ x).real {y} * c) :=
      funext fun y ↦ mul_sub _ _ _
    rw [hfun]
    refine ⟨hsumm.sub hsumm_c, ?_⟩
    rw [hsumm.tsum_sub hsumm_c, tsum_mul_right, hprob_tsum, one_mul]
    exact sub_le_sub_right hle c
  · intro M
    have heq : {x | h x - c ≤ M} = {x | h x ≤ M + c} := by
      ext x; simp
    rw [heq]
    exact hcoerc (M + c)

end LyapunovRecurrence

/-! ### 3. Nontrivial application and sharpness witnesses -/

section Witnesses

/-- **Positive `[Nontrivial]` application on `ℤ`**: the Foster–Lyapunov recurrence criterion with
`A = {0}` and `h k = |k|` implies recurrence of the symmetric nearest-neighbor walk on `ℤ`. -/
theorem isRecurrent_symmetric_integerWalk_of_lyapunov (x : ℤ) :
    (integerWalk ⟨1 / 2, by constructor <;> norm_num⟩).IsRecurrent x := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have : Kernel.IsIrreducible Measure.count (integerWalk p) :=
    (integerWalk_isIrreducible_iff p).2 ⟨by norm_num [p], by norm_num [p]⟩
  refine isRecurrent_of_lyapunov_real (integerWalk p) ({0} : Set ℤ) (Set.finite_singleton 0)
    (fun k : ℤ ↦ (k.natAbs : ℝ)) (fun _ ↦ Nat.cast_nonneg _) ?_ ?_ x
  · intro k hk
    have hk0 : k ≠ 0 := by simpa using hk
    have hzero : ∀ y : ℤ, y ≠ k + 1 → y ≠ k - 1 → (integerWalk p k).real {y} = 0 :=
      fun y h1 h2 ↦ by
        rw [Measure.real_def, integerWalk_apply, bernoulliMeasure_def, add_apply, smul_apply,
          smul_apply, Measure.dirac_apply' _ (measurableSet_singleton y),
          Measure.dirac_apply' _ (measurableSet_singleton y),
          Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h1.symm),
          Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h2.symm),
          smul_zero, smul_zero, add_zero, ENNReal.toReal_zero]
    have hsumm : Summable (fun y : ℤ ↦ (integerWalk p k).real {y} * (y.natAbs : ℝ)) :=
      summable_of_ne_finset_zero (s := ({k + 1, k - 1} : Finset ℤ)) fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        rw [hzero y hy.1 hy.2, zero_mul]
    refine ⟨hsumm, ?_⟩
    rw [tsum_eq_sum (s := ({k + 1, k - 1} : Finset ℤ)) fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [hzero y hy.1 hy.2, zero_mul]]
    rw [Finset.sum_pair (by omega : k + 1 ≠ k - 1)]
    have h1 : (integerWalk p k).real {k + 1} = 1 / 2 := by
      rw [Measure.real_def, integerWalk_apply_add_one]
      have hp_val : (p : ℝ) = 1 / 2 := rfl
      rw [hp_val, ENNReal.toReal_ofReal (by norm_num)]
    have h2 : (integerWalk p k).real {k - 1} = 1 / 2 := by
      rw [Measure.real_def, integerWalk_apply_sub_one]
      have hp_val : (1 : ℝ) - (p : ℝ) = 1 / 2 := by norm_num [p]
      rw [hp_val, ENNReal.toReal_ofReal (by norm_num)]
    rw [h1, h2]
    have hnat : ((k + 1).natAbs : ℝ) + ((k - 1).natAbs : ℝ) = 2 * (k.natAbs : ℝ) := by
      exact_mod_cast (by omega : (k + 1).natAbs + (k - 1).natAbs = 2 * k.natAbs)
    linarith
  · intro M
    refine (Set.finite_Icc (-(⌈M⌉₊ : ℤ)) (⌈M⌉₊ : ℤ)).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hk ⊢
    have hnat : k.natAbs ≤ ⌈M⌉₊ := by
      exact_mod_cast hk.trans (Nat.le_ceil M)
    omega

/-- **Sharpness witness (coercivity cannot be omitted)**: on `ℤ`, the biased walk
`integerWalk (2 / 3)` is irreducible and transient, yet the constant function `h k = 1` is finite
and satisfies non-positive drift everywhere (outside `{0}`), failing only coercivity. -/
theorem exists_superharmonic_noncoercive_transient_integerWalk :
    ∃ (κ : Kernel ℤ ℤ) (_ : IsMarkovKernel κ) (_ : κ.IsIrreducible Measure.count)
      (h : ℤ → ℝ≥0∞),
      (∀ k, h k ≠ ∞) ∧ (∀ k, κ.transitionOp h k ≤ h k) ∧ ∀ k, κ.IsTransient k := by
  let p : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  have hirr : Kernel.IsIrreducible Measure.count (integerWalk p) :=
    (integerWalk_isIrreducible_iff p).2 ⟨by norm_num [p], by norm_num [p]⟩
  refine ⟨integerWalk p, inferInstance, hirr, fun _ ↦ 1, fun _ ↦ ENNReal.one_ne_top,
    fun k ↦ by simp, fun k ↦ (integerWalk_isTransient_iff p k).2 (by norm_num [p])⟩

end Witnesses

end ProbabilityTheory.Kernel
