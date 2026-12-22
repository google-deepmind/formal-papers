module

public import PaperLib.Combinatorics.HypergraphRegularity.LoebApproximation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.HypergraphRegularity.LoebFubini

/-!
# Conditional Independence in Loeb Product Spaces

This module proves the **Conditional Independence Theorem** (`integral_mul_prod_eq_condExp`) in
Loeb product spaces: for any coordinate set `e`, bounded `coordSigma e`-measurable `f`, and
finitely many bounded `coordSigma (S i)`-measurable functions `g i` with `¬ (e ⊆ S i)`, replacing
`f` by its conditional expectation `μ[f | lowerSigma e]` preserves `∫ f * ∏ g i dμ`.

## Main declarations

* `HypergraphRegularity.Loeb.unitCondExp`: `[0, 1]`-clamped version of
  `(loebMeasure hN)[f | lowerSigma e]`.
* `HypergraphRegularity.Loeb.integral_mul_prod_eq_condExp`: conditional independence under the
  Loeb measure, factored onto `LoebProduct.loeb_integral_mul_eq_condExp_mul_of_measurePreserving`.
-/

open Set Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace HypergraphRegularity.Loeb

/-! ### Section 1: Clamped Conditional Expectation and Algebraic Helpers -/

public section

/-- Every trim of a probability measure to a sub-$\sigma$-algebra is a finite measure. -/
theorem isFiniteMeasure_trim_loeb {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {m : MeasurableSpace (UltraSpace k N)} (hm : m ≤ instMeasurableSpaceUltraSpace) :
    @IsFiniteMeasure (UltraSpace k N) m ((loebMeasure hN).trim hm) := by
  constructor
  rw [trim_measurableSet_eq hm MeasurableSet.univ]
  exact measure_lt_top _ _

/-- The `[0, 1]`-clamped conditional expectation of `f` given `lowerSigma e`. -/
noncomputable def unitCondExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) (f : UltraSpace k N → ℝ) (x : UltraSpace k N) : ℝ :=
  max 0 (min 1 (((loebMeasure hN)[f | lowerSigma e]) x))

theorem unitCondExp_mem_Icc {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) (f : UltraSpace k N → ℝ) (x : UltraSpace k N) :
    unitCondExp hN e f x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitCondExp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem measurable_unitCondExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) (f : UltraSpace k N → ℝ) :
    Measurable[lowerSigma e] (unitCondExp hN e f) := by
  have h1 : Measurable[lowerSigma e] ((loebMeasure hN)[f | lowerSigma e]) :=
    (stronglyMeasurable_condExp (μ := loebMeasure hN) (m := lowerSigma e) (f := f)).measurable
  exact measurable_const.max (measurable_const.min h1)

theorem unitCondExp_ae_eq_condExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) {f : UltraSpace k N → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    unitCondExp hN e f =ᵐ[loebMeasure hN] (loebMeasure hN)[f | lowerSigma e] := by
  have h0 : 0 ≤ᵐ[loebMeasure hN] (loebMeasure hN)[f | lowerSigma e] :=
    condExp_nonneg (Eventually.of_forall fun x ↦ (hf x).1)
  have h1 : ∀ᵐ x ∂(loebMeasure hN), ((loebMeasure hN)[f | lowerSigma e]) x ≤ 1 :=
    condExp_le_nonneg_const zero_le_one (Eventually.of_forall fun x ↦ (hf x).2)
  filter_upwards [h0, h1] with x hx0 hx1
  simp only [Pi.zero_apply] at hx0
  unfold unitCondExp
  rw [min_eq_right hx1, max_eq_right hx0]

theorem setIntegral_unitCondExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) {f : UltraSpace k N → ℝ}
    (hf_int : Integrable f (loebMeasure hN)) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {U : Set (UltraSpace k N)} (hU : MeasurableSet[lowerSigma e] U) :
    ∫ x in U, unitCondExp hN e f x ∂(loebMeasure hN) = ∫ x in U, f x ∂(loebMeasure hN) := by
  have _ : IsFiniteMeasure ((loebMeasure hN).trim (lowerSigma_le_ambient e)) :=
    isFiniteMeasure_trim_loeb hN (lowerSigma_le_ambient e)
  rw [setIntegral_congr_ae (lowerSigma_le_ambient e U hU)
    ((unitCondExp_ae_eq_condExp hN e hf_mem).mono fun _ hx _ ↦ hx)]
  exact setIntegral_condExp (lowerSigma_le_ambient e) hf_int hU

/-- Product telescoping inequality for numbers in `[-1, 1]`. -/
theorem abs_prod_sub_prod_le {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, |a i| ≤ 1) (hb : ∀ i ∈ I, |b i| ≤ 1) :
    |∏ i ∈ I, a i - ∏ i ∈ I, b i| ≤ ∑ i ∈ I, |a i - b i| := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hpa : |∏ i ∈ s, a i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _)
        (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
    have hbx : |b x| ≤ 1 := hb x (Finset.mem_insert_self x s)
    have hih : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| :=
      ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
    calc |(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a x - b x) * ∏ i ∈ s, a i| + |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s, a i| + |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * 1 + 1 * ∑ i ∈ s, |a i - b i| :=
          add_le_add (mul_le_mul_of_nonneg_left hpa (abs_nonneg _))
            (mul_le_mul hbx hih (abs_nonneg _) zero_le_one)
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := by ring

/-- Finite maximizing-slice lemma: averaging an `e`-dependent function over an intersection of
`S i`-dependent sets is bounded in absolute value by averaging over an intersection of
`(S i ∩ e)`-dependent sets. -/
lemma fin_max_slice_abs_le {k n : ℕ} (hn : 0 < n) (e : Finset (Fin k))
    {ι : Type*} (S : ι → Finset (Fin k))
    (A : ι → Set (Fin k → Fin n)) (hA : ∀ i, IsDep (S i) (A i))
    (h : (Fin k → Fin n) → ℝ)
    (hh : ∀ x y, (∀ j ∈ e, x j = y j) → h x = h y) :
    ∃ U : ι → Set (Fin k → Fin n),
      (∀ i, IsDep (S i ∩ e) (U i)) ∧
      |∑ x : Fin k → Fin n, h x * (⋂ i, A i).indicator (fun _ ↦ (1 : ℝ)) x| ≤
        |∑ x : Fin k → Fin n, h x * (⋂ i, U i).indicator (fun _ ↦ (1 : ℝ)) x| := by
  classical
  let R : Finset (Fin k) := Finset.univ \ e
  let eSplit : (Fin k → Fin n) ≃ (e → Fin n) × (R → Fin n) :=
    { toFun := fun x ↦ (fun j ↦ x j.val, fun j ↦ x j.val)
      invFun := fun ⟨y, z⟩ j ↦
        if hj : j ∈ e then y ⟨j, hj⟩
        else z ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      left_inv := fun x ↦ by
        funext j
        by_cases hj : j ∈ e <;> simp [hj]
      right_inv := fun ⟨y, z⟩ ↦ by
        refine Prod.ext ?_ ?_
        · funext ⟨j, hj⟩; simp [hj]
        · funext ⟨j, hj⟩
          have hnot : j ∉ e := (Finset.mem_sdiff.mp hj).2
          simp [hnot] }
  let Φ : (R → Fin n) → ℝ := fun z ↦
    ∑ y : e → Fin n, h (eSplit.symm (y, z)) *
      (⋂ i, A i).indicator (fun _ ↦ (1 : ℝ)) (eSplit.symm (y, z))
  have hneR : (Finset.univ : Finset (R → Fin n)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨z₀, _, hz₀⟩ := Finset.exists_max_image (Finset.univ : Finset (R → Fin n))
    (fun z ↦ |Φ z|) hneR
  let U : ι → Set (Fin k → Fin n) := fun i ↦ {x | eSplit.symm ((eSplit x).1, z₀) ∈ A i}
  refine ⟨U, ?_, ?_⟩
  · intro i x x' hxx'
    apply hA i
    intro j hjS
    by_cases hje : j ∈ e
    · simp only [eSplit, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hje, ↓reduceDIte]
      exact hxx' j (Finset.mem_inter.mpr ⟨hjS, hje⟩)
    · simp only [eSplit, Equiv.coe_fn_symm_mk, hje, ↓reduceDIte]
  · have hlhs : ∑ x : Fin k → Fin n, h x * (⋂ i, A i).indicator (fun _ ↦ (1 : ℝ)) x =
        ∑ z : R → Fin n, Φ z := by
      rw [← Equiv.sum_comp eSplit.symm]
      rw [Fintype.sum_prod_type_right]
    have hrhs : ∑ x : Fin k → Fin n, h x * (⋂ i, U i).indicator (fun _ ↦ (1 : ℝ)) x =
        (Fintype.card (R → Fin n) : ℝ) * Φ z₀ := by
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type_right]
      have hconst : ∀ z : R → Fin n,
          (∑ y : e → Fin n, h (eSplit.symm (y, z)) *
            (⋂ i, U i).indicator (fun _ ↦ (1 : ℝ)) (eSplit.symm (y, z))) = Φ z₀ := by
        intro z
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hh_eq : h (eSplit.symm (y, z)) = h (eSplit.symm (y, z₀)) := by
          apply hh
          intro j hj
          simp [eSplit, hj]
        have hmem_iff : eSplit.symm (y, z) ∈ ⋂ i, U i ↔ eSplit.symm (y, z₀) ∈ ⋂ i, A i := by
          simp only [Set.mem_iInter, U, Set.mem_ofPred_eq]
          have h1 : (eSplit (eSplit.symm (y, z))).1 = y := by simp
          rw [h1]
        rw [hh_eq]
        by_cases hm : eSplit.symm (y, z₀) ∈ ⋂ i, A i
        · simp [hmem_iff.mpr hm, hm]
        · simp [mt hmem_iff.mp hm, hm]
      simp_rw [hconst]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs, hrhs, abs_mul,
      abs_of_nonneg (a := (Fintype.card (R → Fin n) : ℝ)) (Nat.cast_nonneg _)]
    calc |∑ z : R → Fin n, Φ z|
        ≤ ∑ z : R → Fin n, |Φ z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z : R → Fin n, |Φ z₀| := Finset.sum_le_sum fun z _ ↦ hz₀ z (Finset.mem_univ z)
      _ = (Fintype.card (R → Fin n) : ℝ) * |Φ z₀| := by simp [Finset.sum_const, nsmul_eq_mul]

end

/-! ### Section 2: Bridge to `LoebProduct.FullSpace` and Conditional Independence -/

private lemma ultraFilter_le_atTop : (ultraFilter : Filter ℕ) ≤ Filter.atTop :=
  Filter.hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop

private abbrev loebV (k : ℕ) (N : ℕ → ℕ) : ℕ → Fin k → Type := fun n _ ↦ Fin (N n)

private def toUltraSpace {k : ℕ} {N : ℕ → ℕ}
    (ω : LoebProduct.FullSpace (loebV k N) ultraFilter) : UltraSpace k N :=
  ultraMk (fun n i ↦ ω.atStage n ⟨i, Finset.mem_univ i⟩)

private lemma toUltraSpace_preimage_internalSet {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {S : Finset (Fin k)} {A : ∀ n, Set (Fin k → Fin (N n))} (hA : ∀ n, IsDep S (A n)) :
    toUltraSpace ⁻¹' internalSet A =
      LoebProduct.projFull (loebV k N) ultraFilter S ⁻¹'
        LoebProduct.intSet (loebV k N) ultraFilter S
          (fun n ↦ {t | (fun i ↦ if hi : i ∈ S then t ⟨i, hi⟩ else ⟨0, hN n⟩) ∈ A n}) := by
  ext ω
  simp only [Set.mem_preimage, toUltraSpace, ultraMk_mem_internalSet,
    LoebProduct.mem_intSet, LoebProduct.projFull_atStage, LoebProduct.projCoord, Set.mem_ofPred_eq]
  refine eventually_congr (Eventually.of_forall fun n ↦ ?_)
  apply hA n
  intro i hi
  simp [hi]

private lemma toUltraSpace_preimage_internalSet_univ {k : ℕ} {N : ℕ → ℕ}
    (A : ∀ n, Set (Fin k → Fin (N n))) :
    toUltraSpace ⁻¹' internalSet A =
      LoebProduct.intSet (loebV k N) ultraFilter Finset.univ
        (fun n ↦ {t | (fun i ↦ t ⟨i, Finset.mem_univ i⟩) ∈ A n}) := by
  ext ω
  simp only [Set.mem_preimage, toUltraSpace, ultraMk_mem_internalSet,
    LoebProduct.mem_intSet, Set.mem_ofPred_eq, Filter.eventually_iff]
  rfl

private lemma measurePreserving_toUltraSpace {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) :
    let _ : ∀ n t, Nonempty (loebV k N n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
    MeasurePreserving (toUltraSpace (k := k) (N := N))
      (LoebProduct.loebFullMeasure (loebV k N) ultraFilter ultraFilter_le_atTop)
      (loebMeasure hN) := by
  let inst : ∀ n t, Nonempty (loebV k N n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  have hgen : instMeasurableSpaceUltraSpace (k := k) (N := N) =
      MeasurableSpace.generateFrom (internalAlgebra Finset.univ) := by
    rw [← coordSigma_univ, coordSigma_eq_generateFrom]
  have hm : Measurable (toUltraSpace (k := k) (N := N)) := by
    rw [show (instMeasurableSpaceUltraSpace : MeasurableSpace (UltraSpace k N)) =
        MeasurableSpace.generateFrom (internalAlgebra Finset.univ) from hgen]
    refine measurable_generateFrom ?_
    rintro _ ⟨A, _, rfl⟩
    rw [toUltraSpace_preimage_internalSet_univ]
    exact LoebProduct.measurableSet_of_isInternal _ _ Finset.univ
      (LoebProduct.isInternal_intSet _ _ _ _)
  refine ⟨hm, ?_⟩
  symm
  refine MeasureTheory.ext_of_generate_finite (internalAlgebra Finset.univ) hgen
    (fun s hs t ht _ ↦ inter_mem_internalAlgebra hs ht) ?_ ?_
  · rintro _ ⟨A, _, rfl⟩
    let B : ∀ n, Set (LoebProduct.Coord (loebV k N) Finset.univ n) :=
      fun n ↦ {t | (fun i ↦ t ⟨i, Finset.mem_univ i⟩) ∈ A n}
    have hpre : toUltraSpace ⁻¹' internalSet A =
        LoebProduct.intSet (loebV k N) ultraFilter Finset.univ B :=
      toUltraSpace_preimage_internalSet_univ A
    rw [Measure.map_apply hm (measurableSet_of_mem_internalAlgebra (mem_internalAlgebra_univ A)),
      hpre, LoebProduct.loebFullMeasure,
      LoebProduct.loebMeasure_intSet (loebV k N) ultraFilter ultraFilter_le_atTop Finset.univ B,
      loebMeasure_internalSet hN]
    congr 1
    have hfin : ∀ n, LoebProduct.finProb (loebV k N) Finset.univ n (B n) = finProb (A n) := by
      intro n
      let e : (Fin k → Fin (N n)) ≃ LoebProduct.Coord (loebV k N) Finset.univ n :=
        { toFun := fun x t ↦ x t.val
          invFun := fun t i ↦ t ⟨i, Finset.mem_univ i⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcard_eq : (B n).ncard = (A n).ncard := by
        have hpre_e : e ⁻¹' B n = A n := rfl
        have himg : e '' (A n) = B n := by
          rw [← hpre_e, Set.image_preimage_eq _ e.surjective]
        rw [← himg, Set.ncard_image_of_injective _ e.injective]
      have hdom : Fintype.card (LoebProduct.Coord (loebV k N) Finset.univ n) = (N n) ^ k := by
        rw [Fintype.card_congr e.symm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [LoebProduct.finProb_eq_div, finProb_def, hcard_eq, hdom, Nat.cast_pow]
    change limUnder (ultraFilter : Filter ℕ) (fun n ↦ finProb (A n)) =
      LoebProduct.ultralimIcc ultraFilter
        (fun n ↦ LoebProduct.finProb (loebV k N) Finset.univ n (B n))
    simp_rw [hfin]
    rfl
  · simp [Measure.map_apply hm MeasurableSet.univ]

private lemma comap_coordSigma_le_subSigma {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (S : Finset (Fin k)) :
    let _ : ∀ n t, Nonempty (loebV k N n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
    (coordSigma S).comap (toUltraSpace (k := k) (N := N)) ≤
      LoebProduct.subSigma (loebV k N) ultraFilter S := by
  let _ : ∀ n t, Nonempty (loebV k N n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  rw [coordSigma_eq_generateFrom, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  rw [toUltraSpace_preimage_internalSet hN hA]
  exact LoebProduct.measurableSet_subSigma_of_isInternal (loebV k N) ultraFilter S
    (LoebProduct.isInternal_intSet _ _ _ _)

private lemma comap_lowerSigma_le_ssubSigma {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) :
    let _ : ∀ n t, Nonempty (loebV k N n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
    (lowerSigma e).comap (toUltraSpace (k := k) (N := N)) ≤
      LoebProduct.ssubSigma (loebV k N) ultraFilter e := by
  let _ : ∀ n t, Nonempty (loebV k N n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  rw [lowerSigma_eq_generateFrom, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨_, hE, rfl⟩
  rw [Set.mem_iUnion₂] at hE
  rcases hE with ⟨s, hs, ⟨A, hA, rfl⟩⟩
  rw [toUltraSpace_preimage_internalSet hN hA]
  exact LoebProduct.subSigma_le_ssubSigma (loebV k N) ultraFilter (Finset.mem_ssubsets.mp hs) _
    (LoebProduct.measurableSet_subSigma_of_isInternal (loebV k N) ultraFilter s
      (LoebProduct.isInternal_intSet _ _ _ _))

private lemma rawSsubSigma_le_comap_lowerSigma {k : ℕ} {N : ℕ → ℕ} (e : Finset (Fin k)) :
    LoebProduct.rawSsubSigma (loebV k N) ultraFilter e ≤
      (lowerSigma e).comap (toUltraSpace (k := k) (N := N)) := by
  refine iSup₂_le fun s hs ↦ MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨B, rfl⟩
  let A : ∀ n, Set (Fin k → Fin (N n)) := fun n ↦ {y | (fun t : s ↦ y t.val) ∈ B n}
  have hA : ∀ n, IsDep s (A n) := fun n x y hxy ↦ by
    have hfun : (fun t : s ↦ x t.val) = (fun t : s ↦ y t.val) := funext fun t ↦ hxy t.val t.property
    simp only [A, Set.mem_ofPred_eq, hfun]
  have hpre : LoebProduct.projFull (loebV k N) ultraFilter s ⁻¹'
      LoebProduct.intSet (loebV k N) ultraFilter s B = toUltraSpace ⁻¹' internalSet A := by
    ext ω
    simp only [Set.mem_preimage, LoebProduct.mem_intSet, LoebProduct.projFull_atStage,
      toUltraSpace, ultraMk_mem_internalSet, A, Set.mem_ofPred_eq, Filter.eventually_iff]
    rfl
  rw [hpre]
  exact ⟨internalSet A, coordSigma_le_lowerSigma (Finset.mem_ssubsets.mp hs) _
    (measurableSet_coordSigma_of_mem_internalAlgebra ⟨A, hA, rfl⟩), rfl⟩

public section

/-- Conditional Independence Theorem: for any `e`, bounded `coordSigma e`-measurable `f`, and
finitely many bounded `coordSigma (S i)`-measurable functions `g i` (`¬ (e ⊆ S i)`), replacing
`f` by `μ[f | lowerSigma e]` preserves `∫ f * ∏ g i dμ`. -/
theorem integral_mul_prod_eq_condExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {e : Finset (Fin k)} {f : UltraSpace k N → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : Measurable[coordSigma e] f) (hf_bdd : ∀ x, |f x| ≤ B)
    {ι : Type*} [Fintype ι] {S : ι → Finset (Fin k)} (hS : ∀ i, ¬ (e ⊆ S i))
    {g : ι → UltraSpace k N → ℝ}
    (hg_meas : ∀ i, Measurable[coordSigma (S i)] (g i))
    (hg_bdd : ∀ i x, |g i x| ≤ 1) :
    ∫ x, f x * ∏ i : ι, g i x ∂(loebMeasure hN) =
      ∫ x, ((loebMeasure hN)[f | lowerSigma e] x) * ∏ i : ι, g i x ∂(loebMeasure hN) := by
  let _ := hB
  let _ : ∀ n t, Nonempty (loebV k N n t) := fun n _ ↦ ⟨⟨0, hN n⟩⟩
  have hmp := measurePreserving_toUltraSpace (k := k) hN
  have h_ae : ∀ E, MeasurableSet[LoebProduct.ssubSigma (loebV k N) ultraFilter e] E →
      ∃ E₀, MeasurableSet[(lowerSigma e).comap toUltraSpace] E₀ ∧
        LoebProduct.loebFullMeasure (loebV k N) ultraFilter ultraFilter_le_atTop (symmDiff E E₀) =
          0 :=
    fun _ hE ↦ LoebProduct.exists_comap_ssubSigma_ae_eq_of_raw_le (loebV k N) ultraFilter
      ultraFilter_le_atTop (rawSsubSigma_le_comap_lowerSigma e) hE
  have hEq := LoebProduct.loeb_integral_mul_eq_condExp_mul_of_measurePreserving
    (loebV k N) ultraFilter ultraFilter_le_atTop hmp e
    (coordSigma_le_ambient e) (lowerSigma_le_ambient e)
    (comap_coordSigma_le_subSigma hN e) (comap_lowerSigma_le_ssubSigma hN e) h_ae
    Finset.univ S (fun i ↦ coordSigma (S i)) (fun i _ ↦ coordSigma_le_ambient (S i))
    (fun i _ ↦ comap_coordSigma_le_subSigma hN (S i)) (fun i _ ↦ hS i)
    hf_meas ⟨B, hf_bdd⟩ (fun i _ ↦ hg_meas i) (fun i _ ↦ ⟨1, hg_bdd i⟩)
  simpa using hEq

/-- Orthogonal vanishing against intersections of internal sets not containing `e`. -/
lemma setIntegral_eq_zero_of_ortho_lowerSigma {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {e : Finset (Fin k)} {h : UltraSpace k N → ℝ} {B : ℝ} (hB : 0 < B)
    (hh_meas : Measurable[coordSigma e] h) (hh_bdd : ∀ x, |h x| ≤ B)
    (hh_ortho : ∀ U, MeasurableSet[lowerSigma e] U → ∫ x in U, h x ∂(loebMeasure hN) = 0)
    {ι : Type*} [Finite ι] {S : ι → Finset (Fin k)} (hS : ∀ i, ¬ (e ⊆ S i))
    {A : ι → Set (UltraSpace k N)} (hA : ∀ i, A i ∈ internalAlgebra (S i)) :
    ∫ x in ⋂ i, A i, h x ∂(loebMeasure hN) = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let μ : Measure (UltraSpace k N) := loebMeasure hN
  have hh_m : Measurable h := hh_meas.mono (coordSigma_le_ambient e) le_rfl
  have hh_int : Integrable h μ :=
    Integrable.of_bound hh_m.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hh_bdd x)
  have hA_meas : MeasurableSet (⋂ i, A i) :=
    MeasurableSet.iInter fun i ↦ measurableSet_of_mem_internalAlgebra (hA i)
  let g : ι → UltraSpace k N → ℝ := fun i x ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) x
  have hg_meas : ∀ i, Measurable[coordSigma (S i)] (g i) := fun i ↦
    measurable_const.indicator (measurableSet_coordSigma_of_mem_internalAlgebra (hA i))
  have hg_bdd : ∀ i x, |g i x| ≤ 1 := fun i x ↦ by
    by_cases hx : x ∈ A i <;> simp [g, hx]
  have hpt : ∀ x, (⋂ i, A i).indicator h x = h x * ∏ i : ι, g i x := by
    intro x
    by_cases hx : x ∈ ⋂ i, A i
    · have hprod : ∏ i : ι, g i x = 1 :=
        Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (Set.mem_iInter.mp hx i) _
      rw [Set.indicator_of_mem hx, hprod, mul_one]
    · have hx' := hx
      simp only [Set.mem_iInter, not_forall] at hx'
      obtain ⟨i, hi⟩ := hx'
      have hprod : ∏ i : ι, g i x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
      rw [Set.indicator_of_notMem hx, hprod, mul_zero]
  have hce0 : μ[h | lowerSigma e] =ᵐ[μ] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (lowerSigma_le_ambient e) hh_int
      (fun _ _ _ ↦ integrableOn_zero) ?_ aestronglyMeasurable_zero).symm
    intro U hU _
    simp only [integral_zero]
    exact (hh_ortho U hU).symm
  rw [← integral_indicator hA_meas]
  simp_rw [hpt]
  rw [integral_mul_prod_eq_condExp hN hB hh_meas hh_bdd hS hg_meas hg_bdd]
  have hint0 : ∫ _ : UltraSpace k N, (0 : ℝ) ∂μ = 0 := by simp
  exact (integral_congr_ae (hce0.mono fun x hx ↦ by rw [hx, Pi.zero_apply, zero_mul])).trans hint0

/-- Unit-clamped version of `integral_mul_prod_eq_condExp` for `[0, 1]`-valued functions. -/
theorem integral_mul_prod_eq_unitCondExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {e : Finset (Fin k)} {f : UltraSpace k N → ℝ}
    (hf_meas : Measurable[coordSigma e] f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {ι : Type*} [Fintype ι] {S : ι → Finset (Fin k)} (hS : ∀ i, ¬ (e ⊆ S i))
    {g : ι → UltraSpace k N → ℝ}
    (hg_meas : ∀ i, Measurable[coordSigma (S i)] (g i))
    (hg_bdd : ∀ i x, |g i x| ≤ 1) :
    ∫ x, f x * ∏ i : ι, g i x ∂(loebMeasure hN) =
      ∫ x, unitCondExp hN e f x * ∏ i : ι, g i x ∂(loebMeasure hN) := by
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2
  rw [integral_mul_prod_eq_condExp hN zero_lt_one hf_meas hf_bdd hS hg_meas hg_bdd]
  exact integral_congr_ae
    ((unitCondExp_ae_eq_condExp hN e hf_mem).symm.mono fun x hx ↦ by dsimp only; rw [hx])

end

end HypergraphRegularity.Loeb
