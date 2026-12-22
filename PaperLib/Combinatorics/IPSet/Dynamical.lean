module

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Combinatorics.IPSet.Multiplicative
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Dynamical `IP*` Sets of Measure-Preserving Semigroup Actions

This module formalizes dynamical `IP*`-sets (Hindman--Strauss Definition 19.34), their closure and
finite-measure equivalence properties, itinerary-factor universe invariance on commutative
semigroups, quantitative `IP_r*` / `IP*` inclusion, and Hindman--Strauss Theorem 19.35 on the
self-shift property of dynamical `IP*`-sets:

1. **Dynamical `IP*`-sets (`Set.IsDynamicalIPStar`, `Set.IsAddDynamicalIPStar`)**:
   Defined on any semigroup `S : Type u` (and additively on any `AddSemigroup S`) with ambient
   probability-space universe `w` via probability-preserving measurable left actions
   `T : S → X → X` (`∀ s t x, T (s * t) x = T s (T t x)`) and measurable sets `E` of nonzero
   measure (`{s | μ (E ∩ T s ⁻¹' E) ≠ 0} ⊆ C`).
2. **Closure, finite-measure equivalence, and universe invariance**:
   `Set.isDynamicalIPStar_univ`, `Set.IsDynamicalIPStar.mono`, `Set.IsDynamicalIPStar.inter` (via
   product probability actions), equivalence with nonzero finite-measure actions
   (`Set.isDynamicalIPStar_iff_exists_isFiniteMeasure`), and universe invariance on commutative
   semigroups (`Set.IsDynamicalIPStar.ulift`, `Set.isDynamicalIPStar_iff_max`,
   `Set.isDynamicalIPStar_iff_zero`) via measurable itinerary pushforwards to `WithOne S → Bool`.
3. **Quantitative `IP_r*` inclusion and self-shift closure**:
   - `MeasureTheory.isMulIPrStar_semigroupReturnTimes`: `{s | μ (E ∩ T s ⁻¹' E) ≠ 0}` is a
     multiplicative `IP_r*`-set for `r = ⌊1 / μ.real E⌋₊ + 1` on any (not necessarily commutative)
     semigroup `S`.
   - `Set.IsDynamicalIPStar.exists_isMulIPrStar`, `Set.IsDynamicalIPStar.isMulIPStar`,
     `Set.IsDynamicalIPStar.isInjMulIPStar`, and `Set.not_isDynamicalIPStar_empty`.
   - Hindman--Strauss Theorem 19.35 (`Set.IsDynamicalIPStar.exists_subset_forall_leftPreimageSet`
     and `Set.IsDynamicalIPStar.isDynamicalIPStar_setOf_leftPreimageSet`): every dynamical
     `IP*`-set `B` contains a dynamical `IP*`-set `C ⊆ B` such that `Set.leftPreimageSet s C` (and
     hence `Set.leftPreimageSet s B`) is a dynamical `IP*`-set for every `s ∈ C`.

## Main declarations

- `Set.IsDynamicalIPStar`, `Set.IsAddDynamicalIPStar`, `Set.isDynamicalIPStar_def`,
  `Set.isDynamicalIPStar_iff`, `Set.isAddDynamicalIPStar_def`, `Set.isAddDynamicalIPStar_iff`.
- `Set.IsDynamicalIPStar.mono`, `Set.isDynamicalIPStar_univ`, `Set.IsDynamicalIPStar.inter`,
  `Set.isDynamicalIPStar_iff_exists_isFiniteMeasure`, `Set.IsDynamicalIPStar.ulift`,
  `Set.isDynamicalIPStar_iff_max`, `Set.isDynamicalIPStar_iff_zero`.
- `MeasureTheory.isMulIPrStar_semigroupReturnTimes`,
  `Set.IsDynamicalIPStar.exists_isMulIPrStar`, `Set.IsDynamicalIPStar.isMulIPStar`,
  `Set.IsDynamicalIPStar.isInjMulIPStar`, `Set.not_isDynamicalIPStar_empty`.
- `Set.IsDynamicalIPStar.exists_subset_forall_leftPreimageSet`,
  `Set.IsDynamicalIPStar.isDynamicalIPStar_setOf_leftPreimageSet`.

## References

* Pintu Debnath, Sayan Goswami, *Combined exponential patterns in multiplicative $IP^{\star}$
  sets*, arXiv:2310.18873 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Finset

/-! ### 1. Definition, closure properties, and finite-measure equivalence -/

namespace Set

section Semigroup

universe w u
variable {S : Type u} [Semigroup S]

/-- Hindman--Strauss Definition 19.34: a subset `C : Set S` of a semigroup `S : Type u` is a
*dynamical `IP*`-set* (with probability-space universe `w`) if there exist a probability space
`(X : Type w, μ)`, a family of `μ`-preserving measurable transformations `T : S → X → X`
satisfying the left-action identity `∀ s t x, T (s * t) x = T s (T t x)`, and a measurable set
`E : Set X` with `μ E ≠ 0` such that `{s : S | μ (E ∩ T s ⁻¹' E) ≠ 0} ⊆ C`. -/
@[to_additive IsAddDynamicalIPStar
  /-- Additive counterpart of `Set.IsDynamicalIPStar`: `C : Set S` is an additive dynamical
  `IP*`-set if it contains `{s : S | μ (E ∩ T s ⁻¹' E) ≠ 0}` for a probability-preserving additive
  left semigroup action `T (s + t) x = T s (T t x)` and measurable `E` with `μ E ≠ 0`. -/]
def IsDynamicalIPStar (C : Set S) : Prop :=
  ∃ (X : Type w) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
    (T : S → X → X),
    (∀ s : S, MeasurePreserving (T s) μ μ) ∧
    (∀ (s t : S) (x : X), T (s * t) x = T s (T t x)) ∧
    ∃ E : Set X, MeasurableSet E ∧ μ E ≠ 0 ∧ {s : S | μ (E ∩ T s ⁻¹' E) ≠ 0} ⊆ C

/-- Definitional equality for `Set.IsDynamicalIPStar`. -/
@[to_additive isAddDynamicalIPStar_def
  /-- Definitional equality for `Set.IsAddDynamicalIPStar`. -/]
theorem isDynamicalIPStar_def (C : Set S) :
    IsDynamicalIPStar.{w, u} C =
      (∃ (X : Type w) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (T : S → X → X),
        (∀ s : S, MeasurePreserving (T s) μ μ) ∧
        (∀ (s t : S) (x : X), T (s * t) x = T s (T t x)) ∧
        ∃ E : Set X, MeasurableSet E ∧ μ E ≠ 0 ∧ {s : S | μ (E ∩ T s ⁻¹' E) ≠ 0} ⊆ C) := rfl

/-- Unfolding equivalence for `Set.IsDynamicalIPStar`. -/
@[to_additive isAddDynamicalIPStar_iff, simp, grind =]
theorem isDynamicalIPStar_iff {C : Set S} :
    IsDynamicalIPStar.{w, u} C ↔
      ∃ (X : Type w) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (T : S → X → X),
        (∀ s : S, MeasurePreserving (T s) μ μ) ∧
        (∀ (s t : S) (x : X), T (s * t) x = T s (T t x)) ∧
        ∃ E : Set X, MeasurableSet E ∧ μ E ≠ 0 ∧ {s : S | μ (E ∩ T s ⁻¹' E) ≠ 0} ⊆ C := Iff.rfl

/-- Upward closure of `Set.IsDynamicalIPStar`. -/
@[to_additive
  /-- Upward closure of `Set.IsAddDynamicalIPStar`. -/]
theorem IsDynamicalIPStar.mono {A B : Set S}
    (hA : IsDynamicalIPStar.{w, u} A) (hAB : A ⊆ B) :
    IsDynamicalIPStar.{w, u} B := by
  obtain ⟨X, mX, μ, hprob, T, hmp, hact, E, hE, hμE, hsub⟩ := hA
  exact ⟨X, mX, μ, hprob, T, hmp, hact, E, hE, hμE, hsub.trans hAB⟩

/-- `Set.univ : Set S` is a dynamical `IP*`-set in every semigroup `S`. -/
@[to_additive isAddDynamicalIPStar_univ
  /-- `Set.univ : Set S` is an additive dynamical `IP*`-set in every additive semigroup `S`. -/]
theorem isDynamicalIPStar_univ : IsDynamicalIPStar.{w, u} (Set.univ : Set S) := by
  refine ⟨PUnit.{w + 1}, inferInstance, Measure.dirac PUnit.unit, inferInstance,
    fun _ ↦ id, fun _ ↦ MeasurePreserving.id _, fun _ _ _ ↦ rfl,
    Set.univ, MeasurableSet.univ, ?_, Set.subset_univ _⟩
  simp

/-- Binary intersection closure of `Set.IsDynamicalIPStar` via product probability systems. -/
@[to_additive
  /-- Binary intersection closure of `Set.IsAddDynamicalIPStar` via product probability
  systems. -/]
theorem IsDynamicalIPStar.inter {A B : Set S}
    (hA : IsDynamicalIPStar.{w, u} A) (hB : IsDynamicalIPStar.{w, u} B) :
    IsDynamicalIPStar.{w, u} (A ∩ B) := by
  obtain ⟨X₁, mX₁, μ₁, hprob₁, T₁, hmp₁, hact₁, E₁, hE₁, hμE₁, hsub₁⟩ := hA
  obtain ⟨X₂, mX₂, μ₂, hprob₂, T₂, hmp₂, hact₂, E₂, hE₂, hμE₂, hsub₂⟩ := hB
  refine ⟨X₁ × X₂, inferInstance, μ₁.prod μ₂, inferInstance,
    fun s ↦ Prod.map (T₁ s) (T₂ s), fun s ↦ (hmp₁ s).prod (hmp₂ s),
    fun s t z ↦ Prod.ext (hact₁ s t z.1) (hact₂ s t z.2),
    E₁ ×ˢ E₂, hE₁.prod hE₂, ?_, ?_⟩
  · rw [Measure.prod_prod]
    exact mul_ne_zero hμE₁ hμE₂
  · intro s hs
    rw [Set.mem_ofPred_eq] at hs
    have hprod_eq :
        (E₁ ×ˢ E₂) ∩ Prod.map (T₁ s) (T₂ s) ⁻¹' (E₁ ×ˢ E₂) =
          (E₁ ∩ T₁ s ⁻¹' E₁) ×ˢ (E₂ ∩ T₂ s ⁻¹' E₂) := by
      ext z
      simp [and_left_comm, and_assoc]
    rw [hprod_eq, Measure.prod_prod] at hs
    exact ⟨hsub₁ (left_ne_zero_of_mul hs), hsub₂ (right_ne_zero_of_mul hs)⟩

/-- Equivalence of `Set.IsDynamicalIPStar` with actions on arbitrary finite measure spaces `(X, ν)`
with `ν E ≠ 0` (normalizing `ν` by `(ν Set.univ)⁻¹`). -/
theorem isDynamicalIPStar_iff_exists_isFiniteMeasure {C : Set S} :
    IsDynamicalIPStar.{w, u} C ↔
      ∃ (X : Type w) (_ : MeasurableSpace X) (ν : Measure X) (_ : IsFiniteMeasure ν)
        (T : S → X → X),
        (∀ s : S, MeasurePreserving (T s) ν ν) ∧
        (∀ (s t : S) (x : X), T (s * t) x = T s (T t x)) ∧
        ∃ E : Set X, MeasurableSet E ∧ ν E ≠ 0 ∧ {s : S | ν (E ∩ T s ⁻¹' E) ≠ 0} ⊆ C := by
  constructor
  · rintro ⟨X, mX, μ, hprob, T, hmp, hact, E, hE, hμE, hsub⟩
    exact ⟨X, mX, μ, inferInstance, T, hmp, hact, E, hE, hμE, hsub⟩
  · rintro ⟨X, mX, ν, hfin, T, hmp, hact, E, hE, hνE, hsub⟩
    have hν_univ_ne_zero : ν Set.univ ≠ 0 :=
      fun h0 ↦ hνE (measure_mono_null (Set.subset_univ E) h0)
    have hν_univ_ne_top : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
    let c : ℝ≥0∞ := (ν Set.univ)⁻¹
    have hc_ne_zero : c ≠ 0 := ENNReal.inv_ne_zero.mpr hν_univ_ne_top
    let μ : Measure X := c • ν
    have hprob : IsProbabilityMeasure μ :=
      ⟨by simp [μ, c, ENNReal.inv_mul_cancel hν_univ_ne_zero hν_univ_ne_top]⟩
    have hmp_μ : ∀ s : S, MeasurePreserving (T s) μ μ := by
      intro s
      refine ⟨(hmp s).measurable, ?_⟩
      dsimp only [μ]
      rw [Measure.map_smul c (hmp s).measurable.aemeasurable, (hmp s).map_eq]
    refine ⟨X, mX, μ, hprob, T, hmp_μ, hact, E, hE, ?_, ?_⟩
    · simp only [μ, smul_apply, smul_eq_mul]
      exact mul_ne_zero hc_ne_zero hνE
    · intro s hs
      simp only [Set.mem_ofPred_eq, μ, smul_apply, smul_eq_mul] at hs
      exact hsub (right_ne_zero_of_mul hs)

end Semigroup

end Set

/-! ### 2. Quantitative `IP_r*` return-times theorem on arbitrary semigroups -/

namespace MeasureTheory

/-- On any semigroup `S` (not assumed commutative), if `T : S → X → X` is a `μ`-preserving left
action on a probability space `(X, μ)` and `E : Set X` is measurable with `μ E ≠ 0`, then
`{s : S | μ (E ∩ T s ⁻¹' E) ≠ 0}` is a multiplicative `IP_r*`-set in `S` at order
`r = ⌊1 / μ.real E⌋₊ + 1`. -/
@[to_additive isIPrStar_addSemigroupReturnTimes
  /-- On any additive semigroup `S`, if `T : S → X → X` is a `μ`-preserving additive left action
  on a probability space `(X, μ)` and `E : Set X` is measurable with `μ E ≠ 0`, then
  `{s : S | μ (E ∩ T s ⁻¹' E) ≠ 0}` is an additive `IP_r*`-set in `S` at order
  `r = ⌊1 / μ.real E⌋₊ + 1`. -/]
theorem isMulIPrStar_semigroupReturnTimes {S X : Type*} [Semigroup S] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : S → X → X}
    (hmp : ∀ s : S, MeasurePreserving (T s) μ μ)
    (hact : ∀ (s t : S) (x : X), T (s * t) x = T s (T t x))
    {E : Set X} (hE : MeasurableSet E) (hμE : μ E ≠ 0) :
    ({s : S | μ (E ∩ T s ⁻¹' E) ≠ 0}).IsMulIPrStar (⌊1 / μ.real E⌋₊ + 1) := by
  classical
  let r : ℕ := ⌊1 / μ.real E⌋₊ + 1
  have hα_pos : 0 < μ.real E := ENNReal.toReal_pos hμE (measure_ne_top μ E)
  have hr_gt : 1 < ((r + 1 : ℕ) : ℝ) * μ.real E := by
    have hfl : 1 / μ.real E < (r : ℝ) := by
      dsimp only [r]; push_cast; exact Nat.lt_floor_add_one (1 / μ.real E)
    have hmul : 1 < (r : ℝ) * μ.real E := (div_lt_iff₀ hα_pos).mp hfl
    have hle : (r : ℝ) * μ.real E ≤ ((r + 1 : ℕ) : ℝ) * μ.real E := by
      refine mul_le_mul_of_nonneg_right ?_ hα_pos.le
      exact_mod_cast Nat.le_succ r
    exact lt_of_lt_of_le hmul hle
  let T₁ : WithOne S → X → X := WithOne.recOneCoe id T
  have hmp₁ : ∀ u : WithOne S, MeasurePreserving (T₁ u) μ μ := by
    intro u
    induction u with
    | one => exact MeasurePreserving.id μ
    | coe s => exact hmp s
  have hact₁ : ∀ (u v : WithOne S) (x : X), T₁ (u * v) x = T₁ u (T₁ v x) := by
    intro u v x
    induction u with
    | one =>
      rw [one_mul]
      rfl
    | coe s =>
      induction v with
      | one =>
        rw [mul_one]
        rfl
      | coe t =>
        rw [← WithOne.coe_mul]
        exact hact s t x
  rw [Set.isMulIPrStar_iff]
  intro B ⟨x, hx⟩
  let suff : {m : ℕ} → (Fin m → S) → Fin (m + 1) → WithOne S := by
    intro m
    induction m with
    | zero => exact fun _ _ ↦ 1
    | succ m ihm =>
      exact fun y j ↦
        Fin.cases ((y 0 : WithOne S) * ihm (Fin.tail y) 0)
          (fun k ↦ ihm (Fin.tail y) k) j
  have hsuff_split : ∀ {m : ℕ} (y : Fin m → S) {j₁ j₂ : Fin (m + 1)}, j₁ < j₂ →
      ∃ p : S, Hindman.FPFin y p ∧ suff y j₁ = (p : WithOne S) * suff y j₂ := by
    intro m
    induction m with
    | zero =>
      intro _ j₁ j₂ hj
      exact absurd hj (by omega)
    | succ m ihm =>
      intro y j₁ j₂ hj
      rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨k₁, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨k₂, rfl⟩
        · exact absurd hj (lt_irrefl 0)
        · rcases Fin.eq_zero_or_eq_succ k₂ with rfl | ⟨k₂', h_eq⟩
          · refine ⟨y 0, Hindman.FPFin.head y, ?_⟩
            rfl
          · have hk_pos : (0 : Fin (m + 1)) < k₂ := by
              rw [h_eq]; exact Fin.succ_pos k₂'
            obtain ⟨q, hq, hsuff_eq⟩ := ihm (Fin.tail y) hk_pos
            refine ⟨y 0 * q, Hindman.FPFin.cons y hq, ?_⟩
            change (y 0 : WithOne S) * suff (Fin.tail y) 0 =
              ((y 0 * q : S) : WithOne S) * suff (Fin.tail y) k₂
            rw [hsuff_eq, WithOne.coe_mul, mul_assoc]
      · rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨k₂, rfl⟩
        · exact absurd hj (not_lt_of_ge (Fin.zero_le _))
        · have hk : k₁ < k₂ := Fin.succ_lt_succ_iff.mp hj
          obtain ⟨q, hq, hsuff_eq⟩ := ihm (Fin.tail y) hk
          exact ⟨q, Hindman.FPFin.of_tail y hq, hsuff_eq⟩
  let v : Fin (r + 1) → WithOne S := suff x
  let F : Fin (r + 1) → Set X := fun j ↦ T₁ (v j) ⁻¹' E
  have hF_meas : ∀ j : Fin (r + 1), MeasurableSet (F j) :=
    fun j ↦ hE.preimage (hmp₁ (v j)).measurable
  have hF_mu : ∀ j : Fin (r + 1), μ (F j) = μ E :=
    fun j ↦ (hmp₁ (v j)).measure_preimage hE.nullMeasurableSet
  have hnot_disj : ¬ (↑(Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))).Pairwise
      (Function.onFun (AEDisjoint μ) F) := by
    intro hpair
    have hle_univ : ∑ j ∈ (Finset.univ : Finset (Fin (r + 1))), μ (F j) ≤ μ Set.univ :=
      sum_measure_le_measure_univ (fun j _ ↦ (hF_meas j).nullMeasurableSet) hpair
    have hsum_top : ∀ j ∈ (Finset.univ : Finset (Fin (r + 1))), μ (F j) ≠ ⊤ :=
      fun j _ ↦ measure_ne_top μ (F j)
    have hreal_le :
        (∑ j ∈ (Finset.univ : Finset (Fin (r + 1))), μ (F j)).toReal ≤ (μ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ Set.univ) hle_univ
    rw [ENNReal.toReal_sum hsum_top, measure_univ, ENNReal.toReal_one] at hreal_le
    have hsum_eq :
        (∑ j ∈ (Finset.univ : Finset (Fin (r + 1))), (μ (F j)).toReal) =
          ((r + 1 : ℕ) : ℝ) * μ.real E := by
      have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin (r + 1))), (μ (F j)).toReal = μ.real E :=
        fun j _ ↦ by rw [hF_mu j]; rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum_eq] at hreal_le
    exact not_lt_of_ge hreal_le hr_gt
  rw [Set.Pairwise] at hnot_disj
  push Not at hnot_disj
  obtain ⟨j₁', _, j₂', _, hne, hnot_ae⟩ := hnot_disj
  have hex : ∃ j₁ j₂ : Fin (r + 1), j₁ < j₂ ∧ μ (F j₂ ∩ F j₁) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨j₁', j₂', hlt, by rw [Set.inter_comm]; exact hnot_ae⟩
    · exact ⟨j₂', j₁', hlt, hnot_ae⟩
  obtain ⟨j₁, j₂, hj, hinter_ne⟩ := hex
  obtain ⟨p, hpFP, hv_eq⟩ := hsuff_split x hj
  have hpre_eq : F j₂ ∩ F j₁ = T₁ (v j₂) ⁻¹' (E ∩ T p ⁻¹' E) := by
    ext z
    simp only [F, v, Set.mem_inter_iff, Set.mem_preimage]
    rw [hv_eq, hact₁]
    rfl
  have hmeas_inter : MeasurableSet (E ∩ T p ⁻¹' E) :=
    hE.inter (hE.preimage (hmp p).measurable)
  rw [hpre_eq, (hmp₁ (v j₂)).measure_preimage hmeas_inter.nullMeasurableSet] at hinter_ne
  exact ⟨p, hinter_ne, hx p hpFP⟩

end MeasureTheory

namespace Set

section ConsequencesAndShifts

universe w u
variable {S : Type u} [Semigroup S]

/-- Every dynamical `IP*`-set in a semigroup `S` is a multiplicative `IP_r*`-set for some
`r ≥ 1`. -/
@[to_additive exists_isIPrStar
  /-- Every additive dynamical `IP*`-set in an additive semigroup `S` is an additive `IP_r*`-set
  for some `r ≥ 1`. -/]
theorem IsDynamicalIPStar.exists_isMulIPrStar {C : Set S}
    (hC : IsDynamicalIPStar.{w, u} C) :
    ∃ r : ℕ, 1 ≤ r ∧ C.IsMulIPrStar r := by
  obtain ⟨X, _, μ, _, T, hmp, hact, E, hE, hμE, hsub⟩ := hC
  exact ⟨⌊1 / μ.real E⌋₊ + 1, Nat.le_add_left 1 _,
    (MeasureTheory.isMulIPrStar_semigroupReturnTimes hmp hact hE hμE).mono hsub⟩

/-- Every dynamical `IP*`-set in a semigroup `S` is a multiplicative `IP*`-set. -/
@[to_additive isIPStar
  /-- Every additive dynamical `IP*`-set in an additive semigroup `S` is an additive `IP*`-set. -/]
theorem IsDynamicalIPStar.isMulIPStar {C : Set S} (hC : IsDynamicalIPStar.{w, u} C) :
    C.IsMulIPStar := by
  obtain ⟨r, _, hr⟩ := hC.exists_isMulIPrStar
  exact hr.isMulIPStar

/-- On a nonempty semigroup `S`, the empty set is never a dynamical `IP*`-set. -/
@[to_additive not_isAddDynamicalIPStar_empty
  /-- On a nonempty additive semigroup `S`, the empty set is never an additive dynamical
  `IP*`-set. -/]
theorem not_isDynamicalIPStar_empty [Nonempty S] : ¬ IsDynamicalIPStar.{w, u} (∅ : Set S) :=
  fun h ↦ not_isMulIPStar_empty h.isMulIPStar

/-- **Hindman--Strauss Theorem 19.35**: for every dynamical `IP*`-set `B : Set S` in a semigroup
`S`, there exists a dynamical `IP*`-set `C ⊆ B` such that for every `s ∈ C`, the left-translation
preimage `Set.leftPreimageSet s C = {t : S | s * t ∈ C}` is a dynamical `IP*`-set. -/
@[to_additive
  /-- Additive counterpart of Hindman--Strauss Theorem 19.35: every additive dynamical `IP*`-set
  `B` contains an additive dynamical `IP*`-set `C ⊆ B` such that `Set.leftAddPreimageSet s C` is
  an additive dynamical `IP*`-set for every `s ∈ C`. -/]
theorem IsDynamicalIPStar.exists_subset_forall_leftPreimageSet {B : Set S}
    (hB : IsDynamicalIPStar.{w, u} B) :
    ∃ C : Set S, C ⊆ B ∧ IsDynamicalIPStar.{w, u} C ∧
      ∀ s ∈ C, IsDynamicalIPStar.{w, u} (Set.leftPreimageSet s C) := by
  obtain ⟨X, mX, μ, hprob, T, hmp, hact, E, hE, hμE, hsub⟩ := hB
  let C : Set S := {s : S | μ (E ∩ T s ⁻¹' E) ≠ 0}
  refine ⟨C, hsub, ⟨X, mX, μ, hprob, T, hmp, hact, E, hE, hμE, Subset.rfl⟩, fun s hsC ↦ ?_⟩
  let Es : Set X := E ∩ T s ⁻¹' E
  have hEs_meas : MeasurableSet Es := hE.inter (hE.preimage (hmp s).measurable)
  have hEs_ne : μ Es ≠ 0 := hsC
  refine ⟨X, mX, μ, hprob, T, hmp, hact, Es, hEs_meas, hEs_ne, fun t ht ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at ht
  rw [Set.mem_leftPreimageSet_iff]
  change μ (E ∩ T (s * t) ⁻¹' E) ≠ 0
  have hinc : Es ∩ T t ⁻¹' Es ⊆ E ∩ T (s * t) ⁻¹' E := by
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    change T (s * t) x ∈ E
    rw [hact s t x]
    exact hx.2.2
  exact fun h0 ↦ ht (measure_mono_null hinc h0)

/-- Corollary of Hindman--Strauss Theorem 19.35: if `B : Set S` is a dynamical `IP*`-set, then
`{s : S | (Set.leftPreimageSet s B).IsDynamicalIPStar}` is itself a dynamical `IP*`-set. -/
theorem IsDynamicalIPStar.isDynamicalIPStar_setOf_leftPreimageSet {B : Set S}
    (hB : IsDynamicalIPStar.{w, u} B) :
    IsDynamicalIPStar.{w, u} {s : S | IsDynamicalIPStar.{w, u} (Set.leftPreimageSet s B)} := by
  obtain ⟨C, hCB, hC, hshifts⟩ := hB.exists_subset_forall_leftPreimageSet
  refine hC.mono fun s hsC ↦ ?_
  exact (hshifts s hsC).mono fun t ht ↦ hCB ht

end ConsequencesAndShifts

/-- On `(ℕ+, *)`, every dynamical `IP*`-set is an injective-sequence multiplicative `IP*`-set. -/
theorem IsDynamicalIPStar.isInjMulIPStar.{w} {C : Set ℕ+}
    (hC : IsDynamicalIPStar.{w, 0} C) : C.IsInjMulIPStar :=
  hC.isMulIPStar.isInjMulIPStar

/-! ### 3. Itinerary factor and universe invariance on commutative semigroups -/

section UniverseInvariance

universe w v u

private theorem commSemigroup_itinerary_factor {S : Type u} [CommSemigroup S]
    {X : Type w} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {T : S → X → X}
    (hmp : ∀ s : S, MeasurePreserving (T s) μ μ)
    (hact : ∀ (s t : S) (x : X), T (s * t) x = T s (T t x))
    {E : Set X} (hE : MeasurableSet E) :
    ∃ (ν : Measure (WithOne S → Bool)) (_ : IsProbabilityMeasure ν)
      (σ : S → (WithOne S → Bool) → (WithOne S → Bool)),
      (∀ s : S, MeasurePreserving (σ s) ν ν) ∧
      (∀ (s t : S) (ω : WithOne S → Bool), σ (s * t) ω = σ s (σ t ω)) ∧
      ∃ B : Set (WithOne S → Bool), MeasurableSet B ∧ ν B = μ E ∧
        ∀ s : S, ν (B ∩ σ s ⁻¹' B) = μ (E ∩ T s ⁻¹' E) := by
  classical
  let T₁ : WithOne S → X → X := WithOne.recOneCoe id T
  have hT₁_meas : ∀ u : WithOne S, Measurable (T₁ u) := by
    intro u
    induction u with
    | one => exact measurable_id
    | coe s => exact (hmp s).measurable
  let Φ : X → (WithOne S → Bool) := fun x u ↦ if T₁ u x ∈ E then true else false
  have hΦ_coord : ∀ u : WithOne S, Measurable fun x ↦ if T₁ u x ∈ E then true else false := by
    intro u s _
    have hpre : MeasurableSet (T₁ u ⁻¹' E) := hE.preimage (hT₁_meas u)
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · convert MeasurableSet.univ using 1
      ext x; by_cases hx : T₁ u x ∈ E <;> simp [hx, ht, hf]
    · convert hpre using 1
      ext x; by_cases hx : T₁ u x ∈ E <;> simp [hx, ht, hf]
    · convert hpre.compl using 1
      ext x; by_cases hx : T₁ u x ∈ E <;> simp [hx, ht, hf]
    · convert MeasurableSet.empty using 1
      ext x; by_cases hx : T₁ u x ∈ E <;> simp [hx, ht, hf]
  have hΦ : Measurable Φ := measurable_pi_iff.mpr hΦ_coord
  have hΦ_ae : AEMeasurable Φ μ := hΦ.aemeasurable
  let ν : Measure (WithOne S → Bool) := Measure.map Φ μ
  have hprob_ν : IsProbabilityMeasure ν := inferInstance
  let σ : S → (WithOne S → Bool) → (WithOne S → Bool) :=
    fun s ω u ↦ ω (u * (s : WithOne S))
  have hσ_meas : ∀ s : S, Measurable (σ s) := fun s ↦
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (u * (s : WithOne S))
  have hσ_act : ∀ (s t : S) (ω : WithOne S → Bool), σ (s * t) ω = σ s (σ t ω) := by
    intro s t ω
    funext u
    dsimp only [σ]
    rw [WithOne.coe_mul, mul_assoc]
  have hsemiconj : ∀ s : S, σ s ∘ Φ = Φ ∘ T s := by
    intro s
    funext x u
    dsimp only [Function.comp_apply, σ, Φ]
    have heq : T₁ (u * (s : WithOne S)) x = T₁ u (T s x) := by
      induction u with
      | one =>
        rw [one_mul]
        rfl
      | coe t =>
        rw [← WithOne.coe_mul]
        exact hact t s x
    rw [heq]
  have hmp_σ : ∀ s : S, MeasurePreserving (σ s) ν ν := by
    intro s
    refine ⟨hσ_meas s, ?_⟩
    dsimp only [ν]
    rw [Measure.map_map (hσ_meas s) hΦ, hsemiconj s,
      ← Measure.map_map hΦ (hmp s).measurable, (hmp s).map_eq]
  let B : Set (WithOne S → Bool) := {ω | ω 1 = true}
  have hB_meas : MeasurableSet B :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (1 : WithOne S))
  have hΦ_B : Φ ⁻¹' B = E := by
    ext x
    change (if x ∈ E then true else false) = true ↔ x ∈ E
    by_cases hx : x ∈ E <;> simp [hx]
  refine ⟨ν, hprob_ν, σ, hmp_σ, hσ_act, B, hB_meas, ?_, ?_⟩
  · rw [Measure.map_apply hΦ hB_meas, hΦ_B]
  · intro s
    have hB_inter : MeasurableSet (B ∩ σ s ⁻¹' B) :=
      hB_meas.inter (hB_meas.preimage (hσ_meas s))
    rw [Measure.map_apply hΦ hB_inter]
    have hpre_eq : Φ ⁻¹' (B ∩ σ s ⁻¹' B) = E ∩ T s ⁻¹' E := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      have h1 : x ∈ Φ ⁻¹' B ↔ x ∈ E := Set.ext_iff.mp hΦ_B x
      have h2 : Φ x ∈ σ s ⁻¹' B ↔ T s x ∈ E := by
        change (σ s ∘ Φ) x ∈ B ↔ T s x ∈ E
        rw [hsemiconj s]
        exact Set.ext_iff.mp hΦ_B (T s x)
      exact and_congr h1 h2
    rw [hpre_eq]

/-- Lifting `Set.IsDynamicalIPStar` from probability-space universe `w` to `max w v` on any
semigroup `S : Type u`. -/
theorem IsDynamicalIPStar.ulift {S : Type u} [Semigroup S] {C : Set S}
    (hC : IsDynamicalIPStar.{w, u} C) : IsDynamicalIPStar.{max w v, u} C := by
  obtain ⟨X, mX, μ, hprob, T, hmp, hact, E, hE, hμE, hsub⟩ := hC
  let ν₀ : Measure PUnit.{v + 1} := Measure.dirac PUnit.unit
  refine ⟨X × PUnit.{v + 1}, inferInstance, μ.prod ν₀, inferInstance,
    fun s ↦ Prod.map (T s) id, fun s ↦ (hmp s).prod (MeasurePreserving.id ν₀),
    fun s t z ↦ Prod.ext (hact s t z.1) rfl,
    E ×ˢ Set.univ, hE.prod MeasurableSet.univ, ?_, ?_⟩
  · rw [Measure.prod_prod]
    simpa [ν₀] using hμE
  · intro s hs
    rw [Set.mem_ofPred_eq] at hs
    have hprod_eq :
        (E ×ˢ (Set.univ : Set PUnit.{v + 1})) ∩
            Prod.map (T s) id ⁻¹' (E ×ˢ Set.univ) =
          (E ∩ T s ⁻¹' E) ×ˢ Set.univ := by
      ext z
      simp
    rw [hprod_eq, Measure.prod_prod] at hs
    exact hsub (left_ne_zero_of_mul hs)

/-- On any commutative semigroup `S : Type u`, `IsDynamicalIPStar.{max u v, u}` is equivalent to
`IsDynamicalIPStar.{u, u}` for every universe `v`. -/
theorem isDynamicalIPStar_iff_max {S : Type u} [CommSemigroup S] {C : Set S} :
    IsDynamicalIPStar.{max u v, u} C ↔ IsDynamicalIPStar.{u, u} C := by
  refine ⟨?_, fun hC ↦ IsDynamicalIPStar.ulift.{u, v, u} hC⟩
  rintro ⟨X, mX, μ, hprob, T, hmp, hact, E, hE, hμE, hsub⟩
  obtain ⟨ν, hprob_ν, σ, hmp_σ, hact_σ, B, hB, hνB, hret⟩ :=
    commSemigroup_itinerary_factor μ hmp hact hE
  refine ⟨WithOne S → Bool, inferInstance, ν, hprob_ν, σ, hmp_σ, hact_σ, B, hB, hνB ▸ hμE,
    fun s hs ↦ hsub ?_⟩
  rw [Set.mem_ofPred_eq, ← hret s]
  exact hs

/-- On any commutative semigroup `S₀ : Type` in universe `0` (such as `(ℕ+, *)`),
`IsDynamicalIPStar.{w, 0}` is equivalent to `IsDynamicalIPStar.{0, 0}` for every universe `w`. -/
theorem isDynamicalIPStar_iff_zero {S₀ : Type} [CommSemigroup S₀] {C : Set S₀} :
    IsDynamicalIPStar.{w, 0} C ↔ IsDynamicalIPStar.{0, 0} C :=
  isDynamicalIPStar_iff_max.{w, 0}

end UniverseInvariance

end Set
