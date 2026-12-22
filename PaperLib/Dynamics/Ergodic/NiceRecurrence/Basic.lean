module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Measurable Recurrence, Sets of Nice Recurrence, and Khintchine's Theorem

This module develops sets of measurable recurrence (`PaperLib.MeasureTheory.IsRecurrenceSet`) and
sets of nice recurrence (`PaperLib.MeasureTheory.IsNiceRecurrence`) in ergodic Ramsey theory on
probability spaces, reusing upper natural density `Dynamics.upperNaturalDensity` from
`PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic`:

1. **Sets of recurrence**: monotonicity, `0`-invariance, Poincaré recurrence on `Set.Ioi 0`,
   product-system partition regularity under binary and finite unions, itinerary-factor universe
   invariance, and odd-integer refutation.
2. **Sets of nice recurrence and Khintchine's theorem**: inclusion into recurrence sets, itinerary
   universe invariance, proof that every set of upper natural density `1` is a set of nice
   recurrence, and Khintchine's recurrence theorem on `Set.Ioi 0`.

## Main definitions

- `PaperLib.MeasureTheory.IsRecurrenceSet`: measurable recurrence sets in universe `u`.
- `PaperLib.MeasureTheory.IsNiceRecurrence`: sets of nice recurrence in universe `u`.

## Main results

- `PaperLib.MeasureTheory.isRecurrenceSet_iff_zero`,
  `PaperLib.MeasureTheory.isRecurrenceSet_Ioi_zero`,
  `PaperLib.MeasureTheory.IsRecurrenceSet.or_of_union`,
  `PaperLib.MeasureTheory.IsRecurrenceSet.exists_of_iUnion_eq`,
  `PaperLib.MeasureTheory.not_isRecurrenceSet_setOf_odd`.
- `PaperLib.MeasureTheory.isNiceRecurrence_iff_zero`,
  `PaperLib.MeasureTheory.IsNiceRecurrence.isRecurrenceSet`,
  `PaperLib.MeasureTheory.isNiceRecurrence_of_upperDensity_eq_one`,
  `PaperLib.MeasureTheory.isNiceRecurrence_Ioi_zero`,
  `PaperLib.MeasureTheory.not_isNiceRecurrence_setOf_odd`.

## References

- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton
  University Press, 1981, doi:10.1515/9781400855162.
- P. Walters, *An Introduction to Ergodic Theory*, Springer, 1982, doi:10.1007/978-1-4612-5775-2.
- V. Bergelson, *Sets of recurrence of $\mathbb{Z}^m$-actions and properties of sets of differences
  in $\mathbb{Z}^m$*, J. London Math. Soc. (2) **31** (1985), 295–304, doi:10.1112/jlms/s2-31.2.295.
- A. Khintchine, *Eine Verschärfung des Poincaréschen "Wiederkehrsatzes"*, Compositio Math. **1**
  (1935), 177–179.
* Jonathan Chapman, *Sets of nice recurrence are partition regular*, arXiv:2608.20004 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

/-- A subset $R \subseteq \mathbb{N}$ is a *set of recurrence* (in universe `u`) if for every
probability space $(X, \mu)$ in `Type u`, every measure-preserving map $T : X \to X$, and every
measurable set $A \subseteq X$ with $\mu(A) \neq 0$, there exists a positive integer $n \in R$
such that $\mu(A \cap T^{-n} A) \neq 0$. -/
@[expose] def IsRecurrenceSet.{u} (R : Set ℕ) : Prop :=
  ∀ ⦃X : Type u⦄ [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    ⦃T : X → X⦄, MeasurePreserving T μ μ →
    ∀ ⦃A : Set X⦄, MeasurableSet A → μ A ≠ 0 → ∃ n ∈ R, 0 < n ∧ μ (A ∩ T^[n] ⁻¹' A) ≠ 0

/-- Definitional equation for `PaperLib.MeasureTheory.IsRecurrenceSet`. -/
theorem isRecurrenceSet_def.{u} (R : Set ℕ) :
    IsRecurrenceSet.{u} R =
      ∀ ⦃X : Type u⦄ [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        ⦃T : X → X⦄, MeasurePreserving T μ μ →
        ∀ ⦃A : Set X⦄, MeasurableSet A → μ A ≠ 0 →
          ∃ n ∈ R, 0 < n ∧ μ (A ∩ T^[n] ⁻¹' A) ≠ 0 :=
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsRecurrenceSet`. -/
theorem isRecurrenceSet_iff.{u} {R : Set ℕ} :
    IsRecurrenceSet.{u} R ↔
      ∀ ⦃X : Type u⦄ [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        ⦃T : X → X⦄, MeasurePreserving T μ μ →
        ∀ ⦃A : Set X⦄, MeasurableSet A → μ A ≠ 0 →
          ∃ n ∈ R, 0 < n ∧ μ (A ∩ T^[n] ⁻¹' A) ≠ 0 :=
  Iff.rfl

/-- Monotonicity of `PaperLib.MeasureTheory.IsRecurrenceSet` under set inclusion. -/
theorem IsRecurrenceSet.mono.{u} {R₁ R₂ : Set ℕ} (hR : IsRecurrenceSet.{u} R₁) (h : R₁ ⊆ R₂) :
    IsRecurrenceSet.{u} R₂ := by
  intro X _ μ _ T hT A hA hμA
  obtain ⟨n, hn, hpos, hmeas⟩ := hR μ hT hA hμA
  exact ⟨n, h hn, hpos, hmeas⟩

/-- Removing $0$ from $R$ does not affect whether $R$ is a set of recurrence. -/
@[simp]
theorem isRecurrenceSet_diff_zero_iff.{u} {R : Set ℕ} :
    IsRecurrenceSet.{u} (R \ {0}) ↔ IsRecurrenceSet.{u} R := by
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, fun h X _ μ _ T hT A hA hμA ↦ ?_⟩
  obtain ⟨n, hn, hpos, hmeas⟩ := h μ hT hA hμA
  exact ⟨n, ⟨hn, Nat.ne_of_gt hpos⟩, hpos, hmeas⟩

/-- The empty set is not a set of recurrence. -/
@[simp]
theorem not_isRecurrenceSet_empty.{u} : ¬ IsRecurrenceSet.{u} ∅ := by
  intro h
  have h1 : (Measure.dirac (PUnit.unit : PUnit.{u + 1})) Set.univ ≠ 0 := by simp
  obtain ⟨n, hn, -⟩ := h (Measure.dirac (PUnit.unit : PUnit.{u + 1}))
    (MeasurePreserving.id _) MeasurableSet.univ h1
  exact hn

/-- Every set of recurrence contains at least one positive integer. -/
theorem IsRecurrenceSet.nonempty.{u} {R : Set ℕ} (hR : IsRecurrenceSet.{u} R) :
    (R ∩ Set.Ioi 0).Nonempty := by
  have h1 : (Measure.dirac (PUnit.unit : PUnit.{u + 1})) Set.univ ≠ 0 := by simp
  obtain ⟨n, hn, hpos, -⟩ := hR (Measure.dirac (PUnit.unit : PUnit.{u + 1}))
    (MeasurePreserving.id _) MeasurableSet.univ h1
  exact ⟨n, hn, hpos⟩

/-- By Poincaré's recurrence theorem, the set of all positive integers is a set of recurrence. -/
theorem isRecurrenceSet_Ioi_zero.{u} : IsRecurrenceSet.{u} (Set.Ioi 0) := by
  intro X _ μ _ T hT A hA hμA
  obtain ⟨n, hpos, hmeas⟩ :=
    hT.conservative.exists_gt_measure_inter_ne_zero hA.nullMeasurableSet hμA 0
  exact ⟨n, hpos, hpos, hmeas⟩

/-- Sets of recurrence are partition regular under binary unions, proved via the Cartesian
product of two measure-preserving systems. -/
theorem IsRecurrenceSet.or_of_union.{u} {R₁ R₂ : Set ℕ}
    (h : IsRecurrenceSet.{u} (R₁ ∪ R₂)) :
    IsRecurrenceSet.{u} R₁ ∨ IsRecurrenceSet.{u} R₂ := by
  by_contra! hnot
  rcases hnot with ⟨h₁, h₂⟩
  rw [isRecurrenceSet_iff] at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨X₁, m₁, μ₁, hprob₁, T₁, hT₁, A₁, hA₁, hμA₁, hzero₁⟩ := h₁
  obtain ⟨X₂, m₂, μ₂, hprob₂, T₂, hT₂, A₂, hA₂, hμA₂, hzero₂⟩ := h₂
  have hprod_mp : MeasurePreserving (Prod.map T₁ T₂) (μ₁.prod μ₂) (μ₁.prod μ₂) :=
    hT₁.prod hT₂
  have hprod_meas : MeasurableSet (A₁ ×ˢ A₂) := hA₁.prod hA₂
  have hprod_ne : (μ₁.prod μ₂) (A₁ ×ˢ A₂) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero hμA₁ hμA₂
  obtain ⟨n, hn, hpos, hret⟩ := h (μ₁.prod μ₂) hprod_mp hprod_meas hprod_ne
  have heq : (A₁ ×ˢ A₂) ∩ (Prod.map T₁ T₂)^[n] ⁻¹' (A₁ ×ˢ A₂) =
      (A₁ ∩ T₁^[n] ⁻¹' A₁) ×ˢ (A₂ ∩ T₂^[n] ⁻¹' A₂) := by
    ext z
    simp [and_left_comm, and_assoc]
  rw [heq, Measure.prod_prod] at hret
  rcases hn with hn₁ | hn₂
  · exact hret (by simp [hzero₁ n hn₁ hpos])
  · exact hret (by simp [hzero₂ n hn₂ hpos])

/-- Sets of recurrence are partition regular under finite indexed unions. -/
theorem IsRecurrenceSet.exists_of_iUnion_eq.{u} {r : ℕ} {R : Set ℕ} {C : Fin r → Set ℕ}
    (hR : IsRecurrenceSet.{u} R) (hcov : R = ⋃ i, C i) :
    ∃ i : Fin r, IsRecurrenceSet.{u} (C i) := by
  induction r generalizing R with
  | zero =>
    simp only [Set.iUnion_of_empty] at hcov
    exact False.elim (not_isRecurrenceSet_empty (hcov ▸ hR))
  | succ r ih =>
    have hunion : R = C 0 ∪ ⋃ j : Fin r, C j.succ := by
      rw [hcov]
      ext n
      simp [Fin.exists_fin_succ]
    rcases (hunion ▸ hR).or_of_union with h0 | hrest
    · exact ⟨0, h0⟩
    · obtain ⟨j, hj⟩ := ih hrest rfl
      exact ⟨j.succ, hj⟩

/-- A subset $R \subseteq \mathbb{N}$ is a *set of nice recurrence* (in universe `u`) if for
every probability space $(X, \mu)$ in `Type u`, every measure-preserving map $T : X \to X$,
every measurable set $A \subseteq X$, and every $\varepsilon > 0$, there exists a positive
integer $n \in R$ such that $\mu(A \cap T^{-n} A) \ge \mu(A)^2 - \varepsilon$. -/
@[expose] def IsNiceRecurrence.{u} (R : Set ℕ) : Prop :=
  ∀ ⦃X : Type u⦄ [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    ⦃T : X → X⦄, MeasurePreserving T μ μ →
    ∀ ⦃A : Set X⦄, MeasurableSet A →
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ n ∈ R, 0 < n ∧ μ.real A ^ 2 - ε ≤ μ.real (A ∩ T^[n] ⁻¹' A)

/-- Definitional equation for `PaperLib.MeasureTheory.IsNiceRecurrence`. -/
theorem isNiceRecurrence_def.{u} (R : Set ℕ) :
    IsNiceRecurrence.{u} R =
      ∀ ⦃X : Type u⦄ [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        ⦃T : X → X⦄, MeasurePreserving T μ μ →
        ∀ ⦃A : Set X⦄, MeasurableSet A →
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ n ∈ R, 0 < n ∧ μ.real A ^ 2 - ε ≤ μ.real (A ∩ T^[n] ⁻¹' A) :=
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsNiceRecurrence`. -/
theorem isNiceRecurrence_iff.{u} {R : Set ℕ} :
    IsNiceRecurrence.{u} R ↔
      ∀ ⦃X : Type u⦄ [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        ⦃T : X → X⦄, MeasurePreserving T μ μ →
        ∀ ⦃A : Set X⦄, MeasurableSet A →
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ n ∈ R, 0 < n ∧ μ.real A ^ 2 - ε ≤ μ.real (A ∩ T^[n] ⁻¹' A) :=
  Iff.rfl

/-- Monotonicity of `PaperLib.MeasureTheory.IsNiceRecurrence` under set inclusion. -/
theorem IsNiceRecurrence.mono.{u} {R₁ R₂ : Set ℕ}
    (hR : IsNiceRecurrence.{u} R₁) (h : R₁ ⊆ R₂) :
    IsNiceRecurrence.{u} R₂ := by
  intro X _ μ _ T hT A hA ε hε
  obtain ⟨n, hn, hpos, hbound⟩ := hR μ hT hA hε
  exact ⟨n, h hn, hpos, hbound⟩

/-- Removing $0$ from $R$ does not affect whether $R$ is a set of nice recurrence. -/
@[simp]
theorem isNiceRecurrence_diff_zero_iff.{u} {R : Set ℕ} :
    IsNiceRecurrence.{u} (R \ {0}) ↔ IsNiceRecurrence.{u} R := by
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, fun h X _ μ _ T hT A hA ε hε ↦ ?_⟩
  obtain ⟨n, hn, hpos, hbound⟩ := h μ hT hA hε
  exact ⟨n, ⟨hn, Nat.ne_of_gt hpos⟩, hpos, hbound⟩

/-- Every set of nice recurrence is a set of recurrence. -/
theorem IsNiceRecurrence.isRecurrenceSet.{u} {R : Set ℕ} (hR : IsNiceRecurrence.{u} R) :
    IsRecurrenceSet.{u} R := by
  intro X _ μ _ T hT A hA hμA
  have hzero_iff := measureReal_eq_zero_iff (μ := μ) (s := A)
  have hreal_ne : μ.real A ≠ 0 := fun h0 ↦ hμA (hzero_iff.mp h0)
  have hreal_pos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg hreal_ne.symm
  have hε : 0 < μ.real A ^ 2 / 2 := by positivity
  obtain ⟨n, hn, hpos, hbound⟩ := hR μ hT hA hε
  refine ⟨n, hn, hpos, ?_⟩
  have hpos_inter : 0 < μ.real (A ∩ T^[n] ⁻¹' A) := by linarith
  have hzero_inter := measureReal_eq_zero_iff (μ := μ) (s := A ∩ T^[n] ⁻¹' A)
  exact fun h0 ↦ hpos_inter.ne' (hzero_inter.mpr h0)

/-- Every set of nice recurrence contains at least one positive integer. -/
theorem IsNiceRecurrence.nonempty.{u} {R : Set ℕ} (hR : IsNiceRecurrence.{u} R) :
    (R ∩ Set.Ioi 0).Nonempty :=
  hR.isRecurrenceSet.nonempty

/-- The empty set is not a set of nice recurrence. -/
@[simp]
theorem not_isNiceRecurrence_empty.{u} : ¬ IsNiceRecurrence.{u} ∅ :=
  fun h ↦ not_isRecurrenceSet_empty h.isRecurrenceSet

private theorem shiftBool_iterate_zero (n : ℕ) (ω : ℕ → Bool) :
    ((fun f : ℕ → Bool ↦ fun k ↦ f (k + 1))^[n] ω) 0 = ω n := by
  induction n generalizing ω with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih]

private theorem itinerary_factor.{u} {X : Type u} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ (ν : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure ν)
      (σ : (ℕ → Bool) → (ℕ → Bool)) (_ : MeasurePreserving σ ν ν)
      (B : Set (ℕ → Bool)), MeasurableSet B ∧ ν B = μ A ∧
      ∀ n : ℕ, ν (B ∩ σ^[n] ⁻¹' B) = μ (A ∩ T^[n] ⁻¹' A) := by
  classical
  let Φ : X → ℕ → Bool := fun x k ↦ if T^[k] x ∈ A then true else false
  have hΦ_coord : ∀ k : ℕ, Measurable fun x ↦ if T^[k] x ∈ A then true else false := by
    intro k s _
    have hTkA : MeasurableSet (T^[k] ⁻¹' A) := (hT.iterate k).measurable hA
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · convert MeasurableSet.univ using 1
      ext x
      by_cases hx : T^[k] x ∈ A <;> simp [hx, ht, hf]
    · convert hTkA using 1
      ext x; by_cases hx : T^[k] x ∈ A <;> simp [hx, ht, hf]
    · convert hTkA.compl using 1
      ext x; by_cases hx : T^[k] x ∈ A <;> simp [hx, ht, hf]
    · convert MeasurableSet.empty using 1
      ext x
      by_cases hx : T^[k] x ∈ A <;> simp [hx, ht, hf]
  have hΦ : Measurable Φ := measurable_pi_iff.mpr hΦ_coord
  let σ : (ℕ → Bool) → (ℕ → Bool) := fun ω k ↦ ω (k + 1)
  have hσ : Measurable σ := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  have hcomm : σ ∘ Φ = Φ ∘ T := by
    ext x k
    dsimp only [Function.comp_apply, σ, Φ]
    rw [Function.iterate_succ_apply]
  let ν : Measure (ℕ → Bool) := Measure.map Φ μ
  have hprob : IsProbabilityMeasure ν := inferInstance
  have hσ_mp : MeasurePreserving σ ν ν := by
    refine ⟨hσ, ?_⟩
    dsimp [ν]
    rw [Measure.map_map hσ hΦ, hcomm, ← Measure.map_map hΦ hT.measurable, hT.map_eq]
  let B : Set (ℕ → Bool) := (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {true}
  have hB : MeasurableSet B := measurable_pi_apply 0 (measurableSet_singleton true)
  refine ⟨ν, hprob, σ, hσ_mp, B, hB, ?_, fun n ↦ ?_⟩
  · rw [Measure.map_apply hΦ hB]
    congr 1; ext x
    by_cases hx : x ∈ A <;> simp [B, Φ, hx]
  · have hBn : MeasurableSet (B ∩ σ^[n] ⁻¹' B) := hB.inter ((hσ_mp.iterate n).measurable hB)
    rw [Measure.map_apply hΦ hBn]
    congr 1; ext x
    by_cases hx : x ∈ A <;> by_cases hxn : T^[n] x ∈ A <;>
      simp [B, Φ, σ, shiftBool_iterate_zero, hx, hxn]

private theorem ulift_factor.{u} {X : Type} [mX : MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ (mY : MeasurableSpace (ULift.{u} X)) (ν : @Measure (ULift.{u} X) mY)
      (_ : @IsProbabilityMeasure (ULift.{u} X) mY ν)
      (S : ULift.{u} X → ULift.{u} X) (_ : @MeasurePreserving _ _ mY mY S ν ν)
      (B : Set (ULift.{u} X)), @MeasurableSet _ mY B ∧ ν B = μ A ∧
      ∀ n : ℕ, ν (B ∩ S^[n] ⁻¹' B) = μ (A ∩ T^[n] ⁻¹' A) := by
  let mY : MeasurableSpace (ULift.{u} X) := MeasurableSpace.comap ULift.down mX
  have hup : @Measurable X (ULift.{u} X) mX mY ULift.up := by
    rintro _ ⟨s, hs, rfl⟩; exact hs
  have hdown : @Measurable (ULift.{u} X) X mY mX ULift.down :=
    fun s hs ↦ ⟨s, hs, rfl⟩
  let ν : @Measure (ULift.{u} X) mY := @Measure.map _ _ mX mY ULift.up μ
  have hprob : @IsProbabilityMeasure (ULift.{u} X) mY ν :=
    (@Measure.isProbabilityMeasure_map_iff _ _ mX mY μ ULift.up hup.aemeasurable).mpr inferInstance
  let S : ULift.{u} X → ULift.{u} X := fun y ↦ ULift.up (T y.down)
  have hS_meas : @Measurable _ _ mY mY S := hup.comp (hT.measurable.comp hdown)
  have hS_mp : @MeasurePreserving _ _ mY mY S ν ν := by
    refine ⟨hS_meas, ?_⟩
    dsimp [ν]
    rw [@Measure.map_map _ _ _ mX mY mY μ S ULift.up hS_meas hup,
      show S ∘ ULift.up = ULift.up ∘ T from rfl,
      ← @Measure.map_map _ _ _ mX mX mY μ ULift.up T hup hT.measurable, hT.map_eq]
  let B : Set (ULift.{u} X) := ULift.down ⁻¹' A
  have hB : @MeasurableSet _ mY B := ⟨A, hA, rfl⟩
  have hS_iter : ∀ n : ℕ, ∀ x : X, S^[n] (ULift.up x) = ULift.up (T^[n] x) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih => intro x; simp [ih, S]
  refine ⟨mY, ν, hprob, S, hS_mp, B, hB, ?_, fun n ↦ ?_⟩
  · rw [@Measure.map_apply _ _ mX mY μ ULift.up hup B hB]; rfl
  · have hSn : @MeasurePreserving _ _ mY mY (S^[n]) ν ν := hS_mp.iterate n
    have hBn : @MeasurableSet _ mY (B ∩ S^[n] ⁻¹' B) := hB.inter (hSn.measurable hB)
    rw [@Measure.map_apply _ _ mX mY μ ULift.up hup _ hBn]
    congr 1; ext x; simp [B, hS_iter]

/-- Universe invariance of `PaperLib.MeasureTheory.IsRecurrenceSet`: recurrence in universe `u` is
equivalent to recurrence in `Type 0` via symbolic itinerary factors onto `ℕ → Bool`. -/
theorem isRecurrenceSet_iff_zero.{u} {R : Set ℕ} :
    IsRecurrenceSet.{u} R ↔ IsRecurrenceSet.{0} R := by
  refine ⟨fun h X _ μ _ T hT A hA hμA ↦ ?_, fun h X _ μ _ T hT A hA hμA ↦ ?_⟩
  · obtain ⟨mY, ν, hprob, S, hS, B, hB, hνB, hνBn⟩ := ulift_factor.{u} μ hT hA
    obtain ⟨n, hn, hpos, hret⟩ := @h (ULift.{u} X) mY ν hprob S hS B hB (hνB.symm ▸ hμA)
    exact ⟨n, hn, hpos, hνBn n ▸ hret⟩
  · obtain ⟨ν, hprob, σ, hσ, B, hB, hνB, hνBn⟩ := itinerary_factor μ hT hA
    obtain ⟨n, hn, hpos, hret⟩ := h ν hσ hB (hνB.symm ▸ hμA)
    exact ⟨n, hn, hpos, hνBn n ▸ hret⟩

/-- Universe invariance of `PaperLib.MeasureTheory.IsNiceRecurrence`: nice recurrence in
universe `u` is equivalent to nice recurrence in `Type 0` via symbolic itinerary factors onto
`ℕ → Bool`. -/
theorem isNiceRecurrence_iff_zero.{u} {R : Set ℕ} :
    IsNiceRecurrence.{u} R ↔ IsNiceRecurrence.{0} R := by
  refine ⟨fun h X _ μ _ T hT A hA ε hε ↦ ?_, fun h X _ μ _ T hT A hA ε hε ↦ ?_⟩
  · obtain ⟨mY, ν, hprob, S, hS, B, hB, hνB, hνBn⟩ := ulift_factor.{u} μ hT hA
    obtain ⟨n, hn, hpos, hbound⟩ := @h (ULift.{u} X) mY ν hprob S hS B hB ε hε
    refine ⟨n, hn, hpos, ?_⟩
    simpa [Measure.real, hνB, hνBn n] using hbound
  · obtain ⟨ν, hprob, σ, hσ, B, hB, hνB, hνBn⟩ := itinerary_factor μ hT hA
    obtain ⟨n, hn, hpos, hbound⟩ := h ν hσ hB hε
    refine ⟨n, hn, hpos, ?_⟩
    simpa [Measure.real, hνB, hνBn n] using hbound

/-- Concrete negative witness on a nontrivial state space: the set of odd positive integers is
not a set of recurrence (and hence not a set of nice recurrence), witnessed by the two-point
period-$2$ flip dynamical system on `Bool`. -/
theorem not_isRecurrenceSet_setOf_odd.{u} : ¬ IsRecurrenceSet.{u} {n : ℕ | Odd n} := by
  rw [isRecurrenceSet_iff_zero]
  intro hodd
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two, ENNReal.inv_mul_cancel]
    · exact two_ne_zero
    · exact ENNReal.ofNat_ne_top
  let T : Bool → Bool := fun b ↦ !b
  have hT_meas : Measurable T := fun _ _ ↦ trivial
  have hT : MeasurePreserving T μ μ := by
    refine ⟨hT_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hT_meas hs]
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hT_meas hs)]
    have h1 : (T ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) true = s.indicator 1 false := rfl
    have h2 : (T ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) false = s.indicator 1 true := rfl
    rw [h1, h2, add_comm]
  let A : Set Bool := {true}
  have hA : MeasurableSet A := MeasurableSet.singleton true
  have hμA : μ A ≠ 0 := by
    simp only [μ, A, smul_apply, add_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    have htrue : ({true} : Set Bool).indicator (1 : Bool → ℝ≥0∞) true = 1 := by simp
    have hfalse : ({true} : Set Bool).indicator (1 : Bool → ℝ≥0∞) false = 0 := by simp
    rw [htrue, hfalse, add_zero, mul_one]
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hTn : ∀ m : ℕ, ∀ b : Bool, T^[m] b = (if Even m then b else !b) := by
    intro m
    induction m with
    | zero => intro b; simp
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply, ih (!b)]
      rcases Nat.even_or_odd k with hk | hk
      · have hnot : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hnot]
      · have hk_not : ¬ Even k := Nat.not_even_iff_odd.mpr hk
        have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk_not
        simp [hk_not, hev]
  obtain ⟨n, hn, -, hret⟩ := @hodd Bool _ μ hprob T hT A hA hμA
  have hempty : A ∩ T^[n] ⁻¹' A = ∅ := by
    ext b
    simp only [A, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    rw [hTn n true]
    simp [Nat.not_even_iff_odd.mpr hn]
  rw [hempty, measure_empty] at hret
  exact hret rfl

/-- The set of odd positive integers is not a set of nice recurrence. -/
theorem not_isNiceRecurrence_setOf_odd.{u} : ¬ IsNiceRecurrence.{u} {n : ℕ | Odd n} :=
  fun h ↦ not_isRecurrenceSet_setOf_odd h.isRecurrenceSet

private theorem sq_integral_le_integral_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  set c := ∫ x, g x ∂μ
  have hnonneg : 0 ≤ ∫ x, (g x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun x ↦ (g x - c) ^ 2) = fun x ↦ g x ^ 2 - (2 * c * g x - c ^ 2) := by
    ext x; ring
  have hint1 : Integrable (fun x ↦ 2 * c * g x - c ^ 2) μ :=
    (hg.const_mul (2 * c)).sub (integrable_const _)
  rw [heq, integral_sub hg2 hint1, integral_sub (hg.const_mul (2 * c)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  nlinarith

private theorem sum_measureReal_inter_ge_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (N : ℕ) :
    ((N : ℝ) * μ.real A) ^ 2 ≤
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        μ.real (T^[p.1] ⁻¹' A ∩ T^[p.2] ⁻¹' A) := by
  let ind : ℕ → X → ℝ := fun k ↦ (T^[k] ⁻¹' A).indicator 1
  have hmeas : ∀ k, MeasurableSet (T^[k] ⁻¹' A) := fun k ↦ (hT.iterate k).measurable hA
  have hint : ∀ k, Integrable (ind k) μ :=
    fun k ↦ (integrable_const (1 : ℝ)).indicator (hmeas k)
  have hint_inter : ∀ j k, Integrable ((T^[j] ⁻¹' A ∩ T^[k] ⁻¹' A).indicator (1 : X → ℝ)) μ :=
    fun j k ↦ (integrable_const (1 : ℝ)).indicator ((hmeas j).inter (hmeas k))
  let g : X → ℝ := fun x ↦ ∑ k ∈ Finset.range N, ind k x
  have hg : Integrable g μ := integrable_finsetSum _ fun k _ ↦ hint k
  have hg_sq_eq : (fun x ↦ g x ^ 2) = fun x ↦
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        (T^[p.1] ⁻¹' A ∩ T^[p.2] ⁻¹' A).indicator (1 : X → ℝ) x := by
    ext x
    simp only [g, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : x ∈ T^[p.1] ⁻¹' A <;> by_cases h2 : x ∈ T^[p.2] ⁻¹' A <;>
      simp [ind, h1, h2]
  have hg2 : Integrable (fun x ↦ g x ^ 2) μ := by
    rw [hg_sq_eq]
    exact integrable_finsetSum _ fun p _ ↦ hint_inter p.1 p.2
  have hint_g : ∫ x, g x ∂μ = (N : ℝ) * μ.real A := by
    simp only [g]
    rw [integral_finsetSum _ fun k _ ↦ hint k]
    have hk : ∀ k, ∫ x, ind k x ∂μ = μ.real A := fun k ↦ by
      rw [integral_indicator_one (hmeas k),
        (hT.iterate k).measureReal_preimage hA.nullMeasurableSet]
    simp [hk]
  have hint_g2 : ∫ x, g x ^ 2 ∂μ =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        μ.real (T^[p.1] ⁻¹' A ∩ T^[p.2] ⁻¹' A) := by
    rw [hg_sq_eq, integral_finsetSum _ fun p _ ↦ hint_inter p.1 p.2]
    exact Finset.sum_congr rfl fun p _ ↦ integral_indicator_one ((hmeas p.1).inter (hmeas p.2))
  simpa [hint_g, hint_g2] using sq_integral_le_integral_sq μ hg hg2

private theorem measureReal_preimage_inter_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {T : X → X} (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A)
    {j k : ℕ} (hjk : j ≤ k) :
    μ.real (T^[j] ⁻¹' A ∩ T^[k] ⁻¹' A) = μ.real (A ∩ T^[k - j] ⁻¹' A) := by
  have hk : k = k - j + j := (Nat.sub_add_cancel hjk).symm
  have hiter : ∀ x, T^[k] x = T^[k - j] (T^[j] x) := fun x ↦ by
    conv_lhs => rw [hk]
    exact Function.iterate_add_apply T (k - j) j x
  have hpre : T^[j] ⁻¹' A ∩ T^[k] ⁻¹' A = T^[j] ⁻¹' (A ∩ T^[k - j] ⁻¹' A) := by
    ext x
    simp [hiter x]
  have hm : MeasurableSet (A ∩ T^[k - j] ⁻¹' A) :=
    hA.inter ((hT.iterate (k - j)).measurable hA)
  rw [hpre, (hT.iterate j).measureReal_preimage hm.nullMeasurableSet]

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private theorem card_bad_upper_pairs_le (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    ((Finset.range N ×ˢ Finset.range N).filter
      (fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ p.2 - p.1 ∉ S)).card ≤
      N * ((Finset.Icc 1 N).filter (· ∉ S)).card := by
  let B := (Finset.Icc 1 N).filter (· ∉ S)
  have hfiber : ∀ j ∈ Finset.range N,
      ((Finset.range N).filter (fun k ↦ j < k ∧ k - j ∉ S)).card ≤ B.card := by
    intro j _
    refine Finset.card_le_card_of_injOn (fun k ↦ k - j) (fun k hk ↦ ?_) (fun _ hk₁ _ hk₂ h ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hk.2.2⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      dsimp only at h
      omega
  have hsub : (Finset.range N ×ˢ Finset.range N).filter
      (fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ p.2 - p.1 ∉ S) ⊆
      (Finset.range N).biUnion fun j ↦
        ((Finset.range N).filter (fun k ↦ j < k ∧ k - j ∉ S)).image (fun k ↦ (j, k)) := by
    intro ⟨j, k⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter]
    exact ⟨j, hp.1.1, k, ⟨hp.1.2, hp.2⟩, rfl⟩
  calc ((Finset.range N ×ˢ Finset.range N).filter _).card
      ≤ ((Finset.range N).biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range N,
          (((Finset.range N).filter (fun k ↦ j < k ∧ k - j ∉ S)).image (fun k ↦ (j, k))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range N, B.card := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact Finset.card_image_le.trans (hfiber j hj)
    _ = N * B.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem finite_window_recurrence_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) {S : Set ℕ} {ε : ℝ}
    (hnone : ∀ n ∈ S, 0 < n → μ.real (A ∩ T^[n] ⁻¹' A) < μ.real A ^ 2 - ε)
    (hpos_target : 0 ≤ μ.real A ^ 2 - ε) (N : ℕ) :
    ((N : ℝ) ^ 2) * ε ≤
      (N : ℝ) + 2 * (N : ℝ) * ((N - Dynamics.prefixCardIcc S N : ℕ) : ℝ) := by
  classical
  let P := Finset.range N ×ˢ Finset.range N
  let f : ℕ × ℕ → ℝ := fun p ↦ μ.real (T^[p.1] ⁻¹' A ∩ T^[p.2] ⁻¹' A)
  let B := (Finset.Icc 1 N).filter (· ∉ S)
  let diff : ℕ × ℕ → ℕ := fun p ↦ if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2
  have hf_le_one : ∀ p, f p ≤ 1 := fun p ↦
    (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  have hf_good : ∀ p ∈ P, p.1 ≠ p.2 → diff p ∈ S → f p ≤ μ.real A ^ 2 - ε := by
    intro p _ hpne hmem
    rcases le_or_gt p.1 p.2 with hle | hgt
    · have hd : 0 < p.2 - p.1 := by omega
      have hmem' : p.2 - p.1 ∈ S := by simpa [diff, hle] using hmem
      rw [show f p = μ.real (A ∩ T^[p.2 - p.1] ⁻¹' A) from
        measureReal_preimage_inter_eq μ hT hA hle]
      exact (hnone _ hmem' hd).le
    · have hd : 0 < p.1 - p.2 := by omega
      have hmem' : p.1 - p.2 ∈ S := by simpa [diff, not_le.mpr hgt] using hmem
      have hcomm : f p = μ.real (T^[p.2] ⁻¹' A ∩ T^[p.1] ⁻¹' A) := by
        dsimp [f]; rw [Set.inter_comm]
      rw [hcomm, measureReal_preimage_inter_eq μ hT hA hgt.le]
      exact (hnone _ hmem' hd).le
  let P_good := P.filter fun p ↦ p.1 ≠ p.2 ∧ diff p ∈ S
  let P_diag := P.filter fun p ↦ p.1 = p.2
  let P_bad1 := P.filter fun p ↦ p.1 < p.2 ∧ p.2 - p.1 ∉ S
  let P_bad2 := P.filter fun p ↦ p.2 < p.1 ∧ p.1 - p.2 ∉ S
  have hcover : P ⊆ P_good ∪ (P_diag ∪ (P_bad1 ∪ P_bad2)) := by
    intro p hp
    rcases eq_or_ne p.1 p.2 with heq | hne
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, heq⟩))
    · by_cases hs : diff p ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hne, hs⟩)
      · rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · simp only [diff, hlt.le, ↓reduceIte] at hs
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hlt, hs⟩)))
        · exact absurd heq hne
        · simp only [diff, not_le.mpr hgt, ↓reduceIte] at hs
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hgt, hs⟩)))
  have hsum_le : ∑ p ∈ P, f p ≤
      ∑ p ∈ P_good, f p + ∑ p ∈ P_diag, f p + ∑ p ∈ P_bad1, f p + ∑ p ∈ P_bad2, f p := by
    have hf0 : ∀ p, 0 ≤ f p := fun _ ↦ measureReal_nonneg
    calc ∑ p ∈ P, f p
        ≤ ∑ p ∈ P_good ∪ (P_diag ∪ (P_bad1 ∪ P_bad2)), f p :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun p _ _ ↦ hf0 p
      _ ≤ ∑ p ∈ P_good, f p + ∑ p ∈ P_diag ∪ (P_bad1 ∪ P_bad2), f p :=
          sum_union_le_of_nonneg hf0
      _ ≤ ∑ p ∈ P_good, f p + (∑ p ∈ P_diag, f p + ∑ p ∈ P_bad1 ∪ P_bad2, f p) := by
          gcongr; exact sum_union_le_of_nonneg hf0
      _ ≤ ∑ p ∈ P_good, f p + (∑ p ∈ P_diag, f p + (∑ p ∈ P_bad1, f p + ∑ p ∈ P_bad2, f p)) := by
          gcongr; exact sum_union_le_of_nonneg hf0
      _ = _ := by ring
  have hgood_sum : ∑ p ∈ P_good, f p ≤ (N : ℝ) ^ 2 * (μ.real A ^ 2 - ε) := by
    calc ∑ p ∈ P_good, f p
        ≤ ∑ _p ∈ P_good, (μ.real A ^ 2 - ε) :=
          Finset.sum_le_sum fun p hp ↦
            hf_good p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1
              (Finset.mem_filter.mp hp).2.2
      _ = (P_good.card : ℝ) * (μ.real A ^ 2 - ε) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P.card : ℝ) * (μ.real A ^ 2 - ε) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le P _) hpos_target
      _ = (N : ℝ) ^ 2 * (μ.real A ^ 2 - ε) := by simp [P, sq]
  have hdiag_card : P_diag.card ≤ N := by
    have hinj : P_diag.card ≤ (Finset.range N).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext <;> omega
    simpa only [Finset.card_range] using hinj
  have hbad2_card : P_bad2.card ≤ N * B.card := by
    have hbij : P_bad2.card = P_bad1.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ ?_) (fun p hp ↦ ⟨(p.2, p.1), ?_, rfl⟩)
      · simp only [P_bad2, P_bad1, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · cases p₁; cases p₂; cases h; rfl
      · simp only [P_bad1, P_bad2, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    rw [hbij]
    exact card_bad_upper_pairs_le S N
  have hdiag_sum : ∑ p ∈ P_diag, f p ≤ N :=
    (Finset.sum_le_sum fun p _ ↦ hf_le_one p).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]; exact hdiag_card)
  have hbad1_sum : ∑ p ∈ P_bad1, f p ≤ (N : ℝ) * B.card :=
    (Finset.sum_le_sum fun p _ ↦ hf_le_one p).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_bad_upper_pairs_le S N)
  have hbad2_sum : ∑ p ∈ P_bad2, f p ≤ (N : ℝ) * B.card :=
    (Finset.sum_le_sum fun p _ ↦ hf_le_one p).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hbad2_card)
  have hB_card : B.card = N - Dynamics.prefixCardIcc S N := by
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (p := (· ∈ S))
    have hIcc : (Finset.Icc 1 N).card = N := by simp
    dsimp [B]
    omega
  have hcs := sum_measureReal_inter_ge_sq μ hT hA N
  have hB_cast : (B.card : ℝ) = ((N - Dynamics.prefixCardIcc S N : ℕ) : ℝ) := by
    rw [hB_card]
  nlinarith

/-- Every subset $S \subseteq \mathbb{N}$ of upper natural density $\overline{d}(S) = 1$ is a set
of nice recurrence. -/
theorem isNiceRecurrence_of_upperDensity_eq_one.{u} {S : Set ℕ}
    (hS : Dynamics.upperNaturalDensity S = 1) :
    IsNiceRecurrence.{u} S := by
  intro X _ μ _ T hT A hA ε hε
  by_contra! hnone
  let δ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : 1 - δ < 1 := by linarith
  have hfreq := frequently_lt_of_lt_limsup
    (Dynamics.isCoboundedUnder_prefixCardIcc_div S)
    (by rw [← Dynamics.upperNaturalDensity_def, hS]; exact hδ_lt_one)
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨N, hN_ge, hN_gt⟩ := hfreq (Nat.ceil (4 / ε) + 1)
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  by_cases htarget : μ.real A ^ 2 - ε < 0
  · have hcard_ne : Dynamics.prefixCardIcc S N ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_div] at hN_gt
      have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
      linarith
    obtain ⟨n, hnS, hn1, _⟩ :=
      Set.nonempty_of_ncard_ne_zero (Dynamics.prefixCardIcc_def S N ▸ hcard_ne)
    have hlt := hnone n hnS (by omega)
    have hge : 0 ≤ μ.real (A ∩ T^[n] ⁻¹' A) := measureReal_nonneg
    linarith
  · push Not at htarget
    have hwin := finite_window_recurrence_bound μ hT hA hnone htarget N
    have hcard_le : Dynamics.prefixCardIcc S N ≤ N := Dynamics.prefixCardIcc_le S N
    have hsub_cast : ((N - Dynamics.prefixCardIcc S N : ℕ) : ℝ) =
        (N : ℝ) - (Dynamics.prefixCardIcc S N : ℝ) :=
      Nat.cast_sub hcard_le
    rw [hsub_cast] at hwin
    have hcard_gt : (1 - δ) * (N : ℝ) < (Dynamics.prefixCardIcc S N : ℝ) :=
      (lt_div_iff₀ hN_real_pos).mp hN_gt
    have hN_gt_four : 4 / ε < (N : ℝ) := by
      have hceil : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have hMN : (Nat.ceil (4 / ε) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_ge
      linarith
    have h1_lt : (N : ℝ) < (N : ℝ) ^ 2 * (ε / 4) := by
      have hmul : 4 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt_four
      nlinarith
    have hδ_le : δ ≤ ε / 4 := min_le_left _ _
    nlinarith

/-- Khintchine's recurrence theorem: the set of all positive integers is a set of nice
recurrence. -/
theorem isNiceRecurrence_Ioi_zero.{u} : IsNiceRecurrence.{u} (Set.Ioi 0) := by
  have heq : Set.Ioi 0 = Set.univ \ {0} := by
    ext n
    simp [Nat.pos_iff_ne_zero]
  refine isNiceRecurrence_of_upperDensity_eq_one ?_
  rw [heq, Dynamics.upperNaturalDensity_diff_finite Set.univ (Set.finite_singleton 0),
    Dynamics.upperNaturalDensity_univ]

end PaperLib.MeasureTheory
