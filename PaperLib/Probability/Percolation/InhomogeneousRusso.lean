module

public import PaperLib.Probability.Percolation.PivotalRusso

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Inhomogeneous Margulis–Russo Formula, Differential Comparison, and Local Surgery

Reusable inhomogeneous & two-block Margulis–Russo calculus
(`hasDerivAt_multilinearExt_comp_of_isUpperSet`, `hasDerivAt_bernoulliProdMeasure_sum_left`,
`hasDerivAt_bernoulliProdMeasure_sum_right`), cylinder lifts (`DependsOn`, `restrictEvent`,
`hasDerivAt_bernoulliProdMeasure_real_of_dependsOn`), two-block product derivatives
(`edgePivotalSet`, `vertexPivotalSet`, `hasDerivAt_bernoulliProdMeasure_prod_left_of_dependsOn`,
`hasDerivAt_bernoulliProdMeasure_prod_right_of_dependsOn`), Aizenman–Grimmett comparison
(`bernoulliProdMeasure_prod_le_of_pivotal_comparison`), and local surgery bounds
(`bernoulliProdMeasure_real_le_sum_of_local_surgery`,
`bernoulliProdMeasure_prod_real_le_sum_of_local_surgery`).

## References

* Mark Holmes, Thomas S. Salisbury, *Percolation of terraces, and enhancements for the orthant
  model*, arXiv:2208.13115 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal

/-! ### Finite-volume inhomogeneous and two-block Margulis–Russo formulas -/

section FiniteVolumeInhomogeneousRusso

private lemma pi_eq_sum_updateCoordReal {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v = ∑ i : ι, v i • updateCoordReal 0 i 1 := by
  classical
  ext j; rw [Finset.sum_apply]
  have hterm : ∀ i : ι, (v i • updateCoordReal 0 i 1) j = if j = i then v i else 0 := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · rw [updateCoordReal_of_ne _ _ hji]; simp [hji]
  simp [hterm]

/-- **Inhomogeneous one-parameter Margulis–Russo formula** on a finite index set $\iota$. -/
theorem hasDerivAt_multilinearExt_comp_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) {p : ι → ℝ → ℝ} {p' : ι → ℝ} {t : ℝ}
    {q : ι → unitInterval} (hp : ∀ i, HasDerivAt (p i) (p' i) t)
    (hq : ∀ i, (q i : ℝ) = p i t) :
    HasDerivAt (fun s ↦ multilinearExt A (fun i ↦ p i s))
      (∑ i : ι, p' i * (bernoulliProdMeasure q).real (pivotalSet A i)) t := by
  have hf : HasFDerivAt (multilinearExt A)
      (fderiv ℝ (multilinearExt A) (fun i ↦ p i t)) (fun i ↦ p i t) :=
    ((contDiff_multilinearExt A).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hf.comp_hasDerivAt t (hasDerivAt_pi.2 hp)
  have hval : fderiv ℝ (multilinearExt A) (fun i ↦ p i t) p' =
      ∑ i : ι, p' i * (bernoulliProdMeasure q).real (pivotalSet A i) := by
    conv_lhs => rw [pi_eq_sum_updateCoordReal p']
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul,
      show (fun j ↦ p j t) = fun j ↦ (q j : ℝ) from funext fun j ↦ (hq j).symm,
      fderiv_multilinearExt_coe_eq_pivotalSet_of_isUpperSet hA q i]
  simpa only [Function.comp_def, hval] using hcomp

/-- Combined profile on $\iota_1 \oplus \iota_2$: $q$ on $\iota_1$ and $s$ on $\iota_2$. -/
def sumProfile {ι₁ : Type*} (ι₂ : Type*) (q : ι₁ → unitInterval) (s : unitInterval) :
    ι₁ ⊕ ι₂ → unitInterval :=
  Sum.elim q (fun _ ↦ s)

/-- Definitional expansion of `sumProfile`. -/
theorem sumProfile_def {ι₁ : Type*} (ι₂ : Type*) (q : ι₁ → unitInterval) (s : unitInterval) :
    sumProfile ι₂ q s = Sum.elim q (fun _ ↦ s) := rfl

/-- Evaluation of `sumProfile ι₂ q s` on the left summand. -/
@[simp, grind =]
theorem sumProfile_inl {ι₁ : Type*} (ι₂ : Type*) (q : ι₁ → unitInterval) (s : unitInterval)
    (i : ι₁) : sumProfile ι₂ q s (Sum.inl i) = q i := rfl

/-- Evaluation of `sumProfile ι₂ q s` on the right summand. -/
@[simp, grind =]
theorem sumProfile_inr {ι₁ : Type*} (ι₂ : Type*) (q : ι₁ → unitInterval) (s : unitInterval)
    (j : ι₂) : sumProfile ι₂ q s (Sum.inr j) = s := rfl

/-- **Two-block left Margulis–Russo formula** on $\iota_1 \oplus \iota_2 \to \mathrm{Bool}$. -/
theorem hasDerivAt_bernoulliProdMeasure_sum_left {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : Set (ι₁ ⊕ ι₂ → Bool)} (hA : IsUpperSet A) {p : ι₁ → ℝ → ℝ} {p' : ι₁ → ℝ} {t : ℝ}
    {q : ι₁ → unitInterval} (s : unitInterval) (hp : ∀ i, HasDerivAt (p i) (p' i) t)
    (hq : ∀ i, (q i : ℝ) = p i t) :
    HasDerivAt (fun u ↦ multilinearExt A (Sum.elim (fun i ↦ p i u) (fun _ ↦ (s : ℝ))))
      (∑ i : ι₁, p' i * (bernoulliProdMeasure (sumProfile ι₂ q s)).real (pivotalSet A (Sum.inl i)))
      t := by
  let P : ι₁ ⊕ ι₂ → ℝ → ℝ := Sum.elim p (fun _ _ ↦ (s : ℝ))
  let P' : ι₁ ⊕ ι₂ → ℝ := Sum.elim p' (fun _ ↦ 0)
  have hd := hasDerivAt_multilinearExt_comp_of_isUpperSet hA (p := P) (p' := P') (t := t)
    (q := sumProfile ι₂ q s)
    (fun k ↦ match k with | .inl i => hp i | .inr _ => hasDerivAt_const t (s : ℝ))
    (fun k ↦ match k with | .inl i => hq i | .inr _ => rfl)
  rw [show (fun u ↦ multilinearExt A (fun k ↦ P k u)) =
      fun u ↦ multilinearExt A (Sum.elim (fun i ↦ p i u) (fun _ ↦ (s : ℝ))) from
      funext fun u ↦ congrArg (multilinearExt A) (funext fun k ↦ by cases k <;> rfl),
    show (∑ k : ι₁ ⊕ ι₂, P' k * (bernoulliProdMeasure (sumProfile ι₂ q s)).real (pivotalSet A k)) =
      ∑ i : ι₁, p' i * (bernoulliProdMeasure (sumProfile ι₂ q s)).real
        (pivotalSet A (Sum.inl i)) from by rw [Fintype.sum_sum_type]; simp [P']] at hd
  exact hd

/-- **Two-block right Margulis–Russo formula** on $\iota_1 \oplus \iota_2 \to \mathrm{Bool}$. -/
theorem hasDerivAt_bernoulliProdMeasure_sum_right {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : Set (ι₁ ⊕ ι₂ → Bool)} (hA : IsUpperSet A) (q : ι₁ → unitInterval) (s : unitInterval) :
    HasDerivAt (fun u ↦ multilinearExt A (Sum.elim (fun i ↦ (q i : ℝ)) (fun _ ↦ u)))
      (∑ j : ι₂, (bernoulliProdMeasure (sumProfile ι₂ q s)).real (pivotalSet A (Sum.inr j)))
      (s : ℝ) := by
  let P : ι₁ ⊕ ι₂ → ℝ → ℝ := Sum.elim (fun i _ ↦ (q i : ℝ)) (fun _ u ↦ u)
  let P' : ι₁ ⊕ ι₂ → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hd := hasDerivAt_multilinearExt_comp_of_isUpperSet hA (p := P) (p' := P') (t := (s : ℝ))
    (q := sumProfile ι₂ q s)
    (fun k ↦ match k with
      | .inl i => hasDerivAt_const (s : ℝ) (q i : ℝ)
      | .inr _ => hasDerivAt_id _)
    (fun k ↦ by cases k <;> rfl)
  rw [show (fun u ↦ multilinearExt A (fun k ↦ P k u)) =
      fun u ↦ multilinearExt A (Sum.elim (fun i ↦ (q i : ℝ)) (fun _ ↦ u)) from
      funext fun u ↦ congrArg (multilinearExt A) (funext fun k ↦ by cases k <;> rfl),
    show (∑ k : ι₁ ⊕ ι₂, P' k * (bernoulliProdMeasure (sumProfile ι₂ q s)).real (pivotalSet A k)) =
      ∑ j : ι₂, (bernoulliProdMeasure (sumProfile ι₂ q s)).real (pivotalSet A (Sum.inr j)) from by
      rw [Fintype.sum_sum_type]; simp [P']] at hd
  exact hd

end FiniteVolumeInhomogeneousRusso

/-! ### Finite-coordinate cylinder events and arbitrary-index lift -/

section CylinderEvents

/-- An event $A \subseteq (\iota \to \mathrm{Bool})$ depends only on $S \subseteq \iota$. -/
def DependsOn {ι : Type*} (A : Set (ι → Bool)) (S : Finset ι) : Prop :=
  ∀ ω ω' : ι → Bool, (∀ i ∈ S, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

/-- Definitional expansion of `DependsOn`. -/
theorem dependsOn_def {ι : Type*} (A : Set (ι → Bool)) (S : Finset ι) :
    DependsOn A S ↔ ∀ ω ω' : ι → Bool, (∀ i ∈ S, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A) := Iff.rfl

/-- Enlarging the supporting finite coordinate set preserves `DependsOn`. -/
theorem DependsOn.mono {ι : Type*} {A : Set (ι → Bool)} {S T : Finset ι}
    (hA : DependsOn A S) (hST : S ⊆ T) : DependsOn A T :=
  fun ω ω' h ↦ hA ω ω' fun i hi ↦ h i (hST hi)

/-- Extending $\xi : S \to \mathrm{Bool}$ to $\iota \to \mathrm{Bool}$ by `false` outside $S$. -/
noncomputable def extendByFalse {ι : Type*} (S : Finset ι) (ξ : S → Bool) (i : ι) : Bool := by
  classical exact if hi : i ∈ S then ξ ⟨i, hi⟩ else false

/-- Definitional expansion of `extendByFalse`. -/
theorem extendByFalse_def {ι : Type*} (S : Finset ι) (ξ : S → Bool) (i : ι) :
    extendByFalse S ξ i =
      @dite Bool (i ∈ S) (Classical.propDecidable _) (fun hi ↦ ξ ⟨i, hi⟩) (fun _ ↦ false) := by
  classical by_cases hi : i ∈ S <;> simp [extendByFalse, hi]

/-- Evaluating `extendByFalse S ξ` at $i \in S$ recovers $\xi(\langle i, hi \rangle)$. -/
@[simp, grind =]
theorem extendByFalse_of_mem {ι : Type*} (S : Finset ι) (ξ : S → Bool) {i : ι} (hi : i ∈ S) :
    extendByFalse S ξ i = ξ ⟨i, hi⟩ := by classical simp [extendByFalse, hi]

/-- Evaluating `extendByFalse S ξ` at $i \notin S$ gives `false`. -/
@[simp, grind =]
theorem extendByFalse_of_notMem {ι : Type*} (S : Finset ι) (ξ : S → Bool) {i : ι} (hi : i ∉ S) :
    extendByFalse S ξ i = false := by classical simp [extendByFalse, hi]

/-- Restriction of $A \subseteq (\iota \to \mathrm{Bool})$ to $S \to \mathrm{Bool}$. -/
def restrictEvent {ι : Type*} (A : Set (ι → Bool)) (S : Finset ι) : Set (S → Bool) :=
  {ξ | extendByFalse S ξ ∈ A}

/-- Definitional expansion of `restrictEvent`. -/
theorem restrictEvent_def {ι : Type*} (A : Set (ι → Bool)) (S : Finset ι) :
    restrictEvent A S = {ξ | extendByFalse S ξ ∈ A} := rfl

/-- Membership characterization of `restrictEvent A S`. -/
@[simp, grind =]
theorem mem_restrictEvent {ι : Type*} {A : Set (ι → Bool)} {S : Finset ι} {ξ : S → Bool} :
    ξ ∈ restrictEvent A S ↔ extendByFalse S ξ ∈ A := Iff.rfl

/-- If $A$ depends only on $S$, then $A = \mathrm{domRestrict}_S^{-1}(A|_S)$. -/
theorem preimage_domRestrict_restrictEvent {ι : Type*} {A : Set (ι → Bool)} {S : Finset ι}
    (hA : DependsOn A S) : (S : Set ι).domRestrict ⁻¹' restrictEvent A S = A := by
  ext ω; simp only [Set.mem_preimage]
  exact hA (extendByFalse S ((S : Set ι).domRestrict ω)) ω fun i hi ↦ by
    simp [Set.domRestrict_apply, hi]

/-- Every event depending on a finite set $S$ is measurable. -/
theorem measurableSet_of_dependsOn {ι : Type*} {A : Set (ι → Bool)} {S : Finset ι}
    (hA : DependsOn A S) : MeasurableSet A := by
  rw [← preimage_domRestrict_restrictEvent hA]
  exact (by rw [measurableSpace_pi_bool_eq_top]; trivial :
      MeasurableSet (restrictEvent A S)).preimage
    (Measurable.of_eval fun i : S ↦ measurable_pi_apply (i : ι))

/-- Restricting an increasing event to $S \to \mathrm{Bool}$ preserves `IsUpperSet`. -/
theorem isUpperSet_restrictEvent {ι : Type*} {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (S : Finset ι) : IsUpperSet (restrictEvent A S) := fun ξ ξ' hle hξ ↦
  hA (fun i ↦ by by_cases hi : i ∈ S <;> [simp [hi, hle ⟨i, hi⟩]; simp [hi]]) hξ

/-- Probability equality under restriction when $A$ depends only on $S$. -/
theorem bernoulliProdMeasure_real_eq_restrictEvent {ι : Type*} (p : ι → unitInterval)
    {A : Set (ι → Bool)} {S : Finset ι} (hA : DependsOn A S) :
    (bernoulliProdMeasure p).real A =
      (bernoulliProdMeasure (fun i : S ↦ p i)).real (restrictEvent A S) := by
  have hmeas_rest : MeasurableSet (restrictEvent A S) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hmap : (bernoulliProdMeasure p).map (S : Set ι).domRestrict =
      bernoulliProdMeasure (fun i : S ↦ p i) :=
    map_domRestrict_bernoulliProdMeasure p (S : Set ι)
  rw [← hmap, measureReal_def, measureReal_def,
    Measure.map_apply (Set.measurable_restrict (S : Set ι)) hmeas_rest,
    preimage_domRestrict_restrictEvent hA]

/-- If $A$ depends only on $S$ and $i \notin S$, then `pivotalSet A i = ∅`. -/
theorem pivotalSet_eq_empty_of_notMem_of_dependsOn {ι : Type*} {A : Set (ι → Bool)}
    {S : Finset ι} (hA : DependsOn A S) {i : ι} (hi : i ∉ S) : pivotalSet A i = ∅ := by
  ext ω; simp only [mem_pivotalSet, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro h1
  refine (hA _ _ fun j hj ↦ ?_).mp h1
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  rw [setCoord_of_ne _ _ hji, setCoord_of_ne _ _ hji]

/-- If $A$ depends only on $S$ and $i \in S$, `pivotalSet A i` lifts `pivotalSet (A|_S) i`. -/
theorem preimage_domRestrict_pivotalSet_restrictEvent {ι : Type*} {A : Set (ι → Bool)}
    {S : Finset ι} (hA : DependsOn A S) {i : ι} (hi : i ∈ S) :
    (S : Set ι).domRestrict ⁻¹' pivotalSet (restrictEvent A S) ⟨i, hi⟩ = pivotalSet A i := by
  ext ω; simp only [Set.mem_preimage, mem_pivotalSet, mem_restrictEvent]
  have hagree : ∀ b : Bool, ∀ j ∈ S,
      extendByFalse S (setCoord ((S : Set ι).domRestrict ω) ⟨i, hi⟩ b) j = setCoord ω i b j := by
    intro b j hj; rw [extendByFalse_of_mem S _ hj]
    by_cases hji : j = i
    · subst hji; simp
    · rw [setCoord_of_ne _ _ (fun h ↦ hji (congrArg Subtype.val h)),
        setCoord_of_ne _ _ hji, Set.domRestrict_apply]
  rw [hA _ _ (hagree true), hA _ _ (hagree false)]

/-- Pivotal probability equality under restriction when $A$ depends only on $S$ and $i \in S$. -/
theorem bernoulliProdMeasure_real_pivotalSet_eq_restrictEvent {ι : Type*} (p : ι → unitInterval)
    {A : Set (ι → Bool)} {S : Finset ι} (hA : DependsOn A S) {i : ι} (hi : i ∈ S) :
    (bernoulliProdMeasure p).real (pivotalSet A i) =
      (bernoulliProdMeasure (fun j : S ↦ p j)).real (pivotalSet (restrictEvent A S) ⟨i, hi⟩) := by
  have hmeas_rest : MeasurableSet (pivotalSet (restrictEvent A S) ⟨i, hi⟩) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hmap : (bernoulliProdMeasure p).map (S : Set ι).domRestrict =
      bernoulliProdMeasure (fun j : S ↦ p j) :=
    map_domRestrict_bernoulliProdMeasure p (S : Set ι)
  rw [← hmap, measureReal_def, measureReal_def,
    Measure.map_apply (Set.measurable_restrict (S : Set ι)) hmeas_rest,
    preimage_domRestrict_pivotalSet_restrictEvent hA hi]

/-- **Arbitrary-index cylinder inhomogeneous Margulis–Russo formula**. -/
theorem hasDerivAt_bernoulliProdMeasure_real_of_dependsOn {ι : Type*} {S : Finset ι}
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (hdep : DependsOn A S)
    {p : ι → ℝ → unitInterval} {p' : ι → ℝ} {t : ℝ}
    (hp : ∀ i ∈ S, HasDerivAt (fun u ↦ (p i u : ℝ)) (p' i) t) :
    HasDerivAt (fun u ↦ (bernoulliProdMeasure (fun i ↦ p i u)).real A)
      (∑ i ∈ S, p' i * (bernoulliProdMeasure (fun i ↦ p i t)).real (pivotalSet A i)) t := by
  have hd := hasDerivAt_multilinearExt_comp_of_isUpperSet
    (A := restrictEvent A S) (isUpperSet_restrictEvent hA S)
    (p := fun i : S ↦ fun u ↦ (p i u : ℝ)) (p' := fun i : S ↦ p' i) (t := t)
    (q := fun i : S ↦ p i t) (fun i ↦ hp i.val i.property) (fun _ ↦ rfl)
  rw [show (fun u ↦ multilinearExt (restrictEvent A S) (fun i : S ↦ (p i u : ℝ))) =
      fun u ↦ (bernoulliProdMeasure (fun i ↦ p i u)).real A from funext fun u ↦ by
        rw [multilinearExt_coe_eq_bernoulliProdMeasure_real,
          bernoulliProdMeasure_real_eq_restrictEvent _ hdep],
    show (∑ i : S, p' i * (bernoulliProdMeasure (fun j : S ↦ p j t)).real
        (pivotalSet (restrictEvent A S) i)) =
      ∑ i ∈ S, p' i * (bernoulliProdMeasure (fun j ↦ p j t)).real (pivotalSet A i) from by
        rw [← Finset.sum_attach S]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [bernoulliProdMeasure_real_pivotalSet_eq_restrictEvent _ hdep i.property]] at hd
  exact hd

end CylinderEvents

/-! ### Two-block product-space bridge, pivotality, and Margulis–Russo formulas -/

section TwoBlockProductSpace

/-- Canonical measurable isomorphism $(\iota_1 \oplus \iota_2 \to \mathrm{Bool}) \simeq_{\mathrm{m}}
(\iota_1 \to \mathrm{Bool}) \times (\iota_2 \to \mathrm{Bool})$. -/
def sumArrowMeasurableEquivProdArrow (ι₁ ι₂ : Type*) :
    (ι₁ ⊕ ι₂ → Bool) ≃ᵐ (ι₁ → Bool) × (ι₂ → Bool) where
  toEquiv := Equiv.sumArrowEquivProdArrow ι₁ ι₂ Bool
  measurable_toFun :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j))
  measurable_invFun := Measurable.of_eval fun k ↦ match k with
    | .inl i => (measurable_pi_apply i).comp measurable_fst
    | .inr j => (measurable_pi_apply j).comp measurable_snd

/-- Forward evaluation of `sumArrowMeasurableEquivProdArrow`. -/
@[simp, grind =]
theorem sumArrowMeasurableEquivProdArrow_apply {ι₁ ι₂ : Type*} (ω : ι₁ ⊕ ι₂ → Bool) :
    sumArrowMeasurableEquivProdArrow ι₁ ι₂ ω = (fun i ↦ ω (Sum.inl i), fun j ↦ ω (Sum.inr j)) :=
  rfl

/-- Inverse evaluation of `sumArrowMeasurableEquivProdArrow` on left indices. -/
@[simp, grind =]
theorem sumArrowMeasurableEquivProdArrow_symm_apply_inl {ι₁ ι₂ : Type*}
    (z : (ι₁ → Bool) × (ι₂ → Bool)) (i : ι₁) :
    (sumArrowMeasurableEquivProdArrow ι₁ ι₂).symm z (Sum.inl i) = z.1 i := rfl

/-- Inverse evaluation of `sumArrowMeasurableEquivProdArrow` on right indices. -/
@[simp, grind =]
theorem sumArrowMeasurableEquivProdArrow_symm_apply_inr {ι₁ ι₂ : Type*}
    (z : (ι₁ → Bool) × (ι₂ → Bool)) (j : ι₂) :
    (sumArrowMeasurableEquivProdArrow ι₁ ι₂).symm z (Sum.inr j) = z.2 j := rfl

/-- `sumArrowMeasurableEquivProdArrow` preserves `bernoulliProdMeasure (Sum.elim p q)`. -/
theorem measurePreserving_sumArrowMeasurableEquivProdArrow {ι₁ ι₂ : Type*}
    (p : ι₁ → unitInterval) (q : ι₂ → unitInterval) :
    MeasurePreserving (sumArrowMeasurableEquivProdArrow ι₁ ι₂)
      (bernoulliProdMeasure (Sum.elim p q))
      ((bernoulliProdMeasure p).prod (bernoulliProdMeasure q)) := by
  refine ⟨(sumArrowMeasurableEquivProdArrow ι₁ ι₂).measurable, ?_⟩
  rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def, bernoulliProdMeasure_def]
  change (Measure.infinitePi (fun k ↦ bernoulliMeasure true false (Sum.elim p q k))).map
      (fun x ↦ (fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j))) = _
  rw [TauCeti.Probability.infinitePi_map_pair_comp _ Sum.inr_injective
    Set.isCompl_range_inl_range_inr.disjoint,
    Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective]; rfl

/-- `sumArrowMeasurableEquivProdArrow` transports `sumProfile ι₂ p s` to the product measure. -/
theorem measurePreserving_sumArrowMeasurableEquivProdArrow_sumProfile {ι₁ ι₂ : Type*}
    (p : ι₁ → unitInterval) (s : unitInterval) :
    MeasurePreserving (sumArrowMeasurableEquivProdArrow ι₁ ι₂)
      (bernoulliProdMeasure (sumProfile ι₂ p s))
      ((bernoulliProdMeasure p).prod (bernoulliHomMeasure ι₂ s)) :=
  measurePreserving_sumArrowMeasurableEquivProdArrow p (fun _ ↦ s)

/-- Edge-pivotal set on $(\iota_1 \to \mathrm{Bool}) \times (\iota_2 \to \mathrm{Bool})$. -/
def edgePivotalSet {ι₁ ι₂ : Type*} (A : Set ((ι₁ → Bool) × (ι₂ → Bool))) (e : ι₁) :
    Set ((ι₁ → Bool) × (ι₂ → Bool)) :=
  {z | (setCoord z.1 e true, z.2) ∈ A ∧ (setCoord z.1 e false, z.2) ∉ A}

/-- Definitional expansion of `edgePivotalSet`. -/
theorem edgePivotalSet_def {ι₁ ι₂ : Type*} (A : Set ((ι₁ → Bool) × (ι₂ → Bool))) (e : ι₁) :
    edgePivotalSet A e =
      {z | (setCoord z.1 e true, z.2) ∈ A ∧ (setCoord z.1 e false, z.2) ∉ A} := rfl

/-- Membership characterization of `edgePivotalSet`. -/
@[simp, grind =]
theorem mem_edgePivotalSet {ι₁ ι₂ : Type*} {A : Set ((ι₁ → Bool) × (ι₂ → Bool))} {e : ι₁}
    {z : (ι₁ → Bool) × (ι₂ → Bool)} :
    z ∈ edgePivotalSet A e ↔ (setCoord z.1 e true, z.2) ∈ A ∧ (setCoord z.1 e false, z.2) ∉ A :=
  Iff.rfl

/-- Vertex-pivotal set on $(\iota_1 \to \mathrm{Bool}) \times (\iota_2 \to \mathrm{Bool})$. -/
def vertexPivotalSet {ι₁ ι₂ : Type*} (A : Set ((ι₁ → Bool) × (ι₂ → Bool))) (x : ι₂) :
    Set ((ι₁ → Bool) × (ι₂ → Bool)) :=
  {z | (z.1, setCoord z.2 x true) ∈ A ∧ (z.1, setCoord z.2 x false) ∉ A}

/-- Definitional expansion of `vertexPivotalSet`. -/
theorem vertexPivotalSet_def {ι₁ ι₂ : Type*} (A : Set ((ι₁ → Bool) × (ι₂ → Bool))) (x : ι₂) :
    vertexPivotalSet A x =
      {z | (z.1, setCoord z.2 x true) ∈ A ∧ (z.1, setCoord z.2 x false) ∉ A} := rfl

/-- Membership characterization of `vertexPivotalSet`. -/
@[simp, grind =]
theorem mem_vertexPivotalSet {ι₁ ι₂ : Type*} {A : Set ((ι₁ → Bool) × (ι₂ → Bool))} {x : ι₂}
    {z : (ι₁ → Bool) × (ι₂ → Bool)} :
    z ∈ vertexPivotalSet A x ↔ (z.1, setCoord z.2 x true) ∈ A ∧ (z.1, setCoord z.2 x false) ∉ A :=
  Iff.rfl

private lemma preimage_sumArrow_isUpperSet {ι₁ ι₂ : Type*} {A : Set ((ι₁ → Bool) × (ι₂ → Bool))}
    (hA : IsUpperSet A) : IsUpperSet (sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' A) :=
  fun _ _ hle hω ↦ hA ⟨fun i ↦ hle (Sum.inl i), fun j ↦ hle (Sum.inr j)⟩ hω

private lemma preimage_sumArrow_dependsOn {ι₁ ι₂ : Type*} {A : Set ((ι₁ → Bool) × (ι₂ → Bool))}
    {S₁ : Finset ι₁} {S₂ : Finset ι₂}
    (hdep : ∀ z z' : (ι₁ → Bool) × (ι₂ → Bool),
      (∀ e ∈ S₁, z.1 e = z'.1 e) → (∀ x ∈ S₂, z.2 x = z'.2 x) → (z ∈ A ↔ z' ∈ A)) :
    DependsOn (sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' A) (S₁.disjSum S₂) :=
  fun _ _ h ↦ hdep _ _ (fun e he ↦ h (Sum.inl e) (Finset.inl_mem_disjSum.mpr he))
    (fun x hx ↦ h (Sum.inr x) (Finset.inr_mem_disjSum.mpr hx))

private lemma preimage_sumArrow_edgePivotalSet {ι₁ ι₂ : Type*}
    (A : Set ((ι₁ → Bool) × (ι₂ → Bool))) (e : ι₁) :
    sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' edgePivotalSet A e =
      pivotalSet (sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' A) (Sum.inl e) := by
  ext ω; simp only [Set.mem_preimage, mem_edgePivotalSet, mem_pivotalSet,
    sumArrowMeasurableEquivProdArrow_apply]
  have hcoord : ∀ b : Bool, (setCoord (fun i ↦ ω (Sum.inl i)) e b, fun j ↦ ω (Sum.inr j)) =
      (fun i ↦ setCoord ω (Sum.inl e) b (Sum.inl i),
        fun j ↦ setCoord ω (Sum.inl e) b (Sum.inr j)) := fun b ↦
    Prod.ext (funext fun i ↦ by
      dsimp only; by_cases hie : i = e
      · subst hie; simp
      · rw [setCoord_of_ne _ _ hie, setCoord_of_ne _ _ (fun h ↦ hie (Sum.inl.inj h))])
      (funext fun j ↦ by dsimp only; rw [setCoord_of_ne _ _ (by simp)])
  rw [hcoord true, hcoord false]

private lemma preimage_sumArrow_vertexPivotalSet {ι₁ ι₂ : Type*}
    (A : Set ((ι₁ → Bool) × (ι₂ → Bool))) (x : ι₂) :
    sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' vertexPivotalSet A x =
      pivotalSet (sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' A) (Sum.inr x) := by
  ext ω; simp only [Set.mem_preimage, mem_vertexPivotalSet, mem_pivotalSet,
    sumArrowMeasurableEquivProdArrow_apply]
  have hcoord : ∀ b : Bool, (fun i ↦ ω (Sum.inl i), setCoord (fun j ↦ ω (Sum.inr j)) x b) =
      (fun i ↦ setCoord ω (Sum.inr x) b (Sum.inl i),
        fun j ↦ setCoord ω (Sum.inr x) b (Sum.inr j)) := fun b ↦
    Prod.ext (funext fun i ↦ by dsimp only; rw [setCoord_of_ne _ _ (by simp)])
      (funext fun j ↦ by
        dsimp only; by_cases hjx : j = x
        · subst hjx; simp
        · rw [setCoord_of_ne _ _ hjx, setCoord_of_ne _ _ (fun h ↦ hjx (Sum.inr.inj h))])
  rw [hcoord true, hcoord false]

private lemma prod_measureReal_eq_sumProfile {ι₁ ι₂ : Type*}
    (p : ι₁ → unitInterval) (s : unitInterval) {B : Set ((ι₁ → Bool) × (ι₂ → Bool))}
    (hB : MeasurableSet B) :
    ((bernoulliProdMeasure p).prod (bernoulliHomMeasure ι₂ s)).real B =
      (bernoulliProdMeasure (sumProfile ι₂ p s)).real
        (sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' B) := by
  have hmp := measurePreserving_sumArrowMeasurableEquivProdArrow_sumProfile (ι₂ := ι₂) p s
  rw [measureReal_def, measureReal_def, hmp.measure_preimage hB.nullMeasurableSet]

/-- Every two-block event depending on finite sets $S_1 \subseteq \iota_1, S_2 \subseteq \iota_2$
is measurable. -/
theorem measurableSet_prod_of_dependsOn {ι₁ ι₂ : Type*} {S₁ : Finset ι₁} {S₂ : Finset ι₂}
    {A : Set ((ι₁ → Bool) × (ι₂ → Bool))}
    (hdep : ∀ z z' : (ι₁ → Bool) × (ι₂ → Bool),
      (∀ e ∈ S₁, z.1 e = z'.1 e) → (∀ x ∈ S₂, z.2 x = z'.2 x) → (z ∈ A ↔ z' ∈ A)) :
    MeasurableSet A := by
  rw [show A = (sumArrowMeasurableEquivProdArrow ι₁ ι₂).symm ⁻¹'
      (sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' A) from by ext z; simp]
  exact (measurableSet_of_dependsOn (preimage_sumArrow_dependsOn hdep)).preimage
    (sumArrowMeasurableEquivProdArrow ι₁ ι₂).symm.measurable

/-- Measurability of `edgePivotalSet A e` for a measurable two-block event $A$. -/
theorem measurableSet_edgePivotalSet {ι₁ ι₂ : Type*} {A : Set ((ι₁ → Bool) × (ι₂ → Bool))}
    (hA : MeasurableSet A) (e : ι₁) : MeasurableSet (edgePivotalSet A e) := by
  rw [show edgePivotalSet A e = (sumArrowMeasurableEquivProdArrow ι₁ ι₂).symm ⁻¹'
      pivotalSet (sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' A) (Sum.inl e) from by
        rw [← preimage_sumArrow_edgePivotalSet]; ext z; simp]
  exact (measurableSet_pivotalSet (hA.preimage (sumArrowMeasurableEquivProdArrow ι₁ ι₂).measurable)
    (Sum.inl e)).preimage (sumArrowMeasurableEquivProdArrow ι₁ ι₂).symm.measurable

/-- Measurability of `vertexPivotalSet A x` for a measurable two-block event $A$. -/
theorem measurableSet_vertexPivotalSet {ι₁ ι₂ : Type*} {A : Set ((ι₁ → Bool) × (ι₂ → Bool))}
    (hA : MeasurableSet A) (x : ι₂) : MeasurableSet (vertexPivotalSet A x) := by
  rw [show vertexPivotalSet A x = (sumArrowMeasurableEquivProdArrow ι₁ ι₂).symm ⁻¹'
      pivotalSet (sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' A) (Sum.inr x) from by
        rw [← preimage_sumArrow_vertexPivotalSet]; ext z; simp]
  exact (measurableSet_pivotalSet (hA.preimage (sumArrowMeasurableEquivProdArrow ι₁ ι₂).measurable)
    (Sum.inr x)).preimage (sumArrowMeasurableEquivProdArrow ι₁ ι₂).symm.measurable

/-- **Two-block left-derivative Margulis–Russo formula** on
$(\iota_1 \to \mathrm{Bool}) \times (\iota_2 \to \mathrm{Bool})$. -/
theorem hasDerivAt_bernoulliProdMeasure_prod_left_of_dependsOn {ι₁ ι₂ : Type*}
    {S₁ : Finset ι₁} {S₂ : Finset ι₂} {A : Set ((ι₁ → Bool) × (ι₂ → Bool))}
    (hA : IsUpperSet A)
    (hdep : ∀ z z' : (ι₁ → Bool) × (ι₂ → Bool),
      (∀ e ∈ S₁, z.1 e = z'.1 e) → (∀ x ∈ S₂, z.2 x = z'.2 x) → (z ∈ A ↔ z' ∈ A))
    {p : ι₁ → ℝ → unitInterval} {p' : ι₁ → ℝ} {t : ℝ} (s : unitInterval)
    (hp : ∀ e ∈ S₁, HasDerivAt (fun u ↦ (p e u : ℝ)) (p' e) t) :
    HasDerivAt
      (fun u ↦ ((bernoulliProdMeasure (fun e ↦ p e u)).prod (bernoulliHomMeasure ι₂ s)).real A)
      (∑ e ∈ S₁, p' e * ((bernoulliProdMeasure (fun e ↦ p e t)).prod
        (bernoulliHomMeasure ι₂ s)).real (edgePivotalSet A e)) t := by
  have hmA := measurableSet_prod_of_dependsOn hdep
  let A' := sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' A
  have hd := hasDerivAt_bernoulliProdMeasure_real_of_dependsOn
    (preimage_sumArrow_isUpperSet hA) (preimage_sumArrow_dependsOn hdep)
    (p := fun k u ↦ sumProfile ι₂ (fun e ↦ p e u) s k) (p' := Sum.elim p' (fun _ ↦ 0)) (t := t)
    fun k hk ↦ match k with
      | .inl e => hp e (Finset.inl_mem_disjSum.mp hk)
      | .inr _ => hasDerivAt_const t (s : ℝ)
  rw [show (fun u ↦ (bernoulliProdMeasure (fun k ↦ sumProfile ι₂ (fun e ↦ p e u) s k)).real A') =
      fun u ↦ ((bernoulliProdMeasure (fun e ↦ p e u)).prod (bernoulliHomMeasure ι₂ s)).real A from
      funext fun u ↦ (prod_measureReal_eq_sumProfile (fun e ↦ p e u) s hmA).symm,
    show (∑ k ∈ S₁.disjSum S₂, Sum.elim p' (fun _ ↦ (0 : ℝ)) k *
        (bernoulliProdMeasure (fun k ↦ sumProfile ι₂ (fun e ↦ p e t) s k)).real
          (pivotalSet A' k)) =
      ∑ e ∈ S₁, p' e * ((bernoulliProdMeasure (fun e ↦ p e t)).prod
        (bernoulliHomMeasure ι₂ s)).real (edgePivotalSet A e) from by
      rw [Finset.sum_disjSum]; simp only [Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [prod_measureReal_eq_sumProfile (fun e ↦ p e t) s (measurableSet_edgePivotalSet hmA e),
          preimage_sumArrow_edgePivotalSet]] at hd
  exact hd

/-- **Two-block right-derivative Margulis–Russo formula** on
$(\iota_1 \to \mathrm{Bool}) \times (\iota_2 \to \mathrm{Bool})$. -/
theorem hasDerivAt_bernoulliProdMeasure_prod_right_of_dependsOn {ι₁ ι₂ : Type*}
    {S₁ : Finset ι₁} {S₂ : Finset ι₂} {A : Set ((ι₁ → Bool) × (ι₂ → Bool))}
    (hA : IsUpperSet A)
    (hdep : ∀ z z' : (ι₁ → Bool) × (ι₂ → Bool),
      (∀ e ∈ S₁, z.1 e = z'.1 e) → (∀ x ∈ S₂, z.2 x = z'.2 x) → (z ∈ A ↔ z' ∈ A))
    (q : ι₁ → unitInterval) {s : ℝ → unitInterval} {s' t : ℝ}
    (hs : HasDerivAt (fun u ↦ (s u : ℝ)) s' t) :
    HasDerivAt
      (fun u ↦ ((bernoulliProdMeasure q).prod (bernoulliHomMeasure ι₂ (s u))).real A)
      (s' * ∑ x ∈ S₂, ((bernoulliProdMeasure q).prod
        (bernoulliHomMeasure ι₂ (s t))).real (vertexPivotalSet A x)) t := by
  have hmA := measurableSet_prod_of_dependsOn hdep
  let A' := sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' A
  have hd := hasDerivAt_bernoulliProdMeasure_real_of_dependsOn
    (preimage_sumArrow_isUpperSet hA) (preimage_sumArrow_dependsOn hdep)
    (p := fun k u ↦ sumProfile ι₂ q (s u) k) (p' := Sum.elim (fun _ ↦ 0) (fun _ ↦ s')) (t := t)
    fun k _ ↦ match k with | .inl e => hasDerivAt_const t (q e : ℝ) | .inr _ => hs
  rw [show (fun u ↦ (bernoulliProdMeasure (fun k ↦ sumProfile ι₂ q (s u) k)).real A') =
      fun u ↦ ((bernoulliProdMeasure q).prod (bernoulliHomMeasure ι₂ (s u))).real A from
      funext fun u ↦ (prod_measureReal_eq_sumProfile q (s u) hmA).symm,
    show (∑ k ∈ S₁.disjSum S₂, Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ s') k *
        (bernoulliProdMeasure (fun k ↦ sumProfile ι₂ q (s t) k)).real (pivotalSet A' k)) =
      s' * ∑ x ∈ S₂, ((bernoulliProdMeasure q).prod
        (bernoulliHomMeasure ι₂ (s t))).real (vertexPivotalSet A x) from by
      rw [Finset.sum_disjSum]; simp only [Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [prod_measureReal_eq_sumProfile q (s t) (measurableSet_vertexPivotalSet hmA x),
          preimage_sumArrow_vertexPivotalSet]] at hd
  exact hd

end TwoBlockProductSpace

/-! ### Aizenman–Grimmett differential-inequality integration -/

section DifferentialComparison

/-- **Aizenman–Grimmett differential-inequality integration**: if $t_2 - t_1 \le c(s_2 - s_1)$
with $c > 0$, $p'_e \ge 0$, and $c \sum_{e \in S_1} p'_e(u) \mathbb{P}_{u, s}(\mathrm{Piv}_e)$
is bounded above by $\sum_{x \in S_2} \mathbb{P}_{u, s}(\mathrm{Piv}_x)$ on
$[t_1, t_2] \times [s_1, s_2]$, then $\mathbb{P}_{t_2, s_1}(A) \le \mathbb{P}_{t_1, s_2}(A)$. -/
theorem bernoulliProdMeasure_prod_le_of_pivotal_comparison {ι₁ ι₂ : Type*}
    {S₁ : Finset ι₁} {S₂ : Finset ι₂} {A : Set ((ι₁ → Bool) × (ι₂ → Bool))}
    (hA : IsUpperSet A)
    (hdep : ∀ z z' : (ι₁ → Bool) × (ι₂ → Bool),
      (∀ e ∈ S₁, z.1 e = z'.1 e) → (∀ x ∈ S₂, z.2 x = z'.2 x) → (z ∈ A ↔ z' ∈ A))
    {p : ι₁ → ℝ → unitInterval} {p' : ι₁ → ℝ → ℝ}
    {t₁ t₂ c : ℝ} {s₁ s₂ : unitInterval}
    (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂) (hc : 0 < c) (hslope : t₂ - t₁ ≤ c * ((s₂ : ℝ) - (s₁ : ℝ)))
    (hp : ∀ e ∈ S₁, ∀ u ∈ Set.Icc t₁ t₂, HasDerivAt (fun v ↦ (p e v : ℝ)) (p' e u) u)
    (hp'_nonneg : ∀ e ∈ S₁, ∀ u ∈ Set.Icc t₁ t₂, 0 ≤ p' e u)
    (hcomp : ∀ u ∈ Set.Icc t₁ t₂, ∀ s : unitInterval, s ∈ Set.Icc s₁ s₂ →
      c * (∑ e ∈ S₁, p' e u * ((bernoulliProdMeasure (fun e ↦ p e u)).prod
          (bernoulliHomMeasure ι₂ s)).real (edgePivotalSet A e)) ≤
        ∑ x ∈ S₂, ((bernoulliProdMeasure (fun e ↦ p e u)).prod
          (bernoulliHomMeasure ι₂ s)).real (vertexPivotalSet A x)) :
    ((bernoulliProdMeasure (fun e ↦ p e t₂)).prod (bernoulliHomMeasure ι₂ s₁)).real A ≤
      ((bernoulliProdMeasure (fun e ↦ p e t₁)).prod (bernoulliHomMeasure ι₂ s₂)).real A := by
  have hmA := measurableSet_prod_of_dependsOn hdep
  let A' := sumArrowMeasurableEquivProdArrow ι₁ ι₂ ⁻¹' A
  have hA' : IsUpperSet A' := preimage_sumArrow_isUpperSet hA
  have hdep' : DependsOn A' (S₁.disjSum S₂) := preimage_sumArrow_dependsOn hdep
  let lam : ℝ → ℝ := fun τ ↦ t₂ - τ * (t₂ - t₁)
  let sigR : ℝ → ℝ := fun τ ↦ (s₁ : ℝ) + τ * ((s₂ : ℝ) - (s₁ : ℝ))
  let sig : ℝ → unitInterval := fun τ ↦ Set.projIcc 0 1 zero_le_one (sigR τ)
  have hlam_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, lam τ ∈ Set.Icc t₁ t₂ := fun τ hτ ↦
    ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩
  have hsig_coe : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (sig τ : ℝ) = sigR τ := fun τ hτ ↦ by
    have hs_real : (s₁ : ℝ) ≤ (s₂ : ℝ) := hs
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨le_trans s₁.property.1 (by nlinarith [hτ.1, hτ.2]), le_trans
          (by nlinarith [hτ.1, hτ.2]) s₂.property.2⟩)
  have hsig_ord : ∀ τ ∈ Set.Icc (0 : ℝ) 1, sig τ ∈ Set.Icc s₁ s₂ := fun τ hτ ↦ by
    have hs_real : (s₁ : ℝ) ≤ (s₂ : ℝ) := hs
    exact ⟨by change (s₁ : ℝ) ≤ (sig τ : ℝ); rw [hsig_coe τ hτ]; nlinarith [hτ.1, hτ.2],
      by change (sig τ : ℝ) ≤ (s₂ : ℝ); rw [hsig_coe τ hτ]; nlinarith [hτ.1, hτ.2]⟩
  let G : ℝ → ℝ := fun τ ↦ multilinearExt (restrictEvent A' (S₁.disjSum S₂))
    (fun k : S₁.disjSum S₂ ↦ Sum.elim (fun e ↦ (p e (lam τ) : ℝ)) (fun _ ↦ sigR τ) k.val)
  have hG_eq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, G τ =
      ((bernoulliProdMeasure (fun e ↦ p e (lam τ))).prod (bernoulliHomMeasure ι₂ (sig τ))).real
        A := fun τ hτ ↦ by
    have hcoeff : (fun k : S₁.disjSum S₂ ↦
          Sum.elim (fun e ↦ (p e (lam τ) : ℝ)) (fun _ ↦ sigR τ) k.val) =
        fun k : S₁.disjSum S₂ ↦ (sumProfile ι₂ (fun e ↦ p e (lam τ)) (sig τ) k.val : ℝ) := by
      ext ⟨k, _⟩; cases k with | inl e => rfl | inr x => exact (hsig_coe τ hτ).symm
    dsimp only [G]
    rw [hcoeff, multilinearExt_coe_eq_bernoulliProdMeasure_real,
      ← bernoulliProdMeasure_real_eq_restrictEvent _ hdep',
      prod_measureReal_eq_sumProfile _ _ hmA]
  have hG_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G
      (((s₂ : ℝ) - (s₁ : ℝ)) * (∑ x ∈ S₂, ((bernoulliProdMeasure (fun e ↦ p e (lam τ))).prod
          (bernoulliHomMeasure ι₂ (sig τ))).real (vertexPivotalSet A x)) -
        (t₂ - t₁) * (∑ e ∈ S₁, p' e (lam τ) * ((bernoulliProdMeasure (fun e ↦ p e (lam τ))).prod
          (bernoulliHomMeasure ι₂ (sig τ))).real (edgePivotalSet A e))) τ := fun τ hτ ↦ by
    have hlam_d : HasDerivAt lam (-(t₂ - t₁)) τ :=
      (((hasDerivAt_const τ t₂).sub ((hasDerivAt_id τ).mul_const (t₂ - t₁))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ by simp [lam])).congr_deriv (by ring)
    have hsig_d : HasDerivAt sigR ((s₂ : ℝ) - (s₁ : ℝ)) τ :=
      (((hasDerivAt_const τ (s₁ : ℝ)).add
        ((hasDerivAt_id τ).mul_const ((s₂ : ℝ) - (s₁ : ℝ)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun v ↦ by simp [sigR])).congr_deriv (by ring)
    let P' : S₁.disjSum S₂ → ℝ :=
      fun k ↦ Sum.elim (fun e ↦ p' e (lam τ) * -(t₂ - t₁)) (fun _ ↦ (s₂ : ℝ) - (s₁ : ℝ)) k.val
    have hd := hasDerivAt_multilinearExt_comp_of_isUpperSet
      (isUpperSet_restrictEvent hA' (S₁.disjSum S₂))
      (p := fun k v ↦ Sum.elim (fun e ↦ (p e (lam v) : ℝ)) (fun _ ↦ sigR v) k.val) (p' := P')
      (t := τ) (q := fun k ↦ sumProfile ι₂ (fun e ↦ p e (lam τ)) (sig τ) k.val)
      (fun ⟨k, hk⟩ ↦ match k with
        | .inl e => (hp e (Finset.inl_mem_disjSum.mp hk) (lam τ) (hlam_mem τ hτ)).comp τ hlam_d
        | .inr _ => hsig_d)
      (fun ⟨k, _⟩ ↦ by cases k with | inl e => rfl | inr x => exact hsig_coe τ hτ)
    simp_rw [show ∀ k : S₁.disjSum S₂,
        (bernoulliProdMeasure (fun j : S₁.disjSum S₂ ↦
          sumProfile ι₂ (fun e ↦ p e (lam τ)) (sig τ) j.val)).real
          (pivotalSet (restrictEvent A' (S₁.disjSum S₂)) k) =
        (bernoulliProdMeasure (sumProfile ι₂ (fun e ↦ p e (lam τ)) (sig τ))).real
          (pivotalSet A' k.val) from fun k ↦
      (bernoulliProdMeasure_real_pivotalSet_eq_restrictEvent _ hdep' k.property).symm] at hd
    rw [Finset.sum_coe_sort (S₁.disjSum S₂) fun k ↦
        Sum.elim (fun e ↦ p' e (lam τ) * -(t₂ - t₁)) (fun _ ↦ (s₂ : ℝ) - (s₁ : ℝ)) k *
          (bernoulliProdMeasure (sumProfile ι₂ (fun e ↦ p e (lam τ)) (sig τ))).real
            (pivotalSet A' k),
      Finset.sum_disjSum] at hd
    simp only [Sum.elim_inl, Sum.elim_inr] at hd
    rw [show (∑ e ∈ S₁, p' e (lam τ) * -(t₂ - t₁) *
          (bernoulliProdMeasure (sumProfile ι₂ (fun e ↦ p e (lam τ)) (sig τ))).real
            (pivotalSet A' (Sum.inl e))) =
        -(t₂ - t₁) * ∑ e ∈ S₁, p' e (lam τ) *
          ((bernoulliProdMeasure (fun e ↦ p e (lam τ))).prod
            (bernoulliHomMeasure ι₂ (sig τ))).real (edgePivotalSet A e) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [prod_measureReal_eq_sumProfile _ _ (measurableSet_edgePivotalSet hmA e),
          preimage_sumArrow_edgePivotalSet]; ring,
      show (∑ x ∈ S₂, ((s₂ : ℝ) - (s₁ : ℝ)) *
          (bernoulliProdMeasure (sumProfile ι₂ (fun e ↦ p e (lam τ)) (sig τ))).real
            (pivotalSet A' (Sum.inr x))) =
        ((s₂ : ℝ) - (s₁ : ℝ)) * ∑ x ∈ S₂, ((bernoulliProdMeasure (fun e ↦ p e (lam τ))).prod
            (bernoulliHomMeasure ι₂ (sig τ))).real (vertexPivotalSet A x) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [prod_measureReal_eq_sumProfile _ _ (measurableSet_vertexPivotalSet hmA x),
          preimage_sumArrow_vertexPivotalSet]] at hd
    exact hd.congr_deriv (by ring)
  have hG_mono : MonotoneOn G (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun τ hτ ↦ (hG_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hG_deriv τ (interior_subset hτ)).hasDerivWithinAt) fun τ hτ ↦ ?_
    have hτ' := interior_subset hτ
    have hEdge_nonneg : 0 ≤ ∑ e ∈ S₁, p' e (lam τ) *
        ((bernoulliProdMeasure (fun e ↦ p e (lam τ))).prod
          (bernoulliHomMeasure ι₂ (sig τ))).real (edgePivotalSet A e) :=
      Finset.sum_nonneg fun e he ↦
        mul_nonneg (hp'_nonneg e he (lam τ) (hlam_mem τ hτ')) measureReal_nonneg
    have h1 := mul_le_mul_of_nonneg_right hslope hEdge_nonneg
    have h2 := mul_le_mul_of_nonneg_left
      (hcomp (lam τ) (hlam_mem τ hτ') (sig τ) (hsig_ord τ hτ')) (sub_nonneg.mpr hs)
    linarith
  have h01 := hG_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  rw [hG_eq 0 (Set.left_mem_Icc.mpr zero_le_one),
    hG_eq 1 (Set.right_mem_Icc.mpr zero_le_one)] at h01
  simpa only [show lam 0 = t₂ from by simp [lam], show lam 1 = t₁ from by simp [lam],
    show sig 0 = s₁ from Subtype.ext
        (by simp [sig, sigR, Set.projIcc_of_mem zero_le_one s₁.property]),
    show sig 1 = s₂ from Subtype.ext
        (by simp [sig, sigR, Set.projIcc_of_mem zero_le_one s₂.property])]
    using h01

end DifferentialComparison

/-! ### Finite-energy local surgery ratio bounds -/

section LocalSurgery

private lemma bernoulliProdMeasure_singleton_ratio_ge {D : Type*} [Fintype D]
    (p : D → unitInterval) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hp : ∀ i : D, ρ ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 - ρ) (ξ η : D → Bool) :
    (ρ / (1 - ρ)) ^ Fintype.card D * (bernoulliProdMeasure p).real {ξ} ≤
      (bernoulliProdMeasure p).real {η} := by
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have hratio_nonneg : 0 ≤ ρ / (1 - ρ) := div_nonneg hρ0.le h1mρ_pos.le
  rw [bernoulliProdMeasure_real_singleton, bernoulliProdMeasure_real_singleton,
    show (ρ / (1 - ρ)) ^ Fintype.card D = ∏ _ : D, (ρ / (1 - ρ)) by
      rw [Finset.prod_const, Finset.card_univ], ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg hratio_nonneg ?_) fun i _ ↦ ?_
  · cases ξ i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [(hp i).1, (hp i).2]
  · have hle_xi : (if ξ i then (p i : ℝ) else 1 - (p i : ℝ)) ≤ 1 - ρ := by
      cases ξ i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [(hp i).1, (hp i).2]
    have hge_eta : ρ ≤ (if η i then (p i : ℝ) else 1 - (p i : ℝ)) := by
      cases η i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [(hp i).1, (hp i).2]
    calc
      (ρ / (1 - ρ)) * (if ξ i then (p i : ℝ) else 1 - (p i : ℝ))
        ≤ (ρ / (1 - ρ)) * (1 - ρ) := mul_le_mul_of_nonneg_left hle_xi hratio_nonneg
      _ = ρ := div_mul_cancel₀ ρ h1mρ_pos.ne'
      _ ≤ if η i then (p i : ℝ) else 1 - (p i : ℝ) := hge_eta

private lemma finite_local_surgery_slice_bound {D κ : Type*} [Fintype D]
    (p : D → unitInterval) {ρ : ℝ} {M : ℕ} (hcard : Fintype.card D ≤ M)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hp : ∀ i : D, ρ ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 - ρ)
    (B : Finset κ) (P : Set (D → Bool)) (Q : κ → Set (D → Bool))
    (Φ : (D → Bool) → (D → Bool) × κ)
    (hΦ : ∀ ξ ∈ P, (Φ ξ).1 ∈ Q (Φ ξ).2 ∧ (Φ ξ).2 ∈ B) :
    ((ρ / (1 - ρ)) ^ M / 2 ^ M) * (bernoulliProdMeasure p).real P ≤
      ∑ z ∈ B, (bernoulliProdMeasure p).real (Q z) := by
  classical
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have hpow_le : (ρ / (1 - ρ)) ^ M ≤ (ρ / (1 - ρ)) ^ Fintype.card D :=
    pow_le_pow_of_le_one (div_nonneg hρ0.le h1mρ_pos.le) ((div_le_one h1mρ_pos).mpr (by linarith))
      hcard
  have h2pow_le : (2 : ℝ) ^ Fintype.card D ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hcard
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hsum_single : ∀ E : Set (D → Bool), (bernoulliProdMeasure p).real E =
      ∑ ξ ∈ E.toFinset, (bernoulliProdMeasure p).real {ξ} := fun E ↦ by
    nth_rw 1 [show E = ⋃ ξ ∈ E.toFinset, ({ξ} : Set (D → Bool)) from by ext ξ; simp]
    exact measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ measurableSet_singleton _)
  have hstep : (ρ / (1 - ρ)) ^ M * (bernoulliProdMeasure p).real P ≤
      (2 : ℝ) ^ M * ∑ z ∈ B, (bernoulliProdMeasure p).real (Q z) := by
    calc
      (ρ / (1 - ρ)) ^ M * (bernoulliProdMeasure p).real P
        = ∑ ξ ∈ P.toFinset, (ρ / (1 - ρ)) ^ M * (bernoulliProdMeasure p).real {ξ} := by
          rw [hsum_single P, Finset.mul_sum]
      _ ≤ ∑ ξ ∈ P.toFinset, (bernoulliProdMeasure p).real {(Φ ξ).1} :=
          Finset.sum_le_sum fun ξ _ ↦
            (mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg).trans
              (bernoulliProdMeasure_singleton_ratio_ge p hρ0 hρ1 hp ξ (Φ ξ).1)
      _ ≤ ∑ ξ ∈ P.toFinset, ∑ z ∈ B, ∑ η ∈ (Q z).toFinset,
            if Φ ξ = (η, z) then (bernoulliProdMeasure p).real {η} else 0 := by
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          have hξP := Set.mem_toFinset.mp hξ
          have hinner : (bernoulliProdMeasure p).real {(Φ ξ).1} ≤
              ∑ η ∈ (Q (Φ ξ).2).toFinset,
                if Φ ξ = (η, (Φ ξ).2) then (bernoulliProdMeasure p).real {η} else 0 := by
            simpa using Finset.single_le_sum
              (f := fun η ↦ if Φ ξ = (η, (Φ ξ).2) then (bernoulliProdMeasure p).real {η} else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) (Set.mem_toFinset.mpr (hΦ ξ hξP).1)
          exact hinner.trans (Finset.single_le_sum
            (f := fun z ↦ ∑ η ∈ (Q z).toFinset,
              if Φ ξ = (η, z) then (bernoulliProdMeasure p).real {η} else 0)
            (fun z _ ↦ Finset.sum_nonneg fun η _ ↦ by split_ifs <;> positivity)
            (hΦ ξ hξP).2)
      _ = ∑ z ∈ B, ∑ η ∈ (Q z).toFinset, ∑ ξ ∈ P.toFinset,
            if Φ ξ = (η, z) then (bernoulliProdMeasure p).real {η} else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ z ∈ B, ∑ η ∈ (Q z).toFinset, (2 : ℝ) ^ M * (bernoulliProdMeasure p).real {η} := by
          refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun η _ ↦ ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
          have hle : (P.toFinset.filter (fun ξ ↦ Φ ξ = (η, z))).card ≤
              (Finset.univ : Finset (D → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hle
          exact le_trans (by exact_mod_cast hle) h2pow_le
      _ = (2 : ℝ) ^ M * ∑ z ∈ B, (bernoulliProdMeasure p).real (Q z) := by
          simp_rw [← Finset.mul_sum, ← hsum_single]
  calc
    ((ρ / (1 - ρ)) ^ M / 2 ^ M) * (bernoulliProdMeasure p).real P
      = ((ρ / (1 - ρ)) ^ M * (bernoulliProdMeasure p).real P) / 2 ^ M := by ring
    _ ≤ ((2 : ℝ) ^ M * ∑ z ∈ B, (bernoulliProdMeasure p).real (Q z)) / 2 ^ M :=
        div_le_div_of_nonneg_right hstep h2M_pos.le
    _ = ∑ z ∈ B, (bernoulliProdMeasure p).real (Q z) := mul_div_cancel_left₀ _ h2M_pos.ne'

/-- **Finite-energy local surgery ratio bound** on $\iota \to \mathrm{Bool}$. -/
theorem bernoulliProdMeasure_real_le_sum_of_local_surgery {ι κ : Type*}
    (p : ι → unitInterval) (D : Finset ι) {M : ℕ} {ρ : ℝ}
    (hcard : D.card ≤ M) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hp : ∀ i ∈ D, ρ ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 - ρ)
    (B : Finset κ) {P : Set (ι → Bool)} (hmP : MeasurableSet P)
    {Q : κ → Set (ι → Bool)} (hmQ : ∀ z ∈ B, MeasurableSet (Q z))
    (Φ : (ι → Bool) → (ι → Bool) × κ)
    (hΦ : ∀ ω ∈ P, (Φ ω).1 ∈ Q (Φ ω).2 ∧ (Φ ω).2 ∈ B ∧ ∀ i ∉ D, (Φ ω).1 i = ω i) :
    ((ρ / (1 - ρ)) ^ M / 2 ^ M) * (bernoulliProdMeasure p).real P ≤
      ∑ z ∈ B, (bernoulliProdMeasure p).real (Q z) := by
  let S : Set ι := (D : Set ι)
  let e := splitSetMeasurableEquiv S
  let μD := bernoulliProdMeasure (fun i : S ↦ p i)
  let μC := bernoulliProdMeasure (fun i : (Sᶜ : Set ι) ↦ p i)
  have hmp := measurePreserving_splitSetMeasurableEquiv p S
  let c : ℝ := (ρ / (1 - ρ)) ^ M / 2 ^ M
  have hc_nonneg : 0 ≤ c := by
    have h1mρ : 0 < 1 - ρ := by linarith
    dsimp only [c]; positivity
  have henn_slice : ∀ {E : Set (ι → Bool)}, MeasurableSet E →
      bernoulliProdMeasure p E = ∫⁻ ω_out, μD {ξ | e.symm (ξ, ω_out) ∈ E} ∂μC := fun {E} hmE ↦ by
    have hmE' := hmE.preimage e.symm.measurable
    nth_rw 1 [show E = e ⁻¹' (e.symm ⁻¹' E) from by ext ω; simp]
    rw [hmp.measure_preimage hmE'.nullMeasurableSet, Measure.prod_apply_symm hmE']; rfl
  have henn_ineq : ENNReal.ofReal c * bernoulliProdMeasure p P ≤
      ∑ z ∈ B, bernoulliProdMeasure p (Q z) := by
    rw [henn_slice hmP, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmeasQ : ∀ z ∈ B, Measurable fun ω_out : (Sᶜ : Set ι) → Bool ↦
        μD {ξ | e.symm (ξ, ω_out) ∈ Q z} := fun z hz ↦
      _root_.measurable_measure_prodMk_right ((hmQ z hz).preimage e.symm.measurable)
    rw [show (∑ z ∈ B, bernoulliProdMeasure p (Q z)) =
        ∫⁻ ω_out, ∑ z ∈ B, μD {ξ | e.symm (ξ, ω_out) ∈ Q z} ∂μC from by
      rw [lintegral_finsetSum _ hmeasQ]
      exact Finset.sum_congr rfl fun z hz ↦ henn_slice (hmQ z hz)]
    refine lintegral_mono fun ω_out ↦ ?_
    let Φ_loc : (S → Bool) → (S → Bool) × κ :=
      fun ξ ↦ (fun i : S ↦ (Φ (e.symm (ξ, ω_out))).1 i, (Φ (e.symm (ξ, ω_out))).2)
    have hreal_bound := finite_local_surgery_slice_bound (fun i : S ↦ p i)
      (by simpa [S] using hcard) hρ0 hρ1 (fun i ↦ hp i.val i.property) B
      {ξ : S → Bool | e.symm (ξ, ω_out) ∈ P} (fun z ↦ {ξ : S → Bool | e.symm (ξ, ω_out) ∈ Q z})
      Φ_loc fun ξ hξ ↦ by
        rcases hΦ (e.symm (ξ, ω_out)) hξ with ⟨hQmem, hBmem, hagree⟩
        refine ⟨?_, hBmem⟩
        have hrecon : e.symm (fun i : S ↦ (Φ (e.symm (ξ, ω_out))).1 i, ω_out) =
            (Φ (e.symm (ξ, ω_out))).1 := by
          ext i; by_cases hi : i ∈ S
          · rw [splitSetMeasurableEquiv_symm_apply_of_mem S _ hi]
          · rw [splitSetMeasurableEquiv_symm_apply_of_notMem S _ hi,
              hagree i (by simpa [S] using hi),
              splitSetMeasurableEquiv_symm_apply_of_notMem S _ hi]
        simpa [Φ_loc, hrecon] using hQmem
    have hofReal := ENNReal.ofReal_le_ofReal hreal_bound
    rw [ENNReal.ofReal_mul hc_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)] at hofReal
    simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hofReal
  have htoReal := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) henn_ineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg, ← measureReal_def,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at htoReal
  simpa only [c, measureReal_def] using htoReal

/-- **Two-block finite-energy local surgery ratio bound** on
$(\iota_1 \to \mathrm{Bool}) \times (\iota_2 \to \mathrm{Bool})$. -/
theorem bernoulliProdMeasure_prod_real_le_sum_of_local_surgery {ι₁ ι₂ κ : Type*}
    (p : ι₁ → unitInterval) (s : unitInterval) (D₁ : Finset ι₁) (D₂ : Finset ι₂)
    {M : ℕ} {ρ : ℝ} (hcard : D₁.card + D₂.card ≤ M) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hp : ∀ e ∈ D₁, ρ ≤ (p e : ℝ) ∧ (p e : ℝ) ≤ 1 - ρ)
    (hs : D₂.Nonempty → ρ ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 - ρ)
    (B : Finset κ) {P : Set ((ι₁ → Bool) × (ι₂ → Bool))} (hmP : MeasurableSet P)
    {Q : κ → Set ((ι₁ → Bool) × (ι₂ → Bool))} (hmQ : ∀ z ∈ B, MeasurableSet (Q z))
    (Φ : (ι₁ → Bool) × (ι₂ → Bool) → ((ι₁ → Bool) × (ι₂ → Bool)) × κ)
    (hΦ : ∀ z ∈ P, (Φ z).1 ∈ Q (Φ z).2 ∧ (Φ z).2 ∈ B ∧
      (∀ e ∉ D₁, (Φ z).1.1 e = z.1 e) ∧ (∀ x ∉ D₂, (Φ z).1.2 x = z.2 x)) :
    ((ρ / (1 - ρ)) ^ M / 2 ^ M) *
        ((bernoulliProdMeasure p).prod (bernoulliHomMeasure ι₂ s)).real P ≤
      ∑ z ∈ B, ((bernoulliProdMeasure p).prod (bernoulliHomMeasure ι₂ s)).real (Q z) := by
  let e := sumArrowMeasurableEquivProdArrow ι₁ ι₂
  rw [prod_measureReal_eq_sumProfile p s hmP, show
      (∑ z ∈ B, ((bernoulliProdMeasure p).prod (bernoulliHomMeasure ι₂ s)).real (Q z)) =
        ∑ z ∈ B, (bernoulliProdMeasure (sumProfile ι₂ p s)).real (e ⁻¹' Q z) from
      Finset.sum_congr rfl fun z hz ↦ prod_measureReal_eq_sumProfile p s (hmQ z hz)]
  refine bernoulliProdMeasure_real_le_sum_of_local_surgery (sumProfile ι₂ p s) (D₁.disjSum D₂)
    (by simpa [Finset.card_disjSum] using hcard) hρ0 hρ1
    (fun k hk ↦ match k with
      | .inl i => hp i (Finset.inl_mem_disjSum.mp hk)
      | .inr j => hs ⟨j, Finset.inr_mem_disjSum.mp hk⟩)
    B (hmP.preimage e.measurable) (fun z hz ↦ (hmQ z hz).preimage e.measurable)
    (fun ω ↦ (e.symm (Φ (e ω)).1, (Φ (e ω)).2)) fun ω hω ↦ by
      rcases hΦ (e ω) hω with ⟨hQmem, hBmem, hagree1, hagree2⟩
      refine ⟨by simpa [e] using hQmem, hBmem, fun k hk ↦ ?_⟩
      cases k with
      | inl i => simpa [e] using hagree1 i fun h ↦ hk (Finset.inl_mem_disjSum.mpr h)
      | inr j => simpa [e] using hagree2 j fun h ↦ hk (Finset.inr_mem_disjSum.mpr h)

end LocalSurgery

/-! ### Non-vacuity and sharpness witnesses -/

section NonVacuityWitnesses

/-- Positive non-vacuity witness on `Fin 2 → Bool` for inhomogeneous Margulis–Russo. -/
theorem exists_nontrivial_inhomogeneous_russo_witness :
    ∃ (A : Set (Fin 2 → Bool)) (p : Fin 2 → ℝ → ℝ) (p' : Fin 2 → ℝ) (t : ℝ)
      (q : Fin 2 → unitInterval),
      IsUpperSet A ∧ (∀ i, HasDerivAt (p i) (p' i) t) ∧ (∀ i, (q i : ℝ) = p i t) ∧
      HasDerivAt (fun s ↦ multilinearExt A (fun i ↦ p i s))
        (∑ i : Fin 2, p' i * (bernoulliProdMeasure q).real (pivotalSet A i)) t ∧
      0 < ∑ i : Fin 2, p' i * (bernoulliProdMeasure q).real (pivotalSet A i) := by
  let A : Set (Fin 2 → Bool) := {ω | ω 0 = true ∧ ω 1 = true}
  let p : Fin 2 → ℝ → ℝ := fun i u ↦ if i = 0 then u else u * u
  let p' : Fin 2 → ℝ := fun _ ↦ 1
  let q : Fin 2 → unitInterval := fun i ↦
    if i = 0 then ⟨1 / 2, by norm_num, by norm_num⟩ else ⟨1 / 4, by norm_num, by norm_num⟩
  have hA : IsUpperSet A := fun ω ω' hle ⟨h0, h1⟩ ↦
    ⟨Bool.eq_true_of_true_le (h0 ▸ hle 0), Bool.eq_true_of_true_le (h1 ▸ hle 1)⟩
  have hp : ∀ i : Fin 2, HasDerivAt (p i) (p' i) (1 / 2 : ℝ) := fun i ↦ by
    fin_cases i
    · exact hasDerivAt_id (1 / 2 : ℝ)
    · have hmul : HasDerivAt (fun u : ℝ ↦ u * u) (1 * (1 / 2 : ℝ) + (1 / 2 : ℝ) * 1) (1 / 2 : ℝ) :=
        (hasDerivAt_id (1 / 2 : ℝ)).mul (hasDerivAt_id (1 / 2 : ℝ))
      change HasDerivAt (fun u : ℝ ↦ u * u) (1 : ℝ) (1 / 2 : ℝ)
      exact hmul.congr_deriv (by norm_num)
  have hq : ∀ i : Fin 2, (q i : ℝ) = p i (1 / 2 : ℝ) := fun i ↦ by
    fin_cases i <;> norm_num [q, p]
  have hpiv0 : (fun _ : Fin 2 ↦ true) ∈ pivotalSet A 0 := by
    rw [mem_pivotalSet]
    refine ⟨⟨by simp, ?_⟩, fun h ↦ Bool.false_ne_true (by simpa using h.1)⟩
    rw [setCoord_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
  have hpos0 : 0 < (bernoulliProdMeasure q).real (pivotalSet A 0) :=
    (by rw [bernoulliProdMeasure_real_singleton]; simp [Fin.prod_univ_two, q] :
      0 < (bernoulliProdMeasure q).real {(fun _ : Fin 2 ↦ true)}).trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr hpiv0))
  refine ⟨A, p, p', 1 / 2, q, hA, hp, hq,
    hasDerivAt_multilinearExt_comp_of_isUpperSet hA hp hq, ?_⟩
  rw [Fin.sum_univ_two]
  have hnonneg1 : 0 ≤ (bernoulliProdMeasure q).real (pivotalSet A 1) := measureReal_nonneg
  simp only [p', one_mul]; linarith

/-- Positive non-vacuity witness for the finite-energy local surgery ratio bound on
`Fin 2 → Bool`. -/
theorem exists_nontrivial_local_surgery_witness :
    ∃ (p : Fin 2 → unitInterval) (D : Finset (Fin 2)) (P Q : Set (Fin 2 → Bool)),
      D.card ≤ 1 ∧ (∀ i ∈ D, (1 / 2 : ℝ) ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 - 1 / 2) ∧
      MeasurableSet P ∧ MeasurableSet Q ∧
      0 < (bernoulliProdMeasure p).real P ∧
      (((1 / 2 : ℝ) / (1 - 1 / 2)) ^ 1 / 2 ^ 1) * (bernoulliProdMeasure p).real P ≤
        (bernoulliProdMeasure p).real Q := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let D : Finset (Fin 2) := {0}
  let P : Set (Fin 2 → Bool) := {fun _ ↦ false}
  let Q : Set (Fin 2 → Bool) := {setCoord (fun _ ↦ false) 0 true}
  have hmP : MeasurableSet P := measurableSet_singleton _
  have hmQ : MeasurableSet Q := measurableSet_singleton _
  have hbound := bernoulliProdMeasure_real_le_sum_of_local_surgery p D (M := 1) (ρ := 1 / 2)
    (by simp [D]) (by norm_num) le_rfl (fun _ _ ↦ by norm_num [p, half]) ({()} : Finset Unit)
    hmP (fun _ _ ↦ hmQ) (fun ω ↦ (setCoord ω 0 true, ())) (fun ω hω ↦ by
      have hEq : ω = fun _ ↦ false := hω; subst hEq
      refine ⟨rfl, Finset.mem_singleton_self (), fun i hi ↦ ?_⟩
      change setCoord (fun _ ↦ false) 0 true i = false
      exact setCoord_of_ne _ true (by simpa [D] using hi))
  simp only [Finset.sum_singleton] at hbound
  refine ⟨p, D, P, Q, by simp [D], fun _ _ ↦ by norm_num [p, half], hmP, hmQ, ?_, hbound⟩
  rw [bernoulliProdMeasure_real_singleton]
  norm_num [p, half, Fin.prod_univ_two]

/-- Negative witness for `DependsOn` on `ℕ → Bool`: `{ω | ω 0 = true}` depends on `{0}`
but not on `{1}`. -/
theorem exists_nontrivial_non_dependsOn_witness :
    ∃ (A : Set (ℕ → Bool)) (S T : Finset ℕ), DependsOn A S ∧ ¬DependsOn A T := by
  let A : Set (ℕ → Bool) := {ω | ω 0 = true}
  refine ⟨A, {0}, {1}, fun ω ω' h ↦ ?_, fun hdep ↦ ?_⟩
  · simp [A, h 0 (Finset.mem_singleton_self 0)]
  · have hiff := hdep (fun _ ↦ true) (fun n ↦ n ≠ 0) (fun i hi ↦ by
      have hi1 : i = 1 := Finset.mem_singleton.mp hi; subst hi1; simp)
    simp [A] at hiff

end NonVacuityWitnesses

end ProbabilityTheory
