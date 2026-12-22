module

public import PaperLib.MeasureTheory.Constructions.BinaryExpansion

import PaperLib.MeasureTheory.Constructions.Basic

/-!
# Carathéodory–Kolmogorov Cylinder Premeasures and Generalized Bernoulli Measures

This module develops finitely additive nonnegative cylinder premeasures over finite discrete
alphabets and inhomogeneous generalized Bernoulli product measures on binary Cantor space
`ℕ → Bool`, reusing `PiNat.wordCylinder` as the cylinder carrier $[\sigma]$:

1. **Carathéodory–Kolmogorov Cylinder Premeasure Extension**: finitely additive nonnegative word
   weights `MeasureTheory.IsCylinderPremeasure` over finite discrete alphabets $A$, normalized
   binary premeasures `MeasureTheory.IsNormalizedBinaryPremeasure`, level-$N$ and projective
   marginal measures (`MeasureTheory.cylinderFinMeasure`, `MeasureTheory.cylinderProjectiveFamily`),
   $\sigma$-subadditivity on measurable cylinders via compactness, unique Borel extension
   `MeasureTheory.cylinderPremeasure` on `ℕ → A`, and open-positivity
   (`MeasureTheory.Measure.IsOpenPosMeasure`).
2. **Inhomogeneous Generalized Bernoulli Measures**: coordinate `PMF`s
   `MeasureTheory.inhomogeneousBernoulliPMF`, infinite product measures
   `MeasureTheory.generalizedBernoulliMeasure` on `ℕ → Bool`, cylinder product formula,
   realization via `cylinderPremeasure` of `MeasureTheory.generalizedBernoulliWeight`,
   homogeneous specializations to `MeasureTheory.cantorBernoulliMeasure` and
   `MeasureTheory.cantorUniformMeasure`, open-positivity when $0 < p_n < 1$, atomlessness
   (`MeasureTheory.NullSingletonClass`) when $\delta \le p_n \le 1 - \delta$ ($\delta > 0$), and
   nontrivial positive and negative witnesses.

## Main declarations

- `MeasureTheory.IsCylinderPremeasure`, `MeasureTheory.IsNormalizedBinaryPremeasure`: finitely
  additive cylinder premeasure predicates with `_iff` characterizations and `[Nontrivial]`
  witnesses.
- `MeasureTheory.cylinderFinMeasure`, `MeasureTheory.cylinderProjectiveFamily`,
  `MeasureTheory.cylinderPremeasure`, `MeasureTheory.cylinderPremeasure_wordCylinder`,
  `MeasureTheory.eq_cylinderPremeasure`: Carathéodory–Kolmogorov cylinder premeasure extension and
  uniqueness.
- `MeasureTheory.inhomogeneousBernoulliPMF`, `MeasureTheory.generalizedBernoulliMeasure`,
  `MeasureTheory.generalizedBernoulliWeight`,
  `MeasureTheory.generalizedBernoulliMeasure_wordCylinder`,
  `MeasureTheory.generalizedBernoulliMeasure_eq_cylinderPremeasure`,
  `MeasureTheory.isOpenPosMeasure_generalizedBernoulliMeasure`,
  `MeasureTheory.nullSingletonClass_generalizedBernoulliMeasure_of_bdd`: inhomogeneous Bernoulli
  product measures, open-positivity, and atomlessness.
-/

public section

open Filter Function PiNat Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section WordEquivHelpers

private def wordSplitEquiv (A : Type*) (m k : ℕ) :
    (List.Vector A m × List.Vector A k) ≃ List.Vector A (m + k) where
  toFun p := p.1 ++ p.2
  invFun l := (⟨l.toList.take m, by simp⟩, ⟨l.toList.drop m, by simp⟩)
  left_inv p := by
    ext1 <;> apply List.Vector.eq
    · exact List.take_left' p.1.toList_length
    · exact List.drop_left' p.1.toList_length
  right_inv l := List.Vector.eq _ _ (List.take_append_drop m l.toList)

private lemma sum_vector_length_add {A : Type*} [Fintype A] {β : Type*} [AddCommMonoid β]
    (m k : ℕ) (f : List A → β) :
    (∑ w : List.Vector A (m + k), f w.toList) =
      ∑ u : List.Vector A m, ∑ v : List.Vector A k, f (u.toList ++ v.toList) := by
  rw [← Equiv.sum_comp (wordSplitEquiv A m k), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    simp [wordSplitEquiv]

private lemma wordCylinder_eq_cylinder {A : Type*} (σ : List A) :
    wordCylinder σ =
      MeasureTheory.cylinder (α := fun _ : ℕ ↦ A) (Finset.range σ.length)
        (Set.univ.pi fun i : Finset.range σ.length ↦
          ({σ[i.val]'(Finset.mem_range.mp i.property)} : Set A)) := by
  ext x
  simp only [mem_wordCylinder_iff, MeasureTheory.cylinder, mem_preimage, Set.mem_pi, mem_univ,
    true_implies]
  simp only [mem_singleton_iff]
  exact ⟨fun hx i ↦ hx i.val (Finset.mem_range.mp i.property),
    fun hx i hi ↦ hx ⟨i, Finset.mem_range.mpr hi⟩⟩

end WordEquivHelpers

section CylinderPremeasure

/-- Finite-additivity consistency condition for a nonnegative cylinder premeasure
`w : List A → ℝ≥0` over a finite alphabet $A$: for every finite word $u$,
$w(u) = \sum_{a \in A} w(u \cdot a)$. -/
@[expose]
def IsCylinderPremeasure {A : Type*} [Fintype A] (w : List A → ℝ≥0) : Prop :=
  ∀ u : List A, w u = ∑ a : A, w (u ++ [a])

/-- Definitional formula for `MeasureTheory.IsCylinderPremeasure`. -/
lemma isCylinderPremeasure_def {A : Type*} [Fintype A] (w : List A → ℝ≥0) :
    IsCylinderPremeasure w = ∀ u : List A, w u = ∑ a : A, w (u ++ [a]) :=
  rfl

/-- A word weight `w : List A → ℝ≥0` is a cylinder premeasure if and only if
$w(u) = \sum_{a \in A} w(u \cdot a)$ for every finite word $u$. -/
lemma isCylinderPremeasure_iff {A : Type*} [Fintype A] {w : List A → ℝ≥0} :
    IsCylinderPremeasure w ↔ ∀ u : List A, w u = ∑ a : A, w (u ++ [a]) :=
  Iff.rfl

/-- Constant-$1$ weight on `List Bool` is not a cylinder premeasure. -/
lemma not_isCylinderPremeasure_const_one :
    ¬ IsCylinderPremeasure (fun _ : List Bool ↦ (1 : ℝ≥0)) := by
  intro h
  have h0 := h []
  norm_num at h0

/-- Normalized binary cylinder premeasure on `List Bool`: $w(\varepsilon) = 1$ and
$w(u) = w(u \cdot 0) + w(u \cdot 1)$ for all $u$. -/
@[expose]
def IsNormalizedBinaryPremeasure (w : List Bool → ℝ≥0) : Prop :=
  w [] = 1 ∧ ∀ u : List Bool, w u = w (u ++ [false]) + w (u ++ [true])

/-- Definitional formula for `MeasureTheory.IsNormalizedBinaryPremeasure`. -/
lemma isNormalizedBinaryPremeasure_def (w : List Bool → ℝ≥0) :
    IsNormalizedBinaryPremeasure w =
      (w [] = 1 ∧ ∀ u : List Bool, w u = w (u ++ [false]) + w (u ++ [true])) :=
  rfl

/-- A binary word weight `w : List Bool → ℝ≥0` is a normalized binary premeasure if and only if
$w(\varepsilon) = 1$ and $w(u) = w(u \cdot 0) + w(u \cdot 1)$ for every word $u$. -/
lemma isNormalizedBinaryPremeasure_iff {w : List Bool → ℝ≥0} :
    IsNormalizedBinaryPremeasure w ↔
      w [] = 1 ∧ ∀ u : List Bool, w u = w (u ++ [false]) + w (u ++ [true]) :=
  Iff.rfl

/-- Every `IsNormalizedBinaryPremeasure` satisfies `IsCylinderPremeasure`. -/
lemma IsNormalizedBinaryPremeasure.isCylinderPremeasure {w : List Bool → ℝ≥0}
    (hw : IsNormalizedBinaryPremeasure w) : IsCylinderPremeasure w := fun u ↦ by
  rw [Fintype.sum_bool, add_comm]
  exact hw.2 u

private lemma sum_length_one_eq_sum {A : Type*} [Fintype A] {β : Type*} [AddCommMonoid β]
    (f : List A → β) :
    (∑ v : List.Vector A 1, f v.toList) = ∑ a : A, f [a] := by
  let e : A ≃ List.Vector A 1 :=
    (Equiv.funUnique (Fin 1) A).symm.trans (Equiv.vectorEquivFin A 1).symm
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [e, Equiv.vectorEquivFin]

private lemma sum_vector_append_length {A : Type*} [Fintype A] {w : List A → ℝ≥0}
    (hw : IsCylinderPremeasure w) (u : List A) :
    ∀ k : ℕ, (∑ v : List.Vector A k, w (u ++ v.toList)) = w u
  | 0 => by simp
  | k + 1 => by
    rw [sum_vector_length_add k 1 (fun l ↦ w (u ++ l))]
    have h1 : ∀ x : List.Vector A k,
        (∑ v : List.Vector A 1, w (u ++ (x.toList ++ v.toList))) = w (u ++ x.toList) := fun x ↦ by
      simpa only [List.append_assoc] using
        (sum_length_one_eq_sum (fun l ↦ w ((u ++ x.toList) ++ l))).trans (hw (u ++ x.toList)).symm
    simp_rw [h1]
    exact sum_vector_append_length hw u k

/-- Multi-step consistency of a cylinder premeasure: summing `w (u ++ List.ofFn v)` over all tuples
`v : Fin k → A` recovers `w u`. -/
lemma IsCylinderPremeasure.sum_append_length {A : Type*} [Fintype A] {w : List A → ℝ≥0}
    (hw : IsCylinderPremeasure w) (u : List A) (k : ℕ) :
    (∑ v : Fin k → A, w (u ++ List.ofFn v)) = w u := by
  simpa [Equiv.vectorEquivFin] using
    (Equiv.sum_comp (Equiv.vectorEquivFin A k).symm (fun v ↦ w (u ++ v.toList))).trans
      (sum_vector_append_length hw u k)

/-- Level-$N$ marginal measure on `Fin N → A` induced by `w : List A → ℝ≥0`. -/
@[expose]
noncomputable def cylinderFinMeasure {A : Type*} [MeasurableSpace A]
    (w : List A → ℝ≥0) (N : ℕ) : Measure (Fin N → A) :=
  Measure.sum fun f : Fin N → A ↦ (w (List.ofFn f) : ℝ≥0∞) • Measure.dirac f

/-- Definitional formula for `MeasureTheory.cylinderFinMeasure`. -/
lemma cylinderFinMeasure_def {A : Type*} [MeasurableSpace A]
    (w : List A → ℝ≥0) (N : ℕ) :
    cylinderFinMeasure w N =
      Measure.sum fun f : Fin N → A ↦ (w (List.ofFn f) : ℝ≥0∞) • Measure.dirac f :=
  rfl

/-- Evaluation of `MeasureTheory.cylinderFinMeasure` on a measurable set $S \subseteq A^N$ as the
sum of weights `w (List.ofFn f)` over $f \in S$. -/
@[simp, grind =]
lemma cylinderFinMeasure_apply {A : Type*} [Fintype A] [MeasurableSpace A]
    (w : List A → ℝ≥0) (N : ℕ) {S : Set (Fin N → A)} (hS : MeasurableSet S) :
    cylinderFinMeasure w N S =
      ∑ f : Fin N → A, S.indicator (fun f ↦ (w (List.ofFn f) : ℝ≥0∞)) f := by
  rw [cylinderFinMeasure, Measure.sum_apply _ hS, tsum_fintype]
  exact Finset.sum_congr rfl fun f _ ↦ by
    by_cases hf : f ∈ S <;> simp [Measure.dirac_apply' _ hS, hf]

/-- Every `cylinderFinMeasure w N` on a finite alphabet `A` is a finite measure. -/
instance instIsFiniteMeasureCylinderFinMeasure {A : Type*} [Finite A] [MeasurableSpace A]
    (w : List A → ℝ≥0) (N : ℕ) : IsFiniteMeasure (cylinderFinMeasure w N) := by
  cases nonempty_fintype A
  refine ⟨?_⟩
  rw [cylinderFinMeasure_apply w N MeasurableSet.univ]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp [ENNReal.coe_lt_top]

/-- Pushing `cylinderFinMeasure w N` forward along coordinate restriction `Fin N → A` to
`Fin M → A` ($M \le N$) recovers `cylinderFinMeasure w M`. -/
lemma map_castLE_cylinderFinMeasure {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {w : List A → ℝ≥0} (hw : IsCylinderPremeasure w)
    {M N : ℕ} (hMN : M ≤ N) :
    (cylinderFinMeasure w N).map (fun f : Fin N → A ↦ fun i : Fin M ↦ f (Fin.castLE hMN i)) =
      cylinderFinMeasure w M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
  ext S hS
  have hm : Measurable (fun f : Fin (M + k) → A ↦ fun i : Fin M ↦ f (Fin.castLE hMN i)) :=
    Measurable.of_discrete
  rw [Measure.map_apply hm hS, cylinderFinMeasure_apply w _ (hm hS),
    cylinderFinMeasure_apply w M hS,
    ← Equiv.sum_comp (Equiv.vectorEquivFin A (M + k)),
    ← Equiv.sum_comp (Equiv.vectorEquivFin A M),
    ← Equiv.sum_comp (wordSplitEquiv A M k), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hproj : ∀ v : List.Vector A k,
      (fun i : Fin M ↦ (Equiv.vectorEquivFin A (M + k) (wordSplitEquiv A M k (u, v)))
        (Fin.castLE hMN i)) = Equiv.vectorEquivFin A M u := fun v ↦ by
    ext i
    have hi_lt : i.val < u.toList.length := by rw [u.toList_length]; exact i.isLt
    simp only [Equiv.vectorEquivFin, Equiv.coe_fn_mk, wordSplitEquiv,
      List.Vector.get_eq_get_toList, List.get_eq_getElem, Fin.val_cast, Fin.val_castLE]
    simp only [List.Vector.toList_append]
    exact List.getElem_append_left hi_lt
  have hofFn : ∀ x : List.Vector A (M + k),
      List.ofFn (Equiv.vectorEquivFin A (M + k) x) = x.toList := fun x ↦ by
    rw [← List.Vector.toList_ofFn]
    exact congr_arg List.Vector.toList (List.Vector.ofFn_get x)
  have hofFnM : List.ofFn (Equiv.vectorEquivFin A M u) = u.toList := by
    rw [← List.Vector.toList_ofFn]
    exact congr_arg List.Vector.toList (List.Vector.ofFn_get u)
  by_cases hu : Equiv.vectorEquivFin A M u ∈ S
  · have hmem : ∀ v : List.Vector A k,
        Equiv.vectorEquivFin A (M + k) (wordSplitEquiv A M k (u, v)) ∈
          (fun f : Fin (M + k) → A ↦ fun i : Fin M ↦ f (Fin.castLE hMN i)) ⁻¹' S := fun v ↦ by
      rw [mem_preimage, hproj v]; exact hu
    simp only [hu, indicator_of_mem, hofFnM]
    trans ∑ v : List.Vector A k, (w (u.toList ++ v.toList) : ℝ≥0∞)
    · exact Finset.sum_congr rfl fun v _ ↦ by
        rw [indicator_of_mem (hmem v), hofFn]
        exact congr_arg (fun l ↦ (w l : ℝ≥0∞)) (List.Vector.toList_append u v)
    · norm_cast
      exact sum_vector_append_length hw u.toList k
  · have hmem : ∀ v : List.Vector A k,
        Equiv.vectorEquivFin A (M + k) (wordSplitEquiv A M k (u, v)) ∉
          (fun f : Fin (M + k) → A ↦ fun i : Fin M ↦ f (Fin.castLE hMN i)) ⁻¹' S := fun v ↦ by
      rw [mem_preimage, hproj v]; exact hu
    simp [hu, hmem]

/-- Projective marginal measure family on `Π i : I, A` induced by `w : List A → ℝ≥0`. -/
@[expose]
noncomputable def cylinderProjectiveFamily {A : Type*} [MeasurableSpace A]
    (w : List A → ℝ≥0) (I : Finset ℕ) : Measure (Π i : I, (fun _ : ℕ ↦ A) i.val) :=
  (cylinderFinMeasure w (I.sup id + 1)).map
    (fun f : Fin (I.sup id + 1) → A ↦ fun i : I ↦
      f ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩)

/-- Definitional formula for `MeasureTheory.cylinderProjectiveFamily`. -/
lemma cylinderProjectiveFamily_def {A : Type*} [MeasurableSpace A]
    (w : List A → ℝ≥0) (I : Finset ℕ) :
    cylinderProjectiveFamily w I =
      (cylinderFinMeasure w (I.sup id + 1)).map
        (fun f : Fin (I.sup id + 1) → A ↦ fun i : I ↦
          f ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩) :=
  rfl

/-- Evaluation of `MeasureTheory.cylinderProjectiveFamily` on a measurable cylinder base set $S$ via
pullback to `MeasureTheory.cylinderFinMeasure`. -/
@[simp, grind =]
lemma cylinderProjectiveFamily_apply {A : Type*} [MeasurableSpace A]
    (w : List A → ℝ≥0) (I : Finset ℕ)
    {S : Set (Π i : I, (fun _ : ℕ ↦ A) i.val)} (hS : MeasurableSet S) :
    cylinderProjectiveFamily w I S =
      cylinderFinMeasure w (I.sup id + 1)
        ((fun f : Fin (I.sup id + 1) → A ↦ fun i : I ↦
          f ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩) ⁻¹' S) :=
  Measure.map_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply _) hS

/-- Every `cylinderProjectiveFamily w I` on a finite alphabet `A` is a finite measure. -/
instance instIsFiniteMeasureCylinderProjectiveFamily {A : Type*} [Finite A]
    [MeasurableSpace A] (w : List A → ℝ≥0) (I : Finset ℕ) :
    IsFiniteMeasure (cylinderProjectiveFamily w I) :=
  Measure.isFiniteMeasure_map _ _

/-- For a cylinder premeasure `w`, `cylinderProjectiveFamily w` satisfies
`IsProjectiveMeasureFamily`. -/
lemma isProjectiveMeasureFamily_cylinderProjectiveFamily {A : Type*} [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {w : List A → ℝ≥0}
    (hw : IsCylinderPremeasure w) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ A) (cylinderProjectiveFamily w) := by
  intro I J hJI
  have hle : J.sup id + 1 ≤ I.sup id + 1 := Nat.add_le_add_right (Finset.sup_mono hJI) 1
  rw [cylinderProjectiveFamily_def, cylinderProjectiveFamily_def]
  have hm1 : Measurable (fun f : Fin (J.sup id + 1) → A ↦ fun j : J ↦
      f ⟨j.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.property)⟩) := Measurable.of_discrete
  have hm2 : Measurable (fun f : Fin (I.sup id + 1) → A ↦ fun i : I ↦
      f ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩) := Measurable.of_discrete
  have hm3 : Measurable (fun f : Fin (I.sup id + 1) → A ↦ fun j : Fin (J.sup id + 1) ↦
      f (Fin.castLE hle j)) := Measurable.of_discrete
  rw [← map_castLE_cylinderFinMeasure hw hle, Measure.map_map hm1 hm3,
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ A) hJI) hm2]
  rfl

/-- For a cylinder premeasure `w` on a finite discrete Borel alphabet $A$, the additive content
induced by `cylinderProjectiveFamily w` is $\sigma$-subadditive on measurable cylinders of `ℕ → A`.
-/
lemma isSigmaSubadditive_cylinderContent {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] {w : List A → ℝ≥0}
    (hw : IsCylinderPremeasure w) :
    (projectiveFamilyContent
      (isProjectiveMeasureFamily_cylinderProjectiveFamily hw)).IsSigmaSubadditive := by
  let hP := isProjectiveMeasureFamily_cylinderProjectiveFamily hw
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
    fun f hf hfU hdisj ↦ ?_
  refine addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
    (projectiveFamilyContent hP) (fun _ _ ↦ projectiveFamilyContent_ne_top hP) ?_ hf hfU hdisj
  intro s hs hanti hinter
  have hclosed : ∀ n, IsClosed (s n) := fun n ↦ by
    obtain ⟨I, S, _, hsn⟩ := (mem_measurableCylinders (s n)).mp (hs n)
    rw [hsn]
    exact MeasureTheory.IsClosed.cylinder I (isClosed_discrete S)
  have hdisj_univ : Disjoint (univ : Set (ℕ → A)) (⋂ n, s n) := by simp [hinter]
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subfamily_closed s hclosed hdisj_univ
  have hu_empty : (⋂ i ∈ u, s i) = ∅ := disjoint_iff_inter_eq_empty.mp hu |>.symm ▸ by simp
  rcases u.eq_empty_or_nonempty with rfl | _
  · simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ] at hu_empty
    have hs0 : ∀ n, s n = ∅ := fun n ↦
      subset_empty_iff.mp ((subset_univ _).trans (subset_of_eq hu_empty))
    simp [hs0]
  · let N := u.sup id
    have hsN : s N = ∅ := subset_empty_iff.mp (by
      rw [← hu_empty]
      exact subset_iInter₂ fun i hi ↦ hanti (Finset.le_sup (f := id) hi))
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hsn : s n = ∅ := subset_empty_iff.mp ((hanti hn).trans (subset_of_eq hsN))
    simp [hsn]

/-- Carathéodory–Kolmogorov Borel measure on `ℕ → A` extending a nonnegative cylinder premeasure
`w : List A → ℝ≥0` on a finite discrete alphabet $A$. -/
@[expose]
noncomputable def cylinderPremeasure {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (w : List A → ℝ≥0)
    (hw : IsCylinderPremeasure w) : Measure (ℕ → A) :=
  (projectiveFamilyContent (isProjectiveMeasureFamily_cylinderProjectiveFamily hw)).measure
    isSetSemiring_measurableCylinders generateFrom_measurableCylinders.ge
    (isSigmaSubadditive_cylinderContent hw)

/-- Definitional formula for `MeasureTheory.cylinderPremeasure`. -/
lemma cylinderPremeasure_def {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (w : List A → ℝ≥0)
    (hw : IsCylinderPremeasure w) :
    cylinderPremeasure w hw =
      (projectiveFamilyContent (isProjectiveMeasureFamily_cylinderProjectiveFamily hw)).measure
        isSetSemiring_measurableCylinders generateFrom_measurableCylinders.ge
        (isSigmaSubadditive_cylinderContent hw) :=
  rfl

/-- `cylinderPremeasure w hw` assigns measure `w σ` to every `PiNat.wordCylinder σ`. -/
@[simp, grind =]
theorem cylinderPremeasure_wordCylinder {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (w : List A → ℝ≥0)
    (hw : IsCylinderPremeasure w) (σ : List A) :
    cylinderPremeasure w hw (wordCylinder σ) = (w σ : ℝ≥0∞) := by
  let I : Finset ℕ := Finset.range σ.length
  let S : Set (Π i : I, (fun _ : ℕ ↦ A) i.val) :=
    Set.univ.pi fun i : I ↦ ({σ[i.val]'(Finset.mem_range.mp i.property)} : Set A)
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  rw [wordCylinder_eq_cylinder σ, cylinderPremeasure,
    AddContent.measure_eq _ _ generateFrom_measurableCylinders.symm _
      (cylinder_mem_measurableCylinders _ _ hS_meas),
    projectiveFamilyContent_cylinder _ hS_meas, cylinderProjectiveFamily_def]
  have hm : Measurable (fun f : Fin (I.sup id + 1) → A ↦ fun i : I ↦
      f ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩) := Measurable.of_discrete
  rw [Measure.map_apply hm hS_meas, cylinderFinMeasure_apply w _ (hm hS_meas)]
  have hle : σ.length ≤ I.sup id + 1 := by
    rcases Nat.eq_zero_or_pos σ.length with h0 | hpos
    · omega
    · have hsup : σ.length - 1 ≤ I.sup id :=
        Finset.le_sup (f := id) (Finset.mem_range.mpr (Nat.sub_lt hpos zero_lt_one))
      omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  let e : (List.Vector A σ.length × List.Vector A k) ≃ (Fin (I.sup id + 1) → A) :=
    (wordSplitEquiv A σ.length k).trans
      ((Equiv.cast (congrArg (List.Vector A) hk.symm)).trans
        (Equiv.vectorEquivFin A (I.sup id + 1)))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hcast_toList : ∀ {m n : ℕ} (h : m = n) (v : List.Vector A m),
      (Equiv.cast (congrArg (List.Vector A) h) v).toList = v.toList := by
    rintro m _ rfl _; rfl
  have hofFn : ∀ u v, List.ofFn (e (u, v)) = u.toList ++ v.toList := fun u v ↦ by
    dsimp only [e, Equiv.trans_apply, Equiv.vectorEquivFin, Equiv.coe_fn_mk]
    rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get, hcast_toList hk.symm]
    exact List.Vector.toList_append u v
  have he_apply : ∀ (u : List.Vector A σ.length) (v : List.Vector A k)
      (i : Fin (I.sup id + 1)) (hi : i.val < σ.length),
      e (u, v) i = u.toList[i.val]'(by rw [u.toList_length]; exact hi) := fun u v i hi ↦ by
    have hi_u : i.val < u.toList.length := by rw [u.toList_length]; exact hi
    have hval : e (u, v) i =
        (Equiv.cast (congrArg (List.Vector A) hk.symm) (u ++ v)).toList[i.val]'(by
          rw [List.Vector.toList_length]; exact i.isLt) := by
      simp [e, wordSplitEquiv, Equiv.vectorEquivFin, List.Vector.get_eq_get_toList]
    rw [hval]
    simp_rw [hcast_toList hk.symm, List.Vector.toList_append]
    exact List.getElem_append_left hi_u
  let σv : List.Vector A σ.length := ⟨σ, rfl⟩
  have h_inner : ∀ u : List.Vector A σ.length,
      (∑ v : List.Vector A k,
        ((fun f : Fin (I.sup id + 1) → A ↦ fun i : I ↦
          f ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩) ⁻¹' S).indicator
          (fun f ↦ (w (List.ofFn f) : ℝ≥0∞)) (e (u, v))) =
        ({σv} : Set (List.Vector A σ.length)).indicator
          (fun _ ↦ (w σ : ℝ≥0∞)) u := fun u ↦ by
    by_cases hu : u = σv
    · subst hu
      have hmem : ∀ v : List.Vector A k,
          e (σv, v) ∈
            (fun f : Fin (I.sup id + 1) → A ↦ fun i : I ↦
              f ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩) ⁻¹' S := fun v ↦ by
        simp only [S, mem_preimage, mem_univ_pi, mem_singleton_iff]
        intro i
        exact he_apply σv v _ (Finset.mem_range.mp i.property)
      rw [indicator_of_mem (mem_singleton _)]
      trans ∑ v : List.Vector A k, (w (σ ++ v.toList) : ℝ≥0∞)
      · exact Finset.sum_congr rfl fun v _ ↦ by rw [indicator_of_mem (hmem v), hofFn]; rfl
      · norm_cast
        exact sum_vector_append_length hw σ k
    · have hnotmem : ∀ v : List.Vector A k,
          e (u, v) ∉
            (fun f : Fin (I.sup id + 1) → A ↦ fun i : I ↦
              f ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩) ⁻¹' S :=
                  fun v hmem ↦ by
        apply hu
        apply List.Vector.eq
        refine List.ext_getElem u.toList_length fun i h1 h2 ↦ ?_
        simp only [S, mem_preimage, mem_univ_pi, mem_singleton_iff] at hmem
        exact (he_apply u v ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id)
          (Finset.mem_range.mpr h2))⟩ h2).symm.trans (hmem ⟨i, Finset.mem_range.mpr h2⟩)
      rw [indicator_of_notMem (fun h : u ∈ ({σv} : Set _) ↦ hu h)]
      simp [hnotmem]
  simp_rw [h_inner]
  classical
  rw [Finset.sum_eq_single σv]
  · simp
  · intro u _ hu
    exact indicator_of_notMem (fun h : u ∈ ({σv} : Set _) ↦ hu h) (fun _ ↦ (w σ : ℝ≥0∞))
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every `cylinderPremeasure w hw` is a finite Borel measure on `ℕ → A`. -/
instance instIsFiniteMeasureCylinderPremeasure {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (w : List A → ℝ≥0)
    (hw : IsCylinderPremeasure w) : IsFiniteMeasure (cylinderPremeasure w hw) := by
  refine ⟨?_⟩
  rw [← wordCylinder_nil, cylinderPremeasure_wordCylinder]
  exact ENNReal.coe_lt_top

/-- When `w [] = 1`, `cylinderPremeasure w hw` is a Borel probability measure on `ℕ → A`. -/
instance instIsProbabilityMeasureCylinderPremeasure {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (w : List A → ℝ≥0)
    (hw : IsCylinderPremeasure w) [hw0 : Fact (w [] = 1)] :
    IsProbabilityMeasure (cylinderPremeasure w hw) := by
  refine ⟨?_⟩
  rw [← wordCylinder_nil, cylinderPremeasure_wordCylinder, hw0.out, ENNReal.coe_one]

/-- Real-valued cylinder evaluation of `cylinderPremeasure w hw` on `wordCylinder σ`. -/
@[simp, grind =]
lemma measureReal_cylinderPremeasure_wordCylinder {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (w : List A → ℝ≥0)
    (hw : IsCylinderPremeasure w) (σ : List A) :
    (cylinderPremeasure w hw).real (wordCylinder σ) = (w σ : ℝ) := by
  rw [Measure.real, cylinderPremeasure_wordCylinder, ENNReal.coe_toReal]

/-- **Uniqueness of Cylinder Premeasure Extensions**: any Borel measure $\mu$ on `ℕ → A` satisfying
$\mu([\sigma]) = w(\sigma)$ for all $\sigma \in A^{<\mathbb{N}}$ equals `cylinderPremeasure w hw`.
-/
theorem eq_cylinderPremeasure {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] {w : List A → ℝ≥0}
    (hw : IsCylinderPremeasure w) (μ : Measure (ℕ → A))
    (hμ : ∀ σ : List A, μ (wordCylinder σ) = (w σ : ℝ≥0∞)) :
    μ = cylinderPremeasure w hw := by
  have : IsFiniteMeasure μ := ⟨by rw [← wordCylinder_nil, hμ]; exact ENNReal.coe_lt_top⟩
  refine measure_ext_of_wordCylinder fun σ ↦ ?_
  rw [hμ σ, cylinderPremeasure_wordCylinder]

/-- Any measure $\mu$ on `ℕ → A` assigning nonzero mass to every `wordCylinder σ` satisfies
`Measure.IsOpenPosMeasure`. -/
theorem isOpenPosMeasure_of_wordCylinder_ne_zero {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] (μ : Measure (ℕ → A))
    (hpos : ∀ σ : List A, μ (wordCylinder σ) ≠ 0) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨N, hsub⟩ := exists_prefix_wordCylinder_subset_of_isOpen hU hz
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hpos _)) (measure_mono hsub))

/-- When $w(\sigma) > 0$ for every $\sigma$, `cylinderPremeasure w hw` is open-positive. -/
theorem isOpenPosMeasure_cylinderPremeasure {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] {w : List A → ℝ≥0}
    (hw : IsCylinderPremeasure w) (hpos : ∀ σ : List A, 0 < w σ) :
    (cylinderPremeasure w hw).IsOpenPosMeasure :=
  isOpenPosMeasure_of_wordCylinder_ne_zero _ fun σ ↦ by
    rw [cylinderPremeasure_wordCylinder]
    exact ENNReal.coe_ne_zero.mpr (hpos σ).ne'

/-- `cantorUniformMeasure` on `ℕ → Bool` is positive on all nonempty open sets. -/
instance instIsOpenPosMeasureCantorUniform : cantorUniformMeasure.IsOpenPosMeasure :=
  isOpenPosMeasure_of_wordCylinder_ne_zero _ fun σ ↦ by
    rw [cantorUniformMeasure_wordCylinder]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

end CylinderPremeasure

section GeneralizedBernoulliMeasure

/-- Coordinate `PMF` on `Bool` assigning probability $1 - p$ to `false` ($0$) and $p$ to `true`
($1$) when $p \le 1$ (clamping $1 - p = 0$ in `ℝ≥0` when $p > 1$). -/
@[expose]
noncomputable def inhomogeneousBernoulliPMF (p : ℝ≥0) : PMF Bool :=
  cantorBernoulliPMF (1 - p)

/-- Definitional formula for `MeasureTheory.inhomogeneousBernoulliPMF`. -/
lemma inhomogeneousBernoulliPMF_def (p : ℝ≥0) :
    inhomogeneousBernoulliPMF p = cantorBernoulliPMF (1 - p) :=
  rfl

/-- `inhomogeneousBernoulliPMF p` assigns probability $1 - p$ to `false`. -/
@[simp, grind =]
lemma inhomogeneousBernoulliPMF_apply_false (p : ℝ≥0) :
    inhomogeneousBernoulliPMF p false = ((1 - p : ℝ≥0) : ℝ≥0∞) :=
  cantorBernoulliPMF_apply_false tsub_le_self

/-- For $p \le 1$, `inhomogeneousBernoulliPMF p` assigns probability $p$ to `true`. -/
@[simp, grind =]
lemma inhomogeneousBernoulliPMF_apply_true {p : ℝ≥0} (hp : p ≤ 1) :
    inhomogeneousBernoulliPMF p true = (p : ℝ≥0∞) := by
  rw [inhomogeneousBernoulliPMF, cantorBernoulliPMF_apply_true tsub_le_self,
    tsub_tsub_cancel_of_le hp]

/-- Inhomogeneous generalized Bernoulli product probability measure $\mathbb{P}_p$ on `ℕ → Bool`. -/
@[expose]
noncomputable def generalizedBernoulliMeasure (p : ℕ → ℝ≥0) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun n ↦ (inhomogeneousBernoulliPMF (p n)).toMeasure

/-- Definitional formula for `MeasureTheory.generalizedBernoulliMeasure`. -/
lemma generalizedBernoulliMeasure_def (p : ℕ → ℝ≥0) :
    generalizedBernoulliMeasure p =
      Measure.infinitePi fun n ↦ (inhomogeneousBernoulliPMF (p n)).toMeasure :=
  rfl

/-- Every `generalizedBernoulliMeasure p` on `ℕ → Bool` is a Borel probability measure. -/
instance instIsProbabilityMeasureGeneralizedBernoulliMeasure (p : ℕ → ℝ≥0) :
    IsProbabilityMeasure (generalizedBernoulliMeasure p) := by
  rw [generalizedBernoulliMeasure_def]
  infer_instance

/-- Under `generalizedBernoulliMeasure p` with $p_n \le 1$, `wordCylinder σ` has measure
$\prod_{i < |\sigma|} (\sigma_i ? p_i : 1 - p_i)$. -/
@[simp, grind =]
theorem generalizedBernoulliMeasure_wordCylinder (p : ℕ → ℝ≥0) (hp : ∀ n, p n ≤ 1)
    (σ : List Bool) :
    generalizedBernoulliMeasure p (wordCylinder σ) =
      ∏ i : Fin σ.length,
        if σ[i.val]'i.isLt then (p i.val : ℝ≥0∞) else ((1 - p i.val : ℝ≥0) : ℝ≥0∞) := by
  rw [generalizedBernoulliMeasure, infinitePi_wordCylinder]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases σ[i.val]'i.isLt <;> simp [hp i.val]

/-- Real-valued cylinder evaluation of `generalizedBernoulliMeasure p` on `wordCylinder σ`. -/
@[simp, grind =]
lemma measureReal_generalizedBernoulliMeasure_wordCylinder (p : ℕ → ℝ≥0) (hp : ∀ n, p n ≤ 1)
    (σ : List Bool) :
    (generalizedBernoulliMeasure p).real (wordCylinder σ) =
      ∏ i : Fin σ.length, if σ[i.val]'i.isLt then (p i.val : ℝ) else 1 - (p i.val : ℝ) := by
  rw [Measure.real, generalizedBernoulliMeasure_wordCylinder p hp, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases σ[i.val]'i.isLt
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ENNReal.coe_toReal, NNReal.coe_sub (hp i.val), NNReal.coe_one]
  · simp

/-- Word-weight function $w_p(\sigma) = \prod_{i < |\sigma|} (\sigma_i ? p_i : 1 - p_i)$ in `ℝ≥0`.
-/
@[expose]
def generalizedBernoulliWeight (p : ℕ → ℝ≥0) (σ : List Bool) : ℝ≥0 :=
  ∏ i : Fin σ.length, if σ[i.val]'i.isLt then p i.val else 1 - p i.val

/-- Definitional formula for `MeasureTheory.generalizedBernoulliWeight`. -/
lemma generalizedBernoulliWeight_def (p : ℕ → ℝ≥0) :
    generalizedBernoulliWeight p =
      fun σ : List Bool ↦ ∏ i : Fin σ.length, if σ[i.val]'i.isLt then p i.val else 1 - p i.val :=
  rfl

/-- Pointwise product formula for `MeasureTheory.generalizedBernoulliWeight`. -/
lemma generalizedBernoulliWeight_apply (p : ℕ → ℝ≥0) (σ : List Bool) :
    generalizedBernoulliWeight p σ =
      ∏ i : Fin σ.length, if σ[i.val]'i.isLt then p i.val else 1 - p i.val :=
  rfl

/-- The empty word has weight $1$ under `MeasureTheory.generalizedBernoulliWeight`. -/
@[simp, grind =]
lemma generalizedBernoulliWeight_nil (p : ℕ → ℝ≥0) :
    generalizedBernoulliWeight p [] = 1 := by
  simp [generalizedBernoulliWeight]

/-- `generalizedBernoulliWeight p` is a normalized binary premeasure whenever $p_n \le 1$ for all
$n \in \mathbb{N}$. -/
lemma isNormalizedBinaryPremeasure_generalizedBernoulliWeight (p : ℕ → ℝ≥0) (hp : ∀ n, p n ≤ 1) :
    IsNormalizedBinaryPremeasure (generalizedBernoulliWeight p) := by
  refine ⟨generalizedBernoulliWeight_nil p, fun u ↦ ?_⟩
  have hstep : ∀ b : Bool,
      generalizedBernoulliWeight p (u ++ [b]) =
        generalizedBernoulliWeight p u * (if b then p u.length else 1 - p u.length) := fun b ↦ by
    have hlen : (u ++ [b]).length = u.length + 1 := by simp
    rw [generalizedBernoulliWeight_apply, generalizedBernoulliWeight_apply]
    let e : Fin (u.length + 1) ≃ Fin (u ++ [b]).length := finCongr hlen.symm
    rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by simp [e, List.getElem_append_left i.isLt]
    · simp [e]
  rw [hstep false, hstep true, ← mul_add]
  simp [tsub_add_cancel_of_le (hp u.length)]

/-- `generalizedBernoulliMeasure p` coincides with `cylinderPremeasure` of
`generalizedBernoulliWeight p` whenever $p_n \le 1$ for all $n$. -/
theorem generalizedBernoulliMeasure_eq_cylinderPremeasure (p : ℕ → ℝ≥0) (hp : ∀ n, p n ≤ 1) :
    generalizedBernoulliMeasure p =
      cylinderPremeasure (generalizedBernoulliWeight p)
        (isNormalizedBinaryPremeasure_generalizedBernoulliWeight p hp).isCylinderPremeasure := by
  refine eq_cylinderPremeasure _ _ fun σ ↦ ?_
  rw [generalizedBernoulliMeasure_wordCylinder p hp, generalizedBernoulliWeight_apply]
  have hcast :
      ((∏ i : Fin σ.length, if σ[i.val]'i.isLt then p i.val else 1 - p i.val : ℝ≥0) : ℝ≥0∞) =
        ∏ i : Fin σ.length,
          ((if σ[i.val]'i.isLt then p i.val else 1 - p i.val : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [hcast]
  exact Finset.prod_congr rfl fun i _ ↦ by cases σ[i.val]'i.isLt <;> rfl

/-- Homogeneous specialization: when $p_n = q \le 1$ is constant,
`generalizedBernoulliMeasure (fun _ ↦ q) = cantorBernoulliMeasure (1 - q)`. -/
theorem generalizedBernoulliMeasure_const {q : ℝ≥0} (hq : q ≤ 1) :
    generalizedBernoulliMeasure (fun _ ↦ q) = cantorBernoulliMeasure (1 - q) := by
  refine measure_ext_of_wordCylinder fun σ ↦ ?_
  rw [generalizedBernoulliMeasure_wordCylinder _ (fun _ ↦ hq),
    cantorBernoulliMeasure_wordCylinder tsub_le_self]
  exact Finset.prod_congr rfl fun i _ ↦ by cases σ[i.val]'i.isLt <;> simp [tsub_tsub_cancel_of_le
      hq]

/-- When $p_n = 2^{-1}$ for all $n$, `generalizedBernoulliMeasure` equals `cantorUniformMeasure`. -/
@[simp, grind =]
theorem generalizedBernoulliMeasure_const_half :
    generalizedBernoulliMeasure (fun _ ↦ 2⁻¹) = cantorUniformMeasure := by
  have hsub : (1 - (2⁻¹ : ℝ≥0) : ℝ≥0) = 2⁻¹ := by ext; norm_num
  rw [generalizedBernoulliMeasure_const (by norm_num), hsub, cantorBernoulliMeasure_half]

/-- Whenever $0 < p_n < 1$ for all $n$, `generalizedBernoulliMeasure p` is open-positive. -/
theorem isOpenPosMeasure_generalizedBernoulliMeasure {p : ℕ → ℝ≥0}
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1) :
    (generalizedBernoulliMeasure p).IsOpenPosMeasure := by
  refine isOpenPosMeasure_of_wordCylinder_ne_zero _ fun σ ↦ ?_
  rw [generalizedBernoulliMeasure_wordCylinder p (fun n ↦ (hp1 n).le)]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  cases σ[i.val]'i.isLt
  · exact ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt (hp1 i.val)).ne'
  · exact ENNReal.coe_ne_zero.mpr (hp0 i.val).ne'

/-- When $\delta \le p_n \le 1 - \delta$ with $\delta > 0$, `generalizedBernoulliMeasure p` is
atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_generalizedBernoulliMeasure_of_bdd {p : ℕ → ℝ≥0} {δ : ℝ≥0}
    (hδ : 0 < δ) (hlo : ∀ n, δ ≤ p n) (hhi : ∀ n, p n ≤ 1 - δ) :
    NullSingletonClass (generalizedBernoulliMeasure p) := by
  have hp1 : ∀ n, p n ≤ 1 := fun n ↦ (hhi n).trans tsub_le_self
  let r : ℝ≥0∞ := ((1 - δ : ℝ≥0) : ℝ≥0∞)
  have hr_lt : r < 1 := ENNReal.coe_lt_one_iff.mpr (tsub_lt_self zero_lt_one hδ)
  refine ⟨fun z ↦ ?_⟩
  have hle : ∀ n : ℕ,
      generalizedBernoulliMeasure p (wordCylinder (List.ofFn fun i : Fin n ↦ z i)) ≤ r ^ n := by
    intro n
    rw [generalizedBernoulliMeasure_wordCylinder p hp1]
    have hprod :
        (∏ i : Fin (List.ofFn fun j : Fin n ↦ z j).length,
          if (List.ofFn fun j : Fin n ↦ z j)[i.val]'i.isLt
          then (p i.val : ℝ≥0∞) else ((1 - p i.val : ℝ≥0) : ℝ≥0∞)) ≤
        ∏ _ : Fin (List.ofFn fun j : Fin n ↦ z j).length, r :=
      Finset.prod_le_prod fun i _ ↦ by
        cases (List.ofFn fun j : Fin n ↦ z j)[i.val]'i.isLt
        · exact ENNReal.coe_le_coe.mpr (tsub_le_tsub_left (hlo i.val) 1)
        · exact ENNReal.coe_le_coe.mpr (hhi i.val)
    simpa [Finset.prod_const] using hprod
  exact nonpos_iff_eq_zero.mp <| ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt) <|
    Eventually.of_forall fun n ↦
      (measure_mono (singleton_subset_iff.mpr
        (mem_wordCylinder_iff.mpr fun i _ ↦ by rw [List.getElem_ofFn]))).trans (hle n)

/-- Positive `[Nontrivial]` witness for `IsCylinderPremeasure` with positive root mass. -/
lemma exists_nontrivial_isCylinderPremeasure :
    ∃ (A : Type) (_ : Fintype A) (_ : Nontrivial A) (w : List A → ℝ≥0),
      0 < w [] ∧ IsCylinderPremeasure w :=
  ⟨Bool, inferInstance, inferInstance, generalizedBernoulliWeight (fun _ ↦ 2⁻¹),
    by simp,
    (isNormalizedBinaryPremeasure_generalizedBernoulliWeight (fun _ ↦ 2⁻¹)
      (fun _ ↦ by norm_num)).isCylinderPremeasure⟩

/-- Negative `[Nontrivial]` witness for `IsCylinderPremeasure`. -/
lemma exists_nontrivial_not_isCylinderPremeasure :
    ∃ (A : Type) (_ : Fintype A) (_ : Nontrivial A) (w : List A → ℝ≥0),
      ¬ IsCylinderPremeasure w :=
  ⟨Bool, inferInstance, inferInstance, fun _ ↦ 1, not_isCylinderPremeasure_const_one⟩

/-- Positive witness for `IsNormalizedBinaryPremeasure`. -/
lemma exists_isNormalizedBinaryPremeasure :
    ∃ w : List Bool → ℝ≥0, IsNormalizedBinaryPremeasure w :=
  ⟨generalizedBernoulliWeight (fun _ ↦ 2⁻¹),
    isNormalizedBinaryPremeasure_generalizedBernoulliWeight _ fun _ ↦ by norm_num⟩

/-- Negative witness for `IsNormalizedBinaryPremeasure`. -/
lemma exists_not_isNormalizedBinaryPremeasure :
    ∃ w : List Bool → ℝ≥0, ¬ IsNormalizedBinaryPremeasure w :=
  ⟨fun _ ↦ 1, fun h ↦ not_isCylinderPremeasure_const_one h.isCylinderPremeasure⟩

end GeneralizedBernoulliMeasure

end MeasureTheory
