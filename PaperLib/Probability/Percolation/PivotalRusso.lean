module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pivotal Coordinates, Boolean Sensitivity, and the Margulis–Russo Formula

Building on `PaperLib.Probability.Percolation.BernoulliProduct`, this module develops directed
pivotality, symmetric Boolean sensitivity, coordinate and total influences, multilinear polynomial
extensions, and the Margulis–Russo differential and integral formulas on Boolean configuration
spaces $\iota \to \mathrm{Bool}$:

1. **Pivotal sets, sensitivity sets, influences, and multilinear extensions**:
   `ProbabilityTheory.pivotalSet`, `ProbabilityTheory.sensitiveSet`,
   `ProbabilityTheory.coordInfluence`, `ProbabilityTheory.totalInfluence`,
   `ProbabilityTheory.updateCoordReal`, and `ProbabilityTheory.multilinearExt`.
2. **Sensitivity equivalence, sub-$\sigma$-algebra measurability, and coordinate independence**:
   $\mathrm{Piv}_i(A) = \mathrm{Sens}_i(A)$ for increasing events,
   $\mathcal{F}_{\iota \setminus \{i\}}^*$-measurability,
   independence from $\{\omega \mid \omega_i = \mathrm{true}\}$ over arbitrary $\iota$, and
   $\mathbb{P}_{\boldsymbol{p}}(A \cap \mathrm{Piv}_i(A)) =
   p_i \, \mathrm{Inf}_i^{\boldsymbol{p}}(A)$.
3. **Multilinear calculus, the Margulis–Russo formula, and strict monotonicity**:
   $\Phi_A(\boldsymbol{p}) = \mathbb{P}_{\boldsymbol{p}}(A)$, smoothness `ContDiff ℝ ⊤`, partial
   derivatives $\partial_i \Phi_A = \Phi_{A_i^+} - \Phi_{A_i^-}$, homogeneous Margulis–Russo
   derivative and integral formulas on $[0, 1]$, strict monotonicity, and `Fin 2 → Bool` witnesses.

## Main declarations

- `ProbabilityTheory.pivotalSet`, `ProbabilityTheory.sensitiveSet`,
  `ProbabilityTheory.coordInfluence`, `ProbabilityTheory.totalInfluence`: directed pivotal set,
  Boolean sensitivity set, and coordinate/total influences.
- `ProbabilityTheory.multilinearExt`, `ProbabilityTheory.updateCoordReal`: multilinear polynomial
  extension $\Phi_A : (\iota \to \mathbb{R}) \to \mathbb{R}$ and coordinate real update.
- `ProbabilityTheory.pivotalSet_eq_sensitiveSet_of_isUpperSet`,
  `ProbabilityTheory.indepSet_pivotalSet_eval_true`,
  `ProbabilityTheory.bernoulliProdMeasure_real_inter_pivotalSet`: sensitivity equivalence,
  coordinate independence, and pivotal intersection probability.
- `ProbabilityTheory.contDiff_multilinearExt`,
  `ProbabilityTheory.hasDerivAt_multilinearExt_updateCoordReal`,
  `ProbabilityTheory.fderiv_multilinearExt_updateCoordReal_zero_one`,
  `ProbabilityTheory.fderiv_multilinearExt_coe_eq_coordInfluence_of_isUpperSet`: smoothness and
  partial derivative formulas for `multilinearExt`.
- `ProbabilityTheory.hasDerivAt_multilinearExt_const_of_isUpperSet`,
  `ProbabilityTheory.bernoulliHomMeasure_real_sub_eq_integral_pivotalSet`,
  `ProbabilityTheory.bernoulliHomMeasure_real_strictMono_of_isUpperSet`: homogeneous Margulis–Russo
  derivative, interval-integral formula, and strict monotonicity.

## References

* Pierre Tesio, *How much do increasing events occur disjointly?*, arXiv:2610.32658 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal

/-! ### Pivotal sets, Boolean sensitivity, influences, and multilinear extensions -/

section Definitions

/-- Directed (upward) pivotal set $\mathrm{Piv}_i(A)$ of coordinate $i \in \iota$ for an event
$A \subseteq (\iota \to \mathrm{Bool})$, consisting of all configurations $\omega$ with
$\omega^{i \leftarrow \mathrm{true}} \in A$ and $\omega^{i \leftarrow \mathrm{false}} \notin A$. -/
def pivotalSet {ι : Type*} (A : Set (ι → Bool)) (i : ι) : Set (ι → Bool) :=
  {ω | setCoord ω i true ∈ A ∧ setCoord ω i false ∉ A}

/-- Definitional expansion of `pivotalSet`. -/
theorem pivotalSet_def {ι : Type*} (A : Set (ι → Bool)) (i : ι) :
    pivotalSet A i = {ω | setCoord ω i true ∈ A ∧ setCoord ω i false ∉ A} := rfl

/-- Membership characterization of `pivotalSet A i`. -/
@[simp, grind =]
theorem mem_pivotalSet {ι : Type*} {A : Set (ι → Bool)} {i : ι} {ω : ι → Bool} :
    ω ∈ pivotalSet A i ↔ setCoord ω i true ∈ A ∧ setCoord ω i false ∉ A := Iff.rfl

/-- No coordinate is pivotal for the empty event `∅`. -/
@[simp]
theorem pivotalSet_empty {ι : Type*} (i : ι) : pivotalSet (∅ : Set (ι → Bool)) i = ∅ := by ext; simp

/-- No coordinate is pivotal for the full event `Set.univ`. -/
@[simp]
theorem pivotalSet_univ {ι : Type*} (i : ι) :
    pivotalSet (Set.univ : Set (ι → Bool)) i = ∅ := by ext; simp

/-- Symmetric Boolean sensitivity set $\mathrm{Sens}_i(A)$ of coordinate $i \in \iota$ for an event
$A \subseteq (\iota \to \mathrm{Bool})$, consisting of all configurations $\omega$ for which
$\omega^{i \leftarrow \mathrm{true}} \in A \iff \omega^{i \leftarrow \mathrm{false}} \notin A$. -/
def sensitiveSet {ι : Type*} (A : Set (ι → Bool)) (i : ι) : Set (ι → Bool) :=
  {ω | setCoord ω i true ∈ A ↔ setCoord ω i false ∉ A}

/-- Definitional expansion of `sensitiveSet`. -/
theorem sensitiveSet_def {ι : Type*} (A : Set (ι → Bool)) (i : ι) :
    sensitiveSet A i = {ω | setCoord ω i true ∈ A ↔ setCoord ω i false ∉ A} := rfl

/-- Membership characterization of `sensitiveSet A i`. -/
@[simp, grind =]
theorem mem_sensitiveSet {ι : Type*} {A : Set (ι → Bool)} {i : ι} {ω : ι → Bool} :
    ω ∈ sensitiveSet A i ↔ (setCoord ω i true ∈ A ↔ setCoord ω i false ∉ A) := Iff.rfl

/-- No coordinate is Boolean-sensitive for the empty event `∅`. -/
@[simp]
theorem sensitiveSet_empty {ι : Type*} (i : ι) :
    sensitiveSet (∅ : Set (ι → Bool)) i = ∅ := by ext; simp

/-- No coordinate is Boolean-sensitive for the full event `Set.univ`. -/
@[simp]
theorem sensitiveSet_univ {ι : Type*} (i : ι) :
    sensitiveSet (Set.univ : Set (ι → Bool)) i = ∅ := by ext; simp

/-- Coordinate influence $\mathrm{Inf}_i^{\boldsymbol{p}}(A) =
\mathbb{P}_{\boldsymbol{p}}(\mathrm{Piv}_i(A))$ of coordinate $i \in \iota$ on $A$. -/
noncomputable def coordInfluence {ι : Type*} (p : ι → unitInterval) (A : Set (ι → Bool))
    (i : ι) : ℝ := (bernoulliProdMeasure p).real (pivotalSet A i)

/-- Definitional expansion of `coordInfluence`. -/
theorem coordInfluence_def {ι : Type*} (p : ι → unitInterval) (A : Set (ι → Bool)) (i : ι) :
    coordInfluence p A i = (bernoulliProdMeasure p).real (pivotalSet A i) := rfl

/-- Coordinate influence vanishes for the empty event `∅`. -/
@[simp]
theorem coordInfluence_empty {ι : Type*} (p : ι → unitInterval) (i : ι) :
    coordInfluence p ∅ i = 0 := by simp [coordInfluence_def]

/-- Coordinate influence vanishes for the full event `Set.univ`. -/
@[simp]
theorem coordInfluence_univ {ι : Type*} (p : ι → unitInterval) (i : ι) :
    coordInfluence p Set.univ i = 0 := by simp [coordInfluence_def]

/-- Coordinate influence is nonnegative. -/
theorem coordInfluence_nonneg {ι : Type*} (p : ι → unitInterval) (A : Set (ι → Bool)) (i : ι) :
    0 ≤ coordInfluence p A i := measureReal_nonneg

/-- Coordinate influence is at most $1$. -/
theorem coordInfluence_le_one {ι : Type*} (p : ι → unitInterval) (A : Set (ι → Bool)) (i : ι) :
    coordInfluence p A i ≤ 1 := measureReal_le_one

/-- Total influence $I^{\boldsymbol{p}}(A) = \sum_{i \in \iota} \mathrm{Inf}_i^{\boldsymbol{p}}(A)$
over a finite index type $\iota$. -/
noncomputable def totalInfluence {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (A : Set (ι → Bool)) : ℝ := ∑ i, coordInfluence p A i

/-- Definitional expansion of `totalInfluence`. -/
theorem totalInfluence_def {ι : Type*} [Fintype ι] (p : ι → unitInterval) (A : Set (ι → Bool)) :
    totalInfluence p A = ∑ i, coordInfluence p A i := rfl

/-- Over an empty index set, the total influence vanishes identically. -/
@[simp]
theorem totalInfluence_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (p : ι → unitInterval)
    (A : Set (ι → Bool)) :
    totalInfluence p A = 0 := by simp [totalInfluence_def]

/-- Total influence vanishes for the empty event `∅`. -/
@[simp]
theorem totalInfluence_empty {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    totalInfluence p ∅ = 0 := by simp [totalInfluence_def]

/-- Total influence vanishes for the full event `Set.univ`. -/
@[simp]
theorem totalInfluence_univ {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    totalInfluence p Set.univ = 0 := by simp [totalInfluence_def]

/-- Total influence is nonnegative. -/
theorem totalInfluence_nonneg {ι : Type*} [Fintype ι] (p : ι → unitInterval) (A : Set (ι → Bool)) :
    0 ≤ totalInfluence p A := Finset.sum_nonneg fun i _ ↦ coordInfluence_nonneg p A i

/-- Single-coordinate update of a real vector $x : \iota \to \mathbb{R}$, setting coordinate $i$ to
$s$ without requiring a `DecidableEq ι` assumption in the signature. -/
noncomputable def updateCoordReal {ι : Type*} (x : ι → ℝ) (i : ι) (s : ℝ) : ι → ℝ := by
  classical exact Function.update x i s

/-- Definitional expansion of `updateCoordReal` as classical `Function.update`. -/
theorem updateCoordReal_def {ι : Type*} (x : ι → ℝ) (i : ι) (s : ℝ) :
    updateCoordReal x i s = @Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) x i s := rfl

/-- Evaluating `updateCoordReal x i s` at the updated coordinate $i$ returns $s$. -/
@[simp, grind =]
theorem updateCoordReal_same {ι : Type*} (x : ι → ℝ) (i : ι) (s : ℝ) :
    updateCoordReal x i s i = s := by classical simp [updateCoordReal_def]

/-- Updating coordinate $i$ of $x : \iota \to \mathbb{R}$ leaves coordinates $j \ne i$ unchanged. -/
@[grind =]
theorem updateCoordReal_of_ne {ι : Type*} (x : ι → ℝ) {i j : ι} (s : ℝ) (h : j ≠ i) :
    updateCoordReal x i s j = x j := by classical exact Function.update_of_ne h s x

/-- Updating coordinate $i$ of $x : \iota \to \mathbb{R}$ to $x_i$ leaves $x$ unchanged. -/
@[simp, grind =]
theorem updateCoordReal_self {ι : Type*} (x : ι → ℝ) (i : ι) :
    updateCoordReal x i (x i) = x := by classical simp [updateCoordReal_def]

/-- Repeated updates to coordinate $i$ keep only the outer real value $t$. -/
@[simp, grind =]
theorem updateCoordReal_idem {ι : Type*} (x : ι → ℝ) (i : ι) (s t : ℝ) :
    updateCoordReal (updateCoordReal x i s) i t = updateCoordReal x i t := by
  classical simp [updateCoordReal_def]

/-- Multilinear polynomial extension $\Phi_A : (\iota \to \mathbb{R}) \to \mathbb{R}$ of an event
$A \subseteq (\iota \to \mathrm{Bool})$ over a finite index type $\iota$. -/
noncomputable def multilinearExt {ι : Type*} [Fintype ι] (A : Set (ι → Bool)) (x : ι → ℝ) : ℝ :=
  ∑' ω : ι → Bool, A.indicator (fun ω ↦ ∏ i, if ω i then x i else 1 - x i) ω

/-- Definitional expansion of `multilinearExt`. -/
theorem multilinearExt_def {ι : Type*} [Fintype ι] (A : Set (ι → Bool)) (x : ι → ℝ) :
    multilinearExt A x =
      ∑' ω : ι → Bool, A.indicator (fun ω ↦ ∏ i, if ω i then x i else 1 - x i) ω := rfl

/-- Explicit finite-sum polynomial representation of `multilinearExt` over `A.toFinset`:
$\Phi_A(\boldsymbol{x}) = \sum_{\omega \in A} \prod_{i \in \iota} (\omega(i) x_i +
(1 - \omega(i))(1 - x_i))$. -/
theorem multilinearExt_eq_sum_toFinset {ι : Type*} [Fintype ι] (A : Set (ι → Bool))
    [Fintype A] (x : ι → ℝ) :
    multilinearExt A x =
      ∑ ω ∈ A.toFinset,
        ∏ i, (((ω i).toNat : ℝ) * x i + (1 - ((ω i).toNat : ℝ)) * (1 - x i)) := by
  classical
  rw [multilinearExt_def, tsum_fintype,
    ← Finset.sum_indicator_subset _ (Finset.subset_univ A.toFinset)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ A
  · have hmem : ω ∈ (A.toFinset : Set (ι → Bool)) := by simpa using hω
    rw [Set.indicator_of_mem hω, Set.indicator_of_mem hmem]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases ω i <;> simp
  · simp [hω]

/-- The multilinear polynomial extension of the empty event vanishes identically. -/
@[simp]
theorem multilinearExt_empty {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    multilinearExt (∅ : Set (ι → Bool)) x = 0 := by simp [multilinearExt_def]

/-- The multilinear polynomial extension of the full configuration space equals $1$ identically. -/
@[simp]
theorem multilinearExt_univ {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    multilinearExt (Set.univ : Set (ι → Bool)) x = 1 := by
  classical
  rw [multilinearExt_def, tsum_fintype]
  simp only [Set.indicator_univ]
  simpa using (Fintype.prod_sum (fun (i : ι) (b : Bool) ↦ if b then x i else 1 - x i)).symm

end Definitions

/-! ### Sensitivity equivalence, sub-$\sigma$-algebra measurability, and independence -/

section SensitivityAndIndependence

/-- Every directedly pivotal configuration for $A$ at $i$ is Boolean-sensitive for $A$ at $i$:
$\mathrm{Piv}_i(A) \subseteq \mathrm{Sens}_i(A)$. -/
theorem pivotalSet_subset_sensitiveSet {ι : Type*} (A : Set (ι → Bool)) (i : ι) :
    pivotalSet A i ⊆ sensitiveSet A i :=
  fun _ ⟨h1, h0⟩ ↦ ⟨fun _ ↦ h0, fun _ ↦ h1⟩

/-- Pointwise sensitivity equivalence: for an increasing event
$A \subseteq (\iota \to \mathrm{Bool})$, directed pivotality at $i$ coincides with symmetric
Boolean sensitivity at $i$. -/
theorem mem_pivotalSet_iff_mem_sensitiveSet_of_isUpperSet {ι : Type*} {A : Set (ι → Bool)}
    (hA : IsUpperSet A) (i : ι) (ω : ι → Bool) :
    ω ∈ pivotalSet A i ↔ ω ∈ sensitiveSet A i := by
  refine ⟨fun h ↦ pivotalSet_subset_sensitiveSet A i h, fun h ↦ ?_⟩
  rw [mem_sensitiveSet] at h
  rw [mem_pivotalSet]
  by_cases h0 : setCoord ω i false ∈ A
  · have hle : setCoord ω i false ≤ setCoord ω i true :=
      (setCoord_false_le ω i).trans (le_setCoord_true ω i)
    exact False.elim ((h.mp (hA hle h0)) h0)
  · exact ⟨h.mpr h0, h0⟩

/-- For an increasing event $A \subseteq (\iota \to \mathrm{Bool})$, the directed pivotal set
equals the symmetric Boolean sensitivity set: $\mathrm{Piv}_i(A) = \mathrm{Sens}_i(A)$. -/
theorem pivotalSet_eq_sensitiveSet_of_isUpperSet {ι : Type*} {A : Set (ι → Bool)}
    (hA : IsUpperSet A) (i : ι) :
    pivotalSet A i = sensitiveSet A i :=
  Set.ext (mem_pivotalSet_iff_mem_sensitiveSet_of_isUpperSet hA i)

private lemma measurable_comap_compl_setCoord {ι : Type*} (i : ι) (b : Bool) :
    Measurable[MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi,
      MeasurableSpace.pi] (fun ω : ι → Bool ↦ setCoord ω i b) := by
  refine @Measurable.of_eval (ι → Bool) _ _
    (MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi) _ _ fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa only [setCoord_same] using measurable_const
  · have hmem : j ∈ ({i}ᶜ : Set ι) := hji
    have heq : (fun ω : ι → Bool ↦ setCoord ω i b j) =
        (fun η : ({i}ᶜ : Set ι) → Bool ↦ η ⟨j, hmem⟩) ∘ ({i}ᶜ : Set ι).domRestrict := by
      ext ω; exact setCoord_of_ne ω b hji
    rw [heq]
    exact (measurable_pi_apply (⟨j, hmem⟩ : ({i}ᶜ : Set ι))).comp (Measurable.of_comap_le le_rfl)

/-- Over an arbitrary index set $\iota$, if $A$ is measurable in the product $\sigma$-algebra, then
`pivotalSet A i` is measurable with respect to the complementary restriction sub-$\sigma$-algebra
$\mathcal{F}_{\iota \setminus \{i\}}^*$. -/
theorem measurableSet_comap_compl_pivotalSet {ι : Type*} {A : Set (ι → Bool)}
    (hA : MeasurableSet A) (i : ι) :
    MeasurableSet[MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi]
      (pivotalSet A i) :=
  (measurable_comap_compl_setCoord i true hA).inter
    (measurable_comap_compl_setCoord i false hA).compl

/-- Over an arbitrary index set $\iota$, if $A$ is measurable in the product $\sigma$-algebra, then
`sensitiveSet A i` is measurable with respect to the complementary restriction sub-$\sigma$-algebra
$\mathcal{F}_{\iota \setminus \{i\}}^*$. -/
theorem measurableSet_comap_compl_sensitiveSet {ι : Type*} {A : Set (ι → Bool)}
    (hA : MeasurableSet A) (i : ι) :
    MeasurableSet[MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi]
      (sensitiveSet A i) := by
  have heq : sensitiveSet A i =
      ({ω | setCoord ω i true ∈ A} \ {ω | setCoord ω i false ∈ A}) ∪
        ({ω | setCoord ω i false ∈ A} \ {ω | setCoord ω i true ∈ A}) := by
    ext ω
    simp only [mem_sensitiveSet, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    by_cases h1 : setCoord ω i true ∈ A <;> by_cases h0 : setCoord ω i false ∈ A <;>
      simp [h1, h0]
  rw [heq]
  have hm1 := measurable_comap_compl_setCoord i true hA
  have hm0 := measurable_comap_compl_setCoord i false hA
  exact (hm1.diff hm0).union (hm0.diff hm1)

/-- Measurability of `pivotalSet A i` in the product $\sigma$-algebra on
$\iota \to \mathrm{Bool}$. -/
theorem measurableSet_pivotalSet {ι : Type*} {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (i : ι) :
    MeasurableSet (pivotalSet A i) :=
  (Measurable.of_eval fun j : ({i}ᶜ : Set ι) ↦ measurable_pi_apply (j : ι)).comap_le _
    (measurableSet_comap_compl_pivotalSet hA i)

/-- Measurability of `sensitiveSet A i` in the product $\sigma$-algebra on
$\iota \to \mathrm{Bool}$. -/
theorem measurableSet_sensitiveSet {ι : Type*} {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (i : ι) :
    MeasurableSet (sensitiveSet A i) :=
  (Measurable.of_eval fun j : ({i}ᶜ : Set ι) ↦ measurable_pi_apply (j : ι)).comap_le _
    (measurableSet_comap_compl_sensitiveSet hA i)

private lemma measurableSet_comap_singleton_eval_true {ι : Type*} (i : ι) :
    MeasurableSet[MeasurableSpace.comap ({i} : Set ι).domRestrict MeasurableSpace.pi]
      {ω : ι → Bool | ω i = true} :=
  ⟨(fun η : ({i} : Set ι) → Bool ↦ η ⟨i, rfl⟩) ⁻¹' {true},
    (measurableSet_singleton true).preimage (measurable_pi_apply _), rfl⟩

/-- Over an arbitrary index set $\iota$, `pivotalSet A i` is independent of the coordinate event
$\{\omega \mid \omega_i = \mathrm{true}\}$ under `bernoulliProdMeasure p`. -/
theorem indepSet_pivotalSet_eval_true {ι : Type*} (p : ι → unitInterval) {A : Set (ι → Bool)}
    (hA : MeasurableSet A) (i : ι) :
    IndepSet (pivotalSet A i) {ω | ω i = true} (bernoulliProdMeasure p) :=
  (indep_comap_domRestrict_bernoulliProdMeasure p
    (disjoint_compl_left : Disjoint ({i}ᶜ : Set ι) {i})).indepSet_of_measurableSet
    (measurableSet_comap_compl_pivotalSet hA i) (measurableSet_comap_singleton_eval_true i)

/-- Over an arbitrary index set $\iota$, `sensitiveSet A i` is independent of the coordinate event
$\{\omega \mid \omega_i = \mathrm{true}\}$ under `bernoulliProdMeasure p`. -/
theorem indepSet_sensitiveSet_eval_true {ι : Type*} (p : ι → unitInterval) {A : Set (ι → Bool)}
    (hA : MeasurableSet A) (i : ι) :
    IndepSet (sensitiveSet A i) {ω | ω i = true} (bernoulliProdMeasure p) :=
  (indep_comap_domRestrict_bernoulliProdMeasure p
    (disjoint_compl_left : Disjoint ({i}ᶜ : Set ι) {i})).indepSet_of_measurableSet
    (measurableSet_comap_compl_sensitiveSet hA i) (measurableSet_comap_singleton_eval_true i)

/-- Set-theoretic pivotal intersection identity: $A \cap \mathrm{Piv}_i(A) =
\{\omega \mid \omega_i = \mathrm{true}\} \cap \mathrm{Piv}_i(A)$. -/
theorem inter_pivotalSet_eq_eval_true_inter {ι : Type*} (A : Set (ι → Bool)) (i : ι) :
    A ∩ pivotalSet A i = {ω | ω i = true} ∩ pivotalSet A i := by
  ext ω
  simp only [mem_pivotalSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hωA, h1, h0⟩ ↦ ⟨?_, h1, h0⟩, fun ⟨hωi, h1, h0⟩ ↦ ⟨?_, h1, h0⟩⟩
  · cases h : ω i
    · exact False.elim (h0 (by rwa [show setCoord ω i false = ω by rw [← h, setCoord_self]]))
    · rfl
  · rwa [← show setCoord ω i true = ω by rw [← hωi, setCoord_self]]

/-- Over an arbitrary index set $\iota$, for any measurable event $A$,
$\mathbb{P}_{\boldsymbol{p}}(A \cap \mathrm{Piv}_i(A)) = p_i \,
\mathbb{P}_{\boldsymbol{p}}(\mathrm{Piv}_i(A))$. -/
theorem bernoulliProdMeasure_real_inter_pivotalSet {ι : Type*} (p : ι → unitInterval)
    {A : Set (ι → Bool)} (hA : MeasurableSet A) (i : ι) :
    (bernoulliProdMeasure p).real (A ∩ pivotalSet A i) =
      (p i : ℝ) * (bernoulliProdMeasure p).real (pivotalSet A i) := by
  rw [inter_pivotalSet_eq_eval_true_inter, Set.inter_comm, measureReal_def,
    (indepSet_pivotalSet_eval_true p hA i).measure_inter_eq_mul, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, bernoulliProdMeasure_real_eval_true, mul_comm]

/-- Pivotal intersection formula expressed in terms of `coordInfluence`:
$\mathbb{P}_{\boldsymbol{p}}(A \cap \mathrm{Piv}_i(A)) =
p_i \, \mathrm{Inf}_i^{\boldsymbol{p}}(A)$. -/
theorem bernoulliProdMeasure_real_inter_pivotalSet_eq_mul_coordInfluence {ι : Type*}
    (p : ι → unitInterval) {A : Set (ι → Bool)} (hA : MeasurableSet A) (i : ι) :
    (bernoulliProdMeasure p).real (A ∩ pivotalSet A i) = (p i : ℝ) * coordInfluence p A i :=
  bernoulliProdMeasure_real_inter_pivotalSet p hA i

end SensitivityAndIndependence

/-! ### Multilinear calculus and partial derivative identities -/

section MultilinearCalculus

/-- Over a finite index set $\iota$, the multilinear extension `multilinearExt A` agrees on
$[0, 1]^\iota$ with `(bernoulliProdMeasure p).real A`. -/
@[simp]
theorem multilinearExt_coe_eq_bernoulliProdMeasure_real {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (A : Set (ι → Bool)) :
    multilinearExt A (fun i ↦ (p i : ℝ)) = (bernoulliProdMeasure p).real A :=
  (bernoulliProdMeasure_real_apply p A).symm

/-- Over a finite index set $\iota$, the multilinear polynomial extension
$\Phi_A : (\iota \to \mathbb{R}) \to \mathbb{R}$ is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_multilinearExt {ι : Type*} [Fintype ι] (A : Set (ι → Bool)) :
    ContDiff ℝ (⊤ : ℕ∞) (multilinearExt A) := by
  classical
  have heq : multilinearExt A = fun x : ι → ℝ ↦
      ∑ ω : ι → Bool, A.indicator (fun ω ↦ ∏ i, if ω i then x i else 1 - x i) ω := by
    ext x; rw [multilinearExt_def, tsum_fintype]
  rw [heq]
  refine ContDiff.sum fun ω _ ↦ ?_
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω]
    refine contDiff_prod fun i _ ↦ ?_
    cases ω i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact contDiff_const.sub (contDiff_apply ℝ (fun _ ↦ ℝ) i)
    · simp only [↓reduceIte]
      exact contDiff_apply ℝ (fun _ ↦ ℝ) i
  · simp only [Set.indicator_of_notMem hω]
    exact contDiff_const

private lemma multilinearExt_updateCoordReal_eq_affine {ι : Type*} [Fintype ι]
    (A : Set (ι → Bool)) (i : ι) (x : ι → ℝ) (s : ℝ) :
    multilinearExt A (updateCoordReal x i s) =
      s * multilinearExt {ω | setCoord ω i true ∈ A} x +
        (1 - s) * multilinearExt {ω | setCoord ω i false ∈ A} x := by
  classical
  rw [multilinearExt_def, multilinearExt_def, multilinearExt_def,
    tsum_fintype, tsum_fintype, tsum_fintype]
  have hslice : ∀ b : Bool,
      ∑ ω : ι → Bool,
          ({ω | setCoord ω i b ∈ A} : Set (ι → Bool)).indicator
            (fun ω ↦ ∏ j, if ω j then x j else 1 - x j) ω =
        ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool ↦ ω i = b),
          A.indicator (fun ω ↦ ∏ j ∈ Finset.univ.erase i, (if ω j then x j else 1 - x j)) ω := by
    intro b
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → Bool)) (fun ω ↦ ω i = b)]
    have hswap : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool ↦ ¬ω i = b),
          ({ω | setCoord ω i b ∈ A} : Set (ι → Bool)).indicator
            (fun ω ↦ ∏ j, if ω j then x j else 1 - x j) ω =
        ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool ↦ ω i = b),
          ({ω | setCoord ω i b ∈ A} : Set (ι → Bool)).indicator
            (fun ω ↦ (if !b then x i else 1 - x i) *
              ∏ j ∈ Finset.univ.erase i, (if ω j then x j else 1 - x j)) ω := by
      refine Finset.sum_bij (fun ω _ ↦ setCoord ω i b) (fun ω _ ↦ by simp)
        (fun ω₁ h₁ ω₂ h₂ heq ↦ ?_)
        (fun ω hω ↦ ⟨setCoord ω i (!b), by simp, ?_⟩) (fun ω hω ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hb₁ : ω₁ i = !b := by cases h₁' : ω₁ i <;> cases b <;> simp_all
        have hb₂ : ω₂ i = !b := by cases h₂' : ω₂ i <;> cases b <;> simp_all
        ext j
        by_cases hji : j = i
        · subst hji; exact hb₁.trans hb₂.symm
        · have h := congr_fun heq j
          rwa [setCoord_of_ne _ _ hji, setCoord_of_ne _ _ hji] at h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        rw [setCoord_idem, ← hω, setCoord_self]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        have hnot : ω i = !b := by cases hω' : ω i <;> cases b <;> simp_all
        have hmem_iff : setCoord ω i b ∈ ({ω' | setCoord ω' i b ∈ A} : Set (ι → Bool)) ↔
            ω ∈ ({ω' | setCoord ω' i b ∈ A} : Set (ι → Bool)) := by simp
        by_cases hm : ω ∈ ({ω' | setCoord ω' i b ∈ A} : Set (ι → Bool))
        · have hm' : setCoord ω i b ∈ ({ω' | setCoord ω' i b ∈ A} : Set (ι → Bool)) :=
            hmem_iff.mpr hm
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm',
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hnot]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [setCoord_of_ne _ _ (Finset.ne_of_mem_erase hj)]
        · have hm' : setCoord ω i b ∉ ({ω' | setCoord ω' i b ∈ A} : Set (ι → Bool)) :=
            mt hmem_iff.mp hm
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hself : setCoord ω i b = ω := by rw [← hω, setCoord_self]
    have hmem_iff : ω ∈ ({ω' | setCoord ω' i b ∈ A} : Set (ι → Bool)) ↔ ω ∈ A := by
      simp [hself]
    by_cases hm : ω ∈ A
    · have hm' : ω ∈ ({ω' | setCoord ω' i b ∈ A} : Set (ι → Bool)) := hmem_iff.mpr hm
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm', Set.indicator_of_mem hm,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hω]
      cases b <;> simp <;> ring
    · have hm' : ω ∉ ({ω' | setCoord ω' i b ∈ A} : Set (ι → Bool)) := mt hmem_iff.mp hm
      simp [hm, hm']
  rw [hslice true, hslice false, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → Bool)) (fun ω ↦ ω i = true)]
  have hnot_true : Finset.univ.filter (fun ω : ι → Bool ↦ ¬ω i = true) =
      Finset.univ.filter (fun ω : ι → Bool ↦ ω i = false) := by ext ω; simp
  rw [hnot_true]
  congr 1
  · refine Finset.sum_congr rfl fun ω hω ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    by_cases hm : ω ∈ A
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hω]
      simp only [↓reduceIte, updateCoordReal_same]
      exact congrArg (s * ·)
        (Finset.prod_congr rfl fun j hj ↦ by
          rw [updateCoordReal_of_ne _ _ (Finset.ne_of_mem_erase hj)])
    · simp [hm]
  · refine Finset.sum_congr rfl fun ω hω ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    by_cases hm : ω ∈ A
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hω]
      simp only [Bool.false_eq_true, ↓reduceIte, updateCoordReal_same]
      exact congrArg ((1 - s) * ·)
        (Finset.prod_congr rfl fun j hj ↦ by
          rw [updateCoordReal_of_ne _ _ (Finset.ne_of_mem_erase hj)])
    · simp [hm]

/-- Coordinate-slice `HasDerivAt` identity for `multilinearExt`: differentiating
$t \mapsto \Phi_A(\boldsymbol{x}^{i \leftarrow t})$ yields
$\Phi_{\{\omega \mid \omega^{i \leftarrow \mathrm{true}} \in A\}}(\boldsymbol{x}) -
\Phi_{\{\omega \mid \omega^{i \leftarrow \mathrm{false}} \in A\}}(\boldsymbol{x})$. -/
theorem hasDerivAt_multilinearExt_updateCoordReal {ι : Type*} [Fintype ι]
    (A : Set (ι → Bool)) (x : ι → ℝ) (i : ι) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ multilinearExt A (updateCoordReal x i t))
      (multilinearExt {ω | setCoord ω i true ∈ A} x -
        multilinearExt {ω | setCoord ω i false ∈ A} x) s := by
  have heq : (fun t : ℝ ↦ multilinearExt A (updateCoordReal x i t)) =
      fun t : ℝ ↦ t * multilinearExt {ω | setCoord ω i true ∈ A} x +
        (1 - t) * multilinearExt {ω | setCoord ω i false ∈ A} x := by
    ext t; exact multilinearExt_updateCoordReal_eq_affine A i x t
  rw [heq]
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * multilinearExt {ω | setCoord ω i true ∈ A} x)
      (1 * multilinearExt {ω | setCoord ω i true ∈ A} x) s :=
    (hasDerivAt_id s).mul_const _
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * multilinearExt {ω | setCoord ω i false ∈ A} x)
      ((0 - 1) * multilinearExt {ω | setCoord ω i false ∈ A} x) s :=
    ((hasDerivAt_const s 1).sub (hasDerivAt_id s)).mul_const _
  convert hd1.add hd2 using 1
  ring

/-- One-dimensional `deriv` of `multilinearExt` along coordinate $i$. -/
theorem deriv_multilinearExt_updateCoordReal {ι : Type*} [Fintype ι]
    (A : Set (ι → Bool)) (x : ι → ℝ) (i : ι) (s : ℝ) :
    deriv (fun t : ℝ ↦ multilinearExt A (updateCoordReal x i t)) s =
      multilinearExt {ω | setCoord ω i true ∈ A} x -
        multilinearExt {ω | setCoord ω i false ∈ A} x :=
  (hasDerivAt_multilinearExt_updateCoordReal A x i s).deriv

/-- Directional Fréchet derivative of `multilinearExt` along the $i$-th standard basis vector
`updateCoordReal 0 i 1`:
$\frac{\partial \Phi_A}{\partial x_i}(\boldsymbol{x}) =
\Phi_{\{\omega \mid \omega^{i \leftarrow \mathrm{true}} \in A\}}(\boldsymbol{x}) -
\Phi_{\{\omega \mid \omega^{i \leftarrow \mathrm{false}} \in A\}}(\boldsymbol{x})$. -/
theorem fderiv_multilinearExt_updateCoordReal_zero_one {ι : Type*} [Fintype ι]
    (A : Set (ι → Bool)) (x : ι → ℝ) (i : ι) :
    fderiv ℝ (multilinearExt A) x (updateCoordReal 0 i 1) =
      multilinearExt {ω | setCoord ω i true ∈ A} x -
        multilinearExt {ω | setCoord ω i false ∈ A} x := by
  classical
  have hf : HasFDerivAt (multilinearExt A) (fderiv ℝ (multilinearExt A) x)
      (updateCoordReal x i (x i)) := by
    simpa using ((contDiff_multilinearExt A).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hu : HasDerivAt (updateCoordReal x i) (updateCoordReal 0 i 1) (x i) := by
    change HasDerivAt (Function.update x i) (Function.update 0 i 1) (x i)
    convert hasDerivAt_update x i (x i) using 2
    ext j; by_cases hji : j = i <;> simp [hji]
  exact (hf.comp_hasDerivAt (x i) hu).unique
    (hasDerivAt_multilinearExt_updateCoordReal A x i (x i))

/-- For an increasing event $A \subseteq (\iota \to \mathrm{Bool})$, the multilinear extension of
`pivotalSet A i` equals the difference of the two coordinate-fixed slice extensions. -/
theorem multilinearExt_pivotalSet_of_isUpperSet {ι : Type*} [Fintype ι] {A : Set (ι → Bool)}
    (hA : IsUpperSet A) (i : ι) (x : ι → ℝ) :
    multilinearExt (pivotalSet A i) x =
      multilinearExt {ω | setCoord ω i true ∈ A} x -
        multilinearExt {ω | setCoord ω i false ∈ A} x := by
  classical
  rw [multilinearExt_def, multilinearExt_def, multilinearExt_def,
    tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hle : setCoord ω i false ≤ setCoord ω i true :=
    (setCoord_false_le ω i).trans (le_setCoord_true ω i)
  by_cases h0 : setCoord ω i false ∈ A
  · have h1 : setCoord ω i true ∈ A := hA hle h0
    simp [show ω ∉ pivotalSet A i from fun h ↦ h.2 h0,
      show ω ∈ ({ω' | setCoord ω' i true ∈ A} : Set (ι → Bool)) from h1,
      show ω ∈ ({ω' | setCoord ω' i false ∈ A} : Set (ι → Bool)) from h0]
  · by_cases h1 : setCoord ω i true ∈ A
    · simp [show ω ∈ pivotalSet A i from ⟨h1, h0⟩,
        show ω ∈ ({ω' | setCoord ω' i true ∈ A} : Set (ι → Bool)) from h1,
        show ω ∉ ({ω' | setCoord ω' i false ∈ A} : Set (ι → Bool)) from h0]
    · simp [show ω ∉ pivotalSet A i from fun h ↦ h1 h.1,
        show ω ∉ ({ω' | setCoord ω' i true ∈ A} : Set (ι → Bool)) from h1,
        show ω ∉ ({ω' | setCoord ω' i false ∈ A} : Set (ι → Bool)) from h0]

/-- Coordinate-slice `HasDerivAt` for an increasing event $A$:
$\frac{d}{dt}\Phi_A(\boldsymbol{x}^{i \leftarrow t}) = \Phi_{\mathrm{Piv}_i(A)}(\boldsymbol{x})$. -/
theorem hasDerivAt_multilinearExt_updateCoordReal_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (x : ι → ℝ) (i : ι) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ multilinearExt A (updateCoordReal x i t))
      (multilinearExt (pivotalSet A i) x) s := by
  rw [multilinearExt_pivotalSet_of_isUpperSet hA]
  exact hasDerivAt_multilinearExt_updateCoordReal A x i s

/-- Coordinate-slice `deriv` for an increasing event $A$:
$\frac{d}{dt}\Phi_A(\boldsymbol{x}^{i \leftarrow t}) = \Phi_{\mathrm{Piv}_i(A)}(\boldsymbol{x})$. -/
theorem deriv_multilinearExt_updateCoordReal_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (x : ι → ℝ) (i : ι) (s : ℝ) :
    deriv (fun t : ℝ ↦ multilinearExt A (updateCoordReal x i t)) s =
      multilinearExt (pivotalSet A i) x :=
  (hasDerivAt_multilinearExt_updateCoordReal_of_isUpperSet hA x i s).deriv

/-- Directional partial derivative of `multilinearExt` for an increasing event $A$:
$\frac{\partial \Phi_A}{\partial x_i}(\boldsymbol{x}) =
\Phi_{\mathrm{Piv}_i(A)}(\boldsymbol{x})$. -/
theorem fderiv_multilinearExt_of_isUpperSet {ι : Type*} [Fintype ι] {A : Set (ι → Bool)}
    (hA : IsUpperSet A) (x : ι → ℝ) (i : ι) :
    fderiv ℝ (multilinearExt A) x (updateCoordReal 0 i 1) =
      multilinearExt (pivotalSet A i) x := by
  rw [fderiv_multilinearExt_updateCoordReal_zero_one,
    ← multilinearExt_pivotalSet_of_isUpperSet hA]

/-- Inhomogeneous Russo partial-derivative formula (coordinate slice form): at
$\boldsymbol{x} = \boldsymbol{p} \in [0, 1]^\iota$, the $i$-th partial derivative of $\Phi_A$
for an increasing event $A$ equals $\mathbb{P}_{\boldsymbol{p}}(\mathrm{Piv}_i(A))$. -/
theorem deriv_multilinearExt_coe_eq_pivotalSet_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (p : ι → unitInterval) (i : ι) (s : ℝ) :
    deriv (fun t : ℝ ↦ multilinearExt A (updateCoordReal (fun j ↦ (p j : ℝ)) i t)) s =
      (bernoulliProdMeasure p).real (pivotalSet A i) := by
  rw [deriv_multilinearExt_updateCoordReal_of_isUpperSet hA,
    multilinearExt_coe_eq_bernoulliProdMeasure_real]

/-- Inhomogeneous Russo partial-derivative formula in terms of `coordInfluence` (slice form). -/
theorem deriv_multilinearExt_coe_eq_coordInfluence_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (p : ι → unitInterval) (i : ι) (s : ℝ) :
    deriv (fun t : ℝ ↦ multilinearExt A (updateCoordReal (fun j ↦ (p j : ℝ)) i t)) s =
      coordInfluence p A i :=
  deriv_multilinearExt_coe_eq_pivotalSet_of_isUpperSet hA p i s

/-- Inhomogeneous Russo partial-derivative formula (Fréchet derivative form):
$\frac{\partial \Phi_A}{\partial x_i}(\boldsymbol{p}) =
\mathbb{P}_{\boldsymbol{p}}(\mathrm{Piv}_i(A))$. -/
theorem fderiv_multilinearExt_coe_eq_pivotalSet_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (p : ι → unitInterval) (i : ι) :
    fderiv ℝ (multilinearExt A) (fun j ↦ (p j : ℝ)) (updateCoordReal 0 i 1) =
      (bernoulliProdMeasure p).real (pivotalSet A i) := by
  rw [fderiv_multilinearExt_of_isUpperSet hA, multilinearExt_coe_eq_bernoulliProdMeasure_real]

/-- Inhomogeneous Russo partial-derivative formula in terms of `coordInfluence` (Fréchet form):
$\frac{\partial \Phi_A}{\partial x_i}(\boldsymbol{p}) = \mathrm{Inf}_i^{\boldsymbol{p}}(A)$. -/
theorem fderiv_multilinearExt_coe_eq_coordInfluence_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (p : ι → unitInterval) (i : ι) :
    fderiv ℝ (multilinearExt A) (fun j ↦ (p j : ℝ)) (updateCoordReal 0 i 1) =
      coordInfluence p A i :=
  fderiv_multilinearExt_coe_eq_pivotalSet_of_isUpperSet hA p i

end MultilinearCalculus

/-! ### Homogeneous Margulis–Russo derivative, integral formula, and strict monotonicity -/

section MargulisRusso

/-- Along the diagonal $t \mapsto (t)_{i \in \iota}$, `multilinearExt A` evaluates to
`(bernoulliHomMeasure ι t).real A` for every $t \in [0, 1]$. -/
theorem multilinearExt_const_coe_eq_bernoulliHomMeasure_real {ι : Type*} [Fintype ι]
    (t : unitInterval) (A : Set (ι → Bool)) :
    multilinearExt A (fun _ ↦ (t : ℝ)) = (bernoulliHomMeasure ι t).real A := by
  rw [bernoulliHomMeasure_def, ← multilinearExt_coe_eq_bernoulliProdMeasure_real]

private lemma continuous_sum_multilinearExt_pivotalSet {ι : Type*} [Fintype ι]
    (A : Set (ι → Bool)) :
    Continuous (fun s : ℝ ↦ ∑ i : ι, multilinearExt (pivotalSet A i) (fun _ ↦ s)) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ ↦ ∑ i : ι, multilinearExt (pivotalSet A i) (fun _ ↦ s)) :=
    ContDiff.sum fun i _ ↦
      (contDiff_multilinearExt (pivotalSet A i)).comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  exact hd.continuous

private lemma hasDerivAt_multilinearExt_const {ι : Type*} [Fintype ι]
    (A : Set (ι → Bool)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s))
      (∑ i : ι, (multilinearExt {ω | setCoord ω i true ∈ A} (fun _ ↦ t) -
        multilinearExt {ω | setCoord ω i false ∈ A} (fun _ ↦ t))) t := by
  classical
  have hf : HasFDerivAt (multilinearExt A) (fderiv ℝ (multilinearExt A) (fun _ ↦ t))
      (fun _ ↦ t) :=
    ((contDiff_multilinearExt A).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hdiag : HasDerivAt (fun s : ℝ ↦ (fun _ : ι ↦ s)) (fun _ : ι ↦ 1) t :=
    hasDerivAt_pi.2 fun _ ↦ hasDerivAt_id t
  have hcomp : HasDerivAt ((multilinearExt A) ∘ (fun s : ℝ ↦ (fun _ : ι ↦ s)))
      (fderiv ℝ (multilinearExt A) (fun _ ↦ t) (fun _ ↦ 1)) t :=
    hf.comp_hasDerivAt t hdiag
  have hone : (fun _ : ι ↦ (1 : ℝ)) = ∑ i : ι, updateCoordReal 0 i 1 := by
    ext j
    rw [Finset.sum_apply]
    have heq : ∀ i : ι, updateCoordReal 0 i 1 j = if j = i then 1 else 0 := fun i ↦ by
      change Function.update (0 : ι → ℝ) i 1 j = if j = i then 1 else 0
      by_cases hji : j = i <;> simp [hji]
    simp [heq]
  rw [hone, map_sum] at hcomp
  simpa only [Function.comp_def, fderiv_multilinearExt_updateCoordReal_zero_one] using hcomp

/-- **Homogeneous Margulis–Russo derivative formula** (`HasDerivAt`): for a finite index set
$\iota$, an increasing event $A \subseteq (\iota \to \mathrm{Bool})$, and $t \in [0, 1]$,
$\frac{d}{ds}\Phi_A(s, \dots, s)\big|_{s = t} =
\sum_{i \in \iota} \mathbb{P}_{\iota, t}(\mathrm{Piv}_i(A))$. -/
theorem hasDerivAt_multilinearExt_const_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (t : unitInterval) :
    HasDerivAt (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s))
      (∑ i : ι, (bernoulliHomMeasure ι t).real (pivotalSet A i)) (t : ℝ) := by
  have hd := hasDerivAt_multilinearExt_const A (t : ℝ)
  have hsum : (∑ i : ι, (multilinearExt {ω | setCoord ω i true ∈ A} (fun _ ↦ (t : ℝ)) -
        multilinearExt {ω | setCoord ω i false ∈ A} (fun _ ↦ (t : ℝ)))) =
      ∑ i : ι, (bernoulliHomMeasure ι t).real (pivotalSet A i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← multilinearExt_pivotalSet_of_isUpperSet hA,
      multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
  rwa [hsum] at hd

/-- **Homogeneous Margulis–Russo derivative formula** (`deriv`, sum of pivotal probabilities). -/
theorem deriv_multilinearExt_const_eq_sum_pivotalSet_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (t : unitInterval) :
    deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (t : ℝ) =
      ∑ i : ι, (bernoulliHomMeasure ι t).real (pivotalSet A i) :=
  (hasDerivAt_multilinearExt_const_of_isUpperSet hA t).deriv

/-- **Homogeneous Margulis–Russo derivative formula** (`deriv`, `totalInfluence` form):
$\frac{d}{ds}\Phi_A(s, \dots, s)\big|_{s = t} = I^{(t)_{i \in \iota}}(A)$. -/
theorem deriv_multilinearExt_const_eq_totalInfluence_of_isUpperSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (t : unitInterval) :
    deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (t : ℝ) =
      totalInfluence (fun _ ↦ t) A := by
  rw [deriv_multilinearExt_const_eq_sum_pivotalSet_of_isUpperSet hA, totalInfluence_def]
  rfl

/-- **Integral Margulis–Russo formula** (polynomial integrand): for a finite index set $\iota$, an
increasing event $A \subseteq (\iota \to \mathrm{Bool})$, and arbitrary $p, q \in [0, 1]$,
$\mathbb{P}_{\iota, q}(A) - \mathbb{P}_{\iota, p}(A) =
\int_p^q \sum_{i \in \iota} \Phi_{\mathrm{Piv}_i(A)}(t, \dots, t) \, dt$. -/
theorem bernoulliHomMeasure_real_sub_eq_integral_multilinearExt_pivotalSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (p q : unitInterval) :
    (bernoulliHomMeasure ι q).real A - (bernoulliHomMeasure ι p).real A =
      ∫ t in (p : ℝ)..(q : ℝ), ∑ i : ι, multilinearExt (pivotalSet A i) (fun _ ↦ t) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ multilinearExt A (fun _ ↦ s))
    (f' := fun s : ℝ ↦ ∑ i : ι, multilinearExt (pivotalSet A i) (fun _ ↦ s))
    (a := (p : ℝ)) (b := (q : ℝ))
    (fun s _ ↦ by
      have hd := hasDerivAt_multilinearExt_const A s
      simpa only [← multilinearExt_pivotalSet_of_isUpperSet hA] using hd)
    ((continuous_sum_multilinearExt_pivotalSet A).intervalIntegrable (p : ℝ) (q : ℝ))
  rw [← multilinearExt_const_coe_eq_bernoulliHomMeasure_real q A,
    ← multilinearExt_const_coe_eq_bernoulliHomMeasure_real p A, ← hftc]

/-- **Integral Margulis–Russo formula** (probability integrand): for a finite index set $\iota$, an
increasing event $A \subseteq (\iota \to \mathrm{Bool})$, and arbitrary $p, q \in [0, 1]$,
$\mathbb{P}_{\iota, q}(A) - \mathbb{P}_{\iota, p}(A) =
\int_p^q \sum_{i \in \iota} \mathbb{P}_{\iota, t}(\mathrm{Piv}_i(A)) \, dt$. -/
theorem bernoulliHomMeasure_real_sub_eq_integral_pivotalSet {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (p q : unitInterval) :
    (bernoulliHomMeasure ι q).real A - (bernoulliHomMeasure ι p).real A =
      ∫ t in (p : ℝ)..(q : ℝ),
        ∑ i : ι, (bernoulliHomMeasure ι (Set.projIcc 0 1 zero_le_one t)).real (pivotalSet A i) := by
  rw [bernoulliHomMeasure_real_sub_eq_integral_multilinearExt_pivotalSet hA p q]
  refine intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc p.property q.property ht
  rw [← multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
  simp [Set.projIcc_of_mem zero_le_one ht_mem]

private lemma exists_mem_pivotalSet_of_isUpperSet {ι : Type*} [Finite ι] {A : Set (ι → Bool)}
    (hA : IsUpperSet A) (hne : A.Nonempty) (hproper : A ≠ Set.univ) :
    ∃ (i : ι) (ω : ι → Bool), ω ∈ pivotalSet A i := by
  classical
  cases nonempty_fintype ι
  rcases hne with ⟨ω₀, hω₀⟩
  have htop : (fun _ : ι ↦ true) ∈ A := hA (fun _ ↦ Bool.le_true _) hω₀
  have hbot : (fun _ : ι ↦ false) ∉ A := fun h0 ↦
    hproper (Set.eq_univ_of_forall fun _ ↦ hA (fun _ ↦ Bool.false_le _) h0)
  suffices ∀ S : Finset ι, (fun j : ι ↦ decide (j ∈ S)) ∈ A →
      ∃ i ∈ S, ∃ ω : ι → Bool, ω ∈ pivotalSet A i by
    rcases this Finset.univ (by simpa using htop) with ⟨i, _, ω, hω⟩
    exact ⟨i, ω, hω⟩
  intro S
  induction S using Finset.induction with
  | empty => exact fun hmem ↦ False.elim (hbot (by simpa using hmem))
  | insert a s has ih =>
    intro hmem
    by_cases hs : (fun j : ι ↦ decide (j ∈ s)) ∈ A
    · rcases ih hs with ⟨i, hi, ω, hω⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, ω, hω⟩
    · refine ⟨a, Finset.mem_insert_self a s, fun j ↦ decide (j ∈ s), ?_, ?_⟩
      · have heq : setCoord (fun j : ι ↦ decide (j ∈ s)) a true =
            fun j : ι ↦ decide (j ∈ insert a s) := by
          ext j; by_cases hja : j = a
          · subst hja; simp
          · rw [setCoord_of_ne _ _ hja]; simp [hja]
        rwa [heq]
      · have heq : setCoord (fun j : ι ↦ decide (j ∈ s)) a false = fun j : ι ↦ decide (j ∈ s) := by
          ext j; by_cases hja : j = a
          · subst hja; simp [has]
          · rw [setCoord_of_ne _ _ hja]
        rwa [heq]

/-- **Strict monotonicity of Bernoulli probability**: over any finite index type $\iota$, if
$A \subseteq (\iota \to \mathrm{Bool})$ is a nonempty proper increasing event, then
$\mathbb{P}_{\iota, p}(A) < \mathbb{P}_{\iota, q}(A)$ whenever $p < q$ in $[0, 1]$. -/
theorem bernoulliHomMeasure_real_strictMono_of_isUpperSet {ι : Type*} [Finite ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (hne : A.Nonempty) (hproper : A ≠ Set.univ)
    {p q : unitInterval} (hpq : p < q) :
    (bernoulliHomMeasure ι p).real A < (bernoulliHomMeasure ι q).real A := by
  cases nonempty_fintype ι
  rcases exists_mem_pivotalSet_of_isUpperSet hA hne hproper with ⟨i₀, ω₀, hω₀⟩
  have hpq_real : (p : ℝ) < (q : ℝ) := hpq
  have hsub := bernoulliHomMeasure_real_sub_eq_integral_multilinearExt_pivotalSet hA p q
  have hmid_gt : (0 : ℝ) < ((p : ℝ) + (q : ℝ)) / 2 := by linarith [p.property.1]
  have hmid_lt : ((p : ℝ) + (q : ℝ)) / 2 < 1 := by linarith [q.property.2]
  let uMid : unitInterval := ⟨((p : ℝ) + (q : ℝ)) / 2, hmid_gt.le, hmid_lt.le⟩
  have hpos_mid :
      0 < ∑ i : ι, multilinearExt (pivotalSet A i) (fun _ ↦ ((p : ℝ) + (q : ℝ)) / 2) := by
    have heval : (∑ i : ι, multilinearExt (pivotalSet A i) (fun _ ↦ ((p : ℝ) + (q : ℝ)) / 2)) =
        ∑ i : ι, (bernoulliHomMeasure ι uMid).real (pivotalSet A i) :=
      Finset.sum_congr rfl fun i _ ↦
        multilinearExt_const_coe_eq_bernoulliHomMeasure_real uMid (pivotalSet A i)
    rw [heval]
    have hsing_pos : 0 < (bernoulliHomMeasure ι uMid).real {ω₀} := by
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
      refine Finset.prod_pos fun j _ ↦ ?_
      cases ω₀ j
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact sub_pos.mpr hmid_lt
      · simp only [↓reduceIte]; exact hmid_gt
    exact hsing_pos.trans_le ((measureReal_mono (Set.singleton_subset_iff.mpr hω₀)).trans
      (Finset.single_le_sum (fun i _ ↦ measureReal_nonneg) (Finset.mem_univ i₀)))
  have hint_pos : 0 < ∫ t in (p : ℝ)..(q : ℝ),
      ∑ i : ι, multilinearExt (pivotalSet A i) (fun _ ↦ t) := by
    refine intervalIntegral.integral_pos hpq_real
      (continuous_sum_multilinearExt_pivotalSet A).continuousOn (fun t ht ↦ ?_)
      ⟨((p : ℝ) + (q : ℝ)) / 2, ⟨by linarith, by linarith⟩, hpos_mid⟩
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans p.property.1 ht.1.le, le_trans ht.2 q.property.2⟩
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have heq := multilinearExt_const_coe_eq_bernoulliHomMeasure_real ⟨t, ht_mem⟩ (pivotalSet A i)
    dsimp only at heq
    rw [heq]
    exact measureReal_nonneg
  linarith

end MargulisRusso

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → Bool` -/

section NonVacuityWitnesses

/-- Positive non-vacuity witness on `Fin 2 → Bool`: the conjunctive event
$A = \{\omega \mid \omega_0 \land \omega_1\}$ is a proper nonempty increasing event for which
`pivotalSet A 0` is nonempty, `coordInfluence` at $p = 1/2$ is strictly positive, and Russo's
homogeneous derivative at $t = 1/2$ is strictly positive. -/
theorem exists_nontrivial_pivotal_russo_witness :
    ∃ (A : Set (Fin 2 → Bool)) (t : unitInterval),
      IsUpperSet A ∧ A.Nonempty ∧ A ≠ Set.univ ∧ (pivotalSet A 0).Nonempty ∧
      0 < coordInfluence (fun _ ↦ t) A 0 ∧
      0 < deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (t : ℝ) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let A : Set (Fin 2 → Bool) := {ω | ω 0 = true ∧ ω 1 = true}
  have hA_upper : IsUpperSet A := fun ω ω' hle ⟨h0, h1⟩ ↦
    ⟨Bool.eq_true_of_true_le (h0 ▸ hle 0), Bool.eq_true_of_true_le (h1 ▸ hle 1)⟩
  have hpiv0 : (fun _ : Fin 2 ↦ true) ∈ pivotalSet A 0 := by
    rw [mem_pivotalSet]
    refine ⟨⟨by simp, ?_⟩, fun h ↦ Bool.false_ne_true (by simpa using h.1)⟩
    rw [setCoord_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
  have h0_pos : 0 < coordInfluence (fun _ : Fin 2 ↦ half) A 0 := by
    rw [coordInfluence_def]
    have hsing_pos : 0 < (bernoulliProdMeasure (fun _ : Fin 2 ↦ half)).real
        {(fun _ : Fin 2 ↦ true)} := by
      rw [bernoulliProdMeasure_real_singleton]; norm_num [half]
    exact hsing_pos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hpiv0))
  refine ⟨A, half, hA_upper, ⟨fun _ ↦ true, ⟨rfl, rfl⟩⟩, ?_, ⟨fun _ ↦ true, hpiv0⟩, h0_pos, ?_⟩
  · intro huniv
    exact Bool.false_ne_true ((huniv ▸ Set.mem_univ (fun _ : Fin 2 ↦ false) : _ ∈ A).1)
  · rw [deriv_multilinearExt_const_eq_totalInfluence_of_isUpperSet hA_upper half,
      totalInfluence_def]
    exact h0_pos.trans_le
      (Finset.single_le_sum (fun i _ ↦ coordInfluence_nonneg _ A i) (Finset.mem_univ 0))

/-- Negative sharpness witness on `Fin 2 → Bool`: for the non-monotone event
$B = \{\omega \mid \omega_0 = \mathrm{false}\}$, directed pivotality and symmetric Boolean
sensitivity disagree ($\mathrm{Piv}_0(B) \ne \mathrm{Sens}_0(B)$) and homogeneous Bernoulli
probability decreases strictly from $p = 0$ to $q = 1$. -/
theorem exists_nontrivial_non_monotone_pivotal_sensitive_witness :
    ∃ (B : Set (Fin 2 → Bool)) (p q : unitInterval),
      ¬IsUpperSet B ∧ pivotalSet B 0 ≠ sensitiveSet B 0 ∧
      p < q ∧ (bernoulliHomMeasure (Fin 2) q).real B < (bernoulliHomMeasure (Fin 2) p).real B := by
  let B : Set (Fin 2 → Bool) := {ω | ω 0 = false}
  refine ⟨B, 0, 1, ?_, ?_, zero_lt_one, ?_⟩
  · intro hB
    have hle : (fun _ : Fin 2 ↦ false) ≤ (fun _ : Fin 2 ↦ true) := fun _ ↦ Bool.false_le _
    exact Bool.false_ne_true (hB hle (rfl : (fun _ : Fin 2 ↦ false) 0 = false)).symm
  · intro heq
    have hpiv : (fun _ : Fin 2 ↦ false) ∈ pivotalSet B 0 := heq ▸ (by simp [B])
    simp [B] at hpiv
  · have hp : (bernoulliHomMeasure (Fin 2) 0).real B = 1 := by
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false]; norm_num
    have hq : (bernoulliHomMeasure (Fin 2) 1).real B = 0 := by
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false]; norm_num
    linarith

end NonVacuityWitnesses

end ProbabilityTheory
