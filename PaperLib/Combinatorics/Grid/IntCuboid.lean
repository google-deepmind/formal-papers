module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.IntRect
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Integer-Lattice Slicing, Counting-Measure $L^p$ Norms, and Cuboid Geometry

This module develops coordinate slicing, counting-measure $L^p$ identities, forward discrete
partial derivatives, and cuboid/cube geometry on the integer lattice $\mathbb{Z}^n$
(`Fin n → ℤ`), proved under standard Lean axioms.

## Main declarations

- **Coordinate slicing and slice maxima** (`Combinatorics.Grid`):
  `coordDrop`, `coordInsert`, `coordSplitEquiv`, `coordSplitMeasurableEquiv`,
  `measurePreserving_coordSplitEquiv`, `measurePreserving_coordSplitEquiv_symm`, `coordMax`,
  `isGreatest_coordMax`, `exists_coordInsert_eq_coordMax`, `le_coordMax`,
  `le_coordMax_coordDrop`, `coordMax_nonneg`, `coordMax_eq_zero_iff`,
  `support_coordMax_finite`.
- **Counting-measure $L^p$ and integral formulas** (`Combinatorics.Grid`):
  `memLp_count_of_support_finite`, `integrable_count_of_support_finite`,
  `integral_count_eq_sum_of_support_subset`, `lpNorm_count_eq_sum_rpow_of_support_subset`,
  `lpNorm_count_rpow_eq_sum`, `lpNorm_indicator_one_count`, `lpNorm_one_indicator_one_count`.
- **Discrete partial derivatives, cuboids, and cubes** (`Combinatorics.Grid`):
  `latticePartial`, `support_latticePartial_finite`, `lpNorm_one_latticePartial_pos_of_ne_zero`,
  `IsIntCuboid`, `isIntCuboid_iff_exists_genIntRect`, `IsIntCube`,
  `isIntCube_iff_exists_genIntRect`, `IsIntCuboid.eq_pi_proj`, `ncard_pi_Icc_cast`,
  `lpNorm_one_latticePartial_indicator_pi_Icc`,
  `prod_lpNorm_one_latticePartial_indicator_isIntCuboid`,
  `IsIntCuboid.isIntCube_iff_lpNorm_eq`, `isIntCube_iff_isIntCuboid_and_lpNorm_eq`.

## References

* Yongjie Shi, Chengjie Yu, *Sharp Gagliardo-Nirenberg inequality and logarithmic Sobolev
  inequality on integer lattices*, arXiv:2511.00393 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

open scoped ENNReal

section CoordSlice

/-- Coordinate projection $\mathbb{Z}^n \to \mathbb{Z}^{\{j \ne i\}}$ omitting coordinate $i$,
sending $z$ to $(z_j)_{j \ne i}$. -/
@[expose] def coordDrop {n : ℕ} (i : Fin n) (z : Fin n → ℤ) : {j : Fin n // j ≠ i} → ℤ :=
  fun j ↦ z j.val

/-- Definitional expansion of `Combinatorics.Grid.coordDrop`. -/
lemma coordDrop_def {n : ℕ} (i : Fin n) (z : Fin n → ℤ) :
    coordDrop i z = fun j ↦ z j.val := rfl

/-- Coordinate evaluation of `Combinatorics.Grid.coordDrop`. -/
@[simp]
lemma coordDrop_apply {n : ℕ} (i : Fin n) (z : Fin n → ℤ) (j : {j : Fin n // j ≠ i}) :
    coordDrop i z j = z j.val := rfl

/-- Coordinate insertion rebuilding a lattice point in $\mathbb{Z}^n$ from its coordinates
$w : \{j : \mathrm{Fin}\,n // j \ne i\} \to \mathbb{Z}$ outside $i$ and $t \in \mathbb{Z}$ at
index $i$. -/
@[expose] def coordInsert {n : ℕ} (i : Fin n) (w : {j : Fin n // j ≠ i} → ℤ) (t : ℤ) :
    Fin n → ℤ :=
  fun k ↦ if hk : k = i then t else w ⟨k, hk⟩

/-- Definitional expansion of `Combinatorics.Grid.coordInsert`. -/
lemma coordInsert_def {n : ℕ} (i : Fin n) (w : {j : Fin n // j ≠ i} → ℤ) (t : ℤ) :
    coordInsert i w t = fun k ↦ if hk : k = i then t else w ⟨k, hk⟩ := rfl

/-- Evaluation of `Combinatorics.Grid.coordInsert` at the inserted coordinate. -/
@[simp]
lemma coordInsert_apply_self {n : ℕ} (i : Fin n) (w : {j : Fin n // j ≠ i} → ℤ) (t : ℤ) :
    coordInsert i w t i = t := by simp [coordInsert]

/-- Evaluation of `Combinatorics.Grid.coordInsert` away from the inserted coordinate. -/
@[simp]
lemma coordInsert_apply_ne {n : ℕ} (i : Fin n) (w : {j : Fin n // j ≠ i} → ℤ) (t : ℤ)
    {k : Fin n} (hk : k ≠ i) :
    coordInsert i w t k = w ⟨k, hk⟩ := by simp [coordInsert, hk]

/-- Dropping the inserted coordinate recovers the remaining-coordinate tuple. -/
@[simp]
lemma coordDrop_coordInsert {n : ℕ} (i : Fin n) (w : {j : Fin n // j ≠ i} → ℤ) (t : ℤ) :
    coordDrop i (coordInsert i w t) = w := by ext ⟨k, hk⟩; simp [hk]

/-- Re-inserting the $i$-th coordinate after dropping it recovers the original point. -/
@[simp]
lemma coordInsert_coordDrop {n : ℕ} (i : Fin n) (z : Fin n → ℤ) :
    coordInsert i (coordDrop i z) (z i) = z := by
  ext k; by_cases hk : k = i <;> simp [hk]

/-- Re-inserting $t$ at coordinate $i$ after dropping coordinate $i$ coincides with
`Function.update z i t`. -/
lemma coordInsert_coordDrop_eq_update {n : ℕ} (i : Fin n) (z : Fin n → ℤ) (t : ℤ) :
    coordInsert i (coordDrop i z) t = Function.update z i t := by
  ext k; by_cases hk : k = i <;> simp [hk]

/-- Shifting the inserted $i$-th coordinate by $m \in \mathbb{Z}$ translates the lattice point by
`Pi.single i m`. -/
lemma coordInsert_add_eq_add_single {n : ℕ} (i : Fin n) (w : {j : Fin n // j ≠ i} → ℤ)
    (t m : ℤ) :
    coordInsert i w (t + m) = coordInsert i w t + Pi.single i m := by
  ext k; by_cases hk : k = i <;> simp [hk]

/-- Coordinate-splitting bijection
$\mathbb{Z}^n \simeq \mathbb{Z}^{\{j \ne i\}} \times \mathbb{Z}$ sending $z$ to
$(\mathrm{coordDrop}\;i\;z, z_i)$. -/
@[expose] def coordSplitEquiv {n : ℕ} (i : Fin n) :
    (Fin n → ℤ) ≃ ({j : Fin n // j ≠ i} → ℤ) × ℤ where
  toFun z := (coordDrop i z, z i)
  invFun p := coordInsert i p.1 p.2
  left_inv z := coordInsert_coordDrop i z
  right_inv p := Prod.ext (coordDrop_coordInsert i p.1 p.2) (coordInsert_apply_self i p.1 p.2)

/-- Definitional expansion of `Combinatorics.Grid.coordSplitEquiv`. -/
lemma coordSplitEquiv_def {n : ℕ} (i : Fin n) :
    coordSplitEquiv i =
      { toFun := fun z ↦ (coordDrop i z, z i)
        invFun := fun p ↦ coordInsert i p.1 p.2
        left_inv := fun z ↦ coordInsert_coordDrop i z
        right_inv := fun p ↦
          Prod.ext (coordDrop_coordInsert i p.1 p.2) (coordInsert_apply_self i p.1 p.2) } := rfl

/-- Forward application of `Combinatorics.Grid.coordSplitEquiv`. -/
@[simp]
lemma coordSplitEquiv_apply {n : ℕ} (i : Fin n) (z : Fin n → ℤ) :
    coordSplitEquiv i z = (coordDrop i z, z i) := rfl

/-- Inverse application of `Combinatorics.Grid.coordSplitEquiv`. -/
@[simp]
lemma coordSplitEquiv_symm_apply {n : ℕ} (i : Fin n)
    (p : ({j : Fin n // j ≠ i} → ℤ) × ℤ) :
    (coordSplitEquiv i).symm p = coordInsert i p.1 p.2 := rfl

/-- Measurable equivalence
$\mathbb{Z}^n \simeq_{\mathrm{m}} \mathbb{Z}^{\{j \ne i\}} \times \mathbb{Z}$ induced by
`Combinatorics.Grid.coordSplitEquiv` on discrete measurable spaces. -/
@[expose] def coordSplitMeasurableEquiv {n : ℕ} (i : Fin n) :
    (Fin n → ℤ) ≃ᵐ ({j : Fin n // j ≠ i} → ℤ) × ℤ where
  toEquiv := coordSplitEquiv i
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

/-- Definitional expansion of `Combinatorics.Grid.coordSplitMeasurableEquiv`. -/
lemma coordSplitMeasurableEquiv_def {n : ℕ} (i : Fin n) :
    coordSplitMeasurableEquiv i =
      { toEquiv := coordSplitEquiv i
        measurable_toFun := measurable_of_countable _
        measurable_invFun := measurable_of_countable _ } := rfl

/-- Underlying equivalence of `Combinatorics.Grid.coordSplitMeasurableEquiv`. -/
@[simp]
lemma coordSplitMeasurableEquiv_toEquiv {n : ℕ} (i : Fin n) :
    (coordSplitMeasurableEquiv i).toEquiv = coordSplitEquiv i := rfl

/-- Forward application of `Combinatorics.Grid.coordSplitMeasurableEquiv`. -/
@[simp]
lemma coordSplitMeasurableEquiv_apply {n : ℕ} (i : Fin n) (z : Fin n → ℤ) :
    coordSplitMeasurableEquiv i z = (coordDrop i z, z i) := rfl

/-- Inverse application of `Combinatorics.Grid.coordSplitMeasurableEquiv`. -/
@[simp]
lemma coordSplitMeasurableEquiv_symm_apply {n : ℕ} (i : Fin n)
    (p : ({j : Fin n // j ≠ i} → ℤ) × ℤ) :
    (coordSplitMeasurableEquiv i).symm p = coordInsert i p.1 p.2 := rfl

private lemma count_prod_count_eq_count {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    (MeasureTheory.Measure.count : MeasureTheory.Measure α).prod
      (MeasureTheory.Measure.count : MeasureTheory.Measure β) =
      MeasureTheory.Measure.count := by
  refine MeasureTheory.Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, MeasureTheory.Measure.prod_prod,
    Set.singleton_prod_singleton, MeasureTheory.Measure.count_singleton,
    MeasureTheory.Measure.count_singleton, MeasureTheory.Measure.count_singleton, mul_one]

private lemma map_equiv_count_eq_count {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) :
    MeasureTheory.Measure.map e MeasureTheory.Measure.count = MeasureTheory.Measure.count := by
  ext s hs
  rw [MeasureTheory.Measure.map_apply e.measurable hs,
    MeasureTheory.Measure.count_apply (hs.preimage e.measurable),
    MeasureTheory.Measure.count_apply hs, ← e.injective.encard_image, e.image_preimage]

/-- `Combinatorics.Grid.coordSplitEquiv` is measure-preserving from counting measure on
$\mathbb{Z}^n$ to the product of counting measures on
$\mathbb{Z}^{\{j \ne i\}} \times \mathbb{Z}$. -/
theorem measurePreserving_coordSplitEquiv {n : ℕ} (i : Fin n) :
    MeasureTheory.MeasurePreserving (coordSplitEquiv i) MeasureTheory.Measure.count
      (MeasureTheory.Measure.count.prod MeasureTheory.Measure.count) := by
  refine ⟨(coordSplitMeasurableEquiv i).measurable, ?_⟩
  rw [count_prod_count_eq_count]
  exact map_equiv_count_eq_count (coordSplitMeasurableEquiv i)

/-- The inverse `(coordSplitEquiv i).symm` is measure-preserving from the product of counting
measures on $\mathbb{Z}^{\{j \ne i\}} \times \mathbb{Z}$ to counting measure on $\mathbb{Z}^n$. -/
theorem measurePreserving_coordSplitEquiv_symm {n : ℕ} (i : Fin n) :
    MeasureTheory.MeasurePreserving (coordSplitEquiv i).symm
      (MeasureTheory.Measure.count.prod MeasureTheory.Measure.count)
      MeasureTheory.Measure.count := by
  refine ⟨(coordSplitMeasurableEquiv i).symm.measurable, ?_⟩
  rw [count_prod_count_eq_count]
  exact map_equiv_count_eq_count (coordSplitMeasurableEquiv i).symm

/-- Coordinate-omitting maximum
$f_i(w) = \sup_{t \in \mathbb{Z}} f(\mathrm{coordInsert}\;i\;w\;t)$ of $f : \mathbb{Z}^n \to
\mathbb{R}$ along the $i$-th coordinate line over $w \in \mathbb{Z}^{\{j \ne i\}}$. -/
@[expose] noncomputable def coordMax {n : ℕ} (i : Fin n) (f : (Fin n → ℤ) → ℝ)
    (w : {j : Fin n // j ≠ i} → ℤ) : ℝ :=
  ⨆ t : ℤ, f (coordInsert i w t)

/-- Definitional expansion of `Combinatorics.Grid.coordMax`. -/
lemma coordMax_def {n : ℕ} (i : Fin n) (f : (Fin n → ℤ) → ℝ)
    (w : {j : Fin n // j ≠ i} → ℤ) :
    coordMax i f w = ⨆ t : ℤ, f (coordInsert i w t) := rfl

private lemma coordInsert_injective {n : ℕ} (i : Fin n) (w : {j : Fin n // j ≠ i} → ℤ) :
    Function.Injective (coordInsert i w) :=
  fun _ _ h ↦ by simpa using congr_fun h i

/-- For any finitely supported $f : \mathbb{Z}^n \to \mathbb{R}$, `coordMax i f w` is the greatest
element of the coordinate-line image
$\{f(\mathrm{coordInsert}\;i\;w\;t) \mid t \in \mathbb{Z}\}$. -/
theorem isGreatest_coordMax {n : ℕ} (i : Fin n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (w : {j : Fin n // j ≠ i} → ℤ) :
    IsGreatest (Set.range fun t : ℤ ↦ f (coordInsert i w t)) (coordMax i f w) := by
  let S : Set ℤ := coordInsert i w ⁻¹' f.support
  have hSfin : S.Finite := hf.preimage (coordInsert_injective i w).injOn
  obtain ⟨t₀, _, ht₀⟩ := (Set.infinite_univ.sdiff hSfin).nonempty
  have hne : (Set.range fun t : ℤ ↦ f (coordInsert i w t)).Nonempty :=
    ⟨0, t₀, Function.notMem_support.mp ht₀⟩
  have hfin : (Set.range fun t : ℤ ↦ f (coordInsert i w t)).Finite := by
    refine ((hSfin.image fun t : ℤ ↦ f (coordInsert i w t)).insert 0).subset ?_
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ S
    · exact Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (Function.notMem_support.mp ht))
  rw [coordMax_def, iSup]
  exact ⟨hne.csSup_mem hfin, fun _ hx ↦ le_csSup hfin.bddAbove hx⟩

/-- For any finitely supported $f : \mathbb{Z}^n \to \mathbb{R}$ and $w$, the slice maximum
`coordMax i f w` is attained at some $t \in \mathbb{Z}$. -/
theorem exists_coordInsert_eq_coordMax {n : ℕ} (i : Fin n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (w : {j : Fin n // j ≠ i} → ℤ) :
    ∃ t : ℤ, f (coordInsert i w t) = coordMax i f w :=
  (isGreatest_coordMax i hf w).1

/-- Pointwise upper bound $f(\mathrm{coordInsert}\;i\;w\;t) \le \mathrm{coordMax}\;i\;f\;w$ for
finitely supported $f$. -/
theorem le_coordMax {n : ℕ} (i : Fin n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (w : {j : Fin n // j ≠ i} → ℤ) (t : ℤ) :
    f (coordInsert i w t) ≤ coordMax i f w :=
  (isGreatest_coordMax i hf w).2 ⟨t, rfl⟩

/-- Pointwise upper bound $f(z) \le \mathrm{coordMax}\;i\;f\;(\mathrm{coordDrop}\;i\;z)$ for
finitely supported $f$. -/
theorem le_coordMax_coordDrop {n : ℕ} (i : Fin n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (z : Fin n → ℤ) :
    f z ≤ coordMax i f (coordDrop i z) := by
  simpa only [coordInsert_coordDrop] using le_coordMax i hf (coordDrop i z) (z i)

/-- Because $f$ vanishes outside a finite set and $\mathbb{Z}$ is infinite, `coordMax i f w` is
always nonnegative when $f$ has finite support. -/
theorem coordMax_nonneg {n : ℕ} (i : Fin n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (w : {j : Fin n // j ≠ i} → ℤ) :
    0 ≤ coordMax i f w := by
  have hSfin : (coordInsert i w ⁻¹' f.support).Finite :=
    hf.preimage (coordInsert_injective i w).injOn
  obtain ⟨t₀, _, ht₀⟩ := (Set.infinite_univ.sdiff hSfin).nonempty
  exact (Function.notMem_support.mp ht₀) ▸ le_coordMax i hf w t₀

/-- For a nonnegative finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$, the slice
maximum `coordMax i f w` vanishes if and only if $f$ vanishes along the entire $i$-coordinate line
over $w$. -/
theorem coordMax_eq_zero_iff {n : ℕ} (i : Fin n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : 0 ≤ f) (w : {j : Fin n // j ≠ i} → ℤ) :
    coordMax i f w = 0 ↔ ∀ t : ℤ, f (coordInsert i w t) = 0 := by
  refine ⟨fun hzero t ↦ le_antisymm ((le_coordMax i hf w t).trans_eq hzero) (hf0 _), fun hall ↦ ?_⟩
  obtain ⟨t, ht⟩ := exists_coordInsert_eq_coordMax i hf w
  rw [← ht, hall t]

/-- If $f : \mathbb{Z}^n \to \mathbb{R}$ has finite support, then `coordMax i f` also has finite
support. -/
theorem support_coordMax_finite {n : ℕ} (i : Fin n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) :
    (coordMax i f).support.Finite := by
  refine (hf.image (coordDrop i)).subset fun w hw ↦ ?_
  obtain ⟨t, ht⟩ := exists_coordInsert_eq_coordMax i hf w
  exact ⟨coordInsert i w t, Function.mem_support.mpr (ht.symm ▸ Function.mem_support.mp hw),
    coordDrop_coordInsert i w t⟩

end CoordSlice

section CountLpHelpers

private lemma eq_finset_sum_singleton_indicator {α : Type*} {s : Finset α} (f : α → ℝ)
    (hf : f.support ⊆ ↑s) :
    f = ∑ x ∈ s, ({x} : Set α).indicator (fun _ ↦ f x) := by
  classical
  ext y; rw [Finset.sum_apply]
  by_cases hy : y ∈ s
  · rw [Finset.sum_eq_single y (fun x _ hxy ↦
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy.symm) _)
      (fun hy' ↦ False.elim (hy' hy))]
    simp
  · rw [Finset.sum_eq_zero]
    · exact Function.notMem_support.mp fun hfy ↦ hy (hf hfy)
    · intro x hx
      have hxy : y ≠ x := fun h ↦ hy (h ▸ hx)
      exact Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy) _

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Any finitely supported real-valued function on a measurable-singleton space belongs to
`MeasureTheory.MemLp` for every exponent $p \in [0, \infty]$ with respect to counting measure. -/
theorem memLp_count_of_support_finite {p : ℝ≥0∞} {f : α → ℝ} (hf : f.support.Finite) :
    MeasureTheory.MemLp f p MeasureTheory.Measure.count := by
  classical
  rw [eq_finset_sum_singleton_indicator f (s := hf.toFinset) (by simp)]
  refine Finset.induction_on hf.toFinset MeasureTheory.MemLp.zero fun x s hxs ih ↦ ?_
  rw [Finset.sum_insert hxs]
  refine (MeasureTheory.memLp_indicator_const p (measurableSet_singleton x).nullMeasurableSet (f x)
    (Or.inr (by rw [MeasureTheory.Measure.count_singleton]; exact ENNReal.one_ne_top))).add ih

/-- Any finitely supported real-valued function on a measurable-singleton space is integrable with
respect to counting measure. -/
theorem integrable_count_of_support_finite {f : α → ℝ} (hf : f.support.Finite) :
    MeasureTheory.Integrable f MeasureTheory.Measure.count :=
  MeasureTheory.memLp_one_iff_integrable.mp (memLp_count_of_support_finite hf)

/-- The Bochner integral with respect to counting measure of a function supported in a `Finset` $s$
equals the finite sum $\sum_{x \in s} f(x)$. -/
theorem integral_count_eq_sum_of_support_subset {s : Finset α} {f : α → ℝ}
    (hf : f.support ⊆ ↑s) :
    ∫ x, f x ∂MeasureTheory.Measure.count = ∑ x ∈ s, f x := by
  have hint : MeasureTheory.IntegrableOn f s MeasureTheory.Measure.count :=
    (integrable_count_of_support_finite (s.finite_toSet.subset hf)).integrableOn
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ Function.notMem_support.mp fun hfx ↦ hx (hf hfx)),
    MeasureTheory.setIntegral_finset s hint]
  simp

/-- For $p > 0$ and $f : \alpha \to \mathbb{R}$ supported in $s : \mathrm{Finset}\,\alpha$, the
counting-measure $L^p$ seminorm `lpNorm f (ENNReal.ofReal p) count` equals
$(\sum_{x \in s} |f(x)|^p)^{1/p}$. -/
theorem lpNorm_count_eq_sum_rpow_of_support_subset {p : ℝ} (hp : 0 < p) {s : Finset α}
    {f : α → ℝ} (hf : f.support ⊆ ↑s) :
    MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count =
      (∑ x ∈ s, |f x| ^ p) ^ (1 / p) := by
  have haesm : MeasureTheory.AEStronglyMeasurable f MeasureTheory.Measure.count :=
    (memLp_count_of_support_finite (p := 1) (s.finite_toSet.subset hf)).aestronglyMeasurable
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hp.le, ← one_div]
  congr 1
  have hsupp : (fun x ↦ ‖f x‖ ^ p).support ⊆ ↑s := fun x hx ↦
    hf (Function.mem_support.mpr fun hfx ↦ hx (by simp [hfx, Real.zero_rpow hp.ne']))
  simpa only [Real.norm_eq_abs] using integral_count_eq_sum_of_support_subset hsupp

/-- For $p > 0$ and $f : \alpha \to \mathbb{R}$ supported in $s : \mathrm{Finset}\,\alpha$, raising
the counting-measure $L^p$ norm to the $p$-th power yields $\sum_{x \in s} |f(x)|^p$. -/
theorem lpNorm_count_rpow_eq_sum {p : ℝ} (hp : 0 < p) {s : Finset α} {f : α → ℝ}
    (hf : f.support ⊆ ↑s) :
    MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count ^ p =
      ∑ x ∈ s, |f x| ^ p := by
  rw [lpNorm_count_eq_sum_rpow_of_support_subset hp hf, one_div,
    Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hp.ne']

/-- For $p > 0$ and any finite subset $A \subseteq \alpha$, the counting-measure $L^p$ norm of the
indicator $\mathbf{1}_A$ equals $|A|^{1/p}$. -/
theorem lpNorm_indicator_one_count {p : ℝ} (hp : 0 < p) {A : Set α} (hA : A.Finite) :
    MeasureTheory.lpNorm (A.indicator (1 : α → ℝ)) (ENNReal.ofReal p) MeasureTheory.Measure.count =
      (A.ncard : ℝ) ^ (1 / p) := by
  have hsupp : (A.indicator (1 : α → ℝ)).support ⊆ ↑hA.toFinset := fun x hx ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hxA; exact hx (Set.indicator_of_notMem hxA _)
  rw [lpNorm_count_eq_sum_rpow_of_support_subset hp hsupp, Set.ncard_eq_toFinset_card A hA]
  congr 1
  calc
    ∑ x ∈ hA.toFinset, |A.indicator (1 : α → ℝ) x| ^ p
      = ∑ _x ∈ hA.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun x hx ↦ by
          rw [Set.indicator_of_mem (hA.mem_toFinset.mp hx)]; simp
    _ = (hA.toFinset.card : ℝ) := by simp

/-- For any finite subset $A \subseteq \alpha$, the counting-measure $L^1$ norm of the indicator
$\mathbf{1}_A$ equals $|A|$. -/
theorem lpNorm_one_indicator_one_count {A : Set α} (hA : A.Finite) :
    MeasureTheory.lpNorm (A.indicator (1 : α → ℝ)) 1 MeasureTheory.Measure.count =
      (A.ncard : ℝ) := by
  simpa using lpNorm_indicator_one_count zero_lt_one hA

end CountLpHelpers

section LatticePartialAndCuboids

/-- Forward discrete partial derivative $\partial_i f(z) = f(z + e_i) - f(z)$ along the $i$-th
coordinate axis on $\mathbb{Z}^n$. -/
@[expose] def latticePartial {n : ℕ} (i : Fin n) (f : (Fin n → ℤ) → ℝ) (z : Fin n → ℤ) : ℝ :=
  f (z + Pi.single i 1) - f z

/-- Definitional expansion of `Combinatorics.Grid.latticePartial`. -/
lemma latticePartial_def {n : ℕ} (i : Fin n) (f : (Fin n → ℤ) → ℝ) (z : Fin n → ℤ) :
    latticePartial i f z = f (z + Pi.single i 1) - f z := rfl

/-- Pointwise evaluation of `Combinatorics.Grid.latticePartial`. -/
@[simp]
lemma latticePartial_apply {n : ℕ} (i : Fin n) (f : (Fin n → ℤ) → ℝ) (z : Fin n → ℤ) :
    latticePartial i f z = f (z + Pi.single i 1) - f z := rfl

/-- The forward discrete partial derivative of the zero function vanishes. -/
@[simp]
lemma latticePartial_zero {n : ℕ} (i : Fin n) :
    latticePartial i (0 : (Fin n → ℤ) → ℝ) = 0 := by ext z; simp

/-- Linearity of `Combinatorics.Grid.latticePartial` under scalar multiplication. -/
@[simp]
lemma latticePartial_smul {n : ℕ} (i : Fin n) (c : ℝ) (f : (Fin n → ℤ) → ℝ) :
    latticePartial i (c • f) = c • latticePartial i f := by ext z; simp [mul_sub]

/-- If $f : \mathbb{Z}^n \to \mathbb{R}$ has finite support, then $\partial_i f$ also has finite
support. -/
theorem support_latticePartial_finite {n : ℕ} (i : Fin n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) :
    (latticePartial i f).support.Finite := by
  refine (hf.union (hf.image fun w ↦ w - Pi.single i 1)).subset fun z hz ↦ ?_
  rw [Function.mem_support, latticePartial_apply, sub_ne_zero] at hz
  by_cases hfz : f z = 0
  · exact Or.inr ⟨z + Pi.single i 1, Function.mem_support.mpr fun h1 ↦ hz (h1.trans hfz.symm),
      by simp⟩
  · exact Or.inl (Function.mem_support.mpr hfz)

/-- For any nonzero finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$ and any coordinate
index $i : \mathrm{Fin}\,n$, the counting-measure $L^1$ norm $\|\partial_i f\|_1$ is strictly
positive. -/
theorem lpNorm_one_latticePartial_pos_of_ne_zero {n : ℕ} (i : Fin n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : f ≠ 0) :
    0 < MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count := by
  refine lt_of_le_of_ne MeasureTheory.lpNorm_nonneg fun hzero ↦ ?_
  have hmem : MeasureTheory.MemLp (latticePartial i f) 1 MeasureTheory.Measure.count :=
    memLp_count_of_support_finite (support_latticePartial_finite i hf)
  have hae := MeasureTheory.Measure.ae_count_iff.mp
    ((MeasureTheory.lpNorm_eq_zero hmem one_ne_zero).mp hzero.symm)
  have hstep : ∀ z : Fin n → ℤ, f (z + Pi.single i 1) = f z := fun z ↦ sub_eq_zero.mp (hae z)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin n → ℤ, f z₀ ≠ 0 := Function.ne_iff.mp hf0
  have hconst : ∀ k : ℕ, f (z₀ + Pi.single i (k : ℤ)) = f z₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hadd : z₀ + Pi.single i ((k + 1 : ℕ) : ℤ) =
          (z₀ + Pi.single i (k : ℤ)) + Pi.single i 1 := by
        ext j; by_cases hj : j = i <;> simp [hj]; ring
      rw [hadd, hstep, ih]
  have hinj : Function.Injective (fun k : ℕ ↦ z₀ + Pi.single i (k : ℤ)) := fun k₁ k₂ h ↦ by
    simpa using congr_fun h i
  refine (Set.infinite_range_of_injective hinj) (hf.subset ?_)
  rintro _ ⟨k, rfl⟩
  exact Function.mem_support.mpr (by rw [hconst k]; exact hz₀)

/-- A subset $A \subseteq \mathbb{Z}^n$ is an integer cuboid if $A = \prod_{i=1}^n [a_i, b_i]$ for
some lattice points $a, b \in \mathbb{Z}^n$ with $a_i \le b_i$ for all $i$. -/
@[expose] def IsIntCuboid {n : ℕ} (A : Set (Fin n → ℤ)) : Prop :=
  ∃ a b : Fin n → ℤ, (∀ i, a i ≤ b i) ∧ A = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

/-- Definitional expansion of `Combinatorics.Grid.IsIntCuboid`. -/
lemma isIntCuboid_def {n : ℕ} (A : Set (Fin n → ℤ)) :
    IsIntCuboid A =
      (∃ a b : Fin n → ℤ, (∀ i, a i ≤ b i) ∧
        A = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) := rfl

/-- Coordinatewise interval characterization of `Combinatorics.Grid.IsIntCuboid`. -/
lemma isIntCuboid_iff {n : ℕ} {A : Set (Fin n → ℤ)} :
    IsIntCuboid A ↔
      ∃ a b : Fin n → ℤ, (∀ i, a i ≤ b i) ∧
        A = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := Iff.rfl

/-- A subset $A \subseteq \mathbb{Z}^n$ is an integer cuboid if and only if it is the underlying
set of a generalized integer rectangle `Combinatorics.Grid.GenIntRect`. -/
theorem isIntCuboid_iff_exists_genIntRect {n : ℕ} {A : Set (Fin n → ℤ)} :
    IsIntCuboid A ↔ ∃ R : GenIntRect n, A = R.toSet := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨⟨a, b, hab⟩, ?_⟩
    ext x
    simp [GenIntRect.mem_toSet, Pi.le_def, forall_and]
  · rintro ⟨R, rfl⟩
    refine ⟨R.lower, R.upper, R.le, ?_⟩
    ext x
    simp [GenIntRect.mem_toSet, Pi.le_def, forall_and]

/-- A subset $Q \subseteq \mathbb{Z}^n$ is an integer cube if $Q = \prod_{i=1}^n [a_i, b_i]$ for
some lattice points $a, b \in \mathbb{Z}^n$ with $a_i \le b_i$ and common side-length difference
$|b_i - a_i| = |b_j - a_j|$ for all $i, j$. -/
@[expose] def IsIntCube {n : ℕ} (Q : Set (Fin n → ℤ)) : Prop :=
  ∃ a b : Fin n → ℤ, (∀ i, a i ≤ b i) ∧ (∀ i j, |b i - a i| = |b j - a j|) ∧
    Q = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

/-- Definitional expansion of `Combinatorics.Grid.IsIntCube`. -/
lemma isIntCube_def {n : ℕ} (Q : Set (Fin n → ℤ)) :
    IsIntCube Q =
      (∃ a b : Fin n → ℤ, (∀ i, a i ≤ b i) ∧ (∀ i j, |b i - a i| = |b j - a j|) ∧
        Q = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) := rfl

/-- Coordinatewise interval characterization of `Combinatorics.Grid.IsIntCube`. -/
lemma isIntCube_iff {n : ℕ} {Q : Set (Fin n → ℤ)} :
    IsIntCube Q ↔
      ∃ a b : Fin n → ℤ, (∀ i, a i ≤ b i) ∧ (∀ i j, |b i - a i| = |b j - a j|) ∧
        Q = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := Iff.rfl

/-- A subset $Q \subseteq \mathbb{Z}^n$ is an integer cube if and only if it is the underlying set
of a generalized integer rectangle `Combinatorics.Grid.GenIntRect` with equal side lengths in all
coordinates. -/
theorem isIntCube_iff_exists_genIntRect {n : ℕ} {Q : Set (Fin n → ℤ)} :
    IsIntCube Q ↔
      ∃ R : GenIntRect n, (∀ i j : Fin n, R.sideLen i = R.sideLen j) ∧ Q = R.toSet := by
  constructor
  · rintro ⟨a, b, hab, hcube, rfl⟩
    refine ⟨⟨a, b, hab⟩, fun i j ↦ ?_, ?_⟩
    · let R : GenIntRect n := ⟨a, b, hab⟩
      have hij := hcube i j
      rw [abs_of_nonneg (sub_nonneg.mpr (hab i)), abs_of_nonneg (sub_nonneg.mpr (hab j)),
        ← R.natCast_sideLen i, ← R.natCast_sideLen j] at hij
      exact Nat.cast_injective hij
    · ext x
      simp [GenIntRect.mem_toSet, Pi.le_def, forall_and]
  · rintro ⟨R, hside, rfl⟩
    refine ⟨R.lower, R.upper, R.le, fun i j ↦ ?_, ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (R.le i)), abs_of_nonneg (sub_nonneg.mpr (R.le j)),
        ← R.natCast_sideLen i, ← R.natCast_sideLen j, hside i j]
    · ext x
      simp [GenIntRect.mem_toSet, Pi.le_def, forall_and]

/-- Every integer cube in $\mathbb{Z}^n$ is an integer cuboid. -/
theorem IsIntCube.isIntCuboid {n : ℕ} {Q : Set (Fin n → ℤ)} (hQ : IsIntCube Q) :
    IsIntCuboid Q := by
  rcases hQ with ⟨a, b, hab, _, rfl⟩; exact ⟨a, b, hab, rfl⟩

/-- Every singleton $\{z\} \subseteq \mathbb{Z}^n$ is an integer cube. -/
theorem isIntCube_singleton {n : ℕ} (z : Fin n → ℤ) :
    IsIntCube ({z} : Set (Fin n → ℤ)) :=
  ⟨z, z, fun _ ↦ le_rfl, fun _ _ ↦ by simp, by ext x; simp [funext_iff]⟩

/-- Every singleton $\{z\} \subseteq \mathbb{Z}^n$ is an integer cuboid. -/
theorem isIntCuboid_singleton {n : ℕ} (z : Fin n → ℤ) :
    IsIntCuboid ({z} : Set (Fin n → ℤ)) :=
  (isIntCube_singleton z).isIntCuboid

/-- Every integer cuboid in $\mathbb{Z}^n$ is finite. -/
theorem IsIntCuboid.finite {n : ℕ} {A : Set (Fin n → ℤ)} (hA : IsIntCuboid A) :
    A.Finite := by
  rcases hA with ⟨a, b, _, rfl⟩
  refine (Fintype.piFinset fun i : Fin n ↦ Finset.Icc (a i) (b i)).finite_toSet.subset ?_
  intro z hz
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  exact fun i ↦ hz i (Set.mem_univ i)

/-- Every integer cuboid in $\mathbb{Z}^n$ is nonempty. -/
theorem IsIntCuboid.nonempty {n : ℕ} {A : Set (Fin n → ℤ)} (hA : IsIntCuboid A) :
    A.Nonempty := by
  rcases hA with ⟨a, b, hab, rfl⟩; exact ⟨a, fun i _ ↦ ⟨le_rfl, hab i⟩⟩

/-- Every integer cuboid in $\mathbb{Z}^n$ has strictly positive `Set.ncard`. -/
theorem IsIntCuboid.ncard_pos {n : ℕ} {A : Set (Fin n → ℤ)} (hA : IsIntCuboid A) :
    0 < A.ncard :=
  (Set.ncard_pos hA.finite).mpr hA.nonempty

/-- Every integer cuboid $A \subseteq \mathbb{Z}^n$ equals the Cartesian product
$\prod_{i=1}^n \pi_i(A)$ of its coordinate projections. -/
theorem IsIntCuboid.eq_pi_proj {n : ℕ} {A : Set (Fin n → ℤ)} (hA : IsIntCuboid A) :
    A = Set.pi Set.univ fun i ↦ (· i) '' A := by
  rcases hA with ⟨a, b, hab, rfl⟩
  have hproj : ∀ i : Fin n,
      (· i) '' (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)) = Set.Icc (a i) (b i) := fun i ↦ by
    ext t; refine ⟨by rintro ⟨z, hz, rfl⟩; exact hz i (Set.mem_univ i), fun ht ↦ ?_⟩
    refine ⟨Function.update a i t, fun j _ ↦ ?_, by simp⟩
    by_cases hj : j = i
    · subst hj; simpa using ht
    · simp [hj, hab j]
  simp_rw [hproj]

private lemma card_Icc_cast_real {a b : ℤ} (hab : a ≤ b) :
    ((Finset.Icc a b).card : ℝ) = (b : ℝ) - a + 1 := by
  rw [Int.card_Icc]
  have hcast : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
  calc
    (((b + 1 - a).toNat : ℕ) : ℝ) = (((b + 1 - a).toNat : ℤ) : ℝ) := (Int.cast_natCast _).symm
    _ = ((b + 1 - a : ℤ) : ℝ) := by rw [hcast]
    _ = (b : ℝ) - a + 1 := by push_cast; ring

/-- Real-cast cardinality formula $|\prod_{i=1}^n [a_i, b_i]| = \prod_{i=1}^n (b_i - a_i + 1)$ for
an integer cuboid with $a_i \le b_i$. -/
theorem ncard_pi_Icc_cast {n : ℕ} {a b : Fin n → ℤ} (hab : ∀ i, a i ≤ b i) :
    ((Set.pi Set.univ fun i : Fin n ↦ Set.Icc (a i) (b i)).ncard : ℝ) =
      ∏ i : Fin n, ((b i : ℝ) - a i + 1) := by
  let F : Finset (Fin n → ℤ) := Fintype.piFinset fun i : Fin n ↦ Finset.Icc (a i) (b i)
  have hcoe : (F : Set (Fin n → ℤ)) = Set.pi Set.univ fun i : Fin n ↦ Set.Icc (a i) (b i) := by
    ext z; simp [F]
  rw [← hcoe, Set.ncard_coe_finset, Fintype.card_piFinset, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ card_Icc_cast_real (hab i)

/-- Exact counting-measure $L^1$ norm of the $i$-th discrete partial derivative of the indicator of
a cuboid $A = \prod_{j=1}^n [a_j, b_j]$ ($a_j \le b_j$):
$\|\partial_i \mathbf{1}_A\|_1 = 2 \prod_{j \ne i} (b_j - a_j + 1)$. -/
theorem lpNorm_one_latticePartial_indicator_pi_Icc {n : ℕ} (i : Fin n) {a b : Fin n → ℤ}
    (hab : ∀ j, a j ≤ b j) :
    MeasureTheory.lpNorm
      (latticePartial i ((Set.pi Set.univ fun j : Fin n ↦ Set.Icc (a j) (b j)).indicator
        (1 : (Fin n → ℤ) → ℝ)))
      1 MeasureTheory.Measure.count =
      2 * ∏ j ∈ Finset.univ.erase i, ((b j : ℝ) - a j + 1) := by
  let A : Set (Fin n → ℤ) := Set.pi Set.univ fun j : Fin n ↦ Set.Icc (a j) (b j)
  let B : Fin n → Finset ℤ := fun j ↦
    if j = i then ({a i - 1, b i} : Finset ℤ) else Finset.Icc (a j) (b j)
  let F : Finset (Fin n → ℤ) := Fintype.piFinset B
  have habs_eq : (fun z ↦ |latticePartial i (A.indicator (1 : (Fin n → ℤ) → ℝ)) z|) =
      (F : Set (Fin n → ℤ)).indicator (1 : (Fin n → ℤ) → ℝ) := by
    ext z
    have hFmem : z ∈ (F : Set (Fin n → ℤ)) ↔
        (z i = a i - 1 ∨ z i = b i) ∧ ∀ j : Fin n, j ≠ i → a j ≤ z j ∧ z j ≤ b j := by
      simp only [F, Finset.mem_coe, Fintype.mem_piFinset, B]
      refine ⟨fun hz ↦ ⟨by simpa using hz i, fun j hj ↦ by simpa [hj] using hz j⟩,
        fun ⟨hzi, hrest⟩ j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simpa using hzi
      · simpa [hj] using hrest j hj
    by_cases hrest : ∀ j : Fin n, j ≠ i → a j ≤ z j ∧ z j ≤ b j
    · have hzA : z ∈ A ↔ a i ≤ z i ∧ z i ≤ b i := by
        simp only [A, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
        exact ⟨fun h ↦ h i, fun hi j ↦ if hj : j = i then hj ▸ hi else hrest j hj⟩
      have hz1A : z + Pi.single i 1 ∈ A ↔ a i ≤ z i + 1 ∧ z i + 1 ≤ b i := by
        simp only [A, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
        refine ⟨fun h ↦ by simpa using h i, fun hi j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj; simpa using hi
        · simpa [hj] using hrest j hj
      have hai : a i ≤ b i := hab i
      by_cases h1 : z ∈ A <;> by_cases h2 : z + Pi.single i 1 ∈ A
      · have hnF : z ∉ (F : Set (Fin n → ℤ)) := fun h ↦ by
          have := hFmem.mp h; have := hzA.mp h1; have := hz1A.mp h2; omega
        simp [h1, h2, hnF]
      · have hmF : z ∈ (F : Set (Fin n → ℤ)) := hFmem.mpr ⟨by
          have := hzA.mp h1; have := mt hz1A.mpr h2; omega, hrest⟩
        simp [h1, h2, hmF]
      · have hmF : z ∈ (F : Set (Fin n → ℤ)) := hFmem.mpr ⟨by
          have := mt hzA.mpr h1; have := hz1A.mp h2; omega, hrest⟩
        simp [h1, h2, hmF]
      · have hnF : z ∉ (F : Set (Fin n → ℤ)) := fun h ↦ by
          have := (hFmem.mp h).1; have := mt hzA.mpr h1; have := mt hz1A.mpr h2; omega
        simp [h1, h2, hnF]
    · have hnotF : z ∉ (F : Set (Fin n → ℤ)) := fun h ↦ hrest (hFmem.mp h).2
      have hz_not : z ∉ A := fun h ↦ hrest fun j _ ↦ h j (Set.mem_univ j)
      have hz1_not : z + Pi.single i 1 ∉ A := fun h ↦
        hrest fun j hji ↦ by simpa [hji] using h j (Set.mem_univ j)
      simp [hnotF, hz_not, hz1_not]
  have hAfin : A.Finite := IsIntCuboid.finite ⟨a, b, hab, rfl⟩
  have haesm : MeasureTheory.AEStronglyMeasurable
      (latticePartial i (A.indicator (1 : (Fin n → ℤ) → ℝ))) MeasureTheory.Measure.count := by
    refine (memLp_count_of_support_finite (p := 1) ?_).aestronglyMeasurable
    refine support_latticePartial_finite i (hAfin.subset fun x hx ↦ ?_)
    by_contra hxA; exact hx (Set.indicator_of_notMem hxA _)
  rw [← MeasureTheory.lpNorm_fun_abs haesm 1, habs_eq,
    lpNorm_one_indicator_one_count F.finite_toSet, Set.ncard_coe_finset,
    show F.card = ∏ j : Fin n, (B j).card from Fintype.card_piFinset B,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (B j).card) (Finset.mem_univ i), Nat.cast_mul,
    Nat.cast_prod]
  have hBi : ((B i).card : ℝ) = 2 := by
    have hne : a i - 1 ≠ b i := by have := hab i; omega
    simp [B, Finset.card_pair hne]
  rw [hBi]; congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp only [B, Finset.ne_of_mem_erase hj, ↓reduceIte]
  exact card_Icc_cast_real (hab j)

/-- Product identity $\prod_{i=1}^n \|\partial_i \mathbf{1}_A\|_1 = 2^n |A|^{n-1}$ for any integer
cuboid $A \subseteq \mathbb{Z}^n$ in dimension $n \ge 1$. -/
theorem prod_lpNorm_one_latticePartial_indicator_isIntCuboid {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin n → ℤ)} (hA : IsIntCuboid A) :
    ∏ i : Fin n,
      MeasureTheory.lpNorm (latticePartial i (A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
        MeasureTheory.Measure.count =
      (2 : ℝ) ^ n * (A.ncard : ℝ) ^ (n - 1) := by
  have hpos : (0 : ℝ) < A.ncard := Nat.cast_pos.mpr hA.ncard_pos
  have hpow : ∀ x : ℝ, x ^ n = x * x ^ (n - 1) := fun x ↦ by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rcases hA with ⟨a, b, hab, rfl⟩
  let L : Fin n → ℝ := fun j ↦ (b j : ℝ) - a j + 1
  have hcard := ncard_pi_Icc_cast hab
  simp_rw [lpNorm_one_latticePartial_indicator_pi_Icc _ hab]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  apply mul_left_cancel₀ hpos.ne'
  calc
    ((Set.pi Set.univ fun j : Fin n ↦ Set.Icc (a j) (b j)).ncard : ℝ) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, L j
      = (∏ i : Fin n, L i) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, L j := by rw [hcard]
    _ = ∏ i : Fin n, (L i * ∏ j ∈ Finset.univ.erase i, L j) := Finset.prod_mul_distrib.symm
    _ = ∏ _i : Fin n, ((Set.pi Set.univ fun j : Fin n ↦ Set.Icc (a j) (b j)).ncard : ℝ) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [Finset.mul_prod_erase Finset.univ L (Finset.mem_univ i), hcard]
    _ = ((Set.pi Set.univ fun j : Fin n ↦ Set.Icc (a j) (b j)).ncard : ℝ) ^ n := by simp
    _ = ((Set.pi Set.univ fun j : Fin n ↦ Set.Icc (a j) (b j)).ncard : ℝ) *
          ((Set.pi Set.univ fun j : Fin n ↦ Set.Icc (a j) (b j)).ncard : ℝ) ^ (n - 1) := hpow _

/-- An integer cuboid $A \subseteq \mathbb{Z}^n$ is an integer cube if and only if all $n$
directional partial-derivative $L^1$ norms $\|\partial_i \mathbf{1}_A\|_1$ are equal. -/
theorem IsIntCuboid.isIntCube_iff_lpNorm_eq {n : ℕ} {A : Set (Fin n → ℤ)} (hA : IsIntCuboid A) :
    IsIntCube A ↔
      ∀ i j : Fin n,
        MeasureTheory.lpNorm (latticePartial i (A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
          MeasureTheory.Measure.count =
        MeasureTheory.lpNorm (latticePartial j (A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
          MeasureTheory.Measure.count := by
  constructor
  · rintro ⟨a, b, hab, hcube, rfl⟩ i j
    have hconst : ∀ k : Fin n, (b k : ℝ) - a k + 1 = (b i : ℝ) - a i + 1 := fun k ↦ by
      have hki := hcube k i
      rw [abs_of_nonneg (sub_nonneg.mpr (hab k)), abs_of_nonneg (sub_nonneg.mpr (hab i))] at hki
      have hki_real : ((b k - a k : ℤ) : ℝ) = ((b i - a i : ℤ) : ℝ) := by exact_mod_cast hki
      push_cast at hki_real; linarith
    rw [lpNorm_one_latticePartial_indicator_pi_Icc i hab,
      lpNorm_one_latticePartial_indicator_pi_Icc j hab]
    congr 1; simp_rw [hconst]
    rw [Finset.prod_const, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_erase_of_mem (Finset.mem_univ j)]
  · intro heq
    rcases hA with ⟨a, b, hab, rfl⟩
    refine ⟨a, b, hab, fun i j ↦ ?_, rfl⟩
    let L : Fin n → ℝ := fun k ↦ (b k : ℝ) - a k + 1
    have hL_pos : ∀ k : Fin n, 0 < L k := fun k ↦ by
      dsimp [L]; have hk : (a k : ℝ) ≤ b k := by exact_mod_cast hab k
      linarith
    have hij := heq i j
    rw [lpNorm_one_latticePartial_indicator_pi_Icc i hab,
      lpNorm_one_latticePartial_indicator_pi_Icc j hab] at hij
    have hLi : L i * (2 * ∏ k ∈ Finset.univ.erase i, L k) = 2 * ∏ k : Fin n, L k := by
      rw [← mul_left_comm, Finset.mul_prod_erase Finset.univ L (Finset.mem_univ i)]
    have hLj : L j * (2 * ∏ k ∈ Finset.univ.erase j, L k) = 2 * ∏ k : Fin n, L k := by
      rw [← mul_left_comm, Finset.mul_prod_erase Finset.univ L (Finset.mem_univ j)]
    have hpos_j : 0 < 2 * ∏ k ∈ Finset.univ.erase j, L k :=
      mul_pos zero_lt_two (Finset.prod_pos fun k _ ↦ hL_pos k)
    have hLeq : L i = L j := mul_right_cancel₀ hpos_j.ne' <| by
      calc
        L i * (2 * ∏ k ∈ Finset.univ.erase j, L k)
          = L i * (2 * ∏ k ∈ Finset.univ.erase i, L k) := by dsimp [L]; rw [hij]
        _ = 2 * ∏ k : Fin n, L k := hLi
        _ = L j * (2 * ∏ k ∈ Finset.univ.erase j, L k) := hLj.symm
    have hba : (b i : ℝ) - a i = (b j : ℝ) - a j := by dsimp [L] at hLeq; linarith
    have hba_int : b i - a i = b j - a j := by exact_mod_cast hba
    rw [hba_int]

/-- A subset $A \subseteq \mathbb{Z}^n$ is an integer cube if and only if $A$ is an integer cuboid
and $\|\partial_i \mathbf{1}_A\|_1 = \|\partial_j \mathbf{1}_A\|_1$ for all $i, j$. -/
theorem isIntCube_iff_isIntCuboid_and_lpNorm_eq {n : ℕ} {A : Set (Fin n → ℤ)} :
    IsIntCube A ↔
      IsIntCuboid A ∧
        ∀ i j : Fin n,
          MeasureTheory.lpNorm (latticePartial i (A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
            MeasureTheory.Measure.count =
          MeasureTheory.lpNorm (latticePartial j (A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
            MeasureTheory.Measure.count :=
  ⟨fun h ↦ ⟨h.isIntCuboid, (h.isIntCuboid.isIntCube_iff_lpNorm_eq).mp h⟩,
    fun ⟨hA, heq⟩ ↦ (hA.isIntCube_iff_lpNorm_eq).mpr heq⟩

end LatticePartialAndCuboids

end Combinatorics.Grid
