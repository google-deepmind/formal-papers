module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers

import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Analysis.Convex.Measure
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Multi-Point Blichfeldt Principles and Van der Corput's Convex Body Theorem

This module develops orbit hit sets, orbit multiplicities, Blichfeldt's exact integral multiplicity
identity, the multi-point Blichfeldt pigeonhole principle, the Freiman–Cauchy–Davenport difference
bound and antipodal-free subset decomposition in linearly ordered additive commutative groups and
arbitrary real vector spaces, Van der Corput's convex body theorem (in both strict-inequality and
compact non-strict forms), the integer-lattice specialization on `η → ℝ`, and the planar open
rectangle sharpness witness on `Fin 2 → ℝ`.

## Main declarations

- `MeasureTheory.orbitHitSet`, `MeasureTheory.orbitMultiplicity`: the set `{g : L | g +ᵥ z ∈ s}`
  of group elements translating `z` into `s`, and its extended cardinality in `ℕ∞`.
- `MeasureTheory.orbitHitSetVAddEquiv`, `MeasureTheory.orbitMultiplicity_vadd`,
  `MeasureTheory.subset_orbitHitSet_iff_mem_iInter`: right-translation bijection on orbit hit sets,
  `L`-invariance of orbit multiplicity, and translate-intersection duality.
- `MeasureTheory.tsum_indicator_one_vadd_eq_orbitMultiplicity`,
  `MeasureTheory.IsAddFundamentalDomain.setLIntegral_tsum_indicator_one_vadd`,
  `MeasureTheory.IsAddFundamentalDomain.setLIntegral_orbitMultiplicity`: Blichfeldt's pointwise
  and integral multiplicity identities over an additive fundamental domain.
- `MeasureTheory.exists_mem_lt_orbitMultiplicity`,
  `MeasureTheory.exists_finset_card_eq_nonempty_biInter_vadd`,
  `MeasureTheory.exists_finset_card_eq_sub_mem_sub`,
  `MeasureTheory.exists_finset_card_eq_zero_notMem_mem_sub`: multi-point Blichfeldt pigeonhole
  principles in coset-multiplicity, translate-intersection, and difference-set forms.
- `Finset.exists_finset_pos_sub_and_disjoint_neg_of_card_eq`,
  `Finset.two_mul_card_sub_one_le_card_sub_of_linearOrder`,
  `Finset.exists_finset_antipodalFree_sub_of_card_eq_real`,
  `Finset.exists_finset_two_mul_add_one_sub_of_card_eq_real`,
  `Finset.two_mul_card_sub_one_le_card_sub_real`: Freiman–Cauchy–Davenport difference-set lower
  bounds and antipodal-free decompositions in linearly ordered additive commutative groups and
  arbitrary real vector spaces.
- `MeasureTheory.exists_finset_antipodalFree_mem_lattice_of_measure_mul_two_pow_lt_measure`,
  `MeasureTheory.exists_finset_two_mul_add_one_mem_lattice_of_measure_mul_two_pow_lt_measure`,
  `MeasureTheory.two_mul_add_one_le_encard_inter_lattice_of_measure_mul_two_pow_lt_measure`,
  `MeasureTheory.exists_finset_antipodalFree_mem_lattice_of_measure_mul_two_pow_le_measure`:
  Van der Corput's convex body theorem in strict-inequality and compact non-strict forms.
- `MeasureTheory.exists_finset_antipodalFree_int_vec_mem_of_mul_two_pow_le_volume`,
  `MeasureTheory.planarOpenRect`, `MeasureTheory.volume_planarOpenRect`,
  `MeasureTheory.finite_and_ncard_int_vec_mem_planarOpenRect`: integer-lattice Van der Corput
  specialization on `η → ℝ` and the planar open rectangle sharpness witness on `Fin 2 → ℝ`.

## References

* Afonso S. Bandeira, Antoine Maillard, Nikita Zhivotovskiy, *A remark on Kashin's discrepancy
  argument and partial coloring in the Koml\'{o}s conjecture*, arXiv:2206.08734 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open ENNReal Filter Finset Function Module MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### Orbit Hit Sets and Orbit Multiplicities -/

namespace MeasureTheory

section OrbitHitSetVAdd

variable (L : Type*) {E : Type*} [VAdd L E]

/-- For a type `L` acting additively on `E`, a subset `s : Set E`, and a point `z : E`, the
*orbit hit set* `orbitHitSet L s z` is `{g : L | g +ᵥ z ∈ s}`. -/
def orbitHitSet (s : Set E) (z : E) : Set L :=
  {g : L | g +ᵥ z ∈ s}

/-- Definitional unfolding of `MeasureTheory.orbitHitSet`. -/
lemma orbitHitSet_def (s : Set E) (z : E) :
    orbitHitSet L s z = {g : L | g +ᵥ z ∈ s} :=
  rfl

variable {L} in
/-- Membership in `MeasureTheory.orbitHitSet L s z` unfolds to `g +ᵥ z ∈ s`. -/
@[simp, grind =]
lemma mem_orbitHitSet_iff {s : Set E} {z : E} {g : L} :
    g ∈ orbitHitSet L s z ↔ g +ᵥ z ∈ s :=
  Iff.rfl

/-- The orbit hit set of the empty set is empty. -/
@[simp]
lemma orbitHitSet_empty (z : E) : orbitHitSet L (∅ : Set E) z = ∅ :=
  rfl

/-- The orbit hit set of `Set.univ` is `Set.univ`. -/
@[simp]
lemma orbitHitSet_univ (z : E) : orbitHitSet L (Set.univ : Set E) z = Set.univ :=
  rfl

variable {L} in
/-- Monotonicity of `orbitHitSet` in the target set `s`. -/
@[gcongr]
lemma orbitHitSet_mono {s s' : Set E} (h : s ⊆ s') (z : E) :
    orbitHitSet L s z ⊆ orbitHitSet L s' z :=
  fun _ hg ↦ h hg

/-- `MeasureTheory.orbitHitSet` commutes with binary unions. -/
@[simp]
lemma orbitHitSet_union (s s' : Set E) (z : E) :
    orbitHitSet L (s ∪ s') z = orbitHitSet L s z ∪ orbitHitSet L s' z :=
  rfl

/-- `MeasureTheory.orbitHitSet` commutes with binary intersections. -/
@[simp]
lemma orbitHitSet_inter (s s' : Set E) (z : E) :
    orbitHitSet L (s ∩ s') z = orbitHitSet L s z ∩ orbitHitSet L s' z :=
  rfl

/-- `MeasureTheory.orbitHitSet` commutes with set complements. -/
@[simp]
lemma orbitHitSet_compl (s : Set E) (z : E) :
    orbitHitSet L sᶜ z = (orbitHitSet L s z)ᶜ :=
  rfl

/-- For a type `L` acting additively on `E`, the *orbit multiplicity* `orbitMultiplicity L s z` is
the extended cardinality `(orbitHitSet L s z).encard` in `ℕ∞`. -/
noncomputable def orbitMultiplicity (s : Set E) (z : E) : ℕ∞ :=
  (orbitHitSet L s z).encard

/-- Definitional unfolding of `MeasureTheory.orbitMultiplicity`. -/
lemma orbitMultiplicity_def (s : Set E) (z : E) :
    orbitMultiplicity L s z = (orbitHitSet L s z).encard :=
  rfl

/-- The orbit multiplicity of the empty set is `0`. -/
@[simp]
lemma orbitMultiplicity_empty (z : E) : orbitMultiplicity L (∅ : Set E) z = 0 := by
  simp [orbitMultiplicity_def]

/-- The orbit multiplicity of `Set.univ` equals `ENat.card L`. -/
@[simp]
lemma orbitMultiplicity_univ (z : E) :
    orbitMultiplicity L (Set.univ : Set E) z = ENat.card L := by
  simp [orbitMultiplicity_def]

variable {L} in
/-- The orbit multiplicity `orbitMultiplicity L s z` vanishes if and only if no translate
`g +ᵥ z` (`g : L`) belongs to `s`. -/
@[simp]
lemma orbitMultiplicity_eq_zero_iff {s : Set E} {z : E} :
    orbitMultiplicity L s z = 0 ↔ ∀ g : L, g +ᵥ z ∉ s := by
  simp [orbitMultiplicity_def, Set.eq_empty_iff_forall_notMem]

variable {L} in
/-- The orbit multiplicity `orbitMultiplicity L s z` is strictly positive if and only if some
translate `g +ᵥ z` (`g : L`) belongs to `s`. -/
@[simp]
lemma orbitMultiplicity_pos_iff {s : Set E} {z : E} :
    0 < orbitMultiplicity L s z ↔ ∃ g : L, g +ᵥ z ∈ s := by
  simp [orbitMultiplicity_def, Set.Nonempty]

variable {L} in
/-- Monotonicity of `orbitMultiplicity` in the target set `s`. -/
@[gcongr]
lemma orbitMultiplicity_mono {s s' : Set E} (h : s ⊆ s') (z : E) :
    orbitMultiplicity L s z ≤ orbitMultiplicity L s' z :=
  Set.encard_le_encard (orbitHitSet_mono h z)

end OrbitHitSetVAdd

section OrbitHitSetAddAction

variable {L E : Type*} [AddGroup L] [AddAction L E]

/-- Translating the target set `s` by `h : L` shifts membership in `orbitHitSet` on the left by
`-h`. -/
lemma mem_orbitHitSet_vadd_set_iff {s : Set E} {z : E} {h g : L} :
    g ∈ orbitHitSet L (h +ᵥ s) z ↔ -h + g ∈ orbitHitSet L s z := by
  rw [mem_orbitHitSet_iff, mem_orbitHitSet_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_vadd]

/-- Translating the basepoint `z` by `h : L` shifts membership in `orbitHitSet` on the right by
`h`. -/
lemma mem_orbitHitSet_vadd_iff {s : Set E} {z : E} {h g : L} :
    g ∈ orbitHitSet L s (h +ᵥ z) ↔ g + h ∈ orbitHitSet L s z := by
  rw [mem_orbitHitSet_iff, mem_orbitHitSet_iff, vadd_vadd]

variable (L) in
/-- Right translation `g ↦ g + h` restricts to an explicit bijection from `orbitHitSet L s (h +ᵥ z)`
onto `orbitHitSet L s z` with inverse `u ↦ u - h`. -/
def orbitHitSetVAddEquiv (s : Set E) (h : L) (z : E) :
    orbitHitSet L s (h +ᵥ z) ≃ orbitHitSet L s z where
  toFun g := ⟨g.val + h, mem_orbitHitSet_vadd_iff.mp g.property⟩
  invFun u := ⟨u.val - h, mem_orbitHitSet_vadd_iff.mpr (by simp [sub_add_cancel, u.property])⟩
  left_inv g := Subtype.ext (add_sub_cancel_right g.val h)
  right_inv u := Subtype.ext (sub_add_cancel u.val h)

/-- Forward evaluation of `MeasureTheory.orbitHitSetVAddEquiv`: it acts on underlying group
elements by right translation `g ↦ g + h`. -/
@[simp]
lemma orbitHitSetVAddEquiv_apply {s : Set E} {h : L} {z : E}
    (g : orbitHitSet L s (h +ᵥ z)) :
    (orbitHitSetVAddEquiv L s h z g : L) = (g : L) + h :=
  rfl

/-- Inverse evaluation of `MeasureTheory.orbitHitSetVAddEquiv`: its inverse acts on underlying
group elements by right subtraction `u ↦ u - h`. -/
@[simp]
lemma orbitHitSetVAddEquiv_symm_apply {s : Set E} {h : L} {z : E}
    (u : orbitHitSet L s z) :
    ((orbitHitSetVAddEquiv L s h z).symm u : L) = (u : L) - h :=
  rfl

variable (L) in
/-- `L`-invariance of orbit multiplicity: translating the basepoint `z` by any `h : L` preserves
`orbitMultiplicity L s z`. -/
@[simp]
lemma orbitMultiplicity_vadd (s : Set E) (h : L) (z : E) :
    orbitMultiplicity L s (h +ᵥ z) = orbitMultiplicity L s z := by
  rw [orbitMultiplicity_def, orbitMultiplicity_def]
  exact Set.encard_congr (orbitHitSetVAddEquiv L s h z)

/-- Translate-membership duality: `g` belongs to `orbitHitSet L s z` if and only if `z` belongs to
the inverse translate `(-g) +ᵥ s`. -/
lemma mem_orbitHitSet_iff_mem_neg_vadd {s : Set E} {z : E} {g : L} :
    g ∈ orbitHitSet L s z ↔ z ∈ (-g) +ᵥ s := by
  rw [mem_orbitHitSet_iff, mem_vadd_set_iff_neg_vadd_mem, neg_neg]

/-- Translate-intersection duality: a subset `t ⊆ L` is contained in `orbitHitSet L s z` if and
only if `z` belongs to the common intersection `⋂ g ∈ t, (-g) +ᵥ s`. -/
lemma subset_orbitHitSet_iff_mem_iInter {s : Set E} {z : E} {t : Set L} :
    t ⊆ orbitHitSet L s z ↔ z ∈ ⋂ g ∈ t, (-g) +ᵥ s := by
  simp_rw [Set.subset_def, Set.mem_iInter, mem_orbitHitSet_iff_mem_neg_vadd]

end OrbitHitSetAddAction

/-- Non-tautology witness on the nontrivial carrier `ℤ` acting on itself by translation:
`orbitMultiplicity ℤ (Set.Ico (0 : ℤ) 2) 0 = 2` whereas `orbitMultiplicity ℤ ∅ (0 : ℤ) = 0`. -/
theorem orbitMultiplicity_int_Ico_zero_two :
    orbitMultiplicity ℤ (Set.Ico (0 : ℤ) 2) (0 : ℤ) = 2 := by
  have hset : orbitHitSet ℤ (Set.Ico (0 : ℤ) 2) (0 : ℤ) = ({0, 1} : Set ℤ) := by
    ext g
    simp only [mem_orbitHitSet_iff, vadd_eq_add, add_zero, Set.mem_Ico, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  rw [orbitMultiplicity_def, hset, Set.encard_pair (by decide)]


/-! ### Blichfeldt's Exact Integral Multiplicity Identity -/

section BlichfeldtIntegral

variable (L : Type*) {E : Type*} [AddGroup L] [AddAction L E]

/-- Pointwise counting identity in `ℝ≥0∞`: summing the `[0, ∞]`-valued indicator of `s` along the
orbit `g ↦ g +ᵥ z` yields `orbitMultiplicity L s z`. -/
theorem tsum_indicator_one_vadd_eq_orbitMultiplicity (s : Set E) (z : E) :
    ∑' g : L, s.indicator (1 : E → ℝ≥0∞) (g +ᵥ z) = (orbitMultiplicity L s z : ℝ≥0∞) := by
  rw [orbitMultiplicity_def, ← ENNReal.tsum_indicator_one (orbitHitSet L s z)]
  refine tsum_congr fun g ↦ ?_
  by_cases hg : g +ᵥ z ∈ s <;> simp [hg]

end BlichfeldtIntegral

section FundamentalDomainMultiplicity

variable {E L : Type*} [MeasurableSpace E] {μ : Measure E} {F s : Set E}
variable [AddGroup L] [Countable L] [AddAction L E]
variable [MeasurableSpace L] [MeasurableVAdd L E] [VAddInvariantMeasure L E μ]

/-- **Blichfeldt's Exact Integral Multiplicity Identity (Indicator Series Form)**.
Integrating the orbit sum `∑' g : L, s.indicator 1 (g +ᵥ z)` over an additive fundamental domain
`F` for a countable measure-preserving additive group action equals `μ s`. -/
theorem IsAddFundamentalDomain.setLIntegral_tsum_indicator_one_vadd
    (fund : IsAddFundamentalDomain L F μ) (hs : NullMeasurableSet s μ) :
    ∫⁻ z in F, (∑' g : L, s.indicator (1 : E → ℝ≥0∞) (g +ᵥ z)) ∂μ = μ s := by
  have hae : ∀ g : L,
      AEMeasurable (fun z ↦ s.indicator (1 : E → ℝ≥0∞) (g +ᵥ z)) (μ.restrict F) := by
    intro g
    have hqmp : QuasiMeasurePreserving (g +ᵥ · : E → E) (μ.restrict F) μ :=
      (measurePreserving_vadd g μ).quasiMeasurePreserving.mono_left
        Measure.restrict_le_self.absolutelyContinuous
    exact aemeasurable_const.indicator₀ (hs.preimage hqmp)
  rw [lintegral_tsum hae, ← fund.lintegral_eq_tsum'' (s.indicator (1 : E → ℝ≥0∞)),
    lintegral_indicator₀ hs, Pi.one_def, setLIntegral_one]

/-- **Blichfeldt's Exact Integral Multiplicity Identity (Orbit Multiplicity Form)**.
Integrating `(orbitMultiplicity L s z : ℝ≥0∞)` over an additive fundamental domain `F` for a
countable measure-preserving additive group action equals `μ s`. -/
theorem IsAddFundamentalDomain.setLIntegral_orbitMultiplicity
    (fund : IsAddFundamentalDomain L F μ) (hs : NullMeasurableSet s μ) :
    ∫⁻ z in F, (orbitMultiplicity L s z : ℝ≥0∞) ∂μ = μ s := by
  simp_rw [← tsum_indicator_one_vadd_eq_orbitMultiplicity L s]
  exact fund.setLIntegral_tsum_indicator_one_vadd hs

/-! ### Multi-Point Blichfeldt Pigeonhole Principles -/

/-- **Multi-Point Blichfeldt Principle (Coset Multiplicity Form)**.
If `μ F * k < μ s` in `ℝ≥0∞` for `k : ℕ`, then some point `z ∈ F` has orbit multiplicity strictly
greater than `k` (handling `μ F = 0` and `μ F = ∞` without extra finiteness assumptions). -/
theorem exists_mem_lt_orbitMultiplicity
    (fund : IsAddFundamentalDomain L F μ) (hs : NullMeasurableSet s μ) {k : ℕ}
    (h : μ F * k < μ s) :
    ∃ z ∈ F, (k : ℕ∞) < orbitMultiplicity L s z := by
  by_contra! hle
  have hint : ∫⁻ z in F, (orbitMultiplicity L s z : ℝ≥0∞) ∂μ ≤ μ F * k := by
    calc
      ∫⁻ z in F, (orbitMultiplicity L s z : ℝ≥0∞) ∂μ
        ≤ ∫⁻ _ in F, (k : ℝ≥0∞) ∂μ := by
          refine setLIntegral_mono_ae aemeasurable_const (ae_of_all μ fun z hz ↦ ?_)
          exact_mod_cast hle z hz
      _ = μ F * k := by
          rw [setLIntegral_const, mul_comm]
  rw [fund.setLIntegral_orbitMultiplicity hs] at hint
  exact h.not_ge hint

/-- **Multi-Point Blichfeldt Principle (Translate Intersection Form)**.
If `μ F * k < μ s` in `ℝ≥0∞` for `k : ℕ`, then there exists a finite subset `T : Finset L` of
cardinality `k + 1` whose translates `g +ᵥ s` (`g ∈ T`) have nonempty common intersection. -/
theorem exists_finset_card_eq_nonempty_biInter_vadd
    (fund : IsAddFundamentalDomain L F μ) (hs : NullMeasurableSet s μ) {k : ℕ}
    (h : μ F * k < μ s) :
    ∃ T : Finset L, T.card = k + 1 ∧ (⋂ g ∈ T, g +ᵥ s).Nonempty := by
  classical
  obtain ⟨z, -, hz⟩ := exists_mem_lt_orbitMultiplicity fund hs h
  have hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ (orbitHitSet L s z).encard :=
    Order.add_one_le_of_lt hz
  obtain ⟨t₀, ht₀_sub, ht₀_card⟩ := Set.exists_subset_encard_eq hk1
  have ht₀_fin : t₀.Finite := Set.finite_of_encard_eq_coe ht₀_card
  let T₀ : Finset L := ht₀_fin.toFinset
  have hT₀_card : T₀.card = k + 1 := by
    have hcoe : (T₀.card : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, ht₀_card]
    exact Nat.cast_injective hcoe
  refine ⟨T₀.image Neg.neg, ?_, z, ?_⟩
  · rw [Finset.card_image_of_injective _ neg_injective, hT₀_card]
  · rw [Set.mem_iInter₂]
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
    exact mem_orbitHitSet_iff_mem_neg_vadd.mp (ht₀_sub (ht₀_fin.mem_toFinset.mp hu))

end FundamentalDomainMultiplicity

section SubgroupDifferenceSet

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] {μ : Measure E} {F s : Set E}
variable {L : AddSubgroup E} [Countable L]
variable [MeasurableAdd E] [VAddInvariantMeasure L E μ]

/-- **Multi-Point Blichfeldt Principle (Subgroup Difference-Set Form)**.
For a countable additive subgroup `L : AddSubgroup E` acting by translation, `μ F * k < μ s`
produces a `(k + 1)`-element finite subset `A : Finset L` with all pairwise differences in
`s - s`. -/
theorem exists_finset_card_eq_sub_mem_sub
    (fund : IsAddFundamentalDomain L F μ) (hs : NullMeasurableSet s μ) {k : ℕ}
    (h : μ F * k < μ s) :
    ∃ A : Finset L, A.card = k + 1 ∧ ∀ a ∈ A, ∀ b ∈ A, ((a - b : L) : E) ∈ s - s := by
  let _ : MeasurableSpace L := ⊤
  have hmv : MeasurableVAdd L E :=
    { measurable_const_vadd := fun g ↦ measurable_const_add (g : E)
      measurable_vadd_const := fun x ↦ measurable_of_countable (· +ᵥ x) }
  obtain ⟨A, hA_card, ⟨z, hz⟩⟩ := exists_finset_card_eq_nonempty_biInter_vadd fund hs h
  refine ⟨A, hA_card, fun a ha b hb ↦ ?_⟩
  rcases (Set.mem_iInter₂.mp hz) a ha with ⟨sa, hsa, hza_eq⟩
  rcases (Set.mem_iInter₂.mp hz) b hb with ⟨sb, hsb, hzb_eq⟩
  refine ⟨sb, hsb, sa, hsa, ?_⟩
  simp only [AddSubgroup.vadd_def, vadd_eq_add] at hza_eq hzb_eq
  rw [AddSubgroup.coe_sub, sub_eq_sub_iff_add_eq_add, add_comm sb (b : E), hzb_eq, hza_eq]

/-- **Multi-Point Blichfeldt Principle (Distinct Nonzero Lattice Differences)**.
Under `μ F * k < μ s`, the difference set `s - s` contains at least `k` pairwise distinct nonzero
elements of the countable subgroup `L`. -/
theorem exists_finset_card_eq_zero_notMem_mem_sub
    (fund : IsAddFundamentalDomain L F μ) (hs : NullMeasurableSet s μ) {k : ℕ}
    (h : μ F * k < μ s) :
    ∃ U : Finset L, U.card = k ∧ (0 : L) ∉ U ∧ ∀ u ∈ U, (u : E) ∈ s - s := by
  classical
  obtain ⟨A, hA_card, hA_sub⟩ := exists_finset_card_eq_sub_mem_sub fund hs h
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  refine ⟨(A.erase a₀).image (fun a ↦ a - a₀), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ sub_left_injective, Finset.card_erase_of_mem ha₀, hA_card]
    omega
  · intro h0
    rcases Finset.mem_image.mp h0 with ⟨a, ha, ha0⟩
    exact (Finset.mem_erase.mp ha).1 (sub_eq_zero.mp ha0)
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    exact hA_sub a (Finset.mem_of_mem_erase ha) a₀ ha₀

end SubgroupDifferenceSet

end MeasureTheory

/-! ### Freiman–Cauchy–Davenport Bounds for Torsion-Free Difference Sets -/

private lemma exists_finset_two_mul_add_one_of_antipodalFree_pred
    {α : Type*} [AddCommGroup α] {P : Finset α} {k : ℕ} {Φ : α → Prop}
    (h0 : Φ 0) (hneg : ∀ x, Φ x → Φ (-x)) (hP_card : P.card = k) (hP_zero : (0 : α) ∉ P)
    (hP_disj : Disjoint (P : Set α) (-(P : Set α))) (hP_pred : ∀ u ∈ P, Φ u) :
    ∃ Q : Finset α, Q.card = 2 * k + 1 ∧ ∀ u ∈ Q, Φ u := by
  classical
  let negP : Finset α := P.image Neg.neg
  have hdisj : Disjoint P negP := Finset.disjoint_coe.mp <| hP_disj.mono_right fun x hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, hy, rfl⟩
    exact Set.neg_mem_neg.mpr (Finset.mem_coe.mpr hy)
  have h0_not : (0 : α) ∉ P ∪ negP := by
    rw [Finset.mem_union, not_or]
    refine ⟨hP_zero, fun hmem ↦ ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hy0⟩
    exact hP_zero (neg_eq_zero.mp hy0 ▸ hy)
  refine ⟨insert 0 (P ∪ negP), ?_, fun u hu ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ neg_injective, hP_card]
    omega
  · rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact h0
    · rcases Finset.mem_union.mp hu' with huP | huNeg
      · exact hP_pred u huP
      · rcases Finset.mem_image.mp huNeg with ⟨y, hy, rfl⟩
        exact hneg y (hP_pred y hy)

namespace Finset

section LinearOrderedGroup

private lemma exists_finset_pos_image_sub_of_injective_addMonoidHom
    {E G : Type*} [AddCommGroup E] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (Φ : E →+ G) (hΦ : Function.Injective Φ) {A : Finset E} {k : ℕ} (hA : A.card = k + 1) :
    ∃ P : Finset E, P.card = k ∧ (0 : E) ∉ P ∧ Disjoint (P : Set E) (-(P : Set E)) ∧
      ∀ u ∈ P, 0 < Φ u ∧ ∃ a ∈ A, ∃ b ∈ A, u = a - b := by
  classical
  have hne : (A.image Φ).Nonempty := Finset.image_nonempty.mpr (Finset.card_pos.mp (by omega))
  obtain ⟨a₀, ha₀, ha₀_min⟩ := Finset.mem_image.mp ((A.image Φ).min'_mem hne)
  let P : Finset E := (A.erase a₀).image (fun a ↦ a - a₀)
  have hP_mem : ∀ u ∈ P, 0 < Φ u ∧ ∃ a ∈ A, ∃ b ∈ A, u = a - b := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    obtain ⟨hane, haA⟩ := Finset.mem_erase.mp ha
    refine ⟨?_, a, haA, a₀, ha₀, rfl⟩
    rw [map_sub, sub_pos, ha₀_min]
    exact lt_of_le_of_ne ((A.image Φ).min'_le (Φ a) (Finset.mem_image_of_mem Φ haA))
      (fun h ↦ hane (hΦ (ha₀_min.trans h).symm))
  refine ⟨P, ?_, ?_, ?_, hP_mem⟩
  · change ((A.erase a₀).image (fun a ↦ a - a₀)).card = k
    rw [Finset.card_image_of_injective _ sub_left_injective, Finset.card_erase_of_mem ha₀, hA]
    omega
  · intro h0
    have hpos := (hP_mem 0 h0).1
    simp at hpos
  · rw [Set.disjoint_left]
    intro u hu hnu
    have h1 : 0 < Φ u := (hP_mem u (Finset.mem_coe.mp hu)).1
    have h2 : 0 < Φ (-u) := (hP_mem (-u) (Finset.mem_coe.mp (Set.mem_neg.mp hnu))).1
    rw [map_neg, neg_pos] at h2
    exact lt_asymm h1 h2

private lemma exists_finset_two_mul_add_one_of_antipodalFree
    {E : Type*} [AddCommGroup E] {A P : Finset E} {k : ℕ}
    (hA_ne : A.Nonempty) (hP_card : P.card = k) (hP_zero : (0 : E) ∉ P)
    (hP_disj : Disjoint (P : Set E) (-(P : Set E)))
    (hP_sub : ∀ u ∈ P, ∃ a ∈ A, ∃ b ∈ A, u = a - b) :
    ∃ Q : Finset E, Q.card = 2 * k + 1 ∧ ∀ u ∈ Q, ∃ a ∈ A, ∃ b ∈ A, u = a - b := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  exact exists_finset_two_mul_add_one_of_antipodalFree_pred ⟨a₀, ha₀, a₀, ha₀, (sub_self a₀).symm⟩
    (fun _ ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, h ▸ neg_sub a b⟩) hP_card hP_zero hP_disj hP_sub

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- In any linearly ordered additive commutative group `G`, a finite subset `A : Finset G` of
cardinality `k + 1` admits a `k`-element subset `P` of strictly positive differences in `A - A`
disjoint from `-P`. -/
theorem exists_finset_pos_sub_and_disjoint_neg_of_card_eq
    {A : Finset G} {k : ℕ} (hA : A.card = k + 1) :
    ∃ P : Finset G, P.card = k ∧
      (∀ u ∈ P, 0 < u ∧ ∃ a ∈ A, ∃ b ∈ A, u = a - b) ∧
      Disjoint (P : Set G) (-(P : Set G)) := by
  obtain ⟨P, hP_card, -, hP_disj, hP_mem⟩ :=
    exists_finset_pos_image_sub_of_injective_addMonoidHom (AddMonoidHom.id G) injective_id hA
  exact ⟨P, hP_card, hP_mem, hP_disj⟩

/-- **Freiman–Cauchy–Davenport Difference Bound in Linearly Ordered Additive Commutative Groups**.
For every nonempty finite subset `A : Finset G`, `2 * A.card - 1 ≤ (A - A).card`. -/
theorem two_mul_card_sub_one_le_card_sub_of_linearOrder [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) :
    2 * A.card - 1 ≤ (A - A).card := by
  have hcard_pos : 0 < A.card := hA.card_pos
  have hcard : A.card = (A.card - 1) + 1 := by omega
  obtain ⟨P, hP_card, hP_zero, hP_disj, hP_mem⟩ :=
    exists_finset_pos_image_sub_of_injective_addMonoidHom (AddMonoidHom.id G) injective_id hcard
  obtain ⟨Q, hQ_card, hQ_sub⟩ := exists_finset_two_mul_add_one_of_antipodalFree hA hP_card hP_zero
    hP_disj (fun u hu ↦ (hP_mem u hu).2)
  have hQ_le : Q ⊆ A - A := fun u hu ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := hQ_sub u hu
    exact Finset.sub_mem_sub ha hb
  calc
    2 * A.card - 1 = 2 * (A.card - 1) + 1 := by omega
    _ = Q.card := hQ_card.symm
    _ ≤ (A - A).card := Finset.card_le_card hQ_le

end LinearOrderedGroup

section RealVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Antipodal-Free Difference-Set Decomposition in Arbitrary Real Vector Spaces**.
Every finite subset `A : Finset E` of cardinality `k + 1` in any `ℝ`-vector space `E` (without norm
or finite-dimensionality assumptions) admits a `k`-element subset `P` of nonzero differences in
`A - A` satisfying `Disjoint (P : Set E) (-(P : Set E))`. -/
theorem exists_finset_antipodalFree_sub_of_card_eq_real
    {A : Finset E} {k : ℕ} (hA : A.card = k + 1) :
    ∃ P : Finset E, P.card = k ∧ (0 : E) ∉ P ∧ Disjoint (P : Set E) (-(P : Set E)) ∧
      ∀ u ∈ P, ∃ a ∈ A, ∃ b ∈ A, u = a - b := by
  classical
  let W : Submodule ℝ E := Submodule.span ℝ (A : Set E)
  have hfinW : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ A.finite_toSet
  let b := Module.finBasis ℝ W
  let toLexHom : (Fin (finrank ℝ W) → ℝ) →+ Lex (Fin (finrank ℝ W) → ℝ) :=
    { toFun := toLex, map_zero' := rfl, map_add' := fun x y ↦ rfl }
  let Φ : W →+ Lex (Fin (finrank ℝ W) → ℝ) := toLexHom.comp b.equivFun.toAddMonoidHom
  have hΦ : Function.Injective Φ := toLex.injective.comp b.equivFun.injective
  let ιA : {x // x ∈ A} → W := fun x ↦ ⟨x.val, Submodule.subset_span x.property⟩
  have hιA : Function.Injective ιA := fun x y hxy ↦
    Subtype.ext (congrArg (Subtype.val : W → E) hxy)
  have hAW_card : (A.attach.image ιA).card = k + 1 := by
    rw [Finset.card_image_of_injective _ hιA, Finset.card_attach, hA]
  obtain ⟨P_W, hPW_card, hPW_zero, hPW_disj, hPW_mem⟩ :=
    exists_finset_pos_image_sub_of_injective_addMonoidHom Φ hΦ hAW_card
  refine ⟨P_W.image Subtype.val, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective, hPW_card]
  · intro h0
    rcases Finset.mem_image.mp h0 with ⟨w, hw, hw0⟩
    exact hPW_zero ((Subtype.ext hw0 : w = 0) ▸ hw)
  · rw [Set.disjoint_left]
    intro u hu hnu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (Set.mem_neg.mp hnu)) with ⟨w₂, hw₂, hw₂_eq⟩
    have hw_eq : w₂ = -w₁ := Subtype.ext (by simpa using hw₂_eq)
    exact Set.disjoint_left.mp hPW_disj (Finset.mem_coe.mpr hw₁)
      (Set.mem_neg.mpr (Finset.mem_coe.mpr (by simpa [hw_eq] using hw₂)))
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    obtain ⟨_, x, hx, y, hy, rfl⟩ := hPW_mem w hw
    rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, -, rfl⟩
    exact ⟨a.val, a.property, b.val, b.property, rfl⟩

/-- Every finite subset `A : Finset E` of cardinality `k + 1` in a real vector space `E` determines
a `(2 * k + 1)`-element finite subset `Q` of pairwise differences `{a - b | a ∈ A, b ∈ A}`. -/
theorem exists_finset_two_mul_add_one_sub_of_card_eq_real
    {A : Finset E} {k : ℕ} (hA : A.card = k + 1) :
    ∃ Q : Finset E, Q.card = 2 * k + 1 ∧ ∀ u ∈ Q, ∃ a ∈ A, ∃ b ∈ A, u = a - b := by
  obtain ⟨P, hP_card, hP_zero, hP_disj, hP_sub⟩ :=
    exists_finset_antipodalFree_sub_of_card_eq_real hA
  exact exists_finset_two_mul_add_one_of_antipodalFree
    (Finset.card_pos.mp (by omega)) hP_card hP_zero hP_disj hP_sub

/-- **Freiman–Cauchy–Davenport Difference Bound in Real Vector Spaces**.
For every nonempty finite subset `A : Finset E` of a real vector space `E`,
`2 * A.card - 1 ≤ (A - A).card`. -/
theorem two_mul_card_sub_one_le_card_sub_real [DecidableEq E]
    {A : Finset E} (hA : A.Nonempty) :
    2 * A.card - 1 ≤ (A - A).card := by
  have hcard_pos : 0 < A.card := hA.card_pos
  have hcard : A.card = (A.card - 1) + 1 := by omega
  obtain ⟨Q, hQ_card, hQ_sub⟩ := exists_finset_two_mul_add_one_sub_of_card_eq_real hcard
  have hQ_le : Q ⊆ A - A := fun u hu ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := hQ_sub u hu
    exact Finset.sub_mem_sub ha hb
  calc
    2 * A.card - 1 = 2 * (A.card - 1) + 1 := by omega
    _ = Q.card := hQ_card.symm
    _ ≤ (A - A).card := Finset.card_le_card hQ_le

end RealVectorSpace

end Finset

/-! ### Van der Corput's Convex Body Theorem -/

namespace MeasureTheory

private lemma zero_mem_of_nonempty_symm_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hne : s.Nonempty) (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s) :
    (0 : E) ∈ s := by
  obtain ⟨x₀, hx₀⟩ := hne
  simpa [smul_neg] using h_conv hx₀ (h_symm x₀ hx₀) (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
    (by norm_num) (by norm_num) (by norm_num)

private lemma exists_finset_two_mul_add_one_of_antipodalFree_lattice
    {E : Type*} [AddCommGroup E] {L : AddSubgroup E} {s : Set E} {P : Finset L} {k : ℕ}
    (h0_mem : (0 : E) ∈ s) (h_symm : ∀ x ∈ s, -x ∈ s)
    (hP_card : P.card = k) (hP_zero : (0 : L) ∉ P)
    (hP_disj : Disjoint (P : Set L) (-(P : Set L)))
    (hP_mem : ∀ u ∈ P, (u : E) ∈ s) :
    ∃ Q : Finset L, Q.card = 2 * k + 1 ∧ ∀ u ∈ Q, (u : E) ∈ s :=
  exists_finset_two_mul_add_one_of_antipodalFree_pred (by simpa using h0_mem)
    (fun u hu ↦ by simpa using h_symm (u : E) hu) hP_card hP_zero hP_disj hP_mem

section VanDerCorputStrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [FiniteDimensional ℝ E] {μ : Measure E} [IsAddHaarMeasure μ]
variable {L : AddSubgroup E} [Countable L] {F s : Set E}

/-- **Van der Corput's Convex Body Theorem (Strict Inequality Form, Antipodal-Free Pairs)**.
Let `E` be a finite-dimensional real normed space with Borel Haar measure `μ`, `L ≤ E` a countable
additive subgroup with additive fundamental domain `F`, and `s ⊆ E` a convex origin-symmetric set.
If `μ F * k * 2 ^ finrank ℝ E < μ s` for `k : ℕ`, then `s` contains `k` nonzero elements of `L`
forming a finite set `P` disjoint from `-P`. -/
theorem exists_finset_antipodalFree_mem_lattice_of_measure_mul_two_pow_lt_measure
    (fund : IsAddFundamentalDomain L F μ) (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    {k : ℕ} (h : μ F * k * 2 ^ finrank ℝ E < μ s) :
    ∃ P : Finset L, P.card = k ∧ (0 : L) ∉ P ∧ Disjoint (P : Set L) (-(P : Set L)) ∧
      ∀ u ∈ P, (u : E) ∈ s := by
  classical
  have h_vol : μ F * k < μ ((2⁻¹ : ℝ) • s) := by
    rw [addHaar_smul_of_nonneg μ (by positivity : (0 : ℝ) ≤ 2⁻¹) s,
      ← ENNReal.mul_lt_mul_iff_left (pow_ne_zero (finrank ℝ E) (two_ne_zero' _)) (by finiteness),
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rwa [mul_right_comm (_ ^ finrank ℝ E), ← mul_pow,
      ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, one_pow, one_mul]
  obtain ⟨A, hA_card, hA_sub⟩ :=
    exists_finset_card_eq_sub_mem_sub fund ((h_conv.smul (2⁻¹ : ℝ)).nullMeasurableSet μ) h_vol
  have hhalf_sub : ((2⁻¹ : ℝ) • s) - ((2⁻¹ : ℝ) • s) ⊆ s := by
    rintro w ⟨x, ⟨u, hu, rfl⟩, y, ⟨v, hv, rfl⟩, rfl⟩
    change (2⁻¹ : ℝ) • u - (2⁻¹ : ℝ) • v ∈ s
    rw [sub_eq_add_neg, ← smul_neg]
    exact h_conv hu (h_symm v hv) (by norm_num) (by norm_num) (by norm_num)
  have hAE_card : (A.image Subtype.val).card = k + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hA_card]
  obtain ⟨P_E, hPE_card, hPE_zero, hPE_disj, hPE_sub⟩ :=
    Finset.exists_finset_antipodalFree_sub_of_card_eq_real hAE_card
  have hPE_in_Ls : ∀ x ∈ P_E, x ∈ (L : Set E) ∧ x ∈ s := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hPE_sub x hx
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    exact ⟨L.sub_mem a.property b.property, hhalf_sub (hA_sub a ha b hb)⟩
  let toL : {x // x ∈ P_E} → L := fun x ↦ ⟨x.val, (hPE_in_Ls x.val x.property).1⟩
  have htoL_inj : Function.Injective toL := fun x y hxy ↦
    Subtype.ext (congrArg (Subtype.val : L → E) hxy)
  refine ⟨P_E.attach.image toL, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ htoL_inj, Finset.card_attach, hPE_card]
  · intro h0
    rcases Finset.mem_image.mp h0 with ⟨x, -, hx0⟩
    have hx_val : x.val = 0 := by simpa [toL] using congrArg (Subtype.val : L → E) hx0
    exact hPE_zero (hx_val ▸ x.property)
  · rw [Set.disjoint_left]
    intro u hu hnu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (Set.mem_neg.mp hnu)) with ⟨x₂, -, hx₂_eq⟩
    have hx_neg : x₂.val = -x₁.val := by simpa [toL] using congrArg (Subtype.val : L → E) hx₂_eq
    exact Set.disjoint_left.mp hPE_disj (Finset.mem_coe.mpr x₁.property)
      (Set.mem_neg.mpr (Finset.mem_coe.mpr (by simpa [hx_neg] using x₂.property)))
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, -, rfl⟩
    exact (hPE_in_Ls x.val x.property).2

/-- **Van der Corput's Convex Body Theorem (Strict Inequality Form, `2 * k + 1` Lattice Points)**.
Under `μ F * k * 2 ^ finrank ℝ E < μ s`, the convex origin-symmetric set `s` contains a finite
subset `Q : Finset L` of cardinality `2 * k + 1`. -/
theorem exists_finset_two_mul_add_one_mem_lattice_of_measure_mul_two_pow_lt_measure
    (fund : IsAddFundamentalDomain L F μ) (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    {k : ℕ} (h : μ F * k * 2 ^ finrank ℝ E < μ s) :
    ∃ Q : Finset L, Q.card = 2 * k + 1 ∧ ∀ u ∈ Q, (u : E) ∈ s := by
  have hs_ne : μ s ≠ 0 := (zero_le.trans_lt h).ne'
  have h0_mem : (0 : E) ∈ s :=
    zero_mem_of_nonempty_symm_convex (nonempty_of_measure_ne_zero hs_ne) h_symm h_conv
  obtain ⟨P, hP_card, hP_zero, hP_disj, hP_mem⟩ :=
    exists_finset_antipodalFree_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv h
  exact exists_finset_two_mul_add_one_of_antipodalFree_lattice h0_mem h_symm hP_card hP_zero
    hP_disj hP_mem

/-- Extended-cardinality corollary of strict Van der Corput:
`((2 * k + 1 : ℕ) : ℕ∞) ≤ (s ∩ (L : Set E)).encard` whenever
`μ F * k * 2 ^ finrank ℝ E < μ s`. -/
theorem two_mul_add_one_le_encard_inter_lattice_of_measure_mul_two_pow_lt_measure
    (fund : IsAddFundamentalDomain L F μ) (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    {k : ℕ} (h : μ F * k * 2 ^ finrank ℝ E < μ s) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ (s ∩ (L : Set E)).encard := by
  classical
  obtain ⟨Q, hQ_card, hQ_mem⟩ :=
    exists_finset_two_mul_add_one_mem_lattice_of_measure_mul_two_pow_lt_measure
      fund h_symm h_conv h
  let Q_E : Finset E := Q.image Subtype.val
  have hQE_card : Q_E.card = 2 * k + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hQ_card]
  have hQE_sub : (Q_E : Set E) ⊆ s ∩ (L : Set E) := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    exact ⟨hQ_mem u hu, u.property⟩
  rw [← hQE_card, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard hQE_sub

end VanDerCorputStrict

section VanDerCorputCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [FiniteDimensional ℝ E] [Nontrivial E] {μ : Measure E} [IsAddHaarMeasure μ]
variable {L : AddSubgroup E} [Countable L] [DiscreteTopology L] {F s : Set E}

/-- **Van der Corput's Convex Body Theorem (Compact Non-Strict Form)**.
In a nontrivial finite-dimensional real normed space `E` with Borel Haar measure `μ` and a discrete
countable additive subgroup `L ≤ E` having fundamental domain `F`, if `s ⊆ E` is compact, convex,
and origin-symmetric, `1 ≤ k`, and `μ F * k * 2 ^ finrank ℝ E ≤ μ s`, then `s ∩ L` is finite of
cardinality at least `2 * k + 1`, and contains a `k`-element subset `P : Finset L` of nonzero
lattice points disjoint from `-P`. -/
theorem exists_finset_antipodalFree_mem_lattice_of_measure_mul_two_pow_le_measure
    (fund : IsAddFundamentalDomain L F μ) (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    (h_cpt : IsCompact s) {k : ℕ} (hk : 1 ≤ k) (h : μ F * k * 2 ^ finrank ℝ E ≤ μ s) :
    (s ∩ (L : Set E)).Finite ∧
      2 * k + 1 ≤ (s ∩ (L : Set E)).ncard ∧
      ∃ P : Finset L, P.card = k ∧ (0 : L) ∉ P ∧ Disjoint (P : Set L) (-(P : Set L)) ∧
        ∀ u ∈ P, (u : E) ∈ s := by
  have hs_ne_zero : μ s ≠ 0 := fun h0 ↦
    (mul_ne_zero (mul_ne_zero (fund.measure_ne_zero (NeZero.ne μ))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk))) (pow_ne_zero (finrank ℝ E) two_ne_zero))
      (nonpos_iff_eq_zero.mp (h0 ▸ h))
  have h0_mem : (0 : E) ∈ s :=
    zero_mem_of_nonempty_symm_convex (nonempty_of_measure_ne_zero hs_ne_zero) h_symm h_conv
  have hfin_s : (s ∩ (L : Set E)).Finite := L.finite_inter h_cpt.isBounded
  have hfin_G : (((2 : ℝ) • s ∩ (L : Set E)) \ s).Finite :=
    (L.finite_inter (h_cpt.isBounded.smul₀ 2)).subset Set.sdiff_subset
  have h_open : IsOpen sᶜ := h_cpt.isClosed.isOpen_compl
  have h_ev_w : ∀ w ∈ ((2 : ℝ) • s ∩ (L : Set E)) \ s,
      ∀ᶠ r : ℝ in 𝓝 1, r⁻¹ • w ∈ sᶜ := fun w hw ↦
    ((continuousAt_id.inv₀ one_ne_zero).smul continuousAt_const).eventually
      (h_open.mem_nhds (by simpa using hw.2))
  have h_ev : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ),
      ((∀ w ∈ ((2 : ℝ) • s ∩ (L : Set E)) \ s, r⁻¹ • w ∈ sᶜ) ∧ r < 2) ∧ 1 < r :=
    (((hfin_G.eventually_all.2 h_ev_w).and
      (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨r, ⟨hrG, hr2⟩, hr1⟩ := h_ev.exists
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hr_nonneg : 0 ≤ r := hr_pos.le
  have hrs_symm : ∀ x ∈ r • s, -x ∈ r • s := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨-y, h_symm y hy, smul_neg r y⟩
  have hrs_meas : μ F * k * 2 ^ finrank ℝ E < μ (r • s) := by
    refine lt_of_le_of_lt h ?_
    rw [addHaar_smul_of_nonneg μ hr_nonneg, show μ s < _ ↔ 1 * μ s < _ by rw [one_mul]]
    gcongr
    · exact h_cpt.measure_ne_top
    · rw [ENNReal.ofReal_pow hr_nonneg]
      exact one_lt_pow₀ (by simpa using hr1) (ne_of_gt finrank_pos)
  obtain ⟨P, hP_card, hP_zero, hP_disj, hP_mem⟩ :=
    exists_finset_antipodalFree_mem_lattice_of_measure_mul_two_pow_lt_measure
      fund hrs_symm (h_conv.smul r) hrs_meas
  have hP_in_s : ∀ u ∈ P, (u : E) ∈ s := by
    intro u hu
    rcases hP_mem u hu with ⟨y, hy, hyu⟩
    change r • y = (u : E) at hyu
    by_contra hus
    have hu2 : (u : E) ∈ (2 : ℝ) • s := by
      rw [← hyu]
      refine ⟨((2 : ℝ)⁻¹ * r) • y, ?_, ?_⟩
      · exact (h_conv.starConvex h0_mem).smul_mem hy (by positivity) (by linarith)
      · change (2 : ℝ) • ((2⁻¹ * r) • y) = r • y
        rw [smul_smul, mul_inv_cancel_left₀ (two_ne_zero' ℝ)]
    have hrinv : r⁻¹ • (u : E) ∈ sᶜ := hrG (u : E) ⟨⟨hu2, u.property⟩, hus⟩
    rw [← hyu, inv_smul_smul₀ hr_pos.ne'] at hrinv
    exact hrinv hy
  refine ⟨hfin_s, ?_, P, hP_card, hP_zero, hP_disj, hP_in_s⟩
  classical
  obtain ⟨Q, hQ_card, hQ_mem⟩ := exists_finset_two_mul_add_one_of_antipodalFree_lattice
    h0_mem h_symm hP_card hP_zero hP_disj hP_in_s
  let Q_E : Finset E := Q.image Subtype.val
  have hQE_card : Q_E.card = 2 * k + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hQ_card]
  have hQE_sub : (Q_E : Set E) ⊆ s ∩ (L : Set E) := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    exact ⟨hQ_mem u hu, u.property⟩
  rw [← hQE_card, ← Set.ncard_coe_finset Q_E]
  exact Set.ncard_le_ncard hQE_sub hfin_s

end VanDerCorputCompact

/-! ### Integer-Lattice Specialization and Planar Sharpness Witness -/

section IntegerLatticeAndSharpness

/-- **Van der Corput's Convex Body Theorem for the Integer Lattice `η → ℤ`**.
For a nonempty finite index type `η`, `1 ≤ k`, and a compact, convex, origin-symmetric subset
`s ⊆ η → ℝ` with `k * 2 ^ Fintype.card η ≤ volume s`, the integer-point set
`{z : η → ℤ | (fun i ↦ (z i : ℝ)) ∈ s}` is finite of cardinality at least `2 * k + 1`, and contains
a `k`-element finite subset `P` of nonzero integer vectors disjoint from `-P`. -/
theorem exists_finset_antipodalFree_int_vec_mem_of_mul_two_pow_le_volume
    {η : Type*} [Fintype η] [Nonempty η] {s : Set (η → ℝ)} {k : ℕ} (hk : 1 ≤ k)
    (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s) (h_cpt : IsCompact s)
    (h : (k : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s) :
    {z : η → ℤ | (fun i ↦ (z i : ℝ)) ∈ s}.Finite ∧
      2 * k + 1 ≤ {z : η → ℤ | (fun i ↦ (z i : ℝ)) ∈ s}.ncard ∧
      ∃ P : Finset (η → ℤ), P.card = k ∧ (0 : η → ℤ) ∉ P ∧
        Disjoint (P : Set (η → ℤ)) (-(P : Set (η → ℤ))) ∧
        ∀ z ∈ P, (fun i ↦ (z i : ℝ)) ∈ s := by
  classical
  set b := Pi.basisFun ℝ η
  let L : AddSubgroup (η → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hcntL : Countable L := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have h_vol : volume (ZSpan.fundamentalDomain b) * k * 2 ^ finrank ℝ (η → ℝ) ≤ volume s := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico, finrank_fintype_fun_eq_card]
    simpa using h
  obtain ⟨hfin_L, hncard_L, P_L, hPL_card, hPL_zero, hPL_disj, hPL_mem⟩ :=
    exists_finset_antipodalFree_mem_lattice_of_measure_mul_two_pow_le_measure
      (ZSpan.isAddFundamentalDomain' b volume) h_symm h_conv h_cpt hk h_vol
  let castVec : (η → ℤ) → (η → ℝ) := fun z i ↦ (z i : ℝ)
  have hcast_inj : Function.Injective castVec := fun z₁ z₂ hz ↦
    funext fun i ↦ Int.cast_injective (congrFun hz i)
  have hmem_L_iff : ∀ v : η → ℝ, v ∈ L ↔ ∃ z : η → ℤ, castVec z = v := by
    intro v
    change v ∈ Submodule.span ℤ (Set.range b) ↔ _
    rw [b.mem_span_iff_repr_mem ℤ v]
    refine ⟨fun hv ↦ ?_, ?_⟩
    · choose z hz using fun i ↦ hv i
      exact ⟨z, funext fun i ↦ by simpa [b, castVec] using hz i⟩
    · rintro ⟨z, rfl⟩ i
      exact ⟨z i, by simp [b, castVec]⟩
  have himg_eq : castVec '' {z : η → ℤ | castVec z ∈ s} = s ∩ (L : Set (η → ℝ)) := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, hmem_L_iff]
    exact ⟨fun ⟨z, hzs, hzv⟩ ↦ ⟨hzv ▸ hzs, z, hzv⟩, fun ⟨hvs, z, hzv⟩ ↦ ⟨z, hzv.symm ▸ hvs, hzv⟩⟩
  have hfin_Z : {z : η → ℤ | castVec z ∈ s}.Finite :=
    Set.Finite.of_finite_image (himg_eq.symm ▸ hfin_L) hcast_inj.injOn
  have hncard_Z : 2 * k + 1 ≤ {z : η → ℤ | castVec z ∈ s}.ncard := by
    rwa [← Set.ncard_image_of_injective _ hcast_inj, himg_eq]
  choose toZ htoZ using fun u : L ↦ (hmem_L_iff u.val).mp u.property
  have htoZ_inj : Function.Injective toZ := fun u₁ u₂ h ↦
    Subtype.ext ((htoZ u₁).symm.trans ((congrArg castVec h).trans (htoZ u₂)))
  refine ⟨hfin_Z, hncard_Z, P_L.image toZ, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ htoZ_inj, hPL_card]
  · intro h0
    rcases Finset.mem_image.mp h0 with ⟨u, hu, hu0⟩
    have hu_zero : u = 0 := Subtype.ext (by
      ext i; simpa [castVec, hu0] using (congrFun (htoZ u) i).symm)
    exact hPL_zero (hu_zero ▸ hu)
  · rw [Set.disjoint_left]
    intro z hz hnz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (Set.mem_neg.mp hnz)) with ⟨u₂, hu₂, hu₂_eq⟩
    have hu_eq : u₂ = -u₁ := Subtype.ext (by
      ext i; simpa [castVec, hu₂_eq, ← htoZ u₁] using (congrFun (htoZ u₂) i).symm)
    exact Set.disjoint_left.mp hPL_disj (Finset.mem_coe.mpr hu₁)
      (Set.mem_neg.mpr (Finset.mem_coe.mpr (by simpa [hu_eq] using hu₂)))
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
    change castVec (toZ u) ∈ s
    rw [htoZ u]
    exact hPL_mem u hu

/-- The planar open rectangle `(-1, 1) × (-k, k)` inside `Fin 2 → ℝ`, witnessing sharpness of both
the strict volume inequality and compactness in Van der Corput's convex body theorem. -/
def planarOpenRect (k : ℕ) : Set (Fin 2 → ℝ) :=
  {x | |x 0| < 1 ∧ |x 1| < (k : ℝ)}

/-- Definitional unfolding of `MeasureTheory.planarOpenRect`. -/
lemma planarOpenRect_def (k : ℕ) :
    planarOpenRect k = {x : Fin 2 → ℝ | |x 0| < 1 ∧ |x 1| < (k : ℝ)} :=
  rfl

/-- Membership in `MeasureTheory.planarOpenRect k`: `x : Fin 2 → ℝ` belongs to the open rectangle
if and only if `|x 0| < 1` and `|x 1| < k`. -/
@[simp, grind =]
lemma mem_planarOpenRect_iff {k : ℕ} {x : Fin 2 → ℝ} :
    x ∈ planarOpenRect k ↔ |x 0| < 1 ∧ |x 1| < (k : ℝ) :=
  Iff.rfl

/-- For `k = 0`, `MeasureTheory.planarOpenRect 0` is empty. -/
@[simp]
lemma planarOpenRect_zero : planarOpenRect 0 = ∅ := by
  ext x
  simp [abs_nonneg]

/-- For every `k : ℕ`, `planarOpenRect k` is an open subset of `Fin 2 → ℝ`. -/
theorem isOpen_planarOpenRect (k : ℕ) : IsOpen (planarOpenRect k) :=
  (isOpen_lt (continuous_abs.comp (continuous_apply (0 : Fin 2))) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_apply (1 : Fin 2))) continuous_const)

/-- For every `k : ℕ`, `planarOpenRect k` is convex over `ℝ`. -/
theorem convex_planarOpenRect (k : ℕ) : Convex ℝ (planarOpenRect k) := by
  intro x hx y hy a b ha hb hab
  rw [mem_planarOpenRect_iff] at hx hy ⊢
  have hbound : ∀ i : Fin 2, ∀ c : ℝ, |x i| < c → |y i| < c → |(a • x + b • y) i| < c := by
    intro i c hxi hyi
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hyi
    · calc
        |(a • x + b • y) i| = |a * x i + b * y i| := by simp [Pi.add_apply, Pi.smul_apply]
        _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_nonneg hb]
        _ < a * c + b * c := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi ha_pos)
            (mul_le_mul_of_nonneg_left hyi.le hb)
        _ = c := by rw [← add_mul, hab, one_mul]
  exact ⟨hbound 0 1 hx.1 hy.1, hbound 1 (k : ℝ) hx.2 hy.2⟩

/-- `planarOpenRect k` is symmetric about the origin. -/
theorem neg_mem_planarOpenRect {k : ℕ} {x : Fin 2 → ℝ} (hx : x ∈ planarOpenRect k) :
    -x ∈ planarOpenRect k := by
  simpa [mem_planarOpenRect_iff] using hx

/-- The Lebesgue volume of `planarOpenRect k` in `Fin 2 → ℝ` is `(k : ℝ≥0∞) * 2 ^ 2` (`= 4 * k`). -/
@[simp]
theorem volume_planarOpenRect (k : ℕ) :
    volume (planarOpenRect k) = (k : ℝ≥0∞) * 2 ^ 2 := by
  let a : Fin 2 → ℝ := ![-1, -(k : ℝ)]
  let b : Fin 2 → ℝ := ![1, (k : ℝ)]
  have heq : planarOpenRect k = Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) := by
    ext x
    simp [planarOpenRect, Fin.forall_fin_two, abs_lt, a, b]
  rw [heq, Real.volume_pi_Ioo, Fin.prod_univ_two]
  simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_neg_eq_add]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_ofNat, ← two_mul,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    ring

/-- **Planar Sharpness Witness for Van der Corput's Theorem**.
For every `1 ≤ k`, the open convex origin-symmetric rectangle `planarOpenRect k ⊆ Fin 2 → ℝ` has
volume `k * 2 ^ 2`, yet meets `Fin 2 → ℤ` in a finite set of exact cardinality `2 * k - 1`
(strictly smaller than `2 * k + 1`). -/
theorem finite_and_ncard_int_vec_mem_planarOpenRect {k : ℕ} (hk : 1 ≤ k) :
    {z : Fin 2 → ℤ | (fun i ↦ (z i : ℝ)) ∈ planarOpenRect k}.Finite ∧
      {z : Fin 2 → ℤ | (fun i ↦ (z i : ℝ)) ∈ planarOpenRect k}.ncard = 2 * k - 1 := by
  let I : Finset ℤ := Finset.Icc (-((k : ℤ) - 1)) ((k : ℤ) - 1)
  let f : ℤ → (Fin 2 → ℤ) := fun m ↦ ![0, m]
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by simpa [f] using congrFun h 1
  have hset : {z : Fin 2 → ℤ | (fun i ↦ (z i : ℝ)) ∈ planarOpenRect k} =
      ((I.image f : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_planarOpenRect_iff, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, I, Finset.mem_Icc]
    constructor
    · rintro ⟨h0, h1⟩
      rw [abs_lt] at h0 h1
      have h0' : (-1 : ℤ) < z 0 ∧ z 0 < 1 := ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
      have h1' : -(k : ℤ) < z 1 ∧ z 1 < k := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      refine ⟨z 1, ⟨by omega, by omega⟩, ?_⟩
      ext i; fin_cases i <;> simp [f, (by omega : z 0 = 0)]
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      simp only [f, Matrix.cons_val_zero, Int.cast_zero, abs_zero, zero_lt_one, true_and,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_lt]
      exact ⟨by exact_mod_cast (show -(k : ℤ) < m by omega),
        by exact_mod_cast (show m < (k : ℤ) by omega)⟩
  rw [hset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj, Int.card_Icc]
  omega

end IntegerLatticeAndSharpness

end MeasureTheory
