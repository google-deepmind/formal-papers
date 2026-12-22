module

public import PaperLib.Algebra.VectorLattice.ExtensiveQuantity
public import PaperLib.Algebra.VectorLattice.OrderIdealMul
public import PaperLib.Algebra.VectorLattice.OrderConvergence
public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Riesz Triples and the Averaging Property

Foundational Riesz-space operator theory for vector lattice (Riesz) homomorphisms, strictly
positive operators (`PaperLib.LinearMap.IsStrictlyPositive`), conditional Riesz triples `(E, e, T)`,
regularity and Dedekind completeness of the conditional expectation range `LinearMap.range T`,
commutation of `T` with range-valued principal band projections, and the multiplicative averaging
property `T (u * g) = u * T g` on the positive cone of `principalOrderIdeal e`:

1. **Vector lattice (Riesz) homomorphisms (`PaperLib.VectorLattice.IsLatticeHom`)**: add
   `VectorLattice.IsLatticeHom.map_disjoint` alongside the canonical
   `PaperLib.Analysis.BanachLattice.LocallySolid.Sublattice` API.
2. **Strictly positive linear operators (`PaperLib.LinearMap.IsStrictlyPositive`)**: extend
   `PaperLib.Algebra.VectorLattice.ExtensiveQuantity` with strict-positivity equivalence
   (`LinearMap.isStrictlyPositive_iff_pos`), monotonicity (`LinearMap.IsStrictlyPositive.monotone`),
   and order-comparison cancellation (`LinearMap.IsStrictlyPositive.eq_of_le_of_map_eq`).
3. **Conditional Riesz triples (`VectorLattice.ConditionalRieszTriple`)**: Dedekind complete real
   vector lattice `E` with weak order unit `e ≥ 0` and strictly positive, order-continuous,
   idempotent, unit-preserving linear projection `T : E →ₗ[ℝ] E` with Dedekind complete range.
4. **Range regularity and averaging property**: closure of `LinearMap.range T` under `|·|`, `⊔`,
   `⊓`, `posPart`, `negPart`, `e`, and arbitrary existing suprema and infima in `E`; commutation
   `T (principalBandProj p g) = principalBandProj p (T g)` for fragments `p` of `e` in
   `LinearMap.range T`; and the averaging identity `T (idealPosMul e u g) = idealPosMul e u (T g)`
   for `0 ≤ u ∈ LinearMap.range T ∩ principalOrderIdeal e` and `0 ≤ g ∈ principalOrderIdeal e`.
5. **Non-vacuity and separation witnesses**: the identity conditional expectation on `ℝ`, the
   two-coordinate averaging operator on `Fin 2 → ℝ`, and a negative witness for the zero operator.

## Main declarations

- `VectorLattice.IsLatticeHom.map_disjoint`
- `LinearMap.isStrictlyPositive_iff_pos`, `LinearMap.IsStrictlyPositive.eq_of_le_of_map_eq`,
  `LinearMap.IsStrictlyPositive.monotone`
- `VectorLattice.ConditionalRieszTriple`, `VectorLattice.conditionalRieszTriple_def`,
  `VectorLattice.conditionalRieszTriple_iff`,
  `VectorLattice.ConditionalRieszTriple.isDedekindComplete`,
  `VectorLattice.ConditionalRieszTriple.isOrderedAddMonoid`,
  `VectorLattice.ConditionalRieszTriple.posSMulMono`
- `VectorLattice.ConditionalRieszTriple.mem_range_self`,
  `VectorLattice.ConditionalRieszTriple.abs_mem_range`,
  `VectorLattice.ConditionalRieszTriple.isVectorSublattice_range`,
  `VectorLattice.ConditionalRieszTriple.sup_mem_range`,
  `VectorLattice.ConditionalRieszTriple.inf_mem_range`,
  `VectorLattice.ConditionalRieszTriple.posPart_mem_range`,
  `VectorLattice.ConditionalRieszTriple.negPart_mem_range`,
  `VectorLattice.ConditionalRieszTriple.unit_mem_range`,
  `VectorLattice.ConditionalRieszTriple.latticeSup_mem_range`,
  `VectorLattice.ConditionalRieszTriple.latticeInf_mem_range`,
  `VectorLattice.ConditionalRieszTriple.isRegularSublattice_range`,
  `VectorLattice.ConditionalRieszTriple.isWeakOrderUnit_range`,
  `VectorLattice.ConditionalRieszTriple.map_principalBandProj_of_mem_range`,
  `VectorLattice.ConditionalRieszTriple.map_idealPosMul_fragment_of_mem_range`,
  `VectorLattice.ConditionalRieszTriple.averaging_posMul`,
  `VectorLattice.ConditionalRieszTriple.averaging_posMul_map`
- `VectorLattice.conditionalRieszTriple_real`, `VectorLattice.avgFin2`,
  `VectorLattice.conditionalRieszTriple_fin2`, `VectorLattice.not_conditionalRieszTriple_zero_real`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Strictly Positive Linear Operators and Lattice Homomorphisms -/

namespace LinearMap

section StrictlyPositiveProps

/-- Characterization of `PaperLib.LinearMap.IsStrictlyPositive` by strict positivity on `0 < x`. -/
theorem isStrictlyPositive_iff_pos {R E F : Type*} [Semiring R]
    [AddCommMonoid E] [PartialOrder E] [Module R E]
    [AddCommMonoid F] [PartialOrder F] [Module R F]
    {T : E →ₗ[R] F} :
    PaperLib.LinearMap.IsStrictlyPositive T ↔ ∀ ⦃x : E⦄, 0 < x → 0 < T x := by
  refine ⟨fun hT _ hx ↦ hT.map_pos_of_pos hx, fun hpos ↦ ⟨fun x hx ↦ ?_, fun x hx hTx ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hx with rfl | hlt
    · simp
    · exact (hpos hlt).le
  · rcases eq_or_lt_of_le hx with rfl | hlt
    · rfl
    · exact absurd hTx (hpos hlt).ne'

/-- Order-comparison cancellation: if `x ≤ y` and `T x = T y`, then `x = y`. -/
theorem IsStrictlyPositive.eq_of_le_of_map_eq {R E F : Type*} [Semiring R]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module R E]
    [AddCommGroup F] [PartialOrder F] [Module R F]
    {T : E →ₗ[R] F} (hT : PaperLib.LinearMap.IsStrictlyPositive T) {x y : E} (hxy : x ≤ y)
    (hTx : T x = T y) :
    x = y := by
  have hsub : y - x = 0 :=
    hT.eq_zero_of_map_eq_zero (sub_nonneg.mpr hxy) (by rw [map_sub, hTx, sub_self])
  exact (sub_eq_zero.mp hsub).symm

/-- Every strictly positive linear operator is monotone. -/
theorem IsStrictlyPositive.monotone {R E F : Type*} [Semiring R]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module R E]
    [AddCommMonoid F] [PartialOrder F] [IsOrderedAddMonoid F] [Module R F]
    {T : E →ₗ[R] F} (hT : PaperLib.LinearMap.IsStrictlyPositive T) : Monotone T := by
  intro x y hxy
  have h0 : 0 ≤ T (y - x) := hT.map_nonneg (sub_nonneg.mpr hxy)
  have hadd := add_le_add_right h0 (T x)
  rw [add_zero, ← map_add, add_sub_cancel] at hadd
  exact hadd

end StrictlyPositiveProps

end LinearMap

namespace VectorLattice

open PaperLib.VectorLattice

section LatticeHomDisjoint

variable {E F : Type*}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]

/-- A vector lattice homomorphism preserves disjointness `Disjoint`. -/
theorem IsLatticeHom.map_disjoint {φ : E →ₗ[ℝ] F} (hφ : IsLatticeHom φ) {x y : E}
    (h : Disjoint x y) : Disjoint (φ x) (φ y) := by
  rw [disjoint_iff, ← hφ.map_abs, ← hφ.map_abs, ← hφ.map_inf, (disjoint_iff x y).mp h, map_zero]

end LatticeHomDisjoint

/-! ### Section 2: Conditional Riesz Triples -/

section ConditionalRieszTripleDef

/-- A triple `(E, e, T)` is a *conditional Riesz triple* if `E` is a Dedekind complete real vector
lattice, `e ≥ 0` is a weak order unit of `E`, and `T : E →ₗ[ℝ] E` is a strictly positive,
order-continuous, idempotent, unit-preserving linear projection whose range `LinearMap.range T` is
Dedekind complete in the induced order. -/
def ConditionalRieszTriple (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    (e : E) (T : E →ₗ[ℝ] E) : Prop :=
  IsDedekindComplete E ∧ 0 ≤ e ∧ IsWeakOrderUnit e ∧ PaperLib.LinearMap.IsStrictlyPositive T ∧
    IsOrderContinuous T ∧ (∀ x, T (T x) = T x) ∧ T e = e ∧
    IsDedekindComplete ↥(LinearMap.range T) ∧ IsOrderedAddMonoid E ∧ PosSMulMono ℝ E

/-- Definitional unfolding of `VectorLattice.ConditionalRieszTriple`. -/
lemma conditionalRieszTriple_def (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    (e : E) (T : E →ₗ[ℝ] E) :
    ConditionalRieszTriple E e T =
      (IsDedekindComplete E ∧ 0 ≤ e ∧ IsWeakOrderUnit e ∧
        PaperLib.LinearMap.IsStrictlyPositive T ∧ IsOrderContinuous T ∧
        (∀ x, T (T x) = T x) ∧ T e = e ∧ IsDedekindComplete ↥(LinearMap.range T) ∧
        IsOrderedAddMonoid E ∧ PosSMulMono ℝ E) := rfl

/-- Unfolding characterization of `VectorLattice.ConditionalRieszTriple`. -/
@[simp, grind =]
lemma conditionalRieszTriple_iff {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    {e : E} {T : E →ₗ[ℝ] E} :
    ConditionalRieszTriple E e T ↔
      IsDedekindComplete E ∧ 0 ≤ e ∧ IsWeakOrderUnit e ∧
        PaperLib.LinearMap.IsStrictlyPositive T ∧ IsOrderContinuous T ∧
        (∀ x, T (T x) = T x) ∧ T e = e ∧ IsDedekindComplete ↥(LinearMap.range T) ∧
        IsOrderedAddMonoid E ∧ PosSMulMono ℝ E := Iff.rfl

section Accessors

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E] {e : E} {T : E →ₗ[ℝ] E}

/-- The ambient real vector lattice `E` of a conditional Riesz triple is Dedekind complete. -/
theorem ConditionalRieszTriple.isDedekindComplete (hT : ConditionalRieszTriple E e T) :
    IsDedekindComplete E :=
  hT.1

/-- The distinguished unit `e` of a conditional Riesz triple is nonnegative. -/
theorem ConditionalRieszTriple.nonneg_unit (hT : ConditionalRieszTriple E e T) : 0 ≤ e :=
  hT.2.1

/-- The distinguished unit `e` of a conditional Riesz triple is a weak order unit. -/
theorem ConditionalRieszTriple.isWeakOrderUnit (hT : ConditionalRieszTriple E e T) :
    IsWeakOrderUnit e :=
  hT.2.2.1

/-- The conditional expectation `T` is strictly positive. -/
theorem ConditionalRieszTriple.isStrictlyPositive (hT : ConditionalRieszTriple E e T) :
    PaperLib.LinearMap.IsStrictlyPositive T :=
  hT.2.2.2.1

/-- The conditional expectation `T` is order continuous. -/
theorem ConditionalRieszTriple.isOrderContinuous (hT : ConditionalRieszTriple E e T) :
    IsOrderContinuous T :=
  hT.2.2.2.2.1

/-- The conditional expectation `T` is idempotent (`T (T x) = T x`). -/
theorem ConditionalRieszTriple.idem (hT : ConditionalRieszTriple E e T) (x : E) :
    T (T x) = T x :=
  hT.2.2.2.2.2.1 x

/-- The conditional expectation `T` fixes the weak order unit `e` (`T e = e`). -/
theorem ConditionalRieszTriple.map_unit (hT : ConditionalRieszTriple E e T) :
    T e = e :=
  hT.2.2.2.2.2.2.1

/-- The range `LinearMap.range T` is Dedekind complete in the induced order. -/
theorem ConditionalRieszTriple.isDedekindComplete_range (hT : ConditionalRieszTriple E e T) :
    IsDedekindComplete ↥(LinearMap.range T) :=
  hT.2.2.2.2.2.2.2.1

/-- Addition on a conditional Riesz triple respects order. -/
theorem ConditionalRieszTriple.isOrderedAddMonoid (hT : ConditionalRieszTriple E e T) :
    IsOrderedAddMonoid E :=
  hT.2.2.2.2.2.2.2.2.1

/-- Nonnegative scalar multiplication on a conditional Riesz triple respects order. -/
theorem ConditionalRieszTriple.posSMulMono (hT : ConditionalRieszTriple E e T) :
    PosSMulMono ℝ E :=
  hT.2.2.2.2.2.2.2.2.2

/-- Membership in `LinearMap.range T` is characterized by fixed-point invariance `T u = u`. -/
theorem ConditionalRieszTriple.mem_range_self (hT : ConditionalRieszTriple E e T) {u : E} :
    u ∈ LinearMap.range T ↔ T u = u :=
  ⟨by rintro ⟨x, rfl⟩; exact hT.idem x, fun hu ↦ ⟨u, hu⟩⟩

/-- The weak order unit `e` belongs to `LinearMap.range T`. -/
theorem ConditionalRieszTriple.unit_mem_range (hT : ConditionalRieszTriple E e T) :
    e ∈ LinearMap.range T :=
  ⟨e, hT.map_unit⟩

end Accessors

end ConditionalRieszTripleDef

/-! ### Section 3: Range Structure and the Averaging Property -/

section RangeAndAveraging

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- Every principal band projection `principalBandProj p` in a Dedekind complete real vector
lattice is order continuous. -/
theorem isOrderContinuous_principalBandProj (p : E) :
    IsOrderContinuous (principalBandProj p) :=
  _root_.VectorLattice.IsOrderContinuous.bandProj
    (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _ (isBand_principalBand p))

/-- Left multiplication by a fragment `p` of `e ≥ 0` in `idealPosMul e` coincides on the positive
cone with the principal band projection `principalBandProj p`. -/
theorem idealPosMul_fragment_eq_principalBandProj {e p y : E} (he : 0 ≤ e)
    (hp : IsFragment p e) (hy : 0 ≤ y) :
    idealPosMul e p y = principalBandProj p y := by
  let c : Fin 2 → ℝ := ![1, 0]
  let q : Fin 2 → E := ![p, e - p]
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hq : ∀ i, IsFragment (q i) e := fun i ↦ by
    fin_cases i
    · exact hp
    · exact isFragment_symm_sub.mp hp
  have hdisj : ∀ i j, i ≠ j → Disjoint (q i) (q j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hp
    · exact hp.symm
    · exact absurd rfl hij
  have hsum : ∑ i, q i = e := by
    simp [Fin.sum_univ_two, q]
  have hp_eq : p = ∑ i, c i • q i := by
    simp [Fin.sum_univ_two, c, q]
  conv_lhs => arg 2; rw [hp_eq]
  rw [idealPosMul_step_fn he c hc q hq hdisj hsum hy]
  simp [Fin.sum_univ_two, c, q]

private lemma principalBandProj_add_compl_fragment {e p : E} (he : IsWeakOrderUnit e)
    (hp : IsFragment p e) (g : E) :
    principalBandProj p g + principalBandProj (e - p) g = g := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  have hsub_p : principalBand (e - p) ≤ disjointComplementSubmodule (principalBand p : Set E) := by
    refine (principalBand_le_iff (isBand_disjointComplementSubmodule (principalBand p : Set E))).mpr
      fun y hy ↦ ?_
    rw [principalBand_eq_doubleDisjointComplement] at hy
    refine (hy (e - p) fun z hz ↦ ?_).symm
    rw [Set.mem_singleton_iff.mp hz]
    exact hp.symm
  have hsub_ep : principalBand p ≤ disjointComplementSubmodule (principalBand (e - p) : Set E) := by
    refine (principalBand_le_iff
      (isBand_disjointComplementSubmodule (principalBand (e - p) : Set E))).mpr fun y hy ↦ ?_
    rw [principalBand_eq_doubleDisjointComplement] at hy
    refine (hy p fun z hz ↦ ?_).symm
    rw [Set.mem_singleton_iff.mp hz]
    exact hp
  set r := g - (principalBandProj p g + principalBandProj (e - p) g)
  have hr_disj_p : Disjoint r p := by
    have hr_mem : r ∈ disjointComplement (principalBand p : Set E) := by
      have hsplit : r = (g - principalBandProj p g) - principalBandProj (e - p) g := by
        dsimp only [r]
        abel
      rw [hsplit]
      exact (disjointComplementSubmodule (principalBand p : Set E)).sub_mem
        (sub_bandProj_mem_disjointComplement (principalBand p) _ g)
        (hsub_p (bandProj_mem (principalBand (e - p)) _ g))
    exact hr_mem p (mem_principalBand_self p)
  have hr_disj_ep : Disjoint r (e - p) := by
    have hr_mem : r ∈ disjointComplement (principalBand (e - p) : Set E) := by
      have hsplit : r = (g - principalBandProj (e - p) g) - principalBandProj p g := by
        dsimp only [r]
        abel
      rw [hsplit]
      exact (disjointComplementSubmodule (principalBand (e - p) : Set E)).sub_mem
        (sub_bandProj_mem_disjointComplement (principalBand (e - p)) _ g)
        (hsub_ep (bandProj_mem (principalBand p) _ g))
    exact hr_mem (e - p) (mem_principalBand_self (e - p))
  have hr_disj_e : Disjoint r e := by
    simpa [add_sub_cancel] using disjoint_add_right hr_disj_p hr_disj_ep
  have hr0 : r = 0 := he.eq_zero_of_disjoint hr_disj_e
  exact (sub_eq_zero.mp hr0).symm

end RangeAndAveraging

section RangeSublattice

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] {e : E} {T : E →ₗ[ℝ] E}

/-- The range `LinearMap.range T` is closed under lattice moduli `|·|`. -/
theorem ConditionalRieszTriple.abs_mem_range (hT : ConditionalRieszTriple E e T) {u : E}
    (hu : u ∈ LinearMap.range T) : |u| ∈ LinearMap.range T := by
  have hTu : T u = u := hT.mem_range_self.mp hu
  have hmono := LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive
  have h1 : u ≤ T |u| := by
    calc u = T u := hTu.symm
      _ ≤ T |u| := hmono (le_abs_self u)
  have h2 : -u ≤ T |u| := by
    have hneg : T (-u) ≤ T |u| := hmono (neg_le_abs u)
    rwa [map_neg, hTu] at hneg
  have hle : |u| ≤ T |u| := sup_le h1 h2
  have hdiff : T |u| - |u| = 0 :=
    hT.isStrictlyPositive.eq_zero_of_map_eq_zero (sub_nonneg.mpr hle)
      (by rw [map_sub, hT.idem, sub_self])
  exact hT.mem_range_self.mpr (sub_eq_zero.mp hdiff)

/-- The range `LinearMap.range T` is a vector sublattice of `E`. -/
theorem ConditionalRieszTriple.isVectorSublattice_range (hT : ConditionalRieszTriple E e T) :
    IsVectorSublattice (LinearMap.range T) :=
  isVectorSublattice_iff_abs_mem.mpr fun _ hu ↦ hT.abs_mem_range hu

/-- The range `LinearMap.range T` is closed under binary suprema `⊔`. -/
theorem ConditionalRieszTriple.sup_mem_range (hT : ConditionalRieszTriple E e T) {u v : E}
    (hu : u ∈ LinearMap.range T) (hv : v ∈ LinearMap.range T) : u ⊔ v ∈ LinearMap.range T :=
  hT.isVectorSublattice_range.sup_mem hu hv

/-- The range `LinearMap.range T` is closed under binary infima `⊓`. -/
theorem ConditionalRieszTriple.inf_mem_range (hT : ConditionalRieszTriple E e T) {u v : E}
    (hu : u ∈ LinearMap.range T) (hv : v ∈ LinearMap.range T) : u ⊓ v ∈ LinearMap.range T :=
  hT.isVectorSublattice_range.inf_mem hu hv

/-- The range `LinearMap.range T` is closed under positive parts `posPart`. -/
theorem ConditionalRieszTriple.posPart_mem_range (hT : ConditionalRieszTriple E e T) {u : E}
    (hu : u ∈ LinearMap.range T) : u⁺ ∈ LinearMap.range T :=
  hT.isVectorSublattice_range.posPart_mem hu

/-- The range `LinearMap.range T` is closed under negative parts `negPart`. -/
theorem ConditionalRieszTriple.negPart_mem_range (hT : ConditionalRieszTriple E e T) {u : E}
    (hu : u ∈ LinearMap.range T) : u⁻ ∈ LinearMap.range T :=
  hT.isVectorSublattice_range.negPart_mem hu

/-- The unit `⟨e, hT.unit_mem_range⟩` is a weak order unit in the vector sublattice
`LinearMap.range T`. -/
theorem ConditionalRieszTriple.isWeakOrderUnit_range (hT : ConditionalRieszTriple E e T) :
    let _ : IsVectorSublattice (LinearMap.range T) := hT.isVectorSublattice_range
    IsWeakOrderUnit (⟨e, hT.unit_mem_range⟩ : LinearMap.range T) := by
  let _ : IsVectorSublattice (LinearMap.range T) := hT.isVectorSublattice_range
  refine ⟨hT.nonneg_unit, fun x hx ↦ Subtype.ext ?_⟩
  exact hT.isWeakOrderUnit.eq_zero_of_inf_abs_eq_zero (congrArg Subtype.val hx)

end RangeSublattice

section RangeAndAveraging

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {T : E →ₗ[ℝ] E}

omit [PosSMulMono ℝ E] in
/-- For every nonempty subset `A ⊆ LinearMap.range T` bounded above in `E`, its supremum
`latticeSup A` in `E` belongs to `LinearMap.range T`. -/
theorem ConditionalRieszTriple.latticeSup_mem_range (hT : ConditionalRieszTriple E e T)
    {A : Set E} (hne : A.Nonempty) (hA : A ⊆ (LinearMap.range T : Set E))
    (hbdd : BddAbove A) :
    latticeSup A ∈ LinearMap.range T := by
  set v := latticeSup A
  have hv : IsLUB A v := isLUB_latticeSup (IsDedekindComplete.exists_isLUB hne hbdd)
  have hub : T v ∈ upperBounds A := fun a ha ↦ by
    have hTa : T a = a := hT.mem_range_self.mp (hA ha)
    exact hTa ▸ LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive (hv.1 ha)
  have hvle : v ≤ T v := hv.2 hub
  have hdiff : T v - v = 0 :=
    hT.isStrictlyPositive.eq_zero_of_map_eq_zero (sub_nonneg.mpr hvle)
      (by rw [map_sub, hT.idem, sub_self])
  exact hT.mem_range_self.mpr (sub_eq_zero.mp hdiff)

omit [PosSMulMono ℝ E] in
/-- For every nonempty subset `A ⊆ LinearMap.range T` bounded below in `E`, its infimum
`latticeInf A` in `E` belongs to `LinearMap.range T`. -/
theorem ConditionalRieszTriple.latticeInf_mem_range (hT : ConditionalRieszTriple E e T)
    {A : Set E} (hne : A.Nonempty) (hA : A ⊆ (LinearMap.range T : Set E))
    (hbdd : BddBelow A) :
    latticeInf A ∈ LinearMap.range T := by
  set v := latticeInf A
  have hv : IsGLB A v := isGLB_latticeInf (IsDedekindComplete.exists_isGLB hne hbdd)
  have hlb : T v ∈ lowerBounds A := fun a ha ↦ by
    have hTa : T a = a := hT.mem_range_self.mp (hA ha)
    exact (LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive (hv.1 ha)).trans_eq hTa
  have hlev : T v ≤ v := hv.2 hlb
  have hdiff : v - T v = 0 :=
    hT.isStrictlyPositive.eq_zero_of_map_eq_zero (sub_nonneg.mpr hlev)
      (by rw [map_sub, hT.idem, sub_self])
  exact hT.mem_range_self.mpr (sub_eq_zero.mp hdiff).symm

omit [PosSMulMono ℝ E] in
/-- The range `LinearMap.range T` is a regular vector sublattice of `E`. -/
theorem ConditionalRieszTriple.isRegularSublattice_range (hT : ConditionalRieszTriple E e T) :
    IsRegularVectorSublattice (LinearMap.range T) := by
  let _ : IsVectorSublattice (LinearMap.range T) := hT.isVectorSublattice_range
  refine ⟨inferInstance, fun S a hne hS ↦ ?_⟩
  have hAne : (Subtype.val '' S).Nonempty := hne.image Subtype.val
  have hAsub : (Subtype.val '' S) ⊆ (LinearMap.range T : Set E) := by
    rintro _ ⟨s, _, rfl⟩
    exact s.property
  have hAbdd : BddAbove (Subtype.val '' S) :=
    ⟨a.val, by rintro _ ⟨s, hs, rfl⟩; exact hS.1 hs⟩
  set v := latticeSup (Subtype.val '' S)
  have hv_lub : IsLUB (Subtype.val '' S) v :=
    isLUB_latticeSup (IsDedekindComplete.exists_isLUB hAne hAbdd)
  have hv_mem : v ∈ LinearMap.range T := hT.latticeSup_mem_range hAne hAsub hAbdd
  have hva : (⟨v, hv_mem⟩ : LinearMap.range T) = a :=
    le_antisymm (hv_lub.2 (by rintro _ ⟨s, hs, rfl⟩; exact hS.1 hs))
      (hS.2 fun s hs ↦ hv_lub.1 ⟨s, hs, rfl⟩)
  exact (congrArg Subtype.val hva) ▸ hv_lub

private lemma map_principalBandProj_of_mem_range_of_le_nsmul
    (hT : ConditionalRieszTriple E e T) {p : E} (hp : IsFragment p e)
    (hpR : p ∈ LinearMap.range T) {g : E} (hg : 0 ≤ g) {M : ℕ} (hgM : g ≤ M • e) :
    T (principalBandProj p g) = principalBandProj p (T g) := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  have hTp : T p = p := hT.mem_range_self.mp hpR
  have hTep : T (e - p) = e - p := by rw [map_sub, hT.map_unit, hTp]
  have hdecomp : g = principalBandProj p g + principalBandProj (e - p) g :=
    (principalBandProj_add_compl_fragment hT.isWeakOrderUnit hp g).symm
  have h1_le : principalBandProj p g ≤ M • p := by
    calc principalBandProj p g
        ≤ principalBandProj p (M • e) :=
          bandProj_mono (principalBand p) _ hgM
      _ = M • principalBandProj p e := map_nsmul (principalBandProj p) M e
      _ = M • compOf e p := rfl
      _ = M • p := by rw [compOf_eq_self_of_isFragment hp]
  have h2_le : principalBandProj (e - p) g ≤ M • (e - p) := by
    calc principalBandProj (e - p) g
        ≤ principalBandProj (e - p) (M • e) :=
          bandProj_mono (principalBand (e - p)) _ hgM
      _ = M • principalBandProj (e - p) e := map_nsmul (principalBandProj (e - p)) M e
      _ = M • compOf e (e - p) := rfl
      _ = M • (e - p) := by rw [compOf_eq_self_of_isFragment (isFragment_symm_sub.mp hp)]
  have hT1_nonneg : 0 ≤ T (principalBandProj p g) :=
    hT.isStrictlyPositive.map_nonneg (bandProj_nonneg (principalBand p) _ hg)
  have hT2_nonneg : 0 ≤ T (principalBandProj (e - p) g) :=
    hT.isStrictlyPositive.map_nonneg (bandProj_nonneg (principalBand (e - p)) _ hg)
  have hT1_le : T (principalBandProj p g) ≤ M • p := by
    calc T (principalBandProj p g)
        ≤ T (M • p) := LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive h1_le
      _ = M • T p := map_nsmul T M p
      _ = M • p := by rw [hTp]
  have hT2_le : T (principalBandProj (e - p) g) ≤ M • (e - p) := by
    calc T (principalBandProj (e - p) g)
        ≤ T (M • (e - p)) := LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive h2_le
      _ = M • T (e - p) := map_nsmul T M (e - p)
      _ = M • (e - p) := by rw [hTep]
  have hT1_mem : T (principalBandProj p g) ∈ principalBand p :=
    (isBand_principalBand p).isOrderIdeal.mem_of_nonneg_of_le hT1_nonneg hT1_le
      ((principalBand p).nsmul_mem (mem_principalBand_self p) M)
  have hT2_band : T (principalBandProj (e - p) g) ∈ principalBand (e - p) :=
    (isBand_principalBand (e - p)).isOrderIdeal.mem_of_nonneg_of_le hT2_nonneg hT2_le
      ((principalBand (e - p)).nsmul_mem (mem_principalBand_self (e - p)) M)
  have hT2_disj : T (principalBandProj (e - p) g) ∈
      disjointComplement (principalBand p : Set E) := by
    have hsub : principalBand (e - p) ≤
        disjointComplementSubmodule (principalBand p : Set E) := by
      refine (principalBand_le_iff
        (isBand_disjointComplementSubmodule (principalBand p : Set E))).mpr fun y hy ↦ ?_
      rw [principalBand_eq_doubleDisjointComplement] at hy
      refine (hy (e - p) fun z hz ↦ ?_).symm
      rw [Set.mem_singleton_iff.mp hz]
      exact hp.symm
    exact hsub hT2_band
  have hTg_eq : T g = T (principalBandProj p g) + T (principalBandProj (e - p) g) := by
    conv_lhs => rw [hdecomp]
    exact map_add T _ _
  exact (bandProj_eq_of_decomp
    (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _ (isBand_principalBand p))
    hT1_mem hT2_disj hTg_eq).symm

/-- For every fragment `p` of `e` in `LinearMap.range T` and every `g : E`, the conditional
expectation `T` commutes with the principal band projection `principalBandProj p`:
`T (principalBandProj p g) = principalBandProj p (T g)`. -/
theorem ConditionalRieszTriple.map_principalBandProj_of_mem_range
    (hT : ConditionalRieszTriple E e T) {p : E} (hp : IsFragment p e)
    (hpR : p ∈ LinearMap.range T) (g : E) :
    T (principalBandProj p g) = principalBandProj p (T g) := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  have hnonneg : ∀ y : E, 0 ≤ y → T (principalBandProj p y) = principalBandProj p (T y) := by
    intro y hy
    let yn : ℕ → E := fun n ↦ y ⊓ (n • e)
    have hyn_mono : Monotone yn := fun m n hmn ↦
      inf_le_inf_left y (nsmul_le_nsmul_left hT.nonneg_unit hmn)
    have hyn_conv : OrderTendsto yn y :=
      PaperLib.VectorLattice.OrderTendsto.of_monotone_isLUB hyn_mono
        (hT.isWeakOrderUnit.isLUB_inf_nsmul hy)
    have h_lhs : OrderTendsto (fun n ↦ T (principalBandProj p (yn n)))
        (T (principalBandProj p y)) :=
      hT.isOrderContinuous.orderTendsto
        ((isOrderContinuous_principalBandProj p).orderTendsto hyn_conv)
    have h_rhs : OrderTendsto (fun n ↦ principalBandProj p (T (yn n)))
        (principalBandProj p (T y)) :=
      (isOrderContinuous_principalBandProj p).orderTendsto
        (hT.isOrderContinuous.orderTendsto hyn_conv)
    have h_eq : (fun n ↦ T (principalBandProj p (yn n))) =
        fun n ↦ principalBandProj p (T (yn n)) := by
      funext n
      exact map_principalBandProj_of_mem_range_of_le_nsmul hT hp hpR
        (le_inf hy (nsmul_nonneg hT.nonneg_unit n)) inf_le_right
    exact h_lhs.unique (h_eq ▸ h_rhs)
  rw [← posPart_sub_negPart g, map_sub, map_sub, map_sub, map_sub,
    hnonneg g⁺ (posPart_nonneg g), hnonneg g⁻ (negPart_nonneg g)]

/-- For every fragment `p` of `e` in `LinearMap.range T` and every `0 ≤ g`,
`T (idealPosMul e p g) = idealPosMul e p (T g)`. -/
theorem ConditionalRieszTriple.map_idealPosMul_fragment_of_mem_range
    (hT : ConditionalRieszTriple E e T) {p g : E} (hp : IsFragment p e)
    (hpR : p ∈ LinearMap.range T) (hg : 0 ≤ g) :
    T (idealPosMul e p g) = idealPosMul e p (T g) := by
  have hTg : 0 ≤ T g := hT.isStrictlyPositive.map_nonneg hg
  rw [idealPosMul_fragment_eq_principalBandProj hT.nonneg_unit hp hg,
    idealPosMul_fragment_eq_principalBandProj hT.nonneg_unit hp hTg,
    hT.map_principalBandProj_of_mem_range hp hpR g]

/-- **Conditional expectation averaging property**: for all
`u ∈ LinearMap.range T ∩ principalOrderIdeal e` with `0 ≤ u` and all
`g ∈ principalOrderIdeal e` with `0 ≤ g`, `T (idealPosMul e u g) = idealPosMul e u (T g)`. -/
theorem ConditionalRieszTriple.averaging_posMul (hT : ConditionalRieszTriple E e T)
    {u g : E} (huR : u ∈ LinearMap.range T) (hu0 : 0 ≤ u) (huI : u ∈ principalOrderIdeal e)
    (hg0 : 0 ≤ g) (hgI : g ∈ principalOrderIdeal e) :
    T (idealPosMul e u g) = idealPosMul e u (T g) := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  let _ : IsVectorSublattice (LinearMap.range T) := hT.isVectorSublattice_range
  let _ : IsDedekindComplete ↥(LinearMap.range T) := hT.isDedekindComplete_range
  let eR : LinearMap.range T := ⟨e, hT.unit_mem_range⟩
  have heR : IsWeakOrderUnit eR := hT.isWeakOrderUnit_range
  let uR : LinearMap.range T := ⟨u, huR⟩
  have hTg0 : 0 ≤ T g := hT.isStrictlyPositive.map_nonneg hg0
  obtain ⟨r₁, _, hur₁⟩ := (mem_principalOrderIdeal_iff_of_nonneg hT.nonneg_unit).mp huI
  obtain ⟨r₂, _, hgr₂⟩ := (mem_principalOrderIdeal_iff_of_nonneg hT.nonneg_unit).mp hgI
  obtain ⟨M, hMr₁⟩ := exists_nat_ge r₁
  obtain ⟨N, hNr₂⟩ := exists_nat_ge r₂
  have huM : u ≤ M • e :=
    (le_abs_self u).trans (hur₁.trans ((smul_le_smul_of_nonneg_right hMr₁ hT.nonneg_unit).trans_eq
      (Nat.cast_smul_eq_nsmul ℝ M e)))
  have hgN : g ≤ N • e :=
    (le_abs_self g).trans (hgr₂.trans ((smul_le_smul_of_nonneg_right hNr₂ hT.nonneg_unit).trans_eq
      (Nat.cast_smul_eq_nsmul ℝ N e)))
  have hTgN : T g ≤ N • e := by
    calc T g ≤ T (N • e) := LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive hgN
      _ = N • T e := map_nsmul T N e
      _ = N • e := by rw [hT.map_unit]
  have hTgI : T g ∈ principalOrderIdeal e :=
    (mem_principalOrderIdeal_iff_of_nonneg hT.nonneg_unit).mpr
      ⟨N, Nat.cast_nonneg N, by rwa [abs_of_nonneg hTg0, Nat.cast_smul_eq_nsmul]⟩
  have huRM : uR ≤ M • eR := huM
  refine IsArchimedeanLatticeGroup.eq_of_abs_le_forall_pos_smul hT.nonneg_unit fun ε hε ↦ ?_
  have hCpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hCpos) (by norm_num : (2 : ℝ)⁻¹ < 1)
  set n := max M k
  have hMn : M ≤ n := le_max_left M k
  have hkn : k ≤ n := le_max_right M k
  have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ k :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hkn
  set δ : ℝ := (2 : ℝ)⁻¹ ^ n
  have hδ0 : 0 ≤ δ := by positivity
  set unR : LinearMap.range T := freudenthalStep eR uR n
  set un : E := unR.val
  have hun0 : 0 ≤ un := freudenthalStep_nonneg heR.nonneg uR n
  have hun_le : un ≤ u := freudenthalStep_le heR.nonneg hu0 n
  have hunI : un ∈ principalOrderIdeal e :=
    (isOrderIdeal_principalOrderIdeal e).mem_of_nonneg_of_le hun0 hun_le huI
  have hun_err_R : |uR - unR| ≤ δ • eR :=
    abs_sub_freudenthalStep_le heR.nonneg hu0 huRM hMn
  have hun_err : |u - un| ≤ δ • e := hun_err_R
  rw [abs_of_nonneg (sub_nonneg.mpr hun_le)] at hun_err
  have hu_up : u ≤ un + δ • e := sub_le_iff_le_add'.mp hun_err
  obtain ⟨m, c, pR, hc, hpR, hdisjR, hsumR, hunR_step⟩ :=
    freudenthalStep_isStep heR.nonneg uR n
  let p : Fin m → E := fun i ↦ (pR i).val
  have hp : ∀ i, IsFragment (p i) e := fun i ↦ by
    have hfi : |(pR i)| ⊓ |eR - pR i| = 0 := hpR i
    exact congrArg Subtype.val hfi
  have hdisj : ∀ i j, i ≠ j → Disjoint (p i) (p j) := fun i j hij ↦ by
    have hdij : |(pR i)| ⊓ |(pR j)| = 0 := hdisjR i j hij
    exact congrArg Subtype.val hdij
  have hsum : ∑ i, p i = e := by
    simpa [p, eR] using congrArg Subtype.val hsumR
  have hun_step : un = ∑ i, c i • p i := by
    simpa [un, unR, p] using congrArg Subtype.val hunR_step
  have hstep_comm : T (idealPosMul e un g) = idealPosMul e un (T g) := by
    rw [hun_step, idealPosMul_step_fn hT.nonneg_unit c hc p hp hdisj hsum hg0,
      idealPosMul_step_fn hT.nonneg_unit c hc p hp hdisj hsum hTg0, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hT.map_principalBandProj_of_mem_range (hp i) (pR i).property g]
  have h_upper_side : ∀ {y : E}, 0 ≤ y → y ∈ principalOrderIdeal e → y ≤ N • e →
      idealPosMul e un y ≤ idealPosMul e u y ∧
      idealPosMul e u y ≤ idealPosMul e un y + (δ * N) • e := fun {y} hy0 hyI hyN ↦ by
    refine ⟨idealPosMul_mono_left hT.nonneg_unit hunI huI hun_le hy0, ?_⟩
    have hun_addI : un + δ • e ∈ principalOrderIdeal e :=
      (principalOrderIdeal e).add_mem hunI
        ((principalOrderIdeal e).smul_mem δ (mem_principalOrderIdeal_self e))
    calc idealPosMul e u y
        ≤ idealPosMul e (un + δ • e) y :=
          idealPosMul_mono_left hT.nonneg_unit huI hun_addI hu_up hy0
      _ = idealPosMul e un y + idealPosMul e (δ • e) y :=
          idealPosMul_add_left hT.nonneg_unit hun0 (smul_nonneg hδ0 hT.nonneg_unit) hy0
            hunI ((principalOrderIdeal e).smul_mem δ (mem_principalOrderIdeal_self e)) hyI
      _ = idealPosMul e un y + δ • idealPosMul e e y := by
          rw [idealPosMul_smul_left hT.nonneg_unit hδ0 hT.nonneg_unit hy0
            (mem_principalOrderIdeal_self e) hyI]
      _ = idealPosMul e un y + δ • y := by
          rw [idealPosMul_one_left hT.nonneg_unit hy0 hyI]
      _ ≤ idealPosMul e un y + δ • (N • e) :=
          add_le_add le_rfl (smul_le_smul_of_nonneg_left hyN hδ0)
      _ = idealPosMul e un y + (δ * N) • e := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  obtain ⟨hg_lo, hg_hi⟩ := h_upper_side hg0 hgI hgN
  obtain ⟨hTg_lo, hTg_hi⟩ := h_upper_side hTg0 hTgI hTgN
  have hT_lo : T (idealPosMul e un g) ≤ T (idealPosMul e u g) :=
    LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive hg_lo
  have hT_hi : T (idealPosMul e u g) ≤ T (idealPosMul e un g) + (δ * N) • e := by
    calc T (idealPosMul e u g)
        ≤ T (idealPosMul e un g + (δ * N) • e) :=
          LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive hg_hi
      _ = T (idealPosMul e un g) + (δ * N) • T e := by rw [map_add, map_smul]
      _ = T (idealPosMul e un g) + (δ * N) • e := by rw [hT.map_unit]
  have habs : |T (idealPosMul e u g) - idealPosMul e u (T g)| ≤ (δ * N) • e := by
    refine abs_le'.mpr ⟨?_, ?_⟩
    · calc T (idealPosMul e u g) - idealPosMul e u (T g)
          ≤ (T (idealPosMul e un g) + (δ * N) • e) - idealPosMul e un (T g) :=
            sub_le_sub hT_hi hTg_lo
        _ = (δ * N) • e := by rw [hstep_comm, add_sub_cancel_left]
    · rw [neg_sub]
      calc idealPosMul e u (T g) - T (idealPosMul e u g)
          ≤ (idealPosMul e un (T g) + (δ * N) • e) - T (idealPosMul e un g) :=
            sub_le_sub hTg_hi hT_lo
        _ = (δ * N) • e := by rw [hstep_comm, add_sub_cancel_left]
  refine habs.trans (smul_le_smul_of_nonneg_right ?_ hT.nonneg_unit)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlt : δ * ((N : ℝ) + 1) < ε := (lt_div_iff₀ hCpos).mp (hpow.trans_lt hk)
  nlinarith

/-- Pull-out averaging law for conditional expectations: for all
`0 ≤ f, g ∈ principalOrderIdeal e`, `T (idealPosMul e (T f) g) = idealPosMul e (T f) (T g)`. -/
theorem ConditionalRieszTriple.averaging_posMul_map (hT : ConditionalRieszTriple E e T)
    {f g : E} (hf0 : 0 ≤ f) (hfI : f ∈ principalOrderIdeal e)
    (hg0 : 0 ≤ g) (hgI : g ∈ principalOrderIdeal e) :
    T (idealPosMul e (T f) g) = idealPosMul e (T f) (T g) := by
  have hTf0 : 0 ≤ T f := hT.isStrictlyPositive.map_nonneg hf0
  obtain ⟨r, hr, hfr⟩ := (mem_principalOrderIdeal_iff_of_nonneg hT.nonneg_unit).mp hfI
  have hTfI : T f ∈ principalOrderIdeal e := by
    refine (mem_principalOrderIdeal_iff_of_nonneg hT.nonneg_unit).mpr ⟨r, hr, ?_⟩
    rw [abs_of_nonneg hTf0]
    calc T f ≤ T (r • e) :=
          LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive ((le_abs_self f).trans hfr)
      _ = r • T e := map_smul T r e
      _ = r • e := by rw [hT.map_unit]
  exact hT.averaging_posMul ⟨f, rfl⟩ hTf0 hTfI hg0 hgI

end RangeAndAveraging

/-! ### Section 4: Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma isDedekindComplete_range_of_properties
    {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [IsDedekindComplete E]
    {T : E →ₗ[ℝ] E} (hpos : PaperLib.LinearMap.IsStrictlyPositive T) (hidem : ∀ x, T (T x) = T x) :
    IsDedekindComplete ↥(LinearMap.range T) where
  exists_isLUB S hne hbdd := by
    have hAne : (Subtype.val '' S).Nonempty := hne.image Subtype.val
    obtain ⟨b, hb⟩ := hbdd
    have hAbdd : BddAbove (Subtype.val '' S) :=
      ⟨b.val, by rintro _ ⟨s, hs, rfl⟩; exact hb hs⟩
    set v := latticeSup (Subtype.val '' S)
    have hv : IsLUB (Subtype.val '' S) v :=
      isLUB_latticeSup (IsDedekindComplete.exists_isLUB hAne hAbdd)
    have hub : T v ∈ upperBounds (Subtype.val '' S) := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨x, hx⟩ := s.property
      have hTs : T s.val = s.val := by rw [← hx, hidem x]
      exact hTs ▸ LinearMap.IsStrictlyPositive.monotone hpos (hv.1 ⟨s, hs, rfl⟩)
    have hvle : v ≤ T v := hv.2 hub
    have hdiff : T v - v = 0 :=
      hpos.eq_zero_of_map_eq_zero (sub_nonneg.mpr hvle)
        (by rw [map_sub, hidem v, sub_self])
    have hv_mem : v ∈ LinearMap.range T := ⟨v, sub_eq_zero.mp hdiff⟩
    exact ⟨⟨v, hv_mem⟩,
      ⟨fun s hs ↦ hv.1 ⟨s, hs, rfl⟩,
       fun w hw ↦ hv.2 (by rintro _ ⟨s, hs, rfl⟩; exact hw hs)⟩⟩

/-- Positive witness: `(ℝ, 1, id)` is a conditional Riesz triple. -/
theorem conditionalRieszTriple_real :
    ConditionalRieszTriple ℝ 1 (LinearMap.id (R := ℝ) (M := ℝ)) := by
  refine ⟨inferInstance, zero_le_one, instIsWeakOrderUnitOneReal,
    LinearMap.isStrictlyPositive_iff_pos.mpr fun _ hx ↦ hx, IsOrderContinuous.id,
    fun _ ↦ rfl, rfl, isDedekindComplete_range_of_properties
      (LinearMap.isStrictlyPositive_iff_pos.mpr fun _ hx ↦ hx) (fun _ ↦ rfl),
    inferInstance, inferInstance⟩

/-- Conditional expectation operator on `Fin 2 → ℝ` averaging the two coordinates:
`x ↦ fun _ ↦ (x 0 + x 1) / 2`. -/
noncomputable def avgFin2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := fun _ ↦ (x 0 + x 1) / 2
  map_add' x y := by
    funext _
    simp only [Pi.add_apply]
    ring
  map_smul' r x := by
    funext _
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp, grind =]
lemma avgFin2_apply (x : Fin 2 → ℝ) (i : Fin 2) : avgFin2 x i = (x 0 + x 1) / 2 := rfl

private lemma isStrictlyPositive_avgFin2 : PaperLib.LinearMap.IsStrictlyPositive avgFin2 := by
  refine LinearMap.isStrictlyPositive_iff_pos.mpr fun x hx ↦ ?_
  have hx0 : ∀ i : Fin 2, 0 ≤ x i := hx.le
  have hne : x ≠ 0 := hx.ne'
  have hsum_pos : 0 < (x 0 + x 1) / 2 := by
    by_contra! hle
    have h0 : x 0 = 0 := by linarith [hx0 0, hx0 1]
    have h1 : x 1 = 0 := by linarith [hx0 0, hx0 1]
    apply hne
    funext i
    fin_cases i <;> simp [h0, h1]
  refine ⟨fun _ ↦ hsum_pos.le, fun hle ↦ ?_⟩
  have h0 := hle 0
  simp only [avgFin2_apply, Pi.zero_apply] at h0
  linarith

private lemma isOrderContinuous_avgFin2 : IsOrderContinuous avgFin2 := by
  rw [isOrderContinuous_iff]
  intro Γ _ _ _ x a hx
  have hpos : PaperLib.LinearMap.IsStrictlyPositive avgFin2 := isStrictlyPositive_avgFin2
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hx
  have hS0 : ∀ s ∈ S, 0 ≤ s := fun _ hs ↦ hglb.1 hs
  have hglb_coord : ∀ i : Fin 2, IsGLB ((fun s : Fin 2 → ℝ ↦ s i) '' S) 0 := fun i ↦ by
    refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact hS0 s hs i, fun r hr ↦ ?_⟩
    let v : Fin 2 → ℝ := fun j ↦ if j = i then r else 0
    have hv_lb : v ∈ lowerBounds S := fun s hs j ↦ by
      dsimp only [v]
      split_ifs with hji
      · exact hji ▸ hr ⟨s, hs, rfl⟩
      · exact hS0 s hs j
    have hv0 : v ≤ 0 := hglb.2 hv_lb
    simpa [v] using hv0 i
  refine orderTendsto_iff.mpr ⟨avgFin2 '' S, ⟨avgFin2 s₀, s₀, hs₀, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact hdir.mono_comp fun _ _ h ↦ LinearMap.IsStrictlyPositive.monotone hpos h
  · rintro _ ⟨s, hs, rfl⟩
    exact hpos.map_nonneg (hS0 s hs)
  · intro w hw i
    set c : ℝ := max (w 0) (w 1)
    have hwi : w i ≤ c := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    suffices hc : c ≤ 0 from hwi.trans hc
    by_contra! hc_pos
    have hc2 : 0 < c / 2 := half_pos hc_pos
    have hnot0 : ¬ (c / 2 ∈ lowerBounds ((fun s : Fin 2 → ℝ ↦ s 0) '' S)) :=
      fun hlb ↦ not_le_of_gt hc2 ((hglb_coord 0).2 hlb)
    have hnot1 : ¬ (c / 2 ∈ lowerBounds ((fun s : Fin 2 → ℝ ↦ s 1) '' S)) :=
      fun hlb ↦ not_le_of_gt hc2 ((hglb_coord 1).2 hlb)
    simp only [lowerBounds, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Set.mem_ofPred_eq, not_forall, not_le] at hnot0 hnot1
    obtain ⟨s₁, hs₁, hs₁_lt⟩ := hnot0
    obtain ⟨s₂, hs₂, hs₂_lt⟩ := hnot1
    obtain ⟨s₃, hs₃, hs₃_le₁, hs₃_le₂⟩ := hdir s₁ hs₁ s₂ hs₂
    have hw_le := hw ⟨s₃, hs₃, rfl⟩
    have hw0 : c ≤ (s₃ 0 + s₃ 1) / 2 := max_le (hw_le 0) (hw_le 1)
    linarith [hs₃_le₁ 0, hs₃_le₂ 1]
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨α₀, hα₀⟩ := hbound s hs
    refine ⟨α₀, fun α hα i ↦ ?_⟩
    have hdiff := hα₀ α hα
    have h0 : |x α 0 - a 0| ≤ s 0 := hdiff 0
    have h1 : |x α 1 - a 1| ≤ s 1 := hdiff 1
    simp only [Function.comp_apply, Pi.abs_apply, Pi.sub_apply, avgFin2_apply] at h0 h1 ⊢
    have habs0 := abs_le.mp h0
    have habs1 := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith

/-- Positive witness: `(Fin 2 → ℝ, fun _ ↦ 1, avgFin2)` is a conditional Riesz triple. -/
theorem conditionalRieszTriple_fin2 :
    ConditionalRieszTriple (Fin 2 → ℝ) (fun _ ↦ 1) avgFin2 := by
  refine ⟨inferInstance, fun _ ↦ zero_le_one,
    { nonneg := fun _ ↦ zero_le_one
      eq_zero_of_inf_abs_eq_zero := fun {x} hx ↦ by
        funext i
        have hi : min |x i| 1 = 0 := congrFun hx i
        rcases min_choice |x i| 1 with hmin | hmin
        · exact abs_eq_zero.mp (hmin ▸ hi)
        · exact absurd (hmin ▸ hi) one_ne_zero },
    isStrictlyPositive_avgFin2, isOrderContinuous_avgFin2,
    fun x ↦ by funext i; simp only [avgFin2_apply]; ring,
    by funext i; simp only [avgFin2_apply]; norm_num,
    isDedekindComplete_range_of_properties isStrictlyPositive_avgFin2 fun x ↦ by
      funext i; simp only [avgFin2_apply]; ring,
    inferInstance, inferInstance⟩

/-- Negative separation witness: `(ℝ, 1, 0)` is not a conditional Riesz triple because the zero
operator fails strict positivity and unit preservation. -/
theorem not_conditionalRieszTriple_zero_real :
    ¬ ConditionalRieszTriple ℝ 1 (0 : ℝ →ₗ[ℝ] ℝ) := fun h ↦ by
  simpa using h.map_unit

end Witnesses

end VectorLattice
