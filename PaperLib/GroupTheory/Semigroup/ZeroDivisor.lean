module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Complemented
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Zero-Divisor Graphs of Commutative Semigroups with Zero and Power-Set Semigroups

This module develops zero-divisor sets `Semigroup.zeroDivisors` and
`Semigroup.nonZeroZeroDivisors`, the Anderson–Livingston–DeMeyer zero-divisor graph
`Semigroup.zeroDivisorGraph S` for any commutative semigroup with zero `S`
(`[SemigroupWithZero S] [IsMulCommutative S]`), multiplicative-equivalence functoriality,
nonempty `Finset` semigroup products `Semigroup.finsetProd`, zero/one/monoid instances on
`Semigroup.InfSemigroup Y` and the power-set semigroup
$\mathcal{P}(X) = \mathrm{InfSemigroup}(\mathcal{P}(X))$, the distance, connectivity, diameter,
and closed-neighborhood union laws of DeMeyer–DeMeyer, and strictly non-unital proper-powerset
semigroup witnesses `Semigroup.NonUnitalPowerset`.

## Main declarations

- `Semigroup.zeroDivisors`, `Semigroup.nonZeroZeroDivisors`, `Semigroup.zeroDivisorGraph`,
  `MulEquiv.semigroupZeroDivisorGraphIso`.
- `Semigroup.finsetProd`, `Semigroup.finsetProd_union_disjoint`,
  `Semigroup.finsetProd_mul_finsetProd_of_idem`.
- `Semigroup.InfSemigroup.instZero`, `Semigroup.InfSemigroup.instOne`,
  `Semigroup.InfSemigroup.instSemigroupWithZero`, `Semigroup.InfSemigroup.instCommMonoid`,
  `Semigroup.InfSemigroup.instCommMonoidWithZero`, `Equiv.infSemigroupSetMulEquiv`,
  `Semigroup.InfSemigroup.zeroDivisorGraph_set_adj`,
  `Semigroup.InfSemigroup.zeroDivisorGraph_set_isOrthogonal_iff`,
  `Semigroup.InfSemigroup.zeroDivisorGraph_set_hasUniqueComplement`,
  `Semigroup.InfSemigroup.zeroDivisorGraph_set_cliqueNum_eq`,
  `Semigroup.InfSemigroup.natCard_nonZeroZeroDivisors_set`.
- `Semigroup.zeroDivisorGraph_edist_le_three`, `Semigroup.zeroDivisorGraph_preconnected`,
  `Semigroup.zeroDivisorGraph_connected`, `Semigroup.zeroDivisorGraph_ediam_le_three`,
  `Semigroup.zeroDivisorGraph_diam_le_three`,
  `Semigroup.exists_neighborSet_union_subset_closedNeighborSet`.
- `Semigroup.NonUnitalPowerset`, `Semigroup.nonUnitalPowersetZeroDivisorGraphIso`,
  `Semigroup.nonUnitalPowerset_no_identity`.

## References

* Anagha Khiste, Ganesh Tarte, Vinayak Joshi, *A Proof of the Conjecture on complemented
  zero-divisor graphs of semigroups*, arXiv:2604.15535 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Zero Divisors and Zero-Divisor Graphs of Semigroups with Zero -/

namespace Semigroup

section ZeroDivisorSets

variable {S : Type*} [SemigroupWithZero S]

variable (S) in
/-- The set $Z(S) = \{a \in S \mid \exists b \ne 0,\; a b = 0\}$ of zero divisors of `S`. -/
@[expose] def zeroDivisors : Set S :=
  {a : S | ∃ b ≠ 0, a * b = 0}

variable (S) in
/-- Definitional expansion of `Semigroup.zeroDivisors`. -/
theorem zeroDivisors_def : Semigroup.zeroDivisors S = {a : S | ∃ b ≠ 0, a * b = 0} :=
  rfl

/-- Membership characterization for `Semigroup.zeroDivisors`. -/
@[simp, grind =]
theorem mem_zeroDivisors_iff {a : S} :
    a ∈ Semigroup.zeroDivisors S ↔ ∃ b ≠ 0, a * b = 0 :=
  Iff.rfl

variable (S) in
/-- The set $Z^*(S) = \{a \in S \mid a \ne 0 \wedge \exists b \ne 0,\; a b = 0\}$ of nonzero
zero divisors of `S`. -/
@[expose] def nonZeroZeroDivisors : Set S :=
  {a : S | a ≠ 0 ∧ ∃ b ≠ 0, a * b = 0}

variable (S) in
/-- Definitional expansion of `Semigroup.nonZeroZeroDivisors`. -/
theorem nonZeroZeroDivisors_def :
    Semigroup.nonZeroZeroDivisors S = {a : S | a ≠ 0 ∧ ∃ b ≠ 0, a * b = 0} :=
  rfl

/-- Membership characterization for `Semigroup.nonZeroZeroDivisors`. -/
@[simp, grind =]
theorem mem_nonZeroZeroDivisors_iff {a : S} :
    a ∈ Semigroup.nonZeroZeroDivisors S ↔ a ≠ 0 ∧ ∃ b ≠ 0, a * b = 0 :=
  Iff.rfl

/-- Characterization of `Semigroup.nonZeroZeroDivisors` via `Semigroup.zeroDivisors`. -/
theorem mem_nonZeroZeroDivisors_iff_mem_zeroDivisors {a : S} :
    a ∈ Semigroup.nonZeroZeroDivisors S ↔ a ≠ 0 ∧ a ∈ Semigroup.zeroDivisors S :=
  Iff.rfl

/-- Every nonzero zero divisor is a zero divisor: `Z^*(S) ⊆ Z(S)`. -/
theorem nonZeroZeroDivisors_subset_zeroDivisors :
    Semigroup.nonZeroZeroDivisors S ⊆ Semigroup.zeroDivisors S :=
  fun _ h ↦ h.2

/-- The nonzero zero divisors form `Z(S) \ {0}`. -/
theorem nonZeroZeroDivisors_eq_diff_zero :
    Semigroup.nonZeroZeroDivisors S = Semigroup.zeroDivisors S \ {0} := by
  ext a; simp [and_comm]

/-- `0 ∈ Z(S)` if and only if `S` is nontrivial. -/
theorem zero_mem_zeroDivisors_iff : (0 : S) ∈ Semigroup.zeroDivisors S ↔ Nontrivial S := by
  rw [mem_zeroDivisors_iff, nontrivial_iff_exists_ne (0 : S)]
  simp

/-- In a nontrivial semigroup with zero `S`, `0 ∈ Z(S)`. -/
theorem zero_mem_zeroDivisors [Nontrivial S] : (0 : S) ∈ Semigroup.zeroDivisors S :=
  zero_mem_zeroDivisors_iff.mpr ‹_›

/-- In a subsingleton semigroup with zero `S`, `Z(S) = ∅`. -/
@[simp]
theorem zeroDivisors_of_subsingleton [Subsingleton S] : Semigroup.zeroDivisors S = ∅ := by
  ext a; simp [Subsingleton.elim _ (0 : S)]

/-- Ideal absorption on the left: `r ∈ Z(S) → a * r ∈ Z(S)`. -/
theorem mul_mem_zeroDivisors_left {r : S} (a : S) (hr : r ∈ Semigroup.zeroDivisors S) :
    a * r ∈ Semigroup.zeroDivisors S := by
  obtain ⟨b, hb0, hrb⟩ := hr
  exact ⟨b, hb0, by rw [mul_assoc, hrb, mul_zero]⟩

/-- Helper constructor for `Semigroup.nonZeroZeroDivisors` from `a ≠ 0`, `b ≠ 0`,
`a * b = 0`. -/
theorem mem_nonZeroZeroDivisors_of_mul_eq_zero {a b : S} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a * b = 0) : a ∈ Semigroup.nonZeroZeroDivisors S :=
  ⟨ha, b, hb, hab⟩

/-- `Semigroup.nonZeroZeroDivisors S` is empty iff `NoZeroDivisors S` holds. -/
theorem isEmpty_nonZeroZeroDivisors_iff :
    IsEmpty (Semigroup.nonZeroZeroDivisors S) ↔ NoZeroDivisors S := by
  rw [Set.isEmpty_coe_sort, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ⟨fun {a b} hab ↦ by_contra fun hn ↦ ?_⟩,
    fun h a ⟨ha0, b, hb0, hab⟩ ↦ ?_⟩
  · push Not at hn
    exact h _ ⟨hn.1, b, hn.2, hab⟩
  · rcases eq_zero_or_eq_zero_of_mul_eq_zero hab with ha | hb
    · exact ha0 ha
    · exact hb0 hb

end ZeroDivisorSets

section ZeroDivisorGraph

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

/-- Ideal absorption on the right: `r ∈ Z(S) → r * a ∈ Z(S)`. -/
theorem mul_mem_zeroDivisors_right {r : S} (a : S) (hr : r ∈ Semigroup.zeroDivisors S) :
    r * a ∈ Semigroup.zeroDivisors S :=
  mul_comm' r a ▸ mul_mem_zeroDivisors_left a hr

variable (S) in
/-- The Anderson–Livingston–DeMeyer zero-divisor graph `G(S)` on
`Semigroup.nonZeroZeroDivisors S`, where distinct `x ≠ y` are adjacent iff `x * y = 0`. -/
@[expose] def zeroDivisorGraph : SimpleGraph (Semigroup.nonZeroZeroDivisors S) where
  Adj x y := x ≠ y ∧ x.val * y.val = 0
  symm := ⟨fun x y ⟨hne, hmul⟩ ↦ ⟨hne.symm, mul_comm' x.val y.val ▸ hmul⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

variable (S) in
/-- Definitional expansion of `Semigroup.zeroDivisorGraph`. -/
theorem zeroDivisorGraph_def (x y : Semigroup.nonZeroZeroDivisors S) :
    (Semigroup.zeroDivisorGraph S).Adj x y = (x ≠ y ∧ x.val * y.val = 0) :=
  rfl

/-- Logical characterization of adjacency in `Semigroup.zeroDivisorGraph S`. -/
@[simp, grind =]
theorem zeroDivisorGraph_adj {x y : Semigroup.nonZeroZeroDivisors S} :
    (Semigroup.zeroDivisorGraph S).Adj x y ↔ x ≠ y ∧ x.val * y.val = 0 :=
  Iff.rfl

/-- Adjacency in `Semigroup.zeroDivisorGraph S` in terms of distinct underlying elements. -/
theorem zeroDivisorGraph_adj_iff_val_ne {x y : Semigroup.nonZeroZeroDivisors S} :
    (Semigroup.zeroDivisorGraph S).Adj x y ↔ x.val ≠ y.val ∧ x.val * y.val = 0 := by
  rw [zeroDivisorGraph_adj, ne_eq, Subtype.ext_iff]

variable (S) in
/-- Decidability of adjacency in `Semigroup.zeroDivisorGraph S` when `[DecidableEq S]`. -/
instance instDecidableRelZeroDivisorGraphAdj [DecidableEq S] :
    DecidableRel (Semigroup.zeroDivisorGraph S).Adj := fun _ _ ↦
  inferInstanceAs <| Decidable (_ ∧ _)

end ZeroDivisorGraph

end Semigroup

namespace MulEquiv

section SemigroupWithZero

variable {S T : Type*} [SemigroupWithZero S] [SemigroupWithZero T]

/-- Any multiplicative equivalence between semigroups with zero automatically preserves `0`. -/
theorem map_zero_of_semigroupWithZero (e : S ≃* T) : e (0 : S) = 0 := by
  calc
    e 0 = e (0 * e.symm 0) := by rw [zero_mul]
    _ = e 0 * e (e.symm 0) := map_mul e 0 (e.symm 0)
    _ = e 0 * 0 := by rw [e.apply_symm_apply]
    _ = 0 := mul_zero (e 0)

/-- Multiplicative equivalences preserve zero divisors in semigroups with zero. -/
theorem mem_zeroDivisors_semigroup_iff (e : S ≃* T) {a : S} :
    e a ∈ Semigroup.zeroDivisors T ↔ a ∈ Semigroup.zeroDivisors S := by
  simp only [Semigroup.mem_zeroDivisors_iff]
  refine ⟨fun ⟨b, hb0, hmul⟩ ↦ ⟨e.symm b, ?_, ?_⟩,
    fun ⟨b, hb0, hmul⟩ ↦ ⟨e b, ?_, ?_⟩⟩
  · intro h0
    apply hb0
    simpa [map_zero_of_semigroupWithZero] using congrArg e h0
  · apply e.injective
    rw [map_mul, e.apply_symm_apply, hmul, map_zero_of_semigroupWithZero]
  · intro h0
    exact hb0 (e.injective (h0.trans (map_zero_of_semigroupWithZero e).symm))
  · rw [← map_mul, hmul, map_zero_of_semigroupWithZero]

/-- Multiplicative equivalences preserve nonzero zero divisors in semigroups with zero. -/
theorem mem_nonZeroZeroDivisors_semigroup_iff (e : S ≃* T) {a : S} :
    e a ∈ Semigroup.nonZeroZeroDivisors T ↔ a ∈ Semigroup.nonZeroZeroDivisors S := by
  rw [Semigroup.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors,
    Semigroup.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors, e.mem_zeroDivisors_semigroup_iff]
  refine and_congr_left fun _ ↦ ⟨fun hne ha0 ↦ hne (ha0 ▸ map_zero_of_semigroupWithZero e),
    fun hne he0 ↦ hne (e.injective (he0.trans (map_zero_of_semigroupWithZero e).symm))⟩

end SemigroupWithZero

section Commutative

variable {S T U : Type*} [SemigroupWithZero S] [IsMulCommutative S]
  [SemigroupWithZero T] [IsMulCommutative T] [SemigroupWithZero U] [IsMulCommutative U]

/-- A semigroup isomorphism `e : S ≃* T` induces a graph isomorphism between
`Semigroup.zeroDivisorGraph S` and `Semigroup.zeroDivisorGraph T`. -/
@[expose] def semigroupZeroDivisorGraphIso (e : S ≃* T) :
    Semigroup.zeroDivisorGraph S ≃g Semigroup.zeroDivisorGraph T where
  toFun x := ⟨e x.val, e.mem_nonZeroZeroDivisors_semigroup_iff.mpr x.property⟩
  invFun y := ⟨e.symm y.val, e.symm.mem_nonZeroZeroDivisors_semigroup_iff.mpr y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' {x y} := by
    change (Semigroup.zeroDivisorGraph T).Adj ⟨e x.val, _⟩ ⟨e y.val, _⟩ ↔ _
    rw [Semigroup.zeroDivisorGraph_adj_iff_val_ne, Semigroup.zeroDivisorGraph_adj_iff_val_ne,
      ← map_mul, e.injective.ne_iff]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ e.injective ?_, fun h ↦ ?_⟩
    · rw [h, map_zero_of_semigroupWithZero]
    · rw [h, map_zero_of_semigroupWithZero]

/-- Evaluation of `MulEquiv.semigroupZeroDivisorGraphIso`. -/
@[simp]
theorem semigroupZeroDivisorGraphIso_apply (e : S ≃* T)
    (x : Semigroup.nonZeroZeroDivisors S) :
    e.semigroupZeroDivisorGraphIso x =
      ⟨e x.val, e.mem_nonZeroZeroDivisors_semigroup_iff.mpr x.property⟩ :=
  rfl

/-- Inverse evaluation of `MulEquiv.semigroupZeroDivisorGraphIso`. -/
@[simp]
theorem semigroupZeroDivisorGraphIso_symm_apply (e : S ≃* T)
    (y : Semigroup.nonZeroZeroDivisors T) :
    e.semigroupZeroDivisorGraphIso.symm y =
      ⟨e.symm y.val, e.symm.mem_nonZeroZeroDivisors_semigroup_iff.mpr y.property⟩ :=
  rfl

/-- The identity equivalence induces the identity zero-divisor graph isomorphism. -/
@[simp]
theorem semigroupZeroDivisorGraphIso_refl :
    (MulEquiv.refl S).semigroupZeroDivisorGraphIso = SimpleGraph.Iso.refl := by
  ext; rfl

/-- Symmetry compatibility for `MulEquiv.semigroupZeroDivisorGraphIso`. -/
theorem semigroupZeroDivisorGraphIso_symm (e : S ≃* T) :
    e.semigroupZeroDivisorGraphIso.symm = e.symm.semigroupZeroDivisorGraphIso := by
  ext; rfl

/-- Composition compatibility for `MulEquiv.semigroupZeroDivisorGraphIso`. -/
theorem semigroupZeroDivisorGraphIso_trans (e₁ : S ≃* T) (e₂ : T ≃* U) :
    (e₁.trans e₂).semigroupZeroDivisorGraphIso =
      e₁.semigroupZeroDivisorGraphIso.trans e₂.semigroupZeroDivisorGraphIso := by
  ext; rfl

end Commutative

end MulEquiv

/-! ### 2. Nonempty `Finset` Products in Commutative Semigroups -/

namespace Semigroup

section FinsetProd

variable {S ι : Type*}

/-- Product $\prod_{i \in s} f(i)$ over a nonempty `Finset ι` in a commutative semigroup `S`
without requiring a multiplicative identity element. -/
@[expose] noncomputable def finsetProd [Semigroup S] [IsMulCommutative S] (f : ι → S)
    (s : Finset ι) (hs : s.Nonempty) : S :=
  let _ : CommSemigroup S := { mul_comm := mul_comm' }
  WithOne.recOneCoe (motive := fun _ ↦ S) (f hs.choose) id (∏ i ∈ s, (f i : WithOne S))

/-- Definitional expansion of `Semigroup.finsetProd`. -/
theorem finsetProd_def [Semigroup S] [IsMulCommutative S] (f : ι → S) (s : Finset ι)
    (hs : s.Nonempty) :
    finsetProd f s hs =
      let _ : CommSemigroup S := { mul_comm := mul_comm' }
      WithOne.recOneCoe (motive := fun _ ↦ S) (f hs.choose) id (∏ i ∈ s, (f i : WithOne S)) :=
  rfl

private lemma coe_finsetProd [Semigroup S] [IsMulCommutative S] (f : ι → S) (s : Finset ι)
    (hs : s.Nonempty) :
    WithOne.coe (finsetProd f s hs) =
      let _ : CommSemigroup S := { mul_comm := mul_comm' }
      ∏ i ∈ s, WithOne.coe (f i) := by
  classical
  let _ : CommSemigroup S := { mul_comm := mul_comm' }
  have hex : ∃ a : S, (∏ i ∈ s, WithOne.coe (f i)) = WithOne.coe a := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton x => exact ⟨f x, by simp⟩
    | cons x t _ ht ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨f x * a, by rw [Finset.prod_cons, ha, WithOne.coe_mul]⟩
  obtain ⟨a, ha⟩ := hex
  simp only [finsetProd, ha, WithOne.recOneCoe_coe, id_eq]

private lemma finset_eq_singleton_of_erase_empty [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (he : s.erase i = ∅) : s = {i} := by
  ext j
  simp only [Finset.mem_singleton]
  by_cases hji : j = i
  · simp [hji, hi]
  · have hj : j ∉ s.erase i := he ▸ Finset.notMem_empty j
    simp only [Finset.mem_erase, ne_eq, hji, not_false_eq_true, true_and] at hj
    exact iff_of_false hj hji

/-- Product over a singleton finset. -/
@[simp, grind =]
theorem finsetProd_singleton [Semigroup S] [IsMulCommutative S] (f : ι → S) (i : ι) :
    finsetProd f {i} (Finset.singleton_nonempty i) = f i := by
  classical
  apply WithOne.coe_injective
  let _ : CommSemigroup S := { mul_comm := mul_comm' }
  rw [coe_finsetProd, Finset.prod_singleton]

/-- Inserting a fresh index into `Semigroup.finsetProd`. -/
theorem finsetProd_insert_of_notMem [Semigroup S] [IsMulCommutative S] [DecidableEq ι]
    (f : ι → S) {s : Finset ι} (hs : s.Nonempty) {i : ι} (hi : i ∉ s) :
    finsetProd f (insert i s) (s.insert_nonempty i) = f i * finsetProd f s hs := by
  classical
  apply WithOne.coe_injective
  let _ : CommSemigroup S := { mul_comm := mul_comm' }
  rw [WithOne.coe_mul, coe_finsetProd, coe_finsetProd, Finset.prod_insert hi]

/-- Congruence of `Semigroup.finsetProd` on equal functions over the same finset. -/
theorem finsetProd_congr [Semigroup S] [IsMulCommutative S] {s t : Finset ι}
    (hst : s = t) (hs : s.Nonempty) (ht : t.Nonempty) {f g : ι → S}
    (hfg : ∀ i ∈ t, f i = g i) :
    finsetProd f s hs = finsetProd g t ht := by
  classical
  apply WithOne.coe_injective
  let _ : CommSemigroup S := { mul_comm := mul_comm' }
  rw [coe_finsetProd, coe_finsetProd]
  subst hst
  exact Finset.prod_congr rfl fun i hi ↦ congrArg WithOne.coe (hfg i hi)

/-- Product over a disjoint union of two nonempty finsets. -/
theorem finsetProd_union_disjoint [Semigroup S] [IsMulCommutative S] [DecidableEq ι]
    (f : ι → S) {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty) (hdj : Disjoint s t) :
    finsetProd f (s ∪ t) (hs.mono Finset.subset_union_left) =
      finsetProd f s hs * finsetProd f t ht := by
  classical
  apply WithOne.coe_injective
  let _ : CommSemigroup S := { mul_comm := mul_comm' }
  rw [WithOne.coe_mul, coe_finsetProd, coe_finsetProd, coe_finsetProd, Finset.prod_union hdj]

/-- Splitting off one factor from a finset product when at least two elements lie in `s`. -/
theorem finsetProd_erase_mul [Semigroup S] [IsMulCommutative S] [DecidableEq ι]
    (f : ι → S) {s : Finset ι} {i : ι} (hi : i ∈ s) (he : (s.erase i).Nonempty) :
    finsetProd f s ⟨i, hi⟩ = f i * finsetProd f (s.erase i) he := by
  have hi' : i ∉ s.erase i := Finset.notMem_erase i s
  simpa only [Finset.insert_erase hi] using finsetProd_insert_of_notMem f he hi'

/-- Multiplying an idempotent factor back into `finsetProd` leaves the product unchanged. -/
theorem finsetProd_mul_singleton_of_isIdempotentElem [Semigroup S] [IsMulCommutative S]
    (f : ι → S) {s : Finset ι} {i : ι} (hi : i ∈ s) (hidem : f i * f i = f i) :
    finsetProd f s ⟨i, hi⟩ * f i = finsetProd f s ⟨i, hi⟩ := by
  classical
  by_cases he : (s.erase i).Nonempty
  · rw [finsetProd_erase_mul f hi he, mul_comm' (f i) (finsetProd f (s.erase i) he),
      mul_assoc, hidem, mul_comm']
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    have hs_eq := finset_eq_singleton_of_erase_empty hi he
    subst hs_eq
    simpa only [finsetProd_singleton] using hidem

/-- For idempotent elements `f i`, multiplying `finsetProd f s` by `f i` yields
`finsetProd f (insert i s)`. -/
theorem finsetProd_mul_singleton_idem [Semigroup S] [IsMulCommutative S] [DecidableEq ι]
    (f : ι → S) {s : Finset ι} (hs : s.Nonempty) (i : ι) (hidem : f i * f i = f i) :
    finsetProd f s hs * f i = finsetProd f (insert i s) (s.insert_nonempty i) := by
  by_cases hi : i ∈ s
  · rw [finsetProd_mul_singleton_of_isIdempotentElem f hi hidem]
    exact finsetProd_congr (Finset.insert_eq_of_mem hi).symm hs (s.insert_nonempty i)
      fun _ _ ↦ rfl
  · rw [finsetProd_insert_of_notMem f hs hi, mul_comm']

/-- For idempotent factors `f i * f i = f i`, `finsetProd` over `s ∪ t` equals the product of
`finsetProd` over `s` and `t` even when `s` and `t` overlap. -/
theorem finsetProd_mul_finsetProd_of_idem [Semigroup S] [IsMulCommutative S] [DecidableEq ι]
    (f : ι → S) {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty)
    (hidem : ∀ i ∈ t, f i * f i = f i) :
    finsetProd f s hs * finsetProd f t ht =
      finsetProd f (s ∪ t) (hs.mono Finset.subset_union_left) := by
  induction ht using Finset.Nonempty.cons_induction generalizing s with
  | singleton x =>
    rw [finsetProd_singleton, finsetProd_mul_singleton_idem f hs x
      (hidem x (Finset.mem_singleton_self x))]
    exact finsetProd_congr (by ext y; simp [Finset.mem_insert]) _ _ fun _ _ ↦ rfl
  | cons x t' hxt ht' ih =>
    have hid_x : f x * f x = f x := hidem x (Finset.mem_cons_self x t')
    have hid_t' : ∀ i ∈ t', f i * f i = f i := fun i hi ↦ hidem i (Finset.mem_cons_of_mem hi)
    have hcons : finsetProd f (Finset.cons x t' hxt) (Finset.cons_nonempty hxt) =
        f x * finsetProd f t' ht' := by
      simpa only [Finset.cons_eq_insert] using finsetProd_insert_of_notMem f ht' hxt
    rw [hcons, ← mul_assoc, finsetProd_mul_singleton_idem f hs x hid_x,
      ih (s.insert_nonempty x) hid_t']
    refine finsetProd_congr ?_ _ _ fun _ _ ↦ rfl
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_cons]
    tauto

/-- Absorption into `finsetProd`: if `a * f i = a` for every `i ∈ s`, then
`a * finsetProd = a`. -/
theorem mul_finsetProd_eq_self [Semigroup S] [IsMulCommutative S]
    {a : S} {f : ι → S} {s : Finset ι} (hs : s.Nonempty) (habs : ∀ i ∈ s, a * f i = a) :
    a * finsetProd f s hs = a := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x =>
    rw [finsetProd_singleton]
    exact habs x (Finset.mem_singleton_self x)
  | cons x t hxt ht ih =>
    have hcons : finsetProd f (Finset.cons x t hxt) (Finset.cons_nonempty hxt) =
        f x * finsetProd f t ht := by
      simpa only [Finset.cons_eq_insert] using finsetProd_insert_of_notMem f ht hxt
    rw [hcons, ← mul_assoc, habs x (Finset.mem_cons_self x t)]
    exact ih fun i hi ↦ habs i (Finset.mem_cons_of_mem hi)

/-- Zero-factor annihilation: if `a * f i = 0` for some `i ∈ s`, then
`a * finsetProd f s hs = 0`. -/
theorem mul_finsetProd_eq_zero_of_mem [SemigroupWithZero S] [IsMulCommutative S]
    {a : S} {f : ι → S} {s : Finset ι} (hs : s.Nonempty) {i : ι} (hi : i ∈ s)
    (hz : a * f i = 0) :
    a * finsetProd f s hs = 0 := by
  classical
  by_cases he : (s.erase i).Nonempty
  · rw [finsetProd_erase_mul f hi he, ← mul_assoc, hz, zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    have hs_eq := finset_eq_singleton_of_erase_empty hi he
    subst hs_eq
    simpa only [finsetProd_singleton] using hz

/-- If some factor `f i = 0` for `i ∈ s`, then `finsetProd f s hs = 0`. -/
theorem finsetProd_eq_zero_of_mem [SemigroupWithZero S] [IsMulCommutative S]
    {f : ι → S} {s : Finset ι} (hs : s.Nonempty) {i : ι} (hi : i ∈ s) (hz : f i = 0) :
    finsetProd f s hs = 0 := by
  classical
  by_cases he : (s.erase i).Nonempty
  · rw [finsetProd_erase_mul f hi he, hz, zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    have hs_eq := finset_eq_singleton_of_erase_empty hi he
    subst hs_eq
    simpa only [finsetProd_singleton] using hz

end FinsetProd

end Semigroup

/-! ### 3. Zero/One Extensions of `Semigroup.InfSemigroup` and the Power-Set Semigroup -/

namespace Semigroup.InfSemigroup

/-- `Finite` instance for `Semigroup.InfSemigroup Y` when `Finite Y`. -/
@[expose] instance instFiniteInfSemigroup {Y : Type*} [Finite Y] : Finite (InfSemigroup Y) :=
  Finite.of_injective InfSemigroup.val fun _ _ h ↦ InfSemigroup.ext h

/-- Zero element `0 = ⟨⊥⟩` on `Semigroup.InfSemigroup Y` when `[Bot Y]`. -/
instance instZero {Y : Type*} [Bot Y] : Zero (InfSemigroup Y) := ⟨⟨⊥⟩⟩

/-- Identity element `1 = ⟨⊤⟩` on `Semigroup.InfSemigroup Y` when `[Top Y]`. -/
instance instOne {Y : Type*} [Top Y] : One (InfSemigroup Y) := ⟨⟨⊤⟩⟩

/-- The underlying value of `0 : InfSemigroup Y` is `⊥`. -/
@[simp, grind =] lemma zero_val {Y : Type*} [Bot Y] : (0 : InfSemigroup Y).val = ⊥ := rfl

/-- The underlying value of `1 : InfSemigroup Y` is `⊤`. -/
@[simp, grind =] lemma one_val {Y : Type*} [Top Y] : (1 : InfSemigroup Y).val = ⊤ := rfl

/-- `SemigroupWithZero` structure on `InfSemigroup Y` for a meet-semilattice with bottom. -/
instance instSemigroupWithZero {Y : Type*} [SemilatticeInf Y] [OrderBot Y] :
    SemigroupWithZero (InfSemigroup Y) where
  toSemigroup := instCommSemigroup.toSemigroup
  toZero := instZero
  zero_mul a := InfSemigroup.ext (bot_inf_eq a.val)
  mul_zero a := InfSemigroup.ext (inf_bot_eq a.val)

/-- `CommMonoid` structure on `InfSemigroup Y` for a meet-semilattice with top. -/
instance instCommMonoid {Y : Type*} [SemilatticeInf Y] [OrderTop Y] :
    CommMonoid (InfSemigroup Y) where
  toCommSemigroup := instCommSemigroup
  toOne := instOne
  one_mul a := InfSemigroup.ext (top_inf_eq a.val)
  mul_one a := InfSemigroup.ext (inf_top_eq a.val)

/-- `CommMonoidWithZero` structure on `InfSemigroup Y` for a bounded meet-semilattice. -/
instance instCommMonoidWithZero {Y : Type*} [SemilatticeInf Y] [OrderBot Y] [OrderTop Y] :
    CommMonoidWithZero (InfSemigroup Y) where
  toCommMonoid := instCommMonoid
  toZero := instZero
  zero_mul a := InfSemigroup.ext (bot_inf_eq a.val)
  mul_zero a := InfSemigroup.ext (inf_bot_eq a.val)

section PowerSet

variable {X : Type*}

/-- Every element of `InfSemigroup (Set X)` is either `0`, `1`, or a nonzero zero divisor. -/
theorem eq_zero_or_one_or_mem_nonZeroZeroDivisors_set (A : InfSemigroup (Set X)) :
    A = 0 ∨ A = 1 ∨ A ∈ Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X)) := by
  by_cases h0 : A = 0
  · exact Or.inl h0
  by_cases h1 : A = 1
  · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr ⟨h0, ⟨A.valᶜ⟩, ?_, InfSemigroup.ext (Set.inter_compl_self A.val)⟩)
  intro hcompl
  apply h1
  apply InfSemigroup.ext
  have hc : A.valᶜ = ∅ := congrArg InfSemigroup.val hcompl
  rwa [Set.compl_empty_iff] at hc

/-- In `InfSemigroup (Set X)`, nonzero zero divisors are proper nonempty subsets of `X`. -/
@[grind =]
theorem mem_nonZeroZeroDivisors_set_iff {A : InfSemigroup (Set X)} :
    A ∈ Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X)) ↔
      A.val.Nonempty ∧ A.val ≠ Set.univ := by
  refine ⟨fun ⟨hA0, B, hB0, hmul⟩ ↦ ?_, fun ⟨hne, hnu⟩ ↦ ?_⟩
  · refine ⟨Set.ne_empty_iff_nonempty.mp fun he ↦ hA0 (InfSemigroup.ext he),
      fun hu ↦ hB0 ?_⟩
    apply InfSemigroup.ext
    have hmul' : A.val ∩ B.val = ∅ := congrArg InfSemigroup.val hmul
    simpa [hu] using hmul'
  · refine ⟨fun h0 ↦ hne.ne_empty (congrArg InfSemigroup.val h0),
      ⟨A.valᶜ⟩, fun hc ↦ hnu ?_, InfSemigroup.ext (Set.inter_compl_self A.val)⟩
    have hc' : A.valᶜ = ∅ := congrArg InfSemigroup.val hc
    rwa [Set.compl_empty_iff] at hc'

/-- Adjacent vertices in `Semigroup.zeroDivisorGraph (InfSemigroup (Set X))` correspond to
disjoint subsets. -/
@[grind =]
theorem zeroDivisorGraph_set_adj
    {u v : Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X))} :
    (Semigroup.zeroDivisorGraph (InfSemigroup (Set X))).Adj u v ↔
      Disjoint u.val.val v.val.val := by
  rw [Semigroup.zeroDivisorGraph_adj, Set.disjoint_iff_inter_eq_empty]
  refine ⟨fun ⟨_, hmul⟩ ↦ congrArg InfSemigroup.val hmul,
    fun hinter ↦ ⟨?_, InfSemigroup.ext hinter⟩⟩
  rintro rfl
  have hu : u.val.val.Nonempty := (mem_nonZeroZeroDivisors_set_iff.mp u.property).1
  rw [Set.inter_self] at hinter
  exact hu.ne_empty hinter

/-- Two vertices `u, v` in `Semigroup.zeroDivisorGraph (InfSemigroup (Set X))` are orthogonal iff
`v.1.val = (u.1.val)ᶜ`. -/
@[simp, grind =]
theorem zeroDivisorGraph_set_isOrthogonal_iff
    {u v : Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X))} :
    (Semigroup.zeroDivisorGraph (InfSemigroup (Set X))).IsOrthogonal u v ↔
      v.val.val = (u.val.val)ᶜ := by
  rw [SimpleGraph.isOrthogonal_iff, zeroDivisorGraph_set_adj]
  refine ⟨fun ⟨hdj, hno⟩ ↦ ?_, fun hcomp ↦ ⟨?_, fun w ⟨huw, hvw⟩ ↦ ?_⟩⟩
  · ext x
    refine ⟨fun hxv ↦ Set.disjoint_right.mp hdj hxv, fun hxu ↦ by_contra fun hxv ↦ ?_⟩
    let S : Set X := {x}
    have hS_ne : S.Nonempty := Set.singleton_nonempty x
    have hS_nu : S ≠ Set.univ := fun hu ↦ by
      obtain ⟨y, hy⟩ := (mem_nonZeroZeroDivisors_set_iff.mp u.property).1
      have hyS : y ∈ ({x} : Set X) := (Set.ext_iff.mp hu y).mpr (Set.mem_univ y)
      exact hxu (Set.mem_singleton_iff.mp hyS ▸ hy)
    let w : Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X)) :=
      ⟨⟨S⟩, mem_nonZeroZeroDivisors_set_iff.mpr ⟨hS_ne, hS_nu⟩⟩
    apply hno w
    rw [zeroDivisorGraph_set_adj, zeroDivisorGraph_set_adj, Set.disjoint_singleton_right,
      Set.disjoint_singleton_right]
    exact ⟨hxu, hxv⟩
  · rw [hcomp]
    exact disjoint_compl_right
  · rw [zeroDivisorGraph_set_adj] at huw hvw
    rw [hcomp] at hvw
    obtain ⟨x, hx⟩ := (mem_nonZeroZeroDivisors_set_iff.mp w.property).1
    have h1 : x ∉ u.val.val := Set.disjoint_right.mp huw hx
    have h2 : x ∈ u.val.val := by simpa using Set.disjoint_right.mp hvw hx
    exact h1 h2

/-- Every vertex of `Semigroup.zeroDivisorGraph (InfSemigroup (Set X))` has a unique complement,
for an arbitrary type `X` (finite or infinite). -/
theorem zeroDivisorGraph_set_hasUniqueComplement (X : Type*) :
    (Semigroup.zeroDivisorGraph (InfSemigroup (Set X))).HasUniqueComplement := by
  intro u
  obtain ⟨hne, hnu⟩ := mem_nonZeroZeroDivisors_set_iff.mp u.property
  have hc_ne : (u.val.val)ᶜ.Nonempty := Set.nonempty_compl.mpr hnu
  have hc_nu : (u.val.val)ᶜ ≠ Set.univ := fun h ↦
    hne.ne_empty (compl_compl u.val.val ▸ h ▸ Set.compl_univ)
  refine ⟨⟨⟨u.val.valᶜ⟩, mem_nonZeroZeroDivisors_set_iff.mpr ⟨hc_ne, hc_nu⟩⟩, ?_,
    fun v hv ↦ ?_⟩
  · dsimp only
    rw [zeroDivisorGraph_set_isOrthogonal_iff]
  · dsimp only at hv
    rw [zeroDivisorGraph_set_isOrthogonal_iff] at hv
    exact Subtype.ext (InfSemigroup.ext hv)

/-- `Semigroup.zeroDivisorGraph (InfSemigroup (Set X))` is uniquely complemented. -/
theorem zeroDivisorGraph_set_isUniquelyComplemented (X : Type*) :
    (Semigroup.zeroDivisorGraph (InfSemigroup (Set X))).IsUniquelyComplemented :=
  (zeroDivisorGraph_set_hasUniqueComplement X).isUniquelyComplemented

/-- `Semigroup.zeroDivisorGraph (InfSemigroup (Set X))` is complemented. -/
theorem zeroDivisorGraph_set_isComplemented (X : Type*) :
    (Semigroup.zeroDivisorGraph (InfSemigroup (Set X))).IsComplemented :=
  (zeroDivisorGraph_set_hasUniqueComplement X).isComplemented

/-- Cardinality of the vertex set of `Semigroup.zeroDivisorGraph (InfSemigroup (Set X))` for
finite `X`. -/
theorem natCard_nonZeroZeroDivisors_set (X : Type*) [Finite X] :
    Nat.card (Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X))) = 2 ^ Nat.card X - 2 := by
  classical
  by_cases hX : Nonempty X
  · let _ : Fintype X := Fintype.ofFinite X
    let e : Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X)) ≃
        {s : Finset X // s.Nonempty ∧ s ≠ Finset.univ} :=
      { toFun := fun u ↦ ⟨u.val.val.toFinset, by
          obtain ⟨hne, hnu⟩ := mem_nonZeroZeroDivisors_set_iff.mp u.property
          refine ⟨by simpa [Set.toFinset_nonempty] using hne, fun hu ↦ hnu ?_⟩
          ext x
          simpa using (Finset.ext_iff.mp hu x).mpr (Finset.mem_univ x)⟩
        invFun := fun s ↦ ⟨⟨(s.val : Set X)⟩, mem_nonZeroZeroDivisors_set_iff.mpr
          ⟨Finset.coe_nonempty.mpr s.property.1, fun hu ↦ s.property.2 <| Finset.coe_injective <| by
            simpa using hu⟩⟩
        left_inv := fun u ↦ Subtype.ext (InfSemigroup.ext (by ext x; simp))
        right_inv := fun s ↦ Subtype.ext (by ext x; simp) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsplit := Fintype.card_congr
      (Equiv.sumCompl (fun s : Finset X ↦ s.Nonempty ∧ s ≠ Finset.univ)).symm
    rw [Fintype.card_sum, Fintype.card_finset] at hsplit
    have hne0 : (∅ : Finset X) ≠ Finset.univ := fun h ↦
      (Finset.univ_nonempty_iff.mpr hX).ne_empty h.symm
    let ebad : Bool ≃ {s : Finset X // ¬ (s.Nonempty ∧ s ≠ Finset.univ)} :=
      { toFun := fun b ↦ if b then ⟨∅, by simp⟩ else ⟨Finset.univ, by simp⟩
        invFun := fun s ↦ decide (s.val = ∅)
        left_inv := fun b ↦ by cases b <;> simp [hne0.symm]
        right_inv := fun s ↦ Subtype.ext <| by
          have hs := s.property
          simp only [not_and_or, Finset.not_nonempty_iff_eq_empty, not_ne_iff] at hs
          by_cases h0 : s.val = ∅
          · simp [h0]
          · dsimp only
            split_ifs with hc
            · exact absurd (of_decide_eq_true hc) h0
            · exact (hs.resolve_left h0).symm }
    have h2 : Fintype.card {s : Finset X // ¬ (s.Nonempty ∧ s ≠ Finset.univ)} = 2 := by
      simpa using Fintype.card_congr ebad.symm
    omega
  · rw [not_nonempty_iff] at hX
    have hempty : IsEmpty (Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X))) :=
      ⟨fun u ↦
        (mem_nonZeroZeroDivisors_set_iff.mp u.property).1.ne_empty (Subsingleton.elim u.val.val ∅)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.card_eq_zero.mpr (Or.inl hX)]
    norm_num

/-- Clique number of `Semigroup.zeroDivisorGraph (InfSemigroup (Set X))` when `2 ≤ Nat.card X`. -/
theorem zeroDivisorGraph_set_cliqueNum_eq (X : Type*) [Finite X] (hX : 2 ≤ Nat.card X) :
    (Semigroup.zeroDivisorGraph (InfSemigroup (Set X))).cliqueNum = Nat.card X := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at hX ⊢
  let mkSingleton : X → Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X)) := fun x ↦
    ⟨⟨{x}⟩, mem_nonZeroZeroDivisors_set_iff.mpr
      ⟨Set.singleton_nonempty x, fun h ↦ by
        have hmem : ∀ y : X, y ∈ ({x} : Set X) := fun y ↦
          (Set.ext_iff.mp h y).mpr (Set.mem_univ y)
        have hle : Fintype.card X ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
          (hmem a).symm ▸ (hmem b).symm ▸ rfl
        omega⟩⟩
  have hinj : Function.Injective mkSingleton := fun x y h ↦ by
    have hset : ({x} : Set X) = {y} := congrArg (fun u ↦ u.val.val) h
    simpa using (Set.singleton_eq_singleton_iff.mp hset)
  let s : Finset (Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X))) :=
    Finset.univ.map ⟨mkSingleton, hinj⟩
  have hs_clique : (Semigroup.zeroDivisorGraph (InfSemigroup (Set X))).IsNClique
      (Fintype.card X) s := by
    refine ⟨fun u hu v hv huv ↦ ?_, by simp [s]⟩
    rw [Finset.coe_map, Set.mem_image] at hu hv
    rcases hu with ⟨a, _, rfl⟩
    rcases hv with ⟨b, _, rfl⟩
    rw [zeroDivisorGraph_set_adj]
    simp only [mkSingleton]
    exact Set.disjoint_singleton.mpr fun hab ↦ huv (by subst hab; rfl)
  have hbdd :
      ∀ k ∈ {n : ℕ |
          ∃ t, (Semigroup.zeroDivisorGraph (InfSemigroup (Set X))).IsNClique n t},
        k ≤ Fintype.card X := by
    rintro k ⟨t, ht, rfl⟩
    have hchoice : ∀ v ∈ t, ∃ x : X, x ∈ v.val.val := fun v _ ↦
      (mem_nonZeroZeroDivisors_set_iff.mp v.property).1
    choose φ hφ using hchoice
    have hφ_inj : ∀ u (hu : u ∈ t) v (hv : v ∈ t), φ u hu = φ v hv → u = v := by
      intro u hu v hv heq
      by_contra hne
      have hadj := zeroDivisorGraph_set_adj.mp (ht hu hv hne)
      exact Set.disjoint_left.mp hadj (hφ u hu) (heq ▸ hφ v hv)
    let f : t → X := fun u ↦ φ u.val u.property
    have hf_inj : Function.Injective f :=
        fun u v h ↦ Subtype.ext (hφ_inj u.val u.property v.val v.property h)
    simpa using Fintype.card_le_of_injective f hf_inj
  refine le_antisymm (csSup_le ⟨Fintype.card X, s, hs_clique⟩ hbdd) ?_
  exact le_csSup ⟨Fintype.card X, hbdd⟩ ⟨s, hs_clique⟩

/-- When `Nat.card X < 2`, `Semigroup.zeroDivisorGraph (InfSemigroup (Set X))` has empty vertex set
and clique number `0`. -/
theorem zeroDivisorGraph_set_cliqueNum_lt_two (X : Type*) [Finite X] (hX : Nat.card X < 2) :
    (Semigroup.zeroDivisorGraph (InfSemigroup (Set X))).cliqueNum = 0 := by
  have hcard : Nat.card (Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X))) = 0 := by
    rw [natCard_nonZeroZeroDivisors_set]
    have hpow : 2 ^ Nat.card X ≤ 2 :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : Nat.card X ≤ 1)).trans_eq (by norm_num)
    omega
  have hempty : IsEmpty (Semigroup.nonZeroZeroDivisors (InfSemigroup (Set X))) :=
    (Nat.card_eq_zero.mp hcard).resolve_right (@Finite.not_infinite _ Subtype.finite)
  exact SimpleGraph.cliqueNum_of_isEmpty _

end PowerSet

end Semigroup.InfSemigroup

namespace Equiv

/-- Any bijection `e : X ≃ Y` induces a multiplicative isomorphism between the power-set
intersection semigroups `InfSemigroup (Set X)` and `InfSemigroup (Set Y)`. -/
@[expose] def infSemigroupSetMulEquiv {X Y : Type*} (e : X ≃ Y) :
    Semigroup.InfSemigroup (Set X) ≃* Semigroup.InfSemigroup (Set Y) where
  toFun A := ⟨e '' A.val⟩
  invFun B := ⟨e.symm '' B.val⟩
  left_inv A := Semigroup.InfSemigroup.ext (by ext x; simp)
  right_inv B := Semigroup.InfSemigroup.ext (by ext y; simp)
  map_mul' A B := Semigroup.InfSemigroup.ext (Set.image_inter e.injective)

/-- Forward evaluation of `Equiv.infSemigroupSetMulEquiv`. -/
@[simp]
theorem infSemigroupSetMulEquiv_apply_val {X Y : Type*} (e : X ≃ Y)
    (A : Semigroup.InfSemigroup (Set X)) :
    (e.infSemigroupSetMulEquiv A).val = e '' A.val :=
  rfl

/-- Inverse evaluation of `Equiv.infSemigroupSetMulEquiv`. -/
@[simp]
theorem infSemigroupSetMulEquiv_symm_apply_val {X Y : Type*} (e : X ≃ Y)
    (B : Semigroup.InfSemigroup (Set Y)) :
    (e.infSemigroupSetMulEquiv.symm B).val = e.symm '' B.val :=
  rfl

end Equiv

/-! ### 4. DeMeyer–DeMeyer Connectivity, Diameter, and Closed-Neighborhood Cover Laws -/

namespace Semigroup

section DeMeyerBasic

variable (S : Type*) [SemigroupWithZero S] [IsMulCommutative S]

private lemma edist_le_three_of_adj_adj {V : Type*} {G : SimpleGraph V} {u x v : V}
    (h1 : G.Adj u x) (h2 : G.Adj x v) : G.edist u v ≤ 3 := by
  have hw : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)).length = 2 := rfl
  exact ((SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)).edist_le.trans_eq
    (by rw [hw])).trans (by norm_num)

/-- **DeMeyer–DeMeyer Distance Bound**: in the zero-divisor graph of any commutative semigroup
with zero `S`, any two vertices lie at extended distance at most `3`. -/
theorem zeroDivisorGraph_edist_le_three (u v : Semigroup.nonZeroZeroDivisors S) :
    (Semigroup.zeroDivisorGraph S).edist u v ≤ 3 := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases hmul : u.val * v.val = 0
  · have hadj : (Semigroup.zeroDivisorGraph S).Adj u v := ⟨huv, hmul⟩
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le.trans (by norm_num)
  obtain ⟨a, ha0, hua⟩ := u.property.2
  obtain ⟨b, hb0, hvb⟩ := v.property.2
  let a' : Semigroup.nonZeroZeroDivisors S :=
    ⟨a, mem_nonZeroZeroDivisors_of_mul_eq_zero ha0 u.property.1 (mul_comm' a u.val ▸ hua)⟩
  let b' : Semigroup.nonZeroZeroDivisors S :=
    ⟨b, mem_nonZeroZeroDivisors_of_mul_eq_zero hb0 v.property.1 (mul_comm' b v.val ▸ hvb)⟩
  by_cases hab : a * b = 0
  · by_cases hua_eq : u = a'
    · have hub : u.val * b'.val = 0 := (congrArg Subtype.val hua_eq).symm ▸ hab
      have hub_ne : u ≠ b' := fun h ↦
        hmul ((congrArg Subtype.val h).symm ▸ mul_comm' v.val _ ▸ hvb)
      have hbv_ne : b' ≠ v := fun h ↦ hmul ((congrArg Subtype.val h) ▸ hub)
      exact edist_le_three_of_adj_adj ⟨hub_ne, hub⟩ ⟨hbv_ne, mul_comm' b v.val ▸ hvb⟩
    · by_cases hvb_eq : v = b'
      · have hva : a'.val * v.val = 0 := (congrArg Subtype.val hvb_eq).symm ▸ hab
        have hav_ne : a' ≠ v := fun h ↦ hmul ((congrArg Subtype.val h) ▸ hua)
        exact edist_le_three_of_adj_adj ⟨hua_eq, hua⟩ ⟨hav_ne, hva⟩
      · by_cases hab_eq : a' = b'
        · have hav_ne : a' ≠ v := fun h ↦ hmul ((congrArg Subtype.val h) ▸ hua)
          exact edist_le_three_of_adj_adj ⟨hua_eq, hua⟩
            ⟨hav_ne, by rw [hab_eq]; exact mul_comm' b v.val ▸ hvb⟩
        · let hw : (Semigroup.zeroDivisorGraph S).Walk u v :=
            .cons ⟨hua_eq, hua⟩ (.cons ⟨hab_eq, hab⟩ (.cons ⟨Ne.symm hvb_eq,
              mul_comm' b v.val ▸ hvb⟩ .nil))
          exact hw.edist_le.trans (by dsimp [hw]; norm_cast)
  · have huab : u.val * (a * b) = 0 := by rw [← mul_assoc, hua, zero_mul]
    have hvab : v.val * (a * b) = 0 := by
      rw [← mul_assoc, mul_comm' v.val a, mul_assoc, hvb, mul_zero]
    let c : Semigroup.nonZeroZeroDivisors S :=
      ⟨a * b, mem_nonZeroZeroDivisors_of_mul_eq_zero hab u.property.1 (mul_comm'
          (a * b) u.val ▸ huab)⟩
    have huc_ne : u ≠ c := fun h ↦
      hmul ((congrArg Subtype.val h).symm ▸ mul_comm' v.val _ ▸ hvab)
    have hcv_ne : c ≠ v := fun h ↦ hmul ((congrArg Subtype.val h) ▸ huab)
    exact edist_le_three_of_adj_adj ⟨huc_ne, huab⟩ ⟨hcv_ne, mul_comm' (a * b) v.val ▸ hvab⟩

/-- The zero-divisor graph of any commutative semigroup with zero `S` is preconnected. -/
theorem zeroDivisorGraph_preconnected :
    (Semigroup.zeroDivisorGraph S).Preconnected := fun u v ↦
  SimpleGraph.reachable_of_edist_ne_top <|
    ne_top_of_le_ne_top (by simp) (zeroDivisorGraph_edist_le_three S u v)

/-- **DeMeyer–DeMeyer Connectedness**: the zero-divisor graph of any commutative semigroup with
zero `S` having at least one nonzero zero divisor is connected. -/
theorem zeroDivisorGraph_connected [Nonempty (Semigroup.nonZeroZeroDivisors S)] :
    (Semigroup.zeroDivisorGraph S).Connected :=
  ⟨zeroDivisorGraph_preconnected S⟩

/-- **DeMeyer–DeMeyer Extended Diameter**:
`(Semigroup.zeroDivisorGraph S).ediam ≤ 3`. -/
theorem zeroDivisorGraph_ediam_le_three :
    (Semigroup.zeroDivisorGraph S).ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le (zeroDivisorGraph_edist_le_three S)

/-- **DeMeyer–DeMeyer Diameter**:
`(Semigroup.zeroDivisorGraph S).diam ≤ 3`. -/
theorem zeroDivisorGraph_diam_le_three :
    (Semigroup.zeroDivisorGraph S).diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (zeroDivisorGraph_ediam_le_three S)

variable {S} in
/-- **DeMeyer–DeMeyer Closed-Neighborhood Union Law**: for any pair of non-adjacent distinct
vertices `x ≠ y` in `Semigroup.zeroDivisorGraph S`, `z = x * y` is a vertex satisfying
`N(x) ∪ N(y) ⊆ closedNeighborSet z`. -/
theorem exists_neighborSet_union_subset_closedNeighborSet
    {x y : Semigroup.nonZeroZeroDivisors S} (hne : x ≠ y)
    (hnadj : ¬ (Semigroup.zeroDivisorGraph S).Adj x y) :
    ∃ z : Semigroup.nonZeroZeroDivisors S,
      (Semigroup.zeroDivisorGraph S).neighborSet x ∪
          (Semigroup.zeroDivisorGraph S).neighborSet y ⊆
        (Semigroup.zeroDivisorGraph S).closedNeighborSet z := by
  have hmul_ne : x.val * y.val ≠ 0 := fun h ↦ hnadj ⟨hne, h⟩
  obtain ⟨a, ha0, hxa⟩ := x.property.2
  have hza : (x.val * y.val) * a = 0 := by
    rw [mul_assoc, mul_comm' y.val a, ← mul_assoc, hxa, zero_mul]
  let z : Semigroup.nonZeroZeroDivisors S :=
    ⟨x.val * y.val, mem_nonZeroZeroDivisors_of_mul_eq_zero hmul_ne ha0 hza⟩
  refine ⟨z, fun w hw ↦ ?_⟩
  rw [SimpleGraph.mem_closedNeighborSet, zeroDivisorGraph_adj]
  by_cases hwz : w = z
  · exact Or.inl hwz
  · refine Or.inr ⟨Ne.symm hwz, ?_⟩
    rcases hw with hwx | hwy
    · have h1 : w.val * x.val = 0 := (zeroDivisorGraph_adj.mp hwx.symm).2
      change (x.val * y.val) * w.val = 0
      rw [mul_comm' x.val y.val, mul_assoc, mul_comm' x.val w.val, h1, mul_zero]
    · have h2 : w.val * y.val = 0 := (zeroDivisorGraph_adj.mp hwy.symm).2
      change (x.val * y.val) * w.val = 0
      rw [mul_assoc, mul_comm' y.val w.val, h2, mul_zero]

end DeMeyerBasic

/-! ### 5. Nontrivial Non-Unital and Power-Set Semigroup Witnesses -/

section Witnesses

/-- The strictly non-unital commutative semigroup of proper subsets of `X` under intersection. -/
@[ext]
structure NonUnitalPowerset (X : Type*) : Type _ where
  /-- Underlying element of `InfSemigroup (Set X)`. -/
  val : InfSemigroup (Set X)
  /-- Witness that the subset is proper (`val ≠ 1`). -/
  ne_one : val ≠ 1

/-- `SemigroupWithZero` instance on `Semigroup.NonUnitalPowerset X` when `[Nonempty X]`. -/
instance instSemigroupWithZeroNonUnitalPowerset (X : Type*) [Nonempty X] :
    SemigroupWithZero (NonUnitalPowerset X) where
  mul A B := ⟨A.val * B.val, fun h1 ↦ A.ne_one <| InfSemigroup.ext <|
    Set.eq_univ_iff_forall.mpr fun x ↦ by
      have hx : x ∈ A.val.val ∩ B.val.val := by
        simpa [InfSemigroup.val] using (Set.ext_iff.mp (congrArg InfSemigroup.val h1) x).mpr trivial
      exact hx.1⟩
  mul_assoc A B C := NonUnitalPowerset.ext (mul_assoc A.val B.val C.val)
  zero := ⟨0, fun h01 ↦ by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (Set.ext_iff.mp (congrArg InfSemigroup.val h01) x).mpr trivial⟩
  zero_mul A := NonUnitalPowerset.ext (zero_mul A.val)
  mul_zero A := NonUnitalPowerset.ext (mul_zero A.val)

/-- Underlying value of a product in `Semigroup.NonUnitalPowerset X`. -/
@[simp]
theorem NonUnitalPowerset.mul_val {X : Type*} [Nonempty X] (A B : NonUnitalPowerset X) :
    (A * B).val = A.val * B.val :=
  rfl

/-- Underlying value of `0` in `Semigroup.NonUnitalPowerset X`. -/
@[simp]
theorem NonUnitalPowerset.zero_val {X : Type*} [Nonempty X] :
    (0 : NonUnitalPowerset X).val = 0 :=
  rfl

/-- `IsMulCommutative` instance on `Semigroup.NonUnitalPowerset X` when `[Nonempty X]`. -/
@[expose] instance instIsMulCommutativeNonUnitalPowerset (X : Type*) [Nonempty X] :
    IsMulCommutative (NonUnitalPowerset X) :=
  IsMulCommutative.of_comm fun A B ↦ NonUnitalPowerset.ext (mul_comm' A.val B.val)

/-- Whenever `X` has at least two elements, `Semigroup.NonUnitalPowerset X` has no left/right
multiplicative identity element. -/
theorem nonUnitalPowerset_no_identity (X : Type*) [Nontrivial X] :
    ¬ ∃ e : NonUnitalPowerset X, ∀ a : NonUnitalPowerset X, e * a = a := by
  have : Nonempty X := Nontrivial.to_nonempty
  rintro ⟨e, he⟩
  have hne : e.val.val ≠ Set.univ := fun hu ↦ e.ne_one (InfSemigroup.ext hu)
  obtain ⟨x, hx⟩ : (e.val.val)ᶜ.Nonempty := Set.nonempty_compl.mpr hne
  obtain ⟨y, hyx⟩ := exists_ne x
  let s : NonUnitalPowerset X := ⟨⟨{x}⟩, fun h1 ↦
    hyx (Set.mem_singleton_iff.mp <|
      (Set.ext_iff.mp (congrArg InfSemigroup.val h1) y).mpr trivial)⟩
  have hes := congrArg (fun u : NonUnitalPowerset X ↦ x ∈ u.val.val) (he s)
  have hmem : x ∈ e.val.val ∩ {x} := hes.mpr (Set.mem_singleton x)
  exact hx hmem.1

/-- Canonical graph isomorphism identifying `Semigroup.zeroDivisorGraph (NonUnitalPowerset X)`
with `Semigroup.zeroDivisorGraph (InfSemigroup (Set X))` for any `[Nonempty X]`. -/
@[expose] def nonUnitalPowersetZeroDivisorGraphIso (X : Type*) [Nonempty X] :
    Semigroup.zeroDivisorGraph (NonUnitalPowerset X) ≃g
      Semigroup.zeroDivisorGraph (InfSemigroup (Set X)) where
  toFun u := ⟨u.val.val,
    let hu := Semigroup.mem_nonZeroZeroDivisors_iff.mp u.property
    let ⟨b, hb0, hub⟩ := hu.2
    Semigroup.mem_nonZeroZeroDivisors_iff.mpr
      ⟨fun h0 ↦ hu.1 (NonUnitalPowerset.ext h0),
        ⟨b.val, fun hb0' ↦ hb0 (NonUnitalPowerset.ext hb0'),
          congrArg NonUnitalPowerset.val hub⟩⟩⟩
  invFun v := ⟨⟨v.val, fun h1 ↦ (InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mp v.property).2
      (congrArg InfSemigroup.val h1)⟩,
    let hv := Semigroup.mem_nonZeroZeroDivisors_iff.mp v.property
    let ⟨b, hb0, hvb⟩ := hv.2
    have hb1 : b ≠ 1 := fun h ↦ hv.1 (by simpa [h] using hvb)
    Semigroup.mem_nonZeroZeroDivisors_iff.mpr
      ⟨fun h0 ↦ hv.1 (congrArg NonUnitalPowerset.val h0),
        ⟨⟨b, hb1⟩, fun h ↦ hb0 (congrArg NonUnitalPowerset.val h),
          NonUnitalPowerset.ext hvb⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    rw [Semigroup.zeroDivisorGraph_adj_iff_val_ne, Semigroup.zeroDivisorGraph_adj_iff_val_ne]
    exact and_congr (not_congr (@NonUnitalPowerset.ext_iff X u.val v.val).symm)
      (@NonUnitalPowerset.ext_iff X (u.val * v.val) 0).symm

-- Non-vacuity witness on a strictly non-unital semigroup: `Semigroup.NonUnitalPowerset (Fin 3)`
-- is nontrivial, connected, has unique complements, and has clique number `3`.
example :
    Nonempty (Semigroup.nonZeroZeroDivisors (NonUnitalPowerset (Fin 3))) ∧
      (Semigroup.zeroDivisorGraph (NonUnitalPowerset (Fin 3))).Connected ∧
      (Semigroup.zeroDivisorGraph (NonUnitalPowerset (Fin 3))).HasUniqueComplement ∧
      (Semigroup.zeroDivisorGraph (NonUnitalPowerset (Fin 3))).cliqueNum = 3 := by
  let e := nonUnitalPowersetZeroDivisorGraphIso (Fin 3)
  have hne : Nonempty (Semigroup.nonZeroZeroDivisors (NonUnitalPowerset (Fin 3))) :=
    ⟨e.symm ⟨⟨{0}⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr
      ⟨Set.singleton_nonempty 0, fun h ↦ by
        exact absurd ((Set.ext_iff.mp h 1).mpr (Set.mem_univ 1)) (by decide)⟩⟩⟩
  refine ⟨hne, zeroDivisorGraph_connected _, ?_, ?_⟩
  · exact e.hasUniqueComplement_iff.mpr
      (InfSemigroup.zeroDivisorGraph_set_hasUniqueComplement _)
  · rw [e.cliqueNum_eq, InfSemigroup.zeroDivisorGraph_set_cliqueNum_eq _ (by simp),
      Nat.card_fin]

end Witnesses

end Semigroup
