module

public import PaperLib.GroupTheory.Semigroup.RegularSubsemigroup
public import PaperLib.GroupTheory.Semigroup.UnitRegular

/-!
# Pre-Inverse Sets, Unit-Regular Sets, and Kernel-Transversal Range Bijections

This module extends `PaperLib.GroupTheory.Semigroup.UnitRegular` and
`PaperLib.GroupTheory.Semigroup.RegularSubsemigroup` with:

1. **Pre-inverse sets (`Semigroup.preInverseSet`)**: the set $\{b \in S \mid a b a = a\}$ of inner
   inverses of $a \in S$, nonemptiness characterization via `IsVonNeumannRegularElem`, and
   compatibility with `MulOpposite`, binary products, and `MulEquiv`.
2. **Unit-regular subsets (`Monoid.unitRegularSet`)**: the set
   $\mathrm{UReg}(M) = \{a \in M \mid \mathrm{IsUnitRegularElem}(a)\}$ of unit-regular elements of
   a monoid $M$, inclusion `Monoid.unitRegularSet M ⊆ Semigroup.regularSet M`, upward transfer
   along submonoid inclusions (`Submonoid.isUnitRegularElem_coe`), and compatibility with
   `MulOpposite`, `MulEquiv`, and `Monoid.IsUnitRegular`.
3. **Kernel-transversal range bijections (`Setoid.IsTransversal.bijOn_range`)**: existence of
   transversals (`Setoid.exists_isTransversal`), restricted bijection `Set.BijOn f T (Set.range f)`
   for a transversal $T$ of `Setoid.ker f`, cardinal equality `#T = #(Set.range f)`, and the
   concrete `[Nontrivial]` witness `Semigroup.natSucc_mem_regularSet_and_not_mem_unitRegularSet`.

## Main declarations

- `Semigroup.preInverseSet`, `Semigroup.preInverseSet_def`, `Semigroup.mem_preInverseSet_iff`,
  `Semigroup.preInverseSet_nonempty_iff`, `Semigroup.mem_preInverseSet_mulOpposite_iff`,
  `Semigroup.mem_preInverseSet_prod_iff`, `MulEquiv.mem_preInverseSet_iff`,
  `MulEquiv.image_preInverseSet`: inner pre-inverse sets and their structural invariance.
- `Monoid.isUnitRegularElem_iff_exists_mem_preInverseSet`, `Submonoid.isUnitRegularElem_coe`,
  `Monoid.unitRegularSet`, `Monoid.unitRegularSet_def`, `Monoid.mem_unitRegularSet_iff`,
  `Monoid.unitRegularSet_subset_regularSet`, `Monoid.one_mem_unitRegularSet`,
  `Monoid.isUnit_mem_unitRegularSet`, `Monoid.mem_unitRegularSet_mulOpposite_iff`,
  `Monoid.unitRegularSet_eq_univ_iff`, `MulEquiv.mem_unitRegularSet_iff`,
  `MulEquiv.image_unitRegularSet`: unit-regular subsets of monoids and submonoid transfer.
- `Setoid.IsTransversal.bijOn_range`, `Setoid.IsTransversal.cardinal_eq_range`,
  `Semigroup.natSucc_mem_regularSet_and_not_mem_unitRegularSet`: kernel-transversal range
  bijections and concrete separation on `ℕ`.

## References

* Mosarof Sarkar, Shubh N. Singh, *On certain semigroups of transformations with an invariant
  set*, arXiv:2107.00726 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Pre-Inverses (`Semigroup.preInverseSet`) -/

namespace Semigroup

section PreInverseSet

/-- The set $\{b \in S \mid a b a = a\}$ of inner inverses (pre-inverses) of $a \in S$. -/
def preInverseSet {S : Type*} [Mul S] (a : S) : Set S := {b : S | IsInnerInverse a b}

/-- Definitional unfolding of `Semigroup.preInverseSet`. -/
lemma preInverseSet_def {S : Type*} [Mul S] (a : S) :
    preInverseSet a = {b : S | IsInnerInverse a b} := rfl

/-- Membership characterization for `Semigroup.preInverseSet`: $b$ belongs to `preInverseSet a`
if and only if $(a b) a = a$. -/
@[simp, grind =] theorem mem_preInverseSet_iff {S : Type*} [Mul S] {a b : S} :
    b ∈ preInverseSet a ↔ a * b * a = a := Iff.rfl

/-- The pre-inverse set `Semigroup.preInverseSet a` is nonempty iff $a$ is von Neumann regular. -/
theorem preInverseSet_nonempty_iff {S : Type*} [Mul S] {a : S} :
    (preInverseSet a).Nonempty ↔ IsVonNeumannRegularElem a := Iff.rfl

/-- Passing to `MulOpposite` preserves and reflects membership in `Semigroup.preInverseSet` on any
semigroup $S$. -/
@[grind =] theorem mem_preInverseSet_mulOpposite_iff {S : Type*} [Semigroup S] {a b : S} :
    MulOpposite.op b ∈ preInverseSet (MulOpposite.op a) ↔ b ∈ preInverseSet a :=
  isInnerInverse_op_iff

/-- Coordinatewise characterization of membership in `Semigroup.preInverseSet` on $S \times T$. -/
theorem mem_preInverseSet_prod_iff {S T : Type*} [Mul S] [Mul T] {a b : S × T} :
    b ∈ preInverseSet a ↔ b.1 ∈ preInverseSet a.1 ∧ b.2 ∈ preInverseSet a.2 :=
  isInnerInverse_prod_iff

end PreInverseSet

end Semigroup

namespace MulEquiv

section PreInverseSetEquiv

variable {S T : Type*} [Mul S] [Mul T]

/-- Any multiplicative equivalence preserves and reflects membership in
`Semigroup.preInverseSet`. -/
@[grind =] theorem mem_preInverseSet_iff (e : S ≃* T) {a b : S} :
    e b ∈ Semigroup.preInverseSet (e a) ↔ b ∈ Semigroup.preInverseSet a :=
  e.isInnerInverse_iff

/-- Under a multiplicative equivalence $e : S \simeq_* T$, the image of `Semigroup.preInverseSet a`
equals `Semigroup.preInverseSet (e a)`. -/
theorem image_preInverseSet (e : S ≃* T) (a : S) :
    e '' Semigroup.preInverseSet a = Semigroup.preInverseSet (e a) := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact e.mem_preInverseSet_iff.mpr hb
  · exact e.mem_preInverseSet_iff.mp (by simpa only [apply_symm_apply] using hy)

end PreInverseSetEquiv

end MulEquiv

/-! ### 2. Unit-Regular Subsets (`Monoid.unitRegularSet`) -/

namespace Monoid

/-- Characterization of `Monoid.IsUnitRegularElem` via `Semigroup.preInverseSet`: $a \in M$ is
unit-regular iff `Semigroup.preInverseSet a` contains a unit of $M$. -/
theorem isUnitRegularElem_iff_exists_mem_preInverseSet {M : Type*} [Monoid M] {a : M} :
    IsUnitRegularElem a ↔ ∃ u ∈ Semigroup.preInverseSet a, IsUnit u := by
  rw [isUnitRegularElem_iff_exists_isUnit]
  exact ⟨fun ⟨u, hu, hau⟩ ↦ ⟨u, hau, hu⟩, fun ⟨u, hau, hu⟩ ↦ ⟨u, hu, hau⟩⟩

end Monoid

namespace Submonoid

/-- Upward transfer of unit-regularity from a submonoid $S \le M$: if $a \in S$ is unit-regular in
$S$, then $(a : M)$ is unit-regular in $M$. -/
theorem isUnitRegularElem_coe {M : Type*} [Monoid M] {S : Submonoid M} {a : S}
    (ha : Monoid.IsUnitRegularElem a) : Monoid.IsUnitRegularElem (a : M) :=
  ha.map S.subtype

end Submonoid

namespace Monoid

section UnitRegularSet

/-- The set $\mathrm{UReg}(M) = \{a \in M \mid \text{$a$ is unit-regular}\}$ of unit-regular
elements of a monoid $M$. -/
def unitRegularSet (M : Type*) [Monoid M] : Set M := {a : M | IsUnitRegularElem a}

/-- Definitional unfolding of `Monoid.unitRegularSet`. -/
lemma unitRegularSet_def (M : Type*) [Monoid M] :
    unitRegularSet M = {a : M | IsUnitRegularElem a} := rfl

/-- Membership characterization for `Monoid.unitRegularSet`. -/
@[simp, grind =] theorem mem_unitRegularSet_iff {M : Type*} [Monoid M] {a : M} :
    a ∈ unitRegularSet M ↔ IsUnitRegularElem a := Iff.rfl

/-- In any monoid $M$, `Monoid.unitRegularSet M` is contained in `Semigroup.regularSet M`. -/
theorem unitRegularSet_subset_regularSet (M : Type*) [Monoid M] :
    unitRegularSet M ⊆ Semigroup.regularSet M :=
  fun _ ha ↦ ha.isVonNeumannRegularElem

/-- In any monoid $M$, the identity element $1$ belongs to `Monoid.unitRegularSet M`. -/
theorem one_mem_unitRegularSet {M : Type*} [Monoid M] : (1 : M) ∈ unitRegularSet M :=
  isUnit_one.isUnitRegularElem

/-- Every unit of a monoid $M$ belongs to `Monoid.unitRegularSet M`. -/
theorem isUnit_mem_unitRegularSet {M : Type*} [Monoid M] {u : M} (hu : IsUnit u) :
    u ∈ unitRegularSet M := hu.isUnitRegularElem

/-- Passing to `MulOpposite` preserves and reflects membership in `Monoid.unitRegularSet`. -/
@[grind =] theorem mem_unitRegularSet_mulOpposite_iff {M : Type*} [Monoid M] {a : M} :
    MulOpposite.op a ∈ unitRegularSet Mᵐᵒᵖ ↔ a ∈ unitRegularSet M :=
  isUnitRegularElem_op_iff

/-- A monoid $M$ has `Monoid.unitRegularSet M = Set.univ` iff `Monoid.IsUnitRegular M`. -/
theorem unitRegularSet_eq_univ_iff {M : Type*} [Monoid M] :
    unitRegularSet M = Set.univ ↔ IsUnitRegular M := by
  simp only [Set.eq_univ_iff_forall, mem_unitRegularSet_iff, isUnitRegular_iff]

end UnitRegularSet

end Monoid

namespace MulEquiv

section UnitRegularSetEquiv

variable {M N : Type*} [Monoid M] [Monoid N]

/-- Any multiplicative equivalence of monoids preserves and reflects membership in
`Monoid.unitRegularSet`. -/
@[grind =] theorem mem_unitRegularSet_iff (e : M ≃* N) {a : M} :
    e a ∈ Monoid.unitRegularSet N ↔ a ∈ Monoid.unitRegularSet M :=
  e.isUnitRegularElem_iff

/-- The image of `Monoid.unitRegularSet M` under $e : M \simeq_* N$ is `Monoid.unitRegularSet N`. -/
theorem image_unitRegularSet (e : M ≃* N) :
    e '' Monoid.unitRegularSet M = Monoid.unitRegularSet N := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨a, ha, rfl⟩
    exact e.mem_unitRegularSet_iff.mpr ha
  · exact e.mem_unitRegularSet_iff.mp (by simpa only [apply_symm_apply] using hy)

end UnitRegularSetEquiv

end MulEquiv

/-! ### 3. Kernel-Transversal Range Bijections and Separation Witness -/

namespace Setoid

section KernelTransversalRange

universe u

/-- If $T \subseteq X$ is a transversal for `Setoid.ker f`, then $f$ maps $T$ bijectively onto
`Set.range f`. -/
theorem IsTransversal.bijOn_range {X Y : Type*} {f : X → Y} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) : Set.BijOn f T (Set.range f) := by
  have hT' := isTransversal_iff_existsUnique_rel.mp hT
  refine ⟨Set.mapsTo_range f T, fun x₁ hx₁ x₂ hx₂ hfx ↦ ?_, ?_⟩
  · exact (hT' x₂).unique ⟨hfx, hx₁⟩ ⟨rfl, hx₂⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨z, hxz, hzT⟩ := (hT' x).exists
    exact ⟨z, hzT, hxz⟩

/-- If $T \subseteq X$ is a transversal for `Setoid.ker f` with $X, Y$ in the same universe, then
$T$ and `Set.range f` have the same cardinality. -/
theorem IsTransversal.cardinal_eq_range {X Y : Type u} {f : X → Y} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) : Cardinal.mk T = Cardinal.mk (Set.range f) :=
  Cardinal.mk_congr hT.bijOn_range.equiv

end KernelTransversalRange

end Setoid

namespace Semigroup

/-- Concrete `[Nontrivial]` separation witness on `ℕ`: `MulOpposite.op (Nat.succ : Function.End ℕ)`
belongs to `Semigroup.regularSet (Function.End ℕ)ᵐᵒᵖ` yet is not in
`Monoid.unitRegularSet (Function.End ℕ)ᵐᵒᵖ`. -/
theorem natSucc_mem_regularSet_and_not_mem_unitRegularSet :
    (MulOpposite.op (Nat.succ : Function.End ℕ) : (Function.End ℕ)ᵐᵒᵖ) ∈
        Semigroup.regularSet (Function.End ℕ)ᵐᵒᵖ ∧
      (MulOpposite.op (Nat.succ : Function.End ℕ) : (Function.End ℕ)ᵐᵒᵖ) ∉
        Monoid.unitRegularSet (Function.End ℕ)ᵐᵒᵖ := by
  let f : Function.End ℕ := Nat.succ
  refine ⟨⟨MulOpposite.op (fun n : ℕ ↦ n - 1),
      MulOpposite.unop_injective (funext fun _ ↦ rfl)⟩, fun hmem ↦ ?_⟩
  have hmem' : Monoid.IsUnitRegularElem (MulOpposite.op f) := hmem
  rw [isUnitRegularElem_endOp_iff_collapseCard_eq_deficitCard (α := f)] at hmem'
  have hT : (Setoid.ker f).IsTransversal Set.univ :=
    Setoid.isTransversal_iff_existsUnique_rel.mpr fun y ↦
      ⟨y, ⟨rfl, Set.mem_univ y⟩, fun z ⟨hz, _⟩ ↦ Nat.succ.inj hz⟩
  have hcol : Function.collapseCard f = 0 := by
    rw [Function.collapseCard_eq_cardinal_compl hT, Set.compl_univ, Cardinal.mk_eq_zero]
  have hdef : Function.deficitCard f ≠ 0 := by
    rw [Function.deficitCard_def, Cardinal.mk_ne_zero_iff]
    exact ⟨⟨0, fun ⟨n, hn⟩ ↦ Nat.succ_ne_zero n hn⟩⟩
  exact hdef (hmem'.symm.trans hcol)

end Semigroup
