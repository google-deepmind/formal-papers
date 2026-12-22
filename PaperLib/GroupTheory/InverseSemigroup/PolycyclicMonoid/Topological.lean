module

public import PaperLib.GroupTheory.InverseSemigroup.PolycyclicMonoid.Structure
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Topologies on Polycyclic Monoids

Topological-algebraic theory for the discrete and Alexandroff one-point compactified topologies on
the canonical polycyclic monoids $\mathcal{P}_\alpha$ and $\mathcal{P}_\kappa$ from
`PaperLib.GroupTheory.InverseSemigroup.PolycyclicMonoid.Basic` and
`PaperLib.GroupTheory.InverseSemigroup.PolycyclicMonoid.Structure`:

1. **Discrete polycyclic monoids $\mathcal{P}_\alpha^d$ and $\mathcal{P}_\kappa^d$**:
   `PaperLib.Semigroup.DiscretePolycyclicMonoid` (defined via `def` to isolate its `⊥` topology
   from `PaperLib.Semigroup.PolycyclicMonoid`) and
   `PaperLib.Semigroup.DiscreteCardinalPolycyclicMonoid`, with `DiscreteTopology`, `T2Space`,
   `LocallyCompactSpace`, `ContinuousMul`, `SeparatelyContinuousMul`, `ContinuousStar`,
   `IsPolycyclicMonoid`, non-compactness for nonempty alphabets
   (`PaperLib.Semigroup.DiscretePolycyclicMonoid.not_compactSpace`), and topological isomorphism
   lifting (`PaperLib.Semigroup.DiscretePolycyclicMonoid.continuousMulEquivOfMulEquiv`).
2. **Compactified polycyclic monoids $\mathcal{P}_\alpha^c$ and $\mathcal{P}_\kappa^c$**:
   `PaperLib.Semigroup.CompactPolycyclicMonoid` and
   `PaperLib.Semigroup.CompactCardinalPolycyclicMonoid` equipped with the one-point compactification
   topology around `0`, the explicit Alexandroff homeomorphism
   `PaperLib.Semigroup.CompactPolycyclicMonoid.homeomorphOnePoint` onto
   `OnePoint {x : DiscretePolycyclicMonoid α // x ≠ 0}`, compactness, Hausdorffness, local
   compactness, separate continuity of multiplication (`SeparatelyContinuousMul`), continuity of
   `star` (`ContinuousStar`), non-discreteness and failure of joint continuity of multiplication for
   nonempty alphabets (`PaperLib.Semigroup.CompactPolycyclicMonoid.not_discreteTopology`,
   `PaperLib.Semigroup.CompactPolycyclicMonoid.not_continuousMul`), and topological isomorphism
   criteria, rank uniqueness, mutual exclusivity, and sharpness at `Empty`.

## Main definitions

- `PaperLib.Semigroup.DiscretePolycyclicMonoid`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.ofPolycyclic`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.toPolycyclic`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.instInverseMonoidWithZero`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.instTopologicalSpace`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.starHomeomorph`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.continuousMulEquivOfMulEquiv`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.continuousMulEquivCongr`,
  `PaperLib.Semigroup.DiscreteCardinalPolycyclicMonoid`.
- `PaperLib.Semigroup.CompactPolycyclicMonoid`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.ofPolycyclic`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.toPolycyclic`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.instInverseMonoidWithZero`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.instTopologicalSpace`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.homeomorphOnePoint`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.starHomeomorph`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.continuousMulEquivOfMulEquiv`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.continuousMulEquivCongr`,
  `PaperLib.Semigroup.CompactCardinalPolycyclicMonoid`.
- `PaperLib.Semigroup.discreteEmptyContinuousMulEquivCompactEmpty`.

## Main results

- `PaperLib.Semigroup.DiscretePolycyclicMonoid.instDiscreteTopology`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.instLocallyCompactSpace`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.instContinuousMul`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.instContinuousStar`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.instIsPolycyclicMonoid`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.not_compactSpace`,
  `PaperLib.Semigroup.DiscretePolycyclicMonoid.continuousMulEquiv_iff_discreteTopology`,
  `PaperLib.Semigroup.isPolycyclicMonoid_discreteCardinalPolycyclicMonoid`,
  `PaperLib.Semigroup.not_compactSpace_discreteCardinalPolycyclicMonoid`.
- `PaperLib.Semigroup.CompactPolycyclicMonoid.instIsPolycyclicMonoid`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.isOpen_iff`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.isOpen_singleton_of_ne_zero`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.instCompactSpace`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.instT2Space`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.locallyCompactSpace`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.instSeparatelyContinuousMul`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.instContinuousStar`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.not_discreteTopology`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.tendsto_gen_pow_zero`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.tendsto_star_gen_pow_zero`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.not_continuousMul`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.isOpen_iff_compact_t1_isolated`,
  `PaperLib.Semigroup.CompactPolycyclicMonoid.continuousMulEquiv_iff_compact_t1_isolated`,
  `PaperLib.Semigroup.isPolycyclicMonoid_compactCardinalPolycyclicMonoid`,
  `PaperLib.Semigroup.not_discreteTopology_compactCardinalPolycyclicMonoid`,
  `PaperLib.Semigroup.not_continuousMul_compactCardinalPolycyclicMonoid`.
- `PaperLib.Semigroup.discretePolycyclicMonoid_continuousMulEquiv_iff`,
  `PaperLib.Semigroup.compactPolycyclicMonoid_continuousMulEquiv_iff`,
  `PaperLib.Semigroup.discreteCardinalPolycyclicMonoid_continuousMulEquiv_iff`,
  `PaperLib.Semigroup.compactCardinalPolycyclicMonoid_continuousMulEquiv_iff`,
  `PaperLib.Semigroup.isEmpty_discrete_continuousMulEquiv_compact_of_nonempty_left`,
  `PaperLib.Semigroup.isEmpty_discrete_continuousMulEquiv_compact_of_nonempty_right`.

## References

- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*,
  World Scientific, 1998, doi:10.1142/3645.
- A. L. T. Paterson, *Groupoids, Inverse Semigroups, and their Operator Algebras*,
  Progress in Mathematics, Birkhäuser, 1999, doi:10.1007/978-1-4612-1774-9.
- S. Bardyla, *Classifying locally compact semitopological polycyclic monoids*,
  arXiv:1609.02865 (2016).
- B. J. Pettis, *On Continuity and Openness of Homomorphisms in Topological Groups*,
  Ann. of Math. **52** (1950), no. 2, 293–308, doi:10.2307/1969471.
-/

public section

open scoped PaperLib.Semigroup Topology

universe u v

namespace PaperLib

namespace Semigroup

/-! ### 1. The Discrete Polycyclic Monoid $\mathcal{P}_\alpha^d$ -/

/-- The discrete polycyclic monoid $\mathcal{P}_\alpha^d$ over an alphabet $\alpha$, having the
same underlying inverse monoid with zero as `PaperLib.Semigroup.PolycyclicMonoid α` and isolated via
`def` so its discrete topology stays strictly separate from
`PaperLib.Semigroup.PolycyclicMonoid α`. -/
def DiscretePolycyclicMonoid (α : Type u) : Type u := PolycyclicMonoid α

namespace DiscretePolycyclicMonoid

section AlgebraAndTopology
variable {α : Type u}

/-- Canonical `InverseMonoidWithZero` structure on `DiscretePolycyclicMonoid α`. -/
noncomputable instance instInverseMonoidWithZero :
    InverseMonoidWithZero (DiscretePolycyclicMonoid α) :=
  inferInstanceAs (InverseMonoidWithZero (PolycyclicMonoid α))

/-- Canonical multiplicative equivalence `PolycyclicMonoid α ≃* DiscretePolycyclicMonoid α`. -/
noncomputable def ofPolycyclic : PolycyclicMonoid α ≃* DiscretePolycyclicMonoid α :=
  _root_.MulEquiv.refl (PolycyclicMonoid α)

/-- Canonical inverse multiplicative equivalence `DiscretePolycyclicMonoid α ≃* PolycyclicMonoid α`.
-/
@[expose] noncomputable def toPolycyclic : DiscretePolycyclicMonoid α ≃* PolycyclicMonoid α :=
  ofPolycyclic.symm

/-- Definitional identity `toPolycyclic = ofPolycyclic.symm`. -/
theorem toPolycyclic_def : (toPolycyclic (α := α)) = ofPolycyclic.symm := rfl

/-- `ofPolycyclic` preserves `0`. -/
@[simp, grind =] theorem ofPolycyclic_zero : ofPolycyclic (0 : PolycyclicMonoid α) = 0 :=
  MulEquiv.map_zero_of_mulZeroClass ofPolycyclic

/-- `ofPolycyclic` preserves `1`. -/
@[grind =] theorem ofPolycyclic_one : ofPolycyclic (1 : PolycyclicMonoid α) = 1 :=
  map_one ofPolycyclic

/-- `ofPolycyclic` preserves multiplication. -/
@[grind =] theorem ofPolycyclic_mul (x y : PolycyclicMonoid α) :
    ofPolycyclic (x * y) = ofPolycyclic x * ofPolycyclic y :=
  map_mul ofPolycyclic x y

/-- `ofPolycyclic` preserves `star`. -/
@[simp, grind =] theorem ofPolycyclic_star (x : PolycyclicMonoid α) :
    ofPolycyclic (star x) = star (ofPolycyclic x) :=
  InverseSemigroup.map_star ofPolycyclic.toMulHom x

/-- `ofPolycyclic x = 0` holds if and only if `x = 0`. -/
@[grind =] theorem ofPolycyclic_eq_zero_iff {x : PolycyclicMonoid α} :
    ofPolycyclic x = 0 ↔ x = 0 :=
  ofPolycyclic.injective.eq_iff' ofPolycyclic_zero

/-- `toPolycyclic` preserves `0`. -/
@[simp, grind =] theorem toPolycyclic_zero :
    toPolycyclic (0 : DiscretePolycyclicMonoid α) = 0 :=
  MulEquiv.map_zero_of_mulZeroClass toPolycyclic

/-- `toPolycyclic` preserves `1`. -/
@[grind =] theorem toPolycyclic_one :
    toPolycyclic (1 : DiscretePolycyclicMonoid α) = 1 :=
  map_one toPolycyclic

/-- `toPolycyclic` preserves multiplication. -/
@[grind =] theorem toPolycyclic_mul (x y : DiscretePolycyclicMonoid α) :
    toPolycyclic (x * y) = toPolycyclic x * toPolycyclic y :=
  map_mul toPolycyclic x y

/-- `toPolycyclic` preserves `star`. -/
@[simp, grind =] theorem toPolycyclic_star (x : DiscretePolycyclicMonoid α) :
    toPolycyclic (star x) = star (toPolycyclic x) :=
  InverseSemigroup.map_star toPolycyclic.toMulHom x

/-- `toPolycyclic x = 0` holds if and only if `x = 0`. -/
@[grind =] theorem toPolycyclic_eq_zero_iff {x : DiscretePolycyclicMonoid α} :
    toPolycyclic x = 0 ↔ x = 0 :=
  toPolycyclic.injective.eq_iff' toPolycyclic_zero

/-- `ofPolycyclic (toPolycyclic x) = x`. -/
@[simp, grind =] theorem ofPolycyclic_toPolycyclic (x : DiscretePolycyclicMonoid α) :
    ofPolycyclic (toPolycyclic x) = x :=
  ofPolycyclic.apply_symm_apply x

/-- `toPolycyclic (ofPolycyclic x) = x`. -/
@[simp, grind =] theorem toPolycyclic_ofPolycyclic (x : PolycyclicMonoid α) :
    toPolycyclic (ofPolycyclic x) = x :=
  ofPolycyclic.symm_apply_apply x

/-- `DiscretePolycyclicMonoid α` is nontrivial (`0 ≠ 1`) for every type `α`. -/
instance instNontrivial : Nontrivial (DiscretePolycyclicMonoid α) :=
  ofPolycyclic.injective.nontrivial

/-- `DiscretePolycyclicMonoid α` is infinite whenever `α` is nonempty. -/
instance instInfinite [Nonempty α] : Infinite (DiscretePolycyclicMonoid α) :=
  Infinite.of_injective ofPolycyclic ofPolycyclic.injective

/-- `DiscretePolycyclicMonoid α` is a polycyclic monoid whenever `α` is nontrivial. -/
instance instIsPolycyclicMonoid [Nontrivial α] :
    IsPolycyclicMonoid (DiscretePolycyclicMonoid α) :=
  PaperLib.MulEquiv.isPolycyclicMonoid ofPolycyclic

/-- `DiscretePolycyclicMonoid α` is a polycyclic monoid if and only if `α` is nontrivial. -/
theorem isPolycyclicMonoid_iff_nontrivial :
    IsPolycyclicMonoid (DiscretePolycyclicMonoid α) ↔ Nontrivial α :=
  ⟨fun h ↦ PolycyclicMonoid.isPolycyclicMonoid_iff_nontrivial.mp
    (have := h; PaperLib.MulEquiv.isPolycyclicMonoid (toPolycyclic (α := α))),
    fun h ↦ (have := h; inferInstance)⟩

/-- The discrete topology `⊥` on `DiscretePolycyclicMonoid α`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (DiscretePolycyclicMonoid α) := ⊥

/-- `DiscretePolycyclicMonoid α` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology (DiscretePolycyclicMonoid α) := ⟨rfl⟩

/-- `DiscretePolycyclicMonoid α` is locally compact (singletons are compact open neighborhoods). -/
instance instLocallyCompactSpace : LocallyCompactSpace (DiscretePolycyclicMonoid α) where
  local_compact_nhds a _ hU :=
    ⟨{a}, (isOpen_discrete {a}).mem_nhds rfl, Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU),
      isCompact_singleton⟩

/-- Multiplication on `DiscretePolycyclicMonoid α` is jointly continuous. -/
instance instContinuousMul : ContinuousMul (DiscretePolycyclicMonoid α) :=
  ⟨continuous_of_discreteTopology⟩

/-- The involution `star` on `DiscretePolycyclicMonoid α` is continuous. -/
instance instContinuousStar : ContinuousStar (DiscretePolycyclicMonoid α) :=
  ⟨continuous_of_discreteTopology⟩

/-- Verification that `DiscretePolycyclicMonoid α` is Hausdorff (`T2Space`). -/
theorem t2Space (α : Type u) : T2Space (DiscretePolycyclicMonoid α) := inferInstance

/-- Verification that `DiscretePolycyclicMonoid α` has separately continuous multiplication. -/
theorem separatelyContinuousMul (α : Type u) :
    SeparatelyContinuousMul (DiscretePolycyclicMonoid α) := inferInstance

/-- Involution `x ↦ star x` as a homeomorphism on `DiscretePolycyclicMonoid α`. -/
noncomputable def starHomeomorph (α : Type u) :
    DiscretePolycyclicMonoid α ≃ₜ DiscretePolycyclicMonoid α where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  continuous_toFun := continuous_star
  continuous_invFun := continuous_star

/-- For every nonempty alphabet `α`, `DiscretePolycyclicMonoid α` is not compact. -/
theorem not_compactSpace {α : Type u} [Nonempty α] :
    ¬ CompactSpace (DiscretePolycyclicMonoid α) := fun _ ↦
  (inferInstance : Infinite (DiscretePolycyclicMonoid α)).not_finite finite_of_compact_of_discrete

end AlgebraAndTopology

section Lifting

/-- Any multiplicative equivalence from a discrete topological multiplicand `S` onto
`PolycyclicMonoid α` lifts to a topological multiplicative isomorphism onto
`DiscretePolycyclicMonoid α`. -/
@[expose] noncomputable def continuousMulEquivOfMulEquiv {S : Type v} [Mul S] [TopologicalSpace S]
    [DiscreteTopology S] {α : Type u} (e : S ≃* PolycyclicMonoid α) :
    S ≃ₜ* DiscretePolycyclicMonoid α where
  __ := e.trans ofPolycyclic
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Evaluation formula for `DiscretePolycyclicMonoid.continuousMulEquivOfMulEquiv`. -/
@[simp, grind =] theorem continuousMulEquivOfMulEquiv_apply {S : Type v} [Mul S]
    [TopologicalSpace S] [DiscreteTopology S] {α : Type u} (e : S ≃* PolycyclicMonoid α)
    (x : S) :
    continuousMulEquivOfMulEquiv e x = ofPolycyclic (e x) := rfl

/-- Inverse evaluation formula for `DiscretePolycyclicMonoid.continuousMulEquivOfMulEquiv`. -/
@[simp, grind =] theorem continuousMulEquivOfMulEquiv_symm_apply {S : Type v} [Mul S]
    [TopologicalSpace S] [DiscreteTopology S] {α : Type u} (e : S ≃* PolycyclicMonoid α)
    (y : DiscretePolycyclicMonoid α) :
    (continuousMulEquivOfMulEquiv e).symm y = e.symm (toPolycyclic y) := rfl

/-- A topological multiplicand `S` algebraically isomorphic to `PolycyclicMonoid α` is
topologically isomorphic to `DiscretePolycyclicMonoid α` if and only if `S` is discrete. -/
theorem continuousMulEquiv_iff_discreteTopology {S : Type v} [Mul S] [TopologicalSpace S]
    {α : Type u} (e : S ≃* PolycyclicMonoid α) :
    Nonempty (S ≃ₜ* DiscretePolycyclicMonoid α) ↔ DiscreteTopology S := by
  refine ⟨fun ⟨φ⟩ ↦ discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_,
    fun _ ↦ ⟨continuousMulEquivOfMulEquiv e⟩⟩
  have hpre : φ ⁻¹' {φ x} = {x} := Set.ext fun y ↦ by
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, φ.apply_eq_iff_eq]
  rw [← hpre]
  exact (isOpen_discrete {φ x}).preimage φ.continuous

/-- Any bijection `e : α ≃ β` induces a topological multiplicative isomorphism
`DiscretePolycyclicMonoid α ≃ₜ* DiscretePolycyclicMonoid β`. -/
noncomputable def continuousMulEquivCongr {α : Type u} {β : Type v} (e : α ≃ β) :
    DiscretePolycyclicMonoid α ≃ₜ* DiscretePolycyclicMonoid β :=
  continuousMulEquivOfMulEquiv (toPolycyclic.trans (PolycyclicMonoid.congr e))

end Lifting

end DiscretePolycyclicMonoid

/-- The discrete $\kappa$-polycyclic monoid $\mathcal{P}_\kappa^d$ for a cardinal $\kappa$. -/
abbrev DiscreteCardinalPolycyclicMonoid (κ : Cardinal.{u}) : Type u :=
  DiscretePolycyclicMonoid κ.out

private lemma nontrivial_out_of_two_le {κ : Cardinal.{u}} (hκ : 2 ≤ κ) : Nontrivial κ.out := by
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.mp (by rwa [Cardinal.mk_out] : 2 ≤ Cardinal.mk κ.out)
  exact ⟨⟨a, b, hab⟩⟩

/-- For every cardinal $\kappa \ge 2$, `DiscreteCardinalPolycyclicMonoid κ` is a polycyclic monoid.
-/
theorem isPolycyclicMonoid_discreteCardinalPolycyclicMonoid {κ : Cardinal.{u}} (hκ : 2 ≤ κ) :
    IsPolycyclicMonoid (DiscreteCardinalPolycyclicMonoid κ) := by
  have : Nontrivial κ.out := nontrivial_out_of_two_le hκ
  exact inferInstance

/-- `DiscreteCardinalPolycyclicMonoid κ` is a polycyclic monoid if and only if $2 \le \kappa$. -/
theorem isPolycyclicMonoid_discreteCardinalPolycyclicMonoid_iff {κ : Cardinal.{u}} :
    IsPolycyclicMonoid (DiscreteCardinalPolycyclicMonoid κ) ↔ 2 ≤ κ := by
  rw [DiscretePolycyclicMonoid.isPolycyclicMonoid_iff_nontrivial, nontrivial_iff,
    ← Cardinal.two_le_iff, Cardinal.mk_out]

/-- For every cardinal $\kappa \ge 2$, `DiscreteCardinalPolycyclicMonoid κ` is not compact. -/
theorem not_compactSpace_discreteCardinalPolycyclicMonoid {κ : Cardinal.{u}} (hκ : 2 ≤ κ) :
    ¬ CompactSpace (DiscreteCardinalPolycyclicMonoid κ) := by
  have : Nontrivial κ.out := nontrivial_out_of_two_le hκ
  exact DiscretePolycyclicMonoid.not_compactSpace

/-! ### 2. The Compactified Polycyclic Monoid $\mathcal{P}_\alpha^c$ -/

/-- The one-point compactified polycyclic monoid $\mathcal{P}_\alpha^c$ over an alphabet
$\alpha$, having the same underlying inverse monoid with zero as
`PaperLib.Semigroup.PolycyclicMonoid α` and isolated via `def` so its cofinite-at-zero topology
stays separate from `PaperLib.Semigroup.PolycyclicMonoid α`. -/
def CompactPolycyclicMonoid (α : Type u) : Type u := PolycyclicMonoid α

namespace CompactPolycyclicMonoid

section AlgebraAndTopology
variable {α : Type u}

/-- Canonical `InverseMonoidWithZero` structure on `CompactPolycyclicMonoid α`. -/
noncomputable instance instInverseMonoidWithZero :
    InverseMonoidWithZero (CompactPolycyclicMonoid α) :=
  inferInstanceAs (InverseMonoidWithZero (PolycyclicMonoid α))

/-- Canonical multiplicative equivalence `PolycyclicMonoid α ≃* CompactPolycyclicMonoid α`. -/
noncomputable def ofPolycyclic : PolycyclicMonoid α ≃* CompactPolycyclicMonoid α :=
  _root_.MulEquiv.refl (PolycyclicMonoid α)

/-- Canonical inverse multiplicative equivalence `CompactPolycyclicMonoid α ≃* PolycyclicMonoid α`.
-/
@[expose] noncomputable def toPolycyclic : CompactPolycyclicMonoid α ≃* PolycyclicMonoid α :=
  ofPolycyclic.symm

/-- Definitional identity `toPolycyclic = ofPolycyclic.symm`. -/
theorem toPolycyclic_def : (toPolycyclic (α := α)) = ofPolycyclic.symm := rfl

/-- `ofPolycyclic` preserves `0`. -/
@[simp, grind =] theorem ofPolycyclic_zero : ofPolycyclic (0 : PolycyclicMonoid α) = 0 :=
  MulEquiv.map_zero_of_mulZeroClass ofPolycyclic

/-- `ofPolycyclic` preserves `1`. -/
@[grind =] theorem ofPolycyclic_one : ofPolycyclic (1 : PolycyclicMonoid α) = 1 :=
  map_one ofPolycyclic

/-- `ofPolycyclic` preserves multiplication. -/
@[grind =] theorem ofPolycyclic_mul (x y : PolycyclicMonoid α) :
    ofPolycyclic (x * y) = ofPolycyclic x * ofPolycyclic y :=
  map_mul ofPolycyclic x y

/-- `ofPolycyclic` preserves `star`. -/
@[simp, grind =] theorem ofPolycyclic_star (x : PolycyclicMonoid α) :
    ofPolycyclic (star x) = star (ofPolycyclic x) :=
  InverseSemigroup.map_star ofPolycyclic.toMulHom x

/-- `ofPolycyclic x = 0` holds if and only if `x = 0`. -/
@[grind =] theorem ofPolycyclic_eq_zero_iff {x : PolycyclicMonoid α} :
    ofPolycyclic x = 0 ↔ x = 0 :=
  ofPolycyclic.injective.eq_iff' ofPolycyclic_zero

/-- `toPolycyclic` preserves `0`. -/
@[simp, grind =] theorem toPolycyclic_zero :
    toPolycyclic (0 : CompactPolycyclicMonoid α) = 0 :=
  MulEquiv.map_zero_of_mulZeroClass toPolycyclic

/-- `toPolycyclic` preserves `1`. -/
@[grind =] theorem toPolycyclic_one :
    toPolycyclic (1 : CompactPolycyclicMonoid α) = 1 :=
  map_one toPolycyclic

/-- `toPolycyclic` preserves multiplication. -/
@[grind =] theorem toPolycyclic_mul (x y : CompactPolycyclicMonoid α) :
    toPolycyclic (x * y) = toPolycyclic x * toPolycyclic y :=
  map_mul toPolycyclic x y

/-- `toPolycyclic` preserves `star`. -/
@[simp, grind =] theorem toPolycyclic_star (x : CompactPolycyclicMonoid α) :
    toPolycyclic (star x) = star (toPolycyclic x) :=
  InverseSemigroup.map_star toPolycyclic.toMulHom x

/-- `toPolycyclic x = 0` holds if and only if `x = 0`. -/
@[grind =] theorem toPolycyclic_eq_zero_iff {x : CompactPolycyclicMonoid α} :
    toPolycyclic x = 0 ↔ x = 0 :=
  toPolycyclic.injective.eq_iff' toPolycyclic_zero

/-- `ofPolycyclic (toPolycyclic x) = x`. -/
@[simp, grind =] theorem ofPolycyclic_toPolycyclic (x : CompactPolycyclicMonoid α) :
    ofPolycyclic (toPolycyclic x) = x :=
  ofPolycyclic.apply_symm_apply x

/-- `toPolycyclic (ofPolycyclic x) = x`. -/
@[simp, grind =] theorem toPolycyclic_ofPolycyclic (x : PolycyclicMonoid α) :
    toPolycyclic (ofPolycyclic x) = x :=
  ofPolycyclic.symm_apply_apply x

/-- `CompactPolycyclicMonoid α` is nontrivial (`0 ≠ 1`) for every type `α`. -/
instance instNontrivial : Nontrivial (CompactPolycyclicMonoid α) :=
  ofPolycyclic.injective.nontrivial

/-- `CompactPolycyclicMonoid α` is infinite whenever `α` is nonempty. -/
instance instInfinite [Nonempty α] : Infinite (CompactPolycyclicMonoid α) :=
  Infinite.of_injective ofPolycyclic ofPolycyclic.injective

/-- `CompactPolycyclicMonoid α` is a polycyclic monoid whenever `α` is nontrivial. -/
instance instIsPolycyclicMonoid [Nontrivial α] :
    IsPolycyclicMonoid (CompactPolycyclicMonoid α) :=
  PaperLib.MulEquiv.isPolycyclicMonoid ofPolycyclic

/-- `CompactPolycyclicMonoid α` is a polycyclic monoid if and only if `α` is nontrivial. -/
theorem isPolycyclicMonoid_iff_nontrivial :
    IsPolycyclicMonoid (CompactPolycyclicMonoid α) ↔ Nontrivial α :=
  ⟨fun h ↦ PolycyclicMonoid.isPolycyclicMonoid_iff_nontrivial.mp
    (have := h; PaperLib.MulEquiv.isPolycyclicMonoid (toPolycyclic (α := α))),
    fun h ↦ (have := h; inferInstance)⟩

/-- The one-point compactified topology on `CompactPolycyclicMonoid α`, in which a set `U` is open
if and only if `0 ∈ U → Uᶜ.Finite`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (CompactPolycyclicMonoid α) where
  IsOpen U := (0 : CompactPolycyclicMonoid α) ∈ U → Uᶜ.Finite
  isOpen_univ _ := by simpa only [Set.compl_univ] using Set.finite_empty
  isOpen_inter s t hs ht h0 := by
    rw [Set.compl_inter]
    exact (hs h0.1).union (ht h0.2)
  isOpen_sUnion S hS h0 := by
    obtain ⟨s, hsS, h0s⟩ := h0
    exact (hS s hsS h0s).subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hsS))

/-- Definitional formula for openness in `CompactPolycyclicMonoid α`. -/
lemma isOpen_def (U : Set (CompactPolycyclicMonoid α)) :
    IsOpen U = ((0 : CompactPolycyclicMonoid α) ∈ U → Uᶜ.Finite) := rfl

/-- Characterization of open sets in `CompactPolycyclicMonoid α`: `IsOpen U ↔ (0 ∈ U → Uᶜ.Finite)`.
-/
@[grind =] theorem isOpen_iff {U : Set (CompactPolycyclicMonoid α)} :
    IsOpen U ↔ ((0 : CompactPolycyclicMonoid α) ∈ U → Uᶜ.Finite) := Iff.rfl

/-- Every singleton `{a}` with `a ≠ 0` is open (hence `a` is isolated) in
`CompactPolycyclicMonoid α`. -/
theorem isOpen_singleton_of_ne_zero {a : CompactPolycyclicMonoid α} (ha : a ≠ 0) :
    IsOpen ({a} : Set (CompactPolycyclicMonoid α)) :=
  isOpen_iff.mpr fun h0 ↦ False.elim (ha (Set.mem_singleton_iff.mp h0).symm)

/-- Mapping a nonzero element of `CompactPolycyclicMonoid α` to `DiscretePolycyclicMonoid α` via
`PolycyclicMonoid α` yields a nonzero element. -/
theorem toDiscrete_ne_zero {x : CompactPolycyclicMonoid α} (hx : x ≠ 0) :
    DiscretePolycyclicMonoid.ofPolycyclic (toPolycyclic x) ≠ 0 :=
  fun h ↦ hx (toPolycyclic.injective <| DiscretePolycyclicMonoid.ofPolycyclic.injective <| by
    simpa only [DiscretePolycyclicMonoid.ofPolycyclic_zero, toPolycyclic_zero] using h)

private lemma ofDiscrete_ne_zero {y : DiscretePolycyclicMonoid α} (hy : y ≠ 0) :
    ofPolycyclic (DiscretePolycyclicMonoid.toPolycyclic y) ≠ 0 :=
  fun h ↦ hy (DiscretePolycyclicMonoid.toPolycyclic.injective <| ofPolycyclic.injective <| by
    simpa only [ofPolycyclic_zero, DiscretePolycyclicMonoid.toPolycyclic_zero] using h)

/-- Explicit homeomorphism between `CompactPolycyclicMonoid α` and the Alexandroff one-point
compactification `OnePoint {x : DiscretePolycyclicMonoid α // x ≠ 0}` of the discrete space
`{x : DiscretePolycyclicMonoid α // x ≠ 0}`. -/
noncomputable def homeomorphOnePoint (α : Type u) :
    CompactPolycyclicMonoid α ≃ₜ OnePoint {x : DiscretePolycyclicMonoid α // x ≠ 0} := by
  classical
  let X := {x : DiscretePolycyclicMonoid α // x ≠ 0}
  let toFun : CompactPolycyclicMonoid α → OnePoint X := fun x ↦
    if hx : x = 0 then OnePoint.infty
    else ((⟨DiscretePolycyclicMonoid.ofPolycyclic (toPolycyclic x),
      toDiscrete_ne_zero hx⟩ : X) : OnePoint X)
  let invFun : OnePoint X → CompactPolycyclicMonoid α := fun p ↦
    p.elim 0 fun y ↦ ofPolycyclic (DiscretePolycyclicMonoid.toPolycyclic y.val)
  let e : CompactPolycyclicMonoid α ≃ OnePoint X :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        by_cases hx : x = 0
        · simp [toFun, invFun, hx]
        · simp [toFun, invFun, hx]
      right_inv := fun p ↦ by
        induction p using OnePoint.rec with
        | infty => simp [toFun, invFun]
        | coe y =>
          have hy := ofDiscrete_ne_zero y.property
          simp [toFun, invFun, hy] }
  refine e.toHomeomorph fun U ↦ ?_
  by_cases hU : OnePoint.infty ∈ U
  · have h0 : (0 : CompactPolycyclicMonoid α) ∈ e ⁻¹' U := by
      change toFun 0 ∈ U; simp [toFun, hU]
    rw [isOpen_iff, OnePoint.isOpen_iff_of_mem hU]
    have hcomp_iff : (e ⁻¹' U)ᶜ.Finite ↔ (((↑) : X → OnePoint X) ⁻¹' U)ᶜ.Finite := by
      have himg : ((↑) : X → OnePoint X) '' (((↑) : X → OnePoint X) ⁻¹' U)ᶜ = Uᶜ := by
        ext p
        induction p using OnePoint.rec with
        | infty => simp [hU]
        | coe y => simp
      calc (e ⁻¹' U)ᶜ.Finite ↔ (e '' (e ⁻¹' U)ᶜ).Finite :=
            (Set.finite_image_iff e.injective.injOn).symm
        _ ↔ Uᶜ.Finite := by rw [← Set.preimage_compl, e.image_preimage]
        _ ↔ (((↑) : X → OnePoint X) '' (((↑) : X → OnePoint X) ⁻¹' U)ᶜ).Finite := by
            rw [himg]
        _ ↔ (((↑) : X → OnePoint X) ⁻¹' U)ᶜ.Finite :=
            Set.finite_image_iff OnePoint.coe_injective.injOn
    exact ⟨fun hf ↦ ⟨isClosed_discrete _, isCompact_iff_finite.mpr (hcomp_iff.mp (hf h0))⟩,
      fun ⟨_, hc⟩ _ ↦ hcomp_iff.mpr (isCompact_iff_finite.mp hc)⟩
  · have h0 : (0 : CompactPolycyclicMonoid α) ∉ e ⁻¹' U := by
      change toFun 0 ∉ U; simp [toFun, hU]
    rw [isOpen_iff, OnePoint.isOpen_iff_of_notMem hU]
    exact ⟨fun _ ↦ isOpen_discrete _, fun _ hmem ↦ False.elim (h0 hmem)⟩

/-- `homeomorphOnePoint α` maps `0` to `∞`. -/
@[simp, grind =] theorem homeomorphOnePoint_zero (α : Type u) :
    homeomorphOnePoint α 0 = OnePoint.infty := by
  classical
  change (if _ : (0 : CompactPolycyclicMonoid α) = 0 then OnePoint.infty else _) = OnePoint.infty
  split_ifs with h
  · rfl
  · exact False.elim (h rfl)

/-- `homeomorphOnePoint α` maps a nonzero element `x` to `↑⟨ofPolycyclic (toPolycyclic x), hx'⟩`.
-/
@[simp, grind =] theorem homeomorphOnePoint_of_ne_zero {x : CompactPolycyclicMonoid α}
    (hx : x ≠ 0) :
    homeomorphOnePoint α x =
      ((⟨DiscretePolycyclicMonoid.ofPolycyclic (toPolycyclic x), toDiscrete_ne_zero hx⟩ :
        {y : DiscretePolycyclicMonoid α // y ≠ 0}) :
        OnePoint {y : DiscretePolycyclicMonoid α // y ≠ 0}) := by
  classical
  change (if hx' : x = 0 then OnePoint.infty else _) = _
  split_ifs with h
  · exact False.elim (hx h)
  · rfl

/-- `(homeomorphOnePoint α).symm` maps `∞` to `0`. -/
@[simp, grind =] theorem homeomorphOnePoint_symm_infty (α : Type u) :
    (homeomorphOnePoint α).symm OnePoint.infty = 0 := by
  rw [(homeomorphOnePoint α).symm_apply_eq, homeomorphOnePoint_zero]

/-- `(homeomorphOnePoint α).symm` maps a finite point `↑y` to `ofPolycyclic (toPolycyclic y.1)`.
-/
@[simp, grind =] theorem homeomorphOnePoint_symm_some
    (y : {x : DiscretePolycyclicMonoid α // x ≠ 0}) :
    (homeomorphOnePoint α).symm (y : OnePoint _) =
      ofPolycyclic (DiscretePolycyclicMonoid.toPolycyclic y.val) := by
  rw [(homeomorphOnePoint α).symm_apply_eq, homeomorphOnePoint_of_ne_zero
      (ofDiscrete_ne_zero y.property)]
  congr 1

/-- `CompactPolycyclicMonoid α` is compact. -/
instance instCompactSpace : CompactSpace (CompactPolycyclicMonoid α) :=
  (homeomorphOnePoint α).symm.compactSpace

/-- `CompactPolycyclicMonoid α` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (CompactPolycyclicMonoid α) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    exact ⟨{y}ᶜ, {y},
      isOpen_iff.mpr fun _ ↦ by simpa only [compl_compl] using Set.finite_singleton y,
      isOpen_singleton_of_ne_zero hxy.symm, Set.mem_compl hxy, Set.mem_singleton y,
      disjoint_compl_left⟩
  · by_cases hy : y = 0
    · subst hy
      exact ⟨{x}, {x}ᶜ, isOpen_singleton_of_ne_zero hx,
        isOpen_iff.mpr fun _ ↦ by simpa only [compl_compl] using Set.finite_singleton x,
        Set.mem_singleton x, Set.mem_compl hxy.symm, disjoint_compl_right⟩
    · exact ⟨{x}, {y}, isOpen_singleton_of_ne_zero hx, isOpen_singleton_of_ne_zero hy,
        Set.mem_singleton x, Set.mem_singleton y, Set.disjoint_singleton.mpr hxy⟩

/-- `CompactPolycyclicMonoid α` is locally compact (from compactness and Hausdorffness). -/
theorem locallyCompactSpace (α : Type u) : LocallyCompactSpace (CompactPolycyclicMonoid α) :=
  inferInstance

/-- The involution `star` on `CompactPolycyclicMonoid α` is continuous. -/
instance instContinuousStar : ContinuousStar (CompactPolycyclicMonoid α) where
  continuous_star := continuous_def.mpr fun U hU ↦ by
    rw [isOpen_iff] at hU ⊢
    intro h0
    have h0U : (0 : CompactPolycyclicMonoid α) ∈ U := by
      simpa only [Set.mem_preimage, InverseMonoidWithZero.star_zero] using h0
    have hpre : (star ⁻¹' U)ᶜ = star '' Uᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨star x, hx, star_star x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by simpa only [← hyx, star_star]⟩
    rw [hpre]
    exact (hU h0U).image star

/-- Involution `x ↦ star x` as a homeomorphism on `CompactPolycyclicMonoid α`. -/
noncomputable def starHomeomorph (α : Type u) :
    CompactPolycyclicMonoid α ≃ₜ CompactPolycyclicMonoid α where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  continuous_toFun := continuous_star
  continuous_invFun := continuous_star

private lemma finite_two_sided_mul_fiber {a b c : CompactPolycyclicMonoid α} (hc : c ≠ 0) :
    {x : CompactPolycyclicMonoid α | a * x * b = c}.Finite := by
  have hc' : toPolycyclic c ≠ 0 := mt toPolycyclic_eq_zero_iff.mp hc
  have hfib : {x : CompactPolycyclicMonoid α | a * x * b = c} =
      toPolycyclic ⁻¹'
        {y : PolycyclicMonoid α | toPolycyclic a * y * toPolycyclic b = toPolycyclic c} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro hx
      rw [← toPolycyclic_mul, ← toPolycyclic_mul, hx]
    · intro hy
      exact toPolycyclic.injective (by simpa only [toPolycyclic_mul] using hy)
  rw [hfib]
  exact (PolycyclicMonoid.finite_mul_eq_fiber_of_ne_zero hc').preimage toPolycyclic.injective.injOn

/-- `CompactPolycyclicMonoid α` has separately continuous multiplication (a compact Hausdorff
semitopological monoid). -/
instance instSeparatelyContinuousMul : SeparatelyContinuousMul (CompactPolycyclicMonoid α) where
  continuous_const_mul {a} := continuous_def.mpr fun U hU ↦ by
    rw [isOpen_iff] at hU ⊢
    intro h0
    have h0U : (0 : CompactPolycyclicMonoid α) ∈ U := by
      simpa only [Set.mem_preimage, mul_zero] using h0
    have hcompl : ((a * ·) ⁻¹' U)ᶜ =
        ⋃ c ∈ Uᶜ, {x : CompactPolycyclicMonoid α | a * x * 1 = c} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, mul_one,
        exists_prop, exists_eq_right']
    rw [hcompl]
    exact (hU h0U).biUnion fun c hc ↦
      finite_two_sided_mul_fiber fun hc0 ↦ hc (hc0 ▸ h0U)
  continuous_mul_const {b} := continuous_def.mpr fun U hU ↦ by
    rw [isOpen_iff] at hU ⊢
    intro h0
    have h0U : (0 : CompactPolycyclicMonoid α) ∈ U := by
      simpa only [Set.mem_preimage, zero_mul] using h0
    have hcompl : ((· * b) ⁻¹' U)ᶜ =
        ⋃ c ∈ Uᶜ, {x : CompactPolycyclicMonoid α | 1 * x * b = c} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, one_mul,
        exists_prop, exists_eq_right']
    rw [hcompl]
    exact (hU h0U).biUnion fun c hc ↦
      finite_two_sided_mul_fiber fun hc0 ↦ hc (hc0 ▸ h0U)

/-- For every nonempty alphabet `α`, `CompactPolycyclicMonoid α` is not discrete. -/
theorem not_discreteTopology {α : Type u} [Nonempty α] :
    ¬ DiscreteTopology (CompactPolycyclicMonoid α) := by
  intro _
  have hopen : IsOpen ({(0 : CompactPolycyclicMonoid α)} : Set (CompactPolycyclicMonoid α)) :=
    isOpen_discrete _
  have hfin : ({(0 : CompactPolycyclicMonoid α)}ᶜ : Set (CompactPolycyclicMonoid α)).Finite :=
    (isOpen_iff.mp hopen) (Set.mem_singleton 0)
  exact (Set.finite_singleton (0 : CompactPolycyclicMonoid α)).infinite_compl hfin

/-- Any injective family into `CompactPolycyclicMonoid α` converges to `0` along `Filter.cofinite`.
-/
theorem tendsto_zero_of_injective {ι : Type*} {f : ι → CompactPolycyclicMonoid α}
    (hf : Function.Injective f) :
    Filter.Tendsto f Filter.cofinite (𝓝 0) := by
  refine tendsto_nhds.mpr fun U hU h0U ↦ ?_
  rw [Filter.mem_cofinite]
  exact ((isOpen_iff.mp hU) h0U).preimage hf.injOn

private lemma pow_of_injective {α : Type u} (a : α) :
    Function.Injective (fun n : ℕ ↦ (FreeMonoid.of a : FreeMonoid α) ^ n) := by
  intro m n hmn
  have hlen : ∀ k : ℕ, ((FreeMonoid.of a : FreeMonoid α) ^ k).toList.length = k := fun k ↦ by
    induction k with
    | zero => simp only [pow_zero, FreeMonoid.toList_one, List.length_nil]
    | succ k ih =>
      rw [pow_succ, FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
        List.length_singleton, ih]
  have := congrArg (fun w : FreeMonoid α ↦ w.toList.length) hmn
  simpa only [hlen] using this

/-- For every letter `a : α`, the sequence `n ↦ (ofPolycyclic (gen a)) ^ n` converges to `0` in
`CompactPolycyclicMonoid α`. -/
theorem tendsto_gen_pow_zero (a : α) :
    Filter.Tendsto (fun n : ℕ ↦ ofPolycyclic (PolycyclicMonoid.gen a) ^ n) Filter.atTop (𝓝 0) := by
  rw [← Nat.cofinite_eq_atTop]
  refine tendsto_zero_of_injective fun m n hmn ↦ pow_of_injective a ?_
  apply PolycyclicMonoid.posHom_injective
  apply ofPolycyclic.injective
  simpa only [map_pow, PolycyclicMonoid.posHom_of] using hmn

/-- For every letter `a : α`, the sequence `n ↦ (star (ofPolycyclic (gen a))) ^ n` converges to `0`
in `CompactPolycyclicMonoid α`. -/
theorem tendsto_star_gen_pow_zero (a : α) :
    Filter.Tendsto (fun n : ℕ ↦ star (ofPolycyclic (PolycyclicMonoid.gen a)) ^ n)
      Filter.atTop (𝓝 0) := by
  simpa only [← star_pow, InverseMonoidWithZero.star_zero] using (tendsto_gen_pow_zero a).star

/-- For every nonempty alphabet `α`, multiplication on `CompactPolycyclicMonoid α` is not jointly
continuous. -/
theorem not_continuousMul {α : Type u} [Nonempty α] :
    ¬ ContinuousMul (CompactPolycyclicMonoid α) := by
  intro _
  obtain ⟨a⟩ := ‹Nonempty α›
  let g : CompactPolycyclicMonoid α := ofPolycyclic (PolycyclicMonoid.gen a)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ g ^ n * star g ^ n) Filter.atTop (𝓝 (0 * 0)) :=
    (tendsto_gen_pow_zero a).mul (tendsto_star_gen_pow_zero a)
  have hconst : ∀ n : ℕ, g ^ n * star g ^ n = 1 := fun n ↦ by
    rw [← star_pow]
    calc g ^ n * star (g ^ n) =
          ofPolycyclic (PolycyclicMonoid.posHom (FreeMonoid.of a ^ n) *
            star (PolycyclicMonoid.posHom (FreeMonoid.of a ^ n))) := by
          simp only [g, map_mul, ofPolycyclic_star, map_pow, PolycyclicMonoid.posHom_of]
      _ = 1 := by rw [PolycyclicMonoid.posHom_mul_star_posHom_self, ofPolycyclic_one]
  simp only [hconst, mul_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end AlgebraAndTopology

section LiftingAndCharacterization

/-- Any multiplicative equivalence from an inverse monoid with zero `S` onto `PolycyclicMonoid α`
whose open sets are precisely `{U | 0 ∈ U → Uᶜ.Finite}` lifts to a topological multiplicative
isomorphism onto `CompactPolycyclicMonoid α`. -/
@[expose] noncomputable def continuousMulEquivOfMulEquiv {S : Type v} [InverseMonoidWithZero S]
    [TopologicalSpace S] {α : Type u} (e : S ≃* PolycyclicMonoid α)
    (hOpen : ∀ U : Set S, IsOpen U ↔ ((0 : S) ∈ U → Uᶜ.Finite)) :
    S ≃ₜ* CompactPolycyclicMonoid α :=
  (e.trans ofPolycyclic).toContinuousMulEquiv fun U ↦ by
    have he0 : (e.trans ofPolycyclic) 0 = 0 := MulEquiv.map_zero_of_mulZeroClass _
    rw [hOpen ((e.trans ofPolycyclic) ⁻¹' U), isOpen_iff]
    have h0_iff : (0 : S) ∈ (e.trans ofPolycyclic) ⁻¹' U ↔
        (0 : CompactPolycyclicMonoid α) ∈ U := by
      rw [Set.mem_preimage, he0]
    have hfin_iff : (((e.trans ofPolycyclic) ⁻¹' U)ᶜ).Finite ↔ Uᶜ.Finite := by
      rw [← Set.preimage_compl]
      refine ⟨fun hf ↦ ?_, fun hf ↦ hf.preimage (e.trans ofPolycyclic).injective.injOn⟩
      have himg : ⇑(e.trans ofPolycyclic) '' (⇑(e.trans ofPolycyclic) ⁻¹' Uᶜ) = Uᶜ :=
        (e.trans ofPolycyclic).surjective.image_preimage Uᶜ
      exact himg ▸ hf.image (e.trans ofPolycyclic)
    rw [h0_iff, hfin_iff]

/-- Evaluation formula for `CompactPolycyclicMonoid.continuousMulEquivOfMulEquiv`. -/
@[simp, grind =] theorem continuousMulEquivOfMulEquiv_apply {S : Type v}
    [InverseMonoidWithZero S] [TopologicalSpace S] {α : Type u} (e : S ≃* PolycyclicMonoid α)
    (hOpen : ∀ U : Set S, IsOpen U ↔ ((0 : S) ∈ U → Uᶜ.Finite)) (x : S) :
    continuousMulEquivOfMulEquiv e hOpen x = ofPolycyclic (e x) := rfl

/-- Inverse evaluation formula for `CompactPolycyclicMonoid.continuousMulEquivOfMulEquiv`. -/
@[simp, grind =] theorem continuousMulEquivOfMulEquiv_symm_apply {S : Type v}
    [InverseMonoidWithZero S] [TopologicalSpace S] {α : Type u} (e : S ≃* PolycyclicMonoid α)
    (hOpen : ∀ U : Set S, IsOpen U ↔ ((0 : S) ∈ U → Uᶜ.Finite))
    (y : CompactPolycyclicMonoid α) :
    (continuousMulEquivOfMulEquiv e hOpen).symm y = e.symm (toPolycyclic y) := rfl

/-- On any topological space `S` with a distinguished point `0`, the one-point-compactification
topology condition `∀ U, IsOpen U ↔ (0 ∈ U → Uᶜ.Finite)` holds if and only if `S` is compact,
$T_1$, and every `a ≠ 0` is isolated. -/
theorem isOpen_iff_compact_t1_isolated {S : Type v} [Zero S] [TopologicalSpace S] :
    (∀ U : Set S, IsOpen U ↔ ((0 : S) ∈ U → Uᶜ.Finite)) ↔
      CompactSpace S ∧ T1Space S ∧ ∀ a : S, a ≠ 0 → IsOpen ({a} : Set S) := by
  constructor
  · intro hOpen
    refine ⟨⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩, ⟨fun x ↦ ?_⟩,
      fun a ha ↦ (hOpen {a}).mpr fun h0 ↦ False.elim (ha (Set.mem_singleton_iff.mp h0).symm)⟩
    · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ (0 : S)))
      have hfin : ((U i₀)ᶜ).Finite := (hOpen (U i₀)).mp (hUo i₀) hi₀
      classical
      choose idx hidx using fun x : ↥((U i₀)ᶜ) ↦ Set.mem_iUnion.mp (hUcov (Set.mem_univ x.val))
      let _ : Fintype ↥((U i₀)ᶜ) := hfin.fintype
      let t : Finset ι := insert i₀ (Finset.univ.image idx)
      refine ⟨t, fun y _ ↦ ?_⟩
      by_cases hy : y ∈ U i₀
      · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ _, hy⟩
      · refine Set.mem_iUnion₂.mpr ⟨idx ⟨y, hy⟩, Finset.mem_insert_of_mem ?_, hidx ⟨y, hy⟩⟩
        exact Finset.mem_image_of_mem idx (Finset.mem_univ _)
    · rw [← isOpen_compl_iff, hOpen]
      intro _
      simpa only [compl_compl] using Set.finite_singleton x
  · rintro ⟨_, _, hiso⟩ U
    constructor
    · intro hU h0
      have hK : IsCompact Uᶜ := hU.isClosed_compl.isCompact
      have hcov : Uᶜ ⊆ ⋃ a ∈ Uᶜ, ({a} : Set S) := fun x hx ↦
        Set.mem_biUnion hx (Set.mem_singleton x)
      have ho : ∀ a ∈ Uᶜ, IsOpen ({a} : Set S) := fun a ha ↦
        hiso a fun ha0 ↦ ha (ha0 ▸ h0)
      obtain ⟨F, -, hFfin, hFcov⟩ := hK.elim_finite_subcover_image ho hcov
      exact (hFfin.biUnion fun a _ ↦ Set.finite_singleton a).subset hFcov
    · intro hfin
      by_cases h0 : (0 : S) ∈ U
      · rw [← isClosed_compl_iff]
        exact (hfin h0).isClosed
      · have hUeq : U = ⋃ a ∈ U, ({a} : Set S) := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_right']
        rw [hUeq]
        exact isOpen_biUnion fun a ha ↦ hiso a fun ha0 ↦ h0 (ha0 ▸ ha)

/-- A topological inverse monoid with zero `S` equipped with `e : S ≃* PolycyclicMonoid α` is
topologically isomorphic to `CompactPolycyclicMonoid α` if and only if `S` is compact, $T_1$, and
every nonzero element is isolated. -/
theorem continuousMulEquiv_iff_compact_t1_isolated {S : Type v} [InverseMonoidWithZero S]
    [TopologicalSpace S] {α : Type u} (e : S ≃* PolycyclicMonoid α) :
    Nonempty (S ≃ₜ* CompactPolycyclicMonoid α) ↔
      CompactSpace S ∧ T1Space S ∧ ∀ a : S, a ≠ 0 → IsOpen ({a} : Set S) := by
  rw [← isOpen_iff_compact_t1_isolated]
  refine ⟨fun ⟨φ⟩ U ↦ ?_, fun hOpen ↦ ⟨continuousMulEquivOfMulEquiv e hOpen⟩⟩
  have h0 : φ 0 = 0 := map_zero φ.toMulEquiv
  rw [← φ.toHomeomorph.isOpen_image, isOpen_iff]
  have hmem : (0 : CompactPolycyclicMonoid α) ∈ φ.toHomeomorph '' U ↔
      (0 : S) ∈ U := by
    change (0 : CompactPolycyclicMonoid α) ∈ φ '' U ↔ (0 : S) ∈ U
    rw [← h0, Set.mem_image]
    exact ⟨fun ⟨x, hxU, hx0⟩ ↦ φ.injective hx0 ▸ hxU, fun h0U ↦ ⟨0, h0U, rfl⟩⟩
  have himg_compl : (φ.toHomeomorph '' U)ᶜ = φ.toHomeomorph '' Uᶜ :=
    φ.toEquiv.image_compl U |>.symm
  rw [hmem, himg_compl, Set.finite_image_iff φ.toHomeomorph.injective.injOn]

/-- Any bijection `e : α ≃ β` induces a topological multiplicative isomorphism
`CompactPolycyclicMonoid α ≃ₜ* CompactPolycyclicMonoid β`. -/
noncomputable def continuousMulEquivCongr {α : Type u} {β : Type v} (e : α ≃ β) :
    CompactPolycyclicMonoid α ≃ₜ* CompactPolycyclicMonoid β :=
  continuousMulEquivOfMulEquiv (toPolycyclic.trans (PolycyclicMonoid.congr e)) <|
    fun U ↦ by rw [isOpen_iff]

end LiftingAndCharacterization

end CompactPolycyclicMonoid

/-- The compactified $\kappa$-polycyclic monoid $\mathcal{P}_\kappa^c$ for a cardinal $\kappa$. -/
abbrev CompactCardinalPolycyclicMonoid (κ : Cardinal.{u}) : Type u :=
  CompactPolycyclicMonoid κ.out

/-- For every cardinal $\kappa \ge 2$, `CompactCardinalPolycyclicMonoid κ` is a polycyclic monoid.
-/
theorem isPolycyclicMonoid_compactCardinalPolycyclicMonoid {κ : Cardinal.{u}} (hκ : 2 ≤ κ) :
    IsPolycyclicMonoid (CompactCardinalPolycyclicMonoid κ) := by
  have : Nontrivial κ.out := nontrivial_out_of_two_le hκ
  exact inferInstance

/-- `CompactCardinalPolycyclicMonoid κ` is a polycyclic monoid if and only if $2 \le \kappa$. -/
theorem isPolycyclicMonoid_compactCardinalPolycyclicMonoid_iff {κ : Cardinal.{u}} :
    IsPolycyclicMonoid (CompactCardinalPolycyclicMonoid κ) ↔ 2 ≤ κ := by
  rw [CompactPolycyclicMonoid.isPolycyclicMonoid_iff_nontrivial, nontrivial_iff,
    ← Cardinal.two_le_iff, Cardinal.mk_out]

/-- For every cardinal $\kappa \ge 2$, `CompactCardinalPolycyclicMonoid κ` is not discrete. -/
theorem not_discreteTopology_compactCardinalPolycyclicMonoid {κ : Cardinal.{u}} (hκ : 2 ≤ κ) :
    ¬ DiscreteTopology (CompactCardinalPolycyclicMonoid κ) := by
  have : Nontrivial κ.out := nontrivial_out_of_two_le hκ
  exact CompactPolycyclicMonoid.not_discreteTopology

/-- For every cardinal $\kappa \ge 2$, multiplication on `CompactCardinalPolycyclicMonoid κ` is
not jointly continuous. -/
theorem not_continuousMul_compactCardinalPolycyclicMonoid {κ : Cardinal.{u}} (hκ : 2 ≤ κ) :
    ¬ ContinuousMul (CompactCardinalPolycyclicMonoid κ) := by
  have : Nontrivial κ.out := nontrivial_out_of_two_le hκ
  exact CompactPolycyclicMonoid.not_continuousMul

/-! ### 3. Classification, Rank Uniqueness, and Mutual Exclusivity -/

section Classification

/-- `DiscretePolycyclicMonoid α` and `DiscretePolycyclicMonoid β` are topologically isomorphic if
and only if `Cardinal.mk α = Cardinal.mk β`. -/
theorem discretePolycyclicMonoid_continuousMulEquiv_iff {α β : Type u} :
    Nonempty (DiscretePolycyclicMonoid α ≃ₜ* DiscretePolycyclicMonoid β) ↔
      Cardinal.mk α = Cardinal.mk β := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · exact PolycyclicMonoid.nonempty_mulEquiv_iff_cardinal_eq.mp
      ⟨(DiscretePolycyclicMonoid.toPolycyclic.trans φ.toMulEquiv).trans
        DiscretePolycyclicMonoid.ofPolycyclic⟩
  · obtain ⟨e⟩ := Cardinal.eq.mp hcard
    exact ⟨DiscretePolycyclicMonoid.continuousMulEquivCongr e⟩

/-- `CompactPolycyclicMonoid α` and `CompactPolycyclicMonoid β` are topologically isomorphic if and
only if `Cardinal.mk α = Cardinal.mk β`. -/
theorem compactPolycyclicMonoid_continuousMulEquiv_iff {α β : Type u} :
    Nonempty (CompactPolycyclicMonoid α ≃ₜ* CompactPolycyclicMonoid β) ↔
      Cardinal.mk α = Cardinal.mk β := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · exact PolycyclicMonoid.nonempty_mulEquiv_iff_cardinal_eq.mp
      ⟨(CompactPolycyclicMonoid.toPolycyclic.trans φ.toMulEquiv).trans
        CompactPolycyclicMonoid.ofPolycyclic⟩
  · obtain ⟨e⟩ := Cardinal.eq.mp hcard
    exact ⟨CompactPolycyclicMonoid.continuousMulEquivCongr e⟩

/-- `DiscreteCardinalPolycyclicMonoid κ` and `DiscreteCardinalPolycyclicMonoid μ` are
topologically isomorphic if and only if `κ = μ`. -/
theorem discreteCardinalPolycyclicMonoid_continuousMulEquiv_iff {κ μ : Cardinal.{u}} :
    Nonempty (DiscreteCardinalPolycyclicMonoid κ ≃ₜ* DiscreteCardinalPolycyclicMonoid μ) ↔
      κ = μ := by
  simpa only [Cardinal.mk_out] using
    (discretePolycyclicMonoid_continuousMulEquiv_iff (α := κ.out) (β := μ.out))

/-- `CompactCardinalPolycyclicMonoid κ` and `CompactCardinalPolycyclicMonoid μ` are topologically
isomorphic if and only if `κ = μ`. -/
theorem compactCardinalPolycyclicMonoid_continuousMulEquiv_iff {κ μ : Cardinal.{u}} :
    Nonempty (CompactCardinalPolycyclicMonoid κ ≃ₜ* CompactCardinalPolycyclicMonoid μ) ↔
      κ = μ := by
  simpa only [Cardinal.mk_out] using
    (compactPolycyclicMonoid_continuousMulEquiv_iff (α := κ.out) (β := μ.out))

/-- Whenever `α` is nonempty, there is no topological multiplicative isomorphism between
`DiscretePolycyclicMonoid α` and `CompactPolycyclicMonoid β`. -/
theorem isEmpty_discrete_continuousMulEquiv_compact_of_nonempty_left
    {α : Type u} {β : Type v} [Nonempty α] :
    IsEmpty (DiscretePolycyclicMonoid α ≃ₜ* CompactPolycyclicMonoid β) :=
  ⟨fun φ ↦ DiscretePolycyclicMonoid.not_compactSpace (φ.symm.toHomeomorph.compactSpace)⟩

/-- Whenever `β` is nonempty, there is no topological multiplicative isomorphism between
`DiscretePolycyclicMonoid α` and `CompactPolycyclicMonoid β`. -/
theorem isEmpty_discrete_continuousMulEquiv_compact_of_nonempty_right
    {α : Type u} {β : Type v} [Nonempty β] :
    IsEmpty (DiscretePolycyclicMonoid α ≃ₜ* CompactPolycyclicMonoid β) :=
  ⟨fun φ ↦ CompactPolycyclicMonoid.not_discreteTopology <|
    discreteTopology_iff_isOpen_singleton.mpr fun y ↦ by
      have hpre : φ.symm ⁻¹' {φ.symm y} = {y} := Set.ext fun z ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, φ.symm.apply_eq_iff_eq]
      rw [← hpre]
      exact (isOpen_discrete {φ.symm y}).preimage φ.symm.continuous⟩

/-- For empty alphabet, `DiscretePolycyclicMonoid Empty` and `CompactPolycyclicMonoid Empty` are
canonically topologically isomorphic (demonstrating sharpness of the nonemptiness hypothesis). -/
noncomputable def discreteEmptyContinuousMulEquivCompactEmpty :
    DiscretePolycyclicMonoid Empty ≃ₜ* CompactPolycyclicMonoid Empty :=
  have : Finite (PolycyclicMonoid Empty) :=
    Finite.of_injective
      (fun x : PolycyclicMonoid Empty ↦ match x with | .zero => none | .elem _ _ => some ())
      (by
        rintro (_ | ⟨u₁, v₁⟩) (_ | ⟨u₂, v₂⟩) h
        · rfl
        · simp at h
        · simp at h
        · simp only [Subsingleton.elim u₁ u₂, Subsingleton.elim v₁ v₂])
  have : Finite (CompactPolycyclicMonoid Empty) :=
    Finite.of_injective CompactPolycyclicMonoid.toPolycyclic
      CompactPolycyclicMonoid.toPolycyclic.injective
  have : DiscreteTopology (CompactPolycyclicMonoid Empty) := Finite.instDiscreteTopology
  { __ := DiscretePolycyclicMonoid.toPolycyclic.trans CompactPolycyclicMonoid.ofPolycyclic
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

end Classification

end Semigroup

end PaperLib
