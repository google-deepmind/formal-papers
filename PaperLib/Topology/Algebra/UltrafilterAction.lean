module

public import PaperLib.Combinatorics.CentralSet.StoneCech
public import PaperLib.Topology.Algebra.SmallestIdeal
public import PaperLib.Topology.Compactification.FilterClosure

/-!
# Stone--Čech Semigroup Subsemigroups and Extended Continuous Actions

This module extends the Stone--Čech semigroup infrastructure from
`PaperLib.Combinatorics.CentralSet.StoneCech`,
`PaperLib.Topology.Algebra.SmallestIdeal`, and
`PaperLib.Topology.Compactification.FilterClosure` with:

1. **Stone--Čech semigroup API extensions (`Ultrafilter`)**: continuity of `Ultrafilter.map`,
   right-multiplication membership and `mul_pure_eq_map`, homomorphism pushforward
   `map_mul_of_mulHom`, and the additive-idempotent transport equivalence
   `isIdempotentElem_map_ofAdd_iff`.
2. **Compact subsemigroups (`Ultrafilter.IsCompactSubsemigroup`)**: nonempty compact subsets of
   `Ultrafilter S` closed under multiplication, bundled `Subsemigroup` and compact Hausdorff
   right-topological semigroup structures, existence of idempotents and minimal idempotents,
   compatibility with `closure (Semigroup.smallestIdeal (Ultrafilter S))`, and
   `isCompactSubsemigroup_filterClosed_iff`.
3. **Stone--Čech extension of compact Hausdorff semigroup actions**:
   `SemigroupAction.ultrafilterAct` and `AddSemigroupAction.ultrafilterVAct`, neighborhood and
   `Tendsto` characterizations, `ultrafilterAct_mul` ($T_{qr} = T_q \circ T_r$), and scoped
   `SemigroupAction (Ultrafilter S) X` / `AddSemigroupAction (Ultrafilter S) X` instances.
4. **Concrete `[Nontrivial]` witnesses**: `pure 0` as a two-sided zero in `(βℕ, *)`, and
   discontinuity of `SemigroupAction.ultrafilterAct p` on `ℕ → Bool` for non-principal ultrafilters
   `p`.

## Main declarations

- `Ultrafilter.map_continuous`, `Ultrafilter.mem_mul_iff_preimage`,
  `Ultrafilter.mem_add_iff_preimage`, `Ultrafilter.mem_mul_iff_setOf`,
  `Ultrafilter.mem_add_iff_setOf`, `Ultrafilter.mul_pure_eq_map`, `Ultrafilter.add_pure_eq_map`,
  `Ultrafilter.map_mul_of_mulHom`, `Ultrafilter.map_add_of_addHom`,
  `Ultrafilter.isIdempotentElem_map_ofAdd_iff`: Stone--Čech semigroup API extensions.
- `Ultrafilter.IsCompactSubsemigroup`, `Ultrafilter.isCompactSubsemigroup_def`,
  `Ultrafilter.isCompactSubsemigroup_iff`, `Ultrafilter.IsCompactSubsemigroup.toSubsemigroup`,
  `Ultrafilter.IsCompactSubsemigroup.compactSpace`,
  `Ultrafilter.IsCompactSubsemigroup.isRightTopologicalSemigroup`,
  `Ultrafilter.IsCompactSubsemigroup.exists_isIdempotentElem`,
  `Ultrafilter.IsCompactSubsemigroup.exists_isIdempotentElem_mem_smallestIdeal`,
  `Ultrafilter.isCompactSubsemigroup_closure_smallestIdeal`,
  `Ultrafilter.isCompactSubsemigroup_filterClosed_iff`: compact subsemigroups of `Ultrafilter S`.
- `SemigroupAction.ultrafilterAct`, `AddSemigroupAction.ultrafilterVAct`,
  `SemigroupAction.ultrafilterAct_def`, `AddSemigroupAction.ultrafilterVAct_def`,
  `SemigroupAction.ultrafilterAct_pure`, `AddSemigroupAction.ultrafilterVAct_pure`,
  `SemigroupAction.continuous_ultrafilterAct`, `AddSemigroupAction.continuous_ultrafilterVAct`,
  `SemigroupAction.ultrafilterAct_eq_iff_tendsto`,
  `AddSemigroupAction.ultrafilterVAct_eq_iff_tendsto`,
  `SemigroupAction.ultrafilterAct_eq_iff`, `AddSemigroupAction.ultrafilterVAct_eq_iff`,
  `SemigroupAction.ultrafilterAct_mul`, `AddSemigroupAction.ultrafilterVAct_add`,
  `Ultrafilter.ultrafilterSMul`, `Ultrafilter.ultrafilterVAdd`,
  `Ultrafilter.ultrafilterSemigroupAction`, `Ultrafilter.ultrafilterAddSemigroupAction`:
  extended compact Hausdorff semigroup actions.
- `Ultrafilter.pure_zero_mul`, `Ultrafilter.mul_pure_zero`,
  `SemigroupAction.exists_nontrivial_ultrafilterAct_not_continuous`: `[Nontrivial]` witnesses.

## References

* John H. Johnson, *A dynamical characterization of C sets*, arXiv:1112.0715 (2011) (source
  licensed under CC BY 3.0).
-/

public section

open Filter Set Topology

/-! ### 1. Stone--Čech Semigroup API Extensions on `Ultrafilter S` -/

namespace Ultrafilter

section MulAPI

open scoped PaperLib.UltrafilterSemigroup

/-- Pushforward `Ultrafilter.map f : Ultrafilter α → Ultrafilter β` is continuous. -/
theorem map_continuous {α β : Type*} (f : α → β) : Continuous (Ultrafilter.map f) :=
  ultrafilterBasis_is_basis.continuous_iff.2 <| Set.forall_mem_range.mpr fun s ↦
    ultrafilter_isOpen_basic (f ⁻¹' s)

/-- Membership in `p * q : Ultrafilter S` expressed via left-translation preimages. -/
@[to_additive (attr := simp, grind =)
  /-- Membership in `p + q : Ultrafilter S` expressed via left-translation preimages. -/]
theorem mem_mul_iff_preimage {S : Type*} [Mul S] {p q : Ultrafilter S} {A : Set S} :
    A ∈ p * q ↔ { x : S | (x * ·) ⁻¹' A ∈ q } ∈ p := Iff.rfl

/-- Set-comprehension form of `Ultrafilter.mem_mul_iff_preimage`. -/
@[to_additive /-- Set-comprehension form of `Ultrafilter.mem_add_iff_preimage`. -/]
theorem mem_mul_iff_setOf {S : Type*} [Mul S] {p q : Ultrafilter S} {A : Set S} :
    A ∈ p * q ↔ { x : S | { y : S | x * y ∈ A } ∈ q } ∈ p := Iff.rfl

/-- Right multiplication by `pure y` agrees with pushforward along `· * y`. -/
@[to_additive (attr := simp)
  /-- Right addition by `pure y` agrees with pushforward along `· + y`. -/]
theorem mul_pure_eq_map {S : Type*} [Mul S] (p : Ultrafilter S) (y : S) :
    p * (pure y : Ultrafilter S) = p.map (· * y) := by
  ext A; simp only [mem_mul_iff_preimage, mem_pure, Set.mem_preimage, mem_map]; rfl

/-- Pushforward along `f : S →ₙ* T` commutes with Stone--Čech multiplication. -/
@[to_additive /-- Pushforward along `f : S →ₙ+ T` commutes with Stone--Čech addition. -/]
theorem map_mul_of_mulHom {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) (p q : Ultrafilter S) :
    (p * q).map f = p.map f * q.map f := by
  ext A; simp only [mem_map, mem_mul_iff_preimage, Set.preimage_preimage, map_mul]; rfl

/-- An ultrafilter `p : Ultrafilter S` satisfies `p + p = p` iff `p.map Multiplicative.ofAdd` is
multiplicatively idempotent. -/
theorem isIdempotentElem_map_ofAdd_iff {S : Type*} [Add S] (p : Ultrafilter S) :
    IsIdempotentElem (p.map Multiplicative.ofAdd) ↔ p + p = p := by
  rw [← Ultrafilter.multiplicativeHomeomorph_apply, isIdempotentElem_iff,
    ← Ultrafilter.multiplicativeHomeomorph_map_add]
  exact (Ultrafilter.multiplicativeHomeomorph S).injective.eq_iff

end MulAPI

/-! ### 2. Compact Subsemigroups of `Ultrafilter S` -/

section CompactSubsemigroup

open scoped PaperLib.UltrafilterSemigroup

variable {S : Type*} [Semigroup S]

/-- A subset `M : Set (Ultrafilter S)` is a *compact subsemigroup* of `Ultrafilter S` if it is
nonempty, compact, and closed under Stone--Čech multiplication. -/
def IsCompactSubsemigroup (M : Set (Ultrafilter S)) : Prop :=
  M.Nonempty ∧ IsCompact M ∧ ∀ ⦃p : Ultrafilter S⦄, p ∈ M → ∀ ⦃q : Ultrafilter S⦄, q ∈ M →
    p * q ∈ M

/-- Definitional unfolding of `Ultrafilter.IsCompactSubsemigroup`. -/
theorem isCompactSubsemigroup_def (M : Set (Ultrafilter S)) :
    IsCompactSubsemigroup M =
      (M.Nonempty ∧ IsCompact M ∧
        ∀ ⦃p : Ultrafilter S⦄, p ∈ M → ∀ ⦃q : Ultrafilter S⦄, q ∈ M → p * q ∈ M) := by rfl

@[simp, grind =]
theorem isCompactSubsemigroup_iff {M : Set (Ultrafilter S)} :
    IsCompactSubsemigroup M ↔
      M.Nonempty ∧ IsCompact M ∧
        ∀ ⦃p : Ultrafilter S⦄, p ∈ M → ∀ ⦃q : Ultrafilter S⦄, q ∈ M → p * q ∈ M := by rfl

/-- A compact subsemigroup is nonempty. -/
theorem IsCompactSubsemigroup.nonempty {M : Set (Ultrafilter S)} (hM : IsCompactSubsemigroup M) :
    M.Nonempty := hM.1

/-- A compact subsemigroup is compact. -/
theorem IsCompactSubsemigroup.isCompact {M : Set (Ultrafilter S)} (hM : IsCompactSubsemigroup M) :
    IsCompact M := hM.2.1

/-- A compact subsemigroup is closed in `Ultrafilter S`. -/
theorem IsCompactSubsemigroup.isClosed {M : Set (Ultrafilter S)} (hM : IsCompactSubsemigroup M) :
    IsClosed M := hM.isCompact.isClosed

/-- A compact subsemigroup is closed under multiplication. -/
theorem IsCompactSubsemigroup.mul_mem {M : Set (Ultrafilter S)} (hM : IsCompactSubsemigroup M)
    {p q : Ultrafilter S} (hp : p ∈ M) (hq : q ∈ M) : p * q ∈ M := hM.2.2 hp hq

/-- Bundled `Subsemigroup (Ultrafilter S)` underlying a compact subsemigroup `M`. -/
@[expose] def IsCompactSubsemigroup.toSubsemigroup {M : Set (Ultrafilter S)}
    (hM : IsCompactSubsemigroup M) : Subsemigroup (Ultrafilter S) where
  carrier := M
  mul_mem' := hM.mul_mem

@[simp, grind =]
theorem IsCompactSubsemigroup.coe_toSubsemigroup {M : Set (Ultrafilter S)}
    (hM : IsCompactSubsemigroup M) : (hM.toSubsemigroup : Set (Ultrafilter S)) = M := rfl

@[simp, grind =]
theorem IsCompactSubsemigroup.mem_toSubsemigroup_iff {M : Set (Ultrafilter S)}
    (hM : IsCompactSubsemigroup M) {p : Ultrafilter S} : p ∈ hM.toSubsemigroup ↔ p ∈ M := Iff.rfl

/-- A compact subsemigroup of `Ultrafilter S` is compact as a subtype `hM.toSubsemigroup`. -/
theorem IsCompactSubsemigroup.compactSpace {M : Set (Ultrafilter S)}
    (hM : IsCompactSubsemigroup M) : CompactSpace hM.toSubsemigroup :=
  isCompact_iff_compactSpace.mp hM.isCompact

/-- A compact subsemigroup of `Ultrafilter S` is nonempty as a subtype `hM.toSubsemigroup`. -/
theorem IsCompactSubsemigroup.nonempty_subtype {M : Set (Ultrafilter S)}
    (hM : IsCompactSubsemigroup M) : Nonempty hM.toSubsemigroup := hM.nonempty.to_subtype

/-- A compact subsemigroup of `Ultrafilter S` inherits `IsRightTopologicalSemigroup`. -/
theorem IsCompactSubsemigroup.isRightTopologicalSemigroup {M : Set (Ultrafilter S)}
    (hM : IsCompactSubsemigroup M) : IsRightTopologicalSemigroup hM.toSubsemigroup :=
  Subsemigroup.instIsRightTopologicalSemigroup hM.toSubsemigroup

/-- Every compact subsemigroup of `Ultrafilter S` contains an idempotent ultrafilter. -/
theorem IsCompactSubsemigroup.exists_isIdempotentElem {M : Set (Ultrafilter S)}
    (hM : IsCompactSubsemigroup M) : ∃ e ∈ M, IsIdempotentElem e := by
  have _ : CompactSpace hM.toSubsemigroup := hM.compactSpace
  have _ : Nonempty hM.toSubsemigroup := hM.nonempty_subtype
  have _ : IsRightTopologicalSemigroup hM.toSubsemigroup := hM.isRightTopologicalSemigroup
  obtain ⟨e, he_idem⟩ :=
    Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := hM.toSubsemigroup)
  exact ⟨e.val, e.property, isIdempotentElem_iff.mpr (congrArg Subtype.val he_idem.eq)⟩

/-- Every compact subsemigroup of `Ultrafilter S` contains an idempotent in its smallest ideal. -/
theorem IsCompactSubsemigroup.exists_isIdempotentElem_mem_smallestIdeal {M : Set (Ultrafilter S)}
    (hM : IsCompactSubsemigroup M) :
    ∃ e : hM.toSubsemigroup,
      e ∈ Semigroup.smallestIdeal hM.toSubsemigroup ∧ IsIdempotentElem e := by
  have _ : CompactSpace hM.toSubsemigroup := hM.compactSpace
  have _ : Nonempty hM.toSubsemigroup := hM.nonempty_subtype
  have _ : IsRightTopologicalSemigroup hM.toSubsemigroup := hM.isRightTopologicalSemigroup
  exact Semigroup.exists_isIdempotentElem_mem_smallestIdeal (S := hM.toSubsemigroup)

/-- A nonempty intersection of two compact subsemigroups is again a compact subsemigroup. -/
theorem IsCompactSubsemigroup.inter {M N : Set (Ultrafilter S)} (hM : IsCompactSubsemigroup M)
    (hN : IsCompactSubsemigroup N) (hne : (M ∩ N).Nonempty) : IsCompactSubsemigroup (M ∩ N) :=
  ⟨hne, hM.isCompact.inter_right hN.isClosed,
    fun _ hp _ hq ↦ ⟨hM.mul_mem hp.1 hq.1, hN.mul_mem hp.2 hq.2⟩⟩

/-- When `S` is nonempty, `Set.univ : Set (Ultrafilter S)` is a compact subsemigroup. -/
theorem isCompactSubsemigroup_univ [Nonempty S] :
    IsCompactSubsemigroup (Set.univ : Set (Ultrafilter S)) :=
  ⟨Set.univ_nonempty, isCompact_univ, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- For any nonempty semigroup `S`, `closure (Semigroup.smallestIdeal (Ultrafilter S))` is a
compact subsemigroup of `Ultrafilter S`. -/
theorem isCompactSubsemigroup_closure_smallestIdeal [Nonempty S] :
    IsCompactSubsemigroup (closure (Semigroup.smallestIdeal (Ultrafilter S))) :=
  ⟨Semigroup.closure_smallestIdeal_nonempty, Semigroup.isCompact_closure_smallestIdeal,
    fun _ hp _ hq ↦ Semigroup.mul_mem_closure_smallestIdeal hp hq⟩

/-- Characterization of when `filterClosed K` is a compact subsemigroup of `Ultrafilter S`. -/
theorem isCompactSubsemigroup_filterClosed_iff {K : Filter S} :
    IsCompactSubsemigroup (filterClosed K) ↔
      K.NeBot ∧ ∀ ⦃p : Ultrafilter S⦄, p ∈ filterClosed K → ∀ ⦃q : Ultrafilter S⦄,
        q ∈ filterClosed K → p * q ∈ filterClosed K := by
  rw [isCompactSubsemigroup_iff, nonempty_filterClosed_iff]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, isCompact_filterClosed K, h3⟩⟩

/-- A proper filter `K` with multiplicatively closed `filterClosed K` yields a compact
subsemigroup. -/
theorem isCompactSubsemigroup_filterClosed {K : Filter S} [K.NeBot]
    (hmul : ∀ ⦃p : Ultrafilter S⦄, p ∈ filterClosed K → ∀ ⦃q : Ultrafilter S⦄,
      q ∈ filterClosed K → p * q ∈ filterClosed K) :
    IsCompactSubsemigroup (filterClosed K) :=
  isCompactSubsemigroup_filterClosed_iff.mpr ⟨‹K.NeBot›, hmul⟩

end CompactSubsemigroup

end Ultrafilter

/-! ### 3. Stone--Čech Extension of Compact Hausdorff Semigroup Actions -/

section ExtendedAction

open scoped PaperLib.UltrafilterSemigroup

namespace SemigroupAction

/-- Extension of `• : S → X → X` on a topological space `X` to `Ultrafilter S` via
`Ultrafilter.extend (· • x) p`. -/
@[to_additive ultrafilterVAct
  /-- Extension of `+ᵥ : S → X → X` on a topological space `X` to `Ultrafilter S` via
  `Ultrafilter.extend (· +ᵥ x) p`. -/]
noncomputable def ultrafilterAct {S X : Type*} [TopologicalSpace X] [SMul S X]
    (p : Ultrafilter S) (x : X) : X :=
  Ultrafilter.extend (· • x) p

/-- Definitional unfolding of `SemigroupAction.ultrafilterAct`. -/
@[to_additive ultrafilterVAct_def
  /-- Definitional unfolding of `AddSemigroupAction.ultrafilterVAct`. -/]
theorem ultrafilterAct_def {S X : Type*} [TopologicalSpace X] [SMul S X]
    (p : Ultrafilter S) (x : X) :
    ultrafilterAct p x = Ultrafilter.extend (· • x) p := by rfl

/-- On principal ultrafilters `pure s`, `ultrafilterAct` agrees with `s • x` when `X` is
Hausdorff. -/
@[to_additive (attr := simp) ultrafilterVAct_pure
  /-- On principal ultrafilters `pure s`, `ultrafilterVAct` agrees with `s +ᵥ x` when `X` is
  Hausdorff. -/]
theorem ultrafilterAct_pure {S X : Type*} [TopologicalSpace X] [T2Space X] [SMul S X]
    (s : S) (x : X) : ultrafilterAct (pure s) x = s • x :=
  ultrafilter_extend_pure (· • x) s

/-- Orbit evaluation `p ↦ ultrafilterAct p x` is continuous on `Ultrafilter S` whenever `X` is
compact Hausdorff. -/
@[to_additive (attr := continuity, fun_prop) continuous_ultrafilterVAct
  /-- Orbit evaluation `p ↦ ultrafilterVAct p x` is continuous on `Ultrafilter S` whenever `X` is
  compact Hausdorff. -/]
theorem continuous_ultrafilterAct {S X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SMul S X] (x : X) : Continuous (fun p : Ultrafilter S ↦ ultrafilterAct p x) :=
  continuous_ultrafilter_extend (· • x)

/-- Filter convergence characterization of `ultrafilterAct` in a compact Hausdorff space `X`. -/
@[to_additive ultrafilterVAct_eq_iff_tendsto
  /-- Filter convergence characterization of `ultrafilterVAct` in a compact Hausdorff space
  `X`. -/]
theorem ultrafilterAct_eq_iff_tendsto {S X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SMul S X] {p : Ultrafilter S} {x y : X} :
    ultrafilterAct p x = y ↔ Tendsto (· • x) (p : Filter S) (𝓝 y) := by
  rw [ultrafilterAct_def, ultrafilter_extend_eq_iff]; rfl

/-- Neighborhood characterization of `ultrafilterAct` in a compact Hausdorff space `X`. -/
@[to_additive ultrafilterVAct_eq_iff
  /-- Neighborhood characterization of `ultrafilterVAct` in a compact Hausdorff space `X`. -/]
theorem ultrafilterAct_eq_iff {S X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SMul S X] {p : Ultrafilter S} {x y : X} :
    ultrafilterAct p x = y ↔ ∀ U ∈ 𝓝 y, { s : S | s • x ∈ U } ∈ p := by
  rw [ultrafilterAct_eq_iff_tendsto, Filter.tendsto_def]; rfl

/-- Extension of a continuous semigroup action on a compact Hausdorff space `X` satisfies
$T_{qr}(x) = T_q(T_r(x))$ for all $q, r \in \beta S$ and $x \in X$. -/
@[to_additive ultrafilterVAct_add
  /-- Extension of a continuous additive semigroup action on a compact Hausdorff space `X`
  satisfies $T_{q + r}(x) = T_q(T_r(x))$ for all $q, r \in \beta S$ and $x \in X$. -/]
theorem ultrafilterAct_mul {S X : Type*} [Semigroup S] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SemigroupAction S X] [ContinuousConstSMul S X]
    (q r : Ultrafilter S) (x : X) :
    ultrafilterAct (q * r) x = ultrafilterAct q (ultrafilterAct r x) := by
  have hpure : ∀ s : S,
      ultrafilterAct (pure s * r) x = ultrafilterAct (pure s) (ultrafilterAct r x) := by
    intro s
    have h1 : Continuous (fun u : Ultrafilter S ↦ ultrafilterAct (pure s * u) x) :=
      (continuous_ultrafilterAct x).comp (Ultrafilter.continuous_pure_mul s)
    have h2 :
        Continuous (fun u : Ultrafilter S ↦ ultrafilterAct (pure s) (ultrafilterAct u x)) := by
      simpa only [Function.comp_def, ultrafilterAct_pure] using
        (continuous_const_smul s).comp (continuous_ultrafilterAct x)
    exact congrFun (h1.ext_on denseRange_pure h2 fun _ ⟨t, ht⟩ ↦ by
      subst ht; simp only [Ultrafilter.pure_mul_pure, ultrafilterAct_pure, mul_smul]) r
  have hL : Continuous (fun u : Ultrafilter S ↦ ultrafilterAct (u * r) x) :=
    (continuous_ultrafilterAct x).comp (Ultrafilter.continuous_mul_left r)
  have hR : Continuous (fun u : Ultrafilter S ↦ ultrafilterAct u (ultrafilterAct r x)) :=
    continuous_ultrafilterAct (ultrafilterAct r x)
  exact congrFun (hL.ext_on denseRange_pure hR fun _ ⟨s, hs⟩ ↦ hs ▸ hpure s) q

end SemigroupAction

namespace Ultrafilter

/-- Scoped scalar multiplication of `Ultrafilter S` on `X` given by
`SemigroupAction.ultrafilterAct`. -/
@[to_additive
  /-- Scoped additive action of `Ultrafilter S` on `X` given by
  `AddSemigroupAction.ultrafilterVAct`. -/]
noncomputable scoped instance ultrafilterSMul {S X : Type*} [TopologicalSpace X] [SMul S X] :
    SMul (Ultrafilter S) X where
  smul := SemigroupAction.ultrafilterAct

@[to_additive (attr := simp, grind =) vadd_eq_ultrafilterVAct]
theorem smul_eq_ultrafilterAct {S X : Type*} [TopologicalSpace X] [SMul S X]
    (p : Ultrafilter S) (x : X) : p • x = SemigroupAction.ultrafilterAct p x := by rfl

/-- Scoped `SemigroupAction (Ultrafilter S) X` extending a continuous semigroup action of `S` on
a compact Hausdorff space `X`. -/
@[to_additive
  /-- Scoped `AddSemigroupAction (Ultrafilter S) X` extending a continuous additive semigroup
  action of `S` on a compact Hausdorff space `X`. -/]
noncomputable scoped instance ultrafilterSemigroupAction {S X : Type*} [Semigroup S]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SemigroupAction S X]
    [ContinuousConstSMul S X] : SemigroupAction (Ultrafilter S) X where
  mul_smul := SemigroupAction.ultrafilterAct_mul

end Ultrafilter

end ExtendedAction

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

open scoped PaperLib.UltrafilterSemigroup

namespace Ultrafilter

/-- In `(βℕ, *)`, `pure 0` is a left zero. -/
theorem pure_zero_mul (q : Ultrafilter ℕ) : (pure 0 : Ultrafilter ℕ) * q = pure 0 := by
  ext A
  simp only [pure_mul, zero_mul, mem_map, mem_pure]
  by_cases h : (0 : ℕ) ∈ A
  · simp only [h, Set.preimage_const_of_mem, iff_true]
    exact q.univ_mem
  · simp [h]

/-- In `(βℕ, *)`, `pure 0` is a right zero. -/
theorem mul_pure_zero (p : Ultrafilter ℕ) : p * (pure 0 : Ultrafilter ℕ) = pure 0 := by
  ext A
  simp only [mul_pure_eq_map, mul_zero, mem_map, mem_pure]
  by_cases h : (0 : ℕ) ∈ A
  · simp only [h, Set.preimage_const_of_mem, iff_true]
    exact p.univ_mem
  · simp [h]

end Ultrafilter

namespace SemigroupAction

/-- Discontinuity witness for `SemigroupAction.ultrafilterAct`: for the shift action of
`Multiplicative ℕ` on `ℕ → Bool` and the non-principal ultrafilter
`p = (Filter.hyperfilter ℕ).map Multiplicative.ofAdd`, `ultrafilterAct p` is not continuous. -/
theorem exists_nontrivial_ultrafilterAct_not_continuous :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S)
      (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (_ : Nontrivial X)
      (_ : SemigroupAction S X) (_ : ContinuousConstSMul S X) (p : Ultrafilter S),
      (∀ s : S, p ≠ pure s) ∧ ¬ Continuous (ultrafilterAct (X := X) p) := by
  let instAct : SemigroupAction (Multiplicative ℕ) (ℕ → Bool) :=
    { smul := fun n f m ↦ f (m + Multiplicative.toAdd n)
      mul_smul := fun a b f ↦ by
        funext m
        change f (m + Multiplicative.toAdd (a * b)) =
          f (m + Multiplicative.toAdd a + Multiplicative.toAdd b)
        rw [toAdd_mul, add_assoc] }
  let instCont : ContinuousConstSMul (Multiplicative ℕ) (ℕ → Bool) :=
    { continuous_const_smul := fun n ↦
        continuous_pi fun m ↦ continuous_apply (m + Multiplicative.toAdd n) }
  let p : Ultrafilter (Multiplicative ℕ) := (Filter.hyperfilter ℕ).map Multiplicative.ofAdd
  have hp_nonprinc : ∀ s : Multiplicative ℕ, p ≠ pure s := by
    intro s hs
    have hmap := congrArg (Ultrafilter.map Multiplicative.toAdd) hs
    simp only [p, Ultrafilter.map_map, Function.comp_def, toAdd_ofAdd, Ultrafilter.map_id',
      Ultrafilter.map_pure] at hmap
    have hmem : ({s.toAdd} : Set ℕ)ᶜ ∈ Filter.hyperfilter ℕ :=
      Filter.hyperfilter_le_cofinite (Set.finite_singleton s.toAdd).compl_mem_cofinite
    rw [hmap] at hmem
    exact hmem rfl
  refine ⟨Multiplicative ℕ, inferInstance, inferInstance, ℕ → Bool, inferInstance, inferInstance,
    inferInstance, inferInstance, instAct, instCont, p, hp_nonprinc, fun hcont ↦ ?_⟩
  let constTrue : ℕ → Bool := fun _ ↦ true
  let f : ℕ → (ℕ → Bool) := fun k m ↦ decide (m < k)
  have hf_tendsto : Tendsto f atTop (𝓝 constTrue) := by
    rw [tendsto_pi_nhds]; intro m
    refine tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨m + 1, fun k hk ↦ ?_⟩)
    simp [f, constTrue, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hk]
  have hact_true : ultrafilterAct p constTrue = constTrue := by
    rw [ultrafilterAct_eq_iff_tendsto]
    have hconst : (fun s : Multiplicative ℕ ↦ s • constTrue) = fun _ ↦ constTrue := rfl
    rw [hconst]; exact tendsto_const_nhds
  have hact_fk : ∀ k : ℕ, (ultrafilterAct p (f k)) 0 = false := by
    intro k
    have hp_val : ultrafilterAct p (f k) = ultrafilterAct p (f k) := rfl
    rw [ultrafilterAct_eq_iff] at hp_val
    let U : Set (ℕ → Bool) := (fun g : ℕ → Bool ↦ g 0) ⁻¹' {(ultrafilterAct p (f k)) 0}
    have hU : U ∈ 𝓝 (ultrafilterAct p (f k)) :=
      (continuous_apply 0).continuousAt.preimage_mem_nhds
        (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton _))
    have hUp : { s : Multiplicative ℕ | s • f k ∈ U } ∈ p := hp_val U hU
    have hge_k : { s : Multiplicative ℕ | k ≤ Multiplicative.toAdd s } ∈ p := by
      change ({ n : ℕ | k ≤ n } : Set ℕ) ∈ Filter.hyperfilter ℕ
      exact Filter.hyperfilter_le_cofinite (Filter.mem_cofinite.mpr
        ((Set.finite_lt_nat k).subset fun _ hn ↦ Nat.lt_of_not_ge hn))
    obtain ⟨s, hsU, hsk⟩ := p.nonempty_of_mem (Filter.inter_mem hUp hge_k)
    have hsmul0 : (s • f k) 0 = false := by
      change f k (0 + Multiplicative.toAdd s) = false; simp [f, Nat.not_lt.mpr hsk]
    exact (Set.mem_singleton_iff.mp hsU).symm.trans hsmul0
  have hcomp :
      Tendsto (fun k ↦ (ultrafilterAct p (f k)) 0) atTop (𝓝 ((ultrafilterAct p constTrue) 0)) :=
    ((continuous_apply 0).comp hcont).tendsto constTrue |>.comp hf_tendsto
  rw [hact_true] at hcomp
  have hev : ∀ᶠ k in atTop, (ultrafilterAct p (f k)) 0 = true :=
    hcomp (IsOpen.mem_nhds (isOpen_discrete ({true} : Set Bool)) (Set.mem_singleton true))
  obtain ⟨k, hk⟩ := hev.exists
  exact Bool.false_ne_true ((hact_fk k).symm.trans hk)

end SemigroupAction

end Witnesses

end
