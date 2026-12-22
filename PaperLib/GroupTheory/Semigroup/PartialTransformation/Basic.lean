module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Mathlib.Data.Set.Card

/-!
# The Partial Transformation Monoid $\mathcal{P}_X$

This module develops the partial transformation monoid $\mathcal{P}_X$
(`PaperLib.PartialTransformation X`) of partial self-maps on an arbitrary type `X` under
left-to-right diagram composition `(α * β) x = (α x).bind β`, together with its domain, range, and
kernel calculus, partial identities, singleton partial maps, the canonical embedding of the full
transformation monoid `(Function.End X)ᵐᵒᵖ`, von Neumann regularity, Green's relations
$\mathcal{L}, \mathcal{R}, \mathcal{H}, \mathcal{D}$, and height (`Set.ncard`) kernel/range
rigidity on finite types.

## Main declarations

- `PaperLib.PartialTransformation`, `PaperLib.PartialTransformation.instMonoidWithZero`,
  `PaperLib.PartialTransformation.equivOptionFun`,
  `PaperLib.PartialTransformation.card_partialTransformation`: carrier, `MonoidWithZero` structure,
  `Option`-function equivalence, and finite cardinality $(|X| + 1)^{|X|}$.
- `PaperLib.PartialTransformation.dom`, `PaperLib.PartialTransformation.ran`,
  `PaperLib.PartialTransformation.ker`, `PaperLib.PartialTransformation.fixedPoints`,
  `PaperLib.PartialTransformation.partialId`, `PaperLib.PartialTransformation.single`,
  `PaperLib.PartialTransformation.ofEndOp`, `PaperLib.PartialTransformation.isIdempotentElem_iff`,
  `PaperLib.PartialTransformation.isUnit_iff_exists_equiv`: domain, range, kernel relation,
  fixed-point set, partial identities, singleton maps, full transformation monoid embedding,
  idempotent characterization, and unit characterization.
- `PaperLib.PartialTransformation.isRegular`,
  `PaperLib.PartialTransformation.greenLLE_iff_ran_subset`,
  `PaperLib.PartialTransformation.greenL_iff_ran_eq`,
  `PaperLib.PartialTransformation.greenRLE_iff`,
  `PaperLib.PartialTransformation.greenRLE_iff_dom_and_eq`,
  `PaperLib.PartialTransformation.greenR_iff_ker_eq`,
  `PaperLib.PartialTransformation.greenR_iff_dom_and_ker`,
  `PaperLib.PartialTransformation.greenH_iff`,
  `PaperLib.PartialTransformation.greenD_iff_nonempty_ran_equiv`: von Neumann regularity and
  Green's quasi-orders and equivalences on $\mathcal{P}_X$.
- `PaperLib.PartialTransformation.height`,
  `PaperLib.PartialTransformation.height_eq_nat_card_iff_isUnit`,
  `PaperLib.PartialTransformation.dom_mul_eq_of_height_eq`,
  `PaperLib.PartialTransformation.ker_mul_eq_of_height_eq`,
  `PaperLib.PartialTransformation.ran_mul_eq_of_height_eq`,
  `PaperLib.PartialTransformation.greenD_iff_height_eq`,
  `PaperLib.PartialTransformation.exists_greenL_and_not_greenR_fin2`,
  `PaperLib.PartialTransformation.exists_greenR_and_not_greenL_fin2`,
  `PaperLib.PartialTransformation.exists_greenD_and_not_greenL_and_not_greenR_fin2`,
  `PaperLib.PartialTransformation.exists_dom_subset_and_ker_on_dom_not_greenRLE_fin2`: height via
  `Set.ncard`, equal-height rigidity on `[Finite X]`, and concrete `Fin 2` separation witnesses.

## References

- John M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995.
  DOI: 10.1093/oso/9780198511946.001.0001.
- Olexandr Ganyushkin and Volodymyr Mazorchuk, *Classical Finite Transformation Semigroups*,
  Springer London, 2008. DOI: 10.1007/978-1-84800-281-4.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume I*,
  American Mathematical Society, 1961. DOI: 10.1090/surv/007.1.
* B. Ali, M. A. Jada, M. M. Zubairu, *On the Ranks of Semigroup of Order-preserving or
  Order-reversing Partial Contraction Mappings on a Finite Chain*, arXiv:2206.15299 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-- The partial transformation monoid $\mathcal{P}_X$ on a type `X`, whose elements are partial
self-maps `X → Option X` composed in left-to-right diagram order. -/
@[ext]
structure PartialTransformation (X : Type*) where
  /-- Underlying Option-valued map of a partial transformation. -/
  toFun : X → Option X

end PaperLib

namespace PaperLib.PartialTransformation

section AlgebraicStructure

variable {X : Type*}

/-- `FunLike` coercion evaluating a partial transformation `α : PartialTransformation X` as a map
`X → Option X`. -/
instance instFunLike : FunLike (PartialTransformation X) X (Option X) where
  coe α := α.toFun
  coe_injective _ _ h := PartialTransformation.ext h

/-- Pointwise extensionality for `PartialTransformation X`. -/
@[ext]
theorem ext_apply {α β : PartialTransformation X} (h : ∀ x : X, α x = β x) : α = β :=
  DFunLike.ext α β h

/-- `PartialTransformation.toFun` agrees with the `FunLike` coercion. -/
@[simp]
theorem toFun_eq_coe (α : PartialTransformation X) : α.toFun = α := rfl

/-- Coercing `⟨f⟩` back to `X → Option X` yields `f`. -/
@[simp]
theorem coe_mk (f : X → Option X) : ⇑(⟨f⟩ : PartialTransformation X) = f := rfl

/-- Left-to-right diagram multiplication `(α * β) x = (α x).bind β` on `PartialTransformation X`.
-/
instance instMul : Mul (PartialTransformation X) :=
  ⟨fun α β ↦ ⟨fun x ↦ (α x).bind β⟩⟩

/-- Evaluating a product `α * β` at `x` binds `α x` through `β`. -/
@[simp, grind =]
theorem mul_apply (α β : PartialTransformation X) (x : X) : (α * β) x = (α x).bind β := rfl

/-- `(α * β) x = some z` iff there exists an intermediate point `y` with `α x = some y` and
`β y = some z`. -/
@[grind =]
theorem mul_apply_eq_some_iff {α β : PartialTransformation X} {x z : X} :
    (α * β) x = some z ↔ ∃ y : X, α x = some y ∧ β y = some z := by
  rw [mul_apply, Option.bind_eq_some_iff]

/-- The identity partial transformation `x ↦ some x` on `X`. -/
instance instOne : One (PartialTransformation X) :=
  ⟨⟨fun x ↦ some x⟩⟩

/-- Evaluating `1 : PartialTransformation X` at `x` yields `some x`. -/
@[simp, grind =]
theorem one_apply (x : X) : (1 : PartialTransformation X) x = some x := rfl

/-- The empty partial transformation `x ↦ none` on `X`, acting as multiplicative zero. -/
instance instZero : Zero (PartialTransformation X) :=
  ⟨⟨fun _ ↦ none⟩⟩

/-- Evaluating `0 : PartialTransformation X` at `x` yields `none`. -/
@[simp, grind =]
theorem zero_apply (x : X) : (0 : PartialTransformation X) x = none := rfl

/-- `MonoidWithZero` structure on `PartialTransformation X` under left-to-right relational
composition, identity `1`, and empty partial map `0`. -/
instance instMonoidWithZero : MonoidWithZero (PartialTransformation X) where
  mul_assoc α β γ := DFunLike.ext _ _ fun x ↦ by simp [Option.bind_assoc]
  one_mul _ := DFunLike.ext _ _ fun _ ↦ rfl
  mul_one α := DFunLike.ext _ _ fun x ↦ by rw [mul_apply]; cases α x <;> rfl
  zero_mul _ := DFunLike.ext _ _ fun _ ↦ rfl
  mul_zero α := DFunLike.ext _ _ fun x ↦ by rw [mul_apply]; cases α x <;> rfl

/-- Canonical equivalence between `PartialTransformation X` and `X → Option X`. -/
@[expose]
def equivOptionFun : PartialTransformation X ≃ (X → Option X) where
  toFun α := α
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `PartialTransformation.equivOptionFun`. -/
lemma equivOptionFun_def :
    (equivOptionFun : PartialTransformation X ≃ (X → Option X)) =
      ⟨fun α ↦ α, fun f ↦ ⟨f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Applying `equivOptionFun` coerces `α` to `X → Option X`. -/
@[simp, grind =]
theorem equivOptionFun_apply (α : PartialTransformation X) : equivOptionFun α = α := rfl

/-- Applying `equivOptionFun.symm` wraps `f : X → Option X` as `⟨f⟩`. -/
@[simp, grind =]
theorem equivOptionFun_symm_apply (f : X → Option X) : equivOptionFun.symm f = ⟨f⟩ := rfl

/-- Decidable equality on `PartialTransformation X` when `X` is a finite type with decidable
equality. -/
instance instDecidableEq [Fintype X] [DecidableEq X] : DecidableEq (PartialTransformation X) :=
  fun α β ↦ decidable_of_iff (equivOptionFun α = equivOptionFun β) equivOptionFun.injective.eq_iff

/-- Canonical `Inhabited` instance on `PartialTransformation X` given by `0`. -/
instance instInhabited : Inhabited (PartialTransformation X) := ⟨0⟩

/-- `PartialTransformation X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (PartialTransformation X) :=
  Finite.of_equiv (X → Option X) equivOptionFun.symm

/-- Finite type structure on `PartialTransformation X` when `X` is a `Fintype`. -/
noncomputable instance instFintype [Fintype X] : Fintype (PartialTransformation X) := by
  classical exact Fintype.ofEquiv (X → Option X) equivOptionFun.symm

/-- Cardinality of `PartialTransformation X` on a finite type `X`:
$|\mathcal{P}_X| = (|X| + 1)^{|X|}$. -/
@[simp]
theorem card_partialTransformation [Fintype X] :
    Fintype.card (PartialTransformation X) = (Fintype.card X + 1) ^ Fintype.card X := by
  classical
  rw [Fintype.card_congr equivOptionFun, Fintype.card_fun, Fintype.card_option]

/-- When `X` is nonempty, `PartialTransformation X` is nontrivial ($0 \ne 1$). -/
instance instNontrivial [Nonempty X] : Nontrivial (PartialTransformation X) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨⟨0, 1, fun h ↦ by simpa using DFunLike.congr_fun h x⟩⟩

/-- When `X` is empty, `PartialTransformation X` has a unique element. -/
instance instUniqueOfIsEmpty [IsEmpty X] : Unique (PartialTransformation X) where
  default := 0
  uniq _ := DFunLike.ext _ _ fun x ↦ isEmptyElim x

end AlgebraicStructure

section DomainRangeKernel

variable {X : Type*}

/-- Domain $\mathrm{dom}(\alpha) = \{x \in X \mid \alpha(x) \text{ is defined}\}$ of a partial
transformation $\alpha \in \mathcal{P}_X$. -/
@[expose]
def dom (α : PartialTransformation X) : Set X :=
  {x | (α x).isSome}

/-- Definitional unfolding of `PartialTransformation.dom`. -/
lemma dom_def (α : PartialTransformation X) : α.dom = {x | (α x).isSome} := rfl

/-- Membership in `α.dom` holds iff `α x = some y` for some `y : X`. -/
@[grind =]
theorem mem_dom_iff {α : PartialTransformation X} {x : X} :
    x ∈ α.dom ↔ ∃ y : X, α x = some y := by
  rw [dom_def, Set.mem_ofPred_eq, Option.isSome_iff_exists]

/-- Evaluating `α x` yields `none` iff `x ∉ α.dom`. -/
theorem apply_eq_none_iff_notMem_dom {α : PartialTransformation X} {x : X} :
    α x = none ↔ x ∉ α.dom := by
  rw [mem_dom_iff, not_exists, Option.eq_none_iff_forall_ne_some]

/-- The domain of the identity partial transformation is `Set.univ`. -/
@[simp, grind =]
theorem dom_one : (1 : PartialTransformation X).dom = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ mem_dom_iff.mpr ⟨x, rfl⟩

/-- The domain of the empty partial transformation `0` is `∅`. -/
@[simp, grind =]
theorem dom_zero : (0 : PartialTransformation X).dom = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ by simp [mem_dom_iff] at hx

/-- A partial transformation has empty domain iff it equals `0`. -/
@[simp, grind =]
theorem dom_eq_empty_iff {α : PartialTransformation X} : α.dom = ∅ ↔ α = 0 := by
  refine ⟨fun h ↦ DFunLike.ext _ _ fun x ↦ ?_, fun h ↦ h ▸ dom_zero⟩
  rw [zero_apply]
  cases hα : α x with
  | none => rfl
  | some y => exact False.elim (Set.eq_empty_iff_forall_notMem.mp h x (mem_dom_iff.mpr ⟨y, hα⟩))

/-- Explicit description of `(α * β).dom` as `{x | ∃ y, α x = some y ∧ y ∈ β.dom}`. -/
theorem dom_mul (α β : PartialTransformation X) :
    (α * β).dom = {x | ∃ y, α x = some y ∧ y ∈ β.dom} :=
  Set.ext fun x ↦ by
    simp only [mem_dom_iff, mul_apply_eq_some_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨z, y, hxy, hyz⟩ ↦ ⟨y, hxy, z, hyz⟩, fun ⟨y, hxy, z, hyz⟩ ↦ ⟨z, y, hxy, hyz⟩⟩

/-- The domain of a product `α * β` is contained in `α.dom`. -/
theorem dom_mul_subset (α β : PartialTransformation X) : (α * β).dom ⊆ α.dom := fun _ hx ↦ by
  rw [dom_mul, Set.mem_ofPred_eq] at hx
  obtain ⟨y, hy, -⟩ := hx
  exact mem_dom_iff.mpr ⟨y, hy⟩

/-- Range (image) $\mathrm{ran}(\alpha) = \{y \in X \mid \exists x \in X,\, \alpha(x) = y\}$ of a
partial transformation $\alpha \in \mathcal{P}_X$. -/
@[expose]
def ran (α : PartialTransformation X) : Set X :=
  {y | ∃ x, α x = some y}

/-- Definitional unfolding of `PartialTransformation.ran`. -/
lemma ran_def (α : PartialTransformation X) : α.ran = {y | ∃ x, α x = some y} := rfl

/-- Membership in `α.ran` holds iff `α x = some y` for some `x : X`. -/
@[grind =]
theorem mem_ran_iff {α : PartialTransformation X} {y : X} :
    y ∈ α.ran ↔ ∃ x : X, α x = some y := Iff.rfl

/-- The range of the identity partial transformation is `Set.univ`. -/
@[simp, grind =]
theorem ran_one : (1 : PartialTransformation X).ran = Set.univ :=
  Set.eq_univ_of_forall fun y ↦ mem_ran_iff.mpr ⟨y, rfl⟩

/-- The range of the empty partial transformation `0` is `∅`. -/
@[simp, grind =]
theorem ran_zero : (0 : PartialTransformation X).ran = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy ↦ by simp [mem_ran_iff] at hy

/-- A partial transformation has empty range iff it equals `0`. -/
@[simp, grind =]
theorem ran_eq_empty_iff {α : PartialTransformation X} : α.ran = ∅ ↔ α = 0 := by
  refine ⟨fun h ↦ DFunLike.ext _ _ fun x ↦ ?_, fun h ↦ h ▸ ran_zero⟩
  rw [zero_apply]
  cases hα : α x with
  | none => rfl
  | some y => exact False.elim (Set.eq_empty_iff_forall_notMem.mp h y ⟨x, hα⟩)

/-- Explicit description of `(α * β).ran` as `{z | ∃ y ∈ α.ran, β y = some z}`. -/
theorem ran_mul (α β : PartialTransformation X) :
    (α * β).ran = {z | ∃ y ∈ α.ran, β y = some z} :=
  Set.ext fun z ↦ by
    simp only [mem_ran_iff, mul_apply_eq_some_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, y, hxy, hyz⟩ ↦ ⟨y, ⟨x, hxy⟩, hyz⟩, fun ⟨y, ⟨x, hxy⟩, hyz⟩ ↦ ⟨x, y, hxy, hyz⟩⟩

/-- The range of a product `α * β` is contained in `β.ran`. -/
theorem ran_mul_subset (α β : PartialTransformation X) : (α * β).ran ⊆ β.ran := fun _ hz ↦ by
  obtain ⟨x, hx⟩ := mem_ran_iff.mp hz
  obtain ⟨y, -, hyz⟩ := mul_apply_eq_some_iff.mp hx
  exact mem_ran_iff.mpr ⟨y, hyz⟩

/-- When `α.ran ⊆ β.dom`, `(α * β).dom` equals `α.dom`. -/
theorem dom_mul_eq_of_ran_subset_dom {α β : PartialTransformation X} (h : α.ran ⊆ β.dom) :
    (α * β).dom = α.dom :=
  Set.Subset.antisymm (dom_mul_subset α β) fun x hx ↦ by
    obtain ⟨y, hy⟩ := mem_dom_iff.mp hx
    obtain ⟨z, hz⟩ := mem_dom_iff.mp (h ⟨x, hy⟩)
    exact mem_dom_iff.mpr ⟨z, mul_apply_eq_some_iff.mpr ⟨y, hy, hz⟩⟩

/-- When `α.ran ⊆ β.dom`, `(α * β).ran` is the range of the totalized restriction of `β` to
`α.ran`. -/
theorem ran_mul_eq_of_ran_subset_dom {α β : PartialTransformation X} (h : α.ran ⊆ β.dom) :
    (α * β).ran = Set.range fun y : α.ran ↦ (β y.val).get (h y.property) := by
  ext z
  simp only [ran_mul, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
  refine ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, by simp [hyz]⟩, fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, ?_⟩⟩
  rw [← hz]
  exact (Option.some_get (h hy)).symm

/-- When `β.dom ⊆ α.ran`, `(α * β).ran` equals `β.ran`. -/
theorem ran_mul_eq_of_dom_subset_ran {α β : PartialTransformation X} (h : β.dom ⊆ α.ran) :
    (α * β).ran = β.ran :=
  Set.Subset.antisymm (ran_mul_subset α β) fun z hz ↦ by
    obtain ⟨y, hyz⟩ := mem_ran_iff.mp hz
    obtain ⟨x, hxy⟩ := mem_ran_iff.mp (h (mem_dom_iff.mpr ⟨z, hyz⟩))
    exact mem_ran_iff.mpr ⟨x, mul_apply_eq_some_iff.mpr ⟨y, hxy, hyz⟩⟩

/-- Kernel relation $\ker(\alpha) = \{(x, x') \in X \times X \mid \exists y,\, \alpha(x) =
\alpha(x') = \mathrm{some}\,y\}$ of a partial transformation $\alpha \in \mathcal{P}_X$. -/
@[expose]
def ker (α : PartialTransformation X) : Set (X × X) :=
  {p | ∃ y, α p.1 = some y ∧ α p.2 = some y}

/-- Definitional unfolding of `PartialTransformation.ker`. -/
lemma ker_def (α : PartialTransformation X) :
    α.ker = {p | ∃ y, α p.1 = some y ∧ α p.2 = some y} := rfl

/-- Membership of `(x, x')` in `α.ker` holds iff `α x` and `α x'` evaluate to the same `some y`. -/
@[grind =]
theorem mem_ker_iff {α : PartialTransformation X} {x x' : X} :
    (x, x') ∈ α.ker ↔ ∃ y : X, α x = some y ∧ α x' = some y := Iff.rfl

/-- A point `x` belongs to `α.dom` iff `(x, x)` belongs to `α.ker`. -/
theorem mem_dom_iff_diag_mem_ker {α : PartialTransformation X} {x : X} :
    x ∈ α.dom ↔ (x, x) ∈ α.ker := by
  simp only [mem_dom_iff, mem_ker_iff, and_self]

/-- Equal kernels imply equal domains. -/
theorem dom_eq_of_ker_eq {α β : PartialTransformation X} (h : α.ker = β.ker) : α.dom = β.dom :=
  Set.ext fun x ↦ by rw [mem_dom_iff_diag_mem_ker, mem_dom_iff_diag_mem_ker, h]

/-- When `x ∈ α.dom`, `(x, x') ∈ α.ker` is equivalent to `α x = α x'`. -/
theorem mem_ker_iff_apply_eq_of_mem_dom {α : PartialTransformation X} {x x' : X}
    (hx : x ∈ α.dom) : (x, x') ∈ α.ker ↔ α x = α x' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, hy, hy'⟩ := mem_ker_iff.mp h
    exact hy.trans hy'.symm
  · obtain ⟨y, hy⟩ := mem_dom_iff.mp hx
    exact mem_ker_iff.mpr ⟨y, hy, h ▸ hy⟩

/-- Symmetry of the kernel relation `α.ker`. -/
theorem ker_symm {α : PartialTransformation X} {x x' : X} (h : (x, x') ∈ α.ker) :
    (x', x) ∈ α.ker :=
  let ⟨y, hx, hx'⟩ := mem_ker_iff.mp h
  mem_ker_iff.mpr ⟨y, hx', hx⟩

/-- Transitivity of the kernel relation `α.ker`. -/
theorem ker_trans {α : PartialTransformation X} {x x' x'' : X}
    (h₁ : (x, x') ∈ α.ker) (h₂ : (x', x'') ∈ α.ker) : (x, x'') ∈ α.ker := by
  obtain ⟨y₁, hx, hx'₁⟩ := mem_ker_iff.mp h₁
  obtain ⟨y₂, hx'₂, hx''⟩ := mem_ker_iff.mp h₂
  exact mem_ker_iff.mpr ⟨y₁, hx, Option.some.inj (hx'₂.symm.trans hx'₁) ▸ hx''⟩

/-- The kernel of `1 : PartialTransformation X` is `Set.diagonal X`. -/
@[simp, grind =]
theorem ker_one : (1 : PartialTransformation X).ker = Set.diagonal X :=
  Set.ext fun ⟨_, _⟩ ↦ by simp [mem_ker_iff, eq_comm]

/-- The kernel of `0 : PartialTransformation X` is `∅`. -/
@[simp, grind =]
theorem ker_zero : (0 : PartialTransformation X).ker = ∅ :=
  Set.ext fun ⟨_, _⟩ ↦ by simp [mem_ker_iff]

/-- The fixed-point set $\mathrm{Fix}(\alpha) = \{x \in X \mid \alpha(x) = \mathrm{some}\,x\}$ of a
partial transformation $\alpha \in \mathcal{P}_X$. -/
@[expose]
def fixedPoints (α : PartialTransformation X) : Set X :=
  {x | α x = some x}

/-- Definitional unfolding of `PartialTransformation.fixedPoints`. -/
lemma fixedPoints_def (α : PartialTransformation X) :
    α.fixedPoints = {x | α x = some x} := rfl

/-- Membership in `α.fixedPoints` holds iff `α x = some x`. -/
@[grind =]
theorem mem_fixedPoints_iff {α : PartialTransformation X} {x : X} :
    x ∈ α.fixedPoints ↔ α x = some x := Iff.rfl

/-- A partial transformation $\alpha \in \mathcal{P}_X$ is idempotent ($\alpha^2 = \alpha$) iff
every element in the image of $\alpha$ is fixed by $\alpha$. -/
theorem isIdempotentElem_iff_apply {α : PartialTransformation X} :
    IsIdempotentElem α ↔ ∀ x y : X, α x = some y → α y = some y := by
  rw [IsIdempotentElem, DFunLike.ext_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x ↦ ?_⟩
  · have h' := h x
    rw [mul_apply, hxy, Option.bind_some] at h'
    exact h'
  · cases hα : α x with
    | none => rw [mul_apply, hα, Option.bind_none]
    | some y => rw [mul_apply, hα, Option.bind_some, h x y hα]

/-- A partial transformation $\alpha \in \mathcal{P}_X$ is idempotent iff
$\mathrm{ran}(\alpha) \subseteq \mathrm{Fix}(\alpha)$. -/
theorem isIdempotentElem_iff_ran_subset_fixedPoints {α : PartialTransformation X} :
    IsIdempotentElem α ↔ α.ran ⊆ α.fixedPoints := by
  rw [isIdempotentElem_iff_apply]
  exact ⟨fun h _ ⟨x, hxy⟩ ↦ h x _ hxy, fun h _ y hxy ↦ h ⟨_, hxy⟩⟩

/-- A partial transformation $\alpha \in \mathcal{P}_X$ is idempotent iff
$\mathrm{ran}(\alpha) \subseteq \mathrm{dom}(\alpha)$ and $\alpha(y) = \mathrm{some}\,y$ for all
$y \in \mathrm{ran}(\alpha)$. -/
theorem isIdempotentElem_iff {α : PartialTransformation X} :
    IsIdempotentElem α ↔ α.ran ⊆ α.dom ∧ ∀ y ∈ α.ran, α y = some y := by
  rw [isIdempotentElem_iff_ran_subset_fixedPoints]
  refine ⟨fun h ↦ ⟨fun y hy ↦ mem_dom_iff.mpr ⟨y, h hy⟩, fun y hy ↦ h hy⟩,
    fun ⟨_, hfix⟩ y hy ↦ hfix y hy⟩

/-- For any idempotent partial transformation $\alpha \in \mathcal{P}_X$,
$\mathrm{ran}(\alpha) \subseteq \mathrm{dom}(\alpha)$. -/
theorem IsIdempotentElem.ran_subset_dom {α : PartialTransformation X}
    (h : IsIdempotentElem α) : α.ran ⊆ α.dom :=
  (isIdempotentElem_iff.mp h).1

/-- Partial identity transformation $1_A \in \mathcal{P}_X$ supported on $A \subseteq X$. -/
@[expose]
noncomputable def partialId (A : Set X) : PartialTransformation X :=
  ⟨fun x ↦ by classical exact if x ∈ A then some x else none⟩

/-- Definitional unfolding of `PartialTransformation.partialId`. -/
lemma partialId_def (A : Set X) :
    partialId A = ⟨fun x ↦ by classical exact if x ∈ A then some x else none⟩ := rfl

/-- Evaluating `partialId A` at `x ∈ A` yields `some x`. -/
theorem partialId_apply_of_mem {A : Set X} {x : X} (hx : x ∈ A) : partialId A x = some x := by
  rw [partialId_def, coe_mk]
  split_ifs
  rfl

/-- Evaluating `partialId A` at `x ∉ A` yields `none`. -/
theorem partialId_apply_of_not_mem {A : Set X} {x : X} (hx : x ∉ A) : partialId A x = none := by
  rw [partialId_def, coe_mk]
  split_ifs
  rfl

/-- `partialId A x = some y` iff `x ∈ A` and `x = y`. -/
@[simp, grind =]
theorem partialId_eq_some_iff {A : Set X} {x y : X} :
    partialId A x = some y ↔ x ∈ A ∧ x = y := by
  rw [partialId_def, coe_mk]
  split_ifs with hx <;> simp [hx]

/-- The domain of `partialId A` is `A`. -/
@[simp, grind =]
theorem dom_partialId (A : Set X) : (partialId A).dom = A :=
  Set.ext fun _ ↦ by simp [mem_dom_iff]

/-- The range of `partialId A` is `A`. -/
@[simp, grind =]
theorem ran_partialId (A : Set X) : (partialId A).ran = A :=
  Set.ext fun _ ↦ by simp [mem_ran_iff]

/-- The partial identity on `Set.univ` is `1`. -/
@[simp, grind =]
theorem partialId_univ : partialId (Set.univ : Set X) = 1 :=
  DFunLike.ext _ _ fun x ↦ partialId_apply_of_mem (Set.mem_univ x)

/-- The partial identity on `∅` is `0`. -/
@[simp, grind =]
theorem partialId_empty : partialId (∅ : Set X) = 0 :=
  DFunLike.ext _ _ fun x ↦ partialId_apply_of_not_mem (Set.notMem_empty x)

/-- Multiplying two partial identities intersects their supports: $1_A 1_B = 1_{A \cap B}$. -/
@[simp, grind =]
theorem partialId_mul_partialId (A B : Set X) :
    partialId A * partialId B = partialId (A ∩ B) :=
  DFunLike.ext _ _ fun x ↦ Option.ext fun y ↦ by
    simp only [mul_apply_eq_some_iff, partialId_eq_some_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨_, ⟨hxA, rfl⟩, hxB, hxy⟩ ↦ ⟨⟨hxA, hxB⟩, hxy⟩,
      fun ⟨⟨hxA, hxB⟩, hxy⟩ ↦ ⟨x, ⟨hxA, rfl⟩, hxB, hxy⟩⟩

/-- Every partial identity `partialId A` is an idempotent element of `PartialTransformation X`. -/
theorem isIdempotentElem_partialId (A : Set X) : IsIdempotentElem (partialId A) := by
  change partialId A * partialId A = partialId A
  rw [partialId_mul_partialId, Set.inter_self]

/-- Right-multiplying `α` by `partialId α.ran` fixes `α`. -/
@[simp, grind =]
theorem mul_partialId_ran (α : PartialTransformation X) : α * partialId α.ran = α :=
  DFunLike.ext _ _ fun x ↦ Option.ext fun y ↦ by
    simp only [mul_apply_eq_some_iff, partialId_eq_some_iff, mem_ran_iff]
    exact ⟨fun ⟨_, hxz, _, hzy⟩ ↦ hzy ▸ hxz, fun hxy ↦ ⟨y, hxy, ⟨x, hxy⟩, rfl⟩⟩

/-- Left-multiplying `α` by `partialId α.dom` fixes `α`. -/
@[simp, grind =]
theorem partialId_dom_mul (α : PartialTransformation X) : partialId α.dom * α = α :=
  DFunLike.ext _ _ fun x ↦ Option.ext fun y ↦ by
    simp only [mul_apply_eq_some_iff, partialId_eq_some_iff, mem_dom_iff]
    exact ⟨fun ⟨_, ⟨_, rfl⟩, hxy⟩ ↦ hxy, fun hxy ↦ ⟨x, ⟨⟨y, hxy⟩, rfl⟩, hxy⟩⟩

/-- Right-multiplying `α` by `partialId A` fixes `α` iff `α.ran ⊆ A`. -/
theorem mul_partialId_eq_self_iff {α : PartialTransformation X} {A : Set X} :
    α * partialId A = α ↔ α.ran ⊆ A := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [← h] at hy
    simpa only [ran_partialId] using ran_mul_subset α (partialId A) hy
  · calc
      α * partialId A = (α * partialId α.ran) * partialId A := by rw [mul_partialId_ran]
      _ = α * (partialId α.ran * partialId A) := mul_assoc _ _ _
      _ = α * partialId α.ran := by rw [partialId_mul_partialId, Set.inter_eq_left.mpr h]
      _ = α := mul_partialId_ran α

/-- Left-multiplying `α` by `partialId {x}` gives `0` iff `x ∉ α.dom`. -/
theorem partialId_singleton_mul_eq_zero_iff {x : X} {α : PartialTransformation X} :
    partialId {x} * α = 0 ↔ x ∉ α.dom := by
  refine ⟨fun h hx ↦ ?_, fun hx ↦ DFunLike.ext _ _ fun z ↦ ?_⟩
  · obtain ⟨y, hy⟩ := mem_dom_iff.mp hx
    have hxy : (partialId {x} * α) x = some y :=
      mul_apply_eq_some_iff.mpr ⟨x, partialId_apply_of_mem rfl, hy⟩
    rw [h, zero_apply] at hxy
    cases hxy
  · rw [zero_apply]
    cases hmul : (partialId {x} * α) z with
    | none => rfl
    | some y =>
      obtain ⟨w, hzw, hwy⟩ := mul_apply_eq_some_iff.mp hmul
      obtain ⟨hmem, rfl⟩ := partialId_eq_some_iff.mp hzw
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      exact False.elim (hx (mem_dom_iff.mpr ⟨y, hwy⟩))

/-- Singleton partial transformation sending `x₀` to `y₀` and undefined elsewhere. -/
@[expose]
noncomputable def single (x₀ y₀ : X) : PartialTransformation X :=
  ⟨fun x ↦ by classical exact if x = x₀ then some y₀ else none⟩

/-- Definitional unfolding of `PartialTransformation.single`. -/
lemma single_def (x₀ y₀ : X) :
    single x₀ y₀ = ⟨fun x ↦ by classical exact if x = x₀ then some y₀ else none⟩ := rfl

/-- `single x₀ y₀ x = some y` iff `x = x₀` and `y = y₀`. -/
@[simp, grind =]
theorem single_eq_some_iff {x₀ y₀ x y : X} :
    single x₀ y₀ x = some y ↔ x = x₀ ∧ y = y₀ := by
  rw [single_def, coe_mk]
  split_ifs with hx <;> simp [hx, eq_comm]

/-- Evaluating `single x₀ y₀` at `x₀` yields `some y₀`. -/
@[simp, grind =]
theorem single_apply_self (x₀ y₀ : X) : single x₀ y₀ x₀ = some y₀ := by
  rw [single_def, coe_mk]
  split_ifs with hx
  · rfl
  · exact False.elim (hx rfl)

/-- Evaluating `single x₀ y₀` at `x ≠ x₀` yields `none`. -/
theorem single_apply_of_ne {x₀ y₀ x : X} (hx : x ≠ x₀) : single x₀ y₀ x = none := by
  rw [single_def, coe_mk]
  split_ifs with h
  · exact False.elim (hx h)
  · rfl

/-- The domain of `single x₀ y₀` is `{x₀}`. -/
@[simp, grind =]
theorem dom_single (x₀ y₀ : X) : (single x₀ y₀).dom = {x₀} :=
  Set.ext fun _ ↦ by simp [mem_dom_iff]

/-- The range of `single x₀ y₀` is `{y₀}`. -/
@[simp, grind =]
theorem ran_single (x₀ y₀ : X) : (single x₀ y₀).ran = {y₀} :=
  Set.ext fun _ ↦ by simp [mem_ran_iff]

/-- The kernel of `single x₀ y₀` is `{(x₀, x₀)}`. -/
@[simp, grind =]
theorem ker_single (x₀ y₀ : X) : (single x₀ y₀).ker = {(x₀, x₀)} :=
  Set.ext fun ⟨x, x'⟩ ↦ by
    simp only [mem_ker_iff, single_eq_some_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨_, ⟨hx, _⟩, hx', _⟩ ↦ ⟨hx, hx'⟩, fun ⟨hx, hx'⟩ ↦ ⟨y₀, ⟨hx, rfl⟩, hx', rfl⟩⟩

/-- Left-multiplying `α` by `single x₀ y₁` and `single x₀ y₂` gives equal partial maps iff
`α y₁ = α y₂`. -/
theorem single_mul_eq_iff {x₀ y₁ y₂ : X} {α : PartialTransformation X} :
    single x₀ y₁ * α = single x₀ y₂ * α ↔ α y₁ = α y₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
  · simpa only [mul_apply, single_apply_self, Option.bind_some] using DFunLike.congr_fun h x₀
  · classical
    by_cases hx : x = x₀
    · subst hx
      simp [h]
    · simp [single_apply_of_ne hx]

/-- Canonical monoid homomorphism embedding the full transformation monoid `(Function.End X)ᵐᵒᵖ`
into `PartialTransformation X`. -/
@[expose]
def ofEndOp : (Function.End X)ᵐᵒᵖ →* PartialTransformation X where
  toFun f := ⟨fun x ↦ some (f.unop x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `PartialTransformation.ofEndOp`. -/
lemma ofEndOp_def (f : (Function.End X)ᵐᵒᵖ) :
    ofEndOp f = ⟨fun x ↦ some (f.unop x)⟩ := rfl

/-- Evaluating `ofEndOp f` at `x` yields `some (f.unop x)`. -/
@[simp, grind =]
theorem ofEndOp_apply (f : (Function.End X)ᵐᵒᵖ) (x : X) :
    ofEndOp f x = some (f.unop x) := rfl

/-- The full transformation embedding `ofEndOp` is injective. -/
theorem ofEndOp_injective : Function.Injective (ofEndOp (X := X)) :=
  fun _ _ h ↦ MulOpposite.unop_injective (funext fun x ↦ Option.some.inj (DFunLike.congr_fun h x))

/-- Every full transformation `ofEndOp f` has domain `Set.univ`. -/
@[simp, grind =]
theorem dom_ofEndOp (f : (Function.End X)ᵐᵒᵖ) : (ofEndOp f).dom = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ mem_dom_iff.mpr ⟨f.unop x, rfl⟩

/-- The range of `ofEndOp f` is `Set.range f.unop`. -/
@[simp, grind =]
theorem ran_ofEndOp (f : (Function.End X)ᵐᵒᵖ) : (ofEndOp f).ran = Set.range f.unop :=
  Set.ext fun _ ↦ by
    simp only [mem_ran_iff, ofEndOp_apply, Option.some.injEq]
    rfl

/-- An element `α : PartialTransformation X` is a unit iff it arises from a bijection `e : X ≃ X`
via `ofEndOp (MulOpposite.op (e : X → X))`. -/
theorem isUnit_iff_exists_equiv {α : PartialTransformation X} :
    IsUnit α ↔ ∃ e : X ≃ X, α = ofEndOp (MulOpposite.op (e : X → X)) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let β : PartialTransformation X := ↑u⁻¹
    have hαβ : α * β = 1 := by rw [← hu, Units.mul_inv]
    have hβα : β * α = 1 := by rw [← hu, Units.inv_mul]
    have hαdom : ∀ x : X, (α x).isSome := fun x ↦ by
      have h1 : x ∈ (α * β).dom := by rw [hαβ, dom_one]; exact Set.mem_univ x
      exact dom_mul_subset α β h1
    have hβdom : ∀ y : X, (β y).isSome := fun y ↦ by
      have h1 : y ∈ (β * α).dom := by rw [hβα, dom_one]; exact Set.mem_univ y
      exact dom_mul_subset β α h1
    let f : X → X := fun x ↦ (α x).get (hαdom x)
    let g : X → X := fun y ↦ (β y).get (hβdom y)
    have hf : ∀ x : X, α x = some (f x) := fun x ↦ (Option.some_get (hαdom x)).symm
    have hg : ∀ y : X, β y = some (g y) := fun y ↦ (Option.some_get (hβdom y)).symm
    refine ⟨⟨f, g, fun x ↦ ?_, fun y ↦ ?_⟩, DFunLike.ext _ _ fun x ↦ hf x⟩
    · have hx := DFunLike.congr_fun hαβ x
      simpa only [mul_apply, hf, Option.bind_some, hg, one_apply, Option.some.injEq] using hx
    · have hy := DFunLike.congr_fun hβα y
      simpa only [mul_apply, hg, Option.bind_some, hf, one_apply, Option.some.injEq] using hy
  · refine ⟨{ val := ofEndOp (MulOpposite.op (e : X → X))
              inv := ofEndOp (MulOpposite.op (e.symm : X → X))
              val_inv := by
                rw [← map_mul]
                exact (congrArg ofEndOp
                  (MulOpposite.unop_injective (funext e.symm_apply_apply))).trans (map_one ofEndOp)
              inv_val := by
                rw [← map_mul]
                exact (congrArg ofEndOp
                  (MulOpposite.unop_injective (funext e.apply_symm_apply))).trans
                    (map_one ofEndOp) }, he.symm⟩

end DomainRangeKernel

section GreenRelations

variable {X : Type*}

/-- Every partial transformation monoid `PartialTransformation X` is von Neumann regular. -/
theorem isRegular (X : Type*) : Semigroup.IsRegular (PartialTransformation X) := by
  classical
  rw [Semigroup.isRegular_iff]
  intro α
  rw [isVonNeumannRegularElem_iff]
  let β : PartialTransformation X :=
    ⟨fun y ↦ if hy : y ∈ α.ran then some (Classical.choose hy) else none⟩
  refine ⟨β, isInnerInverse_iff.mpr (DFunLike.ext _ _ fun x ↦ ?_)⟩
  cases hα : α x with
  | none => simp [hα]
  | some y =>
    have hy : y ∈ α.ran := ⟨x, hα⟩
    have hβ : β y = some (Classical.choose hy) := by simp only [β, coe_mk, hy, ↓reduceDIte]
    simp [hα, hβ, Classical.choose_spec hy]

/-- In `PartialTransformation X`, `GreenLLE α β` holds iff `α.ran ⊆ β.ran`. -/
theorem greenLLE_iff_ran_subset {α β : PartialTransformation X} :
    Semigroup.GreenLLE α β ↔ α.ran ⊆ β.ran := by
  classical
  rw [Semigroup.greenLLE_monoid_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ ran_mul_subset u β, fun h ↦ ?_⟩
  let u : PartialTransformation X :=
    ⟨fun x ↦ if hx : x ∈ α.dom
      then some (Classical.choose (h ⟨x, (Option.some_get hx).symm⟩))
      else none⟩
  refine ⟨u, DFunLike.ext _ _ fun x ↦ ?_⟩
  by_cases hx : x ∈ α.dom
  · have hy : (α x).get hx ∈ β.ran := h ⟨x, (Option.some_get hx).symm⟩
    have hu_x : u x = some (Classical.choose hy) := by simp only [u, coe_mk, hx, ↓reduceDIte]
    rw [mul_apply, hu_x, Option.bind_some, Classical.choose_spec hy, Option.some_get hx]
  · have hα_none : α x = none := by
      cases hα : α x with
      | none => rfl
      | some y => exact False.elim (hx (mem_dom_iff.mpr ⟨y, hα⟩))
    have hu_x : u x = none := by simp only [u, coe_mk, hx, ↓reduceDIte]
    simp [hu_x, hα_none]

/-- In `PartialTransformation X`, `GreenL α β` holds iff `α.ran = β.ran`. -/
theorem greenL_iff_ran_eq {α β : PartialTransformation X} :
    Semigroup.GreenL α β ↔ α.ran = β.ran := by
  rw [Semigroup.greenL_iff, greenLLE_iff_ran_subset, greenLLE_iff_ran_subset,
    Set.Subset.antisymm_iff]

/-- In `PartialTransformation X`, `GreenRLE α β` holds iff `α.dom ⊆ β.dom` and every `β.ker`-pair
meeting `α.dom` lies in `α.ker`. -/
theorem greenRLE_iff {α β : PartialTransformation X} :
    Semigroup.GreenRLE α β ↔
      α.dom ⊆ β.dom ∧ ∀ ⦃x x' : X⦄, x ∈ α.dom → (x, x') ∈ β.ker → (x, x') ∈ α.ker := by
  classical
  rw [Semigroup.greenRLE_monoid_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hdom, hker⟩ ↦ ?_⟩
  · refine ⟨hu ▸ dom_mul_subset β u, fun x x' hx hxx' ↦ ?_⟩
    obtain ⟨z, hz⟩ := mem_dom_iff.mp hx
    obtain ⟨y, hβx, hβx'⟩ := mem_ker_iff.mp hxx'
    have huy : u y = some z := by
      have h1 := DFunLike.congr_fun hu x
      simpa only [mul_apply, hβx, Option.bind_some, hz] using h1
    have hαx' : α x' = some z := by
      have h2 := (DFunLike.congr_fun hu x').symm
      simpa only [mul_apply, hβx', Option.bind_some, huy] using h2
    exact mem_ker_iff.mpr ⟨z, hz, hαx'⟩
  · let S : Set X := {y | ∃ x ∈ α.dom, β x = some y}
    let u : PartialTransformation X :=
      ⟨fun y ↦ if hy : y ∈ S then α (Classical.choose hy) else none⟩
    refine ⟨u, DFunLike.ext _ _ fun x' ↦ ?_⟩
    cases hβx' : β x' with
    | none =>
      have hx' : x' ∉ α.dom := fun ha ↦ by
        obtain ⟨y, hy⟩ := mem_dom_iff.mp (hdom ha)
        rw [hβx'] at hy
        cases hy
      have hαx' : α x' = none := by
        cases hα : α x' with
        | none => rfl
        | some z => exact False.elim (hx' (mem_dom_iff.mpr ⟨z, hα⟩))
      simp [hβx', hαx']
    | some y =>
      by_cases hy : y ∈ S
      · obtain ⟨hx_dom, hβx⟩ := Classical.choose_spec hy
        have h_in_ker : (Classical.choose hy, x') ∈ α.ker :=
          hker hx_dom (mem_ker_iff.mpr ⟨y, hβx, hβx'⟩)
        obtain ⟨z, hz1, hz2⟩ := mem_ker_iff.mp h_in_ker
        have huy : u y = α (Classical.choose hy) := by simp [u, hy]
        rw [mul_apply, hβx', Option.bind_some, huy, hz1, hz2]
      · have hx' : x' ∉ α.dom := fun ha ↦ hy ⟨x', ha, hβx'⟩
        have hαx' : α x' = none := by
          cases hα : α x' with
          | none => rfl
          | some z => exact False.elim (hx' (mem_dom_iff.mpr ⟨z, hα⟩))
        simp [u, hy, hβx', hαx']

/-- Equivalent domain-and-equality characterization of `GreenRLE α β` in
`PartialTransformation X`: `α.dom ⊆ β.dom` and `β x = β y → α x = α y` for all `x, y : X`. -/
theorem greenRLE_iff_dom_and_eq {α β : PartialTransformation X} :
    Semigroup.GreenRLE α β ↔ α.dom ⊆ β.dom ∧ ∀ x y : X, β x = β y → α x = α y := by
  rw [greenRLE_iff]
  refine and_congr_right fun hdom ↦ ⟨fun hker x y heq ↦ ?_, fun heq x y hx hxy ↦ ?_⟩
  · by_cases hx : x ∈ α.dom
    · obtain ⟨z, hβx⟩ := mem_dom_iff.mp (hdom hx)
      have hker' := hker hx (mem_ker_iff.mpr ⟨z, hβx, heq ▸ hβx⟩)
      exact (mem_ker_iff_apply_eq_of_mem_dom hx).mp hker'
    · by_cases hy : y ∈ α.dom
      · obtain ⟨z, hβy⟩ := mem_dom_iff.mp (hdom hy)
        have hker' := hker hy (mem_ker_iff.mpr ⟨z, hβy, heq.symm ▸ hβy⟩)
        exact ((mem_ker_iff_apply_eq_of_mem_dom hy).mp hker').symm
      · exact (apply_eq_none_iff_notMem_dom.mpr hx).trans
          (apply_eq_none_iff_notMem_dom.mpr hy).symm
  · obtain ⟨z, hαx⟩ := mem_dom_iff.mp hx
    obtain ⟨w, hβx, hβy⟩ := mem_ker_iff.mp hxy
    exact mem_ker_iff.mpr ⟨z, hαx, (heq x y (hβx.trans hβy.symm)).symm.trans hαx⟩

/-- In `PartialTransformation X`, `GreenR α β` holds iff `α.ker = β.ker`. -/
theorem greenR_iff_ker_eq {α β : PartialTransformation X} :
    Semigroup.GreenR α β ↔ α.ker = β.ker := by
  rw [Semigroup.greenR_iff, greenRLE_iff, greenRLE_iff]
  refine ⟨fun ⟨⟨hdom₁, hker₁⟩, ⟨hdom₂, hker₂⟩⟩ ↦ Set.ext fun ⟨x, x'⟩ ↦ ⟨fun hα ↦ ?_, fun hβ ↦ ?_⟩,
    fun h ↦ ?_⟩
  · obtain ⟨y, hx, -⟩ := mem_ker_iff.mp hα
    exact hker₂ (hdom₁ (mem_dom_iff.mpr ⟨y, hx⟩)) hα
  · obtain ⟨y, hx, -⟩ := mem_ker_iff.mp hβ
    exact hker₁ (hdom₂ (mem_dom_iff.mpr ⟨y, hx⟩)) hβ
  · have hdom : α.dom = β.dom := dom_eq_of_ker_eq h
    exact ⟨⟨hdom.subset, fun _ _ _ hx ↦ h ▸ hx⟩, ⟨hdom.superset, fun _ _ _ hx ↦ h.symm ▸ hx⟩⟩

/-- In `PartialTransformation X`, `GreenR α β` holds iff `α.dom = β.dom` and for all
`x, y ∈ α.dom`, `α x = α y ↔ β x = β y`. -/
theorem greenR_iff_dom_and_ker {α β : PartialTransformation X} :
    Semigroup.GreenR α β ↔
      α.dom = β.dom ∧ ∀ x y : X, x ∈ α.dom → y ∈ α.dom → (α x = α y ↔ β x = β y) := by
  rw [greenR_iff_ker_eq]
  refine ⟨fun h ↦ ⟨dom_eq_of_ker_eq h, fun x y hx _ ↦ ?_⟩, fun ⟨hdom, hker⟩ ↦ ?_⟩
  · have hxβ : x ∈ β.dom := dom_eq_of_ker_eq h ▸ hx
    rw [← mem_ker_iff_apply_eq_of_mem_dom hx, ← mem_ker_iff_apply_eq_of_mem_dom hxβ, h]
  · ext ⟨x, y⟩
    by_cases hxy : x ∈ α.dom ∧ y ∈ α.dom
    · have hxβ : x ∈ β.dom := hdom ▸ hxy.1
      change (x, y) ∈ α.ker ↔ (x, y) ∈ β.ker
      rw [mem_ker_iff_apply_eq_of_mem_dom hxy.1, mem_ker_iff_apply_eq_of_mem_dom hxβ,
        hker x y hxy.1 hxy.2]
    · refine ⟨fun hα ↦ False.elim ?_, fun hβ ↦ False.elim ?_⟩
      · obtain ⟨z, hzx, hzy⟩ := mem_ker_iff.mp hα
        exact hxy ⟨mem_dom_iff.mpr ⟨z, hzx⟩, mem_dom_iff.mpr ⟨z, hzy⟩⟩
      · obtain ⟨z, hzx, hzy⟩ := mem_ker_iff.mp hβ
        exact hxy ⟨hdom ▸ mem_dom_iff.mpr ⟨z, hzx⟩, hdom ▸ mem_dom_iff.mpr ⟨z, hzy⟩⟩

/-- In `PartialTransformation X`, `GreenH α β` holds iff `α.ker = β.ker` and `α.ran = β.ran`. -/
theorem greenH_iff {α β : PartialTransformation X} :
    Semigroup.GreenH α β ↔ α.ker = β.ker ∧ α.ran = β.ran := by
  rw [Semigroup.greenH_iff, greenL_iff_ran_eq, greenR_iff_ker_eq, and_comm]

/-- Equal kernels induce a canonical bijection between ranges. -/
private noncomputable def ranEquivOfKerEq {α β : PartialTransformation X} (hker : α.ker = β.ker) :
    α.ran ≃ β.ran := by
  have hdom : α.dom = β.dom := dom_eq_of_ker_eq hker
  refine
    { toFun := fun y ↦
        let x := Classical.choose (mem_ran_iff.mp y.property)
        have hxα : α x = some y.val := Classical.choose_spec (mem_ran_iff.mp y.property)
        have hxβ : x ∈ β.dom := hdom ▸ mem_dom_iff.mpr ⟨y.val, hxα⟩
        ⟨(β x).get hxβ, x, (Option.some_get hxβ).symm⟩
      invFun := fun z ↦
        let x' := Classical.choose (mem_ran_iff.mp z.property)
        have hx'β : β x' = some z.val := Classical.choose_spec (mem_ran_iff.mp z.property)
        have hx'α : x' ∈ α.dom := hdom.symm ▸ mem_dom_iff.mpr ⟨z.val, hx'β⟩
        ⟨(α x').get hx'α, x', (Option.some_get hx'α).symm⟩
      left_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        set x := Classical.choose (mem_ran_iff.mp y.property)
        have hxα : α x = some y.val := Classical.choose_spec (mem_ran_iff.mp y.property)
        have hxβ : x ∈ β.dom := hdom ▸ mem_dom_iff.mpr ⟨y.val, hxα⟩
        set z : β.ran := ⟨(β x).get hxβ, x, (Option.some_get hxβ).symm⟩
        set x' := Classical.choose (mem_ran_iff.mp z.property)
        have hx'β : β x' = some z.val := Classical.choose_spec (mem_ran_iff.mp z.property)
        have hx'α : x' ∈ α.dom := hdom.symm ▸ mem_dom_iff.mpr ⟨z.val, hx'β⟩
        have hxx' : (x, x') ∈ α.ker := hker.symm ▸ mem_ker_iff.mpr
          ⟨z.val, (Option.some_get hxβ).symm, hx'β⟩
        obtain ⟨w, hwx, hwx'⟩ := mem_ker_iff.mp hxx'
        have hwy : w = y.val := Option.some.inj (hwx.symm.trans hxα)
        exact Option.some.inj ((Option.some_get hx'α).trans (hwy ▸ hwx'))
      right_inv := fun z ↦ by
        apply Subtype.ext
        dsimp only
        set x' := Classical.choose (mem_ran_iff.mp z.property)
        have hx'β : β x' = some z.val := Classical.choose_spec (mem_ran_iff.mp z.property)
        have hx'α : x' ∈ α.dom := hdom.symm ▸ mem_dom_iff.mpr ⟨z.val, hx'β⟩
        set y : α.ran := ⟨(α x').get hx'α, x', (Option.some_get hx'α).symm⟩
        set x := Classical.choose (mem_ran_iff.mp y.property)
        have hxα : α x = some y.val := Classical.choose_spec (mem_ran_iff.mp y.property)
        have hxβ : x ∈ β.dom := hdom ▸ mem_dom_iff.mpr ⟨y.val, hxα⟩
        have hxx' : (x', x) ∈ β.ker := hker ▸ mem_ker_iff.mpr
          ⟨y.val, (Option.some_get hx'α).symm, hxα⟩
        obtain ⟨w, hwx', hwx⟩ := mem_ker_iff.mp hxx'
        have hwz : w = z.val := Option.some.inj (hwx'.symm.trans hx'β)
        exact Option.some.inj ((Option.some_get hxβ).trans (hwz ▸ hwx)) }

/-- In `PartialTransformation X`, `GreenD α β` holds iff `Nonempty (α.ran ≃ β.ran)`. -/
theorem greenD_iff_nonempty_ran_equiv {α β : PartialTransformation X} :
    Semigroup.GreenD α β ↔ Nonempty (α.ran ≃ β.ran) := by
  classical
  rw [Semigroup.greenD_iff]
  refine ⟨fun ⟨γ, hL, hR⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hran : α.ran = γ.ran := greenL_iff_ran_eq.mp hL
    have hker : γ.ker = β.ker := greenR_iff_ker_eq.mp hR
    exact ⟨hran ▸ ranEquivOfKerEq hker⟩
  · let γ : PartialTransformation X :=
      ⟨fun x ↦ if hx : x ∈ β.dom
        then some (e.symm ⟨(β x).get hx, x, (Option.some_get hx).symm⟩).val
        else none⟩
    refine ⟨γ, greenL_iff_ran_eq.mpr ?_, greenR_iff_ker_eq.mpr ?_⟩
    · ext w
      simp only [mem_ran_iff, γ, coe_mk]
      refine ⟨fun hw ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · obtain ⟨x, hβx⟩ := (e ⟨w, hw⟩).property
        have hxdom : x ∈ β.dom := mem_dom_iff.mpr ⟨(e ⟨w, hw⟩).val, hβx⟩
        refine ⟨x, ?_⟩
        simp only [hxdom, ↓reduceDIte, Option.some.injEq]
        have hsub : (⟨(β x).get hxdom, x, (Option.some_get hxdom).symm⟩ : β.ran) = e ⟨w, hw⟩ := by
          ext; simp [hβx]
        rw [hsub, Equiv.symm_apply_apply]
      · split_ifs at hx with hxdom
        · rw [Option.some.injEq] at hx
          exact hx ▸ (e.symm ⟨(β x).get hxdom, x, (Option.some_get hxdom).symm⟩).property
    · ext ⟨x, x'⟩
      simp only [mem_ker_iff, γ, coe_mk]
      refine ⟨fun ⟨w, hwx, hwx'⟩ ↦ ?_, fun ⟨z, hzx, hzx'⟩ ↦ ?_⟩
      · split_ifs at hwx with hxdom
        split_ifs at hwx' with hx'dom
        rw [Option.some.injEq] at hwx hwx'
        have hsymm :
            e.symm ⟨(β x).get hxdom, x, (Option.some_get hxdom).symm⟩ =
              e.symm ⟨(β x').get hx'dom, x', (Option.some_get hx'dom).symm⟩ :=
          Subtype.ext (hwx.trans hwx'.symm)
        have hval : (β x).get hxdom = (β x').get hx'dom :=
          congrArg Subtype.val (e.symm.injective hsymm)
        exact ⟨(β x).get hxdom, (Option.some_get hxdom).symm,
          hval ▸ (Option.some_get hx'dom).symm⟩
      · have hxdom : x ∈ β.dom := mem_dom_iff.mpr ⟨z, hzx⟩
        have hx'dom : x' ∈ β.dom := mem_dom_iff.mpr ⟨z, hzx'⟩
        refine ⟨(e.symm ⟨z, x, hzx⟩).val, ?_, ?_⟩
        · simp only [hxdom, ↓reduceDIte, Option.some.injEq]
          congr 2
          ext; simp [hzx]
        · simp only [hx'dom, ↓reduceDIte, Option.some.injEq]
          congr 2
          ext; simp [hzx']

end GreenRelations

section HeightRigidity

variable {X : Type*}

/-- Height $h(\alpha) = |\mathrm{ran}(\alpha)|$ of a partial transformation $\alpha \in
\mathcal{P}_X$, defined via `Set.ncard`. -/
@[expose]
noncomputable def height (α : PartialTransformation X) : ℕ :=
  α.ran.ncard

/-- Definitional unfolding of `PartialTransformation.height`. -/
lemma height_def (α : PartialTransformation X) : α.height = α.ran.ncard := rfl

/-- The empty partial transformation `0` has height `0`. -/
@[simp, grind =]
theorem height_zero : (0 : PartialTransformation X).height = 0 := by
  rw [height_def, ran_zero, Set.ncard_empty]

/-- On a finite type `X`, the identity partial transformation `1` has height `Nat.card X`. -/
@[simp, grind =]
theorem height_one [Finite X] : (1 : PartialTransformation X).height = Nat.card X := by
  rw [height_def, (Set.eq_univ_iff_ncard _).mp ran_one]

/-- On a finite type `X`, `partialId A` has height `A.ncard`. -/
@[simp, grind =]
theorem height_partialId [Finite X] (A : Set X) : (partialId A).height = A.ncard :=
  le_antisymm (Set.ncard_le_ncard (ran_partialId A).subset)
    (Set.ncard_le_ncard (ran_partialId A).superset)

/-- Every singleton partial transformation `single x y` has height `1`. -/
@[simp, grind =]
theorem height_single (x y : X) : (single x y).height = 1 := by
  rw [height_def, ran_single, Set.ncard_singleton]

/-- On a finite type `X`, the height of `α` is at most `(α.dom).ncard`. -/
theorem height_le_dom_ncard [Finite X] (α : PartialTransformation X) :
    α.height ≤ α.dom.ncard := by
  classical
  let g : X → X := fun y ↦ if hy : y ∈ α.ran then Classical.choose hy else y
  refine Set.ncard_le_ncard_of_injOn g (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_)
  · simp only [g, hy, ↓reduceDIte]
    exact mem_dom_iff.mpr ⟨y, Classical.choose_spec hy⟩
  · simp only [g, hy₁, hy₂, ↓reduceDIte] at hEq
    have h1 := Classical.choose_spec hy₁
    have h2 := Classical.choose_spec hy₂
    exact Option.some.inj ((h1.symm.trans (congrArg α hEq)).trans h2)

/-- On a finite type `X`, the height of any `α : PartialTransformation X` is at most `Nat.card X`.
-/
theorem height_le_nat_card [Finite X] (α : PartialTransformation X) :
    α.height ≤ Nat.card X :=
  Set.ncard_le_card α.ran

/-- On a finite type `X`, `α.height = Nat.card X` iff `α` is a unit of `PartialTransformation X`. -/
theorem height_eq_nat_card_iff_isUnit [Finite X] {α : PartialTransformation X} :
    α.height = Nat.card X ↔ IsUnit α := by
  refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · have hran : α.ran = Set.univ := (Set.eq_univ_iff_ncard α.ran).mpr h
    have hdom_card : α.dom.ncard = Nat.card X :=
      le_antisymm (Set.ncard_le_card α.dom) (h ▸ height_le_dom_ncard α)
    have hdom : α.dom = Set.univ := (Set.eq_univ_iff_ncard α.dom).mpr hdom_card
    have htot : ∀ x : X, (α x).isSome := fun x ↦ show x ∈ α.dom from hdom ▸ Set.mem_univ x
    let f : X → X := fun x ↦ (α x).get (htot x)
    have hf : ∀ x : X, α x = some (f x) := fun x ↦ (Option.some_get (htot x)).symm
    have hsurj : Function.Surjective f := fun y ↦ by
      obtain ⟨x, hx⟩ := mem_ran_iff.mp (hran ▸ Set.mem_univ y)
      exact ⟨x, Option.some.inj ((hf x).symm.trans hx)⟩
    let e : X ≃ X := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
    exact isUnit_iff_exists_equiv.mpr ⟨e, DFunLike.ext _ _ fun x ↦ hf x⟩
  · obtain ⟨e, rfl⟩ := isUnit_iff_exists_equiv.mp hu
    have hran : (ofEndOp (MulOpposite.op (e : X → X))).ran = Set.univ := by
      rw [ran_ofEndOp]
      exact e.surjective.range_eq
    exact (Set.eq_univ_iff_ncard _).mp hran

/-- Preimage choice witnessing `(α * β).ran.ncard ≤ (α.ran ∩ β.dom).ncard` on `[Finite X]`. -/
private lemma height_mul_le_ncard_ran_inter_dom [Finite X] (α β : PartialTransformation X) :
    (α * β).height ≤ (α.ran ∩ β.dom).ncard := by
  classical
  have hpre : ∀ z ∈ (α * β).ran, ∃ y, y ∈ α.ran ∧ β y = some z := fun z hz ↦ by
    simpa only [ran_mul, Set.mem_ofPred_eq] using hz
  let g : X → X := fun z ↦ if hz : z ∈ (α * β).ran then Classical.choose (hpre z hz) else z
  refine Set.ncard_le_ncard_of_injOn g (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_)
  · simp only [g, hz, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := Classical.choose_spec (hpre z hz)
    exact ⟨h1, mem_dom_iff.mpr ⟨z, h2⟩⟩
  · simp only [g, hz₁, hz₂, ↓reduceDIte] at hEq
    have h1 := (Classical.choose_spec (hpre z₁ hz₁)).2
    have h2 := (Classical.choose_spec (hpre z₂ hz₂)).2
    exact Option.some.inj ((h1.symm.trans (congrArg β hEq)).trans h2)

/-- On a finite type `X`, `(α * β).height ≤ α.height`. -/
theorem height_mul_le_left [Finite X] (α β : PartialTransformation X) :
    (α * β).height ≤ α.height :=
  (height_mul_le_ncard_ran_inter_dom α β).trans (Set.ncard_le_ncard Set.inter_subset_left)

/-- On a finite type `X`, `(α * β).height ≤ β.height`. -/
theorem height_mul_le_right [Finite X] (α β : PartialTransformation X) :
    (α * β).height ≤ β.height :=
  Set.ncard_le_ncard (ran_mul_subset α β)

/-- Helper showing `(α * β).height = α.height` forces `α.ran ⊆ β.dom` on `[Finite X]`. -/
private lemma ran_subset_dom_of_height_mul_eq [Finite X] {α β : PartialTransformation X}
    (h : (α * β).height = α.height) : α.ran ⊆ β.dom := by
  have hle : α.ran.ncard ≤ (α.ran ∩ β.dom).ncard := by
    rw [← height_def, ← h]
    exact height_mul_le_ncard_ran_inter_dom α β
  exact Set.inter_eq_left.mp (Set.eq_of_subset_of_ncard_le Set.inter_subset_left hle)

/-- On a finite type `X`, if `(α * β).height = α.height`, then `(α * β).dom = α.dom`. -/
theorem dom_mul_eq_of_height_eq [Finite X] {α β : PartialTransformation X}
    (h : (α * β).height = α.height) : (α * β).dom = α.dom :=
  dom_mul_eq_of_ran_subset_dom (ran_subset_dom_of_height_mul_eq h)

/-- On a finite type `X`, if `(α * β).height = α.height`, then `(α * β).ker = α.ker`. -/
theorem ker_mul_eq_of_height_eq [Finite X] {α β : PartialTransformation X}
    (h : (α * β).height = α.height) : (α * β).ker = α.ker := by
  classical
  have hsub : α.ran ⊆ β.dom := ran_subset_dom_of_height_mul_eq h
  let f : X → X := fun y ↦ if hy : y ∈ α.ran then (β y).get (hsub hy) else y
  have hfy : ∀ {y z : X}, y ∈ α.ran → β y = some z → f y = z := fun {y z} hy hyz ↦ by
    simp only [f, hy, ↓reduceDIte]
    exact Option.some.inj ((Option.some_get (hsub hy)).trans hyz)
  have hf_img : f '' α.ran = (α * β).ran := by
    ext z
    simp only [Set.mem_image, ran_mul, Set.mem_ofPred_eq]
    refine ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, ?_⟩, fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, hfy hy hyz⟩⟩
    simp only [f, hy, ↓reduceDIte] at hyz
    rw [← hyz]
    exact (Option.some_get (hsub hy)).symm
  have hinj : Set.InjOn f α.ran :=
    Set.injOn_of_ncard_image_eq (by rw [hf_img]; exact h)
  ext ⟨x, x'⟩
  simp only [mem_ker_iff, mul_apply_eq_some_iff]
  refine ⟨fun ⟨z, ⟨y₁, hx₁, hβ₁⟩, ⟨y₂, hx₂, hβ₂⟩⟩ ↦ ?_, fun ⟨y, hx, hx'⟩ ↦ ?_⟩
  · have hy₁ : y₁ ∈ α.ran := ⟨x, hx₁⟩
    have hy₂ : y₂ ∈ α.ran := ⟨x', hx₂⟩
    have hy_eq : y₁ = y₂ := hinj hy₁ hy₂ ((hfy hy₁ hβ₁).trans (hfy hy₂ hβ₂).symm)
    exact ⟨y₁, hx₁, hy_eq ▸ hx₂⟩
  · obtain ⟨z, hz⟩ := mem_dom_iff.mp (hsub ⟨x, hx⟩)
    exact ⟨z, ⟨y, hx, hz⟩, ⟨y, hx', hz⟩⟩

/-- On a finite type `X`, if `(α * β).height = β.height`, then `(α * β).ran = β.ran`. -/
theorem ran_mul_eq_of_height_eq [Finite X] {α β : PartialTransformation X}
    (h : (α * β).height = β.height) : (α * β).ran = β.ran :=
  Set.eq_of_subset_of_ncard_le (ran_mul_subset α β) h.symm.le

/-- On a finite type `X`, `GreenD α β` holds in `PartialTransformation X` iff
`α.height = β.height`. -/
theorem greenD_iff_height_eq [Finite X] {α β : PartialTransformation X} :
    Semigroup.GreenD α β ↔ α.height = β.height := by
  rw [greenD_iff_nonempty_ran_equiv, height_def, height_def]
  refine ⟨fun ⟨e⟩ ↦ Set.ncard_congr' e, fun h ↦ ?_⟩
  classical
  let _ : Fintype α.ran := Fintype.ofFinite α.ran
  let _ : Fintype β.ran := Fintype.ofFinite β.ran
  refine Fintype.card_eq.mp ?_
  rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, h]

/-- In `PartialTransformation (Fin 2)`, `partialId {0}` and the constant map `0` are
`GreenL`-related while failing `GreenR`. -/
theorem exists_greenL_and_not_greenR_fin2 :
    ∃ α β : PartialTransformation (Fin 2), Semigroup.GreenL α β ∧ ¬ Semigroup.GreenR α β := by
  let α : PartialTransformation (Fin 2) := partialId {0}
  let β : PartialTransformation (Fin 2) := ⟨fun _ ↦ some 0⟩
  refine ⟨α, β, ?_, ?_⟩
  · rw [greenL_iff_ran_eq, ran_partialId]
    ext y
    simp only [Set.mem_singleton_iff, mem_ran_iff, β, coe_mk, Option.some.injEq,
      exists_const]
    exact eq_comm
  · rw [greenR_iff_ker_eq]
    intro h
    have h1 : ((1 : Fin 2), (1 : Fin 2)) ∈ β.ker := mem_ker_iff.mpr ⟨0, rfl, rfl⟩
    rw [← h, mem_ker_iff] at h1
    obtain ⟨z, hz, -⟩ := h1
    obtain ⟨hmem, -⟩ := partialId_eq_some_iff.mp hz
    exact absurd (Set.mem_singleton_iff.mp hmem) (by decide)

/-- In `PartialTransformation (Fin 2)`, `partialId {0}` and `partialId {1}` are
`GreenD`-related while failing both `GreenL` and `GreenR`. -/
theorem exists_greenD_and_not_greenL_and_not_greenR_fin2 :
    ∃ α β : PartialTransformation (Fin 2),
      Semigroup.GreenD α β ∧ ¬ Semigroup.GreenL α β ∧ ¬ Semigroup.GreenR α β := by
  refine ⟨partialId {0}, partialId {1}, ?_, ?_, ?_⟩
  · rw [greenD_iff_height_eq, height_partialId, height_partialId,
      Set.ncard_singleton, Set.ncard_singleton]
  · rw [greenL_iff_ran_eq, ran_partialId, ran_partialId]
    intro h
    exact absurd (Set.singleton_eq_singleton_iff.mp h) (by decide)
  · rw [greenR_iff_ker_eq]
    intro h
    have h0 : ((0 : Fin 2), (0 : Fin 2)) ∈ (partialId {(0 : Fin 2)}).ker :=
      mem_ker_iff.mpr ⟨0, partialId_apply_of_mem rfl, partialId_apply_of_mem rfl⟩
    rw [h, mem_ker_iff] at h0
    obtain ⟨z, hz, -⟩ := h0
    obtain ⟨hmem, -⟩ := partialId_eq_some_iff.mp hz
    exact absurd (Set.mem_singleton_iff.mp hmem) (by decide)

/-- In `PartialTransformation (Fin 2)`, `single 0 0` and `single 0 1` are `GreenR`-related while
failing `GreenL`. -/
theorem exists_greenR_and_not_greenL_fin2 :
    ∃ α β : PartialTransformation (Fin 2), Semigroup.GreenR α β ∧ ¬ Semigroup.GreenL α β := by
  refine ⟨single 0 0, single 0 1, ?_, ?_⟩
  · rw [greenR_iff_ker_eq, ker_single, ker_single]
  · rw [greenL_iff_ran_eq, ran_single, ran_single]
    intro h
    have h01 : (0 : Fin 2) = 1 := Set.singleton_eq_singleton_iff.mp h
    exact absurd h01 (by decide)

/-- In `PartialTransformation (Fin 2)`, `single 0 0` and the constant map `0` satisfy
`α.dom ⊆ β.dom` and `(x, x') ∈ β.ker → (x, x') ∈ α.ker` for `x, x' ∈ α.dom`, yet fail
`GreenRLE α β` because `α.dom` is not saturated under `β.ker`. -/
theorem exists_dom_subset_and_ker_on_dom_not_greenRLE_fin2 :
    ∃ α β : PartialTransformation (Fin 2),
      α.dom ⊆ β.dom ∧
        (∀ ⦃x x' : Fin 2⦄, x ∈ α.dom → x' ∈ α.dom → (x, x') ∈ β.ker → (x, x') ∈ α.ker) ∧
        ¬ Semigroup.GreenRLE α β := by
  let α : PartialTransformation (Fin 2) := single 0 0
  let β : PartialTransformation (Fin 2) := ⟨fun _ ↦ some 0⟩
  refine ⟨α, β, ?_, ?_, ?_⟩
  · intro x _
    exact mem_dom_iff.mpr ⟨0, rfl⟩
  · intro x x' hx hx' _
    have hx0 : x = 0 := by simpa only [α, dom_single, Set.mem_singleton_iff] using hx
    have hx'0 : x' = 0 := by simpa only [α, dom_single, Set.mem_singleton_iff] using hx'
    subst hx0 hx'0
    simp [α]
  · rw [greenRLE_iff]
    rintro ⟨-, hker⟩
    have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ α.ker :=
      hker (by simp [α]) (mem_ker_iff.mpr ⟨0, rfl, rfl⟩)
    simp only [α, ker_single, Set.mem_singleton_iff, Prod.mk.injEq] at h01
    exact absurd h01.2 (by decide)

end HeightRigidity

end PaperLib.PartialTransformation
