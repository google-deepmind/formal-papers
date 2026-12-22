module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Order.Sublattice
public import TauCeti.Computability.Approximation.Jump

import TauCeti.Computability.Approximation.CEDegree

/-!
# Pointwise Algebra, Least Moduli, Instability Undergraphs, and Eventual Domination

Building on `TauCeti.Computability.Approximation`, this module develops the algebraic and
degree-theoretic calculus of limit approximations `Converges f g` and moduli `IsModulus f g m`:

1. **Pointwise and algebraic closure** (
 ): eventual stage congruence and single-stage
   `Function.update`, post-composition and injective reflection, coordinate pullbacks, binary
   pairing and `map₂`, conditional selection, pointwise algebraic and lattice operations including
   finite sums and products, bundled subobjects (`convergesAddSubmonoid`, `convergesAddSubgroup`,
   `convergesSubsemiring`, `convergesSubring`, `convergesSublattice`), and `{0, 1}` indicator
   normalizations via `clampBit`.
2. **Canonical least modulus and instability undergraph** (
 ): the least stabilization stage
   `Converges.leastModulus`, its universal lower-bound characterization of `IsModulus`, the least
   monotone modulus `partialSups (Converges.leastModulus h)`, identification of `instabilitySet f`
   with the strict undergraph `{⟨x, s⟩ | s < Converges.leastModulus h x}`, unconditional Turing
   equivalence between `Converges.leastModulus h` and `(instabilitySet f).oracle`, and Turing
   minimality of `Converges.leastModulus h` among all moduli.
3. **Finite-prefix patching, eventual domination, and witnesses**
: closure of `ComputableIn O` and `Computable` on
   `ℕ → β` under `Function.update` and `=ᶠ[atTop]`, additive-constant modulus repair and limit
   computability from eventual domination (`m ≤ᶠ[atTop] d`), and explicit positive and negative
   modulus witnesses (`stepApprox` and `(∅: Set ℕ).jumpApproximation`).

## Main declarations

* `PaperLib.Approximation.converges_congr_eventually`,
  `PaperLib.Approximation.converges_update_iff`,
  `PaperLib.Approximation.Converges.map`, `PaperLib.Approximation.IsModulus.map`,
  `PaperLib.Approximation.converges_map_iff_of_injective`,
  `PaperLib.Approximation.isModulus_map_iff_of_injective`,
  `PaperLib.Approximation.Converges.prodMk`, `PaperLib.Approximation.IsModulus.prodMk`,
  `PaperLib.Approximation.Converges.map₂`, `PaperLib.Approximation.IsModulus.map₂`,
  `PaperLib.Approximation.Converges.ite`, `PaperLib.Approximation.IsModulus.ite`:
  pointwise congruence, composition, pairing, and branching.
* `PaperLib.Approximation.convergesAddSubmonoid`, `PaperLib.Approximation.convergesAddSubgroup`,
  `PaperLib.Approximation.convergesSubsemiring`, `PaperLib.Approximation.convergesSubring`,
  `PaperLib.Approximation.convergesSublattice`, `PaperLib.Approximation.clampBit`: bundled
  algebraic subobjects of convergent pairs and `{0, 1}` bit clamping for set indicators.
* `PaperLib.Approximation.Converges.leastModulus`,
  `PaperLib.Approximation.Converges.isModulus_iff_leastModulus_le`,
  `PaperLib.Approximation.Converges.monotone_and_isModulus_iff_partialSups_leastModulus_le`,
  `PaperLib.Approximation.Converges.mem_instabilitySet_pair_iff_lt`,
  `PaperLib.Approximation.Converges.turingEquivalent_leastModulus_instabilitySet`,
  `PaperLib.Approximation.Converges.leastModulus_turingReducible_of_isModulus`,
  `PaperLib.Approximation.Converges.computable_leastModulus_iff`: canonical least modulus,
  instability undergraph, unconditional Turing equivalence, and Turing minimality.
* `PaperLib.Approximation.computableIn_update`, `PaperLib.Approximation.computable_update`,
  `PaperLib.Approximation.computableIn_of_eventuallyEq`,
  `PaperLib.Approximation.computable_of_eventuallyEq`,
  `PaperLib.Approximation.IsModulus.exists_add_const_of_eventuallyLE`,
  `PaperLib.Approximation.IsModulus.computableIn_of_eventuallyLE`,
  `PaperLib.Approximation.IsModulus.computable_of_eventuallyLE`,
  `PaperLib.Approximation.stepApprox`,
  `PaperLib.Approximation.not_computable_leastModulus_jumpApproximation_empty`,
  `PaperLib.Approximation.turingEquivalent_leastModulus_jumpApproximation_empty`: finite-prefix
  patching, eventual domination, and computable/noncomputable modulus witnesses.
-/

public section

open Filter Encodable TauCeti.Approximation

namespace PaperLib.Approximation

/-! ### Pointwise congruence, composition, and binary closure -/

section PointwiseClosure

variable {α β γ δ : Type*}

/-- Pointwise eventual stage agreement transfers `Converges` from `f₁` to `f₂`. -/
theorem Converges.congr_eventually {f₁ f₂ : ℕ → α → β} {g : α → β}
    (h₁ : Converges f₁ g) (h : ∀ x, ∀ᶠ s in atTop, f₁ s x = f₂ s x) :
    Converges f₂ g :=
  converges_iff_eventually.2 fun x ↦
    ((converges_iff_eventually.1 h₁ x).and (h x)).mono fun _ hs ↦ hs.2.symm.trans hs.1

/-- Two stage sequences agreeing eventually at every coordinate converge to the same limits. -/
theorem converges_congr_eventually {f₁ f₂ : ℕ → α → β} {g : α → β}
    (h : ∀ x, ∀ᶠ s in atTop, f₁ s x = f₂ s x) :
    Converges f₁ g ↔ Converges f₂ g :=
  ⟨fun h₁ ↦ Converges.congr_eventually h₁ h,
    fun h₂ ↦ Converges.congr_eventually h₂ fun x ↦ (h x).mono fun _ hs ↦ hs.symm⟩

/-- Modifying an approximation at one stage `s₀` leaves convergence and the limit unchanged. -/
@[simp, grind =]
theorem converges_update_iff (f : ℕ → α → β) (s₀ : ℕ) (h₀ g : α → β) :
    Converges (Function.update f s₀ h₀) g ↔ Converges f g :=
  converges_congr_eventually fun x ↦ (eventually_gt_atTop s₀).mono fun _ hs ↦
    congrFun (Function.update_of_ne (Nat.ne_of_gt hs) h₀ f) x

/-- Modifying `f` at stage `s₀` turns any modulus `m` into `fun x ↦ max (m x) (s₀ + 1)`. -/
theorem IsModulus.update {f : ℕ → α → β} {g : α → β} {m : α → ℕ}
    (hm : IsModulus f g m) (s₀ : ℕ) (h₀ : α → β) :
    IsModulus (Function.update f s₀ h₀) g fun x ↦ max (m x) (s₀ + 1) :=
  isModulus_iff.2 fun x s hs ↦ by
    rw [Function.update_of_ne (Nat.ne_of_gt ((le_max_right _ _).trans hs))]
    exact isModulus_iff.1 hm x s ((le_max_left _ _).trans hs)

/-- Post-composition with `φ : β → γ` preserves limit convergence. -/
theorem Converges.map {f : ℕ → α → β} {g : α → β} (h : Converges f g) (φ : β → γ) :
    Converges (fun s x ↦ φ (f s x)) (φ ∘ g) :=
  converges_iff_eventually.2 fun x ↦
    (converges_iff_eventually.1 h x).mono fun _ hs ↦ congrArg φ hs

/-- Post-composition with `φ : β → γ` preserves any convergence modulus `m`. -/
theorem IsModulus.map {f : ℕ → α → β} {g : α → β} {m : α → ℕ}
    (hm : IsModulus f g m) (φ : β → γ) :
    IsModulus (fun s x ↦ φ (f s x)) (φ ∘ g) m :=
  isModulus_iff.2 fun x s hs ↦ congrArg φ (isModulus_iff.1 hm x s hs)

/-- Post-composing with an injective map `φ : β → γ` reflects and preserves convergence. -/
theorem converges_map_iff_of_injective {f : ℕ → α → β} {g : α → β} {φ : β → γ}
    (hφ : Function.Injective φ) :
    Converges (fun s x ↦ φ (f s x)) (φ ∘ g) ↔ Converges f g :=
  ⟨fun h ↦ converges_iff_eventually.2 fun x ↦
    (converges_iff_eventually.1 h x).mono fun _ hs ↦ hφ hs, fun h ↦ Converges.map h φ⟩

/-- Post-composing with an injective map `φ : β → γ` preserves the exact class of moduli. -/
theorem isModulus_map_iff_of_injective {f : ℕ → α → β} {g : α → β} {m : α → ℕ}
    {φ : β → γ} (hφ : Function.Injective φ) :
    IsModulus (fun s x ↦ φ (f s x)) (φ ∘ g) m ↔ IsModulus f g m :=
  ⟨fun hm ↦ isModulus_iff.2 fun x s hs ↦ hφ (isModulus_iff.1 hm x s hs),
    fun hm ↦ IsModulus.map hm φ⟩

/-- Pulling back coordinates along `π : γ → α` preserves limit convergence. -/
theorem Converges.comp_arg {f : ℕ → α → β} {g : α → β}
    (h : Converges f g) (π : γ → α) :
    Converges (fun s z ↦ f s (π z)) (g ∘ π) :=
  converges_iff_eventually.2 fun z ↦ converges_iff_eventually.1 h (π z)

/-- Pulling back coordinates along `π : γ → α` transforms a modulus `m` into `m ∘ π`. -/
theorem IsModulus.comp_arg {f : ℕ → α → β} {g : α → β} {m : α → ℕ}
    (hm : IsModulus f g m) (π : γ → α) :
    IsModulus (fun s z ↦ f s (π z)) (g ∘ π) (m ∘ π) :=
  isModulus_iff.2 fun z s hs ↦ isModulus_iff.1 hm (π z) s hs

/-- Pointwise pairing of two convergent sequences converges to the paired limit. -/
theorem Converges.prodMk {f₁ : ℕ → α → β} {g₁ : α → β}
    {f₂ : ℕ → α → γ} {g₂ : α → γ}
    (h₁ : Converges f₁ g₁) (h₂ : Converges f₂ g₂) :
    Converges (fun s x ↦ (f₁ s x, f₂ s x)) fun x ↦ (g₁ x, g₂ x) :=
  converges_iff_eventually.2 fun x ↦
    ((converges_iff_eventually.1 h₁ x).and (converges_iff_eventually.1 h₂ x)).mono
      fun _ hs ↦ Prod.ext hs.1 hs.2

/-- Pairing sequences with moduli `m₁` and `m₂` yields modulus `max (m₁ x) (m₂ x)`. -/
theorem IsModulus.prodMk {f₁ : ℕ → α → β} {g₁ : α → β}
    {f₂ : ℕ → α → γ} {g₂ : α → γ} {m₁ m₂ : α → ℕ}
    (hm₁ : IsModulus f₁ g₁ m₁) (hm₂ : IsModulus f₂ g₂ m₂) :
    IsModulus (fun s x ↦ (f₁ s x, f₂ s x)) (fun x ↦ (g₁ x, g₂ x))
      fun x ↦ max (m₁ x) (m₂ x) :=
  isModulus_iff.2 fun x s hs ↦
    Prod.ext (isModulus_iff.1 hm₁ x s ((le_max_left _ _).trans hs))
      (isModulus_iff.1 hm₂ x s ((le_max_right _ _).trans hs))

/-- A paired sequence converges to a paired limit if and only if both coordinates converge. -/
theorem converges_prodMk_iff {f₁ : ℕ → α → β} {g₁ : α → β}
    {f₂ : ℕ → α → γ} {g₂ : α → γ} :
    Converges (fun s x ↦ (f₁ s x, f₂ s x)) (fun x ↦ (g₁ x, g₂ x)) ↔
      Converges f₁ g₁ ∧ Converges f₂ g₂ :=
  ⟨fun h ↦ ⟨Converges.map h Prod.fst, Converges.map h Prod.snd⟩,
    fun ⟨h₁, h₂⟩ ↦ Converges.prodMk h₁ h₂⟩

/-- Applying any binary operation `ψ : β → γ → δ` pointwise preserves limit convergence. -/
theorem Converges.map₂ {f₁ : ℕ → α → β} {g₁ : α → β}
    {f₂ : ℕ → α → γ} {g₂ : α → γ}
    (h₁ : Converges f₁ g₁) (h₂ : Converges f₂ g₂) (ψ : β → γ → δ) :
    Converges (fun s x ↦ ψ (f₁ s x) (f₂ s x)) fun x ↦ ψ (g₁ x) (g₂ x) :=
  Converges.map (Converges.prodMk h₁ h₂) (Function.uncurry ψ)

/-- Applying `ψ : β → γ → δ` pointwise combines moduli via `max (m₁ x) (m₂ x)`. -/
theorem IsModulus.map₂ {f₁ : ℕ → α → β} {g₁ : α → β}
    {f₂ : ℕ → α → γ} {g₂ : α → γ} {m₁ m₂ : α → ℕ}
    (hm₁ : IsModulus f₁ g₁ m₁) (hm₂ : IsModulus f₂ g₂ m₂) (ψ : β → γ → δ) :
    IsModulus (fun s x ↦ ψ (f₁ s x) (f₂ s x)) (fun x ↦ ψ (g₁ x) (g₂ x))
      fun x ↦ max (m₁ x) (m₂ x) :=
  IsModulus.map (IsModulus.prodMk hm₁ hm₂) (Function.uncurry ψ)

/-- Conditional selection along a convergent Boolean guard sequence preserves convergence. -/
theorem Converges.ite {p : ℕ → α → Bool} {q : α → Bool}
    {f₁ f₂ : ℕ → α → β} {g₁ g₂ : α → β}
    (hp : Converges p q) (h₁ : Converges f₁ g₁) (h₂ : Converges f₂ g₂) :
    Converges (fun s x ↦ cond (p s x) (f₁ s x) (f₂ s x))
      fun x ↦ cond (q x) (g₁ x) (g₂ x) :=
  Converges.map (Converges.prodMk hp (Converges.prodMk h₁ h₂)) fun t ↦ cond t.1 t.2.1 t.2.2

/-- Conditional selection along a Boolean guard sequence combines moduli via iterated maxima. -/
theorem IsModulus.ite {p : ℕ → α → Bool} {q : α → Bool}
    {f₁ f₂ : ℕ → α → β} {g₁ g₂ : α → β} {mp m₁ m₂ : α → ℕ}
    (hp : IsModulus p q mp) (h₁ : IsModulus f₁ g₁ m₁) (h₂ : IsModulus f₂ g₂ m₂) :
    IsModulus (fun s x ↦ cond (p s x) (f₁ s x) (f₂ s x))
      (fun x ↦ cond (q x) (g₁ x) (g₂ x)) fun x ↦ max (mp x) (max (m₁ x) (m₂ x)) :=
  IsModulus.map (IsModulus.prodMk hp (IsModulus.prodMk h₁ h₂)) fun t ↦ cond t.1 t.2.1 t.2.2

end PointwiseClosure

/-! ### Pointwise algebraic and lattice operations -/

section PointwiseAlgebra

variable {α R : Type*} {f f₁ f₂ : ℕ → α → R} {g g₁ g₂ : α → R}
variable {m m₁ m₂ : α → ℕ}
/-- Pointwise addition preserves limit convergence. -/
theorem Converges.add [Add R] (h₁ : Converges f₁ g₁) (h₂ : Converges f₂ g₂) :
    Converges (f₁ + f₂) (g₁ + g₂) := Converges.map₂ h₁ h₂ (· + ·)

/-- Pointwise addition combines moduli via `max (m₁ x) (m₂ x)`. -/
theorem IsModulus.add [Add R] (h₁ : IsModulus f₁ g₁ m₁) (h₂ : IsModulus f₂ g₂ m₂) :
    IsModulus (f₁ + f₂) (g₁ + g₂) fun x ↦ max (m₁ x) (m₂ x) :=
  IsModulus.map₂ h₁ h₂ (· + ·)

/-- Pointwise multiplication preserves limit convergence. -/
theorem Converges.mul [Mul R] (h₁ : Converges f₁ g₁) (h₂ : Converges f₂ g₂) :
    Converges (f₁ * f₂) (g₁ * g₂) := Converges.map₂ h₁ h₂ (· * ·)

/-- Pointwise multiplication combines moduli via `max (m₁ x) (m₂ x)`. -/
theorem IsModulus.mul [Mul R] (h₁ : IsModulus f₁ g₁ m₁) (h₂ : IsModulus f₂ g₂ m₂) :
    IsModulus (f₁ * f₂) (g₁ * g₂) fun x ↦ max (m₁ x) (m₂ x) :=
  IsModulus.map₂ h₁ h₂ (· * ·)

/-- Pointwise negation preserves limit convergence. -/
theorem Converges.neg [Neg R] (h : Converges f g) : Converges (-f) (-g) := Converges.map h (- ·)

/-- Pointwise negation preserves any convergence modulus `m`. -/
theorem IsModulus.neg [Neg R] (hm : IsModulus f g m) : IsModulus (-f) (-g) m :=
  IsModulus.map hm (- ·)

/-- Pointwise subtraction preserves limit convergence. -/
theorem Converges.sub [Sub R] (h₁ : Converges f₁ g₁) (h₂ : Converges f₂ g₂) :
    Converges (f₁ - f₂) (g₁ - g₂) := Converges.map₂ h₁ h₂ (· - ·)

/-- Pointwise subtraction combines moduli via `max (m₁ x) (m₂ x)`. -/
theorem IsModulus.sub [Sub R] (h₁ : IsModulus f₁ g₁ m₁) (h₂ : IsModulus f₂ g₂ m₂) :
    IsModulus (f₁ - f₂) (g₁ - g₂) fun x ↦ max (m₁ x) (m₂ x) :=
  IsModulus.map₂ h₁ h₂ (· - ·)

/-- Pointwise binary supremum preserves limit convergence. -/
theorem Converges.sup [Max R] (h₁ : Converges f₁ g₁) (h₂ : Converges f₂ g₂) :
    Converges (f₁ ⊔ f₂) (g₁ ⊔ g₂) := Converges.map₂ h₁ h₂ (· ⊔ ·)

/-- Pointwise binary supremum combines moduli via `max (m₁ x) (m₂ x)`. -/
theorem IsModulus.sup [Max R] (h₁ : IsModulus f₁ g₁ m₁) (h₂ : IsModulus f₂ g₂ m₂) :
    IsModulus (f₁ ⊔ f₂) (g₁ ⊔ g₂) fun x ↦ max (m₁ x) (m₂ x) :=
  IsModulus.map₂ h₁ h₂ (· ⊔ ·)

/-- Pointwise binary infimum preserves limit convergence. -/
theorem Converges.inf [Min R] (h₁ : Converges f₁ g₁) (h₂ : Converges f₂ g₂) :
    Converges (f₁ ⊓ f₂) (g₁ ⊓ g₂) := Converges.map₂ h₁ h₂ (· ⊓ ·)

/-- Pointwise binary infimum combines moduli via `max (m₁ x) (m₂ x)`. -/
theorem IsModulus.inf [Min R] (h₁ : IsModulus f₁ g₁ m₁) (h₂ : IsModulus f₂ g₂ m₂) :
    IsModulus (f₁ ⊓ f₂) (g₁ ⊓ g₂) fun x ↦ max (m₁ x) (m₂ x) :=
  IsModulus.map₂ h₁ h₂ (· ⊓ ·)

/-- Pointwise finite sums over a `Finset` preserve limit convergence. -/
theorem Converges.finset_sum {ι : Type*} [AddCommMonoid R] (I : Finset ι)
    {f : ι → ℕ → α → R} {g : ι → α → R} (h : ∀ i ∈ I, Converges (f i) (g i)) :
    Converges (fun s x ↦ ∑ i ∈ I, f i s x) fun x ↦ ∑ i ∈ I, g i x := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert i I hi ih =>
    have hstep := Converges.add (h i (Finset.mem_insert_self i I))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simpa [Pi.add_def, Finset.sum_insert hi] using hstep

/-- Pointwise finite sums over a `Finset` admit the supremum modulus `I.sup fun i ↦ m i x`. -/
theorem IsModulus.finset_sum {ι : Type*} [AddCommMonoid R] (I : Finset ι)
    {f : ι → ℕ → α → R} {g : ι → α → R} {m : ι → α → ℕ}
    (hm : ∀ i ∈ I, IsModulus (f i) (g i) (m i)) :
    IsModulus (fun s x ↦ ∑ i ∈ I, f i s x) (fun x ↦ ∑ i ∈ I, g i x)
      fun x ↦ I.sup fun i ↦ m i x :=
  isModulus_iff.2 fun x s hs ↦ Finset.sum_congr rfl fun i hi ↦
    isModulus_iff.1 (hm i hi) x s ((Finset.le_sup (f := fun j ↦ m j x) hi).trans hs)

/-- Pointwise finite products over a `Finset` preserve limit convergence. -/
theorem Converges.finset_prod {ι : Type*} [CommMonoid R] (I : Finset ι)
    {f : ι → ℕ → α → R} {g : ι → α → R} (h : ∀ i ∈ I, Converges (f i) (g i)) :
    Converges (fun s x ↦ ∏ i ∈ I, f i s x) fun x ↦ ∏ i ∈ I, g i x := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert i I hi ih =>
    have hstep := Converges.mul (h i (Finset.mem_insert_self i I))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simpa [Pi.mul_def, Finset.prod_insert hi] using hstep

/-- Pointwise finite products over a `Finset` admit the supremum modulus `I.sup fun i ↦ m i x`. -/
theorem IsModulus.finset_prod {ι : Type*} [CommMonoid R] (I : Finset ι)
    {f : ι → ℕ → α → R} {g : ι → α → R} {m : ι → α → ℕ}
    (hm : ∀ i ∈ I, IsModulus (f i) (g i) (m i)) :
    IsModulus (fun s x ↦ ∏ i ∈ I, f i s x) (fun x ↦ ∏ i ∈ I, g i x)
      fun x ↦ I.sup fun i ↦ m i x :=
  isModulus_iff.2 fun x s hs ↦ Finset.prod_congr rfl fun i hi ↦
    isModulus_iff.1 (hm i hi) x s ((Finset.le_sup (f := fun j ↦ m j x) hi).trans hs)

end PointwiseAlgebra

/-! ### Bundled algebraic subobjects of convergent sequence-limit pairs -/

section BundledSubobjects

/-- The additive submonoid of convergent `(sequence, limit)` pairs valued in `R`. -/
def convergesAddSubmonoid (α R : Type*) [AddZeroClass R] :
    AddSubmonoid ((ℕ → α → R) × (α → R)) where
  carrier := {p | Converges p.1 p.2}; zero_mem' := converges_const 0
  add_mem' a b := Converges.add a b

/-- Definitional unfolding of `convergesAddSubmonoid`. -/
theorem convergesAddSubmonoid_def (α R : Type*) [AddZeroClass R] :
    convergesAddSubmonoid α R =
      { carrier := {p | Converges p.1 p.2}, zero_mem' := converges_const 0
        add_mem' := fun a b ↦ Converges.add a b } := (rfl)

/-- Membership in `convergesAddSubmonoid α R` is equivalent to `Converges p.1 p.2`. -/
@[simp, grind =] theorem mem_convergesAddSubmonoid_iff {α R : Type*} [AddZeroClass R]
    {p : (ℕ → α → R) × (α → R)} :
    p ∈ convergesAddSubmonoid α R ↔ Converges p.1 p.2 := Iff.rfl

/-- The additive subgroup of convergent `(sequence, limit)` pairs valued in an additive group. -/
def convergesAddSubgroup (α R : Type*) [AddGroup R] :
    AddSubgroup ((ℕ → α → R) × (α → R)) where
  carrier := {p | Converges p.1 p.2}; zero_mem' := converges_const 0
  add_mem' a b := Converges.add a b; neg_mem' a := Converges.neg a

/-- Definitional unfolding of `convergesAddSubgroup`. -/
theorem convergesAddSubgroup_def (α R : Type*) [AddGroup R] :
    convergesAddSubgroup α R =
      { carrier := {p | Converges p.1 p.2}, zero_mem' := converges_const 0
        add_mem' := fun a b ↦ Converges.add a b, neg_mem' := fun a ↦ Converges.neg a } := (rfl)

/-- Membership in `convergesAddSubgroup α R` is equivalent to `Converges p.1 p.2`. -/
@[simp, grind =] theorem mem_convergesAddSubgroup_iff {α R : Type*} [AddGroup R]
    {p : (ℕ → α → R) × (α → R)} :
    p ∈ convergesAddSubgroup α R ↔ Converges p.1 p.2 := Iff.rfl

/-- The subsemiring of convergent `(sequence, limit)` pairs valued in a semiring `R`. -/
def convergesSubsemiring (α R : Type*) [Semiring R] :
    Subsemiring ((ℕ → α → R) × (α → R)) where
  carrier := {p | Converges p.1 p.2}; zero_mem' := converges_const 0; one_mem' := converges_const 1
  add_mem' a b := Converges.add a b; mul_mem' a b := Converges.mul a b

/-- Definitional unfolding of `convergesSubsemiring`. -/
theorem convergesSubsemiring_def (α R : Type*) [Semiring R] :
    convergesSubsemiring α R =
      { carrier := {p | Converges p.1 p.2}, zero_mem' := converges_const 0
        one_mem' := converges_const 1, add_mem' := fun a b ↦ Converges.add a b
        mul_mem' := fun a b ↦ Converges.mul a b } := (rfl)

/-- Membership in `convergesSubsemiring α R` is equivalent to `Converges p.1 p.2`. -/
@[simp, grind =] theorem mem_convergesSubsemiring_iff {α R : Type*} [Semiring R]
    {p : (ℕ → α → R) × (α → R)} :
    p ∈ convergesSubsemiring α R ↔ Converges p.1 p.2 := Iff.rfl

/-- The subring of convergent `(sequence, limit)` pairs valued in a ring `R`. -/
def convergesSubring (α R : Type*) [Ring R] :
    Subring ((ℕ → α → R) × (α → R)) where
  carrier := {p | Converges p.1 p.2}; zero_mem' := converges_const 0; one_mem' := converges_const 1
  add_mem' a b := Converges.add a b; mul_mem' a b := Converges.mul a b
  neg_mem' a := Converges.neg a

/-- Definitional unfolding of `convergesSubring`. -/
theorem convergesSubring_def (α R : Type*) [Ring R] :
    convergesSubring α R =
      { carrier := {p | Converges p.1 p.2}, zero_mem' := converges_const 0
        one_mem' := converges_const 1, add_mem' := fun a b ↦ Converges.add a b
        mul_mem' := fun a b ↦ Converges.mul a b, neg_mem' := fun a ↦ Converges.neg a } := (rfl)

/-- Membership in `convergesSubring α R` is equivalent to `Converges p.1 p.2`. -/
@[simp, grind =] theorem mem_convergesSubring_iff {α R : Type*} [Ring R]
    {p : (ℕ → α → R) × (α → R)} :
    p ∈ convergesSubring α R ↔ Converges p.1 p.2 := Iff.rfl

/-- The sublattice of convergent `(sequence, limit)` pairs valued in a lattice `L`. -/
def convergesSublattice (α L : Type*) [Lattice L] :
    Sublattice ((ℕ → α → L) × (α → L)) where
  carrier := {p | Converges p.1 p.2}; supClosed' _ a _ b := Converges.sup a b
  infClosed' _ a _ b := Converges.inf a b

/-- Definitional unfolding of `convergesSublattice`. -/
theorem convergesSublattice_def (α L : Type*) [Lattice L] :
    convergesSublattice α L =
      { carrier := {p | Converges p.1 p.2}
        supClosed' := fun _ a _ b ↦ Converges.sup a b
        infClosed' := fun _ a _ b ↦ Converges.inf a b } := (rfl)

/-- Membership in `convergesSublattice α L` is equivalent to `Converges p.1 p.2`. -/
@[simp, grind =] theorem mem_convergesSublattice_iff {α L : Type*} [Lattice L]
    {p : (ℕ → α → L) × (α → L)} :
    p ∈ convergesSublattice α L ↔ Converges p.1 p.2 := Iff.rfl

end BundledSubobjects

/-! ### Bit clamping and Boolean indicator approximations -/

section ClampBit
/-- Clamps a natural number into `{0, 1}` by sending `0` to `0` and nonzero values to `1`. -/
def clampBit (n : ℕ) : ℕ := if n = 0 then 0 else 1

/-- Definitional unfolding of `clampBit`. -/
theorem clampBit_def (n : ℕ) : clampBit n = if n = 0 then 0 else 1 := (rfl)

/-- `clampBit 0` evaluates to `0`. -/
@[simp, grind =] theorem clampBit_zero : clampBit 0 = 0 := (rfl)

/-- `clampBit 1` evaluates to `1`. -/
theorem clampBit_one : clampBit 1 = 1 := (rfl)

/-- `clampBit` sends every successor `n + 1` to `1`. -/
@[simp, grind =] theorem clampBit_succ (n : ℕ) : clampBit (n + 1) = 1 := (rfl)

/-- `clampBit n = 0` holds if and only if `n = 0`. -/
@[simp, grind =] theorem clampBit_eq_zero_iff {n : ℕ} : clampBit n = 0 ↔ n = 0 := by
  by_cases h : n = 0 <;> simp [clampBit_def, h]

/-- `clampBit n = 1` holds if and only if `n ≠ 0`. -/
@[simp, grind =] theorem clampBit_eq_one_iff {n : ℕ} : clampBit n = 1 ↔ n ≠ 0 := by
  by_cases h : n = 0 <;> simp [clampBit_def, h]

/-- `clampBit` is idempotent on `ℕ`. -/
@[simp, grind =] theorem clampBit_idem (n : ℕ) : clampBit (clampBit n) = clampBit n := by
  by_cases h : n = 0 <;> simp [clampBit_def, h]

/-- Every output of `clampBit` is at most `1`. -/
theorem clampBit_le_one (n : ℕ) : clampBit n ≤ 1 := by
  by_cases h : n = 0 <;> simp [clampBit_def, h]

/-- Every output of `clampBit` is `0` or `1`. -/
theorem clampBit_eq_zero_or_one (n : ℕ) : clampBit n = 0 ∨ clampBit n = 1 := by
  by_cases h : n = 0 <;> simp [clampBit_def, h]

/-- `clampBit` fixes every value of the `{0, 1}`-valued set indicator `A.indicator 1`. -/
@[simp, grind =] theorem clampBit_indicator_one {α : Type*} (A : Set α) (x : α) :
    clampBit (A.indicator (1 : α → ℕ) x) = A.indicator (1 : α → ℕ) x := by
  classical
  by_cases hx : x ∈ A <;> simp [hx]

/-- `clampBit` fixes `{0, 1}`-valued Boolean conditionals `cond b 1 0`. -/
theorem clampBit_cond_one_zero (b : Bool) : clampBit (cond b 1 0) = cond b 1 0 := by
  cases b <;> rfl

/-- Clamping any natural-valued approximation to `A.indicator 1` yields a `{0, 1}`-valued stage
sequence converging to `A.indicator 1`. -/
theorem Converges.clampBit_indicator_one {α : Type*} {f : ℕ → α → ℕ} {A : Set α}
    (h : Converges f (A.indicator 1)) :
    Converges (fun s x ↦ clampBit (f s x)) (A.indicator 1) := by
  simpa [Function.comp_def] using Converges.map h clampBit

/-- Clamping a natural-valued approximation to `A.indicator 1` preserves every modulus `m`. -/
theorem IsModulus.clampBit_indicator_one {α : Type*} {f : ℕ → α → ℕ} {A : Set α}
    {m : α → ℕ} (hm : IsModulus f (A.indicator 1) m) :
    IsModulus (fun s x ↦ clampBit (f s x)) (A.indicator 1) m := by
  simpa [Function.comp_def] using IsModulus.map hm clampBit

private lemma cond_one_zero_eq_indicator_one_iff {α : Type*} {A : Set α} {b : Bool} {x : α} :
    cond b (1 : ℕ) 0 = A.indicator (1 : α → ℕ) x ↔ (b = true ↔ x ∈ A) := by
  classical
  cases b <;> by_cases hx : x ∈ A <;> simp [hx]

/-- A Boolean stage sequence `p` induces `{0, 1}` guesses converging to `A.indicator 1` if and
only if `p s x = true ↔ x ∈ A` holds eventually in `s` at every point `x`. -/
theorem converges_cond_one_zero_indicator_iff {α : Type*} {p : ℕ → α → Bool} {A : Set α} :
    Converges (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) ↔
      ∀ x, ∀ᶠ s in atTop, (p s x = true ↔ x ∈ A) := by
  simp only [converges_iff_eventually, cond_one_zero_eq_indicator_one_iff]

/-- A function `m : α → ℕ` is a modulus for `cond (p s x) 1 0` converging to `A.indicator 1`
if and only if `p s x = true ↔ x ∈ A` holds for all `s ≥ m x`. -/
theorem isModulus_cond_one_zero_indicator_iff {α : Type*} {p : ℕ → α → Bool} {A : Set α}
    {m : α → ℕ} :
    IsModulus (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) m ↔
      ∀ x s, m x ≤ s → (p s x = true ↔ x ∈ A) := by
  simp only [isModulus_iff, cond_one_zero_eq_indicator_one_iff]

/-- Bit clamping `clampBit : ℕ → ℕ` is primitive recursive. -/
theorem primrec_clampBit : Primrec clampBit :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0) (Primrec.const 1)

/-- Bit clamping `clampBit : ℕ → ℕ` is computable. -/
theorem computable_clampBit : Computable clampBit := primrec_clampBit.to_comp

/-- Bit clamping `clampBit : ℕ → ℕ` is computable relative to any oracle set `O`. -/
theorem computableIn_clampBit (O : Set (ℕ →. ℕ)) : ComputableIn O clampBit :=
  primrec_clampBit.computableIn

/-- Testing equality with `1 : ℕ` as a Boolean `(· == 1)` is primitive recursive. -/
theorem primrec_beq_one : Primrec (· == (1 : ℕ)) :=
  Primrec.beq.comp Primrec.id (Primrec.const 1)

/-- Testing equality with `1 : ℕ` as a Boolean `(· == 1)` is computable. -/
theorem computable_beq_one : Computable (· == (1 : ℕ)) := primrec_beq_one.to_comp

/-- Testing equality with `1 : ℕ` as a Boolean `(· == 1)` is computable in any oracle set `O`. -/
theorem computableIn_beq_one (O : Set (ℕ →. ℕ)) : ComputableIn O (· == (1 : ℕ)) :=
  primrec_beq_one.computableIn

/-- Post-composing a uniformly computable binary function with `clampBit` preserves
`Computable₂`. -/
theorem Computable₂.clampBit_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β → ℕ} (hf : Computable₂ f) :
    Computable₂ fun a b ↦ clampBit (f a b) := computable_clampBit.comp hf

/-- Post-composing an oracle-computable binary function with `clampBit` preserves
`ComputableIn₂ O`. -/
theorem ComputableIn₂.clampBit_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {f : α → β → ℕ} (hf : ComputableIn₂ O f) :
    ComputableIn₂ O fun a b ↦ clampBit (f a b) := (computableIn_clampBit O).comp hf

/-- Converting a uniformly computable natural-valued binary function to `Bool` via `(· == 1)`
preserves `Computable₂`. -/
theorem Computable₂.beq_one_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β → ℕ} (hf : Computable₂ f) :
    Computable₂ fun a b ↦ f a b == 1 := computable_beq_one.comp hf

/-- Converting an oracle-computable natural-valued binary function to `Bool` via `(· == 1)`
preserves `ComputableIn₂ O`. -/
theorem ComputableIn₂.beq_one_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {f : α → β → ℕ} (hf : ComputableIn₂ O f) :
    ComputableIn₂ O fun a b ↦ f a b == 1 := (computableIn_beq_one O).comp hf

/-- Projecting a natural-valued approximation to `A.indicator 1` via `(· != 0)` yields Boolean
guesses whose `{0, 1}` conditionals converge to `A.indicator 1` (`(f s x != 0) = true ↔ x ∈ A`). -/
theorem Converges.bne_zero_indicator_one {α : Type*} {f : ℕ → α → ℕ} {A : Set α}
    (h : Converges f (A.indicator 1)) :
    Converges (fun s x ↦ cond (f s x != 0) (1 : ℕ) 0) (A.indicator 1) :=
  Converges.congr_eventually (Converges.clampBit_indicator_one h) fun x ↦
    Eventually.of_forall fun s ↦ by cases f s x <;> rfl

/-- Projecting a natural-valued approximation to `A.indicator 1` via `(· != 0)` preserves any
convergence modulus `m`. -/
theorem IsModulus.bne_zero_indicator_one {α : Type*} {f : ℕ → α → ℕ} {A : Set α} {m : α → ℕ}
    (hm : IsModulus f (A.indicator 1) m) :
    IsModulus (fun s x ↦ cond (f s x != 0) (1 : ℕ) 0) (A.indicator 1) m :=
  isModulus_iff.2 fun x s hs ↦ by
    have heq : cond (f s x != 0) (1 : ℕ) 0 = clampBit (f s x) := by cases f s x <;> rfl
    exact heq.trans (isModulus_iff.1 (IsModulus.clampBit_indicator_one hm) x s hs)

/-- Nonzero Boolean projection `(· != (0 : ℕ))` is primitive recursive. -/
theorem primrec_bne_zero : Primrec (· != (0 : ℕ)) :=
  Primrec.not.comp (Primrec.beq.comp Primrec.id (Primrec.const 0))

/-- Post-composing with `(· != 0)` preserves `Computable₂`. -/
theorem Computable₂.bne_zero_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β → ℕ} (hf : Computable₂ f) :
    Computable₂ fun a b ↦ f a b != 0 := primrec_bne_zero.to_comp.comp hf

/-- Post-composing with `(· != 0)` preserves `ComputableIn₂ O`. -/
theorem ComputableIn₂.bne_zero_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {f : α → β → ℕ} (hf : ComputableIn₂ O f) :
    ComputableIn₂ O fun a b ↦ f a b != 0 := primrec_bne_zero.computableIn.comp hf

end ClampBit

/-! ### Canonical least modulus and monotone envelope -/

section LeastModulus

variable {α β : Type*} {f : ℕ → α → β} {g : α → β} {m : α → ℕ}

/-- The **pointwise least modulus** of `h : Converges f g`, sending `x` to the smallest stage
`s₀` such that `f s x = g x` for all `s ≥ s₀`. -/
noncomputable def Converges.leastModulus (h : Converges f g) (x : α) : ℕ := by
  classical exact Nat.find (converges_iff_forall_exists.1 h x)

/-- Definitional unfolding of `Converges.leastModulus` via `Nat.find`. -/
theorem Converges.leastModulus_def (h : Converges f g) (x : α) :
    Converges.leastModulus h x =
      @Nat.find _ (Classical.decPred _) (converges_iff_forall_exists.1 h x) := (rfl)

/-- The least modulus of a convergent sequence is indeed a modulus of convergence. -/
theorem Converges.isModulus_leastModulus (h : Converges f g) :
    IsModulus f g (Converges.leastModulus h) := by
  classical exact isModulus_iff.2 fun x s hs ↦
    Nat.find_spec (converges_iff_forall_exists.1 h x) s hs

/-- Every modulus of `f` converging to `g` pointwise dominates `Converges.leastModulus h`. -/
theorem Converges.leastModulus_le_of_isModulus (h : Converges f g) (hm : IsModulus f g m) :
    Converges.leastModulus h ≤ m := by
  classical exact fun x ↦ Nat.find_min' (converges_iff_forall_exists.1 h x) (isModulus_iff.1 hm x)

/-- **Universal property of the least modulus.** A function `m : α → ℕ` is a modulus for `h`
if and only if `Converges.leastModulus h ≤ m` pointwise. -/
@[simp, grind =]
theorem Converges.isModulus_iff_leastModulus_le (h : Converges f g) :
    IsModulus f g m ↔ Converges.leastModulus h ≤ m :=
  ⟨Converges.leastModulus_le_of_isModulus h, (Converges.isModulus_leastModulus h).mono⟩

/-- The least modulus of a stage-constant sequence is identically zero. -/
@[simp]
theorem leastModulus_const (g : α → β) :
    Converges.leastModulus (converges_const g) = 0 :=
  funext fun x ↦ Nat.eq_zero_of_le_zero
    (Converges.leastModulus_le_of_isModulus (converges_const g) (isModulus_const g 0) x)

/-- `Converges.leastModulus h x = 0` if and only if `f s x = g x` already holds at every stage
`s`. -/
theorem Converges.leastModulus_eq_zero_iff (h : Converges f g) {x : α} :
    Converges.leastModulus h x = 0 ↔ ∀ s, f s x = g x := by
  classical rw [Converges.leastModulus_def, Nat.find_eq_zero]; simp

/-- `0 < Converges.leastModulus h x` if and only if `f` disagrees with `g` at `x` at some
stage. -/
theorem Converges.leastModulus_pos_iff (h : Converges f g) {x : α} :
    0 < Converges.leastModulus h x ↔ ∃ s, f s x ≠ g x := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Converges.leastModulus_eq_zero_iff]; push Not; rfl

/-- Whenever `0 < Converges.leastModulus h x`, the stage immediately preceding
`Converges.leastModulus h x` disagrees with the limit `g x`. -/
theorem Converges.apply_pred_leastModulus_ne (h : Converges f g) {x : α}
    (hpos : 0 < Converges.leastModulus h x) :
    f (Converges.leastModulus h x - 1) x ≠ g x := by
  classical
  intro heq
  have hge : ∀ t, Converges.leastModulus h x - 1 ≤ t → f t x = g x := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact heq
    · exact isModulus_iff.1 (Converges.isModulus_leastModulus h) x t (by omega)
  have hle : Converges.leastModulus h x ≤ Converges.leastModulus h x - 1 :=
    Nat.find_min' (converges_iff_forall_exists.1 h x) hge
  omega

/-- Exact characterization of a positive least modulus `Converges.leastModulus h x = s + 1`: stage
`s` is the last stage at which `f` disagrees with `g x`. -/
theorem Converges.leastModulus_eq_succ_iff (h : Converges f g) {x : α} {s : ℕ} :
    Converges.leastModulus h x = s + 1 ↔ f s x ≠ g x ∧ ∀ t, s + 1 ≤ t → f t x = g x := by
  constructor
  · intro heq
    have hpos : 0 < Converges.leastModulus h x := by omega
    have hne := Converges.apply_pred_leastModulus_ne h hpos
    rw [heq, Nat.add_sub_cancel] at hne
    exact ⟨hne, fun t ht ↦ isModulus_iff.1 (Converges.isModulus_leastModulus h) x t (by omega)⟩
  · rintro ⟨hne, hge⟩
    classical
    refine le_antisymm (Nat.find_min' (converges_iff_forall_exists.1 h x) hge) ?_
    by_contra hlt
    exact hne (isModulus_iff.1 (Converges.isModulus_leastModulus h) x s (by omega))

/-- On a locally finite order with bottom, `partialSups (Converges.leastModulus h)` is
monotone. -/
theorem Converges.monotone_partialSups_leastModulus [Preorder α] [LocallyFiniteOrderBot α]
    (h : Converges f g) : Monotone (partialSups (Converges.leastModulus h)) :=
  partialSups_monotone (Converges.leastModulus h)

/-- On a locally finite order with bottom, `partialSups (Converges.leastModulus h)` is a modulus
for `h`. -/
theorem Converges.isModulus_partialSups_leastModulus [Preorder α] [LocallyFiniteOrderBot α]
    (h : Converges f g) : IsModulus f g (partialSups (Converges.leastModulus h)) :=
  (Converges.isModulus_leastModulus h).partialSups

/-- **Least monotone modulus.** On a locally finite order with bottom,
`partialSups (Converges.leastModulus h)` is the pointwise smallest monotone modulus of `h`. -/
theorem Converges.monotone_and_isModulus_iff_partialSups_leastModulus_le
    [Preorder α] [LocallyFiniteOrderBot α] (h : Converges f g) :
    Monotone m ∧ IsModulus f g m ↔
      Monotone m ∧ partialSups (Converges.leastModulus h) ≤ m := by
  refine and_congr_right fun hm_mono ↦ ?_
  rw [Converges.isModulus_iff_leastModulus_le h]
  exact ⟨fun hle x ↦ partialSups_le _ _ _ fun y hy ↦ (hle y).trans (hm_mono hy),
    (le_partialSups (Converges.leastModulus h)).trans⟩

end LeastModulus

/-! ### Instability undergraph and Turing minimality of `leastModulus` -/

section InstabilityUndergraph

variable {f : ℕ → ℕ → ℕ} {g m : ℕ → ℕ}

/-- A coordinate-stage code `Nat.pair x s` lies outside `instabilitySet f` if and only if `s` is
at least `Converges.leastModulus h x`. -/
theorem Converges.notMem_instabilitySet_pair_iff (h : Converges f g) {x s : ℕ} :
    Nat.pair x s ∉ instabilitySet f ↔ Converges.leastModulus h x ≤ s := by
  rw [mem_instabilitySet_pair_iff]
  push Not
  constructor
  · intro hstab
    have hge : ∀ t, s ≤ t → f t x = g x := by
      have hfx : f s x = g x := h.apply_eq_of_forall_le fun t ht ↦ by
        have hsub := hstab (t - s)
        rwa [Nat.add_sub_cancel' ht] at hsub
      intro t ht
      have hsub := hstab (t - s)
      rw [Nat.add_sub_cancel' ht] at hsub
      exact hsub.trans hfx
    classical
    exact Nat.find_min' (converges_iff_forall_exists.1 h x) hge
  · intro hle t
    have hm := isModulus_iff.1 (Converges.isModulus_leastModulus h)
    rw [hm x (s + t) (by omega), hm x s hle]

/-- **Instability undergraph.** For any convergent sequence `h : Converges f g`, `Nat.pair x s`
belongs to `instabilitySet f` if and only if `s < Converges.leastModulus h x`. -/
theorem Converges.mem_instabilitySet_pair_iff_lt (h : Converges f g) {x s : ℕ} :
    Nat.pair x s ∈ instabilitySet f ↔ s < Converges.leastModulus h x := by
  rw [← not_iff_not, Converges.notMem_instabilitySet_pair_iff h, not_lt]

/-- Arbitrary code form of the strict undergraph representation of `instabilitySet f`. -/
theorem Converges.mem_instabilitySet_iff_lt (h : Converges f g) {n : ℕ} :
    n ∈ instabilitySet f ↔ n.unpair.2 < Converges.leastModulus h n.unpair.1 := by
  simpa only [Nat.pair_unpair] using
    Converges.mem_instabilitySet_pair_iff_lt h (x := n.unpair.1) (s := n.unpair.2)

/-- **Unconditional computability of `leastModulus` from instability.** Without any computability
assumption on `f`, `Converges.leastModulus h` is computable in `(instabilitySet f).oracle` by
unbounded search for the first stable stage. -/
theorem Converges.computableIn_leastModulus_instabilitySet (h : Converges f g) :
    ComputableIn {(instabilitySet f).oracle} (Converges.leastModulus h) := by
  have hU : Nat.RecursiveIn {(instabilitySet f).oracle} (instabilitySet f).oracle :=
    .oracle _ rfl
  refine RecursiveIn.iff_nat.2 (hU.rfind.of_eq_tot fun x ↦ ?_)
  refine Nat.mem_rfind.2 ⟨?_, fun {s} hs ↦ ?_⟩
  · have hnot : Nat.pair x (Converges.leastModulus h x) ∉ instabilitySet f :=
      (Converges.notMem_instabilitySet_pair_iff h).2 le_rfl
    simp [Set.oracle_apply, hnot]
  · have hmem : Nat.pair x s ∈ instabilitySet f :=
      (Converges.mem_instabilitySet_pair_iff_lt h).2 hs
    simp [Set.oracle_apply, hmem]

/-- **Unconditional reducibility of instability to `leastModulus`.** Without any computability
assumption on `f`, `(instabilitySet f).oracle` reduces to `Converges.leastModulus h` by comparing
`n.unpair.2` against `Converges.leastModulus h n.unpair.1`. -/
theorem Converges.instabilitySet_turingReducible_leastModulus (h : Converges f g) :
    TuringReducible (instabilitySet f).oracle
      (fun x ↦ Part.some (Converges.leastModulus h x)) := by
  apply (Set.turingReducible_iff_computableIn_indicator _ _).2
  have hm : ComputableIn {(fun x ↦ Part.some (Converges.leastModulus h x) : ℕ →. ℕ)}
      (Converges.leastModulus h) :=
    RecursiveIn.oracle _ rfl
  have hlt : ComputableIn {(fun x ↦ Part.some (Converges.leastModulus h x) : ℕ →. ℕ)}
      fun n : ℕ ↦ decide (n.unpair.2 < Converges.leastModulus h n.unpair.1) :=
    Primrec.nat_lt.decide.computableIn.comp <|
      (Primrec.snd.comp Primrec.unpair).computableIn.pair
        (hm.comp (Primrec.fst.comp Primrec.unpair).computableIn)
  have hcond := Nat.RecursiveIn.cond hlt
    (Nat.Primrec.const 1).recursiveIn (Nat.Primrec.const 0).recursiveIn
  refine RecursiveIn.of_eq (RecursiveIn.iff_nat.2 hcond) fun n ↦ ?_
  by_cases hn : n ∈ instabilitySet f
  · simp [hn, (Converges.mem_instabilitySet_iff_lt h).1 hn]
  · simp [hn, mt (Converges.mem_instabilitySet_iff_lt h).2 hn]

/-- **Unconditional Turing equivalence between `leastModulus` and `instabilitySet`.** For every
convergent sequence `f : ℕ → ℕ → ℕ`, the partial-function lift of `Converges.leastModulus h` has
the exact Turing degree of `(instabilitySet f).oracle`. -/
theorem Converges.turingEquivalent_leastModulus_instabilitySet (h : Converges f g) :
    TuringEquivalent (fun x ↦ Part.some (Converges.leastModulus h x))
      (instabilitySet f).oracle :=
  ⟨Converges.computableIn_leastModulus_instabilitySet h,
    Converges.instabilitySet_turingReducible_leastModulus h⟩

/-- **Oracle-relative minimality of `leastModulus`.** For a uniformly computable sequence `f`,
any single oracle `O` that computes some modulus `m` of `f` also computes
`Converges.leastModulus h`. -/
theorem Converges.computableIn_leastModulus_of_isModulus {O : ℕ →. ℕ} (h : Converges f g)
    (hf : Computable₂ f) (hm : IsModulus f g m) (hmc : ComputableIn {O} m) :
    ComputableIn {O} (Converges.leastModulus h) :=
  TuringReducible.trans (Converges.computableIn_leastModulus_instabilitySet h)
    (hm.instabilitySet_turingReducible hf hmc)

/-- **Turing minimality of `leastModulus` among all moduli.** When `f` is uniformly computable,
`Converges.leastModulus h` is Turing reducible to every modulus `m` of `f`. -/
theorem Converges.leastModulus_turingReducible_of_isModulus (h : Converges f g)
    (hf : Computable₂ f) (hm : IsModulus f g m) :
    TuringReducible (fun x ↦ Part.some (Converges.leastModulus h x))
      (fun x ↦ Part.some (m x)) :=
  Converges.computableIn_leastModulus_of_isModulus h hf hm (RecursiveIn.oracle _ rfl)

/-- For a uniformly computable sequence `f`, `Converges.leastModulus h` is computable if and only
if `f` admits some computable modulus. -/
theorem Converges.computable_leastModulus_iff (h : Converges f g) (hf : Computable₂ f) :
    Computable (Converges.leastModulus h) ↔ ∃ m, Computable m ∧ IsModulus f g m := by
  constructor
  · exact fun hc ↦ ⟨Converges.leastModulus h, hc, Converges.isModulus_leastModulus h⟩
  · rintro ⟨m, hmc, hm⟩
    have hO : ComputableIn {fun _ : ℕ ↦ Part.some 0} (Converges.leastModulus h) :=
      Converges.computableIn_leastModulus_of_isModulus h hf hm hmc.computableIn
    exact (RecursiveIn.partrec_of_const hO).of_eq_tot fun _ ↦ Part.mem_some_iff.2 rfl

/-- The least modulus of any uniformly computable convergent sequence `f : ℕ → ℕ → ℕ` has
c.e. Turing degree, witnessed by `instabilitySet f`. -/
theorem Converges.exists_rePred_turingEquivalent_leastModulus (h : Converges f g)
    (hf : Computable₂ f) :
    ∃ U : Set ℕ, REPred (· ∈ U) ∧
      TuringEquivalent (fun x ↦ Part.some (Converges.leastModulus h x)) U.oracle :=
  ⟨instabilitySet f, rePred_mem_instabilitySet hf,
    Converges.turingEquivalent_leastModulus_instabilitySet h⟩

end InstabilityUndergraph

/-! ### Finite-prefix patching and eventual domination -/

section EventualDomination

/-- Updating an oracle-computable function `g : ℕ → β` at a single input `x₀` preserves
`ComputableIn O`. -/
theorem computableIn_update {β : Type*} [Primcodable β]
    {O : Set (ℕ →. ℕ)} {g : ℕ → β} (hg : ComputableIn O g) (x₀ : ℕ) (v : β) :
    ComputableIn O (Function.update g x₀ v) := by
  have hc : ComputableIn O fun x : ℕ ↦ decide (x = x₀) :=
    (Primrec.eq.decide.comp Primrec.id (Primrec.const x₀)).computableIn
  have hg_nat : Nat.RecursiveIn O fun x ↦ Part.some (encode (g x)) :=
    RecursiveIn.iff_nat.1 (Primrec.encode.computableIn.comp hg)
  have hv_nat : Nat.RecursiveIn O fun _ : ℕ ↦ Part.some (encode v) :=
    (Nat.Primrec.const (encode v)).recursiveIn
  have hcond : ComputableIn O fun x ↦ if x = x₀ then encode v else encode (g x) :=
    RecursiveIn.iff_nat.2 <| (Nat.RecursiveIn.cond hc hv_nat hg_nat).of_eq fun x ↦ by
      by_cases hx : x = x₀ <;> simp [hx]
  have hdec : ComputableIn O fun n : ℕ ↦ (decode (α := β) n).getD v :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const v)).computableIn
  exact RecursiveIn.of_eq (hdec.comp hcond) fun x ↦ by
    by_cases hx : x = x₀ <;> simp [hx]

/-- Updating a computable function `g : ℕ → β` at one input `x₀` preserves `Computable`. -/
theorem computable_update {β : Type*} [Primcodable β] {g : ℕ → β}
    (hg : Computable g) (x₀ : ℕ) (v : β) : Computable (Function.update g x₀ v) :=
  (recursiveIn_empty_iff.1 (computableIn_update hg.computableIn x₀ v)).of_eq_tot
    fun _ ↦ Part.mem_some_iff.2 rfl

/-- Modifying `g₁ : ℕ → β` on finitely many inputs (`g₁ =ᶠ[atTop] g₂`) preserves
`ComputableIn O`. -/
theorem computableIn_of_eventuallyEq {β : Type*} [Primcodable β] {O : Set (ℕ →. ℕ)}
    {g₁ g₂ : ℕ → β} (hg₁ : ComputableIn O g₁) (h : g₁ =ᶠ[atTop] g₂) :
    ComputableIn O g₂ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hpatch : ∀ n : ℕ, ∃ g' : ℕ → β, ComputableIn O g' ∧
      (∀ x < n, g' x = g₂ x) ∧ (∀ x, n ≤ x → g' x = g₁ x) := by
    intro n
    induction n with
    | zero => exact ⟨g₁, hg₁, fun _ hx ↦ absurd hx (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
    | succ n ih =>
      obtain ⟨g', hg', hlt, hge⟩ := ih
      refine ⟨Function.update g' n (g₂ n), computableIn_update hg' n (g₂ n),
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hxn | rfl
        · rw [Function.update_of_ne (Nat.ne_of_lt hxn), hlt x hxn]
        · exact Function.update_self x (g₂ x) g'
      · rw [Function.update_of_ne (by omega), hge x (by omega)]
  obtain ⟨g', hg', hlt, hge⟩ := hpatch N
  have heq : g' = g₂ := funext fun x ↦ by
    by_cases hx : x < N
    · exact hlt x hx
    · exact (hge x (by omega)).trans (hN x (by omega))
  exact heq ▸ hg'

/-- Modifying `g₁ : ℕ → β` on finitely many inputs (`g₁ =ᶠ[atTop] g₂`) preserves
`Computable`. -/
theorem computable_of_eventuallyEq {β : Type*} [Primcodable β] {g₁ g₂ : ℕ → β}
    (hg₁ : Computable g₁) (h : g₁ =ᶠ[atTop] g₂) : Computable g₂ :=
  (recursiveIn_empty_iff.1 (computableIn_of_eventuallyEq hg₁.computableIn h)).of_eq_tot
    fun _ ↦ Part.mem_some_iff.2 rfl

/-- Eventual equality on `ℕ → β` preserves `ComputableIn O` in both directions. -/
theorem computableIn_congr_eventuallyEq {β : Type*} [Primcodable β] {O : Set (ℕ →. ℕ)}
    {g₁ g₂ : ℕ → β} (h : g₁ =ᶠ[atTop] g₂) : ComputableIn O g₁ ↔ ComputableIn O g₂ :=
  ⟨fun h₁ ↦ computableIn_of_eventuallyEq h₁ h,
    fun h₂ ↦ computableIn_of_eventuallyEq h₂ h.symm⟩

/-- Eventual equality on `ℕ → β` preserves `Computable` in both directions. -/
theorem computable_congr_eventuallyEq {β : Type*} [Primcodable β] {g₁ g₂ : ℕ → β}
    (h : g₁ =ᶠ[atTop] g₂) : Computable g₁ ↔ Computable g₂ :=
  ⟨fun h₁ ↦ computable_of_eventuallyEq h₁ h,
    fun h₂ ↦ computable_of_eventuallyEq h₂ h.symm⟩

/-- **Eventual-domination modulus repair.** If `m` is a modulus for `f : ℕ → ℕ → β`
converging to `g` and `d` eventually dominates `m` (`m ≤ᶠ[atTop] d`), then adding a constant
`M` turns `d` into a genuine modulus `fun x ↦ d x + M` everywhere on `ℕ`. -/
theorem IsModulus.exists_add_const_of_eventuallyLE {β : Type*}
    {f : ℕ → ℕ → β} {g : ℕ → β} {m d : ℕ → ℕ}
    (hm : IsModulus f g m) (hdom : m ≤ᶠ[atTop] d) :
    ∃ M : ℕ, IsModulus f g fun x ↦ d x + M := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdom
  refine ⟨(Finset.range N).sup m, hm.mono fun x ↦ ?_⟩
  by_cases hx : x < N
  · exact (Finset.le_sup (Finset.mem_range.2 hx)).trans (Nat.le_add_left _ _)
  · exact (hN x (by omega)).trans (Nat.le_add_right _ _)

/-- If a modulus `m` is eventually dominated by an `O`-computable function `d`, then `f` admits
an `O`-computable modulus. -/
theorem IsModulus.exists_computableIn_of_eventuallyLE {β : Type*} {O : Set (ℕ →. ℕ)}
    {f : ℕ → ℕ → β} {g : ℕ → β} {m d : ℕ → ℕ}
    (hm : IsModulus f g m) (hd : ComputableIn O d) (hdom : m ≤ᶠ[atTop] d) :
    ∃ m' : ℕ → ℕ, ComputableIn O m' ∧ IsModulus f g m' := by
  obtain ⟨M, hM⟩ := IsModulus.exists_add_const_of_eventuallyLE hm hdom
  exact ⟨fun x ↦ d x + M,
    Primrec.nat_add.computableIn.comp (hd.pair (ComputableIn.const M)), hM⟩

/-- **Eventual-domination limit computability (oracle-relative).** If `f : ℕ → ℕ → β` is
uniformly computable in `O` and has a modulus `m` eventually dominated by an `O`-computable
function `d`, then the limit `g` is computable in `O`. -/
theorem IsModulus.computableIn_of_eventuallyLE {β : Type*} [Primcodable β]
    {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ → β} {g : ℕ → β} {m d : ℕ → ℕ}
    (hm : IsModulus f g m) (hf : ComputableIn₂ O f) (hd : ComputableIn O d)
    (hdom : m ≤ᶠ[atTop] d) : ComputableIn O g :=
  let ⟨_, hm'c, hm'⟩ := IsModulus.exists_computableIn_of_eventuallyLE hm hd hdom
  hm'.computableIn hf hm'c

/-- If a modulus `m` is eventually dominated by a computable function `d`, then `f` admits a
computable modulus. -/
theorem IsModulus.exists_computable_of_eventuallyLE {β : Type*}
    {f : ℕ → ℕ → β} {g : ℕ → β} {m d : ℕ → ℕ}
    (hm : IsModulus f g m) (hd : Computable d) (hdom : m ≤ᶠ[atTop] d) :
    ∃ m' : ℕ → ℕ, Computable m' ∧ IsModulus f g m' := by
  obtain ⟨M, hM⟩ := IsModulus.exists_add_const_of_eventuallyLE hm hdom
  exact ⟨fun x ↦ d x + M, Primrec.nat_add.to_comp.comp hd (Computable.const M), hM⟩

/-- **Eventual-domination limit computability.** If `f : ℕ → ℕ → β` is uniformly computable
and has a modulus `m` eventually dominated by a computable function `d`, then `g` is computable. -/
theorem IsModulus.computable_of_eventuallyLE {β : Type*} [Primcodable β] {f : ℕ → ℕ → β}
    {g : ℕ → β} {m d : ℕ → ℕ} (hm : IsModulus f g m) (hf : Computable₂ f)
    (hd : Computable d) (hdom : m ≤ᶠ[atTop] d) : Computable g :=
  let ⟨_, hm'c, hm'⟩ := IsModulus.exists_computable_of_eventuallyLE hm hd hdom
  hm'.computable hf hm'c

end EventualDomination

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses
/-- Explicit `{0, 1}`-valued computable approximation `stepApprox s x` equal to `1` for `s ≤ x`
and `0` for `x < s`, stabilizing to `0` at exact stage `x + 1`. -/
def stepApprox (s x : ℕ) : ℕ := if s ≤ x then 1 else 0

/-- Definitional unfolding of `stepApprox`. -/
theorem stepApprox_def (s x : ℕ) : stepApprox s x = if s ≤ x then 1 else 0 := (rfl)

/-- `stepApprox s x` equals `1` whenever `s ≤ x`. -/
@[simp, grind =]
theorem stepApprox_eq_one_of_le {s x : ℕ} (h : s ≤ x) : stepApprox s x = 1 := by
  simp [stepApprox_def, h]

/-- `stepApprox s x` equals `0` whenever `x < s`. -/
@[simp, grind =]
theorem stepApprox_eq_zero_of_lt {s x : ℕ} (h : x < s) : stepApprox s x = 0 := by
  simp [stepApprox_def, Nat.not_le_of_lt h]

/-- `stepApprox` has explicit modulus `x ↦ x + 1` for converging to the zero function. -/
theorem isModulus_stepApprox : IsModulus stepApprox (fun _ ↦ 0) (· + 1) :=
  isModulus_iff.2 fun _ _ hs ↦ stepApprox_eq_zero_of_lt hs

/-- `stepApprox` converges pointwise to the zero function `fun _ ↦ 0`. -/
theorem converges_stepApprox : Converges stepApprox (fun _ ↦ 0) :=
  isModulus_stepApprox.converges

/-- The canonical least modulus of `stepApprox` is `x ↦ x + 1`, which is strictly positive and
unbounded across `ℕ`. -/
@[simp, grind =]
theorem leastModulus_stepApprox (x : ℕ) :
    Converges.leastModulus converges_stepApprox x = x + 1 :=
  (Converges.leastModulus_eq_succ_iff converges_stepApprox).2
    ⟨by simp, fun _ ht ↦ stepApprox_eq_zero_of_lt ht⟩

/-- `stepApprox` is primitive recursive, hence uniformly computable. -/
theorem computable₂_stepApprox : Computable₂ stepApprox :=
  (Primrec.ite Primrec.nat_le (Primrec.const 1) (Primrec.const 0)).to_comp

/-- The least modulus of `stepApprox` is computable despite being strictly positive and
unbounded. -/
theorem computable_leastModulus_stepApprox :
    Computable (Converges.leastModulus converges_stepApprox) :=
  Primrec.succ.to_comp.of_eq fun x ↦ (leastModulus_stepApprox x).symm

/-- The bounded diagonal-halting approximation `(∅ : Set ℕ).jumpApproximation` to `∅'` is
uniformly computable without oracles. -/
theorem computable₂_jumpApproximation_empty :
    Computable₂ (∅ : Set ℕ).jumpApproximation := by
  have h0 : ComputableIn₂ {(∅ : Set ℕ).oracle} (∅ : Set ℕ).jumpApproximation :=
    (∅ : Set ℕ).computableIn₂_jumpApproximation
  rw [Set.oracle_empty] at h0
  exact (RecursiveIn.partrec_of_const h0).of_eq_tot fun _ ↦ Part.mem_some_iff.2 rfl

/-- The computable approximation `(∅ : Set ℕ).jumpApproximation` to the halting set `∅'`
admits no computable modulus of convergence. -/
theorem not_exists_computable_isModulus_jumpApproximation_empty :
    ¬ ∃ m : ℕ → ℕ, Computable m ∧
      IsModulus (∅ : Set ℕ).jumpApproximation ((∅ : Set ℕ).jump.indicator 1) m := by
  rintro ⟨m, hmc, hm⟩
  have hχ : Computable ((∅ : Set ℕ).jump.indicator 1 : ℕ → ℕ) :=
    hm.computable computable₂_jumpApproximation_empty hmc
  have hp : Partrec (∅ : Set ℕ).jump.oracle :=
    hχ.partrec.of_eq fun n ↦ (Set.oracle_apply _ n).symm
  have hred : TuringReducible (∅ : Set ℕ).jump.oracle (∅ : Set ℕ).oracle :=
    (Set.turingReducible_empty_iff _).2 ((Set.partrec_oracle_iff _).1 hp)
  exact (∅ : Set ℕ).not_jump_turingReducible hred

/-- The least modulus of `(∅ : Set ℕ).converges_jumpApproximation` is not computable. -/
theorem not_computable_leastModulus_jumpApproximation_empty :
    ¬ Computable (Converges.leastModulus (∅ : Set ℕ).converges_jumpApproximation) :=
  mt ((Converges.computable_leastModulus_iff (∅ : Set ℕ).converges_jumpApproximation
    computable₂_jumpApproximation_empty).1) not_exists_computable_isModulus_jumpApproximation_empty

/-- No computable function eventually dominates `(∅ : Set ℕ).converges_jumpApproximation`'s
least modulus. -/
theorem not_exists_computable_eventuallyLE_leastModulus_jumpApproximation_empty :
    ¬ ∃ d : ℕ → ℕ, Computable d ∧
      Converges.leastModulus (∅ : Set ℕ).converges_jumpApproximation ≤ᶠ[atTop] d :=
  fun ⟨_, hd, hdom⟩ ↦ not_exists_computable_isModulus_jumpApproximation_empty <|
    IsModulus.exists_computable_of_eventuallyLE
      (Converges.isModulus_leastModulus (∅ : Set ℕ).converges_jumpApproximation) hd hdom

/-- Although `Converges.leastModulus (∅ : Set ℕ).converges_jumpApproximation` is not computable,
it is Turing equivalent to the halting oracle `(∅ : Set ℕ).jump.oracle`. -/
theorem turingEquivalent_leastModulus_jumpApproximation_empty :
    TuringEquivalent
      (fun e ↦ Part.some (Converges.leastModulus (∅ : Set ℕ).converges_jumpApproximation e))
      (∅ : Set ℕ).jump.oracle := by
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hF, hFdom⟩ := exists_recursiveIn_dom_iff_mem_instabilitySet
      (∅ : Set ℕ).computableIn₂_jumpApproximation
    have hdom : {n | (F n).Dom} = instabilitySet (∅ : Set ℕ).jumpApproximation := Set.ext hFdom
    have hU : TuringReducible (instabilitySet (∅ : Set ℕ).jumpApproximation).oracle
        (∅ : Set ℕ).jump.oracle :=
      hdom ▸ (∅ : Set ℕ).turingReducible_jump_of_recursiveIn hF
    exact TuringReducible.trans
      (Converges.computableIn_leastModulus_instabilitySet
        (∅ : Set ℕ).converges_jumpApproximation) hU
  · apply (Set.turingReducible_iff_computableIn_indicator _ _).2
    exact (Converges.isModulus_leastModulus
      (∅ : Set ℕ).converges_jumpApproximation).computableIn
      computable₂_jumpApproximation_empty.computableIn
      (RecursiveIn.oracle _ rfl)

end Witnesses

end PaperLib.Approximation
