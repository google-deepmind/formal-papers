module

public import PaperLib.Order.Lattice.ResiduatedLattice
public import Mathlib.Order.Closure

/-!
# Closure Operators, Interior Operators, Nuclei, and Conuclei on Residuated Lattices

This module develops closure operators, interior operators, nuclei, and conuclei on posets and
residuated lattices, factors `ResiduatedLattice.IsClosureOperator` onto Mathlib's bundled
`ClosureOperator`, and constructs the induced residuated lattice structures on the fixed-point
images $A_\gamma$ and $A_\sigma$ together with preservation of commutativity, integrality, and
cancellativity under standard Lean axioms.

## Main declarations

- `ResiduatedLattice.IsClosureOperator`, `ResiduatedLattice.IsClosureOperator.toClosureOperator`,
  `ClosureOperator.isClosureOperator`, `ResiduatedLattice.IsInteriorOperator`: closure and interior
  operator predicates on posets factored onto Mathlib's `ClosureOperator`.
- `ResiduatedLattice.IsNucleus`, `ResiduatedLattice.IsConucleus`: multiplicative closure operators
  (nuclei) and unital multiplicative interior operators (conuclei) on residuated lattices.
- `ResiduatedLattice.NucleusImage`, `ResiduatedLattice.NucleusImage.instResiduatedLattice`,
  `ResiduatedLattice.ConucleusImage`, `ResiduatedLattice.ConucleusImage.instResiduatedLattice`:
  fixed-point residuated lattices $A_\gamma$ and $A_\sigma$ of nuclei and conuclei.

## References

- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, vol. 151, Elsevier,
  2007 (DOI: `10.1016/s0049-237x(07)x8002-9`).
- N. Galatos and H. Ono, "Glivenko theorems for substructural logics over FL", *Journal of Symbolic
  Logic* (2006), DOI: `10.2178/jsl/1164060460`.
* Quentin Blomet, Bruno Da Ré, *Reaching Classicality through Transitive Closure*,
  arXiv:2503.22492 (2025) (source licensed under CC BY 4.0).
-/

public section

section ClosureAndInteriorOperators

namespace ResiduatedLattice

variable {P : Type*} [PartialOrder P]

/-- A unary operation $\gamma : P \to P$ on a poset $P$ is a closure operator if it is the
underlying function of a Mathlib `ClosureOperator P` (equivalently: monotone, idempotent
($\gamma(\gamma(x)) = \gamma(x)$), and extensive ($x \le \gamma(x)$)). -/
@[expose]
def IsClosureOperator (γ : P → P) : Prop :=
  ∃ c : ClosureOperator P, (c : P → P) = γ

/-- Axiomatic characterization of `ResiduatedLattice.IsClosureOperator`. -/
@[simp, grind =]
lemma isClosureOperator_iff {γ : P → P} :
    IsClosureOperator γ ↔ Monotone γ ∧ (∀ x : P, γ (γ x) = γ x) ∧ (∀ x : P, x ≤ γ x) :=
  ⟨fun ⟨c, hc⟩ ↦ hc ▸ ⟨c.monotone, c.idempotent, c.le_closure⟩,
   fun ⟨hm, hidem, hle⟩ ↦
     ⟨{ toFun := γ, monotone' := hm, le_closure' := hle, idempotent' := hidem }, rfl⟩⟩

/-- A closure operator is monotone. -/
lemma IsClosureOperator.monotone {γ : P → P} (hγ : IsClosureOperator γ) : Monotone γ :=
  let ⟨c, hc⟩ := hγ; hc ▸ c.monotone

/-- A closure operator is idempotent: $\gamma(\gamma(x)) = \gamma(x)$. -/
lemma IsClosureOperator.idempotent {γ : P → P} (hγ : IsClosureOperator γ) (x : P) :
    γ (γ x) = γ x :=
  let ⟨c, hc⟩ := hγ; hc ▸ c.idempotent x

/-- A closure operator is extensive: $x \le \gamma(x)$. -/
lemma IsClosureOperator.le_apply {γ : P → P} (hγ : IsClosureOperator γ) (x : P) : x ≤ γ x :=
  let ⟨c, hc⟩ := hγ; hc ▸ c.le_closure x

/-- For a closure operator $\gamma$ and a $\gamma$-closed element $y$,
$\gamma(x) \le y \iff x \le y$. -/
lemma IsClosureOperator.apply_le_iff {γ : P → P} (hγ : IsClosureOperator γ) {x y : P}
    (hy : γ y = y) : γ x ≤ y ↔ x ≤ y := by
  rcases hγ with ⟨c, rfl⟩
  exact (c.isClosed_iff.mpr hy).closure_le_iff

/-- The identity map on any poset is a closure operator. -/
lemma isClosureOperator_id : IsClosureOperator (id : P → P) :=
  ⟨ClosureOperator.id P, rfl⟩

/-- Bundle a unary operation satisfying `IsClosureOperator` as a Mathlib `ClosureOperator`. -/
@[expose]
def IsClosureOperator.toClosureOperator {γ : P → P} (hγ : IsClosureOperator γ) :
    ClosureOperator P where
  toFun := γ
  monotone' := hγ.monotone
  le_closure' := hγ.le_apply
  idempotent' := hγ.idempotent
  IsClosed x := γ x = x
  isClosed_iff := Iff.rfl

/-- Pointwise evaluation of `IsClosureOperator.toClosureOperator`. -/
@[simp, grind =]
lemma IsClosureOperator.toClosureOperator_apply {γ : P → P} (hγ : IsClosureOperator γ) (x : P) :
    hγ.toClosureOperator x = γ x := rfl

/-- Closedness criterion for `IsClosureOperator.toClosureOperator`: `x` is closed iff
$\gamma(x) = x$. -/
@[simp, grind =]
lemma IsClosureOperator.toClosureOperator_isClosed_iff {γ : P → P} (hγ : IsClosureOperator γ)
    {x : P} : hγ.toClosureOperator.IsClosed x ↔ γ x = x := Iff.rfl

/-- Every Mathlib `ClosureOperator` on a poset satisfies `ResiduatedLattice.IsClosureOperator`. -/
lemma _root_.ClosureOperator.isClosureOperator (c : ClosureOperator P) : IsClosureOperator c :=
  ⟨c, rfl⟩

/-- A unary operation $\sigma : P \to P$ on a poset $P$ is an interior operator if it is monotone,
idempotent ($\sigma(\sigma(x)) = \sigma(x)$), and contractive ($\sigma(x) \le x$). -/
@[expose]
def IsInteriorOperator (σ : P → P) : Prop :=
  Monotone σ ∧ (∀ x : P, σ (σ x) = σ x) ∧ (∀ x : P, σ x ≤ x)

/-- Definitional unfolding of `ResiduatedLattice.IsInteriorOperator`. -/
@[simp, grind =]
lemma isInteriorOperator_iff {σ : P → P} :
    IsInteriorOperator σ ↔ Monotone σ ∧ (∀ x : P, σ (σ x) = σ x) ∧ (∀ x : P, σ x ≤ x) := Iff.rfl

/-- An interior operator is monotone. -/
lemma IsInteriorOperator.monotone {σ : P → P} (hσ : IsInteriorOperator σ) : Monotone σ := hσ.1

/-- An interior operator is idempotent: $\sigma(\sigma(x)) = \sigma(x)$. -/
lemma IsInteriorOperator.idempotent {σ : P → P} (hσ : IsInteriorOperator σ) (x : P) :
    σ (σ x) = σ x := hσ.2.1 x

/-- An interior operator is contractive: $\sigma(x) \le x$. -/
lemma IsInteriorOperator.le_self {σ : P → P} (hσ : IsInteriorOperator σ) (x : P) : σ x ≤ x :=
  hσ.2.2 x

/-- An element belongs to the range of an interior operator $\sigma$ iff it is fixed by $\sigma$. -/
lemma IsInteriorOperator.mem_range_iff {σ : P → P} (hσ : IsInteriorOperator σ) {x : P} :
    x ∈ Set.range σ ↔ σ x = x :=
  ⟨by rintro ⟨y, rfl⟩; exact hσ.idempotent y, fun hx ↦ ⟨x, hx⟩⟩

/-- For an interior operator $\sigma$ and a $\sigma$-fixed element $x$,
$x \le y \iff x \le \sigma(y)$. -/
lemma IsInteriorOperator.le_iff_le_apply {σ : P → P} (hσ : IsInteriorOperator σ) {x y : P}
    (hx : σ x = x) : x ≤ y ↔ x ≤ σ y :=
  ⟨fun h ↦ hx ▸ hσ.monotone h, fun h ↦ le_trans h (hσ.le_self y)⟩

/-- The identity map on any poset is an interior operator. -/
lemma isInteriorOperator_id : IsInteriorOperator (id : P → P) :=
  ⟨monotone_id, fun _ ↦ rfl, fun _ ↦ le_rfl⟩

end ResiduatedLattice

end ClosureAndInteriorOperators

section NucleiAndConuclei

namespace ResiduatedLattice

variable {A : Type*} [ResiduatedLattice A]

/-- A closure operator $\gamma : A \to A$ on a residuated lattice $A$ is a nucleus if
$\gamma(x) \cdot \gamma(y) \le \gamma(x \cdot y)$ for all $x, y \in A$. -/
@[expose]
def IsNucleus (γ : A → A) : Prop := IsClosureOperator γ ∧ ∀ x y : A, γ x * γ y ≤ γ (x * y)

/-- Definitional unfolding of `ResiduatedLattice.IsNucleus`. -/
@[simp, grind =]
lemma isNucleus_iff {γ : A → A} :
    IsNucleus γ ↔ IsClosureOperator γ ∧ ∀ x y : A, γ x * γ y ≤ γ (x * y) := Iff.rfl

/-- The identity map on any residuated lattice is a nucleus. -/
lemma isNucleus_id : IsNucleus (id : A → A) := ⟨isClosureOperator_id, fun _ _ ↦ le_rfl⟩

/-- Submultiplicativity of a nucleus: $\gamma(x) \cdot \gamma(y) \le \gamma(x \cdot y)$. -/
lemma IsNucleus.mul_le {γ : A → A} (hγ : IsNucleus γ) (x y : A) : γ x * γ y ≤ γ (x * y) := hγ.2 x y

/-- Nuclear multiplication identity: $\gamma(\gamma(x) \cdot \gamma(y)) = \gamma(x \cdot y)$. -/
theorem IsNucleus.mul_gamma_eq {γ : A → A} (hγ : IsNucleus γ) (x y : A) :
    γ (γ x * γ y) = γ (x * y) :=
  le_antisymm ((hγ.1.apply_le_iff (hγ.1.idempotent (x * y))).mpr (hγ.mul_le x y))
    (hγ.1.monotone (mul_le_mul (hγ.1.le_apply x) (hγ.1.le_apply y)))

/-- Left division into a $\gamma$-closed element is $\gamma$-closed: if $\gamma(z) = z$, then
$\gamma(x \backslash z) = x \backslash z$. -/
theorem IsNucleus.apply_ldiv_of_fixed {γ : A → A} (hγ : IsNucleus γ) (x : A) {z : A}
    (hz : γ z = z) : γ (ldiv x z) = ldiv x z := by
  have hbound : γ x * γ (ldiv x z) ≤ z :=
    (hγ.mul_le x (ldiv x z)).trans ((hγ.1.monotone (mul_ldiv_le x z)).trans hz.le)
  exact le_antisymm (le_ldiv_iff.mpr ((mul_le_mul_right (hγ.1.le_apply x) _).trans hbound))
    (hγ.1.le_apply _)

/-- Left division into a $\gamma$-closed element absorbs $\gamma$ on the left: if $\gamma(z) = z$,
then $\gamma(x) \backslash z = x \backslash z$. -/
theorem IsNucleus.ldiv_apply_left_of_fixed {γ : A → A} (hγ : IsNucleus γ) (x : A) {z : A}
    (hz : γ z = z) : ldiv (γ x) z = ldiv x z := by
  have hbound : γ x * γ (ldiv x z) ≤ z :=
    (hγ.mul_le x (ldiv x z)).trans ((hγ.1.monotone (mul_ldiv_le x z)).trans hz.le)
  exact le_antisymm (ldiv_anti_left (hγ.1.le_apply x) z)
    (le_ldiv_iff.mpr ((mul_le_mul_left (hγ.1.le_apply _) _).trans hbound))

/-- Right division into a $\gamma$-closed element is $\gamma$-closed: if $\gamma(z) = z$, then
$\gamma(z / y) = z / y$. -/
theorem IsNucleus.apply_rdiv_of_fixed {γ : A → A} (hγ : IsNucleus γ) (y : A) {z : A}
    (hz : γ z = z) : γ (rdiv z y) = rdiv z y := by
  have hbound : γ (rdiv z y) * γ y ≤ z :=
    (hγ.mul_le (rdiv z y) y).trans ((hγ.1.monotone (rdiv_mul_le y z)).trans hz.le)
  exact le_antisymm (le_rdiv_iff.mpr ((mul_le_mul_left (hγ.1.le_apply y) _).trans hbound))
    (hγ.1.le_apply _)

/-- Right division into a $\gamma$-closed element absorbs $\gamma$ on the right: if
$\gamma(z) = z$, then $z / \gamma(y) = z / y$. -/
theorem IsNucleus.rdiv_apply_right_of_fixed {γ : A → A} (hγ : IsNucleus γ) (y : A) {z : A}
    (hz : γ z = z) : rdiv z (γ y) = rdiv z y := by
  have hbound : γ (rdiv z y) * γ y ≤ z :=
    (hγ.mul_le (rdiv z y) y).trans ((hγ.1.monotone (rdiv_mul_le y z)).trans hz.le)
  exact le_antisymm (rdiv_anti_right z (hγ.1.le_apply y))
    (le_rdiv_iff.mpr ((mul_le_mul_right (hγ.1.le_apply _) _).trans hbound))

/-- An interior operator $\sigma : A \to A$ on a residuated lattice $A$ is a conucleus if
$\sigma(x) \cdot \sigma(y) \le \sigma(x \cdot y)$ for all $x, y \in A$ and $\sigma(1) = 1$. -/
@[expose]
def IsConucleus (σ : A → A) : Prop :=
  IsInteriorOperator σ ∧ (∀ x y : A, σ x * σ y ≤ σ (x * y)) ∧ σ 1 = 1

/-- Definitional unfolding of `ResiduatedLattice.IsConucleus`. -/
@[simp, grind =]
lemma isConucleus_iff {σ : A → A} :
    IsConucleus σ ↔ IsInteriorOperator σ ∧ (∀ x y : A, σ x * σ y ≤ σ (x * y)) ∧ σ 1 = 1 := Iff.rfl

/-- The identity map on any residuated lattice is a conucleus. -/
lemma isConucleus_id : IsConucleus (id : A → A) := ⟨isInteriorOperator_id, fun _ _ ↦ le_rfl, rfl⟩

/-- Every conucleus fixes the monoidal unit: $\sigma(1) = 1$. -/
lemma IsConucleus.map_one {σ : A → A} (hσ : IsConucleus σ) : σ 1 = 1 := hσ.2.2

/-- The product of two $\sigma$-fixed elements is fixed by a conucleus $\sigma$. -/
lemma IsConucleus.map_mul_of_fixed {σ : A → A} (hσ : IsConucleus σ) {x y : A}
    (hx : σ x = x) (hy : σ y = y) : σ (x * y) = x * y :=
  le_antisymm (hσ.1.le_self (x * y)) (by simpa [hx, hy] using hσ.2.1 x y)

/-- Characterization of conuclei in terms of their image: an operation $\sigma : A \to A$ on a
residuated lattice $A$ is a conucleus if and only if $\sigma$ is an interior operator whose image
$\mathrm{range}(\sigma)$ contains $1$ and is closed under multiplication. -/
theorem isConucleus_iff_isInteriorOperator_and_submonoid (σ : A → A) :
    IsConucleus σ ↔ IsInteriorOperator σ ∧ ((1 : A) ∈ Set.range σ ∧
      ∀ ⦃x y : A⦄, x ∈ Set.range σ → y ∈ Set.range σ → x * y ∈ Set.range σ) := by
  refine ⟨fun hσ ↦ ⟨hσ.1, ⟨⟨1, hσ.map_one⟩, fun x y hx hy ↦ ?_⟩⟩,
    fun ⟨hσ, h1, hmul⟩ ↦ ⟨hσ, fun x y ↦ ?_, hσ.mem_range_iff.mp h1⟩⟩
  · rw [hσ.1.mem_range_iff] at hx hy ⊢; exact hσ.map_mul_of_fixed hx hy
  · have hxy : σ x * σ y ∈ Set.range σ := hmul ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [hσ.mem_range_iff] at hxy; rw [← hxy]
    exact hσ.monotone (mul_le_mul (hσ.le_self x) (hσ.le_self y))

end ResiduatedLattice

end NucleiAndConuclei

section NucleusAndConucleusImages

namespace ResiduatedLattice

/-- The nuclear image $A_\gamma = \{x \in A \mid \gamma(x) = x\}$ of a unary map
$\gamma : A \to A$. -/
@[expose]
def NucleusImage {A : Type*} (γ : A → A) : Type _ := {x : A // γ x = x}

namespace NucleusImage

/-- Definitional expansion of `ResiduatedLattice.NucleusImage`. -/
lemma nucleusImage_def {A : Type*} (γ : A → A) : NucleusImage γ = {x : A // γ x = x} := rfl

/-- Two elements of `NucleusImage γ` are equal iff their underlying values in `A` coincide. -/
@[ext]
lemma ext {A : Type*} {γ : A → A} {x y : NucleusImage γ} (h : x.val = y.val) : x = y :=
    Subtype.ext h

variable {A : Type*} [ResiduatedLattice A] {γ : A → A}

/-- Residuated lattice structure on the nuclear image `NucleusImage` of a nucleus
$\gamma : A \to A$, with meets and divisions inherited from $A$, joins
$x \sqcup_\gamma y = \gamma(x \sqcup y)$, multiplication $x \cdot_\gamma y = \gamma(x \cdot y)$,
and unit $1_\gamma = \gamma(1)$. -/
@[instance_reducible, expose]
def instResiduatedLattice (hγ : IsNucleus γ) : ResiduatedLattice (NucleusImage γ) where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  sup x y := ⟨γ (x.val ⊔ y.val), hγ.1.idempotent (x.val ⊔ y.val)⟩
  le_sup_left x y := le_trans le_sup_left (hγ.1.le_apply (x.val ⊔ y.val))
  le_sup_right x y := le_trans le_sup_right (hγ.1.le_apply (x.val ⊔ y.val))
  sup_le _ _ z hxz hyz := (hγ.1.apply_le_iff z.property).mpr (sup_le hxz hyz)
  inf x y := ⟨x.val ⊓ y.val, le_antisymm (le_inf
    ((hγ.1.monotone (inf_le_left (a := x.val) (b := y.val))).trans x.property.le)
    ((hγ.1.monotone (inf_le_right (a := x.val) (b := y.val))).trans y.property.le))
    (hγ.1.le_apply (x.val ⊓ y.val))⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  mul x y := ⟨γ (x.val * y.val), hγ.1.idempotent (x.val * y.val)⟩
  one := ⟨γ 1, hγ.1.idempotent 1⟩
  mul_assoc x y z := Subtype.ext (by
    calc γ (γ (x.val * y.val) * z.val) = γ (γ (x.val * y.val) * γ z.val) := by rw [z.property]
      _ = γ (x.val * (y.val * z.val)) := by rw [hγ.mul_gamma_eq, mul_assoc]
      _ = γ (x.val * γ (y.val * z.val)) := by rw [← hγ.mul_gamma_eq x.val, x.property])
  one_mul x := Subtype.ext ((congrArg (fun t ↦ γ (γ 1 * t)) x.property.symm).trans
    ((hγ.mul_gamma_eq 1 x.val).trans ((congrArg γ (one_mul x.val)).trans x.property)))
  mul_one x := Subtype.ext ((congrArg (fun t ↦ γ (t * γ 1)) x.property.symm).trans
    ((hγ.mul_gamma_eq x.val 1).trans ((congrArg γ (mul_one x.val)).trans x.property)))
  ldiv x z := ⟨ldiv x.val z.val, hγ.apply_ldiv_of_fixed x.val z.property⟩
  rdiv z y := ⟨rdiv z.val y.val, hγ.apply_rdiv_of_fixed y.val z.property⟩
  mul_le_iff_le_rdiv x y z :=
    (hγ.1.apply_le_iff z.property).trans (ResiduatedLattice.mul_le_iff_le_rdiv x.val y.val z.val)
  mul_le_iff_le_ldiv x y z :=
    (hγ.1.apply_le_iff z.property).trans (ResiduatedLattice.mul_le_iff_le_ldiv x.val y.val z.val)

/-- The nuclear image of a commutative residuated lattice is commutative. -/
theorem isComm (hγ : IsNucleus γ) (hcomm : IsComm A) :
    @IsComm (NucleusImage γ) (instResiduatedLattice hγ).toResiduatedLatticeOps :=
  fun x y ↦ Subtype.ext (congrArg γ (hcomm x.val y.val))

/-- The nuclear image of an integral residuated lattice is integral. -/
theorem isIntegral (hγ : IsNucleus γ) (hint : IsIntegral A) :
    @IsIntegral (NucleusImage γ) (instResiduatedLattice hγ).toResiduatedLatticeOps :=
  fun x ↦ show x.val ≤ γ 1 from x.property ▸ hγ.1.monotone (hint x.val)

end NucleusImage

/-- The conuclear image $A_\sigma = \{x \in A \mid \sigma(x) = x\}$ of a unary map
$\sigma : A \to A$. -/
@[expose]
def ConucleusImage {A : Type*} (σ : A → A) : Type _ := {x : A // σ x = x}

namespace ConucleusImage

/-- Definitional expansion of `ResiduatedLattice.ConucleusImage`. -/
lemma conucleusImage_def {A : Type*} (σ : A → A) : ConucleusImage σ = {x : A // σ x = x} := rfl

/-- Two elements of `ConucleusImage σ` are equal iff their underlying values in `A` coincide. -/
@[ext]
lemma ext {A : Type*} {σ : A → A} {x y : ConucleusImage σ} (h : x.val = y.val) : x = y :=
    Subtype.ext h

variable {A : Type*} [ResiduatedLattice A] {σ : A → A}

/-- Residuated lattice structure on the conuclear image `ConucleusImage` of a conucleus
$\sigma : A \to A$, where joins, products, and $1$ agree with those of $A$, meets are
$x \sqcap_\sigma y = \sigma(x \sqcap y)$, and residuals are $x \backslash_\sigma z =
\sigma(x \backslash z)$ and $z /_\sigma y = \sigma(z / y)$. -/
@[instance_reducible, expose]
def instResiduatedLattice (hσ : IsConucleus σ) : ResiduatedLattice (ConucleusImage σ) where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  sup x y := ⟨x.val ⊔ y.val, le_antisymm (hσ.1.le_self (x.val ⊔ y.val)) (sup_le
    (x.property.symm.le.trans (hσ.1.monotone (le_sup_left (a := x.val) (b := y.val))))
    (y.property.symm.le.trans (hσ.1.monotone (le_sup_right (a := x.val) (b := y.val)))))⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨σ (x.val ⊓ y.val), hσ.1.idempotent (x.val ⊓ y.val)⟩
  inf_le_left x y := le_trans (hσ.1.le_self (x.val ⊓ y.val)) inf_le_left
  inf_le_right x y := le_trans (hσ.1.le_self (x.val ⊓ y.val)) inf_le_right
  le_inf x _ _ hxy hxz := (hσ.1.le_iff_le_apply x.property).mp (le_inf hxy hxz)
  mul x y := ⟨x.val * y.val, hσ.map_mul_of_fixed x.property y.property⟩
  one := ⟨1, hσ.map_one⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  one_mul x := Subtype.ext (one_mul x.val)
  mul_one x := Subtype.ext (mul_one x.val)
  ldiv x z := ⟨σ (ldiv x.val z.val), hσ.1.idempotent (ldiv x.val z.val)⟩
  rdiv z y := ⟨σ (rdiv z.val y.val), hσ.1.idempotent (rdiv z.val y.val)⟩
  mul_le_iff_le_rdiv x y z :=
    (ResiduatedLattice.mul_le_iff_le_rdiv x.val y.val z.val).trans (hσ.1.le_iff_le_apply x.property)
  mul_le_iff_le_ldiv x y z :=
    (ResiduatedLattice.mul_le_iff_le_ldiv x.val y.val z.val).trans (hσ.1.le_iff_le_apply y.property)

/-- The conuclear image of an integral residuated lattice is integral. -/
theorem isIntegral (hσ : IsConucleus σ) (hint : IsIntegral A) :
    @IsIntegral (ConucleusImage σ) (instResiduatedLattice hσ).toResiduatedLatticeOps :=
  fun x ↦ hint x.val

/-- The conuclear image of a commutative residuated lattice is commutative. -/
theorem isComm (hσ : IsConucleus σ) (hcomm : IsComm A) :
    @IsComm (ConucleusImage σ) (instResiduatedLattice hσ).toResiduatedLatticeOps :=
  fun x y ↦ Subtype.ext (hcomm x.val y.val)

/-- The conuclear image of a cancellative residuated lattice is cancellative. -/
theorem isCancellative (hσ : IsConucleus σ) (hcanc : IsCancellative A) :
    @IsCancellative (ConucleusImage σ) (instResiduatedLattice hσ).toResiduatedLatticeOps :=
  fun _ _ _ ↦
    ⟨fun h ↦ Subtype.ext (hcanc.mul_left_cancel (congrArg Subtype.val h)),
     fun h ↦ Subtype.ext (hcanc.mul_right_cancel (congrArg Subtype.val h))⟩

end ConucleusImage

end ResiduatedLattice

end NucleusAndConucleusImages

section ResiduatedNucleusWitnesses

namespace ResiduatedLattice

/-- Non-tautology witness: $x \mapsto x + 1$ on $\mathbb{Z}$ fails `IsClosureOperator`. -/
lemma not_isClosureOperator_add_one_int : ¬ IsClosureOperator (fun x : ℤ ↦ x + 1) :=
  fun h ↦ absurd (h.idempotent 0) (by decide)

/-- Non-tautology witness: $x \mapsto x - 1$ on $\mathbb{Z}$ fails `IsInteriorOperator`. -/
lemma not_isInteriorOperator_sub_one_int : ¬ IsInteriorOperator (fun x : ℤ ↦ x - 1) :=
  fun h ↦ absurd (h.idempotent 0) (by decide)

/-- Non-identity nucleus $x \mapsto x \sqcup (-1)$ on `NonposIntRL`. -/
@[expose]
def maxNegOneNonposIntRL (x : NonposIntRL) : NonposIntRL :=
  x ⊔ (⟨-1, by decide⟩ : NonposIntRL)

/-- Pointwise evaluation of `maxNegOneNonposIntRL`. -/
@[simp, grind =]
lemma maxNegOneNonposIntRL_apply (x : NonposIntRL) :
    maxNegOneNonposIntRL x = x ⊔ (⟨-1, by decide⟩ : NonposIntRL) := rfl

/-- `maxNegOneNonposIntRL` is a nucleus on `NonposIntRL`. -/
lemma isNucleus_maxNegOneNonposIntRL : IsNucleus maxNegOneNonposIntRL :=
  ⟨isClosureOperator_iff.mpr ⟨fun _ _ h ↦ sup_le_sup_right h _,
    fun x ↦ (sup_assoc x _ _).trans (congrArg (x ⊔ ·) (sup_idem _)),
    fun _ ↦ le_sup_left⟩,
   fun x y ↦ by
     have hx := x.property; have hy := y.property
     change max x.val (-1) + max y.val (-1) ≤ max (x.val + y.val) (-1); omega⟩

/-- Non-tautology witness: the constant map $x \mapsto 1$ on `IntRL` is not a nucleus. -/
lemma not_isNucleus_const_zero_intRL : ¬ IsNucleus (fun _ : IntRL ↦ (1 : IntRL)) :=
  fun h ↦ absurd (IntRL.mk_le_mk.mp (h.1.le_apply ⟨1⟩)) (by decide)

/-- Non-identity conucleus $x \mapsto x \sqcap 1$ (truncation above at $0$) on `IntRL`. -/
@[expose]
def minOneIntRL (x : IntRL) : IntRL := x ⊓ 1

/-- Pointwise evaluation of `minOneIntRL`. -/
@[simp, grind =]
lemma minOneIntRL_apply (x : IntRL) : minOneIntRL x = x ⊓ 1 := rfl

/-- `minOneIntRL` is a conucleus on `IntRL`. -/
lemma isConucleus_minOneIntRL : IsConucleus minOneIntRL :=
  ⟨⟨fun _ _ h ↦ inf_le_inf_right 1 h,
    fun x ↦ IntRL.ext (by simp only [minOneIntRL_apply, IntRL.val_inf]; omega),
    fun _ ↦ inf_le_left⟩,
   fun x y ↦ by change min x.val 0 + min y.val 0 ≤ min (x.val + y.val) 0; omega,
   by simp only [minOneIntRL_apply, inf_idem]⟩

/-- Non-tautology witness: the constant map $x \mapsto \langle 1 \rangle$ on `IntRL` is not a
conucleus. -/
lemma not_isConucleus_const_one_intRL : ¬ IsConucleus (fun _ : IntRL ↦ (⟨1⟩ : IntRL)) :=
  fun h ↦ absurd (congrArg IntRL.val h.map_one) (by decide)

namespace NucleusImage

/-- `NucleusImage maxNegOneNonposIntRL` is nontrivial, witnessed by $0 \ne -1$. -/
scoped instance instNontrivialMaxNegOneNonposIntRL :
    Nontrivial (NucleusImage maxNegOneNonposIntRL) :=
  ⟨⟨⟨0, le_rfl⟩, Subtype.ext (by decide)⟩, ⟨⟨-1, by decide⟩, Subtype.ext (by decide)⟩,
   fun h ↦ absurd (congrArg (fun u ↦ u.val.val) h) (by decide)⟩

end NucleusImage

namespace ConucleusImage

/-- `ConucleusImage minOneIntRL` is nontrivial, witnessed by $0 \ne -1$. -/
scoped instance instNontrivialMinOneIntRL :
    Nontrivial (ConucleusImage minOneIntRL) :=
  ⟨⟨⟨0⟩, IntRL.ext (by decide)⟩, ⟨⟨-1⟩, IntRL.ext (by decide)⟩,
   fun h ↦ absurd (congrArg (fun u ↦ u.val.val) h) (by decide)⟩

end ConucleusImage

end ResiduatedLattice

end ResiduatedNucleusWitnesses
