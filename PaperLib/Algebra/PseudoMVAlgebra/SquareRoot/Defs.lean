module

public import PaperLib.Algebra.PseudoMVAlgebra.Basic

/-!
# Weak Square Roots, Square Roots, and Strict Square Roots on Pseudo MV-Algebras

This module defines weak square roots (`PseudoMVAlgebra.IsWeakSquareRoot`), square roots
(`PseudoMVAlgebra.IsSquareRoot`), strict square roots (`PseudoMVAlgebra.IsStrictSquareRoot`),
their algebra-level existence predicates (`PseudoMVAlgebra.HasWeakSquareRoot`,
`PseudoMVAlgebra.HasSquareRoot`, `PseudoMVAlgebra.HasStrictSquareRoot`), and bundled square root
operators (`PseudoMVAlgebra.SquareRoot`) on Georgescu–Iorgulescu pseudo MV-algebras
(`PseudoMVAlgebra`), and establishes uniqueness, order-embedding properties, variational formulas,
basic equational inequalities, equivalence of weak and full square roots on commutative pseudo
MV-algebras, and additive-opposite duality.

## Main declarations

- `PseudoMVAlgebra.IsWeakSquareRoot`, `PseudoMVAlgebra.HasWeakSquareRoot`,
  `PseudoMVAlgebra.HasWeakSquareRoot.weakSquareRoot`: weak square root predicate (axioms Sq1 and
  Sq2), existence predicate, and canonical extracted map.
- `PseudoMVAlgebra.IsSquareRoot`, `PseudoMVAlgebra.HasSquareRoot`,
  `PseudoMVAlgebra.IsStrictSquareRoot`, `PseudoMVAlgebra.HasStrictSquareRoot`: square root
  predicate (axioms Sq1–Sq3), strict square root predicate ($r(0) = r(0)^-$), and existence
  predicates.
- `PseudoMVAlgebra.SquareRoot`, `PseudoMVAlgebra.HasSquareRoot.squareRoot`: bundled square root
  operator with `FunLike`, `@[ext]`, and `Subsingleton` uniqueness.
- `PseudoMVAlgebra.IsWeakSquareRoot.eq_of_isWeakSquareRoot`,
  `PseudoMVAlgebra.IsWeakSquareRoot.toOrderEmbedding`,
  `PseudoMVAlgebra.IsWeakSquareRoot.pNegL_apply_zero_eq_pNegR`,
  `PseudoMVAlgebra.IsWeakSquareRoot.apply_inf`,
  `PseudoMVAlgebra.IsWeakSquareRoot.isGreatest_inf_pImpL`,
  `PseudoMVAlgebra.IsWeakSquareRoot.isGreatest_inf_pImpR`: uniqueness, strict order-reflection,
  negation symmetry $r(0)^- = r(0)^\sim$, meet preservation, variational maximum formulas, and
  foundational weak square root properties.
- `PseudoMVAlgebra.isWeakSquareRoot_iff_isSquareRoot_of_add_comm`,
  `MVAlgebra.isWeakSquareRoot_iff_isSquareRoot`, `AddOpposite.isSquareRoot_iff`: coincidence of
  weak and full square roots on commutative pseudo MV-algebras and MV-algebras, together with
  additive-opposite duality.

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots I. Strict Square Roots*, arXiv:2306.04623 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section SquareRootPredicates

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- A map `r : M → M` on a pseudo MV-algebra `M` is a *weak square root* if it satisfies
(Sq1) $r(x) \odot r(x) = x$ for all $x \in M$ and (Sq2) $y \odot y \le x \implies y \le r(x)$ for
all $x, y \in M$. -/
def IsWeakSquareRoot (r : M → M) : Prop :=
  (∀ x : M, pMul (r x) (r x) = x) ∧ ∀ ⦃x y : M⦄, pMul y y ≤ x → y ≤ r x

/-- Unfolding characterization of `IsWeakSquareRoot`. -/
@[simp, grind =]
lemma isWeakSquareRoot_iff (r : M → M) :
    IsWeakSquareRoot r ↔
      (∀ x : M, pMul (r x) (r x) = x) ∧ ∀ ⦃x y : M⦄, pMul y y ≤ x → y ≤ r x :=
  Iff.rfl

/-- Multiplicative square law (Sq1) for a weak square root: `pMul (r x) (r x) = x`. -/
lemma IsWeakSquareRoot.pMul_self {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    pMul (r x) (r x) = x :=
  hr.1 x

/-- Power-two form of (Sq1) for a weak square root: `pPow (r x) 2 = x`. -/
lemma IsWeakSquareRoot.pPow_two {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    pPow (r x) 2 = x :=
  (PseudoMVAlgebra.pPow_two (r x)).trans (hr.pMul_self x)

/-- Greatest-subroot property (Sq2) for a weak square root: `pMul y y ≤ x → y ≤ r x`. -/
lemma IsWeakSquareRoot.le_of_pMul_self_le {r : M → M} (hr : IsWeakSquareRoot r) {x y : M}
    (h : pMul y y ≤ x) : y ≤ r x :=
  hr.2 h

/-- Power-two form of (Sq2) for a weak square root: `pPow y 2 ≤ x → y ≤ r x`. -/
lemma IsWeakSquareRoot.le_of_pPow_two_le {r : M → M} (hr : IsWeakSquareRoot r) {x y : M}
    (h : pPow y 2 ≤ x) : y ≤ r x :=
  hr.2 ((PseudoMVAlgebra.pPow_two y).symm.trans_le h)

/-- Uniqueness of weak square roots: any two weak square roots on a pseudo MV-algebra `M` are
equal. -/
theorem IsWeakSquareRoot.eq_of_isWeakSquareRoot {r₁ r₂ : M → M} (h₁ : IsWeakSquareRoot r₁)
    (h₂ : IsWeakSquareRoot r₂) : r₁ = r₂ := by
  ext x
  exact le_antisymm (h₂.le_of_pMul_self_le (h₁.pMul_self x).le)
    (h₁.le_of_pMul_self_le (h₂.pMul_self x).le)

variable (M) in
/-- A pseudo MV-algebra `M` *has weak square roots* if there exists a weak square root
`r : M → M`. -/
def HasWeakSquareRoot : Prop :=
  ∃ r : M → M, IsWeakSquareRoot r

/-- Unfolding characterization of `HasWeakSquareRoot`. -/
@[simp, grind =]
lemma hasWeakSquareRoot_iff :
    HasWeakSquareRoot M ↔ ∃ r : M → M, IsWeakSquareRoot r :=
  Iff.rfl

/-- Canonical weak square root map `M → M` extracted from `h : HasWeakSquareRoot M`, uniquely
determined since any two weak square roots on `M` are equal. -/
noncomputable def HasWeakSquareRoot.weakSquareRoot (h : HasWeakSquareRoot M) : M → M :=
  h.choose

/-- Definitional equality for `HasWeakSquareRoot.weakSquareRoot`. -/
lemma HasWeakSquareRoot.weakSquareRoot_def (h : HasWeakSquareRoot M) :
    h.weakSquareRoot = h.choose :=
  rfl

/-- The extracted map `h.weakSquareRoot` satisfies `IsWeakSquareRoot`. -/
lemma HasWeakSquareRoot.isWeakSquareRoot_weakSquareRoot (h : HasWeakSquareRoot M) :
    IsWeakSquareRoot h.weakSquareRoot :=
  h.choose_spec

/-- Any weak square root `r` on `M` equals `h.weakSquareRoot`. -/
lemma HasWeakSquareRoot.weakSquareRoot_eq_of_isWeakSquareRoot (h : HasWeakSquareRoot M)
    {r : M → M} (hr : IsWeakSquareRoot r) : h.weakSquareRoot = r :=
  h.isWeakSquareRoot_weakSquareRoot.eq_of_isWeakSquareRoot hr

/-- A map `r : M → M` on a pseudo MV-algebra `M` is a *square root* if it is a weak square root
satisfying (Sq3): $r(x^-) = r(x) \to r(0)$ and $r(x^\sim) = r(x) \rightsquigarrow r(0)$ for all
$x \in M$. -/
def IsSquareRoot (r : M → M) : Prop :=
  IsWeakSquareRoot r ∧
    ∀ x : M, r (pNegL x) = pImpL (r x) (r 0) ∧ r (pNegR x) = pImpR (r x) (r 0)

/-- Unfolding characterization of `IsSquareRoot`. -/
@[simp, grind =]
lemma isSquareRoot_iff (r : M → M) :
    IsSquareRoot r ↔
      IsWeakSquareRoot r ∧
        ∀ x : M, r (pNegL x) = pImpL (r x) (r 0) ∧ r (pNegR x) = pImpR (r x) (r 0) :=
  Iff.rfl

/-- Every square root is a weak square root. -/
lemma IsSquareRoot.isWeakSquareRoot {r : M → M} (hr : IsSquareRoot r) : IsWeakSquareRoot r :=
  hr.1

/-- Multiplicative square law (Sq1) for a square root: `pMul (r x) (r x) = x`. -/
lemma IsSquareRoot.pMul_self {r : M → M} (hr : IsSquareRoot r) (x : M) :
    pMul (r x) (r x) = x :=
  hr.1.pMul_self x

/-- Power-two form of (Sq1) for a square root: `pPow (r x) 2 = x`. -/
lemma IsSquareRoot.pPow_two {r : M → M} (hr : IsSquareRoot r) (x : M) :
    pPow (r x) 2 = x :=
  hr.1.pPow_two x

/-- Greatest-subroot property (Sq2) for a square root: `pMul y y ≤ x → y ≤ r x`. -/
lemma IsSquareRoot.le_of_pMul_self_le {r : M → M} (hr : IsSquareRoot r) {x y : M}
    (h : pMul y y ≤ x) : y ≤ r x :=
  hr.1.le_of_pMul_self_le h

/-- Left negation law (Sq3) for a square root: `r (pNegL x) = pImpL (r x) (r 0)`. -/
lemma IsSquareRoot.apply_pNegL {r : M → M} (hr : IsSquareRoot r) (x : M) :
    r (pNegL x) = pImpL (r x) (r 0) :=
  (hr.2 x).1

/-- Right negation law (Sq3) for a square root: `r (pNegR x) = pImpR (r x) (r 0)`. -/
lemma IsSquareRoot.apply_pNegR {r : M → M} (hr : IsSquareRoot r) (x : M) :
    r (pNegR x) = pImpR (r x) (r 0) :=
  (hr.2 x).2

/-- Uniqueness of square roots: any two square roots on a pseudo MV-algebra `M` are equal. -/
theorem IsSquareRoot.eq_of_isSquareRoot {r₁ r₂ : M → M} (h₁ : IsSquareRoot r₁)
    (h₂ : IsSquareRoot r₂) : r₁ = r₂ :=
  h₁.isWeakSquareRoot.eq_of_isWeakSquareRoot h₂.isWeakSquareRoot

variable (M) in
/-- A pseudo MV-algebra `M` *has square roots* if there exists a square root `r : M → M`. -/
def HasSquareRoot : Prop :=
  ∃ r : M → M, IsSquareRoot r

/-- Unfolding characterization of `HasSquareRoot`. -/
@[simp, grind =]
lemma hasSquareRoot_iff :
    HasSquareRoot M ↔ ∃ r : M → M, IsSquareRoot r :=
  Iff.rfl

/-- Every pseudo MV-algebra admitting a square root admits a weak square root. -/
lemma HasSquareRoot.hasWeakSquareRoot (h : HasSquareRoot M) : HasWeakSquareRoot M :=
  let ⟨r, hr⟩ := h
  ⟨r, hr.isWeakSquareRoot⟩

/-- A square root `r : M → M` on a pseudo MV-algebra `M` is *strict* if $r(0) = r(0)^-$. -/
def IsStrictSquareRoot (r : M → M) : Prop :=
  IsSquareRoot r ∧ r 0 = pNegL (r 0)

/-- Unfolding characterization of `IsStrictSquareRoot`. -/
@[simp, grind =]
lemma isStrictSquareRoot_iff (r : M → M) :
    IsStrictSquareRoot r ↔ IsSquareRoot r ∧ r 0 = pNegL (r 0) :=
  Iff.rfl

/-- Every strict square root is a square root. -/
lemma IsStrictSquareRoot.isSquareRoot {r : M → M} (hr : IsStrictSquareRoot r) :
    IsSquareRoot r :=
  hr.1

/-- Every strict square root is a weak square root. -/
lemma IsStrictSquareRoot.isWeakSquareRoot {r : M → M} (hr : IsStrictSquareRoot r) :
    IsWeakSquareRoot r :=
  hr.1.isWeakSquareRoot

/-- Strictness equation `r 0 = pNegL (r 0)` for a strict square root. -/
lemma IsStrictSquareRoot.apply_zero_eq_pNegL {r : M → M} (hr : IsStrictSquareRoot r) :
    r 0 = pNegL (r 0) :=
  hr.2

variable (M) in
/-- A pseudo MV-algebra `M` *has a strict square root* if there exists a strict square root
`r : M → M`. -/
def HasStrictSquareRoot : Prop :=
  ∃ r : M → M, IsStrictSquareRoot r

/-- Unfolding characterization of `HasStrictSquareRoot`. -/
@[simp, grind =]
lemma hasStrictSquareRoot_iff :
    HasStrictSquareRoot M ↔ ∃ r : M → M, IsStrictSquareRoot r :=
  Iff.rfl

/-- Every pseudo MV-algebra admitting a strict square root admits a square root. -/
lemma HasStrictSquareRoot.hasSquareRoot (h : HasStrictSquareRoot M) : HasSquareRoot M :=
  let ⟨r, hr⟩ := h
  ⟨r, hr.isSquareRoot⟩

end PseudoMVAlgebra

end SquareRootPredicates

section BundledSquareRoot

namespace PseudoMVAlgebra

/-- Bundled square root operator on a pseudo MV-algebra `M`, packaging `toFun : M → M` together
with the square root axioms (Sq1)–(Sq3). -/
structure SquareRoot (M : Type*) [PseudoMVAlgebra M] where
  /-- Underlying unary square root operation on `M`. -/
  toFun : M → M
  /-- Multiplicative square law (Sq1): $r(x) \odot r(x) = x$. -/
  pMul_self' : ∀ x : M, pMul (toFun x) (toFun x) = x
  /-- Greatest-subroot universal property (Sq2): $y \odot y \le x \implies y \le r(x)$. -/
  le_of_pMul_self_le' : ∀ {x y : M}, pMul y y ≤ x → y ≤ toFun x
  /-- Left negation law (Sq3): $r(x^-) = r(x) \to r(0)$. -/
  map_pNegL' : ∀ x : M, toFun (pNegL x) = pImpL (toFun x) (toFun 0)
  /-- Right negation law (Sq3): $r(x^\sim) = r(x) \rightsquigarrow r(0)$. -/
  map_pNegR' : ∀ x : M, toFun (pNegR x) = pImpR (toFun x) (toFun 0)

namespace SquareRoot

variable {M : Type*} [PseudoMVAlgebra M]

/- `SquareRoot M` is a fresh bundled operator structure, so registering `FunLike` and
`Subsingleton` globally is diamond-free. -/
/-- `FunLike` instance for `SquareRoot M`. -/
instance instFunLike : FunLike (SquareRoot M) M M where
  coe s := s.toFun
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr

/-- Extensionality for bundled `SquareRoot M` operators. -/
@[ext]
lemma ext {s₁ s₂ : SquareRoot M} (h : ∀ x : M, s₁ x = s₂ x) : s₁ = s₂ :=
  DFunLike.ext s₁ s₂ h

/-- Evaluation of a constructed `SquareRoot.mk` operator agrees with its underlying function `f`. -/
@[simp, grind =]
lemma mk_apply (f : M → M) (h1 : ∀ x : M, pMul (f x) (f x) = x)
    (h2 : ∀ {x y : M}, pMul y y ≤ x → y ≤ f x)
    (hL : ∀ x : M, f (pNegL x) = pImpL (f x) (f 0))
    (hR : ∀ x : M, f (pNegR x) = pImpR (f x) (f 0)) (x : M) :
    (mk f h1 h2 hL hR) x = f x :=
  rfl

/-- Every bundled `s : SquareRoot M` satisfies `IsSquareRoot s`. -/
theorem isSquareRoot (s : SquareRoot M) : IsSquareRoot s :=
  ⟨⟨s.pMul_self', fun {_ _} h ↦ s.le_of_pMul_self_le' h⟩, fun x ↦ ⟨s.map_pNegL' x, s.map_pNegR' x⟩⟩

/-- Every bundled `s : SquareRoot M` satisfies `IsWeakSquareRoot s`. -/
theorem isWeakSquareRoot (s : SquareRoot M) : IsWeakSquareRoot s :=
  s.isSquareRoot.isWeakSquareRoot

/-- At most one square root operator exists on any pseudo MV-algebra `M`. -/
instance instSubsingleton : Subsingleton (SquareRoot M) where
  allEq s₁ s₂ := DFunLike.coe_injective (s₁.isSquareRoot.eq_of_isSquareRoot s₂.isSquareRoot)

end SquareRoot

end PseudoMVAlgebra

end BundledSquareRoot

section BundledSquareRootBridges

namespace PseudoMVAlgebra

variable {M : Type*} [PseudoMVAlgebra M]

/-- Package an unbundled map `r : M → M` satisfying `IsSquareRoot r` as a bundled `SquareRoot M`. -/
def IsSquareRoot.toSquareRoot {r : M → M} (hr : IsSquareRoot r) : SquareRoot M where
  toFun := r
  pMul_self' := hr.pMul_self
  le_of_pMul_self_le' := hr.le_of_pMul_self_le
  map_pNegL' := hr.apply_pNegL
  map_pNegR' := hr.apply_pNegR

/-- Evaluation of `hr.toSquareRoot` agrees with `r`. -/
@[simp, grind =]
lemma IsSquareRoot.toSquareRoot_apply {r : M → M} (hr : IsSquareRoot r) (x : M) :
    hr.toSquareRoot x = r x :=
  rfl

/-- Underlying function of `hr.toSquareRoot` is `r`. -/
lemma IsSquareRoot.toSquareRoot_def {r : M → M} (hr : IsSquareRoot r) :
    ⇑hr.toSquareRoot = r :=
  rfl

/-- `SquareRoot M` is nonempty if and only if `HasSquareRoot M` holds. -/
theorem nonempty_squareRoot_iff : Nonempty (SquareRoot M) ↔ HasSquareRoot M :=
  ⟨fun ⟨s⟩ ↦ ⟨s, s.isSquareRoot⟩, fun ⟨_, hr⟩ ↦ ⟨hr.toSquareRoot⟩⟩

/-- Canonical bundled `SquareRoot M` extracted from `h : HasSquareRoot M`, uniquely determined since
at most one square root operator exists on `M`. -/
noncomputable def HasSquareRoot.squareRoot (h : HasSquareRoot M) : SquareRoot M :=
  h.choose_spec.toSquareRoot

/-- Definitional equality for `HasSquareRoot.squareRoot`. -/
lemma HasSquareRoot.squareRoot_def (h : HasSquareRoot M) :
    h.squareRoot = h.choose_spec.toSquareRoot :=
  rfl

/-- The extracted bundled operator `h.squareRoot` satisfies `IsSquareRoot`. -/
lemma HasSquareRoot.isSquareRoot_squareRoot (h : HasSquareRoot M) :
    IsSquareRoot h.squareRoot :=
  h.squareRoot.isSquareRoot

/-- Any square root `r` bundles to the canonical operator `h.squareRoot`. -/
lemma HasSquareRoot.squareRoot_eq_toSquareRoot (h : HasSquareRoot M) {r : M → M}
    (hr : IsSquareRoot r) : h.squareRoot = hr.toSquareRoot :=
  Subsingleton.elim _ _

/-- Underlying function of `h.squareRoot` coincides with `h.hasWeakSquareRoot.weakSquareRoot`. -/
@[simp, grind =]
lemma HasSquareRoot.coe_squareRoot_eq_weakSquareRoot (h : HasSquareRoot M) :
    (h.squareRoot : M → M) = h.hasWeakSquareRoot.weakSquareRoot :=
  (h.hasWeakSquareRoot.weakSquareRoot_eq_of_isWeakSquareRoot h.squareRoot.isWeakSquareRoot).symm

end PseudoMVAlgebra

end BundledSquareRootBridges

section WeakSquareRootProperties

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- Galois-like characterization of `y ≤ r x` for any weak square root `r`: `y ≤ r x` holds if
and only if `pMul y y ≤ x`. -/
theorem IsWeakSquareRoot.le_apply_iff {r : M → M} (hr : IsWeakSquareRoot r) (x y : M) :
    y ≤ r x ↔ pMul y y ≤ x :=
  ⟨fun h ↦ (pMul_mono h h).trans_eq (hr.pMul_self x), hr.le_of_pMul_self_le⟩

/-- Monotonicity of any weak square root (`x ≤ y → r x ≤ r y`). -/
theorem IsWeakSquareRoot.monotone {r : M → M} (hr : IsWeakSquareRoot r) : Monotone r :=
  fun x _ hxy ↦ hr.le_of_pMul_self_le ((hr.pMul_self x).le.trans hxy)

/-- Strict order-reflection of any weak square root: `r x ≤ r y ↔ x ≤ y`. -/
theorem IsWeakSquareRoot.le_iff_le {r : M → M} (hr : IsWeakSquareRoot r) {x y : M} :
    r x ≤ r y ↔ x ≤ y :=
  ⟨fun h ↦ (hr.pMul_self x).symm.trans_le ((pMul_mono h h).trans_eq (hr.pMul_self y)),
    fun h ↦ hr.monotone h⟩

/-- Every weak square root is injective. -/
theorem IsWeakSquareRoot.injective {r : M → M} (hr : IsWeakSquareRoot r) :
    Function.Injective r :=
  fun _ _ h ↦ le_antisymm (hr.le_iff_le.mp h.le) (hr.le_iff_le.mp h.ge)

/-- Injectivity equivalence `r x = r y ↔ x = y` for any weak square root `r`. -/
lemma IsWeakSquareRoot.apply_eq_iff {r : M → M} (hr : IsWeakSquareRoot r) {x y : M} :
    r x = r y ↔ x = y :=
  hr.injective.eq_iff

/-- Canonical `OrderEmbedding` bundled from a weak square root `r : M → M`. -/
def IsWeakSquareRoot.toOrderEmbedding {r : M → M} (hr : IsWeakSquareRoot r) : M ↪o M where
  toFun := r
  inj' := hr.injective
  map_rel_iff' := hr.le_iff_le

/-- Evaluation of `hr.toOrderEmbedding` agrees with `r`. -/
@[simp, grind =]
lemma IsWeakSquareRoot.toOrderEmbedding_apply {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    hr.toOrderEmbedding x = r x :=
  rfl

/-- Underlying function of `hr.toOrderEmbedding` is `r`. -/
lemma IsWeakSquareRoot.toOrderEmbedding_def {r : M → M} (hr : IsWeakSquareRoot r) :
    ⇑hr.toOrderEmbedding = r :=
  rfl

/-- Inflationarity of any weak square root: `x ≤ r x` for all `x : M`. -/
theorem IsWeakSquareRoot.le_apply {r : M → M} (hr : IsWeakSquareRoot r) (x : M) : x ≤ r x :=
  hr.le_of_pMul_self_le (pMul_le_left x x)

/-- Lower bound `r 0 ≤ r x` for any weak square root `r`. -/
theorem IsWeakSquareRoot.apply_zero_le {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    r 0 ≤ r x :=
  hr.monotone (zero_le x)

/-- Combined lower bound `x ⊔ r 0 ≤ r x` for any weak square root `r`. -/
theorem IsWeakSquareRoot.sup_apply_zero_le {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    x ⊔ r 0 ≤ r x :=
  sup_le (hr.le_apply x) (hr.apply_zero_le x)

/-- Every weak square root fixes the top element: `r 1 = 1`. -/
theorem IsWeakSquareRoot.apply_one {r : M → M} (hr : IsWeakSquareRoot r) : r 1 = 1 :=
  le_antisymm (le_one (r 1)) (hr.le_apply 1)

/-- Upper bound `r(x) ⊙ r(0) ≤ x` for any weak square root `r`. -/
theorem IsWeakSquareRoot.pMul_apply_zero_le {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    pMul (r x) (r 0) ≤ x :=
  (pMul_mono le_rfl (hr.apply_zero_le x)).trans_eq (hr.pMul_self x)

/-- Upper bound `r(0) ⊙ r(x) ≤ x` for any weak square root `r`. -/
theorem IsWeakSquareRoot.apply_zero_pMul_le {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    pMul (r 0) (r x) ≤ x :=
  (pMul_mono (hr.apply_zero_le x) le_rfl).trans_eq (hr.pMul_self x)

/-- Upper bound `(r(x) ⊙ r(0)) ⊔ (r(0) ⊙ r(x)) ≤ x` for any weak square root `r`. -/
theorem IsWeakSquareRoot.pMul_apply_zero_sup_le {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    pMul (r x) (r 0) ⊔ pMul (r 0) (r x) ≤ x :=
  sup_le (hr.pMul_apply_zero_le x) (hr.apply_zero_pMul_le x)

/-- Every element `x` commutes under `pMul` with its weak square root `r x`:
$r(x) \odot x = x \odot r(x)$. -/
theorem IsWeakSquareRoot.pMul_self_comm {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    pMul (r x) x = pMul x (r x) :=
  calc
    pMul (r x) x = pMul (r x) (pMul (r x) (r x)) := congr_arg (pMul (r x)) (hr.pMul_self x).symm
    _ = pMul (pMul (r x) (r x)) (r x) := (pMul_assoc (r x) (r x) (r x)).symm
    _ = pMul x (r x) := congr_arg (pMul · (r x)) (hr.pMul_self x)

/-- Zero-square characterization: `y ≤ r 0 ↔ pMul y y = 0`. -/
theorem IsWeakSquareRoot.le_apply_zero_iff {r : M → M} (hr : IsWeakSquareRoot r) (y : M) :
    y ≤ r 0 ↔ pMul y y = 0 := by
  rw [hr.le_apply_iff, le_zero_iff]

/-- For any weak square root `r`, `r(0) ⊙ r(0) = 0`. -/
theorem IsWeakSquareRoot.pMul_apply_zero_self {r : M → M} (hr : IsWeakSquareRoot r) :
    pMul (r 0) (r 0) = 0 :=
  hr.pMul_self 0

/-- Every weak square root `r` satisfies $r(0) \le r(0)^-$. -/
theorem IsWeakSquareRoot.apply_zero_le_pNegL {r : M → M} (hr : IsWeakSquareRoot r) :
    r 0 ≤ pNegL (r 0) :=
  (pMul_eq_zero_iff_le_pNegL (r 0) (r 0)).mp hr.pMul_apply_zero_self

/-- Every weak square root `r` satisfies $r(0) \le r(0)^\sim$. -/
theorem IsWeakSquareRoot.apply_zero_le_pNegR {r : M → M} (hr : IsWeakSquareRoot r) :
    r 0 ≤ pNegR (r 0) :=
  (pMul_eq_zero_iff_le_pNegR (r 0) (r 0)).mp hr.pMul_apply_zero_self

/-- Left and right negations coincide at `r 0` for every weak square root `r`:
$r(0)^- = r(0)^\sim$. -/
theorem IsWeakSquareRoot.pNegL_apply_zero_eq_pNegR {r : M → M} (hr : IsWeakSquareRoot r) :
    pNegL (r 0) = pNegR (r 0) := by
  refine le_antisymm ?_ ?_
  · have h1 : pNegR (r 0) + pNegR (r 0) = 1 := by
      rw [← pNegR_pMul, hr.pMul_apply_zero_self, pNegR_zero]
    have h2 : pMul (pNegR (pNegR (r 0))) (pNegR (pNegR (r 0))) = 0 := by
      rw [← pNegR_add, h1, pNegR_one_eq_zero]
    have hle : pNegR (pNegR (r 0)) ≤ r 0 := (hr.le_apply_zero_iff _).mpr h2
    simpa only [pNegL_pNegR_eq] using (pNegL_le_pNegL_iff _ _).mpr hle
  · have h1 : pNegL (r 0) + pNegL (r 0) = 1 := by
      rw [← pNegL_pMul, hr.pMul_apply_zero_self, pNegL_zero]
    have h2 : pMul (pNegL (pNegL (r 0))) (pNegL (pNegL (r 0))) = 0 := by
      rw [← pNegL_add, h1, pNegL_one_eq_zero]
    have hle : pNegL (pNegL (r 0)) ≤ r 0 := (hr.le_apply_zero_iff _).mpr h2
    simpa only [pNegR_pNegL_eq] using (pNegR_le_pNegR_iff _ _).mpr hle

/-- Equivalent characterization of strict square roots via right negation:
`IsStrictSquareRoot r ↔ IsSquareRoot r ∧ r 0 = pNegR (r 0)`. -/
theorem isStrictSquareRoot_iff_pNegR (r : M → M) :
    IsStrictSquareRoot r ↔ IsSquareRoot r ∧ r 0 = pNegR (r 0) := by
  rw [isStrictSquareRoot_iff]
  exact and_congr_right fun hr ↦ by rw [hr.isWeakSquareRoot.pNegL_apply_zero_eq_pNegR]

/-- Every strict square root `r` satisfies $r(0) = r(0)^\sim$. -/
theorem IsStrictSquareRoot.apply_zero_eq_pNegR {r : M → M} (hr : IsStrictSquareRoot r) :
    r 0 = pNegR (r 0) :=
  ((isStrictSquareRoot_iff_pNegR r).mp hr).2

/-- Meet lower bound $x \sqcap y \le r(x) \odot r(y)$ for any weak square root `r`. -/
theorem IsWeakSquareRoot.inf_le_pMul {r : M → M} (hr : IsWeakSquareRoot r) (x y : M) :
    x ⊓ y ≤ pMul (r x) (r y) :=
  (hr.pMul_self (x ⊓ y)).symm.trans_le
    (pMul_mono (hr.monotone inf_le_left) (hr.monotone inf_le_right))

/-- Swapped meet lower bound $x \sqcap y \le r(y) \odot r(x)$ for any weak square root `r`. -/
theorem IsWeakSquareRoot.inf_le_pMul_swap {r : M → M} (hr : IsWeakSquareRoot r) (x y : M) :
    x ⊓ y ≤ pMul (r y) (r x) :=
  inf_comm x y ▸ hr.inf_le_pMul y x

/-- The only Boolean element bounded above by `r 0` is `0`. -/
theorem IsWeakSquareRoot.eq_zero_of_isBooleanElement_of_le_apply_zero {r : M → M}
    (hr : IsWeakSquareRoot r) {a : M} (ha : IsBooleanElement a) (hle : a ≤ r 0) : a = 0 :=
  ((isBooleanElement_iff_pMul_self a).mp ha).symm.trans ((hr.le_apply_zero_iff a).mp hle)

/-- `x ≤ r(x ⊙ x)` for any weak square root `r`. -/
theorem IsWeakSquareRoot.le_apply_pMul_self {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    x ≤ r (pMul x x) :=
  hr.le_of_pMul_self_le le_rfl

/-- `x ⊙ r(0) ≤ x ⊙ x` for any weak square root `r`. -/
theorem IsWeakSquareRoot.pMul_apply_zero_le_pMul_self {r : M → M} (hr : IsWeakSquareRoot r)
    (x : M) : pMul x (r 0) ≤ pMul x x :=
  (pMul_mono (hr.le_apply_pMul_self x) le_rfl).trans (hr.pMul_apply_zero_le (pMul x x))

/-- `r(0) ⊙ x ≤ x ⊙ x` for any weak square root `r`. -/
theorem IsWeakSquareRoot.apply_zero_pMul_le_pMul_self {r : M → M} (hr : IsWeakSquareRoot r)
    (x : M) : pMul (r 0) x ≤ pMul x x :=
  (pMul_mono le_rfl (hr.le_apply_pMul_self x)).trans (hr.apply_zero_pMul_le (pMul x x))

/-- `(x ⊔ r 0) ⊙ (x ⊔ r 0) = x ⊙ x` for any weak square root `r`. -/
theorem IsWeakSquareRoot.pMul_sup_apply_zero_self {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    pMul (x ⊔ r 0) (x ⊔ r 0) = pMul x x := by
  rw [sup_pMul, pMul_sup, pMul_sup, hr.pMul_apply_zero_self, sup_eq_left.mpr (zero_le _)]
  exact le_antisymm
    (sup_le (sup_le le_rfl (hr.pMul_apply_zero_le_pMul_self x))
      (hr.apply_zero_pMul_le_pMul_self x))
    (le_sup_left.trans le_sup_left)

/-- Fourth-power identity `(r x)^4 = x ⊙ x` for any weak square root `r`. -/
theorem IsWeakSquareRoot.pPow_four_eq_pMul_self {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    pPow (r x) 4 = pMul x x := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pPow_mul, hr.pPow_two, PseudoMVAlgebra.pPow_two]

/-- Fourth-power square identity `r(x ⊙ x) ⊙ r(x ⊙ x) = (r x)^4` for any weak square root `r`. -/
theorem IsWeakSquareRoot.pMul_apply_pMul_self_eq_pPow_four {r : M → M} (hr : IsWeakSquareRoot r)
    (x : M) : pMul (r (pMul x x)) (r (pMul x x)) = pPow (r x) 4 :=
  (hr.pMul_self (pMul x x)).trans (hr.pPow_four_eq_pMul_self x).symm

/-- Left meet-complement bound `x ⊓ x^- ≤ r(0)` for any weak square root `r`. -/
theorem IsWeakSquareRoot.inf_pNegL_le_apply_zero {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    x ⊓ pNegL x ≤ r 0 :=
  hr.le_of_pMul_self_le ((pMul_mono inf_le_left inf_le_right).trans_eq (pMul_pNegL_self x))

/-- Right meet-complement bound `x ⊓ x^~ ≤ r(0)` for any weak square root `r`. -/
theorem IsWeakSquareRoot.inf_pNegR_le_apply_zero {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    x ⊓ pNegR x ≤ r 0 :=
  hr.le_of_pMul_self_le ((pMul_mono inf_le_right inf_le_left).trans_eq (pNegR_pMul_self x))

/-- Meet-complement bound `(x ⊓ x^-) ⊔ (x ⊓ x^~) ≤ r(0)` for any weak square root `r`. -/
theorem IsWeakSquareRoot.inf_pNegL_sup_inf_pNegR_le_apply_zero {r : M → M}
    (hr : IsWeakSquareRoot r) (x : M) : (x ⊓ pNegL x) ⊔ (x ⊓ pNegR x) ≤ r 0 :=
  sup_le (hr.inf_pNegL_le_apply_zero x) (hr.inf_pNegR_le_apply_zero x)

/-- Fixed-point characterization of Boolean images: `IsBooleanElement (r x) ↔ r x = x` for any
weak square root `r`. -/
theorem IsWeakSquareRoot.isBooleanElement_apply_iff {r : M → M} (hr : IsWeakSquareRoot r)
    (x : M) : IsBooleanElement (r x) ↔ r x = x := by
  rw [isBooleanElement_iff_pMul_self, hr.pMul_self, eq_comm]

/-- Every weak square root preserves binary meets: `r(x ⊓ y) = r(x) ⊓ r(y)`. -/
theorem IsWeakSquareRoot.apply_inf {r : M → M} (hr : IsWeakSquareRoot r) (x y : M) :
    r (x ⊓ y) = r x ⊓ r y := by
  refine le_antisymm (le_inf (hr.monotone inf_le_left) (hr.monotone inf_le_right)) ?_
  refine hr.le_of_pMul_self_le (le_inf ?_ ?_)
  · exact (pMul_mono inf_le_left inf_le_left).trans_eq (hr.pMul_self x)
  · exact (pMul_mono inf_le_right inf_le_right).trans_eq (hr.pMul_self y)

/-- Variational left-implication characterization: for any weak square root `r` and `x : M`,
`r x = max {y ⊓ (y → x) | y : M}`. -/
theorem IsWeakSquareRoot.isGreatest_inf_pImpL {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    IsGreatest (Set.range fun y : M ↦ y ⊓ pImpL y x) (r x) := by
  refine ⟨⟨r x, inf_eq_left.mpr ((pMul_le_iff_le_pImpL (r x) (r x) x).mp (hr.pMul_self x).le)⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hr.le_of_pMul_self_le
    ((pMul_mono inf_le_left inf_le_right).trans ((pMul_pImpL y x).le.trans inf_le_right))

/-- Variational right-implication characterization: for any weak square root `r` and `x : M`,
`r x = max {y ⊓ (y ⇝ x) | y : M}`. -/
theorem IsWeakSquareRoot.isGreatest_inf_pImpR {r : M → M} (hr : IsWeakSquareRoot r) (x : M) :
    IsGreatest (Set.range fun y : M ↦ y ⊓ pImpR y x) (r x) := by
  refine ⟨⟨r x, inf_eq_left.mpr ((pMul_le_iff_le_pImpR (r x) (r x) x).mp (hr.pMul_self x).le)⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hr.le_of_pMul_self_le
    ((pMul_mono inf_le_right inf_le_left).trans ((pImpR_pMul y x).le.trans inf_le_right))

end PseudoMVAlgebra

end WeakSquareRootProperties

section WeakSquareRootInfimaAndImplications

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- Every weak square root preserves existing greatest lower bounds of arbitrary subsets:
if `IsGLB s a`, then `IsGLB (r '' s) (r a)`. -/
theorem IsWeakSquareRoot.isGLB_image {r : M → M} (hr : IsWeakSquareRoot r) {s : Set M} {a : M}
    (ha : IsGLB s a) : IsGLB (r '' s) (r a) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hr.monotone (ha.1 hx)
  · intro b hb
    refine hr.le_of_pMul_self_le (ha.2 fun x hx ↦ ?_)
    have hbx : b ≤ r x := hb ⟨x, hx, rfl⟩
    exact (pMul_mono hbx hbx).trans_eq (hr.pMul_self x)

/-- Left implication sub-preservation for a weak square root when `r x` commutes under `pMul` with
`pImpL (r x) (r y)`: `pImpL (r x) (r y) ≤ r (pImpL x y)`. -/
theorem IsWeakSquareRoot.pImpL_le_apply_pImpL_of_pMul_comm {r : M → M} (hr : IsWeakSquareRoot r)
    {x y : M} (hc : pMul (r x) (pImpL (r x) (r y)) = pMul (pImpL (r x) (r y)) (r x)) :
    pImpL (r x) (r y) ≤ r (pImpL x y) := by
  let z := pImpL (r x) (r y)
  refine hr.le_of_pMul_self_le ((pMul_le_iff_le_pImpL x (pMul z z) y).mp ?_)
  calc
    pMul x (pMul z z) = pMul (pMul (r x) (r x)) (pMul z z) := by rw [hr.pMul_self]
    _ = pMul (r x) (pMul (pMul (r x) z) z) := by rw [pMul_assoc, ← pMul_assoc (r x) z z]
    _ = pMul (r x) (pMul (pMul z (r x)) z) := by rw [hc]
    _ = pMul (pMul (r x) z) (pMul (r x) z) := by rw [pMul_assoc z (r x) z, ← pMul_assoc]
    _ = pMul (r x ⊓ r y) (r x ⊓ r y) := by rw [pMul_pImpL]
    _ ≤ pMul (r y) (r y) := pMul_mono inf_le_right inf_le_right
    _ = y := hr.pMul_self y

/-- Right implication sub-preservation for a weak square root when `r x` commutes under `pMul`
with `pImpR (r x) (r y)`: `pImpR (r x) (r y) ≤ r (pImpR x y)`. -/
theorem IsWeakSquareRoot.pImpR_le_apply_pImpR_of_pMul_comm {r : M → M} (hr : IsWeakSquareRoot r)
    {x y : M} (hc : pMul (pImpR (r x) (r y)) (r x) = pMul (r x) (pImpR (r x) (r y))) :
    pImpR (r x) (r y) ≤ r (pImpR x y) := by
  let z := pImpR (r x) (r y)
  refine hr.le_of_pMul_self_le ((pMul_le_iff_le_pImpR (pMul z z) x y).mp ?_)
  calc
    pMul (pMul z z) x = pMul (pMul z z) (pMul (r x) (r x)) := by rw [hr.pMul_self]
    _ = pMul z (pMul (pMul z (r x)) (r x)) := by rw [pMul_assoc, ← pMul_assoc z (r x)]
    _ = pMul z (pMul (pMul (r x) z) (r x)) := by rw [hc]
    _ = pMul (pMul z (r x)) (pMul z (r x)) := by rw [pMul_assoc, ← pMul_assoc z]
    _ = pMul (r x ⊓ r y) (r x ⊓ r y) := by rw [pImpR_pMul]
    _ ≤ pMul (r y) (r y) := pMul_mono inf_le_right inf_le_right
    _ = y := hr.pMul_self y

/-- If a weak square root `r` satisfies `r(a) ⊙ r(b) ≤ r(a ⊙ b)` for all `a, b : M`, then
`r(x → y) ≤ r(x) → r(y)` for all `x, y : M`. -/
theorem IsWeakSquareRoot.apply_pImpL_le_of_submultiplicative {r : M → M}
    (hr : IsWeakSquareRoot r) (hsub : ∀ a b : M, pMul (r a) (r b) ≤ r (pMul a b)) (x y : M) :
    r (pImpL x y) ≤ pImpL (r x) (r y) := by
  rw [← pMul_le_iff_le_pImpL]
  exact (hsub x (pImpL x y)).trans (by rw [pMul_pImpL]; exact hr.monotone inf_le_right)

/-- If a weak square root `r` satisfies `r(a) ⊙ r(b) ≤ r(a ⊙ b)` for all `a, b : M`, then
`r(x ⇝ y) ≤ r(x) ⇝ r(y)` for all `x, y : M`. -/
theorem IsWeakSquareRoot.apply_pImpR_le_of_submultiplicative {r : M → M}
    (hr : IsWeakSquareRoot r) (hsub : ∀ a b : M, pMul (r a) (r b) ≤ r (pMul a b)) (x y : M) :
    r (pImpR x y) ≤ pImpR (r x) (r y) := by
  rw [← pMul_le_iff_le_pImpR]
  exact (hsub (pImpR x y) x).trans (by rw [pImpR_pMul]; exact hr.monotone inf_le_right)

/-- On any commutative pseudo MV-algebra, any weak square root satisfies `r(x) ⊙ r(y) ≤ r(x ⊙ y)`
for all `x, y : M`. -/
theorem IsWeakSquareRoot.pMul_le_apply_pMul_of_add_comm {r : M → M} (hr : IsWeakSquareRoot r)
    (hcomm : ∀ a b : M, a + b = b + a) (x y : M) :
    pMul (r x) (r y) ≤ r (pMul x y) := by
  have hm := (add_comm_iff_pMul_comm (M := M)).mp hcomm
  refine hr.le_of_pMul_self_le (le_of_eq ?_)
  calc
    pMul (pMul (r x) (r y)) (pMul (r x) (r y))
      = pMul (r x) (pMul (pMul (r y) (r x)) (r y)) := by rw [pMul_assoc, ← pMul_assoc (r y)]
    _ = pMul (r x) (pMul (pMul (r x) (r y)) (r y)) := by rw [hm (r y) (r x)]
    _ = pMul (pMul (r x) (r x)) (pMul (r y) (r y)) := by
        rw [pMul_assoc (r x) (r y) (r y), ← pMul_assoc]
    _ = pMul x y := by rw [hr.pMul_self, hr.pMul_self]

/-- On any commutative pseudo MV-algebra, any weak square root preserves `pImpL`:
`r(x → y) = r(x) → r(y)`. -/
theorem IsWeakSquareRoot.apply_pImpL_of_add_comm {r : M → M} (hr : IsWeakSquareRoot r)
    (hcomm : ∀ a b : M, a + b = b + a) (x y : M) :
    r (pImpL x y) = pImpL (r x) (r y) := by
  have hm := (add_comm_iff_pMul_comm (M := M)).mp hcomm
  exact le_antisymm
    (hr.apply_pImpL_le_of_submultiplicative (hr.pMul_le_apply_pMul_of_add_comm hcomm) x y)
    (hr.pImpL_le_apply_pImpL_of_pMul_comm (hm _ _))

/-- On any commutative pseudo MV-algebra, any weak square root preserves `pImpR`:
`r(x ⇝ y) = r(x) ⇝ r(y)`. -/
theorem IsWeakSquareRoot.apply_pImpR_of_add_comm {r : M → M} (hr : IsWeakSquareRoot r)
    (hcomm : ∀ a b : M, a + b = b + a) (x y : M) :
    r (pImpR x y) = pImpR (r x) (r y) := by
  have hm := (add_comm_iff_pMul_comm (M := M)).mp hcomm
  exact le_antisymm
    (hr.apply_pImpR_le_of_submultiplicative (hr.pMul_le_apply_pMul_of_add_comm hcomm) x y)
    (hr.pImpR_le_apply_pImpR_of_pMul_comm (hm _ _))

/-- On any commutative pseudo MV-algebra, weak square roots and square roots coincide:
`IsWeakSquareRoot r ↔ IsSquareRoot r`. -/
theorem isWeakSquareRoot_iff_isSquareRoot_of_add_comm (hcomm : ∀ a b : M, a + b = b + a)
    (r : M → M) : IsWeakSquareRoot r ↔ IsSquareRoot r := by
  refine ⟨fun hr ↦ ⟨hr, fun x ↦ ⟨?_, ?_⟩⟩, IsSquareRoot.isWeakSquareRoot⟩
  · simpa only [pImpL_zero] using hr.apply_pImpL_of_add_comm hcomm x 0
  · simpa only [pImpR_zero] using hr.apply_pImpR_of_add_comm hcomm x 0

end PseudoMVAlgebra

export PseudoMVAlgebra (IsWeakSquareRoot HasWeakSquareRoot IsSquareRoot HasSquareRoot
  IsStrictSquareRoot HasStrictSquareRoot SquareRoot)

end WeakSquareRootInfimaAndImplications

section MVAlgebraAndOppositeBridges

/-- On any Chang `MVAlgebra A` (equipped with `MVAlgebra.toPseudoMVAlgebra A`), weak square roots
and square roots coincide. -/
theorem MVAlgebra.isWeakSquareRoot_iff_isSquareRoot {A : Type*} [MVAlgebra A] (r : A → A) :
    @IsWeakSquareRoot A (MVAlgebra.toPseudoMVAlgebra A) r ↔
      @IsSquareRoot A (MVAlgebra.toPseudoMVAlgebra A) r :=
  @PseudoMVAlgebra.isWeakSquareRoot_iff_isSquareRoot_of_add_comm A (MVAlgebra.toPseudoMVAlgebra A)
    MVAlgebra.mvAdd_comm r

/-- On the additive-opposite pseudo MV-algebra `Mᵃᵒᵖ`, conjugation by `AddOpposite.op` preserves
and reflects `IsWeakSquareRoot`. -/
theorem AddOpposite.isWeakSquareRoot_iff {M : Type*} [PseudoMVAlgebra M] (r : M → M) :
    IsWeakSquareRoot (fun x : Mᵃᵒᵖ ↦ AddOpposite.op (r x.unop)) ↔ IsWeakSquareRoot r := by
  rw [PseudoMVAlgebra.isWeakSquareRoot_iff, PseudoMVAlgebra.isWeakSquareRoot_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ ?_, fun {x y} h ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ ?_, fun {x y} h ↦ ?_⟩⟩
  · simpa using congr_arg AddOpposite.unop (h1 (AddOpposite.op x))
  · exact h2 (x := AddOpposite.op x) (y := AddOpposite.op y)
      (by simpa only [← PseudoMVAlgebra.unop_le_unop, AddOpposite.unop_pMul,
        AddOpposite.unop_op] using h)
  · exact AddOpposite.unop_injective
      (by simpa only [AddOpposite.unop_pMul, AddOpposite.unop_op] using h1 x.unop)
  · exact h2 (by simpa only [← PseudoMVAlgebra.unop_le_unop, AddOpposite.unop_pMul] using h)

/-- On the additive-opposite pseudo MV-algebra `Mᵃᵒᵖ`, conjugation by `AddOpposite.op` preserves
and reflects `IsSquareRoot` (swapping the left and right clauses of Sq3). -/
theorem AddOpposite.isSquareRoot_iff {M : Type*} [PseudoMVAlgebra M] (r : M → M) :
    IsSquareRoot (fun x : Mᵃᵒᵖ ↦ AddOpposite.op (r x.unop)) ↔ IsSquareRoot r := by
  rw [PseudoMVAlgebra.isSquareRoot_iff, PseudoMVAlgebra.isSquareRoot_iff,
    AddOpposite.isWeakSquareRoot_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hop := h (AddOpposite.op x)
    refine ⟨?_, ?_⟩
    · exact (congr_arg AddOpposite.unop hop.2).trans rfl
    · exact (congr_arg AddOpposite.unop hop.1).trans rfl
  · refine ⟨AddOpposite.unop_injective (h x.unop).2, AddOpposite.unop_injective (h x.unop).1⟩

/-- On the additive-opposite pseudo MV-algebra `Mᵃᵒᵖ`, conjugation by `AddOpposite.op` preserves
and reflects `IsStrictSquareRoot`. -/
theorem AddOpposite.isStrictSquareRoot_iff {M : Type*} [PseudoMVAlgebra M] (r : M → M) :
    IsStrictSquareRoot (fun x : Mᵃᵒᵖ ↦ AddOpposite.op (r x.unop)) ↔ IsStrictSquareRoot r := by
  rw [PseudoMVAlgebra.isStrictSquareRoot_iff, PseudoMVAlgebra.isStrictSquareRoot_iff_pNegR,
    AddOpposite.isSquareRoot_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ congr_arg AddOpposite.unop h, fun h ↦ AddOpposite.unop_injective h⟩

end MVAlgebraAndOppositeBridges
