module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.FieldTheory.RatFunc.Valuation

/-!
# Valuation Places, Local-Homomorphism Correspondence, and Place Composition

This module formalizes valuation places between fields, their correspondence with valuation
subrings equipped with local ring homomorphisms, canonical residue places, place equivalence,
and place composition.

For fields $K$ and $L$, a valuation place $\varphi : K \to L \cup \{\infty\}$ is modeled on the
canonical extended codomain `WithTop L` (where `⊤ : WithTop L` represents $\infty$ and
`(a : L) : WithTop L` represents a finite value $a \in L$) by the predicate `IsValuationPlace`
and the bundled subtype `ValuationPlace K L`. Every valuation place $\varphi$ determines a
valuation subring $\mathcal{O}_\varphi = \{ x \in K \mid \varphi(x) \ne \infty \}$, a local ring
homomorphism $\varphi|_{\mathcal{O}_\varphi} : \mathcal{O}_\varphi \to L$ with kernel
$\mathfrak{m}_{\mathcal{O}_\varphi}$, and an injective residue-field homomorphism
$\bar{\varphi} : \kappa(\mathcal{O}_\varphi) \hookrightarrow L$. Conversely, extending any local
ring homomorphism $f : A \to L$ on a valuation subring $A \subseteq K$ by $\infty$ outside $A$
recovers a valuation place $\varphi_{A, f}$, establishing a canonical equivalence
`ValuationPlace.equivSigmaLocalHom` between `ValuationPlace K L` and pairs $(A, f)$.

## Main declarations

- `IsValuationPlace`, `ValuationPlace`: the valuation-place predicate on maps `K → WithTop L`
  and the bundled type `{ φ : K → WithTop L // IsValuationPlace φ }`.
- `ValuationPlace.valuationSubring`, `ValuationPlace.ringHom`, `ValuationPlace.isLocalHom_ringHom`,
  `ValuationPlace.residueHom`, `ValuationPlace.residueHom_injective`: the finite-locus valuation
  subring $\mathcal{O}_\varphi$, its local ring homomorphism $\mathcal{O}_\varphi \to L$, and the
  induced injective residue-field embedding $\kappa(\mathcal{O}_\varphi) \hookrightarrow L$.
- `ValuationPlace.ofRingHom`, `ValuationPlace.id`, `ValuationPlace.ofLocalHom`,
  `ValuationPlace.equivSigmaLocalHom`: homomorphism places, the identity place, the place
  $\varphi_{A, f}$ associated to a local homomorphism on a valuation subring, and the bijection
  `ValuationPlace K L ≃ Σ A : ValuationSubring K, { f : A →+* L // IsLocalHom f }`.
- `ValuationSubring.residuePlace`, `ValuationPlace.IsEquiv`,
  `ValuationPlace.isEquiv_iff_valuationSubring_eq`, `ValuationPlace.isEquiv_residuePlace`: the
  canonical residue place $\pi_A : K \to \kappa(A) \cup \{\infty\}$ and place equivalence.
- `ValuationPlace.comp`, `ValuationPlace.comp_assoc`, `ValuationPlace.id_comp`,
  `ValuationPlace.comp_id`, `ValuationPlace.mem_valuationSubring_comp_iff`: composition of
  valuation places, category laws, and the composite valuation subring formula.
- `ValuationPlace.isValuationPlace_coe_rat`, `ValuationPlace.not_isValuationPlace_zero_rat`,
  `ValuationPlace.exists_residuePlace_not_isEquiv_id_ratFunc`: domain-authentic nontrivial witnesses
  on $\mathbb{Q}$ and $\mathbb{Q}(t)$ separating trivial homomorphism places from nontrivial
  residue places.
-/

public section

/-! ### 1. Valuation places and basic algebraic properties -/

section Predicate

variable {K L : Type*} [Field K] [Field L]

/-- A map $\varphi : K \to L \cup \{\infty\}$ (modeled as `K → WithTop L`) between fields is a
*valuation place* if $\varphi(1) = 1$, finite values are preserved under addition and
multiplication, and every pole $x$ with $\varphi(x) = \infty$ satisfies $x \ne 0$ and
$\varphi(x^{-1}) = 0$. -/
@[expose] def IsValuationPlace (φ : K → WithTop L) : Prop :=
  φ 1 = 1 ∧
    (∀ x y : K, ∀ a b : L, φ x = a → φ y = b →
      φ (x + y) = (a + b : L) ∧ φ (x * y) = (a * b : L)) ∧
    ∀ x : K, φ x = ⊤ → x ≠ 0 ∧ φ x⁻¹ = 0

/-- Definitional unfolding of `IsValuationPlace`. -/
theorem isValuationPlace_def (φ : K → WithTop L) :
    IsValuationPlace φ =
      (φ 1 = 1 ∧
        (∀ x y : K, ∀ a b : L, φ x = a → φ y = b →
          φ (x + y) = (a + b : L) ∧ φ (x * y) = (a * b : L)) ∧
        ∀ x : K, φ x = ⊤ → x ≠ 0 ∧ φ x⁻¹ = 0) :=
  rfl

/-- Pointwise characterization of `IsValuationPlace`. -/
@[simp, grind =]
theorem isValuationPlace_iff {φ : K → WithTop L} :
    IsValuationPlace φ ↔
      φ 1 = 1 ∧
        (∀ x y : K, ∀ a b : L, φ x = a → φ y = b →
          φ (x + y) = (a + b : L) ∧ φ (x * y) = (a * b : L)) ∧
        ∀ x : K, φ x = ⊤ → x ≠ 0 ∧ φ x⁻¹ = 0 :=
  Iff.rfl

end Predicate

/-- The type of valuation places $\varphi : K \to L \cup \{\infty\}$ from a field $K$ to a field
$L$, realized as the subtype `{ φ : K → WithTop L // IsValuationPlace φ }`. -/
@[expose] def ValuationPlace (K L : Type*) [Field K] [Field L] : Type _ :=
  { φ : K → WithTop L // IsValuationPlace φ }

namespace ValuationPlace

section Basic

variable {K L : Type*} [Field K] [Field L]

/-- Coercion of a valuation place `ValuationPlace K L` to a function `K → WithTop L`. -/
instance instCoeFun : CoeFun (ValuationPlace K L) (fun _ ↦ K → WithTop L) where
  coe φ := φ.val

/-- Constructs a bundled `ValuationPlace K L` from a map `φ : K → WithTop L` and a proof of
`IsValuationPlace φ`. -/
@[expose] def mk (φ : K → WithTop L) (hφ : IsValuationPlace φ) : ValuationPlace K L :=
  ⟨φ, hφ⟩

/-- Definitional unfolding of `ValuationPlace.mk`. -/
theorem mk_def (φ : K → WithTop L) (hφ : IsValuationPlace φ) :
    mk φ hφ = ⟨φ, hφ⟩ :=
  rfl

/-- Applying `ValuationPlace.mk φ hφ` to `x` evaluates `φ x`. -/
@[simp, grind =]
theorem mk_apply (φ : K → WithTop L) (hφ : IsValuationPlace φ) (x : K) :
    mk φ hφ x = φ x :=
  rfl

/-- Coercing a subtype element `⟨φ, hφ⟩ : ValuationPlace K L` to a function recovers `φ`. -/
@[simp]
theorem coe_mk (φ : K → WithTop L) (hφ : IsValuationPlace φ) :
    ((⟨φ, hφ⟩ : ValuationPlace K L) : K → WithTop L) = φ :=
  rfl

/-- Two valuation places from $K$ to $L$ are equal if and only if they agree on every element of
$K$. -/
@[ext]
theorem ext {φ₁ φ₂ : ValuationPlace K L} (h : ∀ x : K, φ₁ x = φ₂ x) : φ₁ = φ₂ :=
  Subtype.ext (funext h)

/-- Every bundled `φ : ValuationPlace K L` satisfies `IsValuationPlace`. -/
theorem isValuationPlace (φ : ValuationPlace K L) : IsValuationPlace (φ : K → WithTop L) :=
  φ.property

/-- Every valuation place sends $1$ to $1$. -/
@[simp, grind =]
theorem map_one (φ : ValuationPlace K L) : φ 1 = 1 :=
  φ.property.1

/-- Additivity of a valuation place on elements with finite values `(a : L)` and `(b : L)`. -/
theorem map_add_of_eq_coe (φ : ValuationPlace K L) {x y : K} {a b : L}
    (hx : φ x = a) (hy : φ y = b) : φ (x + y) = (a + b : L) :=
  (φ.property.2.1 x y a b hx hy).1

/-- Multiplicativity of a valuation place on elements with finite values `(a : L)` and `(b : L)`. -/
theorem map_mul_of_eq_coe (φ : ValuationPlace K L) {x y : K} {a b : L}
    (hx : φ x = a) (hy : φ y = b) : φ (x * y) = (a * b : L) :=
  (φ.property.2.1 x y a b hx hy).2

/-- Additivity $\varphi(x + y) = \varphi(x) + \varphi(y)$ whenever $\varphi(x) \ne \infty$ and
$\varphi(y) \ne \infty$. -/
theorem map_add_of_ne_top (φ : ValuationPlace K L) {x y : K}
    (hx : φ x ≠ ⊤) (hy : φ y ≠ ⊤) : φ (x + y) = φ x + φ y := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hy
  rw [← ha, ← hb, φ.map_add_of_eq_coe ha.symm hb.symm, WithTop.coe_add]

/-- Multiplicativity $\varphi(x y) = \varphi(x) \varphi(y)$ (via `WithTop.map₂ (· * ·)`) whenever
$\varphi(x) \ne \infty$ and $\varphi(y) \ne \infty$. -/
theorem map_mul_of_ne_top (φ : ValuationPlace K L) {x y : K}
    (hx : φ x ≠ ⊤) (hy : φ y ≠ ⊤) : φ (x * y) = WithTop.map₂ (· * ·) (φ x) (φ y) := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hy
  rw [← ha, ← hb, φ.map_mul_of_eq_coe ha.symm hb.symm]
  rfl

/-- Any element sent to $\infty$ by a valuation place is nonzero. -/
theorem ne_zero_of_eq_top (φ : ValuationPlace K L) {x : K} (hx : φ x = ⊤) : x ≠ 0 :=
  (φ.property.2.2 x hx).1

/-- Any element sent to $\infty$ by a valuation place has inverse mapped to $0$. -/
theorem map_inv_of_eq_top (φ : ValuationPlace K L) {x : K} (hx : φ x = ⊤) : φ x⁻¹ = 0 :=
  (φ.property.2.2 x hx).2

/-- Every valuation place sends $0$ to $0$. -/
@[simp, grind =]
theorem map_zero (φ : ValuationPlace K L) : φ 0 = 0 := by
  have h0_ne : φ 0 ≠ ⊤ := fun htop ↦ φ.ne_zero_of_eq_top htop rfl
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp h0_ne
  have hadd : φ (0 + 0) = (z + z : L) := φ.map_add_of_eq_coe hz.symm hz.symm
  rw [add_zero, ← hz, WithTop.coe_inj] at hadd
  have hz0 : z = 0 := left_eq_add.mp hadd
  rw [← hz, hz0, WithTop.coe_zero]

/-- Every valuation place sends $-1$ to $(-1 : L)$. -/
@[simp, grind =]
theorem map_neg_one (φ : ValuationPlace K L) : φ (-1) = ((-1 : L) : WithTop L) := by
  have h_ne : φ (-1) ≠ ⊤ := by
    intro htop
    have hinv := φ.map_inv_of_eq_top htop
    rw [inv_neg, inv_one, htop] at hinv
    exact WithTop.top_ne_zero hinv
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp h_ne
  have h1 : φ 1 = ((1 : L) : WithTop L) := φ.map_one
  have hadd : φ (1 + -1) = (1 + a : L) := φ.map_add_of_eq_coe h1 ha.symm
  rw [add_neg_cancel, φ.map_zero, ← WithTop.coe_zero, WithTop.coe_inj] at hadd
  have ha_eq : a = -1 := eq_neg_of_add_eq_zero_right hadd.symm
  rw [← ha, ha_eq]

/-- A valuation place commutes with negation on elements with finite value `(a : L)`. -/
theorem map_neg_of_eq_coe (φ : ValuationPlace K L) {x : K} {a : L} (hx : φ x = a) :
    φ (-x) = (-a : L) := by
  simpa only [neg_one_mul] using φ.map_mul_of_eq_coe φ.map_neg_one hx

/-- Finiteness of $\varphi(x)$ implies finiteness of $\varphi(-x)$. -/
theorem map_neg_of_ne_top (φ : ValuationPlace K L) {x : K} (hx : φ x ≠ ⊤) :
    φ (-x) ≠ ⊤ := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
  rw [φ.map_neg_of_eq_coe ha.symm]
  exact WithTop.coe_ne_top

/-- Subtraction compatibility on elements with finite values `(a : L)` and `(b : L)`. -/
theorem map_sub_of_eq_coe (φ : ValuationPlace K L) {x y : K} {a b : L}
    (hx : φ x = a) (hy : φ y = b) : φ (x - y) = (a - b : L) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact φ.map_add_of_eq_coe hx (φ.map_neg_of_eq_coe hy)

/-- Inversion compatibility: if $\varphi(x) = a \in L$ with $a \ne 0$, then
$\varphi(x^{-1}) = a^{-1}$. -/
theorem map_inv_of_eq_coe (φ : ValuationPlace K L) {x : K} {a : L}
    (hx : φ x = a) (ha : a ≠ 0) : φ x⁻¹ = (a⁻¹ : L) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [φ.map_zero, ← WithTop.coe_zero, WithTop.coe_inj] at hx
    exact ha hx.symm
  have hinv_ne : φ x⁻¹ ≠ ⊤ := by
    intro htop
    have hinv := φ.map_inv_of_eq_top htop
    rw [inv_inv, hx, ← WithTop.coe_zero, WithTop.coe_inj] at hinv
    exact ha hinv
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hinv_ne
  have hmul : φ (x * x⁻¹) = (a * b : L) := φ.map_mul_of_eq_coe hx hb.symm
  rw [mul_inv_cancel₀ hx0, φ.map_one, ← WithTop.coe_one, WithTop.coe_inj] at hmul
  have hb_eq : b = a⁻¹ := ((mul_eq_one_iff_inv_eq₀ ha).mp hmul.symm).symm
  rw [← hb, hb_eq]

/-- Converse pole criterion: if $x \ne 0$ and $\varphi(x^{-1}) = 0$, then $\varphi(x) = \infty$. -/
theorem eq_top_of_inv_eq_zero (φ : ValuationPlace K L) {x : K}
    (hx : x ≠ 0) (hinv : φ x⁻¹ = 0) : φ x = ⊤ := by
  by_contra hne
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne
  have hmul : φ (x * x⁻¹) = (a * 0 : L) := by
    refine φ.map_mul_of_eq_coe ha.symm ?_
    simpa only [WithTop.coe_zero] using hinv
  rw [mul_inv_cancel₀ hx, φ.map_one, mul_zero, ← WithTop.coe_one, WithTop.coe_inj] at hmul
  exact one_ne_zero hmul

/-! ### 2. Valuation subring, local ring homomorphism, and residue field embedding -/

/-- The valuation subring $\mathcal{O}_\varphi = \{ x \in K \mid \varphi(x) \ne \infty \}$ of
elements where $\varphi$ takes a finite value. -/
def valuationSubring (φ : ValuationPlace K L) : ValuationSubring K where
  carrier := {x : K | φ x ≠ ⊤}
  mul_mem' {x y} hx hy := by
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hy
    change φ (x * y) ≠ ⊤
    rw [φ.map_mul_of_eq_coe ha.symm hb.symm]
    exact WithTop.coe_ne_top
  one_mem' := by
    change φ 1 ≠ ⊤
    rw [φ.map_one, ← WithTop.coe_one]
    exact WithTop.coe_ne_top
  add_mem' {x y} hx hy := by
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hy
    change φ (x + y) ≠ ⊤
    rw [φ.map_add_of_eq_coe ha.symm hb.symm]
    exact WithTop.coe_ne_top
  zero_mem' := by
    change φ 0 ≠ ⊤
    rw [φ.map_zero, ← WithTop.coe_zero]
    exact WithTop.coe_ne_top
  neg_mem' {x} hx := φ.map_neg_of_ne_top hx
  mem_or_inv_mem' x := by
    by_cases hx : φ x = ⊤
    · right
      change φ x⁻¹ ≠ ⊤
      rw [φ.map_inv_of_eq_top hx, ← WithTop.coe_zero]
      exact WithTop.coe_ne_top
    · exact Or.inl hx

/-- Definitional carrier identity for `ValuationPlace.valuationSubring`. -/
theorem valuationSubring_def (φ : ValuationPlace K L) :
    (φ.valuationSubring : Set K) = {x : K | φ x ≠ ⊤} := by
  rfl

/-- An element $x \in K$ lies in `φ.valuationSubring` iff $\varphi(x) \ne \infty$. -/
@[simp, grind =]
theorem mem_valuationSubring_iff (φ : ValuationPlace K L) {x : K} :
    x ∈ φ.valuationSubring ↔ φ x ≠ ⊤ :=
  Iff.rfl

/-- Restriction $\varphi|_{\mathcal{O}_\varphi} : \mathcal{O}_\varphi \to L$ of a valuation place
to its valuation subring as a ring homomorphism into $L$. -/
def ringHom (φ : ValuationPlace K L) : φ.valuationSubring →+* L where
  toFun x := (φ x).untop (φ.mem_valuationSubring_iff.mp x.property)
  map_one' := by
    apply WithTop.coe_injective
    rw [WithTop.coe_untop, OneMemClass.coe_one, φ.map_one, WithTop.coe_one]
  map_mul' x y := by
    apply WithTop.coe_injective
    rw [WithTop.coe_untop, MulMemClass.coe_mul]
    exact φ.map_mul_of_eq_coe (WithTop.coe_untop _ _).symm (WithTop.coe_untop _ _).symm
  map_zero' := by
    apply WithTop.coe_injective
    rw [WithTop.coe_untop, ZeroMemClass.coe_zero, φ.map_zero, WithTop.coe_zero]
  map_add' x y := by
    apply WithTop.coe_injective
    rw [WithTop.coe_untop, AddMemClass.coe_add]
    exact φ.map_add_of_eq_coe (WithTop.coe_untop _ _).symm (WithTop.coe_untop _ _).symm

/-- Definitional evaluation formula for `ValuationPlace.ringHom`. -/
theorem ringHom_def (φ : ValuationPlace K L) (x : φ.valuationSubring) :
    φ.ringHom x = (φ x).untop (φ.mem_valuationSubring_iff.mp x.property) := by
  rfl

/-- Coercing `φ.ringHom x` into `WithTop L` recovers `φ x`. -/
@[simp, grind =]
theorem coe_ringHom_apply (φ : ValuationPlace K L) (x : φ.valuationSubring) :
    (φ.ringHom x : WithTop L) = φ x :=
  WithTop.coe_untop (φ x) (φ.mem_valuationSubring_iff.mp x.property)

/-- The restriction `φ.ringHom : φ.valuationSubring →+* L` is a local ring homomorphism. -/
instance isLocalHom_ringHom (φ : ValuationPlace K L) : IsLocalHom φ.ringHom where
  map_nonunit a ha := by
    have hfa_ne : φ.ringHom a ≠ 0 := isUnit_iff_ne_zero.mp ha
    have ha_coe : φ (a : K) = (φ.ringHom a : L) := (φ.coe_ringHom_apply a).symm
    have hinv_coe : φ (a : K)⁻¹ = ((φ.ringHom a)⁻¹ : L) := φ.map_inv_of_eq_coe ha_coe hfa_ne
    have hinv_mem : (a : K)⁻¹ ∈ φ.valuationSubring := by
      rw [mem_valuationSubring_iff, hinv_coe]
      exact WithTop.coe_ne_top
    have ha0 : (a : K) ≠ 0 := by
      intro h0
      apply hfa_ne
      have hsub : a = 0 := Subtype.ext h0
      rw [hsub, _root_.map_zero]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

/-- An element of $\mathcal{O}_\varphi$ belongs to the maximal ideal
$\mathfrak{m}_{\mathcal{O}_\varphi}$ if and only if $\varphi(x) = 0$. -/
theorem mem_maximalIdeal_iff (φ : ValuationPlace K L) (x : φ.valuationSubring) :
    x ∈ IsLocalRing.maximalIdeal φ.valuationSubring ↔ φ x = 0 := by
  rw [← IsLocalRing.maximalIdeal_comap φ.ringHom, Ideal.mem_comap,
    IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, ← WithTop.coe_inj,
    φ.coe_ringHom_apply, WithTop.coe_zero]

/-- The kernel of $\varphi|_{\mathcal{O}_\varphi} : \mathcal{O}_\varphi \to L$ equals the maximal
ideal $\mathfrak{m}_{\mathcal{O}_\varphi}$. -/
theorem ker_ringHom (φ : ValuationPlace K L) :
    RingHom.ker φ.ringHom = IsLocalRing.maximalIdeal φ.valuationSubring := by
  ext x
  rw [RingHom.mem_ker, φ.mem_maximalIdeal_iff, ← WithTop.coe_inj,
    φ.coe_ringHom_apply, WithTop.coe_zero]

/-- An element $x \in \mathcal{O}_\varphi$ is a unit of $\mathcal{O}_\varphi$ if and only if
$\varphi(x) \ne 0$. -/
theorem isUnit_iff (φ : ValuationPlace K L) (x : φ.valuationSubring) :
    IsUnit x ↔ φ x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, φ.mem_maximalIdeal_iff]

/-- An element $x \in K$ arises from a unit of $\mathcal{O}_\varphi$ if and only if
$\varphi(x) \ne 0$ and $\varphi(x) \ne \infty$. -/
theorem exists_units_coe_eq_iff (φ : ValuationPlace K L) (x : K) :
    (∃ u : φ.valuationSubringˣ, ((u : φ.valuationSubring) : K) = x) ↔ φ x ≠ 0 ∧ φ x ≠ ⊤ := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(φ.isUnit_iff u).mp u.isUnit, φ.mem_valuationSubring_iff.mp u.val.property⟩
  · rintro ⟨hne0, hnetop⟩
    obtain ⟨u, hu⟩ := (φ.isUnit_iff ⟨x, hnetop⟩).mpr hne0
    exact ⟨u, congrArg Subtype.val hu⟩

/-- The induced field homomorphism $\bar{\varphi} : \kappa(\mathcal{O}_\varphi) \to L$ descending
`φ.ringHom` to the residue field of $\mathcal{O}_\varphi$. -/
def residueHom (φ : ValuationPlace K L) :
    IsLocalRing.ResidueField φ.valuationSubring →+* L :=
  IsLocalRing.ResidueField.lift φ.ringHom

/-- Definitional unfolding of `ValuationPlace.residueHom`. -/
theorem residueHom_def (φ : ValuationPlace K L) :
    φ.residueHom = IsLocalRing.ResidueField.lift φ.ringHom := by
  rfl

/-- Applying `φ.residueHom` to the residue class of `x : φ.valuationSubring` gives `φ.ringHom x`. -/
@[simp, grind =]
theorem residueHom_residue (φ : ValuationPlace K L) (x : φ.valuationSubring) :
    φ.residueHom (IsLocalRing.residue φ.valuationSubring x) = φ.ringHom x :=
  IsLocalRing.ResidueField.lift_residue_apply φ.ringHom x

/-- The induced residue-field homomorphism $\bar{\varphi} : \kappa(\mathcal{O}_\varphi) \to L$ is
injective. -/
theorem residueHom_injective (φ : ValuationPlace K L) :
    Function.Injective φ.residueHom :=
  RingHom.injective φ.residueHom

end Basic

/-! ### 3. Local-homomorphism correspondence, canonical residue place, and equivalence -/

section Constructions

variable {K L L₁ L₂ : Type*} [Field K] [Field L] [Field L₁] [Field L₂]

/-- The homomorphism place $\varphi_f : K \to L \cup \{\infty\}$ associated to a field homomorphism
$f : K \to L$, sending every $x \in K$ to the finite value $f(x) \in L$. -/
def ofRingHom (f : K →+* L) : ValuationPlace K L :=
  mk (fun x ↦ (f x : WithTop L))
    ⟨by change (f 1 : WithTop L) = 1; rw [f.map_one, WithTop.coe_one],
      fun x y a b hx hy ↦ by
        change (f x : WithTop L) = a at hx
        change (f y : WithTop L) = b at hy
        rw [WithTop.coe_inj] at hx hy
        subst hx hy
        exact ⟨congrArg WithTop.some (f.map_add x y),
          congrArg WithTop.some (f.map_mul x y)⟩,
      fun _ hx ↦ nomatch hx⟩

/-- Definitional evaluation formula for `ValuationPlace.ofRingHom`. -/
@[simp, grind =]
theorem ofRingHom_apply (f : K →+* L) (x : K) :
    ofRingHom f x = (f x : WithTop L) := by
  rfl

/-- The valuation subring of any homomorphism place `ofRingHom f` is the entire field `⊤`. -/
@[simp, grind =]
theorem valuationSubring_ofRingHom (f : K →+* L) :
    (ofRingHom f).valuationSubring = ⊤ := by
  ext x
  simp

variable (K) in
/-- The identity valuation place $\mathrm{id}_K : K \to K \cup \{\infty\}$ sending every $x \in K$
to $(x : K)$. -/
def id : ValuationPlace K K :=
  ofRingHom (RingHom.id K)

variable (K) in
/-- Definitional unfolding of `ValuationPlace.id`. -/
theorem id_def :
    ValuationPlace.id K = ofRingHom (RingHom.id K) := by
  rfl

/-- Evaluation of the identity place `ValuationPlace.id K` at `x : K`. -/
@[simp, grind =]
theorem id_apply (x : K) :
    ValuationPlace.id K x = (x : WithTop K) := by
  rfl

/-- The valuation subring of the identity place `ValuationPlace.id K` is `⊤`. -/
@[simp, grind =]
theorem valuationSubring_id :
    (ValuationPlace.id K).valuationSubring = ⊤ :=
  valuationSubring_ofRingHom (RingHom.id K)

/-- The valuation place $\varphi_{A, f} : K \to L \cup \{\infty\}$ associated to a valuation
subring $A \subseteq K$ and a local ring homomorphism $f : A \to L$, sending $x \in A$ to $f(x)$
and $x \notin A$ to $\infty$. -/
noncomputable def ofLocalHom (A : ValuationSubring K) (f : A →+* L) [IsLocalHom f] :
    ValuationPlace K L := by
  classical
  refine mk (fun x ↦ if hx : x ∈ A then (f ⟨x, hx⟩ : WithTop L) else ⊤) ⟨?_, ?_, ?_⟩
  · change (if hx : (1 : K) ∈ A then (f ⟨1, hx⟩ : WithTop L) else ⊤) = 1
    rw [dite_eq_left_of_eq_true (eq_true A.one_mem)]
    change (f 1 : WithTop L) = 1
    rw [f.map_one, WithTop.coe_one]
  · intro x y a b hx hy
    dsimp only at hx hy ⊢
    by_cases hxa : x ∈ A
    · rw [dite_eq_left_of_eq_true (eq_true hxa), WithTop.coe_inj] at hx
      by_cases hya : y ∈ A
      · rw [dite_eq_left_of_eq_true (eq_true hya), WithTop.coe_inj] at hy
        subst hx hy
        rw [dite_eq_left_of_eq_true (eq_true (A.add_mem x y hxa hya)),
          dite_eq_left_of_eq_true (eq_true (A.mul_mem x y hxa hya))]
        exact ⟨congrArg WithTop.some (f.map_add ⟨x, hxa⟩ ⟨y, hya⟩),
          congrArg WithTop.some (f.map_mul ⟨x, hxa⟩ ⟨y, hya⟩)⟩
      · rw [dite_eq_right_of_eq_false (eq_false hya)] at hy
        exact absurd hy WithTop.top_ne_coe
    · rw [dite_eq_right_of_eq_false (eq_false hxa)] at hx
      exact absurd hx WithTop.top_ne_coe
  · intro x hx
    dsimp only at hx ⊢
    have hxA : x ∉ A := by
      intro hmem
      rw [dite_eq_left_of_eq_true (eq_true hmem)] at hx
      exact WithTop.coe_ne_top hx
    have hx0 : x ≠ 0 := fun h0 ↦ hxA (h0 ▸ A.zero_mem)
    have hinvA : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
    have hinv_max : (⟨x⁻¹, hinvA⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]
      exact Or.inr hxA
    have hf0 : f ⟨x⁻¹, hinvA⟩ = 0 := by
      have hmem := map_nonunit f ⟨x⁻¹, hinvA⟩ hinv_max
      rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hmem
    refine ⟨hx0, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hinvA), hf0, WithTop.coe_zero]

/-- Pointwise piecewise formula for `ValuationPlace.ofLocalHom`. -/
theorem ofLocalHom_def (A : ValuationSubring K) (f : A →+* L) [IsLocalHom f] (x : K) :
    ofLocalHom A f x = by
      classical
      exact if hx : x ∈ A then (f ⟨x, hx⟩ : WithTop L) else ⊤ := by
  rfl

/-- On an element $x \in A$, `ofLocalHom A f` evaluates to `(f ⟨x, hx⟩ : WithTop L)`. -/
@[simp, grind =]
theorem ofLocalHom_apply_of_mem (A : ValuationSubring K) (f : A →+* L) [IsLocalHom f]
    {x : K} (hx : x ∈ A) : ofLocalHom A f x = (f ⟨x, hx⟩ : WithTop L) := by
  rw [ofLocalHom_def]
  classical
  exact dite_eq_left_of_eq_true (eq_true hx)

/-- On an element $x \notin A$, `ofLocalHom A f` evaluates to $\infty$. -/
@[simp, grind =]
theorem ofLocalHom_apply_of_notMem (A : ValuationSubring K) (f : A →+* L) [IsLocalHom f]
    {x : K} (hx : x ∉ A) : ofLocalHom A f x = ⊤ := by
  rw [ofLocalHom_def]
  classical
  exact dite_eq_right_of_eq_false (eq_false hx)

/-- The valuation subring of `ofLocalHom A f` equals $A$. -/
@[simp, grind =]
theorem valuationSubring_ofLocalHom (A : ValuationSubring K) (f : A →+* L) [IsLocalHom f] :
    (ofLocalHom A f).valuationSubring = A := by
  ext x
  by_cases hx : x ∈ A <;> simp [hx]

/-- Restricting `ofLocalHom A f` to its valuation subring recovers $f$ along
`valuationSubring_ofLocalHom A f`. -/
theorem ringHom_ofLocalHom_apply (A : ValuationSubring K) (f : A →+* L) [IsLocalHom f]
    (x : (ofLocalHom A f).valuationSubring) :
    (ofLocalHom A f).ringHom x =
      f ⟨x.val, (SetLike.ext_iff.mp (valuationSubring_ofLocalHom A f) x.val).mp x.property⟩ := by
  apply WithTop.coe_injective
  have hx : x.val ∈ A := (SetLike.ext_iff.mp (valuationSubring_ofLocalHom A f) x.val).mp x.property
  rw [coe_ringHom_apply, ofLocalHom_apply_of_mem A f hx]

/-- Reconstructing a valuation place from its valuation subring and restriction recovers
$\varphi$. -/
@[simp, grind =]
theorem ofLocalHom_ringHom (φ : ValuationPlace K L) :
    ofLocalHom φ.valuationSubring φ.ringHom = φ := by
  ext x
  by_cases hx : x ∈ φ.valuationSubring
  · rw [ofLocalHom_apply_of_mem _ _ hx, coe_ringHom_apply]
  · rw [ofLocalHom_apply_of_notMem _ _ hx]
    rw [mem_valuationSubring_iff, not_not] at hx
    exact hx.symm

private lemma sigma_ofLocalHom_right_inv {A B : ValuationSubring K}
    (hB : B = A) (g : B →+* L) (hg : IsLocalHom g) (f : A →+* L) (hf : IsLocalHom f)
    (hfg : ∀ x : B, g x = f ⟨x.val, hB ▸ x.property⟩) :
    (⟨B, ⟨g, hg⟩⟩ : Σ C : ValuationSubring K, { h : C →+* L // IsLocalHom h }) =
      ⟨A, ⟨f, hf⟩⟩ := by
  subst hB
  congr 1
  ext x
  exact hfg x

variable (K L) in
/-- Equivalence between valuation places $\varphi : K \to L \cup \{\infty\}$ and pairs $(A, f)$
consisting of a valuation subring $A \subseteq K$ and a local ring homomorphism $f : A \to L$. -/
noncomputable def equivSigmaLocalHom :
    ValuationPlace K L ≃ Σ A : ValuationSubring K, { f : A →+* L // IsLocalHom f } where
  toFun φ := ⟨φ.valuationSubring, ⟨φ.ringHom, inferInstance⟩⟩
  invFun p :=
    let _ : IsLocalHom p.2.val := p.2.property
    ofLocalHom p.1 p.2.val
  left_inv φ := ofLocalHom_ringHom φ
  right_inv := by
    rintro ⟨A, ⟨f, hf⟩⟩
    let _ : IsLocalHom f := hf
    exact sigma_ofLocalHom_right_inv (valuationSubring_ofLocalHom A f)
      (ofLocalHom A f).ringHom inferInstance f hf (ringHom_ofLocalHom_apply A f)

/-- Evaluation of `ValuationPlace.equivSigmaLocalHom` on a valuation place $\varphi$. -/
@[simp, grind =]
theorem equivSigmaLocalHom_apply (φ : ValuationPlace K L) :
    equivSigmaLocalHom K L φ = ⟨φ.valuationSubring, ⟨φ.ringHom, inferInstance⟩⟩ := by
  rfl

/-- Evaluation of the inverse of `ValuationPlace.equivSigmaLocalHom` on a pair $(A, f)$. -/
@[simp, grind =]
theorem equivSigmaLocalHom_symm_apply (A : ValuationSubring K) (f : A →+* L) (hf : IsLocalHom f) :
    (equivSigmaLocalHom K L).symm ⟨A, ⟨f, hf⟩⟩ =
      (let _ : IsLocalHom f := hf; ofLocalHom A f) := by
  rfl

/-- Two valuation places $\varphi_1 : K \to L_1 \cup \{\infty\}$ and
$\varphi_2 : K \to L_2 \cup \{\infty\}$ on the same source field $K$ are *equivalent* if they have
the same finite locus: $\forall x \in K,\; \varphi_1(x) \ne \infty \iff \varphi_2(x) \ne \infty$. -/
@[expose] def IsEquiv (φ₁ : ValuationPlace K L₁) (φ₂ : ValuationPlace K L₂) : Prop :=
  ∀ x : K, φ₁ x ≠ ⊤ ↔ φ₂ x ≠ ⊤

/-- Definitional unfolding of `ValuationPlace.IsEquiv`. -/
theorem isEquiv_def (φ₁ : ValuationPlace K L₁) (φ₂ : ValuationPlace K L₂) :
    φ₁.IsEquiv φ₂ = ∀ x : K, φ₁ x ≠ ⊤ ↔ φ₂ x ≠ ⊤ :=
  rfl

/-- Two valuation places on $K$ are equivalent if and only if their valuation subrings coincide. -/
@[simp, grind =]
theorem isEquiv_iff_valuationSubring_eq {φ₁ : ValuationPlace K L₁} {φ₂ : ValuationPlace K L₂} :
    φ₁.IsEquiv φ₂ ↔ φ₁.valuationSubring = φ₂.valuationSubring := by
  rw [isEquiv_def, SetLike.ext_iff]
  rfl

/-- Reflexivity of valuation-place equivalence. -/
@[refl]
theorem IsEquiv.refl (φ : ValuationPlace K L) : φ.IsEquiv φ :=
  fun _ ↦ Iff.rfl

/-- Symmetry of valuation-place equivalence across arbitrary target fields. -/
@[symm]
theorem IsEquiv.symm {φ₁ : ValuationPlace K L₁} {φ₂ : ValuationPlace K L₂}
    (h : φ₁.IsEquiv φ₂) : φ₂.IsEquiv φ₁ :=
  fun x ↦ (h x).symm

/-- Transitivity of valuation-place equivalence across arbitrary target fields. -/
@[trans]
theorem IsEquiv.trans {L₃ : Type*} [Field L₃] {φ₁ : ValuationPlace K L₁}
    {φ₂ : ValuationPlace K L₂} {φ₃ : ValuationPlace K L₃}
    (h₁₂ : φ₁.IsEquiv φ₂) (h₂₃ : φ₂.IsEquiv φ₃) : φ₁.IsEquiv φ₃ :=
  fun x ↦ (h₁₂ x).trans (h₂₃ x)

end Constructions

end ValuationPlace

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- The canonical residue place $\pi_A : K \to \kappa(A) \cup \{\infty\}$ of a valuation subring
$A \subseteq K$, extending `IsLocalRing.residue A : A →+* IsLocalRing.ResidueField A` by $\infty$
outside $A$. -/
noncomputable def residuePlace (A : ValuationSubring K) :
    ValuationPlace K (IsLocalRing.ResidueField A) :=
  ValuationPlace.ofLocalHom A (IsLocalRing.residue A)

/-- Definitional unfolding of `ValuationSubring.residuePlace`. -/
theorem residuePlace_def (A : ValuationSubring K) :
    A.residuePlace = ValuationPlace.ofLocalHom A (IsLocalRing.residue A) := by
  rfl

/-- The valuation subring of the canonical residue place `A.residuePlace` is $A$. -/
@[simp, grind =]
theorem valuationSubring_residuePlace (A : ValuationSubring K) :
    A.residuePlace.valuationSubring = A :=
  ValuationPlace.valuationSubring_ofLocalHom A (IsLocalRing.residue A)

/-- On $x \in A$, `A.residuePlace` evaluates to the residue class of $x$ in $\kappa(A)$. -/
@[simp, grind =]
theorem residuePlace_apply_of_mem (A : ValuationSubring K) {x : K} (hx : x ∈ A) :
    A.residuePlace x = (IsLocalRing.residue A ⟨x, hx⟩ : WithTop (IsLocalRing.ResidueField A)) :=
  ValuationPlace.ofLocalHom_apply_of_mem A (IsLocalRing.residue A) hx

/-- On $x \notin A$, `A.residuePlace` evaluates to $\infty$. -/
@[simp, grind =]
theorem residuePlace_apply_of_notMem (A : ValuationSubring K) {x : K} (hx : x ∉ A) :
    A.residuePlace x = ⊤ :=
  ValuationPlace.ofLocalHom_apply_of_notMem A (IsLocalRing.residue A) hx

end ValuationSubring

namespace ValuationPlace

section ResidueEquivAndComp

variable {K L M N : Type*} [Field K] [Field L] [Field M] [Field N]

/-- Every valuation place $\varphi : K \to L \cup \{\infty\}$ is equivalent to the canonical
residue place of its valuation subring $\mathcal{O}_\varphi$. -/
theorem isEquiv_residuePlace (φ : ValuationPlace K L) :
    φ.IsEquiv φ.valuationSubring.residuePlace := by
  rw [isEquiv_iff_valuationSubring_eq, ValuationSubring.valuationSubring_residuePlace]

/-! ### 4. Composition of valuation places -/

/-- The composite valuation place $\psi \circ \varphi : K \to M \cup \{\infty\}$ of
$\varphi : K \to L \cup \{\infty\}$ and $\psi : L \to M \cup \{\infty\}$, sending $x \in K$ to
$\infty$ if $\varphi(x) = \infty$ and to $\psi(y)$ if $\varphi(x) = y \in L$. -/
def comp (ψ : ValuationPlace L M) (φ : ValuationPlace K L) : ValuationPlace K M :=
  mk (fun x ↦ WithTop.recTopCoe (motive := fun _ ↦ WithTop M) ⊤ ψ (φ x))
    ⟨by
      dsimp only
      rw [φ.map_one, ← WithTop.coe_one, WithTop.recTopCoe_coe, ψ.map_one],
    fun x y a b hx hy ↦ by
      dsimp only at hx hy ⊢
      cases hφx : φ x using WithTop.recTopCoe with
      | top =>
        rw [hφx, WithTop.recTopCoe_top] at hx
        exact absurd hx WithTop.top_ne_coe
      | coe u =>
        cases hφy : φ y using WithTop.recTopCoe with
        | top =>
          rw [hφy, WithTop.recTopCoe_top] at hy
          exact absurd hy WithTop.top_ne_coe
        | coe v =>
          rw [hφx, WithTop.recTopCoe_coe] at hx
          rw [hφy, WithTop.recTopCoe_coe] at hy
          rw [φ.map_add_of_eq_coe hφx hφy, φ.map_mul_of_eq_coe hφx hφy,
            WithTop.recTopCoe_coe, WithTop.recTopCoe_coe]
          exact ⟨ψ.map_add_of_eq_coe hx hy, ψ.map_mul_of_eq_coe hx hy⟩,
    fun x hx ↦ by
      dsimp only at hx ⊢
      cases hφx : φ x using WithTop.recTopCoe with
      | top =>
        refine ⟨φ.ne_zero_of_eq_top hφx, ?_⟩
        rw [φ.map_inv_of_eq_top hφx, ← WithTop.coe_zero, WithTop.recTopCoe_coe, ψ.map_zero]
      | coe u =>
        rw [hφx, WithTop.recTopCoe_coe] at hx
        have hu0 : u ≠ 0 := ψ.ne_zero_of_eq_top hx
        have hx0 : x ≠ 0 := by
          rintro rfl
          rw [φ.map_zero, ← WithTop.coe_zero, WithTop.coe_inj] at hφx
          exact hu0 hφx.symm
        refine ⟨hx0, ?_⟩
        rw [φ.map_inv_of_eq_coe hφx hu0, WithTop.recTopCoe_coe, ψ.map_inv_of_eq_top hx]⟩

/-- Definitional piecewise formula for `ValuationPlace.comp`. -/
theorem comp_def (ψ : ValuationPlace L M) (φ : ValuationPlace K L) (x : K) :
    ψ.comp φ x = match φ x with | ⊤ => ⊤ | (y : L) => ψ y := by
  change WithTop.recTopCoe (motive := fun _ ↦ WithTop M) ⊤ ψ (φ x) = _
  cases φ x using WithTop.recTopCoe <;> rfl

/-- Agreement of `ValuationPlace.comp` with `Option.bind (φ x) ψ`. -/
theorem comp_eq_bind (ψ : ValuationPlace L M) (φ : ValuationPlace K L) (x : K) :
    ψ.comp φ x = Option.bind (φ x) ψ := by
  rw [comp_def]
  cases φ x using WithTop.recTopCoe <;> rfl

/-- If $\varphi(x) = \infty$, then $(\psi \circ \varphi)(x) = \infty$. -/
@[simp, grind =]
theorem comp_apply_of_eq_top (ψ : ValuationPlace L M) (φ : ValuationPlace K L) {x : K}
    (hx : φ x = ⊤) : ψ.comp φ x = ⊤ := by
  rw [comp_def, hx]

/-- If $\varphi(x) = y \in L$, then $(\psi \circ \varphi)(x) = \psi(y)$. -/
@[simp]
theorem comp_apply_of_eq_coe (ψ : ValuationPlace L M) (φ : ValuationPlace K L) {x : K} {y : L}
    (hx : φ x = y) : ψ.comp φ x = ψ y := by
  rw [comp_def, hx]

/-- Associativity $(\chi \circ \psi) \circ \varphi = \chi \circ (\psi \circ \varphi)$ of valuation
place composition. -/
theorem comp_assoc (χ : ValuationPlace M N) (ψ : ValuationPlace L M) (φ : ValuationPlace K L) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  ext x
  cases hφ : φ x using WithTop.recTopCoe with
  | top =>
    rw [comp_apply_of_eq_top (χ.comp ψ) φ hφ,
      comp_apply_of_eq_top χ (ψ.comp φ) (comp_apply_of_eq_top ψ φ hφ)]
  | coe y =>
    rw [comp_apply_of_eq_coe (χ.comp ψ) φ hφ]
    have h1 : ψ.comp φ x = ψ y := comp_apply_of_eq_coe ψ φ hφ
    cases hψ : ψ y using WithTop.recTopCoe with
    | top =>
      rw [comp_apply_of_eq_top χ ψ hψ, comp_apply_of_eq_top χ (ψ.comp φ) (h1.trans hψ)]
    | coe z =>
      rw [comp_apply_of_eq_coe χ ψ hψ, comp_apply_of_eq_coe χ (ψ.comp φ) (h1.trans hψ)]

/-- Left identity law $\mathrm{id}_L \circ \varphi = \varphi$ for valuation-place composition. -/
@[simp, grind =]
theorem id_comp (φ : ValuationPlace K L) : (ValuationPlace.id L).comp φ = φ := by
  ext x
  rw [comp_def]
  cases φ x using WithTop.recTopCoe <;> rfl

/-- Right identity law $\varphi \circ \mathrm{id}_K = \varphi$ for valuation-place composition. -/
@[simp, grind =]
theorem comp_id (φ : ValuationPlace K L) : φ.comp (ValuationPlace.id K) = φ := by
  ext x
  exact comp_apply_of_eq_coe φ (ValuationPlace.id K) (id_apply x)

/-- An element $x \in K$ belongs to the composite valuation subring
$\mathcal{O}_{\psi \circ \varphi}$ if and only if $x \in \mathcal{O}_\varphi$ and
$\varphi|_{\mathcal{O}_\varphi}(x) \in \mathcal{O}_\psi$. -/
theorem mem_valuationSubring_comp_iff (ψ : ValuationPlace L M) (φ : ValuationPlace K L) (x : K) :
    x ∈ (ψ.comp φ).valuationSubring ↔
      ∃ hx : x ∈ φ.valuationSubring, φ.ringHom ⟨x, hx⟩ ∈ ψ.valuationSubring := by
  rw [mem_valuationSubring_iff]
  constructor
  · intro hne
    have hx : x ∈ φ.valuationSubring := by
      rw [mem_valuationSubring_iff]
      intro htop
      exact hne (comp_apply_of_eq_top ψ φ htop)
    refine ⟨hx, ?_⟩
    rw [mem_valuationSubring_iff]
    rwa [comp_apply_of_eq_coe ψ φ (φ.coe_ringHom_apply ⟨x, hx⟩).symm] at hne
  · rintro ⟨hx, hψ⟩
    rw [comp_apply_of_eq_coe ψ φ (φ.coe_ringHom_apply ⟨x, hx⟩).symm]
    exact ψ.mem_valuationSubring_iff.mp hψ

/-- Composing a valuation place $\varphi$ with $\psi$ refines its valuation subring:
$\mathcal{O}_{\psi \circ \varphi} \le \mathcal{O}_\varphi$. -/
theorem valuationSubring_comp_le (ψ : ValuationPlace L M) (φ : ValuationPlace K L) :
    (ψ.comp φ).valuationSubring ≤ φ.valuationSubring :=
  fun x hx ↦ ((mem_valuationSubring_comp_iff ψ φ x).mp hx).1

end ResidueEquivAndComp

end ValuationPlace

/-! ### 5. Domain-authentic witnesses on `ℚ` and `RatFunc ℚ` -/

namespace ValuationPlace

/-- Positive witness for `IsValuationPlace` on $\mathbb{Q}$: the finite inclusion
`((↑) : ℚ → WithTop ℚ)` is a valuation place. -/
theorem isValuationPlace_coe_rat : IsValuationPlace ((↑) : ℚ → WithTop ℚ) :=
  (ValuationPlace.id ℚ).isValuationPlace

/-- Negative witness for `IsValuationPlace` on $\mathbb{Q}$: the constant zero map
`fun _ : ℚ ↦ (0 : WithTop ℚ)` is not a valuation place. -/
theorem not_isValuationPlace_zero_rat : ¬ IsValuationPlace (fun _ : ℚ ↦ (0 : WithTop ℚ)) :=
  fun h ↦ zero_ne_one h.1

/-- Negative witness for `IsValuationPlace` on $\mathbb{Q}$: the constant $\infty$ map
`fun _ : ℚ ↦ (⊤ : WithTop ℚ)` is not a valuation place. -/
theorem not_isValuationPlace_top_rat : ¬ IsValuationPlace (fun _ : ℚ ↦ (⊤ : WithTop ℚ)) :=
  fun h ↦ WithTop.top_ne_one h.1

/-- Positive witness on $\mathbb{Q}$: the identity place `ValuationPlace.id ℚ` has trivial
valuation subring `⊤`. -/
theorem valuationSubring_id_rat : (ValuationPlace.id ℚ).valuationSubring = ⊤ :=
  valuationSubring_id

/-- Nontrivial witness on $\mathbb{Q}(t)$: there exists a valuation subring $A$ of `RatFunc ℚ`
(realized by the degree valuation at infinity) whose canonical residue place has proper valuation
subring (`≠ ⊤`) and is not equivalent to `ValuationPlace.id (RatFunc ℚ)`. -/
theorem exists_residuePlace_not_isEquiv_id_ratFunc :
    ∃ A : ValuationSubring (RatFunc ℚ),
      A.residuePlace.valuationSubring ≠ ⊤ ∧
        ¬ A.residuePlace.IsEquiv (ValuationPlace.id (RatFunc ℚ)) := by
  classical
  refine ⟨(RatFunc.inftyValuation ℚ).valuationSubring, ?_, ?_⟩
  · rw [ValuationSubring.valuationSubring_residuePlace, ne_eq,
      Valuation.valuationSubring_eq_top_iff, not_not]
    exact inferInstance
  · rw [isEquiv_iff_valuationSubring_eq, ValuationSubring.valuationSubring_residuePlace,
      valuationSubring_id, Valuation.valuationSubring_eq_top_iff, not_not]
    exact inferInstance

end ValuationPlace
