module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice

/-!
# Georgescu–Iorgulescu Pseudo MV-Algebras, Minimal Axioms, and Equational Calculus

This module defines Georgescu–Iorgulescu pseudo MV-algebras (`PseudoMVAlgebra`), provides the
constructor from minimal equational axioms (`PseudoMVAlgebra.ofMinimalAxioms`), defines the
derived operations (`pMul`, `pPow`, `pImpL`, `pImpR`, `pSubL`, `pSubR`, `pNegEquiv`), and
establishes their foundational equational identities and De Morgan laws.

## Main declarations

- `PseudoMVAlgebra`, `PseudoMVAlgebra.ofMinimalAxioms`: Georgescu–Iorgulescu pseudo MV-algebras
  $(M, \oplus, (-)^-, (-)^\sim, 0, 1)$ extending `AddMonoid`, `DistribLattice`, `BoundedOrder`,
  and `One` via forgetful inheritance, together with a constructor building the induced order and
  distributive lattice from minimal equational axioms (A1)–(A8).
- `PseudoMVAlgebra.pNegL`, `PseudoMVAlgebra.pNegR`, `PseudoMVAlgebra.pNegEquiv`: left and right
  negations $x^-$ and $x^\sim$ with their bundled bijection $M \simeq M$.
- `PseudoMVAlgebra.pMul`, `PseudoMVAlgebra.pPow`, `PseudoMVAlgebra.pImpL`,
  `PseudoMVAlgebra.pImpR`, `PseudoMVAlgebra.pSubL`, `PseudoMVAlgebra.pSubR`: strong conjunction
  $x \odot y = (y^- \oplus x^-)^\sim = (y^\sim \oplus x^\sim)^-$, iterated multiplicative power
  $x^n$, left and right implications $x \to y = x^- \oplus y$ and
  $x \rightsquigarrow y = y \oplus x^\sim$, and left and right truncated subtractions, together
  with De Morgan, involution, monoid, excluded-middle, and non-contradiction identities.

## References

* Surdive Atamewoue Tsafack, Arnaud Fobasso Tchinda, Yuming Feng, Selestin Ndjeya, *A non
  commutative generalization BL-rings*, arXiv:2104.08907 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section PseudoMVAlgebraClass

/- Explicit universe level `u` is used so that pseudo MV-algebra category and representation
constructions over `Type u` remain in `Type u`. -/
universe u

/-- A *Georgescu–Iorgulescu pseudo MV-algebra* is an additive monoid $(M, \oplus, 0)$ equipped with
a top constant `1 : M` and two unary negations `pNegL` ($x^-$) and `pNegR` ($x^\sim$) satisfying
axioms (A1)–(A8), where $x \odot y = (y^- \oplus x^-)^\sim$, together with its compatible bounded
distributive lattice structure via forgetful inheritance (`x ≤ y ↔ pNegL x + y = 1`). -/
class PseudoMVAlgebra (M : Type u) extends AddMonoid M, DistribLattice M, BoundedOrder M, One M
    where
  /-- Left negation $x^-$ of a pseudo MV-algebra. -/
  pNegL : M → M
  /-- Right negation $x^\sim$ of a pseudo MV-algebra. -/
  pNegR : M → M
  /-- Right absorption by $1$ under $\oplus$ (axiom A3): $x \oplus 1 = 1$. -/
  add_one : ∀ x : M, x + 1 = 1
  /-- Left absorption by $1$ under $\oplus$ (axiom A3): $1 \oplus x = 1$. -/
  one_add : ∀ x : M, 1 + x = 1
  /-- Left negation of $1$ vanishes (axiom A4): $1^- = 0$. -/
  pNegL_one : pNegL 1 = 0
  /-- Right negation of $1$ vanishes (axiom A4): $1^\sim = 0$. -/
  pNegR_one : pNegR 1 = 0
  /-- De Morgan duality between the two negations (axiom A5):
  $(x^- \oplus y^-)^\sim = (x^\sim \oplus y^\sim)^-$. -/
  pNegR_pNegL_add : ∀ x y : M, pNegR (pNegL x + pNegL y) = pNegL (pNegR x + pNegR y)
  /-- First Łukasiewicz join symmetry (axiom A6):
  $x \oplus (x^\sim \odot y) = y \oplus (y^\sim \odot x)$. -/
  lukasiewicz_sup_comm : ∀ x y : M,
    x + pNegR (pNegL y + pNegL (pNegR x)) = y + pNegR (pNegL x + pNegL (pNegR y))
  /-- Łukasiewicz join bridge between left and right forms (axiom A6):
  $x \oplus (x^\sim \odot y) = (x \odot y^-) \oplus y$. -/
  lukasiewicz_sup_bridge : ∀ x y : M,
    x + pNegR (pNegL y + pNegL (pNegR x)) = pNegR (pNegL (pNegL y) + pNegL x) + y
  /-- Łukasiewicz meet symmetry (axiom A7):
  $x \odot (x^- \oplus y) = (x \oplus y^\sim) \odot y$. -/
  lukasiewicz_inf : ∀ x y : M,
    pNegR (pNegL (pNegL x + y) + pNegL x) = pNegR (pNegL y + pNegL (x + pNegR y))
  /-- Double negation cancellation $(x^-)^\sim = x$ (axiom A8). -/
  pNegR_pNegL : ∀ x : M, pNegR (pNegL x) = x
  /-- Compatibility of `⊥` with `0`. -/
  bot_eq_zero' : (⊥ : M) = 0 := by rfl
  /-- Compatibility of `⊤` with `1`. -/
  top_eq_one' : (⊤ : M) = 1 := by rfl
  /-- Compatibility of `≤` with the natural pseudo MV-algebra order: `x ≤ y ↔ x^- + y = 1`. -/
  le_iff_pNegL_add_eq_one : ∀ x y : M, x ≤ y ↔ pNegL x + y = 1 := by intros; rfl

export PseudoMVAlgebra (pNegL pNegR)

private lemma minimalAxioms_pNegL_pNegR {M : Type u} [AddMonoid M] [One M]
    (pNegL pNegR : M → M)
    (pNegL_one : pNegL 1 = 0)
    (pNegR_one : pNegR 1 = 0)
    (pNegR_pNegL_add : ∀ x y : M, pNegR (pNegL x + pNegL y) = pNegL (pNegR x + pNegR y))
    (pNegR_pNegL : ∀ x : M, pNegR (pNegL x) = x) (x : M) :
    pNegL (pNegR x) = x := by
  have h := pNegR_pNegL_add x 1
  rw [pNegL_one, pNegR_one, add_zero, add_zero, pNegR_pNegL] at h
  exact h.symm

private lemma minimalAxioms_pNegL_add_self {M : Type u} [AddMonoid M] [One M]
    (pNegL pNegR : M → M)
    (add_one : ∀ x : M, x + 1 = 1)
    (pNegL_one : pNegL 1 = 0)
    (pNegR_one : pNegR 1 = 0)
    (pNegR_pNegL_add : ∀ x y : M, pNegR (pNegL x + pNegL y) = pNegL (pNegR x + pNegR y))
    (lukasiewicz_sup_comm : ∀ x y : M,
      x + pNegR (pNegL y + pNegL (pNegR x)) = y + pNegR (pNegL x + pNegL (pNegR y)))
    (pNegR_pNegL : ∀ x : M, pNegR (pNegL x) = x) (x : M) :
    pNegL x + x = 1 := by
  have hpNegL_zero : pNegL 0 = 1 := by
    simpa [pNegR_one] using
      minimalAxioms_pNegL_pNegR pNegL pNegR pNegL_one pNegR_one pNegR_pNegL_add pNegR_pNegL 1
  have h := lukasiewicz_sup_comm (pNegL x) 1
  rwa [pNegR_pNegL, pNegL_one, zero_add, pNegR_pNegL, pNegR_one, hpNegL_zero, add_one,
    pNegR_one, add_zero] at h

private lemma minimalAxioms_order_core {M : Type u} [AddMonoid M] [One M]
    (pNegL pNegR : M → M)
    (add_one : ∀ x : M, x + 1 = 1)
    (one_add : ∀ x : M, 1 + x = 1)
    (pNegL_one : pNegL 1 = 0)
    (pNegR_one : pNegR 1 = 0)
    (pNegR_pNegL_add : ∀ x y : M, pNegR (pNegL x + pNegL y) = pNegL (pNegR x + pNegR y))
    (lukasiewicz_sup_comm : ∀ x y : M,
      x + pNegR (pNegL y + pNegL (pNegR x)) = y + pNegR (pNegL x + pNegL (pNegR y)))
    (lukasiewicz_sup_bridge : ∀ x y : M,
      x + pNegR (pNegL y + pNegL (pNegR x)) = pNegR (pNegL (pNegL y) + pNegL x) + y)
    (pNegR_pNegL : ∀ x : M, pNegR (pNegL x) = x) :
    (∀ x y : M, pNegL x + y = 1 ↔ ∃ w : M, x + w = y) ∧
    (∀ x y : M, y + pNegR x = 1 ↔ ∃ w : M, w + x = y) ∧
    (∀ x y : M, pNegL x + y = 1 ↔ y + pNegR x = 1) ∧
    (∀ {x y : M}, y + pNegR x = 1 → pNegR (pNegL (pNegL x) + pNegL y) + x = y) ∧
    (∀ {x₁ x₂ y₁ y₂ : M}, pNegL x₁ + x₂ = 1 → pNegL y₁ + y₂ = 1 →
      pNegL (x₁ + y₁) + (x₂ + y₂) = 1) ∧
    (∀ x y z : M, pNegL x + y = 1 → pNegL y + z = 1 → pNegL x + z = 1) ∧
    (∀ x y : M, pNegL x + y = 1 → pNegL y + x = 1 → x = y) := by
  let mul (x y : M) : M := pNegR (pNegL y + pNegL x)
  have hpNegL_pNegR : ∀ x : M, pNegL (pNegR x) = x :=
    minimalAxioms_pNegL_pNegR pNegL pNegR pNegL_one pNegR_one pNegR_pNegL_add pNegR_pNegL
  have hpNegL_add_self : ∀ x : M, pNegL x + x = 1 :=
    minimalAxioms_pNegL_add_self pNegL pNegR add_one pNegL_one pNegR_one pNegR_pNegL_add
      lukasiewicz_sup_comm pNegR_pNegL
  have hadd_pNegR_self (x : M) : x + pNegR x = 1 := by
    simpa [hpNegL_pNegR] using hpNegL_add_self (pNegR x)
  have luk_sup_right (x y : M) : mul x (pNegL y) + y = mul y (pNegL x) + x :=
    (lukasiewicz_sup_bridge x y).symm.trans
      ((lukasiewicz_sup_comm x y).trans (lukasiewicz_sup_bridge y x))
  have hcancel_left {x y : M} (h : pNegL x + y = 1) : x + mul (pNegR x) y = y := by
    have hm : mul (pNegR y) x = 0 := by
      change pNegR (pNegL x + pNegL (pNegR y)) = 0
      rw [hpNegL_pNegR, h, pNegR_one]
    have hl := lukasiewicz_sup_comm x y
    change x + mul (pNegR x) y = y + mul (pNegR y) x at hl
    rwa [hm, add_zero] at hl
  have hcancel_right {x y : M} (h : y + pNegR x = 1) : mul y (pNegL x) + x = y := by
    have hm : mul x (pNegL y) = 0 := by
      change pNegR (pNegL (pNegL y) + pNegL x) = 0
      rw [pNegR_pNegL_add, pNegR_pNegL, h, pNegL_one]
    have hl := luk_sup_right x y
    rw [hm, zero_add] at hl
    exact hl.symm
  have hle_iff_exists_right (x y : M) : pNegL x + y = 1 ↔ ∃ w : M, x + w = y := by
    refine ⟨fun h ↦ ⟨mul (pNegR x) y, hcancel_left h⟩, ?_⟩
    rintro ⟨w, rfl⟩
    rw [← add_assoc, hpNegL_add_self, one_add]
  have hle_iff_exists_left (x y : M) : y + pNegR x = 1 ↔ ∃ w : M, w + x = y := by
    refine ⟨fun h ↦ ⟨mul y (pNegL x), hcancel_right h⟩, ?_⟩
    rintro ⟨w, rfl⟩
    rw [add_assoc, hadd_pNegR_self, add_one]
  have hle_iff_pNegR (x y : M) : pNegL x + y = 1 ↔ y + pNegR x = 1 := by
    constructor <;> intro h
    · exact (hle_iff_exists_left x y).mpr ⟨mul y (pNegL x),
        ((lukasiewicz_sup_bridge y x).symm.trans (lukasiewicz_sup_comm x y).symm).trans
          (hcancel_left h)⟩
    · exact (hle_iff_exists_right x y).mpr ⟨mul (pNegR x) y,
        ((lukasiewicz_sup_comm x y).trans (lukasiewicz_sup_bridge y x)).trans (hcancel_right h)⟩
  have htrans (x y z : M) (hxy : pNegL x + y = 1) (hyz : pNegL y + z = 1) :
      pNegL x + z = 1 := by
    rcases (hle_iff_exists_right x y).mp hxy with ⟨u, rfl⟩
    rcases (hle_iff_exists_right _ z).mp hyz with ⟨v, rfl⟩
    exact (hle_iff_exists_right x _).mpr ⟨u + v, (add_assoc x u v).symm⟩
  have hantisymm (x y : M) (hxy : pNegL x + y = 1) (hyx : pNegL y + x = 1) : x = y :=
    ((hcancel_left hxy).symm.trans ((lukasiewicz_sup_comm x y).trans (hcancel_left hyx))).symm
  have hadd_mono {x₁ x₂ y₁ y₂ : M} (hx : pNegL x₁ + x₂ = 1) (hy : pNegL y₁ + y₂ = 1) :
      pNegL (x₁ + y₁) + (x₂ + y₂) = 1 := by
    rcases (hle_iff_exists_right x₁ x₂).mp hx with ⟨u, rfl⟩
    rcases (hle_iff_exists_left y₁ y₂).mp ((hle_iff_pNegR y₁ y₂).mp hy) with ⟨v, rfl⟩
    have hx' : pNegL (x₁ + y₁) + (x₁ + (v + y₁)) = 1 := by
      have hv : ∃ w : M, y₁ + w = v + y₁ := (hle_iff_exists_right y₁ (v + y₁)).mp
        ((hle_iff_pNegR y₁ (v + y₁)).mpr ((hle_iff_exists_left y₁ (v + y₁)).mpr ⟨v, rfl⟩))
      rcases hv with ⟨w, hw⟩
      rw [← hw, ← add_assoc x₁ y₁ w]
      exact (hle_iff_exists_right (x₁ + y₁) _).mpr ⟨w, rfl⟩
    have hy' : pNegL (x₁ + (v + y₁)) + (x₁ + u + (v + y₁)) = 1 := by
      rw [hle_iff_pNegR]
      exact (hle_iff_exists_left _ _).mpr
        ((hle_iff_exists_left x₁ (x₁ + u)).mp ((hle_iff_pNegR x₁ (x₁ + u)).mp
          ((hle_iff_exists_right x₁ (x₁ + u)).mpr ⟨u, rfl⟩)) |> fun ⟨z, hz⟩ ↦
            ⟨z, by rw [← add_assoc, hz]⟩)
    exact htrans _ _ _ hx' hy'
  exact ⟨hle_iff_exists_right, hle_iff_exists_left, hle_iff_pNegR, @hcancel_right, @hadd_mono,
    htrans, hantisymm⟩

private lemma minimalAxioms_lattice_laws {M : Type u} [AddMonoid M] [One M]
    (pNegL pNegR : M → M)
    (add_one : ∀ x : M, x + 1 = 1)
    (one_add : ∀ x : M, 1 + x = 1)
    (pNegL_one : pNegL 1 = 0)
    (pNegR_one : pNegR 1 = 0)
    (pNegR_pNegL_add : ∀ x y : M, pNegR (pNegL x + pNegL y) = pNegL (pNegR x + pNegR y))
    (lukasiewicz_sup_comm : ∀ x y : M,
      x + pNegR (pNegL y + pNegL (pNegR x)) = y + pNegR (pNegL x + pNegL (pNegR y)))
    (lukasiewicz_sup_bridge : ∀ x y : M,
      x + pNegR (pNegL y + pNegL (pNegR x)) = pNegR (pNegL (pNegL y) + pNegL x) + y)
    (lukasiewicz_inf : ∀ x y : M,
      pNegR (pNegL (pNegL x + y) + pNegL x) = pNegR (pNegL y + pNegL (x + pNegR y)))
    (pNegR_pNegL : ∀ x : M, pNegR (pNegL x) = x) :
    ∀ (mul supOp infOp : M → M → M),
      mul = (fun x y ↦ pNegR (pNegL y + pNegL x)) →
      supOp = (fun x y ↦ x + mul (pNegR x) y) →
      infOp = (fun x y ↦ mul x (pNegL x + y)) →
      (∀ x : M, pNegL x + x = 1) ∧
      (∀ x y z : M, pNegL x + y = 1 → pNegL y + z = 1 → pNegL x + z = 1) ∧
      (∀ x y : M, pNegL x + y = 1 → pNegL y + x = 1 → x = y) ∧
      (∀ x y : M, pNegL x + supOp x y = 1) ∧
      (∀ x y : M, pNegL y + supOp x y = 1) ∧
      (∀ x y z : M, pNegL x + z = 1 → pNegL y + z = 1 → pNegL (supOp x y) + z = 1) ∧
      (∀ x y : M, pNegL (infOp x y) + x = 1) ∧
      (∀ x y : M, pNegL (infOp x y) + y = 1) ∧
      (∀ z x y : M, pNegL z + x = 1 → pNegL z + y = 1 → pNegL z + infOp x y = 1) ∧
      (∀ a b c : M, pNegL (infOp a (supOp b c)) + supOp (infOp a b) (infOp a c) = 1) ∧
      (∀ x : M, pNegL 0 + x = 1) := by
  rintro _ _ _ rfl rfl rfl
  let mul (x y : M) : M := pNegR (pNegL y + pNegL x)
  let supOp (x y : M) : M := x + mul (pNegR x) y
  let infOp (x y : M) : M := mul x (pNegL x + y)
  have hpNegL_pNegR : ∀ x : M, pNegL (pNegR x) = x :=
    minimalAxioms_pNegL_pNegR pNegL pNegR pNegL_one pNegR_one pNegR_pNegL_add pNegR_pNegL
  have hpNegL_add_self : ∀ x : M, pNegL x + x = 1 :=
    minimalAxioms_pNegL_add_self pNegL pNegR add_one pNegL_one pNegR_one pNegR_pNegL_add
      lukasiewicz_sup_comm pNegR_pNegL
  rcases minimalAxioms_order_core pNegL pNegR add_one one_add pNegL_one pNegR_one
    pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge pNegR_pNegL with
    ⟨hle_iff_exists_right, hle_iff_exists_left, hle_iff_pNegR, hcancel_right, hadd_mono,
      htrans, hantisymm⟩
  have hpNegL_mul (x y : M) : pNegL (mul x y) = pNegL y + pNegL x := hpNegL_pNegR _
  have hpNegR_mul (x y : M) : pNegR (mul x y) = pNegR y + pNegR x := by
    change pNegR (pNegR (pNegL y + pNegL x)) = _; rw [pNegR_pNegL_add, pNegR_pNegL]
  have hpNegL_add (x y : M) : pNegL (x + y) = mul (pNegL y) (pNegL x) := by
    change pNegL (x + y) = pNegR (pNegL (pNegL x) + pNegL (pNegL y))
    rw [pNegR_pNegL_add, pNegR_pNegL, pNegR_pNegL]
  have hnegL_anti (x y : M) : pNegL (pNegL y) + pNegL x = 1 ↔ pNegL x + y = 1 := by
    rw [hle_iff_pNegR, pNegR_pNegL]
  have hnegR_anti (x y : M) : pNegL (pNegR y) + pNegR x = 1 ↔ pNegL x + y = 1 := by
    rw [hpNegL_pNegR, ← hle_iff_pNegR]
  have hres_left (x y z : M) : pNegL (mul x y) + z = 1 ↔ pNegL y + (pNegL x + z) = 1 := by
    rw [hpNegL_mul, add_assoc]
  have hres_right (x y z : M) : pNegL (mul x y) + z = 1 ↔ pNegL x + (z + pNegR y) = 1 := by
    rw [hle_iff_pNegR, hpNegR_mul, ← add_assoc, ← hle_iff_pNegR]
  have hinf_eq_negL_sup (x y : M) : infOp x y = pNegL (supOp (pNegR x) (pNegR y)) := by
    have h := lukasiewicz_inf x y
    change infOp x y = mul (x + pNegR y) y at h
    have hneg : pNegL (supOp (pNegR y) (pNegR x)) = mul (x + pNegR y) y := by
      change pNegL (pNegR y + mul (pNegR (pNegR y)) (pNegR x)) = _
      rw [hpNegL_add, hpNegL_mul, hpNegL_pNegR, hpNegL_pNegR, hpNegL_pNegR]
    rw [h, show supOp (pNegR x) (pNegR y) = supOp (pNegR y) (pNegR x) from
      lukasiewicz_sup_comm (pNegR x) (pNegR y), hneg]
  have hinf_comm (x y : M) : infOp x y = infOp y x := by
    rw [hinf_eq_negL_sup, hinf_eq_negL_sup]
    exact congr_arg pNegL (lukasiewicz_sup_comm (pNegR x) (pNegR y))
  have hle_sup_l (x y : M) : pNegL x + supOp x y = 1 :=
    (hle_iff_exists_right x _).mpr ⟨mul (pNegR x) y, rfl⟩
  have hle_sup_r (x y : M) : pNegL y + supOp x y = 1 := by
    rw [show supOp x y = supOp y x from lukasiewicz_sup_comm x y]; exact hle_sup_l y x
  have hsup_le (x y z : M) (hxz : pNegL x + z = 1) (hyz : pNegL y + z = 1) :
      pNegL (supOp x y) + z = 1 := by
    have hz : mul z (pNegL y) + y = z := hcancel_right ((hle_iff_pNegR y z).mp hyz)
    have h1 : pNegL (mul x (pNegL y)) + mul z (pNegL y) = 1 := by
      rw [← hnegL_anti, hpNegL_mul, hpNegL_mul]
      exact hadd_mono (hpNegL_add_self _) (by rwa [hnegL_anti])
    have h2 := hadd_mono h1 (hpNegL_add_self y)
    rwa [← lukasiewicz_sup_bridge x y, hz] at h2
  have hriesz_decomp (a b : M) : infOp a b + mul (pNegR a) b = b := by
    have hle : pNegL (mul (pNegR a) b) + b = 1 := by
      rw [hres_left, hpNegL_pNegR]
      exact (hle_iff_pNegR b (a + b)).mpr ((hle_iff_exists_left b (a + b)).mpr ⟨a, rfl⟩)
    have hc : mul b (pNegL (mul (pNegR a) b)) + mul (pNegR a) b = b :=
      hcancel_right ((hle_iff_pNegR _ b).mp hle)
    have hm : mul b (pNegL (mul (pNegR a) b)) = infOp b a := by
      change mul b (pNegL (mul (pNegR a) b)) = mul b (pNegL b + a)
      rw [hpNegL_mul, hpNegL_pNegR]
    rwa [hm, hinf_comm] at hc
  have hsup_mul_left (t u v : M) : supOp (mul t u) (mul t v) = mul t (supOp u v) := by
    apply hantisymm
    · refine hsup_le _ _ _ ?_ ?_
      · rw [hres_left]
        exact htrans _ _ _ (hle_sup_l u v) (by rw [← hres_left]; exact hpNegL_add_self _)
      · rw [hres_left]
        exact htrans _ _ _ (hle_sup_r u v) (by rw [← hres_left]; exact hpNegL_add_self _)
    · rw [hres_left]
      exact hsup_le _ _ _
        (by rw [← hres_left]; exact hle_sup_l (mul t u) (mul t v))
        (by rw [← hres_left]; exact hle_sup_r (mul t u) (mul t v))
  have hle_sup_inf (a b c : M) :
      pNegL (infOp a (supOp b c)) + supOp (infOp a b) (infOp a c) = 1 := by
    let w := supOp (infOp a b) (infOp a c)
    have hb : pNegL b + (w + mul (pNegR a) (supOp b c)) = 1 := by
      have hb2 : pNegL (mul (pNegR a) b) + mul (pNegR a) (supOp b c) = 1 := by
        rw [← hsup_mul_left]; exact hle_sup_l (mul (pNegR a) b) (mul (pNegR a) c)
      have hb' := hadd_mono (hle_sup_l (infOp a b) (infOp a c)) hb2
      rwa [hriesz_decomp a b] at hb'
    have hc : pNegL c + (w + mul (pNegR a) (supOp b c)) = 1 := by
      have hc2 : pNegL (mul (pNegR a) c) + mul (pNegR a) (supOp b c) = 1 := by
        rw [← hsup_mul_left]; exact hle_sup_r (mul (pNegR a) b) (mul (pNegR a) c)
      have hc' := hadd_mono (hle_sup_r (infOp a b) (infOp a c)) hc2
      rwa [hriesz_decomp a c] at hc'
    have hmul : pNegL (mul (supOp b c) (pNegL (mul (pNegR a) (supOp b c)))) + w = 1 := by
      have hbc := hsup_le _ _ _ hb hc; rwa [hres_right, pNegR_pNegL]
    have hident : mul (supOp b c) (pNegL (mul (pNegR a) (supOp b c))) = infOp a (supOp b c) := by
      dsimp only [infOp]; rw [hpNegL_mul, hpNegL_pNegR]; exact hinf_comm (supOp b c) a
    rwa [hident] at hmul
  have hinf_le_l (x y : M) : pNegL (infOp x y) + x = 1 := by
    rw [hinf_eq_negL_sup, ← hnegR_anti, pNegR_pNegL]; exact hle_sup_l (pNegR x) (pNegR y)
  have hinf_le_r (x y : M) : pNegL (infOp x y) + y = 1 := by
    rw [hinf_comm]; exact hinf_le_l y x
  have hle_inf (z x y : M) (hzx : pNegL z + x = 1) (hzy : pNegL z + y = 1) :
      pNegL z + infOp x y = 1 := by
    rw [hinf_eq_negL_sup, ← hnegR_anti, pNegR_pNegL]
    exact hsup_le _ _ _ (by rwa [hnegR_anti]) (by rwa [hnegR_anti])
  have hbot_le (x : M) : pNegL 0 + x = 1 := by
    have hpNegL_zero : pNegL 0 = 1 := by simpa [pNegR_one] using hpNegL_pNegR 1
    rw [hpNegL_zero, one_add]
  exact ⟨hpNegL_add_self, htrans, hantisymm, hle_sup_l, hle_sup_r, hsup_le, hinf_le_l,
    hinf_le_r, hle_inf, hle_sup_inf, hbot_le⟩

/-- Construct a `PseudoMVAlgebra M` from Georgescu–Iorgulescu's minimal equational axioms (A1)–(A8)
on an `AddMonoid M` with `One M`, equipping `M` with its canonical natural order
`x ≤ y ↔ pNegL x + y = 1`, bounded order (`⊥ = 0`, `⊤ = 1`), and distributive lattice structure
(`x ⊔ y = x + (x^~ ⊙ y)`, `x ⊓ y = x ⊙ (x^- + y)`). -/
@[instance_reducible]
def PseudoMVAlgebra.ofMinimalAxioms {M : Type u} [AddMonoid M] [One M]
    (pNegL pNegR : M → M)
    (add_one : ∀ x : M, x + 1 = 1)
    (one_add : ∀ x : M, 1 + x = 1)
    (pNegL_one : pNegL 1 = 0)
    (pNegR_one : pNegR 1 = 0)
    (pNegR_pNegL_add : ∀ x y : M, pNegR (pNegL x + pNegL y) = pNegL (pNegR x + pNegR y))
    (lukasiewicz_sup_comm : ∀ x y : M,
      x + pNegR (pNegL y + pNegL (pNegR x)) = y + pNegR (pNegL x + pNegL (pNegR y)))
    (lukasiewicz_sup_bridge : ∀ x y : M,
      x + pNegR (pNegL y + pNegL (pNegR x)) = pNegR (pNegL (pNegL y) + pNegL x) + y)
    (lukasiewicz_inf : ∀ x y : M,
      pNegR (pNegL (pNegL x + y) + pNegL x) = pNegR (pNegL y + pNegL (x + pNegR y)))
    (pNegR_pNegL : ∀ x : M, pNegR (pNegL x) = x) : PseudoMVAlgebra M :=
  let mul (x y : M) : M := pNegR (pNegL y + pNegL x)
  let supOp (x y : M) : M := x + mul (pNegR x) y
  let infOp (x y : M) : M := mul x (pNegL x + y)
  let latInst : Lattice M :=
    { le x y := pNegL x + y = 1
      sup := supOp
      inf := infOp
      le_refl x := by
        exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
          pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
          pNegR_pNegL mul supOp infOp rfl rfl rfl).1 x
      le_trans x y z hxy hyz := by
        exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
          pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
          pNegR_pNegL mul supOp infOp rfl rfl rfl).2.1 x y z hxy hyz
      le_antisymm x y hxy hyx := by
        exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
          pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
          pNegR_pNegL mul supOp infOp rfl rfl rfl).2.2.1 x y hxy hyx
      le_sup_left x y := by
        exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
          pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
          pNegR_pNegL mul supOp infOp rfl rfl rfl).2.2.2.1 x y
      le_sup_right x y := by
        exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
          pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
          pNegR_pNegL mul supOp infOp rfl rfl rfl).2.2.2.2.1 x y
      sup_le x y z hxz hyz := by
        exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
          pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
          pNegR_pNegL mul supOp infOp rfl rfl rfl).2.2.2.2.2.1 x y z hxz hyz
      inf_le_left x y := by
        exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
          pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
          pNegR_pNegL mul supOp infOp rfl rfl rfl).2.2.2.2.2.2.1 x y
      inf_le_right x y := by
        exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
          pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
          pNegR_pNegL mul supOp infOp rfl rfl rfl).2.2.2.2.2.2.2.1 x y
      le_inf z x y hzx hzy := by
        exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
          pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
          pNegR_pNegL mul supOp infOp rfl rfl rfl).2.2.2.2.2.2.2.2.1 z x y hzx hzy }
  let distInst : DistribLattice M :=
    @DistribLattice.ofInfSupLe M latInst (by
      intro a b c
      exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
        pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
        pNegR_pNegL mul supOp infOp rfl rfl rfl).2.2.2.2.2.2.2.2.2.1 a b c)
  { toDistribLattice := distInst
    top := 1
    bot := 0
    le_top x := add_one (pNegL x)
    bot_le x := by
      exact (minimalAxioms_lattice_laws pNegL pNegR add_one one_add pNegL_one pNegR_one
        pNegR_pNegL_add lukasiewicz_sup_comm lukasiewicz_sup_bridge lukasiewicz_inf
        pNegR_pNegL mul supOp infOp rfl rfl rfl).2.2.2.2.2.2.2.2.2.2 x
    pNegL := pNegL
    pNegR := pNegR
    add_one := add_one
    one_add := one_add
    pNegL_one := pNegL_one
    pNegR_one := pNegR_one
    pNegR_pNegL_add := pNegR_pNegL_add
    lukasiewicz_sup_comm := lukasiewicz_sup_comm
    lukasiewicz_sup_bridge := lukasiewicz_sup_bridge
    lukasiewicz_inf := lukasiewicz_inf
    pNegR_pNegL := pNegR_pNegL }

end PseudoMVAlgebraClass

section DerivedOperationsAndIdentities

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- Strong conjunction (Łukasiewicz product) $x \odot y = (y^- \oplus x^-)^\sim$ on a pseudo
MV-algebra. -/
def pMul (x y : M) : M :=
  pNegR (pNegL y + pNegL x)

/-- Iterated multiplicative power $x^n = x \odot \cdots \odot x$ ($x^0 = 1$,
$x^{n+1} = x^n \odot x$) on a pseudo MV-algebra. -/
def pPow (x : M) : ℕ → M
  | 0 => 1
  | n + 1 => pMul (pPow x n) x

/-- Left implication $x \to y = x^- \oplus y$ on a pseudo MV-algebra. -/
def pImpL (x y : M) : M :=
  pNegL x + y

/-- Right implication $x \rightsquigarrow y = y \oplus x^\sim$ on a pseudo MV-algebra. -/
def pImpR (x y : M) : M :=
  y + pNegR x

/-- Left truncated subtraction $x \ominus_l y = x \odot y^- = (y \oplus x^-)^\sim$. -/
def pSubL (x y : M) : M :=
  pMul x (pNegL y)

/-- Right truncated subtraction $x \ominus_r y = y^\sim \odot x = (x^- \oplus y^\sim)^\sim$. -/
def pSubR (x y : M) : M :=
  pMul (pNegR y) x

/-- Definitional unfolding of `pMul`. -/
lemma pMul_def (x y : M) : pMul x y = pNegR (pNegL y + pNegL x) := rfl

/-- Definitional unfolding of `pImpL`. -/
lemma pImpL_def (x y : M) : pImpL x y = pNegL x + y := rfl

/-- Definitional unfolding of `pImpR`. -/
lemma pImpR_def (x y : M) : pImpR x y = y + pNegR x := rfl

/-- Definitional unfolding of `pSubL`. -/
lemma pSubL_def (x y : M) : pSubL x y = pMul x (pNegL y) := rfl

/-- Definitional unfolding of `pSubR`. -/
lemma pSubR_def (x y : M) : pSubR x y = pMul (pNegR y) x := rfl

/-- Bottom element of a pseudo MV-algebra equals `0`. -/
@[simp] theorem bot_eq_zero : (⊥ : M) = 0 := PseudoMVAlgebra.bot_eq_zero'

/-- Top element of a pseudo MV-algebra equals `1`. -/
@[simp] theorem top_eq_one : (⊤ : M) = 1 := PseudoMVAlgebra.top_eq_one'

/-- Every element of a pseudo MV-algebra is nonnegative (`0 ≤ x`). -/
@[simp] theorem zero_le (x : M) : 0 ≤ x := bot_eq_zero (M := M) ▸ bot_le

/-- Every element of a pseudo MV-algebra is bounded above by `1` (`x ≤ 1`). -/
@[simp] theorem le_one (x : M) : x ≤ 1 := top_eq_one (M := M) ▸ le_top

/-- An element bounded above by `0` vanishes (`x ≤ 0 ↔ x = 0`). -/
@[simp]
theorem le_zero_iff (x : M) : x ≤ 0 ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm h (zero_le x), fun h ↦ h ▸ le_rfl⟩

/-- An element bounded below by `1` equals `1` (`1 ≤ x ↔ x = 1`). -/
@[simp]
theorem one_le_iff (x : M) : 1 ≤ x ↔ x = 1 :=
  ⟨fun h ↦ le_antisymm (le_one x) h, fun h ↦ h ▸ le_rfl⟩

/-- Right absorption of `1` under `⊕` (`x + 1 = 1`). -/
@[simp] theorem add_one_eq_one (x : M) : x + 1 = 1 := PseudoMVAlgebra.add_one x

/-- Left absorption of `1` under `⊕` (`1 + x = 1`). -/
@[simp] theorem one_add_eq_one (x : M) : 1 + x = 1 := PseudoMVAlgebra.one_add x

/-- Left negation of `1` is `0` (`1^- = 0`). -/
@[simp] theorem pNegL_one_eq_zero : pNegL (1 : M) = 0 := PseudoMVAlgebra.pNegL_one

/-- Right negation of `1` is `0` (`1^~ = 0`). -/
@[simp] theorem pNegR_one_eq_zero : pNegR (1 : M) = 0 := PseudoMVAlgebra.pNegR_one

/-- Double negation identity `(x^-)^~ = x`. -/
@[simp] theorem pNegR_pNegL_eq (x : M) : pNegR (pNegL x) = x := PseudoMVAlgebra.pNegR_pNegL x

/-- Dual double negation identity `(x^~)^- = x`. -/
@[simp]
theorem pNegL_pNegR_eq (x : M) : pNegL (pNegR x) = x := by
  have h := PseudoMVAlgebra.pNegR_pNegL_add x 1
  rw [pNegL_one_eq_zero, pNegR_one_eq_zero, add_zero, add_zero, pNegR_pNegL_eq] at h
  exact h.symm

/-- Right negation of `0` is `1` (`0^~ = 1`). -/
@[simp]
theorem pNegR_zero : pNegR (0 : M) = 1 := by
  simpa [pNegL_one_eq_zero] using pNegR_pNegL_eq (1 : M)

/-- Left negation of `0` is `1` (`0^- = 1`). -/
@[simp]
theorem pNegL_zero : pNegL (0 : M) = 1 := by
  simpa [pNegR_one_eq_zero] using pNegL_pNegR_eq (1 : M)

/-- Left negation `pNegL` is an involution-paired bijection (`pNegL x = pNegL y ↔ x = y`). -/
@[simp]
theorem pNegL_inj {x y : M} : pNegL x = pNegL y ↔ x = y :=
  ⟨fun h ↦ by rw [← pNegR_pNegL_eq x, ← pNegR_pNegL_eq y, h], fun h ↦ congr_arg pNegL h⟩

/-- Right negation `pNegR` is an involution-paired bijection (`pNegR x = pNegR y ↔ x = y`). -/
@[simp]
theorem pNegR_inj {x y : M} : pNegR x = pNegR y ↔ x = y :=
  ⟨fun h ↦ by rw [← pNegL_pNegR_eq x, ← pNegL_pNegR_eq y, h], fun h ↦ congr_arg pNegR h⟩

/-- Mutual inversion equivalence between `pNegL` and `pNegR`: in any pseudo MV-algebra `M`,
`pNegL x = y` holds if and only if `x = pNegR y`. -/
theorem pNegL_eq_iff_eq_pNegR {x y : M} : pNegL x = y ↔ x = pNegR y :=
  ⟨fun h ↦ by rw [← h, pNegR_pNegL_eq], fun h ↦ by rw [h, pNegL_pNegR_eq]⟩

variable (M) in
/-- Canonical bijection `M ≃ M` given by left negation `pNegL` with inverse `pNegR`. -/
def pNegEquiv : M ≃ M where
  toFun := pNegL
  invFun := pNegR
  left_inv := pNegR_pNegL_eq
  right_inv := pNegL_pNegR_eq

/-- Applying `pNegEquiv M` evaluates to left negation `pNegL`. -/
@[simp, grind =]
lemma pNegEquiv_apply (x : M) : pNegEquiv M x = pNegL x := rfl

/-- Applying `(pNegEquiv M).symm` evaluates to right negation `pNegR`. -/
@[simp, grind =]
lemma pNegEquiv_symm_apply (x : M) : (pNegEquiv M).symm x = pNegR x := rfl

/-- The underlying function of `pNegEquiv M` is `pNegL`. -/
lemma pNegEquiv_def : ⇑(pNegEquiv M) = (pNegL : M → M) := rfl

/-- The underlying function of `(pNegEquiv M).symm` is `pNegR`. -/
lemma pNegEquiv_symm_def : ⇑(pNegEquiv M).symm = (pNegR : M → M) := rfl

/-- Left negation `pNegL` on a pseudo MV-algebra `M` is bijective. -/
theorem pNegL_bijective : Function.Bijective (pNegL : M → M) :=
  (pNegEquiv M).bijective

/-- Right negation `pNegR` on a pseudo MV-algebra `M` is bijective. -/
theorem pNegR_bijective : Function.Bijective (pNegR : M → M) :=
  (pNegEquiv M).symm.bijective

/-- `pNegL x = 0` iff `x = 1`. -/
@[simp]
theorem pNegL_eq_zero_iff (x : M) : pNegL x = 0 ↔ x = 1 := by
  rw [← pNegL_one_eq_zero, pNegL_inj]

/-- `pNegR x = 0` iff `x = 1`. -/
@[simp]
theorem pNegR_eq_zero_iff (x : M) : pNegR x = 0 ↔ x = 1 := by
  rw [← pNegR_one_eq_zero, pNegR_inj]

/-- `pNegL x = 1` iff `x = 0`. -/
@[simp]
theorem pNegL_eq_one_iff (x : M) : pNegL x = 1 ↔ x = 0 := by
  rw [← pNegL_zero, pNegL_inj]

/-- `pNegR x = 1` iff `x = 0`. -/
@[simp]
theorem pNegR_eq_one_iff (x : M) : pNegR x = 1 ↔ x = 0 := by
  rw [← pNegR_zero, pNegR_inj]

/-- Alternative De Morgan expression for `pMul`: $x \odot y = (y^\sim \oplus x^\sim)^-$. -/
theorem pMul_eq_pNegL_add_pNegR (x y : M) :
    pMul x y = pNegL (pNegR y + pNegR x) :=
  PseudoMVAlgebra.pNegR_pNegL_add y x

/-- De Morgan law for left negation of `pMul`: $(x \odot y)^- = y^- \oplus x^-$. -/
@[simp] theorem pNegL_pMul (x y : M) : pNegL (pMul x y) = pNegL y + pNegL x := pNegL_pNegR_eq _

/-- De Morgan law for right negation of `pMul`: $(x \odot y)^\sim = y^\sim \oplus x^\sim$. -/
@[simp]
theorem pNegR_pMul (x y : M) : pNegR (pMul x y) = pNegR y + pNegR x := by
  rw [pMul_eq_pNegL_add_pNegR, pNegR_pNegL_eq]

/-- De Morgan law for left negation of `⊕`: $(x \oplus y)^- = y^- \odot x^-$. -/
theorem pNegL_add (x y : M) : pNegL (x + y) = pMul (pNegL y) (pNegL x) := by
  rw [pMul_eq_pNegL_add_pNegR, pNegR_pNegL_eq, pNegR_pNegL_eq]

/-- De Morgan law for right negation of `⊕`: $(x \oplus y)^\sim = y^\sim \odot x^\sim$. -/
theorem pNegR_add (x y : M) : pNegR (x + y) = pMul (pNegR y) (pNegR x) := by
  rw [pMul_def, pNegL_pNegR_eq, pNegL_pNegR_eq]

/-- Associativity of strong conjunction `pMul`: $(x \odot y) \odot z = x \odot (y \odot z)$. -/
theorem pMul_assoc (x y z : M) : pMul (pMul x y) z = pMul x (pMul y z) := by
  rw [← pNegL_inj, pNegL_pMul, pNegL_pMul, pNegL_pMul, pNegL_pMul, add_assoc]

/-- Right multiplicative identity `x ⊙ 1 = x`. -/
@[simp]
theorem pMul_one (x : M) : pMul x 1 = x := by
  rw [pMul_def, pNegL_one_eq_zero, zero_add, pNegR_pNegL_eq]

/-- Left multiplicative identity `1 ⊙ x = x`. -/
@[simp]
theorem one_pMul (x : M) : pMul 1 x = x := by
  rw [pMul_def, pNegL_one_eq_zero, add_zero, pNegR_pNegL_eq]

/-- Right multiplicative zero `x ⊙ 0 = 0`. -/
@[simp]
theorem pMul_zero (x : M) : pMul x 0 = 0 := by
  rw [pMul_def, pNegL_zero, one_add_eq_one, pNegR_one_eq_zero]

/-- Left multiplicative zero `0 ⊙ x = 0`. -/
@[simp]
theorem zero_pMul (x : M) : pMul 0 x = 0 := by
  rw [pMul_def, pNegL_zero, add_one_eq_one, pNegR_one_eq_zero]

/-- Left excluded middle `x^- ⊕ x = 1`. -/
@[simp]
theorem pNegL_add_self (x : M) : pNegL x + x = 1 :=
  (PseudoMVAlgebra.le_iff_pNegL_add_eq_one x x).mp le_rfl

/-- Right excluded middle `x ⊕ x^~ = 1`. -/
@[simp]
theorem add_pNegR_self (x : M) : x + pNegR x = 1 := by
  simpa [pNegL_pNegR_eq] using pNegL_add_self (pNegR x)

/-- Left non-contradiction `x ⊙ x^- = 0`. -/
@[simp]
theorem pMul_pNegL_self (x : M) : pMul x (pNegL x) = 0 := by
  rw [← pNegL_inj, pNegL_pMul, pNegL_add_self, pNegL_zero]

/-- Right non-contradiction `x^~ ⊙ x = 0`. -/
@[simp]
theorem pNegR_pMul_self (x : M) : pMul (pNegR x) x = 0 := by
  rw [← pNegR_inj, pNegR_pMul, add_pNegR_self, pNegR_zero]

end PseudoMVAlgebra

export PseudoMVAlgebra (pMul pPow pImpL pImpR pSubL pSubR)

end DerivedOperationsAndIdentities
