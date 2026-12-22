module

public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs

import PaperLib.Algebra.PseudoMVAlgebra.Interval

/-!
# Equational Calculus, Submultiplicativity, Homomorphism Transfer, and Products of Square Roots

This module develops the equational and order-theoretic calculus of square roots
(`PseudoMVAlgebra.IsSquareRoot`, `PseudoMVAlgebra.SquareRoot`) on Georgescu–Iorgulescu pseudo
MV-algebras (`PseudoMVAlgebra`), including join and arbitrary supremum preservation, the canonical
half-element $R(x) = r(x^\sim)^- = r(x^-)^\sim \le r(0)^-$, additive centrality of $r(0)$, the
diagonal conjunction identity $r(x \odot x) = x \sqcup r(0)$, the `List.TFAE` equivalence governing
multiplicative submultiplicativity and implication preservation, Boolean element and interval-image
characterizations, homomorphism congruence and surjective descent, and preservation under
isomorphisms, binary products, and dependent products.

## Main declarations

- `PseudoMVAlgebra.IsSquareRoot.apply_sup`, `PseudoMVAlgebra.SquareRoot.toLatticeHom`,
  `PseudoMVAlgebra.IsSquareRoot.isLUB_image`: preservation of finite joins and arbitrary existing
  suprema.
- `PseudoMVAlgebra.IsSquareRoot.pNegL_apply_pNegR_eq_pNegR_apply_pNegL`,
  `PseudoMVAlgebra.IsSquareRoot.add_apply_zero_comm`,
  `PseudoMVAlgebra.IsSquareRoot.pMul_pNegL_apply_zero_comm`,
  `PseudoMVAlgebra.IsSquareRoot.apply_pMul_self`,
  `PseudoMVAlgebra.IsSquareRoot.existsUnique_le_pNegL_apply_zero_and_add_self_eq`: canonical
  half-element $R(x) \le r(0)^-$ with $R(x) \oplus R(x) = x$ and $R(x) \oplus r(0) = r(x)$,
  additive centrality $x \oplus r(0) = r(0) \oplus x$, diagonal formula
  $r(x \odot x) = (r(x) \odot r(x)) \sqcup r(0) = x \sqcup r(0)$, and uniqueness of $R(x)$.
- `PseudoMVAlgebra.IsSquareRoot.implication_pMul_tfae`,
  `PseudoMVAlgebra.IsSquareRoot.isBooleanElement_tfae`,
  `PseudoMVAlgebra.IsSquareRoot.isBooleanElement_pMul_pNegL_apply_zero`,
  `PseudoMVAlgebra.IsSquareRoot.image_icc`,
  `PseudoMVAlgebra.IsSquareRoot.range_eq_icc`: submultiplicativity/implication `List.TFAE`,
  Boolean element characterization $x \in \mathcal{B}(M) \iff r(x) = x \oplus r(0)$, Boolean
  idempotence of $r(0)^- \odot r(0)^-$, and interval image $r([a, b]) = [r(a), r(b)]$.
- `PseudoMVAlgebra.IsSquareRoot.map_apply_eq_iff`, `PseudoMVAlgebra.IsSquareRoot.map_congr`,
  `PseudoMVAlgebra.descendSquareRootMap`,
  `PseudoMVAlgebra.IsSquareRoot.isSquareRoot_descendSquareRootMap`,
  `PseudoMVEquiv.conjSquareRoot`, `Prod.isSquareRoot_prod_iff`, `Pi.isSquareRoot_pi_iff`:
  intertwining criterion, surjective homomorphism descent (covering all normal-ideal quotients and
  projections), isomorphism conjugation, and binary/dependent product characterizations.

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots I. Strict Square Roots*, arXiv:2306.04623 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section SquareRootHalfAndCentrality

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

private lemma le_of_add_le_add_right_of_le_pNegL {a b c : M} (ha : a ≤ pNegL c) (hb : b ≤ pNegL c)
    (h : a + c ≤ b + c) : a ≤ b := by
  have ha' : IsPartialAddDefined a c := (isPartialAddDefined_iff_le_pNegL a c).mpr ha
  have hb' : IsPartialAddDefined b c := (isPartialAddDefined_iff_le_pNegL b c).mpr hb
  calc
    a = pMul (a + c) (pNegL c) := (pMul_add_pNegL_of_isPartialAddDefined ha').symm
    _ ≤ pMul (b + c) (pNegL c) := pMul_mono h le_rfl
    _ = b := pMul_add_pNegL_of_isPartialAddDefined hb'

/-- Every square root preserves binary joins: `r(x ⊔ y) = r(x) ⊔ r(y)`. -/
theorem IsSquareRoot.apply_sup {r : M → M} (hr : IsSquareRoot r) (x y : M) :
    r (x ⊔ y) = r x ⊔ r y := by
  have hw := hr.isWeakSquareRoot
  have h1 : pNegL (r (x ⊔ y)) ≤ pNegL (r 0) :=
    (pNegL_le_pNegL_iff _ _).mpr (hw.apply_zero_le (x ⊔ y))
  have h2 : pNegL (r x ⊔ r y) ≤ pNegL (r 0) :=
    (pNegL_le_pNegL_iff _ _).mpr ((hw.apply_zero_le x).trans le_sup_left)
  have heq : pNegL (r (x ⊔ y)) + r 0 = pNegL (r x ⊔ r y) + r 0 := by
    calc
      pNegL (r (x ⊔ y)) + r 0 = r (pNegL (x ⊔ y)) := by
        rw [← pImpL_def, hr.apply_pNegL]
      _ = r (pNegL x ⊓ pNegL y) := by rw [pNegL_sup]
      _ = r (pNegL x) ⊓ r (pNegL y) := hw.apply_inf _ _
      _ = (pNegL (r x) + r 0) ⊓ (pNegL (r y) + r 0) := by
        rw [hr.apply_pNegL, hr.apply_pNegL, pImpL_def, pImpL_def]
      _ = (pNegL (r x) ⊓ pNegL (r y)) + r 0 := (inf_add_pMV _ _ _).symm
      _ = pNegL (r x ⊔ r y) + r 0 := by rw [← pNegL_sup]
  have hp : pNegL (r (x ⊔ y)) = pNegL (r x ⊔ r y) :=
    le_antisymm (le_of_add_le_add_right_of_le_pNegL h1 h2 heq.le)
      (le_of_add_le_add_right_of_le_pNegL h2 h1 heq.ge)
  exact pNegL_inj.mp hp

/-- Canonical `LatticeHom` bundled from `s : SquareRoot M`. -/
def SquareRoot.toLatticeHom (s : SquareRoot M) : LatticeHom M M where
  toFun := s
  map_sup' := s.isSquareRoot.apply_sup
  map_inf' := s.isWeakSquareRoot.apply_inf

/-- Evaluation of `s.toLatticeHom` agrees with `s`. -/
@[simp, grind =]
lemma SquareRoot.toLatticeHom_apply (s : SquareRoot M) (x : M) : s.toLatticeHom x = s x :=
  rfl

/-- Underlying function of `s.toLatticeHom` is `⇑s`. -/
lemma SquareRoot.toLatticeHom_def (s : SquareRoot M) : ⇑s.toLatticeHom = ⇑s :=
  rfl

/-- Left decomposition `r(x^~)^- + r(0) = r(x)` for any square root `r`. -/
theorem IsSquareRoot.pNegL_apply_pNegR_add_apply_zero {r : M → M} (hr : IsSquareRoot r) (x : M) :
    pNegL (r (pNegR x)) + r 0 = r x := by
  simpa only [pNegL_pNegR_eq, pImpL_def] using (hr.apply_pNegL (pNegR x)).symm

/-- Right decomposition `r(0) + r(x^-)^~ = r(x)` for any square root `r`. -/
theorem IsSquareRoot.apply_zero_add_pNegR_apply_pNegL {r : M → M} (hr : IsSquareRoot r) (x : M) :
    r 0 + pNegR (r (pNegL x)) = r x := by
  simpa only [pNegR_pNegL_eq, pImpR_def] using (hr.apply_pNegR (pNegL x)).symm

/-- Double sum identity `r(x^~)^- + r(x^~)^- = x` for any square root `r`. -/
theorem IsSquareRoot.add_self_pNegL_apply_pNegR {r : M → M} (hr : IsSquareRoot r) (x : M) :
    pNegL (r (pNegR x)) + pNegL (r (pNegR x)) = x := by
  rw [← pNegL_pMul, hr.pMul_self (pNegR x), pNegL_pNegR_eq]

/-- Dual double sum identity `r(x^-)^~ + r(x^-)^~ = x` for any square root `r`. -/
theorem IsSquareRoot.add_self_pNegR_apply_pNegL {r : M → M} (hr : IsSquareRoot r) (x : M) :
    pNegR (r (pNegL x)) + pNegR (r (pNegL x)) = x := by
  rw [← pNegR_pMul, hr.pMul_self (pNegL x), pNegR_pNegL_eq]

/-- Sub-half bound `x ≤ u + u → r(x^~)^- ≤ u` for any square root `r`. -/
theorem IsSquareRoot.pNegL_apply_pNegR_le_of_le_add_self {r : M → M} (hr : IsSquareRoot r)
    {x u : M} (h : x ≤ u + u) : pNegL (r (pNegR x)) ≤ u := by
  have hm : pMul (pNegR u) (pNegR u) ≤ pNegR x := by
    rw [← pNegR_add]
    exact (pNegR_le_pNegR_iff x (u + u)).mpr h
  simpa only [pNegL_pNegR_eq] using (pNegL_le_pNegL_iff _ _).mpr (hr.le_of_pMul_self_le hm)

/-- Dual sub-half bound `x ≤ u + u → r(x^-)^~ ≤ u` for any square root `r`. -/
theorem IsSquareRoot.pNegR_apply_pNegL_le_of_le_add_self {r : M → M} (hr : IsSquareRoot r)
    {x u : M} (h : x ≤ u + u) : pNegR (r (pNegL x)) ≤ u := by
  have hm : pMul (pNegL u) (pNegL u) ≤ pNegL x := by
    rw [← pNegL_add]
    exact (pNegL_le_pNegL_iff x (u + u)).mpr h
  simpa only [pNegR_pNegL_eq] using (pNegR_le_pNegR_iff _ _).mpr (hr.le_of_pMul_self_le hm)

/-- Coincidence of the two half-element expressions: `r(x^~)^- = r(x^-)^~` for all `x : M`. -/
theorem IsSquareRoot.pNegL_apply_pNegR_eq_pNegR_apply_pNegL {r : M → M} (hr : IsSquareRoot r)
    (x : M) : pNegL (r (pNegR x)) = pNegR (r (pNegL x)) :=
  le_antisymm
    (hr.pNegL_apply_pNegR_le_of_le_add_self (hr.add_self_pNegR_apply_pNegL x).ge)
    (hr.pNegR_apply_pNegL_le_of_le_add_self (hr.add_self_pNegL_apply_pNegR x).ge)

/-- For any square root `r` and `x : M`, the canonical half-element satisfies
`r(x^~)^- ≤ r(0)^-`. -/
theorem IsSquareRoot.pNegL_apply_pNegR_le_pNegL_apply_zero {r : M → M} (hr : IsSquareRoot r)
    (x : M) : pNegL (r (pNegR x)) ≤ pNegL (r 0) :=
  (pNegL_le_pNegL_iff _ _).mpr (hr.isWeakSquareRoot.apply_zero_le (pNegR x))

/-- Multiplicative expression `r(x^~)^- = r(x) ⊙ r(0)^-` for the canonical half-element of any
square root `r`. -/
theorem IsSquareRoot.pNegL_apply_pNegR_eq_pMul {r : M → M} (hr : IsSquareRoot r) (x : M) :
    pNegL (r (pNegR x)) = pMul (r x) (pNegL (r 0)) := by
  have h1 := hr.pNegL_apply_pNegR_le_pNegL_apply_zero x
  have h2 : pMul (r x) (pNegL (r 0)) ≤ pNegL (r 0) := pMul_le_right _ _
  have heq : pNegL (r (pNegR x)) + r 0 = pMul (r x) (pNegL (r 0)) + r 0 :=
    (hr.pNegL_apply_pNegR_add_apply_zero x).trans
      (pMul_pNegL_add_of_le (hr.isWeakSquareRoot.apply_zero_le x)).symm
  exact le_antisymm (le_of_add_le_add_right_of_le_pNegL h1 h2 heq.le)
    (le_of_add_le_add_right_of_le_pNegL h2 h1 heq.ge)

/-- Uniqueness of `R(x) ≤ r(0)^-` satisfying `R(x) + r(0) = r(x)`. -/
theorem IsSquareRoot.existsUnique_le_pNegL_apply_zero_and_add_apply_zero_eq {r : M → M}
    (hr : IsSquareRoot r) (x : M) :
    ∃! u : M, u ≤ pNegL (r 0) ∧ u + r 0 = r x := by
  refine ⟨pNegL (r (pNegR x)),
    ⟨hr.pNegL_apply_pNegR_le_pNegL_apply_zero x, hr.pNegL_apply_pNegR_add_apply_zero x⟩, ?_⟩
  rintro y ⟨hy, hyr⟩
  have h1 := hr.pNegL_apply_pNegR_le_pNegL_apply_zero x
  have heq := hyr.trans (hr.pNegL_apply_pNegR_add_apply_zero x).symm
  exact le_antisymm (le_of_add_le_add_right_of_le_pNegL hy h1 heq.le)
    (le_of_add_le_add_right_of_le_pNegL h1 hy heq.ge)

/-- Additive centrality of `r 0`: for any square root `r` on `M` and all `x : M`,
`x + r 0 = r 0 + x`. -/
theorem IsSquareRoot.add_apply_zero_comm {r : M → M} (hr : IsSquareRoot r) (x : M) :
    x + r 0 = r 0 + x := by
  let u := pNegL (r (pNegR x))
  have hu : u + r 0 = r 0 + u :=
    (hr.pNegL_apply_pNegR_add_apply_zero x).trans
      ((hr.apply_zero_add_pNegR_apply_pNegL x).symm.trans
        (congr_arg (r 0 + ·) (hr.pNegL_apply_pNegR_eq_pNegR_apply_pNegL x).symm))
  have hx : u + u = x := hr.add_self_pNegL_apply_pNegR x
  calc
    x + r 0 = (u + u) + r 0 := by rw [hx]
    _ = u + (u + r 0) := add_assoc u u (r 0)
    _ = u + (r 0 + u) := by rw [hu]
    _ = (u + r 0) + u := (add_assoc u (r 0) u).symm
    _ = (r 0 + u) + u := by rw [hu]
    _ = r 0 + (u + u) := add_assoc (r 0) u u
    _ = r 0 + x := by rw [hx]

/-- Multiplicative centrality of `r(0)^-`: `r(0)^- ⊙ x = x ⊙ r(0)^-` for all `x : M`. -/
theorem IsSquareRoot.pMul_pNegL_apply_zero_comm {r : M → M} (hr : IsSquareRoot r) (x : M) :
    pMul (pNegL (r 0)) x = pMul x (pNegL (r 0)) := by
  apply pNegL_inj.mp
  rw [pNegL_pMul, pNegL_pMul, hr.isWeakSquareRoot.pNegL_apply_zero_eq_pNegR, pNegL_pNegR_eq]
  exact hr.add_apply_zero_comm (pNegL x)

/-- Universal upper bound `r x ≤ x + r 0` for any square root `r`. -/
theorem IsSquareRoot.apply_le_add_apply_zero {r : M → M} (hr : IsSquareRoot r) (x : M) :
    r x ≤ x + r 0 := by
  rw [← hr.pNegL_apply_pNegR_add_apply_zero x]
  refine add_mono ?_ le_rfl
  exact (le_add_right _ _).trans_eq (hr.add_self_pNegL_apply_pNegR x)

/-- Subadditive shift bound `r (a + d) ≤ r a + d` for all `a, d : M`. -/
theorem IsSquareRoot.apply_add_le_add_right {r : M → M} (hr : IsSquareRoot r) (a d : M) :
    r (a + d) ≤ r a + d := by
  let u := pNegL (r (pNegR a))
  have had : a + d ≤ (u + d) + (u + d) := by
    calc
      a + d = (u + u) + d := by rw [hr.add_self_pNegL_apply_pNegR a]
      _ = (u + 0) + (u + d) := by rw [add_zero, add_assoc]
      _ ≤ (u + d) + (u + d) := add_mono (add_mono le_rfl (zero_le d)) le_rfl
  have hle : pNegL (r (pNegR (a + d))) ≤ u + d := hr.pNegL_apply_pNegR_le_of_le_add_self had
  calc
    r (a + d) = pNegL (r (pNegR (a + d))) + r 0 := (hr.pNegL_apply_pNegR_add_apply_zero _).symm
    _ ≤ (u + d) + r 0 := add_mono hle le_rfl
    _ = u + (d + r 0) := add_assoc u d (r 0)
    _ = u + (r 0 + d) := by rw [hr.add_apply_zero_comm d]
    _ = (u + r 0) + d := (add_assoc u (r 0) d).symm
    _ = r a + d := by rw [hr.pNegL_apply_pNegR_add_apply_zero a]

end PseudoMVAlgebra

end SquareRootHalfAndCentrality

section SquareRootConjunctionAndSubmultiplicativity

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

private lemma pMul_add_apply_zero_self_le {r : M → M} (hr : IsSquareRoot r) {w : M}
    (hw : w ≤ pNegL (r 0)) : pMul (w + r 0) (w + r 0) ≤ w + w := by
  rw [pMul_le_iff_le_pImpL, pImpL_def, pNegL_add, ← add_assoc, pMul_pNegL_add_of_le hw]
  exact (hr.add_apply_zero_comm w).trans_le
    (add_mono hr.isWeakSquareRoot.apply_zero_le_pNegL le_rfl)

/-- For any square root `r` and `z : M` with `r 0 ≤ z`, one has `r(z ⊙ z) = z`. -/
theorem IsSquareRoot.apply_pMul_self_of_apply_zero_le {r : M → M} (hr : IsSquareRoot r) {z : M}
    (hz : r 0 ≤ z) : r (pMul z z) = z := by
  have hw := hr.isWeakSquareRoot
  refine le_antisymm ?_ (hw.le_apply_pMul_self z)
  have h1 : pNegL z ≤ pNegL (r 0) := (pNegL_le_pNegL_iff _ _).mpr hz
  have h2 : pNegL (r (pMul z z)) ≤ pNegL (r 0) :=
    (pNegL_le_pNegL_iff _ _).mpr (hw.apply_zero_le _)
  have hadd : pNegL z + r 0 ≤ pNegL (r (pMul z z)) + r 0 := by
    rw [← pImpL_def (r (pMul z z)) (r 0), ← hr.apply_pNegL, pNegL_pMul]
    exact hr.le_of_pMul_self_le (pMul_add_apply_zero_self_le hr h1)
  have hp : pNegL z ≤ pNegL (r (pMul z z)) := le_of_add_le_add_right_of_le_pNegL h1 h2 hadd
  exact (pNegL_le_pNegL_iff _ _).mp hp

/-- Diagonal conjunction formula: for any square root `r` and `x : M`,
`r(x ⊙ x) = x ⊔ r(0)`. -/
theorem IsSquareRoot.apply_pMul_self_eq_sup {r : M → M} (hr : IsSquareRoot r) (x : M) :
    r (pMul x x) = x ⊔ r 0 := by
  rw [← hr.isWeakSquareRoot.pMul_sup_apply_zero_self x]
  exact hr.apply_pMul_self_of_apply_zero_le le_sup_right

/-- Diagonal conjunction formula in terms of `r x`:
`r(x ⊙ x) = (r(x) ⊙ r(x)) ⊔ r(0)`. -/
theorem IsSquareRoot.apply_pMul_self {r : M → M} (hr : IsSquareRoot r) (x : M) :
    r (pMul x x) = pMul (r x) (r x) ⊔ r 0 := by
  rw [hr.pMul_self x, hr.apply_pMul_self_eq_sup x]

/-- For every `u ≤ r(0)^-`, one has `r(u + u) = u + r(0)`. -/
theorem IsSquareRoot.apply_add_self_of_le_pNegL_apply_zero {r : M → M} (hr : IsSquareRoot r)
    {u : M} (hu : u ≤ pNegL (r 0)) : r (u + u) = u + r 0 := by
  have hz : r 0 ≤ pNegR u := (le_pNegL_iff_le_pNegR u (r 0)).mp hu
  have hhalf : pNegL (r (pNegR (u + u))) = u := by
    rw [pNegR_add, hr.apply_pMul_self_of_apply_zero_le hz, pNegL_pNegR_eq]
  rw [← hr.pNegL_apply_pNegR_add_apply_zero (u + u), hhalf]

/-- For any square root `r` and `u ≤ r(0)^-`, one has `(u + r(0)) ⊙ (u + r(0)) = u + u`. -/
theorem IsSquareRoot.pMul_add_apply_zero_self_of_le_pNegL_apply_zero {r : M → M}
    (hr : IsSquareRoot r) {u : M} (hu : u ≤ pNegL (r 0)) :
    pMul (u + r 0) (u + r 0) = u + u := by
  rw [← hr.apply_add_self_of_le_pNegL_apply_zero hu, hr.pMul_self]

/-- Uniqueness of the half-element `R(x) ≤ r(0)^-` satisfying `R(x) + R(x) = x`. -/
theorem IsSquareRoot.existsUnique_le_pNegL_apply_zero_and_add_self_eq {r : M → M}
    (hr : IsSquareRoot r) (x : M) :
    ∃! u : M, u ≤ pNegL (r 0) ∧ u + u = x := by
  refine ⟨pNegL (r (pNegR x)),
    ⟨hr.pNegL_apply_pNegR_le_pNegL_apply_zero x, hr.add_self_pNegL_apply_pNegR x⟩, ?_⟩
  rintro y ⟨hy, hyx⟩
  have hry : r x = y + r 0 := by
    rw [← hyx, hr.apply_add_self_of_le_pNegL_apply_zero hy]
  exact (hr.existsUnique_le_pNegL_apply_zero_and_add_apply_zero_eq x).unique
    ⟨hy, hry.symm⟩
    ⟨hr.pNegL_apply_pNegR_le_pNegL_apply_zero x, hr.pNegL_apply_pNegR_add_apply_zero x⟩

/-- Pointwise equivalence between left implication sub-preservation and conjunction upper bound:
`r(x) → r(y) ≤ r(x → y) ↔ r(y^~ ⊙ x) ≤ (r(y^~) ⊙ r(x)) ⊔ r(0)`. -/
theorem IsSquareRoot.pImpL_le_apply_pImpL_iff {r : M → M} (hr : IsSquareRoot r) (x y : M) :
    pImpL (r x) (r y) ≤ r (pImpL x y) ↔
      r (pMul (pNegR y) x) ≤ pMul (r (pNegR y)) (r x) ⊔ r 0 := by
  have hw := hr.isWeakSquareRoot
  have hlhs : pImpL (r x) (r y) = pNegL (pMul (r (pNegR y)) (r x) ⊔ r 0) + r 0 := by
    rw [pNegL_sup, inf_add_pMV, pNegL_add_self, inf_eq_left.mpr (le_one _), pNegL_pMul,
      add_assoc, hr.pNegL_apply_pNegR_add_apply_zero y, pImpL_def]
  have hrhs : r (pImpL x y) = pNegL (r (pMul (pNegR y) x)) + r 0 := by
    have hp : pImpL x y = pNegL (pMul (pNegR y) x) := by
      rw [pNegL_pMul, pNegL_pNegR_eq, pImpL_def]
    rw [hp, hr.apply_pNegL, pImpL_def]
  have h1 : pNegL (pMul (r (pNegR y)) (r x) ⊔ r 0) ≤ pNegL (r 0) :=
    (pNegL_le_pNegL_iff _ _).mpr le_sup_right
  have h2 : pNegL (r (pMul (pNegR y) x)) ≤ pNegL (r 0) :=
    (pNegL_le_pNegL_iff _ _).mpr (hw.apply_zero_le _)
  rw [hlhs, hrhs]
  refine ⟨fun h ↦ (pNegL_le_pNegL_iff _ _).mp (le_of_add_le_add_right_of_le_pNegL h1 h2 h),
    fun h ↦ add_mono ((pNegL_le_pNegL_iff _ _).mpr h) le_rfl⟩

/-- Pointwise equivalence between right implication sub-preservation and conjunction upper bound:
`r(x) ⇝ r(y) ≤ r(x ⇝ y) ↔ r(x ⊙ y^-) ≤ (r(x) ⊙ r(y^-)) ⊔ r(0)`. -/
theorem IsSquareRoot.pImpR_le_apply_pImpR_iff {r : M → M} (hr : IsSquareRoot r) (x y : M) :
    pImpR (r x) (r y) ≤ r (pImpR x y) ↔
      r (pMul x (pNegL y)) ≤ pMul (r x) (r (pNegL y)) ⊔ r 0 := by
  have hop : IsSquareRoot (fun z : Mᵃᵒᵖ ↦ AddOpposite.op (r z.unop)) :=
    (AddOpposite.isSquareRoot_iff r).mpr hr
  have hopImp (a b : M) : (pImpL (AddOpposite.op a) (AddOpposite.op b)).unop = pImpR a b := by
    rw [pImpL_def, AddOpposite.unop_add, AddOpposite.unop_pNegL, AddOpposite.unop_op,
      AddOpposite.unop_op, pImpR_def]
  have h := hop.pImpL_le_apply_pImpL_iff (AddOpposite.op x) (AddOpposite.op y)
  simpa only [← PseudoMVAlgebra.unop_le_unop, AddOpposite.unop_op, AddOpposite.unop_pMul,
    PseudoMVAlgebra.unop_sup, AddOpposite.unop_pNegR, AddOpposite.unop_zero, hopImp] using h

/-- Four-way `List.TFAE` equivalence characterizing implication preservation and the conjunction
formula for a square root `r` on a pseudo MV-algebra `M`:
1. `∀ x y : M, r (pMul x y) = pMul (r x) (r y) ⊔ r 0`,
2. `∀ x y : M, pImpL (r x) (r y) = r (pImpL x y) ∧ pImpR (r x) (r y) = r (pImpR x y)`,
3. `∀ x y : M, pImpL (r x) (r y) = r (pImpL x y)`,
4. `∀ x y : M, pImpR (r x) (r y) = r (pImpR x y)`. -/
theorem IsSquareRoot.implication_pMul_tfae {r : M → M} (hr : IsSquareRoot r) :
    List.TFAE
      [∀ x y : M, r (pMul x y) = pMul (r x) (r y) ⊔ r 0,
       ∀ x y : M, pImpL (r x) (r y) = r (pImpL x y) ∧ pImpR (r x) (r y) = r (pImpR x y),
       ∀ x y : M, pImpL (r x) (r y) = r (pImpL x y),
       ∀ x y : M, pImpR (r x) (r y) = r (pImpR x y)] := by
  have hw := hr.isWeakSquareRoot
  tfae_have 1 → 2 := fun heq x y ↦ by
    have hsub : ∀ a b : M, pMul (r a) (r b) ≤ r (pMul a b) :=
      fun a b ↦ le_sup_left.trans_eq (heq a b).symm
    exact ⟨le_antisymm ((hr.pImpL_le_apply_pImpL_iff x y).mpr (heq _ _).le)
      (hw.apply_pImpL_le_of_submultiplicative hsub x y),
      le_antisymm ((hr.pImpR_le_apply_pImpR_iff x y).mpr (heq _ _).le)
        (hw.apply_pImpR_le_of_submultiplicative hsub x y)⟩
  tfae_have 2 → 3 := fun h x y ↦ (h x y).1
  tfae_have 3 → 1 := fun hL u v ↦ by
    have hsub : ∀ a b : M, pMul (r a) (r b) ≤ r (pMul a b) := fun a b ↦ by
      rw [pMul_le_iff_le_pImpL, hL a (pMul a b)]
      exact hw.monotone ((pMul_le_iff_le_pImpL a b (pMul a b)).mp le_rfl)
    refine le_antisymm ?_ (sup_le (hsub u v) (hw.apply_zero_le _))
    simpa only [pNegR_pNegL_eq] using
      (hr.pImpL_le_apply_pImpL_iff v (pNegL u)).mp (hL v (pNegL u)).le
  tfae_have 2 → 4 := fun h x y ↦ (h x y).2
  tfae_have 4 → 1 := fun hR u v ↦ by
    have hsub : ∀ a b : M, pMul (r a) (r b) ≤ r (pMul a b) := fun a b ↦ by
      rw [pMul_le_iff_le_pImpR, hR b (pMul a b)]
      exact hw.monotone ((pMul_le_iff_le_pImpR a b (pMul a b)).mp le_rfl)
    refine le_antisymm ?_ (sup_le (hsub u v) (hw.apply_zero_le _))
    simpa only [pNegL_pNegR_eq] using
      (hr.pImpR_le_apply_pImpR_iff u (pNegR v)).mp (hR u (pNegR v)).le
  tfae_finish

/-- Whenever `r(x) → r(y) ≤ r(x → y)` holds for all `x, y : M` (equivalently
`r(x ⊙ y) ≤ (r(x) ⊙ r(y)) ⊔ r(0)` for all `x, y : M`), multiplicative submultiplicativity
`∀ x y, r(x) ⊙ r(y) ≤ r(x ⊙ y)` is equivalent to preservation of both `→` and `⇝`. -/
theorem IsSquareRoot.forall_pMul_le_iff_forall_pImp_of_pImpL_le {r : M → M} (hr : IsSquareRoot r)
    (himp : ∀ x y : M, pImpL (r x) (r y) ≤ r (pImpL x y)) :
    (∀ x y : M, pMul (r x) (r y) ≤ r (pMul x y)) ↔
      ∀ x y : M, pImpL (r x) (r y) = r (pImpL x y) ∧ pImpR (r x) (r y) = r (pImpR x y) := by
  refine ⟨fun hsub ↦ ?_, fun h x y ↦ ?_⟩
  · have hL : ∀ x y : M, pImpL (r x) (r y) = r (pImpL x y) := fun x y ↦
      le_antisymm (himp x y) (hr.isWeakSquareRoot.apply_pImpL_le_of_submultiplicative hsub x y)
    exact (hr.implication_pMul_tfae.out 3 2).mp hL
  · have hout :
        (∀ a b : M, pImpL (r a) (r b) = r (pImpL a b) ∧ pImpR (r a) (r b) = r (pImpR a b)) ↔
          ∀ a b : M, r (pMul a b) = pMul (r a) (r b) ⊔ r 0 :=
      hr.implication_pMul_tfae.out 2 1
    exact le_sup_left.trans_eq (hout.mp h x y).symm

/-- On any commutative pseudo MV-algebra, `r(x ⊙ y) = (r(x) ⊙ r(y)) ⊔ r(0)` holds for all
`x, y : M`. -/
theorem IsSquareRoot.apply_pMul_eq_sup_of_add_comm {r : M → M} (hr : IsSquareRoot r)
    (hcomm : ∀ a b : M, a + b = b + a) (x y : M) :
    r (pMul x y) = pMul (r x) (r y) ⊔ r 0 := by
  have hL : ∀ u v : M, pImpL (r u) (r v) = r (pImpL u v) :=
    fun u v ↦ (hr.isWeakSquareRoot.apply_pImpL_of_add_comm hcomm u v).symm
  have hout : (∀ u v : M, pImpL (r u) (r v) = r (pImpL u v)) ↔
      ∀ u v : M, r (pMul u v) = pMul (r u) (r v) ⊔ r 0 :=
    hr.implication_pMul_tfae.out 3 1
  exact hout.mp hL x y

end PseudoMVAlgebra

end SquareRootConjunctionAndSubmultiplicativity

section SquareRootBooleanAndIntervals

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

private lemma add_self_inf_eq_zero_of_inf_eq_zero {u v : M} (h : u ⊓ v = 0) :
    (u + u) ⊓ v = 0 := by
  refine le_antisymm ?_ (zero_le _)
  obtain ⟨u₁, u₂, hu₁, hu₂, heq⟩ := exists_add_of_le_add (inf_le_left : (u + u) ⊓ v ≤ u + u)
  have hu₁v : u₁ ≤ v := (le_add_right u₁ u₂).trans (heq ▸ inf_le_right)
  have hu₂v : u₂ ≤ v := (le_add_left u₁ u₂).trans (heq ▸ inf_le_right)
  have h10 : u₁ = 0 := le_antisymm ((le_inf hu₁ hu₁v).trans_eq h) (zero_le _)
  have h20 : u₂ = 0 := le_antisymm ((le_inf hu₂ hu₂v).trans_eq h) (zero_le _)
  rw [heq, h10, h20, add_zero]

/-- Characterization of Boolean elements via a square root `r`:
`IsBooleanElement x ↔ r x = x + r 0`. -/
theorem IsSquareRoot.isBooleanElement_iff_eq_add_apply_zero {r : M → M} (hr : IsSquareRoot r)
    (x : M) : IsBooleanElement x ↔ r x = x + r 0 := by
  refine ⟨fun hx ↦ ?_, fun hrx ↦ ?_⟩
  · calc
      r x = r (pMul x x) := congr_arg r ((isBooleanElement_iff_pMul_self x).mp hx).symm
      _ = x ⊔ r 0 := hr.apply_pMul_self_eq_sup x
      _ = x + r 0 := (hx.add_eq_sup_left (r 0)).symm
  · let b := pNegL (r 0)
    let a := pNegL (r (pNegR x))
    have ha_le : a ≤ b := hr.pNegL_apply_pNegR_le_pNegL_apply_zero x
    have ha_eq : a = x ⊓ b := by
      have hxb : (x ⊓ b) + r 0 = r x := by
        rw [inf_add_pMV, pNegL_add_self, inf_eq_left.mpr (le_one _), hrx]
      exact (hr.existsUnique_le_pNegL_apply_zero_and_add_apply_zero_eq x).unique
        ⟨ha_le, hr.pNegL_apply_pNegR_add_apply_zero x⟩ ⟨inf_le_right, hxb⟩
    have hx_eq : a + a = x := hr.add_self_pNegL_apply_pNegR x
    have hab_bool : IsBooleanElement (⟨a, ha_le⟩ : IntervalZero M b) := by
      rw [isBooleanElement_iff]
      exact IntervalZero.ext (by dsimp only [IntervalZero.val_add]; rw [hx_eq, ha_eq])
    have hdisj : a ⊓ pMul b (pNegL a) = 0 :=
      congr_arg IntervalZero.val
        ((isBooleanElement_iff_inf_pNegL_eq_zero (⟨a, ha_le⟩ : IntervalZero M b)).mp hab_bool)
    have hdisj2 : (a + a) ⊓ (pMul b (pNegL a) + pMul b (pNegL a)) = 0 := by
      have hstep1 := add_self_inf_eq_zero_of_inf_eq_zero hdisj
      rw [inf_comm] at hstep1
      rw [inf_comm]
      exact add_self_inf_eq_zero_of_inf_eq_zero hstep1
    have hpneg : pNegL (a + a) = pMul b (pNegL a) + pMul b (pNegL a) := by
      apply pNegR_inj.mp
      rw [pNegR_pNegL_eq, pNegR_add, pNegR_pMul, pNegR_pNegL_eq, pNegR_pNegL_eq]
      exact (hr.pMul_add_apply_zero_self_of_le_pNegL_apply_zero ha_le).symm
    rw [isBooleanElement_iff_inf_pNegL_eq_zero, ← hx_eq, hpneg]
    exact hdisj2

/-- Characterization of Boolean elements via left-shifted `r 0`:
`IsBooleanElement x ↔ r x = r 0 + x`. -/
theorem IsSquareRoot.isBooleanElement_iff_eq_apply_zero_add {r : M → M} (hr : IsSquareRoot r)
    (x : M) : IsBooleanElement x ↔ r x = r 0 + x := by
  rw [hr.isBooleanElement_iff_eq_add_apply_zero, hr.add_apply_zero_comm x]

/-- Three-way `List.TFAE` characterizing Boolean elements via a square root `r`:
`IsBooleanElement x`, `r x = x + r 0`, and `r x = r 0 + x`. -/
theorem IsSquareRoot.isBooleanElement_tfae {r : M → M} (hr : IsSquareRoot r) (x : M) :
    List.TFAE [IsBooleanElement x, r x = x + r 0, r x = r 0 + x] := by
  tfae_have 1 ↔ 2 := hr.isBooleanElement_iff_eq_add_apply_zero x
  tfae_have 1 ↔ 3 := hr.isBooleanElement_iff_eq_apply_zero_add x
  tfae_finish

/-- Coincidence `(r(0) → 0) ⊙ (r(0) → 0) = (r(0) ⇝ 0) ⊙ (r(0) ⇝ 0)` for any weak square
root `r`. -/
theorem IsWeakSquareRoot.pMul_pImpL_zero_eq_pMul_pImpR_zero {r : M → M}
    (hr : IsWeakSquareRoot r) :
    pMul (pImpL (r 0) 0) (pImpL (r 0) 0) = pMul (pImpR (r 0) 0) (pImpR (r 0) 0) := by
  rw [pImpL_zero, pImpR_zero, hr.pNegL_apply_zero_eq_pNegR]

/-- For any square root `r`, the element `r(0)^- ⊙ r(0)^-` belongs to the Boolean skeleton
$\mathcal{B}(M)$. -/
theorem IsSquareRoot.isBooleanElement_pMul_pNegL_apply_zero {r : M → M} (hr : IsSquareRoot r) :
    IsBooleanElement (pMul (pNegL (r 0)) (pNegL (r 0))) := by
  have hb : r 0 ≤ pNegL (r 0) := hr.isWeakSquareRoot.apply_zero_le_pNegL
  have hrv : r (pMul (pNegL (r 0)) (pNegL (r 0))) = pNegL (r 0) :=
    hr.apply_pMul_self_of_apply_zero_le hb
  have hvadd : pMul (pNegL (r 0)) (pNegL (r 0)) + r 0 = pNegL (r 0) := by
    rw [← sup_eq_pMul_pNegL_add, sup_eq_left.mpr hb]
  exact (hr.isBooleanElement_iff_eq_add_apply_zero _).mpr (hrv.trans hvadd.symm)

/-- Range characterization of a square root `r`: `Set.range r = [r(0), 1]`. -/
theorem IsSquareRoot.range_eq_icc {r : M → M} (hr : IsSquareRoot r) :
    Set.range r = Set.Icc (r 0) 1 := by
  ext z
  refine ⟨?_, fun ⟨hz, _⟩ ↦ ⟨pMul z z, hr.apply_pMul_self_of_apply_zero_le hz⟩⟩
  rintro ⟨x, rfl⟩
  exact ⟨hr.isWeakSquareRoot.apply_zero_le x, le_one (r x)⟩

/-- Interval image characterization: for all `a, b : M` (in particular when `a ≤ b`),
`r '' [a, b] = [r(a), r(b)]`. -/
theorem IsSquareRoot.image_icc {r : M → M} (hr : IsSquareRoot r) (a b : M) :
    r '' Set.Icc a b = Set.Icc (r a) (r b) := by
  have hw := hr.isWeakSquareRoot
  ext z
  refine ⟨?_, fun ⟨hza, hzb⟩ ↦ ?_⟩
  · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
    exact ⟨hw.monotone hax, hw.monotone hxb⟩
  · have hz0 : r 0 ≤ z := (hw.apply_zero_le a).trans hza
    have hrz : r (pMul z z) = z := hr.apply_pMul_self_of_apply_zero_le hz0
    refine ⟨pMul z z, ⟨?_, ?_⟩, hrz⟩
    · exact hw.le_iff_le.mp (hza.trans_eq hrz.symm)
    · exact hw.le_iff_le.mp (hrz.trans_le hzb)

/-- Every square root preserves existing least upper bounds of nonempty subsets:
if `s.Nonempty` and `IsLUB s a`, then `IsLUB (r '' s) (r a)`. -/
theorem IsSquareRoot.isLUB_image {r : M → M} (hr : IsSquareRoot r) {s : Set M}
    (hs : s.Nonempty) {a : M} (ha : IsLUB s a) : IsLUB (r '' s) (r a) := by
  have hw := hr.isWeakSquareRoot
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hw.monotone (ha.1 hx)
  · intro b hb
    obtain ⟨x₀, hx₀⟩ := hs
    have hr0b : r 0 ≤ b := (hw.apply_zero_le x₀).trans (hb ⟨x₀, hx₀, rfl⟩)
    have hrb : r (pMul b b) = b := hr.apply_pMul_self_of_apply_zero_le hr0b
    have hac : a ≤ pMul b b :=
      ha.2 fun x hx ↦ hw.le_iff_le.mp ((hb ⟨x, hx, rfl⟩).trans_eq hrb.symm)
    exact (hw.monotone hac).trans_eq hrb

end PseudoMVAlgebra

end SquareRootBooleanAndIntervals

section SurjectivePushforwardMap

variable {F M N : Type*} [FunLike F M N]

namespace PseudoMVAlgebra

/-- Pushforward unary operation `N → N` of `r : M → M` along a surjective `FunLike` map `f : M → N`
via `y ↦ f (r (hf y).choose)`. When `M` and `N` are pseudo MV-algebras, `f` is a
`PseudoMVHomClass` morphism, and `IsSquareRoot r` holds, this map sends `f x` to `f (r x)`
independently of section choices and forms the unique square root on `N`. -/
noncomputable def descendSquareRootMap (r : M → M) {f : F} (hf : Function.Surjective f)
    (y : N) : N :=
  f (r (hf y).choose)

/-- Definitional equality for `descendSquareRootMap r hf y`. -/
lemma descendSquareRootMap_def (r : M → M) {f : F} (hf : Function.Surjective f) (y : N) :
    descendSquareRootMap r hf y = f (r (hf y).choose) :=
  rfl

end PseudoMVAlgebra

end SurjectivePushforwardMap

section HomomorphismTransferAndDescent

variable {F M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
  [FunLike F M N] [PseudoMVHomClass F M N]

namespace PseudoMVAlgebra

/-- Any `PseudoMVHomClass` morphism `f : M → N` satisfies `f (r_M x) ≤ r_N (f x)` for weak square
roots `r_M` on `M` and `r_N` on `N`. -/
theorem IsWeakSquareRoot.map_apply_le {rM : M → M} {rN : N → N} (hM : IsWeakSquareRoot rM)
    (hN : IsWeakSquareRoot rN) (f : F) (x : M) :
    f (rM x) ≤ rN (f x) :=
  hN.le_of_pMul_self_le (by rw [← map_pMul, hM.pMul_self])

/-- Exact intertwining criterion: a `PseudoMVHomClass` morphism `f : M → N` commutes with square
roots `r_M` on `M` and `r_N` on `N` at every element if and only if `f (r_M 0) = r_N 0`. -/
theorem IsSquareRoot.map_apply_eq_iff {rM : M → M} {rN : N → N} (hM : IsSquareRoot rM)
    (hN : IsSquareRoot rN) (f : F) :
    (∀ x : M, f (rM x) = rN (f x)) ↔ f (rM 0) = rN 0 := by
  refine ⟨fun h ↦ (h 0).trans (congr_arg rN (map_zero f)), fun h0 x ↦ ?_⟩
  let u := pNegL (rM (pNegR x))
  have hu_le : f u ≤ pNegL (rN 0) := by
    calc
      f u ≤ f (pNegL (rM 0)) :=
        PseudoMVHomClass.monotone f (hM.pNegL_apply_pNegR_le_pNegL_apply_zero x)
      _ = pNegL (f (rM 0)) := map_pNegL f (rM 0)
      _ = pNegL (rN 0) := by rw [h0]
  have hu_sum : f u + f u = f x := by
    rw [← map_add, hM.add_self_pNegL_apply_pNegR x]
  have hfu : f u = pNegL (rN (pNegR (f x))) :=
    (hN.existsUnique_le_pNegL_apply_zero_and_add_self_eq (f x)).unique
      ⟨hu_le, hu_sum⟩
      ⟨hN.pNegL_apply_pNegR_le_pNegL_apply_zero (f x), hN.add_self_pNegL_apply_pNegR (f x)⟩
  calc
    f (rM x) = f (u + rM 0) := by rw [hM.pNegL_apply_pNegR_add_apply_zero x]
    _ = f u + f (rM 0) := map_add f u (rM 0)
    _ = pNegL (rN (pNegR (f x))) + rN 0 := by rw [hfu, h0]
    _ = rN (f x) := hN.pNegL_apply_pNegR_add_apply_zero (f x)

/-- Monotonicity along homomorphisms: for any `PseudoMVHomClass` morphism `f : M → N` and square
root `r` on `M`, `f x ≤ f y` implies `f (r x) ≤ f (r y)`. -/
theorem IsSquareRoot.map_le_of_map_le {r : M → M} (hr : IsSquareRoot r) (f : F) {x y : M}
    (hxy : f x ≤ f y) : f (r x) ≤ f (r y) := by
  have hsup : r x ≤ r y + pMul (pNegR y) x := by
    calc
      r x ≤ r (y ⊔ x) := hr.isWeakSquareRoot.monotone le_sup_right
      _ = r (y + pMul (pNegR y) x) := by rw [sup_eq_add_pMul_pNegR]
      _ ≤ r y + pMul (pNegR y) x := hr.apply_add_le_add_right y _
  calc
    f (r x) ≤ f (r y + pMul (pNegR y) x) := PseudoMVHomClass.monotone f hsup
    _ = f (r y) + pMul (pNegR (f y)) (f x) := by rw [map_add, map_pMul, map_pNegR]
    _ = f (r y) + 0 := by rw [(le_iff_pNegR_pMul_eq_zero (f x) (f y)).mp hxy]
    _ = f (r y) := add_zero _

/-- Congruence invariance: every `PseudoMVHomClass` morphism `f : M → N` satisfies
`f x = f y → f (r x) = f (r y)` for any square root `r` on `M`. -/
theorem IsSquareRoot.map_congr {r : M → M} (hr : IsSquareRoot r) (f : F) {x y : M}
    (hxy : f x = f y) : f (r x) = f (r y) :=
  le_antisymm (hr.map_le_of_map_le f hxy.le) (hr.map_le_of_map_le f hxy.ge)

/-- Evaluation of `descendSquareRootMap r hf` on `f x` equals `f (r x)`. -/
@[grind =]
lemma IsSquareRoot.descendSquareRootMap_apply_map {r : M → M} (hr : IsSquareRoot r) {f : F}
    (hf : Function.Surjective f) (x : M) :
    descendSquareRootMap r hf (f x) = f (r x) :=
  hr.map_congr f (hf (f x)).choose_spec

/-- Evaluation of `descendSquareRootMap s hf` on `f x` equals `f (s x)` for a bundled
`SquareRoot M`. -/
@[simp, grind =]
lemma SquareRoot.descendSquareRootMap_apply_map (s : SquareRoot M) {f : F}
    (hf : Function.Surjective f) (x : M) :
    descendSquareRootMap s hf (f x) = f (s x) :=
  s.isSquareRoot.descendSquareRootMap_apply_map hf x

/-- Surjective descent theorem: if `f : M → N` is a surjective `PseudoMVHomClass` morphism and
`IsSquareRoot r` holds on `M`, then `descendSquareRootMap r hf` is the unique square root on `N`
satisfying `∀ x : M, r_N (f x) = f (r x)`. -/
theorem IsSquareRoot.isSquareRoot_descendSquareRootMap {r : M → M} (hr : IsSquareRoot r) {f : F}
    (hf : Function.Surjective f) : IsSquareRoot (descendSquareRootMap r hf) := by
  have happ := hr.descendSquareRootMap_apply_map hf
  rw [isSquareRoot_iff, isWeakSquareRoot_iff]
  refine ⟨⟨fun y ↦ ?_, fun {y z} hyz ↦ ?_⟩, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hf y
    rw [happ, ← map_pMul, hr.pMul_self]
  · obtain ⟨x, rfl⟩ := hf y
    obtain ⟨w, rfl⟩ := hf z
    rw [← map_pMul] at hyz
    calc
      f w ≤ f (r (pMul w w)) :=
        PseudoMVHomClass.monotone f (hr.isWeakSquareRoot.le_apply_pMul_self w)
      _ ≤ f (r x) := hr.map_le_of_map_le f hyz
      _ = descendSquareRootMap r hf (f x) := (happ x).symm
  · obtain ⟨x, rfl⟩ := hf y
    have h0 : descendSquareRootMap r hf 0 = f (r 0) := by
      simpa only [map_zero] using happ 0
    refine ⟨?_, ?_⟩
    · rw [← map_pNegL, happ, happ, h0, ← map_pImpL, hr.apply_pNegL]
    · rw [← map_pNegR, happ, happ, h0, ← map_pImpR, hr.apply_pNegR]

/-- Surjective descent preserves strictness (`IsStrictSquareRoot`). -/
theorem IsStrictSquareRoot.isStrictSquareRoot_descendSquareRootMap {r : M → M}
    (hr : IsStrictSquareRoot r) {f : F} (hf : Function.Surjective f) :
    IsStrictSquareRoot (descendSquareRootMap r hf) := by
  have hs := hr.isSquareRoot
  have h0 : descendSquareRootMap r hf 0 = f (r 0) := by
    simpa only [map_zero] using hs.descendSquareRootMap_apply_map hf 0
  rw [isStrictSquareRoot_iff]
  refine ⟨hs.isSquareRoot_descendSquareRootMap hf, ?_⟩
  rw [h0, ← map_pNegL, ← hr.apply_zero_eq_pNegL]

/-- Surjective homomorphic images of pseudo MV-algebras with square roots have square roots. -/
theorem HasSquareRoot.of_surjective (hM : HasSquareRoot M) {f : F} (hf : Function.Surjective f) :
    HasSquareRoot N :=
  let ⟨r, hr⟩ := hM
  ⟨descendSquareRootMap r hf, hr.isSquareRoot_descendSquareRootMap hf⟩

/-- Surjective homomorphic images of pseudo MV-algebras with strict square roots have strict
square roots. -/
theorem HasStrictSquareRoot.of_surjective (hM : HasStrictSquareRoot M) {f : F}
    (hf : Function.Surjective f) : HasStrictSquareRoot N :=
  let ⟨r, hr⟩ := hM
  ⟨descendSquareRootMap r hf, hr.isStrictSquareRoot_descendSquareRootMap hf⟩

/-- Bundled `SquareRoot N` descended from `s : SquareRoot M` along a surjective homomorphism
`f : M → N`. -/
noncomputable def SquareRoot.descend (s : SquareRoot M) {f : F} (hf : Function.Surjective f) :
    SquareRoot N :=
  (s.isSquareRoot.isSquareRoot_descendSquareRootMap hf).toSquareRoot

/-- Definitional equality for `s.descend hf y`. -/
lemma SquareRoot.descend_def (s : SquareRoot M) {f : F} (hf : Function.Surjective f) (y : N) :
    s.descend hf y = descendSquareRootMap s hf y :=
  rfl

/-- Evaluation of the descended square root `s.descend hf` on `f x` equals `f (s x)`. -/
@[simp, grind =]
lemma SquareRoot.descend_apply_map (s : SquareRoot M) {f : F} (hf : Function.Surjective f)
    (x : M) : s.descend hf (f x) = f (s x) :=
  s.isSquareRoot.descendSquareRootMap_apply_map hf x

end PseudoMVAlgebra

end HomomorphismTransferAndDescent

section EquivAndProductSquareRoots

namespace PseudoMVEquiv

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/-- Transport a bundled `SquareRoot M` across a pseudo MV-algebra isomorphism
`e : PseudoMVEquiv M N` via `y ↦ e (s (e.symm y))`. -/
def conjSquareRoot (e : PseudoMVEquiv M N) (s : SquareRoot M) : SquareRoot N where
  toFun y := e (s (e.symm y))
  pMul_self' y := by rw [← map_pMul, s.isSquareRoot.pMul_self, e.apply_symm_apply]
  le_of_pMul_self_le' {y z} h := by
    have h' : pMul (e.symm z) (e.symm z) ≤ e.symm y := by
      simpa only [← map_pMul] using e.symm.map_le_map_iff.mpr h
    simpa only [e.apply_symm_apply] using
      e.map_le_map_iff.mpr (s.isSquareRoot.le_of_pMul_self_le h')
  map_pNegL' y := by
    rw [map_pNegL e.symm, s.isSquareRoot.apply_pNegL, map_pImpL, map_zero e.symm]
  map_pNegR' y := by
    rw [map_pNegR e.symm, s.isSquareRoot.apply_pNegR, map_pImpR, map_zero e.symm]

/-- Evaluation of `e.conjSquareRoot s` at `y : N`. -/
@[simp, grind =]
lemma conjSquareRoot_apply (e : PseudoMVEquiv M N) (s : SquareRoot M) (y : N) :
    e.conjSquareRoot s y = e (s (e.symm y)) :=
  rfl

/-- Underlying function of `e.conjSquareRoot s`. -/
lemma conjSquareRoot_def (e : PseudoMVEquiv M N) (s : SquareRoot M) :
    ⇑(e.conjSquareRoot s) = fun y ↦ e (s (e.symm y)) :=
  rfl

private lemma hasWeakSquareRoot_of_equiv (e : PseudoMVEquiv M N) (h : HasWeakSquareRoot M) :
    HasWeakSquareRoot N := by
  obtain ⟨r, hr⟩ := h
  refine ⟨fun y ↦ e (r (e.symm y)), ⟨fun y ↦ ?_, fun {y z} hle ↦ ?_⟩⟩
  · rw [← map_pMul, hr.pMul_self, e.apply_symm_apply]
  · have h' : pMul (e.symm z) (e.symm z) ≤ e.symm y := by
      simpa only [← map_pMul] using e.symm.map_le_map_iff.mpr hle
    simpa only [e.apply_symm_apply] using e.map_le_map_iff.mpr (hr.le_of_pMul_self_le h')

/-- Pseudo MV-algebra isomorphisms preserve and reflect `HasWeakSquareRoot`. -/
theorem hasWeakSquareRoot_iff (e : PseudoMVEquiv M N) :
    HasWeakSquareRoot M ↔ HasWeakSquareRoot N :=
  ⟨hasWeakSquareRoot_of_equiv e, hasWeakSquareRoot_of_equiv e.symm⟩

/-- Pseudo MV-algebra isomorphisms preserve and reflect `HasSquareRoot`. -/
theorem hasSquareRoot_iff (e : PseudoMVEquiv M N) : HasSquareRoot M ↔ HasSquareRoot N :=
  ⟨fun h ↦ h.of_surjective (f := e) (EquivLike.surjective e),
    fun h ↦ h.of_surjective (f := e.symm) (EquivLike.surjective e.symm)⟩

/-- Pseudo MV-algebra isomorphisms preserve and reflect `HasStrictSquareRoot`. -/
theorem hasStrictSquareRoot_iff (e : PseudoMVEquiv M N) :
    HasStrictSquareRoot M ↔ HasStrictSquareRoot N :=
  ⟨fun h ↦ h.of_surjective (f := e) (EquivLike.surjective e),
    fun h ↦ h.of_surjective (f := e.symm) (EquivLike.surjective e.symm)⟩

end PseudoMVEquiv

namespace Prod

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/-- `Prod.map rM rN` is a weak square root on `M × N` iff `rM` and `rN` are weak square roots. -/
theorem isWeakSquareRoot_prod_iff {rM : M → M} {rN : N → N} :
    IsWeakSquareRoot (Prod.map rM rN) ↔ IsWeakSquareRoot rM ∧ IsWeakSquareRoot rN := by
  rw [PseudoMVAlgebra.isWeakSquareRoot_iff, PseudoMVAlgebra.isWeakSquareRoot_iff,
    PseudoMVAlgebra.isWeakSquareRoot_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun x ↦ congr_arg Prod.fst (h1 (x, 0)),
    fun {x y} h ↦ (h2 (x := (x, 0)) (y := (y, 0)) ⟨h, by simp⟩).1⟩,
    ⟨fun x ↦ congr_arg Prod.snd (h1 (0, x)),
    fun {x y} h ↦ (h2 (x := (0, x)) (y := (0, y)) ⟨by simp, h⟩).2⟩⟩,
    fun ⟨⟨hM1, hM2⟩, ⟨hN1, hN2⟩⟩ ↦ ⟨fun p ↦ Prod.ext (hM1 p.1) (hN1 p.2),
      fun {_ _} h ↦ ⟨hM2 h.1, hN2 h.2⟩⟩⟩

/-- `Prod.map rM rN` is a square root on `M × N` iff `rM` and `rN` are square roots. -/
theorem isSquareRoot_prod_iff {rM : M → M} {rN : N → N} :
    IsSquareRoot (Prod.map rM rN) ↔ IsSquareRoot rM ∧ IsSquareRoot rN := by
  rw [PseudoMVAlgebra.isSquareRoot_iff, PseudoMVAlgebra.isSquareRoot_iff,
    PseudoMVAlgebra.isSquareRoot_iff, isWeakSquareRoot_prod_iff]
  refine ⟨fun ⟨⟨hwM, hwN⟩, h3⟩ ↦ ⟨⟨hwM, fun x ↦ ⟨congr_arg Prod.fst (h3 (x, 0)).1,
    congr_arg Prod.fst (h3 (x, 0)).2⟩⟩, ⟨hwN, fun y ↦ ⟨congr_arg Prod.snd (h3 (0, y)).1,
    congr_arg Prod.snd (h3 (0, y)).2⟩⟩⟩,
    fun ⟨⟨hwM, hM3⟩, ⟨hwN, hN3⟩⟩ ↦ ⟨⟨hwM, hwN⟩, fun p ↦ ⟨Prod.ext (hM3 p.1).1 (hN3 p.2).1,
      Prod.ext (hM3 p.1).2 (hN3 p.2).2⟩⟩⟩

/-- `Prod.map rM rN` is a strict square root on `M × N` iff `rM` and `rN` are strict square
roots. -/
theorem isStrictSquareRoot_prod_iff {rM : M → M} {rN : N → N} :
    IsStrictSquareRoot (Prod.map rM rN) ↔ IsStrictSquareRoot rM ∧ IsStrictSquareRoot rN := by
  rw [PseudoMVAlgebra.isStrictSquareRoot_iff, PseudoMVAlgebra.isStrictSquareRoot_iff,
    PseudoMVAlgebra.isStrictSquareRoot_iff, isSquareRoot_prod_iff, Prod.ext_iff]
  tauto

/-- `M × N` has square roots if and only if both `M` and `N` have square roots. -/
theorem hasSquareRoot_prod_iff : HasSquareRoot (M × N) ↔ HasSquareRoot M ∧ HasSquareRoot N :=
  ⟨fun h ↦ ⟨h.of_surjective (f := PseudoMVHom.fst M N) Prod.fst_surjective,
    h.of_surjective (f := PseudoMVHom.snd M N) Prod.snd_surjective⟩,
    fun ⟨⟨rM, hrM⟩, ⟨rN, hrN⟩⟩ ↦ ⟨Prod.map rM rN, isSquareRoot_prod_iff.mpr ⟨hrM, hrN⟩⟩⟩

/-- `M × N` has a strict square root if and only if both `M` and `N` have strict square roots. -/
theorem hasStrictSquareRoot_prod_iff :
    HasStrictSquareRoot (M × N) ↔ HasStrictSquareRoot M ∧ HasStrictSquareRoot N :=
  ⟨fun h ↦ ⟨h.of_surjective (f := PseudoMVHom.fst M N) Prod.fst_surjective,
    h.of_surjective (f := PseudoMVHom.snd M N) Prod.snd_surjective⟩,
    fun ⟨⟨rM, hrM⟩, ⟨rN, hrN⟩⟩ ↦ ⟨Prod.map rM rN, isStrictSquareRoot_prod_iff.mpr ⟨hrM, hrN⟩⟩⟩

end Prod

end EquivAndProductSquareRoots

section PiAndBundledProductSquareRoots

namespace Pi

variable {ι : Type*} {X : ι → Type*} [∀ i : ι, PseudoMVAlgebra (X i)]

/-- Coordinatewise `fun f i ↦ r i (f i)` is a weak square root on `∀ i : ι, X i` if and only if
every `r i` is a weak square root on `X i`. -/
theorem isWeakSquareRoot_pi_iff {r : ∀ i : ι, X i → X i} :
    IsWeakSquareRoot (fun (f : ∀ i : ι, X i) i ↦ r i (f i)) ↔
      ∀ i : ι, IsWeakSquareRoot (r i) := by
  rw [PseudoMVAlgebra.isWeakSquareRoot_iff]
  refine ⟨fun ⟨h1, h2⟩ i ↦ ⟨fun x ↦ ?_, fun {x y} hxy ↦ ?_⟩,
    fun h ↦ ⟨fun f ↦ funext fun i ↦ (h i).pMul_self (f i),
      fun {_ _} hfg i ↦ (h i).le_of_pMul_self_le (hfg i)⟩⟩
  · classical
    let f₀ : ∀ j : ι, X j := 0
    simpa only [Pi.pMul_apply, Function.update_self] using congr_fun (h1 (Function.update f₀ i x)) i
  · classical
    let f₀ : ∀ j : ι, X j := 0
    have hm : pMul (Function.update f₀ i y) (Function.update f₀ i y) ≤
        Function.update f₀ i x := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa only [Pi.pMul_apply, Function.update_self] using hxy
      · simp [f₀, Function.update_of_ne hj]
    simpa only [Function.update_self] using h2 hm i

/-- Coordinatewise `fun f i ↦ r i (f i)` is a square root on `∀ i : ι, X i` if and only if every
`r i` is a square root on `X i`. -/
theorem isSquareRoot_pi_iff {r : ∀ i : ι, X i → X i} :
    IsSquareRoot (fun (f : ∀ i : ι, X i) i ↦ r i (f i)) ↔ ∀ i : ι, IsSquareRoot (r i) := by
  rw [PseudoMVAlgebra.isSquareRoot_iff, isWeakSquareRoot_pi_iff]
  refine ⟨fun ⟨hw, h3⟩ i ↦ ⟨hw i, fun x ↦ ?_⟩,
    fun h ↦ ⟨fun i ↦ (h i).isWeakSquareRoot, fun f ↦ ⟨funext fun i ↦ (h i).apply_pNegL (f i),
      funext fun i ↦ (h i).apply_pNegR (f i)⟩⟩⟩
  classical
  let f₀ : ∀ j : ι, X j := 0
  have hf := h3 (Function.update f₀ i x)
  exact ⟨by simpa only [Pi.pNegL_apply, Pi.pImpL_apply, Pi.zero_apply, Function.update_self] using
      congr_fun hf.1 i,
    by simpa only [Pi.pNegR_apply, Pi.pImpR_apply, Pi.zero_apply, Function.update_self] using
      congr_fun hf.2 i⟩

/-- Coordinatewise `fun f i ↦ r i (f i)` is a strict square root on `∀ i : ι, X i` if and only if
every `r i` is a strict square root on `X i`. -/
theorem isStrictSquareRoot_pi_iff {r : ∀ i : ι, X i → X i} :
    IsStrictSquareRoot (fun (f : ∀ i : ι, X i) i ↦ r i (f i)) ↔
      ∀ i : ι, IsStrictSquareRoot (r i) := by
  rw [PseudoMVAlgebra.isStrictSquareRoot_iff, isSquareRoot_pi_iff, funext_iff]
  exact ⟨fun ⟨hs, h0⟩ i ↦ ⟨hs i, h0 i⟩, fun h ↦ ⟨fun i ↦ (h i).isSquareRoot, fun i ↦ (h i).2⟩⟩

/-- `∀ i : ι, X i` has square roots if and only if every `X i` has square roots. -/
theorem hasSquareRoot_pi_iff :
    HasSquareRoot (∀ i : ι, X i) ↔ ∀ i : ι, HasSquareRoot (X i) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · classical
    exact h.of_surjective (f := PseudoMVHom.proj X i) (Function.surjective_eval i)
  · choose r hr using h
    exact ⟨fun f i ↦ r i (f i), isSquareRoot_pi_iff.mpr hr⟩

/-- `∀ i : ι, X i` has a strict square root if and only if every `X i` has a strict square root. -/
theorem hasStrictSquareRoot_pi_iff :
    HasStrictSquareRoot (∀ i : ι, X i) ↔ ∀ i : ι, HasStrictSquareRoot (X i) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · classical
    exact h.of_surjective (f := PseudoMVHom.proj X i) (Function.surjective_eval i)
  · choose r hr using h
    exact ⟨fun f i ↦ r i (f i), isStrictSquareRoot_pi_iff.mpr hr⟩

end Pi

namespace PseudoMVAlgebra

namespace SquareRoot

/-- Componentwise bundled `SquareRoot (M × N)` constructed from `sM : SquareRoot M` and
`sN : SquareRoot N`. -/
def prod {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N] (sM : SquareRoot M)
    (sN : SquareRoot N) : SquareRoot (M × N) :=
  (Prod.isSquareRoot_prod_iff.mpr ⟨sM.isSquareRoot, sN.isSquareRoot⟩).toSquareRoot

/-- First coordinate of `SquareRoot.prod sM sN p`. -/
@[simp, grind =]
lemma fst_prod_apply {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N] (sM : SquareRoot M)
    (sN : SquareRoot N) (p : M × N) : (prod sM sN p).1 = sM p.1 :=
  rfl

/-- Second coordinate of `SquareRoot.prod sM sN p`. -/
@[simp, grind =]
lemma snd_prod_apply {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N] (sM : SquareRoot M)
    (sN : SquareRoot N) (p : M × N) : (prod sM sN p).2 = sN p.2 :=
  rfl

/-- Underlying function of `SquareRoot.prod sM sN`. -/
lemma prod_def {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N] (sM : SquareRoot M)
    (sN : SquareRoot N) : ⇑(prod sM sN) = Prod.map sM sN :=
  rfl

/-- Coordinatewise bundled `SquareRoot (∀ i : ι, X i)` constructed from
`s : ∀ i : ι, SquareRoot (X i)`. -/
def pi {ι : Type*} {X : ι → Type*} [∀ i : ι, PseudoMVAlgebra (X i)]
    (s : ∀ i : ι, SquareRoot (X i)) : SquareRoot (∀ i : ι, X i) :=
  (Pi.isSquareRoot_pi_iff.mpr fun i ↦ (s i).isSquareRoot).toSquareRoot

/-- Coordinate evaluation of `SquareRoot.pi s f` at index `i`. -/
@[simp, grind =]
lemma pi_apply {ι : Type*} {X : ι → Type*} [∀ i : ι, PseudoMVAlgebra (X i)]
    (s : ∀ i : ι, SquareRoot (X i)) (f : ∀ i : ι, X i) (i : ι) :
    pi s f i = s i (f i) :=
  rfl

/-- Underlying function of `SquareRoot.pi s`. -/
lemma pi_def {ι : Type*} {X : ι → Type*} [∀ i : ι, PseudoMVAlgebra (X i)]
    (s : ∀ i : ι, SquareRoot (X i)) : ⇑(pi s) = fun f i ↦ s i (f i) :=
  rfl

end SquareRoot

end PseudoMVAlgebra

end PiAndBundledProductSquareRoots
