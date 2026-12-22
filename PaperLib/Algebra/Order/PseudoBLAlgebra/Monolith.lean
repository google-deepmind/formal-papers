module

public import PaperLib.Algebra.Order.PseudoBLAlgebra.OrdinalSum
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Finset.Card

/-!
# Pseudo MV-Centers, Dense Quotients, and Monolith Decomposition of Pseudo BL-Algebras

This module develops the good pseudo MV-center, Glivenko dense-filter quotients, and complete
ordinal-sum decomposition of pseudo BL-algebras admitting a monolith atom (`m ≠ 0` with
`∀ x ≠ 0, m ≤ x`):

- Left and right residual negations convert binary meets into binary joins (`negL_inf`,
  `negR_inf`), and both `annihilatorSetL L` and `annihilatorSetR L` are closed under binary joins.
- On any good `PaperLib.PseudoBLAlgebra L` (`IsGood L`: `∀ x, negL (negR x) = negR (negL x)`),
  `annihilatorSetL L = annihilatorSetR L` carries a canonical `PseudoMVAlgebra` structure
  (`IsGood.pseudoMVAlgebraAnnihilatorL`), `denseSetL L = denseSetR L`, and the Glivenko
  identities `negL (negR (impL a b)) = impL a (negL (negR b))` and
  `negR (negL (impR a b)) = impR a (negR (negL b))` hold.
- The dense-filter congruences `denseSetoidL L` (`negR x = negR y`) and `denseSetoidR L`
  (`negL x = negL y`) yield canonical order isomorphisms `quotientDenseOrderIsoAnnihilatorL` and
  `quotientDenseOrderIsoAnnihilatorR`.
- On any `PseudoBLAlgebra L` with a monolith `m` (`HasMonolith L m`) whose annihilator sets admit
  least upper bounds (in particular whenever `L` is a `CompleteLattice`), `L` is isomorphic via
  `PaperLib.PseudoBLEquiv` to `HoopOrdinalSum (annihilatorSetL L) (denseSetL L)` and
  `HoopOrdinalSum (annihilatorSetR L) (denseSetR L)`.

## Main definitions

- `PaperLib.PseudoBLAlgebra.IsGood`, `PaperLib.PseudoBLAlgebra.IsGood.pseudoMVAlgebraAnnihilatorL`,
  `PaperLib.PseudoBLAlgebra.IsGood.pseudoMVAlgebraAnnihilatorR`,
  `PaperLib.PseudoBLAlgebra.denseSetoidL`, `PaperLib.PseudoBLAlgebra.denseSetoidR`,
  `PaperLib.PseudoBLAlgebra.quotientDenseOrderIsoAnnihilatorL`,
  `PaperLib.PseudoBLAlgebra.quotientDenseOrderIsoAnnihilatorR`.
- `PaperLib.PseudoBLAlgebra.HasMonolith`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.pseudoBLAlgebraHoopOrdinalSumL`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.pseudoBLEquivHoopOrdinalSumL`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.pseudoBLEquivHoopOrdinalSumR`.

## Main results

- `PaperLib.PseudoBLAlgebra.negL_inf`, `PaperLib.PseudoBLAlgebra.negR_inf`,
  `PaperLib.PseudoBLAlgebra.IsGood.annihilatorSetL_eq_annihilatorSetR`,
  `PaperLib.PseudoBLAlgebra.IsGood.denseSetL_eq_denseSetR`,
  `PaperLib.PseudoBLAlgebra.IsGood.negL_negR_impL`,
  `PaperLib.PseudoBLAlgebra.IsGood.negR_negL_impR`.
- `PaperLib.PseudoBLAlgebra.HasMonolith.le_total_annihilatorSetL`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.le_total_annihilatorSetR`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.finite_annihilatorSetL`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.finite_annihilatorSetR`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.denseSetL_eq_denseSetR`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.isGood`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.mem_annihilatorSetL_or_mem_denseSetL`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.impL_dense_annihilator`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.impR_dense_annihilator`,
  `PaperLib.PseudoBLAlgebra.HasMonolith.imp_mem_denseSetL_or_symm`.

## References

- G. Georgescu and L. Leuştean, *Some classes of pseudo-BL algebras*, Journal of the Australian
  Mathematical Society 73 (2002), 127–154, DOI `10.1017/s144678870000851x`.
- P. Aglianò and F. Montagna, *Varieties of BL-algebras I: general properties*, Journal of Pure
  and Applied Algebra 181 (2003), 105–129, DOI `10.1016/s0022-4049(02)00329-8`.
- A. Dvurečenskij, *Aglianò–Montagna type decomposition of linear pseudo hoops and its
  applications*, Journal of Pure and Applied Algebra 211 (2007), 851–861,
  DOI `10.1016/j.jpaa.2007.03.011`.
- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics 151, Elsevier,
  Amsterdam, 2007, DOI `10.1016/s0049-237x(07)x8002-9`.
- A. Dvurečenskij and S. Pulmannová, *New Trends in Quantum Structures*, Mathematics and Its
  Applications 516, Kluwer Academic Publishers, Dordrecht, 2000, DOI `10.1007/978-94-017-2422-7`.
* Surdive Atamewoue Tsafack, Arnaud Fobasso Tchinda, Yuming Feng, Selestin Ndjeya, *A non
  commutative generalization BL-rings*, arXiv:2104.08907 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib

namespace PseudoBLAlgebra

section NegInfIdentities

variable {L : Type*} [PseudoBLAlgebra L]

/-- Left negation converts binary meets into binary joins in any pseudo BL-algebra:
`negL (a ⊓ b) = negL a ⊔ negL b`. -/
theorem negL_inf (a b : L) : negL (a ⊓ b) = negL a ⊔ negL b := by
  refine le_antisymm ?_ (sup_le (negL_anti inf_le_left) (negL_anti inf_le_right))
  have h1 : negL (a ⊓ b) * impL a b ≤ negL a := by
    rw [le_negL_iff, mul_assoc, ← inf_eq_impL_mul, negL_mul_self]
  have h2 : negL (a ⊓ b) * impL b a ≤ negL b := by
    rw [le_negL_iff, mul_assoc, ← inf_eq_impL_mul, inf_comm, negL_mul_self]
  calc
    negL (a ⊓ b) = negL (a ⊓ b) * 1 := (mul_one _).symm
    _ = negL (a ⊓ b) * (impL a b ⊔ impL b a) := by rw [impL_sup_impL]
    _ = negL (a ⊓ b) * impL a b ⊔ negL (a ⊓ b) * impL b a := mul_sup _ _ _
    _ ≤ negL a ⊔ negL b := sup_le_sup h1 h2

/-- Right negation converts binary meets into binary joins in any pseudo BL-algebra:
`negR (a ⊓ b) = negR a ⊔ negR b`. -/
theorem negR_inf (a b : L) : negR (a ⊓ b) = negR a ⊔ negR b := by
  refine le_antisymm ?_ (sup_le (negR_anti inf_le_left) (negR_anti inf_le_right))
  have h1 : impR a b * negR (a ⊓ b) ≤ negR a := by
    rw [le_negR_iff, ← mul_assoc, ← inf_eq_mul_impR, self_mul_negR]
  have h2 : impR b a * negR (a ⊓ b) ≤ negR b := by
    rw [le_negR_iff, ← mul_assoc, ← inf_eq_mul_impR, inf_comm, self_mul_negR]
  calc
    negR (a ⊓ b) = 1 * negR (a ⊓ b) := (one_mul _).symm
    _ = (impR a b ⊔ impR b a) * negR (a ⊓ b) := by rw [impR_sup_impR]
    _ = impR a b * negR (a ⊓ b) ⊔ impR b a * negR (a ⊓ b) := sup_mul _ _ _
    _ ≤ negR a ⊔ negR b := sup_le_sup h1 h2

end NegInfIdentities

/-- A pseudo BL-algebra `L` is *good* (`IsGood L`) if double residual negations commute:
`negL (negR x) = negR (negL x)` for all `x ∈ L`. -/
@[expose] def IsGood (L : Type*) [PseudoBLAlgebra L] : Prop :=
  ∀ x : L, negL (negR x) = negR (negL x)

@[grind =] lemma isGood_iff {L : Type*} [PseudoBLAlgebra L] :
    IsGood L ↔ ∀ x : L, negL (negR x) = negR (negL x) := Iff.rfl

section GoodProperties

variable {L : Type*} [PseudoBLAlgebra L]

/-- In a good pseudo BL-algebra, the left and right annihilator sets coincide:
`annihilatorSetL L = annihilatorSetR L`. -/
theorem IsGood.annihilatorSetL_eq_annihilatorSetR (hg : IsGood L) :
    annihilatorSetL L = annihilatorSetR L := by
  ext x
  rw [mem_annihilatorSetL_iff_negL_negR, mem_annihilatorSetR_iff_negR_negL, hg x]

lemma IsGood.negR_mem_annihilatorSetL (hg : IsGood L) (x : L) :
    negR x ∈ annihilatorSetL L :=
  hg.annihilatorSetL_eq_annihilatorSetR ▸ negR_mem_annihilatorSetR x

lemma IsGood.negL_mem_annihilatorSetR (hg : IsGood L) (x : L) :
    negL x ∈ annihilatorSetR L :=
  hg.annihilatorSetL_eq_annihilatorSetR.symm ▸ negL_mem_annihilatorSetL x

/-- In any pseudo BL-algebra, `annihilatorSetL L` is closed under binary joins `⊔`. -/
lemma sup_mem_annihilatorSetL {x y : L}
    (hx : x ∈ annihilatorSetL L) (hy : y ∈ annihilatorSetL L) :
    x ⊔ y ∈ annihilatorSetL L := by
  rw [mem_annihilatorSetL_iff_negL_negR, negR_sup, negL_inf,
    mem_annihilatorSetL_iff_negL_negR.mp hx, mem_annihilatorSetL_iff_negL_negR.mp hy]

/-- In any pseudo BL-algebra, `annihilatorSetR L` is closed under binary joins `⊔`. -/
lemma sup_mem_annihilatorSetR {x y : L}
    (hx : x ∈ annihilatorSetR L) (hy : y ∈ annihilatorSetR L) :
    x ⊔ y ∈ annihilatorSetR L := by
  rw [mem_annihilatorSetR_iff_negR_negL, negL_sup, negR_inf,
    mem_annihilatorSetR_iff_negR_negL.mp hx, mem_annihilatorSetR_iff_negR_negL.mp hy]

lemma IsGood.impR_mem_annihilatorSetL (hg : IsGood L) (a : L) {b : L}
    (hb : b ∈ annihilatorSetL L) : impR a b ∈ annihilatorSetL L := by
  rw [hg.annihilatorSetL_eq_annihilatorSetR] at hb ⊢
  exact impR_mem_annihilatorSetR a hb

private lemma IsGood.mvAdd_eq_impL (hg : IsGood L) {x y : L}
    (hx : x ∈ annihilatorSetL L) (hy : y ∈ annihilatorSetL L) :
    impR (negL x) y = impL (negR y) x := by
  have hxR : negR (negL x) = x :=
    mem_annihilatorSetR_iff_negR_negL.mp (hg.annihilatorSetL_eq_annihilatorSetR ▸ hx)
  have hyL : negL (negR y) = y := mem_annihilatorSetL_iff_negL_negR.mp hy
  calc
    impR (negL x) y = impR (negL x) (impL (negR y) (0 : L)) := by rw [← negL_def, hyL]
    _ = impL (negR y) (impR (negL x) (0 : L)) := (impL_impR_comm _ _ (0 : L)).symm
    _ = impL (negR y) x := by rw [← negR_def, hxR]

private lemma IsGood.impL_impR_eq_sup {x y : L}
    (hx : x ∈ annihilatorSetL L) (hy : y ∈ annihilatorSetL L) :
    impL (impR y x) x = x ⊔ y := by
  refine le_antisymm ?_ (sup_le ((le_impL_iff _ _ _).mpr (mul_le_left _ _))
    ((le_impL_iff _ _ _).mpr ((inf_eq_mul_impR y x).symm.trans_le inf_le_right)))
  have hxy : x ⊔ y ∈ annihilatorSetL L := sup_mem_annihilatorSetL hx hy
  rw [← mem_annihilatorSetL_iff_negL_negR.mp hxy, le_negL_iff, negR_sup, ← le_zero_iff]
  let q : L := impL (negR x) (negR y)
  have hq : q ≤ impR y x := by
    rw [le_impR_iff, ← mem_annihilatorSetL_iff_negL_negR.mp hx, le_negL_iff, mul_assoc,
      ← inf_eq_impL_mul]
    exact le_zero_iff.mp ((mul_le_mul_left inf_le_right y).trans_eq (self_mul_negR y))
  calc
    impL (impR y x) x * (negR x ⊓ negR y) = impL (impR y x) x * (q * negR x) := by
      rw [← inf_eq_impL_mul]
    _ = (impL (impR y x) x * q) * negR x := (mul_assoc _ _ _).symm
    _ ≤ (impL (impR y x) x * impR y x) * negR x := mul_le_mul_right (mul_le_mul_left hq _) _
    _ ≤ x * negR x := mul_le_mul_right (impL_mul_le _ _) _
    _ = 0 := self_mul_negR x

private lemma IsGood.impR_impL_eq_sup (hg : IsGood L) {x y : L}
    (hx : x ∈ annihilatorSetL L) (hy : y ∈ annihilatorSetL L) :
    impR (impL y x) x = x ⊔ y := by
  refine le_antisymm ?_ (sup_le ((le_impR_iff _ _ _).mpr (mul_le_right _ _))
    ((le_impR_iff _ _ _).mpr ((inf_eq_impL_mul y x).symm.trans_le inf_le_right)))
  have hxy : x ⊔ y ∈ annihilatorSetR L :=
    hg.annihilatorSetL_eq_annihilatorSetR ▸ sup_mem_annihilatorSetL hx hy
  have hxR : x ∈ annihilatorSetR L := hg.annihilatorSetL_eq_annihilatorSetR ▸ hx
  rw [← mem_annihilatorSetR_iff_negR_negL.mp hxy, le_negR_iff, negL_sup, ← le_zero_iff]
  let q : L := impR (negL x) (negL y)
  have hq : q ≤ impL y x := by
    rw [le_impL_iff, ← mem_annihilatorSetR_iff_negR_negL.mp hxR, le_negR_iff, ← mul_assoc,
      ← inf_eq_mul_impR]
    exact le_zero_iff.mp ((mul_le_mul_right inf_le_right y).trans_eq (negL_mul_self y))
  calc
    (negL x ⊓ negL y) * impR (impL y x) x = (negL x * q) * impR (impL y x) x := by
      rw [← inf_eq_mul_impR]
    _ = negL x * (q * impR (impL y x) x) := mul_assoc _ _ _
    _ ≤ negL x * (impL y x * impR (impL y x) x) := mul_le_mul_left (mul_le_mul_right hq _) _
    _ ≤ negL x * x := mul_le_mul_left (mul_impR_le _ _) _
    _ = 0 := negL_mul_self x

/-- Canonical `DistribLattice` structure on `annihilatorSetL L`. -/
instance instDistribLatticeAnnihilatorL : DistribLattice (annihilatorSetL L) :=
  let _ : DistribLattice L := PseudoBLAlgebra.toDistribLattice (L := L)
  { sup x y := ⟨x.val ⊔ y.val, sup_mem_annihilatorSetL x.property y.property⟩
    inf x y := ⟨x.val ⊓ y.val, inf_mem_annihilatorSetL x.property y.property⟩
    le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
    le_sup_right x y := le_sup_right (a := x.val) (b := y.val)
    sup_le _ _ _ := sup_le
    inf_le_left x y := inf_le_left (a := x.val) (b := y.val)
    inf_le_right x y := inf_le_right (a := x.val) (b := y.val)
    le_inf _ _ _ := le_inf
    le_sup_inf x y z := by
      change (x.val ⊔ y.val) ⊓ (x.val ⊔ z.val) ≤ x.val ⊔ (y.val ⊓ z.val)
      exact le_sup_inf }

/-- Canonical `BoundedOrder` structure on `annihilatorSetL L`. -/
instance instBoundedOrderAnnihilatorL : BoundedOrder (annihilatorSetL L) where
  top := ⟨1, one_mem_annihilatorSetL⟩
  le_top x := le_one x.val
  bot := ⟨0, zero_mem_annihilatorSetL⟩
  bot_le x := zero_le x.val

/-- Canonical `DistribLattice` structure on `annihilatorSetR L`. -/
instance instDistribLatticeAnnihilatorR : DistribLattice (annihilatorSetR L) :=
  let _ : DistribLattice L := PseudoBLAlgebra.toDistribLattice (L := L)
  { sup x y := ⟨x.val ⊔ y.val, sup_mem_annihilatorSetR x.property y.property⟩
    inf x y := ⟨x.val ⊓ y.val, inf_mem_annihilatorSetR x.property y.property⟩
    le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
    le_sup_right x y := le_sup_right (a := x.val) (b := y.val)
    sup_le _ _ _ := sup_le
    inf_le_left x y := inf_le_left (a := x.val) (b := y.val)
    inf_le_right x y := inf_le_right (a := x.val) (b := y.val)
    le_inf _ _ _ := le_inf
    le_sup_inf x y z := by
      change (x.val ⊔ y.val) ⊓ (x.val ⊔ z.val) ≤ x.val ⊔ (y.val ⊓ z.val)
      exact le_sup_inf }

/-- Canonical `BoundedOrder` structure on `annihilatorSetR L`. -/
instance instBoundedOrderAnnihilatorR : BoundedOrder (annihilatorSetR L) where
  top := ⟨1, one_mem_annihilatorSetR⟩
  le_top x := le_one x.val
  bot := ⟨0, zero_mem_annihilatorSetR⟩
  bot_le x := zero_le x.val

/-- On any good `PseudoBLAlgebra L`, the left annihilator set `annihilatorSetL L` forms a
`PseudoMVAlgebra` (the pseudo MV-center of `L`) with `x + y = impR (negL x) y`, `pNegL = negR`,
`pNegR = negL`, and lattice operations inherited from `L`. -/
@[expose, instance_reducible]
def IsGood.pseudoMVAlgebraAnnihilatorL (hg : IsGood L) :
    PseudoMVAlgebra (annihilatorSetL L) :=
  let z0 : annihilatorSetL L := ⟨0, zero_mem_annihilatorSetL⟩
  let addOp (x y : annihilatorSetL L) : annihilatorSetL L :=
    ⟨impR (negL x.val) y.val, hg.impR_mem_annihilatorSetL (negL x.val) y.property⟩
  let addMon : AddMonoid (annihilatorSetL L) :=
    { zero := z0
      add := addOp
      add_assoc x y z := Subtype.ext <| by
        have hxy := hg.impR_mem_annihilatorSetL (negL x.val) y.property
        calc
          impR (negL (impR (negL x.val) y.val)) z.val =
              impL (negR z.val) (impR (negL x.val) y.val) :=
            hg.mvAdd_eq_impL hxy z.property
          _ = impL (negR z.val) (impR (negL x.val) (impR (negL y.val) (0 : L))) := by
            rw [← negR_def,
              mem_annihilatorSetR_iff_negR_negL.mp
                  (hg.annihilatorSetL_eq_annihilatorSetR ▸ y.property)]
          _ = impL (negR z.val) (impR (negL y.val * negL x.val) (0 : L)) := by rw [impR_impR]
          _ = impR (negL y.val * negL x.val) (impL (negR z.val) (0 : L)) :=
            impL_impR_comm (negR z.val) (negL y.val * negL x.val) (0 : L)
          _ = impR (negL x.val) (impR (negL y.val) z.val) := by
            rw [← negL_def, mem_annihilatorSetL_iff_negL_negR.mp z.property, ← impR_impR]
      zero_add x := Subtype.ext <| by
        change impR (negL (0 : L)) x.val = x.val
        rw [negL_zero]
        exact le_antisymm ((one_mul (impR 1 x.val)).symm.trans_le (mul_impR_le 1 x.val))
          ((le_impR_iff 1 x.val x.val).mpr (one_mul x.val).le)
      add_zero x := Subtype.ext <| by
        change impR (negL x.val) (0 : L) = x.val
        exact mem_annihilatorSetR_iff_negR_negL.mp
            (hg.annihilatorSetL_eq_annihilatorSetR ▸ x.property)
      nsmul := @nsmulRec _ ⟨z0⟩ ⟨addOp⟩
      nsmul_zero _ := rfl
      nsmul_succ _ _ := rfl }
  { __ := addMon
    __ := instDistribLatticeAnnihilatorL
    __ := instBoundedOrderAnnihilatorL
    one := ⟨1, one_mem_annihilatorSetL⟩
    pNegL x := ⟨negR x.val, hg.negR_mem_annihilatorSetL x.val⟩
    pNegR x := ⟨negL x.val, negL_mem_annihilatorSetL x.val⟩
    add_one x := Subtype.ext <| by
      change impR (negL x.val) 1 = 1
      exact impR_eq_one_iff.mpr (le_one _)
    one_add x := Subtype.ext <| by
      change impR (negL 1) x.val = 1
      rw [negL_one]
      exact impR_eq_one_iff.mpr (zero_le _)
    pNegL_one := Subtype.ext negR_one
    pNegR_one := Subtype.ext negL_one
    pNegR_pNegL_add x y := Subtype.ext <| by
      change negL (impR (negL (negR x.val)) (negR y.val)) =
        negR (impR (negL (negL x.val)) (negL y.val))
      rw [mem_annihilatorSetL_iff_negL_negR.mp x.property, ← negR_mul_eq_impR_negR y.val x.val,
        hg.mvAdd_eq_impL (negL_mem_annihilatorSetL x.val) (negL_mem_annihilatorSetL y.val),
        mem_annihilatorSetR_iff_negR_negL.mp (hg.annihilatorSetL_eq_annihilatorSetR ▸ y.property),
        ← negL_mul_eq_impL_negL y.val x.val, hg (y.val * x.val)]
    lukasiewicz_sup_comm x y := Subtype.ext <| by
      have hmul (a b : annihilatorSetL L) :
          negL (impR (negL (negR b.val)) (negR a.val)) = negL (negR (a.val * b.val)) := by
        rw [mem_annihilatorSetL_iff_negL_negR.mp b.property, ← negR_mul_eq_impR_negR a.val b.val]
      have hsup (a b : annihilatorSetL L) :
          impR (negL a.val) (negL (impR (negL (negR b.val)) (negR (negL a.val)))) =
              a.val ⊔ b.val := by
        rw [hmul ⟨negL a.val, negL_mem_annihilatorSetL a.val⟩ b,
          hg.mvAdd_eq_impL a.property (negL_mem_annihilatorSetL _), negR_negL_negR,
          negR_mul_eq_impR_negR,
          mem_annihilatorSetR_iff_negR_negL.mp (hg.annihilatorSetL_eq_annihilatorSetR ▸ a.property),
          IsGood.impL_impR_eq_sup a.property b.property]
      change impR (negL x.val) (negL (impR (negL (negR y.val)) (negR (negL x.val)))) =
        impR (negL y.val) (negL (impR (negL (negR x.val)) (negR (negL y.val))))
      rw [hsup x y, hsup y x, sup_comm]
    lukasiewicz_sup_bridge x y := Subtype.ext <| by
      have hmul (a b : annihilatorSetL L) :
          negL (impR (negL (negR b.val)) (negR a.val)) = negL (negR (a.val * b.val)) := by
        rw [mem_annihilatorSetL_iff_negL_negR.mp b.property, ← negR_mul_eq_impR_negR a.val b.val]
      have hlhs :
          impR (negL x.val) (negL (impR (negL (negR y.val)) (negR (negL x.val)))) =
              x.val ⊔ y.val := by
        rw [hmul ⟨negL x.val, negL_mem_annihilatorSetL x.val⟩ y,
          hg.mvAdd_eq_impL x.property (negL_mem_annihilatorSetL _), negR_negL_negR,
          negR_mul_eq_impR_negR,
          mem_annihilatorSetR_iff_negR_negL.mp (hg.annihilatorSetL_eq_annihilatorSetR ▸ x.property),
          IsGood.impL_impR_eq_sup x.property y.property]
      have hrhs :
          impR (negL (negL (impR (negL (negR (negR y.val))) (negR x.val)))) y.val =
              y.val ⊔ x.val := by
        rw [hmul x ⟨negR y.val, hg.negR_mem_annihilatorSetL y.val⟩, hg (x.val * negR y.val),
          negL_negR_negL, negL_mul_eq_impL_negL, mem_annihilatorSetL_iff_negL_negR.mp y.property,
          hg.impR_impL_eq_sup y.property x.property]
      change impR (negL x.val) (negL (impR (negL (negR y.val)) (negR (negL x.val)))) =
        impR (negL (negL (impR (negL (negR (negR y.val))) (negR x.val)))) y.val
      rw [hlhs, hrhs, sup_comm]
    lukasiewicz_inf x y := Subtype.ext <| by
      have hlhs :
          negL (impR (negL (negR (impR (negL (negR x.val)) y.val))) (negR x.val)) =
              x.val ⊓ y.val := by
        rw [mem_annihilatorSetL_iff_negL_negR.mp x.property,
          mem_annihilatorSetL_iff_negL_negR.mp (hg.impR_mem_annihilatorSetL x.val y.property),
          ← negR_mul_eq_impR_negR x.val (impR x.val y.val), ← inf_eq_mul_impR,
          mem_annihilatorSetL_iff_negL_negR.mp (inf_mem_annihilatorSetL x.property y.property)]
      have hrhs :
          negL (impR (negL (negR y.val)) (negR (impR (negL x.val) (negL y.val)))) =
              x.val ⊓ y.val := by
        rw [mem_annihilatorSetL_iff_negL_negR.mp y.property,
          hg.mvAdd_eq_impL x.property (negL_mem_annihilatorSetL y.val),
          mem_annihilatorSetR_iff_negR_negL.mp (hg.annihilatorSetL_eq_annihilatorSetR ▸ y.property),
          ← negR_mul_eq_impR_negR (impL y.val x.val) y.val, ← inf_eq_impL_mul, inf_comm,
          mem_annihilatorSetL_iff_negL_negR.mp (inf_mem_annihilatorSetL x.property y.property)]
      exact hlhs.trans hrhs.symm
    pNegR_pNegL x := Subtype.ext (mem_annihilatorSetL_iff_negL_negR.mp x.property)
    bot_eq_zero' := rfl
    top_eq_one' := rfl
    le_iff_pNegL_add_eq_one x y := by
      change x.val ≤ y.val ↔ Subtype.mk (impR (negL (negR x.val)) y.val) _ = ⟨1, _⟩
      rw [Subtype.mk.injEq, mem_annihilatorSetL_iff_negL_negR.mp x.property, le_iff_impR_eq_one] }

/-- On any good `PseudoBLAlgebra L`, the right annihilator set `annihilatorSetR L` carries the
identical `PseudoMVAlgebra` structure with `x + y = impR (negL x) y`, `pNegL = negR`,
`pNegR = negL`, and lattice operations inherited from `L`. -/
@[expose, instance_reducible]
def IsGood.pseudoMVAlgebraAnnihilatorR (hg : IsGood L) :
    PseudoMVAlgebra (annihilatorSetR L) :=
  let mvL := hg.pseudoMVAlgebraAnnihilatorL
  let hEq : annihilatorSetL L = annihilatorSetR L := hg.annihilatorSetL_eq_annihilatorSetR
  let toL (x : annihilatorSetR L) : annihilatorSetL L := ⟨x.val, hEq.symm ▸ x.property⟩
  let toR (x : annihilatorSetL L) : annihilatorSetR L := ⟨x.val, hEq ▸ x.property⟩
  let z0 : annihilatorSetR L := ⟨0, zero_mem_annihilatorSetR⟩
  let addOp (x y : annihilatorSetR L) : annihilatorSetR L := toR (mvL.add (toL x) (toL y))
  let addMon : AddMonoid (annihilatorSetR L) :=
    { zero := z0
      add := addOp
      add_assoc x y z := Subtype.ext <|
        congrArg (Subtype.val : annihilatorSetL L → L) (mvL.add_assoc (toL x) (toL y) (toL z))
      zero_add x := Subtype.ext <|
        congrArg (Subtype.val : annihilatorSetL L → L) (mvL.zero_add (toL x))
      add_zero x := Subtype.ext <|
        congrArg (Subtype.val : annihilatorSetL L → L) (mvL.add_zero (toL x))
      nsmul := @nsmulRec _ ⟨z0⟩ ⟨addOp⟩
      nsmul_zero _ := rfl
      nsmul_succ _ _ := rfl }
  { __ := addMon
    __ := instDistribLatticeAnnihilatorR
    __ := instBoundedOrderAnnihilatorR
    one := ⟨1, one_mem_annihilatorSetR⟩
    pNegL x := toR (mvL.pNegL (toL x))
    pNegR x := toR (mvL.pNegR (toL x))
    add_one x := Subtype.ext <|
      congrArg (Subtype.val : annihilatorSetL L → L) (mvL.add_one (toL x))
    one_add x := Subtype.ext <|
      congrArg (Subtype.val : annihilatorSetL L → L) (mvL.one_add (toL x))
    pNegL_one := Subtype.ext negR_one
    pNegR_one := Subtype.ext negL_one
    pNegR_pNegL_add x y := Subtype.ext <|
      congrArg (Subtype.val : annihilatorSetL L → L) (mvL.pNegR_pNegL_add (toL x) (toL y))
    lukasiewicz_sup_comm x y := Subtype.ext <|
      congrArg (Subtype.val : annihilatorSetL L → L) (mvL.lukasiewicz_sup_comm (toL x) (toL y))
    lukasiewicz_sup_bridge x y := Subtype.ext <|
      congrArg (Subtype.val : annihilatorSetL L → L) (mvL.lukasiewicz_sup_bridge (toL x) (toL y))
    lukasiewicz_inf x y := Subtype.ext <|
      congrArg (Subtype.val : annihilatorSetL L → L) (mvL.lukasiewicz_inf (toL x) (toL y))
    pNegR_pNegL x := Subtype.ext <|
      congrArg (Subtype.val : annihilatorSetL L → L) (mvL.pNegR_pNegL (toL x))
    bot_eq_zero' := rfl
    top_eq_one' := rfl
    le_iff_pNegL_add_eq_one x y := by
      have h := mvL.le_iff_pNegL_add_eq_one (toL x) (toL y)
      change x.val ≤ y.val ↔
          toR (mvL.add (mvL.pNegL (toL x)) (toL y)) = ⟨1, one_mem_annihilatorSetR⟩
      rw [Subtype.ext_iff]
      exact h.trans Subtype.ext_iff }

/-- The induced `PseudoBLAlgebra` structure on `annihilatorSetL L` (via
`PseudoMVAlgebra.toPseudoBLAlgebra`) has `x * y = negL (negR (x.1 * y.1))`,
`impL x y = impL x.1 y.1`, and `impR x y = impR x.1 y.1`. -/
@[expose, instance_reducible]
def IsGood.pseudoBLAlgebraAnnihilatorL (hg : IsGood L) :
    PseudoBLAlgebra (annihilatorSetL L) :=
  let _ : PseudoMVAlgebra (annihilatorSetL L) := hg.pseudoMVAlgebraAnnihilatorL
  PseudoMVAlgebra.toPseudoBLAlgebra (annihilatorSetL L)

/-- The induced `PseudoBLAlgebra` structure on `annihilatorSetR L` on a good `PseudoBLAlgebra`. -/
@[expose, instance_reducible]
def IsGood.pseudoBLAlgebraAnnihilatorR (hg : IsGood L) :
    PseudoBLAlgebra (annihilatorSetR L) :=
  let _ : PseudoMVAlgebra (annihilatorSetR L) := hg.pseudoMVAlgebraAnnihilatorR
  PseudoMVAlgebra.toPseudoBLAlgebra (annihilatorSetR L)

lemma IsGood.pseudoBLAlgebraAnnihilatorL_mul (hg : IsGood L)
    (x y : annihilatorSetL L) :
    let _ : PseudoBLAlgebra (annihilatorSetL L) := hg.pseudoBLAlgebraAnnihilatorL
    (x * y).val = negL (negR (x.val * y.val)) := by
  let _ : PseudoMVAlgebra (annihilatorSetL L) := hg.pseudoMVAlgebraAnnihilatorL
  change negL (impR (negL (negR y.val)) (negR x.val)) = negL (negR (x.val * y.val))
  rw [mem_annihilatorSetL_iff_negL_negR.mp y.property, ← negR_mul_eq_impR_negR x.val y.val]

lemma IsGood.pseudoBLAlgebraAnnihilatorL_impL (hg : IsGood L)
    (x y : annihilatorSetL L) :
    let _ : PseudoBLAlgebra (annihilatorSetL L) := hg.pseudoBLAlgebraAnnihilatorL
    (PseudoBLAlgebra.impL x y).val = PseudoBLAlgebra.impL x.val y.val := by
  let _ : PseudoMVAlgebra (annihilatorSetL L) := hg.pseudoMVAlgebraAnnihilatorL
  change impR (negL y.val) (negL x.val) = impL x.val y.val
  rw [hg.mvAdd_eq_impL y.property (negL_mem_annihilatorSetL x.val),
    mem_annihilatorSetR_iff_negR_negL.mp (hg.annihilatorSetL_eq_annihilatorSetR ▸ x.property)]

lemma IsGood.pseudoBLAlgebraAnnihilatorL_impR (hg : IsGood L)
    (x y : annihilatorSetL L) :
    let _ : PseudoBLAlgebra (annihilatorSetL L) := hg.pseudoBLAlgebraAnnihilatorL
    (PseudoBLAlgebra.impR x y).val = PseudoBLAlgebra.impR x.val y.val := by
  let _ : PseudoMVAlgebra (annihilatorSetL L) := hg.pseudoMVAlgebraAnnihilatorL
  change impR (negL (negR x.val)) y.val = impR x.val y.val
  rw [mem_annihilatorSetL_iff_negL_negR.mp x.property]

end GoodProperties

section DenseSetoid

variable {L : Type*} [PseudoBLAlgebra L]

/-- Left Glivenko dense-implication lemma: `impL (negR (negL b)) b ∈ denseSetL L`
(`negL (impL (negR (negL b)) b) = 0`) in every `PseudoBLAlgebra L`. -/
theorem negL_impL_negR_negL (b : L) : negL (impL (negR (negL b)) b) = 0 := by
  let d : L := negR (negL b)
  let v : L := impL d b
  have hvd : v * d = b := (inf_eq_impL_mul d b).symm.trans (inf_eq_right.mpr (le_negR_negL b))
  have hb_le : b ≤ v := (le_impL_iff d b b).mpr (mul_le_left b d)
  have hnb_le : negL b ≤ v :=
    (le_impL_iff d b (negL b)).mpr ((self_mul_negR (negL b)).trans_le (zero_le b))
  have hnb_eq : impL v (negL b) = negL b := by
    calc
      impL v (negL b) = impL v (negL d) := by rw [negL_negR_negL]
      _ = negL (v * d) := (negL_mul_eq_impL_negL v d).symm
      _ = negL b := by rw [hvd]
  have hnb_mul : negL b * v = negL b := by
    calc
      negL b * v = impL v (negL b) * v := by rw [hnb_eq]
      _ = v ⊓ negL b := (inf_eq_impL_mul v (negL b)).symm
      _ = negL b := inf_eq_right.mpr hnb_le
  have hnv_eq : negL v = impL (negL b) (negL v) * negL b := by
    rw [← inf_eq_impL_mul, inf_eq_right.mpr (negL_anti hb_le)]
  calc
    negL v = impL (negL b) (negL v) * negL b := hnv_eq
    _ = impL (negL b) (negL v) * (negL b * v) := by rw [hnb_mul]
    _ = (impL (negL b) (negL v) * negL b) * v := (mul_assoc _ _ _).symm
    _ = negL v * v := by rw [← hnv_eq]
    _ = 0 := negL_mul_self v

/-- Right Glivenko dense-implication lemma: `impR (negL (negR b)) b ∈ denseSetR L`
(`negR (impR (negL (negR b)) b) = 0`) in every `PseudoBLAlgebra L`. -/
theorem negR_impR_negL_negR (b : L) : negR (impR (negL (negR b)) b) = 0 := by
  let c : L := negL (negR b)
  let w : L := impR c b
  have hcw : c * w = b := (inf_eq_mul_impR c b).symm.trans (inf_eq_right.mpr (le_negL_negR b))
  have hb_le : b ≤ w := (le_impR_iff c b b).mpr (mul_le_right c b)
  have hnb_le : negR b ≤ w :=
    (le_impR_iff c b (negR b)).mpr ((negL_mul_self (negR b)).trans_le (zero_le b))
  have hnb_eq : impR w (negR b) = negR b := by
    calc
      impR w (negR b) = impR w (negR c) := by rw [negR_negL_negR]
      _ = negR (c * w) := (negR_mul_eq_impR_negR c w).symm
      _ = negR b := by rw [hcw]
  have hmul_nb : w * negR b = negR b := by
    calc
      w * negR b = w * impR w (negR b) := by rw [hnb_eq]
      _ = w ⊓ negR b := (inf_eq_mul_impR w (negR b)).symm
      _ = negR b := inf_eq_right.mpr hnb_le
  have hnw_eq : negR w = negR b * impR (negR b) (negR w) := by
    rw [← inf_eq_mul_impR, inf_eq_right.mpr (negR_anti hb_le)]
  calc
    negR w = negR b * impR (negR b) (negR w) := hnw_eq
    _ = (w * negR b) * impR (negR b) (negR w) := by rw [hmul_nb]
    _ = w * (negR b * impR (negR b) (negR w)) := mul_assoc _ _ _
    _ = w * negR w := by rw [← hnw_eq]
    _ = 0 := self_mul_negR w

/-- On a good `PseudoBLAlgebra L`, `denseSetL L = denseSetR L` (`negL x = 0 ↔ negR x = 0`). -/
theorem IsGood.denseSetL_eq_denseSetR (hg : IsGood L) : denseSetL L = denseSetR L := by
  ext x
  simp only [mem_denseSetL_iff, mem_denseSetR_iff]
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · have h := hg x
    rw [hL, negR_zero] at h
    exact negL_eq_one_iff.mp h
  · have h := (hg x).symm
    rw [hR, negL_zero] at h
    exact negR_eq_one_iff.mp h

/-- Left Glivenko identity on a good `PseudoBLAlgebra L`:
`negL (negR (impL a b)) = impL a (negL (negR b))`. -/
theorem IsGood.negL_negR_impL (hg : IsGood L) (a b : L) :
    negL (negR (impL a b)) = impL a (negL (negR b)) := by
  apply le_antisymm
  · rw [le_impL_iff, le_negL_iff, mul_assoc]
    have h1 : a * negR b ≤ negR (impL a b) := by
      rw [le_negR_iff, ← mul_assoc, ← inf_eq_impL_mul]
      exact le_zero_iff.mp ((mul_le_mul_right inf_le_right _).trans_eq (self_mul_negR b))
    exact le_zero_iff.mp ((mul_le_mul_left h1 _).trans_eq (negL_mul_self _))
  · rw [le_negL_iff]
    let c : L := negL (negR b)
    have hvu : impL c b * impL a c ≤ impL a b := impL_mul_impL_le a c b
    have h0 : impL c b * (impL a c * negR (impL a b)) = 0 := by
      rw [← mul_assoc]
      exact le_zero_iff.mp ((mul_le_mul_right hvu _).trans_eq (self_mul_negR _))
    have hcb : impL c b ∈ denseSetL L := by
      change negL (impL (negL (negR b)) b) = 0
      rw [hg b]
      exact negL_impL_negR_negL b
    have hcbR : negR (impL c b) = 0 := by
      rwa [hg.denseSetL_eq_denseSetR, mem_denseSetR_iff] at hcb
    exact le_zero_iff.mp ((le_negR_iff.mpr h0).trans_eq hcbR)

/-- Right Glivenko identity on a good `PseudoBLAlgebra L`:
`negR (negL (impR a b)) = impR a (negR (negL b))`. -/
theorem IsGood.negR_negL_impR (hg : IsGood L) (a b : L) :
    negR (negL (impR a b)) = impR a (negR (negL b)) := by
  apply le_antisymm
  · rw [le_impR_iff, le_negR_iff, ← mul_assoc]
    have h1 : negL b * a ≤ negL (impR a b) := by
      rw [le_negL_iff, mul_assoc, ← inf_eq_mul_impR]
      exact le_zero_iff.mp ((mul_le_mul_left inf_le_right _).trans_eq (negL_mul_self b))
    exact le_zero_iff.mp ((mul_le_mul_right h1 _).trans_eq (self_mul_negR _))
  · rw [le_negR_iff]
    let d : L := negR (negL b)
    have hvu : impR a d * impR d b ≤ impR a b := impR_mul_impR_le a d b
    have h0 : (negL (impR a b) * impR a d) * impR d b = 0 := by
      rw [mul_assoc]
      exact le_zero_iff.mp ((mul_le_mul_left hvu _).trans_eq (negL_mul_self _))
    have hdb : impR d b ∈ denseSetR L := by
      change negR (impR (negR (negL b)) b) = 0
      rw [← hg b]
      exact negR_impR_negL_negR b
    have hdbL : negL (impR d b) = 0 := by
      rwa [← hg.denseSetL_eq_denseSetR, mem_denseSetL_iff] at hdb
    exact le_zero_iff.mp ((le_negL_iff.mpr h0).trans_eq hdbL)

/-- On a good `PseudoBLAlgebra L`, `negR b ≤ negR a ↔ impL a b ∈ denseSetL L`. -/
theorem IsGood.negR_le_negR_iff_impL_mem_denseSetL (hg : IsGood L) {a b : L} :
    negR b ≤ negR a ↔ impL a b ∈ denseSetL L := by
  rw [hg.denseSetL_eq_denseSetR, mem_denseSetR_iff, ← negL_eq_one_iff, hg.negL_negR_impL,
    impL_eq_one_iff]
  exact ⟨fun h ↦ (le_negL_negR a).trans (negL_anti h),
    fun h ↦ by have := negR_anti h; rwa [negR_negL_negR] at this⟩

/-- On a good `PseudoBLAlgebra L`, `negL b ≤ negL a ↔ impR a b ∈ denseSetR L`. -/
theorem IsGood.negL_le_negL_iff_impR_mem_denseSetR (hg : IsGood L) {a b : L} :
    negL b ≤ negL a ↔ impR a b ∈ denseSetR L := by
  rw [← hg.denseSetL_eq_denseSetR, mem_denseSetL_iff, ← negR_eq_one_iff, hg.negR_negL_impR,
    impR_eq_one_iff]
  exact ⟨fun h ↦ (le_negR_negL a).trans (negR_anti h),
    fun h ↦ by have := negL_anti h; rwa [negL_negR_negL] at this⟩

end DenseSetoid

section DenseQuotient

/-- Left-dense filter congruence `denseSetoidL L`: `x ≈ y` iff `negR x = negR y` (which on a good
`PseudoBLAlgebra` is equivalent to `impL x y ∈ denseSetL L ∧ impL y x ∈ denseSetL L`). -/
@[expose] def denseSetoidL (L : Type*) [PseudoBLAlgebra L] : Setoid L where
  r x y := negR x = negR y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Right-dense filter congruence `denseSetoidR L`: `x ≈ y` iff `negL x = negL y` (which on a good
`PseudoBLAlgebra` is equivalent to `impR x y ∈ denseSetR L ∧ impR y x ∈ denseSetR L`). -/
@[expose] def denseSetoidR (L : Type*) [PseudoBLAlgebra L] : Setoid L where
  r x y := negL x = negL y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Canonical partial order on `Quotient (denseSetoidL L)` (`[x] ≤ [y] ↔ negR y ≤ negR x`). -/
instance instPartialOrderQuotientDenseL {L : Type*} [PseudoBLAlgebra L] :
    PartialOrder (Quotient (denseSetoidL L)) where
  le := Quotient.lift₂ (fun x y ↦ negR y ≤ negR x)
    (fun _ _ _ _ hx hy ↦ propext ⟨fun h ↦ hy ▸ h.trans_eq hx, fun h ↦ hy.symm ▸ h.trans_eq hx.symm⟩)
  le_refl x := Quotient.inductionOn x fun _ ↦ le_rfl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ hxy hyz ↦ hyz.trans hxy
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ hxy hyx ↦
    Quotient.sound (le_antisymm hyx hxy)

/-- Canonical partial order on `Quotient (denseSetoidR L)` (`[x] ≤ [y] ↔ negL y ≤ negL x`). -/
instance instPartialOrderQuotientDenseR {L : Type*} [PseudoBLAlgebra L] :
    PartialOrder (Quotient (denseSetoidR L)) where
  le := Quotient.lift₂ (fun x y ↦ negL y ≤ negL x)
    (fun _ _ _ _ hx hy ↦ propext ⟨fun h ↦ hy ▸ h.trans_eq hx, fun h ↦ hy.symm ▸ h.trans_eq hx.symm⟩)
  le_refl x := Quotient.inductionOn x fun _ ↦ le_rfl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ hxy hyz ↦ hyz.trans hxy
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ hxy hyx ↦
    Quotient.sound (le_antisymm hyx hxy)

/-- Order isomorphism `Quotient (denseSetoidL L) ≃o annihilatorSetL L` sending `[x]` to
`negL (negR x)`. -/
@[expose] def quotientDenseOrderIsoAnnihilatorL (L : Type*) [PseudoBLAlgebra L] :
    Quotient (denseSetoidL L) ≃o annihilatorSetL L where
  toFun := Quotient.lift (fun x ↦ ⟨negL (negR x), negL_mem_annihilatorSetL _⟩)
    (fun _ _ h ↦ Subtype.ext (congrArg negL h))
  invFun a := Quotient.mk (denseSetoidL L) a.val
  left_inv x := Quotient.inductionOn x fun a ↦ Quotient.sound (negR_negL_negR a)
  right_inv a := Subtype.ext (mem_annihilatorSetL_iff_negL_negR.mp a.property)
  map_rel_iff' {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
    change negL (negR x) ≤ negL (negR y) ↔ negR y ≤ negR x
    exact ⟨fun h ↦ (negR_negL_negR y) ▸ (negR_negL_negR x) ▸ negR_anti h, negL_anti⟩

/-- Order isomorphism `Quotient (denseSetoidR L) ≃o annihilatorSetR L` sending `[x]` to
`negR (negL x)`. -/
@[expose] def quotientDenseOrderIsoAnnihilatorR (L : Type*) [PseudoBLAlgebra L] :
    Quotient (denseSetoidR L) ≃o annihilatorSetR L where
  toFun := Quotient.lift (fun x ↦ ⟨negR (negL x), negR_mem_annihilatorSetR _⟩)
    (fun _ _ h ↦ Subtype.ext (congrArg negR h))
  invFun a := Quotient.mk (denseSetoidR L) a.val
  left_inv x := Quotient.inductionOn x fun a ↦ Quotient.sound (negL_negR_negL a)
  right_inv a := Subtype.ext (mem_annihilatorSetR_iff_negR_negL.mp a.property)
  map_rel_iff' {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
    change negR (negL x) ≤ negR (negL y) ↔ negL y ≤ negL x
    exact ⟨fun h ↦ (negL_negR_negL y) ▸ (negL_negR_negL x) ▸ negL_anti h, negR_anti⟩

end DenseQuotient

section MonolithDecomposition

/-- Predicate asserting that `m : L` is a *monolith* (unique minimum nonzero element) of a
`PseudoBLAlgebra L`: `m ≠ 0` and `∀ x : L, x ≠ 0 → m ≤ x`. -/
@[expose] def HasMonolith (L : Type*) [PseudoBLAlgebra L] (m : L) : Prop :=
  m ≠ 0 ∧ ∀ x : L, x ≠ 0 → m ≤ x

namespace HasMonolith

section AnyPseudoBL

variable {L : Type*} [PseudoBLAlgebra L] {m : L}

theorem ne_zero (hm : HasMonolith L m) : m ≠ 0 := hm.1

theorem le_of_ne_zero (hm : HasMonolith L m) {x : L} (hx : x ≠ 0) : m ≤ x := hm.2 x hx

theorem nontrivial (hm : HasMonolith L m) : Nontrivial L := ⟨⟨m, 0, hm.1⟩⟩

/-- In a `PseudoBLAlgebra` with monolith `m`, the meet of any two nonzero elements is nonzero. -/
theorem inf_ne_zero (hm : HasMonolith L m) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : a ⊓ b ≠ 0 :=
  fun h ↦ hm.1 (le_zero_iff.mp ((le_inf (hm.2 a ha) (hm.2 b hb)).trans_eq h))

/-- Every proper element `x ≠ 1` of `annihilatorSetL L` satisfies `x ≤ negL m`. -/
theorem le_negL_monolith (hm : HasMonolith L m) {x : L}
    (hx : x ∈ annihilatorSetL L) (hx1 : x ≠ 1) : x ≤ negL m := by
  have hnr : negR x ≠ 0 := fun h0 ↦
    hx1 ((mem_annihilatorSetL_iff_negL_negR.mp hx).symm.trans (by rw [h0, negL_zero]))
  rw [← mem_annihilatorSetL_iff_negL_negR.mp hx]
  exact negL_anti (hm.2 _ hnr)

/-- Every proper element `x ≠ 1` of `annihilatorSetR L` satisfies `x ≤ negR m`. -/
theorem le_negR_monolith (hm : HasMonolith L m) {x : L}
    (hx : x ∈ annihilatorSetR L) (hx1 : x ≠ 1) : x ≤ negR m := by
  have hnl : negL x ≠ 0 := fun h0 ↦
    hx1 ((mem_annihilatorSetR_iff_negR_negL.mp hx).symm.trans (by rw [h0, negR_zero]))
  rw [← mem_annihilatorSetR_iff_negR_negL.mp hx]
  exact negR_anti (hm.2 _ hnl)

/-- In any `PseudoBLAlgebra` with a monolith `m`, `annihilatorSetL L` is linearly ordered. -/
theorem le_total_annihilatorSetL (hm : HasMonolith L m) {x y : L}
    (hx : x ∈ annihilatorSetL L) (hy : y ∈ annihilatorSetL L) :
    x ≤ y ∨ y ≤ x := by
  by_contra! h
  have hxy1 : impL x y ≠ 1 := fun h1 ↦ h.1 (impL_eq_one_iff.mp h1)
  have hyx1 : impL y x ≠ 1 := fun h1 ↦ h.2 (impL_eq_one_iff.mp h1)
  have h1 : (1 : L) ≤ negL m := by
    rw [← impL_sup_impL x y]
    exact sup_le (hm.le_negL_monolith (impL_mem_annihilatorSetL x hy) hxy1)
      (hm.le_negL_monolith (impL_mem_annihilatorSetL y hx) hyx1)
  exact hm.1 (negL_eq_one_iff.mp (one_le_iff.mp h1))

/-- In any `PseudoBLAlgebra` with a monolith `m`, `annihilatorSetR L` is linearly ordered. -/
theorem le_total_annihilatorSetR (hm : HasMonolith L m) {x y : L}
    (hx : x ∈ annihilatorSetR L) (hy : y ∈ annihilatorSetR L) :
    x ≤ y ∨ y ≤ x := by
  by_contra! h
  have hxy1 : impR x y ≠ 1 := fun h1 ↦ h.1 (impR_eq_one_iff.mp h1)
  have hyx1 : impR y x ≠ 1 := fun h1 ↦ h.2 (impR_eq_one_iff.mp h1)
  have h1 : (1 : L) ≤ negR m := by
    rw [← impR_sup_impR x y]
    exact sup_le (hm.le_negR_monolith (impR_mem_annihilatorSetR x hy) hxy1)
      (hm.le_negR_monolith (impR_mem_annihilatorSetR y hx) hyx1)
  exact hm.1 (negR_eq_one_iff.mp (one_le_iff.mp h1))

/-- Dichotomy of the monolith square: either `m * m = m` (in which case `negL m = 0` and
`negR m = 0`) or `m * m = 0` (in which case `negL m ≠ 0` and `negR m ≠ 0`). -/
theorem mul_self_eq_or_eq_zero (hm : HasMonolith L m) :
    (m * m = m ∧ negL m = 0 ∧ negR m = 0) ∨ (m * m = 0 ∧ negL m ≠ 0 ∧ negR m ≠ 0) := by
  by_cases hm2 : m * m = 0
  · right
    refine ⟨hm2, fun hL ↦ hm.1 ?_, fun hR ↦ hm.1 ?_⟩
    · exact le_zero_iff.mp ((le_negL_iff.mpr hm2).trans_eq hL)
    · exact le_zero_iff.mp ((le_negR_iff.mpr hm2).trans_eq hR)
  · left
    have hmm : m * m = m := le_antisymm (mul_le_left m m) (hm.2 (m * m) hm2)
    refine ⟨hmm, ?_, ?_⟩
    · by_contra hL
      exact hm.inf_ne_zero hm.1 hL (inf_negL_eq_zero_of_mul_self_eq hmm)
    · by_contra hR
      exact hm.inf_ne_zero hm.1 hR (inf_negR_eq_zero_of_mul_self_eq hmm)

private lemma succL_lt (hm : HasMonolith L m) {a : L}
    (ha : a ∈ annihilatorSetL L) (ha1 : a ≠ 1) :
    a < negL (negR a * negR m) := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [negL_mul_eq_impL_negL, le_impL_iff, self_mul_negR]
    exact zero_le _
  · intro heq
    have heq' : impL (negR a) (negL (negR m)) = a := by
      rw [← negL_mul_eq_impL_negL]; exact heq.symm
    have hinf : negR a ⊓ negL (negR m) = 0 := by
      calc
        negR a ⊓ negL (negR m) = impL (negR a) (negL (negR m)) * negR a := inf_eq_impL_mul _ _
        _ = a * negR a := by rw [heq']
        _ = 0 := self_mul_negR a
    have hna : negR a ≠ 0 := fun h0 ↦
      ha1 ((mem_annihilatorSetL_iff_negL_negR.mp ha).symm.trans (by rw [h0, negL_zero]))
    have hnv : negL (negR m) ≠ 0 := fun h0 ↦ hm.1 (le_zero_iff.mp ((le_negL_negR m).trans_eq h0))
    exact hm.inf_ne_zero hna hnv hinf

private lemma succL_le_of_lt (hm : HasMonolith L m) {a b : L}
    (ha : a ∈ annihilatorSetL L) (hb : b ∈ annihilatorSetL L) (hab : a < b) :
    negL (negR a * negR m) ≤ b := by
  have hnb_lt : negR b < negR a := by
    refine lt_of_le_of_ne (negR_anti hab.le) fun heq ↦ hab.ne ?_
    rw [← mem_annihilatorSetL_iff_negL_negR.mp ha, ← mem_annihilatorSetL_iff_negL_negR.mp hb, heq]
  have himp_ne : impR (negR a) (negR b) ≠ 1 :=
    fun h1 ↦ hnb_lt.not_ge (impR_eq_one_iff.mp h1)
  have himp_le : impR (negR a) (negR b) ≤ negR m :=
    hm.le_negR_monolith (impR_mem_annihilatorSetR _ (negR_mem_annihilatorSetR b)) himp_ne
  have hmul_le : negR b ≤ negR a * negR m := by
    calc
      negR b = negR a ⊓ negR b := (inf_eq_right.mpr hnb_lt.le).symm
      _ = negR a * impR (negR a) (negR b) := inf_eq_mul_impR _ _
      _ ≤ negR a * negR m := mul_le_mul_left himp_le (negR a)
  exact (negL_anti hmul_le).trans_eq (mem_annihilatorSetL_iff_negL_negR.mp hb)

private lemma predL_lt (hm : HasMonolith L m) {b : L}
    (hb : b ∈ annihilatorSetL L) (hb0 : b ≠ 0) :
    negL (negR (negL m * b)) < b := by
  have hle : negL (negR (negL m * b)) ≤ b :=
    (negL_anti (negR_anti (mul_le_right (negL m) b))).trans_eq
      (mem_annihilatorSetL_iff_negL_negR.mp hb)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnr : negR (negL m * b) = negR b := by
    calc
      negR (negL m * b) = negR (negL (negR (negL m * b))) := (negR_negL_negR _).symm
      _ = negR b := congrArg negR heq
  have hinf : b ⊓ negR (negL m) = 0 := by
    calc
      b ⊓ negR (negL m) = b * impR b (negR (negL m)) := inf_eq_mul_impR _ _
      _ = b * negR (negL m * b) := by rw [negR_mul_eq_impR_negR]
      _ = b * negR b := by rw [hnr]
      _ = 0 := self_mul_negR b
  have hnu : negR (negL m) ≠ 0 := fun h0 ↦ hm.1 (le_zero_iff.mp ((le_negR_negL m).trans_eq h0))
  exact hm.inf_ne_zero hb0 hnu hinf

private lemma le_predL_of_lt (hm : HasMonolith L m) {x b : L}
    (hx : x ∈ annihilatorSetL L) (hxb : x < b) :
    x ≤ negL (negR (negL m * b)) := by
  have himp_ne : impL b x ≠ 1 := fun h1 ↦ hxb.not_ge (impL_eq_one_iff.mp h1)
  have himp_le : impL b x ≤ negL m :=
    hm.le_negL_monolith (impL_mem_annihilatorSetL b hx) himp_ne
  calc
    x = b ⊓ x := (inf_eq_right.mpr hxb.le).symm
    _ = impL b x * b := inf_eq_impL_mul b x
    _ ≤ negL m * b := mul_le_mul_right himp_le b
    _ ≤ negL (negR (negL m * b)) := le_negL_negR _

/-- In a `PseudoBLAlgebra L` admitting a monolith `m` such that every subset of `annihilatorSetL L`
has a least upper bound in `annihilatorSetL L` (automatic whenever `L` is a `CompleteLattice`),
`annihilatorSetL L` is finite and `(negL m) ^ N = 0` for some `N : ℕ`. -/
theorem finite_annihilatorSetL_of_isLUB (hm : HasMonolith L m)
    (hlub : ∀ S : Set L, S ⊆ annihilatorSetL L → ∃ b ∈ annihilatorSetL L,
      (∀ x ∈ S, x ≤ b) ∧ ∀ z ∈ annihilatorSetL L, (∀ x ∈ S, x ≤ z) → b ≤ z) :
    (annihilatorSetL L).Finite ∧ ∃ N : ℕ, (negL m) ^ N = 0 := by
  classical
  rcases hm.mul_self_eq_or_eq_zero with ⟨_, hL0, _⟩ | ⟨_, _, _⟩
  · refine ⟨((Set.finite_singleton (1 : L)).insert (0 : L)).subset fun x hx ↦ ?_,
      ⟨1, by rw [pow_one, hL0]⟩⟩
    by_cases hx1 : x = 1
    · exact Or.inr hx1
    · exact Or.inl (le_zero_iff.mp ((hm.le_negL_monolith hx hx1).trans_eq hL0))
  · let step (a : L) : L := negL (negR a * negR m)
    have hstep_mem (a : L) : step a ∈ annihilatorSetL L := negL_mem_annihilatorSetL _
    have hiter_mem (k : ℕ) : step^[k] 0 ∈ annihilatorSetL L := by
      induction k with
      | zero => exact zero_mem_annihilatorSetL
      | succ k _ => rw [Function.iterate_succ_apply']; exact hstep_mem _
    have hreach : ∃ N : ℕ, step^[N] 0 = 1 := by
      by_contra! hne1
      have hstrict : StrictMono (fun k : ℕ ↦ step^[k] 0) :=
        strictMono_nat_of_lt_succ fun k ↦ by
          rw [Function.iterate_succ_apply']
          exact succL_lt hm (hiter_mem k) (hne1 k)
      let S : Set L := Set.range (fun k : ℕ ↦ step^[k] 0)
      have hSsub : S ⊆ annihilatorSetL L := by rintro _ ⟨k, rfl⟩; exact hiter_mem k
      obtain ⟨b, hbA, hub, hleast⟩ := hlub S hSsub
      have hb0 : b ≠ 0 := by
        have h01 : (0 : L) < step^[1] 0 := hstrict Nat.zero_lt_one
        exact fun h0 ↦ h01.ne' (le_zero_iff.mp ((hub _ ⟨1, rfl⟩).trans_eq h0))
      let p : L := negL (negR (negL m * b))
      have hp_lt : p < b := predL_lt hm hbA hb0
      have hnot_ub : ¬ ∀ x ∈ S, x ≤ p := fun hp ↦
        hp_lt.not_ge (hleast p (negL_mem_annihilatorSetL _) hp)
      push Not at hnot_ub
      rcases hnot_ub with ⟨_, ⟨k, rfl⟩, hnot_le⟩
      have hkb_lt : step^[k] 0 < b :=
        (hstrict (Nat.lt_succ_self k)).trans_le (hub _ ⟨k + 1, rfl⟩)
      exact hnot_le (le_predL_of_lt hm (hiter_mem k) hkb_lt)
    obtain ⟨N, hN⟩ := hreach
    have hsub : annihilatorSetL L ⊆ (Finset.range (N + 1)).image (fun k ↦ step^[k] 0) := by
      intro x hx
      have hex : ∃ k ≤ N, x ≤ step^[k] 0 := ⟨N, le_rfl, hN.symm ▸ le_one x⟩
      have hk₀ : Nat.find hex ≤ N ∧ x ≤ step^[Nat.find hex] 0 := Nat.find_spec hex
      have heq : x = step^[Nat.find hex] 0 := by
        rcases eq_or_lt_of_le hk₀.2 with h | hlt
        · exact h
        · cases hk0 : Nat.find hex with
          | zero =>
            rw [hk0, Function.iterate_zero_apply] at hlt
            exact False.elim (hlt.not_ge (zero_le x))
          | succ j =>
            rw [hk0] at hlt
            have hj_lt : j < Nat.find hex := by rw [hk0]; exact Nat.lt_succ_self j
            have hj : ¬ (j ≤ N ∧ x ≤ step^[j] 0) := Nat.find_min hex hj_lt
            have hj_le_N : j ≤ N := by
              have h1 := hk₀.1
              rw [hk0] at h1
              exact Nat.le_of_succ_le h1
            have hx_not_le : ¬ x ≤ step^[j] 0 := fun hle ↦ hj ⟨hj_le_N, hle⟩
            have hlt_x : step^[j] 0 < x := lt_of_le_of_ne
              ((hm.le_total_annihilatorSetL (hiter_mem j) hx).resolve_right hx_not_le)
              (fun he ↦ hx_not_le he.symm.le)
            have hsucc_le : step^[j + 1] 0 ≤ x := by
              rw [Function.iterate_succ_apply']
              exact succL_le_of_lt hm (hiter_mem j) hx hlt_x
            exact False.elim (hlt.not_ge hsucc_le)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨Nat.find hex, Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀.1), heq.symm⟩)
    have hfin : (annihilatorSetL L).Finite := (Finset.finite_toSet _).subset hsub
    let pred (b : L) : L := negL (negR (negL m * b))
    have hpred_pow (k : ℕ) : (negL m) ^ k ≤ pred^[k] 1 := by
      induction k with
      | zero => rw [pow_zero]; exact le_rfl
      | succ k ih =>
        rw [pow_succ', Function.iterate_succ_apply']
        exact (mul_le_mul_left ih (negL m)).trans (le_negL_negR _)
    have hpred_mem (k : ℕ) : pred^[k] 1 ∈ annihilatorSetL L := by
      induction k with
      | zero => exact one_mem_annihilatorSetL
      | succ k _ => rw [Function.iterate_succ_apply']; exact negL_mem_annihilatorSetL _
    have hzero : ∃ M : ℕ, pred^[M] 1 = 0 := by
      by_contra! hne0
      have hanti : StrictAnti (fun k : ℕ ↦ pred^[k] 1) :=
        strictAnti_nat_of_succ_lt fun k ↦ by
          rw [Function.iterate_succ_apply']
          exact predL_lt hm (hpred_mem k) (hne0 k)
      exact Set.Infinite.not_finite
        (Set.infinite_range_of_injective hanti.injective)
        (hfin.subset (by rintro _ ⟨k, rfl⟩; exact hpred_mem k))
    rcases hzero with ⟨M, hM⟩
    exact ⟨hfin, M, le_zero_iff.mp ((hpred_pow M).trans_eq hM)⟩

/-- Whenever `annihilatorSetL L` is finite and `(negL m) ^ N = 0` in a `PseudoBLAlgebra L` with
monolith `m`, the left and right dense sets coincide (`denseSetL L = denseSetR L`) and `L` is good
(`IsGood L`). -/
theorem denseSetL_eq_denseSetR_and_isGood_of_finite (hm : HasMonolith L m)
    (hfin : (annihilatorSetL L).Finite) (hpow : ∃ N : ℕ, (negL m) ^ N = 0) :
    denseSetL L = denseSetR L ∧ IsGood L := by
  have hR_to_L {y : L} (hy : y ∈ denseSetR L) : y ∈ denseSetL L := by
    rw [mem_denseSetL_iff]
    by_contra hu0
    let u (k : ℕ) : L := negL (y ^ (k + 1))
    have hy_pow (n : ℕ) : y ^ n ∈ denseSetR L := by
      induction n with
      | zero => rw [pow_zero]; exact one_mem_denseSetR
      | succ n ih => rw [pow_succ]; exact mul_mem_denseSetR ih hy
    have hu_mem (k : ℕ) : u k ∈ annihilatorSetL L := negL_mem_annihilatorSetL _
    have hu_mono : StrictMono u :=
      strictMono_nat_of_lt_succ fun k ↦ by
        have hle : u k ≤ u (k + 1) :=
          negL_anti ((pow_succ y (k + 1)).le.trans (mul_le_left (y ^ (k + 1)) y))
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have h2k : negL (y ^ (2 * (k + 1))) = u k := by
          have step_eq : ∀ d : ℕ, negL (y ^ (d + (k + 1))) = u k := by
            intro d
            induction d with
            | zero => simp [u]
            | succ d ih =>
              have h1 : y ^ (d + 1 + (k + 1)) = y * y ^ (d + (k + 1)) := by
                rw [show d + 1 + (k + 1) = (d + (k + 1)) + 1 by omega, pow_succ']
              rw [h1, negL_mul_eq_impL_negL, ih]
              have h2 : y ^ (k + 1 + 1) = y * y ^ (k + 1) := pow_succ' y (k + 1)
              calc
                impL y (u k) = negL (y * y ^ (k + 1)) := (negL_mul_eq_impL_negL y _).symm
                _ = u (k + 1) := by simp only [u, h2]
                _ = u k := heq.symm
          simpa [two_mul] using step_eq (k + 1)
        have hinf : y ^ (k + 1) ⊓ u k = 0 := by
          calc
            y ^ (k + 1) ⊓ u k = impL (y ^ (k + 1)) (u k) * y ^ (k + 1) := inf_eq_impL_mul _ _
            _ = negL (y ^ (k + 1) * y ^ (k + 1)) * y ^ (k + 1) := by
              rw [← negL_mul_eq_impL_negL]
            _ = negL (y ^ (2 * (k + 1))) * y ^ (k + 1) := by rw [← pow_add, ← two_mul]
            _ = u k * y ^ (k + 1) := by rw [h2k]
            _ = 0 := negL_mul_self _
        have hyk0 : y ^ (k + 1) ≠ 0 := fun h0 ↦ by
          have h1 : negR (y ^ (k + 1)) = 0 := hy_pow (k + 1)
          rw [h0, negR_zero] at h1
          exact hm.1 (le_zero_iff.mp ((le_one m).trans_eq h1))
        have hyk_le : ∀ n : ℕ, y ^ (n + 1) ≤ y := fun n ↦ by
          induction n with
          | zero => simp
          | succ j ih => rw [pow_succ]; exact (mul_le_left _ _).trans ih
        have huk0 : u k ≠ 0 := fun h0 ↦ hu0 <| le_zero_iff.mp <|
          (negL_anti (hyk_le k)).trans_eq h0
        exact hm.inf_ne_zero hyk0 huk0 hinf
    exact Set.Infinite.not_finite
      (Set.infinite_range_of_injective hu_mono.injective)
      (hfin.subset (by rintro _ ⟨k, rfl⟩; exact hu_mem k))
  have hL_to_R {x : L} (hx : x ∈ denseSetL L) : x ∈ denseSetR L := by
    rw [mem_denseSetR_iff]
    by_contra hv0
    obtain ⟨N, hN⟩ := hpow
    have hx_pow (n : ℕ) : x ^ n ∈ denseSetL L := by
      induction n with
      | zero => rw [pow_zero]; exact one_mem_denseSetL
      | succ n ih => rw [pow_succ]; exact mul_mem_denseSetL ih hx
    have hb_ne1 : negL (negR x) ≠ 1 := fun h1 ↦
      hv0 (by have := congrArg negR h1; rwa [negR_negL_negR, negR_one] at this)
    have hx_le : x ≤ negL m :=
      (le_negL_negR x).trans (hm.le_negL_monolith (negL_mem_annihilatorSetL _) hb_ne1)
    have hpow_le : ∀ k : ℕ, x ^ k ≤ (negL m) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ]; exact mul_le_mul ih hx_le
    have hxN0 : x ^ N = 0 := le_zero_iff.mp ((hpow_le N).trans_eq hN)
    have h1 : negL (x ^ N) = 0 := hx_pow N
    rw [hxN0, negL_zero] at h1
    exact hm.1 (le_zero_iff.mp ((le_one m).trans_eq h1))
  have hdense : denseSetL L = denseSetR L := Set.ext fun x ↦ ⟨hL_to_R, hR_to_L⟩
  refine ⟨hdense, fun z ↦ le_antisymm ?_ ?_⟩
  · let b : L := negL (negR z)
    let w : L := impR b z
    have hbw : b * w = z := (inf_eq_mul_impR b z).symm.trans (inf_eq_right.mpr (le_negL_negR z))
    have hwL : negL w = 0 := hR_to_L (negR_impR_negL_negR z)
    have hnl : negL z = negL b := by
      calc
        negL z = negL (b * w) := by rw [hbw]
        _ = impL b (negL w) := negL_mul_eq_impL_negL b w
        _ = negL b := by rw [hwL, ← negL_def]
    exact (le_negR_negL b).trans_eq (congrArg negR hnl.symm)
  · let c : L := negR (negL z)
    let v : L := impL c z
    have hvc : v * c = z := (inf_eq_impL_mul c z).symm.trans (inf_eq_right.mpr (le_negR_negL z))
    have hvR : negR v = 0 := hL_to_R (negL_impL_negR_negL z)
    have hnr : negR z = negR c := by
      calc
        negR z = negR (v * c) := by rw [hvc]
        _ = impR c (negR v) := negR_mul_eq_impR_negR v c
        _ = negR c := by rw [hvR, ← negR_def]
    exact (le_negL_negR c).trans_eq (congrArg negL hnr.symm)

/-- Under finiteness of `annihilatorSetL L` and nilpotence of `negL m`, every proper annihilator
element `b ≠ 1` lies strictly below every dense element `d`, and `d` acts absorptively on `b`
under multiplication and both implications. -/
theorem annihilator_dense_absorption (hm : HasMonolith L m)
    (hfin : (annihilatorSetL L).Finite) (hpow : ∃ N : ℕ, (negL m) ^ N = 0)
    {b d : L} (hb : b ∈ annihilatorSetL L) (hb1 : b ≠ 1) (hd : d ∈ denseSetL L) :
    b ≤ d ∧ d * b = b ∧ b * d = b ∧ impL d b = b ∧ impR d b = b := by
  obtain ⟨hdense, hgood⟩ := hm.denseSetL_eq_denseSetR_and_isGood_of_finite hfin hpow
  obtain ⟨N, hN⟩ := hpow
  have hpow_zero {a : L} (ha : a ∈ annihilatorSetL L) (ha1 : a ≠ 1) : a ^ N = 0 := by
    have hle : a ≤ negL m := hm.le_negL_monolith ha ha1
    have hp : ∀ k : ℕ, a ^ k ≤ (negL m) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ]; exact mul_le_mul ih hle
    exact le_zero_iff.mp ((hp N).trans_eq hN)
  have hbd : b ≤ d := by
    have himp_ne1 : impL d b ≠ 1 := fun h1 ↦ by
      have hdb : d ≤ b := impL_eq_one_iff.mp h1
      have hd_pow_le : ∀ k : ℕ, d ^ k ≤ b ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ]; exact mul_le_mul ih hdb
      have hdN0 : d ^ N = 0 := le_zero_iff.mp ((hd_pow_le N).trans_eq (hpow_zero hb hb1))
      have hd_pow_d : ∀ k : ℕ, d ^ k ∈ denseSetL L := fun k ↦ by
        induction k with
        | zero => rw [pow_zero]; exact one_mem_denseSetL
        | succ k ih => rw [pow_succ]; exact mul_mem_denseSetL ih hd
      have hdN_d : negL (d ^ N) = 0 := hd_pow_d N
      rw [hdN0, negL_zero] at hdN_d
      exact hm.1 (le_zero_iff.mp ((le_one m).trans_eq hdN_d))
    have hpow0 : (impL d b) ^ N = 0 :=
      hpow_zero (impL_mem_annihilatorSetL d hb) himp_ne1
    have h1 : impL b d ⊔ (impL d b) ^ N = 1 := by
      simpa only [pow_one] using sup_eq_one_pow (impL_sup_impL b d) 1 N
    rw [hpow0, zero_eq_bot, sup_bot_eq] at h1
    exact impL_eq_one_iff.mp h1
  have hdR : negR d = 0 := mem_denseSetR_iff.mp (hdense ▸ hd)
  have hdL : negL d = 0 := hd
  have himpR_eq : impR d b = b := by
    have hmul : d * impR d b = b := (inf_eq_mul_impR d b).symm.trans (inf_eq_right.mpr hbd)
    have hnr : negR b = negR (impR d b) := by
      calc
        negR b = negR (d * impR d b) := by rw [hmul]
        _ = impR (impR d b) (negR d) := negR_mul_eq_impR_negR d (impR d b)
        _ = negR (impR d b) := by rw [hdR, ← negR_def]
    calc
      impR d b = negL (negR (impR d b)) :=
        (mem_annihilatorSetL_iff_negL_negR.mp (hgood.impR_mem_annihilatorSetL d hb)).symm
      _ = negL (negR b) := by rw [hnr]
      _ = b := mem_annihilatorSetL_iff_negL_negR.mp hb
  have himpL_eq : impL d b = b := by
    have hmul : impL d b * d = b := (inf_eq_impL_mul d b).symm.trans (inf_eq_right.mpr hbd)
    have hnl : negL b = negL (impL d b) := by
      calc
        negL b = negL (impL d b * d) := by rw [hmul]
        _ = impL (impL d b) (negL d) := negL_mul_eq_impL_negL (impL d b) d
        _ = negL (impL d b) := by rw [hdL, ← negL_def]
    have hbR : b ∈ annihilatorSetR L := hgood.annihilatorSetL_eq_annihilatorSetR ▸ hb
    have himpR : impL d b ∈ annihilatorSetR L :=
      hgood.annihilatorSetL_eq_annihilatorSetR ▸ impL_mem_annihilatorSetL d hb
    calc
      impL d b = negR (negL (impL d b)) := (mem_annihilatorSetR_iff_negR_negL.mp himpR).symm
      _ = negR (negL b) := by rw [hnl]
      _ = b := mem_annihilatorSetR_iff_negR_negL.mp hbR
  have hdb_mul : d * b = b := by
    calc
      d * b = d * impR d b := by rw [himpR_eq]
      _ = d ⊓ b := (inf_eq_mul_impR d b).symm
      _ = b := inf_eq_right.mpr hbd
  have hbd_mul : b * d = b := by
    calc
      b * d = impL d b * d := by rw [himpL_eq]
      _ = d ⊓ b := (inf_eq_impL_mul d b).symm
      _ = b := inf_eq_right.mpr hbd
  exact ⟨hbd, hdb_mul, hbd_mul, himpL_eq, himpR_eq⟩

/-- Dichotomy under finiteness of `annihilatorSetL L` and nilpotence of `negL m`: every element of
`L` lies either in `annihilatorSetL L` or in `denseSetL L`. -/
theorem mem_annihilatorSetL_or_mem_denseSetL_of_finite (hm : HasMonolith L m)
    (hfin : (annihilatorSetL L).Finite) (hpow : ∃ N : ℕ, (negL m) ^ N = 0) (z : L) :
    z ∈ annihilatorSetL L ∨ z ∈ denseSetL L := by
  obtain ⟨hdense, _⟩ := hm.denseSetL_eq_denseSetR_and_isGood_of_finite hfin hpow
  let b : L := negL (negR z)
  by_cases hb1 : b = 1
  · right
    have hnr : negR z = 0 := by
      have := congrArg negR hb1
      rwa [negR_negL_negR, negR_one] at this
    exact hdense.symm ▸ hnr
  · left
    let w : L := impR b z
    have hbw : b * w = z := (inf_eq_mul_impR b z).symm.trans (inf_eq_right.mpr (le_negL_negR z))
    have hwL : w ∈ denseSetL L := hdense.symm ▸ (negR_impR_negL_negR z)
    have hmul := (hm.annihilator_dense_absorption hfin hpow
      (negL_mem_annihilatorSetL _) hb1 hwL).2.2.1
    rw [← hbw, hmul]
    exact negL_mem_annihilatorSetL _

end AnyPseudoBL

/-- In a `CompleteLattice` equipped with a `PseudoBLAlgebra` sharing the same order (`≤`), every
subset of `annihilatorSetL L` has a least upper bound in `annihilatorSetL L`. -/
theorem annihilatorSetL_isLUB_of_sSup {L : Type*} [PseudoBLAlgebra L]
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    ∀ S : Set L, S ⊆ annihilatorSetL L → ∃ b ∈ annihilatorSetL L,
      (∀ x ∈ S, x ≤ b) ∧ ∀ z ∈ annihilatorSetL L, (∀ x ∈ S, x ≤ z) → b ≤ z := by
  intro S _
  obtain ⟨s, hs_ub, hs_least⟩ := hsup S
  refine ⟨negL (negR s), negL_mem_annihilatorSetL _,
    fun x hx ↦ (hs_ub x hx).trans (le_negL_negR s), fun z hz huz ↦ ?_⟩
  rw [← mem_annihilatorSetL_iff_negL_negR.mp hz]
  exact negL_anti (negR_anti (hs_least z huz))

section CompleteMonolith

variable {L : Type*} [PseudoBLAlgebra L] {m : L}

/-- On a `PseudoBLAlgebra L` with monolith `m` where every subset of `L` admits a least upper bound
(in particular any complete-lattice pseudo BL-algebra such as `TwoSidedIdeal R`),
`annihilatorSetL L` is finite. -/
theorem finite_annihilatorSetL (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    (annihilatorSetL L).Finite :=
  (hm.finite_annihilatorSetL_of_isLUB (annihilatorSetL_isLUB_of_sSup hsup)).1

/-- On a `PseudoBLAlgebra L` with monolith `m` where every subset has a least upper bound,
`negL m` is nilpotent. -/
theorem exists_negL_pow_eq_zero (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    ∃ N : ℕ, (negL m) ^ N = 0 :=
  (hm.finite_annihilatorSetL_of_isLUB (annihilatorSetL_isLUB_of_sSup hsup)).2

/-- On a `PseudoBLAlgebra L` with monolith `m` where every subset has a least upper bound,
`denseSetL L = denseSetR L`. -/
theorem denseSetL_eq_denseSetR (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    denseSetL L = denseSetR L :=
  (hm.denseSetL_eq_denseSetR_and_isGood_of_finite (hm.finite_annihilatorSetL hsup)
    (hm.exists_negL_pow_eq_zero hsup)).1

/-- On a `PseudoBLAlgebra L` with monolith `m` where every subset has a least upper bound,
`L` is good: `∀ x : L, negL (negR x) = negR (negL x)`. -/
theorem isGood (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    IsGood L :=
  (hm.denseSetL_eq_denseSetR_and_isGood_of_finite (hm.finite_annihilatorSetL hsup)
    (hm.exists_negL_pow_eq_zero hsup)).2

/-- On a `PseudoBLAlgebra L` with monolith `m` where every subset has a least upper bound,
`annihilatorSetL L = annihilatorSetR L`. -/
theorem annihilatorSetL_eq_annihilatorSetR (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    annihilatorSetL L = annihilatorSetR L :=
  (hm.isGood hsup).annihilatorSetL_eq_annihilatorSetR

/-- On a `PseudoBLAlgebra L` with monolith `m` where every subset has a least upper bound,
`annihilatorSetR L` is finite. -/
theorem finite_annihilatorSetR (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    (annihilatorSetR L).Finite :=
  (hm.annihilatorSetL_eq_annihilatorSetR hsup) ▸ hm.finite_annihilatorSetL hsup

/-- On a `PseudoBLAlgebra L` with monolith `m` where every subset has a least upper bound, every
element is either in `annihilatorSetL L` or in `denseSetL L`. -/
theorem mem_annihilatorSetL_or_mem_denseSetL (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) (z : L) :
    z ∈ annihilatorSetL L ∨ z ∈ denseSetL L :=
  hm.mem_annihilatorSetL_or_mem_denseSetL_of_finite (hm.finite_annihilatorSetL hsup)
    (hm.exists_negL_pow_eq_zero hsup) z

/-- On a `PseudoBLAlgebra L` with monolith `m` where every subset has a least upper bound, every
proper annihilator element `b ∈ annihilatorSetL L` (`b ≠ 1`) satisfies `impL d b = b` for all
`d ∈ denseSetL L`. -/
theorem impL_dense_annihilator (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) {b d : L}
    (hb : b ∈ annihilatorSetL L) (hb1 : b ≠ 1) (hd : d ∈ denseSetL L) :
    impL d b = b :=
  (hm.annihilator_dense_absorption (hm.finite_annihilatorSetL hsup)
    (hm.exists_negL_pow_eq_zero hsup) hb hb1 hd).2.2.2.1

/-- On a `PseudoBLAlgebra L` with monolith `m` where every subset has a least upper bound, every
proper annihilator element `b ∈ annihilatorSetL L` (`b ≠ 1`) satisfies `impR d b = b` for all
`d ∈ denseSetL L`. -/
theorem impR_dense_annihilator (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) {b d : L}
    (hb : b ∈ annihilatorSetL L) (hb1 : b ≠ 1) (hd : d ∈ denseSetL L) :
    impR d b = b :=
  (hm.annihilator_dense_absorption (hm.finite_annihilatorSetL hsup)
    (hm.exists_negL_pow_eq_zero hsup) hb hb1 hd).2.2.2.2

/-- On a `PseudoBLAlgebra L` with monolith `m` where every subset has a least upper bound, for any
two elements `x, y : L`, either both `impL x y` and `impR x y` are dense, or both `impL y x` and
`impR y x` are dense. -/
theorem imp_mem_denseSetL_or_symm (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z)
    (x y : L) :
    (impL x y ∈ denseSetL L ∧ impR x y ∈ denseSetR L) ∨
      (impL y x ∈ denseSetL L ∧ impR y x ∈ denseSetR L) := by
  have hg := hm.isGood hsup
  rcases hm.le_total_annihilatorSetL (negL_mem_annihilatorSetL (negR x))
      (negL_mem_annihilatorSetL (negR y)) with hxy | hyx
  · left
    have hnr : negR y ≤ negR x := by
      have := negR_anti hxy; rwa [negR_negL_negR, negR_negL_negR] at this
    have hnl : negL y ≤ negL x := by
      rw [hg x, hg y] at hxy
      have := negL_anti hxy; rwa [negL_negR_negL, negL_negR_negL] at this
    exact ⟨hg.negR_le_negR_iff_impL_mem_denseSetL.mp hnr,
      hg.negL_le_negL_iff_impR_mem_denseSetR.mp hnl⟩
  · right
    have hnr : negR x ≤ negR y := by
      have := negR_anti hyx; rwa [negR_negL_negR, negR_negL_negR] at this
    have hnl : negL x ≤ negL y := by
      rw [hg x, hg y] at hyx
      have := negL_anti hyx; rwa [negL_negR_negL, negL_negR_negL] at this
    exact ⟨hg.negR_le_negR_iff_impL_mem_denseSetL.mp hnr,
      hg.negL_le_negL_iff_impR_mem_denseSetR.mp hnl⟩

/-- In a `PseudoBLAlgebra L` with monolith `m` where every subset has a least upper bound, the
product of two proper elements of `annihilatorSetL L` already lies in `annihilatorSetL L`. -/
theorem mul_mem_annihilatorSetL (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) {a b : L}
    (ha : a ∈ annihilatorSetL L) (ha1 : a ≠ 1) (_hb : b ∈ annihilatorSetL L) (_hb1 : b ≠ 1) :
    a * b ∈ annihilatorSetL L := by
  rcases hm.mem_annihilatorSetL_or_mem_denseSetL hsup (a * b) with h | hd
  · exact h
  · exfalso
    have ha_d : a ∈ denseSetL L := mem_denseSetL_of_le hd (mul_le_left a b)
    have hnr : negR a = 0 := mem_denseSetR_iff.mp ((hm.denseSetL_eq_denseSetR hsup) ▸ ha_d)
    exact ha1 ((mem_annihilatorSetL_iff_negL_negR.mp ha).symm.trans (by rw [hnr, negL_zero]))

/-- Canonical `PseudoBLAlgebra` structure on `HoopOrdinalSum (annihilatorSetL L) (denseSetL L)` for
any `PseudoBLAlgebra L` with monolith `m` whose subsets admit least upper bounds. -/
@[expose, instance_reducible]
noncomputable def pseudoBLAlgebraHoopOrdinalSumL (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    let _ : PseudoBLAlgebra (annihilatorSetL L) := (hm.isGood hsup).pseudoBLAlgebraAnnihilatorL
    PseudoBLAlgebra (HoopOrdinalSum (annihilatorSetL L) (denseSetL L)) := by
  let _ : PseudoBLAlgebra (annihilatorSetL L) := (hm.isGood hsup).pseudoBLAlgebraAnnihilatorL
  have _ : Nontrivial (annihilatorSetL L) :=
    ⟨⟨⟨1, one_mem_annihilatorSetL⟩, ⟨0, zero_mem_annihilatorSetL⟩, fun h ↦
      hm.1 (le_zero_iff.mp ((le_one m).trans_eq (congrArg Subtype.val h)))⟩⟩
  refine HoopOrdinalSum.pseudoBLAlgebraOfSupEqOne fun a b hab ↦ ?_
  rcases hm.le_total_annihilatorSetL a.property b.property with h | h
  · right
    have hle : a ≤ b := h
    have : a ⊔ b = b := sup_eq_right.mpr hle
    exact this ▸ hab
  · left
    have hle : b ≤ a := h
    have : a ⊔ b = a := sup_eq_left.mpr hle
    exact this ▸ hab

/-- Canonical `PseudoBLAlgebra` structure on `HoopOrdinalSum (annihilatorSetR L) (denseSetR L)` for
any `PseudoBLAlgebra L` with monolith `m` whose subsets admit least upper bounds. -/
@[expose, instance_reducible]
noncomputable def pseudoBLAlgebraHoopOrdinalSumR (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    let _ : PseudoBLAlgebra (annihilatorSetR L) := (hm.isGood hsup).pseudoBLAlgebraAnnihilatorR
    PseudoBLAlgebra (HoopOrdinalSum (annihilatorSetR L) (denseSetR L)) := by
  let _ : PseudoBLAlgebra (annihilatorSetR L) := (hm.isGood hsup).pseudoBLAlgebraAnnihilatorR
  have _ : Nontrivial (annihilatorSetR L) :=
    ⟨⟨⟨1, one_mem_annihilatorSetR⟩, ⟨0, zero_mem_annihilatorSetR⟩, fun h ↦
      hm.1 (le_zero_iff.mp ((le_one m).trans_eq (congrArg Subtype.val h)))⟩⟩
  refine HoopOrdinalSum.pseudoBLAlgebraOfSupEqOne fun a b hab ↦ ?_
  rcases hm.le_total_annihilatorSetR a.property b.property with h | h
  · right
    have hle : a ≤ b := h
    have : a ⊔ b = b := sup_eq_right.mpr hle
    exact this ▸ hab
  · left
    have hle : b ≤ a := h
    have : a ⊔ b = a := sup_eq_left.mpr hle
    exact this ▸ hab

/-- **Monolith Ordinal-Sum Decomposition (Left)**: Every `PseudoBLAlgebra L` admitting a monolith
`m` and all subset suprema is isomorphic via `PseudoBLEquiv` to the glued-top hoop ordinal sum
`HoopOrdinalSum (annihilatorSetL L) (denseSetL L)`. -/
noncomputable def pseudoBLEquivHoopOrdinalSumL (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    let _ : PseudoBLAlgebra (annihilatorSetL L) := (hm.isGood hsup).pseudoBLAlgebraAnnihilatorL
    let _ : PseudoBLAlgebra (HoopOrdinalSum (annihilatorSetL L) (denseSetL L)) :=
      hm.pseudoBLAlgebraHoopOrdinalSumL hsup
    PseudoBLEquiv L (HoopOrdinalSum (annihilatorSetL L) (denseSetL L)) := by
  classical
  let _ : PseudoBLAlgebra (annihilatorSetL L) := (hm.isGood hsup).pseudoBLAlgebraAnnihilatorL
  let _ : PseudoBLAlgebra (HoopOrdinalSum (annihilatorSetL L) (denseSetL L)) :=
    hm.pseudoBLAlgebraHoopOrdinalSumL hsup
  have _ : Nontrivial (annihilatorSetL L) :=
    ⟨⟨⟨1, one_mem_annihilatorSetL⟩, ⟨0, zero_mem_annihilatorSetL⟩, fun h ↦
      hm.1 (le_zero_iff.mp ((le_one m).trans_eq (congrArg Subtype.val h)))⟩⟩
  have hdisj : ∀ {x : L}, x ∈ annihilatorSetL L → x ≠ 1 → x ∉ denseSetL L := by
    intro x hx hx1 hd
    have hnr : negR x = 0 := mem_denseSetR_iff.mp ((hm.denseSetL_eq_denseSetR hsup) ▸ hd)
    exact hx1 ((mem_annihilatorSetL_iff_negL_negR.mp hx).symm.trans (by rw [hnr, negL_zero]))
  have hval_ne1 : ∀ {a : annihilatorSetL L}, a ≠ 1 → a.val ≠ 1 :=
    fun h h1 ↦ h (Subtype.ext h1)
  have hmk_ne1 : ∀ {x : L} {hx : x ∈ annihilatorSetL L}, x ≠ 1 →
      (⟨x, hx⟩ : annihilatorSetL L) ≠ 1 := fun h h1 ↦ h (congrArg Subtype.val h1)
  let toF (x : L) : HoopOrdinalSum (annihilatorSetL L) (denseSetL L) :=
    if hd : x ∈ denseSetL L then HoopOrdinalSum.upper ⟨x, hd⟩
    else
      have hxA : x ∈ annihilatorSetL L :=
        (hm.mem_annihilatorSetL_or_mem_denseSetL hsup x).resolve_right hd
      have hx1 : x ≠ 1 := fun h1 ↦ hd (h1 ▸ one_mem_denseSetL)
      HoopOrdinalSum.lower ⟨x, hxA⟩ (hmk_ne1 hx1)
  let invF : HoopOrdinalSum (annihilatorSetL L) (denseSetL L) → L
    | HoopOrdinalSum.lower a _ => a.val
    | HoopOrdinalSum.upper d => d.val
  have hleft : Function.LeftInverse invF toF := fun x ↦ by
    dsimp only [toF]
    split_ifs <;> rfl
  have hright : Function.RightInverse invF toF := fun q ↦ by
    cases q with
    | upper d =>
      dsimp only [toF, invF]
      rw [dite_eq_left_of_eq_true (eq_true d.property)]
    | lower a ha =>
      have hnd : a.val ∉ denseSetL L := hdisj a.property (hval_ne1 ha)
      dsimp only [toF, invF]
      rw [dite_eq_right_of_eq_false (eq_false hnd)]
  have hle_iff (q₁ q₂ : HoopOrdinalSum (annihilatorSetL L) (denseSetL L)) :
      q₁ ≤ q₂ ↔ invF q₁ ≤ invF q₂ := by
    cases q₁ with
    | lower a ha => cases q₂ with
      | lower b hb => exact Iff.rfl
      | upper d =>
        exact ⟨fun _ ↦ (hm.annihilator_dense_absorption (hm.finite_annihilatorSetL hsup)
          (hm.exists_negL_pow_eq_zero hsup) a.property (hval_ne1 ha) d.property).1, fun _ ↦ trivial⟩
    | upper d₁ => cases q₂ with
      | lower b hb =>
        refine ⟨fun h ↦ False.elim h, fun hle ↦ False.elim ?_⟩
        exact hdisj b.property (hval_ne1 hb) (mem_denseSetL_of_le d₁.property hle)
      | upper d₂ => exact Iff.rfl
  have hinv_mul (q₁ q₂ : HoopOrdinalSum (annihilatorSetL L) (denseSetL L)) :
      invF (q₁ * q₂) = invF q₁ * invF q₂ := by
    cases q₁ with
    | lower a ha => cases q₂ with
      | lower b hb =>
        change (a * b).val = a.val * b.val
        rw [(hm.isGood hsup).pseudoBLAlgebraAnnihilatorL_mul]
        exact mem_annihilatorSetL_iff_negL_negR.mp
          (hm.mul_mem_annihilatorSetL hsup a.property (hval_ne1 ha) b.property (hval_ne1 hb))
      | upper d =>
        exact (hm.annihilator_dense_absorption (hm.finite_annihilatorSetL hsup)
          (hm.exists_negL_pow_eq_zero hsup) a.property (hval_ne1 ha) d.property).2.2.1.symm
    | upper d => cases q₂ with
      | lower b hb =>
        exact (hm.annihilator_dense_absorption (hm.finite_annihilatorSetL hsup)
          (hm.exists_negL_pow_eq_zero hsup) b.property (hval_ne1 hb) d.property).2.1.symm
      | upper d₂ => rfl
  have hto_le (x y : L) : toF x ≤ toF y ↔ x ≤ y := by
    rw [hle_iff, hleft x, hleft y]
  have hinv_inj : Function.Injective invF := hright.injective
  have hto_mul (x y : L) : toF (x * y) = toF x * toF y := by
    apply hinv_inj
    rw [hleft, hinv_mul, hleft, hleft]
  refine
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_zero' := by
        apply hinv_inj
        rw [hleft]
        rfl
      map_mul' := hto_mul
      map_impL' x y := by
        apply le_antisymm
        · rw [PseudoBLAlgebra.le_impL_iff, ← hto_mul, hto_le]; exact impL_mul_le x y
        · rw [← hright (PseudoBLAlgebra.impL (toF x) (toF y)), hto_le, PseudoBLAlgebra.le_impL_iff,
            ← hto_le, hto_mul, hright]
          exact PseudoBLAlgebra.impL_mul_le (toF x) (toF y)
      map_impR' x y := by
        apply le_antisymm
        · rw [PseudoBLAlgebra.le_impR_iff, ← hto_mul, hto_le]; exact mul_impR_le x y
        · rw [← hright (PseudoBLAlgebra.impR (toF x) (toF y)), hto_le, PseudoBLAlgebra.le_impR_iff,
            ← hto_le, hto_mul, hright]
          exact PseudoBLAlgebra.mul_impR_le (toF x) (toF y) }

/-- **Monolith Ordinal-Sum Decomposition (Right)**: Every `PseudoBLAlgebra L` admitting a monolith
`m` and all subset suprema is isomorphic via `PseudoBLEquiv` to the glued-top hoop ordinal sum
`HoopOrdinalSum (annihilatorSetR L) (denseSetR L)`. -/
noncomputable def pseudoBLEquivHoopOrdinalSumR (hm : HasMonolith L m)
    (hsup : ∀ S : Set L, ∃ s : L, (∀ x ∈ S, x ≤ s) ∧ ∀ z : L, (∀ x ∈ S, x ≤ z) → s ≤ z) :
    let _ : PseudoBLAlgebra (annihilatorSetR L) := (hm.isGood hsup).pseudoBLAlgebraAnnihilatorR
    let _ : PseudoBLAlgebra (HoopOrdinalSum (annihilatorSetR L) (denseSetR L)) :=
      hm.pseudoBLAlgebraHoopOrdinalSumR hsup
    PseudoBLEquiv L (HoopOrdinalSum (annihilatorSetR L) (denseSetR L)) := by
  classical
  let _ : PseudoBLAlgebra (annihilatorSetL L) := (hm.isGood hsup).pseudoBLAlgebraAnnihilatorL
  let _ : PseudoBLAlgebra (annihilatorSetR L) := (hm.isGood hsup).pseudoBLAlgebraAnnihilatorR
  let _ : PseudoBLAlgebra (HoopOrdinalSum (annihilatorSetL L) (denseSetL L)) :=
    hm.pseudoBLAlgebraHoopOrdinalSumL hsup
  let _ : PseudoBLAlgebra (HoopOrdinalSum (annihilatorSetR L) (denseSetR L)) :=
    hm.pseudoBLAlgebraHoopOrdinalSumR hsup
  have hA : annihilatorSetL L = annihilatorSetR L := hm.annihilatorSetL_eq_annihilatorSetR hsup
  have hD : denseSetL L = denseSetR L := hm.denseSetL_eq_denseSetR hsup
  let eL := hm.pseudoBLEquivHoopOrdinalSumL hsup
  let hcast : HoopOrdinalSum (annihilatorSetL L) (denseSetL L) →
      HoopOrdinalSum (annihilatorSetR L) (denseSetR L)
    | HoopOrdinalSum.lower a ha =>
        HoopOrdinalSum.lower ⟨a.val, hA ▸ a.property⟩ fun h ↦
          ha (Subtype.ext (congrArg (Subtype.val : annihilatorSetR L → L) h))
    | HoopOrdinalSum.upper d => HoopOrdinalSum.upper ⟨d.val, hD ▸ d.property⟩
  let huncast : HoopOrdinalSum (annihilatorSetR L) (denseSetR L) →
      HoopOrdinalSum (annihilatorSetL L) (denseSetL L)
    | HoopOrdinalSum.lower a ha =>
        HoopOrdinalSum.lower ⟨a.val, hA.symm ▸ a.property⟩ fun h ↦
          ha (Subtype.ext (congrArg (Subtype.val : annihilatorSetL L → L) h))
    | HoopOrdinalSum.upper d => HoopOrdinalSum.upper ⟨d.val, hD.symm ▸ d.property⟩
  have hLR : ∀ q, huncast (hcast q) = q := fun q ↦ by cases q <;> rfl
  have hRL : ∀ q, hcast (huncast q) = q := fun q ↦ by cases q <;> rfl
  have hle_c (q₁ q₂ : HoopOrdinalSum (annihilatorSetL L) (denseSetL L)) :
      hcast q₁ ≤ hcast q₂ ↔ q₁ ≤ q₂ := by
    cases q₁ <;> cases q₂ <;> exact Iff.rfl
  have hmul_c (q₁ q₂ : HoopOrdinalSum (annihilatorSetL L) (denseSetL L)) :
      hcast (q₁ * q₂) = hcast q₁ * hcast q₂ := by
    cases q₁ with
    | lower a ha => cases q₂ with
      | lower b hb => rfl
      | upper _ => rfl
    | upper _ => cases q₂ with
      | lower _ _ => rfl
      | upper _ => rfl
  have hto_le (x y : L) : hcast (eL x) ≤ hcast (eL y) ↔ x ≤ y := by
    rw [hle_c, eL.map_le_map_iff]
  have hto_mul (x y : L) : hcast (eL (x * y)) = hcast (eL x) * hcast (eL y) := by
    rw [eL.map_mul, hmul_c]
  refine
    { toFun := fun x ↦ hcast (eL x)
      invFun := fun q ↦ eL.symm (huncast q)
      left_inv := fun x ↦ by dsimp only; rw [hLR]; exact eL.symm_apply_apply x
      right_inv := fun q ↦ by dsimp only; rw [eL.apply_symm_apply, hRL]
      map_zero' := by rw [eL.map_zero]; rfl
      map_mul' := hto_mul
      map_impL' x y := by
        apply le_antisymm
        · rw [PseudoBLAlgebra.le_impL_iff, ← hto_mul, hto_le]; exact impL_mul_le x y
        · have heq : hcast (eL (eL.symm (huncast
              (PseudoBLAlgebra.impL (hcast (eL x)) (hcast (eL y)))))) =
              PseudoBLAlgebra.impL (hcast (eL x)) (hcast (eL y)) := by
            rw [eL.apply_symm_apply, hRL]
          rw [← heq, hto_le, PseudoBLAlgebra.le_impL_iff, ← hto_le, hto_mul, heq]
          exact PseudoBLAlgebra.impL_mul_le _ _
      map_impR' x y := by
        apply le_antisymm
        · rw [PseudoBLAlgebra.le_impR_iff, ← hto_mul, hto_le]; exact mul_impR_le x y
        · have heq : hcast (eL (eL.symm (huncast
              (PseudoBLAlgebra.impR (hcast (eL x)) (hcast (eL y)))))) =
              PseudoBLAlgebra.impR (hcast (eL x)) (hcast (eL y)) := by
            rw [eL.apply_symm_apply, hRL]
          rw [← heq, hto_le, PseudoBLAlgebra.le_impR_iff, ← hto_le, hto_mul, heq]
          exact PseudoBLAlgebra.mul_impR_le _ _ }

end CompleteMonolith

end HasMonolith

end MonolithDecomposition

end PseudoBLAlgebra

end PaperLib
