module

public import PaperLib.Algebra.PseudoMVAlgebra.PartialAdd
public import PaperLib.Logic.Propositional.BasicLogic.Defs

import Mathlib.Algebra.Group.Ext

/-!
# Pseudo BL-Algebras, Residuation and Negation Calculus, Bridges, and Morphisms

This module develops non-commutative Basic Logic algebras (`PaperLib.PseudoBLAlgebra`): bounded
integral residuated lattices satisfying two-sided divisibility (`a ⊓ b = impL a b * a`,
`a ⊓ b = a * impR a b`) and two-sided prelinearity (`impL a b ⊔ impL b a = 1`,
`impR a b ⊔ impR b a = 1`). We establish extensionality, the full residuation, distributivity,
negation, power, and idempotent calculus, annihilator and dense sets, bridges to
`ResiduatedLattice`, `DistribLattice`, `BLAlgebra`, and `PseudoMVAlgebra`, concrete and product
instances (`PUnit`, `Bool`, `L × M`, `∀ i, L i`, `PseudoMVAlgebra.TwistChang`), and bundled
homomorphisms (`PaperLib.PseudoBLHom`) and isomorphisms (`PaperLib.PseudoBLEquiv`).

## Main definitions

- `PaperLib.PseudoBLAlgebra`, `PaperLib.PseudoBLAlgebra.negL`, `PaperLib.PseudoBLAlgebra.negR`,
  `PaperLib.PseudoBLAlgebra.toDistribLattice`, `PaperLib.PseudoBLAlgebra.toResiduatedLattice`.
- `PaperLib.PseudoBLAlgebra.annihilatorSetL`, `PaperLib.PseudoBLAlgebra.annihilatorSetR`,
  `PaperLib.PseudoBLAlgebra.denseSetL`, `PaperLib.PseudoBLAlgebra.denseSetR`.
- `PaperLib.PseudoBLAlgebra.instPUnit`, `PaperLib.PseudoBLAlgebra.instBool`,
  `PaperLib.Prod.instPseudoBLAlgebra`, `PaperLib.Pi.instPseudoBLAlgebra`,
  `PaperLib.BLAlgebra.toPseudoBLAlgebra`, `PaperLib.PseudoMVAlgebra.toPseudoBLAlgebra`.
- `PaperLib.PseudoBLHom`, `PaperLib.PseudoBLEquiv`.

## Main results

- `PaperLib.PseudoBLAlgebra.ext_inst`, `PaperLib.PseudoBLAlgebra.galoisConnection_mul_right_impL`,
  `PaperLib.PseudoBLAlgebra.galoisConnection_mul_left_impR`,
  `PaperLib.PseudoBLAlgebra.sup_eq_impR_impL_inf`,
  `PaperLib.PseudoBLAlgebra.sup_eq_impL_impR_inf`.
- `PaperLib.PseudoBLAlgebra.sup_eq_one_pow`,
  `PaperLib.PseudoBLAlgebra.inf_negL_eq_zero_of_mul_self_eq`,
  `PaperLib.PseudoBLAlgebra.inf_negR_eq_zero_of_mul_self_eq`,
  `PaperLib.PseudoBLAlgebra.mem_annihilatorSetL_iff_negL_negR`,
  `PaperLib.PseudoBLAlgebra.mem_annihilatorSetR_iff_negR_negL`.
- `PaperLib.PseudoBLAlgebra.not_mul_comm_twistChang`,
  `PaperLib.PseudoBLAlgebra.negL_ne_negR_twistChang`.

## References

- G. Georgescu and L. Leuştean, *Some classes of pseudo-BL algebras*, Journal of the Australian
  Mathematical Society 73 (2002), 127–154, DOI `10.1017/s144678870000851x`.
- P. Aglianò and F. Montagna, *Varieties of BL-algebras I: general properties*, Journal of Pure
  and Applied Algebra 181 (2003), 105–129, DOI `10.1016/s0022-4049(02)00329-8`.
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

section CorePseudoBLAlgebra

/-- A pseudo Basic Logic algebra (pseudo BL-algebra) `(L, ⊓, ⊔, *, impL, impR, 0, 1)` is a bounded
lattice and monoid equipped with left and right implications `impL` (`a → b`, adjoint to `· * a`)
and `impR` (`a ⇝ b`, adjoint to `a * ·`) satisfying two-sided divisibility and prelinearity. -/
class PseudoBLAlgebra (L : Type*) where
  /-- Underlying `Lattice` structure. -/
  toLattice : Lattice L := by infer_instance
  /-- Underlying `BoundedOrder` structure. -/
  toBoundedOrder : @BoundedOrder L toLattice.toPartialOrder.toLE := by infer_instance
  /-- Underlying `Monoid` structure. -/
  toMonoid : Monoid L := by infer_instance
  /-- Underlying `Zero` structure. -/
  toZero : Zero L := by infer_instance
  /-- The constant `0` is the least element `⊥` of the lattice. -/
  zero_eq_bot :
    @OfNat.ofNat L (nat_lit 0) (@Zero.toOfNat0 L toZero) =
      @Bot.bot L toBoundedOrder.toOrderBot.toBot
  /-- The multiplicative identity `1` is the greatest element `⊤` of the lattice. -/
  one_eq_top :
    @OfNat.ofNat L (nat_lit 1) (@One.toOfNat1 L toMonoid.toOne) =
      @Top.top L toBoundedOrder.toOrderTop.toTop
  /-- Left implication `impL a b` (`a → b`), adjoint to right multiplication `· * a`. -/
  impL : L → L → L
  /-- Right implication `impR a b` (`a ⇝ b`), adjoint to left multiplication `a * ·`. -/
  impR : L → L → L
  /-- Left residuation adjunction: `c ≤ impL a b ↔ c * a ≤ b`. -/
  le_impL_iff :
    ∀ a b c : L,
      @LE.le L toLattice.toPartialOrder.toLE c (impL a b) ↔
        @LE.le L toLattice.toPartialOrder.toLE (@HMul.hMul L L L (@instHMul L toMonoid.toMul) c a) b
  /-- Right residuation adjunction: `c ≤ impR a b ↔ a * c ≤ b`. -/
  le_impR_iff :
    ∀ a b c : L,
      @LE.le L toLattice.toPartialOrder.toLE c (impR a b) ↔
        @LE.le L toLattice.toPartialOrder.toLE (@HMul.hMul L L L (@instHMul L toMonoid.toMul) a c) b
  /-- Left divisibility: `a ⊓ b = impL a b * a` for all `a, b ∈ L`. -/
  inf_eq_impL_mul :
    ∀ a b : L,
      @Min.min L toLattice.toSemilatticeInf.toMin a b =
        @HMul.hMul L L L (@instHMul L toMonoid.toMul) (impL a b) a
  /-- Right divisibility: `a ⊓ b = a * impR a b` for all `a, b ∈ L`. -/
  inf_eq_mul_impR :
    ∀ a b : L,
      @Min.min L toLattice.toSemilatticeInf.toMin a b =
        @HMul.hMul L L L (@instHMul L toMonoid.toMul) a (impR a b)
  /-- Left prelinearity: `impL a b ⊔ impL b a = 1` for all `a, b ∈ L`. -/
  impL_sup_impL :
    ∀ a b : L,
      @Max.max L toLattice.toSemilatticeSup.toMax (impL a b) (impL b a) =
        @OfNat.ofNat L (nat_lit 1) (@One.toOfNat1 L toMonoid.toOne)
  /-- Right prelinearity: `impR a b ⊔ impR b a = 1` for all `a, b ∈ L`. -/
  impR_sup_impR :
    ∀ a b : L,
      @Max.max L toLattice.toSemilatticeSup.toMax (impR a b) (impR b a) =
        @OfNat.ofNat L (nat_lit 1) (@One.toOfNat1 L toMonoid.toOne)

/-- Underlying `Lattice` of a `PseudoBLAlgebra` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instLatticeOfPseudoBLAlgebra {L : Type*} [p : PseudoBLAlgebra L] :
    Lattice L :=
  p.toLattice

/-- Underlying `BoundedOrder` of a `PseudoBLAlgebra` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instBoundedOrderOfPseudoBLAlgebra {L : Type*}
    [p : PseudoBLAlgebra L] : BoundedOrder L :=
  p.toBoundedOrder

/-- Underlying `Monoid` of a `PseudoBLAlgebra` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instMonoidOfPseudoBLAlgebra {L : Type*} [p : PseudoBLAlgebra L] :
    Monoid L :=
  p.toMonoid

/-- Underlying `Zero` of a `PseudoBLAlgebra` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instZeroOfPseudoBLAlgebra {L : Type*} [p : PseudoBLAlgebra L] :
    Zero L :=
  p.toZero

namespace PseudoBLAlgebra

/-- Extensionality for `PseudoBLAlgebra` instances: two structures on `L` with the same lattice
order `≤` and monoid multiplication `*` are equal. -/
@[ext] theorem ext_inst {L : Type*} {P₁ P₂ : PseudoBLAlgebra L}
    (hle : ∀ a b : L, P₁.toLattice.le a b ↔ P₂.toLattice.le a b)
    (hmul : ∀ a b : L, P₁.toMonoid.mul a b = P₂.toMonoid.mul a b) : P₁ = P₂ := by
  have hlat : P₁.toLattice = P₂.toLattice := Lattice.ext hle
  cases P₁ with
  | @mk lat₁ bdd₁ mon₁ z₁ hzb₁ _ impL₁ impR₁ hL₁ hR₁ _ _ _ _ =>
  cases P₂ with
  | @mk lat₂ bdd₂ mon₂ z₂ hzb₂ _ impL₂ impR₂ hL₂ hR₂ _ _ _ _ =>
  dsimp only at hlat hmul; subst hlat
  let _ := lat₁.toPartialOrder
  have hbdd : bdd₁ = bdd₂ := Subsingleton.elim bdd₁ bdd₂; subst hbdd
  have hz : z₁ = z₂ := by cases z₁; cases z₂; exact congrArg Zero.mk (hzb₁.trans hzb₂.symm)
  subst hz
  have hmon : mon₁ = mon₂ := Monoid.ext (funext fun a ↦ funext fun b ↦ hmul a b); subst hmon
  have himpL : impL₁ = impL₂ := funext fun a ↦ funext fun b ↦ le_antisymm
    ((hL₂ a b _).mpr ((hL₁ a b _).mp le_rfl)) ((hL₁ a b _).mpr ((hL₂ a b _).mp le_rfl))
  have himpR : impR₁ = impR₂ := funext fun a ↦ funext fun b ↦ le_antisymm
    ((hR₂ a b _).mpr ((hR₁ a b _).mp le_rfl)) ((hR₁ a b _).mpr ((hR₂ a b _).mp le_rfl))
  subst himpL himpR; rfl

section BasicIdentities
variable {L : Type*} [PseudoBLAlgebra L]
/-- Left residual negation `negL a = impL a 0` in a pseudo BL-algebra. -/
@[expose] def negL (a : L) : L := impL a 0

/-- Right residual negation `negR a = impR a 0` in a pseudo BL-algebra. -/
@[expose] def negR (a : L) : L := impR a 0

@[grind =] lemma negL_def (a : L) : negL a = impL a 0 := rfl

@[grind =] lemma negR_def (a : L) : negR a = impR a 0 := rfl

@[simp] lemma zero_le (a : L) : 0 ≤ a := by rw [zero_eq_bot]; exact bot_le

@[simp] lemma le_one (a : L) : a ≤ 1 := by rw [one_eq_top]; exact le_top

@[simp, grind =] lemma le_zero_iff {a : L} : a ≤ 0 ↔ a = 0 :=
  ⟨fun h ↦ le_antisymm h (zero_le a), fun h ↦ h ▸ le_rfl⟩

@[simp, grind =] lemma one_le_iff {a : L} : 1 ≤ a ↔ a = 1 :=
  ⟨fun h ↦ le_antisymm (le_one a) h, fun h ↦ h ▸ le_rfl⟩

/-- For every `a ∈ L`, `(· * a)` and `(impL a ·)` form a monotone Galois connection on `L`. -/
theorem galoisConnection_mul_right_impL (a : L) : GaloisConnection (· * a) (impL a ·) :=
  fun c b ↦ (le_impL_iff a b c).symm

/-- For every `a ∈ L`, `(a * ·)` and `(impR a ·)` form a monotone Galois connection on `L`. -/
theorem galoisConnection_mul_left_impR (a : L) : GaloisConnection (a * ·) (impR a ·) :=
  fun c b ↦ (le_impR_iff a b c).symm

lemma impL_mul_le (a b : L) : impL a b * a ≤ b := (le_impL_iff a b (impL a b)).mp le_rfl

lemma mul_impR_le (a b : L) : a * impR a b ≤ b := (le_impR_iff a b (impR a b)).mp le_rfl

lemma le_impL_mul (a b : L) : a ≤ impL b (a * b) := (le_impL_iff b (a * b) a).mpr le_rfl

lemma le_impR_mul (a b : L) : a ≤ impR b (b * a) := (le_impR_iff b (b * a) a).mpr le_rfl

lemma le_iff_impL_eq_one {a b : L} : a ≤ b ↔ impL a b = 1 := by
  rw [← one_le_iff, le_impL_iff, one_mul]

lemma impL_eq_one_iff {a b : L} : impL a b = 1 ↔ a ≤ b := le_iff_impL_eq_one.symm

lemma le_iff_impR_eq_one {a b : L} : a ≤ b ↔ impR a b = 1 := by
  rw [← one_le_iff, le_impR_iff, mul_one]

lemma impR_eq_one_iff {a b : L} : impR a b = 1 ↔ a ≤ b := le_iff_impR_eq_one.symm

lemma mul_le_mul_right {a b : L} (h : a ≤ b) (c : L) : a * c ≤ b * c :=
  (le_impL_iff c (b * c) a).mp (h.trans (le_impL_mul b c))

lemma mul_le_mul_left {a b : L} (h : a ≤ b) (c : L) : c * a ≤ c * b :=
  (le_impR_iff c (c * b) a).mp (h.trans (le_impR_mul b c))

lemma mul_le_mul {a b c d : L} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_right hab c).trans (mul_le_mul_left hcd b)

lemma impL_anti_left {a b : L} (h : a ≤ b) (c : L) : impL b c ≤ impL a c :=
  (le_impL_iff a c (impL b c)).mpr ((mul_le_mul_left h (impL b c)).trans (impL_mul_le b c))

lemma impL_mono_right (a : L) {b c : L} (h : b ≤ c) : impL a b ≤ impL a c :=
  (le_impL_iff a c (impL a b)).mpr ((impL_mul_le a b).trans h)

lemma impR_anti_left {a b : L} (h : a ≤ b) (c : L) : impR b c ≤ impR a c :=
  (le_impR_iff a c (impR b c)).mpr ((mul_le_mul_right h (impR b c)).trans (mul_impR_le b c))

lemma impR_mono_right (a : L) {b c : L} (h : b ≤ c) : impR a b ≤ impR a c :=
  (le_impR_iff a c (impR a b)).mpr ((mul_impR_le a b).trans h)

lemma mul_le_left (a b : L) : a * b ≤ a := (mul_le_mul_left (le_one b) a).trans_eq (mul_one a)

lemma mul_le_right (a b : L) : a * b ≤ b := (mul_le_mul_right (le_one a) b).trans_eq (one_mul b)

lemma mul_le_inf (a b : L) : a * b ≤ a ⊓ b := le_inf (mul_le_left a b) (mul_le_right a b)

@[simp, grind =] lemma mul_eq_one_iff {a b : L} : a * b = 1 ↔ a = 1 ∧ b = 1 :=
  ⟨fun h ↦ ⟨one_le_iff.mp (h ▸ mul_le_left a b), one_le_iff.mp (h ▸ mul_le_right a b)⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb, one_mul]⟩

lemma le_impL (a b : L) : a ≤ impL b a := (le_impL_iff b a a).mpr (mul_le_left a b)

lemma le_impR (a b : L) : a ≤ impR b a := (le_impR_iff b a a).mpr (mul_le_right b a)

@[simp, grind =] lemma mul_zero (a : L) : a * 0 = 0 := le_zero_iff.mp (mul_le_right a 0)

@[simp, grind =] lemma zero_mul (a : L) : 0 * a = 0 := le_zero_iff.mp (mul_le_left 0 a)

@[simp, grind =] lemma impL_self (a : L) : impL a a = 1 := impL_eq_one_iff.mpr le_rfl

@[simp, grind =] lemma impR_self (a : L) : impR a a = 1 := impR_eq_one_iff.mpr le_rfl

@[simp, grind =] lemma one_impL (a : L) : impL 1 a = a :=
  le_antisymm (by simpa only [mul_one] using impL_mul_le 1 a) (le_impL a 1)

@[simp, grind =] lemma one_impR (a : L) : impR 1 a = a :=
  le_antisymm (by simpa only [one_mul] using mul_impR_le 1 a) (le_impR a 1)

@[simp, grind =] lemma impL_one (a : L) : impL a 1 = 1 := impL_eq_one_iff.mpr (le_one a)

@[simp, grind =] lemma impR_one (a : L) : impR a 1 = 1 := impR_eq_one_iff.mpr (le_one a)

@[simp, grind =] lemma zero_impL (a : L) : impL 0 a = 1 := impL_eq_one_iff.mpr (zero_le a)

@[simp, grind =] lemma zero_impR (a : L) : impR 0 a = 1 := impR_eq_one_iff.mpr (zero_le a)

@[simp, grind =] lemma negL_zero : negL (0 : L) = 1 := zero_impL 0

@[simp, grind =] lemma negR_zero : negR (0 : L) = 1 := zero_impR 0

@[simp, grind =] lemma negL_one : negL (1 : L) = 0 := one_impL 0

@[simp, grind =] lemma negR_one : negR (1 : L) = 0 := one_impR 0

end BasicIdentities

section ResiduationAndNegationCalculus
variable {L : Type*} [PseudoBLAlgebra L]

lemma sup_mul (a b c : L) : (a ⊔ b) * c = (a * c) ⊔ (b * c) :=
  (galoisConnection_mul_right_impL c).l_sup

lemma mul_sup (a b c : L) : a * (b ⊔ c) = (a * b) ⊔ (a * c) :=
  (galoisConnection_mul_left_impR a).l_sup

/-- The underlying lattice of any pseudo BL-algebra is distributive:
`a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem inf_sup_left' (a b c : L) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  apply le_antisymm _ le_inf_sup
  have hstep : ∀ x y : L, (a ⊓ (x ⊔ y)) * impR x y ≤ a ⊓ y := fun x y ↦
    le_inf ((mul_le_left _ _).trans inf_le_left)
      (((mul_le_mul_right inf_le_right (impR x y)).trans_eq (sup_mul x y _)).trans
        (sup_le (mul_impR_le x y) (mul_le_left y _)))
  calc
    a ⊓ (b ⊔ c) = (a ⊓ (b ⊔ c)) * (impR b c ⊔ impR c b) := by rw [impR_sup_impR, mul_one]
    _ = (a ⊓ (b ⊔ c)) * impR b c ⊔ (a ⊓ (c ⊔ b)) * impR c b := by rw [mul_sup, sup_comm b c]
    _ ≤ (a ⊓ c) ⊔ (a ⊓ b) := sup_le_sup (hstep b c) (hstep c b)
    _ = (a ⊓ b) ⊔ (a ⊓ c) := sup_comm _ _

variable (L) in
/-- Every pseudo BL-algebra has a distributive underlying lattice, sharing its `Lattice` structure
definitionally. -/
@[expose, instance_reducible]
def toDistribLattice : DistribLattice L :=
  DistribLattice.ofInfSupLe fun a b c ↦ (inf_sup_left' a b c).le

variable (L) in
/-- Every pseudo BL-algebra is a residuated lattice with `ldiv = impR` and `rdiv b a = impL a b`,
sharing its `Lattice` and `Monoid` structures definitionally. -/
@[expose, instance_reducible]
def toResiduatedLattice : ResiduatedLattice L where
  ldiv := impR
  rdiv b a := impL a b
  mul_le_iff_le_rdiv _ _ _ := (le_impL_iff _ _ _).symm
  mul_le_iff_le_ldiv _ _ _ := (le_impR_iff _ _ _).symm

@[simp, grind =] lemma ldiv_toResiduatedLattice (a b : L) :
    @ResiduatedLatticeOps.ldiv L (toResiduatedLattice L).toResiduatedLatticeOps a b = impR a b :=
  rfl

@[simp, grind =] lemma rdiv_toResiduatedLattice (a b : L) :
    @ResiduatedLatticeOps.rdiv L (toResiduatedLattice L).toResiduatedLatticeOps a b = impL b a :=
  rfl

/-- Lattice join expressed via mixed implications and meet (first form):
`a ⊔ b = impR (impL a b) b ⊓ impR (impL b a) a`. -/
theorem sup_eq_impR_impL_inf (a b : L) : a ⊔ b = impR (impL a b) b ⊓ impR (impL b a) a := by
  refine le_antisymm (le_inf
      ((le_impR_iff _ _ _).mpr ((mul_sup _ _ _).trans_le (sup_le (impL_mul_le a b)
        (mul_le_right _ _))))
      ((le_impR_iff _ _ _).mpr ((mul_sup _ _ _).trans_le (sup_le (mul_le_right _ _)
        (impL_mul_le b a))))) ?_
  set u := impR (impL a b) b ⊓ impR (impL b a) a
  calc
    u = (impL a b ⊔ impL b a) * u := by rw [impL_sup_impL, one_mul]
    _ = impL a b * u ⊔ impL b a * u := sup_mul _ _ u
    _ ≤ b ⊔ a := sup_le (((le_impR_iff _ _ _).mp inf_le_left).trans le_sup_left)
      (((le_impR_iff _ _ _).mp inf_le_right).trans le_sup_right)
    _ = a ⊔ b := sup_comm b a

/-- Lattice join expressed via mixed implications and meet (second form):
`a ⊔ b = impL (impR a b) b ⊓ impL (impR b a) a`. -/
theorem sup_eq_impL_impR_inf (a b : L) : a ⊔ b = impL (impR a b) b ⊓ impL (impR b a) a := by
  refine le_antisymm (le_inf
      ((le_impL_iff _ _ _).mpr ((sup_mul _ _ _).trans_le (sup_le (mul_impR_le a b)
        (mul_le_left _ _))))
      ((le_impL_iff _ _ _).mpr ((sup_mul _ _ _).trans_le (sup_le (mul_le_left _ _)
        (mul_impR_le b a))))) ?_
  set v := impL (impR a b) b ⊓ impL (impR b a) a
  calc
    v = v * (impR a b ⊔ impR b a) := by rw [impR_sup_impR, mul_one]
    _ = v * impR a b ⊔ v * impR b a := mul_sup v _ _
    _ ≤ b ⊔ a := sup_le (((le_impL_iff _ _ _).mp inf_le_left).trans le_sup_left)
      (((le_impL_iff _ _ _).mp inf_le_right).trans le_sup_right)
    _ = a ⊔ b := sup_comm b a

lemma sup_impL (a b c : L) : impL (a ⊔ b) c = impL a c ⊓ impL b c :=
  le_antisymm (le_inf (impL_anti_left le_sup_left c) (impL_anti_left le_sup_right c)) <|
    (le_impL_iff _ _ _).mpr <| (mul_sup _ a b).trans_le <|
      sup_le ((le_impL_iff a c _).mp inf_le_left) ((le_impL_iff b c _).mp inf_le_right)

lemma sup_impR (a b c : L) : impR (a ⊔ b) c = impR a c ⊓ impR b c :=
  le_antisymm (le_inf (impR_anti_left le_sup_left c) (impR_anti_left le_sup_right c)) <|
    (le_impR_iff _ _ _).mpr <| (sup_mul a b _).trans_le <|
      sup_le ((le_impR_iff a c _).mp inf_le_left) ((le_impR_iff b c _).mp inf_le_right)

lemma impL_inf (a b c : L) : impL a (b ⊓ c) = impL a b ⊓ impL a c :=
  (galoisConnection_mul_right_impL a).u_inf

lemma impR_inf (a b c : L) : impR a (b ⊓ c) = impR a b ⊓ impR a c :=
  (galoisConnection_mul_left_impR a).u_inf

lemma impL_impL (a b c : L) : impL a (impL b c) = impL (a * b) c :=
  le_antisymm (by rw [le_impL_iff, ← mul_assoc, ← le_impL_iff, ← le_impL_iff])
    (by rw [le_impL_iff, le_impL_iff, mul_assoc, ← le_impL_iff])

lemma impR_impR (a b c : L) : impR a (impR b c) = impR (b * a) c :=
  le_antisymm (by rw [le_impR_iff, mul_assoc, ← le_impR_iff, ← le_impR_iff])
    (by rw [le_impR_iff, le_impR_iff, ← mul_assoc, ← le_impR_iff])

lemma impL_impR_comm (a b c : L) : impL a (impR b c) = impR b (impL a c) :=
  le_antisymm
    (by rw [le_impR_iff, le_impL_iff, mul_assoc]
        exact (mul_le_mul_left (impL_mul_le a _) b).trans (mul_impR_le b c))
    (by rw [le_impL_iff, le_impR_iff, ← mul_assoc]
        exact (mul_le_mul_right (mul_impR_le b _) a).trans (impL_mul_le a c))

lemma impL_mul_impL_le (a b c : L) : impL b c * impL a b ≤ impL a c := by
  rw [le_impL_iff, mul_assoc]
  exact (mul_le_mul_left (impL_mul_le a b) (impL b c)).trans (impL_mul_le b c)

lemma impR_mul_impR_le (a b c : L) : impR a b * impR b c ≤ impR a c := by
  rw [le_impR_iff, ← mul_assoc]
  exact (mul_le_mul_right (mul_impR_le a b) (impR b c)).trans (mul_impR_le b c)

@[simp, grind =] lemma negL_mul_self (a : L) : negL a * a = 0 := le_zero_iff.mp (impL_mul_le a 0)

@[simp, grind =] lemma self_mul_negR (a : L) : a * negR a = 0 := le_zero_iff.mp (mul_impR_le a 0)

lemma le_negL_iff {a b : L} : a ≤ negL b ↔ a * b = 0 := by rw [negL_def, le_impL_iff, le_zero_iff]

lemma le_negR_iff {a b : L} : a ≤ negR b ↔ b * a = 0 := by rw [negR_def, le_impR_iff, le_zero_iff]

lemma negL_anti {a b : L} (h : a ≤ b) : negL b ≤ negL a := impL_anti_left h 0

lemma negR_anti {a b : L} (h : a ≤ b) : negR b ≤ negR a := impR_anti_left h 0

lemma le_negR_negL (a : L) : a ≤ negR (negL a) := le_negR_iff.mpr (negL_mul_self a)

lemma le_negL_negR (a : L) : a ≤ negL (negR a) := le_negL_iff.mpr (self_mul_negR a)

@[simp, grind =] lemma negL_negR_negL (a : L) : negL (negR (negL a)) = negL a :=
  le_antisymm (negL_anti (le_negR_negL a)) (le_negL_negR (negL a))

@[simp, grind =] lemma negR_negL_negR (a : L) : negR (negL (negR a)) = negR a :=
  le_antisymm (negR_anti (le_negL_negR a)) (le_negR_negL (negR a))

lemma negL_mul_eq_impL_negL (a b : L) : negL (a * b) = impL a (negL b) := (impL_impL a b 0).symm

lemma negR_mul_eq_impR_negR (a b : L) : negR (a * b) = impR b (negR a) := (impR_impR b a 0).symm

lemma negL_sup (a b : L) : negL (a ⊔ b) = negL a ⊓ negL b := sup_impL a b 0

lemma negR_sup (a b : L) : negR (a ⊔ b) = negR a ⊓ negR b := sup_impR a b 0

lemma negL_eq_one_iff {a : L} : negL a = 1 ↔ a = 0 := by rw [← one_le_iff, le_negL_iff, one_mul]

lemma negR_eq_one_iff {a : L} : negR a = 1 ↔ a = 0 := by rw [← one_le_iff, le_negR_iff, mul_one]

private lemma mul_sup_eq_one_of_sup_eq_one {a b c : L} (ha : a ⊔ c = 1) (hb : b ⊔ c = 1) :
    (a * b) ⊔ c = 1 := by
  apply le_antisymm (le_one _)
  calc
    (1 : L) = (a ⊔ c) * (b ⊔ c) := by rw [ha, hb, one_mul]
    _ = (a * b ⊔ a * c) ⊔ (c * b ⊔ c * c) := by rw [sup_mul, mul_sup, mul_sup]
    _ ≤ (a * b ⊔ c) ⊔ (c ⊔ c) :=
      sup_le_sup (sup_le_sup le_rfl (mul_le_right a c))
        (sup_le_sup (mul_le_left c b) (mul_le_left c c))
    _ = a * b ⊔ c := by simp

private lemma pow_sup_eq_one_of_sup_eq_one {a b : L} (h : a ⊔ b = 1) (k : ℕ) : a ^ k ⊔ b = 1 := by
  induction k with
  | zero => rw [pow_zero, one_eq_top, top_sup_eq]
  | succ k ih => rw [pow_succ]; exact mul_sup_eq_one_of_sup_eq_one ih h

/-- Prelinearity power stability: if `a ⊔ b = 1`, then `a ^ m ⊔ b ^ n = 1` for all `m, n : ℕ`. -/
theorem sup_eq_one_pow {a b : L} (h : a ⊔ b = 1) (m n : ℕ) : a ^ m ⊔ b ^ n = 1 :=
  (sup_comm _ _).trans (pow_sup_eq_one_of_sup_eq_one
    ((sup_comm _ _).trans (pow_sup_eq_one_of_sup_eq_one h m)) n)

/-- Left multiplication by an idempotent element coincides with lattice meet:
if `a * a = a`, then `a * b = a ⊓ b` for all `b ∈ L`. -/
theorem mul_eq_inf_of_mul_self_eq {a : L} (h : a * a = a) (b : L) : a * b = a ⊓ b := by
  refine le_antisymm (mul_le_inf a b) ?_
  have hdiv : a ⊓ b = a * impR a (a ⊓ b) := by rw [← inf_eq_mul_impR, ← inf_assoc, inf_idem]
  have hmul : a * (a ⊓ b) = a ⊓ b :=
    ((congrArg (a * ·) hdiv).trans (mul_assoc a a _).symm).trans (by rw [h, ← hdiv])
  exact hmul.symm.trans_le (mul_le_mul_left inf_le_right a)

/-- Right multiplication by an idempotent element coincides with lattice meet:
if `a * a = a`, then `b * a = b ⊓ a` for all `b ∈ L`. -/
theorem mul_right_eq_inf_of_mul_self_eq {a : L} (h : a * a = a) (b : L) : b * a = b ⊓ a := by
  refine le_antisymm (mul_le_inf b a) ?_
  have hdiv : b ⊓ a = impL a (b ⊓ a) * a := by
    rw [← inf_eq_impL_mul, inf_comm a (b ⊓ a), inf_assoc, inf_idem]
  have hmul : (b ⊓ a) * a = b ⊓ a :=
    ((congrArg (· * a) hdiv).trans (mul_assoc _ a a)).trans (by rw [h, ← hdiv])
  exact hmul.symm.trans_le (mul_le_mul_right inf_le_left a)

/-- Any multiplicative idempotent `a * a = a` is disjoint from its left residual negation:
`a ⊓ negL a = 0`. -/
theorem inf_negL_eq_zero_of_mul_self_eq {a : L} (h : a * a = a) : a ⊓ negL a = 0 := by
  rw [inf_comm, ← mul_right_eq_inf_of_mul_self_eq h (negL a), negL_mul_self]

/-- Any multiplicative idempotent `a * a = a` is disjoint from its right residual negation:
`a ⊓ negR a = 0`. -/
theorem inf_negR_eq_zero_of_mul_self_eq {a : L} (h : a * a = a) : a ⊓ negR a = 0 := by
  rw [← mul_eq_inf_of_mul_self_eq h (negR a), self_mul_negR]

/-- In any nontrivial pseudo BL-algebra, `0 ≠ 1`. -/
theorem zero_ne_one_of_nontrivial [Nontrivial L] : (0 : L) ≠ 1 := fun h01 ↦
  let ⟨a, b, hab⟩ := exists_pair_ne L
  hab ((le_antisymm (h01 ▸ le_one a) (zero_le a)).trans
    (le_antisymm (h01 ▸ le_one b) (zero_le b)).symm)

section AnnihilatorAndDenseSets
variable (L)

/-- The set of left annihilator (left-regular) elements `{x : L | ∃ y, x = negL y}` in `L`. -/
@[expose] def annihilatorSetL : Set L := {x : L | ∃ y : L, x = negL y}

/-- The set of right annihilator (right-regular) elements `{x : L | ∃ y, x = negR y}` in `L`. -/
@[expose] def annihilatorSetR : Set L := {x : L | ∃ y : L, x = negR y}

/-- The set of left-dense elements `{x : L | negL x = 0}` in `L`. -/
@[expose] def denseSetL : Set L := {x : L | negL x = 0}

/-- The set of right-dense elements `{x : L | negR x = 0}` in `L`. -/
@[expose] def denseSetR : Set L := {x : L | negR x = 0}

variable {L}

lemma annihilatorSetL_def : annihilatorSetL L = {x : L | ∃ y : L, x = negL y} := rfl

lemma annihilatorSetR_def : annihilatorSetR L = {x : L | ∃ y : L, x = negR y} := rfl

lemma denseSetL_def : denseSetL L = {x : L | negL x = 0} := rfl

lemma denseSetR_def : denseSetR L = {x : L | negR x = 0} := rfl

@[grind =] lemma mem_annihilatorSetL_iff {x : L} :
    x ∈ annihilatorSetL L ↔ ∃ y : L, x = negL y := Iff.rfl

@[grind =] lemma mem_annihilatorSetR_iff {x : L} :
    x ∈ annihilatorSetR L ↔ ∃ y : L, x = negR y := Iff.rfl

@[simp, grind =] lemma mem_denseSetL_iff {x : L} : x ∈ denseSetL L ↔ negL x = 0 := Iff.rfl

@[simp, grind =] lemma mem_denseSetR_iff {x : L} : x ∈ denseSetR L ↔ negR x = 0 := Iff.rfl

/-- Double-negation characterization of `annihilatorSetL L`:
`x ∈ annihilatorSetL L ↔ negL (negR x) = x`. -/
theorem mem_annihilatorSetL_iff_negL_negR {x : L} :
    x ∈ annihilatorSetL L ↔ negL (negR x) = x :=
  ⟨fun ⟨y, hy⟩ ↦ by rw [hy, negL_negR_negL], fun h ↦ ⟨negR x, h.symm⟩⟩

/-- Double-negation characterization of `annihilatorSetR L`:
`x ∈ annihilatorSetR L ↔ negR (negL x) = x`. -/
theorem mem_annihilatorSetR_iff_negR_negL {x : L} :
    x ∈ annihilatorSetR L ↔ negR (negL x) = x :=
  ⟨fun ⟨y, hy⟩ ↦ by rw [hy, negR_negL_negR], fun h ↦ ⟨negL x, h.symm⟩⟩

lemma negL_mem_annihilatorSetL (y : L) : negL y ∈ annihilatorSetL L := ⟨y, rfl⟩

lemma negR_mem_annihilatorSetR (y : L) : negR y ∈ annihilatorSetR L := ⟨y, rfl⟩

lemma zero_mem_annihilatorSetL : (0 : L) ∈ annihilatorSetL L := ⟨1, negL_one.symm⟩

lemma one_mem_annihilatorSetL : (1 : L) ∈ annihilatorSetL L := ⟨0, negL_zero.symm⟩

lemma zero_mem_annihilatorSetR : (0 : L) ∈ annihilatorSetR L := ⟨1, negR_one.symm⟩

lemma one_mem_annihilatorSetR : (1 : L) ∈ annihilatorSetR L := ⟨0, negR_zero.symm⟩

lemma inf_mem_annihilatorSetL {x y : L} (hx : x ∈ annihilatorSetL L)
    (hy : y ∈ annihilatorSetL L) : x ⊓ y ∈ annihilatorSetL L := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a ⊔ b, (negL_sup a b).symm⟩

lemma inf_mem_annihilatorSetR {x y : L} (hx : x ∈ annihilatorSetR L)
    (hy : y ∈ annihilatorSetR L) : x ⊓ y ∈ annihilatorSetR L := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a ⊔ b, (negR_sup a b).symm⟩

lemma impL_mem_annihilatorSetL (a : L) {b : L} (hb : b ∈ annihilatorSetL L) :
    impL a b ∈ annihilatorSetL L := by
  rcases hb with ⟨y, rfl⟩; exact ⟨a * y, (negL_mul_eq_impL_negL a y).symm⟩

lemma impR_mem_annihilatorSetR (a : L) {b : L} (hb : b ∈ annihilatorSetR L) :
    impR a b ∈ annihilatorSetR L := by
  rcases hb with ⟨y, rfl⟩; exact ⟨y * a, (negR_mul_eq_impR_negR y a).symm⟩

lemma one_mem_denseSetL : (1 : L) ∈ denseSetL L := negL_one

lemma one_mem_denseSetR : (1 : L) ∈ denseSetR L := negR_one

lemma mem_denseSetL_of_le {a b : L} (ha : a ∈ denseSetL L) (hab : a ≤ b) : b ∈ denseSetL L :=
  le_zero_iff.mp ((negL_anti hab).trans_eq ha)

lemma mem_denseSetR_of_le {a b : L} (ha : a ∈ denseSetR L) (hab : a ≤ b) : b ∈ denseSetR L :=
  le_zero_iff.mp ((negR_anti hab).trans_eq ha)

lemma mul_mem_denseSetL {a b : L} (ha : a ∈ denseSetL L) (hb : b ∈ denseSetL L) :
    a * b ∈ denseSetL L := by
  rw [mem_denseSetL_iff, negL_mul_eq_impL_negL, mem_denseSetL_iff.mp hb]; exact ha

lemma mul_mem_denseSetR {a b : L} (ha : a ∈ denseSetR L) (hb : b ∈ denseSetR L) :
    a * b ∈ denseSetR L := by
  rw [mem_denseSetR_iff, negR_mul_eq_impR_negR, mem_denseSetR_iff.mp ha]; exact hb

lemma inf_mem_denseSetL {a b : L} (ha : a ∈ denseSetL L) (hb : b ∈ denseSetL L) :
    a ⊓ b ∈ denseSetL L := mem_denseSetL_of_le (mul_mem_denseSetL ha hb) (mul_le_inf a b)

lemma inf_mem_denseSetR {a b : L} (ha : a ∈ denseSetR L) (hb : b ∈ denseSetR L) :
    a ⊓ b ∈ denseSetR L := mem_denseSetR_of_le (mul_mem_denseSetR ha hb) (mul_le_inf a b)

end AnnihilatorAndDenseSets

end ResiduationAndNegationCalculus

section BaseInstances

/-- Canonical one-element pseudo BL-algebra structure on `PUnit`. -/
instance instPUnit : PseudoBLAlgebra PUnit where
  zero_eq_bot := rfl; one_eq_top := rfl; impL _ _ := PUnit.unit; impR _ _ := PUnit.unit
  le_impL_iff _ _ _ := (by simp); le_impR_iff _ _ _ := (by simp)
  inf_eq_impL_mul _ _ := rfl; inf_eq_mul_impR _ _ := rfl
  impL_sup_impL _ _ := rfl; impR_sup_impR _ _ := rfl

/-- Canonical two-element Boolean pseudo BL-algebra structure on `Bool`. -/
instance instBool : PseudoBLAlgebra Bool where
  zero_eq_bot := rfl; one_eq_top := rfl; impL a b := !a || b; impR a b := !a || b
  le_impL_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  le_impR_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  inf_eq_impL_mul a b := by cases a <;> cases b <;> rfl
  inf_eq_mul_impR a b := by cases a <;> cases b <;> rfl
  impL_sup_impL a b := by cases a <;> cases b <;> rfl
  impR_sup_impR a b := by cases a <;> cases b <;> rfl

@[simp, grind =] lemma bool_impL (a b : Bool) : impL a b = (!a || b) := rfl

@[simp, grind =] lemma bool_impR (a b : Bool) : impR a b = (!a || b) := rfl

@[grind =] lemma bool_negL (a : Bool) : negL a = !a := by cases a <;> rfl

@[grind =] lemma bool_negR (a : Bool) : negR a = !a := by cases a <;> rfl

/-- Existence witness: `Bool` is a nontrivial commutative pseudo BL-algebra. -/
theorem exists_nontrivial_comm :
    ∃ (L : Type) (_ : PseudoBLAlgebra L) (_ : Nontrivial L), ∀ a b : L, a * b = b * a :=
  ⟨Bool, inferInstance, inferInstance, Bool.and_comm⟩

end BaseInstances

end PseudoBLAlgebra

end CorePseudoBLAlgebra
section BridgesAndProducts

open PseudoBLAlgebra

/-- Every commutative `BLAlgebra L` carries a canonical symmetric `PseudoBLAlgebra L` structure
with `impL = BLAlgebra.resid` and `impR = BLAlgebra.resid`, sharing `Lattice`, `BoundedOrder`,
`Monoid`, and `Zero` definitionally. -/
@[expose, instance_reducible]
def BLAlgebra.toPseudoBLAlgebra (L : Type*) [BLAlgebra L] : PseudoBLAlgebra L where
  zero_eq_bot := BLAlgebra.zero_eq_bot; one_eq_top := BLAlgebra.one_eq_top
  impL := BLAlgebra.resid; impR := BLAlgebra.resid; le_impL_iff := BLAlgebra.le_resid_iff
  le_impR_iff a b c := by rw [mul_comm a c]; exact BLAlgebra.le_resid_iff a b c
  inf_eq_impL_mul a b := by rw [mul_comm]; exact BLAlgebra.inf_eq_mul_resid a b
  inf_eq_mul_impR := BLAlgebra.inf_eq_mul_resid
  impL_sup_impL := BLAlgebra.resid_sup_resid; impR_sup_impR := BLAlgebra.resid_sup_resid

@[simp, grind =] lemma BLAlgebra.impL_toPseudoBLAlgebra {L : Type*} [BLAlgebra L] (a b : L) :
    @PseudoBLAlgebra.impL L (BLAlgebra.toPseudoBLAlgebra L) a b = BLAlgebra.resid a b := rfl

@[simp, grind =] lemma BLAlgebra.impR_toPseudoBLAlgebra {L : Type*} [BLAlgebra L] (a b : L) :
    @PseudoBLAlgebra.impR L (BLAlgebra.toPseudoBLAlgebra L) a b = BLAlgebra.resid a b := rfl

@[simp, grind =] lemma BLAlgebra.negL_toPseudoBLAlgebra {L : Type*} [BLAlgebra L] (a : L) :
    @PseudoBLAlgebra.negL L (BLAlgebra.toPseudoBLAlgebra L) a = BLAlgebra.neg a := rfl

@[simp, grind =] lemma BLAlgebra.negR_toPseudoBLAlgebra {L : Type*} [BLAlgebra L] (a : L) :
    @PseudoBLAlgebra.negR L (BLAlgebra.toPseudoBLAlgebra L) a = BLAlgebra.neg a := rfl

/-- Every `PseudoMVAlgebra M` carries a canonical `PseudoBLAlgebra M` structure with
multiplication `PseudoMVAlgebra.pMul`, left implication `PseudoMVAlgebra.pImpR` (adjoint to
`· ⊙ a`), and right implication `PseudoMVAlgebra.pImpL` (adjoint to `a ⊙ ·`), sharing `Lattice`,
`BoundedOrder`, `Zero`, and `One` definitionally. -/
@[expose, instance_reducible]
def PseudoMVAlgebra.toPseudoBLAlgebra (M : Type*) [PseudoMVAlgebra M] : PseudoBLAlgebra M where
  toMonoid :=
    { mul := PseudoMVAlgebra.pMul
      mul_assoc := PseudoMVAlgebra.pMul_assoc
      one := 1
      one_mul := PseudoMVAlgebra.one_pMul
      mul_one := PseudoMVAlgebra.pMul_one
      npow n x := PseudoMVAlgebra.pPow x n
      npow_zero _ := rfl
      npow_succ _ _ := rfl }
  zero_eq_bot := PseudoMVAlgebra.bot_eq_zero.symm
  one_eq_top := PseudoMVAlgebra.top_eq_one.symm
  impL := PseudoMVAlgebra.pImpR
  impR := PseudoMVAlgebra.pImpL
  le_impL_iff a b c := (PseudoMVAlgebra.pMul_le_iff_le_pImpR c a b).symm
  le_impR_iff a b c := (PseudoMVAlgebra.pMul_le_iff_le_pImpL a c b).symm
  inf_eq_impL_mul a b := (PseudoMVAlgebra.pImpR_pMul a b).symm
  inf_eq_mul_impR a b := (PseudoMVAlgebra.pMul_pImpL a b).symm
  impL_sup_impL := PseudoMVAlgebra.pImpR_sup_pImpR
  impR_sup_impR := PseudoMVAlgebra.pImpL_sup_pImpL

@[simp, grind =] lemma PseudoMVAlgebra.mul_toPseudoBLAlgebra {M : Type*} [PseudoMVAlgebra M]
    (a b : M) :
    @HMul.hMul M M M (@instHMul M (PseudoMVAlgebra.toPseudoBLAlgebra M).toMonoid.toMul) a b =
      PseudoMVAlgebra.pMul a b := rfl

@[simp, grind =] lemma PseudoMVAlgebra.impL_toPseudoBLAlgebra {M : Type*} [PseudoMVAlgebra M]
    (a b : M) : @PseudoBLAlgebra.impL M (PseudoMVAlgebra.toPseudoBLAlgebra M) a b =
      PseudoMVAlgebra.pImpR a b := rfl

@[simp, grind =] lemma PseudoMVAlgebra.impR_toPseudoBLAlgebra {M : Type*} [PseudoMVAlgebra M]
    (a b : M) : @PseudoBLAlgebra.impR M (PseudoMVAlgebra.toPseudoBLAlgebra M) a b =
      PseudoMVAlgebra.pImpL a b := rfl

@[simp, grind =] lemma PseudoMVAlgebra.negL_toPseudoBLAlgebra {M : Type*} [PseudoMVAlgebra M]
    (a : M) : @PseudoBLAlgebra.negL M (PseudoMVAlgebra.toPseudoBLAlgebra M) a =
      PseudoMVAlgebra.pNegR a := by
  let _ : PseudoBLAlgebra M := PseudoMVAlgebra.toPseudoBLAlgebra M
  rw [PseudoBLAlgebra.negL_def, impL_toPseudoBLAlgebra, PseudoMVAlgebra.pImpR_zero]

@[simp, grind =] lemma PseudoMVAlgebra.negR_toPseudoBLAlgebra {M : Type*} [PseudoMVAlgebra M]
    (a : M) : @PseudoBLAlgebra.negR M (PseudoMVAlgebra.toPseudoBLAlgebra M) a =
      PseudoMVAlgebra.pNegL a := by
  let _ : PseudoBLAlgebra M := PseudoMVAlgebra.toPseudoBLAlgebra M
  rw [PseudoBLAlgebra.negR_def, impR_toPseudoBLAlgebra, PseudoMVAlgebra.pImpL_zero]

namespace Prod

/-- Componentwise pseudo BL-algebra structure on binary Cartesian products `L × M`. -/
instance instPseudoBLAlgebra {L M : Type*} [PseudoBLAlgebra L] [PseudoBLAlgebra M] :
    PseudoBLAlgebra (L × M) where
  zero_eq_bot := Prod.ext zero_eq_bot zero_eq_bot; one_eq_top := Prod.ext one_eq_top one_eq_top
  impL x y := (impL x.1 y.1, impL x.2 y.2); impR x y := (impR x.1 y.1, impR x.2 y.2)
  le_impL_iff x y z := and_congr (le_impL_iff x.1 y.1 z.1) (le_impL_iff x.2 y.2 z.2)
  le_impR_iff x y z := and_congr (le_impR_iff x.1 y.1 z.1) (le_impR_iff x.2 y.2 z.2)
  inf_eq_impL_mul x y := Prod.ext (inf_eq_impL_mul x.1 y.1) (inf_eq_impL_mul x.2 y.2)
  inf_eq_mul_impR x y := Prod.ext (inf_eq_mul_impR x.1 y.1) (inf_eq_mul_impR x.2 y.2)
  impL_sup_impL x y := Prod.ext (impL_sup_impL x.1 y.1) (impL_sup_impL x.2 y.2)
  impR_sup_impR x y := Prod.ext (impR_sup_impR x.1 y.1) (impR_sup_impR x.2 y.2)

variable {L M : Type*} [PseudoBLAlgebra L] [PseudoBLAlgebra M]
@[simp, grind =] lemma fst_impL (x y : L × M) : (impL x y).1 = impL x.1 y.1 := rfl

@[simp, grind =] lemma snd_impL (x y : L × M) : (impL x y).2 = impL x.2 y.2 := rfl

@[simp, grind =] lemma fst_impR (x y : L × M) : (impR x y).1 = impR x.1 y.1 := rfl

@[simp, grind =] lemma snd_impR (x y : L × M) : (impR x y).2 = impR x.2 y.2 := rfl

@[simp, grind =] lemma fst_negL (x : L × M) : (negL x).1 = negL x.1 := rfl

@[simp, grind =] lemma snd_negL (x : L × M) : (negL x).2 = negL x.2 := rfl

@[simp, grind =] lemma fst_negR (x : L × M) : (negR x).1 = negR x.1 := rfl

@[simp, grind =] lemma snd_negR (x : L × M) : (negR x).2 = negR x.2 := rfl

end Prod

namespace Pi

/-- Pointwise pseudo BL-algebra structure on indexed direct products `∀ i, L i`. -/
instance instPseudoBLAlgebra {ι : Type*} {L : ι → Type*} [∀ i, PseudoBLAlgebra (L i)] :
    PseudoBLAlgebra (∀ i, L i) where
  zero_eq_bot := funext fun _ ↦ zero_eq_bot; one_eq_top := funext fun _ ↦ one_eq_top
  impL f g i := impL (f i) (g i); impR f g i := impR (f i) (g i)
  le_impL_iff f g h := forall_congr' fun i ↦ le_impL_iff (f i) (g i) (h i)
  le_impR_iff f g h := forall_congr' fun i ↦ le_impR_iff (f i) (g i) (h i)
  inf_eq_impL_mul f g := funext fun i ↦ inf_eq_impL_mul (f i) (g i)
  inf_eq_mul_impR f g := funext fun i ↦ inf_eq_mul_impR (f i) (g i)
  impL_sup_impL f g := funext fun i ↦ impL_sup_impL (f i) (g i)
  impR_sup_impR f g := funext fun i ↦ impR_sup_impR (f i) (g i)

variable {ι : Type*} {L : ι → Type*} [∀ i, PseudoBLAlgebra (L i)]
@[simp, grind =] lemma impL_apply (f g : ∀ i, L i) (i : ι) : impL f g i = impL (f i) (g i) := rfl

@[simp, grind =] lemma impR_apply (f g : ∀ i, L i) (i : ι) : impR f g i = impR (f i) (g i) := rfl

@[simp, grind =] lemma negL_apply (f : ∀ i, L i) (i : ι) : negL f i = negL (f i) := rfl

@[simp, grind =] lemma negR_apply (f : ∀ i, L i) (i : ι) : negR f i = negR (f i) := rfl

end Pi

namespace PseudoBLAlgebra

/-- Canonical `PseudoBLAlgebra` instance on `PseudoMVAlgebra.TwistChang`, induced by
`PseudoMVAlgebra.toPseudoBLAlgebra`. -/
instance instTwistChang : PseudoBLAlgebra PseudoMVAlgebra.TwistChang :=
  PseudoMVAlgebra.toPseudoBLAlgebra PseudoMVAlgebra.TwistChang

/-- Non-commutativity witness: multiplication on `PseudoMVAlgebra.TwistChang` is not
commutative (`lower 1 0 * upper 1 0 ≠ upper 1 0 * lower 1 0`). -/
theorem not_mul_comm_twistChang :
    ¬ ∀ a b : PseudoMVAlgebra.TwistChang, a * b = b * a := by
  intro hcomm
  have h := congrArg id (hcomm (PseudoMVAlgebra.TwistChang.lower 1 0)
    (PseudoMVAlgebra.TwistChang.upper 1 0))
  rw [PseudoMVAlgebra.mul_toPseudoBLAlgebra, PseudoMVAlgebra.mul_toPseudoBLAlgebra,
    PseudoMVAlgebra.pMul_def, PseudoMVAlgebra.pMul_def] at h
  simp only [PseudoMVAlgebra.TwistChang.pNegL_lower, PseudoMVAlgebra.TwistChang.pNegL_upper,
    PseudoMVAlgebra.TwistChang.lower_add_upper, PseudoMVAlgebra.TwistChang.upper_add_lower,
    PseudoMVAlgebra.TwistChang.pNegR_upper] at h
  cases h

/-- Non-symmetry witness: left and right residual negations differ on `PseudoMVAlgebra.TwistChang`
(`negL (lower 1 0) ≠ negR (lower 1 0)`). -/
theorem negL_ne_negR_twistChang :
    negL (PseudoMVAlgebra.TwistChang.lower 1 0) ≠
      negR (PseudoMVAlgebra.TwistChang.lower 1 0) := by
  rw [PseudoMVAlgebra.negL_toPseudoBLAlgebra, PseudoMVAlgebra.negR_toPseudoBLAlgebra,
    PseudoMVAlgebra.TwistChang.pNegR_lower, PseudoMVAlgebra.TwistChang.pNegL_lower]
  nofun

/-- Existence witness: there exists a nontrivial non-commutative pseudo BL-algebra. -/
theorem exists_nontrivial_noncomm :
    ∃ (L : Type) (_ : PseudoBLAlgebra L) (_ : Nontrivial L), ¬ ∀ a b : L, a * b = b * a :=
  ⟨PseudoMVAlgebra.TwistChang, inferInstance, inferInstance, not_mul_comm_twistChang⟩

end PseudoBLAlgebra

end BridgesAndProducts
section Morphisms

open PseudoBLAlgebra

/-- Bundled homomorphism `f : L → M` between `PseudoBLAlgebra`s preserving `0`, `*`, `impL`, and
`impR`. -/
structure PseudoBLHom (L M : Type*) [PseudoBLAlgebra L] [PseudoBLAlgebra M] where
  /-- Underlying function of a pseudo BL-algebra homomorphism. -/
  toFun : L → M
  /-- Preservation of the zero element: `f 0 = 0`. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of monoid multiplication: `f (a * b) = f a * f b`. -/
  map_mul' : ∀ a b : L, toFun (a * b) = toFun a * toFun b
  /-- Preservation of left implication: `f (impL a b) = impL (f a) (f b)`. -/
  map_impL' : ∀ a b : L, toFun (impL a b) = impL (toFun a) (toFun b)
  /-- Preservation of right implication: `f (impR a b) = impR (f a) (f b)`. -/
  map_impR' : ∀ a b : L, toFun (impR a b) = impR (toFun a) (toFun b)

namespace PseudoBLHom

/-- Function coercion for bundled pseudo BL-algebra homomorphisms `PseudoBLHom`. -/
instance instFunLike {L M : Type*} [PseudoBLAlgebra L] [PseudoBLAlgebra M] :
    FunLike (PseudoBLHom L M) L M where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

section BasicAndProd
variable {L M N : Type*} [PseudoBLAlgebra L] [PseudoBLAlgebra M] [PseudoBLAlgebra N]

@[ext] lemma ext {f g : PseudoBLHom L M} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma toFun_eq_coe (f : PseudoBLHom L M) : f.toFun = ⇑f := rfl

@[simp, grind =] lemma mk_apply (f : L → M) (h0 : f 0 = 0) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hL : ∀ a b, f (impL a b) = impL (f a) (f b))
    (hR : ∀ a b, f (impR a b) = impR (f a) (f b)) (a : L) : (mk f h0 hmul hL hR) a = f a := rfl

@[simp, grind =] lemma map_zero (f : PseudoBLHom L M) : f 0 = 0 := f.map_zero'

@[simp, grind =] lemma map_mul (f : PseudoBLHom L M) (a b : L) : f (a * b) = f a * f b :=
  f.map_mul' a b

@[simp, grind =] lemma map_impL (f : PseudoBLHom L M) (a b : L) :
    f (impL a b) = impL (f a) (f b) := f.map_impL' a b

@[simp, grind =] lemma map_impR (f : PseudoBLHom L M) (a b : L) :
    f (impR a b) = impR (f a) (f b) := f.map_impR' a b

/-- Every pseudo BL-algebra homomorphism preserves `1`. -/
@[simp, grind =] theorem map_one (f : PseudoBLHom L M) : f 1 = 1 := by
  have h1 : (1 : L) = impL 0 0 := (zero_impL 0).symm
  rw [h1, f.map_impL, f.map_zero, impL_self]

/-- Every pseudo BL-algebra homomorphism preserves `⊥`. -/
@[simp, grind =] theorem map_bot (f : PseudoBLHom L M) : f ⊥ = ⊥ := by
  rw [← zero_eq_bot, f.map_zero, zero_eq_bot]

/-- Every pseudo BL-algebra homomorphism preserves `⊤`. -/
@[simp, grind =] theorem map_top (f : PseudoBLHom L M) : f ⊤ = ⊤ := by
  rw [← one_eq_top, f.map_one, one_eq_top]

/-- Every pseudo BL-algebra homomorphism preserves `negL`. -/
@[simp, grind =] theorem map_negL (f : PseudoBLHom L M) (a : L) : f (negL a) = negL (f a) := by
  rw [negL_def, f.map_impL, f.map_zero, negL_def]

/-- Every pseudo BL-algebra homomorphism preserves `negR`. -/
@[simp, grind =] theorem map_negR (f : PseudoBLHom L M) (a : L) : f (negR a) = negR (f a) := by
  rw [negR_def, f.map_impR, f.map_zero, negR_def]

/-- Every pseudo BL-algebra homomorphism preserves `⊓`. -/
@[simp, grind =] theorem map_inf (f : PseudoBLHom L M) (a b : L) : f (a ⊓ b) = f a ⊓ f b := by
  rw [inf_eq_impL_mul, f.map_mul, f.map_impL, ← inf_eq_impL_mul]

/-- Every pseudo BL-algebra homomorphism preserves `⊔`. -/
@[simp, grind =] theorem map_sup (f : PseudoBLHom L M) (a b : L) : f (a ⊔ b) = f a ⊔ f b := by
  rw [sup_eq_impR_impL_inf, f.map_inf, f.map_impR, f.map_impL, f.map_impR, f.map_impL,
    ← sup_eq_impR_impL_inf]

/-- Every pseudo BL-algebra homomorphism is monotone with respect to the lattice order. -/
theorem monotone (f : PseudoBLHom L M) : Monotone f := fun a b hab ↦ by
  rw [le_iff_impL_eq_one, ← f.map_impL, le_iff_impL_eq_one.mp hab, f.map_one]

variable (L) in
/-- Identity pseudo BL-algebra homomorphism on `L`. -/
@[expose] def id : PseudoBLHom L L := ⟨_root_.id, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma id_def : ⇑(PseudoBLHom.id L) = _root_.id := rfl

@[simp, grind =] lemma id_apply (a : L) : PseudoBLHom.id L a = a := rfl

/-- Composition of pseudo BL-algebra homomorphisms `g.comp f`. -/
@[expose] def comp (g : PseudoBLHom M N) (f : PseudoBLHom L M) : PseudoBLHom L N :=
  ⟨fun a ↦ g (f a), by rw [f.map_zero, g.map_zero], fun a b ↦ by rw [f.map_mul, g.map_mul],
    fun a b ↦ by rw [f.map_impL, g.map_impL], fun a b ↦ by rw [f.map_impR, g.map_impR]⟩

lemma comp_def (g : PseudoBLHom M N) (f : PseudoBLHom L M) : ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] lemma comp_apply (g : PseudoBLHom M N) (f : PseudoBLHom L M) (a : L) :
    g.comp f a = g (f a) := rfl

@[simp, grind =] lemma id_comp (f : PseudoBLHom L M) : (PseudoBLHom.id M).comp f = f := by ext; rfl

@[simp, grind =] lemma comp_id (f : PseudoBLHom L M) : f.comp (PseudoBLHom.id L) = f := by ext; rfl

lemma comp_assoc {P : Type*} [PseudoBLAlgebra P] (h : PseudoBLHom N P) (g : PseudoBLHom M N)
    (f : PseudoBLHom L M) : (h.comp g).comp f = h.comp (g.comp f) := rfl

variable (L M) in
/-- First projection `L × M → L` as a bundled `PseudoBLHom`. -/
@[expose] def fst : PseudoBLHom (L × M) L :=
  ⟨Prod.fst, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma fst_def : ⇑(PseudoBLHom.fst L M) = Prod.fst := rfl

@[simp, grind =] lemma fst_apply (x : L × M) : PseudoBLHom.fst L M x = x.1 := rfl

variable (L M) in
/-- Second projection `L × M → M` as a bundled `PseudoBLHom`. -/
@[expose] def snd : PseudoBLHom (L × M) M :=
  ⟨Prod.snd, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma snd_def : ⇑(PseudoBLHom.snd L M) = Prod.snd := rfl

@[simp, grind =] lemma snd_apply (x : L × M) : PseudoBLHom.snd L M x = x.2 := rfl

/-- Universal pairing homomorphism `N → L × M` of two `PseudoBLHom`s. -/
@[expose] def prod (f : PseudoBLHom N L) (g : PseudoBLHom N M) : PseudoBLHom N (L × M) :=
  ⟨fun a ↦ (f a, g a), Prod.ext f.map_zero g.map_zero,
    fun a b ↦ Prod.ext (f.map_mul a b) (g.map_mul a b),
    fun a b ↦ Prod.ext (f.map_impL a b) (g.map_impL a b),
    fun a b ↦ Prod.ext (f.map_impR a b) (g.map_impR a b)⟩

lemma prod_def (f : PseudoBLHom N L) (g : PseudoBLHom N M) :
    ⇑(f.prod g) = fun a ↦ (f a, g a) := rfl

@[simp, grind =] lemma prod_apply (f : PseudoBLHom N L) (g : PseudoBLHom N M) (a : N) :
    f.prod g a = (f a, g a) := rfl

@[simp, grind =] lemma fst_comp_prod (f : PseudoBLHom N L) (g : PseudoBLHom N M) :
    (PseudoBLHom.fst L M).comp (f.prod g) = f := by ext; rfl

@[simp, grind =] lemma snd_comp_prod (f : PseudoBLHom N L) (g : PseudoBLHom N M) :
    (PseudoBLHom.snd L M).comp (f.prod g) = g := by ext; rfl

end BasicAndProd

/-- Coordinate projection `(∀ j, L j) → L i` as a bundled `PseudoBLHom`. -/
@[expose] def proj {ι : Type*} (L : ι → Type*) [∀ j, PseudoBLAlgebra (L j)] (i : ι) :
    PseudoBLHom (∀ j, L j) (L i) :=
  ⟨fun f ↦ f i, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma proj_def {ι : Type*} (L : ι → Type*) [∀ j, PseudoBLAlgebra (L j)] (i : ι) :
    ⇑(PseudoBLHom.proj L i) = Function.eval i := rfl

@[simp, grind =] lemma proj_apply {ι : Type*} {L : ι → Type*} [∀ j, PseudoBLAlgebra (L j)] (i : ι)
    (f : ∀ j, L j) : PseudoBLHom.proj L i f = f i := rfl

/-- Universal indexed pairing homomorphism `N → ∀ i, L i` induced by a family of
`PseudoBLHom`s. -/
@[expose] def pi {ι : Type*} {L : ι → Type*} [∀ j, PseudoBLAlgebra (L j)] {N : Type*}
    [PseudoBLAlgebra N] (f : ∀ i, PseudoBLHom N (L i)) : PseudoBLHom N (∀ i, L i) :=
  ⟨fun a i ↦ f i a, funext fun i ↦ (f i).map_zero,
    fun a b ↦ funext fun i ↦ (f i).map_mul a b, fun a b ↦ funext fun i ↦ (f i).map_impL a b,
    fun a b ↦ funext fun i ↦ (f i).map_impR a b⟩

lemma pi_def {ι : Type*} {L : ι → Type*} [∀ j, PseudoBLAlgebra (L j)] {N : Type*}
    [PseudoBLAlgebra N] (f : ∀ i, PseudoBLHom N (L i)) :
    ⇑(PseudoBLHom.pi f) = fun a i ↦ f i a := rfl

@[simp, grind =] lemma pi_apply {ι : Type*} {L : ι → Type*} [∀ j, PseudoBLAlgebra (L j)]
    {N : Type*} [PseudoBLAlgebra N] (f : ∀ i, PseudoBLHom N (L i)) (a : N) (i : ι) :
    PseudoBLHom.pi f a i = f i a := rfl

@[simp, grind =] lemma proj_comp_pi {ι : Type*} {L : ι → Type*} [∀ j, PseudoBLAlgebra (L j)]
    {N : Type*} [PseudoBLAlgebra N] (f : ∀ i, PseudoBLHom N (L i)) (i : ι) :
    (PseudoBLHom.proj L i).comp (PseudoBLHom.pi f) = f i := by ext; rfl

/-- Non-vacuity witness: `PseudoBLHom (Bool × Bool) Bool` is nontrivial. -/
scoped instance instNontrivialProdBool : Nontrivial (PseudoBLHom (Bool × Bool) Bool) where
  exists_pair_ne := ⟨PseudoBLHom.fst Bool Bool, PseudoBLHom.snd Bool Bool, fun h ↦ by
    have hval := DFunLike.congr_fun h (true, false); cases hval⟩

end PseudoBLHom

/-- Bundled isomorphism `e : L ≃ M` between `PseudoBLAlgebra`s preserving `0`, `*`, `impL`, and
`impR`. -/
structure PseudoBLEquiv (L M : Type*) [PseudoBLAlgebra L] [PseudoBLAlgebra M] extends
    L ≃ M, PseudoBLHom L M

/-- Underlying equivalence of a `PseudoBLEquiv`. -/
add_decl_doc PseudoBLEquiv.toEquiv

/-- Underlying `PseudoBLHom` of a `PseudoBLEquiv`. -/
add_decl_doc PseudoBLEquiv.toPseudoBLHom

namespace PseudoBLEquiv

/-- Equivalence-like coercion for bundled pseudo BL-algebra isomorphisms `PseudoBLEquiv`. -/
instance instEquivLike {L M : Type*} [PseudoBLAlgebra L] [PseudoBLAlgebra M] :
    EquivLike (PseudoBLEquiv L M) L M where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' | ⟨⟨_, _, _, _⟩, _, _, _, _⟩, ⟨⟨_, _, _, _⟩, _, _, _, _⟩, rfl, rfl => rfl

variable {L M N : Type*} [PseudoBLAlgebra L] [PseudoBLAlgebra M] [PseudoBLAlgebra N]

@[ext] lemma ext {e₁ e₂ : PseudoBLEquiv L M} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toEquiv (e : PseudoBLEquiv L M) : ⇑e.toEquiv = ⇑e := rfl

@[simp, grind =] lemma coe_toPseudoBLHom (e : PseudoBLEquiv L M) : ⇑e.toPseudoBLHom = ⇑e := rfl

lemma toPseudoBLHom_eq_coe (e : PseudoBLEquiv L M) :
    e.toPseudoBLHom = ⟨⇑e, e.map_zero', e.map_mul', e.map_impL', e.map_impR'⟩ := rfl

@[simp, grind =] lemma map_zero (e : PseudoBLEquiv L M) : e 0 = 0 := e.toPseudoBLHom.map_zero

@[simp, grind =] lemma map_one (e : PseudoBLEquiv L M) : e 1 = 1 := e.toPseudoBLHom.map_one

@[simp, grind =] lemma map_bot (e : PseudoBLEquiv L M) : e ⊥ = ⊥ := e.toPseudoBLHom.map_bot

@[simp, grind =] lemma map_top (e : PseudoBLEquiv L M) : e ⊤ = ⊤ := e.toPseudoBLHom.map_top

@[simp, grind =] lemma map_mul (e : PseudoBLEquiv L M) (a b : L) :
    e (a * b) = e a * e b := e.toPseudoBLHom.map_mul a b

@[simp, grind =] lemma map_impL (e : PseudoBLEquiv L M) (a b : L) :
    e (impL a b) = impL (e a) (e b) := e.toPseudoBLHom.map_impL a b

@[simp, grind =] lemma map_impR (e : PseudoBLEquiv L M) (a b : L) :
    e (impR a b) = impR (e a) (e b) := e.toPseudoBLHom.map_impR a b

@[simp, grind =] lemma map_inf (e : PseudoBLEquiv L M) (a b : L) :
    e (a ⊓ b) = e a ⊓ e b := e.toPseudoBLHom.map_inf a b

@[simp, grind =] lemma map_sup (e : PseudoBLEquiv L M) (a b : L) :
    e (a ⊔ b) = e a ⊔ e b := e.toPseudoBLHom.map_sup a b

@[simp, grind =] lemma map_negL (e : PseudoBLEquiv L M) (a : L) :
    e (negL a) = negL (e a) := e.toPseudoBLHom.map_negL a

@[simp, grind =] lemma map_negR (e : PseudoBLEquiv L M) (a : L) :
    e (negR a) = negR (e a) := e.toPseudoBLHom.map_negR a

/-- Every pseudo BL-algebra isomorphism preserves and reflects the lattice order. -/
@[simp, grind =] theorem map_le_map_iff (e : PseudoBLEquiv L M) {a b : L} :
    e a ≤ e b ↔ a ≤ b := by
  rw [le_iff_impL_eq_one, le_iff_impL_eq_one, ← e.map_impL, ← e.map_one]
  exact (EquivLike.injective e).eq_iff

/-- Underlying order isomorphism `L ≃o M` of a `PseudoBLEquiv`. -/
@[expose] def toOrderIso (e : PseudoBLEquiv L M) : L ≃o M := ⟨e.toEquiv, e.map_le_map_iff⟩

lemma toOrderIso_def (e : PseudoBLEquiv L M) :
    e.toOrderIso = ⟨e.toEquiv, e.map_le_map_iff⟩ := rfl

@[simp, grind =] lemma toOrderIso_apply (e : PseudoBLEquiv L M) (a : L) :
    e.toOrderIso a = e a := rfl

variable (L) in
/-- Identity pseudo BL-algebra isomorphism on `L`. -/
@[expose, refl] def refl : PseudoBLEquiv L L :=
  ⟨Equiv.refl L, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma refl_def : ⇑(PseudoBLEquiv.refl L) = _root_.id := rfl

@[simp, grind =] lemma refl_apply (a : L) : PseudoBLEquiv.refl L a = a := rfl

/-- Inverse of a pseudo BL-algebra isomorphism `e : PseudoBLEquiv L M`. -/
@[expose, symm] def symm (e : PseudoBLEquiv L M) : PseudoBLEquiv M L where
  toEquiv := e.toEquiv.symm
  map_zero' := (EquivLike.injective e) ((e.right_inv 0).trans e.map_zero.symm)
  map_mul' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (a * b)) = e (e.toEquiv.symm a * e.toEquiv.symm b)
    rw [e.map_mul]
    exact (e.right_inv _).trans (congrArg₂ (· * ·) (e.right_inv a) (e.right_inv b)).symm
  map_impL' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (impL a b)) = e (impL (e.toEquiv.symm a) (e.toEquiv.symm b))
    rw [e.map_impL]
    exact (e.right_inv _).trans (congrArg₂ impL (e.right_inv a) (e.right_inv b)).symm
  map_impR' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (impR a b)) = e (impR (e.toEquiv.symm a) (e.toEquiv.symm b))
    rw [e.map_impR]
    exact (e.right_inv _).trans (congrArg₂ impR (e.right_inv a) (e.right_inv b)).symm

lemma symm_def (e : PseudoBLEquiv L M) : ⇑e.symm = e.invFun := rfl

@[simp, grind =] lemma symm_symm (e : PseudoBLEquiv L M) : e.symm.symm = e := by ext; rfl

@[simp, grind =] lemma symm_apply_apply (e : PseudoBLEquiv L M) (a : L) :
    e.symm (e a) = a := e.left_inv a

@[simp, grind =] lemma apply_symm_apply (e : PseudoBLEquiv L M) (b : M) :
    e (e.symm b) = b := e.right_inv b

@[simp, grind =] lemma toOrderIso_symm_apply (e : PseudoBLEquiv L M) (b : M) :
    e.toOrderIso.symm b = e.symm b := rfl

/-- Composition of pseudo BL-algebra isomorphisms `e₁.trans e₂`. -/
@[expose, trans] def trans (e₁ : PseudoBLEquiv L M) (e₂ : PseudoBLEquiv M N) :
    PseudoBLEquiv L N where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv; __ := e₂.toPseudoBLHom.comp e₁.toPseudoBLHom

lemma trans_def (e₁ : PseudoBLEquiv L M) (e₂ : PseudoBLEquiv M N) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[simp, grind =] lemma trans_apply (e₁ : PseudoBLEquiv L M) (e₂ : PseudoBLEquiv M N) (a : L) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

@[simp, grind =] lemma toPseudoBLHom_refl :
    (PseudoBLEquiv.refl L).toPseudoBLHom = PseudoBLHom.id L := rfl

@[simp, grind =] lemma toPseudoBLHom_trans (e₁ : PseudoBLEquiv L M) (e₂ : PseudoBLEquiv M N) :
    (e₁.trans e₂).toPseudoBLHom = e₂.toPseudoBLHom.comp e₁.toPseudoBLHom := rfl

@[simp, grind =] lemma symm_comp_toPseudoBLHom (e : PseudoBLEquiv L M) :
    e.symm.toPseudoBLHom.comp e.toPseudoBLHom = PseudoBLHom.id L := by ext a; simp

@[simp, grind =] lemma toPseudoBLHom_comp_symm (e : PseudoBLEquiv L M) :
    e.toPseudoBLHom.comp e.symm.toPseudoBLHom = PseudoBLHom.id M := by ext b; simp

/-- Construct a `PseudoBLEquiv` from a bijective `PseudoBLHom`. -/
@[expose] noncomputable def ofBijective (f : PseudoBLHom L M) (hf : Function.Bijective f) :
    PseudoBLEquiv L M := ⟨Equiv.ofBijective f hf, f.map_zero, f.map_mul, f.map_impL, f.map_impR⟩

lemma ofBijective_def (f : PseudoBLHom L M) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = ⇑f := rfl

@[simp, grind =] lemma ofBijective_apply (f : PseudoBLHom L M) (hf : Function.Bijective f)
    (a : L) : ofBijective f hf a = f a := rfl

/-- Non-vacuity witness: `PseudoBLEquiv (Bool × Bool) (Bool × Bool)` is nontrivial. -/
scoped instance instNontrivialProdBool :
    Nontrivial (PseudoBLEquiv (Bool × Bool) (Bool × Bool)) where
  exists_pair_ne :=
    ⟨PseudoBLEquiv.refl (Bool × Bool),
      ⟨Equiv.prodComm Bool Bool, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      fun h ↦ by have hval := congrArg Prod.fst (DFunLike.congr_fun h (true, false)); cases hval⟩

end PseudoBLEquiv

end Morphisms

end PaperLib
