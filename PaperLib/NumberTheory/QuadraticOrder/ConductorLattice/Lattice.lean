module

public import Mathlib.Data.PNat.Prime
public import Mathlib.NumberTheory.Divisors
public import TauCeti.Algebra.Order.Ring.Square
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.LinearAlgebra.Unimodular
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic

/-!
# Divisibility Poset and the Antitone Lattice of Quadratic Orders

This module introduces the divisibility poset wrapper `Divisibility`, equips orders in a number
field with their natural inclusion partial order and maximal-order top element, and establishes the
antitone distributive lattice isomorphism between $(\mathbb{N}_+, \mid)$ and orders in a quadratic
number field, realizing binary joins as $\gcd$-indexed additive sums, binary meets as
$\mathrm{lcm}$-indexed intersections, and overorder posets as dual divisor posets of cardinality
$\tau(f)$.

## Main declarations

- `Divisibility`, `Divisibility.toDiv`, `Divisibility.instDistribLatticePNat`,
  `Divisibility.instOrderBotPNat`, `Divisibility.instPartialOrderDivisors`: divisibility poset and
  $\gcd$/$\mathrm{lcm}$ distributive lattice wrapper.
- `TauCeti.GlobalNumberFields.NumberFieldOrder.instPartialOrder`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.instOrderTop`: inclusion partial order and maximal
  top element on `NumberFieldOrder K`.
- `TauCeti.GlobalNumberFields.NumberFieldOrder.quadraticOrderIsoDualPNat`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.toRingOfIntegers_intAddMulOrder_inf`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.toSubalgebra_intAddMulOrder_inf`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.toSubmodule_intAddMulOrder_add`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.toSubalgebra_intAddMulOrder_sup`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.quadraticSup`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.quadraticInf`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.isLUB_quadraticSup`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.isGLB_quadraticInf`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.instDistribLattice`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.overorderOrderIsoDivisors`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.finite_overorders`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_overorders_eq_card_divisors`: antitone divisor
  isomorphisms, binary $\gcd$-sum join and $\mathrm{lcm}$-intersection meet, and overorder count.
- `TauCeti.QuadraticOrder.strict_lt_and_overorders_neg_twelve`: concrete strict-inclusion and
  overorder-cardinality witness in $\mathbb{Q}(\sqrt{-12})$.
-/

@[expose] public section

open scoped _root_.NumberField

/-- Order-theoretic type wrapper equipping a carrier `α` (such as a monoid `M` or a subtype of
divisors) with its divisibility partial order rather than its ambient arithmetic order. -/
structure Divisibility (α : Type*) where
  /-- Wraps an element of `α` in the `Divisibility` order synonym. -/
  ofDiv ::
  /-- Unwraps an element of `Divisibility α` back to `α`. -/
  val : α
deriving DecidableEq

namespace Divisibility

/-- Canonical equivalence between `α` and `Divisibility α`. -/
def toDiv {α : Type*} : α ≃ Divisibility α where
  toFun := ofDiv
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unwrapping `toDiv a` recovers `a`. -/
@[simp] theorem val_toDiv {α : Type*} (a : α) : (toDiv a).val = a := rfl

/-- Rewrapping `a.val` via `toDiv` recovers `a`. -/
@[simp] theorem toDiv_val {α : Type*} (a : Divisibility α) : toDiv a.val = a := rfl

/-- The inverse of `toDiv` returns the underlying value `a.val`. -/
@[simp] theorem coe_symm_toDiv {α : Type*} (a : Divisibility α) : toDiv.symm a = a.val := rfl

/-- Extensionality for `Divisibility α`. -/
@[ext]
theorem ext {α : Type*} {a b : Divisibility α} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- Finite-type transfer across `Divisibility.toDiv`. -/
instance instFintype {α : Type*} [Fintype α] : Fintype (Divisibility α) := Fintype.ofEquiv α toDiv

/-- Finiteness transfer across `Divisibility.toDiv`. -/
instance instFinite {α : Type*} [Finite α] : Finite (Divisibility α) := Finite.of_equiv α toDiv

/-- Nontriviality transfer across `Divisibility.toDiv`. -/
instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (Divisibility α) :=
  Function.Injective.nontrivial (f := (toDiv : α ≃ Divisibility α)) toDiv.injective

/-- Preorder on `Divisibility M` for any monoid `M`, ordered by $a \le b \iff a \mid b$. -/
instance instPreorder {M : Type*} [Monoid M] : Preorder (Divisibility M) where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ := dvd_trans

/-- Order comparison in `Divisibility M` is divisibility of the underlying monoid elements. -/
@[simp, grind =]
theorem le_iff_dvd {M : Type*} [Monoid M] {a b : Divisibility M} : a ≤ b ↔ a.val ∣ b.val :=
  Iff.rfl

/-- Distributive lattice structure on positive integers `Divisibility ℕ+` under divisibility, with
join given by `PNat.lcm` and meet given by `PNat.gcd`. -/
instance instDistribLatticePNat : DistribLattice (Divisibility ℕ+) where
  le_antisymm _ _ hab hba := ext <| PNat.eq <|
    Nat.dvd_antisymm (PNat.dvd_iff.mp hab) (PNat.dvd_iff.mp hba)
  sup a b := toDiv (PNat.lcm a.val b.val)
  le_sup_left a b := PNat.dvd_lcm_left a.val b.val
  le_sup_right a b := PNat.dvd_lcm_right a.val b.val
  sup_le _ _ _ := PNat.lcm_dvd
  inf a b := toDiv (PNat.gcd a.val b.val)
  inf_le_left a b := PNat.gcd_dvd_left a.val b.val
  inf_le_right a b := PNat.gcd_dvd_right a.val b.val
  le_inf _ _ _ := PNat.dvd_gcd
  le_sup_inf a b c := by
    change PNat.gcd (PNat.lcm a.val b.val) (PNat.lcm a.val c.val) ∣
      PNat.lcm a.val (PNat.gcd b.val c.val)
    rw [PNat.dvd_iff, PNat.gcd_coe, PNat.lcm_coe, PNat.lcm_coe, PNat.lcm_coe, PNat.gcd_coe]
    have ha : (a.val : ℕ) ≠ 0 := a.val.ne_zero
    have hb : (b.val : ℕ) ≠ 0 := b.val.ne_zero
    have hc : (c.val : ℕ) ≠ 0 := c.val.ne_zero
    rw [← Nat.factorization_le_iff_dvd
      (Nat.gcd_ne_zero_left (Nat.lcm_ne_zero ha hb))
      (Nat.lcm_ne_zero ha (Nat.gcd_ne_zero_left hb))]
    intro p
    simp only [Nat.factorization_gcd (Nat.lcm_ne_zero ha hb) (Nat.lcm_ne_zero ha hc),
      Nat.factorization_lcm ha hb, Nat.factorization_lcm ha hc,
      Nat.factorization_lcm ha (Nat.gcd_ne_zero_left hb),
      Nat.factorization_gcd hb hc, Finsupp.sup_apply, Finsupp.inf_apply]
    exact le_sup_inf

/-- The underlying positive integer of a join in `Divisibility ℕ+` is the least common multiple. -/
@[simp] theorem val_sup_pnat (a b : Divisibility ℕ+) : (a ⊔ b).val = PNat.lcm a.val b.val := rfl

/-- The underlying positive integer of a meet in `Divisibility ℕ+` is the greatest common divisor.
-/
@[simp] theorem val_inf_pnat (a b : Divisibility ℕ+) : (a ⊓ b).val = PNat.gcd a.val b.val := rfl

/-- Bottom element $1$ of the divisibility poset `Divisibility ℕ+`. -/
instance instOrderBotPNat : OrderBot (Divisibility ℕ+) where
  bot := toDiv 1
  bot_le a := one_dvd a.val

/-- The underlying positive integer of the bottom element of `Divisibility ℕ+` is $1$. -/
@[simp] theorem val_bot_pnat : (⊥ : Divisibility ℕ+).val = 1 := rfl

/-- Divisibility partial order on the finite subtype `{d // d ∈ n.divisors}` of positive divisors
of `n : ℕ`. -/
instance instPartialOrderDivisors {n : ℕ} : PartialOrder (Divisibility {d // d ∈ n.divisors}) where
  le a b := a.val.val ∣ b.val.val
  le_refl a := dvd_refl a.val.val
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ hab hba := ext (Subtype.ext (Nat.dvd_antisymm hab hba))

/-- Order comparison in `Divisibility {d // d ∈ n.divisors}` is divisibility of the underlying
divisors. -/
@[simp, grind =]
theorem le_divisors_iff_dvd {n : ℕ} {a b : Divisibility {d // d ∈ n.divisors}} :
    a ≤ b ↔ a.val.val ∣ b.val.val := Iff.rfl

end Divisibility

namespace Nat

/-- Every element of `n.divisors` is nonzero. -/
instance instNeZeroSubtypeMemDivisors {n : ℕ} (d : {d // d ∈ n.divisors}) : NeZero d.val :=
  ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩

end Nat

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

section OrderInclusion

variable {K : Type*} [Field K] [NumberField K]

/-- Inclusion partial order on orders in a number field `K`, defined by inclusion of underlying
`ℤ`-subalgebras `O.toSubalgebra ≤ O'.toSubalgebra`. -/
instance instPartialOrder : PartialOrder (NumberFieldOrder K) :=
  PartialOrder.lift toSubalgebra fun _ _ ↦ ext

/-- Order comparison on `NumberFieldOrder K` is inclusion of underlying `ℤ`-subalgebras. -/
@[simp, grind =]
theorem le_iff_toSubalgebra_le {O O' : NumberFieldOrder K} :
    O ≤ O' ↔ O.toSubalgebra ≤ O'.toSubalgebra := Iff.rfl

/-- The maximal order $\mathcal{O}_K$ is the top element of `NumberFieldOrder K` under inclusion. -/
instance instOrderTop : OrderTop (NumberFieldOrder K) where
  top := maximalNumberFieldOrder K
  le_top O := le_iff_toSubalgebra_le.mpr
    (O.le_ringOfIntegers.trans_eq (maximalNumberFieldOrder_toSubalgebra K).symm)

/-- The top element of `NumberFieldOrder K` is `maximalNumberFieldOrder K`. -/
@[simp]
theorem top_eq_maximalNumberFieldOrder : (⊤ : NumberFieldOrder K) = maximalNumberFieldOrder K :=
  rfl

end OrderInclusion

section QuadraticLattice

variable {K : Type*} [Field K] [NumberField K]

/-- In a quadratic number field $K$, orders `NumberFieldOrder K` ordered by inclusion are
order-isomorphic to `(Divisibility ℕ+)ᵒᵈ` (i.e. antitonically isomorphic to $(\mathbb{N}_+, \mid)$)
via $\mathcal{O} \mapsto [\mathcal{O}_K : \mathcal{O}]$ with inverse
$f \mapsto \mathcal{O}_f = \mathbb{Z} + f \mathcal{O}_K$. -/
noncomputable def quadraticOrderIsoDualPNat (hK : Module.finrank ℚ K = 2) :
    NumberFieldOrder K ≃o (Divisibility ℕ+)ᵒᵈ :=
  Equiv.toOrderIso
    { toFun O := OrderDual.toDual
        (Divisibility.toDiv (Nat.toPNat O.index (Nat.pos_of_ne_zero O.index_ne_zero)))
      invFun f := intAddMulOrder K ((OrderDual.ofDual f).val : ℕ)
      left_inv O := (eq_intAddMulOrder_index hK O).symm
      right_inv f := by
        apply OrderDual.ofDual.injective; apply Divisibility.ext; apply PNat.eq
        change (intAddMulOrder K ((OrderDual.ofDual f).val : ℕ)).index =
          ((OrderDual.ofDual f).val : ℕ)
        rw [index_intAddMulOrder, hK]; simp }
    (fun O O' h ↦ by
      change Nat.toPNat O'.index (Nat.pos_of_ne_zero O'.index_ne_zero) ∣
        Nat.toPNat O.index (Nat.pos_of_ne_zero O.index_ne_zero)
      exact PNat.dvd_iff.mpr (index_dvd_index_of_le h))
    (fun _ _ h ↦ le_iff_toSubalgebra_le.mpr
      ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (PNat.dvd_iff.mp h)))

/-- Evaluating `quadraticOrderIsoDualPNat` at an order $\mathcal{O}$ yields its index
$[\mathcal{O}_K : \mathcal{O}]$. -/
@[simp]
theorem val_ofDual_quadraticOrderIsoDualPNat_apply (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) :
    ((OrderDual.ofDual (quadraticOrderIsoDualPNat hK O)).val : ℕ) = O.index := rfl

/-- The inverse of `quadraticOrderIsoDualPNat` sends a dual positive integer $f$ to
$\mathcal{O}_f = \mathbb{Z} + f \mathcal{O}_K$. -/
@[simp]
theorem quadraticOrderIsoDualPNat_symm_apply (hK : Module.finrank ℚ K = 2)
    (f : (Divisibility ℕ+)ᵒᵈ) :
    (quadraticOrderIsoDualPNat hK).symm f =
      intAddMulOrder K ((OrderDual.ofDual f).val : ℕ) := rfl

private theorem exists_basis_one_mem_intAddMulOrder_iff (hK : Module.finrank ℚ K = 2) :
    ∃ b : Module.Basis (Fin 2) ℤ (𝓞 K), b 0 = 1 ∧
      ∀ (f : ℕ) [NeZero f] (x : 𝓞 K),
        x ∈ (intAddMulOrder K f).toRingOfIntegers ↔ (f : ℤ) ∣ b.coord 1 x := by
  obtain ⟨b, hb⟩ := (Module.Free.isUnimodular_one (R := ℤ) (A := 𝓞 K)).exists_basis_zero_eq
    (by rw [_root_.NumberField.RingOfIntegers.rank, hK])
  refine ⟨b, hb, fun f _ x ↦ ?_⟩
  rw [mem_toRingOfIntegers_intAddMulOrder]
  have hdecomp (z : 𝓞 K) : z = (b.coord 0 z : 𝓞 K) + b.coord 1 z • b 1 := by
    simpa [Fin.sum_univ_two, hb, Algebra.smul_def] using (b.sum_repr z).symm
  constructor
  · rintro ⟨a, y, rfl⟩
    have hc1 : b.coord 1 (a : 𝓞 K) = 0 := by
      have ha : (a : 𝓞 K) = a • b 0 := by rw [hb, Algebra.smul_def, mul_one]; rfl
      rw [ha, map_smul]; simp [Module.Basis.coord_apply]
    have hc2 : b.coord 1 ((f : 𝓞 K) * y) = (f : ℤ) * b.coord 1 y := by
      have hf : (f : 𝓞 K) * y = (f : ℤ) • y := by simp [Algebra.smul_def]
      rw [hf, map_smul, smul_eq_mul]
    rw [map_add, hc1, zero_add, hc2]; exact dvd_mul_right _ _
  · rintro ⟨c, hc⟩
    refine ⟨b.coord 0 x, c • b 1, ?_⟩
    conv_lhs => rw [hdecomp x]
    rw [hc]; simp [Algebra.smul_def, mul_assoc]

/-- In a quadratic field $K$, the intersection of $\mathcal{O}_f$ and $\mathcal{O}_g$ inside
$\mathcal{O}_K$ equals $\mathcal{O}_{\mathrm{lcm}(f, g)}$. -/
theorem toRingOfIntegers_intAddMulOrder_inf (hK : Module.finrank ℚ K = 2)
    (f g : ℕ) [NeZero f] [NeZero g] :
    let _ : NeZero (Nat.lcm f g) := ⟨Nat.lcm_ne_zero (NeZero.ne f) (NeZero.ne g)⟩
    (intAddMulOrder K f).toRingOfIntegers ⊓ (intAddMulOrder K g).toRingOfIntegers =
      (intAddMulOrder K (Nat.lcm f g)).toRingOfIntegers := by
  let _ : NeZero (Nat.lcm f g) := ⟨Nat.lcm_ne_zero (NeZero.ne f) (NeZero.ne g)⟩
  obtain ⟨b, -, hmem⟩ := exists_basis_one_mem_intAddMulOrder_iff hK
  ext x; rw [Algebra.mem_inf, hmem f x, hmem g x, hmem (Nat.lcm f g) x]
  constructor
  · rintro ⟨hf, hg⟩
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hf hg ⊢; exact Nat.lcm_dvd hf hg
  · intro hlcm
    have hlcm_nat : Nat.lcm f g ∣ (b.coord 1 x).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hlcm)
    exact ⟨Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ((Nat.dvd_lcm_left f g).trans hlcm_nat)),
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ((Nat.dvd_lcm_right f g).trans hlcm_nat))⟩

/-- In a quadratic field $K$, the subalgebra intersection $\mathcal{O}_f \cap \mathcal{O}_g$
equals $\mathcal{O}_{\mathrm{lcm}(f, g)}$. -/
theorem toSubalgebra_intAddMulOrder_inf (hK : Module.finrank ℚ K = 2)
    (f g : ℕ) [NeZero f] [NeZero g] :
    let _ : NeZero (Nat.lcm f g) := ⟨Nat.lcm_ne_zero (NeZero.ne f) (NeZero.ne g)⟩
    (intAddMulOrder K f).toSubalgebra ⊓ (intAddMulOrder K g).toSubalgebra =
      (intAddMulOrder K (Nat.lcm f g)).toSubalgebra := by
  let _ : NeZero (Nat.lcm f g) := ⟨Nat.lcm_ne_zero (NeZero.ne f) (NeZero.ne g)⟩
  ext x; constructor
  · intro hx
    let z : 𝓞 K := ⟨x, (intAddMulOrder K f).le_ringOfIntegers hx.1⟩
    have hmem : z ∈ (intAddMulOrder K f).toRingOfIntegers ⊓
        (intAddMulOrder K g).toRingOfIntegers :=
      ⟨(intAddMulOrder K f).mem_toRingOfIntegers.mpr hx.1,
        (intAddMulOrder K g).mem_toRingOfIntegers.mpr hx.2⟩
    rw [toRingOfIntegers_intAddMulOrder_inf hK f g] at hmem
    exact (intAddMulOrder K (Nat.lcm f g)).mem_toRingOfIntegers.mp hmem
  · intro hx
    let z : 𝓞 K := ⟨x, (intAddMulOrder K (Nat.lcm f g)).le_ringOfIntegers hx⟩
    have hmem : z ∈ (intAddMulOrder K (Nat.lcm f g)).toRingOfIntegers :=
      (intAddMulOrder K (Nat.lcm f g)).mem_toRingOfIntegers.mpr hx
    rw [← toRingOfIntegers_intAddMulOrder_inf hK f g] at hmem
    exact ⟨(intAddMulOrder K f).mem_toRingOfIntegers.mp hmem.1,
      (intAddMulOrder K g).mem_toRingOfIntegers.mp hmem.2⟩

private theorem toSubmodule_toRingOfIntegers_intAddMulOrder_sup (hK : Module.finrank ℚ K = 2)
    (f g : ℕ) [NeZero f] [NeZero g] :
    let _ : NeZero (Nat.gcd f g) := ⟨Nat.gcd_ne_zero_left (NeZero.ne f)⟩
    Subalgebra.toSubmodule (intAddMulOrder K f).toRingOfIntegers ⊔
        Subalgebra.toSubmodule (intAddMulOrder K g).toRingOfIntegers =
      Subalgebra.toSubmodule (intAddMulOrder K (Nat.gcd f g)).toRingOfIntegers := by
  let _ : NeZero (Nat.gcd f g) := ⟨Nat.gcd_ne_zero_left (NeZero.ne f)⟩
  obtain ⟨b, hb, hmem⟩ := exists_basis_one_mem_intAddMulOrder_iff hK
  apply le_antisymm
  · refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [Subalgebra.mem_toSubmodule, hmem (Nat.gcd f g) x]
      exact (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left f g)).trans ((hmem f x).mp hx)
    · rw [Subalgebra.mem_toSubmodule, hmem (Nat.gcd f g) x]
      exact (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right f g)).trans ((hmem g x).mp hx)
  · intro x hx
    obtain ⟨c, hc⟩ := (hmem (Nat.gcd f g) x).mp hx
    have hdecomp : x = (b.coord 0 x : 𝓞 K) + b.coord 1 x • b 1 := by
      simpa [Fin.sum_univ_two, hb, Algebra.smul_def] using (b.sum_repr x).symm
    set u := f * Nat.gcdA f g * c
    set v := g * Nat.gcdB f g * c
    have hc_eq : b.coord 1 x = u + v := by rw [hc]; linear_combination c * Nat.gcd_eq_gcd_ab f g
    have hx_eq : x = ((b.coord 0 x : 𝓞 K) + u • b 1) + v • b 1 := by
      conv_lhs => rw [hdecomp]
      rw [hc_eq, add_smul, add_assoc]
    rw [hx_eq]; refine Submodule.add_mem_sup ?_ ?_
    · rw [Subalgebra.mem_toSubmodule, hmem f]
      have ha : (b.coord 0 x : 𝓞 K) = b.coord 0 x • b 0 := by
        rw [hb, Algebra.smul_def, mul_one]; rfl
      have hc1 : b.coord 1 ((b.coord 0 x : 𝓞 K) + u • b 1) = u := by
        rw [map_add, ha, map_smul, map_smul]; simp [Module.Basis.coord_apply]
      rw [hc1]; exact ⟨Nat.gcdA f g * c, by ring⟩
    · rw [Subalgebra.mem_toSubmodule, hmem g]
      have hc2 : b.coord 1 (v • b 1) = v := by rw [map_smul]; simp [Module.Basis.coord_apply]
      rw [hc2]; exact ⟨Nat.gcdB f g * c, by ring⟩

/-- In a quadratic field $K$, the additive $\mathbb{Z}$-submodule sum
$\mathcal{O}_f + \mathcal{O}_g$ already coincides with $\mathcal{O}_{\gcd(f, g)}$. -/
theorem toSubmodule_intAddMulOrder_add (hK : Module.finrank ℚ K = 2)
    (f g : ℕ) [NeZero f] [NeZero g] :
    let _ : NeZero (Nat.gcd f g) := ⟨Nat.gcd_ne_zero_left (NeZero.ne f)⟩
    Subalgebra.toSubmodule (intAddMulOrder K f).toSubalgebra +
        Subalgebra.toSubmodule (intAddMulOrder K g).toSubalgebra =
      Subalgebra.toSubmodule (intAddMulOrder K (Nat.gcd f g)).toSubalgebra := by
  let _ : NeZero (Nat.gcd f g) := ⟨Nat.gcd_ne_zero_left (NeZero.ne f)⟩
  apply le_antisymm
  · exact sup_le ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (Nat.gcd_dvd_left f g))
      ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (Nat.gcd_dvd_right f g))
  · intro x hx
    let z : 𝓞 K := ⟨x, (intAddMulOrder K (Nat.gcd f g)).le_ringOfIntegers hx⟩
    have hmem : z ∈ Subalgebra.toSubmodule (intAddMulOrder K (Nat.gcd f g)).toRingOfIntegers :=
      (intAddMulOrder K (Nat.gcd f g)).mem_toRingOfIntegers.mpr hx
    rw [← toSubmodule_toRingOfIntegers_intAddMulOrder_sup hK f g, Submodule.mem_sup] at hmem
    obtain ⟨u, hu, v, hv, huv⟩ := hmem
    rw [Submodule.add_eq_sup, Submodule.mem_sup]
    exact ⟨(u : K), (intAddMulOrder K f).mem_toRingOfIntegers.mp hu,
      (v : K), (intAddMulOrder K g).mem_toRingOfIntegers.mp hv,
      congrArg (fun t : 𝓞 K ↦ (t : K)) huv⟩

/-- In a quadratic field $K$, the subring join $\mathcal{O}_f \vee \mathcal{O}_g$ generated by
$\mathcal{O}_f \cup \mathcal{O}_g$ equals $\mathcal{O}_{\gcd(f, g)}$. -/
theorem toSubalgebra_intAddMulOrder_sup (hK : Module.finrank ℚ K = 2)
    (f g : ℕ) [NeZero f] [NeZero g] :
    let _ : NeZero (Nat.gcd f g) := ⟨Nat.gcd_ne_zero_left (NeZero.ne f)⟩
    (intAddMulOrder K f).toSubalgebra ⊔ (intAddMulOrder K g).toSubalgebra =
      (intAddMulOrder K (Nat.gcd f g)).toSubalgebra := by
  let _ : NeZero (Nat.gcd f g) := ⟨Nat.gcd_ne_zero_left (NeZero.ne f)⟩
  apply le_antisymm
  · exact sup_le ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (Nat.gcd_dvd_left f g))
      ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (Nat.gcd_dvd_right f g))
  · intro x hx
    have hmem : x ∈ Subalgebra.toSubmodule (intAddMulOrder K f).toSubalgebra +
        Subalgebra.toSubmodule (intAddMulOrder K g).toSubalgebra := by
      rw [toSubmodule_intAddMulOrder_add hK f g]; exact hx
    rw [Submodule.add_eq_sup, Submodule.mem_sup] at hmem
    obtain ⟨u, hu, v, hv, rfl⟩ := hmem
    exact add_mem (Algebra.mem_sup_left hu) (Algebra.mem_sup_right hv)

/-- Binary join $\mathcal{O}_1 \vee \mathcal{O}_2$ of two orders in a quadratic field $K$, given by
$\mathcal{O}_{\gcd([\mathcal{O}_K : \mathcal{O}_1], [\mathcal{O}_K : \mathcal{O}_2])}$. -/
noncomputable def quadraticSup (O₁ O₂ : NumberFieldOrder K) : NumberFieldOrder K :=
  let _ : NeZero (Nat.gcd O₁.index O₂.index) := ⟨Nat.gcd_ne_zero_left O₁.index_ne_zero⟩
  intAddMulOrder K (Nat.gcd O₁.index O₂.index)

/-- Definitional unfolding of `quadraticSup`. -/
theorem quadraticSup_def (O₁ O₂ : NumberFieldOrder K) :
    let _ : NeZero (Nat.gcd O₁.index O₂.index) := ⟨Nat.gcd_ne_zero_left O₁.index_ne_zero⟩
    quadraticSup O₁ O₂ = intAddMulOrder K (Nat.gcd O₁.index O₂.index) := rfl

/-- Binary meet $\mathcal{O}_1 \wedge \mathcal{O}_2$ of two orders in a quadratic field $K$, given
by $\mathcal{O}_{\mathrm{lcm}([\mathcal{O}_K : \mathcal{O}_1], [\mathcal{O}_K : \mathcal{O}_2])}$.
-/
noncomputable def quadraticInf (O₁ O₂ : NumberFieldOrder K) : NumberFieldOrder K :=
  let _ : NeZero (Nat.lcm O₁.index O₂.index) :=
    ⟨Nat.lcm_ne_zero O₁.index_ne_zero O₂.index_ne_zero⟩
  intAddMulOrder K (Nat.lcm O₁.index O₂.index)

/-- Definitional unfolding of `quadraticInf`. -/
theorem quadraticInf_def (O₁ O₂ : NumberFieldOrder K) :
    let _ : NeZero (Nat.lcm O₁.index O₂.index) :=
      ⟨Nat.lcm_ne_zero O₁.index_ne_zero O₂.index_ne_zero⟩
    quadraticInf O₁ O₂ = intAddMulOrder K (Nat.lcm O₁.index O₂.index) := rfl

/-- In a quadratic field $K$, the underlying `ℤ`-subalgebra of `quadraticSup O₁ O₂` is the
subalgebra join of `O₁.toSubalgebra` and `O₂.toSubalgebra`. -/
@[simp]
theorem toSubalgebra_quadraticSup (hK : Module.finrank ℚ K = 2) (O₁ O₂ : NumberFieldOrder K) :
    (quadraticSup O₁ O₂).toSubalgebra = O₁.toSubalgebra ⊔ O₂.toSubalgebra := by
  conv_rhs => rw [eq_intAddMulOrder_index hK O₁, eq_intAddMulOrder_index hK O₂]
  exact (toSubalgebra_intAddMulOrder_sup hK O₁.index O₂.index).symm

/-- In a quadratic field $K$, the $\mathbb{Z}$-submodule of `quadraticSup O₁ O₂` coincides with the
additive sum of $O_1$ and $O_2$. -/
theorem toSubmodule_quadraticSup (hK : Module.finrank ℚ K = 2) (O₁ O₂ : NumberFieldOrder K) :
    Subalgebra.toSubmodule (quadraticSup O₁ O₂).toSubalgebra =
      Subalgebra.toSubmodule O₁.toSubalgebra + Subalgebra.toSubmodule O₂.toSubalgebra := by
  conv_rhs => rw [eq_intAddMulOrder_index hK O₁, eq_intAddMulOrder_index hK O₂]
  exact (toSubmodule_intAddMulOrder_add hK O₁.index O₂.index).symm

/-- In a quadratic field $K$, the underlying `ℤ`-subalgebra of `quadraticInf O₁ O₂` is the
subalgebra intersection of `O₁.toSubalgebra` and `O₂.toSubalgebra`. -/
@[simp]
theorem toSubalgebra_quadraticInf (hK : Module.finrank ℚ K = 2) (O₁ O₂ : NumberFieldOrder K) :
    (quadraticInf O₁ O₂).toSubalgebra = O₁.toSubalgebra ⊓ O₂.toSubalgebra := by
  conv_rhs => rw [eq_intAddMulOrder_index hK O₁, eq_intAddMulOrder_index hK O₂]
  exact (toSubalgebra_intAddMulOrder_inf hK O₁.index O₂.index).symm

/-- `quadraticSup O₁ O₂` is the least upper bound of `{O₁, O₂}` in `NumberFieldOrder K`. -/
theorem isLUB_quadraticSup (hK : Module.finrank ℚ K = 2) (O₁ O₂ : NumberFieldOrder K) :
    IsLUB {O₁, O₂} (quadraticSup O₁ O₂) := by
  refine ⟨?_, fun O hO ↦ ?_⟩
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_iff_toSubalgebra_le, toSubalgebra_quadraticSup hK]
    exact ⟨le_sup_left, le_sup_right⟩
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_iff_toSubalgebra_le] at hO ⊢
    rw [toSubalgebra_quadraticSup hK]; exact sup_le hO.1 hO.2

/-- `quadraticInf O₁ O₂` is the greatest lower bound of `{O₁, O₂}` in `NumberFieldOrder K`. -/
theorem isGLB_quadraticInf (hK : Module.finrank ℚ K = 2) (O₁ O₂ : NumberFieldOrder K) :
    IsGLB {O₁, O₂} (quadraticInf O₁ O₂) := by
  refine ⟨?_, fun O hO ↦ ?_⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_iff_toSubalgebra_le, toSubalgebra_quadraticInf hK]
    exact ⟨inf_le_left, inf_le_right⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_iff_toSubalgebra_le] at hO ⊢
    rw [toSubalgebra_quadraticInf hK]; exact le_inf hO.1 hO.2

/-- `quadraticOrderIsoDualPNat` sends `quadraticSup` to the join in `(Divisibility ℕ+)ᵒᵈ`. -/
@[simp]
theorem quadraticOrderIsoDualPNat_quadraticSup (hK : Module.finrank ℚ K = 2)
    (O₁ O₂ : NumberFieldOrder K) :
    quadraticOrderIsoDualPNat hK (quadraticSup O₁ O₂) =
      quadraticOrderIsoDualPNat hK O₁ ⊔ quadraticOrderIsoDualPNat hK O₂ := by
  apply OrderDual.ofDual.injective; apply Divisibility.ext; apply PNat.eq
  have : NeZero (Nat.gcd O₁.index O₂.index) := ⟨Nat.gcd_ne_zero_left O₁.index_ne_zero⟩
  change (intAddMulOrder K (Nat.gcd O₁.index O₂.index)).index = Nat.gcd O₁.index O₂.index
  rw [index_intAddMulOrder, hK]; simp

/-- `quadraticOrderIsoDualPNat` sends `quadraticInf` to the meet in `(Divisibility ℕ+)ᵒᵈ`. -/
@[simp]
theorem quadraticOrderIsoDualPNat_quadraticInf (hK : Module.finrank ℚ K = 2)
    (O₁ O₂ : NumberFieldOrder K) :
    quadraticOrderIsoDualPNat hK (quadraticInf O₁ O₂) =
      quadraticOrderIsoDualPNat hK O₁ ⊓ quadraticOrderIsoDualPNat hK O₂ := by
  apply OrderDual.ofDual.injective; apply Divisibility.ext; apply PNat.eq
  have : NeZero (Nat.lcm O₁.index O₂.index) :=
    ⟨Nat.lcm_ne_zero O₁.index_ne_zero O₂.index_ne_zero⟩
  change (intAddMulOrder K (Nat.lcm O₁.index O₂.index)).index = Nat.lcm O₁.index O₂.index
  rw [index_intAddMulOrder, hK]; simp

/-- Distributive lattice structure on orders in a quadratic field $K$ when
`[Fact (Module.finrank ℚ K = 2)]` is in scope, with join `quadraticSup` and meet `quadraticInf`.
-/
noncomputable instance instDistribLattice [hK : Fact (Module.finrank ℚ K = 2)] :
    DistribLattice (NumberFieldOrder K) where
  sup := quadraticSup
  le_sup_left O₁ O₂ := by
    rw [le_iff_toSubalgebra_le, toSubalgebra_quadraticSup hK.out]; exact le_sup_left
  le_sup_right O₁ O₂ := by
    rw [le_iff_toSubalgebra_le, toSubalgebra_quadraticSup hK.out]; exact le_sup_right
  sup_le _ _ _ h₁ h₂ := by
    rw [le_iff_toSubalgebra_le, toSubalgebra_quadraticSup hK.out]; exact sup_le h₁ h₂
  inf := quadraticInf
  inf_le_left O₁ O₂ := by
    rw [le_iff_toSubalgebra_le, toSubalgebra_quadraticInf hK.out]; exact inf_le_left
  inf_le_right O₁ O₂ := by
    rw [le_iff_toSubalgebra_le, toSubalgebra_quadraticInf hK.out]; exact inf_le_right
  le_inf _ _ _ h₁ h₂ := by
    rw [le_iff_toSubalgebra_le, toSubalgebra_quadraticInf hK.out]; exact le_inf h₁ h₂
  le_sup_inf O₁ O₂ O₃ := by
    rw [← (quadraticOrderIsoDualPNat hK.out).le_iff_le]
    change quadraticOrderIsoDualPNat hK.out
        (quadraticInf (quadraticSup O₁ O₂) (quadraticSup O₁ O₃)) ≤
      quadraticOrderIsoDualPNat hK.out (quadraticSup O₁ (quadraticInf O₂ O₃))
    simp only [quadraticOrderIsoDualPNat_quadraticInf, quadraticOrderIsoDualPNat_quadraticSup]
    exact le_sup_inf

/-- Order isomorphism between the overorders $\{\mathcal{O}' \mid \mathcal{O} \subseteq
\mathcal{O}'\}$ of an order $\mathcal{O}$ in a quadratic field $K$ and the dual divisibility poset
of positive divisors of $f = [\mathcal{O}_K : \mathcal{O}]$. -/
noncomputable def overorderOrderIsoDivisors (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) :
    {O' : NumberFieldOrder K // O ≤ O'} ≃o
      (Divisibility {d // d ∈ O.index.divisors})ᵒᵈ :=
  Equiv.toOrderIso
    { toFun O' := OrderDual.toDual (Divisibility.toDiv
        ⟨O'.val.index, Nat.mem_divisors.mpr ⟨index_dvd_index_of_le O'.property, O.index_ne_zero⟩⟩)
      invFun d :=
        have : NeZero (OrderDual.ofDual d).val.val :=
          ⟨(Nat.pos_of_mem_divisors (OrderDual.ofDual d).val.property).ne'⟩
        ⟨intAddMulOrder K (OrderDual.ofDual d).val.val, by
          rw [le_iff_toSubalgebra_le]
          conv_lhs => rw [eq_intAddMulOrder_index hK O]
          exact (intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr
            (Nat.dvd_of_mem_divisors (OrderDual.ofDual d).val.property)⟩
      left_inv O' := Subtype.ext (eq_intAddMulOrder_index hK O'.val).symm
      right_inv d := by
        apply OrderDual.ofDual.injective; apply Divisibility.ext; apply Subtype.ext
        have : NeZero (OrderDual.ofDual d).val.val :=
          ⟨(Nat.pos_of_mem_divisors (OrderDual.ofDual d).val.property).ne'⟩
        change (intAddMulOrder K (OrderDual.ofDual d).val.val).index = (OrderDual.ofDual d).val.val
        rw [index_intAddMulOrder, hK]; simp }
    (fun _ _ h ↦ index_dvd_index_of_le h)
    (fun d₁ d₂ h ↦ by
      have : NeZero (OrderDual.ofDual d₁).val.val :=
        ⟨(Nat.pos_of_mem_divisors (OrderDual.ofDual d₁).val.property).ne'⟩
      have : NeZero (OrderDual.ofDual d₂).val.val :=
        ⟨(Nat.pos_of_mem_divisors (OrderDual.ofDual d₂).val.property).ne'⟩
      exact (intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr h)

/-- Evaluating `overorderOrderIsoDivisors` at an overorder $\mathcal{O}' \supseteq \mathcal{O}$
yields its index $[\mathcal{O}_K : \mathcal{O}']$. -/
@[simp]
theorem val_ofDual_overorderOrderIsoDivisors_apply (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (O' : {O' : NumberFieldOrder K // O ≤ O'}) :
    ((OrderDual.ofDual (overorderOrderIsoDivisors hK O O')).val : ℕ) = O'.val.index := rfl

/-- The inverse of `overorderOrderIsoDivisors` sends a divisor
$d \mid [\mathcal{O}_K : \mathcal{O}]$ to the order $\mathcal{O}_d = \mathbb{Z} + d \mathcal{O}_K$.
-/
@[simp]
theorem coe_overorderOrderIsoDivisors_symm_apply (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (d : (Divisibility {d // d ∈ O.index.divisors})ᵒᵈ) :
    ((overorderOrderIsoDivisors hK O).symm d : NumberFieldOrder K) =
      intAddMulOrder K (OrderDual.ofDual d).val.val := rfl

/-- In a quadratic field $K$, every order $\mathcal{O}$ has only finitely many overorders. -/
theorem finite_overorders (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) :
    Finite {O' : NumberFieldOrder K // O ≤ O'} :=
  Finite.of_equiv _ (overorderOrderIsoDivisors hK O).symm.toEquiv

/-- In a quadratic field $K$, the number of overorders of $\mathcal{O}$ equals $\tau(f)$, the
number of positive divisors of $f = [\mathcal{O}_K : \mathcal{O}]$. -/
theorem card_overorders_eq_card_divisors (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) :
    Nat.card {O' : NumberFieldOrder K // O ≤ O'} = O.index.divisors.card := by
  rw [Nat.card_congr (overorderOrderIsoDivisors hK O).toEquiv,
    Nat.card_congr OrderDual.ofDual, Nat.card_congr Divisibility.toDiv.symm,
    Nat.card_eq_fintype_card, Fintype.card_coe]

end QuadraticLattice

end TauCeti.GlobalNumberFields.NumberFieldOrder

namespace TauCeti.QuadraticOrder

/-- Concrete strict-inclusion and overorder-cardinality witness in $K = \mathbb{Q}(\sqrt{-12})$:
the canonical order $\mathbb{Z}[(-12 + \sqrt{-12}) / 2] = \mathcal{O}_2$ is strictly contained in
$\mathcal{O}_K$ and has $\tau(2) = 2$ overorders, whereas $\mathcal{O}_6 \subset \mathcal{O}_2$
has $\tau(6) = 4$ overorders. -/
theorem strict_lt_and_overorders_neg_twelve :
    let _ : Fact (¬ IsSquare (-12 : ℤ)) := TauCeti.instFactNotIsSquareNegNatCast 12
    numberFieldOrder (-12) (Or.inl rfl) <
      GlobalNumberFields.maximalNumberFieldOrder (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) 0) ∧
    Nat.card {O' : GlobalNumberFields.NumberFieldOrder (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) 0) //
      numberFieldOrder (-12) (Or.inl rfl) ≤ O'} = 2 ∧
    Nat.card {O' : GlobalNumberFields.NumberFieldOrder (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) 0) //
      GlobalNumberFields.intAddMulOrder (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) 0) 6 ≤ O'} = 4 := by
  let _ : Fact (¬ IsSquare (-12 : ℤ)) := TauCeti.instFactNotIsSquareNegNatCast 12
  have hfin : Module.finrank ℚ (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  have hidx : (numberFieldOrder (-12) (Or.inl rfl)).index = 2 := by
    have hdiscr : ((numberFieldOrder (-12) (Or.inl rfl)).index : ℤ) ^ 2 *
        _root_.NumberField.discr (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) 0) = -12 :=
      ((numberFieldOrder_discr (-12) (Or.inl rfl)).symm.trans
        (numberFieldOrder (-12) (Or.inl rfl)).discr_eq_index_sq_mul).symm
    have hfund :
        (_root_.NumberField.discr (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) 0)).IsFundamentalDiscr :=
      _root_.NumberField.QuadraticField.isFundamentalDiscr_discr
        (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) 0)
    have hnot12 : ¬ (-12 : ℤ).IsFundamentalDiscr := by
      have h4 : (-12 : ℤ) = 4 * (-3) := rfl
      rw [h4, Int.isFundamentalDiscr_four_mul]
      rintro ⟨-, hmod⟩
      omega
    have hlt4 : (numberFieldOrder (-12) (Or.inl rfl)).index < 4 := by
      by_contra hge
      have h4 : (4 : ℤ) ≤ (numberFieldOrder (-12) (Or.inl rfl)).index := by omega
      rcases lt_or_gt_of_ne hfund.ne_zero with hneg | hpos <;> nlinarith
    interval_cases h : (numberFieldOrder (-12) (Or.inl rfl)).index <;>
      simp_all; omega
  have hne : numberFieldOrder (-12) (Or.inl rfl) ≠
      GlobalNumberFields.maximalNumberFieldOrder (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) 0) := by
    intro heq
    have := (GlobalNumberFields.NumberFieldOrder.index_eq_one_iff _).mpr heq
    omega
  refine ⟨lt_of_le_of_ne (le_top : numberFieldOrder (-12) (Or.inl rfl) ≤ ⊤) hne, ?_, ?_⟩
  · rw [GlobalNumberFields.NumberFieldOrder.card_overorders_eq_card_divisors hfin, hidx]
    decide
  · rw [GlobalNumberFields.NumberFieldOrder.card_overorders_eq_card_divisors hfin,
      GlobalNumberFields.NumberFieldOrder.index_intAddMulOrder, hfin]
    decide

end TauCeti.QuadraticOrder
