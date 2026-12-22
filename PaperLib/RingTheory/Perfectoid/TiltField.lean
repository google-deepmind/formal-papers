module

public import PaperLib.RingTheory.HahnSeries.PClosed
public import PaperLib.RingTheory.Henselian.Valuation
public import Mathlib.RingTheory.Perfection
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Basic
public import TauCeti.RingTheory.Perfectoid.UniformTilt.CharP
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Gauge
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Plus
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Quotient
import PaperLib.RingTheory.HahnSeries.ValuationSubring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Huber.Henselian.Basic
import TauCeti.RingTheory.Huber.Henselian.IsHenselian

/-!
# Perfectoid Fields and Tilting Correspondences

This module develops the valuation-theoretic structure of nonarchimedean normed fields and
perfectoid fields, equips the tilt of a perfectoid field with its canonical complete
nonarchimedean normed field structure, and establishes the tilting correspondences for value
groups, residue fields, and quotients by pseudouniformizers.

All results are proved under standard Lean axioms.

## Main Definitions

* `PerfectoidField.valuationSubring`: the valuation subring `{x : K | ‖x‖ ≤ 1}` of an ultrametric
  nontrivially normed field `K`.
* `PerfectoidField.valuationSubringEquivPowerBounded`: the ring isomorphism between
  `valuationSubring K` and `TauCeti.Huber.powerBoundedSubring K`.
* `PerfectoidField.Tilt`: a wrapper structure around `TauCeti.Perfectoid.uniformTilt p K` carrying
  the canonical `NontriviallyNormedField`, `IsUltrametricDist`, `CompleteSpace`, `CharP`,
  `PerfectField`, and `TauCeti.Perfectoid.IsPerfectoidField` instances.
* `PerfectoidField.Tilt.sharp`: the multiplicative sharp map `Tilt p K →*₀ K`.
* `PerfectoidField.Tilt.ringEquivOfCharP`: the ring isomorphism `Tilt p K ≃+* K` in
  characteristic `p`.
* `PerfectoidField.Tilt.valueGroupOrderIso`: the order-preserving isomorphism of value groups
  `(valuationSubring (Tilt p K)).ValueGroupˣ ≃*o (valuationSubring K).ValueGroupˣ`.
* `PerfectoidField.Tilt.residueFieldEquiv`: the ring isomorphism of residue fields
  between `valuationSubring (Tilt p K)` and `valuationSubring K`.

## Main Theorems

* `PerfectoidField.henselianLocalRing_valuationSubring`: the valuation subring of a complete
  ultrametric nontrivially normed field is Henselian.
* `PerfectoidField.rankOne_valuationSubring`: the canonical valuation of `valuationSubring K`
  has rank one.
* `PerfectoidField.charP_residueField`, `PerfectoidField.perfectField_residueField`,
  `PerfectoidField.exists_one_lt_valueGroup_lt`, `PerfectoidField.surjective_frobenius_modP`:
  residue-field and value-group properties of perfectoid fields.
* `PerfectoidField.Tilt.exists_pseudouniformizer_quotientEquiv`,
  `PerfectoidField.Tilt.exists_pseudouniformizer_sharp_quotientEquiv`,
  `PerfectoidField.Tilt.exists_quotientEquiv_modP`: quotient ring isomorphisms comparing
  `valuationSubring K` and `valuationSubring (Tilt p K)`.

## References

* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Topology TauCeti.Huber TauCeti.Perfectoid

namespace PerfectoidField

universe u

/-- The valuation subring `{x : K | ‖x‖ ≤ 1}` of an ultrametric nontrivially normed field `K`,
defined via `NormedField.valuation`. -/
noncomputable def valuationSubring (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] : ValuationSubring K :=
  (NormedField.valuation (K := K)).valuationSubring

theorem valuationSubring_def (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] :
    valuationSubring K = (NormedField.valuation (K := K)).valuationSubring := by rfl

section ValuationSubring

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

@[simp]
theorem mem_valuationSubring_iff {x : K} : x ∈ valuationSubring K ↔ ‖x‖ ≤ 1 := by
  rw [valuationSubring_def, Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
  exact NNReal.coe_le_coe.symm

/-- The canonical valuation on `valuationSubring K` is equivalent to `NormedField.valuation`. -/
private theorem isEquiv_normedField_valuation :
    (NormedField.valuation (K := K)).IsEquiv (valuationSubring K).valuation := by
  rw [valuationSubring_def]
  exact Valuation.isEquiv_valuation_valuationSubring (NormedField.valuation (K := K))

theorem valuation_le_valuation_iff {x y : K} :
    (valuationSubring K).valuation x ≤ (valuationSubring K).valuation y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← isEquiv_normedField_valuation x y, NormedField.valuation_apply,
    NormedField.valuation_apply]
  exact NNReal.coe_le_coe.symm

theorem valuation_lt_valuation_iff {x y : K} :
    (valuationSubring K).valuation x < (valuationSubring K).valuation y ↔ ‖x‖ < ‖y‖ := by
  simp only [lt_iff_le_not_ge, valuation_le_valuation_iff]

theorem valuation_eq_valuation_iff {x y : K} :
    (valuationSubring K).valuation x = (valuationSubring K).valuation y ↔ ‖x‖ = ‖y‖ := by
  simp only [le_antisymm_iff, valuation_le_valuation_iff]

theorem isUnit_valuationSubring_iff {x : valuationSubring K} : IsUnit x ↔ ‖(x : K)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖((u : valuationSubring K) : K)‖ ≤ 1 := mem_valuationSubring_iff.mp u.val.property
    have h2 : ‖(((u⁻¹ : (valuationSubring K)ˣ) : valuationSubring K) : K)‖ ≤ 1 :=
      mem_valuationSubring_iff.mp u⁻¹.val.property
    have hmul : ‖((u : valuationSubring K) : K)‖ *
        ‖(((u⁻¹ : (valuationSubring K)ˣ) : valuationSubring K) : K)‖ = 1 := by
      rw [← norm_mul]
      have : ((u : valuationSubring K) : K) *
          (((u⁻¹ : (valuationSubring K)ˣ) : valuationSubring K) : K) = 1 := by
        exact_mod_cast congrArg Subtype.val u.mul_inv
      rw [this, norm_one]
    nlinarith [norm_nonneg ((u : valuationSubring K) : K),
      norm_nonneg (((u⁻¹ : (valuationSubring K)ˣ) : valuationSubring K) : K)]
  · intro hx
    have hx0 : (x : K) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx
      norm_num at hx
    have hinv : (x : K)⁻¹ ∈ valuationSubring K := by
      rw [mem_valuationSubring_iff, norm_inv, hx, inv_one]
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hinv⟩, ?_⟩
    apply Subtype.ext
    simpa using mul_inv_cancel₀ hx0

theorem mem_maximalIdeal_valuationSubring_iff {x : valuationSubring K} :
    x ∈ IsLocalRing.maximalIdeal (valuationSubring K) ↔ ‖(x : K)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_valuationSubring_iff]
  have hx : ‖(x : K)‖ ≤ 1 := mem_valuationSubring_iff.mp x.property
  exact ⟨fun h ↦ lt_of_le_of_ne hx h, fun h ↦ ne_of_lt h⟩

end ValuationSubring

/-- The canonical ring isomorphism between `valuationSubring K` and the power-bounded subring
`TauCeti.Huber.powerBoundedSubring K`. -/
noncomputable def valuationSubringEquivPowerBounded (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] : valuationSubring K ≃+* TauCeti.Huber.powerBoundedSubring K where
  toFun x := ⟨x.val, mem_powerBoundedSubring.mpr
    (isPowerBounded_iff_norm_le_one.mpr (mem_valuationSubring_iff.mp x.property))⟩
  invFun x := ⟨x.val, mem_valuationSubring_iff.mpr
    (isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp x.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem valuationSubringEquivPowerBounded_def (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (x : valuationSubring K) :
    (valuationSubringEquivPowerBounded K x : K) = (x : K) := by rfl

section ValuationSubringCoe

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

@[simp]
theorem coe_valuationSubringEquivPowerBounded (x : valuationSubring K) :
    (valuationSubringEquivPowerBounded K x : K) = (x : K) := by rfl

@[simp]
theorem coe_valuationSubringEquivPowerBounded_symm (x : TauCeti.Huber.powerBoundedSubring K) :
    ((valuationSubringEquivPowerBounded K).symm x : K) = (x : K) := by rfl

end ValuationSubringCoe

/-- The valuation subring of a complete ultrametric nontrivially normed field is a Henselian local
ring. -/
theorem henselianLocalRing_valuationSubring (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] : HenselianLocalRing (valuationSubring K) := by
  have : HenselianRing (powerBoundedSubring K)
      (IsLocalRing.maximalIdeal (powerBoundedSubring K)) := by
    rw [maximalIdeal_powerBoundedSubring]
    exact IsHenselian.henselianRing
  have : HenselianLocalRing (powerBoundedSubring K) :=
    TauCeti.HenselianRing.henselianLocalRing (powerBoundedSubring K)
  exact (valuationSubringEquivPowerBounded K).symm.henselianLocalRing

/-- The canonical valuation on `valuationSubring K` has rank one. -/
theorem rankOne_valuationSubring (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] :
    Nonempty (Valuation.RankOne (valuationSubring K).valuation) := by
  have heq := isEquiv_normedField_valuation (K := K)
  let iso := heq.symm.orderMonoidIso₀
  let r1 : Valuation.RankOne (NormedField.valuation (K := K)) := inferInstance
  have hnt : (valuationSubring K).valuation.IsNontrivial := by
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
    refine ⟨⟨c, ?_, ?_⟩⟩
    · intro h0
      have hc0 : c = 0 := by simpa using h0
      subst hc0
      rw [norm_zero] at hc
      linarith
    · intro h1
      have : ‖c‖ = 1 := by
        rw [← norm_one (α := K), ← valuation_eq_valuation_iff, map_one]
        exact h1
      linarith
  let isoFun : ((valuationSubring K).valuation).ValueGroup₀ →*₀
      (NormedField.valuation (K := K)).ValueGroup₀ :=
    { toFun := iso
      map_zero' := by
        apply le_antisymm _ zero_le
        simpa only [iso.apply_symm_apply] using OrderHomClass.mono iso (zero_le : 0 ≤ iso.symm 0)
      map_one' := map_one iso
      map_mul' := map_mul iso }
  refine ⟨{ hom' := (Valuation.RankOne.hom (NormedField.valuation (K := K))).comp isoFun
            strictMono' := r1.strictMono'.comp iso.strictMono
            exists_val_nontrivial := hnt.exists_val_nontrivial }⟩

section Perfectoid

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [TauCeti.Perfectoid.IsPerfectoidField p K]

/-- The residue field of a perfectoid field of residue characteristic `p` has characteristic `p`. -/
theorem charP_residueField : CharP (IsLocalRing.ResidueField (valuationSubring K)) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
  have hp_lt : ‖(p : K)‖ < 1 := IsPerfectoidField.norm_natCast_lt_one p K
  have hp_mem : (p : valuationSubring K) ∈ IsLocalRing.maximalIdeal (valuationSubring K) := by
    rw [mem_maximalIdeal_valuationSubring_iff]
    simpa using hp_lt
  simpa using (IsLocalRing.residue_eq_zero_iff (R := valuationSubring K)
    (x := (p : valuationSubring K))).mpr hp_mem

/-- The `p`-th power map on `valuationSubring K ⧸ (p)` is surjective for a perfectoid field `K`. -/
theorem surjective_frobenius_modP :
    Function.Surjective fun x : ModP (valuationSubring K) p ↦ x ^ p := by
  have hsurj : Function.Surjective fun x : ModP (powerBoundedSubring K) p ↦ x ^ p :=
    (isPerfectoidField_iff.mp ‹_›).2.2
  let e := valuationSubringEquivPowerBounded K
  have hespan : Ideal.span {(p : powerBoundedSubring K)} =
      (Ideal.span {(p : valuationSubring K)}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let qe : ModP (valuationSubring K) p ≃+* ModP (powerBoundedSubring K) p :=
    Ideal.quotientEquiv _ _ e hespan
  intro y
  obtain ⟨x, hx⟩ := hsurj (qe y)
  refine ⟨qe.symm x, ?_⟩
  apply qe.injective
  rw [map_pow, RingEquiv.apply_symm_apply]
  exact hx

end Perfectoid

/-- The residue field of a perfectoid field is perfect. -/
theorem perfectField_residueField (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [TauCeti.Perfectoid.IsPerfectoidField p K] :
    PerfectField (IsLocalRing.ResidueField (valuationSubring K)) := by
  have : CharP (IsLocalRing.ResidueField (valuationSubring K)) p := charP_residueField p K
  have : PerfectRing (IsLocalRing.ResidueField (valuationSubring K)) p := by
    refine PerfectRing.ofSurjective _ p fun y ↦ ?_
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨bbar, hbbar⟩ := surjective_frobenius_modP p K
      (Ideal.Quotient.mk (Ideal.span {(p : valuationSubring K)}) a)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bbar
    refine ⟨IsLocalRing.residue (valuationSubring K) b, ?_⟩
    rw [frobenius_def, ← map_pow]
    have hmem : b ^ p - a ∈ Ideal.span {(p : valuationSubring K)} := by
      rw [← Ideal.Quotient.eq]
      simpa using hbbar
    have hp_mem : (p : valuationSubring K) ∈ IsLocalRing.maximalIdeal (valuationSubring K) := by
      rw [mem_maximalIdeal_valuationSubring_iff]
      simpa using IsPerfectoidField.norm_natCast_lt_one p K
    have hle : Ideal.span {(p : valuationSubring K)} ≤
        IsLocalRing.maximalIdeal (valuationSubring K) :=
      (Ideal.span_singleton_le_iff_mem _).mpr hp_mem
    have hzero : IsLocalRing.residue (valuationSubring K) (b ^ p - a) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (b ^ p - a)).mpr (hle hmem)
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  exact PerfectRing.toPerfectField (IsLocalRing.ResidueField (valuationSubring K)) p

/-- The value group of a perfectoid field is not discrete: between `1` and any `γ > 1` there is
a strictly intermediate element of the value group. -/
theorem exists_one_lt_valueGroup_lt (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [TauCeti.Perfectoid.IsPerfectoidField p K] {γ : (valuationSubring K).ValueGroupˣ}
    (hγ : 1 < γ) :
    ∃ δ : (valuationSubring K).ValueGroupˣ, 1 < δ ∧ δ < γ := by
  obtain ⟨x, hx⟩ := ValuationSubring.valuation_surjective (valuationSubring K) (γ : _)
  have hx1 : 1 < ‖x‖ := by
    rw [← norm_one (α := K), ← valuation_lt_valuation_iff, map_one, hx]
    exact_mod_cast hγ
  obtain ⟨y, hy1, hyx⟩ := IsPerfectoidField.exists_one_lt_norm_lt (p := p) (K := K) hx1
  have hy0 : (valuationSubring K).valuation y ≠ 0 := by
    intro h0
    have : y = 0 := by simpa using h0
    subst this
    rw [norm_zero] at hy1
    linarith
  refine ⟨Units.mk0 ((valuationSubring K).valuation y) hy0, ?_, ?_⟩
  · change (1 : (valuationSubring K).ValueGroup) < (valuationSubring K).valuation y
    rw [← map_one (valuationSubring K).valuation, valuation_lt_valuation_iff, norm_one]
    exact hy1
  · change (valuationSubring K).valuation y < (γ : (valuationSubring K).ValueGroup)
    rw [← hx, valuation_lt_valuation_iff]
    exact hyx

section TiltField

/-- The tilt `K♭` of a perfectoid field `K`, wrapped as a dedicated structure over
`TauCeti.Perfectoid.uniformTilt p K` so that all field, normed-field, ultrametric, completeness,
and perfectoid-field instances attach directly to `PerfectoidField.Tilt`. -/
@[ext]
structure Tilt (p : ℕ) (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Fact p.Prime] [TauCeti.Perfectoid.IsPerfectoidField p K] where
  /-- The underlying element of `TauCeti.Perfectoid.uniformTilt p K`. -/
  val : TauCeti.Perfectoid.uniformTilt p K

namespace Tilt

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [TauCeti.Perfectoid.IsPerfectoidField p K]

/-- Commutative ring structure on `Tilt p K` inherited from `TauCeti.Perfectoid.uniformTilt p K`. -/
@[instance_reducible]
noncomputable def tiltCommRing : CommRing (Tilt p K) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  mul x y := ⟨x.val * y.val⟩
  one := ⟨1⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨(n : uniformTilt p K)⟩
  intCast n := ⟨(n : uniformTilt p K)⟩
  add_assoc a b c := Tilt.ext (add_assoc a.val b.val c.val)
  zero_add a := Tilt.ext (zero_add a.val)
  add_zero a := Tilt.ext (add_zero a.val)
  nsmul_zero a := Tilt.ext (zero_nsmul a.val)
  nsmul_succ n a := Tilt.ext (succ_nsmul a.val n)
  zsmul_zero' a := Tilt.ext (zero_zsmul a.val)
  zsmul_succ' n a := Tilt.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := Tilt.ext (SubNegMonoid.zsmul_neg' n a.val)
  sub_eq_add_neg a b := Tilt.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := Tilt.ext (neg_add_cancel a.val)
  add_comm a b := Tilt.ext (add_comm a.val b.val)
  left_distrib a b c := Tilt.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := Tilt.ext (right_distrib a.val b.val c.val)
  zero_mul a := Tilt.ext (zero_mul a.val)
  mul_zero a := Tilt.ext (mul_zero a.val)
  mul_assoc a b c := Tilt.ext (mul_assoc a.val b.val c.val)
  one_mul a := Tilt.ext (one_mul a.val)
  mul_one a := Tilt.ext (mul_one a.val)
  npow_zero a := Tilt.ext (pow_zero a.val)
  npow_succ n a := Tilt.ext (pow_succ a.val n)
  natCast_zero := Tilt.ext Nat.cast_zero
  natCast_succ n := Tilt.ext (Nat.cast_succ n)
  intCast_ofNat n := Tilt.ext (Int.cast_natCast n)
  intCast_negSucc n := Tilt.ext (Int.cast_negSucc n)
  mul_comm a b := Tilt.ext (mul_comm a.val b.val)

/-- Field structure on `Tilt p K` inherited from `TauCeti.Perfectoid.uniformTilt p K`. -/
@[instance_reducible]
noncomputable def tiltField : Field (Tilt p K) :=
  let _ : CommRing (Tilt p K) := tiltCommRing
  let _ : DecidableEq (Tilt p K) := Classical.decEq _
  have hunit : ∀ x : Tilt p K, x ≠ 0 → IsUnit x.val := fun x hx ↦ by
    rw [uniformTilt.isUnit_iff_coeff_zero, isUnit_iff_ne_zero]
    intro h0
    exact hx (Tilt.ext (uniformTilt.coeff_zero_eq_zero_iff.mp h0))
  let invFun : Tilt p K → Tilt p K := fun x ↦
    if hx : x = 0 then 0 else ⟨((hunit x hx).unit⁻¹).val⟩
  { tiltCommRing with
    inv := invFun
    exists_pair_ne := by
      refine ⟨0, 1, fun h ↦ ?_⟩
      exact zero_ne_one (congrArg Tilt.val h)
    mul_inv_cancel := fun x hx ↦ by
      apply Tilt.ext
      change x.val * (invFun x).val = 1
      simp only [invFun, hx, ↓reduceDIte]
      exact (hunit x hx).mul_val_inv
    inv_zero := by
      simp [invFun]
    nnqsmul := _
    qsmul := _ }

private theorem norm_add_sharp_le_max (x y : uniformTilt p K) :
    ‖uniformTilt.coeff p K 0 (x + y)‖ ≤
      max ‖uniformTilt.coeff p K 0 x‖ ‖uniformTilt.coeff p K 0 y‖ := by
  have htend := (uniformTilt.coeff_add x y 0).norm
  refine le_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
  rw [norm_pow]
  have hmax : ‖uniformTilt.coeff p K (0 + m) x + uniformTilt.coeff p K (0 + m) y‖ ≤
      max ‖uniformTilt.coeff p K (0 + m) x‖ ‖uniformTilt.coeff p K (0 + m) y‖ :=
    IsUltrametricDist.norm_add_le_max _ _
  calc
    ‖uniformTilt.coeff p K (0 + m) x + uniformTilt.coeff p K (0 + m) y‖ ^ p ^ m
        ≤ (max ‖uniformTilt.coeff p K (0 + m) x‖ ‖uniformTilt.coeff p K (0 + m) y‖) ^ p ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) hmax _
    _ = max (‖uniformTilt.coeff p K (0 + m) x‖ ^ p ^ m)
            (‖uniformTilt.coeff p K (0 + m) y‖ ^ p ^ m) := by
          rcases le_total ‖uniformTilt.coeff p K (0 + m) x‖ ‖uniformTilt.coeff p K (0 + m) y‖
            with h | h
          · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h _)]
          · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h _)]
    _ = max ‖uniformTilt.coeff p K 0 x‖ ‖uniformTilt.coeff p K 0 y‖ := by
          rw [← norm_pow, ← norm_pow, uniformTilt.coeff_pow_p_pow, uniformTilt.coeff_pow_p_pow]

/-- The canonical absolute value `x ↦ ‖x♯‖` on `Tilt p K`. -/
noncomputable def tiltAbsoluteValue :
    let _ : Field (Tilt p K) := tiltField
    AbsoluteValue (Tilt p K) ℝ :=
  let _ : Field (Tilt p K) := tiltField
  { toFun := fun x ↦ ‖uniformTilt.coeff p K 0 x.val‖
    map_mul' := fun x y ↦ by
      change ‖uniformTilt.coeff p K 0 (x.val * y.val)‖ =
        ‖uniformTilt.coeff p K 0 x.val‖ * ‖uniformTilt.coeff p K 0 y.val‖
      rw [map_mul, norm_mul]
    nonneg' := fun x ↦ norm_nonneg _
    eq_zero' := fun x ↦ by
      rw [norm_eq_zero, uniformTilt.coeff_zero_eq_zero_iff]
      exact ⟨fun h ↦ Tilt.ext h, fun h ↦ congrArg Tilt.val h⟩
    add_le' := fun x y ↦
      (norm_add_sharp_le_max x.val y.val).trans
        (max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))) }

/-- The canonical normed-field structure on `Tilt p K`, with norm `‖x‖ = ‖x.sharp‖`. -/
noncomputable instance instNormedField : NormedField (Tilt p K) :=
  let _ : Field (Tilt p K) := tiltField
  tiltAbsoluteValue.toNormedField

/-- The multiplicative sharp map `x ↦ x♯ = x⁽⁰⁾` from `Tilt p K` to `K`. -/
noncomputable def sharp : Tilt p K →*₀ K where
  toFun x := uniformTilt.coeff p K 0 x.val
  map_zero' := uniformTilt.coeff_zero 0
  map_one' := map_one _
  map_mul' _ _ := map_mul _ _ _

theorem sharp_def (x : Tilt p K) : sharp x = uniformTilt.coeff p K 0 x.val := by rfl

@[simp]
theorem sharp_apply (x : Tilt p K) : sharp x = uniformTilt.coeff p K 0 x.val := by rfl

@[simp]
theorem norm_eq_norm_sharp (x : Tilt p K) : ‖x‖ = ‖sharp x‖ := by rfl

@[simp]
theorem val_zero : (0 : Tilt p K).val = 0 := by rfl

@[simp]
theorem val_one : (1 : Tilt p K).val = 1 := by rfl

@[simp]
theorem val_add (x y : Tilt p K) : (x + y).val = x.val + y.val := by rfl

@[simp]
theorem val_sub (x y : Tilt p K) : (x - y).val = x.val - y.val := by rfl

@[simp]
theorem val_neg (x : Tilt p K) : (-x).val = -x.val := by rfl

@[simp]
theorem val_mul (x y : Tilt p K) : (x * y).val = x.val * y.val := by rfl

@[simp]
theorem val_pow (x : Tilt p K) (n : ℕ) : (x ^ n).val = x.val ^ n := by rfl

theorem sharp_eq_zero_iff {x : Tilt p K} : sharp x = 0 ↔ x = 0 := by
  rw [sharp_apply, uniformTilt.coeff_zero_eq_zero_iff]
  exact ⟨fun h ↦ Tilt.ext h, fun h ↦ congrArg Tilt.val h⟩

/-- The canonical ring isomorphism `Tilt p K ≃+* TauCeti.Perfectoid.uniformTilt p K`. -/
noncomputable def toUniformTilt : Tilt p K ≃+* TauCeti.Perfectoid.uniformTilt p K where
  toFun := Tilt.val
  invFun := Tilt.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem toUniformTilt_def (x : Tilt p K) : toUniformTilt x = x.val := by rfl

@[simp]
theorem toUniformTilt_apply (x : Tilt p K) : toUniformTilt x = x.val := by rfl

@[simp]
theorem toUniformTilt_symm_apply (x : TauCeti.Perfectoid.uniformTilt p K) :
    toUniformTilt.symm x = ⟨x⟩ := by rfl

/-- The norm on `Tilt p K` is ultrametric. -/
instance instIsUltrametricDist : IsUltrametricDist (Tilt p K) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ by
    simpa only [norm_eq_norm_sharp, sharp_apply, val_add] using norm_add_sharp_le_max x.val y.val

/-- The tilt of a perfectoid field is nontrivially normed. -/
noncomputable instance instNontriviallyNormedField : NontriviallyNormedField (Tilt p K) := by
  refine NontriviallyNormedField.ofNormNeOne ?_
  obtain ⟨ϖ⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := K)
  refine ⟨⟨ϖ.toTilt⟩, ?_, ?_⟩
  · intro h0
    have hcoeff : ϖ.root 0 = 0 := by
      rw [← PseudoUniformizerRoots.coeff_toTilt ϖ 0]
      have hv : ϖ.toTilt = 0 := (congrArg Tilt.val h0).trans val_zero
      rw [hv, uniformTilt.coeff_zero]
    exact (isPseudoUniformizer_iff_norm_lt_one.mp ϖ.isPseudoUniformizer_root_zero).1 hcoeff
  · rw [norm_eq_norm_sharp, sharp_apply, PseudoUniformizerRoots.coeff_toTilt]
    exact ne_of_lt (isPseudoUniformizer_iff_norm_lt_one.mp ϖ.isPseudoUniformizer_root_zero).2

/-- The additive isomorphism `toUniformTilt` is a uniform equivalence between the metric uniform
structure on `Tilt p K` and the inverse-limit uniform structure on `uniformTilt p K`. -/
private noncomputable def toUniformTiltUniformEquiv :
    Tilt p K ≃ᵤ TauCeti.Perfectoid.uniformTilt p K := by
  have hcont_to : ContinuousAt (toUniformTilt (p := p) (K := K)).toAddMonoidHom 0 := by
    rw [ContinuousAt, map_zero, uniformTilt.tendsto_nhds_iff]
    intro n
    rw [uniformTilt.coeff_zero, Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε ^ p ^ n, pow_pos hε _, fun x hx ↦ ?_⟩
    rw [dist_zero_right] at hx ⊢
    have hpow : ‖uniformTilt.coeff p K n x.val‖ ^ p ^ n < ε ^ p ^ n := by
      rw [← norm_pow]
      have hcp := uniformTilt.coeff_pow_p_pow x.val 0 n
      rw [zero_add] at hcp
      rw [hcp]
      exact hx
    exact lt_of_pow_lt_pow_left₀ (p ^ n) hε.le hpow
  have hcont_from : ContinuousAt (toUniformTilt (p := p) (K := K)).symm.toAddMonoidHom 0 := by
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    have hc0 : ContinuousAt (uniformTilt.coeff p K 0) 0 :=
      (uniformTilt.continuous_coeff (p := p) (B := K) 0).continuousAt
    rw [ContinuousAt, uniformTilt.coeff_zero, Metric.tendsto_nhds] at hc0
    filter_upwards [hc0 ε hε] with y hy
    simpa [dist_zero_right, norm_eq_norm_sharp, sharp_apply] using hy
  have hu_to : UniformContinuous (toUniformTilt (p := p) (K := K)) :=
    uniformContinuous_of_continuousAt_zero (toUniformTilt (p := p) (K := K)).toAddMonoidHom
      hcont_to
  have hu_from : UniformContinuous (toUniformTilt (p := p) (K := K)).symm :=
    uniformContinuous_of_continuousAt_zero (toUniformTilt (p := p) (K := K)).symm.toAddMonoidHom
      hcont_from
  exact
    { toEquiv := toUniformTilt.toEquiv
      uniformContinuous_toFun := hu_to
      uniformContinuous_invFun := hu_from }

/-- The tilt of a perfectoid field is complete. -/
instance instCompleteSpace : CompleteSpace (Tilt p K) :=
  (toUniformTiltUniformEquiv (p := p) (K := K)).completeSpace_iff.mpr inferInstance

/-- The tilt of a perfectoid field has characteristic `p`. -/
instance instCharP : CharP (Tilt p K) p where
  cast_eq_zero_iff n := by
    rw [← map_eq_zero_iff (toUniformTilt (p := p) (K := K))
      (toUniformTilt (p := p) (K := K)).injective, map_natCast,
      CharP.cast_eq_zero_iff (uniformTilt p K) p]

/-- The tilt of a perfectoid field is a perfect ring in characteristic `p`. -/
instance instPerfectRing : PerfectRing (Tilt p K) p := by
  refine PerfectRing.ofSurjective (Tilt p K) p fun y ↦ ?_
  obtain ⟨x, hx⟩ := (frobeniusEquiv (uniformTilt p K) p).surjective y.val
  refine ⟨⟨x⟩, Tilt.ext ?_⟩
  simpa [frobenius_def] using hx

/-- The tilt of a perfectoid field is a perfect field. -/
instance instPerfectField : PerfectField (Tilt p K) :=
  PerfectRing.toPerfectField (Tilt p K) p

/-- The tilt of a perfectoid field is itself a perfectoid field of characteristic `p`. -/
instance instIsPerfectoidField : TauCeti.Perfectoid.IsPerfectoidField p (Tilt p K) :=
  isPerfectoidField_iff_perfectRing.mpr inferInstance

/-- The valuation subring of `Tilt p K` is canonically ring-isomorphic to
`uniformTilt.plusSubring` for `powerBoundedSubring K`. -/
private noncomputable def valuationSubringEquivPlusSubring :
    valuationSubring (Tilt p K) ≃+*
      uniformTilt.plusSubring p (isRingOfIntegralElements_powerBoundedSubring K) where
  toFun x := ⟨x.val.val, by
    rw [uniformTilt.mem_plusSubring_iff_coeff_zero, mem_powerBoundedSubring,
      isPowerBounded_iff_norm_le_one]
    exact mem_valuationSubring_iff.mp x.property⟩
  invFun x := ⟨⟨x.val⟩, by
    rw [mem_valuationSubring_iff, norm_eq_norm_sharp, sharp_apply]
    exact isPowerBounded_iff_norm_le_one.mp
      (mem_powerBoundedSubring.mp (uniformTilt.mem_plusSubring_iff_coeff_zero.mp x.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
private theorem coe_valuationSubringEquivPlusSubring (x : valuationSubring (Tilt p K)) :
    (valuationSubringEquivPlusSubring x : uniformTilt p K) = x.val.val := rfl

section Correspondences

variable (p K)

/-- In characteristic `p`, tilting gives a canonical ring isomorphism `Tilt p K ≃+* K`. -/
noncomputable def ringEquivOfCharP [CharP K p] : Tilt p K ≃+* K :=
  have : PerfectRing K p := isPerfectoidField_iff_perfectRing.mp ‹_›
  toUniformTilt.trans (uniformTilt.equivOfCharP p K)

theorem ringEquivOfCharP_def [CharP K p] :
    ringEquivOfCharP p K =
      have : PerfectRing K p := isPerfectoidField_iff_perfectRing.mp ‹_›
      toUniformTilt.trans (uniformTilt.equivOfCharP p K) := by rfl

@[simp]
theorem ringEquivOfCharP_apply [CharP K p] (x : Tilt p K) :
    ringEquivOfCharP p K x = sharp x := by
  have : PerfectRing K p := isPerfectoidField_iff_perfectRing.mp ‹_›
  rw [ringEquivOfCharP_def, RingEquiv.trans_apply, toUniformTilt_apply,
    uniformTilt.equivOfCharP_apply, sharp_apply]

/-- In characteristic `p`, `ringEquivOfCharP` preserves the valuation subring. -/
theorem mem_valuationSubring_ringEquivOfCharP_iff [CharP K p] (x : Tilt p K) :
    ringEquivOfCharP p K x ∈ valuationSubring K ↔ x ∈ valuationSubring (Tilt p K) := by
  rw [ringEquivOfCharP_apply, mem_valuationSubring_iff, mem_valuationSubring_iff,
    norm_eq_norm_sharp]

/-- Every norm occurring in `K` is achieved by an element of `Tilt p K`. -/
theorem exists_norm_eq (y : K) : ∃ x : Tilt p K, ‖x‖ = ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp⟩
  obtain ⟨ϖ⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := K)
  set π : K := ϖ.root 0
  have hπpu := isPseudoUniformizer_iff_norm_lt_one.mp ϖ.isPseudoUniformizer_root_zero
  have hπ0 : π ≠ 0 := hπpu.1
  have hπpos : 0 < ‖π‖ := norm_pos_iff.mpr hπ0
  have hπ1 : ‖π‖ < 1 := hπpu.2
  have hlog_neg : Real.log ‖π‖ < 0 := Real.log_neg hπpos hπ1
  have hlog_pos : 0 < -Real.log ‖π‖ := neg_pos.mpr hlog_neg
  set k : ℤ := ⌈Real.log ‖y‖ / (-Real.log ‖π‖)⌉
  have hk_le : Real.log ‖y‖ / (-Real.log ‖π‖) ≤ k := Int.le_ceil _
  have hk_lt : (k : ℝ) < Real.log ‖y‖ / (-Real.log ‖π‖) + 1 := Int.ceil_lt_add_one _
  have hmul_le : Real.log ‖y‖ + (k : ℝ) * Real.log ‖π‖ ≤ 0 := by
    have h1 := (div_le_iff₀ hlog_pos).mp hk_le
    linarith
  have hmul_gt : Real.log ‖π‖ < Real.log ‖y‖ + (k : ℝ) * Real.log ‖π‖ := by
    have h1 : (k : ℝ) * (-Real.log ‖π‖) < (Real.log ‖y‖ / (-Real.log ‖π‖) + 1) * (-Real.log ‖π‖) :=
      mul_lt_mul_of_pos_right hk_lt hlog_pos
    rw [add_mul, div_mul_cancel₀ _ hlog_pos.ne', one_mul] at h1
    linarith
  set z : K := y * π ^ k
  have hz_pos : 0 < ‖z‖ := by
    rw [norm_mul, norm_zpow]
    exact mul_pos (norm_pos_iff.mpr hy0) (zpow_pos hπpos k)
  have hz_log : Real.log ‖z‖ = Real.log ‖y‖ + (k : ℝ) * Real.log ‖π‖ := by
    rw [norm_mul, norm_zpow, Real.log_mul (norm_pos_iff.mpr hy0).ne' (zpow_pos hπpos k).ne',
      Real.log_zpow]
  have hz_le_one : ‖z‖ ≤ 1 := by
    have := Real.exp_le_exp.mpr (hz_log ▸ hmul_le)
    rwa [Real.exp_log hz_pos, Real.exp_zero] at this
  have hπ_lt_z : ‖π‖ < ‖z‖ := by
    have := Real.exp_lt_exp.mpr (hz_log ▸ hmul_gt)
    rwa [Real.exp_log hπpos, Real.exp_log hz_pos] at this
  have hp_lt_π : ‖(p : K)‖ < ‖π‖ := by
    have hdvd : ‖(p : K)‖ ≤ ‖π‖ ^ p := by
      simpa [π, PseudoUniformizerRoots.coe_rootPB] using
        powerBoundedSubring.dvd_iff_norm_le.mp (ϖ.rootPB_pow_dvd 0)
    have hpow_lt : ‖π‖ ^ p < ‖π‖ := by
      have hp2 : 1 < p := hp.out.one_lt
      calc
        ‖π‖ ^ p = ‖π‖ * ‖π‖ ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
        _ < ‖π‖ * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hπpos
          exact pow_lt_one₀ hπpos.le hπ1 (by omega)
        _ = ‖π‖ := mul_one _
    exact hdvd.trans_lt hpow_lt
  let zPB : powerBoundedSubring K :=
    ⟨z, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hz_le_one)⟩
  have hsurj := uniformTilt.sharpQuot_surjective (p := p) (B := K)
    (Ideal.span {(p : powerBoundedSubring K)}) (Ideal.mem_span_singleton_self _)
  obtain ⟨xPB, hxPB⟩ := hsurj (Ideal.Quotient.mk _ zPB)
  rw [uniformTilt.sharpQuot_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hxPB
  have hdiff : ‖uniformTilt.coeff p K 0 xPB.val - z‖ ≤ ‖(p : K)‖ := by
    have hle := powerBoundedSubring.dvd_iff_norm_le.mp hxPB
    simpa [uniformTilt.coe_plusSharp, zPB] using hle
  have hlt_max : ‖uniformTilt.coeff p K 0 xPB.val + -z‖ <
      max ‖uniformTilt.coeff p K 0 xPB.val‖ ‖-z‖ := by
    refine lt_max_of_lt_right ?_
    rw [norm_neg, ← sub_eq_add_neg]
    exact hdiff.trans_lt (hp_lt_π.trans hπ_lt_z)
  have hnorm_x0 : ‖uniformTilt.coeff p K 0 xPB.val‖ = ‖z‖ := by
    simpa [norm_neg] using IsUltrametricDist.norm_eq_of_add_norm_lt_max hlt_max
  let ϖTilt : Tilt p K := ⟨ϖ.toTilt⟩
  have hϖTilt_norm : ‖ϖTilt‖ = ‖π‖ := by
    rw [norm_eq_norm_sharp, sharp_apply, PseudoUniformizerRoots.coeff_toTilt]
  refine ⟨⟨xPB.val⟩ * ϖTilt ^ (-k), ?_⟩
  rw [norm_mul, norm_zpow, hϖTilt_norm, norm_eq_norm_sharp, sharp_apply, hnorm_x0,
    norm_mul, norm_zpow, mul_assoc, ← zpow_add₀ hπpos.ne', add_neg_cancel, zpow_zero, mul_one]

private noncomputable def valueGroupChooseLift
    (u : (valuationSubring (Tilt p K)).ValueGroupˣ) : Tilt p K :=
  (ValuationSubring.valuation_surjective (valuationSubring (Tilt p K)) (u : _)).choose

private theorem valuation_valueGroupChooseLift
    (u : (valuationSubring (Tilt p K)).ValueGroupˣ) :
    (valuationSubring (Tilt p K)).valuation (valueGroupChooseLift p K u) = u :=
  (ValuationSubring.valuation_surjective (valuationSubring (Tilt p K)) (u : _)).choose_spec

private theorem valuation_sharp_valueGroupChooseLift_ne_zero
    (u : (valuationSubring (Tilt p K)).ValueGroupˣ) :
    (valuationSubring K).valuation (sharp (valueGroupChooseLift p K u)) ≠ 0 := fun h0 ↦ by
  have h1 : sharp (valueGroupChooseLift p K u) = 0 := by simpa using h0
  have h2 : valueGroupChooseLift p K u = 0 := sharp_eq_zero_iff.mp h1
  have h3 : (u : (valuationSubring (Tilt p K)).ValueGroup) = 0 := by
    rw [← valuation_valueGroupChooseLift p K u, h2, map_zero]
  exact Units.ne_zero u h3

private noncomputable def valueGroupToFun
    (u : (valuationSubring (Tilt p K)).ValueGroupˣ) : (valuationSubring K).ValueGroupˣ :=
  Units.mk0 ((valuationSubring K).valuation (sharp (valueGroupChooseLift p K u)))
    (valuation_sharp_valueGroupChooseLift_ne_zero p K u)

private theorem valueGroupToFun_le_iff (u v : (valuationSubring (Tilt p K)).ValueGroupˣ) :
    valueGroupToFun p K u ≤ valueGroupToFun p K v ↔ u ≤ v := by
  change (valuationSubring K).valuation (sharp (valueGroupChooseLift p K u)) ≤
      (valuationSubring K).valuation (sharp (valueGroupChooseLift p K v)) ↔
    (u : (valuationSubring (Tilt p K)).ValueGroup) ≤ v
  rw [valuation_le_valuation_iff, ← norm_eq_norm_sharp, ← norm_eq_norm_sharp,
    ← valuation_le_valuation_iff, valuation_valueGroupChooseLift,
    valuation_valueGroupChooseLift]

private theorem valueGroupToFun_mul (u v : (valuationSubring (Tilt p K)).ValueGroupˣ) :
    valueGroupToFun p K (u * v) = valueGroupToFun p K u * valueGroupToFun p K v := by
  apply Units.ext
  change (valuationSubring K).valuation (sharp (valueGroupChooseLift p K (u * v))) =
    (valuationSubring K).valuation (sharp (valueGroupChooseLift p K u)) *
      (valuationSubring K).valuation (sharp (valueGroupChooseLift p K v))
  rw [← map_mul, ← map_mul, valuation_eq_valuation_iff, ← norm_eq_norm_sharp,
    ← norm_eq_norm_sharp, ← valuation_eq_valuation_iff, valuation_valueGroupChooseLift,
    map_mul, valuation_valueGroupChooseLift, valuation_valueGroupChooseLift]
  rfl

private theorem valueGroupToFun_bijective : Function.Bijective (valueGroupToFun p K) := by
  refine ⟨fun u v h ↦ le_antisymm ((valueGroupToFun_le_iff p K u v).mp h.le)
    ((valueGroupToFun_le_iff p K v u).mp h.ge), fun v ↦ ?_⟩
  obtain ⟨y, hy⟩ := ValuationSubring.valuation_surjective (valuationSubring K) (v : _)
  obtain ⟨x, hx⟩ := exists_norm_eq p K y
  have hx0 : (valuationSubring (Tilt p K)).valuation x ≠ 0 := by
    intro h0
    have hxzero : x = 0 := by simpa using h0
    rw [hxzero, norm_zero] at hx
    have hy0 : y = 0 := norm_eq_zero.mp hx.symm
    rw [hy0, map_zero] at hy
    exact Units.ne_zero v hy.symm
  let u : (valuationSubring (Tilt p K)).ValueGroupˣ :=
    Units.mk0 ((valuationSubring (Tilt p K)).valuation x) hx0
  refine ⟨u, Units.ext ?_⟩
  change (valuationSubring K).valuation (sharp (valueGroupChooseLift p K u)) = (v : _)
  rw [← hy, valuation_eq_valuation_iff, ← norm_eq_norm_sharp]
  have h1 : ‖valueGroupChooseLift p K u‖ = ‖x‖ :=
    valuation_eq_valuation_iff.mp (valuation_valueGroupChooseLift p K u)
  exact h1.trans hx

/-- The order-preserving isomorphism of value groups
`(valuationSubring (Tilt p K)).ValueGroupˣ ≃*o (valuationSubring K).ValueGroupˣ`. -/
noncomputable def valueGroupOrderIso :
    (valuationSubring (Tilt p K)).ValueGroupˣ ≃*o (valuationSubring K).ValueGroupˣ :=
  { Equiv.ofBijective (valueGroupToFun p K) (valueGroupToFun_bijective p K) with
    map_mul' := valueGroupToFun_mul p K
    map_le_map_iff' := fun {u v} ↦ valueGroupToFun_le_iff p K u v }

@[simp]
theorem coe_valueGroupOrderIso_apply {x : Tilt p K}
    (hx : (valuationSubring (Tilt p K)).valuation x ≠ 0) :
    (valueGroupOrderIso p K (Units.mk0 ((valuationSubring (Tilt p K)).valuation x) hx) :
      (valuationSubring K).ValueGroup) = (valuationSubring K).valuation (sharp x) := by
  let u := Units.mk0 ((valuationSubring (Tilt p K)).valuation x) hx
  have happly : valueGroupOrderIso p K u = valueGroupToFun p K u := rfl
  rw [happly]
  change (valuationSubring K).valuation (sharp (valueGroupChooseLift p K u)) =
    (valuationSubring K).valuation (sharp x)
  rw [valuation_eq_valuation_iff, ← norm_eq_norm_sharp, ← norm_eq_norm_sharp,
    ← valuation_eq_valuation_iff]
  exact valuation_valueGroupChooseLift p K u

/-- For any perfectoid field `K`, there exists a nonzero element `ϖ` in the maximal ideal of
`valuationSubring (Tilt p K)` such that `‖p‖ ≤ ‖ϖ♯‖` and
`valuationSubring K ⧸ (ϖ♯) ≃+* valuationSubring (Tilt p K) ⧸ (ϖ)` (Scholze, Lemma 3.4(ii)). -/
theorem exists_pseudouniformizer_sharp_quotientEquiv :
    ∃ (ϖ : valuationSubring (Tilt p K)) (hϖ : sharp (ϖ : Tilt p K) ∈ valuationSubring K),
      (ϖ : Tilt p K) ≠ 0 ∧
      ϖ ∈ IsLocalRing.maximalIdeal (valuationSubring (Tilt p K)) ∧
      ‖(p : K)‖ ≤ ‖sharp (ϖ : Tilt p K)‖ ∧
      Nonempty ((valuationSubring K ⧸ Ideal.span {(⟨sharp (ϖ : Tilt p K), hϖ⟩ :
          valuationSubring K)}) ≃+*
        (valuationSubring (Tilt p K) ⧸ Ideal.span {ϖ})) := by
  obtain ⟨ϖ₀⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := K)
  have hϖpu := isPseudoUniformizer_iff_norm_lt_one.mp ϖ₀.isPseudoUniformizer_root_zero
  let ϖTilt : Tilt p K := ⟨ϖ₀.toTilt⟩
  have hϖnorm : ‖ϖTilt‖ = ‖ϖ₀.root 0‖ := by
    rw [norm_eq_norm_sharp, sharp_apply, PseudoUniformizerRoots.coeff_toTilt]
  have hϖmem : ϖTilt ∈ valuationSubring (Tilt p K) := by
    rw [mem_valuationSubring_iff, hϖnorm]
    exact hϖpu.2.le
  let ϖ : valuationSubring (Tilt p K) := ⟨ϖTilt, hϖmem⟩
  have hϖsharp_mem : sharp (ϖ : Tilt p K) ∈ valuationSubring K := by
    rw [mem_valuationSubring_iff, ← norm_eq_norm_sharp]
    exact mem_valuationSubring_iff.mp ϖ.property
  have hϖne : (ϖ : Tilt p K) ≠ 0 := by
    intro h0
    have : ϖ₀.root 0 = 0 := by
      rw [← PseudoUniformizerRoots.coeff_toTilt ϖ₀ 0]
      have hv : ϖ₀.toTilt = 0 := (congrArg Tilt.val h0).trans val_zero
      rw [hv, uniformTilt.coeff_zero]
    exact hϖpu.1 this
  have hϖmax : ϖ ∈ IsLocalRing.maximalIdeal (valuationSubring (Tilt p K)) := by
    rw [mem_maximalIdeal_valuationSubring_iff]
    exact hϖnorm.symm ▸ hϖpu.2
  have hp_le : ‖(p : K)‖ ≤ ‖sharp (ϖ : Tilt p K)‖ := by
    have hdvd : ‖(p : K)‖ ≤ ‖ϖ₀.root 0‖ ^ p := by
      simpa [PseudoUniformizerRoots.coe_rootPB] using
        powerBoundedSubring.dvd_iff_norm_le.mp (ϖ₀.rootPB_pow_dvd 0)
    have hpow_le : ‖ϖ₀.root 0‖ ^ p ≤ ‖ϖ₀.root 0‖ := by
      calc
        ‖ϖ₀.root 0‖ ^ p = ‖ϖ₀.root 0‖ * ‖ϖ₀.root 0‖ ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
        _ ≤ ‖ϖ₀.root 0‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hϖpu.2.le) (norm_nonneg _)
        _ = ‖ϖ₀.root 0‖ := mul_one _
    have hsharp : sharp (ϖ : Tilt p K) = ϖ₀.root 0 := PseudoUniformizerRoots.coeff_toTilt ϖ₀ 0
    rw [hsharp]
    exact hdvd.trans hpow_le
  refine ⟨ϖ, hϖsharp_mem, hϖne, hϖmax, hp_le, ?_⟩
  let eTilt := valuationSubringEquivPlusSubring (p := p) (K := K)
  let eK := valuationSubringEquivPowerBounded K
  let πPlus := eTilt ϖ
  let sSharp := uniformTilt.plusSharp p (isRingOfIntegralElements_powerBoundedSubring K) πPlus
  have hπunit : IsUnit (uniformTilt.coeff p K 0 πPlus.val) := by
    rw [isUnit_iff_ne_zero]
    exact fun h0 ↦ hϖne (sharp_eq_zero_iff.mp h0)
  have hπdvd : sSharp ∣ (p : powerBoundedSubring K) := by
    rw [powerBoundedSubring.dvd_iff_norm_le]
    simpa [sSharp, uniformTilt.coe_plusSharp, πPlus, eTilt] using hp_le
  have hsurj := uniformTilt.sharpQuot_surjective (p := p) (B := K)
    (Ideal.span {sSharp}) (Ideal.mem_span_singleton.mpr hπdvd)
  let qMid := uniformTilt.sharpQuotEquiv (isRingOfIntegralElements_powerBoundedSubring K)
    hπunit hπdvd hsurj
  have hspanTilt : Ideal.span {πPlus} = (Ideal.span {ϖ}).map eTilt.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let qLeft := Ideal.quotientEquiv (Ideal.span {ϖ}) (Ideal.span {πPlus}) eTilt hspanTilt
  let sVal : valuationSubring K := ⟨sharp (ϖ : Tilt p K), hϖsharp_mem⟩
  have hspanK : Ideal.span {sSharp} = (Ideal.span {sVal}).map eK.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 1
    apply Set.singleton_eq_singleton_iff.mpr
    apply Subtype.ext
    simp [sSharp, sVal, uniformTilt.coe_plusSharp, πPlus, eTilt, eK]
  let qRight := Ideal.quotientEquiv _ _ eK hspanK
  exact ⟨(qRight.trans qMid.symm).trans qLeft.symm⟩

/-- In mixed characteristic (`(p : K) ≠ 0`, in particular whenever `[CharZero K]`), there exists a
nonzero pseudouniformizer `ϖ` in the maximal ideal of `valuationSubring (Tilt p K)` such that
`valuationSubring K ⧸ (p) ≃+* valuationSubring (Tilt p K) ⧸ (ϖ)`. -/
theorem exists_pseudouniformizer_quotientEquiv (hpK : (p : K) ≠ 0) :
    ∃ ϖ : valuationSubring (Tilt p K),
      (ϖ : Tilt p K) ≠ 0 ∧
      ϖ ∈ IsLocalRing.maximalIdeal (valuationSubring (Tilt p K)) ∧
      Nonempty ((valuationSubring K ⧸ Ideal.span {(p : valuationSubring K)}) ≃+*
        (valuationSubring (Tilt p K) ⧸ Ideal.span {ϖ})) := by
  obtain ⟨ϖTilt, hϖnorm⟩ := exists_norm_eq p K (p : K)
  have hp_lt : ‖(p : K)‖ < 1 := IsPerfectoidField.norm_natCast_lt_one p K
  have hϖmem : ϖTilt ∈ valuationSubring (Tilt p K) := by
    rw [mem_valuationSubring_iff, hϖnorm]
    exact hp_lt.le
  let ϖ : valuationSubring (Tilt p K) := ⟨ϖTilt, hϖmem⟩
  have hϖne : (ϖ : Tilt p K) ≠ 0 := by
    intro h0
    have : ‖(p : K)‖ = 0 := by
      rw [← hϖnorm, show ϖTilt = 0 from h0, norm_zero]
    exact hpK (norm_eq_zero.mp this)
  have hϖmax : ϖ ∈ IsLocalRing.maximalIdeal (valuationSubring (Tilt p K)) := by
    rw [mem_maximalIdeal_valuationSubring_iff]
    exact hϖnorm.symm ▸ hp_lt
  refine ⟨ϖ, hϖne, hϖmax, ?_⟩
  let eTilt := valuationSubringEquivPlusSubring (p := p) (K := K)
  let eK := valuationSubringEquivPowerBounded K
  let πPlus := eTilt ϖ
  let sSharp := uniformTilt.plusSharp p (isRingOfIntegralElements_powerBoundedSubring K) πPlus
  have hπunit : IsUnit (uniformTilt.coeff p K 0 πPlus.val) := by
    rw [isUnit_iff_ne_zero]
    exact fun h0 ↦ hϖne (sharp_eq_zero_iff.mp h0)
  have hπnorm_eq : ‖(sSharp : K)‖ = ‖(p : K)‖ := by
    simpa [sSharp, uniformTilt.coe_plusSharp, πPlus, eTilt, norm_eq_norm_sharp] using hϖnorm
  have hπdvd : sSharp ∣ (p : powerBoundedSubring K) := by
    rw [powerBoundedSubring.dvd_iff_norm_le, hπnorm_eq]
    simp
  have hp_dvd : (p : powerBoundedSubring K) ∣ sSharp := by
    rw [powerBoundedSubring.dvd_iff_norm_le, hπnorm_eq]
    simp
  have hsurj := uniformTilt.sharpQuot_surjective (p := p) (B := K)
    (Ideal.span {sSharp}) (Ideal.mem_span_singleton.mpr hπdvd)
  let qMid := uniformTilt.sharpQuotEquiv (isRingOfIntegralElements_powerBoundedSubring K)
    hπunit hπdvd hsurj
  have hspanEq : Ideal.span {sSharp} = Ideal.span {(p : powerBoundedSubring K)} :=
    le_antisymm ((Ideal.span_singleton_le_span_singleton).mpr hp_dvd)
      ((Ideal.span_singleton_le_span_singleton).mpr hπdvd)
  have hspanTilt : Ideal.span {πPlus} = (Ideal.span {ϖ}).map eTilt.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let qLeft := Ideal.quotientEquiv (Ideal.span {ϖ}) (Ideal.span {πPlus}) eTilt hspanTilt
  have hspanK : Ideal.span {(p : powerBoundedSubring K)} =
      (Ideal.span {(p : valuationSubring K)}).map eK.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let qRight := Ideal.quotientEquiv (Ideal.span {(p : valuationSubring K)})
    (Ideal.span {(p : powerBoundedSubring K)}) eK hspanK
  exact ⟨((qRight.trans (Ideal.quotEquivOfEq hspanEq.symm)).trans qMid.symm).trans qLeft.symm⟩

/-- For every perfectoid field `K` (in both mixed characteristic and characteristic `p`), there
exists `ϖ` in the maximal ideal of `valuationSubring (Tilt p K)` with `‖ϖ‖ = ‖p‖` and
`valuationSubring K ⧸ (p) ≃+* valuationSubring (Tilt p K) ⧸ (ϖ)`. -/
theorem exists_quotientEquiv_modP :
    ∃ ϖ : valuationSubring (Tilt p K),
      ‖(ϖ : Tilt p K)‖ = ‖(p : K)‖ ∧
      ϖ ∈ IsLocalRing.maximalIdeal (valuationSubring (Tilt p K)) ∧
      Nonempty ((valuationSubring K ⧸ Ideal.span {(p : valuationSubring K)}) ≃+*
        (valuationSubring (Tilt p K) ⧸ Ideal.span {ϖ})) := by
  by_cases hpK : (p : K) = 0
  · have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpK
    refine ⟨0, by simp, zero_mem _, ?_⟩
    let eVal : valuationSubring (Tilt p K) ≃+* valuationSubring K :=
      { toFun := fun x ↦ ⟨ringEquivOfCharP p K x.val,
          (mem_valuationSubring_ringEquivOfCharP_iff p K x.val).mpr x.property⟩
        invFun := fun y ↦ ⟨(ringEquivOfCharP p K).symm y.val, by
          have := (mem_valuationSubring_ringEquivOfCharP_iff p K
            ((ringEquivOfCharP p K).symm y.val)).mp
          rw [RingEquiv.apply_symm_apply] at this
          exact this y.property⟩
        left_inv := fun x ↦ Subtype.ext ((ringEquivOfCharP p K).symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext ((ringEquivOfCharP p K).apply_symm_apply y.val)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.val y.val)
        map_add' := fun x y ↦ Subtype.ext (map_add _ x.val y.val) }
    have hpVal : (p : valuationSubring K) = 0 := Subtype.ext (by simp)
    have hspan : Ideal.span {(0 : valuationSubring (Tilt p K))} =
        (Ideal.span {(p : valuationSubring K)}).map eVal.symm.toRingHom := by
      rw [hpVal, Ideal.map_span, Set.image_singleton, map_zero]
    exact ⟨Ideal.quotientEquiv _ _ eVal.symm hspan⟩
  · obtain ⟨ϖ', hϖ'norm⟩ := exists_norm_eq p K (p : K)
    have hp_lt : ‖(p : K)‖ < 1 := IsPerfectoidField.norm_natCast_lt_one p K
    let ϖ0 : valuationSubring (Tilt p K) :=
      ⟨ϖ', by rw [mem_valuationSubring_iff, hϖ'norm]; exact hp_lt.le⟩
    have hϖ0ne : (ϖ0 : Tilt p K) ≠ 0 := fun h0 ↦
      hpK (norm_eq_zero.mp (by rw [← hϖ'norm, show ϖ' = 0 from h0, norm_zero]))
    have hϖ0max : ϖ0 ∈ IsLocalRing.maximalIdeal (valuationSubring (Tilt p K)) := by
      rw [mem_maximalIdeal_valuationSubring_iff]
      exact hϖ'norm.symm ▸ hp_lt
    let eTilt := valuationSubringEquivPlusSubring (p := p) (K := K)
    let eK := valuationSubringEquivPowerBounded K
    let πPlus := eTilt ϖ0
    let sSharp := uniformTilt.plusSharp p (isRingOfIntegralElements_powerBoundedSubring K) πPlus
    have hπunit : IsUnit (uniformTilt.coeff p K 0 πPlus.val) := by
      rw [isUnit_iff_ne_zero]
      exact fun h0 ↦ hϖ0ne (sharp_eq_zero_iff.mp h0)
    have hπnorm_eq : ‖(sSharp : K)‖ = ‖(p : K)‖ := by
      simpa [sSharp, uniformTilt.coe_plusSharp, πPlus, eTilt, norm_eq_norm_sharp] using hϖ'norm
    have hπdvd : sSharp ∣ (p : powerBoundedSubring K) := by
      rw [powerBoundedSubring.dvd_iff_norm_le, hπnorm_eq]
      simp
    have hp_dvd : (p : powerBoundedSubring K) ∣ sSharp := by
      rw [powerBoundedSubring.dvd_iff_norm_le, hπnorm_eq]
      simp
    have hsurj := uniformTilt.sharpQuot_surjective (p := p) (B := K)
      (Ideal.span {sSharp}) (Ideal.mem_span_singleton.mpr hπdvd)
    let qMid := uniformTilt.sharpQuotEquiv (isRingOfIntegralElements_powerBoundedSubring K)
      hπunit hπdvd hsurj
    have hspanEq : Ideal.span {sSharp} = Ideal.span {(p : powerBoundedSubring K)} :=
      le_antisymm ((Ideal.span_singleton_le_span_singleton).mpr hp_dvd)
        ((Ideal.span_singleton_le_span_singleton).mpr hπdvd)
    have hspanTilt : Ideal.span {πPlus} = (Ideal.span {ϖ0}).map eTilt.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    let qLeft := Ideal.quotientEquiv (Ideal.span {ϖ0}) (Ideal.span {πPlus}) eTilt hspanTilt
    have hspanK : Ideal.span {(p : powerBoundedSubring K)} =
        (Ideal.span {(p : valuationSubring K)}).map eK.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    let qRight := Ideal.quotientEquiv (Ideal.span {(p : valuationSubring K)})
      (Ideal.span {(p : powerBoundedSubring K)}) eK hspanK
    exact ⟨ϖ0, hϖ'norm, hϖ0max,
      ⟨((qRight.trans (Ideal.quotEquivOfEq hspanEq.symm)).trans qMid.symm).trans qLeft.symm⟩⟩

private noncomputable abbrev maxIdealPB : Ideal (powerBoundedSubring K) :=
  (IsLocalRing.maximalIdeal (valuationSubring K)).map
    (valuationSubringEquivPowerBounded K : valuationSubring K →+* powerBoundedSubring K)

omit hp in
private theorem natCast_mem_maxIdealPB : (p : powerBoundedSubring K) ∈ maxIdealPB (K := K) := by
  have hp_val : (p : valuationSubring K) ∈ IsLocalRing.maximalIdeal (valuationSubring K) := by
    rw [mem_maximalIdeal_valuationSubring_iff]
    simpa using IsPerfectoidField.norm_natCast_lt_one p K
  simpa [maxIdealPB, valuationSubringEquivPowerBounded] using
    Ideal.mem_map_of_mem (valuationSubringEquivPowerBounded K).toRingHom hp_val

private noncomputable def residueHom :
    valuationSubring (Tilt p K) →+* IsLocalRing.ResidueField (valuationSubring K) :=
  (((Ideal.quotientEquiv (IsLocalRing.maximalIdeal (valuationSubring K)) (maxIdealPB (K := K))
      (valuationSubringEquivPowerBounded K) rfl).symm.toRingHom).comp
    (uniformTilt.sharpQuot (isRingOfIntegralElements_powerBoundedSubring K)
      (maxIdealPB (K := K)) (natCast_mem_maxIdealPB p K))).comp
    (valuationSubringEquivPlusSubring (p := p) (K := K)).toRingHom

private theorem residueHom_surjective : Function.Surjective (residueHom p K) :=
  (((Ideal.quotientEquiv (IsLocalRing.maximalIdeal (valuationSubring K)) (maxIdealPB (K := K))
      (valuationSubringEquivPowerBounded K) rfl).symm.surjective).comp
    (uniformTilt.sharpQuot_surjective (maxIdealPB (K := K)) (natCast_mem_maxIdealPB p K))).comp
    (valuationSubringEquivPlusSubring (p := p) (K := K)).surjective

private theorem ker_residueHom :
    RingHom.ker (residueHom p K) = IsLocalRing.maximalIdeal (valuationSubring (Tilt p K)) := by
  let eTilt := valuationSubringEquivPlusSubring (p := p) (K := K)
  let eK := valuationSubringEquivPowerBounded K
  let qK := (Ideal.quotientEquiv (IsLocalRing.maximalIdeal (valuationSubring K))
    (maxIdealPB (K := K)) eK rfl).symm
  ext x
  rw [RingHom.mem_ker, mem_maximalIdeal_valuationSubring_iff]
  change qK (uniformTilt.sharpQuot (isRingOfIntegralElements_powerBoundedSubring K)
    (maxIdealPB (K := K)) (natCast_mem_maxIdealPB p K) (eTilt x)) = 0 ↔ ‖(x : Tilt p K)‖ < 1
  rw [map_eq_zero_iff qK qK.injective, uniformTilt.sharpQuot_apply,
    Ideal.Quotient.eq_zero_iff_mem]
  have hmem_iff : ∀ y : powerBoundedSubring K, y ∈ maxIdealPB (K := K) ↔ ‖(y : K)‖ < 1 :=
    fun y ↦ by
      constructor
      · intro hy
        rw [maxIdealPB, Ideal.mem_map_iff_of_surjective
          (eK : valuationSubring K →+* powerBoundedSubring K) eK.surjective] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        simpa [eK] using mem_maximalIdeal_valuationSubring_iff.mp hz
      · intro hy
        have hz : eK.symm y ∈ IsLocalRing.maximalIdeal (valuationSubring K) := by
          rw [mem_maximalIdeal_valuationSubring_iff]
          simpa [eK] using hy
        have heq : (eK : valuationSubring K →+* powerBoundedSubring K) (eK.symm y) = y :=
          eK.apply_symm_apply y
        rw [← heq]
        exact Ideal.mem_map_of_mem (eK : valuationSubring K →+* powerBoundedSubring K) hz
  rw [hmem_iff]
  simp [uniformTilt.coe_plusSharp, eTilt, norm_eq_norm_sharp]

/-- The canonical ring isomorphism of residue fields between `valuationSubring (Tilt p K)` and
`valuationSubring K` (Scholze's Fact 2.1(2c)). -/
noncomputable def residueFieldEquiv :
    IsLocalRing.ResidueField (valuationSubring (Tilt p K)) ≃+*
      IsLocalRing.ResidueField (valuationSubring K) :=
  (Ideal.quotEquivOfEq (ker_residueHom p K).symm).trans
    (RingHom.quotientKerEquivOfSurjective (residueHom_surjective p K))

/-- Evaluation of `residueFieldEquiv` on the residue class of an element of
`valuationSubring (Tilt p K)`. -/
theorem residueFieldEquiv_residue (x : valuationSubring (Tilt p K))
    (hx : sharp (x : Tilt p K) ∈ valuationSubring K := by
      rw [mem_valuationSubring_iff, ← norm_eq_norm_sharp]
      exact mem_valuationSubring_iff.mp x.2) :
    residueFieldEquiv p K (IsLocalRing.residue (valuationSubring (Tilt p K)) x) =
      IsLocalRing.residue (valuationSubring K) ⟨sharp (x : Tilt p K), hx⟩ := by
  have h1 : residueFieldEquiv p K (IsLocalRing.residue (valuationSubring (Tilt p K)) x) =
      residueHom p K x := by
    change RingHom.quotientKerEquivOfSurjective (residueHom_surjective p K)
      (Ideal.quotEquivOfEq (ker_residueHom p K).symm (Ideal.Quotient.mk _ x)) = residueHom p K x
    rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  rw [h1]
  let qK := Ideal.quotientEquiv (IsLocalRing.maximalIdeal (valuationSubring K))
    (maxIdealPB (K := K)) (valuationSubringEquivPowerBounded K) rfl
  apply qK.injective
  change qK (qK.symm (uniformTilt.sharpQuot (isRingOfIntegralElements_powerBoundedSubring K)
    (maxIdealPB (K := K)) (natCast_mem_maxIdealPB p K)
    (valuationSubringEquivPlusSubring x))) =
    qK (Ideal.Quotient.mk _ ⟨sharp (x : Tilt p K), hx⟩)
  rw [qK.apply_symm_apply, uniformTilt.sharpQuot_apply]
  dsimp only [qK]
  rw [Ideal.quotientEquiv_mk]
  congr 1
  apply Subtype.ext
  simp [uniformTilt.coe_plusSharp, valuationSubringEquivPowerBounded]

end Correspondences

end Tilt

end TiltField

end PerfectoidField
