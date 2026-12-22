module

public import PaperLib.Algebra.NonAssociative.Division
public import TauCeti.Algebra.CayleyDickson.Quaternion

/-!
# Central Quotient Rings and Central Fraction Rings of Nonassociative Rings

Over an arbitrary (not necessarily unital, not necessarily associative) ring `R`, Bruck and
Kleinfeld (1951) localized `R` at the multiplicative subset `centralRegular R` of regular elements
in `assocCenter R`. Formal fractions `r / c` with `c ∈ centralRegular R` form a unital
nonassociative ring `CentralQuotient R` (`R // C`) into which `R` embeds canonically when
`centralRegular R` is nonempty, while the analogous localization `CentralFractionRing R` of
`assocCenter R` acts centrally on `CentralQuotient R`, identifies canonically with
`assocCenter (CentralQuotient R)`, and forms a field when `R` has no zero divisors and nontrivial
center.

## Main declarations

- `NonAssocRing.centralRegular`, `NonAssocRing.mul_mem_centralRegular`,
  `NonAssocRing.mem_centralRegular_iff_ne_zero`, `NonAssocRing.nonempty_centralRegular_iff`,
  `NonAssocRing.one_mem_centralRegular`: central regular elements and their closure properties.
- `NonAssocRing.CentralQuotient`, `NonAssocRing.instNonAssocRingCentralQuotient`,
  `NonAssocRing.CentralQuotient.mk`, `NonAssocRing.CentralQuotient.exists_common_denom₂`,
  `NonAssocRing.CentralQuotient.exists_common_denom₃`, `NonAssocRing.toCentralQuotient`,
  `NonAssocRing.toCentralQuotientRingHom`, `NonAssocRing.toCentralQuotient_injective`.
- `NonAssocRing.CentralFractionRing`, `NonAssocRing.instCommRingCentralFractionRing`,
  `NonAssocRing.isField_centralFractionRing`, `NonAssocRing.instFieldCentralFractionRing`,
  `NonAssocRing.instModuleCentralFractionRingCentralQuotient`,
  `NonAssocRing.assocCenterCentralQuotientEquiv`,
  `NonAssocRing.centralFractionRingEquivFractionRing`.
- `NonAssocRing.nontrivial_centralQuotient_iff`, `NonAssocRing.instIsAlternativeCentralQuotient`,
  `NonAssocRing.noZeroDivisors_centralQuotient`, `NonAssocRing.not_associative_centralQuotient`,
  `NonAssocRing.two_ne_zero_centralQuotient`, `NonAssocRing.two_ne_zero_centralFractionRing`, and
  concrete witnesses on `TauCeti.CayleyDickson ℍ[ℤ]`.

## References

* Erwin Kleinfeld, Yoav Segev, *A short characterization of the Octonions*, arXiv:2102.09800
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Quaternion

namespace NonAssocRing

/-! ### 1. Central movement identities and central regular elements -/

section CentralRegular
variable {R : Type*} [NonUnitalNonAssocRing R]

private lemma coe_assocCenter_comm (c : assocCenter R) (x : R) : (c : R) * x = x * (c : R) :=
  (mem_assocCenter_iff.mp c.property).2 x

private lemma coe_assocCenter_left_assoc (c : assocCenter R) (x y : R) :
    (c : R) * x * y = (c : R) * (x * y) :=
  mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp (mem_assocCenter_iff.mp c.property).1).1 x y

private lemma coe_assocCenter_mid_assoc (c : assocCenter R) (x y : R) :
    x * (c : R) * y = x * ((c : R) * y) :=
  mem_middleNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp
      (mem_assocCenter_iff.mp c.property).1).2.1 x y

private lemma coe_assocCenter_right_assoc (c : assocCenter R) (x y : R) :
    x * y * (c : R) = x * (y * (c : R)) :=
  mem_rightNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp
      (mem_assocCenter_iff.mp c.property).1).2.2 x y

private lemma mul_coe_assocCenter_left (x y : R) (c : assocCenter R) :
    x * (c : R) * y = x * y * (c : R) := by
  rw [coe_assocCenter_mid_assoc, coe_assocCenter_comm c y, ← coe_assocCenter_right_assoc]

private lemma mul_coe_assocCenter_right (x y : R) (c : assocCenter R) :
    x * (y * (c : R)) = x * y * (c : R) := (coe_assocCenter_right_assoc c x y).symm

private lemma mul_coe_assocCenter_swap (x : R) (c d : assocCenter R) :
    x * (c : R) * (d : R) = x * (d : R) * (c : R) := by
  rw [coe_assocCenter_right_assoc d x (c : R), coe_assocCenter_comm c (d : R),
    ← coe_assocCenter_right_assoc c x (d : R)]

private lemma mul_coe_mul (x : R) (c d : assocCenter R) :
    x * (c : R) * (d : R) = x * ((c * d : assocCenter R) : R) := by
  rw [MulMemClass.coe_mul, coe_assocCenter_right_assoc]

private lemma mul_mul_coe_assocCenter (x y : R) (c d : assocCenter R) :
    (x * (c : R)) * (y * (d : R)) = (x * y) * ((c * d : assocCenter R) : R) := by
  rw [MulMemClass.coe_mul, ← coe_assocCenter_right_assoc d (x * (c : R)) y,
    mul_coe_assocCenter_left x y c, coe_assocCenter_right_assoc d (x * y) (c : R)]

variable (R) in
/-- The set of *central regular elements* of a nonassociative ring `R`, consisting of nonzero
`c : assocCenter R` whose left multiplication on `R` has trivial kernel. -/
def centralRegular : Set (assocCenter R) :=
  {c : assocCenter R | c ≠ 0 ∧ ∀ x : R, (c : R) * x = 0 → x = 0}

variable (R) in
/-- Explicit set-comprehension definition of `NonAssocRing.centralRegular`. -/
theorem centralRegular_def :
    centralRegular R = {c : assocCenter R | c ≠ 0 ∧ ∀ x : R, (c : R) * x = 0 → x = 0} := rfl

@[simp, grind =] theorem mem_centralRegular_iff {c : assocCenter R} :
    c ∈ centralRegular R ↔ c ≠ 0 ∧ ∀ x : R, (c : R) * x = 0 → x = 0 := Iff.rfl

/-- Zero does not belong to `centralRegular R`. -/
theorem zero_notMem_centralRegular : (0 : assocCenter R) ∉ centralRegular R :=
  fun h ↦ h.1 rfl

/-- Every central regular element is nonzero in `assocCenter R`. -/
theorem ne_zero_of_mem_centralRegular {c : assocCenter R} (hc : c ∈ centralRegular R) : c ≠ 0 :=
  hc.1

/-- Every central regular element coerces to a nonzero element of `R`. -/
theorem coe_ne_zero_of_mem_centralRegular {c : assocCenter R} (hc : c ∈ centralRegular R) :
    (c : R) ≠ 0 := fun h ↦ hc.1 (Subtype.ext h)

@[simp, grind =] theorem mul_left_eq_zero_iff_of_mem_centralRegular {c : assocCenter R}
    (hc : c ∈ centralRegular R) {x : R} : (c : R) * x = 0 ↔ x = 0 :=
  ⟨hc.2 x, fun hx ↦ by rw [hx, mul_zero]⟩

@[simp, grind =] theorem mul_right_eq_zero_iff_of_mem_centralRegular {c : assocCenter R}
    (hc : c ∈ centralRegular R) {x : R} : x * (c : R) = 0 ↔ x = 0 := by
  rw [← coe_assocCenter_comm c x, mul_left_eq_zero_iff_of_mem_centralRegular hc]

/-- Left cancellation in `R` by a central regular element. -/
theorem mul_left_cancel_of_mem_centralRegular {c : assocCenter R} (hc : c ∈ centralRegular R)
    {x y : R} (h : (c : R) * x = (c : R) * y) : x = y :=
  sub_eq_zero.mp <| hc.2 (x - y) (by rw [mul_sub, h, sub_self])

/-- Right cancellation in `R` by a central regular element. -/
theorem mul_right_cancel_of_mem_centralRegular {c : assocCenter R} (hc : c ∈ centralRegular R)
    {x y : R} (h : x * (c : R) = y * (c : R)) : x = y :=
  mul_left_cancel_of_mem_centralRegular hc <| by
    rw [coe_assocCenter_comm c x, coe_assocCenter_comm c y, h]

/-- Multiplicative closure of `centralRegular R` in `assocCenter R`. -/
theorem mul_mem_centralRegular {c₁ c₂ : assocCenter R} (hc₁ : c₁ ∈ centralRegular R)
    (hc₂ : c₂ ∈ centralRegular R) : c₁ * c₂ ∈ centralRegular R := by
  refine ⟨fun h0 ↦ coe_ne_zero_of_mem_centralRegular hc₂ (hc₁.2 (c₂ : R) ?_), fun x hx ↦ ?_⟩
  · simpa only [MulMemClass.coe_mul, ZeroMemClass.coe_zero] using congrArg Subtype.val h0
  · rw [MulMemClass.coe_mul, coe_assocCenter_left_assoc] at hx; exact hc₂.2 x (hc₁.2 _ hx)

/-- Over a ring without zero divisors, `c ∈ centralRegular R` iff `c ≠ 0`. -/
theorem mem_centralRegular_iff_ne_zero [NoZeroDivisors R] {c : assocCenter R} :
    c ∈ centralRegular R ↔ c ≠ 0 :=
  ⟨ne_zero_of_mem_centralRegular, fun hc ↦
    ⟨hc, fun _ hx ↦ (mul_eq_zero.mp hx).resolve_left fun hc0 ↦ hc (Subtype.ext hc0)⟩⟩

/-- Over a ring without zero divisors, `centralRegular R` is nonempty iff `assocCenter R` is
nontrivial. -/
theorem nonempty_centralRegular_iff [NoZeroDivisors R] :
    Nonempty (centralRegular R) ↔ Nontrivial (assocCenter R) := by
  rw [nontrivial_iff_exists_ne 0]
  exact ⟨fun ⟨⟨c, hc⟩⟩ ↦ ⟨c, ne_zero_of_mem_centralRegular hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨⟨c, mem_centralRegular_iff_ne_zero.mpr hc⟩⟩⟩

/-- Over a ring without zero divisors with nontrivial center, `centralRegular R` is nonempty. -/
instance instNonemptyCentralRegularOfNoZeroDivisors [NoZeroDivisors R]
    [Nontrivial (assocCenter R)] : Nonempty (centralRegular R) :=
  nonempty_centralRegular_iff.mpr inferInstance

end CentralRegular

section CentralRegularUnital
variable {R : Type*} [NonAssocRing R] [Nontrivial R]

/-- The commutative-associative center of a nontrivial unital nonassociative ring is nontrivial. -/
instance instNontrivialAssocCenter : Nontrivial (assocCenter R) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (α := R) (congrArg Subtype.val h)⟩⟩

/-- In a nontrivial unital nonassociative ring, `1 : assocCenter R` is central regular. -/
theorem one_mem_centralRegular : (1 : assocCenter R) ∈ centralRegular R :=
  ⟨fun h ↦ one_ne_zero (α := R) (congrArg Subtype.val h),
    fun x hx ↦ by simpa only [coe_one_assocCenter, one_mul] using hx⟩

/-- In a nontrivial unital nonassociative ring, `centralRegular R` is nonempty. -/
instance instNonemptyCentralRegular : Nonempty (centralRegular R) := ⟨⟨1, one_mem_centralRegular⟩⟩

end CentralRegularUnital

/-! ### 2. The Bruck--Kleinfeld central quotient ring `CentralQuotient R` (`R // C`) -/

section CentralQuotientConstruction
variable {R : Type*} [NonUnitalNonAssocRing R]

variable (R) in
/-- Raw fraction carrier for `CentralQuotient R`. -/
abbrev CentralQuotientRaw : Type _ :=
  {p : R × assocCenter R //
    p.2 ∈ centralRegular R ∨ (p.1 = 0 ∧ p.2 = 0 ∧ IsEmpty (centralRegular R))}

private lemma raw_snd_mem {p : CentralQuotientRaw R} (h : Nonempty (centralRegular R)) :
    p.val.2 ∈ centralRegular R :=
        p.property.resolve_right fun ⟨_, _, he⟩ ↦ not_isEmpty_of_nonempty _ he

private lemma raw_eq_zero_of_isEmpty (he : IsEmpty (centralRegular R))
    (p : CentralQuotientRaw R) : p = ⟨(0, 0), Or.inr ⟨rfl, rfl, he⟩⟩ := by
  rcases p with ⟨⟨r, c⟩, hc | ⟨hr, hc0, _⟩⟩
  · exact False.elim (he.false ⟨c, hc⟩)
  · dsimp only at hr hc0; subst hr hc0; rfl

variable (R) in
/-- Setoid on `CentralQuotientRaw R` identifying `(r₁, c₁) ≈ (r₂, c₂)` iff `r₁ * c₂ = r₂ * c₁`. -/
instance centralQuotientSetoid : Setoid (CentralQuotientRaw R) where
  r p q := p.val.1 * (q.val.2 : R) = q.val.1 * (p.val.2 : R)
  iseqv := by
    refine ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun {p q s} hpq hqs ↦ ?_⟩
    by_cases hne : Nonempty (centralRegular R)
    · refine mul_right_cancel_of_mem_centralRegular (raw_snd_mem (p := q) hne) ?_
      calc p.val.1 * (s.val.2 : R) * (q.val.2 : R)
          = p.val.1 * (q.val.2 : R) * (s.val.2 : R) :=
              mul_coe_assocCenter_swap p.val.1 s.val.2 q.val.2
        _ = q.val.1 * (p.val.2 : R) * (s.val.2 : R) := by rw [hpq]
        _ = q.val.1 * (s.val.2 : R) * (p.val.2 : R) :=
            mul_coe_assocCenter_swap q.val.1 p.val.2 s.val.2
        _ = s.val.1 * (q.val.2 : R) * (p.val.2 : R) := by rw [hqs]
        _ = s.val.1 * (p.val.2 : R) * (q.val.2 : R) :=
            mul_coe_assocCenter_swap s.val.1 q.val.2 p.val.2
    · have he := not_nonempty_iff.mp hne
      rw [raw_eq_zero_of_isEmpty he p, raw_eq_zero_of_isEmpty he s]

variable (R) in
/-- Bruck and Kleinfeld's **central quotient ring** `R // C` of a nonassociative ring `R`. -/
def CentralQuotient : Type _ := Quotient (centralQuotientSetoid R)

namespace CentralQuotient

/-- Formal fraction `r / c` in `CentralQuotient R` with `c ∈ centralRegular R`. -/
def mk (r : R) (c : assocCenter R) (hc : c ∈ centralRegular R) : CentralQuotient R :=
  Quotient.mk _ ⟨(r, c), Or.inl hc⟩

@[simp, grind =] theorem mk_eq_mk_iff {r₁ r₂ : R} {c₁ c₂ : assocCenter R}
    (hc₁ : c₁ ∈ centralRegular R) (hc₂ : c₂ ∈ centralRegular R) :
    mk r₁ c₁ hc₁ = mk r₂ c₂ hc₂ ↔ r₁ * (c₂ : R) = r₂ * (c₁ : R) := Quotient.eq

/-- Fractions over a common central regular denominator are equal iff their numerators agree. -/
theorem mk_inj_left {r₁ r₂ : R} {c : assocCenter R} (hc : c ∈ centralRegular R) :
    mk r₁ c hc = mk r₂ c hc ↔ r₁ = r₂ :=
  (mk_eq_mk_iff hc hc).trans ⟨mul_right_cancel_of_mem_centralRegular hc, fun h ↦ by rw [h]⟩

/-- When `centralRegular R` is empty, `CentralQuotient R` is a `Subsingleton`. -/
theorem subsingleton_of_isEmpty (he : IsEmpty (centralRegular R)) :
    Subsingleton (CentralQuotient R) :=
  ⟨Quotient.ind₂ fun p q ↦ congrArg (Quotient.mk _) <|
    (raw_eq_zero_of_isEmpty he p).trans (raw_eq_zero_of_isEmpty he q).symm⟩

/-- Every element of `CentralQuotient R` is `mk r c hc` when `centralRegular R` is nonempty. -/
theorem exists_mk_of_nonempty [h : Nonempty (centralRegular R)] (z : CentralQuotient R) :
    ∃ (r : R) (c : assocCenter R) (hc : c ∈ centralRegular R), z = mk r c hc :=
  Quotient.inductionOn z fun p ↦ ⟨p.val.1, p.val.2, raw_snd_mem h, rfl⟩

@[simp, grind =] theorem mk_mul_cancel_right (r : R) {c d : assocCenter R}
    (hc : c ∈ centralRegular R) (hd : d ∈ centralRegular R) :
    mk (r * (d : R)) (c * d) (mul_mem_centralRegular hc hd) = mk r c hc := by
  rw [mk_eq_mk_iff, MulMemClass.coe_mul, mul_coe_assocCenter_swap r d c,
    coe_assocCenter_right_assoc d r (c : R)]

@[simp, grind =] theorem mk_mul_cancel_left (r : R) {c d : assocCenter R}
    (hc : c ∈ centralRegular R) (hd : d ∈ centralRegular R) :
    mk ((d : R) * r) (d * c) (mul_mem_centralRegular hd hc) = mk r c hc := by
  rw [mk_eq_mk_iff, MulMemClass.coe_mul, coe_assocCenter_comm d r,
    coe_assocCenter_right_assoc c r (d : R)]

/-- Any two elements of `CentralQuotient R` share a common denominator in `centralRegular R`. -/
theorem exists_common_denom₂ [Nonempty (centralRegular R)] (z₁ z₂ : CentralQuotient R) :
    ∃ (r₁ r₂ : R) (d : assocCenter R) (hd : d ∈ centralRegular R),
      z₁ = mk r₁ d hd ∧ z₂ = mk r₂ d hd := by
  obtain ⟨a₁, c₁, hc₁, rfl⟩ := exists_mk_of_nonempty z₁
  obtain ⟨a₂, c₂, hc₂, rfl⟩ := exists_mk_of_nonempty z₂
  refine ⟨a₁ * (c₂ : R), a₂ * (c₁ : R), c₁ * c₂, mul_mem_centralRegular hc₁ hc₂,
    (mk_mul_cancel_right a₁ hc₁ hc₂).symm, ?_⟩
  rw [mk_eq_mk_iff, MulMemClass.coe_mul, ← coe_assocCenter_right_assoc c₂ a₂ (c₁ : R)]

/-- Any three elements of `CentralQuotient R` share a common denominator in `centralRegular R`. -/
theorem exists_common_denom₃ [Nonempty (centralRegular R)] (z₁ z₂ z₃ : CentralQuotient R) :
    ∃ (r₁ r₂ r₃ : R) (d : assocCenter R) (hd : d ∈ centralRegular R),
      z₁ = mk r₁ d hd ∧ z₂ = mk r₂ d hd ∧ z₃ = mk r₃ d hd := by
  obtain ⟨a₁, a₂, d₁₂, hd₁₂, rfl, rfl⟩ := exists_common_denom₂ z₁ z₂
  obtain ⟨a₃, c₃, hc₃, rfl⟩ := exists_mk_of_nonempty z₃
  refine ⟨a₁ * (c₃ : R), a₂ * (c₃ : R), a₃ * (d₁₂ : R), d₁₂ * c₃,
    mul_mem_centralRegular hd₁₂ hc₃, (mk_mul_cancel_right a₁ hd₁₂ hc₃).symm,
    (mk_mul_cancel_right a₂ hd₁₂ hc₃).symm, ?_⟩
  rw [mk_eq_mk_iff, MulMemClass.coe_mul, ← coe_assocCenter_right_assoc c₃ a₃ (d₁₂ : R)]

/-- Zero element of `CentralQuotient R`. -/
noncomputable instance instZero : Zero (CentralQuotient R) :=
  ⟨Quotient.mk (centralQuotientSetoid R) <| by
    classical exact if h : Nonempty (centralRegular R) then
      ⟨(0, (Classical.choice h).val), Or.inl (Classical.choice h).property⟩
    else ⟨(0, 0), Or.inr ⟨rfl, rfl, not_nonempty_iff.mp h⟩⟩⟩

/-- Multiplicative identity of `CentralQuotient R`. -/
noncomputable instance instOne : One (CentralQuotient R) :=
  ⟨Quotient.mk (centralQuotientSetoid R) <| by
    classical exact if h : Nonempty (centralRegular R) then
      ⟨(((Classical.choice h).val : R), (Classical.choice h).val), Or.inl
          (Classical.choice h).property⟩
    else ⟨(0, 0), Or.inr ⟨rfl, rfl, not_nonempty_iff.mp h⟩⟩⟩

/-- Negation on `CentralQuotient R`. -/
instance instNeg : Neg (CentralQuotient R) :=
  ⟨Quotient.map
    (fun p ↦ ⟨(-p.val.1, p.val.2), p.property.imp id fun ⟨h1, h2, he⟩ ↦ ⟨by rw [h1, neg_zero], h2,
        he⟩⟩)
    fun p p' (hp : p.val.1 * (p'.val.2 : R) = p'.val.1 * (p.val.2 : R)) ↦ by
      change (-p.val.1) * (p'.val.2 : R) = (-p'.val.1) * (p.val.2 : R); rw [neg_mul, neg_mul, hp]⟩

/-- Addition on `CentralQuotient R`. -/
instance instAdd : Add (CentralQuotient R) :=
  ⟨Quotient.map₂
    (fun p q ↦ ⟨(p.val.1 * (q.val.2 : R) + q.val.1 * (p.val.2 : R), p.val.2 * q.val.2), by
      rcases p.property with hp | ⟨hp1, hp2, he⟩
      · exact Or.inl (mul_mem_centralRegular hp
          (q.property.resolve_right fun ⟨_, _, he⟩ ↦ he.false ⟨p.val.2, hp⟩))
      · refine Or.inr ⟨?_, by rw [hp2, zero_mul], he⟩
        rw [hp1, hp2, ZeroMemClass.coe_zero, zero_mul, mul_zero, add_zero]⟩)
    fun p p' (hp : p.val.1 * (p'.val.2 : R) = p'.val.1 * (p.val.2 : R))
        q q' (hq : q.val.1 * (q'.val.2 : R) = q'.val.1 * (q.val.2 : R)) ↦ by
      change (p.val.1 * (q.val.2 : R) +
          q.val.1 * (p.val.2 : R)) * ((p'.val.2 * q'.val.2 : assocCenter R) : R) =
        (p'.val.1 * (q'.val.2 : R) +
            q'.val.1 * (p'.val.2 : R)) * ((p.val.2 * q.val.2 : assocCenter R) : R)
      rw [add_mul, add_mul]; congr 1
      · rw [mul_coe_mul, mul_left_comm q.val.2 p'.val.2 q'.val.2, ← mul_coe_mul, hp, mul_coe_mul,
          show p.val.2 * (q.val.2 * q'.val.2) = q'.val.2 * (p.val.2 * q.val.2) by
            simp only [mul_left_comm, mul_comm], ← mul_coe_mul]
      · rw [mul_coe_mul, show p.val.2 * (p'.val.2 * q'.val.2) = q'.val.2 * (p.val.2 * p'.val.2) by
            simp only [mul_left_comm, mul_comm], ← mul_coe_mul, hq, mul_coe_mul,
          show q.val.2 * (p.val.2 * p'.val.2) = p'.val.2 * (p.val.2 * q.val.2) by
            simp only [mul_left_comm, mul_comm], ← mul_coe_mul]⟩

/-- Multiplication on `CentralQuotient R`. -/
instance instMul : Mul (CentralQuotient R) :=
  ⟨Quotient.map₂
    (fun p q ↦ ⟨(p.val.1 * q.val.1, p.val.2 * q.val.2), by
      rcases p.property with hp | ⟨hp1, hp2, he⟩
      · exact Or.inl (mul_mem_centralRegular hp
          (q.property.resolve_right fun ⟨_, _, he⟩ ↦ he.false ⟨p.val.2, hp⟩))
      · exact Or.inr ⟨by rw [hp1, zero_mul], by rw [hp2, zero_mul], he⟩⟩)
    fun p p' (hp : p.val.1 * (p'.val.2 : R) = p'.val.1 * (p.val.2 : R))
        q q' (hq : q.val.1 * (q'.val.2 : R) = q'.val.1 * (q.val.2 : R)) ↦ by
      change (p.val.1 * q.val.1) * ((p'.val.2 * q'.val.2 : assocCenter R) : R) =
        (p'.val.1 * q'.val.1) * ((p.val.2 * q.val.2 : assocCenter R) : R)
      rw [← mul_mul_coe_assocCenter, hp, hq, mul_mul_coe_assocCenter]⟩

@[simp, grind =] theorem mk_zero (c : assocCenter R) (hc : c ∈ centralRegular R) :
    mk (0 : R) c hc = 0 := Quotient.sound <| by
  classical change (0 : R) * _ = _ * (c : R); split_ifs <;> simp only [zero_mul]

@[simp, grind =] theorem mk_eq_zero_iff {r : R} {c : assocCenter R} (hc : c ∈ centralRegular R) :
    mk r c hc = 0 ↔ r = 0 := by rw [← mk_zero c hc, mk_inj_left hc]

@[simp, grind =] theorem mk_self_eq_one (c : assocCenter R) (hc : c ∈ centralRegular R) :
    mk (c : R) c hc = 1 := Quotient.sound <| by
  classical
  have hne : Nonempty (centralRegular R) := ⟨⟨c, hc⟩⟩
  change (c : R) * _ = _ * (c : R); split_ifs
  exact coe_assocCenter_comm c ((Classical.choice hne).val : R)

@[simp, grind =] theorem mk_add (r₁ r₂ : R) {c₁ c₂ : assocCenter R}
    (hc₁ : c₁ ∈ centralRegular R) (hc₂ : c₂ ∈ centralRegular R) :
    mk r₁ c₁ hc₁ + mk r₂ c₂ hc₂ =
      mk (r₁ * (c₂ : R) + r₂ * (c₁ : R)) (c₁ * c₂) (mul_mem_centralRegular hc₁ hc₂) := rfl

/-- Addition of fractions sharing a common central regular denominator. -/
theorem mk_add_mk_same (r₁ r₂ : R) {d : assocCenter R} (hd : d ∈ centralRegular R) :
    mk r₁ d hd + mk r₂ d hd = mk (r₁ + r₂) d hd := by
  rw [mk_add, ← add_mul, mk_mul_cancel_right (r₁ + r₂) hd hd]

@[simp, grind =] theorem mk_neg (r : R) {c : assocCenter R} (hc : c ∈ centralRegular R) :
    -mk r c hc = mk (-r) c hc := rfl

@[simp, grind =] theorem mk_mul (r₁ r₂ : R) {c₁ c₂ : assocCenter R}
    (hc₁ : c₁ ∈ centralRegular R) (hc₂ : c₂ ∈ centralRegular R) :
    mk r₁ c₁ hc₁ * mk r₂ c₂ hc₂ = mk (r₁ * r₂) (c₁ * c₂) (mul_mem_centralRegular hc₁ hc₂) := rfl

end CentralQuotient

private lemma cq_eq {x y : CentralQuotient R}
    (h : ∀ [Nonempty (centralRegular R)], x = y) : x = y := by
  by_cases hne : Nonempty (centralRegular R)
  · exact @h hne
  · exact (CentralQuotient.subsingleton_of_isEmpty (not_nonempty_iff.mp hne)).elim x y

/-- Unital nonassociative ring structure on `CentralQuotient R`. -/
noncomputable instance instNonAssocRingCentralQuotient : NonAssocRing (CentralQuotient R) where
  add_assoc a b c := by
    apply cq_eq; intro; rcases CentralQuotient.exists_common_denom₃ a b c with
      ⟨r₁, r₂, r₃, d, hd, rfl, rfl, rfl⟩; simp only [CentralQuotient.mk_add_mk_same, add_assoc]
  zero_add a := by
    apply cq_eq; intro; rcases CentralQuotient.exists_mk_of_nonempty a with ⟨r, d, hd, rfl⟩
    rw [← CentralQuotient.mk_zero d hd, CentralQuotient.mk_add_mk_same, zero_add]
  add_zero a := by
    apply cq_eq; intro; rcases CentralQuotient.exists_mk_of_nonempty a with ⟨r, d, hd, rfl⟩
    rw [← CentralQuotient.mk_zero d hd, CentralQuotient.mk_add_mk_same, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    apply cq_eq; intro; rcases CentralQuotient.exists_mk_of_nonempty a with ⟨r, d, hd, rfl⟩
    rw [CentralQuotient.mk_neg, CentralQuotient.mk_add_mk_same, neg_add_cancel,
      CentralQuotient.mk_zero]
  add_comm a b := by
    apply cq_eq; intro; rcases CentralQuotient.exists_common_denom₂ a b with
      ⟨r₁, r₂, d, hd, rfl, rfl⟩; simp only [CentralQuotient.mk_add_mk_same, add_comm]
  left_distrib a b c := by
    apply cq_eq; intro; rcases CentralQuotient.exists_common_denom₃ a b c with
      ⟨r₁, r₂, r₃, d, hd, rfl, rfl, rfl⟩
    rw [CentralQuotient.mk_add_mk_same, CentralQuotient.mk_mul, left_distrib,
      ← CentralQuotient.mk_add_mk_same, ← CentralQuotient.mk_mul, ← CentralQuotient.mk_mul]
  right_distrib a b c := by
    apply cq_eq; intro; rcases CentralQuotient.exists_common_denom₃ a b c with
      ⟨r₁, r₂, r₃, d, hd, rfl, rfl, rfl⟩
    rw [CentralQuotient.mk_add_mk_same, CentralQuotient.mk_mul, right_distrib,
      ← CentralQuotient.mk_add_mk_same, ← CentralQuotient.mk_mul, ← CentralQuotient.mk_mul]
  zero_mul a := by
    apply cq_eq; intro; rcases CentralQuotient.exists_mk_of_nonempty a with ⟨r, d, hd, rfl⟩
    nth_rw 1 [← CentralQuotient.mk_zero d hd]
    rw [CentralQuotient.mk_mul, zero_mul, CentralQuotient.mk_zero]
  mul_zero a := by
    apply cq_eq; intro; rcases CentralQuotient.exists_mk_of_nonempty a with ⟨r, d, hd, rfl⟩
    nth_rw 1 [← CentralQuotient.mk_zero d hd]
    rw [CentralQuotient.mk_mul, mul_zero, CentralQuotient.mk_zero]
  one_mul a := by
    apply cq_eq; intro; rcases CentralQuotient.exists_mk_of_nonempty a with ⟨r, d, hd, rfl⟩
    rw [← CentralQuotient.mk_self_eq_one d hd, CentralQuotient.mk_mul,
      CentralQuotient.mk_mul_cancel_left r hd hd]
  mul_one a := by
    apply cq_eq; intro; rcases CentralQuotient.exists_mk_of_nonempty a with ⟨r, d, hd, rfl⟩
    rw [← CentralQuotient.mk_self_eq_one d hd, CentralQuotient.mk_mul,
      CentralQuotient.mk_mul_cancel_right r hd hd]

@[simp, grind =] theorem CentralQuotient.mk_sub (r₁ r₂ : R) {c₁ c₂ : assocCenter R}
    (hc₁ : c₁ ∈ centralRegular R) (hc₂ : c₂ ∈ centralRegular R) :
    CentralQuotient.mk r₁ c₁ hc₁ - CentralQuotient.mk r₂ c₂ hc₂ =
      CentralQuotient.mk (r₁ * (c₂ : R) - r₂ * (c₁ : R)) (c₁ * c₂)
        (mul_mem_centralRegular hc₁ hc₂) := by
  rw [sub_eq_add_neg, mk_neg, mk_add, neg_mul, ← sub_eq_add_neg]

/-- Underlying map of `toCentralQuotient R`. -/
noncomputable def toCentralQuotientFun (r : R) : CentralQuotient R :=
  Quotient.mk (centralQuotientSetoid R) <| by
    classical exact if h : Nonempty (centralRegular R) then
      ⟨(r * ((Classical.choice h).val : R), (Classical.choice h).val), Or.inl
          (Classical.choice h).property⟩
    else ⟨(0, 0), Or.inr ⟨rfl, rfl, not_nonempty_iff.mp h⟩⟩

private lemma toCentralQuotientFun_eq_mk_mul (r : R) {c : assocCenter R}
    (hc : c ∈ centralRegular R) :
    toCentralQuotientFun r = CentralQuotient.mk (r * (c : R)) c hc := Quotient.sound <| by
  classical
  have hne : Nonempty (centralRegular R) := ⟨⟨c, hc⟩⟩
  change _ * (c : R) = (r * (c : R)) * _; split_ifs
  exact mul_coe_assocCenter_swap r (Classical.choice hne).val c

variable (R) in
/-- Canonical non-unital ring homomorphism `R →ₙ+* CentralQuotient R`. -/
noncomputable def toCentralQuotient : R →ₙ+* CentralQuotient R where
  toFun := toCentralQuotientFun
  map_mul' r₁ r₂ := by
    apply cq_eq; intro ⟨c, hc⟩
    rw [toCentralQuotientFun_eq_mk_mul _ hc, toCentralQuotientFun_eq_mk_mul r₁ hc,
      toCentralQuotientFun_eq_mk_mul r₂ hc, CentralQuotient.mk_mul, mul_mul_coe_assocCenter,
      MulMemClass.coe_mul, ← coe_assocCenter_right_assoc,
      CentralQuotient.mk_mul_cancel_right _ hc hc]
  map_zero' := by
    apply cq_eq; intro ⟨c, hc⟩
    rw [toCentralQuotientFun_eq_mk_mul 0 hc, zero_mul, CentralQuotient.mk_zero]
  map_add' r₁ r₂ := by
    apply cq_eq; intro ⟨c, hc⟩
    rw [toCentralQuotientFun_eq_mk_mul _ hc, toCentralQuotientFun_eq_mk_mul r₁ hc,
      toCentralQuotientFun_eq_mk_mul r₂ hc, CentralQuotient.mk_add_mk_same, add_mul]

/-- For every `c ∈ centralRegular R`, `toCentralQuotient R r` equals
`CentralQuotient.mk (r * c) c hc`. -/
theorem toCentralQuotient_eq_mk_mul (r : R) {c : assocCenter R} (hc : c ∈ centralRegular R) :
    toCentralQuotient R r = CentralQuotient.mk (r * (c : R)) c hc :=
  toCentralQuotientFun_eq_mk_mul r hc

/-- When `centralRegular R` is nonempty, `toCentralQuotient R` is injective. -/
theorem toCentralQuotient_injective [h : Nonempty (centralRegular R)] :
    Function.Injective (toCentralQuotient R) := by
  obtain ⟨c, hc⟩ := h; intro r₁ r₂ heq
  rw [toCentralQuotient_eq_mk_mul r₁ hc, toCentralQuotient_eq_mk_mul r₂ hc,
    CentralQuotient.mk_inj_left hc] at heq
  exact mul_right_cancel_of_mem_centralRegular hc heq

end CentralQuotientConstruction

section UnitalToCentralQuotient
variable {R : Type*} [NonAssocRing R]

variable (R) in
@[simp, grind =] theorem toCentralQuotient_one : toCentralQuotient R (1 : R) = 1 := by
  by_cases h : Nonempty (centralRegular R)
  · obtain ⟨c, hc⟩ := h
    rw [toCentralQuotient_eq_mk_mul 1 hc, one_mul, CentralQuotient.mk_self_eq_one]
  · exact (CentralQuotient.subsingleton_of_isEmpty (not_nonempty_iff.mp h)).elim _ _

variable (R) in
/-- Canonical unital ring homomorphism `R →+* CentralQuotient R` when `R` is unital. -/
noncomputable def toCentralQuotientRingHom : R →+* CentralQuotient R :=
  { toCentralQuotient R with map_one' := toCentralQuotient_one R }

@[simp, grind =] theorem toCentralQuotientRingHom_apply (r : R) :
    toCentralQuotientRingHom R r = toCentralQuotient R r := rfl

/-- Over a nontrivial unital ring, `toCentralQuotient R r` is represented over `1`. -/
theorem toCentralQuotient_eq_mk_one [Nontrivial R] (r : R) :
    toCentralQuotient R r = CentralQuotient.mk r 1 one_mem_centralRegular := by
  simpa only [coe_one_assocCenter, mul_one] using
    toCentralQuotient_eq_mk_mul r (one_mem_centralRegular (R := R))

/-- Over a nontrivial unital ring, `toCentralQuotientRingHom R` is injective. -/
theorem toCentralQuotientRingHom_injective [Nontrivial R] :
    Function.Injective (toCentralQuotientRingHom R) := toCentralQuotient_injective

end UnitalToCentralQuotient

/-! ### 3. Central fraction ring, field structure, module action, and center identification -/

section CentralFractionRingConstruction
variable {R : Type*} [NonUnitalNonAssocRing R]

variable (R) in
/-- Raw fraction carrier for `CentralFractionRing R`, storing pairs `(a, c)` in `assocCenter R`. -/
abbrev CentralFractionRingRaw : Type _ :=
  {p : assocCenter R × assocCenter R //
    p.2 ∈ centralRegular R ∨ (p.1 = 0 ∧ p.2 = 0 ∧ IsEmpty (centralRegular R))}

/-- Inclusion of raw central fractions into `CentralQuotientRaw R`. -/
def rawFractionToQuotient (p : CentralFractionRingRaw R) : CentralQuotientRaw R :=
  ⟨((p.val.1 : R), p.val.2), p.property.imp id fun ⟨h1, h2, he⟩ ↦
    ⟨by rw [h1, ZeroMemClass.coe_zero], h2, he⟩⟩

private lemma centralFractionRel_iff_raw (p q : CentralFractionRingRaw R) :
    p.val.1 * q.val.2 = q.val.1 * p.val.2 ↔
      (centralQuotientSetoid R) (rawFractionToQuotient p) (rawFractionToQuotient q) :=
  Subtype.ext_iff

variable (R) in
/-- Setoid on `CentralFractionRingRaw R` with `(a₁, c₁) ≈ (a₂, c₂)` iff `a₁ * c₂ = a₂ * c₁`. -/
instance centralFractionRingSetoid : Setoid (CentralFractionRingRaw R) where
  r p q := p.val.1 * q.val.2 = q.val.1 * p.val.2
  iseqv := by
    refine ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun {p q s} hpq hqs ↦ ?_⟩
    exact (centralFractionRel_iff_raw p s).mpr <| (centralQuotientSetoid R).iseqv.trans
      ((centralFractionRel_iff_raw p q).mp hpq) ((centralFractionRel_iff_raw q s).mp hqs)

variable (R) in
/-- The **central fraction ring** of a nonassociative ring `R`. -/
def CentralFractionRing : Type _ := Quotient (centralFractionRingSetoid R)

namespace CentralFractionRing

/-- Formal fraction `a / c` in `CentralFractionRing R` with `a : assocCenter R` and
`c ∈ centralRegular R`. -/
def mk (a c : assocCenter R) (hc : c ∈ centralRegular R) : CentralFractionRing R :=
  Quotient.mk _ ⟨(a, c), Or.inl hc⟩

@[simp, grind =] theorem mk_eq_mk_iff {a₁ a₂ c₁ c₂ : assocCenter R}
    (hc₁ : c₁ ∈ centralRegular R) (hc₂ : c₂ ∈ centralRegular R) :
    mk a₁ c₁ hc₁ = mk a₂ c₂ hc₂ ↔ a₁ * c₂ = a₂ * c₁ := Quotient.eq

/-- Fractions in `CentralFractionRing R` over a common denominator agree iff numerators agree. -/
theorem mk_inj_left {a₁ a₂ c : assocCenter R} (hc : c ∈ centralRegular R) :
    mk a₁ c hc = mk a₂ c hc ↔ a₁ = a₂ :=
  (mk_eq_mk_iff hc hc).trans ⟨fun h ↦ Subtype.ext <| mul_right_cancel_of_mem_centralRegular hc <| by
    simpa only [MulMemClass.coe_mul] using congrArg Subtype.val h, fun h ↦ by rw [h]⟩

/-- Every element of `CentralFractionRing R` is `mk a c hc` when `centralRegular R` is nonempty. -/
theorem exists_mk_of_nonempty [h : Nonempty (centralRegular R)] (x : CentralFractionRing R) :
    ∃ (a c : assocCenter R) (hc : c ∈ centralRegular R), x = mk a c hc :=
  Quotient.inductionOn x fun p ↦
    ⟨p.val.1, p.val.2, p.property.resolve_right fun ⟨_, _, he⟩ ↦ not_isEmpty_of_nonempty _ he, rfl⟩

/-- Zero element of `CentralFractionRing R`. -/
noncomputable instance instZero : Zero (CentralFractionRing R) :=
  ⟨Quotient.mk (centralFractionRingSetoid R) <| by
    classical exact if h : Nonempty (centralRegular R) then
      ⟨(0, (Classical.choice h).val), Or.inl (Classical.choice h).property⟩
    else ⟨(0, 0), Or.inr ⟨rfl, rfl, not_nonempty_iff.mp h⟩⟩⟩

/-- Multiplicative identity of `CentralFractionRing R`. -/
noncomputable instance instOne : One (CentralFractionRing R) :=
  ⟨Quotient.mk (centralFractionRingSetoid R) <| by
    classical exact if h : Nonempty (centralRegular R) then
      ⟨((Classical.choice h).val, (Classical.choice h).val), Or.inl (Classical.choice h).property⟩
    else ⟨(0, 0), Or.inr ⟨rfl, rfl, not_nonempty_iff.mp h⟩⟩⟩

/-- Negation on `CentralFractionRing R`. -/
instance instNeg : Neg (CentralFractionRing R) :=
  ⟨Quotient.map
    (fun p ↦ ⟨(-p.val.1, p.val.2), p.property.imp id fun ⟨h1, h2, he⟩ ↦ ⟨by rw [h1, neg_zero], h2,
        he⟩⟩)
    fun p p' (hp : p.val.1 * p'.val.2 = p'.val.1 * p.val.2) ↦ by
      change (-p.val.1) * p'.val.2 = (-p'.val.1) * p.val.2; rw [neg_mul, neg_mul, hp]⟩

/-- Addition on `CentralFractionRing R`. -/
instance instAdd : Add (CentralFractionRing R) :=
  ⟨Quotient.map₂
    (fun p q ↦ ⟨(p.val.1 * q.val.2 + q.val.1 * p.val.2, p.val.2 * q.val.2), by
      rcases p.property with hp | ⟨hp1, hp2, he⟩
      · exact Or.inl (mul_mem_centralRegular hp
          (q.property.resolve_right fun ⟨_, _, he⟩ ↦ he.false ⟨p.val.2, hp⟩))
      · rcases q.property with hq | ⟨hq1, _, _⟩
        · exact False.elim (he.false ⟨q.val.2, hq⟩)
        · exact Or.inr ⟨by rw [hp1, hq1, zero_mul, zero_mul, add_zero], by rw [hp2, zero_mul], he⟩⟩)
    fun p p' (hp : p.val.1 * p'.val.2 = p'.val.1 * p.val.2) q q' (hq : q.val.1 * q'.val.2 =
        q'.val.1 * q.val.2) ↦ by
      change (p.val.1 * q.val.2 + q.val.1 * p.val.2) * (p'.val.2 * q'.val.2) =
        (p'.val.1 * q'.val.2 + q'.val.1 * p'.val.2) * (p.val.2 * q.val.2)
      rw [add_mul, add_mul]; congr 1
      · rw [show p.val.1 * q.val.2 * (p'.val.2 * q'.val.2) =
          p.val.1 * p'.val.2 * (q.val.2 * q'.val.2) by
          simp only [mul_left_comm, mul_comm], hp]; simp only [mul_left_comm, mul_comm]
      · rw [show q.val.1 * p.val.2 * (p'.val.2 * q'.val.2) =
          q.val.1 * q'.val.2 * (p.val.2 * p'.val.2) by
          simp only [mul_left_comm, mul_comm], hq]; simp only [mul_left_comm, mul_comm]⟩

/-- Multiplication on `CentralFractionRing R`. -/
instance instMul : Mul (CentralFractionRing R) :=
  ⟨Quotient.map₂
    (fun p q ↦ ⟨(p.val.1 * q.val.1, p.val.2 * q.val.2), by
      rcases p.property with hp | ⟨hp1, hp2, he⟩
      · exact Or.inl (mul_mem_centralRegular hp
          (q.property.resolve_right fun ⟨_, _, he⟩ ↦ he.false ⟨p.val.2, hp⟩))
      · exact Or.inr ⟨by rw [hp1, zero_mul], by rw [hp2, zero_mul], he⟩⟩)
    fun p p' (hp : p.val.1 * p'.val.2 = p'.val.1 * p.val.2) q q' (hq : q.val.1 * q'.val.2 =
        q'.val.1 * q.val.2) ↦ by
      change (p.val.1 * q.val.1) * (p'.val.2 * q'.val.2) =
          (p'.val.1 * q'.val.1) * (p.val.2 * q.val.2)
      rw [show p.val.1 * q.val.1 * (p'.val.2 * q'.val.2) =
          p.val.1 * p'.val.2 * (q.val.1 * q'.val.2) by
        simp only [mul_left_comm, mul_comm], hp, hq]; simp only [mul_left_comm, mul_comm]⟩

end CentralFractionRing

/-- Underlying injection from `CentralFractionRing R` into `CentralQuotient R`. -/
def centralFractionToQuotientFun (x : CentralFractionRing R) : CentralQuotient R :=
  Quotient.map rawFractionToQuotient (fun p q h ↦ by exact (centralFractionRel_iff_raw p q).mp h) x

private lemma cf_inj : Function.Injective (centralFractionToQuotientFun (R := R)) :=
  Quotient.ind₂ fun p q h ↦ Quotient.sound ((centralFractionRel_iff_raw p q).mpr (Quotient.exact h))

private lemma cf_zero : centralFractionToQuotientFun (0 : CentralFractionRing R) = 0 :=
  congrArg (Quotient.mk _) (by classical split_ifs <;> rfl)

private lemma cf_one : centralFractionToQuotientFun (1 : CentralFractionRing R) = 1 :=
  congrArg (Quotient.mk _) (by classical split_ifs <;> rfl)

private lemma cf_add (x y : CentralFractionRing R) :
    centralFractionToQuotientFun (x + y) =
      centralFractionToQuotientFun x + centralFractionToQuotientFun y :=
  Quotient.inductionOn₂ x y fun _ _ ↦ rfl

private lemma cf_neg (x : CentralFractionRing R) :
    centralFractionToQuotientFun (-x) = -centralFractionToQuotientFun x :=
  Quotient.inductionOn x fun _ ↦ rfl

private lemma cf_mul (x y : CentralFractionRing R) :
    centralFractionToQuotientFun (x * y) =
      centralFractionToQuotientFun x * centralFractionToQuotientFun y :=
  Quotient.inductionOn₂ x y fun _ _ ↦ rfl

/-- Commutative unital ring structure on `CentralFractionRing R`. -/
noncomputable instance instCommRingCentralFractionRing : CommRing (CentralFractionRing R) where
  add_assoc a b c := by apply cf_inj; simp only [cf_add, add_assoc]
  zero_add a := by apply cf_inj; rw [cf_add, cf_zero, zero_add]
  add_zero a := by apply cf_inj; rw [cf_add, cf_zero, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply cf_inj; rw [cf_add, cf_neg, cf_zero, neg_add_cancel]
  add_comm a b := by apply cf_inj; rw [cf_add, cf_add, add_comm]
  left_distrib a b c := by apply cf_inj; simp only [cf_mul, cf_add, left_distrib]
  right_distrib a b c := by apply cf_inj; simp only [cf_mul, cf_add, right_distrib]
  zero_mul a := by apply cf_inj; rw [cf_mul, cf_zero, zero_mul]
  mul_zero a := by apply cf_inj; rw [cf_mul, cf_zero, mul_zero]
  one_mul a := by apply cf_inj; rw [cf_mul, cf_one, one_mul]
  mul_one a := by apply cf_inj; rw [cf_mul, cf_one, mul_one]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun p q s ↦ Quotient.sound <| by
    change p.val.1 * q.val.1 * s.val.1 * (p.val.2 * (q.val.2 * s.val.2)) =
      p.val.1 * (q.val.1 * s.val.1) * (p.val.2 * q.val.2 * s.val.2)
    rw [mul_assoc p.val.1 q.val.1 s.val.1, mul_assoc p.val.2 q.val.2 s.val.2]
  mul_comm a b := Quotient.inductionOn₂ a b fun p q ↦ Quotient.sound <| by
    change p.val.1 * q.val.1 * (q.val.2 * p.val.2) = q.val.1 * p.val.1 * (p.val.2 * q.val.2)
    rw [mul_comm p.val.1 q.val.1, mul_comm q.val.2 p.val.2]

variable (R) in
/-- Canonical injective unital ring homomorphism `CentralFractionRing R →+* CentralQuotient R`. -/
noncomputable def centralFractionToQuotient : CentralFractionRing R →+* CentralQuotient R :=
  { toFun := centralFractionToQuotientFun, map_one' := by exact cf_one,
    map_mul' := by exact cf_mul, map_zero' := by exact cf_zero, map_add' := by exact cf_add }

/-- `centralFractionToQuotient R` is unconditionally injective. -/
theorem centralFractionToQuotient_injective :
    Function.Injective (centralFractionToQuotient R) := cf_inj

namespace CentralFractionRing

@[simp, grind =] theorem centralFractionToQuotient_mk (a c : assocCenter R)
    (hc : c ∈ centralRegular R) :
    centralFractionToQuotient R (mk a c hc) = CentralQuotient.mk (a : R) c hc := rfl

/-- When `centralRegular R` is empty, `CentralFractionRing R` is a `Subsingleton`. -/
theorem subsingleton_of_isEmpty (he : IsEmpty (centralRegular R)) :
    Subsingleton (CentralFractionRing R) := by
  have := CentralQuotient.subsingleton_of_isEmpty he
  exact centralFractionToQuotient_injective.subsingleton

@[simp, grind =] theorem mk_zero (c : assocCenter R) (hc : c ∈ centralRegular R) :
    mk 0 c hc = 0 := centralFractionToQuotient_injective <| by
  rw [centralFractionToQuotient_mk, ZeroMemClass.coe_zero, CentralQuotient.mk_zero, map_zero]

@[simp, grind =] theorem mk_eq_zero_iff {a c : assocCenter R} (hc : c ∈ centralRegular R) :
    mk a c hc = 0 ↔ a = 0 := by rw [← mk_zero c hc, mk_inj_left hc]

@[simp, grind =] theorem mk_self_eq_one (c : assocCenter R) (hc : c ∈ centralRegular R) :
    mk c c hc = 1 := centralFractionToQuotient_injective <| by
  rw [centralFractionToQuotient_mk, CentralQuotient.mk_self_eq_one, map_one]

@[simp, grind =] theorem mk_add (a₁ a₂ c₁ c₂ : assocCenter R)
    (hc₁ : c₁ ∈ centralRegular R) (hc₂ : c₂ ∈ centralRegular R) :
    mk a₁ c₁ hc₁ + mk a₂ c₂ hc₂ =
      mk (a₁ * c₂ + a₂ * c₁) (c₁ * c₂) (mul_mem_centralRegular hc₁ hc₂) := rfl

@[simp, grind =] theorem mk_neg (a c : assocCenter R) (hc : c ∈ centralRegular R) :
    -mk a c hc = mk (-a) c hc := rfl

@[simp, grind =] theorem mk_sub (a₁ a₂ c₁ c₂ : assocCenter R)
    (hc₁ : c₁ ∈ centralRegular R) (hc₂ : c₂ ∈ centralRegular R) :
    mk a₁ c₁ hc₁ - mk a₂ c₂ hc₂ =
      mk (a₁ * c₂ - a₂ * c₁) (c₁ * c₂) (mul_mem_centralRegular hc₁ hc₂) := by
  rw [sub_eq_add_neg, mk_neg, mk_add, neg_mul, ← sub_eq_add_neg]

@[simp, grind =] theorem mk_mul (a₁ a₂ c₁ c₂ : assocCenter R)
    (hc₁ : c₁ ∈ centralRegular R) (hc₂ : c₂ ∈ centralRegular R) :
    mk a₁ c₁ hc₁ * mk a₂ c₂ hc₂ = mk (a₁ * a₂) (c₁ * c₂) (mul_mem_centralRegular hc₁ hc₂) := rfl

@[simp, grind =] theorem mk_mul_cancel_right (a : assocCenter R) {c d : assocCenter R}
    (hc : c ∈ centralRegular R) (hd : d ∈ centralRegular R) :
    mk (a * d) (c * d) (mul_mem_centralRegular hc hd) = mk a c hc :=
  centralFractionToQuotient_injective <| by
    rw [centralFractionToQuotient_mk, MulMemClass.coe_mul,
      CentralQuotient.mk_mul_cancel_right (a : R) hc hd, centralFractionToQuotient_mk]

@[simp, grind =] theorem mk_mul_cancel_left (a : assocCenter R) {c d : assocCenter R}
    (hc : c ∈ centralRegular R) (hd : d ∈ centralRegular R) :
    mk (d * a) (d * c) (mul_mem_centralRegular hd hc) = mk a c hc :=
  centralFractionToQuotient_injective <| by
    rw [centralFractionToQuotient_mk, MulMemClass.coe_mul,
      CentralQuotient.mk_mul_cancel_left (a : R) hc hd, centralFractionToQuotient_mk]

end CentralFractionRing

/-- Underlying map of `toCentralFractionRing R`. -/
noncomputable def toCentralFractionRingFun (a : assocCenter R) : CentralFractionRing R :=
  Quotient.mk (centralFractionRingSetoid R) <| by
    classical exact if h : Nonempty (centralRegular R) then
      ⟨(a * (Classical.choice h).val, (Classical.choice h).val), Or.inl
          (Classical.choice h).property⟩
    else ⟨(0, 0), Or.inr ⟨rfl, rfl, not_nonempty_iff.mp h⟩⟩

private lemma cf_toCentralFractionRingFun (a : assocCenter R) :
    centralFractionToQuotient R (toCentralFractionRingFun a) = toCentralQuotient R (a : R) :=
  congrArg (Quotient.mk _) (by classical split_ifs <;> rfl)

variable (R) in
/-- Canonical non-unital ring homomorphism `assocCenter R →ₙ+* CentralFractionRing R`. -/
noncomputable def toCentralFractionRing : assocCenter R →ₙ+* CentralFractionRing R where
  toFun := toCentralFractionRingFun
  map_mul' a b := centralFractionToQuotient_injective <| by
    rw [map_mul, cf_toCentralFractionRingFun, cf_toCentralFractionRingFun,
      cf_toCentralFractionRingFun, MulMemClass.coe_mul, map_mul]
  map_zero' := centralFractionToQuotient_injective <| by
    rw [map_zero, cf_toCentralFractionRingFun, ZeroMemClass.coe_zero, map_zero]
  map_add' a b := centralFractionToQuotient_injective <| by
    rw [map_add, cf_toCentralFractionRingFun, cf_toCentralFractionRingFun,
      cf_toCentralFractionRingFun, AddMemClass.coe_add, map_add]

@[simp, grind =] theorem centralFractionToQuotient_toCentralFractionRing (a : assocCenter R) :
    centralFractionToQuotient R (toCentralFractionRing R a) = toCentralQuotient R (a : R) :=
  cf_toCentralFractionRingFun a

/-- For every `c ∈ centralRegular R`, `toCentralFractionRing R a` equals
`CentralFractionRing.mk (a * c) c hc`. -/
theorem toCentralFractionRing_eq_mk_mul (a : assocCenter R) {c : assocCenter R}
    (hc : c ∈ centralRegular R) :
    toCentralFractionRing R a = CentralFractionRing.mk (a * c) c hc :=
  centralFractionToQuotient_injective <| by
    rw [centralFractionToQuotient_toCentralFractionRing,
      CentralFractionRing.centralFractionToQuotient_mk, MulMemClass.coe_mul,
      toCentralQuotient_eq_mk_mul]

/-- When `centralRegular R` is nonempty, `toCentralFractionRing R` is injective. -/
theorem toCentralFractionRing_injective [Nonempty (centralRegular R)] :
    Function.Injective (toCentralFractionRing R) := fun _ _ hab ↦
  Subtype.ext <| toCentralQuotient_injective <| by
    rw [← centralFractionToQuotient_toCentralFractionRing,
      ← centralFractionToQuotient_toCentralFractionRing, hab]

private lemma eq_zero_of_mul_centralRegular {a c : assocCenter R} (hc : c ∈ centralRegular R)
    (h : a * c = 0) : a = 0 :=
  Subtype.ext <| (mul_right_eq_zero_iff_of_mem_centralRegular hc).mp <| by
    simpa only [MulMemClass.coe_mul, ZeroMemClass.coe_zero] using congrArg Subtype.val h

section FieldStructure
variable [NoZeroDivisors R] [Nontrivial (assocCenter R)]

/-- Inversion on `CentralFractionRing R` under `[NoZeroDivisors R] [Nontrivial (assocCenter R)]`. -/
noncomputable instance instInvCentralFractionRing : Inv (CentralFractionRing R) :=
  ⟨Quotient.map
    (fun p : CentralFractionRingRaw R ↦ by
      classical exact if ha : p.val.1 = 0 then
        ⟨(0, (Classical.choice (inferInstance : Nonempty (centralRegular R))).val),
          Or.inl (Classical.choice (inferInstance : Nonempty (centralRegular R))).property⟩
      else ⟨(p.val.2, p.val.1), Or.inl (mem_centralRegular_iff_ne_zero.mpr ha)⟩)
    fun p q (hpq : p.val.1 * q.val.2 = q.val.1 * p.val.2) ↦ by
      classical
      have hp2 := p.property.resolve_right fun ⟨_, _, he⟩ ↦ not_isEmpty_of_nonempty _ he
      have hq2 := q.property.resolve_right fun ⟨_, _, he⟩ ↦ not_isEmpty_of_nonempty _ he
      split_ifs with hp0 hq0 hq0
      · exact Setoid.refl _
      · exact False.elim (hq0 (eq_zero_of_mul_centralRegular hp2 (by rw [← hpq, hp0, zero_mul])))
      · exact False.elim (hp0 (eq_zero_of_mul_centralRegular hq2 (by rw [hpq, hq0, zero_mul])))
      · change p.val.2 * q.val.1 =
          q.val.2 * p.val.1; rw [mul_comm p.val.2 q.val.1, mul_comm q.val.2 p.val.1, hpq]⟩

@[simp, grind =] theorem CentralFractionRing.inv_mk_of_ne_zero {a c : assocCenter R}
    (hc : c ∈ centralRegular R) (ha : a ≠ 0) :
    (CentralFractionRing.mk a c hc)⁻¹ =
      CentralFractionRing.mk c a (mem_centralRegular_iff_ne_zero.mpr ha) := by
  classical
  change Quotient.map _ _ (Quotient.mk (centralFractionRingSetoid R) ⟨(a, c), Or.inl hc⟩) =
    Quotient.mk (centralFractionRingSetoid R) _
  rw [Quotient.map_mk]; dsimp only; split_ifs with h0
  · exact False.elim (ha h0)
  · rfl

/-- Diamond-free `Field` structure on `CentralFractionRing R` when `R` has no zero divisors and
`assocCenter R` is nontrivial, extending `instCommRingCentralFractionRing` definitionally. -/
noncomputable instance instFieldCentralFractionRing : Field (CentralFractionRing R) where
  __ := instCommRingCentralFractionRing
  exists_pair_ne := by
    obtain ⟨c, hc⟩ := (inferInstance : Nonempty (centralRegular R))
    refine ⟨0, 1, fun h01 ↦ ne_zero_of_mem_centralRegular hc ?_⟩
    rwa [← CentralFractionRing.mk_self_eq_one c hc, eq_comm,
      CentralFractionRing.mk_eq_zero_iff hc] at h01
  mul_inv_cancel x hx := by
    obtain ⟨a, c, hc, rfl⟩ := CentralFractionRing.exists_mk_of_nonempty x
    have ha : a ≠ 0 := fun ha0 ↦ hx ((CentralFractionRing.mk_eq_zero_iff hc).mpr ha0)
    rw [CentralFractionRing.inv_mk_of_ne_zero hc ha, CentralFractionRing.mk_mul,
      mul_comm a c, CentralFractionRing.mk_self_eq_one]
  inv_zero := by
    classical
    obtain ⟨c, hc⟩ := (inferInstance : Nonempty (centralRegular R))
    rw [← CentralFractionRing.mk_zero c hc]
    change Quotient.map _ _ (Quotient.mk (centralFractionRingSetoid R) ⟨(0, c), Or.inl hc⟩) = _
    rw [Quotient.map_mk]; dsimp only; split_ifs with h0
    · exact Quotient.sound (by change (0 : assocCenter R) * c = 0 * _; simp only [zero_mul])
    · exact False.elim (h0 rfl)
  nnqsmul := _
  qsmul := _

/-- Over a ring without zero divisors with nontrivial center, `CentralFractionRing R` is a field. -/
theorem isField_centralFractionRing : IsField (CentralFractionRing R) :=
  Field.toIsField (CentralFractionRing R)

end FieldStructure

/-! ### Scalar module action, center identification, and `FractionRing` equivalence -/

private lemma centralFractionToQuotient_mem_assocCenter (x : CentralFractionRing R) :
    centralFractionToQuotient R x ∈ assocCenter (CentralQuotient R) := by
  by_cases h : Nonempty (centralRegular R)
  · obtain ⟨a, c, hc, rfl⟩ := CentralFractionRing.exists_mk_of_nonempty x
    rw [CentralFractionRing.centralFractionToQuotient_mk, mem_assocCenter_iff, mem_nucleus_iff,
      mem_leftNucleus_iff_mul_assoc, mem_middleNucleus_iff_mul_assoc,
      mem_rightNucleus_iff_mul_assoc]
    refine ⟨⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩, fun u ↦ ?_⟩
    · obtain ⟨r₁, r₂, d, hd, rfl, rfl⟩ := CentralQuotient.exists_common_denom₂ u v
      simp only [CentralQuotient.mk_mul, coe_assocCenter_left_assoc a r₁ r₂, mul_assoc c d d]
    · obtain ⟨r₁, r₂, d, hd, rfl, rfl⟩ := CentralQuotient.exists_common_denom₂ u v
      simp only [CentralQuotient.mk_mul, coe_assocCenter_mid_assoc a r₁ r₂, mul_assoc d c d]
    · obtain ⟨r₁, r₂, d, hd, rfl, rfl⟩ := CentralQuotient.exists_common_denom₂ u v
      simp only [CentralQuotient.mk_mul, coe_assocCenter_right_assoc a r₁ r₂, mul_assoc d d c]
    · obtain ⟨r, d, hd, rfl⟩ := CentralQuotient.exists_mk_of_nonempty u
      simp only [CentralQuotient.mk_mul, coe_assocCenter_comm a r, mul_comm c d]
  · rw [(CentralQuotient.subsingleton_of_isEmpty (not_nonempty_iff.mp h)).elim
      (centralFractionToQuotient R x) 0]; exact zero_mem _

/-- Scalar multiplication of `CentralFractionRing R` on `CentralQuotient R`. -/
noncomputable instance instSMulCentralFractionRingCentralQuotient :
    SMul (CentralFractionRing R) (CentralQuotient R) :=
  ⟨fun x z ↦ centralFractionToQuotient R x * z⟩

/-- Scalar multiplication on `CentralQuotient R` via `centralFractionToQuotient R`. -/
theorem CentralQuotient.smul_def (x : CentralFractionRing R) (z : CentralQuotient R) :
    x • z = centralFractionToQuotient R x * z := rfl

@[simp, grind =] theorem CentralQuotient.mk_smul_mk (a c : assocCenter R)
    (hc : c ∈ centralRegular R) (r : R) (d : assocCenter R) (hd : d ∈ centralRegular R) :
    CentralFractionRing.mk a c hc • CentralQuotient.mk r d hd =
      CentralQuotient.mk ((a : R) * r) (c * d) (mul_mem_centralRegular hc hd) := rfl

/-- Canonical `CentralFractionRing R`-module structure on `CentralQuotient R`. -/
noncomputable instance instModuleCentralFractionRingCentralQuotient :
    Module (CentralFractionRing R) (CentralQuotient R) where
  one_smul z := by rw [CentralQuotient.smul_def, map_one, one_mul]
  mul_smul x y z := by
    have hxc := (mem_assocCenter_iff.mp (centralFractionToQuotient_mem_assocCenter x)).1
    have hx := mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp hxc).1
    simpa only [CentralQuotient.smul_def, map_mul] using hx (centralFractionToQuotient R y) z
  smul_zero x := mul_zero _
  smul_add x y z := left_distrib _ y z
  add_smul x y z := by simp only [CentralQuotient.smul_def, map_add, right_distrib]
  zero_smul z := by rw [CentralQuotient.smul_def, map_zero, zero_mul]

/-- Left scalar-tower compatibility of `CentralFractionRing R` acting on `CentralQuotient R`. -/
instance instIsScalarTowerCentralFractionRing :
    IsScalarTower (CentralFractionRing R) (CentralQuotient R) (CentralQuotient R) where
  smul_assoc x y z := by
    have hxc := (mem_assocCenter_iff.mp (centralFractionToQuotient_mem_assocCenter x)).1
    exact mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp hxc).1 y z

/-- Right scalar-commutativity of `CentralFractionRing R` acting on `CentralQuotient R`. -/
instance instSMulCommClassCentralFractionRing :
    SMulCommClass (CentralFractionRing R) (CentralQuotient R) (CentralQuotient R) where
  smul_comm x y z := by
    have hxc := mem_assocCenter_iff.mp (centralFractionToQuotient_mem_assocCenter x)
    have hxm := mem_middleNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp hxc.1).2.1
    simp only [CentralQuotient.smul_def, smul_eq_mul]
    rw [← mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp hxc.1).1 y z, hxc.2 y, hxm]

/-- Every scalar multiple `x • 1` lies in `assocCenter (CentralQuotient R)`. -/
theorem smul_one_mem_assocCenter (x : CentralFractionRing R) :
    x • (1 : CentralQuotient R) ∈ assocCenter (CentralQuotient R) := by
  rw [CentralQuotient.smul_def, mul_one]; exact centralFractionToQuotient_mem_assocCenter x

private lemma numerator_mem_assocCenter_of_mk_mem {a : R} {c : assocCenter R}
    (hc : c ∈ centralRegular R)
    (hw : CentralQuotient.mk a c hc ∈ assocCenter (CentralQuotient R)) : a ∈ assocCenter R := by
  rw [mem_assocCenter_iff, mem_nucleus_iff, mem_leftNucleus_iff_mul_assoc,
    mem_middleNucleus_iff_mul_assoc, mem_rightNucleus_iff_mul_assoc] at hw ⊢
  obtain ⟨⟨hl, hm, hr⟩, hcomm⟩ := hw
  have hc2 := mul_mem_centralRegular hc hc; have hc3 := mul_mem_centralRegular hc2 hc
  have cancel3 {u v : R} (h : CentralQuotient.mk u (c * c * c) hc3 =
      CentralQuotient.mk v (c * (c * c)) (mul_mem_centralRegular hc hc2)) : u = v := by
    simp only [← mul_assoc c c c] at h; exact (CentralQuotient.mk_inj_left hc3).mp h
  refine ⟨⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
  · have h := hl (toCentralQuotient R x) (toCentralQuotient R y)
    simp only [toCentralQuotient_eq_mk_mul _ hc, CentralQuotient.mk_mul] at h
    have heq := cancel3 h
    rw [mul_coe_assocCenter_right a x c, mul_mul_coe_assocCenter (a * x) y c c,
      mul_mul_coe_assocCenter x y c c, mul_coe_assocCenter_right a (x * y) (c * c)] at heq
    exact mul_right_cancel_of_mem_centralRegular hc2 heq
  · have h := hm (toCentralQuotient R x) (toCentralQuotient R y)
    simp only [toCentralQuotient_eq_mk_mul _ hc, CentralQuotient.mk_mul] at h
    have heq := cancel3 h
    rw [mul_coe_assocCenter_left x a c, mul_mul_coe_assocCenter (x * a) y c c,
      mul_coe_assocCenter_right a y c, mul_mul_coe_assocCenter x (a * y) c c] at heq
    exact mul_right_cancel_of_mem_centralRegular hc2 heq
  · have h := hr (toCentralQuotient R x) (toCentralQuotient R y)
    simp only [toCentralQuotient_eq_mk_mul _ hc, CentralQuotient.mk_mul] at h
    have heq := cancel3 h
    rw [mul_mul_coe_assocCenter x y c c, mul_coe_assocCenter_left (x * y) a (c * c),
      mul_coe_assocCenter_left y a c, mul_mul_coe_assocCenter x (y * a) c c] at heq
    exact mul_right_cancel_of_mem_centralRegular hc2 heq
  · have h := hcomm (toCentralQuotient R x)
    rw [toCentralQuotient_eq_mk_mul x hc, CentralQuotient.mk_mul, CentralQuotient.mk_mul] at h
    have heq := (CentralQuotient.mk_inj_left hc2).mp h
    rw [mul_coe_assocCenter_right a x c, mul_coe_assocCenter_left x a c] at heq
    exact mul_right_cancel_of_mem_centralRegular hc heq

variable (R) in
/-- **Center Identification Theorem**: canonical ring isomorphism
`CentralFractionRing R ≃+* assocCenter (CentralQuotient R)` sending `x ↦ ⟨x • 1, ...⟩`. -/
noncomputable def assocCenterCentralQuotientEquiv :
    CentralFractionRing R ≃+* assocCenter (CentralQuotient R) :=
  RingEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨x • 1, smul_one_mem_assocCenter x⟩
       map_one' := Subtype.ext (one_smul _ _)
       map_mul' := fun x y ↦ Subtype.ext <| by
         simp only [CentralQuotient.smul_def, mul_one, map_mul, MulMemClass.coe_mul]
       map_zero' := Subtype.ext (zero_smul _ _)
       map_add' := fun x y ↦ Subtype.ext (add_smul x y 1) } :
      CentralFractionRing R →+* assocCenter (CentralQuotient R))
    ⟨fun x y h ↦ centralFractionToQuotient_injective <| by
        simpa only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          CentralQuotient.smul_def, mul_one] using congrArg Subtype.val h,
      fun w ↦ by
        by_cases h : Nonempty (centralRegular R)
        · obtain ⟨a, c, hc, hw⟩ := CentralQuotient.exists_mk_of_nonempty w.val
          refine ⟨CentralFractionRing.mk ⟨a, numerator_mem_assocCenter_of_mk_mem hc
              (hw ▸ w.property)⟩
            c hc, Subtype.ext ?_⟩
          simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CentralQuotient.smul_def,
            mul_one, CentralFractionRing.centralFractionToQuotient_mk, hw]
        · exact ⟨0, Subtype.ext
            ((CentralQuotient.subsingleton_of_isEmpty (not_nonempty_iff.mp h)).elim _ _)⟩⟩

@[simp, grind =] theorem coe_assocCenterCentralQuotientEquiv_apply (x : CentralFractionRing R) :
    ((assocCenterCentralQuotientEquiv R x) : CentralQuotient R) = x • 1 := rfl

@[simp, grind =] theorem assocCenterCentralQuotientEquiv_symm_smul_one (x : CentralFractionRing R) :
    (assocCenterCentralQuotientEquiv R).symm ⟨x • 1, smul_one_mem_assocCenter x⟩ = x :=
  (assocCenterCentralQuotientEquiv R).symm_apply_apply x

/-- Over a ring without zero divisors with nontrivial center, `assocCenter (CentralQuotient R)` is
a field. -/
theorem isField_assocCenter_centralQuotient [NoZeroDivisors R] [Nontrivial (assocCenter R)] :
    IsField (assocCenter (CentralQuotient R)) :=
  (assocCenterCentralQuotientEquiv R).toMulEquiv.isField_congr.mp isField_centralFractionRing

end CentralFractionRingConstruction

section UnitalCentralFractionRing
variable {R : Type*} [NonAssocRing R]

variable (R) in
@[simp, grind =] theorem toCentralFractionRing_one :
    toCentralFractionRing R (1 : assocCenter R) = 1 :=
  centralFractionToQuotient_injective <| by
    rw [centralFractionToQuotient_toCentralFractionRing, coe_one_assocCenter,
      toCentralQuotient_one, map_one]

variable (R) in
/-- Canonical unital ring homomorphism `assocCenter R →+* CentralFractionRing R` when `R` is
unital. -/
noncomputable def toCentralFractionRingRingHom : assocCenter R →+* CentralFractionRing R :=
  { toCentralFractionRing R with map_one' := toCentralFractionRing_one R }

/-- Canonical `assocCenter R`-algebra structure on `CentralFractionRing R` when `R` is unital. -/
noncomputable instance instAlgebraAssocCenterCentralFractionRing :
    Algebra (assocCenter R) (CentralFractionRing R) :=
  RingHom.toAlgebra (toCentralFractionRingRingHom R)

@[simp, grind =] theorem toCentralFractionRingRingHom_apply (a : assocCenter R) :
    toCentralFractionRingRingHom R a = toCentralFractionRing R a := rfl

@[simp, grind =] theorem algebraMap_assocCenter_centralFractionRing_apply (a : assocCenter R) :
    algebraMap (assocCenter R) (CentralFractionRing R) a = toCentralFractionRing R a := rfl

/-- Over a nontrivial unital ring, `toCentralFractionRing R a` is represented over `1`. -/
theorem toCentralFractionRing_eq_mk_one [Nontrivial R] (a : assocCenter R) :
    toCentralFractionRing R a = CentralFractionRing.mk a 1 one_mem_centralRegular := by
  simpa only [mul_one] using toCentralFractionRing_eq_mk_mul a (one_mem_centralRegular (R := R))

end UnitalCentralFractionRing

section FractionRingBridge
variable (R : Type*) [NonAssocRing R] [NoZeroDivisors R] [Nontrivial R]

/-- Over a nontrivial unital ring without zero divisors, `assocCenter R` acts faithfully on
`CentralFractionRing R`. -/
instance instFaithfulSMulAssocCenterCentralFractionRing :
    FaithfulSMul (assocCenter R) (CentralFractionRing R) :=
  (faithfulSMul_iff_algebraMap_injective (assocCenter R) (CentralFractionRing R)).mpr
    toCentralFractionRing_injective

/-- Over a nontrivial unital ring without zero divisors, `CentralFractionRing R` satisfies
`IsFractionRing (assocCenter R) (CentralFractionRing R)`. -/
instance instIsFractionRingCentralFractionRing :
    IsFractionRing (assocCenter R) (CentralFractionRing R) :=
  IsFractionRing.of_field (assocCenter R) (CentralFractionRing R) fun z ↦ by
    obtain ⟨a, c, hc, rfl⟩ := CentralFractionRing.exists_mk_of_nonempty z; refine ⟨a, c, ?_⟩
    rw [algebraMap_assocCenter_centralFractionRing_apply,
      algebraMap_assocCenter_centralFractionRing_apply, toCentralFractionRing_eq_mk_one,
      toCentralFractionRing_eq_mk_one, div_eq_mul_inv,
      CentralFractionRing.inv_mk_of_ne_zero one_mem_centralRegular
        (ne_zero_of_mem_centralRegular hc),
      CentralFractionRing.mk_mul, CentralFractionRing.mk_eq_mk_iff, mul_one, one_mul]

/-- Canonical ring isomorphism `CentralFractionRing R ≃+* FractionRing (assocCenter R)` when `R` is
unital, nontrivial, and has no zero divisors. -/
noncomputable def centralFractionRingEquivFractionRing :
    CentralFractionRing R ≃+* FractionRing (assocCenter R) :=
  (FractionRing.algEquiv (assocCenter R) (CentralFractionRing R)).symm.toRingEquiv

end FractionRingBridge

/-! ### 4. Structural preservation properties and octonion benchmark witnesses -/

section StructuralPreservation
variable {R : Type*} [NonUnitalNonAssocRing R]

/-- `CentralQuotient R` is nontrivial if and only if `centralRegular R` is nonempty. -/
theorem nontrivial_centralQuotient_iff :
    Nontrivial (CentralQuotient R) ↔ Nonempty (centralRegular R) := by
  refine ⟨fun _ ↦ ?_, fun ⟨⟨c, hc⟩⟩ ↦ ⟨1, 0, ?_⟩⟩
  · by_contra hne
    have := CentralQuotient.subsingleton_of_isEmpty (not_nonempty_iff.mp hne)
    exact false_of_nontrivial_of_subsingleton (CentralQuotient R)
  · rw [← CentralQuotient.mk_self_eq_one c hc, Ne, CentralQuotient.mk_eq_zero_iff hc]
    exact coe_ne_zero_of_mem_centralRegular hc

/-- When `centralRegular R` is nonempty, `CentralQuotient R` is nontrivial. -/
instance instNontrivialCentralQuotient [Nonempty (centralRegular R)] :
    Nontrivial (CentralQuotient R) := nontrivial_centralQuotient_iff.mpr inferInstance

/-- Flexibility transfers from `R` to `CentralQuotient R`. -/
instance instIsFlexibleCentralQuotient [IsFlexible R] : IsFlexible (CentralQuotient R) where
  flexible x y := by
    apply cq_eq; intro
    rcases CentralQuotient.exists_common_denom₂ x y with ⟨r₁, r₂, d, hd, rfl, rfl⟩
    simp only [CentralQuotient.mk_mul, IsFlexible.flexible r₁ r₂, mul_assoc d d d]

/-- Left alternativity transfers from `R` to `CentralQuotient R`. -/
instance instIsLeftAlternativeCentralQuotient [IsLeftAlternative R] :
    IsLeftAlternative (CentralQuotient R) where
  left_alt x y := by
    apply cq_eq; intro
    rcases CentralQuotient.exists_common_denom₂ x y with ⟨r₁, r₂, d, hd, rfl, rfl⟩
    simp only [CentralQuotient.mk_mul, IsLeftAlternative.left_alt r₁ r₂, mul_assoc d d d]

/-- Right alternativity transfers from `R` to `CentralQuotient R`. -/
instance instIsRightAlternativeCentralQuotient [IsRightAlternative R] :
    IsRightAlternative (CentralQuotient R) where
  right_alt x y := by
    apply cq_eq; intro
    rcases CentralQuotient.exists_common_denom₂ x y with ⟨r₁, r₂, d, hd, rfl, rfl⟩
    simp only [CentralQuotient.mk_mul, IsRightAlternative.right_alt r₁ r₂, mul_assoc d d d]

/-- Alternativity transfers from `R` to `CentralQuotient R`. -/
instance instIsAlternativeCentralQuotient [IsAlternative R] :
    IsAlternative (CentralQuotient R) where

/-- Absence of zero divisors transfers from `R` to `CentralQuotient R`. -/
theorem noZeroDivisors_centralQuotient [NoZeroDivisors R] :
    NoZeroDivisors (CentralQuotient R) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    by_cases h : Nonempty (centralRegular R)
    · obtain ⟨r₁, c₁, hc₁, rfl⟩ := CentralQuotient.exists_mk_of_nonempty x
      obtain ⟨r₂, c₂, hc₂, rfl⟩ := CentralQuotient.exists_mk_of_nonempty y
      rw [CentralQuotient.mk_mul, CentralQuotient.mk_eq_zero_iff] at hxy
      exact (mul_eq_zero.mp hxy).imp (CentralQuotient.mk_eq_zero_iff hc₁).mpr
        (CentralQuotient.mk_eq_zero_iff hc₂).mpr
    · exact Or.inl ((CentralQuotient.subsingleton_of_isEmpty (not_nonempty_iff.mp h)).elim x 0)

/-- `NoZeroDivisors` instance on `CentralQuotient R` inherited from `R`. -/
instance instNoZeroDivisorsCentralQuotient [NoZeroDivisors R] :
    NoZeroDivisors (CentralQuotient R) := noZeroDivisors_centralQuotient

/-- Nonassociativity transfers from `R` to `CentralQuotient R` when `centralRegular R` is
nonempty. -/
theorem not_associative_centralQuotient [Nonempty (centralRegular R)]
    (h : ¬ Std.Associative (· * · : R → R → R)) :
    ¬ Std.Associative (· * · : CentralQuotient R → CentralQuotient R → CentralQuotient R) :=
  fun ⟨hA⟩ ↦ h ⟨fun x y z ↦ toCentralQuotient_injective (by simp only [map_mul, hA])⟩

/-- Characteristic `≠ 2` transfer to `CentralQuotient R`. -/
theorem two_ne_zero_centralQuotient [Nonempty (centralRegular R)]
    (h : ¬ ∀ x : R, (2 : ℕ) • x = 0) : (2 : CentralQuotient R) ≠ 0 := fun h2 ↦
  h fun x ↦ toCentralQuotient_injective <| by
    rw [map_nsmul, map_zero, two_nsmul]
    calc toCentralQuotient R x + toCentralQuotient R x
        = (1 + 1 : CentralQuotient R) * toCentralQuotient R x := by rw [add_mul, one_mul]
      _ = (2 : CentralQuotient R) * toCentralQuotient R x := by rw [one_add_one_eq_two]
      _ = 0 := by rw [h2, zero_mul]

/-- Characteristic `≠ 2` transfer to `CentralFractionRing R`. -/
theorem two_ne_zero_centralFractionRing [Nonempty (centralRegular R)]
    (h : ¬ ∀ x : R, (2 : ℕ) • x = 0) : (2 : CentralFractionRing R) ≠ 0 := fun h2 ↦
  two_ne_zero_centralQuotient h <| by
    rw [← map_ofNat (centralFractionToQuotient R) 2, h2, map_zero]

end StructuralPreservation

/-! ### 5. Concrete benchmark instantiation on integral Cayley--Dickson octonions -/

section OctonionIntWitnesses

/-- The integral Cayley--Dickson octonion ring `TauCeti.CayleyDickson ℍ[ℤ]` is nontrivial. -/
scoped instance instNontrivialCayleyDicksonQuaternionInt :
    Nontrivial (TauCeti.CayleyDickson ℍ[ℤ]) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (α := ℤ) <| by
    have hnorm := congrArg TauCeti.CayleyDickson.normSq h; rwa [map_one, map_zero] at hnorm⟩⟩

/-- The integral Cayley--Dickson octonion ring `TauCeti.CayleyDickson ℍ[ℤ]` is not associative. -/
theorem not_associative_cayleyDickson_quaternion_int :
    ¬ Std.Associative
      (· * · : TauCeti.CayleyDickson ℍ[ℤ] → TauCeti.CayleyDickson ℍ[ℤ] →
        TauCeti.CayleyDickson ℍ[ℤ]) := by
  rintro ⟨h⟩
  have h' := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.snd.imK)
    (h ⟨⟨0, 1, 0, 0⟩, 0⟩ ⟨⟨0, 0, 1, 0⟩, 0⟩ ⟨0, 1⟩); norm_num at h'

/-- The central quotient ring of `TauCeti.CayleyDickson ℍ[ℤ]` is nontrivial. -/
theorem nontrivial_centralQuotient_cayleyDickson_int :
    Nontrivial (CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ])) := inferInstance

/-- The central quotient ring of `TauCeti.CayleyDickson ℍ[ℤ]` is alternative. -/
theorem isAlternative_centralQuotient_cayleyDickson_int :
    IsAlternative (CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ])) := inferInstance

/-- Absence of zero divisors in `CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ])` via
`TauCeti.CayleyDickson.normSq_eq_zero`. -/
theorem noZeroDivisors_centralQuotient_cayleyDickson_int :
    NoZeroDivisors (CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ])) := by
  have hnd : NoZeroDivisors (TauCeti.CayleyDickson ℍ[ℤ]) :=
    ⟨fun {x y} hxy ↦ by
      have hn : TauCeti.CayleyDickson.normSq x * TauCeti.CayleyDickson.normSq y = 0 := by
        rw [← TauCeti.CayleyDickson.normSq_mul, hxy, map_zero]
      exact (mul_eq_zero.mp hn).imp TauCeti.CayleyDickson.normSq_eq_zero.mp
        TauCeti.CayleyDickson.normSq_eq_zero.mp⟩
  exact @noZeroDivisors_centralQuotient _ _ hnd

/-- The central quotient ring of `TauCeti.CayleyDickson ℍ[ℤ]` is not associative. -/
theorem not_associative_centralQuotient_cayleyDickson_int :
    ¬ Std.Associative
      (· * · : CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ]) →
        CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ]) →
        CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ])) :=
  not_associative_centralQuotient not_associative_cayleyDickson_quaternion_int

/-- In the central quotient ring of `TauCeti.CayleyDickson ℍ[ℤ]`, `(2 : _) ≠ 0`. -/
theorem two_ne_zero_centralQuotient_cayleyDickson_int :
    (2 : CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ])) ≠ 0 := by
  refine two_ne_zero_centralQuotient fun h ↦ ?_
  have h1 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.fst.re) (h 1)
  change (1 + 1 : ℤ) = 0 at h1; omega

/-- The commutative-associative center of `CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ])` is a
field. -/
theorem isField_assocCenter_centralQuotient_cayleyDickson_int :
    IsField (assocCenter (CentralQuotient (TauCeti.CayleyDickson ℍ[ℤ]))) :=
  isField_assocCenter_centralQuotient

end OctonionIntWitnesses

end NonAssocRing
