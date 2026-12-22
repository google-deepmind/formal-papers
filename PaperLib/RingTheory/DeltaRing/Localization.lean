module

public import TauCeti.RingTheory.WittVector.Truncated.Basic
public import PaperLib.AlgebraicGeometry.Prismatization.DeltaRing

open scoped DeltaRing

/-!
# Rank-One Elements, Idempotent Rigidity, and Localization of `δ`-Rings

Rank-one (`δ`-constant) elements, rigidity of idempotents when `p` lies in the Jacobson radical
(together with a sharpness counterexample on `ℚ × ℚ`), the explicit `p`-derivation and Frobenius
formulas on unit inverses and fractions, the unit criterion in `W₂(B)`, and universal localization
of `δ`-rings together with its universal mapping property.

## Main declarations
* `DeltaRing.IsDeltaConstant`, `DeltaRing.rankOneSubmonoid`,
  `DeltaRing.IsDeltaConstant.iterate_frobeniusLift_eq_pow_pow`: `δ`-constant (rank-one) elements,
  their multiplicative submonoid, and iterated Frobenius powers.
* `DeltaRing.delta_eq_zero_of_isIdempotentElem`,
  `DeltaRing.frobeniusLift_eq_self_of_isIdempotentElem`, `DeltaRing.prodSwapRat`,
  `DeltaRing.frobeniusLift_prodSwapRat`, `DeltaRing.exists_isIdempotentElem_delta_ne_zero`:
  idempotent rigidity over `p ∈ J(A)` and its sharpness when `p` is invertible.
* `DeltaRing.isUnit_frobeniusLift_units`, `DeltaRing.frobeniusLift_units_inv`,
  `DeltaRing.delta_units_inv`, `DeltaRing.delta_mul_units_inv`: Frobenius and `p`-derivation
  formulas on unit inverses and fractions.
* `DeltaRing.wittTwoGhostOneHom`, `DeltaRing.wittTwoUnit`, `DeltaRing.wittTwo_isUnit_iff`: first
  ghost homomorphism and unit criterion on `TruncatedWittVector p 2 B`.
* `DeltaRing.ofIsLocalization`, `DeltaRing.algebraMapDeltaRingHom`, `DeltaRing.delta_mk'`,
  `DeltaRing.frobeniusLift_mk'`, `DeltaRing.liftDeltaRingHom`, `DeltaRing.liftDeltaRingHomEquiv`,
  `DeltaRing.eq_of_isLocalization`, `DeltaRing.ofIsLocalizationMapsTo`,
  `DeltaRing.ofIsLocalizationRankOne`, `DeltaRing.ofIsLocalizationJacobson`,
  `DeltaRing.localizationAtPrime`: unique `δ`-ring structure and universal mapping property on
  localizations where `φ(S)` maps to units, together with rank-one, Jacobson, and prime
  specializations.
-/

public section

namespace DeltaRing

/-- An element `x` of a `δ`-ring `A` is *`δ`-constant* (or of *rank one*) if `δ(x) = 0`. -/
@[expose]
def IsDeltaConstant (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] (x : A) :
    Prop :=
  delta p x = 0

/-- Multiplicative submonoid of rank-one (`δ`-constant) elements of a `δ`-ring `A`. -/
@[expose]
def rankOneSubmonoid (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A] :
    Submonoid A where
  carrier := {x : A | IsDeltaConstant p x}
  one_mem' := delta_one
  mul_mem' {x y} hx hy := by
    change delta p (x * y) = 0
    have hx0 : delta p x = 0 := hx
    have hy0 : delta p y = 0 := hy
    rw [delta_mul, hx0, hy0]
    ring

section RankOneAPI
variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B]
/-- `x` is `δ`-constant iff `DeltaRing.delta p x = 0`. -/
@[simp, grind =]
theorem isDeltaConstant_iff {x : A} : IsDeltaConstant p x ↔ delta p x = 0 := Iff.rfl

/-- `0` is `δ`-constant in every `δ`-ring. -/
theorem IsDeltaConstant.zero : IsDeltaConstant p (0 : A) := delta_zero

/-- `1` is `δ`-constant in every `δ`-ring. -/
theorem IsDeltaConstant.one : IsDeltaConstant p (1 : A) := delta_one

/-- Product of two `δ`-constant elements is `δ`-constant. -/
theorem IsDeltaConstant.mul {x y : A} (hx : IsDeltaConstant p x) (hy : IsDeltaConstant p y) :
    IsDeltaConstant p (x * y) :=
  (rankOneSubmonoid p A).mul_mem hx hy

/-- Any natural power of a `δ`-constant element is `δ`-constant. -/
theorem IsDeltaConstant.pow {x : A} (hx : IsDeltaConstant p x) (n : ℕ) :
    IsDeltaConstant p (x ^ n) :=
  (rankOneSubmonoid p A).pow_mem hx n

/-- Every `δ`-constant element `x` satisfies `φ(x) = x ^ p`. -/
theorem IsDeltaConstant.frobeniusLift_eq_pow {x : A} (hx : IsDeltaConstant p x) :
    frobeniusLift p x = x ^ p := by
  rw [isDeltaConstant_iff] at hx
  rw [frobeniusLift_apply, hx, mul_zero, add_zero]

/-- Every `δ`-constant element `x` satisfies `(frobeniusLift p)^[n] x = x ^ (p ^ n)` for all
`n : ℕ`. -/
theorem IsDeltaConstant.iterate_frobeniusLift_eq_pow_pow {x : A} (hx : IsDeltaConstant p x)
    (n : ℕ) : (frobeniusLift p)^[n] x = x ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, (hx.pow (p ^ n)).frobeniusLift_eq_pow, ← pow_mul,
      pow_succ]

/-- On a `p`-torsion-free `δ`-ring, `x` is `δ`-constant iff `φ(x) = x ^ p`. -/
theorem isDeltaConstant_iff_frobeniusLift_eq_pow (hp : IsSMulRegular A (p : A)) {x : A} :
    IsDeltaConstant p x ↔ frobeniusLift p x = x ^ p := by
  refine ⟨IsDeltaConstant.frobeniusLift_eq_pow, fun h ↦ ?_⟩
  rw [isDeltaConstant_iff]
  have hsub := frobeniusLift_sub_pow (p := p) x
  rw [h, sub_self] at hsub
  exact hp (by simpa only [smul_eq_mul, mul_zero] using hsub.symm)

/-- Bundled `δ`-ring homomorphisms preserve `δ`-constant elements. -/
theorem IsDeltaConstant.map (f : A →δ[p] B) {x : A} (hx : IsDeltaConstant p x) :
    IsDeltaConstant p (f x) := by
  rw [isDeltaConstant_iff] at hx ⊢
  rw [← f.map_delta, hx, map_zero]

/-- An element `x` lies in `DeltaRing.rankOneSubmonoid p A` iff `DeltaRing.delta p x = 0`. -/
@[simp, grind =]
theorem mem_rankOneSubmonoid_iff {x : A} : x ∈ rankOneSubmonoid p A ↔ delta p x = 0 := Iff.rfl
end RankOneAPI

/-- Positive and negative witnesses for `IsDeltaConstant` on the nontrivial ring `ℤ`: `1` is
`δ`-constant while `(p : ℤ)` is not. -/
theorem isDeltaConstant_one_and_not_natCast_p_int (p : ℕ) [Fact p.Prime] :
    IsDeltaConstant p (1 : ℤ) ∧ ¬ IsDeltaConstant p (p : ℤ) := by
  refine ⟨IsDeltaConstant.one, ?_⟩
  rw [isDeltaConstant_iff, delta_natCast_p]
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hpos : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpow : (2 : ℤ) ≤ (p : ℤ) ^ (p - 1) := by
    calc
      (2 : ℤ) ≤ (p : ℤ) ^ 1 := by simpa using hp2
      _ ≤ (p : ℤ) ^ (p - 1) := pow_le_pow_right₀ (by omega) hpos
  omega

section IdempotentRigidity
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
/-- **Idempotent Rigidity**: if `(p : A)` lies in the Jacobson radical of `A`, then every idempotent
`e ∈ A` has `δ(e) = 0`. -/
theorem delta_eq_zero_of_isIdempotentElem (hp : (p : A) ∈ Ideal.jacobson ⊥) {e : A}
    (he : IsIdempotentElem e) : delta p e = 0 := by
  have hp_prime : p.Prime := Fact.out
  have he_pow : e ^ p = e := by
    rw [← Nat.sub_add_cancel hp_prime.one_lt.le]
    exact he.pow_succ_eq (p - 1)
  have hmul : (1 - 2 * e - (p : A) * delta p e) * delta p e = 0 := by
    have hd := delta_mul (p := p) e e
    rw [he.eq, he_pow] at hd
    linear_combination hd
  have hsq : (1 - 2 * e) * (1 - 2 * e) = 1 := by
    calc
      (1 - 2 * e) * (1 - 2 * e) = 1 - 4 * e + 4 * (e * e) := by ring
      _ = 1 := by rw [he.eq]; ring
  let w : A := 1 - (p : A) * ((1 - 2 * e) * delta p e)
  have hw_eq : w = (1 - 2 * e) * (1 - 2 * e - (p : A) * delta p e) := by
    dsimp only [w]
    linear_combination -hsq
  have hw_zero : w * delta p e = 0 := by
    rw [hw_eq, mul_assoc, hmul, mul_zero]
  have hw_mem : w - 1 ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    have hsub : w - 1 = (p : A) * (-((1 - 2 * e) * delta p e)) := by
      dsimp only [w]; ring
    rw [hsub]
    exact (Ideal.jacobson ⊥).mul_mem_right _ hp
  obtain ⟨u, hu⟩ := Ideal.isUnit_of_sub_one_mem_jacobson w hw_mem
  rw [← hu] at hw_zero
  exact u.mul_right_inj.mp (by rw [hw_zero, mul_zero])

/-- If `(p : A) ∈ Ideal.jacobson ⊥`, every idempotent in `A` is `δ`-constant. -/
theorem isDeltaConstant_of_isIdempotentElem (hp : (p : A) ∈ Ideal.jacobson ⊥) {e : A}
    (he : IsIdempotentElem e) : IsDeltaConstant p e :=
  delta_eq_zero_of_isIdempotentElem hp he

/-- If `(p : A) ∈ Ideal.jacobson ⊥`, every idempotent in `A` is fixed by `frobeniusLift p`. -/
theorem frobeniusLift_eq_self_of_isIdempotentElem (hp : (p : A) ∈ Ideal.jacobson ⊥) {e : A}
    (he : IsIdempotentElem e) : frobeniusLift p e = e := by
  have he_pow : e ^ p = e := by
    rw [← Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]
    exact he.pow_succ_eq (p - 1)
  rw [frobeniusLift_apply, delta_eq_zero_of_isIdempotentElem hp he, he_pow, mul_zero, add_zero]
end IdempotentRigidity

/-- Coordinate-swap `δ`-ring structure on `ℚ × ℚ` with Frobenius lift `(x, y) ↦ (y, x)`. -/
@[expose, instance_reducible]
def prodSwapRat (p : ℕ) [Fact p.Prime] : DeltaRing p (ℚ × ℚ) :=
  ofFrobeniusLift p
    (fun x y h ↦ by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hmul : (p : ℚ × ℚ) * x = (p : ℚ × ℚ) * y := by simpa only [smul_eq_mul] using h
      exact Prod.ext
        (mul_left_cancel₀ hp0 (congrArg Prod.fst hmul))
        (mul_left_cancel₀ hp0 (congrArg Prod.snd hmul)))
    (RingEquiv.prodComm (R := ℚ) (S := ℚ)).toRingHom
    (fun z ↦ ((p : ℚ)⁻¹ * (z.2 - z.1 ^ p), (p : ℚ)⁻¹ * (z.1 - z.2 ^ p)))
    fun z ↦ by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      refine Prod.ext ?_ ?_
      · change z.2 = z.1 ^ p + (p : ℚ) * ((p : ℚ)⁻¹ * (z.2 - z.1 ^ p))
        rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]; ring
      · change z.1 = z.2 ^ p + (p : ℚ) * ((p : ℚ)⁻¹ * (z.1 - z.2 ^ p))
        rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]; ring

/-- Explicit formula for `DeltaRing.delta` under `DeltaRing.prodSwapRat p` on `ℚ × ℚ`. -/
theorem delta_prodSwapRat {p : ℕ} [Fact p.Prime] (z : ℚ × ℚ) :
    @delta p _ (ℚ × ℚ) _ (prodSwapRat p) z =
      ((p : ℚ)⁻¹ * (z.2 - z.1 ^ p), (p : ℚ)⁻¹ * (z.1 - z.2 ^ p)) := rfl

/-- Under `DeltaRing.prodSwapRat p` on `ℚ × ℚ`, the Frobenius lift swaps coordinates:
`φ(x, y) = (y, x)`. -/
theorem frobeniusLift_prodSwapRat {p : ℕ} [Fact p.Prime] (z : ℚ × ℚ) :
    @frobeniusLift p _ (ℚ × ℚ) _ (prodSwapRat p) z = (z.2, z.1) :=
  RingHom.congr_fun (frobeniusLift_ofFrobeniusLift _ _ _ _) z

/-- Sharpness of idempotent rigidity when `(p : A) ∉ Ideal.jacobson ⊥`: under `prodSwapRat p` on
`ℚ × ℚ`, the idempotent `e = (1, 0)` satisfies `δ(e) = (-p⁻¹, p⁻¹) ≠ 0` and
`φ(e) = (0, 1) ≠ e`. -/
theorem exists_isIdempotentElem_delta_ne_zero (p : ℕ) [Fact p.Prime] :
    ∃ (inst : DeltaRing p (ℚ × ℚ)) (e : ℚ × ℚ),
      (p : ℚ × ℚ) ∉ Ideal.jacobson ⊥ ∧ IsIdempotentElem e ∧
        @delta p _ (ℚ × ℚ) _ inst e = (-(p : ℚ)⁻¹, (p : ℚ)⁻¹) ∧
        @delta p _ (ℚ × ℚ) _ inst e ≠ 0 ∧
        @frobeniusLift p _ (ℚ × ℚ) _ inst e = (0, 1) ∧
        @frobeniusLift p _ (ℚ × ℚ) _ inst e ≠ e := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨prodSwapRat p, (1, 0), ?_, ?_, ?_, ?_, frobeniusLift_prodSwapRat (1, 0), ?_⟩
  · intro hpJ
    have hone : (1 : ℚ × ℚ) ∈ Ring.jacobson (ℚ × ℚ) := by
      rw [← Ideal.jacobson_bot]
      have hmul := (Ideal.jacobson (⊥ : Ideal (ℚ × ℚ))).mul_mem_left ((p : ℚ)⁻¹, (p : ℚ)⁻¹) hpJ
      have hinv : ((p : ℚ)⁻¹, (p : ℚ)⁻¹) * (p : ℚ × ℚ) = 1 :=
        Prod.ext (inv_mul_cancel₀ hp0) (inv_mul_cancel₀ hp0)
      rwa [hinv] at hmul
    have hmem0 : (0 : ℚ × ℚ) - 1 ∈ Ring.jacobson (ℚ × ℚ) := by
      rw [zero_sub]
      exact (Ring.jacobson (ℚ × ℚ)).neg_mem hone
    exact not_isUnit_zero (Ideal.isUnit_of_sub_one_mem_jacobson (0 : ℚ × ℚ) hmem0)
  · exact Prod.ext (mul_one 1) (mul_zero 0)
  · rw [delta_prodSwapRat, zero_pow (Fact.out : p.Prime).ne_zero]
    exact Prod.ext (by ring) (by ring)
  · rw [delta_prodSwapRat, zero_pow (Fact.out : p.Prime).ne_zero]
    intro h0
    have hsnd := congrArg Prod.snd h0
    dsimp only at hsnd
    rw [sub_zero, mul_one] at hsnd
    exact inv_ne_zero hp0 hsnd
  · rw [frobeniusLift_prodSwapRat]
    intro h
    exact zero_ne_one (congrArg Prod.fst h)

section UnitFormulas
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
/-- For every unit `u : Aˣ`, `frobeniusLift p (u : A)` is a unit in `A`. -/
theorem isUnit_frobeniusLift_units (u : Aˣ) : IsUnit (frobeniusLift p (u : A)) :=
  (Units.map (frobeniusLift p).toMonoidHom u).isUnit

/-- For every unit `u : Aˣ`, `φ(u⁻¹) = φ(u)⁻¹`. -/
theorem frobeniusLift_units_inv (u : Aˣ) :
    frobeniusLift p (↑u⁻¹ : A) = ↑(Units.map (frobeniusLift p).toMonoidHom u)⁻¹ := rfl

/-- Explicit `p`-derivation formula on the inverse of a unit `u : Aˣ`:
`δ(u⁻¹) = -φ(u)⁻¹ * (u⁻¹) ^ p * δ(u)`. -/
theorem delta_units_inv (u : Aˣ) :
    delta p (↑u⁻¹ : A) =
      -(↑(Units.map (frobeniusLift p).toMonoidHom u)⁻¹ : A) * (↑u⁻¹ : A) ^ p * delta p (u : A) := by
  let v : Aˣ := Units.map (frobeniusLift p).toMonoidHom u
  have hv : (v : A) = (u : A) ^ p + (p : A) * delta p (u : A) := frobeniusLift_apply (u : A)
  have h1 : delta p ((u : A) * (↑u⁻¹ : A)) = 0 := by rw [Units.mul_inv, delta_one]
  rw [delta_mul] at h1
  have hrel : (v : A) * delta p (↑u⁻¹ : A) = -((↑u⁻¹ : A) ^ p * delta p (u : A)) := by
    linear_combination delta p (↑u⁻¹ : A) * hv + h1
  calc
    delta p (↑u⁻¹ : A) = (↑v⁻¹ : A) * ((v : A) * delta p (↑u⁻¹ : A)) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑v⁻¹ : A) * -((↑u⁻¹ : A) ^ p * delta p (u : A)) := by rw [hrel]
    _ = -(↑v⁻¹ : A) * (↑u⁻¹ : A) ^ p * delta p (u : A) := by ring

/-- Quotient rule for `DeltaRing.delta` on `a * u⁻¹` for `a : A` and `u : Aˣ`:
`δ(a * u⁻¹) = φ(u)⁻¹ * (δ(a) - a ^ p * (u⁻¹) ^ p * δ(u))`. -/
theorem delta_mul_units_inv (a : A) (u : Aˣ) :
    delta p (a * ↑u⁻¹) =
      (↑(Units.map (frobeniusLift p).toMonoidHom u)⁻¹ : A) *
        (delta p a - a ^ p * (↑u⁻¹ : A) ^ p * delta p (u : A)) := by
  let v : Aˣ := Units.map (frobeniusLift p).toMonoidHom u
  have hv : (v : A) = (u : A) ^ p + (p : A) * delta p (u : A) := frobeniusLift_apply (u : A)
  have ha : (a * (↑u⁻¹ : A)) * (u : A) = a := by rw [mul_assoc, Units.inv_mul, mul_one]
  have hd := congrArg (delta p) ha
  rw [delta_mul, mul_pow] at hd
  have hrel : (v : A) * delta p (a * ↑u⁻¹) = delta p a - a ^ p * (↑u⁻¹ : A) ^ p * delta p (u : A) :=
    by linear_combination delta p (a * ↑u⁻¹) * hv + hd
  calc
    delta p (a * ↑u⁻¹) = (↑v⁻¹ : A) * ((v : A) * delta p (a * ↑u⁻¹)) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑v⁻¹ : A) * (delta p a - a ^ p * (↑u⁻¹ : A) ^ p * delta p (u : A)) := by rw [hrel]
end UnitFormulas

section WittTwoUnits

/-- First ghost component `w₁(x₀, x₁) = x₀ ^ p + p * x₁` on `TruncatedWittVector p 2 B` as a ring
homomorphism. -/
@[expose]
def wittTwoGhostOneHom (p : ℕ) [Fact p.Prime] (B : Type*) [CommRing B] :
    TruncatedWittVector p 2 B →+* B where
  toFun x := x.coeff 0 ^ p + (p : B) * x.coeff 1
  map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  map_one' := by
    simpa only [TruncatedWittVector.ghostComponent_one] using
      map_one (TruncatedWittVector.ghostComponent (p := p) (n := 2) (R := B) 1)
  map_add' x y := by
    simpa only [TruncatedWittVector.ghostComponent_one] using
      map_add (TruncatedWittVector.ghostComponent (p := p) (n := 2) (R := B) 1) x y
  map_mul' x y := by
    simpa only [TruncatedWittVector.ghostComponent_one] using
      map_mul (TruncatedWittVector.ghostComponent (p := p) (n := 2) (R := B) 1) x y

/-- Evaluation formula for `DeltaRing.wittTwoGhostOneHom`:
`wittTwoGhostOneHom p B x = x.coeff 0 ^ p + p * x.coeff 1`. -/
@[simp, grind =]
theorem wittTwoGhostOneHom_apply {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B]
    (x : TruncatedWittVector p 2 B) :
    wittTwoGhostOneHom p B x = x.coeff 0 ^ p + (p : B) * x.coeff 1 := rfl

/-- Composing `wittTwoGhostOneHom` with Joyal's `wittTwoSection` recovers `frobeniusLift`. -/
@[simp, grind =]
theorem wittTwoGhostOneHom_comp_wittTwoSection {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] :
    (wittTwoGhostOneHom p A).comp (wittTwoSection p A) = frobeniusLift p := by
  ext a
  simp [frobeniusLift_apply]

/-- Explicit bundled unit in `TruncatedWittVector p 2 B` constructed from units witnessing
invertibility of `x.coeff 0` and `x.coeff 0 ^ p + p * x.coeff 1`, with inverse
`(u₀⁻¹, -u₁⁻¹ * (u₀⁻¹) ^ p * x.coeff 1)`. -/
@[expose]
def wittTwoUnit {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] (x : TruncatedWittVector p 2 B)
    (u₀ u₁ : Bˣ) (hu₀ : x.coeff 0 = u₀) (hu₁ : x.coeff 0 ^ p + (p : B) * x.coeff 1 = u₁) :
    (TruncatedWittVector p 2 B)ˣ :=
  let y : TruncatedWittVector p 2 B := TruncatedWittVector.mk p fun i ↦
    if i = 0 then (↑u₀⁻¹ : B) else -(↑u₁⁻¹ : B) * (↑u₀⁻¹ : B) ^ p * x.coeff 1
  have hxy : x * y = 1 := by
    refine TruncatedWittVector.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · have hy0 : y.coeff 0 = (↑u₀⁻¹ : B) := rfl
      rw [TruncatedWittVector.mul_coeff_zero, TruncatedWittVector.one_coeff_zero, hu₀, hy0,
        Units.mul_inv]
    · have hy0 : y.coeff 0 = (↑u₀⁻¹ : B) := rfl
      have hy1 : y.coeff 1 = -(↑u₁⁻¹ : B) * (↑u₀⁻¹ : B) ^ p * x.coeff 1 := rfl
      rw [TruncatedWittVector.mul_coeff_one, TruncatedWittVector.one_coeff_one, hy0, hy1]
      calc
        x.coeff 0 ^ p * (-(↑u₁⁻¹ : B) * (↑u₀⁻¹ : B) ^ p * x.coeff 1) +
            (↑u₀⁻¹ : B) ^ p * x.coeff 1 +
            (p : B) * x.coeff 1 * (-(↑u₁⁻¹ : B) * (↑u₀⁻¹ : B) ^ p * x.coeff 1) =
          -((x.coeff 0 ^ p + (p : B) * x.coeff 1) * (↑u₁⁻¹ : B)) *
            ((↑u₀⁻¹ : B) ^ p * x.coeff 1) + (↑u₀⁻¹ : B) ^ p * x.coeff 1 := by ring
        _ = 0 := by rw [hu₁, Units.mul_inv]; ring
  ⟨x, y, hxy, mul_comm y x ▸ hxy⟩

/-- The underlying truncated Witt vector of `DeltaRing.wittTwoUnit x u₀ u₁ hu₀ hu₁` is `x`. -/
@[simp, grind =]
theorem coe_wittTwoUnit {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B]
    (x : TruncatedWittVector p 2 B) (u₀ u₁ : Bˣ) (hu₀ : x.coeff 0 = u₀)
    (hu₁ : x.coeff 0 ^ p + (p : B) * x.coeff 1 = u₁) :
    (wittTwoUnit x u₀ u₁ hu₀ hu₁ : TruncatedWittVector p 2 B) = x := rfl

/-- Zeroth Witt coordinate of the inverse of `DeltaRing.wittTwoUnit` is `u₀⁻¹`. -/
@[simp, grind =]
theorem wittTwoUnit_inv_coeff_zero {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B]
    (x : TruncatedWittVector p 2 B) (u₀ u₁ : Bˣ) (hu₀ : x.coeff 0 = u₀)
    (hu₁ : x.coeff 0 ^ p + (p : B) * x.coeff 1 = u₁) :
    (↑(wittTwoUnit x u₀ u₁ hu₀ hu₁)⁻¹ : TruncatedWittVector p 2 B).coeff 0 = (↑u₀⁻¹ : B) := rfl

/-- First Witt coordinate of the inverse of `DeltaRing.wittTwoUnit` is
`-u₁⁻¹ * (u₀⁻¹) ^ p * x.coeff 1`. -/
@[simp, grind =]
theorem wittTwoUnit_inv_coeff_one {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B]
    (x : TruncatedWittVector p 2 B) (u₀ u₁ : Bˣ) (hu₀ : x.coeff 0 = u₀)
    (hu₁ : x.coeff 0 ^ p + (p : B) * x.coeff 1 = u₁) :
    (↑(wittTwoUnit x u₀ u₁ hu₀ hu₁)⁻¹ : TruncatedWittVector p 2 B).coeff 1 =
      -(↑u₁⁻¹ : B) * (↑u₀⁻¹ : B) ^ p * x.coeff 1 := rfl

/-- Unit criterion in `W₂(B)`: `x = (x₀, x₁)` is a unit in `TruncatedWittVector p 2 B` iff both
`x₀` and `x₀ ^ p + p * x₁` are units in `B`. -/
theorem wittTwo_isUnit_iff {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B]
    {x : TruncatedWittVector p 2 B} :
    IsUnit x ↔ IsUnit (x.coeff 0) ∧ IsUnit (x.coeff 0 ^ p + (p : B) * x.coeff 1) := by
  rw [TruncatedWittVector.isUnit_iff_isUnit_ghostComponents, TruncatedWittVector.ghostComponent_one]
end WittTwoUnits

private theorem isUnit_map_wittTwoSection_of_localization {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommRing A] [DeltaRing p A] {S : Submonoid A} {B : Type*} [CommRing B] [Algebra A B]
    [IsLocalization S B] (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A))))
    (s : S) :
    IsUnit (((TruncatedWittVector.map 2 (algebraMap A B)).comp (wittTwoSection p A)) (s : A)) := by
  rw [wittTwo_isUnit_iff, RingHom.comp_apply, TruncatedWittVector.map_coeff,
    TruncatedWittVector.map_coeff, wittTwoSection_coeff_zero, wittTwoSection_coeff_one]
  refine ⟨IsLocalization.map_units B s, ?_⟩
  have hφ : (algebraMap A B (s : A)) ^ p + (p : B) * algebraMap A B (delta p (s : A)) =
      algebraMap A B (frobeniusLift p (s : A)) := by
    rw [frobeniusLift_apply, map_add, map_pow, map_mul, map_natCast]
  rw [hφ]
  exact hS s

/-- Universal localization of a `δ`-ring `A` at a multiplicative submonoid `S` whenever `φ(s)` maps
to a unit in `B` for every `s ∈ S`. -/
@[instance_reducible]
noncomputable def ofIsLocalization (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    {S : Submonoid A} {B : Type*} [CommRing B] [Algebra A B] [IsLocalization S B]
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) : DeltaRing p B :=
  let hg := isUnit_map_wittTwoSection_of_localization hS
  let σ : B →+* TruncatedWittVector p 2 B := IsLocalization.lift hg
  have hσ : ∀ b : B, (σ b).coeff 0 = b := by
    have hext : (TruncatedWittVector.constantCoeff (p := p) (A := B) (n := 2)).comp σ =
        RingHom.id B := by
      refine IsLocalization.ringHom_ext S ?_
      ext a
      rw [RingHom.comp_assoc, RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq hg a,
        RingHom.comp_apply, TruncatedWittVector.constantCoeff_apply,
        TruncatedWittVector.map_coeff, wittTwoSection_coeff_zero, RingHom.id_comp]
    intro b
    simpa only [RingHom.comp_apply, TruncatedWittVector.constantCoeff_apply,
      RingHom.id_apply] using RingHom.congr_fun hext b
  ofWittTwoSection p σ hσ

/-- Canonical `δ`-ring homomorphism `A →δ[p] B` upgrading `algebraMap A B` for
`DeltaRing.ofIsLocalization p hS`. -/
@[expose]
noncomputable def algebraMapDeltaRingHom (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] {S : Submonoid A} {B : Type*} [CommRing B] [Algebra A B] [IsLocalization S B]
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) :
    @DeltaRingHom p _ A B _ _ _ (ofIsLocalization p hS) :=
  let _ : DeltaRing p B := ofIsLocalization p hS
  { toRingHom := algebraMap A B
    map_delta' := fun a ↦ by
      have hg := isUnit_map_wittTwoSection_of_localization hS
      change algebraMap A B (delta p a) = (IsLocalization.lift hg (algebraMap A B a)).coeff 1
      rw [IsLocalization.lift_eq hg a, RingHom.comp_apply, TruncatedWittVector.map_coeff,
        wittTwoSection_coeff_one] }

section LocalizationAPI
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  {S : Submonoid A} {B : Type*} [CommRing B] [Algebra A B] [IsLocalization S B]
/-- Evaluation of `algebraMapDeltaRingHom` agrees with `algebraMap A B`. -/
theorem algebraMapDeltaRingHom_apply
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) (a : A) :
    let _ : DeltaRing p B := ofIsLocalization p hS
    algebraMapDeltaRingHom p hS a = algebraMap A B a := rfl

/-- The underlying ring homomorphism of `DeltaRing.algebraMapDeltaRingHom` is `algebraMap A B`. -/
@[simp]
theorem algebraMapDeltaRingHom_toRingHom
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) :
    @DeltaRingHom.toRingHom p _ A B _ _ _ (ofIsLocalization p hS)
      (algebraMapDeltaRingHom p hS) = algebraMap A B := rfl

/-- `algebraMap A B` commutes with `DeltaRing.delta` under `ofIsLocalization p hS`. -/
theorem delta_algebraMap_ofIsLocalization
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) (a : A) :
    @delta p _ B _ (ofIsLocalization p hS) (algebraMap A B a) = algebraMap A B (delta p a) := by
  let _ : DeltaRing p B := ofIsLocalization p hS
  exact ((algebraMapDeltaRingHom p hS).map_delta a).symm

/-- `algebraMap A B` commutes with `DeltaRing.frobeniusLift` under `ofIsLocalization p hS`. -/
theorem frobeniusLift_algebraMap_ofIsLocalization
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) (a : A) :
    @frobeniusLift p _ B _ (ofIsLocalization p hS) (algebraMap A B a) =
      algebraMap A B (frobeniusLift p a) := by
  let _ : DeltaRing p B := ofIsLocalization p hS
  exact ((algebraMapDeltaRingHom p hS).map_frobeniusLift a).symm

/-- Explicit fraction formula for `DeltaRing.delta` on `IsLocalization.mk' B a s`:
`δ(a / s) = φ(s)⁻¹ * (δ(a) - (a / s) ^ p * δ(s))`. -/
theorem delta_mk' (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A))))
    (a : A) (s : S) :
    @delta p _ B _ (ofIsLocalization p hS) (IsLocalization.mk' B a s) =
      ↑(hS s).unit⁻¹ *
        (algebraMap A B (delta p a) -
          IsLocalization.mk' B a s ^ p * algebraMap A B (delta p (s : A))) := by
  let _ : DeltaRing p B := ofIsLocalization p hS
  let u : Bˣ := (IsLocalization.map_units B s).unit
  have hu : (u : B) = algebraMap A B (s : A) := rfl
  have hmk : IsLocalization.mk' B a s = algebraMap A B a * (↑u⁻¹ : B) := by
    apply u.mul_left_inj.mp
    rw [mul_assoc, Units.inv_mul, mul_one, hu, IsLocalization.mk'_spec]
  have hv_eq : Units.map (frobeniusLift p).toMonoidHom u = (hS s).unit := by
    ext
    change frobeniusLift p (algebraMap A B (s : A)) = algebraMap A B (frobeniusLift p (s : A))
    exact frobeniusLift_algebraMap_ofIsLocalization hS (s : A)
  rw [hmk, delta_mul_units_inv, hv_eq, delta_algebraMap_ofIsLocalization hS a, hu,
    delta_algebraMap_ofIsLocalization hS (s : A), ← mul_pow]

/-- Explicit fraction formula for `DeltaRing.frobeniusLift` on `IsLocalization.mk' B a s`:
`φ(a / s) = φ(a) * φ(s)⁻¹`. -/
theorem frobeniusLift_mk' (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A))))
    (a : A) (s : S) :
    @frobeniusLift p _ B _ (ofIsLocalization p hS) (IsLocalization.mk' B a s) =
      algebraMap A B (frobeniusLift p a) * ↑(hS s).unit⁻¹ := by
  let _ : DeltaRing p B := ofIsLocalization p hS
  apply (hS s).unit.mul_left_inj.mp
  have hv : ((hS s).unit : B) = frobeniusLift p (algebraMap A B (s : A)) :=
    (frobeniusLift_algebraMap_ofIsLocalization hS (s : A)).symm
  rw [mul_assoc, Units.inv_mul, mul_one, hv, ← map_mul, IsLocalization.mk'_spec,
    frobeniusLift_algebraMap_ofIsLocalization hS a]

/-- Universal localization lift `B →δ[p] C` of a `δ`-ring homomorphism `g : A →δ[p] C` sending
`S` into units of `C`. -/
@[expose]
noncomputable def liftDeltaRingHom
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) {C : Type*} [CommRing C]
    [DeltaRing p C] (g : A →δ[p] C) (hg : ∀ s : S, IsUnit (g (s : A))) :
    @DeltaRingHom p _ B C _ _ (ofIsLocalization p hS) _ :=
  let _ : DeltaRing p B := ofIsLocalization p hS
  let f : B →+* C := IsLocalization.lift (g := g.toRingHom) hg
  { toRingHom := f
    map_delta' := fun b ↦ by
      obtain ⟨⟨a, s⟩, hbs⟩ := IsLocalization.surj S b
      have hb : b = IsLocalization.mk' B a s := IsLocalization.eq_mk'_iff_mul_eq.mpr hbs
      rw [hb]
      let u : Cˣ := (hg s).unit
      have hu : (u : C) = g (s : A) := rfl
      have hf_mk : f (IsLocalization.mk' B a s) = g a * ↑u⁻¹ := by
        apply u.mul_left_inj.mp
        rw [mul_assoc, Units.inv_mul, mul_one, hu, ← g.toRingHom_apply,
          ← IsLocalization.lift_eq (S := B) (g := g.toRingHom) hg (s : A), ← map_mul,
          IsLocalization.mk'_spec, IsLocalization.lift_eq (g := g.toRingHom) hg a,
          g.toRingHom_apply]
      let v : Cˣ := Units.map (frobeniusLift p).toMonoidHom u
      have hf_inv : f ↑(hS s).unit⁻¹ = (↑v⁻¹ : C) := by
        apply v.mul_left_inj.mp
        have hv : (v : C) = f ↑(hS s).unit := by
          change frobeniusLift p (g (s : A)) = f (algebraMap A B (frobeniusLift p (s : A)))
          rw [IsLocalization.lift_eq (g := g.toRingHom) hg, g.toRingHom_apply,
            g.map_frobeniusLift]
        rw [Units.inv_mul, hv, ← map_mul, Units.inv_mul, map_one]
      change f (@delta p _ B _ (ofIsLocalization p hS) (IsLocalization.mk' B a s)) =
        delta p (f (IsLocalization.mk' B a s))
      rw [delta_mk' hS a s, map_mul, map_sub, map_mul, map_pow, hf_inv, hf_mk,
        IsLocalization.lift_eq (g := g.toRingHom) hg (delta p a),
        IsLocalization.lift_eq (g := g.toRingHom) hg (delta p (s : A)),
        g.toRingHom_apply, g.toRingHom_apply, g.map_delta, g.map_delta, ← hu, mul_pow,
        ← delta_mul_units_inv (g a) u] }

/-- Underlying function of `DeltaRing.liftDeltaRingHom` agrees with `IsLocalization.lift`. -/
theorem liftDeltaRingHom_def
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) {C : Type*} [CommRing C]
    [DeltaRing p C] (g : A →δ[p] C) (hg : ∀ s : S, IsUnit (g (s : A))) :
    ⇑(liftDeltaRingHom hS g hg) = IsLocalization.lift (S := B) (g := g.toRingHom) hg := rfl

/-- `DeltaRing.liftDeltaRingHom` restricts along `algebraMap A B` to the given morphism `g`. -/
@[simp, grind =]
theorem liftDeltaRingHom_algebraMap
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) {C : Type*} [CommRing C]
    [DeltaRing p C] (g : A →δ[p] C) (hg : ∀ s : S, IsUnit (g (s : A))) (a : A) :
    liftDeltaRingHom hS g hg (algebraMap A B a) = g a :=
  IsLocalization.lift_eq (g := g.toRingHom) hg a

/-- Composing `DeltaRing.liftDeltaRingHom` with `DeltaRing.algebraMapDeltaRingHom` recovers `g`. -/
@[simp, grind =]
theorem liftDeltaRingHom_comp_algebraMapDeltaRingHom
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) {C : Type*} [CommRing C]
    [DeltaRing p C] (g : A →δ[p] C) (hg : ∀ s : S, IsUnit (g (s : A))) :
    @DeltaRingHom.comp p _ A B C _ _ _ _ (ofIsLocalization p hS) _
        (liftDeltaRingHom hS g hg) (algebraMapDeltaRingHom p hS) = g := by
  let _ : DeltaRing p B := ofIsLocalization p hS
  ext a
  exact liftDeltaRingHom_algebraMap hS g hg a

/-- Universal mapping property of `DeltaRing.ofIsLocalization`: `δ`-ring homomorphisms
`B →δ[p] C` correspond bijectively to `δ`-ring homomorphisms `g : A →δ[p] C` mapping `S` into
`Cˣ`. -/
@[expose]
noncomputable def liftDeltaRingHomEquiv
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) (C : Type*) [CommRing C]
    [DeltaRing p C] :
    (@DeltaRingHom p _ B C _ _ (ofIsLocalization p hS) _) ≃
      { g : A →δ[p] C // ∀ s : S, IsUnit (g (s : A)) } :=
  let _ : DeltaRing p B := ofIsLocalization p hS
  { toFun := fun f ↦
      ⟨f.comp (algebraMapDeltaRingHom p hS), fun s ↦
        (IsLocalization.map_units B s).map f.toRingHom⟩
    invFun := fun g ↦ liftDeltaRingHom hS g.val g.property
    left_inv := fun f ↦ by
      ext b
      refine RingHom.congr_fun (IsLocalization.ringHom_ext S ?_) b
      ext a
      exact liftDeltaRingHom_algebraMap hS (f.comp (algebraMapDeltaRingHom p hS)) _ a
    right_inv := fun g ↦ Subtype.ext
        (liftDeltaRingHom_comp_algebraMapDeltaRingHom hS g.val g.property) }

/-- Forward evaluation of `DeltaRing.liftDeltaRingHomEquiv` precomposes with
`DeltaRing.algebraMapDeltaRingHom`. -/
@[simp, grind =]
theorem liftDeltaRingHomEquiv_apply_coe
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) {C : Type*} [CommRing C]
    [DeltaRing p C] (f : @DeltaRingHom p _ B C _ _ (ofIsLocalization p hS) _) :
    (liftDeltaRingHomEquiv hS C f : A →δ[p] C) =
      @DeltaRingHom.comp p _ A B C _ _ _ _ (ofIsLocalization p hS) _
        f (algebraMapDeltaRingHom p hS) := rfl

/-- Inverse evaluation of `DeltaRing.liftDeltaRingHomEquiv` is `DeltaRing.liftDeltaRingHom`. -/
@[simp, grind =]
theorem liftDeltaRingHomEquiv_symm_apply
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) {C : Type*} [CommRing C]
    [DeltaRing p C] (g : { g : A →δ[p] C // ∀ s : S, IsUnit (g (s : A)) }) :
    (liftDeltaRingHomEquiv hS C).symm g = liftDeltaRingHom hS g.val g.property := rfl
end LocalizationAPI

/-- Any two `δ`-ring structures on a localization `B = S⁻¹A` making `algebraMap A B` commute with
`δ` are equal. -/
theorem ext_of_isLocalization {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (S : Submonoid A) {B : Type*} [CommRing B] [Algebra A B] [IsLocalization S B]
    {inst₁ inst₂ : DeltaRing p B}
    (h₁ : ∀ a : A, @delta p _ B _ inst₁ (algebraMap A B a) = algebraMap A B (delta p a))
    (h₂ : ∀ a : A, @delta p _ B _ inst₂ (algebraMap A B a) = algebraMap A B (delta p a)) :
    inst₁ = inst₂ := by
  apply (equivWittTwoSection (p := p) (A := B)).injective
  apply Subtype.ext
  change @wittTwoSection p _ B _ inst₁ = @wittTwoSection p _ B _ inst₂
  refine IsLocalization.ringHom_ext S ?_
  ext a i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ nomatch k) j) i
  · rfl
  · change @delta p _ B _ inst₁ (algebraMap A B a) = @delta p _ B _ inst₂ (algebraMap A B a)
    rw [h₁ a, h₂ a]

/-- Uniqueness of `ofIsLocalization`: any `DeltaRing p B` structure for which `algebraMap A B`
commutes with `δ` equals `ofIsLocalization p hS`. -/
theorem eq_of_isLocalization {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    {S : Submonoid A} {B : Type*} [CommRing B] [Algebra A B] [IsLocalization S B]
    (hS : ∀ s : S, IsUnit (algebraMap A B (frobeniusLift p (s : A)))) (inst : DeltaRing p B)
    (h : ∀ a : A, @delta p _ B _ inst (algebraMap A B a) = algebraMap A B (delta p a)) :
    inst = ofIsLocalization p hS :=
  ext_of_isLocalization S h (delta_algebraMap_ofIsLocalization hS)

/-- Localization of a `δ`-ring `A` at a submonoid `S` preserved setwise by `frobeniusLift p`. -/
@[instance_reducible]
noncomputable def ofIsLocalizationMapsTo (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] {S : Submonoid A} (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]
    (hS : ∀ s ∈ S, frobeniusLift p s ∈ S) : DeltaRing p B :=
  ofIsLocalization p (B :=
      B) fun s ↦ IsLocalization.map_units B ⟨frobeniusLift p s.val, hS s.val s.property⟩

/-- `algebraMap A B` commutes with `DeltaRing.delta` under `ofIsLocalizationMapsTo`. -/
theorem delta_algebraMap_ofIsLocalizationMapsTo {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] {S : Submonoid A} (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]
    (hS : ∀ s ∈ S, frobeniusLift p s ∈ S) (a : A) :
    @delta p _ B _ (ofIsLocalizationMapsTo p B hS) (algebraMap A B a) =
      algebraMap A B (delta p a) :=
  delta_algebraMap_ofIsLocalization
    (fun s ↦ IsLocalization.map_units B ⟨frobeniusLift p s.val, hS s.val s.property⟩) a

/-- Explicit pure-fraction formula for `δ(a / s)` when `S` is stable under `frobeniusLift p`:
`δ(a / s) = (s ^ p * δ(a) - a ^ p * δ(s)) / (s ^ p * φ(s))`. -/
theorem delta_mk'_ofIsLocalizationMapsTo {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] {S : Submonoid A} {B : Type*} [CommRing B] [Algebra A B] [IsLocalization S B]
    (hS : ∀ s ∈ S, frobeniusLift p s ∈ S) (a : A) (s : S) :
    @delta p _ B _ (ofIsLocalizationMapsTo p B hS) (IsLocalization.mk' B a s) =
      IsLocalization.mk' B ((s : A) ^ p * delta p a - a ^ p * delta p (s : A))
        ⟨(s : A) ^ p * frobeniusLift p (s : A), S.mul_mem (S.pow_mem s.property p)
            (hS s.val s.property)⟩ := by
  have hS' : ∀ t : S, IsUnit (algebraMap A B (frobeniusLift p (t : A))) :=
    fun t ↦ IsLocalization.map_units B ⟨frobeniusLift p t.val, hS t.val t.property⟩
  change @delta p _ B _ (ofIsLocalization p hS') (IsLocalization.mk' B a s) = _
  rw [delta_mk' hS' a s]
  let d : S := ⟨(s : A) ^ p * frobeniusLift p (s : A), S.mul_mem (S.pow_mem s.property p)
      (hS s.val s.property)⟩
  apply (IsLocalization.map_units B d).mul_left_inj.mp
  rw [IsLocalization.mk'_spec]
  have hd : algebraMap A B (d : A) =
      (algebraMap A B (s : A)) ^ p * algebraMap A B (frobeniusLift p (s : A)) := by
    change algebraMap A B ((s : A) ^ p * frobeniusLift p (s : A)) = _
    rw [map_mul, map_pow]
  have hφinv : ↑(hS' s).unit⁻¹ * algebraMap A B (frobeniusLift p (s : A)) = 1 :=
    (hS' s).unit.inv_mul
  have hsp : IsLocalization.mk' B a s ^ p * (algebraMap A B (s : A)) ^ p =
      algebraMap A B (a ^ p) := by
    rw [← mul_pow, IsLocalization.mk'_spec, map_pow]
  calc
    (↑(hS' s).unit⁻¹ *
        (algebraMap A B (delta p a) -
          IsLocalization.mk' B a s ^ p * algebraMap A B (delta p (s : A)))) *
        algebraMap A B (d : A) =
      (↑(hS' s).unit⁻¹ * algebraMap A B (frobeniusLift p (s : A))) *
        ((algebraMap A B (s : A)) ^ p * algebraMap A B (delta p a) -
          (IsLocalization.mk' B a s ^ p * (algebraMap A B (s : A)) ^ p) *
            algebraMap A B (delta p (s : A))) := by rw [hd]; ring
    _ = algebraMap A B ((s : A) ^ p * delta p a - a ^ p * delta p (s : A)) := by
      rw [hφinv, one_mul, hsp, map_sub, map_mul, map_mul, map_pow, map_pow]

/-- Localization of a `δ`-ring `A` at any multiplicative submonoid `S ≤ rankOneSubmonoid p A` of
`δ`-constant elements. -/
@[instance_reducible]
noncomputable def ofIsLocalizationRankOne (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] {S : Submonoid A} (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]
    (hS : S ≤ rankOneSubmonoid p A) : DeltaRing p B :=
  ofIsLocalizationMapsTo p B fun s hs ↦ by
    have hcs : IsDeltaConstant p s := hS hs
    exact hcs.frobeniusLift_eq_pow.symm ▸ S.pow_mem hs p

/-- `algebraMap A B` commutes with `DeltaRing.delta` under `ofIsLocalizationRankOne`. -/
theorem delta_algebraMap_ofIsLocalizationRankOne {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] {S : Submonoid A} (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]
    (hS : S ≤ rankOneSubmonoid p A) (a : A) :
    @delta p _ B _ (ofIsLocalizationRankOne p B hS) (algebraMap A B a) =
      algebraMap A B (delta p a) :=
  delta_algebraMap_ofIsLocalizationMapsTo B _ a

/-- Localization of a `δ`-ring `A` at *any* multiplicative submonoid `S` whenever `(p : B)` lies
in the Jacobson radical of the localized ring `B`. -/
@[instance_reducible]
noncomputable def ofIsLocalizationJacobson (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] (S : Submonoid A) {B : Type*} [CommRing B] [Algebra A B] [IsLocalization S B]
    (hp : (p : B) ∈ Ideal.jacobson ⊥) : DeltaRing p B :=
  ofIsLocalization p (S := S) fun s ↦ by
    obtain ⟨u, hu⟩ := (IsLocalization.map_units B s).pow p
    have hφ : algebraMap A B (frobeniusLift p (s : A)) =
        (u : B) * (1 + (p : B) * ((↑u⁻¹ : B) * algebraMap A B (delta p (s : A)))) := by
      rw [frobeniusLift_apply, map_add, map_pow, map_mul, map_natCast, ← hu]
      calc
        (u : B) + (p : B) * algebraMap A B (delta p (s : A)) =
          (u : B) + (p : B) * (((u : B) * (↑u⁻¹ : B)) * algebraMap A B (delta p (s : A))) := by
            rw [Units.mul_inv, one_mul]
        _ = (u : B) * (1 + (p : B) * ((↑u⁻¹ : B) * algebraMap A B (delta p (s : A)))) := by ring
    rw [hφ]
    refine u.isUnit.mul (Ideal.isUnit_of_sub_one_mem_jacobson _ ?_)
    rw [← Ideal.jacobson_bot, add_sub_cancel_left]
    exact (Ideal.jacobson ⊥).mul_mem_right _ hp

/-- Canonical `δ`-ring structure on `Localization.AtPrime P` for any prime ideal `P` of `A`
containing `(p : A)`. -/
@[instance_reducible]
noncomputable def localizationAtPrime (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] {P : Ideal A} [P.IsPrime] (hp : (p : A) ∈ P) :
    DeltaRing p (Localization.AtPrime P) :=
  ofIsLocalizationMapsTo p (Localization.AtPrime P) (S := P.primeCompl) fun s hs ↦ by
    intro hφP
    have hpowP : s ^ p ∈ P := by
      have hsub := P.sub_mem hφP (P.mul_mem_right (delta p s) hp)
      rwa [frobeniusLift_apply, add_sub_cancel_right] at hsub
    exact hs (Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› p hpowP)

/-- On `Localization.AtPrime P` with `(p : A) ∈ P`, `algebraMap A (Localization.AtPrime P)`
commutes with `DeltaRing.delta`. -/
theorem delta_algebraMap_localizationAtPrime {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] {P : Ideal A} [P.IsPrime] (hp : (p : A) ∈ P) (a : A) :
    @delta p _ (Localization.AtPrime P) _ (localizationAtPrime p hp)
        (algebraMap A (Localization.AtPrime P) a) =
      algebraMap A (Localization.AtPrime P) (delta p a) :=
  delta_algebraMap_ofIsLocalizationMapsTo (Localization.AtPrime P) _ a

/-- On `ℤ` at `(p)`, `DeltaRing.localizationAtPrime` coincides with
`DeltaRing.instLocalizationAtPrimeInt`. -/
theorem localizationAtPrime_int_eq (p : ℕ) [Fact p.Prime] :
    localizationAtPrime p (Ideal.mem_span_singleton_self (p : ℤ)) =
      instLocalizationAtPrimeInt p := by
  refine ext_of_isLocalization (Ideal.span {(p : ℤ)}).primeCompl
    (delta_algebraMap_localizationAtPrime (Ideal.mem_span_singleton_self (p : ℤ))) fun n ↦ ?_
  rw [eq_intCast, eq_intCast, delta_intCast, delta_int_def]
end DeltaRing
