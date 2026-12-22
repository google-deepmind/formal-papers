module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Primitive.Basic

/-!
# Cartier–Witt Divisors and the Hodge–Tate Locus

Universal Frobenius and Verschiebung identities on `p`-typical Witt vectors, the unit criterion
over `(p : R) ∈ Ideal.jacobson ⊥`, generalized Cartier divisors, Cartier–Witt divisors, base
change, the Bhatt–Lurie `p`-nilpotence theorem for Cartier–Witt quotients, and the Hodge–Tate
locus together with the automorphism group of the de Rham point in characteristic `p`.

## Main declarations

- `WittVector.frobenius_teichmuller_eq_pow`, `WittVector.verschiebung_pow_p`,
  `WittVector.natCast_p_coeff_zero`, `WittVector.natCast_p_coeff_one`,
  `WittVector.isUnit_iff_isUnit_coeff_zero_of_mem_jacobson`,
  `WittVector.isUnit_iff_isUnit_coeff_zero_of_isNilpotent`
- `AlgebraicGeometry.GeneralizedCartierDivisor`, `AlgebraicGeometry.GeneralizedCartierDivisor.Equiv`
- `AlgebraicGeometry.GeneralizedCartierDivisor.baseChange`,
  `AlgebraicGeometry.GeneralizedCartierDivisor.quotientMap`
- `AlgebraicGeometry.GeneralizedCartierDivisor.IsCartierWitt`,
  `AlgebraicGeometry.CartierWittDivisor`, `AlgebraicGeometry.CartierWittDivisor.deRham`,
  `AlgebraicGeometry.CartierWittDivisor.isNilpotent_natCast_p_quotientRing`
- `AlgebraicGeometry.CartierWittDivisor.IsHodgeTate`,
  `AlgebraicGeometry.CartierWittDivisor.hodgeTateAugmentation`,
  `AlgebraicGeometry.CartierWittDivisor.deRhamQuotientEquiv`,
  `AlgebraicGeometry.CartierWittDivisor.autDeRhamEquiv`,
  `AlgebraicGeometry.CartierWittDivisor.autDeRhamMulEquiv`

## References

* Maximilian Hauck, *A stacky comparison of the Hodge and Nygaard filtrations*, arXiv:2505.03546
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace WittVector

section UniversalIdentities

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

local notation "𝕎" => WittVector p

private theorem frobenius_teichmuller_punit_int (x : MvPolynomial PUnit.{1} ℤ) :
    frobenius (teichmuller p x) = teichmuller p x ^ p := by
  have hrat (y : MvPolynomial PUnit.{1} ℚ) : frobenius (teichmuller p y) = teichmuller p y ^ p :=
    (ghostMap.bijective_of_invertible p (MvPolynomial PUnit.{1} ℚ)).injective <|
      funext fun n ↦ by simp [ghostComponent_frobenius, pow_succ, pow_mul]
  refine map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_frobenius, map_teichmuller, hrat, map_pow, map_teichmuller]

/-- Over any commutative ring `R`, the Witt-vector Frobenius maps `[r]` to `[r] ^ p`. -/
@[simp, grind =] theorem frobenius_teichmuller_eq_pow (r : R) :
    frobenius (teichmuller p r) = teichmuller p r ^ p := by
  let φ : MvPolynomial PUnit.{1} ℤ →+* R := (MvPolynomial.aeval (fun _ : PUnit.{1} ↦ r)).toRingHom
  have hr : φ (MvPolynomial.X PUnit.unit) = r := MvPolynomial.aeval_X _ PUnit.unit
  rw [← hr, ← map_teichmuller p φ, ← map_frobenius, frobenius_teichmuller_punit_int, map_pow]

/-- Over any commutative ring, `(V u) ^ p = p ^ (p - 1) * V (u ^ p)`. -/
@[grind =] theorem verschiebung_pow_p (u : 𝕎 R) :
    verschiebung u ^ p = (p : 𝕎 R) ^ (p - 1) * verschiebung (u ^ p) := by
  simpa only [Nat.sub_add_cancel hp.out.pos] using verschiebung_pow_succ u (p - 1)

variable (R) in
/-- Over any commutative ring `R`, `(p : WittVector p R).coeff 0 = (p : R)`. -/
@[simp, grind =] theorem natCast_p_coeff_zero : (p : WittVector p R).coeff 0 = (p : R) := by
  simpa only [constantCoeff_apply] using map_natCast (constantCoeff (p := p) (R := R)) p

variable (R) in
/-- Over any commutative ring `R`, `(p : WittVector p R).coeff 1 = 1 - (p : R) ^ (p - 1)`. -/
@[simp, grind =] theorem natCast_p_coeff_one :
    (p : WittVector p R).coeff 1 = 1 - (p : R) ^ (p - 1) := by
  have hint : (p : WittVector p ℤ).coeff 1 = 1 - (p : ℤ) ^ (p - 1) := by
    have hghost : ghostComponent 1 (p : WittVector p ℤ) = (p : ℤ) :=
      map_natCast (ghostComponent 1) p
    have hg0 : ghostComponent 0 (frobenius (p : WittVector p ℤ)) =
        (frobenius (p : WittVector p ℤ)).coeff 0 := by
      rw [ghostComponent_apply, wittPolynomial_zero, MvPolynomial.aeval_X]
    rw [← ghostComponent_frobenius, hg0, coeff_frobenius_zero, natCast_p_coeff_zero] at hghost
    have hp_pow : (p : ℤ) ^ p = (p : ℤ) * (p : ℤ) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
    have hmul : (p : ℤ) * ((p : ℤ) ^ (p - 1) + (p : WittVector p ℤ).coeff 1) = (p : ℤ) * 1 := by
      linear_combination hghost - hp_pow
    linarith [mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hmul]
  rw [← map_natCast (map (Int.castRingHom R)) p, map_coeff, hint]; simp

private theorem isUnit_coeff_zero_iterate_frobenius (hpJ : (p : R) ∈ Ideal.jacobson ⊥)
    {x : 𝕎 R} (hx : IsUnit (x.coeff 0)) : ∀ n : ℕ, IsUnit ((frobenius^[n] x).coeff 0)
  | 0 => hx
  | n + 1 => by
    rw [Function.iterate_succ_apply', coeff_frobenius_zero]
    obtain ⟨u, hu⟩ := (isUnit_coeff_zero_iterate_frobenius hpJ hx n).pow p; rw [← hu]
    have hp_mem : (p : R) * ((frobenius^[n] x).coeff 1 * ↑u⁻¹) ∈ Ring.jacobson R := by
      rw [← Ideal.jacobson_bot]; exact Ideal.mul_mem_right _ _ hpJ
    have h1 : IsUnit ((p : R) * ((frobenius^[n] x).coeff 1 * ↑u⁻¹) + 1) := by
      simpa using Ring.mem_jacobson_iff.mp hp_mem 1
    exact (show (u : R) + (p : R) * (frobenius^[n] x).coeff 1 =
      (u : R) * ((p : R) * ((frobenius^[n] x).coeff 1 * ↑u⁻¹) + 1) by
      linear_combination (p : R) * (frobenius^[n] x).coeff 1 * u.mul_inv.symm) ▸ u.isUnit.mul h1

private noncomputable def approxInvStep (x : 𝕎 R)
    (u : ∀ n : ℕ, ((frobenius^[n] x).coeff 0) ∈ IsUnit.submonoid R) : ℕ → 𝕎 R × 𝕎 R
  | 0 => (0, 1)
  | n + 1 =>
    let s := approxInvStep x u n; let c : R := s.2.coeff 0 * ↑(u n).unit⁻¹
    (s.1 + verschiebung^[n] (teichmuller p c), (s.2 - teichmuller p c * frobenius^[n] x).shift 1)

private theorem approxInvStep_spec (x : 𝕎 R)
    (u : ∀ n : ℕ, ((frobenius^[n] x).coeff 0) ∈ IsUnit.submonoid R) (n : ℕ) :
    1 - x * (approxInvStep x u n).1 = verschiebung^[n] (approxInvStep x u n).2 := by
  induction n with
  | zero => simp [approxInvStep]
  | succ n ih =>
    set s := approxInvStep x u n; set c : R := s.2.coeff 0 * ↑(u n).unit⁻¹
    set wn : 𝕎 R := s.2 - teichmuller p c * frobenius^[n] x
    have hwn : wn = verschiebung (wn.shift 1) := by
      rw [← Function.iterate_one verschiebung, ← eq_iterate_verschiebung]; intro i hi
      rw [Nat.lt_one_iff.mp hi, sub_coeff_zero, mul_coeff_zero, teichmuller_coeff_zero]
      have hun : ((frobenius^[n] x).coeff 0) * ↑(u n).unit⁻¹ = 1 := (u n).unit.mul_inv
      linear_combination -s.2.coeff 0 * hun
    have hsub (a b : 𝕎 R) (k : ℕ) :
        verschiebung^[k] a - verschiebung^[k] b = verschiebung^[k] (a - b) := by
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ← AddMonoidHom.map_sub, ihk]
    calc
      1 - x * (approxInvStep x u (n + 1)).1 =
          (1 - x * s.1) - verschiebung^[n] (teichmuller p c) * x := by dsimp [approxInvStep]; ring
      _ = verschiebung^[n] wn := by rw [ih, iterate_verschiebung_mul_left, hsub]
      _ = verschiebung^[n + 1] (approxInvStep x u (n + 1)).2 := by
        rw [hwn, ← Function.iterate_succ_apply]; rfl

private theorem approxInvStep_coeff_eq (x : 𝕎 R)
    (u : ∀ n : ℕ, ((frobenius^[n] x).coeff 0) ∈ IsUnit.submonoid R)
    {i m n : ℕ} (hi : i < m) (hmn : m ≤ n) :
    (approxInvStep x u n).1.coeff i = (approxInvStep x u m).1.coeff i := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hmk ih =>
    have hzero : ∀ j < k,
        ((approxInvStep x u (k + 1)).1 - (approxInvStep x u k).1).coeff j = 0 := fun j hj ↦ by
      rw [show (approxInvStep x u (k + 1)).1 - (approxInvStep x u k).1 =
        verschiebung^[k] (teichmuller p ((approxInvStep x u k).2.coeff 0 * ↑(u k).unit⁻¹)) by
        dsimp only [approxInvStep]; abel]
      exact iterate_verschiebung_coeff_eq_zero _ hj
    exact (le_coeff_eq_iff_le_sub_coeff_eq_zero.mpr hzero i (lt_of_lt_of_le hi hmk)).trans ih

/-- **Unit criterion for Witt vectors over `(p : R) ∈ Ideal.jacobson ⊥`**: a Witt vector is a
unit if and only if its zeroth coordinate is a unit in `R`. -/
theorem isUnit_iff_isUnit_coeff_zero_of_mem_jacobson (hpJ : (p : R) ∈ Ideal.jacobson ⊥)
    {x : 𝕎 R} : IsUnit x ↔ IsUnit (x.coeff 0) := by
  refine ⟨fun h ↦ by simpa using h.map (constantCoeff (p := p) (R := R)), fun hx ↦ ?_⟩
  let u := fun n ↦ isUnit_coeff_zero_iterate_frobenius hpJ hx n
  let y : 𝕎 R := mk p fun n ↦ (approxInvStep x u (n + 1)).1.coeff n
  refine .of_mul_eq_one y (ext fun k ↦ ?_)
  have hinit : init (k + 1) y = init (k + 1) (approxInvStep x u (k + 1)).1 := ext fun i ↦ by
    simp only [init, select, coeff_mk]; split_ifs with hi
    · exact (approxInvStep_coeff_eq x u (Nat.lt_succ_self i) hi).symm
    · rfl
  have h1 := congrArg (fun z : 𝕎 R ↦ z.coeff k) (init_mul x y (k + 1))
  have h2 := congrArg (fun z : 𝕎 R ↦ z.coeff k)
    (init_mul x (approxInvStep x u (k + 1)).1 (k + 1))
  rw [hinit] at h1; simp only [init, select, coeff_mk, Nat.lt_succ_self, ↓reduceIte] at h1 h2
  have hrem : ∀ i < k + 1, ((1 : 𝕎 R) - x * (approxInvStep x u (k + 1)).1).coeff i = 0 :=
    fun i hi ↦ approxInvStep_spec x u (k + 1) ▸ iterate_verschiebung_coeff_eq_zero _ hi
  exact (h1.trans h2.symm).trans
    (le_coeff_eq_iff_le_sub_coeff_eq_zero.mpr hrem k (Nat.lt_succ_self k)).symm

/-- **Unit criterion for Witt vectors over a `p`-nilpotent ring**: a Witt vector is a unit if and
only if its zeroth coordinate is a unit in `R`. -/
theorem isUnit_iff_isUnit_coeff_zero_of_isNilpotent (hpN : IsNilpotent (p : R))
    {x : 𝕎 R} : IsUnit x ↔ IsUnit (x.coeff 0) := by
  refine isUnit_iff_isUnit_coeff_zero_of_mem_jacobson ?_
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]; intro y; obtain ⟨n, hn⟩ := hpN
  have hpy : IsNilpotent (-(p : R) * y) := ⟨n, by rw [mul_pow, neg_pow, hn]; simp⟩
  simpa [sub_neg_eq_add, add_comm] using hpy.isUnit_one_sub

end UniversalIdentities
end WittVector

namespace AlgebraicGeometry
open TensorProduct

/-- A **generalized Cartier divisor** over a commutative ring `R` consists of an invertible
`R`-module `carrier` together with an `R`-linear homomorphism `map : carrier →ₗ[R] R`. -/
structure GeneralizedCartierDivisor (R : Type u) [CommRing R] where
  /-- The underlying `R`-module of the generalized Cartier divisor. -/
  carrier : Type u
  /-- The additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The `R`-module structure on `carrier`. -/
  [module : Module R carrier]
  /-- Invertibility of `carrier` as an `R`-module. -/
  [invertible : Module.Invertible R carrier]
  /-- The `R`-linear structural map from `carrier` to `R`. -/
  map : carrier →ₗ[R] R

attribute [instance] GeneralizedCartierDivisor.addCommGroup GeneralizedCartierDivisor.module
  GeneralizedCartierDivisor.invertible

namespace GeneralizedCartierDivisor
section Basic
variable {R : Type u} [CommRing R]

/-- Principal generalized Cartier divisor associated to `a : R`, with map `x ↦ a * x`. -/
def principal (a : R) : GeneralizedCartierDivisor R := ⟨R, a • LinearMap.id⟩

/-- Definitional unfolding of `GeneralizedCartierDivisor.principal`. -/
theorem principal_def (a : R) : principal a = ⟨R, a • LinearMap.id⟩ := rfl

/-- The structural map of `principal a` is multiplication by `a`. -/
@[simp, grind =] theorem principal_map_apply (a x : R) : (principal a).map x = a * x := rfl

/-- Generalized Cartier divisor attached to an invertible ideal `I : Ideal R`. -/
def ofInvertibleIdeal (I : Ideal R) [Module.Invertible R I] : GeneralizedCartierDivisor R :=
  ⟨I, I.subtype⟩

/-- Definitional unfolding of `GeneralizedCartierDivisor.ofInvertibleIdeal`. -/
theorem ofInvertibleIdeal_def (I : Ideal R) [Module.Invertible R I] :
    ofInvertibleIdeal I = ⟨I, I.subtype⟩ := rfl

/-- The structural map of `ofInvertibleIdeal I` is the subtype inclusion into `R`. -/
@[simp, grind =] theorem ofInvertibleIdeal_map_apply (I : Ideal R) [Module.Invertible R I] (x : I) :
    (ofInvertibleIdeal I).map x = x.val := rfl

/-- The image ideal `LinearMap.range D.map ≤ R` cut out by `D`. -/
def ideal (D : GeneralizedCartierDivisor R) : Ideal R := LinearMap.range D.map

/-- Definitional unfolding of `GeneralizedCartierDivisor.ideal`. -/
theorem ideal_def (D : GeneralizedCartierDivisor R) : D.ideal = LinearMap.range D.map := rfl

/-- Membership criterion for the ideal cut out by a generalized Cartier divisor. -/
@[simp, grind =] theorem mem_ideal_iff {D : GeneralizedCartierDivisor R} {r : R} :
    r ∈ D.ideal ↔ ∃ x : D.carrier, D.map x = r := Iff.rfl

/-- Every value of `D.map` lies in `D.ideal`. -/
theorem map_mem_ideal (D : GeneralizedCartierDivisor R) (x : D.carrier) : D.map x ∈ D.ideal :=
  ⟨x, rfl⟩

/-- The ideal cut out by `principal a` is the principal ideal `Ideal.span {a}`. -/
@[simp, grind =] theorem ideal_principal (a : R) : (principal a).ideal = Ideal.span {a} :=
  Ideal.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ Ideal.mem_span_singleton.mpr ⟨x, hx.symm⟩,
    fun hr ↦ let ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hr; ⟨c, hc.symm⟩⟩

/-- The ideal cut out by `ofInvertibleIdeal I` is `I` itself. -/
@[simp, grind =] theorem ideal_ofInvertibleIdeal (I : Ideal R) [Module.Invertible R I] :
    (ofInvertibleIdeal I).ideal = I :=
  Ideal.ext fun r ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hr ↦ ⟨⟨r, hr⟩, rfl⟩⟩

/-- The quotient ring `R ⧸ D.ideal` cut out by `D`. -/
abbrev quotientRing (D : GeneralizedCartierDivisor R) : Type u := R ⧸ D.ideal

/-- Isomorphism (`Equiv`) between two generalized Cartier divisors over `R`. -/
@[ext] structure Equiv (D₁ D₂ : GeneralizedCartierDivisor R) where
  /-- The underlying `R`-linear equivalence `D₁.carrier ≃ₗ[R] D₂.carrier`. -/
  linearEquiv : D₁.carrier ≃ₗ[R] D₂.carrier
  /-- Compatibility with the structural maps to `R`. -/
  map_comp : D₂.map ∘ₗ linearEquiv.toLinearMap = D₁.map

namespace Equiv

/-- Coercion of an equivalence of generalized Cartier divisors to its underlying `R`-linear
equivalence on carriers. -/
instance instEquivLike {D₁ D₂ : GeneralizedCartierDivisor R} :
    EquivLike (D₁.Equiv D₂) D₁.carrier D₂.carrier where
  coe e := e.linearEquiv
  inv e := e.linearEquiv.symm
  left_inv e := e.linearEquiv.left_inv
  right_inv e := e.linearEquiv.right_inv
  coe_injective' _ _ h _ := by ext x; exact congrFun h x

/-- Coercion application of an equivalence of generalized Cartier divisors agrees with
`e.linearEquiv`. -/
@[simp] theorem coe_apply {D₁ D₂ : GeneralizedCartierDivisor R}
    (e : D₁.Equiv D₂) (x : D₁.carrier) : e x = e.linearEquiv x := rfl

/-- An equivalence of generalized Cartier divisors intertwines the structural maps to `R`. -/
@[simp, grind =] theorem map_linearEquiv_apply {D₁ D₂ : GeneralizedCartierDivisor R}
    (e : D₁.Equiv D₂) (x : D₁.carrier) : D₂.map (e.linearEquiv x) = D₁.map x :=
  DFunLike.congr_fun e.map_comp x

/-- Identity equivalence of a generalized Cartier divisor. -/
def refl (D : GeneralizedCartierDivisor R) : D.Equiv D :=
  ⟨LinearEquiv.refl R D.carrier, LinearMap.comp_id D.map⟩

/-- Definitional unfolding of `GeneralizedCartierDivisor.Equiv.refl`. -/
theorem refl_def (D : GeneralizedCartierDivisor R) :
    refl D = ⟨LinearEquiv.refl R D.carrier, LinearMap.comp_id D.map⟩ := rfl

/-- The underlying linear equivalence of `refl D` is the identity on `D.carrier`. -/
@[simp, grind =] theorem refl_linearEquiv_apply (D : GeneralizedCartierDivisor R) (x : D.carrier) :
    (refl D).linearEquiv x = x := rfl

/-- The identity equivalence inhabits the automorphism type `D.Equiv D`. -/
instance instInhabited (D : GeneralizedCartierDivisor R) : Inhabited (D.Equiv D) := ⟨refl D⟩

/-- Symmetry of equivalences of generalized Cartier divisors. -/
def symm {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) : D₂.Equiv D₁ :=
  ⟨e.linearEquiv.symm,
    LinearMap.ext fun y ↦ by simpa using (e.map_linearEquiv_apply (e.linearEquiv.symm y)).symm⟩

/-- The underlying linear equivalence of `e.symm` is `e.linearEquiv.symm`. -/
theorem symm_def {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) :
    e.symm.linearEquiv = e.linearEquiv.symm := rfl

/-- Application of `e.symm.linearEquiv` agrees with `e.linearEquiv.symm`. -/
@[simp, grind =] theorem symm_linearEquiv_apply {D₁ D₂ : GeneralizedCartierDivisor R}
    (e : D₁.Equiv D₂) (y : D₂.carrier) : e.symm.linearEquiv y = e.linearEquiv.symm y := rfl

/-- The inverse linear equivalence of `e` intertwines the structural maps to `R`. -/
@[simp, grind =] theorem map_linearEquiv_symm_apply {D₁ D₂ : GeneralizedCartierDivisor R}
    (e : D₁.Equiv D₂) (y : D₂.carrier) : D₁.map (e.linearEquiv.symm y) = D₂.map y :=
  e.symm.map_linearEquiv_apply y

/-- Composition of equivalences of generalized Cartier divisors. -/
def trans {D₁ D₂ D₃ : GeneralizedCartierDivisor R} (e₁₂ : D₁.Equiv D₂) (e₂₃ : D₂.Equiv D₃) :
    D₁.Equiv D₃ := ⟨e₁₂.linearEquiv.trans e₂₃.linearEquiv, LinearMap.ext fun x ↦ by simp⟩

/-- The underlying linear equivalence of `e₁₂.trans e₂₃` is `e₁₂.linearEquiv.trans e₂₃.linearEquiv`.
-/
theorem trans_def {D₁ D₂ D₃ : GeneralizedCartierDivisor R} (e₁₂ : D₁.Equiv D₂)
    (e₂₃ : D₂.Equiv D₃) :
    (e₁₂.trans e₂₃).linearEquiv = e₁₂.linearEquiv.trans e₂₃.linearEquiv := rfl

/-- Application of `(e₁₂.trans e₂₃).linearEquiv` is composition of the underlying linear
equivalences. -/
@[simp, grind =] theorem trans_linearEquiv_apply {D₁ D₂ D₃ : GeneralizedCartierDivisor R}
    (e₁₂ : D₁.Equiv D₂) (e₂₃ : D₂.Equiv D₃) (x : D₁.carrier) :
    (e₁₂.trans e₂₃).linearEquiv x = e₂₃.linearEquiv (e₁₂.linearEquiv x) := rfl

/-- Symmetry of equivalences of generalized Cartier divisors is an involution. -/
@[simp] theorem symm_symm {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) :
    e.symm.symm = e := by ext x; rfl

/-- The inverse of the identity equivalence is the identity equivalence. -/
@[simp] theorem symm_refl (D : GeneralizedCartierDivisor R) :
    (refl D).symm = refl D := by ext x; rfl

/-- Left identity law for composition of equivalences of generalized Cartier divisors. -/
@[simp] theorem refl_trans {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) :
    (refl D₁).trans e = e := by ext x; rfl

/-- Right identity law for composition of equivalences of generalized Cartier divisors. -/
@[simp] theorem trans_refl {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) :
    e.trans (refl D₂) = e := by ext x; rfl

/-- Composition of equivalences of generalized Cartier divisors is associative. -/
theorem trans_assoc {D₁ D₂ D₃ D₄ : GeneralizedCartierDivisor R}
    (e₁₂ : D₁.Equiv D₂) (e₂₃ : D₂.Equiv D₃) (e₃₄ : D₃.Equiv D₄) :
    (e₁₂.trans e₂₃).trans e₃₄ = e₁₂.trans (e₂₃.trans e₃₄) := by ext x; rfl

/-- Right inverse law for equivalences of generalized Cartier divisors. -/
@[simp] theorem self_trans_symm {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) :
    e.trans e.symm = refl D₁ := by ext x; simp

/-- Left inverse law for equivalences of generalized Cartier divisors. -/
@[simp] theorem symm_trans_self {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) :
    e.symm.trans e = refl D₂ := by ext y; simp

/-- Inversion reverses the order of composition of equivalences of generalized Cartier divisors. -/
@[simp] theorem symm_trans {D₁ D₂ D₃ : GeneralizedCartierDivisor R}
    (e₁₂ : D₁.Equiv D₂) (e₂₃ : D₂.Equiv D₃) :
    (e₁₂.trans e₂₃).symm = e₂₃.symm.trans e₁₂.symm := by ext x; rfl

/-- Group structure on automorphisms of `D` via `e₁ * e₂ = e₂.trans e₁`. -/
instance instGroup (D : GeneralizedCartierDivisor R) : Group (D.Equiv D) where
  mul e₁ e₂ := e₂.trans e₁
  one := refl D
  inv := symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel e := e.self_trans_symm

/-- Inversion `Equiv.symm` is a bijection between `D₁.Equiv D₂` and `D₂.Equiv D₁`. -/
theorem symm_bijective {D₁ D₂ : GeneralizedCartierDivisor R} :
    Function.Bijective (symm : D₁.Equiv D₂ → D₂.Equiv D₁) :=
  Function.bijective_iff_has_inverse.mpr ⟨symm, symm_symm, symm_symm⟩

/-- Equivalent generalized Cartier divisors cut out equal ideals of `R`. -/
theorem ideal_eq {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) :
    D₁.ideal = D₂.ideal :=
  Ideal.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨e.linearEquiv x, by simp [hx]⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.linearEquiv.symm y, by simp [hy]⟩⟩

/-- Canonical ring isomorphism between the quotient rings of equivalent divisors. -/
def quotientRingEquiv {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) :
    D₁.quotientRing ≃+* D₂.quotientRing := Ideal.quotEquivOfEq e.ideal_eq

/-- Definitional unfolding of `quotientRingEquiv` as `Ideal.quotEquivOfEq`. -/
theorem quotientRingEquiv_def {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) :
    e.quotientRingEquiv = Ideal.quotEquivOfEq e.ideal_eq := rfl

/-- Action of `e.quotientRingEquiv` on quotient classes `Ideal.Quotient.mk`. -/
@[simp, grind =] theorem quotientRingEquiv_mk {D₁ D₂ : GeneralizedCartierDivisor R}
    (e : D₁.Equiv D₂) (r : R) :
    e.quotientRingEquiv (Ideal.Quotient.mk D₁.ideal r) = Ideal.Quotient.mk D₂.ideal r := rfl

/-- Action of `e.quotientRingEquiv.symm` on quotient classes `Ideal.Quotient.mk`. -/
@[simp, grind =] theorem quotientRingEquiv_symm_mk {D₁ D₂ : GeneralizedCartierDivisor R}
    (e : D₁.Equiv D₂) (r : R) :
    e.quotientRingEquiv.symm (Ideal.Quotient.mk D₂.ideal r) = Ideal.Quotient.mk D₁.ideal r := rfl

/-- The quotient ring isomorphism induced by `refl D` is the identity ring isomorphism. -/
@[simp] theorem quotientRingEquiv_refl (D : GeneralizedCartierDivisor R) :
    (refl D).quotientRingEquiv = RingEquiv.refl D.quotientRing := by
  ext r; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl

/-- The quotient ring isomorphism induced by `e.symm` is `e.quotientRingEquiv.symm`. -/
@[simp] theorem quotientRingEquiv_symm {D₁ D₂ : GeneralizedCartierDivisor R}
    (e : D₁.Equiv D₂) : e.symm.quotientRingEquiv = e.quotientRingEquiv.symm := by
  ext r; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl

/-- The quotient ring isomorphism induced by `e₁₂.trans e₂₃` is the composition of the induced
quotient ring isomorphisms. -/
@[simp] theorem quotientRingEquiv_trans {D₁ D₂ D₃ : GeneralizedCartierDivisor R}
    (e₁₂ : D₁.Equiv D₂) (e₂₃ : D₂.Equiv D₃) :
    (e₁₂.trans e₂₃).quotientRingEquiv = e₁₂.quotientRingEquiv.trans e₂₃.quotientRingEquiv := by
  ext r; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl

end Equiv
end Basic

section BaseChange
variable {R S : Type u} [CommRing R] [CommRing S]

/-- Base change of `D` along `f : R →+* S`, with carrier `S ⊗[R] D.carrier`. -/
noncomputable def baseChange (f : R →+* S) (D : GeneralizedCartierDivisor R) :
    GeneralizedCartierDivisor S :=
  let : Algebra R S := f.toAlgebra
  ⟨S ⊗[R] D.carrier, (AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ D.map.baseChange S⟩

/-- Pure tensor constructor `s ⊗ₜ x` in `(D.baseChange f).carrier`. -/
noncomputable def baseChangePure (f : R →+* S) (D : GeneralizedCartierDivisor R) (s : S)
    (x : D.carrier) : (D.baseChange f).carrier :=
  let : Algebra R S := f.toAlgebra; s ⊗ₜ[R] x

/-- Evaluation of the base-changed structural map on a pure tensor `s ⊗ₜ x`. -/
@[simp, grind =] theorem baseChange_map_pure (f : R →+* S) (D : GeneralizedCartierDivisor R)
    (s : S) (x : D.carrier) :
    (D.baseChange f).map (D.baseChangePure f s x) = s * f (D.map x) := by
  let : Algebra R S := f.toAlgebra
  change (AlgebraTensorModule.rid R S S) (s ⊗ₜ[R] D.map x) = s * algebraMap R S (D.map x)
  simp [Algebra.smul_def, mul_comm]

/-- The ideal cut out by `D.baseChange f` is the image ideal `D.ideal.map f`. -/
@[simp, grind =] theorem ideal_baseChange (f : R →+* S) (D : GeneralizedCartierDivisor R) :
    (D.baseChange f).ideal = D.ideal.map f := by
  let : Algebra R S := f.toAlgebra
  let φ : S ⊗[R] D.carrier →ₗ[S] S :=
    (AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ D.map.baseChange S
  change LinearMap.range φ = D.ideal.map (algebraMap R S)
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
  · rintro _ ⟨t, rfl⟩; induction t using TensorProduct.inductionOn with
    | tmul s x =>
      change (D.map x) • s ∈ D.ideal.map (algebraMap R S); rw [Algebra.smul_def, mul_comm]
      exact Ideal.mul_mem_left _ s (Ideal.mem_map_of_mem _ (D.map_mem_ideal x))
    | add u v hu hv => rw [map_add]; exact (D.ideal.map (algebraMap R S)).add_mem hu hv
  · rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ[R] x, by change (D.map x) • (1 : S) = _; rw [Algebra.smul_def, mul_one]⟩

/-- Canonical equivalence `((principal a).baseChange f).Equiv (principal (f a))`. -/
noncomputable def baseChangePrincipalEquiv (f : R →+* S) (a : R) :
    ((principal a).baseChange f).Equiv (principal (f a)) :=
  let : Algebra R S := f.toAlgebra
  ⟨AlgebraTensorModule.rid R S S, AlgebraTensorModule.ext fun s r ↦ by
    let r' : R := r; change algebraMap R S a * (r' • s) = (a * r') • s
    simp [Algebra.smul_def, mul_assoc]⟩

/-- Action of `baseChangePrincipalEquiv f a` on a pure tensor `s ⊗ₜ r`. -/
@[simp, grind =] theorem baseChangePrincipalEquiv_pure (f : R →+* S) (a : R) (s : S) (r : R) :
    (baseChangePrincipalEquiv f a).linearEquiv ((principal a).baseChangePure f s r) =
      s * f r := by
  let : Algebra R S := f.toAlgebra; change r • s = s * algebraMap R S r
  rw [Algebra.smul_def, mul_comm]

/-- Functoriality of `baseChange` across equivalences of generalized Cartier divisors. -/
noncomputable def Equiv.baseChange (f : R →+* S) {D₁ D₂ : GeneralizedCartierDivisor R}
    (e : D₁.Equiv D₂) : (D₁.baseChange f).Equiv (D₂.baseChange f) :=
  let : Algebra R S := f.toAlgebra
  ⟨AlgebraTensorModule.congr (LinearEquiv.refl S S) e.linearEquiv,
    AlgebraTensorModule.ext fun s x ↦ by
      change (D₂.map (e.linearEquiv x)) • s = (D₁.map x) • s; rw [e.map_linearEquiv_apply]⟩

/-- Action of `(e.baseChange f).linearEquiv` on a pure tensor `s ⊗ₜ x`. -/
@[simp, grind =] theorem Equiv.baseChange_linearEquiv_pure (f : R →+* S)
    {D₁ D₂ : GeneralizedCartierDivisor R} (e : D₁.Equiv D₂) (s : S) (x : D₁.carrier) :
    (e.baseChange f).linearEquiv (D₁.baseChangePure f s x) =
      D₂.baseChangePure f s (e.linearEquiv x) := rfl

private theorem Equiv.baseChange_ext (f : R →+* S) {D₁ D₂ : GeneralizedCartierDivisor R}
    {e₁ e₂ : (D₁.baseChange f).Equiv (D₂.baseChange f)}
    (h : ∀ s x, e₁.linearEquiv (D₁.baseChangePure f s x) =
      e₂.linearEquiv (D₁.baseChangePure f s x)) : e₁ = e₂ := by
  let : Algebra R S := f.toAlgebra
  let L : S ⊗[R] D₁.carrier →ₗ[S] S ⊗[R] D₂.carrier := e₁.linearEquiv.toLinearMap
  let R' : S ⊗[R] D₁.carrier →ₗ[S] S ⊗[R] D₂.carrier := e₂.linearEquiv.toLinearMap
  exact Equiv.ext <| LinearEquiv.toLinearMap_injective <|
    (AlgebraTensorModule.ext h : L = R')

/-- Base change preserves the identity equivalence of a generalized Cartier divisor. -/
@[simp] theorem Equiv.baseChange_refl (f : R →+* S) (D : GeneralizedCartierDivisor R) :
    (Equiv.refl D).baseChange f = Equiv.refl (D.baseChange f) :=
  Equiv.baseChange_ext f fun _ _ ↦ rfl

/-- Base change commutes with inversion of equivalences of generalized Cartier divisors. -/
@[simp] theorem Equiv.baseChange_symm (f : R →+* S) {D₁ D₂ : GeneralizedCartierDivisor R}
    (e : D₁.Equiv D₂) : e.symm.baseChange f = (e.baseChange f).symm :=
  Equiv.baseChange_ext f fun _ _ ↦ rfl

/-- Base change preserves composition of equivalences of generalized Cartier divisors. -/
@[simp] theorem Equiv.baseChange_trans (f : R →+* S)
    {D₁ D₂ D₃ : GeneralizedCartierDivisor R} (e₁₂ : D₁.Equiv D₂) (e₂₃ : D₂.Equiv D₃) :
    (e₁₂.trans e₂₃).baseChange f = (e₁₂.baseChange f).trans (e₂₃.baseChange f) :=
  Equiv.baseChange_ext f fun _ _ ↦ rfl

/-- Functorial ring homomorphism `D.quotientRing →+* (D.baseChange f).quotientRing`. -/
noncomputable def quotientMap (f : R →+* S) (D : GeneralizedCartierDivisor R) :
    D.quotientRing →+* (D.baseChange f).quotientRing :=
  Ideal.quotientMap (D.baseChange f).ideal f (by rw [ideal_baseChange]; exact Ideal.le_comap_map)

/-- Definitional unfolding of `GeneralizedCartierDivisor.quotientMap`. -/
theorem quotientMap_def (f : R →+* S) (D : GeneralizedCartierDivisor R) :
    D.quotientMap f = Ideal.quotientMap (D.baseChange f).ideal f
      (by rw [ideal_baseChange]; exact Ideal.le_comap_map) := rfl

/-- Evaluation of `D.quotientMap f` on a quotient class `Ideal.Quotient.mk`. -/
@[simp, grind =] theorem quotientMap_mk (f : R →+* S) (D : GeneralizedCartierDivisor R) (r : R) :
    D.quotientMap f (Ideal.Quotient.mk D.ideal r) =
      Ideal.Quotient.mk (D.baseChange f).ideal (f r) := rfl

/-- Functorial composition law for `GeneralizedCartierDivisor.quotientMap`. -/
@[simp] theorem quotientMap_comp {T : Type u} [CommRing T] (f : R →+* S) (g : S →+* T)
    (D : GeneralizedCartierDivisor R) (r : D.quotientRing) :
    ((D.baseChange f).quotientMap g (D.quotientMap f r)) =
      Ideal.quotEquivOfEq (by simp [Ideal.map_map]) ((D.quotientMap (g.comp f)) r) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl

end BaseChange

section CartierWitt
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]

/-- A generalized Cartier divisor `D` over `WittVector p R` satisfies the **Cartier–Witt**
condition if every `(D.map x).coeff 0` is nilpotent in `R` and the first Witt coordinates
`(D.map x).coeff 1` generate `⊤` in `R`. -/
def IsCartierWitt (D : GeneralizedCartierDivisor (WittVector p R)) : Prop :=
  (∀ x : D.carrier, IsNilpotent ((D.map x).coeff 0)) ∧
    Ideal.span (Set.range fun x : D.carrier ↦ (D.map x).coeff 1) = ⊤

/-- Definitional unfolding of `GeneralizedCartierDivisor.IsCartierWitt`. -/
theorem isCartierWitt_def (D : GeneralizedCartierDivisor (WittVector p R)) :
    D.IsCartierWitt = ((∀ x : D.carrier, IsNilpotent ((D.map x).coeff 0)) ∧
      Ideal.span (Set.range fun x : D.carrier ↦ (D.map x).coeff 1) = ⊤) := rfl

/-- Equivalence characterization of `GeneralizedCartierDivisor.IsCartierWitt`. -/
@[grind =] theorem isCartierWitt_iff {D : GeneralizedCartierDivisor (WittVector p R)} :
    D.IsCartierWitt ↔ (∀ x : D.carrier, IsNilpotent ((D.map x).coeff 0)) ∧
      Ideal.span (Set.range fun x : D.carrier ↦ (D.map x).coeff 1) = ⊤ := Iff.rfl

/-- `IsCartierWitt` is invariant under equivalence of generalized Cartier divisors. -/
theorem Equiv.isCartierWitt_iff {D₁ D₂ : GeneralizedCartierDivisor (WittVector p R)}
    (e : D₁.Equiv D₂) : D₁.IsCartierWitt ↔ D₂.IsCartierWitt := by
  have hrange : (Set.range fun x : D₁.carrier ↦ (D₁.map x).coeff 1) =
      Set.range fun y : D₂.carrier ↦ (D₂.map y).coeff 1 :=
    Set.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨e.linearEquiv x, by simpa using hx⟩,
      fun ⟨y, hy⟩ ↦ ⟨e.linearEquiv.symm y, by simpa using hy⟩⟩
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨fun y ↦ by simpa using h0 (e.linearEquiv.symm y), hrange ▸ h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨fun x ↦ by simpa using h0 (e.linearEquiv x), hrange.symm ▸ h1⟩⟩

/-- Base change along `WittVector.map f` preserves `IsCartierWitt`. -/
theorem IsCartierWitt.baseChange {D : GeneralizedCartierDivisor (WittVector p R)}
    (hD : D.IsCartierWitt) (f : R →+* S) :
    (D.baseChange (WittVector.map f)).IsCartierWitt := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · refine Submodule.span_induction (p := fun z _ ↦ IsNilpotent (z.coeff 0)) ?_ ?_ ?_ ?_
      (ideal_baseChange (WittVector.map f) D ▸ map_mem_ideal _ y)
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; rw [WittVector.map_coeff]; exact (hD.1 x).map f
    · rw [WittVector.zero_coeff]; exact IsNilpotent.zero
    · intro u v _ _ hu hv; rw [WittVector.add_coeff_zero]
      exact (Commute.all _ _).isNilpotent_add hu hv
    · intro c u _ ⟨n, hn⟩
      exact ⟨n, by rw [smul_eq_mul, WittVector.mul_coeff_zero, mul_pow, hn, mul_zero]⟩
  · rw [eq_top_iff, ← Ideal.map_top f, ← hD.2, Ideal.map_span]
    refine Ideal.span_mono ?_; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨D.baseChangePure (WittVector.map f) 1 x, by
      dsimp only; rw [baseChange_map_pure, one_mul, WittVector.map_coeff]⟩

private theorem isNilpotent_pow_mul_right {A : Type*} [CommRing A] {a : A} (ha : IsNilpotent a)
    {m : ℕ} (hm : m ≠ 0) (b : A) : IsNilpotent (a ^ m * b) :=
  let ⟨k, hk⟩ := ha
  ⟨k, by rw [mul_pow, ← pow_mul, mul_comm m k, pow_mul, hk, zero_pow hm, zero_mul]⟩

/-- **Principal Cartier–Witt divisor characterization.** Over any commutative ring `R`,
`(principal ξ).IsCartierWitt` holds iff `ξ.coeff 0` is nilpotent and `ξ.IsDistinguished`. -/
@[simp, grind =] theorem isCartierWitt_principal_iff {ξ : WittVector p R} :
    (principal ξ).IsCartierWitt ↔ IsNilpotent (ξ.coeff 0) ∧ ξ.IsDistinguished := by
  rw [isCartierWitt_iff, WittVector.isDistinguished_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hξ0 : IsNilpotent (ξ.coeff 0) := by simpa using h0 (1 : WittVector p R)
    refine ⟨hξ0, ?_⟩
    obtain ⟨c, n, hn, hcn⟩ : ∃ c n : R, IsNilpotent n ∧ 1 = c * ξ.coeff 1 + n := by
      refine Submodule.span_induction
        (p := fun r _ ↦ ∃ c n : R, IsNilpotent n ∧ r = c * ξ.coeff 1 + n) ?_ ?_ ?_ ?_
        (h1 ▸ Submodule.mem_top)
      · rintro _ ⟨w, rfl⟩; let w' : WittVector p R := w
        refine ⟨w'.coeff 0 ^ p + p * w'.coeff 1, ξ.coeff 0 ^ p * w'.coeff 1,
          isNilpotent_pow_mul_right hξ0 hp.out.ne_zero _, ?_⟩
        change (ξ * w').coeff 1 = _; rw [WittVector.mul_coeff_one]; ring
      · exact ⟨0, 0, IsNilpotent.zero, by simp⟩
      · rintro _ _ _ _ ⟨c₁, n₁, hn₁, rfl⟩ ⟨c₂, n₂, hn₂, rfl⟩
        exact ⟨c₁ + c₂, n₁ + n₂, (Commute.all _ _).isNilpotent_add hn₁ hn₂, by ring⟩
      · rintro s _ _ ⟨c, n, ⟨k, hk⟩, rfl⟩
        exact ⟨s * c, s * n, ⟨k, by rw [mul_pow, hk, mul_zero]⟩, by rw [smul_eq_mul]; ring⟩
    exact isUnit_of_mul_isUnit_right
      ((show c * ξ.coeff 1 = 1 - n by linear_combination -hcn) ▸ hn.isUnit_one_sub)
  · refine ⟨fun w ↦ ?_, Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span ⟨(1 : WittVector p R), by change (ξ * 1).coeff 1 = _; rw [mul_one]⟩) h1⟩
    let w' : WittVector p R := w; change IsNilpotent ((ξ * w').coeff 0)
    obtain ⟨k, hk⟩ := h0; exact ⟨k, by rw [WittVector.mul_coeff_zero, mul_pow, hk, zero_mul]⟩

/-- `principal (p : WittVector p R)` satisfies `IsCartierWitt` iff `(p : R)` is nilpotent. -/
theorem isCartierWitt_principal_natCast_p_iff :
    (principal (p : WittVector p R)).IsCartierWitt ↔ IsNilpotent (p : R) := by
  rw [isCartierWitt_principal_iff, WittVector.isDistinguished_iff,
    WittVector.natCast_p_coeff_zero, WittVector.natCast_p_coeff_one]
  refine ⟨fun h ↦ h.1, fun hpN ↦ ⟨hpN, ?_⟩⟩
  have hp_pow : IsNilpotent ((p : R) ^ (p - 1)) := by
    simpa using isNilpotent_pow_mul_right hpN (Nat.sub_ne_zero_of_lt hp.out.one_lt) (1 : R)
  exact hp_pow.isUnit_one_sub

end CartierWitt
end GeneralizedCartierDivisor

/-- A **Cartier–Witt divisor** over a commutative ring `R` at a prime `p` is an invertible
`WittVector p R`-module equipped with a `WittVector p R`-linear map to `WittVector p R` satisfying
the Cartier–Witt conditions on zeroth and first Witt coordinates. -/
structure CartierWittDivisor (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    extends GeneralizedCartierDivisor (WittVector p R) where
  /-- Every element in the image of `map` has nilpotent zeroth Witt coordinate in `R`. -/
  isNilpotent_coeff_zero : ∀ x : carrier, IsNilpotent ((map x).coeff 0)
  /-- The first Witt coordinates of elements in the image of `map` generate `⊤` in `R`. -/
  span_coeff_one_eq_top : Ideal.span (Set.range fun x : carrier ↦ (map x).coeff 1) = ⊤

namespace CartierWittDivisor
section Basic
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]

/-- Every `CartierWittDivisor` satisfies `GeneralizedCartierDivisor.IsCartierWitt`. -/
theorem isCartierWitt (D : CartierWittDivisor p R) :
    D.toGeneralizedCartierDivisor.IsCartierWitt :=
  ⟨D.isNilpotent_coeff_zero, D.span_coeff_one_eq_top⟩

/-- Promote a `GeneralizedCartierDivisor (WittVector p R)` satisfying `IsCartierWitt`. -/
def ofIsCartierWitt (D : GeneralizedCartierDivisor (WittVector p R)) (hD : D.IsCartierWitt) :
    CartierWittDivisor p R := ⟨D, hD.1, hD.2⟩

/-- Definitional unfolding of `CartierWittDivisor.ofIsCartierWitt`. -/
theorem ofIsCartierWitt_def (D : GeneralizedCartierDivisor (WittVector p R))
    (hD : D.IsCartierWitt) : (ofIsCartierWitt D hD).toGeneralizedCartierDivisor = D := rfl

/-- Principal Cartier–Witt divisor generated by `ξ` with `ξ.coeff 0` nilpotent and
`ξ.IsDistinguished`. -/
noncomputable def principal (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0))
    (h1 : ξ.IsDistinguished) : CartierWittDivisor p R :=
  ofIsCartierWitt (.principal ξ)
    (GeneralizedCartierDivisor.isCartierWitt_principal_iff.mpr ⟨h0, h1⟩)

/-- Definitional unfolding of `CartierWittDivisor.principal`. -/
theorem principal_def (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0))
    (h1 : ξ.IsDistinguished) : (principal ξ h0 h1).toGeneralizedCartierDivisor = .principal ξ :=
  rfl

/-- The structural map of `CartierWittDivisor.principal ξ` is multiplication by `ξ`. -/
@[simp, grind =] theorem principal_map_apply (ξ : WittVector p R) (h0 : IsNilpotent (ξ.coeff 0))
    (h1 : ξ.IsDistinguished) (w : WittVector p R) : (principal ξ h0 h1).map w = ξ * w := rfl

/-- The quotient ring `WittVector p R ⧸ D.ideal` cut out by `D`. -/
abbrev quotientRing (D : CartierWittDivisor p R) : Type u :=
  D.toGeneralizedCartierDivisor.quotientRing

/-- An isomorphism (`Equiv`) of Cartier–Witt divisors. -/
abbrev Equiv (D₁ D₂ : CartierWittDivisor p R) :=
  D₁.toGeneralizedCartierDivisor.Equiv D₂.toGeneralizedCartierDivisor

/-- Base change of a Cartier–Witt divisor along `f : R →+* S` via `WittVector.map f`. -/
noncomputable def baseChange (f : R →+* S) (D : CartierWittDivisor p R) :
    CartierWittDivisor p S :=
  ofIsCartierWitt (D.toGeneralizedCartierDivisor.baseChange (WittVector.map f))
    (D.isCartierWitt.baseChange f)

/-- Definitional unfolding of `CartierWittDivisor.baseChange`. -/
theorem baseChange_def (f : R →+* S) (D : CartierWittDivisor p R) :
    (D.baseChange f).toGeneralizedCartierDivisor =
      D.toGeneralizedCartierDivisor.baseChange (WittVector.map f) := rfl

/-- The ideal cut out by `D.baseChange f` is `D.ideal.map (WittVector.map f)`. -/
@[simp, grind =] theorem ideal_baseChange (f : R →+* S) (D : CartierWittDivisor p R) :
    (D.baseChange f).ideal = D.ideal.map (WittVector.map f) :=
  GeneralizedCartierDivisor.ideal_baseChange (WittVector.map f) D.toGeneralizedCartierDivisor

/-- Functorial ring homomorphism `D.quotientRing →+* (D.baseChange f).quotientRing`. -/
noncomputable def quotientMap (f : R →+* S) (D : CartierWittDivisor p R) :
    D.quotientRing →+* (D.baseChange f).quotientRing :=
  D.toGeneralizedCartierDivisor.quotientMap (WittVector.map f)

/-- Definitional unfolding of `CartierWittDivisor.quotientMap`. -/
theorem quotientMap_def (f : R →+* S) (D : CartierWittDivisor p R) :
    D.quotientMap f = D.toGeneralizedCartierDivisor.quotientMap (WittVector.map f) := rfl

/-- Evaluation of `D.quotientMap f` on a quotient class `Ideal.Quotient.mk`. -/
@[simp, grind =] theorem quotientMap_mk (f : R →+* S) (D : CartierWittDivisor p R)
    (w : WittVector p R) : D.quotientMap f (Ideal.Quotient.mk D.ideal w) =
      Ideal.Quotient.mk (D.baseChange f).ideal (WittVector.map f w) := rfl

variable (p R) in
/-- Canonical **de Rham Cartier–Witt divisor** over a `p`-nilpotent ring `R`, generated by `p`. -/
noncomputable def deRham (hpN : IsNilpotent (p : R)) : CartierWittDivisor p R :=
  ofIsCartierWitt (.principal (p : WittVector p R))
    (GeneralizedCartierDivisor.isCartierWitt_principal_natCast_p_iff.mpr hpN)

/-- Definitional unfolding of `CartierWittDivisor.deRham`. -/
theorem deRham_def (hpN : IsNilpotent (p : R)) :
    (deRham p R hpN).toGeneralizedCartierDivisor = .principal (p : WittVector p R) := rfl

/-- The structural map of `CartierWittDivisor.deRham` is multiplication by `p`. -/
@[simp, grind =] theorem deRham_map_apply (hpN : IsNilpotent (p : R)) (w : WittVector p R) :
    (deRham p R hpN).map w = (p : WittVector p R) * w := rfl

/-- The ideal cut out by `CartierWittDivisor.deRham` is the principal ideal `(p)`. -/
@[simp, grind =] theorem ideal_deRham (hpN : IsNilpotent (p : R)) :
    (deRham p R hpN).ideal = Ideal.span {(p : WittVector p R)} :=
  GeneralizedCartierDivisor.ideal_principal (p : WittVector p R)

/-- Base-changing `deRham p R hpN` along `f : R →+* S` is canonically equivalent to `deRham p S`. -/
noncomputable def baseChangeDeRhamEquiv (f : R →+* S) (hpN : IsNilpotent (p : R)) :
    ((deRham p R hpN).baseChange f).Equiv
      (deRham p S (by simpa only [map_natCast] using hpN.map f)) :=
  (GeneralizedCartierDivisor.baseChangePrincipalEquiv (WittVector.map f)
    (p : WittVector p R)).trans
    ⟨LinearEquiv.refl (WittVector p S) (WittVector p S), LinearMap.ext fun w ↦ by
      let w' : WittVector p S := w
      change (p : WittVector p S) * w' = WittVector.map f (p : WittVector p R) * w'
      rw [map_natCast]⟩

/-- Action of `baseChangeDeRhamEquiv` on a pure tensor `s ⊗ₜ w`. -/
@[simp, grind =] theorem baseChangeDeRhamEquiv_pure (f : R →+* S) (hpN : IsNilpotent (p : R))
    (s : WittVector p S) (w : WittVector p R) :
    (baseChangeDeRhamEquiv f hpN).linearEquiv
      ((deRham p R hpN).toGeneralizedCartierDivisor.baseChangePure (WittVector.map f) s w) =
      s * WittVector.map f w :=
  GeneralizedCartierDivisor.baseChangePrincipalEquiv_pure (WittVector.map f)
    (p : WittVector p R) s w

end Basic

section Nilpotence
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]

variable (p) in
private theorem isNilpotent_teichmuller {r : R} (hr : IsNilpotent r) :
    IsNilpotent (WittVector.teichmuller p r) :=
  let ⟨k, hk⟩ := hr; ⟨k, by rw [← map_pow, hk, WittVector.teichmuller_zero]⟩

/-- **Bhatt–Lurie `p`-nilpotence theorem for Cartier–Witt divisors.** Over any commutative ring `R`
in which `(p : R)` is nilpotent, `(p : D.quotientRing)` is nilpotent for every Cartier–Witt
divisor `D : CartierWittDivisor p R`. -/
theorem isNilpotent_natCast_p_quotientRing (hpN : IsNilpotent (p : R))
    (D : CartierWittDivisor p R) : IsNilpotent (p : D.quotientRing) := by
  let mk : WittVector p R →+* D.quotientRing := Ideal.Quotient.mk D.ideal
  rw [← map_natCast mk p]
  let v : WittVector p R := (p : WittVector p R).shift 1
  have hv : (p : WittVector p R) =
      WittVector.teichmuller p (p : R) + WittVector.verschiebung v := by
    simpa only [WittVector.natCast_p_coeff_zero] using
      WittVector.eq_teichmuller_add_verschiebung_shift (p : WittVector p R)
  obtain ⟨s, hs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (D.span_coeff_one_eq_top ▸ Submodule.mem_top : (1 : R) ∈ _)
  let u : D.carrier → WittVector p R := fun x ↦ (D.map x).shift 1
  have hu (x : D.carrier) :
      D.map x = WittVector.teichmuller p ((D.map x).coeff 0) + WittVector.verschiebung (u x) :=
    WittVector.eq_teichmuller_add_verschiebung_shift (D.map x)
  have hu0 (x : D.carrier) : (u x).coeff 0 = (D.map x).coeff 1 := by
    simp [u, WittVector.shift_coeff]
  let w : WittVector p R := s.sum fun x r ↦ WittVector.teichmuller p r * u x
  have hw0 : w.coeff 0 = 1 := by
    change (WittVector.constantCoeff (p := p) (R := R)) (∑ x ∈ s.support,
      WittVector.teichmuller p (s x) * u x) = 1
    rw [map_sum]; simp only [map_mul, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, hu0]
    simpa only [Finsupp.sum, smul_eq_mul] using hs
  obtain ⟨uw, huw⟩ := (WittVector.isUnit_iff_isUnit_coeff_zero_of_isNilpotent hpN).mpr
    (hw0 ▸ isUnit_one)
  let winv : WittVector p R := ↑uw⁻¹
  have hwinv : winv * w = 1 := by dsimp only [winv]; rw [← huw, Units.inv_mul]
  have hsum_eq :
      (s.sum fun x r ↦ WittVector.verschiebung (v * winv * WittVector.teichmuller p r) *
          WittVector.verschiebung (u x)) =
        (p : WittVector p R) * ((p : WittVector p R) - WittVector.teichmuller p (p : R)) := by
    calc
      (s.sum fun x r ↦ WittVector.verschiebung (v * winv * WittVector.teichmuller p r) *
          WittVector.verschiebung (u x))
        = s.sum fun x r ↦ (p : WittVector p R) *
            WittVector.verschiebung (v * winv * (WittVector.teichmuller p r * u x)) :=
          Finsupp.sum_congr fun x _ ↦ by
            rw [WittVector.verschiebung_mul_verschiebung, mul_assoc]
      _ = (p : WittVector p R) * WittVector.verschiebung (v * winv * w) := by
          dsimp only [w, Finsupp.sum]
          rw [← Finset.mul_sum, ← map_sum WittVector.verschiebung, Finset.mul_sum]
      _ = (p : WittVector p R) * WittVector.verschiebung v := by rw [mul_assoc v, hwinv, mul_one]
      _ = (p : WittVector p R) * ((p : WittVector p R) - WittVector.teichmuller p (p : R)) := by
          rw [show WittVector.verschiebung v =
            (p : WittVector p R) - WittVector.teichmuller p (p : R) by linear_combination -hv]
  have hnil_sum : IsNilpotent (mk (s.sum fun x r ↦
      WittVector.verschiebung (v * winv * WittVector.teichmuller p r) *
        WittVector.verschiebung (u x))) := by
    classical
    dsimp only [Finsupp.sum]; rw [map_sum]
    refine Finset.induction_on s.support (by simp [IsNilpotent.zero]) fun x t hxt ih ↦ ?_
    rw [Finset.sum_insert hxt]
    have hvu : IsNilpotent (mk (WittVector.verschiebung (u x))) := by
      have hmk := congrArg mk (hu x)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (GeneralizedCartierDivisor.map_mem_ideal _ x),
        map_add] at hmk
      rw [show mk (WittVector.verschiebung (u x)) =
        -mk (WittVector.teichmuller p ((D.map x).coeff 0)) by linear_combination -hmk]
      exact ((isNilpotent_teichmuller p (D.isNilpotent_coeff_zero x)).map mk).neg
    obtain ⟨k, hk⟩ := hvu
    exact (Commute.all _ _).isNilpotent_add ⟨k, by rw [map_mul, mul_pow, hk, mul_zero]⟩ ih
  rw [hsum_eq, map_mul, map_sub] at hnil_sum
  obtain ⟨k, hk⟩ := (isNilpotent_teichmuller p hpN).map mk
  obtain ⟨m, hm⟩ : IsNilpotent (mk (p : WittVector p R) ^ 2) := by
    rw [show mk (p : WittVector p R) ^ 2 =
      mk (p : WittVector p R) * (mk (p : WittVector p R) - mk (WittVector.teichmuller p (p : R))) +
        mk (p : WittVector p R) * mk (WittVector.teichmuller p (p : R)) by ring]
    exact (Commute.all _ _).isNilpotent_add hnil_sum ⟨k, by rw [mul_pow, hk, mul_zero]⟩
  exact ⟨2 * m, by rwa [pow_mul]⟩

end Nilpotence

section HodgeTate
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]

/-- A Cartier–Witt divisor `D` over `R` lies in the **Hodge–Tate locus** if `(D.map x).coeff 0 = 0`
for all `x : D.carrier`. -/
def IsHodgeTate (D : CartierWittDivisor p R) : Prop := ∀ x : D.carrier, (D.map x).coeff 0 = 0

/-- Definitional unfolding of `CartierWittDivisor.IsHodgeTate`. -/
theorem isHodgeTate_def (D : CartierWittDivisor p R) :
    D.IsHodgeTate = (∀ x : D.carrier, (D.map x).coeff 0 = 0) := rfl

/-- Equivalence characterization of `CartierWittDivisor.IsHodgeTate`. -/
@[grind =] theorem isHodgeTate_iff {D : CartierWittDivisor p R} :
    D.IsHodgeTate ↔ ∀ x : D.carrier, (D.map x).coeff 0 = 0 := Iff.rfl

/-- `IsHodgeTate` is invariant under equivalence of Cartier–Witt divisors. -/
theorem Equiv.isHodgeTate_iff {D₁ D₂ : CartierWittDivisor p R} (e : D₁.Equiv D₂) :
    D₁.IsHodgeTate ↔ D₂.IsHodgeTate :=
  ⟨fun h y ↦ by simpa using h (e.linearEquiv.symm y),
    fun h x ↦ by simpa using h (e.linearEquiv x)⟩

/-- Base change along `f : R →+* S` preserves `IsHodgeTate`. -/
theorem IsHodgeTate.baseChange {D : CartierWittDivisor p R} (hD : D.IsHodgeTate) (f : R →+* S) :
    (D.baseChange f).IsHodgeTate := fun y ↦ by
  refine Submodule.span_induction (p := fun z _ ↦ z.coeff 0 = 0) ?_ ?_ ?_ ?_
    (ideal_baseChange f D ▸ GeneralizedCartierDivisor.map_mem_ideal _ y)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; rw [WittVector.map_coeff, hD x, map_zero]
  · exact WittVector.zero_coeff p S 0
  · intro u v _ _ hu hv; rw [WittVector.add_coeff_zero, hu, hv, add_zero]
  · intro c u _ hu; rw [smul_eq_mul, WittVector.mul_coeff_zero, hu, mul_zero]

/-- The de Rham Cartier–Witt divisor lies in the Hodge–Tate locus if and only if `(p : R) = 0`. -/
@[simp, grind =] theorem isHodgeTate_deRham_iff (hpN : IsNilpotent (p : R)) :
    (deRham p R hpN).IsHodgeTate ↔ (p : R) = 0 := by
  rw [isHodgeTate_iff]
  refine ⟨fun h ↦ by simpa [WittVector.natCast_p_coeff_zero] using h (1 : WittVector p R),
    fun hp0 w ↦ ?_⟩
  let w' : WittVector p R := w; change ((p : WittVector p R) * w').coeff 0 = 0
  rw [WittVector.mul_coeff_zero, WittVector.natCast_p_coeff_zero, hp0, zero_mul]

/-- Surjective **Hodge–Tate augmentation** `D.quotientRing →+* R` induced by `constantCoeff`. -/
noncomputable def hodgeTateAugmentation {D : CartierWittDivisor p R} (hHT : D.IsHodgeTate) :
    D.quotientRing →+* R :=
  Ideal.Quotient.lift D.ideal (WittVector.constantCoeff (p := p) (R := R))
    (by rintro w ⟨x, rfl⟩; exact hHT x)

/-- Definitional unfolding of `CartierWittDivisor.hodgeTateAugmentation`. -/
theorem hodgeTateAugmentation_def {D : CartierWittDivisor p R} (hHT : D.IsHodgeTate) :
    D.hodgeTateAugmentation hHT =
      Ideal.Quotient.lift D.ideal (WittVector.constantCoeff (p := p) (R := R))
        (by rintro w ⟨x, rfl⟩; exact hHT x) := rfl

/-- Evaluation of `hodgeTateAugmentation` on a quotient class `Ideal.Quotient.mk`. -/
@[simp, grind =] theorem hodgeTateAugmentation_mk {D : CartierWittDivisor p R}
    (hHT : D.IsHodgeTate) (w : WittVector p R) :
    D.hodgeTateAugmentation hHT (Ideal.Quotient.mk D.ideal w) = w.coeff 0 := rfl

/-- `hodgeTateAugmentation` is surjective, with section induced by `WittVector.teichmuller`. -/
theorem hodgeTateAugmentation_surjective {D : CartierWittDivisor p R} (hHT : D.IsHodgeTate) :
    Function.Surjective (D.hodgeTateAugmentation hHT) :=
  fun r ↦ ⟨Ideal.Quotient.mk D.ideal (WittVector.teichmuller p r), rfl⟩

/-- Over a perfect ring `R` of characteristic `p`, `(deRham p R _).quotientRing ≃+* R`. -/
noncomputable def deRhamQuotientEquiv [CharP R p] [PerfectRing R p] :
    (deRham p R ⟨1, by simp⟩).quotientRing ≃+* R :=
  (Ideal.quotEquivOfEq (ideal_deRham (p := p) (R := R) ⟨1, by simp⟩)).trans
    WittVector.quotientPEquiv

/-- Definitional unfolding of `CartierWittDivisor.deRhamQuotientEquiv`. -/
theorem deRhamQuotientEquiv_def [CharP R p] [PerfectRing R p] :
    deRhamQuotientEquiv (p := p) (R := R) =
      (Ideal.quotEquivOfEq (ideal_deRham (p := p) (R := R) ⟨1, by simp⟩)).trans
        WittVector.quotientPEquiv := rfl

/-- Evaluation of `deRhamQuotientEquiv` on a quotient class `Ideal.Quotient.mk`. -/
@[simp, grind =] theorem deRhamQuotientEquiv_mk [CharP R p] [PerfectRing R p]
    (w : WittVector p R) :
    deRhamQuotientEquiv (Ideal.Quotient.mk (deRham p R ⟨1, by simp⟩).ideal w) = w.coeff 0 := rfl

/-- The inverse of `deRhamQuotientEquiv` sends `r` to the class of its Teichmüller lift `[r]`. -/
@[simp, grind =] theorem deRhamQuotientEquiv_symm_apply [CharP R p] [PerfectRing R p] (r : R) :
    (deRhamQuotientEquiv (p := p) (R := R)).symm r =
      Ideal.Quotient.mk (deRham p R ⟨1, by simp⟩).ideal (WittVector.teichmuller p r) :=
  (deRhamQuotientEquiv (p := p) (R := R)).injective <| by
    rw [RingEquiv.apply_symm_apply, deRhamQuotientEquiv_mk, WittVector.teichmuller_coeff_zero]

/-- **Automorphism equivalence of the de Rham Cartier–Witt divisor in characteristic `p`**:
automorphisms of `deRham p R` correspond to Frobenius-invariant units of `WittVector p R`. -/
noncomputable def autDeRhamEquiv [CharP R p] :
    (deRham p R ⟨1, by simp⟩).Equiv (deRham p R ⟨1, by simp⟩) ≃
      { u : (WittVector p R)ˣ // WittVector.frobenius (u : WittVector p R) = 1 } where
  toFun e :=
    let e' : WittVector p R ≃ₗ[WittVector p R] WittVector p R := e.linearEquiv
    let u : (WittVector p R)ˣ := Units.mkOfMulEqOne (e' 1) (e'.symm 1) <| by
      calc
        e' 1 * e'.symm 1 = e'.symm (e' 1 • (1 : WittVector p R)) := (e'.symm.map_smul _ _).symm
        _ = e'.symm (e' 1) := by rw [smul_eq_mul, mul_one]
        _ = 1 := e'.symm_apply_apply 1
    ⟨u, by
      have hm : (p : WittVector p R) * (u : WittVector p R) = (p : WittVector p R) * 1 :=
        e.map_linearEquiv_apply (1 : WittVector p R)
      have hvf : WittVector.verschiebung (WittVector.frobenius (u : WittVector p R)) =
          WittVector.verschiebung (WittVector.frobenius (1 : WittVector p R)) := by
        rw [WittVector.verschiebung_frobenius, WittVector.verschiebung_frobenius]
        linear_combination hm
      simpa using WittVector.verschiebung_injective p R hvf⟩
  invFun u :=
    { linearEquiv := LinearEquiv.ofLinearMap ((u.val : WittVector p R) • LinearMap.id)
        ((↑u.val⁻¹ : WittVector p R) • LinearMap.id)
        (LinearMap.ext fun w ↦ by simp [smul_smul]) (LinearMap.ext fun w ↦ by simp [smul_smul])
      map_comp := LinearMap.ext fun w ↦ by
        let w' : WittVector p R := w
        have hup : (u.val : WittVector p R) * (p : WittVector p R) = (p : WittVector p R) := by
          rw [← WittVector.verschiebung_frobenius, u.property, ← map_one WittVector.frobenius,
            WittVector.verschiebung_frobenius, one_mul]
        change (p : WittVector p R) * ((u.val : WittVector p R) * w') = (p : WittVector p R) * w'
        rw [← mul_assoc, mul_comm (p : WittVector p R), hup] }
  left_inv e := by
    ext w; let e' : WittVector p R ≃ₗ[WittVector p R] WittVector p R := e.linearEquiv
    let w' : WittVector p R := w; change e' 1 * w' = e' w'
    rw [mul_comm, ← smul_eq_mul, ← e'.map_smul, smul_eq_mul, mul_one]
  right_inv u := Subtype.ext (Units.ext (mul_one (u.val : WittVector p R)))

/-- The underlying Witt vector of `autDeRhamEquiv e` is the image of `1` under `e.linearEquiv`. -/
@[simp, grind =] theorem autDeRhamEquiv_apply_coe [CharP R p]
    (e : (deRham p R ⟨1, by simp⟩).Equiv (deRham p R ⟨1, by simp⟩)) :
    ((autDeRhamEquiv e).val : WittVector p R) = e.linearEquiv (1 : WittVector p R) := rfl

/-- The inverse of `autDeRhamEquiv` acts by multiplication by the Frobenius-invariant unit `u`. -/
@[simp, grind =] theorem autDeRhamEquiv_symm_linearEquiv_apply [CharP R p]
    (u : { u : (WittVector p R)ˣ // WittVector.frobenius (u : WittVector p R) = 1 })
    (w : WittVector p R) :
    (autDeRhamEquiv.symm u).linearEquiv w = (u.val : WittVector p R) * w :=
  smul_eq_mul (u.val : WittVector p R) w

variable (p R) in
/-- Frobenius-invariant units `{ u : (WittVector p R)ˣ // F(u) = 1 }` as a subgroup of `(𝕎 R)ˣ`. -/
noncomputable def frobeniusFixedUnits : Subgroup (WittVector p R)ˣ :=
  (Units.map (WittVector.frobenius (p := p) (R := R)).toMonoidHom).ker

/-- Definitional unfolding of `frobeniusFixedUnits`. -/
theorem frobeniusFixedUnits_def :
    frobeniusFixedUnits p R =
      (Units.map (WittVector.frobenius (p := p) (R := R)).toMonoidHom).ker := rfl

/-- Membership in `frobeniusFixedUnits p R` means `WittVector.frobenius u = 1`. -/
@[simp, grind =] theorem mem_frobeniusFixedUnits_iff (u : (WittVector p R)ˣ) :
    u ∈ frobeniusFixedUnits p R ↔ WittVector.frobenius (u : WittVector p R) = 1 := by
  simp [frobeniusFixedUnits, Units.ext_iff]

/-- **Group isomorphism** between automorphisms of the de Rham Cartier–Witt divisor in
characteristic `p` and `Wˣ[F](R) = frobeniusFixedUnits p R`. -/
noncomputable def autDeRhamMulEquiv [CharP R p] :
    ((deRham p R ⟨1, by simp⟩).Equiv (deRham p R ⟨1, by simp⟩)) ≃* frobeniusFixedUnits p R where
  toFun e := ⟨(autDeRhamEquiv e).val, Units.ext (autDeRhamEquiv e).property⟩
  invFun u := autDeRhamEquiv.symm ⟨u.val, congrArg Units.val u.property⟩
  left_inv e := autDeRhamEquiv.left_inv e
  right_inv u := Subtype.ext <| Units.ext <| mul_one (u.val : WittVector p R)
  map_mul' e₁ e₂ := Subtype.ext <| Units.ext <| by
    let f₁ : WittVector p R ≃ₗ[WittVector p R] WittVector p R := e₁.linearEquiv
    let f₂ : WittVector p R ≃ₗ[WittVector p R] WittVector p R := e₂.linearEquiv
    change f₁ (f₂ 1) = f₁ 1 * f₂ 1
    rw [mul_comm, ← smul_eq_mul, ← f₁.map_smul, smul_eq_mul, mul_one]

/-- The underlying Witt vector of `autDeRhamMulEquiv e` is `e.linearEquiv 1`. -/
@[simp, grind =] theorem autDeRhamMulEquiv_apply_coe [CharP R p]
    (e : (deRham p R ⟨1, by simp⟩).Equiv (deRham p R ⟨1, by simp⟩)) :
    ((autDeRhamMulEquiv e : (WittVector p R)ˣ) : WittVector p R) =
      e.linearEquiv (1 : WittVector p R) := rfl

/-- The inverse of `autDeRhamMulEquiv` acts by multiplication by the Frobenius-invariant unit
`u`. -/
@[simp, grind =] theorem autDeRhamMulEquiv_symm_linearEquiv_apply [CharP R p]
    (u : frobeniusFixedUnits p R) (w : WittVector p R) :
    (autDeRhamMulEquiv.symm u).linearEquiv w =
      ((u : (WittVector p R)ˣ) : WittVector p R) * w :=
  smul_eq_mul ((u : (WittVector p R)ˣ) : WittVector p R) w

end HodgeTate
end CartierWittDivisor

section Witnesses
variable (p : ℕ) [hp : Fact p.Prime]

/-- Domain-authentic `[Nontrivial]` positive witness for `GeneralizedCartierDivisor.IsCartierWitt`
over `ZMod p`. -/
theorem exists_isCartierWitt_zmod :
    Nontrivial (ZMod p) ∧
      ∃ D : GeneralizedCartierDivisor (WittVector p (ZMod p)), D.IsCartierWitt :=
  ⟨ZMod.nontrivial_iff.mpr hp.out.ne_one, .principal (p : WittVector p (ZMod p)),
    GeneralizedCartierDivisor.isCartierWitt_principal_natCast_p_iff.mpr ⟨1, by simp⟩⟩

/-- Domain-authentic `[Nontrivial]` negative witness for `GeneralizedCartierDivisor.IsCartierWitt`
over `ZMod p`. -/
theorem exists_not_isCartierWitt_zmod :
    Nontrivial (ZMod p) ∧
      ∃ D : GeneralizedCartierDivisor (WittVector p (ZMod p)), ¬ D.IsCartierWitt := by
  refine ⟨ZMod.nontrivial_iff.mpr hp.out.ne_one, .principal (1 : WittVector p (ZMod p)), ?_⟩
  rw [GeneralizedCartierDivisor.isCartierWitt_principal_iff, WittVector.isDistinguished_iff,
    WittVector.one_coeff_eq_of_pos p (ZMod p) 1 one_pos]
  exact fun ⟨_, h1⟩ ↦ not_isUnit_zero h1

/-- Domain-authentic `[Nontrivial]` positive witness for `CartierWittDivisor.IsHodgeTate` over
`ZMod p`. -/
theorem exists_isHodgeTate_zmod :
    Nontrivial (ZMod p) ∧ ∃ D : CartierWittDivisor p (ZMod p), D.IsHodgeTate :=
  let hp0 : IsNilpotent (p : ZMod p) := ⟨1, by simp⟩
  ⟨ZMod.nontrivial_iff.mpr hp.out.ne_one, .deRham p (ZMod p) hp0,
    (CartierWittDivisor.isHodgeTate_deRham_iff hp0).mpr (ZMod.natCast_self p)⟩

/-- Domain-authentic `[Nontrivial]` negative witness for `CartierWittDivisor.IsHodgeTate` over
`ZMod (p ^ 2)`, where `(p : ZMod (p ^ 2))` is nilpotent of index `2` but nonzero. -/
theorem exists_not_isHodgeTate_zmod_sq :
    Nontrivial (ZMod (p ^ 2)) ∧
      ∃ D : CartierWittDivisor p (ZMod (p ^ 2)), ¬ D.IsHodgeTate := by
  have hp_lt : p < p ^ 2 := by have := hp.out.one_lt; nlinarith
  have hp_pos := hp.out.pos
  let hp2 : IsNilpotent (p : ZMod (p ^ 2)) := ⟨2, by norm_cast; exact ZMod.natCast_self (p ^ 2)⟩
  refine ⟨ZMod.nontrivial_iff.mpr (by omega), .deRham p (ZMod (p ^ 2)) hp2, ?_⟩
  rw [CartierWittDivisor.isHodgeTate_deRham_iff hp2, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hp_pos hp_lt

end Witnesses
end AlgebraicGeometry
