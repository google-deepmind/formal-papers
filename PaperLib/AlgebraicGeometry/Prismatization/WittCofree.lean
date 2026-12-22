module

public import PaperLib.AlgebraicGeometry.Prismatization.DeltaRing
public import TauCeti.RingTheory.WittVector.Primitive.Basic

import PaperLib.AlgebraicGeometry.Prismatization.CartierWittDivisor

/-!
# Witt Vectors as Cofree `δ`-Rings and Joyal's Adjunction

Joyal's explicit `p`-derivation `wittDelta` on `p`-typical Witt vectors `WittVector p R` over an
arbitrary commutative ring `R`, the canonical `DeltaRing p (WittVector p R)` instance whose
Frobenius lift equals `WittVector.frobenius`, functoriality of `WittVector.map` as a bundled
`δ`-ring homomorphism, and Joyal's cofree `δ`-ring adjunction
`(A →δ[p] WittVector p R) ≃ (A →+* R)` along `WittVector.constantCoeff` together with the ghost
coordinate formula `ghostComponent n (deltaLift p f a) = f ((frobeniusLift p)^[n] a)` and the Witt
comonad comultiplication `wittDeltaComul`.

## Main declarations

- `WittVector.wittDelta`, `WittVector.frobenius_eq_pow_add_p_mul_wittDelta`,
  `WittVector.map_wittDelta`, `WittVector.instDeltaRing`
- `WittVector.frobeniusLift_eq_frobenius`, `WittVector.delta_coeff_zero`,
  `WittVector.deltaRing_isDistinguished_iff`
- `WittVector.mapDeltaRingHom`, `WittVector.deltaLift`, `WittVector.deltaLiftEquiv`,
  `WittVector.ghostComponent_deltaLift`, `WittVector.wittDeltaComul`

## References

* Maximilian Hauck, *A stacky comparison of the Hodge and Nygaard filtrations*, arXiv:2505.03546
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped DeltaRing

namespace WittVector

section WittDelta

variable {p : ℕ} [hp : Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

local notation "𝕎" => WittVector p
private theorem eq_teichmuller_add_verschiebung_mk_succ (x : 𝕎 R) :
    x = teichmuller p (x.coeff 0) + verschiebung (mk p fun n ↦ x.coeff (n + 1)) := by
  ext (_ | n) <;> simp

variable (p) in
/-- Joyal's explicit `p`-derivation on `WittVector p R`, defined for `x = [x₀] + V u` with
`u_n = x_{n + 1}` by `u - p ^ (p - 2) * V (u ^ p) - carry p [x₀] (V u)`. -/
@[expose] noncomputable def wittDelta (x : 𝕎 R) : 𝕎 R :=
  let u : 𝕎 R := mk p fun n ↦ x.coeff (n + 1)
  u - (p : 𝕎 R) ^ (p - 2) * verschiebung (u ^ p) -
    DeltaRing.carry p (teichmuller p (x.coeff 0)) (verschiebung u)

variable (p) in
/-- Explicit unfolding of `WittVector.wittDelta`. -/
theorem wittDelta_def (x : 𝕎 R) :
    wittDelta p x = (let u : 𝕎 R := mk p fun n ↦ x.coeff (n + 1)
      u - (p : 𝕎 R) ^ (p - 2) * verschiebung (u ^ p) -
        DeltaRing.carry p (teichmuller p (x.coeff 0)) (verschiebung u)) := rfl

/-- Over any commutative ring `R`, `frobenius x = x ^ p + p * wittDelta p x`. -/
theorem frobenius_eq_pow_add_p_mul_wittDelta (x : 𝕎 R) :
    frobenius x = x ^ p + (p : 𝕎 R) * wittDelta p x := by
  set u : 𝕎 R := mk p fun n ↦ x.coeff (n + 1)
  have hx : x = teichmuller p (x.coeff 0) + verschiebung u :=
    eq_teichmuller_add_verschiebung_mk_succ x
  have hp_pow : (p : 𝕎 R) * (p : 𝕎 R) ^ (p - 2) = (p : 𝕎 R) ^ (p - 1) := by
    have hsub : p - 2 + 1 = p - 1 := by have := hp.out.two_le; omega
    rw [← pow_succ', hsub]
  have hfx : frobenius x = teichmuller p (x.coeff 0) ^ p + (p : 𝕎 R) * u := by
    conv_lhs => rw [hx]
    rw [map_add, frobenius_teichmuller_eq_pow, frobenius_verschiebung, mul_comm u]
  have hxp : x ^ p = teichmuller p (x.coeff 0) ^ p + (p : 𝕎 R) ^ (p - 1) * verschiebung (u ^ p) +
      (p : 𝕎 R) * DeltaRing.carry p (teichmuller p (x.coeff 0)) (verschiebung u) := by
    conv_lhs => rw [hx]
    rw [DeltaRing.add_pow_eq_add_pow_add_p_mul_carry, verschiebung_pow_p]
  rw [hfx, hxp, wittDelta_def]
  change teichmuller p (x.coeff 0) ^ p + (p : 𝕎 R) * u =
    teichmuller p (x.coeff 0) ^ p + (p : 𝕎 R) ^ (p - 1) * verschiebung (u ^ p) +
      (p : 𝕎 R) * DeltaRing.carry p (teichmuller p (x.coeff 0)) (verschiebung u) +
      (p : 𝕎 R) * (u - (p : 𝕎 R) ^ (p - 2) * verschiebung (u ^ p) -
        DeltaRing.carry p (teichmuller p (x.coeff 0)) (verschiebung u))
  linear_combination hp_pow * verschiebung (u ^ p)

/-- Every ring homomorphism `g : R →+* S` commutes with `WittVector.wittDelta` via `map g`. -/
@[simp, grind =] theorem map_wittDelta (g : R →+* S) (x : 𝕎 R) :
    map g (wittDelta p x) = wittDelta p (map g x) := by
  have hu : map g (mk p fun n ↦ x.coeff (n + 1)) = mk p fun n ↦ (map g x).coeff (n + 1) := by
    ext n; simp [map_coeff]
  rw [wittDelta_def, wittDelta_def]
  simp only [map_sub, map_mul, map_pow, map_natCast, map_verschiebung, DeltaRing.map_carry,
    map_teichmuller, map_coeff, hu]

private theorem isSMulRegular_p_witt_mvPolynomial (σ : Type*) :
    IsSMulRegular (𝕎 (MvPolynomial σ ℤ)) (p : 𝕎 (MvPolynomial σ ℤ)) := fun x y hxy ↦ by
  have hinj_map : Function.Injective
      (map (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ) :
        𝕎 (MvPolynomial σ ℤ) →+* 𝕎 (MvPolynomial σ ℚ)) :=
    map_injective _ (MvPolynomial.map_injective _ Int.cast_injective)
  refine hinj_map ((ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).injective
    (funext fun n ↦ ?_))
  have hxy' : (p : 𝕎 (MvPolynomial σ ℤ)) * x = (p : 𝕎 (MvPolynomial σ ℤ)) * y := by
    simpa only [smul_eq_mul] using hxy
  have hn := congrFun (congrArg ghostMap (congrArg
    (map (MvPolynomial.map (Int.castRingHom ℚ))) hxy')) n
  simp only [map_mul, map_natCast, ghostMap_apply] at hn
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hn

private theorem wittDelta_laws :
    wittDelta p (0 : 𝕎 R) = 0 ∧ wittDelta p (1 : 𝕎 R) = 0 ∧
    (∀ x y : 𝕎 R, wittDelta p (x + y) = wittDelta p x + wittDelta p y - DeltaRing.carry p x y) ∧
    (∀ x y : 𝕎 R, wittDelta p (x * y) = x ^ p * wittDelta p y + y ^ p * wittDelta p x +
      (p : 𝕎 R) * wittDelta p x * wittDelta p y) := by
  let P := MvPolynomial R ℤ
  let instP : DeltaRing p (WittVector p P) :=
    DeltaRing.ofFrobeniusLift p (isSMulRegular_p_witt_mvPolynomial R)
      (frobenius : WittVector p P →+* WittVector p P) (wittDelta p)
      frobenius_eq_pow_add_p_mul_wittDelta
  let q : P →+* R := (MvPolynomial.aeval (id : R → R)).toRingHom
  have hmap_surj : Function.Surjective (map q : WittVector p P →+* WittVector p R) :=
    map_surjective q fun r ↦ ⟨MvPolynomial.X r, MvPolynomial.aeval_X id r⟩
  refine ⟨?_, ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hm := congrArg (map q) (@DeltaRing.delta_zero p _ (WittVector p P) _ instP)
    simpa only [DeltaRing.delta_ofFrobeniusLift, map_wittDelta, map_zero] using hm
  · have hm := congrArg (map q) (@DeltaRing.delta_one p _ (WittVector p P) _ instP)
    simpa only [DeltaRing.delta_ofFrobeniusLift, map_wittDelta, map_one, map_zero] using hm
  · obtain ⟨x₀, rfl⟩ := hmap_surj x; obtain ⟨y₀, rfl⟩ := hmap_surj y
    have hm := congrArg (map q) (@DeltaRing.delta_add p _ (WittVector p P) _ instP x₀ y₀)
    simpa only [DeltaRing.delta_ofFrobeniusLift, map_wittDelta, map_add, map_sub,
      DeltaRing.map_carry] using hm
  · obtain ⟨x₀, rfl⟩ := hmap_surj x; obtain ⟨y₀, rfl⟩ := hmap_surj y
    have hm := congrArg (map q) (@DeltaRing.delta_mul p _ (WittVector p P) _ instP x₀ y₀)
    simpa only [DeltaRing.delta_ofFrobeniusLift, map_wittDelta, map_mul, map_add, map_pow,
      map_natCast] using hm

/-- Value of `WittVector.wittDelta` at `0`. -/
@[simp, grind =] theorem wittDelta_zero : wittDelta p (0 : 𝕎 R) = 0 := wittDelta_laws.1

/-- Value of `WittVector.wittDelta` at `1`. -/
@[simp, grind =] theorem wittDelta_one : wittDelta p (1 : 𝕎 R) = 0 := wittDelta_laws.2.1

/-- Additive carry law for `WittVector.wittDelta`. -/
theorem wittDelta_add (x y : 𝕎 R) :
    wittDelta p (x + y) = wittDelta p x + wittDelta p y - DeltaRing.carry p x y :=
  wittDelta_laws.2.2.1 x y

/-- Multiplicative law for `WittVector.wittDelta`. -/
theorem wittDelta_mul (x y : 𝕎 R) :
    wittDelta p (x * y) = x ^ p * wittDelta p y + y ^ p * wittDelta p x +
      (p : 𝕎 R) * wittDelta p x * wittDelta p y := wittDelta_laws.2.2.2 x y

variable (p R) in
/-- Canonical `δ`-ring structure on `WittVector p R` over any commutative ring `R`, with
`DeltaRing.delta p x = wittDelta p x` and `DeltaRing.frobeniusLift p = WittVector.frobenius`. -/
noncomputable instance instDeltaRing : DeltaRing p (WittVector p R) :=
  ⟨wittDelta p, wittDelta_zero, wittDelta_one, wittDelta_add, wittDelta_mul⟩

/-- On `WittVector p R`, `DeltaRing.delta p` is definitionally `WittVector.wittDelta p`. -/
theorem delta_eq_wittDelta (x : 𝕎 R) : DeltaRing.delta p x = wittDelta p x := rfl

/-- The canonical Frobenius lift of `WittVector p R` as a `δ`-ring equals `WittVector.frobenius`. -/
@[simp, grind =] theorem frobeniusLift_eq_frobenius :
    DeltaRing.frobeniusLift p = (frobenius : 𝕎 R →+* 𝕎 R) := by
  ext x : 1
  rw [DeltaRing.frobeniusLift_apply, delta_eq_wittDelta, frobenius_eq_pow_add_p_mul_wittDelta]

/-- The zeroth Witt coordinate of `DeltaRing.delta p x` is `x.coeff 1`. -/
@[simp, grind =] theorem delta_coeff_zero (x : 𝕎 R) :
    (DeltaRing.delta p x).coeff 0 = x.coeff 1 := by
  change (constantCoeff (p := p) (R := R)) (wittDelta p x) = x.coeff 1; rw [wittDelta_def]
  simp only [map_sub, map_mul, DeltaRing.map_carry, constantCoeff_apply, verschiebung_coeff_zero,
    mul_zero, DeltaRing.carry_zero_right, sub_zero]

/-- Over an `𝔽_p`-algebra `S`, an element `ξ : WittVector p S` is distinguished in the `δ`-ring
`WittVector p S` if and only if `ξ.IsDistinguished` (`IsUnit (ξ.coeff 1)`). -/
@[grind =] theorem deltaRing_isDistinguished_iff [CharP S p] (ξ : 𝕎 S) :
    DeltaRing.IsDistinguished p ξ ↔ ξ.IsDistinguished := by
  rw [DeltaRing.isDistinguished_iff, isUnit_iff_isUnit_coeff_zero, delta_coeff_zero,
    isDistinguished_iff]

variable (p) in
/-- Functoriality of `WittVector` as a bundled `δ`-ring homomorphism `𝕎 R →δ[p] 𝕎 S`. -/
@[expose] noncomputable def mapDeltaRingHom (g : R →+* S) :
    WittVector p R →δ[p] WittVector p S where
  toRingHom := map g
  map_delta' x := map_wittDelta g x

/-- The underlying ring homomorphism of `mapDeltaRingHom p g` is `WittVector.map g`. -/
theorem mapDeltaRingHom_def (g : R →+* S) : (mapDeltaRingHom p g).toRingHom = map g := rfl

/-- Applying `mapDeltaRingHom p g` to a Witt vector agrees with `WittVector.map g`. -/
@[simp, grind =] theorem mapDeltaRingHom_apply (g : R →+* S) (x : 𝕎 R) :
    mapDeltaRingHom p g x = map g x := rfl

/-- Functoriality of `mapDeltaRingHom` on the identity ring homomorphism. -/
@[simp, grind =] theorem mapDeltaRingHom_id :
    mapDeltaRingHom p (RingHom.id R) = DeltaRingHom.id p (𝕎 R) := by ext x; simp

/-- Functoriality of `mapDeltaRingHom` with respect to composition of ring homomorphisms. -/
@[simp, grind =] theorem mapDeltaRingHom_comp (h : S →+* T) (g : R →+* S) :
    mapDeltaRingHom p (h.comp g) = (mapDeltaRingHom p h).comp (mapDeltaRingHom p g) := by
  ext x : 1; ext n; simp [map_coeff]

end WittDelta

section CofreeAdjunction

variable {p : ℕ} [hp : Fact p.Prime] {A B R S : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] [CommRing R] [CommRing S]

local notation "𝕎" => WittVector p
private theorem ghostComponent_eq_of_coeff_lt_zero {x : 𝕎 R} {n : ℕ}
    (hx : ∀ i < n, x.coeff i = 0) :
    ghostComponent n x = (p : R) ^ n * x.coeff n := by
  rw [ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ, tsub_self, pow_zero,
    pow_one]
  have hsum : ∑ i ∈ Finset.range n, (p : R) ^ i * x.coeff i ^ p ^ (n - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [hx i (Finset.mem_range.mp hi), zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
  rw [hsum, zero_add]

private theorem sub_coeff_eq_of_lt_eq {x y : 𝕎 R} {n : ℕ} (h : ∀ i < n, x.coeff i = y.coeff i) :
    (x - y).coeff n = x.coeff n - y.coeff n := by
  let P := MvPolynomial (Fin 2 × ℕ) ℤ
  let X₀ : 𝕎 P := mk p fun i ↦ MvPolynomial.X (0, i)
  let Y₀ : 𝕎 P := mk p fun i ↦ if i < n then MvPolynomial.X (0, i) else MvPolynomial.X (1, i)
  have hXY_lt : ∀ i < n, X₀.coeff i = Y₀.coeff i := fun i hi ↦ by simp only [X₀, Y₀, hi, ↓reduceIte]
  have hghost_sub : ghostComponent n (X₀ - Y₀) = (p : P) ^ n * (X₀ - Y₀).coeff n :=
    ghostComponent_eq_of_coeff_lt_zero (le_coeff_eq_iff_le_sub_coeff_eq_zero.mp hXY_lt)
  have hghost_diff : ghostComponent n X₀ - ghostComponent n Y₀ =
      (p : P) ^ n * (X₀.coeff n - Y₀.coeff n) := by
    rw [ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
      Finset.sum_range_succ, Finset.sum_range_succ, tsub_self, pow_zero, pow_one]
    have hsum : (∑ i ∈ Finset.range n, (p : P) ^ i * X₀.coeff i ^ p ^ (n - i)) =
        ∑ i ∈ Finset.range n, (p : P) ^ i * Y₀.coeff i ^ p ^ (n - i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hXY_lt i (Finset.mem_range.mp hi)]
    rw [hsum]; ring
  have hP : (X₀ - Y₀).coeff n = X₀.coeff n - Y₀.coeff n := by
    rw [← map_sub] at hghost_diff
    exact mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero))
      (hghost_sub.symm.trans hghost_diff)
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    fun ik ↦ if ik.1 = 0 then x.coeff ik.2 else y.coeff ik.2
  have hφX : map φ X₀ = x := by ext i; rw [map_coeff]; exact MvPolynomial.eval₂_X _ _ (0, i)
  have hφY : map φ Y₀ = y := by
    ext i; rw [map_coeff]; simp only [Y₀]; split_ifs with hi
    · exact (MvPolynomial.eval₂_X _ _ (0, i)).trans (h i hi)
    · exact MvPolynomial.eval₂_X _ _ (1, i)
  have hev := congrArg φ hP
  rwa [← map_coeff, map_sub (map φ), hφX, hφY, map_sub, ← map_coeff, hφX, ← map_coeff, hφY] at hev

private theorem init_eq_iff_coeff_lt {x y : 𝕎 R} {n : ℕ} :
    init n x = init n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ext fun i ↦ ?_⟩
  · simpa only [init, select, coeff_mk, hi, ↓reduceIte] using congrArg (fun z : 𝕎 R ↦ z.coeff i) h
  · simp only [init, select, coeff_mk]; split_ifs with hi
    · exact h i hi
    · rfl

private theorem coeff_lt_verschiebung {x y : 𝕎 R} {n : ℕ} (h : ∀ i < n, x.coeff i = y.coeff i) :
    ∀ i < n + 1, (verschiebung x).coeff i = (verschiebung y).coeff i
  | 0, _ => by simp
  | i + 1, hi => by simpa using h i (Nat.lt_of_succ_lt_succ hi)

private theorem coeff_lt_add {x₁ x₂ y₁ y₂ : 𝕎 R} {n : ℕ}
    (hx : ∀ i < n, x₁.coeff i = x₂.coeff i) (hy : ∀ i < n, y₁.coeff i = y₂.coeff i) :
    ∀ i < n, (x₁ + y₁).coeff i = (x₂ + y₂).coeff i := by
  rw [← init_eq_iff_coeff_lt] at hx hy ⊢; rw [init_add, init_add x₂, hx, hy]

private theorem coeff_lt_sub {x₁ x₂ y₁ y₂ : 𝕎 R} {n : ℕ}
    (hx : ∀ i < n, x₁.coeff i = x₂.coeff i) (hy : ∀ i < n, y₁.coeff i = y₂.coeff i) :
    ∀ i < n, (x₁ - y₁).coeff i = (x₂ - y₂).coeff i := by
  rw [← init_eq_iff_coeff_lt] at hx hy ⊢; rw [init_sub, init_sub x₂, hx, hy]

private theorem coeff_lt_mul {x₁ x₂ y₁ y₂ : 𝕎 R} {n : ℕ}
    (hx : ∀ i < n, x₁.coeff i = x₂.coeff i) (hy : ∀ i < n, y₁.coeff i = y₂.coeff i) :
    ∀ i < n, (x₁ * y₁).coeff i = (x₂ * y₂).coeff i := by
  rw [← init_eq_iff_coeff_lt] at hx hy ⊢; rw [init_mul, init_mul x₂, hx, hy]

private theorem coeff_lt_pow {x₁ x₂ : 𝕎 R} (m : ℕ) {n : ℕ}
    (hx : ∀ i < n, x₁.coeff i = x₂.coeff i) :
    ∀ i < n, (x₁ ^ m).coeff i = (x₂ ^ m).coeff i := by
  rw [← init_eq_iff_coeff_lt] at hx ⊢; rw [init_pow, init_pow m x₂, hx]

private theorem coeff_lt_carry {x₁ x₂ y₁ y₂ : 𝕎 R} {n : ℕ}
    (hx : ∀ i < n, x₁.coeff i = x₂.coeff i) (hy : ∀ i < n, y₁.coeff i = y₂.coeff i) :
    ∀ i < n, (DeltaRing.carry p x₁ y₁).coeff i = (DeltaRing.carry p x₂ y₂).coeff i := by
  rw [DeltaRing.carry_def, DeltaRing.carry_def]
  have hsum : ∀ s : Finset ℕ, ∀ i < n,
      (∑ j ∈ s, ((p.choose j / p : ℕ) : 𝕎 R) * x₁ ^ j * y₁ ^ (p - j)).coeff i =
        (∑ j ∈ s, ((p.choose j / p : ℕ) : 𝕎 R) * x₂ ^ j * y₂ ^ (p - j)).coeff i := fun s ↦
    Finset.induction_on s (fun _ _ ↦ rfl) fun j t hjt ih ↦ by
      let c : 𝕎 R := ((p.choose j / p : ℕ) : 𝕎 R)
      have hc : ∀ i < n, c.coeff i = c.coeff i := fun _ _ ↦ rfl
      have hterm := coeff_lt_mul (coeff_lt_mul hc (coeff_lt_pow j hx)) (coeff_lt_pow (p - j) hy)
      intro i hi
      rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
      exact coeff_lt_add hterm ih i hi
  exact hsum _

private theorem wittDelta_sub_coeff {z₁ z₂ : 𝕎 R} {n : ℕ}
    (hz_lt : ∀ i < n + 1, z₁.coeff i = z₂.coeff i) :
    (DeltaRing.delta p z₁).coeff n - (DeltaRing.delta p z₂).coeff n =
      z₁.coeff (n + 1) - z₂.coeff (n + 1) ∧
      ∀ i < n, (DeltaRing.delta p z₁).coeff i = (DeltaRing.delta p z₂).coeff i := by
  let u₁ : 𝕎 R := mk p fun i ↦ z₁.coeff (i + 1)
  let u₂ : 𝕎 R := mk p fun i ↦ z₂.coeff (i + 1)
  have hu : ∀ i < n, u₁.coeff i = u₂.coeff i := fun i hi ↦ hz_lt (i + 1) (Nat.succ_lt_succ hi)
  let b₁ : 𝕎 R := (p : 𝕎 R) ^ (p - 2) * verschiebung (u₁ ^ p) +
    DeltaRing.carry p (teichmuller p (z₁.coeff 0)) (verschiebung u₁)
  let b₂ : 𝕎 R := (p : 𝕎 R) ^ (p - 2) * verschiebung (u₂ ^ p) +
    DeltaRing.carry p (teichmuller p (z₂.coeff 0)) (verschiebung u₂)
  have hb : ∀ i < n + 1, b₁.coeff i = b₂.coeff i := by
    have ht0 : z₁.coeff 0 = z₂.coeff 0 := hz_lt 0 (Nat.succ_pos n)
    have hp2 : ∀ i < n + 1, ((p : 𝕎 R) ^ (p - 2)).coeff i = ((p : 𝕎 R) ^ (p - 2)).coeff i :=
      fun _ _ ↦ rfl
    have ht : ∀ i < n + 1,
        (teichmuller p (z₁.coeff 0)).coeff i = (teichmuller p (z₂.coeff 0)).coeff i :=
      fun _ _ ↦ by rw [ht0]
    exact coeff_lt_add
      (coeff_lt_mul hp2 (coeff_lt_verschiebung (coeff_lt_pow p hu)))
      (coeff_lt_carry ht (coeff_lt_verschiebung hu))
  have hd₁ : DeltaRing.delta p z₁ = u₁ - b₁ := by
    rw [delta_eq_wittDelta, wittDelta_def]; dsimp only [u₁, b₁]; abel
  have hd₂ : DeltaRing.delta p z₂ = u₂ - b₂ := by
    rw [delta_eq_wittDelta, wittDelta_def]; dsimp only [u₂, b₂]; abel
  have hlt_d : ∀ i < n, (DeltaRing.delta p z₁).coeff i = (DeltaRing.delta p z₂).coeff i := by
    rw [hd₁, hd₂]; exact coeff_lt_sub hu fun i hi ↦ hb i (Nat.lt_succ_of_lt hi)
  refine ⟨?_, hlt_d⟩
  have hdiff_eq : DeltaRing.delta p z₁ - DeltaRing.delta p z₂ = (u₁ - u₂) - (b₁ - b₂) := by
    rw [hd₁, hd₂]; abel
  have hu_lt := le_coeff_eq_iff_le_sub_coeff_eq_zero.mp hu
  have hb_le := le_coeff_eq_iff_le_sub_coeff_eq_zero.mp hb
  have hub_lt : ∀ i < n, (u₁ - u₂).coeff i = (b₁ - b₂).coeff i := fun i hi ↦
    (hu_lt i hi).trans (hb_le i (Nat.lt_succ_of_lt hi)).symm
  rw [← sub_coeff_eq_of_lt_eq hlt_d, hdiff_eq, sub_coeff_eq_of_lt_eq hub_lt,
    sub_coeff_eq_of_lt_eq hu, hb_le n (Nat.lt_succ_self n), sub_zero]

private theorem iterate_delta_sub_coeff :
    ∀ (k n : ℕ) {z₁ z₂ : 𝕎 R}, (∀ i < n + k, z₁.coeff i = z₂.coeff i) →
      (∀ i < n, ((DeltaRing.delta p)^[k] z₁).coeff i = ((DeltaRing.delta p)^[k] z₂).coeff i) ∧
        ((DeltaRing.delta p)^[k] z₁).coeff n - ((DeltaRing.delta p)^[k] z₂).coeff n =
          z₁.coeff (n + k) - z₂.coeff (n + k)
  | 0, n, z₁, z₂, h => ⟨by simpa using h, by simp⟩
  | k + 1, n, z₁, z₂, h => by
    have h' : ∀ i < (n + 1) + k, z₁.coeff i = z₂.coeff i := fun i hi ↦ h i (by omega)
    obtain ⟨hlt_k, hcoeff_k⟩ := iterate_delta_sub_coeff k (n + 1) h'
    obtain ⟨hdiff_step, hlt_step⟩ := wittDelta_sub_coeff hlt_k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hidx : (n + 1) + k = n + (k + 1) := by omega
    exact ⟨hlt_step, by rw [hdiff_step, hcoeff_k, hidx]⟩

private theorem iterate_delta_coeff_zero_decomp (z : 𝕎 R) (k : ℕ) :
    ((DeltaRing.delta p)^[k] z).coeff 0 =
      z.coeff k + ((DeltaRing.delta p)^[k] (init k z)).coeff 0 := by
  have hlt : ∀ i < 0 + k, z.coeff i = (init k z).coeff i := fun i hi ↦ by
    rw [zero_add] at hi; simp [init, select, hi]
  have h := (iterate_delta_sub_coeff k 0 hlt).2
  have hcoeff_init : (init k z).coeff (0 + k) = 0 := by simp [init, select]
  rw [zero_add] at h hcoeff_init
  rw [hcoeff_init, sub_zero] at h
  linear_combination h

variable (p) in
private noncomputable def deltaLiftApprox (f : A →+* R) (a : A) : ℕ → 𝕎 R
  | 0 => 0
  | k + 1 =>
    let z := deltaLiftApprox f a k
    mk p fun i ↦
      if i < k then z.coeff i
      else if i = k then f ((DeltaRing.delta p)^[k] a) - ((DeltaRing.delta p)^[k] z).coeff 0
      else 0

private theorem deltaLiftApprox_coeff_lt (f : A →+* R) (a : A) {i m k : ℕ}
    (him : i < m) (hmk : m ≤ k) :
    (deltaLiftApprox p f a k).coeff i = (deltaLiftApprox p f a m).coeff i := by
  induction k, hmk using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hin : i < n := lt_of_lt_of_le him hmn
    simpa only [deltaLiftApprox, coeff_mk, hin, ↓reduceIte] using ih

private theorem init_deltaLiftApprox_self (f : A →+* R) (a : A) (k : ℕ) :
    init k (deltaLiftApprox p f a k) = deltaLiftApprox p f a k := by
  induction k with
  | zero => ext i; simp [deltaLiftApprox, init, select]
  | succ k _ =>
    ext i; simp only [init, select, deltaLiftApprox, coeff_mk]
    by_cases hi : i < k + 1
    · rw [ite_eq_left hi]
    · have hik : ¬ i < k := by omega
      have hne : i ≠ k := by omega
      rw [ite_eq_right hi, ite_eq_right hik, ite_eq_right hne]

variable (p) in
private noncomputable def deltaLiftVec (f : A →+* R) (a : A) : 𝕎 R :=
  mk p fun k ↦ (deltaLiftApprox p f a (k + 1)).coeff k

private theorem init_deltaLiftVec (f : A →+* R) (a : A) (k : ℕ) :
    init k (deltaLiftVec p f a) = deltaLiftApprox p f a k := by
  rw [← init_deltaLiftApprox_self f a k, init_eq_iff_coeff_lt]
  intro i hi
  exact (deltaLiftApprox_coeff_lt f a (Nat.lt_succ_self i) hi).symm

private theorem iterate_delta_deltaLiftVec_coeff_zero (f : A →+* R) (a : A) (k : ℕ) :
    ((DeltaRing.delta p)^[k] (deltaLiftVec p f a)).coeff 0 = f ((DeltaRing.delta p)^[k] a) := by
  rw [iterate_delta_coeff_zero_decomp, init_deltaLiftVec]
  have hmk : (deltaLiftVec p f a).coeff k =
      f ((DeltaRing.delta p)^[k] a) - ((DeltaRing.delta p)^[k] (deltaLiftApprox p f a k)).coeff 0 :=
    by simp [deltaLiftVec, deltaLiftApprox]
  rw [hmk]; abel

private theorem eq_of_iterate_delta_coeff_zero_eq {z₁ z₂ : 𝕎 R}
    (h : ∀ k : ℕ, ((DeltaRing.delta p)^[k] z₁).coeff 0 = ((DeltaRing.delta p)^[k] z₂).coeff 0) :
    z₁ = z₂ := by
  suffices ∀ k : ℕ, ∀ i < k, z₁.coeff i = z₂.coeff i from
    ext fun i ↦ this (i + 1) i (Nat.lt_succ_self i)
  intro k; induction k with
  | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
    · exact ih i him
    · have h1 := iterate_delta_coeff_zero_decomp z₁ i
      have h2 := iterate_delta_coeff_zero_decomp z₂ i
      have hinit : init i z₁ = init i z₂ := init_eq_iff_coeff_lt.mpr ih
      rw [h i, hinit] at h1; linear_combination -h1 + h2

private theorem deltaLiftVec_laws (f : A →+* R) :
    deltaLiftVec p f 0 = 0 ∧ deltaLiftVec p f 1 = 1 ∧
    (∀ a b : A, deltaLiftVec p f (a + b) = deltaLiftVec p f a + deltaLiftVec p f b) ∧
    (∀ a b : A, deltaLiftVec p f (a * b) = deltaLiftVec p f a * deltaLiftVec p f b) ∧
    (∀ a : A, deltaLiftVec p f (DeltaRing.delta p a) = DeltaRing.delta p (deltaLiftVec p f a)) := by
  let ε : FreeDeltaRing p A →δ[p] A := FreeDeltaRing.liftEquiv.symm id
  let φhat : FreeDeltaRing p A →δ[p] WittVector p R :=
    FreeDeltaRing.liftEquiv.symm (deltaLiftVec p f)
  have hcomp_eq : (constantCoeff (p := p) (R := R)).comp φhat.toRingHom = f.comp ε.toRingHom :=
    (MvPolynomial.homEquiv (σ := A × ℕ) (S := R)).injective (funext fun ⟨a, k⟩ ↦ by
      change (φhat (FreeDeltaRing.jet p a k)).coeff 0 = f (ε (FreeDeltaRing.jet p a k))
      rw [FreeDeltaRing.liftEquiv_symm_apply_jet, FreeDeltaRing.liftEquiv_symm_apply_jet]
      exact iterate_delta_deltaLiftVec_coeff_zero f a k)
  have hfactors : ∀ a : A, ∀ P : FreeDeltaRing p A, ε P = a → φhat P = deltaLiftVec p f a := by
    intro a P hPa; refine eq_of_iterate_delta_coeff_zero_eq fun m ↦ ?_
    have hm : (DeltaRing.delta p)^[m] (φhat P) = φhat ((DeltaRing.delta p)^[m] P) ∧
        ε ((DeltaRing.delta p)^[m] P) = (DeltaRing.delta p)^[m] (ε P) := by
      induction m with
      | zero => exact ⟨rfl, rfl⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih.1, φhat.map_delta, ε.map_delta, ih.2]
        exact ⟨rfl, rfl⟩
    rw [hm.1, iterate_delta_deltaLiftVec_coeff_zero, ← hPa, ← hm.2]
    exact RingHom.congr_fun hcomp_eq ((DeltaRing.delta p)^[m] P)
  have hε_of (a : A) : ε (FreeDeltaRing.of p a) = a := FreeDeltaRing.liftEquiv_symm_apply_of id a
  refine ⟨by rw [← hfactors 0 0 (map_zero ε), map_zero],
    by rw [← hfactors 1 1 (map_one ε), map_one], fun a b ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩
  · rw [← hfactors (a + b) (FreeDeltaRing.of p a + FreeDeltaRing.of p b)
      (by rw [map_add, hε_of, hε_of]), map_add, hfactors a _ (hε_of a), hfactors b _ (hε_of b)]
  · rw [← hfactors (a * b) (FreeDeltaRing.of p a * FreeDeltaRing.of p b)
      (by rw [map_mul, hε_of, hε_of]), map_mul, hfactors a _ (hε_of a), hfactors b _ (hε_of b)]
  · rw [← hfactors (DeltaRing.delta p a) (DeltaRing.delta p (FreeDeltaRing.of p a))
      (by rw [ε.map_delta, hε_of]), φhat.map_delta, hfactors a _ (hε_of a)]

private noncomputable def deltaLiftRingHom (f : A →+* R) : A →+* 𝕎 R :=
  RingHom.mk' ⟨⟨deltaLiftVec p f, (deltaLiftVec_laws f).2.1⟩, (deltaLiftVec_laws f).2.2.2.1⟩
    (deltaLiftVec_laws f).2.2.1

variable (p) in
/-- **Joyal's cofree `δ`-ring lift**: for any `δ`-ring `A` and ring homomorphism `f : A →+* R`,
`deltaLift p f : A →δ[p] WittVector p R` is the unique `δ`-ring homomorphism lifting `f` along
`WittVector.constantCoeff`. -/
noncomputable def deltaLift (f : A →+* R) : A →δ[p] WittVector p R :=
  ⟨deltaLiftRingHom f, (deltaLiftVec_laws f).2.2.2.2⟩

/-- Zeroth Witt coordinate of `WittVector.deltaLift p f a`. -/
@[simp, grind =] theorem coeff_zero_deltaLift (f : A →+* R) (a : A) :
    (deltaLift p f a).coeff 0 = f a :=
  iterate_delta_deltaLiftVec_coeff_zero (p := p) f a 0

/-- Post-composing `(deltaLift p f).toRingHom` with `constantCoeff` recovers `f`. -/
@[simp, grind =] theorem constantCoeff_comp_deltaLift (f : A →+* R) :
    (constantCoeff (p := p) (R := R)).comp (deltaLift p f).toRingHom = f := by
  ext a; exact coeff_zero_deltaLift f a

/-- Uniqueness of the `δ`-ring lift to `WittVector p R`. -/
theorem eq_deltaLift {g : A →δ[p] 𝕎 R} {f : A →+* R} (hg : ∀ a : A, (g a).coeff 0 = f a) :
    g = deltaLift p f := by
  ext a : 1; refine eq_of_iterate_delta_coeff_zero_eq fun k ↦ ?_
  have hgk : (DeltaRing.delta p)^[k] (g a) = g ((DeltaRing.delta p)^[k] a) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, g.map_delta]
  rw [hgk, hg]; exact (iterate_delta_deltaLiftVec_coeff_zero f a k).symm

/-- Lifting `(constantCoeff).comp g.toRingHom` recovers `g : A →δ[p] 𝕎 R`. -/
@[simp, grind =] theorem deltaLift_constantCoeff_comp (g : A →δ[p] 𝕎 R) :
    deltaLift p ((constantCoeff (p := p) (R := R)).comp g.toRingHom) = g :=
  (eq_deltaLift (p := p) (g := g) fun _ ↦ rfl).symm

variable (p A R) in
/-- **Joyal's Cofree `δ`-Ring Adjunction**: post-composition with `WittVector.constantCoeff`
defines a canonical bijection `(A →δ[p] WittVector p R) ≃ (A →+* R)` with inverse `deltaLift p`. -/
@[expose] noncomputable def deltaLiftEquiv : (A →δ[p] WittVector p R) ≃ (A →+* R) :=
  ⟨fun g ↦ (constantCoeff (p := p) (R := R)).comp g.toRingHom,
   fun f ↦ deltaLift p f, deltaLift_constantCoeff_comp, constantCoeff_comp_deltaLift⟩

/-- The forward map of `deltaLiftEquiv` post-composes with `WittVector.constantCoeff`. -/
@[simp, grind =] theorem deltaLiftEquiv_apply (g : A →δ[p] 𝕎 R) :
    deltaLiftEquiv p A R g = (constantCoeff (p := p) (R := R)).comp g.toRingHom := rfl

/-- Pointwise evaluation of `deltaLiftEquiv p A R g` is `(g a).coeff 0`. -/
@[grind =] theorem deltaLiftEquiv_apply_apply (g : A →δ[p] 𝕎 R) (a : A) :
    deltaLiftEquiv p A R g a = (g a).coeff 0 := rfl

/-- The inverse map of `deltaLiftEquiv` is `WittVector.deltaLift p`. -/
@[simp, grind =] theorem deltaLiftEquiv_symm_apply (f : A →+* R) :
    (deltaLiftEquiv p A R).symm f = deltaLift p f := rfl

/-- **Ghost coordinate formula for Joyal's `δ`-lift**: for every `f : A →+* R`, `n : ℕ`, and
`a : A`, the `n`-th ghost coordinate of `deltaLift p f a` equals `f ((frobeniusLift p)^[n] a)`. -/
@[simp, grind =] theorem ghostComponent_deltaLift (f : A →+* R) (n : ℕ) (a : A) :
    ghostComponent n (deltaLift p f a) = f ((DeltaRing.frobeniusLift p)^[n] a) := by
  have hcomm : ∀ k : ℕ, ∀ x : A,
      frobenius^[k] (deltaLift p f x) = deltaLift p f ((DeltaRing.frobeniusLift p)^[k] x) := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        ← RingHom.congr_fun frobeniusLift_eq_frobenius, (deltaLift p f).map_frobeniusLift]
  have hghost_iter : ∀ k : ℕ, ∀ z : 𝕎 R, ghostComponent k z = (frobenius^[k] z).coeff 0 := by
    intro k; induction k with
    | zero => intro z; rw [ghostComponent_apply, wittPolynomial_zero, MvPolynomial.aeval_X]; rfl
    | succ k ih => intro z; rw [← ghostComponent_frobenius, ih, Function.iterate_succ_apply]
  rw [hghost_iter, hcomm, coeff_zero_deltaLift]

/-- Naturality of `deltaLift` in the source `δ`-ring along `h : B →δ[p] A`. -/
@[simp, grind =] theorem deltaLift_comp_deltaRingHom (f : A →+* R) (h : B →δ[p] A) :
    (deltaLift p f).comp h = deltaLift p (f.comp h.toRingHom) :=
  eq_deltaLift fun b ↦ coeff_zero_deltaLift f (h b)

/-- Naturality of `deltaLift` in the target commutative ring along `g : R →+* S`. -/
@[simp, grind =] theorem mapDeltaRingHom_comp_deltaLift (g : R →+* S) (f : A →+* R) :
    (mapDeltaRingHom p g).comp (deltaLift p f) = deltaLift p (g.comp f) :=
  eq_deltaLift fun a ↦ by simp

variable (p R) in
/-- Comultiplication `WittVector p R →δ[p] WittVector p (WittVector p R)` of the Witt comonad,
defined as Joyal's `δ`-lift of `RingHom.id (WittVector p R)`. -/
@[expose] noncomputable def wittDeltaComul :
    WittVector p R →δ[p] WittVector p (WittVector p R) :=
  deltaLift p (RingHom.id (WittVector p R))

/-- Unfolding of `wittDeltaComul p R` as `deltaLift p (RingHom.id (WittVector p R))`. -/
theorem wittDeltaComul_def : wittDeltaComul p R = deltaLift p (RingHom.id (𝕎 R)) := rfl

/-- The zeroth Witt coordinate of `wittDeltaComul p R x` is `x`. -/
@[simp, grind =] theorem coeff_zero_wittComul (x : 𝕎 R) :
    (wittDeltaComul p R x).coeff 0 = x :=
  coeff_zero_deltaLift (RingHom.id (𝕎 R)) x

/-- Right counit identity for the Witt comonad comultiplication `wittDeltaComul`. -/
@[simp, grind =] theorem mapDeltaRingHom_constantCoeff_comp_wittComul :
    (mapDeltaRingHom p (constantCoeff (p := p) (R := R))).comp (wittDeltaComul p R) =
      DeltaRingHom.id p (𝕎 R) := by
  rw [wittDeltaComul_def, mapDeltaRingHom_comp_deltaLift, RingHom.comp_id]
  exact (eq_deltaLift fun _ ↦ rfl).symm

/-- The `n`-th ghost coordinate of `wittDeltaComul p R x` equals `frobenius^[n] x`. -/
@[simp, grind =] theorem ghostComponent_wittComul (n : ℕ) (x : 𝕎 R) :
    ghostComponent n (wittDeltaComul p R x) = frobenius^[n] x := by
  rw [wittDeltaComul_def, ghostComponent_deltaLift, RingHom.id_apply]
  have hfn : (DeltaRing.frobeniusLift p : 𝕎 R → 𝕎 R) = (frobenius : 𝕎 R → 𝕎 R) :=
    congrArg DFunLike.coe (frobeniusLift_eq_frobenius (p := p) (R := R))
  rw [hfn]

end CofreeAdjunction

section Witnesses

variable (p : ℕ) [hp : Fact p.Prime]

/-- Domain-authentic `[Nontrivial]` witness: over the nontrivial ring `ZMod p`, Joyal's `δ`-lift of
`Int.castRingHom (ZMod p)` sends `(p : ℤ)` to `(p : WittVector p (ZMod p)) ≠ 0`, whereas its zeroth
coordinate vanishes in `ZMod p`. -/
theorem exists_nontrivial_deltaLift_zmod :
    Nontrivial (ZMod p) ∧
      deltaLift p (Int.castRingHom (ZMod p)) (p : ℤ) = (p : WittVector p (ZMod p)) ∧
      (deltaLift p (Int.castRingHom (ZMod p)) (p : ℤ)).coeff 0 = 0 ∧
      deltaLift p (Int.castRingHom (ZMod p)) (p : ℤ) ≠ 0 := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
  have hcast : deltaLift p (Int.castRingHom (ZMod p)) (p : ℤ) = (p : WittVector p (ZMod p)) := by
    simpa only [Int.cast_natCast] using map_intCast (deltaLift p (Int.castRingHom (ZMod p))) p
  refine ⟨this, hcast, by simp, hcast ▸ p_ne_zero p (ZMod p)⟩

/-- Domain-authentic `[Nontrivial]` witness: on `WittVector p (ZMod p)`, `DeltaRing.delta p` sends
`(p : WittVector p (ZMod p))` to a unit (`coeff 0 = 1`) while sending `0` to `0` (`¬ IsUnit`). -/
theorem exists_isDistinguished_and_not_witt_zmod :
    Nontrivial (WittVector p (ZMod p)) ∧
      DeltaRing.IsDistinguished p (p : WittVector p (ZMod p)) ∧
      ¬ DeltaRing.IsDistinguished p (0 : WittVector p (ZMod p)) := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [deltaRing_isDistinguished_iff, isDistinguished_iff, coeff_p_one]; exact isUnit_one
  · rw [deltaRing_isDistinguished_iff, isDistinguished_iff, zero_coeff]; exact not_isUnit_zero

end Witnesses

end WittVector
