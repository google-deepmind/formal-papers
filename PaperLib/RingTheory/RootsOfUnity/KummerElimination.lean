module

public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.Algebra.Group.PowerClassGroup.Basic

import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Subalgebra

/-!
# Local Kummer Surjectivity and Local Divisor Presentations

This module develops local-to-global elimination tools for the `r`-th power-class (mod-`r` Kummer)
quotient `TauCeti.powerClassQuotient` (`G ⧸ G^r`, and specifically `Rˣ ⧸ (Rˣ)^r` for a commutative
monoid `R`) together with its quotient class map `TauCeti.powerClassHom` and functorial pushforward
`TauCeti.powerClassMap`.

We prove coprime power descent into arbitrary subgroups of `r`-torsion groups and specialize it to
`TauCeti.powerClassQuotient`. We then introduce finite-index local divisor presentations, global
divisor functions, and diagonal divisor exponent matrices, establish their algebraic closure laws
along with global-to-local divisor factorization and integer linear-combination Kummer elimination,
prove surjectivity of unit and power-class pushforwards along surjective ring homomorphisms out of
local and semilocal rings (together with a concrete counterexample over `ℤ →+* ZMod 5` showing that
locality cannot be dropped), and exhibit non-degenerate rational prime unit examples over
`ℤ ↪ ℚ`.

## Main declarations

* `Subgroup.mem_of_zpow_mem_of_pow_eq_one_of_coprime`,
  `TauCeti.mem_of_zpow_mem_powerClassQuotient_of_coprime`: coprime power descent in `r`-torsion
  groups and in `TauCeti.powerClassQuotient G r`.
* `TauCeti.HasLocalDivisorPresentation`, `TauCeti.globalDivisorFunction`,
  `TauCeti.diagonalDivisorMatrix`: finite-index local divisor presentations, global divisor
  products, and the diagonal divisor exponent matrix on `Fin n × Fin n`, with algebraic closure
  lemmas (`hasLocalDivisorPresentation_one`, `HasLocalDivisorPresentation.mul`,
  `HasLocalDivisorPresentation.inv`, `HasLocalDivisorPresentation.zpow`,
  `globalDivisorFunction_zero`, `globalDivisorFunction_add`, `globalDivisorFunction_neg`,
  `globalDivisorFunction_zsmul`).
* `TauCeti.hasLocalDivisorPresentation_globalDivisorFunction`,
  `TauCeti.zpow_powerClassMap_mem_range_of_linear_combination`,
  `TauCeti.powerClassMap_mem_range_of_linear_combination_coprime`,
  `TauCeti.powerClassMap_mem_range_of_linear_combination_eq_one`,
  `TauCeti.powerClassMap_mem_range_of_single_row`: global-to-local divisor factorization and
  linear-combination power-class (Kummer) elimination.
* `TauCeti.powerClassMap_surjective_of_surjective`,
  `IsLocalRing.units_map_surjective_of_surjective`,
  `TauCeti.powerClassMap_units_surjective_of_isLocalRing`,
  `TauCeti.powerClassMap_units_surjective_of_finite_maximalSpectrum`,
  `TauCeti.not_surjective_powerClassMap_units_int_zmod_five`: surjectivity of `powerClassMap` along
  surjective group homomorphisms and surjective ring homomorphisms out of local and semilocal
  rings, together with sharpness over `ℤ →+* ZMod 5`.
* `Rat.primeUnit`, `TauCeti.hasLocalDivisorPresentation_rat_primeUnit`,
  `TauCeti.not_hasLocalDivisorPresentation_rat_primeUnit_zero`: rational prime units and positive
  and negative local divisor presentation examples along `ℤ ↪ ℚ`.

## References

* Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang, *Centers of Multilinear Forms and Applications*,
  arXiv:2110.07915 (2021) (source licensed under CC BY 4.0).
-/

public section

section CoprimePowerDescent

namespace Subgroup

/-- If `x` is an `r`-torsion element of a group `G` (`x ^ r = 1`), `x ^ Δ` belongs to a subgroup
`H ≤ G`, and `r` is coprime to `Δ.natAbs`, then `x` itself belongs to `H`. -/
theorem mem_of_zpow_mem_of_pow_eq_one_of_coprime {G : Type*} [Group G] (H : Subgroup G) {x : G}
    {r : ℕ} {Δ : ℤ} (hr : x ^ r = 1) (hΔ : x ^ Δ ∈ H) (hcop : Nat.Coprime r Δ.natAbs) : x ∈ H := by
  have hgcd : (r : ℤ).gcd Δ = 1 := by
    simpa [Int.gcd] using hcop
  have hbez : (1 : ℤ) = (r : ℤ) * (r : ℤ).gcdA Δ + Δ * (r : ℤ).gcdB Δ := by
    simpa [hgcd] using Int.gcd_eq_gcd_ab (r : ℤ) Δ
  have hx : x = (x ^ r) ^ (r : ℤ).gcdA Δ * (x ^ Δ) ^ (r : ℤ).gcdB Δ := by
    calc
      x = x ^ (1 : ℤ) := (zpow_one x).symm
      _ = x ^ ((r : ℤ) * (r : ℤ).gcdA Δ + Δ * (r : ℤ).gcdB Δ) := by rw [← hbez]
      _ = x ^ ((r : ℤ) * (r : ℤ).gcdA Δ) * x ^ (Δ * (r : ℤ).gcdB Δ) := zpow_add x _ _
      _ = (x ^ r) ^ (r : ℤ).gcdA Δ * (x ^ Δ) ^ (r : ℤ).gcdB Δ := by
        rw [zpow_mul, zpow_natCast, zpow_mul]
  rw [hr, one_zpow, one_mul] at hx
  rw [hx]
  exact H.zpow_mem hΔ _

end Subgroup

namespace TauCeti

/-- In the `r`-th power-class quotient `TauCeti.powerClassQuotient G r`, if `x ^ Δ` belongs to a
subgroup `H` for an integer exponent `Δ` with `Nat.Coprime r Δ.natAbs`, then `x ∈ H`. -/
theorem mem_of_zpow_mem_powerClassQuotient_of_coprime {G : Type*} [CommGroup G] {r : ℕ}
    (H : Subgroup (powerClassQuotient G r)) {x : powerClassQuotient G r} {Δ : ℤ}
    (hΔ : x ^ Δ ∈ H) (hcop : Nat.Coprime r Δ.natAbs) : x ∈ H :=
  Subgroup.mem_of_zpow_mem_of_pow_eq_one_of_coprime H (powerClassQuotient_pow_eq_one r x) hΔ hcop

end TauCeti

end CoprimePowerDescent

section LocalDivisorAndKummerElimination

namespace TauCeti

section DivisorDefinitions

variable {κ R_x K : Type*} [CommMonoid R_x] [CommMonoid K]

/-- A family `f : κ → Kˣ` has a local divisor presentation at `k ∈ κ` with respect to a monoid
homomorphism `ι_x : R_x →* K`, an active-index embedding `σ : Fin h ↪ Fin n`, local parameters
`s : Fin h → Kˣ`, and an exponent matrix `M : κ → Fin n → ℤ` if there exists a local unit
`u : R_xˣ` such that `f k = Units.map ι_x u * ∏ a : Fin h, s a ^ M k (σ a)`. -/
@[expose]
def HasLocalDivisorPresentation {n h : ℕ} (ι_x : R_x →* K) (σ : Fin h ↪ Fin n) (s : Fin h → Kˣ)
    (M : κ → Fin n → ℤ) (f : κ → Kˣ) (k : κ) : Prop :=
  ∃ u : R_xˣ, f k = Units.map ι_x u * ∏ a : Fin h, s a ^ M k (σ a)

/-- Explicit definition of `TauCeti.HasLocalDivisorPresentation`. -/
theorem hasLocalDivisorPresentation_def {n h : ℕ} (ι_x : R_x →* K) (σ : Fin h ↪ Fin n)
    (s : Fin h → Kˣ) (M : κ → Fin n → ℤ) (f : κ → Kˣ) (k : κ) :
    HasLocalDivisorPresentation ι_x σ s M f k =
      ∃ u : R_xˣ, f k = Units.map ι_x u * ∏ a : Fin h, s a ^ M k (σ a) := rfl

theorem hasLocalDivisorPresentation_iff {n h : ℕ} (ι_x : R_x →* K) (σ : Fin h ↪ Fin n)
    (s : Fin h → Kˣ) (M : κ → Fin n → ℤ) (f : κ → Kˣ) (k : κ) :
    HasLocalDivisorPresentation ι_x σ s M f k ↔
      ∃ u : R_xˣ, f k = Units.map ι_x u * ∏ a : Fin h, s a ^ M k (σ a) := Iff.rfl

/-- The constant unit family `1 : κ → Kˣ` has a local divisor presentation with respect to the zero
exponent matrix `0 : κ → Fin n → ℤ` at every index `k ∈ κ`. -/
theorem hasLocalDivisorPresentation_one {n h : ℕ} (ι_x : R_x →* K) (σ : Fin h ↪ Fin n)
    (s : Fin h → Kˣ) (k : κ) :
    HasLocalDivisorPresentation ι_x σ s (0 : κ → Fin n → ℤ) (1 : κ → Kˣ) k := by
  refine ⟨1, ?_⟩
  simp

/-- Pointwise multiplication of unit families adds their exponent matrices in local divisor
presentations. -/
theorem HasLocalDivisorPresentation.mul {n h : ℕ} {ι_x : R_x →* K} {σ : Fin h ↪ Fin n}
    {s : Fin h → Kˣ} {M₁ M₂ : κ → Fin n → ℤ} {f₁ f₂ : κ → Kˣ} {k : κ}
    (hf₁ : HasLocalDivisorPresentation ι_x σ s M₁ f₁ k)
    (hf₂ : HasLocalDivisorPresentation ι_x σ s M₂ f₂ k) :
    HasLocalDivisorPresentation ι_x σ s (M₁ + M₂) (f₁ * f₂) k := by
  rcases hf₁ with ⟨u₁, hu₁⟩
  rcases hf₂ with ⟨u₂, hu₂⟩
  refine ⟨u₁ * u₂, ?_⟩
  rw [Pi.mul_apply, hu₁, hu₂, map_mul, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun a _ ↦ (zpow_add (s a) (M₁ k (σ a)) (M₂ k (σ a))).symm

/-- Pointwise inversion of a unit family negates its exponent matrix in a local divisor
presentation. -/
theorem HasLocalDivisorPresentation.inv {n h : ℕ} {ι_x : R_x →* K} {σ : Fin h ↪ Fin n}
    {s : Fin h → Kˣ} {M : κ → Fin n → ℤ} {f : κ → Kˣ} {k : κ}
    (hf : HasLocalDivisorPresentation ι_x σ s M f k) :
    HasLocalDivisorPresentation ι_x σ s (-M) f⁻¹ k := by
  rcases hf with ⟨u, hu⟩
  refine ⟨u⁻¹, ?_⟩
  rw [Pi.inv_apply, hu, mul_inv, map_inv, ← Finset.prod_inv_distrib]
  congr 1
  exact Finset.prod_congr rfl fun a _ ↦ (zpow_neg (s a) (M k (σ a))).symm

/-- Raising a unit family to an integer power `c : ℤ` scales its exponent matrix by `c` in a local
divisor presentation. -/
theorem HasLocalDivisorPresentation.zpow {n h : ℕ} {ι_x : R_x →* K} {σ : Fin h ↪ Fin n}
    {s : Fin h → Kˣ} {M : κ → Fin n → ℤ} {f : κ → Kˣ} {k : κ}
    (hf : HasLocalDivisorPresentation ι_x σ s M f k) (c : ℤ) :
    HasLocalDivisorPresentation ι_x σ s (c • M) (fun j ↦ f j ^ c) k := by
  rcases hf with ⟨u, hu⟩
  refine ⟨u ^ c, ?_⟩
  dsimp only
  rw [hu, mul_zpow, map_zpow, ← Finset.prod_zpow]
  congr 1
  exact Finset.prod_congr rfl fun a _ ↦ by
    rw [← zpow_mul, mul_comm]
    rfl

/-- The global divisor function `k ↦ ∏ i : Fin n, π i ^ M k i` in `Kˣ` associated to global divisor
generators `π : Fin n → Kˣ` and an exponent matrix `M : κ → Fin n → ℤ`. -/
@[expose]
def globalDivisorFunction {n : ℕ} (π : Fin n → Kˣ) (M : κ → Fin n → ℤ) (k : κ) : Kˣ :=
  ∏ i : Fin n, π i ^ M k i

/-- Explicit definition of `TauCeti.globalDivisorFunction`. -/
theorem globalDivisorFunction_def {n : ℕ} (π : Fin n → Kˣ) (M : κ → Fin n → ℤ) :
    globalDivisorFunction π M = fun k ↦ ∏ i : Fin n, π i ^ M k i := rfl

@[simp, grind =]
theorem globalDivisorFunction_apply {n : ℕ} (π : Fin n → Kˣ) (M : κ → Fin n → ℤ) (k : κ) :
    globalDivisorFunction π M k = ∏ i : Fin n, π i ^ M k i := rfl

/-- The global divisor function of the zero exponent matrix is constantly `1`. -/
@[simp]
theorem globalDivisorFunction_zero {n : ℕ} (π : Fin n → Kˣ) :
    globalDivisorFunction π (0 : κ → Fin n → ℤ) = 1 := by
  ext k
  simp

/-- The global divisor function converts matrix addition into pointwise multiplication in `Kˣ`. -/
theorem globalDivisorFunction_add {n : ℕ} (π : Fin n → Kˣ) (M₁ M₂ : κ → Fin n → ℤ) :
    globalDivisorFunction π (M₁ + M₂) =
      globalDivisorFunction π M₁ * globalDivisorFunction π M₂ := by
  ext k
  simp only [Pi.mul_apply, globalDivisorFunction_apply, Pi.add_apply, zpow_add,
    Finset.prod_mul_distrib]

/-- The global divisor function converts matrix negation into pointwise inversion in `Kˣ`. -/
theorem globalDivisorFunction_neg {n : ℕ} (π : Fin n → Kˣ) (M : κ → Fin n → ℤ) :
    globalDivisorFunction π (-M) = (globalDivisorFunction π M)⁻¹ := by
  ext k
  simp only [Pi.inv_apply, globalDivisorFunction_apply, Pi.neg_apply, zpow_neg,
    Finset.prod_inv_distrib]

/-- The global divisor function converts integer scalar multiplication `c • M` into pointwise `zpow`
by `c` in `Kˣ`. -/
theorem globalDivisorFunction_zsmul {n : ℕ} (π : Fin n → Kˣ) (c : ℤ) (M : κ → Fin n → ℤ) :
    globalDivisorFunction π (c • M) = fun k ↦ globalDivisorFunction π M k ^ c := by
  ext k
  simp only [globalDivisorFunction_apply, Pi.smul_apply, smul_eq_mul, mul_comm c, zpow_mul,
    Finset.prod_zpow]

/-- The diagonal divisor exponent matrix on `(Fin n × Fin n) × Fin n`, assigning entry `1` to row
`p` at column `p.1` and `0` at every other column. -/
@[expose]
def diagonalDivisorMatrix (n : ℕ) (p : Fin n × Fin n) (i : Fin n) : ℤ :=
  if p.1 = i then 1 else 0

/-- Explicit definition of `TauCeti.diagonalDivisorMatrix`. -/
theorem diagonalDivisorMatrix_def (n : ℕ) :
    diagonalDivisorMatrix n = fun p i ↦ if p.1 = i then 1 else 0 := rfl

@[simp, grind =]
theorem diagonalDivisorMatrix_apply (n : ℕ) (p : Fin n × Fin n) (i : Fin n) :
    diagonalDivisorMatrix n p i = if p.1 = i then 1 else 0 := rfl

/-- Global-to-local divisor factorization: if `π : Fin n → Kˣ` agrees with the local parameters
`s : Fin h → Kˣ` along `σ` and lies in the image of `Units.map ι_x` outside `Finset.univ.map σ`,
then `globalDivisorFunction π M` has a local divisor presentation at every `k ∈ κ`. -/
theorem hasLocalDivisorPresentation_globalDivisorFunction {n h : ℕ} (ι_x : R_x →* K)
    (σ : Fin h ↪ Fin n) (s : Fin h → Kˣ) (M : κ → Fin n → ℤ) (π : Fin n → Kˣ)
    (u_off : Fin n → R_xˣ) (h_on : ∀ a : Fin h, π (σ a) = s a)
    (h_off : ∀ i : Fin n, i ∉ Finset.univ.map σ → π i = Units.map ι_x (u_off i)) (k : κ) :
    HasLocalDivisorPresentation ι_x σ s M (globalDivisorFunction π M) k := by
  rw [hasLocalDivisorPresentation_iff]
  refine ⟨∏ i ∈ Finset.univ \ Finset.univ.map σ, u_off i ^ M k i, ?_⟩
  rw [globalDivisorFunction_apply, ← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map σ)),
    map_prod]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by
      rw [h_off i (Finset.mem_sdiff.mp hi).2, map_zpow]
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun a _ ↦ by rw [h_on a]

end DivisorDefinitions

section LinearCombinationElimination

variable {κ R_x K L A_v : Type*} [CommMonoid R_x] [CommMonoid K] [CommMonoid L] [CommMonoid A_v]

/-- Integer linear-combination power-class (Kummer) elimination: given commuting monoid
homomorphisms `f_ext.comp ι_x = ι_v.comp j_A`, if every `k ∈ S` has a local divisor presentation for
`f k` whose pushed-forward `r`-th power class in `TauCeti.powerClassQuotient Lˣ r` is trivial and
integer weights `c : κ → ℤ` isolate `a₀ : Fin h` with weight `Δ : ℤ`, then the `Δ`-th power of the
pushed-forward `r`-th power class of `s a₀` lies in `(powerClassMap r (Units.map ι_v)).range`. -/
theorem zpow_powerClassMap_mem_range_of_linear_combination {r n h : ℕ} {ι_x : R_x →* K}
    {f_ext : K →* L} {j_A : R_x →* A_v} {ι_v : A_v →* L} (hcomp : f_ext.comp ι_x = ι_v.comp j_A)
    {σ : Fin h ↪ Fin n} {s : Fin h → Kˣ} {M : κ → Fin n → ℤ} {f : κ → Kˣ} (S : Finset κ)
    (c : κ → ℤ) (a₀ : Fin h) (Δ : ℤ)
    (hpres : ∀ k ∈ S, HasLocalDivisorPresentation ι_x σ s M f k)
    (hkummer : ∀ k ∈ S, powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (f k)) = 1)
    (hdiag : ∑ k ∈ S, c k * M k (σ a₀) = Δ)
    (hoff : ∀ a : Fin h, a ≠ a₀ → ∑ k ∈ S, c k * M k (σ a) = 0) :
    (powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (s a₀))) ^ Δ ∈
      (powerClassMap r (Units.map ι_v)).range := by
  let x : Fin h → powerClassQuotient Lˣ r :=
    fun a ↦ powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (s a))
  have hlin : (∏ k ∈ S, (∏ a : Fin h, x a ^ M k (σ a)) ^ c k) = x a₀ ^ Δ := by
    calc
      (∏ k ∈ S, (∏ a : Fin h, x a ^ M k (σ a)) ^ c k)
          = ∏ k ∈ S, ∏ a : Fin h, x a ^ (c k * M k (σ a)) :=
        Finset.prod_congr rfl fun k _ ↦ by
          rw [← Finset.prod_zpow]
          exact Finset.prod_congr rfl fun a _ ↦ by rw [← zpow_mul, mul_comm]
      _ = ∏ a : Fin h, x a ^ (∑ k ∈ S, c k * M k (σ a)) := by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun a _ ↦
          Finset.prod_zpow_eq_zpow_sum S (x a) fun k ↦ c k * M k (σ a)
      _ = x a₀ ^ (∑ k ∈ S, c k * M k (σ a₀)) :=
        Finset.prod_eq_single a₀ (fun a _ hne ↦ by rw [hoff a hne, zpow_zero])
          (fun ha₀ ↦ False.elim (ha₀ (Finset.mem_univ a₀)))
      _ = x a₀ ^ Δ := by rw [hdiag]
  change x a₀ ^ Δ ∈ (powerClassMap r (Units.map ι_v)).range
  rw [← hlin]
  refine Subgroup.prod_mem (powerClassMap r (Units.map ι_v)).range fun k hk ↦ ?_
  refine Subgroup.zpow_mem (powerClassMap r (Units.map ι_v)).range ?_ (c k)
  obtain ⟨u, hu⟩ := hpres k hk
  have hmap_fk : powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (f k)) =
      powerClassMap r (Units.map ι_v)
          (powerClassMap r (Units.map j_A) (powerClassHom R_xˣ r u)) *
        ∏ a : Fin h, x a ^ M k (σ a) := by
    rw [hu, map_mul, map_mul, map_prod, map_prod]
    congr 1
    · have hunit_comp : (Units.map f_ext).comp (Units.map ι_x) =
          (Units.map ι_v).comp (Units.map j_A) := by
        rw [← Units.map_comp, hcomp, Units.map_comp]
      calc
        powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (Units.map ι_x u))
            = (powerClassMap r (Units.map f_ext)).comp
                (powerClassMap r (Units.map ι_x)) (powerClassHom R_xˣ r u) := by
              simp
        _ = powerClassMap r ((Units.map f_ext).comp (Units.map ι_x))
              (powerClassHom R_xˣ r u) := by
            rw [← powerClassMap_comp]
        _ = powerClassMap r ((Units.map ι_v).comp (Units.map j_A))
              (powerClassHom R_xˣ r u) := by
            rw [hunit_comp]
        _ = powerClassMap r (Units.map ι_v)
              (powerClassMap r (Units.map j_A) (powerClassHom R_xˣ r u)) := by
            rw [powerClassMap_comp, MonoidHom.comp_apply]
    · exact Finset.prod_congr rfl fun a _ ↦ by rw [map_zpow, map_zpow]
  refine ⟨(powerClassMap r (Units.map j_A) (powerClassHom R_xˣ r u))⁻¹, ?_⟩
  rw [map_inv, inv_eq_iff_mul_eq_one, ← hmap_fk, hkummer k hk]

/-- Coprime linear-combination power-class (Kummer) elimination: under the hypotheses of
`TauCeti.zpow_powerClassMap_mem_range_of_linear_combination`, if `Nat.Coprime r Δ.natAbs`, then the
pushed-forward `r`-th power class of `s a₀` lies in `(powerClassMap r (Units.map ι_v)).range`. -/
theorem powerClassMap_mem_range_of_linear_combination_coprime {r n h : ℕ} {ι_x : R_x →* K}
    {f_ext : K →* L} {j_A : R_x →* A_v} {ι_v : A_v →* L} (hcomp : f_ext.comp ι_x = ι_v.comp j_A)
    {σ : Fin h ↪ Fin n} {s : Fin h → Kˣ} {M : κ → Fin n → ℤ} {f : κ → Kˣ} (S : Finset κ)
    (c : κ → ℤ) (a₀ : Fin h) {Δ : ℤ} (hcop : Nat.Coprime r Δ.natAbs)
    (hpres : ∀ k ∈ S, HasLocalDivisorPresentation ι_x σ s M f k)
    (hkummer : ∀ k ∈ S, powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (f k)) = 1)
    (hdiag : ∑ k ∈ S, c k * M k (σ a₀) = Δ)
    (hoff : ∀ a : Fin h, a ≠ a₀ → ∑ k ∈ S, c k * M k (σ a) = 0) :
    powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (s a₀)) ∈
      (powerClassMap r (Units.map ι_v)).range :=
  mem_of_zpow_mem_powerClassQuotient_of_coprime (powerClassMap r (Units.map ι_v)).range
    (zpow_powerClassMap_mem_range_of_linear_combination hcomp S c a₀ Δ hpres hkummer hdiag hoff)
    hcop

/-- Unit-weight (`Δ = 1`) linear-combination power-class (Kummer) elimination: if integer weights
`c` isolate `a₀` with weight `1`, then the pushed-forward `r`-th power class of `s a₀` lies in
`(powerClassMap r (Units.map ι_v)).range`. -/
theorem powerClassMap_mem_range_of_linear_combination_eq_one {r n h : ℕ} {ι_x : R_x →* K}
    {f_ext : K →* L} {j_A : R_x →* A_v} {ι_v : A_v →* L} (hcomp : f_ext.comp ι_x = ι_v.comp j_A)
    {σ : Fin h ↪ Fin n} {s : Fin h → Kˣ} {M : κ → Fin n → ℤ} {f : κ → Kˣ} (S : Finset κ)
    (c : κ → ℤ) (a₀ : Fin h)
    (hpres : ∀ k ∈ S, HasLocalDivisorPresentation ι_x σ s M f k)
    (hkummer : ∀ k ∈ S, powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (f k)) = 1)
    (hdiag : ∑ k ∈ S, c k * M k (σ a₀) = 1)
    (hoff : ∀ a : Fin h, a ≠ a₀ → ∑ k ∈ S, c k * M k (σ a) = 0) :
    powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (s a₀)) ∈
      (powerClassMap r (Units.map ι_v)).range := by
  simpa only [zpow_one] using
    zpow_powerClassMap_mem_range_of_linear_combination (r := r) hcomp S c a₀ 1 hpres hkummer hdiag
      hoff

/-- Single-row power-class (Kummer) elimination: if a single row `k : κ` satisfies
`HasLocalDivisorPresentation` with trivial pushed-forward `r`-th power class, exponent `1` at
`σ a₀`, and exponent `0` at `σ a` for all `a ≠ a₀`, then the pushed-forward `r`-th power class of
`s a₀` lies in `(powerClassMap r (Units.map ι_v)).range`. -/
theorem powerClassMap_mem_range_of_single_row {r n h : ℕ} {ι_x : R_x →* K} {f_ext : K →* L}
    {j_A : R_x →* A_v} {ι_v : A_v →* L} (hcomp : f_ext.comp ι_x = ι_v.comp j_A)
    {σ : Fin h ↪ Fin n} {s : Fin h → Kˣ} {M : κ → Fin n → ℤ} {f : κ → Kˣ} (k : κ) (a₀ : Fin h)
    (hpres : HasLocalDivisorPresentation ι_x σ s M f k)
    (hkummer : powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (f k)) = 1)
    (hdiag : M k (σ a₀) = 1) (hoff : ∀ a : Fin h, a ≠ a₀ → M k (σ a) = 0) :
    powerClassMap r (Units.map f_ext) (powerClassHom Kˣ r (s a₀)) ∈
      (powerClassMap r (Units.map ι_v)).range :=
  powerClassMap_mem_range_of_linear_combination_eq_one hcomp {k} (fun _ ↦ 1) a₀
    (fun _ hk' ↦ (Finset.mem_singleton.mp hk') ▸ hpres)
    (fun _ hk' ↦ (Finset.mem_singleton.mp hk') ▸ hkummer)
    (by simp [hdiag])
    (fun a ha ↦ by simp [hoff a ha])

end LinearCombinationElimination

end TauCeti

end LocalDivisorAndKummerElimination

section LocalKummerSurjectivity

namespace TauCeti

/-- A surjective monoid homomorphism `f : G →* H` between commutative groups induces a surjective
homomorphism `powerClassMap r f` on `r`-th power-class quotients. -/
theorem powerClassMap_surjective_of_surjective {G H : Type*} [CommGroup G] [CommGroup H] (r : ℕ)
    {f : G →* H} (hf : Function.Surjective f) : Function.Surjective (powerClassMap r f) := by
  intro y
  obtain ⟨h, rfl⟩ := powerClassHom_surjective H r y
  obtain ⟨g, rfl⟩ := hf h
  refine ⟨powerClassHom G r g, ?_⟩
  simp

end TauCeti

namespace IsLocalRing

/-- A surjective ring homomorphism from a commutative local ring `A` to a commutative ring `B`
induces a surjective homomorphism `Aˣ →* Bˣ` on unit groups. -/
theorem units_map_surjective_of_surjective {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    Function.Surjective (Units.map f.toMonoidHom) := by
  rcases subsingleton_or_nontrivial B with _ | _
  · exact fun u ↦ ⟨1, Units.ext (Subsingleton.elim _ _)⟩
  · exact surjective_units_map_of_local_ringHom f hf (IsLocalHom.of_surjective f hf)

end IsLocalRing

namespace TauCeti

/-- A surjective ring homomorphism from a commutative local ring `A` to a commutative ring `B`
induces a surjective map on `r`-th power-class quotients of unit groups. -/
theorem powerClassMap_units_surjective_of_isLocalRing {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] (r : ℕ) (f : A →+* B) (hf : Function.Surjective f) :
    Function.Surjective (powerClassMap r (Units.map f.toMonoidHom)) :=
  powerClassMap_surjective_of_surjective r (IsLocalRing.units_map_surjective_of_surjective f hf)

/-- A surjective ring homomorphism out of a semilocal commutative ring `A` (one with finitely many
maximal ideals) induces a surjective map on `r`-th power-class quotients of unit groups. -/
theorem powerClassMap_units_surjective_of_finite_maximalSpectrum {A B : Type*} [CommRing A]
    [Finite (MaximalSpectrum A)] [CommRing B] (r : ℕ) (f : A →+* B) (hf : Function.Surjective f) :
    Function.Surjective (powerClassMap r (Units.map f.toMonoidHom)) :=
  powerClassMap_surjective_of_surjective r (f.surjective_units_map_of_surjective hf)

private lemma zmod_five_sq_ne_two : ∀ z : ZMod 5, z ^ 2 ≠ 2 := by decide

private lemma zmod_five_sq_ne_neg_two : ∀ z : ZMod 5, z ^ 2 ≠ -2 := by decide

/-- Counterexample for `powerClassMap_units_surjective_of_isLocalRing`: the canonical surjective
ring homomorphism `Int.castRingHom (ZMod 5) : ℤ →+* ZMod 5` out of the non-local domain `ℤ` does
not induce a surjective map on mod-`2` power-class quotients of unit groups, because `2 ∈ (ZMod 5)ˣ`
is neither a square nor the negative of a square modulo `5`. -/
theorem not_surjective_powerClassMap_units_int_zmod_five :
    ¬ Function.Surjective
      (powerClassMap 2 (Units.map (Int.castRingHom (ZMod 5)).toMonoidHom)) := by
  intro hsurj
  let u₂ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  obtain ⟨c, hc⟩ := hsurj (powerClassHom (ZMod 5)ˣ 2 u₂)
  obtain ⟨v, rfl⟩ := powerClassHom_surjective ℤˣ 2 c
  have hmap : powerClassMap 2 (Units.map (Int.castRingHom (ZMod 5)).toMonoidHom)
      (powerClassHom ℤˣ 2 v) =
      powerClassHom (ZMod 5)ˣ 2 (Units.map (Int.castRingHom (ZMod 5)).toMonoidHom v) := by
    simp
  rw [hmap] at hc
  have hmem : (Units.map (Int.castRingHom (ZMod 5)).toMonoidHom v)⁻¹ * u₂ ∈
      powerSubgroup (ZMod 5)ˣ 2 := by
    rw [← ker_powerClassHom, MonoidHom.mem_ker, map_mul, map_inv, hc, inv_mul_cancel]
  obtain ⟨w, hw⟩ := (mem_powerSubgroup_iff 2).mp hmem
  rcases Int.units_eq_one_or v with rfl | rfl
  · have hwval : (w : ZMod 5) ^ 2 = 2 := by
      simpa [u₂] using congrArg (fun z : (ZMod 5)ˣ ↦ (z : ZMod 5)) hw
    exact zmod_five_sq_ne_two (w : ZMod 5) hwval
  · have hwval : (w : ZMod 5) ^ 2 = -2 := by
      simpa [u₂] using congrArg (fun z : (ZMod 5)ˣ ↦ (z : ZMod 5)) hw
    exact zmod_five_sq_ne_neg_two (w : ZMod 5) hwval

end TauCeti

end LocalKummerSurjectivity

section RatPrimeUnitWitnesses

namespace Rat

/-- The rational unit `p ∈ ℚˣ` associated to a prime number `p : ℕ`. -/
@[expose]
def primeUnit (p : ℕ) [hp : Fact p.Prime] : ℚˣ :=
  Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- Explicit definition of `Rat.primeUnit`. -/
theorem primeUnit_def (p : ℕ) [hp : Fact p.Prime] :
    primeUnit p = Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero) := rfl

@[simp, grind =]
theorem coe_primeUnit (p : ℕ) [Fact p.Prime] : ((primeUnit p : ℚˣ) : ℚ) = p := rfl

end Rat

namespace TauCeti

/-- Positive example for `TauCeti.HasLocalDivisorPresentation` along `ℤ ↪ ℚ`: for any prime `p`,
the constant family `-Rat.primeUnit p` on `Fin 2 × Fin 2` has a local divisor presentation at
`(0, 1)` with respect to parameter `Rat.primeUnit p` and `TauCeti.diagonalDivisorMatrix 2`,
witnessed by `-1 : ℤˣ`. -/
theorem hasLocalDivisorPresentation_rat_primeUnit (p : ℕ) [Fact p.Prime] :
    HasLocalDivisorPresentation (Int.castRingHom ℚ).toMonoidHom (Function.Embedding.refl (Fin 2))
      (fun _ : Fin 2 ↦ Rat.primeUnit p) (diagonalDivisorMatrix 2)
      (fun _ : Fin 2 × Fin 2 ↦ -Rat.primeUnit p) (0, 1) := by
  refine ⟨-1, ?_⟩
  ext
  simp

/-- Negative example for `TauCeti.HasLocalDivisorPresentation` along `ℤ ↪ ℚ`: for any prime `p`,
the constant family `Rat.primeUnit p` on `Fin 2 × Fin 2` does not have a local divisor presentation
at `(0, 1)` with respect to the zero exponent matrix, since every unit of `ℤ` is `±1` whereas
`p ≥ 2`. -/
theorem not_hasLocalDivisorPresentation_rat_primeUnit_zero (p : ℕ) [hp : Fact p.Prime] :
    ¬ HasLocalDivisorPresentation (Int.castRingHom ℚ).toMonoidHom (Function.Embedding.refl (Fin 2))
      (fun _ : Fin 2 ↦ Rat.primeUnit p) (fun _ _ ↦ 0)
      (fun _ : Fin 2 × Fin 2 ↦ Rat.primeUnit p) (0, 1) := by
  rintro ⟨u, hu⟩
  simp only [zpow_zero, Finset.prod_const_one, mul_one] at hu
  have hval : (p : ℚ) = ((u : ℤ) : ℚ) := by
    simpa [Rat.coe_primeUnit] using congrArg (fun x : ℚˣ ↦ (x : ℚ)) hu
  have hint : (p : ℤ) = (u : ℤ) := by exact_mod_cast hval
  have hu_pm : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := Int.isUnit_iff.mp u.isUnit
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.two_le
  rcases hu_pm with h1 | hm1 <;> omega

end TauCeti

end RatPrimeUnitWitnesses
