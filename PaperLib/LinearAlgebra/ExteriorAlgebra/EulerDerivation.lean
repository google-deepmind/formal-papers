module


public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.NumberOperator
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Odd Square-Zero Law, Multivector Contraction, and the Intrinsic Exterior Euler Operator

Given a commutative ring `R` and an `R`-module `M`, this module develops the characteristic-free
odd square-zero law and central even-subalgebra structure in `ExteriorAlgebra R M` (building on
`TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem` and
`TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even`),
the universal higher multivector interior contraction homomorphism from
`ExteriorAlgebra R (Module.Dual R M)` into `Module.End R (ExteriorAlgebra R M)` together with its
reversed determinant-pairing formula, and the intrinsic basis-free exterior Euler degree derivation
`ExteriorAlgebra.eulerOperator` together with its creation/contraction commutator relations and
finite-basis trace expansion (extending `Module.Basis.sum_ι_mul_contractLeft_coord` from homogeneous
exterior powers to the full exterior algebra):

1. **Odd square-zero law and centrality of the even subalgebra**:
   - `ExteriorAlgebra.mul_self_eq_zero_of_mem_exteriorPower_odd`: over any commutative ring `R`
     (with no invertibility assumption on `2`), every homogeneous element `x ∈ ⋀[R]^p M` of odd
     degree `p` satisfies `x * x = 0`.
   - `ExteriorAlgebra.commute_of_mem_exteriorPower_even`,
     `ExteriorAlgebra.commute_of_mem_evenOdd_zero`, `ExteriorAlgebra.even_le_center`,
     `ExteriorAlgebra.even_val_range_le_center`, and `ExteriorAlgebra.evenOdd_zero_le_center`:
     even-degree homogeneous elements and the entire even Clifford/exterior subalgebra lie in
     `Subalgebra.center R (ExteriorAlgebra R M)`.
2. **Higher multivector interior contraction and reversed determinant pairing**:
   - `ExteriorAlgebra.contractLeftAlgHom`: the `R`-algebra homomorphism
     `ExteriorAlgebra R (Module.Dual R M) →ₐ[R] Module.End R (ExteriorAlgebra R M)` sending each
     dual generator `ι R φ` to `CliffordAlgebra.contractLeft φ`.
   - `ExteriorAlgebra.contractLeftAlgHom_ιMulti_apply`,
     `ExteriorAlgebra.contractLeftAlgHom_mem_exteriorPower`, and
     `ExteriorAlgebra.contractLeftAlgHom_eq_zero_of_lt`: action of pure dual wedges by iterated
     interior contraction, homogeneous degree lowering from `⋀[R]^(a + b) M` into `⋀[R]^b M`, and
     sub-degree vanishing when `p < a`.
   - `ExteriorAlgebra.contractLeftAlgHom_reverse_ιMulti_ιMulti`,
     `ExteriorAlgebra.contractLeftAlgHom_reverse_eq_algebraMap_pairingDual`, and
     `ExteriorAlgebra.algebraMapInv_contractLeftAlgHom_reverse`: contracting `ω : ⋀[R]^k M` by the
     reversal of `η : ⋀[R]^k (Module.Dual R M)` produces `exteriorPower.pairingDual R M k η ω • 1`,
     whose constant term under `ExteriorAlgebra.algebraMapInv` recovers the canonical determinant
     duality pairing.
3. **Intrinsic exterior Euler degree derivation and finite-basis trace expansion**:
   - `ExteriorAlgebra.eulerOperator`: the basis-free `R`-linear endomorphism of
     `ExteriorAlgebra R M` multiplying each `q`-fold exterior product `ιMulti R q v` (and hence
     every homogeneous element of `⋀[R]^q M` and every exterior basis element `b.ExteriorAlgebra s`)
     by its degree.
   - `ExteriorAlgebra.eulerOperator_ι_mul`, `ExteriorAlgebra.eulerOperator_mul`,
     `ExteriorAlgebra.map_eulerOperator`, `ExteriorAlgebra.involute_eulerOperator`, and
     `ExteriorAlgebra.reverse_eulerOperator`: the even Leibniz derivation law on
     `ExteriorAlgebra R M`, naturality along arbitrary `R`-linear maps, and commutation with
     `CliffordAlgebra.involute` and `CliffordAlgebra.reverse`.
   - `ExteriorAlgebra.eulerOperator_comp_mulLeft_ι_sub`,
     `ExteriorAlgebra.lie_eulerOperator_mulLeft_ι`,
     `ExteriorAlgebra.eulerOperator_comp_contractLeft_sub`, and
     `ExteriorAlgebra.lie_eulerOperator_contractLeft`: commutator and Lie-bracket identities
     `[eulerOperator, ε(v)] = ε(v)` and `[eulerOperator, ι(φ)] = -ι(φ)` in
     `Module.End R (ExteriorAlgebra R M)`.
   - `Module.Basis.sum_mulLeft_comp_contractLeft_coord`,
     `Module.Basis.sum_ι_mul_contractLeft_coord_eq_eulerOperator`, and
     `Module.Basis.sum_mulLeft_comp_contractLeft_coord_eq`: for any finite basis `b` of `M`,
     `∑ i, ε(b i) ∘ₗ ι(b.coord i) = ExteriorAlgebra.eulerOperator`, establishing basis
     independence of the creation-contraction trace.
   - `ExteriorAlgebra.eulerOperator_ne_zero`, `ExteriorAlgebra.eulerOperator_ne_id`, and
     `ExteriorAlgebra.contractLeftAlgHom_toLinearMap_ne_zero`: concrete nontriviality witnesses on
     `Fin 2 → R` over any nontrivial commutative ring `R`.

## Main declarations

- `ExteriorAlgebra.mul_self_eq_zero_of_mem_exteriorPower_odd`,
  `ExteriorAlgebra.commute_of_mem_exteriorPower_even`,
  `ExteriorAlgebra.commute_of_mem_evenOdd_zero`, `ExteriorAlgebra.even_le_center`,
  `ExteriorAlgebra.even_val_range_le_center`, `ExteriorAlgebra.evenOdd_zero_le_center`
- `ExteriorAlgebra.contractLeftAlgHom`, `ExteriorAlgebra.contractLeftAlgHom_ιMulti_apply`,
  `ExteriorAlgebra.contractLeftAlgHom_mem_exteriorPower`,
  `ExteriorAlgebra.contractLeftAlgHom_eq_zero_of_lt`,
  `ExteriorAlgebra.contractLeftAlgHom_reverse_eq_algebraMap_pairingDual`,
  `ExteriorAlgebra.algebraMapInv_contractLeftAlgHom_reverse`
- `ExteriorAlgebra.eulerOperator`, `ExteriorAlgebra.eulerOperator_of_mem_exteriorPower`,
  `ExteriorAlgebra.eulerOperator_basis`, `ExteriorAlgebra.eulerOperator_ι_mul`,
  `ExteriorAlgebra.eulerOperator_mul`, `ExteriorAlgebra.map_eulerOperator`,
  `ExteriorAlgebra.involute_eulerOperator`, `ExteriorAlgebra.reverse_eulerOperator`,
  `ExteriorAlgebra.lie_eulerOperator_mulLeft_ι`, `ExteriorAlgebra.lie_eulerOperator_contractLeft`
- `Module.Basis.sum_mulLeft_comp_contractLeft_coord`,
  `Module.Basis.sum_ι_mul_contractLeft_coord_eq_eulerOperator`,
  `Module.Basis.sum_mulLeft_comp_contractLeft_coord_eq`
- `ExteriorAlgebra.eulerOperator_ne_zero`, `ExteriorAlgebra.eulerOperator_ne_id`,
  `ExteriorAlgebra.contractLeftAlgHom_toLinearMap_ne_zero`

## References

* Shiquan Ren, *Differential calculus for free algebra and constrained homology*,
  arXiv:2309.06063 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CliffordAlgebra

namespace ExteriorAlgebra

/-! ### 1. Strict Graded Supercommutativity and Centrality of the Even Subalgebra -/

section GradedSupercommutativity

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma add_mul_comm_of_mem_exteriorPower_odd {p q : ℕ} (hp : Odd p) (hq : Odd q)
    {x y : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) (hy : y ∈ ⋀[R]^q M) :
    x * y + y * x = 0 := by
  rw [TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem hx hy,
    (hq.mul hp).neg_one_pow, neg_one_smul, neg_add_cancel]

/-- **Characteristic-free odd square-zero law**: over any commutative ring `R` (with no assumption
on `2 ∈ R`), every homogeneous element `x ∈ ⋀[R]^p M` of odd degree `p` satisfies `x * x = 0`. -/
theorem mul_self_eq_zero_of_mem_exteriorPower_odd {p : ℕ} (hp : Odd p) {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^p M) : x * x = 0 := by
  obtain ⟨k, rfl⟩ := hp
  rw [← ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, rfl⟩ := hu
    have hv : ιMulti R (2 * k + 1) v = ι R (v 0) * ιMulti R (2 * k) (Matrix.vecTail v) :=
      ιMulti_succ_apply v
    rw [hv]
    set z := ιMulti R (2 * k) (Matrix.vecTail v)
    have hz : z ∈ ⋀[R]^(2 * k) M := ιMulti_range R (2 * k) ⟨_, rfl⟩
    have hcomm : z * ι R (v 0) = ι R (v 0) * z := by
      have hc := ι_mul_eq_neg_one_pow_smul_mul hz (v 0)
      rw [pow_mul, neg_one_sq, one_pow, one_smul] at hc
      exact hc.symm
    calc
      (ι R (v 0) * z) * (ι R (v 0) * z)
        = ι R (v 0) * (z * ι R (v 0)) * z := by simp only [mul_assoc]
      _ = (ι R (v 0) * ι R (v 0)) * (z * z) := by rw [hcomm]; simp only [mul_assoc]
      _ = 0 := by rw [ι_sq_zero, zero_mul]
  | zero => exact mul_zero 0
  | add u v hu hv ihu ihv =>
    rw [ιMulti_span_fixedDegree] at hu hv
    rw [add_mul, mul_add, mul_add, ihu, ihv, zero_add, add_zero,
      add_mul_comm_of_mem_exteriorPower_odd ⟨k, rfl⟩ ⟨k, rfl⟩ hu hv]
  | smul r u _ ih =>
    rw [smul_mul_smul_comm, ih, smul_zero]

/-- Every homogeneous element `x ∈ ⋀[R]^p M` of even degree `p` commutes with every element of
`ExteriorAlgebra R M`. -/
theorem commute_of_mem_exteriorPower_even {p : ℕ} (hp : Even p) {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^p M) (a : ExteriorAlgebra R M) : Commute x a :=
  (Subalgebra.mem_center_iff.mp
    (TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even hx hp) a).symm

/-- Every element `z` of the even parity submodule `CliffordAlgebra.evenOdd 0 0` commutes with
every element of `ExteriorAlgebra R M`. -/
theorem commute_of_mem_evenOdd_zero {z : ExteriorAlgebra R M}
    (hz : z ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0) (a : ExteriorAlgebra R M) :
    Commute z a := by
  induction z, hz using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hv
    exact Algebra.commutes r a
  | add u v _ _ ihu ihv => exact ihu.add_left ihv
  | ι_mul_ι_mul m₁ m₂ u _ ihu =>
    have hm12 : ι R m₁ * ι R m₂ ∈ ⋀[R]^2 M :=
      SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one m₁)
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one m₂)
    exact (commute_of_mem_exteriorPower_even even_two hm12 a).mul_left ihu

/-- The even parity submodule `CliffordAlgebra.evenOdd 0 0` is contained in the center of
`ExteriorAlgebra R M`. -/
theorem evenOdd_zero_le_center :
    CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 ≤
      (Subalgebra.center R (ExteriorAlgebra R M)).toSubmodule := by
  intro z hz
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
  intro a
  exact (commute_of_mem_evenOdd_zero hz a).symm

/-- The even subalgebra `CliffordAlgebra.even (0 : QuadraticForm R M)` is contained in the center
`Subalgebra.center R (ExteriorAlgebra R M)`. -/
theorem even_le_center :
    CliffordAlgebra.even (0 : QuadraticForm R M) ≤
      Subalgebra.center R (ExteriorAlgebra R M) :=
  evenOdd_zero_le_center

/-- The range of the canonical inclusion of `CliffordAlgebra.even (0 : QuadraticForm R M)` into
`ExteriorAlgebra R M` is contained in `Subalgebra.center R (ExteriorAlgebra R M)`. -/
theorem even_val_range_le_center :
    (CliffordAlgebra.even (0 : QuadraticForm R M)).val.range ≤
      Subalgebra.center R (ExteriorAlgebra R M) := by
  rintro x ⟨⟨z, hz⟩, rfl⟩
  exact even_le_center hz

end GradedSupercommutativity

/-! ### 2. Higher Multivector Interior Contraction and Reversed Determinant Pairing -/

section MultivectorContraction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Higher multivector interior contraction**: the universal `R`-algebra homomorphism
`ExteriorAlgebra R (Module.Dual R M) →ₐ[R] Module.End R (ExteriorAlgebra R M)` sending each dual
generator `ι R φ` to left interior contraction `CliffordAlgebra.contractLeft φ`. -/
def contractLeftAlgHom :
    ExteriorAlgebra R (Module.Dual R M) →ₐ[R] Module.End R (ExteriorAlgebra R M) :=
  lift R
    ⟨contractLeft (Q := (0 : QuadraticForm R M)),
      fun φ ↦ LinearMap.ext (contractLeft_contractLeft φ)⟩

/-- Definitional characterization of `ExteriorAlgebra.contractLeftAlgHom`. -/
theorem contractLeftAlgHom_def :
    contractLeftAlgHom (R := R) (M := M) =
      lift R
        ⟨contractLeft (Q := (0 : QuadraticForm R M)),
          fun φ ↦ LinearMap.ext (contractLeft_contractLeft φ)⟩ :=
  rfl

/-- `contractLeftAlgHom` sends a dual generator `ι R φ` to left interior contraction
`CliffordAlgebra.contractLeft φ`. -/
@[simp, grind =]
theorem contractLeftAlgHom_ι (φ : Module.Dual R M) :
    contractLeftAlgHom (ι R φ) = contractLeft (Q := (0 : QuadraticForm R M)) φ :=
  lift_ι_apply _ _ _ _

/-- Pointwise evaluation of `contractLeftAlgHom` on a dual generator `ι R φ`. -/
@[grind =]
theorem contractLeftAlgHom_ι_apply (φ : Module.Dual R M) (ω : ExteriorAlgebra R M) :
    contractLeftAlgHom (ι R φ) ω = contractLeft (Q := (0 : QuadraticForm R M)) φ ω := by
  rw [contractLeftAlgHom_ι]

/-- Contracting by `(1 : ExteriorAlgebra R (Module.Dual R M))` acts as the identity on
`ExteriorAlgebra R M`. -/
@[grind =]
theorem contractLeftAlgHom_one_apply (ω : ExteriorAlgebra R M) :
    contractLeftAlgHom (1 : ExteriorAlgebra R (Module.Dual R M)) ω = ω := by
  rw [map_one, one_apply_eq_self]

/-- Contracting by an exterior product `η₁ * η₂` of dual multivectors acts by composition
`contractLeftAlgHom η₁ (contractLeftAlgHom η₂ ω)`. -/
@[grind =]
theorem contractLeftAlgHom_mul_apply (η₁ η₂ : ExteriorAlgebra R (Module.Dual R M))
    (ω : ExteriorAlgebra R M) :
    contractLeftAlgHom (η₁ * η₂) ω = contractLeftAlgHom η₁ (contractLeftAlgHom η₂ ω) := by
  rw [map_mul, mul_apply_eq_comp]

/-- Contracting by a scalar `algebraMap R _ r` acts by scalar multiplication `r • ω`. -/
@[grind =]
theorem contractLeftAlgHom_algebraMap_apply (r : R) (ω : ExteriorAlgebra R M) :
    contractLeftAlgHom (algebraMap R (ExteriorAlgebra R (Module.Dual R M)) r) ω = r • ω := by
  rw [AlgHom.commutes, Module.algebraMap_end_apply]

/-- Contracting by a pure `a`-fold dual wedge `ιMulti R a φ` acts as the ordered composition
`(φ 0 ⌋ ·) ∘ ⋯ ∘ (φ (a - 1) ⌋ ·)` in `Module.End R (ExteriorAlgebra R M)`. -/
theorem contractLeftAlgHom_ιMulti {a : ℕ} (φ : Fin a → Module.Dual R M) :
    contractLeftAlgHom (ιMulti R a φ) =
      (List.ofFn fun i ↦
        (contractLeft (Q := (0 : QuadraticForm R M)) (φ i) :
          Module.End R (ExteriorAlgebra R M))).prod := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [ιMulti_succ_apply, map_mul, contractLeftAlgHom_ι, List.ofFn_succ, List.prod_cons, ih]
    rfl

/-- Pointwise evaluation of `contractLeftAlgHom` on a pure `a`-fold dual wedge `ιMulti R a φ`. -/
theorem contractLeftAlgHom_ιMulti_apply {a : ℕ} (φ : Fin a → Module.Dual R M)
    (ω : ExteriorAlgebra R M) :
    contractLeftAlgHom (ιMulti R a φ) ω =
      ((List.ofFn fun i ↦
        (contractLeft (Q := (0 : QuadraticForm R M)) (φ i) :
          Module.End R (ExteriorAlgebra R M))).prod) ω := by
  rw [contractLeftAlgHom_ιMulti]

/-- **Homogeneous degree lowering for multivector contraction**: contracting `ω ∈ ⋀[R]^(a + b) M`
by `η ∈ ⋀[R]^a (Module.Dual R M)` lands in `⋀[R]^b M`. -/
theorem contractLeftAlgHom_mem_exteriorPower {a b : ℕ}
    {η : ExteriorAlgebra R (Module.Dual R M)} (hη : η ∈ ⋀[R]^a (Module.Dual R M))
    {ω : ExteriorAlgebra R M} (hω : ω ∈ ⋀[R]^(a + b) M) :
    contractLeftAlgHom η ω ∈ ⋀[R]^b M := by
  induction hη using Submodule.pow_induction_on_left' generalizing b ω with
  | algebraMap r =>
    rw [contractLeftAlgHom_algebraMap_apply]
    rw [zero_add] at hω
    exact Submodule.smul_mem _ r hω
  | add x y _ _ _ ihx ihy =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ihx hω) (ihy hω)
  | mem_mul m hm k x _ ih =>
    obtain ⟨φ, rfl⟩ := hm
    rw [contractLeftAlgHom_mul_apply, contractLeftAlgHom_ι_apply]
    have hω' : ω ∈ ⋀[R]^(k + (b + 1)) M := by
      rwa [show k + (b + 1) = (k + 1) + b by omega]
    exact TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower φ (ih hω')

/-- **Sub-degree vanishing for multivector contraction**: if `η ∈ ⋀[R]^a (Module.Dual R M)` and
`ω ∈ ⋀[R]^p M` with `p < a`, then `contractLeftAlgHom η ω = 0`. -/
theorem contractLeftAlgHom_eq_zero_of_lt {a p : ℕ}
    {η : ExteriorAlgebra R (Module.Dual R M)} (hη : η ∈ ⋀[R]^a (Module.Dual R M))
    {ω : ExteriorAlgebra R M} (hω : ω ∈ ⋀[R]^p M) (hpa : p < a) :
    contractLeftAlgHom η ω = 0 := by
  induction hη using Submodule.pow_induction_on_left' generalizing p ω with
  | algebraMap r => omega
  | add x y _ _ _ ihx ihy =>
    rw [map_add, LinearMap.add_apply, ihx hω hpa, ihy hω hpa, add_zero]
  | mem_mul m hm k x hx ih =>
    obtain ⟨φ, rfl⟩ := hm
    rw [contractLeftAlgHom_mul_apply, contractLeftAlgHom_ι_apply]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hpa) with hlt | rfl
    · rw [ih hω hlt, map_zero]
    · have h0 : contractLeftAlgHom x ω ∈ ⋀[R]^0 M :=
        contractLeftAlgHom_mem_exteriorPower hx (by rwa [add_zero])
      exact TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero φ h0

/-- Contracting a `k`-fold wedge `ιMulti R k v` by the reversal of a `k`-fold dual wedge
`ιMulti R k φ` produces the scalar determinant `det (φ i (v j))` in degree `0`. -/
theorem contractLeftAlgHom_reverse_ιMulti_ιMulti :
    ∀ {k : ℕ} (φ : Fin k → Module.Dual R M) (v : Fin k → M),
      contractLeftAlgHom (reverse (ιMulti R k φ)) (ιMulti R k v) =
        algebraMap R (ExteriorAlgebra R M)
          (Matrix.det (Matrix.of fun i j : Fin k ↦ φ i (v j)))
  | 0, φ, v => by simp
  | k + 1, φ, v => by
    rw [ιMulti_succ_apply φ, reverse.map_mul, reverse_ι, contractLeftAlgHom_mul_apply,
      contractLeftAlgHom_ι_apply, TauCeti.ExteriorAlgebra.contractLeft_ιMulti, map_sum,
      Matrix.det_succ_row_zero (n := k), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, contractLeftAlgHom_reverse_ιMulti_ιMulti, Algebra.smul_def,
      ← RingHom.map_mul]
    congr 1

/-- **Reversed multivector contraction equals the canonical determinant duality pairing**: for all
`η : ⋀[R]^k (Module.Dual R M)` and `ω : ⋀[R]^k M`, contracting `ω` by `reverse η` yields
`algebraMap R (ExteriorAlgebra R M) (exteriorPower.pairingDual R M k η ω)`. -/
theorem contractLeftAlgHom_reverse_eq_algebraMap_pairingDual {k : ℕ}
    (η : ⋀[R]^k (Module.Dual R M)) (ω : ⋀[R]^k M) :
    contractLeftAlgHom (reverse (η : ExteriorAlgebra R (Module.Dual R M)))
        (ω : ExteriorAlgebra R M) =
      algebraMap R (ExteriorAlgebra R M) (exteriorPower.pairingDual R M k η ω) := by
  let L : ⋀[R]^k (Module.Dual R M) →ₗ[R] ⋀[R]^k M →ₗ[R] ExteriorAlgebra R M :=
    LinearMap.mk₂ R
      (fun η ω ↦ contractLeftAlgHom
        (reverse (η : ExteriorAlgebra R (Module.Dual R M))) (ω : ExteriorAlgebra R M))
      (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul])
  let Rmap : ⋀[R]^k (Module.Dual R M) →ₗ[R] ⋀[R]^k M →ₗ[R] ExteriorAlgebra R M :=
    LinearMap.compr₂ (exteriorPower.pairingDual R M k)
      (Algebra.linearMap R (ExteriorAlgebra R M))
  change L η ω = Rmap η ω
  suffices h : L = Rmap by rw [h]
  ext φ v
  simp only [LinearMap.compAlternatingMap_apply, L, Rmap, LinearMap.mk₂_apply,
    LinearMap.compr₂_apply, Algebra.linearMap_apply, exteriorPower.ιMulti_apply_coe,
    exteriorPower.pairingDual_ιMulti_ιMulti]
  rw [contractLeftAlgHom_reverse_ιMulti_ιMulti]
  congr 1
  rw [← Matrix.det_transpose]
  rfl

/-- Applying the constant-term augmentation `algebraMapInv` to `contractLeftAlgHom (reverse η) ω`
recovers `exteriorPower.pairingDual R M k η ω`. -/
@[simp, grind =]
theorem algebraMapInv_contractLeftAlgHom_reverse {k : ℕ}
    (η : ⋀[R]^k (Module.Dual R M)) (ω : ⋀[R]^k M) :
    algebraMapInv
      (contractLeftAlgHom (reverse (η : ExteriorAlgebra R (Module.Dual R M)))
        (ω : ExteriorAlgebra R M)) =
      exteriorPower.pairingDual R M k η ω := by
  rw [contractLeftAlgHom_reverse_eq_algebraMap_pairingDual, algebraMap_leftInverse]

end MultivectorContraction

/-! ### 3. Intrinsic Exterior Euler Degree Operator and Finite-Basis Trace Expansion -/

section EulerOperator

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Intrinsic exterior Euler degree operator**: the basis-free `R`-linear endomorphism of
`ExteriorAlgebra R M` multiplying each `q`-fold alternating product `ιMulti R q v` by its exterior
degree `q`. -/
def eulerOperator : Module.End R (ExteriorAlgebra R M) :=
  liftAlternating (fun q ↦ q • ιMulti R q)

/-- Definitional characterization of `ExteriorAlgebra.eulerOperator`. -/
theorem eulerOperator_def :
    eulerOperator (R := R) (M := M) = liftAlternating (fun q ↦ q • ιMulti R q) :=
  rfl

/-- `eulerOperator` multiplies every `q`-fold alternating product `ιMulti R q v` by `q`. -/
@[simp, grind =]
theorem eulerOperator_ιMulti {q : ℕ} (v : Fin q → M) :
    eulerOperator (ιMulti R q v) = q • ιMulti R q v := by
  simp [eulerOperator_def]

/-- The exterior Euler operator vanishes on `(1 : ExteriorAlgebra R M)`. -/
@[simp, grind =]
theorem eulerOperator_one :
    eulerOperator (1 : ExteriorAlgebra R M) = 0 := by
  simp [eulerOperator_def]

/-- The exterior Euler operator vanishes on scalars `algebraMap R (ExteriorAlgebra R M) r`. -/
@[simp, grind =]
theorem eulerOperator_algebraMap (r : R) :
    eulerOperator (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  simp [eulerOperator_def]

/-- The exterior Euler operator fixes every degree-`1` generator `ι R m`. -/
@[simp, grind =]
theorem eulerOperator_ι (m : M) :
    eulerOperator (ι R m) = ι R m := by
  simp [eulerOperator_def]

/-- **Homogeneous degree-eigenvalue law**: `eulerOperator` multiplies every homogeneous element
`ω ∈ ⋀[R]^q M` by `q`. -/
theorem eulerOperator_of_mem_exteriorPower {q : ℕ} {ω : ExteriorAlgebra R M}
    (hω : ω ∈ ⋀[R]^q M) : eulerOperator ω = q • ω := by
  rw [← ιMulti_span_fixedDegree] at hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact eulerOperator_ιMulti v
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, smul_add]
  | smul r x _ ih => rw [map_smul, ih, smul_comm]

/-- On the exterior-algebra basis attached to any linearly ordered basis `b` of `M`,
`eulerOperator` scales `b.ExteriorAlgebra s` by `s.card`. -/
@[simp, grind =]
theorem eulerOperator_basis {I : Type*} [LinearOrder I] (b : Module.Basis I R M) (s : Finset I) :
    eulerOperator (b.ExteriorAlgebra s) = s.card • b.ExteriorAlgebra s :=
  eulerOperator_of_mem_exteriorPower <| by
    rw [basis_apply]
    exact ιMulti_range R _ ⟨_, rfl⟩

/-- Left generator Leibniz step for `eulerOperator`:
`eulerOperator (ι R m * ω) = ι R m * ω + ι R m * eulerOperator ω`. -/
theorem eulerOperator_ι_mul (m : M) (ω : ExteriorAlgebra R M) :
    eulerOperator (ι R m * ω) = ι R m * ω + ι R m * eulerOperator ω := by
  let L : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
    eulerOperator ∘ₗ LinearMap.mulLeft R (ι R m)
  let Rmap : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
    LinearMap.mulLeft R (ι R m) + LinearMap.mulLeft R (ι R m) ∘ₗ eulerOperator
  change L ω = Rmap ω
  suffices h : L = Rmap by rw [h]
  ext q v
  simp only [L, Rmap, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.mulLeft_apply, eulerOperator_ιMulti]
  have hcons : ι R m * ιMulti R q v = ιMulti R (q + 1) (Fin.cons m v) := by
    refine (ιMulti_succ_apply (Fin.cons m v)).symm.trans ?_
    simp [Matrix.vecTail]
  rw [mul_smul_comm, hcons, eulerOperator_ιMulti, add_smul, one_smul, add_comm]

/-- **Even Leibniz derivation law**: `eulerOperator` is an `R`-linear derivation of the associative
algebra `ExteriorAlgebra R M`. -/
theorem eulerOperator_mul (ω η : ExteriorAlgebra R M) :
    eulerOperator (ω * η) = eulerOperator ω * η + ω * eulerOperator η := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [← Algebra.smul_def, map_smul, eulerOperator_algebraMap, zero_mul, zero_add,
      Algebra.smul_def]
  | add x y ihx ihy =>
    rw [add_mul, map_add, ihx, ihy, map_add, add_mul, add_mul]
    abel
  | ι_mul x m ih =>
    change eulerOperator ((ι R m * x) * η) =
      eulerOperator (ι R m * x) * η + (ι R m * x) * eulerOperator η
    rw [mul_assoc, eulerOperator_ι_mul, ih, eulerOperator_ι_mul]
    simp only [mul_add, add_mul, mul_assoc]
    abel

/-- **Functoriality of `eulerOperator`**: for every `R`-linear map `f : M →ₗ[R] N`,
`ExteriorAlgebra.map f` intertwines `eulerOperator` on `M` and `eulerOperator` on `N`. -/
theorem map_eulerOperator (f : M →ₗ[R] N) (ω : ExteriorAlgebra R M) :
    map f (eulerOperator ω) = eulerOperator (map f ω) := by
  let L : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R N :=
    (map f).toLinearMap ∘ₗ eulerOperator
  let Rmap : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R N :=
    eulerOperator ∘ₗ (map f).toLinearMap
  change L ω = Rmap ω
  suffices h : L = Rmap by rw [h]
  ext q v
  simp [L, Rmap]

/-- Operator-level functoriality `(map f).toLinearMap ∘ₗ eulerOperator =
eulerOperator ∘ₗ (map f).toLinearMap`. -/
theorem map_comp_eulerOperator (f : M →ₗ[R] N) :
    (map f).toLinearMap ∘ₗ eulerOperator = eulerOperator ∘ₗ (map f).toLinearMap :=
  LinearMap.ext (map_eulerOperator f)

/-- `eulerOperator` commutes with the grade parity involution `CliffordAlgebra.involute`. -/
@[simp, grind =]
theorem involute_eulerOperator (ω : ExteriorAlgebra R M) :
    involute (Q := (0 : QuadraticForm R M)) (eulerOperator ω) =
      eulerOperator (involute (Q := (0 : QuadraticForm R M)) ω) := by
  have hinv : involute (Q := (0 : QuadraticForm R M)) = map (-LinearMap.id) := by
    ext m
    simp
  rw [hinv, map_eulerOperator]

private theorem reverse_mem_exteriorPower_of_mem {q : ℕ} {ω : ExteriorAlgebra R M}
    (hω : ω ∈ ⋀[R]^q M) :
    reverse (Q := (0 : QuadraticForm R M)) ω ∈ ⋀[R]^q M := by
  have hcomap : (⋀[R]^q M).comap (reverse (Q := (0 : QuadraticForm R M))) = ⋀[R]^q M := by
    rw [exteriorPower, submodule_comap_pow_reverse, ι_range_comap_reverse]
  exact Submodule.mem_comap.mp (hcomap.symm ▸ hω)

/-- `eulerOperator` commutes with the reversal anti-involution `CliffordAlgebra.reverse`. -/
@[simp, grind =]
theorem reverse_eulerOperator (ω : ExteriorAlgebra R M) :
    reverse (Q := (0 : QuadraticForm R M)) (eulerOperator ω) =
      eulerOperator (reverse (Q := (0 : QuadraticForm R M)) ω) := by
  let L : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
    reverse (Q := (0 : QuadraticForm R M)) ∘ₗ eulerOperator
  let Rmap : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
    eulerOperator ∘ₗ reverse (Q := (0 : QuadraticForm R M))
  change L ω = Rmap ω
  suffices h : L = Rmap by rw [h]
  ext q v
  simp only [L, Rmap, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    eulerOperator_ιMulti, map_nsmul]
  exact (eulerOperator_of_mem_exteriorPower
    (reverse_mem_exteriorPower_of_mem (ιMulti_range R q ⟨v, rfl⟩))).symm

/-- The constant-term augmentation `algebraMapInv` annihilates the image of `eulerOperator`. -/
@[simp, grind =]
theorem algebraMapInv_eulerOperator (ω : ExteriorAlgebra R M) :
    algebraMapInv (eulerOperator ω) = 0 := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | ι_mul x m _ =>
    change algebraMapInv (eulerOperator (ι R m * x)) = 0
    rw [eulerOperator_ι_mul, map_add, map_mul, map_mul, algebraMapInv_ι, zero_mul, zero_mul,
      add_zero]

/-- **Creation commutator** (composition form): `[eulerOperator, ε(v)] = ε(v)` for left wedge
multiplication `ε(v) = LinearMap.mulLeft R (ι R v)`. -/
theorem eulerOperator_comp_mulLeft_ι_sub (v : M) :
    eulerOperator ∘ₗ LinearMap.mulLeft R (ι R v) -
        LinearMap.mulLeft R (ι R v) ∘ₗ eulerOperator =
      LinearMap.mulLeft R (ι R v) :=
  LinearMap.ext fun ω ↦ by simp [eulerOperator_ι_mul]

/-- **Creation commutator** (Lie bracket form on `Module.End R (ExteriorAlgebra R M)`):
`⁅eulerOperator, LinearMap.mulLeft R (ι R v)⁆ = LinearMap.mulLeft R (ι R v)`. -/
@[simp, grind =]
theorem lie_eulerOperator_mulLeft_ι (v : M) :
    ⁅(eulerOperator : Module.End R (ExteriorAlgebra R M)), LinearMap.mulLeft R (ι R v)⁆ =
      LinearMap.mulLeft R (ι R v) := by
  rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact eulerOperator_comp_mulLeft_ι_sub v

/-- **Contraction commutator** (composition form): `[eulerOperator, ι(φ)] = -ι(φ)` for left
interior contraction `ι(φ) = CliffordAlgebra.contractLeft φ`. -/
theorem eulerOperator_comp_contractLeft_sub (φ : Module.Dual R M) :
    eulerOperator ∘ₗ contractLeft (Q := (0 : QuadraticForm R M)) φ -
        contractLeft (Q := (0 : QuadraticForm R M)) φ ∘ₗ eulerOperator =
      -contractLeft (Q := (0 : QuadraticForm R M)) φ := by
  ext q v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.neg_apply, eulerOperator_ιMulti, map_nsmul]
  rcases q with _ | q
  · simp [contractLeft_one]
  · have hmem : contractLeft (Q := (0 : QuadraticForm R M)) φ (ιMulti R (q + 1) v) ∈ ⋀[R]^q M :=
      TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower φ (ιMulti_range R (q + 1) ⟨v, rfl⟩)
    rw [eulerOperator_of_mem_exteriorPower hmem, add_smul, one_smul, sub_add_cancel_left]

/-- **Contraction commutator** (Lie bracket form on `Module.End R (ExteriorAlgebra R M)`):
`⁅eulerOperator, contractLeft φ⁆ = -contractLeft φ`. -/
@[simp, grind =]
theorem lie_eulerOperator_contractLeft (φ : Module.Dual R M) :
    ⁅(eulerOperator : Module.End R (ExteriorAlgebra R M)),
        contractLeft (Q := (0 : QuadraticForm R M)) φ⁆ =
      -contractLeft (Q := (0 : QuadraticForm R M)) φ := by
  rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact eulerOperator_comp_contractLeft_sub φ

end EulerOperator

/-! ### 4. Nontriviality Witnesses on `Fin 2 → R` -/

section Witnesses

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, the exterior Euler operator on `M = Fin 2 → R` is
nonzero (witnessed on `ι R (Pi.single 0 1)`). -/
theorem eulerOperator_ne_zero :
    (eulerOperator : Module.End R (ExteriorAlgebra R (Fin 2 → R))) ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (ι R (Pi.single 0 1))
  rw [eulerOperator_ι, LinearMap.zero_apply, ι_eq_zero_iff] at h1
  exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrFun h1 0)

/-- Over any nontrivial commutative ring `R`, the exterior Euler operator on `M = Fin 2 → R` is
distinct from `LinearMap.id` (witnessed on `(1 : ExteriorAlgebra R (Fin 2 → R))`). -/
theorem eulerOperator_ne_id :
    (eulerOperator : Module.End R (ExteriorAlgebra R (Fin 2 → R))) ≠ LinearMap.id := by
  intro h
  have h1 := LinearMap.congr_fun h 1
  rw [eulerOperator_one, LinearMap.id_apply] at h1
  exact (zero_ne_one : (0 : ExteriorAlgebra R (Fin 2 → R)) ≠ 1) h1

/-- Over any nontrivial commutative ring `R`, the higher multivector contraction homomorphism
`contractLeftAlgHom` on `M = Fin 2 → R` is nonzero as an `R`-linear map (and acts nontrivially in
positive dual degree on `ι R (LinearMap.proj 0)`). -/
theorem contractLeftAlgHom_toLinearMap_ne_zero :
    (contractLeftAlgHom (R := R) (M := Fin 2 → R)).toLinearMap ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun
    (LinearMap.congr_fun h (ι R (LinearMap.proj (R := R) (0 : Fin 2))))
    (ι R (Pi.single 0 1))
  simp only [AlgHom.toLinearMap_apply, contractLeftAlgHom_ι_apply, contractLeft_ι,
    LinearMap.proj_apply, Pi.single_eq_same, map_one, LinearMap.zero_apply] at h1
  exact (one_ne_zero : (1 : ExteriorAlgebra R (Fin 2 → R)) ≠ 0) h1

end Witnesses

end ExteriorAlgebra

/-! ### 5. Finite-Basis Trace Expansion and Basis Independence -/

namespace Module.Basis

section BasisTrace

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Finite-basis trace expansion of `ExteriorAlgebra.eulerOperator`**: for any finite basis `b`
of `M`, summing left wedge creation by `b i` composed with interior contraction by `b.coord i`
recovers the intrinsic Euler degree operator `ExteriorAlgebra.eulerOperator`. -/
theorem sum_mulLeft_comp_contractLeft_coord {κ : Type*} [Fintype κ] (b : Module.Basis κ R M) :
    ∑ i : κ, (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R (b i))).comp
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i)) =
      _root_.ExteriorAlgebra.eulerOperator := by
  classical
  let : LinearOrder κ := LinearOrder.lift' _ (Fintype.equivFin κ).injective
  refine b.ExteriorAlgebra.ext fun s ↦ ?_
  have hs : b.ExteriorAlgebra s ∈ ⋀[R]^s.card M := by
    rw [_root_.ExteriorAlgebra.basis_apply]
    exact _root_.ExteriorAlgebra.ιMulti_range R _ ⟨_, rfl⟩
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    b.sum_ι_mul_contractLeft_coord hs, _root_.ExteriorAlgebra.eulerOperator_basis]

/-- Pointwise finite-basis trace formula for `ExteriorAlgebra.eulerOperator`:
`∑ i, ι R (b i) * contractLeft (b.coord i) ω = eulerOperator ω`. -/
theorem sum_ι_mul_contractLeft_coord_eq_eulerOperator {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) (ω : _root_.ExteriorAlgebra R M) :
    ∑ i : κ, _root_.ExteriorAlgebra.ι R (b i) *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) ω =
      _root_.ExteriorAlgebra.eulerOperator ω := by
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply] using
    LinearMap.congr_fun (b.sum_mulLeft_comp_contractLeft_coord) ω

/-- **Basis independence of the creation-contraction trace**: for any two finite bases
`b : Module.Basis κ R M` and `b' : Module.Basis κ' R M`, their creation-contraction sums in
`Module.End R (_root_.ExteriorAlgebra R M)` are identical. -/
theorem sum_mulLeft_comp_contractLeft_coord_eq {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (b : Module.Basis κ R M) (b' : Module.Basis κ' R M) :
    ∑ i : κ, (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R (b i))).comp
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i)) =
      ∑ j : κ', (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R (b' j))).comp
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (b'.coord j)) := by
  rw [b.sum_mulLeft_comp_contractLeft_coord, b'.sum_mulLeft_comp_contractLeft_coord]

end BasisTrace

end Module.Basis
