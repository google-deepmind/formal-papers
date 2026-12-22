module

public import TauCeti.RepresentationTheory.Compact.FrobeniusSchur.Basic
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.Weyl.Integration
public import TauCeti.Topology.Algebra.OrthogonalGroup
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Central Spin Parity, Faithfulness Trichotomy, and Quotient Descent to `SO(3)`

Conjugation of traceless Hermitian `2 × 2` complex matrices by `SU(2)` defines the surjective
two-sheeted covering homomorphism `TauCeti.SU2.toSO3 : SU(2) →* SO(3)` with kernel equal to the
center `Z(SU(2)) = {1, -1}` (`TauCeti.SU2.ker_toSO3`, `TauCeti.SU2.toSO3_eq_one_iff`), inducing the
topological group isomorphism `TauCeti.SU2.quotientKerToSO3 : SU(2) ⧸ toSO3.ker ≃ₜ* SO(3)`.

This module develops the spin-parity and `SO(3)` descent theory of the finite-dimensional
irreducible representations of `SU(2)` and `SO(3)`:

1. **Central spin involution and central scalar parity**: `TauCeti.SU2.spinNegOne` (`-I₂ ∈ SU(2)`),
   its exact order `2`, explicit characterizations and cardinalities of `Z(SU(2))` and `toSO3.ker`,
   double-cover fiber equality `TauCeti.SU2.toSO3_eq_iff`, and central scalar action `(-1) ^ d` on
   `Symᵈ(ℂ²)`, `symPowerModel d`, and `(symPower d).character`.
2. **Complete kernel and faithfulness trichotomy**: `TauCeti.SU2.ker_symPower_zero`,
   `TauCeti.SU2.ker_symPower_eq_top_iff`, `TauCeti.SU2.ker_symPower_le_center_of_pos`,
   `TauCeti.SU2.ker_symPower_eq_bot_iff` / `TauCeti.SU2.injective_symPower_iff` (`Odd d`),
   `TauCeti.SU2.ker_symPower_eq_ker_toSO3_iff` / `TauCeti.SU2.ker_symPower_eq_center_iff`
   (`Even d ∧ d ≠ 0`), `TauCeti.SU2.ker_toSO3_le_ker_symPower_iff` (`Even d`), and matching kernel
   identifications for `symPowerModel d`.
3. **Spherical descent and classification of irreducibles of `SO(3)`**: the descended
   `(2ℓ + 1)`-dimensional continuous spherical representations `TauCeti.SU2.so3SymPowerModel ℓ`,
   their continuity, irreducibility, pairwise non-isomorphism, characters on `toSO3 g` and axial
   rotations, faithfulness for all `ℓ ≥ 1`, Haar measure preservation along `toSO3`, orthogonal
   Frobenius–Schur indicator `ν₂(σ_ℓ) = 1`, exhaustion and uniqueness of finite-dimensional
   continuous complex irreducibles of `SO(3)`, and the odd-dimension theorem
   `TauCeti.SU2.odd_finrank_of_isIrreducible_so3`.

## Main declarations

* `TauCeti.SU2.spinNegOne`: the central spin involution `-I₂ = diag(-1, -1) ∈ SU(2)`.
* `TauCeti.SU2.mem_ker_toSO3_iff`, `TauCeti.SU2.toSO3_eq_iff`:
  explicit two-element descriptions of `toSO3.ker` and fibers of `toSO3`.
* `TauCeti.SU2.symPower_spinNegOne`, `TauCeti.SU2.symPowerModel_spinNegOne_apply`,
  `TauCeti.SU2.character_symPower_spinNegOne`: scalar action `(-1) ^ d` of `spinNegOne`.
* `TauCeti.SU2.ker_symPower_eq_top_iff`, `TauCeti.SU2.ker_symPower_le_center_of_pos`,
  `TauCeti.SU2.ker_symPower_eq_bot_iff`, `TauCeti.SU2.injective_symPower_iff`,
  `TauCeti.SU2.ker_symPower_eq_ker_toSO3_iff`, `TauCeti.SU2.ker_toSO3_le_ker_symPower_iff`:
  complete kernel and faithfulness trichotomy for `symPower d`.
* `TauCeti.SU2.so3SymPowerModel`: the `(2ℓ + 1)`-dimensional continuous spherical representation
  `σ_ℓ` of `SO(3)` descended from `symPowerModel (2 * ℓ)`.
* `TauCeti.SU2.continuous_so3SymPowerModel`, `TauCeti.SU2.isIrreducible_so3SymPowerModel`,
  `TauCeti.SU2.nonempty_equiv_so3SymPowerModel_iff`, `TauCeti.SU2.ker_so3SymPowerModel_of_pos`:
  continuity, irreducibility, pairwise inequivalence, and faithfulness of `so3SymPowerModel ℓ`.
* `TauCeti.SU2.measurePreserving_toSO3`, `TauCeti.SU2.frobeniusSchurIndicator_so3SymPowerModel`:
  Haar probability measure preservation of `toSO3` and orthogonal reality `ν₂(σ_ℓ) = 1`.
* `TauCeti.SU2.exists_nonempty_equiv_so3SymPowerModel`,
  `TauCeti.SU2.existsUnique_nonempty_equiv_so3SymPowerModel`,
  `TauCeti.SU2.odd_finrank_of_isIrreducible_so3`: complete classification and odd-dimension law for
  finite-dimensional continuous irreducible complex representations of `SO(3)`.

## References

* Sergii Myroshnychenko, Dmitry Ryabogin, Christos Saroglou, *On convex bodies with rotationally
  symmetric planar projections*, arXiv:2609.27192 (2026) (source licensed under CC BY 4.0).
-/

public section

open Matrix MeasureTheory
open scoped TensorProduct

namespace TauCeti.SU2

/-! ### The central spin involution and central scalar parity -/

/-- The central spin involution `-I₂ = diag(-1, -1)` of `SU(2)`, corresponding to `-1 ∈ S¹` under
the maximal-torus homomorphism `TauCeti.SU2.torusHom`. -/
noncomputable def spinNegOne : SU2 := torusHom (-1)

/-- Unfolding identity for `TauCeti.SU2.spinNegOne` as `torusHom (-1)`. -/
theorem spinNegOne_def : spinNegOne = torusHom (-1) := (rfl)

/-- As a `2 × 2` complex matrix, `spinNegOne` equals `-1`. -/
@[simp, grind =]
theorem coe_spinNegOne : (spinNegOne : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [spinNegOne_def, coe_torusHom]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The central spin involution `spinNegOne` is distinct from the identity of `SU(2)`. -/
theorem spinNegOne_ne_one : spinNegOne ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  rw [coe_spinNegOne] at h00
  norm_num at h00

/-- Multiplying `spinNegOne` by itself yields the identity of `SU(2)`. -/
@[simp, grind =]
theorem spinNegOne_mul_self : spinNegOne * spinNegOne = 1 := by
  apply Subtype.ext
  simp

/-- The square of `spinNegOne` in `SU(2)` is `1`. -/
@[simp, grind =]
theorem spinNegOne_sq : spinNegOne ^ 2 = 1 := by
  rw [sq, spinNegOne_mul_self]

/-- `spinNegOne` is its own inverse in `SU(2)`. -/
@[simp, grind =]
theorem spinNegOne_inv : spinNegOne⁻¹ = spinNegOne :=
  inv_eq_of_mul_eq_one_left spinNegOne_mul_self

/-- The central spin involution `spinNegOne` has exact multiplicative order `2` in `SU(2)`. -/
@[simp]
theorem orderOf_spinNegOne : orderOf spinNegOne = 2 :=
  orderOf_eq_prime spinNegOne_sq spinNegOne_ne_one

/-- The central spin involution `spinNegOne` belongs to the maximal torus of `SU(2)`. -/
theorem spinNegOne_mem_torus : spinNegOne ∈ torus := by
  rw [spinNegOne_def]
  exact torusHom_mem_torus (-1)

/-- The central spin involution `spinNegOne` lies in the kernel of the Pauli double cover
`toSO3 : SU(2) →* SO(3)`. -/
theorem spinNegOne_mem_ker_toSO3 : spinNegOne ∈ toSO3.ker := by
  rw [MonoidHom.mem_ker, toSO3_eq_one_iff, coe_spinNegOne]
  exact Or.inr rfl

/-- The Pauli double cover `toSO3` sends `spinNegOne` to the identity rotation `1`. -/
@[simp, grind =]
theorem toSO3_spinNegOne : toSO3 spinNegOne = 1 :=
  MonoidHom.mem_ker.mp spinNegOne_mem_ker_toSO3

/-- The central spin involution `spinNegOne` lies in the center of `SU(2)`. -/
theorem spinNegOne_mem_center : spinNegOne ∈ Subgroup.center SU2 := by
  rw [← ker_toSO3]
  exact spinNegOne_mem_ker_toSO3

/-- An element of `SU(2)` lies in the kernel of `toSO3` if and only if it is `1` or `spinNegOne`. -/
theorem mem_ker_toSO3_iff {g : SU2} : g ∈ toSO3.ker ↔ g = 1 ∨ g = spinNegOne := by
  rw [MonoidHom.mem_ker, toSO3_eq_one_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr (Subtype.ext (by simpa using h))
  · rintro (rfl | rfl)
    · exact Or.inl (OneMemClass.coe_one _)
    · exact Or.inr coe_spinNegOne

/-- The kernel of the Pauli double cover `toSO3 : SU(2) →* SO(3)` has cardinality `2`. -/
theorem natCard_ker_toSO3 : Nat.card toSO3.ker = 2 := by
  rw [ker_toSO3, natCard_center]

/-- Two elements of `SU(2)` map to the same rotation under `toSO3` if and only if they are equal or
differ by left multiplication by `spinNegOne`. -/
theorem toSO3_eq_iff {g h : SU2} : toSO3 g = toSO3 h ↔ g = h ∨ g = spinNegOne * h := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, mem_ker_toSO3_iff,
    mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

/-- In degree `d`, the central spin involution `spinNegOne` acts on `Symᵈ(ℂ²)` as scalar
multiplication by `(-1) ^ d`. -/
theorem symPower_spinNegOne_apply (d : ℕ) (v : Sym[ℂ]^d(Fin 2 → ℂ)) :
    symPower d spinNegOne v = (-1 : ℂ) ^ d • v := by
  have hb : ∀ i : Fin (d + 1),
      symPower d spinNegOne (weightBasis d i) = (-1 : ℂ) ^ d • weightBasis d i := by
    intro i
    rw [spinNegOne_def, symPower_torusHom_weightBasis]
    congr 1
    rw [Circle.coe_neg, Circle.coe_one, weight_def, zpow_sub₀ (by norm_num), _root_.zpow_mul]
    norm_num
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · simp [pow_mul]
    · simp [pow_add, pow_mul]
  conv_lhs => rw [← (weightBasis d).sum_repr v]
  rw [map_sum]
  simp_rw [map_smul, hb, smul_comm _ ((-1 : ℂ) ^ d), ← Finset.smul_sum, (weightBasis d).sum_repr]

/-- In degree `d`, `symPower d spinNegOne` is the scalar endomorphism `(-1) ^ d • 1`. -/
@[simp↓]
theorem symPower_spinNegOne (d : ℕ) : symPower d spinNegOne = (-1 : ℂ) ^ d • 1 :=
  LinearMap.ext (symPower_spinNegOne_apply d)

/-- In degree `d`, `symPowerModel d spinNegOne` scales every vector `x` by `(-1) ^ d`. -/
@[simp↓]
theorem symPowerModel_spinNegOne_apply (d : ℕ) (x : EuclideanSpace ℂ (Fin (d + 1))) :
    symPowerModel d spinNegOne x = (-1 : ℂ) ^ d • x := by
  rw [symPowerModel_apply, symPower_spinNegOne_apply, map_smul, LinearEquiv.apply_symm_apply]

/-- In degree `d`, `symPowerModel d spinNegOne` is the continuous scalar operator `(-1) ^ d • 1`. -/
theorem symPowerModel_spinNegOne (d : ℕ) : symPowerModel d spinNegOne = (-1 : ℂ) ^ d • 1 :=
  ContinuousLinearMap.ext (symPowerModel_spinNegOne_apply d)

/-- The character of `Symᵈ(ℂ²)` at `spinNegOne` equals `(-1) ^ d * (d + 1)`. -/
@[simp]
theorem character_symPower_spinNegOne (d : ℕ) :
    (symPower d).character spinNegOne = (-1 : ℂ) ^ d * ((d : ℂ) + 1) := by
  have h1 : LinearMap.trace ℂ (Sym[ℂ]^d(Fin 2 → ℂ)) 1 = (d : ℂ) + 1 := by
    rw [← map_one (symPower d)]
    exact character_symPower_one d
  rw [Representation.character, symPower_spinNegOne, map_smul, smul_eq_mul, h1]

/-! ### Complete kernel and faithfulness trichotomy for `Symᵈ(ℂ²)` -/

private lemma circleExpOne_pow_ne_one {d : ℕ} (hd : 0 < d) :
    ((Circle.exp 1 : ℂ) ^ d) ≠ 1 := by
  intro h
  have hcircle : Circle.exp 1 ^ d = 1 := Subtype.ext (by simpa using h)
  rw [← Circle.exp_natCast_mul, mul_one, Circle.exp_eq_one] at hcircle
  obtain ⟨k, hk⟩ := hcircle
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hd0 : (d : ℝ) = 0 := by simpa using hk
    exact hd.ne' (Nat.cast_eq_zero.mp hd0)
  refine (irrational_pi.intCast_mul (m := 2 * k) (by omega)).ne_nat d ?_
  push_cast
  linarith

private lemma scalar_eq_one_of_smul_basis_eq_self {d : ℕ} {c : ℂ} (i : Fin (d + 1))
    (h : c • weightBasis d i = weightBasis d i) : c = 1 := by
  have hs : (c - 1) • weightBasis d i = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right ((weightBasis d).ne_zero i))

/-- The degree-`0` symmetric power `Sym⁰(ℂ²)` has kernel equal to all of `SU(2)`. -/
@[simp]
theorem ker_symPower_zero : (symPower 0).ker = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨z, hz⟩ := exists_isConj_torusHom g
  obtain ⟨u, rfl⟩ := isConj_iff.mp hz.symm
  refine (MonoidHom.normal_ker (symPower 0)).conj_mem _ ?_ u
  rw [MonoidHom.mem_ker]
  refine (weightBasis 0).ext fun i ↦ ?_
  fin_cases i
  rw [symPower_torusHom_weightBasis]
  simp

/-- The kernel of `symPower d` is all of `SU(2)` if and only if `d = 0`. -/
theorem ker_symPower_eq_top_iff (d : ℕ) : (symPower d).ker = ⊤ ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ker_symPower_zero⟩
  by_contra hd
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  have hmem : torusHom (Circle.exp 1) ∈ (symPower d).ker := h ▸ Subgroup.mem_top _
  have hv := LinearMap.congr_fun (MonoidHom.mem_ker.mp hmem) (weightBasis d (Fin.last d))
  rw [symPower_torusHom_weightBasis, weight_last, zpow_natCast, one_apply_eq_self] at hv
  exact circleExpOne_pow_ne_one hpos (scalar_eq_one_of_smul_basis_eq_self (Fin.last d) hv)

/-- For every positive degree `d > 0`, the kernel of `symPower d` is contained in the center of
`SU(2)`. -/
theorem ker_symPower_le_center_of_pos {d : ℕ} (hd : 0 < d) :
    (symPower d).ker ≤ Subgroup.center SU2 := by
  intro g hg
  obtain ⟨z, hz⟩ := exists_isConj_torusHom g
  obtain ⟨u, hu⟩ := isConj_iff.mp hz
  have hmem : torusHom z ∈ (symPower d).ker :=
    hu ▸ (MonoidHom.normal_ker (symPower d)).conj_mem g hg u
  have hker := MonoidHom.mem_ker.mp hmem
  have hv1 := LinearMap.congr_fun hker (weightBasis d (Fin.last d))
  rw [symPower_torusHom_weightBasis, weight_last, zpow_natCast, one_apply_eq_self] at hv1
  have hzd : (z : ℂ) ^ d = 1 := scalar_eq_one_of_smul_basis_eq_self (Fin.last d) hv1
  let j : Fin (d + 1) := ⟨d - 1, by omega⟩
  have hjw : weight d j = (d : ℤ) - 2 := by
    rw [weight_def]
    change 2 * ((d - 1 : ℕ) : ℤ) - (d : ℤ) = (d : ℤ) - 2
    omega
  have hv2 := LinearMap.congr_fun hker (weightBasis d j)
  rw [symPower_torusHom_weightBasis, hjw, one_apply_eq_self] at hv2
  have hzd2 : (z : ℂ) ^ ((d : ℤ) - 2) = 1 := scalar_eq_one_of_smul_basis_eq_self j hv2
  have hz2 : (z : ℂ) ^ 2 = 1 := by
    have hexp : (d : ℤ) - ((d : ℤ) - 2) = (2 : ℕ) := by omega
    have hsub := zpow_sub₀ z.coe_ne_zero (d : ℤ) ((d : ℤ) - 2)
    rw [hexp, zpow_natCast, zpow_natCast, hzd, hzd2, div_one] at hsub
    exact hsub
  have htz : torusHom z ∈ Subgroup.center SU2 := by
    rcases sq_eq_one_iff.mp hz2 with h1 | hm1
    · have hz1 : z = 1 := Subtype.ext h1
      rw [hz1, map_one]
      exact Subgroup.one_mem _
    · have hzm1 : z = -1 := Subtype.ext hm1
      rw [hzm1, ← spinNegOne_def]
      exact spinNegOne_mem_center
  have hconj : u⁻¹ * torusHom z * u = g := by
    rw [← hu]
    group
  rw [← hconj, Subgroup.mem_center_iff.mp htz u⁻¹, inv_mul_cancel_right]
  exact htz

/-- The central spin involution `spinNegOne` lies in `(symPower d).ker` if and only if `d` is
even. -/
theorem spinNegOne_mem_ker_symPower_iff (d : ℕ) :
    spinNegOne ∈ (symPower d).ker ↔ Even d := by
  rw [MonoidHom.mem_ker, symPower_spinNegOne]
  constructor
  · intro h
    have hv := LinearMap.congr_fun h (weightBasis d 0)
    rw [LinearMap.smul_apply, one_apply_eq_self] at hv
    have hc : (-1 : ℂ) ^ d = 1 := scalar_eq_one_of_smul_basis_eq_self 0 hv
    by_contra hodd
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hc
    norm_num at hc
  · intro heven
    rw [heven.neg_one_pow, one_smul]

/-- The double-cover kernel `toSO3.ker` is contained in `(symPower d).ker` if and only if `d` is
even. -/
theorem ker_toSO3_le_ker_symPower_iff (d : ℕ) :
    toSO3.ker ≤ (symPower d).ker ↔ Even d := by
  rw [← spinNegOne_mem_ker_symPower_iff]
  refine ⟨fun h ↦ h spinNegOne_mem_ker_toSO3, fun h g hg ↦ ?_⟩
  rcases mem_ker_toSO3_iff.mp hg with rfl | rfl
  · exact Subgroup.one_mem _
  · exact h

/-- The kernel of `symPower d` is trivial if and only if `d` is odd. -/
theorem ker_symPower_eq_bot_iff (d : ℕ) :
    (symPower d).ker = ⊥ ↔ Odd d := by
  constructor
  · intro h
    rw [← Nat.not_even_iff_odd, ← spinNegOne_mem_ker_symPower_iff, h, Subgroup.mem_bot]
    exact spinNegOne_ne_one
  · intro hodd
    have hpos : 0 < d := Odd.pos hodd
    rw [eq_bot_iff]
    intro g hg
    rcases mem_ker_toSO3_iff.mp (ker_toSO3.symm ▸ ker_symPower_le_center_of_pos hpos hg) with
        rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · exfalso
      exact Nat.not_even_iff_odd.mpr hodd ((spinNegOne_mem_ker_symPower_iff d).mp hg)

/-- The symmetric-power representation `symPower d` is faithful (`Function.Injective`) on `SU(2)`
if and only if `d` is odd. -/
theorem injective_symPower_iff (d : ℕ) :
    Function.Injective (symPower d) ↔ Odd d := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_symPower_eq_bot_iff]

/-- The kernel of `toSO3` is a proper subgroup of `SU(2)`. -/
theorem ker_toSO3_ne_top : toSO3.ker ≠ ⊤ := by
  intro htop
  have hmem : weylElement ∈ toSO3.ker := htop ▸ Subgroup.mem_top _
  rcases mem_ker_toSO3_iff.mp hmem with h1 | hm1
  · exact weylElement_notMem_torus (h1 ▸ Subgroup.one_mem _)
  · exact weylElement_notMem_torus (hm1 ▸ spinNegOne_mem_torus)

/-- The kernel of `symPower d` equals `toSO3.ker` if and only if `d` is a nonzero even integer. -/
theorem ker_symPower_eq_ker_toSO3_iff (d : ℕ) :
    (symPower d).ker = toSO3.ker ↔ Even d ∧ d ≠ 0 := by
  constructor
  · intro h
    refine ⟨(ker_toSO3_le_ker_symPower_iff d).mp h.ge, ?_⟩
    rintro rfl
    exact ker_toSO3_ne_top (h.symm.trans ker_symPower_zero)
  · rintro ⟨heven, hd0⟩
    refine le_antisymm ?_ ((ker_toSO3_le_ker_symPower_iff d).mpr heven)
    rw [ker_toSO3]
    exact ker_symPower_le_center_of_pos (Nat.pos_of_ne_zero hd0)

/-- The kernel of `symPower d` equals `Subgroup.center SU2` if and only if `d` is a nonzero even
integer. -/
theorem ker_symPower_eq_center_iff (d : ℕ) :
    (symPower d).ker = Subgroup.center SU2 ↔ Even d ∧ d ≠ 0 := by
  rw [← ker_toSO3, ker_symPower_eq_ker_toSO3_iff]

/-- Transporting `symPower d` onto `symPowerModel d` preserves the group-theoretic kernel. -/
@[simp]
theorem ker_symPowerModel (d : ℕ) :
    (symPowerModel d).toMonoidHom.ker = (symPower d).ker := by
  ext g
  simp only [MonoidHom.mem_ker, ContRepresentation.toMonoidHom_apply]
  constructor
  · intro hg
    refine LinearMap.ext fun v ↦ (weightEquiv d).injective ?_
    have hx := DFunLike.congr_fun hg (weightEquiv d v)
    simpa using hx
  · intro hg
    ext x
    rw [symPowerModel_apply, hg, one_apply_eq_self, LinearEquiv.apply_symm_apply,
      one_apply_eq_self]

/-- The algebraic representation underlying `symPowerModel d` has the same kernel as
`symPower d`. -/
@[simp]
theorem ker_toRepresentation_symPowerModel (d : ℕ) :
    (symPowerModel d).toRepresentation.ker = (symPower d).ker := by
  rw [← ker_symPowerModel]
  ext g
  simp only [MonoidHom.mem_ker, ContRepresentation.toMonoidHom_apply]
  exact ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x,
    fun h ↦ LinearMap.ext fun x ↦ DFunLike.congr_fun h x⟩

/-- For every `ℓ : ℕ`, `toSO3.ker` is contained in the kernel of `symPowerModel (2 * ℓ)`. -/
theorem ker_toSO3_le_ker_symPowerModel_even (ℓ : ℕ) :
    toSO3.ker ≤ (symPowerModel (2 * ℓ)).toMonoidHom.ker := by
  rw [ker_symPowerModel, ker_toSO3_le_ker_symPower_iff]
  exact even_two_mul ℓ

/-! ### Spherical descent and classification of irreducibles of `SO(3)` -/

/-- The `(2ℓ + 1)`-dimensional continuous spherical representation `σ_ℓ` of `SO(3)` on
`EuclideanSpace ℂ (Fin (2 * ℓ + 1))`, obtained by descending `symPowerModel (2 * ℓ)` along the
topological group quotient isomorphism `quotientKerToSO3 : SU(2) ⧸ toSO3.ker ≃ₜ* SO(3)`. -/
noncomputable def so3SymPowerModel (ℓ : ℕ) :
    ContRepresentation ℂ (specialOrthogonalGroup (Fin 3) ℝ)
      (EuclideanSpace ℂ (Fin (2 * ℓ + 1))) :=
  .ofMonoidHom <|
    (QuotientGroup.lift toSO3.ker (symPowerModel (2 * ℓ)).toMonoidHom
      (ker_toSO3_le_ker_symPowerModel_even ℓ)).comp quotientKerToSO3.symm.toMonoidHom

/-- Unfolding identity for `TauCeti.SU2.so3SymPowerModel`. -/
theorem so3SymPowerModel_def (ℓ : ℕ) :
    so3SymPowerModel ℓ = .ofMonoidHom
      ((QuotientGroup.lift toSO3.ker (symPowerModel (2 * ℓ)).toMonoidHom
        (ker_toSO3_le_ker_symPowerModel_even ℓ)).comp quotientKerToSO3.symm.toMonoidHom) :=
  (rfl)

/-- Pulling `so3SymPowerModel ℓ` back along `toSO3 : SU(2) →* SO(3)` recovers
`symPowerModel (2 * ℓ)`. -/
@[simp, grind =]
theorem so3SymPowerModel_toSO3 (ℓ : ℕ) (g : SU2) :
    so3SymPowerModel ℓ (toSO3 g) = symPowerModel (2 * ℓ) g := by
  have hsymm : quotientKerToSO3.symm (toSO3 g) = (g : SU2 ⧸ toSO3.ker) := by
    rw [← quotientKerToSO3_mk, ContinuousMulEquiv.symm_apply_apply]
  change QuotientGroup.lift toSO3.ker (symPowerModel (2 * ℓ)).toMonoidHom
    (ker_toSO3_le_ker_symPowerModel_even ℓ) (quotientKerToSO3.symm (toSO3 g)) = _
  rw [hsymm, QuotientGroup.lift_mk, ContRepresentation.toMonoidHom_apply]

/-- For every `ℓ : ℕ`, the descended spherical representation `so3SymPowerModel ℓ` of `SO(3)` is
continuous. -/
theorem continuous_so3SymPowerModel (ℓ : ℕ) : Continuous (so3SymPowerModel ℓ) := by
  have hlift : Continuous (QuotientGroup.lift toSO3.ker (symPowerModel (2 * ℓ)).toMonoidHom
      (ker_toSO3_le_ker_symPowerModel_even ℓ)) :=
    (QuotientGroup.isQuotientMap_mk toSO3.ker).continuous_iff.mpr
      (continuous_symPowerModel (2 * ℓ))
  exact hlift.comp quotientKerToSO3.symm.continuous

private lemma isIrreducible_of_surjective_comp {G H V : Type*} [Monoid G] [Monoid H]
    [AddCommGroup V] [Module ℂ V] {f : G →* H} (hf : Function.Surjective f)
    {ρ : Representation ℂ H V} {π : Representation ℂ G V}
    (hcomp : ∀ g v, ρ (f g) v = π g v) :
    Representation.IsIrreducible ρ ↔ Representation.IsIrreducible π := by
  constructor
  · intro hirr
    have hnt : Nontrivial V := hirr.nontrivial
    refine ⟨fun σ ↦ ?_⟩
    let σ' : Subrepresentation ρ :=
      { toSubmodule := σ.toSubmodule
        apply_mem_toSubmodule h v hv := by
          obtain ⟨g, rfl⟩ := hf h
          change ρ (f g) v ∈ σ.toSubmodule
          rw [hcomp]
          exact σ.apply_mem_toSubmodule g hv }
    rcases hirr.eq_bot_or_eq_top σ' with hbot | htop
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        ((congrArg Subrepresentation.toSubmodule hbot).trans
          Subrepresentation.toSubmodule_bot.symm))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        ((congrArg Subrepresentation.toSubmodule htop).trans
          Subrepresentation.toSubmodule_top.symm))
  · intro hirr
    have hnt : Nontrivial V := hirr.nontrivial
    refine ⟨fun σ ↦ ?_⟩
    let σ' : Subrepresentation π :=
      { toSubmodule := σ.toSubmodule
        apply_mem_toSubmodule g v hv := by
          change π g v ∈ σ.toSubmodule
          rw [← hcomp]
          exact σ.apply_mem_toSubmodule (f g) hv }
    rcases hirr.eq_bot_or_eq_top σ' with hbot | htop
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        ((congrArg Subrepresentation.toSubmodule hbot).trans
          Subrepresentation.toSubmodule_bot.symm))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        ((congrArg Subrepresentation.toSubmodule htop).trans
          Subrepresentation.toSubmodule_top.symm))

/-- For every `ℓ : ℕ`, the spherical representation `so3SymPowerModel ℓ` of `SO(3)` is
irreducible. -/
theorem isIrreducible_so3SymPowerModel (ℓ : ℕ) :
    Representation.IsIrreducible (so3SymPowerModel ℓ).toRepresentation := by
  refine (isIrreducible_of_surjective_comp toSO3_surjective fun g v ↦ ?_).mpr
    (isIrreducible_symPowerModel (2 * ℓ))
  change so3SymPowerModel ℓ (toSO3 g) v = symPowerModel (2 * ℓ) g v
  rw [so3SymPowerModel_toSO3]

/-- Two spherical representations `so3SymPowerModel ℓ` and `so3SymPowerModel m` of `SO(3)` are
isomorphic if and only if `ℓ = m`. -/
@[simp]
theorem nonempty_equiv_so3SymPowerModel_iff (ℓ m : ℕ) :
    Nonempty ((so3SymPowerModel ℓ).toRepresentation.Equiv
      (so3SymPowerModel m).toRepresentation) ↔ ℓ = m := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Representation.Equiv.refl _⟩⟩
  have hrank := e.toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrank
  omega

/-- The character of `so3SymPowerModel ℓ` at `toSO3 g` coincides with `(symPower (2 * ℓ)).character`
at `g`. -/
@[simp, grind =]
theorem character_so3SymPowerModel_toSO3 (ℓ : ℕ) (g : SU2) :
    (so3SymPowerModel ℓ).toRepresentation.character (toSO3 g) =
      (symPower (2 * ℓ)).character g := by
  have hmodel := congrFun (congrArg DFunLike.coe (character_symPowerModel (2 * ℓ))) g
  rw [ContRepresentation.coe_character, symPowerCharacter_apply] at hmodel
  rw [Representation.character, ContRepresentation.toRepresentation, MonoidHom.comp_apply,
    ContRepresentation.toMonoidHom_apply, so3SymPowerModel_toSO3, ← hmodel]
  rfl

/-- On axial rotations `toSO3 (torusExp θ)`, the character of `so3SymPowerModel ℓ` is the symmetric
exponential sum `∑ j < 2ℓ + 1, exp (i (2j - 2ℓ) θ)`. -/
theorem character_so3SymPowerModel_toSO3_torusExp (ℓ : ℕ) (θ : ℝ) :
    (so3SymPowerModel ℓ).toRepresentation.character (toSO3 (torusExp θ)) =
      ∑ j ∈ Finset.range (2 * ℓ + 1),
        Complex.exp ((2 * (j : ℂ) - (2 * ℓ : ℕ)) * (θ * Complex.I)) := by
  rw [character_so3SymPowerModel_toSO3, character_symPower_torusExp]

/-- Symmetric integer-interval form of the axial character of `so3SymPowerModel ℓ`:
`χ_{σ_ℓ}(ϖ(t(θ))) = ∑ m ∈ [-ℓ, ℓ], exp (2 m θ i)`. -/
theorem character_so3SymPowerModel_toSO3_torusExp_Icc (ℓ : ℕ) (θ : ℝ) :
    (so3SymPowerModel ℓ).toRepresentation.character (toSO3 (torusExp θ)) =
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        Complex.exp (2 * (m : ℂ) * (θ * Complex.I)) := by
  rw [character_so3SymPowerModel_toSO3_torusExp]
  refine Finset.sum_bij (fun j _ ↦ (j : ℤ) - (ℓ : ℤ))
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_range] at hj; omega,
      by simp only [Finset.mem_range] at hj; omega⟩)
    (fun j₁ _ j₂ _ h ↦ by omega)
    (fun m hm ↦ ⟨(m + (ℓ : ℤ)).toNat,
      Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
      by rw [Finset.mem_Icc] at hm; omega⟩)
    fun j _ ↦ ?_
  congr 1
  push_cast
  ring

/-- At `ℓ = 0`, `so3SymPowerModel 0` is trivial on all of `SO(3)`. -/
@[simp]
theorem ker_so3SymPowerModel_zero :
    (so3SymPowerModel 0).toRepresentation.ker = ⊤ := by
  rw [eq_top_iff]
  intro R _
  obtain ⟨g, rfl⟩ := toSO3_surjective R
  have hg : g ∈ (symPowerModel 0).toRepresentation.ker := by
    rw [ker_toRepresentation_symPowerModel, ker_symPower_zero]
    exact Subgroup.mem_top g
  rw [MonoidHom.mem_ker] at hg ⊢
  refine LinearMap.ext fun x ↦ ?_
  have hx := LinearMap.congr_fun hg x
  rw [one_apply_eq_self] at hx ⊢
  change so3SymPowerModel 0 (toSO3 g) x = x
  rw [so3SymPowerModel_toSO3]
  exact hx

/-- For every `ℓ > 0`, the spherical representation `so3SymPowerModel ℓ` is faithful on `SO(3)`
(`ker = ⊥`). -/
theorem ker_so3SymPowerModel_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (so3SymPowerModel ℓ).toRepresentation.ker = ⊥ := by
  rw [eq_bot_iff]
  intro R hR
  obtain ⟨g, rfl⟩ := toSO3_surjective R
  have hg : g ∈ (symPowerModel (2 * ℓ)).toRepresentation.ker := by
    rw [MonoidHom.mem_ker] at hR ⊢
    refine LinearMap.ext fun x ↦ ?_
    have hx := LinearMap.congr_fun hR x
    rw [one_apply_eq_self] at hx ⊢
    change symPowerModel (2 * ℓ) g x = x
    rwa [← so3SymPowerModel_toSO3]
  rw [ker_toRepresentation_symPowerModel,
    (ker_symPower_eq_ker_toSO3_iff (2 * ℓ)).mpr ⟨even_two_mul ℓ, by omega⟩,
    MonoidHom.mem_ker] at hg
  exact Subgroup.mem_bot.mpr hg

/-- The spherical representation `so3SymPowerModel ℓ` is injective on `SO(3)` if and only if
`0 < ℓ`. -/
theorem injective_so3SymPowerModel_iff (ℓ : ℕ) :
    Function.Injective (so3SymPowerModel ℓ) ↔ 0 < ℓ := by
  constructor
  · intro hinj
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    obtain ⟨g, hg⟩ : ∃ g : SU2, toSO3 g ≠ 1 := by
      by_contra hall
      push Not at hall
      exact ker_toSO3_ne_top (eq_top_iff.mpr fun g _ ↦ MonoidHom.mem_ker.mpr (hall g))
    have hker0 : toSO3 g ∈ (so3SymPowerModel 0).toRepresentation.ker :=
      ker_so3SymPowerModel_zero ▸ Subgroup.mem_top _
    have heq : so3SymPowerModel 0 (toSO3 g) = so3SymPowerModel 0 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx := LinearMap.congr_fun (MonoidHom.mem_ker.mp hker0) x
      rw [map_one]
      exact hx
    exact hg (hinj heq)
  · intro hℓ R₁ R₂ hR
    have hker : R₁ * R₂⁻¹ ∈ (so3SymPowerModel ℓ).toRepresentation.ker := by
      rw [MonoidHom.mem_ker]
      refine LinearMap.ext fun x ↦ ?_
      rw [one_apply_eq_self]
      change so3SymPowerModel ℓ (R₁ * R₂⁻¹) x = x
      rw [map_mul, hR]
      change so3SymPowerModel ℓ R₂ (so3SymPowerModel ℓ R₂⁻¹ x) = x
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [ker_so3SymPowerModel_of_pos hℓ, Subgroup.mem_bot, mul_inv_eq_one] at hker
    exact hker

/-! ### Haar measure preservation and Frobenius–Schur indicator on `SO(3)` -/

private lemma integral_character_symPower_even_sq (ℓ : ℕ) :
    ∫ g : SU2, (symPower (2 * ℓ)).character (g * g) ∂haarProb SU2 = 1 := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hstep_torus (z : Circle) :
        (symPower (2 * (ℓ + 1))).character (torusHom z * torusHom z) -
            (symPower (2 * ℓ)).character (torusHom z * torusHom z) =
          (symPower (4 * ℓ + 4)).character (torusHom z) -
            (symPower (4 * ℓ + 2)).character (torusHom z) := by
      rw [← map_mul, character_symPower_torusHom_zpow, character_symPower_torusHom_zpow,
        character_symPower_torusHom_zpow, character_symPower_torusHom_zpow]
      have hlhs :
          (∑ i ∈ Finset.range (2 * (ℓ + 1) + 1),
              ((z * z : Circle) : ℂ) ^ (2 * (i : ℤ) - ↑(2 * (ℓ + 1)))) -
            (∑ j ∈ Finset.range (2 * ℓ + 1),
              ((z * z : Circle) : ℂ) ^ (2 * (j : ℤ) - ↑(2 * ℓ))) =
          (z : ℂ) ^ (-(4 * (ℓ : ℤ) + 4)) + (z : ℂ) ^ (4 * (ℓ : ℤ) + 4) := by
        rw [show 2 * (ℓ + 1) + 1 = (2 * ℓ + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ' _ (2 * ℓ + 1)]
        have hmid :
            ∑ j ∈ Finset.range (2 * ℓ + 1),
              ((z * z : Circle) : ℂ) ^ (2 * ((j + 1 : ℕ) : ℤ) - ↑(2 * (ℓ + 1))) =
            ∑ j ∈ Finset.range (2 * ℓ + 1),
              ((z * z : Circle) : ℂ) ^ (2 * (j : ℤ) - ↑(2 * ℓ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          push_cast
          ring
        rw [hmid, Circle.coe_mul]
        have he1 : ((z : ℂ) * (z : ℂ)) ^ (2 * ((0 : ℕ) : ℤ) - ↑(2 * (ℓ + 1))) =
            (z : ℂ) ^ (-(4 * (ℓ : ℤ) + 4)) := by
          rw [← sq, ← _root_.zpow_natCast, ← _root_.zpow_mul]
          congr 1
          push_cast
          ring
        have he2 : ((z : ℂ) * (z : ℂ)) ^ (2 * ((2 * ℓ + 1 + 1 : ℕ) : ℤ) - ↑(2 * (ℓ + 1))) =
            (z : ℂ) ^ (4 * (ℓ : ℤ) + 4) := by
          rw [← sq, ← _root_.zpow_natCast, ← _root_.zpow_mul]
          congr 1
          push_cast
          ring
        rw [he1, he2]
        ring
      have hrhs :
          (∑ i ∈ Finset.range (4 * ℓ + 4 + 1), (z : ℂ) ^ (2 * (i : ℤ) - ↑(4 * ℓ + 4))) -
            (∑ j ∈ Finset.range (4 * ℓ + 2 + 1), (z : ℂ) ^ (2 * (j : ℤ) - ↑(4 * ℓ + 2))) =
          (z : ℂ) ^ (-(4 * (ℓ : ℤ) + 4)) + (z : ℂ) ^ (4 * (ℓ : ℤ) + 4) := by
        rw [show 4 * ℓ + 4 + 1 = (4 * ℓ + 2 + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ' _ (4 * ℓ + 2 + 1)]
        have hmid :
            ∑ j ∈ Finset.range (4 * ℓ + 2 + 1),
              (z : ℂ) ^ (2 * ((j + 1 : ℕ) : ℤ) - ↑(4 * ℓ + 4)) =
            ∑ j ∈ Finset.range (4 * ℓ + 2 + 1),
              (z : ℂ) ^ (2 * (j : ℤ) - ↑(4 * ℓ + 2)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          push_cast
          ring
        rw [hmid]
        have he1 : (z : ℂ) ^ (2 * ((0 : ℕ) : ℤ) - ↑(4 * ℓ + 4)) =
            (z : ℂ) ^ (-(4 * (ℓ : ℤ) + 4)) :=
          congrArg ((z : ℂ) ^ ·) (by omega)
        have he2 : (z : ℂ) ^ (2 * ((4 * ℓ + 2 + 1 + 1 : ℕ) : ℤ) - ↑(4 * ℓ + 4)) =
            (z : ℂ) ^ (4 * (ℓ : ℤ) + 4) :=
          congrArg ((z : ℂ) ^ ·) (by omega)
        rw [he1, he2]
        ring
      rw [hlhs, hrhs]
    have hstep_all :
        (fun g : SU2 ↦ (symPower (2 * (ℓ + 1))).character (g * g)) =
        fun g : SU2 ↦ (symPower (2 * ℓ)).character (g * g) +
          ((symPower (4 * ℓ + 4)).character g - (symPower (4 * ℓ + 2)).character g) := by
      refine eq_of_conjInvariant_of_eqOn_torus (fun u g ↦ ?_) (fun u g ↦ ?_) fun x hx ↦ ?_
      · have hsq : u * g * u⁻¹ * (u * g * u⁻¹) = u * (g * g) * u⁻¹ := by group
        rw [hsq, Representation.char_conj]
      · have hsq : u * g * u⁻¹ * (u * g * u⁻¹) = u * (g * g) * u⁻¹ := by group
        rw [hsq, Representation.char_conj, Representation.char_conj, Representation.char_conj]
      · obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hx
        linear_combination hstep_torus z
    have hint_sq (m : ℕ) :
        Integrable (fun g : SU2 ↦ (symPower m).character (g * g)) (haarProb SU2) :=
      integrable_continuousMap SU2
        ⟨_, (continuous_character_symPower m).comp (continuous_id.mul continuous_id)⟩
    have hint_ch (m : ℕ) :
        Integrable (fun g : SU2 ↦ (symPower m).character g) (haarProb SU2) :=
      integrable_continuousMap SU2 ⟨_, continuous_character_symPower m⟩
    have hint_eq :
        ∫ g : SU2, (symPower (2 * (ℓ + 1))).character (g * g) ∂haarProb SU2 =
        ∫ g : SU2, ((symPower (2 * ℓ)).character (g * g) +
          ((symPower (4 * ℓ + 4)).character g - (symPower (4 * ℓ + 2)).character g))
          ∂haarProb SU2 :=
      integral_congr_ae (Filter.Eventually.of_forall (congrFun hstep_all))
    rw [hint_eq,
      integral_add (hint_sq (2 * ℓ))
        (by exact (hint_ch (4 * ℓ + 4)).sub (hint_ch (4 * ℓ + 2))),
      integral_sub (hint_ch (4 * ℓ + 4)) (hint_ch (4 * ℓ + 2)),
      ih, integral_character_symPower, integral_character_symPower]
    simp

/-- When `SO(3)` is equipped with any Borel measurable structure, the Pauli double cover
`toSO3 : SU(2) →* SO(3)` preserves normalized Haar probability measure. -/
theorem measurePreserving_toSO3
    {instMeasurableSpace : MeasurableSpace (specialOrthogonalGroup (Fin 3) ℝ)}
    [BorelSpace (specialOrthogonalGroup (Fin 3) ℝ)] :
    MeasurePreserving toSO3 (haarProb SU2) (haarProb (specialOrthogonalGroup (Fin 3) ℝ)) :=
  MonoidHom.measurePreserving continuous_toSO3 toSO3_surjective (by simp)

/-- Concrete instantiation of `TauCeti.SU2.measurePreserving_toSO3` on the canonical Borel
`σ`-algebra `borel (specialOrthogonalGroup (Fin 3) ℝ)`. -/
theorem measurePreserving_toSO3_borel :
    let _ : MeasurableSpace (specialOrthogonalGroup (Fin 3) ℝ) := borel _
    let _ : BorelSpace (specialOrthogonalGroup (Fin 3) ℝ) := ⟨rfl⟩
    MeasurePreserving toSO3 (haarProb SU2) (haarProb (specialOrthogonalGroup (Fin 3) ℝ)) := by
  let _ : MeasurableSpace (specialOrthogonalGroup (Fin 3) ℝ) := borel _
  let _ : BorelSpace (specialOrthogonalGroup (Fin 3) ℝ) := ⟨rfl⟩
  exact measurePreserving_toSO3

/-- Every descended spherical representation `so3SymPowerModel ℓ` of `SO(3)` has Frobenius–Schur
indicator `1` (real/orthogonal type). -/
@[simp]
theorem frobeniusSchurIndicator_so3SymPowerModel
    {instMeasurableSpace : MeasurableSpace (specialOrthogonalGroup (Fin 3) ℝ)}
    [BorelSpace (specialOrthogonalGroup (Fin 3) ℝ)] (ℓ : ℕ) :
    ContRepresentation.frobeniusSchurIndicator (so3SymPowerModel ℓ)
      (continuous_so3SymPowerModel ℓ) = 1 := by
  have hmp := measurePreserving_toSO3
  rw [ContRepresentation.frobeniusSchurIndicator_def, ← hmp.map_eq]
  have haesm : AEStronglyMeasurable
      (fun R : specialOrthogonalGroup (Fin 3) ℝ ↦
        ContRepresentation.character (so3SymPowerModel ℓ)
          (continuous_so3SymPowerModel ℓ) (R * R))
      (Measure.map toSO3 (haarProb SU2)) := by
    rw [hmp.map_eq]
    exact (ContRepresentation.continuous_character_mul_self (so3SymPowerModel ℓ)
      (continuous_so3SymPowerModel ℓ)).aestronglyMeasurable
  rw [integral_map continuous_toSO3.aemeasurable haesm]
  have hcongr :
      (fun g : SU2 ↦ ContRepresentation.character (so3SymPowerModel ℓ)
        (continuous_so3SymPowerModel ℓ) (toSO3 g * toSO3 g)) =
      fun g : SU2 ↦ (symPower (2 * ℓ)).character (g * g) := by
    funext g
    rw [← map_mul, ContRepresentation.coe_character, character_so3SymPowerModel_toSO3]
  rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hcongr))]
  exact integral_character_symPower_even_sq ℓ

/-- Concrete instantiation of `TauCeti.SU2.frobeniusSchurIndicator_so3SymPowerModel` on the
canonical Borel `σ`-algebra `borel (specialOrthogonalGroup (Fin 3) ℝ)`. -/
theorem frobeniusSchurIndicator_so3SymPowerModel_borel (ℓ : ℕ) :
    let _ : MeasurableSpace (specialOrthogonalGroup (Fin 3) ℝ) := borel _
    let _ : BorelSpace (specialOrthogonalGroup (Fin 3) ℝ) := ⟨rfl⟩
    ContRepresentation.frobeniusSchurIndicator (so3SymPowerModel ℓ)
      (continuous_so3SymPowerModel ℓ) = 1 := by
  let _ : MeasurableSpace (specialOrthogonalGroup (Fin 3) ℝ) := borel _
  let _ : BorelSpace (specialOrthogonalGroup (Fin 3) ℝ) := ⟨rfl⟩
  exact frobeniusSchurIndicator_so3SymPowerModel ℓ

/-! ### Exhaustion, uniqueness, and odd-dimension law for irreducibles of `SO(3)` -/

/-- Every finite-dimensional continuous irreducible `ℂ`-linear representation of `SO(3)` on a
normed `ℂ`-vector space is isomorphic to `so3SymPowerModel ℓ` for some `ℓ : ℕ`. -/
theorem exists_nonempty_equiv_so3SymPowerModel
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (τ : ContRepresentation ℂ (specialOrthogonalGroup (Fin 3) ℝ) W)
    (hτ : Continuous τ) (hirr : Representation.IsIrreducible τ.toRepresentation) :
    ∃ ℓ : ℕ, Nonempty ((so3SymPowerModel ℓ).toRepresentation.Equiv τ.toRepresentation) := by
  let π : ContRepresentation ℂ SU2 W := τ.restrict toSO3
  have hπ : Continuous π := hτ.comp continuous_toSO3
  have hirr_π : Representation.IsIrreducible π.toRepresentation :=
    (isIrreducible_of_surjective_comp toSO3_surjective fun _ _ ↦ rfl).mp hirr
  obtain ⟨d, ⟨φ₀⟩⟩ := exists_nonempty_equiv_symPower π hπ hirr_π
  let φ : (symPowerModel d).toRepresentation.Equiv π.toRepresentation :=
    (symPowerModelEquiv d).symm.trans φ₀
  have hd_even : Even d := by
    rw [← spinNegOne_mem_ker_symPower_iff, MonoidHom.mem_ker]
    refine LinearMap.ext fun x ↦ φ₀.toLinearEquiv.injective ?_
    rw [one_apply_eq_self]
    have hx := LinearMap.congr_fun (φ₀.isIntertwining' spinNegOne) x
    change φ₀ (symPower d spinNegOne x) = τ (toSO3 spinNegOne) (φ₀ x) at hx
    rw [toSO3_spinNegOne, map_one, one_apply_eq_self] at hx
    exact hx
  obtain ⟨ℓ, rfl⟩ := even_iff_two_dvd.mp hd_even
  refine ⟨ℓ, ⟨Representation.Equiv.mk φ.toLinearEquiv fun R ↦ ?_⟩⟩
  obtain ⟨g, rfl⟩ := toSO3_surjective R
  refine LinearMap.ext fun x ↦ ?_
  have hx := LinearMap.congr_fun (φ.isIntertwining' g) x
  change φ (symPowerModel (2 * ℓ) g x) = τ (toSO3 g) (φ x) at hx
  change φ (so3SymPowerModel ℓ (toSO3 g) x) = τ (toSO3 g) (φ x)
  rw [so3SymPowerModel_toSO3]
  exact hx

/-- Every finite-dimensional continuous irreducible `ℂ`-linear representation of `SO(3)` on a
normed `ℂ`-vector space is isomorphic to `so3SymPowerModel ℓ` for a unique `ℓ : ℕ`. -/
theorem existsUnique_nonempty_equiv_so3SymPowerModel
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (τ : ContRepresentation ℂ (specialOrthogonalGroup (Fin 3) ℝ) W)
    (hτ : Continuous τ) (hirr : Representation.IsIrreducible τ.toRepresentation) :
    ∃! ℓ : ℕ, Nonempty ((so3SymPowerModel ℓ).toRepresentation.Equiv τ.toRepresentation) := by
  obtain ⟨ℓ, hℓ⟩ := exists_nonempty_equiv_so3SymPowerModel τ hτ hirr
  exact ⟨ℓ, hℓ, fun m hm ↦
    (nonempty_equiv_so3SymPowerModel_iff m ℓ).mp ⟨hm.some.trans hℓ.some.symm⟩⟩

/-- Every finite-dimensional continuous irreducible `ℂ`-linear representation of `SO(3)` on a
normed `ℂ`-vector space has odd dimension over `ℂ`. -/
theorem odd_finrank_of_isIrreducible_so3
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (τ : ContRepresentation ℂ (specialOrthogonalGroup (Fin 3) ℝ) W)
    (hτ : Continuous τ) (hirr : Representation.IsIrreducible τ.toRepresentation) :
    Odd (Module.finrank ℂ W) := by
  obtain ⟨ℓ, ⟨e⟩⟩ := exists_nonempty_equiv_so3SymPowerModel τ hτ hirr
  rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  exact ⟨ℓ, rfl⟩

end TauCeti.SU2
