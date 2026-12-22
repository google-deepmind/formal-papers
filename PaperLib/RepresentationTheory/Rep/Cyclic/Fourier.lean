module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Pi.Basic

/-!
# Root-of-Unity Characters, Discrete Fourier Isomorphism, and Eigenspace Splitting

For a positive integer `m ≥ 1` and a multiplicative `m`-th root of unity `ζ : Rˣ` (`ζ ^ m = 1`),
this file develops the Discrete Fourier Transform and eigenspace diagonalization theory for the
finite cyclic group `Cₘ = Multiplicative (ZMod m)` over general commutative semirings, commutative
rings, integral domains, and fields:

1. **Root-of-unity characters and dual group structure**: `PaperLib.ZMod.cyclicUnitChar`,
   `PaperLib.ZMod.cyclicUnitCharHom`, compatibility with `TauCeti.cyclicTwoSign` at `m = 2`,
   `ζ = -1`, the dual isomorphism `PaperLib.ZMod.cyclicUnitCharEquiv` for primitive roots in
   domains, and character-sum vanishing in domains and in rings with unit differences
   `1 - ζ ^ a.val`.
2. **Discrete Fourier Transform and regular splitting**: dual character orthogonality,
   `PaperLib.MonoidAlgebra.cyclicFourierToPi`, the explicit `R`-algebra isomorphism
   `PaperLib.MonoidAlgebra.cyclicFourierEquivPi : R[Cₘ] ≃ₐ[R] (ZMod m → R)` when `m` is invertible,
   and `PaperLib.Representation.cyclicRegularEquivPi` into character lines.
3. **Fourier projectors, eigenspace diagonalization, and irreducible classification**:
   equivariant orthogonal idempotent projectors `PaperLib.Representation.cyclicFourierProj`,
   generator eigenspaces `PaperLib.Representation.cyclicEigenspaceSubrep`,
   `PaperLib.Representation.cyclicEigenspaceEquivPi`,
   `PaperLib.IsPrimitiveRoot.isUnit_natCast_of_field`, and irreducible classification over fields
   without finite-dimensionality or algebraic closure.

## Main declarations

* `PaperLib.ZMod.cyclicUnitChar`: the `j`-th root-of-unity character
  `Multiplicative (ZMod m) →* Rˣ`.
* `PaperLib.ZMod.cyclicUnitCharHom`: the group homomorphism `Cₘ →* (Cₘ →* Rˣ)` sending `j` to
  `χ_{ζ,j}`.
* `PaperLib.ZMod.cyclicUnitCharEquiv`: the dual group isomorphism `Cₘ ≃* (Cₘ →* Rˣ)` for a
  primitive `m`-th root of unity in an integral domain.
* `PaperLib.ZMod.sum_cyclicUnitChar_eq_zero_of_isPrimitiveRoot`: vanishing of nontrivial character
  sums for a primitive root in an integral domain.
* `PaperLib.ZMod.sum_cyclicUnitChar_eq_zero_of_forall_isUnit_one_sub`: vanishing of nontrivial
  character sums over an arbitrary commutative ring when `1 - ζ ^ a.val` is a unit for all `a ≠ 0`.
* `PaperLib.MonoidAlgebra.cyclicFourierToPi`: the Discrete Fourier Transform
  `R[Cₘ] →ₐ[R] (ZMod m → R)`.
* `PaperLib.MonoidAlgebra.cyclicFourierEquivPi`: the Discrete Fourier `R`-algebra isomorphism when
  `m` is invertible and nontrivial character sums vanish.
* `PaperLib.MonoidAlgebra.cyclicFourierEquivPiOfPrimitiveRoot`: specialization of
  `cyclicFourierEquivPi` to a primitive root in an integral domain.
* `PaperLib.Representation.cyclicRegularEquivPi`: splitting of the regular representation of `Cₘ`
  into the product of the character lines
  `Representation.ofLinearCharacter (PaperLib.ZMod.cyclicUnitChar hζ j)`.
* `PaperLib.Representation.cyclicFourierProj`: the `j`-th equivariant Fourier projector on any
  representation of `Cₘ`.
* `PaperLib.Representation.cyclicEigenspaceSubrep`: the `ζ ^ j.val`-eigenspace of the generator as
  a subrepresentation.
* `PaperLib.Representation.cyclicEigenspaceEquivPi`: diagonalization equivalence of any
  `Cₘ`-representation onto the product of its generator eigenspace subrepresentations.
* `PaperLib.IsPrimitiveRoot.isUnit_natCast_of_field`: `IsUnit (m : K)` in any field `K` with a
  primitive `m`-th root of unity.
* `PaperLib.Representation.IsIrreducible.existsUnique_nonempty_equiv_cyclicUnitChar`: every
  irreducible `K`-linear representation of `Cₘ` over a field with a primitive `m`-th root of unity
  is equivalent to `Representation.ofLinearCharacter (PaperLib.ZMod.cyclicUnitChar _ j)` for a
  unique `j : ZMod m`.

## References

* Chatchawan Panraksa, Pornrat Ruengrot, *Integrality of Averages of Roots of Unity and Perfect
  Isometries*, arXiv:2605.31161 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace ZMod

private lemma ofAdd_one_pow {m : ℕ} (d : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod m)) ^ d = Multiplicative.ofAdd (d : ZMod m) := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, ih, ← ofAdd_add, Nat.cast_succ]

private lemma ofAdd_eq_ofAdd_one_pow_val {m : ℕ} [NeZero m] (a : ZMod m) :
    Multiplicative.ofAdd a = (Multiplicative.ofAdd (1 : ZMod m)) ^ a.val := by
  rw [ofAdd_one_pow, ZMod.natCast_zmod_val]

section CommSemiring

variable {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m] {ζ : Rˣ}

/-- For an `m`-th root of unity `ζ : Rˣ` (`ζ ^ m = 1`) and `j : ZMod m`,
`PaperLib.ZMod.cyclicUnitChar hζ j` is the multiplicative character `Multiplicative (ZMod m) →* Rˣ`
sending `g` to `ζ ^ (j.val * g.toAdd.val)`. -/
def cyclicUnitChar (hζ : ζ ^ m = 1) (j : ZMod m) : Multiplicative (ZMod m) →* Rˣ where
  toFun g := ζ ^ (j.val * g.toAdd.val)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hj : (ζ ^ j.val) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
    rw [toAdd_mul, ZMod.val_add, pow_mul, ← pow_eq_pow_mod _ hj, pow_add, ← pow_mul, ← pow_mul]

/-- Definitional expansion of `PaperLib.ZMod.cyclicUnitChar hζ j` on an element `g` of
`Multiplicative (ZMod m)`. -/
theorem cyclicUnitChar_def (hζ : ζ ^ m = 1) (j : ZMod m) (g : Multiplicative (ZMod m)) :
    cyclicUnitChar hζ j g = ζ ^ (j.val * g.toAdd.val) := (rfl)

/-- Evaluating `PaperLib.ZMod.cyclicUnitChar hζ j` at `Multiplicative.ofAdd a` yields
`ζ ^ (j.val * a.val)`. -/
@[simp, grind =]
theorem cyclicUnitChar_ofAdd_apply (hζ : ζ ^ m = 1) (j a : ZMod m) :
    cyclicUnitChar hζ j (Multiplicative.ofAdd a) = ζ ^ (j.val * a.val) := (rfl)

/-- Evaluating `PaperLib.ZMod.cyclicUnitChar hζ j` at the generator `Multiplicative.ofAdd 1` gives
`ζ ^ j.val` (including at `m = 1`, where `j = 0` and `j.val = 0`). -/
theorem cyclicUnitChar_ofAdd_one (hζ : ζ ^ m = 1) (j : ZMod m) :
    cyclicUnitChar hζ j (Multiplicative.ofAdd 1) = ζ ^ j.val := by
  obtain rfl | hm := eq_or_ne m 1
  · simp [Subsingleton.elim j 0]
  · rw [cyclicUnitChar_ofAdd_apply, ZMod.val_one'' hm, mul_one]

/-- Symmetry of the root-of-unity pairing: `χ_{ζ,j}(γ_a) = χ_{ζ,a}(γ_j)`. -/
theorem cyclicUnitChar_symm (hζ : ζ ^ m = 1) (j a : ZMod m) :
    cyclicUnitChar hζ j (Multiplicative.ofAdd a) =
      cyclicUnitChar hζ a (Multiplicative.ofAdd j) := by
  rw [cyclicUnitChar_ofAdd_apply, cyclicUnitChar_ofAdd_apply, mul_comm]

/-- The `0`-th root-of-unity character is the trivial character `1`. -/
@[simp]
theorem cyclicUnitChar_zero_left (hζ : ζ ^ m = 1) :
    cyclicUnitChar hζ (0 : ZMod m) = 1 :=
  MonoidHom.ext fun g ↦ by simp [cyclicUnitChar_def]

/-- Addition in the character index corresponds to pointwise multiplication of characters. -/
theorem cyclicUnitChar_add_left (hζ : ζ ^ m = 1) (j k : ZMod m) :
    cyclicUnitChar hζ (j + k) = cyclicUnitChar hζ j * cyclicUnitChar hζ k := by
  refine MonoidHom.ext fun g ↦ ?_
  change cyclicUnitChar hζ (j + k) (Multiplicative.ofAdd (Multiplicative.toAdd g)) =
    cyclicUnitChar hζ j (Multiplicative.ofAdd (Multiplicative.toAdd g)) *
      cyclicUnitChar hζ k (Multiplicative.ofAdd (Multiplicative.toAdd g))
  rw [cyclicUnitChar_symm, ofAdd_add, map_mul,
    cyclicUnitChar_symm hζ (Multiplicative.toAdd g) j,
    cyclicUnitChar_symm hζ (Multiplicative.toAdd g) k]

/-- The group homomorphism `Multiplicative (ZMod m) →* (Multiplicative (ZMod m) →* Rˣ)` sending
`Multiplicative.ofAdd j` to `PaperLib.ZMod.cyclicUnitChar hζ j`. -/
def cyclicUnitCharHom (hζ : ζ ^ m = 1) :
    Multiplicative (ZMod m) →* Multiplicative (ZMod m) →* Rˣ where
  toFun g := cyclicUnitChar hζ g.toAdd
  map_one' := by simp
  map_mul' g₁ g₂ := by rw [toAdd_mul, cyclicUnitChar_add_left]

/-- Definitional expansion of `PaperLib.ZMod.cyclicUnitCharHom hζ` at
`g : Multiplicative (ZMod m)`. -/
theorem cyclicUnitCharHom_def (hζ : ζ ^ m = 1) (g : Multiplicative (ZMod m)) :
    cyclicUnitCharHom hζ g = cyclicUnitChar hζ g.toAdd := (rfl)

/-- `PaperLib.ZMod.cyclicUnitCharHom hζ` sends `Multiplicative.ofAdd j` to
`PaperLib.ZMod.cyclicUnitChar hζ j`. -/
@[simp, grind =]
theorem cyclicUnitCharHom_ofAdd_apply (hζ : ζ ^ m = 1) (j : ZMod m) :
    cyclicUnitCharHom hζ (Multiplicative.ofAdd j) = cyclicUnitChar hζ j := (rfl)

/-- Negating the character index inverts the root-of-unity character. -/
theorem cyclicUnitChar_neg_left (hζ : ζ ^ m = 1) (j : ZMod m) :
    cyclicUnitChar hζ (-j) = (cyclicUnitChar hζ j)⁻¹ := by
  simpa only [← ofAdd_neg, cyclicUnitCharHom_ofAdd_apply] using
    map_inv (cyclicUnitCharHom hζ) (Multiplicative.ofAdd j)

end CommSemiring

section CommRingSignBridge

variable {R : Type*} [CommRing R]

/-- At `m = 2` and `ζ = -1`, the `0`-th character is the trivial character. -/
theorem cyclicUnitChar_neg_one_zero :
    cyclicUnitChar (neg_one_sq (R := Rˣ)) (0 : ZMod 2) = 1 :=
  cyclicUnitChar_zero_left _

/-- At `m = 2` and `ζ = -1`, the `1`-st character coincides with `TauCeti.cyclicTwoSign Rˣ`. -/
theorem cyclicUnitChar_neg_one_one :
    cyclicUnitChar (neg_one_sq (R := Rˣ)) (1 : ZMod 2) = TauCeti.cyclicTwoSign Rˣ := by
  refine MonoidHom.ext fun g ↦ ?_
  rw [TauCeti.cyclicTwoSign_apply, cyclicUnitChar_def]
  rw [show (1 : ZMod 2).val = 1 from rfl, one_mul]

end CommRingSignBridge

section CommRingOrthogonality

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ζ : Rˣ}

private lemma one_sub_pow_mul_sum_cyclicUnitChar (hζ : ζ ^ m = 1) (a : ZMod m) :
    (1 - ((ζ ^ a.val : Rˣ) : R)) *
        ∑ j : ZMod m, (cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0 := by
  let x : R := ((ζ ^ a.val : Rˣ) : R)
  have hterm (j : ZMod m) :
      (cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = x ^ j.val := by
    simp only [x, cyclicUnitChar_ofAdd_apply, Units.val_pow_eq_pow_val, mul_comm j.val a.val,
      pow_mul]
  have hsum : ∑ j : ZMod m, (cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) =
      ∑ i ∈ Finset.range m, x ^ i := by
    simp_rw [hterm]
    refine Finset.sum_bij (fun j _ ↦ j.val)
      (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
      (fun _ _ _ _ h ↦ ZMod.val_injective m h)
      (fun i hi ↦ ⟨i, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
      (fun _ _ ↦ rfl)
  have hxm : x ^ m = 1 := by
    dsimp only [x]
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm a.val m, pow_mul, hζ, one_pow,
      Units.val_one]
  rw [hsum]
  change (1 - x) * ∑ i ∈ Finset.range m, x ^ i = 0
  rw [mul_neg_geom_sum, hxm, sub_self]

/-- Over an arbitrary commutative ring `R`, if `1 - ζ ^ a.val` is a unit in `R` for every nonzero
`a : ZMod m`, then the character sum `∑ j : ZMod m, χ_{ζ,j}(γ_a)` vanishes for every `a ≠ 0`. -/
theorem sum_cyclicUnitChar_eq_zero_of_forall_isUnit_one_sub (hζ : ζ ^ m = 1)
    (hu : ∀ a : ZMod m, a ≠ 0 → IsUnit (1 - ((ζ ^ a.val : Rˣ) : R)))
    {a : ZMod m} (ha : a ≠ 0) :
    ∑ j : ZMod m, (cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0 := by
  obtain ⟨u, hu'⟩ := hu a ha
  have hmul := one_sub_pow_mul_sum_cyclicUnitChar hζ a
  rw [← hu'] at hmul
  rw [← one_mul (∑ j : ZMod m, (cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R)),
    ← Units.inv_mul u, mul_assoc, hmul, mul_zero]

/-- Dual character orthogonality in the character index `j : ZMod m`: under vanishing of nontrivial
character sums, `∑ j, χ_{ζ,j}(γ_a) * χ_{ζ,j}(γ_b)⁻¹` equals `m` when `a = b` and `0` otherwise. -/
theorem sum_cyclicUnitChar_mul_inv_eq_ite (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (a b : ZMod m) :
    ∑ j : ZMod m,
        (cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) *
          (((cyclicUnitChar hζ j (Multiplicative.ofAdd b))⁻¹ : Rˣ) : R) =
      if a = b then (m : R) else 0 := by
  have hterm (j : ZMod m) :
      (cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) *
          (((cyclicUnitChar hζ j (Multiplicative.ofAdd b))⁻¹ : Rˣ) : R) =
        (cyclicUnitChar hζ j (Multiplicative.ofAdd (a - b)) : R) := by
    rw [← Units.val_mul, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
  simp_rw [hterm]
  split_ifs with hab
  · subst hab; simp [ZMod.card]
  · exact horth (a - b) (sub_ne_zero.mpr hab)

/-- Dual character orthogonality in the group element `a : ZMod m`: under vanishing of nontrivial
character sums, `∑ a, χ_{ζ,j}(γ_a)⁻¹ * χ_{ζ,k}(γ_a)` equals `m` when `j = k` and `0` otherwise. -/
theorem sum_inv_cyclicUnitChar_mul_eq_ite (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (j k : ZMod m) :
    ∑ a : ZMod m,
        (((cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) *
          (cyclicUnitChar hζ k (Multiplicative.ofAdd a) : R) =
      if j = k then (m : R) else 0 := by
  have hswap (a : ZMod m) :
      (((cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) *
          (cyclicUnitChar hζ k (Multiplicative.ofAdd a) : R) =
        (cyclicUnitChar hζ a (Multiplicative.ofAdd k) : R) *
          (((cyclicUnitChar hζ a (Multiplicative.ofAdd j))⁻¹ : Rˣ) : R) := by
    rw [mul_comm, cyclicUnitChar_symm hζ k a, cyclicUnitChar_symm hζ j a]
  simp_rw [hswap]
  rw [sum_cyclicUnitChar_mul_inv_eq_ite hζ horth k j]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

end CommRingOrthogonality

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} [NeZero m] {ζ : Rˣ}

/-- Over an integral domain `R`, a primitive `m`-th root of unity `ζ : Rˣ` induces a canonical
group isomorphism `Multiplicative (ZMod m) ≃* (Multiplicative (ZMod m) →* Rˣ)` extending
`PaperLib.ZMod.cyclicUnitCharHom`. -/
noncomputable def cyclicUnitCharEquiv (hprim : IsPrimitiveRoot (ζ : R) m) :
    Multiplicative (ZMod m) ≃* (Multiplicative (ZMod m) →* Rˣ) :=
  MulEquiv.ofBijective (cyclicUnitCharHom (Units.ext hprim.pow_eq_one))
    ⟨by
      intro g₁ g₂ h
      have hd : cyclicUnitCharHom (Units.ext hprim.pow_eq_one) (g₁ * g₂⁻¹) = 1 := by
        rw [map_mul, map_inv, h, mul_inv_cancel]
      have h1 := congrArg (fun ψ : Multiplicative (ZMod m) →* Rˣ ↦
        (ψ (Multiplicative.ofAdd 1) : R)) hd
      simp only [cyclicUnitCharHom_def, cyclicUnitChar_ofAdd_one, Units.val_pow_eq_pow_val,
        MonoidHom.one_apply, Units.val_one] at h1
      rw [← pow_zero (ζ : R)] at h1
      have hval : (g₁ * g₂⁻¹).toAdd.val = 0 :=
        hprim.pow_inj (ZMod.val_lt _) (NeZero.pos m) h1
      have hadd : (g₁ * g₂⁻¹).toAdd = 0 := (ZMod.val_eq_zero _).mp hval
      have hmul : g₁ * g₂⁻¹ = 1 := Multiplicative.toAdd.injective (by simpa using hadd)
      exact mul_inv_eq_one.mp hmul,
    fun ψ ↦ by
      have hpow : (ψ (Multiplicative.ofAdd 1) : R) ^ m = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, ofAdd_one_pow, ZMod.natCast_self, ofAdd_zero,
          map_one, Units.val_one]
      obtain ⟨i, hi, hζi⟩ := hprim.eq_pow_of_pow_eq_one hpow
      refine ⟨Multiplicative.ofAdd (i : ZMod m), MonoidHom.ext fun g ↦ ?_⟩
      have hgen : cyclicUnitChar (Units.ext hprim.pow_eq_one) (i : ZMod m)
          (Multiplicative.ofAdd 1) = ψ (Multiplicative.ofAdd 1) := by
        apply Units.ext
        rw [cyclicUnitChar_ofAdd_one, ZMod.val_natCast_of_lt hi, Units.val_pow_eq_pow_val, hζi]
      change cyclicUnitChar (Units.ext hprim.pow_eq_one) (i : ZMod m)
          (Multiplicative.ofAdd g.toAdd) = ψ (Multiplicative.ofAdd g.toAdd)
      rw [ofAdd_eq_ofAdd_one_pow_val, map_pow, map_pow, hgen]⟩

/-- `PaperLib.ZMod.cyclicUnitCharEquiv hprim` agrees definitionally with
`PaperLib.ZMod.cyclicUnitCharHom` on elements of `Multiplicative (ZMod m)`. -/
theorem cyclicUnitCharEquiv_def (hprim : IsPrimitiveRoot (ζ : R) m)
    (g : Multiplicative (ZMod m)) :
    cyclicUnitCharEquiv hprim g =
      cyclicUnitCharHom (Units.ext hprim.pow_eq_one) g := (rfl)

/-- Evaluating `PaperLib.ZMod.cyclicUnitCharEquiv hprim` at `g : Multiplicative (ZMod m)` gives
`PaperLib.ZMod.cyclicUnitChar (Units.ext hprim.pow_eq_one) g.toAdd`. -/
@[simp, grind =]
theorem cyclicUnitCharEquiv_apply (hprim : IsPrimitiveRoot (ζ : R) m)
    (g : Multiplicative (ZMod m)) :
    cyclicUnitCharEquiv hprim g =
      cyclicUnitChar (Units.ext hprim.pow_eq_one) g.toAdd := (rfl)

/-- Evaluating `PaperLib.ZMod.cyclicUnitCharEquiv hprim` at `Multiplicative.ofAdd j` gives
`PaperLib.ZMod.cyclicUnitChar (Units.ext hprim.pow_eq_one) j`. -/
theorem cyclicUnitCharEquiv_ofAdd_apply (hprim : IsPrimitiveRoot (ζ : R) m) (j : ZMod m) :
    cyclicUnitCharEquiv hprim (Multiplicative.ofAdd j) =
      cyclicUnitChar (Units.ext hprim.pow_eq_one) j := (rfl)

/-- Over an integral domain `R`, if `ζ : Rˣ` is a primitive `m`-th root of unity, then for every
nonzero `a : ZMod m` the character sum `∑ j : ZMod m, χ_{ζ,j}(γ_a)` vanishes in `R`. -/
theorem sum_cyclicUnitChar_eq_zero_of_isPrimitiveRoot (hprim : IsPrimitiveRoot (ζ : R) m)
    (a : ZMod m) (ha : a ≠ 0) :
    ∑ j : ZMod m,
      (cyclicUnitChar (Units.ext hprim.pow_eq_one) j (Multiplicative.ofAdd a) : R) = 0 := by
  have hne : 1 - ((ζ ^ a.val : Rˣ) : R) ≠ 0 := by
    rw [Units.val_pow_eq_pow_val, sub_ne_zero]
    exact (hprim.pow_ne_one_of_pos_of_lt (mt (ZMod.val_eq_zero a).mp ha) (ZMod.val_lt a)).symm
  exact (mul_eq_zero.mp
    (one_sub_pow_mul_sum_cyclicUnitChar (Units.ext hprim.pow_eq_one) a)).resolve_left hne

end IsDomain

end ZMod

namespace MonoidAlgebra

private lemma eq_sum_single_ofAdd {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (x : MonoidAlgebra R (Multiplicative (ZMod m))) :
    x = ∑ a : ZMod m,
      MonoidAlgebra.single (Multiplicative.ofAdd a) (x.coeff (Multiplicative.ofAdd a)) := by
  ext g
  rw [MonoidAlgebra.coeff_sum, sum_apply, Finset.sum_eq_single (Multiplicative.toAdd g)]
  · simp [MonoidAlgebra.coeff_single]
  · intro a _ ha
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
    exact fun h ↦ ha (by simpa using congrArg Multiplicative.toAdd h.symm)
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

section CommRing

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ζ : Rˣ}

/-- The Discrete Fourier Transform `R[Cₘ] →ₐ[R] (ZMod m → R)` associated to an `m`-th root of unity
`ζ : Rˣ`, whose `j`-th component is the `R`-algebra lift of `PaperLib.ZMod.cyclicUnitChar hζ j`. -/
noncomputable def cyclicFourierToPi (hζ : ζ ^ m = 1) :
    MonoidAlgebra R (Multiplicative (ZMod m)) →ₐ[R] (ZMod m → R) :=
  AlgHom.pi fun j : ZMod m ↦
    MonoidAlgebra.lift R R (Multiplicative (ZMod m))
      ((Units.coeHom R).comp (ZMod.cyclicUnitChar hζ j))

/-- Definitional expansion of the `j`-th coordinate of `PaperLib.MonoidAlgebra.cyclicFourierToPi hζ`
as the `MonoidAlgebra.lift` of `PaperLib.ZMod.cyclicUnitChar hζ j`. -/
theorem cyclicFourierToPi_def (hζ : ζ ^ m = 1)
    (x : MonoidAlgebra R (Multiplicative (ZMod m))) (j : ZMod m) :
    cyclicFourierToPi hζ x j =
      MonoidAlgebra.lift R R (Multiplicative (ZMod m))
        ((Units.coeHom R).comp (ZMod.cyclicUnitChar hζ j)) x := (rfl)

/-- On a monomial `MonoidAlgebra.single g r`, `PaperLib.MonoidAlgebra.cyclicFourierToPi hζ`
evaluates at `j` to `r * (PaperLib.ZMod.cyclicUnitChar hζ j g : R)`. -/
@[simp, grind =]
theorem cyclicFourierToPi_single (hζ : ζ ^ m = 1) (g : Multiplicative (ZMod m)) (r : R) :
    cyclicFourierToPi hζ (MonoidAlgebra.single g r) =
      fun j ↦ r * (ZMod.cyclicUnitChar hζ j g : R) :=
  funext fun j ↦ by simp [cyclicFourierToPi_def, smul_eq_mul]

/-- Explicit expansion of the Discrete Fourier Transform in terms of coefficients over `ZMod m`. -/
theorem cyclicFourierToPi_apply (hζ : ζ ^ m = 1)
    (x : MonoidAlgebra R (Multiplicative (ZMod m))) (j : ZMod m) :
    cyclicFourierToPi hζ x j =
      ∑ a : ZMod m,
        x.coeff (Multiplicative.ofAdd a) *
          (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) := by
  conv_lhs => rw [eq_sum_single_ofAdd x]
  simp [map_sum, Finset.sum_apply]

section Invertible

variable [Invertible (m : R)]

/-- When `m` is invertible in `R` and `ζ : Rˣ` (`ζ ^ m = 1`) has vanishing nontrivial character
sums, the Discrete Fourier Transform is an `R`-algebra isomorphism
`MonoidAlgebra R (Multiplicative (ZMod m)) ≃ₐ[R] (ZMod m → R)`. -/
noncomputable def cyclicFourierEquivPi (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0) :
    MonoidAlgebra R (Multiplicative (ZMod m)) ≃ₐ[R] (ZMod m → R) :=
  { cyclicFourierToPi hζ with
    toFun := cyclicFourierToPi hζ
    invFun := fun f ↦
      ∑ a : ZMod m,
        MonoidAlgebra.single (Multiplicative.ofAdd a)
          (⅟(m : R) * ∑ j : ZMod m,
            f j * (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R))
    left_inv := fun x ↦ by
      refine Eq.trans ?_ (eq_sum_single_ofAdd x).symm
      refine Finset.sum_congr rfl fun a _ ↦
        congrArg (MonoidAlgebra.single (Multiplicative.ofAdd a)) ?_
      simp_rw [cyclicFourierToPi_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner :
          (∑ b : ZMod m, ∑ j : ZMod m,
              x.coeff (Multiplicative.ofAdd b) *
                (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd b) : R) *
                (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R)) =
            (m : R) * x.coeff (Multiplicative.ofAdd a) := by
        calc
          _ = ∑ b : ZMod m, x.coeff (Multiplicative.ofAdd b) *
                ∑ j : ZMod m,
                  (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd b) : R) *
                    (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp_rw [mul_assoc, ← Finset.mul_sum]
          _ = ∑ b : ZMod m, x.coeff (Multiplicative.ofAdd b) *
                (if b = a then (m : R) else 0) := by
              simp_rw [ZMod.sum_cyclicUnitChar_mul_inv_eq_ite hζ horth]
          _ = (m : R) * x.coeff (Multiplicative.ofAdd a) := by
              simp [mul_comm]
      rw [hinner, invOf_mul_cancel_left]
    right_inv := fun f ↦ by
      ext k
      simp only [map_sum, cyclicFourierToPi_single, Finset.sum_apply]
      have hrewrite :
          (∑ a : ZMod m,
              (⅟(m : R) * ∑ j : ZMod m,
                f j * (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R)) *
                (ZMod.cyclicUnitChar hζ k (Multiplicative.ofAdd a) : R)) =
            ⅟(m : R) * ∑ j : ZMod m, f j *
              ∑ a : ZMod m,
                (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) *
                  (ZMod.cyclicUnitChar hζ k (Multiplicative.ofAdd a) : R) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
      rw [hrewrite]
      simp_rw [ZMod.sum_inv_cyclicUnitChar_mul_eq_ite hζ horth, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [mul_comm (f k) (m : R), invOf_mul_cancel_left] }

/-- The forward map of `PaperLib.MonoidAlgebra.cyclicFourierEquivPi hζ horth` agrees with
`PaperLib.MonoidAlgebra.cyclicFourierToPi hζ`. -/
@[simp]
theorem cyclicFourierEquivPi_apply (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (x : MonoidAlgebra R (Multiplicative (ZMod m))) :
    cyclicFourierEquivPi hζ horth x = cyclicFourierToPi hζ x := (rfl)

/-- On a monomial `MonoidAlgebra.single g r`, `PaperLib.MonoidAlgebra.cyclicFourierEquivPi hζ horth`
evaluates at `j` to `r * (PaperLib.ZMod.cyclicUnitChar hζ j g : R)`. -/
theorem cyclicFourierEquivPi_single (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (g : Multiplicative (ZMod m)) (r : R) :
    cyclicFourierEquivPi hζ horth (MonoidAlgebra.single g r) =
      fun j ↦ r * (ZMod.cyclicUnitChar hζ j g : R) :=
  cyclicFourierToPi_single hζ g r

/-- Explicit Fourier inversion formula for
`(PaperLib.MonoidAlgebra.cyclicFourierEquivPi hζ horth).symm`. -/
@[simp]
theorem cyclicFourierEquivPi_symm_apply (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (f : ZMod m → R) :
    (cyclicFourierEquivPi hζ horth).symm f =
      ∑ a : ZMod m,
        MonoidAlgebra.single (Multiplicative.ofAdd a)
          (⅟(m : R) * ∑ j : ZMod m,
            f j * (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R)) := (rfl)

end Invertible

end CommRing

section PrimitiveRootDomain

variable {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} [NeZero m] [Invertible (m : R)] {ζ : Rˣ}

/-- Specialization of `PaperLib.MonoidAlgebra.cyclicFourierEquivPi` to a primitive `m`-th root of
unity in an integral domain in which `m` is invertible. -/
noncomputable def cyclicFourierEquivPiOfPrimitiveRoot (hprim : IsPrimitiveRoot (ζ : R) m) :
    MonoidAlgebra R (Multiplicative (ZMod m)) ≃ₐ[R] (ZMod m → R) :=
  cyclicFourierEquivPi (Units.ext hprim.pow_eq_one)
    (ZMod.sum_cyclicUnitChar_eq_zero_of_isPrimitiveRoot hprim)

/-- The forward map of `PaperLib.MonoidAlgebra.cyclicFourierEquivPiOfPrimitiveRoot hprim` agrees
with `PaperLib.MonoidAlgebra.cyclicFourierToPi`. -/
@[simp]
theorem cyclicFourierEquivPiOfPrimitiveRoot_apply (hprim : IsPrimitiveRoot (ζ : R) m)
    (x : MonoidAlgebra R (Multiplicative (ZMod m))) :
    cyclicFourierEquivPiOfPrimitiveRoot hprim x =
      cyclicFourierToPi (Units.ext hprim.pow_eq_one) x :=
  cyclicFourierEquivPi_apply (Units.ext hprim.pow_eq_one)
    (ZMod.sum_cyclicUnitChar_eq_zero_of_isPrimitiveRoot hprim) x

/-- Explicit Fourier inversion formula for
`(PaperLib.MonoidAlgebra.cyclicFourierEquivPiOfPrimitiveRoot hprim).symm`. -/
@[simp]
theorem cyclicFourierEquivPiOfPrimitiveRoot_symm_apply (hprim : IsPrimitiveRoot (ζ : R) m)
    (f : ZMod m → R) :
    (cyclicFourierEquivPiOfPrimitiveRoot hprim).symm f =
      ∑ a : ZMod m,
        MonoidAlgebra.single (Multiplicative.ofAdd a)
          (⅟(m : R) * ∑ j : ZMod m,
            f j * (((ZMod.cyclicUnitChar (Units.ext hprim.pow_eq_one) j
              (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R)) :=
  cyclicFourierEquivPi_symm_apply (Units.ext hprim.pow_eq_one)
    (ZMod.sum_cyclicUnitChar_eq_zero_of_isPrimitiveRoot hprim) f

end PrimitiveRootDomain

end MonoidAlgebra

/-- In any field `K` possessing a primitive `m`-th root of unity (`m ≥ 1`), `(m : K)` is a unit in
`K`. -/
theorem IsPrimitiveRoot.isUnit_natCast_of_field {K : Type*} [Field K] {m : ℕ} [NeZero m]
    {ζ : K} (hprim : IsPrimitiveRoot ζ m) : IsUnit (m : K) :=
  (hprim.neZero' (n := m)).out.isUnit

namespace Representation

section RegularSplitting

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] [Invertible (m : R)] {ζ : Rˣ}

/-- Under the hypotheses of `PaperLib.MonoidAlgebra.cyclicFourierEquivPi`, the Discrete Fourier
Transform defines an equivalence of `Cₘ`-representations from the left regular representation
`R[Cₘ]` onto the product of the rank-one character representations
`Representation.ofLinearCharacter (PaperLib.ZMod.cyclicUnitChar hζ j)`. -/
noncomputable def cyclicRegularEquivPi (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0) :
    (Representation.ofMulAction R (Multiplicative (ZMod m)) (Multiplicative (ZMod m))).Equiv
      (Representation.pi fun j : ZMod m ↦
        Representation.ofLinearCharacter (ZMod.cyclicUnitChar hζ j)) :=
  Representation.Equiv.mk (MonoidAlgebra.cyclicFourierEquivPi hζ horth).toLinearEquiv fun g ↦ by
    refine (MonoidAlgebra.basis (Multiplicative (ZMod m)) R).ext fun h ↦ funext fun j ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgEquiv.toLinearEquiv_apply,
      MonoidAlgebra.basis_apply, Representation.ofMulAction_single, smul_eq_mul,
      MonoidAlgebra.cyclicFourierEquivPi_apply, MonoidAlgebra.cyclicFourierToPi_single,
      one_mul, map_mul, Units.val_mul, Representation.pi_apply,
      Representation.ofLinearCharacter_apply]

/-- The forward map of `PaperLib.Representation.cyclicRegularEquivPi hζ horth` agrees with
`PaperLib.MonoidAlgebra.cyclicFourierToPi hζ`. -/
theorem cyclicRegularEquivPi_apply (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (x : MonoidAlgebra R (Multiplicative (ZMod m))) :
    cyclicRegularEquivPi hζ horth x = MonoidAlgebra.cyclicFourierToPi hζ x := (rfl)

/-- On a monomial `MonoidAlgebra.single g r`,
`PaperLib.Representation.cyclicRegularEquivPi hζ horth` evaluates at `j` to
`r * (PaperLib.ZMod.cyclicUnitChar hζ j g : R)`. -/
@[simp]
theorem cyclicRegularEquivPi_single (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (g : Multiplicative (ZMod m)) (r : R) :
    cyclicRegularEquivPi hζ horth (MonoidAlgebra.single g r) =
      fun j ↦ r * (ZMod.cyclicUnitChar hζ j g : R) :=
  MonoidAlgebra.cyclicFourierToPi_single hζ g r

/-- Explicit inverse formula for
`(PaperLib.Representation.cyclicRegularEquivPi hζ horth).symm`. -/
@[simp]
theorem cyclicRegularEquivPi_symm_apply (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (f : ZMod m → R) :
    (cyclicRegularEquivPi hζ horth).symm f =
      ∑ a : ZMod m,
        MonoidAlgebra.single (Multiplicative.ofAdd a)
          (⅟(m : R) * ∑ j : ZMod m,
            f j * (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R)) := (rfl)

end RegularSplitting

section EigenspaceSubrep

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ζ : Rˣ}
  {V : Type*} [AddCommGroup V] [Module R V]

/-- A vector `v : V` transforms by `PaperLib.ZMod.cyclicUnitChar hζ j` under all
`g : Multiplicative (ZMod m)` if and only if it lies in the `(ζ : R) ^ j.val`-eigenspace of
`ρ (Multiplicative.ofAdd 1)`. -/
theorem forall_apply_eq_smul_cyclicUnitChar_iff
    (ρ : Representation R (Multiplicative (ZMod m)) V) (hζ : ζ ^ m = 1) (j : ZMod m) (v : V) :
    (∀ g : Multiplicative (ZMod m), ρ g v = (ZMod.cyclicUnitChar hζ j g : R) • v) ↔
      ρ (Multiplicative.ofAdd 1) v = ((ζ : R) ^ j.val) • v := by
  refine ⟨fun h ↦ ?_, fun h1 g ↦ ?_⟩
  · simpa only [ZMod.cyclicUnitChar_ofAdd_one, Units.val_pow_eq_pow_val] using
      h (Multiplicative.ofAdd 1)
  · have hpow (d : ℕ) :
        ρ ((Multiplicative.ofAdd (1 : ZMod m)) ^ d) v = (((ζ : R) ^ j.val) ^ d) • v := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, h1, smul_smul,
          pow_succ]
    have hg : g = (Multiplicative.ofAdd (1 : ZMod m)) ^ (Multiplicative.toAdd g).val := by
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    calc
      ρ g v = ρ ((Multiplicative.ofAdd (1 : ZMod m)) ^ (Multiplicative.toAdd g).val) v := by
        rw [← hg]
      _ = (((ζ : R) ^ j.val) ^ (Multiplicative.toAdd g).val) • v := hpow _
      _ = (ZMod.cyclicUnitChar hζ j g : R) • v := by
        rw [← pow_mul, ZMod.cyclicUnitChar_def, Units.val_pow_eq_pow_val]

/-- The `(PaperLib.ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd 1) : R)`-eigenspace
(equivalently `(ζ : R) ^ j.val`-eigenspace) of the generator `ρ (Multiplicative.ofAdd 1)` as a
`Cₘ`-subrepresentation of `ρ`. -/
def cyclicEigenspaceSubrep (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1) (j : ZMod m) : Subrepresentation ρ where
  toSubmodule :=
    Module.End.eigenspace (ρ (Multiplicative.ofAdd 1))
      (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd 1) : R)
  apply_mem_toSubmodule g v hv := by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul,
      mul_apply_eq_comp, hv, map_smul]

/-- The underlying `R`-submodule of `PaperLib.Representation.cyclicEigenspaceSubrep ρ hζ j` is the
`(ζ : R) ^ j.val`-eigenspace of `ρ (Multiplicative.ofAdd 1)`. -/
@[simp]
theorem toSubmodule_cyclicEigenspaceSubrep
    (ρ : Representation R (Multiplicative (ZMod m)) V) (hζ : ζ ^ m = 1) (j : ZMod m) :
    (cyclicEigenspaceSubrep ρ hζ j).toSubmodule =
      Module.End.eigenspace (ρ (Multiplicative.ofAdd 1)) ((ζ : R) ^ j.val) := by
  change Module.End.eigenspace (ρ (Multiplicative.ofAdd 1))
      (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd 1) : R) = _
  rw [ZMod.cyclicUnitChar_ofAdd_one, Units.val_pow_eq_pow_val]

/-- Membership in `PaperLib.Representation.cyclicEigenspaceSubrep ρ hζ j` is equivalent to being a
`(ζ : R) ^ j.val`-eigenvector of `ρ (Multiplicative.ofAdd 1)`. -/
@[simp, grind =]
theorem mem_cyclicEigenspaceSubrep_iff
    (ρ : Representation R (Multiplicative (ZMod m)) V) (hζ : ζ ^ m = 1) (j : ZMod m) (v : V) :
    v ∈ cyclicEigenspaceSubrep ρ hζ j ↔
      ρ (Multiplicative.ofAdd 1) v = ((ζ : R) ^ j.val) • v := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_cyclicEigenspaceSubrep,
    Module.End.mem_eigenspace_iff]

end EigenspaceSubrep

section FourierProjectors

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] [Invertible (m : R)] {ζ : Rˣ}
  {V : Type*} [AddCommGroup V] [Module R V]

/-- The `j`-th equivariant Fourier projector `P_j : Representation.IntertwiningMap ρ ρ` on a
representation `ρ` of `Multiplicative (ZMod m)`, defined by
`⅟(m : R) • ∑ a, χ_{ζ,j}(γ_a)⁻¹ • ρ(γ_a)`. -/
noncomputable def cyclicFourierProj (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1) (j : ZMod m) : Representation.IntertwiningMap ρ ρ where
  toLinearMap :=
    ⅟(m : R) • ∑ a : ZMod m,
      (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) •
        ρ (Multiplicative.ofAdd a)
  isIntertwining' g := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul,
      mul_apply_eq_comp]

/-- Definitional expansion of the underlying linear map of
`PaperLib.Representation.cyclicFourierProj ρ hζ j`. -/
theorem cyclicFourierProj_def (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1) (j : ZMod m) :
    (cyclicFourierProj ρ hζ j).toLinearMap =
      ⅟(m : R) • ∑ a : ZMod m,
        (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) •
          ρ (Multiplicative.ofAdd a) := (rfl)

/-- Pointwise evaluation formula for the `j`-th Fourier projector
`PaperLib.Representation.cyclicFourierProj ρ hζ j`. -/
@[simp, grind =]
theorem cyclicFourierProj_apply (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1) (j : ZMod m) (v : V) :
    cyclicFourierProj ρ hζ j v =
      ⅟(m : R) • ∑ a : ZMod m,
        (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) •
          ρ (Multiplicative.ofAdd a) v := by
  rw [← Representation.IntertwiningMap.coe_toLinearMap, cyclicFourierProj_def,
    LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- Every group element `g ∈ Cₘ` scales the image of
`PaperLib.Representation.cyclicFourierProj ρ hζ j` by the character value
`PaperLib.ZMod.cyclicUnitChar hζ j g`. -/
theorem apply_cyclicFourierProj (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1) (j : ZMod m) (g : Multiplicative (ZMod m)) (v : V) :
    ρ g (cyclicFourierProj ρ hζ j v) =
      (ZMod.cyclicUnitChar hζ j g : R) • cyclicFourierProj ρ hζ j v := by
  rw [cyclicFourierProj_apply, map_smul, map_sum]
  have hsum :
      (∑ a : ZMod m,
          ρ g ((((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) •
            ρ (Multiplicative.ofAdd a) v)) =
        (ZMod.cyclicUnitChar hζ j g : R) •
          ∑ c : ZMod m,
            (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd c))⁻¹ : Rˣ) : R) •
              ρ (Multiplicative.ofAdd c) v := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (Multiplicative.toAdd g)) _ _ fun a ↦ ?_
    change ρ g ((((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) •
        ρ (Multiplicative.ofAdd a) v) =
      (ZMod.cyclicUnitChar hζ j g : R) •
        ((((ZMod.cyclicUnitChar hζ j
            (Multiplicative.ofAdd (Multiplicative.toAdd g + a)))⁻¹ : Rˣ) : R) •
          ρ (Multiplicative.ofAdd (Multiplicative.toAdd g + a)) v)
    simp only [map_smul, ← mul_apply_eq_comp, ← map_mul, smul_smul]
    have hg : g * Multiplicative.ofAdd a =
        Multiplicative.ofAdd (Multiplicative.toAdd g + a) := by
      rw [ofAdd_add, ofAdd_toAdd]
    have hchar :
        (ZMod.cyclicUnitChar hζ j g : R) *
            (((ZMod.cyclicUnitChar hζ j
              (Multiplicative.ofAdd (Multiplicative.toAdd g + a)))⁻¹ : Rˣ) : R) =
          (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) := by
      rw [← Units.val_mul, ofAdd_add, map_mul, mul_inv_rev, ofAdd_toAdd,
        mul_comm (ZMod.cyclicUnitChar hζ j g), mul_assoc, inv_mul_cancel, mul_one]
    rw [hg, hchar]
  rw [hsum, smul_comm]

/-- A vector belongs to the range of `PaperLib.Representation.cyclicFourierProj ρ hζ j` if and only
if every `g ∈ Cₘ` acts on it by `(PaperLib.ZMod.cyclicUnitChar hζ j g : R)`. -/
theorem mem_range_cyclicFourierProj_iff (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1) (j : ZMod m) (v : V) :
    v ∈ LinearMap.range (cyclicFourierProj ρ hζ j).toLinearMap ↔
      ∀ g : Multiplicative (ZMod m), ρ g v = (ZMod.cyclicUnitChar hζ j g : R) • v := by
  refine ⟨?_, fun hv ↦ ⟨v, ?_⟩⟩
  · rintro ⟨u, rfl⟩ g
    exact apply_cyclicFourierProj ρ hζ j g u
  · simp only [Representation.IntertwiningMap.coe_toLinearMap, cyclicFourierProj_apply, hv,
      smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, Finset.sum_const,
      Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul R, invOf_mul_self]

/-- The linear range of `PaperLib.Representation.cyclicFourierProj ρ hζ j` coincides with the
`(ζ : R) ^ j.val`-eigenspace of the generator `ρ (Multiplicative.ofAdd 1)`. -/
theorem range_cyclicFourierProj_eq_eigenspace (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1) (j : ZMod m) :
    LinearMap.range (cyclicFourierProj ρ hζ j).toLinearMap =
      Module.End.eigenspace (ρ (Multiplicative.ofAdd 1)) ((ζ : R) ^ j.val) := by
  ext v
  rw [mem_range_cyclicFourierProj_iff, forall_apply_eq_smul_cyclicUnitChar_iff,
    Module.End.mem_eigenspace_iff]

/-- Orthogonality and idempotence of the Fourier projectors: `P_j ∘ P_k = δ_{j,k} P_j`. -/
theorem cyclicFourierProj_comp_cyclicFourierProj
    (ρ : Representation R (Multiplicative (ZMod m)) V) (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (j k : ZMod m) :
    (cyclicFourierProj ρ hζ j).comp (cyclicFourierProj ρ hζ k) =
      if j = k then cyclicFourierProj ρ hζ j else 0 := by
  ext v
  rw [Representation.IntertwiningMap.coe_toLinearMap, Representation.IntertwiningMap.comp_apply,
    cyclicFourierProj_apply ρ hζ j (cyclicFourierProj ρ hζ k v)]
  simp_rw [apply_cyclicFourierProj, smul_smul, ← Finset.sum_smul,
    ZMod.sum_inv_cyclicUnitChar_mul_eq_ite hζ horth j k]
  split_ifs with hjk
  · subst hjk; rw [invOf_smul_smul]; rfl
  · simp

/-- Each Fourier projector `PaperLib.Representation.cyclicFourierProj ρ hζ j` is idempotent under
`horth`. -/
theorem cyclicFourierProj_comp_self (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (j : ZMod m) :
    (cyclicFourierProj ρ hζ j).comp (cyclicFourierProj ρ hζ j) = cyclicFourierProj ρ hζ j := by
  simp [cyclicFourierProj_comp_cyclicFourierProj ρ hζ horth j j]

/-- Pointwise completeness of the Fourier projectors: `∑ j : ZMod m, P_j(v) = v`. -/
theorem sum_cyclicFourierProj_apply (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (v : V) :
    ∑ j : ZMod m, cyclicFourierProj ρ hζ j v = v := by
  simp_rw [cyclicFourierProj_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner (a : ZMod m) :
      (∑ j : ZMod m,
          (((ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a))⁻¹ : Rˣ) : R) •
            ρ (Multiplicative.ofAdd a) v) =
        (if a = 0 then (m : R) else 0) • ρ (Multiplicative.ofAdd a) v := by
    rw [← Finset.sum_smul]
    congr 1
    have h0 := ZMod.sum_cyclicUnitChar_mul_inv_eq_ite hζ horth 0 a
    simpa only [ofAdd_zero, map_one, Units.val_one, one_mul, eq_comm] using h0
  simp_rw [hinner]
  simp [invOf_smul_smul]

/-- Completeness of the Fourier projectors in `Representation.IntertwiningMap ρ ρ`:
`∑ j, P_j = 1`. -/
theorem sum_cyclicFourierProj (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0) :
    ∑ j : ZMod m, cyclicFourierProj ρ hζ j = 1 := by
  ext v
  simpa only [Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.sum_apply, Representation.IntertwiningMap.coe_one, id_eq] using
    sum_cyclicFourierProj_apply ρ hζ horth v

/-- Canonical eigenspace diagonalization equivalence decomposing any `R`-linear representation `ρ`
of `Multiplicative (ZMod m)` into the product of its generator eigenspace subrepresentations
`(PaperLib.Representation.cyclicEigenspaceSubrep ρ hζ j).toRepresentation`. -/
noncomputable def cyclicEigenspaceEquivPi (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0) :
    ρ.Equiv (Representation.pi fun j : ZMod m ↦
      (cyclicEigenspaceSubrep ρ hζ j).toRepresentation) :=
  Representation.Equiv.mk
    { toFun := fun v j ↦
        ⟨cyclicFourierProj ρ hζ j v, by
          rw [toSubmodule_cyclicEigenspaceSubrep, ← range_cyclicFourierProj_eq_eigenspace ρ hζ j]
          exact ⟨v, rfl⟩⟩
      invFun := fun w ↦ ∑ j : ZMod m, (w j).val
      left_inv := fun v ↦ sum_cyclicFourierProj_apply ρ hζ horth v
      right_inv := fun w ↦ by
        ext j
        simp only [map_sum]
        have hterm (k : ZMod m) :
            cyclicFourierProj ρ hζ j (w k).val = if j = k then (w k).val else 0 := by
          have hwk : cyclicFourierProj ρ hζ k (w k).val = (w k).val := by
            have hmem := (forall_apply_eq_smul_cyclicUnitChar_iff ρ hζ k (w k).val).mpr
              ((mem_cyclicEigenspaceSubrep_iff ρ hζ k (w k).val).mp (w k).property)
            simp only [cyclicFourierProj_apply, hmem, smul_smul, ← Units.val_mul,
              inv_mul_cancel, Units.val_one, one_smul, Finset.sum_const, Finset.card_univ,
              ZMod.card, ← Nat.cast_smul_eq_nsmul R, invOf_mul_self]
          calc
            cyclicFourierProj ρ hζ j (w k).val
              = ((cyclicFourierProj ρ hζ j).comp (cyclicFourierProj ρ hζ k)) (w k).val := by
                  rw [Representation.IntertwiningMap.comp_apply, hwk]
            _ = if j = k then (w k).val else 0 := by
                  rw [cyclicFourierProj_comp_cyclicFourierProj ρ hζ horth j k]
                  split_ifs with hjk
                  · subst hjk; exact hwk
                  · rfl
        simp [hterm]
      map_add' := fun x y ↦ by ext j; exact map_add (cyclicFourierProj ρ hζ j) x y
      map_smul' := fun r x ↦ by ext j; exact map_smul (cyclicFourierProj ρ hζ j) r x }
    fun g ↦ by
      refine LinearMap.ext fun v ↦ funext fun j ↦ Subtype.ext ?_
      simp only [LinearMap.comp_apply, Representation.pi_apply,
        Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply]
      exact Representation.IntertwiningMap.isIntertwining _ _ (cyclicFourierProj ρ hζ j) g v

/-- The `j`-th coordinate of `PaperLib.Representation.cyclicEigenspaceEquivPi ρ hζ horth v` is
`PaperLib.Representation.cyclicFourierProj ρ hζ j v` viewed in the `j`-th eigenspace
subrepresentation. -/
@[simp]
theorem cyclicEigenspaceEquivPi_apply (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (v : V) (j : ZMod m) :
    cyclicEigenspaceEquivPi ρ hζ horth v j =
      ⟨cyclicFourierProj ρ hζ j v, by
        rw [toSubmodule_cyclicEigenspaceSubrep, ← range_cyclicFourierProj_eq_eigenspace ρ hζ j]
        exact ⟨v, rfl⟩⟩ := (rfl)

/-- The underlying vector in `V` of the `j`-th coordinate of
`PaperLib.Representation.cyclicEigenspaceEquivPi ρ hζ horth v` is
`PaperLib.Representation.cyclicFourierProj ρ hζ j v`. -/
theorem cyclicEigenspaceEquivPi_apply_coe (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (v : V) (j : ZMod m) :
    (cyclicEigenspaceEquivPi ρ hζ horth v j).val = cyclicFourierProj ρ hζ j v := (rfl)

/-- The inverse of `PaperLib.Representation.cyclicEigenspaceEquivPi ρ hζ horth` sums the underlying
vectors of the eigenspace coordinates in `V`. -/
@[simp]
theorem cyclicEigenspaceEquivPi_symm_apply (ρ : Representation R (Multiplicative (ZMod m)) V)
    (hζ : ζ ^ m = 1)
    (horth : ∀ a : ZMod m, a ≠ 0 →
      ∑ j : ZMod m, (ZMod.cyclicUnitChar hζ j (Multiplicative.ofAdd a) : R) = 0)
    (w : ∀ j : ZMod m, (cyclicEigenspaceSubrep ρ hζ j).toSubmodule) :
    (cyclicEigenspaceEquivPi ρ hζ horth).symm w = ∑ j : ZMod m, (w j).val := (rfl)

end FourierProjectors

section IrreducibleClassification

/-- Over any field `K` containing a primitive `m`-th root of unity `ζ : Kˣ`, every irreducible
`K`-linear representation `ρ` of `Multiplicative (ZMod m)` (with no finite-dimensionality or
algebraic closure assumptions) is equivalent to the one-dimensional representation
`Representation.ofLinearCharacter (PaperLib.ZMod.cyclicUnitChar (Units.ext hprim.pow_eq_one) j)`
for a unique residue class `j : ZMod m`. -/
theorem IsIrreducible.existsUnique_nonempty_equiv_cyclicUnitChar
    {K : Type*} [Field K] {m : ℕ} [NeZero m] {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) m)
    {V : Type*} [AddCommGroup V] [Module K V]
    {ρ : Representation K (Multiplicative (ZMod m)) V} (hρ : ρ.IsIrreducible) :
    ∃! j : ZMod m, Nonempty (ρ.Equiv
      (Representation.ofLinearCharacter
        (ZMod.cyclicUnitChar (Units.ext hprim.pow_eq_one) j))) := by
  let hζ : ζ ^ m = 1 := Units.ext hprim.pow_eq_one
  let : Invertible (m : K) := (IsPrimitiveRoot.isUnit_natCast_of_field hprim).invertible
  have horth := ZMod.sum_cyclicUnitChar_eq_zero_of_isPrimitiveRoot hprim
  have : Nontrivial V := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hsum_ne : ∑ j : ZMod m, cyclicFourierProj ρ hζ j v ≠ 0 := by
    rwa [sum_cyclicFourierProj_apply ρ hζ horth v]
  obtain ⟨j, -, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  let : ρ.IsIrreducible := hρ
  have hrange_ne_bot : (cyclicFourierProj ρ hζ j).range ≠ ⊥ := fun hbot ↦
    hj_ne (by
      have hmem : cyclicFourierProj ρ hζ j v ∈ (cyclicFourierProj ρ hζ j).range := ⟨v, rfl⟩
      rwa [hbot] at hmem)
  have hrange_top : (cyclicFourierProj ρ hζ j).range = ⊤ :=
    (eq_bot_or_eq_top (cyclicFourierProj ρ hζ j).range).resolve_left hrange_ne_bot
  have hscalar : ∀ g : Multiplicative (ZMod m),
      ρ g = (ZMod.cyclicUnitChar hζ j g : K) • (1 : Module.End K V) := fun g ↦
    LinearMap.ext fun x ↦ by
      have hx : x ∈ LinearMap.range (cyclicFourierProj ρ hζ j).toLinearMap := by
        have htop : x ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
        rwa [← hrange_top, Representation.IntertwiningMap.range_toSubmodule] at htop
      simpa using (mem_range_cyclicFourierProj_iff ρ hζ j x).mp hx g
  refine ⟨j, (hρ.nonempty_equiv_ofLinearCharacter_iff _).mpr hscalar, fun k hk ↦ ?_⟩
  have hscalar_k := (hρ.nonempty_equiv_ofLinearCharacter_iff _).mp hk
  have hchar_eq : ZMod.cyclicUnitChar hζ k = ZMod.cyclicUnitChar hζ j := by
    ext g
    have heq := LinearMap.congr_fun ((hscalar_k g).symm.trans (hscalar g)) v
    simp only [LinearMap.smul_apply, one_apply_eq_self] at heq
    exact smul_left_injective K hv heq
  have hequiv :
      ZMod.cyclicUnitCharEquiv hprim (Multiplicative.ofAdd k) =
        ZMod.cyclicUnitCharEquiv hprim (Multiplicative.ofAdd j) := hchar_eq
  exact Multiplicative.ofAdd.injective ((ZMod.cyclicUnitCharEquiv hprim).injective hequiv)

end IrreducibleClassification

end Representation

end PaperLib
