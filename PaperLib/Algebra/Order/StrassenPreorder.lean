module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Subadditive
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Basic.NNReal.Basic

/-!
# Strassen Preorders and Asymptotic Spectra on Commutative Semirings

This module develops Strassen's abstract framework of preordered commutative semirings
(`Order.IsStrassenPreorder`), monotone semiring homomorphisms to `ℝ≥0` forming the asymptotic
spectrum (`Order.AsymptoticSpectrum`), and the algebraic rank, subrank, asymptotic rank, and
asymptotic subrank (`Order.semiringRank`, `Order.semiringSubrank`,
`Order.asymptoticSemiringRank`, `Order.asymptoticSemiringSubrank`).

## Main declarations

- `Order.IsStrassenPreorder`: typeclass axiomatizing a Strassen preorder on a commutative
  semiring `S` (`natCast_le_natCast_iff`, `add_le_add`, `mul_le_mul`, `exists_le_natCast_mul`).
- `Order.IsStrassenPreorder.zero_le`, `Order.IsStrassenPreorder.natCast_injective`,
  `Order.IsStrassenPreorder.one_ne_zero`,
  `Order.IsStrassenPreorder.eq_zero_or_eq_zero_of_mul_eq_zero`,
  `Order.IsStrassenPreorder.add_eq_zero_iff`.
- `Order.AsymptoticSpectrum`: monotone semiring homomorphisms `S →+* ℝ≥0`, with `FunLike` API.
- `Order.semiringRank`, `Order.semiringSubrank`: `min {n : ℕ | a ≤ n}` and
  `max {n : ℕ | n ≤ a}`, together with submultiplicativity and supermultiplicativity bounds.
- `Order.asymptoticSemiringRank`, `Order.asymptoticSemiringSubrank`: asymptotic rank and
  asymptotic subrank, Fekete limit convergence, and universal spectral bounds
  `asymptoticSemiringSubrank a ≤ φ a ≤ asymptoticSemiringRank a`.

## References

* Yeow Meng Chee, Quoc Tung Le, Hoang Ta, *On the Asymptotic Nonnegative Rank of Matrices and
  its Applications in Information Theory*, arXiv:2308.07187 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Order

/-! ### 1. Strassen Preorders -/

/-- A preorder on a commutative semiring `S` is a *Strassen preorder* if:
1. the order on natural casts agrees with the standard order on `ℕ`;
2. addition and multiplication are monotone in both arguments;
3. every element is dominated by a natural multiple of any nonzero element. -/
class IsStrassenPreorder (S : Type*) [CommSemiring S] [Preorder S] : Prop where
  /-- Natural casts preserve and reflect the order on `ℕ`. -/
  natCast_le_natCast_iff : ∀ n m : ℕ, (n : S) ≤ (m : S) ↔ n ≤ m
  /-- Addition is jointly monotone with respect to the preorder. -/
  add_le_add : ∀ ⦃a b c d : S⦄, a ≤ b → c ≤ d → a + c ≤ b + d
  /-- Multiplication is jointly monotone with respect to the preorder. -/
  mul_le_mul : ∀ ⦃a b c d : S⦄, a ≤ b → c ≤ d → a * c ≤ b * d
  /-- Archimedean dominance relative to any nonzero element. -/
  exists_le_natCast_mul : ∀ a : S, ∀ ⦃b : S⦄, b ≠ 0 → ∃ r : ℕ, a ≤ (r : S) * b

namespace IsStrassenPreorder

section Basic
variable {S : Type*} [CommSemiring S] [Preorder S] [IsStrassenPreorder S]

/-- In any Strassen-preordered semiring, `0` lies below every element. -/
theorem zero_le (a : S) : (0 : S) ≤ a := by
  have h01 : (0 : S) ≤ (1 : S) := by
    simpa using (natCast_le_natCast_iff 0 1).mpr (Nat.zero_le 1)
  simpa using mul_le_mul (le_refl a) h01

/-- Natural casts into a Strassen-preordered semiring are injective. -/
theorem natCast_injective : Function.Injective (Nat.cast : ℕ → S) := fun n m hnm ↦
  le_antisymm ((natCast_le_natCast_iff n m).mp hnm.le)
    ((natCast_le_natCast_iff m n).mp hnm.ge)

/-- In any Strassen-preordered semiring, `(1 : S) ≠ 0`. -/
theorem one_ne_zero : (1 : S) ≠ (0 : S) := fun h ↦ by
  have h10 : (1 : ℕ) = 0 := natCast_injective (by simpa using h)
  omega

/-- Monotonicity of addition on the left in a Strassen-preordered semiring. -/
theorem add_le_add_left {a b : S} (h : a ≤ b) (c : S) : c + a ≤ c + b :=
  add_le_add (le_refl c) h

/-- Monotonicity of addition on the right in a Strassen-preordered semiring. -/
theorem add_le_add_right {a b : S} (h : a ≤ b) (c : S) : a + c ≤ b + c :=
  add_le_add h (le_refl c)

/-- Monotonicity of multiplication on the left in a Strassen-preordered semiring. -/
theorem mul_le_mul_left {a b : S} (h : a ≤ b) (c : S) : c * a ≤ c * b :=
  mul_le_mul (le_refl c) h

/-- Monotonicity of multiplication on the right in a Strassen-preordered semiring. -/
theorem mul_le_mul_right {a b : S} (h : a ≤ b) (c : S) : a * c ≤ b * c :=
  mul_le_mul h (le_refl c)

/-- Powers are monotone in a Strassen-preordered semiring. -/
theorem pow_le_pow_left {a b : S} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using mul_le_mul ih h

/-- Natural scalar multiples are monotone in the element. -/
theorem nsmul_le_nsmul_right (n : ℕ) {a b : S} (h : a ≤ b) : (n : S) * a ≤ (n : S) * b :=
  mul_le_mul_left h (n : S)

/-- Natural scalar multiples are monotone in the multiplier. -/
theorem nsmul_le_nsmul_left {n m : ℕ} (h : n ≤ m) (a : S) : (n : S) * a ≤ (m : S) * a :=
  mul_le_mul_right ((natCast_le_natCast_iff n m).mpr h) a

/-- Any element `a` is bounded above by some natural cast `(r : S)`. -/
theorem exists_le_natCast (a : S) : ∃ r : ℕ, a ≤ (r : S) := by
  obtain ⟨r, hr⟩ := exists_le_natCast_mul a one_ne_zero
  exact ⟨r, by simpa using hr⟩

/-- Any nonzero element `b` satisfies `(1 : S) ≤ (r : S) * b` for some `1 ≤ r`. -/
theorem exists_one_le_natCast_mul {b : S} (hb : b ≠ 0) :
    ∃ r : ℕ, 1 ≤ r ∧ (1 : S) ≤ (r : S) * b := by
  obtain ⟨r, hr⟩ := exists_le_natCast_mul (1 : S) hb
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · exfalso
    have h10 : (1 : ℕ) ≤ 0 := (natCast_le_natCast_iff 1 0).mp (by simpa using hr)
    omega
  · exact ⟨r, hpos, hr⟩

/-- Any Strassen-preordered semiring has no zero divisors. -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero {a b : S} (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  by_contra! hne
  obtain ⟨r₁, -, hr₁⟩ := exists_one_le_natCast_mul hne.1
  obtain ⟨r₂, -, hr₂⟩ := exists_one_le_natCast_mul hne.2
  have hmul : (1 : S) ≤ ((r₁ * r₂ : ℕ) : S) * (a * b) := by
    calc
      (1 : S) = 1 * 1 := (mul_one 1).symm
      _ ≤ ((r₁ : S) * a) * ((r₂ : S) * b) := mul_le_mul hr₁ hr₂
      _ = ((r₁ * r₂ : ℕ) : S) * (a * b) := by push_cast; ring
  rw [hab, mul_zero] at hmul
  have h10 : (1 : ℕ) ≤ 0 := (natCast_le_natCast_iff 1 0).mp (by simpa using hmul)
  omega

/-- No nonzero element of a Strassen-preordered semiring is nilpotent. -/
theorem pow_ne_zero {a : S} (ha : a ≠ 0) (n : ℕ) : a ^ n ≠ 0 := by
  induction n with
  | zero => simpa using one_ne_zero
  | succ n ih =>
    intro h
    rw [pow_succ] at h
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h with h1 | h2
    · exact ih h1
    · exact ha h2

/-- An element `a ≤ 0` in a Strassen-preordered semiring must equal `0`. -/
theorem eq_zero_of_le_zero {a : S} (ha : a ≤ 0) : a = 0 := by
  by_contra hne
  obtain ⟨r, -, hr⟩ := exists_one_le_natCast_mul hne
  have hle : (1 : S) ≤ 0 := hr.trans (by simpa using mul_le_mul_left ha (r : S))
  have h10 : (1 : ℕ) ≤ 0 := (natCast_le_natCast_iff 1 0).mp (by simpa using hle)
  omega

/-- In a Strassen-preordered semiring, `a + b = 0` holds iff both summands are `0`. -/
theorem add_eq_zero_iff {a b : S} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨eq_zero_of_le_zero ?_, eq_zero_of_le_zero ?_⟩, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  · calc
      a = a + 0 := (add_zero a).symm
      _ ≤ a + b := add_le_add_left (zero_le b) a
      _ = 0 := h
  · calc
      b = 0 + b := (zero_add b).symm
      _ ≤ a + b := add_le_add_right (zero_le a) b
      _ = 0 := h

end Basic

end IsStrassenPreorder

/-! ### 2. Asymptotic Spectrum -/

/-- A spectral point in the *asymptotic spectrum* `X(S, ≤)` of a preordered commutative semiring
`S`: a monotone semiring homomorphism `S →+* ℝ≥0`. -/
structure AsymptoticSpectrum (S : Type*) [CommSemiring S] [Preorder S] where
  /-- Underlying semiring homomorphism into `ℝ≥0`. -/
  toRingHom : S →+* NNReal
  /-- Monotonicity with respect to the preorder on `S`. -/
  monotone' : Monotone toRingHom

namespace AsymptoticSpectrum

section API
variable {S : Type*} [CommSemiring S] [Preorder S]

/-- Coercion of `AsymptoticSpectrum S` to functions `S → NNReal`. -/
instance : FunLike (AsymptoticSpectrum S) S NNReal where
  coe φ := φ.toRingHom
  coe_injective φ ψ h := by
    cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- Definitional expansion of `AsymptoticSpectrum` coercion. -/
lemma coe_def (φ : AsymptoticSpectrum S) : (φ : S → NNReal) = φ.toRingHom := rfl

@[ext]
theorem ext {φ ψ : AsymptoticSpectrum S} (h : ∀ a : S, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Monotonicity of a spectral point. -/
theorem mono (φ : AsymptoticSpectrum S) {a b : S} (hab : a ≤ b) : φ a ≤ φ b :=
  φ.monotone' hab

@[simp]
theorem map_zero (φ : AsymptoticSpectrum S) : φ 0 = 0 :=
  φ.toRingHom.map_zero

@[simp]
theorem map_one (φ : AsymptoticSpectrum S) : φ 1 = 1 :=
  φ.toRingHom.map_one

@[simp]
theorem map_add (φ : AsymptoticSpectrum S) (a b : S) : φ (a + b) = φ a + φ b :=
  φ.toRingHom.map_add a b

@[simp]
theorem map_mul (φ : AsymptoticSpectrum S) (a b : S) : φ (a * b) = φ a * φ b :=
  φ.toRingHom.map_mul a b

@[simp]
theorem map_pow (φ : AsymptoticSpectrum S) (a : S) (n : ℕ) : φ (a ^ n) = φ a ^ n :=
  φ.toRingHom.map_pow a n

@[simp]
theorem map_natCast (φ : AsymptoticSpectrum S) (n : ℕ) : φ n = n :=
  _root_.map_natCast φ.toRingHom n

/-- Real-valued semiring homomorphism underlying `φ : AsymptoticSpectrum S`. -/
def toRealHom (φ : AsymptoticSpectrum S) : S →+* ℝ where
  toFun a := (φ a : ℝ)
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp
  map_mul' a b := by simp

/-- Definitional expansion of `AsymptoticSpectrum.toRealHom` applied at `a`. -/
@[simp, grind =]
theorem toRealHom_apply (φ : AsymptoticSpectrum S) (a : S) : φ.toRealHom a = (φ a : ℝ) := by
  unfold toRealHom
  rfl

/-- Monotonicity of a spectral point coerced to `ℝ`. -/
theorem toRealHom_mono (φ : AsymptoticSpectrum S) {a b : S} (hab : a ≤ b) :
    (φ a : ℝ) ≤ (φ b : ℝ) :=
  NNReal.coe_le_coe.mpr (φ.mono hab)

/-- Nonnegativity of a spectral point coerced to `ℝ`. -/
theorem toRealHom_nonneg (φ : AsymptoticSpectrum S) (a : S) : (0 : ℝ) ≤ (φ a : ℝ) :=
  NNReal.coe_nonneg (φ a)

end API

end AsymptoticSpectrum

/-! ### 3. Semiring Rank, Subrank, and Asymptotic Limits -/

section RankSubrank
variable {S : Type*} [CommSemiring S] [Preorder S]

/-- The algebraic rank `R(a) = min {n : ℕ | a ≤ (n : S)}`. -/
noncomputable def semiringRank (a : S) : ℕ :=
  sInf {n : ℕ | a ≤ (n : S)}

/-- The algebraic subrank `Q(a) = max {n : ℕ | (n : S) ≤ a}`. -/
noncomputable def semiringSubrank (a : S) : ℕ :=
  sSup {n : ℕ | (n : S) ≤ a}

/-- The asymptotic rank `R̃(a) = inf_{N ≥ 1} R(a^N)^{1/N}`. -/
noncomputable def asymptoticSemiringRank (a : S) : ℝ :=
  sInf ((fun n : ℕ ↦ (semiringRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1)

/-- The asymptotic subrank `Q̃(a) = sup_{N ≥ 1} Q(a^N)^{1/N}`. -/
noncomputable def asymptoticSemiringSubrank (a : S) : ℝ :=
  sSup ((fun n : ℕ ↦ (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1)

lemma semiringRank_def (a : S) : semiringRank a = sInf {n : ℕ | a ≤ (n : S)} := by
  unfold semiringRank; rfl

lemma semiringSubrank_def (a : S) : semiringSubrank a = sSup {n : ℕ | (n : S) ≤ a} := by
  unfold semiringSubrank; rfl

lemma asymptoticSemiringRank_def (a : S) :
    asymptoticSemiringRank a =
      sInf ((fun n : ℕ ↦ (semiringRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
  unfold asymptoticSemiringRank; rfl

lemma asymptoticSemiringSubrank_def (a : S) :
    asymptoticSemiringSubrank a =
      sSup ((fun n : ℕ ↦ (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
  unfold asymptoticSemiringSubrank; rfl

section Strassen
variable [IsStrassenPreorder S]

/-- `a` is bounded above by the natural cast of its `semiringRank`. -/
theorem le_semiringRank_natCast (a : S) : a ≤ (semiringRank a : S) := by
  rw [semiringRank_def]
  obtain ⟨r, hr⟩ := IsStrassenPreorder.exists_le_natCast a
  exact Nat.sInf_mem (s := {n : ℕ | a ≤ (n : S)}) ⟨r, hr⟩

/-- `semiringRank a ≤ n` if and only if `a ≤ (n : S)`. -/
theorem semiringRank_le_iff {a : S} {n : ℕ} : semiringRank a ≤ n ↔ a ≤ (n : S) :=
  ⟨fun h ↦ (le_semiringRank_natCast a).trans
      ((IsStrassenPreorder.natCast_le_natCast_iff (semiringRank a) n).mpr h),
    fun h ↦ by rw [semiringRank_def]; exact Nat.sInf_le h⟩

/-- `semiringRank` is monotone with respect to the Strassen preorder. -/
theorem semiringRank_mono {a b : S} (hab : a ≤ b) : semiringRank a ≤ semiringRank b :=
  semiringRank_le_iff.mpr (hab.trans (le_semiringRank_natCast b))

@[simp]
theorem semiringRank_zero : semiringRank (0 : S) = 0 :=
  Nat.eq_zero_of_le_zero (semiringRank_le_iff.mpr (by simp))

@[simp]
theorem semiringRank_natCast (n : ℕ) : semiringRank (n : S) = n :=
  le_antisymm (semiringRank_le_iff.mpr le_rfl)
    ((IsStrassenPreorder.natCast_le_natCast_iff n (semiringRank (n : S))).mp
      (le_semiringRank_natCast (n : S)))

@[simp]
theorem semiringRank_one : semiringRank (1 : S) = 1 := by
  simpa using semiringRank_natCast (S := S) 1

/-- Subadditivity of `semiringRank`. -/
theorem semiringRank_add_le (a b : S) :
    semiringRank (a + b) ≤ semiringRank a + semiringRank b := by
  rw [semiringRank_le_iff, Nat.cast_add]
  exact IsStrassenPreorder.add_le_add (le_semiringRank_natCast a) (le_semiringRank_natCast b)

/-- Submultiplicativity of `semiringRank`. -/
theorem semiringRank_mul_le (a b : S) :
    semiringRank (a * b) ≤ semiringRank a * semiringRank b := by
  rw [semiringRank_le_iff, Nat.cast_mul]
  exact IsStrassenPreorder.mul_le_mul (le_semiringRank_natCast a) (le_semiringRank_natCast b)

/-- Submultiplicativity of `semiringRank` on powers. -/
theorem semiringRank_pow_add_le (a : S) (m n : ℕ) :
    semiringRank (a ^ (m + n)) ≤ semiringRank (a ^ m) * semiringRank (a ^ n) := by
  rw [pow_add]
  exact semiringRank_mul_le (a ^ m) (a ^ n)

private lemma semiringSubrank_nonempty (a : S) : {n : ℕ | (n : S) ≤ a}.Nonempty :=
  ⟨0, by simpa using IsStrassenPreorder.zero_le a⟩

private lemma semiringSubrank_bddAbove (a : S) : BddAbove {n : ℕ | (n : S) ≤ a} :=
  ⟨semiringRank a, fun n hn ↦
    (IsStrassenPreorder.natCast_le_natCast_iff n (semiringRank a)).mp
      (hn.trans (le_semiringRank_natCast a))⟩

/-- The natural cast of `semiringSubrank a` is bounded above by `a`. -/
theorem semiringSubrank_natCast_le (a : S) : (semiringSubrank a : S) ≤ a := by
  rw [semiringSubrank_def]
  exact Nat.sSup_mem (semiringSubrank_nonempty a) (semiringSubrank_bddAbove a)

/-- `n ≤ semiringSubrank a` if and only if `(n : S) ≤ a`. -/
theorem le_semiringSubrank_iff {a : S} {n : ℕ} : n ≤ semiringSubrank a ↔ (n : S) ≤ a :=
  ⟨fun h ↦ ((IsStrassenPreorder.natCast_le_natCast_iff n (semiringSubrank a)).mpr h).trans
      (semiringSubrank_natCast_le a),
    fun h ↦ by rw [semiringSubrank_def]; exact le_csSup (semiringSubrank_bddAbove a) h⟩

/-- `semiringSubrank` is monotone with respect to the Strassen preorder. -/
theorem semiringSubrank_mono {a b : S} (hab : a ≤ b) : semiringSubrank a ≤ semiringSubrank b :=
  le_semiringSubrank_iff.mpr ((semiringSubrank_natCast_le a).trans hab)

/-- `semiringSubrank a ≤ semiringRank a`. -/
theorem semiringSubrank_le_semiringRank (a : S) : semiringSubrank a ≤ semiringRank a :=
  (IsStrassenPreorder.natCast_le_natCast_iff (semiringSubrank a) (semiringRank a)).mp
    ((semiringSubrank_natCast_le a).trans (le_semiringRank_natCast a))

@[simp]
theorem semiringSubrank_zero : semiringSubrank (0 : S) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using semiringSubrank_le_semiringRank (0 : S))

@[simp]
theorem semiringSubrank_natCast (n : ℕ) : semiringSubrank (n : S) = n :=
  le_antisymm (by simpa using semiringSubrank_le_semiringRank (n : S))
    (le_semiringSubrank_iff.mpr le_rfl)

@[simp]
theorem semiringSubrank_one : semiringSubrank (1 : S) = 1 := by
  simpa using semiringSubrank_natCast (S := S) 1

/-- Supermultiplicativity of `semiringSubrank`. -/
theorem semiringSubrank_mul_le (a b : S) :
    semiringSubrank a * semiringSubrank b ≤ semiringSubrank (a * b) := by
  rw [le_semiringSubrank_iff, Nat.cast_mul]
  exact IsStrassenPreorder.mul_le_mul (semiringSubrank_natCast_le a) (semiringSubrank_natCast_le b)

/-- Supermultiplicativity of `semiringSubrank` on powers. -/
theorem semiringSubrank_pow_add_ge (a : S) (m n : ℕ) :
    semiringSubrank (a ^ m) * semiringSubrank (a ^ n) ≤ semiringSubrank (a ^ (m + n)) := by
  rw [pow_add]
  exact semiringSubrank_mul_le (a ^ m) (a ^ n)

/-- The sequence `n ↦ (semiringRank (a ^ n) : ℝ)` is submultiplicative. -/
theorem submultiplicative_semiringRank_pow (a : S) :
    Submultiplicative (fun n : ℕ ↦ (semiringRank (a ^ n) : ℝ)) := fun m n ↦
  calc
    (semiringRank (a ^ (m + n)) : ℝ)
        ≤ ((semiringRank (a ^ m) * semiringRank (a ^ n) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (semiringRank_pow_add_le a m n)
    _ = (semiringRank (a ^ m) : ℝ) * (semiringRank (a ^ n) : ℝ) := by push_cast; rfl

/-- `asymptoticSemiringRank a` coincides with `Submultiplicative.lim`. -/
theorem asymptoticSemiringRank_eq_lim (a : S) :
    asymptoticSemiringRank a = (submultiplicative_semiringRank_pow a).lim := by
  rw [asymptoticSemiringRank_def]
  rfl

/-- Fekete convergence for `semiringRank (a ^ n) ^ (1 / n)`. -/
theorem tendsto_semiringRank_rpow (a : S) :
    Tendsto (fun n : ℕ ↦ (semiringRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (asymptoticSemiringRank a)) := by
  rw [asymptoticSemiringRank_eq_lim]
  exact (submultiplicative_semiringRank_pow a).tendsto_lim fun n ↦ Nat.cast_nonneg _

/-- For every `n ≠ 0`, `asymptoticSemiringRank a ≤ semiringRank (a ^ n) ^ (1 / n)`. -/
theorem asymptoticSemiringRank_le_rpow (a : S) {n : ℕ} (hn : n ≠ 0) :
    asymptoticSemiringRank a ≤ (semiringRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ := by
  rw [asymptoticSemiringRank_eq_lim]
  exact (submultiplicative_semiringRank_pow a).lim_le_rpow (fun k ↦ Nat.cast_nonneg _) hn

omit [IsStrassenPreorder S] in
/-- `0 ≤ asymptoticSemiringRank a`. -/
theorem asymptoticSemiringRank_nonneg (a : S) : 0 ≤ asymptoticSemiringRank a := by
  rw [asymptoticSemiringRank_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, -, rfl⟩
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- `asymptoticSemiringRank a ≤ semiringRank a`. -/
theorem asymptoticSemiringRank_le_semiringRank (a : S) :
    asymptoticSemiringRank a ≤ (semiringRank a : ℝ) := by
  simpa using asymptoticSemiringRank_le_rpow a one_ne_zero

/-- The sequence `n ↦ semiringSubrank (a ^ n) ^ (1 / n)` on `n ≥ 1` is bounded above by
`semiringRank a`. -/
theorem bddAbove_semiringSubrank_rpow (a : S) :
    BddAbove ((fun n : ℕ ↦ (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
  refine ⟨(semiringRank a : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have h1 : (semiringSubrank (a ^ n) : ℝ) ≤ (semiringRank a : ℝ) ^ n := by
    have hle : semiringSubrank (a ^ n) ≤ semiringRank a ^ n := by
      have hpow : a ^ n ≤ ((semiringRank a ^ n : ℕ) : S) := by
        simpa [Nat.cast_pow] using IsStrassenPreorder.pow_le_pow_left (le_semiringRank_natCast a) n
      exact (semiringSubrank_le_semiringRank (a ^ n)).trans (semiringRank_le_iff.mpr hpow)
    exact_mod_cast hle
  have hnonneg : 0 ≤ (semiringSubrank (a ^ n) : ℝ) := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹
        ≤ ((semiringRank a : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow hnonneg h1 (inv_nonneg.mpr hn_pos.le)
    _ = (semiringRank a : ℝ) := by
      rw [← Real.rpow_natCast (semiringRank a : ℝ) n,
        ← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

/-- For every `n ≠ 0`, `semiringSubrank (a ^ n) ^ (1 / n) ≤ asymptoticSemiringSubrank a`. -/
theorem rpow_le_asymptoticSemiringSubrank (a : S) {n : ℕ} (hn : n ≠ 0) :
    (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ ≤ asymptoticSemiringSubrank a := by
  rw [asymptoticSemiringSubrank_def]
  exact le_csSup (bddAbove_semiringSubrank_rpow a) ⟨n, Nat.pos_of_ne_zero hn, rfl⟩

/-- When `1 ≤ a`, `1 ≤ asymptoticSemiringSubrank a`. -/
theorem one_le_asymptoticSemiringSubrank {a : S} (ha : 1 ≤ a) :
    1 ≤ asymptoticSemiringSubrank a := by
  have hq : 1 ≤ semiringSubrank a := le_semiringSubrank_iff.mpr (by simpa using ha)
  have h1 : (1 : ℝ) ≤ (semiringSubrank (a ^ 1) : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹ := by
    simpa using (by exact_mod_cast hq : (1 : ℝ) ≤ semiringSubrank a)
  exact h1.trans (rpow_le_asymptoticSemiringSubrank a one_ne_zero)

private lemma one_le_semiringSubrank_pow {a : S} (ha : 1 ≤ a) (n : ℕ) :
    1 ≤ semiringSubrank (a ^ n) := by
  rw [le_semiringSubrank_iff]
  simpa using IsStrassenPreorder.pow_le_pow_left ha n

private lemma submultiplicative_inv_semiringSubrank_pow {a : S} (ha : 1 ≤ a) :
    Submultiplicative (fun n : ℕ ↦ ((semiringSubrank (a ^ n) : ℝ))⁻¹) := fun m n ↦ by
  have hm : (0 : ℝ) < semiringSubrank (a ^ m) :=
    Nat.cast_pos.mpr (one_le_semiringSubrank_pow ha m)
  have hn : (0 : ℝ) < semiringSubrank (a ^ n) :=
    Nat.cast_pos.mpr (one_le_semiringSubrank_pow ha n)
  have hmul : (semiringSubrank (a ^ m) : ℝ) * semiringSubrank (a ^ n) ≤
      semiringSubrank (a ^ (m + n)) := by
    calc
      (semiringSubrank (a ^ m) : ℝ) * semiringSubrank (a ^ n)
          = ((semiringSubrank (a ^ m) * semiringSubrank (a ^ n) : ℕ) : ℝ) := by
        push_cast; rfl
      _ ≤ (semiringSubrank (a ^ (m + n)) : ℝ) :=
        Nat.cast_le.mpr (semiringSubrank_pow_add_ge a m n)
  calc
    ((semiringSubrank (a ^ (m + n)) : ℝ))⁻¹
        ≤ ((semiringSubrank (a ^ m) : ℝ) * semiringSubrank (a ^ n))⁻¹ :=
      (inv_le_inv₀ (Nat.cast_pos.mpr (one_le_semiringSubrank_pow ha (m + n)))
        (mul_pos hm hn)).mpr hmul
    _ = ((semiringSubrank (a ^ m) : ℝ))⁻¹ * ((semiringSubrank (a ^ n) : ℝ))⁻¹ :=
      mul_inv _ _

/-- Fekete convergence for `semiringSubrank (a ^ n) ^ (1 / n)` whenever `1 ≤ a`. -/
theorem tendsto_semiringSubrank_rpow {a : S} (ha : 1 ≤ a) :
    Tendsto (fun n : ℕ ↦ (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (asymptoticSemiringSubrank a)) := by
  let hsub := submultiplicative_inv_semiringSubrank_pow ha
  have hlim : Tendsto (fun n : ℕ ↦ (((semiringSubrank (a ^ n) : ℝ))⁻¹) ^ (n : ℝ)⁻¹)
      atTop (𝓝 hsub.lim) :=
    hsub.tendsto_lim fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hinv_eq : ∀ n : ℕ, (((semiringSubrank (a ^ n) : ℝ))⁻¹) ^ (n : ℝ)⁻¹ =
      ((semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹)⁻¹ := fun n ↦
    Real.inv_rpow (Nat.cast_nonneg _) _
  have hpos_lim : 0 < hsub.lim := by
    have hinv : hsub.lim = sInf ((fun n : ℕ ↦ (((semiringSubrank (a ^ n) : ℝ))⁻¹) ^ (n : ℝ)⁻¹) ''
        Set.Ici 1) := rfl
    rw [hinv]
    have hbdd_pos : (semiringRank a : ℝ)⁻¹ ≤
        sInf ((fun n : ℕ ↦ (((semiringSubrank (a ^ n) : ℝ))⁻¹) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
      refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      dsimp only
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsub_pos : (0 : ℝ) < semiringSubrank (a ^ n) :=
        Nat.cast_pos.mpr (one_le_semiringSubrank_pow ha n)
      have hle : (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ ≤ (semiringRank a : ℝ) := by
        have hb := bddAbove_semiringSubrank_rpow a
        have h1 : (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ ≤ asymptoticSemiringSubrank a := by
          rw [asymptoticSemiringSubrank_def]
          exact le_csSup hb ⟨n, hn, rfl⟩
        have h2 : asymptoticSemiringSubrank a ≤ (semiringRank a : ℝ) := by
          rw [asymptoticSemiringSubrank_def]
          refine csSup_le ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
          rintro _ ⟨m, hm, rfl⟩
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          have hpow : a ^ m ≤ ((semiringRank a ^ m : ℕ) : S) := by
            simpa [Nat.cast_pow] using
              IsStrassenPreorder.pow_le_pow_left (le_semiringRank_natCast a) m
          have hqm : (semiringSubrank (a ^ m) : ℝ) ≤ (semiringRank a : ℝ) ^ m := by
            exact_mod_cast (semiringSubrank_le_semiringRank (a ^ m)).trans
              (semiringRank_le_iff.mpr hpow)
          calc
            (semiringSubrank (a ^ m) : ℝ) ^ (m : ℝ)⁻¹
                ≤ ((semiringRank a : ℝ) ^ m) ^ (m : ℝ)⁻¹ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hqm (inv_nonneg.mpr hm_pos.le)
            _ = (semiringRank a : ℝ) := by
              rw [← Real.rpow_natCast (semiringRank a : ℝ) m,
                ← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
        exact h1.trans h2
      have hrk_pos : (0 : ℝ) < semiringRank a :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (one_le_semiringSubrank_pow ha 1)
          (by simpa using semiringSubrank_le_semiringRank a))
      rw [Real.inv_rpow hsub_pos.le]
      exact (inv_le_inv₀ hrk_pos (Real.rpow_pos_of_pos hsub_pos _)).mpr hle
    have hrk_pos : (0 : ℝ) < semiringRank a :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (one_le_semiringSubrank_pow ha 1)
        (by simpa using semiringSubrank_le_semiringRank a))
    exact lt_of_lt_of_le (inv_pos.mpr hrk_pos) hbdd_pos
  have heq_lim : hsub.lim⁻¹ = asymptoticSemiringSubrank a := by
    have hbdd_sub : (0 : ℝ) < asymptoticSemiringSubrank a :=
      lt_of_lt_of_le zero_lt_one (one_le_asymptoticSemiringSubrank ha)
    have h_le1 : hsub.lim⁻¹ ≤ asymptoticSemiringSubrank a := by
      have h1 : (asymptoticSemiringSubrank a)⁻¹ ≤ hsub.lim := by
        refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
        rintro _ ⟨n, hn, rfl⟩
        dsimp only
        rw [hinv_eq]
        have hpos_q : 0 < (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ :=
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr (one_le_semiringSubrank_pow ha n)) _
        exact (inv_le_inv₀ hbdd_sub hpos_q).mpr
          (rpow_le_asymptoticSemiringSubrank a (Nat.pos_iff_ne_zero.mp hn))
      exact (inv_le_iff_one_le_mul₀ hpos_lim).mpr <| by
        have hmul := mul_le_mul_of_nonneg_left h1 hbdd_sub.le
        rwa [mul_inv_cancel₀ hbdd_sub.ne'] at hmul
    have h_le2 : asymptoticSemiringSubrank a ≤ hsub.lim⁻¹ := by
      rw [asymptoticSemiringSubrank_def]
      refine csSup_le ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      have hpos_q : 0 < (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (one_le_semiringSubrank_pow ha n)) _
      have hlimb : hsub.lim ≤ ((semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹)⁻¹ := by
        rw [← hinv_eq]
        exact hsub.lim_le_rpow (fun k ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
          (Nat.pos_iff_ne_zero.mp hn)
      exact (le_inv_of_le_inv₀ hpos_lim hlimb)
    exact le_antisymm h_le1 h_le2
  rw [← heq_lim]
  have hlim_inv := hlim.inv₀ hpos_lim.ne'
  refine hlim_inv.congr fun n ↦ ?_
  rw [hinv_eq, inv_inv]

/-- Every spectral point `φ ∈ X(S, ≤)` satisfies `φ a ≤ R̃(a)`. -/
theorem coe_asymptoticSpectrum_le_asymptoticSemiringRank (φ : AsymptoticSpectrum S) (a : S) :
    (φ a : ℝ) ≤ asymptoticSemiringRank a := by
  rw [asymptoticSemiringRank_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (φ a : ℝ) ^ n ≤ (semiringRank (a ^ n) : ℝ) := by
    have hφpow : φ (a ^ n) ≤ (semiringRank (a ^ n) : NNReal) := by
      simpa using φ.mono (le_semiringRank_natCast (a ^ n))
    have hcoe : ((φ a : ℝ) ^ n) = ((φ (a ^ n) : NNReal) : ℝ) := by
      simp [AsymptoticSpectrum.map_pow]
    rw [hcoe]
    exact_mod_cast hφpow
  have hnonneg : (0 : ℝ) ≤ (φ a : ℝ) := φ.toRealHom_nonneg a
  calc
    (φ a : ℝ) = ((φ a : ℝ) ^ n) ^ (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast (φ a : ℝ) n, ← Real.rpow_mul hnonneg,
        mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    _ ≤ (semiringRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (pow_nonneg hnonneg n) hpow (inv_nonneg.mpr hn_pos.le)

/-- Every spectral point `φ ∈ X(S, ≤)` satisfies `Q̃(a) ≤ φ a`. -/
theorem asymptoticSemiringSubrank_le_coe_asymptoticSpectrum (φ : AsymptoticSpectrum S) (a : S) :
    asymptoticSemiringSubrank a ≤ (φ a : ℝ) := by
  rw [asymptoticSemiringSubrank_def]
  refine csSup_le ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (semiringSubrank (a ^ n) : ℝ) ≤ (φ a : ℝ) ^ n := by
    have hφpow : (semiringSubrank (a ^ n) : NNReal) ≤ φ (a ^ n) := by
      simpa using φ.mono (semiringSubrank_natCast_le (a ^ n))
    have hcoe : ((φ a : ℝ) ^ n) = ((φ (a ^ n) : NNReal) : ℝ) := by
      simp [AsymptoticSpectrum.map_pow]
    rw [hcoe]
    exact_mod_cast hφpow
  have hnonneg : (0 : ℝ) ≤ (φ a : ℝ) := φ.toRealHom_nonneg a
  calc
    (semiringSubrank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹
        ≤ ((φ a : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hpow (inv_nonneg.mpr hn_pos.le)
    _ = (φ a : ℝ) := by
      rw [← Real.rpow_natCast (φ a : ℝ) n, ← Real.rpow_mul hnonneg,
        mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

/-- When the asymptotic spectrum is nonempty, `Q̃(a) ≤ R̃(a)` for every `a : S`. -/
theorem asymptoticSemiringSubrank_le_asymptoticSemiringRank
    (hspec : Nonempty (AsymptoticSpectrum S)) (a : S) :
    asymptoticSemiringSubrank a ≤ asymptoticSemiringRank a := by
  obtain ⟨φ⟩ := hspec
  exact (asymptoticSemiringSubrank_le_coe_asymptoticSpectrum φ a).trans
    (coe_asymptoticSpectrum_le_asymptoticSemiringRank φ a)

end Strassen

end RankSubrank

end Order
