module

public import PaperLib.Algebra.Lie.FilippovAlgebra.Basic
public import PaperLib.Algebra.Lie.NambuPoisson.Lie3
public import PaperLib.Algebra.TransposedPoisson.ThreeLie
public import PaperLib.Geometry.Lie.ComplexProduct
public import TauCeti.LinearAlgebra.Alternating.Derivation

import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.FinCases

/-!
# Filippov $n$-Lie Brackets, Alternating Derivations, and Low-Arity Bridges

Reusable theory of Filippov $n$-Lie brackets and $n$-ary derivations over an arbitrary commutative
ring `R` on Mathlib's bundled alternating multilinear maps `L [⋀^Fin (n + 1)]→ₗ[R] L`:

1. **$n$-Lie derivations (`AlternatingMap.IsNLieDerivation`)**: `D : L →ₗ[R] L` satisfying
   `D (μ x) = ∑ i, μ (Function.update x i (D (x i)))`, characterized via
   `TauCeti`'s `LinearMap.alternatingDerivation`.
2. **Filippov $n$-Lie brackets (`AlternatingMap.IsNLieBracket`)**: alternating `(n + 1)`-ary
   brackets satisfying the Filippov fundamental identity, proved equivalent to every right-adjoint
   endomorphism `a ↦ μ (Fin.cons a x)` being an `(n + 1)`-Lie derivation, and bridged to
   `Algebra.FilippovAlgebra`.
3. **Low-arity bridges**: equivalences with `LinearMap.IsLieBracket` at arity `2` (`Fin 2`) and
   with `AlternatingMap.IsThreeLieBracket` and `PaperLib.IsLie3Algebra` at arity `3` (`Fin 3`),
   together with the canonical nontrivial `Fin 3` witness `AlternatingMap.modelBracketA3`.

## Main declarations

* `AlternatingMap.IsNLieDerivation`, `AlternatingMap.isNLieDerivation_iff_compAlternatingMap_eq`
* `AlternatingMap.rightAdjoint`, `AlternatingMap.IsNLieBracket`
* `AlternatingMap.isNLieBracket_iff_forall_isNLieDerivation`
* `Algebra.FilippovAlgebra.isDerivation_iff_isNLieDerivation`,
  `Algebra.FilippovAlgebra.isNLieBracket_bracket`,
  `AlternatingMap.IsNLieBracket.toFilippovAlgebra`,
  `AlternatingMap.IsNLieBracket.toFilippovAlgebra_bracket`,
  `AlternatingMap.isNLieBracket_iff_snoc`
* `AlternatingMap.toBilinear`, `AlternatingMap.ofSkewBilinear`,
  `AlternatingMap.isNLieBracket_iff_isLieBracket`
* `Lie3Algebra.isNLieBracket_alternatingMap`, `AlternatingMap.IsNLieBracket.toIsLie3Algebra`,
  `AlternatingMap.isNLieBracket_iff_isThreeLieBracket`,
  `AlternatingMap.isNLieBracket_modelBracketA3`

## References

* Junyuan Huang, Xueqing Chen, Zhiqi Chen, Ming Ding, *On a conjecture of transposed Poisson
  $n$-Lie algebras*, arXiv:2312.04010 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace AlternatingMap

section Derivations

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- An `R`-linear endomorphism `D : L →ₗ[R] L` is an *$n$-Lie derivation* of an alternating map
`μ : L [⋀^Fin n]→ₗ[R] L` if `D (μ x) = ∑ i, μ (Function.update x i (D (x i)))`. -/
@[expose] def IsNLieDerivation {n : ℕ} (μ : L [⋀^Fin n]→ₗ[R] L) (D : L →ₗ[R] L) : Prop :=
  ∀ x : Fin n → L, D (μ x) = ∑ i : Fin n, μ (Function.update x i (D (x i)))

/-- Definitional unfolding of `AlternatingMap.IsNLieDerivation`. -/
theorem isNLieDerivation_def {n : ℕ} (μ : L [⋀^Fin n]→ₗ[R] L) (D : L →ₗ[R] L) :
    μ.IsNLieDerivation D =
      ∀ x : Fin n → L, D (μ x) = ∑ i : Fin n, μ (Function.update x i (D (x i))) :=
  rfl

/-- Characterization of `AlternatingMap.IsNLieDerivation`. -/
@[simp, grind =] theorem isNLieDerivation_iff {n : ℕ} {μ : L [⋀^Fin n]→ₗ[R] L}
    {D : L →ₗ[R] L} :
    μ.IsNLieDerivation D ↔
      ∀ x : Fin n → L, D (μ x) = ∑ i : Fin n, μ (Function.update x i (D (x i))) :=
  Iff.rfl

/-- Elimination rule for `AlternatingMap.IsNLieDerivation`. -/
theorem IsNLieDerivation.map_apply {n : ℕ} {μ : L [⋀^Fin n]→ₗ[R] L} {D : L →ₗ[R] L}
    (hD : μ.IsNLieDerivation D) (x : Fin n → L) :
    D (μ x) = ∑ i : Fin n, μ (Function.update x i (D (x i))) :=
  hD x

/-- An endomorphism `D` is an `n`-Lie derivation of `μ` iff `D ∘ₗ μ = D.alternatingDerivation μ`.
-/
theorem isNLieDerivation_iff_compAlternatingMap_eq {n : ℕ} (μ : L [⋀^Fin n]→ₗ[R] L)
    (D : L →ₗ[R] L) :
    μ.IsNLieDerivation D ↔ D.compAlternatingMap μ = D.alternatingDerivation μ := by
  simp only [isNLieDerivation_iff, DFunLike.ext_iff, LinearMap.compAlternatingMap_apply,
    LinearMap.alternatingDerivation_apply]

/-- The zero endomorphism is an `n`-Lie derivation of every alternating map. -/
theorem isNLieDerivation_zero {n : ℕ} (μ : L [⋀^Fin n]→ₗ[R] L) : μ.IsNLieDerivation 0 := by
  intro x
  simp only [LinearMap.zero_apply]
  symm
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  calc
    μ (Function.update x i (0 : L)) =
        μ (Function.update (Function.update x i (0 : L)) i ((0 : R) • (0 : L))) := by
      simp [Function.update_idem]
    _ = (0 : R) • μ (Function.update (Function.update x i (0 : L)) i (0 : L)) :=
      μ.map_update_smul _ _ _ _
    _ = 0 := zero_smul R _

/-- The sum of two `n`-Lie derivations of `μ` is an `n`-Lie derivation of `μ`. -/
theorem IsNLieDerivation.add {n : ℕ} {μ : L [⋀^Fin n]→ₗ[R] L} {D₁ D₂ : L →ₗ[R] L}
    (h₁ : μ.IsNLieDerivation D₁) (h₂ : μ.IsNLieDerivation D₂) :
    μ.IsNLieDerivation (D₁ + D₂) := by
  intro x
  simp only [LinearMap.add_apply, h₁ x, h₂ x, map_update_add, Finset.sum_add_distrib]

/-- Scalar multiples of an `n`-Lie derivation of `μ` remain `n`-Lie derivations of `μ`. -/
theorem IsNLieDerivation.smul {n : ℕ} {μ : L [⋀^Fin n]→ₗ[R] L} {D : L →ₗ[R] L}
    (hD : μ.IsNLieDerivation D) (r : R) : μ.IsNLieDerivation (r • D) := by
  intro x
  simp only [LinearMap.smul_apply, hD x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (μ.map_update_smul x i r (D (x i))).symm

/-- Every endomorphism `D` is an `n`-Lie derivation of the zero alternating map. -/
theorem isNLieDerivation_zero_bracket {n : ℕ} (D : L →ₗ[R] L) :
    (0 : L [⋀^Fin n]→ₗ[R] L).IsNLieDerivation D := by
  intro x; simp

/-- If `D` is an `n`-Lie derivation of `μ₁` and `μ₂`, it is an `n`-Lie derivation of `μ₁ + μ₂`. -/
theorem IsNLieDerivation.add_bracket {n : ℕ} {μ₁ μ₂ : L [⋀^Fin n]→ₗ[R] L} {D : L →ₗ[R] L}
    (h₁ : μ₁.IsNLieDerivation D) (h₂ : μ₂.IsNLieDerivation D) :
    (μ₁ + μ₂).IsNLieDerivation D := by
  intro x
  simp only [add_apply, map_add, h₁ x, h₂ x, Finset.sum_add_distrib]

/-- If `D` is an `n`-Lie derivation of `μ`, it is an `n`-Lie derivation of `r • μ`. -/
theorem IsNLieDerivation.smul_bracket {n : ℕ} {μ : L [⋀^Fin n]→ₗ[R] L} {D : L →ₗ[R] L}
    (hD : μ.IsNLieDerivation D) (r : R) : (r • μ).IsNLieDerivation D := by
  intro x
  simp only [smul_apply, map_smul, hD x, Finset.smul_sum]

end Derivations

section Filippov

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The right-adjoint endomorphism `a ↦ μ (Fin.cons a x)` attached to an `(n + 1)`-ary
alternating map `μ` and an `n`-tuple `x : Fin n → L`. -/
@[expose] def rightAdjoint {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (x : Fin n → L) : L →ₗ[R] L where
  toFun a := μ (Fin.cons a x)
  map_add' a b := by
    have h := μ.map_update_add (Fin.cons 0 x) 0 a b
    simpa only [Fin.update_cons_zero] using h
  map_smul' r a := by
    have h := μ.map_update_smul (Fin.cons 0 x) 0 r a
    simpa only [Fin.update_cons_zero, RingHom.id_apply] using h

/-- Definitional unfolding of `AlternatingMap.rightAdjoint`. -/
theorem rightAdjoint_def {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (x : Fin n → L) (a : L) :
    μ.rightAdjoint x a = μ (Fin.cons a x) :=
  rfl

/-- Pointwise evaluation `μ.rightAdjoint x a = μ (Fin.cons a x)`. -/
@[simp, grind =] theorem rightAdjoint_apply {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L)
    (x : Fin n → L) (a : L) : μ.rightAdjoint x a = μ (Fin.cons a x) :=
  rfl

/-- An alternating `(n + 1)`-ary map `μ : L [⋀^Fin (n + 1)]→ₗ[R] L` is a *Filippov `(n + 1)`-Lie
bracket* if it satisfies the Filippov fundamental identity:
`μ (Fin.cons (μ y) x) = ∑ i, (-1) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x)) (i.removeNth y))`.
-/
@[expose] def IsNLieBracket {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) : Prop :=
  ∀ (y : Fin (n + 1) → L) (x : Fin n → L),
    μ (Fin.cons (μ y) x) =
      ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x)) (i.removeNth y))

/-- Definitional unfolding of `AlternatingMap.IsNLieBracket`. -/
theorem isNLieBracket_def {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) :
    μ.IsNLieBracket =
      ∀ (y : Fin (n + 1) → L) (x : Fin n → L),
        μ (Fin.cons (μ y) x) =
          ∑ i : Fin (n + 1),
            (-1) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x)) (i.removeNth y)) :=
  rfl

/-- Characterization of `AlternatingMap.IsNLieBracket`. -/
@[simp, grind =] theorem isNLieBracket_iff {n : ℕ} {μ : L [⋀^Fin (n + 1)]→ₗ[R] L} :
    μ.IsNLieBracket ↔
      ∀ (y : Fin (n + 1) → L) (x : Fin n → L),
        μ (Fin.cons (μ y) x) =
          ∑ i : Fin (n + 1),
            (-1) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x)) (i.removeNth y)) :=
  Iff.rfl

/-- The Filippov fundamental identity for a Filippov `(n + 1)`-Lie bracket `μ`. -/
theorem IsNLieBracket.filippov {n : ℕ} {μ : L [⋀^Fin (n + 1)]→ₗ[R] L} (hμ : μ.IsNLieBracket)
    (y : Fin (n + 1) → L) (x : Fin n → L) :
    μ (Fin.cons (μ y) x) =
      ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x)) (i.removeNth y)) :=
  hμ y x

/-- The zero alternating map is a Filippov `(n + 1)`-Lie bracket. -/
theorem isNLieBracket_zero {n : ℕ} : (0 : L [⋀^Fin (n + 1)]→ₗ[R] L).IsNLieBracket := by
  intro y x; simp

private lemma neg_one_pow_smul_cons_removeNth {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L)
    (i : Fin (n + 1)) (a : L) (y : Fin (n + 1) → L) :
    (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons a (i.removeNth y)) = μ (Function.update y i a) := by
  have h := μ.neg_one_pow_smul_map_insertNth i a (i.removeNth y)
  have hcons : Matrix.vecCons a (i.removeNth y) = Fin.cons a (i.removeNth y) := rfl
  rw [hcons, Fin.insertNth_removeNth] at h
  calc
    (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons a (i.removeNth y))
        = (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ (i : ℕ) • μ (Function.update y i a)) := by rw [h]
    _ = (((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (i : ℕ))) • μ (Function.update y i a) :=
        smul_smul ((-1 : ℤ) ^ (i : ℕ)) ((-1 : ℤ) ^ (i : ℕ)) _
    _ = μ (Function.update y i a) := by
        rw [← pow_add, Even.neg_one_pow ⟨i, rfl⟩, one_smul]

/-- An alternating map `μ : L [⋀^Fin (n + 1)]→ₗ[R] L` is a Filippov `(n + 1)`-Lie bracket if and
only if every right-adjoint operator `μ.rightAdjoint x` is an `(n + 1)`-Lie derivation of `μ`. -/
theorem isNLieBracket_iff_forall_isNLieDerivation {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) :
    μ.IsNLieBracket ↔ ∀ x : Fin n → L, μ.IsNLieDerivation (μ.rightAdjoint x) := by
  constructor
  · intro hμ x y
    rw [rightAdjoint_apply, hμ y x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact neg_one_pow_smul_cons_removeNth μ i (μ (Fin.cons (y i) x)) y
  · intro h y x
    rw [← rightAdjoint_apply μ x (μ y), h x y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (neg_one_pow_smul_cons_removeNth μ i (μ (Fin.cons (y i) x)) y).symm

/-- Every right-adjoint operator `μ.rightAdjoint x` of a Filippov `(n + 1)`-Lie bracket `μ` is an
`(n + 1)`-Lie derivation of `μ`. -/
theorem IsNLieBracket.isNLieDerivation_rightAdjoint {n : ℕ} {μ : L [⋀^Fin (n + 1)]→ₗ[R] L}
    (hμ : μ.IsNLieBracket) (x : Fin n → L) : μ.IsNLieDerivation (μ.rightAdjoint x) :=
  (isNLieBracket_iff_forall_isNLieDerivation μ).mp hμ x

end Filippov

section FilippovAlgebraBridge

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Construct an `Algebra.FilippovAlgebra R (m + 1) L` from an alternating bracket satisfying
`AlternatingMap.IsNLieBracket`. -/
@[expose, instance_reducible]
def IsNLieBracket.toFilippovAlgebra {m : ℕ} {μ : L [⋀^Fin (m + 1)]→ₗ[R] L}
    (hμ : μ.IsNLieBracket) : Algebra.FilippovAlgebra R (m + 1) L where
  bracket := μ
  filippov_top x y k := by
    have hder := hμ.isNLieDerivation_rightAdjoint (k.removeNth x) y
    rw [rightAdjoint_apply] at hder
    rw [← neg_one_pow_smul_cons_removeNth μ k (μ y) x, hder, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul R, ← μ.map_update_smul, Int.cast_smul_eq_zsmul,
      rightAdjoint_apply, neg_one_pow_smul_cons_removeNth]

/-- The bracket of `hμ.toFilippovAlgebra` equals `μ`. -/
@[simp] theorem IsNLieBracket.toFilippovAlgebra_bracket {m : ℕ} {μ : L [⋀^Fin (m + 1)]→ₗ[R] L}
    (hμ : μ.IsNLieBracket) :
    @Algebra.FilippovAlgebra.bracket R (m + 1) L _ _ _ hμ.toFilippovAlgebra = μ :=
  rfl

end FilippovAlgebraBridge

section ArityTwoBridge

private lemma update_fin2_zero {L : Type*} (a b c : L) :
    Function.update ![a, b] 0 c = ![c, b] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin2_one {L : Type*} (a b c : L) :
    Function.update ![a, b] 1 c = ![a, c] := by
  ext i; fin_cases i <;> rfl

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- View an alternating binary map `μ : L [⋀^Fin 2]→ₗ[R] L` as an `R`-bilinear map
`(x, y) ↦ μ ![x, y]`. -/
@[expose] def toBilinear (μ : L [⋀^Fin 2]→ₗ[R] L) : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y ↦ μ ![x, y])
    (fun x₁ x₂ y ↦ by
      have h := μ.map_update_add ![0, y] 0 x₁ x₂
      rwa [update_fin2_zero, update_fin2_zero, update_fin2_zero] at h)
    (fun r x y ↦ by
      have h := μ.map_update_smul ![0, y] 0 r x
      rwa [update_fin2_zero, update_fin2_zero] at h)
    (fun x y₁ y₂ ↦ by
      have h := μ.map_update_add ![x, 0] 1 y₁ y₂
      rwa [update_fin2_one, update_fin2_one, update_fin2_one] at h)
    (fun r x y ↦ by
      have h := μ.map_update_smul ![x, 0] 1 r y
      rwa [update_fin2_one, update_fin2_one] at h)

/-- Definitional unfolding of `AlternatingMap.toBilinear`. -/
theorem toBilinear_def (μ : L [⋀^Fin 2]→ₗ[R] L) (x y : L) : μ.toBilinear x y = μ ![x, y] := rfl

/-- Pointwise evaluation `μ.toBilinear x y = μ ![x, y]`. -/
@[simp, grind =] theorem toBilinear_apply (μ : L [⋀^Fin 2]→ₗ[R] L) (x y : L) :
    μ.toBilinear x y = μ ![x, y] := rfl

/-- Vanishing on equal arguments for `μ.toBilinear`. -/
theorem toBilinear_self (μ : L [⋀^Fin 2]→ₗ[R] L) (x : L) : μ.toBilinear x x = 0 :=
  μ.map_eq_zero_of_eq ![x, x] (by simp) (by decide : (0 : Fin 2) ≠ 1)

/-- Skew-symmetry `μ.toBilinear x y = -μ.toBilinear y x`. -/
theorem toBilinear_skew (μ : L [⋀^Fin 2]→ₗ[R] L) (x y : L) :
    μ.toBilinear x y = -μ.toBilinear y x := by
  have h := μ.map_swap ![x, y] (by decide : (0 : Fin 2) ≠ 1)
  have hcomp : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    ext i; fin_cases i <;> simp
  rw [hcomp] at h
  exact eq_neg_of_add_eq_zero_left (by rw [toBilinear_apply, toBilinear_apply, h, add_neg_cancel])

/-- An alternating binary map `μ : L [⋀^Fin 2]→ₗ[R] L` is a Filippov `2`-Lie bracket if and only
if its underlying bilinear map `μ.toBilinear` is a Lie bracket in the sense of
`LinearMap.IsLieBracket`. -/
theorem isNLieBracket_iff_isLieBracket (μ : L [⋀^Fin 2]→ₗ[R] L) :
    μ.IsNLieBracket ↔ μ.toBilinear.IsLieBracket := by
  constructor
  · intro hμ
    rw [LinearMap.isLieBracket_iff]
    refine ⟨μ.toBilinear_self, fun x y z ↦ ?_⟩
    have h := hμ ![x, y] ![z]
    have hxy : Fin.cons (μ ![x, y]) ![z] = ![μ ![x, y], z] := by
      ext i; fin_cases i <;> rfl
    have hx : Fin.cons (μ (Fin.cons (![x, y] 0) ![z])) ((0 : Fin 2).removeNth ![x, y]) =
        ![μ ![x, z], y] := by
      ext i; fin_cases i <;> rfl
    have hy : Fin.cons (μ (Fin.cons (![x, y] 1) ![z])) ((1 : Fin 2).removeNth ![x, y]) =
        ![μ ![y, z], x] := by
      ext i; fin_cases i <;> rfl
    rw [Fin.sum_univ_two, hxy, hx, hy] at h
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul] at h
    change μ.toBilinear (μ.toBilinear x y) z =
      μ.toBilinear (μ.toBilinear x z) y + -μ.toBilinear (μ.toBilinear y z) x at h
    rw [μ.toBilinear_skew (μ.toBilinear x y) z, μ.toBilinear_skew (μ.toBilinear x z) y,
      μ.toBilinear_skew x z, map_neg, neg_neg, μ.toBilinear_skew (μ.toBilinear y z) x,
      neg_neg] at h
    have h' := congrArg Neg.neg h
    simp only [neg_neg, neg_add] at h'
    rw [h']
    abel
  · intro hLie y x
    rw [LinearMap.isLieBracket_iff] at hLie
    have hy : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
    have hx : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [hy, hx, Fin.sum_univ_two]
    have h0 : Fin.cons (μ ![y 0, y 1]) ![x 0] = ![μ ![y 0, y 1], x 0] := by
      ext i; fin_cases i <;> rfl
    have h1 : Fin.cons (μ (Fin.cons (![y 0, y 1] 0) ![x 0])) ((0 : Fin 2).removeNth ![y 0, y 1]) =
        ![μ ![y 0, x 0], y 1] := by
      ext i; fin_cases i <;> rfl
    have h2 : Fin.cons (μ (Fin.cons (![y 0, y 1] 1) ![x 0])) ((1 : Fin 2).removeNth ![y 0, y 1]) =
        ![μ ![y 1, x 0], y 0] := by
      ext i; fin_cases i <;> rfl
    rw [h0, h1, h2]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
    change μ.toBilinear (μ.toBilinear (y 0) (y 1)) (x 0) =
      μ.toBilinear (μ.toBilinear (y 0) (x 0)) (y 1) +
        -μ.toBilinear (μ.toBilinear (y 1) (x 0)) (y 0)
    have hjac := hLie.2 (x 0) (y 0) (y 1)
    rw [μ.toBilinear_skew (μ.toBilinear (y 0) (y 1)) (x 0),
      μ.toBilinear_skew (μ.toBilinear (y 0) (x 0)) (y 1),
      μ.toBilinear_skew (y 0) (x 0), map_neg,
      μ.toBilinear_skew (μ.toBilinear (y 1) (x 0)) (y 0), neg_neg]
    have hneg : -(μ.toBilinear (x 0) (μ.toBilinear (y 0) (y 1)) +
        μ.toBilinear (y 0) (μ.toBilinear (y 1) (x 0)) +
        μ.toBilinear (y 1) (μ.toBilinear (x 0) (y 0))) = 0 := by rw [hjac, neg_zero]
    exact eq_of_sub_eq_zero (by rw [← hneg]; abel)

/-- Construct an alternating binary map from an `R`-bilinear skew-symmetric map. -/
@[expose] def ofSkewBilinear (B : L →ₗ[R] L →ₗ[R] L) (hself : ∀ x : L, B x x = 0) :
    L [⋀^Fin 2]→ₗ[R] L where
  toFun v := B (v 0) (v 1)
  map_update_add' m i x y := by
    cases Subsingleton.elim ‹DecidableEq (Fin 2)› (instDecidableEqFin 2)
    fin_cases i <;> simp
  map_update_smul' m i r x := by
    cases Subsingleton.elim ‹DecidableEq (Fin 2)› (instDecidableEqFin 2)
    fin_cases i <;> simp
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change B (v 0) (v 1) = 0; change v 0 = v 1 at hv; rw [hv]; exact hself (v 1)
    · change B (v 0) (v 1) = 0; change v 1 = v 0 at hv; rw [hv]; exact hself (v 0)
    · exact absurd rfl hij

/-- Definitional unfolding of `AlternatingMap.ofSkewBilinear`. -/
theorem ofSkewBilinear_def (B : L →ₗ[R] L →ₗ[R] L) (hself : ∀ x : L, B x x = 0) (v : Fin 2 → L) :
    ofSkewBilinear B hself v = B (v 0) (v 1) := rfl

/-- Pointwise evaluation `(ofSkewBilinear B hself) v = B (v 0) (v 1)`. -/
@[simp, grind =] theorem ofSkewBilinear_apply (B : L →ₗ[R] L →ₗ[R] L)
    (hself : ∀ x : L, B x x = 0) (v : Fin 2 → L) :
    ofSkewBilinear B hself v = B (v 0) (v 1) := rfl

/-- Converting `ofSkewBilinear B hself` back via `toBilinear` recovers `B`. -/
@[simp] theorem toBilinear_ofSkewBilinear (B : L →ₗ[R] L →ₗ[R] L)
    (hself : ∀ x : L, B x x = 0) :
    (ofSkewBilinear B hself).toBilinear = B :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

end ArityTwoBridge

section ArityThreeBridge

private lemma fin3_swap_last_two {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (μ : L [⋀^Fin 3]→ₗ[R] L) (a b c : L) : μ ![a, c, b] = -μ ![a, b, c] := by
  have hs := μ.map_swap ![a, b, c] (by decide : (1 : Fin 3) ≠ 2)
  have hc : ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rwa [hc] at hs

/-- An alternating ternary map `μ : L [⋀^Fin 3]→ₗ[R] L` is a Filippov `3`-Lie bracket
(`AlternatingMap.IsNLieBracket`) if and only if it satisfies `AlternatingMap.IsThreeLieBracket`. -/
theorem isNLieBracket_iff_isThreeLieBracket {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (μ : L [⋀^Fin 3]→ₗ[R] L) :
    μ.IsNLieBracket ↔ μ.IsThreeLieBracket := by
  constructor
  · intro hμ a₁ a₂ a₃ b c
    have h := hμ ![a₁, a₂, a₃] ![b, c]
    rw [Fin.sum_univ_three] at h
    have hc : Fin.cons (μ ![a₁, a₂, a₃]) ![b, c] = ![μ ![a₁, a₂, a₃], b, c] := by
      ext i; fin_cases i <;> rfl
    have h0 : Fin.cons (μ (Fin.cons (![a₁, a₂, a₃] 0) ![b, c]))
        ((0 : Fin 3).removeNth ![a₁, a₂, a₃]) = ![μ ![a₁, b, c], a₂, a₃] := by
      ext i; fin_cases i <;> rfl
    have h1 : Fin.cons (μ (Fin.cons (![a₁, a₂, a₃] 1) ![b, c]))
        ((1 : Fin 3).removeNth ![a₁, a₂, a₃]) = ![μ ![a₂, b, c], a₁, a₃] := by
      ext i; fin_cases i <;> rfl
    have h2 : Fin.cons (μ (Fin.cons (![a₁, a₂, a₃] 2) ![b, c]))
        ((2 : Fin 3).removeNth ![a₁, a₂, a₃]) = ![μ ![a₃, b, c], a₁, a₂] := by
      ext i; fin_cases i <;> rfl
    rw [hc, h0, h1, h2] at h
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Fin.val_two, Even.neg_one_pow (⟨1, rfl⟩ : Even 2)] at h
    rw [fin3_swap_last_two μ (μ ![a₂, b, c]) a₁ a₃, h]
  · intro h3 y x
    have hy : y = ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hy, hx, Fin.sum_univ_three]
    have hc : Fin.cons (μ ![y 0, y 1, y 2]) ![x 0, x 1] = ![μ ![y 0, y 1, y 2], x 0, x 1] := by
      ext i; fin_cases i <;> rfl
    have h0 : Fin.cons (μ (Fin.cons (![y 0, y 1, y 2] 0) ![x 0, x 1]))
        ((0 : Fin 3).removeNth ![y 0, y 1, y 2]) = ![μ ![y 0, x 0, x 1], y 1, y 2] := by
      ext i; fin_cases i <;> rfl
    have h1 : Fin.cons (μ (Fin.cons (![y 0, y 1, y 2] 1) ![x 0, x 1]))
        ((1 : Fin 3).removeNth ![y 0, y 1, y 2]) = ![μ ![y 1, x 0, x 1], y 0, y 2] := by
      ext i; fin_cases i <;> rfl
    have h2 : Fin.cons (μ (Fin.cons (![y 0, y 1, y 2] 2) ![x 0, x 1]))
        ((2 : Fin 3).removeNth ![y 0, y 1, y 2]) = ![μ ![y 2, x 0, x 1], y 0, y 1] := by
      ext i; fin_cases i <;> rfl
    rw [hc, h0, h1, h2]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Fin.val_two, Even.neg_one_pow (⟨1, rfl⟩ : Even 2)]
    rw [h3 (y 0) (y 1) (y 2) (x 0) (x 1),
      fin3_swap_last_two μ (μ ![y 1, x 0, x 1]) (y 0) (y 2)]

open PaperLib in
/-- Any Filippov `3`-Lie bracket `μ : L [⋀^Fin 3]→ₗ[R] L` equips `L` with a
`PaperLib.IsLie3Algebra R L` structure for the induced ternary bracket
`fun a b c ↦ μ ![a, b, c]`. -/
theorem IsNLieBracket.toIsLie3Algebra {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {μ : L [⋀^Fin 3]→ₗ[R] L} (hμ : μ.IsNLieBracket) :
    @IsLie3Algebra R L _ _ _ ⟨fun a b c ↦ μ ![a, b, c]⟩ :=
  let _ : Algebra.FilippovAlgebra R 3 L := hμ.toFilippovAlgebra
  @Algebra.FilippovAlgebra.toIsLie3Algebra R L _ _ _ hμ.toFilippovAlgebra
    ⟨fun a b c ↦ μ ![a, b, c]⟩ fun _ _ _ ↦ rfl

/-- The canonical nontrivial `3`-Lie algebra `AlternatingMap.modelBracketA3 R` on `Fin 3 → R`
satisfies `AlternatingMap.IsNLieBracket` over any commutative ring `R`. -/
theorem isNLieBracket_modelBracketA3 (R : Type*) [CommRing R] :
    (modelBracketA3 R).IsNLieBracket :=
  (isNLieBracket_iff_isThreeLieBracket (modelBracketA3 R)).mpr (isThreeLieBracket_modelBracketA3 R)

end ArityThreeBridge

end AlternatingMap

section FilippovAlgebraBridge

namespace Algebra.FilippovAlgebra

/-- Every Filippov `n`-Lie algebra derivation (`Algebra.FilippovAlgebra.IsDerivation`) is
equivalent to an alternating `n`-Lie derivation (`AlternatingMap.IsNLieDerivation`) of its
bracket. -/
theorem isDerivation_iff_isNLieDerivation {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {n : ℕ} [FilippovAlgebra R n L] (D : L →ₗ[R] L) :
    IsDerivation R n D ↔ (bracket R (n := n)).IsNLieDerivation D :=
  Iff.rfl

/-- The `(m + 1)`-ary bracket of any `Algebra.FilippovAlgebra R (m + 1) L` satisfies
`AlternatingMap.IsNLieBracket`. -/
theorem isNLieBracket_bracket (R : Type*) {m : ℕ} (L : Type*) [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R (m + 1) L] :
    (bracket R (n := m + 1) (L := L)).IsNLieBracket := by
  rw [AlternatingMap.isNLieBracket_iff_forall_isNLieDerivation]
  intro x y
  simpa only [AlternatingMap.rightAdjoint_apply, Fin.update_cons_zero] using
    filippov R (Fin.cons 0 x) y 0

end Algebra.FilippovAlgebra

/-- An alternating `(m + 1)`-ary map `μ : L [⋀^Fin (m + 1)]→ₗ[R] L` is a Filippov `(m + 1)`-Lie
bracket if and only if it satisfies the `Fin.snoc` Filippov identity. -/
theorem AlternatingMap.isNLieBracket_iff_snoc {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {m : ℕ} (μ : L [⋀^Fin (m + 1)]→ₗ[R] L) :
    μ.IsNLieBracket ↔
      ∀ (x : Fin m → L) (y : Fin (m + 1) → L),
        μ (Fin.snoc x (μ y)) =
          ∑ i : Fin (m + 1), μ (Function.update y i (μ (Fin.snoc x (y i)))) := by
  constructor
  · intro hμ x y
    let _ : Algebra.FilippovAlgebra R (m + 1) L := hμ.toFilippovAlgebra
    exact Algebra.FilippovAlgebra.bracket_snoc_bracket R x y
  · intro hsnoc
    let instFA : Algebra.FilippovAlgebra R (m + 1) L :=
      { bracket := μ
        filippov_top := fun x y k ↦ by
          rw [← μ.smul_map_snoc_removeNth k x (μ y), hsnoc (k.removeNth x) y, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← μ.map_update_smul, μ.smul_map_snoc_removeNth] }
    exact @Algebra.FilippovAlgebra.isNLieBracket_bracket R m L _ _ _ instFA

end FilippovAlgebraBridge

section Lie3AlgebraBridge

open PaperLib

/-- The bundled alternating `3`-form `PaperLib.Lie3Algebra.alternatingMap R L` of any Filippov
`3`-Lie `R`-algebra `L` satisfies `AlternatingMap.IsNLieBracket`. -/
theorem Lie3Algebra.isNLieBracket_alternatingMap (R L : Type*) [CommRing R] [AddCommGroup L]
    [Module R L] [TernaryBracket L] [IsLie3Algebra R L] :
    (Lie3Algebra.alternatingMap R L).IsNLieBracket :=
  @Algebra.FilippovAlgebra.isNLieBracket_bracket R 2 L _ _ _
    (Algebra.FilippovAlgebra.ofIsLie3Algebra R L)

end Lie3AlgebraBridge
