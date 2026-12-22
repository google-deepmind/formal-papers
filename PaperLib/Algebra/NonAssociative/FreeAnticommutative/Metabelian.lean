module

public import PaperLib.Algebra.NonAssociative.FreeAnticommutative.Ideal

/-!
# Metabelian Ideals and the Free Metabelian Anticommutative Algebra

This module develops the metabelian ideal (`PaperLib.NonAssocAlg.metabelianIdeal`) of a non-unital
non-associative `R`-algebra and the free metabelian anticommutative algebra
(`PaperLib.FreeMetabelianAnticommAlgebra R X`), including its universal property,
characteristic-free homogeneous $\mathbb{N}$-grading, exact power-ideal characterization,
endomorphism and automorphism descent from `PaperLib.FreeAnticommAlgebra R X`, and `[Nontrivial]`
generator and product non-degeneracy witnesses.

## Main declarations

- `PaperLib.NonAssocAlg.metabelianIdeal`, `PaperLib.NonAssocAlg.mul_mul_mem_metabelianIdeal`,
  `PaperLib.NonAssocAlg.isMetabelianAlg_quotient_metabelianIdeal`,
  `PaperLib.NonAssocAlg.metabelianIdeal_le_powIdeal_four`,
  `PaperLib.NonAssocAlg.map_mem_metabelianIdeal`, `PaperLib.NonAssocAlg.end_mem_metabelianIdeal`,
  `PaperLib.NonAssocAlg.aut_mem_metabelianIdeal`
- `PaperLib.FreeAnticommAlgebra.homogeneousProj_eq_zero_of_mem_metabelianIdeal`,
  `PaperLib.FreeAnticommAlgebra.descendMetabelianEnd`,
  `PaperLib.FreeAnticommAlgebra.descendMetabelianAut`
- `PaperLib.FreeMetabelianAnticommAlgebra`,
  `PaperLib.FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm`,
  `PaperLib.FreeMetabelianAnticommAlgebra.of`,
  `PaperLib.FreeMetabelianAnticommAlgebra.isAnticommutativeMul`,
  `PaperLib.FreeMetabelianAnticommAlgebra.isMetabelianAlg`,
  `PaperLib.FreeMetabelianAnticommAlgebra.lift`, `PaperLib.FreeMetabelianAnticommAlgebra.hom_ext`,
  `PaperLib.FreeMetabelianAnticommAlgebra.homogeneousProj`,
  `PaperLib.FreeMetabelianAnticommAlgebra.homogeneousSubmodule`,
  `PaperLib.FreeMetabelianAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero`,
  `PaperLib.FreeMetabelianAnticommAlgebra.of_ne_zero`,
  `PaperLib.FreeMetabelianAnticommAlgebra.of_mul_of_ne_zero`,
  `PaperLib.FreeMetabelianAnticommAlgebra.instNontrivial`

## References

* Ruslan Nauryzbaev, Ivan Shestakov, Ualbai Umirbaev, *Chein Automorphisms of Free Metabelian
  Anticommutative Algebras*, arXiv:2512.11688 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped NonUnitalAlgEquiv

/-! ### 1. Metabelian Ideal (`PaperLib.NonAssocAlg.metabelianIdeal`) -/

namespace NonAssocAlg
section MetabelianIdeal

variable (R B : Type*) [CommRing R] [NonUnitalNonAssocRing B] [Module R B]

/-- The metabelian ideal of a non-unital non-associative `R`-algebra `B`, generated as a two-sided
`R`-ideal by all double products `(a * b) * (c * d)`. -/
@[expose] def metabelianIdeal : NonAssocIdeal R B :=
  NonAssocIdeal.span R {x : B | ∃ a b c d : B, x = (a * b) * (c * d)}

theorem metabelianIdeal_def :
    metabelianIdeal R B =
      NonAssocIdeal.span R {x : B | ∃ a b c d : B, x = (a * b) * (c * d)} := rfl

variable {R B}

/-- Every double product `(a * b) * (c * d)` lies in `metabelianIdeal R B`. -/
theorem mul_mul_mem_metabelianIdeal (a b c d : B) :
    (a * b) * (c * d) ∈ metabelianIdeal R B := NonAssocIdeal.subset_span ⟨a, b, c, d, rfl⟩

variable (R B) in
/-- The quotient `B ⧸ metabelianIdeal R B` is a metabelian algebra. -/
theorem isMetabelianAlg_quotient_metabelianIdeal :
    _root_.NonAssocAlg.IsMetabelianAlg (B ⧸ metabelianIdeal R B) := by
  intro x y z w
  obtain ⟨a, rfl⟩ := NonAssocIdeal.Quotient.mk_surjective (metabelianIdeal R B) x
  obtain ⟨b, rfl⟩ := NonAssocIdeal.Quotient.mk_surjective (metabelianIdeal R B) y
  obtain ⟨c, rfl⟩ := NonAssocIdeal.Quotient.mk_surjective (metabelianIdeal R B) z
  obtain ⟨d, rfl⟩ := NonAssocIdeal.Quotient.mk_surjective (metabelianIdeal R B) w
  rw [← map_mul, ← map_mul, ← map_mul, NonAssocIdeal.Quotient.mk_eq_zero_iff]
  exact mul_mul_mem_metabelianIdeal a b c d

variable (R B) in
/-- The metabelian ideal is contained in the fourth power ideal `powIdeal R B 4`. -/
theorem metabelianIdeal_le_powIdeal_four : metabelianIdeal R B ≤ powIdeal R B 4 := by
  rw [metabelianIdeal_def, NonAssocIdeal.span_le]; rintro _ ⟨a, b, c, d, rfl⟩
  exact mul_mem_powIdeal (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
    (mul_mem_powIdeal (le_refl 1) (le_refl 1) (by simp) (by simp))
    (mul_mem_powIdeal (le_refl 1) (le_refl 1) (by simp) (by simp))

/-- Every non-unital `R`-algebra homomorphism maps `metabelianIdeal R B` into
`metabelianIdeal R C`. -/
theorem map_mem_metabelianIdeal {C : Type*} [NonUnitalNonAssocRing C] [Module R C]
    (f : B →ₙₐ[R] C) {x : B} (hx : x ∈ metabelianIdeal R B) :
    f x ∈ metabelianIdeal R C := by
  rw [← NonAssocIdeal.mem_comap]; revert x hx
  change metabelianIdeal R B ≤ NonAssocIdeal.comap f (metabelianIdeal R C)
  rw [metabelianIdeal_def, NonAssocIdeal.span_le]; rintro _ ⟨a, b, c, d, rfl⟩
  rw [SetLike.mem_coe, NonAssocIdeal.mem_comap, map_mul, map_mul, map_mul]
  exact mul_mul_mem_metabelianIdeal (f a) (f b) (f c) (f d)

/-- Every endomorphism `φ : B →ₙₐ[R] B` leaves `metabelianIdeal R B` invariant. -/
theorem end_mem_metabelianIdeal (φ : B →ₙₐ[R] B) {x : B} (hx : x ∈ metabelianIdeal R B) :
    φ x ∈ metabelianIdeal R B := map_mem_metabelianIdeal φ hx

/-- Every automorphism `φ : B ≃ₙₐ[R] B` leaves `metabelianIdeal R B` invariant. -/
theorem aut_mem_metabelianIdeal (φ : B ≃ₙₐ[R] B) {x : B} (hx : x ∈ metabelianIdeal R B) :
    φ x ∈ metabelianIdeal R B := map_mem_metabelianIdeal φ.toNonUnitalAlgHom hx

end MetabelianIdeal
end NonAssocAlg

namespace FreeAnticommAlgebra

/-- Every element of `metabelianIdeal R (FreeAnticommAlgebra R X)` has zero homogeneous projection
in all degrees `d ≤ 3`. -/
theorem homogeneousProj_eq_zero_of_mem_metabelianIdeal {R X : Type*} [CommRing R]
    {x : FreeAnticommAlgebra R X}
    (hx : x ∈ NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X)) {d : ℕ} (hd : d ≤ 3) :
    homogeneousProj R X d x = 0 :=
  (mem_powIdeal_iff_homogeneousProj_eq_zero (by omega : 1 ≤ 4) x).mp
    (NonAssocAlg.metabelianIdeal_le_powIdeal_four R (FreeAnticommAlgebra R X) hx) d (by omega)

end FreeAnticommAlgebra

/-! ### 2. Free Metabelian Anticommutative Algebra (`PaperLib.FreeMetabelianAnticommAlgebra`) -/

/-- The **free metabelian anticommutative algebra** `FreeMetabelianAnticommAlgebra R X` on
generators `X` over a commutative ring `R`, defined as the quotient of `FreeAnticommAlgebra R X`
by `NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X)`. -/
abbrev FreeMetabelianAnticommAlgebra (R X : Type*) [CommRing R] : Type _ :=
  FreeAnticommAlgebra R X ⧸ NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X)

namespace FreeMetabelianAnticommAlgebra

section CoreAPI
variable (R : Type*) [CommRing R] {X : Type*}

/-- Canonical quotient homomorphism from `FreeAnticommAlgebra R X` to
`FreeMetabelianAnticommAlgebra R X`. -/
@[expose] noncomputable def mkFromFreeAnticomm :
    FreeAnticommAlgebra R X →ₙₐ[R] FreeMetabelianAnticommAlgebra R X :=
  NonAssocIdeal.Quotient.mk (NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X))

theorem mkFromFreeAnticomm_def :
    (mkFromFreeAnticomm R : FreeAnticommAlgebra R X →ₙₐ[R] FreeMetabelianAnticommAlgebra R X) =
      NonAssocIdeal.Quotient.mk (NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X)) := rfl

/-- `mkFromFreeAnticomm R` is surjective. -/
theorem mkFromFreeAnticomm_surjective :
    Function.Surjective (mkFromFreeAnticomm R (X := X)) :=
  NonAssocIdeal.Quotient.mk_surjective _

/-- Canonical generator embedding `X → FreeMetabelianAnticommAlgebra R X`. -/
@[expose] noncomputable def of (x : X) : FreeMetabelianAnticommAlgebra R X :=
  mkFromFreeAnticomm R (FreeAnticommAlgebra.of R x)

theorem of_def (x : X) : of R x = mkFromFreeAnticomm R (FreeAnticommAlgebra.of R x) := rfl

variable (X) in
/-- Multiplication on `FreeMetabelianAnticommAlgebra R X` is anticommutative. -/
theorem isAnticommutativeMul :
    _root_.NonAssocAlg.IsAnticommutativeMul (FreeMetabelianAnticommAlgebra R X) := by
  intro a; obtain ⟨b, rfl⟩ := mkFromFreeAnticomm_surjective R a
  rw [← map_mul, FreeAnticommAlgebra.mul_self, map_zero]

@[simp, grind =]
theorem mul_self (a : FreeMetabelianAnticommAlgebra R X) : a * a = 0 :=
  isAnticommutativeMul R X a

theorem mul_add_swap (a b : FreeMetabelianAnticommAlgebra R X) : a * b + b * a = 0 :=
  (isAnticommutativeMul R X).mul_add_swap a b

theorem mul_swap (a b : FreeMetabelianAnticommAlgebra R X) : a * b = -(b * a) :=
  (isAnticommutativeMul R X).mul_swap a b

variable (X) in
/-- Multiplication on `FreeMetabelianAnticommAlgebra R X` is metabelian (`(a * b) * (c * d) = 0`).
-/
theorem isMetabelianAlg :
    _root_.NonAssocAlg.IsMetabelianAlg (FreeMetabelianAnticommAlgebra R X) :=
  NonAssocAlg.isMetabelianAlg_quotient_metabelianIdeal R (FreeAnticommAlgebra R X)

@[simp, grind =]
theorem mul_mul_eq_zero (a b c d : FreeMetabelianAnticommAlgebra R X) :
    (a * b) * (c * d) = 0 := isMetabelianAlg R X a b c d

section Lift
variable {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Universal equivalence lifting any map `X → A` into a metabelian anticommutative `R`-algebra `A`
to a unique non-unital `R`-algebra homomorphism `FreeMetabelianAnticommAlgebra R X →ₙₐ[R] A`. -/
@[expose] noncomputable def lift (hAnti : _root_.NonAssocAlg.IsAnticommutativeMul A)
    (hMet : _root_.NonAssocAlg.IsMetabelianAlg A) :
    (X → A) ≃ (FreeMetabelianAnticommAlgebra R X →ₙₐ[R] A) where
  toFun f :=
    NonAssocIdeal.Quotient.lift (NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X))
      (FreeAnticommAlgebra.lift R hAnti f)
      (by
        intro z hz; rw [← NonAssocIdeal.mem_ker]; revert z hz
        change NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X) ≤
          NonAssocIdeal.ker (FreeAnticommAlgebra.lift R hAnti f)
        rw [NonAssocAlg.metabelianIdeal_def, NonAssocIdeal.span_le]
        rintro _ ⟨a, b, c, d, rfl⟩
        change FreeAnticommAlgebra.lift R hAnti f ((a * b) * (c * d)) = 0
        rw [map_mul, map_mul, map_mul]; exact hMet _ _ _ _)
  invFun F := F ∘ of R
  left_inv f := funext fun x ↦ FreeAnticommAlgebra.lift_of_apply R hAnti f x
  right_inv F := by
    apply NonAssocIdeal.Quotient.nonUnitalAlgHom_ext; intro b
    have hcomp : FreeAnticommAlgebra.lift R hAnti (F ∘ of R) = F.comp (mkFromFreeAnticomm R) :=
      FreeAnticommAlgebra.hom_ext fun x ↦ FreeAnticommAlgebra.lift_of_apply R hAnti _ x
    exact DFunLike.congr_fun hcomp b

@[simp, grind =]
theorem lift_mkFromFreeAnticomm_apply (hAnti : _root_.NonAssocAlg.IsAnticommutativeMul A)
    (hMet : _root_.NonAssocAlg.IsMetabelianAlg A) (f : X → A) (b : FreeAnticommAlgebra R X) :
    lift R hAnti hMet f (mkFromFreeAnticomm R b) = FreeAnticommAlgebra.lift R hAnti f b := rfl

@[simp, grind =]
theorem lift_of_apply (hAnti : _root_.NonAssocAlg.IsAnticommutativeMul A)
    (hMet : _root_.NonAssocAlg.IsMetabelianAlg A) (f : X → A) (x : X) :
    lift R hAnti hMet f (of R x) = f x := FreeAnticommAlgebra.lift_of_apply R hAnti f x

@[simp, grind =]
theorem lift_symm_apply (hAnti : _root_.NonAssocAlg.IsAnticommutativeMul A)
    (hMet : _root_.NonAssocAlg.IsMetabelianAlg A)
    (F : FreeMetabelianAnticommAlgebra R X →ₙₐ[R] A) :
    (lift R hAnti hMet).symm F = F ∘ of R := rfl

variable {R} in
/-- Two non-unital `R`-algebra homomorphisms out of `FreeMetabelianAnticommAlgebra R X` are equal
when they agree on generators `of R x`. -/
@[ext 1100]
theorem hom_ext {B : Type*} [NonUnitalNonAssocRing B] [Module R B]
    {F₁ F₂ : FreeMetabelianAnticommAlgebra R X →ₙₐ[R] B}
    (h : ∀ x : X, F₁ (of R x) = F₂ (of R x)) : F₁ = F₂ := by
  apply NonAssocIdeal.Quotient.nonUnitalAlgHom_ext
  exact DFunLike.congr_fun
    (FreeAnticommAlgebra.hom_ext (F₁ := F₁.comp (mkFromFreeAnticomm R))
      (F₂ := F₂.comp (mkFromFreeAnticomm R)) h)

end Lift

end CoreAPI

/-! ### 3. Homogeneous Grading and Power-Ideal Characterization -/

section Grading
variable (R X : Type*) [CommRing R]

/-- `FreeAnticommAlgebra.homogeneousProj R X d` maps `metabelianIdeal` into itself because the
generating set of double products `(a * b) * (c * d)` is homogeneous under convolution. -/
theorem homogeneousProj_mem_metabelianIdeal (d : ℕ) {z : FreeAnticommAlgebra R X}
    (hz : z ∈ NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X)) :
    FreeAnticommAlgebra.homogeneousProj R X d z ∈
      NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X) := by
  have hall : ∀ y ∈ NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X),
      ∀ k : ℕ, FreeAnticommAlgebra.homogeneousProj R X k y ∈
        NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X) := by
    intro y hy
    refine NonAssocIdeal.span_induction
      (p := fun y _ ↦ ∀ k : ℕ, FreeAnticommAlgebra.homogeneousProj R X k y ∈
        NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X))
      ?_ (fun _ ↦ by simp) (fun _ _ _ _ hu hv k ↦ by rw [map_add]; exact add_mem (hu k) (hv k))
      (fun r _ _ hu k ↦ by rw [map_smul]; exact SMulMemClass.smul_mem r (hu k))
      (fun a _ _ hu k ↦ ?_) (fun _ b _ hu k ↦ ?_) hy
    · rintro _ ⟨a, b, c, d', rfl⟩ k
      rw [FreeAnticommAlgebra.homogeneousProj_mul]; refine sum_mem fun i _ ↦ ?_
      rw [FreeAnticommAlgebra.homogeneousProj_mul, FreeAnticommAlgebra.homogeneousProj_mul,
        Finset.sum_mul]; refine sum_mem fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact sum_mem fun _ _ ↦ NonAssocAlg.mul_mul_mem_metabelianIdeal _ _ _ _
    · rw [FreeAnticommAlgebra.homogeneousProj_mul]
      exact sum_mem fun i _ ↦ (NonAssocAlg.metabelianIdeal R _).mul_mem_left _ (hu (k - i))
    · rw [FreeAnticommAlgebra.homogeneousProj_mul]
      exact sum_mem fun i _ ↦ (NonAssocAlg.metabelianIdeal R _).mul_mem_right _ (hu i)
  exact hall z hz d

/-- Homogeneous degree-`d` `R`-linear projection on `FreeMetabelianAnticommAlgebra R X`, descended
from `FreeAnticommAlgebra.homogeneousProj R X d`. -/
@[expose] noncomputable def homogeneousProj (d : ℕ) :
    FreeMetabelianAnticommAlgebra R X →ₗ[R] FreeMetabelianAnticommAlgebra R X :=
  (NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X)).toSubmodule.mapQ
    (NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X)).toSubmodule
    (FreeAnticommAlgebra.homogeneousProj R X d)
    fun _ hz ↦ homogeneousProj_mem_metabelianIdeal R X d hz

/-- Homogeneous degree-`d` submodule of `FreeMetabelianAnticommAlgebra R X`. -/
@[expose] noncomputable def homogeneousSubmodule (d : ℕ) :
    Submodule R (FreeMetabelianAnticommAlgebra R X) :=
  LinearMap.range (homogeneousProj R X d)

@[simp, grind =]
theorem homogeneousProj_mkFromFreeAnticomm (d : ℕ) (b : FreeAnticommAlgebra R X) :
    homogeneousProj R X d (mkFromFreeAnticomm R b) =
      mkFromFreeAnticomm R (FreeAnticommAlgebra.homogeneousProj R X d b) := rfl

@[simp, grind =]
theorem homogeneousProj_zero : homogeneousProj R X 0 = 0 := by
  ext a; obtain ⟨b, rfl⟩ := mkFromFreeAnticomm_surjective R a
  change homogeneousProj R X 0 (mkFromFreeAnticomm R b) = 0
  rw [homogeneousProj_mkFromFreeAnticomm, FreeAnticommAlgebra.homogeneousProj_zero,
    LinearMap.zero_apply, map_zero]

variable {R X}

@[simp, grind =]
theorem homogeneousProj_idem (d : ℕ) (a : FreeMetabelianAnticommAlgebra R X) :
    homogeneousProj R X d (homogeneousProj R X d a) = homogeneousProj R X d a := by
  obtain ⟨b, rfl⟩ := mkFromFreeAnticomm_surjective R a
  rw [homogeneousProj_mkFromFreeAnticomm, homogeneousProj_mkFromFreeAnticomm,
    FreeAnticommAlgebra.homogeneousProj_idem]

theorem homogeneousProj_orthog {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂)
    (a : FreeMetabelianAnticommAlgebra R X) :
    homogeneousProj R X d₁ (homogeneousProj R X d₂ a) = 0 := by
  obtain ⟨b, rfl⟩ := mkFromFreeAnticomm_surjective R a
  rw [homogeneousProj_mkFromFreeAnticomm, homogeneousProj_mkFromFreeAnticomm,
    FreeAnticommAlgebra.homogeneousProj_orthog hne, map_zero]

@[simp, grind =]
theorem homogeneousProj_of_self (x : X) : homogeneousProj R X 1 (of R x) = of R x := by
  rw [of_def, homogeneousProj_mkFromFreeAnticomm, FreeAnticommAlgebra.homogeneousProj_of_self]

theorem homogeneousProj_of_ne {d : ℕ} (hd : d ≠ 1) (x : X) :
    homogeneousProj R X d (of R x) = 0 := by
  rw [of_def, homogeneousProj_mkFromFreeAnticomm, FreeAnticommAlgebra.homogeneousProj_of_ne hd,
    map_zero]

theorem homogeneousProj_mul (d : ℕ) (a b : FreeMetabelianAnticommAlgebra R X) :
    homogeneousProj R X d (a * b) =
      ∑ i ∈ Finset.range (d + 1),
        homogeneousProj R X i a * homogeneousProj R X (d - i) b := by
  obtain ⟨u, rfl⟩ := mkFromFreeAnticomm_surjective R a
  obtain ⟨v, rfl⟩ := mkFromFreeAnticomm_surjective R b
  rw [← map_mul, homogeneousProj_mkFromFreeAnticomm, FreeAnticommAlgebra.homogeneousProj_mul,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, homogeneousProj_mkFromFreeAnticomm, homogeneousProj_mkFromFreeAnticomm]

theorem exists_sum_homogeneousProj (a : FreeMetabelianAnticommAlgebra R X) :
    ∃ N : ℕ, a = ∑ d ∈ Finset.range N, homogeneousProj R X d a := by
  obtain ⟨b, rfl⟩ := mkFromFreeAnticomm_surjective R a
  obtain ⟨N, hN⟩ := FreeAnticommAlgebra.exists_sum_homogeneousProj b
  refine ⟨N, ?_⟩; conv_lhs => rw [hN]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ (homogeneousProj_mkFromFreeAnticomm R X d b).symm

theorem homogeneousProj_mem_powIdeal {d : ℕ} (hd : 1 ≤ d)
    (a : FreeMetabelianAnticommAlgebra R X) :
    homogeneousProj R X d a ∈ NonAssocAlg.powIdeal R (FreeMetabelianAnticommAlgebra R X) d := by
  obtain ⟨b, rfl⟩ := mkFromFreeAnticomm_surjective R a
  rw [homogeneousProj_mkFromFreeAnticomm]
  exact NonUnitalAlgHom.map_mem_powIdeal (mkFromFreeAnticomm R)
    (FreeAnticommAlgebra.homogeneousProj_mem_powIdeal hd b)

/-- **Exact power-ideal characterization on `FreeMetabelianAnticommAlgebra R X`**: for `1 ≤ m`, an
element `a` belongs to `powIdeal R (FreeMetabelianAnticommAlgebra R X) m` if and only if
`homogeneousProj R X d a = 0` for all `d < m`. -/
theorem mem_powIdeal_iff_homogeneousProj_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (a : FreeMetabelianAnticommAlgebra R X) :
    a ∈ NonAssocAlg.powIdeal R (FreeMetabelianAnticommAlgebra R X) m ↔
      ∀ d < m, homogeneousProj R X d a = 0 :=
  NonAssocAlg.mem_powIdeal_iff_of_gradedProj (homogeneousProj R X) (homogeneousProj_zero R X)
    homogeneousProj_mul exists_sum_homogeneousProj homogeneousProj_mem_powIdeal hm a

end Grading

/-! ### 4. Non-Degeneracy Witnesses and Descent from `PaperLib.FreeAnticommAlgebra` -/

section Witnesses
variable (R : Type*) [CommRing R] [Nontrivial R] {X : Type*}

/-- Over any nontrivial commutative ring `R`, every generator `of R x` in
`FreeMetabelianAnticommAlgebra R X` is nonzero. -/
theorem of_ne_zero (x : X) : of R x ≠ 0 := by
  classical
  let ev : FreeMetabelianAnticommAlgebra R X →ₙₐ[R]
      LinearMap.BilinAlg (_root_.NonAssocAlg.heisenbergMul R) :=
    lift R (_root_.NonAssocAlg.isAnticommutativeMul_heisenberg R)
      (_root_.NonAssocAlg.isMetabelianAlg_heisenberg R)
      (fun y ↦ if y = x then ⟨![1, 0, 0]⟩ else 0)
  intro h0
  have hev : ev (of R x) = 0 := by rw [h0, map_zero]
  rw [lift_of_apply] at hev
  split_ifs at hev with h
  · exact one_ne_zero
      (congrArg (fun v : LinearMap.BilinAlg (_root_.NonAssocAlg.heisenbergMul R) ↦ v.val 0) hev)
  · exact absurd rfl h

/-- Over any nontrivial commutative ring `R` and any distinct generators `x ≠ y`, the product
`of R x * of R y` in `FreeMetabelianAnticommAlgebra R X` is nonzero (witnessed via the
3-dimensional Heisenberg algebra). -/
theorem of_mul_of_ne_zero {x y : X} (hxy : x ≠ y) : of R x * of R y ≠ 0 := by
  classical
  let ev : FreeMetabelianAnticommAlgebra R X →ₙₐ[R]
      LinearMap.BilinAlg (_root_.NonAssocAlg.heisenbergMul R) :=
    lift R (_root_.NonAssocAlg.isAnticommutativeMul_heisenberg R)
      (_root_.NonAssocAlg.isMetabelianAlg_heisenberg R)
      (fun z ↦ if z = x then ⟨![1, 0, 0]⟩ else if z = y then ⟨![0, 1, 0]⟩ else 0)
  intro h0
  have hev : ev (of R x * of R y) = 0 := by rw [h0, map_zero]
  rw [map_mul, lift_of_apply, lift_of_apply] at hev
  split_ifs at hev with h1 h2 h3
  · exact absurd (h2.trans h1.symm) hxy.symm
  · have hcoord :=
      congrArg (fun v : LinearMap.BilinAlg (_root_.NonAssocAlg.heisenbergMul R) ↦ v.val 2) hev
    simp only [LinearMap.BilinAlg.mul_val, _root_.NonAssocAlg.heisenbergMul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero,
      LinearMap.BilinAlg.zero_val, Pi.zero_apply] at hcoord
    exact one_ne_zero hcoord
  · exact absurd rfl h3
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact absurd rfl h1

/-- `[Nontrivial]` instance on `FreeMetabelianAnticommAlgebra R X` whenever `X` is nonempty and
`R` is nontrivial. -/
instance instNontrivial [Nonempty X] : Nontrivial (FreeMetabelianAnticommAlgebra R X) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨⟨of R x, 0, of_ne_zero R x⟩⟩

end Witnesses

end FreeMetabelianAnticommAlgebra

namespace FreeAnticommAlgebra
section MetabelianDescent
variable {R X : Type*} [CommRing R]

/-- Descend an endomorphism `φ` of `FreeAnticommAlgebra R X` to `FreeMetabelianAnticommAlgebra R X`.
-/
@[expose] noncomputable def descendMetabelianEnd
    (φ : FreeAnticommAlgebra R X →ₙₐ[R] FreeAnticommAlgebra R X) :
    FreeMetabelianAnticommAlgebra R X →ₙₐ[R] FreeMetabelianAnticommAlgebra R X :=
  NonAssocIdeal.Quotient.mapEnd (NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X)) φ
    fun _ hx ↦ NonAssocAlg.end_mem_metabelianIdeal φ hx

@[simp, grind =]
theorem descendMetabelianEnd_mk (φ : FreeAnticommAlgebra R X →ₙₐ[R] FreeAnticommAlgebra R X)
    (b : FreeAnticommAlgebra R X) :
    descendMetabelianEnd φ (FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm R b) =
      FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm R (φ b) := rfl

@[simp, grind =]
theorem descendMetabelianEnd_of (φ : FreeAnticommAlgebra R X →ₙₐ[R] FreeAnticommAlgebra R X)
    (x : X) :
    descendMetabelianEnd φ (FreeMetabelianAnticommAlgebra.of R x) =
      FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm R (φ (of R x)) := rfl

@[simp, grind =] theorem descendMetabelianEnd_id :
    descendMetabelianEnd (_root_.NonUnitalAlgHom.id R (FreeAnticommAlgebra R X)) =
      _root_.NonUnitalAlgHom.id R (FreeMetabelianAnticommAlgebra R X) :=
  NonAssocIdeal.Quotient.mapEnd_id _

@[simp, grind =]
theorem descendMetabelianEnd_comp (ψ φ : FreeAnticommAlgebra R X →ₙₐ[R] FreeAnticommAlgebra R X) :
    descendMetabelianEnd (ψ.comp φ) =
      (descendMetabelianEnd ψ).comp (descendMetabelianEnd φ) :=
  NonAssocIdeal.Quotient.mapEnd_comp _ ψ φ _ _

/-- Descend an automorphism `φ` of `FreeAnticommAlgebra R X` to an automorphism of
`FreeMetabelianAnticommAlgebra R X`. -/
@[expose] noncomputable def descendMetabelianAut
    (φ : FreeAnticommAlgebra R X ≃ₙₐ[R] FreeAnticommAlgebra R X) :
    FreeMetabelianAnticommAlgebra R X ≃ₙₐ[R] FreeMetabelianAnticommAlgebra R X :=
  NonAssocIdeal.Quotient.mapAut (NonAssocAlg.metabelianIdeal R (FreeAnticommAlgebra R X)) φ
    (fun _ hx ↦ NonAssocAlg.aut_mem_metabelianIdeal φ hx)
    (fun _ hx ↦ NonAssocAlg.aut_mem_metabelianIdeal φ.symm hx)

@[simp, grind =]
theorem descendMetabelianAut_mk (φ : FreeAnticommAlgebra R X ≃ₙₐ[R] FreeAnticommAlgebra R X)
    (b : FreeAnticommAlgebra R X) :
    descendMetabelianAut φ (FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm R b) =
      FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm R (φ b) := rfl

@[simp, grind =]
theorem descendMetabelianAut_of (φ : FreeAnticommAlgebra R X ≃ₙₐ[R] FreeAnticommAlgebra R X)
    (x : X) :
    descendMetabelianAut φ (FreeMetabelianAnticommAlgebra.of R x) =
      FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm R (φ (of R x)) := rfl

@[simp, grind =] theorem descendMetabelianAut_refl :
    descendMetabelianAut (_root_.NonUnitalAlgEquiv.refl R (FreeAnticommAlgebra R X)) =
      _root_.NonUnitalAlgEquiv.refl R (FreeMetabelianAnticommAlgebra R X) :=
  NonAssocIdeal.Quotient.mapAut_refl _

@[simp, grind =] theorem descendMetabelianAut_trans
    (φ ψ : FreeAnticommAlgebra R X ≃ₙₐ[R] FreeAnticommAlgebra R X) :
    descendMetabelianAut (φ.trans ψ) =
      (descendMetabelianAut φ).trans (descendMetabelianAut ψ) :=
  NonAssocIdeal.Quotient.mapAut_trans _ φ ψ _ _ _ _

@[simp, grind =] theorem descendMetabelianAut_symm
    (φ : FreeAnticommAlgebra R X ≃ₙₐ[R] FreeAnticommAlgebra R X) :
    (descendMetabelianAut φ).symm = descendMetabelianAut φ.symm :=
  NonAssocIdeal.Quotient.mapAut_symm _ φ _ _

end MetabelianDescent
end FreeAnticommAlgebra

end PaperLib

end
