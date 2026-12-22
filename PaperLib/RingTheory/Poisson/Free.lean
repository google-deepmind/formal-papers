module

public import PaperLib.RingTheory.Derivation.Ideal
public import PaperLib.RingTheory.GradedAlgebra.Veronese
public import PaperLib.RingTheory.Poisson.Basic.Cohomology
public import PaperLib.RingTheory.Poisson.Basic.Subalgebra
public import PaperLib.RingTheory.Poisson.Localization
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Lie.Free.Grading

/-!
# Free Poisson Algebras, Standard Grading, Veronese Subalgebras, and Localized Poisson Derivations

This module develops four interconnected algebraic constructions over arbitrary commutative rings
`R` and fields `K`:

1. **Localized Poisson derivations** (`namespace Derivation`): every Poisson derivation
   `D : Derivation R P P` of `(P, B)` extends uniquely to a Poisson derivation `D.localization S T`
   of the localized Poisson algebra `(T, hB.localization S T)` at any multiplicative submonoid
   `S : Submonoid P`.
2. **Free Poisson algebras** (`FreePoissonAlgebra R σ`): modeled canonically as
   `SymmetricAlgebra R (FreeLieAlgebra R σ)` equipped with the Kirillov-Kostant-Souriau /
   Lie-Poisson bracket `FreePoissonAlgebra.bracket R σ`, satisfying the universal property of the
   free Poisson `R`-algebra on generators `σ` (`FreePoissonAlgebra.lift`,
   `FreePoissonAlgebra.isPoissonAlgHom_lift`, `FreePoissonAlgebra.existsUnique_poissonAlgHom`).
3. **Basis-free standard `ℕ`-grading and Veronese Poisson subalgebras** (over arbitrary
   `[CommRing R]`): assigning degree `n` to `SymmetricAlgebra.ι R (FreeLieAlgebra R σ) x` for
   `x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R σ n` endows `FreePoissonAlgebra R σ` with
   an internal `ℕ`-grading `FreePoissonAlgebra.homogeneousSubmodule R σ` for which the Poisson
   bracket is homogeneous of degree `0`, so every `d`-th Veronese subalgebra is a Poisson
   subalgebra carrying `FreePoissonAlgebra.veroneseBracket R σ d`.
4. **Homogeneous basis and weighted polynomial realization** (over any `[Field K]`): combining the
   degree-`1` generators `FreeLieAlgebra.of K i` with vector-space bases of the homogeneous pieces
   of degree `≥ 2` yields a homogeneous basis `FreeLieAlgebra.homogeneousBasis K σ` and a graded
   `K`-algebra isomorphism `FreePoissonAlgebra.equivMvPolynomial K σ` onto the weighted polynomial
   ring `MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K`, restricting on Veronese
   subalgebras to `FreePoissonAlgebra.veroneseEquivMvPolynomial K σ d`.

Concrete `[Nontrivial]` witnesses over `ℚ` and `Fin 2` confirm non-degeneracy of the bracket and
exact degree separation for the `2`-nd Veronese subalgebra.

## Main declarations

- `Derivation.IsPoissonDerivation.localization`,
  `Derivation.existsUnique_localization_isPoissonDerivation`: localization of Poisson derivations.
- `FreePoissonAlgebra`, `FreePoissonAlgebra.bracket`, `FreePoissonAlgebra.isPoissonBracket_bracket`,
  `FreePoissonAlgebra.of`, `FreePoissonAlgebra.lift`, `FreePoissonAlgebra.lift_of`,
  `FreePoissonAlgebra.isPoissonAlgHom_lift`, `FreePoissonAlgebra.poissonAlgHom_ext`,
  `FreePoissonAlgebra.existsUnique_poissonAlgHom`: free Poisson algebra and universal property.
- `FreePoissonAlgebra.homogeneousSubmodule`,
  `FreePoissonAlgebra.instGradedMonoidHomogeneousSubmodule`,
  `FreePoissonAlgebra.instGradedAlgebraHomogeneousSubmodule`,
  `FreePoissonAlgebra.of_mem_homogeneousSubmodule_one`,
  `FreePoissonAlgebra.ι_mem_homogeneousSubmodule`,
  `FreePoissonAlgebra.mem_homogeneousSubmodule_zero_iff`,
  `FreePoissonAlgebra.bracket_mem_homogeneousSubmodule`,
  `FreePoissonAlgebra.isPoissonSubalgebra_veroneseSubalgebra`,
  `FreePoissonAlgebra.veroneseBracket`, `FreePoissonAlgebra.isPoissonBracket_veroneseBracket`:
  basis-free standard grading and Veronese Poisson subalgebras.
- `FreeLieAlgebra.HomogeneousBasisIndex`, `FreeLieAlgebra.homogeneousBasisWeight`,
  `FreeLieAlgebra.homogeneousBasis`, `FreePoissonAlgebra.equivMvPolynomial`,
  `FreePoissonAlgebra.equivMvPolynomial_mem_weightedHomogeneousSubmodule_iff`,
  `FreePoissonAlgebra.equivMvPolynomial_mem_veroneseSubalgebra_iff`,
  `FreePoissonAlgebra.veroneseEquivMvPolynomial`: homogeneous basis and weighted polynomial
  isomorphism over a field.
- `FreePoissonAlgebra.bracket_of_zero_one_rat_ne_zero`,
  `FreePoissonAlgebra.of_zero_notMem_veroneseSubalgebra_two_rat`,
  `FreePoissonAlgebra.of_zero_sq_mem_veroneseSubalgebra_two_rat`,
  `FreePoissonAlgebra.bracket_of_zero_one_mem_veroneseSubalgebra_two_rat`: concrete separation
  witnesses over `ℚ` and `Fin 2`.

## References

* Bakhyt Aitzhanova, Leonid Makar-Limanov, Ualbai Umirbaev, *Automorphisms of Veronese
  subalgebras of polynomial algebras and free Poisson algebras*, arXiv:2307.07823 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

/-! ### 1. Localized Poisson derivations -/

namespace Derivation

section LocalizationPoissonDerivation

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
variable {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (S : Submonoid P) (T : Type*)
  [CommRing T] [Algebra R T] [Algebra P T] [IsScalarTower R P T] [IsLocalization S T]

/-- If `D : Derivation R P P` is a Poisson derivation of `(P, B)`, then its unique localization
extension `D.localization S T` is a Poisson derivation of `(T, hB.localization S T)`. -/
theorem IsPoissonDerivation.localization {D : Derivation R P P} (hD : D.IsPoissonDerivation B) :
    (D.localization S T).IsPoissonDerivation (hB.localization S T) := by
  let BT := hB.localization S T
  have hBT : BT.IsPoissonBracket := hB.isPoissonBracket_localization S T
  let E := D.localization S T
  let Δ : T → T → T := fun u v ↦ E (BT u v) - BT (E u) v - BT u (E v)
  have hzero_leib : ∀ x y : T, (0 : T) = x • (0 : T) + y • (0 : T) := fun _ _ ↦ by simp
  have hΔ_right : ∀ u x y : T, Δ u (x * y) = x • Δ u y + y • Δ u x := fun u x y ↦ by
    simp only [Δ, hBT.leibniz_right, map_add, E.leibniz, smul_eq_mul]; ring
  have hΔ_left : ∀ v x y : T, Δ (x * y) v = x • Δ y v + y • Δ x v := fun v x y ↦ by
    simp only [Δ, hBT.leibniz_left, map_add, LinearMap.add_apply, E.leibniz, smul_eq_mul]; ring
  have hbase : ∀ (f : P) (v : T), Δ (algebraMap P T f) v = 0 := fun f v ↦ by
    have hfun : (fun w : T ↦ Δ (algebraMap P T f) w) = (fun _ : T ↦ (0 : T)) :=
      IsLocalization.eq_of_leibniz S (hΔ_right (algebraMap P T f)) hzero_leib fun g ↦ by
        simp only [Δ, BT, E, hB.localization_algebraMap, Derivation.localization_algebraMap,
          (isPoissonDerivation_iff B D).mp hD f g, map_add, sub_sub, sub_self]
    exact congrFun hfun v
  rw [isPoissonDerivation_iff]; intro u v
  have hall : Δ u v = 0 := by
    have hfun : (fun x : T ↦ Δ x v) = (fun _ : T ↦ (0 : T)) :=
      IsLocalization.eq_of_leibniz S (hΔ_left v) hzero_leib fun f ↦ hbase f v
    exact congrFun hfun u
  have hall' : E (BT u v) - (BT (E u) v + BT u (E v)) = 0 := by
    simpa only [Δ, sub_sub] using hall
  exact sub_eq_zero.mp hall'

/-- Existence and uniqueness of the localized Poisson derivation: every Poisson derivation
`D : Derivation R P P` of `(P, B)` extends uniquely to a Poisson derivation `E : Derivation R T T`
of `(T, hB.localization S T)` intertwining `algebraMap P T`. -/
theorem existsUnique_localization_isPoissonDerivation {D : Derivation R P P}
    (hD : D.IsPoissonDerivation B) :
    ∃! E : Derivation R T T,
      E.IsPoissonDerivation (hB.localization S T) ∧
        ∀ f : P, E (algebraMap P T f) = algebraMap P T (D f) :=
  ⟨D.localization S T, ⟨hD.localization hB S T, D.localization_algebraMap S T⟩,
    fun _ ⟨_, hE⟩ ↦ D.localization_unique S T hE⟩

end LocalizationPoissonDerivation

end Derivation

/-! ### 2. Free Poisson algebra and universal property -/

/-- The free Poisson `R`-algebra on a generating set `σ`, realized as the symmetric algebra
`SymmetricAlgebra R (FreeLieAlgebra R σ)` equipped with its Lie-Poisson bracket. -/
abbrev FreePoissonAlgebra (R σ : Type*) [CommRing R] : Type _ :=
  SymmetricAlgebra R (FreeLieAlgebra R σ)

namespace FreePoissonAlgebra

section BasicAndUniversal

/-- The canonical Lie-Poisson bracket on `FreePoissonAlgebra R σ`. -/
noncomputable abbrev bracket (R σ : Type*) [CommRing R] :
    FreePoissonAlgebra R σ →ₗ[R] FreePoissonAlgebra R σ →ₗ[R] FreePoissonAlgebra R σ :=
  SymmetricAlgebra.liePoissonBracket R (FreeLieAlgebra R σ)

/-- The canonical bracket `FreePoissonAlgebra.bracket R σ` is an algebraic Poisson bracket. -/
theorem isPoissonBracket_bracket (R σ : Type*) [CommRing R] :
    (bracket R σ).IsPoissonBracket :=
  SymmetricAlgebra.isPoissonBracket_liePoissonBracket

/-- The canonical generator map `σ → FreePoissonAlgebra R σ`, sending `i : σ` to
`SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (FreeLieAlgebra.of R i)`. -/
noncomputable def of (R : Type*) [CommRing R] {σ : Type*} (i : σ) : FreePoissonAlgebra R σ :=
  SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (FreeLieAlgebra.of R i)

/-- Definitional characterization of `FreePoissonAlgebra.of`. -/
theorem of_def (R : Type*) [CommRing R] {σ : Type*} (i : σ) :
    of R i = SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (FreeLieAlgebra.of R i) := by
  rfl

/-- Auxiliary type synonym equipping a commutative `R`-algebra `P` with the `LieRing` and
`LieAlgebra R` structure defined by a Poisson bracket `B` (avoiding `Bracket` diamonds with
`Ring.instBracket`). -/
private structure PoissonLieCarrier {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) where
  val : P

private instance instAddCommGroupPoissonLieCarrier {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    AddCommGroup (PoissonLieCarrier hB) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg PoissonLieCarrier.mk (add_assoc _ _ _)
  zero_add _ := congrArg PoissonLieCarrier.mk (zero_add _)
  add_zero _ := congrArg PoissonLieCarrier.mk (add_zero _)
  add_comm _ _ := congrArg PoissonLieCarrier.mk (add_comm _ _)
  nsmul_zero _ := congrArg PoissonLieCarrier.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg PoissonLieCarrier.mk (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg PoissonLieCarrier.mk (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg PoissonLieCarrier.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg PoissonLieCarrier.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg PoissonLieCarrier.mk (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg PoissonLieCarrier.mk (neg_add_cancel _)

private instance instModulePoissonLieCarrier {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    Module R (PoissonLieCarrier hB) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := congrArg PoissonLieCarrier.mk (one_smul _ _)
  mul_smul _ _ _ := congrArg PoissonLieCarrier.mk (mul_smul _ _ _)
  smul_zero _ := congrArg PoissonLieCarrier.mk (smul_zero _)
  smul_add _ _ _ := congrArg PoissonLieCarrier.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg PoissonLieCarrier.mk (add_smul _ _ _)
  zero_smul _ := congrArg PoissonLieCarrier.mk (zero_smul _ _)

private instance instLieRingPoissonLieCarrier {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    LieRing (PoissonLieCarrier hB) where
  bracket x y := ⟨B x.val y.val⟩
  add_lie x y z := congrArg PoissonLieCarrier.mk <| by
    change B (x.val + y.val) z.val = B x.val z.val + B y.val z.val
    rw [map_add, LinearMap.add_apply]
  lie_add x y z := congrArg PoissonLieCarrier.mk <| by
    change B x.val (y.val + z.val) = B x.val y.val + B x.val z.val
    rw [map_add]
  lie_self x := congrArg PoissonLieCarrier.mk (hB.apply_self x.val)
  leibniz_lie x y z := congrArg PoissonLieCarrier.mk (hB.leibniz_bracket x.val y.val z.val)

private instance instLieAlgebraPoissonLieCarrier {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    LieAlgebra R (PoissonLieCarrier hB) where
  lie_smul r x y := congrArg PoissonLieCarrier.mk <| by
    change B x.val (r • y.val) = r • B x.val y.val
    rw [map_smul]

private def poissonLieValLinear {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    PoissonLieCarrier hB →ₗ[R] P where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Universal

variable {R σ P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  {B : P →ₗ[R] P →ₗ[R] P}

/-- Universal lift of a map `f : σ → P` into a Poisson `R`-algebra `(P, B)` to an `R`-algebra
homomorphism `FreePoissonAlgebra R σ →ₐ[R] P`, obtained by lifting `f` to `FreeLieAlgebra R σ`
and then along `SymmetricAlgebra.lift`. -/
noncomputable def lift (hB : B.IsPoissonBracket) (f : σ → P) : FreePoissonAlgebra R σ →ₐ[R] P :=
  SymmetricAlgebra.lift <|
    (poissonLieValLinear hB).comp
      (FreeLieAlgebra.lift R (fun i : σ ↦ (⟨f i⟩ : PoissonLieCarrier hB))).toLinearMap

/-- Evaluating `FreePoissonAlgebra.lift hB f` on a generator `of R i` recovers `f i`. -/
@[simp, grind =]
theorem lift_of (hB : B.IsPoissonBracket) (f : σ → P) (i : σ) : lift hB f (of R i) = f i := by
  rw [lift, of_def, SymmetricAlgebra.lift_ι_apply]
  change ((FreeLieAlgebra.lift R (fun j : σ ↦ (⟨f j⟩ : PoissonLieCarrier hB)))
    (FreeLieAlgebra.of R i)).val = f i
  rw [FreeLieAlgebra.lift_of_apply]

/-- `FreePoissonAlgebra.lift hB f` is a Poisson `R`-algebra morphism from
`(FreePoissonAlgebra R σ, bracket R σ)` to `(P, B)`. -/
theorem isPoissonAlgHom_lift (hB : B.IsPoissonBracket) (f : σ → P) :
    LinearMap.IsPoissonAlgHom (bracket R σ) B (lift hB f) := by
  let φ := FreeLieAlgebra.lift R (fun i : σ ↦ (⟨f i⟩ : PoissonLieCarrier hB))
  refine (isPoissonBracket_bracket R σ).isPoissonAlgHom_of_eq_on_generators hB
    (SymmetricAlgebra.adjoin_range_ι R (FreeLieAlgebra R σ)) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [SymmetricAlgebra.liePoissonBracket_ι_ι, lift, SymmetricAlgebra.lift_ι_apply,
    SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply]
  change (φ ⁅x, y⁆).val = B (φ x).val (φ y).val
  rw [LieHom.map_lie]
  rfl

/-- Extensionality for Poisson `R`-algebra homomorphisms out of `FreePoissonAlgebra R σ`: two
Poisson morphisms agreeing on all generators `of R i` are equal. -/
theorem poissonAlgHom_ext (hB : B.IsPoissonBracket) {φ ψ : FreePoissonAlgebra R σ →ₐ[R] P}
    (hφ : LinearMap.IsPoissonAlgHom (bracket R σ) B φ)
    (hψ : LinearMap.IsPoissonAlgHom (bracket R σ) B ψ)
    (h : ∀ i : σ, φ (of R i) = ψ (of R i)) : φ = ψ := by
  let toLie (α : FreePoissonAlgebra R σ →ₐ[R] P)
      (hα : LinearMap.IsPoissonAlgHom (bracket R σ) B α) :
      FreeLieAlgebra R σ →ₗ⁅R⁆ PoissonLieCarrier hB :=
    { toFun := fun x ↦ ⟨α (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) x)⟩
      map_add' := fun x y ↦ congrArg PoissonLieCarrier.mk (by simp)
      map_smul' := fun r x ↦ congrArg PoissonLieCarrier.mk <| by
        change α (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (r • x)) =
          r • α (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) x)
        rw [map_smul, map_smul]
      map_lie' := fun {x y} ↦ congrArg PoissonLieCarrier.mk <| by
        change α (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) ⁅x, y⁆) =
          B (α (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) x))
            (α (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) y))
        rw [← SymmetricAlgebra.liePoissonBracket_ι_ι]
        exact (LinearMap.isPoissonAlgHom_iff _ _ _).mp hα _ _ }
  have hlie : toLie φ hφ = toLie ψ hψ :=
    FreeLieAlgebra.hom_ext fun i ↦ congrArg PoissonLieCarrier.mk (h i)
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ ?_)
  exact congrArg PoissonLieCarrier.val (congrFun (congrArg DFunLike.coe hlie) x)

/-- Universal property of `FreePoissonAlgebra R σ`: every function `f : σ → P` into a Poisson
`R`-algebra `(P, B)` extends uniquely to a Poisson `R`-algebra morphism
`φ : FreePoissonAlgebra R σ →ₐ[R] P` with `φ (of R i) = f i` for all `i : σ`. -/
theorem existsUnique_poissonAlgHom (hB : B.IsPoissonBracket) (f : σ → P) :
    ∃! φ : FreePoissonAlgebra R σ →ₐ[R] P,
      LinearMap.IsPoissonAlgHom (bracket R σ) B φ ∧ ∀ i : σ, φ (of R i) = f i :=
  ⟨lift hB f, ⟨isPoissonAlgHom_lift hB f, lift_of hB f⟩, fun _ ⟨hφ, hφ_of⟩ ↦
    poissonAlgHom_ext hB hφ (isPoissonAlgHom_lift hB f) fun i ↦
      (hφ_of i).trans (lift_of hB f i).symm⟩

end Universal

end BasicAndUniversal

/-! ### 3. Basis-free standard `ℕ`-grading and Veronese Poisson subalgebras -/

section StandardGrading

variable (R σ : Type*) [CommRing R]

/-- The `n`-th homogeneous submodule of the basis-free standard `ℕ`-grading on
`FreePoissonAlgebra R σ`, spanned by products `∏ k, SymmetricAlgebra.ι (word R (w k))` of Lie
monomials whose word lengths sum to `n`. -/
noncomputable def homogeneousSubmodule (n : ℕ) : Submodule R (FreePoissonAlgebra R σ) :=
  Submodule.span R
    {p : FreePoissonAlgebra R σ |
      ∃ l : List (FreeMagma σ),
        (l.map FreeMagma.length).sum = n ∧
          p = (l.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
            (TauCeti.FreeLieAlgebra.word R w)).prod}

/-- Definitional span description of `FreePoissonAlgebra.homogeneousSubmodule`. -/
theorem homogeneousSubmodule_def (n : ℕ) :
    homogeneousSubmodule R σ n =
      Submodule.span R
        {p : FreePoissonAlgebra R σ |
          ∃ l : List (FreeMagma σ),
            (l.map FreeMagma.length).sum = n ∧
              p = (l.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
                (TauCeti.FreeLieAlgebra.word R w)).prod} := by
  rfl

/-- Multiplicative `SetLike.GradedMonoid` structure on `FreePoissonAlgebra.homogeneousSubmodule`. -/
instance instGradedMonoidHomogeneousSubmodule :
    SetLike.GradedMonoid (homogeneousSubmodule R σ) where
  one_mem := Submodule.subset_span ⟨[], rfl, rfl⟩
  mul_mem i j a b ha hb := by
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span (homogeneousSubmodule R σ (i + j))
      _ _ (LinearMap.mul R (FreePoissonAlgebra R σ)) ?_ a b ha hb
    rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩
    refine Submodule.subset_span ⟨l₁ ++ l₂, ?_, ?_⟩
    · rw [List.map_append, List.sum_append, hl₁, hl₂]
    · simp only [LinearMap.mul_apply', List.map_append, List.prod_append]

section ImplicitGradingLemmas

variable {R σ}

private lemma ι_word_mem_homogeneousSubmodule (w : FreeMagma σ) :
    SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R w) ∈
      homogeneousSubmodule R σ w.length :=
  Submodule.subset_span ⟨[w], by simp, by simp⟩

/-- Every homogeneous element `x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R σ n` maps under
`SymmetricAlgebra.ι` into `homogeneousSubmodule R σ n`. -/
theorem ι_mem_homogeneousSubmodule {n : ℕ} {x : FreeLieAlgebra R σ}
    (hx : x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R σ n) :
    SymmetricAlgebra.ι R (FreeLieAlgebra R σ) x ∈ homogeneousSubmodule R σ n := by
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have hw' : w.length = n := hw
    exact hw' ▸ ι_word_mem_homogeneousSubmodule w
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (homogeneousSubmodule R σ n).add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact (homogeneousSubmodule R σ n).smul_mem r hx

/-- Every canonical generator `of R i` lies in `homogeneousSubmodule R σ 1`. -/
theorem of_mem_homogeneousSubmodule_one (i : σ) :
    of R i ∈ homogeneousSubmodule R σ 1 := by
  rw [of_def]
  exact ι_mem_homogeneousSubmodule <| by
    rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_one]
    exact Submodule.subset_span ⟨i, rfl⟩

end ImplicitGradingLemmas

private noncomputable def gradedLiftPiece (n : ℕ) :
    TauCeti.FreeLieAlgebra.homogeneousSubmodule R σ n →ₗ[R]
      homogeneousSubmodule R σ n where
  toFun x := ⟨SymmetricAlgebra.ι R
      (FreeLieAlgebra R σ) x.val, ι_mem_homogeneousSubmodule x.property⟩
  map_add' x y := Subtype.ext ((SymmetricAlgebra.ι R (FreeLieAlgebra R σ)).map_add x.val y.val)
  map_smul' r x := Subtype.ext ((SymmetricAlgebra.ι R (FreeLieAlgebra R σ)).map_smul r x.val)

private noncomputable def gradedLiftLinear :
    FreeLieAlgebra R σ →ₗ[R] ⨁ n : ℕ, homogeneousSubmodule R σ n :=
  (DirectSum.toModule R ℕ (⨁ n : ℕ, homogeneousSubmodule R σ n) fun n ↦
    (DirectSum.lof R ℕ (fun k ↦ homogeneousSubmodule R σ k) n).comp
      (gradedLiftPiece R σ n)).comp
    (DirectSum.decomposeLinearEquiv (TauCeti.FreeLieAlgebra.homogeneousSubmodule R σ)).toLinearMap

private lemma gradedLiftLinear_of_mem {n : ℕ} {x : FreeLieAlgebra R σ}
    (hx : x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R σ n) :
    gradedLiftLinear R σ x =
      DirectSum.of (fun k ↦ homogeneousSubmodule R σ k) n
        ⟨SymmetricAlgebra.ι R (FreeLieAlgebra R σ) x, ι_mem_homogeneousSubmodule hx⟩ := by
  rw [gradedLiftLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

private noncomputable def gradedDecomposeAlgHom :
    FreePoissonAlgebra R σ →ₐ[R] ⨁ n : ℕ, homogeneousSubmodule R σ n :=
  SymmetricAlgebra.lift (gradedLiftLinear R σ)

private lemma gradedDecomposeAlgHom_ι_of_mem {n : ℕ} {x : FreeLieAlgebra R σ}
    (hx : x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R σ n) :
    gradedDecomposeAlgHom R σ (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) x) =
      DirectSum.of (fun k ↦ homogeneousSubmodule R σ k) n
        ⟨SymmetricAlgebra.ι R (FreeLieAlgebra R σ) x, ι_mem_homogeneousSubmodule hx⟩ := by
  rw [gradedDecomposeAlgHom, SymmetricAlgebra.lift_ι_apply, gradedLiftLinear_of_mem R σ hx]

private lemma gradedDecomposeAlgHom_list_prod (l : List (FreeMagma σ)) :
    gradedDecomposeAlgHom R σ
        (l.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
          (TauCeti.FreeLieAlgebra.word R w)).prod =
      DirectSum.of (fun i ↦ homogeneousSubmodule R σ i) (l.map FreeMagma.length).sum
        ⟨(l.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
            (TauCeti.FreeLieAlgebra.word R w)).prod,
          Submodule.subset_span ⟨l, rfl, rfl⟩⟩ := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one]
    rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [gradedDecomposeAlgHom_ι_of_mem R σ
      (TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R w), ih, DirectSum.of_mul_of]
    rfl

private lemma gradedDecomposeAlgHom_of_mem {n : ℕ} {a : FreePoissonAlgebra R σ}
    (ha : a ∈ homogeneousSubmodule R σ n) :
    gradedDecomposeAlgHom R σ a =
      DirectSum.of (fun i ↦ homogeneousSubmodule R σ i) n ⟨a, ha⟩ := by
  have hspan : a ∈ Submodule.span R
      {p : FreePoissonAlgebra R σ |
        ∃ l : List (FreeMagma σ),
          (l.map FreeMagma.length).sum = n ∧
            p = (l.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
              (TauCeti.FreeLieAlgebra.word R w)).prod} := ha
  refine Submodule.span_induction (p := fun p hp ↦
    gradedDecomposeAlgHom R σ p =
      DirectSum.of (fun i ↦ homogeneousSubmodule R σ i) n ⟨p, hp⟩) ?_ ?_ ?_ ?_ hspan
  · rintro p ⟨l, hl, rfl⟩
    subst hl
    exact gradedDecomposeAlgHom_list_prod R σ l
  · rw [map_zero]
    exact (DirectSum.of (fun i ↦ homogeneousSubmodule R σ i) n).map_zero.symm
  · intro p q hp hq ihp ihq
    rw [map_add, ihp, ihq, ← map_add]
    rfl
  · intro r p hp ihp
    rw [map_smul, ihp, ← DirectSum.lof_eq_of R, ← map_smul, DirectSum.lof_eq_of R]
    rfl

/-- The standard homogeneous pieces `FreePoissonAlgebra.homogeneousSubmodule R σ` form an internal
direct-sum decomposition of `FreePoissonAlgebra R σ` over any `[CommRing R]`. -/
theorem isInternal_homogeneousSubmodule :
    DirectSum.IsInternal (homogeneousSubmodule R σ) := by
  have hleft : Function.LeftInverse (DirectSum.coeLinearMap (homogeneousSubmodule R σ))
      (gradedDecomposeAlgHom R σ) := by
    have hcomp : (DirectSum.coeAlgHom (homogeneousSubmodule R σ)).comp
        (gradedDecomposeAlgHom R σ) = AlgHom.id R (FreePoissonAlgebra R σ) := by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ ?_)
      induction x using
          DirectSum.Decomposition.inductionOn (TauCeti.FreeLieAlgebra.homogeneousSubmodule R σ) with
      | zero => simp
      | @homogeneous n y =>
        change DirectSum.coeAlgHom (homogeneousSubmodule R σ)
            (gradedDecomposeAlgHom R σ (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) y.val)) =
          SymmetricAlgebra.ι R (FreeLieAlgebra R σ) y.val
        rw [gradedDecomposeAlgHom_ι_of_mem R σ y.property, DirectSum.coeAlgHom_of]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [LinearMap.coe_comp, Function.comp_apply, map_add]
        exact congrArg₂ (· + ·) hx₁ hx₂
    exact AlgHom.congr_fun hcomp
  have hright : Function.RightInverse (DirectSum.coeLinearMap (homogeneousSubmodule R σ))
      (gradedDecomposeAlgHom R σ) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n y =>
      rw [DirectSum.coeLinearMap_of]
      exact gradedDecomposeAlgHom_of_mem R σ y.property
    | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  exact ⟨hright.injective, hleft.surjective⟩

/-- Internal `ℕ`-graded algebra structure on `FreePoissonAlgebra R σ` for the basis-free standard
grading `FreePoissonAlgebra.homogeneousSubmodule R σ`, valid over any `[CommRing R]`. -/
noncomputable instance instGradedAlgebraHomogeneousSubmodule :
    GradedAlgebra (homogeneousSubmodule R σ) :=
  (isInternal_homogeneousSubmodule R σ).gradedAlgebra

section DegreeZeroAndBracket

variable {R σ}

/-- An element of `FreePoissonAlgebra R σ` has standard degree `0` if and only if it is a scalar
`algebraMap R (FreePoissonAlgebra R σ) r`. -/
theorem mem_homogeneousSubmodule_zero_iff {a : FreePoissonAlgebra R σ} :
    a ∈ homogeneousSubmodule R σ 0 ↔ ∃ r : R, algebraMap R (FreePoissonAlgebra R σ) r = a := by
  refine ⟨fun ha ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ SetLike.algebraMap_mem_graded _ r⟩
  rw [homogeneousSubmodule_def] at ha
  induction ha using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨l, hl, rfl⟩
    cases l with
    | nil => exact ⟨1, map_one _⟩
    | cons w ws =>
      have hpos := w.length_pos
      simp only [List.map_cons, List.sum_cons] at hl
      omega
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨r, rfl⟩; rcases hy with ⟨s, rfl⟩
    exact ⟨r + s, map_add _ r s⟩
  | smul c x _ hx =>
    rcases hx with ⟨r, rfl⟩
    exact ⟨c * r, by rw [map_mul, Algebra.smul_def]⟩

/-- The canonical Lie-Poisson bracket on `FreePoissonAlgebra R σ` is homogeneous of degree `0`
with respect to `homogeneousSubmodule R σ`: bracketing degrees `m` and `n` lands in degree
`m + n`. -/
theorem bracket_mem_homogeneousSubmodule {m n : ℕ}
    {a b : FreePoissonAlgebra R σ} (ha : a ∈ homogeneousSubmodule R σ m)
    (hb : b ∈ homogeneousSubmodule R σ n) :
    bracket R σ a b ∈ homogeneousSubmodule R σ (m + n) := by
  have hword_word : ∀ u v : FreeMagma σ,
      bracket R σ
        (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R u))
        (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R v)) ∈
      homogeneousSubmodule R σ (u.length + v.length) := fun u v ↦ by
    rw [SymmetricAlgebra.liePoissonBracket_ι_ι, ← TauCeti.FreeLieAlgebra.word_mul]
    exact ι_word_mem_homogeneousSubmodule (u * v)
  have hword_list : ∀ (u : FreeMagma σ) (l : List (FreeMagma σ)),
      bracket R σ
        (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R u))
        (l.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
          (TauCeti.FreeLieAlgebra.word R w)).prod ∈
      homogeneousSubmodule R σ (u.length + (l.map FreeMagma.length).sum) := fun u l ↦ by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, (isPoissonBracket_bracket R σ).apply_one_right,
        zero_mem]
    | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons,
        (isPoissonBracket_bracket R σ).leibniz_right]
      have h1 : bracket R σ
            (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R u))
            (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R v)) *
          (vs.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
            (TauCeti.FreeLieAlgebra.word R w)).prod ∈
          homogeneousSubmodule R σ (u.length + (v.length + (vs.map FreeMagma.length).sum)) := by
        rw [← add_assoc]
        exact SetLike.GradedMul.mul_mem (hword_word u v) (Submodule.subset_span ⟨vs, rfl, rfl⟩)
      have h2 : SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R v) *
          bracket R σ
            (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R u))
            (vs.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
              (TauCeti.FreeLieAlgebra.word R w)).prod ∈
          homogeneousSubmodule R σ (u.length + (v.length + (vs.map FreeMagma.length).sum)) := by
        have hdeg : v.length + (u.length + (vs.map FreeMagma.length).sum) =
            u.length + (v.length + (vs.map FreeMagma.length).sum) := by omega
        exact hdeg ▸ SetLike.GradedMul.mul_mem (ι_word_mem_homogeneousSubmodule v) ih
      exact (homogeneousSubmodule R σ _).add_mem h1 h2
  have hlist_list : ∀ l₁ l₂ : List (FreeMagma σ),
      bracket R σ
        (l₁.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
          (TauCeti.FreeLieAlgebra.word R w)).prod
        (l₂.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
          (TauCeti.FreeLieAlgebra.word R w)).prod ∈
      homogeneousSubmodule R σ
        ((l₁.map FreeMagma.length).sum + (l₂.map FreeMagma.length).sum) := fun l₁ l₂ ↦ by
    induction l₁ with
    | nil =>
      simp only [List.map_nil, List.prod_nil, (isPoissonBracket_bracket R σ).apply_one_left,
        zero_mem]
    | cons u us ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons,
        (isPoissonBracket_bracket R σ).leibniz_left]
      have h1 : SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R u) *
          bracket R σ
            (us.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
              (TauCeti.FreeLieAlgebra.word R w)).prod
            (l₂.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
              (TauCeti.FreeLieAlgebra.word R w)).prod ∈
          homogeneousSubmodule R σ
            (u.length + (us.map FreeMagma.length).sum + (l₂.map FreeMagma.length).sum) := by
        rw [add_assoc]
        exact SetLike.GradedMul.mul_mem (ι_word_mem_homogeneousSubmodule u) ih
      have h2 : bracket R σ
            (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R u))
            (l₂.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
              (TauCeti.FreeLieAlgebra.word R w)).prod *
          (us.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
            (TauCeti.FreeLieAlgebra.word R w)).prod ∈
          homogeneousSubmodule R σ
            (u.length + (us.map FreeMagma.length).sum + (l₂.map FreeMagma.length).sum) := by
        have hdeg : u.length + (l₂.map FreeMagma.length).sum + (us.map FreeMagma.length).sum =
            u.length + (us.map FreeMagma.length).sum + (l₂.map FreeMagma.length).sum := by omega
        exact hdeg ▸ SetLike.GradedMul.mul_mem (hword_list u l₂)
          (Submodule.subset_span ⟨us, rfl, rfl⟩)
      exact (homogeneousSubmodule R σ _).add_mem h1 h2
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span (homogeneousSubmodule R σ (m + n))
    _ _ (bracket R σ) ?_ a b ha hb
  rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩
  rw [← hl₁, ← hl₂]
  exact hlist_list l₁ l₂

end DegreeZeroAndBracket

/-- Every `d`-th Veronese subalgebra of `FreePoissonAlgebra R σ` with respect to
`homogeneousSubmodule R σ` is a Poisson subalgebra for `bracket R σ`. -/
theorem isPoissonSubalgebra_veroneseSubalgebra (d : ℕ) :
    (bracket R σ).IsPoissonSubalgebra
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d) := by
  rw [LinearMap.isPoissonSubalgebra_iff]
  intro a ha b hb
  classical
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule R σ) a,
    ← DirectSum.sum_support_decompose (homogeneousSubmodule R σ) b, map_sum]
  refine (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d).sum_mem fun j _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]
  refine (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d).sum_mem fun i _ ↦ ?_
  by_cases hdi : d ∣ i
  · by_cases hdj : d ∣ j
    · exact GradedAlgebra.mem_veroneseSubalgebra_of_mem (dvd_add hdi hdj)
        (bracket_mem_homogeneousSubmodule
          (DirectSum.decompose (homogeneousSubmodule R σ) a i).property
          (DirectSum.decompose (homogeneousSubmodule R σ) b j).property)
    · have hj0 :
          (DirectSum.decompose (homogeneousSubmodule R σ) b j : FreePoissonAlgebra R σ) = 0 :=
        (GradedAlgebra.mem_veroneseSubalgebra_iff (homogeneousSubmodule R σ)).mp hb j hdj
      rw [hj0, map_zero]; exact zero_mem _
  · have hi0 :
        (DirectSum.decompose (homogeneousSubmodule R σ) a i : FreePoissonAlgebra R σ) = 0 :=
      (GradedAlgebra.mem_veroneseSubalgebra_iff (homogeneousSubmodule R σ)).mp ha i hdi
    rw [hi0, map_zero, LinearMap.zero_apply]; exact zero_mem _

/-- The restricted `R`-bilinear Poisson bracket on the `d`-th Veronese subalgebra of
`FreePoissonAlgebra R σ`. -/
noncomputable def veroneseBracket (d : ℕ) :
    GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d →ₗ[R]
      GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d →ₗ[R]
        GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d :=
  (bracket R σ).restrictSubalgebra
    (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d)
    (isPoissonSubalgebra_veroneseSubalgebra R σ d)

/-- Definitional characterization of `FreePoissonAlgebra.veroneseBracket`. -/
theorem veroneseBracket_def (d : ℕ) :
    veroneseBracket R σ d =
      (bracket R σ).restrictSubalgebra
        (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d)
        (isPoissonSubalgebra_veroneseSubalgebra R σ d) := by
  rfl

/-- Coercing `veroneseBracket R σ d x y` to `FreePoissonAlgebra R σ` equals `bracket R σ x y`. -/
@[simp, grind =]
theorem coe_veroneseBracket_apply (d : ℕ)
    (x y : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d) :
    ((veroneseBracket R σ d x y :
        GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d) :
      FreePoissonAlgebra R σ) = bracket R σ x y :=
  LinearMap.coe_restrictSubalgebra_apply (bracket R σ)
    (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d)
    (isPoissonSubalgebra_veroneseSubalgebra R σ d) x y

/-- The restricted bracket `veroneseBracket R σ d` on the `d`-th Veronese subalgebra of
`FreePoissonAlgebra R σ` is an algebraic Poisson bracket. -/
theorem isPoissonBracket_veroneseBracket (d : ℕ) :
    (veroneseBracket R σ d).IsPoissonBracket :=
  (isPoissonBracket_bracket R σ).isPoissonBracket_restrictSubalgebra
    (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d)
    (isPoissonSubalgebra_veroneseSubalgebra R σ d)

end StandardGrading

end FreePoissonAlgebra

/-! ### 4. Homogeneous basis of `FreeLieAlgebra K σ` and weighted polynomial realization -/

namespace FreeLieAlgebra

section HomogeneousBasis

variable (K σ : Type*) [Field K]

/-- Index type for a homogeneous `K`-basis of `FreeLieAlgebra K σ`, combining the degree-`1`
generators `i : σ` with vector-space basis indices for each homogeneous piece of degree `m ≥ 2`.
-/
abbrev HomogeneousBasisIndex : Type _ :=
  σ ⊕ Σ (m : {k : ℕ // 2 ≤ k}),
    Module.Basis.ofVectorSpaceIndex K (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val)

/-- Weight function on `FreeLieAlgebra.HomogeneousBasisIndex K σ`, assigning weight `1` to
degree-`1` generators `Sum.inl i` and weight `m.1` to basis indices `Sum.inr ⟨m, j⟩` of degree
`m ≥ 2`. -/
def homogeneousBasisWeight : HomogeneousBasisIndex K σ → ℕ
  | Sum.inl _ => 1
  | Sum.inr ⟨m, _⟩ => m.val

/-- Weight of a degree-`1` generator index `Sum.inl i` is `1`. -/
@[simp, grind =]
theorem homogeneousBasisWeight_inl (i : σ) :
    homogeneousBasisWeight K σ (Sum.inl i) = 1 := by
  rfl

/-- Weight of a higher-degree basis index `Sum.inr ⟨m, j⟩` is `m.1`. -/
@[simp, grind =]
theorem homogeneousBasisWeight_inr (m : {k : ℕ // 2 ≤ k})
    (j : Module.Basis.ofVectorSpaceIndex K
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val)) :
    homogeneousBasisWeight K σ (Sum.inr ⟨m, j⟩) = m.val := by
  rfl

/-- Every homogeneous basis index has weight at least `1`. -/
theorem one_le_homogeneousBasisWeight (idx : HomogeneousBasisIndex K σ) :
    1 ≤ homogeneousBasisWeight K σ idx := by
  rcases idx with i | ⟨⟨m, hm⟩, j⟩
  · exact le_rfl
  · exact le_trans (by omega : 1 ≤ 2) hm

/-- Auxiliary abelian Lie algebra wrapper on `σ →₀ K` used to prove `K`-linear independence of the
canonical generators `FreeLieAlgebra.of K : σ → FreeLieAlgebra K σ`. -/
private structure AbelianFinsuppLie where
  val : σ →₀ K

private noncomputable instance instAddCommGroupAbelianFinsuppLie :
    AddCommGroup (AbelianFinsuppLie K σ) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg AbelianFinsuppLie.mk (add_assoc _ _ _)
  zero_add _ := congrArg AbelianFinsuppLie.mk (zero_add _)
  add_zero _ := congrArg AbelianFinsuppLie.mk (add_zero _)
  add_comm _ _ := congrArg AbelianFinsuppLie.mk (add_comm _ _)
  nsmul_zero _ := congrArg AbelianFinsuppLie.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg AbelianFinsuppLie.mk (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg AbelianFinsuppLie.mk (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg AbelianFinsuppLie.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg AbelianFinsuppLie.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg AbelianFinsuppLie.mk (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg AbelianFinsuppLie.mk (neg_add_cancel _)

private noncomputable instance instModuleAbelianFinsuppLie :
    Module K (AbelianFinsuppLie K σ) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := congrArg AbelianFinsuppLie.mk (one_smul _ _)
  mul_smul _ _ _ := congrArg AbelianFinsuppLie.mk (mul_smul _ _ _)
  smul_zero _ := congrArg AbelianFinsuppLie.mk (smul_zero _)
  smul_add _ _ _ := congrArg AbelianFinsuppLie.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg AbelianFinsuppLie.mk (add_smul _ _ _)
  zero_smul _ := congrArg AbelianFinsuppLie.mk (zero_smul _ _)

private noncomputable instance instLieRingAbelianFinsuppLie :
    LieRing (AbelianFinsuppLie K σ) where
  bracket _ _ := ⟨0⟩
  add_lie _ _ _ := congrArg AbelianFinsuppLie.mk (add_zero 0).symm
  lie_add _ _ _ := congrArg AbelianFinsuppLie.mk (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := congrArg AbelianFinsuppLie.mk (add_zero 0).symm

private noncomputable instance instLieAlgebraAbelianFinsuppLie :
    LieAlgebra K (AbelianFinsuppLie K σ) where
  lie_smul _ _ _ := congrArg AbelianFinsuppLie.mk (smul_zero _).symm

private lemma linearIndependent_of :
    LinearIndependent K (FreeLieAlgebra.of K : σ → FreeLieAlgebra K σ) := by
  let π : FreeLieAlgebra K σ →ₗ⁅K⁆ AbelianFinsuppLie K σ :=
    FreeLieAlgebra.lift K fun i : σ ↦ ⟨Finsupp.single i 1⟩
  rw [linearIndependent_iff]
  intro l hl
  have hval : (π (Finsupp.linearCombination K (FreeLieAlgebra.of K) l)).val = 0 := by
    rw [hl, map_zero]; rfl
  have hsum : (π (Finsupp.linearCombination K (FreeLieAlgebra.of K) l)).val = l := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    have hcoe : ∀ (s : Finset σ) (f : σ → AbelianFinsuppLie K σ),
        (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact congrArg ((f a).val + ·) ih
    rw [hcoe]
    conv_rhs => rw [← Finsupp.sum_single l]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, FreeLieAlgebra.lift_of_apply]
    change l i • Finsupp.single i (1 : K) = Finsupp.single i (l i)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact hsum ▸ hval

private noncomputable def homogeneousBasisVec :
    HomogeneousBasisIndex K σ → FreeLieAlgebra K σ
  | Sum.inl i => FreeLieAlgebra.of K i
  | Sum.inr ⟨m, j⟩ =>
    (Module.Basis.ofVectorSpace K
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val) j : FreeLieAlgebra K σ)

private lemma homogeneousBasisVec_mem (idx : HomogeneousBasisIndex K σ) :
    homogeneousBasisVec K σ idx ∈
      TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (homogeneousBasisWeight K σ idx) := by
  rcases idx with i | ⟨m, j⟩
  · rw [homogeneousBasisWeight_inl, TauCeti.FreeLieAlgebra.homogeneousSubmodule_one]
    exact Submodule.subset_span ⟨i, rfl⟩
  · exact (Module.Basis.ofVectorSpace K
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val) j).property

private lemma linearIndependent_homogeneousBasisVec :
    LinearIndependent K (homogeneousBasisVec K σ) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg idx hidx
  have hdecomp : ∀ n : ℕ,
      (∑ k ∈ s with homogeneousBasisWeight K σ k = n, g k • homogeneousBasisVec K σ k) = 0 := by
    let v : ℕ → FreeLieAlgebra K σ := fun n ↦
      ∑ k ∈ s with homogeneousBasisWeight K σ k = n, g k • homogeneousBasisVec K σ k
    have hv_mem : ∀ n ∈ s.image (homogeneousBasisWeight K σ),
        v n ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ n := fun n _ ↦
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ n).sum_mem fun k hk ↦
        (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ n).smul_mem (g k) <|
          (Finset.mem_filter.mp hk).2 ▸ homogeneousBasisVec_mem K σ k
    have hv_sum : (∑ n ∈ s.image (homogeneousBasisWeight K σ), v n) = 0 :=
      (Finset.sum_fiberwise_of_maps_to
        (s := s) (t := s.image (homogeneousBasisWeight K σ))
        (g := homogeneousBasisWeight K σ)
        (f := fun k ↦ g k • homogeneousBasisVec K σ k)
        (fun k hk ↦ Finset.mem_image_of_mem _ hk)).trans hg
    have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule_iSupIndep K σ)
      (s.image (homogeneousBasisWeight K σ)) v hv_mem hv_sum
    intro n
    by_cases hn : n ∈ s.image (homogeneousBasisWeight K σ)
    · exact hind n hn
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      exfalso
      exact hn (Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩)
  rcases idx with i | ⟨m, j⟩
  · have h1 := hdecomp 1
    let s₁ : Finset σ := s.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    have hsum₁ : (∑ a ∈ s₁, g (Sum.inl a) • FreeLieAlgebra.of K a) = 0 := by
      rw [← h1]
      refine Finset.sum_bij (fun a _ ↦ Sum.inl a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ Sum.inl.inj h)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp ha, rfl⟩
      · rcases Finset.mem_filter.mp hk with ⟨hks, hkw⟩
        rcases k with a | ⟨⟨m, hm⟩, j⟩
        · exact ⟨a, Finset.mem_preimage.mpr hks, rfl⟩
        · simp only [homogeneousBasisWeight_inr] at hkw; omega
    exact (linearIndependent_iff'.mp (linearIndependent_of K σ)) s₁ (fun a ↦ g (Sum.inl a))
      hsum₁ i (Finset.mem_preimage.mpr hidx)
  · have hm := hdecomp m.val
    let b := Module.Basis.ofVectorSpace K (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val)
    let emb : Module.Basis.ofVectorSpaceIndex K
        (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val) → HomogeneousBasisIndex K σ :=
      fun a ↦ Sum.inr ⟨m, a⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ by cases h; rfl
    let sm := s.preimage emb (Set.injOn_of_injective hemb)
    have hsum_m : (∑ a ∈ sm, g (emb a) • b a) = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum, ← hm]
      refine Finset.sum_bij (fun a _ ↦ emb a) (fun a ha ↦ ?_)
        (fun _ _ _ _ h ↦ hemb h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp ha, rfl⟩
      · rcases Finset.mem_filter.mp hk with ⟨hks, hkw⟩
        rcases k with a | ⟨m', j'⟩
        · have hm2 := m.property; simp only [homogeneousBasisWeight_inl] at hkw; omega
        · have hmm' : m' = m := Subtype.ext hkw
          subst hmm'
          exact ⟨j', Finset.mem_preimage.mpr hks, rfl⟩
    exact (linearIndependent_iff'.mp b.linearIndependent) sm (fun a ↦ g (emb a))
      hsum_m j (Finset.mem_preimage.mpr hidx)

private lemma span_range_homogeneousBasisVec :
    Submodule.span K (Set.range (homogeneousBasisVec K σ)) = ⊤ := by
  rw [eq_top_iff, ← TauCeti.FreeLieAlgebra.iSup_homogeneousSubmodule_eq_top K σ]
  refine iSup_le fun n ↦ ?_
  match n with
  | 0 =>
    rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_zero]
    exact bot_le
  | 1 =>
    rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_one, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  | k + 2 =>
    let m : {r : ℕ // 2 ≤ r} := ⟨k + 2, Nat.le_add_left 2 k⟩
    let b := Module.Basis.ofVectorSpace K (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val)
    intro x hx
    have hspan : (⟨x, hx⟩ : TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val) ∈
        Submodule.span K (Set.range b) := by
      rw [b.span_eq]; exact Submodule.mem_top
    have hmap : x ∈ (Submodule.span K (Set.range b)).map
        (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val).subtype :=
      ⟨⟨x, hx⟩, hspan, rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨Sum.inr ⟨m, j⟩, rfl⟩

/-- A homogeneous `K`-basis of `FreeLieAlgebra K σ` indexed by `HomogeneousBasisIndex K σ`,
extending the degree-`1` generators `FreeLieAlgebra.of K i` by vector-space bases of the higher
homogeneous pieces of degree `≥ 2`. -/
noncomputable def homogeneousBasis :
    Module.Basis (HomogeneousBasisIndex K σ) K (FreeLieAlgebra K σ) :=
  Module.Basis.mk (linearIndependent_homogeneousBasisVec K σ)
    (span_range_homogeneousBasisVec K σ).ge

/-- Evaluating `FreeLieAlgebra.homogeneousBasis K σ` at a degree-`1` index `Sum.inl i` returns
`FreeLieAlgebra.of K i`. -/
@[simp, grind =]
theorem homogeneousBasis_inl (i : σ) :
    homogeneousBasis K σ (Sum.inl i) = FreeLieAlgebra.of K i := by
  rw [homogeneousBasis, Module.Basis.mk_apply]
  rfl

/-- Evaluating `FreeLieAlgebra.homogeneousBasis K σ` at a higher-degree index `Sum.inr ⟨m, j⟩`
returns the `j`-th basis vector of `TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.1`. -/
@[simp, grind =]
theorem homogeneousBasis_inr (m : {k : ℕ // 2 ≤ k})
    (j : Module.Basis.ofVectorSpaceIndex K
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val)) :
    homogeneousBasis K σ (Sum.inr ⟨m, j⟩) =
      (Module.Basis.ofVectorSpace K
        (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.val) j : FreeLieAlgebra K σ) := by
  rw [homogeneousBasis, Module.Basis.mk_apply]
  rfl

/-- Every basis vector `homogeneousBasis K σ idx` is homogeneous of degree
`homogeneousBasisWeight K σ idx`. -/
theorem homogeneousBasis_mem_homogeneousSubmodule (idx : HomogeneousBasisIndex K σ) :
    homogeneousBasis K σ idx ∈
      TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (homogeneousBasisWeight K σ idx) := by
  rw [homogeneousBasis, Module.Basis.mk_apply]
  exact homogeneousBasisVec_mem K σ idx

end HomogeneousBasis

end FreeLieAlgebra

namespace FreePoissonAlgebra

section WeightedPolynomialRealization

variable (K σ : Type*) [Field K]

/-- Weighted polynomial realization of `FreePoissonAlgebra K σ` over any field `K`, induced by
`FreeLieAlgebra.homogeneousBasis K σ`. -/
noncomputable def equivMvPolynomial :
    FreePoissonAlgebra K σ ≃ₐ[K]
      MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K :=
  SymmetricAlgebra.equivMvPolynomial (FreeLieAlgebra.homogeneousBasis K σ)

/-- Definitional characterization of `FreePoissonAlgebra.equivMvPolynomial`. -/
theorem equivMvPolynomial_def :
    equivMvPolynomial K σ =
      SymmetricAlgebra.equivMvPolynomial (FreeLieAlgebra.homogeneousBasis K σ) := by
  rfl

/-- `equivMvPolynomial K σ` sends the generator `of K i` to `MvPolynomial.X (Sum.inl i)`. -/
@[simp, grind =]
theorem equivMvPolynomial_of (i : σ) :
    equivMvPolynomial K σ (of K i) = MvPolynomial.X (Sum.inl i) := by
  rw [equivMvPolynomial_def, of_def, ← FreeLieAlgebra.homogeneousBasis_inl K σ i,
    SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- `equivMvPolynomial K σ` sends `SymmetricAlgebra.ι K _ (homogeneousBasis K σ idx)` to
`MvPolynomial.X idx`. -/
@[simp, grind =]
theorem equivMvPolynomial_ι_homogeneousBasis (idx : FreeLieAlgebra.HomogeneousBasisIndex K σ) :
    equivMvPolynomial K σ
        (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (FreeLieAlgebra.homogeneousBasis K σ idx)) =
      MvPolynomial.X idx :=
  SymmetricAlgebra.equivMvPolynomial_ι_apply (FreeLieAlgebra.homogeneousBasis K σ) idx

/-- The inverse `(equivMvPolynomial K σ).symm` sends `MvPolynomial.X (Sum.inl i)` to `of K i`. -/
@[grind =]
theorem equivMvPolynomial_symm_X_inl (i : σ) :
    (equivMvPolynomial K σ).symm (MvPolynomial.X (Sum.inl i)) = of K i := by
  rw [equivMvPolynomial_def, SymmetricAlgebra.equivMvPolynomial_symm_X,
    FreeLieAlgebra.homogeneousBasis_inl, of_def]

/-- The inverse `(equivMvPolynomial K σ).symm` sends `MvPolynomial.X idx` to
`SymmetricAlgebra.ι K _ (homogeneousBasis K σ idx)`. -/
@[simp, grind =]
theorem equivMvPolynomial_symm_X (idx : FreeLieAlgebra.HomogeneousBasisIndex K σ) :
    (equivMvPolynomial K σ).symm (MvPolynomial.X idx) =
      SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (FreeLieAlgebra.homogeneousBasis K σ idx) :=
  SymmetricAlgebra.equivMvPolynomial_symm_X (FreeLieAlgebra.homogeneousBasis K σ) idx

private lemma equivMvPolynomial_symm_mem_homogeneousSubmodule {n : ℕ}
    {p : MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K}
    (hp : p ∈ MvPolynomial.weightedHomogeneousSubmodule K
      (FreeLieAlgebra.homogeneousBasisWeight K σ) n) :
    (equivMvPolynomial K σ).symm p ∈ homogeneousSubmodule K σ n := by
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact (homogeneousSubmodule K σ _).add_mem hp hq
  | monomial d c hd =>
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod, ← MvPolynomial.algebraMap_eq,
      AlgEquiv.commutes]
    have hC : algebraMap K (FreePoissonAlgebra K σ) c ∈ homogeneousSubmodule K σ 0 :=
      SetLike.algebraMap_mem_graded (homogeneousSubmodule K σ) c
    have hprod : (∏ i ∈ d.support,
          (equivMvPolynomial K σ).symm (MvPolynomial.X i ^ d i)) ∈
        homogeneousSubmodule K σ
          (∑ i ∈ d.support, d i * FreeLieAlgebra.homogeneousBasisWeight K σ i) := by
      classical
      induction d.support using Finset.induction_on with
      | empty =>
        simpa only [Finset.prod_empty, Finset.sum_empty] using
          (SetLike.GradedOne.one_mem (A := homogeneousSubmodule K σ))
      | insert i s his ih =>
        rw [Finset.prod_insert his, Finset.sum_insert his, map_pow, equivMvPolynomial_symm_X]
        have h1 : SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
            (FreeLieAlgebra.homogeneousBasis K σ i) ∈
            homogeneousSubmodule K σ (FreeLieAlgebra.homogeneousBasisWeight K σ i) :=
          ι_mem_homogeneousSubmodule
            (FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ i)
        have hpow : (SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
            (FreeLieAlgebra.homogeneousBasis K σ i)) ^ d i ∈
            homogeneousSubmodule K σ (d i * FreeLieAlgebra.homogeneousBasisWeight K σ i) := by
          simpa only [smul_eq_mul] using SetLike.pow_mem_graded (d i) h1
        exact SetLike.GradedMul.mul_mem hpow ih
    have hwt : ∑ i ∈ d.support, d i * FreeLieAlgebra.homogeneousBasisWeight K σ i = n := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hd
    have hmul := SetLike.GradedMul.mul_mem hC (hwt ▸ hprod)
    simpa only [zero_add] using hmul

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- `equivMvPolynomial K σ` is a graded `K`-algebra equivalence between `homogeneousSubmodule K σ`
and `MvPolynomial.weightedHomogeneousSubmodule K (FreeLieAlgebra.homogeneousBasisWeight K σ)`:
for every `n : ℕ` and `a : FreePoissonAlgebra K σ`, `equivMvPolynomial K σ a` is weighted
homogeneous of degree `n` if and only if `a ∈ homogeneousSubmodule K σ n`. -/
theorem equivMvPolynomial_mem_weightedHomogeneousSubmodule_iff (n : ℕ)
    (a : FreePoissonAlgebra K σ) :
    equivMvPolynomial K σ a ∈
        MvPolynomial.weightedHomogeneousSubmodule K
          (FreeLieAlgebra.homogeneousBasisWeight K σ) n ↔
      a ∈ homogeneousSubmodule K σ n := by
  have hsymm : ∀ ⦃k : ℕ⦄ ⦃p : MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K⦄,
      p ∈ MvPolynomial.weightedHomogeneousSubmodule K
        (FreeLieAlgebra.homogeneousBasisWeight K σ) k →
      (equivMvPolynomial K σ).symm p ∈ homogeneousSubmodule K σ k :=
    fun _ _ hp ↦ equivMvPolynomial_symm_mem_homogeneousSubmodule K σ hp
  have hiff := AlgEquiv.map_mem_iff_of_graded
    (MvPolynomial.weightedHomogeneousSubmodule K (FreeLieAlgebra.homogeneousBasisWeight K σ))
    (homogeneousSubmodule K σ) (equivMvPolynomial K σ).symm hsymm
    (i := n) (x := equivMvPolynomial K σ a)
  simpa only [AlgEquiv.symm_apply_apply] using hiff.symm

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- `equivMvPolynomial K σ` identifies the `d`-th Veronese subalgebra of `FreePoissonAlgebra K σ`
with the `d`-th Veronese subalgebra of the weighted polynomial ring
`MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K`. -/
theorem equivMvPolynomial_mem_veroneseSubalgebra_iff (d : ℕ) (a : FreePoissonAlgebra K σ) :
    equivMvPolynomial K σ a ∈
        GradedAlgebra.veroneseSubalgebra
          (MvPolynomial.weightedHomogeneousSubmodule K
            (FreeLieAlgebra.homogeneousBasisWeight K σ)) d ↔
      a ∈ GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d := by
  let φ : homogeneousSubmodule K σ →+*ᵍ
      MvPolynomial.weightedHomogeneousSubmodule K (FreeLieAlgebra.homogeneousBasisWeight K σ) :=
    { toRingHom := (equivMvPolynomial K σ).toRingHom
      map_mem := fun {k x} hx ↦
        (equivMvPolynomial_mem_weightedHomogeneousSubmodule_iff K σ k x).mpr hx }
  have hdecomp : ∀ k : ℕ,
      (DirectSum.decompose
          (MvPolynomial.weightedHomogeneousSubmodule K
            (FreeLieAlgebra.homogeneousBasisWeight K σ))
          (equivMvPolynomial K σ a) k :
        MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K) =
      equivMvPolynomial K σ
        (DirectSum.decompose (homogeneousSubmodule K σ) a k : FreePoissonAlgebra K σ) := fun k ↦
    (φ.map_directSumDecompose (x := a) (i := k)).symm
  rw [GradedAlgebra.mem_veroneseSubalgebra_iff, GradedAlgebra.mem_veroneseSubalgebra_iff]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  rw [hdecomp k, map_eq_zero_iff _ (equivMvPolynomial K σ).injective]

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Canonical `K`-algebra isomorphism restricting `equivMvPolynomial K σ` to the `d`-th Veronese
subalgebra of `FreePoissonAlgebra K σ`. -/
noncomputable def veroneseEquivMvPolynomial (d : ℕ) :
    GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d ≃ₐ[K]
      GradedAlgebra.veroneseSubalgebra
        (MvPolynomial.weightedHomogeneousSubmodule K
          (FreeLieAlgebra.homogeneousBasisWeight K σ)) d where
  toFun x := ⟨equivMvPolynomial K σ x.val,
    (equivMvPolynomial_mem_veroneseSubalgebra_iff K σ d x.val).mpr x.property⟩
  invFun y := ⟨(equivMvPolynomial K σ).symm y.val,
    (equivMvPolynomial_mem_veroneseSubalgebra_iff K σ d ((equivMvPolynomial K σ).symm y.val)).mp
      (by simpa only [AlgEquiv.apply_symm_apply] using y.property)⟩
  left_inv x := Subtype.ext ((equivMvPolynomial K σ).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((equivMvPolynomial K σ).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul (equivMvPolynomial K σ) x.val y.val)
  map_add' x y := Subtype.ext (map_add (equivMvPolynomial K σ) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (equivMvPolynomial K σ) c x.val)

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Coercion of `veroneseEquivMvPolynomial K σ d x` agrees with `equivMvPolynomial K σ x`. -/
@[simp, grind =]
theorem coe_veroneseEquivMvPolynomial_apply (d : ℕ)
    (x : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d) :
    ((veroneseEquivMvPolynomial K σ d x :
        GradedAlgebra.veroneseSubalgebra
          (MvPolynomial.weightedHomogeneousSubmodule K
            (FreeLieAlgebra.homogeneousBasisWeight K σ)) d) :
      MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K) =
      equivMvPolynomial K σ x := by
  rfl

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- Coercion of `(veroneseEquivMvPolynomial K σ d).symm y` agrees with
`(equivMvPolynomial K σ).symm y`. -/
@[simp, grind =]
theorem coe_veroneseEquivMvPolynomial_symm_apply (d : ℕ)
    (y : GradedAlgebra.veroneseSubalgebra
      (MvPolynomial.weightedHomogeneousSubmodule K
        (FreeLieAlgebra.homogeneousBasisWeight K σ)) d) :
    (((veroneseEquivMvPolynomial K σ d).symm y :
        GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d) :
      FreePoissonAlgebra K σ) = (equivMvPolynomial K σ).symm y := by
  rfl

end WeightedPolynomialRealization

/-! ### 5. Positive and negative witnesses over `ℚ` and `Fin 2` -/

section RatFinTwoWitnesses

/-- Positive non-degeneracy witness: in `FreePoissonAlgebra ℚ (Fin 2)`, the bracket
`{of ℚ 0, of ℚ 1}` is nonzero. -/
theorem bracket_of_zero_one_rat_ne_zero :
    bracket ℚ (Fin 2) (of ℚ (0 : Fin 2)) (of ℚ (1 : Fin 2)) ≠ 0 := by
  let H := SymmetricAlgebra ℚ (TauCeti.heisenberg ℚ)
  let hB : (SymmetricAlgebra.liePoissonBracket ℚ (TauCeti.heisenberg ℚ)).IsPoissonBracket :=
    SymmetricAlgebra.isPoissonBracket_liePoissonBracket
  let f : Fin 2 → H
    | 0 => SymmetricAlgebra.ι ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenbergX ℚ)
    | 1 => SymmetricAlgebra.ι ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenbergY ℚ)
  intro hzero
  have hmap := congrArg (lift hB f) hzero
  rw [(LinearMap.isPoissonAlgHom_iff _ _ _).mp (isPoissonAlgHom_lift hB f),
    lift_of, lift_of, map_zero] at hmap
  exact SymmetricAlgebra.liePoissonBracket_heisenbergX_heisenbergY_ne_zero ℚ hmap

/-- Negative Veronese membership witness: the degree-`1` generator `of ℚ 0` does not belong to the
`2`-nd Veronese subalgebra of `FreePoissonAlgebra ℚ (Fin 2)`. -/
theorem of_zero_notMem_veroneseSubalgebra_two_rat :
    of ℚ (0 : Fin 2) ∉
      GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule ℚ (Fin 2)) 2 := by
  intro hmem
  have h1 : (DirectSum.decompose (homogeneousSubmodule ℚ (Fin 2)) (of ℚ (0 : Fin 2)) 1 :
      FreePoissonAlgebra ℚ (Fin 2)) = 0 :=
    (GradedAlgebra.mem_veroneseSubalgebra_iff (homogeneousSubmodule ℚ (Fin 2))).mp hmem 1
      (by decide)
  rw [DirectSum.decompose_of_mem_same _ (of_mem_homogeneousSubmodule_one (0 : Fin 2))] at h1
  have hX := congrArg (equivMvPolynomial ℚ (Fin 2)) h1
  rw [equivMvPolynomial_of, map_zero] at hX
  exact MvPolynomial.X_ne_zero (Sum.inl (0 : Fin 2)) hX

/-- Positive Veronese membership witness: the square `(of ℚ 0) ^ 2` has degree `2` and therefore
belongs to the `2`-nd Veronese subalgebra of `FreePoissonAlgebra ℚ (Fin 2)`. -/
theorem of_zero_sq_mem_veroneseSubalgebra_two_rat :
    of ℚ (0 : Fin 2) ^ 2 ∈
      GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule ℚ (Fin 2)) 2 :=
  GradedAlgebra.mem_veroneseSubalgebra_of_mem dvd_rfl <| by
    simpa only [sq] using SetLike.GradedMul.mul_mem
      (of_mem_homogeneousSubmodule_one (R := ℚ) (0 : Fin 2))
      (of_mem_homogeneousSubmodule_one (R := ℚ) (0 : Fin 2))

/-- Positive bracket-degree witness: `{of ℚ 0, of ℚ 1}` has degree `2` and therefore belongs to
the `2`-nd Veronese subalgebra of `FreePoissonAlgebra ℚ (Fin 2)`. -/
theorem bracket_of_zero_one_mem_veroneseSubalgebra_two_rat :
    bracket ℚ (Fin 2) (of ℚ (0 : Fin 2)) (of ℚ (1 : Fin 2)) ∈
      GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule ℚ (Fin 2)) 2 :=
  GradedAlgebra.mem_veroneseSubalgebra_of_mem dvd_rfl <|
    bracket_mem_homogeneousSubmodule
      (of_mem_homogeneousSubmodule_one (R := ℚ) (0 : Fin 2))
      (of_mem_homogeneousSubmodule_one (R := ℚ) (1 : Fin 2))

end RatFinTwoWitnesses

end FreePoissonAlgebra
