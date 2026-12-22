module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.DiskSphere

/-!
# The Relative Universal Coefficient Theorem in Singular Cohomology

For any topological pair `P = (X, A)`, the relative singular chain complex `C_•(X, A; R)` is a
degreewise retract of the ambient singular chain complex `C_•(X; R)`, so its terms are projective
whenever `R` is projective over a commutative ring `k` (`SSetPair.projective_chainComplex_X`).
Applying the algebraic universal coefficient sequence (`TauCeti.ChainComplex.extToHomology`,
`TauCeti.ChainComplex.kronecker`, `TauCeti.ChainComplex.kroneckerSection`) to `C_•(X, A; R)` yields
the complete Universal Coefficient Theorem for relative singular cohomology in `TopPair`:

1. **Unconditional degree-zero, full-pair, and injective equivalences**:
   In any `k`-linear abelian category `C` with small coproducts, the degree-zero relative Kronecker
   map `H⁰(X, A; R, M) →ₗ[k] (H₀(X, A; R) ⟶ M)` is bijective (`TopPair.singularKroneckerZeroEquiv`),
   so `H⁰(X, A; R, M) = 0` whenever `X` is path-connected and `A` is nonempty
   (`TopPair.isZero_singularCohomology_zero`), while `Hⁿ(X, X; R, M) = 0` unconditionally in every
   degree `n` (`TopPair.isZero_singularCohomology_ofSubset_univ`). The relative Kronecker map is
   natural in target-coefficient morphisms (`TopPair.singularKronecker_coefficient_naturality` from
   `TauCeti`) and is a `k`-linear equivalence in every degree whenever `M` is injective
   (`TopPair.singularKroneckerEquiv`). Over any commutative ring `k` with projective `R`, injective
   coefficient homomorphisms induce injective maps on relative cohomology below the first
   non-projective relative homology
   (`TopPair.injective_homologyMap_linearYonedaObjMap_of_projective_homology_lt`), and in degree `1`
   whenever `X` is path-connected and `A` is nonempty
   (`TopPair.injective_homologyMap_linearYonedaObjMap_one`).
2. **Split relative universal coefficient sequence over hereditary rings**:
   When every `k`-module has projective dimension at most `1` (for example over any principal ideal
   domain such as `ℤ`) and `R` is projective over `k`, there is a split short exact sequence
   `0 ⟶ Ext¹_k(Hₙ(X, A; R), M) ⟶ Hⁿ⁺¹(X, A; R, M) ⟶ Hom_k(Hₙ₊₁(X, A; R), M) ⟶ 0` assembled from
   `TopPair.singularExtToCohomology` and `TopPair.singularKronecker`, split by
   `TopPair.singularKroneckerSection` into `TopPair.singularUniversalCoefficientEquiv`.
3. **Naturality and `π`-compatibility**:
   `TopPair.singularExtToCohomology` is natural under morphisms of pairs
   (`TopPair.singularExtToCohomology_naturality`), intertwines `TopPair.singularCohomologyπ` and
   `TopPair.singularHomologyπ` with `TopCat.singularExtToCohomology`
   (`TopPair.singularCohomologyπ_singularExtToCohomology`), and is natural in target-coefficient
   morphisms (`TopPair.singularExtToCohomology_coefficient_naturality`, alongside
   `TopCat.singularExtToCohomology_coefficient_naturality`).
4. **Disk–boundary equivalences and witnesses**:
   For `(Dⁿ, ∂Dⁿ)`, relative cohomology is `Hom_k(R, M)` in degree `n`
   (`TopPair.singularCohomologyDiskBoundaryPairEquiv`) and vanishes in all other degrees
   (`TopPair.isZero_singularCohomology_diskBoundaryPair_of_ne`), yielding explicit integral
   non-vacuity and non-tautology witnesses on `(D¹, ∂D¹)` versus `(D¹, D¹)`.

## Main declarations

* `TopPair.singularKronecker_bijective_zero`, `TopPair.singularKroneckerZeroEquiv`: unconditional
  degree-zero relative Kronecker equivalence `H⁰(X, A; R, M) ≃ₗ[k] (H₀(X, A; R) ⟶ M)`.
* `TopPair.isZero_singularCohomology_zero`, `TopPair.isZero_singularCohomology_ofSubset_univ`:
  degree-zero vanishing for path-connected ambient spaces modulo nonempty subspaces, and all-degree
  vanishing for `(X, X)`.
* `TopPair.singularKroneckerEquiv`: injective-coefficient equivalence
  `Hⁿ(X, A; R, M) ≃ₗ[k] (Hₙ(X, A; R) ⟶ M)`.
* `TopPair.injective_homologyMap_linearYonedaObjMap_of_projective_homology_lt`,
  `TopPair.singularKronecker_bijective_one`, `TopPair.injective_homologyMap_linearYonedaObjMap_one`:
  injectivity of coefficient pushforwards below the first non-projective relative homology and in
  degree `1`.
* `TopPair.singularExtToCohomology`, `TopPair.singularExtToCohomology_extClass_comp_mk₀`,
  `TopPair.singularExtToCohomology_injective`,
  `TopPair.exact_singularExtToCohomology_singularKronecker`:
  relative `Ext¹` inclusion and exactness.
* `TopPair.singularKroneckerSection`, `TopPair.singularKronecker_surjective`,
  `TopPair.singularUniversalCoefficientEquiv`: relative Kronecker section and direct-sum splitting
  `Hⁿ⁺¹(X, A; R, M) ≃ₗ[k] Ext¹_k(Hₙ(X, A; R), M) × (Hₙ₊₁(X, A; R) ⟶ M)`.
* `TopPair.singularExtToCohomology_naturality`,
  `TopPair.singularCohomologyπ_singularExtToCohomology`,
  `TopPair.singularExtToCohomology_coefficient_naturality`,
  `TopCat.singularExtToCohomology_coefficient_naturality`: pair, relative-to-absolute, and
  target-coefficient naturality of the `Ext¹` inclusion.
* `TopPair.projective_singularHomology_diskBoundaryPair`,
  `TopPair.singularCohomologyDiskBoundaryPairEquiv`,
  `TopPair.isZero_singularCohomology_diskBoundaryPair_of_ne`,
  `TopPair.isZero_singularCohomology_diskBoundaryPair_one_int_zero`,
  `TopPair.nontrivial_singularCohomology_diskBoundaryPair_one_int_one`,
  `TopPair.isZero_singularCohomology_ofSubset_univ_disk_one_int_one`: disk–boundary cohomology and
  integral witnesses.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Abelian

universe w v u

namespace TopPair

section Categorical

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] {R M : C}

/-- **The relative universal coefficient theorem in degree zero**: for every coefficient object `M`,
the relative Kronecker map `H⁰(X, A; R, M) →ₗ[k] (H₀(X, A; R) ⟶ M)` is bijective, since no
differential leaves the degree-zero relative singular chains. -/
theorem singularKronecker_bijective_zero (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] :
    Function.Bijective (P.singularKronecker (R := R) (M := M) k 0) := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_bijective_of_isIso 0

/-- **The degree-zero relative Kronecker equivalence** `H⁰(X, A; R, M) ≃ₗ[k] (H₀(X, A; R) ⟶ M)`,
induced unconditionally by evaluation of relative `0`-cocycles on relative `0`-cycles. -/
def singularKroneckerZeroEquiv (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] :
    P.singularCohomology R k M 0 ≃ₗ[k] (P.singularHomology R 0 ⟶ M) :=
  LinearEquiv.ofBijective (P.singularKronecker (R := R) (M := M) k 0)
    (P.singularKronecker_bijective_zero k)

/-- `TopPair.singularKroneckerZeroEquiv` is `LinearEquiv.ofBijective` applied to the degree-zero
relative Kronecker map. -/
lemma singularKroneckerZeroEquiv_def (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] :
    P.singularKroneckerZeroEquiv (R := R) (M := M) k =
      LinearEquiv.ofBijective (P.singularKronecker (R := R) (M := M) k 0)
        (P.singularKronecker_bijective_zero k) :=
  (rfl)

/-- The forward map of `TopPair.singularKroneckerZeroEquiv` is the degree-zero relative Kronecker
pairing. -/
@[simp, grind =]
lemma singularKroneckerZeroEquiv_apply (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    (α : P.singularCohomology R k M 0) :
    P.singularKroneckerZeroEquiv k α = P.singularKronecker k 0 α :=
  (rfl)

/-- Composing the degree-zero relative Kronecker pairing with
`(P.singularKroneckerZeroEquiv k).symm` is the identity. -/
@[simp, grind =]
lemma singularKronecker_singularKroneckerZeroEquiv_symm (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] (φ : P.singularHomology R 0 ⟶ M) :
    P.singularKronecker k 0 ((P.singularKroneckerZeroEquiv k).symm φ) = φ :=
  (P.singularKroneckerZeroEquiv k).apply_symm_apply φ

/-- Composing `(P.singularKroneckerZeroEquiv k).symm` with the degree-zero relative Kronecker
pairing is the identity. -/
@[simp, grind =]
lemma singularKroneckerZeroEquiv_symm_singularKronecker (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] (α : P.singularCohomology R k M 0) :
    (P.singularKroneckerZeroEquiv k).symm (P.singularKronecker k 0 α) = α :=
  (P.singularKroneckerZeroEquiv k).symm_apply_apply α

/-- **Degree-zero relative singular cohomology vanishes** whenever the ambient space is
path-connected and the subspace is nonempty, unconditionally for all coefficient objects `R` and
`M`. -/
theorem isZero_singularCohomology_zero (P : TopPair.{w}) (R : C) (k : Type*) [Ring k] [Linear k C]
    (M : C) [PathConnectedSpace P.fst] [Nonempty P.snd] :
    IsZero (P.singularCohomology R k M 0) := by
  have hH0 : IsZero (P.singularHomology R 0) := P.isZero_singularHomology_zero R
  have : Subsingleton (P.singularHomology R 0 ⟶ M) := ⟨hH0.eq_of_src⟩
  have : Subsingleton (P.singularCohomology R k M 0) :=
    (P.singularKronecker_bijective_zero (R := R) (M := M) k).1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- **Relative singular cohomology of `(X, X)` vanishes** in every degree `n` for all coefficient
objects `R` and `M`. -/
theorem isZero_singularCohomology_ofSubset_univ (X : TopCat.{w}) (R : C) (k : Type*) [Ring k]
    [Linear k C] (M : C) (n : ℕ) :
    IsZero ((TopPair.ofSubset (Set.univ : Set X)).singularCohomology R k M n) := by
  let P := TopPair.ofSubset (Set.univ : Set X)
  have hπ0 : P.singularCohomologyπ R k M n = 0 :=
    TopPair.singularCohomologyπ_ofSubset_univ X n
  have hmono : Mono (P.singularCohomologyπ R k M n) := by
    cases n with
    | zero => infer_instance
    | succ m =>
      let r : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, by fun_prop⟩
      have hmr : P.map ≫ r = 𝟙 P.snd := TopCat.ext fun _ ↦ Subtype.ext rfl
      have hepi : Epi (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map m) := by
        refine (IsSplitEpi.mk' ⟨TopCat.singularCohomologyMap r m, ?_⟩).epi
        rw [← TopCat.singularCohomologyMap_comp, hmr, TopCat.singularCohomologyMap_id]
      have hδ : P.singularCohomologyδ R k M m (m + 1) rfl = 0 := by
        rw [← cancel_epi (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map m),
          P.singularCohomologyMap_comp_singularCohomologyδ R k M m (m + 1) rfl, comp_zero]
      exact (P.singularCohomology_exact_relative R k M m (m + 1) rfl).mono_g hδ
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (P.singularCohomologyπ R k M n),
    Category.id_comp, zero_comp, hπ0]

/-- **The relative Kronecker equivalence for injective coefficients**: when `M` is an injective
object, the relative Kronecker map is a `k`-linear equivalence
`Hⁿ(X, A; R, M) ≃ₗ[k] (Hₙ(X, A; R) ⟶ M)` in every degree `n`. -/
def singularKroneckerEquiv (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] [Injective M]
    (n : ℕ) :
    P.singularCohomology R k M n ≃ₗ[k] (P.singularHomology R n ⟶ M) :=
  TauCeti.ChainComplex.kroneckerEquiv k (P.singularChainComplex R) M n

/-- `TopPair.singularKroneckerEquiv` is the algebraic `TauCeti.ChainComplex.kroneckerEquiv` of the
relative singular chain complex. -/
lemma singularKroneckerEquiv_def (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] [Injective M]
    (n : ℕ) :
    P.singularKroneckerEquiv (R := R) (M := M) k n =
      TauCeti.ChainComplex.kroneckerEquiv k (P.singularChainComplex R) M n :=
  (rfl)

/-- The forward map of `TopPair.singularKroneckerEquiv` is the relative Kronecker pairing. -/
@[simp, grind =]
lemma singularKroneckerEquiv_apply (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] [Injective M]
    (n : ℕ) (α : P.singularCohomology R k M n) :
    P.singularKroneckerEquiv k n α = P.singularKronecker k n α := by
  rw [singularKroneckerEquiv_def, singularKronecker_def]
  exact TauCeti.ChainComplex.kroneckerEquiv_apply n α

/-- Composing the relative Kronecker pairing with `(P.singularKroneckerEquiv k n).symm` is the
identity. -/
@[simp, grind =]
lemma singularKronecker_singularKroneckerEquiv_symm (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] [Injective M] (n : ℕ) (φ : P.singularHomology R n ⟶ M) :
    P.singularKronecker k n ((P.singularKroneckerEquiv k n).symm φ) = φ := by
  rw [← singularKroneckerEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Composing `(P.singularKroneckerEquiv k n).symm` with the relative Kronecker pairing is the
identity. -/
@[simp, grind =]
lemma singularKroneckerEquiv_symm_singularKronecker (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] [Injective M] (n : ℕ) (α : P.singularCohomology R k M n) :
    (P.singularKroneckerEquiv k n).symm (P.singularKronecker k n α) = α := by
  rw [← singularKroneckerEquiv_apply, LinearEquiv.symm_apply_apply]

end Categorical

section ProjectiveHomologyBelow

variable {k : Type w} [CommRing k] (P : TopPair.{w}) {R : ModuleCat.{w} k} [Module.Projective k R]

/-- **Injective coefficient maps are injective on relative cohomology below the first non-projective
relative homology**: over any commutative ring `k` with projective `R`, if `Hⱼ(X, A; R)` is
projective for all `j < n`, then any injective `k`-linear map `g : M ⟶ M'` induces an injective map
`Hⁿ(X, A; R, M) → Hⁿ(X, A; R, M')`. -/
theorem injective_homologyMap_linearYonedaObjMap_of_projective_homology_lt
    {M M' : ModuleCat.{w} k} (g : M ⟶ M') (hg : Function.Injective g) (n : ℕ)
    (h : ∀ j < n, Projective (P.singularHomology R j)) :
    Function.Injective
      (HomologicalComplex.homologyMap
        ((P.singularChainComplex R).linearYonedaObjMap k g) n) := by
  have : Mono g := (ModuleCat.mono_iff_injective g).2 hg
  intro α β hαβ
  refine (P.singularKronecker_bijective_of_projective_homology_lt R M n h).1 ((cancel_mono g).1 ?_)
  rw [← singularKronecker_coefficient_naturality, ← singularKronecker_coefficient_naturality, hαβ]

/-- **The relative Kronecker map is bijective in degree `1`** over any commutative ring `k` with
projective `R` whenever `X` is path-connected and `A` is nonempty, because `H₀(X, A; R) = 0` is
projective. -/
theorem singularKronecker_bijective_one (M : ModuleCat.{w} k) [PathConnectedSpace P.fst]
    [Nonempty P.snd] :
    Function.Bijective (P.singularKronecker (R := R) (M := M) k 1) :=
  P.singularKronecker_bijective_of_projective_homology_lt R M 1 fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    exact (P.isZero_singularHomology_zero R).projective

/-- **Injective coefficient maps are injective on `H¹(X, A; R, -)`** over any commutative ring `k`
with projective `R` whenever `X` is path-connected and `A` is nonempty. -/
theorem injective_homologyMap_linearYonedaObjMap_one [PathConnectedSpace P.fst] [Nonempty P.snd]
    {M M' : ModuleCat.{w} k} (g : M ⟶ M') (hg : Function.Injective g) :
    Function.Injective
      (HomologicalComplex.homologyMap
        ((P.singularChainComplex R).linearYonedaObjMap k g) 1) :=
  P.injective_homologyMap_linearYonedaObjMap_of_projective_homology_lt g hg 1 fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    exact (P.isZero_singularHomology_zero R).projective

end ProjectiveHomologyBelow

end TopPair

namespace TopCat

section HereditaryCoefficientNaturality

variable {k : Type w} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (X : TopCat.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

variable {M} in
/-- **Target-coefficient naturality of `TopCat.singularExtToCohomology`**: over a hereditary
commutative ring `k` with projective `R`, pushing an extension class forward along `g : M ⟶ M'` and
including it into `Hⁿ⁺¹(X; R, M')` agrees with applying the induced coefficient pushforward to its
class in `Hⁿ⁺¹(X; R, M)`. -/
lemma singularExtToCohomology_coefficient_naturality {M' : ModuleCat.{w} k} (g : M ⟶ M') (n : ℕ)
    (e : Ext.{w} (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X) M 1) :
    X.singularExtToCohomology R M' n (e.comp (Ext.mk₀ g) (add_zero 1)) =
      HomologicalComplex.homologyMap
        (((toSSet.obj X).chainComplex R).linearYonedaObjMap k g) (n + 1)
        (X.singularExtToCohomology R M n e) := by
  rw [singularExtToCohomology_def, singularExtToCohomology_def]
  exact TauCeti.ChainComplex.extToHomology_coefficient_naturality
    (X := (toSSet.obj X).chainComplex R) g (n + 1) n e

end HereditaryCoefficientNaturality

end TopCat

namespace TopPair

section Hereditary

variable {k : Type w} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (P : TopPair.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- **The `Ext¹` inclusion of the relative universal coefficient sequence** over a hereditary
commutative ring `k` with projective `R`: the `k`-linear map
`Ext¹_k(Hₙ(X, A; R), M) →ₗ[k] Hⁿ⁺¹(X, A; R, M)` sending an extension class represented on relative
boundaries `β : Bₙ(X, A; R) ⟶ M` to the cohomology class of `Cₙ₊₁(X, A; R) ⟶ Bₙ(X, A; R) ⟶ M`. -/
def singularExtToCohomology (n : ℕ) :
    Ext.{w} (P.singularHomology R n) M 1 →ₗ[k] P.singularCohomology R k M (n + 1) :=
  TauCeti.ChainComplex.extToHomology k (P.singularChainComplex R) M (n + 1) n

/-- `TopPair.singularExtToCohomology` is the algebraic map `TauCeti.ChainComplex.extToHomology` of
the relative singular chain complex. -/
lemma singularExtToCohomology_def (n : ℕ) :
    P.singularExtToCohomology R M n =
      TauCeti.ChainComplex.extToHomology k (P.singularChainComplex R) M (n + 1) n :=
  (rfl)

/-- **Characterization of `TopPair.singularExtToCohomology` on relative boundary morphisms**: the
extension class in `Ext¹_k(Hₙ(X, A; R), M)` of `β : Bₙ(X, A; R) ⟶ M` maps to the cohomology class of
the relative cocycle `Cₙ₊₁(X, A; R) ⟶ Bₙ(X, A; R) ⟶ M`. -/
lemma singularExtToCohomology_extClass_comp_mk₀ (n : ℕ)
    (β : kernel ((P.singularChainComplex R).homologyπ n) ⟶ M)
    (φ : (P.singularCochainComplex R k M).cycles (n + 1))
    (hφ : (P.singularCochainComplex R k M).iCycles (n + 1) φ =
      (P.singularChainComplex R).toBoundaries (n + 1) n ≫ β) :
    P.singularExtToCohomology R M n
        ((TauCeti.kernelSequence_shortExact
          ((P.singularChainComplex R).homologyπ n)).extClass.comp (Ext.mk₀ β) (add_zero 1)) =
      (P.singularCochainComplex R k M).homologyπ (n + 1) φ :=
  TauCeti.ChainComplex.extToHomology_extClass_comp_mk₀ (n + 1) n β φ hφ

/-- **Injectivity in the relative universal coefficient sequence**: over a hereditary commutative
ring `k` with projective `R`, `Ext¹_k(Hₙ(X, A; R), M) →ₗ[k] Hⁿ⁺¹(X, A; R, M)` is injective. -/
theorem singularExtToCohomology_injective (n : ℕ) :
    Function.Injective (P.singularExtToCohomology R M n) :=
  TauCeti.ChainComplex.extToHomology_injective rfl

/-- **Exactness in the middle of the relative universal coefficient sequence**: over a hereditary
commutative ring `k` with projective `R`, a relative cohomology class in `Hⁿ⁺¹(X, A; R, M)`
evaluates to zero on `Hₙ₊₁(X, A; R)` if and only if it lies in the image of
`Ext¹_k(Hₙ(X, A; R), M)`. -/
theorem exact_singularExtToCohomology_singularKronecker (n : ℕ) :
    Function.Exact (P.singularExtToCohomology R M n)
      (P.singularKronecker (R := R) (M := M) k (n + 1)) := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.exact_extToHomology_kronecker rfl

/-- The relative Kronecker pairing annihilates the image of `TopPair.singularExtToCohomology`. -/
@[simp, grind =]
lemma singularKronecker_singularExtToCohomology (n : ℕ)
    (e : Ext.{w} (P.singularHomology R n) M 1) :
    P.singularKronecker k (n + 1) (P.singularExtToCohomology R M n e) = 0 :=
  (P.exact_singularExtToCohomology_singularKronecker R M n).apply_apply_eq_zero e

/-- **The relative Kronecker section** over a hereditary commutative ring `k` with projective `R`:
a `k`-linear right inverse `(Hₙ(X, A; R) ⟶ M) →ₗ[k] Hⁿ(X, A; R, M)` to the relative Kronecker map,
induced by a chosen retraction of the relative singular cycles. -/
def singularKroneckerSection (n : ℕ) :
    (P.singularHomology R n ⟶ M) →ₗ[k] P.singularCohomology R k M n :=
  TauCeti.ChainComplex.kroneckerSection k (P.singularChainComplex R) M n

/-- `TopPair.singularKroneckerSection` is the algebraic section
`TauCeti.ChainComplex.kroneckerSection` of the relative singular chain complex. -/
lemma singularKroneckerSection_def (n : ℕ) :
    P.singularKroneckerSection R M n =
      TauCeti.ChainComplex.kroneckerSection k (P.singularChainComplex R) M n :=
  (rfl)

/-- `TopPair.singularKroneckerSection` is a right inverse to the relative Kronecker pairing. -/
@[simp, grind =]
lemma singularKronecker_singularKroneckerSection (n : ℕ) (g : P.singularHomology R n ⟶ M) :
    P.singularKronecker k n (P.singularKroneckerSection R M n g) = g := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_kroneckerSection (X := P.singularChainComplex R) n g

/-- **Surjectivity in the relative universal coefficient sequence**: over a hereditary commutative
ring `k` with projective `R`, every morphism `Hₙ(X, A; R) ⟶ M` is the evaluation of a class in
`Hⁿ(X, A; R, M)`. -/
theorem singularKronecker_surjective (n : ℕ) :
    Function.Surjective (P.singularKronecker (R := R) (M := M) k n) :=
  fun g ↦
    ⟨P.singularKroneckerSection R M n g, P.singularKronecker_singularKroneckerSection R M n g⟩

/-- **The split relative universal coefficient equivalence** over a hereditary commutative ring `k`
with projective `R`: a `k`-linear decomposition
`Hⁿ⁺¹(X, A; R, M) ≃ₗ[k] Ext¹_k(Hₙ(X, A; R), M) × (Hₙ₊₁(X, A; R) ⟶ M)` built from
`TopPair.singularExtToCohomology`, `TopPair.singularKronecker`, and
`TopPair.singularKroneckerSection`. -/
def singularUniversalCoefficientEquiv (n : ℕ) :
    P.singularCohomology R k M (n + 1) ≃ₗ[k]
      Ext.{w} (P.singularHomology R n) M 1 × (P.singularHomology R (n + 1) ⟶ M) :=
  ((P.exact_singularExtToCohomology_singularKronecker R M n).splitSurjectiveEquiv
    (P.singularExtToCohomology_injective R M n)
    ⟨P.singularKroneckerSection R M (n + 1),
      LinearMap.ext (P.singularKronecker_singularKroneckerSection R M (n + 1))⟩).val

/-- `TopPair.singularUniversalCoefficientEquiv` is obtained from
`Function.Exact.splitSurjectiveEquiv` applied to the exact sequence of
`TopPair.singularExtToCohomology` and `TopPair.singularKronecker` with section
`TopPair.singularKroneckerSection`. -/
lemma singularUniversalCoefficientEquiv_def (n : ℕ) :
    P.singularUniversalCoefficientEquiv R M n =
      ((P.exact_singularExtToCohomology_singularKronecker R M n).splitSurjectiveEquiv
        (P.singularExtToCohomology_injective R M n)
        ⟨P.singularKroneckerSection R M (n + 1),
          LinearMap.ext (P.singularKronecker_singularKroneckerSection R M (n + 1))⟩).val :=
  (rfl)

/-- On the first summand `(e, 0)`, the inverse of `TopPair.singularUniversalCoefficientEquiv` is
`TopPair.singularExtToCohomology`. -/
@[simp, grind =]
lemma singularUniversalCoefficientEquiv_symm_inl (n : ℕ)
    (e : Ext.{w} (P.singularHomology R n) M 1) :
    (P.singularUniversalCoefficientEquiv R M n).symm (e, 0) = P.singularExtToCohomology R M n e :=
  (LinearMap.congr_fun
    ((P.exact_singularExtToCohomology_singularKronecker R M n).splitSurjectiveEquiv
      (P.singularExtToCohomology_injective R M n) _).property.left e).symm

/-- On the second summand `(0, g)`, the inverse of `TopPair.singularUniversalCoefficientEquiv` is
`TopPair.singularKroneckerSection`. -/
@[simp, grind =]
lemma singularUniversalCoefficientEquiv_symm_inr (n : ℕ)
    (g : P.singularHomology R (n + 1) ⟶ M) :
    (P.singularUniversalCoefficientEquiv R M n).symm (0, g) =
      P.singularKroneckerSection R M (n + 1) g := by
  let l : { l : (P.singularHomology R (n + 1) ⟶ M) →ₗ[k] P.singularCohomology R k M (n + 1) //
      P.singularKronecker k (n + 1) ∘ₗ l = .id } :=
    ⟨P.singularKroneckerSection R M (n + 1),
      LinearMap.ext (P.singularKronecker_singularKroneckerSection R M (n + 1))⟩
  let S := (P.exact_singularExtToCohomology_singularKronecker R M n).splitSurjectiveEquiv
    (P.singularExtToCohomology_injective R M n)
  calc (P.singularUniversalCoefficientEquiv R M n).symm (0, g)
      = (S.symm (S l)).val g := rfl
    _ = P.singularKroneckerSection R M (n + 1) g := by rw [Equiv.symm_apply_apply]

/-- The inverse of `TopPair.singularUniversalCoefficientEquiv` sums
`TopPair.singularExtToCohomology` on the first factor and `TopPair.singularKroneckerSection` on the
second factor. -/
lemma singularUniversalCoefficientEquiv_symm_apply (n : ℕ)
    (p : Ext.{w} (P.singularHomology R n) M 1 × (P.singularHomology R (n + 1) ⟶ M)) :
    (P.singularUniversalCoefficientEquiv R M n).symm p =
      P.singularExtToCohomology R M n p.1 + P.singularKroneckerSection R M (n + 1) p.2 := by
  conv_lhs => rw [← Prod.fst_add_snd p]
  rw [map_add, singularUniversalCoefficientEquiv_symm_inl,
    singularUniversalCoefficientEquiv_symm_inr]

/-- The second component of `TopPair.singularUniversalCoefficientEquiv` is the relative Kronecker
pairing. -/
@[simp, grind =]
lemma singularUniversalCoefficientEquiv_apply_snd (n : ℕ)
    (x : P.singularCohomology R k M (n + 1)) :
    (P.singularUniversalCoefficientEquiv R M n x).2 = P.singularKronecker k (n + 1) x :=
  (LinearMap.congr_fun
    ((P.exact_singularExtToCohomology_singularKronecker R M n).splitSurjectiveEquiv
      (P.singularExtToCohomology_injective R M n) _).property.right x).symm

/-- Applying `TopPair.singularUniversalCoefficientEquiv` to `TopPair.singularExtToCohomology`
recovers the first summand `(e, 0)`. -/
@[simp, grind =]
lemma singularUniversalCoefficientEquiv_singularExtToCohomology (n : ℕ)
    (e : Ext.{w} (P.singularHomology R n) M 1) :
    P.singularUniversalCoefficientEquiv R M n (P.singularExtToCohomology R M n e) = (e, 0) := by
  rw [← singularUniversalCoefficientEquiv_symm_inl, LinearEquiv.apply_symm_apply]

/-- Applying `TopPair.singularUniversalCoefficientEquiv` to `TopPair.singularKroneckerSection`
recovers the second summand `(0, g)`. -/
@[simp, grind =]
lemma singularUniversalCoefficientEquiv_singularKroneckerSection (n : ℕ)
    (g : P.singularHomology R (n + 1) ⟶ M) :
    P.singularUniversalCoefficientEquiv R M n (P.singularKroneckerSection R M (n + 1) g) =
      (0, g) := by
  rw [← singularUniversalCoefficientEquiv_symm_inr, LinearEquiv.apply_symm_apply]

variable {P} in
/-- **Pair naturality of `TopPair.singularExtToCohomology`**: for a morphism of topological pairs
`f : P ⟶ P'`, pulling an extension class back along `f_* : Hₙ(P; R) ⟶ Hₙ(P'; R)` and including it
into `Hⁿ⁺¹(P; R, M)` agrees with including it into `Hⁿ⁺¹(P'; R, M)` and pulling back along `f`. -/
lemma singularExtToCohomology_naturality {P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ)
    (e : Ext.{w} (P'.singularHomology R n) M 1) :
    P.singularExtToCohomology R M n
        ((Ext.mk₀ (TopPair.singularHomologyMap f R n)).comp e (zero_add 1)) =
      TopPair.singularCohomologyMap f (n + 1) (P'.singularExtToCohomology R M n e) :=
  TauCeti.ChainComplex.extToHomology_naturality (singularChainComplexMap f R) (n + 1) n e

/-- **Compatibility of `TopPair.singularExtToCohomology` with `π`**: applying the
relative-to-ambient morphism `Hⁿ⁺¹(X, A; R, M) ⟶ Hⁿ⁺¹(X; R, M)` to the image of
`e ∈ Ext¹_k(Hₙ(X, A; R), M)` agrees with pulling `e` back along `Hₙ(X; R) ⟶ Hₙ(X, A; R)` and
applying `TopCat.singularExtToCohomology`. -/
lemma singularCohomologyπ_singularExtToCohomology (n : ℕ)
    (e : Ext.{w} (P.singularHomology R n) M 1) :
    P.singularCohomologyπ R k M (n + 1) (P.singularExtToCohomology R M n e) =
      P.fst.singularExtToCohomology R M n
        ((Ext.mk₀ (P.singularHomologyπ R n)).comp e (zero_add 1)) := by
  rw [P.fst.singularExtToCohomology_def, P.singularExtToCohomology_def]
  exact (TauCeti.ChainComplex.extToHomology_naturality (P.singularChainComplexπ R) (n + 1) n e).symm

variable {M} in
/-- **Target-coefficient naturality of `TopPair.singularExtToCohomology`**: pushing an extension
class forward along `g : M ⟶ M'` and including it into `Hⁿ⁺¹(X, A; R, M')` agrees with applying the
induced coefficient pushforward to its class in `Hⁿ⁺¹(X, A; R, M)`. -/
lemma singularExtToCohomology_coefficient_naturality {M' : ModuleCat.{w} k} (g : M ⟶ M') (n : ℕ)
    (e : Ext.{w} (P.singularHomology R n) M 1) :
    P.singularExtToCohomology R M' n (e.comp (Ext.mk₀ g) (add_zero 1)) =
      HomologicalComplex.homologyMap
        ((P.singularChainComplex R).linearYonedaObjMap k g) (n + 1)
        (P.singularExtToCohomology R M n e) :=
  TauCeti.ChainComplex.extToHomology_coefficient_naturality
    (X := P.singularChainComplex R) g (n + 1) n e

end Hereditary

section DiskBoundaryPair

/-- **Degree-zero relative singular cohomology of `(Dⁿ, ∂Dⁿ)` vanishes** for `n ≥ 1`,
unconditionally for all coefficient objects `R` and `M` in any `k`-linear abelian category `C` with
coproducts. -/
theorem isZero_singularCohomology_diskBoundaryPair_zero {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) {n : ℕ} (hn : 1 ≤ n) :
    IsZero ((TauCeti.diskBoundaryPair.{w} n).singularCohomology R k M 0) := by
  have : Nonempty (TauCeti.diskBoundaryPair.{w} n).snd :=
    ⟨(TauCeti.diskBoundaryHomeomorph.{w} n).symm
      ⟨EuclideanSpace.single (ULift.up ⟨0, hn⟩) 1, by simp⟩⟩
  exact (TauCeti.diskBoundaryPair.{w} n).isZero_singularCohomology_zero R k M

section CommRing

variable {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- The relative singular homology `Hₘ(Dⁿ, ∂Dⁿ; R)` is projective in every degree `m` whenever `R`
is projective over `k`. -/
instance projective_singularHomology_diskBoundaryPair (n m : ℕ) :
    Projective ((TauCeti.diskBoundaryPair.{w} n).singularHomology R m) := by
  by_cases hmn : m = n
  · subst hmn
    have : Projective R := ModuleCat.projective_of_categoryTheory_projective R
    exact Projective.of_iso (TauCeti.singularHomologyDiskBoundaryPairIso R m).symm inferInstance
  · exact (TauCeti.isZero_singularHomology_diskBoundaryPair_of_ne R hmn).projective

/-- **Relative singular cohomology of `(Dⁿ, ∂Dⁿ)` in its dimension**: over any commutative ring `k`
with projective `R`, evaluating on the standard relative homology generator identifies
`Hⁿ(Dⁿ, ∂Dⁿ; R, M) ≃ₗ[k] (R ⟶ M)`. -/
def singularCohomologyDiskBoundaryPairEquiv (n : ℕ) :
    (TauCeti.diskBoundaryPair.{w} n).singularCohomology R k M n ≃ₗ[k] (R ⟶ M) :=
  ((TauCeti.diskBoundaryPair.{w} n).singularKroneckerEquivOfProjectiveHomology R M n).trans
    (Linear.homCongr k (TauCeti.singularHomologyDiskBoundaryPairIso R n) (Iso.refl M))

/-- `TopPair.singularCohomologyDiskBoundaryPairEquiv` is the composition of
`TopPair.singularKroneckerEquivOfProjectiveHomology` with precomposition along
`TauCeti.singularHomologyDiskBoundaryPairIso`. -/
lemma singularCohomologyDiskBoundaryPairEquiv_def (n : ℕ) :
    singularCohomologyDiskBoundaryPairEquiv R M n =
      ((TauCeti.diskBoundaryPair.{w} n).singularKroneckerEquivOfProjectiveHomology R M n).trans
        (Linear.homCongr k (TauCeti.singularHomologyDiskBoundaryPairIso R n) (Iso.refl M)) :=
  (rfl)

/-- Applying `singularCohomologyDiskBoundaryPairEquiv` evaluates the relative Kronecker pairing
composed with the inverse homology isomorphism for `(Dⁿ, ∂Dⁿ)`. -/
@[simp, grind =]
lemma singularCohomologyDiskBoundaryPairEquiv_apply (n : ℕ)
    (α : (TauCeti.diskBoundaryPair.{w} n).singularCohomology R k M n) :
    singularCohomologyDiskBoundaryPairEquiv R M n α =
      (TauCeti.singularHomologyDiskBoundaryPairIso R n).inv ≫
        (TauCeti.diskBoundaryPair.{w} n).singularKronecker k n α := by
  rw [singularCohomologyDiskBoundaryPairEquiv_def, LinearEquiv.trans_apply,
    singularKroneckerEquivOfProjectiveHomology_apply, Linear.homCongr_apply, Iso.refl_hom,
    Category.comp_id]

/-- Evaluating the relative Kronecker pairing on the inverse of
`singularCohomologyDiskBoundaryPairEquiv` recovers composition with the homology isomorphism for
`(Dⁿ, ∂Dⁿ)`. -/
@[simp, grind =]
lemma singularKronecker_singularCohomologyDiskBoundaryPairEquiv_symm (n : ℕ) (f : R ⟶ M) :
    (TauCeti.diskBoundaryPair.{w} n).singularKronecker k n
        ((singularCohomologyDiskBoundaryPairEquiv R M n).symm f) =
      (TauCeti.singularHomologyDiskBoundaryPairIso R n).hom ≫ f := by
  rw [← cancel_epi (TauCeti.singularHomologyDiskBoundaryPairIso R n).inv,
    Iso.inv_hom_id_assoc, ← singularCohomologyDiskBoundaryPairEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- **Relative singular cohomology of `(Dⁿ, ∂Dⁿ)` vanishes outside degree `n`** over any commutative
ring `k` with projective `R`. -/
theorem isZero_singularCohomology_diskBoundaryPair_of_ne {n m : ℕ} (hm : m ≠ n) :
    IsZero ((TauCeti.diskBoundaryPair.{w} n).singularCohomology R k M m) := by
  have hz := TauCeti.isZero_singularHomology_diskBoundaryPair_of_ne R hm
  have : Subsingleton ((TauCeti.diskBoundaryPair.{w} n).singularHomology R m ⟶ M) :=
    ⟨hz.eq_of_src⟩
  have := ((TauCeti.diskBoundaryPair.{w} n).singularKronecker_bijective_of_projective_homology
    R M m).1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end CommRing

/-- **Integral degree-zero witness on `(D¹, ∂D¹)`**: `H⁰(D¹, ∂D¹; ℤ) = 0`. -/
theorem isZero_singularCohomology_diskBoundaryPair_one_int_zero :
    IsZero ((TauCeti.diskBoundaryPair.{0} 1).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0) :=
  isZero_singularCohomology_diskBoundaryPair_zero (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) le_rfl

/-- **Integral degree-one non-vacuity witness on `(D¹, ∂D¹)`**: `H¹(D¹, ∂D¹; ℤ)` is nontrivial, as
witnessed by the hereditary relative universal coefficient decomposition over `ℤ`. -/
theorem nontrivial_singularCohomology_diskBoundaryPair_one_int_one :
    Nontrivial ((TauCeti.diskBoundaryPair.{0} 1).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) := by
  let P := TauCeti.diskBoundaryPair.{0} 1
  let Z := ModuleCat.of ℤ ℤ
  let eUCT := P.singularUniversalCoefficientEquiv Z Z 0
  let φ : P.singularHomology Z 1 ⟶ Z := (TauCeti.singularHomologyDiskBoundaryPairIso Z 1).hom
  refine ⟨0, eUCT.symm (0, φ), fun h ↦ ?_⟩
  have hsnd : (eUCT 0).2 = (eUCT (eUCT.symm (0, φ))).2 := congrArg (fun x ↦ (eUCT x).2) h
  rw [map_zero, Prod.snd_zero, LinearEquiv.apply_symm_apply] at hsnd
  have hid : (0 : Z ⟶ Z) = 𝟙 Z := by
    calc (0 : Z ⟶ Z)
        = (TauCeti.singularHomologyDiskBoundaryPairIso Z 1).inv ≫ 0 := comp_zero.symm
      _ = (TauCeti.singularHomologyDiskBoundaryPairIso Z 1).inv ≫ φ := by rw [hsnd]
      _ = 𝟙 Z := (TauCeti.singularHomologyDiskBoundaryPairIso Z 1).inv_hom_id
  exact zero_ne_one (ConcreteCategory.congr_hom hid (1 : ℤ))

/-- **Integral degree-one non-tautology witness on `(D¹, D¹)`**: in contrast to `(D¹, ∂D¹)`, the
full pair `(D¹, D¹)` has `H¹(D¹, D¹; ℤ) = 0`. -/
theorem isZero_singularCohomology_ofSubset_univ_disk_one_int_one :
    IsZero ((TopPair.ofSubset (Set.univ : Set (TopCat.disk.{0} 1))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) :=
  isZero_singularCohomology_ofSubset_univ (TopCat.disk.{0} 1) (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ ℤ) 1

end DiskBoundaryPair

end TopPair
