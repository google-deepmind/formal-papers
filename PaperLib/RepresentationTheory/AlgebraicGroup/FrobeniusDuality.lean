module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Kernel
public import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.ReducedPoints
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.HopfAlgebra.Primitive
import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.NotReduced
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Higher Frobenius Kernels, Artin–Schreier Isogeny, and Divided-Power Cartier Self-Duality

Over a commutative ring `R` of prime characteristic `p`, this module develops higher Frobenius
kernels `α_{p^r}`, the Artin–Schreier isogeny and its constant cyclic kernel `(ℤ/pℤ)_R`, the
divided-power Cartier self-duality of `α_p`, and the pairwise bialgebra non-isomorphism of `α_p`,
`μ_p`, and `(ℤ/pℤ)_R` (contrasted with `𝒪(α_2) ≃ₐ[R] 𝒪(μ_2)` at `p = 2`).

## Main definitions

* `PaperLib.AdditiveGroup.iteratedFrobeniusBialgHom`, `PaperLib.AdditiveGroup.iteratedFrobeniusEnd`:
  iterated Frobenius bialgebra and functor-of-points endomorphisms on `𝔾ₐ`.
* `PaperLib.AlphaPow.hopfIdeal`, `PaperLib.AlphaPow.CoordinateRing`,
  `PaperLib.AlphaPow.pPowNilpotent`, `PaperLib.AlphaPow.pointsMulEquiv`,
  `PaperLib.AlphaPow.inclusion`, `PaperLib.AlphaPow.transitionBialgHom`,
  `PaperLib.AlphaPow.frobeniusTowerHom`: higher Frobenius kernels `α_{p^r}` and their Frobenius
  exact tower.
* `PaperLib.ArtinSchreier.artinSchreierBialgHom`, `PaperLib.ArtinSchreier.artinSchreierEnd`,
  `PaperLib.ArtinSchreier.hopfIdeal`, `PaperLib.ArtinSchreier.CoordinateRing`,
  `PaperLib.ArtinSchreier.coordFunc`, `PaperLib.ArtinSchreier.lagrangeIdempotent`,
  `PaperLib.ArtinSchreier.coordBialgEquiv`: Artin–Schreier isogeny and identification of its
  kernel with `(ℤ/pℤ)_R`.
* `PaperLib.AlphaP.adjoinRootEquiv`, `PaperLib.AlphaP.gen`, `PaperLib.AlphaP.basis`,
  `PaperLib.AlphaP.dualBasis`, `PaperLib.AlphaP.dualGen`, `PaperLib.AlphaP.selfDualBialgEquiv`,
  `PaperLib.AlphaP.finiteLocallyFreeHopfAlg`, `PaperLib.AlphaP.finiteLocallyFreeGroupScheme`,
  `PaperLib.AlphaP.cartierDualIso`, `PaperLib.AlphaP.alphaTwoAlgEquivMuTwo`: divided-power basis,
  Cartier self-duality of `α_p`, and the characteristic-`2` algebra isomorphism
  `𝒪(α_2) ≃ₐ[R] 𝒪(μ_2)`.

## Main results

* `PaperLib.AdditiveGroup.comul_ι_pow_pow`, `PaperLib.AdditiveGroup.counit_ι_pow_pow`,
  `PaperLib.AdditiveGroup.coe_iteratedFrobeniusBialgHom`: primitivity and iterate properties of
  iterated Frobenius.
* `PaperLib.AlphaPow.range_inclusion`, `PaperLib.AlphaPow.transitionBialgHom_surjective`,
  `PaperLib.AlphaPow.ker_frobeniusTowerHom_eq`,
  `PaperLib.AlphaPow.exists_mem_pPowNilpotent_two_notMem_one`: functor-of-points exactness and
  strictness of the `α_{p^r}` tower.
* `PaperLib.ArtinSchreier.coordBialgEquiv_gen`, `PaperLib.ArtinSchreier.coordBialgEquiv_symm_delta`,
  `PaperLib.ArtinSchreier.setOf_pow_sub_self_eq_zero_of_isDomain`: Artin–Schreier kernel
  equivalence and integral-domain root characterization.
* `PaperLib.AlphaP.ofConv_dualGen_pow_apply`, `PaperLib.AlphaP.dualGen_pow_eq_zero`: divided-power
  convolution multiplication in `𝒪(α_p)^∨`.
* `PaperLib.AlgebraicGroup.eq_zero_of_comul_eq_prim_monoidAlgebra`,
  `PaperLib.AlphaP.not_nonempty_bialgEquiv_muP`, `PaperLib.AlphaP.not_nonempty_algEquiv_constant`,
  `PaperLib.AlphaP.not_nonempty_bialgEquiv_constant`,
  `PaperLib.RootsOfUnityGroup.not_nonempty_algEquiv_constant`,
  `PaperLib.RootsOfUnityGroup.not_nonempty_bialgEquiv_constant`: pairwise non-isomorphism of the
  rank-`p` group schemes `α_p`, `μ_p`, and `(ℤ/pℤ)_R`.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer-Verlag, 1979.
  DOI: 10.1007/978-1-4612-6217-6.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS, 2007.
  DOI: 10.1090/surv/107.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017.
  DOI: 10.1017/9781316711736.
-/

public section
open _root_.Coalgebra CategoryTheory HopfAlgebra Opposite Polynomial SymmetricAlgebra WithConv
open scoped TensorProduct

namespace PaperLib

section InternalHelpers
private noncomputable def symEquivPoly (S : Type*) [CommSemiring S] :
    SymmetricAlgebra S S ≃ₐ[S] S[X] :=
  AlgEquiv.ofAlgHom (SymmetricAlgebra.lift (LinearMap.toSpanSingleton S S[X] X))
    (Polynomial.aeval (ι S S 1)) (Polynomial.algHom_ext (by simp))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext_ring (by simp)))
variable {S H : Type*} [CommRing S] [CommRing H] [Bialgebra S H]
private noncomputable def liftPrimBialgHom (y : H) (hc : Coalgebra.counit (R := S) y = 0)
    (hΔ : Coalgebra.comul (R := S) y = y ⊗ₜ[S] 1 + 1 ⊗ₜ[S] y) : SymmetricAlgebra S S →ₐc[S] H :=
  BialgHom.ofAlgHom (SymmetricAlgebra.lift (LinearMap.toSpanSingleton S H y))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext_ring (by simp [hc, algebraMapInv_ι])))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext_ring (by simp [hΔ])))

private theorem liftPrimBialgHom_ι (y : H) (hc : Coalgebra.counit (R := S) y = 0)
    (hΔ : Coalgebra.comul (R := S) y = y ⊗ₜ[S] 1 + 1 ⊗ₜ[S] y) (r : S) :
    liftPrimBialgHom y hc hΔ (ι S S r) = r • y := by simp [liftPrimBialgHom]

private noncomputable def liftQuotPrimBialgHom (I : Ideal (SymmetricAlgebra S S))
    [(I.restrictScalars S).IsCoideal] (g : SymmetricAlgebra S S) (hI : I = Ideal.span {g}) (y : H)
    (hc : Coalgebra.counit (R := S) y = 0) (hΔ : Coalgebra.comul (R := S) y = y ⊗ₜ[S] 1 + 1 ⊗ₜ[S] y)
    (hg : liftPrimBialgHom y hc hΔ g = 0) : (SymmetricAlgebra S S ⧸ I) →ₐc[S] H :=
  Bialgebra.Quotient.liftBialgHom I (liftPrimBialgHom y hc hΔ) fun z hz ↦ by
    rw [hI] at hz; obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [RingHom.mem_ker]; change liftPrimBialgHom y hc hΔ (c * g) = 0; rw [map_mul, hg, mul_zero]

private theorem liftQuotPrimBialgHom_mk_ι_one (I : Ideal (SymmetricAlgebra S S))
    [(I.restrictScalars S).IsCoideal] (g : SymmetricAlgebra S S) (hI : I = Ideal.span {g}) (y : H)
    (hc : Coalgebra.counit (R := S) y = 0) (hΔ : Coalgebra.comul (R := S) y = y ⊗ₜ[S] 1 + 1 ⊗ₜ[S] y)
    (hg : liftPrimBialgHom y hc hΔ g = 0) :
    liftQuotPrimBialgHom I g hI y hc hΔ hg (Ideal.Quotient.mk I (ι S S 1)) = y := by
  rw [liftQuotPrimBialgHom, Bialgebra.Quotient.liftBialgHom_mk, liftPrimBialgHom_ι, one_smul]
end InternalHelpers

/-! ### 1. Iterated Frobenius endomorphisms and higher infinitesimal kernels `α_{p^r}` -/
namespace AdditiveGroup
open TauCeti TauCeti.AdditiveGroup
universe u v w
variable (R : Type u) [CommSemiring R] (p : ℕ) [ExpChar R p]
/-- `(ι R R 1) ^ (p ^ r)` is primitive in exponential characteristic `p`. -/
theorem comul_ι_pow_pow (r : ℕ) :
    Coalgebra.comul (R := R) ((ι R R 1 : SymmetricAlgebra R R) ^ (p ^ r)) =
      ((ι R R 1 : SymmetricAlgebra R R) ^ (p ^ r)) ⊗ₜ[R] 1 +
        1 ⊗ₜ[R] ((ι R R 1 : SymmetricAlgebra R R) ^ (p ^ r)) :=
  Nat.recOn r (by rw [pow_zero, pow_one]; exact SymmetricAlgebra.comul_ι R R 1) fun r ih ↦ by
    have : ExpChar (SymmetricAlgebra R R ⊗[R] SymmetricAlgebra R R) p :=
      expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := R)
        (SymmetricAlgebra R R ⊗[R] SymmetricAlgebra R R)) p
    rw [pow_succ, pow_mul, Bialgebra.comul_pow, ih, add_pow_expChar, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow, ← pow_mul, ← pow_succ]

/-- The counit of `SymmetricAlgebra R R` vanishes on `(ι R R 1) ^ (p ^ r)`. -/
theorem counit_ι_pow_pow (r : ℕ) :
    Coalgebra.counit (R := R) ((ι R R 1 : SymmetricAlgebra R R) ^ (p ^ r)) = 0 := by
  rw [Bialgebra.counit_pow, SymmetricAlgebra.counit_ι,
    zero_pow (pow_ne_zero r (expChar_ne_zero R p))]

/-- The `r`-th iterated Frobenius bialgebra endomorphism `x ↦ x ^ (p ^ r)`. -/
noncomputable def iteratedFrobeniusBialgHom (r : ℕ) :
    SymmetricAlgebra R R →ₐc[R] SymmetricAlgebra R R :=
  Nat.recOn r (BialgHom.id R (SymmetricAlgebra R R)) fun _ ih ↦ (frobeniusBialgHom R p).comp ih

/-- At `r = 0`, `iteratedFrobeniusBialgHom R p 0` is the identity bialgebra endomorphism. -/
@[simp, grind =] theorem iteratedFrobeniusBialgHom_zero :
    iteratedFrobeniusBialgHom R p 0 = BialgHom.id R (SymmetricAlgebra R R) := by rfl

/-- Successor recurrence for `iteratedFrobeniusBialgHom R p`. -/
theorem iteratedFrobeniusBialgHom_succ (r : ℕ) : iteratedFrobeniusBialgHom R p (r + 1) =
    (frobeniusBialgHom R p).comp (iteratedFrobeniusBialgHom R p r) := by rfl

/-- At `r = 1`, `iteratedFrobeniusBialgHom R p 1` equals `frobeniusBialgHom R p`. -/
@[simp, grind =] theorem iteratedFrobeniusBialgHom_one :
    iteratedFrobeniusBialgHom R p 1 = frobeniusBialgHom R p := by
  ext x; simp [iteratedFrobeniusBialgHom_succ]

/-- `iteratedFrobeniusBialgHom R p r` agrees with the `r`-fold iterate of `frobeniusBialgHom`. -/
theorem coe_iteratedFrobeniusBialgHom (r : ℕ) :
    (iteratedFrobeniusBialgHom R p r : SymmetricAlgebra R R → SymmetricAlgebra R R) =
      (frobeniusBialgHom R p : SymmetricAlgebra R R → SymmetricAlgebra R R)^[r] :=
  Nat.recOn r rfl fun r ih ↦ by
    rw [Function.iterate_succ', iteratedFrobeniusBialgHom_succ, BialgHom.coe_comp, ih]

/-- Action of `iteratedFrobeniusBialgHom R p r` on `ι R R x`. -/
@[simp, grind =] theorem iteratedFrobeniusBialgHom_ι (r : ℕ) (x : R) :
    iteratedFrobeniusBialgHom R p r (ι R R x) = x • (ι R R 1) ^ (p ^ r) := by
  have h1 : ∀ m : ℕ, iteratedFrobeniusBialgHom R p m (ι R R 1) = (ι R R 1) ^ (p ^ m) := fun m ↦
    Nat.recOn m (by simp) fun m ih ↦ by
      rw [iteratedFrobeniusBialgHom_succ, BialgHom.comp_apply, ih, map_pow, frobeniusBialgHom_ι_one,
        ← pow_mul, pow_succ']
  rw [show ι R R x = x • ι R R 1 by simp [← map_smul], map_smul, h1]

/-- Action of `iteratedFrobeniusBialgHom R p r` on the generator `ι R R 1`. -/
theorem iteratedFrobeniusBialgHom_ι_one (r : ℕ) :
    iteratedFrobeniusBialgHom R p r (ι R R 1) = (ι R R 1) ^ (p ^ r) := by
  rw [iteratedFrobeniusBialgHom_ι, one_smul]
variable {A : Type v} [CommSemiring A] [Algebra R A]
/-- The `r`-th iterated Frobenius endomorphism on `A`-points of `𝔾ₐ`. -/
noncomputable def iteratedFrobeniusEnd (r : ℕ) :
    WithConv (SymmetricAlgebra R R →ₐ[R] A) →* WithConv (SymmetricAlgebra R R →ₐ[R] A) :=
  BialgHom.mapDomain (iteratedFrobeniusBialgHom R p r)

/-- At `r = 0`, `iteratedFrobeniusEnd R p 0` is the identity endomorphism. -/
@[simp, grind =] theorem iteratedFrobeniusEnd_zero :
    iteratedFrobeniusEnd (A := A) R p 0 = MonoidHom.id _ := by
  rw [iteratedFrobeniusEnd, iteratedFrobeniusBialgHom_zero, BialgHom.mapDomain_id]

/-- On `A`-points of `𝔾ₐ`, `iteratedFrobeniusEnd R p r` acts as `a ↦ a ^ (p ^ r)`. -/
theorem toAdd_gaPointsMulEquiv_iteratedFrobeniusEnd (r : ℕ)
    (F : WithConv (SymmetricAlgebra R R →ₐ[R] A)) :
    Multiplicative.toAdd (gaPointsMulEquiv (iteratedFrobeniusEnd R p r F)) =
      Multiplicative.toAdd (gaPointsMulEquiv F) ^ (p ^ r) := by
  simp only [toAdd_gaPointsMulEquiv, iteratedFrobeniusEnd, BialgHom.mapDomain_apply_apply,
    iteratedFrobeniusBialgHom_ι_one, map_pow]

/-- Naturality of `iteratedFrobeniusEnd` in the value `R`-algebra. -/
theorem mapValue_iteratedFrobeniusEnd {B : Type w} [CommSemiring B] [Algebra R B] (r : ℕ)
    (χ : A →ₐ[R] B) :
    (iteratedFrobeniusEnd R p r (A := B)).comp (AlgHom.mapValue (H := SymmetricAlgebra R R) χ) =
      (AlgHom.mapValue (H := SymmetricAlgebra R R) χ).comp (iteratedFrobeniusEnd R p r (A := A)) :=
  BialgHom.mapValue_mapDomain (iteratedFrobeniusBialgHom R p r) χ
end AdditiveGroup

namespace AlphaPow
open TauCeti
universe u v w
variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
/-- The Hopf ideal `I_{p^r} = (x ^ (p ^ r))` cutting out `α_{p^r}`. -/
noncomputable def hopfIdeal (r : ℕ) : HopfIdeal R (SymmetricAlgebra R R) :=
  (HopfIdeal.augmentation R _).map (AdditiveGroup.iteratedFrobeniusBialgHom R p r)

/-- Pushforward of the augmentation ideal along `iteratedFrobeniusBialgHom R p r` is `hopfIdeal`. -/
theorem map_augmentation_iteratedFrobeniusBialgHom (r : ℕ) :
    (HopfIdeal.augmentation R (SymmetricAlgebra R R)).map
        (AdditiveGroup.iteratedFrobeniusBialgHom R p r) = hopfIdeal (R := R) p r := by rfl

/-- The underlying ideal of `AlphaPow.hopfIdeal p r` is generated by `(ι R R 1) ^ (p ^ r)`. -/
@[simp, grind =] theorem hopfIdeal_toIdeal (r : ℕ) :
    (hopfIdeal (R := R) p r).toIdeal = Ideal.span {(ι R R 1 : SymmetricAlgebra R R) ^ (p ^ r)} := by
  rw [hopfIdeal, HopfIdeal.map_toIdeal,
    TauCeti.SymmetricAlgebra.augmentation_toIdeal_eq_span_singleton_ι_one, Ideal.map_span,
    Set.image_singleton]
  exact congrArg (Ideal.span ∘ Set.singleton) (AdditiveGroup.iteratedFrobeniusBialgHom_ι_one R p r)

/-- The coordinate commutative Hopf `R`-algebra `SymmetricAlgebra R R ⧸ (x ^ (p ^ r))`. -/
noncomputable abbrev CoordinateRing (r : ℕ) : Type u :=
  SymmetricAlgebra R R ⧸ (hopfIdeal (R := R) p r).toIdeal

/-- Monotonicity of defining Hopf ideals: for `r ≤ m`, `I_{p^m} ≤ I_{p^r}`. -/
theorem hopfIdeal_antitone {r m : ℕ} (hrm : r ≤ m) :
    hopfIdeal (R := R) p m ≤ hopfIdeal (R := R) p r := by
  rw [← HopfIdeal.toIdeal_le_toIdeal, hopfIdeal_toIdeal, hopfIdeal_toIdeal,
    Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hrm)

/-- Surjective transition bialgebra morphism `𝒪(α_{p^m}) ↠ 𝒪(α_{p^r})` for `r ≤ m`. -/
noncomputable def transitionBialgHom {r m : ℕ} (hrm : r ≤ m) :
    CoordinateRing (R := R) p m →ₐc[R] CoordinateRing (R := R) p r :=
  Bialgebra.Quotient.liftBialgHom (hopfIdeal (R := R) p m).toIdeal
    (Bialgebra.Quotient.mkBialgHom (hopfIdeal (R := R) p r).toIdeal) fun _ hz ↦
      RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hopfIdeal_antitone p hrm hz))

/-- Action of `transitionBialgHom p hrm` on a quotient class in `CoordinateRing p m`. -/
theorem transitionBialgHom_mk {r m : ℕ} (hrm : r ≤ m) (x : SymmetricAlgebra R R) :
    transitionBialgHom (R := R) p hrm (Ideal.Quotient.mk (hopfIdeal (R := R) p m).toIdeal x) =
      Ideal.Quotient.mk (hopfIdeal (R := R) p r).toIdeal x := by
  rw [transitionBialgHom, Bialgebra.Quotient.liftBialgHom_mk, Bialgebra.Quotient.mkBialgHom_apply]

/-- The transition bialgebra morphism `𝒪(α_{p^m}) →ₐc[R] 𝒪(α_{p^r})` is surjective for `r ≤ m`. -/
theorem transitionBialgHom_surjective {r m : ℕ} (hrm : r ≤ m) :
    Function.Surjective (transitionBialgHom (R := R) p hrm) := fun z ↦
  let ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z
  ⟨Ideal.Quotient.mk _ x, (transitionBialgHom_mk p hrm x).trans hx⟩
section Points
variable {A : Type v} [CommRing A] [Algebra R A]
/-- The subgroup inclusion `α_{p^r}(A) ↪ 𝔾ₐ(A)` on convolution groups of points. -/
noncomputable def inclusion (r : ℕ) :
    WithConv (CoordinateRing (R := R) p r →ₐ[R] A) →* WithConv (SymmetricAlgebra R R →ₐ[R] A) :=
  BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (hopfIdeal (R := R) p r).toIdeal)

/-- The inclusion `α_{p^r}(A) ↪ 𝔾ₐ(A)` is injective. -/
theorem inclusion_injective (r : ℕ) : Function.Injective (inclusion (R := R) (A := A) p r) :=
  BialgHom.mapDomain_injective_of_surjective _ (Bialgebra.Quotient.mkBialgHom_surjective _)

/-- Evaluation of `A`-points of `α_{p^r}` at the coordinate class of `ι R R 1`. -/
noncomputable def pointsHom (r : ℕ) :
    WithConv (CoordinateRing (R := R) p r →ₐ[R] A) →* Multiplicative A :=
  (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).toMonoidHom.comp (inclusion p r)

/-- Composing `inclusion p r` with `AdditiveGroup.gaPointsMulEquiv` gives `pointsHom p r`. -/
@[grind =] theorem gaPointsMulEquiv_inclusion (r : ℕ)
    (F : WithConv (CoordinateRing (R := R) p r →ₐ[R] A)) :
    AdditiveGroup.gaPointsMulEquiv (inclusion p r F) = pointsHom p r F := by rfl

/-- Additive value of `pointsHom p r F` as evaluation at the quotient class of `ι R R 1`. -/
@[simp, grind =] theorem toAdd_pointsHom (r : ℕ)
    (F : WithConv (CoordinateRing (R := R) p r →ₐ[R] A)) :
    Multiplicative.toAdd (pointsHom p r F) =
      F.ofConv (Ideal.Quotient.mk (hopfIdeal (R := R) p r).toIdeal (ι R R 1)) := by
  simp only [pointsHom, inclusion, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AdditiveGroup.toAdd_gaPointsMulEquiv, BialgHom.mapDomain_apply, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom, Bialgebra.Quotient.mkBialgHom_apply]

/-- Naturality of `AlphaPow.pointsHom` in the value `R`-algebra. -/
theorem mapValue_pointsHom {B : Type w} [CommRing B] [Algebra R B] (r : ℕ) (χ : A →ₐ[R] B)
    (F : WithConv (CoordinateRing (R := R) p r →ₐ[R] A)) :
    Multiplicative.toAdd (pointsHom (R := R) (A := B) p r (AlgHom.mapValue χ F)) =
      χ (Multiplicative.toAdd (pointsHom p r F)) := by simp [pointsHom, inclusion]

/-- The subgroup `{a ∈ A | a ^ (p ^ r) = 0}` of `Multiplicative A` representing `α_{p^r}(A)`. -/
noncomputable def pPowNilpotent (r : ℕ) : Subgroup (Multiplicative A) :=
  (pointsHom (R := R) p r (A := A)).range

/-- `a` lies in `pPowNilpotent p r` iff `(Multiplicative.toAdd a) ^ (p ^ r) = 0`. -/
@[simp, grind =] theorem mem_pPowNilpotent_iff (r : ℕ) (a : Multiplicative A) :
    a ∈ pPowNilpotent (R := R) p r ↔ (Multiplicative.toAdd a) ^ (p ^ r) = 0 := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ha ↦ ?_⟩
  · rw [← hF, toAdd_pointsHom, ← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [hopfIdeal_toIdeal]; exact Ideal.mem_span_singleton_self _), map_zero]
  · set f := ((AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).symm a).ofConv
    have hfx : f (ι R R 1) = Multiplicative.toAdd a := AdditiveGroup.gaPointsMulEquiv_symm_apply_ι a
    refine ⟨toConv (Ideal.Quotient.liftₐ (hopfIdeal (R := R) p r).toIdeal f fun z hz ↦ ?_),
      Multiplicative.toAdd.injective ((toAdd_pointsHom p r _).trans hfx)⟩
    rw [hopfIdeal_toIdeal] at hz; obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [map_mul, map_pow, hfx, ha, mul_zero]

/-- Group isomorphism identifying `A`-points of `α_{p^r}` with `pPowNilpotent p r`. -/
noncomputable def pointsMulEquiv (r : ℕ) :
    WithConv (CoordinateRing (R := R) p r →ₐ[R] A) ≃* pPowNilpotent (R := R) p r (A := A) :=
  MonoidHom.ofInjective
    ((AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).injective.comp (inclusion_injective p r))

/-- Underlying value of `pointsMulEquiv p r F` in `Multiplicative A` equals `pointsHom p r F`. -/
@[grind =] theorem coe_pointsMulEquiv (r : ℕ)
    (F : WithConv (CoordinateRing (R := R) p r →ₐ[R] A)) :
    (pointsMulEquiv (R := R) p r F : Multiplicative A) = pointsHom p r F := by rfl

/-- Applying `pointsHom p r` to `(pointsMulEquiv p r).symm a` recovers `(a : Multiplicative A)`. -/
@[simp] theorem pointsHom_pointsMulEquiv_symm (r : ℕ) (a : pPowNilpotent (R := R) p r (A := A)) :
    pointsHom p r ((pointsMulEquiv (R := R) p r).symm a) = (a : Multiplicative A) := by
  rw [← coe_pointsMulEquiv, MulEquiv.apply_symm_apply]

/-- The image of `α_{p^r}(A) ↪ 𝔾ₐ(A)` equals `ker(AdditiveGroup.iteratedFrobeniusEnd R p r)`. -/
theorem range_inclusion (r : ℕ) : MonoidHom.range (inclusion (R := R) (A := A) p r) =
    MonoidHom.ker (AdditiveGroup.iteratedFrobeniusEnd R p r (A := A)) := by
  ext g; rw [MonoidHom.mem_ker]; refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun hg ↦ ?_⟩
  · refine (AdditiveGroup.gaPointsMulEquiv (R := R)).injective (Multiplicative.toAdd.injective ?_)
    rw [← hF, AdditiveGroup.toAdd_gaPointsMulEquiv_iteratedFrobeniusEnd, gaPointsMulEquiv_inclusion,
      map_one, toAdd_one]; exact (mem_pPowNilpotent_iff (R := R) p r _).mp ⟨F, rfl⟩
  · have hpow := AdditiveGroup.toAdd_gaPointsMulEquiv_iteratedFrobeniusEnd R p r g
    rw [hg, map_one, toAdd_one] at hpow; obtain ⟨F, hF⟩ :=
      (mem_pPowNilpotent_iff (R := R) p r (AdditiveGroup.gaPointsMulEquiv g)).mpr hpow.symm
    exact ⟨F, (AdditiveGroup.gaPointsMulEquiv (R := R)).injective
      ((gaPointsMulEquiv_inclusion p r F).trans hF)⟩

/-- Monotonicity of `pPowNilpotent`: `r ≤ m` implies `pPowNilpotent p r ≤ pPowNilpotent p m`. -/
theorem pPowNilpotent_mono {r m : ℕ} (hrm : r ≤ m) :
    pPowNilpotent (R := R) p r (A := A) ≤ pPowNilpotent (R := R) p m (A := A) := fun a ha ↦ by
  rw [mem_pPowNilpotent_iff] at ha ⊢
  exact pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hrm) ha

/-- Precomposition with `transitionBialgHom` induces the inclusion `α_{p^r}(A) ↪ α_{p^m}(A)`. -/
theorem pointsMulEquiv_mapDomain_transitionBialgHom {r m : ℕ} (hrm : r ≤ m)
    (F : WithConv (CoordinateRing (R := R) p r →ₐ[R] A)) :
    pointsMulEquiv p m (BialgHom.mapDomain (transitionBialgHom (R := R) p hrm) F) =
      Subgroup.inclusion (pPowNilpotent_mono p hrm) (pointsMulEquiv p r F) :=
  Subtype.ext <| Multiplicative.toAdd.injective <| by
    rw [coe_pointsMulEquiv, Subgroup.coe_inclusion, coe_pointsMulEquiv, toAdd_pointsHom,
      toAdd_pointsHom, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply,
      BialgHom.coe_toAlgHom, transitionBialgHom_mk]

/-- The `r`-th Frobenius homomorphism `α_{p^{r+s}}(A) →* α_{p^s}(A)` sending `a ↦ a ^ (p ^ r)`. -/
noncomputable def frobeniusTowerHom (r s : ℕ) :
    pPowNilpotent (R := R) p (r + s) (A := A) →* pPowNilpotent (R := R) p s (A := A) where
  toFun a := ⟨Multiplicative.ofAdd ((Multiplicative.toAdd a.val) ^ (p ^ r)), by
    rw [mem_pPowNilpotent_iff, toAdd_ofAdd, ← pow_mul, ← pow_add]
    exact (mem_pPowNilpotent_iff (R := R) p (r + s) a.val).mp a.property⟩
  map_one' := Subtype.ext <| Multiplicative.toAdd.injective <| by
    change (Multiplicative.toAdd (1 : pPowNilpotent (R := R) p (r + s) (A := A)).val) ^ (p ^ r) = 0
    rw [Subgroup.coe_one, toAdd_one, zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)]
  map_mul' a b := Subtype.ext <| Multiplicative.toAdd.injective <| by
    change (Multiplicative.toAdd a.val + Multiplicative.toAdd b.val) ^ (p ^ r) =
      Multiplicative.toAdd a.val ^ (p ^ r) + Multiplicative.toAdd b.val ^ (p ^ r)
    nontriviality A; have : CharP A p := CharP.of_ringHom_of_ne_zero
      ((algebraMap R A).comp (ZMod.castHom dvd_rfl R)) p (Fact.out : p.Prime).ne_zero
    exact add_pow_char_pow _ _ p r

/-- Additive value of `frobeniusTowerHom p r s a` is `(Multiplicative.toAdd a.1) ^ (p ^ r)`. -/
@[grind =] theorem toAdd_coe_frobeniusTowerHom (r s : ℕ)
    (a : pPowNilpotent (R := R) p (r + s) (A := A)) :
    Multiplicative.toAdd (frobeniusTowerHom (R := R) p r s a).val =
      (Multiplicative.toAdd a.val) ^ (p ^ r) := by rfl

/-- Exactness criterion: `a ∈ ker(frobeniusTowerHom p r s)` iff `a ∈ α_{p^r}(A)`. -/
@[grind =] theorem mem_ker_frobeniusTowerHom_iff (r s : ℕ)
    (a : pPowNilpotent (R := R) p (r + s) (A := A)) :
    a ∈ (frobeniusTowerHom (R := R) (A := A) p r s).ker ↔
      a.val ∈ pPowNilpotent (R := R) p r (A := A) := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, ← Multiplicative.toAdd.injective.eq_iff,
    toAdd_coe_frobeniusTowerHom, Subgroup.coe_one, toAdd_one, mem_pPowNilpotent_iff]

/-- Exactness of `0 → α_{p^r}(A) → α_{p^{r+s}}(A) → α_{p^s}(A)` on `A`-points. -/
theorem ker_frobeniusTowerHom_eq (r s : ℕ) : (frobeniusTowerHom (R := R) (A := A) p r s).ker =
    (Subgroup.inclusion (pPowNilpotent_mono (R := R) (A := A) p (Nat.le_add_right r s))).range := by
  ext a; rw [mem_ker_frobeniusTowerHom_iff, MonoidHom.mem_range]
  exact ⟨fun ha ↦ ⟨⟨a.val, ha⟩, rfl⟩, fun ⟨b, hb⟩ ↦ hb ▸ b.property⟩
end Points
/-- Nontrivial witness on `(ZMod p)[X] / (X ^ (p ^ 2))` separating `α_{p^2}` from `α_p`. -/
theorem exists_mem_pPowNilpotent_two_notMem_one :
    ∃ a : Multiplicative (AdjoinRoot (X ^ (p ^ 2) : (ZMod p)[X])),
      a ∈ pPowNilpotent (R := ZMod p) p 2 ∧ a ∉ pPowNilpotent (R := ZMod p) p 1 := by
  refine ⟨Multiplicative.ofAdd (AdjoinRoot.root (X ^ (p ^ 2) : (ZMod p)[X])), ?_, fun h1 ↦ ?_⟩
  · rw [mem_pPowNilpotent_iff, toAdd_ofAdd, ← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self
  · rw [mem_pPowNilpotent_iff, toAdd_ofAdd, pow_one, ← AdjoinRoot.mk_X, ← map_pow,
      AdjoinRoot.mk_eq_zero] at h1; have hdeg := Polynomial.natDegree_le_of_dvd h1
      (pow_ne_zero p (Polynomial.X_ne_zero : (X : (ZMod p)[X]) ≠ 0))
    rw [natDegree_X_pow, natDegree_X_pow] at hdeg; exact not_le_of_gt
      (sq p ▸ lt_mul_of_one_lt_right (Fact.out : p.Prime).pos (Fact.out : p.Prime).one_lt) hdeg
end AlphaPow

/-! ### 2. The Artin–Schreier endomorphism and constant cyclic kernel `(ℤ/pℤ)_R` -/
namespace ArtinSchreier
open TauCeti
universe u v
private theorem zmod_X_pow_sub_X_eq_prod (p : ℕ) [Fact p.Prime] :
    (X ^ p - X : (ZMod p)[X]) = ∏ a : ZMod p, (X - C a) := by
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hmonic : (X ^ p - X : (ZMod p)[X]).Monic := monic_X_pow_sub
    (by rw [degree_X]; exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hdeg : (X ^ p - X : (ZMod p)[X]).roots.card = (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, Finset.card_val, Finset.card_univ, ZMod.card, natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_X, natDegree_X_pow]; exact (Fact.out : p.Prime).one_lt), natDegree_X_pow]
  have hp := (C_leadingCoeff_mul_prod_multiset_X_sub_C hdeg).symm
  rwa [hmonic.leadingCoeff, C_1, one_mul, hroots] at hp
section Counit
variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime]
/-- The counit of `𝒪(𝔾ₐ)` vanishes on `(ι R R 1) ^ p - ι R R 1`. -/
theorem counit_ι_pow_sub_ι :
    Coalgebra.counit (R := R) ((ι R R 1 : SymmetricAlgebra R R) ^ p - ι R R 1) = 0 := by
  rw [map_sub, Bialgebra.counit_pow, SymmetricAlgebra.counit_ι,
    zero_pow (Fact.out : p.Prime).ne_zero, sub_self]
end Counit
section CharP
variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
/-- In characteristic `p`, `(ι R R 1) ^ p - ι R R 1` in `SymmetricAlgebra R R` is primitive. -/
theorem comul_ι_pow_sub_ι :
    Coalgebra.comul (R := R) ((ι R R 1 : SymmetricAlgebra R R) ^ p - ι R R 1) =
      ((ι R R 1 : SymmetricAlgebra R R) ^ p - ι R R 1) ⊗ₜ[R] 1 +
        1 ⊗ₜ[R] ((ι R R 1 : SymmetricAlgebra R R) ^ p - ι R R 1) := by
  rw [map_sub, AdditiveGroup.comul_ι_pow R p, SymmetricAlgebra.comul_ι,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel

/-- The antipode of `SymmetricAlgebra R R` negates `(ι R R 1) ^ p - ι R R 1`. -/
theorem antipode_ι_pow_sub_ι :
    HopfAlgebra.antipode R ((ι R R 1 : SymmetricAlgebra R R) ^ p - ι R R 1) =
      -((ι R R 1 : SymmetricAlgebra R R) ^ p - ι R R 1) := Bialgebra.IsPrimitiveElem.antipode_eq_neg
  ⟨counit_ι_pow_sub_ι p, (comul_ι_pow_sub_ι p).trans (add_comm _ _)⟩

variable (R) in
/-- The Artin–Schreier bialgebra endomorphism `x ↦ x ^ p - x` of `𝒪(𝔾ₐ)`. -/
noncomputable def artinSchreierBialgHom : SymmetricAlgebra R R →ₐc[R] SymmetricAlgebra R R :=
  liftPrimBialgHom ((ι R R 1 : SymmetricAlgebra R R) ^ p - ι R R 1)
    (counit_ι_pow_sub_ι p) (comul_ι_pow_sub_ι p)

/-- Action of `artinSchreierBialgHom R p` on `ι R R r`. -/
@[simp, grind =] theorem artinSchreierBialgHom_ι (r : R) :
    artinSchreierBialgHom R p (ι R R r) = r • ((ι R R 1) ^ p - ι R R 1) := by
  simp [artinSchreierBialgHom, liftPrimBialgHom_ι]

/-- Action of `artinSchreierBialgHom R p` on the generator `ι R R 1`. -/
theorem artinSchreierBialgHom_ι_one : artinSchreierBialgHom R p (ι R R 1) =
    (ι R R 1) ^ p - ι R R 1 := by rw [artinSchreierBialgHom_ι, one_smul]

variable (R) in
/-- The Artin–Schreier endomorphism on `A`-points of `𝔾ₐ`. -/
noncomputable def artinSchreierEnd {A : Type v} [CommRing A] [Algebra R A] :
    WithConv (SymmetricAlgebra R R →ₐ[R] A) →* WithConv (SymmetricAlgebra R R →ₐ[R] A) :=
  BialgHom.mapDomain (artinSchreierBialgHom R p)

/-- On `A`-points of `𝔾ₐ`, `artinSchreierEnd R p` acts as `a ↦ a ^ p - a`. -/
theorem toAdd_gaPointsMulEquiv_artinSchreierEnd {A : Type v} [CommRing A] [Algebra R A]
    (F : WithConv (SymmetricAlgebra R R →ₐ[R] A)) :
    Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (artinSchreierEnd R p F)) =
      Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv F) ^ p -
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv F) := by
  simp only [AdditiveGroup.toAdd_gaPointsMulEquiv, artinSchreierEnd, BialgHom.mapDomain_apply_apply,
    artinSchreierBialgHom_ι_one, map_sub, map_pow]

/-- The Artin–Schreier Hopf ideal `I_{\mathrm{AS}} = (x ^ p - x)` of `SymmetricAlgebra R R`. -/
noncomputable def hopfIdeal : HopfIdeal R (SymmetricAlgebra R R) :=
  (HopfIdeal.augmentation R (SymmetricAlgebra R R)).map (artinSchreierBialgHom R p)

/-- Pushforward of the augmentation ideal along `artinSchreierBialgHom` equals `hopfIdeal`. -/
theorem map_augmentation_artinSchreierBialgHom :
    (HopfIdeal.augmentation R (SymmetricAlgebra R R)).map (artinSchreierBialgHom R p) =
      hopfIdeal (R := R) p := by rfl

/-- The underlying ideal of `hopfIdeal p` is generated by `(ι R R 1) ^ p - ι R R 1`. -/
@[simp, grind =] theorem hopfIdeal_toIdeal : (hopfIdeal (R := R) p).toIdeal =
    Ideal.span {(ι R R 1 : SymmetricAlgebra R R) ^ p - ι R R 1} := by
  rw [hopfIdeal, HopfIdeal.map_toIdeal,
    TauCeti.SymmetricAlgebra.augmentation_toIdeal_eq_span_singleton_ι_one, Ideal.map_span,
    Set.image_singleton]
  exact congrArg (Ideal.span ∘ Set.singleton) (artinSchreierBialgHom_ι_one p)

/-- The quotient commutative Hopf `R`-algebra `SymmetricAlgebra R R ⧸ (x ^ p - x)`. -/
noncomputable abbrev CoordinateRing : Type u :=
  SymmetricAlgebra R R ⧸ (hopfIdeal (R := R) p).toIdeal

/-- The canonical coordinate class `x̄` in `ArtinSchreier.CoordinateRing p`. -/
noncomputable def gen : CoordinateRing (R := R) p :=
  Bialgebra.Quotient.mkBialgHom (R := R) (hopfIdeal (R := R) p).toIdeal (ι R R 1)

/-- The canonical primitive coordinate function `c ↦ κ_R(c)` in `𝒪((ℤ/pℤ)_R)`. -/
noncomputable def coordFunc : ConstantGroup.coordinateRing R (Multiplicative (ZMod p)) :=
  (ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod p))).symm
    fun g ↦ ZMod.castHom dvd_rfl R (Multiplicative.toAdd g)

/-- Image of `coordFunc p` under `ConstantGroup.functionAlgEquiv` at `g`. -/
theorem functionAlgEquiv_coordFunc (g : Multiplicative (ZMod p)) :
    ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod p)) (coordFunc (R := R) p) g =
      ZMod.castHom dvd_rfl R (Multiplicative.toAdd g) := by
  rw [coordFunc, AlgEquiv.apply_symm_apply]

/-- Value of `(coordFunc p).ofConv` on a basis element `MonoidAlgebra.single g 1`. -/
@[simp, grind =] theorem ofConv_coordFunc_single (g : Multiplicative (ZMod p)) :
    (coordFunc (R := R) p).ofConv (MonoidAlgebra.single g 1) =
      ZMod.castHom dvd_rfl R (Multiplicative.toAdd g) := by
  rw [← ConstantGroup.functionAlgEquiv_apply, functionAlgEquiv_coordFunc]

/-- Evaluation of `coordFunc p` at `g` via `ConstantGroup.eval`. -/
@[grind =] theorem eval_coordFunc (g : Multiplicative (ZMod p)) :
    ConstantGroup.eval R (Multiplicative (ZMod p)) g (coordFunc (R := R) p) =
      ZMod.castHom dvd_rfl R (Multiplicative.toAdd g) := by
  rw [ConstantGroup.eval_apply, functionAlgEquiv_coordFunc]

private noncomputable def coordBialgHom :
    CoordinateRing (R := R) p →ₐc[R] ConstantGroup.coordinateRing R (Multiplicative (ZMod p)) :=
  liftQuotPrimBialgHom (hopfIdeal (R := R) p).toIdeal _ (hopfIdeal_toIdeal p) (coordFunc (R := R) p)
    (by rw [ConstantGroup.counit_apply, functionAlgEquiv_coordFunc, toAdd_one, map_zero])
    ((ConvolutionDual.dualDistribEquiv R (MonoidAlgebra R (Multiplicative (ZMod p)))).injective <|
      ((MonoidAlgebra.basis (Multiplicative (ZMod p)) R).tensorProduct
        (MonoidAlgebra.basis (Multiplicative (ZMod p)) R)).ext fun gh ↦ by
      rw [Module.Basis.tensorProduct_apply', MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply,
        ConstantGroup.comul_apply, functionAlgEquiv_coordFunc, toAdd_mul, map_add, map_add,
        LinearMap.add_apply, ConvolutionDual.dualDistribEquiv_tmul_apply,
        ConvolutionDual.dualDistribEquiv_tmul_apply]
      simp [← ConstantGroup.functionAlgEquiv_apply, functionAlgEquiv_coordFunc])
    (by
      rw [map_sub, map_pow, liftPrimBialgHom_ι, one_smul]
      apply (ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod p))).injective; ext g
      rw [map_sub, map_pow, map_zero, Pi.sub_apply, Pi.pow_apply, Pi.zero_apply,
        functionAlgEquiv_coordFunc, ← map_pow, ← map_sub, ZMod.pow_card, sub_self, map_zero])

private theorem coordBialgHom_gen : coordBialgHom (R := R) p (gen p) = coordFunc (R := R) p :=
  liftQuotPrimBialgHom_mk_ι_one _ _ _ _ _ _ _

/-- The Lagrange idempotent class `1 - (x̄ - κ_R(c)) ^ (p - 1)` in `CoordinateRing p`. -/
noncomputable def lagrangeIdempotent (c : ZMod p) : CoordinateRing (R := R) p :=
  1 - (gen (R := R) p - algebraMap R _ (ZMod.castHom dvd_rfl R c)) ^ (p - 1)

private theorem coordBialgHom_lagrangeIdempotent (c : ZMod p) :
    coordBialgHom (R := R) p (lagrangeIdempotent (R := R) p c) =
      ConstantGroup.delta R (Multiplicative (ZMod p)) (Multiplicative.ofAdd c) := by
  classical
  apply (ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod p))).injective; ext g
  rw [show coordBialgHom (R := R) p (lagrangeIdempotent (R := R) p c) =
      1 - (coordFunc (R := R) p - algebraMap R _ (ZMod.castHom dvd_rfl R c)) ^ (p - 1) by
      rw [lagrangeIdempotent, map_sub, map_one, map_pow, map_sub, coordBialgHom_gen,
        AlgHomClass.commutes],
    ConstantGroup.functionAlgEquiv_delta, Pi.single_apply, map_sub, map_one, map_pow, map_sub,
    AlgHomClass.commutes, Pi.sub_apply, Pi.one_apply, Pi.pow_apply, Pi.sub_apply,
    functionAlgEquiv_coordFunc, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    ← map_sub, ← map_pow]; by_cases hgc : g = Multiplicative.ofAdd c
  · rw [show Multiplicative.toAdd g = c by rw [hgc, toAdd_ofAdd], sub_self,
      zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), map_zero, sub_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hgc h]
  · simp [hgc, ZMod.pow_card_sub_one_eq_one (show Multiplicative.toAdd g - c ≠ 0 from fun h0 ↦
      hgc (by rw [← ofAdd_toAdd g, sub_eq_zero.mp h0]))]

private noncomputable def lagrangeLinear :
    ConstantGroup.coordinateRing R (Multiplicative (ZMod p)) →ₗ[R] CoordinateRing (R := R) p where
  toFun f := ∑ c : ZMod p,
    (ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod p)) f (Multiplicative.ofAdd c)) •
      lagrangeIdempotent (R := R) p c
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

private theorem coordBialgHom_lagrangeLinear
    (f : ConstantGroup.coordinateRing R (Multiplicative (ZMod p))) :
    coordBialgHom (R := R) p (lagrangeLinear (R := R) p f) = f := by
  classical
  apply (ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod p))).injective; ext g
  simp only [lagrangeLinear, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply, map_smul,
    coordBialgHom_lagrangeIdempotent, ConstantGroup.functionAlgEquiv_delta, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Multiplicative.toAdd g) (fun c _ hcg ↦ by
      simp [show g ≠ Multiplicative.ofAdd c from fun h ↦ hcg (by rw [h, toAdd_ofAdd])])
    fun hg ↦ absurd (Finset.mem_univ _) hg]; simp

/-- Explicit commutative Hopf `R`-algebra isomorphism `𝒪(𝔾ₐ) / (x ^ p - x) ≃ₐc[R] 𝒪((ℤ/pℤ)_R)`
over any commutative ring `R` of characteristic `p`. -/
noncomputable def coordBialgEquiv :
    CoordinateRing (R := R) p ≃ₐc[R] ConstantGroup.coordinateRing R (Multiplicative (ZMod p)) :=
  BialgEquiv.ofBijective (coordBialgHom (R := R) p) <| by
    have hpow : ∀ k : ℕ, lagrangeLinear p (coordBialgHom p ((gen p) ^ k)) = (gen (R := R) p) ^ k :=
      fun k ↦ by
      have hdvd : (X ^ p - X : (ZMod p)[X]) ∣
          X ^ k - ∑ c : ZMod p, C (c ^ k) * (1 - (X - C c) ^ (p - 1)) := by
        rw [zmod_X_pow_sub_X_eq_prod p]; refine Finset.prod_dvd_of_coprime
          (fun _ _ _ _ hab ↦ pairwise_coprime_X_sub_C Function.injective_id hab) fun a _ ↦ ?_
        rw [dvd_iff_isRoot, IsRoot.def, ← coe_evalRingHom, map_sub, map_pow, coe_evalRingHom,
          eval_X, ← coe_evalRingHom, map_sum, Finset.sum_congr rfl fun c _ ↦
            show evalRingHom a (C (c ^ k) * (1 - (X - C c) ^ (p - 1))) =
              if c = a then a ^ k else 0 by
            simp only [coe_evalRingHom, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X]
            by_cases hca : c = a
            · subst hca; simp [zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)]
            · simp [hca, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (Ne.symm hca))]]; simp
      obtain ⟨Q, hQ⟩ := hdvd
      let κ := (algebraMap R (CoordinateRing (R := R) p)).comp (ZMod.castHom dvd_rfl R)
      have hgp : (gen (R := R) p) ^ p - gen (R := R) p = 0 := by
        change Ideal.Quotient.mk _ _ ^ p - Ideal.Quotient.mk _ _ = 0
        rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hopfIdeal_toIdeal]
        exact Ideal.mem_span_singleton_self _
      have hev := congrArg (eval₂RingHom κ (gen (R := R) p)) hQ
      simp only [map_sub, map_pow, coe_eval₂RingHom, eval₂_X, map_sum, map_mul, eval₂_C, map_one,
        hgp, zero_mul] at hev
      refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans (sub_eq_zero.mp hev).symm
      rw [map_pow, coordBialgHom_gen, map_pow, Pi.pow_apply, functionAlgEquiv_coordFunc,
        toAdd_ofAdd, Algebra.smul_def, map_pow, lagrangeIdempotent]; rfl
    have hleft : ∀ z, lagrangeLinear p (coordBialgHom (R := R) p z) = z := fun z ↦ by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      suffices ∀ q : R[X], lagrangeLinear p (coordBialgHom (R := R) p
          (Ideal.Quotient.mk (hopfIdeal (R := R) p).toIdeal ((symEquivPoly R).symm q))) =
            Ideal.Quotient.mk (hopfIdeal (R := R) p).toIdeal ((symEquivPoly R).symm q) by
        simpa using this (symEquivPoly R w)
      intro q; refine Polynomial.induction_on' q (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
        fun k r ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, ← Algebra.smul_def,
        map_smul, map_pow, show (symEquivPoly R).symm X = ι R R 1 by simp [symEquivPoly],
        show Ideal.Quotient.mk (hopfIdeal (R := R) p).toIdeal (r • (ι R R 1) ^ k) =
          r • (gen (R := R) p) ^ k by simp [Algebra.smul_def, gen], map_smul, map_smul, hpow]
    exact ⟨Function.LeftInverse.injective hleft,
      Function.RightInverse.surjective (coordBialgHom_lagrangeLinear (R := R) p)⟩

/-- `coordBialgEquiv` sends the generator class `gen p` to `coordFunc p`. -/
@[simp, grind =] theorem coordBialgEquiv_gen :
    coordBialgEquiv (R := R) p (gen (R := R) p) = coordFunc (R := R) p := coordBialgHom_gen p

/-- `coordBialgEquiv` sends `lagrangeIdempotent p c` to the indicator `δ_c`. -/
@[simp, grind =] theorem coordBialgEquiv_lagrangeIdempotent (c : ZMod p) :
    coordBialgEquiv (R := R) p (lagrangeIdempotent (R := R) p c) =
      ConstantGroup.delta R (Multiplicative (ZMod p)) (Multiplicative.ofAdd c) :=
  coordBialgHom_lagrangeIdempotent (R := R) p c

/-- Inverse of `coordBialgEquiv` sends the indicator `δ_c` to `lagrangeIdempotent p c`. -/
@[simp, grind =] theorem coordBialgEquiv_symm_delta (c : ZMod p) : (coordBialgEquiv (R := R) p).symm
    (ConstantGroup.delta R (Multiplicative (ZMod p)) (Multiplicative.ofAdd c)) =
      lagrangeIdempotent (R := R) p c := (coordBialgEquiv (R := R) p).toEquiv.symm_apply_eq.mpr
  (coordBialgEquiv_lagrangeIdempotent (R := R) p c).symm

/-- Explicit Lagrange interpolation formula for `(coordBialgEquiv p).symm`. -/
theorem coordBialgEquiv_symm_apply (f : ConstantGroup.coordinateRing R (Multiplicative (ZMod p))) :
    (coordBialgEquiv (R := R) p).symm f = ∑ c : ZMod p,
      (ConstantGroup.functionAlgEquiv R (Multiplicative (ZMod p)) f (Multiplicative.ofAdd c)) •
        lagrangeIdempotent (R := R) p c := (coordBialgEquiv (R := R) p).toEquiv.injective <|
  (BialgEquiv.apply_symm_apply (coordBialgEquiv (R := R) p) f).trans
    (coordBialgHom_lagrangeLinear (R := R) p f).symm

/-- Over any commutative `R`-algebra `A` that is an integral domain, `{a : A | a ^ p - a = 0}`
equals `Set.range (ZMod.castHom dvd_rfl A)`. -/
theorem setOf_pow_sub_self_eq_zero_of_isDomain {A : Type v} [CommRing A] [Algebra R A]
    [IsDomain A] : {a : A | a ^ p - a = 0} = Set.range (ZMod.castHom dvd_rfl A) := by
  classical
  set κ : ZMod p →+* A := (algebraMap R A).comp (ZMod.castHom dvd_rfl R)
  set ιA : ZMod (ringChar A) →+* A := ZMod.castHom dvd_rfl A
  have : NeZero (ringChar A) := ⟨CharP.eq A (ringChar.of_eq rfl)
    (CharP.of_ringHom_of_ne_zero κ p (Fact.out : p.Prime).ne_zero) ▸ (Fact.out : p.Prime).ne_zero⟩
  have hrange : Set.range ιA = Set.range κ := by
    ext x; constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨c.val, (map_natCast _ c.val).trans
      ((map_natCast _ c.val).symm.trans (by rw [ZMod.natCast_zmod_val]))⟩
  change {a : A | a ^ p - a = 0} = Set.range ιA; rw [hrange]
  refine Set.Subset.antisymm (fun a (ha : a ^ p - a = 0) ↦ ?_) fun _ ⟨c, hc⟩ ↦ ?_
  · have hprod := congrArg (eval₂RingHom κ a) (zmod_X_pow_sub_X_eq_prod p)
    simp only [map_sub, map_pow, coe_eval₂RingHom, eval₂_X, ha, map_prod, eval₂_C] at hprod
    obtain ⟨c, -, hc0⟩ := Finset.prod_eq_zero_iff.mp hprod.symm
    exact ⟨c, (sub_eq_zero.mp hc0).symm⟩
  · subst hc; change (κ c) ^ p - κ c = 0; rw [← map_pow, ZMod.pow_card, sub_self]
end CharP
end ArtinSchreier

/-! ### 3. Divided-power convolution and Cartier self-duality of `α_p` -/
namespace AlphaP
open TauCeti TauCeti.AlphaP
universe u
variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
/-- Truncated-polynomial presentation `𝒪(α_p) ≃ₐ[R] AdjoinRoot (X ^ p : R[X])`. -/
noncomputable def adjoinRootEquiv : CoordinateRing (R := R) p ≃ₐ[R] AdjoinRoot (X ^ p : R[X]) :=
  Ideal.quotientEquivAlg (hopfIdeal (R := R) p).toIdeal (Ideal.span {X ^ p})
    (symEquivPoly R) (by simp [symEquivPoly, Ideal.map_span])

/-- The primitive coordinate generator `x̄` of `AlphaP.CoordinateRing p`. -/
noncomputable def gen : CoordinateRing (R := R) p :=
  Bialgebra.Quotient.mkBialgHom (R := R) (hopfIdeal (R := R) p).toIdeal (ι R R 1)

/-- `adjoinRootEquiv p` sends `gen p` to `AdjoinRoot.root (X ^ p : R[X])`. -/
@[simp, grind =] theorem adjoinRootEquiv_gen :
    adjoinRootEquiv p (gen (R := R) p) = AdjoinRoot.root (X ^ p : R[X]) := by
  change Ideal.quotientEquivAlg _ _ (symEquivPoly R) _ (Ideal.Quotient.mk _ (ι R R 1)) = _
  rw [Ideal.quotientEquivAlg_mk, show symEquivPoly R (ι R R 1) = X by simp [symEquivPoly]]
  exact AdjoinRoot.mk_X

/-- `(adjoinRootEquiv p).symm` sends `AdjoinRoot.root (X ^ p : R[X])` to `gen p`. -/
@[simp, grind =] theorem adjoinRootEquiv_symm_root :
    (adjoinRootEquiv (R := R) p).symm (AdjoinRoot.root (X ^ p : R[X])) = gen (R := R) p := by
  rw [AlgEquiv.symm_apply_eq, adjoinRootEquiv_gen]

/-- The `p`-th power of the generator `gen p` vanishes in `AlphaP.CoordinateRing p`. -/
@[simp, grind =] theorem gen_pow_eq_zero : (gen (R := R) p) ^ p = 0 := mk_ι_pow_eq_zero p

/-- The counit of `AlphaP.CoordinateRing p` vanishes on `gen p`. -/
@[simp, grind =] theorem counit_gen_alphaP : Coalgebra.counit (R := R) (gen (R := R) p) = 0 := by
  rw [gen, CoalgHomClass.counit_comp_apply, SymmetricAlgebra.counit_ι]

/-- The generator `gen p` of `AlphaP.CoordinateRing p` is primitive. -/
@[simp, grind =] theorem comul_gen_alphaP :
    Coalgebra.comul (R := R) (gen (R := R) p) = gen p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] gen p := by
  set q := Bialgebra.Quotient.mkBialgHom (R := R) (hopfIdeal (R := R) p).toIdeal
  have h := CoalgHomClass.map_comp_comul_apply q (ι R R 1)
  rw [SymmetricAlgebra.comul_ι, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul] at h
  change Coalgebra.comul (R := R) (q (ι R R 1)) = q (ι R R 1) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] q (ι R R 1)
  rw [← h]; change q (ι R R 1) ⊗ₜ[R] q 1 + q 1 ⊗ₜ[R] q (ι R R 1) = _; rw [map_one q]

/-- The rank-`p` monomial `R`-basis `{1, x̄, …, x̄ ^ (p - 1)}` of `AlphaP.CoordinateRing p`. -/
noncomputable def basis : Module.Basis (Fin p) R (CoordinateRing (R := R) p) :=
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (R := R) (Fact.out (p := p.Prime)).ne_one
  ((AdjoinRoot.powerBasis' (monic_X_pow p)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow]))).map
      (adjoinRootEquiv (R := R) p).symm.toLinearEquiv

/-- The `j`-th element of `AlphaP.basis p` is `(gen p) ^ j.val`. -/
@[simp, grind =] theorem basis_apply (j : Fin p) :
    basis (R := R) p j = (gen (R := R) p) ^ j.val := by
  rw [basis, Module.Basis.map_apply, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
    PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, AlgEquiv.toLinearEquiv_apply, map_pow,
    adjoinRootEquiv_symm_root, Fin.val_cast]

/-- `AlphaP.CoordinateRing p` is a free `R`-module. -/
noncomputable scoped instance instModuleFreeCoordinateRing :
    Module.Free R (CoordinateRing (R := R) p) :=
  Module.Free.of_basis (basis (R := R) p)

/-- `AlphaP.CoordinateRing p` is a finitely generated `R`-module. -/
noncomputable scoped instance instModuleFiniteCoordinateRing :
    Module.Finite R (CoordinateRing (R := R) p) := Module.Finite.of_basis (basis (R := R) p)

/-- `AlphaP.CoordinateRing p` is a projective `R`-module. -/
noncomputable scoped instance instModuleProjectiveCoordinateRing :
    Module.Projective R (CoordinateRing (R := R) p) := inferInstance

/-- `AlphaP.CoordinateRing p` is cocommutative over `R`. -/
noncomputable scoped instance instIsCocommCoordinateRing :
    Coalgebra.IsCocomm R (CoordinateRing (R := R) p) := TauCeti.Coalgebra.IsCocomm.of_surjective
  (Bialgebra.Quotient.mkBialgHom (R := R) (hopfIdeal p).toIdeal)
  (Bialgebra.Quotient.mkBialgHom_surjective _)

/-- The `j`-th dual linear functional `ξ_j ∈ 𝒪(α_p)^∨` dual to `AlphaP.basis p`. -/
noncomputable def dualBasis (j : Fin p) : ConvolutionDual R (CoordinateRing (R := R) p) :=
  toConv ((basis (R := R) p).coord j)

/-- The linear generator `y = ξ_1 ∈ 𝒪(α_p)^∨` dual to `x̄`. -/
noncomputable def dualGen : ConvolutionDual R (CoordinateRing (R := R) p) :=
  dualBasis p ⟨1, (Fact.out : p.Prime).one_lt⟩

/-- Evaluation of `dualBasis p j` on `(gen p) ^ m` for `m < p` yields the Kronecker delta. -/
@[simp, grind =] theorem ofConv_dualBasis_pow_gen (j : Fin p) {m : ℕ} (hm : m < p) :
    (dualBasis (R := R) p j).ofConv ((gen (R := R) p) ^ m) = if j.val = m then 1 else 0 := by
  rw [← basis_apply (R := R) p ⟨m, hm⟩, dualBasis, ofConv_toConv, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp only [Fin.ext_iff]

/-- For `m < p`, `(dualGen p).ofConv ((gen p) ^ m)` equals `1` if `m = 1` and `0` otherwise. -/
theorem ofConv_dualGen_pow_gen {m : ℕ} (hm : m < p) :
    (dualGen (R := R) p).ofConv ((gen (R := R) p) ^ m) = if m = 1 then 1 else 0 := by
  rw [dualGen, ofConv_dualBasis_pow_gen p _ hm]; simp [eq_comm]

/-- `(dualGen p).ofConv` vanishes on `1`. -/
@[simp, grind =] theorem ofConv_dualGen_one : (dualGen (R := R) p).ofConv 1 = 0 := by
  rw [← pow_zero (gen (R := R) p), ofConv_dualGen_pow_gen p (Fact.out : p.Prime).pos]; simp

/-- The counit of `𝒪(α_p)^∨` vanishes on `dualGen p`. -/
@[grind =] theorem counit_dualGen : Coalgebra.counit (R := R) (dualGen (R := R) p) = 0 := by
  rw [ConvolutionDual.counit_apply, ofConv_dualGen_one]

/-- The dual generator `dualGen p ∈ 𝒪(α_p)^∨` is primitive. -/
@[simp, grind =] theorem comul_dualGen : Coalgebra.comul (R := R) (dualGen (R := R) p) =
    dualGen p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] dualGen p := by
  apply (ConvolutionDual.dualDistribEquiv R (CoordinateRing (R := R) p)).injective
  refine ((basis (R := R) p).tensorProduct (basis (R := R) p)).ext fun ⟨a, b⟩ ↦ ?_
  rw [Module.Basis.tensorProduct_apply', ConvolutionDual.dualDistribEquiv_comul_apply, map_add,
    LinearMap.add_apply, ConvolutionDual.dualDistribEquiv_tmul_apply,
    ConvolutionDual.dualDistribEquiv_tmul_apply, basis_apply, basis_apply, ← pow_add]
  have hc : ∀ k : ℕ,
      (1 : ConvolutionDual R (CoordinateRing (R := R) p)).ofConv ((gen (R := R) p) ^ k) =
        if k = 0 then 1 else 0 := fun k ↦ by
    rw [LinearMap.ofConv_one_eq_counit, Bialgebra.counit_pow, counit_gen_alphaP]
    rcases k with _ | k <;> simp
  rw [ofConv_dualGen_pow_gen p a.isLt, ofConv_dualGen_pow_gen p b.isLt, hc, hc]
  have hp2 := (Fact.out : p.Prime).two_le; rcases lt_or_ge (a.val + b.val) p with hab | hab
  · rw [ofConv_dualGen_pow_gen p hab]; rcases eq_or_ne a.val 1 with ha1 | ha1
    · rcases eq_or_ne b.val 0 with hb0 | hb0
      · simp [ha1, hb0]
      · rcases eq_or_ne b.val 1 with hb1 | hb1 <;> simp [ha1, hb0, hb1]
    · rcases eq_or_ne a.val 0 with ha0 | ha0
      · rcases eq_or_ne b.val 1 with hb1 | hb1 <;> simp [ha0, hb1]
      · simp [ha1, ha0, show a.val + b.val ≠ 1 by omega]
  · rw [pow_eq_zero_of_le hab (gen_pow_eq_zero p), map_zero]; rcases eq_or_ne a.val 1 with ha1 | ha1
    · have hb0 : b.val ≠ 0 := by omega
      rcases eq_or_ne b.val 1 with hb1 | hb1 <;> simp [ha1, hb0, hb1]
    · rcases eq_or_ne b.val 1 with hb1 | hb1 <;>
        simp [ha1, hb1, show b.val = 1 → a.val ≠ 0 by omega]

private theorem comul_gen_pow (m : ℕ) :
    Coalgebra.comul (R := R) ((gen (R := R) p) ^ m) = ∑ i ∈ Finset.range (m + 1),
      (m.choose i : R) • (((gen p) ^ i) ⊗ₜ[R] ((gen p) ^ (m - i))) := by
  have hcomm : Commute (gen (R := R) p ⊗ₜ[R] (1 : CoordinateRing (R := R) p))
      ((1 : CoordinateRing (R := R) p) ⊗ₜ[R] gen (R := R) p) := by
    rw [commute_iff_eq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  rw [Bialgebra.comul_pow, comul_gen_alphaP, hcomm.add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← Nat.cast_comm,
    Nat.cast_smul_eq_nsmul R, nsmul_eq_mul]

/-- Divided-power convolution formula in `𝒪(α_p)^∨`: for `k, m < p`, `(dualGen p) ^ k` evaluates
on `(gen p) ^ m` as `δ_{k,m} (k! : R)`. -/
theorem ofConv_dualGen_pow_apply {k m : ℕ} (hk : k < p) (hm : m < p) :
    ((dualGen (R := R) p) ^ k).ofConv ((gen (R := R) p) ^ m) =
      if k = m then (k.factorial : R) else 0 := by
  induction k generalizing m with
  | zero =>
      rw [pow_zero, LinearMap.ofConv_one_eq_counit, Bialgebra.counit_pow, counit_gen_alphaP]
      rcases m with _ | m <;> simp
  | succ k ih =>
      rw [pow_succ', LinearMap.convMul_apply, comul_gen_pow, map_sum, map_sum, Finset.sum_congr rfl
        fun i hi ↦ show LinearMap.mul' R R (TensorProduct.map (dualGen (R := R) p).ofConv
          ((dualGen (R := R) p) ^ k).ofConv
          ((m.choose i : R) • (((gen (R := R) p) ^ i) ⊗ₜ[R] ((gen (R := R) p) ^ (m - i))))) =
            if i = 1 ∧ k = m - 1 then (m.choose 1 : R) * (k.factorial : R) else 0 by
          rw [map_smul, TensorProduct.map_tmul, map_smul, LinearMap.mul'_apply,
            ofConv_dualGen_pow_gen p
              (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hm),
            ih (Nat.lt_of_succ_lt hk) (lt_of_le_of_lt (Nat.sub_le m i) hm)]; by_cases hi1 : i = 1
          · subst hi1; by_cases hkm : k = m - 1 <;> simp [hkm, smul_eq_mul]
          · simp [hi1]]; by_cases hkm : k + 1 = m
      · subst hkm; rw [Finset.sum_eq_single 1 (fun _ _ hb1 ↦ by simp [hb1])
          fun h1 ↦ absurd (Finset.mem_range.mpr (by omega)) h1]; simp [Nat.factorial_succ, mul_comm]
      · rw [Finset.sum_eq_zero fun i hi ↦ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp [show ¬ (i = 1 ∧ k = m - 1) by omega]]; simp [hkm]

/-- In `𝒪(α_p)^∨`, the `p`-th convolution power `(dualGen p) ^ p` vanishes. -/
@[simp, grind =] theorem dualGen_pow_eq_zero : (dualGen (R := R) p) ^ p = 0 := by
  apply WithConv.ofConv_injective; refine (basis (R := R) p).ext fun j ↦ ?_
  rw [WithConv.ofConv_zero, LinearMap.zero_apply, basis_apply,
    congrArg ((dualGen (R := R) p) ^ ·) (Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le).symm,
    pow_succ', LinearMap.convMul_apply, comul_gen_pow, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [map_smul, TensorProduct.map_tmul, map_smul, LinearMap.mul'_apply,
    ofConv_dualGen_pow_gen p (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) j.isLt),
    ofConv_dualGen_pow_apply p (Nat.sub_lt (Fact.out : p.Prime).pos zero_lt_one)
      (lt_of_le_of_lt (Nat.sub_le j.val i) j.isLt)]; by_cases hi1 : i = 1
  · subst hi1; have h1j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); have := j.isLt
    simp [show p - 1 ≠ j.val - 1 by omega]
  · simp [hi1]

private noncomputable def selfDualBialgHom :
    CoordinateRing (R := R) p →ₐc[R] ConvolutionDual R (CoordinateRing (R := R) p) :=
  liftQuotPrimBialgHom (hopfIdeal (R := R) p).toIdeal _ (hopfIdeal_toIdeal p)
    (dualGen (R := R) p) (counit_dualGen p) (comul_dualGen p)
    (by rw [map_pow, liftPrimBialgHom_ι, one_smul, dualGen_pow_eq_zero])

private theorem selfDualBialgHom_gen : selfDualBialgHom (R := R) p (gen p) = dualGen (R := R) p :=
  liftQuotPrimBialgHom_mk_ι_one _ _ _ _ _ _ _

private theorem castHom_inv_factorial_mul (j : Fin p) :
    ZMod.castHom dvd_rfl R ((j.val.factorial : ZMod p)⁻¹) * (j.val.factorial : R) = 1 := by
  have hne : (j.val.factorial : ZMod p) ≠ 0 := fun h0 ↦ not_le_of_gt j.isLt
    (((Fact.out (p := p.Prime)).dvd_factorial).mp ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  rw [← map_natCast (ZMod.castHom dvd_rfl R), ← map_mul, inv_mul_cancel₀ hne, map_one]

/-- Self-duality bialgebra isomorphism `𝒪(α_p) ≃ₐc[R] 𝒪(α_p)^∨` sending `gen p` to `dualGen p`. -/
noncomputable def selfDualBialgEquiv :
    CoordinateRing (R := R) p ≃ₐc[R] ConvolutionDual R (CoordinateRing (R := R) p) :=
  BialgEquiv.ofBijective (selfDualBialgHom (R := R) p) <| by
    classical
    let bD : Module.Basis (Fin p) R (ConvolutionDual R (CoordinateRing (R := R) p)) :=
      (basis (R := R) p).dualBasis.map (WithConv.linearEquiv R _).symm
    have hbD : ∀ j, bD j = dualBasis (R := R) p j := fun j ↦ WithConv.ofConv_injective <|
      (basis (R := R) p).ext fun m ↦ by
        rw [Module.Basis.map_apply]; change ((basis (R := R) p).dualBasis j) (basis (R := R) p m) =
          (dualBasis (R := R) p j).ofConv (basis (R := R) p m)
        rw [Module.Basis.dualBasis_apply_self, dualBasis, ofConv_toConv, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply]
        exact if_congr eq_comm rfl rfl
    have hself : ∀ j : Fin p, (selfDualBialgHom (R := R) p).toLinearMap (basis (R := R) p j) =
        (j.val.factorial : R) • bD j := fun j ↦ by
      change selfDualBialgHom (R := R) p (basis (R := R) p j) = _
      rw [basis_apply, hbD]; apply WithConv.ofConv_injective; refine (basis p).ext fun m ↦ ?_
      rw [map_pow, selfDualBialgHom_gen, basis_apply, ofConv_dualGen_pow_apply p j.isLt m.isLt,
        WithConv.ofConv_smul, LinearMap.smul_apply, ofConv_dualBasis_pow_gen p j m.isLt]
      by_cases hjm : j.val = m.val <;> simp [hjm]
    let fL := (selfDualBialgHom (R := R) p).toLinearMap
    let invL := bD.constr R fun j ↦
      ZMod.castHom dvd_rfl R ((j.val.factorial : ZMod p)⁻¹) • basis (R := R) p j
    have hl : (invL.comp fL : CoordinateRing (R := R) p →ₗ[R] CoordinateRing (R := R) p) =
        LinearMap.id := (basis (R := R) p).ext fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, hself, map_smul, Module.Basis.constr_basis,
        smul_smul, mul_comm, castHom_inv_factorial_mul p j, one_smul]
    have hr : (fL.comp invL : ConvolutionDual R (CoordinateRing (R := R) p) →ₗ[R]
        ConvolutionDual R (CoordinateRing (R := R) p)) = LinearMap.id := bD.ext fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis, map_smul, hself,
        smul_smul, castHom_inv_factorial_mul p j, one_smul]
    have hli : Function.LeftInverse invL (selfDualBialgHom (R := R) p) := fun x ↦ by
      have hx := DFunLike.congr_fun hl x; rwa [LinearMap.comp_apply, LinearMap.id_apply] at hx
    have hri : Function.RightInverse invL (selfDualBialgHom (R := R) p) := fun y ↦ by
      have hy := DFunLike.congr_fun hr y; rwa [LinearMap.comp_apply, LinearMap.id_apply] at hy
    exact ⟨hli.injective, hri.surjective⟩

/-- `selfDualBialgEquiv p` sends `gen p` to `dualGen p`. -/
@[simp, grind =] theorem selfDualBialgEquiv_gen :
    selfDualBialgEquiv (R := R) p (gen (R := R) p) = dualGen (R := R) p := selfDualBialgHom_gen p

/-- `(selfDualBialgEquiv p).symm` sends `dualGen p` to `gen p`. -/
@[simp, grind =] theorem selfDualBialgEquiv_symm_dualGen :
    (selfDualBialgEquiv (R := R) p).symm (dualGen (R := R) p) = gen (R := R) p :=
  (selfDualBialgEquiv (R := R) p).toEquiv.symm_apply_eq.mpr (selfDualBialgEquiv_gen p).symm

/-- Inverse action of `selfDualBialgEquiv` on dual basis elements: `ξ_j ↦ (j!)⁻¹ • x̄ ^ j`. -/
@[simp] theorem selfDualBialgEquiv_symm_dualBasis (j : Fin p) :
    (selfDualBialgEquiv (R := R) p).symm (dualBasis (R := R) p j) =
      ZMod.castHom dvd_rfl R ((j.val.factorial : ZMod p)⁻¹) • ((gen (R := R) p) ^ j.val) := by
  apply (selfDualBialgEquiv (R := R) p).toEquiv.injective
  change selfDualBialgEquiv (R := R) p ((selfDualBialgEquiv (R := R) p).symm _) =
    selfDualBialgEquiv (R := R) p _
  rw [BialgEquiv.apply_symm_apply, map_smul, map_pow, selfDualBialgEquiv_gen]
  apply WithConv.ofConv_injective; refine (basis (R := R) p).ext fun m ↦ ?_
  rw [basis_apply, WithConv.ofConv_smul, LinearMap.smul_apply,
    ofConv_dualBasis_pow_gen p j m.isLt, ofConv_dualGen_pow_apply p j.isLt m.isLt, smul_eq_mul]
  by_cases hjm : j = m
  · subst hjm; simp only [↓reduceIte]; exact (castHom_inv_factorial_mul p j).symm
  · simp [Fin.val_ne_of_ne hjm]

variable (R) in
/-- `AlphaP.CoordinateRing p` in `FiniteLocallyFreeBicommutativeHopfAlgCat R`. -/
noncomputable def finiteLocallyFreeHopfAlg : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R :=
  FiniteLocallyFreeBicommutativeHopfAlgCat.of R (CoordinateRing (R := R) p)

variable (R) in
/-- `α_{p, R}` in `FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)`. -/
noncomputable def finiteLocallyFreeGroupScheme :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).functor.obj (op (finiteLocallyFreeHopfAlg R p))

variable (R) in
/-- Categorical Cartier self-duality `D(α_{p, R}) ≅ α_{p, R}`. -/
noncomputable def cartierDualIso :
    FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
        (finiteLocallyFreeGroupScheme R p) ≅ finiteLocallyFreeGroupScheme R p :=
  FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualHopfSpecIso R
      (finiteLocallyFreeHopfAlg R p) ≪≫
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).functor.mapIso (ObjectProperty.isoMk (finiteLocallyFreeBicommutativeHopfAlgProperty R)
        (_root_.CommHopfAlgCat.isoMk (selfDualBialgEquiv (R := R) p))).op
end AlphaP

/-! ### 4. Pairwise non-isomorphism of the rank-`p` triad and the `p = 2` algebra contrast -/
namespace AlgebraicGroup
open TauCeti
/-- In any monoid bialgebra `S[G]` over a commutative semiring `S` with cancellative addition,
every primitive element `z` satisfying `Δ(z) = z ⊗ₜ 1 + 1 ⊗ₜ z` is zero. -/
theorem eq_zero_of_comul_eq_prim_monoidAlgebra {S G : Type*} [CommSemiring S] [IsCancelAdd S]
    [Monoid G] {z : MonoidAlgebra S G}
    (hz : Coalgebra.comul (R := S) z = z ⊗ₜ[S] 1 + 1 ⊗ₜ[S] z) : z = 0 := by
  classical
  have hdiag : ∀ g : G, z.coeff g = if g = 1 then z.coeff 1 + z.coeff 1 else 0 := fun g ↦ by
    let cg : MonoidAlgebra S G →ₗ[S] S :=
      (FunLike.evalLinearMap S _ g).comp (MonoidAlgebra.coeffLinearEquiv S).toLinearMap
    let φ : MonoidAlgebra S G ⊗[S] MonoidAlgebra S G →ₗ[S] S :=
      LinearMap.mul' S S ∘ₗ TensorProduct.map cg cg
    have hφ : ∀ w : MonoidAlgebra S G, φ (Coalgebra.comul (R := S) w) = w.coeff g := fun w ↦
      MonoidAlgebra.induction_linear w (by simp) (fun _ _ hx hy ↦ by
          rw [map_add, map_add, hx, hy, MonoidAlgebra.coeff_add, add_apply]) fun x r ↦ by
        rw [show MonoidAlgebra.single x r = r • MonoidAlgebra.single x (1 : S) by simp, map_smul,
          MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
          TensorProduct.map_tmul, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul,
          LinearMap.mul'_apply]; simp only [cg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          MonoidAlgebra.coeffLinearEquiv_apply, FunLike.evalLinearMap_apply,
          MonoidAlgebra.lsingle_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          smul_eq_mul]
        by_cases hxg : g = x <;> simp [hxg]
    have hrhs : φ (z ⊗ₜ[S] 1 + 1 ⊗ₜ[S] z) = if g = 1 then z.coeff 1 + z.coeff 1 else 0 := by
      simp only [φ, cg, map_add, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
        FunLike.evalLinearMap_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases hg1 : g = 1
      · subst hg1; simp
      · simp [hg1]
    exact (hφ z).symm.trans ((congrArg φ hz).trans hrhs)
  apply MonoidAlgebra.ext; ext g; by_cases hg1 : g = 1
  · subst hg1; simpa using add_left_cancel (a := z.coeff 1) (by simpa using (hdiag 1).symm)
  · simpa [hg1] using hdiag g
end AlgebraicGroup

open TauCeti in
private theorem not_algEquiv_constant_of_subsingleton {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hsub : ∀ (m : Ideal R), m.IsMaximal → Subsingleton (B →ₐ[R] (R ⧸ m))) :
    ¬ Nonempty (B ≃ₐ[R] ConstantGroup.coordinateRing R (Multiplicative (ZMod p))) := fun ⟨e⟩ ↦ by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (R := R) (Fact.out : p.Prime).ne_one
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R; let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have heq : (((Ideal.Quotient.mkₐ R m).comp
      (ConstantGroup.eval R (Multiplicative (ZMod p)) 1)).comp e.toAlgHom) =
    (((Ideal.Quotient.mkₐ R m).comp
      (ConstantGroup.eval R (Multiplicative (ZMod p)) (RootsOfUnityGroup.generator p))).comp
        e.toAlgHom) := (hsub m hm).elim _ _
  have hd := DFunLike.congr_fun heq (e.symm (ConstantGroup.delta R (Multiplicative (ZMod p)) 1))
  classical
  have hne : RootsOfUnityGroup.generator p ≠ 1 := RootsOfUnityGroup.generator_ne_one p
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
    ConstantGroup.eval_apply, ConstantGroup.functionAlgEquiv_delta, Pi.single_eq_same,
    Pi.single_eq_of_ne hne, map_one, map_zero] at hd; exact one_ne_zero hd

namespace AlphaP
open TauCeti TauCeti.AlphaP
section NonIsomorphism
variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
/-- Over any commutative ring `R` of prime characteristic `p` (automatically nontrivial), `𝒪(α_p)`
and `𝒪(μ_p) = R[ℤ/pℤ]` are not isomorphic as `R`-bialgebras. -/
theorem not_nonempty_bialgEquiv_muP :
    ¬ Nonempty (CoordinateRing (R := R) p ≃ₐc[R] MonoidAlgebra R (Multiplicative (ZMod p))) :=
  fun ⟨e⟩ ↦ by
    have h1 := CoalgHomClass.map_comp_comul_apply e (gen (R := R) p)
    rw [comul_gen_alphaP, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul] at h1
    have hxprim : Coalgebra.comul (R := R) (e (gen (R := R) p)) =
        e (gen (R := R) p) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] e (gen (R := R) p) := by
      rw [← h1]; change e (gen (R := R) p) ⊗ₜ[R] e 1 + e 1 ⊗ₜ[R] e (gen p) = _; rw [map_one e]
    exact mk_ι_ne_zero p
      (e.injective
        ((AlgebraicGroup.eq_zero_of_comul_eq_prim_monoidAlgebra hxprim).trans (map_zero e).symm))

/-- Over any commutative ring `R` of prime characteristic `p`, `𝒪(α_p)` and `𝒪((ℤ/pℤ)_R)` are not
isomorphic even as commutative `R`-algebras. -/
theorem not_nonempty_algEquiv_constant : ¬ Nonempty (CoordinateRing (R := R) p ≃ₐ[R]
    ConstantGroup.coordinateRing R (Multiplicative (ZMod p))) :=
  not_algEquiv_constant_of_subsingleton p fun m hm ↦ by
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    exact ⟨fun f₁ f₂ ↦ WithConv.toConv_injective (Subsingleton.elim (toConv f₁) (toConv f₂))⟩

/-- Over any commutative ring `R` of prime characteristic `p`, `𝒪(α_p)` and `𝒪((ℤ/pℤ)_R)` are not
isomorphic as `R`-bialgebras. -/
theorem not_nonempty_bialgEquiv_constant : ¬ Nonempty (CoordinateRing (R := R) p ≃ₐc[R]
    ConstantGroup.coordinateRing R (Multiplicative (ZMod p))) :=
  fun ⟨e⟩ ↦ not_nonempty_algEquiv_constant p ⟨e.toAlgEquiv⟩
end NonIsomorphism
section CharTwoContrast
variable {R : Type*} [CommRing R] [CharP R 2]
/-- In characteristic `2`, `𝒪(α_2) = R[x]/(x^2)` and `𝒪(μ_2) = R[ℤ/2ℤ]` are explicitly isomorphic
as `R`-algebras via `x̄ ↦ t - 1` and `t ↦ 1 + x̄`. -/
noncomputable def alphaTwoAlgEquivMuTwo :
    CoordinateRing (R := R) 2 ≃ₐ[R] MonoidAlgebra R (Multiplicative (ZMod 2)) :=
  let t : MonoidAlgebra R (Multiplicative (ZMod 2)) :=
    MonoidAlgebra.single (RootsOfUnityGroup.generator 2) 1
  have h2R : (1 : R) + 1 = 0 := by rw [one_add_one_eq_two, ← Nat.cast_two, CharP.cast_eq_zero R 2]
  have h11M : (1 : MonoidAlgebra R (Multiplicative (ZMod 2))) + 1 = 0 := by
    rw [← map_one (algebraMap R _), ← map_add, h2R, map_zero]
  have h11C : (1 : CoordinateRing (R := R) 2) + 1 = 0 := by
    rw [← map_one (algebraMap R _), ← map_add, h2R, map_zero]
  have ht2 : (t - 1) ^ 2 = 0 :=
    (show (t - 1) ^ 2 = t ^ 2 + 1 - ((1 : MonoidAlgebra R _) + 1) * t by ring).trans
      (by rw [RootsOfUnityGroup.single_generator_pow_eq_one 2, h11M, zero_mul, sub_zero])
  let f_raw := SymmetricAlgebra.lift (LinearMap.toSpanSingleton R _ (t - 1))
  let θ := Ideal.Quotient.liftₐ (hopfIdeal (R := R) 2).toIdeal f_raw fun z hz ↦ by
    rw [hopfIdeal_toIdeal] at hz; obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    simp [f_raw, ht2]
  have hxbar2 : (1 + gen (R := R) 2) ^ 2 = 1 :=
    (show (1 + gen (R := R) 2) ^ 2 =
        1 + ((1 : CoordinateRing (R := R) 2) + 1) * gen 2 + (gen 2) ^ 2 by ring).trans
      (by rw [h11C, zero_mul, add_zero, gen_pow_eq_zero 2, add_zero])
  let η := ((RootsOfUnityGroup.pointsMulEquiv (R := R) 2).symm
      (rootsOfUnity.mkOfPowEq (1 + gen (R := R) 2) hxbar2)).ofConv
  have hηt : η t = 1 + gen (R := R) 2 := by
    rw [RootsOfUnityGroup.pointsMulEquiv_symm_apply_single_generator, rootsOfUnity.coe_mkOfPowEq]
  have hθx : θ (gen (R := R) 2) = t - 1 := by change f_raw (ι R R 1) = t - 1; simp [f_raw]
  AlgEquiv.ofAlgHom θ η
    (RootsOfUnityGroup.algHom_ext 2 (by change θ (η t) = t; rw [hηt, map_add, map_one, hθx]; abel))
    (Ideal.Quotient.algHom_ext R <| SymmetricAlgebra.algHom_ext <| LinearMap.ext_ring <| by
      change η (θ (gen (R := R) 2)) = gen (R := R) 2; rw [hθx, map_sub, map_one, hηt]; abel)

/-- `alphaTwoAlgEquivMuTwo` sends `gen 2` to `t - 1`. -/
@[simp, grind =] theorem alphaTwoAlgEquivMuTwo_gen :
    alphaTwoAlgEquivMuTwo (R := R) (gen (R := R) 2) =
      MonoidAlgebra.single (RootsOfUnityGroup.generator 2) 1 - 1 := by
  change (SymmetricAlgebra.lift (LinearMap.toSpanSingleton R
      (MonoidAlgebra R (Multiplicative (ZMod 2)))
      (MonoidAlgebra.single (RootsOfUnityGroup.generator 2) 1 - 1))) (ι R R 1) = _; simp

/-- Action of `alphaTwoAlgEquivMuTwo` on the quotient class of `ι R R 1`. -/
theorem alphaTwoAlgEquivMuTwo_mk_ι :
    alphaTwoAlgEquivMuTwo (R := R) (Ideal.Quotient.mk (hopfIdeal (R := R) 2).toIdeal (ι R R 1)) =
      MonoidAlgebra.single (RootsOfUnityGroup.generator 2) 1 - 1 := alphaTwoAlgEquivMuTwo_gen

/-- Inverse action of `alphaTwoAlgEquivMuTwo` on the group-like generator `t`. -/
@[simp, grind =] theorem alphaTwoAlgEquivMuTwo_symm_single_generator :
    (alphaTwoAlgEquivMuTwo (R := R)).symm
        (MonoidAlgebra.single (RootsOfUnityGroup.generator 2) 1) = 1 + gen (R := R) 2 :=
  (alphaTwoAlgEquivMuTwo (R := R)).injective <| by
    rw [AlgEquiv.apply_symm_apply, map_add, map_one, alphaTwoAlgEquivMuTwo_gen]; abel
end CharTwoContrast
end AlphaP
namespace RootsOfUnityGroup
open TauCeti TauCeti.RootsOfUnityGroup
variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
/-- Over any commutative ring `R` of prime characteristic `p`, `𝒪(μ_p) = R[ℤ/pℤ]` and
`𝒪((ℤ/pℤ)_R)` are not isomorphic even as commutative `R`-algebras. -/
theorem not_nonempty_algEquiv_constant : ¬ Nonempty (MonoidAlgebra R (Multiplicative (ZMod p)) ≃ₐ[R]
    ConstantGroup.coordinateRing R (Multiplicative (ZMod p))) :=
  not_algEquiv_constant_of_subsingleton p fun m hm ↦ by
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    have : CharP (R ⧸ m) p := CharP.of_ringHom_of_ne_zero
      ((Ideal.Quotient.mk m).comp (ZMod.castHom dvd_rfl R)) p (Fact.out : p.Prime).ne_zero
    have hpow : ∀ f : MonoidAlgebra R (Multiplicative (ZMod p)) →ₐ[R] (R ⧸ m),
        f (MonoidAlgebra.single (generator p) 1) = 1 := fun f ↦
      sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := p) <| by
        rw [sub_pow_char, ← map_pow, single_generator_pow_eq_one, map_one, one_pow, sub_self]
    exact ⟨fun f₁ f₂ ↦ algHom_ext p ((hpow f₁).trans (hpow f₂).symm)⟩

/-- Over any commutative ring `R` of prime characteristic `p`, `𝒪(μ_p) = R[ℤ/pℤ]` and
`𝒪((ℤ/pℤ)_R)` are not isomorphic as `R`-bialgebras. -/
theorem not_nonempty_bialgEquiv_constant :
    ¬ Nonempty (MonoidAlgebra R (Multiplicative (ZMod p)) ≃ₐc[R]
      ConstantGroup.coordinateRing R (Multiplicative (ZMod p))) :=
  fun ⟨e⟩ ↦ not_nonempty_algEquiv_constant p ⟨e.toAlgEquiv⟩
end RootsOfUnityGroup
end PaperLib
end
