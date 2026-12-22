module

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.Algebra.HopfAlgebra.LocalityAlgebra
public import PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare
public import Mathlib.Algebra.Order.Antidiag.Prod

/-!
# Locality Coalgebras, Locality Bialgebras, and Locality Hopf Algebras

Universe-polymorphic formalization of counital coassociative locality coalgebras, locality
coderivations, graded and connected graded locality coalgebras, locality bialgebras, the locality
convolution product and its monoid/associativity laws, locality Hopf algebras, locality
multi-differential Hopf algebras, Takeuchi's alternating convolution antipode on connected
`ℕ`-graded locality bialgebras, and the univariate polynomial locality Hopf algebra witness under
standard Lean axioms (Clavier, Guo, Paycha, and Zhang, *Eur. J. Math.* **5**, 2019, 356–394).

## Main declarations

* `Locality.LocalityCoalgebra`, `Locality.LocalityCoalgebra.toCoalgebra`,
  `Locality.LocalityCoalgebra.comulToLocalTensor`, `Locality.LocalityCoalgebra.exists_polar_repr`:
  locality coalgebras satisfying `Δ(U^⊤) ⊆ U^⊤ ⊗_⊤ U^⊤` and componentwise local Sweedler
  expansions.
* `Locality.IsLocalityCoderivation`, `Locality.LocalityMultiDiffCoalgebra`,
  `Locality.LocalityGradedCoalgebra`, `Locality.IsConnectedLocalityGradedCoalgebra`:
  polar-preserving coderivations, commuting coderivation families, and polar-compatible
  `ℕ`-gradings.
* `Locality.unitLinearMap`, `Locality.LocalityBialgebra`, `Locality.fullLocalityBialgebra`,
  `Locality.LocalityGradedBialgebra`, `Locality.IsConnectedLocalityGradedBialgebra`:
  locality bialgebras and automatic degree-`0` scalar generation in connected graded locality
  bialgebras over commutative rings.
* `Locality.localConv`, `Locality.PreservesPolar.localConv`, `Locality.localConv_unitCounit_left`,
  `Locality.localConv_unitCounit_right`, `Locality.localConv_assoc`: locality convolution product
  and its unitality, bilinearity, and associativity on polar-preserving endomorphisms.
* `Locality.LocalityHopfAlgebra`, `Locality.localityAntipode_unique`,
  `Locality.LocalityMultiDiffHopfAlgebra`: locality Hopf algebras, uniqueness of polar-preserving
  antipodes, and multi-differential locality Hopf algebras.
* `Locality.augEnd`, `Locality.augEndConvPow`, `Locality.augEndConvPow_eq_zero_of_lt`,
  `Locality.takeuchiLocalityAntipode`, `Locality.localityHopfAlgebraOfConnectedGraded`:
  augmentation endomorphism convolution powers, degree-drop vanishing, and Takeuchi's locality
  antipode on connected `ℕ`-graded locality bialgebras.
* `Locality.polynomialLocalityGradedBialgebra`, `Locality.polynomialRatLocalityGradedBialgebra`,
  `Locality.polynomialRat_connectedGraded_localityHopf_witness`: concrete polynomial connected
  graded locality Hopf algebra witness.

## References

* Li Guo, Wenchuan Hu, Hongyu Xiang, Bin Zhang, *Hopf algebras for the shuffle algebra and
  fractions from multiple zeta values*, arXiv:2401.01372 (2024) (source licensed under CC0 1.0).
-/

public section

namespace Locality

open scoped TensorProduct

private lemma coe_list_sum {M S : Type*} [AddCommMonoid M] [SetLike S M] [AddSubmonoidClass S M]
    {P : S} (L : List P) : ((L.sum : P) : M) = (L.map Subtype.val).sum := by
  induction L with | nil => rfl | cons x xs ih => simp [ih]

/-! ### 1. Locality coalgebras, coderivations, and graded locality coalgebras -/

/-- Counital coassociative locality coalgebra over a commutative semiring `R`. -/
class LocalityCoalgebra (R : Type*) (C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C]
    extends LocalityModule R C where
  /-- Comultiplication map `Δ : C →ₗ[R] C ⊗[R] C`. -/
  comul : C →ₗ[R] C ⊗[R] C
  /-- Counit map `ε : C →ₗ[R] R`. -/
  counit : C →ₗ[R] R
  /-- Polar compatibility `Δ(U^⊤) ⊆ U^⊤ ⊗_⊤ U^⊤`. -/
  comul_mem_polarLocalTensor : ∀ (U : Set C) {c : C}, c ∈ polar U → comul c ∈ polarLocalTensor R U
  /-- Coassociativity `(id ⊗ Δ) ∘ Δ = (Δ ⊗ id) ∘ Δ`. -/
  coassoc : ↑(TensorProduct.assoc R C C C) ∘ₗ LinearMap.rTensor C comul ∘ₗ comul =
    LinearMap.lTensor C comul ∘ₗ comul
  /-- Right counit axiom `(ε ⊗ id) ∘ Δ = 1 ⊗ id`. -/
  rTensor_counit_comp_comul :
    LinearMap.rTensor C counit ∘ₗ comul = (TensorProduct.mk R R C) 1
  /-- Left counit axiom `(id ⊗ ε) ∘ Δ = id ⊗ 1`. -/
  lTensor_counit_comp_comul :
    LinearMap.lTensor C counit ∘ₗ comul = (TensorProduct.mk R C R).flip 1

section LocalityCoalgebraAPI
variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [LocalityCoalgebra R C]

/-- Underlying Mathlib `Coalgebra R C` obtained by forgetting locality. -/
@[instance_reducible]
def LocalityCoalgebra.toCoalgebra : Coalgebra R C where
  comul := LocalityCoalgebra.comul
  counit := LocalityCoalgebra.counit
  coassoc := LocalityCoalgebra.coassoc
  rTensor_counit_comp_comul := LocalityCoalgebra.rTensor_counit_comp_comul
  lTensor_counit_comp_comul := LocalityCoalgebra.lTensor_counit_comp_comul

/-- Every comultiplication image `comul c` lies in `localTensor R C`. -/
theorem LocalityCoalgebra.comul_mem_localTensor (c : C) :
    LocalityCoalgebra.comul (R := R) c ∈ localTensor R C := by
  rw [← polarLocalTensor_empty]
  exact LocalityCoalgebra.comul_mem_polarLocalTensor (∅ : Set C) (fun _ h ↦ h.elim)

/-- Comultiplication codestricted to `localTensor R C`. -/
def LocalityCoalgebra.comulToLocalTensor : C →ₗ[R] localTensor R C :=
  LinearMap.codRestrict (localTensor R C) LocalityCoalgebra.comul
    LocalityCoalgebra.comul_mem_localTensor

/-- Coercion of `LocalityCoalgebra.comulToLocalTensor c` to `C ⊗[R] C`. -/
@[simp, grind =]
theorem LocalityCoalgebra.coe_comulToLocalTensor (c : C) :
    (LocalityCoalgebra.comulToLocalTensor (R := R) c : C ⊗[R] C) =
      LocalityCoalgebra.comul (R := R) c := by rfl

/-- Pointwise `(ε ⊗ id) (Δ c) = 1 ⊗ c`. -/
theorem LocalityCoalgebra.rTensor_counit_comul (c : C) :
    LinearMap.rTensor C (LocalityCoalgebra.counit (R := R))
      (LocalityCoalgebra.comul (R := R) c) = 1 ⊗ₜ[R] c :=
  LinearMap.congr_fun LocalityCoalgebra.rTensor_counit_comp_comul c

/-- Pointwise `(id ⊗ ε) (Δ c) = c ⊗ 1`. -/
theorem LocalityCoalgebra.lTensor_counit_comul (c : C) :
    LinearMap.lTensor C (LocalityCoalgebra.counit (R := R))
      (LocalityCoalgebra.comul (R := R) c) = c ⊗ₜ[R] 1 :=
  LinearMap.congr_fun LocalityCoalgebra.lTensor_counit_comp_comul c

/-- Componentwise local expansions of `comul a` and `comul b` whenever `IsLocal a b`. -/
theorem LocalityCoalgebra.exists_polar_repr {a b : C} (hab : IsLocal a b) :
    ∃ s t : List (C × C),
      LocalityCoalgebra.comul (R := R) a = (s.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum ∧
      LocalityCoalgebra.comul (R := R) b = (t.map fun q ↦ q.1 ⊗ₜ[R] q.2).sum ∧
      ∀ p ∈ s, ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2 := by
  obtain ⟨s, hs, hcs⟩ := exists_list_of_mem_polarLocalTensor
    (LocalityCoalgebra.comul_mem_polarLocalTensor (R := R) ({b} : Set C)
      (mem_polar_singleton_iff.mpr hab))
  obtain ⟨t, ht, hct⟩ := exists_list_of_mem_polarLocalTensor
    (LocalityCoalgebra.comul_mem_polarLocalTensor (R := R) (polar ({b} : Set C))
      (subset_polar_polar ({b} : Set C) rfl))
  refine ⟨s, t, hcs, hct, fun p hp q hq ↦ ?_⟩
  rcases hs p hp with ⟨hp1, hp2, _⟩; rcases ht q hq with ⟨hq1, hq2, _⟩
  exact ⟨isLocal_symm (hq1 p.1 hp1), isLocal_symm (hq2 p.2 hp2)⟩

/-- A locality coderivation on `C` is a polar-preserving linear map `d` with
`Δ ∘ d = (d ⊗ id + id ⊗ d) ∘ Δ`. -/
@[expose]
def IsLocalityCoderivation (d : C →ₗ[R] C) : Prop :=
  PreservesPolar d ∧
    LocalityCoalgebra.comul (R := R) ∘ₗ d = (d.lTensor C + d.rTensor C) ∘ₗ LocalityCoalgebra.comul

/-- Equivalence characterizing `IsLocalityCoderivation d`. -/
@[grind =]
theorem isLocalityCoderivation_iff (d : C →ₗ[R] C) :
    IsLocalityCoderivation (R := R) d ↔
      PreservesPolar d ∧
        LocalityCoalgebra.comul (R := R) ∘ₗ d =
          (d.lTensor C + d.rTensor C) ∘ₗ LocalityCoalgebra.comul := Iff.rfl

/-- For `c ∈ polar {a}` and locality coderivation `d`, `Δ (d c) ∈ polarLocalTensor R {a}`. -/
theorem IsLocalityCoderivation.comul_mem_polarLocalTensor {d : C →ₗ[R] C}
    (hd : IsLocalityCoderivation (R := R) d) {a c : C} (hc : c ∈ polar ({a} : Set C)) :
    LocalityCoalgebra.comul (R := R) (d c) ∈ polarLocalTensor R ({a} : Set C) :=
  LocalityCoalgebra.comul_mem_polarLocalTensor ({a} : Set C) (fun u hu ↦ hd.left (hc u hu))

end LocalityCoalgebraAPI

/-- Locality coalgebra with a commuting family of locality coderivations. -/
class LocalityMultiDiffCoalgebra (R : Type*) (C : Type*) (ι : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [LocalityCoalgebra R C]
    extends LocalityMultiDiffModule R C ι where
  /-- Each operator is a locality coderivation. -/
  deriv_isLocalityCoderivation : ∀ i : ι, IsLocalityCoderivation (R := R) (deriv i)

/-- Locality coalgebra graded by `𝒞 : ℕ → Submodule R C` respecting the polar filtration. -/
class LocalityGradedCoalgebra (R : Type*) (C : Type*) [CommSemiring R] [AddCommMonoid C]
    [Module R C] [LocalityCoalgebra R C] (𝒞 : ℕ → Submodule R C) : Prop
    extends LocalityGradedModule R C 𝒞 where
  /-- Graded polar compatibility of comultiplication. -/
  comul_mem_graded_polarLocalTensor : ∀ (U : Set C) (n : ℕ) {c : C},
    c ∈ 𝒞 n → c ∈ polar U →
      LocalityCoalgebra.comul (R := R) c ∈ ∑ pq ∈ Finset.antidiagonal n,
        submoduleLocalTensor R (𝒞 pq.1 ⊓ polarSubmodule R U) (𝒞 pq.2 ⊓ polarSubmodule R U)

/-- Connectedness of a graded locality coalgebra: `ker ε = ⨁_{n ≥ 1} C_n`. -/
class IsConnectedLocalityGradedCoalgebra (R : Type*) (C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [LocalityCoalgebra R C] (𝒞 : ℕ → Submodule R C)
    [LocalityGradedCoalgebra R C 𝒞] : Prop where
  /-- Kernel of the counit equals the sum of positive-degree components. -/
  ker_counit_eq_pos :
    LinearMap.ker (LocalityCoalgebra.counit (R := R) (C := C)) = ⨆ n : ℕ, 𝒞 (n + 1)

/-! ### 2. Locality bialgebras and graded locality bialgebras -/

/-- Unit linear map `u : R →ₗ[R] B` sending `r ↦ r • 1`. -/
def unitLinearMap (R : Type*) (B : Type*) [CommSemiring R] [AddCommMonoid B] [Module R B]
    [One B] : R →ₗ[R] B := (LinearMap.ringLmapEquivSelf R R B).symm 1

/-- Evaluation of `unitLinearMap R B` at `r : R`. -/
@[simp, grind =]
theorem unitLinearMap_apply (R : Type*) (B : Type*) [CommSemiring R] [AddCommMonoid B]
    [Module R B] [One B] (r : R) : unitLinearMap R B r = r • (1 : B) := by rfl

/-- Locality bialgebra over a commutative semiring `R`. -/
class LocalityBialgebra (R : Type*) (B : Type*) [CommSemiring R] [AddCommMonoid B] [Module R B]
    extends LocalityAlgebra R B where
  /-- Comultiplication map `Δ : B →ₗ[R] B ⊗[R] B`. -/
  comul : B →ₗ[R] B ⊗[R] B
  /-- Counit map `ε : B →ₗ[R] R`. -/
  counit : B →ₗ[R] R
  /-- Polar compatibility `Δ(U^⊤) ⊆ U^⊤ ⊗_⊤ U^⊤`. -/
  comul_mem_polarLocalTensor : ∀ (U : Set B) {c : B}, c ∈ polar U → comul c ∈ polarLocalTensor R U
  /-- Coassociativity `(id ⊗ Δ) ∘ Δ = (Δ ⊗ id) ∘ Δ`. -/
  coassoc : ↑(TensorProduct.assoc R B B B) ∘ₗ LinearMap.rTensor B comul ∘ₗ comul =
    LinearMap.lTensor B comul ∘ₗ comul
  /-- Right counit axiom `(ε ⊗ id) ∘ Δ = 1 ⊗ id`. -/
  rTensor_counit_comp_comul :
    LinearMap.rTensor B counit ∘ₗ comul = (TensorProduct.mk R R B) 1
  /-- Left counit axiom `(id ⊗ ε) ∘ Δ = id ⊗ 1`. -/
  lTensor_counit_comp_comul :
    LinearMap.lTensor B counit ∘ₗ comul = (TensorProduct.mk R B R).flip 1
  /-- Counit preserves `1`. -/
  counit_one : counit 1 = 1
  /-- Counit preserves local products. -/
  counit_lmul : ∀ {a b : B} (hab : IsLocal a b), counit (lmul a b hab) = counit a * counit b
  /-- Comultiplication preserves `1`. -/
  comul_one : comul 1 = 1 ⊗ₜ[R] 1
  /-- Comultiplication preserves local products on componentwise local expansions. -/
  comul_lmul : ∀ {a b : B} (hab : IsLocal a b) (s t : List (B × B)),
    comul a = (s.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum →
    comul b = (t.map fun q ↦ q.1 ⊗ₜ[R] q.2).sum →
    (hloc : ∀ p ∈ s, ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) →
    comul (lmul a b hab) = listTensorLmul s t hloc

/-- Underlying `LocalityCoalgebra R B` of a `LocalityBialgebra R B`. -/
instance LocalityBialgebra.instLocalityCoalgebra {R B : Type*} {instR : CommSemiring R}
    {instA : AddCommMonoid B} {instM : Module R B} [self : LocalityBialgebra R B] :
    LocalityCoalgebra R B where
  toLocalityModule := self.toLocalityModule
  comul := self.comul
  counit := self.counit
  comul_mem_polarLocalTensor := self.comul_mem_polarLocalTensor
  coassoc := self.coassoc
  rTensor_counit_comp_comul := self.rTensor_counit_comp_comul
  lTensor_counit_comp_comul := self.lTensor_counit_comp_comul

/-- In a `LocalityBialgebra`, `LocalityCoalgebra.counit 1 = 1`. -/
@[simp]
theorem LocalityBialgebra.counit_one_eq {R B : Type*} [CommSemiring R] [AddCommMonoid B]
    [Module R B] [LocalityBialgebra R B] :
    LocalityCoalgebra.counit (R := R) (1 : B) = 1 :=
  LocalityBialgebra.counit_one

/-- In a `LocalityBialgebra`, `LocalityCoalgebra.comul 1 = 1 ⊗ₜ 1`. -/
@[simp]
theorem LocalityBialgebra.comul_one_eq {R B : Type*} [CommSemiring R] [AddCommMonoid B]
    [Module R B] [LocalityBialgebra R B] :
    LocalityCoalgebra.comul (R := R) (1 : B) = 1 ⊗ₜ[R] 1 :=
  LocalityBialgebra.comul_one

/-- Turn any ordinary `R`-bialgebra `B` into a `LocalityBialgebra R B` with full locality. -/
@[expose, instance_reducible]
def fullLocalityBialgebra (R : Type*) (B : Type*) [CommSemiring R] [Semiring B]
    [Bialgebra R B] : LocalityBialgebra R B :=
  { toLocalityAlgebra := fullLocalityAlgebra R B
    comul := Coalgebra.comul, counit := Coalgebra.counit
    comul_mem_polarLocalTensor := fun U {c} _ ↦ by
      let _ : LocalityModule R B := fullLocalityModule R B
      exact TensorProduct.inductionOn (motive := fun t ↦ t ∈ polarLocalTensor R U)
        (Coalgebra.comul (R := R) c)
        (fun _ _ ↦ tmul_mem_polarLocalTensor (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) trivial)
        (fun _ _ ihx ihy ↦ Submodule.add_mem _ ihx ihy)
    coassoc := Coalgebra.coassoc
    rTensor_counit_comp_comul := Coalgebra.rTensor_counit_comp_comul
    lTensor_counit_comp_comul := Coalgebra.lTensor_counit_comp_comul
    counit_one := Bialgebra.counit_one
    counit_lmul := fun {a b} _ ↦ Bialgebra.counit_mul a b
    comul_one := (Bialgebra.comul_one (R := R) (A := B)).trans Algebra.TensorProduct.one_def
    comul_lmul := fun {a b} _ s t hs ht _ ↦ by
      change Coalgebra.comul (R := R) (a * b) = _
      rw [Bialgebra.comul_mul, hs, ht]
      exact (fullLocalityAlgebra_listTensorLmul s t).symm }

/-- Locality graded bialgebra graded by `ℬ : ℕ → Submodule R B`. -/
class LocalityGradedBialgebra (R : Type*) (B : Type*) [CommSemiring R] [AddCommMonoid B]
    [Module R B] [LocalityBialgebra R B] (ℬ : ℕ → Submodule R B) : Prop
    extends LocalityGradedAlgebra R B ℬ, LocalityGradedCoalgebra R B ℬ

/-- Connected graded locality bialgebra. -/
class IsConnectedLocalityGradedBialgebra (R : Type*) (B : Type*) [CommSemiring R]
    [AddCommMonoid B] [Module R B] [LocalityBialgebra R B] (ℬ : ℕ → Submodule R B)
    [LocalityGradedBialgebra R B ℬ] : Prop
    extends IsConnectedLocalityGradedCoalgebra R B ℬ where
  /-- Degree-`0` elements are scalar multiples of `1`. -/
  grade_zero_le_range : ℬ 0 ≤ LinearMap.range (unitLinearMap R B)

/-- Over a commutative ring `R`, connectedness as a graded locality coalgebra implies
`ℬ 0 ≤ range (unitLinearMap R B)`. -/
theorem IsConnectedLocalityGradedCoalgebra.isConnectedLocalityGradedBialgebra
    {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B] [LocalityBialgebra R B]
    {ℬ : ℕ → Submodule R B} [LocalityGradedBialgebra R B ℬ]
    [IsConnectedLocalityGradedCoalgebra R B ℬ] :
    IsConnectedLocalityGradedBialgebra R B ℬ where
  grade_zero_le_range := by
    intro x hx
    have hker : x - LocalityCoalgebra.counit (R := R) x • (1 : B) ∈
        LinearMap.ker (LocalityCoalgebra.counit (R := R) (C := B)) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, LocalityBialgebra.counit_one_eq, smul_eq_mul,
        mul_one, sub_self]
    rw [IsConnectedLocalityGradedCoalgebra.ker_counit_eq_pos (R := R) (𝒞 := ℬ)] at hker
    have hx0 : x - LocalityCoalgebra.counit (R := R) x • (1 : B) ∈ ℬ 0 :=
      Submodule.sub_mem _ hx
        (Submodule.smul_mem _ _ (LocalityGradedAlgebra.one_mem_zero (R := R) (𝒜 := ℬ)))
    have hdisj : Disjoint (ℬ 0) (⨆ n : ℕ, ℬ (n + 1)) := by
      have hinde :=
        (LocalityGradedModule.decompose' (R := R) (𝒱 := ℬ)).submodule_iSupIndep 0
      refine disjoint_iff_inf_le.mpr fun y ⟨hy0, hypos⟩ ↦ ?_
      have hle : (⨆ n : ℕ, ℬ (n + 1)) ≤ ⨆ (i : ℕ) (_ : i ≠ 0), ℬ i := iSup_le fun n ↦
        le_iSup_of_le (n + 1) (le_iSup (fun _ : n + 1 ≠ 0 ↦ ℬ (n + 1)) (Nat.succ_ne_zero n))
      exact disjoint_iff_inf_le.mp hinde ⟨hy0, hle hypos⟩
    have hzero : x - LocalityCoalgebra.counit (R := R) x • (1 : B) = 0 :=
      disjoint_iff_inf_le.mp hdisj ⟨hx0, hker⟩
    exact ⟨LocalityCoalgebra.counit (R := R) x, (sub_eq_zero.mp hzero).symm⟩

/-! ### 3. Locality convolution product -/

section Convolution
variable {R B : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B] [LocalityBialgebra R B]

/-- Locality convolution product `f ⋆ g = lmulTensor ∘ (f ⊗ g) ∘ comul`. -/
def localConv (f g : B →ₗ[R] B) (hfg : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f a) (g b)) :
    B →ₗ[R] B :=
  lmulTensor ∘ₗ localTensorMap hfg ∘ₗ LocalityCoalgebra.comulToLocalTensor

/-- Proof irrelevance for the locality witness of `localConv`. -/
theorem localConv_congr_proof (f g : B →ₗ[R] B)
    (h₁ h₂ : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f a) (g b)) :
    localConv f g h₁ = localConv f g h₂ := by rfl

/-- Evaluation of `localConv f g` when `comul b` is written as a sum of local pure tensors. -/
theorem localConv_apply_of_eq_sum {f g : B →ₗ[R] B}
    (hfg : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f a) (g b)) (b : B) (s : List (B × B))
    (hs : LocalityCoalgebra.comul (R := R) b = (s.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum)
    (hloc : ∀ p ∈ s, IsLocal p.1 p.2) :
    localConv f g hfg b =
      (s.attach.map fun p ↦ lmul (f p.val.1) (g p.val.2) (hfg (hloc p.val p.property))).sum := by
  have h1 : LocalityCoalgebra.comulToLocalTensor (R := R) b =
      (s.attach.map fun p ↦
        (⟨p.val.1 ⊗ₜ[R] p.val.2, tmul_mem_localTensor
            (hloc p.val p.property)⟩ : localTensor R B)).sum := by
    apply Subtype.ext
    rw [LocalityCoalgebra.coe_comulToLocalTensor, hs, coe_list_sum, List.map_map]
    exact (congrArg List.sum (List.attach_map_val (f := fun p : B × B ↦ p.1 ⊗ₜ[R] p.2))).symm
  change lmulTensor (localTensorMap hfg (LocalityCoalgebra.comulToLocalTensor (R := R) b)) = _
  rw [h1, map_list_sum, map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  simp only [Function.comp_def]
  have h2 : localTensorMap hfg
      (⟨p.val.1 ⊗ₜ[R] p.val.2, tmul_mem_localTensor (hloc p.val p.property)⟩ : localTensor R B) =
      ⟨f p.val.1 ⊗ₜ[R] g p.val.2, tmul_mem_localTensor (hfg (hloc p.val p.property))⟩ := by
          ext; simp
  rw [h2, lmulTensor_tmul]

private lemma exists_comul_list (b : B) :
    ∃ s : List (B × B), (∀ p ∈ s, IsLocal p.1 p.2) ∧
      LocalityCoalgebra.comul (R := R) b = (s.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum := by
  have hmem : LocalityCoalgebra.comul (R := R) b ∈ polarLocalTensor R (∅ : Set B) := by
    rw [polarLocalTensor_empty]; exact LocalityCoalgebra.comul_mem_localTensor (R := R) b
  obtain ⟨s, hs, hcs⟩ := exists_list_of_mem_polarLocalTensor hmem
  exact ⟨s, fun p hp ↦ (hs p hp).2.2, hcs⟩

/-- Locality convolution of two polar-preserving endomorphisms preserves polars. -/
theorem PreservesPolar.localConv {f g : B →ₗ[R] B} (hf : PreservesPolar f)
    (hg : PreservesPolar g) :
    PreservesPolar (localConv f g fun _ _ hab ↦ hf.isLocal_apply hg hab) := by
  intro a b hab
  obtain ⟨s, hs, hcs⟩ := exists_list_of_mem_polarLocalTensor
    (LocalityCoalgebra.comul_mem_polarLocalTensor (R := R) ({b} : Set B)
      (mem_polar_singleton_iff.mpr hab))
  rw [localConv_apply_of_eq_sum _ a s hcs (fun p hp ↦ (hs p hp).2.2)]
  clear hcs
  induction s with
  | nil => simp
  | cons p ps ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    have hp := hs p List.mem_cons_self
    exact LocalitySet.IsLocal.add_left
      (lmul_isLocal_left (hf.isLocal_apply hg hp.2.2)
        (hf (mem_polar_singleton_iff.mp hp.1)) (hg (mem_polar_singleton_iff.mp hp.2.1)))
      (ih (fun q hq ↦ hs q (List.mem_cons_of_mem _ hq)))

/-- `unitLinearMap R B ∘ₗ counit` preserves polars. -/
theorem preservesPolar_unitCounit :
    PreservesPolar (unitLinearMap R B ∘ₗ LocalityCoalgebra.counit (R := R) (C := B)) :=
  fun _ b _ ↦ LocalitySet.IsLocal.smul_left _ (one_isLocal b)

private lemma lmul_congr_left {a₁ a₂ b : B} (h : a₁ = a₂) (h₁ : IsLocal a₁ b)
    (h₂ : IsLocal a₂ b) : lmul a₁ b h₁ = lmul a₂ b h₂ := by
  subst h; rfl

private lemma lmul_congr_right {a b₁ b₂ : B} (h : b₁ = b₂) (h₁ : IsLocal a b₁)
    (h₂ : IsLocal a b₂) : lmul a b₁ h₁ = lmul a b₂ h₂ := by
  subst h; rfl

private lemma localConv_congr_left {f₁ f₂ g : B →ₗ[R] B} (hf : f₁ = f₂)
    (h₁ : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f₁ a) (g b))
    (h₂ : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f₂ a) (g b)) :
    localConv f₁ g h₁ = localConv f₂ g h₂ := by
  subst hf; rfl

/-- `unitLinearMap R B ∘ₗ counit` is a left unit for `localConv`. -/
theorem localConv_unitCounit_left {f : B →ₗ[R] B} (hf : PreservesPolar f) :
    localConv (unitLinearMap R B ∘ₗ LocalityCoalgebra.counit) f
      (fun _ _ hab ↦ preservesPolar_unitCounit.isLocal_apply hf hab) = f := by
  ext b; obtain ⟨s, hs, hcs⟩ := exists_comul_list (R := R) b
  rw [localConv_apply_of_eq_sum _ b s hcs hs]
  have hcou : (TensorProduct.lid R B) (LinearMap.rTensor B (LocalityCoalgebra.counit (R := R))
      (LocalityCoalgebra.comul (R := R) b)) = b := by
    rw [LocalityCoalgebra.rTensor_counit_comul]; simp
  have hsum : (s.attach.map fun p ↦
      lmul ((unitLinearMap R B ∘ₗ LocalityCoalgebra.counit) p.val.1) (f p.val.2)
        (preservesPolar_unitCounit.isLocal_apply hf (hs p.val p.property))).sum =
      f ((TensorProduct.lid R B) (LinearMap.rTensor B (LocalityCoalgebra.counit (R := R))
        (LocalityCoalgebra.comul (R := R) b))) := by
    rw [hcs, map_list_sum, map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
    conv_rhs => rw [← List.attach_map_val]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    simp only [Function.comp_def, LinearMap.comp_apply, unitLinearMap_apply,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
    rw [lmul_smul_left (R := R) _ (one_isLocal _), lmul_one_left]
  rw [hsum, hcou]

/-- `unitLinearMap R B ∘ₗ counit` is a right unit for `localConv`. -/
theorem localConv_unitCounit_right {f : B →ₗ[R] B} (hf : PreservesPolar f) :
    localConv f (unitLinearMap R B ∘ₗ LocalityCoalgebra.counit)
      (fun _ _ hab ↦ hf.isLocal_apply preservesPolar_unitCounit hab) = f := by
  ext b; obtain ⟨s, hs, hcs⟩ := exists_comul_list (R := R) b
  rw [localConv_apply_of_eq_sum _ b s hcs hs]
  have hcou : (TensorProduct.rid R B) (LinearMap.lTensor B (LocalityCoalgebra.counit (R := R))
      (LocalityCoalgebra.comul (R := R) b)) = b := by
    rw [LocalityCoalgebra.lTensor_counit_comul]; simp
  have hsum : (s.attach.map fun p ↦
      lmul (f p.val.1) ((unitLinearMap R B ∘ₗ LocalityCoalgebra.counit) p.val.2)
        (hf.isLocal_apply preservesPolar_unitCounit (hs p.val p.property))).sum =
      f ((TensorProduct.rid R B) (LinearMap.lTensor B (LocalityCoalgebra.counit (R := R))
        (LocalityCoalgebra.comul (R := R) b))) := by
    rw [hcs, map_list_sum, map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
    conv_rhs => rw [← List.attach_map_val]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    simp only [Function.comp_def, LinearMap.comp_apply, unitLinearMap_apply,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
    rw [lmul_smul_right (R := R) _ (isLocal_symm (one_isLocal _)), lmul_one_right]
  rw [hsum, hcou]

/-- Left zero annihilation for `localConv`. -/
theorem localConv_zero_left (g : B →ₗ[R] B) :
    localConv (0 : B →ₗ[R] B) g (fun _ _ _ ↦ by simp) = 0 := by
  ext b; obtain ⟨s, hs, hcs⟩ := exists_comul_list (R := R) b
  rw [localConv_apply_of_eq_sum _ b s hcs hs]; simp

/-- Right zero annihilation for `localConv`. -/
theorem localConv_zero_right (f : B →ₗ[R] B) :
    localConv f (0 : B →ₗ[R] B) (fun _ _ _ ↦ by simp) = 0 := by
  ext b; obtain ⟨s, hs, hcs⟩ := exists_comul_list (R := R) b
  rw [localConv_apply_of_eq_sum _ b s hcs hs]; simp

/-- Left distributivity for `localConv`. -/
theorem localConv_add_left {f₁ f₂ g : B →ₗ[R] B}
    (h1 : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f₁ a) (g b))
    (h2 : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f₂ a) (g b)) :
    localConv (f₁ + f₂) g (fun _ _ hab ↦ LocalitySet.IsLocal.add_left (h1 hab) (h2 hab)) =
      localConv f₁ g h1 + localConv f₂ g h2 := by
  ext b; obtain ⟨s, hs, hcs⟩ := exists_comul_list (R := R) b
  rw [localConv_apply_of_eq_sum _ b s hcs hs, LinearMap.add_apply,
    localConv_apply_of_eq_sum _ b s hcs hs, localConv_apply_of_eq_sum _ b s hcs hs]
  clear hcs
  induction s with
  | nil => simp
  | cons p ps ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [show lmul ((f₁ + f₂) p.1) (g p.2) _ =
        lmul (f₁ p.1) (g p.2) (h1 (hs p List.mem_cons_self)) +
          lmul (f₂ p.1) (g p.2) (h2 (hs p List.mem_cons_self)) from
      lmul_add_left (R := R) _ _]
    rw [ih (fun q hq ↦ hs q (List.mem_cons_of_mem _ hq))]; abel

/-- Right distributivity for `localConv`. -/
theorem localConv_add_right {f g₁ g₂ : B →ₗ[R] B}
    (h1 : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f a) (g₁ b))
    (h2 : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f a) (g₂ b)) :
    localConv f (g₁ + g₂) (fun _ _ hab ↦ LocalitySet.IsLocal.add_right (h1 hab) (h2 hab)) =
      localConv f g₁ h1 + localConv f g₂ h2 := by
  ext b; obtain ⟨s, hs, hcs⟩ := exists_comul_list (R := R) b
  rw [localConv_apply_of_eq_sum _ b s hcs hs, LinearMap.add_apply,
    localConv_apply_of_eq_sum _ b s hcs hs, localConv_apply_of_eq_sum _ b s hcs hs]
  clear hcs
  induction s with
  | nil => simp
  | cons p ps ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [show lmul (f p.1) ((g₁ + g₂) p.2) _ =
        lmul (f p.1) (g₁ p.2) (h1 (hs p List.mem_cons_self)) +
          lmul (f p.1) (g₂ p.2) (h2 (hs p List.mem_cons_self)) from
      lmul_add_right (R := R) _ _]
    rw [ih (fun q hq ↦ hs q (List.mem_cons_of_mem _ hq))]; abel

/-- Left scalar compatibility for `localConv`. -/
theorem localConv_smul_left (r : R) {f g : B →ₗ[R] B}
    (hfg : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f a) (g b)) :
    localConv (r • f) g (fun _ _ hab ↦ LocalitySet.IsLocal.smul_left r (hfg hab)) =
      r • localConv f g hfg := by
  ext b; obtain ⟨s, hs, hcs⟩ := exists_comul_list (R := R) b
  rw [localConv_apply_of_eq_sum _ b s hcs hs, LinearMap.smul_apply,
    localConv_apply_of_eq_sum _ b s hcs hs]
  clear hcs
  induction s with
  | nil => simp
  | cons p ps ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      smul_add]
    rw [show lmul ((r • f) p.1) (g p.2) _ =
        r • lmul (f p.1) (g p.2) (hfg (hs p List.mem_cons_self)) from
      lmul_smul_left r _, ih (fun q hq ↦ hs q (List.mem_cons_of_mem _ hq))]

/-- Associativity of `localConv` for polar-preserving endomorphisms. -/
theorem localConv_assoc {f g h : B →ₗ[R] B} (hf : PreservesPolar f) (hg : PreservesPolar g)
    (hh : PreservesPolar h) :
    localConv (localConv f g fun _ _ hab ↦ hf.isLocal_apply hg hab) h
        (fun _ _ hab ↦ (hf.localConv hg).isLocal_apply hh hab) =
      localConv f (localConv g h fun _ _ hab ↦ hg.isLocal_apply hh hab)
        (fun _ _ hab ↦ hf.isLocal_apply (hg.localConv hh) hab) := by
  ext b
  let μ₃ : localTripleTensor R B →ₗ[R] B :=
    lmulTripleTensor ∘ₗ localTripleTensorMap
      (fun _ _ hab ↦ hf.isLocal_apply hg hab) (fun _ _ hac ↦ hf.isLocal_apply hh hac)
      (fun _ _ hbc ↦ hg.isLocal_apply hh hbc)
  have hcoassoc := LinearMap.congr_fun (LocalityCoalgebra.coassoc (R := R) (C := B)) b
  obtain ⟨s, hs, hcs⟩ := exists_comul_list (R := R) b
  have hL_term (p : B × B) (hp : p ∈ s) :
      ∃ tL : localTripleTensor R B,
        (tL : B ⊗[R] (B ⊗[R] B)) =
          (TensorProduct.assoc R B B B) (LocalityCoalgebra.comul (R := R) p.1 ⊗ₜ[R] p.2) ∧
        μ₃ tL = lmul (localConv f g (fun _ _ hab ↦ hf.isLocal_apply hg hab) p.1) (h p.2)
          ((hf.localConv hg).isLocal_apply hh (hs p hp)) := by
    obtain ⟨sp, hsp, hcsp⟩ := exists_list_of_mem_polarLocalTensor
      (LocalityCoalgebra.comul_mem_polarLocalTensor (R := R) ({p.2} : Set B)
        (mem_polar_singleton_iff.mpr (hs p hp)))
    have hlist_loc : ∀ (L : List (B × B))
        (hL : ∀ q ∈ L, q.1 ∈ polar ({p.2} : Set B) ∧ q.2 ∈ polar ({p.2} : Set B) ∧
          IsLocal q.1 q.2),
        IsLocal (L.attach.map fun q ↦
          lmul (f q.val.1) (g q.val.2) (hf.isLocal_apply hg (hL q.val q.property).2.2)).sum
              (h p.2) := by
      intro L hL
      induction L with
      | nil => simp
      | cons q qs ihL =>
        simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        have hq := hL q List.mem_cons_self
        exact LocalitySet.IsLocal.add_left
          (lmul_isLocal_left (hf.isLocal_apply hg hq.2.2)
            (hf.isLocal_apply hh (mem_polar_singleton_iff.mp hq.1))
            (hg.isLocal_apply hh (mem_polar_singleton_iff.mp hq.2.1)))
          (ihL fun r hr ↦ hL r (List.mem_cons_of_mem _ hr))
    refine ⟨(sp.attach.map fun q ↦ (⟨q.val.1 ⊗ₜ[R] (q.val.2 ⊗ₜ[R] p.2),
      tmul_mem_localTripleTensor (hsp q.val q.property).2.2
        (mem_polar_singleton_iff.mp (hsp q.val q.property).1)
        (mem_polar_singleton_iff.mp
            (hsp q.val q.property).2.1)⟩ : localTripleTensor R B)).sum, ?_, ?_⟩
    · rw [coe_list_sum, List.map_map, hcsp]
      change _ = (TensorProduct.assoc R B B B)
        ((TensorProduct.mk R (B ⊗[R] B) B).flip p.2 (sp.map fun q ↦ q.1 ⊗ₜ[R] q.2).sum)
      rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
      exact (congrArg List.sum (List.attach_map_val
        (f := fun q : B × B ↦ q.1 ⊗ₜ[R] (q.2 ⊗ₜ[R] p.2)))).trans rfl
    · rw [map_list_sum, List.map_map]
      refine Eq.trans ?_ (lmul_congr_left
        (localConv_apply_of_eq_sum _ p.1 sp hcsp (fun q hq ↦ (hsp q hq).2.2)).symm
        (hlist_loc sp hsp) _)
      clear hcsp
      induction sp with
      | nil => simp
      | cons q qs ih =>
        simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        have hq := hsp q List.mem_cons_self
        have hqs : ∀ r ∈ qs, r.1 ∈ polar ({p.2} : Set B) ∧ r.2 ∈ polar ({p.2} : Set B) ∧
            IsLocal r.1 r.2 := fun r hr ↦ hsp r (List.mem_cons_of_mem _ hr)
        rw [lmul_add_left (lmul_isLocal_left (hf.isLocal_apply hg hq.2.2)
          (hf.isLocal_apply hh (mem_polar_singleton_iff.mp hq.1))
          (hg.isLocal_apply hh (mem_polar_singleton_iff.mp hq.2.1))) (hlist_loc qs hqs)]
        congr 1
        · have hsub : localTripleTensorMap (fun _ _ hab ↦ hf.isLocal_apply hg hab)
              (fun _ _ hac ↦ hf.isLocal_apply hh hac) (fun _ _ hbc ↦ hg.isLocal_apply hh hbc)
              ⟨q.1 ⊗ₜ[R] (q.2 ⊗ₜ[R] p.2),
                tmul_mem_localTripleTensor hq.2.2 (mem_polar_singleton_iff.mp hq.1)
                  (mem_polar_singleton_iff.mp hq.2.1)⟩ =
              ⟨f q.1 ⊗ₜ[R] (g q.2 ⊗ₜ[R] h p.2), tmul_mem_localTripleTensor
                (hf.isLocal_apply hg hq.2.2) (hf.isLocal_apply hh (mem_polar_singleton_iff.mp hq.1))
                (hg.isLocal_apply hh (mem_polar_singleton_iff.mp hq.2.1))⟩ := by ext; simp
          change lmulTripleTensor (localTripleTensorMap _ _ _ _) = _
          rw [hsub, lmulTripleTensor_tmul_left (hf.isLocal_apply hg hq.2.2)
            (hf.isLocal_apply hh (mem_polar_singleton_iff.mp hq.1))
            (hg.isLocal_apply hh (mem_polar_singleton_iff.mp hq.2.1))]
        · exact ih hqs
  have hR_term (p : B × B) (hp : p ∈ s) :
      ∃ tR : localTripleTensor R B,
        (tR : B ⊗[R] (B ⊗[R] B)) = p.1 ⊗ₜ[R] LocalityCoalgebra.comul (R := R) p.2 ∧
        μ₃ tR = lmul (f p.1) (localConv g h (fun _ _ hab ↦ hg.isLocal_apply hh hab) p.2)
          (hf.isLocal_apply (hg.localConv hh) (hs p hp)) := by
    obtain ⟨sp, hsp, hcsp⟩ := exists_list_of_mem_polarLocalTensor
      (LocalityCoalgebra.comul_mem_polarLocalTensor (R := R) ({p.1} : Set B)
        (mem_polar_singleton_iff.mpr (isLocal_symm (hs p hp))))
    have hlist_loc : ∀ (L : List (B × B))
        (hL : ∀ q ∈ L, q.1 ∈ polar ({p.1} : Set B) ∧ q.2 ∈ polar ({p.1} : Set B) ∧
          IsLocal q.1 q.2),
        IsLocal (f p.1) (L.attach.map fun q ↦
          lmul (g q.val.1) (h q.val.2) (hg.isLocal_apply hh (hL q.val q.property).2.2)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons q qs ihL =>
        simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        have hq := hL q List.mem_cons_self
        exact LocalitySet.IsLocal.add_right
          (lmul_isLocal_right
            (hf.isLocal_apply hg (isLocal_symm (mem_polar_singleton_iff.mp hq.1)))
            (hf.isLocal_apply hh (isLocal_symm (mem_polar_singleton_iff.mp hq.2.1)))
            (hg.isLocal_apply hh hq.2.2))
          (ihL fun r hr ↦ hL r (List.mem_cons_of_mem _ hr))
    refine ⟨(sp.attach.map fun q ↦ (⟨p.1 ⊗ₜ[R] (q.val.1 ⊗ₜ[R] q.val.2),
      tmul_mem_localTripleTensor (isLocal_symm (mem_polar_singleton_iff.mp
          (hsp q.val q.property).1))
        (isLocal_symm (mem_polar_singleton_iff.mp (hsp q.val q.property).2.1))
        (hsp q.val q.property).2.2⟩ : localTripleTensor R B)).sum, ?_, ?_⟩
    · rw [coe_list_sum, List.map_map, hcsp]
      change _ = TensorProduct.mk R B (B ⊗[R] B) p.1 (sp.map fun q ↦ q.1 ⊗ₜ[R] q.2).sum
      rw [map_list_sum, List.map_map]
      exact congrArg List.sum (List.attach_map_val
        (f := fun q : B × B ↦ p.1 ⊗ₜ[R] (q.1 ⊗ₜ[R] q.2)))
    · rw [map_list_sum, List.map_map]
      refine Eq.trans ?_ (lmul_congr_right
        (localConv_apply_of_eq_sum _ p.2 sp hcsp (fun q hq ↦ (hsp q hq).2.2)).symm
        (hlist_loc sp hsp) _)
      clear hcsp
      induction sp with
      | nil => simp
      | cons q qs ih =>
        simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        have hq := hsp q List.mem_cons_self
        have hqs : ∀ r ∈ qs, r.1 ∈ polar ({p.1} : Set B) ∧ r.2 ∈ polar ({p.1} : Set B) ∧
            IsLocal r.1 r.2 := fun r hr ↦ hsp r (List.mem_cons_of_mem _ hr)
        rw [lmul_add_right
          (lmul_isLocal_right
            (hf.isLocal_apply hg (isLocal_symm (mem_polar_singleton_iff.mp hq.1)))
            (hf.isLocal_apply hh (isLocal_symm (mem_polar_singleton_iff.mp hq.2.1)))
            (hg.isLocal_apply hh hq.2.2)) (hlist_loc qs hqs)]
        congr 1
        · have hsub : localTripleTensorMap (fun _ _ hab ↦ hf.isLocal_apply hg hab)
              (fun _ _ hac ↦ hf.isLocal_apply hh hac) (fun _ _ hbc ↦ hg.isLocal_apply hh hbc)
              ⟨p.1 ⊗ₜ[R] (q.1 ⊗ₜ[R] q.2), tmul_mem_localTripleTensor
                (isLocal_symm (mem_polar_singleton_iff.mp hq.1))
                (isLocal_symm (mem_polar_singleton_iff.mp hq.2.1)) hq.2.2⟩ =
              ⟨f p.1 ⊗ₜ[R] (g q.1 ⊗ₜ[R] h q.2), tmul_mem_localTripleTensor
                (hf.isLocal_apply hg (isLocal_symm (mem_polar_singleton_iff.mp hq.1)))
                (hf.isLocal_apply hh (isLocal_symm (mem_polar_singleton_iff.mp hq.2.1)))
                (hg.isLocal_apply hh hq.2.2)⟩ := by ext; simp
          change lmulTripleTensor (localTripleTensorMap _ _ _ _) = _
          rw [hsub, lmulTripleTensor_tmul
            (hf.isLocal_apply hg (isLocal_symm (mem_polar_singleton_iff.mp hq.1)))
            (hf.isLocal_apply hh (isLocal_symm (mem_polar_singleton_iff.mp hq.2.1)))
            (hg.isLocal_apply hh hq.2.2)]
        · exact ih hqs
  let tL_sum : localTripleTensor R B := (s.attach.map fun p ↦ (hL_term p.val p.property).choose).sum
  let tR_sum : localTripleTensor R B := (s.attach.map fun p ↦ (hR_term p.val p.property).choose).sum
  have htL_coe : (tL_sum : B ⊗[R] (B ⊗[R] B)) =
      (TensorProduct.assoc R B B B) (LinearMap.rTensor B (LocalityCoalgebra.comul (R := R))
        (LocalityCoalgebra.comul (R := R) b)) := by
    rw [coe_list_sum, List.map_map, hcs, map_list_sum, map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum ((List.map_congr_left fun p _ ↦
      (hL_term p.val p.property).choose_spec.1).trans (List.attach_map_val (f := fun x : B × B ↦
        (TensorProduct.assoc R B B B) (LocalityCoalgebra.comul (R := R) x.1 ⊗ₜ[R] x.2))))
  have htR_coe : (tR_sum : B ⊗[R] (B ⊗[R] B)) =
      LinearMap.lTensor B (LocalityCoalgebra.comul (R := R))
        (LocalityCoalgebra.comul (R := R) b) := by
    rw [coe_list_sum, List.map_map, hcs, map_list_sum, List.map_map]
    refine congrArg List.sum ((List.map_congr_left fun p _ ↦
      (hR_term p.val p.property).choose_spec.1).trans (List.attach_map_val (f := fun x : B × B ↦
        x.1 ⊗ₜ[R] LocalityCoalgebra.comul (R := R) x.2)))
  have ht_eq : tL_sum = tR_sum := Subtype.ext (htL_coe.trans (hcoassoc.trans htR_coe.symm))
  have hμL : μ₃ tL_sum = localConv (localConv f g fun _ _ hab ↦ hf.isLocal_apply hg hab) h
      (fun _ _ hab ↦ (hf.localConv hg).isLocal_apply hh hab) b := by
    rw [localConv_apply_of_eq_sum _ b s hcs hs, map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ ↦ (hL_term p.val p.property).choose_spec.2)
  have hμR : μ₃ tR_sum = localConv f (localConv g h fun _ _ hab ↦ hg.isLocal_apply hh hab)
      (fun _ _ hab ↦ hf.isLocal_apply (hg.localConv hh) hab) b := by
    rw [localConv_apply_of_eq_sum _ b s hcs hs, map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ ↦ (hR_term p.val p.property).choose_spec.2)
  rw [← hμL, ← hμR, ht_eq]

end Convolution

section ConvolutionGroup
variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B] [LocalityBialgebra R B]

/-- Left negation compatibility for `localConv`. -/
theorem localConv_neg_left {f g : B →ₗ[R] B}
    (hfg : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f a) (g b)) :
    localConv (-f) g (fun _ _ hab ↦ LocalitySet.IsLocal.neg_left (R := R) (hfg hab)) =
      -localConv f g hfg := by
  apply eq_neg_of_add_eq_zero_left
  rw [← localConv_add_left, localConv_congr_left (neg_add_cancel f) _ (fun _ _ _ ↦ by simp),
    localConv_zero_left]

/-- Left `ℤ`-scalar compatibility for `localConv`. -/
theorem localConv_zsmul_left (n : ℤ) {f g : B →ₗ[R] B}
    (hfg : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f a) (g b)) :
    localConv (n • f) g (fun _ _ hab ↦ LocalitySet.IsLocal.zsmul_left (R := R) n (hfg hab)) =
      n • localConv f g hfg := by
  have h := localConv_smul_left (R := R) (n : R) hfg
  simpa only [Int.cast_smul_eq_zsmul] using h

/-- Right `ℤ`-scalar compatibility for `localConv`. -/
theorem localConv_zsmul_right (n : ℤ) {f g : B →ₗ[R] B}
    (hfg : ∀ ⦃a b : B⦄, IsLocal a b → IsLocal (f a) (g b)) :
    localConv f (n • g) (fun _ _ hab ↦ LocalitySet.IsLocal.zsmul_right (R := R) n (hfg hab)) =
      n • localConv f g hfg := by
  ext x; obtain ⟨sx, hsx, hcsx⟩ := exists_comul_list (R := R) x
  rw [localConv_apply_of_eq_sum _ x sx hcsx hsx, LinearMap.smul_apply,
    localConv_apply_of_eq_sum _ x sx hcsx hsx]
  clear hcsx
  induction sx with
  | nil => simp
  | cons p ps ihs =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      smul_add]
    rw [show lmul (f p.1) ((n • g) p.2) _ =
        n • lmul (f p.1) (g p.2) (hfg (hsx p List.mem_cons_self)) from
      lmul_zsmul_right (R := R) n _, ihs (fun q hq ↦ hsx q (List.mem_cons_of_mem _ hq))]

end ConvolutionGroup

/-! ### 4. Locality Hopf algebras and locality multi-differential Hopf algebras -/

/-- Locality Hopf algebra: a locality bialgebra equipped with a polar-preserving antipode `S`
that is a two-sided convolution inverse of `LinearMap.id`. -/
class LocalityHopfAlgebra (R : Type*) (B : Type*) [CommSemiring R] [AddCommMonoid B] [Module R B]
    extends LocalityBialgebra R B where
  /-- The locality antipode `S : B →ₗ[R] B`. -/
  antipode : B →ₗ[R] B
  /-- Polar preservation `a ⊤ b → S(a) ⊤ b`. -/
  antipode_preservesPolar : PreservesPolar antipode
  /-- Left convolution inverse law `S ⋆ id = u ∘ ε`. -/
  antipode_conv_id :
    localConv antipode LinearMap.id (fun _ _ hab ↦ antipode_preservesPolar hab) =
      unitLinearMap R B ∘ₗ LocalityCoalgebra.counit
  /-- Right convolution inverse law `id ⋆ S = u ∘ ε`. -/
  id_conv_antipode :
    localConv LinearMap.id antipode
        (fun _ _ hab ↦ isLocal_symm (antipode_preservesPolar (isLocal_symm hab))) =
      unitLinearMap R B ∘ₗ LocalityCoalgebra.counit

/-- Right polarity preservation `IsLocal a b → IsLocal a (antipode b)`. -/
theorem LocalityHopfAlgebra.antipode_isLocal_right {R B : Type*} [CommSemiring R]
    [AddCommMonoid B] [Module R B] [LocalityHopfAlgebra R B] {a b : B} (hab : IsLocal a b) :
    IsLocal a (LocalityHopfAlgebra.antipode (R := R) b) :=
  isLocal_symm (LocalityHopfAlgebra.antipode_preservesPolar (R := R) (isLocal_symm hab))

/-- Uniqueness of the locality antipode on any locality bialgebra. -/
theorem localityAntipode_unique {R B : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B]
    [LocalityBialgebra R B] {S₁ S₂ : B →ₗ[R] B}
    (hS₁ : PreservesPolar S₁) (hS₂ : PreservesPolar S₂)
    (hleft : localConv S₁ LinearMap.id (fun _ _ hab ↦ hS₁ hab) =
      unitLinearMap R B ∘ₗ LocalityCoalgebra.counit)
    (hright : localConv LinearMap.id S₂ (fun _ _ hab ↦ isLocal_symm (hS₂ (isLocal_symm hab))) =
      unitLinearMap R B ∘ₗ LocalityCoalgebra.counit) :
    S₁ = S₂ := by
  calc S₁ = localConv S₁ (unitLinearMap R B ∘ₗ LocalityCoalgebra.counit)
          (fun _ _ hab ↦ hS₁.isLocal_apply preservesPolar_unitCounit hab) :=
        (localConv_unitCounit_right hS₁).symm
    _ = localConv S₁ (localConv LinearMap.id S₂
          (fun _ _ hab ↦ isLocal_symm (hS₂ (isLocal_symm hab))))
          (fun _ _ hab ↦ hS₁.isLocal_apply (preservesPolar_id.localConv hS₂) hab) := by
        simp only [hright]
    _ = localConv (localConv S₁ LinearMap.id (fun _ _ hab ↦ hS₁ hab)) S₂
          (fun _ _ hab ↦ (hS₁.localConv preservesPolar_id).isLocal_apply hS₂ hab) :=
        (localConv_assoc hS₁ preservesPolar_id hS₂).symm
    _ = localConv (unitLinearMap R B ∘ₗ LocalityCoalgebra.counit) S₂
          (fun _ _ hab ↦ preservesPolar_unitCounit.isLocal_apply hS₂ hab) := by
        simp only [hleft]
    _ = S₂ := localConv_unitCounit_left hS₂

/-- Locality multi-differential Hopf algebra: a locality Hopf algebra equipped with a commuting
family of operators that are both locality derivations and locality coderivations. -/
class LocalityMultiDiffHopfAlgebra (R : Type*) (B : Type*) (ι : Type*) [CommSemiring R]
    [AddCommMonoid B] [Module R B] [LocalityHopfAlgebra R B]
    extends LocalityMultiDiffAlgebra R B ι where
  /-- Each derivation operator is also a locality coderivation. -/
  deriv_isLocalityCoderivation : ∀ i : ι, IsLocalityCoderivation (R := R) (deriv i)

/-- Every `LocalityMultiDiffHopfAlgebra` is canonically a `LocalityMultiDiffCoalgebra`. -/
instance LocalityMultiDiffHopfAlgebra.instLocalityMultiDiffCoalgebra
    {R B ι : Type*} {instR : CommSemiring R} {instA : AddCommMonoid B} {instM : Module R B}
    {instH : LocalityHopfAlgebra R B} [LocalityMultiDiffHopfAlgebra R B ι] :
    LocalityMultiDiffCoalgebra R B ι where
  toLocalityMultiDiffModule := LocalityMultiDiffAlgebra.toLocalityMultiDiffModule
  deriv_isLocalityCoderivation := LocalityMultiDiffHopfAlgebra.deriv_isLocalityCoderivation

/-! ### 5. Takeuchi's antipode for connected graded locality bialgebras -/

section Takeuchi
variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B] [LocalityBialgebra R B]

variable (R B) in
/-- Augmentation endomorphism `Φ = id - u ∘ ε : B →ₗ[R] B`. -/
def augEnd : B →ₗ[R] B := LinearMap.id - unitLinearMap R B ∘ₗ LocalityCoalgebra.counit

/-- Evaluation of `augEnd R B` at `b : B`. -/
@[simp, grind =]
theorem augEnd_apply (b : B) :
    augEnd R B b = b - LocalityCoalgebra.counit (R := R) b • (1 : B) := by rfl

/-- `augEnd R B` preserves polars. -/
theorem augEnd_preservesPolar : PreservesPolar (augEnd R B) :=
  preservesPolar_id.sub preservesPolar_unitCounit

/-- `augEnd R B` annihilates `1`. -/
theorem augEnd_one : augEnd R B (1 : B) = 0 := by
  rw [augEnd_apply, LocalityBialgebra.counit_one_eq, one_smul, sub_self]

/-- `augEnd R B` annihilates `unitLinearMap R B r`. -/
theorem augEnd_unitLinearMap (r : R) : augEnd R B (unitLinearMap R B r) = 0 := by
  rw [unitLinearMap_apply, map_smul, augEnd_one, smul_zero]

variable (R B) in
/-- Recursive `m`-th convolution power `Φ^{* m}` bundled with polar preservation. -/
def augEndConvPowAux : ℕ → {f : B →ₗ[R] B // PreservesPolar f}
  | 0 => ⟨unitLinearMap R B ∘ₗ LocalityCoalgebra.counit, preservesPolar_unitCounit⟩
  | m + 1 =>
    let prev := augEndConvPowAux m
    ⟨localConv (augEnd R B) prev.val
        (fun _ _ hab ↦ augEnd_preservesPolar.isLocal_apply prev.property hab),
      augEnd_preservesPolar.localConv prev.property⟩

variable (R B) in
/-- `m`-th locality convolution power `Φ^{* m} : B →ₗ[R] B` of `augEnd R B`. -/
def augEndConvPow (m : ℕ) : B →ₗ[R] B := (augEndConvPowAux R B m).val

/-- Every convolution power `augEndConvPow R B m` preserves polars. -/
theorem augEndConvPow_preservesPolar (m : ℕ) : PreservesPolar (augEndConvPow R B m) :=
  (augEndConvPowAux R B m).property

/-- Zeroth convolution power `Φ^{* 0} = u ∘ ε`. -/
theorem augEndConvPow_zero :
    augEndConvPow R B 0 = unitLinearMap R B ∘ₗ LocalityCoalgebra.counit := by rfl

/-- First convolution power `Φ^{* 1} = Φ`. -/
@[simp]
theorem augEndConvPow_one : augEndConvPow R B 1 = augEnd R B :=
  localConv_unitCounit_right augEnd_preservesPolar

/-- Left convolution step `Φ^{* (m + 1)} = Φ ⋆ Φ^{* m}`. -/
theorem augEndConvPow_succ (m : ℕ) :
    augEndConvPow R B (m + 1) =
      localConv (augEnd R B) (augEndConvPow R B m) (fun _ _ hab ↦
        augEnd_preservesPolar.isLocal_apply (augEndConvPow_preservesPolar m) hab) := by rfl

/-- Right convolution step `Φ^{* (m + 1)} = Φ^{* m} ⋆ Φ`. -/
theorem augEndConvPow_succ_right (m : ℕ) :
    augEndConvPow R B (m + 1) =
      localConv (augEndConvPow R B m) (augEnd R B) (fun _ _ hab ↦
        (augEndConvPow_preservesPolar m).isLocal_apply augEnd_preservesPolar hab) := by
  induction m with
  | zero =>
    calc augEndConvPow R B 1 = augEnd R B := augEndConvPow_one
      _ = localConv (augEndConvPow R B 0) (augEnd R B)
          (fun _ _ hab ↦ preservesPolar_unitCounit.isLocal_apply augEnd_preservesPolar hab) :=
        (localConv_unitCounit_left augEnd_preservesPolar).symm
  | succ k ih =>
    have h1 : localConv (augEnd R B) (augEndConvPow R B (k + 1))
        (fun _ _ hab ↦ augEnd_preservesPolar.isLocal_apply
          (augEndConvPow_preservesPolar (k + 1)) hab) =
        localConv (augEnd R B) (localConv (augEndConvPow R B k) (augEnd R B)
          (fun _ _ hab ↦ (augEndConvPow_preservesPolar k).isLocal_apply augEnd_preservesPolar hab))
          (fun _ _ hab ↦ augEnd_preservesPolar.isLocal_apply
            ((augEndConvPow_preservesPolar k).localConv augEnd_preservesPolar) hab) := by
      simp only [ih]
    exact (augEndConvPow_succ (R := R) (B := B) (k + 1)).trans <|
      h1.trans (localConv_assoc augEnd_preservesPolar (augEndConvPow_preservesPolar k)
        augEnd_preservesPolar).symm

/-- Every positive convolution power of `augEnd R B` vanishes at `1 : B`. -/
@[simp]
theorem augEndConvPow_succ_one (m : ℕ) : augEndConvPow R B (m + 1) (1 : B) = 0 := by
  have h1 : LocalityCoalgebra.comul (R := R) (1 : B) =
      ([(1, 1)].map fun p : B × B ↦ p.1 ⊗ₜ[R] p.2).sum := by
    rw [LocalityBialgebra.comul_one_eq]; simp
  rw [augEndConvPow_succ,
    localConv_apply_of_eq_sum _ 1 [(1, 1)] h1
      (fun p hp ↦ by rw [List.mem_singleton.mp hp]; exact one_isLocal 1)]
  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, augEnd_one, lmul_zero_left (R := R), add_zero]

/-- Every positive convolution power of `augEnd R B` vanishes at `unitLinearMap R B r`. -/
theorem augEndConvPow_succ_unitLinearMap (m : ℕ) (r : R) :
    augEndConvPow R B (m + 1) (unitLinearMap R B r) = 0 := by
  rw [unitLinearMap_apply, map_smul, augEndConvPow_succ_one, smul_zero]

variable (R B) in
private def takeuchiTrunc (M : ℕ) : B →ₗ[R] B :=
  ∑ m ∈ Finset.range M, (-1 : ℤ) ^ m • augEndConvPow R B m

private lemma takeuchiTrunc_preservesPolar (M : ℕ) : PreservesPolar (takeuchiTrunc R B M) :=
  preservesPolar_sum (Finset.range M) fun m _ ↦
    (augEndConvPow_preservesPolar m).zsmul ((-1 : ℤ) ^ m)

private lemma id_eq_unitCounit_add_augEnd :
    (LinearMap.id : B →ₗ[R] B) =
      unitLinearMap R B ∘ₗ LocalityCoalgebra.counit + augEnd R B := by
  ext x; simp [augEnd_apply]

private lemma localConv_takeuchiTrunc_id (K : ℕ) :
    localConv (takeuchiTrunc R B K) LinearMap.id
        (fun _ _ hab ↦ takeuchiTrunc_preservesPolar K hab) =
      unitLinearMap R B ∘ₗ LocalityCoalgebra.counit - (-1 : ℤ) ^ K • augEndConvPow R B K := by
  induction K with
  | zero => simp [takeuchiTrunc, localConv_zero_left, augEndConvPow_zero]
  | succ K ih =>
    have hK_eq : takeuchiTrunc R B (K + 1) =
        takeuchiTrunc R B K + (-1 : ℤ) ^ K • augEndConvPow R B K := by
      simp [takeuchiTrunc, Finset.sum_range_succ]
    have h1 : ∀ ⦃a b : B⦄, IsLocal a b →
        IsLocal (takeuchiTrunc R B K a) (LinearMap.id (R := R) b) :=
      fun _ _ hab ↦ takeuchiTrunc_preservesPolar K hab
    have h2 : ∀ ⦃a b : B⦄, IsLocal a b →
        IsLocal (((-1 : ℤ) ^ K • augEndConvPow R B K) a) (LinearMap.id (R := R) b) :=
      fun _ _ hab ↦ PreservesPolar.zsmul (R := R) ((-1 : ℤ) ^ K)
        (augEndConvPow_preservesPolar K) hab
    have hsplit : localConv (takeuchiTrunc R B (K + 1)) LinearMap.id
        (fun _ _ hab ↦ takeuchiTrunc_preservesPolar (K + 1) hab) =
        localConv (takeuchiTrunc R B K + (-1 : ℤ) ^ K • augEndConvPow R B K) LinearMap.id
          (fun _ _ hab ↦ LocalitySet.IsLocal.add_left (h1 hab) (h2 hab)) := by simp only [hK_eq]
    rw [hsplit, localConv_add_left h1 h2, ih,
      localConv_zsmul_left (R := R) ((-1 : ℤ) ^ K)
        (fun _ _ hab ↦ augEndConvPow_preservesPolar K hab)]
    have hid_split : localConv (augEndConvPow R B K) LinearMap.id
        (fun _ _ hab ↦ augEndConvPow_preservesPolar K hab) =
        localConv (augEndConvPow R B K)
          (unitLinearMap R B ∘ₗ LocalityCoalgebra.counit + augEnd R B)
          (fun _ _ hab ↦ LocalitySet.IsLocal.add_right
            ((augEndConvPow_preservesPolar K).isLocal_apply preservesPolar_unitCounit hab)
            ((augEndConvPow_preservesPolar K).isLocal_apply augEnd_preservesPolar hab)) := by
      simp only [← id_eq_unitCounit_add_augEnd]
    rw [hid_split,
      localConv_add_right
        (fun _ _ hab ↦ (augEndConvPow_preservesPolar K).isLocal_apply preservesPolar_unitCounit hab)
        (fun _ _ hab ↦ (augEndConvPow_preservesPolar K).isLocal_apply augEnd_preservesPolar hab),
      localConv_unitCounit_right (augEndConvPow_preservesPolar K),
      ← augEndConvPow_succ_right K, smul_add, pow_succ' (-1 : ℤ) K, mul_smul, neg_one_smul]
    abel

private lemma localConv_id_takeuchiTrunc (K : ℕ) :
    localConv LinearMap.id (takeuchiTrunc R B K)
        (fun _ _ hab ↦ preservesPolar_id.isLocal_apply (takeuchiTrunc_preservesPolar K) hab) =
      unitLinearMap R B ∘ₗ LocalityCoalgebra.counit - (-1 : ℤ) ^ K • augEndConvPow R B K := by
  induction K with
  | zero => simp [takeuchiTrunc, localConv_zero_right, augEndConvPow_zero]
  | succ K ih =>
    have hK_eq : takeuchiTrunc R B (K + 1) =
        takeuchiTrunc R B K + (-1 : ℤ) ^ K • augEndConvPow R B K := by
      simp [takeuchiTrunc, Finset.sum_range_succ]
    have h1 : ∀ ⦃a b : B⦄, IsLocal a b →
        IsLocal (LinearMap.id (R := R) a) (takeuchiTrunc R B K b) :=
      fun _ _ hab ↦ preservesPolar_id.isLocal_apply (takeuchiTrunc_preservesPolar K) hab
    have h2 : ∀ ⦃a b : B⦄, IsLocal a b →
        IsLocal (LinearMap.id (R := R) a) (((-1 : ℤ) ^ K • augEndConvPow R B K) b) :=
      fun _ _ hab ↦ preservesPolar_id.isLocal_apply
        (PreservesPolar.zsmul (R := R) ((-1 : ℤ) ^ K) (augEndConvPow_preservesPolar K)) hab
    have hsplit : localConv LinearMap.id (takeuchiTrunc R B (K + 1))
        (fun _ _ hab ↦ preservesPolar_id.isLocal_apply (takeuchiTrunc_preservesPolar (K + 1)) hab) =
        localConv LinearMap.id (takeuchiTrunc R B K + (-1 : ℤ) ^ K • augEndConvPow R B K)
          (fun _ _ hab ↦ LocalitySet.IsLocal.add_right (h1 hab) (h2 hab)) := by simp only [hK_eq]
    rw [hsplit, localConv_add_right h1 h2, ih,
      localConv_zsmul_right ((-1 : ℤ) ^ K)
        (fun _ _ hab ↦ preservesPolar_id.isLocal_apply (augEndConvPow_preservesPolar K) hab)]
    have hid_split : localConv LinearMap.id (augEndConvPow R B K)
        (fun _ _ hab ↦ preservesPolar_id.isLocal_apply (augEndConvPow_preservesPolar K) hab) =
        localConv (unitLinearMap R B ∘ₗ LocalityCoalgebra.counit + augEnd R B)
          (augEndConvPow R B K)
          (fun _ _ hab ↦ LocalitySet.IsLocal.add_left
            (preservesPolar_unitCounit.isLocal_apply (augEndConvPow_preservesPolar K) hab)
            (augEnd_preservesPolar.isLocal_apply (augEndConvPow_preservesPolar K) hab)) := by
      simp only [← id_eq_unitCounit_add_augEnd]
    rw [hid_split,
      localConv_add_left
        (fun _ _ hab ↦ preservesPolar_unitCounit.isLocal_apply (augEndConvPow_preservesPolar K) hab)
        (fun _ _ hab ↦ augEnd_preservesPolar.isLocal_apply (augEndConvPow_preservesPolar K) hab),
      localConv_unitCounit_left (augEndConvPow_preservesPolar K),
      ← augEndConvPow_succ K, smul_add, pow_succ' (-1 : ℤ) K, mul_smul, neg_one_smul]
    abel

end Takeuchi

section ConnectedGraded
variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B] [LocalityBialgebra R B]
  (ℬ : ℕ → Submodule R B) [LocalityGradedBialgebra R B ℬ]

variable (R B) in
/-- Takeuchi's alternating convolution antipode `S(b) = ∑_{m ≥ 0} (-1)^m Φ^{* m}(b)`. -/
noncomputable def takeuchiLocalityAntipode : B →ₗ[R] B :=
  (DirectSum.toModule R ℕ B fun n ↦
    (∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ m • augEndConvPow R B m).comp (ℬ n).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap ℬ)
      (LocalityGradedModule.decompose' (R := R) (𝒱 := ℬ))).symm.toLinearMap

/-- Evaluation of `takeuchiLocalityAntipode` on a homogeneous element `x ∈ ℬ n`. -/
theorem takeuchiLocalityAntipode_apply_of_mem {n : ℕ} {x : B} (hx : x ∈ ℬ n) :
    takeuchiLocalityAntipode R B ℬ x =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ m • augEndConvPow R B m x := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap ℬ)
    (LocalityGradedModule.decompose' (R := R) (𝒱 := ℬ))
  have he : e.symm x = DirectSum.lof R ℕ (fun i ↦ ℬ i) n ⟨x, hx⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    change x = DirectSum.coeLinearMap ℬ (DirectSum.lof R ℕ (fun i ↦ ℬ i) n ⟨x, hx⟩)
    rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  change DirectSum.toModule R ℕ B _ (e.symm x) = _
  rw [he, DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]

variable [IsConnectedLocalityGradedBialgebra R B ℬ]

/-- In a connected `ℕ`-graded locality bialgebra, `Φ^{* m}(x) = 0` whenever `x ∈ ℬ n` and
`n < m`. -/
theorem augEndConvPow_eq_zero_of_lt :
    ∀ {n m : ℕ} {x : B}, x ∈ ℬ n → n < m → augEndConvPow R B m x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m x hx hnm
    cases n with
    | zero =>
      obtain ⟨r, rfl⟩ := IsConnectedLocalityGradedBialgebra.grade_zero_le_range (ℬ := ℬ) hx
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnm)
      exact augEndConvPow_succ_unitLinearMap (R := R) (B := B) k r
    | succ n' =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [augEndConvPow_succ]
      let f : localTensor R B →ₗ[R] B :=
        lmulTensor ∘ₗ localTensorMap (fun _ _ hab ↦
          augEnd_preservesPolar.isLocal_apply (augEndConvPow_preservesPolar k) hab)
      change f (LocalityCoalgebra.comulToLocalTensor (R := R) x) = 0
      let T (pq : ℕ × ℕ) : Submodule R (localTensor R B) :=
        (submoduleLocalTensor R (ℬ pq.1 ⊓ polarSubmodule R ∅)
          (ℬ pq.2 ⊓ polarSubmodule R ∅)).comap (localTensor R B).subtype
      have hmap_sum : ∀ (s : Finset (ℕ × ℕ)),
          (∑ pq ∈ s, T pq).map (localTensor R B).subtype =
            ∑ pq ∈ s, submoduleLocalTensor R (ℬ pq.1 ⊓ polarSubmodule R ∅)
              (ℬ pq.2 ⊓ polarSubmodule R ∅) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.add_eq_sup,
            Submodule.add_eq_sup, Submodule.map_sup, ihs, Submodule.map_comap_eq_of_le]
          rw [Submodule.range_subtype]
          exact submoduleLocalTensor_le_localTensor _ _
      have hmem_sum : LocalityCoalgebra.comulToLocalTensor (R := R) x ∈
          ∑ pq ∈ Finset.antidiagonal (n' + 1), T pq := by
        have hmem_map : (LocalityCoalgebra.comulToLocalTensor (R := R) x : B ⊗[R] B) ∈
            (∑ pq ∈ Finset.antidiagonal (n' + 1), T pq).map (localTensor R B).subtype := by
          rw [hmap_sum, LocalityCoalgebra.coe_comulToLocalTensor]
          exact LocalityGradedCoalgebra.comul_mem_graded_polarLocalTensor (∅ : Set B) (n' + 1) hx
            (fun _ h ↦ h.elim)
        rcases Submodule.mem_map.mp hmem_map with ⟨y, hy, hyx⟩
        have hyx' : y = LocalityCoalgebra.comulToLocalTensor (R := R) x := Subtype.ext hyx
        exact hyx' ▸ hy
      have hT_le (pq : ℕ × ℕ) (hpq : pq ∈ Finset.antidiagonal (n' + 1)) :
          T pq ≤ LinearMap.ker f := by
        rintro ⟨t, ht⟩ hzt
        rw [LinearMap.mem_ker]; change f ⟨t, ht⟩ = 0
        have hzt' : t ∈ submoduleLocalTensor R (ℬ pq.1 ⊓ polarSubmodule R ∅)
            (ℬ pq.2 ⊓ polarSubmodule R ∅) := hzt
        refine Submodule.span_induction
          (p := fun z _ ↦ ∀ hz : z ∈ localTensor R B, f ⟨z, hz⟩ = 0)
          (fun _ hgen hz ↦ ?_) (fun hz ↦ by change f 0 = 0; exact map_zero f)
          (fun u v hu hv ihu ihv huv ↦ by
            have hu' := submoduleLocalTensor_le_localTensor _ _ hu
            have hv' := submoduleLocalTensor_le_localTensor _ _ hv
            have hadd : (⟨u + v, huv⟩ : localTensor R B) = ⟨u, hu'⟩ + ⟨v, hv'⟩ := rfl
            rw [hadd, map_add, ihu hu', ihv hv', add_zero])
          (fun r u hu ihu hru ↦ by
            have hu' := submoduleLocalTensor_le_localTensor _ _ hu
            have hsmul : (⟨r • u, hru⟩ : localTensor R B) = r • ⟨u, hu'⟩ := rfl
            rw [hsmul, map_smul, ihu hu', smul_zero]) hzt' ht
        rcases hgen with ⟨a, ha, b, hb, hab, rfl⟩
        have hsub : localTensorMap (fun _ _ hab' ↦
            augEnd_preservesPolar.isLocal_apply (augEndConvPow_preservesPolar k) hab')
            ⟨a ⊗ₜ[R] b, hz⟩ =
            ⟨augEnd R B a ⊗ₜ[R] augEndConvPow R B k b, tmul_mem_localTensor
              (augEnd_preservesPolar.isLocal_apply (augEndConvPow_preservesPolar k) hab)⟩ := by
          ext; simp
        change lmulTensor (localTensorMap _ ⟨a ⊗ₜ[R] b, hz⟩) = 0
        rw [hsub, lmulTensor_tmul
          (augEnd_preservesPolar.isLocal_apply (augEndConvPow_preservesPolar k) hab)]
        rw [Finset.mem_antidiagonal] at hpq
        by_cases hp1 : pq.1 = 0
        · obtain ⟨r, hr⟩ := IsConnectedLocalityGradedBialgebra.grade_zero_le_range (ℬ := ℬ)
            (hp1 ▸ ha.1 : a ∈ ℬ 0)
          exact lmul_eq_zero_of_left _ (by rw [← hr, augEnd_unitLinearMap])
        · exact lmul_eq_zero_of_right _ (ih pq.2 (by omega) hb.1 (by omega))
      have hsum_le (s : Finset (ℕ × ℕ)) (hs : ∀ pq ∈ s, T pq ≤ LinearMap.ker f) :
          (∑ pq ∈ s, T pq) ≤ LinearMap.ker f := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Submodule.add_eq_sup]
          exact sup_le (hs a (Finset.mem_insert_self a s))
            (ihs fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
      exact hsum_le (Finset.antidiagonal (n' + 1)) hT_le hmem_sum

/-- Uniform finite truncation bound for `takeuchiLocalityAntipode` at any `b : B`. -/
theorem exists_takeuchiLocalityAntipode_trunc (b : B) :
    ∃ N : ℕ, (∀ m ≥ N, augEndConvPow R B m b = 0) ∧
      takeuchiLocalityAntipode R B ℬ b =
        ∑ m ∈ Finset.range N, (-1 : ℤ) ^ m • augEndConvPow R B m b := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap ℬ)
    (LocalityGradedModule.decompose' (R := R) (𝒱 := ℬ))
  let N : ℕ := (e.symm b).support.sup id + 1
  have hb_eq : b = ∑ n ∈ (e.symm b).support, (e.symm b n : B) := by
    calc b = e (e.symm b) := (e.apply_symm_apply b).symm
      _ = DirectSum.coeLinearMap ℬ (e.symm b) := rfl
      _ = ∑ n ∈ (e.symm b).support, (e.symm b n : B) := by
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
  refine ⟨N, fun m hm ↦ ?_, ?_⟩
  · rw [hb_eq, map_sum]
    exact Finset.sum_eq_zero fun n hn ↦
      augEndConvPow_eq_zero_of_lt ℬ (e.symm b n).property
        (lt_of_le_of_lt (Finset.le_sup (f := id) hn) hm)
  · calc takeuchiLocalityAntipode R B ℬ b
        = ∑ n ∈ (e.symm b).support, takeuchiLocalityAntipode R B ℬ (e.symm b n : B) := by
          conv_lhs => rw [hb_eq]
          rw [map_sum]
      _ = ∑ n ∈ (e.symm b).support,
            ∑ m ∈ Finset.range N, (-1 : ℤ) ^ m • augEndConvPow R B m (e.symm b n : B) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [takeuchiLocalityAntipode_apply_of_mem ℬ (e.symm b n).property]
          refine Finset.sum_subset
            (Finset.range_mono (Nat.succ_le_succ (Finset.le_sup (f := id) hn))) fun m _ hmn ↦ ?_
          rw [Finset.mem_range, not_lt] at hmn
          rw [augEndConvPow_eq_zero_of_lt ℬ (e.symm b n).property
              (Nat.lt_of_succ_le hmn), smul_zero]
      _ = ∑ m ∈ Finset.range N,
            ∑ n ∈ (e.symm b).support, (-1 : ℤ) ^ m • augEndConvPow R B m (e.symm b n : B) :=
          Finset.sum_comm
      _ = ∑ m ∈ Finset.range N, (-1 : ℤ) ^ m • augEndConvPow R B m b := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.smul_sum, ← map_sum, ← hb_eq]

/-- `takeuchiLocalityAntipode R B ℬ` preserves polars. -/
theorem takeuchiLocalityAntipode_preservesPolar :
    PreservesPolar (takeuchiLocalityAntipode R B ℬ) := by
  intro a b hab
  obtain ⟨N, _, hS⟩ := exists_takeuchiLocalityAntipode_trunc ℬ a
  rw [hS]
  exact LocalitySet.IsLocal.sum_left (Finset.range N) fun m _ ↦
    LocalitySet.IsLocal.zsmul_left (R := R) ((-1 : ℤ) ^ m) ((augEndConvPow_preservesPolar m) hab)

private lemma exists_takeuchiTrunc_of_list (s : List B) :
    ∃ M : ℕ, (∀ x ∈ s, ∀ m ≥ M, augEndConvPow R B m x = 0) ∧
      ∀ x ∈ s, takeuchiLocalityAntipode R B ℬ x = takeuchiTrunc R B M x := by
  induction s with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨M₀, hM₀_zero, hM₀_eq⟩ := ih
    obtain ⟨Nx, hNx_zero, hNx_eq⟩ := exists_takeuchiLocalityAntipode_trunc ℬ x
    refine ⟨max Nx M₀, fun y hy m hm ↦ ?_, fun y hy ↦ ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hys
      · exact hNx_zero m ((le_max_left _ _).trans hm)
      · exact hM₀_zero y hys m ((le_max_right _ _).trans hm)
    · rcases List.mem_cons.mp hy with rfl | hys
      · rw [hNx_eq, takeuchiTrunc, LinearMap.sum_apply]
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun m _ hmn ↦ ?_
        rw [Finset.mem_range, not_lt] at hmn
        simp only [hNx_zero m hmn, smul_zero]
      · rw [hM₀_eq y hys, takeuchiTrunc, takeuchiTrunc, LinearMap.sum_apply, LinearMap.sum_apply]
        refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun m _ hmn ↦ ?_
        rw [Finset.mem_range, not_lt] at hmn
        rw [LinearMap.smul_apply, hM₀_zero y hys m hmn, smul_zero]

/-- `takeuchiLocalityAntipode R B ℬ` is a left convolution inverse of `LinearMap.id`. -/
theorem takeuchiLocalityAntipode_conv_id :
    localConv (takeuchiLocalityAntipode R B ℬ) LinearMap.id
        (fun _ _ hab ↦ takeuchiLocalityAntipode_preservesPolar ℬ hab) =
      unitLinearMap R B ∘ₗ LocalityCoalgebra.counit := by
  ext b; obtain ⟨s, hs, hcs⟩ := exists_comul_list (R := R) b
  obtain ⟨M, hM_zero, hM_eq⟩ := exists_takeuchiTrunc_of_list ℬ (b :: s.map Prod.fst)
  have hconv_eq : localConv (takeuchiLocalityAntipode R B ℬ) LinearMap.id
      (fun _ _ hab ↦ takeuchiLocalityAntipode_preservesPolar ℬ hab) b =
      localConv (takeuchiTrunc R B M) LinearMap.id
        (fun _ _ hab ↦ takeuchiTrunc_preservesPolar M hab) b := by
    rw [localConv_apply_of_eq_sum _ b s hcs hs, localConv_apply_of_eq_sum _ b s hcs hs]
    congr 1; exact List.map_congr_left fun p _ ↦
      lmul_congr_left
        (hM_eq p.val.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p.val, p.property, rfl⟩))) _ _
  rw [hconv_eq, localConv_takeuchiTrunc_id, LinearMap.sub_apply, LinearMap.smul_apply,
    hM_zero b List.mem_cons_self M le_rfl, smul_zero, sub_zero]

/-- `takeuchiLocalityAntipode R B ℬ` is a right convolution inverse of `LinearMap.id`. -/
theorem id_conv_takeuchiLocalityAntipode :
    localConv LinearMap.id (takeuchiLocalityAntipode R B ℬ)
        (fun _ _ hab ↦ isLocal_symm ((takeuchiLocalityAntipode_preservesPolar ℬ)
          (isLocal_symm hab))) =
      unitLinearMap R B ∘ₗ LocalityCoalgebra.counit := by
  ext b; obtain ⟨s, hs, hcs⟩ := exists_comul_list (R := R) b
  obtain ⟨M, hM_zero, hM_eq⟩ := exists_takeuchiTrunc_of_list ℬ (b :: s.map Prod.snd)
  have hconv_eq : localConv LinearMap.id (takeuchiLocalityAntipode R B ℬ)
      (fun _ _ hab ↦ isLocal_symm ((takeuchiLocalityAntipode_preservesPolar ℬ)
        (isLocal_symm hab))) b =
      localConv LinearMap.id (takeuchiTrunc R B M)
        (fun _ _ hab ↦ preservesPolar_id.isLocal_apply
          (takeuchiTrunc_preservesPolar M) hab) b := by
    rw [localConv_apply_of_eq_sum _ b s hcs hs, localConv_apply_of_eq_sum _ b s hcs hs]
    congr 1; exact List.map_congr_left fun p _ ↦
      lmul_congr_right
        (hM_eq p.val.2 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p.val, p.property, rfl⟩))) _ _
  rw [hconv_eq, localConv_id_takeuchiTrunc, LinearMap.sub_apply, LinearMap.smul_apply,
    hM_zero b List.mem_cons_self M le_rfl, smul_zero, sub_zero]

/-- Uniqueness of Takeuchi's locality antipode on a connected `ℕ`-graded locality bialgebra. -/
theorem takeuchiLocalityAntipode_unique {S : B →ₗ[R] B} (hS : PreservesPolar S)
    (hleft : localConv S LinearMap.id (fun _ _ hab ↦ hS hab) =
      unitLinearMap R B ∘ₗ LocalityCoalgebra.counit) :
    S = takeuchiLocalityAntipode R B ℬ :=
  localityAntipode_unique hS (takeuchiLocalityAntipode_preservesPolar ℬ) hleft
    (id_conv_takeuchiLocalityAntipode ℬ)

variable (R B) in
/-- Every connected `ℕ`-graded locality bialgebra `(B, ℬ)` over a commutative ring `R` is a
locality Hopf algebra with Takeuchi's alternating convolution antipode. -/
@[instance_reducible]
noncomputable def localityHopfAlgebraOfConnectedGraded : LocalityHopfAlgebra R B where
  antipode := takeuchiLocalityAntipode R B ℬ
  antipode_preservesPolar := takeuchiLocalityAntipode_preservesPolar ℬ
  antipode_conv_id := takeuchiLocalityAntipode_conv_id ℬ
  id_conv_antipode := id_conv_takeuchiLocalityAntipode ℬ

/-- The antipode of `localityHopfAlgebraOfConnectedGraded R B ℬ` is `takeuchiLocalityAntipode`. -/
theorem localityHopfAlgebraOfConnectedGraded_antipode :
    (localityHopfAlgebraOfConnectedGraded R B ℬ).antipode =
      takeuchiLocalityAntipode R B ℬ := by rfl

end ConnectedGraded

/-! ### 6. Concrete polynomial locality Hopf algebra witness -/

section Witnesses

/-- Equip `R[X]` (with `fullLocalityBialgebra R R[X]` and grading
`Polynomial.monomialSubmodule R`) with its canonical `ℕ`-graded locality bialgebra structure. -/
theorem polynomialLocalityGradedBialgebra (R : Type*) [CommSemiring R] :
    let _ : LocalityBialgebra R (Polynomial R) := fullLocalityBialgebra R (Polynomial R)
    LocalityGradedBialgebra R (Polynomial R) (Polynomial.monomialSubmodule R) := by
  let _ : LocalityBialgebra R (Polynomial R) := fullLocalityBialgebra R (Polynomial R)
  refine
    { decompose' := DirectSum.Decomposition.isInternal (Polynomial.monomialSubmodule R)
      one_mem_zero := ?_
      lmul_mem := fun {m n a b} ha hb _ ↦ SetLike.mul_mem_graded ha hb
      comul_mem_graded_polarLocalTensor := fun U n {c} hc _ ↦ ?_ }
  · have h : (1 : Polynomial R) = Polynomial.monomial 0 (1 : R) := by
      rw [Polynomial.monomial_zero_left, Polynomial.C_1]
    rw [h]; exact Polynomial.monomial_mem_monomialSubmodule R 0 1
  · rcases (Polynomial.mem_monomialSubmodule_iff (R := R)).mp hc with ⟨r, rfl⟩
    change Coalgebra.comul (R := R) (Polynomial.monomial n r) ∈ _
    rw [← Polynomial.smul_X_eq_monomial, map_smul, Polynomial.comul_X_pow]
    refine Submodule.smul_mem _ r (sum_mem fun ij hij ↦ nsmul_mem ?_ _)
    have hle := Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦ submoduleLocalTensor R
      (Polynomial.monomialSubmodule R kl.1 ⊓ polarSubmodule R U)
      (Polynomial.monomialSubmodule R kl.2 ⊓ polarSubmodule R U))
      (fun _ _ ↦ zero_le) hij
    exact hle (tmul_mem_submoduleLocalTensor
      ⟨Polynomial.X_pow_mem_monomialSubmodule R ij.1, fun _ _ ↦ trivial⟩
      ⟨Polynomial.X_pow_mem_monomialSubmodule R ij.2, fun _ _ ↦ trivial⟩ trivial)

/-- Specialization of `polynomialLocalityGradedBialgebra` to `ℚ[X]`. -/
theorem polynomialRatLocalityGradedBialgebra :
    let _ : LocalityBialgebra ℚ (Polynomial ℚ) := fullLocalityBialgebra ℚ (Polynomial ℚ)
    LocalityGradedBialgebra ℚ (Polynomial ℚ) (Polynomial.monomialSubmodule ℚ) :=
  polynomialLocalityGradedBialgebra ℚ

/-- Positive witness: `ℚ[X]` with `Polynomial.monomialSubmodule ℚ` is a nontrivial connected
`ℕ`-graded locality Hopf algebra whose Takeuchi locality antipode sends `X ↦ -X`. -/
theorem polynomialRat_connectedGraded_localityHopf_witness :
    let _ : LocalityBialgebra ℚ (Polynomial ℚ) := fullLocalityBialgebra ℚ (Polynomial ℚ)
    let _ : LocalityGradedBialgebra ℚ (Polynomial ℚ) (Polynomial.monomialSubmodule ℚ) :=
      polynomialRatLocalityGradedBialgebra
    Nontrivial (Polynomial ℚ) ∧
      IsConnectedLocalityGradedBialgebra ℚ (Polynomial ℚ) (Polynomial.monomialSubmodule ℚ) ∧
      takeuchiLocalityAntipode ℚ (Polynomial ℚ) (Polynomial.monomialSubmodule ℚ) Polynomial.X =
        -Polynomial.X := by
  let _ : LocalityBialgebra ℚ (Polynomial ℚ) := fullLocalityBialgebra ℚ (Polynomial ℚ)
  let _ : LocalityGradedBialgebra ℚ (Polynomial ℚ) (Polynomial.monomialSubmodule ℚ) :=
    polynomialRatLocalityGradedBialgebra
  have hconn : IsConnectedLocalityGradedCoalgebra ℚ (Polynomial ℚ)
      (Polynomial.monomialSubmodule ℚ) :=
    { ker_counit_eq_pos := by
        ext p
        rw [LinearMap.mem_ker]
        change Coalgebra.counit (R := ℚ) p = 0 ↔ _
        have hcou : Coalgebra.counit (R := ℚ) p = p.coeff 0 := by
          conv_lhs => rw [p.as_sum_support]
          rw [map_sum]
          simp only [Polynomial.counit_monomial]
          by_cases h0 : (0 : ℕ) ∈ p.support
          · rw [Finset.sum_eq_single 0
              (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h).elim)
              (fun h ↦ (h h0).elim)]
            exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
          · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right_iff.mpr fun hb0 ↦ by
                subst hb0; exact (h0 hb).elim),
              Polynomial.notMem_support_iff.mp h0]
        rw [hcou]
        constructor
        · intro hp0
          rw [p.as_sum_support]
          refine sum_mem fun n hn ↦ ?_
          have hn0 : n ≠ 0 := fun h ↦ Polynomial.mem_support_iff.mp hn (h ▸ hp0)
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          exact Submodule.mem_iSup_of_mem k
            (Polynomial.monomial_mem_monomialSubmodule ℚ (k + 1) (p.coeff (k + 1)))
        · intro hp
          have hle : (⨆ n : ℕ, Polynomial.monomialSubmodule ℚ (n + 1)) ≤
              LinearMap.ker (Coalgebra.counit (R := ℚ) (A := Polynomial ℚ)) :=
            iSup_le fun n x hx ↦ by
              rcases (Polynomial.mem_monomialSubmodule_iff (R := ℚ)).mp hx with ⟨r, rfl⟩
              rw [LinearMap.mem_ker, Polynomial.counit_monomial]
              exact ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero n h).elim
          have hker : Coalgebra.counit (R := ℚ) p = 0 := LinearMap.mem_ker.mp (hle hp)
          rwa [hcou] at hker }
  let _ : IsConnectedLocalityGradedBialgebra ℚ (Polynomial ℚ) (Polynomial.monomialSubmodule ℚ) :=
    hconn.isConnectedLocalityGradedBialgebra
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [takeuchiLocalityAntipode_apply_of_mem (Polynomial.monomialSubmodule ℚ)
    (Polynomial.X_mem_monomialSubmodule ℚ)]
  have hcX : LocalityCoalgebra.counit (R := ℚ) (Polynomial.X : Polynomial ℚ) = 0 :=
    Polynomial.counit_X (R := ℚ)
  simp [Finset.sum_range_succ, augEndConvPow_zero, augEnd_apply, hcX]

end Witnesses

end Locality
