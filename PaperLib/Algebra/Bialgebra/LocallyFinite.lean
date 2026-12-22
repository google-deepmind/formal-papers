module

public import PaperLib.Algebra.Bialgebra.Subbialgebra.Hopf
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite
public import TauCeti.GroupTheory.LocallyFinite

/-!
# Locally Finite Monoids, Locally Finite Algebras, and Antipode Rigidity

This module introduces locally finite monoids (`Monoid.IsLocallyFinite`) and locally finite algebras
(`Algebra.IsLocallyFinite`), proves equivalence invariance and the bridge to `Algebra.IsIntegral`,
proves the Kegel–Wehrfritz directed-union theorem and Ikeda's monoid-algebra local finiteness
theorem, establishes the Sweedler–Porst finitely generated subbialgebra exhaustion of bialgebras
over a field, and proves antipode rigidity for finite-dimensional and locally finite subbialgebras
of arbitrary Hopf algebras over a field:

1. **Locally finite monoids (`Monoid.IsLocallyFinite`)**: every finitely generated submonoid is
   finite; equivalence invariance (`Monoid.IsLocallyFinite.of_mulEquiv`,
   `MulEquiv.isLocallyFinite_iff`); equivalence with Layer 2's `TauCeti.Group.IsLocallyFinite` on
   groups; finite positive witness `Multiplicative (ZMod 2)` and infinite cyclic negative witness
   `Multiplicative ℕ`.
2. **Locally finite algebras (`Algebra.IsLocallyFinite`)**: every finitely generated `R`-subalgebra
   is module-finite over `R`; equivalence invariance (`Algebra.IsLocallyFinite.of_algEquiv`,
   `AlgEquiv.isLocallyFinite_iff`), canonical integrality bridge
   (`Algebra.IsLocallyFinite.isIntegral`, `Algebra.IsLocallyFinite.toIsIntegral`,
   `Algebra.IsLocallyFinite.of_isIntegral`, `Algebra.isLocallyFinite_iff_isIntegral`), Noetherian
   sufficient conditions, Kegel–Wehrfritz directed-union characterization over Noetherian
   commutative rings, and Ikeda's theorem `R[M]` is locally finite iff `M` is locally finite (with
   `ℚ[C₂]` and `ℚ[ℕ]` witnesses).
3. **Sweedler–Porst finitely generated subbialgebra exhaustion (`TauCeti.Subbialgebra.fgClosure`)**:
   smallest subcoalgebra `TauCeti.Subcoalgebra.closureFinset K T` containing `T : Finset B` over a
   field `K`, generated finitely generated subbialgebra `fgClosure K T`, monotonicity, directedness,
   exhaustion `⨆ T, fgClosure K T = ⊤`, and finite-dimensionality when `B` is locally finite.
4. **Antipode rigidity (`TauCeti.Subbialgebra.IsHopfSubbialgebra.of_finiteDimensional`,
   `of_isLocallyFinite`, `of_ambient_isLocallyFinite`)**: every finite-dimensional or locally finite
   subbialgebra of a `K`-Hopf algebra `H` is closed under `HopfAlgebra.antipode K` and admits an
   intrinsic two-sided antipode.

## Main declarations

- `Monoid.IsLocallyFinite`, `Monoid.IsLocallyFinite.of_finite`,
  `Monoid.IsLocallyFinite.of_mulEquiv`, `MulEquiv.isLocallyFinite_iff`,
  `Monoid.isLocallyFinite_iff_groupIsLocallyFinite`,
  `Monoid.IsLocallyFinite.of_group`, `Monoid.IsLocallyFinite.toGroupIsLocallyFinite`,
  `Monoid.isLocallyFinite_multiplicative_zmod2`, `Monoid.not_isLocallyFinite_multiplicative_nat`:
  locally finite monoids, equivalence transfer, group bridge, and witnesses.
- `Algebra.IsLocallyFinite`, `Algebra.IsLocallyFinite.of_algEquiv`,
  `AlgEquiv.isLocallyFinite_iff`, `Algebra.IsLocallyFinite.isIntegral`,
  `Algebra.IsLocallyFinite.toIsIntegral`, `Algebra.IsLocallyFinite.of_isIntegral`,
  `Algebra.isLocallyFinite_iff_isIntegral`, `Algebra.IsLocallyFinite.of_isNoetherian`,
  `Algebra.IsLocallyFinite.of_finite`, `Algebra.IsLocallyFinite.exists_directed_iSup_eq_top`,
  `Subalgebra.adjoin_le_of_directed_iSup_eq_top`,
  `Algebra.isLocallyFinite_iff_exists_directed_iSup_finite`: locally finite algebras, equivalence
  transfer, `Algebra.IsIntegral` bridge, and the Kegel–Wehrfritz directed-union characterization.
- `Monoid.isLocallyFinite_of_monoidAlgebra`, `MonoidAlgebra.instIsLocallyFinite`,
  `MonoidAlgebra.isLocallyFinite_iff`, `MonoidAlgebra.isLocallyFinite_rat_zmod2`,
  `MonoidAlgebra.not_isLocallyFinite_rat_nat`: Ikeda's monoid-algebra theorem and witnesses.
- `TauCeti.Subcoalgebra.closureFinset`, `TauCeti.Subbialgebra.fgClosure`,
  `TauCeti.Subbialgebra.fg_toSubalgebra_fgClosure`, `TauCeti.Subbialgebra.iSup_fgClosure_eq_top`,
  `TauCeti.Subbialgebra.instFiniteDimensionalFgClosure`,
  `TauCeti.Subbialgebra.exists_finiteDimensional_subbialgebra_mem`: Sweedler–Porst exhaustion.
- `TauCeti.Subbialgebra.IsHopfSubbialgebra.of_finiteDimensional`,
  `TauCeti.Subbialgebra.AdmitsAntipode.of_finiteDimensional`,
  `TauCeti.Subbialgebra.IsHopfSubbialgebra.of_isLocallyFinite`,
  `TauCeti.Subbialgebra.IsHopfSubbialgebra.of_ambient_isLocallyFinite`: antipode rigidity.
-/

public section

open WithConv
open scoped TensorProduct

/-! ### 1. Locally finite monoids and group bridge -/

section LocallyFiniteMonoid

universe u

/-- A monoid `M` is **locally finite** if every finite subset `s : Set M` generates a finite
submonoid `Submonoid.closure s`. -/
@[mk_iff]
class Monoid.IsLocallyFinite (M : Type u) [Monoid M] : Prop where
  /-- Every finite subset generates a finite submonoid. -/
  finite_closure (s : Set M) (hs : s.Finite) : Finite (Submonoid.closure s)

namespace Monoid.IsLocallyFinite

variable {M : Type u} [Monoid M]

/-- In a locally finite monoid, the submonoid generated by any `Finset` is finite. -/
instance finite_closure_finset [Monoid.IsLocallyFinite M] (s : Finset M) :
    Finite (Submonoid.closure (s : Set M)) :=
  finite_closure _ s.finite_toSet

/-- Every finite monoid is locally finite. -/
instance of_finite [Finite M] : Monoid.IsLocallyFinite M :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- Local finiteness of monoids transfers along a monoid isomorphism `e : M ≃* N`. -/
theorem of_mulEquiv {N : Type*} [Monoid N] [Monoid.IsLocallyFinite M]
    (e : M ≃* N) : Monoid.IsLocallyFinite N where
  finite_closure s hs := by
    have hfin : Finite (Submonoid.closure (e.symm '' s)) :=
      finite_closure (e.symm '' s) (hs.image e.symm)
    have hmap : (Submonoid.closure (e.symm '' s)).map (e : M →* N) = Submonoid.closure s := by
      rw [MonoidHom.map_mclosure]
      change Submonoid.closure (e '' (e.symm '' s)) = Submonoid.closure s
      rw [← Set.image_comp]
      simp
    let φ : Submonoid.closure (e.symm '' s) → Submonoid.closure s := fun x ↦
      ⟨e x.val, hmap ▸ ⟨x.val, x.property, rfl⟩⟩
    have hsurj : Function.Surjective φ := fun y ↦ by
      have hy : y.val ∈ (Submonoid.closure (e.symm '' s)).map (e : M →* N) := hmap.symm ▸ y.property
      obtain ⟨x, hx, hxy⟩ := Submonoid.mem_map.mp hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    exact Finite.of_surjective φ hsurj

end Monoid.IsLocallyFinite

/-- Local finiteness of monoids is invariant under monoid isomorphism `e : M ≃* N`. -/
theorem MulEquiv.isLocallyFinite_iff {M : Type u} {N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) : Monoid.IsLocallyFinite M ↔ Monoid.IsLocallyFinite N :=
  ⟨fun _ ↦ Monoid.IsLocallyFinite.of_mulEquiv e,
    fun _ ↦ Monoid.IsLocallyFinite.of_mulEquiv e.symm⟩

/-- For any group `G`, `Monoid.IsLocallyFinite G` is equivalent to Layer 2's
`TauCeti.Group.IsLocallyFinite G`. -/
theorem Monoid.isLocallyFinite_iff_groupIsLocallyFinite {G : Type u} [Group G] :
    Monoid.IsLocallyFinite G ↔ TauCeti.Group.IsLocallyFinite G := by
  refine ⟨fun hM ↦ ⟨fun s hs ↦ ?_⟩, fun hG ↦ ⟨fun s hs ↦ ?_⟩⟩
  · let t : Set G := s ∪ (·⁻¹) '' s
    have ht : t.Finite := hs.union (hs.image (·⁻¹))
    let N : Submonoid G := Submonoid.closure t
    have hfinN : Finite N := hM.finite_closure t ht
    have hinv : ∀ {x : G}, x ∈ N → x⁻¹ ∈ N := fun {x} hx ↦ by
      refine Submonoid.closure_induction
        (fun g hg ↦ ?_)
        (by rw [inv_one]; exact N.one_mem)
        (fun a b _ _ ha hb ↦ by rw [mul_inv_rev]; exact N.mul_mem hb ha) hx
      rcases hg with hgs | ⟨y, hys, rfl⟩
      · exact Submonoid.subset_closure (Or.inr ⟨g, hgs, rfl⟩)
      · rw [inv_inv]; exact Submonoid.subset_closure (Or.inl hys)
    let H : Subgroup G := { N with inv_mem' := hinv }
    have hle : Subgroup.closure s ≤ H :=
      (Subgroup.closure_le H).mpr fun g hg ↦ Submonoid.subset_closure (Or.inl hg)
    exact Finite.of_injective (fun x : Subgroup.closure s ↦ (⟨x.val, hle x.property⟩ : N))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · have hfin : Finite (Subgroup.closure s) := hG.finite_closure s hs
    have hle : Submonoid.closure s ≤ (Subgroup.closure s).toSubmonoid :=
      Submonoid.closure_le.mpr Subgroup.subset_closure
    exact Finite.of_injective
      (fun x : Submonoid.closure s ↦ (⟨x.val, hle x.property⟩ : Subgroup.closure s))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

namespace Monoid.IsLocallyFinite

/-- Canonical Layer 2→3 typeclass bridge: every locally finite group
(`TauCeti.Group.IsLocallyFinite`) is a locally finite monoid (`Monoid.IsLocallyFinite`). -/
instance of_group {G : Type u} [Group G]
    [TauCeti.Group.IsLocallyFinite G] : Monoid.IsLocallyFinite G :=
  Monoid.isLocallyFinite_iff_groupIsLocallyFinite.mpr inferInstance

/-- One-way projection from `Monoid.IsLocallyFinite` to Layer 2's `TauCeti.Group.IsLocallyFinite`
on groups (declared as a theorem rather than an instance to guarantee zero typeclass search loops
with `Monoid.IsLocallyFinite.of_group`). -/
theorem toGroupIsLocallyFinite {G : Type u} [Group G]
    [Monoid.IsLocallyFinite G] : TauCeti.Group.IsLocallyFinite G :=
  Monoid.isLocallyFinite_iff_groupIsLocallyFinite.mp inferInstance

end Monoid.IsLocallyFinite

/-- Positive `[Nontrivial]` witness: the cyclic group `Multiplicative (ZMod 2)` of order `2` is a
locally finite monoid. -/
theorem Monoid.isLocallyFinite_multiplicative_zmod2 :
    Monoid.IsLocallyFinite (Multiplicative (ZMod 2)) := inferInstance

/-- Negative `[Nontrivial]` witness: the free monoid `Multiplicative ℕ` on one generator is not
locally finite. -/
theorem Monoid.not_isLocallyFinite_multiplicative_nat :
    ¬ Monoid.IsLocallyFinite (Multiplicative ℕ) := by
  intro h
  let s : Set (Multiplicative ℕ) := {Multiplicative.ofAdd 1}
  have hfin : Finite (Submonoid.closure s) := h.finite_closure s (Set.finite_singleton _)
  have hmem : ∀ n : ℕ, Multiplicative.ofAdd n ∈ Submonoid.closure s := fun n ↦ by
    have hpow : (Multiplicative.ofAdd (1 : ℕ)) ^ n = Multiplicative.ofAdd n := by
      rw [← ofAdd_nsmul, smul_eq_mul, mul_one]
    rw [← hpow]
    exact pow_mem (Submonoid.subset_closure (Set.mem_singleton _)) n
  have hinj : Function.Injective (fun n : ℕ ↦ (⟨Multiplicative.ofAdd n, hmem n⟩ :
      Submonoid.closure s)) :=
    fun _ _ hmn ↦ Multiplicative.ofAdd.injective (Subtype.mk.inj hmn)
  exact Infinite.not_finite (Finite.of_injective _ hinj)

end LocallyFiniteMonoid

/-! ### 2. Locally finite algebras, Kegel–Wehrfritz directed unions, and Ikeda's theorem -/

section LocallyFiniteAlgebra

universe u v w

/-- An `R`-algebra `A` over a commutative semiring `R` is **locally finite** if every finite subset
`s : Set A` generates an `R`-subalgebra `Algebra.adjoin R s` that is finitely generated as an
`R`-module (`Module.Finite R (Algebra.adjoin R s)`). -/
@[mk_iff]
class Algebra.IsLocallyFinite (R : Type u) (A : Type v) [CommSemiring R] [Semiring A]
    [Algebra R A] : Prop where
  /-- Every finite subset generates a module-finite `R`-subalgebra. -/
  finite_adjoin (s : Set A) (hs : s.Finite) : Module.Finite R (Algebra.adjoin R s)

namespace Algebra.IsLocallyFinite

section CommSemiring

variable {R : Type u} [CommSemiring R] {A : Type v} [Semiring A] [Algebra R A]

/-- In a locally finite `R`-algebra, the subalgebra generated by any `Finset` is module-finite. -/
instance finite_adjoin_finset [Algebra.IsLocallyFinite R A] (s : Finset A) :
    Module.Finite R (Algebra.adjoin R (s : Set A)) :=
  finite_adjoin _ s.finite_toSet

/-- Every finitely generated `R`-subalgebra of a locally finite `R`-algebra is module-finite. -/
theorem finite_of_fg [Algebra.IsLocallyFinite R A] {B : Subalgebra R A} (hB : B.FG) :
    Module.Finite R B := by
  obtain ⟨s, rfl⟩ := hB
  infer_instance

/-- Over any commutative semiring `R`, every locally finite `R`-algebra `A` is the directed
supremum of a nonempty family of module-finite `R`-subalgebras. -/
theorem exists_directed_iSup_eq_top [Algebra.IsLocallyFinite R A] :
    ∃ (ι : Type v) (_ : Nonempty ι) (B : ι → Subalgebra R A),
      Directed (· ≤ ·) B ∧ (∀ i, Module.Finite R (B i)) ∧ (⨆ i, B i) = ⊤ := by
  classical
  refine ⟨Finset A, ⟨∅⟩, fun s ↦ Algebra.adjoin R (s : Set A),
    fun s₁ s₂ ↦ ⟨s₁ ∪ s₂, Algebra.adjoin_mono (by simp), Algebra.adjoin_mono (by simp)⟩,
    fun s ↦ inferInstance, top_unique ?_⟩
  intro a _
  have hmem : a ∈ Algebra.adjoin R (({a} : Finset A) : Set A) :=
    Algebra.subset_adjoin (by simp)
  have hle : Algebra.adjoin R (({a} : Finset A) : Set A) ≤
      ⨆ s : Finset A, Algebra.adjoin R (s : Set A) :=
    le_iSup (fun s : Finset A ↦ Algebra.adjoin R (s : Set A)) ({a} : Finset A)
  exact hle hmem

/-- Local finiteness of `R`-algebras transfers along an `R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
theorem of_algEquiv {B : Type*} [Semiring B] [Algebra R B] [Algebra.IsLocallyFinite R A]
    (e : A ≃ₐ[R] B) : Algebra.IsLocallyFinite R B where
  finite_adjoin s hs := by
    have hfin : Module.Finite R (Algebra.adjoin R (e.symm '' s)) :=
      finite_adjoin (e.symm '' s) (hs.image e.symm)
    have hmap : (Algebra.adjoin R (e.symm '' s)).map (e : A →ₐ[R] B) = Algebra.adjoin R s := by
      rw [AlgHom.map_adjoin]
      change Algebra.adjoin R (e '' (e.symm '' s)) = Algebra.adjoin R s
      rw [← Set.image_comp]
      simp
    let φ : Algebra.adjoin R (e.symm '' s) →ₗ[R] Algebra.adjoin R s :=
      { toFun := fun x ↦ ⟨e x.val, hmap ▸ ⟨x.val, x.property, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add e x.val y.val)
        map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.val) }
    have hsurj : Function.Surjective φ := fun y ↦ by
      have hy : y.val ∈ (Algebra.adjoin R (e.symm '' s)).map (e : A →ₐ[R] B) :=
          hmap.symm ▸ y.property
      obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.mp hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    exact Module.Finite.of_surjective φ hsurj

end CommSemiring

end Algebra.IsLocallyFinite

/-- Local finiteness of `R`-algebras is invariant under `R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
theorem AlgEquiv.isLocallyFinite_iff {R : Type u} [CommSemiring R] {A : Type v} [Semiring A]
    [Algebra R A] {B : Type*} [Semiring B] [Algebra R B] (e : A ≃ₐ[R] B) :
    Algebra.IsLocallyFinite R A ↔ Algebra.IsLocallyFinite R B :=
  ⟨fun _ ↦ Algebra.IsLocallyFinite.of_algEquiv e,
    fun _ ↦ Algebra.IsLocallyFinite.of_algEquiv e.symm⟩

namespace Algebra.IsLocallyFinite

section CommRing

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- Every element of a locally finite `R`-algebra is integral over `R`. -/
theorem isIntegral [Algebra.IsLocallyFinite R A] (a : A) : IsIntegral R a := by
  have : Module.Finite R (Algebra.adjoin R ({a} : Set A)) :=
    finite_adjoin _ (Set.finite_singleton a)
  exact (isIntegral_algHom_iff (Algebra.adjoin R ({a} : Set A)).val Subtype.val_injective).mpr
    (_root_.IsIntegral.of_finite R
      (⟨a, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin R ({a} : Set A)))

/-- Every locally finite `R`-algebra is integral over `R` (declared as a theorem rather than an
instance to avoid typeclass search loops). -/
theorem toIsIntegral [Algebra.IsLocallyFinite R A] : Algebra.IsIntegral R A :=
  ⟨isIntegral⟩

/-- Every `R`-algebra `A` that is a Noetherian `R`-module is locally finite over `R`. -/
theorem of_isNoetherian [IsNoetherian R A] : Algebra.IsLocallyFinite R A where
  finite_adjoin s _ :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (Subalgebra.toSubmodule (Algebra.adjoin R s)))

/-- Over a Noetherian commutative ring `R`, every module-finite `R`-algebra is locally finite. -/
instance of_finite [IsNoetherianRing R] [Module.Finite R A] : Algebra.IsLocallyFinite R A :=
  have : IsNoetherian R A := isNoetherian_of_isNoetherianRing_of_finite R A
  of_isNoetherian

/-- Over a Noetherian commutative ring `R`, `Algebra.IsLocallyFinite` descends along any injective
`R`-algebra homomorphism `f : B →ₐ[R] A`. -/
theorem of_injective [IsNoetherianRing R] {B : Type w} [Ring B] [Algebra R B]
    [Algebra.IsLocallyFinite R A] (f : B →ₐ[R] A) (hf : Function.Injective f) :
    Algebra.IsLocallyFinite R B where
  finite_adjoin s hs := by
    let T : Subalgebra R A := Algebra.adjoin R (f '' s)
    have hT : Module.Finite R T := finite_adjoin (f '' s) (hs.image f)
    have hNoeth : IsNoetherian R T := isNoetherian_of_isNoetherianRing_of_finite R T
    have hmap : (Algebra.adjoin R s).map f = T := AlgHom.map_adjoin f s
    let g : Algebra.adjoin R s →ₗ[R] T :=
      { toFun := fun x ↦ ⟨f x.val, hmap ▸ ⟨x.val, x.property, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add f x.val y.val)
        map_smul' := fun r x ↦ Subtype.ext (map_smul f r x.val) }
    have hginj : Function.Injective g := fun x y hxy ↦
      Subtype.ext (hf (Subtype.mk.inj hxy))
    exact Module.Finite.of_injective g hginj

/-- Over a Noetherian commutative ring `R`, every `R`-subalgebra of a locally finite `R`-algebra is
locally finite. -/
instance instSubalgebra [IsNoetherianRing R] [Algebra.IsLocallyFinite R A] (S : Subalgebra R A) :
    Algebra.IsLocallyFinite R S :=
  of_injective S.val Subtype.val_injective

end CommRing

section IntegralBridge

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]

/-- Every integral commutative `R`-algebra is locally finite over `R` (declared as a theorem rather
than an instance to avoid typeclass search loops). -/
theorem of_isIntegral [Algebra.IsIntegral R A] : Algebra.IsLocallyFinite R A where
  finite_adjoin _ hs :=
    Algebra.finite_adjoin_of_finite_of_isIntegral hs fun x _ ↦ Algebra.IsIntegral.isIntegral x

end IntegralBridge

end Algebra.IsLocallyFinite

/-- A commutative `R`-algebra `A` is locally finite over `R` if and only if `A` is integral over
`R`. -/
theorem Algebra.isLocallyFinite_iff_isIntegral {R : Type u} [CommRing R] {A : Type v} [CommRing A]
    [Algebra R A] : Algebra.IsLocallyFinite R A ↔ Algebra.IsIntegral R A :=
  ⟨fun _ ↦ Algebra.IsLocallyFinite.toIsIntegral, fun _ ↦ Algebra.IsLocallyFinite.of_isIntegral⟩

/-- In any nonempty directed family `B : ι → Subalgebra R A` whose supremum is `⊤`, every finitely
generated subalgebra `Algebra.adjoin R s` (`s.Finite`) is contained in a single member `B i`. -/
theorem Subalgebra.adjoin_le_of_directed_iSup_eq_top {R : Type u} [CommSemiring R]
    {A : Type v} [Semiring A] [Algebra R A] {ι : Sort w} [Nonempty ι]
    {B : ι → Subalgebra R A} (hdir : Directed (· ≤ ·) B) (htop : ⨆ i, B i = ⊤)
    {s : Set A} (hs : s.Finite) :
    ∃ i : ι, Algebra.adjoin R s ≤ B i := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let U : Subalgebra R A :=
    { carrier := ⋃ i, (B i : Set A)
      mul_mem' := fun {x y} hx hy ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        obtain ⟨k, hik, hjk⟩ := hdir i j
        exact Set.mem_iUnion.mpr ⟨k, (B k).mul_mem (hik hi) (hjk hj)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨i₀, (B i₀).one_mem⟩
      add_mem' := fun {x y} hx hy ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        obtain ⟨k, hik, hjk⟩ := hdir i j
        exact Set.mem_iUnion.mpr ⟨k, (B k).add_mem (hik hi) (hjk hj)⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨i₀, (B i₀).zero_mem⟩
      algebraMap_mem' := fun r ↦ Set.mem_iUnion.mpr ⟨i₀, (B i₀).algebraMap_mem r⟩ }
  have hUtop : ⊤ ≤ U := htop ▸ iSup_le fun i _ hx ↦ Set.mem_iUnion.mpr ⟨i, hx⟩
  have hfin : ∀ t : Finset A, ∃ i : ι, (t : Set A) ⊆ B i := fun t ↦ by
    induction t using Finset.induction with
    | empty => exact ⟨i₀, by simp⟩
    | insert a t' _ ih =>
      obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp (hUtop (Algebra.mem_top : a ∈ (⊤ : Subalgebra R A)))
      obtain ⟨i₂, hi₂⟩ := ih
      obtain ⟨k, hk₁, hk₂⟩ := hdir i₁ i₂
      refine ⟨k, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hk₁ hi₁, hi₂.trans hk₂⟩
  obtain ⟨i, hi⟩ := hfin hs.toFinset
  rw [Set.Finite.coe_toFinset] at hi
  exact ⟨i, Algebra.adjoin_le hi⟩

/-- **Kegel–Wehrfritz directed-union theorem**: over a Noetherian commutative ring `R`, an
`R`-algebra `A` is locally finite over `R` if and only if `A` is the directed supremum of a
nonempty family of module-finite `R`-subalgebras. -/
theorem Algebra.isLocallyFinite_iff_exists_directed_iSup_finite {R : Type u} [CommRing R]
    [IsNoetherianRing R] {A : Type v} [Ring A] [Algebra R A] :
    Algebra.IsLocallyFinite R A ↔
      ∃ (ι : Type v) (_ : Nonempty ι) (B : ι → Subalgebra R A),
        Directed (· ≤ ·) B ∧ (∀ i, Module.Finite R (B i)) ∧ (⨆ i, B i) = ⊤ := by
  refine ⟨fun _ ↦ Algebra.IsLocallyFinite.exists_directed_iSup_eq_top, ?_⟩
  rintro ⟨ι, hne, B, hdir, hfin, htop⟩
  refine ⟨fun s hs ↦ ?_⟩
  obtain ⟨i, hi⟩ := Subalgebra.adjoin_le_of_directed_iSup_eq_top hdir htop hs
  have hBfin : Module.Finite R (B i) := hfin i
  have hNoeth : IsNoetherian R (B i) := isNoetherian_of_isNoetherianRing_of_finite R (B i)
  let f : Algebra.adjoin R s →ₗ[R] B i :=
    Submodule.inclusion (show Subalgebra.toSubmodule (Algebra.adjoin R s) ≤
      Subalgebra.toSubmodule (B i) from hi)
  exact Module.Finite.of_injective f (Submodule.inclusion_injective _)

/-- **Ikeda's theorem (forward direction)**: over any nontrivial commutative semiring `R`, if
`MonoidAlgebra R M` is locally finite over `R`, then `M` is a locally finite monoid. -/
theorem Monoid.isLocallyFinite_of_monoidAlgebra (R : Type u) [CommSemiring R] [Nontrivial R]
    {M : Type v} [Monoid M] [Algebra.IsLocallyFinite R (MonoidAlgebra R M)] :
    Monoid.IsLocallyFinite M where
  finite_closure T hT := by
    classical
    let s : Set (MonoidAlgebra R M) := (fun m : M ↦ MonoidAlgebra.single m (1 : R)) '' T
    let A : Subalgebra R (MonoidAlgebra R M) := Algebra.adjoin R s
    have hAfin : Module.Finite R A := Algebra.IsLocallyFinite.finite_adjoin s (hT.image _)
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := A)
    let U : Finset M := G.biUnion fun g ↦ (g.val : MonoidAlgebra R M).coeff.support
    have hsupp : ∀ p ∈ A, p.coeff.support ⊆ U := fun p hp ↦ by
      have hp' : (⟨p, hp⟩ : A) ∈ Submodule.span R (G : Set A) := by rw [hG]; trivial
      have hsub : ∀ q : A, q ∈ Submodule.span R (G : Set A) → q.val.coeff.support ⊆ U :=
        fun q hq ↦ by
          refine Submodule.span_induction (p := fun q _ ↦ q.val.coeff.support ⊆ U)
            (fun g hg m hm ↦ Finset.mem_biUnion.mpr ⟨g, hg, hm⟩)
            (by simp)
            (fun x y _ _ hx hy m hm ↦ by
              change m ∈ (x.val + y.val).coeff.support at hm
              rw [MonoidAlgebra.coeff_add] at hm
              rcases Finset.mem_union.mp (Finsupp.support_add hm) with hmx | hmy
              · exact hx hmx
              · exact hy hmy)
            (fun r x _ hx m hm ↦ by
              change m ∈ (r • x.val).coeff.support at hm
              rw [MonoidAlgebra.coeff_smul] at hm
              exact hx (Finsupp.support_smul hm)) hq
      exact hsub ⟨p, hp⟩ hp'
    have hmemA : ∀ m ∈ Submonoid.closure T, MonoidAlgebra.single m (1 : R) ∈ A := fun m hm ↦ by
      refine Submonoid.closure_induction
        (fun x hx ↦ Algebra.subset_adjoin ⟨x, hx, rfl⟩)
        (by rw [← MonoidAlgebra.one_def]; exact A.one_mem)
        (fun x y _ _ hx hy ↦ by
          have hmul : MonoidAlgebra.single (x * y) (1 : R) =
              MonoidAlgebra.single x (1 : R) * MonoidAlgebra.single y (1 : R) := by
            rw [MonoidAlgebra.single_mul_single, one_mul]
          rw [hmul]; exact A.mul_mem hx hy) hm
    have hsubU : (Submonoid.closure T : Set M) ⊆ (U : Set M) := fun m hm ↦ by
      apply hsupp _ (hmemA m hm)
      rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_single]
      exact ⟨rfl, one_ne_zero⟩
    exact (U.finite_toSet.subset hsubU).to_subtype

namespace MonoidAlgebra

/-- **Ikeda's theorem (converse)**: over any Noetherian commutative ring `R`, the monoid algebra
`MonoidAlgebra R M` of a locally finite monoid `M` is locally finite over `R`. -/
instance instIsLocallyFinite {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type v} [Monoid M] [Monoid.IsLocallyFinite M] :
    Algebra.IsLocallyFinite R (MonoidAlgebra R M) := by
  classical
  rw [Algebra.isLocallyFinite_iff_exists_directed_iSup_finite]
  let B : ULift.{u} (Finset M) → Subalgebra R (MonoidAlgebra R M) := fun T ↦
    (MonoidAlgebra.mapDomainAlgHom R R (Submonoid.closure (T.down : Set M)).subtype).range
  have hdir : Directed (· ≤ ·) B := fun T₁ T₂ ↦ by
    refine ⟨ULift.up (T₁.down ∪ T₂.down), ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      have hle : Submonoid.closure (T₁.down : Set M) ≤
          Submonoid.closure (↑(T₁.down ∪ T₂.down) : Set M) :=
        Submonoid.closure_mono (by simp)
      refine ⟨MonoidAlgebra.mapDomainAlgHom R R (Submonoid.inclusion hle) p, ?_⟩
      have hcomp := MonoidAlgebra.mapDomainAlgHom_comp (R := R) (A := R) (Submonoid.inclusion hle)
        (Submonoid.closure (↑(T₁.down ∪ T₂.down) : Set M)).subtype
      exact (AlgHom.congr_fun hcomp p).symm
    · rintro _ ⟨p, rfl⟩
      have hle : Submonoid.closure (T₂.down : Set M) ≤
          Submonoid.closure (↑(T₁.down ∪ T₂.down) : Set M) :=
        Submonoid.closure_mono (by simp)
      refine ⟨MonoidAlgebra.mapDomainAlgHom R R (Submonoid.inclusion hle) p, ?_⟩
      have hcomp := MonoidAlgebra.mapDomainAlgHom_comp (R := R) (A := R) (Submonoid.inclusion hle)
        (Submonoid.closure (↑(T₁.down ∪ T₂.down) : Set M)).subtype
      exact (AlgHom.congr_fun hcomp p).symm
  have hfin : ∀ T : ULift.{u} (Finset M), Module.Finite R (B T) := fun T ↦ by
    let N := Submonoid.closure (T.down : Set M)
    have : Fintype N := Fintype.ofFinite N
    have hdom : Module.Finite R (MonoidAlgebra R N) := by
      refine Module.finite_def.mpr (Submodule.fg_def.mpr ?_)
      refine ⟨Set.range (fun n : N ↦ MonoidAlgebra.single n (1 : R)), Set.finite_range _, ?_⟩
      rw [eq_top_iff]
      intro p _
      rw [← MonoidAlgebra.sum_coeff_single p, Finsupp.sum]
      refine Submodule.sum_mem _ fun n _ ↦ ?_
      have hsm : MonoidAlgebra.single n (p.coeff n) =
          p.coeff n • MonoidAlgebra.single n (1 : R) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    let φ := (MonoidAlgebra.mapDomainAlgHom R R N.subtype).rangeRestrict
    exact Module.Finite.of_surjective φ.toLinearMap
      (AlgHom.rangeRestrict_surjective (MonoidAlgebra.mapDomainAlgHom R R N.subtype))
  have htop : (⨆ T : ULift.{u} (Finset M), B T) = ⊤ := top_unique fun p _ ↦ by
    let T : ULift.{u} (Finset M) := ULift.up p.coeff.support
    let N := Submonoid.closure (T.down : Set M)
    have hpB : p ∈ B T := by
      rw [← MonoidAlgebra.sum_coeff_single p, Finsupp.sum]
      refine (B T).sum_mem fun m hm ↦ ?_
      have hmN : m ∈ N := Submonoid.subset_closure hm
      refine ⟨MonoidAlgebra.single ⟨m, hmN⟩ (p.coeff m), ?_⟩
      simp [MonoidAlgebra.mapDomainAlgHom]
    have hle : B T ≤ ⨆ S : ULift.{u} (Finset M), B S := le_iSup B T
    exact hle hpB
  exact ⟨ULift.{u} (Finset M), ⟨ULift.up ∅⟩, B, hdir, hfin, htop⟩

/-- **Ikeda's theorem**: over any nontrivial Noetherian commutative ring `R`, `MonoidAlgebra R M`
is locally finite over `R` if and only if `M` is a locally finite monoid. -/
theorem isLocallyFinite_iff {R : Type u} [CommRing R] [IsNoetherianRing R]
    [Nontrivial R] {M : Type v} [Monoid M] :
    Algebra.IsLocallyFinite R (MonoidAlgebra R M) ↔ Monoid.IsLocallyFinite M :=
  ⟨fun _ ↦ Monoid.isLocallyFinite_of_monoidAlgebra R, fun _ ↦ inferInstance⟩

/-- Positive `[Nontrivial]` witness: `MonoidAlgebra ℚ (Multiplicative (ZMod 2))` is locally finite
over `ℚ`. -/
theorem isLocallyFinite_rat_zmod2 :
    Algebra.IsLocallyFinite ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := inferInstance

/-- Negative `[Nontrivial]` witness: `MonoidAlgebra ℚ (Multiplicative ℕ)` (`≅ ℚ[t]`) is not locally
finite over `ℚ`. -/
theorem not_isLocallyFinite_rat_nat :
    ¬ Algebra.IsLocallyFinite ℚ (MonoidAlgebra ℚ (Multiplicative ℕ)) := by
  rw [MonoidAlgebra.isLocallyFinite_iff]
  exact Monoid.not_isLocallyFinite_multiplicative_nat

end MonoidAlgebra

end LocallyFiniteAlgebra

/-! ### 3. Sweedler–Porst finitely generated subbialgebra exhaustion -/

section SweedlerPorstExhaustion

universe u v

namespace TauCeti.Subcoalgebra

variable (K : Type u) [Field K] {B : Type v} [Ring B] [Bialgebra K B]

/-- Smallest subcoalgebra `D(T)` of a `K`-bialgebra `B` containing a finite subset `T : Finset B`.
-/
noncomputable def closureFinset (T : Finset B) : Subcoalgebra K B :=
  sInf {D : Subcoalgebra K B | (T : Set B) ⊆ D}

/-- Definitional unfolding of `Subcoalgebra.closureFinset`. -/
theorem closureFinset_def (T : Finset B) :
    closureFinset K T = sInf {D : Subcoalgebra K B | (T : Set B) ⊆ D} := (rfl)

/-- `closureFinset K T` contains `T`. -/
theorem subset_closureFinset (T : Finset B) : (T : Set B) ⊆ (closureFinset K T : Set B) := by
  intro b hb
  rw [SetLike.mem_coe, ← mem_toSubmodule, closureFinset_def, sInf_toSubmodule, Submodule.mem_iInf]
  exact fun D ↦ D.property hb

/-- Universal minimality of `Subcoalgebra.closureFinset`. -/
@[simp, grind =]
theorem closureFinset_le_iff {T : Finset B} {D : Subcoalgebra K B} :
    closureFinset K T ≤ D ↔ (T : Set B) ⊆ D :=
  ⟨fun h ↦ (subset_closureFinset K T).trans h, fun hD ↦ sInf_le hD⟩

/-- `Subcoalgebra.closureFinset` is monotone in `T`. -/
theorem closureFinset_mono : Monotone (closureFinset K (B := B)) :=
  fun _ _ h ↦ (closureFinset_le_iff K).mpr
    ((Finset.coe_subset.mpr h).trans (subset_closureFinset K _))

/-- By Sweedler's Fundamental Theorem of Coalgebras, `(closureFinset K T).toSubmodule` is
finite-dimensional over `K`. -/
instance instFiniteDimensionalToSubmoduleClosureFinset (T : Finset B) :
    FiniteDimensional K (closureFinset K T).toSubmodule := by
  obtain ⟨D, hDfin, hTD⟩ :=
    exists_finiteDimensional_subcoalgebra_of_setFinite (k := K) (C := B) (T : Set B) T.finite_toSet
  have hle : (closureFinset K T).toSubmodule ≤ D.toSubmodule :=
    toSubmodule_le_toSubmodule.mpr ((closureFinset_le_iff K).mpr hTD)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- `closureFinset K T` is module-finite over `K`. -/
instance instModuleFiniteClosureFinset (T : Finset B) :
    Module.Finite K (closureFinset K T) := by
  let e : (closureFinset K T).toSubmodule ≃ₗ[K] closureFinset K T :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Module.Finite.equiv e

end TauCeti.Subcoalgebra

namespace TauCeti.Subbialgebra

variable (K : Type u) [Field K] {B : Type v} [Ring B] [Bialgebra K B]

/-- **Sweedler–Porst finitely generated subbialgebra** `B(T) = ⟨D(T)⟩_alg` generated by the
finite-dimensional subcoalgebra `Subcoalgebra.closureFinset K T` of `T : Finset B`. -/
noncomputable def fgClosure (T : Finset B) : Subbialgebra K B :=
  adjoin (Subcoalgebra.closureFinset K T)

/-- Definitional unfolding of `Subbialgebra.fgClosure`. -/
theorem fgClosure_def (T : Finset B) :
    fgClosure K T = adjoin (Subcoalgebra.closureFinset K T) := (rfl)

/-- The underlying `K`-subalgebra of `fgClosure K T` is generated by `closureFinset K T`. -/
@[simp, grind =]
theorem toSubalgebra_fgClosure (T : Finset B) :
    (fgClosure K T).toSubalgebra = Algebra.adjoin K (Subcoalgebra.closureFinset K T : Set B) :=
  toSubalgebra_adjoin (Subcoalgebra.closureFinset K T)

/-- Every finite subset `T : Finset B` is contained in `fgClosure K T`. -/
theorem subset_fgClosure (T : Finset B) : (T : Set B) ⊆ (fgClosure K T : Set B) :=
  (Subcoalgebra.subset_closureFinset K T).trans (subset_adjoin _)

/-- The underlying `K`-subalgebra `(fgClosure K T).toSubalgebra` is finitely generated as a
`K`-algebra (`Subalgebra.FG`). -/
theorem fg_toSubalgebra_fgClosure (T : Finset B) : (fgClosure K T).toSubalgebra.FG := by
  have htop_fg : (⊤ : Submodule K (Subcoalgebra.closureFinset K T).toSubmodule).FG :=
    Module.Finite.fg_top
  have hfg : (Subcoalgebra.closureFinset K T).toSubmodule.FG := by
    simpa only [Submodule.map_top, Submodule.range_subtype] using
      htop_fg.map (Subcoalgebra.closureFinset K T).toSubmodule.subtype
  obtain ⟨G, hG⟩ := hfg
  refine ⟨G, le_antisymm ?_ ?_⟩
  · rw [toSubalgebra_fgClosure]
    refine Algebra.adjoin_mono ?_
    change (G : Set B) ⊆ ((Subcoalgebra.closureFinset K T).toSubmodule : Set B)
    rw [← hG]
    exact Submodule.subset_span
  · rw [toSubalgebra_fgClosure]
    refine Algebra.adjoin_le ?_
    change ((Subcoalgebra.closureFinset K T).toSubmodule : Set B) ⊆
      (Subalgebra.toSubmodule (Algebra.adjoin K (G : Set B)) : Set B)
    rw [← hG]
    exact Submodule.span_le.mpr Algebra.subset_adjoin

/-- `fgClosure K T` is a finitely generated `K`-algebra (`Algebra.FiniteType K (fgClosure K T)`). -/
instance instFiniteTypeFgClosure (T : Finset B) : Algebra.FiniteType K (fgClosure K T) := by
  classical
  obtain ⟨G, hG⟩ := fg_toSubalgebra_fgClosure K T
  have hsub : (G : Set B) ⊆ (fgClosure K T : Set B) := by
    rw [← coe_toSubalgebra, ← hG]
    exact Algebra.subset_adjoin
  let G' : Finset (fgClosure K T) := G.attach.map
    ⟨fun x ↦ ⟨x.val, hsub x.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  refine ⟨⟨G', eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hx : (x : B) ∈ Algebra.adjoin K (G : Set B) := by rw [hG]; exact x.property
  have hmap : (Algebra.adjoin K (G' : Set (fgClosure K T))).map (fgClosure K T).val =
      Algebra.adjoin K (G : Set B) := by
    rw [AlgHom.map_adjoin]
    congr 1
    ext b
    simp only [G', Finset.coe_map, Finset.coe_attach, Set.image_image,
      Set.mem_image, Set.mem_univ, true_and, val_apply]
    exact ⟨fun ⟨a, hab⟩ ↦ hab ▸ a.property, fun hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.mp (hmap ▸ hx)
  rw [val_apply] at hyx
  have hxy : y = x := Subtype.ext hyx
  exact hxy ▸ hy

/-- `Subbialgebra.fgClosure` is monotone in `T`. -/
theorem fgClosure_mono : Monotone (fgClosure K (B := B)) := fun T₁ T₂ h ↦ by
  rw [← toSubalgebra_le_toSubalgebra, toSubalgebra_fgClosure, toSubalgebra_fgClosure]
  exact Algebra.adjoin_mono (Subcoalgebra.closureFinset_mono K h)

/-- The family `T ↦ fgClosure K T` is directed under inclusion. -/
theorem directed_fgClosure : Directed (· ≤ ·) (fgClosure K (B := B)) := by
  classical
  exact fun T₁ T₂ ↦ ⟨T₁ ∪ T₂, fgClosure_mono K Finset.subset_union_left,
    fgClosure_mono K Finset.subset_union_right⟩

/-- Exhaustion in the complete lattice of subbialgebras: `⨆ T : Finset B, fgClosure K T = ⊤`. -/
theorem iSup_fgClosure_eq_top : (⨆ T : Finset B, fgClosure K T) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← toSubalgebra_le_toSubalgebra, toSubalgebra_top, toSubalgebra_iSup]
  intro b _
  have hb : b ∈ (fgClosure K ({b} : Finset B)).toSubalgebra :=
    subset_fgClosure K ({b} : Finset B) (Finset.mem_singleton_self b)
  exact (le_iSup (fun T : Finset B ↦ (fgClosure K T).toSubalgebra) ({b} : Finset B)) hb

/-- Exhaustion as `K`-vector subspaces: the sum of `(fgClosure K T)` over `T : Finset B` is `⊤`. -/
theorem iSup_toSubmodule_fgClosure_eq_top :
    (⨆ T : Finset B, Subalgebra.toSubmodule (fgClosure K T).toSubalgebra) = ⊤ := by
  refine eq_top_iff.mpr fun b _ ↦ ?_
  have hb : b ∈ Subalgebra.toSubmodule (fgClosure K ({b} : Finset B)).toSubalgebra :=
    subset_fgClosure K ({b} : Finset B) (Finset.mem_singleton_self b)
  exact (le_iSup (fun T : Finset B ↦ Subalgebra.toSubmodule (fgClosure K T).toSubalgebra)
    ({b} : Finset B)) hb

/-- Whenever `B` is a locally finite `K`-algebra, every `fgClosure K T` is finite-dimensional over
`K`. -/
instance instFiniteDimensionalFgClosure [Algebra.IsLocallyFinite K B] (T : Finset B) :
    FiniteDimensional K (fgClosure K T) := by
  have hfin : Module.Finite K (fgClosure K T).toSubalgebra :=
    Algebra.IsLocallyFinite.finite_of_fg (fg_toSubalgebra_fgClosure K T)
  let e : (fgClosure K T).toSubalgebra ≃ₗ[K] fgClosure K T :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Module.Finite.equiv e

/-- Every element `b` of a locally finite `K`-bialgebra `B` belongs to a finite-dimensional
subbialgebra (`fgClosure K {b}`). -/
theorem exists_finiteDimensional_subbialgebra_mem [Algebra.IsLocallyFinite K B] (b : B) :
    ∃ S : Subbialgebra K B, FiniteDimensional K S ∧ b ∈ S :=
  ⟨fgClosure K {b}, inferInstance, subset_fgClosure K {b} (Finset.mem_singleton_self b)⟩

end TauCeti.Subbialgebra

end SweedlerPorstExhaustion

/-! ### 4. Antipode rigidity of finite-dimensional and locally finite subbialgebras -/

section AntipodeRigidity

universe u v

namespace TauCeti.Subbialgebra

variable {K : Type u} [Field K] {H : Type v} [Ring H] [HopfAlgebra K H]

/-- Every bundled subbialgebra of a locally finite `K`-bialgebra is locally finite over `K`. -/
instance instIsLocallyFinite {B : Type v} [Ring B] [Bialgebra K B] [Algebra.IsLocallyFinite K B]
    (S : Subbialgebra K B) : Algebra.IsLocallyFinite K S :=
  Algebra.IsLocallyFinite.of_injective S.val
    (fun _ _ h ↦ Subtype.ext (by simpa only [val_apply] using h))

/-- **Antipode rigidity of finite-dimensional subbialgebras**: every finite-dimensional
subbialgebra `S` of an arbitrary `K`-Hopf algebra `H` is closed under `HopfAlgebra.antipode K`
(`S.IsHopfSubbialgebra`). -/
theorem IsHopfSubbialgebra.of_finiteDimensional (S : Subbialgebra K H) [FiniteDimensional K S] :
    S.IsHopfSubbialgebra := by
  let L : (S →ₗ[K] S) →ₗ[K] (S →ₗ[K] S) :=
    { toFun := fun g ↦ (toConv (LinearMap.id : S →ₗ[K] S) * toConv g).ofConv
      map_add' := fun g₁ g₂ ↦ by
        change (toConv (LinearMap.id : S →ₗ[K] S) * (toConv g₁ + toConv g₂)).ofConv = _
        rw [mul_add]; rfl
      map_smul' := fun r g ↦ by
        ext x
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.convMul_apply]
        have hmap : TensorProduct.map (LinearMap.id : S →ₗ[K] S) (r • g) =
            r • TensorProduct.map (LinearMap.id : S →ₗ[K] S) g := by ext a b; simp
        rw [hmap, LinearMap.smul_apply, map_smul] }
  have hcoalg_eq : (S.subtypeBialgHom.toCoalgHom : S →ₗ[K] H) = S.val.toLinearMap := by
    ext y; exact (S.subtypeBialgHom_apply y).trans (S.val_apply y).symm
  have hleft : toConv ((HopfAlgebra.antipode K (A := H)).comp S.val.toLinearMap) *
      toConv S.val.toLinearMap = 1 := by
    have hR := LinearMap.convMul_comp_coalgHom_distrib
      (toConv (HopfAlgebra.antipode K (A := H))) (toConv LinearMap.id)
      S.subtypeBialgHom.toCoalgHom
    rw [LinearMap.antipode_mul_id] at hR
    apply WithConv.ext; ext x
    have hx := LinearMap.congr_fun hR.symm x
    rw [CoalgHom.toLinearMap_eq_ofClass, hcoalg_eq] at hx
    simpa [LinearMap.convOne_apply] using hx
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun g hg ↦ by
    have hmul0 : toConv (LinearMap.id : S →ₗ[K] S) * toConv g = 0 := WithConv.ext hg
    have hpost : toConv S.val.toLinearMap * toConv (S.val.toLinearMap.comp g) = 0 := by
      have hd := LinearMap.algHom_comp_convMul_distrib S.val
        (toConv (LinearMap.id : S →ₗ[K] S)) (toConv g)
      rw [hmul0] at hd
      apply WithConv.ext; ext x
      have hx := LinearMap.congr_fun hd.symm x
      simpa using hx
    have hvg0 : toConv (S.val.toLinearMap.comp g) = 0 :=
      calc toConv (S.val.toLinearMap.comp g)
          = 1 * toConv (S.val.toLinearMap.comp g) := (one_mul _).symm
        _ = (toConv ((HopfAlgebra.antipode K).comp S.val.toLinearMap) *
              toConv S.val.toLinearMap) * toConv (S.val.toLinearMap.comp g) := by rw [hleft]
        _ = toConv ((HopfAlgebra.antipode K).comp S.val.toLinearMap) *
              (toConv S.val.toLinearMap * toConv (S.val.toLinearMap.comp g)) := mul_assoc _ _ _
        _ = 0 := by rw [hpost, mul_zero]
    ext x
    have hx0 := LinearMap.congr_fun (congrArg ofConv hvg0) x
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, val_apply, ofConv_zero,
      LinearMap.zero_apply, ZeroMemClass.coe_zero] using hx0
  have hsurj : Function.Surjective L := LinearMap.surjective_of_injective hinj
  obtain ⟨τ, hτ⟩ := hsurj (1 : WithConv (S →ₗ[K] S)).ofConv
  have hid_tau : toConv (LinearMap.id : S →ₗ[K] S) * toConv τ = 1 := WithConv.ext hτ
  have hright : toConv S.val.toLinearMap * toConv (S.val.toLinearMap.comp τ) = 1 := by
    have hd := LinearMap.algHom_comp_convMul_distrib S.val
      (toConv (LinearMap.id : S →ₗ[K] S)) (toConv τ)
    rw [hid_tau] at hd
    apply WithConv.ext; ext x
    have hx := LinearMap.congr_fun hd.symm x
    simpa [LinearMap.convOne_apply] using hx
  have heq : toConv ((HopfAlgebra.antipode K (A := H)).comp S.val.toLinearMap) =
      toConv (S.val.toLinearMap.comp τ) :=
    left_inv_eq_right_inv hleft hright
  rw [S.isHopfSubbialgebra_iff]
  intro x hx
  have hx' := LinearMap.congr_fun (congrArg ofConv heq) ⟨x, hx⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, val_apply] at hx'
  rw [hx']
  exact (τ ⟨x, hx⟩).property

/-- Every finite-dimensional subbialgebra `S` of a `K`-Hopf algebra `H` admits an intrinsic
two-sided antipode. -/
theorem AdmitsAntipode.of_finiteDimensional (S : Subbialgebra K H) [FiniteDimensional K S] :
    S.AdmitsAntipode :=
  (S.admitsAntipode_iff_isHopfSubbialgebra).mpr (IsHopfSubbialgebra.of_finiteDimensional S)

/-- **Antipode rigidity of locally finite subbialgebras**: every subbialgebra `S` of a `K`-Hopf
algebra `H` that is locally finite as a `K`-algebra is a Hopf subbialgebra of `H`. -/
theorem IsHopfSubbialgebra.of_isLocallyFinite (S : Subbialgebra K H) [Algebra.IsLocallyFinite K S] :
    S.IsHopfSubbialgebra := by
  rw [S.isHopfSubbialgebra_iff]
  intro x hx
  let xS : S := ⟨x, hx⟩
  let S₀ : Subbialgebra K S := fgClosure K {xS}
  let T : Subbialgebra K H := S₀.map S.subtypeBialgHom
  have hfinT : FiniteDimensional K T := by
    let φ : S₀ →ₗ[K] T :=
      { toFun := fun y ↦ ⟨S.subtypeBialgHom y.val, mem_map.mpr ⟨y.val, y.property, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (map_add S.subtypeBialgHom a.val b.val)
        map_smul' := fun r a ↦ Subtype.ext (map_smul S.subtypeBialgHom r a.val) }
    have hφsurj : Function.Surjective φ := fun z ↦ by
      obtain ⟨y, hy, hyz⟩ := mem_map.mp z.property
      exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩
    exact Module.Finite.of_surjective φ hφsurj
  have hTHopf : T.IsHopfSubbialgebra := IsHopfSubbialgebra.of_finiteDimensional T
  have hxT : x ∈ T :=
    mem_map.mpr ⟨xS, subset_fgClosure K {xS} (Finset.mem_singleton_self xS),
      S.subtypeBialgHom_apply xS⟩
  have hTS : T ≤ S := fun _ ha ↦ by
    obtain ⟨y, _, rfl⟩ := mem_map.mp ha
    rw [S.subtypeBialgHom_apply]
    exact y.property
  exact hTS ((T.isHopfSubbialgebra_iff.mp hTHopf) hxT)

/-- Every locally finite subbialgebra `S` of a `K`-Hopf algebra `H` admits an intrinsic two-sided
antipode. -/
theorem AdmitsAntipode.of_isLocallyFinite (S : Subbialgebra K H) [Algebra.IsLocallyFinite K S] :
    S.AdmitsAntipode :=
  (S.admitsAntipode_iff_isHopfSubbialgebra).mpr (IsHopfSubbialgebra.of_isLocallyFinite S)

/-- If the ambient `K`-Hopf algebra `H` is locally finite as a `K`-algebra, then **every**
subbialgebra `S` of `H` is a Hopf subbialgebra of `H`. -/
theorem IsHopfSubbialgebra.of_ambient_isLocallyFinite [Algebra.IsLocallyFinite K H]
    (S : Subbialgebra K H) : S.IsHopfSubbialgebra :=
  IsHopfSubbialgebra.of_isLocallyFinite S

end TauCeti.Subbialgebra

end AntipodeRigidity
