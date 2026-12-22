module

public import Mathlib.LinearAlgebra.Multilinear.Curry
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.LinearAlgebra.Multilinear.Quotient

/-!
# Slot Radicals, Slotwise Nondegeneracy, and Conormal Quotient Descent for Multilinear Maps

Given a semiring `R`, an index type `ι`, a family of left `R`-modules `M : ι → Type*`, and a left
`R`-module `N`, each coordinate `i : ι` of an `R`-multilinear map `f : (Π i, M i) →ₘₗ[R] N`
possesses an independent **slot radical** submodule `f.slotRadical i : Submodule R (M i)` consisting
of all vectors in `M i` that annihilate `f` regardless of the remaining arguments. Unlike
alternating maps on a constant module, distinct slots of a general multilinear map can have
distinct radicals even when all domain factors coincide.

* `MultilinearMap.slotRadical f i` equals the intersection `⨅ m, LinearMap.ker (f.toLinearMap m i)`
  of single-slot specialization kernels, satisfies functoriality under pre- and post-composition and
  index bijections, and over a commutative semiring identifies `f.slotRadical p` on `Fin (n + 1)`
  with `LinearMap.ker (f.curryMid p)` (and `LinearMap.ker m.toBilinMap` /
  `LinearMap.ker m.toBilinMap.flip` on `Fin 2`).
* Over any semiring `R` and finite index type `ι`, `MultilinearMap.map_add_mem_slotRadical`
  establishes translation invariance `f (m + w) = f m` whenever `∀ i, w i ∈ f.slotRadical i`.
* For an alternating map `ω : M [⋀^ι]→ₗ[R] N` over any commutative semiring `R`,
  `AlternatingMap.slotRadical_toMultilinearMap_eq_slotRadical` shows that all slot radicals of the
  underlying multilinear map `ω.toMultilinearMap` coincide.
* `MultilinearMap.IsSlotNondegenerate f i` (`f.slotRadical i = ⊥`) and the slotwise nondegeneracy
  predicate `MultilinearMap.IsNondegenerate f` (`∀ i, f.IsSlotNondegenerate i`) capture single-slot
  and global slotwise nondegeneracy, bridging directly on `Fin 2` to Mathlib's
  `LinearMap.SeparatingLeft`, `LinearMap.SeparatingRight`, and `LinearMap.Nondegenerate`, and
  accompanied by explicit asymmetric, positive, and negative witnesses on `ℤ × ℤ`.
* Given a submodule family `W : ∀ i, Submodule R (M i)`, `MultilinearMap.conormalSubmodule W N S`
  consists of multilinear maps `f` with `∀ i, W i ≤ f.slotRadical i`, standing in an antitone
  Galois connection with `MultilinearMap.jointSlotRadical`. Over a ring `R` and `[Finite ι]`,
  `MultilinearMap.conormalSubmoduleEquiv` upgrades `MultilinearMap.liftQ` and pullback along
  `fun i ↦ (W i).mkQ` into an explicit `S`-linear equivalence, transporting slot radicals via
  `(f.liftQ W hf).slotRadical i = (f.slotRadical i).map (W i).mkQ` so that quotienting by
  `f.slotRadical` produces a slotwise nondegenerate multilinear map.

## Main declarations

* `MultilinearMap.slotRadical`, `MultilinearMap.slotRadical_eq_iInf_ker`,
  `MultilinearMap.slotRadical_compLinearMap_of_surjective`,
  `MultilinearMap.slotRadical_eq_ker_curryMid`, `MultilinearMap.slotRadical_zero_eq_ker_toBilinMap`,
  `MultilinearMap.slotRadical_one_eq_ker_flip_toBilinMap`, `MultilinearMap.map_add_mem_slotRadical`:
  slot radical submodule, specialization-kernel and currying characterizations, functoriality, and
  finite-index translation invariance.
* `AlternatingMap.slotRadical_toMultilinearMap_eq_slotRadical`: invariance of multilinear slot
  radicals across slots for alternating maps.
* `MultilinearMap.IsSlotNondegenerate`, `MultilinearMap.IsNondegenerate`,
  `MultilinearMap.isNondegenerate_def`, `MultilinearMap.isNondegenerate_iff`,
  `MultilinearMap.isNondegenerate_iff_forall_isSlotNondegenerate`,
  `MultilinearMap.IsNondegenerate.slotRadical_eq_bot`,
  `MultilinearMap.IsNondegenerate.isSlotNondegenerate`,
  `MultilinearMap.IsNondegenerate.eq_zero_of_mem_slotRadical`,
  `MultilinearMap.isNondegenerate_of_isEmpty`,
  `MultilinearMap.isSlotNondegenerate_compMultilinearMap_of_injective`,
  `MultilinearMap.isNondegenerate_compMultilinearMap_of_injective`,
  `MultilinearMap.isSlotNondegenerate_neg`, `MultilinearMap.isNondegenerate_neg`,
  `MultilinearMap.isSlotNondegenerate_zero_iff_separatingLeft`,
  `MultilinearMap.isSlotNondegenerate_one_iff_separatingRight`,
  `MultilinearMap.isNondegenerate_fin_two_iff_toBilinMap_nondegenerate`,
  `MultilinearMap.isSlotNondegenerate_iff_curryMid_injective`,
  `MultilinearMap.exists_slotRadical_zero_ne_slotRadical_one`,
  `MultilinearMap.exists_isNondegenerate_fin_two`,
  `MultilinearMap.exists_not_isNondegenerate_ne_zero`: single-slot and slotwise nondegeneracy
  predicates, Mathlib bilinear nondegeneracy bridges, currying injectivity criteria, and `ℤ × ℤ`
  witnesses.
* `MultilinearMap.conormalSubmodule`, `MultilinearMap.jointSlotRadical`,
  `MultilinearMap.galoisConnection_conormalSubmodule`: family conormal submodules, joint slot
  radicals, and their antitone Galois connection.
* `MultilinearMap.liftQ_hyp_of_le_slotRadical`, `MultilinearMap.conormalSubmoduleEquiv`,
  `MultilinearMap.comap_mkQ_slotRadical_liftQ`, `MultilinearMap.slotRadical_liftQ`,
  `MultilinearMap.isSlotNondegenerate_liftQ_iff`, `MultilinearMap.isNondegenerate_liftQ_iff`,
  `MultilinearMap.isNondegenerate_liftQ_slotRadical`: universal quotient equivalence and radical
  reduction on quotient modules.
-/

@[expose] public section

namespace MultilinearMap

/-! ### Slot radicals and functoriality -/

section SlotRadical

variable {R ι : Type*} {M : ι → Type*} {N : Type*} [Semiring R]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]

/-- The `i`-th **slot radical** of a multilinear map `f : (Π i, M i) →ₘₗ[R] N`, consisting of all
vectors `x : M i` such that `f m = 0` for every tuple `m` satisfying `m i = x`. -/
def slotRadical (f : (Π i, M i) →ₘₗ[R] N) (i : ι) : Submodule R (M i) where
  carrier := {x : M i | ∀ (m : ∀ j, M j), m i = x → f m = 0}
  zero_mem' m hm := f.map_coord_zero i hm
  add_mem' {x y} hx hy m hm := by
    classical
    have hupd : m = Function.update m i (x + y) := by simp [hm]
    rw [hupd, f.map_update_add, hx _ (Function.update_self _ _ _),
      hy _ (Function.update_self _ _ _), add_zero]
  smul_mem' c {x} hx m hm := by
    classical
    have hupd : m = Function.update m i (c • x) := by simp [hm]
    rw [hupd, f.map_update_smul, hx _ (Function.update_self _ _ _), smul_zero]

/-- Underlying carrier characterization of `MultilinearMap.slotRadical`. -/
theorem slotRadical_def (f : (Π i, M i) →ₘₗ[R] N) (i : ι) :
    (f.slotRadical i : Set (M i)) = {x : M i | ∀ (m : ∀ j, M j), m i = x → f m = 0} :=
  rfl

/-- Membership criterion for `MultilinearMap.slotRadical`. -/
@[simp, grind =]
theorem mem_slotRadical_iff {f : (Π i, M i) →ₘₗ[R] N} {i : ι} {x : M i} :
    x ∈ f.slotRadical i ↔ ∀ (m : ∀ j, M j), m i = x → f m = 0 :=
  Iff.rfl

/-- Characterization of `x ∈ f.slotRadical i` via `Function.update` when `ι` has decidable
equality. -/
theorem mem_slotRadical_iff_update [DecidableEq ι] {f : (Π i, M i) →ₘₗ[R] N} {i : ι} {x : M i} :
    x ∈ f.slotRadical i ↔ ∀ m : ∀ j, M j, f (Function.update m i x) = 0 := by
  rw [mem_slotRadical_iff]
  refine ⟨fun hx m ↦ hx _ (Function.update_self _ _ _), fun hx m hm ↦ ?_⟩
  have hupd : m = Function.update m i x := by simp [hm]
  rw [hupd, hx m]

/-- `f.slotRadical i` equals the intersection of the kernels of the single-slot linear
specializations `f.toLinearMap m i` across all tuples `m`. -/
theorem slotRadical_eq_iInf_ker [DecidableEq ι] (f : (Π i, M i) →ₘₗ[R] N) (i : ι) :
    f.slotRadical i = ⨅ m : ∀ j, M j, LinearMap.ker (f.toLinearMap m i) := by
  ext x
  rw [mem_slotRadical_iff_update, Submodule.mem_iInf]
  simp

/-- Every slot radical of the zero multilinear map is `⊤`. -/
@[simp]
theorem slotRadical_zero (i : ι) : (0 : (Π j, M j) →ₘₗ[R] N).slotRadical i = ⊤ := by
  ext x
  simp

/-- When the codomain `N` is a subsingleton, every slot radical of `f` is `⊤`. -/
theorem slotRadical_of_subsingleton [Subsingleton N] (f : (Π j, M j) →ₘₗ[R] N) (i : ι) :
    f.slotRadical i = ⊤ := by
  ext x
  simp [Subsingleton.elim (f _) 0]

/-- The intersection of the `i`-th slot radicals of two multilinear maps is contained in the `i`-th
slot radical of their sum. -/
theorem inf_slotRadical_le_slotRadical_add (f g : (Π j, M j) →ₘₗ[R] N) (i : ι) :
    f.slotRadical i ⊓ g.slotRadical i ≤ (f + g).slotRadical i := by
  rintro x ⟨hxf, hxg⟩ m hm
  simp [hxf m hm, hxg m hm]

/-- Scaling a multilinear map can only enlarge each of its slot radicals. -/
theorem slotRadical_le_slotRadical_smul {S : Type*} [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] (c : S) (f : (Π j, M j) →ₘₗ[R] N) (i : ι) :
    f.slotRadical i ≤ (c • f).slotRadical i := by
  intro x hx m hm
  simp [hx m hm]

/-- Post-composing a multilinear map with an `R`-linear map `h : N →ₗ[R] N'` can only enlarge each
slot radical. -/
theorem le_slotRadical_compMultilinearMap {N' : Type*} [AddCommMonoid N'] [Module R N']
    (h : N →ₗ[R] N') (f : (Π j, M j) →ₘₗ[R] N) (i : ι) :
    f.slotRadical i ≤ (h.compMultilinearMap f).slotRadical i := by
  intro x hx m hm
  simp [hx m hm]

/-- Post-composing a multilinear map with an injective `R`-linear map preserves every slot
radical. -/
theorem slotRadical_compMultilinearMap_of_injective {N' : Type*} [AddCommMonoid N'] [Module R N']
    (h : N →ₗ[R] N') (hh : Function.Injective h) (f : (Π j, M j) →ₘₗ[R] N) (i : ι) :
    (h.compMultilinearMap f).slotRadical i = f.slotRadical i := by
  refine le_antisymm (fun x hx m hm ↦ ?_) (le_slotRadical_compMultilinearMap h f i)
  apply hh
  simpa using hx m hm

/-- Precomposing a multilinear map with a family of linear maps `φ : ∀ j, M' j →ₗ[R] M j` maps
`(f.slotRadical i).comap (φ i)` into `(f.compLinearMap φ).slotRadical i`. -/
theorem comap_slotRadical_le_slotRadical_compLinearMap {M' : ι → Type*}
    [∀ j, AddCommMonoid (M' j)] [∀ j, Module R (M' j)]
    (f : (Π j, M j) →ₘₗ[R] N) (φ : ∀ j, M' j →ₗ[R] M j) (i : ι) :
    (f.slotRadical i).comap (φ i) ≤ (f.compLinearMap φ).slotRadical i := by
  intro x hx m' hm'
  exact hx (fun j ↦ φ j (m' j)) (by simp [hm'])

/-- When `φ j` is surjective for every coordinate `j ≠ i`, the `i`-th slot radical of the pullback
`f.compLinearMap φ` is precisely `(f.slotRadical i).comap (φ i)`. -/
theorem slotRadical_compLinearMap_of_surjective {M' : ι → Type*}
    [∀ j, AddCommMonoid (M' j)] [∀ j, Module R (M' j)]
    (f : (Π j, M j) →ₘₗ[R] N) (φ : ∀ j, M' j →ₗ[R] M j) {i : ι}
    (hφ : ∀ j, j ≠ i → Function.Surjective (φ j)) :
    (f.compLinearMap φ).slotRadical i = (f.slotRadical i).comap (φ i) := by
  refine le_antisymm (fun x hx m hm ↦ ?_) (comap_slotRadical_le_slotRadical_compLinearMap f φ i)
  classical
  let m' : ∀ j, M' j := fun j ↦
    if hj : j = i then hj ▸ x else Function.surjInv (hφ j hj) (m j)
  have hφm' : (fun j ↦ φ j (m' j)) = m := by
    ext j
    by_cases hj : j = i
    · subst hj
      simpa [m'] using hm.symm
    · simp [m', hj, Function.surjInv_eq (hφ j hj)]
  simpa only [compLinearMap_apply, hφm'] using hx m' (by simp [m'])

/-- Reindexing a multilinear map on a constant module family along `σ : ι ≃ ι'` transports the
`i`-th slot radical to the `σ i`-th slot radical. -/
@[simp]
theorem slotRadical_domDomCongr {V ι' : Type*} [AddCommMonoid V] [Module R V]
    (σ : ι ≃ ι') (f : (ι → V) →ₘₗ[R] N) (i : ι) :
    (f.domDomCongr σ).slotRadical (σ i) = f.slotRadical i := by
  ext x
  simp only [mem_slotRadical_iff, domDomCongr_apply]
  refine ⟨fun hx m hm ↦ ?_, fun hx v hv ↦ hx (fun j ↦ v (σ j)) hv⟩
  simpa [Function.comp_def] using hx (fun k ↦ m (σ.symm k)) (by simp [hm])

end SlotRadical

section SlotRadicalNeg

variable {R ι : Type*} {M : ι → Type*} {N : Type*} [Semiring R]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommGroup N] [Module R N]

/-- Negating a multilinear map preserves every slot radical. -/
@[simp]
theorem slotRadical_neg (f : (Π j, M j) →ₘₗ[R] N) (i : ι) :
    (-f).slotRadical i = f.slotRadical i := by
  ext x
  simp [mem_slotRadical_iff]

end SlotRadicalNeg

/-! ### Single-slot and global slotwise nondegeneracy -/

section Nondegeneracy

variable {R ι : Type*} {M : ι → Type*} {N : Type*} [Semiring R]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]

/-- A multilinear map `f : (Π i, M i) →ₘₗ[R] N` is **nondegenerate in slot `i`** (or
`i`-separating) when its `i`-th slot radical is the trivial submodule `⊥`. -/
def IsSlotNondegenerate (f : (Π i, M i) →ₘₗ[R] N) (i : ι) : Prop :=
  f.slotRadical i = ⊥

/-- Definitional unfolding of `MultilinearMap.IsSlotNondegenerate`. -/
theorem isSlotNondegenerate_def (f : (Π i, M i) →ₘₗ[R] N) (i : ι) :
    f.IsSlotNondegenerate i ↔ f.slotRadical i = ⊥ :=
  Iff.rfl

/-- Pointwise vanishing characterization of `MultilinearMap.IsSlotNondegenerate`. -/
@[simp, grind =]
theorem isSlotNondegenerate_iff {f : (Π i, M i) →ₘₗ[R] N} {i : ι} :
    f.IsSlotNondegenerate i ↔ ∀ x : M i, x ∈ f.slotRadical i → x = 0 := by
  rw [isSlotNondegenerate_def, eq_bot_iff]
  exact ⟨fun h x hx ↦ (Submodule.mem_bot R).mp (h hx),
    fun h x hx ↦ (Submodule.mem_bot R).mpr (h x hx)⟩

/-- Any vector in `f.slotRadical i` for an `i`-slot nondegenerate multilinear map `f` is zero. -/
theorem IsSlotNondegenerate.eq_zero_of_mem_slotRadical {f : (Π i, M i) →ₘₗ[R] N} {i : ι}
    (hf : f.IsSlotNondegenerate i) {x : M i} (hx : x ∈ f.slotRadical i) : x = 0 :=
  isSlotNondegenerate_iff.mp hf x hx

/-- A multilinear map `f : (Π i, M i) →ₘₗ[R] N` is **slotwise nondegenerate** when it is
nondegenerate in every coordinate `i : ι` (`∀ i : ι, f.IsSlotNondegenerate i`). -/
def IsNondegenerate (f : (Π i, M i) →ₘₗ[R] N) : Prop :=
  ∀ i : ι, f.IsSlotNondegenerate i

/-- Definitional unfolding of `MultilinearMap.IsNondegenerate`. -/
theorem isNondegenerate_def (f : (Π i, M i) →ₘₗ[R] N) :
    f.IsNondegenerate ↔ ∀ i : ι, f.IsSlotNondegenerate i :=
  Iff.rfl

/-- Characterization of `MultilinearMap.IsNondegenerate` by vanishing of all slot radicals. -/
@[simp, grind =]
theorem isNondegenerate_iff {f : (Π i, M i) →ₘₗ[R] N} :
    f.IsNondegenerate ↔ ∀ i : ι, f.slotRadical i = ⊥ :=
  Iff.rfl

/-- Slotwise nondegeneracy is equivalent to `IsSlotNondegenerate` in every coordinate. -/
theorem isNondegenerate_iff_forall_isSlotNondegenerate {f : (Π i, M i) →ₘₗ[R] N} :
    f.IsNondegenerate ↔ ∀ i : ι, f.IsSlotNondegenerate i :=
  Iff.rfl

/-- Every slot radical of a slotwise nondegenerate multilinear map is `⊥`. -/
theorem IsNondegenerate.slotRadical_eq_bot {f : (Π i, M i) →ₘₗ[R] N} (hf : f.IsNondegenerate)
    (i : ι) : f.slotRadical i = ⊥ :=
  hf i

/-- A slotwise nondegenerate multilinear map is nondegenerate in every coordinate `i : ι`. -/
theorem IsNondegenerate.isSlotNondegenerate {f : (Π i, M i) →ₘₗ[R] N} (hf : f.IsNondegenerate)
    (i : ι) : f.IsSlotNondegenerate i :=
  hf i

/-- Any vector in a slot radical of a slotwise nondegenerate multilinear map is zero. -/
theorem IsNondegenerate.eq_zero_of_mem_slotRadical {f : (Π i, M i) →ₘₗ[R] N}
    (hf : f.IsNondegenerate) {i : ι} {x : M i} (hx : x ∈ f.slotRadical i) : x = 0 :=
  (hf i).eq_zero_of_mem_slotRadical hx

/-- On an empty index type `ι`, every multilinear map is vacuously slotwise nondegenerate
(in contrast to `AlternatingMap.isNondegenerate_of_isEmpty_iff`, which requires `Subsingleton M`
because the alternating radical lives in the single ambient module `M`). -/
theorem isNondegenerate_of_isEmpty [IsEmpty ι] (f : (Π i, M i) →ₘₗ[R] N) :
    f.IsNondegenerate :=
  fun i ↦ isEmptyElim i

/-- Post-composing a multilinear map with an injective `R`-linear map preserves and reflects
nondegeneracy in every slot. -/
theorem isSlotNondegenerate_compMultilinearMap_of_injective {N' : Type*}
    [AddCommMonoid N'] [Module R N'] (g : N →ₗ[R] N') (hg : Function.Injective g)
    (f : (Π j, M j) →ₘₗ[R] N) (i : ι) :
    (g.compMultilinearMap f).IsSlotNondegenerate i ↔ f.IsSlotNondegenerate i := by
  rw [isSlotNondegenerate_def, isSlotNondegenerate_def,
    slotRadical_compMultilinearMap_of_injective g hg f i]

/-- Post-composing a multilinear map with an injective `R`-linear map preserves and reflects
slotwise nondegeneracy. -/
theorem isNondegenerate_compMultilinearMap_of_injective {N' : Type*}
    [AddCommMonoid N'] [Module R N'] (g : N →ₗ[R] N') (hg : Function.Injective g)
    (f : (Π i, M i) →ₘₗ[R] N) :
    (g.compMultilinearMap f).IsNondegenerate ↔ f.IsNondegenerate :=
  forall_congr' fun i ↦ isSlotNondegenerate_compMultilinearMap_of_injective g hg f i

/-- Transfer of `MultilinearMap.IsNondegenerate` across codomain linear equivalences
`LinearEquiv.multilinearMapCongrRight`. -/
theorem isNondegenerate_multilinearMapCongrRight_iff {N' S : Type*}
    [AddCommMonoid N'] [Module R N'] [Semiring S] [Module S N] [Module S N']
    [SMulCommClass R S N] [SMulCommClass R S N']
    [LinearMap.CompatibleSMul N N' S R] [LinearMap.CompatibleSMul N' N S R]
    (e : N ≃ₗ[R] N') (f : (Π i, M i) →ₘₗ[R] N) :
    (e.multilinearMapCongrRight S f).IsNondegenerate ↔ f.IsNondegenerate :=
  isNondegenerate_compMultilinearMap_of_injective e.toLinearMap e.injective f

/-- Transfer of `MultilinearMap.IsNondegenerate` across index equivalences
`MultilinearMap.domDomCongr` on a constant module family. -/
theorem isNondegenerate_domDomCongr_iff {V ι' : Type*} [AddCommMonoid V] [Module R V]
    (σ : ι ≃ ι') (f : (ι → V) →ₘₗ[R] N) :
    (f.domDomCongr σ).IsNondegenerate ↔ f.IsNondegenerate := by
  simp only [isNondegenerate_iff]
  refine ⟨fun h i ↦ ?_, fun h i' ↦ ?_⟩
  · simpa using h (σ i)
  · have hi := h (σ.symm i')
    rwa [← slotRadical_domDomCongr σ f (σ.symm i'), σ.apply_symm_apply] at hi

end Nondegeneracy

section NondegeneracyNeg

variable {R ι : Type*} {M : ι → Type*} {N : Type*} [Semiring R]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommGroup N] [Module R N]

/-- Negating a multilinear map preserves and reflects nondegeneracy in every slot. Tagged
`@[simp high]` so it fires before `isSlotNondegenerate_iff` expands the predicate. -/
@[simp high]
theorem isSlotNondegenerate_neg (f : (Π j, M j) →ₘₗ[R] N) (i : ι) :
    (-f).IsSlotNondegenerate i ↔ f.IsSlotNondegenerate i := by
  rw [isSlotNondegenerate_def, isSlotNondegenerate_def, slotRadical_neg]

/-- Negating a multilinear map preserves and reflects slotwise nondegeneracy. Tagged
`@[simp high]` so it fires before `isNondegenerate_iff` expands the predicate. -/
@[simp high]
theorem isNondegenerate_neg (f : (Π i, M i) →ₘₗ[R] N) :
    (-f).IsNondegenerate ↔ f.IsNondegenerate :=
  forall_congr' fun i ↦ isSlotNondegenerate_neg f i

end NondegeneracyNeg

/-! ### Currying and two-variable bilinear bridges -/

section CurryingAndCongrLeft

variable {R : Type*} [CommSemiring R]

/-- Transfer of `MultilinearMap.IsNondegenerate` across factorwise domain linear equivalences
`LinearEquiv.multilinearMapCongrLeft`. -/
theorem isNondegenerate_multilinearMapCongrLeft_iff {ι N : Type*} {M M' : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    [AddCommMonoid N] [Module R N]
    (e : ∀ i, M i ≃ₗ[R] M' i) (f : (Π i, M' i) →ₘₗ[R] N) :
    (LinearEquiv.multilinearMapCongrLeft e f).IsNondegenerate ↔ f.IsNondegenerate := by
  simp only [isNondegenerate_iff]
  refine forall_congr' fun i ↦ ?_
  change (f.compLinearMap fun j ↦ (e j).toLinearMap).slotRadical i = ⊥ ↔ f.slotRadical i = ⊥
  rw [slotRadical_compLinearMap_of_surjective f (fun j ↦ (e j).toLinearMap)
    (fun j _ ↦ (e j).surjective)]
  refine ⟨fun h ↦ eq_bot_iff.mpr fun y hy ↦ ?_, fun h ↦ ?_⟩
  · have hx : (e i).symm y ∈ (f.slotRadical i).comap (e i).toLinearMap := by simp [hy]
    rw [h, Submodule.mem_bot] at hx
    exact (e i).symm.injective (by simpa using hx)
  · simp [h, LinearMap.ker_eq_bot_of_injective (e i).injective]

section FinSucc

variable {n : ℕ} {M : Fin (n + 1) → Type*} {N : Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]

/-- For an `(n + 1)`-ary multilinear map `f` over a commutative semiring, the `p`-th slot radical
coincides with the kernel of the middle-curried linear map `f.curryMid p`. -/
@[simp]
theorem slotRadical_eq_ker_curryMid (f : (Π i, M i) →ₘₗ[R] N) (p : Fin (n + 1)) :
    f.slotRadical p = LinearMap.ker (f.curryMid p) := by
  ext x
  rw [mem_slotRadical_iff, LinearMap.mem_ker, MultilinearMap.ext_iff]
  refine ⟨fun hx u ↦ hx (p.insertNth x u) (p.insertNth_apply_same x u), fun hx m hm ↦ ?_⟩
  have hins : p.insertNth x (p.removeNth m) = m := by
    rw [← hm]
    exact p.insertNth_self_removeNth m
  simpa only [curryMid_apply_apply, zero_apply, hins] using hx (p.removeNth m)

/-- For an `(n + 1)`-ary multilinear map `f`, the `0`-th slot radical coincides with the kernel of
`f.curryLeft`. -/
theorem slotRadical_zero_eq_ker_curryLeft (f : (Π i, M i) →ₘₗ[R] N) :
    f.slotRadical 0 = LinearMap.ker f.curryLeft := by
  ext x
  rw [mem_slotRadical_iff, LinearMap.mem_ker, MultilinearMap.ext_iff]
  refine ⟨fun hx u ↦ hx (Fin.cons x u) (Fin.cons_zero x u), fun hx m hm ↦ ?_⟩
  have hcons : Fin.cons x (Fin.tail m) = m := by
    rw [← hm]
    exact Fin.cons_self_tail m
  simpa only [curryLeft_apply, zero_apply, hcons] using hx (Fin.tail m)

/-- Over any commutative semiring, injectivity of `f.curryMid p` implies nondegeneracy of `f` in
slot `p`. -/
theorem IsSlotNondegenerate.of_curryMid_injective {f : (Π i, M i) →ₘₗ[R] N} {p : Fin (n + 1)}
    (hf : Function.Injective (f.curryMid p)) : f.IsSlotNondegenerate p := by
  rw [isSlotNondegenerate_def, slotRadical_eq_ker_curryMid]
  exact LinearMap.ker_eq_bot_of_injective hf

/-- Over any commutative semiring, injectivity of `f.curryLeft` implies nondegeneracy of `f` in
slot `0`. -/
theorem IsSlotNondegenerate.of_curryLeft_injective {f : (Π i, M i) →ₘₗ[R] N}
    (hf : Function.Injective f.curryLeft) : f.IsSlotNondegenerate 0 := by
  rw [isSlotNondegenerate_def, slotRadical_zero_eq_ker_curryLeft]
  exact LinearMap.ker_eq_bot_of_injective hf

end FinSucc

section BilinBridge

variable {V N : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid N] [Module R N]

/-- For a two-variable multilinear map `m : (Fin 2 → V) →ₘₗ[R] N`, its `0`-th slot radical equals
the left kernel `LinearMap.ker m.toBilinMap` of the associated bilinear map. -/
theorem slotRadical_zero_eq_ker_toBilinMap (m : (Fin 2 → V) →ₘₗ[R] N) :
    m.slotRadical 0 = LinearMap.ker m.toBilinMap := by
  ext x
  rw [mem_slotRadical_iff, LinearMap.mem_ker, LinearMap.ext_iff]
  refine ⟨fun hx y ↦ ?_, fun hx v hv ↦ ?_⟩
  · simpa only [toBilinMap_apply, LinearMap.zero_apply] using hx ![x, y] rfl
  · rw [← FinVec.etaExpand_eq v]
    change m ![v 0, v 1] = 0
    rw [hv]
    simpa only [toBilinMap_apply, LinearMap.zero_apply] using hx (v 1)

/-- For a two-variable multilinear map `m : (Fin 2 → V) →ₘₗ[R] N`, its `1`-st slot radical equals
the right kernel `LinearMap.ker m.toBilinMap.flip` of the associated bilinear map. -/
theorem slotRadical_one_eq_ker_flip_toBilinMap (m : (Fin 2 → V) →ₘₗ[R] N) :
    m.slotRadical 1 = LinearMap.ker m.toBilinMap.flip := by
  ext y
  rw [mem_slotRadical_iff, LinearMap.mem_ker, LinearMap.ext_iff]
  refine ⟨fun hy x ↦ ?_, fun hy v hv ↦ ?_⟩
  · simpa only [LinearMap.flip_apply, toBilinMap_apply, LinearMap.zero_apply] using hy ![x, y] rfl
  · rw [← FinVec.etaExpand_eq v]
    change m ![v 0, v 1] = 0
    rw [hv]
    simpa only [LinearMap.flip_apply, toBilinMap_apply, LinearMap.zero_apply] using hy (v 0)

/-- For a two-variable multilinear map `m : (Fin 2 → V) →ₘₗ[R] N`, nondegeneracy in slot `0` is
equivalent to left separation `m.toBilinMap.SeparatingLeft` of its associated bilinear map. -/
theorem isSlotNondegenerate_zero_iff_separatingLeft (m : (Fin 2 → V) →ₘₗ[R] N) :
    m.IsSlotNondegenerate 0 ↔ m.toBilinMap.SeparatingLeft := by
  rw [isSlotNondegenerate_def, slotRadical_zero_eq_ker_toBilinMap,
    LinearMap.separatingLeft_iff_ker_eq_bot]

/-- For a two-variable multilinear map `m : (Fin 2 → V) →ₘₗ[R] N`, nondegeneracy in slot `1` is
equivalent to right separation `m.toBilinMap.SeparatingRight` of its associated bilinear map. -/
theorem isSlotNondegenerate_one_iff_separatingRight (m : (Fin 2 → V) →ₘₗ[R] N) :
    m.IsSlotNondegenerate 1 ↔ m.toBilinMap.SeparatingRight := by
  rw [isSlotNondegenerate_def, slotRadical_one_eq_ker_flip_toBilinMap,
    LinearMap.separatingRight_iff_flip_ker_eq_bot]

/-- A two-variable multilinear map `m : (Fin 2 → V) →ₘₗ[R] N` is slotwise nondegenerate if and
only if its associated bilinear map `m.toBilinMap` satisfies Mathlib's `LinearMap.Nondegenerate`. -/
theorem isNondegenerate_fin_two_iff_toBilinMap_nondegenerate (m : (Fin 2 → V) →ₘₗ[R] N) :
    m.IsNondegenerate ↔ m.toBilinMap.Nondegenerate := by
  rw [isNondegenerate_def, Fin.forall_fin_two, isSlotNondegenerate_zero_iff_separatingLeft,
    isSlotNondegenerate_one_iff_separatingRight]
  rfl

end BilinBridge

end CurryingAndCongrLeft

section CurryInjective

variable {R : Type*} [CommRing R] {n : ℕ} {M : Fin (n + 1) → Type*} {N : Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [AddCommGroup N] [Module R N]

/-- Over a commutative ring and additive group modules, `f` is nondegenerate in slot `p` if and
only if `f.curryMid p` is injective. -/
theorem isSlotNondegenerate_iff_curryMid_injective (f : (Π i, M i) →ₘₗ[R] N) (p : Fin (n + 1)) :
    f.IsSlotNondegenerate p ↔ Function.Injective (f.curryMid p) := by
  rw [isSlotNondegenerate_def, slotRadical_eq_ker_curryMid, LinearMap.ker_eq_bot]

/-- Over a commutative ring and additive group modules, `f` is nondegenerate in slot `0` if and
only if `f.curryLeft` is injective. -/
theorem isSlotNondegenerate_zero_iff_curryLeft_injective (f : (Π i, M i) →ₘₗ[R] N) :
    f.IsSlotNondegenerate 0 ↔ Function.Injective f.curryLeft := by
  rw [isSlotNondegenerate_def, slotRadical_zero_eq_ker_curryLeft, LinearMap.ker_eq_bot]

end CurryInjective

/-! ### Finite-index translation invariance -/

section TranslationInvariance

variable {R ι : Type*} {M : ι → Type*} {N : Type*} [Semiring R] [Finite ι]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]

/-- Over any semiring `R` and finite index type `ι`, translating each coordinate `m i` by an
element `w i ∈ f.slotRadical i` leaves `f m` unchanged. -/
theorem map_add_mem_slotRadical (f : (Π i, M i) →ₘₗ[R] N) (m : ∀ i, M i) {w : ∀ i, M i}
    (hw : ∀ i, w i ∈ f.slotRadical i) : f (m + w) = f m := by
  classical
  cases nonempty_fintype ι
  have hterm (s : Finset ι) (hs : s ≠ Finset.univ) : f (s.piecewise m w) = 0 := by
    obtain ⟨i, hi⟩ := not_forall.1 (mt Finset.eq_univ_of_forall hs)
    exact hw i (s.piecewise m w) (Finset.piecewise_eq_of_notMem s m w hi)
  rw [f.map_add_univ m w, Finset.sum_eq_single Finset.univ (fun s _ hs ↦ hterm s hs) (by simp)]
  simp

end TranslationInvariance

end MultilinearMap

/-! ### Alternating slot-radical symmetry -/

namespace AlternatingMap

section Semiring

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Over any commutative semiring `R`, all slot radicals of the underlying multilinear map of an
alternating map `ω` coincide because swapping two slots satisfies `ω (v ∘ swap i j) + ω v = 0`. -/
theorem slotRadical_toMultilinearMap_eq_slotRadical (ω : M [⋀^ι]→ₗ[R] N) (i j : ι) :
    ω.toMultilinearMap.slotRadical i = ω.toMultilinearMap.slotRadical j := by
  classical
  have hle (a b : ι) : ω.toMultilinearMap.slotRadical a ≤ ω.toMultilinearMap.slotRadical b := by
    intro x hx v hv
    rcases eq_or_ne a b with rfl | hab
    · exact hx v hv
    · have hswap : ω (v ∘ Equiv.swap a b) + ω v = 0 := ω.map_swap_add v hab
      have hzero : ω (v ∘ Equiv.swap a b) = 0 :=
        hx (v ∘ Equiv.swap a b) (by rw [Function.comp_apply, Equiv.swap_apply_left, hv])
      rwa [hzero, zero_add] at hswap
  exact le_antisymm (hle i j) (hle j i)

end Semiring

end AlternatingMap

namespace MultilinearMap

/-! ### Asymmetric, positive, and negative witnesses on `ℤ × ℤ` -/

section Witnesses

private def intAsymTwoMultilinear : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ :=
  MultilinearMap.mk' (fun m ↦ (m 0).1 * (m 1).2)
    (fun m i x y ↦ by
      fin_cases i <;>
        simp [Function.update_self, add_mul, mul_add])
    (fun m i c x ↦ by
      fin_cases i <;>
        simp [Function.update_self, mul_assoc, mul_left_comm])

private def intDotTwoMultilinear : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ :=
  MultilinearMap.mk' (fun m ↦ (m 0).1 * (m 1).1 + (m 0).2 * (m 1).2)
    (fun m i x y ↦ by
      fin_cases i <;>
        simp [Function.update_self] <;> ring)
    (fun m i c x ↦ by
      fin_cases i <;>
        simp [Function.update_self] <;> ring)

private def intFirstCoordMultilinear : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ :=
  MultilinearMap.mk' (fun m ↦ (m 0).1 * (m 1).1)
    (fun m i x y ↦ by
      fin_cases i <;>
        simp [Function.update_self, add_mul, mul_add])
    (fun m i c x ↦ by
      fin_cases i <;>
        simp [Function.update_self, mul_assoc, mul_left_comm])

/-- Asymmetric witness on `ℤ × ℤ`: the multilinear map `m((x₁, x₂), (y₁, y₂)) = x₁ * y₂` has
slot `0` radical `Submodule.prod ⊥ ⊤` (`{0} × ℤ`), slot `1` radical `Submodule.prod ⊤ ⊥`
(`ℤ × {0}`), and `m.slotRadical 0 ≠ m.slotRadical 1`. -/
theorem exists_slotRadical_zero_ne_slotRadical_one :
    ∃ m : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ,
      m.slotRadical 0 = Submodule.prod (⊥ : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ) ∧
      m.slotRadical 1 = Submodule.prod (⊤ : Submodule ℤ ℤ) (⊥ : Submodule ℤ ℤ) ∧
      m.slotRadical 0 ≠ m.slotRadical 1 := by
  have h0 : intAsymTwoMultilinear.slotRadical 0 =
      Submodule.prod (⊥ : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ) := by
    ext x
    simp only [mem_slotRadical_iff, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top,
      and_true]
    refine ⟨fun hx ↦ ?_, fun hx v hv ↦ by simp [intAsymTwoMultilinear, hv, hx]⟩
    simpa [intAsymTwoMultilinear] using hx ![x, (0, 1)] rfl
  have h1 : intAsymTwoMultilinear.slotRadical 1 =
      Submodule.prod (⊤ : Submodule ℤ ℤ) (⊥ : Submodule ℤ ℤ) := by
    ext y
    simp only [mem_slotRadical_iff, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
      true_and]
    refine ⟨fun hy ↦ ?_, fun hy v hv ↦ by simp [intAsymTwoMultilinear, hv, hy]⟩
    simpa [intAsymTwoMultilinear] using hy ![(1, 0), y] rfl
  refine ⟨intAsymTwoMultilinear, h0, h1, fun h ↦ ?_⟩
  have hmem0 : ((0, 1) : ℤ × ℤ) ∈ intAsymTwoMultilinear.slotRadical 0 := by simp [h0]
  have hmem1 : ((0, 1) : ℤ × ℤ) ∈ intAsymTwoMultilinear.slotRadical 1 := h ▸ hmem0
  simp [h1] at hmem1

/-- Positive non-vacuity witness on `ℤ × ℤ`: the dot-product two-variable multilinear map
`m((x₁, x₂), (y₁, y₂)) = x₁ * y₁ + x₂ * y₂` is slotwise nondegenerate. -/
theorem exists_isNondegenerate_fin_two :
    ∃ m : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ, m.IsNondegenerate := by
  refine ⟨intDotTwoMultilinear, fun i ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  rw [Submodule.mem_bot]
  fin_cases i
  · have h1 : x.1 = 0 := by simpa [intDotTwoMultilinear] using hx ![x, (1, 0)] rfl
    have h2 : x.2 = 0 := by simpa [intDotTwoMultilinear] using hx ![x, (0, 1)] rfl
    exact Prod.ext h1 h2
  · have h1 : x.1 = 0 := by simpa [intDotTwoMultilinear] using hx ![(1, 0), x] rfl
    have h2 : x.2 = 0 := by simpa [intDotTwoMultilinear] using hx ![(0, 1), x] rfl
    exact Prod.ext h1 h2

/-- Negative non-tautology witness on `ℤ × ℤ`: the rank-one first-coordinate product
`m((x₁, x₂), (y₁, y₂)) = x₁ * y₁` is nonzero yet not slotwise nondegenerate. -/
theorem exists_not_isNondegenerate_ne_zero :
    ∃ m : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ, ¬ m.IsNondegenerate ∧ m ≠ 0 := by
  refine ⟨intFirstCoordMultilinear, fun hnd ↦ ?_, fun h0 ↦ ?_⟩
  · have hz : ((0, 1) : ℤ × ℤ) ∈ intFirstCoordMultilinear.slotRadical 0 := by
      intro v hv
      simp [intFirstCoordMultilinear, hv]
    have hz0 : ((0, 1) : ℤ × ℤ) = 0 :=
      (Submodule.mem_bot ℤ).mp (hnd.slotRadical_eq_bot 0 ▸ hz)
    exact one_ne_zero (congrArg Prod.snd hz0)
  · have h1 : intFirstCoordMultilinear ![(1, 0), (1, 0)] = 0 := by rw [h0]; rfl
    simp [intFirstCoordMultilinear] at h1

end Witnesses

/-! ### Family conormal submodules, joint slot radicals, and Galois connection -/

section Conormal

variable {R ι : Type*} {M : ι → Type*} [Semiring R] [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]

/-- Given a family of submodules `W : ∀ i, Submodule R (M i)`, the **conormal submodule**
`MultilinearMap.conormalSubmodule W N S` consists of all multilinear maps
`f : (Π i, M i) →ₘₗ[R] N` satisfying `W i ≤ f.slotRadical i` for every `i : ι`. -/
def conormalSubmodule (W : ∀ i, Submodule R (M i)) (N S : Type*) [AddCommMonoid N] [Module R N]
    [Semiring S] [Module S N] [SMulCommClass R S N] : Submodule S ((Π i, M i) →ₘₗ[R] N) where
  carrier := {f | ∀ i, W i ≤ f.slotRadical i}
  zero_mem' i := by simp
  add_mem' {f g} hf hg i :=
    le_trans (le_inf (hf i) (hg i)) (inf_slotRadical_le_slotRadical_add f g i)
  smul_mem' s {f} hf i := le_trans (hf i) (slotRadical_le_slotRadical_smul s f i)

variable {N S : Type*} [AddCommMonoid N] [Module R N] [Semiring S] [Module S N]
  [SMulCommClass R S N]

/-- Underlying carrier characterization of `MultilinearMap.conormalSubmodule`. -/
theorem conormalSubmodule_def (W : ∀ i, Submodule R (M i)) :
    (conormalSubmodule W N S : Set ((Π i, M i) →ₘₗ[R] N)) = {f | ∀ i, W i ≤ f.slotRadical i} :=
  rfl

/-- Membership criterion for `MultilinearMap.conormalSubmodule`. -/
@[simp, grind =]
theorem mem_conormalSubmodule_iff {W : ∀ i, Submodule R (M i)} {f : (Π i, M i) →ₘₗ[R] N} :
    f ∈ conormalSubmodule W N S ↔ ∀ i, W i ≤ f.slotRadical i :=
  Iff.rfl

/-- Every multilinear map is conormal to the bottom submodule family `⊥`. -/
@[simp]
theorem conormalSubmodule_bot :
    conormalSubmodule (⊥ : ∀ i, Submodule R (M i)) N S = ⊤ := by
  ext f
  simp

/-- `MultilinearMap.conormalSubmodule` reverses coordinatewise submodule inclusion. -/
theorem conormalSubmodule_antitone :
    Antitone (fun W : ∀ i, Submodule R (M i) ↦ conormalSubmodule W N S) :=
  fun _ _ h _ hf i ↦ le_trans (h i) (hf i)

/-- The **joint slot radical** of a set `ℱ` of multilinear maps `(Π i, M i) →ₘₗ[R] N`, defined
slotwise by `jointSlotRadical ℱ i = ⨅ f ∈ ℱ, f.slotRadical i`. -/
def jointSlotRadical (ℱ : Set ((Π i, M i) →ₘₗ[R] N)) : ∀ i, Submodule R (M i) :=
  fun i ↦ ⨅ f ∈ ℱ, f.slotRadical i

/-- Definitional unfolding of `MultilinearMap.jointSlotRadical`. -/
theorem jointSlotRadical_def (ℱ : Set ((Π i, M i) →ₘₗ[R] N)) (i : ι) :
    jointSlotRadical ℱ i = ⨅ f ∈ ℱ, f.slotRadical i :=
  rfl

/-- Membership criterion for `MultilinearMap.jointSlotRadical`. -/
@[simp, grind =]
theorem mem_jointSlotRadical_iff {ℱ : Set ((Π i, M i) →ₘₗ[R] N)} {i : ι} {x : M i} :
    x ∈ jointSlotRadical ℱ i ↔ ∀ f ∈ ℱ, x ∈ f.slotRadical i := by
  simp [jointSlotRadical]

/-- Subset-level Galois equivalence: a subset `ℱ` of multilinear maps is contained in
`conormalSubmodule W N S` if and only if `W i ≤ jointSlotRadical ℱ i` for every slot `i : ι`. -/
theorem subset_conormalSubmodule_iff {W : ∀ i, Submodule R (M i)}
    {ℱ : Set ((Π i, M i) →ₘₗ[R] N)} :
    ℱ ⊆ (conormalSubmodule W N S : Set ((Π i, M i) →ₘₗ[R] N)) ↔
      ∀ i, W i ≤ jointSlotRadical ℱ i := by
  simp_rw [Set.subset_def, SetLike.mem_coe, mem_conormalSubmodule_iff, jointSlotRadical_def,
    le_iInf₂_iff]
  exact ⟨fun h i f hf ↦ h f hf i, fun h f hf i ↦ h i f hf⟩

variable (R M N S) in
/-- `MultilinearMap.conormalSubmodule` (into the order dual of
`Submodule S ((Π i, M i) →ₘₗ[R] N)`) and `MultilinearMap.jointSlotRadical` form an antitone Galois
connection between submodule families `∀ i, Submodule R (M i)` and `S`-submodules of multilinear
maps. -/
theorem galoisConnection_conormalSubmodule :
    GaloisConnection
      (fun W : ∀ i, Submodule R (M i) ↦ OrderDual.toDual (conormalSubmodule W N S))
      (fun U ↦ jointSlotRadical (SetLike.coe (OrderDual.ofDual U))) := by
  intro W U
  exact subset_conormalSubmodule_iff

/-- `MultilinearMap.conormalSubmodule` sends indexed suprema of submodule families to infima of
conormal submodules. -/
theorem conormalSubmodule_iSup {κ : Sort*} (W : κ → ∀ i, Submodule R (M i)) :
    conormalSubmodule (⨆ k, W k) N S = ⨅ k, conormalSubmodule (W k) N S :=
  (galoisConnection_conormalSubmodule R M N S).l_iSup

/-- `MultilinearMap.jointSlotRadical` sends indexed suprema of `S`-submodules of multilinear maps
to infima of submodule families. -/
theorem jointSlotRadical_iSup {κ : Sort*} (U : κ → Submodule S ((Π i, M i) →ₘₗ[R] N)) :
    jointSlotRadical ((⨆ k, U k : Submodule S ((Π i, M i) →ₘₗ[R] N)) :
        Set ((Π i, M i) →ₘₗ[R] N)) =
      ⨅ k, jointSlotRadical (U k : Set ((Π i, M i) →ₘₗ[R] N)) :=
  (galoisConnection_conormalSubmodule R M N S).u_iInf (f := fun k ↦ OrderDual.toDual (U k))

end Conormal

/-! ### Universal quotient equivalence and radical reduction -/

section QuotientDescent

variable {R ι : Type*} {M : ι → Type*} [Ring R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- Slotwise inclusion `∀ i, W i ≤ f.slotRadical i` discharges the vanishing hypothesis required by
`MultilinearMap.liftQ`. -/
theorem liftQ_hyp_of_le_slotRadical {N : Type*} [AddCommMonoid N] [Module R N]
    {f : (Π i, M i) →ₘₗ[R] N} {W : ∀ i, Submodule R (M i)}
    (hf : ∀ i, W i ≤ f.slotRadical i) [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i)
    (hx : x ∈ W i) : f (Function.update m i x) = 0 :=
  hf i hx (Function.update m i x) (Function.update_self i x m)

/-- Pulling back any multilinear map on the quotient family `Π i, M i ⧸ W i` along
`fun i ↦ (W i).mkQ` yields an element of `MultilinearMap.conormalSubmodule W N S`. -/
theorem compLinearMap_mkQ_mem_conormalSubmodule {N S : Type*} [AddCommMonoid N] [Module R N]
    [Semiring S] [Module S N] [SMulCommClass R S N] (W : ∀ i, Submodule R (M i))
    (g : (Π i, M i ⧸ W i) →ₘₗ[R] N) :
    g.compLinearMap (fun i ↦ (W i).mkQ) ∈ conormalSubmodule W N S := by
  rw [mem_conormalSubmodule_iff]
  intro i x hx m hm
  exact g.map_coord_zero i ((Submodule.Quotient.mk_eq_zero (W i)).mpr (hm ▸ hx))

section FiniteQuotient

variable [Finite ι] {N : Type*} [AddCommMonoid N] [Module R N]

/-- Precomposing the descended multilinear map `f.liftQ W hf` with the quotient projections
`fun i ↦ (W i).mkQ` recovers `f`. -/
@[simp]
theorem liftQ_compLinearMap_mkQ (f : (Π i, M i) →ₘₗ[R] N) (W : ∀ i, Submodule R (M i))
    (hf : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ W i → f (Function.update m i x) = 0) :
    (f.liftQ W hf).compLinearMap (fun i ↦ (W i).mkQ) = f := by
  ext m
  exact f.liftQ_apply W hf m

/-- Descending the pullback `g.compLinearMap (fun i ↦ (W i).mkQ)` via `MultilinearMap.liftQ`
recovers `g`. -/
@[simp]
theorem compLinearMap_mkQ_liftQ (W : ∀ i, Submodule R (M i))
    (g : (Π i, M i ⧸ W i) →ₘₗ[R] N)
    (hg : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ W i → g.compLinearMap (fun j ↦ (W j).mkQ) (Function.update m i x) = 0) :
    (g.compLinearMap (fun i ↦ (W i).mkQ)).liftQ W hg = g :=
  (liftQ_unique (g.compLinearMap (fun i ↦ (W i).mkQ)) W hg g rfl).symm

/-- Pulling back the `i`-th slot radical of `f.liftQ W hf` along `(W i).mkQ` recovers
`f.slotRadical i`. -/
theorem comap_mkQ_slotRadical_liftQ (f : (Π i, M i) →ₘₗ[R] N) (W : ∀ i, Submodule R (M i))
    (hf : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ W i → f (Function.update m i x) = 0) (i : ι) :
    ((f.liftQ W hf).slotRadical i).comap (W i).mkQ = f.slotRadical i := by
  rw [← slotRadical_compLinearMap_of_surjective (f.liftQ W hf) (fun j ↦ (W j).mkQ)
      (fun j _ ↦ (W j).mkQ_surjective),
    liftQ_compLinearMap_mkQ]

/-- The `i`-th slot radical of the descended multilinear map `f.liftQ W hf` equals the image of
`f.slotRadical i` under `(W i).mkQ`. -/
@[simp]
theorem slotRadical_liftQ (f : (Π i, M i) →ₘₗ[R] N) (W : ∀ i, Submodule R (M i))
    (hf : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ W i → f (Function.update m i x) = 0) (i : ι) :
    (f.liftQ W hf).slotRadical i = (f.slotRadical i).map (W i).mkQ := by
  rw [← comap_mkQ_slotRadical_liftQ f W hf i, Submodule.map_comap_eq_self]
  rw [Submodule.range_mkQ]
  exact le_top

/-- The descended multilinear map `f.liftQ W hf` is nondegenerate in slot `i` if and only if
`f.slotRadical i = W i`. -/
theorem isSlotNondegenerate_liftQ_iff (f : (Π i, M i) →ₘₗ[R] N) (W : ∀ i, Submodule R (M i))
    (hf : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ W i → f (Function.update m i x) = 0) (i : ι) :
    (f.liftQ W hf).IsSlotNondegenerate i ↔ f.slotRadical i = W i := by
  rw [isSlotNondegenerate_def, slotRadical_liftQ, ← le_bot_iff, Submodule.map_le_iff_le_comap]
  change f.slotRadical i ≤ (W i).mkQ.ker ↔ f.slotRadical i = W i
  rw [Submodule.ker_mkQ]
  have hle : W i ≤ f.slotRadical i := by
    classical
    intro x hx
    exact mem_slotRadical_iff_update.mpr fun m ↦ hf m i x hx
  exact ⟨fun h ↦ le_antisymm h hle, fun h ↦ h.le⟩

/-- The descended multilinear map `f.liftQ W hf` is slotwise nondegenerate if and only if
`f.slotRadical i = W i` for every `i : ι`. -/
theorem isNondegenerate_liftQ_iff (f : (Π i, M i) →ₘₗ[R] N) (W : ∀ i, Submodule R (M i))
    (hf : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ W i → f (Function.update m i x) = 0) :
    (f.liftQ W hf).IsNondegenerate ↔ ∀ i : ι, f.slotRadical i = W i := by
  rw [isNondegenerate_iff_forall_isSlotNondegenerate]
  exact forall_congr' fun i ↦ isSlotNondegenerate_liftQ_iff f W hf i

/-- Quotienting each domain factor `M i` by `f.slotRadical i` yields a canonically associated
slotwise nondegenerate multilinear map on `Π i, M i ⧸ f.slotRadical i`. -/
theorem isNondegenerate_liftQ_slotRadical (f : (Π i, M i) →ₘₗ[R] N) :
    (f.liftQ f.slotRadical (liftQ_hyp_of_le_slotRadical fun _ ↦ le_rfl)).IsNondegenerate :=
  (isNondegenerate_liftQ_iff f f.slotRadical
    (liftQ_hyp_of_le_slotRadical fun _ ↦ le_rfl)).mpr fun _ ↦ rfl

end FiniteQuotient

/-- Explicit `S`-linear equivalence between multilinear maps on the quotient family
`Π i, M i ⧸ W i` and the conormal submodule `MultilinearMap.conormalSubmodule W N S`, with forward
map given by pullback along `fun i ↦ (W i).mkQ` and inverse given by `MultilinearMap.liftQ`. -/
noncomputable def conormalSubmoduleEquiv [Finite ι] (W : ∀ i, Submodule R (M i)) (N S : Type*)
    [AddCommMonoid N] [Module R N] [Semiring S] [Module S N] [SMulCommClass R S N] :
    ((Π i, M i ⧸ W i) →ₘₗ[R] N) ≃ₗ[S] conormalSubmodule W N S where
  toFun g := ⟨g.compLinearMap (fun i ↦ (W i).mkQ), compLinearMap_mkQ_mem_conormalSubmodule W g⟩
  invFun f := f.val.liftQ W (liftQ_hyp_of_le_slotRadical f.property)
  map_add' _ _ := Subtype.ext (ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (ext fun _ ↦ rfl)
  left_inv g := compLinearMap_mkQ_liftQ W g _
  right_inv f := Subtype.ext (liftQ_compLinearMap_mkQ f.val W _)

section ConormalSubmoduleEquivLemmas

variable [Finite ι] {N S : Type*} [AddCommMonoid N] [Module R N] [Semiring S] [Module S N]
  [SMulCommClass R S N]

/-- Evaluation formula for `MultilinearMap.conormalSubmoduleEquiv` as a subtype element. -/
theorem conormalSubmoduleEquiv_def (W : ∀ i, Submodule R (M i))
    (g : (Π i, M i ⧸ W i) →ₘₗ[R] N) :
    conormalSubmoduleEquiv W N S g =
      ⟨g.compLinearMap (fun i ↦ (W i).mkQ), compLinearMap_mkQ_mem_conormalSubmodule W g⟩ :=
  rfl

/-- Underlying multilinear map of `MultilinearMap.conormalSubmoduleEquiv W N S g`. -/
@[simp]
theorem coe_conormalSubmoduleEquiv_apply (W : ∀ i, Submodule R (M i))
    (g : (Π i, M i ⧸ W i) →ₘₗ[R] N) :
    (conormalSubmoduleEquiv W N S g : (Π i, M i) →ₘₗ[R] N) =
      g.compLinearMap (fun i ↦ (W i).mkQ) :=
  rfl

/-- Inverse of `MultilinearMap.conormalSubmoduleEquiv` via `MultilinearMap.liftQ`. -/
@[simp]
theorem conormalSubmoduleEquiv_symm_apply (W : ∀ i, Submodule R (M i))
    (f : conormalSubmodule W N S) :
    (conormalSubmoduleEquiv W N S).symm f =
      f.val.liftQ W (liftQ_hyp_of_le_slotRadical f.property) :=
  rfl

end ConormalSubmoduleEquivLemmas

end QuotientDescent

end MultilinearMap
