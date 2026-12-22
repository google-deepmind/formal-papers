module

public import Mathlib.RingTheory.SimpleModule.Isotypic
public import TauCeti.Algebra.Module.Submodule.Essential
public import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Functoriality, Submodule Traces, Direct Sums, and Essentiality of the Module Socle

Let `R` be a ring and `M` be a left `R`-module. Building on `TauCeti.socle R M` from
`TauCeti.RingTheory.SimpleModule.Socle` and `TauCeti.IsEssential` from
`TauCeti.Algebra.Module.Submodule.Essential`, we establish the lattice, functorial, product,
direct-sum, and essentiality properties of the module socle:

* **Order and zero characterizations**: explicit supremum formula (`TauCeti.socle_eq_sSup`),
  least-upper-bound equivalence (`TauCeti.socle_le_iff`), and vanishing criteria
  (`TauCeti.socle_eq_bot_iff`, `TauCeti.socle_eq_bot_of_subsingleton`).
* **Submodule traces and idempotence**: compatibility with submodule inclusion and restriction
  (`TauCeti.comap_subtype_socle`, `TauCeti.map_subtype_socle`) and idempotence of the socle
  operator (`TauCeti.map_subtype_socle_socle`).
* **Essentiality**: every essential submodule contains the socle (`TauCeti.IsEssential.socle_le`),
  and over an atomic submodule lattice essentiality is equivalent to containing the socle
  (`TauCeti.isEssential_iff_socle_le`), making the socle itself essential
  (`TauCeti.isEssential_socle`).
* **Functoriality and full invariance**: images of simple modules lie in the socle
  (`TauCeti.range_le_socle_of_isSimpleModule`), linear maps preserve socles
  (`TauCeti.map_socle_le`, `TauCeti.socle_le_comap`), the socle is fully invariant
  (`TauCeti.isFullyInvariant_socle`), and linear equivalences induce canonical socle equivalences
  (`TauCeti.socle_map_equiv`, `TauCeti.map_socle_linearEquiv`, `TauCeti.socleEquiv`,
  `TauCeti.socleEquiv_def`, `TauCeti.coe_socleEquiv_apply`, `TauCeti.coe_socleEquiv_symm_apply`,
  `TauCeti.socleEquiv_refl`, `TauCeti.socleEquiv_trans`, `TauCeti.socleEquiv_symm`).
* **Products, direct sums, and concrete witnesses**: commutation with binary products and
  coordinatewise direct-sum membership (`TauCeti.socle_prod`, `TauCeti.mem_socle_prod_iff`,
  `TauCeti.mem_socle_dfinsupp_iff`, `TauCeti.mem_socle_finsupp_iff`), together with division-ring
  and integer witnesses (`TauCeti.socle_self_of_divisionRing`, `TauCeti.socle_rat`,
  `TauCeti.socle_int`).

## Main declarations

- `TauCeti.socle_eq_sSup`, `TauCeti.socle_le_iff`, `TauCeti.socle_eq_bot_iff`: lattice supremum
  and vanishing characterizations of `TauCeti.socle R M`.
- `TauCeti.comap_subtype_socle`, `TauCeti.map_subtype_socle`, `TauCeti.map_subtype_socle_socle`:
  submodule trace formulas and idempotence of the socle.
- `TauCeti.IsEssential.socle_le`, `TauCeti.isEssential_iff_socle_le`, `TauCeti.isEssential_socle`:
  comparison between essential submodules and the socle.
- `TauCeti.map_socle_le`, `TauCeti.isFullyInvariant_socle`, `TauCeti.socleEquiv`: functoriality,
  full invariance, and induced linear equivalence on socles.
- `TauCeti.socle_prod`, `TauCeti.mem_socle_dfinsupp_iff`, `TauCeti.mem_socle_finsupp_iff`: binary
  product and direct-sum characterizations of the socle.
- `TauCeti.socle_self_of_divisionRing`, `TauCeti.socle_rat`, `TauCeti.socle_int`: concrete
  nontrivial witnesses with top and bottom socles.

## References

* Mauricio Medina-Bárcenas, Hugo Rincón Mejía, *$\mathfrak{m}$-Baer and $\mathfrak{m}$-Rickart
  lattices*, arXiv:2204.11800 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

section Basic

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

variable (R M) in
/-- The socle `socle R M` equals the supremum of all simple `R`-submodules of `M`. -/
theorem socle_eq_sSup : socle R M = sSup {S : Submodule R M | IsSimpleModule R S} :=
  le_antisymm (socle_le fun _ hS ↦ le_sSup hS) (sSup_le fun _ hS ↦ le_socle hS)

/-- The socle `socle R M` is contained in a submodule `N` of `M` if and only if every simple
`R`-submodule of `M` is contained in `N`. -/
@[simp]
theorem socle_le_iff {N : Submodule R M} :
    socle R M ≤ N ↔ ∀ S : Submodule R M, IsSimpleModule R S → S ≤ N :=
  ⟨fun h _ hS ↦ (le_socle hS).trans h, socle_le⟩

/-- The socle `socle R M` is the bottom submodule if and only if `M` has no simple
`R`-submodules. -/
theorem socle_eq_bot_iff : socle R M = ⊥ ↔ ∀ S : Submodule R M, ¬ IsSimpleModule R S := by
  rw [← le_bot_iff, socle_le_iff]
  exact forall_congr' fun S ↦
    ⟨fun h hS ↦ S.nontrivial_iff_ne_bot.mp hS.nontrivial (le_bot_iff.mp (h hS)),
      fun h hS ↦ (h hS).elim⟩

/-- The socle of a subsingleton module is the bottom submodule. -/
theorem socle_eq_bot_of_subsingleton [Subsingleton M] : socle R M = ⊥ :=
  Subsingleton.elim _ _

/-- Pulling back `socle R M` along the inclusion `N.subtype` of a submodule `N` of `M` recovers
`socle R N`. -/
@[simp]
theorem comap_subtype_socle (N : Submodule R M) :
    (socle R M).comap N.subtype = socle R N := by
  apply le_antisymm
  · rw [le_socle_iff_isSemisimpleModule]
    refine IsSemisimpleModule.of_injective
      ((N.subtype.comp ((socle R M).comap N.subtype).subtype).codRestrict (socle R M)
        fun x ↦ Submodule.mem_comap.mp x.property) ?_
    intro x y hxy
    have hval : (x : M) = (y : M) := by simpa using congr_arg (Subtype.val : socle R M → M) hxy
    exact Subtype.ext (Subtype.ext hval)
  · rw [← Submodule.map_le_iff_le_comap, le_socle_iff_isSemisimpleModule]
    exact IsSemisimpleModule.congr
      ((socle R N).equivMapOfInjective N.subtype N.subtype_injective).symm

/-- For every submodule `N` of `M`, the image of `socle R N` in `M` equals `N ⊓ socle R M`. -/
theorem map_subtype_socle (N : Submodule R M) :
    (socle R N).map N.subtype = N ⊓ socle R M := by
  rw [← comap_subtype_socle, Submodule.map_comap_subtype]

variable (R M) in
/-- Idempotence of the socle operator: the image of `socle R (socle R M)` in `M` equals
`socle R M`. -/
theorem map_subtype_socle_socle :
    (socle R (socle R M)).map (socle R M).subtype = socle R M := by
  rw [socle_eq_top (M := socle R M), Submodule.map_subtype_top]

/-- Every essential submodule `E` of `M` contains `socle R M`. -/
theorem IsEssential.socle_le {E : Submodule R M} (hE : IsEssential E) : socle R M ≤ E :=
  TauCeti.socle_le fun _ hS ↦ hE.atom_le (isSimpleModule_iff_isAtom.mp hS)

/-- Over a module whose submodule lattice is atomic, a submodule `E` is essential in `M` if and
only if `socle R M ≤ E`. -/
theorem isEssential_iff_socle_le [IsAtomic (Submodule R M)] {E : Submodule R M} :
    IsEssential E ↔ socle R M ≤ E := by
  rw [isEssential_iff_forall_atom_le, socle_le_iff]
  exact forall_congr' fun S ↦ imp_congr_left isSimpleModule_iff_isAtom.symm

variable (R M) in
/-- Over a module whose submodule lattice is atomic, `socle R M` is an essential submodule of
`M`. -/
theorem isEssential_socle [IsAtomic (Submodule R M)] : IsEssential (socle R M) :=
  isEssential_iff_socle_le.mpr le_rfl

end Basic

section Functoriality

variable {R M M' M'' : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']

/-- For every simple `R`-module `S` and every `R`-linear map `g : S →ₗ[R] M`, the range of `g` is
contained in `socle R M`. -/
theorem range_le_socle_of_isSimpleModule {S : Type*} [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] (g : S →ₗ[R] M) :
    LinearMap.range g ≤ socle R M :=
  le_socle_iff_isSemisimpleModule.mpr (IsSemisimpleModule.range g)

/-- Every `R`-linear map `f : M →ₗ[R] M'` maps `socle R M` into `socle R M'`. -/
theorem map_socle_le (f : M →ₗ[R] M') : (socle R M).map f ≤ socle R M' := by
  rw [← LinearMap.range_domRestrict]
  exact le_socle_iff_isSemisimpleModule.mpr (IsSemisimpleModule.range (f.domRestrict (socle R M)))

/-- Every `R`-linear map `f : M →ₗ[R] M'` satisfies `socle R M ≤ (socle R M').comap f`. -/
theorem socle_le_comap (f : M →ₗ[R] M') : socle R M ≤ (socle R M').comap f :=
  Submodule.map_le_iff_le_comap.mp (map_socle_le f)

variable (R M) in
/-- The socle `socle R M` is a fully invariant submodule of `M`. -/
theorem isFullyInvariant_socle : (socle R M).IsFullyInvariant :=
  fun f ↦ socle_le_comap f

/-- Every `R`-linear equivalence `e : M ≃ₗ[R] M'` maps `socle R M` onto `socle R M'`. -/
theorem socle_map_equiv (e : M ≃ₗ[R] M') : (socle R M).map e.toLinearMap = socle R M' := by
  apply le_antisymm (map_socle_le e.toLinearMap)
  have h := Submodule.map_mono (f := e.toLinearMap) (map_socle_le e.symm.toLinearMap)
  rwa [← Submodule.map_comp, e.comp_symm, Submodule.map_id] at h

/-- Mapping `socle R M` along the coerced linear map of `e : M ≃ₗ[R] M'` yields `socle R M'`. -/
@[simp]
theorem map_socle_linearEquiv (e : M ≃ₗ[R] M') :
    (socle R M).map (e : M →ₗ[R] M') = socle R M' :=
  socle_map_equiv e

/-- Canonical `R`-linear equivalence `socle R M ≃ₗ[R] socle R M'` induced by an `R`-linear
equivalence `e : M ≃ₗ[R] M'`. -/
def socleEquiv (e : M ≃ₗ[R] M') : socle R M ≃ₗ[R] socle R M' :=
  (e.submoduleMap (socle R M)).trans (LinearEquiv.ofEq _ _ (socle_map_equiv e))

/-- Explicit characterization of `socleEquiv e` as restriction onto the mapped submodule composed
with `LinearEquiv.ofEq`. -/
theorem socleEquiv_def (e : M ≃ₗ[R] M') :
    socleEquiv e =
      (e.submoduleMap (socle R M)).trans (LinearEquiv.ofEq _ _ (socle_map_equiv e)) :=
  rfl

/-- Evaluating `socleEquiv e` on `x : socle R M` and coercing to `M'` agrees with `e x`. -/
@[simp, grind =]
theorem coe_socleEquiv_apply (e : M ≃ₗ[R] M') (x : socle R M) :
    (socleEquiv e x : M') = e x :=
  rfl

/-- Evaluating `(socleEquiv e).symm` on `y : socle R M'` and coercing to `M` agrees with
`e.symm y`. -/
@[simp, grind =]
theorem coe_socleEquiv_symm_apply (e : M ≃ₗ[R] M') (y : socle R M') :
    ((socleEquiv e).symm y : M) = e.symm y :=
  rfl

/-- Applying `socleEquiv` to the identity linear equivalence yields the identity on `socle R M`. -/
@[simp]
theorem socleEquiv_refl :
    socleEquiv (LinearEquiv.refl R M) = LinearEquiv.refl R (socle R M) := by
  ext x
  rfl

/-- Compatibility of `socleEquiv` with composition of `R`-linear equivalences. -/
theorem socleEquiv_trans (e₁ : M ≃ₗ[R] M') (e₂ : M' ≃ₗ[R] M'') :
    socleEquiv (e₁.trans e₂) = (socleEquiv e₁).trans (socleEquiv e₂) := by
  ext x
  rfl

/-- Symmetry of `socleEquiv` commutes with `LinearEquiv.symm`. -/
@[simp]
theorem socleEquiv_symm (e : M ≃ₗ[R] M') :
    (socleEquiv e).symm = socleEquiv e.symm := by
  ext y
  rfl

end Functoriality

section DirectSums

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable (R M N) in
/-- The socle of a binary product `M × N` of `R`-modules is the product submodule
`(socle R M).prod (socle R N)`. -/
@[simp]
theorem socle_prod : socle R (M × N) = (socle R M).prod (socle R N) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_prod]
  refine ⟨fun h ↦ ⟨map_socle_le (LinearMap.fst R M N) ⟨(x, y), h, rfl⟩,
    map_socle_le (LinearMap.snd R M N) ⟨(x, y), h, rfl⟩⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  have hx' : (x, (0 : N)) ∈ socle R (M × N) :=
    map_socle_le (LinearMap.inl R M N) ⟨x, hx, rfl⟩
  have hy' : ((0 : M), y) ∈ socle R (M × N) :=
    map_socle_le (LinearMap.inr R M N) ⟨y, hy, rfl⟩
  simpa using add_mem hx' hy'

/-- Membership in `socle R (M × N)` holds if and only if each coordinate lies in the socle of its
factor. -/
theorem mem_socle_prod_iff {x : M × N} :
    x ∈ socle R (M × N) ↔ x.1 ∈ socle R M ∧ x.2 ∈ socle R N := by
  rw [socle_prod, Submodule.mem_prod]

/-- For an indexed family `N` of `R`-modules, an element `x : Π₀ i, N i` lies in
`socle R (Π₀ i, N i)` if and only if `x i ∈ socle R (N i)` for every `i`. -/
@[simp]
theorem mem_socle_dfinsupp_iff {ι : Type*} {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] {x : Π₀ i, N i} :
    x ∈ socle R (Π₀ i, N i) ↔ ∀ i, x i ∈ socle R (N i) := by
  classical
  refine ⟨fun hx i ↦ map_socle_le (DFinsupp.lapply i) ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
  rw [← DFinsupp.sum_single (f := x)]
  exact Submodule.sum_mem (socle R (Π₀ i, N i)) fun i _ ↦
    map_socle_le (DFinsupp.lsingle i) ⟨x i, hx i, rfl⟩

/-- For any index type `ι` and `x : ι →₀ M`, `x ∈ socle R (ι →₀ M)` if and only if
`x i ∈ socle R M` for every `i : ι`. -/
@[simp]
theorem mem_socle_finsupp_iff {ι : Type*} {x : ι →₀ M} :
    x ∈ socle R (ι →₀ M) ↔ ∀ i, x i ∈ socle R M := by
  classical
  refine ⟨fun hx i ↦ map_socle_le (FunLike.evalLinearMap R (ι →₀ M) i) ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
  rw [← Finsupp.sum_single x]
  exact Submodule.sum_mem (socle R (ι →₀ M)) fun i _ ↦
    map_socle_le (Finsupp.lsingle i) ⟨x i, hx i, rfl⟩

end DirectSums

section Examples

/-- Over any division ring `D`, the regular left `D`-module `D` is semisimple and has socle `⊤`. -/
theorem socle_self_of_divisionRing (D : Type*) [DivisionRing D] : socle D D = ⊤ :=
  socle_eq_top

/-- Over `ℚ`, the regular module `ℚ` has socle `socle ℚ ℚ = ⊤`. -/
theorem socle_rat : socle ℚ ℚ = ⊤ :=
  socle_self_of_divisionRing ℚ

/-- Over `ℤ`, the regular module `ℤ` contains no simple submodules and has `socle ℤ ℤ = ⊥`. -/
@[simp]
theorem socle_int : socle ℤ ℤ = ⊥ := by
  rw [socle_eq_bot_iff]
  intro S hS
  have : IsSimpleModule ℤ S := hS
  obtain ⟨n, hnS, hn0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (S.nontrivial_iff_ne_bot.mp hS.nontrivial)
  let x : S := ⟨n, hnS⟩
  have h2x : (2 : ℤ) • x ≠ 0 := fun h0 ↦ by
    have : 2 * n = 0 := by simpa [x, zsmul_eq_mul] using congr_arg Subtype.val h0
    omega
  have htop : Submodule.span ℤ {(2 : ℤ) • x} = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left (mt Submodule.span_singleton_eq_bot.mp h2x)
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : x ∈ _)
  have hkn : k * (2 * n) = n := by simpa [x, zsmul_eq_mul] using congr_arg Subtype.val hk
  have h2k : (2 * k) * n = 1 * n := by rw [one_mul, Int.mul_comm 2 k, Int.mul_assoc, hkn]
  have : 2 * k = 1 := mul_right_cancel₀ hn0 h2k
  omega

end Examples

end TauCeti
