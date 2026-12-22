module

public import PaperLib.Combinatorics.AssociationScheme.ClassDimension
public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Projection

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import TauCeti.LinearAlgebra.Projection.ProdEquiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Attenuated Spaces, Graph-of-a-Map Coordinates, Association Schemes, and Class Dimension

Given a subspace $E \le V$ of a vector space $V$ over a field $F$, the *attenuated space* consists
of all $m$-dimensional subspaces $X \le V$ satisfying $X \cap E = \{0\}$. Relative to any
direct-sum complement $W \oplus E = V$, attenuated subspaces correspond bijectively to pairs
$(U, f)$ consisting of an $m$-dimensional subspace $U \le W$ and an $F$-linear map $f : U \to E$,
realized inside $V$ as the graph $\{u + f(u) : u \in U\}$.

This module develops:
1. **Attenuated subspaces and graph-of-a-map coordinates (`AssociationScheme`)**:
   `AssociationScheme.AttenuatedSubspace`, projection `AssociationScheme.attenuatedProj`,
   complement-independent projection intersection dimension
   `AssociationScheme.finrank_inf_attenuatedProj`, slope recovery
   `AssociationScheme.attenuatedSlope`, graph realization `AssociationScheme.attenuatedGraph`,
   sigma-type equivalence `AssociationScheme.attenuatedGraphEquiv`, fiber equivalence
   `AssociationScheme.attenuatedFiberEquiv`, and the intersection rank-nullity formula
   `AssociationScheme.finrank_inf_attenuatedGraph`.
2. **Exact fiber and total cardinalities (`AssociationScheme`)**:
   `AssociationScheme.natCard_attenuatedFiber` and `AssociationScheme.natCard_attenuatedSubspace`
   in terms of $q^{m \dim_F E}$ and the Gaussian binomial coefficient
   $\binom{\dim_F V - \dim_F E}{m}_q$.
3. **Symmetric association scheme of attenuated spaces (`AssociationScheme`)**:
   `AssociationScheme.AttenuatedRelIndex`, `AssociationScheme.attenuatedDiagIndex`,
   `AssociationScheme.attenuatedSchemeRel`, unique relation indexing, and
   `AssociationScheme.isSymmRelAssociationScheme_attenuatedSchemeRel` proved via transitivity of
   the stabilizer $\mathrm{GL}(V, E)$ on each relation class.
4. **Class dimension bounds and rank-one exact formula (`AssociationScheme`)**:
   the Guo–Li–Wang incidence-rank upper bound `AssociationScheme.classDim_attenuatedSchemeRel_le`
   proved via real indicator inner products on attenuated $1$-subspaces, the rank-one exact
   formula `AssociationScheme.classDim_attenuatedSchemeRel_one` reduced to
   `AssociationScheme.classDim_fiberPartitionRel`, and concrete witnesses over $\mathbb{F}_2$
   under standard Lean axioms.

## Main declarations

* `AssociationScheme.AttenuatedSubspace`, `AssociationScheme.attenuatedProj`,
  `AssociationScheme.finrank_inf_attenuatedProj`, `AssociationScheme.attenuatedSlope`,
  `AssociationScheme.attenuatedGraph`, `AssociationScheme.attenuatedGraphEquiv`,
  `AssociationScheme.attenuatedFiber`, `AssociationScheme.attenuatedFiberEquiv`,
  `AssociationScheme.finrank_inf_attenuatedGraph`.
* `AssociationScheme.natCard_attenuatedFiber`, `AssociationScheme.natCard_attenuatedSubspace`.
* `AssociationScheme.AttenuatedRelIndex`, `AssociationScheme.attenuatedDiagIndex`,
  `AssociationScheme.attenuatedSchemeRel`, `AssociationScheme.existsUnique_mem_attenuatedSchemeRel`,
  `AssociationScheme.relIndex_attenuatedSchemeRel_eq`,
  `AssociationScheme.isSymmRelAssociationScheme_attenuatedSchemeRel`.
* `AssociationScheme.classDim_attenuatedSchemeRel_le`,
  `AssociationScheme.classDim_attenuatedSchemeRel_one`,
  `AssociationScheme.attenuatedSpace_zmod_two_fin_three_witness`,
  `AssociationScheme.attenuatedSpace_zmod_two_fin_two_witness`.

## References

* Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in Finite Geometries*,
  arXiv:2608.27788 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace AssociationScheme

/-! ### Attenuated subspaces and graph-of-a-map coordinates -/

section GraphModel

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The *attenuated space* of $m$-dimensional subspaces $X \le V$ disjoint from $E \le V$. -/
abbrev AttenuatedSubspace (E : Submodule F V) (m : ℕ) : Type _ :=
  {X : Submodule F V // Module.finrank F X = m ∧ Disjoint X E}

private noncomputable def projMapEquiv {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) : X.val ≃ₗ[F] ↥(X.val.map (W.projectionOnto E hWE)) :=
  LinearEquiv.ofBijective
    (((W.projectionOnto E hWE).comp X.val.subtype).codRestrict
      (X.val.map (W.projectionOnto E hWE)) fun x ↦ Submodule.mem_map_of_mem x.property)
    ⟨fun x y hxy ↦ Subtype.ext <| sub_eq_zero.mp <| X.property.2.le_bot
      ⟨sub_mem x.property y.property, (Submodule.projectionOnto_apply_eq_zero_iff hWE).mp <| by
        simpa [map_sub] using sub_eq_zero.mpr (congrArg Subtype.val hxy)⟩,
     fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Projection of an attenuated subspace `X : AttenuatedSubspace E m` into a complement `W` along
`E`, preserving `finrank = m`. -/
noncomputable def attenuatedProj {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) : {U : Submodule F W // Module.finrank F U = m} :=
  ⟨X.val.map (W.projectionOnto E hWE), (projMapEquiv hWE X).symm.finrank_eq.trans X.property.1⟩

/-- Definitional unfolding of `AssociationScheme.attenuatedProj` on underlying submodules. -/
theorem attenuatedProj_def {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) :
    (attenuatedProj hWE X).val = X.val.map (W.projectionOnto E hWE) := by rfl

@[simp, grind =] theorem coe_attenuatedProj {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) :
    (attenuatedProj hWE X).val = X.val.map (W.projectionOnto E hWE) := by rfl

@[simp] theorem finrank_attenuatedProj {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) : Module.finrank F (attenuatedProj hWE X).val = m :=
  (attenuatedProj hWE X).property

/-- Linear isomorphism from `X.1` onto its projection `(attenuatedProj hWE X).1` along `E`. -/
noncomputable def attenuatedProjEquiv {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) : X.val ≃ₗ[F] (attenuatedProj hWE X).val :=
  projMapEquiv hWE X ≪≫ₗ
    LinearEquiv.ofEq (X.val.map (W.projectionOnto E hWE)) (attenuatedProj hWE X).val
      (coe_attenuatedProj hWE X).symm

@[simp, grind =] theorem coe_attenuatedProjEquiv_apply {W E : Submodule F V} (hWE : IsCompl W E)
    {m : ℕ} (X : AttenuatedSubspace E m) (x : X.val) :
    ((attenuatedProjEquiv hWE X x : (attenuatedProj hWE X).val) : W) =
      W.projectionOnto E hWE x.val := by rfl

/-- Taking the span with `E` of the projected subspace inside `W` recovers `X.1 ⊔ E`. -/
theorem sup_map_attenuatedProj_eq {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) :
    ((attenuatedProj hWE X).val.map W.subtype) ⊔ E = X.val ⊔ E := by
  rw [coe_attenuatedProj]
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le (fun x hx ↦ ?_) le_sup_right)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change W.projection E hWE x ∈ X.val ⊔ E
    rw [eq_sub_of_add_eq (Submodule.projection_add_projection_eq_self hWE x)]
    exact sub_mem (Submodule.mem_sup_left hx)
      (Submodule.mem_sup_right (Submodule.projection_apply_mem hWE.symm x))
  · rw [← Submodule.projection_add_projection_eq_self hWE x]
    exact add_mem (Submodule.mem_sup_left ⟨W.projectionOnto E hWE x,
      Submodule.mem_map_of_mem hx, rfl⟩)
      (Submodule.mem_sup_right (Submodule.projection_apply_mem hWE.symm x))

/-- Complement-independence of the projected intersection dimension: for any complement `W` of `E`,
the dimension of `(attenuatedProj hWE X).1 ⊓ (attenuatedProj hWE Y).1` equals
`finrank ((X.1 ⊔ E) ⊓ (Y.1 ⊔ E)) - finrank E`. -/
theorem finrank_inf_attenuatedProj [FiniteDimensional F V] {W E : Submodule F V}
    (hWE : IsCompl W E) {m : ℕ} (X Y : AttenuatedSubspace E m) :
    Module.finrank F ↥((attenuatedProj hWE X).val ⊓ (attenuatedProj hWE Y).val) =
      Module.finrank F ↥((X.val ⊔ E) ⊓ (Y.val ⊔ E)) - Module.finrank F E := by
  let U₁ : Submodule F V := (attenuatedProj hWE X).val.map W.subtype
  let U₂ : Submodule F V := (attenuatedProj hWE Y).val.map W.subtype
  have hU₁W : U₁ ≤ W := Submodule.map_subtype_le W _
  have hU₂W : U₂ ≤ W := Submodule.map_subtype_le W _
  have hinf_eq : (X.val ⊔ E) ⊓ (Y.val ⊔ E) = (U₁ ⊓ U₂) ⊔ E := by
    rw [← sup_map_attenuatedProj_eq hWE X, ← sup_map_attenuatedProj_eq hWE Y]
    refine le_antisymm (fun v ⟨hv₁, hv₂⟩ ↦ ?_)
      (le_inf (sup_le_sup_right inf_le_left E) (sup_le_sup_right inf_le_right E))
    rcases Submodule.mem_sup.mp hv₁ with ⟨u₁, hu₁, e₁, he₁, rfl⟩
    rcases Submodule.mem_sup.mp hv₂ with ⟨u₂, hu₂, e₂, he₂, heq⟩
    have hsubE : u₁ - u₂ ∈ E := by
      have : u₁ - u₂ = e₂ - e₁ := by
        calc u₁ - u₂ = (u₁ + e₁) - u₂ - e₁ := by abel
          _ = (u₂ + e₂) - u₂ - e₁ := by rw [heq]
          _ = e₂ - e₁ := by abel
      exact this ▸ sub_mem he₂ he₁
    have hu_eq : u₁ = u₂ :=
      sub_eq_zero.mp (hWE.disjoint.le_bot ⟨sub_mem (hU₁W hu₁) (hU₂W hu₂), hsubE⟩)
    exact Submodule.mem_sup.mpr ⟨u₁, ⟨hu₁, hu_eq ▸ hu₂⟩, e₁, he₁, rfl⟩
  have hdisj : Disjoint (U₁ ⊓ U₂) E := hWE.disjoint.mono_left (le_trans inf_le_left hU₁W)
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq (U₁ ⊓ U₂) E
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim_sup
  have hmap_inf : U₁ ⊓ U₂ =
      ((attenuatedProj hWE X).val ⊓ (attenuatedProj hWE Y).val).map W.subtype :=
    (Submodule.map_inf W.subtype W.injective_subtype).symm
  rw [hinf_eq, hdim_sup, hmap_inf,
    (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).symm.finrank_eq,
    Nat.add_sub_cancel]

/-- The linear slope map `(attenuatedProj hWE X).1 →ₗ[F] E` sending each projected vector `u` to
the `E`-component of the unique vector in `X.1` projecting to `u`. -/
noncomputable def attenuatedSlope {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) : (attenuatedProj hWE X).val →ₗ[F] E :=
  (E.projectionOnto W hWE.symm).comp
    (X.val.subtype.comp (attenuatedProjEquiv hWE X).symm.toLinearMap)

/-- Definitional unfolding of `AssociationScheme.attenuatedSlope`. -/
theorem attenuatedSlope_def {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) :
    attenuatedSlope hWE X =
      (E.projectionOnto W hWE.symm).comp
        (X.val.subtype.comp (attenuatedProjEquiv hWE X).symm.toLinearMap) := by rfl

private lemma add_attenuatedSlope_eq {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) (u : (attenuatedProj hWE X).val) :
    ((u.val : W) : V) + (attenuatedSlope hWE X u : V) =
      ((attenuatedProjEquiv hWE X).symm u : V) := by
  let x := (attenuatedProjEquiv hWE X).symm u
  have hu : u = attenuatedProjEquiv hWE X x := ((attenuatedProjEquiv hWE X).apply_symm_apply u).symm
  have hW : ((u.val : W) : V) = W.projection E hWE x.val := by
    rw [hu, coe_attenuatedProjEquiv_apply]; rfl
  have hE : (attenuatedSlope hWE X u : V) = E.projection W hWE.symm x.val := by
    rw [attenuatedSlope_def]; rfl
  rw [hW, hE]
  exact Submodule.projection_add_projection_eq_self hWE x.val

/-- Graph realization `{u + f u | u ∈ U}` of a linear map `f : U.1 →ₗ[F] E` over an `m`-dimensional
subspace `U.1 ≤ W`, yielding an attenuated subspace in `AttenuatedSubspace E m`. -/
def attenuatedGraph {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (U : {U : Submodule F W // Module.finrank F U = m}) (f : U.val →ₗ[F] E) :
    AttenuatedSubspace E m :=
  let φ : U.val →ₗ[F] V := W.subtype.comp U.val.subtype + E.subtype.comp f
  have hφ_inj : Function.Injective φ := fun u₁ u₂ h ↦ Subtype.ext <| sub_eq_zero.mp <|
    W.injective_subtype <| hWE.disjoint.le_bot ⟨(u₁.val - u₂.val).property, by
      have hsub : (((u₁.val - u₂.val : W) : V)) + ((f u₁ - f u₂ : E) : V) = 0 := by
        simpa [φ, map_sub, add_sub_add_comm] using sub_eq_zero.mpr h
      rw [Submodule.subtype_apply, eq_neg_of_add_eq_zero_left hsub]
      exact neg_mem (f u₁ - f u₂).property⟩
  ⟨LinearMap.range φ, (LinearMap.finrank_range_of_inj hφ_inj).trans U.property, by
    rw [disjoint_iff_inf_le]
    rintro v ⟨⟨u, rfl⟩, hvE⟩
    have huE : ((u.val : W) : V) ∈ E := by
      have : ((u.val : W) : V) = (((u.val : W) : V) + (f u : V)) - (f u : V) := by abel
      exact this ▸ sub_mem hvE (f u).property
    have hu0 : u = 0 :=
        Subtype.ext (W.injective_subtype (hWE.disjoint.le_bot ⟨u.val.property, huE⟩))
    simp [φ, hu0]⟩

/-- Definitional unfolding of `AssociationScheme.attenuatedGraph` on underlying submodules. -/
theorem attenuatedGraph_def {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (U : {U : Submodule F W // Module.finrank F U = m}) (f : U.val →ₗ[F] E) :
    (attenuatedGraph hWE U f).val =
      LinearMap.range (W.subtype.comp U.val.subtype + E.subtype.comp f) := by rfl

@[simp, grind =] theorem mem_attenuatedGraph_iff {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    {U : {U : Submodule F W // Module.finrank F U = m}} {f : U.val →ₗ[F] E} {v : V} :
    v ∈ (attenuatedGraph hWE U f).val ↔ ∃ u : U.val, ((u.val : W) : V) + (f u : V) = v := by
  rw [attenuatedGraph_def, LinearMap.mem_range]; rfl

@[simp, grind =] theorem attenuatedProj_attenuatedGraph {W E : Submodule F V} (hWE : IsCompl W E)
    {m : ℕ} (U : {U : Submodule F W // Module.finrank F U = m}) (f : U.val →ₗ[F] E) :
    attenuatedProj hWE (attenuatedGraph hWE U f) = U := by
  apply Subtype.ext; ext w
  simp only [coe_attenuatedProj, Submodule.mem_map, mem_attenuatedGraph_iff]
  refine ⟨fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ ?_, fun hw ↦ ⟨((w : W) : V) + (f ⟨w, hw⟩ : V), ⟨⟨w, hw⟩, rfl⟩, ?_⟩⟩
  · rw [← h, map_add, Submodule.projectionOnto_apply_left hWE u.val,
      Submodule.projectionOnto_apply_right hWE (f u), add_zero]
    exact u.property
  · rw [map_add, Submodule.projectionOnto_apply_left hWE w,
      Submodule.projectionOnto_apply_right hWE (f ⟨w, hw⟩), add_zero]

private lemma sigma_attenuatedProj_eq {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    {X : AttenuatedSubspace E m} {U : {U : Submodule F W // Module.finrank F U = m}}
    {f : U.val →ₗ[F] E} (hU : attenuatedProj hWE X = U)
    (hmem : ∀ u : U.val, ((u.val : W) : V) + (f u : V) ∈ X.val) :
    (⟨attenuatedProj hWE X, attenuatedSlope hWE X⟩ :
      Σ U : {U : Submodule F W // Module.finrank F U = m}, (U.val →ₗ[F] E)) = ⟨U, f⟩ := by
  subst hU
  congr 1; ext u
  let x : X.val := ⟨((u.val : W) : V) + (f u : V), hmem u⟩
  have hx : attenuatedProjEquiv hWE X x = u := Subtype.ext <| by
    rw [coe_attenuatedProjEquiv_apply, map_add, Submodule.projectionOnto_apply_left hWE u.val,
      Submodule.projectionOnto_apply_right hWE (f u), add_zero]
  rw [attenuatedSlope_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    (attenuatedProjEquiv hWE X).symm_apply_eq.mpr hx.symm]
  change (E.projectionOnto W hWE.symm (((u.val : W) : V) + (f u : V)) : V) = (f u : V)
  rw [map_add, Submodule.projectionOnto_apply_right hWE.symm u.val,
    Submodule.projectionOnto_apply_left hWE.symm (f u), zero_add]

/-- Graph-of-a-map coordinate equivalence identifying `AttenuatedSubspace E m` with pairs `(U, f)`
consisting of an `m`-dimensional subspace `U ≤ W` and a linear map `f : U →ₗ[F] E`. -/
noncomputable def attenuatedGraphEquiv {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ} :
    AttenuatedSubspace E m ≃
      Σ U : {U : Submodule F W // Module.finrank F U = m}, (U.val →ₗ[F] E) where
  toFun X := ⟨attenuatedProj hWE X, attenuatedSlope hWE X⟩
  invFun p := attenuatedGraph hWE p.1 p.2
  left_inv X := Subtype.ext <| by
    ext v; rw [mem_attenuatedGraph_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hv ↦ ⟨attenuatedProjEquiv hWE X ⟨v, hv⟩, ?_⟩⟩
    · rw [← hu]; change ((u.val : W) : V) + (attenuatedSlope hWE X u : V) ∈ X.val
      rw [add_attenuatedSlope_eq hWE X u]; exact ((attenuatedProjEquiv hWE X).symm u).property
    · change (((attenuatedProjEquiv hWE X ⟨v, hv⟩).val : W) : V) +
        (attenuatedSlope hWE X (attenuatedProjEquiv hWE X ⟨v, hv⟩) : V) = v
      rw [add_attenuatedSlope_eq hWE X, LinearEquiv.symm_apply_apply]
  right_inv := fun ⟨U, f⟩ ↦ sigma_attenuatedProj_eq hWE (attenuatedProj_attenuatedGraph hWE U f)
    fun u ↦ (mem_attenuatedGraph_iff hWE).mpr ⟨u, rfl⟩

/-- Definitional unfolding of `AssociationScheme.attenuatedGraphEquiv`. -/
theorem attenuatedGraphEquiv_def {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X : AttenuatedSubspace E m) :
    attenuatedGraphEquiv hWE X = ⟨attenuatedProj hWE X, attenuatedSlope hWE X⟩ := by rfl

@[simp, grind =] theorem attenuatedGraphEquiv_apply {W E : Submodule F V} (hWE : IsCompl W E)
    {m : ℕ} (X : AttenuatedSubspace E m) :
    attenuatedGraphEquiv hWE X = ⟨attenuatedProj hWE X, attenuatedSlope hWE X⟩ := by rfl

@[simp, grind =] theorem attenuatedGraphEquiv_symm_apply {W E : Submodule F V} (hWE : IsCompl W E)
    {m : ℕ} (p : Σ U : {U : Submodule F W // Module.finrank F U = m}, (U.val →ₗ[F] E)) :
    (attenuatedGraphEquiv hWE).symm p = attenuatedGraph hWE p.1 p.2 := by rfl

/-- The fiber of `attenuatedProj hWE` over an `m`-dimensional subspace `U` of `W`. -/
def attenuatedFiber {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (U : {U : Submodule F W // Module.finrank F U = m}) : Set (AttenuatedSubspace E m) :=
  {X | attenuatedProj hWE X = U}

/-- Definitional unfolding of `AssociationScheme.attenuatedFiber`. -/
theorem attenuatedFiber_def {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (U : {U : Submodule F W // Module.finrank F U = m}) :
    attenuatedFiber hWE U = {X | attenuatedProj hWE X = U} := by rfl

@[simp, grind =] theorem mem_attenuatedFiber {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    {U : {U : Submodule F W // Module.finrank F U = m}} {X : AttenuatedSubspace E m} :
    X ∈ attenuatedFiber hWE U ↔ attenuatedProj hWE X = U := by rfl

/-- Bijection between the projection fiber `attenuatedFiber hWE U` and `U.1 →ₗ[F] E`. -/
noncomputable def attenuatedFiberEquiv {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (U : {U : Submodule F W // Module.finrank F U = m}) :
    attenuatedFiber hWE U ≃ (U.val →ₗ[F] E) where
  toFun X :=
    (attenuatedSlope hWE X.val).comp
      (LinearEquiv.ofEq U.val (attenuatedProj hWE X.val).val
          (congrArg Subtype.val X.property.symm)).toLinearMap
  invFun f := ⟨attenuatedGraph hWE U f, attenuatedProj_attenuatedGraph hWE U f⟩
  left_inv := fun ⟨X, hX⟩ ↦ by subst hX; exact Subtype.ext ((attenuatedGraphEquiv hWE).left_inv X)
  right_inv f := LinearMap.ext fun u ↦ by
    let X := attenuatedGraph hWE U f
    have hU : attenuatedProj hWE X = U := attenuatedProj_attenuatedGraph hWE U f
    let x : X.val := ⟨((u.val : W) : V) + (f u : V), (mem_attenuatedGraph_iff hWE).mpr ⟨u, rfl⟩⟩
    have hx : (attenuatedProjEquiv hWE X x).val = u.val := by
      rw [coe_attenuatedProjEquiv_apply, map_add, Submodule.projectionOnto_apply_left hWE u.val,
        Submodule.projectionOnto_apply_right hWE (f u), add_zero]
    have hcast :
        LinearEquiv.ofEq U.val (attenuatedProj hWE X).val (congrArg Subtype.val hU.symm) u =
          attenuatedProjEquiv hWE X x := Subtype.ext hx.symm
    change attenuatedSlope hWE X
        (LinearEquiv.ofEq U.val (attenuatedProj hWE X).val (congrArg Subtype.val hU.symm) u) = f u
    rw [hcast, attenuatedSlope_def, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    change E.projectionOnto W hWE.symm (((u.val : W) : V) + (f u : V)) = f u
    rw [map_add, Submodule.projectionOnto_apply_right hWE.symm u.val,
      Submodule.projectionOnto_apply_left hWE.symm (f u), zero_add]

@[simp, grind =] theorem attenuatedFiberEquiv_symm_apply {W E : Submodule F V} (hWE : IsCompl W E)
    {m : ℕ} (U : {U : Submodule F W // Module.finrank F U = m}) (f : U.val →ₗ[F] E) :
    ((attenuatedFiberEquiv hWE U).symm f : AttenuatedSubspace E m) =
      attenuatedGraph hWE U f := by rfl

private noncomputable def infAttenuatedGraphKerEquiv {W E : Submodule F V} (hWE : IsCompl W E)
    {m : ℕ} (U T : {S : Submodule F W // Module.finrank F S = m})
    (f : U.val →ₗ[F] E) (h : T.val →ₗ[F] E) :
    LinearMap.ker
        ((f.comp (Submodule.inclusion inf_le_left)) -
          (h.comp (Submodule.inclusion inf_le_right))) ≃ₗ[F]
      ↥((attenuatedGraph hWE U f).val ⊓ (attenuatedGraph hWE T h).val) :=
  let δ : ↥(U.val ⊓ T.val) →ₗ[F] E :=
    f.comp (Submodule.inclusion inf_le_left) - h.comp (Submodule.inclusion inf_le_right)
  let ψ : LinearMap.ker δ →ₗ[F] V :=
    (W.subtype.comp ((U.val ⊓ T.val).subtype.comp (LinearMap.ker δ).subtype)) +
      E.subtype.comp (f.comp ((Submodule.inclusion inf_le_left).comp (LinearMap.ker δ).subtype))
  LinearEquiv.ofBijective
    (ψ.codRestrict ((attenuatedGraph hWE U f).val ⊓ (attenuatedGraph hWE T h).val) fun k ↦ by
      have hfh : f (Submodule.inclusion inf_le_left k.val) =
          h (Submodule.inclusion inf_le_right k.val) := sub_eq_zero.mp k.property
      refine ⟨(mem_attenuatedGraph_iff hWE).mpr ⟨Submodule.inclusion inf_le_left k.val, rfl⟩,
        (mem_attenuatedGraph_iff hWE).mpr ⟨Submodule.inclusion inf_le_right k.val, ?_⟩⟩
      change ((k.val.val : W) : V) + (h (Submodule.inclusion inf_le_right k.val) : V) =
        ((k.val.val : W) : V) + (f (Submodule.inclusion inf_le_left k.val) : V)
      rw [hfh])
    ⟨fun k₁ k₂ hk ↦ Subtype.ext <| Subtype.ext <| by
      have hW := congrArg (W.projectionOnto E hWE) (show ψ k₁ = ψ k₂ from congrArg Subtype.val hk)
      simpa [ψ, map_add, Submodule.projectionOnto_apply_left hWE,
        Submodule.projectionOnto_apply_right hWE] using hW,
     fun ⟨v, hvU, hvT⟩ ↦ by
      rcases (mem_attenuatedGraph_iff hWE).mp hvU with ⟨u, rfl⟩
      rcases (mem_attenuatedGraph_iff hWE).mp hvT with ⟨t, ht⟩
      have hu_eq_t : u.val = t.val := by
        simpa [map_add, Submodule.projectionOnto_apply_left hWE,
          Submodule.projectionOnto_apply_right hWE] using
          (congrArg (W.projectionOnto E hWE) ht).symm
      have hf_eq_h : f u = h t := by
        simpa [map_add, Submodule.projectionOnto_apply_left hWE.symm,
          Submodule.projectionOnto_apply_right hWE.symm] using
          (congrArg (E.projectionOnto W hWE.symm) ht).symm
      let a : ↥(U.val ⊓ T.val) := ⟨u.val, u.property, hu_eq_t ▸ t.property⟩
      have haU : Submodule.inclusion inf_le_left a = u := Subtype.ext rfl
      have haT : Submodule.inclusion inf_le_right a = t := Subtype.ext hu_eq_t
      refine ⟨⟨a, by
          change f (Submodule.inclusion inf_le_left a) - h (Submodule.inclusion inf_le_right a) = 0
          rw [haU, haT, hf_eq_h, sub_self]⟩, Subtype.ext ?_⟩
      change ((u.val : W) : V) + (f (Submodule.inclusion inf_le_left a) : V) =
        ((u.val : W) : V) + (f u : V)
      rw [haU]⟩

/-- Intersection rank-nullity formula for two attenuated subspaces in graph coordinates:
`finrank (X ⊓ Y) = finrank (U ⊓ T) - finrank (range (f|_{U ⊓ T} - h|_{U ⊓ T}))`. -/
theorem finrank_inf_attenuatedGraph [FiniteDimensional F V] {W E : Submodule F V}
    (hWE : IsCompl W E) {m : ℕ} (U T : {S : Submodule F W // Module.finrank F S = m})
    (f : U.val →ₗ[F] E) (h : T.val →ₗ[F] E) :
    Module.finrank F ↥((attenuatedGraph hWE U f).val ⊓ (attenuatedGraph hWE T h).val) =
      Module.finrank F ↥(U.val ⊓ T.val) -
        Module.finrank F
          (LinearMap.range
            ((f.comp (Submodule.inclusion inf_le_left)) -
              (h.comp (Submodule.inclusion inf_le_right)))) := by
  have hker := (infAttenuatedGraphKerEquiv hWE U T f h).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((f.comp (Submodule.inclusion inf_le_left)) - (h.comp (Submodule.inclusion inf_le_right)))
  omega

end GraphModel

/-! ### Exact fiber and total cardinalities -/

section Cardinality

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Every fiber of `attenuatedProj hWE` over an `m`-dimensional subspace `U ≤ W` has cardinality
`Nat.card F ^ (m * Module.finrank F E)`. -/
theorem natCard_attenuatedFiber {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (U : {U : Submodule F W // Module.finrank F U = m}) :
    Nat.card (attenuatedFiber hWE U) = Nat.card F ^ (m * Module.finrank F E) := by
  have : Finite V := Module.finite_of_finite F
  rw [Nat.card_congr (attenuatedFiberEquiv hWE U)]
  have e1 : (U.val →ₗ[F] E) ≃ (Fin (Module.finrank F U.val) → E) :=
    ((Module.finBasis F U.val).constr F).symm.toEquiv
  have e2 : E ≃ (Fin (Module.finrank F E) → F) := (Module.finBasis F E).equivFun.toEquiv
  rw [Nat.card_congr e1, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.card_congr e2, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, U.property, mul_comm]

/-- Total cardinality of `AttenuatedSubspace E m` over a finite field `F`:
`Nat.card (AttenuatedSubspace E m) = q ^ (m * finrank E) * qBinom q (finrank V - finrank E) m`. -/
theorem natCard_attenuatedSubspace (E : Submodule F V) (m : ℕ) :
    Nat.card (AttenuatedSubspace E m) =
      Nat.card F ^ (m * Module.finrank F E) *
        qBinom (Nat.card F) (Module.finrank F V - Module.finrank F E) m := by
  have heq :
      AttenuatedSubspace E m ≃
        {b : Submodule F V //
          Module.finrank F b = Module.finrank F (⊥ : Submodule F V) + m ∧ b ⊓ E = ⊥} :=
    ⟨fun X ↦ ⟨X.val, by simp [X.property.1], X.property.2.eq_bot⟩,
     fun X ↦ ⟨X.val, by simpa using X.property.1, disjoint_iff.mpr X.property.2⟩, fun _ ↦ rfl, fun
         _ ↦ rfl⟩
  rw [Nat.card_congr heq, Submodule.natCard_finrank_eq_add_and_inf_eq E ⊥ bot_le m]
  simp [finrank_bot, mul_comm]

end Cardinality

/-! ### Symmetric association scheme of attenuated spaces -/

section SchemeRelations

/-- Scoped finiteness instance for submodules of a finite-dimensional space over a finite division
ring, enabling relational association scheme predicates on `AttenuatedSubspace E m`. -/
scoped instance instFiniteSubmoduleOfFiniteDimensional {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] : Finite (Submodule F V) := by
  have : Finite V := Module.finite_of_finite F
  infer_instance

/-- Index type `{(i, j) | i ≤ min m (n - m) ∧ j ≤ min (m - i) l}` for the relation classes of the
attenuated space association scheme with quotient dimension `n`, singular dimension `l`, and
subspace dimension `m`. -/
abbrev AttenuatedRelIndex (n l m : ℕ) : Type :=
  {p : ℕ × ℕ // p.1 ≤ min m (n - m) ∧ p.2 ≤ min (m - p.1) l}

/-- Diagonal index `(0, 0)` of `AttenuatedRelIndex n l m`. -/
def attenuatedDiagIndex (n l m : ℕ) : AttenuatedRelIndex n l m :=
  ⟨(0, 0), Nat.zero_le _, Nat.zero_le _⟩

/-- Definitional unfolding of `AssociationScheme.attenuatedDiagIndex`. -/
theorem attenuatedDiagIndex_def (n l m : ℕ) :
    attenuatedDiagIndex n l m = ⟨(0, 0), Nat.zero_le _, Nat.zero_le _⟩ := by rfl

@[simp, grind =] theorem attenuatedDiagIndex_val (n l m : ℕ) :
    (attenuatedDiagIndex n l m).val = (0, 0) := by rfl

section GeneralField

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Relation family of the attenuated space scheme on `AttenuatedSubspace E m`: a pair `(X, Y)`
belongs to `attenuatedSchemeRel E m p` (for `p = ⟨(i, j), ...⟩`) when
`finrank ((X ⊔ E) ⊓ (Y ⊔ E)) - finrank E = m - i` and `finrank (X ⊓ Y) = m - i - j`. -/
def attenuatedSchemeRel (E : Submodule F V) (m : ℕ)
    (p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m) :
    Set (AttenuatedSubspace E m × AttenuatedSubspace E m) :=
  {q | Module.finrank F ↥((q.1.val ⊔ E) ⊓ (q.2.val ⊔ E)) - Module.finrank F E = m - p.val.1 ∧
    Module.finrank F ↥(q.1.val ⊓ q.2.val) = m - p.val.1 - p.val.2}

/-- Definitional unfolding of `AssociationScheme.attenuatedSchemeRel`. -/
theorem attenuatedSchemeRel_def (E : Submodule F V) (m : ℕ)
    (p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m) :
    attenuatedSchemeRel E m p =
      {q : AttenuatedSubspace E m × AttenuatedSubspace E m |
        Module.finrank F ↥((q.1.val ⊔ E) ⊓ (q.2.val ⊔ E)) - Module.finrank F E = m - p.val.1 ∧
          Module.finrank F ↥(q.1.val ⊓ q.2.val) = m - p.val.1 - p.val.2} := by rfl

@[simp, grind =] theorem mem_attenuatedSchemeRel {E : Submodule F V} {m : ℕ}
    {p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m}
    {q : AttenuatedSubspace E m × AttenuatedSubspace E m} :
    q ∈ attenuatedSchemeRel E m p ↔
      Module.finrank F ↥((q.1.val ⊔ E) ⊓ (q.2.val ⊔ E)) - Module.finrank F E = m - p.val.1 ∧
        Module.finrank F ↥(q.1.val ⊓ q.2.val) = m - p.val.1 - p.val.2 := by rfl

/-- Characterization of `attenuatedSchemeRel` via the projection `attenuatedProj hWE` onto any
complement `W` of `E`. -/
theorem mem_attenuatedSchemeRel_iff_attenuatedProj [FiniteDimensional F V] {W E : Submodule F V}
    (hWE : IsCompl W E) {m : ℕ}
    {p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m}
    {X Y : AttenuatedSubspace E m} :
    (X, Y) ∈ attenuatedSchemeRel E m p ↔
      Module.finrank F ↥((attenuatedProj hWE X).val ⊓ (attenuatedProj hWE Y).val) = m - p.val.1 ∧
        Module.finrank F ↥(X.val ⊓ Y.val) = m - p.val.1 - p.val.2 := by
  rw [mem_attenuatedSchemeRel, finrank_inf_attenuatedProj hWE X Y]

/-- Every relation `attenuatedSchemeRel E m p` is symmetric. -/
theorem symm_attenuatedSchemeRel (E : Submodule F V) (m : ℕ)
    (p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m) :
    Prod.swap ⁻¹' (attenuatedSchemeRel E m p) = attenuatedSchemeRel E m p := by
  ext ⟨X, Y⟩
  simp only [Set.mem_preimage, Prod.swap_prod_mk, mem_attenuatedSchemeRel]
  rw [inf_comm (X.val ⊔ E) (Y.val ⊔ E), inf_comm X.val Y.val]

private lemma finrank_compl_eq [FiniteDimensional F V] {W E : Submodule F V} (hWE : IsCompl W E) :
    Module.finrank F W = Module.finrank F V - Module.finrank F E := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq W E
  rw [hWE.sup_eq_top, hWE.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
  omega

/-- The `(0, 0)`-relation of `attenuatedSchemeRel` is the diagonal on `AttenuatedSubspace E m`. -/
theorem attenuatedSchemeRel_diag [FiniteDimensional F V] (E : Submodule F V) (m : ℕ) :
    attenuatedSchemeRel E m
        (attenuatedDiagIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m) =
      {q : AttenuatedSubspace E m × AttenuatedSubspace E m | q.1 = q.2} := by
  obtain ⟨W, hEW⟩ := E.exists_isCompl
  ext ⟨X, Y⟩
  rw [mem_attenuatedSchemeRel_iff_attenuatedProj hEW.symm, attenuatedDiagIndex_val,
    Set.mem_ofPred_eq]
  simp only [Nat.sub_zero]
  refine ⟨fun ⟨_, hXY⟩ ↦ Subtype.ext <|
    (Submodule.eq_of_le_of_finrank_eq inf_le_left (hXY.trans X.property.1.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (hXY.trans Y.property.1.symm)),
    fun h ↦ h ▸ by rw [inf_idem, inf_idem]; exact ⟨(attenuatedProj hEW.symm X).property,
        X.property.1⟩⟩

/-- Every pair `(X, Y)` of attenuated subspaces belongs to `attenuatedSchemeRel E m p` for a unique
parameter pair `p`. -/
theorem existsUnique_mem_attenuatedSchemeRel [FiniteDimensional F V] (E : Submodule F V) (m : ℕ)
    (X Y : AttenuatedSubspace E m) :
    ∃! p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m,
      (X, Y) ∈ attenuatedSchemeRel E m p := by
  obtain ⟨W, hEW⟩ := E.exists_isCompl
  have hWE : IsCompl W E := hEW.symm
  have hWdim : Module.finrank F W = Module.finrank F V - Module.finrank F E := finrank_compl_eq hWE
  let U := attenuatedProj hWE X
  let T := attenuatedProj hWE Y
  let f := attenuatedSlope hWE X
  let h := attenuatedSlope hWE Y
  have hm_le_n : m ≤ Module.finrank F V - Module.finrank F E :=
    U.property ▸ (Submodule.finrank_le U.val).trans_eq hWdim
  have hUT_le_m : Module.finrank F ↥(U.val ⊓ T.val) ≤ m :=
    (Submodule.finrank_mono inf_le_left).trans_eq U.property
  have hsup_le_n : Module.finrank F ↥(U.val ⊔ T.val) ≤ Module.finrank F V - Module.finrank F E :=
    (Submodule.finrank_le (U.val ⊔ T.val)).trans_eq hWdim
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U.val T.val
  rw [U.property, T.property] at hmod
  let δ : ↥(U.val ⊓ T.val) →ₗ[F] E :=
    f.comp (Submodule.inclusion inf_le_left) - h.comp (Submodule.inclusion inf_le_right)
  have hXY_dim :
      Module.finrank F ↥(X.val ⊓ Y.val) =
        Module.finrank F ↥(U.val ⊓ T.val) - Module.finrank F (LinearMap.range δ) := by
    conv_lhs => rw [← (attenuatedGraphEquiv hWE).left_inv X,
      ← (attenuatedGraphEquiv hWE).left_inv Y]
    exact finrank_inf_attenuatedGraph hWE U T f h
  have hrn := LinearMap.finrank_range_add_finrank_ker δ
  have hrange_le_l : Module.finrank F (LinearMap.range δ) ≤ Module.finrank F E :=
    Submodule.finrank_le (LinearMap.range δ)
  let i : ℕ := m - Module.finrank F ↥(U.val ⊓ T.val)
  let j : ℕ := Module.finrank F ↥(U.val ⊓ T.val) - Module.finrank F ↥(X.val ⊓ Y.val)
  refine ⟨⟨(i, j), by omega, by omega⟩, ?_, ?_⟩
  · dsimp only; rw [mem_attenuatedSchemeRel_iff_attenuatedProj hWE]
    change Module.finrank F ↥(U.val ⊓ T.val) = m - i ∧ Module.finrank F ↥(X.val ⊓ Y.val) = m - i - j
    omega
  · rintro ⟨⟨i', j'⟩, hi', hj'⟩ hmem
    rw [mem_attenuatedSchemeRel_iff_attenuatedProj hWE] at hmem
    change Module.finrank F ↥(U.val ⊓ T.val) = m - i' ∧
      Module.finrank F ↥(X.val ⊓ Y.val) = m - i' - j' at hmem
    have hi'_m : i' ≤ m := le_trans hi' (min_le_left _ _)
    have hj'_mi : j' ≤ m - i' := le_trans hj' (min_le_left _ _)
    apply Subtype.ext; apply Prod.ext <;> dsimp only <;> omega

/-- Explicit coordinate formula for `AssociationScheme.relIndex` on `attenuatedSchemeRel E m`. -/
theorem relIndex_attenuatedSchemeRel_eq [FiniteDimensional F V] (E : Submodule F V) (m : ℕ)
    (X Y : AttenuatedSubspace E m) :
    (relIndex (attenuatedSchemeRel E m) (existsUnique_mem_attenuatedSchemeRel E m) X Y).val =
      (m - (Module.finrank F ↥((X.val ⊔ E) ⊓ (Y.val ⊔ E)) - Module.finrank F E),
        (Module.finrank F ↥((X.val ⊔ E) ⊓ (Y.val ⊔ E)) - Module.finrank F E) -
          Module.finrank F ↥(X.val ⊓ Y.val)) := by
  have hp := mem_relIndex (attenuatedSchemeRel E m) (existsUnique_mem_attenuatedSchemeRel E m) X Y
  rw [mem_attenuatedSchemeRel] at hp; dsimp only at hp
  have hp1 := le_trans
    (relIndex (attenuatedSchemeRel E m) (existsUnique_mem_attenuatedSchemeRel E m) X Y).property.1
    (min_le_left _ _)
  have hp2 := le_trans
    (relIndex (attenuatedSchemeRel E m) (existsUnique_mem_attenuatedSchemeRel E m) X Y).property.2
    (min_le_left _ _)
  apply Prod.ext <;> dsimp only <;> omega

/-- Projection-coordinate formula for `AssociationScheme.relIndex` on `attenuatedSchemeRel E m`
relative to any complement `W` of `E`. -/
theorem relIndex_attenuatedSchemeRel_eq_of_isCompl [FiniteDimensional F V] {W E : Submodule F V}
    (hWE : IsCompl W E) (m : ℕ) (X Y : AttenuatedSubspace E m) :
    (relIndex (attenuatedSchemeRel E m) (existsUnique_mem_attenuatedSchemeRel E m) X Y).val =
      (m - Module.finrank F ↥((attenuatedProj hWE X).val ⊓ (attenuatedProj hWE Y).val),
        Module.finrank F ↥((attenuatedProj hWE X).val ⊓ (attenuatedProj hWE Y).val) -
          Module.finrank F ↥(X.val ⊓ Y.val)) := by
  rw [relIndex_attenuatedSchemeRel_eq, finrank_inf_attenuatedProj hWE X Y]

/-! #### $\mathrm{GL}(V, E)$ action and transitivity on relation classes -/

private def mapAttenuated {E : Submodule F V} {m : ℕ} (g : V ≃ₗ[F] V)
    (hg : E.map g.toLinearMap = E) (X : AttenuatedSubspace E m) : AttenuatedSubspace E m :=
  ⟨X.val.map g.toLinearMap,
    (Submodule.equivMapOfInjective g.toLinearMap g.injective X.val).symm.finrank_eq.trans
        X.property.1,
    disjoint_iff.mpr <| calc
      X.val.map g.toLinearMap ⊓ E = X.val.map g.toLinearMap ⊓ E.map g.toLinearMap := by rw [hg]
      _ = (X.val ⊓ E).map g.toLinearMap := (Submodule.map_inf g.toLinearMap g.injective).symm
      _ = ⊥ := by rw [X.property.2.eq_bot, Submodule.map_bot]⟩

private lemma symm_map_eq_self {E : Submodule F V} (g : V ≃ₗ[F] V)
    (hg : E.map g.toLinearMap = E) : E.map g.symm.toLinearMap = E := by
  conv_lhs => rw [← hg]
  ext x; simp

private def equivAttenuated {E : Submodule F V} {m : ℕ} (g : V ≃ₗ[F] V)
    (hg : E.map g.toLinearMap = E) : AttenuatedSubspace E m ≃ AttenuatedSubspace E m where
  toFun := mapAttenuated g hg
  invFun := mapAttenuated g.symm (symm_map_eq_self g hg)
  left_inv X := Subtype.ext (by ext x; simp [mapAttenuated])
  right_inv X := Subtype.ext (by ext x; simp [mapAttenuated])

private lemma mem_attenuatedSchemeRel_equivAttenuated {E : Submodule F V} {m : ℕ}
    (g : V ≃ₗ[F] V) (hg : E.map g.toLinearMap = E)
    {p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m}
    {X Y : AttenuatedSubspace E m} :
    (equivAttenuated g hg X, equivAttenuated g hg Y) ∈ attenuatedSchemeRel E m p ↔
      (X, Y) ∈ attenuatedSchemeRel E m p := by
  have hsup :
      (((equivAttenuated g hg X).val ⊔ E) ⊓ ((equivAttenuated g hg Y).val ⊔ E)) =
        ((X.val ⊔ E) ⊓ (Y.val ⊔ E)).map g.toLinearMap :=
    calc (X.val.map g.toLinearMap ⊔ E) ⊓ (Y.val.map g.toLinearMap ⊔ E)
        = (X.val.map g.toLinearMap ⊔ E.map g.toLinearMap) ⊓
            (Y.val.map g.toLinearMap ⊔ E.map g.toLinearMap) := by rw [hg]
      _ = (X.val ⊔ E).map g.toLinearMap ⊓ (Y.val ⊔ E).map g.toLinearMap := by
            rw [← Submodule.map_sup, ← Submodule.map_sup]
      _ = ((X.val ⊔ E) ⊓ (Y.val ⊔ E)).map g.toLinearMap :=
            (Submodule.map_inf g.toLinearMap g.injective).symm
  have hinf : ((equivAttenuated g hg X).val ⊓ (equivAttenuated g hg Y).val) =
      (X.val ⊓ Y.val).map g.toLinearMap := (Submodule.map_inf g.toLinearMap g.injective).symm
  rw [mem_attenuatedSchemeRel, mem_attenuatedSchemeRel, hsup, hinf,
    (Submodule.equivMapOfInjective g.toLinearMap g.injective _).symm.finrank_eq,
    (Submodule.equivMapOfInjective g.toLinearMap g.injective _).symm.finrank_eq]

private noncomputable def shearEquiv {W E : Submodule F V} (hWE : IsCompl W E) (ψ : W →ₗ[F] E) :
    V ≃ₗ[F] V :=
  (Submodule.prodEquivOfIsCompl W E hWE).symm ≪≫ₗ
    { toFun := fun p ↦ (p.1, p.2 - ψ p.1)
      map_add' := fun p q ↦ Prod.ext rfl (by simp [map_add]; abel)
      map_smul' := fun c p ↦ Prod.ext rfl (by simp [map_smul, smul_sub])
      invFun := fun p ↦ (p.1, p.2 + ψ p.1)
      left_inv := fun p ↦ Prod.ext rfl (sub_add_cancel p.2 (ψ p.1))
      right_inv := fun p ↦ Prod.ext rfl (add_sub_cancel_right p.2 (ψ p.1)) } ≪≫ₗ
    Submodule.prodEquivOfIsCompl W E hWE

private lemma shearEquiv_apply_add {W E : Submodule F V} (hWE : IsCompl W E) (ψ : W →ₗ[F] E)
    (w : W) (e : E) :
    shearEquiv hWE ψ ((w : V) + (e : V)) = (w : V) + ((e - ψ w : E) : V) := by
  have hsymm : (Submodule.prodEquivOfIsCompl W E hWE).symm ((w : V) + (e : V)) = (w, e) :=
    (Submodule.prodEquivOfIsCompl W E hWE).symm_apply_eq.mpr rfl
  simp [shearEquiv, hsymm]

private lemma map_shearEquiv_eq_self {W E : Submodule F V} (hWE : IsCompl W E) (ψ : W →ₗ[F] E) :
    E.map (shearEquiv hWE ψ).toLinearMap = E := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  refine ⟨fun ⟨x, hx, hxv⟩ ↦ ?_, fun hv ↦
    ⟨v, hv, by simpa using shearEquiv_apply_add hWE ψ 0 ⟨v, hv⟩⟩⟩
  have h0 := shearEquiv_apply_add hWE ψ 0 ⟨x, hx⟩
  simp only [ZeroMemClass.coe_zero, zero_add, map_zero, sub_zero] at h0
  exact hxv ▸ h0.symm ▸ hx

private lemma mapAttenuated_shearEquiv_attenuatedGraph {W E : Submodule F V} (hWE : IsCompl W E)
    (ψ : W →ₗ[F] E) {m : ℕ} (U : {S : Submodule F W // Module.finrank F S = m})
    (f : U.val →ₗ[F] E) :
    mapAttenuated (shearEquiv hWE ψ) (map_shearEquiv_eq_self hWE ψ) (attenuatedGraph hWE U f) =
      attenuatedGraph hWE U (f - ψ.comp U.val.subtype) := by
  apply Subtype.ext; ext v
  simp only [mapAttenuated, Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_attenuatedGraph_iff]
  exact ⟨fun ⟨_, ⟨u, hu⟩, hv⟩ ↦ ⟨u, hv ▸ hu ▸ (shearEquiv_apply_add hWE ψ u.val (f u)).symm⟩,
    fun ⟨u, hv⟩ ↦ ⟨((u.val : W) : V) + (f u : V), ⟨u, rfl⟩,
      hv ▸ shearEquiv_apply_add hWE ψ u.val (f u)⟩⟩

private noncomputable def diagEquiv {W E : Submodule F V} (hWE : IsCompl W E) (gW : W ≃ₗ[F] W)
    (gE : E ≃ₗ[F] E) : V ≃ₗ[F] V :=
  (Submodule.prodEquivOfIsCompl W E hWE).symm ≪≫ₗ gW.prodCongr gE ≪≫ₗ
    Submodule.prodEquivOfIsCompl W E hWE

private lemma diagEquiv_apply_add {W E : Submodule F V} (hWE : IsCompl W E) (gW : W ≃ₗ[F] W)
    (gE : E ≃ₗ[F] E) (w : W) (e : E) :
    diagEquiv hWE gW gE ((w : V) + (e : V)) = (gW w : V) + (gE e : V) := by
  have hsymm : (Submodule.prodEquivOfIsCompl W E hWE).symm ((w : V) + (e : V)) = (w, e) :=
    (Submodule.prodEquivOfIsCompl W E hWE).symm_apply_eq.mpr rfl
  simp [diagEquiv, hsymm]

private lemma map_diagEquiv_eq_self {W E : Submodule F V} (hWE : IsCompl W E) (gW : W ≃ₗ[F] W)
    (gE : E ≃ₗ[F] E) : E.map (diagEquiv hWE gW gE).toLinearMap = E := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  refine ⟨fun ⟨x, hx, hxv⟩ ↦ ?_, fun hv ↦ ⟨(gE.symm ⟨v, hv⟩ : V), (gE.symm ⟨v, hv⟩).property,
    by simpa using diagEquiv_apply_add hWE gW gE 0 (gE.symm ⟨v, hv⟩)⟩⟩
  have h0 := diagEquiv_apply_add hWE gW gE 0 ⟨x, hx⟩
  simp only [ZeroMemClass.coe_zero, zero_add, map_zero] at h0
  exact hxv ▸ h0.symm ▸ (gE ⟨x, hx⟩).property

private lemma exists_subCompl {M : Type*} [AddCommGroup M] [Module F M]
    {A B : Submodule F M} (hAB : A ≤ B) :
    ∃ D : Submodule F M, D ≤ B ∧ A ⊔ D = B ∧ Disjoint A D := by
  let A_B : Submodule F B := A.comap B.subtype
  obtain ⟨D_sub, hAD_sub⟩ := A_B.exists_isCompl
  have hAB_map : A_B.map B.subtype = A :=
    Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])
  exact ⟨D_sub.map B.subtype, Submodule.map_subtype_le B D_sub,
    by rw [← hAB_map, ← Submodule.map_sup, hAD_sub.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype],
    by rw [disjoint_iff, ← hAB_map, ← Submodule.map_inf B.subtype B.injective_subtype,
      hAD_sub.inf_eq_bot, Submodule.map_bot]⟩

private noncomputable def supEquivOfDisjoint {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {P Q : Submodule F M} {P' Q' : Submodule F N}
    (hPQ : Disjoint P Q) (hP'Q' : Disjoint P' Q') (eP : P ≃ₗ[F] P') (eQ : Q ≃ₗ[F] Q') :
    ↥(P ⊔ Q) ≃ₗ[F] ↥(P' ⊔ Q') :=
  (Submodule.prodEquivSupOfDisjoint P Q hPQ).symm ≪≫ₗ eP.prodCongr eQ ≪≫ₗ
    Submodule.prodEquivSupOfDisjoint P' Q' hP'Q'

private lemma supEquivOfDisjoint_apply_left {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {P Q : Submodule F M} {P' Q' : Submodule F N}
    (hPQ : Disjoint P Q) (hP'Q' : Disjoint P' Q') (eP : P ≃ₗ[F] P') (eQ : Q ≃ₗ[F] Q') (p : P) :
    (supEquivOfDisjoint hPQ hP'Q' eP eQ ⟨p.val, Submodule.mem_sup_left p.property⟩ : N) =
        (eP p : N) := by
  have hsymm :
      (Submodule.prodEquivSupOfDisjoint P Q hPQ).symm ⟨p.val, Submodule.mem_sup_left p.property⟩ =
        (p, 0) :=
    Submodule.prodEquivSupOfDisjoint_symm_apply_inclusion_left P Q hPQ p
  simp [supEquivOfDisjoint, hsymm, Submodule.coe_prodEquivSupOfDisjoint_apply]

private lemma supEquivOfDisjoint_apply_right {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {P Q : Submodule F M} {P' Q' : Submodule F N}
    (hPQ : Disjoint P Q) (hP'Q' : Disjoint P' Q') (eP : P ≃ₗ[F] P') (eQ : Q ≃ₗ[F] Q') (q : Q) :
    (supEquivOfDisjoint hPQ hP'Q' eP eQ ⟨q.val, Submodule.mem_sup_right q.property⟩ : N) =
        (eQ q : N) := by
  have hsymm :
      (Submodule.prodEquivSupOfDisjoint P Q hPQ).symm ⟨q.val, Submodule.mem_sup_right q.property⟩ =
        (0, q) :=
    Submodule.prodEquivSupOfDisjoint_symm_apply_inclusion_right P Q hPQ q
  simp [supEquivOfDisjoint, hsymm, Submodule.coe_prodEquivSupOfDisjoint_apply]

private noncomputable def equivOfIsCompl {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {P Q : Submodule F M} {P' Q' : Submodule F N}
    (hPQ : IsCompl P Q) (hP'Q' : IsCompl P' Q') (eP : P ≃ₗ[F] P') (eQ : Q ≃ₗ[F] Q') :
    M ≃ₗ[F] N :=
  (Submodule.prodEquivOfIsCompl P Q hPQ).symm ≪≫ₗ eP.prodCongr eQ ≪≫ₗ
    Submodule.prodEquivOfIsCompl P' Q' hP'Q'

private lemma equivOfIsCompl_apply_left {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {P Q : Submodule F M} {P' Q' : Submodule F N}
    (hPQ : IsCompl P Q) (hP'Q' : IsCompl P' Q') (eP : P ≃ₗ[F] P') (eQ : Q ≃ₗ[F] Q') (p : P) :
    equivOfIsCompl hPQ hP'Q' eP eQ p.val = (eP p : N) := by
  change (Submodule.prodEquivOfIsCompl P' Q' hP'Q'
    (eP.prodCongr eQ ((Submodule.prodEquivOfIsCompl P Q hPQ).symm p.val)) : N) = _
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left]; simp

private lemma map_eq_of_equiv_on {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (g : M ≃ₗ[F] N) {P : Submodule F M} {P' : Submodule F N}
    (eP : P ≃ₗ[F] P') (hP : ∀ p : P, g p.val = (eP p).val) : P.map g.toLinearMap = P' := by
  ext y; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hP ⟨x, hx⟩ ▸ (eP ⟨x, hx⟩).property,
    fun hy ↦ ⟨(eP.symm ⟨y, hy⟩).val, (eP.symm ⟨y, hy⟩).property,
      by rw [hP (eP.symm ⟨y, hy⟩), LinearEquiv.apply_symm_apply]⟩⟩

private lemma exists_normalForm_attenuatedPair {W E : Submodule F V} (hWE : IsCompl W E) {m : ℕ}
    (X Y : AttenuatedSubspace E m) :
    ∃ (g : V ≃ₗ[F] V) (hg : E.map g.toLinearMap = E)
      (U T : {S : Submodule F W // Module.finrank F S = m})
      (h : T.val →ₗ[F] E) (D : Submodule F W) (hDT : D ≤ T.val),
      (U.val ⊓ T.val) ⊔ D = T.val ∧ Disjoint (U.val ⊓ T.val) D ∧
      (∀ d : D, h ⟨d.val, hDT d.property⟩ = 0) ∧
      equivAttenuated g hg X = attenuatedGraph hWE U 0 ∧
      equivAttenuated g hg Y = attenuatedGraph hWE T h := by
  let U := attenuatedProj hWE X
  let T := attenuatedProj hWE Y
  let f₀ := attenuatedSlope hWE X
  let h₀ := attenuatedSlope hWE Y
  obtain ⟨D, hDT, hAD_sup, hAD_disj⟩ := exists_subCompl (inf_le_right : U.val ⊓ T.val ≤ T.val)
  have hUD_disj : Disjoint U.val D := disjoint_iff_inf_le.mpr
    fun w ⟨hwU, hwD⟩ ↦ hAD_disj.le_bot ⟨⟨hwU, hDT hwD⟩, hwD⟩
  obtain ⟨R, hUDR⟩ := (U.val ⊔ D).exists_isCompl
  let ψUD : ↥(U.val ⊔ D) →ₗ[F] E :=
    (f₀.coprod (h₀.comp (Submodule.inclusion hDT))).comp
      (Submodule.prodEquivSupOfDisjoint U.val D hUD_disj).symm.toLinearMap
  let ψ : W →ₗ[F] E := ψUD.comp ((U.val ⊔ D).projectionOnto R hUDR)
  have hψU : ψ.comp U.val.subtype = f₀ := LinearMap.ext fun u ↦ by
    have hproj := Submodule.projectionOnto_apply_of_mem_left hUDR
        (Submodule.mem_sup_left u.property)
    have hsymm :
        (Submodule.prodEquivSupOfDisjoint U.val D hUD_disj).symm
            ⟨u.val, Submodule.mem_sup_left u.property⟩ = (u, 0) :=
      Submodule.prodEquivSupOfDisjoint_symm_apply_inclusion_left U.val D hUD_disj u
    simp [ψ, ψUD, hproj, hsymm]
  have hψD : ∀ d : D, ψ d.val = h₀ ⟨d.val, hDT d.property⟩ := fun d ↦ by
    have hproj := Submodule.projectionOnto_apply_of_mem_left hUDR
        (Submodule.mem_sup_right d.property)
    have hsymm :
        (Submodule.prodEquivSupOfDisjoint U.val D hUD_disj).symm
            ⟨d.val, Submodule.mem_sup_right d.property⟩ = (0, d) :=
      Submodule.prodEquivSupOfDisjoint_symm_apply_inclusion_right U.val D hUD_disj d
    simp only [ψ, ψUD, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hproj, hsymm,
      LinearMap.coprod_apply, map_zero, zero_add]; rfl
  refine ⟨shearEquiv hWE ψ, map_shearEquiv_eq_self hWE ψ, U, T, h₀ - ψ.comp T.val.subtype,
    D, hDT, hAD_sup, hAD_disj, fun d ↦ by simp [hψD d], ?_, ?_⟩
  · calc equivAttenuated (shearEquiv hWE ψ) (map_shearEquiv_eq_self hWE ψ) X
        = mapAttenuated (shearEquiv hWE ψ) (map_shearEquiv_eq_self hWE ψ)
            (attenuatedGraph hWE U f₀) :=
              congrArg _ ((attenuatedGraphEquiv hWE).left_inv X).symm
      _ = attenuatedGraph hWE U 0 := by
            rw [mapAttenuated_shearEquiv_attenuatedGraph, hψU, sub_self]
  · calc equivAttenuated (shearEquiv hWE ψ) (map_shearEquiv_eq_self hWE ψ) Y
        = mapAttenuated (shearEquiv hWE ψ) (map_shearEquiv_eq_self hWE ψ)
            (attenuatedGraph hWE T h₀) :=
              congrArg _ ((attenuatedGraphEquiv hWE).left_inv Y).symm
      _ = attenuatedGraph hWE T (h₀ - ψ.comp T.val.subtype) :=
            mapAttenuated_shearEquiv_attenuatedGraph hWE ψ T h₀

private lemma exists_decomposition_normalForm [FiniteDimensional F V] {W E : Submodule F V}
    (hWE : IsCompl W E) {m : ℕ}
    {p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m}
    (U T : {S : Submodule F W // Module.finrank F S = m}) (φ : T.val →ₗ[F] E)
    (D : Submodule F W) (hDT : D ≤ T.val) (hAD_sup : (U.val ⊓ T.val) ⊔ D = T.val)
    (hAD_disj : Disjoint (U.val ⊓ T.val) D)
    (hmem : (attenuatedGraph hWE U 0, attenuatedGraph hWE T φ) ∈ attenuatedSchemeRel E m p) :
    ∃ (K B C R : Submodule F W) (hKT : K ≤ T.val) (hBT : B ≤ T.val),
      K ⊔ B = U.val ⊓ T.val ∧ Disjoint K B ∧ (U.val ⊓ T.val) ⊔ C = U.val ∧
          Disjoint (U.val ⊓ T.val) C ∧
      Disjoint U.val D ∧ IsCompl (U.val ⊔ D) R ∧
      Module.finrank F K = m - p.val.1 - p.val.2 ∧ Module.finrank F B = p.val.2 ∧
      Module.finrank F C = p.val.1 ∧ Module.finrank F D = p.val.1 ∧
      Module.finrank F R = Module.finrank F W - (m + p.val.1) ∧
      (∀ k : K, φ ⟨k.val, hKT k.property⟩ = 0) ∧
          Function.Injective (φ.comp (Submodule.inclusion hBT)) := by
  rw [mem_attenuatedSchemeRel_iff_attenuatedProj hWE, attenuatedProj_attenuatedGraph,
    attenuatedProj_attenuatedGraph, finrank_inf_attenuatedGraph hWE] at hmem
  let A : Submodule F W := U.val ⊓ T.val
  let α : A →ₗ[F] E := φ.comp (Submodule.inclusion inf_le_right)
  have hdim_A : Module.finrank F A = m - p.val.1 := hmem.1
  have hrng_eq : LinearMap.range ((0 : U.val →ₗ[F] E).comp (Submodule.inclusion inf_le_left) - α) =
      LinearMap.range α := by
    ext e; simp only [LinearMap.zero_comp, zero_sub, LinearMap.mem_range, LinearMap.neg_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨-a, by rw [map_neg, ha]⟩,
      fun ⟨a, ha⟩ ↦ ⟨-a, by rw [map_neg, neg_neg, ha]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker α
  have hp1_le : p.val.1 ≤ m := le_trans p.property.1 (min_le_left _ _)
  have hp2_le : p.val.2 ≤ m - p.val.1 := le_trans p.property.2 (min_le_left _ _)
  have hdim_rng : Module.finrank F (LinearMap.range α) = p.val.2 := by
    have h2 : Module.finrank F A - Module.finrank F (LinearMap.range α) =
        m - p.val.1 - p.val.2 := by
      rw [← hrng_eq]; exact hmem.2
    omega
  obtain ⟨B_sub, hKB_sub⟩ := (LinearMap.ker α).exists_isCompl
  let K : Submodule F W := (LinearMap.ker α).map A.subtype
  let B : Submodule F W := B_sub.map A.subtype
  have hKT : K ≤ T.val := le_trans (Submodule.map_subtype_le A _) inf_le_right
  have hBT : B ≤ T.val := le_trans (Submodule.map_subtype_le A _) inf_le_right
  have hKB_sup : K ⊔ B = A := by
    rw [← Submodule.map_sup, hKB_sub.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have hKB_disj : Disjoint K B := by
    rw [disjoint_iff, ← Submodule.map_inf A.subtype A.injective_subtype,
      hKB_sub.inf_eq_bot, Submodule.map_bot]
  have hK_dim : Module.finrank F K = m - p.val.1 - p.val.2 := by
    rw [(Submodule.equivMapOfInjective A.subtype A.injective_subtype _).symm.finrank_eq]; omega
  have hB_dim : Module.finrank F B = p.val.2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq K B
    rw [hKB_sup, hKB_disj.eq_bot, finrank_bot, add_zero, hdim_A, hK_dim] at hsup; omega
  obtain ⟨C, -, hAC_sup, hAC_disj⟩ := exists_subCompl (inf_le_left : A ≤ U.val)
  have hC_dim : Module.finrank F C = p.val.1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq A C
    rw [hAC_sup, hAC_disj.eq_bot, finrank_bot, add_zero, U.property, hdim_A] at hsup; omega
  have hD_dim : Module.finrank F D = p.val.1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq A D
    rw [hAD_sup, hAD_disj.eq_bot, finrank_bot, add_zero, T.property, hdim_A] at hsup; omega
  have hUD_disj : Disjoint U.val D := disjoint_iff_inf_le.mpr
    fun w ⟨hwU, hwD⟩ ↦ hAD_disj.le_bot ⟨⟨hwU, hDT hwD⟩, hwD⟩
  obtain ⟨R, hUDR⟩ := (U.val ⊔ D).exists_isCompl
  have hR_dim : Module.finrank F R = Module.finrank F W - (m + p.val.1) := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (U.val ⊔ D) R
    have hd := Submodule.finrank_sup_add_finrank_inf_eq U.val D
    rw [hUDR.sup_eq_top, hUDR.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hs
    rw [hUD_disj.eq_bot, finrank_bot, add_zero, U.property, hD_dim] at hd; omega
  refine ⟨K, B, C, R, hKT, hBT, hKB_sup, hKB_disj, hAC_sup, hAC_disj, hUD_disj, hUDR,
    hK_dim, hB_dim, hC_dim, hD_dim, hR_dim, fun ⟨_, a, ha, hae⟩ ↦ hae ▸ ha, fun b₁ b₂ hb ↦ ?_⟩
  apply Subtype.ext
  rcases (b₁ - b₂).property with ⟨a, haB, ha_eq⟩
  have ha_ker : a ∈ LinearMap.ker α := by
    change φ ⟨a.val, a.property.2⟩ = 0
    have hsub_eq : (⟨a.val, a.property.2⟩ : T.val) = Submodule.inclusion hBT (b₁ - b₂) :=
        Subtype.ext ha_eq
    rw [hsub_eq, map_sub, map_sub]; exact sub_eq_zero.mpr hb
  rw [hKB_sub.disjoint.le_bot ⟨ha_ker, haB⟩] at ha_eq
  exact sub_eq_zero.mp ha_eq.symm

private lemma exists_diagEquiv_normalForm [FiniteDimensional F V] {W E : Submodule F V}
    (hWE : IsCompl W E) {m : ℕ}
    {p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m}
    {U₁ T₁ U₂ T₂ : {S : Submodule F W // Module.finrank F S = m}}
    {φ₁ : T₁.val →ₗ[F] E} {φ₂ : T₂.val →ₗ[F] E}
    {D₁ D₂ : Submodule F W} {hD₁T₁ : D₁ ≤ T₁.val} {hD₂T₂ : D₂ ≤ T₂.val}
    (hAD₁_sup : (U₁.val ⊓ T₁.val) ⊔ D₁ = T₁.val) (hAD₁_disj : Disjoint (U₁.val ⊓ T₁.val) D₁)
    (hφ₁D₁ : ∀ d : D₁, φ₁ ⟨d.val, hD₁T₁ d.property⟩ = 0)
    (hAD₂_sup : (U₂.val ⊓ T₂.val) ⊔ D₂ = T₂.val) (hAD₂_disj : Disjoint (U₂.val ⊓ T₂.val) D₂)
    (hφ₂D₂ : ∀ d : D₂, φ₂ ⟨d.val, hD₂T₂ d.property⟩ = 0)
    (hmem₁ : (attenuatedGraph hWE U₁ 0, attenuatedGraph hWE T₁ φ₁) ∈ attenuatedSchemeRel E m p)
    (hmem₂ : (attenuatedGraph hWE U₂ 0, attenuatedGraph hWE T₂ φ₂) ∈ attenuatedSchemeRel E m p) :
    ∃ (g : V ≃ₗ[F] V) (hg : E.map g.toLinearMap = E),
      equivAttenuated g hg (attenuatedGraph hWE U₁ 0) = attenuatedGraph hWE U₂ 0 ∧
      equivAttenuated g hg (attenuatedGraph hWE T₁ φ₁) = attenuatedGraph hWE T₂ φ₂ := by
  obtain ⟨K₁, B₁, C₁, R₁, hK₁T₁, hB₁T₁, hKB₁_sup, hKB₁_disj, hAC₁_sup, hAC₁_disj, hUD₁_disj,
    hUDR₁, hK₁_dim, hB₁_dim, hC₁_dim, hD₁_dim, hR₁_dim, hφ₁K₁, hβ₁_inj⟩ :=
    exists_decomposition_normalForm hWE U₁ T₁ φ₁ D₁ hD₁T₁ hAD₁_sup hAD₁_disj hmem₁
  obtain ⟨K₂, B₂, C₂, R₂, hK₂T₂, hB₂T₂, hKB₂_sup, hKB₂_disj, hAC₂_sup, hAC₂_disj, hUD₂_disj,
    hUDR₂, hK₂_dim, hB₂_dim, hC₂_dim, hD₂_dim, hR₂_dim, hφ₂K₂, hβ₂_inj⟩ :=
    exists_decomposition_normalForm hWE U₂ T₂ φ₂ D₂ hD₂T₂ hAD₂_sup hAD₂_disj hmem₂
  let eK := LinearEquiv.ofFinrankEq K₁ K₂ (hK₁_dim.trans hK₂_dim.symm)
  let eB := LinearEquiv.ofFinrankEq B₁ B₂ (hB₁_dim.trans hB₂_dim.symm)
  let eC := LinearEquiv.ofFinrankEq C₁ C₂ (hC₁_dim.trans hC₂_dim.symm)
  let eD := LinearEquiv.ofFinrankEq D₁ D₂ (hD₁_dim.trans hD₂_dim.symm)
  let eR := LinearEquiv.ofFinrankEq R₁ R₂ (hR₁_dim.trans hR₂_dim.symm)
  let eA := LinearEquiv.ofEq (U₁.val ⊓ T₁.val) (K₁ ⊔ B₁) hKB₁_sup.symm ≪≫ₗ
    supEquivOfDisjoint hKB₁_disj hKB₂_disj eK eB ≪≫ₗ
    LinearEquiv.ofEq (K₂ ⊔ B₂) (U₂.val ⊓ T₂.val) hKB₂_sup
  let eU := LinearEquiv.ofEq U₁.val ((U₁.val ⊓ T₁.val) ⊔ C₁) hAC₁_sup.symm ≪≫ₗ
    supEquivOfDisjoint hAC₁_disj hAC₂_disj eA eC ≪≫ₗ
    LinearEquiv.ofEq ((U₂.val ⊓ T₂.val) ⊔ C₂) U₂.val hAC₂_sup
  let eUD := supEquivOfDisjoint hUD₁_disj hUD₂_disj eU eD
  let gW : W ≃ₗ[F] W := equivOfIsCompl hUDR₁ hUDR₂ eUD eR
  have hgW_U : ∀ u : U₁.val, gW u.val = (eU u).val := fun u ↦
    (equivOfIsCompl_apply_left hUDR₁ hUDR₂ eUD eR ⟨u.val, Submodule.mem_sup_left u.property⟩).trans
      (supEquivOfDisjoint_apply_left hUD₁_disj hUD₂_disj eU eD u)
  have hgW_D : ∀ d : D₁, gW d.val = (eD d).val := fun d ↦
    (equivOfIsCompl_apply_left hUDR₁ hUDR₂ eUD eR ⟨d.val, Submodule.mem_sup_right d.property⟩).trans
      (supEquivOfDisjoint_apply_right hUD₁_disj hUD₂_disj eU eD d)
  have hgW_A : ∀ a : ↥(U₁.val ⊓ T₁.val), gW a.val = (eA a).val := fun a ↦
    (hgW_U ⟨a.val, a.property.1⟩).trans (supEquivOfDisjoint_apply_left hAC₁_disj hAC₂_disj eA eC a)
  have hgW_K : ∀ k : K₁, gW k.val = (eK k).val := fun k ↦
    (hgW_A ⟨k.val, hKB₁_sup ▸ Submodule.mem_sup_left k.property⟩).trans
      (supEquivOfDisjoint_apply_left hKB₁_disj hKB₂_disj eK eB k)
  have hgW_B : ∀ b : B₁, gW b.val = (eB b).val := fun b ↦
    (hgW_A ⟨b.val, hKB₁_sup ▸ Submodule.mem_sup_right b.property⟩).trans
      (supEquivOfDisjoint_apply_right hKB₁_disj hKB₂_disj eK eB b)
  have hmap_U : U₁.val.map gW.toLinearMap = U₂.val := map_eq_of_equiv_on gW eU hgW_U
  have hmap_T : T₁.val.map gW.toLinearMap = T₂.val := by
    rw [← hAD₁_sup, Submodule.map_sup, map_eq_of_equiv_on gW eA hgW_A,
      map_eq_of_equiv_on gW eD hgW_D, hAD₂_sup]
  let β₁ : B₁ →ₗ[F] E := φ₁.comp (Submodule.inclusion hB₁T₁)
  let β₂ : B₂ →ₗ[F] E := φ₂.comp (Submodule.inclusion hB₂T₂)
  let eRng₁ := LinearEquiv.ofInjective β₁ hβ₁_inj
  let eRng₂ := LinearEquiv.ofInjective β₂ hβ₂_inj
  let eRng := eRng₁.symm ≪≫ₗ eB ≪≫ₗ eRng₂
  obtain ⟨E₁', hEE₁'⟩ := (LinearMap.range β₁).exists_isCompl
  obtain ⟨E₂', hEE₂'⟩ := (LinearMap.range β₂).exists_isCompl
  have hE'_dim : Module.finrank F E₁' = Module.finrank F E₂' := by
    have hs₁ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range β₁) E₁'
    have hs₂ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range β₂) E₂'
    rw [hEE₁'.sup_eq_top, hEE₁'.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      ← eRng₁.finrank_eq, hB₁_dim] at hs₁
    rw [hEE₂'.sup_eq_top, hEE₂'.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      ← eRng₂.finrank_eq, hB₂_dim] at hs₂; omega
  let gE : E ≃ₗ[F] E :=
    equivOfIsCompl hEE₁' hEE₂' eRng (LinearEquiv.ofFinrankEq E₁' E₂' hE'_dim)
  have hgE_B : ∀ b : B₁, gE (β₁ b) = β₂ (eB b) := fun b ↦
    (equivOfIsCompl_apply_left hEE₁' hEE₂' eRng _ (eRng₁ b)).trans (by simp [eRng, eRng₂])
  have hcompat : ∀ t : T₁.val,
      gE (φ₁ t) = φ₂ ⟨gW t.val, hmap_T ▸ Submodule.mem_map_of_mem t.property⟩ := fun t ↦ by
    have ht_mem : t.val ∈ (K₁ ⊔ B₁) ⊔ D₁ := by rw [hKB₁_sup, hAD₁_sup]; exact t.property
    rcases Submodule.mem_sup.mp ht_mem with ⟨ab, hab, d, hd, habd⟩
    rcases Submodule.mem_sup.mp hab with ⟨k, hk, b, hb, hkb⟩
    have ht_val : t.val = k + b + d := by rw [← habd, ← hkb]
    have ht_eq : t = ⟨k, hK₁T₁ hk⟩ + ⟨b, hB₁T₁ hb⟩ + ⟨d, hD₁T₁ hd⟩ := Subtype.ext ht_val
    have hgWt_eq :
        (⟨gW t.val, hmap_T ▸ Submodule.mem_map_of_mem t.property⟩ : T₂.val) =
          ⟨(eK ⟨k, hk⟩).val, hK₂T₂ (eK ⟨k, hk⟩).property⟩ +
              ⟨(eB ⟨b, hb⟩).val, hB₂T₂ (eB ⟨b, hb⟩).property⟩ +
            ⟨(eD ⟨d, hd⟩).val, hD₂T₂ (eD ⟨d, hd⟩).property⟩ := Subtype.ext <| by
      change gW t.val = (eK ⟨k, hk⟩).val + (eB ⟨b, hb⟩).val + (eD ⟨d, hd⟩).val
      rw [ht_val, map_add, map_add, hgW_K ⟨k, hk⟩, hgW_B ⟨b, hb⟩, hgW_D ⟨d, hd⟩]
    rw [hgWt_eq, ht_eq]
    simp only [map_add, hφ₁K₁ ⟨k, hk⟩, hφ₁D₁ ⟨d, hd⟩, hφ₂K₂ (eK ⟨k, hk⟩), hφ₂D₂ (eD ⟨d, hd⟩),
      zero_add, add_zero]
    exact hgE_B ⟨b, hb⟩
  refine ⟨diagEquiv hWE gW gE, map_diagEquiv_eq_self hWE gW gE, ?_, ?_⟩
  · apply Subtype.ext; ext v
    simp only [equivAttenuated, Equiv.coe_fn_mk, mapAttenuated, Submodule.mem_map,
      LinearEquiv.coe_toLinearMap, mem_attenuatedGraph_iff, LinearMap.zero_apply,
      ZeroMemClass.coe_zero]
    refine ⟨fun ⟨_, ⟨u, hu⟩, hv⟩ ↦ ⟨⟨gW u.val, hmap_U ▸ Submodule.mem_map_of_mem u.property⟩,
        by simpa [← hv, ← hu] using (diagEquiv_apply_add hWE gW gE u.val 0).symm⟩,
      fun ⟨u₂, hv⟩ ↦ ?_⟩
    have hu₁ : gW.symm u₂.val ∈ U₁.val := by
      rcases (show u₂.val ∈ U₁.val.map gW.toLinearMap from hmap_U.symm ▸ u₂.property) with ⟨u₁,
          hu₁, hu_eq⟩
      exact (LinearEquiv.symm_apply_eq gW).mpr hu_eq.symm ▸ hu₁
    exact ⟨((gW.symm u₂.val : W) : V) + (0 : V), ⟨⟨gW.symm u₂.val, hu₁⟩, rfl⟩,
      by simpa [← hv] using diagEquiv_apply_add hWE gW gE (gW.symm u₂.val) 0⟩
  · apply Subtype.ext; ext v
    simp only [equivAttenuated, Equiv.coe_fn_mk, mapAttenuated, Submodule.mem_map,
      LinearEquiv.coe_toLinearMap, mem_attenuatedGraph_iff]
    refine ⟨fun ⟨_, ⟨t, ht⟩, hv⟩ ↦ ⟨⟨gW t.val, hmap_T ▸ Submodule.mem_map_of_mem t.property⟩,
        by rw [← hv, ← ht, diagEquiv_apply_add, hcompat t]⟩,
      fun ⟨t₂, hv⟩ ↦ ?_⟩
    have ht₁ : gW.symm t₂.val ∈ T₁.val := by
      rcases (show t₂.val ∈ T₁.val.map gW.toLinearMap from hmap_T.symm ▸ t₂.property) with ⟨t₁,
          ht₁, ht_eq⟩
      exact (LinearEquiv.symm_apply_eq gW).mpr ht_eq.symm ▸ ht₁
    let t₁ : T₁.val := ⟨gW.symm t₂.val, ht₁⟩
    refine ⟨((t₁.val : W) : V) + (φ₁ t₁ : V), ⟨t₁, rfl⟩, ?_⟩
    have ht₂_eq : (⟨gW t₁.val, hmap_T ▸ Submodule.mem_map_of_mem t₁.property⟩ : T₂.val) = t₂ :=
      Subtype.ext (gW.apply_symm_apply t₂.val)
    rw [diagEquiv_apply_add, hcompat t₁, ht₂_eq, LinearEquiv.apply_symm_apply, hv]

private theorem exists_equivAttenuated_of_mem_attenuatedSchemeRel [FiniteDimensional F V]
    {E : Submodule F V} {m : ℕ}
    {p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m}
    {X₁ Y₁ X₂ Y₂ : AttenuatedSubspace E m}
    (h₁ : (X₁, Y₁) ∈ attenuatedSchemeRel E m p) (h₂ : (X₂, Y₂) ∈ attenuatedSchemeRel E m p) :
    ∃ (g : V ≃ₗ[F] V) (hg : E.map g.toLinearMap = E),
      equivAttenuated g hg X₁ = X₂ ∧ equivAttenuated g hg Y₁ = Y₂ := by
  obtain ⟨W, hEW⟩ := E.exists_isCompl
  have hWE : IsCompl W E := hEW.symm
  obtain ⟨g₁, hg₁, U₁, T₁, φ₁, D₁, hD₁T₁, hAD₁_sup, hAD₁_disj, hφ₁D₁, hX₁, hY₁⟩ :=
    exists_normalForm_attenuatedPair hWE X₁ Y₁
  obtain ⟨g₂, hg₂, U₂, T₂, φ₂, D₂, hD₂T₂, hAD₂_sup, hAD₂_disj, hφ₂D₂, hX₂, hY₂⟩ :=
    exists_normalForm_attenuatedPair hWE X₂ Y₂
  obtain ⟨g₀, hg₀, hX₀_eq, hY₀_eq⟩ := exists_diagEquiv_normalForm hWE hAD₁_sup hAD₁_disj hφ₁D₁
    hAD₂_sup hAD₂_disj hφ₂D₂
    (hX₁ ▸ hY₁ ▸ (mem_attenuatedSchemeRel_equivAttenuated g₁ hg₁).mpr h₁)
    (hX₂ ▸ hY₂ ▸ (mem_attenuatedSchemeRel_equivAttenuated g₂ hg₂).mpr h₂)
  let g := g₁ ≪≫ₗ g₀ ≪≫ₗ g₂.symm
  have hg : E.map g.toLinearMap = E := by
    change E.map (g₂.symm.toLinearMap.comp (g₀.toLinearMap.comp g₁.toLinearMap)) = E
    rw [Submodule.map_comp, Submodule.map_comp, hg₁, hg₀, symm_map_eq_self g₂ hg₂]
  have hcomp : ∀ Z : AttenuatedSubspace E m,
      equivAttenuated g hg Z =
        (equivAttenuated g₂ hg₂).symm (equivAttenuated g₀ hg₀ (equivAttenuated g₁ hg₁ Z)) :=
    fun Z ↦ Subtype.ext (by
      change Z.val.map (g₂.symm.toLinearMap.comp (g₀.toLinearMap.comp g₁.toLinearMap)) =
        ((Z.val.map g₁.toLinearMap).map g₀.toLinearMap).map g₂.symm.toLinearMap
      rw [Submodule.map_comp, Submodule.map_comp])
  exact ⟨g, hg, by rw [hcomp, hX₁, hX₀_eq, ← hX₂, Equiv.symm_apply_apply],
    by rw [hcomp, hY₁, hY₀_eq, ← hY₂, Equiv.symm_apply_apply]⟩

/-- Every valid parameter pair `p : AttenuatedRelIndex n l m` is realized by a pair of attenuated
subspaces whenever `m ≤ finrank V - finrank E`. -/
theorem nonempty_attenuatedSchemeRel [FiniteDimensional F V] (E : Submodule F V) {m : ℕ}
    (hm : m ≤ Module.finrank F V - Module.finrank F E)
    (p : AttenuatedRelIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m) :
    (attenuatedSchemeRel E m p).Nonempty := by
  obtain ⟨W, hEW⟩ := E.exists_isCompl
  have hWE : IsCompl W E := hEW.symm
  have hWdim : Module.finrank F W = Module.finrank F V - Module.finrank F E := finrank_compl_eq hWE
  rcases p with ⟨⟨i, j⟩, hi, hj⟩
  have hi_m := le_trans hi (min_le_left _ _)
  have hi_nm := le_trans hi (min_le_right _ _)
  have hj_mi := le_trans hj (min_le_left _ _)
  have hj_l := le_trans hj (min_le_right _ _)
  obtain ⟨U₀, -, hU₀_dim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F W) (h := m)
    (by rw [finrank_top, hWdim]; exact hm)
  obtain ⟨A₀, hA₀U₀, hA₀_dim⟩ := Submodule.exists_le_and_finrank_eq U₀ (h := m - i)
    (by rw [hU₀_dim]; omega)
  obtain ⟨T₀, hT₀_dim', hT₀U₀⟩ := Submodule.exists_finrank_eq_add_and_inf_eq U₀ A₀ hA₀U₀
    (d := i) (by rw [hWdim, hU₀_dim]; exact hi_nm)
  have hT₀_dim : Module.finrank F T₀ = m := by rw [hT₀_dim', hA₀_dim]; omega
  have hUT_eq : U₀ ⊓ T₀ = A₀ := by rw [inf_comm, hT₀U₀]
  obtain ⟨B₀, -, hB₀_dim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F A₀) (h := j)
    (by rw [finrank_top, hA₀_dim]; exact hj_mi)
  obtain ⟨E₀, -, hE₀_dim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F E) (h := j)
    (by rw [finrank_top]; exact hj_l)
  obtain ⟨B₀', hBB₀'⟩ := B₀.exists_isCompl
  let A_T : Submodule F T₀ := A₀.comap T₀.subtype
  have hAT_le : A₀ ≤ T₀ := hUT_eq ▸ inf_le_right
  obtain ⟨A_T', hATA_T'⟩ := A_T.exists_isCompl
  let eBE := LinearEquiv.ofFinrankEq B₀ E₀ (hB₀_dim.trans hE₀_dim.symm)
  let hA₀ : A₀ →ₗ[F] E := E₀.subtype.comp (eBE.toLinearMap.comp (B₀.projectionOnto B₀' hBB₀'))
  let eAT : A_T ≃ₗ[F] A₀ :=
    Submodule.equivMapOfInjective T₀.subtype T₀.injective_subtype A_T ≪≫ₗ
      LinearEquiv.ofEq (A_T.map T₀.subtype) A₀
        (Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype]))
  let h₀ : T₀ →ₗ[F] E := hA₀.comp (eAT.toLinearMap.comp (A_T.projectionOnto A_T' hATA_T'))
  refine ⟨(attenuatedGraph hWE ⟨U₀, hU₀_dim⟩ 0, attenuatedGraph hWE ⟨T₀, hT₀_dim⟩ h₀), ?_⟩
  rw [mem_attenuatedSchemeRel_iff_attenuatedProj hWE, attenuatedProj_attenuatedGraph,
    attenuatedProj_attenuatedGraph, finrank_inf_attenuatedGraph hWE]
  let δ : ↥(U₀ ⊓ T₀) →ₗ[F] E :=
    (0 : U₀ →ₗ[F] E).comp (Submodule.inclusion inf_le_left) -
      h₀.comp (Submodule.inclusion inf_le_right)
  have hrng_eq : LinearMap.range δ = E₀ := by
    ext e
    simp only [δ, LinearMap.zero_comp, zero_sub, LinearMap.mem_range, LinearMap.neg_apply,
      LinearMap.comp_apply]
    refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ neg_mem (eBE (B₀.projectionOnto B₀' hBB₀'
      (eAT (A_T.projectionOnto A_T' hATA_T'
          (Submodule.inclusion inf_le_right u))))).property, fun he ↦ ?_⟩
    let b : B₀ := eBE.symm ⟨-e, neg_mem he⟩
    have hbA : b.val.val ∈ U₀ ⊓ T₀ := hUT_eq.symm ▸ b.val.property
    refine ⟨⟨b.val.val, hbA⟩, ?_⟩
    have hh₀ : h₀ (Submodule.inclusion inf_le_right ⟨b.val.val, hbA⟩) = -e := by
      change (E₀.subtype (eBE (B₀.projectionOnto B₀' hBB₀'
        (eAT (A_T.projectionOnto A_T' hATA_T' ⟨b.val.val, hAT_le b.val.property⟩))))) = -e
      rw [Submodule.projectionOnto_apply_of_mem_left hATA_T' (show _ ∈ A_T from b.val.property)]
      change (E₀.subtype (eBE (B₀.projectionOnto B₀' hBB₀' b.val))) = -e
      rw [Submodule.projectionOnto_apply_left hBB₀' b]; simp [b]
    rw [hh₀, neg_neg]
  change Module.finrank F ↥(U₀ ⊓ T₀) = m - i ∧
    Module.finrank F ↥(U₀ ⊓ T₀) - Module.finrank F (LinearMap.range δ) = m - i - j
  rw [hrng_eq, hUT_eq, hA₀_dim, hE₀_dim]
  exact ⟨rfl, rfl⟩

end GeneralField

/-- Over a finite field `F`, whenever `m ≤ finrank V - finrank E`, the attenuated space relations
`attenuatedSchemeRel E m` form a symmetric relational association scheme. -/
theorem isSymmRelAssociationScheme_attenuatedSchemeRel {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (E : Submodule F V) {m : ℕ}
    (hm : m ≤ Module.finrank F V - Module.finrank F E) :
    IsSymmRelAssociationScheme
      (attenuatedDiagIndex (Module.finrank F V - Module.finrank F E) (Module.finrank F E) m)
      (attenuatedSchemeRel E m) := by
  rw [isSymmRelAssociationScheme_iff, isRelAssociationScheme_iff]
  refine ⟨⟨nonempty_attenuatedSchemeRel E hm, existsUnique_mem_attenuatedSchemeRel E m,
    attenuatedSchemeRel_diag E m, fun p ↦ ⟨p, symm_attenuatedSchemeRel E m p⟩, ?_⟩,
    symm_attenuatedSchemeRel E m⟩
  intro p₁ p₂ p₃
  obtain ⟨⟨X₀, Y₀⟩, h₀⟩ := nonempty_attenuatedSchemeRel E hm p₃
  refine ⟨(Set.toFinite {Z | (X₀, Z) ∈ attenuatedSchemeRel E m p₁ ∧
      (Z, Y₀) ∈ attenuatedSchemeRel E m p₂}).toFinset.card, fun X Y hXY ↦ ?_⟩
  obtain ⟨g, hg, hXg, hYg⟩ := exists_equivAttenuated_of_mem_attenuatedSchemeRel hXY h₀
  classical
  have : Fintype (AttenuatedSubspace E m) := Fintype.ofFinite _
  let S₁ : Finset (AttenuatedSubspace E m) :=
    (Set.toFinite {Z | (X, Z) ∈ attenuatedSchemeRel E m p₁ ∧
      (Z, Y) ∈ attenuatedSchemeRel E m p₂}).toFinset
  let S₀ : Finset (AttenuatedSubspace E m) :=
    (Set.toFinite {Z | (X₀, Z) ∈ attenuatedSchemeRel E m p₁ ∧
      (Z, Y₀) ∈ attenuatedSchemeRel E m p₂}).toFinset
  change S₁.card = S₀.card
  have himg : S₁.image (equivAttenuated g hg) = S₀ := by
    ext Z'
    simp only [S₁, S₀, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun ⟨Z, ⟨hXZ, hZY⟩, hZ⟩ ↦ hZ ▸ ⟨hXg ▸ (mem_attenuatedSchemeRel_equivAttenuated g hg).mpr
      hXZ, hYg ▸ (mem_attenuatedSchemeRel_equivAttenuated g hg).mpr hZY⟩,
      fun ⟨hX₀Z', hZ'Y₀⟩ ↦ ⟨(equivAttenuated g hg).symm Z', ⟨?_, ?_⟩,
        (equivAttenuated g hg).apply_symm_apply Z'⟩⟩
    · rw [← mem_attenuatedSchemeRel_equivAttenuated g hg, hXg, Equiv.apply_symm_apply]; exact hX₀Z'
    · rw [← mem_attenuatedSchemeRel_equivAttenuated g hg, hYg, Equiv.apply_symm_apply]; exact hZ'Y₀
  rw [← himg, Finset.card_image_of_injective _ (equivAttenuated g hg).injective]

end SchemeRelations

/-! ### Guo–Li–Wang incidence-rank upper bound and rank-one exact formula -/

section ClassDimensionBounds

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Guo–Li–Wang incidence-rank upper bound on the class dimension of the attenuated space
association scheme:
`classDim (attenuatedSchemeRel E m) ≤ q ^ (finrank E) * qBinom q (finrank V - finrank E) 1`. -/
theorem classDim_attenuatedSchemeRel_le (E : Submodule F V) (m : ℕ) :
    classDim (attenuatedSchemeRel E m) ≤
      Nat.card F ^ Module.finrank F E *
        qBinom (Nat.card F) (Module.finrank F V - Module.finrank F E) 1 := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Fintype (AttenuatedSubspace E 1) := Fintype.ofFinite _
  let χ : AttenuatedSubspace E m → (AttenuatedSubspace E 1 → ℝ) :=
    fun X L ↦ if L.val ≤ X.val then 1 else 0
  have hinner : ∀ X Y : AttenuatedSubspace E m,
      ∑ L : AttenuatedSubspace E 1, χ X L * χ Y L =
        ((qBinom (Nat.card F) (Module.finrank F ↥(X.val ⊓ Y.val)) 1 : ℕ) : ℝ) := fun X Y ↦ by
    have hterm : ∀ L : AttenuatedSubspace E 1,
        χ X L * χ Y L = if L.val ≤ X.val ⊓ Y.val then (1 : ℝ) else 0 := fun L ↦ by
      simp only [χ, le_inf_iff]; split_ifs <;> simp_all
    simp_rw [hterm, Finset.sum_boole]
    have : Fintype {w : Submodule F V // w ≤ X.val ⊓ Y.val ∧ Module.finrank F w = 1} :=
      Fintype.ofFinite _
    have hcard_eq :
        (Finset.univ.filter fun L : AttenuatedSubspace E 1 ↦ L.val ≤ X.val ⊓ Y.val).card =
          Nat.card {w : Submodule F V // w ≤ X.val ⊓ Y.val ∧ Module.finrank F w = 1} := by
      rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        ⟨fun L ↦ ⟨L.val.val, L.property, L.val.property.1⟩,
         fun w ↦ ⟨⟨w.val, w.property.2, X.property.2.mono_left
             (le_trans w.property.1 inf_le_left)⟩, w.property.1⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcard_eq, Submodule.natCard_le_and_finrank_eq (X.val ⊓ Y.val) 1]
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range χ)
  have hb_fin : b.Finite := hb_li.set_finite_of_isNoetherian
  have hchoose : ∀ v : b, ∃ X : AttenuatedSubspace E m, χ X = v.val := fun v ↦ hb_sub v.property
  let S : Finset (AttenuatedSubspace E m) := hb_fin.toFinset.attach.image fun v ↦
    (hchoose ⟨v.val, hb_fin.mem_toFinset.mp v.property⟩).choose
  have hS_span : Submodule.span ℝ (Set.range χ) ≤ Submodule.span ℝ (χ '' (S : Set _)) := by
    rw [← hb_span]
    refine Submodule.span_mono fun v hv ↦
      ⟨(hchoose ⟨v, hv⟩).choose, ?_, (hchoose ⟨v, hv⟩).choose_spec⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨v, hb_fin.mem_toFinset.mpr hv⟩, Finset.mem_attach _ _, rfl⟩)
  have hS_res : IsClassResolving (attenuatedSchemeRel E m) (S : Set _) := by
    rw [isClassResolving_iff]
    intro X Y hagree
    have hdot_S : ∀ s ∈ S, ∑ L : AttenuatedSubspace E 1, χ s L * (χ X L - χ Y L) = 0 := by
      intro s hs
      have hidx :
          relIndex (attenuatedSchemeRel E m) (existsUnique_mem_attenuatedSchemeRel E m) s Y =
            relIndex (attenuatedSchemeRel E m) (existsUnique_mem_attenuatedSchemeRel E m) s X :=
        relIndex_unique _ ((hagree s hs _).mp (mem_relIndex _ _ s X))
      have hmemX := mem_relIndex (attenuatedSchemeRel E m)
        (existsUnique_mem_attenuatedSchemeRel E m) s X
      have hmemY := mem_relIndex (attenuatedSchemeRel E m)
        (existsUnique_mem_attenuatedSchemeRel E m) s Y
      rw [mem_attenuatedSchemeRel] at hmemX hmemY
      have hinf_eq : Module.finrank F ↥(s.val ⊓ X.val) = Module.finrank F ↥(s.val ⊓ Y.val) := by
        rw [hmemX.2, hmemY.2, hidx]
      calc ∑ L, χ s L * (χ X L - χ Y L)
          = (∑ L, χ s L * χ X L) - ∑ L, χ s L * χ Y L := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun L _ ↦ mul_sub _ _ _
        _ = 0 := by rw [hinner s X, hinner s Y, hinf_eq, sub_self]
    let d : AttenuatedSubspace E 1 → ℝ := fun L ↦ χ X L - χ Y L
    let kerForm : Submodule ℝ (AttenuatedSubspace E 1 → ℝ) :=
      { carrier := {w | ∑ L, w L * d L = 0}
        add_mem' := fun {u v} hu hv ↦ by
          change ∑ L, (u L + v L) * d L = 0
          simp_rw [add_mul]; rw [Finset.sum_add_distrib, hu, hv, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c {u} hu ↦ by
          change ∑ L, (c * u L) * d L = 0
          simp_rw [mul_assoc]; rw [← Finset.mul_sum, hu, mul_zero] }
    have hspan_le : Submodule.span ℝ (Set.range χ) ≤ kerForm :=
      le_trans hS_span (Submodule.span_le.mpr fun w ⟨s, hs, hw⟩ ↦ hw ▸ hdot_S s hs)
    have hsq : ∑ L : AttenuatedSubspace E 1, d L * d L = 0 :=
      kerForm.sub_mem (hspan_le (Submodule.subset_span ⟨X, rfl⟩))
        (hspan_le (Submodule.subset_span ⟨Y, rfl⟩))
    have hzero : ∀ L : AttenuatedSubspace E 1, d L = 0 := fun L ↦
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun L _ ↦ mul_self_nonneg (d L)).mp hsq L (Finset.mem_univ L))
    have hχ_eq : ∀ L : AttenuatedSubspace E 1, L.val ≤ X.val ↔ L.val ≤ Y.val := fun L ↦ by
      have hdL : χ X L = χ Y L := sub_eq_zero.mp (hzero L)
      by_cases hLX : L.val ≤ X.val <;> by_cases hLY : L.val ≤ Y.val
      · exact iff_of_true hLX hLY
      · simp [χ, hLX, hLY] at hdL
      · simp [χ, hLX, hLY] at hdL
      · exact iff_of_false hLX hLY
    apply Subtype.ext; ext v
    by_cases hv : v = 0
    · simp [hv]
    · refine ⟨fun hvX ↦ ?_, fun hvY ↦ ?_⟩
      · exact ((hχ_eq ⟨F ∙ v, finrank_span_singleton hv, X.property.2.mono_left
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hvX)⟩).mp
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hvX)) (Submodule.mem_span_singleton_self v)
      · exact ((hχ_eq ⟨F ∙ v, finrank_span_singleton hv, Y.property.2.mono_left
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hvY)⟩).mpr
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hvY)) (Submodule.mem_span_singleton_self v)
  have hS_le_b : S.card ≤ hb_fin.toFinset.card :=
    (Finset.card_image_le).trans_eq Finset.card_attach
  have hb_card_le : hb_fin.toFinset.card ≤ Fintype.card (AttenuatedSubspace E 1) := by
    let : Fintype b := hb_fin.fintype
    have hli_card := hb_li.fintype_card_le_finrank
    rw [Module.finrank_pi ℝ, ← Set.Finite.card_toFinset] at hli_card
    exact hli_card
  have h1_card : Fintype.card (AttenuatedSubspace E 1) =
      Nat.card F ^ Module.finrank F E *
        qBinom (Nat.card F) (Module.finrank F V - Module.finrank F E) 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_attenuatedSubspace E 1, one_mul]
  exact (classDim_le_of_isClassResolving hS_res).trans
    (hS_le_b.trans (hb_card_le.trans_eq h1_card))

omit [Finite F] in
private lemma finrank_inf_eq_zero_of_ne_one {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {A B : Submodule F M} (hA : Module.finrank F A = 1)
    (hB : Module.finrank F B = 1) (hne : A ≠ B) : Module.finrank F ↥(A ⊓ B) = 0 := by
  have hle : Module.finrank F ↥(A ⊓ B) ≤ 1 := (Submodule.finrank_mono inf_le_left).trans_eq hA
  by_contra h0
  have h1 : Module.finrank F ↥(A ⊓ B) = 1 := by omega
  exact hne ((Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hA.symm)).symm.trans
    (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hB.symm)))

/-- Rank-one exact class dimension formula: when `1 ≤ finrank E`,
`classDim (attenuatedSchemeRel E 1) =`
`(q ^ finrank E - 1) * qBinom q (finrank V - finrank E) 1`. -/
theorem classDim_attenuatedSchemeRel_one (E : Submodule F V) (hl : 1 ≤ Module.finrank F E) :
    classDim (attenuatedSchemeRel E 1) =
      (Nat.card F ^ Module.finrank F E - 1) *
        qBinom (Nat.card F) (Module.finrank F V - Module.finrank F E) 1 := by
  classical
  have : Finite V := Module.finite_of_finite F
  obtain ⟨W, hEW⟩ := E.exists_isCompl
  have hWE : IsCompl W E := hEW.symm
  have hWdim : Module.finrank F W = Module.finrank F V - Module.finrank F E := finrank_compl_eq hWE
  let ι := {U : Submodule F W // Module.finrank F U = 1}
  have : Fintype (AttenuatedSubspace E 1) := Fintype.ofFinite _
  have : Fintype ι := Fintype.ofFinite _
  have hfiber_card : ∀ U : ι,
      Fintype.card {X : AttenuatedSubspace E 1 // attenuatedProj hWE X = U} =
        Nat.card F ^ Module.finrank F E := fun U ↦ by
    have hcard : Nat.card (attenuatedFiber hWE U) = Nat.card F ^ Module.finrank F E := by
      simpa only [one_mul] using natCard_attenuatedFiber hWE U
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ (mem_attenuatedFiber hWE).symm)).trans
      hcard
  have hfiber_ge_two : ∀ U : ι,
      2 ≤ Fintype.card {X : AttenuatedSubspace E 1 // attenuatedProj hWE X = U} := fun U ↦ by
    rw [hfiber_card U]
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ Nat.card F ^ 1 := Nat.pow_le_pow_left hq 1
      _ ≤ Nat.card F ^ Module.finrank F E := Nat.pow_le_pow_right (by omega) hl
  have hres_iff : ∀ S : Set (AttenuatedSubspace E 1),
      IsClassResolving (attenuatedSchemeRel E 1) S ↔
        IsClassResolving (fiberPartitionRel (attenuatedProj hWE)) S := fun S ↦ by
    rw [isClassResolving_iff_relIndex (existsUnique_mem_attenuatedSchemeRel E 1),
      isClassResolving_iff_relIndex (existsUnique_mem_fiberPartitionRel (attenuatedProj hWE))]
    refine forall₃_congr fun X Y _ ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
    rw [not_iff_not]
    have hpair : ∀ Z : AttenuatedSubspace E 1,
        (relIndex (attenuatedSchemeRel E 1) (existsUnique_mem_attenuatedSchemeRel E 1) s Z).val =
          if s = Z then (0, 0)
          else if attenuatedProj hWE s = attenuatedProj hWE Z then (0, 1)
          else (1, 0) := fun Z ↦ by
      rw [relIndex_attenuatedSchemeRel_eq_of_isCompl hWE 1 s Z]
      split_ifs with hsZ hproj
      · subst hsZ; rw [inf_idem, inf_idem, (attenuatedProj hWE s).property, s.property.1]
      · have hsZ_inf : Module.finrank F ↥(s.val ⊓ Z.val) = 0 :=
          finrank_inf_eq_zero_of_ne_one s.property.1 Z.property.1 (fun h ↦ hsZ (Subtype.ext h))
        rw [hproj, inf_idem, (attenuatedProj hWE Z).property, hsZ_inf]
      · have hp_inf : Module.finrank F ↥((attenuatedProj hWE s).val ⊓
          (attenuatedProj hWE Z).val) = 0 :=
          finrank_inf_eq_zero_of_ne_one (attenuatedProj hWE s).property
              (attenuatedProj hWE Z).property
            (fun h ↦ hproj (Subtype.ext h))
        have hsZ_inf : Module.finrank F ↥(s.val ⊓ Z.val) = 0 :=
          finrank_inf_eq_zero_of_ne_one s.property.1 Z.property.1 (fun h ↦ hsZ (Subtype.ext h))
        rw [hp_inf, hsZ_inf]
    have hfib : ∀ Z : AttenuatedSubspace E 1,
        relIndex (fiberPartitionRel (attenuatedProj hWE))
            (existsUnique_mem_fiberPartitionRel (attenuatedProj hWE)) s Z =
          if s = Z then (0 : Fin 3)
          else if attenuatedProj hWE s = attenuatedProj hWE Z then 1
          else 2 := fun Z ↦ by
      split_ifs with hsZ hproj
      · exact relIndex_unique _ ((mem_fiberPartitionRel_zero _ _).mpr hsZ)
      · exact relIndex_unique _ ((mem_fiberPartitionRel_one _ _).mpr ⟨hsZ, hproj⟩)
      · exact relIndex_unique _ ((mem_fiberPartitionRel_two _ _).mpr hproj)
    rw [← Subtype.val_inj, hpair X, hpair Y, hfib X, hfib Y]
    split_ifs <;> simp
  have hdim_eq : classDim (attenuatedSchemeRel E 1) =
      classDim (fiberPartitionRel (attenuatedProj (m := 1) hWE)) := by
    simp only [classDim_def, hres_iff]
  rw [hdim_eq, classDim_fiberPartitionRel_of_two_le (attenuatedProj (m := 1) hWE) hfiber_ge_two]
  simp_rw [hfiber_card]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Submodule.natCard_finrank_eq 1, hWdim, mul_comm]

end ClassDimensionBounds

/-! ### Concrete finite witnesses over $\mathbb{F}_2$ -/

section Witnesses

/-- Concrete witness over $\mathbb{F}_2$ with $n = 2$, $l = 1$, $m = 1$: the attenuated space of
lines in $\mathbb{F}_2^3$ disjoint from a fixed $1$-dimensional subspace $E$ has cardinality $6$,
forms a symmetric association scheme, and has exact class dimension $3$ (strictly below the
incidence-rank upper bound $6$). -/
theorem attenuatedSpace_zmod_two_fin_three_witness :
    let E : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
      (ZMod 2) ∙ (Pi.single (2 : Fin 3) (1 : ZMod 2) : Fin 3 → ZMod 2)
    Nontrivial (AttenuatedSubspace E 1) ∧
      Nat.card (AttenuatedSubspace E 1) = 6 ∧
      IsSymmRelAssociationScheme
        (attenuatedDiagIndex (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - Module.finrank (ZMod 2) E)
          (Module.finrank (ZMod 2) E) 1)
        (attenuatedSchemeRel E 1) ∧
      classDim (attenuatedSchemeRel E 1) = 3 := by
  intro E
  have hE_ne : (Pi.single (2 : Fin 3) (1 : ZMod 2) : Fin 3 → ZMod 2) ≠ 0 :=
    fun h ↦ by simpa using congrFun h 2
  have hE_dim : Module.finrank (ZMod 2) E = 1 := finrank_span_singleton hE_ne
  have hV_dim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have hcard : Nat.card (AttenuatedSubspace E 1) = 6 := by
    rw [natCard_attenuatedSubspace E 1, hV_dim, hE_dim, Nat.card_zmod]; decide
  exact ⟨Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega), hcard,
    isSymmRelAssociationScheme_attenuatedSchemeRel E (m := 1) (by omega),
    by rw [classDim_attenuatedSchemeRel_one E (by omega), hV_dim, hE_dim,
      Nat.card_zmod]; decide⟩

/-- Concrete witness over $\mathbb{F}_2$ with $n = 1$, $l = 1$, $m = 1$: the attenuated space of
lines in $\mathbb{F}_2^2$ disjoint from a fixed $1$-dimensional subspace $E$ has cardinality $2$,
forms a symmetric association scheme with a single fiber, and has exact class dimension $1$. -/
theorem attenuatedSpace_zmod_two_fin_two_witness :
    let E : Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
      (ZMod 2) ∙ (Pi.single (1 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)
    Nontrivial (AttenuatedSubspace E 1) ∧
      Nat.card (AttenuatedSubspace E 1) = 2 ∧
      IsSymmRelAssociationScheme
        (attenuatedDiagIndex (Module.finrank (ZMod 2) (Fin 2 → ZMod 2) - Module.finrank (ZMod 2) E)
          (Module.finrank (ZMod 2) E) 1)
        (attenuatedSchemeRel E 1) ∧
      classDim (attenuatedSchemeRel E 1) = 1 := by
  intro E
  have hE_ne : (Pi.single (1 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2) ≠ 0 :=
    fun h ↦ by simpa using congrFun h 1
  have hE_dim : Module.finrank (ZMod 2) E = 1 := finrank_span_singleton hE_ne
  have hV_dim : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := Module.finrank_fin_fun (ZMod 2)
  have hcard : Nat.card (AttenuatedSubspace E 1) = 2 := by
    rw [natCard_attenuatedSubspace E 1, hV_dim, hE_dim, Nat.card_zmod]; decide
  exact ⟨Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega), hcard,
    isSymmRelAssociationScheme_attenuatedSchemeRel E (m := 1) (by omega),
    by rw [classDim_attenuatedSchemeRel_one E (by omega), hV_dim, hE_dim,
      Nat.card_zmod]; decide⟩

end Witnesses

end AssociationScheme
