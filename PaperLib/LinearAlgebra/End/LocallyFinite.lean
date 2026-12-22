module

public import PaperLib.RingTheory.Noetherian.MonoidFinite
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Locally Finite and Weakly Locally Finite Sets of Endomorphisms

Given a module $V$ over a semiring or commutative ring $R$, a subset
$\Delta \subseteq \mathrm{End}_R(V)$ is *locally finite* (`Module.End.IsLocallyFiniteSet`) if
every $x \in V$ belongs to a finitely generated $R$-submodule $U \le V$ invariant under all
$F \in \Delta$, and *weakly locally finite* (`Module.End.IsWeaklyLocallyFiniteSet`) if every finite
subset of $\Delta$ is locally finite.
The elements lying in some finitely generated $\Delta$-invariant submodule form the submodule
`Module.End.locfinSubmodule`. Over a Noetherian commutative ring, these notions bridge to
`PaperLib.Module.IsLocallyFiniteAction` and `TauCeti.IsLocallyFiniteModule`, are preserved under
spans, associative subalgebras, Lie subalgebras, and directed unions, and satisfy the bracket
insertion criterion (`Module.End.IsLocallyFiniteSet.insert_of_lie_mem`).

## Main declarations

- `Module.End.IsLocallyFiniteSet`, `Module.End.IsLocallyFinite`, `Module.End.locfinSubmodule`,
  `Module.End.IsWeaklyLocallyFiniteSet`: locally finite sets, locally finite elements, the locally
  finite submodule, and weakly locally finite sets, with Noetherian bridges to
  `PaperLib.Module.IsMonoidFinite`, `PaperLib.LinearMap.IsEndoFinite`, and
  `TauCeti.IsLocallyFiniteModule`.
- `LinearEquiv.isLocallyFiniteSet_conjRingEquiv_iff`,
  `LinearEquiv.isWeaklyLocallyFiniteSet_conjRingEquiv_iff`,
  `LinearEquiv.isLocallyFiniteSet_conj_iff`, `LinearEquiv.isWeaklyLocallyFiniteSet_conj_iff`:
  invariance of local finiteness and weak local finiteness under conjugation.
- `Module.End.IsLocallyFiniteSet.span`, `Module.End.IsLocallyFiniteSet.nonUnitalAdjoin`,
  `Module.End.IsLocallyFiniteSet.adjoin`, `Module.End.IsLocallyFiniteSet.lieSpan`,
  `Module.End.IsWeaklyLocallyFiniteSet.span`,
  `Module.End.IsWeaklyLocallyFiniteSet.nonUnitalAdjoin`,
  `Module.End.IsWeaklyLocallyFiniteSet.adjoin`, `Module.End.IsWeaklyLocallyFiniteSet.lieSpan`:
  invariance of local finiteness and weak local finiteness under linear spans, non-unital and
  unital associative subalgebras, and Lie subalgebras.
- `Module.End.isWeaklyLocallyFiniteSet_sUnion_of_directedOn`,
  `Module.End.isWeaklyLocallyFiniteSet_sUnion_of_isChain`: directed and chain unions of weakly
  locally finite sets.
- `Module.End.IsLocallyFiniteSet.insert_of_sub_comm_mem`,
  `Module.End.IsLocallyFiniteSet.insert_of_lie_mem`: adjoining a locally finite endomorphism $T$
  satisfying $[T, \Delta] \subseteq \Delta$ to a locally finite set $\Delta$.
- `Module.End.isLocallyFinite_derivative_ratPoly`,
  `Module.End.not_isLocallyFinite_mulLeft_X_ratPoly`:
  concrete positive and negative local-finiteness witnesses on $\mathbb{Q}[X]$.

## References

* Michael Chitayat, Daniel Daigle, Andriy Regeta, *Locally finite sets of derivations*,
  arXiv:2606.08677 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Module.End

/-! ### 1. Locally finite sets, elements, submodules, and weakly locally finite sets -/

section Semiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- A subset $\Delta \subseteq \mathrm{End}_R(V)$ is *locally finite* (`IsLocallyFiniteSet Δ`) if
every $x \in V$ lies in a finitely generated $R$-submodule $U \le V$ invariant under every
$F \in \Delta$. -/
def IsLocallyFiniteSet (Δ : Set (End R V)) : Prop :=
  ∀ x : V, ∃ U : Submodule R V, U.FG ∧ x ∈ U ∧ ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U

/-- Explicit definitional unfolding of `Module.End.IsLocallyFiniteSet`. -/
theorem isLocallyFiniteSet_def (Δ : Set (End R V)) :
    IsLocallyFiniteSet Δ ↔
      ∀ x : V, ∃ U : Submodule R V, U.FG ∧ x ∈ U ∧ ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U :=
  Iff.rfl

/-- Characterization of `Module.End.IsLocallyFiniteSet` via finitely generated invariant
submodules. -/
@[grind =]
theorem isLocallyFiniteSet_iff {Δ : Set (End R V)} :
    IsLocallyFiniteSet Δ ↔
      ∀ x : V, ∃ U : Submodule R V, U.FG ∧ x ∈ U ∧ ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U :=
  Iff.rfl

/-- An endomorphism $F \in \mathrm{End}_R(V)$ is *locally finite* (`IsLocallyFinite F`) if $\{F\}$
is locally finite. -/
def IsLocallyFinite (F : End R V) : Prop :=
  IsLocallyFiniteSet ({F} : Set (End R V))

/-- Explicit definitional unfolding of `Module.End.IsLocallyFinite`. -/
theorem isLocallyFinite_def (F : End R V) :
    IsLocallyFinite F ↔ IsLocallyFiniteSet ({F} : Set (End R V)) :=
  Iff.rfl

/-- Characterization of `Module.End.IsLocallyFinite` via finitely generated $F$-invariant
submodules. -/
@[grind =]
theorem isLocallyFinite_iff {F : End R V} :
    IsLocallyFinite F ↔ ∀ x : V, ∃ U : Submodule R V, U.FG ∧ x ∈ U ∧ ∀ u ∈ U, F u ∈ U := by
  simp [IsLocallyFinite, IsLocallyFiniteSet]

/-- A subset $\Delta \subseteq \mathrm{End}_R(V)$ is *weakly locally finite*
(`IsWeaklyLocallyFiniteSet Δ`) if every finite subset of $\Delta$ is locally finite. -/
def IsWeaklyLocallyFiniteSet (Δ : Set (End R V)) : Prop :=
  ∀ S : Set (End R V), S.Finite → S ⊆ Δ → IsLocallyFiniteSet S

/-- Explicit definitional unfolding of `Module.End.IsWeaklyLocallyFiniteSet`. -/
theorem isWeaklyLocallyFiniteSet_def (Δ : Set (End R V)) :
    IsWeaklyLocallyFiniteSet Δ ↔
      ∀ S : Set (End R V), S.Finite → S ⊆ Δ → IsLocallyFiniteSet S :=
  Iff.rfl

/-- Characterization of `Module.End.IsWeaklyLocallyFiniteSet` via `Finset` subsets. -/
theorem isWeaklyLocallyFiniteSet_iff_finset {Δ : Set (End R V)} :
    IsWeaklyLocallyFiniteSet Δ ↔
      ∀ S : Finset (End R V), (S : Set (End R V)) ⊆ Δ →
        IsLocallyFiniteSet (S : Set (End R V)) :=
  ⟨fun h S hS ↦ h (S : Set (End R V)) S.finite_toSet hS,
    fun h _ hSfin hSsub ↦ by simpa [hSfin.coe_toFinset] using h hSfin.toFinset (by simpa)⟩

/-- The empty set of endomorphisms is locally finite. -/
@[simp]
theorem isLocallyFiniteSet_empty : IsLocallyFiniteSet (∅ : Set (End R V)) := fun x ↦
  ⟨Submodule.span R {x}, Submodule.fg_span (Set.finite_singleton x), Submodule.subset_span rfl,
    fun _ hF ↦ hF.elim⟩

/-- The empty set of endomorphisms is weakly locally finite. -/
@[simp]
theorem isWeaklyLocallyFiniteSet_empty : IsWeaklyLocallyFiniteSet (∅ : Set (End R V)) :=
  fun _ _ hS ↦ by rw [Set.subset_empty_iff.mp hS]; exact isLocallyFiniteSet_empty

/-- The zero endomorphism is locally finite. -/
@[simp]
theorem isLocallyFinite_zero : IsLocallyFinite (0 : End R V) :=
  isLocallyFinite_iff.mpr fun x ↦
    ⟨Submodule.span R {x}, Submodule.fg_span (Set.finite_singleton x), Submodule.subset_span rfl,
      fun _ _ ↦ by simp⟩

/-- The identity endomorphism (`1 : End R V`) is locally finite. -/
@[simp]
theorem isLocallyFinite_one : IsLocallyFinite (1 : End R V) :=
  isLocallyFinite_iff.mpr fun x ↦
    ⟨Submodule.span R {x}, Submodule.fg_span (Set.finite_singleton x), Submodule.subset_span rfl,
      fun _ hu ↦ hu⟩

/-- The identity linear map (`LinearMap.id`) is locally finite. -/
@[simp]
theorem isLocallyFinite_id : IsLocallyFinite (LinearMap.id : End R V) :=
  isLocallyFinite_one

/-- Every subset of a locally finite set of endomorphisms is locally finite. -/
theorem IsLocallyFiniteSet.mono {Δ₁ Δ₂ : Set (End R V)} (h : IsLocallyFiniteSet Δ₂)
    (hsub : Δ₁ ⊆ Δ₂) : IsLocallyFiniteSet Δ₁ := fun x ↦
  let ⟨U, hUFG, hxU, hU⟩ := h x
  ⟨U, hUFG, hxU, fun F hF ↦ hU F (hsub hF)⟩

/-- Every subset of a weakly locally finite set of endomorphisms is weakly locally finite. -/
theorem IsWeaklyLocallyFiniteSet.mono {Δ₁ Δ₂ : Set (End R V)} (h : IsWeaklyLocallyFiniteSet Δ₂)
    (hsub : Δ₁ ⊆ Δ₂) : IsWeaklyLocallyFiniteSet Δ₁ :=
  fun S hSfin hSsub ↦ h S hSfin (hSsub.trans hsub)

/-- Every locally finite set of endomorphisms is weakly locally finite. -/
theorem IsLocallyFiniteSet.isWeaklyLocallyFiniteSet {Δ : Set (End R V)}
    (h : IsLocallyFiniteSet Δ) : IsWeaklyLocallyFiniteSet Δ :=
  fun _ _ hSsub ↦ h.mono hSsub

/-- Every element of a locally finite set is locally finite. -/
theorem IsLocallyFiniteSet.isLocallyFinite_mem {Δ : Set (End R V)} (h : IsLocallyFiniteSet Δ)
    {F : End R V} (hF : F ∈ Δ) : IsLocallyFinite F :=
  h.mono (Set.singleton_subset_iff.mpr hF)

/-- Every element of a weakly locally finite set is locally finite. -/
theorem IsWeaklyLocallyFiniteSet.isLocallyFinite_mem {Δ : Set (End R V)}
    (h : IsWeaklyLocallyFiniteSet Δ) {F : End R V} (hF : F ∈ Δ) : IsLocallyFinite F :=
  h {F} (Set.finite_singleton F) (Set.singleton_subset_iff.mpr hF)

/-- A finite weakly locally finite set is locally finite. -/
theorem isLocallyFiniteSet_of_finite_of_isWeaklyLocallyFiniteSet {Δ : Set (End R V)}
    (hfin : Δ.Finite) (h : IsWeaklyLocallyFiniteSet Δ) : IsLocallyFiniteSet Δ :=
  h Δ hfin Set.Subset.rfl

/-- For a finite set of endomorphisms, local finiteness and weak local finiteness coincide. -/
theorem isWeaklyLocallyFiniteSet_iff_isLocallyFiniteSet_of_finite {Δ : Set (End R V)}
    (hfin : Δ.Finite) : IsWeaklyLocallyFiniteSet Δ ↔ IsLocallyFiniteSet Δ :=
  ⟨isLocallyFiniteSet_of_finite_of_isWeaklyLocallyFiniteSet hfin,
    IsLocallyFiniteSet.isWeaklyLocallyFiniteSet⟩

/-- A singleton set $\{F\}$ is weakly locally finite if and only if $F$ is locally finite. -/
@[simp]
theorem isWeaklyLocallyFiniteSet_singleton_iff {F : End R V} :
    IsWeaklyLocallyFiniteSet ({F} : Set (End R V)) ↔ IsLocallyFinite F :=
  isWeaklyLocallyFiniteSet_iff_isLocallyFiniteSet_of_finite (Set.finite_singleton F)

/-- Over a locally finite set $\Delta$, any finite subset $s \subseteq V$ is contained in a single
finitely generated $\Delta$-invariant $R$-submodule of $V$. -/
theorem IsLocallyFiniteSet.exists_fg_invariant_of_finset {Δ : Set (End R V)}
    (hΔ : IsLocallyFiniteSet Δ) (s : Finset V) :
    ∃ U : Submodule R V, U.FG ∧ (s : Set V) ⊆ U ∧ ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, Submodule.fg_bot, by simp, fun F _ u hu ↦ by simp_all⟩
  | insert a s _ ih =>
    obtain ⟨U₁, hU₁FG, haU₁, hU₁inv⟩ := hΔ a
    obtain ⟨U₂, hU₂FG, hsU₂, hU₂inv⟩ := ih
    refine ⟨U₁ ⊔ U₂, hU₁FG.sup hU₂FG, ?_, fun F hF u hu ↦ ?_⟩
    · intro x hx
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact Submodule.mem_sup_left haU₁
      · exact Submodule.mem_sup_right (hsU₂ hx)
    · rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup (hU₁inv F hF u₁ hu₁) (hU₂inv F hF u₂ hu₂)

/-- On a Noetherian $R$-module $V$, every set of endomorphisms is locally finite. -/
theorem isLocallyFiniteSet_of_isNoetherian [IsNoetherian R V] (Δ : Set (End R V)) :
    IsLocallyFiniteSet Δ := fun _ ↦
  ⟨⊤, IsNoetherian.noetherian ⊤, Submodule.mem_top, fun _ _ _ _ ↦ Submodule.mem_top⟩

variable (V) in
/-- The *locally finite submodule* `Module.End.locfinSubmodule V Δ` of elements lying in a finitely
generated $\Delta$-invariant $R$-submodule of $V$. -/
@[expose] def locfinSubmodule (Δ : Set (End R V)) : Submodule R V where
  carrier := {x : V | ∃ U : Submodule R V, U.FG ∧ x ∈ U ∧ ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U}
  zero_mem' := ⟨⊥, Submodule.fg_bot, Submodule.zero_mem ⊥, fun F _ _ hu ↦ by simp_all⟩
  add_mem' := by
    rintro x y ⟨U₁, hU₁FG, hx, hU₁⟩ ⟨U₂, hU₂FG, hy, hU₂⟩
    refine ⟨U₁ ⊔ U₂, hU₁FG.sup hU₂FG, Submodule.add_mem_sup hx hy, fun F hF u hu ↦ ?_⟩
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hU₁ F hF u₁ hu₁) (hU₂ F hF u₂ hu₂)
  smul_mem' := by
    rintro r x ⟨U, hUFG, hx, hU⟩
    exact ⟨U, hUFG, U.smul_mem r hx, hU⟩

/-- Carrier description of `Module.End.locfinSubmodule`. -/
theorem coe_locfinSubmodule (Δ : Set (End R V)) :
    (locfinSubmodule V Δ : Set V) =
      {x : V | ∃ U : Submodule R V, U.FG ∧ x ∈ U ∧ ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U} :=
  rfl

/-- Membership criterion for `Module.End.locfinSubmodule`. -/
@[simp, grind =]
theorem mem_locfinSubmodule_iff {Δ : Set (End R V)} {x : V} :
    x ∈ locfinSubmodule V Δ ↔
      ∃ U : Submodule R V, U.FG ∧ x ∈ U ∧ ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U :=
  Iff.rfl

/-- For the empty set of endomorphisms, the locally finite submodule is the whole module. -/
@[simp]
theorem locfinSubmodule_empty : locfinSubmodule V (∅ : Set (End R V)) = ⊤ :=
  Submodule.eq_top_iff'.mpr fun x ↦ isLocallyFiniteSet_empty x

/-- A set $\Delta$ is locally finite if and only if its locally finite submodule equals $\top$. -/
theorem locfinSubmodule_eq_top_iff {Δ : Set (End R V)} :
    locfinSubmodule V Δ = ⊤ ↔ IsLocallyFiniteSet Δ := by
  simp only [Submodule.eq_top_iff', mem_locfinSubmodule_iff, isLocallyFiniteSet_iff]

/-- Every locally finite set has `locfinSubmodule V Δ = ⊤`. -/
theorem IsLocallyFiniteSet.locfinSubmodule_eq_top {Δ : Set (End R V)}
    (h : IsLocallyFiniteSet Δ) : locfinSubmodule V Δ = ⊤ :=
  locfinSubmodule_eq_top_iff.mpr h

/-- Antitonicity of `Module.End.locfinSubmodule` in $\Delta$. -/
theorem locfinSubmodule_antitone {Δ₁ Δ₂ : Set (End R V)} (hsub : Δ₁ ⊆ Δ₂) :
    locfinSubmodule V Δ₂ ≤ locfinSubmodule V Δ₁ :=
  fun _ ⟨U, hUFG, hx, hU⟩ ↦ ⟨U, hUFG, hx, fun F hF ↦ hU F (hsub hF)⟩

/-- `Module.End.locfinSubmodule V Δ` is invariant under every $F \in \Delta$. -/
theorem apply_mem_locfinSubmodule {Δ : Set (End R V)} {x : V} (hx : x ∈ locfinSubmodule V Δ)
    {F : End R V} (hF : F ∈ Δ) : F x ∈ locfinSubmodule V Δ := by
  obtain ⟨U, hUFG, hxU, hU⟩ := mem_locfinSubmodule_iff.mp hx
  exact mem_locfinSubmodule_iff.mpr ⟨U, hUFG, hU F hF x hxU, hU⟩

end Semiring

/-! ### 2. Conjugation invariance and Noetherian bridges -/

section ConjugationSemiring

variable {R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Conjugation by a linear equivalence preserves and reflects local finiteness of sets over any
semiring. -/
@[simp]
theorem _root_.LinearEquiv.isLocallyFiniteSet_conjRingEquiv_iff (e : V ≃ₗ[R] W)
    (Δ : Set (End R V)) : IsLocallyFiniteSet (e.conjRingEquiv '' Δ) ↔ IsLocallyFiniteSet Δ := by
  constructor
  · intro h x
    obtain ⟨U, hUFG, hxU, hU⟩ := h (e x)
    refine ⟨U.comap e.toLinearMap, ?_, hxU, fun F hF u hu ↦ ?_⟩
    · have hmap : U.comap e.toLinearMap = U.map e.symm.toLinearMap := by
        ext v
        simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        exact ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩,
          fun ⟨w, hw, hwe⟩ ↦ by rw [← hwe, e.apply_symm_apply]; exact hw⟩
      rw [hmap]
      exact hUFG.map _
    · have himg := hU (e.conjRingEquiv F) ⟨F, hF, rfl⟩ (e u) hu
      simpa [LinearEquiv.conjRingEquiv, LinearEquiv.arrowCongrAddEquiv] using himg
  · intro h y
    obtain ⟨U, hUFG, hyU, hU⟩ := h (e.symm y)
    refine ⟨U.map e.toLinearMap, hUFG.map _, ?_, fun G hG v hv ↦ ?_⟩
    · exact ⟨e.symm y, hyU, e.apply_symm_apply y⟩
    · obtain ⟨F, hF, rfl⟩ := hG
      obtain ⟨u, hu, rfl⟩ := hv
      refine ⟨F u, hU F hF u hu, ?_⟩
      simp [LinearEquiv.conjRingEquiv, LinearEquiv.arrowCongrAddEquiv]

/-- Conjugation by a linear equivalence preserves and reflects weak local finiteness of sets over
any semiring. -/
@[simp]
theorem _root_.LinearEquiv.isWeaklyLocallyFiniteSet_conjRingEquiv_iff (e : V ≃ₗ[R] W)
    (Δ : Set (End R V)) :
    IsWeaklyLocallyFiniteSet (e.conjRingEquiv '' Δ) ↔ IsWeaklyLocallyFiniteSet Δ := by
  constructor
  · intro h S hSfin hSsub
    have himg : IsLocallyFiniteSet (e.conjRingEquiv '' S) :=
      h (e.conjRingEquiv '' S) (hSfin.image e.conjRingEquiv) (Set.image_mono hSsub)
    exact (e.isLocallyFiniteSet_conjRingEquiv_iff S).mp himg
  · intro h S hSfin hSsub
    have hpre : (e.conjRingEquiv.symm '' S).Finite := hSfin.image e.conjRingEquiv.symm
    have hpresub : e.conjRingEquiv.symm '' S ⊆ Δ := by
      rintro _ ⟨G, hGS, rfl⟩
      obtain ⟨F, hFΔ, hFG⟩ := hSsub hGS
      have heq : e.conjRingEquiv.symm G = F := by
        apply e.conjRingEquiv.injective
        rw [RingEquiv.apply_symm_apply, hFG]
      simpa [heq] using hFΔ
    have himg : IsLocallyFiniteSet (e.conjRingEquiv '' (e.conjRingEquiv.symm '' S)) :=
      (e.isLocallyFiniteSet_conjRingEquiv_iff _).mpr (h _ hpre hpresub)
    have heq : e.conjRingEquiv '' (e.conjRingEquiv.symm '' S) = S := by
      ext G
      simp only [Set.mem_image, exists_exists_and_eq_and, RingEquiv.apply_symm_apply,
        exists_eq_right]
    rwa [heq] at himg

/-- Conjugation by a linear equivalence preserves and reflects local finiteness of a single
endomorphism over any semiring. -/
@[simp]
theorem _root_.LinearEquiv.isLocallyFinite_conjRingEquiv_iff (e : V ≃ₗ[R] W) (F : End R V) :
    IsLocallyFinite (e.conjRingEquiv F) ↔ IsLocallyFinite F := by
  simpa [IsLocallyFinite, Set.image_singleton] using e.isLocallyFiniteSet_conjRingEquiv_iff {F}

end ConjugationSemiring

section ConjugationCommSemiring

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W]

private theorem linearEquiv_conj_eq_conjRingEquiv (e : V ≃ₗ[R] W) (F : End R V) :
    e.conj F = e.conjRingEquiv F := by
  ext y
  rfl

/-- Conjugation by `LinearEquiv.conj` preserves and reflects local finiteness of sets. -/
@[simp]
theorem _root_.LinearEquiv.isLocallyFiniteSet_conj_iff (e : V ≃ₗ[R] W) (Δ : Set (End R V)) :
    IsLocallyFiniteSet (e.conj '' Δ) ↔ IsLocallyFiniteSet Δ := by
  have himg : (e.conj '' Δ : Set (End R W)) = e.conjRingEquiv '' Δ := by
    ext G
    simp [linearEquiv_conj_eq_conjRingEquiv]
  rw [himg]
  exact e.isLocallyFiniteSet_conjRingEquiv_iff Δ

/-- Conjugation by `LinearEquiv.conj` preserves and reflects weak local finiteness of sets. -/
@[simp]
theorem _root_.LinearEquiv.isWeaklyLocallyFiniteSet_conj_iff (e : V ≃ₗ[R] W)
    (Δ : Set (End R V)) : IsWeaklyLocallyFiniteSet (e.conj '' Δ) ↔ IsWeaklyLocallyFiniteSet Δ := by
  have himg : (e.conj '' Δ : Set (End R W)) = e.conjRingEquiv '' Δ := by
    ext G
    simp [linearEquiv_conj_eq_conjRingEquiv]
  rw [himg]
  exact e.isWeaklyLocallyFiniteSet_conjRingEquiv_iff Δ

/-- Conjugation by `LinearEquiv.conj` preserves and reflects local finiteness of a single
endomorphism. -/
@[simp]
theorem _root_.LinearEquiv.isLocallyFinite_conj_iff (e : V ≃ₗ[R] W) (F : End R V) :
    IsLocallyFinite (e.conj F) ↔ IsLocallyFinite F := by
  rw [linearEquiv_conj_eq_conjRingEquiv]
  exact e.isLocallyFinite_conjRingEquiv_iff F

end ConjugationCommSemiring

section NoetherianBridges

variable {R V : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup V] [Module R V]

/-- Over a Noetherian commutative ring, local finiteness of a single endomorphism $F$ is
equivalent to every vector being $F$-finite (`PaperLib.LinearMap.IsEndoFinite`). -/
theorem isLocallyFinite_iff_forall_isEndoFinite {F : End R V} :
    IsLocallyFinite F ↔ ∀ v : V, PaperLib.LinearMap.IsEndoFinite F v := by
  rw [isLocallyFinite_iff]
  exact forall_congr' fun v ↦ (PaperLib.LinearMap.isEndoFinite_iff_exists_fg_invariant).symm

/-- Over a Noetherian commutative ring, local finiteness of $\Delta \subseteq \mathrm{End}_R(V)$
coincides with local finiteness of the action of the generated submonoid `Submonoid.closure Δ`.
-/
theorem isLocallyFiniteSet_iff_isLocallyFiniteAction_closure {Δ : Set (End R V)} :
    IsLocallyFiniteSet Δ ↔ PaperLib.Module.IsLocallyFiniteAction R (Submonoid.closure Δ) V := by
  rw [isLocallyFiniteSet_iff, PaperLib.Module.isLocallyFiniteAction_iff]
  refine forall_congr' fun v ↦ ?_
  rw [PaperLib.Module.isMonoidFinite_iff_exists_fg_invariant]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hU ⟨a, ha⟩ u hu
    induction ha using Submonoid.closure_induction generalizing u with
    | mem F hF => exact hU F hF u hu
    | one => exact hu
    | mul f g _ _ ihf ihg => exact ihf _ (ihg u hu)
  · intro hU F hF u hu
    exact hU ⟨F, Submonoid.subset_closure hF⟩ u hu

/-- Over a Noetherian commutative ring, local finiteness of a unital subalgebra
$A \le \mathrm{End}_R(V)$ coincides with `TauCeti.IsLocallyFiniteModule R A V`. -/
theorem isLocallyFiniteSet_subalgebra_iff_isLocallyFiniteModule {A : Subalgebra R (End R V)} :
    IsLocallyFiniteSet (A : Set (End R V)) ↔ TauCeti.IsLocallyFiniteModule R A V := by
  rw [← PaperLib.Module.isLocallyFiniteAction_algebra_iff,
    PaperLib.Module.isLocallyFiniteAction_iff, isLocallyFiniteSet_iff]
  refine forall_congr' fun v ↦ ?_
  rw [PaperLib.Module.isMonoidFinite_iff_exists_fg_invariant]
  exact exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hU a u hu ↦ hU a a.property u hu, fun hU F hF u hu ↦ hU ⟨F, hF⟩ u hu⟩

/-- Over a Noetherian commutative ring, `locfinSubmodule V Δ` coincides with
`PaperLib.Module.monoidFiniteSubmodule R (Submonoid.closure Δ) V`. -/
theorem locfinSubmodule_eq_monoidFiniteSubmodule_closure (Δ : Set (End R V)) :
    locfinSubmodule V Δ = PaperLib.Module.monoidFiniteSubmodule R (Submonoid.closure Δ) V := by
  ext v
  rw [mem_locfinSubmodule_iff, PaperLib.Module.mem_monoidFiniteSubmodule_iff,
    PaperLib.Module.isMonoidFinite_iff_exists_fg_invariant]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hU ⟨a, ha⟩ u hu
    induction ha using Submonoid.closure_induction generalizing u with
    | mem F hF => exact hU F hF u hu
    | one => exact hu
    | mul f g _ _ ihf ihg => exact ihf _ (ihg u hu)
  · intro hU F hF u hu
    exact hU ⟨F, Submonoid.subset_closure hF⟩ u hu

end NoetherianBridges

/-! ### 3. Closures under spans, associative subalgebras, Lie subalgebras, and directed unions -/

section SpanAndAdjoin

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- If a submodule $U \le V$ is $\Delta$-invariant, then it is invariant under `Submodule.span R Δ`.
-/
theorem invariant_span_of_invariant {Δ : Set (End R V)} {U : Submodule R V}
    (hU : ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U) :
    ∀ F ∈ Submodule.span R Δ, ∀ u ∈ U, F u ∈ U := by
  intro F hF u hu
  induction hF using Submodule.span_induction generalizing u with
  | mem G hG => exact hU G hG u hu
  | zero => rw [LinearMap.zero_apply]; exact U.zero_mem
  | add G₁ G₂ _ _ ih₁ ih₂ => exact U.add_mem (ih₁ u hu) (ih₂ u hu)
  | smul r G _ ih => exact U.smul_mem r (ih u hu)

/-- If $\Delta$ is locally finite, then `Submodule.span R Δ` is locally finite. -/
theorem IsLocallyFiniteSet.span {Δ : Set (End R V)} (h : IsLocallyFiniteSet Δ) :
    IsLocallyFiniteSet (Submodule.span R Δ : Set (End R V)) := fun x ↦
  let ⟨U, hUFG, hxU, hU⟩ := h x
  ⟨U, hUFG, hxU, invariant_span_of_invariant hU⟩

/-- Local finiteness of $\Delta$ is equivalent to local finiteness of `Submodule.span R Δ`. -/
@[simp]
theorem isLocallyFiniteSet_span_iff {Δ : Set (End R V)} :
    IsLocallyFiniteSet (Submodule.span R Δ : Set (End R V)) ↔ IsLocallyFiniteSet Δ :=
  ⟨fun h ↦ h.mono Submodule.subset_span, IsLocallyFiniteSet.span⟩

private theorem isWeaklyLocallyFiniteSet_of_closure
    (closure : Set (End R V) → Set (End R V))
    (hmono : ∀ {A B : Set (End R V)}, A ⊆ B → closure A ⊆ closure B)
    (hloc : ∀ {A : Set (End R V)}, IsLocallyFiniteSet A → IsLocallyFiniteSet (closure A))
    (hfin : ∀ {A : Set (End R V)} {F : End R V}, F ∈ closure A →
      ∃ G : Finset (End R V), (G : Set (End R V)) ⊆ A ∧ F ∈ closure (G : Set (End R V)))
    {Δ : Set (End R V)} (h : IsWeaklyLocallyFiniteSet Δ) :
    IsWeaklyLocallyFiniteSet (closure Δ) := by
  rw [isWeaklyLocallyFiniteSet_iff_finset]
  intro S hS
  choose G hGsub hGS using fun F : S ↦ hfin (hS F.property)
  classical
  let G₀ : Finset (End R V) := S.attach.biUnion G
  have hG₀sub : (G₀ : Set (End R V)) ⊆ Δ := by
    intro F hF
    rw [Finset.mem_coe, Finset.mem_biUnion] at hF
    obtain ⟨⟨K, hKS⟩, -, hFK⟩ := hF
    exact hGsub ⟨K, hKS⟩ hFK
  have hG₀loc : IsLocallyFiniteSet (G₀ : Set (End R V)) :=
    h (G₀ : Set (End R V)) G₀.finite_toSet hG₀sub
  refine (hloc hG₀loc).mono fun F hFS ↦ ?_
  exact hmono
    (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem G (Finset.mem_attach S ⟨F, hFS⟩)))
    (hGS ⟨F, hFS⟩)

private theorem exists_finset_subset_mem_span {Δ : Set (End R V)} {F : End R V}
    (hF : F ∈ Submodule.span R Δ) :
    ∃ G : Finset (End R V), (G : Set (End R V)) ⊆ Δ ∧ F ∈ Submodule.span R (G : Set (End R V)) := by
  classical
  induction hF using Submodule.span_induction with
  | mem F hF => exact ⟨{F}, by simp [hF], Submodule.subset_span (by simp)⟩
  | zero => exact ⟨∅, by simp, Submodule.zero_mem _⟩
  | add F₁ F₂ _ _ ih₁ ih₂ =>
    obtain ⟨G₁, hG₁, hF₁⟩ := ih₁
    obtain ⟨G₂, hG₂, hF₂⟩ := ih₂
    refine ⟨G₁ ∪ G₂, by simp [hG₁, hG₂], Submodule.add_mem _ ?_ ?_⟩
    · exact Submodule.span_mono Finset.subset_union_left hF₁
    · exact Submodule.span_mono Finset.subset_union_right hF₂
  | smul r F _ ih =>
    obtain ⟨G, hG, hF⟩ := ih
    exact ⟨G, hG, Submodule.smul_mem _ r hF⟩

/-- If $\Delta$ is weakly locally finite, then `Submodule.span R Δ` is weakly locally finite. -/
theorem IsWeaklyLocallyFiniteSet.span {Δ : Set (End R V)} (h : IsWeaklyLocallyFiniteSet Δ) :
    IsWeaklyLocallyFiniteSet (Submodule.span R Δ : Set (End R V)) :=
  isWeaklyLocallyFiniteSet_of_closure (fun A ↦ (Submodule.span R A : Set (End R V)))
    (fun hAB ↦ Submodule.span_mono hAB) (fun hA ↦ hA.span) exists_finset_subset_mem_span h

/-- Weak local finiteness of $\Delta$ is equivalent to weak local finiteness of
`Submodule.span R Δ`. -/
@[simp]
theorem isWeaklyLocallyFiniteSet_span_iff {Δ : Set (End R V)} :
    IsWeaklyLocallyFiniteSet (Submodule.span R Δ : Set (End R V)) ↔ IsWeaklyLocallyFiniteSet Δ :=
  ⟨fun h ↦ h.mono Submodule.subset_span, IsWeaklyLocallyFiniteSet.span⟩

/-- If a submodule $U \le V$ is $\Delta$-invariant, then it is invariant under
`Algebra.adjoin R Δ`. -/
theorem invariant_adjoin_of_invariant {Δ : Set (End R V)} {U : Submodule R V}
    (hU : ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U) :
    ∀ F ∈ Algebra.adjoin R Δ, ∀ u ∈ U, F u ∈ U := by
  intro F hF u hu
  induction hF using Algebra.adjoin_induction generalizing u with
  | mem G hG => exact hU G hG u hu
  | algebraMap r => simpa [Algebra.algebraMap_eq_smul_one] using U.smul_mem r hu
  | add G₁ G₂ _ _ ih₁ ih₂ => exact U.add_mem (ih₁ u hu) (ih₂ u hu)
  | mul G₁ G₂ _ _ ih₁ ih₂ => exact ih₁ _ (ih₂ u hu)

/-- If $\Delta$ is locally finite, then `Algebra.adjoin R Δ` is locally finite. -/
theorem IsLocallyFiniteSet.adjoin {Δ : Set (End R V)} (h : IsLocallyFiniteSet Δ) :
    IsLocallyFiniteSet (Algebra.adjoin R Δ : Set (End R V)) := fun x ↦
  let ⟨U, hUFG, hxU, hU⟩ := h x
  ⟨U, hUFG, hxU, invariant_adjoin_of_invariant hU⟩

/-- Local finiteness of $\Delta$ is equivalent to local finiteness of `Algebra.adjoin R Δ`. -/
@[simp]
theorem isLocallyFiniteSet_adjoin_iff {Δ : Set (End R V)} :
    IsLocallyFiniteSet (Algebra.adjoin R Δ : Set (End R V)) ↔ IsLocallyFiniteSet Δ :=
  ⟨fun h ↦ h.mono Algebra.subset_adjoin, IsLocallyFiniteSet.adjoin⟩

private theorem exists_finset_subset_mem_adjoin {Δ : Set (End R V)} {F : End R V}
    (hF : F ∈ Algebra.adjoin R Δ) :
    ∃ G : Finset (End R V), (G : Set (End R V)) ⊆ Δ ∧ F ∈ Algebra.adjoin R (G : Set (End R V)) := by
  classical
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact ⟨{F}, by simp [hF], Algebra.subset_adjoin (by simp)⟩
  | algebraMap r => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ r⟩
  | add F₁ F₂ _ _ ih₁ ih₂ =>
    obtain ⟨G₁, hG₁, hF₁⟩ := ih₁
    obtain ⟨G₂, hG₂, hF₂⟩ := ih₂
    refine ⟨G₁ ∪ G₂, by simp [hG₁, hG₂], Subalgebra.add_mem _ ?_ ?_⟩
    · exact Algebra.adjoin_mono Finset.subset_union_left hF₁
    · exact Algebra.adjoin_mono Finset.subset_union_right hF₂
  | mul F₁ F₂ _ _ ih₁ ih₂ =>
    obtain ⟨G₁, hG₁, hF₁⟩ := ih₁
    obtain ⟨G₂, hG₂, hF₂⟩ := ih₂
    refine ⟨G₁ ∪ G₂, by simp [hG₁, hG₂], Subalgebra.mul_mem _ ?_ ?_⟩
    · exact Algebra.adjoin_mono Finset.subset_union_left hF₁
    · exact Algebra.adjoin_mono Finset.subset_union_right hF₂

/-- If $\Delta$ is weakly locally finite, then `Algebra.adjoin R Δ` is weakly locally finite. -/
theorem IsWeaklyLocallyFiniteSet.adjoin {Δ : Set (End R V)} (h : IsWeaklyLocallyFiniteSet Δ) :
    IsWeaklyLocallyFiniteSet (Algebra.adjoin R Δ : Set (End R V)) :=
  isWeaklyLocallyFiniteSet_of_closure (fun A ↦ (Algebra.adjoin R A : Set (End R V)))
    (fun hAB ↦ Algebra.adjoin_mono hAB) (fun hA ↦ hA.adjoin) exists_finset_subset_mem_adjoin h

/-- Weak local finiteness of $\Delta$ is equivalent to weak local finiteness of
`Algebra.adjoin R Δ`. -/
@[simp]
theorem isWeaklyLocallyFiniteSet_adjoin_iff {Δ : Set (End R V)} :
    IsWeaklyLocallyFiniteSet (Algebra.adjoin R Δ : Set (End R V)) ↔ IsWeaklyLocallyFiniteSet Δ :=
  ⟨fun h ↦ h.mono Algebra.subset_adjoin, IsWeaklyLocallyFiniteSet.adjoin⟩

/-- If a submodule $U \le V$ is $\Delta$-invariant, then it is invariant under
`NonUnitalAlgebra.adjoin R Δ`. -/
theorem invariant_nonUnitalAdjoin_of_invariant {Δ : Set (End R V)} {U : Submodule R V}
    (hU : ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U) :
    ∀ F ∈ NonUnitalAlgebra.adjoin R Δ, ∀ u ∈ U, F u ∈ U := by
  intro F hF u hu
  induction hF using NonUnitalAlgebra.adjoin_induction generalizing u with
  | mem G hG => exact hU G hG u hu
  | zero => rw [LinearMap.zero_apply]; exact U.zero_mem
  | add G₁ G₂ _ _ ih₁ ih₂ => exact U.add_mem (ih₁ u hu) (ih₂ u hu)
  | mul G₁ G₂ _ _ ih₁ ih₂ => exact ih₁ _ (ih₂ u hu)
  | smul r G _ ih => exact U.smul_mem r (ih u hu)

/-- If $\Delta$ is locally finite, then `NonUnitalAlgebra.adjoin R Δ` is locally finite. -/
theorem IsLocallyFiniteSet.nonUnitalAdjoin {Δ : Set (End R V)} (h : IsLocallyFiniteSet Δ) :
    IsLocallyFiniteSet (NonUnitalAlgebra.adjoin R Δ : Set (End R V)) := fun x ↦
  let ⟨U, hUFG, hxU, hU⟩ := h x
  ⟨U, hUFG, hxU, invariant_nonUnitalAdjoin_of_invariant hU⟩

/-- Local finiteness of $\Delta$ is equivalent to local finiteness of
`NonUnitalAlgebra.adjoin R Δ`. -/
@[simp]
theorem isLocallyFiniteSet_nonUnitalAdjoin_iff {Δ : Set (End R V)} :
    IsLocallyFiniteSet (NonUnitalAlgebra.adjoin R Δ : Set (End R V)) ↔ IsLocallyFiniteSet Δ :=
  ⟨fun h ↦ h.mono (NonUnitalAlgebra.subset_adjoin R), IsLocallyFiniteSet.nonUnitalAdjoin⟩

private theorem exists_finset_subset_mem_nonUnitalAdjoin {Δ : Set (End R V)} {F : End R V}
    (hF : F ∈ NonUnitalAlgebra.adjoin R Δ) :
    ∃ G : Finset (End R V), (G : Set (End R V)) ⊆ Δ ∧
      F ∈ NonUnitalAlgebra.adjoin R (G : Set (End R V)) := by
  classical
  induction hF using NonUnitalAlgebra.adjoin_induction with
  | mem F hF =>
    exact ⟨{F}, by simp [hF], NonUnitalAlgebra.subset_adjoin R (by simp)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add F₁ F₂ _ _ ih₁ ih₂ =>
    obtain ⟨G₁, hG₁, hF₁⟩ := ih₁
    obtain ⟨G₂, hG₂, hF₂⟩ := ih₂
    refine ⟨G₁ ∪ G₂, by simp [hG₁, hG₂], add_mem ?_ ?_⟩
    · exact NonUnitalAlgebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left) hF₁
    · exact NonUnitalAlgebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_right) hF₂
  | mul F₁ F₂ _ _ ih₁ ih₂ =>
    obtain ⟨G₁, hG₁, hF₁⟩ := ih₁
    obtain ⟨G₂, hG₂, hF₂⟩ := ih₂
    refine ⟨G₁ ∪ G₂, by simp [hG₁, hG₂], mul_mem ?_ ?_⟩
    · exact NonUnitalAlgebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left) hF₁
    · exact NonUnitalAlgebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_right) hF₂
  | smul r F _ ih =>
    obtain ⟨G, hG, hF⟩ := ih
    exact ⟨G, hG, SMulMemClass.smul_mem r hF⟩

/-- If $\Delta$ is weakly locally finite, then `NonUnitalAlgebra.adjoin R Δ` is weakly locally
finite. -/
theorem IsWeaklyLocallyFiniteSet.nonUnitalAdjoin {Δ : Set (End R V)}
    (h : IsWeaklyLocallyFiniteSet Δ) :
    IsWeaklyLocallyFiniteSet (NonUnitalAlgebra.adjoin R Δ : Set (End R V)) :=
  isWeaklyLocallyFiniteSet_of_closure (fun A ↦ (NonUnitalAlgebra.adjoin R A : Set (End R V)))
    (fun hAB ↦ NonUnitalAlgebra.adjoin_mono hAB) (fun hA ↦ hA.nonUnitalAdjoin)
    exists_finset_subset_mem_nonUnitalAdjoin h

/-- Weak local finiteness of $\Delta$ is equivalent to weak local finiteness of
`NonUnitalAlgebra.adjoin R Δ`. -/
@[simp]
theorem isWeaklyLocallyFiniteSet_nonUnitalAdjoin_iff {Δ : Set (End R V)} :
    IsWeaklyLocallyFiniteSet (NonUnitalAlgebra.adjoin R Δ : Set (End R V)) ↔
      IsWeaklyLocallyFiniteSet Δ :=
  ⟨fun h ↦ h.mono (NonUnitalAlgebra.subset_adjoin R),
    IsWeaklyLocallyFiniteSet.nonUnitalAdjoin⟩

end SpanAndAdjoin

section LieClosure

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The canonical inclusion chain
$\mathrm{span}_R(\Delta) \subseteq \langle \Delta \rangle_{\mathrm{Lie}} \subseteq
\langle \Delta \rangle_{\mathrm{alg}} \subseteq \langle \Delta \rangle_{\mathrm{u\text{-}alg}}$.
-/
theorem span_subset_lieSpan_subset_nonUnitalAdjoin_subset_adjoin (Δ : Set (End R V)) :
    (Submodule.span R Δ : Set (End R V)) ⊆ (LieSubalgebra.lieSpan R (End R V) Δ : Set (End R V)) ∧
      (LieSubalgebra.lieSpan R (End R V) Δ : Set (End R V)) ⊆
        (NonUnitalAlgebra.adjoin R Δ : Set (End R V)) ∧
      (NonUnitalAlgebra.adjoin R Δ : Set (End R V)) ⊆ (Algebra.adjoin R Δ : Set (End R V)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Submodule.span_le (p := (LieSubalgebra.lieSpan R (End R V) Δ).toSubmodule)).mpr
      LieSubalgebra.subset_lieSpan
  · intro F hF
    induction hF using LieSubalgebra.lieSpan_induction with
    | mem G hG => exact NonUnitalAlgebra.subset_adjoin R hG
    | zero => exact zero_mem _
    | add G₁ G₂ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
    | smul r G _ ih => exact SMulMemClass.smul_mem r ih
    | lie G₁ G₂ _ _ ih₁ ih₂ =>
      change G₁ * G₂ - G₂ * G₁ ∈ NonUnitalAlgebra.adjoin R Δ
      exact sub_mem (mul_mem ih₁ ih₂) (mul_mem ih₂ ih₁)
  · exact NonUnitalAlgebra.adjoin_le (S := (Algebra.adjoin R Δ).toNonUnitalSubalgebra)
      Algebra.subset_adjoin

/-- If a submodule $U \le V$ is $\Delta$-invariant, then it is invariant under
`LieSubalgebra.lieSpan R (End R V) Δ`. -/
theorem invariant_lieSpan_of_invariant {Δ : Set (End R V)} {U : Submodule R V}
    (hU : ∀ F ∈ Δ, ∀ u ∈ U, F u ∈ U) :
    ∀ F ∈ LieSubalgebra.lieSpan R (End R V) Δ, ∀ u ∈ U, F u ∈ U :=
  fun F hF ↦ invariant_nonUnitalAdjoin_of_invariant hU F
    ((span_subset_lieSpan_subset_nonUnitalAdjoin_subset_adjoin Δ).2.1 hF)

/-- If $\Delta$ is locally finite, then `LieSubalgebra.lieSpan R (End R V) Δ` is locally finite. -/
theorem IsLocallyFiniteSet.lieSpan {Δ : Set (End R V)} (h : IsLocallyFiniteSet Δ) :
    IsLocallyFiniteSet (LieSubalgebra.lieSpan R (End R V) Δ : Set (End R V)) :=
  h.nonUnitalAdjoin.mono (span_subset_lieSpan_subset_nonUnitalAdjoin_subset_adjoin Δ).2.1

/-- Local finiteness of $\Delta$ is equivalent to local finiteness of
`LieSubalgebra.lieSpan R (End R V) Δ`. -/
@[simp]
theorem isLocallyFiniteSet_lieSpan_iff {Δ : Set (End R V)} :
    IsLocallyFiniteSet (LieSubalgebra.lieSpan R (End R V) Δ : Set (End R V)) ↔
      IsLocallyFiniteSet Δ :=
  ⟨fun h ↦ h.mono LieSubalgebra.subset_lieSpan, IsLocallyFiniteSet.lieSpan⟩

/-- If $\Delta$ is weakly locally finite, then `LieSubalgebra.lieSpan R (End R V) Δ` is weakly
locally finite. -/
theorem IsWeaklyLocallyFiniteSet.lieSpan {Δ : Set (End R V)} (h : IsWeaklyLocallyFiniteSet Δ) :
    IsWeaklyLocallyFiniteSet (LieSubalgebra.lieSpan R (End R V) Δ : Set (End R V)) :=
  h.nonUnitalAdjoin.mono (span_subset_lieSpan_subset_nonUnitalAdjoin_subset_adjoin Δ).2.1

/-- Weak local finiteness of $\Delta$ is equivalent to weak local finiteness of
`LieSubalgebra.lieSpan R (End R V) Δ`. -/
@[simp]
theorem isWeaklyLocallyFiniteSet_lieSpan_iff {Δ : Set (End R V)} :
    IsWeaklyLocallyFiniteSet (LieSubalgebra.lieSpan R (End R V) Δ : Set (End R V)) ↔
      IsWeaklyLocallyFiniteSet Δ :=
  ⟨fun h ↦ h.mono LieSubalgebra.subset_lieSpan, IsWeaklyLocallyFiniteSet.lieSpan⟩

end LieClosure

section DirectedUnion

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

private lemma exists_mem_subset_of_finset_subset_sUnion {α : Type*} {𝒳 : Set (Set α)}
    (hdir : DirectedOn (· ⊆ ·) 𝒳) {S : Finset α} (hSne : S.Nonempty)
    (hS : (S : Set α) ⊆ ⋃₀ 𝒳) :
    ∃ X ∈ 𝒳, (S : Set α) ⊆ X := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hSne
  | insert a S _ ih =>
    obtain ⟨Xa, hXa, haXa⟩ := hS (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
    rcases S.eq_empty_or_nonempty with rfl | hSne'
    · exact ⟨Xa, hXa, by simp [haXa]⟩
    · obtain ⟨XS, hXS, hSsub⟩ := ih hSne' fun y hy ↦ hS (by simp [hy])
      obtain ⟨X, hX, hXaX, hXSX⟩ := hdir Xa hXa XS hXS
      refine ⟨X, hX, fun y hy ↦ ?_⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
      rcases hy with rfl | hyS
      · exact hXaX haXa
      · exact hXSX (hSsub hyS)

/-- The union of a directed family of weakly locally finite sets of endomorphisms is weakly locally
finite. -/
theorem isWeaklyLocallyFiniteSet_sUnion_of_directedOn {𝒳 : Set (Set (End R V))}
    (hdir : DirectedOn (· ⊆ ·) 𝒳) (h : ∀ X ∈ 𝒳, IsWeaklyLocallyFiniteSet X) :
    IsWeaklyLocallyFiniteSet (⋃₀ 𝒳) := by
  rw [isWeaklyLocallyFiniteSet_iff_finset]
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · obtain ⟨X₀, hX₀𝒳, hSX₀⟩ := exists_mem_subset_of_finset_subset_sUnion hdir hSne hS
    exact h X₀ hX₀𝒳 (S : Set (End R V)) S.finite_toSet hSX₀

/-- The union of a chain of weakly locally finite sets of endomorphisms is weakly locally finite. -/
theorem isWeaklyLocallyFiniteSet_sUnion_of_isChain {𝒳 : Set (Set (End R V))}
    (hchain : IsChain (· ⊆ ·) 𝒳) (h : ∀ X ∈ 𝒳, IsWeaklyLocallyFiniteSet X) :
    IsWeaklyLocallyFiniteSet (⋃₀ 𝒳) :=
  isWeaklyLocallyFiniteSet_sUnion_of_directedOn hchain.directedOn h

end DirectedUnion

section BracketInsertion

variable {R V : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup V] [Module R V]

/-- Over a Noetherian commutative ring, if $\Delta$ is locally finite and $T$ is locally finite with
$TF - FT \in \Delta$ for every $F \in \Delta$, then $\mathrm{insert}\; T\; \Delta$ is locally
finite. -/
theorem IsLocallyFiniteSet.insert_of_sub_comm_mem {Δ : Set (End R V)} (hΔ : IsLocallyFiniteSet Δ)
    {T : End R V} (hT : IsLocallyFinite T) (hcomm : ∀ F ∈ Δ, T * F - F * T ∈ Δ) :
    IsLocallyFiniteSet (insert T Δ) := by
  intro x
  obtain ⟨U, hUFG, hxU, hUΔ⟩ := hΔ x
  obtain ⟨s, hs⟩ := hUFG
  choose M hMFG huM hMT using fun u : s ↦ isLocallyFinite_iff.mp hT u.val
  let Wbound : Submodule R V := ⨆ u : s, M u
  have hWboundFG : Wbound.FG := Submodule.fg_iSup _ fun u ↦ hMFG u
  have hUWbound : U ≤ Wbound := by
    rw [← hs, Submodule.span_le]
    intro u hu
    exact le_iSup (fun v : s ↦ M v) ⟨u, hu⟩ (huM ⟨u, hu⟩)
  have hWboundT : ∀ w ∈ Wbound, T w ∈ Wbound := by
    intro w hw
    induction hw using Submodule.iSup_induction' with
    | mem u y hy => exact le_iSup (fun v : s ↦ M v) u (hMT u y hy)
    | zero => rw [map_zero]; exact Wbound.zero_mem
    | add y z _ _ ihy ihz =>
      rw [map_add]
      exact Wbound.add_mem ihy ihz
  let W : Submodule R V := ⨆ j : ℕ, U.map (T ^ j)
  have hWWbound : W ≤ Wbound := by
    refine iSup_le fun j ↦ ?_
    induction j with
    | zero =>
      rw [pow_zero, one_eq_id, Submodule.map_id]
      exact hUWbound
    | succ j ih =>
      intro w hw
      rw [Submodule.mem_map] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      rw [pow_succ', mul_apply_eq_comp]
      exact hWboundT _ (ih ⟨u, hu, rfl⟩)
  have hWFG : W.FG := hWboundFG.of_le hWWbound
  have hxW : x ∈ W := by
    refine le_iSup (fun j : ℕ ↦ U.map (T ^ j)) 0 ?_
    simpa [pow_zero, one_eq_id, Submodule.map_id] using hxU
  let Wpref : ℕ → Submodule R V :=
    Nat.rec U (fun j prev ↦ prev ⊔ U.map (T ^ (j + 1)))
  have hWpref_zero : Wpref 0 = U := rfl
  have hWpref_succ : ∀ j : ℕ, Wpref (j + 1) = Wpref j ⊔ U.map (T ^ (j + 1)) := fun _ ↦ rfl
  have hWpref_mono : ∀ j : ℕ, Wpref j ≤ Wpref (j + 1) := fun _ ↦ le_sup_left
  have hWpref_le : ∀ j : ℕ, Wpref j ≤ W := by
    intro j
    induction j with
    | zero =>
      rw [hWpref_zero]
      refine le_trans ?_ (le_iSup (fun k : ℕ ↦ U.map (T ^ k)) 0)
      rw [pow_zero, one_eq_id, Submodule.map_id]
    | succ j ih =>
      rw [hWpref_succ]
      exact sup_le ih (le_iSup (fun k : ℕ ↦ U.map (T ^ k)) (j + 1))
  have hT_Wpref : ∀ j : ℕ, ∀ w ∈ Wpref j, T w ∈ Wpref (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro w hw
      rw [hWpref_zero] at hw
      rw [hWpref_succ]
      exact Submodule.mem_sup_right ⟨w, hw, by rw [pow_one]⟩
    | succ j ih =>
      intro w hw
      rw [hWpref_succ j] at hw
      rw [hWpref_succ (j + 1)]
      rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rw [map_add]
      refine Submodule.add_mem_sup (ih w₁ hw₁) ?_
      rw [Submodule.mem_map] at hw₂
      obtain ⟨u, hu, rfl⟩ := hw₂
      rw [← mul_apply_eq_comp, ← pow_succ']
      exact Submodule.mem_map_of_mem hu
  have hFT : ∀ j : ℕ, ∀ F ∈ Δ, ∀ u ∈ U, F ((T ^ j) u) ∈ Wpref j := by
    intro j
    induction j with
    | zero =>
      intro F hF u hu
      rw [hWpref_zero, pow_zero, one_apply_eq_self]
      exact hUΔ F hF u hu
    | succ j ih =>
      intro F hF u hu
      have hcommId : F ((T ^ (j + 1)) u) =
          T (F ((T ^ j) u)) - (T * F - F * T) ((T ^ j) u) := by
        simp only [pow_succ', LinearMap.sub_apply, mul_apply_eq_comp]
        abel
      rw [hcommId]
      exact Submodule.sub_mem _ (hT_Wpref j _ (ih F hF u hu))
        (hWpref_mono j (ih (T * F - F * T) (hcomm F hF) u hu))
  refine ⟨W, hWFG, hxW, fun G hG w hw ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hG with hGT | hGΔ
  · rw [hGT]
    induction hw using Submodule.iSup_induction' with
    | mem j y hy =>
      obtain ⟨u, hu, rfl⟩ := hy
      have hpow : T ((T ^ j) u) = (T ^ (j + 1)) u := by rw [pow_succ', mul_apply_eq_comp]
      rw [hpow]
      exact le_iSup (fun k : ℕ ↦ U.map (T ^ k)) (j + 1) ⟨u, hu, rfl⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add y z _ _ ihy ihz =>
      rw [map_add]
      exact W.add_mem ihy ihz
  · induction hw using Submodule.iSup_induction' with
    | mem j y hy =>
      obtain ⟨u, hu, rfl⟩ := hy
      exact hWpref_le j (hFT j G hGΔ u hu)
    | zero => rw [map_zero]; exact W.zero_mem
    | add y z _ _ ihy ihz =>
      rw [map_add]
      exact W.add_mem ihy ihz

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Over a Noetherian commutative ring, if $\Delta$ is locally finite and $T$ is locally finite with
$\lbrack T, F\rbrack \in \Delta$ for every $F \in \Delta$, then $\mathrm{insert}\; T\; \Delta$ is
locally finite. -/
theorem IsLocallyFiniteSet.insert_of_lie_mem {Δ : Set (End R V)} (hΔ : IsLocallyFiniteSet Δ)
    {T : End R V} (hT : IsLocallyFinite T) (hcomm : ∀ F ∈ Δ, ⁅T, F⁆ ∈ Δ) :
    IsLocallyFiniteSet (insert T Δ) :=
  hΔ.insert_of_sub_comm_mem hT fun F hF ↦ hcomm F hF

end BracketInsertion

/-! ### 4. Polynomial local-finiteness witnesses -/

section PolynomialWitnesses

open Polynomial

/-- Positive witness: `Polynomial.derivative` on $\mathbb{Q}[X]$ is locally finite. -/
theorem isLocallyFinite_derivative_ratPoly :
    IsLocallyFinite (Polynomial.derivative : End ℚ ℚ[X]) := by
  rw [isLocallyFinite_iff]
  intro p
  let U : Submodule ℚ ℚ[X] :=
    Submodule.span ℚ
      ((fun k : ℕ ↦ (Polynomial.X : ℚ[X]) ^ k) '' (Finset.range (p.natDegree + 1) : Set ℕ))
  refine ⟨U, Submodule.fg_span ((Finset.range (p.natDegree + 1)).finite_toSet.image _), ?_, ?_⟩
  · rw [p.as_sum_range]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    exact U.smul_mem _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
  · intro q hq
    induction hq using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨k, hk, rfl⟩ := hy
      have hkm : k < p.natDegree + 1 := Finset.mem_range.mp hk
      rcases k with _ | k
      · simp only [pow_zero, Polynomial.derivative_one]
        exact U.zero_mem
      · rw [Polynomial.derivative_X_pow_succ, ← smul_eq_C_mul]
        exact U.smul_mem _ (Submodule.subset_span
          ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩)
    | zero => exact U.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact U.add_mem ih₁ ih₂
    | smul r _ _ ih => rw [map_smul]; exact U.smul_mem r ih

/-- Negative witness: multiplication by $X$ on $\mathbb{Q}[X]$ is not locally finite. -/
theorem not_isLocallyFinite_mulLeft_X_ratPoly :
    ¬ IsLocallyFinite (LinearMap.mulLeft ℚ (Polynomial.X : ℚ[X])) := by
  intro h
  obtain ⟨U, hUFG, h1U, hUinv⟩ := isLocallyFinite_iff.mp h 1
  obtain ⟨s, hs⟩ := hUFG
  let N : ℕ := s.sup Polynomial.natDegree + 1
  have hpowU : ∀ n : ℕ, (Polynomial.X : ℚ[X]) ^ n ∈ U := by
    intro n
    induction n with
    | zero => simpa using h1U
    | succ n ih =>
      rw [pow_succ']
      exact hUinv _ ih
  have hle : U ≤ LinearMap.ker (Polynomial.lcoeff ℚ N) := by
    rw [← hs, Submodule.span_le]
    intro q hq
    rw [SetLike.mem_coe, LinearMap.mem_ker, Polynomial.lcoeff_apply]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hdeg : q.natDegree ≤ s.sup Polynomial.natDegree := Finset.le_sup hq
    omega
  have hcoeff : (Polynomial.lcoeff ℚ N) ((Polynomial.X : ℚ[X]) ^ N) = 0 := hle (hpowU N)
  simp [Polynomial.lcoeff_apply] at hcoeff

end PolynomialWitnesses

end Module.End
