module

public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Order.Filter.Bases.Finite

/-!
# Nonstandard Star Sets, Tuple Extensions, and Saturated Ultrapowers

This module formalizes the ultrapower carrier `FirstOrder.Language.Ultrapower` and its canonical
filter-germ identification `FirstOrder.Language.Ultrapower.germEquiv`, nonstandard internal subset
and tuple extensions $\star A \subseteq \star G$ and $\star A \subseteq (\star G)^n$ on
`Filter.Germ`, the canonical coordinatewise equivalence `Filter.Germ.piEquiv` between $n$-tuples of
germs and germs of $n$-tuples, the Boolean algebra and image/preimage calculus of internal sets,
the finite intersection property (`Ultrafilter.HasFiniteIntersectionProperty`) and its equivalence
with properness of `Filter.generate`, saturated ultrapowers (`Ultrafilter.IsSaturatedUltrapower`),
the canonical directed ultrafilter (`Ultrafilter.directedUltrafilter`) and saturated index
construction (`Ultrafilter.SaturatedIndex`, `Ultrafilter.saturatedUltrafilter`) realizing a
saturated ultrapower for every type $G$, and the characterization of finite vs. infinite internal
subset extensions in saturated ultrapowers.

## Main declarations

- `FirstOrder.Language.Ultrapower`, `FirstOrder.Language.Ultrapower.germEquiv`: the ultrapower
  carrier $N^{\mathcal{U}}$ and its canonical equivalence with `Filter.Germ (U : Filter I) N`.
- `Filter.Germ.piEquiv`, `Ultrafilter.starSet`, `Ultrafilter.starTupleSet`,
  `Ultrafilter.starSetOrderEmbedding`, `Ultrafilter.starSetBoundedLatticeHom`: the tuple-germ
  equivalence and internal unary and $n$-tuple subset extensions $\star A \subseteq \star G$ and
  $\star A \subseteq (\star G)^n$.
- `Ultrafilter.HasFiniteIntersectionProperty`,
  `Ultrafilter.hasFiniteIntersectionProperty_iff_generate_neBot`,
  `Ultrafilter.HasFiniteIntersectionProperty.exists_ultrafilter`,
  `Ultrafilter.IsSaturatedUltrapower`, `Ultrafilter.directedUltrafilter`,
  `Ultrafilter.SaturatedIndex`, `Ultrafilter.saturatedUltrafilter`,
  `Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter`: the finite intersection property, its
  filter-generation bridge, saturated ultrapowers, and the canonical directed and saturated
  ultrafilter constructions.
- `Ultrafilter.starSet_eq_image_of_finite`, `Ultrafilter.starTupleSet_eq_image_of_finite`,
  `Ultrafilter.IsSaturatedUltrapower.image_ssubset_starSet_of_infinite`,
  `Ultrafilter.IsSaturatedUltrapower.image_ssubset_starTupleSet_of_infinite`: finite vs. infinite
  internal subset extensions in saturated ultrapowers.
-/

@[expose] public section

section UltrapowerSetExtensions

open Filter

namespace FirstOrder.Language

universe u v

variable {I : Type v}

/-- Given an index type $I$, an ultrafilter $\mathcal{U}$ on $I$, and a type $N$, the ultrapower
carrier $N^{\mathcal{U}}$ is the ultraproduct of the constant family $i \mapsto N$, which is
definitionally equal to the filter-germ quotient `Filter.Germ (U : Filter I) N`. -/
abbrev Ultrapower (U : Ultrafilter I) (N : Type u) : Type (max u v) :=
  (U : Filter I).Product (fun _ ↦ N)

namespace Ultrapower

variable {N : Type u}

variable (N) in
/-- The ultrapower `FirstOrder.Language.Ultrapower U N` is canonically identical to the
filter-germ space `Filter.Germ (U : Filter I) N`. -/
def germEquiv (U : Ultrafilter I) :
    Ultrapower U N ≃ Filter.Germ (U : Filter I) N :=
  _root_.Equiv.refl _

variable (N) in
/-- Definitional equality for `FirstOrder.Language.Ultrapower.germEquiv`. -/
lemma germEquiv_def (U : Ultrafilter I) :
    germEquiv N U = _root_.Equiv.refl _ :=
  rfl

/-- Forward evaluation of `FirstOrder.Language.Ultrapower.germEquiv` on a coerced representative
$f : I \to N$. -/
@[grind =]
lemma germEquiv_coe (U : Ultrafilter I) (f : I → N) :
    germEquiv N U (f : Ultrapower U N) = (f : Filter.Germ (U : Filter I) N) :=
  rfl

/-- Backward evaluation of `FirstOrder.Language.Ultrapower.germEquiv` on a coerced germ
$f : I \to N$. -/
@[simp, grind =]
lemma germEquiv_symm_coe (U : Ultrafilter I) (f : I → N) :
    (germEquiv N U).symm (f : Filter.Germ (U : Filter I) N) = (f : Ultrapower U N) :=
  rfl

end Ultrapower

end FirstOrder.Language

namespace Ultrafilter

/- Explicit universe levels `u` and `v` match `FirstOrder.Language.Ultrapower`. -/
universe u v

variable {I : Type v} (U : Ultrafilter I) {G : Type u}

/-- Given an ultrafilter $\mathcal{U}$ on $I$ and a subset $A \subseteq G$, its internal ultrapower
extension $\star A \subseteq \star G$ consists of all germs $x \in G^I / \mathcal{U}$ whose
representatives lie in $A$ $\mathcal{U}$-almost everywhere. -/
def starSet (A : Set G) : Set (Germ (U : Filter I) G) :=
  {x | Germ.LiftPred (· ∈ A) x}

/-- Definitional equality for `Ultrafilter.starSet`. -/
lemma starSet_def (A : Set G) :
    U.starSet A = {x | Germ.LiftPred (· ∈ A) x} :=
  rfl

/-- An element $x \in \star G$ belongs to $\star A$ if and only if it satisfies the lifted
membership predicate via `Filter.Germ.LiftPred`. -/
@[grind =]
lemma mem_starSet_iff {A : Set G} {x : Germ (U : Filter I) G} :
    x ∈ U.starSet A ↔ Germ.LiftPred (· ∈ A) x :=
  Iff.rfl

/-- A germ $f / \mathcal{U}$ belongs to $\star A$ if and only if $f(i) \in A$ $\mathcal{U}$-almost
everywhere. -/
@[simp, grind =]
lemma coe_mem_starSet {A : Set G} (f : I → G) :
    (f : Germ (U : Filter I) G) ∈ U.starSet A ↔ ∀ᶠ i in U, f i ∈ A :=
  Germ.liftPred_coe

/-- An element $x \in \star G$ belongs to $\star A$ if and only if it has a representative
function $f : I \to G$ such that $f(i) \in A$ $\mathcal{U}$-almost everywhere. -/
lemma mem_starSet_iff_exists_rep {A : Set G} {x : Germ (U : Filter I) G} :
    x ∈ U.starSet A ↔ ∃ f : I → G, (f : Germ (U : Filter I) G) = x ∧ ∀ᶠ i in U, f i ∈ A := by
  refine ⟨Germ.inductionOn x fun f hf ↦ ⟨f, rfl, (coe_mem_starSet U f).mp hf⟩, ?_⟩
  rintro ⟨f, rfl, hf⟩
  exact (coe_mem_starSet U f).mpr hf

/-- A constant germ $\star g$ belongs to $\star A$ if and only if $g \in A$. -/
@[simp, grind =]
lemma const_mem_starSet {A : Set G} {g : G} :
    (g : Germ (U : Filter I) G) ∈ U.starSet A ↔ g ∈ A :=
  Germ.liftPred_const_iff

/-- The internal extension of the empty set is empty. -/
@[simp]
lemma starSet_empty : U.starSet (∅ : Set G) = ∅ := by
  ext x
  induction x using Germ.inductionOn with
  | h _ => simp [(Filter.NeBot.ne inferInstance : (U : Filter I) ≠ ⊥)]

/-- The internal extension of the full set $G$ is $\star G$. -/
@[simp]
lemma starSet_univ : U.starSet (Set.univ : Set G) = Set.univ := by
  ext x
  induction x using Germ.inductionOn with | h _ => simp

/-- The internal extension of subsets is monotone with respect to subset inclusion. -/
lemma starSet_mono {A B : Set G} (hAB : A ⊆ B) : U.starSet A ⊆ U.starSet B := by
  intro x hx
  induction x using Germ.inductionOn with
  | h f => exact (coe_mem_starSet U f).mpr ((coe_mem_starSet U f).mp hx |>.mono fun _ hi ↦ hAB hi)

/-- For $A, B \subseteq G$, $\star A \subseteq \star B$ if and only if $A \subseteq B$. -/
@[simp]
lemma starSet_subset_starSet_iff {A B : Set G} :
    U.starSet A ⊆ U.starSet B ↔ A ⊆ B :=
  ⟨fun h _ hg ↦ (const_mem_starSet U).mp (h ((const_mem_starSet U).mpr hg)), starSet_mono U⟩

/-- For $A, B \subseteq G$, $\star A = \star B$ if and only if $A = B$. -/
@[simp]
lemma starSet_inj {A B : Set G} : U.starSet A = U.starSet B ↔ A = B :=
  ⟨fun h ↦ Set.ext fun g ↦ by simpa using Set.ext_iff.mp h (g : Germ (U : Filter I) G),
    fun h ↦ h ▸ rfl⟩

/-- The internal subset extension map $\star(\cdot) : \mathcal{P}(G) \to \mathcal{P}(\star G)$ is
injective. -/
lemma starSet_injective : Function.Injective (U.starSet (G := G)) :=
  fun _ _ h ↦ (starSet_inj U).mp h

/-- The internal extension commutes with binary unions. -/
@[simp]
lemma starSet_union (A B : Set G) : U.starSet (A ∪ B) = U.starSet A ∪ U.starSet B := by
  ext x
  induction x using Germ.inductionOn with | h _ => simp [Ultrafilter.eventually_or]

/-- The internal extension commutes with binary intersections. -/
@[simp]
lemma starSet_inter (A B : Set G) : U.starSet (A ∩ B) = U.starSet A ∩ U.starSet B := by
  ext x
  induction x using Germ.inductionOn with | h _ => simp [eventually_and]

/-- The internal extension commutes with set complements. -/
@[simp]
lemma starSet_compl (A : Set G) : U.starSet (Aᶜ) = (U.starSet A)ᶜ := by
  ext x
  induction x using Germ.inductionOn with
  | h _ => simp only [coe_mem_starSet, Set.mem_compl_iff, Ultrafilter.eventually_not]

/-- The internal extension commutes with set differences. -/
@[simp]
lemma starSet_sdiff (A B : Set G) : U.starSet (A \ B) = U.starSet A \ U.starSet B := by
  rw [Set.sdiff_eq, starSet_inter, starSet_compl, ← Set.sdiff_eq]

/-- For $A \subseteq G$, $\star A$ is nonempty if and only if $A$ is nonempty. -/
@[simp]
lemma starSet_nonempty_iff {A : Set G} : (U.starSet A).Nonempty ↔ A.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty, ← Set.ne_empty_iff_nonempty, ← starSet_empty U, ne_eq,
    starSet_inj]

/-- The internal extension of a singleton $\{a\}$ is the singleton $\{\star a\}$. -/
@[simp]
lemma starSet_singleton (a : G) : U.starSet ({a} : Set G) = {(a : Germ (U : Filter I) G)} := by
  ext x
  induction x using Germ.inductionOn with
  | h _ =>
    simp only [coe_mem_starSet, Set.mem_singleton_iff]
    exact Germ.coe_eq.symm

/-- The internal extension commutes with inserting a single element into $A \subseteq G$. -/
@[simp]
lemma starSet_insert (a : G) (A : Set G) :
    U.starSet (insert a A) = insert (a : Germ (U : Filter I) G) (U.starSet A) := by
  rw [Set.insert_eq, starSet_union, starSet_singleton, ← Set.insert_eq]

/-- The diagonal image of any subset $A \subseteq G$ is contained in its internal extension
$\star A$. -/
lemma image_const_subset_starSet (A : Set G) :
    (fun g : G ↦ (g : Germ (U : Filter I) G)) '' A ⊆ U.starSet A := by
  rintro _ ⟨a, ha, rfl⟩
  exact (const_mem_starSet U).mpr ha

/-- If $A \subseteq G$ is finite, then its internal extension $\star A$ coincides with the image of
$A$ under the diagonal embedding $g \mapsto \star g$. -/
theorem starSet_eq_image_of_finite {A : Set G} (hA : A.Finite) :
    U.starSet A = (fun g : G ↦ (g : Germ (U : Filter I) G)) '' A := by
  induction A, hA using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih => simp [ih]

/-- The internal subset extension $\star(\cdot) : \mathcal{P}(G) \hookrightarrow_o
\mathcal{P}(\star G)$ bundled as an order embedding. -/
def starSetOrderEmbedding : Set G ↪o Set (Germ (U : Filter I) G) :=
  OrderEmbedding.ofMapLEIff (U.starSet (G := G)) fun _ _ ↦ starSet_subset_starSet_iff U

/-- Applying `Ultrafilter.starSetOrderEmbedding` evaluates to `Ultrafilter.starSet`. -/
@[simp, grind =]
lemma starSetOrderEmbedding_apply (A : Set G) :
    U.starSetOrderEmbedding A = U.starSet A :=
  rfl

/-- The internal subset extension $\star(\cdot) : \mathcal{P}(G) \to \mathcal{P}(\star G)$ bundled
as a bounded lattice homomorphism. -/
def starSetBoundedLatticeHom :
    BoundedLatticeHom (Set G) (Set (Germ (U : Filter I) G)) where
  toFun := U.starSet
  map_sup' := starSet_union U
  map_inf' := starSet_inter U
  map_top' := starSet_univ U
  map_bot' := starSet_empty U

/-- Applying `Ultrafilter.starSetBoundedLatticeHom` evaluates to `Ultrafilter.starSet`. -/
@[simp, grind =]
lemma starSetBoundedLatticeHom_apply (A : Set G) :
    U.starSetBoundedLatticeHom A = U.starSet A :=
  rfl

/-- The internal star extension distributes over finite indexed unions. -/
theorem starSet_biUnion_finset {ι : Type*} (s : Finset ι) (A : ι → Set G) :
    U.starSet (⋃ i ∈ s, A i) = ⋃ i ∈ s, U.starSet (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih =>
    rw [Finset.set_biUnion_insert, starSet_union, ih, Finset.set_biUnion_insert]

/-- The internal star extension distributes over finite indexed intersections. -/
theorem starSet_biInter_finset {ι : Type*} (s : Finset ι) (A : ι → Set G) :
    U.starSet (⋂ i ∈ s, A i) = ⋂ i ∈ s, U.starSet (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih =>
    rw [Finset.set_biInter_insert, starSet_inter, ih, Finset.set_biInter_insert]

/-- The internal star extension of the preimage $f^{-1}(B)$ under $f : G \to H$ equals the preimage
of $\star B$ under `Filter.Germ.map` applied to $f$. -/
@[simp]
theorem starSet_preimage {H : Type*} (f : G → H) (B : Set H) :
    U.starSet (f ⁻¹' B) = Germ.map f ⁻¹' U.starSet B := by
  ext x
  induction x using Germ.inductionOn with | h _ => simp

/-- The internal star extension of the image $f(A)$ under $f : G \to H$ equals the image of
$\star A$ under `Filter.Germ.map` applied to $f$. -/
theorem starSet_image {H : Type*} (f : G → H) (A : Set G) :
    U.starSet (f '' A) = Germ.map f '' U.starSet A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  · refine Set.Subset.antisymm (fun y hy ↦ ?_) ?_
    · induction y using Germ.inductionOn with
      | h g =>
        have : Nonempty G := ⟨a₀⟩
        have hg : ∀ᶠ i in U, ∃ a, a ∈ A ∧ f a = g i := (coe_mem_starSet U g).mp hy
        let fn : I → G := fun i ↦ Classical.epsilon fun a ↦ a ∈ A ∧ f a = g i
        have hfn : ∀ᶠ i in U, fn i ∈ A ∧ f (fn i) = g i :=
          hg.mono fun _ hi ↦ Classical.epsilon_spec hi
        exact ⟨fn, (coe_mem_starSet U fn).mpr (hfn.mono fun _ h ↦ h.1),
          (Germ.map_coe f fn).trans (Germ.coe_eq.mpr (hfn.mono fun _ h ↦ h.2))⟩
    · rw [Set.image_subset_iff, ← starSet_preimage, starSet_subset_starSet_iff]
      exact Set.subset_preimage_image f A

/-- The internal star extension of the binary image $\mathrm{Set.image2}\,f\,A\,B$ under
$f : G_1 \to G_2 \to H$ equals $\mathrm{Set.image2}\,(\mathrm{Germ.map₂}\,f)\,(\star A)\,(\star B)$.
-/
theorem starSet_image2 {G₁ G₂ H : Type*} (f : G₁ → G₂ → H) (A : Set G₁) (B : Set G₂) :
    U.starSet (Set.image2 f A B) = Set.image2 (Germ.map₂ f) (U.starSet A) (U.starSet B) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩; · simp
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, -⟩; · simp
  refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
  · induction z using Germ.inductionOn with
    | h g =>
      have : Nonempty (G₁ × G₂) := ⟨(a₀, b₀)⟩
      have hg : ∀ᶠ i in U, ∃ p : G₁ × G₂, p.1 ∈ A ∧ p.2 ∈ B ∧ f p.1 p.2 = g i := by
        simpa [Set.mem_image2] using (coe_mem_starSet U g).mp hz
      let p : I → G₁ × G₂ :=
        fun i ↦ Classical.epsilon fun p ↦ p.1 ∈ A ∧ p.2 ∈ B ∧ f p.1 p.2 = g i
      have hp : ∀ᶠ i in U, (p i).1 ∈ A ∧ (p i).2 ∈ B ∧ f (p i).1 (p i).2 = g i :=
        hg.mono fun _ hi ↦ Classical.epsilon_spec hi
      exact ⟨(fun i ↦ (p i).1 : I → G₁), (coe_mem_starSet U _).mpr (hp.mono fun _ h ↦ h.1),
        (fun i ↦ (p i).2 : I → G₂), (coe_mem_starSet U _).mpr (hp.mono fun _ h ↦ h.2.1),
        (Germ.map₂_coe f _ _).trans (Germ.coe_eq.mpr (hp.mono fun _ h ↦ h.2.2))⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    induction x using Germ.inductionOn with | h fx => ?_
    induction y using Germ.inductionOn with | h fy => ?_
    rw [Germ.map₂_coe, coe_mem_starSet]
    exact (((coe_mem_starSet U fx).mp hx).and ((coe_mem_starSet U fy).mp hy)).mono
      fun _ ⟨ha, hb⟩ ↦ Set.mem_image2_of_mem ha hb

end Ultrafilter

end UltrapowerSetExtensions

section UltrapowerTupleExtensions

open Filter

namespace Filter.Germ

universe u v

variable {I : Type v} {G : Type u} {n : ℕ} {l : Filter I}

/-- For any filter $l$ on $I$, the space of $n$-tuples of germs $\mathrm{Fin}\,n \to
\mathrm{Germ}\,l\,G$ is canonically equivalent to the space of germs of $n$-tuples
$\mathrm{Germ}\,l\,(\mathrm{Fin}\,n \to G)$. -/
noncomputable def piEquiv :
    (Fin n → Germ l G) ≃ Germ l (Fin n → G) where
  toFun x := ((fun i k ↦ Quotient.out (x k) i) : Germ l (Fin n → G))
  invFun y k := y.map (fun a ↦ a k)
  left_inv x := by
    ext k
    exact Quotient.out_eq (x k)
  right_inv y := by
    induction y using Germ.inductionOn with
    | h _ =>
      exact Germ.coe_eq.mpr <|
        (eventually_all.mpr fun _ ↦ Germ.coe_eq.mp (Quotient.out_eq _)).mono fun _ hi ↦ funext hi

/-- Evaluating the inverse of `Filter.Germ.piEquiv` at coordinate $k$ maps a germ of tuples by the
$k$-th projection. -/
@[simp, grind =]
lemma piEquiv_symm_apply (y : Germ l (Fin n → G)) (k : Fin n) :
    (piEquiv.symm y) k = y.map (fun a ↦ a k) :=
  rfl

/-- Evaluating the inverse of `Filter.Germ.piEquiv` on a coerced tuple-valued function $f : I \to
\mathrm{Fin}\,n \to G$. -/
@[simp, grind =]
lemma piEquiv_symm_coe (f : I → Fin n → G) :
    piEquiv.symm (f : Germ l (Fin n → G)) = fun k ↦ ((fun i ↦ f i k) : Germ l G) :=
  rfl

/-- Evaluating the inverse of `Filter.Germ.piEquiv` on a constant tuple germ $\star a$. -/
@[simp, grind =]
lemma piEquiv_symm_const (a : Fin n → G) :
    piEquiv.symm (a : Germ l (Fin n → G)) = fun k ↦ (a k : Germ l G) :=
  rfl

/-- Evaluating `Filter.Germ.piEquiv` on a coordinatewise coerced tuple of functions
$f : \mathrm{Fin}\,n \to I \to G$. -/
@[simp]
lemma piEquiv_coe (f : Fin n → I → G) :
    piEquiv (fun k ↦ (f k : Germ l G)) = ((fun i k ↦ f k i) : Germ l (Fin n → G)) := by
  apply piEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

/-- Evaluating `Filter.Germ.piEquiv` on a tuple of constant germs $k \mapsto \star(a_k)$. -/
@[simp]
lemma piEquiv_const (a : Fin n → G) :
    piEquiv (fun k ↦ (a k : Germ l G)) = (a : Germ l (Fin n → G)) :=
  piEquiv_coe (fun k _ ↦ a k)

/-- Projecting the image of $x$ under `Filter.Germ.piEquiv` onto the $k$-th coordinate recovers
$x_k$. -/
@[simp]
lemma map_piEquiv_apply (x : Fin n → Germ l G) (k : Fin n) :
    (piEquiv x).map (fun a ↦ a k) = x k :=
  congrFun (piEquiv.symm_apply_apply x) k

end Filter.Germ

namespace Ultrafilter

/- Explicit universe levels `u` and `v` match `FirstOrder.Language.Ultrapower`. -/
universe u v

variable {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ}

/-- Every $n$-tuple of germs $x : \mathrm{Fin}\,n \to G^I / \mathcal{U}$ is represented
coordinatewise by a family of functions $f : \mathrm{Fin}\,n \to I \to G$. -/
lemma exists_tuple_rep (x : Fin n → Germ (U : Filter I) G) :
    ∃ f : Fin n → I → G, x = fun k ↦ (f k : Germ (U : Filter I) G) := by
  have h : ∀ k : Fin n, ∃ f : I → G, (f : Germ (U : Filter I) G) = x k :=
    fun k ↦ Germ.inductionOn (x k) fun f ↦ ⟨f, rfl⟩
  choose f hf using h
  exact ⟨f, funext fun k ↦ (hf k).symm⟩

/-- Given an ultrafilter $\mathcal{U}$ on $I$ and an $n$-ary relation $A \subseteq G^n$, its
internal ultrapower extension $\star A \subseteq (\star G)^n$ consists of all tuples of germs
$\langle f_0 / \mathcal{U}, \dots, f_{n-1} / \mathcal{U} \rangle$ such that
$\langle f_0(i), \dots, f_{n-1}(i) \rangle \in A$ $\mathcal{U}$-almost everywhere. -/
def starTupleSet (A : Set (Fin n → G)) : Set (Fin n → Germ (U : Filter I) G) :=
  {x | ∃ f : Fin n → I → G, (∀ k, (f k : Germ (U : Filter I) G) = x k) ∧
    ∀ᶠ i in U, (fun k ↦ f k i) ∈ A}

/-- Definitional equality for `Ultrafilter.starTupleSet`. -/
lemma starTupleSet_def (A : Set (Fin n → G)) :
    U.starTupleSet A = {x | ∃ f : Fin n → I → G,
      (∀ k, (f k : Germ (U : Filter I) G) = x k) ∧ ∀ᶠ i in U, (fun k ↦ f k i) ∈ A} :=
  rfl

/-- A tuple of germs $\langle f_0 / \mathcal{U}, \dots, f_{n-1} / \mathcal{U} \rangle$ belongs to
$\star A$ if and only if $\langle f_0(i), \dots, f_{n-1}(i) \rangle \in A$ $\mathcal{U}$-almost
everywhere. -/
@[simp]
lemma coe_mem_starTupleSet (A : Set (Fin n → G)) (f : Fin n → I → G) :
    (fun k ↦ (f k : Germ (U : Filter I) G)) ∈ U.starTupleSet A ↔
      ∀ᶠ i in U, (fun k ↦ f k i) ∈ A := by
  constructor
  · rintro ⟨f', hf', hA⟩
    have h_eq : ∀ᶠ i in U, ∀ k, f' k i = f k i :=
      eventually_all.mpr fun k ↦ Germ.coe_eq.mp (hf' k)
    exact hA.mp (h_eq.mono fun _ hi hmem ↦ by simpa [funext hi] using hmem)
  · exact fun hA ↦ ⟨f, fun _ ↦ rfl, hA⟩

/-- Under `Filter.Germ.piEquiv`, the internal $n$-tuple extension `Ultrafilter.starTupleSet` of $A$
is the preimage of the unary internal extension `Ultrafilter.starSet` of $A$ on
$\mathrm{Fin}\,n \to G$. -/
theorem starTupleSet_eq_preimage_piEquiv (A : Set (Fin n → G)) :
    U.starTupleSet A = Germ.piEquiv ⁻¹' U.starSet A := by
  ext x
  obtain ⟨f, rfl⟩ := exists_tuple_rep U x
  simp only [coe_mem_starTupleSet, Set.mem_preimage, Filter.Germ.piEquiv_coe, coe_mem_starSet]

/-- An $n$-tuple of germs $x$ belongs to `Ultrafilter.starTupleSet` of $A$ if and only if its image
under `Filter.Germ.piEquiv` belongs to `Ultrafilter.starSet` of $A$. -/
@[grind =]
theorem mem_starTupleSet_iff {A : Set (Fin n → G)} {x : Fin n → Germ (U : Filter I) G} :
    x ∈ U.starTupleSet A ↔ Germ.piEquiv x ∈ U.starSet A := by
  rw [starTupleSet_eq_preimage_piEquiv, Set.mem_preimage]

/-- A tuple of constant germs $\star a$ belongs to $\star A$ if and only if $a \in A$. -/
@[simp]
lemma const_mem_starTupleSet {A : Set (Fin n → G)} {a : Fin n → G} :
    (fun k ↦ (a k : Germ (U : Filter I) G)) ∈ U.starTupleSet A ↔ a ∈ A := by
  rw [mem_starTupleSet_iff, Germ.piEquiv_const, const_mem_starSet]

/-- The internal $n$-tuple extension of the empty set is empty. -/
@[simp]
lemma starTupleSet_empty : U.starTupleSet (∅ : Set (Fin n → G)) = ∅ := by
  simp [starTupleSet_eq_preimage_piEquiv]

/-- The internal $n$-tuple extension of the full set $G^n$ is $(\star G)^n$. -/
@[simp]
lemma starTupleSet_univ : U.starTupleSet (Set.univ : Set (Fin n → G)) = Set.univ := by
  simp [starTupleSet_eq_preimage_piEquiv]

/-- The internal $n$-tuple extension is monotone with respect to subset inclusion. -/
lemma starTupleSet_mono {A B : Set (Fin n → G)} (hAB : A ⊆ B) :
    U.starTupleSet A ⊆ U.starTupleSet B := by
  rw [starTupleSet_eq_preimage_piEquiv, starTupleSet_eq_preimage_piEquiv]
  exact Set.preimage_mono (starSet_mono U hAB)

/-- For $A, B \subseteq G^n$, $\star A \subseteq \star B$ if and only if $A \subseteq B$. -/
@[simp]
lemma starTupleSet_subset_starTupleSet_iff {A B : Set (Fin n → G)} :
    U.starTupleSet A ⊆ U.starTupleSet B ↔ A ⊆ B := by
  simp [starTupleSet_eq_preimage_piEquiv, Germ.piEquiv.surjective.preimage_subset_preimage_iff]

/-- For $A, B \subseteq G^n$, $\star A = \star B$ if and only if $A = B$. -/
@[simp]
lemma starTupleSet_inj {A B : Set (Fin n → G)} :
    U.starTupleSet A = U.starTupleSet B ↔ A = B := by
  simp [starTupleSet_eq_preimage_piEquiv, Germ.piEquiv.surjective.preimage_injective.eq_iff]

/-- The internal $n$-tuple extension map $\star(\cdot) : \mathcal{P}(G^n) \to
\mathcal{P}((\star G)^n)$ is injective. -/
lemma starTupleSet_injective :
    Function.Injective (U.starTupleSet (G := G) (n := n)) :=
  fun _ _ h ↦ (starTupleSet_inj U).mp h

/-- The internal $n$-tuple extension commutes with binary unions. -/
@[simp]
lemma starTupleSet_union (A B : Set (Fin n → G)) :
    U.starTupleSet (A ∪ B) = U.starTupleSet A ∪ U.starTupleSet B := by
  simp [starTupleSet_eq_preimage_piEquiv]

/-- The internal $n$-tuple extension commutes with binary intersections. -/
@[simp]
lemma starTupleSet_inter (A B : Set (Fin n → G)) :
    U.starTupleSet (A ∩ B) = U.starTupleSet A ∩ U.starTupleSet B := by
  simp [starTupleSet_eq_preimage_piEquiv]

/-- The internal $n$-tuple extension commutes with set complements. -/
@[simp]
lemma starTupleSet_compl (A : Set (Fin n → G)) :
    U.starTupleSet (Aᶜ) = (U.starTupleSet A)ᶜ := by
  simp [starTupleSet_eq_preimage_piEquiv]

/-- The internal $n$-tuple extension commutes with set differences. -/
@[simp]
lemma starTupleSet_sdiff (A B : Set (Fin n → G)) :
    U.starTupleSet (A \ B) = U.starTupleSet A \ U.starTupleSet B := by
  simp [starTupleSet_eq_preimage_piEquiv]

/-- For $A \subseteq G^n$, $\star A$ is nonempty if and only if $A$ is nonempty. -/
@[simp]
lemma starTupleSet_nonempty_iff {A : Set (Fin n → G)} :
    (U.starTupleSet A).Nonempty ↔ A.Nonempty := by
  rw [starTupleSet_eq_preimage_piEquiv, ← Equiv.image_symm_eq_preimage, Set.image_nonempty,
    starSet_nonempty_iff]

/-- The internal $n$-tuple extension of a singleton $\{a\}$ is the singleton $\{\star a\}$. -/
@[simp]
lemma starTupleSet_singleton (a : Fin n → G) :
    U.starTupleSet ({a} : Set (Fin n → G)) = {fun k ↦ (a k : Germ (U : Filter I) G)} := by
  rw [starTupleSet_eq_preimage_piEquiv, ← Equiv.image_symm_eq_preimage, starSet_singleton,
    Set.image_singleton, Germ.piEquiv_symm_const]

/-- The internal $n$-tuple extension commutes with inserting a single tuple into
$A \subseteq G^n$. -/
@[simp]
lemma starTupleSet_insert (a : Fin n → G) (A : Set (Fin n → G)) :
    U.starTupleSet (insert a A) =
      insert (fun k ↦ (a k : Germ (U : Filter I) G)) (U.starTupleSet A) := by
  rw [Set.insert_eq, starTupleSet_union, starTupleSet_singleton, ← Set.insert_eq]

/-- The diagonal image of any $n$-ary relation $A \subseteq G^n$ is contained in its internal
extension $\star A$. -/
lemma image_const_subset_starTupleSet (A : Set (Fin n → G)) :
    (fun a k ↦ (a k : Germ (U : Filter I) G)) '' A ⊆ U.starTupleSet A := by
  rintro _ ⟨a, ha, rfl⟩
  exact (const_mem_starTupleSet U).mpr ha

/-- If $A \subseteq G^n$ is finite, then its internal extension $\star A$ coincides with the image
of $A$ under the tuple diagonal embedding $a \mapsto \star a$. -/
theorem starTupleSet_eq_image_of_finite {A : Set (Fin n → G)} (hA : A.Finite) :
    U.starTupleSet A = (fun a k ↦ (a k : Germ (U : Filter I) G)) '' A := by
  rw [starTupleSet_eq_preimage_piEquiv, ← Equiv.image_symm_eq_preimage,
    starSet_eq_image_of_finite U hA, ← Set.image_comp]
  rfl

/-- The internal $n$-tuple extension distributes over finite indexed unions. -/
theorem starTupleSet_biUnion_finset {ι : Type*} (s : Finset ι) (A : ι → Set (Fin n → G)) :
    U.starTupleSet (⋃ i ∈ s, A i) = ⋃ i ∈ s, U.starTupleSet (A i) := by
  rw [starTupleSet_eq_preimage_piEquiv, starSet_biUnion_finset, Set.preimage_iUnion₂]
  simp_rw [← starTupleSet_eq_preimage_piEquiv]

/-- The internal $n$-tuple extension distributes over finite indexed intersections. -/
theorem starTupleSet_biInter_finset {ι : Type*} (s : Finset ι) (A : ι → Set (Fin n → G)) :
    U.starTupleSet (⋂ i ∈ s, A i) = ⋂ i ∈ s, U.starTupleSet (A i) := by
  rw [starTupleSet_eq_preimage_piEquiv, starSet_biInter_finset, Set.preimage_iInter₂]
  simp_rw [← starTupleSet_eq_preimage_piEquiv]

end Ultrafilter

end UltrapowerTupleExtensions

section FiniteIntersectionProperty

namespace Ultrafilter

/-- A collection of subsets $\mathcal{F} \subseteq \mathcal{P}(\alpha)$ has the finite intersection
property if every finite subcollection $s \subseteq \mathcal{F}$ has nonempty intersection
$\bigcap_{A \in s} A \neq \emptyset$. -/
def HasFiniteIntersectionProperty {α : Type*} (F : Set (Set α)) : Prop :=
  ∀ s : Finset (Set α), (s : Set (Set α)) ⊆ F → (⋂ A ∈ s, A).Nonempty

/-- A collection of subsets $F$ has the finite intersection property if and only if every finite
subcollection $s \subseteq F$ has nonempty intersection. -/
@[grind =]
lemma hasFiniteIntersectionProperty_iff {α : Type*} {F : Set (Set α)} :
    HasFiniteIntersectionProperty F ↔
      ∀ s : Finset (Set α), (s : Set (Set α)) ⊆ F → (⋂ A ∈ s, A).Nonempty :=
  Iff.rfl

/-- A collection of subsets $F \subseteq \mathcal{P}(\alpha)$ has the finite intersection property
if and only if the filter generated by $F$ via `Filter.generate` is non-bot. -/
theorem hasFiniteIntersectionProperty_iff_generate_neBot {α : Type*} {F : Set (Set α)} :
    HasFiniteIntersectionProperty F ↔ (Filter.generate F).NeBot := by
  rw [hasFiniteIntersectionProperty_iff, Filter.generate_neBot_iff]
  constructor
  · intro h t htS htFin
    classical
    simpa [Set.sInter_eq_biInter] using h htFin.toFinset (by simpa using htS)
  · intro h s hs
    simpa [Set.sInter_eq_biInter] using h (s : Set (Set α)) hs s.finite_toSet

/-- Every collection of subsets $F \subseteq \mathcal{P}(\alpha)$ with the finite intersection
property is contained in some ultrafilter on $\alpha$. -/
theorem HasFiniteIntersectionProperty.exists_ultrafilter {α : Type*} {F : Set (Set α)}
    (hF : HasFiniteIntersectionProperty F) :
    ∃ U : Ultrafilter α, ∀ A ∈ F, A ∈ U := by
  have : (Filter.generate F).NeBot := hasFiniteIntersectionProperty_iff_generate_neBot.mp hF
  exact ⟨Ultrafilter.of (Filter.generate F), fun _ hA ↦
    Ultrafilter.of_le (Filter.generate F) (Filter.mem_generate_of_mem hA)⟩

/-- If an indexed family $\{A_j\}_{j \in J}$ of subsets of $\alpha$ has nonempty intersection over
every finite subset $s \subseteq J$, then its range $\mathrm{Set.range}\,A$ has the finite
intersection property. -/
lemma hasFiniteIntersectionProperty_range {α : Type*} {J : Type*} {A : J → Set α}
    (hA : ∀ s : Finset J, (⋂ j ∈ s, A j).Nonempty) :
    HasFiniteIntersectionProperty (Set.range A) := by
  classical
  rw [hasFiniteIntersectionProperty_iff]
  intro s hs
  choose idx hidx using fun B (hB : B ∈ s) ↦ hs hB
  let t : Finset J := s.attach.image fun B ↦ idx B.val B.property
  obtain ⟨x, hx⟩ := hA t
  refine ⟨x, Set.mem_iInter₂.mpr fun B hB ↦ hidx B hB ▸ Set.mem_iInter₂.mp hx (idx B hB) ?_⟩
  exact Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩

/-- On any nonempty type $\alpha$, the singleton family $\{\mathrm{Set.univ}\}$ has the finite
intersection property. -/
lemma hasFiniteIntersectionProperty_singleton_univ {α : Type*} [Nonempty α] :
    HasFiniteIntersectionProperty ({Set.univ} : Set (Set α)) := by
  rw [hasFiniteIntersectionProperty_iff]
  exact fun _ hs ↦ ⟨Classical.arbitrary α,
    Set.mem_iInter₂.mpr fun _ hA ↦ by simp [Set.mem_singleton_iff.mp (hs hA)]⟩

/-- On any type $\alpha$, the singleton family $\{\emptyset\}$ does not have the finite
intersection property. -/
lemma not_hasFiniteIntersectionProperty_singleton_empty {α : Type*} :
    ¬ HasFiniteIntersectionProperty ({∅} : Set (Set α)) :=
  fun h ↦ by simpa using hasFiniteIntersectionProperty_iff.mp h {∅} (by simp)

/-- There exist a nontrivial type $\alpha$ and a nonempty collection $F$ of subsets of $\alpha$
satisfying `Ultrafilter.HasFiniteIntersectionProperty`. -/
theorem exists_nontrivial_hasFiniteIntersectionProperty :
    ∃ (α : Type) (_ : Nontrivial α) (F : Set (Set α)) (_ : F.Nonempty),
      HasFiniteIntersectionProperty F := by
  refine ⟨ℕ, inferInstance, Set.range Set.Ici, ⟨Set.Ici 0, 0, rfl⟩,
    hasFiniteIntersectionProperty_range fun s ↦ ?_⟩
  exact ⟨s.sup id, Set.mem_iInter₂.mpr fun _ hk ↦ Finset.le_sup (f := id) hk⟩

/-- There exist a nontrivial type $\alpha$ and a collection $F$ of nonempty subsets of $\alpha$
that does not satisfy `Ultrafilter.HasFiniteIntersectionProperty`. -/
theorem exists_nontrivial_not_hasFiniteIntersectionProperty :
    ∃ (α : Type) (_ : Nontrivial α) (F : Set (Set α)) (_ : ∀ A ∈ F, A.Nonempty),
      ¬ HasFiniteIntersectionProperty F := by
  refine ⟨ℕ, inferInstance, {{0}, {1}}, ?_, fun h ↦ ?_⟩
  · rintro A (rfl | rfl) <;> exact Set.singleton_nonempty _
  · simpa using hasFiniteIntersectionProperty_iff.mp h {{0}, {1}} (by simp)

end Ultrafilter

end FiniteIntersectionProperty

section SaturatedUltrapowerDefs

namespace Ultrafilter

universe u v

variable {I : Type v}

/-- An ultrapower $\star G = G^I / \mathcal{U}$ is saturated if for every $n \in \mathbb{N}$ and
every collection $\mathcal{F} \subseteq \mathcal{P}(G^n)$ with the finite intersection property,
the intersection $\bigcap_{A \in \mathcal{F}} \star A$ is nonempty. -/
def IsSaturatedUltrapower (U : Ultrafilter I) (G : Type u) : Prop :=
  ∀ (n : ℕ) (F : Set (Set (Fin n → G))),
    HasFiniteIntersectionProperty F → (⋂ A ∈ F, U.starTupleSet A).Nonempty

/-- An ultrapower $\star G$ is saturated if and only if every collection $F$ of subsets of $G^n$
with the finite intersection property has nonempty internal intersection. -/
@[grind =]
lemma isSaturatedUltrapower_iff (U : Ultrafilter I) {G : Type u} :
    U.IsSaturatedUltrapower G ↔
      ∀ (n : ℕ) (F : Set (Set (Fin n → G))),
        HasFiniteIntersectionProperty F → (⋂ A ∈ F, U.starTupleSet A).Nonempty :=
  Iff.rfl

end Ultrafilter

end SaturatedUltrapowerDefs

section SaturatedUltrapowerIntersections

/- Explicit universe levels `u`, `v`, and `w` allow `G`, `I`, and indexing families `J` to live in
independent universes. -/
namespace Ultrafilter

universe u v w

variable {I : Type v} {G : Type u}

/-- In a saturated ultrapower $\star G$, any indexed family $\{A_j\}_{j \in J}$ of subsets of
$G^n$ with the finite intersection property has nonempty internal intersection
$\bigcap_{j \in J} \star A_j \neq \emptyset$. -/
theorem IsSaturatedUltrapower.iInter_starTupleSet_nonempty
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {n : ℕ} {J : Type w}
    {A : J → Set (Fin n → G)} (hA : ∀ s : Finset J, (⋂ j ∈ s, A j).Nonempty) :
    (⋂ j : J, U.starTupleSet (A j)).Nonempty := by
  obtain ⟨x, hx⟩ :=
    (isSaturatedUltrapower_iff U).mp hU n (Set.range A) (hasFiniteIntersectionProperty_range hA)
  exact ⟨x, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter₂.mp hx (A j) ⟨j, rfl⟩⟩

/-- In a saturated ultrapower $\star G$, any indexed family $\{A_j\}_{j \in J}$ of subsets of $G$
with the finite intersection property has nonempty internal intersection
$\bigcap_{j \in J} \star A_j \neq \emptyset$. -/
theorem IsSaturatedUltrapower.iInter_starSet_nonempty
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {J : Type w}
    {A : J → Set G} (hA : ∀ s : Finset J, (⋂ j ∈ s, A j).Nonempty) :
    (⋂ j : J, U.starSet (A j)).Nonempty := by
  obtain ⟨x, hx⟩ := hU.iInter_starTupleSet_nonempty
    (A := fun j ↦ (fun a : Fin 1 → G ↦ a 0) ⁻¹' A j) fun s ↦ by
      obtain ⟨g, hg⟩ := hA s
      exact ⟨fun _ ↦ g, Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter₂.mp hg j hj⟩
  refine ⟨x 0, Set.mem_iInter.mpr fun j ↦ ?_⟩
  simpa [mem_starTupleSet_iff] using Set.mem_iInter.mp hx j

end Ultrafilter

end SaturatedUltrapowerIntersections

section CanonicalSaturatedUltrafilter

open Filter

namespace Ultrafilter

universe u

/-- For any type $\gamma$, the canonical directed ultrafilter on the finite subsets of $\gamma$
extending the cofinality filter `Filter.atTop`. -/
noncomputable def directedUltrafilter (γ : Type*) : Ultrafilter (Finset γ) :=
  Ultrafilter.of (Filter.atTop : Filter (Finset γ))

/-- Definitional unfolding of `Ultrafilter.directedUltrafilter` as the chosen ultrafilter extending
`Filter.atTop`. -/
theorem directedUltrafilter_def (γ : Type*) :
    directedUltrafilter γ = Ultrafilter.of (Filter.atTop : Filter (Finset γ)) :=
  rfl

/-- For any type $\gamma$, `Ultrafilter.directedUltrafilter` is finer than the cofinality filter
`Filter.atTop`. -/
theorem directedUltrafilter_le_atTop (γ : Type*) :
    (directedUltrafilter γ : Filter (Finset γ)) ≤ Filter.atTop := by
  rw [directedUltrafilter_def]
  exact Ultrafilter.of_le Filter.atTop

/-- Any property of finite subsets of $\gamma$ that holds eventually along `Filter.atTop` holds
eventually along `Ultrafilter.directedUltrafilter`. -/
theorem eventually_directedUltrafilter_of_atTop {γ : Type*} {P : Finset γ → Prop}
    (h : ∀ᶠ F in Filter.atTop, P F) :
    ∀ᶠ F in (directedUltrafilter γ : Filter (Finset γ)), P F :=
  h.filter_mono (directedUltrafilter_le_atTop γ)

/-- For every element $c \in \gamma$, the family of finite subsets containing $c$ belongs to
`Ultrafilter.directedUltrafilter`. -/
theorem eventually_mem_directedUltrafilter {γ : Type*} (c : γ) :
    ∀ᶠ F in (directedUltrafilter γ : Filter (Finset γ)), c ∈ F := by
  apply eventually_directedUltrafilter_of_atTop
  rw [Filter.eventually_atTop]
  exact ⟨{c}, fun _ hF ↦ Finset.singleton_subset_iff.mp hF⟩

variable (G : Type u)

/-- The canonical directed index set $\mathrm{Finset}(\Sigma n : \mathbb{N}, \mathcal{P}(G^n))$
used to construct a saturated ultrapower of $G$. -/
abbrev SaturatedIndex : Type u :=
  Finset (Σ n : ℕ, Set (Fin n → G))

/-- The canonical ultrafilter on `Ultrafilter.SaturatedIndex`, defined via
`Ultrafilter.directedUltrafilter`, whose ultrapower realizes `Ultrafilter.IsSaturatedUltrapower`
for $G$. -/
noncomputable def saturatedUltrafilter : Ultrafilter (SaturatedIndex G) :=
  directedUltrafilter (Σ n : ℕ, Set (Fin n → G))

/-- Definitional characterization of `Ultrafilter.saturatedUltrafilter` via
`Ultrafilter.directedUltrafilter`. -/
theorem saturatedUltrafilter_def :
    saturatedUltrafilter G = directedUltrafilter (Σ n : ℕ, Set (Fin n → G)) :=
  rfl

/-- For any type $G$, the ultrapower of $G$ with respect to `Ultrafilter.saturatedUltrafilter` on
`Ultrafilter.SaturatedIndex` is saturated. -/
theorem isSaturatedUltrapower_saturatedUltrafilter :
    (saturatedUltrafilter G).IsSaturatedUltrapower G := by
  classical
  rw [isSaturatedUltrapower_iff]
  intro n F hF
  let extract : (Σ m : ℕ, Set (Fin m → G)) → Finset (Set (Fin n → G)) := fun p ↦
    if h : p.1 = n then if h ▸ p.2 ∈ F then {h ▸ p.2} else ∅ else ∅
  have hsub : ∀ i : SaturatedIndex G, (i.biUnion extract : Set (Set (Fin n → G))) ⊆ F := by
    rintro i B hB
    obtain ⟨⟨m, C⟩, -, hBC⟩ := Finset.mem_biUnion.mp hB
    dsimp [extract] at hBC
    split_ifs at hBC with hm hCF
    · subst hm; exact Finset.mem_singleton.mp hBC ▸ hCF
    all_goals simp at hBC
  choose g hg using fun i : SaturatedIndex G ↦
    hasFiniteIntersectionProperty_iff.mp hF (i.biUnion extract) (hsub i)
  refine ⟨fun k ↦ ((fun i ↦ g i k) : Germ (saturatedUltrafilter G : Filter (SaturatedIndex G)) G),
    Set.mem_iInter₂.mpr fun A hA ↦ (coe_mem_starTupleSet _ _ _).mpr ?_⟩
  rw [saturatedUltrafilter_def]
  refine (eventually_mem_directedUltrafilter (⟨n, A⟩ : Σ m, Set (Fin m → G))).mono fun i hi ↦ ?_
  exact Set.mem_iInter₂.mp (hg i) A
    (Finset.mem_biUnion.mpr ⟨⟨n, A⟩, hi, by simp [extract, hA]⟩)

/-- For any type $G$, there exists an index type $I$ in the same universe and an ultrafilter
$\mathcal{U}$ on $I$ such that $\star G = G^I / \mathcal{U}$ is saturated. -/
theorem exists_isSaturatedUltrapower :
    ∃ (I : Type u) (U : Ultrafilter I), U.IsSaturatedUltrapower G :=
  ⟨SaturatedIndex G, saturatedUltrafilter G, isSaturatedUltrapower_saturatedUltrafilter G⟩

/-- There exist a nontrivial type $G$, an index type $I$, and an ultrafilter $\mathcal{U}$ on $I$
such that the ultrapower $\star G = G^I / \mathcal{U}$ satisfies
`Ultrafilter.IsSaturatedUltrapower`. -/
theorem exists_nontrivial_isSaturatedUltrapower :
    ∃ (G : Type) (_ : Nontrivial G) (I : Type) (U : Ultrafilter I),
      U.IsSaturatedUltrapower G :=
  ⟨ℕ, inferInstance, SaturatedIndex ℕ, saturatedUltrafilter ℕ,
    isSaturatedUltrapower_saturatedUltrafilter ℕ⟩

end Ultrafilter

end CanonicalSaturatedUltrafilter

section SaturatedUltrapowerNonstandard

open Filter

namespace Ultrafilter

universe u v

variable {I : Type v} {G : Type u}

/-- If $A \subseteq G^n$ is infinite and $\star G$ is saturated, there exists an element of
$\star A$ that does not belong to the standard image of $A$. -/
theorem IsSaturatedUltrapower.exists_mem_starTupleSet_notMem_image_of_infinite
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {n : ℕ} {A : Set (Fin n → G)}
    (hA : A.Infinite) :
    ∃ x ∈ U.starTupleSet A, x ∉ (fun a k ↦ (a k : Germ (U : Filter I) G)) '' A := by
  classical
  have hFIP : ∀ s : Finset A, (⋂ a ∈ s, (A \ {a.val})).Nonempty := fun s ↦ by
    refine ((hA.sdiff (Finset.finite_toSet (s.image Subtype.val))).nonempty).mono fun g hg ↦ ?_
    exact Set.mem_iInter₂.mpr fun a ha ↦
      ⟨hg.1, fun hga ↦ hg.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, hga.symm⟩))⟩
  obtain ⟨x, hx⟩ := hU.iInter_starTupleSet_nonempty (A := fun a : A ↦ A \ {a.val}) hFIP
  simp only [Set.mem_iInter, starTupleSet_sdiff, starTupleSet_singleton, Set.mem_sdiff,
    Set.mem_singleton_iff] at hx
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  exact ⟨x, (hx ⟨a₀, ha₀⟩).1, fun ⟨a, ha, hxa⟩ ↦ (hx ⟨a, ha⟩).2 hxa.symm⟩

/-- If $A \subseteq G^n$ is infinite and $\star G$ is saturated, the standard image of $A$ is a
strict subset of $\star A$. -/
theorem IsSaturatedUltrapower.image_ssubset_starTupleSet_of_infinite
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {n : ℕ} {A : Set (Fin n → G)}
    (hA : A.Infinite) :
    (fun a k ↦ (a k : Germ (U : Filter I) G)) '' A ⊂ U.starTupleSet A := by
  rw [Set.ssubset_iff_of_subset (image_const_subset_starTupleSet U A)]
  exact hU.exists_mem_starTupleSet_notMem_image_of_infinite hA

/-- If $A \subseteq G$ is infinite and $\star G$ is saturated, there exists an element of $\star A$
that does not belong to the standard image of $A$. -/
theorem IsSaturatedUltrapower.exists_mem_starSet_notMem_image_of_infinite
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {A : Set G} (hA : A.Infinite) :
    ∃ x ∈ U.starSet A, x ∉ (fun g : G ↦ (g : Germ (U : Filter I) G)) '' A := by
  have hA1 : ((fun (g : G) (_ : Fin 1) ↦ g) '' A).Infinite :=
    hA.image fun _ _ _ _ h ↦ congrFun h 0
  obtain ⟨y, hyA, hy_not⟩ := hU.exists_mem_starTupleSet_notMem_image_of_infinite hA1
  have hy0 : y 0 ∈ U.starSet A := by
    have hsub : (fun (g : G) (_ : Fin 1) ↦ g) '' A ⊆ (fun a : Fin 1 → G ↦ a 0) ⁻¹' A :=
      Set.image_subset_iff.mpr fun _ ha ↦ ha
    simpa [mem_starTupleSet_iff] using starTupleSet_mono U hsub hyA
  refine ⟨y 0, hy0, fun ⟨a, ha, hya⟩ ↦ hy_not ⟨fun _ ↦ a, ⟨a, ha, rfl⟩, ?_⟩⟩
  ext k
  simpa [Fin.eq_zero k] using hya

/-- If $A \subseteq G$ is infinite and $\star G$ is saturated, the standard image of $A$ is a
strict subset of $\star A$. -/
theorem IsSaturatedUltrapower.image_ssubset_starSet_of_infinite
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {A : Set G} (hA : A.Infinite) :
    (fun g : G ↦ (g : Germ (U : Filter I) G)) '' A ⊂ U.starSet A := by
  rw [Set.ssubset_iff_of_subset (image_const_subset_starSet U A)]
  exact hU.exists_mem_starSet_notMem_image_of_infinite hA

/-- A principal ultrafilter concentrated at $i_0 \in I$ is never saturated on an infinite type
$G$. -/
lemma not_isSaturatedUltrapower_pure_of_infinite [Infinite G] (i₀ : I) :
    ¬ (pure i₀ : Ultrafilter I).IsSaturatedUltrapower G := by
  intro hU
  obtain ⟨x, -, hx_not_mem⟩ :=
    hU.exists_mem_starSet_notMem_image_of_infinite (Set.infinite_univ (α := G))
  induction x using Germ.inductionOn with
  | h f =>
    apply hx_not_mem
    refine ⟨f i₀, Set.mem_univ _, ?_⟩
    exact Germ.coe_eq.mpr (mem_pure.mpr rfl)

/-- There exist a nontrivial type $G$, a nontrivial index type $I$, and an ultrafilter
$\mathcal{U}$ on $I$ whose ultrapower $\star G = G^I / \mathcal{U}$ does not satisfy
`Ultrafilter.IsSaturatedUltrapower`. -/
theorem exists_nontrivial_not_isSaturatedUltrapower :
    ∃ (G : Type) (_ : Nontrivial G) (I : Type) (_ : Nontrivial I) (U : Ultrafilter I),
      ¬ U.IsSaturatedUltrapower G :=
  ⟨ℕ, inferInstance, ℕ, inferInstance, pure 0, not_isSaturatedUltrapower_pure_of_infinite 0⟩

end Ultrafilter

end SaturatedUltrapowerNonstandard
