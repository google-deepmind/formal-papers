module

public import PaperLib.Computability.Realizability.Defs
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.PFun

/-!
# Categories of Assemblies, Modest and Partitioned Assemblies, and Cartesian Closure

This module develops assemblies over a partial combinatory algebra (`Assembly`), their equivalent
formulations via inhabited existence predicates (`Assembly.existencePred`,
`Assembly.ofExistencePred`) and multi-valued partial representations (`Assembly.multiRep`), modest
and partitioned assemblies (`Assembly.IsModest`, `Assembly.IsPartitioned`), relative tracked
morphisms (`Assembly.Tracks`, `AssemblyHom`), the category of assemblies (`AsmCat`), the full and
faithful codiscrete embedding (`Assembly.nabla`, `AsmCat.nablaFunctor`), the natural-number assembly
(`Assembly.natAsm`) and constancy of every morphism $\nabla \mathbb{N} \to N$ over nontrivial PCAs,
terminal, initial, binary product, indexed dependent coproduct, and binary coproduct assemblies, and
the exponential assembly (`Assembly.expAsm`) establishing Cartesian closure (`Assembly.evalHom`,
`Assembly.curryEquiv`).

## Main declarations

- `Realizability.Assembly`, `Realizability.Assembly.existencePred`,
  `Realizability.Assembly.ofExistencePred`, `Realizability.Assembly.multiRep`: assemblies,
  existence predicates $\mathsf{E}_S$, and multi-valued partial representations $\delta_S$.
- `Realizability.Assembly.IsModest`, `Realizability.Assembly.IsPartitioned`,
  `Realizability.Assembly.IsPartitioned.realizerOf`: modest and partitioned assemblies,
  characterizations, and canonical realizer extraction.
- `Realizability.Assembly.TracksInPCA`, `Realizability.Assembly.Tracks`,
  `Realizability.AssemblyHom`, `Realizability.AsmCat`: ambient and relative tracking predicates,
  tracked assembly morphisms, and the category $\mathsf{Asm}(A, A')$.
- `Realizability.Assembly.nabla`, `Realizability.Assembly.nablaHomEquiv`,
  `Realizability.AsmCat.nablaFunctor`, `Realizability.AsmCat.nablaFunctorFullyFaithful`: full and
  faithful codiscrete assembly functor $\nabla$.
- `Realizability.Assembly.natAsm`, `Realizability.Assembly.isPartitioned_natAsm`,
  `Realizability.Assembly.isModest_natAsm`, `Realizability.Assembly.natToNablaHom`,
  `Realizability.Assembly.eq_of_nablaNat_to_natAsm`,
  `Realizability.Assembly.not_nonempty_iso_nablaNat_natAsm`: natural-number assembly $N$ vs.
  $\nabla \mathbb{N}$.
- `Realizability.Assembly.unitAsm`, `Realizability.Assembly.emptyAsm`,
  `Realizability.Assembly.prodAsm`, `Realizability.Assembly.prodHomEquiv`,
  `Realizability.Assembly.sigmaAsm`, `Realizability.Assembly.sumAsm`,
  `Realizability.Assembly.sumHomEquiv`: limits and coproducts.
- `Realizability.Assembly.expAsm`, `Realizability.Assembly.evalHom`,
  `Realizability.Assembly.curryHom`, `Realizability.Assembly.uncurryHom`,
  `Realizability.Assembly.curryEquiv`, `Realizability.Assembly.IsModest.expAsm`: exponential
  assembly and Cartesian closure.

## References

* Andrej Bauer, *Instance reducibility and Weihrauch degrees*, arXiv:2106.01734 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Realizability

universe u v w z v₁

/-- An assembly over a partial combinatory algebra `A` consists of an underlying `carrier` type and
a binary realizability relation `Realizes : A → carrier → Prop` such that every element of
`carrier` admits at least one realizer in `A`. -/
structure Assembly.{u', v'} (A : Type u') [PartialCombinatoryAlgebra A] :
    Type (max u' (v' + 1)) where
  /-- Underlying carrier type $|S|$ of the assembly. -/
  carrier : Type v'
  /-- Binary realizability relation $r \Vdash_S x$ between elements of `A` and `carrier`. -/
  Realizes : A → carrier → Prop
  /-- Every element of `carrier` admits at least one realizer in `A`. -/
  exists_realizer : ∀ x : carrier, ∃ r : A, Realizes r x

namespace Assembly

open PartialCombinatoryAlgebra

section Basic

variable {A : Type u} [PartialCombinatoryAlgebra A]

/-- Coercion from an assembly `S` to its underlying carrier type `S.carrier`. -/
instance instCoeSort : CoeSort (Assembly.{u, v} A) (Type v) := ⟨Assembly.carrier⟩

/-- Existence predicate $\mathsf{E}_S(x) = \{r \in A \mid r \Vdash_S x\}$ of an assembly `S`. -/
def existencePred (S : Assembly.{u, v} A) (x : S.carrier) : Set A := {r : A | S.Realizes r x}

lemma existencePred_def (S : Assembly.{u, v} A) (x : S.carrier) :
    S.existencePred x = {r : A | S.Realizes r x} := rfl

@[simp, grind =] lemma mem_existencePred_iff {S : Assembly.{u, v} A} {x : S.carrier} {r : A} :
    r ∈ S.existencePred x ↔ S.Realizes r x := Iff.rfl

/-- Every value $\mathsf{E}_S(x)$ of the existence predicate of an assembly is nonempty. -/
theorem existencePred_nonempty (S : Assembly.{u, v} A) (x : S.carrier) :
    (S.existencePred x).Nonempty := S.exists_realizer x

/-- Reconstructs an assembly over `A` from an inhabited-set-valued existence predicate `E`. -/
def ofExistencePred {X : Type v} (E : X → {s : Set A // s.Nonempty}) : Assembly.{u, v} A :=
  ⟨X, fun r x ↦ r ∈ (E x).val, fun x ↦ (E x).property⟩

lemma ofExistencePred_def {X : Type v} (E : X → {s : Set A // s.Nonempty}) :
    ofExistencePred E = ⟨X, fun r x ↦ r ∈ (E x).val, fun x ↦ (E x).property⟩ := rfl

@[simp, grind =] lemma realizes_ofExistencePred_iff {X : Type v}
    (E : X → {s : Set A // s.Nonempty}) {r : A} {x : X} :
    (ofExistencePred E).Realizes r x ↔ r ∈ (E x).val := Iff.rfl

@[simp, grind =] lemma existencePred_ofExistencePred {X : Type v}
    (E : X → {s : Set A // s.Nonempty}) (x : X) :
    (ofExistencePred E).existencePred x = (E x).val := rfl

@[simp] theorem ofExistencePred_existencePred (S : Assembly.{u, v} A) :
    ofExistencePred (fun x : S.carrier ↦ ⟨S.existencePred x, S.existencePred_nonempty x⟩) = S := by
  cases S; rfl

/-- Extracting the inhabited existence predicate of `ofExistencePred E` recovers `E`. -/
theorem existencePred_ofExistencePred_subtype {X : Type v} (E : X → {s : Set A // s.Nonempty}) :
    (fun x : X ↦ ⟨(ofExistencePred E).existencePred x,
      (ofExistencePred E).existencePred_nonempty x⟩) = E := by funext x; exact Subtype.ext rfl

/-- Multi-valued partial representation $\delta_S : A \rightharpoonup \mathcal{P}(|S|)$ defined on
`{r : A | ∃ x : S.carrier, S.Realizes r x}` by $\delta_S(r) = \{x \mid r \Vdash_S x\}$. -/
def multiRep (S : Assembly.{u, v} A) : A →. Set S.carrier :=
  fun r ↦ ⟨∃ x : S.carrier, S.Realizes r x, fun _ ↦ {x : S.carrier | S.Realizes r x}⟩

lemma multiRep_def (S : Assembly.{u, v} A) (r : A) :
    S.multiRep r = ⟨∃ x : S.carrier, S.Realizes r x, fun _ ↦ {x : S.carrier | S.Realizes r x}⟩ :=
  rfl

@[simp, grind =] lemma dom_multiRep (S : Assembly.{u, v} A) :
    S.multiRep.Dom = {r : A | ∃ x : S.carrier, S.Realizes r x} := rfl

@[simp, grind =] lemma mem_dom_multiRep_iff {S : Assembly.{u, v} A} {r : A} :
    (S.multiRep r).Dom ↔ ∃ x : S.carrier, S.Realizes r x := Iff.rfl

@[simp, grind =] lemma mem_multiRep_iff {S : Assembly.{u, v} A} {r : A} {u : Set S.carrier} :
    u ∈ S.multiRep r ↔
      (∃ x : S.carrier, S.Realizes r x) ∧ u = {x : S.carrier | S.Realizes r x} := by
  rw [multiRep_def, Part.mem_mk_iff]
  exact ⟨fun ⟨h, hu⟩ ↦ ⟨h, hu.symm⟩, fun ⟨h, hu⟩ ↦ ⟨h, hu.symm⟩⟩

/-- Whenever $\delta_S(r)$ is defined with value `u`, the set `u` is nonempty. -/
theorem multiRep_nonempty_of_mem {S : Assembly.{u, v} A} {r : A} {u : Set S.carrier}
    (hu : u ∈ S.multiRep r) : u.Nonempty := by
  rcases mem_multiRep_iff.mp hu with ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx⟩

/-- Transposition between `Realizes` and the multi-valued representation `multiRep`. -/
theorem realizes_iff_exists_mem_multiRep {S : Assembly.{u, v} A} {r : A} {x : S.carrier} :
    S.Realizes r x ↔ ∃ u ∈ S.multiRep r, x ∈ u := by
  refine ⟨fun hrx ↦ ⟨{y | S.Realizes r y}, mem_multiRep_iff.mpr ⟨⟨x, hrx⟩, rfl⟩, hrx⟩, ?_⟩
  rintro ⟨u, hu, hxu⟩; rcases mem_multiRep_iff.mp hu with ⟨_, rfl⟩; exact hxu

/-- An assembly `S` is modest if `S.Realizes r x → S.Realizes r y → x = y`. -/
def IsModest (S : Assembly.{u, v} A) : Prop :=
  ∀ ⦃r : A⦄ ⦃x y : S.carrier⦄, S.Realizes r x → S.Realizes r y → x = y

lemma isModest_def (S : Assembly.{u, v} A) :
    S.IsModest = ∀ ⦃r : A⦄ ⦃x y : S.carrier⦄, S.Realizes r x → S.Realizes r y → x = y := rfl

@[simp, grind =] lemma isModest_iff {S : Assembly.{u, v} A} :
    S.IsModest ↔ ∀ ⦃r : A⦄ ⦃x y : S.carrier⦄, S.Realizes r x → S.Realizes r y → x = y := Iff.rfl

/-- `S` is modest iff every defined value of `multiRep` is a subsingleton. -/
theorem isModest_iff_forall_subsingleton_multiRep {S : Assembly.{u, v} A} :
    S.IsModest ↔ ∀ (r : A) (u : Set S.carrier), u ∈ S.multiRep r → u.Subsingleton := by
  rw [isModest_iff]; refine ⟨fun h r u hu x hx y hy ↦ ?_, fun h r x y hx hy ↦ ?_⟩
  · rcases mem_multiRep_iff.mp hu with ⟨_, rfl⟩; exact h hx hy
  · exact h r {z | S.Realizes r z} (mem_multiRep_iff.mpr ⟨⟨x, hx⟩, rfl⟩) hx hy

/-- `S` is modest iff every defined value of `multiRep` is a singleton. -/
theorem isModest_iff_forall_exists_singleton_multiRep {S : Assembly.{u, v} A} :
    S.IsModest ↔ ∀ (r : A) (u : Set S.carrier), u ∈ S.multiRep r → ∃ x : S.carrier, u = {x} := by
  rw [isModest_iff_forall_subsingleton_multiRep]; refine ⟨fun h r u hu ↦ ?_, fun h r u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := multiRep_nonempty_of_mem hu
    exact ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ h r u hu hy hx⟩⟩
  · obtain ⟨x, rfl⟩ := h r u hu; exact Set.subsingleton_singleton

/-- An assembly `S` is partitioned if `S.Realizes r x → S.Realizes s x → r = s`. -/
def IsPartitioned (S : Assembly.{u, v} A) : Prop :=
  ∀ ⦃r s : A⦄ ⦃x : S.carrier⦄, S.Realizes r x → S.Realizes s x → r = s

lemma isPartitioned_def (S : Assembly.{u, v} A) :
    S.IsPartitioned = ∀ ⦃r s : A⦄ ⦃x : S.carrier⦄, S.Realizes r x → S.Realizes s x → r = s := rfl

@[simp, grind =] lemma isPartitioned_iff {S : Assembly.{u, v} A} :
    S.IsPartitioned ↔ ∀ ⦃r s : A⦄ ⦃x : S.carrier⦄, S.Realizes r x → S.Realizes s x → r = s :=
  Iff.rfl

/-- `S` is partitioned iff every element admits a unique realizer. -/
theorem isPartitioned_iff_forall_existsUnique {S : Assembly.{u, v} A} :
    S.IsPartitioned ↔ ∀ x : S.carrier, ∃! r : A, S.Realizes r x := by
  rw [isPartitioned_iff]; refine ⟨fun h x ↦ ?_, fun h r s x hr hs ↦ ?_⟩
  · obtain ⟨r, hr⟩ := S.exists_realizer x; exact ⟨r, hr, fun s hs ↦ h hs hr⟩
  · obtain ⟨u, _, hu⟩ := h x; exact (hu r hr).trans (hu s hs).symm

/-- `S` is partitioned iff each existence predicate value $\mathsf{E}_S(x)$ is a singleton. -/
theorem isPartitioned_iff_forall_exists_singleton_existencePred {S : Assembly.{u, v} A} :
    S.IsPartitioned ↔ ∀ x : S.carrier, ∃ r : A, S.existencePred x = {r} := by
  rw [isPartitioned_iff_forall_existsUnique]; refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨r, hr, huniq⟩ := h x; exact ⟨r, Set.eq_singleton_iff_unique_mem.mpr ⟨hr, huniq⟩⟩
  · obtain ⟨r, hr⟩ := h x
    rcases Set.eq_singleton_iff_unique_mem.mp hr with ⟨hmem, huniq⟩; exact ⟨r, hmem, huniq⟩

/-- The unique realizer assigned to `x : S.carrier` in a partitioned assembly `S`. -/
noncomputable def IsPartitioned.realizerOf {S : Assembly.{u, v} A} (_ : S.IsPartitioned)
    (x : S.carrier) : A := (S.exists_realizer x).choose

/-- `hS.realizerOf x` realizes `x` in `S`. -/
theorem IsPartitioned.realizes_realizerOf {S : Assembly.{u, v} A} (hS : S.IsPartitioned)
    (x : S.carrier) : S.Realizes (hS.realizerOf x) x := (S.exists_realizer x).choose_spec

/-- Any realizer of `x` in a partitioned assembly coincides with `hS.realizerOf x`. -/
theorem IsPartitioned.eq_realizerOf {S : Assembly.{u, v} A} (hS : S.IsPartitioned)
    {r : A} {x : S.carrier} (hr : S.Realizes r x) : r = hS.realizerOf x :=
  hS hr (hS.realizes_realizerOf x)

/-- In a partitioned assembly `S`, `r` realizes `x` iff `r = hS.realizerOf x`. -/
@[grind =] theorem IsPartitioned.realizes_iff_eq_realizerOf {S : Assembly.{u, v} A}
    (hS : S.IsPartitioned) {r : A} {x : S.carrier} :
    S.Realizes r x ↔ r = hS.realizerOf x :=
  ⟨hS.eq_realizerOf, fun h ↦ h ▸ hS.realizes_realizerOf x⟩

/-- In a partitioned assembly `S`, $\mathsf{E}_S(x) = \{\mathrm{realizerOf}(x)\}$. -/
theorem IsPartitioned.existencePred_eq_singleton {S : Assembly.{u, v} A} (hS : S.IsPartitioned)
    (x : S.carrier) : S.existencePred x = {hS.realizerOf x} := by
  ext r; simp only [mem_existencePred_iff, hS.realizes_iff_eq_realizerOf, Set.mem_singleton_iff]

/-- Ambient PCA tracking: for all `s` realizing `x`, `(r · s)↓` realizes `f x`. -/
def TracksInPCA {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (r : A) (f : S.carrier → T.carrier) : Prop :=
  ∀ ⦃x : S.carrier⦄ ⦃s : A⦄, S.Realizes s x → ∃ t ∈ papp r s, T.Realizes t (f x)

lemma tracksInPCA_def {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (r : A) (f : S.carrier → T.carrier) :
    TracksInPCA r f =
      ∀ ⦃x : S.carrier⦄ ⦃s : A⦄, S.Realizes s x → ∃ t ∈ papp r s, T.Realizes t (f x) := rfl

/-- Relative tracking in an elementary sub-PCA `A'`: `r ∈ A'` and `r` tracks `f` in `A`. -/
def Tracks (A' : ElementarySubPCA A) {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (r : A) (f : S.carrier → T.carrier) : Prop :=
  r ∈ A' ∧ ∀ ⦃x : S.carrier⦄ ⦃s : A⦄, S.Realizes s x → ∃ t ∈ papp r s, T.Realizes t (f x)

lemma tracks_def (A' : ElementarySubPCA A) {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (r : A) (f : S.carrier → T.carrier) :
    Tracks A' r f =
      (r ∈ A' ∧ ∀ ⦃x : S.carrier⦄ ⦃s : A⦄, S.Realizes s x → ∃ t ∈ papp r s, T.Realizes t (f x)) :=
  rfl

lemma tracks_iff_mem_and_tracksInPCA {A' : ElementarySubPCA A}
    {S : Assembly.{u, v} A} {T : Assembly.{u, w} A} {r : A} {f : S.carrier → T.carrier} :
    Tracks A' r f ↔ r ∈ A' ∧ TracksInPCA r f := Iff.rfl

@[simp, grind =] lemma tracks_top_iff {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    {r : A} {f : S.carrier → T.carrier} :
    Tracks (⊤ : ElementarySubPCA A) r f ↔ TracksInPCA r f := by
  simp only [tracks_iff_mem_and_tracksInPCA, ElementarySubPCA.mem_top, true_and]

lemma Tracks.mem {A' : ElementarySubPCA A} {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    {r : A} {f : S.carrier → T.carrier} (h : Tracks A' r f) : r ∈ A' := h.1

lemma Tracks.tracksInPCA {A' : ElementarySubPCA A} {S : Assembly.{u, v} A}
    {T : Assembly.{u, w} A} {r : A} {f : S.carrier → T.carrier} (h : Tracks A' r f) :
    TracksInPCA r f := h.2

lemma Tracks.realizes {A' : ElementarySubPCA A} {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    {r : A} {f : S.carrier → T.carrier} (h : Tracks A' r f) {x : S.carrier} {s : A}
    (hs : S.Realizes s x) : ∃ t ∈ papp r s, T.Realizes t (f x) := h.2 hs

lemma Tracks.mono {A₁' A₂' : ElementarySubPCA A} (hA : A₁' ≤ A₂')
    {S : Assembly.{u, v} A} {T : Assembly.{u, w} A} {r : A} {f : S.carrier → T.carrier}
    (hr : Tracks A₁' r f) : Tracks A₂' r f := ⟨hA hr.1, hr.2⟩

/-- `iComb` tracks the identity map on any assembly relative to `A'`. -/
theorem tracks_iComb_id (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) :
    Tracks A' iComb (S := S) (T := S) _root_.id :=
  ⟨iComb_mem A', fun _ s hs ↦ ⟨s, by simp only [papp_iComb, Part.mem_some_iff], hs⟩⟩

/-- Composition of ambient PCA trackers via `bCombApp₂`. -/
theorem TracksInPCA.comp {S : Assembly.{u, v} A} {T : Assembly.{u, w} A} {U : Assembly.{u, z} A}
    {r₂ r₁ : A} {g : T.carrier → U.carrier} {f : S.carrier → T.carrier}
    (hg : TracksInPCA r₂ g) (hf : TracksInPCA r₁ f) :
    TracksInPCA (bCombApp₂ r₂ r₁) (g ∘ f) := fun _ _ hs ↦ by
  obtain ⟨u, hu, hfu⟩ := hf hs; obtain ⟨w, hw, hgfu⟩ := hg hfu
  exact ⟨w, mem_papp_bCombApp₂ hu hw, hgfu⟩

/-- Composition of relative `A'`-trackers via `bCombApp₂`. -/
theorem Tracks.comp {A' : ElementarySubPCA A}
    {S : Assembly.{u, v} A} {T : Assembly.{u, w} A} {U : Assembly.{u, z} A}
    {r₂ r₁ : A} {g : T.carrier → U.carrier} {f : S.carrier → T.carrier}
    (hg : Tracks A' r₂ g) (hf : Tracks A' r₁ f) :
    Tracks A' (bCombApp₂ r₂ r₁) (g ∘ f) :=
  ⟨bCombApp₂_mem hg.1 hf.1, hg.tracksInPCA.comp hf.tracksInPCA⟩
end Basic
end Assembly

/-- An assembly morphism from `S` to `T` relative to an elementary sub-PCA `A'` is a map between
underlying carriers admitting a tracker in `A'`. -/
structure AssemblyHom {A : Type u} [PartialCombinatoryAlgebra A] (A' : ElementarySubPCA A)
    (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) : Type (max u v w) where
  /-- Underlying function $|S| \to |T|$ of the assembly morphism. -/
  toFun : S.carrier → T.carrier
  /-- Existence of an element of `A'` tracking `toFun`. -/
  exists_tracker : ∃ r : A, Assembly.Tracks A' r toFun

namespace AssemblyHom
open PartialCombinatoryAlgebra
variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {S : Assembly.{u, v} A} {T : Assembly.{u, w} A} {U : Assembly.{u, z} A}

/-- Function coercion for assembly morphisms `AssemblyHom A' S T`. -/
instance instFunLike : FunLike (AssemblyHom A' S T) S.carrier T.carrier where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for assembly morphisms. -/
@[ext] theorem ext {f g : AssemblyHom A' S T} (h : ∀ x : S.carrier, f x = g x) : f = g :=
  DFunLike.ext f g h

lemma toFun_eq_coe (f : AssemblyHom A' S T) : f.toFun = f := rfl

@[simp, grind =] lemma coe_mk (f : S.carrier → T.carrier) (hf : ∃ r : A, Assembly.Tracks A' r f) :
    ((⟨f, hf⟩ : AssemblyHom A' S T) : S.carrier → T.carrier) = f := rfl

lemma mk_apply (f : S.carrier → T.carrier) (hf : ∃ r : A, Assembly.Tracks A' r f) (x : S.carrier) :
    (⟨f, hf⟩ : AssemblyHom A' S T) x = f x := rfl

/-- Chosen tracker in `A'` witnessing an assembly morphism `f`. -/
noncomputable def tracker (f : AssemblyHom A' S T) : A := f.exists_tracker.choose

/-- `f.tracker` tracks `f` relative to `A'`. -/
theorem tracks_tracker (f : AssemblyHom A' S T) : Assembly.Tracks A' f.tracker f :=
  f.exists_tracker.choose_spec

@[simp] lemma tracker_mem (f : AssemblyHom A' S T) : f.tracker ∈ A' := f.tracks_tracker.1

/-- Applying `f.tracker` to any realizer `s` of `x` yields a defined realizer of `f x`. -/
theorem tracker_realizes (f : AssemblyHom A' S T) {x : S.carrier} {s : A} (hs : S.Realizes s x) :
    ∃ t ∈ papp f.tracker s, T.Realizes t (f x) := f.tracks_tracker.2 hs

/-- Promotes an assembly morphism tracked in `A₁'` to `A₂'` along `A₁' ≤ A₂'`. -/
def mono {A₁' A₂' : ElementarySubPCA A} (hA : A₁' ≤ A₂') (f : AssemblyHom A₁' S T) :
    AssemblyHom A₂' S T := ⟨f, ⟨f.tracker, f.tracks_tracker.mono hA⟩⟩

@[simp, grind =] lemma mono_apply {A₁' A₂' : ElementarySubPCA A} (hA : A₁' ≤ A₂')
    (f : AssemblyHom A₁' S T) (x : S.carrier) : f.mono hA x = f x := rfl

variable (A' S) in
/-- The identity assembly morphism on `S`, tracked by `iComb ∈ A'`. -/
def id : AssemblyHom A' S S := ⟨_root_.id, ⟨iComb, Assembly.tracks_iComb_id A' S⟩⟩

lemma id_def (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) :
    AssemblyHom.id A' S = ⟨_root_.id, ⟨iComb, Assembly.tracks_iComb_id A' S⟩⟩ := rfl

@[simp, grind =] lemma id_apply (x : S.carrier) : AssemblyHom.id A' S x = x := rfl

lemma coe_id (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) :
    (AssemblyHom.id A' S : S.carrier → S.carrier) = _root_.id := rfl

/-- Composition `g.comp f` of assembly morphisms, tracked by `bCombApp₂ g.tracker f.tracker`. -/
def comp (g : AssemblyHom A' T U) (f : AssemblyHom A' S T) : AssemblyHom A' S U :=
  ⟨g ∘ f, ⟨bCombApp₂ g.tracker f.tracker, g.tracks_tracker.comp f.tracks_tracker⟩⟩

lemma comp_def (g : AssemblyHom A' T U) (f : AssemblyHom A' S T) :
    g.comp f = ⟨g ∘ f, ⟨bCombApp₂ g.tracker f.tracker, g.tracks_tracker.comp f.tracks_tracker⟩⟩ :=
  rfl

@[simp, grind =] lemma comp_apply (g : AssemblyHom A' T U) (f : AssemblyHom A' S T)
    (x : S.carrier) : (g.comp f) x = g (f x) := rfl

lemma coe_comp (g : AssemblyHom A' T U) (f : AssemblyHom A' S T) :
    (g.comp f : S.carrier → U.carrier) = g ∘ f := rfl

@[simp] lemma id_comp (f : AssemblyHom A' S T) : (AssemblyHom.id A' T).comp f = f := by ext; rfl

@[simp] lemma comp_id (f : AssemblyHom A' S T) : f.comp (AssemblyHom.id A' S) = f := by ext; rfl

/-- Associativity of composition of assembly morphisms. -/
theorem comp_assoc {V : Assembly.{u, v₁} A} (h : AssemblyHom A' U V)
    (g : AssemblyHom A' T U) (f : AssemblyHom A' S T) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

end AssemblyHom

/-- Object wrapper bundling assemblies over `A` into the category $\mathsf{Asm}(A, A')$ with
morphisms tracked in the elementary sub-PCA `A'`. -/
structure AsmCat.{u', v'} {A : Type u'} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) : Type (max u' (v' + 1)) where
  /-- Bundles an assembly over `A` as an object of `AsmCat A'`. -/
  ofAsm ::
  /-- Underlying assembly of an object in `AsmCat A'`. -/
  toAsm : Assembly.{u', v'} A

/-! ### Codiscrete functor $\nabla$, category `AsmCat`, and natural-number assembly $N$ -/

namespace Assembly
open PartialCombinatoryAlgebra

section NablaExplicit
variable (A : Type u) [PartialCombinatoryAlgebra A]

/-- Constant (codiscrete) assembly $\nabla X$ on a type `X`, with `Realizes _ _ := True`. -/
def nabla (X : Type v) : Assembly.{u, v} A := ⟨X, fun _ _ ↦ True, fun _ ↦ ⟨kComb, trivial⟩⟩

lemma nabla_def (X : Type v) : nabla A X = ⟨X, fun _ _ ↦ True, fun _ ↦ ⟨kComb, trivial⟩⟩ := rfl

/-- Natural-number assembly $N$ over `A`, with carrier `ℕ` and $r \Vdash_N n \iff r =
\overline{n}$. -/
def natAsm : Assembly.{u, 0} A := ⟨ℕ, fun r n ↦ r = numeral n, fun n ↦ ⟨numeral n, rfl⟩⟩

lemma natAsm_def : natAsm A = ⟨ℕ, fun r n ↦ r = numeral n, fun n ↦ ⟨numeral n, rfl⟩⟩ := rfl

/-- The natural-number assembly $N$ is unconditionally partitioned over every PCA `A`. -/
theorem isPartitioned_natAsm : (natAsm A).IsPartitioned := fun _ _ _ hr hs ↦ hr.trans hs.symm

/-- Over any nontrivial PCA `A`, the natural-number assembly $N$ is modest. -/
theorem isModest_natAsm [Nontrivial A] : (natAsm A).IsModest :=
  fun _ _ _ hm hn ↦ numeral_injective (hm.symm.trans hn)

/-- $\nabla \mathbb{N}$ is never modest since `kComb` realizes both `0` and `1`. -/
theorem not_isModest_nablaNat : ¬ (nabla A ℕ).IsModest := fun h ↦
  Nat.zero_ne_one (h (r := kComb) (x := (0 : ℕ)) (y := (1 : ℕ)) trivial trivial)
end NablaExplicit

section NablaMaps
variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

@[simp] lemma realizes_nabla {X : Type v} (r : A) (x : X) : (nabla A X).Realizes r x := trivial

@[simp, grind =] lemma realizes_natAsm_iff {r : A} {n : ℕ} :
    (natAsm A).Realizes r n ↔ r = numeral n := Iff.rfl

@[simp, grind =] lemma realizerOf_isPartitioned_natAsm (n : ℕ) :
    (isPartitioned_natAsm A).realizerOf n = numeral n :=
  ((isPartitioned_natAsm A).eq_realizerOf rfl).symm

/-- Over a nontrivial PCA `A`, $\nabla X$ is not partitioned for any nonempty `X`. -/
theorem not_isPartitioned_nabla [Nontrivial A] {X : Type v} [Nonempty X] :
    ¬ (nabla A X).IsPartitioned := fun h ↦
  trueComb_ne_falseComb (h (x := Classical.arbitrary X) trivial trivial)

/-- Every function `h : X → Y` is tracked from `nabla A X` to `nabla A Y` by `iComb ∈ A'`. -/
theorem tracks_iComb_nabla (A' : ElementarySubPCA A) {X : Type v} {Y : Type w} (h : X → Y) :
    Tracks A' iComb (S := nabla A X) (T := nabla A Y) h :=
  ⟨iComb_mem A', fun _ s _ ↦ ⟨s, by simp only [papp_iComb, Part.mem_some_iff], trivial⟩⟩

/-- Lifts any function `h : X → Y` to an assembly morphism `nabla A X → nabla A Y`. -/
def nablaMap (A' : ElementarySubPCA A) {X : Type v} {Y : Type w} (h : X → Y) :
    AssemblyHom A' (nabla A X) (nabla A Y) := ⟨h, ⟨iComb, tracks_iComb_nabla A' h⟩⟩

lemma nablaMap_def (A' : ElementarySubPCA A) {X : Type v} {Y : Type w} (h : X → Y) :
    nablaMap A' h = ⟨h, ⟨iComb, tracks_iComb_nabla A' h⟩⟩ := rfl

@[simp, grind =] lemma nablaMap_apply {X : Type v} {Y : Type w} (h : X → Y) (x : X) :
    nablaMap A' h x = h x := rfl

@[simp] lemma nablaMap_id (X : Type v) :
    nablaMap A' (_root_.id : X → X) = AssemblyHom.id A' (nabla A X) := by ext; rfl

@[simp] lemma nablaMap_comp {X : Type v} {Y : Type w} {Z : Type z} (g : Y → Z) (f : X → Y) :
    nablaMap A' (g ∘ f) = (nablaMap A' g).comp (nablaMap A' f) := by ext; rfl

/-- Bijection between functions `X → Y` and assembly morphisms `nabla A X → nabla A Y`. -/
def nablaHomEquiv (A' : ElementarySubPCA A) (X : Type v) (Y : Type w) :
    (X → Y) ≃ AssemblyHom A' (nabla A X) (nabla A Y) :=
  ⟨nablaMap A', fun f ↦ f, fun _ ↦ rfl, fun _ ↦ by ext; rfl⟩

lemma nablaHomEquiv_apply {X : Type v} {Y : Type w} (h : X → Y) :
    nablaHomEquiv A' X Y h = nablaMap A' h := rfl

@[simp, grind =] lemma nablaHomEquiv_apply_apply {X : Type v} {Y : Type w} (h : X → Y) (x : X) :
    nablaHomEquiv A' X Y h x = h x := rfl

@[simp, grind =] lemma nablaHomEquiv_symm_apply {X : Type v} {Y : Type w}
    (f : AssemblyHom A' (nabla A X) (nabla A Y)) : (nablaHomEquiv A' X Y).symm f = f := rfl

/-- `iComb` tracks the identity map $N \to \nabla \mathbb{N}$. -/
theorem tracks_iComb_natToNabla (A' : ElementarySubPCA A) :
    Tracks A' iComb (S := natAsm A) (T := nabla A ℕ) _root_.id :=
  ⟨iComb_mem A', fun _ s _ ↦ ⟨s, by simp only [papp_iComb, Part.mem_some_iff], trivial⟩⟩

/-- `kComb` also tracks the identity map $N \to \nabla \mathbb{N}$ since $(\mathsf{k} \cdot s)↓$. -/
theorem tracks_kComb_natToNabla (A' : ElementarySubPCA A) :
    Tracks A' kComb (S := natAsm A) (T := nabla A ℕ) _root_.id :=
  ⟨A'.kComb_mem, fun _ s _ ↦ ⟨kApp s, by simp only [papp_kComb, Part.mem_some_iff], trivial⟩⟩

/-- Canonical identity assembly morphism $N \to \nabla \mathbb{N}$ tracked by `iComb ∈ A'`. -/
def natToNablaHom (A' : ElementarySubPCA A) : AssemblyHom A' (natAsm A) (nabla A ℕ) :=
  ⟨_root_.id, ⟨iComb, tracks_iComb_natToNabla A'⟩⟩

lemma natToNablaHom_def (A' : ElementarySubPCA A) :
    natToNablaHom A' = ⟨_root_.id, ⟨iComb, tracks_iComb_natToNabla A'⟩⟩ := rfl

@[simp, grind =] lemma natToNablaHom_apply (n : ℕ) : natToNablaHom A' n = n := rfl

/-- Over a nontrivial PCA `A`, every assembly morphism $f : \nabla \mathbb{N} \to N$ takes equal
values on all natural numbers. -/
theorem eq_of_nablaNat_to_natAsm [Nontrivial A] (f : AssemblyHom A' (nabla A ℕ) (natAsm A))
    (m n : ℕ) : f m = f n := by
  obtain ⟨t₁, ht₁, hm⟩ := f.tracker_realizes (x := m) (s := kComb) trivial
  obtain ⟨t₂, ht₂, hn⟩ := f.tracker_realizes (x := n) (s := kComb) trivial
  have hm' : t₁ = numeral (f m) := hm; have hn' : t₂ = numeral (f n) := hn
  exact numeral_injective (hm' ▸ hn' ▸ Part.mem_unique ht₁ ht₂)

/-- Over a nontrivial PCA `A`, every assembly morphism $f : \nabla \mathbb{N} \to N$ is constant. -/
theorem exists_const_of_nablaNat_to_natAsm [Nontrivial A]
    (f : AssemblyHom A' (nabla A ℕ) (natAsm A)) : ∃ c : ℕ, ∀ m : ℕ, f m = c :=
  ⟨f (0 : ℕ), fun m ↦ eq_of_nablaNat_to_natAsm f m 0⟩

end NablaMaps

end Assembly

namespace AsmCat

open CategoryTheory

variable {A : Type u} [PartialCombinatoryAlgebra A]

@[simp] lemma toAsm_ofAsm (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) :
    (AsmCat.ofAsm (A' := A') S).toAsm = S := rfl

@[simp] lemma ofAsm_toAsm {A' : ElementarySubPCA A} (X : AsmCat.{u, v} A') :
    AsmCat.ofAsm X.toAsm = X := rfl

/-- Category instance on $\mathsf{Asm}(A, A')$ with morphisms `AssemblyHom A' X.toAsm Y.toAsm`. -/
instance instCategory (A' : ElementarySubPCA A) : Category.{max u v} (AsmCat.{u, v} A') where
  Hom X Y := AssemblyHom A' X.toAsm Y.toAsm
  id X := AssemblyHom.id A' X.toAsm
  comp f g := g.comp f

/-- Concrete category structure on `AsmCat A'` sending `X` to `X.toAsm.carrier`. -/
instance instConcreteCategory (A' : ElementarySubPCA A) :
    ConcreteCategory.{v} (AsmCat.{u, v} A') (fun X Y ↦ AssemblyHom A' X.toAsm Y.toAsm) where
  hom f := f
  ofHom f := f

/-- Bundles an `AssemblyHom A' S T` as a categorical morphism in `AsmCat A'`. -/
def ofHom {A' : ElementarySubPCA A} {S T : Assembly.{u, v} A} (f : AssemblyHom A' S T) :
    AsmCat.ofAsm (A' := A') S ⟶ AsmCat.ofAsm T :=
  ConcreteCategory.ofHom (C := AsmCat.{u, v} A') f

/-- Extracts the underlying `AssemblyHom` of a categorical morphism in `AsmCat A'`. -/
def hom {A' : ElementarySubPCA A} {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) :
    AssemblyHom A' X.toAsm Y.toAsm :=
  ConcreteCategory.hom (C := AsmCat.{u, v} A') f

@[simp] lemma hom_ofHom {A' : ElementarySubPCA A} {S T : Assembly.{u, v} A}
    (f : AssemblyHom A' S T) : AsmCat.hom (AsmCat.ofHom f) = f := rfl

@[simp] lemma ofHom_hom {A' : ElementarySubPCA A} {X Y : AsmCat.{u, v} A'}
    (f : X ⟶ Y) : ConcreteCategory.ofHom (C := AsmCat.{u, v} A') (AsmCat.hom f) = f := rfl

@[simp, grind =] lemma hom_id {A' : ElementarySubPCA A} (X : AsmCat.{u, v} A') :
    AsmCat.hom (𝟙 X) = AssemblyHom.id A' X.toAsm := rfl

@[simp, grind =] lemma hom_comp {A' : ElementarySubPCA A} {X Y Z : AsmCat.{u, v} A'}
    (f : X ⟶ Y) (g : Y ⟶ Z) : AsmCat.hom (f ≫ g) = (AsmCat.hom g).comp (AsmCat.hom f) := rfl

/-- Constant (codiscrete) embedding functor $\nabla : \mathsf{Set} \to \mathsf{Asm}(A, A')$. -/
def nablaFunctor (A' : ElementarySubPCA A) : Type v ⥤ AsmCat.{u, v} A' where
  obj X := AsmCat.ofAsm (Assembly.nabla A X)
  map f := AsmCat.ofHom (Assembly.nablaMap A' fun x ↦ f x)
  map_id _ := ConcreteCategory.ext (by ext; rfl)
  map_comp _ := fun _ ↦ ConcreteCategory.ext (by ext; rfl)

@[simp] lemma nablaFunctor_obj (A' : ElementarySubPCA A) (X : Type v) :
    (nablaFunctor.{u, v} A').obj X = AsmCat.ofAsm (Assembly.nabla A X) := rfl

@[simp, grind =] lemma hom_nablaFunctor_map (A' : ElementarySubPCA A) {X Y : Type v} (f : X ⟶ Y) :
    AsmCat.hom ((nablaFunctor.{u, v} A').map f) = Assembly.nablaMap A' (fun x ↦ f x) := rfl

/-- The constant assembly functor $\nabla : \mathsf{Set} \to \mathsf{Asm}(A, A')$ is full and
faithful. -/
def nablaFunctorFullyFaithful (A' : ElementarySubPCA A) :
    (nablaFunctor.{u, v} A').FullyFaithful where
  preimage f := TypeCat.ofHom (fun x ↦ AsmCat.hom f x)
  map_preimage _ := ConcreteCategory.ext (by ext; rfl)
  preimage_map _ := by ext; rfl

/-- `nablaFunctor A'` is a full functor. -/
instance instFullNablaFunctor (A' : ElementarySubPCA A) : (nablaFunctor.{u, v} A').Full :=
  (nablaFunctorFullyFaithful.{u, v} A').full

/-- `nablaFunctor A'` is a faithful functor. -/
instance instFaithfulNablaFunctor (A' : ElementarySubPCA A) : (nablaFunctor.{u, v} A').Faithful :=
  (nablaFunctorFullyFaithful.{u, v} A').faithful

end AsmCat

/-! ### Non-isomorphism $\nabla \mathbb{N} \not\cong N$, limits, coproducts, and exponentials -/

namespace Assembly

open PartialCombinatoryAlgebra CategoryTheory

/-- Over a nontrivial PCA `A`, $\nabla \mathbb{N}$ and $N$ are not isomorphic in `AsmCat A'`. -/
theorem not_nonempty_iso_nablaNat_natAsm {A : Type u} [PartialCombinatoryAlgebra A] [Nontrivial A]
    (A' : ElementarySubPCA A) :
    ¬ Nonempty (AsmCat.ofAsm (A' := A') (nabla A ℕ) ≅ AsmCat.ofAsm (natAsm A)) := by
  rintro ⟨e⟩
  let z0 : (nabla A ℕ).carrier := (0 : ℕ); let z1 : (nabla A ℕ).carrier := (1 : ℕ)
  have h01 : AsmCat.hom e.hom z0 = AsmCat.hom e.hom z1 :=
    eq_of_nablaNat_to_natAsm (AsmCat.hom e.hom) 0 1
  have hinv := congrArg AsmCat.hom e.hom_inv_id
  have h0 : AsmCat.hom e.inv (AsmCat.hom e.hom z0) = z0 := DFunLike.congr_fun hinv z0
  have h1 : AsmCat.hom e.inv (AsmCat.hom e.hom z1) = z1 := DFunLike.congr_fun hinv z1
  exact Nat.zero_ne_one (h0.symm.trans ((congrArg (AsmCat.hom e.inv) h01).trans h1))

section TerminalInitialExplicit
variable (A : Type u) [PartialCombinatoryAlgebra A]

/-- Terminal assembly $\mathbf{1}$ with carrier `PUnit` and trivial realizability relation. -/
def unitAsm : Assembly.{u, v} A := ⟨PUnit.{v + 1}, fun _ _ ↦ True, fun _ ↦ ⟨kComb, trivial⟩⟩

lemma unitAsm_def : unitAsm.{u, v} A = ⟨PUnit.{v + 1}, fun _ _ ↦ True, fun _ ↦ ⟨kComb, trivial⟩⟩ :=
  rfl

/-- The terminal assembly `unitAsm` is modest. -/
theorem isModest_unitAsm : (unitAsm.{u, v} A).IsModest := fun _ x y _ _ ↦ by cases x; cases y; rfl

/-- Initial assembly $\mathbf{0}$ with empty carrier `PEmpty`. -/
def emptyAsm : Assembly.{u, v} A :=
  ⟨PEmpty.{v + 1}, fun _ x ↦ PEmpty.elim x, fun x ↦ PEmpty.elim x⟩

lemma emptyAsm_def :
    emptyAsm.{u, v} A = ⟨PEmpty.{v + 1}, fun _ x ↦ PEmpty.elim x, fun x ↦ PEmpty.elim x⟩ := rfl

/-- The initial assembly `emptyAsm` is vacuously modest. -/
theorem isModest_emptyAsm : (emptyAsm.{u, v} A).IsModest := fun _ x ↦ PEmpty.elim x

/-- The initial assembly `emptyAsm` is vacuously partitioned. -/
theorem isPartitioned_emptyAsm : (emptyAsm.{u, v} A).IsPartitioned := fun _ _ x ↦ PEmpty.elim x
end TerminalInitialExplicit

section TerminalInitialMaps

variable {A : Type u} [PartialCombinatoryAlgebra A]

@[simp] lemma realizes_unitAsm (r : A) (x : PUnit.{v + 1}) : (unitAsm.{u, v} A).Realizes r x :=
  trivial

/-- Canonical morphism from `S` to `unitAsm`, tracked by `iComb`. -/
def terminalHom (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) :
    AssemblyHom A' S (unitAsm.{u, w} A) :=
  ⟨fun _ ↦ PUnit.unit,
    ⟨iComb, iComb_mem A', fun _ s _ ↦ ⟨s, by simp only [papp_iComb, Part.mem_some_iff], trivial⟩⟩⟩

@[simp, grind =] lemma terminalHom_apply {A' : ElementarySubPCA A} {S : Assembly.{u, v} A}
    (x : S.carrier) : terminalHom.{u, v, w} A' S x = PUnit.unit := rfl

/-- Uniqueness of morphisms into the terminal assembly `unitAsm`. -/
theorem terminalHom_unique {A' : ElementarySubPCA A} {S : Assembly.{u, v} A}
    (f : AssemblyHom A' S (unitAsm.{u, w} A)) : f = terminalHom A' S := by ext x; cases f x; rfl

/-- Unique hom-set instance into the terminal assembly `unitAsm`. -/
instance instUniqueHomUnitAsm (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) :
    Unique (AssemblyHom A' S (unitAsm.{u, w} A)) := ⟨⟨terminalHom A' S⟩, terminalHom_unique⟩

/-- Canonical morphism from `emptyAsm` to any assembly `S`. -/
def initialHom (A' : ElementarySubPCA A) (S : Assembly.{u, w} A) :
    AssemblyHom A' (emptyAsm.{u, v} A) S :=
  ⟨PEmpty.elim, ⟨iComb, iComb_mem A', fun x ↦ PEmpty.elim x⟩⟩

/-- Uniqueness of morphisms out of `emptyAsm`. -/
theorem initialHom_unique {A' : ElementarySubPCA A} {S : Assembly.{u, w} A}
    (f : AssemblyHom A' (emptyAsm.{u, v} A) S) : f = initialHom A' S := by
  ext x; exact PEmpty.elim x

/-- Unique hom-set instance out of the initial assembly `emptyAsm`. -/
instance instUniqueHomFromEmptyAsm (A' : ElementarySubPCA A) (S : Assembly.{u, w} A) :
    Unique (AssemblyHom A' (emptyAsm.{u, v} A) S) := ⟨⟨initialHom A' S⟩, initialHom_unique⟩

end TerminalInitialMaps

section Products

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {U : Assembly.{u, z} A} {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}

/-- Binary product assembly $S \times T$ over `A`, with $r \Vdash_{S \times T} (x, y)$ iff
$\mathsf{fst} \cdot r \Vdash_S x$ and $\mathsf{snd} \cdot r \Vdash_T y$. -/
def prodAsm (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) : Assembly.{u, max v w} A where
  carrier := S.carrier × T.carrier
  Realizes r p :=
    (∃ a ∈ papp fstComb r, S.Realizes a p.1) ∧ (∃ b ∈ papp sndComb r, T.Realizes b p.2)
  exists_realizer p :=
    let ⟨r₁, hr₁⟩ := S.exists_realizer p.1; let ⟨r₂, hr₂⟩ := T.exists_realizer p.2
    ⟨pair r₁ r₂, ⟨r₁, by simp, hr₁⟩, ⟨r₂, by simp, hr₂⟩⟩

@[simp, grind =] lemma realizes_prodAsm_iff {r : A} {p : S.carrier × T.carrier} :
    (S.prodAsm T).Realizes r p ↔
      (∃ a ∈ papp fstComb r, S.Realizes a p.1) ∧ (∃ b ∈ papp sndComb r, T.Realizes b p.2) :=
  Iff.rfl

/-- Pairing `pair r₁ r₂` of realizers of `x` and `y` realizes `(x, y)` in `S.prodAsm T`. -/
theorem realizes_prodAsm_pair {r₁ r₂ : A} {x : S.carrier} {y : T.carrier}
    (hx : S.Realizes r₁ x) (hy : T.Realizes r₂ y) :
    (S.prodAsm T).Realizes (pair r₁ r₂) (x, y) :=
  ⟨⟨r₁, by simp only [papp_fstComb_pair, Part.mem_some_iff], hx⟩,
    ⟨r₂, by simp only [papp_sndComb_pair, Part.mem_some_iff], hy⟩⟩

/-- Binary products preserve modesty of assemblies. -/
theorem IsModest.prodAsm (hS : S.IsModest) (hT : T.IsModest) : (S.prodAsm T).IsModest := by
  rintro r ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨⟨a₁, ha₁, hx₁⟩, ⟨b₁, hb₁, hy₁⟩⟩ ⟨⟨a₂, ha₂, hx₂⟩, ⟨b₂, hb₂, hy₂⟩⟩
  cases Part.mem_unique ha₁ ha₂; cases Part.mem_unique hb₁ hb₂
  exact Prod.ext (hS hx₁ hx₂) (hT hy₁ hy₂)

/-- First projection morphism $\pi_1 : S \times T \to S$, tracked by `fstComb ∈ A'`. -/
def fstHom (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    AssemblyHom A' (S.prodAsm T) S :=
  ⟨Prod.fst, ⟨fstComb, fstComb_mem A', fun _ _ hp ↦ hp.1⟩⟩

@[simp, grind =] lemma fstHom_apply (p : S.carrier × T.carrier) : fstHom A' S T p = p.1 := rfl

/-- Second projection morphism $\pi_2 : S \times T \to T$, tracked by `sndComb ∈ A'`. -/
def sndHom (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    AssemblyHom A' (S.prodAsm T) T :=
  ⟨Prod.snd, ⟨sndComb, sndComb_mem A', fun _ _ hp ↦ hp.2⟩⟩

@[simp, grind =] lemma sndHom_apply (p : S.carrier × T.carrier) : sndHom A' S T p = p.2 := rfl

private lemma mem_eval_pair_app {r₁ r₂ q a b : A} (ha : a ∈ papp r₁ q) (hb : b ∈ papp r₂ q) :
    pair a b ∈ papp (abst₁ (.app (.app (.const pairComb)
      (.app (.const r₁) (.var 0))) (.app (.const r₂) (.var 0)))) q := by
  have hp : pair a b ∈ papp₂ pairComb a b := by simp only [papp₂_pairComb, Part.mem_some_iff]
  rcases mem_papp₂_iff.mp hp with ⟨v, hv, hvb⟩; apply mem_papp_abst₁
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    pappPart_some_some]
  exact mem_pappPart_iff.mpr ⟨v, mem_pappPart_iff.mpr ⟨pairComb, Part.mem_some _, a, ha, hv⟩,
    b, hb, hvb⟩

/-- Universal product pairing $\langle f, g \rangle : U \to S \times T$. -/
def prodLift (f : AssemblyHom A' U S) (g : AssemblyHom A' U T) :
    AssemblyHom A' U (S.prodAsm T) where
  toFun u := (f u, g u)
  exists_tracker := by
    refine ⟨abst₁ (.app (.app (.const pairComb) (.app (.const f.tracker) (.var 0)))
      (.app (.const g.tracker) (.var 0))),
      abst₁_mem ⟨⟨pairComb_mem A', f.tracker_mem, trivial⟩, g.tracker_mem, trivial⟩,
      fun _ _ hq ↦ ?_⟩
    obtain ⟨a, ha, hfa⟩ := f.tracker_realizes hq; obtain ⟨b, hb, hgb⟩ := g.tracker_realizes hq
    exact ⟨pair a b, mem_eval_pair_app ha hb, realizes_prodAsm_pair hfa hgb⟩

@[simp, grind =] lemma prodLift_apply (f : AssemblyHom A' U S) (g : AssemblyHom A' U T)
    (u : U.carrier) : prodLift f g u = (f u, g u) := rfl

@[simp] lemma fstHom_comp_prodLift (f : AssemblyHom A' U S) (g : AssemblyHom A' U T) :
    (fstHom A' S T).comp (prodLift f g) = f := by ext; rfl

@[simp] lemma sndHom_comp_prodLift (f : AssemblyHom A' U S) (g : AssemblyHom A' U T) :
    (sndHom A' S T).comp (prodLift f g) = g := by ext; rfl

@[simp] lemma prodLift_fst_snd (h : AssemblyHom A' U (S.prodAsm T)) :
    prodLift ((fstHom A' S T).comp h) ((sndHom A' S T).comp h) = h := by ext u; rfl

/-- Universal binary product equivalence $\mathrm{Hom}(U, S \times T) \simeq
\mathrm{Hom}(U, S) \times \mathrm{Hom}(U, T)$ in $\mathsf{Asm}(A, A')$. -/
def prodHomEquiv (A' : ElementarySubPCA A) (U : Assembly.{u, z} A)
    (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    AssemblyHom A' U (S.prodAsm T) ≃ AssemblyHom A' U S × AssemblyHom A' U T :=
  ⟨fun h ↦ ((fstHom A' S T).comp h, (sndHom A' S T).comp h), fun fg ↦ prodLift fg.1 fg.2,
    prodLift_fst_snd, fun _ ↦ Prod.ext (fstHom_comp_prodLift _ _) (sndHom_comp_prodLift _ _)⟩

@[simp, grind =] lemma prodHomEquiv_apply (h : AssemblyHom A' U (S.prodAsm T)) :
    prodHomEquiv A' U S T h = ((fstHom A' S T).comp h, (sndHom A' S T).comp h) := rfl

@[simp, grind =] lemma prodHomEquiv_symm_apply (fg : AssemblyHom A' U S × AssemblyHom A' U T) :
    (prodHomEquiv A' U S T).symm fg = prodLift fg.1 fg.2 := rfl

/-- Functorial action $f \times g : S_1 \times T_1 \to S_2 \times T_2$ of `prodAsm` on morphisms. -/
def prodMap {S₁ : Assembly.{u, v} A} {S₂ : Assembly.{u, w} A}
    {T₁ : Assembly.{u, z} A} {T₂ : Assembly.{u, v₁} A}
    (f : AssemblyHom A' S₁ S₂) (g : AssemblyHom A' T₁ T₂) :
    AssemblyHom A' (S₁.prodAsm T₁) (S₂.prodAsm T₂) :=
  prodLift (f.comp (fstHom A' S₁ T₁)) (g.comp (sndHom A' S₁ T₁))

@[simp, grind =] lemma prodMap_apply {S₁ : Assembly.{u, v} A} {S₂ : Assembly.{u, w} A}
    {T₁ : Assembly.{u, z} A} {T₂ : Assembly.{u, v₁} A}
    (f : AssemblyHom A' S₁ S₂) (g : AssemblyHom A' T₁ T₂) (p : S₁.carrier × T₁.carrier) :
    prodMap f g p = (f p.1, g p.2) := rfl

end Products

section Coproducts

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Indexed dependent coproduct assembly $\coprod_{i \in I} S_i$ over an index assembly `I`. -/
def sigmaAsm (I : Assembly.{u, v} A) (S : I.carrier → Assembly.{u, w} A) :
    Assembly.{u, max v w} A where
  carrier := Σ i : I.carrier, (S i).carrier
  Realizes r p :=
    (∃ a ∈ papp fstComb r, I.Realizes a p.1) ∧ (∃ b ∈ papp sndComb r, (S p.1).Realizes b p.2)
  exists_realizer p :=
    let ⟨r₁, hr₁⟩ := I.exists_realizer p.1; let ⟨r₂, hr₂⟩ := (S p.1).exists_realizer p.2
    ⟨pair r₁ r₂, ⟨r₁, by simp, hr₁⟩, ⟨r₂, by simp, hr₂⟩⟩

@[simp, grind =] lemma realizes_sigmaAsm_iff {I : Assembly.{u, v} A}
    {S : I.carrier → Assembly.{u, w} A} {r : A} {p : Σ i : I.carrier, (S i).carrier} :
    (I.sigmaAsm S).Realizes r p ↔
      (∃ a ∈ papp fstComb r, I.Realizes a p.1) ∧
        (∃ b ∈ papp sndComb r, (S p.1).Realizes b p.2) := Iff.rfl

/-- Pairing `pair r₁ r₂` of realizers of `i` and `x` realizes `⟨i, x⟩` in `I.sigmaAsm S`. -/
theorem realizes_sigmaAsm_pair {I : Assembly.{u, v} A} {S : I.carrier → Assembly.{u, w} A}
    {r₁ r₂ : A} {i : I.carrier} {x : (S i).carrier}
    (hi : I.Realizes r₁ i) (hx : (S i).Realizes r₂ x) :
    (I.sigmaAsm S).Realizes (pair r₁ r₂) ⟨i, x⟩ :=
  ⟨⟨r₁, by simp only [papp_fstComb_pair, Part.mem_some_iff], hi⟩,
    ⟨r₂, by simp only [papp_sndComb_pair, Part.mem_some_iff], hx⟩⟩

/-- Indexed dependent coproducts preserve modesty of assemblies. -/
theorem IsModest.sigmaAsm {I : Assembly.{u, v} A} {S : I.carrier → Assembly.{u, w} A}
    (hI : I.IsModest) (hS : ∀ i : I.carrier, (S i).IsModest) : (I.sigmaAsm S).IsModest := by
  rintro r ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ ⟨⟨a₁, ha₁, hi₁⟩, ⟨b₁, hb₁, hx₁⟩⟩ ⟨⟨a₂, ha₂, hi₂⟩, ⟨b₂, hb₂, hx₂⟩⟩
  cases Part.mem_unique ha₁ ha₂; have hij : i₁ = i₂ := hI hi₁ hi₂; subst hij
  cases Part.mem_unique hb₁ hb₂; exact congrArg (Sigma.mk i₁) (hS i₁ hx₁ hx₂)

/-- First projection morphism `(I.sigmaAsm S) → I`, tracked by `fstComb ∈ A'`. -/
def sigmaFstHom (A' : ElementarySubPCA A) (I : Assembly.{u, v} A)
    (S : I.carrier → Assembly.{u, w} A) : AssemblyHom A' (I.sigmaAsm S) I :=
  ⟨Sigma.fst, ⟨fstComb, fstComb_mem A', fun _ _ hp ↦ hp.1⟩⟩

@[simp, grind =] lemma sigmaFstHom_apply {I : Assembly.{u, v} A}
    {S : I.carrier → Assembly.{u, w} A} (p : Σ i : I.carrier, (S i).carrier) :
    sigmaFstHom A' I S p = p.1 := rfl

private lemma mem_eval_const_pair {c s : A} :
    pair c s ∈ papp (abst₁ (.app (.app (.const pairComb) (.const c)) (.var 0))) s := by
  have hp : pair c s ∈ papp₂ pairComb c s := by simp only [papp₂_pairComb, Part.mem_some_iff]
  rcases mem_papp₂_iff.mp hp with ⟨v, hv, hvs⟩; apply mem_papp_abst₁
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    pappPart_some_some]
  exact mem_pappPart_iff.mpr ⟨v, hv, s, Part.mem_some s, hvs⟩

/-- Fiber inclusion `S i → I.sigmaAsm S` associated to an index `i` realized by `rᵢ ∈ A'`. -/
def sigmaMkHom {I : Assembly.{u, v} A} (S : I.carrier → Assembly.{u, w} A)
    {i : I.carrier} {rᵢ : A} (hmem : rᵢ ∈ A') (hi : I.Realizes rᵢ i) :
    AssemblyHom A' (S i) (I.sigmaAsm S) where
  toFun x := ⟨i, x⟩
  exists_tracker := by
    exact ⟨abst₁ (.app (.app (.const pairComb) (.const rᵢ)) (.var 0)),
      abst₁_mem ⟨⟨pairComb_mem A', hmem⟩, trivial⟩,
      fun _ s hs ↦ ⟨pair rᵢ s, mem_eval_const_pair, realizes_sigmaAsm_pair hi hs⟩⟩

@[simp, grind =] lemma sigmaMkHom_apply {I : Assembly.{u, v} A} (S : I.carrier → Assembly.{u, w} A)
    {i : I.carrier} {rᵢ : A} (hmem : rᵢ ∈ A') (hi : I.Realizes rᵢ i) (x : (S i).carrier) :
    sigmaMkHom S hmem hi x = ⟨i, x⟩ := rfl

variable {S : Assembly.{u, v} A} {T : Assembly.{u, w} A} {U : Assembly.{u, z} A}

/-- Binary coproduct assembly $S + T$ over `A`, tagging `Sum.inl` with `0̄` and `Sum.inr` with
`1̄`. -/
def sumAsm (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) : Assembly.{u, max v w} A where
  carrier := S.carrier ⊕ T.carrier
  Realizes r
    | Sum.inl x => papp fstComb r = Part.some (numeral 0) ∧ ∃ a ∈ papp sndComb r, S.Realizes a x
    | Sum.inr y => papp fstComb r = Part.some (numeral 1) ∧ ∃ b ∈ papp sndComb r, T.Realizes b y
  exists_realizer
    | Sum.inl x =>
      let ⟨r₁, hr₁⟩ := S.exists_realizer x
      ⟨pair (numeral 0) r₁, papp_fstComb_pair _ _, r₁, by simp, hr₁⟩
    | Sum.inr y =>
      let ⟨r₂, hr₂⟩ := T.exists_realizer y
      ⟨pair (numeral 1) r₂, papp_fstComb_pair _ _, r₂, by simp, hr₂⟩

@[simp, grind =] lemma realizes_sumAsm_inl_iff {r : A} {x : S.carrier} :
    (S.sumAsm T).Realizes r (Sum.inl x) ↔
      papp fstComb r = Part.some (numeral 0) ∧ ∃ a ∈ papp sndComb r, S.Realizes a x := Iff.rfl

@[simp, grind =] lemma realizes_sumAsm_inr_iff {r : A} {y : T.carrier} :
    (S.sumAsm T).Realizes r (Sum.inr y) ↔
      papp fstComb r = Part.some (numeral 1) ∧ ∃ b ∈ papp sndComb r, T.Realizes b y := Iff.rfl

/-- Tagged pair `pair (numeral 0) r` realizes `Sum.inl x` in `S.sumAsm T`. -/
theorem realizes_sumAsm_inl_pair (T : Assembly.{u, w} A) {r : A} {x : S.carrier}
    (hx : S.Realizes r x) : (S.sumAsm T).Realizes (pair (numeral 0) r) (Sum.inl x) :=
  ⟨papp_fstComb_pair _ _, ⟨r, by simp only [papp_sndComb_pair, Part.mem_some_iff], hx⟩⟩

/-- Tagged pair `pair (numeral 1) r` realizes `Sum.inr y` in `S.sumAsm T`. -/
theorem realizes_sumAsm_inr_pair (S : Assembly.{u, v} A) {r : A} {y : T.carrier}
    (hy : T.Realizes r y) : (S.sumAsm T).Realizes (pair (numeral 1) r) (Sum.inr y) :=
  ⟨papp_fstComb_pair _ _, ⟨r, by simp only [papp_sndComb_pair, Part.mem_some_iff], hy⟩⟩

/-- Over a nontrivial PCA `A`, no element simultaneously realizes `Sum.inl x` and `Sum.inr y`. -/
theorem not_realizes_sumAsm_inl_and_inr [Nontrivial A] {r : A} {x : S.carrier} {y : T.carrier} :
    ¬ ((S.sumAsm T).Realizes r (Sum.inl x) ∧ (S.sumAsm T).Realizes r (Sum.inr y)) := by
  rintro ⟨⟨h0, _⟩, ⟨h1, _⟩⟩
  exact Nat.zero_ne_one (numeral_injective (Part.some_injective (h0.symm.trans h1)))

/-- Over a nontrivial PCA `A`, binary coproducts preserve modesty of assemblies. -/
theorem IsModest.sumAsm [Nontrivial A] (hS : S.IsModest) (hT : T.IsModest) :
    (S.sumAsm T).IsModest := by
  rintro r (x₁ | y₁) (x₂ | y₂) h₁ h₂
  · rcases h₁ with ⟨_, a₁, ha₁, hx₁⟩; rcases h₂ with ⟨_, a₂, ha₂, hx₂⟩
    cases Part.mem_unique ha₁ ha₂; exact congrArg Sum.inl (hS hx₁ hx₂)
  · exact (not_realizes_sumAsm_inl_and_inr ⟨h₁, h₂⟩).elim
  · exact (not_realizes_sumAsm_inl_and_inr ⟨h₂, h₁⟩).elim
  · rcases h₁ with ⟨_, b₁, hb₁, hy₁⟩; rcases h₂ with ⟨_, b₂, hb₂, hy₂⟩
    cases Part.mem_unique hb₁ hb₂; exact congrArg Sum.inr (hT hy₁ hy₂)

/-- Left coproduct injection `inl : S → S + T` tracked by `[s] ⟨0̄, s⟩ ∈ A'`. -/
def inlHom (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    AssemblyHom A' S (S.sumAsm T) where
  toFun := Sum.inl
  exists_tracker := by
    exact ⟨abst₁ (.app (.app (.const pairComb) (.const (numeral 0))) (.var 0)),
      abst₁_mem ⟨⟨pairComb_mem A', numeral_mem A' 0⟩, trivial⟩,
      fun _ s hs ↦ ⟨pair (numeral 0) s, mem_eval_const_pair, realizes_sumAsm_inl_pair T hs⟩⟩

@[simp, grind =] lemma inlHom_apply (x : S.carrier) : inlHom A' S T x = Sum.inl x := rfl

/-- Right coproduct injection `inr : T → S + T` tracked by `[s] ⟨1̄, s⟩ ∈ A'`. -/
def inrHom (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    AssemblyHom A' T (S.sumAsm T) where
  toFun := Sum.inr
  exists_tracker := by
    exact ⟨abst₁ (.app (.app (.const pairComb) (.const (numeral 1))) (.var 0)),
      abst₁_mem ⟨⟨pairComb_mem A', numeral_mem A' 1⟩, trivial⟩,
      fun _ s hs ↦ ⟨pair (numeral 1) s, mem_eval_const_pair, realizes_sumAsm_inr_pair S hs⟩⟩

@[simp, grind =] lemma inrHom_apply (y : T.carrier) : inrHom A' S T y = Sum.inr y := rfl

private def sumBranchThunk (r : A) : PCATerm A 1 :=
  (PCATerm.app (.const r) (.app (.const sndComb) (.var (0 : Fin 1).castSucc)) :
    PCATerm A 2).abstractLast

private lemma sumBranchThunk_constsIn {r : A} (hr : r ∈ A') : (sumBranchThunk r).ConstsIn A' :=
  PCATerm.constsIn_abstractLast ⟨hr, sndComb_mem A', trivial⟩

private lemma mem_papp_sumBranchThunk {r p a w : A} (ha : a ∈ papp sndComb p) (hw : w ∈ papp r a) :
    ∃ th ∈ (sumBranchThunk r).eval ![p], w ∈ papp th iComb := by
  let u : PCATerm A 2 := .app (.const r) (.app (.const sndComb) (.var (0 : Fin 1).castSucc))
  obtain ⟨th, hth⟩ := Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast u ![p])
  refine ⟨th, hth, ?_⟩
  have hev : w ∈ u.eval (Fin.snoc ![p] iComb) := by
    simp only [u, PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Fin.snoc_castSucc,
      Matrix.cons_val_zero, pappPart_some_some]
    exact mem_pappPart_iff.mpr ⟨r, Part.mem_some r, a, ha, hw⟩
  have hm := PCATerm.mem_eval_abstractLast_papp hev
  rwa [Part.eq_some_iff.mpr hth, Part.bind_some] at hm

private lemma mem_eval_branchZero_term {tF tG : PCATerm A 1} {p m thF thG w : A}
    (hm : papp fstComb p = Part.some m) (hF : thF ∈ tF.eval ![p]) (hG : thG ∈ tG.eval ![p])
    (hw : w ∈ papp₃ branchZeroComb m thF thG) :
    w ∈ papp (abst₁ (.app (.app (.app (.const branchZeroComb)
      (.app (.const fstComb) (.var 0))) tF) tG)) p := by
  rcases mem_papp₃_iff.mp hw with ⟨u₂, hu₂, hwu⟩; rcases mem_papp₂_iff.mp hu₂ with ⟨u₁, hu₁, hu₁₂⟩
  apply mem_papp_abst₁
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    pappPart_some_some, hm]
  exact mem_pappPart_iff.mpr ⟨u₂, mem_pappPart_iff.mpr ⟨u₁, hu₁, thF, hF, hu₁₂⟩, thG, hG, hwu⟩

/-- Universal coproduct copairing $[f, g] : S + T \to U$ tracked via thunked `branchZeroComb`. -/
def sumDesc (f : AssemblyHom A' S U) (g : AssemblyHom A' T U) : AssemblyHom A' (S.sumAsm T) U where
  toFun := Sum.elim f g
  exists_tracker := by
    let tF := sumBranchThunk f.tracker; let tG := sumBranchThunk g.tracker
    refine ⟨abst₁ (.app (.app (.app (.const branchZeroComb)
      (.app (.const fstComb) (.var 0))) tF) tG),
      abst₁_mem ⟨⟨⟨branchZeroComb_mem A', fstComb_mem A', trivial⟩,
        sumBranchThunk_constsIn f.tracker_mem⟩, sumBranchThunk_constsIn g.tracker_mem⟩, ?_⟩
    rintro (x | y) p hp
    · rcases hp with ⟨hm, a, ha, hx⟩; obtain ⟨w, hw, hfw⟩ := f.tracker_realizes hx
      obtain ⟨thF, hF, hwF⟩ := mem_papp_sumBranchThunk ha hw
      obtain ⟨thG, hG⟩ := Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast _ ![p])
      exact ⟨w, mem_eval_branchZero_term hm hF hG (mem_papp₃_branchZeroComb_zero hwF), hfw⟩
    · rcases hp with ⟨hm, b, hb, hy⟩; obtain ⟨w, hw, hgw⟩ := g.tracker_realizes hy
      obtain ⟨thF, hF⟩ := Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast _ ![p])
      obtain ⟨thG, hG, hwG⟩ := mem_papp_sumBranchThunk hb hw
      exact ⟨w, mem_eval_branchZero_term hm hF hG
        (mem_papp₃_branchZeroComb_succ (n := 0) hwG), hgw⟩

@[simp, grind =] lemma sumDesc_apply_inl (f : AssemblyHom A' S U) (g : AssemblyHom A' T U)
    (x : S.carrier) : sumDesc f g (Sum.inl x) = f x := rfl

@[simp, grind =] lemma sumDesc_apply_inr (f : AssemblyHom A' S U) (g : AssemblyHom A' T U)
    (y : T.carrier) : sumDesc f g (Sum.inr y) = g y := rfl

@[simp] lemma sumDesc_comp_inlHom (f : AssemblyHom A' S U) (g : AssemblyHom A' T U) :
    (sumDesc f g).comp (inlHom A' S T) = f := by ext; rfl

@[simp] lemma sumDesc_comp_inrHom (f : AssemblyHom A' S U) (g : AssemblyHom A' T U) :
    (sumDesc f g).comp (inrHom A' S T) = g := by ext; rfl

@[simp] lemma sumDesc_inlHom_inrHom (h : AssemblyHom A' (S.sumAsm T) U) :
    sumDesc (h.comp (inlHom A' S T)) (h.comp (inrHom A' S T)) = h := by ext (x | y) <;> rfl

/-- Universal binary coproduct equivalence $\mathrm{Hom}(S + T, U) \simeq
\mathrm{Hom}(S, U) \times \mathrm{Hom}(T, U)$ in $\mathsf{Asm}(A, A')$. -/
def sumHomEquiv (A' : ElementarySubPCA A) (S : Assembly.{u, v} A)
    (T : Assembly.{u, w} A) (U : Assembly.{u, z} A) :
    AssemblyHom A' (S.sumAsm T) U ≃ AssemblyHom A' S U × AssemblyHom A' T U :=
  ⟨fun h ↦ (h.comp (inlHom A' S T), h.comp (inrHom A' S T)), fun fg ↦ sumDesc fg.1 fg.2,
    sumDesc_inlHom_inrHom, fun _ ↦ Prod.ext (sumDesc_comp_inlHom _ _) (sumDesc_comp_inrHom _ _)⟩

@[simp, grind =] lemma sumHomEquiv_apply (h : AssemblyHom A' (S.sumAsm T) U) :
    sumHomEquiv A' S T U h = (h.comp (inlHom A' S T), h.comp (inrHom A' S T)) := rfl

@[simp, grind =] lemma sumHomEquiv_symm_apply (fg : AssemblyHom A' S U × AssemblyHom A' T U) :
    (sumHomEquiv A' S T U).symm fg = sumDesc fg.1 fg.2 := rfl
end Coproducts

section CartesianClosure
variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {U : Assembly.{u, z} A} {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}

/-- Exponential assembly $T^S$ over `A`, whose carrier consists of maps $|S| \to |T|$ tracked by
some element of the ambient PCA `A` (not restricted to an elementary sub-PCA). -/
def expAsm (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) : Assembly.{u, max v w} A where
  carrier := {f : S.carrier → T.carrier //
    ∃ r : A, ∀ ⦃x : S.carrier⦄ ⦃s : A⦄, S.Realizes s x → ∃ t ∈ papp r s, T.Realizes t (f x)}
  Realizes r f :=
    ∀ ⦃x : S.carrier⦄ ⦃s : A⦄, S.Realizes s x → ∃ t ∈ papp r s, T.Realizes t (f.val x)
  exists_realizer f := f.property

@[simp, grind =] lemma realizes_expAsm_iff {r : A} {f : (S.expAsm T).carrier} :
    (S.expAsm T).Realizes r f ↔
      ∀ ⦃x : S.carrier⦄ ⦃s : A⦄, S.Realizes s x → ∃ t ∈ papp r s, T.Realizes t (f.val x) :=
  Iff.rfl

lemma realizes_expAsm_iff_tracksInPCA {r : A} {f : (S.expAsm T).carrier} :
    (S.expAsm T).Realizes r f ↔ TracksInPCA r f.val := Iff.rfl

/-- If `T` is modest, then `S.expAsm T` is modest for every assembly `S`. -/
theorem IsModest.expAsm (hT : T.IsModest) : (S.expAsm T).IsModest := by
  intro r f g hrf hrg; apply Subtype.ext; funext x
  obtain ⟨s, hs⟩ := S.exists_realizer x
  obtain ⟨t₁, ht₁, htf⟩ := hrf hs; obtain ⟨t₂, ht₂, htg⟩ := hrg hs
  cases Part.mem_unique ht₁ ht₂; exact hT htf htg

/-- Over a nontrivial PCA `A`, `S.expAsm (natAsm A)` (in particular $N^N$) is modest. -/
theorem isModest_expAsm_natAsm [Nontrivial A] (S : Assembly.{u, v} A) :
    (S.expAsm (natAsm A)).IsModest := (isModest_natAsm A).expAsm

/-- Evaluation morphism $\mathrm{ev} : T^S \times S \to T$, $(f, x) \mapsto f(x)$, tracked by
`[p] (fst · p) · (snd · p) ∈ A'`. -/
def evalHom (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    AssemblyHom A' ((S.expAsm T).prodAsm S) T where
  toFun p := p.1.val p.2
  exists_tracker := by
    refine ⟨abst₁ (.app (.app (.const fstComb) (.var 0)) (.app (.const sndComb) (.var 0))),
      abst₁_mem ⟨⟨fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩,
      fun ⟨_, _⟩ _ ⟨⟨rf, hrf_mem, hrf⟩, ⟨s, hs_mem, hs⟩⟩ ↦ ?_⟩
    obtain ⟨t, ht, htf⟩ := hrf hs; refine ⟨t, mem_papp_abst₁ ?_, htf⟩
    simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
      pappPart_some_some]
    exact mem_pappPart_iff.mpr ⟨rf, hrf_mem, s, hs_mem, ht⟩

@[simp, grind =] lemma evalHom_apply (p : (S.expAsm T).carrier × S.carrier) :
    evalHom A' S T p = p.1.val p.2 := rfl

private def curryTerm (r : A) : PCATerm A 2 :=
  .app (.const r) (.app (.app (.const pairComb) (.var 0)) (.var 1))

private lemma mem_papp_curryTerm_app₁ {r q s w : A} (hw : w ∈ papp r (pair q s)) :
    w ∈ papp (abst₂App₁ (curryTerm r) q) s := by
  have hp : pair q s ∈ papp₂ pairComb q s := by simp only [papp₂_pairComb, Part.mem_some_iff]
  rcases mem_papp₂_iff.mp hp with ⟨v, hv, hvs⟩; apply mem_papp_abst₂App₁
  simp only [curryTerm, PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pappPart_some_some]
  exact mem_pappPart_iff.mpr ⟨r, Part.mem_some r, pair q s,
    mem_pappPart_iff.mpr ⟨v, hv, s, Part.mem_some s, hvs⟩, hw⟩

/-- Curries an assembly morphism $h : U \times S \to T$ to $\widetilde{h} : U \to T^S$, tracked by
`[q, s] c_{h.tracker} · ⟨q, s⟩ ∈ A'`. -/
def curryHom (h : AssemblyHom A' (U.prodAsm S) T) : AssemblyHom A' U (S.expAsm T) where
  toFun u := ⟨fun x ↦ h (u, x), by
    obtain ⟨q, hq⟩ := U.exists_realizer u
    refine ⟨abst₂App₁ (curryTerm h.tracker) q, fun _ _ hs ↦ ?_⟩
    obtain ⟨t, ht, htu⟩ := h.tracker_realizes (realizes_prodAsm_pair hq hs)
    exact ⟨t, mem_papp_curryTerm_app₁ ht, htu⟩⟩
  exists_tracker := by
    refine ⟨abst₂ (curryTerm h.tracker),
      abst₂_mem ⟨h.tracker_mem, ⟨pairComb_mem A', trivial⟩, trivial⟩, fun _ q hq ↦ ?_⟩
    refine ⟨abst₂App₁ (curryTerm h.tracker) q, by simp, fun _ _ hs ↦ ?_⟩
    obtain ⟨t, ht, htu⟩ := h.tracker_realizes (realizes_prodAsm_pair hq hs)
    exact ⟨t, mem_papp_curryTerm_app₁ ht, htu⟩

@[simp, grind =] lemma curryHom_apply_val (h : AssemblyHom A' (U.prodAsm S) T) (u : U.carrier)
    (x : S.carrier) : (curryHom h u).val x = h (u, x) := rfl

/-- Uncurries $k : U \to T^S$ to $\mathrm{ev} \circ (k \times \mathrm{id}_S) : U \times S \to T$. -/
def uncurryHom (k : AssemblyHom A' U (S.expAsm T)) : AssemblyHom A' (U.prodAsm S) T :=
  (evalHom A' S T).comp (prodMap k (AssemblyHom.id A' S))

lemma uncurryHom_def (k : AssemblyHom A' U (S.expAsm T)) :
    uncurryHom k = (evalHom A' S T).comp (prodMap k (AssemblyHom.id A' S)) := rfl

@[simp, grind =] lemma uncurryHom_apply (k : AssemblyHom A' U (S.expAsm T))
    (p : U.carrier × S.carrier) : uncurryHom k p = (k p.1).val p.2 := rfl

@[simp] lemma uncurryHom_curryHom (h : AssemblyHom A' (U.prodAsm S) T) :
    uncurryHom (curryHom h) = h := by ext ⟨u, x⟩; rfl

@[simp] lemma curryHom_uncurryHom (k : AssemblyHom A' U (S.expAsm T)) :
    curryHom (uncurryHom k) = k := by ext u; apply Subtype.ext; funext x; rfl

/-- Cartesian-closed hom-set equivalence $\mathrm{Hom}(U \times S, T) \simeq \mathrm{Hom}(U, T^S)$
in $\mathsf{Asm}(A, A')$. -/
def curryEquiv (A' : ElementarySubPCA A) (U : Assembly.{u, z} A)
    (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    AssemblyHom A' (U.prodAsm S) T ≃ AssemblyHom A' U (S.expAsm T) :=
  ⟨curryHom, uncurryHom, uncurryHom_curryHom, curryHom_uncurryHom⟩

lemma curryEquiv_apply (h : AssemblyHom A' (U.prodAsm S) T) :
    curryEquiv A' U S T h = curryHom h := rfl

lemma curryEquiv_symm_apply (k : AssemblyHom A' U (S.expAsm T)) :
    (curryEquiv A' U S T).symm k = uncurryHom k := rfl

@[simp, grind =] lemma curryEquiv_apply_apply (h : AssemblyHom A' (U.prodAsm S) T) (u : U.carrier)
    (x : S.carrier) : (curryEquiv A' U S T h u).val x = h (u, x) := rfl

@[simp, grind =] lemma curryEquiv_symm_apply_apply (k : AssemblyHom A' U (S.expAsm T))
    (p : U.carrier × S.carrier) : (curryEquiv A' U S T).symm k p = (k p.1).val p.2 := rfl

/-- Naturality of `curryEquiv` in the context assembly `U`. -/
theorem curryEquiv_comp_prodMap_id {U' : Assembly.{u, v₁} A} (α : AssemblyHom A' U' U)
    (h : AssemblyHom A' (U.prodAsm S) T) :
    curryEquiv A' U' S T (h.comp (prodMap α (AssemblyHom.id A' S))) =
      (curryEquiv A' U S T h).comp α := by ext u; apply Subtype.ext; funext x; rfl
end CartesianClosure
end Assembly
end Realizability
end
