module

public import PaperLib.ModelTheory.TypeSpace.RyllNardzewski
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions

/-!
# Polymorphism Clones, Primitive Positive Definability, and the Bodirsky–Nešetřil Theorem

This module develops operation clones, local closure, primitive positive (`pp`) formulas and
definability over relational structures, and the Geiger–Bodirsky–Nešetřil Galois correspondence for
countable $\omega$-categorical relational structures:

1. **Structure polymorphisms and operation clones**: graded operation families `OpFamily`,
   `IsStructurePolymorphism`, `IsOpClone`, generated clones `cloneGenerated`, local closure
   `localClosure`, and local closedness of `structurePolymorphisms`.
2. **Special polymorphism classes**: unary constant endomorphisms `HasConstantEndomorphism`, binary
   injective polymorphisms `HasBinaryInjectivePolymorphism`, and essentially unary operations
   `IsEssentiallyUnary`.
3. **Primitive positive formulas and the Bodirsky–Nešetřil theorem**: concrete primitive positive
   syntax `PPAtom` and `PPFormula` (including `⊥`, variable equalities, relation atoms, conjunction,
   and existential quantification), embedding into `FirstOrder.Language.Formula`, closure properties
   of `IsPPDefinable`, and `bodirsky_nesetril_iff` characterizing `IsPPDefinable` via preservation
   by all finitary polymorphisms of arity $m \ge 1$ on countable $\omega$-categorical relational
   structures.

## Main definitions

* `PaperLib.UniversalAlgebra.OpFamily`: graded family of finitary operations on a carrier `D`.
* `PaperLib.UniversalAlgebra.IsStructurePolymorphism`: finitary operation preserving all functions
  and relations of an `L`-structure `M`.
* `PaperLib.UniversalAlgebra.structurePolymorphisms`: the polymorphism family $\mathrm{Pol}(M)$.
* `PaperLib.UniversalAlgebra.IsOpClone`, `PaperLib.UniversalAlgebra.cloneGenerated`,
  `PaperLib.UniversalAlgebra.localClosure`, `PaperLib.UniversalAlgebra.IsLocallyClosed`: operation
  clones, generated clones, and local closure $\overline{\langle F \rangle}$.
* `PaperLib.UniversalAlgebra.HasConstantEndomorphism`,
  `PaperLib.UniversalAlgebra.HasBinaryInjectivePolymorphism`,
  `PaperLib.UniversalAlgebra.IsEssentiallyUnary`: unary constant, binary injective, and essentially
  unary polymorphism predicates.
* `PaperLib.UniversalAlgebra.PPAtom`, `PaperLib.UniversalAlgebra.PPFormula`,
  `PaperLib.UniversalAlgebra.IsPPDefinable`: primitive positive formulas and definability.

## Main results

* `PaperLib.UniversalAlgebra.isLocallyClosed_structurePolymorphisms`: $\mathrm{Pol}(M)$ is a locally
  closed clone for every first-order structure $M$.
* `PaperLib.UniversalAlgebra.IsPPDefinable.isPolymorphism`: every primitively positively definable
  relation is preserved by every polymorphism of arity $m \ge 1$.
* `PaperLib.UniversalAlgebra.bodirsky_nesetril_iff`: over a countable $\omega$-categorical
  relational structure, a finitary relation is primitively positively definable if and only if it is
  preserved by all polymorphisms of arity $m \ge 1$.

## References

* M. Bodirsky and J. Nešetřil, "Constraint satisfaction with countable homogeneous templates",
  *Journal of Logic and Computation* 16(3):359–373, 2006.
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Chapters 4 and 6.
-/

public section

universe u v w

namespace PaperLib.UniversalAlgebra

open FirstOrder FirstOrder.Language PaperLib.ModelTheory

/-- An `m`-ary operation `f : (Fin m → D) → D` is a **polymorphism** of a relation
`R : Set (V → D)` if applying `f` coordinatewise to any `m` tuples in `R` yields a tuple in `R`. -/
@[expose] def IsPolymorphism {D : Type*} {V : Type*} {m : ℕ}
    (f : (Fin m → D) → D) (R : Set (V → D)) : Prop :=
  ∀ a : Fin m → V → D, (∀ j, a j ∈ R) → (fun i => f (fun j => a j i)) ∈ R

/-- Every coordinate projection is a polymorphism of every relation. -/
theorem isPolymorphism_projection {D : Type*} {V : Type*} {m : ℕ} (i : Fin m) (R : Set (V → D)) :
    IsPolymorphism (fun a : Fin m → D => a i) R :=
  fun _ ha => ha i

/-- Polymorphisms of a fixed relation are closed under composition. -/
theorem IsPolymorphism.comp {D : Type*} {V : Type*} {k m : ℕ}
    {f : (Fin k → D) → D} {g : Fin k → (Fin m → D) → D} {R : Set (V → D)}
    (hf : IsPolymorphism f R) (hg : ∀ i, IsPolymorphism (g i) R) :
    IsPolymorphism (fun a => f (fun i => g i a)) R :=
  fun a ha => hf (fun i v => g i (fun j => a j v)) fun i => hg i a ha

/-- Polymorphisms are preserved under variable substitution (precomposition of tuples). -/
theorem IsPolymorphism.substitute {D : Type*} {V W : Type*} {m : ℕ}
    {f : (Fin m → D) → D} {R : Set (V → D)} (hf : IsPolymorphism f R) (xs : V → W) :
    IsPolymorphism f {w : W → D | w ∘ xs ∈ R} :=
  fun a ha => hf (fun j => a j ∘ xs) ha

/-- Polymorphisms are preserved under arbitrary intersections of relations. -/
theorem IsPolymorphism.iInter {ι : Sort*} {D : Type*} {V : Type*} {m : ℕ}
    {f : (Fin m → D) → D} {R : ι → Set (V → D)}
    (h : ∀ i, IsPolymorphism f (R i)) : IsPolymorphism f (⋂ i, R i) := by
  intro a ha
  rw [Set.mem_iInter]
  intro i
  exact h i a fun j => Set.mem_iInter.mp (ha j) i

/-- Polymorphisms are preserved under existential projection along `g : V → W`. -/
theorem IsPolymorphism.project {D : Type*} {V W : Type*} {m : ℕ}
    {f : (Fin m → D) → D} {R : Set (W → D)} (hf : IsPolymorphism f R) (g : V → W) :
    IsPolymorphism f {v : V → D | ∃ b ∈ R, b ∘ g = v} := by
  intro a ha
  choose b hb hbg using ha
  refine ⟨fun w => f (fun j => b j w), hf b hb, ?_⟩
  ext v
  simp only [Function.comp_apply]
  exact congrArg f (funext fun j => congrFun (hbg j) v)

/-- A graded family of finitary operations on a carrier `D`. -/
abbrev OpFamily (D : Type w) : Type w := ∀ m : ℕ, Set ((Fin m → D) → D)

/-- An $m$-ary operation `f : (Fin m → M) → M` is a polymorphism of an `L`-structure `M` if it
commutes with every function symbol and preserves every relation symbol of `L`. -/
@[expose] def IsStructurePolymorphism (L : Language.{u, v}) {M : Type w} [L.Structure M] {m : ℕ}
    (f : (Fin m → M) → M) : Prop :=
  (∀ {k : ℕ} (F : L.Functions k) (a : Fin m → Fin k → M),
      f (fun j => Structure.funMap F (a j)) =
        Structure.funMap F (fun i => f (fun j => a j i))) ∧
    ∀ {k : ℕ} (R : L.Relations k),
      IsPolymorphism f {x : Fin k → M | Structure.RelMap R x}

theorem isStructurePolymorphism_iff_forall_rel {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} [L.Structure M] {m : ℕ} {f : (Fin m → M) → M} :
    IsStructurePolymorphism L f ↔
      ∀ {k : ℕ} (R : L.Relations k),
        IsPolymorphism f {x : Fin k → M | Structure.RelMap R x} :=
  ⟨fun h => h.2, fun h => ⟨fun F => isEmptyElim F, h⟩⟩

/-- Every `L`-automorphism induces a unary polymorphism of `M`. -/
theorem isStructurePolymorphism_of_equiv {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (g : M ≃[L] M) : IsStructurePolymorphism L (fun a : Fin 1 → M => g (a 0)) := by
  refine ⟨fun F a => ?_, fun R a ha => ?_⟩
  · exact g.map_fun F (a 0)
  · exact (g.map_rel R (a 0)).mpr (ha 0)

/-- The graded family $\mathrm{Pol}(M)$ of all finitary polymorphisms of an `L`-structure `M`. -/
@[expose] def structurePolymorphisms (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : OpFamily M :=
  fun _ => {f | IsStructurePolymorphism L f}

section Clones

variable {D : Type w}

/-- A graded family of operations `F` on `D` is an **operation clone** if it contains all coordinate
projections and is closed under composition. -/
structure IsOpClone (F : OpFamily D) : Prop where
  /-- Every projection belongs to the clone. -/
  proj_mem : ∀ {m : ℕ} (i : Fin m), (fun a : Fin m → D => a i) ∈ F m
  /-- The clone is closed under finitary composition. -/
  comp_mem : ∀ {k m : ℕ} {f : (Fin k → D) → D} {g : Fin k → (Fin m → D) → D},
    f ∈ F k → (∀ i, g i ∈ F m) → (fun a => f (fun i => g i a)) ∈ F m

/-- The smallest operation clone $\langle F \rangle$ containing `F`. -/
@[expose] def cloneGenerated (F : OpFamily D) : OpFamily D :=
  fun m => {f | ∀ C : OpFamily D, IsOpClone C → (∀ n, F n ⊆ C n) → f ∈ C m}

theorem subset_cloneGenerated (F : OpFamily D) (m : ℕ) : F m ⊆ cloneGenerated F m :=
  fun _ hf _ _ hsub => hsub m hf

theorem isOpClone_cloneGenerated (F : OpFamily D) : IsOpClone (cloneGenerated F) where
  proj_mem i _ hC _ := hC.proj_mem i
  comp_mem hf hg C hC hsub := hC.comp_mem (hf C hC hsub) fun i => hg i C hC hsub

theorem cloneGenerated_minimal {F C : OpFamily D} (hC : IsOpClone C)
    (hsub : ∀ n, F n ⊆ C n) (m : ℕ) : cloneGenerated F m ⊆ C m :=
  fun _ hf => hf C hC hsub

/-- The **local closure** $\overline{\langle F \rangle}$ of a graded operation family `F`: an
operation `g : (Fin m → D) → D` belongs to `localClosure F m` when on every finite subset
`S : Finset D` it agrees with some operation in `cloneGenerated F m`. -/
@[expose] def localClosure (F : OpFamily D) : OpFamily D :=
  fun m => {g | ∀ S : Finset D, ∃ f ∈ cloneGenerated F m,
    ∀ a : Fin m → D, (∀ i, a i ∈ S) → f a = g a}

/-- A graded operation family `F` is **locally closed** if it is a clone and coincides with its
local closure. -/
@[expose] def IsLocallyClosed (F : OpFamily D) : Prop :=
  IsOpClone F ∧ ∀ m, localClosure F m = F m

theorem subset_localClosure (F : OpFamily D) (m : ℕ) :
    cloneGenerated F m ⊆ localClosure F m :=
  fun f hf _ => ⟨f, hf, fun _ _ => rfl⟩

theorem isOpClone_localClosure (F : OpFamily D) : IsOpClone (localClosure F) where
  proj_mem i := subset_localClosure F _ ((isOpClone_cloneGenerated F).proj_mem i)
  comp_mem {k m f g} hf hg S := by
    classical
    choose g' hg'_mem hg'_eq using fun i => hg i S
    let tuples : Finset (Fin m → D) := Fintype.piFinset fun _ : Fin m => S
    let S' : Finset D := S ∪ Finset.univ.biUnion fun i : Fin k => tuples.image (g i)
    obtain ⟨f', hf'_mem, hf'_eq⟩ := hf S'
    refine ⟨fun a => f' (fun i => g' i a),
      (isOpClone_cloneGenerated F).comp_mem hf'_mem hg'_mem, fun a ha => ?_⟩
    have hgi_eq : (fun i => g' i a) = (fun i => g i a) := funext fun i => hg'_eq i a ha
    dsimp only
    rw [hgi_eq]
    apply hf'_eq
    intro i
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
    exact Fintype.mem_piFinset.mpr ha

theorem localClosure_idem (F : OpFamily D) (m : ℕ) :
    localClosure (localClosure F) m = localClosure F m := by
  ext g
  constructor
  · intro hg S
    obtain ⟨h, hh_mem, hh_eq⟩ := hg S
    have hh_loc : h ∈ localClosure F m :=
      cloneGenerated_minimal (isOpClone_localClosure F)
        (fun _ _ hf => hf) m hh_mem
    obtain ⟨f, hf_mem, hf_eq⟩ := hh_loc S
    exact ⟨f, hf_mem, fun a ha => (hf_eq a ha).trans (hh_eq a ha)⟩
  · intro hg
    exact subset_localClosure (localClosure F) m (subset_cloneGenerated (localClosure F) m hg)

theorem localClosure_mono {F G : OpFamily D} (h : ∀ n, F n ⊆ G n) (m : ℕ) :
    localClosure F m ⊆ localClosure G m := by
  intro g hg S
  obtain ⟨f, hf, hfeq⟩ := hg S
  refine ⟨f, cloneGenerated_minimal (isOpClone_cloneGenerated G)
    (fun n => (h n).trans (subset_cloneGenerated G n)) m hf, hfeq⟩

/-- If every operation in `F` preserves a relation `R`, then every operation in `localClosure F`
also preserves `R`. -/
theorem isPolymorphism_of_mem_localClosure {F : OpFamily D} {k : ℕ} {R : Set (Fin k → D)}
    (hpres : ∀ {n : ℕ}, ∀ f ∈ F n, IsPolymorphism f R)
    {m : ℕ} {g : (Fin m → D) → D} (hg : g ∈ localClosure F m) :
    IsPolymorphism g R := by
  classical
  have hclone : IsOpClone (fun n => {f : (Fin n → D) → D | IsPolymorphism f R}) :=
    ⟨fun i => isPolymorphism_projection i R, fun hf hgi => IsPolymorphism.comp hf hgi⟩
  intro a ha
  let S : Finset D := Finset.univ.biUnion fun j : Fin m => Finset.univ.image (a j)
  obtain ⟨f, hf_mem, hf_eq⟩ := hg S
  have hf_poly : IsPolymorphism f R :=
    cloneGenerated_minimal hclone (fun _ _ h => hpres _ h) m hf_mem
  have hcoord : (fun i => g (fun j => a j i)) = (fun i => f (fun j => a j i)) := by
    ext i
    symm
    apply hf_eq
    intro j
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  rw [hcoord]
  exact hf_poly a ha

/-- For every `L`-structure `M`, $\mathrm{Pol}(M)$ is a locally closed operation clone. -/
theorem isLocallyClosed_structurePolymorphisms (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : IsLocallyClosed (structurePolymorphisms L M) := by
  classical
  have hclone : IsOpClone (structurePolymorphisms L M) := by
    refine ⟨fun i => ⟨fun _ _ => rfl, fun R => isPolymorphism_projection i _⟩, ?_⟩
    intro k m f g hf hg
    refine ⟨fun F a => ?_, fun R => IsPolymorphism.comp (hf.2 R) fun i => (hg i).2 R⟩
    have hgi : ∀ i, g i (fun j => Structure.funMap F (a j)) =
        Structure.funMap F (fun c => g i (fun j => a j c)) := fun i => (hg i).1 F a
    simp only [hgi]
    exact hf.1 F (fun i c => g i (fun j => a j c))
  refine ⟨hclone, fun m => Set.Subset.antisymm ?_
    (fun f hf => subset_localClosure _ m (subset_cloneGenerated _ m hf))⟩
  intro g hg
  refine ⟨fun {k} F a => ?_, fun {k} R => ?_⟩
  · let S1 : Finset M := Finset.univ.biUnion fun j : Fin m => Finset.univ.image (a j)
    let S2 : Finset M := Finset.univ.image fun j : Fin m => Structure.funMap F (a j)
    obtain ⟨f, hf_mem, hf_eq⟩ := hg (S1 ∪ S2)
    have hf_pol : IsStructurePolymorphism L f :=
      cloneGenerated_minimal hclone (fun _ _ h => h) m hf_mem
    have hlhs : g (fun j => Structure.funMap F (a j)) =
        f (fun j => Structure.funMap F (a j)) := by
      symm
      apply hf_eq
      intro j
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hrhs : (fun i => g (fun j => a j i)) = (fun i => f (fun j => a j i)) := by
      ext i
      symm
      apply hf_eq
      intro j
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [hlhs, hrhs, hf_pol.1 F a]
  · exact isPolymorphism_of_mem_localClosure
      (fun {n} f (hf : IsStructurePolymorphism L f) => hf.2 R) hg

end Clones

section SpecialPolymorphisms

/-- A structure `M` has a **constant endomorphism** if some constant unary map `x ↦ c` is a
polymorphism of `M`. -/
@[expose] def HasConstantEndomorphism (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : Prop :=
  ∃ c : M, IsStructurePolymorphism L (fun _ : Fin 1 → M => c)

/-- If `M` has a constant endomorphism, then it has an $m$-ary constant polymorphism for every
`m ≥ 1`. -/
theorem HasConstantEndomorphism.exists_constant_polymorphism {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (h : HasConstantEndomorphism L M) (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : M, IsStructurePolymorphism L (fun _ : Fin m → M => c) := by
  obtain ⟨c, hc⟩ := h
  have hmem : (fun _ : Fin m → M => c) ∈ structurePolymorphisms L M m :=
    (isLocallyClosed_structurePolymorphisms L M).1.comp_mem
      (f := fun _ : Fin 1 → M => c) hc
      (fun _ : Fin 1 => (isLocallyClosed_structurePolymorphisms L M).1.proj_mem ⟨0, hm⟩)
  exact ⟨c, hmem⟩

/-- A structure `M` has a **binary injective polymorphism** if some injective map
`f : (Fin 2 → M) → M` is a polymorphism of `M`. -/
@[expose] def HasBinaryInjectivePolymorphism (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : Prop :=
  ∃ f : (Fin 2 → M) → M, Function.Injective f ∧ IsStructurePolymorphism L f

/-- An operation `f : (Fin m → D) → D` is **essentially unary** if it is constant or depends on at
most a single coordinate `i : Fin m`. -/
@[expose] def IsEssentiallyUnary {D : Type w} {m : ℕ} (f : (Fin m → D) → D) : Prop :=
  (∃ c : D, ∀ a, f a = c) ∨ ∃ (i : Fin m) (u : D → D), ∀ a, f a = u (a i)

theorem isEssentiallyUnary_iff_exists_coord {D : Type w} {m : ℕ} (hm : 1 ≤ m)
    {f : (Fin m → D) → D} :
    IsEssentiallyUnary f ↔ ∃ (i : Fin m) (u : D → D), ∀ a, f a = u (a i) := by
  constructor
  · rintro (⟨c, hc⟩ | h)
    · exact ⟨⟨0, hm⟩, fun _ => c, hc⟩
    · exact h
  · exact Or.inr

end SpecialPolymorphisms

section PrimitivePositive

/-- An atomic formula in a relational signature `L` over variables `V`: logical false `⊥`,
variable equality `u = w`, or a relation application `R(x_1, ..., x_k)`. -/
inductive PPAtom (L : Language.{u, v}) (V : Type*) where
  | falsum : PPAtom L V
  | varEq : V → V → PPAtom L V
  | rel {k : ℕ} : L.Relations k → (Fin k → V) → PPAtom L V

/-- Satisfaction of a `PPAtom` in an `L`-structure `M` under variable assignment `v : V → M`. -/
@[expose] def PPAtom.Realize {L : Language.{u, v}} (M : Type w) [L.Structure M] {V : Type*} :
    PPAtom L V → (V → M) → Prop
  | .falsum, _ => False
  | .varEq x y, v => v x = v y
  | .rel R xs, v => Structure.RelMap R (v ∘ xs)

@[simp] theorem PPAtom.realize_falsum {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {V : Type*} (v : V → M) : (PPAtom.falsum : PPAtom L V).Realize M v ↔ False := Iff.rfl

@[simp] theorem PPAtom.realize_varEq {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {V : Type*} (x y : V) (v : V → M) :
    (PPAtom.varEq x y : PPAtom L V).Realize M v ↔ v x = v y := Iff.rfl

@[simp] theorem PPAtom.realize_rel {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {V : Type*} {k : ℕ} (R : L.Relations k) (xs : Fin k → V) (v : V → M) :
    (PPAtom.rel R xs).Realize M v ↔ Structure.RelMap R (v ∘ xs) := Iff.rfl

/-- Translation of a `PPAtom` into a `FirstOrder.Language.Formula`. -/
@[expose] def PPAtom.toFormula {L : Language.{u, v}} {V : Type*} : PPAtom L V → L.Formula V
  | .falsum => ⊥
  | .varEq x y => (Term.var x).equal (Term.var y)
  | .rel R xs => R.formula fun i => Term.var (xs i)

theorem PPAtom.realize_toFormula {L : Language.{u, v}} {M : Type w} [L.Structure M] {V : Type*}
    (a : PPAtom L V) (v : V → M) : a.toFormula.Realize v ↔ a.Realize M v := by
  cases a <;> simp [PPAtom.toFormula, PPAtom.Realize, Function.comp_def]

/-- Variable renaming in a `PPAtom`. -/
@[expose] def PPAtom.relabel {L : Language.{u, v}} {V W : Type*} (g : V → W) :
    PPAtom L V → PPAtom L W
  | .falsum => .falsum
  | .varEq x y => .varEq (g x) (g y)
  | .rel R xs => .rel R (g ∘ xs)

theorem PPAtom.realize_relabel {L : Language.{u, v}} {M : Type w} [L.Structure M] {V W : Type*}
    (g : V → W) (a : PPAtom L V) (v : W → M) :
    (a.relabel g).Realize M v ↔ a.Realize M (v ∘ g) := by
  cases a <;> rfl

/-- A **primitive positive formula** over `L` with free variables `V`: an existential prefix of
`numQuant` bound variables followed by a finite conjunction of `PPAtom`s. -/
@[ext]
structure PPFormula (L : Language.{u, v}) (V : Type*) where
  /-- Number of existentially quantified variables. -/
  numQuant : ℕ
  /-- Atomic conjuncts over free and existentially quantified variables. -/
  atoms : List (PPAtom L (V ⊕ Fin numQuant))

/-- Satisfaction of a `PPFormula` in `M` under assignment `v : V → M`. -/
@[expose] def PPFormula.Realize {L : Language.{u, v}} (M : Type w) [L.Structure M] {V : Type*}
    (φ : PPFormula L V) (v : V → M) : Prop :=
  ∃ u : Fin φ.numQuant → M, ∀ a ∈ φ.atoms, a.Realize M (Sum.elim v u)

theorem PPFormula.realize_iff {L : Language.{u, v}} (M : Type w) [L.Structure M] {V : Type*}
    (φ : PPFormula L V) (v : V → M) :
    φ.Realize M v ↔ ∃ u : Fin φ.numQuant → M, ∀ a ∈ φ.atoms, a.Realize M (Sum.elim v u) :=
  Iff.rfl

/-- Translation of a `PPFormula` into a `FirstOrder.Language.Formula`. -/
noncomputable def PPFormula.toFormula {L : Language.{u, v}} {V : Type*}
    (φ : PPFormula L V) : L.Formula V :=
  ((φ.atoms.map PPAtom.toFormula).foldr (· ⊓ ·) ⊤).iExs (Fin φ.numQuant)

theorem PPFormula.realize_toFormula {L : Language.{u, v}} {M : Type w} [L.Structure M] {V : Type*}
    (φ : PPFormula L V) (v : V → M) : φ.toFormula.Realize v ↔ φ.Realize M v := by
  rw [PPFormula.toFormula, Formula.realize_iExs, PPFormula.Realize]
  refine exists_congr fun u => ?_
  induction φ.atoms with
  | nil => simp
  | cons a as ih => simp [PPAtom.realize_toFormula, ih]

/-- A relation `R : Set (V → M)` is **primitively positively definable** in `M` if it is the
solution set of some `PPFormula L V`. -/
@[expose] def IsPPDefinable (L : Language.{u, v}) (M : Type w) [L.Structure M] {V : Type*}
    (R : Set (V → M)) : Prop :=
  ∃ φ : PPFormula L V, R = {v | φ.Realize M v}

theorem IsPPDefinable.definable {L : Language.{u, v}} {M : Type w} [L.Structure M] {V : Type*}
    {R : Set (V → M)} (hR : IsPPDefinable L M R) : (∅ : Set M).Definable L R := by
  obtain ⟨φ, rfl⟩ := hR
  rw [Set.empty_definable_iff]
  refine ⟨φ.toFormula, ?_⟩
  ext v
  exact (φ.realize_toFormula v).symm

theorem IsPPDefinable.empty {L : Language.{u, v}} {M : Type w} [L.Structure M] {V : Type*} :
    IsPPDefinable L M (∅ : Set (V → M)) :=
  ⟨⟨0, [.falsum]⟩, by ext v; simp [PPFormula.Realize, PPAtom.Realize]⟩

theorem IsPPDefinable.univ {L : Language.{u, v}} {M : Type w} [L.Structure M] {V : Type*} :
    IsPPDefinable L M (Set.univ : Set (V → M)) :=
  ⟨⟨0, []⟩, by ext v; simp [PPFormula.Realize]⟩

theorem IsPPDefinable.varEq {L : Language.{u, v}} {M : Type w} [L.Structure M] {V : Type*}
    (x y : V) : IsPPDefinable L M {v : V → M | v x = v y} :=
  ⟨⟨0, [.varEq (.inl x) (.inl y)]⟩, by ext v; simp [PPFormula.Realize, PPAtom.Realize]⟩

theorem IsPPDefinable.rel {L : Language.{u, v}} {M : Type w} [L.Structure M] {V : Type*}
    {k : ℕ} (R : L.Relations k) (xs : Fin k → V) :
    IsPPDefinable L M {v : V → M | Structure.RelMap R (v ∘ xs)} :=
  ⟨⟨0, [.rel R (Sum.inl ∘ xs)]⟩, by
    ext v
    simp [PPFormula.Realize, PPAtom.Realize, Function.comp_def]⟩

theorem IsPPDefinable.inter {L : Language.{u, v}} {M : Type w} [L.Structure M] {V : Type*}
    {R₁ R₂ : Set (V → M)} (h₁ : IsPPDefinable L M R₁) (h₂ : IsPPDefinable L M R₂) :
    IsPPDefinable L M (R₁ ∩ R₂) := by
  obtain ⟨φ₁, rfl⟩ := h₁
  obtain ⟨φ₂, rfl⟩ := h₂
  let shift₁ : V ⊕ Fin φ₁.numQuant → V ⊕ Fin (φ₁.numQuant + φ₂.numQuant) :=
    Sum.map id (Fin.castAdd φ₂.numQuant)
  let shift₂ : V ⊕ Fin φ₂.numQuant → V ⊕ Fin (φ₁.numQuant + φ₂.numQuant) :=
    Sum.map id (Fin.natAdd φ₁.numQuant)
  refine ⟨⟨φ₁.numQuant + φ₂.numQuant,
    φ₁.atoms.map (PPAtom.relabel shift₁) ++ φ₂.atoms.map (PPAtom.relabel shift₂)⟩, ?_⟩
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, PPFormula.Realize, List.mem_append,
    List.mem_map]
  constructor
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    refine ⟨Fin.append u₁ u₂, ?_⟩
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · rw [PPAtom.realize_relabel]
      convert hu₁ a ha using 1
      ext (x | i) <;> simp [shift₁]
    · rw [PPAtom.realize_relabel]
      convert hu₂ a ha using 1
      ext (x | i) <;> simp [shift₂]
  · rintro ⟨u, hu⟩
    refine ⟨⟨u ∘ Fin.castAdd φ₂.numQuant, fun a ha => ?_⟩,
      ⟨u ∘ Fin.natAdd φ₁.numQuant, fun a ha => ?_⟩⟩
    · have h := hu _ (Or.inl ⟨a, ha, rfl⟩)
      rw [PPAtom.realize_relabel] at h
      convert h using 1
      ext (x | i) <;> rfl
    · have h := hu _ (Or.inr ⟨a, ha, rfl⟩)
      rw [PPAtom.realize_relabel] at h
      convert h using 1
      ext (x | i) <;> rfl

theorem IsPPDefinable.preimage_comp {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {V W : Type*} (g : V → W) {R : Set (V → M)} (hR : IsPPDefinable L M R) :
    IsPPDefinable L M {w : W → M | w ∘ g ∈ R} := by
  obtain ⟨φ, rfl⟩ := hR
  refine ⟨⟨φ.numQuant, φ.atoms.map (PPAtom.relabel (Sum.map g id))⟩, ?_⟩
  ext w
  simp only [Set.mem_ofPred_eq, PPFormula.Realize, List.mem_map]
  refine exists_congr fun u => ⟨fun h u' ⟨a, ha, heq⟩ => ?_, fun h a ha => ?_⟩
  · subst heq
    rw [PPAtom.realize_relabel]
    convert h a ha using 1
    ext (x | i) <;> rfl
  · have h' := h _ ⟨a, ha, rfl⟩
    rw [PPAtom.realize_relabel] at h'
    convert h' using 1
    ext (x | i) <;> rfl

theorem IsPPDefinable.exists_fin {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {V : Type*} {r : ℕ} {R : Set ((V ⊕ Fin r) → M)} (hR : IsPPDefinable L M R) :
    IsPPDefinable L M {v : V → M | ∃ z : Fin r → M, Sum.elim v z ∈ R} := by
  obtain ⟨φ, rfl⟩ := hR
  let pack : (V ⊕ Fin r) ⊕ Fin φ.numQuant → V ⊕ Fin (r + φ.numQuant) :=
    fun x => match x with
    | .inl (.inl v) => .inl v
    | .inl (.inr i) => .inr (Fin.castAdd φ.numQuant i)
    | .inr j => .inr (Fin.natAdd r j)
  refine ⟨⟨r + φ.numQuant, φ.atoms.map (PPAtom.relabel pack)⟩, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, PPFormula.Realize, List.mem_map]
  constructor
  · rintro ⟨z, u, hu⟩
    refine ⟨Fin.append z u, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [PPAtom.realize_relabel]
    convert hu a ha using 1
    ext x
    rcases x with (x | i) | j <;> simp [pack]
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ Fin.castAdd φ.numQuant, w ∘ Fin.natAdd r, fun a ha => ?_⟩
    have h := hw _ ⟨a, ha, rfl⟩
    rw [PPAtom.realize_relabel] at h
    convert h using 1
    ext x
    rcases x with (x | i) | j <;> rfl

/-- Every primitively positively definable relation is preserved by every polymorphism of `M` of
arity `m ≥ 1`. -/
theorem IsPPDefinable.isPolymorphism {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {V : Type*} {R : Set (V → M)} (hR : IsPPDefinable L M R)
    {m : ℕ} (hm : 1 ≤ m) {f : (Fin m → M) → M} (hf : IsStructurePolymorphism L f) :
    IsPolymorphism f R := by
  obtain ⟨φ, rfl⟩ := hR
  have hatom : ∀ a : PPAtom L (V ⊕ Fin φ.numQuant),
      IsPolymorphism f {w : (V ⊕ Fin φ.numQuant) → M | a.Realize M w} := by
    intro a
    cases a with
    | falsum =>
      intro rows hrows
      exact False.elim (hrows ⟨0, hm⟩)
    | varEq x y =>
      intro rows hrows
      change f (fun j => rows j x) = f (fun j => rows j y)
      exact congrArg f (funext fun j => hrows j)
    | rel S xs =>
      exact (hf.2 S).substitute xs
  have hall : IsPolymorphism f
      {w : (V ⊕ Fin φ.numQuant) → M | ∀ a ∈ φ.atoms, a.Realize M w} := by
    have heq : {w : (V ⊕ Fin φ.numQuant) → M | ∀ a ∈ φ.atoms, a.Realize M w} =
        ⋂ idx : Fin φ.atoms.length, {w | (φ.atoms.get idx).Realize M w} := by
      ext w
      simp [List.mem_iff_get]
    rw [heq]
    exact IsPolymorphism.iInter fun idx => hatom (φ.atoms.get idx)
  have hproj := hall.project (Sum.inl : V → V ⊕ Fin φ.numQuant)
  convert hproj using 1
  ext v
  simp only [Set.mem_ofPred_eq, PPFormula.Realize]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨Sum.elim v u, hu, Sum.elim_comp_inl v u⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b ∘ Sum.inr, ?_⟩
    simpa [Sum.elim_comp_inl_inr] using hb

/-- **The Bodirsky–Nešetřil Theorem.** Over a countable $\omega$-categorical relational structure
`M` with countable signature `L`, a finitary relation `R : Set (Fin k → M)` is primitively
positively definable in `M` if and only if `R` is preserved by every finitary polymorphism of `M`
of arity $m \ge 1$. -/
theorem bodirsky_nesetril_iff {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ l, L.Relations l)] {M : Type w} [L.Structure M]
    (hcat : IsOmegaCategorical L M) {k : ℕ} (R : Set (Fin k → M)) :
    IsPPDefinable L M R ↔
      ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ f : (Fin m → M) → M,
        IsStructurePolymorphism L f → IsPolymorphism f R := by
  classical
  refine ⟨fun hR m hm f hf => hR.isPolymorphism hm hf, fun hpres => ?_⟩
  by_cases hRne : R.Nonempty
  · have : Countable M := hcat.1
    have : Infinite M := hcat.2.1
    have horb : HasFinitelyManyOrbits L M := hcat.hasFinitelyManyOrbits
    have hinv : IsAutInvariant L R := by
      intro g a ha
      have hpoly := isStructurePolymorphism_of_equiv g
      simpa [Function.comp_def] using
        hpres (le_refl 1) (fun u : Fin 1 → M => g (u 0)) hpoly (fun _ => a) (fun _ => ha)
    have : Finite (Quotient (autOrbitSetoid L M (Fin k))) := horb k
    let _ : Fintype (Quotient (autOrbitSetoid L M (Fin k))) := Fintype.ofFinite _
    let orbFin : Finset (Quotient (autOrbitSetoid L M (Fin k))) :=
      Finset.univ.filter fun q => ∃ a ∈ R, Quotient.mk _ a = q
    have horb_ne : orbFin.Nonempty := by
      obtain ⟨a₀, ha₀⟩ := hRne
      exact ⟨Quotient.mk _ a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀, ha₀, rfl⟩⟩
    let m : ℕ := orbFin.card
    have hm : 1 ≤ m := Finset.Nonempty.card_pos horb_ne
    let eOrb : Fin m ≃ orbFin := orbFin.equivFin.symm
    have hex_rep : ∀ j : Fin m,
        ∃ a ∈ R, Quotient.mk (autOrbitSetoid L M (Fin k)) a = (eOrb j).val :=
      fun j => (Finset.mem_filter.mp (eOrb j).property).2
    choose t htR ht_quot using hex_rep
    have : Nonempty (Fin m → M) := ⟨fun _ => Classical.choice ‹Infinite M›.nonempty⟩
    obtain ⟨v, hv_surj⟩ := exists_surjective_nat (Fin m → M)
    let _ : Encodable (Σ r, L.Relations r) := Encodable.ofCountable _
    let w : (Fin k ⊕ ℕ) → (Fin m → M) := Sum.elim (fun i j => t j i) v
    let wN (N : ℕ) : (Fin k ⊕ Fin N) → (Fin m → M) := w ∘ Sum.map id Fin.val
    let eqAtoms (N : ℕ) : List (PPAtom L (Fin k ⊕ Fin N)) :=
      ((Finset.univ : Finset ((Fin k ⊕ Fin N) × (Fin k ⊕ Fin N))).filter
        fun p => wN N p.1 = wN N p.2).toList.map fun p => PPAtom.varEq p.1 p.2
    let relAtomsOne (N : ℕ) (s : ℕ) : List (PPAtom L (Fin k ⊕ Fin N)) :=
      match Encodable.decode (α := Σ r, L.Relations r) s with
      | none => []
      | some ⟨r, S⟩ =>
        ((Finset.univ : Finset (Fin r → (Fin k ⊕ Fin N))).filter fun xs =>
          ∀ j : Fin m, Structure.RelMap S (fun c => wN N (xs c) j)).toList.map (PPAtom.rel S)
    let φN (N : ℕ) : PPFormula L (Fin k) :=
      ⟨N, eqAtoms N ++ (List.range N).flatMap (relAtomsOne N)⟩
    have ht_sat : ∀ (N : ℕ) (j : Fin m), (φN N).Realize M (t j) := by
      intro N j
      refine ⟨fun r => v r.val j, fun a ha => ?_⟩
      rw [List.mem_append] at ha
      rcases ha with heq | hrel
      · simp only [eqAtoms, List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and] at heq
        rcases heq with ⟨⟨x, y⟩, hxy, rfl⟩
        have h1 := congrFun hxy j
        rcases x with i | r <;> rcases y with i' | r' <;> exact h1
      · rw [List.mem_flatMap] at hrel
        rcases hrel with ⟨s, _, hs⟩
        dsimp only [relAtomsOne] at hs
        cases hd : Encodable.decode (α := Σ r, L.Relations r) s with
        | none => simp [hd] at hs
        | some sr =>
          rcases sr with ⟨r, S⟩
          simp only [hd, List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and] at hs
          rcases hs with ⟨xs, hxs, rfl⟩
          change Structure.RelMap S _
          convert hxs j using 1
          ext c
          dsimp [wN, w, Function.comp_def]
          rcases xs c with i | idx <;> rfl
    have hR_sat : ∀ (N : ℕ), R ⊆ {b | (φN N).Realize M b} := by
      intro N b hb
      have hq_mem : Quotient.mk (autOrbitSetoid L M (Fin k)) b ∈ orbFin :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, rfl⟩
      let j : Fin m := eOrb.symm ⟨Quotient.mk _ b, hq_mem⟩
      have hquot_eq : Quotient.mk (autOrbitSetoid L M (Fin k)) (t j) = Quotient.mk _ b := by
        rw [ht_quot j]
        simp [j]
      obtain ⟨g, hg⟩ := Quotient.exact hquot_eq
      rw [← hg]
      exact isAutInvariant_of_definable
        (IsPPDefinable.definable ⟨φN N, rfl⟩) g (ht_sat N j)
    by_cases hexN : ∃ N : ℕ, {b : Fin k → M | (φN N).Realize M b} ⊆ R
    · obtain ⟨N, hsubN⟩ := hexN
      exact ⟨φN N, Set.Subset.antisymm (hR_sat N) hsubN⟩
    · exfalso
      have hexN' : ∀ M_idx : ℕ, ∃ b, (φN M_idx).Realize M b ∧ b ∉ R :=
        fun M_idx => Set.not_subset.mp fun hsub => hexN ⟨M_idx, hsub⟩
      let Q (N : ℕ) := Quotient (autOrbitSetoid L M (Fin k ⊕ Fin N))
      have hQ_fin : ∀ N : ℕ, Finite (Q N) := by
        intro N
        have := horb (k + N)
        let eqv : (Fin k ⊕ Fin N) ≃ Fin (k + N) := finSumFinEquiv
        let mapQ : Quotient (autOrbitSetoid L M (Fin (k + N))) → Q N :=
          Quotient.lift (fun u => Quotient.mk _ (u ∘ eqv)) fun u₁ u₂ h => by
            rcases h with ⟨g, rfl⟩
            exact Quotient.sound ⟨g, rfl⟩
        have hsurj : Function.Surjective mapQ := fun q =>
          Quotient.inductionOn q fun u => ⟨Quotient.mk _ (u ∘ eqv.symm),
            congrArg (Quotient.mk _) (funext fun x => by simp)⟩
        exact Finite.of_surjective mapQ hsurj
      let _ (N : ℕ) : TopologicalSpace (Q N) := ⊥
      have (N : ℕ) : DiscreteTopology (Q N) := ⟨rfl⟩
      have (N : ℕ) : T2Space (Q N) := inferInstance
      have (N : ℕ) : Finite (Q N) := hQ_fin N
      have (N : ℕ) : CompactSpace (Q N) := Finite.compactSpace
      let truncMap {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) : Q N₂ → Q N₁ :=
        Quotient.lift (fun u => Quotient.mk _ (u ∘ Sum.map id (Fin.castLE hle)))
          fun u₁ u₂ h => by
            rcases h with ⟨g, rfl⟩
            exact Quotient.sound ⟨g, rfl⟩
      let valid (N : ℕ) (u : (Fin k ⊕ Fin N) → M) : Prop :=
        u ∘ Sum.inl ∉ R ∧ ∀ a ∈ (φN N).atoms, a.Realize M u
      have hvalid_inv : ∀ N : ℕ, ∀ u₁ u₂ : (Fin k ⊕ Fin N) → M,
          (∃ g : M ≃[L] M, g ∘ u₁ = u₂) → (valid N u₁ ↔ valid N u₂) := by
        intro N u₁ u₂ h
        rcases h with ⟨g, rfl⟩
        have hinl : (g ∘ u₁) ∘ Sum.inl ∉ R ↔ u₁ ∘ Sum.inl ∉ R := by
          constructor
          · intro hn hmem
            exact hn (hinv g hmem)
          · intro hn hmem
            have := hinv g.symm hmem
            have hcomp : g.symm ∘ ((g ∘ u₁) ∘ Sum.inl) = u₁ ∘ Sum.inl :=
              funext fun i => g.symm_apply_apply _
            rw [hcomp] at this
            exact hn this
        refine and_congr hinl.symm (forall₂_congr fun a _ => ?_)
        rw [← PPAtom.realize_toFormula, ← PPAtom.realize_toFormula]
        exact (StrongHomClass.realize_formula g a.toFormula).symm
      let validQ (N : ℕ) : Q N → Prop :=
        Quotient.lift (valid N) fun u₁ u₂ h => propext (hvalid_inv N u₁ u₂ h)
      have hvalid_mono : ∀ {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) (u : (Fin k ⊕ Fin N₂) → M),
          valid N₂ u → valid N₁ (u ∘ Sum.map id (Fin.castLE hle)) := by
        intro N₁ N₂ hle u ⟨hnR, hatoms⟩
        refine ⟨hnR, fun a ha => ?_⟩
        let liftVar : (Fin k ⊕ Fin N₁) → (Fin k ⊕ Fin N₂) := Sum.map id (Fin.castLE hle)
        have hmem2 : a.relabel liftVar ∈ (φN N₂).atoms := by
          rw [List.mem_append] at ha ⊢
          rcases ha with heq | hrel
          · left
            simp only [eqAtoms, List.mem_map, Finset.mem_toList, Finset.mem_filter,
              Finset.mem_univ, true_and] at heq ⊢
            rcases heq with ⟨⟨x, y⟩, hxy, rfl⟩
            refine ⟨(liftVar x, liftVar y), ?_, rfl⟩
            rcases x with i | r <;> rcases y with i' | r' <;> exact hxy
          · right
            rw [List.mem_flatMap] at hrel ⊢
            rcases hrel with ⟨s, hs, hsa⟩
            rw [List.mem_range] at hs
            refine ⟨s, List.mem_range.mpr (lt_of_lt_of_le hs hle), ?_⟩
            dsimp only [relAtomsOne] at hsa ⊢
            cases hd : Encodable.decode (α := Σ r, L.Relations r) s with
            | none => simp [hd] at hsa
            | some sr =>
              rcases sr with ⟨r, S⟩
              simp only [hd, List.mem_map, Finset.mem_toList, Finset.mem_filter,
                Finset.mem_univ, true_and] at hsa ⊢
              rcases hsa with ⟨xs, hxs, rfl⟩
              refine ⟨liftVar ∘ xs, ?_, rfl⟩
              intro j
              convert hxs j using 1
              ext c
              dsimp [wN, liftVar, Function.comp_def]
              rcases xs c with i | idx <;> rfl
        exact (PPAtom.realize_relabel liftVar a u).mp (hatoms _ hmem2)
      let C (M_idx : ℕ) : Set (∀ N : ℕ, Q N) :=
        {seq | (∀ N ≤ M_idx, validQ N (seq N)) ∧
          ∀ N < M_idx, truncMap (Nat.le_succ N) (seq (N + 1)) = seq N}
      have hC_dec : ∀ i, C (i + 1) ⊆ C i := by
        intro i seq ⟨hv, ht⟩
        exact ⟨fun N hN => hv N (Nat.le_succ_of_le hN),
          fun N hN => ht N (Nat.lt_succ_of_lt hN)⟩
      have hC_ne : ∀ M_idx : ℕ, (C M_idx).Nonempty := by
        intro M_idx
        obtain ⟨b, hb_sat, hb_nR⟩ := hexN' M_idx
        obtain ⟨z, hz⟩ := hb_sat
        let uM : (Fin k ⊕ Fin M_idx) → M := Sum.elim b z
        have huM : valid M_idx uM := ⟨hb_nR, hz⟩
        let m₀ : M := Classical.choice ‹Infinite M›.nonempty
        let seq : ∀ N : ℕ, Q N := fun N =>
          if h : N ≤ M_idx then
            Quotient.mk _ (uM ∘ Sum.map id (Fin.castLE h))
          else
            Quotient.mk _ fun _ => m₀
        refine ⟨seq, fun N hN => ?_, fun N hN => ?_⟩
        · dsimp [seq]
          simp only [hN, ↓reduceDIte]
          exact hvalid_mono hN uM huM
        · have hN1 : N + 1 ≤ M_idx := hN
          have hN0 : N ≤ M_idx := Nat.le_of_lt hN
          dsimp [seq]
          simp only [hN1, hN0, ↓reduceDIte]
          apply Quotient.sound
          refine ⟨Language.Equiv.refl L M, ?_⟩
          ext (i | idx) <;> rfl
      have hC_closed : ∀ M_idx : ℕ, IsClosed (C M_idx) := by
        intro M_idx
        dsimp only [C]
        rw [Set.ofPred_and]
        apply IsClosed.inter
        · rw [show {seq : ∀ N, Q N | ∀ N ≤ M_idx, validQ N (seq N)} =
            ⋂ N : Fin (M_idx + 1), (fun seq : ∀ K, Q K => seq N.val) ⁻¹' {q | validQ N.val q} by
            ext seq
            simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
            exact ⟨fun h i => h i.val (Nat.lt_succ_iff.mp i.isLt),
              fun h N hN => h ⟨N, Nat.lt_succ_of_le hN⟩⟩ ]
          exact isClosed_iInter fun N => (isClosed_discrete _).preimage (continuous_apply N.val)
        · rw [show {seq : ∀ N, Q N | ∀ N < M_idx,
              truncMap (Nat.le_succ N) (seq (N + 1)) = seq N} =
            ⋂ N : Fin M_idx,
              {seq | truncMap (Nat.le_succ N.val) (seq (N.val + 1)) = seq N.val} by
            ext seq
            simp only [Set.mem_ofPred_eq, Set.mem_iInter]
            exact ⟨fun h i => h i.val i.isLt, fun h N hN => h ⟨N, hN⟩⟩ ]
          exact isClosed_iInter fun N => isClosed_eq
            (continuous_of_discreteTopology.comp (continuous_apply (N.val + 1)))
            (continuous_apply N.val)
      have hC0_compact : IsCompact (C 0) := (hC_closed 0).isCompact
      obtain ⟨seq, hseq⟩ :=
        IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          C hC_dec hC_ne hC0_compact hC_closed
      have hseq_valid : ∀ N, validQ N (seq N) := fun N =>
        (Set.mem_iInter.mp hseq N).1 N le_rfl
      have hseq_coh : ∀ N, truncMap (Nat.le_succ N) (seq (N + 1)) = seq N := fun N =>
        (Set.mem_iInter.mp hseq (N + 1)).2 N (Nat.lt_succ_self N)
      have hex_repQ : ∀ N, ∃ u : (Fin k ⊕ Fin N) → M, Quotient.mk _ u = seq N :=
        fun N => Quotient.exists_rep (seq N)
      choose uRaw huRaw using hex_repQ
      let stepLift : ∀ N : ℕ, (u : {u : (Fin k ⊕ Fin N) → M // Quotient.mk _ u = seq N}) →
          {u' : (Fin k ⊕ Fin (N + 1)) → M // Quotient.mk _ u' = seq (N + 1) ∧
            u' ∘ Sum.map id (Fin.castLE (Nat.le_succ N)) = u.val} := fun N u => by
        have htrunc : Quotient.mk (autOrbitSetoid L M (Fin k ⊕ Fin N))
            (uRaw (N + 1) ∘ Sum.map id (Fin.castLE (Nat.le_succ N))) = Quotient.mk _ u.val := by
          have h1 : truncMap (Nat.le_succ N) (Quotient.mk _ (uRaw (N + 1))) = seq N := by
            rw [huRaw (N + 1), hseq_coh N]
          exact h1.trans u.property.symm
        let g := (Quotient.exact htrunc).choose
        have hg : g ∘ (uRaw (N + 1) ∘ Sum.map id (Fin.castLE (Nat.le_succ N))) = u.val :=
          (Quotient.exact htrunc).choose_spec
        refine ⟨g ∘ uRaw (N + 1), ?_, hg⟩
        rw [← huRaw (N + 1)]
        exact Quotient.sound ⟨g.symm, funext fun x => g.symm_apply_apply _⟩
      let uRec : ∀ N : ℕ, {u : (Fin k ⊕ Fin N) → M // Quotient.mk _ u = seq N} :=
        Nat.rec ⟨uRaw 0, huRaw 0⟩ fun N cur => ⟨(stepLift N cur).val, (stepLift N cur).property.1⟩
      have huRec_step : ∀ N : ℕ,
          (uRec (N + 1)).val ∘ Sum.map id (Fin.castLE (Nat.le_succ N)) = (uRec N).val :=
        fun N => (stepLift N (uRec N)).property.2
      have huRec_le : ∀ {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂),
          (uRec N₂).val ∘ Sum.map id (Fin.castLE hle) = (uRec N₁).val := by
        intro N₁ N₂ hle
        induction N₂, hle using Nat.le_induction with
        | base =>
          ext (i | r) <;> rfl
        | succ N₂ _ ih =>
          rw [← ih, ← huRec_step N₂]
          ext (i | r) <;> rfl
      have huRec_valid : ∀ N : ℕ, valid N (uRec N).val := by
        intro N
        have hv := hseq_valid N
        rw [← (uRec N).property] at hv
        exact hv
      let H : (Fin k ⊕ ℕ) → M := fun x =>
        match x with
        | .inl i => (uRec 0).val (.inl i)
        | .inr r => (uRec (r + 1)).val (.inr (Fin.last r))
      have hH_agree : ∀ (N : ℕ) (x : Fin k ⊕ Fin N),
          H (Sum.map id Fin.val x) = (uRec N).val x := by
        intro N x
        rcases x with i | r
        · exact (congrFun (huRec_le (Nat.zero_le N)) (.inl i)).symm
        · have hr : r.val + 1 ≤ N := r.isLt
          exact (congrFun (huRec_le hr) (.inr (Fin.last r.val))).symm
      have hH_eq : ∀ x y : Fin k ⊕ ℕ, w x = w y → H x = H y := by
        intro x y hxy
        let bound : Fin k ⊕ ℕ → ℕ := Sum.elim (fun _ => 0) (· + 1)
        let N := max (bound x) (bound y)
        let liftX : Fin k ⊕ Fin N := match hx : x with
          | .inl i => .inl i
          | .inr r => .inr ⟨r, by
              dsimp [N, bound]; rw [hx]
              exact lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_left _ _)⟩
        let liftY : Fin k ⊕ Fin N := match hy : y with
          | .inl i => .inl i
          | .inr r => .inr ⟨r, by
              dsimp [N, bound]; rw [hy]
              exact lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_right _ _)⟩
        have hx_val : Sum.map id Fin.val liftX = x := by cases x <;> rfl
        have hy_val : Sum.map id Fin.val liftY = y := by cases y <;> rfl
        have hmem_eq : PPAtom.varEq liftX liftY ∈ (φN N).atoms := by
          apply List.mem_append_left
          simp only [eqAtoms, List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and]
          refine ⟨(liftX, liftY), ?_, rfl⟩
          simpa [wN, hx_val, hy_val] using hxy
        have hreal := (huRec_valid N).2 _ hmem_eq
        rw [← hx_val, ← hy_val, hH_agree N liftX, hH_agree N liftY]
        exact hreal
      choose idx hidx using hv_surj
      let f : (Fin m → M) → M := fun col => H (.inr (idx col))
      have hf_poly : IsStructurePolymorphism L f := by
        rw [isStructurePolymorphism_iff_forall_rel]
        intro r S rows hrows
        let s : ℕ := Encodable.encode (⟨r, S⟩ : Σ r', L.Relations r')
        let cols : Fin r → ℕ := fun c => idx (fun j => rows j c)
        let N : ℕ := (s + 1) + Finset.univ.sup (fun c : Fin r => cols c + 1)
        have hsN : s < N := by omega
        have hcolN : ∀ c : Fin r, cols c < N := fun c => by
          have hle : cols c + 1 ≤ Finset.univ.sup (fun c' : Fin r => cols c' + 1) :=
            Finset.le_sup (f := fun c' : Fin r => cols c' + 1) (Finset.mem_univ c)
          omega
        let xs : Fin r → (Fin k ⊕ Fin N) := fun c => .inr ⟨cols c, hcolN c⟩
        have hmem_rel : PPAtom.rel S xs ∈ (φN N).atoms := by
          apply List.mem_append_right
          rw [List.mem_flatMap]
          refine ⟨s, List.mem_range.mpr hsN, ?_⟩
          dsimp only [relAtomsOne]
          rw [Encodable.encodek]
          simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and]
          refine ⟨xs, fun j => ?_, rfl⟩
          have hrj : Structure.RelMap S (rows j) := hrows j
          convert hrj using 1
          ext c
          change v (cols c) j = rows j c
          exact congrFun (hidx (fun j' => rows j' c)) j
        have hreal : Structure.RelMap S ((uRec N).val ∘ xs) := (huRec_valid N).2 _ hmem_rel
        change Structure.RelMap S (fun c => f (fun j => rows j c))
        convert hreal using 1
        ext c
        change f (fun j => rows j c) = (uRec N).val (.inr ⟨cols c, hcolN c⟩)
        exact hH_agree N (.inr ⟨cols c, hcolN c⟩)
      have hf_t : (fun i : Fin k => f (fun j => t j i)) = (uRec 0).val ∘ Sum.inl := by
        ext i
        change H (.inr (idx (fun j => t j i))) = H (.inl i)
        apply hH_eq (.inr (idx (fun j => t j i))) (.inl i)
        exact hidx (fun j => t j i)
      have hmemR : (fun i : Fin k => f (fun j => t j i)) ∈ R := hpres hm f hf_poly t htR
      rw [hf_t] at hmemR
      exact (huRec_valid 0).1 hmemR
  · rw [Set.not_nonempty_iff_eq_empty] at hRne
    subst hRne
    exact IsPPDefinable.empty

example : @IsPPDefinable Language.order ℚ (orderStructure ℚ) (Fin 2)
    {x : Fin 2 → ℚ | x 0 = x 1} :=
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  IsPPDefinable.varEq 0 1

end PrimitivePositive

end PaperLib.UniversalAlgebra
