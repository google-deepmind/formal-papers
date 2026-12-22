module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Filter Convergence Spaces and Continuous Convergence

This module develops the foundational theory of Choquet–Beattie–Butzmann filter convergence
spaces (`PaperLib.ConvergenceSpace`) and bundled continuous maps
(`PaperLib.ConvergenceSpace.ContinuousMap`), including extensionality of convergence space
structures, improper-filter convergence, terminal convergence on `ULift PUnit`, binary product
convergence, continuous convergence on function spaces, neighborhood convergence of topological
spaces, initial (`induced`) and final (`coinduced`) convergence structures, and concrete separation
and non-vacuity witnesses on $\mathbb{R}$.

## Main definitions

- `PaperLib.ConvergenceSpace`, `PaperLib.ConvergenceSpace.Converges`,
  `PaperLib.ConvergenceSpace.limitOp`, `PaperLib.ConvergenceSpace.IsContinuous`,
  `PaperLib.ConvergenceSpace.ContinuousMap`: axiomatic filter convergence spaces, filter
  convergence, limit operator, continuity, and bundled continuous maps.
- `PaperLib.ConvergenceSpace.instConvergenceSpaceULiftPUnit`,
  `PaperLib.ConvergenceSpace.instConvergenceSpaceProd`,
  `PaperLib.ConvergenceSpace.instConvergenceSpaceContinuousMap`: terminal convergence, product
  convergence, and continuous convergence on function spaces.
- `PaperLib.ConvergenceSpace.ofTopologicalSpace`, `PaperLib.ConvergenceSpace.induced`,
  `PaperLib.ConvergenceSpace.coinduced`: neighborhood convergence of a topological space and
  initial and final convergence space structures.

## Main results

- `PaperLib.ConvergenceSpace.ext`, `PaperLib.ConvergenceSpace.converges_bot`,
  `PaperLib.ConvergenceSpace.limitOp_def`, `PaperLib.ConvergenceSpace.mem_limitOp_iff`,
  `PaperLib.ConvergenceSpace.isContinuous_eval`, `PaperLib.ConvergenceSpace.isContinuous_curry`,
  `PaperLib.ConvergenceSpace.isContinuous_uncurry`: extensionality, improper-filter convergence,
  limit operator unfolding, and continuity of evaluation, currying, and uncurrying under continuous
  convergence.
- `PaperLib.ConvergenceSpace.isContinuous_ofTopologicalSpace_iff`,
  `PaperLib.ConvergenceSpace.isContinuous_induced_iff`,
  `PaperLib.ConvergenceSpace.eq_induced_of_isContinuous_iff`,
  `PaperLib.ConvergenceSpace.isContinuous_coinduced_iff`,
  `PaperLib.ConvergenceSpace.eq_coinduced_of_isContinuous_iff`: equivalence with topological
  continuity and universal properties and uniqueness of initial and final convergence structures.
- `PaperLib.ConvergenceSpace.converges_nhds_zero_real`,
  `PaperLib.ConvergenceSpace.not_converges_pure_one_zero_real`,
  `PaperLib.ConvergenceSpace.isContinuous_affine_real`,
  `PaperLib.ConvergenceSpace.not_isContinuous_ite_eq_zero_real`: separation and non-vacuity
  witnesses on $\mathbb{R}$.

## References

- R. Beattie and H.-P. Butzmann, *Convergence Structures and Applications to Functional Analysis*,
  Springer, 2002, doi:10.1007/978-94-015-9942-9.
- N. Bourbaki, *General Topology*, Springer, 1989 (original 1966),
  doi:10.1007/978-3-642-61703-4.
- D. C. Kent, *Convergence functions and their related topologies*, Fund. Math. **54** (1964),
  125–133, doi:10.4064/fm-54-2-125-133.
-/

public section

namespace PaperLib

section ConvergenceSpaceBasic

/- Explicit universe variables `u`, `v`, `w` are used so that bundled categories of convergence
spaces carry carriers in a specified universe `Type u` while unbundled maps remain fully
universe-polymorphic across independent universes. -/
universe u v w

/-- A *convergence space* (in the sense of Choquet and Beattie–Butzmann) is a type $X$ equipped
with a convergence relation on filter-point pairs $(\mathfrak{x}, x)$ (where $\mathfrak{x}$ is a
`Filter` on $X$ and $x \in X$) such that:
1. for every $x \in X$, the principal filter $\{A \subseteq X \mid x \in A\}$ (`pure`) converges
   to $x$,
2. if $\mathfrak{x}$ converges to $x$ and every set in $\mathfrak{x}$ belongs to $\mathfrak{y}$
   (via `Filter.sets`, i.e. $\mathfrak{y} \le \mathfrak{x}$ in the `Filter` order), then
   $\mathfrak{y}$ converges to $x$,
3. if $\mathfrak{x}$ and $\mathfrak{y}$ converge to $x$, then their filter supremum
   $\mathfrak{x} \sqcup \mathfrak{y}$ (whose `Filter.sets` is the intersection of those of
   $\mathfrak{x}$ and $\mathfrak{y}$) converges to $x$. -/
class ConvergenceSpace (X : Type u) where
  /-- The convergence relation between filters $\mathfrak{x}$ on $X$ and points $x \in X$. -/
  converges : Set (Filter X × X)
  /-- For every $x \in X$, the principal filter at $x$ (`pure`) converges to $x$. -/
  pure_converges : ∀ x : X, (pure x, x) ∈ converges
  /-- If $\mathfrak{x}$ converges to $x$ and $\mathfrak{y} \le \mathfrak{x}$ in the `Filter`
  order, then $\mathfrak{y}$ converges to $x$. -/
  converges_of_le : ∀ {𝔵 𝔶 : Filter X} {x : X},
    (𝔵, x) ∈ converges → 𝔶 ≤ 𝔵 → (𝔶, x) ∈ converges
  /-- If $\mathfrak{x}$ and $\mathfrak{y}$ converge to $x$, then their supremum
  $\mathfrak{x} \sqcup \mathfrak{y}$ converges to $x$. -/
  sup_converges : ∀ {𝔵 𝔶 : Filter X} {x : X},
    (𝔵, x) ∈ converges → (𝔶, x) ∈ converges → (𝔵 ⊔ 𝔶, x) ∈ converges

namespace ConvergenceSpace

/-- Predicate asserting that a filter $\mathfrak{x}$ on a convergence space $X$ converges to
$x \in X$. -/
@[expose] def Converges {X : Type u} [ConvergenceSpace X] (𝔵 : Filter X) (x : X) : Prop :=
  (𝔵, x) ∈ converges

/-- Two `ConvergenceSpace` structures on a type $X$ are equal if they have the same convergent
filter-point pairs (`ConvergenceSpace.Converges`). -/
@[ext]
lemma ext {X : Type u} {C₁ C₂ : ConvergenceSpace X}
    (h : ∀ (𝔵 : Filter X) (x : X), @Converges X C₁ 𝔵 x ↔ @Converges X C₂ 𝔵 x) :
    C₁ = C₂ := by
  cases C₁
  cases C₂
  congr
  ext ⟨𝔵, x⟩
  exact h 𝔵 x

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [ConvergenceSpace X] [ConvergenceSpace Y] [ConvergenceSpace Z]

/- `converges_iff` is intentionally untagged as `@[simp]` so `Converges 𝔵 x` remains the
`simp`-normal head for instance-specific characterizations (`converges_prod_iff`,
`converges_continuousMap_iff`, `converges_ofTopologicalSpace_iff`, `converges_induced_iff`,
`converges_coinduced_iff`), while `mem_converges_iff` normalizes raw field membership. -/
/-- A filter $\mathfrak{x}$ on a convergence space $X$ satisfies `ConvergenceSpace.Converges` at
$x \in X$ if and only if $(\mathfrak{x}, x)$ belongs to `ConvergenceSpace.converges`. -/
lemma converges_iff (𝔵 : Filter X) (x : X) :
    Converges 𝔵 x ↔ (𝔵, x) ∈ converges :=
  Iff.rfl

/-- Membership of $(\mathfrak{x}, x)$ in `ConvergenceSpace.converges` is equivalent to
`ConvergenceSpace.Converges` of $\mathfrak{x}$ at $x$. -/
@[simp, grind =]
lemma mem_converges_iff (𝔵 : Filter X) (x : X) :
    (𝔵, x) ∈ converges ↔ Converges 𝔵 x :=
  Iff.rfl

/-- For every point $x$ in a convergence space $X$, the principal filter `pure x` converges to
$x$. -/
lemma converges_pure (x : X) : Converges (pure x) x :=
  pure_converges x

/-- The improper filter $\bot$ converges to every point $x$ in any convergence space $X$, since
$\bot \le \mathrm{pure}\,x$. -/
@[simp, grind .]
lemma converges_bot (x : X) : Converges (⊥ : Filter X) x :=
  converges_of_le (pure_converges x) bot_le

/-- Filter-refinement monotonicity of convergence: if $\mathfrak{x}$ converges to $x$ and
$\mathfrak{y} \le \mathfrak{x}$, then $\mathfrak{y}$ converges to $x$. -/
lemma Converges.of_le {𝔵 𝔶 : Filter X} {x : X}
    (h𝔵 : Converges 𝔵 x) (hle : 𝔶 ≤ 𝔵) :
    Converges 𝔶 x :=
  converges_of_le h𝔵 hle

/-- Finite supremum closure of convergence: if $\mathfrak{x}$ and $\mathfrak{y}$ converge to $x$,
then $\mathfrak{x} \sqcup \mathfrak{y}$ converges to $x$. -/
lemma Converges.sup {𝔵 𝔶 : Filter X} {x : X}
    (h𝔵 : Converges 𝔵 x) (h𝔶 : Converges 𝔶 x) :
    Converges (𝔵 ⊔ 𝔶) x :=
  sup_converges h𝔵 h𝔶

/-- Set-theoretic monotonicity of filter convergence: if a filter $\mathfrak{x}$ on a convergence
space $X$ converges to $x \in X$ and every set in $\mathfrak{x}$ belongs to $\mathfrak{y}$ (via
`Filter.sets`), then $\mathfrak{y}$ converges to $x$. -/
lemma converges_of_sets_subset {𝔵 𝔶 : Filter X} {x : X}
    (h𝔵 : Converges 𝔵 x) (hsub : 𝔵.sets ⊆ 𝔶.sets) : Converges 𝔶 x :=
  converges_of_le h𝔵 hsub

variable (X) in
/-- Filter limit operator `Filter X → Set X` associated to a relational `ConvergenceSpace X`. -/
@[expose] def limitOp (F : Filter X) : Set X := {x : X | Converges F x}

variable (X) in
/-- Definitional unfolding of `PaperLib.ConvergenceSpace.limitOp`. -/
lemma limitOp_def (F : Filter X) : limitOp X F = {x : X | Converges F x} :=
  rfl

/-- Membership characterization for `PaperLib.ConvergenceSpace.limitOp`. -/
@[simp, grind =]
lemma mem_limitOp_iff {F : Filter X} {x : X} : x ∈ limitOp X F ↔ Converges F x :=
  Iff.rfl

/-- A map $f : X \to Y$ between convergence spaces $X$ and $Y$ is *continuous* if for every filter
$\mathfrak{x}$ on $X$ and every $x \in X$ such that $\mathfrak{x}$ converges to $x$, the
pushforward filter (`Filter.map`) $\{B \subseteq Y \mid f^{-1}(B) \in \mathfrak{x}\}$ converges to
$f(x)$ in $Y$. -/
@[expose] def IsContinuous (f : X → Y) : Prop :=
  ∀ (𝔵 : Filter X) (x : X), Converges 𝔵 x → Converges (Filter.map f 𝔵) (f x)

/-- A map $f : X \to Y$ between convergence spaces satisfies `ConvergenceSpace.IsContinuous` if and
only if for every filter $\mathfrak{x}$ on $X$ converging to $x \in X$, the pushforward filter
(`Filter.map`) of $\mathfrak{x}$ along $f$ converges to $f(x)$ in $Y$. -/
@[grind =]
lemma isContinuous_iff (f : X → Y) :
    IsContinuous f ↔
      ∀ (𝔵 : Filter X) (x : X), Converges 𝔵 x → Converges (Filter.map f 𝔵) (f x) :=
  Iff.rfl

/-- The identity map on any convergence space is continuous. -/
lemma IsContinuous.id : IsContinuous (id : X → X) := by
  intro 𝔵 x h
  simpa using h

/-- The composition of continuous maps between convergence spaces is continuous. -/
lemma IsContinuous.comp {g : Y → Z} {f : X → Y}
    (hg : IsContinuous g) (hf : IsContinuous f) : IsContinuous (g ∘ f) := by
  intro 𝔵 x h
  rw [Function.comp_apply, ← Filter.map_map]
  exact hg (Filter.map f 𝔵) (f x) (hf 𝔵 x h)

/-- Every constant map between convergence spaces is continuous. -/
lemma isContinuous_const (y : Y) : IsContinuous (fun _ : X ↦ y) := by
  intro 𝔵 _ _
  refine converges_of_le (pure_converges y) fun s hs ↦ ?_
  exact Filter.mem_map.mpr (Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ hs)

/-- Every map from a subsingleton convergence space to any convergence space is continuous. -/
lemma isContinuous_of_subsingleton [Subsingleton X] (f : X → Y) : IsContinuous f := by
  intro 𝔵 x _
  have hle : 𝔵 ≤ pure x := fun s hs ↦
    Filter.mem_of_superset Filter.univ_mem fun a _ ↦ Subsingleton.elim a x ▸ hs
  exact converges_of_le (pure_converges (f x))
    ((Filter.map_mono hle).trans (by rw [Filter.map_pure]))

end ConvergenceSpace

end ConvergenceSpaceBasic

section ConvergenceSpaces

/- Explicit universe variables `u`, `v`, `w` allow `ContinuousMap` and convergence-space type
constructors to remain universe-polymorphic across independent universes. -/
universe u v w

namespace ConvergenceSpace

/-- Bundled continuous map between convergence spaces $X$ and $Y$. -/
@[ext]
structure ContinuousMap (X : Type u) (Y : Type v) [ConvergenceSpace X] [ConvergenceSpace Y] where
  /-- The underlying function of a continuous map of convergence spaces. -/
  toFun : X → Y
  /-- Continuity of the underlying function. -/
  isContinuous_toFun : IsContinuous toFun

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [ConvergenceSpace X] [ConvergenceSpace Y] [ConvergenceSpace Z]

namespace ContinuousMap

/-- Coercion of a bundled continuous map of convergence spaces to its underlying function. -/
instance instFunLike : FunLike (ContinuousMap X Y) X Y where
  coe := ContinuousMap.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- The `toFun` field of a bundled continuous map coincides with its function coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (f : ContinuousMap X Y) : f.toFun = ⇑f :=
  rfl

/-- Function coercion of a `ContinuousMap` built with `ContinuousMap.mk`. -/
@[simp, grind =]
lemma coe_mk (f : X → Y) (hf : IsContinuous f) :
    ⇑(⟨f, hf⟩ : ContinuousMap X Y) = f :=
  rfl

/-- Pointwise evaluation of a `ContinuousMap` built with `ContinuousMap.mk`. -/
lemma mk_apply (f : X → Y) (hf : IsContinuous f) (x : X) :
    (⟨f, hf⟩ : ContinuousMap X Y) x = f x :=
  rfl

/-- The underlying function of a bundled `ContinuousMap` satisfies
`ConvergenceSpace.IsContinuous`. -/
lemma isContinuous (f : ContinuousMap X Y) : IsContinuous ⇑f :=
  f.isContinuous_toFun

variable (X) in
/-- The identity bundled continuous map on a convergence space $X$. -/
@[expose] def id : ContinuousMap X X :=
  ⟨_root_.id, IsContinuous.id⟩

/-- Unfolding equation for `ConvergenceSpace.ContinuousMap.id`. -/
lemma id_def : ContinuousMap.id X = ⟨_root_.id, IsContinuous.id⟩ :=
  rfl

/-- Function coercion of `ConvergenceSpace.ContinuousMap.id`. -/
@[simp, grind =]
lemma coe_id : ⇑(ContinuousMap.id X) = _root_.id :=
  rfl

/-- Pointwise evaluation of `ConvergenceSpace.ContinuousMap.id`. -/
lemma id_apply (x : X) : ContinuousMap.id X x = x :=
  rfl

/-- Composition of bundled continuous maps between convergence spaces. -/
@[expose] def comp (g : ContinuousMap Y Z) (f : ContinuousMap X Y) : ContinuousMap X Z :=
  ⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩

/-- Unfolding equation for `ConvergenceSpace.ContinuousMap.comp`. -/
lemma comp_def (g : ContinuousMap Y Z) (f : ContinuousMap X Y) :
    g.comp f = ⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩ :=
  rfl

/-- Function coercion of `ConvergenceSpace.ContinuousMap.comp`. -/
@[simp, grind =]
lemma coe_comp (g : ContinuousMap Y Z) (f : ContinuousMap X Y) :
    ⇑(g.comp f) = ⇑g ∘ ⇑f :=
  rfl

/-- Pointwise evaluation of `ConvergenceSpace.ContinuousMap.comp`. -/
lemma comp_apply (g : ContinuousMap Y Z) (f : ContinuousMap X Y) (x : X) :
    g.comp f x = g (f x) :=
  rfl

/-- Right identity law for `ConvergenceSpace.ContinuousMap.comp`. -/
@[simp, grind =]
lemma comp_id (f : ContinuousMap X Y) : f.comp (ContinuousMap.id X) = f :=
  rfl

/-- Left identity law for `ConvergenceSpace.ContinuousMap.comp`. -/
@[simp, grind =]
lemma id_comp (f : ContinuousMap X Y) : (ContinuousMap.id Y).comp f = f :=
  rfl

/-- Composition of bundled continuous maps between convergence spaces is associative. -/
lemma comp_assoc {W : Type*} [ConvergenceSpace W]
    (h : ContinuousMap Z W) (g : ContinuousMap Y Z) (f : ContinuousMap X Y) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

end ContinuousMap

/- Global `ConvergenceSpace` instances on `ULift PUnit`, `X × Y`, and `ContinuousMap X Y` equip
concrete type constructors with their unique canonical categorical terminal, product, and
internal-hom convergence structures without creating diamonds. -/

/-- Terminal `ConvergenceSpace` structure on `ULift` of `PUnit`, in which every filter converges
to the unique point. -/
instance instConvergenceSpaceULiftPUnit : ConvergenceSpace (ULift.{u} PUnit) where
  converges := Set.univ
  pure_converges _ := Set.mem_univ _
  converges_of_le _ _ := Set.mem_univ _
  sup_converges _ _ := Set.mem_univ _

/-- Every filter on `ULift` of `PUnit` converges to every point under the terminal
`ConvergenceSpace` structure. -/
@[simp]
lemma converges_ulift_punit (𝔵 : Filter (ULift.{u} PUnit)) (x : ULift.{u} PUnit) :
    Converges 𝔵 x :=
  trivial

/-- Every map from a convergence space $X$ into `ULift` of `PUnit` satisfies
`ConvergenceSpace.IsContinuous`. -/
lemma isContinuous_ulift_punit (f : X → ULift.{v} PUnit) : IsContinuous f :=
  fun _ _ _ ↦ converges_ulift_punit _ _

/-- Product `ConvergenceSpace` structure on $X \times Y$: a filter $\mathfrak{x}$ on $X \times Y$
converges to $(x, y)$ if and only if its pushforward (`Filter.map`) under `Prod.fst` converges to
$x$ in $X$ and its pushforward under `Prod.snd` converges to $y$ in $Y$. -/
instance instConvergenceSpaceProd : ConvergenceSpace (X × Y) where
  converges := {p : Filter (X × Y) × (X × Y) |
    Converges (Filter.map _root_.Prod.fst p.1) p.2.1 ∧
      Converges (Filter.map _root_.Prod.snd p.1) p.2.2}
  pure_converges p := by
    refine Set.mem_ofPred.mpr ⟨?_, ?_⟩
    · rw [Filter.map_pure]
      exact pure_converges p.1
    · rw [Filter.map_pure]
      exact pure_converges p.2
  converges_of_le h₁ h₂ := by
    obtain ⟨h₁f, h₁s⟩ := Set.mem_ofPred.mp h₁
    exact Set.mem_ofPred.mpr
      ⟨converges_of_le h₁f (Filter.map_mono h₂),
        converges_of_le h₁s (Filter.map_mono h₂)⟩
  sup_converges h₁ h₂ := by
    obtain ⟨h₁f, h₁s⟩ := Set.mem_ofPred.mp h₁
    obtain ⟨h₂f, h₂s⟩ := Set.mem_ofPred.mp h₂
    refine Set.mem_ofPred.mpr ⟨?_, ?_⟩
    · rw [Filter.map_sup]
      exact sup_converges h₁f h₂f
    · rw [Filter.map_sup]
      exact sup_converges h₁s h₂s

/-- A filter $\mathfrak{x}$ on $X \times Y$ converges to $p \in X \times Y$ if and only if its
pushforwards (`Filter.map`) under `Prod.fst` and `Prod.snd` converge to the first and second
coordinates of $p$ in $X$ and $Y$, respectively. -/
@[simp, grind =]
lemma converges_prod_iff (𝔵 : Filter (X × Y)) (p : X × Y) :
    Converges 𝔵 p ↔
      Converges (Filter.map _root_.Prod.fst 𝔵) p.1 ∧
        Converges (Filter.map _root_.Prod.snd 𝔵) p.2 :=
  Iff.rfl

/-- If a filter $\mathfrak{x}$ on $X$ converges to $x \in X$ and a filter $\mathfrak{y}$ on $Y$
converges to $y \in Y$, then their product filter (`Filter.prod`) converges to $(x, y)$ in
$X \times Y$. -/
lemma Converges.prod {𝔵 : Filter X} {𝔶 : Filter Y} {x : X} {y : Y}
    (h𝔵 : Converges 𝔵 x) (h𝔶 : Converges 𝔶 y) :
    Converges (𝔵 ×ˢ 𝔶) (x, y) :=
  (converges_prod_iff (𝔵 ×ˢ 𝔶) (x, y)).mpr
    ⟨h𝔵.of_le Filter.tendsto_fst, h𝔶.of_le Filter.tendsto_snd⟩

/-- The first coordinate projection `Prod.fst` from $X \times Y$ to $X$ satisfies
`ConvergenceSpace.IsContinuous`. -/
lemma isContinuous_fst : IsContinuous (_root_.Prod.fst : X × Y → X) :=
  fun _ _ h ↦ h.1

/-- The second coordinate projection `Prod.snd` from $X \times Y$ to $Y$ satisfies
`ConvergenceSpace.IsContinuous`. -/
lemma isContinuous_snd : IsContinuous (_root_.Prod.snd : X × Y → Y) :=
  fun _ _ h ↦ h.2

/-- Pairing of continuous maps into a product convergence space is continuous. -/
lemma IsContinuous.prodMk {f : Z → X} {g : Z → Y}
    (hf : IsContinuous f) (hg : IsContinuous g) :
    IsContinuous (fun z : Z ↦ (f z, g z)) := by
  intro 𝔷 z h𝔷
  rw [converges_prod_iff, Filter.map_map, Filter.map_map]
  exact ⟨hf 𝔷 z h𝔷, hg 𝔷 z h𝔷⟩

/-- Product map of two continuous maps between convergence spaces is continuous. -/
lemma IsContinuous.prodMap {X₁ : Type u} {X₂ : Type v} {Y₁ : Type w} {Y₂ : Type*}
    [ConvergenceSpace X₁] [ConvergenceSpace X₂] [ConvergenceSpace Y₁] [ConvergenceSpace Y₂]
    {f : X₁ → Y₁} {g : X₂ → Y₂} (hf : IsContinuous f) (hg : IsContinuous g) :
    IsContinuous (fun p : X₁ × X₂ ↦ (f p.1, g p.2)) :=
  (hf.comp isContinuous_fst).prodMk (hg.comp isContinuous_snd)

/-- Continuous convergence `ConvergenceSpace` structure on `ConvergenceSpace.ContinuousMap`
between convergence spaces $X$ and $Y$: a filter $\mathfrak{F}$ converges to $f$ if and only if
for every filter $\mathfrak{x}$ on $X$ and point $x \in X$ such that $\mathfrak{x}$ converges to
$x$, the pushforward (`Filter.map`) of the product filter (`Filter.prod`) of $\mathfrak{F}$ and
$\mathfrak{x}$ under evaluation converges to $f(x)$ in $Y$. -/
instance instConvergenceSpaceContinuousMap : ConvergenceSpace (ContinuousMap X Y) where
  converges := {p : Filter (ContinuousMap X Y) × ContinuousMap X Y |
    ∀ (𝔵 : Filter X) (x : X), Converges 𝔵 x →
      Converges (Filter.map (fun q : ContinuousMap X Y × X ↦ q.1 q.2) (p.1 ×ˢ 𝔵))
        (p.2 x)}
  pure_converges f := Set.mem_ofPred.mpr fun 𝔵 x h𝔵 ↦ by
    rw [Filter.pure_prod, Filter.map_map]
    exact f.isContinuous_toFun 𝔵 x h𝔵
  converges_of_le h₁ h₂ := Set.mem_ofPred.mpr fun 𝔵 x h𝔵 ↦
    converges_of_le (Set.mem_ofPred.mp h₁ 𝔵 x h𝔵)
      (Filter.map_mono (Filter.prod_mono_left 𝔵 h₂))
  sup_converges h₁ h₂ := Set.mem_ofPred.mpr fun 𝔵 x h𝔵 ↦ by
    rw [Filter.sup_prod, Filter.map_sup]
    exact sup_converges (Set.mem_ofPred.mp h₁ 𝔵 x h𝔵) (Set.mem_ofPred.mp h₂ 𝔵 x h𝔵)

/-- Under continuous convergence on `ConvergenceSpace.ContinuousMap` from $X$ to $Y$, a filter
$\mathfrak{F}$ converges to $f$ if and only if for every filter $\mathfrak{x}$ on $X$ converging to
$x \in X$, the pushforward (`Filter.map`) of the product filter (`Filter.prod`) of $\mathfrak{F}$
and $\mathfrak{x}$ under evaluation converges to $f(x)$ in $Y$. -/
@[grind =]
lemma converges_continuousMap_iff (𝔉 : Filter (ContinuousMap X Y)) (f : ContinuousMap X Y) :
    Converges 𝔉 f ↔
      ∀ (𝔵 : Filter X) (x : X), Converges 𝔵 x →
        Converges (Filter.map (fun q : ContinuousMap X Y × X ↦ q.1 q.2) (𝔉 ×ˢ 𝔵))
          (f x) :=
  Iff.rfl

/-- Joint evaluation $(x, f) \mapsto f(x)$ on $X$ and `ConvergenceSpace.ContinuousMap` from $X$
to $Y$ satisfies `ConvergenceSpace.IsContinuous` with respect to product and continuous
convergence. -/
lemma isContinuous_eval :
    IsContinuous (fun p : X × ContinuousMap X Y ↦ p.2.toFun p.1) := by
  intro 𝔴 p h𝔴
  obtain ⟨h₁, h₂⟩ := Set.mem_ofPred.mp h𝔴
  have hev := Set.mem_ofPred.mp h₂ (Filter.map _root_.Prod.fst 𝔴) p.1 h₁
  have hle : Filter.map (fun q : X × ContinuousMap X Y ↦ q.2.toFun q.1) 𝔴 ≤
      Filter.map (fun q : ContinuousMap X Y × X ↦ q.1.toFun q.2)
        (Filter.map _root_.Prod.snd 𝔴 ×ˢ Filter.map _root_.Prod.fst 𝔴) := by
    have hswap : Filter.map _root_.Prod.swap 𝔴 ≤
        Filter.map _root_.Prod.snd 𝔴 ×ˢ Filter.map _root_.Prod.fst 𝔴 :=
      (Filter.tendsto_map (f := _root_.Prod.snd) (x := 𝔴)).prodMk
        (Filter.tendsto_map (f := _root_.Prod.fst) (x := 𝔴))
    calc Filter.map (fun q : X × ContinuousMap X Y ↦ q.2.toFun q.1) 𝔴
      _ = Filter.map (fun q : ContinuousMap X Y × X ↦ q.1.toFun q.2)
            (Filter.map _root_.Prod.swap 𝔴) := by rw [Filter.map_map]; rfl
      _ ≤ Filter.map (fun q : ContinuousMap X Y × X ↦ q.1.toFun q.2)
            (Filter.map _root_.Prod.snd 𝔴 ×ˢ Filter.map _root_.Prod.fst 𝔴) :=
          Filter.map_mono hswap
  exact converges_of_le hev hle

/-- Post-composition with a bundled continuous map $g$ in `ConvergenceSpace.ContinuousMap` from
$Y$ to $Z$ defines a continuous map between continuous-convergence function spaces from $X \to Y$
to $X \to Z$. -/
lemma isContinuous_postcomp (g : ContinuousMap Y Z) :
    IsContinuous (fun f : ContinuousMap X Y ↦
      (⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩ :
        ContinuousMap X Z)) := by
  intro 𝔉 f h𝔉
  rw [converges_continuousMap_iff]
  intro 𝔵 x h𝔵
  have hmap :
      Filter.map (fun q : ContinuousMap X Z × X ↦ q.1 q.2)
        (Filter.map (fun f₀ : ContinuousMap X Y ↦
          (⟨g.toFun ∘ f₀.toFun, g.isContinuous_toFun.comp f₀.isContinuous_toFun⟩ :
            ContinuousMap X Z)) 𝔉 ×ˢ 𝔵) =
      Filter.map g.toFun
        (Filter.map (fun q : ContinuousMap X Y × X ↦ q.1 q.2) (𝔉 ×ˢ 𝔵)) := by
    rw [Filter.prod_map_left, Filter.map_map, Filter.map_map]
    rfl
  rw [hmap]
  exact g.isContinuous_toFun _ (f x) (h𝔉 𝔵 x h𝔵)

/-- Pre-composition with a bundled continuous map $f$ in `ConvergenceSpace.ContinuousMap` from
$X$ to $Y$ defines a continuous map between continuous-convergence function spaces from $Y \to Z$
to $X \to Z$. -/
lemma isContinuous_precomp (f : ContinuousMap X Y) :
    IsContinuous (fun g : ContinuousMap Y Z ↦
      (⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩ :
        ContinuousMap X Z)) := by
  intro 𝔊 g h𝔊
  rw [converges_continuousMap_iff]
  intro 𝔵 x h𝔵
  have hmap :
      Filter.map (fun q : ContinuousMap X Z × X ↦ q.1 q.2)
        (Filter.map (fun g₀ : ContinuousMap Y Z ↦
          (⟨g₀.toFun ∘ f.toFun, g₀.isContinuous_toFun.comp f.isContinuous_toFun⟩ :
            ContinuousMap X Z)) 𝔊 ×ˢ 𝔵) =
      Filter.map (fun q : ContinuousMap Y Z × Y ↦ q.1 q.2)
        (𝔊 ×ˢ Filter.map f.toFun 𝔵) := by
    rw [Filter.prod_map_left, Filter.prod_map_right, Filter.map_map, Filter.map_map]
    rfl
  rw [hmap]
  exact h𝔊 (Filter.map f.toFun 𝔵) (f.toFun x) (f.isContinuous_toFun 𝔵 x h𝔵)

/-- Currying a continuous map $h : X \times Z \to Y$ between convergence spaces yields a
continuous map from $Z$ into `ConvergenceSpace.ContinuousMap` from $X$ to $Y$. -/
lemma isContinuous_curry {h : X × Z → Y} (hh : IsContinuous h) :
    IsContinuous (fun z : Z ↦
      (⟨fun x : X ↦ h (x, z), hh.comp (IsContinuous.id.prodMk (isContinuous_const z))⟩ :
        ContinuousMap X Y)) := by
  intro 𝔷 z h𝔷
  rw [converges_continuousMap_iff]
  intro 𝔵 x h𝔵
  have hmap :
      Filter.map (fun q : ContinuousMap X Y × X ↦ q.1 q.2)
        (Filter.map (fun z₀ : Z ↦
          (⟨fun x₀ : X ↦ h (x₀, z₀),
            hh.comp (IsContinuous.id.prodMk (isContinuous_const z₀))⟩ :
            ContinuousMap X Y)) 𝔷 ×ˢ 𝔵) =
      Filter.map h (Filter.map _root_.Prod.swap (𝔷 ×ˢ 𝔵)) := by
    rw [Filter.prod_map_left, Filter.map_map, Filter.map_map]
    rfl
  rw [hmap]
  have hswap : Converges (Filter.map _root_.Prod.swap (𝔷 ×ˢ 𝔵)) (x, z) := by
    rw [converges_prod_iff, Filter.map_map, Filter.map_map]
    exact ⟨converges_of_le h𝔵 Filter.tendsto_snd, converges_of_le h𝔷 Filter.tendsto_fst⟩
  exact hh (Filter.map _root_.Prod.swap (𝔷 ×ˢ 𝔵)) (x, z) hswap

/-- Uncurrying a continuous map $k$ from a convergence space $Z$ into
`ConvergenceSpace.ContinuousMap` from $X$ to $Y$ yields a continuous map $X \times Z \to Y$. -/
lemma isContinuous_uncurry {k : Z → ContinuousMap X Y} (hk : IsContinuous k) :
    IsContinuous (fun p : X × Z ↦ (k p.2).toFun p.1) :=
  isContinuous_eval.comp (IsContinuous.id.prodMap hk)

/-- Every topological space $T$ carries a canonical `ConvergenceSpace` structure in which a filter
$\mathfrak{x}$ converges to $x \in T$ if and only if $\mathfrak{x}$ is finer than the neighborhood
filter $\mathcal{N}(x)$ (`nhds`), meaning every neighborhood of $x$ belongs to $\mathfrak{x}$. -/
@[expose, instance_reducible]
def ofTopologicalSpace (T : Type u) [TopologicalSpace T] : ConvergenceSpace T where
  converges := {p : Filter T × T | p.1 ≤ nhds p.2}
  pure_converges x := Set.mem_ofPred.mpr (pure_le_nhds x)
  converges_of_le h₁ h₂ := Set.mem_ofPred.mpr (le_trans h₂ (Set.mem_ofPred.mp h₁))
  sup_converges h₁ h₂ :=
    Set.mem_ofPred.mpr (sup_le (Set.mem_ofPred.mp h₁) (Set.mem_ofPred.mp h₂))

/-- Unfolding equation for `ConvergenceSpace.ofTopologicalSpace`. -/
lemma ofTopologicalSpace_def (T : Type u) [TopologicalSpace T] :
    ofTopologicalSpace T =
      { converges := {p : Filter T × T | p.1 ≤ nhds p.2}
        pure_converges := fun x ↦ Set.mem_ofPred.mpr (pure_le_nhds x)
        converges_of_le := fun h₁ h₂ ↦
          Set.mem_ofPred.mpr (le_trans h₂ (Set.mem_ofPred.mp h₁))
        sup_converges := fun h₁ h₂ ↦
          Set.mem_ofPred.mpr (sup_le (Set.mem_ofPred.mp h₁) (Set.mem_ofPred.mp h₂)) } :=
  rfl

/-- Underlying convergence relation of `ConvergenceSpace.ofTopologicalSpace`. -/
lemma ofTopologicalSpace_converges (T : Type u) [TopologicalSpace T] :
    (ofTopologicalSpace T).converges = {p : Filter T × T | p.1 ≤ nhds p.2} :=
  rfl

/-- Convergence characterization for the neighborhood space of a topological space. -/
@[simp, grind =]
lemma converges_ofTopologicalSpace_iff {T : Type u} [TopologicalSpace T]
    (𝔵 : Filter T) (x : T) :
    @Converges T (ofTopologicalSpace T) 𝔵 x ↔ 𝔵 ≤ nhds x :=
  Iff.rfl

/-- A map between topological spaces is continuous in the topological sense if and only if it is
continuous with respect to their associated neighborhood convergence space structures. -/
lemma isContinuous_ofTopologicalSpace_iff {T₁ : Type u} {T₂ : Type v}
    [TopologicalSpace T₁] [TopologicalSpace T₂] (f : T₁ → T₂) :
    @IsContinuous T₁ T₂ (ofTopologicalSpace T₁) (ofTopologicalSpace T₂) f ↔
      Continuous f := by
  rw [continuous_iff_continuousAt]
  constructor
  · intro hf x
    exact Set.mem_ofPred.mp (hf (nhds x) x (Set.mem_ofPred.mpr le_rfl))
  · intro hf 𝔵 x h𝔵
    exact Set.mem_ofPred.mpr ((Filter.map_mono (Set.mem_ofPred.mp h𝔵)).trans (hf x))

/-- Initial (induced) `ConvergenceSpace` structure on $A$ with respect to an indexed family of
maps $g_i : A \to W_i$ ($i \in \iota$) into convergence spaces $W_i$: a filter $\mathfrak{x}$ on
$A$ converges to $a \in A$ if and only if the pushforward (`Filter.map`) of $\mathfrak{x}$ along
$g_i$ converges to $g_i(a)$ in $W_i$ for every $i \in \iota$. -/
@[expose, instance_reducible]
def induced {A : Type*} {ι : Type*} {W : ι → Type*} [∀ i, ConvergenceSpace (W i)]
    (g : ∀ i : ι, A → W i) : ConvergenceSpace A where
  converges := {p : Filter A × A | ∀ i : ι, Converges (Filter.map (g i) p.1) (g i p.2)}
  pure_converges a := Set.mem_ofPred.mpr fun i ↦ by
    rw [Filter.map_pure]
    exact pure_converges (g i a)
  converges_of_le h₁ h₂ := Set.mem_ofPred.mpr fun i ↦
    converges_of_le (Set.mem_ofPred.mp h₁ i) (Filter.map_mono h₂)
  sup_converges h₁ h₂ := Set.mem_ofPred.mpr fun i ↦ by
    rw [Filter.map_sup]
    exact sup_converges (Set.mem_ofPred.mp h₁ i) (Set.mem_ofPred.mp h₂ i)

/-- Unfolding equation for `ConvergenceSpace.induced`. -/
lemma induced_def {A : Type*} {ι : Type*} {W : ι → Type*} [∀ i, ConvergenceSpace (W i)]
    (g : ∀ i : ι, A → W i) :
    induced g =
      { converges := {p : Filter A × A | ∀ i : ι, Converges (Filter.map (g i) p.1) (g i p.2)}
        pure_converges := fun a ↦ Set.mem_ofPred.mpr fun i ↦ by
          rw [Filter.map_pure]
          exact pure_converges (g i a)
        converges_of_le := fun h₁ h₂ ↦ Set.mem_ofPred.mpr fun i ↦
          converges_of_le (Set.mem_ofPred.mp h₁ i) (Filter.map_mono h₂)
        sup_converges := fun h₁ h₂ ↦ Set.mem_ofPred.mpr fun i ↦ by
          rw [Filter.map_sup]
          exact sup_converges (Set.mem_ofPred.mp h₁ i) (Set.mem_ofPred.mp h₂ i) } :=
  rfl

/-- Underlying convergence relation of `ConvergenceSpace.induced`. -/
lemma induced_converges {A : Type*} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] (g : ∀ i : ι, A → W i) :
    (induced g).converges =
      {p : Filter A × A | ∀ i : ι, Converges (Filter.map (g i) p.1) (g i p.2)} :=
  rfl

/- `grind norm` registers this unfolding in `grind`'s normalizer (`grind =` erases the
class-typed argument `induced g` to `_` during E-matching pattern extraction). -/
/-- A filter $\mathfrak{x}$ on $A$ converges to $a \in A$ with respect to
`ConvergenceSpace.induced` along $(g_i : A \to W_i)_{i \in \iota}$ if and only if the pushforward
(`Filter.map`) of $\mathfrak{x}$ along $g_i$ converges to $g_i(a)$ in $W_i$ for every
$i \in \iota$. -/
@[grind norm]
lemma converges_induced_iff {A : Type*} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] (g : ∀ i : ι, A → W i) (𝔵 : Filter A) (a : A) :
    @Converges A (induced g) 𝔵 a ↔
      ∀ i : ι, Converges (Filter.map (g i) 𝔵) (g i a) :=
  Iff.rfl

/-- For an indexed family of maps $g_i : A \to W_i$ ($i \in \iota$) into convergence spaces
$W_i$, each map $g_i$ is continuous from $A$ equipped with `ConvergenceSpace.induced` to $W_i$. -/
lemma isContinuous_induced_apply {A : Type*} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] (g : ∀ i : ι, A → W i) (i : ι) :
    @IsContinuous A (W i) (induced g) _ (g i) :=
  fun _ _ h ↦ h i

/-- Universal property of `ConvergenceSpace.induced`: for an indexed family of maps
$g_i : A \to W_i$ ($i \in \iota$) into convergence spaces $W_i$, a map $h : X \to A$ from a
convergence space $X$ into $A$ equipped with `ConvergenceSpace.induced` satisfies
`ConvergenceSpace.IsContinuous` if and only if $g_i \circ h : X \to W_i$ is continuous for every
$i \in \iota$. -/
lemma isContinuous_induced_iff {A : Type*} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] (g : ∀ i : ι, A → W i) (h : X → A) :
    @IsContinuous X A _ (induced g) h ↔ ∀ i : ι, IsContinuous (g i ∘ h) := by
  refine ⟨fun hh i 𝔵 x h𝔵 ↦ ?_, fun hh 𝔵 x h𝔵 i ↦ ?_⟩
  · rw [← Filter.map_map]
    exact hh 𝔵 x h𝔵 i
  · rw [Filter.map_map]
    exact hh i 𝔵 x h𝔵

/-- Uniqueness of `ConvergenceSpace.induced` from its universal property: if a convergence space
structure $C$ on $A$ satisfies that for every convergence space $X$ in the same universe as $A$ and
every map $h : X \to A$, $h$ is continuous into $(A, C)$ if and only if $g_i \circ h : X \to W_i$
is continuous for every $i \in \iota$, then $C$ equals `ConvergenceSpace.induced` along $g$. -/
lemma eq_induced_of_isContinuous_iff.{u_A} {A : Type u_A} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] (g : ∀ i : ι, A → W i) (C : ConvergenceSpace A)
    (hC : ∀ {X : Type u_A} [ConvergenceSpace X] (h : X → A),
      @IsContinuous X A _ C h ↔ ∀ i : ι, IsContinuous (g i ∘ h)) :
    C = induced g := by
  have hid₁ : @IsContinuous A A C (induced g) id :=
    (@isContinuous_induced_iff A C _ _ _ _ g id).mpr ((@hC A C id).mp (@IsContinuous.id A C))
  have hid₂ : @IsContinuous A A (induced g) C id :=
    (@hC A (induced g) id).mpr (isContinuous_induced_apply g)
  refine ext fun 𝔵 a ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Filter.map_id, id_eq] using hid₁ 𝔵 a h
  · simpa only [Filter.map_id, id_eq] using hid₂ 𝔵 a h

/-- Final (coinduced) `ConvergenceSpace` structure on $A$ with respect to an indexed family of
maps $g_i : W_i \to A$ ($i \in \iota$) from convergence spaces $W_i$: a filter $\mathfrak{x}$ on
$A$ converges to $a \in A$ if and only if $(\mathfrak{x}, a)$ converges in every convergence space
structure on $A$ making all maps $g_i$ continuous. -/
@[expose, instance_reducible]
def coinduced {A : Type*} {ι : Type*} {W : ι → Type*} [∀ i, ConvergenceSpace (W i)]
    (g : ∀ i : ι, W i → A) : ConvergenceSpace A where
  converges := {p : Filter A × A |
    ∀ (C : ConvergenceSpace A),
      (∀ i : ι, @IsContinuous (W i) A _ C (g i)) → @Converges A C p.1 p.2}
  pure_converges a := Set.mem_ofPred.mpr fun C _ ↦ @pure_converges A C a
  converges_of_le h₁ h₂ := Set.mem_ofPred.mpr fun C hC ↦
    @converges_of_le A C _ _ _ (Set.mem_ofPred.mp h₁ C hC) h₂
  sup_converges h₁ h₂ := Set.mem_ofPred.mpr fun C hC ↦
    @sup_converges A C _ _ _ (Set.mem_ofPred.mp h₁ C hC) (Set.mem_ofPred.mp h₂ C hC)

/-- Unfolding equation for `ConvergenceSpace.coinduced`. -/
lemma coinduced_def {A : Type*} {ι : Type*} {W : ι → Type*} [∀ i, ConvergenceSpace (W i)]
    (g : ∀ i : ι, W i → A) :
    coinduced g =
      { converges := {p : Filter A × A |
          ∀ (C : ConvergenceSpace A),
            (∀ i : ι, @IsContinuous (W i) A _ C (g i)) → @Converges A C p.1 p.2}
        pure_converges := fun a ↦ Set.mem_ofPred.mpr fun C _ ↦ @pure_converges A C a
        converges_of_le := fun h₁ h₂ ↦ Set.mem_ofPred.mpr fun C hC ↦
          @converges_of_le A C _ _ _ (Set.mem_ofPred.mp h₁ C hC) h₂
        sup_converges := fun h₁ h₂ ↦ Set.mem_ofPred.mpr fun C hC ↦
          @sup_converges A C _ _ _ (Set.mem_ofPred.mp h₁ C hC) (Set.mem_ofPred.mp h₂ C hC) } :=
  rfl

/-- Underlying convergence relation of `ConvergenceSpace.coinduced`. -/
lemma coinduced_converges {A : Type*} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] (g : ∀ i : ι, W i → A) :
    (coinduced g).converges = {p : Filter A × A |
      ∀ (C : ConvergenceSpace A),
        (∀ i : ι, @IsContinuous (W i) A _ C (g i)) → @Converges A C p.1 p.2} :=
  rfl

/- `grind norm` registers this unfolding in `grind`'s normalizer (`grind =` erases the
class-typed argument `coinduced g` to `_` during E-matching pattern extraction). -/
/-- A filter $\mathfrak{x}$ on $A$ converges to $a \in A$ with respect to
`ConvergenceSpace.coinduced` along $(g_i : W_i \to A)_{i \in \iota}$ if and only if
$(\mathfrak{x}, a)$ converges in every convergence space structure on $A$ making all maps $g_i$
continuous. -/
@[grind norm]
lemma converges_coinduced_iff {A : Type*} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] (g : ∀ i : ι, W i → A) (𝔵 : Filter A) (a : A) :
    @Converges A (coinduced g) 𝔵 a ↔
      ∀ (C : ConvergenceSpace A),
        (∀ i : ι, @IsContinuous (W i) A _ C (g i)) → @Converges A C 𝔵 a :=
  Iff.rfl

/-- For an indexed family of maps $g_i : W_i \to A$ ($i \in \iota$) from convergence spaces
$W_i$, each map $g_i$ is continuous from $W_i$ to $A$ equipped with
`ConvergenceSpace.coinduced`. -/
lemma isContinuous_coinduced_apply {A : Type*} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] (g : ∀ i : ι, W i → A) (i : ι) :
    @IsContinuous (W i) A _ (coinduced g) (g i) :=
  fun 𝔴 w h𝔴 _ hC ↦ hC i 𝔴 w h𝔴

/-- Universal property of `ConvergenceSpace.coinduced`: for an indexed family of maps
$g_i : W_i \to A$ ($i \in \iota$) from convergence spaces $W_i$, a map $h : A \to Y$ from $A$
equipped with `ConvergenceSpace.coinduced` into a convergence space $Y$ satisfies
`ConvergenceSpace.IsContinuous` if and only if $h \circ g_i : W_i \to Y$ is continuous for every
$i \in \iota$. -/
lemma isContinuous_coinduced_iff {A : Type*} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] (g : ∀ i : ι, W i → A) (h : A → Y) :
    @IsContinuous A Y (coinduced g) _ h ↔ ∀ i : ι, IsContinuous (h ∘ g i) := by
  refine ⟨fun hh i 𝔴 w h𝔴 ↦ ?_, fun hh 𝔵 a h𝔵 ↦ ?_⟩
  · rw [← Filter.map_map]
    exact hh (Filter.map (g i) 𝔴) (g i w) (isContinuous_coinduced_apply g i 𝔴 w h𝔴)
  · let C : ConvergenceSpace A := induced (fun _ : PUnit.{1} ↦ h)
    have hC : ∀ i : ι, @IsContinuous (W i) A _ C (g i) := by
      intro i
      rw [isContinuous_induced_iff]
      intro _
      exact hh i
    exact Set.mem_ofPred.mp h𝔵 C hC PUnit.unit

/-- Uniqueness of `ConvergenceSpace.coinduced` from its universal property: if a convergence space
structure $C$ on $A$ satisfies that for every convergence space $Y$ in the same universe as $A$ and
every map $h : A \to Y$, $h$ is continuous out of $(A, C)$ if and only if $h \circ g_i : W_i \to Y$
is continuous for every $i \in \iota$, then $C$ equals `ConvergenceSpace.coinduced` along $g$. -/
lemma eq_coinduced_of_isContinuous_iff.{u_A} {A : Type u_A} {ι : Type*} {W : ι → Type*}
    [∀ i, ConvergenceSpace (W i)] (g : ∀ i : ι, W i → A) (C : ConvergenceSpace A)
    (hC : ∀ {Y : Type u_A} [ConvergenceSpace Y] (h : A → Y),
      @IsContinuous A Y C _ h ↔ ∀ i : ι, IsContinuous (h ∘ g i)) :
    C = coinduced g := by
  have hid₁ : @IsContinuous A A C (coinduced g) id :=
    (@hC A (coinduced g) id).mpr (isContinuous_coinduced_apply g)
  have hid₂ : @IsContinuous A A (coinduced g) C id :=
    (@isContinuous_coinduced_iff A C _ _ _ _ g id).mpr ((@hC A C id).mp (@IsContinuous.id A C))
  refine ext fun 𝔵 a ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Filter.map_id, id_eq] using hid₁ 𝔵 a h
  · simpa only [Filter.map_id, id_eq] using hid₂ 𝔵 a h

end ConvergenceSpace

end ConvergenceSpaces

section SeparationWitnesses

open scoped Topology

namespace ConvergenceSpace

/-- In $\mathbb{R}$ equipped with `ConvergenceSpace.ofTopologicalSpace`, the neighborhood filter
$\mathcal{N}(0)$ (`nhds`) converges (`ConvergenceSpace.Converges`) to $0$. -/
theorem converges_nhds_zero_real :
    @Converges ℝ (ofTopologicalSpace ℝ) (𝓝 (0 : ℝ)) 0 := by
  rw [converges_ofTopologicalSpace_iff]

/-- In $\mathbb{R}$ equipped with `ConvergenceSpace.ofTopologicalSpace`, the principal filter at
$1 \in \mathbb{R}$ (`pure`) does not satisfy `ConvergenceSpace.Converges` at $0 \in \mathbb{R}$. -/
theorem not_converges_pure_one_zero_real :
    ¬ @Converges ℝ (ofTopologicalSpace ℝ) (pure (1 : ℝ)) 0 := by
  rw [converges_ofTopologicalSpace_iff, pure_le_nhds_iff]
  exact one_ne_zero

/-- The non-constant affine map $x \mapsto 2x + 1$ on $\mathbb{R}$ satisfies
`ConvergenceSpace.IsContinuous` with respect to `ConvergenceSpace.ofTopologicalSpace`. -/
theorem isContinuous_affine_real :
    @IsContinuous ℝ ℝ (ofTopologicalSpace ℝ) (ofTopologicalSpace ℝ)
      (fun x : ℝ ↦ 2 * x + 1) := by
  rw [isContinuous_ofTopologicalSpace_iff]
  fun_prop

/-- The indicator step function on $\mathbb{R}$ taking $0$ to $1$ and every $x \neq 0$ to $0$ does
not satisfy `ConvergenceSpace.IsContinuous` with respect to
`ConvergenceSpace.ofTopologicalSpace`. -/
theorem not_isContinuous_ite_eq_zero_real :
    ¬ @IsContinuous ℝ ℝ (ofTopologicalSpace ℝ) (ofTopologicalSpace ℝ)
      (fun x : ℝ ↦ if x = 0 then 1 else 0) := by
  rw [isContinuous_ofTopologicalSpace_iff]
  intro hcont
  have hclosed : IsClosed ((fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) ⁻¹' {0}) :=
    isClosed_singleton.preimage hcont
  have hpre : (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) ⁻¹' {0} = {(0 : ℝ)}ᶜ := by
    ext x
    simp [one_ne_zero]
  rw [hpre, isClosed_compl_iff] at hclosed
  exact not_isOpen_singleton (0 : ℝ) hclosed

/-- There exists a map $g : \mathbb{R} \to \mathbb{R}$ that does not satisfy
`ConvergenceSpace.IsContinuous` with respect to `ConvergenceSpace.ofTopologicalSpace`. -/
theorem exists_not_isContinuous_ofTopologicalSpace_real :
    ∃ g : ℝ → ℝ,
      ¬ @IsContinuous ℝ ℝ (ofTopologicalSpace ℝ) (ofTopologicalSpace ℝ) g :=
  ⟨fun x : ℝ ↦ if x = 0 then 1 else 0, not_isContinuous_ite_eq_zero_real⟩

end ConvergenceSpace

end SeparationWitnesses

end PaperLib
