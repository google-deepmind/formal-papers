module

public import PaperLib.Topology.TopologicalSpace.BishopSpace.SetoidTopology

/-!
# Induced, Relative, Product, and Pointwise Exponential Bishop Spaces

This module develops standard constructions on Bishop topologies and Bishop spaces:
general pullback lifting of inductive Bishop closures, induced and relative Bishop
topologies and spaces, binary products of Bishop topologies and spaces with universal
morphisms and product isomorphisms, and pointwise exponential Bishop topologies and spaces.

## Main declarations

- `PaperLib.Topology.BishopTopology.bishopClosure_iUnion_pullback_eq`,
  `PaperLib.Topology.BishopTopology.bishopClosure_pullback_eq`: general pullback lifting of
  closures.
- `PaperLib.Topology.BishopTopology.induced`, `PaperLib.Topology.BishopTopology.induced_def`,
  `PaperLib.Topology.BishopTopology.comp_mem_induced`,
  `PaperLib.Topology.BishopTopology.induced_le_iff`,
  `PaperLib.Topology.BishopTopology.induced_mono`,
  `PaperLib.Topology.BishopTopology.induced_bishopClosure`,
  `PaperLib.Topology.BishopTopology.induced_id`, `PaperLib.Topology.BishopTopology.induced_comp`,
  `PaperLib.Topology.BishopSpace.induced`, `PaperLib.Topology.BishopSpace.inducedHom`,
  `PaperLib.Topology.BishopHom.toInduced_iff`, `PaperLib.Topology.BishopHom.toInduced`,
  `PaperLib.Topology.BishopSpace.relative`,
  `PaperLib.Topology.BishopSpace.relative_topology_bishopClosure`,
  `PaperLib.Topology.BishopSpace.relativeEmbHom`,
  `PaperLib.Topology.BishopSpace.relative_topology_le_iff`: induced and relative Bishop topologies
  and spaces.
- `PaperLib.Topology.BishopTopology.prod`, `PaperLib.Topology.BishopTopology.prod_def`,
  `PaperLib.Topology.BishopTopology.comp_fst_mem_prod`,
  `PaperLib.Topology.BishopTopology.comp_snd_mem_prod`,
  `PaperLib.Topology.BishopTopology.prod_le_iff`, `PaperLib.Topology.BishopTopology.prod_mono`,
  `PaperLib.Topology.BishopTopology.prod_bishopClosure`, `PaperLib.Topology.BishopSpace.prod`,
  `PaperLib.Topology.BishopSpace.fstHom`, `PaperLib.Topology.BishopSpace.sndHom`,
  `PaperLib.Topology.BishopSpace.prodMk_isHom_iff`, `PaperLib.Topology.BishopSpace.prodMkHom`,
  `PaperLib.Topology.BishopSpace.prodMapHom`, `PaperLib.Topology.BishopIso.prod`: product Bishop
  topologies, spaces, and isomorphisms.
- `PaperLib.Topology.BishopHom.evalAt`, `PaperLib.Topology.BishopHom.evalReal`,
  `PaperLib.Topology.BishopHom.evalReal_eq_comp_eval`, `PaperLib.Topology.BishopTopology.exp`,
  `PaperLib.Topology.BishopTopology.exp_def`, `PaperLib.Topology.BishopTopology.evalReal_mem_exp`,
  `PaperLib.Topology.BishopTopology.exp_le_iff`,
  `PaperLib.Topology.BishopTopology.exp_bishopClosure`, `PaperLib.Topology.BishopSpace.exp`,
  `PaperLib.Topology.BishopSpace.evalAtHom`: pointwise exponential Bishop topologies and spaces.
- `PaperLib.Topology.BishopFun.realAdd`, `PaperLib.Topology.BishopTopology.realAdd_mem_prod`,
  `PaperLib.Topology.BishopSpace.evalAtHom_real_id_zero`,
  `PaperLib.Topology.BishopSpace.relative_real_nonneg_id_mem`: concrete non-degenerate witnesses.

## References

* Iosif Petrakis, *Direct spectra of Bishop spaces and their limits*, arXiv:1907.03273 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Topology

universe u v w t

/-! ### General Pullback Lifting of Bishop Closures -/

namespace BishopTopology

/-- General pullback lifting for inductive Bishop closures: closing the pullbacks along `h i` of
the closures `bishopClosure (G₀ i)` yields the same Bishop topology on `X` as closing the
pullbacks of the subbases `G₀ i` directly. -/
theorem bishopClosure_iUnion_pullback_eq {X : BishopSet.{u}} {ι : Sort w}
    {Y : ι → BishopSet.{v}} (h : ∀ i, BishopFun X (Y i))
    (G₀ : ∀ i, Set (BishopFun (Y i) BishopSet.real)) :
    bishopClosure {f | ∃ i, ∃ g ∈ bishopClosure (G₀ i), f = g.comp (h i)} =
      bishopClosure {f | ∃ i, ∃ g₀ ∈ G₀ i, f = g₀.comp (h i)} := by
  refine le_antisymm (bishopClosure_le_iff.mpr ?_) (bishopClosure_mono ?_)
  · rintro _ ⟨i, g, hg, rfl⟩
    exact (bishopHom_vee_lifting
      ⟨X, bishopClosure {f | ∃ j, ∃ g₀ ∈ G₀ j, f = g₀.comp (h j)}⟩
      (G₀ i) (h i)).mpr (fun g₀ hg₀ ↦ mem_bishopClosure_of_mem ⟨i, g₀, hg₀, rfl⟩) g hg
  · rintro _ ⟨i, g₀, hg₀, rfl⟩
    exact ⟨i, g₀, mem_bishopClosure_of_mem hg₀, rfl⟩

/-- Single-map specialization of `bishopClosure_iUnion_pullback_eq`: closing pullbacks along
`h : BishopFun X Y` of `bishopClosure G₀` coincides with closing pullbacks of `G₀`. -/
theorem bishopClosure_pullback_eq {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (h : BishopFun X Y) (G₀ : Set (BishopFun Y BishopSet.real)) :
    bishopClosure {f | ∃ g ∈ bishopClosure G₀, f = g.comp h} =
      bishopClosure {f | ∃ g₀ ∈ G₀, f = g₀.comp h} := by
  have hS : {f | ∃ g ∈ bishopClosure G₀, f = g.comp h} =
      {f | ∃ _ : Unit, ∃ g ∈ bishopClosure G₀, f = g.comp h} := by
    ext f; simp
  have hS₀ : {f | ∃ g₀ ∈ G₀, f = g₀.comp h} =
      {f | ∃ _ : Unit, ∃ g₀ ∈ G₀, f = g₀.comp h} := by
    ext f; simp
  rw [hS, hS₀]
  exact bishopClosure_iUnion_pullback_eq (fun _ : Unit ↦ h) (fun _ : Unit ↦ G₀)

end BishopTopology

/-! ### Induced and Relative Bishop Topologies and Spaces -/

namespace BishopTopology

/-- The *induced* (pullback) Bishop topology on `X` along `h : BishopFun X Y` from `G`. -/
@[expose] def induced {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (h : BishopFun X Y) (G : BishopTopology Y) : BishopTopology X :=
  bishopClosure {f | ∃ g ∈ G, f = g.comp h}

/-- Definitional unfolding of `BishopTopology.induced`. -/
lemma induced_def {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (h : BishopFun X Y) (G : BishopTopology Y) :
    G.induced h = bishopClosure {f | ∃ g ∈ G, f = g.comp h} := rfl

/-- Pulling back any `g ∈ G` along `h` yields a function in `G.induced h`. -/
theorem comp_mem_induced {X : BishopSet.{u}} {Y : BishopSet.{v}}
    {h : BishopFun X Y} {G : BishopTopology Y} {g : BishopFun Y BishopSet.real}
    (hg : g ∈ G) : g.comp h ∈ G.induced h :=
  mem_bishopClosure_of_mem ⟨g, hg, rfl⟩

/-- `G.induced h` is the coarsest Bishop topology on `X` containing all pullbacks `g.comp h`
for `g ∈ G`. -/
theorem induced_le_iff {X : BishopSet.{u}} {Y : BishopSet.{v}}
    {h : BishopFun X Y} {G : BishopTopology Y} {F : BishopTopology X} :
    G.induced h ≤ F ↔ ∀ g ∈ G, g.comp h ∈ F :=
  bishopClosure_le_iff.trans
    ⟨fun hF g hg ↦ hF ⟨g, hg, rfl⟩, fun hF _ ⟨g, hg, heq⟩ ↦ heq ▸ hF g hg⟩

/-- Monotonicity of `BishopTopology.induced` with respect to topology inclusion. -/
theorem induced_mono {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (h : BishopFun X Y) {G₁ G₂ : BishopTopology Y} (hG : G₁ ≤ G₂) :
    G₁.induced h ≤ G₂.induced h :=
  induced_le_iff.mpr fun _ hg ↦ comp_mem_induced (hG hg)

/-- Induced Bishop topology of an inductive closure equals the closure of the pulled-back
subbase. -/
theorem induced_bishopClosure {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (h : BishopFun X Y) (G₀ : Set (BishopFun Y BishopSet.real)) :
    (bishopClosure G₀).induced h = bishopClosure {f | ∃ g₀ ∈ G₀, f = g₀.comp h} :=
  bishopClosure_pullback_eq h G₀

/-- Pulling back along the identity Bishop function leaves a Bishop topology unchanged. -/
@[simp] theorem induced_id {X : BishopSet.{u}} (F : BishopTopology X) :
    F.induced (BishopFun.id X) = F :=
  le_antisymm (induced_le_iff.mpr fun g hg ↦ by simpa using hg)
    fun g hg ↦ (BishopFun.comp_id g) ▸ comp_mem_induced hg

/-- Functoriality of `BishopTopology.induced` under composition of Bishop functions. -/
@[simp] theorem induced_comp {X : BishopSet.{u}} {Y : BishopSet.{v}} {Z : BishopSet.{w}}
    (k : BishopFun Y Z) (h : BishopFun X Y) (H : BishopTopology Z) :
    (H.induced k).induced h = H.induced (k.comp h) := by
  refine le_antisymm (induced_le_iff.mpr fun g hg ↦ ?_) (induced_le_iff.mpr fun l hl ↦ ?_)
  · exact (bishopHom_vee_lifting ⟨X, H.induced (k.comp h)⟩
      {f | ∃ l ∈ H, f = l.comp k} h).mpr
      (fun _ ⟨l, hl, heq⟩ ↦ heq ▸ (BishopFun.comp_assoc l k h).symm ▸ comp_mem_induced hl)
      g hg
  · exact (BishopFun.comp_assoc l k h).symm ▸ comp_mem_induced (comp_mem_induced hl)

end BishopTopology

namespace BishopSpace

/-- The *induced Bishop space* on `X` along `h : BishopFun X F.set`. -/
@[expose, reducible] def induced (F : BishopSpace.{v}) {X : BishopSet.{u}} (h : BishopFun X F.set) :
    BishopSpace.{u} :=
  ⟨X, F.topology.induced h⟩

/-- Underlying Bishop set of `F.induced h`. -/
@[simp] lemma induced_set (F : BishopSpace.{v}) {X : BishopSet.{u}} (h : BishopFun X F.set) :
    (F.induced h).set = X := rfl

/-- Underlying Bishop topology of `F.induced h`. -/
@[simp] lemma induced_topology (F : BishopSpace.{v}) {X : BishopSet.{u}}
    (h : BishopFun X F.set) : (F.induced h).topology = F.topology.induced h := rfl

/-- The canonical Bishop morphism from `F.induced h` to `F` with underlying map `h`. -/
@[expose] def inducedHom (F : BishopSpace.{v}) {X : BishopSet.{u}} (h : BishopFun X F.set) :
    BishopHom (F.induced h) F :=
  ⟨h, fun _ hg ↦ BishopTopology.comp_mem_induced hg⟩

/-- Underlying Bishop function of `BishopSpace.inducedHom`. -/
@[simp] lemma inducedHom_toFun (F : BishopSpace.{v}) {X : BishopSet.{u}}
    (h : BishopFun X F.set) : (F.inducedHom h).toFun = h := rfl

/-- Evaluation of `BishopSpace.inducedHom`. -/
@[simp] lemma inducedHom_apply (F : BishopSpace.{v}) {X : BishopSet.{u}}
    (h : BishopFun X F.set) (x : X) : F.inducedHom h x = h x := rfl

end BishopSpace

namespace BishopHom

/-- Universal property of the induced Bishop space: a Bishop function `u : BishopFun H.set X`
induces a Bishop morphism `BishopHom H (F.induced h)` iff `h.comp u` pulls `F.topology` into
`H.topology`. -/
theorem toInduced_iff {H : BishopSpace.{w}} {F : BishopSpace.{v}} {X : BishopSet.{u}}
    {h : BishopFun X F.set} (u : BishopFun H.set X) :
    (∀ f ∈ (F.induced h).topology, f.comp u ∈ H.topology) ↔
      (∀ g ∈ F.topology, g.comp (h.comp u) ∈ H.topology) := by
  rw [BishopSpace.induced_topology, BishopTopology.induced_def]
  refine (bishopHom_vee_lifting H {f | ∃ g ∈ F.topology, f = g.comp h} u).trans ?_
  exact ⟨fun hf g hg ↦ (BishopFun.comp_assoc g h u) ▸ hf (g.comp h) ⟨g, hg, rfl⟩,
    fun hg _ ⟨g, hgf, heq⟩ ↦ heq ▸ (BishopFun.comp_assoc g h u).symm ▸ hg g hgf⟩

/-- Package a Bishop function `u : BishopFun H.set X` whose composite `h.comp u` pulls back
`F.topology` into `H.topology` as a Bishop morphism `BishopHom H (F.induced h)`. -/
@[expose] def toInduced {H : BishopSpace.{w}} {F : BishopSpace.{v}} {X : BishopSet.{u}}
    {h : BishopFun X F.set} (u : BishopFun H.set X)
    (hu : ∀ g ∈ F.topology, g.comp (h.comp u) ∈ H.topology) :
    BishopHom H (F.induced h) :=
  ⟨u, (toInduced_iff u).mpr hu⟩

/-- Underlying Bishop function of `BishopHom.toInduced`. -/
@[simp] lemma toInduced_toFun {H : BishopSpace.{w}} {F : BishopSpace.{v}} {X : BishopSet.{u}}
    {h : BishopFun X F.set} (u : BishopFun H.set X)
    (hu : ∀ g ∈ F.topology, g.comp (h.comp u) ∈ H.topology) :
    (toInduced u hu).toFun = u := rfl

/-- Evaluation of `BishopHom.toInduced`. -/
@[simp] lemma toInduced_apply {H : BishopSpace.{w}} {F : BishopSpace.{v}}
    {X : BishopSet.{u}} {h : BishopFun X F.set} (u : BishopFun H.set X)
    (hu : ∀ g ∈ F.topology, g.comp (h.comp u) ∈ H.topology) (z : H.set) :
    toInduced u hu z = u z := rfl

end BishopHom

namespace BishopSpace

/-- The *relative Bishop space* on a Bishop subset `A` of `F.set`, induced along `A.emb`. -/
@[expose, reducible] def relative (F : BishopSpace.{u}) (A : BishopSubset.{v, u} F.set) :
    BishopSpace.{v} :=
  F.induced A.emb

/-- Underlying Bishop set of `F.relative A`. -/
@[simp] lemma relative_set (F : BishopSpace.{u}) (A : BishopSubset.{v, u} F.set) :
    (F.relative A).set = A.carrier := rfl

/-- Underlying Bishop topology of `F.relative A`. -/
@[simp] lemma relative_topology (F : BishopSpace.{u}) (A : BishopSubset.{v, u} F.set) :
    (F.relative A).topology = F.topology.induced A.emb := rfl

/-- Relative Bishop topology of a closure `bishopClosure F₀` on `X` equals the closure of the
restrictions `f₀.comp A.emb`. -/
theorem relative_topology_bishopClosure (X : BishopSet.{u})
    (F₀ : Set (BishopFun X BishopSet.real)) (A : BishopSubset.{v, u} X) :
    ((⟨X, BishopTopology.bishopClosure F₀⟩ : BishopSpace.{u}).relative A).topology =
      BishopTopology.bishopClosure {f | ∃ f₀ ∈ F₀, f = f₀.comp A.emb} :=
  BishopTopology.induced_bishopClosure A.emb F₀

/-- The canonical embedding morphism from the relative Bishop space `F.relative A` to `F`. -/
@[expose] def relativeEmbHom (F : BishopSpace.{u}) (A : BishopSubset.{v, u} F.set) :
    BishopHom (F.relative A) F :=
  F.inducedHom A.emb

/-- Underlying Bishop function of `BishopSpace.relativeEmbHom`. -/
@[simp] lemma relativeEmbHom_toFun (F : BishopSpace.{u}) (A : BishopSubset.{v, u} F.set) :
    (F.relativeEmbHom A).toFun = A.emb := rfl

/-- Evaluation of `BishopSpace.relativeEmbHom`. -/
@[simp] lemma relativeEmbHom_apply (F : BishopSpace.{u})
    (A : BishopSubset.{v, u} F.set) (a : A.carrier) :
    F.relativeEmbHom A a = A.emb a := rfl

/-- The relative topology `(F.relative A).topology` is the coarsest Bishop topology on
`A.carrier` making `A.emb` a Bishop morphism into `F`. -/
theorem relative_topology_le_iff (F : BishopSpace.{u}) (A : BishopSubset.{v, u} F.set)
    (T : BishopTopology A.carrier) :
    (F.relative A).topology ≤ T ↔ ∀ f ∈ F.topology, f.comp A.emb ∈ T :=
  BishopTopology.induced_le_iff

end BishopSpace

/-! ### Product Bishop Topologies and Product Bishop Spaces -/

namespace BishopTopology

/-- The *product Bishop topology* on `X.prod Y` generated by pullbacks along `fst` and `snd`. -/
@[expose] def prod {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (F : BishopTopology X) (G : BishopTopology Y) : BishopTopology (X.prod Y) :=
  bishopClosure
    ({f | ∃ u ∈ F, f = u.comp (BishopFun.fst X Y)} ∪
      {f | ∃ v ∈ G, f = v.comp (BishopFun.snd X Y)})

/-- Definitional unfolding of `BishopTopology.prod`. -/
lemma prod_def {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (F : BishopTopology X) (G : BishopTopology Y) :
    F.prod G = bishopClosure
      ({f | ∃ u ∈ F, f = u.comp (BishopFun.fst X Y)} ∪
        {f | ∃ v ∈ G, f = v.comp (BishopFun.snd X Y)}) := rfl

/-- Pulling back `u ∈ F` along the first projection belongs to `F.prod G`. -/
theorem comp_fst_mem_prod {X : BishopSet.{u}} {Y : BishopSet.{v}}
    {F : BishopTopology X} (G : BishopTopology Y)
    {u : BishopFun X BishopSet.real} (hu : u ∈ F) :
    u.comp (BishopFun.fst X Y) ∈ F.prod G :=
  mem_bishopClosure_of_mem (Or.inl ⟨u, hu, rfl⟩)

/-- Pulling back `v ∈ G` along the second projection belongs to `F.prod G`. -/
theorem comp_snd_mem_prod {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (F : BishopTopology X) {G : BishopTopology Y}
    {v : BishopFun Y BishopSet.real} (hv : v ∈ G) :
    v.comp (BishopFun.snd X Y) ∈ F.prod G :=
  mem_bishopClosure_of_mem (Or.inr ⟨v, hv, rfl⟩)

/-- `F.prod G` is the coarsest Bishop topology on `X.prod Y` making both projections pull back
`F` and `G` into it. -/
theorem prod_le_iff {X : BishopSet.{u}} {Y : BishopSet.{v}}
    {F : BishopTopology X} {G : BishopTopology Y} {H : BishopTopology (X.prod Y)} :
    F.prod G ≤ H ↔
      (∀ u ∈ F, u.comp (BishopFun.fst X Y) ∈ H) ∧
        (∀ v ∈ G, v.comp (BishopFun.snd X Y) ∈ H) := by
  refine bishopClosure_le_iff.trans ⟨fun h ↦
    ⟨fun u hu ↦ h (Or.inl ⟨u, hu, rfl⟩), fun v hv ↦ h (Or.inr ⟨v, hv, rfl⟩)⟩,
    fun ⟨hF, hG⟩ _ hf ↦ ?_⟩
  rcases hf with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
  · exact hF u hu
  · exact hG v hv

/-- Monotonicity of `BishopTopology.prod` in both arguments. -/
theorem prod_mono {X : BishopSet.{u}} {Y : BishopSet.{v}}
    {F₁ F₂ : BishopTopology X} {G₁ G₂ : BishopTopology Y}
    (hF : F₁ ≤ F₂) (hG : G₁ ≤ G₂) : F₁.prod G₁ ≤ F₂.prod G₂ :=
  prod_le_iff.mpr ⟨fun _ hu ↦ comp_fst_mem_prod G₂ (hF hu),
    fun _ hv ↦ comp_snd_mem_prod F₂ (hG hv)⟩

/-- Subbase lifting for the product of two inductive Bishop closures. -/
theorem prod_bishopClosure {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (F₀ : Set (BishopFun X BishopSet.real)) (G₀ : Set (BishopFun Y BishopSet.real)) :
    (bishopClosure F₀).prod (bishopClosure G₀) = bishopClosure
      ({f | ∃ u ∈ F₀, f = u.comp (BishopFun.fst X Y)} ∪
        {f | ∃ v ∈ G₀, f = v.comp (BishopFun.snd X Y)}) := by
  let S₀ : Set (BishopFun (X.prod Y) BishopSet.real) :=
    {f | ∃ u ∈ F₀, f = u.comp (BishopFun.fst X Y)} ∪
      {f | ∃ v ∈ G₀, f = v.comp (BishopFun.snd X Y)}
  refine le_antisymm (prod_le_iff.mpr ⟨?_, ?_⟩) (bishopClosure_le_iff.mpr ?_)
  · exact (bishopHom_vee_lifting ⟨X.prod Y, bishopClosure S₀⟩ F₀ (BishopFun.fst X Y)).mpr
      fun u₀ hu₀ ↦ mem_bishopClosure_of_mem (Or.inl ⟨u₀, hu₀, rfl⟩)
  · exact (bishopHom_vee_lifting ⟨X.prod Y, bishopClosure S₀⟩ G₀ (BishopFun.snd X Y)).mpr
      fun v₀ hv₀ ↦ mem_bishopClosure_of_mem (Or.inr ⟨v₀, hv₀, rfl⟩)
  · rintro _ (⟨u₀, hu₀, rfl⟩ | ⟨v₀, hv₀, rfl⟩)
    · exact comp_fst_mem_prod _ (mem_bishopClosure_of_mem hu₀)
    · exact comp_snd_mem_prod _ (mem_bishopClosure_of_mem hv₀)

end BishopTopology

namespace BishopSpace

/-- The *product Bishop space* `F.prod G` on `F.set.prod G.set`. -/
@[expose, reducible] def prod (F : BishopSpace.{u}) (G : BishopSpace.{v}) : BishopSpace.{max u v} :=
  ⟨F.set.prod G.set, F.topology.prod G.topology⟩

/-- Underlying Bishop set of `F.prod G`. -/
@[simp] lemma prod_set (F : BishopSpace.{u}) (G : BishopSpace.{v}) :
    (F.prod G).set = F.set.prod G.set := rfl

/-- Underlying Bishop topology of `F.prod G`. -/
@[simp] lemma prod_topology (F : BishopSpace.{u}) (G : BishopSpace.{v}) :
    (F.prod G).topology = F.topology.prod G.topology := rfl

/-- First projection Bishop morphism from `F.prod G` to `F`. -/
@[expose] def fstHom (F : BishopSpace.{u}) (G : BishopSpace.{v}) : BishopHom (F.prod G) F :=
  ⟨BishopFun.fst F.set G.set, fun _ hu ↦ BishopTopology.comp_fst_mem_prod G.topology hu⟩

/-- Underlying Bishop function of `BishopSpace.fstHom`. -/
@[simp] lemma fstHom_toFun (F : BishopSpace.{u}) (G : BishopSpace.{v}) :
    (F.fstHom G).toFun = BishopFun.fst F.set G.set := rfl

/-- Evaluation of `BishopSpace.fstHom`. -/
@[simp] lemma fstHom_apply (F : BishopSpace.{u}) (G : BishopSpace.{v})
    (p : F.set.prod G.set) : F.fstHom G p = p.1 := rfl

/-- Second projection Bishop morphism from `F.prod G` to `G`. -/
@[expose] def sndHom (F : BishopSpace.{u}) (G : BishopSpace.{v}) : BishopHom (F.prod G) G :=
  ⟨BishopFun.snd F.set G.set, fun _ hv ↦ BishopTopology.comp_snd_mem_prod F.topology hv⟩

/-- Underlying Bishop function of `BishopSpace.sndHom`. -/
@[simp] lemma sndHom_toFun (F : BishopSpace.{u}) (G : BishopSpace.{v}) :
    (F.sndHom G).toFun = BishopFun.snd F.set G.set := rfl

/-- Evaluation of `BishopSpace.sndHom`. -/
@[simp] lemma sndHom_apply (F : BishopSpace.{u}) (G : BishopSpace.{v})
    (p : F.set.prod G.set) : F.sndHom G p = p.2 := rfl

/-- Universal property of the product Bishop space: pairing `u.prodMk v` pulls `(F.prod G).topology`
back into `H.topology` iff `u` and `v` pull `F.topology` and `G.topology` back into `H.topology`.
-/
theorem prodMk_isHom_iff {H : BishopSpace.{w}} {F : BishopSpace.{u}} {G : BishopSpace.{v}}
    (u : BishopFun H.set F.set) (v : BishopFun H.set G.set) :
    (∀ h ∈ (F.prod G).topology, h.comp (u.prodMk v) ∈ H.topology) ↔
      (∀ f ∈ F.topology, f.comp u ∈ H.topology) ∧
        (∀ g ∈ G.topology, g.comp v ∈ H.topology) := by
  rw [prod_topology, BishopTopology.prod_def]
  refine (bishopHom_vee_lifting H _ (u.prodMk v)).trans ?_
  have hfst : ∀ f : BishopFun F.set BishopSet.real,
      (f.comp (BishopFun.fst F.set G.set)).comp (u.prodMk v) = f.comp u :=
    fun f ↦ BishopFun.ext fun _ ↦ rfl
  have hsnd : ∀ g : BishopFun G.set BishopSet.real,
      (g.comp (BishopFun.snd F.set G.set)).comp (u.prodMk v) = g.comp v :=
    fun g ↦ BishopFun.ext fun _ ↦ rfl
  refine ⟨fun h ↦ ⟨fun f hf ↦ ?_, fun g hg ↦ ?_⟩, fun ⟨hu, hv⟩ _ hk ↦ ?_⟩
  · exact hfst f ▸ h _ (Or.inl ⟨f, hf, rfl⟩)
  · exact hsnd g ▸ h _ (Or.inr ⟨g, hg, rfl⟩)
  · rcases hk with ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩
    · exact (hfst f).symm ▸ hu f hf
    · exact (hsnd g).symm ▸ hv g hg

/-- Pairing of two Bishop morphisms `u : BishopHom H F` and `v : BishopHom H G` into `F.prod G`.
-/
@[expose] def prodMkHom {H : BishopSpace.{w}} {F : BishopSpace.{u}} {G : BishopSpace.{v}}
    (u : BishopHom H F) (v : BishopHom H G) : BishopHom H (F.prod G) :=
  ⟨u.toFun.prodMk v.toFun,
    (prodMk_isHom_iff u.toFun v.toFun).mpr
      ⟨fun _ hf ↦ u.pullback_mem hf, fun _ hg ↦ v.pullback_mem hg⟩⟩

/-- Underlying Bishop function of `BishopSpace.prodMkHom`. -/
@[simp] lemma prodMkHom_toFun {H : BishopSpace.{w}} {F : BishopSpace.{u}} {G : BishopSpace.{v}}
    (u : BishopHom H F) (v : BishopHom H G) :
    (prodMkHom u v).toFun = u.toFun.prodMk v.toFun := rfl

/-- Evaluation of `BishopSpace.prodMkHom`. -/
@[simp] lemma prodMkHom_apply {H : BishopSpace.{w}} {F : BishopSpace.{u}}
    {G : BishopSpace.{v}} (u : BishopHom H F) (v : BishopHom H G) (z : H.set) :
    prodMkHom u v z = (u z, v z) := rfl

/-- Composing `prodMkHom u v` with `fstHom` recovers `u`. -/
@[simp] lemma fstHom_comp_prodMkHom {H : BishopSpace.{w}} {F : BishopSpace.{u}}
    {G : BishopSpace.{v}} (u : BishopHom H F) (v : BishopHom H G) :
    (F.fstHom G).comp (prodMkHom u v) = u :=
  BishopHom.ext fun _ ↦ rfl

/-- Composing `prodMkHom u v` with `sndHom` recovers `v`. -/
@[simp] lemma sndHom_comp_prodMkHom {H : BishopSpace.{w}} {F : BishopSpace.{u}}
    {G : BishopSpace.{v}} (u : BishopHom H F) (v : BishopHom H G) :
    (F.sndHom G).comp (prodMkHom u v) = v :=
  BishopHom.ext fun _ ↦ rfl

/-- Product of two Bishop morphisms `u : BishopHom F₁ G₁` and `v : BishopHom F₂ G₂`. -/
@[expose] def prodMapHom {F₁ : BishopSpace.{u}} {G₁ : BishopSpace.{v}}
    {F₂ : BishopSpace.{w}} {G₂ : BishopSpace.{t}}
    (u : BishopHom F₁ G₁) (v : BishopHom F₂ G₂) :
    BishopHom (F₁.prod F₂) (G₁.prod G₂) :=
  prodMkHom (u.comp (F₁.fstHom F₂)) (v.comp (F₁.sndHom F₂))

/-- Underlying Bishop function of `BishopSpace.prodMapHom`. -/
@[simp] lemma prodMapHom_toFun {F₁ : BishopSpace.{u}} {G₁ : BishopSpace.{v}}
    {F₂ : BishopSpace.{w}} {G₂ : BishopSpace.{t}}
    (u : BishopHom F₁ G₁) (v : BishopHom F₂ G₂) :
    (prodMapHom u v).toFun = u.toFun.prodMap v.toFun := rfl

/-- Evaluation of `BishopSpace.prodMapHom`. -/
@[simp] lemma prodMapHom_apply {F₁ : BishopSpace.{u}} {G₁ : BishopSpace.{v}}
    {F₂ : BishopSpace.{w}} {G₂ : BishopSpace.{t}}
    (u : BishopHom F₁ G₁) (v : BishopHom F₂ G₂) (p : F₁.set.prod F₂.set) :
    prodMapHom u v p = (u p.1, v p.2) := rfl

end BishopSpace

namespace BishopIso

/-- Product of two Bishop isomorphisms `e₁ : BishopIso F₁ G₁` and `e₂ : BishopIso F₂ G₂`. -/
@[expose] def prod {F₁ : BishopSpace.{u}} {G₁ : BishopSpace.{v}}
    {F₂ : BishopSpace.{w}} {G₂ : BishopSpace.{t}}
    (e₁ : BishopIso F₁ G₁) (e₂ : BishopIso F₂ G₂) :
    BishopIso (F₁.prod F₂) (G₁.prod G₂) where
  toHom := BishopSpace.prodMapHom e₁.toHom e₂.toHom
  invHom := BishopSpace.prodMapHom e₁.invHom e₂.invHom
  left_inv p := ⟨e₁.left_inv p.1, e₂.left_inv p.2⟩
  right_inv q := ⟨e₁.right_inv q.1, e₂.right_inv q.2⟩

/-- Forward morphism of `BishopIso.prod`. -/
@[simp] lemma prod_toHom {F₁ : BishopSpace.{u}} {G₁ : BishopSpace.{v}}
    {F₂ : BishopSpace.{w}} {G₂ : BishopSpace.{t}}
    (e₁ : BishopIso F₁ G₁) (e₂ : BishopIso F₂ G₂) :
    (e₁.prod e₂).toHom = BishopSpace.prodMapHom e₁.toHom e₂.toHom := rfl

/-- Inverse morphism of `BishopIso.prod`. -/
@[simp] lemma prod_invHom {F₁ : BishopSpace.{u}} {G₁ : BishopSpace.{v}}
    {F₂ : BishopSpace.{w}} {G₂ : BishopSpace.{t}}
    (e₁ : BishopIso F₁ G₁) (e₂ : BishopIso F₂ G₂) :
    (e₁.prod e₂).invHom = BishopSpace.prodMapHom e₁.invHom e₂.invHom := rfl

end BishopIso

/-! ### Pointwise Exponential Bishop Topologies and Spaces -/

namespace BishopHom

/-- Evaluation Bishop function at `x : F.set` mapping `h : spaceSet F G` to `h x : G.set`. -/
@[expose] def evalAt (F : BishopSpace.{u}) (G : BishopSpace.{v}) (x : F.set) :
    BishopFun (spaceSet F G) G.set :=
  ⟨fun h ↦ h x, fun _ _ hh ↦ hh x⟩

/-- Evaluation of `BishopHom.evalAt`. -/
@[simp] lemma evalAt_apply (F : BishopSpace.{u}) (G : BishopSpace.{v})
    (x : F.set) (h : spaceSet F G) : evalAt F G x h = h x := rfl

/-- Pointwise evaluation functional `h ↦ g (h x)` on `spaceSet F G`. -/
@[expose] def evalReal (F : BishopSpace.{u}) (G : BishopSpace.{v}) (x : F.set)
    (g : BishopFun G.set BishopSet.real) :
    BishopFun (spaceSet F G) BishopSet.real :=
  ⟨fun h ↦ g (h x), fun _ _ hh ↦ g.map_rel (hh x)⟩

/-- Evaluation of `BishopHom.evalReal`. -/
@[simp] lemma evalReal_apply (F : BishopSpace.{u}) (G : BishopSpace.{v}) (x : F.set)
    (g : BishopFun G.set BishopSet.real) (h : spaceSet F G) :
    evalReal F G x g h = g (h x) := rfl

/-- `evalReal F G x g` factors as `g` composed with `evalAt F G x`. -/
lemma evalReal_eq_comp_eval (F : BishopSpace.{u}) (G : BishopSpace.{v}) (x : F.set)
    (g : BishopFun G.set BishopSet.real) :
    evalReal F G x g = g.comp (evalAt F G x) := rfl

end BishopHom

namespace BishopTopology

/-- The *pointwise exponential Bishop topology* on `BishopHom.spaceSet F G` generated by the
evaluation functionals `h ↦ g (h x)` for `x : F.set` and `g ∈ G.topology`. -/
@[expose] def exp (F : BishopSpace.{u}) (G : BishopSpace.{v}) :
    BishopTopology (BishopHom.spaceSet F G) :=
  bishopClosure {φ | ∃ x : F.set, ∃ g ∈ G.topology, φ = BishopHom.evalReal F G x g}

/-- Definitional unfolding of `BishopTopology.exp`. -/
lemma exp_def (F : BishopSpace.{u}) (G : BishopSpace.{v}) :
    exp F G = bishopClosure
      {φ | ∃ x : F.set, ∃ g ∈ G.topology, φ = BishopHom.evalReal F G x g} := rfl

/-- Every evaluation functional `BishopHom.evalReal F G x g` for `g ∈ G.topology` belongs to
`BishopTopology.exp F G`. -/
theorem evalReal_mem_exp (F : BishopSpace.{u}) {G : BishopSpace.{v}}
    (x : F.set) {g : BishopFun G.set BishopSet.real} (hg : g ∈ G.topology) :
    BishopHom.evalReal F G x g ∈ exp F G :=
  mem_bishopClosure_of_mem ⟨x, g, hg, rfl⟩

/-- `BishopTopology.exp F G` is the coarsest Bishop topology on `BishopHom.spaceSet F G`
containing all evaluation functionals `evalReal F G x g` for `x : F.set` and `g ∈ G.topology`. -/
theorem exp_le_iff {F : BishopSpace.{u}} {G : BishopSpace.{v}}
    {H : BishopTopology (BishopHom.spaceSet F G)} :
    exp F G ≤ H ↔ ∀ (x : F.set) (g : BishopFun G.set BishopSet.real),
      g ∈ G.topology → BishopHom.evalReal F G x g ∈ H :=
  bishopClosure_le_iff.trans
    ⟨fun h x g hg ↦ h ⟨x, g, hg, rfl⟩, fun h _ ⟨x, g, hg, heq⟩ ↦ heq ▸ h x g hg⟩

/-- Subbase lifting for the pointwise exponential Bishop topology into a Bishop closure
`⟨Y, bishopClosure G₀⟩`. -/
theorem exp_bishopClosure (F : BishopSpace.{u}) {Y : BishopSet.{v}}
    (G₀ : Set (BishopFun Y BishopSet.real)) :
    exp F ⟨Y, bishopClosure G₀⟩ = bishopClosure
      {φ | ∃ x : F.set, ∃ g₀ ∈ G₀, φ = BishopHom.evalReal F ⟨Y, bishopClosure G₀⟩ x g₀} := by
  rw [exp_def]
  simp_rw [BishopHom.evalReal_eq_comp_eval]
  exact bishopClosure_iUnion_pullback_eq (BishopHom.evalAt F ⟨Y, bishopClosure G₀⟩) (fun _ ↦ G₀)

end BishopTopology

namespace BishopSpace

/-- The *pointwise exponential Bishop space* `F.exp G` on `BishopHom.spaceSet F G`. -/
@[expose, reducible] def exp (F : BishopSpace.{u}) (G : BishopSpace.{v}) : BishopSpace.{max u v} :=
  ⟨BishopHom.spaceSet F G, BishopTopology.exp F G⟩

/-- Underlying Bishop set of `F.exp G`. -/
@[simp] lemma exp_set (F : BishopSpace.{u}) (G : BishopSpace.{v}) :
    (F.exp G).set = BishopHom.spaceSet F G := rfl

/-- Underlying Bishop topology of `F.exp G`. -/
@[simp] lemma exp_topology (F : BishopSpace.{u}) (G : BishopSpace.{v}) :
    (F.exp G).topology = BishopTopology.exp F G := rfl

/-- Evaluation Bishop morphism `h ↦ h x` from `F.exp G` to `G` for `x : F.set`. -/
@[expose] def evalAtHom (F : BishopSpace.{u}) (G : BishopSpace.{v}) (x : F.set) :
    BishopHom (F.exp G) G :=
  ⟨BishopHom.evalAt F G x, fun _ hg ↦ BishopTopology.evalReal_mem_exp F x hg⟩

/-- Underlying Bishop function of `BishopSpace.evalAtHom`. -/
@[simp] lemma evalAtHom_toFun (F : BishopSpace.{u}) (G : BishopSpace.{v}) (x : F.set) :
    (F.evalAtHom G x).toFun = BishopHom.evalAt F G x := rfl

/-- Evaluation of `BishopSpace.evalAtHom`. -/
@[simp] lemma evalAtHom_apply (F : BishopSpace.{u}) (G : BishopSpace.{v})
    (x : F.set) (h : BishopHom.spaceSet F G) : F.evalAtHom G x h = h x := rfl

end BishopSpace

/-! ### Concrete Non-Degenerate Construction Witnesses -/

/-- Coordinate addition `(p : ℝ × ℝ) ↦ p.1 + p.2` as a Bishop function on
`BishopSet.real.prod BishopSet.real`. -/
@[expose] def BishopFun.realAdd : BishopFun (BishopSet.real.prod BishopSet.real) BishopSet.real :=
  BishopFun.fst BishopSet.real BishopSet.real + BishopFun.snd BishopSet.real BishopSet.real

/-- Evaluation of `BishopFun.realAdd`. -/
@[simp] lemma BishopFun.realAdd_apply (p : ℝ × ℝ) :
    BishopFun.realAdd p = (p.1 + p.2 : ℝ) := rfl

/-- Coordinate addition belongs to the product Bishop topology on
`BishopSpace.real.prod BishopSpace.real`. -/
theorem BishopTopology.realAdd_mem_prod :
    BishopFun.realAdd ∈ (BishopSpace.real.prod BishopSpace.real).topology := by
  have hfst : (BishopFun.id BishopSet.real).comp (BishopFun.fst BishopSet.real BishopSet.real) ∈
      (BishopSpace.real.prod BishopSpace.real).topology :=
    comp_fst_mem_prod _ id_mem_bicReal
  have hsnd : (BishopFun.id BishopSet.real).comp (BishopFun.snd BishopSet.real BishopSet.real) ∈
      (BishopSpace.real.prod BishopSpace.real).topology :=
    comp_snd_mem_prod _ id_mem_bicReal
  rw [BishopFun.id_comp] at hfst hsnd
  exact add_mem _ hfst hsnd

/-- Evaluating the pointwise exponential morphism `evalAtHom` at `(0 : ℝ)` on `BishopHom.id`
produces `0`. -/
theorem BishopSpace.evalAtHom_real_id_zero :
    BishopSpace.evalAtHom BishopSpace.real BishopSpace.real (0 : ℝ)
      (BishopHom.id BishopSpace.real) = (0 : ℝ) := rfl

/-- Non-constant witness in the relative topology on the non-negative real half-line: the
subtype inclusion lies in the relative topology of `BishopSpace.real` and separates `0` from `1`.
-/
theorem BishopSpace.relative_real_nonneg_id_mem :
    let A := BishopSubset.ofExtSubset BishopSet.real (fun x : ℝ ↦ (0 : ℝ) ≤ x)
    ((BishopFun.id BishopSet.real).comp A.emb ∈ (BishopSpace.real.relative A).topology) ∧
      (BishopFun.id BishopSet.real).comp A.emb ⟨(0 : ℝ), le_rfl⟩ ≠
        (BishopFun.id BishopSet.real).comp A.emb ⟨(1 : ℝ), zero_le_one⟩ := by
  intro A
  refine ⟨BishopTopology.comp_mem_induced BishopTopology.id_mem_bicReal, ?_⟩
  change (0 : ℝ) ≠ (1 : ℝ)
  norm_num

end PaperLib.Topology
