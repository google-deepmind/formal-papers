module

public import PaperLib.Order.Frame.Presentation
public import PaperLib.Order.Frame.Subframe

/-!
# Free Frames, Frame Expressions, and Frame Presentations

Expresses `Order.FreeGenFrame` and `Order.GenPresentedFrame` directly on top of the canonical
free frame `Order.FreeFrame` and presented frame `Order.FramePresentation` from
`PaperLib.Order.Frame.Presentation`, alongside universe-polymorphic inductive frame expressions
`Order.FrameTerm`, the abstract presentation predicate `Order.GenPresentedFrame.IsPresentation`,
isomorphism uniqueness (`Order.GenPresentedFrame.isoOfIsPresentation`), and a nontrivial finite
presentation witness (`Order.GenPresentedFrame.unitPresentationEquivFinThree`).

## Main declarations

- `Order.FreeGenFrame`: alias of `Order.FreeFrame G`, with generator map `Order.FreeGenFrame.of`,
  cross-universe `Order.FreeGenFrame.lift`, `Order.FreeGenFrame.lift_unique`, and
  `Order.FreeGenFrame.subframe_closure_range_of`.
- `Order.FrameTerm`: inductive syntax of frame expressions over `G` with `Order.FrameTerm.eval` and
  `Order.FrameTerm.toFreeFrame`.
- `Order.GenPresentedFrame`: alias of `Order.FramePresentation G R`, cross-universe
  `Order.GenPresentedFrame.lift`, `Order.GenPresentedFrame.IsPresentation`,
  `Order.GenPresentedFrame.isPresentation`, `Order.GenPresentedFrame.isoOfIsPresentation`, and
  `Order.GenPresentedFrame.unitPresentationEquivFinThree`.

## References

* Nick Bezhanishvili, Jim de Groot, Yde Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  arXiv:1903.08837 (2019) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace Order

/-! ### Free frames over a set of generators -/

/-- The free frame `Order.FreeGenFrame G` over a set of generators `G : Type u`, realized as
the canonical free frame `Order.FreeFrame G` (`LowerSet (Finset G)ᵒᵈ`). -/
abbrev FreeGenFrame (G : Type u) : Type u := FreeFrame G

namespace FreeGenFrame

section Basic

variable {G : Type u}

/-- Frame structure on `Order.FreeGenFrame G` inherited from `Order.FreeFrame G`. -/
abbrev instOrderFrame : Order.Frame (FreeGenFrame G) := FreeFrame.instFrame

/-- `Order.FreeGenFrame G` is inhabited by `⊥`. -/
abbrev instInhabited : Inhabited (FreeGenFrame G) := FreeFrame.instInhabited

/-- Extensionality for elements of `Order.FreeGenFrame G`. -/
theorem ext {U V : FreeGenFrame G} (h : ∀ S, S ∈ U ↔ S ∈ V) : U = V := FreeFrame.ext h

/-- Extensionality equivalence for elements of `Order.FreeGenFrame G`. -/
theorem ext_iff {U V : FreeGenFrame G} : U = V ↔ ∀ S, S ∈ U ↔ S ∈ V := FreeFrame.ext_iff

/-- Upward closure of elements of `Order.FreeGenFrame G` under `Finset` inclusion. -/
theorem isUpperSet {U : FreeGenFrame G} {S T : Finset G} (hST : S ⊆ T) (hS : S ∈ U) : T ∈ U :=
  U.mem_of_subset hS hST

@[simp, norm_cast] lemma coe_bot : ((⊥ : FreeGenFrame G) : Set (Finset G)) = ∅ := by
  ext S; simp

lemma mem_bot {S : Finset G} : S ∈ (⊥ : FreeGenFrame G) ↔ False := by simp

@[simp, norm_cast] lemma coe_top : ((⊤ : FreeGenFrame G) : Set (Finset G)) = Set.univ := by
  ext S; simp

lemma mem_top (S : Finset G) : S ∈ (⊤ : FreeGenFrame G) := FreeFrame.mem_top S

@[simp, norm_cast] lemma coe_sup (U V : FreeGenFrame G) :
    ((U ⊔ V : FreeGenFrame G) : Set (Finset G)) = (U : Set (Finset G)) ∪ V := by
  ext S; simp

lemma mem_sup {U V : FreeGenFrame G} {S : Finset G} :
    S ∈ U ⊔ V ↔ S ∈ U ∨ S ∈ V := FreeFrame.mem_sup

@[simp, norm_cast] lemma coe_inf (U V : FreeGenFrame G) :
    ((U ⊓ V : FreeGenFrame G) : Set (Finset G)) = (U : Set (Finset G)) ∩ V := by
  ext S; simp

lemma mem_inf {U V : FreeGenFrame G} {S : Finset G} :
    S ∈ U ⊓ V ↔ S ∈ U ∧ S ∈ V := FreeFrame.mem_inf

@[simp, norm_cast] lemma coe_sSup (𝒮 : Set (FreeGenFrame G)) :
    ((sSup 𝒮 : FreeGenFrame G) : Set (Finset G)) = ⋃ U ∈ 𝒮, (U : Set (Finset G)) := by
  ext S; simp

lemma mem_sSup {𝒮 : Set (FreeGenFrame G)} {S : Finset G} :
    S ∈ sSup 𝒮 ↔ ∃ U ∈ 𝒮, S ∈ U := FreeFrame.mem_sSup

@[simp, grind =] lemma mem_sInf {𝒮 : Set (FreeGenFrame G)} {S : Finset G} :
    S ∈ sInf 𝒮 ↔ ∀ U ∈ 𝒮, S ∈ U := by
  simp only [← FreeFrame.principal_le_iff, le_sInf_iff]

@[simp, norm_cast] lemma coe_sInf (𝒮 : Set (FreeGenFrame G)) :
    ((sInf 𝒮 : FreeGenFrame G) : Set (Finset G)) = ⋂ U ∈ 𝒮, (U : Set (Finset G)) := by
  ext S; simp [mem_sInf]

/-- Canonical generator embedding `G → Order.FreeGenFrame G`. -/
abbrev of : G → FreeGenFrame G := FreeFrame.of

/-- Unfolding equation for `Order.FreeGenFrame.of`. -/
theorem of_def (g : G) : (of g : Set (Finset G)) = {S : Finset G | g ∈ S} :=
  FreeFrame.of_def g

/-- Membership characterization for `Order.FreeGenFrame.of`. -/
theorem mem_of {g : G} {S : Finset G} : S ∈ of g ↔ g ∈ S :=
  FreeFrame.mem_of_iff g S

/-- Every element `U : Order.FreeGenFrame G` is the supremum of the finite meets of generators in
`U`. -/
theorem eq_iSup_finset_inf (U : FreeGenFrame G) :
    U = ⨆ S ∈ U, S.inf (of (G := G)) := by
  conv_lhs => rw [FreeFrame.eq_sSup_principal U]
  rw [sSup_image]
  exact iSup_congr fun S ↦ iSup_congr fun _ ↦ FreeFrame.principal_eq_finset_inf S

/-- The range of `Order.FreeGenFrame.of` generates `Order.FreeGenFrame G` as a subframe. -/
theorem subframe_closure_range_of :
    Subframe.closure (Set.range (of (G := G))) = ⊤ := by
  rw [Subframe.eq_top_iff]
  intro U
  rw [eq_iSup_finset_inf U]
  refine Subframe.iSup_mem fun S ↦ Subframe.iSup_mem fun _ ↦ ?_
  exact Subframe.finset_inf_mem S fun g _ ↦ Subframe.mem_closure_of_mem ⟨g, rfl⟩

end Basic

section Universal

variable {G : Type u} {M : Type v} [Order.Frame M]

/-- Universal property of `Order.FreeGenFrame G`: any map `f : G → M` into an arbitrary frame `M`
(possibly in a different universe) extends to a frame homomorphism `Order.FreeGenFrame G → M`. -/
abbrev lift (f : G → M) : FrameHom (FreeGenFrame G) M := FreeFrame.lift f

/-- Unfolding equation for `Order.FreeGenFrame.lift`. -/
theorem lift_def (f : G → M) : ⇑(lift f) = fun U : FreeGenFrame G ↦ ⨆ S ∈ U, S.inf f :=
  FreeFrame.lift_def f

/-- Evaluation formula for `Order.FreeGenFrame.lift`. -/
theorem lift_apply (f : G → M) (U : FreeGenFrame G) : lift f U = ⨆ S ∈ U, S.inf f :=
  FreeFrame.lift_apply f U

/-- `Order.FreeGenFrame.lift f` extends `f` along `Order.FreeGenFrame.of`. -/
theorem lift_of (f : G → M) (g : G) : lift f (of g) = f g :=
  FreeFrame.lift_of f g

/-- Uniqueness in the universal property of `Order.FreeGenFrame G`. -/
theorem lift_unique (f : G → M) (h : FrameHom (FreeGenFrame G) M) (hf : ∀ g, h (of g) = f g) :
    h = lift f :=
  FreeFrame.hom_ext fun g ↦ by rw [hf, FreeFrame.lift_of]

/-- Extensionality for frame homomorphisms out of `Order.FreeGenFrame G` on generators `of g`. -/
theorem frameHom_ext {h₁ h₂ : FrameHom (FreeGenFrame G) M}
    (h : ∀ g, h₁ (of g) = h₂ (of g)) : h₁ = h₂ :=
  FreeFrame.hom_ext h

end Universal

end FreeGenFrame

/-! ### Frame expressions over generators -/

/-- Inductive syntax of formal frame expressions over generators `G : Type u` built using `⊤`, `⊥`,
binary `⊓`, binary `⊔`, and `Type w`-indexed `⨆`. -/
inductive FrameTerm (G : Type u) : Type (max u (w + 1)) where
  /-- Generator variable. -/
  | var : G → FrameTerm G
  /-- Formal top element. -/
  | top : FrameTerm G
  /-- Formal bottom element. -/
  | bot : FrameTerm G
  /-- Formal binary meet. -/
  | inf : FrameTerm G → FrameTerm G → FrameTerm G
  /-- Formal binary join. -/
  | sup : FrameTerm G → FrameTerm G → FrameTerm G
  /-- Formal indexed join. -/
  | iSup : {ι : Type w} → (ι → FrameTerm G) → FrameTerm G

namespace FrameTerm

/-- Evaluate an `Order.FrameTerm G` in any frame `M` along an assignment `f : G → M`. -/
@[expose] def eval {G : Type u} {M : Type v} [Order.Frame M] (f : G → M) :
    FrameTerm.{u, w} G → M
  | var g => f g
  | top => ⊤
  | bot => ⊥
  | inf a b => eval f a ⊓ eval f b
  | sup a b => eval f a ⊔ eval f b
  | iSup φ => ⨆ i, eval f (φ i)

@[simp] lemma eval_var {G : Type u} {M : Type v} [Order.Frame M] (f : G → M) (g : G) :
    eval f (var g : FrameTerm.{u, w} G) = f g := rfl

@[simp] lemma eval_top {G : Type u} {M : Type v} [Order.Frame M] (f : G → M) :
    eval f (top : FrameTerm.{u, w} G) = ⊤ := rfl

@[simp] lemma eval_bot {G : Type u} {M : Type v} [Order.Frame M] (f : G → M) :
    eval f (bot : FrameTerm.{u, w} G) = ⊥ := rfl

@[simp] lemma eval_inf {G : Type u} {M : Type v} [Order.Frame M] (f : G → M)
    (a b : FrameTerm.{u, w} G) : eval f (inf a b) = eval f a ⊓ eval f b := rfl

@[simp] lemma eval_sup {G : Type u} {M : Type v} [Order.Frame M] (f : G → M)
    (a b : FrameTerm.{u, w} G) : eval f (sup a b) = eval f a ⊔ eval f b := rfl

@[simp] lemma eval_iSup {G : Type u} {M : Type v} [Order.Frame M] (f : G → M)
    {ι : Type w} (φ : ι → FrameTerm.{u, w} G) :
    eval f (iSup φ) = ⨆ i, eval f (φ i) := rfl

/-- Canonical interpretation of a frame expression inside `Order.FreeGenFrame G`. -/
@[expose] def toFreeFrame {G : Type u} : FrameTerm.{u, w} G → FreeGenFrame G :=
  eval FreeGenFrame.of

/-- Unfolding equation for `Order.FrameTerm.toFreeFrame`. -/
theorem toFreeFrame_def {G : Type u} :
    (toFreeFrame : FrameTerm.{u, w} G → FreeGenFrame G) = eval FreeGenFrame.of := rfl

@[simp] lemma toFreeFrame_var {G : Type u} (g : G) :
    (var g : FrameTerm.{u, w} G).toFreeFrame = FreeGenFrame.of g := rfl

@[simp] lemma toFreeFrame_top {G : Type u} :
    (top : FrameTerm.{u, w} G).toFreeFrame = ⊤ := rfl

@[simp] lemma toFreeFrame_bot {G : Type u} :
    (bot : FrameTerm.{u, w} G).toFreeFrame = ⊥ := rfl

@[simp] lemma toFreeFrame_inf {G : Type u} (a b : FrameTerm.{u, w} G) :
    (inf a b).toFreeFrame = a.toFreeFrame ⊓ b.toFreeFrame := rfl

@[simp] lemma toFreeFrame_sup {G : Type u} (a b : FrameTerm.{u, w} G) :
    (sup a b).toFreeFrame = a.toFreeFrame ⊔ b.toFreeFrame := rfl

@[simp] lemma toFreeFrame_iSup {G : Type u} {ι : Type w} (φ : ι → FrameTerm.{u, w} G) :
    (iSup φ).toFreeFrame = ⨆ i, (φ i).toFreeFrame := rfl

/-- Evaluating a frame expression along `f : G → M` factors through `Order.FreeGenFrame.lift f`. -/
@[simp] theorem lift_toFreeFrame {G : Type u} {M : Type v} [Order.Frame M]
    (f : G → M) (e : FrameTerm.{u, w} G) :
    FreeGenFrame.lift f e.toFreeFrame = eval f e := by
  induction e with
  | var g => simp
  | top => simp
  | bot => simp
  | inf a b iha ihb => simp [iha, ihb]
  | sup a b iha ihb => simp [iha, ihb]
  | iSup φ ih => simp [ih]

end FrameTerm

/-! ### Frames presented by generators and relations -/

section Presented

variable {G : Type u}

/-- The frame presented by generators `G` and relations
`R : Set (FreeGenFrame G × FreeGenFrame G)`, realized via `Order.FramePresentation G R`. -/
abbrev GenPresentedFrame (G : Type u) (R : Set (FreeGenFrame G × FreeGenFrame G)) : Type u :=
  FramePresentation G R

namespace GenPresentedFrame

/-- Full frame structure on `Order.GenPresentedFrame G R`. -/
noncomputable abbrev instOrderFrame (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    Order.Frame (GenPresentedFrame G R) :=
  FramePresentation.instFrame

/-- Canonical quotient frame homomorphism `Order.FreeGenFrame G → Order.GenPresentedFrame G R`. -/
noncomputable abbrev mkHom (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    FrameHom (FreeGenFrame G) (GenPresentedFrame G R) :=
  FramePresentation.quotHom G R

/-- Generator embedding `G → Order.GenPresentedFrame G R`. -/
noncomputable abbrev of (R : Set (FreeGenFrame G × FreeGenFrame G)) (g : G) :
    GenPresentedFrame G R :=
  FramePresentation.of g

/-- Unfolding equation for `Order.GenPresentedFrame.of`. -/
theorem of_def (R : Set (FreeGenFrame G × FreeGenFrame G)) (g : G) :
    of R g = mkHom R (FreeGenFrame.of g) :=
  FramePresentation.of_def g

@[simp] lemma mkHom_of (R : Set (FreeGenFrame G × FreeGenFrame G)) (g : G) :
    mkHom R (FreeGenFrame.of g) = of R g :=
  (FramePresentation.of_def g).symm

/-- `Order.GenPresentedFrame.mkHom R` equates every pair in `R`. -/
theorem mkHom_eq_of_mem {R : Set (FreeGenFrame G × FreeGenFrame G)}
    {p : FreeGenFrame G × FreeGenFrame G} (hp : p ∈ R) :
    mkHom R p.1 = mkHom R p.2 :=
  FramePresentation.rel_eq hp

/-- Helper relation pair encoding an inequality `x ≤ y` as `x ⊔ y = y`. -/
@[expose] def relOfLE (x y : FreeGenFrame G) : FreeGenFrame G × FreeGenFrame G := (x ⊔ y, y)

@[simp] lemma relOfLE_eq_iff {M : Type v} [Order.Frame M] (h : FrameHom (FreeGenFrame G) M)
    (x y : FreeGenFrame G) : h (relOfLE x y).1 = h (relOfLE x y).2 ↔ h x ≤ h y := by
  change h (x ⊔ y) = h y ↔ h x ≤ h y
  rw [map_sup, sup_eq_right]

/-- Every relation `relOfLE x y ∈ R` yields `mkHom R x ≤ mkHom R y` in `GenPresentedFrame G R`. -/
theorem mkHom_le_of_relOfLE {R : Set (FreeGenFrame G × FreeGenFrame G)} {x y : FreeGenFrame G}
    (h : relOfLE x y ∈ R) : mkHom R x ≤ mkHom R y :=
  (relOfLE_eq_iff (mkHom R) x y).mp (mkHom_eq_of_mem h)

/-- Surjectivity of `Order.GenPresentedFrame.mkHom R`. -/
theorem mkHom_surjective (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    Function.Surjective (mkHom R) := by
  let S := (mkHom R).range
  let f : G → S := fun g ↦
    ⟨of R g, FrameHom.mem_range.mpr ⟨FreeGenFrame.of g, (of_def R g).symm⟩⟩
  have hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2 := fun p hp ↦ by
    apply Subtype.ext
    have hcomp : S.subtype.comp (FreeGenFrame.lift f) = mkHom R :=
      FreeGenFrame.frameHom_ext fun g ↦ by
        simp only [FrameHom.comp_apply, FreeFrame.lift_of, f, Subframe.subtype_apply, of_def]
    change S.subtype (FreeGenFrame.lift f p.1) = S.subtype (FreeGenFrame.lift f p.2)
    rw [← FrameHom.comp_apply, ← FrameHom.comp_apply, hcomp]
    exact mkHom_eq_of_mem hp
  let s : FrameHom (GenPresentedFrame G R) S := FramePresentation.lift f hf
  have hid : S.subtype.comp s = FrameHom.id (GenPresentedFrame G R) :=
    FramePresentation.hom_ext fun g ↦ by
      simp only [FrameHom.comp_apply, FrameHom.id_apply, s]
      rw [FramePresentation.lift_of]
      rfl
  intro q
  have hq : q = S.subtype (s q) := (DFunLike.congr_fun hid q).symm
  exact FrameHom.mem_range.mp (hq ▸ (s q).property)

/-- The generators `Order.GenPresentedFrame.of R` generate `Order.GenPresentedFrame G R` as a
subframe. -/
theorem subframe_closure_range_of (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    Subframe.closure (Set.range (of R)) = ⊤ := by
  have himg : (mkHom R) '' Set.range (FreeGenFrame.of (G := G)) = Set.range (of R) := by
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, mkHom_of]
  rw [← himg, ← Subframe.map_closure, FreeGenFrame.subframe_closure_range_of, Subframe.eq_top_iff]
  intro q
  obtain ⟨x, rfl⟩ := mkHom_surjective R q
  exact ⟨x, Subframe.mem_top x, rfl⟩

/-- Universal property of `Order.GenPresentedFrame G R` into any frame `M`
(in any universe `Type v`): if `f : G → M` respects all relations in `R`, it extends uniquely to
a frame homomorphism `Order.GenPresentedFrame G R → M`. -/
noncomputable abbrev lift (R : Set (FreeGenFrame G × FreeGenFrame G)) {M : Type v} [Order.Frame M]
    (f : G → M) (hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2) :
    FrameHom (GenPresentedFrame G R) M :=
  FramePresentation.lift f hf

/-- Unfolding equation for `Order.GenPresentedFrame.lift`. -/
theorem lift_def (R : Set (FreeGenFrame G × FreeGenFrame G)) {M : Type v} [Order.Frame M]
    (f : G → M) (hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 =
      FreeGenFrame.lift f p.2) (x : FreeGenFrame G) :
    lift R f hf (mkHom R x) = FreeGenFrame.lift f x :=
  FramePresentation.lift_quotHom f hf x

lemma lift_mkHom (R : Set (FreeGenFrame G × FreeGenFrame G)) {M : Type v} [Order.Frame M]
    (f : G → M) (hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 =
      FreeGenFrame.lift f p.2) (x : FreeGenFrame G) :
    lift R f hf (mkHom R x) = FreeGenFrame.lift f x :=
  FramePresentation.lift_quotHom f hf x

theorem lift_of (R : Set (FreeGenFrame G × FreeGenFrame G)) {M : Type v} [Order.Frame M]
    (f : G → M) (hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2) (g : G) :
    lift R f hf (of R g) = f g :=
  FramePresentation.lift_of f hf g

/-- Uniqueness in the universal property of `Order.GenPresentedFrame G R`. -/
theorem lift_unique (R : Set (FreeGenFrame G × FreeGenFrame G)) {M : Type v} [Order.Frame M]
    (f : G → M) (hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2)
    (h : FrameHom (GenPresentedFrame G R) M) (hh : ∀ g, h (of R g) = f g) :
    h = lift R f hf :=
  FramePresentation.hom_ext fun g ↦ by rw [hh g, FramePresentation.lift_of]

/-- Extensionality for frame homomorphisms out of `Order.GenPresentedFrame G R` on generators. -/
theorem frameHom_ext {R : Set (FreeGenFrame G × FreeGenFrame G)} {M : Type v} [Order.Frame M]
    {h₁ h₂ : FrameHom (GenPresentedFrame G R) M} (h : ∀ g, h₁ (of R g) = h₂ (of R g)) :
    h₁ = h₂ :=
  FramePresentation.hom_ext h

/-- Relation set in `Order.FreeGenFrame G` induced by formal expression relations. -/
@[expose] def relOfExpr (R : Set (FrameTerm.{u, w} G × FrameTerm.{u, w} G)) :
    Set (FreeGenFrame G × FreeGenFrame G) :=
  Prod.map FrameTerm.toFreeFrame FrameTerm.toFreeFrame '' R

lemma forall_mem_relOfExpr_iff (R : Set (FrameTerm.{u, w} G × FrameTerm.{u, w} G))
    {M : Type v} [Order.Frame M] (f : G → M) :
    (∀ q ∈ relOfExpr R, FreeGenFrame.lift f q.1 = FreeGenFrame.lift f q.2) ↔
      ∀ p ∈ R, FrameTerm.eval f p.1 = FrameTerm.eval f p.2 := by
  constructor
  · intro h p hp
    have := h _ ⟨p, hp, rfl⟩
    simpa [FrameTerm.lift_toFreeFrame] using this
  · rintro h _ ⟨p, hp, rfl⟩
    simpa [FrameTerm.lift_toFreeFrame] using h p hp

/-- Abstract specification of when `(F, f)` is presented by `(G, R)`: (i) `Set.range f` generates
`F`, (ii) `f` respects `R`, and (iii) every `f' : G → F'` respecting `R` factors through `f` via a
frame homomorphism `F → F'`. -/
structure IsPresentation (G : Type u) (R : Set (FreeGenFrame G × FreeGenFrame G))
    (F : Type v) [Order.Frame F] (f : G → F) : Prop where
  /-- Generators `Set.range f` generate `F` as a subframe. -/
  generates : Subframe.closure (Set.range f) = ⊤
  /-- Assignment `f` satisfies all relations in `R`. -/
  respects : ∀ p ∈ R, FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2
  /-- Universal property for frame homomorphisms out of `F`. -/
  universal : ∀ {F' : Type v} [Order.Frame F'] (f' : G → F'),
    (∀ p ∈ R, FreeGenFrame.lift f' p.1 = FreeGenFrame.lift f' p.2) →
    ∃ h : FrameHom F F', ∀ g, h (f g) = f' g

/-- `Order.GenPresentedFrame G R` together with `Order.GenPresentedFrame.of R` is a presentation of
`(G, R)`. -/
theorem isPresentation (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    IsPresentation G R (GenPresentedFrame G R) (of R) where
  generates := subframe_closure_range_of R
  respects _ hp := by
    have hcomp : (mkHom R : FrameHom (FreeGenFrame G) (GenPresentedFrame G R)) =
        FreeGenFrame.lift (of R) := FreeGenFrame.frameHom_ext fun _ ↦ by simp
    rw [← hcomp]
    exact mkHom_eq_of_mem hp
  universal f' hf' := ⟨lift R f' hf', lift_of R f' hf'⟩

/-- Uniqueness of presentations up to order/frame isomorphism: any presentation `(F, f)` of
`(G, R)` is order-isomorphic to any other presentation `(F', f')` of `(G, R)` in the same
universe. -/
@[expose] noncomputable def isoOfIsPresentation {R : Set (FreeGenFrame G × FreeGenFrame G)}
    {F F' : Type v} [Order.Frame F] [Order.Frame F'] {f : G → F} {f' : G → F'}
    (hF : IsPresentation G R F f) (hF' : IsPresentation G R F' f') : F ≃o F' :=
  have eq_of_gen : ∀ {A : Type v} [Order.Frame A] {S : Set A},
      Subframe.closure S = ⊤ → ∀ {B : Type v} [Order.Frame B] (u₁ u₂ : FrameHom A B),
      (∀ x ∈ S, u₁ x = u₂ x) → u₁ = u₂ := by
    intro A _ S hgen B _ u₁ u₂ hS
    ext x
    have hx : x ∈ Subframe.closure S := hgen ▸ Subframe.mem_top x
    induction hx using Subframe.closure_induction with
    | mem y hy => exact hS y hy
    | top => simp
    | inf x y _ _ ihx ihy => simp [ihx, ihy]
    | sSup_mem U _ ihU =>
      rw [map_sSup, map_sSup]
      congr 1; ext z
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (ihU u hu).symm⟩,
        by rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, ihU u hu⟩⟩
  let h : FrameHom F F' := (hF.universal f' hF'.respects).choose
  let hh : ∀ g, h (f g) = f' g := (hF.universal f' hF'.respects).choose_spec
  let k : FrameHom F' F := (hF'.universal f hF.respects).choose
  let hk : ∀ g, k (f' g) = f g := (hF'.universal f hF.respects).choose_spec
  have hkh : k.comp h = FrameHom.id F := eq_of_gen hF.generates _ _
    (by rintro _ ⟨g, rfl⟩; simp [hh g, hk g])
  have hhk : h.comp k = FrameHom.id F' := eq_of_gen hF'.generates _ _
    (by rintro _ ⟨g, rfl⟩; simp [hh g, hk g])
  { toFun := h
    invFun := k
    left_inv := DFunLike.congr_fun hkh
    right_inv := DFunLike.congr_fun hhk
    map_rel_iff' {a b} :=
      ⟨fun hab ↦ calc
        a = k (h a) := (DFunLike.congr_fun hkh a).symm
        _ ≤ k (h b) := OrderHomClass.mono k hab
        _ = b := DFunLike.congr_fun hkh b,
       fun hab ↦ OrderHomClass.mono h hab⟩ }

/-- `[Nontrivial]` witness: presenting `Fin 3` by one generator `Unit.unit` with empty relations
yields a nontrivial presented frame isomorphic to `Fin 3`. -/
@[expose] noncomputable def unitPresentationEquivFinThree :
    GenPresentedFrame Unit (∅ : Set (FreeGenFrame Unit × FreeGenFrame Unit)) ≃o Fin 3 :=
  let f : Unit → Fin 3 := fun _ ↦ 1
  have hf : ∀ p ∈ (∅ : Set (FreeGenFrame Unit × FreeGenFrame Unit)),
      FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2 := fun _ h ↦ h.elim
  have hpres : IsPresentation Unit (∅ : Set (FreeGenFrame Unit × FreeGenFrame Unit)) (Fin 3) f :=
    { generates := by
        rw [Subframe.eq_top_iff]
        intro x
        fin_cases x
        · exact Subframe.bot_mem _
        · exact Subframe.mem_closure_of_mem ⟨Unit.unit, rfl⟩
        · exact Subframe.top_mem _
      respects := hf
      universal := fun {F'} _ f' _ ↦
        ⟨{ toFun := fun x ↦ if x = 0 then ⊥ else if x = 1 then f' () else ⊤
           map_inf' := fun a b ↦ by fin_cases a <;> fin_cases b <;> simp
           map_top' := by
             have h0 : (⊤ : Fin 3) ≠ 0 := by decide
             have h1 : (⊤ : Fin 3) ≠ 1 := by decide
             simp [h0, h1]
           map_sSup' := fun S ↦ by
             classical
             by_cases h2 : (2 : Fin 3) ∈ S
             · have hs : sSup S = 2 := eq_top_iff.mpr (le_sSup h2)
               have h02 : (2 : Fin 3) ≠ 0 := by decide
               have h12 : (2 : Fin 3) ≠ 1 := by decide
               rw [hs]
               simp only [h02, ↓reduceIte, h12]
               refine le_antisymm ?_ le_top
               exact le_sSup ⟨2, h2, by simp [h02, h12]⟩
             · by_cases h1 : (1 : Fin 3) ∈ S
               · have hle : sSup S ≤ 1 := sSup_le fun u hu ↦ by
                   fin_cases u
                   · exact bot_le
                   · exact le_rfl
                   · exact absurd hu h2
                 have hs : sSup S = 1 := le_antisymm hle (le_sSup h1)
                 have h01 : (1 : Fin 3) ≠ 0 := by decide
                 rw [hs]
                 simp only [h01, ↓reduceIte]
                 refine le_antisymm (le_sSup ⟨1, h1, by simp [h01]⟩) (sSup_le ?_)
                 rintro _ ⟨u, hu, rfl⟩
                 fin_cases u
                 · simp
                 · simp [h01]
                 · exact absurd hu h2
               · have hle : sSup S ≤ 0 := sSup_le fun u hu ↦ by
                   fin_cases u
                   · exact le_rfl
                   · exact absurd hu h1
                   · exact absurd hu h2
                 have hs : sSup S = 0 := le_bot_iff.mp hle
                 rw [hs]
                 simp only [↓reduceIte]
                 refine le_antisymm bot_le (sSup_le ?_)
                 rintro _ ⟨u, hu, rfl⟩
                 fin_cases u
                 · simp
                 · exact absurd hu h1
                 · exact absurd hu h2 },
         fun u ↦ by rcases u with ⟨⟩; simp [f]⟩ }
  isoOfIsPresentation (isPresentation ∅) hpres

end GenPresentedFrame

end Presented

end Order
