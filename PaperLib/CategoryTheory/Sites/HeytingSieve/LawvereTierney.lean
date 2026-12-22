module

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import PaperLib.CategoryTheory.Sites.HeytingSieve.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Topos.Sheaf

/-!
# Universal Closure Operators, Closed Sieves, and Lawvere–Tierney Triality

This module builds on the bi-Heyting structure of `Sieve X` from
`PaperLib.CategoryTheory.Sites.HeytingSieve.Basic` to establish the order-isomorphic triality
between Grothendieck topologies, universal closure operators on sieves, and Lawvere–Tierney
topologies on the subobject classifier presheaf `Functor.sieves C`, together with the canonical
bridge to `Subobject.LawvereTierneyModality (Presheaf.classifier C)` and
`Subobject.UniversalSubobjectClosure`:

- **Dense characterization and `Functor.sieves` instances**:
  `Sieve.compl_eq_bot_iff_mem_dense` identifies `Sᶜ = ⊥` with membership in
  `GrothendieckTopology.dense X`, and `Functor.instCompleteDistribLatticeSievesObj` and
  `Functor.instNontrivialSievesObj` expose the bi-Heyting structure on `(Functor.sieves C).obj X`.
- **Universal closure operators and the frame of `J`-closed sieves**:
  `GrothendieckTopology.UniversalClosureOperator C` bundles families of closure operators on
  `Sieve X` commuting with pullback, proves automatic preservation of `⊤` and binary `⊓`, and
  establishes `GrothendieckTopology.orderIsoUniversalClosureOperator C`. Closedness under `J` is
  stable under `⊤`, `⊓`, `sInf`, and `⇨` (`GrothendieckTopology.IsClosed.himp`), making
  `GrothendieckTopology.ClosedSieve J X` an `Order.Frame` with Galois insertion
  `GrothendieckTopology.giClose J X` and surjective frame homomorphism
  `GrothendieckTopology.closeFrameHom J X`.
- **Lawvere–Tierney topologies, triality, and classifier bridge**:
  `Presheaf.LawvereTierney C` axiomatizes Lawvere–Tierney modalities on `Functor.sieves C` via truth
  preservation, idempotence, and binary-meet preservation, deduces monotonicity and inflationarity
  automatically (`Presheaf.LawvereTierney.monotone_app`, `Presheaf.LawvereTierney.le_app`),
  establishes `GrothendieckTopology.UniversalClosureOperator.orderIsoLawvereTierney C` and
  `GrothendieckTopology.orderIsoLawvereTierney C`, bridges to `Subobject.LawvereTierneyModality`
  via `Presheaf.LawvereTierney.orderIsoLawvereTierneyModality C` and
  `GrothendieckTopology.UniversalClosureOperator.orderIsoUniversalSubobjectClosure C`, with
  `[Nontrivial]` witnesses on `Fin 2`.

## Main declarations

- `CategoryTheory.Sieve.compl_eq_bot_iff_mem_dense`,
  `CategoryTheory.Functor.instCompleteDistribLatticeSievesObj`,
  `CategoryTheory.Functor.instNontrivialSievesObj`: dense-sieve characterization and bi-Heyting
  instances on `(Functor.sieves C).obj X`.
- `CategoryTheory.GrothendieckTopology.UniversalClosureOperator`,
  `CategoryTheory.GrothendieckTopology.orderIsoUniversalClosureOperator`,
  `CategoryTheory.GrothendieckTopology.IsClosed.himp`,
  `CategoryTheory.GrothendieckTopology.ClosedSieve`,
  `CategoryTheory.GrothendieckTopology.giClose`,
  `CategoryTheory.GrothendieckTopology.closeFrameHom`,
  `CategoryTheory.GrothendieckTopology.closeFrameHom_surjective`: universal closure operators and
  the frame of `J`-closed sieves.
- `CategoryTheory.Presheaf.LawvereTierney`,
  `CategoryTheory.Presheaf.LawvereTierney.monotone_app`,
  `CategoryTheory.Presheaf.LawvereTierney.le_app`,
  `CategoryTheory.GrothendieckTopology.UniversalClosureOperator.orderIsoLawvereTierney`,
  `CategoryTheory.GrothendieckTopology.orderIsoLawvereTierney`,
  `CategoryTheory.Presheaf.LawvereTierney.orderIsoLawvereTierneyModality`,
  `CategoryTheory.GrothendieckTopology.UniversalClosureOperator.orderIsoUniversalSubobjectClosure`,
  `CategoryTheory.GrothendieckTopology.instNontrivial`: Lawvere–Tierney topologies, triality order
  isomorphisms, classifier-algebra bridge, and nontriviality of `GrothendieckTopology C`.
-/

public section

universe w v u

namespace CategoryTheory

open Category ConcreteCategory Opposite

/-! ### 1. Dense characterization and `Functor.sieves` bi-Heyting instances -/

/-- A sieve `S` on `X` satisfies `Sᶜ = ⊥` iff `S ∈ GrothendieckTopology.dense X`. -/
theorem Sieve.compl_eq_bot_iff_mem_dense {C : Type u} [Category.{v} C] {X : C} {S : Sieve X} :
    Sᶜ = ⊥ ↔ S ∈ GrothendieckTopology.dense X := Sieve.compl_eq_bot_iff

namespace Functor

/-- Complete bi-Heyting algebra instance on `(Functor.sieves C).obj X` (`= Sieve X.unop`),
exposing `Sieve.instCompleteDistribLattice` through `Functor.sieves` without unfolding. -/
instance instCompleteDistribLatticeSievesObj {C : Type u} [Category.{v} C] (X : Cᵒᵖ) :
    CompleteDistribLattice ((Functor.sieves C).obj X) := Sieve.instCompleteDistribLattice

/-- Nontriviality instance on `(Functor.sieves C).obj X` (`= Sieve X.unop`). -/
instance instNontrivialSievesObj {C : Type u} [Category.{v} C] (X : Cᵒᵖ) :
    Nontrivial ((Functor.sieves C).obj X) := inferInstanceAs (Nontrivial (Sieve X.unop))

end Functor

/-! ### 2. Universal closure operators and the frame of `J`-closed sieves -/

namespace GrothendieckTopology

section UniversalClosureOperator

variable {C : Type u} [Category.{v} C]

/-- A universal closure operator on sieves in a category `C` assigns to each object `X : C` a
closure operator `cl X : ClosureOperator (Sieve X)` commuting with sieve pullback along every
morphism `f : Y ⟶ X`. -/
structure UniversalClosureOperator (C : Type u) [Category.{v} C] where
  /-- Componentwise closure operator on `Sieve X` for each object `X : C`. -/
  cl : ∀ X : C, ClosureOperator (Sieve X)
  /-- Compatibility of closure with pullback along any morphism `f : Y ⟶ X`. -/
  pullback_cl : ∀ ⦃X Y : C⦄ (f : Y ⟶ X) (S : Sieve X), cl Y (S.pullback f) = (cl X S).pullback f

namespace UniversalClosureOperator

/-- Extensionality for universal closure operators via componentwise evaluation on sieves. -/
@[ext] theorem ext {c₁ c₂ : UniversalClosureOperator C}
    (h : ∀ (X : C) (S : Sieve X), c₁.cl X S = c₂.cl X S) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; funext X; exact ClosureOperator.ext _ _ (h X)

/-- Pointwise partial order on universal closure operators: `c₁ ≤ c₂` iff `c₁.cl X S ≤ c₂.cl X S`
for all `X` and `S`. -/
instance instPartialOrder : PartialOrder (UniversalClosureOperator C) where
  le c₁ c₂ := ∀ (X : C) (S : Sieve X), c₁.cl X S ≤ c₂.cl X S
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ X S := (h₁₂ X S).trans (h₂₃ X S)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun X S ↦ (h₁₂ X S).antisymm (h₂₁ X S)

/-- Definitional characterization of the pointwise order on universal closure operators. -/
theorem le_def {c₁ c₂ : UniversalClosureOperator C} :
    c₁ ≤ c₂ ↔ ∀ (X : C) (S : Sieve X), c₁.cl X S ≤ c₂.cl X S := Iff.rfl

/-- Every universal closure operator preserves the maximal sieve `⊤`. -/
theorem cl_top (c : UniversalClosureOperator C) (X : C) : c.cl X ⊤ = ⊤ := (c.cl X).closure_top

/-- Every universal closure operator is inflationary: `S ≤ c.cl X S`. -/
theorem le_cl (c : UniversalClosureOperator C) {X : C} (S : Sieve X) :
    S ≤ c.cl X S := (c.cl X).le_closure S

/-- Every universal closure operator is idempotent: `c.cl X (c.cl X S) = c.cl X S`. -/
theorem cl_idem (c : UniversalClosureOperator C) {X : C} (S : Sieve X) :
    c.cl X (c.cl X S) = c.cl X S := (c.cl X).idempotent S

/-- Every universal closure operator is monotone on `Sieve X`. -/
@[gcongr] theorem monotone_cl (c : UniversalClosureOperator C) (X : C) :
    Monotone (c.cl X) := (c.cl X).monotone

/-- Every universal closure operator on sieves automatically preserves binary intersections `⊓`,
as a consequence of pullback stability together with closure axioms. -/
@[simp] theorem cl_inf (c : UniversalClosureOperator C) {X : C} (S T : Sieve X) :
    c.cl X (S ⊓ T) = c.cl X S ⊓ c.cl X T := by
  refine ((c.cl X).closure_inf_le S T).antisymm fun Y f ⟨hS, hT⟩ ↦ ?_
  rw [Sieve.mem_iff_pullback_eq_top, ← c.pullback_cl, Sieve.pullback_inter]
  rw [Sieve.mem_iff_pullback_eq_top, ← c.pullback_cl] at hS hT
  have hle : S.pullback f ≤ c.cl Y (S.pullback f ⊓ T.pullback f) := fun Z g hg ↦ by
    rw [Sieve.mem_iff_pullback_eq_top, ← c.pullback_cl, Sieve.pullback_inter,
      (S.pullback f).pullback_eq_top_of_mem hg, top_inf_eq, c.pullback_cl, hT, Sieve.pullback_top]
  exact top_unique (hS ▸ (c.cl Y).le_closure_iff.1 hle)

/-- The Grothendieck topology induced by a universal closure operator `c`, where `S ∈ J X` iff
`c.cl X S = ⊤`. -/
@[expose]
def toGrothendieckTopology (c : UniversalClosureOperator C) : GrothendieckTopology C :=
  topologyOfClosureOperator c.cl c.pullback_cl

/-- Definitional expansion of `UniversalClosureOperator.toGrothendieckTopology`. -/
theorem toGrothendieckTopology_def (c : UniversalClosureOperator C) :
    c.toGrothendieckTopology = topologyOfClosureOperator c.cl c.pullback_cl := rfl

/-- Membership characterization for the Grothendieck topology induced by `c`. -/
@[simp, grind =]
theorem mem_toGrothendieckTopology_iff (c : UniversalClosureOperator C) {X : C} (S : Sieve X) :
    S ∈ c.toGrothendieckTopology X ↔ c.cl X S = ⊤ := Iff.rfl

end UniversalClosureOperator

/-- The universal closure operator associated to a Grothendieck topology `J`. -/
@[expose]
def toUniversalClosureOperator (J : GrothendieckTopology C) : UniversalClosureOperator C where
  cl := J.closureOperator
  pullback_cl _ _ f S := J.pullback_close f S

/-- Definitional expansion of `GrothendieckTopology.toUniversalClosureOperator`. -/
theorem toUniversalClosureOperator_def (J : GrothendieckTopology C) :
    J.toUniversalClosureOperator.cl = J.closureOperator := rfl

/-- Evaluation of `J.toUniversalClosureOperator.cl X` on a sieve `S : Sieve X`. -/
@[simp, grind =]
theorem toUniversalClosureOperator_cl_apply (J : GrothendieckTopology C) (X : C) (S : Sieve X) :
    J.toUniversalClosureOperator.cl X S = J.close S := rfl

variable (C) in
/-- Order isomorphism between Grothendieck topologies on `C` and universal closure operators on
sieves in `C`. -/
@[expose]
def orderIsoUniversalClosureOperator :
    GrothendieckTopology C ≃o UniversalClosureOperator C where
  toFun := toUniversalClosureOperator
  invFun := UniversalClosureOperator.toGrothendieckTopology
  left_inv J := topologyOfClosureOperator_self J
  right_inv c := UniversalClosureOperator.ext (topologyOfClosureOperator_close c.cl c.pullback_cl)
  map_rel_iff' {J₁ J₂} :=
    ⟨fun h X S hS ↦ (J₂.close_eq_top_iff_mem S).1 <| top_unique <|
      ((J₁.close_eq_top_iff_mem S).2 hS) ▸ h X S, fun h _ _ _ _ hf ↦ h _ hf⟩

/-- Forward evaluation of `GrothendieckTopology.orderIsoUniversalClosureOperator C`. -/
@[simp] theorem orderIsoUniversalClosureOperator_apply (J : GrothendieckTopology C) :
    orderIsoUniversalClosureOperator C J = J.toUniversalClosureOperator := rfl

/-- Inverse evaluation of `GrothendieckTopology.orderIsoUniversalClosureOperator C`. -/
@[simp] theorem orderIsoUniversalClosureOperator_symm_apply (c : UniversalClosureOperator C) :
    (orderIsoUniversalClosureOperator C).symm c = c.toGrothendieckTopology := rfl

namespace UniversalClosureOperator

/-- Complete lattice structure on `UniversalClosureOperator C`, transported across
`GrothendieckTopology.orderIsoUniversalClosureOperator C` without `PartialOrder` diamonds. -/
instance instCompleteLattice : CompleteLattice (UniversalClosureOperator C) :=
  (GrothendieckTopology.orderIsoUniversalClosureOperator C).toGaloisInsertion.liftCompleteLattice

/-- Default universal closure operator (`⊤`, corresponding to the discrete topology). -/
instance instInhabited : Inhabited (UniversalClosureOperator C) := ⟨⊤⟩

/-- Evaluation of the bottom universal closure operator `⊥` on any sieve `S`. -/
@[simp] theorem bot_cl_apply (X : C) (S : Sieve X) :
    (⊥ : UniversalClosureOperator C).cl X S = S := Sieve.ext fun _ f ↦ bot_covers S f

/-- Evaluation of the top universal closure operator `⊤` on any sieve `S`. -/
@[simp] theorem top_cl_apply (X : C) (S : Sieve X) :
    (⊤ : UniversalClosureOperator C).cl X S = ⊤ :=
  Sieve.ext fun _ f ↦ iff_of_true (top_covers S f) (Sieve.top_apply f)

/-- Infima of universal closure operators are computed pointwise on sieves. -/
@[simp] theorem sInf_cl_apply (cs : Set (UniversalClosureOperator C)) (X : C) (S : Sieve X) :
    (sInf cs).cl X S = ⨅ c ∈ cs, c.cl X S := by
  rw [← sInf_image]; ext Y f
  change S.pullback f ∈ sInf (toGrothendieckTopology '' cs) Y ↔ _
  rw [GrothendieckTopology.mem_sInf, Sieve.sInf_apply]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    mem_toGrothendieckTopology_iff, pullback_cl, ← Sieve.mem_iff_pullback_eq_top]

/-- Binary meets of universal closure operators are computed pointwise on sieves. -/
@[simp] theorem inf_cl_apply (c₁ c₂ : UniversalClosureOperator C) (X : C) (S : Sieve X) :
    (c₁ ⊓ c₂).cl X S = c₁.cl X S ⊓ c₂.cl X S := by rw [← sInf_pair, sInf_cl_apply, iInf_pair]

end UniversalClosureOperator

end UniversalClosureOperator

/-! #### Stability of `J.IsClosed` and the frame `J.ClosedSieve X` -/

section ClosedSieve

variable {C : Type u} [Category.{v} C]

/-- The maximal sieve `⊤` on `X` is closed for every Grothendieck topology `J`. -/
@[simp] theorem isClosed_top (J : GrothendieckTopology C) {X : C} :
    J.IsClosed (⊤ : Sieve X) := fun _ f _ ↦ Sieve.top_apply f

/-- Binary intersections of `J`-closed sieves are `J`-closed. -/
theorem IsClosed.inf {J : GrothendieckTopology C} {X : C} {S T : Sieve X}
    (hS : J.IsClosed S) (hT : J.IsClosed T) : J.IsClosed (S ⊓ T) := fun _ f hf ↦ by
  rw [J.covers_iff, Sieve.pullback_inter, J.intersection_covering_iff] at hf
  exact ⟨hS f hf.1, hT f hf.2⟩

/-- Arbitrary infima of `J`-closed sieves are `J`-closed. -/
theorem isClosed_sInf (J : GrothendieckTopology C) {X : C} {𝒮 : Set (Sieve X)}
    (h : ∀ S ∈ 𝒮, J.IsClosed S) : J.IsClosed (sInf 𝒮) :=
  (J.closureOperator X).sInf_isClosed h

/-- If `T : Sieve X` is `J`-closed, then the Heyting implication `S ⇨ T` is `J`-closed for any
sieve `S : Sieve X`. -/
theorem IsClosed.himp {J : GrothendieckTopology C} {X : C} {S T : Sieve X}
    (hT : J.IsClosed T) : J.IsClosed (S ⇨ T) := fun _ f hf Z g hS ↦ by
  apply hT (g ≫ f); rw [J.covers_iff] at hf ⊢
  have hpull : ((S ⇨ T).pullback f).pullback g ∈ J Z := J.pullback_stable g hf
  rwa [← Sieve.pullback_comp, Sieve.pullback_himp, S.pullback_eq_top_of_mem hS, top_himp] at hpull

/-- Closing under `J` commutes with binary intersections of sieves. -/
@[simp] theorem close_inf (J : GrothendieckTopology C) {X : C} (S T : Sieve X) :
    J.close (S ⊓ T) = J.close S ⊓ J.close T := J.toUniversalClosureOperator.cl_inf S T

/-- The type of `J`-closed sieves on an object `X : C`. -/
@[expose]
def ClosedSieve (J : GrothendieckTopology C) (X : C) : Type (max u v) :=
  { S : Sieve X // J.IsClosed S }

/-- Definitional expansion of `GrothendieckTopology.ClosedSieve`. -/
theorem ClosedSieve_def (J : GrothendieckTopology C) (X : C) :
    J.ClosedSieve X = { S : Sieve X // J.IsClosed S } := rfl

/-- Galois insertion between all sieves on `X` and `J`-closed sieves on `X`, sending `S` to
`⟨J.close S, J.close_isClosed S⟩` and forgetting closedness via `Subtype.val`. -/
@[expose]
def giClose (J : GrothendieckTopology C) (X : C) :
    GaloisInsertion (fun S ↦ (⟨J.close S, J.close_isClosed S⟩ : J.ClosedSieve X)) Subtype.val where
  choice S hS := ⟨S, (J.isClosed_iff_close_eq_self S).2 (hS.antisymm (J.le_close S))⟩
  gc _ T := ⟨fun h ↦ (J.le_close _).trans h, fun h ↦ J.le_close_of_isClosed h T.property⟩
  le_l_u S := J.le_close S.val
  choice_eq S hS := Subtype.ext (hS.antisymm (J.le_close S)).symm

namespace ClosedSieve

variable {J : GrothendieckTopology C} {X : C}

/-- Coercion from a `J`-closed sieve on `X` to its underlying `Sieve X`. -/
instance instCoeOut : CoeOut (J.ClosedSieve X) (Sieve X) := ⟨Subtype.val⟩

/-- Underlying sieve of `⟨S, hS⟩ : J.ClosedSieve X`. -/
@[simp] theorem coe_mk (S : Sieve X) (hS : J.IsClosed S) :
    ((⟨S, hS⟩ : J.ClosedSieve X) : Sieve X) = S := rfl

/-- Every `S : J.ClosedSieve X` has a `J`-closed underlying sieve. -/
theorem isClosed (S : J.ClosedSieve X) : J.IsClosed (S : Sieve X) := S.property

/-- Extensionality for `J`-closed sieves via their underlying sieves. -/
@[ext] theorem ext {S T : J.ClosedSieve X} (h : (S : Sieve X) = (T : Sieve X)) : S = T :=
  Subtype.ext h

/-- Partial order on `J.ClosedSieve X` induced by inclusion of underlying sieves. -/
instance instPartialOrder : PartialOrder (J.ClosedSieve X) :=
  PartialOrder.lift (fun S : J.ClosedSieve X ↦ (S : Sieve X)) fun _ _ ↦ ext

/-- The order on `J.ClosedSieve X` agrees with the order on underlying sieves. -/
@[simp, norm_cast]
theorem coe_le_coe {S T : J.ClosedSieve X} : (S : Sieve X) ≤ (T : Sieve X) ↔ S ≤ T := Iff.rfl

/-- Complete lattice structure on `J.ClosedSieve X`, with `⊤`, `⊓`, and `sInf` computed directly in
`Sieve X`, `⊥ = J.close ⊥`, and joins computed by applying `J.close` to joins in `Sieve X`. -/
instance instCompleteLattice : CompleteLattice (J.ClosedSieve X) where
  __ := (inferInstance : PartialOrder (J.ClosedSieve X))
  top := ⟨⊤, J.isClosed_top⟩
  bot := ⟨J.close ⊥, J.close_isClosed ⊥⟩
  inf S T := ⟨S.val ⊓ T.val, S.property.inf T.property⟩
  sup S T := ⟨J.close (S.val ⊔ T.val), J.close_isClosed _⟩
  sInf 𝒮 := ⟨sInf (Subtype.val '' 𝒮), J.isClosed_sInf (by rintro _ ⟨S, _, rfl⟩; exact S.property)⟩
  sSup 𝒮 := ⟨J.close (sSup (Subtype.val '' 𝒮)), J.close_isClosed _⟩
  le_top S := le_top (a := S.val)
  bot_le S := J.le_close_of_isClosed bot_le S.property
  inf_le_left S T := inf_le_left (a := S.val) (b := T.val)
  inf_le_right S T := inf_le_right (a := S.val) (b := T.val)
  le_inf _ _ _ hS hT := le_inf (α := Sieve X) hS hT
  le_sup_left S T := le_sup_left.trans (J.le_close (S.val ⊔ T.val))
  le_sup_right S T := le_sup_right.trans (J.le_close (S.val ⊔ T.val))
  sup_le _ _ R hS hT := J.le_close_of_isClosed (sup_le hS hT) R.property
  isGLB_sInf 𝒮 := ⟨fun S hS ↦ sInf_le (Set.mem_image_of_mem Subtype.val hS),
    fun _ hR ↦ le_sInf (α := Sieve X) (by rintro _ ⟨S, hS, rfl⟩; exact hR hS)⟩
  isLUB_sSup 𝒮 := ⟨fun S hS ↦ (le_sSup (Set.mem_image_of_mem Subtype.val hS)).trans (J.le_close _),
    fun R hR ↦ J.le_close_of_isClosed (sSup_le (by rintro _ ⟨S, hS, rfl⟩; exact hR hS)) R.property⟩

/-- `J`-closed sieves on `X` form a frame (`Order.Frame`), with Heyting implication inherited
directly from `Sieve X` (`(S ⇨ T : J.ClosedSieve X)` has underlying sieve `S.1 ⇨ T.1`). -/
instance instFrame : Order.Frame (J.ClosedSieve X) where
  __ := (inferInstance : CompleteLattice (J.ClosedSieve X))
  himp S T := ⟨S.val ⇨ T.val, T.property.himp⟩
  compl S := ⟨S.val ⇨ J.close ⊥, (J.close_isClosed ⊥).himp⟩
  le_himp_iff _ _ _ := le_himp_iff (α := Sieve X)
  himp_bot _ := rfl

/-- Default `J`-closed sieve (`⊤`). -/
instance instInhabited : Inhabited (J.ClosedSieve X) := ⟨⊤⟩

/-- Underlying sieve of `⊤ : J.ClosedSieve X`. -/
@[simp, norm_cast] theorem coe_top : ((⊤ : J.ClosedSieve X) : Sieve X) = ⊤ := rfl

/-- Underlying sieve of `⊥ : J.ClosedSieve X`. -/
@[simp] theorem coe_bot : ((⊥ : J.ClosedSieve X) : Sieve X) = J.close ⊥ := rfl

/-- Underlying sieve of a binary meet `S ⊓ T` in `J.ClosedSieve X`. -/
@[simp, norm_cast] theorem coe_inf (S T : J.ClosedSieve X) :
    ((S ⊓ T : J.ClosedSieve X) : Sieve X) = (S : Sieve X) ⊓ (T : Sieve X) := rfl

/-- Underlying sieve of a binary join `S ⊔ T` in `J.ClosedSieve X`. -/
@[simp] theorem coe_sup (S T : J.ClosedSieve X) :
    ((S ⊔ T : J.ClosedSieve X) : Sieve X) = J.close ((S : Sieve X) ⊔ (T : Sieve X)) := rfl

/-- Underlying sieve of an arbitrary infimum `sInf 𝒮` in `J.ClosedSieve X`. -/
@[simp] theorem coe_sInf (𝒮 : Set (J.ClosedSieve X)) :
    ((sInf 𝒮 : J.ClosedSieve X) : Sieve X) = sInf (Subtype.val '' 𝒮) := rfl

/-- Underlying sieve of an arbitrary supremum `sSup 𝒮` in `J.ClosedSieve X`. -/
@[simp] theorem coe_sSup (𝒮 : Set (J.ClosedSieve X)) :
    ((sSup 𝒮 : J.ClosedSieve X) : Sieve X) = J.close (sSup (Subtype.val '' 𝒮)) := rfl

/-- Underlying sieve of a Heyting implication `S ⇨ T` in `J.ClosedSieve X`. -/
@[simp, norm_cast] theorem coe_himp (S T : J.ClosedSieve X) :
    ((S ⇨ T : J.ClosedSieve X) : Sieve X) = (S : Sieve X) ⇨ (T : Sieve X) := rfl

/-- Underlying sieve of the Heyting pseudocomplement `Sᶜ` in `J.ClosedSieve X`. -/
@[simp] theorem coe_compl (S : J.ClosedSieve X) :
    ((Sᶜ : J.ClosedSieve X) : Sieve X) = (S : Sieve X) ⇨ J.close ⊥ := rfl

end ClosedSieve

/-- Sieve `J`-closure packaged as a frame homomorphism `FrameHom (Sieve X) (J.ClosedSieve X)`. -/
@[expose]
def closeFrameHom (J : GrothendieckTopology C) (X : C) : FrameHom (Sieve X) (J.ClosedSieve X) where
  toFun S := (⟨J.close S, J.close_isClosed S⟩ : J.ClosedSieve X)
  map_inf' S T := ClosedSieve.ext (J.close_inf S T)
  map_top' := ClosedSieve.ext (J.toUniversalClosureOperator.cl_top X)
  map_sSup' 𝒮 := ClosedSieve.ext <| by
    rw [ClosedSieve.coe_sSup]
    refine le_antisymm
      ((J.closureOperator X).monotone <| sSup_le fun S hS ↦ (J.le_close S).trans <|
        le_sSup ⟨(⟨J.close S, J.close_isClosed S⟩ : J.ClosedSieve X), ⟨S, hS, rfl⟩, rfl⟩)
      (J.le_close_of_isClosed (sSup_le <| by
        rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
        exact (J.closureOperator X).monotone (le_sSup hS)) (J.close_isClosed _))

/-- Definitional expansion of `GrothendieckTopology.closeFrameHom`. -/
theorem closeFrameHom_def (J : GrothendieckTopology C) (X : C) :
    ⇑(J.closeFrameHom X) =
      fun S : Sieve X ↦ (⟨J.close S, J.close_isClosed S⟩ : J.ClosedSieve X) := rfl

/-- Underlying sieve of `J.closeFrameHom X S`. -/
@[simp, grind =]
theorem coe_closeFrameHom_apply (J : GrothendieckTopology C) (X : C) (S : Sieve X) :
    ((J.closeFrameHom X S : J.ClosedSieve X) : Sieve X) = J.close S := rfl

/-- `GrothendieckTopology.closeFrameHom J X` is surjective onto `J.ClosedSieve X`. -/
theorem closeFrameHom_surjective (J : GrothendieckTopology C) (X : C) :
    Function.Surjective (J.closeFrameHom X) :=
  fun S ↦ ⟨S.val, ClosedSieve.ext ((J.isClosed_iff_close_eq_self S.val).1 S.property)⟩

end ClosedSieve

end GrothendieckTopology

/-! ### 3. Lawvere–Tierney topologies on `Functor.sieves C` and triality -/

namespace Presheaf

section LawvereTierney

variable {C : Type u} [Category.{v} C]

/-- A Lawvere–Tierney topology (local operator) on the presheaf subobject classifier
`Functor.sieves C` is a natural endomorphism `hom : Functor.sieves C ⟶ Functor.sieves C`
preserving truth (`Presheaf.truth C`), idempotent under composition, and preserving binary meets of
sieves at each object. -/
structure LawvereTierney (C : Type u) [Category.{v} C] where
  /-- The underlying natural endomorphism of `Functor.sieves C`. -/
  hom : Functor.sieves C ⟶ Functor.sieves C
  /-- Preservation of the truth morphism `Presheaf.truth C`. -/
  comp_truth : Presheaf.truth C ≫ hom = Presheaf.truth C
  /-- Idempotence `hom ≫ hom = hom`. -/
  idem : hom ≫ hom = hom
  /-- Preservation of binary intersections of sieves at every object `X : Cᵒᵖ`. -/
  map_inf : ∀ {X : Cᵒᵖ} (S T : Sieve X.unop), hom.app X (S ⊓ T) = hom.app X S ⊓ hom.app X T

namespace LawvereTierney

/-- Extensionality of Lawvere–Tierney topologies via their underlying natural endomorphism. -/
theorem ext_hom {j₁ j₂ : LawvereTierney C} (h : j₁.hom = j₂.hom) : j₁ = j₂ := by
  cases j₁; cases j₂; congr

/-- Componentwise extensionality for Lawvere–Tierney topologies on sieves. -/
@[ext] theorem ext {j₁ j₂ : LawvereTierney C}
    (h : ∀ {X : Cᵒᵖ} (S : Sieve X.unop), j₁.hom.app X S = j₂.hom.app X S) : j₁ = j₂ :=
  ext_hom <| NatTrans.ext <| funext fun X ↦ ConcreteCategory.hom_ext _ _ (h (X := X))

/-- Componentwise binary-meet preservation of a Lawvere–Tierney topology. -/
@[simp] theorem app_inf (j : LawvereTierney C) {X : Cᵒᵖ} (S T : Sieve X.unop) :
    j.hom.app X (S ⊓ T) = j.hom.app X S ⊓ j.hom.app X T := j.map_inf S T

/-- Every Lawvere–Tierney topology fixes the maximal sieve `⊤` at each object. -/
@[simp] theorem app_top (j : LawvereTierney C) (X : Cᵒᵖ) : j.hom.app X ⊤ = ⊤ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app j.comp_truth X) PUnit.unit

/-- Componentwise idempotence of a Lawvere–Tierney topology. -/
@[simp] theorem app_idem (j : LawvereTierney C) (X : Cᵒᵖ) (S : Sieve X.unop) :
    j.hom.app X (j.hom.app X S) = j.hom.app X S :=
  ConcreteCategory.congr_hom (NatTrans.congr_app j.idem X) S

/-- Naturality of a Lawvere–Tierney topology unpacked as commutation with sieve pullback. -/
theorem pullback_app (j : LawvereTierney C) {X Y : C} (f : Y ⟶ X) (S : Sieve X) :
    (j.hom.app (op X) S).pullback f = j.hom.app (op Y) (S.pullback f) :=
  (NatTrans.naturality_apply j.hom f.op S).symm

/-- Every Lawvere–Tierney topology is automatically monotone at each object, deduced solely from
binary-meet preservation `map_inf`. -/
@[gcongr] theorem monotone_app (j : LawvereTierney C) (X : Cᵒᵖ) : Monotone (j.hom.app X) :=
  fun (S : Sieve X.unop) (T : Sieve X.unop) hST ↦
    ((congrArg (j.hom.app X) (inf_of_le_left hST).symm).trans (j.map_inf S T)).trans_le inf_le_right

/-- Every Lawvere–Tierney topology is automatically inflationary (`S ≤ j.hom.app X S`), deduced
from naturality of `j.hom` along arrows `f` in `S` together with `app_top`. -/
theorem le_app (j : LawvereTierney C) (X : Cᵒᵖ) (S : Sieve X.unop) : S ≤ j.hom.app X S :=
  fun Y f hf ↦ by
    let R : Sieve X.unop := j.hom.app (op X.unop) S
    change R f
    rw [Sieve.mem_iff_pullback_eq_top, j.pullback_app f S, S.pullback_eq_top_of_mem hf]
    exact j.app_top (op Y)

/-- Pointwise partial order on Lawvere–Tierney topologies on `Functor.sieves C`. -/
instance instPartialOrder : PartialOrder (LawvereTierney C) where
  le j₁ j₂ := ∀ {X : Cᵒᵖ} (S : Sieve X.unop), j₁.hom.app X S ≤ j₂.hom.app X S
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ _ S := (h₁₂ S).trans (h₂₃ S)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun S ↦ (h₁₂ S).antisymm (h₂₁ S)

/-- Definitional characterization of the pointwise order on Lawvere–Tierney topologies. -/
theorem le_def {j₁ j₂ : LawvereTierney C} :
    j₁ ≤ j₂ ↔ ∀ {X : Cᵒᵖ} (S : Sieve X.unop), j₁.hom.app X S ≤ j₂.hom.app X S := Iff.rfl

/-- The universal closure operator induced by a Lawvere–Tierney topology `j`. -/
@[expose]
def toUniversalClosureOperator (j : LawvereTierney C) :
    GrothendieckTopology.UniversalClosureOperator C where
  cl X :=
    { toFun S := j.hom.app (op X) S
      monotone' := j.monotone_app (op X)
      le_closure' := j.le_app (op X)
      idempotent' := j.app_idem (op X) }
  pullback_cl _ _ f S := (j.pullback_app f S).symm

/-- Definitional expansion of `Presheaf.LawvereTierney.toUniversalClosureOperator`. -/
theorem toUniversalClosureOperator_def (j : LawvereTierney C) (X : C) :
    ⇑(j.toUniversalClosureOperator.cl X) = j.hom.app (op X) := rfl

/-- Evaluation of `j.toUniversalClosureOperator.cl X` on a sieve `S : Sieve X`. -/
@[simp, grind =]
theorem toUniversalClosureOperator_cl_apply (j : LawvereTierney C) (X : C) (S : Sieve X) :
    j.toUniversalClosureOperator.cl X S = j.hom.app (op X) S := rfl

end LawvereTierney

end LawvereTierney

end Presheaf

/-! #### Triality order isomorphisms and complete lattice on `Presheaf.LawvereTierney C` -/

namespace GrothendieckTopology

section Triality

variable {C : Type u} [Category.{v} C]

namespace UniversalClosureOperator

/-- The Lawvere–Tierney topology on `Functor.sieves C` induced by a universal closure operator `c`.
-/
@[expose]
def toLawvereTierney (c : UniversalClosureOperator C) : Presheaf.LawvereTierney C where
  hom :=
    { app X := ↾fun S ↦ c.cl X.unop S
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun S ↦ c.pullback_cl f.unop S }
  comp_truth := NatTrans.ext <| funext fun X ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ c.cl_top X.unop
  idem := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun S ↦ c.cl_idem S
  map_inf S T := c.cl_inf S T

/-- Definitional expansion of `UniversalClosureOperator.toLawvereTierney`. -/
theorem toLawvereTierney_def (c : UniversalClosureOperator C) (X : Cᵒᵖ) :
    c.toLawvereTierney.hom.app X = ↾fun S ↦ c.cl X.unop S := rfl

/-- Evaluation of `c.toLawvereTierney.hom.app X` on a sieve `S`. -/
@[simp, grind =]
theorem toLawvereTierney_hom_app (c : UniversalClosureOperator C) (X : Cᵒᵖ) (S : Sieve X.unop) :
    c.toLawvereTierney.hom.app X S = c.cl X.unop S := rfl

variable (C) in
/-- Order isomorphism between universal closure operators on sieves in `C` and Lawvere–Tierney
topologies on `Functor.sieves C`. -/
@[expose]
def orderIsoLawvereTierney :
    UniversalClosureOperator C ≃o Presheaf.LawvereTierney C where
  toFun := toLawvereTierney
  invFun := Presheaf.LawvereTierney.toUniversalClosureOperator
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := Presheaf.LawvereTierney.ext fun _ ↦ rfl
  map_rel_iff' := ⟨fun h _ S ↦ h S, fun h {X} S ↦ h X.unop S⟩

/-- Forward evaluation of `UniversalClosureOperator.orderIsoLawvereTierney C`. -/
@[simp] theorem orderIsoLawvereTierney_apply (c : UniversalClosureOperator C) :
    orderIsoLawvereTierney C c = c.toLawvereTierney := rfl

/-- Inverse evaluation of `UniversalClosureOperator.orderIsoLawvereTierney C`. -/
@[simp] theorem orderIsoLawvereTierney_symm_apply (j : Presheaf.LawvereTierney C) :
    (orderIsoLawvereTierney C).symm j = j.toUniversalClosureOperator := rfl

end UniversalClosureOperator

/-- The Lawvere–Tierney topology on `Functor.sieves C` associated to a Grothendieck topology `J`. -/
@[expose]
def toLawvereTierney (J : GrothendieckTopology C) : Presheaf.LawvereTierney C :=
  J.toUniversalClosureOperator.toLawvereTierney

/-- Definitional expansion of `GrothendieckTopology.toLawvereTierney`. -/
theorem toLawvereTierney_def (J : GrothendieckTopology C) :
    J.toLawvereTierney = J.toUniversalClosureOperator.toLawvereTierney := rfl

/-- Evaluation of `J.toLawvereTierney.hom.app X` on a sieve `S`. -/
@[simp, grind =]
theorem toLawvereTierney_hom_app (J : GrothendieckTopology C) (X : Cᵒᵖ) (S : Sieve X.unop) :
    J.toLawvereTierney.hom.app X S = J.close S := rfl

variable (C) in
/-- Order isomorphism between Grothendieck topologies on `C` and Lawvere–Tierney topologies on the
presheaf subobject classifier `Functor.sieves C`. -/
@[expose]
def orderIsoLawvereTierney :
    GrothendieckTopology C ≃o Presheaf.LawvereTierney C :=
  (orderIsoUniversalClosureOperator C).trans (UniversalClosureOperator.orderIsoLawvereTierney C)

/-- Forward evaluation of `GrothendieckTopology.orderIsoLawvereTierney C`. -/
@[simp] theorem orderIsoLawvereTierney_apply (J : GrothendieckTopology C) :
    orderIsoLawvereTierney C J = J.toLawvereTierney := rfl

/-- Inverse evaluation of `GrothendieckTopology.orderIsoLawvereTierney C`. -/
@[simp] theorem orderIsoLawvereTierney_symm_apply (j : Presheaf.LawvereTierney C) :
    (orderIsoLawvereTierney C).symm j = j.toUniversalClosureOperator.toGrothendieckTopology := rfl

/-- Membership of `S : Sieve X` in `(orderIsoLawvereTierney C).symm j X` is equivalent to
`j.hom.app (op X) S = ⊤`. -/
theorem mem_orderIsoLawvereTierney_symm_iff (j : Presheaf.LawvereTierney C) {X : C}
    (S : Sieve X) : S ∈ (orderIsoLawvereTierney C).symm j X ↔ j.hom.app (op X) S = ⊤ := Iff.rfl

/-- When `C` is nonempty, `GrothendieckTopology C` is nontrivial (`⊥ < ⊤`). -/
instance instNontrivial [Nonempty C] : Nontrivial (GrothendieckTopology C) :=
  ⟨⟨⊥, ⊤, (bot_lt_top_iff_nonempty.2 ‹Nonempty C›).ne⟩⟩

namespace UniversalClosureOperator

/-- When `C` is nonempty, `GrothendieckTopology.UniversalClosureOperator C` is nontrivial (`⊥ < ⊤`).
-/
instance instNontrivial [Nonempty C] : Nontrivial (UniversalClosureOperator C) :=
  (GrothendieckTopology.orderIsoUniversalClosureOperator C).toEquiv.symm.nontrivial

end UniversalClosureOperator

end Triality

end GrothendieckTopology

namespace Presheaf.LawvereTierney

section CompleteLatticeAndWitnesses

variable {C : Type u} [Category.{v} C]

/-- Complete lattice structure on `Presheaf.LawvereTierney C`, transported across
`GrothendieckTopology.UniversalClosureOperator.orderIsoLawvereTierney C` without `PartialOrder`
diamonds. -/
instance instCompleteLattice : CompleteLattice (LawvereTierney C) :=
  (GrothendieckTopology.UniversalClosureOperator.orderIsoLawvereTierney
    C).toGaloisInsertion.liftCompleteLattice

/-- Default Lawvere–Tierney topology (`⊤`, corresponding to the discrete Grothendieck topology). -/
instance instInhabited : Inhabited (LawvereTierney C) := ⟨⊤⟩

/-- Evaluation of the bottom Lawvere–Tierney topology `⊥` on any sieve `S`. -/
@[simp] theorem bot_hom_app (X : Cᵒᵖ) (S : Sieve X.unop) :
    (⊥ : LawvereTierney C).hom.app X S = S :=
  GrothendieckTopology.UniversalClosureOperator.bot_cl_apply X.unop S

/-- Evaluation of the top Lawvere–Tierney topology `⊤` on any sieve `S`. -/
@[simp] theorem top_hom_app (X : Cᵒᵖ) (S : Sieve X.unop) :
    (⊤ : LawvereTierney C).hom.app X S = ⊤ :=
  GrothendieckTopology.UniversalClosureOperator.top_cl_apply X.unop S

/-- Binary meets of Lawvere–Tierney topologies are computed pointwise on sieves. -/
@[simp] theorem inf_hom_app (j₁ j₂ : LawvereTierney C) (X : Cᵒᵖ) (S : Sieve X.unop) :
    (j₁ ⊓ j₂).hom.app X S = j₁.hom.app X S ⊓ j₂.hom.app X S :=
  GrothendieckTopology.UniversalClosureOperator.inf_cl_apply
    j₁.toUniversalClosureOperator j₂.toUniversalClosureOperator X.unop S

/-- Arbitrary infima of Lawvere–Tierney topologies are computed pointwise on sieves. -/
@[simp] theorem sInf_hom_app (js : Set (LawvereTierney C)) (X : Cᵒᵖ) (S : Sieve X.unop) :
    (sInf js).hom.app X S = ⨅ j ∈ js, j.hom.app X S := by
  change (sInf (toUniversalClosureOperator '' js)).cl X.unop S = _
  rw [GrothendieckTopology.UniversalClosureOperator.sInf_cl_apply, iInf_image]
  rfl

/-- When `C` is nonempty, `Presheaf.LawvereTierney C` is nontrivial (`⊥ < ⊤`); in particular,
`Presheaf.LawvereTierney (Fin 2)` is `[Nontrivial]`. -/
instance instNontrivial [Nonempty C] : Nontrivial (LawvereTierney C) :=
  (GrothendieckTopology.orderIsoLawvereTierney C).toEquiv.symm.nontrivial

/-- Constant-`⊥` natural endomorphism of `Functor.sieves (Fin 2)`, serving as an explicit
non-example of a Lawvere–Tierney topology (it is idempotent and preserves binary meets, but fails
to preserve `Presheaf.truth (Fin 2)`). -/
@[expose]
def constBotSievesEndFinTwo : Functor.sieves (Fin 2) ⟶ Functor.sieves (Fin 2) where
  app _ := ↾fun _ ↦ ⊥
  naturality _ _ _ := rfl

/-- Evaluation of `constBotSievesEndFinTwo` on any object and sieve. -/
@[simp] theorem constBotSievesEndFinTwo_app (X : (Fin 2)ᵒᵖ) (S : Sieve X.unop) :
    constBotSievesEndFinTwo.app X S = ⊥ := rfl

/-- `constBotSievesEndFinTwo` is not the underlying endomorphism of any Lawvere–Tierney topology on
`Fin 2`. -/
theorem not_exists_lawvereTierney_constBotSievesEndFinTwo :
    ¬ ∃ j : LawvereTierney (Fin 2), j.hom = constBotSievesEndFinTwo := fun ⟨j, hj⟩ ↦
  bot_ne_top ((constBotSievesEndFinTwo_app (op 0) ⊤).symm.trans (hj ▸ j.app_top (op 0)))

/-- Non-tautology witness on `Fin 2`: there exists an endomorphism of `Functor.sieves (Fin 2)` that
does not arise from any Lawvere–Tierney topology. -/
theorem exists_natTrans_not_lawvereTierney :
    ∃ η : Functor.sieves (Fin 2) ⟶ Functor.sieves (Fin 2),
      ¬ ∃ j : LawvereTierney (Fin 2), j.hom = η :=
  ⟨constBotSievesEndFinTwo, not_exists_lawvereTierney_constBotSievesEndFinTwo⟩

end CompleteLatticeAndWitnesses

end Presheaf.LawvereTierney

/-! ### 4. Bridge to `Subobject.LawvereTierneyModality` and `Subobject.UniversalSubobjectClosure` -/

section ClassifierBridge

variable {C : Type u} [Category.{v} C]

/-- At each object `X : Cᵒᵖ`, `(Presheaf.classifier C).conjHom.app X` evaluates on
`FunctorToTypes.prodMk S₁ S₂` as the sieve intersection `S₁ ⊓ S₂`. -/
@[simp]
theorem Presheaf.conjHom_classifier_app (X : Cᵒᵖ) (S₁ S₂ : Sieve X.unop) :
    ((Presheaf.classifier C).conjHom.app X
        (FunctorToTypes.prodMk (F := (Presheaf.classifier C).Ω)
          (G := (Presheaf.classifier C).Ω)
          (S₁ : (Presheaf.classifier C).Ω.obj X)
          (S₂ : (Presheaf.classifier C).Ω.obj X)) : Sieve X.unop) =
      S₁ ⊓ S₂ := by
  let Ω := (Presheaf.classifier C).Ω
  let fst : Ω ⨯ Ω ⟶ Ω := Limits.prod.fst
  let snd : Ω ⨯ Ω ⟶ Ω := Limits.prod.snd
  let x : (Ω ⨯ Ω).obj X :=
    FunctorToTypes.prodMk (F := Ω) (G := Ω) (S₁ : Ω.obj X) (S₂ : Ω.obj X)
  have hx₁ : (fst.app X x : Sieve X.unop) = S₁ :=
    FunctorToTypes.prodMk_fst (F := Ω) (G := Ω) (S₁ : Ω.obj X) (S₂ : Ω.obj X)
  have hx₂ : (snd.app X x : Sieve X.unop) = S₂ :=
    FunctorToTypes.prodMk_snd (F := Ω) (G := Ω) (S₁ : Ω.obj X) (S₂ : Ω.obj X)
  refine Sieve.ext fun {Y} f ↦ ?_
  rw [Subobject.Classifier.conjHom, Presheaf.classifier_χ, Presheaf.χ]
  dsimp only [TypeCat.Fun.toFun_apply]
  have hnat₁ : (fst.app (op Y) ((Ω ⨯ Ω).map f.op x) : Sieve Y) = S₁.pullback f := by
    have hn : (fst.app (op Y) ((Ω ⨯ Ω).map f.op x) : Sieve Y) =
        (Ω.map f.op (fst.app X x) : Sieve Y) := by
      simp
    rw [hn, hx₁]; rfl
  have hnat₂ : (snd.app (op Y) ((Ω ⨯ Ω).map f.op x) : Sieve Y) = S₂.pullback f := by
    have hn : (snd.app (op Y) ((Ω ⨯ Ω).map f.op x) : Sieve Y) =
        (Ω.map f.op (snd.app X x) : Sieve Y) := by
      simp
    rw [hn, hx₂]; rfl
  have htruth₁ : (fst.app (op Y) ((Limits.prod.lift (Presheaf.classifier C).truth
      (Presheaf.classifier C).truth).app (op Y) PUnit.unit) : Sieve Y) = (⊤ : Sieve Y) := by
    have ht : (fst.app (op Y) ((Limits.prod.lift (Presheaf.classifier C).truth
        (Presheaf.classifier C).truth).app (op Y) PUnit.unit) : Sieve Y) =
        ((Presheaf.classifier C).truth.app (op Y) PUnit.unit : Sieve Y) := by
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
        (Limits.prod.lift_fst (Presheaf.classifier C).truth (Presheaf.classifier C).truth)
        (op Y)) PUnit.unit
      exact hc
    exact ht.trans (by rw [Presheaf.classifier_truth]; rfl)
  have htruth₂ : (snd.app (op Y) ((Limits.prod.lift (Presheaf.classifier C).truth
      (Presheaf.classifier C).truth).app (op Y) PUnit.unit) : Sieve Y) = (⊤ : Sieve Y) := by
    have ht : (snd.app (op Y) ((Limits.prod.lift (Presheaf.classifier C).truth
        (Presheaf.classifier C).truth).app (op Y) PUnit.unit) : Sieve Y) =
        ((Presheaf.classifier C).truth.app (op Y) PUnit.unit : Sieve Y) := by
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
        (Limits.prod.lift_snd (Presheaf.classifier C).truth (Presheaf.classifier C).truth)
        (op Y)) PUnit.unit
      exact hc
    exact ht.trans (by rw [Presheaf.classifier_truth]; rfl)
  constructor
  · rintro ⟨_, hx⟩
    have hfst := (congrArg (fun z ↦ (fst.app (op Y) z : Sieve Y)) hx).trans htruth₁
    have hsnd := (congrArg (fun z ↦ (snd.app (op Y) z : Sieve Y)) hx).trans htruth₂
    exact ⟨(Sieve.mem_iff_pullback_eq_top f).2 (hnat₁.symm.trans hfst),
      (Sieve.mem_iff_pullback_eq_top f).2 (hnat₂.symm.trans hsnd)⟩
  · rintro ⟨hf₁, hf₂⟩
    refine ⟨PUnit.unit, FunctorToTypes.prod_ext' Ω Ω (op Y) _ _ ?_ ?_⟩
    · exact hnat₁.trans (((Sieve.mem_iff_pullback_eq_top f).1 hf₁).trans htruth₁.symm)
    · exact hnat₂.trans (((Sieve.mem_iff_pullback_eq_top f).1 hf₂).trans htruth₂.symm)

namespace Presheaf.LawvereTierney

/-- Convert a `Presheaf.LawvereTierney C` topology into an internal
`Subobject.LawvereTierneyModality (Presheaf.classifier C)`. -/
@[expose]
noncomputable def toLawvereTierneyModality (j : LawvereTierney C) :
    Subobject.LawvereTierneyModality (Presheaf.classifier C) where
  hom := j.hom
  truth_comp := j.comp_truth
  idem := j.idem
  conjHom_comp := by
    let Ω := (Presheaf.classifier C).Ω
    let fst : Ω ⨯ Ω ⟶ Ω := Limits.prod.fst
    let snd : Ω ⨯ Ω ⟶ Ω := Limits.prod.snd
    let jhom : Ω ⟶ Ω := j.hom
    ext X x
    let s₁ : Sieve X.unop := fst.app X x
    let s₂ : Sieve X.unop := snd.app X x
    let js₁ : Sieve X.unop := jhom.app X (fst.app X x)
    let js₂ : Sieve X.unop := jhom.app X (snd.app X x)
    have hx : x = FunctorToTypes.prodMk (F := Ω) (G := Ω) (fst.app X x) (snd.app X x) :=
      FunctorToTypes.prod_ext' Ω Ω X _ _
        (FunctorToTypes.prodMk_fst (F := Ω) (G := Ω) _ _).symm
        (FunctorToTypes.prodMk_snd (F := Ω) (G := Ω) _ _).symm
    have hmap : (Limits.prod.map jhom jhom).app X x =
        FunctorToTypes.prodMk (F := Ω) (G := Ω)
          (jhom.app X (fst.app X x)) (jhom.app X (snd.app X x)) := by
      refine FunctorToTypes.prod_ext' Ω Ω X _ _ ?_ ?_
      · rw [FunctorToTypes.prodMk_fst]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (Limits.prod.map_fst jhom jhom) X) x
      · rw [FunctorToTypes.prodMk_snd]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (Limits.prod.map_snd jhom jhom) X) x
    have hlhs : ((Presheaf.classifier C).conjHom.app X x : Sieve X.unop) = s₁ ⊓ s₂ :=
      (congrArg (fun z ↦ ((Presheaf.classifier C).conjHom.app X z : Sieve X.unop)) hx).trans
        (Presheaf.conjHom_classifier_app X s₁ s₂)
    have hrhs : ((Presheaf.classifier C).conjHom.app X
          ((Limits.prod.map jhom jhom).app X x) : Sieve X.unop) = js₁ ⊓ js₂ :=
      (congrArg (fun z ↦ ((Presheaf.classifier C).conjHom.app X z : Sieve X.unop)) hmap).trans
        (Presheaf.conjHom_classifier_app X js₁ js₂)
    change (j.hom.app X ((Presheaf.classifier C).conjHom.app X x) : Sieve X.unop) =
      ((Presheaf.classifier C).conjHom.app X ((Limits.prod.map jhom jhom).app X x) :
        Sieve X.unop)
    exact (congrArg (j.hom.app X) hlhs).trans ((j.app_inf s₁ s₂).trans hrhs.symm)

/-- Underlying endomorphism of `j.toLawvereTierneyModality`. -/
@[simp] theorem toLawvereTierneyModality_hom (j : LawvereTierney C) :
    j.toLawvereTierneyModality.hom = j.hom := rfl

/-- Reconstruct a `Presheaf.LawvereTierney C` topology from an internal
`Subobject.LawvereTierneyModality (Presheaf.classifier C)`. -/
@[expose]
noncomputable def ofLawvereTierneyModality
    (j : Subobject.LawvereTierneyModality (Presheaf.classifier C)) : LawvereTierney C where
  hom := j.hom
  comp_truth := j.truth_comp
  idem := j.idem
  map_inf {X} S T := by
    let Ω := (Presheaf.classifier C).Ω
    let fst : Ω ⨯ Ω ⟶ Ω := Limits.prod.fst
    let snd : Ω ⨯ Ω ⟶ Ω := Limits.prod.snd
    let x : (Ω ⨯ Ω).obj X :=
      FunctorToTypes.prodMk (F := Ω) (G := Ω) (S : Ω.obj X) (T : Ω.obj X)
    let jS : Sieve X.unop := j.hom.app X (S : Ω.obj X)
    let jT : Sieve X.unop := j.hom.app X (T : Ω.obj X)
    have hmap : (Limits.prod.map j.hom j.hom).app X x =
        FunctorToTypes.prodMk (F := Ω) (G := Ω)
          (j.hom.app X (S : Ω.obj X)) (j.hom.app X (T : Ω.obj X)) := by
      refine FunctorToTypes.prod_ext' Ω Ω X _ _ ?_ ?_
      · rw [FunctorToTypes.prodMk_fst]
        have h1 : (fst.app X ((Limits.prod.map j.hom j.hom).app X x) : Sieve X.unop) =
            (j.hom.app X (fst.app X x) : Sieve X.unop) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.prod.map_fst j.hom j.hom) X) x
        have hx₁ : fst.app X x = (S : Ω.obj X) :=
          FunctorToTypes.prodMk_fst (F := Ω) (G := Ω) (S : Ω.obj X) (T : Ω.obj X)
        exact h1.trans (congrArg (j.hom.app X) hx₁)
      · rw [FunctorToTypes.prodMk_snd]
        have h2 : (snd.app X ((Limits.prod.map j.hom j.hom).app X x) : Sieve X.unop) =
            (j.hom.app X (snd.app X x) : Sieve X.unop) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.prod.map_snd j.hom j.hom) X) x
        have hx₂ : snd.app X x = (T : Ω.obj X) :=
          FunctorToTypes.prodMk_snd (F := Ω) (G := Ω) (S : Ω.obj X) (T : Ω.obj X)
        exact h2.trans (congrArg (j.hom.app X) hx₂)
    have hlhs : ((Presheaf.classifier C).conjHom.app X x : Sieve X.unop) = S ⊓ T :=
      Presheaf.conjHom_classifier_app X S T
    have hrhs : ((Presheaf.classifier C).conjHom.app X
          ((Limits.prod.map j.hom j.hom).app X x) : Sieve X.unop) = jS ⊓ jT :=
      (congrArg (fun z ↦ ((Presheaf.classifier C).conjHom.app X z : Sieve X.unop)) hmap).trans
        (Presheaf.conjHom_classifier_app X jS jT)
    have hcomp : (j.hom.app X ((Presheaf.classifier C).conjHom.app X x) : Sieve X.unop) =
        ((Presheaf.classifier C).conjHom.app X ((Limits.prod.map j.hom j.hom).app X x) :
          Sieve X.unop) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app j.conjHom_comp X) x
    exact (congrArg (j.hom.app X) hlhs).symm.trans (hcomp.trans hrhs)

/-- Underlying endomorphism of `ofLawvereTierneyModality j`. -/
@[simp] theorem ofLawvereTierneyModality_hom
    (j : Subobject.LawvereTierneyModality (Presheaf.classifier C)) :
    (ofLawvereTierneyModality j).hom = j.hom := rfl

variable (C) in
/-- Canonical order isomorphism between `Presheaf.LawvereTierney C` and internal Lawvere–Tierney
modalities `Subobject.LawvereTierneyModality (Presheaf.classifier C)`. -/
@[expose]
noncomputable def orderIsoLawvereTierneyModality :
    LawvereTierney C ≃o Subobject.LawvereTierneyModality (Presheaf.classifier C) where
  toFun := toLawvereTierneyModality
  invFun := ofLawvereTierneyModality
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := Subobject.LawvereTierneyModality.ext rfl
  map_rel_iff' {j₁ j₂} := by
    rw [Subobject.LawvereTierneyModality.le_iff_conjHom]
    let Ω := (Presheaf.classifier C).Ω
    let j₁hom : Ω ⟶ Ω := j₁.hom
    let j₂hom : Ω ⟶ Ω := j₂.hom
    have hconj_lift : ∀ (X : Cᵒᵖ) (S : Sieve X.unop),
        ((Presheaf.classifier C).conjHom.app X
            ((Limits.prod.lift j₁hom j₂hom).app X (S : Ω.obj X)) : Sieve X.unop) =
          (j₁.hom.app X S : Sieve X.unop) ⊓ (j₂.hom.app X S : Sieve X.unop) := fun X S ↦ by
      let s₁ : Sieve X.unop := j₁.hom.app X S
      let s₂ : Sieve X.unop := j₂.hom.app X S
      have hlift : (Limits.prod.lift j₁hom j₂hom).app X (S : Ω.obj X) =
          FunctorToTypes.prodMk (F := Ω) (G := Ω) (s₁ : Ω.obj X) (s₂ : Ω.obj X) := by
        refine FunctorToTypes.prod_ext' Ω Ω X _ _ ?_ ?_
        · exact (ConcreteCategory.congr_hom
            (NatTrans.congr_app (Limits.prod.lift_fst j₁hom j₂hom) X) (S : Ω.obj X)).trans
            (FunctorToTypes.prodMk_fst (F := Ω) (G := Ω) (s₁ : Ω.obj X) (s₂ : Ω.obj X)).symm
        · exact (ConcreteCategory.congr_hom
            (NatTrans.congr_app (Limits.prod.lift_snd j₁hom j₂hom) X) (S : Ω.obj X)).trans
            (FunctorToTypes.prodMk_snd (F := Ω) (G := Ω) (s₁ : Ω.obj X) (s₂ : Ω.obj X)).symm
      exact (congrArg (fun z ↦ ((Presheaf.classifier C).conjHom.app X z : Sieve X.unop))
        hlift).trans (Presheaf.conjHom_classifier_app X s₁ s₂)
    refine ⟨fun h {X} S ↦ ?_, fun h ↦ ?_⟩
    · have hconj : ((Presheaf.classifier C).conjHom.app X
          ((Limits.prod.lift j₁hom j₂hom).app X (S : Ω.obj X)) : Sieve X.unop) =
          (j₁.hom.app X S : Sieve X.unop) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h X) (S : Ω.obj X)
      exact inf_eq_left.1 ((hconj_lift X S).symm.trans hconj)
    · ext X S
      let S' : Sieve X.unop := S
      have hcomp : (j₁.hom.app X S' : Sieve X.unop) ⊓ (j₂.hom.app X S' : Sieve X.unop) =
          (j₁.hom.app X S' : Sieve X.unop) := inf_eq_left.2 (h S')
      change ((Limits.prod.lift j₁hom j₂hom ≫ (Presheaf.classifier C).conjHom).app X S :
          Sieve X.unop) = (j₁.hom.app X S' : Sieve X.unop)
      exact (hconj_lift X S').trans hcomp

/-- Forward evaluation of `Presheaf.LawvereTierney.orderIsoLawvereTierneyModality C`. -/
@[simp] theorem orderIsoLawvereTierneyModality_apply (j : LawvereTierney C) :
    orderIsoLawvereTierneyModality C j = j.toLawvereTierneyModality := rfl

/-- Inverse evaluation of `Presheaf.LawvereTierney.orderIsoLawvereTierneyModality C`. -/
@[simp] theorem orderIsoLawvereTierneyModality_symm_apply
    (j : Subobject.LawvereTierneyModality (Presheaf.classifier C)) :
    (orderIsoLawvereTierneyModality C).symm j = ofLawvereTierneyModality j := rfl

end Presheaf.LawvereTierney

namespace GrothendieckTopology.UniversalClosureOperator

variable (C) in
/-- Canonical order isomorphism between universal closure operators on sieves in `C` and
universal subobject closure operators on the presheaf category `Cᵒᵖ ⥤ Type (max u v)`. -/
@[expose]
noncomputable def orderIsoUniversalSubobjectClosure :
    UniversalClosureOperator C ≃o Subobject.UniversalSubobjectClosure (Cᵒᵖ ⥤ Type (max u v)) :=
  (orderIsoLawvereTierney C).trans
    ((Presheaf.LawvereTierney.orderIsoLawvereTierneyModality C).trans
      (Subobject.LawvereTierneyModality.orderIsoUniversalClosure (Presheaf.classifier C)))

end GrothendieckTopology.UniversalClosureOperator

end ClassifierBridge

end CategoryTheory
