module

public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.Heyting.Regular
public import Mathlib.Topology.Sets.Opens

/-!
# Regular Completions, Normal Ideals, and Sikorski's Injectivity Theorem

This module develops Glivenko–Tarski complete Boolean algebras of double-negation regular elements
in frames, dense embeddings and endomorphism rigidity of Boolean algebras, the Dedekind–MacNeille
completion via disjoint-polar normal ideals, subalgebra adjunction normal forms, Sikorski's
one-step and transfinite extension/injectivity theorems, complete retracts, and uniqueness up to
unique isomorphism of Dedekind–MacNeille completions.

## Main declarations

- `Heyting.isRegular_sInf`, `Heyting.Regular.instCompleteLattice`,
  `Heyting.Regular.instCompleteBooleanAlgebra`, `Heyting.Regular.opensCompleteBooleanAlgebra`:
  Glivenko–Tarski complete Boolean algebra on `Heyting.Regular α` for `[Order.Frame α]`, extending
  `BooleanAlgebra (Heyting.Regular α)` without diamonds, and specialization to
  `Heyting.Regular (TopologicalSpace.Opens X)`.
- `BoundedLatticeHom.IsJoinDense`, `BoundedLatticeHom.IsDenseEmbedding`,
  `BoundedLatticeHom.IsJoinDense.injective_of_comp`, `BoundedLatticeHom.IsJoinDense.injective_iff`,
  `BoundedLatticeHom.IsDenseEmbedding.injective_iff`,
  `BoundedLatticeHom.IsDenseEmbedding.eq_id_of_comp_eq_self`,
  `BoundedLatticeHom.IsDenseEmbedding.orderIso_eq_of_comp_eq`: join-dense homomorphisms, dense
  embeddings, kernel-detection injectivity transfer, and endomorphism/isomorphism rigidity.
- `BooleanAlgebra.disjointPolar`, `BooleanAlgebra.NormalIdeal`,
  `BooleanAlgebra.NormalIdeal.instCompleteBooleanAlgebra`, `BooleanAlgebra.NormalIdeal.ofElem`,
  `BooleanAlgebra.NormalIdeal.isDenseEmbedding_ofElem`,
  `BooleanAlgebra.NormalIdeal.isLUB_image_ofElem`, `BooleanAlgebra.NormalIdeal.isGLB_image_ofElem`:
  disjoint polars, normal ideals ordered by inclusion as a complete Boolean algebra, and the
  sup/inf-preserving dense principal normal-ideal embedding.
- `BooleanSubalgebra.adjoin`, `BooleanSubalgebra.mem_adjoin_iff`,
  `BooleanSubalgebra.sikorskiLower`, `BooleanSubalgebra.sikorskiUpper`,
  `BooleanSubalgebra.sikorskiLower_le_sikorskiUpper`,
  `BooleanSubalgebra.exists_adjoin_extension_iff`: single-element Boolean subalgebra adjunction,
  its `(m₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ)` normal form, Sikorski bounds, and the one-step extension criterion.
- `CompleteBooleanAlgebra.exists_boundedLatticeHom_extension`,
  `CompleteBooleanAlgebra.exists_boundedLatticeHom_comp_eq`,
  `CompleteBooleanAlgebra.exists_retraction_of_injective`,
  `CompleteBooleanAlgebra.existsUnique_orderIso_of_isDenseEmbedding`: Sikorski's extension and
  injectivity theorems, complete retracts of injective embeddings, and uniqueness up to a unique
  order isomorphism of dense completions.
-/

@[expose] public section

/-! ### Glivenko–Tarski Frame Regularization -/

namespace Heyting

section Frame

variable {α : Type*} [Order.Frame α]
/-- In any frame, the infimum `sInf S` of a set of Heyting-regular elements is Heyting-regular. -/
theorem isRegular_sInf {S : Set α} (hS : ∀ x ∈ S, IsRegular x) : IsRegular (sInf S) :=
  le_antisymm
    (le_sInf fun x hx ↦ (compl_anti (compl_anti (sInf_le hx))).trans_eq (hS x hx).eq)
    le_compl_compl

namespace Regular
/-- Arbitrary infimum on `Heyting.Regular α` in a frame, given directly by `sInf` in `α`. -/
instance instInfSet : InfSet (Regular α) where
  sInf S := ⟨sInf ((↑) '' S), isRegular_sInf (by rintro _ ⟨x, -, rfl⟩; exact x.prop)⟩

/-- Arbitrary supremum on `Heyting.Regular α` in a frame via `toRegular (sSup ((↑) '' S))`. -/
instance instSupSet : SupSet (Regular α) where sSup S := toRegular (sSup ((↑) '' S))

/-- Coercion of `sInf S` in `Heyting.Regular α` agrees with `sInf` in the ambient frame `α`. -/
@[simp, norm_cast, grind =] theorem coe_sInf (S : Set (Regular α)) :
    ((sInf S : Regular α) : α) = sInf ((↑) '' S) := rfl

/-- Coercion of `sSup S` in `Heyting.Regular α` is the double complement `(sSup ((↑) '' S))ᶜᶜ`. -/
@[simp, norm_cast, grind =] theorem coe_sSup (S : Set (Regular α)) :
    ((sSup S : Regular α) : α) = (sSup ((↑) '' S))ᶜᶜ := rfl

/-- Complete lattice structure on `Heyting.Regular α` for any frame `α`, extending
`Heyting.Regular.lattice` and `Heyting.Regular.boundedOrder` definitionally. -/
instance instCompleteLattice : CompleteLattice (Regular α) :=
  { Regular.lattice, Regular.boundedOrder with
    sSup := sSup
    isLUB_sSup := fun _ ↦ (gi (α := α)).isLUB_of_u_image (isLUB_sSup _)
    sInf := sInf
    isGLB_sInf := fun _ ↦ IsGLB.of_image coe_le_coe (isGLB_sInf _) }

/-- Glivenko–Tarski theorem: for any frame `α`, the Heyting-regular elements `Heyting.Regular α`
form a complete Boolean algebra whose `BooleanAlgebra` projection coincides definitionally with
the standard `BooleanAlgebra (Heyting.Regular α)` instance. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (Regular α) :=
  { Regular.instCompleteLattice, (inferInstance : BooleanAlgebra (Regular α)) with }

/-- Coercion of `⨅ i, f i` in `Heyting.Regular α` agrees with `⨅ i, (f i : α)`. -/
@[simp, norm_cast, grind =] theorem coe_iInf {ι : Sort*} (f : ι → Regular α) :
    ((⨅ i, f i : Regular α) : α) = ⨅ i, (f i : α) := by
  rw [iInf, coe_sInf, ← Set.range_comp, iInf]; rfl

/-- Coercion of `⨆ i, f i` in `Heyting.Regular α` equals `(⨆ i, (f i : α))ᶜᶜ`. -/
@[simp, norm_cast, grind =] theorem coe_iSup {ι : Sort*} (f : ι → Regular α) :
    ((⨆ i, f i : Regular α) : α) = (⨆ i, (f i : α))ᶜᶜ := by
  rw [iSup, coe_sSup, ← Set.range_comp, iSup]; rfl

end Regular
end Frame
/-- For any topological space `X`, the double-negation regular open sets
`Heyting.Regular (TopologicalSpace.Opens X)` form a complete Boolean algebra. -/
abbrev Regular.opensCompleteBooleanAlgebra (X : Type*) [TopologicalSpace X] :
    CompleteBooleanAlgebra (Regular (TopologicalSpace.Opens X)) := inferInstance

end Heyting

/-! ### Join-Dense Homomorphisms, Dense Embeddings, and Endomorphism Rigidity -/

namespace BoundedLatticeHom

section DenseDefs

variable {A B : Type*} [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B]
/-- A bounded lattice homomorphism `f : A → B` is join-dense if every non-bottom element `b ≠ ⊥`
of `B` bounds the image `f a` of some non-bottom element `a ≠ ⊥` of `A`. -/
def IsJoinDense (f : BoundedLatticeHom A B) : Prop :=
  ∀ b : B, b ≠ ⊥ → ∃ a : A, a ≠ ⊥ ∧ f a ≤ b

@[simp, grind =] theorem isJoinDense_iff {f : BoundedLatticeHom A B} :
    f.IsJoinDense ↔ ∀ b : B, b ≠ ⊥ → ∃ a : A, a ≠ ⊥ ∧ f a ≤ b := Iff.rfl

/-- A bounded lattice homomorphism `f : A → B` is a dense embedding if it is both injective and
join-dense. -/
def IsDenseEmbedding (f : BoundedLatticeHom A B) : Prop :=
  Function.Injective f ∧ f.IsJoinDense

@[simp, grind =] theorem isDenseEmbedding_iff {f : BoundedLatticeHom A B} :
    f.IsDenseEmbedding ↔ Function.Injective f ∧ f.IsJoinDense := Iff.rfl

/-- The identity bounded lattice homomorphism is join-dense. -/
theorem isJoinDense_id : (BoundedLatticeHom.id A).IsJoinDense := fun b hb ↦ ⟨b, hb, le_rfl⟩

/-- The identity bounded lattice homomorphism is a dense embedding. -/
theorem isDenseEmbedding_id : (BoundedLatticeHom.id A).IsDenseEmbedding :=
  ⟨Function.injective_id, isJoinDense_id⟩

end DenseDefs

section DenseRigidity

variable {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]

/-- A bounded lattice homomorphism between Boolean algebras is injective if and only if its kernel
at `⊥` is trivial (`f a = ⊥ ↔ a = ⊥`). -/
theorem injective_iff_map_eq_bot_iff (f : BoundedLatticeHom A B) :
    Function.Injective f ↔ ∀ a : A, f a = ⊥ ↔ a = ⊥ := by
  refine ⟨fun hf a ↦ ⟨fun h ↦ hf (h.trans (map_bot f).symm), fun h ↦ h ▸ map_bot f⟩,
    fun h a₁ a₂ heq ↦ ?_⟩
  open scoped symmDiff in
  exact symmDiff_eq_bot.mp ((h _).mp (by rw [map_symmDiff', heq, symmDiff_self]))

/-- If `f : A → B` is join-dense and `g.comp f` is injective, then `g : B → C` is injective. -/
theorem IsJoinDense.injective_of_comp {f : BoundedLatticeHom A B} {g : BoundedLatticeHom B C}
    (hf : f.IsJoinDense) (hgf : Function.Injective (g.comp f)) : Function.Injective g := by
  rw [injective_iff_map_eq_bot_iff]
  refine fun b ↦ ⟨fun hgb ↦ ?_, fun hb ↦ hb ▸ map_bot g⟩
  by_contra hb
  obtain ⟨a, ha, hfab⟩ := hf b hb
  have h0 : (g.comp f) a = ⊥ := le_bot_iff.mp (hgb ▸ OrderHomClass.mono g hfab)
  exact ha (hgf (h0.trans (map_bot (g.comp f)).symm))

/-- Along an injective join-dense bounded lattice homomorphism `f : A → B`, a bounded lattice
homomorphism `g : B → C` is injective if and only if `g.comp f` is injective. -/
theorem IsJoinDense.injective_iff {f : BoundedLatticeHom A B} {g : BoundedLatticeHom B C}
    (hf : f.IsJoinDense) (hinj : Function.Injective f) :
    Function.Injective g ↔ Function.Injective (g.comp f) :=
  ⟨fun hg ↦ hg.comp hinj, hf.injective_of_comp⟩

/-- Along a dense embedding `f : A → B`, a bounded lattice homomorphism `g : B → C` is injective
if and only if `g.comp f` is injective. -/
theorem IsDenseEmbedding.injective_iff {f : BoundedLatticeHom A B} {g : BoundedLatticeHom B C}
    (hf : f.IsDenseEmbedding) :
    Function.Injective g ↔ Function.Injective (g.comp f) :=
  hf.2.injective_iff hf.1

/-- Endomorphism rigidity along a dense embedding: any bounded lattice endomorphism `h : B → B`
fixing a dense embedding `f : A → B` (`h.comp f = f`) equals `BoundedLatticeHom.id B`. -/
theorem IsDenseEmbedding.eq_id_of_comp_eq_self {f : BoundedLatticeHom A B}
    (hf : f.IsDenseEmbedding) {h : BoundedLatticeHom B B} (hh : h.comp f = f) :
    h = BoundedLatticeHom.id B := by
  have hle : ∀ x : B, x ≤ h x := fun x ↦ by
    by_contra hx
    obtain ⟨a, ha, hfa⟩ := hf.2 (x \ h x) (sdiff_eq_bot_iff.not.mpr hx)
    rw [le_sdiff] at hfa
    have hfa_le : f a ≤ h x := (DFunLike.congr_fun hh a) ▸ OrderHomClass.mono h hfa.1
    have hbot : f a = ⊥ := le_bot_iff.mp (le_trans (le_inf le_rfl hfa_le) hfa.2.le_bot)
    exact ha (hf.1 (hbot.trans (map_bot f).symm))
  ext x
  exact le_antisymm (compl_le_compl_iff_le.mp (map_compl' h x ▸ hle xᶜ)) (hle x)

/-- Order-isomorphism rigidity along a dense embedding: two order isomorphisms `e₁, e₂ : B ≃o C`
agreeing on the image of a dense embedding `f : A → B` are equal. -/
theorem IsDenseEmbedding.orderIso_eq_of_comp_eq {f : BoundedLatticeHom A B}
    (hf : f.IsDenseEmbedding) {e₁ e₂ : B ≃o C} (he : ∀ a : A, e₁ (f a) = e₂ (f a)) :
    e₁ = e₂ := by
  let h : BoundedLatticeHom B B :=
    e₁.symm.toBoundedLatticeHom.comp e₂.toBoundedLatticeHom
  have hid := hf.eq_id_of_comp_eq_self (h := h) (ext fun a ↦ e₁.symm_apply_eq.mpr (he a).symm)
  ext b
  exact (e₁.symm_apply_eq.mp (DFunLike.congr_fun hid b)).symm

end DenseRigidity

section DenseWitnesses

/-- Diagonal bounded lattice embedding `Bool → Bool × Bool` sending `b ↦ (b, b)`. -/
def diagBool : BoundedLatticeHom Bool (Bool × Bool) where
  toFun b := (b, b)
  map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_top' := rfl; map_bot' := rfl

@[simp, grind =] theorem diagBool_apply (b : Bool) : diagBool b = (b, b) := rfl

/-- Positive non-vacuity witness on nontrivial `Bool`: `BoundedLatticeHom.id Bool` is a dense
embedding. -/
theorem isDenseEmbedding_id_bool : (BoundedLatticeHom.id Bool).IsDenseEmbedding :=
  isDenseEmbedding_id

/-- Negative non-tautology witness on nontrivial `Bool × Bool`: `diagBool` is injective (its image
is the two-element bottom subalgebra `{⊥, ⊤}`) yet fails `IsJoinDense` (and hence
`IsDenseEmbedding`) at `(true, false)`. -/
theorem injective_diagBool_and_not_isJoinDense :
    Function.Injective diagBool ∧ ¬ diagBool.IsJoinDense ∧ ¬ diagBool.IsDenseEmbedding := by
  have hnot : ¬ diagBool.IsJoinDense := fun hd ↦ by
    obtain ⟨a, ha, hle⟩ := hd (true, false) (by decide)
    cases a; exacts [ha rfl, absurd hle.2 (by decide)]
  exact ⟨fun _ _ h ↦ congrArg Prod.fst h, hnot, fun h ↦ hnot h.2⟩

/-- Sharpness witness for dense rigidity: without join-density, the injective embedding `diagBool`
into `Bool × Bool` admits two distinct `BoundedLatticeHom` extensions `Bool × Bool → Bool`
(first and second coordinate projections). -/
theorem exists_ne_extensions_diagBool :
    ∃ g₁ g₂ : BoundedLatticeHom (Bool × Bool) Bool,
      g₁.comp diagBool = BoundedLatticeHom.id Bool ∧
      g₂.comp diagBool = BoundedLatticeHom.id Bool ∧ g₁ ≠ g₂ := by
  refine ⟨⟨⟨⟨Prod.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, rfl, rfl⟩,
    ⟨⟨⟨Prod.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, rfl, rfl⟩,
    ext fun _ ↦ rfl, ext fun _ ↦ rfl, fun h ↦ ?_⟩
  exact Bool.false_ne_true (DFunLike.congr_fun h (true, false)).symm

end DenseWitnesses

end BoundedLatticeHom

/-! ### Disjoint Polars and Normal-Ideal Dedekind–MacNeille Completion -/

namespace BooleanAlgebra

section DisjointPolar

variable {B : Type*} [BooleanAlgebra B]

/-- The disjoint polar `S^⊥ = {y : B | ∀ x ∈ S, Disjoint x y}` of a subset `S` of a Boolean
algebra `B`. -/
def disjointPolar (S : Set B) : Set B :=
  {y : B | ∀ x ∈ S, Disjoint x y}

/-- Unfolding equation for `BooleanAlgebra.disjointPolar`. -/
theorem disjointPolar_def (S : Set B) : disjointPolar S = {y : B | ∀ x ∈ S, Disjoint x y} := rfl

@[simp, grind =] theorem mem_disjointPolar {S : Set B} {y : B} :
    y ∈ disjointPolar S ↔ ∀ x ∈ S, Disjoint x y := Iff.rfl

/-- `BooleanAlgebra.disjointPolar` is antitone with respect to set inclusion. -/
theorem disjointPolar_antitone : Antitone (disjointPolar (B := B)) :=
  fun _ _ hST _ hy x hx ↦ hy x (hST hx)

/-- Every subset `S ⊆ B` is contained in its double disjoint polar `S^⊥⊥`. -/
theorem subset_disjointPolar_disjointPolar (S : Set B) :
    S ⊆ disjointPolar (disjointPolar S) :=
  fun x hx _ hy ↦ (hy x hx).symm

/-- Triple disjoint polar stabilization: `S^⊥⊥⊥ = S^⊥`. -/
@[simp, grind =]
theorem disjointPolar_disjointPolar_disjointPolar (S : Set B) :
    disjointPolar (disjointPolar (disjointPolar S)) = disjointPolar S :=
  Set.Subset.antisymm
    (disjointPolar_antitone (subset_disjointPolar_disjointPolar S))
    (subset_disjointPolar_disjointPolar (disjointPolar S))

@[simp, grind =] theorem disjointPolar_empty : disjointPolar (∅ : Set B) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hx ↦ hx.elim

@[simp, grind =] theorem disjointPolar_univ : disjointPolar (Set.univ : Set B) = {⊥} :=
  Set.ext fun y ↦ ⟨fun hy ↦ Disjoint.eq_bot_of_self (hy y trivial),
    fun hy _ _ ↦ Set.mem_singleton_iff.mp hy ▸ disjoint_bot_right⟩

@[simp, grind =] theorem disjointPolar_singleton_bot : disjointPolar ({⊥} : Set B) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hx ↦ Set.mem_singleton_iff.mp hx ▸ disjoint_bot_left

/-- Disjoint polar converts binary unions into intersections: `(S ∪ T)^⊥ = S^⊥ ∩ T^⊥`. -/
theorem disjointPolar_union (S T : Set B) :
    disjointPolar (S ∪ T) = disjointPolar S ∩ disjointPolar T :=
  Set.ext fun _ ↦ ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨hS, hT⟩ x hx ↦ hx.elim (hS x) (hT x)⟩

/-- Disjoint polar converts indexed unions into indexed intersections. -/
theorem disjointPolar_iUnion {ι : Sort*} (f : ι → Set B) :
    disjointPolar (⋃ i, f i) = ⋂ i, disjointPolar (f i) :=
  Set.ext fun _ ↦ ⟨fun h ↦ Set.mem_iInter.mpr fun i x hx ↦ h x (Set.mem_iUnion.mpr ⟨i, hx⟩),
    fun h _ hx ↦ let ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; Set.mem_iInter.mp h i _ hxi⟩

/-- The disjoint polar of `{aᶜ}` is the principal lower set `Set.Iic a`. -/
theorem disjointPolar_singleton_compl (a : B) :
    disjointPolar ({aᶜ} : Set B) = Set.Iic a :=
  Set.ext fun _ ↦ by
    simp only [mem_disjointPolar, Set.mem_singleton_iff, forall_eq, Set.mem_Iic,
      disjoint_compl_left_iff]

@[simp, grind =] theorem disjointPolar_Iic (a : B) : disjointPolar (Set.Iic a) = Set.Iic aᶜ :=
  Set.ext fun _ ↦ ⟨fun h ↦ le_compl_iff_disjoint_left.mpr (h a le_rfl),
    fun hy _ hx ↦ (le_compl_iff_disjoint_left.mp hy).mono_left hx⟩

/-- Every disjoint polar `disjointPolar S` is downward closed. -/
theorem isLowerSet_disjointPolar (S : Set B) : IsLowerSet (disjointPolar S) :=
  fun _ _ hba ha x hx ↦ (ha x hx).mono_right hba

/-- Every disjoint polar contains `⊥`. -/
theorem bot_mem_disjointPolar (S : Set B) : (⊥ : B) ∈ disjointPolar S :=
  fun _ _ ↦ disjoint_bot_right

end DisjointPolar

/-- A normal ideal of a Boolean algebra `B` is a subset closed under double disjoint polar
(`disjointPolar (disjointPolar carrier) = carrier`), forming the Dedekind–MacNeille completion
`NormalIdeal B` when ordered by inclusion. -/
@[ext]
structure NormalIdeal (B : Type*) [BooleanAlgebra B] where
  /-- Underlying subset of `B`. -/
  carrier : Set B
  /-- Double-polar closure law `carrier^⊥⊥ = carrier`. -/
  polar_closed' : disjointPolar (disjointPolar carrier) = carrier

namespace NormalIdeal

section CompleteBooleanAlgebra

variable {B : Type*} [BooleanAlgebra B]

/-- `SetLike` structure on `BooleanAlgebra.NormalIdeal B`. -/
instance instSetLike : SetLike (NormalIdeal B) B where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

@[simp] theorem coe_mk (s : Set B) (hs : disjointPolar (disjointPolar s) = s) :
    ((⟨s, hs⟩ : NormalIdeal B) : Set B) = s := rfl

@[simp] theorem mem_mk {s : Set B} {hs : disjointPolar (disjointPolar s) = s} {x : B} :
    x ∈ (⟨s, hs⟩ : NormalIdeal B) ↔ x ∈ s := Iff.rfl

@[simp, grind =] theorem disjointPolar_disjointPolar_coe (I : NormalIdeal B) :
    disjointPolar (disjointPolar (I : Set B)) = I := I.polar_closed'

@[simp] theorem bot_mem (I : NormalIdeal B) : (⊥ : B) ∈ I := by
  change (⊥ : B) ∈ (I : Set B); exact I.disjointPolar_disjointPolar_coe ▸ bot_mem_disjointPolar _

/-- Every normal ideal is downward closed as a subset of `B`. -/
theorem isLowerSet (I : NormalIdeal B) : IsLowerSet (I : Set B) :=
  I.disjointPolar_disjointPolar_coe ▸ isLowerSet_disjointPolar _

/-- Downward closure of membership in a normal ideal. -/
theorem le_mem {I : NormalIdeal B} {x y : B} (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  I.isLowerSet hxy hy

/-- Partial order on `NormalIdeal B` by set inclusion. -/
instance instPartialOrder : PartialOrder (NormalIdeal B) :=
  PartialOrder.ofSetLike (NormalIdeal B)

/-- Double-polar normal-ideal closure `S ↦ S^⊥⊥` of an arbitrary subset `S : Set B`. -/
def closure (S : Set B) : NormalIdeal B where
  carrier := disjointPolar (disjointPolar S)
  polar_closed' := disjointPolar_disjointPolar_disjointPolar (disjointPolar S)

/-- Unfolding equation for `BooleanAlgebra.NormalIdeal.closure`. -/
theorem closure_def (S : Set B) :
    closure S = ⟨disjointPolar (disjointPolar S),
      disjointPolar_disjointPolar_disjointPolar (disjointPolar S)⟩ := rfl

@[simp, norm_cast, grind =] theorem coe_closure (S : Set B) :
    (closure S : Set B) = disjointPolar (disjointPolar S) := rfl

/-- Galois insertion between `NormalIdeal.closure` and coercion `NormalIdeal B → Set B`. -/
def gi : GaloisInsertion (closure (B := B)) (↑) where
  choice S hS := ⟨S, Set.Subset.antisymm hS (subset_disjointPolar_disjointPolar S)⟩
  gc S I := ⟨(subset_disjointPolar_disjointPolar S).trans, fun h ↦ by
    change disjointPolar (disjointPolar S) ⊆ I
    rw [← I.disjointPolar_disjointPolar_coe]
    exact disjointPolar_antitone (disjointPolar_antitone h)⟩
  le_l_u I := subset_disjointPolar_disjointPolar (I : Set B)
  choice_eq S hS := SetLike.coe_injective
    (Set.Subset.antisymm (subset_disjointPolar_disjointPolar S) hS)

/-- Bottom normal ideal `{⊥}`. -/
instance instBot : Bot (NormalIdeal B) where
  bot := ⟨{⊥}, by rw [disjointPolar_singleton_bot, disjointPolar_univ]⟩

/-- Top normal ideal `Set.univ`. -/
instance instTop : Top (NormalIdeal B) where
  top := ⟨Set.univ, by rw [disjointPolar_univ, disjointPolar_singleton_bot]⟩

/-- Binary meet of normal ideals as set intersection. -/
instance instInf : Min (NormalIdeal B) where
  min I J := ⟨(I : Set B) ∩ J, Set.Subset.antisymm
    (fun _ hx ↦
      ⟨I.disjointPolar_disjointPolar_coe ▸
          disjointPolar_antitone (disjointPolar_antitone Set.inter_subset_left) hx,
        J.disjointPolar_disjointPolar_coe ▸
          disjointPolar_antitone (disjointPolar_antitone Set.inter_subset_right) hx⟩)
    (subset_disjointPolar_disjointPolar _)⟩

/-- Binary join of normal ideals as double polar `(I ∪ J)^⊥⊥`. -/
instance instSup : Max (NormalIdeal B) where max I J := closure ((I : Set B) ∪ J)

/-- Complement of a normal ideal as its disjoint polar `I^⊥`. -/
instance instCompl : Compl (NormalIdeal B) where
  compl I := ⟨disjointPolar I, disjointPolar_disjointPolar_disjointPolar _⟩

/-- Arbitrary infimum of normal ideals as set intersection. -/
instance instInfSet : InfSet (NormalIdeal B) where
  sInf 𝒮 := ⟨⋂ I ∈ 𝒮, (I : Set B), Set.Subset.antisymm
    (fun _ hx ↦ Set.mem_iInter₂.mpr fun I hI ↦
      I.disjointPolar_disjointPolar_coe ▸
        disjointPolar_antitone (disjointPolar_antitone (Set.biInter_subset_of_mem hI)) hx)
    (subset_disjointPolar_disjointPolar _)⟩

/-- Arbitrary supremum of normal ideals as double polar `(⋃ I ∈ 𝒮, I)^⊥⊥`. -/
instance instSupSet : SupSet (NormalIdeal B) where sSup 𝒮 := closure (⋃ I ∈ 𝒮, (I : Set B))

/-- Inhabited instance on `NormalIdeal B` via `⊥`. -/
instance instInhabited : Inhabited (NormalIdeal B) := ⟨⊥⟩

@[simp, norm_cast, grind =] theorem coe_bot : ((⊥ : NormalIdeal B) : Set B) = {⊥} := rfl

@[simp, norm_cast, grind =] theorem coe_top : ((⊤ : NormalIdeal B) : Set B) = Set.univ := rfl

@[simp, grind =] theorem mem_bot {x : B} : x ∈ (⊥ : NormalIdeal B) ↔ x = ⊥ := Set.mem_singleton_iff

@[simp] theorem mem_top (x : B) : x ∈ (⊤ : NormalIdeal B) := trivial

@[simp, norm_cast, grind =] theorem coe_inf (I J : NormalIdeal B) :
    ((I ⊓ J : NormalIdeal B) : Set B) = (I : Set B) ∩ J := rfl

@[simp, norm_cast, grind =] theorem coe_sup (I J : NormalIdeal B) :
    ((I ⊔ J : NormalIdeal B) : Set B) = disjointPolar (disjointPolar ((I : Set B) ∪ J)) := rfl

@[simp, norm_cast, grind =] theorem coe_compl (I : NormalIdeal B) :
    ((Iᶜ : NormalIdeal B) : Set B) = disjointPolar (I : Set B) := rfl

@[simp, norm_cast, grind =] theorem coe_sInf (𝒮 : Set (NormalIdeal B)) :
    ((sInf 𝒮 : NormalIdeal B) : Set B) = ⋂ I ∈ 𝒮, (I : Set B) := rfl

@[simp, norm_cast, grind =] theorem coe_sSup (𝒮 : Set (NormalIdeal B)) :
    ((sSup 𝒮 : NormalIdeal B) : Set B) = disjointPolar (disjointPolar (⋃ I ∈ 𝒮, (I : Set B))) :=
  rfl

/-- Complete lattice structure on `NormalIdeal B`. -/
instance instCompleteLattice : CompleteLattice (NormalIdeal B) where
  bot := ⊥
  bot_le I _ hx := Set.mem_singleton_iff.mp hx ▸ I.bot_mem
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  sup := (· ⊔ ·)
  le_sup_left I J :=
    Set.subset_union_left.trans (subset_disjointPolar_disjointPolar ((I : Set B) ∪ J))
  le_sup_right I J :=
    Set.subset_union_right.trans (subset_disjointPolar_disjointPolar ((I : Set B) ∪ J))
  sup_le _ _ _ hI hJ := (gi (B := B)).gc.l_le (Set.union_subset hI hJ)
  sSup := sSup
  isLUB_sSup _ :=
    ⟨fun _ hI ↦ (Set.subset_biUnion_of_mem hI).trans (subset_disjointPolar_disjointPolar _),
      fun _ hK ↦ (gi (B := B)).gc.l_le (Set.iUnion₂_subset hK)⟩
  sInf := sInf
  isGLB_sInf _ := IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- Distributivity of binary meet over binary join on `NormalIdeal B`. -/
theorem inf_sup_le_sup_inf (K I J : NormalIdeal B) : K ⊓ (I ⊔ J) ≤ (K ⊓ I) ⊔ (K ⊓ J) := by
  rintro z ⟨hzK, hzIJ⟩ w hw
  have hmem : ∀ {D : NormalIdeal B},
      ((K : Set B) ∩ D) ⊆ ((K : Set B) ∩ I) ∪ ((K : Set B) ∩ J) →
      z ⊓ w ∈ disjointPolar (D : Set B) := fun {D} hsub x hx ↦ by
    have hd := hw (x ⊓ z) (hsub ⟨K.le_mem inf_le_right hzK, D.le_mem inf_le_left hx⟩)
    rw [disjoint_iff] at hd ⊢
    exact (inf_assoc x z w).symm.trans hd
  have hzwIJ : z ⊓ w ∈ disjointPolar ((I : Set B) ∪ J) :=
    (disjointPolar_union (I : Set B) J).symm ▸
      ⟨hmem Set.subset_union_left, hmem Set.subset_union_right⟩
  have hbot : (z ⊓ w) ⊓ z = ⊥ := disjoint_iff.mp (hzIJ (z ⊓ w) hzwIJ)
  exact disjoint_iff.mpr ((by ac_rfl : w ⊓ z = (z ⊓ w) ⊓ z).trans hbot)

/-- Dedekind–MacNeille normal-ideal completion theorem: ordered by inclusion, `NormalIdeal B` is a
complete Boolean algebra with `⊥ = {⊥}`, `⊤ = Set.univ`, `sInf = ⋂`, `sSup = (⋃)^⊥⊥`, and
`Iᶜ = I^⊥`. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (NormalIdeal B) where
  __ := instCompleteLattice
  __ := DistribLattice.ofInfSupLe inf_sup_le_sup_inf
  compl := Compl.compl
  inf_compl_le_bot I _ hx := Set.mem_singleton_iff.mpr (Disjoint.eq_bot_of_self (hx.2 _ hx.1))
  top_le_sup_compl I x _ := by
    have hpol : disjointPolar ((I : Set B) ∪ disjointPolar (I : Set B)) = {⊥} := by
      rw [disjointPolar_union, I.disjointPolar_disjointPolar_coe]
      exact Set.Subset.antisymm
        (fun y hy ↦ Set.mem_singleton_iff.mpr (Disjoint.eq_bot_of_self (hy.1 y hy.2)))
        (fun _ hy ↦ Set.mem_singleton_iff.mp hy ▸ ⟨bot_mem_disjointPolar _, I.bot_mem⟩)
    change x ∈ disjointPolar (disjointPolar ((I : Set B) ∪ disjointPolar (I : Set B)))
    rw [hpol, disjointPolar_singleton_bot]
    trivial
  sdiff I J := I ⊓ Jᶜ
  himp I J := J ⊔ Iᶜ
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- Principal lower intervals `Set.Iic a` are closed under double disjoint polar. -/
theorem disjointPolar_disjointPolar_Iic (a : B) :
    disjointPolar (disjointPolar (Set.Iic a)) = Set.Iic a := by
  rw [disjointPolar_Iic, disjointPolar_Iic, compl_compl]

variable (B) in
/-- Principal normal-ideal map `η_B : B → NormalIdeal B` sending `a ↦ Set.Iic a = {aᶜ}^⊥`. -/
def ofElem : BoundedLatticeHom B (NormalIdeal B) where
  toFun a := ⟨Set.Iic a, disjointPolar_disjointPolar_Iic a⟩
  map_bot' := SetLike.ext fun _ ↦ Set.mem_Iic.trans ⟨le_bot_iff.mp, fun h ↦ h.le⟩
  map_top' := SetLike.ext fun a ↦ iff_of_true (le_top (a := a)) trivial
  map_inf' _ _ := SetLike.ext fun _ ↦ le_inf_iff
  map_sup' a b := by
    refine SetLike.coe_injective ?_
    change Set.Iic (a ⊔ b) = disjointPolar (disjointPolar (Set.Iic a ∪ Set.Iic b))
    have hinter : Set.Iic aᶜ ∩ Set.Iic bᶜ = Set.Iic (a ⊔ b)ᶜ :=
      Set.ext fun _ ↦ by simp only [Set.mem_inter_iff, Set.mem_Iic, compl_sup, le_inf_iff]
    rw [disjointPolar_union, disjointPolar_Iic, disjointPolar_Iic, hinter, disjointPolar_Iic,
      compl_compl]

/-- Unfolding equation for `BooleanAlgebra.NormalIdeal.ofElem`. -/
theorem ofElem_def (a : B) : ofElem B a = ⟨Set.Iic a, disjointPolar_disjointPolar_Iic a⟩ := rfl

@[simp, norm_cast, grind =] theorem coe_ofElem (a : B) :
    ((ofElem B a : NormalIdeal B) : Set B) = Set.Iic a := rfl

@[simp, grind =] theorem mem_ofElem {a x : B} : x ∈ ofElem B a ↔ x ≤ a := Iff.rfl

/-- Principal normal ideals commute with complementation: `(ofElem B a)ᶜ = ofElem B aᶜ`. -/
theorem ofElem_compl (a : B) : (ofElem B a)ᶜ = ofElem B aᶜ :=
  SetLike.coe_injective (disjointPolar_Iic a)

/-- A principal normal ideal `ofElem B a` is contained in `I` if and only if `a ∈ I`. -/
theorem ofElem_le_iff {a : B} {I : NormalIdeal B} : ofElem B a ≤ I ↔ a ∈ I :=
  ⟨fun h ↦ h le_rfl, fun ha _ hx ↦ I.le_mem hx ha⟩

@[simp] theorem ofElem_le_ofElem {a b : B} : ofElem B a ≤ ofElem B b ↔ a ≤ b :=
  ofElem_le_iff (I := ofElem B b)

/-- The principal normal-ideal map `NormalIdeal.ofElem B` is injective. -/
theorem ofElem_injective : Function.Injective (ofElem B) :=
  fun _ _ h ↦ le_antisymm (ofElem_le_ofElem.mp h.le) (ofElem_le_ofElem.mp h.ge)

/-- The principal normal-ideal map `NormalIdeal.ofElem B : B → NormalIdeal B` is a dense
embedding. -/
theorem isDenseEmbedding_ofElem : (ofElem B).IsDenseEmbedding := by
  refine ⟨ofElem_injective, fun I hI ↦ ?_⟩
  obtain ⟨a, haI, hane⟩ : ∃ a ∈ I, a ≠ ⊥ := by
    by_contra hall
    push Not at hall
    exact hI (SetLike.ext fun x ↦ ⟨fun hx ↦ mem_bot.mpr (hall x hx),
      fun hx ↦ mem_bot.mp hx ▸ I.bot_mem⟩)
  exact ⟨a, hane, ofElem_le_iff.mpr haI⟩

/-- The principal normal-ideal embedding `ofElem B` preserves all existing suprema (`IsLUB`) in
`B`. -/
theorem isLUB_image_ofElem {S : Set B} {a : B} (ha : IsLUB S a) :
    IsLUB (ofElem B '' S) (ofElem B a) := by
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact ofElem_le_ofElem.mpr (ha.1 hs), fun I hI ↦ ?_⟩
  rw [ofElem_le_iff, ← SetLike.mem_coe, ← I.disjointPolar_disjointPolar_coe, mem_disjointPolar]
  intro y hy
  have hle : a ≤ yᶜ := ha.2 fun s hs ↦
    le_compl_iff_disjoint_right.mpr (hy s (ofElem_le_iff.mp (hI ⟨s, hs, rfl⟩)))
  exact (le_compl_iff_disjoint_right.mp hle).symm

/-- The principal normal-ideal embedding `ofElem B` preserves all existing infima (`IsGLB`) in
`B`. -/
theorem isGLB_image_ofElem {S : Set B} {a : B} (ha : IsGLB S a) :
    IsGLB (ofElem B '' S) (ofElem B a) :=
  ⟨by rintro _ ⟨s, hs, rfl⟩; exact ofElem_le_ofElem.mpr (ha.1 hs),
    fun _ hI _ hx ↦ mem_ofElem.mpr (ha.2 fun s hs ↦ mem_ofElem.mp (hI ⟨s, hs, rfl⟩ hx))⟩

end CompleteBooleanAlgebra
end NormalIdeal

/-- Positive and negative non-vacuity witnesses for `NormalIdeal` on nontrivial `Bool`: `{false}`
is polar-closed (giving `⊥ : NormalIdeal Bool`), whereas the proper subset `{true}` is not
polar-closed (`{true}^⊥⊥ = Set.univ ≠ {true}`). -/
theorem exists_normalIdeal_bool_and_non_polar_closed :
    (∃ I : NormalIdeal Bool, (I : Set Bool) = {false}) ∧
    ∃ S : Set Bool, S.Nonempty ∧ S ≠ Set.univ ∧ disjointPolar (disjointPolar S) ≠ S :=
  ⟨⟨⊥, rfl⟩, {true}, ⟨true, rfl⟩,
    fun h ↦ Bool.false_ne_true (Set.mem_singleton_iff.mp (h.symm ▸ (trivial : false ∈ Set.univ))),
    fun h ↦ Bool.false_ne_true
      (Set.mem_singleton_iff.mp (h ▸ bot_mem_disjointPolar (disjointPolar {true})))⟩

end BooleanAlgebra

/-! ### Subalgebra Adjunction Normal Form and Sikorski's One-Step Criterion -/

namespace BooleanSubalgebra

section AdjoinAndSikorskiBounds

variable {A C : Type*} [BooleanAlgebra A] [CompleteBooleanAlgebra C]

/-- Single-element Boolean subalgebra adjunction `M(x) = ⟨M ∪ {x}⟩_BA`. -/
def adjoin (M : BooleanSubalgebra A) (x : A) : BooleanSubalgebra A :=
  BooleanSubalgebra.closure (insert x (M : Set A))

/-- Unfolding equation for `BooleanSubalgebra.adjoin`. -/
theorem adjoin_def (M : BooleanSubalgebra A) (x : A) :
    M.adjoin x = BooleanSubalgebra.closure (insert x (M : Set A)) := rfl

/-- `M` is a subalgebra of `M.adjoin x`. -/
theorem le_adjoin (M : BooleanSubalgebra A) (x : A) : M ≤ M.adjoin x :=
  (Set.subset_insert x (M : Set A)).trans BooleanSubalgebra.subset_closure

@[simp] theorem mem_adjoin_self (M : BooleanSubalgebra A) (x : A) : x ∈ M.adjoin x :=
  BooleanSubalgebra.subset_closure (Set.mem_insert x (M : Set A))

/-- Every element of `M` belongs to `M.adjoin x`. -/
theorem mem_adjoin_of_mem {M : BooleanSubalgebra A} {x a : A} (ha : a ∈ M) :
    a ∈ M.adjoin x := M.le_adjoin x ha

private lemma compl_normal_form {D : Type*} [BooleanAlgebra D] {m₁ m₂ x : D} :
    ((m₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ))ᶜ = (m₁ᶜ ⊓ x) ⊔ (m₂ᶜ ⊓ xᶜ) := by
  calc ((m₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ))ᶜ
      = (m₁ᶜ ⊔ xᶜ) ⊓ (m₂ᶜ ⊔ x) := by rw [compl_sup, compl_inf, compl_inf, compl_compl]
    _ = ((m₁ᶜ ⊔ xᶜ) ⊓ m₂ᶜ) ⊔ ((m₁ᶜ ⊔ xᶜ) ⊓ x) := inf_sup_left _ _ _
    _ = (m₁ᶜ ⊓ m₂ᶜ) ⊔ (xᶜ ⊓ m₂ᶜ) ⊔ ((m₁ᶜ ⊓ x) ⊔ (xᶜ ⊓ x)) := by rw [inf_sup_right, inf_sup_right]
    _ = (m₁ᶜ ⊓ m₂ᶜ ⊓ (x ⊔ xᶜ)) ⊔ (m₂ᶜ ⊓ xᶜ) ⊔ (m₁ᶜ ⊓ x) := by
        rw [compl_inf_eq_bot, sup_bot_eq, inf_comm xᶜ m₂ᶜ, sup_compl_eq_top, inf_top_eq]
    _ = (m₁ᶜ ⊓ m₂ᶜ ⊓ x) ⊔ (m₁ᶜ ⊓ m₂ᶜ ⊓ xᶜ) ⊔ (m₂ᶜ ⊓ xᶜ) ⊔ (m₁ᶜ ⊓ x) := by rw [inf_sup_left]
    _ = ((m₁ᶜ ⊓ m₂ᶜ ⊓ x) ⊔ (m₁ᶜ ⊓ x)) ⊔ ((m₁ᶜ ⊓ m₂ᶜ ⊓ xᶜ) ⊔ (m₂ᶜ ⊓ xᶜ)) := by ac_rfl
    _ = (m₁ᶜ ⊓ x) ⊔ (m₂ᶜ ⊓ xᶜ) := by
        rw [sup_eq_right.mpr (inf_le_inf_right x inf_le_left),
          sup_eq_right.mpr (inf_le_inf_right xᶜ inf_le_right)]

private lemma inf_normal_form {D : Type*} [BooleanAlgebra D] {m₁ m₂ n₁ n₂ x : D} :
    ((m₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ)) ⊓ ((n₁ ⊓ x) ⊔ (n₂ ⊓ xᶜ)) =
      ((m₁ ⊓ n₁) ⊓ x) ⊔ ((m₂ ⊓ n₂) ⊓ xᶜ) := by
  have h2 : (m₁ ⊓ x) ⊓ (n₂ ⊓ xᶜ) = ⊥ :=
    (by ac_rfl : (m₁ ⊓ x) ⊓ (n₂ ⊓ xᶜ) = (m₁ ⊓ n₂) ⊓ (x ⊓ xᶜ)).trans
      (by rw [inf_compl_eq_bot, inf_bot_eq])
  have h3 : (m₂ ⊓ xᶜ) ⊓ (n₁ ⊓ x) = ⊥ :=
    (by ac_rfl : (m₂ ⊓ xᶜ) ⊓ (n₁ ⊓ x) = (m₂ ⊓ n₁) ⊓ (xᶜ ⊓ x)).trans
      (by rw [compl_inf_eq_bot, inf_bot_eq])
  calc ((m₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ)) ⊓ ((n₁ ⊓ x) ⊔ (n₂ ⊓ xᶜ))
      = ((m₁ ⊓ x) ⊓ (n₁ ⊓ x) ⊔ (m₁ ⊓ x) ⊓ (n₂ ⊓ xᶜ)) ⊔
          ((m₂ ⊓ xᶜ) ⊓ (n₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ) ⊓ (n₂ ⊓ xᶜ)) := by
        rw [inf_sup_right, inf_sup_left, inf_sup_left]
    _ = ((m₁ ⊓ n₁) ⊓ x) ⊔ ((m₂ ⊓ n₂) ⊓ xᶜ) := by
        rw [h2, h3, sup_bot_eq, bot_sup_eq]
        congr 1 <;> ac_rfl

private lemma sup_normal_form {D : Type*} [BooleanAlgebra D] {m₁ m₂ n₁ n₂ x : D} :
    ((m₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ)) ⊔ ((n₁ ⊓ x) ⊔ (n₂ ⊓ xᶜ)) =
      ((m₁ ⊔ n₁) ⊓ x) ⊔ ((m₂ ⊔ n₂) ⊓ xᶜ) := by
  calc ((m₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ)) ⊔ ((n₁ ⊓ x) ⊔ (n₂ ⊓ xᶜ))
      = ((m₁ ⊓ x) ⊔ (n₁ ⊓ x)) ⊔ ((m₂ ⊓ xᶜ) ⊔ (n₂ ⊓ xᶜ)) := by ac_rfl
    _ = ((m₁ ⊔ n₁) ⊓ x) ⊔ ((m₂ ⊔ n₂) ⊓ xᶜ) := by rw [← inf_sup_right, ← inf_sup_right]

/-- Normal-form characterization of single-element Boolean subalgebra adjunction:
`M.adjoin x = {(m₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ) | m₁, m₂ ∈ M}`. -/
theorem mem_adjoin_iff {M : BooleanSubalgebra A} {x z : A} :
    z ∈ M.adjoin x ↔ ∃ m₁ ∈ M, ∃ m₂ ∈ M, z = (m₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ) := by
  let N : BooleanSubalgebra A :=
    { carrier := {z : A | ∃ m₁ ∈ M, ∃ m₂ ∈ M, z = (m₁ ⊓ x) ⊔ (m₂ ⊓ xᶜ)}
      bot_mem' := ⟨⊥, M.bot_mem, ⊥, M.bot_mem, by simp⟩
      compl_mem' := by
        rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        exact ⟨m₁ᶜ, M.compl_mem hm₁, m₂ᶜ, M.compl_mem hm₂, compl_normal_form⟩
      supClosed' := by
        rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩ _ ⟨n₁, hn₁, n₂, hn₂, rfl⟩
        exact ⟨m₁ ⊔ n₁, M.sup_mem hm₁ hn₁, m₂ ⊔ n₂, M.sup_mem hm₂ hn₂, sup_normal_form⟩
      infClosed' := by
        rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩ _ ⟨n₁, hn₁, n₂, hn₂, rfl⟩
        exact ⟨m₁ ⊓ n₁, M.inf_mem hm₁ hn₁, m₂ ⊓ n₂, M.inf_mem hm₂ hn₂, inf_normal_form⟩ }
  have hle : M.adjoin x ≤ N := by
    rw [adjoin_def, BooleanSubalgebra.closure_le]
    rintro y (rfl | hy)
    · exact ⟨⊤, M.top_mem, ⊥, M.bot_mem, by simp⟩
    · exact ⟨y, hy, y, hy, by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]⟩
  refine ⟨fun hz ↦ hle hz, ?_⟩
  rintro ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  exact (M.adjoin x).sup_mem
    ((M.adjoin x).inf_mem (mem_adjoin_of_mem hm₁) (M.mem_adjoin_self x))
    ((M.adjoin x).inf_mem (mem_adjoin_of_mem hm₂) ((M.adjoin x).compl_mem (M.mem_adjoin_self x)))

/-- Lower Sikorski bound `c_-(g, x) = ⨆ {g m | m ∈ M, m ≤ x}` in a complete Boolean algebra `C`. -/
def sikorskiLower {M : BooleanSubalgebra A} (g : BoundedLatticeHom M C) (x : A) : C :=
  ⨆ (m : {m : M // (m : A) ≤ x}), g m.val

/-- Upper Sikorski bound `c_+(g, x) = ⨅ {g u | u ∈ M, x ≤ u}` in a complete Boolean algebra `C`. -/
def sikorskiUpper {M : BooleanSubalgebra A} (g : BoundedLatticeHom M C) (x : A) : C :=
  ⨅ (u : {u : M // x ≤ (u : A)}), g u.val

/-- Unfolding equation for `BooleanSubalgebra.sikorskiLower`. -/
theorem sikorskiLower_def {M : BooleanSubalgebra A} (g : BoundedLatticeHom M C) (x : A) :
    sikorskiLower g x = ⨆ (m : {m : M // (m : A) ≤ x}), g m.val := rfl

/-- Unfolding equation for `BooleanSubalgebra.sikorskiUpper`. -/
theorem sikorskiUpper_def {M : BooleanSubalgebra A} (g : BoundedLatticeHom M C) (x : A) :
    sikorskiUpper g x = ⨅ (u : {u : M // x ≤ (u : A)}), g u.val := rfl

/-- The lower Sikorski bound never exceeds the upper Sikorski bound:
`sikorskiLower g x ≤ sikorskiUpper g x`. -/
theorem sikorskiLower_le_sikorskiUpper {M : BooleanSubalgebra A} (g : BoundedLatticeHom M C)
    (x : A) : sikorskiLower g x ≤ sikorskiUpper g x :=
  iSup_le fun m ↦ le_iInf fun u ↦
    OrderHomClass.mono g (Subtype.coe_le_coe.mp (m.property.trans u.property))

open scoped symmDiff in
private lemma symmDiff_inf_eq_bot_iff {D : Type*} [BooleanAlgebra D] {a b x : D} :
    (a ∆ b) ⊓ x = ⊥ ↔ a ⊓ x = b ⊓ x := by
  rw [symmDiff_def, inf_sup_right, sup_eq_bot_iff, _root_.sdiff_eq, _root_.sdiff_eq]
  have hsub : ∀ u v : D, u ⊓ vᶜ ⊓ x = ⊥ ↔ u ⊓ x ≤ v ⊓ x := fun u v ↦ by
    rw [(by ac_rfl : u ⊓ vᶜ ⊓ x = (u ⊓ x) ⊓ vᶜ), ← disjoint_iff, disjoint_compl_right_iff]
    exact ⟨fun h ↦ le_inf h inf_le_right, fun h ↦ h.trans inf_le_left⟩
  rw [hsub, hsub, le_antisymm_iff]

/-- Sikorski's one-step extension criterion: a bounded lattice homomorphism `g : M → C` into a
complete Boolean algebra `C` extends to `M.adjoin x` sending `x ↦ c` if and only if
`sikorskiLower g x ≤ c ∧ c ≤ sikorskiUpper g x`. -/
theorem exists_adjoin_extension_iff {M : BooleanSubalgebra A} (g : BoundedLatticeHom M C)
    (x : A) (c : C) :
    (∃ h : BoundedLatticeHom (M.adjoin x) C,
      (∀ m : M, h (BooleanSubalgebra.inclusion (M.le_adjoin x) m) = g m) ∧
      h ⟨x, M.mem_adjoin_self x⟩ = c) ↔
    sikorskiLower g x ≤ c ∧ c ≤ sikorskiUpper g x := by
  refine ⟨fun ⟨h, hM, hx⟩ ↦ ⟨iSup_le fun m ↦ hM m.val ▸ hx ▸ OrderHomClass.mono h m.property,
    le_iInf fun u ↦ hM u.val ▸ hx ▸ OrderHomClass.mono h u.property⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  classical
  open scoped symmDiff in
  have hwd : ∀ (m₁ m₂ n₁ n₂ : M),
      (m₁.val ⊓ x) ⊔ (m₂.val ⊓ xᶜ) = (n₁.val ⊓ x) ⊔ (n₂.val ⊓ xᶜ) →
      (g m₁ ⊓ c) ⊔ (g m₂ ⊓ cᶜ) = (g n₁ ⊓ c) ⊔ (g n₂ ⊓ cᶜ) := fun m₁ m₂ n₁ n₂ heq ↦ by
    have hx1 : m₁.val ⊓ x = n₁.val ⊓ x := by
      simpa only [inf_sup_right, inf_assoc, inf_idem, compl_inf_eq_bot, inf_bot_eq, sup_bot_eq]
        using congrArg (· ⊓ x) heq
    have hx2 : m₂.val ⊓ xᶜ = n₂.val ⊓ xᶜ := by
      simpa only [inf_sup_right, inf_assoc, inf_idem, inf_compl_eq_bot, inf_bot_eq, bot_sup_eq]
        using congrArg (· ⊓ xᶜ) heq
    have hd1 : x ≤ (((m₁ ∆ n₁)ᶜ : M) : A) := by
      rw [BooleanSubalgebra.val_compl, le_compl_iff_disjoint_left, disjoint_iff]
      exact symmDiff_inf_eq_bot_iff.mpr hx1
    have hd2 : ((m₂ ∆ n₂ : M) : A) ≤ x :=
      disjoint_compl_right_iff.mp (disjoint_iff.mpr (symmDiff_inf_eq_bot_iff.mpr hx2))
    have hgc1 : c ≤ (g m₁ ∆ g n₁)ᶜ :=
      hhi.trans <| (iInf_le (fun u : {u : M // x ≤ (u : A)} ↦ g u.val) ⟨(m₁ ∆ n₁)ᶜ, hd1⟩).trans_eq
        (by rw [map_compl', map_symmDiff'])
    have hgc2 : g m₂ ∆ g n₂ ≤ c :=
      (map_symmDiff' g m₂ n₂).symm.le.trans <|
        (le_iSup (fun m : {m : M // (m : A) ≤ x} ↦ g m.val) ⟨m₂ ∆ n₂, hd2⟩).trans hlo
    rw [symmDiff_inf_eq_bot_iff.mp (disjoint_iff.mp (le_compl_iff_disjoint_left.mp hgc1)),
      symmDiff_inf_eq_bot_iff.mp (disjoint_iff.mp (disjoint_compl_right_iff.mpr hgc2))]
  let rep : ∀ z : M.adjoin x, ∃ p : M × M, (z : A) = (p.1.val ⊓ x) ⊔ (p.2.val ⊓ xᶜ) := fun z ↦
    let ⟨m₁, hm₁, m₂, hm₂, hz⟩ := mem_adjoin_iff.mp z.property; ⟨(⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩), hz⟩
  let toFun : M.adjoin x → C := fun z ↦
    let p := Classical.choose (rep z); (g p.1 ⊓ c) ⊔ (g p.2 ⊓ cᶜ)
  have toFun_eq : ∀ (z : M.adjoin x) (m₁ m₂ : M),
      (z : A) = (m₁.val ⊓ x) ⊔ (m₂.val ⊓ xᶜ) → toFun z = (g m₁ ⊓ c) ⊔ (g m₂ ⊓ cᶜ) :=
    fun z m₁ m₂ hz ↦ hwd _ _ m₁ m₂ ((Classical.choose_spec (rep z)).symm.trans hz)
  refine ⟨{
    toFun := toFun
    map_bot' := by rw [toFun_eq ⊥ ⊥ ⊥ (by simp)]; simp
    map_top' := by
      rw [toFun_eq ⊤ ⊤ ⊤ (by rw [val_top, val_top, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]),
        BoundedLatticeHomClass.map_top g, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    map_sup' := fun z₁ z₂ ↦ by
      let p₁ := Classical.choose (rep z₁); let p₂ := Classical.choose (rep z₂)
      have h₁ := Classical.choose_spec (rep z₁); have h₂ := Classical.choose_spec (rep z₂)
      rw [toFun_eq (z₁ ⊔ z₂) (p₁.1 ⊔ p₂.1) (p₁.2 ⊔ p₂.2)
          (by rw [BooleanSubalgebra.val_sup, h₁, h₂, sup_normal_form]; rfl),
        toFun_eq z₁ p₁.1 p₁.2 h₁, toFun_eq z₂ p₂.1 p₂.2 h₂,
        SupHomClass.map_sup g, SupHomClass.map_sup g, sup_normal_form]
    map_inf' := fun z₁ z₂ ↦ by
      let p₁ := Classical.choose (rep z₁); let p₂ := Classical.choose (rep z₂)
      have h₁ := Classical.choose_spec (rep z₁); have h₂ := Classical.choose_spec (rep z₂)
      rw [toFun_eq (z₁ ⊓ z₂) (p₁.1 ⊓ p₂.1) (p₁.2 ⊓ p₂.2)
          (by rw [BooleanSubalgebra.val_inf, h₁, h₂, inf_normal_form]; rfl),
        toFun_eq z₁ p₁.1 p₁.2 h₁, toFun_eq z₂ p₂.1 p₂.2 h₂,
        InfHomClass.map_inf g, InfHomClass.map_inf g, inf_normal_form]
  }, fun m ↦ ?_, ?_⟩
  · change toFun _ = g m
    have hm_eq : ((BooleanSubalgebra.inclusion (M.le_adjoin x) m : M.adjoin x) : A) =
        (m.val ⊓ x) ⊔ (m.val ⊓ xᶜ) := by
      change (m : A) = (m.val ⊓ x) ⊔ (m.val ⊓ xᶜ)
      rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    rw [toFun_eq _ m m hm_eq, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  · change toFun _ = c
    rw [toFun_eq _ ⊤ ⊥ (by simp)]; simp

end AdjoinAndSikorskiBounds
end BooleanSubalgebra

/-! ### Sikorski's Extension & Injectivity Theorem, Retracts, and Completion Uniqueness -/

namespace CompleteBooleanAlgebra

section SikorskiExtension

variable {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [CompleteBooleanAlgebra C]

private structure PartialExt (S : BooleanSubalgebra A) (f₀ : BoundedLatticeHom S C) where
  subalg : BooleanSubalgebra A
  le_subalg : S ≤ subalg
  hom : BoundedLatticeHom subalg C
  extends_f₀ : ∀ s : S, hom (BooleanSubalgebra.inclusion le_subalg s) = f₀ s

private instance instPartialOrderPartialExt (S : BooleanSubalgebra A)
    (f₀ : BoundedLatticeHom S C) : PartialOrder (PartialExt S f₀) where
  le p q := ∃ h : p.subalg ≤ q.subalg,
    ∀ m : p.subalg, q.hom (BooleanSubalgebra.inclusion h m) = p.hom m
  le_refl _ := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ := fun ⟨hpq, hq⟩ ⟨hqr, hr⟩ ↦ ⟨hpq.trans hqr, fun m ↦ by
    rw [← hq m, ← hr (BooleanSubalgebra.inclusion hpq m)]; rfl⟩
  le_antisymm p q := fun ⟨hpq, hq⟩ ⟨hqp, _⟩ ↦ by
    have hsub : p.subalg = q.subalg := le_antisymm hpq hqp
    cases p; cases q
    dsimp only at hsub hpq hq; subst hsub
    congr 1; ext m; exact (hq m).symm

/-- Sikorski's extension theorem: for any Boolean subalgebra `S` of `A` and any bounded lattice
homomorphism `f₀ : S → C` into a complete Boolean algebra `C`, there exists a bounded lattice
homomorphism `f : A → C` extending `f₀` (`∀ s : S, f s.1 = f₀ s`). -/
theorem exists_boundedLatticeHom_extension (S : BooleanSubalgebra A)
    (f₀ : BoundedLatticeHom S C) :
    ∃ f : BoundedLatticeHom A C, ∀ s : S, f s.val = f₀ s := by
  classical
  have hchain : ∀ c : Set (PartialExt S f₀), IsChain (· ≤ ·) c → BddAbove c := fun c hc ↦ by
    by_cases hne : c.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
      let U : BooleanSubalgebra A :=
        { carrier := ⋃ p ∈ c, (p.subalg : Set A)
          bot_mem' := Set.mem_biUnion hp₀ p₀.subalg.bot_mem
          compl_mem' := fun ha ↦ let ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp ha
            Set.mem_biUnion hp (p.subalg.compl_mem hap)
          supClosed' := fun _ ha _ hb ↦
            let ⟨p₁, hp₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
            let ⟨p₂, hp₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
            let ⟨q, hq, h₁q, h₂q⟩ := hdir p₁ hp₁ p₂ hp₂
            Set.mem_biUnion hq (q.subalg.sup_mem (h₁q.1 ha₁) (h₂q.1 hb₂))
          infClosed' := fun _ ha _ hb ↦
            let ⟨p₁, hp₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
            let ⟨p₂, hp₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
            let ⟨q, hq, h₁q, h₂q⟩ := hdir p₁ hp₁ p₂ hp₂
            Set.mem_biUnion hq (q.subalg.inf_mem (h₁q.1 ha₁) (h₂q.1 hb₂)) }
      have hex : ∀ u : U, ∃ p : {p // p ∈ c}, (u : A) ∈ p.val.subalg := fun u ↦
        let ⟨p, hp, hu⟩ := Set.mem_iUnion₂.mp u.property; ⟨⟨p, hp⟩, hu⟩
      let toFun : U → C := fun u ↦
        (Classical.choose (hex u)).val.hom ⟨u.val, Classical.choose_spec (hex u)⟩
      have toFun_eq : ∀ (u : U) (p : PartialExt S f₀) (hp : p ∈ c) (hu : (u : A) ∈ p.subalg),
          toFun u = p.hom ⟨u.val, hu⟩ := fun u p hp hu ↦ by
        let p₁ := Classical.choose (hex u)
        have hu₁ : (u : A) ∈ p₁.val.subalg := Classical.choose_spec (hex u)
        obtain ⟨q, _, h₁q, hpq⟩ := hdir p₁.val p₁.property p hp
        exact (h₁q.2 ⟨u.val, hu₁⟩).symm.trans (hpq.2 ⟨u.val, hu⟩)
      refine ⟨{
        subalg := U
        le_subalg := p₀.le_subalg.trans (fun _ hx ↦ Set.mem_biUnion hp₀ hx)
        hom :=
          { toFun := toFun
            map_bot' := (toFun_eq ⊥ p₀ hp₀ p₀.subalg.bot_mem).trans (map_bot p₀.hom)
            map_top' := (toFun_eq ⊤ p₀ hp₀ p₀.subalg.top_mem).trans (map_top p₀.hom)
            map_sup' := fun u₁ u₂ ↦ by
              obtain ⟨⟨p₁, hp₁⟩, hu₁⟩ := hex u₁; obtain ⟨⟨p₂, hp₂⟩, hu₂⟩ := hex u₂
              obtain ⟨q, hq, h₁q, h₂q⟩ := hdir p₁ hp₁ p₂ hp₂
              let q₁ : q.subalg := ⟨u₁.val, h₁q.1 hu₁⟩; let q₂ : q.subalg := ⟨u₂.val, h₂q.1 hu₂⟩
              rw [toFun_eq u₁ q hq q₁.property, toFun_eq u₂ q hq q₂.property,
                toFun_eq (u₁ ⊔ u₂) q hq (q₁ ⊔ q₂).property]
              exact map_sup q.hom q₁ q₂
            map_inf' := fun u₁ u₂ ↦ by
              obtain ⟨⟨p₁, hp₁⟩, hu₁⟩ := hex u₁; obtain ⟨⟨p₂, hp₂⟩, hu₂⟩ := hex u₂
              obtain ⟨q, hq, h₁q, h₂q⟩ := hdir p₁ hp₁ p₂ hp₂
              let q₁ : q.subalg := ⟨u₁.val, h₁q.1 hu₁⟩; let q₂ : q.subalg := ⟨u₂.val, h₂q.1 hu₂⟩
              rw [toFun_eq u₁ q hq q₁.property, toFun_eq u₂ q hq q₂.property,
                toFun_eq (u₁ ⊓ u₂) q hq (q₁ ⊓ q₂).property]
              exact map_inf q.hom q₁ q₂ }
        extends_f₀ := fun s ↦
          (toFun_eq _ p₀ hp₀ (p₀.le_subalg s.property)).trans (p₀.extends_f₀ s)
      }, fun p hp ↦ ⟨fun _ hx ↦ Set.mem_biUnion hp hx, fun m ↦ toFun_eq _ p hp m.property⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨⟨S, le_rfl, f₀, fun _ ↦ rfl⟩, fun _ hp ↦ hp.elim⟩
  obtain ⟨m, hm⟩ := zorn_le hchain
  have htop : m.subalg = ⊤ := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x : A, x ∉ m.subalg := by
      by_contra hall; push Not at hall
      exact hne (BooleanSubalgebra.ext fun a ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall a⟩)
    obtain ⟨h, hh, -⟩ := (BooleanSubalgebra.exists_adjoin_extension_iff m.hom x
      (BooleanSubalgebra.sikorskiLower m.hom x)).mpr
      ⟨le_rfl, BooleanSubalgebra.sikorskiLower_le_sikorskiUpper m.hom x⟩
    let le_adj : m.subalg ≤ m.subalg.adjoin x := m.subalg.le_adjoin x
    let m' : PartialExt S f₀ :=
      { subalg := m.subalg.adjoin x
        le_subalg := m.le_subalg.trans le_adj
        hom := h
        extends_f₀ := fun s ↦ (hh (BooleanSubalgebra.inclusion m.le_subalg s)).trans
          (m.extends_f₀ s) }
    have hmem : x ∈ m'.subalg := m.subalg.mem_adjoin_self x
    rw [congrArg PartialExt.subalg (hm.eq_of_ge ⟨le_adj, hh⟩)] at hmem
    exact hx hmem
  let toSubalg : BoundedLatticeHom A m.subalg :=
    { toFun := fun a ↦ ⟨a, htop.symm ▸ BooleanSubalgebra.mem_top⟩
      map_bot' := rfl, map_top' := rfl, map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl }
  exact ⟨m.hom.comp toSubalg, fun s ↦ m.extends_f₀ s⟩

/-- Sikorski's injectivity theorem: every complete Boolean algebra `C` is injective in the category
of Boolean algebras and bounded lattice homomorphisms; along any injective `ι : B → A`, every
`f₀ : B → C` factors as `f.comp ι = f₀` for some `f : A → C`. -/
theorem exists_boundedLatticeHom_comp_eq {ι : BoundedLatticeHom B A} (hι : Function.Injective ι)
    (f₀ : BoundedLatticeHom B C) :
    ∃ f : BoundedLatticeHom A C, f.comp ι = f₀ := by
  classical
  let S : BooleanSubalgebra A := (⊤ : BooleanSubalgebra B).map ι
  have hmem : ∀ s : S, ∃ b : B, ι b = s.val := fun s ↦ by
    rcases s.property with ⟨b, -, hb⟩
    exact ⟨b, hb⟩
  let invFun : S → B := fun s ↦ Classical.choose (hmem s)
  have invFun_spec : ∀ s : S, ι (invFun s) = s.val := fun s ↦ Classical.choose_spec (hmem s)
  let invHom : BoundedLatticeHom S B :=
    { toFun := invFun
      map_bot' := hι (by rw [invFun_spec, map_bot]; rfl)
      map_top' := hι (by rw [invFun_spec, map_top]; rfl)
      map_sup' := fun s₁ s₂ ↦ hι (by rw [invFun_spec, map_sup, invFun_spec, invFun_spec]; rfl)
      map_inf' := fun s₁ s₂ ↦ hι (by rw [invFun_spec, map_inf, invFun_spec, invFun_spec]; rfl) }
  obtain ⟨f, hf⟩ := exists_boundedLatticeHom_extension S (f₀.comp invHom)
  exact ⟨f, BoundedLatticeHom.ext fun b ↦ (hf ⟨ι b, ⟨b, trivial, rfl⟩⟩).trans
    (congrArg f₀ (hι (invFun_spec ⟨ι b, ⟨b, trivial, rfl⟩⟩)))⟩

/-- Complete retract theorem: every injective bounded lattice homomorphism `ι : C → A` from a
complete Boolean algebra `C` into a Boolean algebra `A` admits a bounded lattice homomorphism
retraction `r : A → C` with `r.comp ι = BoundedLatticeHom.id C`. -/
theorem exists_retraction_of_injective {ι : BoundedLatticeHom C A} (hι : Function.Injective ι) :
    ∃ r : BoundedLatticeHom A C, r.comp ι = BoundedLatticeHom.id C :=
  exists_boundedLatticeHom_comp_eq hι (BoundedLatticeHom.id C)

end SikorskiExtension

section CompletionUniqueness

variable {B C₁ C₂ : Type*} [BooleanAlgebra B]
  [CompleteBooleanAlgebra C₁] [CompleteBooleanAlgebra C₂]

/-- Essential uniqueness of Dedekind–MacNeille completions: for any two dense embeddings
`ι₁ : B → C₁` and `ι₂ : B → C₂` of a Boolean algebra `B` into complete Boolean algebras `C₁` and
`C₂`, there exists a unique order isomorphism `Φ : C₁ ≃o C₂` such that `∀ b : B, Φ (ι₁ b) = ι₂ b`.
-/
theorem existsUnique_orderIso_of_isDenseEmbedding
    {ι₁ : BoundedLatticeHom B C₁} {ι₂ : BoundedLatticeHom B C₂}
    (h₁ : ι₁.IsDenseEmbedding) (h₂ : ι₂.IsDenseEmbedding) :
    ∃! Φ : C₁ ≃o C₂, ∀ b : B, Φ (ι₁ b) = ι₂ b := by
  obtain ⟨f, hf⟩ := exists_boundedLatticeHom_comp_eq h₁.1 ι₂
  obtain ⟨g, hg⟩ := exists_boundedLatticeHom_comp_eq h₂.1 ι₁
  have hgf : g.comp f = BoundedLatticeHom.id C₁ :=
    h₁.eq_id_of_comp_eq_self (by rw [BoundedLatticeHom.comp_assoc, hf, hg])
  have hfg : f.comp g = BoundedLatticeHom.id C₂ :=
    h₂.eq_id_of_comp_eq_self (by rw [BoundedLatticeHom.comp_assoc, hg, hf])
  let Φ : C₁ ≃o C₂ :=
    { toFun := f, invFun := g
      left_inv := DFunLike.congr_fun hgf, right_inv := DFunLike.congr_fun hfg
      map_rel_iff' := fun {x y} ↦ ⟨fun (hxy : f x ≤ f y) ↦ by
        have h : (g.comp f) x ≤ (g.comp f) y := OrderHomClass.mono g hxy
        rwa [hgf] at h,
        fun hxy ↦ OrderHomClass.mono f hxy⟩ }
  exact ⟨Φ, DFunLike.congr_fun hf, fun Ψ hΨ ↦
    h₁.orderIso_eq_of_comp_eq fun b ↦ (hΨ b).trans (DFunLike.congr_fun hf b).symm⟩

end CompletionUniqueness
end CompleteBooleanAlgebra
