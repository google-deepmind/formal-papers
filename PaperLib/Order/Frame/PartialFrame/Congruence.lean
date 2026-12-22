module

public import PaperLib.Order.Frame.PartialFrame.Selection

/-!
# Congruence Frames of Partial Frames

This module develops `\mathcal{S}`-congruences on a partial frame `L` relative to a selection
function `S`, the frame structure on the congruence lattice `PaperLib.Order.SCongruence S L`,
closed and open congruences `\nabla_a` and `\Delta_a`, quotient partial frames `L / \theta`, the
universal property and epimorphic uniqueness of `\nabla : L \to \mathcal{C}_{\mathcal{S}} L`,
covariant functoriality and its right adjoint along partial frame homomorphisms, and the Madden
congruence and quotient.

## Main definitions

- `PaperLib.Order.SCongruence`, `PaperLib.Order.SCongruence.instCompleteLattice`,
  `PaperLib.Order.SCongruence.instFrame`, `PaperLib.Order.SCongruence.closure`:
  `\mathcal{S}`-congruences, their complete lattice and full frame structure, and generated
  `\mathcal{S}`-congruences.
- `PaperLib.Order.SCongruence.nabla`, `PaperLib.Order.SCongruence.delta`: closed and open
  congruences.
- `PaperLib.Order.SCongruence.Quotient`, `PaperLib.Order.SCongruence.instPartialFrameQuotient`,
  `PaperLib.Order.SCongruence.ker`, `PaperLib.Order.SCongruence.mkHom`,
  `PaperLib.Order.SCongruence.lift`: quotient partial frames, congruence kernels, and quotient
  factorizations.
- `PaperLib.Order.SCongruence.nablaHom`, `PaperLib.Order.SCongruence.liftComplemented`: the
  `\mathcal{S}`-frame embedding into the congruence frame and its universal extension for morphisms
  with complemented image.
- `PaperLib.Order.SCongruence.map`, `PaperLib.Order.SCongruence.comap`: covariant functoriality of
  congruence frames and its inverse-image right adjoint.
- `PaperLib.Order.SCongruence.madden`, `PaperLib.Order.SCongruence.liftMadden`: the Madden
  congruence and quotient factorization.

## Main results

- `PaperLib.Order.SCongruence.isCompl_nabla_delta`,
  `PaperLib.Order.SCongruence.eq_iSup_nabla_inf_delta`,
  `PaperLib.Order.SCongruence.mem_nabla_sup`, `PaperLib.Order.SCongruence.mem_delta_sup`:
  complementation, join decomposition, and explicit join formulas for closed and open congruences.
- `PaperLib.Order.SCongruence.lift_unique`, `PaperLib.Order.SCongruence.lift_bijective_iff`:
  universal factorization and first isomorphism characterization for quotient partial frames.
- `PaperLib.FrameHom.eq_of_comp_nabla`,
  `PaperLib.Order.SCongruence.existsUnique_liftComplemented`: epimorphic uniqueness and universal
  property of the congruence frame embedding.
- `PaperLib.Order.SCongruence.gc_map_comap`, `PaperLib.Order.SCongruence.map_eq_closure`: Galois
  connection between `map` and `comap` and generated-congruence formula.
- `PaperLib.Order.SCongruence.isDense_mkHom_iff`,
  `PaperLib.Order.SCongruence.existsUnique_liftMadden`: characterization of the Madden congruence
  as the largest dense `\mathcal{S}`-congruence and the universal property of the Madden quotient.

## References

- A. Schauerte and J. Frith, *Partial frames, their free frames and their congruence frames*,
  Electronic Notes in Theoretical Informatics and Computer Science (2023),
  DOI `10.46298/entics.10459`.
- J. J. Madden, *$\kappa$-frames*, Journal of Pure and Applied Algebra **70** (1991), 107–127,
  DOI `10.1016/0022-4049(91)90009-L`.
- J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Frontiers in Mathematics,
  Birkhäuser Basel (2011), ISBN `978-3-0348-0153-9`.
-/

public section

universe u

namespace PaperLib

namespace Order

/-- An `\mathcal{S}`-congruence on a partial frame `L` is an equivalence relation on `L`
compatible with binary meets `⊓` and with `S`-designated joins
`PaperLib.Order.PartialFrame.sJoin`. -/
structure SCongruence (S : SelectionFunction.{u}) (L : Type u)
    [DistribLattice L] [BoundedOrder L] [PartialFrame S L] where
  /-- The underlying set of related pairs in `L × L`. -/
  carrier : Set (L × L)
  /-- Reflexivity of the congruence relation. -/
  refl' : ∀ a : L, (a, a) ∈ carrier
  /-- Symmetry of the congruence relation. -/
  symm' : ∀ {a b : L}, (a, b) ∈ carrier → (b, a) ∈ carrier
  /-- Transitivity of the congruence relation. -/
  trans' : ∀ {a b c : L}, (a, b) ∈ carrier → (b, c) ∈ carrier → (a, c) ∈ carrier
  /-- Compatibility with binary meets `⊓`. -/
  inf' : ∀ {a b c d : L}, (a, b) ∈ carrier → (c, d) ∈ carrier → (a ⊓ c, b ⊓ d) ∈ carrier
  /-- Compatibility with `S`-designated joins. -/
  sJoin' : ∀ {A : Set (L × L)}, A ⊆ carrier → (Prod.fst '' A) ∈ S.selected L →
    (Prod.snd '' A) ∈ S.selected L →
    (PartialFrame.sJoin (Prod.fst '' A), PartialFrame.sJoin (Prod.snd '' A)) ∈ carrier

namespace SCongruence

section Basic
variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- `SetLike` instance on `PaperLib.Order.SCongruence S L` as subsets of `L × L`. -/
instance instSetLike : SetLike (SCongruence S L) (L × L) where
  coe θ := θ.carrier
  coe_injective θ φ h := by cases θ; cases φ; congr

/-- Partial order on `PaperLib.Order.SCongruence S L` by inclusion of subsets of `L × L`. -/
instance instPartialOrder : PartialOrder (SCongruence S L) := .ofSetLike (SCongruence S L)

@[ext] lemma ext {θ φ : SCongruence S L} (h : ∀ a b : L, (a, b) ∈ θ ↔ (a, b) ∈ φ) :
    θ = φ := SetLike.ext fun p ↦ h p.1 p.2

@[simp] lemma mem_mk {s : Set (L × L)} {hr hs ht hi hj} {p : L × L} :
    p ∈ SCongruence.mk (S := S) (L := L) s hr hs ht hi hj ↔ p ∈ s := Iff.rfl

@[simp, norm_cast] lemma coe_mk {s : Set (L × L)} {hr hs ht hi hj} :
    (SCongruence.mk (S := S) (L := L) s hr hs ht hi hj : Set (L × L)) = s := rfl

@[norm_cast] lemma coe_le_coe {θ φ : SCongruence S L} :
    (θ : Set (L × L)) ⊆ (φ : Set (L × L)) ↔ θ ≤ φ := Iff.rfl

lemma le_iff {θ φ : SCongruence S L} : θ ≤ φ ↔ ∀ ⦃a b : L⦄, (a, b) ∈ θ → (a, b) ∈ φ :=
  ⟨fun h _ _ hab ↦ h hab, fun h _ hp ↦ h hp⟩

/-- The binary relation `L → L → Prop` associated to an `PaperLib.Order.SCongruence S L`. -/
@[expose] def Rel (θ : SCongruence S L) (a b : L) : Prop := (a, b) ∈ θ

lemma rel_def (θ : SCongruence S L) : θ.Rel = fun a b ↦ (a, b) ∈ θ := rfl

@[simp, grind =] lemma rel_iff {θ : SCongruence S L} {a b : L} :
    θ.Rel a b ↔ (a, b) ∈ θ := Iff.rfl

/-- The underlying `Setoid L` of an `PaperLib.Order.SCongruence S L`. -/
@[expose] def toSetoid (θ : SCongruence S L) : Setoid L where
  r a b := (a, b) ∈ θ; iseqv := ⟨θ.refl', θ.symm', θ.trans'⟩

lemma toSetoid_def (θ : SCongruence S L) : θ.toSetoid.r = fun a b ↦ (a, b) ∈ θ := rfl

@[simp] lemma mem_toSetoid {θ : SCongruence S L} {a b : L} :
    θ.toSetoid a b ↔ (a, b) ∈ θ := Iff.rfl

/-- Passing to `PaperLib.Order.SCongruence.toSetoid` is injective. -/
theorem toSetoid_injective : Function.Injective (toSetoid (S := S) (L := L)) :=
  fun _ _ h ↦ ext fun a b ↦ Setoid.ext_iff.mp h a b

lemma refl (θ : SCongruence S L) (a : L) : (a, a) ∈ θ := θ.refl' a

lemma symm {θ : SCongruence S L} {a b : L} (h : (a, b) ∈ θ) : (b, a) ∈ θ := θ.symm' h

lemma trans {θ : SCongruence S L} {a b c : L} (h₁ : (a, b) ∈ θ) (h₂ : (b, c) ∈ θ) :
    (a, c) ∈ θ := θ.trans' h₁ h₂

lemma inf_mem {θ : SCongruence S L} {a b c d : L} (h₁ : (a, b) ∈ θ) (h₂ : (c, d) ∈ θ) :
    (a ⊓ c, b ⊓ d) ∈ θ := θ.inf' h₁ h₂

lemma sJoin_mem {θ : SCongruence S L} {A : Set (L × L)} (hA : A ⊆ θ)
    (hfst : (Prod.fst '' A) ∈ S.selected L) (hsnd : (Prod.snd '' A) ∈ S.selected L) :
    (PartialFrame.sJoin (Prod.fst '' A), PartialFrame.sJoin (Prod.snd '' A)) ∈ θ :=
  θ.sJoin' hA hfst hsnd

/-- Indexed form of designated-join compatibility for `PaperLib.Order.SCongruence`. -/
theorem sJoin_range_mem {θ : SCongruence S L} {ι : Sort*} {a b : ι → L}
    (hab : ∀ i, (a i, b i) ∈ θ) (ha : Set.range a ∈ S.selected L)
    (hb : Set.range b ∈ S.selected L) :
    (PartialFrame.sJoin (Set.range a), PartialFrame.sJoin (Set.range b)) ∈ θ := by
  let A : Set (L × L) := Set.range (fun i ↦ (a i, b i))
  have hA : A ⊆ θ := by rintro _ ⟨i, rfl⟩; exact hab i
  have hfst : Prod.fst '' A = Set.range a := by ext x; simp [A]
  have hsnd : Prod.snd '' A = Set.range b := by ext x; simp [A]
  have hmem := θ.sJoin_mem hA (hfst ▸ ha) (hsnd ▸ hb); rwa [hfst, hsnd] at hmem

/-- Every `PaperLib.Order.SCongruence` is closed under binary joins `⊔`. -/
theorem sup_mem {θ : SCongruence S L} {a b c d : L} (h₁ : (a, b) ∈ θ) (h₂ : (c, d) ∈ θ) :
    (a ⊔ c, b ⊔ d) ∈ θ := by
  let A : Set (L × L) := {(a, b), (c, d)}
  have hfst : Prod.fst '' A = {a, c} := by ext x; simp [A]
  have hsnd : Prod.snd '' A = {b, d} := by ext x; simp [A]
  simpa [hfst, hsnd] using θ.sJoin_mem (Set.insert_subset_iff.mpr ⟨h₁,
    Set.singleton_subset_iff.mpr h₂⟩) (hfst ▸ S.pair_mem a c) (hsnd ▸ S.pair_mem b d)

/-- A pair `(x, y)` lies in `θ` if and only if `(x ⊓ y, x ⊔ y)` lies in `θ`. -/
theorem mem_inf_sup_iff {θ : SCongruence S L} {x y : L} :
    (x, y) ∈ θ ↔ (x ⊓ y, x ⊔ y) ∈ θ := by
  refine ⟨fun h ↦ θ.trans (by simpa using θ.inf_mem h (θ.refl y))
    (by simpa [sup_idem, sup_comm] using θ.symm (θ.sup_mem (θ.refl y) h)), fun h ↦ ?_⟩
  have hx : (x ⊓ y, x) ∈ θ := by
    simpa [inf_eq_left.mpr (inf_le_left : x ⊓ y ≤ x),
      inf_eq_right.mpr (le_sup_left : x ≤ x ⊔ y)] using θ.inf_mem h (θ.refl x)
  have hy : (x ⊓ y, y) ∈ θ := by
    simpa [inf_eq_left.mpr (inf_le_right : x ⊓ y ≤ y),
      inf_eq_right.mpr (le_sup_right : y ≤ x ⊔ y)] using θ.inf_mem h (θ.refl y)
  exact θ.trans (θ.symm hx) hy

/-- Every `PaperLib.Order.SCongruence` class is convex: if `(a, b) ∈ θ` and `u, v ∈ [a, b]`, then
`(u, v) ∈ θ`. -/
theorem mem_of_le_of_mem {θ : SCongruence S L} {a b u v : L} (hab : (a, b) ∈ θ)
    (hau : a ≤ u) (hub : u ≤ b) (hav : a ≤ v) (hvb : v ≤ b) : (u, v) ∈ θ := by
  have hu : (a, u) ∈ θ := by
    simpa [inf_eq_left.mpr hau, inf_eq_right.mpr hub] using θ.inf_mem hab (θ.refl u)
  have hv : (a, v) ∈ θ := by
    simpa [inf_eq_left.mpr hav, inf_eq_right.mpr hvb] using θ.inf_mem hab (θ.refl v)
  exact θ.trans (θ.symm hu) hv

end Basic

section CompleteLattice
variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- The diagonal (bottom) `PaperLib.Order.SCongruence`. -/
instance instBot : Bot (SCongruence S L) where
  bot :=
    { carrier := {p : L × L | p.1 = p.2}, refl' := fun _ ↦ rfl
      symm' := Eq.symm, trans' := Eq.trans, inf' := fun h₁ h₂ ↦ congrArg₂ (· ⊓ ·) h₁ h₂
      sJoin' := fun {A} hA _ _ ↦ by
        have heq : Prod.fst '' A = Prod.snd '' A := by
          ext x; exact ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (hA hp).symm⟩,
            by rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, hA hp⟩⟩
        rw [heq]; rfl }

lemma bot_def : ((⊥ : SCongruence S L) : Set (L × L)) = {p : L × L | p.1 = p.2} := rfl

@[simp, grind =] lemma mem_bot {a b : L} : (a, b) ∈ (⊥ : SCongruence S L) ↔ a = b := Iff.rfl

/-- The universal (top) `PaperLib.Order.SCongruence`. -/
instance instTop : Top (SCongruence S L) where
  top :=
    { carrier := Set.univ, refl' := fun _ ↦ trivial, symm' := fun _ ↦ trivial
      trans' := fun _ _ ↦ trivial, inf' := fun _ _ ↦ trivial, sJoin' := fun _ _ _ ↦ trivial }

lemma top_def : ((⊤ : SCongruence S L) : Set (L × L)) = Set.univ := rfl

@[simp] lemma mem_top (a b : L) : (a, b) ∈ (⊤ : SCongruence S L) := trivial

/-- Binary meet (intersection) of `PaperLib.Order.SCongruence`s. -/
instance instMin : Min (SCongruence S L) where
  min θ φ :=
    { carrier := (θ : Set (L × L)) ∩ φ
      refl' := fun a ↦ ⟨θ.refl a, φ.refl a⟩, symm' := fun h ↦ ⟨θ.symm h.1, φ.symm h.2⟩
      trans' := fun h₁ h₂ ↦ ⟨θ.trans h₁.1 h₂.1, φ.trans h₁.2 h₂.2⟩
      inf' := fun h₁ h₂ ↦ ⟨θ.inf_mem h₁.1 h₂.1, φ.inf_mem h₁.2 h₂.2⟩
      sJoin' := fun hA hf hs ↦ ⟨θ.sJoin_mem (hA.trans Set.inter_subset_left) hf hs,
        φ.sJoin_mem (hA.trans Set.inter_subset_right) hf hs⟩ }

lemma inf_def (θ φ : SCongruence S L) :
    ((θ ⊓ φ : SCongruence S L) : Set (L × L)) = (θ : Set (L × L)) ∩ φ := rfl

@[simp, grind =] lemma mem_inf {θ φ : SCongruence S L} {a b : L} :
    (a, b) ∈ θ ⊓ φ ↔ (a, b) ∈ θ ∧ (a, b) ∈ φ := Iff.rfl

/-- Arbitrary infimum (intersection) of a set of `PaperLib.Order.SCongruence`s. -/
instance instInfSet : InfSet (SCongruence S L) where
  sInf T :=
    { carrier := {p : L × L | ∀ θ ∈ T, p ∈ θ}
      refl' := fun a θ _ ↦ θ.refl a, symm' := fun h θ hθ ↦ θ.symm (h θ hθ)
      trans' := fun h₁ h₂ θ hθ ↦ θ.trans (h₁ θ hθ) (h₂ θ hθ)
      inf' := fun h₁ h₂ θ hθ ↦ θ.inf_mem (h₁ θ hθ) (h₂ θ hθ)
      sJoin' := fun hA hf hs θ hθ ↦ θ.sJoin_mem (fun _ hp ↦ hA hp θ hθ) hf hs }

lemma sInf_def (T : Set (SCongruence S L)) :
    ((sInf T : SCongruence S L) : Set (L × L)) = {p : L × L | ∀ θ ∈ T, p ∈ θ} := rfl

@[simp, grind =] lemma mem_sInf {T : Set (SCongruence S L)} {a b : L} :
    (a, b) ∈ sInf T ↔ ∀ θ ∈ T, (a, b) ∈ θ := Iff.rfl

/-- Complete lattice structure on `PaperLib.Order.SCongruence S L` with meets given by set
intersections. -/
instance instCompleteLattice : CompleteLattice (SCongruence S L) where
  inf := Min.min
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le θ := by rintro ⟨a, b⟩ (h : a = b); rw [h]; exact θ.refl b
  __ := completeLatticeOfInf (SCongruence S L) fun _ ↦
    ⟨fun _ hθ _ h ↦ h _ hθ, fun _ hb _ h _ hθ ↦ hb hθ h⟩

lemma iInf_def {ι : Sort*} (f : ι → SCongruence S L) :
    ((⨅ i, f i : SCongruence S L) : Set (L × L)) = {p : L × L | ∀ i, p ∈ f i} := by
  ext ⟨a, b⟩; simp only [iInf, mem_sInf, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, SetLike.mem_coe, Set.mem_ofPred_eq]

@[simp, grind =] lemma mem_iInf {ι : Sort*} {f : ι → SCongruence S L} {a b : L} :
    (a, b) ∈ (⨅ i, f i) ↔ ∀ i, (a, b) ∈ f i := by
  rw [iInf, mem_sInf]; exact ⟨fun h i ↦ h (f i) ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩

/-- The `PaperLib.Order.SCongruence` generated by a subset `A ⊆ L × L`. -/
@[expose] def closure (A : Set (L × L)) : SCongruence S L := sInf {θ : SCongruence S L | A ⊆ θ}

lemma closure_def (A : Set (L × L)) :
    closure (S := S) A = sInf {θ : SCongruence S L | A ⊆ θ} := rfl

/-- Any subset `A ⊆ L × L` is contained in its generated congruence `closure A`. -/
theorem subset_closure (A : Set (L × L)) : A ⊆ closure (S := S) A :=
  fun _ hp ↦ mem_sInf.mpr fun _ hθ ↦ hθ hp

/-- `PaperLib.Order.SCongruence.closure A` is the least `PaperLib.Order.SCongruence`
containing `A`. -/
theorem closure_min {A : Set (L × L)} {θ : SCongruence S L} (h : A ⊆ θ) :
    closure (S := S) A ≤ θ := sInf_le (s := {θ : SCongruence S L | A ⊆ θ}) h

lemma closure_le_iff {A : Set (L × L)} {θ : SCongruence S L} :
    closure (S := S) A ≤ θ ↔ A ⊆ θ := ⟨fun h ↦ (subset_closure A).trans h, closure_min⟩

/-- Monotonicity of `PaperLib.Order.SCongruence.closure`. -/
theorem closure_mono {A B : Set (L × L)} (h : A ⊆ B) :
    closure (S := S) A ≤ closure (S := S) B := closure_min (h.trans (subset_closure B))

lemma closure_singleton_le_iff {a b : L} {θ : SCongruence S L} :
    closure (S := S) {(a, b)} ≤ θ ↔ (a, b) ∈ θ := by
  rw [closure_le_iff, Set.singleton_subset_iff]; rfl

end CompleteLattice

section ClosedOpen
variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

private lemma isLUB_sup_image_of_nonempty {M : Type*} [SemilatticeSup M] (a : M) {B : Set M}
    {s : M} (hne : B.Nonempty) (hs : IsLUB B s) : IsLUB ((fun x ↦ x ⊔ a) '' B) (s ⊔ a) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact sup_le_sup_right (hs.1 hx) a, fun u hu ↦ ?_⟩
  rcases hne with ⟨b₀, hb₀⟩
  exact sup_le (hs.2 fun x hx ↦ le_sup_left.trans (hu ⟨x, hx, rfl⟩))
    (le_sup_right.trans (hu ⟨b₀, hb₀, rfl⟩))

private lemma fst_image_prodMap {α β : Type*} (f : α → β) (A : Set (α × α)) :
    Prod.fst '' (Prod.map f f '' A) = f '' (Prod.fst '' A) := by
  rw [Set.image_image, Set.image_image]; rfl

private lemma snd_image_prodMap {α β : Type*} (f : α → β) (A : Set (α × α)) :
    Prod.snd '' (Prod.map f f '' A) = f '' (Prod.snd '' A) := by
  rw [Set.image_image, Set.image_image]; rfl

private lemma fst_image_mk_left {α β : Type*} (a : α) {B : Set β} (hB : B.Nonempty) :
    Prod.fst '' ((fun b ↦ (a, b)) '' B) = {a} := by
  ext x; simp only [Set.mem_image, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨_, ⟨b, _, rfl⟩, rfl⟩; rfl,
    fun h ↦ let ⟨b, hb⟩ := hB; ⟨(a, b), ⟨b, hb, rfl⟩, h.symm⟩⟩

private lemma snd_image_mk_left {α β : Type*} (a : α) (B : Set β) :
    Prod.snd '' ((fun b ↦ (a, b)) '' B) = B := by
  ext x; simp only [Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact hb, fun hx ↦ ⟨(a, x), ⟨x, hx, rfl⟩, rfl⟩⟩

private lemma image_fst_eq_snd_of_rel {α β : Type*} (f : α → β) {A : Set (α × α)}
    (hA : ∀ p ∈ A, f p.1 = f p.2) : f '' (Prod.fst '' A) = f '' (Prod.snd '' A) := by
  ext z; exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, (hA p hp).symm⟩,
    by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, hA p hp⟩⟩

/-- The closed `PaperLib.Order.SCongruence` `\nabla_a` associated to `a : L`, relating `x` and `y`
iff `x ⊔ a = y ⊔ a`. -/
@[expose] def nabla (a : L) : SCongruence S L where
  carrier := {p : L × L | p.1 ⊔ a = p.2 ⊔ a}
  refl' _ := rfl; symm' := Eq.symm; trans' := Eq.trans
  inf' {w x y z} (h₁ : w ⊔ a = x ⊔ a) (h₂ : y ⊔ a = z ⊔ a) := by
    change (w ⊓ y) ⊔ a = (x ⊓ z) ⊔ a; rw [sup_inf_right, h₁, h₂, sup_inf_right]
  sJoin' {A} hA hfst hsnd := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · have h1 := isLUB_sup_image_of_nonempty a (hne.image Prod.fst) (PartialFrame.isLUB_sJoin hfst)
      have h2 := isLUB_sup_image_of_nonempty a (hne.image Prod.snd) (PartialFrame.isLUB_sJoin hsnd)
      rw [image_fst_eq_snd_of_rel (· ⊔ a) hA] at h1; exact h1.unique h2

lemma nabla_def (a : L) : (nabla (S := S) a : Set (L × L)) = {p : L × L | p.1 ⊔ a = p.2 ⊔ a} :=
  rfl

@[simp, grind =] lemma mem_nabla {a x y : L} :
    (x, y) ∈ nabla (S := S) a ↔ x ⊔ a = y ⊔ a := Iff.rfl

/-- `\nabla_a` is the `PaperLib.Order.SCongruence` generated by `(⊥, a)`. -/
theorem nabla_eq_closure (a : L) : nabla (S := S) a = closure {(⊥, a)} := by
  refine le_antisymm ?_ (closure_min (Set.singleton_subset_iff.mpr (by simp)))
  rintro ⟨x, y⟩ (hxy : x ⊔ a = y ⊔ a)
  let θ := closure (S := S) {(⊥, a)}
  have hx : (x, x ⊔ a) ∈ θ := by
    simpa using θ.sup_mem (θ.refl x) (subset_closure _ (Set.mem_singleton _))
  have hy : (y, y ⊔ a) ∈ θ := by
    simpa using θ.sup_mem (θ.refl y) (subset_closure _ (Set.mem_singleton _))
  exact θ.trans hx (hxy ▸ θ.symm hy)

@[simp] theorem nabla_bot : nabla (S := S) (⊥ : L) = ⊥ := by ext x y; simp

@[simp] theorem nabla_top : nabla (S := S) (⊤ : L) = ⊤ := by ext x y; simp

/-- Order characterization for closed congruences: `\nabla_a ≤ \nabla_b ↔ a ≤ b`. -/
theorem nabla_le_iff {a b : L} : nabla (S := S) a ≤ nabla b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ le_iff.mpr fun x y hxy ↦ ?_⟩
  · have hmem : (⊥, a) ∈ nabla (S := S) b := h (by simp : (⊥, a) ∈ nabla (S := S) a)
    exact sup_eq_right.mp (by simpa using (mem_nabla.mp hmem).symm)
  · rw [mem_nabla] at hxy ⊢
    calc x ⊔ b = (x ⊔ a) ⊔ b := by rw [sup_assoc, sup_eq_right.mpr hab]
      _ = (y ⊔ a) ⊔ b := by rw [hxy]
      _ = y ⊔ b := by rw [sup_assoc, sup_eq_right.mpr hab]

/-- `PaperLib.Order.SCongruence.nabla` is monotone. -/
theorem nabla_mono : Monotone (nabla (S := S) (L := L)) := fun _ _ h ↦ nabla_le_iff.mpr h

/-- `PaperLib.Order.SCongruence.nabla` is strictly monotone. -/
theorem nabla_strictMono : StrictMono (nabla (S := S) (L := L)) :=
  fun _ _ h ↦ lt_of_le_of_ne (nabla_mono h.le) fun heq ↦ h.not_ge (nabla_le_iff.mp heq.ge)

/-- `PaperLib.Order.SCongruence.nabla` is injective. -/
theorem nabla_injective : Function.Injective (nabla (S := S) (L := L)) :=
  fun _ _ h ↦ le_antisymm (nabla_le_iff.mp h.le) (nabla_le_iff.mp h.ge)

/-- `PaperLib.Order.SCongruence.nabla` preserves binary meets. -/
theorem nabla_inf (a b : L) : nabla (S := S) (a ⊓ b) = nabla a ⊓ nabla b := by
  refine le_antisymm (le_inf (nabla_mono inf_le_left) (nabla_mono inf_le_right)) ?_
  rintro ⟨x, y⟩ ⟨(hx : x ⊔ a = y ⊔ a), (hy : x ⊔ b = y ⊔ b)⟩
  change x ⊔ (a ⊓ b) = y ⊔ (a ⊓ b); rw [sup_inf_left, hx, hy, ← sup_inf_left]

/-- `PaperLib.Order.SCongruence.nabla` preserves `S`-designated joins. -/
theorem nabla_sJoin {B : Set L} (hB : B ∈ S.selected L) :
    nabla (S := S) (PartialFrame.sJoin B) = ⨆ b ∈ B, nabla b := by
  refine le_antisymm ?_ (iSup₂_le fun b hb ↦ nabla_mono (PartialFrame.le_sJoin hB hb))
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  · let θ : SCongruence S L := ⨆ b ∈ B, nabla b
    let A : Set (L × L) := (fun b ↦ (⊥, b)) '' B
    have hA : A ⊆ θ := by
      rintro _ ⟨b, hb, rfl⟩
      exact le_biSup (fun b ↦ nabla (S := S) b) hb (by simp : (⊥, b) ∈ nabla (S := S) b)
    have hmem := θ.sJoin_mem hA (fst_image_mk_left (⊥ : L) hne ▸ S.singleton_mem ⊥)
      ((snd_image_mk_left (⊥ : L) B).symm ▸ hB)
    rw [fst_image_mk_left (⊥ : L) hne, snd_image_mk_left (⊥ : L) B,
      PartialFrame.sJoin_singleton] at hmem
    rwa [nabla_eq_closure, closure_singleton_le_iff]

/-- `PaperLib.Order.SCongruence.nabla` preserves binary joins. -/
theorem nabla_sup (a b : L) : nabla (S := S) (a ⊔ b) = nabla a ⊔ nabla b := by
  simpa [PartialFrame.sJoin_pair, iSup_or, iSup_sup_eq] using nabla_sJoin (S := S) (S.pair_mem a b)

/-- The open `PaperLib.Order.SCongruence` `\Delta_a` associated to `a : L`, relating `x` and `y` iff
`x ⊓ a = y ⊓ a`. -/
@[expose] def delta (a : L) : SCongruence S L where
  carrier := {p : L × L | p.1 ⊓ a = p.2 ⊓ a}
  refl' _ := rfl; symm' := Eq.symm; trans' := Eq.trans
  inf' {w x y z} (h₁ : w ⊓ a = x ⊓ a) (h₂ : y ⊓ a = z ⊓ a) := by
    change (w ⊓ y) ⊓ a = (x ⊓ z) ⊓ a
    calc (w ⊓ y) ⊓ a = (w ⊓ a) ⊓ (y ⊓ a) := by ac_rfl
      _ = (x ⊓ a) ⊓ (z ⊓ a) := by rw [h₁, h₂]
      _ = (x ⊓ z) ⊓ a := by ac_rfl
  sJoin' {A} hA hfst hsnd := by
    change PartialFrame.sJoin (Prod.fst '' A) ⊓ a = PartialFrame.sJoin (Prod.snd '' A) ⊓ a
    rw [PartialFrame.sJoin_inf hfst, PartialFrame.sJoin_inf hsnd,
      image_fst_eq_snd_of_rel (· ⊓ a) hA]

lemma delta_def (a : L) : (delta (S := S) a : Set (L × L)) = {p : L × L | p.1 ⊓ a = p.2 ⊓ a} :=
  rfl

@[simp, grind =] lemma mem_delta {a x y : L} :
    (x, y) ∈ delta (S := S) a ↔ x ⊓ a = y ⊓ a := Iff.rfl

/-- `\Delta_a` is the `PaperLib.Order.SCongruence` generated by `(a, ⊤)`. -/
theorem delta_eq_closure (a : L) : delta (S := S) a = closure {(a, ⊤)} := by
  refine le_antisymm ?_ (closure_min (Set.singleton_subset_iff.mpr (by simp)))
  rintro ⟨x, y⟩ (hxy : x ⊓ a = y ⊓ a)
  let θ := closure (S := S) {(a, ⊤)}
  have hx : (x ⊓ a, x) ∈ θ := by
    simpa using θ.inf_mem (θ.refl x) (subset_closure _ (Set.mem_singleton _))
  have hy : (y ⊓ a, y) ∈ θ := by
    simpa using θ.inf_mem (θ.refl y) (subset_closure _ (Set.mem_singleton _))
  exact θ.trans (θ.symm hx) (hxy ▸ hy)

@[simp] theorem delta_top : delta (S := S) (⊤ : L) = ⊥ := by ext x y; simp

@[simp] theorem delta_bot : delta (S := S) (⊥ : L) = ⊤ := by ext x y; simp

/-- Order characterization for open congruences: `\Delta_a ≤ \Delta_b ↔ b ≤ a`. -/
theorem delta_le_iff {a b : L} : delta (S := S) a ≤ delta b ↔ b ≤ a := by
  refine ⟨fun h ↦ ?_, fun hba ↦ le_iff.mpr fun x y hxy ↦ ?_⟩
  · have hmem : (a, ⊤) ∈ delta (S := S) b := h (by simp : (a, ⊤) ∈ delta (S := S) a)
    exact inf_eq_right.mp (by simpa using mem_delta.mp hmem)
  · rw [mem_delta] at hxy ⊢
    calc x ⊓ b = (x ⊓ a) ⊓ b := by rw [inf_assoc, inf_eq_right.mpr hba]
      _ = (y ⊓ a) ⊓ b := by rw [hxy]
      _ = y ⊓ b := by rw [inf_assoc, inf_eq_right.mpr hba]

/-- `PaperLib.Order.SCongruence.delta` is antitone. -/
theorem delta_anti : Antitone (delta (S := S) (L := L)) := fun _ _ h ↦ delta_le_iff.mpr h

/-- For `a ≤ b`, `\Delta_a ⊓ \nabla_b` is the principal congruence generated by `(a, b)`. -/
theorem delta_inf_nabla_eq_closure {a b : L} (hab : a ≤ b) :
    delta (S := S) a ⊓ nabla b = closure {(a, b)} := by
  refine le_antisymm ?_ (closure_min (Set.singleton_subset_iff.mpr
    ⟨by change a ⊓ a = b ⊓ a; rw [inf_idem, inf_eq_right.mpr hab],
     by change a ⊔ b = b ⊔ b; rw [sup_idem, sup_eq_right.mpr hab]⟩))
  rintro ⟨x, y⟩ ⟨(ha : x ⊓ a = y ⊓ a), (hb : x ⊔ b = y ⊔ b)⟩
  let θ := closure (S := S) {(a, b)}
  have hm : (a, b) ∈ θ := subset_closure _ (Set.mem_singleton _)
  have h₁ : ((x ⊓ y) ⊔ (x ⊓ a), (x ⊓ y) ⊔ (x ⊓ b)) ∈ θ :=
    θ.sup_mem (θ.refl _) (θ.inf_mem (θ.refl _) hm)
  have h₂ : ((x ⊓ y) ⊔ (y ⊓ a), (x ⊓ y) ⊔ (y ⊓ b)) ∈ θ :=
    θ.sup_mem (θ.refl _) (θ.inf_mem (θ.refl _) hm)
  have hx_eq : x = (x ⊓ y) ⊔ (x ⊓ b) := by rw [← inf_sup_left, ← hb, inf_sup_self]
  have hy_eq : y = (x ⊓ y) ⊔ (y ⊓ b) := by rw [inf_comm x y, ← inf_sup_left, hb, inf_sup_self]
  rw [← hx_eq] at h₁; rw [← hy_eq, ← ha] at h₂; exact θ.trans (θ.symm h₁) h₂

/-- Every principal congruence `closure {(x, y)}` equals `\Delta_{x ⊓ y} ⊓ \nabla_{x ⊔ y}`. -/
theorem closure_pair_eq (x y : L) :
    closure (S := S) {(x, y)} = delta (x ⊓ y) ⊓ nabla (x ⊔ y) := by
  rw [delta_inf_nabla_eq_closure (inf_le_sup : x ⊓ y ≤ x ⊔ y)]
  exact le_antisymm (closure_min (Set.singleton_subset_iff.mpr ((closure (S := S)
    {(x ⊓ y, x ⊔ y)}).mem_inf_sup_iff.mpr (subset_closure _ (Set.mem_singleton _)))))
    (closure_min (Set.singleton_subset_iff.mpr ((closure (S := S)
      {(x, y)}).mem_inf_sup_iff.mp (subset_closure _ (Set.mem_singleton _)))))

theorem closure_pair_eq_inf_sup (x y : L) :
    closure (S := S) {(x, y)} = closure {(x ⊓ y, x ⊔ y)} := by
  rw [closure_pair_eq, delta_inf_nabla_eq_closure inf_le_sup]

end ClosedOpen

section Frame
variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

private lemma delta_inf_nabla_mem_iff {u v s t : L} (hst : s ≤ t) :
    (s, t) ∈ delta (S := S) u ⊓ nabla v ↔ t ⊓ u ≤ s ∧ t ≤ s ⊔ v := by
  simp only [mem_inf, mem_delta, mem_nabla]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁ ▸ inf_le_left, h₂ ▸ le_sup_left⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨le_antisymm (inf_le_inf_right u hst) (le_inf h₁ inf_le_right),
     le_antisymm (sup_le (hst.trans le_sup_left) le_sup_right) (sup_le h₂ le_sup_right)⟩⟩

private lemma le_of_mem_himp_cond {θ φ : SCongruence S L} (x y : L)
    (h : ∀ s t : L, s ≤ t → (s, t) ∈ θ → t ⊓ (x ⊓ y) ≤ s → t ≤ s ⊔ (x ⊔ y) → (s, t) ∈ φ) :
    delta (S := S) (x ⊓ y) ⊓ nabla (x ⊔ y) ⊓ θ ≤ φ := by
  rintro ⟨s, t⟩ ⟨⟨hsd, hsn⟩, hst⟩; rw [φ.mem_inf_sup_iff]
  have h1 := (delta (S := S) (x ⊓ y) ⊓ nabla (x ⊔ y)).mem_inf_sup_iff.mp ⟨hsd, hsn⟩
  have h2 := (delta_inf_nabla_mem_iff (S := S) (inf_le_sup : s ⊓ t ≤ s ⊔ t)).mp h1
  exact h (s ⊓ t) (s ⊔ t) inf_le_sup (θ.mem_inf_sup_iff.mp hst) h2.1 h2.2

private lemma himpCon_mem_of_le {θ φ : SCongruence S L} {x y : L}
    (h : delta (S := S) (x ⊓ y) ⊓ nabla (x ⊔ y) ⊓ θ ≤ φ) {s t : L} (hst : s ≤ t)
    (hsθ : (s, t) ∈ θ) (hi : t ⊓ (x ⊓ y) ≤ s) (hs : t ≤ s ⊔ (x ⊔ y)) : (s, t) ∈ φ :=
  h ⟨(delta_inf_nabla_mem_iff (S := S) hst).mpr ⟨hi, hs⟩, hsθ⟩

private lemma himpCon_trans {θ φ : SCongruence S L} {x y z : L}
    (hxy : delta (S := S) (x ⊓ y) ⊓ nabla (x ⊔ y) ⊓ θ ≤ φ)
    (hyz : delta (S := S) (y ⊓ z) ⊓ nabla (y ⊔ z) ⊓ θ ≤ φ) :
    delta (S := S) (x ⊓ z) ⊓ nabla (x ⊔ z) ⊓ θ ≤ φ := by
  refine le_of_mem_himp_cond x z fun s t hst hsθ hi hs ↦ ?_
  let a₁ := s ⊔ (t ⊓ x ⊓ y); let a₂ := s ⊔ (t ⊓ y); let a₃ := s ⊔ (t ⊓ y) ⊔ (t ⊓ x)
  have h01 : s ≤ a₁ := le_sup_left
  have h12 : a₁ ≤ a₂ := sup_le_sup_left (inf_le_inf_right y inf_le_left) s
  have h23 : a₂ ≤ a₃ := le_sup_left
  have h34 : a₃ ≤ t := sup_le (sup_le hst inf_le_left) inf_le_left
  have hi₀ : a₁ ⊓ (y ⊓ z) ≤ s := by
    rw [inf_sup_right]; exact sup_le inf_le_left (by
      calc (t ⊓ x ⊓ y) ⊓ (y ⊓ z) = (t ⊓ (x ⊓ z)) ⊓ y := by ac_rfl
        _ ≤ t ⊓ (x ⊓ z) := inf_le_left
        _ ≤ s := hi)
  have hp₀ : (s, a₁) ∈ φ := himpCon_mem_of_le hyz h01
    (θ.mem_of_le_of_mem hsθ le_rfl hst h01 (h12.trans (h23.trans h34))) hi₀
    (sup_le_sup_left (inf_le_right.trans le_sup_left) s)
  have hi₁ : a₂ ⊓ (x ⊓ y) ≤ a₁ := by
    change (s ⊔ (t ⊓ y)) ⊓ (x ⊓ y) ≤ s ⊔ (t ⊓ x ⊓ y); rw [inf_sup_right]
    exact sup_le (inf_le_left.trans le_sup_left) (by
      calc (t ⊓ y) ⊓ (x ⊓ y) = t ⊓ x ⊓ y := by ac_rfl
        _ ≤ s ⊔ (t ⊓ x ⊓ y) := le_sup_right)
  have hp₁ : (a₁, a₂) ∈ φ := himpCon_mem_of_le hxy h12
    (θ.mem_of_le_of_mem hsθ h01 (h12.trans (h23.trans h34)) (h01.trans h12) (h23.trans h34))
    hi₁ (sup_le (le_sup_left.trans' le_sup_left) (inf_le_right.trans (le_trans le_sup_right
      le_sup_right)))
  have hi₂ : a₃ ⊓ (x ⊓ y) ≤ a₂ := by
    change (s ⊔ (t ⊓ y) ⊔ (t ⊓ x)) ⊓ (x ⊓ y) ≤ s ⊔ (t ⊓ y); rw [inf_sup_right, inf_sup_right]
    refine sup_le (sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)) ?_
    calc (t ⊓ x) ⊓ (x ⊓ y) = t ⊓ (x ⊓ y) := by ac_rfl
      _ ≤ t ⊓ y := inf_le_inf_left t inf_le_right
      _ ≤ s ⊔ (t ⊓ y) := le_sup_right
  have hp₂ : (a₂, a₃) ∈ φ := himpCon_mem_of_le hxy h23
    (θ.mem_of_le_of_mem hsθ (h01.trans h12) (h23.trans h34) ((h01.trans h12).trans h23) h34)
    hi₂ (sup_le_sup_left (inf_le_right.trans le_sup_left) a₂)
  have hi₃ : t ⊓ (y ⊓ z) ≤ a₃ :=
    calc t ⊓ (y ⊓ z) ≤ t ⊓ y := inf_le_inf_left t inf_le_left
      _ ≤ s ⊔ (t ⊓ y) := le_sup_right
      _ ≤ a₃ := le_sup_left
  have hs₃ : t ≤ a₃ ⊔ (y ⊔ z) :=
    calc t = t ⊓ (s ⊔ (x ⊔ z)) := (inf_eq_left.mpr hs).symm
      _ = (t ⊓ s) ⊔ (t ⊓ x) ⊔ (t ⊓ z) := by rw [inf_sup_left, inf_sup_left, sup_assoc]
      _ ≤ (s ⊔ (t ⊓ y) ⊔ (t ⊓ x)) ⊔ (y ⊔ z) := sup_le (sup_le (inf_le_right.trans
        (le_sup_left.trans (le_sup_left.trans le_sup_left))) (le_sup_right.trans le_sup_left))
        (inf_le_right.trans (le_sup_right.trans le_sup_right))
  exact φ.trans hp₀ (φ.trans hp₁ (φ.trans hp₂ (himpCon_mem_of_le hyz h34
    (θ.mem_of_le_of_mem hsθ ((h01.trans h12).trans h23) h34 hst le_rfl) hi₃ hs₃)))

private lemma himpCon_inf_right {θ φ : SCongruence S L} {x y : L} (w : L)
    (hxy : delta (S := S) (x ⊓ y) ⊓ nabla (x ⊔ y) ⊓ θ ≤ φ) :
    delta (S := S) ((x ⊓ w) ⊓ (y ⊓ w)) ⊓ nabla ((x ⊓ w) ⊔ (y ⊓ w)) ⊓ θ ≤ φ := by
  refine le_of_mem_himp_cond (x ⊓ w) (y ⊓ w) fun s t hst hsθ hi hs ↦ ?_
  have hsw : t ≤ s ⊔ ((x ⊔ y) ⊓ w) := by rwa [← inf_sup_right] at hs
  rw [sup_inf_left] at hsw
  have hi' : t ⊓ (x ⊓ y) ≤ s := by
    calc t ⊓ (x ⊓ y) = (t ⊓ (x ⊓ y)) ⊓ (s ⊔ w) :=
          (inf_eq_left.mpr (inf_le_left.trans (hsw.trans inf_le_right))).symm
      _ = (t ⊓ (x ⊓ y) ⊓ s) ⊔ (t ⊓ ((x ⊓ w) ⊓ (y ⊓ w))) := by rw [inf_sup_left]; ac_rfl
      _ ≤ s := sup_le inf_le_right hi
  exact himpCon_mem_of_le hxy hst hsθ hi' (hsw.trans inf_le_left)

private lemma himpCon_sJoin {θ φ : SCongruence S L} {A : Set (L × L)}
    (hA : ∀ p ∈ A, delta (S := S) (p.1 ⊓ p.2) ⊓ nabla (p.1 ⊔ p.2) ⊓ θ ≤ φ)
    (hfst : Prod.fst '' A ∈ S.selected L) (hsnd : Prod.snd '' A ∈ S.selected L) :
    delta (S := S) (PartialFrame.sJoin (Prod.fst '' A) ⊓ PartialFrame.sJoin (Prod.snd '' A)) ⊓
      nabla (PartialFrame.sJoin (Prod.fst '' A) ⊔ PartialFrame.sJoin (Prod.snd '' A)) ⊓ θ ≤ φ := by
  let a := PartialFrame.sJoin (Prod.fst '' A); let b := PartialFrame.sJoin (Prod.snd '' A)
  rcases A.eq_empty_or_nonempty with rfl | hne
  · intro ⟨s, t⟩ ⟨⟨_, hsn⟩, _⟩
    have hs_eq : s = t := by simpa only [Set.image_empty, PartialFrame.sJoin_empty, sup_idem,
      nabla_bot, SetLike.mem_coe, mem_bot] using hsn
    rw [hs_eq]; exact φ.refl t
  · refine le_of_mem_himp_cond a b fun s t hst hsθ hi hs ↦ ?_
    let W : Set L := {w : L | ∃ p ∈ A, w = p.1 ⊔ p.2}
    have hW_sel : W ∈ S.selected L := PartialFrame.subset_mem_selected
      (by rintro w ⟨p, hp, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, p.2, ⟨p, hp, rfl⟩, rfl⟩)
      (S.sup_mem_image2 hfst hsnd)
    have hsJoinW : PartialFrame.sJoin W = a ⊔ b := by
      refine le_antisymm (PartialFrame.sJoin_le hW_sel ?_) (sup_le (PartialFrame.sJoin_le hfst ?_)
        (PartialFrame.sJoin_le hsnd ?_))
      · rintro _ ⟨p, hp, rfl⟩; exact sup_le (le_sup_of_le_left (PartialFrame.le_sJoin hfst
          ⟨p, hp, rfl⟩)) (le_sup_of_le_right (PartialFrame.le_sJoin hsnd ⟨p, hp, rfl⟩))
      · rintro _ ⟨p, hp, rfl⟩
        exact le_trans le_sup_left (PartialFrame.le_sJoin hW_sel ⟨p, hp, rfl⟩)
      · rintro _ ⟨p, hp, rfl⟩
        exact le_trans le_sup_right (PartialFrame.le_sJoin hW_sel ⟨p, hp, rfl⟩)
    let Tset : Set L := (fun w ↦ s ⊔ (t ⊓ w)) '' W
    have hT_sel : Tset ∈ S.selected L := by
      have h2 := S.sup_mem_image2 (S.singleton_mem s) (S.inf_image_mem t hW_sel)
      have heq : Set.image2 (· ⊔ ·) {s} ((fun w ↦ t ⊓ w) '' W) = Tset := by ext z; simp [Tset]
      rwa [heq] at h2
    have hW_ne : W.Nonempty := let ⟨p, hp⟩ := hne; ⟨p.1 ⊔ p.2, p, hp, rfl⟩
    have hsJoinT : PartialFrame.sJoin Tset = t := by
      have h_inf_lub : IsLUB ((fun w ↦ t ⊓ w) '' W) (t ⊓ (a ⊔ b)) := by
        rw [← hsJoinW, PartialFrame.inf_sJoin t hW_sel]
        exact PartialFrame.isLUB_sJoin (S.inf_image_mem t hW_sel)
      have h_sup_lub := isLUB_sup_image_of_nonempty s (hW_ne.image _) h_inf_lub
      have himg : (fun x ↦ x ⊔ s) '' ((fun w ↦ t ⊓ w) '' W) = Tset := by
        ext z; simp [Tset, sup_comm]
      have hteq : t ⊓ (a ⊔ b) ⊔ s = t := by
        rw [sup_comm, sup_inf_left, sup_eq_right.mpr hst, inf_eq_left.mpr hs]
      rw [himg, hteq] at h_sup_lub; exact PartialFrame.sJoin_eq_of_isLUB h_sup_lub
    let P : Set (L × L) := (fun y ↦ (s, y)) '' Tset
    have hP_sub : P ⊆ φ := by
      rintro _ ⟨_, ⟨w, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      have hle_y : s ≤ s ⊔ (t ⊓ (p.1 ⊔ p.2)) := le_sup_left
      refine himpCon_mem_of_le (hA p hp) hle_y
        (θ.mem_of_le_of_mem hsθ le_rfl hst hle_y (sup_le hst inf_le_left)) ?_
        (sup_le_sup_left inf_le_right s)
      rw [inf_sup_right]; refine sup_le inf_le_left ?_
      have hle_p : p.1 ⊓ p.2 ≤ p.1 ⊔ p.2 := inf_le_left.trans le_sup_left
      calc (t ⊓ (p.1 ⊔ p.2)) ⊓ (p.1 ⊓ p.2) = t ⊓ (p.1 ⊓ p.2) := by
            rw [inf_assoc, inf_eq_right.mpr hle_p]
        _ ≤ t ⊓ (a ⊓ b) := inf_le_inf_left t (inf_le_inf
            (PartialFrame.le_sJoin hfst ⟨p, hp, rfl⟩) (PartialFrame.le_sJoin hsnd ⟨p, hp, rfl⟩))
        _ ≤ s := hi
    have hres := φ.sJoin_mem hP_sub (fst_image_mk_left s (hW_ne.image _) ▸ S.singleton_mem s)
      ((snd_image_mk_left s Tset).symm ▸ hT_sel)
    rwa [fst_image_mk_left s (hW_ne.image _), snd_image_mk_left s Tset,
      PartialFrame.sJoin_singleton, hsJoinT] at hres

private def himpCon (θ φ : SCongruence S L) : SCongruence S L where
  carrier := {p : L × L | delta (S := S) (p.1 ⊓ p.2) ⊓ nabla (p.1 ⊔ p.2) ⊓ θ ≤ φ}
  refl' x := by
    change delta (S := S) (x ⊓ x) ⊓ nabla (x ⊔ x) ⊓ θ ≤ φ
    rw [inf_idem, sup_idem, delta_inf_nabla_eq_closure le_rfl]
    rintro ⟨a, b⟩ ⟨hp, _⟩
    rw [mem_bot.mp (closure_min (Set.singleton_subset_iff.mpr rfl) hp)]; exact φ.refl b
  symm' {x y} h := by
    change delta (S := S) (y ⊓ x) ⊓ nabla (y ⊔ x) ⊓ θ ≤ φ; rwa [inf_comm y x, sup_comm y x]
  trans' := himpCon_trans
  inf' {w x y z} h₁ h₂ := himpCon_trans (himpCon_inf_right y h₁)
    (by simpa [inf_comm x y, inf_comm x z] using himpCon_inf_right x h₂)
  sJoin' := himpCon_sJoin

private lemma le_himpCon_iff (κ θ φ : SCongruence S L) :
    κ ≤ himpCon θ φ ↔ κ ⊓ θ ≤ φ := by
  refine ⟨fun h p ⟨hpκ, hpθ⟩ ↦ h hpκ ⟨?_, hpθ⟩, fun h p hpκ ↦ ?_⟩
  · rw [← closure_pair_eq]; exact subset_closure _ (Set.mem_singleton p)
  · have hcl : delta (S := S) (p.1 ⊓ p.2) ⊓ nabla (p.1 ⊔ p.2) ≤ κ := by
      rw [← closure_pair_eq]; exact closure_le_iff.mpr (Set.singleton_subset_iff.mpr hpκ)
    exact (inf_le_inf_right θ hcl).trans h

/-- Frame structure on `PaperLib.Order.SCongruence S L` (`\mathcal{C}_{\mathcal{S}} L`). -/
noncomputable instance instFrame : _root_.Order.Frame (SCongruence S L) :=
  _root_.Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun θ T ↦ by
        let φ := ⨆ τ ∈ T, θ ⊓ τ
        have hsup : sSup T ≤ himpCon θ φ := sSup_le fun τ hτ ↦
          (le_himpCon_iff τ θ φ).mpr (by rw [inf_comm]; exact le_biSup (fun t ↦ θ ⊓ t) hτ)
        rw [inf_comm]; exact (le_himpCon_iff (sSup T) θ φ).mp hsup }

/-- Characterization of the Heyting implication `θ ⇨ φ` in `PaperLib.Order.SCongruence S L`. -/
theorem mem_himp_iff {θ φ : SCongruence S L} {x y : L} :
    (x, y) ∈ θ ⇨ φ ↔ delta (S := S) (x ⊓ y) ⊓ nabla (x ⊔ y) ⊓ θ ≤ φ := by
  rw [← closure_singleton_le_iff (S := S), le_himp_iff, closure_pair_eq]

/-- Explicit description of `\nabla_a ⊔ θ` in `PaperLib.Order.SCongruence S L`. -/
theorem mem_nabla_sup (a : L) (θ : SCongruence S L) {x y : L} :
    (x, y) ∈ nabla (S := S) a ⊔ θ ↔ (x ⊔ a, y ⊔ a) ∈ θ := by
  let ρ : SCongruence S L :=
    { carrier := {p : L × L | (p.1 ⊔ a, p.2 ⊔ a) ∈ θ}
      refl' := fun x ↦ θ.refl (x ⊔ a), symm' := θ.symm, trans' := θ.trans
      inf' := fun {w x y z} h₁ h₂ ↦ by
        change ((w ⊓ y) ⊔ a, (x ⊓ z) ⊔ a) ∈ θ
        rw [sup_inf_right, sup_inf_right]; exact θ.inf_mem h₁ h₂
      sJoin' := fun {A} hA hfst hsnd ↦ by
        change (PartialFrame.sJoin (Prod.fst '' A) ⊔ a,
          PartialFrame.sJoin (Prod.snd '' A) ⊔ a) ∈ θ
        rcases A.eq_empty_or_nonempty with rfl | hne
        · simp [θ.refl]
        · have h1 := isLUB_sup_image_of_nonempty a (hne.image Prod.fst)
            (PartialFrame.isLUB_sJoin hfst)
          have h2 := isLUB_sup_image_of_nonempty a (hne.image Prod.snd)
            (PartialFrame.isLUB_sJoin hsnd)
          have hsel : ∀ {B : Set L}, B ∈ S.selected L → (fun x ↦ x ⊔ a) '' B ∈ S.selected L := by
            intro B hB; have heq : (fun x ↦ x ⊔ a) '' B = Set.image2 (· ⊔ ·) B {a} := by ext z; simp
            rw [heq]; exact S.sup_mem_image2 hB (S.singleton_mem a)
          rw [← PartialFrame.sJoin_eq_of_isLUB h1, ← PartialFrame.sJoin_eq_of_isLUB h2]
          let B : Set (L × L) := Prod.map (· ⊔ a) (· ⊔ a) '' A
          have hB : B ⊆ θ := by rintro _ ⟨p, hp, rfl⟩; exact hA hp
          have h1' : Prod.fst '' B ∈ S.selected L := by rw [fst_image_prodMap]; exact hsel hfst
          have h2' : Prod.snd '' B ∈ S.selected L := by rw [snd_image_prodMap]; exact hsel hsnd
          have hmem := θ.sJoin_mem hB h1' h2'; rwa [fst_image_prodMap, snd_image_prodMap] at hmem }
  have hρ_eq : nabla (S := S) a ⊔ θ = ρ := by
    refine le_antisymm (sup_le (nabla_eq_closure (S := S) a ▸ closure_min
      (Set.singleton_subset_iff.mpr ?_)) fun p hp ↦ θ.sup_mem hp (θ.refl a)) ?_
    · change (⊥ ⊔ a, a ⊔ a) ∈ θ; rw [bot_sup_eq, sup_idem]; exact θ.refl a
    · rintro ⟨x, y⟩ (hxy : (x ⊔ a, y ⊔ a) ∈ θ)
      exact (nabla a ⊔ θ).trans ((le_sup_left : nabla a ≤ nabla a ⊔ θ)
        (by simp : (x, x ⊔ a) ∈ nabla a)) ((nabla a ⊔ θ).trans
        ((le_sup_right : θ ≤ nabla a ⊔ θ) hxy) ((nabla a ⊔ θ).symm
        ((le_sup_left : nabla a ≤ nabla a ⊔ θ) (by simp : (y, y ⊔ a) ∈ nabla a))))
  rw [hρ_eq]; rfl

/-- Explicit description of `\Delta_a ⊔ θ` in `PaperLib.Order.SCongruence S L`. -/
theorem mem_delta_sup (a : L) (θ : SCongruence S L) {x y : L} :
    (x, y) ∈ delta (S := S) a ⊔ θ ↔ (x ⊓ a, y ⊓ a) ∈ θ := by
  let ρ : SCongruence S L :=
    { carrier := {p : L × L | (p.1 ⊓ a, p.2 ⊓ a) ∈ θ}
      refl' := fun x ↦ θ.refl (x ⊓ a), symm' := θ.symm, trans' := θ.trans
      inf' := fun {w x y z} h₁ h₂ ↦ by
        change ((w ⊓ y) ⊓ a, (x ⊓ z) ⊓ a) ∈ θ
        rw [show (w ⊓ y) ⊓ a = (w ⊓ a) ⊓ (y ⊓ a) by ac_rfl,
          show (x ⊓ z) ⊓ a = (x ⊓ a) ⊓ (z ⊓ a) by ac_rfl]
        exact θ.inf_mem h₁ h₂
      sJoin' := fun {A} hA hfst hsnd ↦ by
        change (PartialFrame.sJoin (Prod.fst '' A) ⊓ a,
          PartialFrame.sJoin (Prod.snd '' A) ⊓ a) ∈ θ
        rw [PartialFrame.sJoin_inf hfst, PartialFrame.sJoin_inf hsnd]
        let B : Set (L × L) := Prod.map (· ⊓ a) (· ⊓ a) '' A
        have hB : B ⊆ θ := by rintro _ ⟨p, hp, rfl⟩; exact hA hp
        have h1 : (fun x ↦ x ⊓ a) '' (Prod.fst '' A) ∈ S.selected L := by
          simpa [inf_comm] using S.inf_image_mem a hfst
        have h2 : (fun x ↦ x ⊓ a) '' (Prod.snd '' A) ∈ S.selected L := by
          simpa [inf_comm] using S.inf_image_mem a hsnd
        have h1' : Prod.fst '' B ∈ S.selected L := by rw [fst_image_prodMap]; exact h1
        have h2' : Prod.snd '' B ∈ S.selected L := by rw [snd_image_prodMap]; exact h2
        have hmem := θ.sJoin_mem hB h1' h2'; rwa [fst_image_prodMap, snd_image_prodMap] at hmem }
  have hρ_eq : delta (S := S) a ⊔ θ = ρ := by
    refine le_antisymm (sup_le (delta_eq_closure (S := S) a ▸ closure_min
      (Set.singleton_subset_iff.mpr ?_)) fun p hp ↦ θ.inf_mem hp (θ.refl a)) ?_
    · change (a ⊓ a, ⊤ ⊓ a) ∈ θ; rw [inf_idem, top_inf_eq]; exact θ.refl a
    · rintro ⟨x, y⟩ (hxy : (x ⊓ a, y ⊓ a) ∈ θ)
      exact (delta a ⊔ θ).trans ((le_sup_left : delta a ≤ delta a ⊔ θ)
        (by simp : (x, x ⊓ a) ∈ delta a)) ((delta a ⊔ θ).trans
        ((le_sup_right : θ ≤ delta a ⊔ θ) hxy) ((delta a ⊔ θ).symm
        ((le_sup_left : delta a ≤ delta a ⊔ θ) (by simp : (y, y ⊓ a) ∈ delta a))))
  rw [hρ_eq]; rfl

/-- Closed and open congruences `\nabla_a` and `\Delta_a` are Boolean complements in
`PaperLib.Order.SCongruence S L`. -/
theorem isCompl_nabla_delta (a : L) : IsCompl (nabla (S := S) a) (delta (S := S) a) := by
  refine IsCompl.of_eq ?_ (by ext x y; simp [mem_nabla_sup])
  rw [inf_comm, delta_inf_nabla_eq_closure le_rfl]
  ext x y; exact ⟨fun h ↦ closure_min (Set.singleton_subset_iff.mpr rfl) h,
    fun h ↦ by rw [mem_bot] at h; rw [h]; exact (closure _).refl y⟩

/-- Meet of `\nabla_a` and `\Delta_a` is `⊥`. -/
theorem nabla_inf_delta (a : L) : nabla (S := S) a ⊓ delta (S := S) a = ⊥ :=
  (isCompl_nabla_delta a).inf_eq_bot

/-- Join of `\nabla_a` and `\Delta_a` is `⊤`. -/
theorem nabla_sup_delta (a : L) : nabla (S := S) a ⊔ delta (S := S) a = ⊤ :=
  (isCompl_nabla_delta a).sup_eq_top

/-- `\Delta_a` equals the pseudocomplement `(\nabla_a)ᶜ` in `PaperLib.Order.SCongruence S L`. -/
theorem delta_eq_compl_nabla (a : L) : delta (S := S) a = (nabla (S := S) a)ᶜ :=
  (isCompl_nabla_delta a).symm.eq_compl

/-- `PaperLib.Order.SCongruence.delta` maps binary joins to binary meets. -/
theorem delta_sup (a b : L) : delta (S := S) (a ⊔ b) = delta a ⊓ delta b := by
  have h := (isCompl_nabla_delta (S := S) a).sup_inf (isCompl_nabla_delta (S := S) b)
  rw [← nabla_sup] at h; exact (isCompl_nabla_delta (S := S) (a ⊔ b)).right_unique h

/-- `PaperLib.Order.SCongruence.delta` maps binary meets to binary joins. -/
theorem delta_inf (a b : L) : delta (S := S) (a ⊓ b) = delta a ⊔ delta b := by
  have h := (isCompl_nabla_delta (S := S) a).inf_sup (isCompl_nabla_delta (S := S) b)
  rw [← nabla_inf] at h; exact (isCompl_nabla_delta (S := S) (a ⊓ b)).right_unique h

/-- Every `PaperLib.Order.SCongruence` decomposes as a join of meets `\nabla_b ⊓ \Delta_a` over
pairs `(a, b) ∈ θ` with `a ≤ b`. -/
theorem eq_iSup_nabla_inf_delta (θ : SCongruence S L) :
    θ = ⨆ p ∈ {p : L × L | p ∈ θ ∧ p.1 ≤ p.2}, nabla p.2 ⊓ delta p.1 := by
  refine le_antisymm (le_iff.mpr fun x y hxy ↦ ?_) (iSup₂_le fun p hp ↦ ?_)
  · have hmem : (x ⊓ y, x ⊔ y) ∈ {p : L × L | p ∈ θ ∧ p.1 ≤ p.2} :=
      ⟨θ.mem_inf_sup_iff.mp hxy, inf_le_sup⟩
    refine (le_biSup (fun p : L × L ↦ nabla (S := S) p.2 ⊓ delta p.1) hmem) ?_
    rw [inf_comm, delta_inf_nabla_eq_closure inf_le_sup, ← closure_pair_eq_inf_sup]
    exact subset_closure _ (Set.mem_singleton _)
  · rw [inf_comm, delta_inf_nabla_eq_closure hp.2, closure_singleton_le_iff]; exact hp.1

end Frame

section Quotient
variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- The quotient `L / \theta` of a partial frame `L` by an `PaperLib.Order.SCongruence S L`. -/
@[expose] def Quotient (θ : SCongruence S L) : Type u := _root_.Quotient θ.toSetoid

lemma quotient_def (θ : SCongruence S L) : θ.Quotient = _root_.Quotient θ.toSetoid := rfl

/-- Canonical quotient map `L → L / \theta`. -/
@[expose] def mkQuotient (θ : SCongruence S L) (x : L) : θ.Quotient :=
  _root_.Quotient.mk θ.toSetoid x

lemma mkQuotient_def (θ : SCongruence S L) (x : L) :
    θ.mkQuotient x = _root_.Quotient.mk θ.toSetoid x := rfl

/-- `PaperLib.Order.SCongruence.mkQuotient` is surjective. -/
theorem mkQuotient_surjective (θ : SCongruence S L) : Function.Surjective θ.mkQuotient :=
  fun q ↦ let ⟨x, hx⟩ := _root_.Quotient.mk_surjective (quotient_def θ ▸ q)
    ⟨x, (mkQuotient_def θ x).trans hx⟩

@[elab_as_elim]
lemma Quotient.ind {θ : SCongruence S L} {motive : θ.Quotient → Prop}
    (h : ∀ a : L, motive (θ.mkQuotient a)) (q : θ.Quotient) : motive q := _root_.Quotient.ind h q

@[simp, grind =] lemma mkQuotient_eq_iff {θ : SCongruence S L} {x y : L} :
    θ.mkQuotient x = θ.mkQuotient y ↔ (x, y) ∈ θ := _root_.Quotient.eq

/-- Quotient lattice structure on `PaperLib.Order.SCongruence.Quotient`. -/
instance instLatticeQuotient (θ : SCongruence S L) : Lattice θ.Quotient where
  sup := _root_.Quotient.map₂ (· ⊔ ·) fun _ _ h₁ _ _ h₂ ↦ θ.sup_mem h₁ h₂
  inf := _root_.Quotient.map₂ (· ⊓ ·) fun _ _ h₁ _ _ h₂ ↦ θ.inf_mem h₁ h₂
  le := _root_.Quotient.lift₂ (fun a b ↦ (a ⊔ b, b) ∈ θ) fun _ _ _ _ ha hb ↦
    propext ⟨fun h ↦ θ.trans (θ.symm (θ.sup_mem ha hb)) (θ.trans h hb),
      fun h ↦ θ.trans (θ.sup_mem ha hb) (θ.trans h (θ.symm hb))⟩
  le_refl := Quotient.ind fun a ↦ by change (a ⊔ a, a) ∈ θ; rw [sup_idem]; exact θ.refl a
  le_trans := Quotient.ind fun a ↦ Quotient.ind fun b ↦ Quotient.ind fun d hab hbd ↦ by
    change (a ⊔ d, d) ∈ θ
    exact θ.trans (θ.symm (θ.sup_mem (θ.refl a) hbd))
      (θ.trans (sup_assoc a b d ▸ θ.sup_mem hab (θ.refl d)) hbd)
  le_antisymm := Quotient.ind fun a ↦ Quotient.ind fun b hab hba ↦
    mkQuotient_eq_iff.mpr (θ.trans (θ.symm hba) (sup_comm a b ▸ hab))
  le_sup_left := Quotient.ind fun a ↦ Quotient.ind fun b ↦ by
    change (a ⊔ (a ⊔ b), a ⊔ b) ∈ θ; rw [← sup_assoc, sup_idem]; exact θ.refl _
  le_sup_right := Quotient.ind fun a ↦ Quotient.ind fun b ↦ by
    change (b ⊔ (a ⊔ b), a ⊔ b) ∈ θ; rw [sup_comm b, sup_assoc, sup_idem]; exact θ.refl _
  sup_le := Quotient.ind fun a ↦ Quotient.ind fun b ↦ Quotient.ind fun d had hbd ↦ by
    change ((a ⊔ b) ⊔ d, d) ∈ θ; rw [sup_assoc]
    exact θ.trans (θ.sup_mem (θ.refl a) hbd) had
  inf_le_left := Quotient.ind fun a ↦ Quotient.ind fun b ↦ by
    change (a ⊓ b ⊔ a, a) ∈ θ; rw [sup_comm, sup_inf_self]; exact θ.refl a
  inf_le_right := Quotient.ind fun a ↦ Quotient.ind fun b ↦ by
    change (a ⊓ b ⊔ b, b) ∈ θ; rw [inf_comm, sup_comm, sup_inf_self]; exact θ.refl b
  le_inf := Quotient.ind fun a ↦ Quotient.ind fun b ↦ Quotient.ind fun d hab had ↦ by
    change (a ⊔ b ⊓ d, b ⊓ d) ∈ θ
    have h1 : ((a ⊔ b) ⊓ (a ⊔ d), b ⊓ d) ∈ θ := θ.inf_mem hab had
    have hle : a ⊔ b ⊓ d ≤ (a ⊔ b) ⊓ (a ⊔ d) :=
      sup_le (le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
    have h2 : ((a ⊔ b ⊓ d) ⊓ (b ⊓ d), (a ⊔ b ⊓ d) ⊓ ((a ⊔ b) ⊓ (a ⊔ d))) ∈ θ :=
      θ.inf_mem (θ.refl (a ⊔ b ⊓ d)) (θ.symm h1)
    rw [inf_eq_right.mpr le_sup_right, inf_eq_left.mpr hle] at h2; exact θ.symm h2

@[simp, grind =] lemma mkQuotient_sup (θ : SCongruence S L) (x y : L) :
    θ.mkQuotient (x ⊔ y) = θ.mkQuotient x ⊔ θ.mkQuotient y := rfl

@[simp, grind =] lemma mkQuotient_inf (θ : SCongruence S L) (x y : L) :
    θ.mkQuotient (x ⊓ y) = θ.mkQuotient x ⊓ θ.mkQuotient y := rfl

@[simp, grind =] lemma mkQuotient_le_iff {θ : SCongruence S L} {x y : L} :
    θ.mkQuotient x ≤ θ.mkQuotient y ↔ (x ⊔ y, y) ∈ θ := Iff.rfl

lemma mkQuotient_le_iff_inf {θ : SCongruence S L} {x y : L} :
    θ.mkQuotient x ≤ θ.mkQuotient y ↔ (x ⊓ y, x) ∈ θ := by
  rw [mkQuotient_le_iff]
  exact ⟨fun h ↦ by have h1 := θ.inf_mem (θ.refl x) (θ.symm h); rwa [inf_sup_self] at h1,
    fun h ↦ by have h1 := θ.sup_mem (θ.symm h) (θ.refl y)
               rwa [sup_comm (x ⊓ y) y, inf_comm, sup_inf_self] at h1⟩

/-- Bounded order structure on `PaperLib.Order.SCongruence.Quotient`. -/
instance instBoundedOrderQuotient (θ : SCongruence S L) : BoundedOrder θ.Quotient where
  bot := θ.mkQuotient ⊥
  bot_le := Quotient.ind fun a ↦ by change (⊥ ⊔ a, a) ∈ θ; rw [bot_sup_eq]; exact θ.refl a
  top := θ.mkQuotient ⊤
  le_top := Quotient.ind fun a ↦ by change (a ⊔ ⊤, ⊤) ∈ θ; rw [sup_top_eq]; exact θ.refl ⊤

@[simp, grind =] lemma mkQuotient_bot (θ : SCongruence S L) :
    θ.mkQuotient ⊥ = (⊥ : θ.Quotient) := rfl

@[simp, grind =] lemma mkQuotient_top (θ : SCongruence S L) :
    θ.mkQuotient ⊤ = (⊤ : θ.Quotient) := rfl

/-- Distributive lattice structure on `PaperLib.Order.SCongruence.Quotient`. -/
instance instDistribLatticeQuotient (θ : SCongruence S L) : DistribLattice θ.Quotient where
  le_sup_inf := Quotient.ind fun a ↦ Quotient.ind fun b ↦ Quotient.ind fun d ↦ by
    rw [← mkQuotient_sup, ← mkQuotient_sup, ← mkQuotient_inf, ← mkQuotient_inf, ← mkQuotient_sup,
      sup_inf_left]

private def mkInfTop (θ : SCongruence S L) : InfTopHom L θ.Quotient where
  toFun := θ.mkQuotient; map_inf' := θ.mkQuotient_inf; map_top' := rfl

private lemma isLUB_mkQuotient_image {θ : SCongruence S L} {B : Set L}
    (hB : B ∈ S.selected L) : IsLUB (θ.mkQuotient '' B) (θ.mkQuotient (PartialFrame.sJoin B)) := by
  refine ⟨by rintro _ ⟨b, hb, rfl⟩; rw [mkQuotient_le_iff, sup_eq_right.mpr
    (PartialFrame.le_sJoin hB hb)]; exact θ.refl _, fun q hq ↦ ?_⟩
  rcases θ.mkQuotient_surjective q with ⟨c, rfl⟩
  let A : Set (L × L) := (fun b ↦ (b ⊓ c, b)) '' B
  have hA : A ⊆ θ := by rintro _ ⟨b, hb, rfl⟩; exact mkQuotient_le_iff_inf.mp (hq ⟨b, hb, rfl⟩)
  have hfst : Prod.fst '' A = (fun b ↦ b ⊓ c) '' B := by ext x; simp [A]
  have hsnd : Prod.snd '' A = B := by ext x; simp [A]
  have hsel : (fun b ↦ b ⊓ c) '' B ∈ S.selected L := by
    simpa [inf_comm] using S.inf_image_mem c hB
  have hmem := θ.sJoin_mem hA (hfst ▸ hsel) (hsnd ▸ hB)
  rw [hfst, hsnd, ← PartialFrame.sJoin_inf hB c] at hmem; exact mkQuotient_le_iff_inf.mpr hmem

/-- Every quotient `PaperLib.Order.SCongruence.Quotient θ` of a partial frame `L` is again a partial
frame for `S`. -/
instance instPartialFrameQuotient (θ : SCongruence S L) : PartialFrame S θ.Quotient where
  exists_isLUB {D} hD := by
    obtain ⟨B, hB, hBD⟩ := S.exists_preimage_mem (mkInfTop θ)
      (fun d _ ↦ θ.mkQuotient_surjective d) hD
    exact ⟨θ.mkQuotient (PartialFrame.sJoin B), hBD ▸ isLUB_mkQuotient_image hB⟩
  inf_isLUB q {D} s hD hs := by
    rcases θ.mkQuotient_surjective q with ⟨a, rfl⟩
    obtain ⟨B, hB, hBD⟩ := S.exists_preimage_mem (mkInfTop θ)
      (fun d _ ↦ θ.mkQuotient_surjective d) hD
    have hs_eq : s = θ.mkQuotient (PartialFrame.sJoin B) :=
      hs.unique (hBD ▸ isLUB_mkQuotient_image hB)
    have himg : (fun d ↦ θ.mkQuotient a ⊓ d) '' D = θ.mkQuotient '' ((fun b ↦ a ⊓ b) '' B) := by
      rw [← hBD, Set.image_image, Set.image_image]; rfl
    rw [hs_eq, ← mkQuotient_inf, PartialFrame.inf_sJoin a hB, himg]
    exact isLUB_mkQuotient_image (S.inf_image_mem a hB)

/-- The congruence kernel of a partial frame homomorphism
`f : PaperLib.Order.PartialFrameHom S L M`. -/
@[expose] def ker {M : Type u} [DistribLattice M] [BoundedOrder M] (f : PartialFrameHom S L M) :
    SCongruence S L where
  carrier := {p : L × L | f p.1 = f p.2}
  refl' _ := rfl; symm' := Eq.symm; trans' := Eq.trans
  inf' h₁ h₂ := by change f (_ ⊓ _) = f (_ ⊓ _); rw [map_inf, map_inf, h₁, h₂]
  sJoin' {A} hA hfst hsnd := by
    have h1 := f.map_isLUB hfst (PartialFrame.isLUB_sJoin hfst)
    have h2 := f.map_isLUB hsnd (PartialFrame.isLUB_sJoin hsnd)
    rw [image_fst_eq_snd_of_rel f hA] at h1; exact h1.unique h2

lemma ker_def {M : Type u} [DistribLattice M] [BoundedOrder M] (f : PartialFrameHom S L M) :
    (ker f : Set (L × L)) = {p : L × L | f p.1 = f p.2} := rfl

@[simp, grind =] lemma mem_ker {M : Type u} [DistribLattice M] [BoundedOrder M]
    {f : PartialFrameHom S L M} {a b : L} : (a, b) ∈ ker f ↔ f a = f b := Iff.rfl

/-- Canonical surjective partial frame homomorphism `L → L / \theta`. -/
@[expose] def mkHom (θ : SCongruence S L) : PartialFrameHom S L θ.Quotient where
  toFun := θ.mkQuotient; map_sup' := θ.mkQuotient_sup; map_inf' := θ.mkQuotient_inf
  map_top' := rfl; map_bot' := rfl
  map_isLUB' := fun {B} _ hB hs ↦ by
    rw [← PartialFrame.sJoin_eq_of_isLUB hs]; exact isLUB_mkQuotient_image hB

lemma mkHom_def (θ : SCongruence S L) : (mkHom θ : L → θ.Quotient) = θ.mkQuotient := rfl

@[simp, grind =] lemma mkHom_apply (θ : SCongruence S L) (x : L) :
    mkHom θ x = θ.mkQuotient x := rfl

/-- The canonical quotient homomorphism `PaperLib.Order.SCongruence.mkHom θ` is surjective. -/
theorem mkHom_surjective (θ : SCongruence S L) : Function.Surjective (mkHom θ) :=
  θ.mkQuotient_surjective

@[simp, grind =] theorem ker_mkHom (θ : SCongruence S L) : ker (mkHom θ) = θ :=
  ext fun _ _ ↦ mkQuotient_eq_iff

/-- Universal property of quotient partial frames: any partial frame homomorphism `f : L → M` with
`θ ≤ ker f` descends to `θ.Quotient → M`. -/
@[expose] def lift (θ : SCongruence S L) {M : Type u} [DistribLattice M] [BoundedOrder M]
    (f : PartialFrameHom S L M) (hθ : θ ≤ ker f) : PartialFrameHom S θ.Quotient M where
  toFun := (_root_.Quotient.lift f fun _ _ h ↦ mem_ker.mp (hθ (mem_toSetoid.mp h)) :
    θ.Quotient → M)
  map_sup' := Quotient.ind fun a ↦ Quotient.ind fun b ↦ map_sup f a b
  map_inf' := Quotient.ind fun a ↦ Quotient.ind fun b ↦ map_inf f a b
  map_top' := map_top f; map_bot' := map_bot f
  map_isLUB' {D} s hD hs := by
    obtain ⟨B, hB, hBD⟩ := S.exists_preimage_mem (mkInfTop θ)
      (fun d _ ↦ θ.mkQuotient_surjective d) hD
    have hs_eq : s = θ.mkQuotient (PartialFrame.sJoin B) :=
      hs.unique (hBD ▸ isLUB_mkQuotient_image hB)
    let g : θ.Quotient → M :=
      _root_.Quotient.lift f fun _ _ h ↦ mem_ker.mp (hθ (mem_toSetoid.mp h))
    have himg : g '' D = f '' B := by
      rw [← hBD]; ext m; exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b, hb, rfl⟩,
        by rintro ⟨b, hb, rfl⟩; exact ⟨θ.mkQuotient b, ⟨b, hb, rfl⟩, rfl⟩⟩
    change IsLUB (g '' D) (g s); rw [hs_eq, himg]
    exact f.map_isLUB hB (PartialFrame.isLUB_sJoin hB)

lemma lift_def (θ : SCongruence S L) {M : Type u} [DistribLattice M] [BoundedOrder M]
    (f : PartialFrameHom S L M) (hθ : θ ≤ ker f) : (lift θ f hθ : θ.Quotient → M) =
      (_root_.Quotient.lift f fun _ _ h ↦ mem_ker.mp (hθ (mem_toSetoid.mp h)) :
        θ.Quotient → M) := rfl

@[simp, grind =] lemma lift_mkQuotient (θ : SCongruence S L) {M : Type u} [DistribLattice M]
    [BoundedOrder M] (f : PartialFrameHom S L M) (hθ : θ ≤ ker f) (x : L) :
    lift θ f hθ (θ.mkQuotient x) = f x := rfl

@[simp] theorem lift_comp_mkHom (θ : SCongruence S L) {M : Type u} [DistribLattice M]
    [BoundedOrder M] (f : PartialFrameHom S L M) (hθ : θ ≤ ker f) :
    (lift θ f hθ).comp (mkHom θ) = f := PartialFrameHom.ext fun _ ↦ rfl

/-- Uniqueness of the factorization through `PaperLib.Order.SCongruence.mkHom θ`. -/
theorem lift_unique (θ : SCongruence S L) {M : Type u} [DistribLattice M] [BoundedOrder M]
    {f : PartialFrameHom S L M} {hθ : θ ≤ ker f} {g : PartialFrameHom S θ.Quotient M}
    (hg : g.comp (mkHom θ) = f) : g = lift θ f hθ := by
  ext q; rcases θ.mkQuotient_surjective q with ⟨a, rfl⟩; exact DFunLike.congr_fun hg a

/-- `PaperLib.Order.SCongruence.lift θ f hθ` is injective if and only if `ker f = θ`. -/
theorem lift_injective_iff (θ : SCongruence S L) {M : Type u} [DistribLattice M] [BoundedOrder M]
    (f : PartialFrameHom S L M) (hθ : θ ≤ ker f) :
    Function.Injective (lift θ f hθ) ↔ ker f = θ := by
  refine ⟨fun hinj ↦ le_antisymm (le_iff.mpr fun a b (hab : f a = f b) ↦
    mkQuotient_eq_iff.mp (hinj hab)) hθ, fun hker q₁ q₂ heq ↦ ?_⟩
  rcases θ.mkQuotient_surjective q₁ with ⟨a, rfl⟩
  rcases θ.mkQuotient_surjective q₂ with ⟨b, rfl⟩; exact mkQuotient_eq_iff.mpr (hker.le heq)

/-- `PaperLib.Order.SCongruence.lift θ f hθ` is surjective if and only if `f` is surjective. -/
theorem lift_surjective_iff (θ : SCongruence S L) {M : Type u} [DistribLattice M] [BoundedOrder M]
    (f : PartialFrameHom S L M) (hθ : θ ≤ ker f) :
    Function.Surjective (lift θ f hθ) ↔ Function.Surjective f := by
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h m; rcases θ.mkQuotient_surjective q with ⟨a, rfl⟩; exact ⟨a, hq⟩
  · obtain ⟨a, rfl⟩ := h m; exact ⟨θ.mkQuotient a, rfl⟩

/-- `PaperLib.Order.SCongruence.lift θ f hθ` is bijective iff `ker f = θ` and `f` is surjective. -/
theorem lift_bijective_iff (θ : SCongruence S L) {M : Type u} [DistribLattice M] [BoundedOrder M]
    (f : PartialFrameHom S L M) (hθ : θ ≤ ker f) :
    Function.Bijective (lift θ f hθ) ↔ ker f = θ ∧ Function.Surjective f :=
  and_congr (lift_injective_iff θ f hθ) (lift_surjective_iff θ f hθ)

end Quotient

section NablaUniversal
variable (S : SelectionFunction.{u}) (L : Type u) [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- The canonical `\mathcal{S}`-frame embedding `a \mapsto \nabla_a` into the congruence frame
`PaperLib.Order.SCongruence S L`. -/
@[expose] def nablaHom : PartialFrameHom S L (SCongruence S L) where
  toFun := nabla; map_sup' := nabla_sup; map_inf' := nabla_inf
  map_top' := nabla_top; map_bot' := nabla_bot
  map_isLUB' {B} _ hB hs := by
    rw [← PartialFrame.sJoin_eq_of_isLUB hs, nabla_sJoin hB, ← sSup_image]
    exact isLUB_sSup (nabla '' B)

lemma nablaHom_def : (nablaHom S L : L → SCongruence S L) = nabla := rfl

@[simp, grind =] lemma nablaHom_apply (a : L) : nablaHom S L a = nabla a := rfl

variable {S L}
/-- `PaperLib.Order.SCongruence.nablaHom` is injective. -/
theorem nablaHom_injective : Function.Injective (nablaHom S L) := fun _ _ h ↦ nabla_injective h

/-- `PaperLib.Order.SCongruence.nablaHom` is dense. -/
theorem nablaHom_isDense : (nablaHom S L).IsDense :=
  PartialFrameHom.IsDense.of_injective nablaHom_injective

/-- `PaperLib.Order.SCongruence.nablaHom` is codense. -/
theorem nablaHom_isCodense : (nablaHom S L).IsCodense :=
  PartialFrameHom.IsCodense.of_injective nablaHom_injective

end NablaUniversal
end SCongruence
end Order

namespace FrameHom

/-- Epimorphic uniqueness for `PaperLib.Order.SCongruence.nabla`: two frame homomorphisms with
domain `PaperLib.Order.SCongruence S L` agreeing on all closed congruences `\nabla_a` are equal. -/
theorem eq_of_comp_nabla {S : Order.SelectionFunction.{u}} {L : Type u} [DistribLattice L]
    [BoundedOrder L] [Order.PartialFrame S L] {M : Type*} [_root_.Order.Frame M]
    (g₁ g₂ : FrameHom (Order.SCongruence S L) M)
    (h : ∀ a : L, g₁ (Order.SCongruence.nabla a) = g₂ (Order.SCongruence.nabla a)) : g₁ = g₂ := by
  have hdelta : ∀ a : L, g₁ (Order.SCongruence.delta a) = g₂ (Order.SCongruence.delta a) := by
    intro a
    have h₁ : IsCompl (g₁ (Order.SCongruence.nabla a)) (g₁ (Order.SCongruence.delta a)) :=
      IsCompl.of_eq (by rw [← map_inf, Order.SCongruence.nabla_inf_delta, map_bot])
        (by rw [← map_sup, Order.SCongruence.nabla_sup_delta, map_top])
    have h₂ : IsCompl (g₂ (Order.SCongruence.nabla a)) (g₂ (Order.SCongruence.delta a)) :=
      IsCompl.of_eq (by rw [← map_inf, Order.SCongruence.nabla_inf_delta, map_bot])
        (by rw [← map_sup, Order.SCongruence.nabla_sup_delta, map_top])
    rw [← h a] at h₂; exact h₁.right_unique h₂
  ext θ
  conv_lhs => rw [Order.SCongruence.eq_iSup_nabla_inf_delta θ]
  conv_rhs => rw [Order.SCongruence.eq_iSup_nabla_inf_delta θ]
  simp only [map_iSup, map_inf, h, hdelta]

end FrameHom

namespace Order
namespace SCongruence

section ComplementedUniversal
variable {S : SelectionFunction.{u}} {L M : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L] [_root_.Order.Frame M]

private def liftPsi (f : PartialFrameHom S L M) (m : M) : SCongruence S L where
  carrier := {p : L × L | f p.1 ⊔ m = f p.2 ⊔ m}
  refl' _ := rfl; symm' := Eq.symm; trans' := Eq.trans
  inf' {w x y z} (h₁ : f w ⊔ m = f x ⊔ m) (h₂ : f y ⊔ m = f z ⊔ m) := by
    change f (w ⊓ y) ⊔ m = f (x ⊓ z) ⊔ m
    rw [map_inf, map_inf, sup_inf_right, h₁, h₂, sup_inf_right]
  sJoin' {A} hA hfst hsnd := by
    change f (PartialFrame.sJoin (Prod.fst '' A)) ⊔ m =
      f (PartialFrame.sJoin (Prod.snd '' A)) ⊔ m
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · have h1 := isLUB_sup_image_of_nonempty m ((hne.image Prod.fst).image f)
        (f.map_isLUB hfst (PartialFrame.isLUB_sJoin hfst))
      have h2 := isLUB_sup_image_of_nonempty m ((hne.image Prod.snd).image f)
        (f.map_isLUB hsnd (PartialFrame.isLUB_sJoin hsnd))
      have heq : (fun x ↦ x ⊔ m) '' (f '' (Prod.fst '' A)) =
          (fun x ↦ x ⊔ m) '' (f '' (Prod.snd '' A)) := by
        ext z; simp only [Set.mem_image]
        exact ⟨by rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
                  exact ⟨f p.2, ⟨p.2, ⟨p, hp, rfl⟩, rfl⟩, (hA hp).symm⟩,
          by rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
             exact ⟨f p.1, ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩, hA hp⟩⟩
      rw [heq] at h1; exact h1.unique h2

private lemma mem_liftPsi {f : PartialFrameHom S L M} {m : M} {x y : L} :
    (x, y) ∈ liftPsi f m ↔ f x ⊔ m = f y ⊔ m := Iff.rfl

omit [PartialFrame S L] in
private lemma isCompl_choose {f : PartialFrameHom S L M}
    (hf : ∀ a : L, IsComplemented (f a)) (a : L) :
    IsCompl (f a) (Classical.choose (hf a)) := Classical.choose_spec (hf a)

private noncomputable def liftFun (f : PartialFrameHom S L M)
    (hf : ∀ a : L, IsComplemented (f a)) (θ : SCongruence S L) : M :=
  ⨆ p ∈ {p : L × L | p ∈ θ ∧ p.1 ≤ p.2}, f p.2 ⊓ Classical.choose (hf p.1)

private lemma gc_liftFun (f : PartialFrameHom S L M) (hf : ∀ a : L, IsComplemented (f a)) :
    GaloisConnection (liftFun f hf) (liftPsi f) := by
  intro θ m; simp only [liftFun, iSup_le_iff, Set.mem_ofPred_eq, and_imp]
  refine ⟨fun h p hp ↦ ?_, fun h p hp _ ↦ ?_⟩
  · rw [(liftPsi f m).mem_inf_sup_iff, mem_liftPsi]
    have hinf : f (p.1 ⊔ p.2) ⊓ Classical.choose (hf (p.1 ⊓ p.2)) ≤ m :=
      h (p.1 ⊓ p.2, p.1 ⊔ p.2) (θ.mem_inf_sup_iff.mp hp) inf_le_sup
    have hle' : f (p.1 ⊔ p.2) ≤ f (p.1 ⊓ p.2) ⊔ m := by
      rw [sup_comm (f (p.1 ⊓ p.2)) m]
      exact (isCompl_choose hf (p.1 ⊓ p.2)).symm.le_sup_right_iff_inf_left_le.mpr hinf
    exact le_antisymm (sup_le ((OrderHomClass.mono f inf_le_sup).trans le_sup_left) le_sup_right)
      (sup_le hle' le_sup_right)
  · have hle' : f p.2 ≤ m ⊔ f p.1 := by
      calc f p.2 ≤ f p.2 ⊔ m := le_sup_left
        _ = f p.1 ⊔ m := (h hp).symm
        _ = m ⊔ f p.1 := sup_comm _ _
    exact (isCompl_choose hf p.1).symm.le_sup_right_iff_inf_left_le.mp hle'

private lemma liftFun_nabla (f : PartialFrameHom S L M) (hf : ∀ a : L, IsComplemented (f a))
    (a : L) : liftFun f hf (nabla a) = f a := by
  refine eq_of_forall_ge_iff fun m ↦ ?_
  rw [gc_liftFun f hf (nabla a) m, nabla_eq_closure, closure_singleton_le_iff, mem_liftPsi,
    map_bot, bot_sup_eq]
  exact ⟨fun h ↦ h ▸ le_sup_left, fun h ↦ (sup_eq_right.mpr h).symm⟩

private lemma liftFun_nabla_inf_delta (f : PartialFrameHom S L M)
    (hf : ∀ a : L, IsComplemented (f a)) (a b : L) :
    liftFun f hf (nabla b ⊓ delta a) = f b ⊓ Classical.choose (hf a) := by
  have hclosure : nabla (S := S) b ⊓ delta a = closure {(a, a ⊔ b)} := by
    refine le_antisymm ?_ (closure_min (Set.singleton_subset_iff.mpr
      ⟨by change a ⊔ b = (a ⊔ b) ⊔ b; rw [sup_assoc, sup_idem],
       by change a ⊓ a = (a ⊔ b) ⊓ a; rw [inf_idem, inf_eq_right.mpr le_sup_left]⟩))
    rw [inf_comm, ← delta_inf_nabla_eq_closure (le_sup_left : a ≤ a ⊔ b)]
    exact inf_le_inf_left (delta a) (nabla_mono le_sup_right)
  refine eq_of_forall_ge_iff fun m ↦ ?_
  rw [gc_liftFun f hf (nabla b ⊓ delta a) m, hclosure, closure_singleton_le_iff, mem_liftPsi]
  have hcb : f (a ⊔ b) ⊓ Classical.choose (hf a) = f b ⊓ Classical.choose (hf a) := by
    rw [map_sup, inf_sup_right, (isCompl_choose hf a).inf_eq_bot, bot_sup_eq]
  have heq : f a ⊔ m = f (a ⊔ b) ⊔ m ↔ f (a ⊔ b) ≤ m ⊔ f a := by
    rw [sup_comm m (f a)]
    exact ⟨fun h ↦ h ▸ le_sup_left, fun h ↦ le_antisymm
      (sup_le (le_sup_of_le_left (OrderHomClass.mono f le_sup_left)) le_sup_right)
      (sup_le h le_sup_right)⟩
  rw [heq, (isCompl_choose hf a).symm.le_sup_right_iff_inf_left_le, hcb]

/-- Universal property of `PaperLib.Order.SCongruence.nablaHom`: any `\mathcal{S}`-frame
homomorphism `f : L → M` into a frame `M` whose image consists of complemented elements extends
uniquely to a frame homomorphism `PaperLib.Order.SCongruence S L → M`. -/
@[expose] noncomputable def liftComplemented (f : PartialFrameHom S L M)
    (hf : ∀ a : L, IsComplemented (f a)) : FrameHom (SCongruence S L) M where
  toFun θ := ⨆ p ∈ {p : L × L | p ∈ θ ∧ p.1 ≤ p.2}, f p.2 ⊓ Classical.choose (hf p.1)
  map_sSup' T := by
    change liftFun f hf (sSup T) = sSup (liftFun f hf '' T)
    rw [(gc_liftFun f hf).l_sSup, sSup_image]
  map_top' := by change liftFun f hf ⊤ = ⊤; rw [← nabla_top, liftFun_nabla, map_top]
  map_inf' θ φ := by
    have hbasic : ∀ a b d e : L,
        liftFun f hf ((nabla b ⊓ delta a) ⊓ (nabla e ⊓ delta d)) =
          liftFun f hf (nabla b ⊓ delta a) ⊓ liftFun f hf (nabla e ⊓ delta d) := by
      intro a b d e
      have hcon : (nabla (S := S) b ⊓ delta a) ⊓ (nabla e ⊓ delta d) =
          nabla (b ⊓ e) ⊓ delta (a ⊔ d) := by rw [nabla_inf, delta_sup]; ac_rfl
      have hcompl : Classical.choose (hf (a ⊔ d)) =
          Classical.choose (hf a) ⊓ Classical.choose (hf d) := by
        have h := (isCompl_choose hf a).sup_inf (isCompl_choose hf d)
        rw [← map_sup] at h; exact (isCompl_choose hf (a ⊔ d)).right_unique h
      rw [hcon, liftFun_nabla_inf_delta, liftFun_nabla_inf_delta, liftFun_nabla_inf_delta,
        map_inf, hcompl]; ac_rfl
    conv_lhs => rw [eq_iSup_nabla_inf_delta θ, eq_iSup_nabla_inf_delta φ, biSup_inf_biSup]
    conv_rhs => rw [eq_iSup_nabla_inf_delta θ, eq_iSup_nabla_inf_delta φ]
    change liftFun f hf _ = (liftFun f hf _) ⊓ (liftFun f hf _)
    simp only [(gc_liftFun f hf).l_iSup₂]; rw [biSup_inf_biSup]
    exact iSup_congr fun p ↦ iSup_congr fun _ ↦ hbasic p.1.1 p.1.2 p.2.1 p.2.2

@[simp, grind =] theorem liftComplemented_nabla (f : PartialFrameHom S L M)
    (hf : ∀ a : L, IsComplemented (f a)) (a : L) :
    liftComplemented f hf (nabla a) = f a := liftFun_nabla f hf a

/-- Evaluation of `PaperLib.Order.SCongruence.liftComplemented` on open congruences `\Delta_a`. -/
theorem liftComplemented_delta (f : PartialFrameHom S L M)
    (hf : ∀ a : L, IsComplemented (f a)) {a : L} {c : M} (hc : IsCompl (f a) c) :
    liftComplemented f hf (delta a) = c := by
  have h : IsCompl (liftComplemented f hf (nabla a)) (liftComplemented f hf (delta a)) :=
    IsCompl.of_eq (by rw [← map_inf, nabla_inf_delta, map_bot])
      (by rw [← map_sup, nabla_sup_delta, map_top])
  rw [liftComplemented_nabla] at h; exact h.right_unique hc

/-- Composition compatibility of `PaperLib.Order.SCongruence.liftComplemented` with
`PaperLib.Order.SCongruence.nablaHom`. -/
theorem liftComplemented_comp_nablaHom (f : PartialFrameHom S L M)
    (hf : ∀ a : L, IsComplemented (f a)) :
    (FrameHom.toPartialFrameHom (liftComplemented f hf) S).comp (nablaHom S L) = f :=
  PartialFrameHom.ext fun a ↦ liftComplemented_nabla f hf a

/-- Uniqueness of the frame extension `PaperLib.Order.SCongruence.liftComplemented`. -/
theorem liftComplemented_unique (f : PartialFrameHom S L M)
    (hf : ∀ a : L, IsComplemented (f a)) (g : FrameHom (SCongruence S L) M)
    (hg : ∀ a : L, g (nabla a) = f a) : g = liftComplemented f hf :=
  FrameHom.eq_of_comp_nabla g (liftComplemented f hf) fun a ↦ by rw [hg, liftComplemented_nabla]

/-- Existence and uniqueness of the frame extension along `PaperLib.Order.SCongruence.nabla` for
`\mathcal{S}`-frame homomorphisms with complemented image. -/
theorem existsUnique_liftComplemented (f : PartialFrameHom S L M)
    (hf : ∀ a : L, IsComplemented (f a)) :
    ∃! fbar : FrameHom (SCongruence S L) M, ∀ a : L, fbar (nabla a) = f a :=
  ⟨liftComplemented f hf, liftComplemented_nabla f hf, fun g hg ↦ liftComplemented_unique f hf g hg⟩

end ComplementedUniversal

section Functoriality
variable {S : SelectionFunction.{u}} {L M N : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L] [DistribLattice M] [BoundedOrder M] [PartialFrame S M]
  [DistribLattice N] [BoundedOrder N] [PartialFrame S N]

/-- Inverse-image map `(h × h)⁻¹ : \mathcal{C}_{\mathcal{S}} M → \mathcal{C}_{\mathcal{S}} L`
as an `sInfHom`, right adjoint to `PaperLib.Order.SCongruence.map h`. -/
@[expose] def comap (h : PartialFrameHom S L M) : sInfHom (SCongruence S M) (SCongruence S L) where
  toFun φ :=
    { carrier := Prod.map h h ⁻¹' φ
      refl' := fun a ↦ φ.refl (h a), symm' := fun hp ↦ φ.symm hp
      trans' := fun hp₁ hp₂ ↦ φ.trans hp₁ hp₂
      inf' := fun hp₁ hp₂ ↦ by
        change (h (_ ⊓ _), h (_ ⊓ _)) ∈ φ; rw [map_inf, map_inf]; exact φ.inf_mem hp₁ hp₂
      sJoin' := fun {A} hA hfst hsnd ↦ by
        change (h (PartialFrame.sJoin (Prod.fst '' A)),
          h (PartialFrame.sJoin (Prod.snd '' A))) ∈ φ
        rw [h.map_sJoin hfst, h.map_sJoin hsnd]
        have h1 := S.image_mem (InfTopHom.ofClass h) hfst
        have h2 := S.image_mem (InfTopHom.ofClass h) hsnd
        simpa [fst_image_prodMap, snd_image_prodMap] using φ.sJoin_mem
          (Set.image_subset_iff.mpr hA) (fst_image_prodMap h A ▸ h1)
          (snd_image_prodMap h A ▸ h2) }
  map_sInf' _ := by ext a b; simp

lemma comap_def (h : PartialFrameHom S L M) (φ : SCongruence S M) :
    (comap h φ : Set (L × L)) = Prod.map h h ⁻¹' φ := rfl

@[simp, norm_cast] lemma coe_comap (h : PartialFrameHom S L M) (φ : SCongruence S M) :
    (comap h φ : Set (L × L)) = Prod.map h h ⁻¹' φ := rfl

@[simp, grind =] lemma mem_comap {h : PartialFrameHom S L M} {φ : SCongruence S M} {a b : L} :
    (a, b) ∈ comap h φ ↔ (h a, h b) ∈ φ := Iff.rfl

/-- `PaperLib.Order.SCongruence.comap` preserves the identity morphism. -/
theorem comap_id : comap (PartialFrameHom.id S L) = sInfHom.id (SCongruence S L) := by
  ext φ a b; simp

/-- `PaperLib.Order.SCongruence.comap` is contravariantly functorial. -/
theorem comap_comp (k : PartialFrameHom S M N) (h : PartialFrameHom S L M) :
    comap (k.comp h) = (comap h).comp (comap k) := by ext φ a b; simp

/-- Covariant functorial action `\mathcal{C}_{\mathcal{S}} h : \mathcal{C}_{\mathcal{S}} L →
\mathcal{C}_{\mathcal{S}} M` induced by a partial frame homomorphism `h : L → M`. -/
@[expose] noncomputable def map (h : PartialFrameHom S L M) :
    FrameHom (SCongruence S L) (SCongruence S M) :=
  liftComplemented ((nablaHom S M).comp h) fun a ↦
    ⟨delta (h a), show IsCompl (((nablaHom S M).comp h) a) (delta (h a)) from
      isCompl_nabla_delta (h a)⟩

lemma map_def (h : PartialFrameHom S L M) :
    map h = liftComplemented ((nablaHom S M).comp h) fun a ↦
      ⟨delta (h a), show IsCompl (((nablaHom S M).comp h) a) (delta (h a)) from
        isCompl_nabla_delta (h a)⟩ := rfl

/-- `PaperLib.Order.SCongruence.map h` sends `\nabla_a` to `\nabla_{h a}`. -/
@[simp, grind =] theorem map_nabla (h : PartialFrameHom S L M) (a : L) :
    map h (nabla a) = nabla (h a) := liftComplemented_nabla _ _ a

/-- `PaperLib.Order.SCongruence.map h` sends `\Delta_a` to `\Delta_{h a}`. -/
@[simp, grind =] theorem map_delta (h : PartialFrameHom S L M) (a : L) :
    map h (delta a) = delta (h a) := by
  rw [map_def]; exact liftComplemented_delta _ _
    (show IsCompl (((nablaHom S M).comp h) a) (delta (h a)) from isCompl_nabla_delta (h a))

/-- `PaperLib.Order.SCongruence.map h` and `PaperLib.Order.SCongruence.comap h` form a Galois
connection. -/
theorem gc_map_comap (h : PartialFrameHom S L M) : GaloisConnection (map h) (comap h) := by
  intro θ φ
  refine ⟨fun hle ⟨a, b⟩ hab ↦ ?_, fun hle ↦ ?_⟩
  · have h1 : map h (nabla (a ⊔ b) ⊓ delta (a ⊓ b)) = nabla (h (a ⊔ b)) ⊓ delta (h (a ⊓ b)) := by
      rw [map_inf, map_nabla, map_delta]
    have h2 : nabla (S := S) (a ⊔ b) ⊓ delta (a ⊓ b) ≤ θ := by
      rw [inf_comm, delta_inf_nabla_eq_closure inf_le_sup, closure_singleton_le_iff]
      exact θ.mem_inf_sup_iff.mp hab
    have hcon : nabla (S := S) (h (a ⊔ b)) ⊓ delta (h (a ⊓ b)) ≤ φ :=
      h1 ▸ (OrderHomClass.mono (map h) h2).trans hle
    have hcl : closure (S := S) {(h (a ⊓ b), h (a ⊔ b))} ≤ φ := by
      rwa [← delta_inf_nabla_eq_closure (OrderHomClass.mono h inf_le_sup), inf_comm]
    have hmem : (h a ⊓ h b, h a ⊔ h b) ∈ φ := by
      rw [← map_inf h, ← map_sup h]; exact hcl (subset_closure _ (Set.mem_singleton _))
    exact mem_comap.mpr (φ.mem_inf_sup_iff.mpr hmem)
  · rw [eq_iSup_nabla_inf_delta θ, map_iSup₂]; refine iSup₂_le fun p hp ↦ ?_
    rw [map_inf, map_nabla, map_delta, inf_comm,
      delta_inf_nabla_eq_closure (OrderHomClass.mono h hp.2), closure_singleton_le_iff]
    exact mem_comap.mp (hle hp.1)

/-- Adjunction equivalence
`PaperLib.Order.SCongruence.map h θ ≤ φ ↔ θ ≤ PaperLib.Order.SCongruence.comap h φ`. -/
theorem map_le_iff_le_comap (h : PartialFrameHom S L M) {θ : SCongruence S L}
    {φ : SCongruence S M} : map h θ ≤ φ ↔ θ ≤ comap h φ := gc_map_comap h θ φ

/-- Formula identifying `PaperLib.Order.SCongruence.comap h φ` with the right adjoint of `map h`. -/
theorem comap_eq_sSup (h : PartialFrameHom S L M) (φ : SCongruence S M) :
    comap h φ = sSup {θ : SCongruence S L | map h θ ≤ φ} :=
  le_antisymm (le_sSup ((map_le_iff_le_comap h).mpr le_rfl))
    (sSup_le fun _ hθ ↦ (map_le_iff_le_comap h).mp hθ)

/-- Explicit description of `PaperLib.Order.SCongruence.map h θ` as the `\mathcal{S}`-congruence
generated by `(h × h) '' θ`. -/
theorem map_eq_closure (h : PartialFrameHom S L M) (θ : SCongruence S L) :
    map h θ = closure (Prod.map h h '' θ) := by
  refine eq_of_forall_ge_iff fun φ ↦ ?_; rw [gc_map_comap h, closure_le_iff]
  exact ⟨fun hle _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ mem_comap.mp (hle hp),
    fun hsub p hp ↦ mem_comap.mpr (hsub ⟨p, hp, rfl⟩)⟩

/-- `PaperLib.Order.SCongruence.map` preserves the identity morphism. -/
theorem map_id : map (PartialFrameHom.id S L) = FrameHom.id (SCongruence S L) :=
  FrameHom.eq_of_comp_nabla _ _ fun a ↦ by simp

/-- `PaperLib.Order.SCongruence.map` is covariantly functorial. -/
theorem map_comp (k : PartialFrameHom S M N) (h : PartialFrameHom S L M) :
    map (k.comp h) = (map k).comp (map h) :=
  FrameHom.eq_of_comp_nabla _ _ fun a ↦ by simp

end Functoriality

section Madden
variable (S : SelectionFunction.{u}) (L : Type u) [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- The Madden congruence `\pi_L` on a partial frame `L`, relating `x` and `y` iff they have the
same annihilator set `{t | t ⊓ x = ⊥}`. -/
@[expose] def madden : SCongruence S L where
  carrier := {p : L × L | ∀ t : L, t ⊓ p.1 = ⊥ ↔ t ⊓ p.2 = ⊥}
  refl' _ _ := Iff.rfl; symm' h t := (h t).symm; trans' h₁ h₂ t := (h₁ t).trans (h₂ t)
  inf' {a b c d} h₁ h₂ t := by
    change t ⊓ (a ⊓ c) = ⊥ ↔ t ⊓ (b ⊓ d) = ⊥
    calc t ⊓ (a ⊓ c) = ⊥ ↔ (t ⊓ a) ⊓ c = ⊥ := by rw [inf_assoc]
      _ ↔ (t ⊓ a) ⊓ d = ⊥ := h₂ (t ⊓ a)
      _ ↔ (t ⊓ d) ⊓ a = ⊥ := by rw [inf_right_comm]
      _ ↔ (t ⊓ d) ⊓ b = ⊥ := h₁ (t ⊓ d)
      _ ↔ t ⊓ (b ⊓ d) = ⊥ := by rw [inf_right_comm, inf_assoc]
  sJoin' {A} hA hfst hsnd t := by
    change t ⊓ PartialFrame.sJoin (Prod.fst '' A) = ⊥ ↔
      t ⊓ PartialFrame.sJoin (Prod.snd '' A) = ⊥
    rw [PartialFrame.inf_sJoin t hfst, PartialFrame.inf_sJoin t hsnd]
    have hbot : ∀ {B : Set L}, B ∈ S.selected L →
        (PartialFrame.sJoin ((fun x ↦ t ⊓ x) '' B) = ⊥ ↔ ∀ x ∈ B, t ⊓ x = ⊥) := by
      intro B hB; have hsel := S.inf_image_mem t hB
      refine ⟨fun h x hx ↦ le_bot_iff.mp ((PartialFrame.le_sJoin hsel ⟨x, hx, rfl⟩).trans h.le),
        fun h ↦ le_bot_iff.mp (PartialFrame.sJoin_le hsel ?_)⟩
      rintro _ ⟨x, hx, rfl⟩; exact (h x hx).le
    rw [hbot hfst, hbot hsnd]
    exact ⟨fun h y ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (hA hp t).mp (h p.1 ⟨p, hp, rfl⟩),
      fun h x ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (hA hp t).mpr (h p.2 ⟨p, hp, rfl⟩)⟩

lemma madden_def :
    (madden S L : Set (L × L)) = {p : L × L | ∀ t : L, t ⊓ p.1 = ⊥ ↔ t ⊓ p.2 = ⊥} := rfl

variable {S L}
@[simp, grind =] lemma mem_madden {x y : L} :
    (x, y) ∈ madden S L ↔ ∀ t : L, t ⊓ x = ⊥ ↔ t ⊓ y = ⊥ := Iff.rfl

variable (S L)
/-- The Madden quotient projection `PaperLib.Order.SCongruence.mkHom (madden S L)` is dense. -/
theorem mkHom_madden_isDense : (mkHom (madden S L)).IsDense := fun a ha ↦ by
  simpa using (mem_madden.mp (mkQuotient_eq_iff.mp ha) a).mpr (inf_bot_eq a)

/-- The Madden quotient projection `PaperLib.Order.SCongruence.mkHom (madden S L)` is surjective. -/
theorem mkHom_madden_surjective : Function.Surjective (mkHom (madden S L)) :=
  mkHom_surjective (madden S L)

variable {S L}
/-- A quotient projection `PaperLib.Order.SCongruence.mkHom θ` is dense if and only if
`θ ≤ PaperLib.Order.SCongruence.madden S L`. -/
theorem isDense_mkHom_iff {θ : SCongruence S L} : (mkHom θ).IsDense ↔ θ ≤ madden S L := by
  refine ⟨fun hdense ⟨x, y⟩ hxy t ↦ ?_, fun hle a ha ↦ ?_⟩
  · refine ⟨fun hx ↦ hdense (t ⊓ y) ?_, fun hy ↦ hdense (t ⊓ x) ?_⟩
    · rw [mkHom_apply, ← mkQuotient_bot, mkQuotient_eq_iff]
      simpa [hx] using θ.symm (θ.inf_mem (θ.refl t) hxy)
    · rw [mkHom_apply, ← mkQuotient_bot, mkQuotient_eq_iff]
      simpa [hy] using θ.inf_mem (θ.refl t) hxy
  · exact mkHom_madden_isDense S L a (mkQuotient_eq_iff.mpr (hle (mkQuotient_eq_iff.mp ha)))

/-- Every dense partial frame homomorphism `f : L → M` has kernel contained in
`PaperLib.Order.SCongruence.madden S L`. -/
theorem ker_le_madden_of_isDense {M : Type u} [DistribLattice M] [BoundedOrder M]
    {f : PartialFrameHom S L M} (hf : f.IsDense) : ker f ≤ madden S L := by
  intro ⟨x, y⟩ (hxy : f x = f y) t
  have hfeq : f (t ⊓ x) = f (t ⊓ y) := by rw [map_inf, map_inf, hxy]
  exact ⟨fun hx ↦ hf _ (by rw [← hfeq, hx, map_bot]), fun hy ↦ hf _ (by rw [hfeq, hy, map_bot])⟩

/-- Factorization of the Madden quotient map through any dense surjective partial frame
homomorphism `f : L → M`. -/
@[expose] noncomputable def liftMadden {M : Type u} [DistribLattice M] [BoundedOrder M]
    (f : PartialFrameHom S L M) (hf_dense : f.IsDense) (hf_surj : Function.Surjective f) :
    PartialFrameHom S M (madden S L).Quotient :=
  have hbij : Function.Bijective (lift (ker f) f le_rfl) :=
    (lift_bijective_iff (ker f) f le_rfl).mpr ⟨rfl, hf_surj⟩
  (lift (ker f) (mkHom (madden S L))
      ((ker_mkHom (madden S L)).symm ▸ ker_le_madden_of_isDense hf_dense)).comp
    ((lift (ker f) f le_rfl).invOfBijective hbij)

@[simp] theorem liftMadden_comp {M : Type u} [DistribLattice M] [BoundedOrder M]
    (f : PartialFrameHom S L M) (hf_dense : f.IsDense) (hf_surj : Function.Surjective f) :
    (liftMadden f hf_dense hf_surj).comp f = mkHom (madden S L) := by
  ext x; let q := lift (ker f) f le_rfl
  have hbij : Function.Bijective q := (lift_bijective_iff (ker f) f le_rfl).mpr ⟨rfl, hf_surj⟩
  change lift (ker f) (mkHom (madden S L))
      ((ker_mkHom (madden S L)).symm ▸ ker_le_madden_of_isDense hf_dense)
      (q.invOfBijective hbij (f x)) = mkHom (madden S L) x
  have hfx : f x = q ((ker f).mkQuotient x) := rfl
  have hinv : q.invOfBijective hbij (q ((ker f).mkQuotient x)) = (ker f).mkQuotient x :=
    DFunLike.congr_fun (q.invOfBijective_comp hbij) ((ker f).mkQuotient x)
  rw [hfx, hinv]; rfl

/-- `PaperLib.Order.SCongruence.liftMadden` is dense. -/
theorem liftMadden_isDense {M : Type u} [DistribLattice M] [BoundedOrder M]
    (f : PartialFrameHom S L M) (hf_dense : f.IsDense) (hf_surj : Function.Surjective f) :
    (liftMadden f hf_dense hf_surj).IsDense := by
  intro m hm; obtain ⟨x, rfl⟩ := hf_surj m
  have hx : mkHom (madden S L) x = ⊥ := by rw [← liftMadden_comp f hf_dense hf_surj]; exact hm
  rw [mkHom_madden_isDense S L x hx, map_bot]

/-- `PaperLib.Order.SCongruence.liftMadden` is surjective. -/
theorem liftMadden_surjective {M : Type u} [DistribLattice M] [BoundedOrder M]
    (f : PartialFrameHom S L M) (hf_dense : f.IsDense) (hf_surj : Function.Surjective f) :
    Function.Surjective (liftMadden f hf_dense hf_surj) := by
  intro q; obtain ⟨x, rfl⟩ := mkHom_madden_surjective S L q
  exact ⟨f x, DFunLike.congr_fun (liftMadden_comp f hf_dense hf_surj) x⟩

/-- Universal property of the Madden quotient: for every dense surjective partial frame
homomorphism `f : L → M`, there exists a unique partial frame homomorphism `g : M → L / \pi_L`
such that `g ∘ f = mkHom (madden S L)`. -/
theorem existsUnique_liftMadden {M : Type u} [DistribLattice M] [BoundedOrder M]
    (f : PartialFrameHom S L M) (hf_dense : f.IsDense) (hf_surj : Function.Surjective f) :
    ∃! g : PartialFrameHom S M (madden S L).Quotient, g.comp f = mkHom (madden S L) := by
  refine ⟨liftMadden f hf_dense hf_surj, liftMadden_comp f hf_dense hf_surj, fun g hg ↦ ?_⟩
  ext m; obtain ⟨x, rfl⟩ := hf_surj m
  exact (DFunLike.congr_fun hg x).trans
    (DFunLike.congr_fun (liftMadden_comp f hf_dense hf_surj) x).symm

end Madden

end SCongruence
end Order

end PaperLib
