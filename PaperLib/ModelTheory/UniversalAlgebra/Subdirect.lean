module

public import PaperLib.ModelTheory.UniversalAlgebra.Congruence
public import PaperLib.ModelTheory.UniversalAlgebra.Product
public import PaperLib.Order.Heyting.Subdirect

/-!
# Monolith Congruences, Subdirect Irreducibility, and Birkhoff's Subdirect Representation Theorem

This module develops subdirect product embeddings (`FirstOrder.Language.Embedding.IsSubdirect`),
simple structures (`FirstOrder.Language.IsSimpleStructure`), monolith congruences
(`FirstOrder.Language.Congruence.IsMonolith`), and subdirectly irreducible structures
(`FirstOrder.Language.IsSubdirectlyIrreducible`) over arbitrary first-order languages `L`, reusing
`IsCompletelyMeetIrred` on the algebraic congruence lattice `L.Congruence M`. We establish the
kernel-intersection criterion for product homomorphisms, the characterizations of subdirect
irreducibility via monoliths, subdirect projections, and congruence quotients, Zorn separation of
congruence-inequivalent pairs, infimum decomposition into completely meet-irreducible congruences,
Birkhoff's Subdirect Representation Theorem for algebraic languages, and concrete ring witnesses on
`ZMod 2`, `ZMod 4`, and `ZMod 6` over `FirstOrder.Language.ring`.

## Main declarations

- `FirstOrder.Language.Embedding.IsSubdirect`, `FirstOrder.Language.IsSimpleStructure`,
  `FirstOrder.Language.Congruence.IsMonolith`, `FirstOrder.Language.IsSubdirectlyIrreducible`:
  subdirect embeddings, simple structures, monolith congruences, and subdirect irreducibility.
- `FirstOrder.Language.Equiv.congruenceOrderIso`, `FirstOrder.Language.Equiv.ofBijective`:
  congruence lattice order isomorphism induced by `M ≃[L] N`, and `L`-isomorphism from a bijective
  homomorphism in an algebraic language.
- `FirstOrder.Language.Congruence.ker_pi`, `FirstOrder.Language.Hom.injective_pi_iff`,
  `FirstOrder.Language.Congruence.subdirectEmbeddingOfiInfEqBot`: kernel-intersection criterion and
  subdirect embedding into quotients modulo a separating congruence family.
- `FirstOrder.Language.isSubdirectlyIrreducible_iff_exists_monolith`,
  `FirstOrder.Language.isSubdirectlyIrreducible_tfae`,
  `FirstOrder.Language.Congruence.isSubdirectlyIrreducible_quotient_iff`: monolith, subdirect
  projection, and quotient characterizations of subdirect irreducibility.
- `FirstOrder.Language.Congruence.exists_maximal_ge_not_rel`,
  `FirstOrder.Language.Congruence.isCompletelyMeetIrred_of_maximal_not_rel`,
  `FirstOrder.Language.Congruence.eq_sInf_isCompletelyMeetIrred`,
  `FirstOrder.Language.Congruence.sInf_isCompletelyMeetIrred_eq_bot`: Zorn separation and complete
  meet-irreducible infimum decomposition in `L.Congruence M`.
- `FirstOrder.Language.BirkhoffIdx`, `FirstOrder.Language.birkhoffSubdirectEmbedding`,
  `FirstOrder.Language.exists_subdirect_representation`: Birkhoff's Subdirect Representation
  Theorem for algebraic languages.
- `FirstOrder.Language.zmod2_isSimpleStructure`, `FirstOrder.Language.zmod4Mod2Congruence`,
  `FirstOrder.Language.zmod4_isSubdirectlyIrreducible`,
  `FirstOrder.Language.not_zmod4_isSimpleStructure`, `FirstOrder.Language.zmod6RingEquivProd`,
  `FirstOrder.Language.not_zmod6_isSubdirectlyIrreducible`: concrete ring witnesses over
  `FirstOrder.Language.ring`.

## References

* Surdive Atamewoue Tsafack, Arnaud Fobasso Tchinda, Yuming Feng, Selestin Ndjeya, *A non
  commutative generalization BL-rings*, arXiv:2104.08907 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

universe u v w w'

private lemma orderIso_isCompletelyMeetIrred_map {α β : Type*} [CompleteLattice α]
    [CompleteLattice β] (f : α ≃o β) {a : α} (ha : IsCompletelyMeetIrred a) :
    IsCompletelyMeetIrred (f a) := by
  rw [_root_.isCompletelyMeetIrred_iff] at ha ⊢
  intro S hS
  have hmem : a ∈ f.symm '' S :=
    ha (f.symm '' S) (by rw [sInf_image, ← f.symm.map_sInf S, hS, f.symm_apply_apply])
  rcases hmem with ⟨y, hyS, hyx⟩
  have hy : f a = y := (congrArg f hyx.symm).trans (f.apply_symm_apply y)
  exact hy ▸ hyS

/-- Order isomorphisms between complete lattices preserve and reflect complete
meet-irreducibility. -/
theorem OrderIso.isCompletelyMeetIrred_iff {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (f : α ≃o β) {a : α} : IsCompletelyMeetIrred (f a) ↔ IsCompletelyMeetIrred a :=
  ⟨fun h ↦ f.symm_apply_apply a ▸ orderIso_isCompletelyMeetIrred_map f.symm h,
   orderIso_isCompletelyMeetIrred_map f⟩

namespace FirstOrder.Language

/-! ### Subdirect Embeddings, Simple Structures, Monoliths, and Subdirect Irreducibility -/

namespace Embedding
section Subdirect
variable {L : Language.{u, v}} {M : Type*} {ι : Type*} {N : ι → Type*}
  [L.Structure M] [∀ i, L.Structure (N i)]

/-- An `L`-embedding `e : M ↪[L] ∀ i, N i` into an indexed direct product is a subdirect embedding
if every coordinate composite `(Hom.proj L N i).comp e.toHom : M →[L] N i` is surjective. -/
def IsSubdirect (e : M ↪[L] ∀ i, N i) : Prop :=
  ∀ i : ι, Function.Surjective ((Hom.proj L N i).comp e.toHom)

/-- Definitional equality for `Embedding.IsSubdirect`. -/
theorem isSubdirect_def (e : M ↪[L] ∀ i, N i) :
    e.IsSubdirect = ∀ i : ι, Function.Surjective ((Hom.proj L N i).comp e.toHom) := rfl

/-- An `L`-embedding `e` into a product is subdirect iff every coordinate projection is
surjective. -/
@[grind =] theorem isSubdirect_iff {e : M ↪[L] ∀ i, N i} :
    e.IsSubdirect ↔ ∀ i : ι, Function.Surjective ((Hom.proj L N i).comp e.toHom) := Iff.rfl

/-- An `L`-embedding `e` into a product is subdirect iff every coordinate evaluation
`fun m ↦ e m i` is surjective. -/
theorem isSubdirect_iff_surjective_eval {e : M ↪[L] ∀ i, N i} :
    e.IsSubdirect ↔ ∀ i : ι, Function.Surjective fun m ↦ e m i := Iff.rfl

/-- Coordinate projection `(Hom.proj L N i).comp e.toHom` of a subdirect embedding is surjective. -/
theorem IsSubdirect.surjective_proj {e : M ↪[L] ∀ i, N i} (he : e.IsSubdirect) (i : ι) :
    Function.Surjective ((Hom.proj L N i).comp e.toHom) := he i

/-- Coordinate evaluation `fun m ↦ e m i` of a subdirect embedding is surjective. -/
theorem IsSubdirect.surjective_eval {e : M ↪[L] ∀ i, N i} (he : e.IsSubdirect) (i : ι) :
    Function.Surjective fun m ↦ e m i := he i
end Subdirect
/-- The constant-tuple diagonal embedding `M ↪[L] (ι → M)` over a nonempty index type is a
subdirect embedding. -/
theorem isSubdirect_piDiag (L : Language.{u, v}) (ι : Type*) [Nonempty ι]
    (M : Type w) [L.Structure M] : (piDiag L ι M).IsSubdirect :=
  fun _ m ↦ ⟨m, rfl⟩
end Embedding

section SimpleAndIrreducible

/-- An `L`-structure `M` is simple if `M` has at least two distinct elements and every congruence
in `L.Congruence M` equals `⊥` or `⊤`. -/
def IsSimpleStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  Nontrivial M ∧ ∀ c : L.Congruence M, c = ⊥ ∨ c = ⊤

/-- Definitional equality for `IsSimpleStructure`. -/
theorem isSimpleStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsSimpleStructure L M = (Nontrivial M ∧ ∀ c : L.Congruence M, c = ⊥ ∨ c = ⊤) := rfl

/-- An `L`-structure `M` is simple iff `M` is nontrivial and its only congruences are `⊥` and
`⊤`. -/
@[grind =] theorem isSimpleStructure_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    IsSimpleStructure L M ↔ Nontrivial M ∧ ∀ c : L.Congruence M, c = ⊥ ∨ c = ⊤ := Iff.rfl

/-- Every simple `L`-structure has a nontrivial carrier. -/
theorem IsSimpleStructure.nontrivial {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (h : IsSimpleStructure L M) : Nontrivial M := h.1

/-- Every congruence on a simple `L`-structure is either `⊥` or `⊤`. -/
theorem IsSimpleStructure.eq_bot_or_eq_top {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (h : IsSimpleStructure L M) (c : L.Congruence M) : c = ⊥ ∨ c = ⊤ := h.2 c

namespace Congruence
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A congruence `μ : L.Congruence M` is a monolith of `M` if `μ ≠ ⊥` and `μ ≤ c` for every
nonzero congruence `c ≠ ⊥` on `M`. -/
def IsMonolith (μ : L.Congruence M) : Prop :=
  μ ≠ ⊥ ∧ ∀ c : L.Congruence M, c ≠ ⊥ → μ ≤ c

/-- Definitional equality for `Congruence.IsMonolith`. -/
theorem isMonolith_def (μ : L.Congruence M) :
    μ.IsMonolith = (μ ≠ ⊥ ∧ ∀ c : L.Congruence M, c ≠ ⊥ → μ ≤ c) := rfl

/-- A congruence `μ` is a monolith iff `μ ≠ ⊥` and `μ ≤ c` for every nonzero congruence `c`. -/
@[grind =] theorem isMonolith_iff {μ : L.Congruence M} :
    μ.IsMonolith ↔ μ ≠ ⊥ ∧ ∀ c : L.Congruence M, c ≠ ⊥ → μ ≤ c := Iff.rfl

/-- A monolith congruence is distinct from `⊥`. -/
theorem IsMonolith.ne_bot {μ : L.Congruence M} (hμ : μ.IsMonolith) : μ ≠ ⊥ := hμ.1

/-- A monolith congruence is strictly larger than `⊥`. -/
theorem IsMonolith.bot_lt {μ : L.Congruence M} (hμ : μ.IsMonolith) : ⊥ < μ :=
  bot_lt_iff_ne_bot.mpr hμ.1

/-- A monolith congruence is contained in every nonzero congruence on `M`. -/
theorem IsMonolith.le_of_ne_bot {μ c : L.Congruence M} (hμ : μ.IsMonolith) (hc : c ≠ ⊥) :
    μ ≤ c := hμ.2 c hc

/-- A monolith congruence on `M` is unique whenever it exists. -/
theorem IsMonolith.unique {μ₁ μ₂ : L.Congruence M} (h₁ : μ₁.IsMonolith) (h₂ : μ₂.IsMonolith) :
    μ₁ = μ₂ := le_antisymm (h₁.le_of_ne_bot h₂.ne_bot) (h₂.le_of_ne_bot h₁.ne_bot)

/-- Every monolith congruence equals the infimum of all nonzero congruences on `M`. -/
theorem IsMonolith.eq_sInf {μ : L.Congruence M} (hμ : μ.IsMonolith) :
    μ = sInf {c : L.Congruence M | c ≠ ⊥} :=
  le_antisymm (le_sInf fun _ hc ↦ hμ.le_of_ne_bot hc) (sInf_le hμ.ne_bot)

/-- Any `L`-structure possessing a monolith congruence is nontrivial. -/
theorem IsMonolith.nontrivial {μ : L.Congruence M} (hμ : μ.IsMonolith) : Nontrivial M := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hμ.ne_bot (Subsingleton.elim μ ⊥)
end Congruence
/-- An `L`-structure `M` is subdirectly irreducible if the equality congruence `⊥ : L.Congruence M`
is completely meet-irreducible in `L.Congruence M`. -/
def IsSubdirectlyIrreducible (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  IsCompletelyMeetIrred (⊥ : L.Congruence M)

/-- Definitional equality for `IsSubdirectlyIrreducible`. -/
theorem isSubdirectlyIrreducible_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsSubdirectlyIrreducible L M = IsCompletelyMeetIrred (⊥ : L.Congruence M) := rfl

/-- An `L`-structure `M` is subdirectly irreducible iff `⊥ : L.Congruence M` is completely
meet-irreducible. -/
@[simp, grind =] theorem isSubdirectlyIrreducible_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    IsSubdirectlyIrreducible L M ↔ IsCompletelyMeetIrred (⊥ : L.Congruence M) := Iff.rfl

/-- Every subdirectly irreducible `L`-structure has a nontrivial carrier. -/
theorem IsSubdirectlyIrreducible.nontrivial {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (h : IsSubdirectlyIrreducible L M) : Nontrivial M :=
  (Congruence.bot_ne_top_iff (L := L)).mp h.ne_top
end SimpleAndIrreducible

namespace Equiv
section CongruenceTransfer
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Order isomorphism `L.Congruence M ≃o L.Congruence N` induced by an `L`-isomorphism
`e : M ≃[L] N` via pullback along `e.symm` and `e`. -/
def congruenceOrderIso (e : M ≃[L] N) : L.Congruence M ≃o L.Congruence N where
  toFun c := c.comap e.symm.toHom
  invFun d := d.comap e.toHom
  left_inv c := Congruence.ext fun x y ↦ by
    change c (e.symm (e x)) (e.symm (e y)) ↔ c x y
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv d := Congruence.ext fun x y ↦ by
    change d (e (e.symm x)) (e (e.symm y)) ↔ d x y
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_rel_iff' {c₁ c₂} :=
    ⟨fun h x y hxy ↦ by
      have h₁ : c₁.comap e.symm.toHom (e x) (e y) := by
        change c₁ (e.symm (e x)) (e.symm (e y))
        rwa [e.symm_apply_apply, e.symm_apply_apply]
      have h₂ : c₂ (e.symm (e x)) (e.symm (e y)) := h h₁
      rwa [e.symm_apply_apply, e.symm_apply_apply] at h₂,
     fun h ↦ Congruence.comap_mono e.symm.toHom h⟩

/-- Definitional equality for `Equiv.congruenceOrderIso`. -/
theorem congruenceOrderIso_def (e : M ≃[L] N) (c : L.Congruence M) :
    e.congruenceOrderIso c = c.comap e.symm.toHom := rfl

/-- Relation characterization of `e.congruenceOrderIso c` via pullback along `e.symm`. -/
@[simp, grind =] theorem congruenceOrderIso_apply_rel (e : M ≃[L] N) (c : L.Congruence M)
    (x y : N) : e.congruenceOrderIso c x y ↔ c (e.symm x) (e.symm y) := Iff.rfl

/-- Relation characterization of `e.congruenceOrderIso.symm d` via pullback along `e`. -/
@[simp, grind =] theorem congruenceOrderIso_symm_apply_rel (e : M ≃[L] N) (d : L.Congruence N)
    (x y : M) : e.congruenceOrderIso.symm d x y ↔ d (e x) (e y) := Iff.rfl

/-- The congruence lattice isomorphism induced by `Equiv.refl L M` is `OrderIso.refl`. -/
@[simp] theorem congruenceOrderIso_refl :
    (Equiv.refl L M).congruenceOrderIso = OrderIso.refl (L.Congruence M) := by ext c x y; rfl

/-- The congruence lattice isomorphism of `e.symm` equals `e.congruenceOrderIso.symm`. -/
@[simp] theorem congruenceOrderIso_symm (e : M ≃[L] N) :
    e.symm.congruenceOrderIso = e.congruenceOrderIso.symm := by ext d x y; rfl

/-- Functoriality of `congruenceOrderIso` with respect to composition of `L`-isomorphisms. -/
theorem congruenceOrderIso_comp {P : Type*} [L.Structure P] (g : N ≃[L] P) (f : M ≃[L] N) :
    (g.comp f).congruenceOrderIso = f.congruenceOrderIso.trans g.congruenceOrderIso := by
  ext c x y; rfl

/-- `Equiv.congruenceOrderIso` preserves and reflects monolith congruences. -/
theorem isMonolith_congruenceOrderIso_iff (e : M ≃[L] N) {μ : L.Congruence M} :
    (e.congruenceOrderIso μ).IsMonolith ↔ μ.IsMonolith := by
  simp only [Congruence.isMonolith_iff]
  refine and_congr ?_ ⟨fun h c hc ↦ ?_, fun h d hd ↦ ?_⟩
  · rw [← e.congruenceOrderIso.map_bot, e.congruenceOrderIso.injective.ne_iff]
  · rw [← e.congruenceOrderIso.map_rel_iff]
    refine h (e.congruenceOrderIso c) ?_
    rwa [← e.congruenceOrderIso.map_bot, e.congruenceOrderIso.injective.ne_iff]
  · have hd' : e.congruenceOrderIso.symm d ≠ ⊥ := by
      rwa [← e.congruenceOrderIso.symm.map_bot, e.congruenceOrderIso.symm.injective.ne_iff]
    simpa only [OrderIso.apply_symm_apply] using e.congruenceOrderIso.monotone (h _ hd')

private lemma isSimpleStructure_of_equiv (e : M ≃[L] N) (h : IsSimpleStructure L M) :
    IsSimpleStructure L N := by
  refine ⟨e.toEquiv.nontrivial_congr.mp h.nontrivial, fun d ↦ ?_⟩
  have hd := h.eq_bot_or_eq_top (e.congruenceOrderIso.symm d)
  rw [← e.congruenceOrderIso.symm.map_bot, ← e.congruenceOrderIso.symm.map_top] at hd
  simpa only [e.congruenceOrderIso.symm.injective.eq_iff] using hd

/-- Simplicity of `L`-structures is invariant under `L`-isomorphism. -/
theorem isSimpleStructure_iff (e : M ≃[L] N) :
    IsSimpleStructure L M ↔ IsSimpleStructure L N :=
  ⟨isSimpleStructure_of_equiv e, isSimpleStructure_of_equiv e.symm⟩

/-- Subdirect irreducibility of `L`-structures is invariant under `L`-isomorphism. -/
theorem isSubdirectlyIrreducible_iff (e : M ≃[L] N) :
    IsSubdirectlyIrreducible L M ↔ IsSubdirectlyIrreducible L N := by
  rw [Language.isSubdirectlyIrreducible_iff, Language.isSubdirectlyIrreducible_iff,
    ← e.congruenceOrderIso.isCompletelyMeetIrred_iff, OrderIso.map_bot]

/-- In an algebraic language, any bijective `L`-homomorphism `f : M →[L] N` upgrades to an
`L`-isomorphism `M ≃[L] N`. -/
noncomputable def ofBijective [L.IsAlgebraic] (f : M →[L] N) (hf : Function.Bijective f) :
    M ≃[L] N where
  toEquiv := _root_.Equiv.ofBijective f hf
  map_fun' := f.map_fun'
  map_rel' {_} r := isEmptyElim r

/-- Definitional equality for the underlying equivalence of `Equiv.ofBijective`. -/
theorem ofBijective_def [L.IsAlgebraic] (f : M →[L] N) (hf : Function.Bijective f) :
    (ofBijective f hf).toEquiv = _root_.Equiv.ofBijective f hf := rfl

/-- Applying `Equiv.ofBijective f hf` evaluates to `f`. -/
@[simp, grind =] theorem ofBijective_apply [L.IsAlgebraic] (f : M →[L] N)
    (hf : Function.Bijective f) (x : M) : ofBijective f hf x = f x := rfl

/-- The underlying `L`-homomorphism of `Equiv.ofBijective f hf` is `f`. -/
@[simp] theorem ofBijective_toHom [L.IsAlgebraic] (f : M →[L] N) (hf : Function.Bijective f) :
    (ofBijective f hf).toHom = f := by ext; rfl

/-- Left-inverse cancellation of `(Equiv.ofBijective f hf).symm` after `f`. -/
@[simp] theorem ofBijective_symm_apply_apply [L.IsAlgebraic] (f : M →[L] N)
    (hf : Function.Bijective f) (x : M) : (ofBijective f hf).symm (f x) = x :=
  (ofBijective f hf).symm_apply_apply x
end CongruenceTransfer
end Equiv

/-! ### Kernel-Intersection Criterion, Monolith Equivalence, and Quotient Characterization -/

section KernelIntersection
variable {L : Language.{u, v}}

/-- Kernel congruence of an indexed product cone `Hom.pi f : M →[L] ∀ i, N i` equals the infimum
of the coordinate kernels `⨅ i, Congruence.ker (f i)`. -/
@[simp] theorem Congruence.ker_pi {ι : Type*} {M : Type*} {N : ι → Type*} [L.Structure M]
    [∀ i, L.Structure (N i)] (f : ∀ i, M →[L] N i) :
    Congruence.ker (Hom.pi f) = ⨅ i, Congruence.ker (f i) := by
  ext x y; simp only [Congruence.ker_rel, Hom.pi_apply, funext_iff, Congruence.iInf_rel]

/-- Kernel congruence of a binary product pairing `g.prod h : M →[L] N₁ × N₂` equals the meet of
`Congruence.ker g` and `Congruence.ker h`. -/
@[simp] theorem Congruence.ker_prod {M N₁ N₂ : Type*} [L.Structure M] [L.Structure N₁]
    [L.Structure N₂] (g : M →[L] N₁) (h : M →[L] N₂) :
    Congruence.ker (g.prod h) = Congruence.ker g ⊓ Congruence.ker h := by
  ext x y; simp only [Congruence.ker_rel, Hom.prod_apply, Prod.mk.injEq, Congruence.inf_rel]

/-- An indexed product cone `Hom.pi f : M →[L] ∀ i, N i` is injective if and only if
`⨅ i, Congruence.ker (f i) = ⊥`. -/
theorem Hom.injective_pi_iff {ι : Type*} {M : Type*} {N : ι → Type*} [L.Structure M]
    [∀ i, L.Structure (N i)] (f : ∀ i, M →[L] N i) :
    Function.Injective (Hom.pi f) ↔ (⨅ i, Congruence.ker (f i)) = ⊥ := by
  rw [← Congruence.ker_eq_bot_iff, Congruence.ker_pi]

/-- A binary product pairing `g.prod h : M →[L] N₁ × N₂` is injective if and only if
`Congruence.ker g ⊓ Congruence.ker h = ⊥`. -/
theorem Hom.injective_prod_iff {M N₁ N₂ : Type*} [L.Structure M] [L.Structure N₁] [L.Structure N₂]
    (g : M →[L] N₁) (h : M →[L] N₂) :
    Function.Injective (g.prod h) ↔ Congruence.ker g ⊓ Congruence.ker h = ⊥ := by
  rw [← Congruence.ker_eq_bot_iff, Congruence.ker_prod]

namespace Congruence

/-- In an algebraic language, any indexed family of congruences `c : ι → L.Congruence M` with
`(⨅ i, c i) = ⊥` induces a canonical subdirect `L`-embedding `M ↪[L] ∀ i, (c i).Quotient`. -/
def subdirectEmbeddingOfiInfEqBot [L.IsAlgebraic] {ι : Type*} {M : Type*} [L.Structure M]
    {c : ι → L.Congruence M} (hc : (⨅ i, c i) = ⊥) : M ↪[L] ∀ i, (c i).Quotient :=
  Embedding.ofInjective ((Hom.injective_pi_iff fun i ↦ (c i).quotMk).mpr
    (by simpa only [ker_quotMk] using hc))

/-- Definitional equality for `Congruence.subdirectEmbeddingOfiInfEqBot`. -/
theorem subdirectEmbeddingOfiInfEqBot_def [L.IsAlgebraic] {ι : Type*} {M : Type*} [L.Structure M]
    {c : ι → L.Congruence M} (hc : (⨅ i, c i) = ⊥) :
    subdirectEmbeddingOfiInfEqBot hc =
      Embedding.ofInjective ((Hom.injective_pi_iff fun i ↦ (c i).quotMk).mpr
        (by simpa only [ker_quotMk] using hc)) := rfl

/-- Coordinate `i` of `subdirectEmbeddingOfiInfEqBot hc m` is `(c i).quotMk m`. -/
@[simp, grind =] theorem subdirectEmbeddingOfiInfEqBot_apply [L.IsAlgebraic] {ι : Type*}
    {M : Type*} [L.Structure M] {c : ι → L.Congruence M} (hc : (⨅ i, c i) = ⊥) (m : M) (i : ι) :
    subdirectEmbeddingOfiInfEqBot hc m i = (c i).quotMk m := rfl

/-- The underlying `L`-homomorphism of `subdirectEmbeddingOfiInfEqBot hc` is
`Hom.pi fun i ↦ (c i).quotMk`. -/
@[simp] theorem subdirectEmbeddingOfiInfEqBot_toHom [L.IsAlgebraic] {ι : Type*} {M : Type*}
    [L.Structure M] {c : ι → L.Congruence M} (hc : (⨅ i, c i) = ⊥) :
    (subdirectEmbeddingOfiInfEqBot hc).toHom = Hom.pi fun i ↦ (c i).quotMk :=
  Embedding.ofInjective_toHom _

/-- The canonical embedding `subdirectEmbeddingOfiInfEqBot hc` into `∀ i, (c i).Quotient` is a
subdirect embedding. -/
theorem isSubdirect_subdirectEmbeddingOfiInfEqBot [L.IsAlgebraic] {ι : Type*} {M : Type*}
    [L.Structure M] {c : ι → L.Congruence M} (hc : (⨅ i, c i) = ⊥) :
    (subdirectEmbeddingOfiInfEqBot hc).IsSubdirect := by
  intro i; rw [subdirectEmbeddingOfiInfEqBot_toHom, Hom.proj_comp_pi]
  exact (c i).quotMk_surjective
end Congruence
end KernelIntersection
section SubdirectCharacterizations
variable {L : Language.{u, v}}

/-- Over any first-order language `L`, an `L`-structure `M` is subdirectly irreducible if and only
if `M` possesses a monolith congruence `μ : L.Congruence M`. -/
theorem isSubdirectlyIrreducible_iff_exists_monolith {M : Type w} [L.Structure M] :
    IsSubdirectlyIrreducible L M ↔ ∃ μ : L.Congruence M, μ.IsMonolith := by
  rw [isSubdirectlyIrreducible_iff, isCompletelyMeetIrred_iff_lt_sInf]
  refine ⟨fun hlt ↦ ⟨sInf {c : L.Congruence M | (⊥ : L.Congruence M) < c}, hlt.ne',
    fun c hc ↦ sInf_le (bot_lt_iff_ne_bot.mpr hc)⟩, ?_⟩
  rintro ⟨μ, hμ⟩
  exact hμ.bot_lt.trans_le (le_sInf fun _ hc ↦ hμ.le_of_ne_bot hc.ne')

/-- Over any first-order language `L`, an `L`-structure `M` is subdirectly irreducible if and only
if `M` is nontrivial and possesses a monolith congruence `μ : L.Congruence M`. -/
theorem isSubdirectlyIrreducible_iff_nontrivial_and_exists_monolith {M : Type w} [L.Structure M] :
    IsSubdirectlyIrreducible L M ↔ Nontrivial M ∧ ∃ μ : L.Congruence M, μ.IsMonolith :=
  ⟨fun h ↦ ⟨h.nontrivial, isSubdirectlyIrreducible_iff_exists_monolith.mp h⟩,
   fun ⟨_, h⟩ ↦ isSubdirectlyIrreducible_iff_exists_monolith.mpr h⟩

/-- For any subdirectly irreducible `L`-structure `M` and any subdirect embedding
`e : M ↪[L] ∀ i, N i` (across arbitrary index and factor universes), some coordinate composite
`(Hom.proj L N i).comp e.toHom` is bijective. -/
theorem IsSubdirectlyIrreducible.exists_bijective_proj_of_isSubdirect {M : Type*} {ι : Type*}
    {N : ι → Type*} [L.Structure M] [∀ i, L.Structure (N i)] (hM : IsSubdirectlyIrreducible L M)
    {e : M ↪[L] ∀ i, N i} (he : e.IsSubdirect) :
    ∃ i : ι, Function.Bijective ((Hom.proj L N i).comp e.toHom) := by
  let f : ∀ i, M →[L] N i := fun i ↦ (Hom.proj L N i).comp e.toHom
  have hpi : Hom.pi f = e.toHom := Hom.ext fun _ ↦ rfl
  have hker : sInf (Set.range fun i ↦ Congruence.ker (f i)) = ⊥ := by
    rw [sInf_range, ← Congruence.ker_pi, hpi, Congruence.ker_eq_bot_iff]; exact e.injective
  obtain ⟨i, hi⟩ := isCompletelyMeetIrred_iff.mp (isSubdirectlyIrreducible_iff.mp hM) _ hker
  exact ⟨i, (Congruence.ker_eq_bot_iff (f i)).mp hi, he.surjective_proj i⟩

/-- In an algebraic language, for any subdirectly irreducible `L`-structure `M` and any subdirect
embedding `e : M ↪[L] ∀ i, N i` (across arbitrary universes), `M` is `L`-isomorphic to at least
one factor `N i`. -/
theorem IsSubdirectlyIrreducible.exists_equiv_of_isSubdirect [L.IsAlgebraic] {M : Type*}
    {ι : Type*} {N : ι → Type*} [L.Structure M] [∀ i, L.Structure (N i)]
    (hM : IsSubdirectlyIrreducible L M) {e : M ↪[L] ∀ i, N i} (he : e.IsSubdirect) :
    ∃ i : ι, Nonempty (M ≃[L] N i) := by
  obtain ⟨i, hi⟩ := hM.exists_bijective_proj_of_isSubdirect he
  exact ⟨i, ⟨Equiv.ofBijective ((Hom.proj L N i).comp e.toHom) hi⟩⟩

/-- In an algebraic language, an `L`-structure `M` in universe `w` is subdirectly irreducible if
and only if every subdirect embedding of `M` into a universe-`w` direct product has a bijective
coordinate projection. -/
theorem isSubdirectlyIrreducible_iff_forall_isSubdirect_bijective [L.IsAlgebraic] (M : Type w)
    [L.Structure M] :
    IsSubdirectlyIrreducible L M ↔
      ∀ (ι : Type w) (N : ι → Type w) [∀ i, L.Structure (N i)] (e : M ↪[L] ∀ i, N i),
        e.IsSubdirect → ∃ i : ι, Function.Bijective ((Hom.proj L N i).comp e.toHom) := by
  refine ⟨fun hM _ _ _ _ he ↦ hM.exists_bijective_proj_of_isSubdirect he, fun h ↦ ?_⟩
  rw [isSubdirectlyIrreducible_iff, isCompletelyMeetIrred_iff]
  intro S hS
  classical
  let J : Type w := {p : M × M // p.1 ≠ p.2}
  have hex : ∀ p : J, ∃ c : L.Congruence M, c ∈ S ∧ ¬ c p.val.1 p.val.2 := fun p ↦ by
    by_contra hno; push Not at hno
    have hmem : (sInf S) p.val.1 p.val.2 := Congruence.sInf_rel.mpr hno
    rw [hS, Congruence.bot_rel] at hmem; exact p.property hmem
  choose θ hθS hθsep using hex
  have hiInf : (⨅ p : J, θ p) = ⊥ := by
    ext x y; simp only [Congruence.iInf_rel, Congruence.bot_rel]
    exact ⟨fun hxy ↦ by_contra fun hne ↦ hθsep ⟨(x, y), hne⟩ (hxy ⟨(x, y), hne⟩),
      fun hxy _ ↦ hxy ▸ (θ _).refl x⟩
  obtain ⟨p, hp⟩ := h J (fun p ↦ (θ p).Quotient) (Congruence.subdirectEmbeddingOfiInfEqBot hiInf)
    (Congruence.isSubdirect_subdirectEmbeddingOfiInfEqBot hiInf)
  rw [Congruence.subdirectEmbeddingOfiInfEqBot_toHom, Hom.proj_comp_pi] at hp
  have hbot : θ p = ⊥ := by rw [← (θ p).ker_quotMk, Congruence.ker_eq_bot_iff]; exact hp.1
  exact hbot ▸ hθS p

/-- In any simple `L`-structure `M`, the top congruence `⊤ : L.Congruence M` is a monolith. -/
theorem IsSimpleStructure.top_isMonolith {M : Type w} [L.Structure M]
    (h : IsSimpleStructure L M) : (⊤ : L.Congruence M).IsMonolith := by
  refine ⟨((Congruence.bot_ne_top_iff (L := L)).mpr h.nontrivial).symm, fun c hc ↦ ?_⟩
  rcases h.eq_bot_or_eq_top c with rfl | rfl
  · exact absurd rfl hc
  · exact le_rfl

/-- Over any first-order language `L`, every simple `L`-structure is subdirectly irreducible. -/
theorem IsSimpleStructure.isSubdirectlyIrreducible {M : Type w} [L.Structure M]
    (h : IsSimpleStructure L M) : IsSubdirectlyIrreducible L M :=
  isSubdirectlyIrreducible_iff_exists_monolith.mpr ⟨⊤, h.top_isMonolith⟩

/-- No binary direct product `M × N` of two nontrivial `L`-structures is subdirectly
irreducible. -/
theorem not_isSubdirectlyIrreducible_prod {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] [Nontrivial M] [Nontrivial N] :
    ¬ IsSubdirectlyIrreducible L (M × N) := by
  intro h
  have hinf := (isSubdirectlyIrreducible_iff.mp h).infIrred
  let c₁ : L.Congruence (M × N) := Congruence.ker (Hom.fst L M N)
  let c₂ : L.Congruence (M × N) := Congruence.ker (Hom.snd L M N)
  have hmeet : c₁ ⊓ c₂ = ⊥ := by
    rw [← Congruence.ker_prod, Hom.prod_fst_snd, Congruence.ker_eq_bot_iff]
    exact Function.injective_id
  rcases hinf.2 hmeet with hc₁ | hc₂
  · obtain ⟨y₁, y₂, hy⟩ := exists_pair_ne N
    obtain ⟨x₀, _, _⟩ := exists_pair_ne M
    have hrel : c₁ (x₀, y₁) (x₀, y₂) := (Congruence.ker_rel (Hom.fst L M N)).mpr rfl
    rw [hc₁, Congruence.bot_rel, Prod.mk.injEq] at hrel; exact hy hrel.2
  · obtain ⟨x₁, x₂, hx⟩ := exists_pair_ne M
    obtain ⟨y₀, _, _⟩ := exists_pair_ne N
    have hrel : c₂ (x₁, y₀) (x₂, y₀) := (Congruence.ker_rel (Hom.snd L M N)).mpr rfl
    rw [hc₂, Congruence.bot_rel, Prod.mk.injEq] at hrel; exact hx hrel.1

/-- Over any first-order language `L`, the quotient `c.Quotient` modulo `c : L.Congruence M` is
subdirectly irreducible if and only if `c` is completely meet-irreducible in `L.Congruence M`. -/
theorem Congruence.isSubdirectlyIrreducible_quotient_iff {M : Type w} [L.Structure M]
    {c : L.Congruence M} :
    IsSubdirectlyIrreducible L c.Quotient ↔ IsCompletelyMeetIrred c := by
  rw [isSubdirectlyIrreducible_iff, isCompletelyMeetIrred_iff, isCompletelyMeetIrred_iff]
  refine ⟨fun hq S hS ↦ ?_, fun hc T hT ↦ ?_⟩
  · let T : Set (L.Congruence c.Quotient) :=
      Set.range fun d : {d : L.Congruence M // d ∈ S} ↦
        c.correspondence ⟨d.val, hS ▸ sInf_le d.property⟩
    have hT : sInf T = ⊥ := by
      refine le_antisymm (fun q₁ q₂ hq₁₂ ↦ ?_) bot_le
      induction q₁ using Congruence.induction_on with | h x =>
      induction q₂ using Congruence.induction_on with | h y =>
      have hxy : (sInf S) x y := Congruence.sInf_rel.mpr fun d hd ↦ by
        have hcd : c ≤ d := hS ▸ sInf_le hd
        have hmem : c.correspondence ⟨d, hcd⟩ ∈ T := ⟨⟨d, hd⟩, rfl⟩
        exact (Congruence.quotCongruence_toQuotient hcd x y).mp
          (Congruence.sInf_rel.mp hq₁₂ (c.correspondence ⟨d, hcd⟩) hmem)
      exact Congruence.bot_rel.mpr (Congruence.toQuotient_eq_iff.mpr (hS ▸ hxy))
    obtain ⟨⟨d, hdS⟩, hd_bot⟩ := hq T hT
    have hdc : d = c := congrArg Subtype.val <|
      c.correspondence.injective (hd_bot.trans (c.correspondence_bot).symm)
    exact hdc ▸ hdS
  · let S : Set (L.Congruence M) := (fun η ↦ (c.correspondence.symm η : L.Congruence M)) '' T
    have hS : sInf S = c := by
      refine le_antisymm (fun x y hxy ↦ ?_) (le_sInf fun _ ⟨η, _, hEq⟩ ↦ hEq ▸
        (c.correspondence.symm η).property)
      have hq : (sInf T) (c.quotMk x) (c.quotMk y) := Congruence.sInf_rel.mpr fun η hη ↦
        Congruence.sInf_rel.mp hxy (η.comap c.quotMk) ⟨η, hη, rfl⟩
      rwa [hT, Congruence.bot_rel, Congruence.quotMk_eq_iff] at hq
    rcases hc S hS with ⟨η, hηT, hηc⟩
    have hη_bot : η = ⊥ := c.correspondence.symm.injective
      (Subtype.ext (hηc.trans (congrArg Subtype.val (c.correspondence_symm_bot)).symm))
    exact hη_bot ▸ hηT
end SubdirectCharacterizations

/-! ### Zorn Separation and Birkhoff's Subdirect Representation Theorem -/

namespace Congruence
section ZornSeparation
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Zorn separation in `L.Congruence M`: for any congruence `c₀ : L.Congruence M` and pair
`x, y : M` with `¬ c₀ x y`, there exists a congruence `c` maximal among congruences `d ≥ c₀`
satisfying `¬ d x y`. -/
theorem exists_maximal_ge_not_rel {c₀ : L.Congruence M} {x y : M} (hxy : ¬ c₀ x y) :
    ∃ c : L.Congruence M, Maximal (fun d : L.Congruence M ↦ c₀ ≤ d ∧ ¬ d x y) c := by
  refine zorn_le₀ {d : L.Congruence M | c₀ ≤ d ∧ ¬ d x y} fun C hCP hchain ↦ ?_
  by_cases hne : C.Nonempty
  · refine ⟨sSup C, ⟨let ⟨d₀, hd₀⟩ := hne; (hCP hd₀).1.trans (le_sSup hd₀), fun hsSup ↦ ?_⟩,
      fun _ hd ↦ le_sSup hd⟩
    obtain ⟨d, hdC, hdxy⟩ := (mem_sSup_of_directedOn hne hchain.directedOn).mp hsSup
    exact (hCP hdC).2 hdxy
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨c₀, ⟨le_rfl, hxy⟩, fun _ hd ↦ False.elim (Set.notMem_empty _ (hne ▸ hd))⟩

/-- A congruence maximal in `{d | c₀ ≤ d ∧ ¬ d x y}` is also maximal in `{d | ¬ d x y}`. -/
theorem maximal_not_rel_of_maximal_ge_not_rel {c₀ c : L.Congruence M} {x y : M}
    (hc : Maximal (fun d : L.Congruence M ↦ c₀ ≤ d ∧ ¬ d x y) c) :
    Maximal (fun d : L.Congruence M ↦ ¬ d x y) c :=
  ⟨hc.prop.2, fun _ hd hcd ↦ hc.le_of_ge ⟨hc.prop.1.trans hcd, hd⟩ hcd⟩

/-- For any distinct elements `x ≠ y` in `M`, there exists a congruence `c : L.Congruence M`
maximal among congruences excluding `(x, y)`. -/
theorem exists_maximal_not_rel {x y : M} (hxy : x ≠ y) :
    ∃ c : L.Congruence M, Maximal (fun d : L.Congruence M ↦ ¬ d x y) c := by
  have hbot : ¬ (⊥ : L.Congruence M) x y := by simpa only [bot_rel] using hxy
  obtain ⟨c, hc⟩ := exists_maximal_ge_not_rel hbot
  exact ⟨c, maximal_not_rel_of_maximal_ge_not_rel hc⟩

/-- Joining `principal x y` strictly enlarges any congruence `c` with `¬ c x y`. -/
theorem lt_sup_principal_of_not_rel {c : L.Congruence M} {x y : M} (hxy : ¬ c x y) :
    c < c ⊔ principal x y :=
  lt_of_le_of_ne le_sup_left fun hEq ↦ hxy (hEq ▸ le_def.mp le_sup_right (self_principal x y))

/-- If `c` is maximal among congruences excluding `(x, y)`, then every congruence `d > c` contains
`c ⊔ principal x y`. -/
theorem sup_principal_le_of_maximal_not_rel {c : L.Congruence M} {x y : M}
    (hc : Maximal (fun d : L.Congruence M ↦ ¬ d x y) c) {d : L.Congruence M} (hcd : c < d) :
    c ⊔ principal x y ≤ d :=
  sup_le hcd.le <| principal_le_iff.mpr <| by_contra fun hnot ↦ hcd.not_ge (hc.le_of_ge hnot hcd.le)

/-- If `c` is maximal among congruences excluding `(x, y)`, then the image of `c ⊔ principal x y`
under `c.correspondence` is the monolith of `c.Quotient`. -/
theorem isMonolith_correspondence_sup_principal_of_maximal_not_rel {c : L.Congruence M} {x y : M}
    (hc : Maximal (fun d : L.Congruence M ↦ ¬ d x y) c) :
    (c.correspondence ⟨c ⊔ principal x y, le_sup_left⟩).IsMonolith := by
  refine isMonolith_iff.mpr ⟨fun hbot ↦ ?_, fun η hη ↦ ?_⟩
  · have hEq := c.correspondence.injective (hbot.trans (c.correspondence_bot).symm)
    exact (lt_sup_principal_of_not_rel hc.prop).ne' (congrArg Subtype.val hEq)
  · let d := c.correspondence.symm η
    have hcd : c < d.val := lt_of_le_of_ne d.property fun hEq ↦ hη <| by
      have hd : d = ⟨c, le_rfl⟩ := Subtype.ext hEq.symm
      simpa only [d, OrderIso.apply_symm_apply, correspondence_bot] using
        congrArg c.correspondence hd
    have hle : (⟨c ⊔ principal x y, le_sup_left⟩ : {e : L.Congruence M // c ≤ e}) ≤ d :=
      Subtype.mk_le_mk.mpr (sup_principal_le_of_maximal_not_rel hc hcd)
    simpa only [d, OrderIso.apply_symm_apply] using c.correspondence.monotone hle

/-- Every congruence `c` maximal among congruences excluding `(x, y)` is completely
meet-irreducible in `L.Congruence M`. -/
theorem isCompletelyMeetIrred_of_maximal_not_rel {c : L.Congruence M} {x y : M}
    (hc : Maximal (fun d : L.Congruence M ↦ ¬ d x y) c) : IsCompletelyMeetIrred c :=
  isCompletelyMeetIrred_iff_lt_sInf.mpr <|
    (lt_sup_principal_of_not_rel hc.prop).trans_le
      (le_sInf fun _ hd ↦ sup_principal_le_of_maximal_not_rel hc hd)

/-- Every congruence `c` maximal in `{d | c₀ ≤ d ∧ ¬ d x y}` is completely meet-irreducible in
`L.Congruence M`. -/
theorem isCompletelyMeetIrred_of_maximal_ge_not_rel {c₀ c : L.Congruence M} {x y : M}
    (hc : Maximal (fun d : L.Congruence M ↦ c₀ ≤ d ∧ ¬ d x y) c) : IsCompletelyMeetIrred c :=
  isCompletelyMeetIrred_of_maximal_not_rel (maximal_not_rel_of_maximal_ge_not_rel hc)

/-- If `c` is maximal among congruences excluding `(x, y)`, then the quotient `c.Quotient` is
subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_quotient_of_maximal_not_rel {c : L.Congruence M} {x y : M}
    (hc : Maximal (fun d : L.Congruence M ↦ ¬ d x y) c) :
    IsSubdirectlyIrreducible L c.Quotient :=
  isSubdirectlyIrreducible_quotient_iff.mpr (isCompletelyMeetIrred_of_maximal_not_rel hc)

/-- If `c` is maximal in `{d | c₀ ≤ d ∧ ¬ d x y}`, then the quotient `c.Quotient` is subdirectly
irreducible. -/
theorem isSubdirectlyIrreducible_quotient_of_maximal_ge_not_rel {c₀ c : L.Congruence M} {x y : M}
    (hc : Maximal (fun d : L.Congruence M ↦ c₀ ≤ d ∧ ¬ d x y) c) :
    IsSubdirectlyIrreducible L c.Quotient :=
  isSubdirectlyIrreducible_quotient_iff.mpr (isCompletelyMeetIrred_of_maximal_ge_not_rel hc)

/-- Every congruence `c₀ : L.Congruence M` equals the infimum of all completely meet-irreducible
congruences above `c₀`. -/
theorem eq_sInf_isCompletelyMeetIrred (c₀ : L.Congruence M) :
    c₀ = sInf {c : L.Congruence M | c₀ ≤ c ∧ IsCompletelyMeetIrred c} := by
  refine le_antisymm (le_sInf fun _ hc ↦ hc.1) fun x y hxy ↦ by_contra fun hnot ↦ ?_
  obtain ⟨c, hc⟩ := exists_maximal_ge_not_rel hnot
  exact hc.prop.2 (sInf_rel.mp hxy c ⟨hc.prop.1, isCompletelyMeetIrred_of_maximal_ge_not_rel hc⟩)

/-- The infimum of all completely meet-irreducible congruences on `M` equals `⊥`. -/
theorem sInf_isCompletelyMeetIrred_eq_bot :
    sInf {c : L.Congruence M | IsCompletelyMeetIrred c} = (⊥ : L.Congruence M) := by
  simpa only [bot_le, true_and, eq_comm] using eq_sInf_isCompletelyMeetIrred (⊥ : L.Congruence M)

/-- Every quotient `c.Quotient` preserves all term identities `t₁ ≈ t₂` satisfied by `M`. -/
theorem quotient_realize_term_eq_of_forall {α : Type*} {t₁ t₂ : L.Term α}
    (ht : ∀ v : α → M, t₁.realize v = t₂.realize v) (c : L.Congruence M)
    (u : α → c.Quotient) : t₁.realize u = t₂.realize u := by
  choose v hv using fun a ↦ c.quotMk_surjective (u a)
  have hu : u = c.quotMk ∘ v := funext fun a ↦ (hv a).symm
  rw [hu, c.realize_term_quotMk, c.realize_term_quotMk, ht v]
end ZornSeparation
end Congruence
section BirkhoffRepresentation
variable {L : Language.{u, v}}

/-- Index type `{c : L.Congruence M // IsCompletelyMeetIrred c}` of completely meet-irreducible
congruences on `M` appearing in Birkhoff's subdirect representation. -/
def BirkhoffIdx (L : Language.{u, v}) (M : Type w) [L.Structure M] : Type w :=
  {c : L.Congruence M // IsCompletelyMeetIrred c}

/-- Definitional equality for `BirkhoffIdx`. -/
theorem BirkhoffIdx_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    BirkhoffIdx L M = {c : L.Congruence M // IsCompletelyMeetIrred c} := rfl

/-- The indexed infimum over `i : BirkhoffIdx L M` of the underlying congruences `i.1` is `⊥`. -/
theorem iInf_birkhoffIdx_eq_bot {M : Type w} [L.Structure M] :
    (⨅ i : BirkhoffIdx L M, i.val) = (⊥ : L.Congruence M) := by
  ext x y
  rw [Congruence.iInf_rel, ← Congruence.sInf_isCompletelyMeetIrred_eq_bot, Congruence.sInf_rel]
  exact ⟨fun h c hc ↦ h ⟨c, hc⟩, fun h i ↦ h i.val i.property⟩

/-- Canonical Birkhoff subdirect `L`-embedding `M ↪[L] ∀ i : BirkhoffIdx L M, i.1.Quotient` sending
`m` at coordinate `i` to its equivalence class `i.1.quotMk m`. -/
def birkhoffSubdirectEmbedding (L : Language.{u, v}) [L.IsAlgebraic] (M : Type w) [L.Structure M] :
    M ↪[L] ∀ i : BirkhoffIdx L M, i.val.Quotient :=
  Congruence.subdirectEmbeddingOfiInfEqBot (iInf_birkhoffIdx_eq_bot (L := L) (M := M))

/-- Definitional equality for `birkhoffSubdirectEmbedding`. -/
theorem birkhoffSubdirectEmbedding_def (L : Language.{u, v}) [L.IsAlgebraic] (M : Type w)
    [L.Structure M] :
    birkhoffSubdirectEmbedding L M =
      Congruence.subdirectEmbeddingOfiInfEqBot (iInf_birkhoffIdx_eq_bot (L := L) (M := M)) := rfl

/-- Coordinate `i` of `birkhoffSubdirectEmbedding L M m` is `i.1.quotMk m`. -/
@[simp, grind =] theorem birkhoffSubdirectEmbedding_apply [L.IsAlgebraic] {M : Type w}
    [L.Structure M] (m : M) (i : BirkhoffIdx L M) :
    birkhoffSubdirectEmbedding L M m i = i.val.quotMk m := rfl

/-- The underlying `L`-homomorphism of `birkhoffSubdirectEmbedding L M` is
`Hom.pi fun i ↦ i.1.quotMk`. -/
@[simp] theorem birkhoffSubdirectEmbedding_toHom [L.IsAlgebraic] (M : Type w) [L.Structure M] :
    (birkhoffSubdirectEmbedding L M).toHom = Hom.pi fun i : BirkhoffIdx L M ↦ i.val.quotMk :=
  Congruence.subdirectEmbeddingOfiInfEqBot_toHom _

/-- Birkhoff's canonical embedding `birkhoffSubdirectEmbedding L M` is a subdirect embedding. -/
theorem birkhoffSubdirectEmbedding_isSubdirect [L.IsAlgebraic] (M : Type w) [L.Structure M] :
    (birkhoffSubdirectEmbedding L M).IsSubdirect :=
  Congruence.isSubdirect_subdirectEmbeddingOfiInfEqBot _

/-- Every factor `i.1.Quotient` (`i : BirkhoffIdx L M`) in Birkhoff's subdirect representation is
subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_birkhoffQuotient {M : Type w} [L.Structure M]
    (i : BirkhoffIdx L M) : IsSubdirectlyIrreducible L i.val.Quotient :=
  Congruence.isSubdirectlyIrreducible_quotient_iff.mpr i.property

/-- Every Birkhoff quotient factor `i.1.Quotient` preserves all term identities `t₁ ≈ t₂` holding
in `M`. -/
theorem birkhoffQuotient_realize_term_eq_of_forall {M : Type w} [L.Structure M] {α : Type*}
    {t₁ t₂ : L.Term α} (ht : ∀ v : α → M, t₁.realize v = t₂.realize v)
    (i : BirkhoffIdx L M) (u : α → i.val.Quotient) : t₁.realize u = t₂.realize u :=
  Congruence.quotient_realize_term_eq_of_forall ht i.val u

/-- **Birkhoff's Subdirect Representation Theorem**: in an algebraic language `L`, every
`L`-structure `M` embeds subdirectly via `m ↦ (c i).quotMk m` into an indexed product of
subdirectly irreducible quotient structures `(c i).Quotient` in the same carrier universe. -/
theorem exists_subdirect_representation (L : Language.{u, v}) [L.IsAlgebraic] (M : Type w)
    [L.Structure M] :
    ∃ (ι : Type w) (c : ι → L.Congruence M) (e : M ↪[L] ∀ i, (c i).Quotient),
      (∀ i, IsSubdirectlyIrreducible L (c i).Quotient) ∧
      e.IsSubdirect ∧
      ∀ (m : M) (i : ι), e m i = (c i).quotMk m :=
  ⟨BirkhoffIdx L M, Subtype.val, birkhoffSubdirectEmbedding L M,
    isSubdirectlyIrreducible_birkhoffQuotient, birkhoffSubdirectEmbedding_isSubdirect M,
    birkhoffSubdirectEmbedding_apply⟩

/-- In an algebraic language, an `L`-structure `M` in universe `w` is subdirectly irreducible if
and only if for every subdirect embedding `e : M ↪[L] ∀ i, N i` in universe `w`, `M` is
`L`-isomorphic to at least one factor `N i`. -/
theorem isSubdirectlyIrreducible_iff_forall_isSubdirect_equiv [L.IsAlgebraic] (M : Type w)
    [L.Structure M] :
    IsSubdirectlyIrreducible L M ↔
      ∀ (ι : Type w) (N : ι → Type w) [∀ i, L.Structure (N i)] (e : M ↪[L] ∀ i, N i),
        e.IsSubdirect → ∃ i : ι, Nonempty (M ≃[L] N i) := by
  refine ⟨fun hM _ _ _ _ he ↦ hM.exists_equiv_of_isSubdirect he, fun h ↦ ?_⟩
  obtain ⟨i, ⟨φ⟩⟩ := h (BirkhoffIdx L M) (fun i ↦ i.val.Quotient) (birkhoffSubdirectEmbedding L M)
    (birkhoffSubdirectEmbedding_isSubdirect M)
  exact φ.isSubdirectlyIrreducible_iff.mpr (isSubdirectlyIrreducible_birkhoffQuotient i)

/-- **Characterizations of subdirect irreducibility** in an algebraic language `L`: the following
are equivalent for any `L`-structure `M` in universe `w`:
1. `M` is subdirectly irreducible (`⊥ : L.Congruence M` is completely meet-irreducible);
2. `M` is nontrivial and possesses a monolith congruence `μ : L.Congruence M`;
3. every subdirect embedding `e : M ↪[L] ∀ i, N i` in universe `w` admits a coordinate `i` whose
   projection `(Hom.proj L N i).comp e.toHom` is bijective;
4. every subdirect embedding `e : M ↪[L] ∀ i, N i` in universe `w` admits a coordinate `i` with
   `Nonempty (M ≃[L] N i)`. -/
theorem isSubdirectlyIrreducible_tfae [L.IsAlgebraic] (M : Type w) [L.Structure M] :
    List.TFAE
      [IsSubdirectlyIrreducible L M,
       Nontrivial M ∧ ∃ μ : L.Congruence M, μ.IsMonolith,
       ∀ (ι : Type w) (N : ι → Type w) [∀ i, L.Structure (N i)] (e : M ↪[L] ∀ i, N i),
         e.IsSubdirect → ∃ i : ι, Function.Bijective ((Hom.proj L N i).comp e.toHom),
       ∀ (ι : Type w) (N : ι → Type w) [∀ i, L.Structure (N i)] (e : M ↪[L] ∀ i, N i),
         e.IsSubdirect → ∃ i : ι, Nonempty (M ≃[L] N i)] := by
  tfae_have 1 ↔ 2 := isSubdirectlyIrreducible_iff_nontrivial_and_exists_monolith
  tfae_have 1 ↔ 3 := isSubdirectlyIrreducible_iff_forall_isSubdirect_bijective M
  tfae_have 1 ↔ 4 := isSubdirectlyIrreducible_iff_forall_isSubdirect_equiv M
  tfae_finish
end BirkhoffRepresentation

/-! ### Concrete Ring Witnesses on `ZMod 2`, `ZMod 4`, and `ZMod 6` -/

section RingWitnesses

/-- Local `CompatibleRing` instance equipping `ZMod n` with its canonical `Language.ring`-structure
while preserving the product `Language.ring`-structure on binary products such as
`ZMod 2 × ZMod 3`. -/
@[instance_reducible]
local instance instCompatibleRingZMod (n : ℕ) : Ring.CompatibleRing (ZMod n) :=
  Ring.compatibleRingOfRing (ZMod n)

private lemma ring_congruence_sub_zero_iff {R : Type*} [Ring R] [Ring.CompatibleRing R]
    (c : Language.ring.Congruence R) {x y : R} :
    c x y ↔ c (x - y) 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadd := c.fun_equiv Ring.addFunc (x := ![x, -y]) (y := ![y, -y]) fun i ↦ by
      fin_cases i
      · exact h
      · exact c.refl (-y)
    simpa [sub_eq_add_neg] using hadd
  · have hadd := c.fun_equiv Ring.addFunc (x := ![x - y, y]) (y := ![0, y]) fun i ↦ by
      fin_cases i
      · exact h
      · exact c.refl y
    simpa using hadd

private lemma ring_congruence_mul_zero {R : Type*} [Ring R] [Ring.CompatibleRing R]
    (c : Language.ring.Congruence R) {r u : R} (hu : c u 0) :
    c (r * u) 0 := by
  have hmul := c.fun_equiv Ring.mulFunc (x := ![r, u]) (y := ![r, 0]) fun i ↦ by
    fin_cases i
    · exact c.refl r
    · exact hu
  simpa using hmul

private lemma ring_congruence_eq_top_of_one_zero {R : Type*} [Ring R] [Ring.CompatibleRing R]
    (c : Language.ring.Congruence R) (h10 : c 1 0) : c = ⊤ :=
  Congruence.ext fun a b ↦ by
    simp only [Congruence.top_rel, iff_true]
    rw [ring_congruence_sub_zero_iff]
    simpa only [mul_one] using ring_congruence_mul_zero c (r := a - b) h10

private lemma zmod4_nontrivial : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩

private lemma zmod6_nontrivial : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩

/-- Over `Language.ring`, the two-element ring `ZMod 2` is simple. -/
theorem zmod2_isSimpleStructure : IsSimpleStructure Language.ring (ZMod 2) := by
  refine ⟨inferInstance, fun c ↦ ?_⟩
  by_cases h10 : c 1 0
  · exact .inr (ring_congruence_eq_top_of_one_zero c h10)
  · refine .inl (Congruence.ext fun x y ↦ ?_)
    rw [Congruence.bot_rel]
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ c.refl x⟩
    have hsub : c (x - y) 0 := (ring_congruence_sub_zero_iff c).mp hxy
    match hdiff : x - y with
    | 0 => exact sub_eq_zero.mp hdiff
    | 1 => exact absurd (hdiff ▸ hsub) h10

/-- Over `Language.ring`, the two-element ring `ZMod 2` is subdirectly irreducible. -/
theorem zmod2_isSubdirectlyIrreducible : IsSubdirectlyIrreducible Language.ring (ZMod 2) :=
  zmod2_isSimpleStructure.isSubdirectlyIrreducible

/-- Reduction-modulo-`2` congruence on `ZMod 4` over `Language.ring`, defined as the kernel of
`ZMod.castHom (2 ∣ 4) (ZMod 2)`. -/
def zmod4Mod2Congruence : Language.ring.Congruence (ZMod 4) :=
  Congruence.ker
    { toFun := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
      map_fun' := fun {_} f _ ↦ by cases f <;> simp
      map_rel' := fun {_} r ↦ Empty.elim r }

/-- Definitional equality for `zmod4Mod2Congruence`. -/
theorem zmod4Mod2Congruence_def :
    zmod4Mod2Congruence =
      Congruence.ker
        { toFun := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
          map_fun' := fun {_} f _ ↦ by cases f <;> simp
          map_rel' := fun {_} r ↦ Empty.elim r } := rfl

/-- Two elements of `ZMod 4` are related by `zmod4Mod2Congruence` iff their images in `ZMod 2`
coincide. -/
@[simp, grind =] theorem zmod4Mod2Congruence_rel (x y : ZMod 4) :
    zmod4Mod2Congruence x y ↔
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y := Iff.rfl

/-- `zmod4Mod2Congruence` is strictly larger than `⊥` on `ZMod 4` (witnessed by `2` and `0`). -/
theorem zmod4Mod2Congruence_ne_bot : zmod4Mod2Congruence ≠ ⊥ := by
  intro h
  have h20 : zmod4Mod2Congruence 2 0 := by rw [zmod4Mod2Congruence_rel]; decide
  rw [h, Congruence.bot_rel] at h20; revert h20; decide

/-- `zmod4Mod2Congruence` is strictly smaller than `⊤` on `ZMod 4` (witnessed by `1` and `0`). -/
theorem zmod4Mod2Congruence_ne_top : zmod4Mod2Congruence ≠ ⊤ := by
  intro h
  have h10 : ¬ zmod4Mod2Congruence 1 0 := by rw [zmod4Mod2Congruence_rel]; decide
  exact h10 (h ▸ Congruence.top_rel 1 0)

/-- The congruence modulo `2` (`zmod4Mod2Congruence`) is the monolith of `ZMod 4` over
`Language.ring`. -/
theorem zmod4Mod2Congruence_isMonolith : zmod4Mod2Congruence.IsMonolith := by
  refine ⟨zmod4Mod2Congruence_ne_bot, fun c hc ↦ ?_⟩
  have hex : ∃ u : ZMod 4, u ≠ 0 ∧ c u 0 := by
    by_contra hno; push Not at hno; apply hc; ext a b; rw [Congruence.bot_rel]
    exact ⟨fun hab ↦ sub_eq_zero.mp (by_contra fun hsub ↦
      hno (a - b) hsub ((ring_congruence_sub_zero_iff c).mp hab)), fun hab ↦ hab ▸ c.refl a⟩
  obtain ⟨u, hu0, hcu⟩ := hex
  have hc20 : c 2 0 := by
    match u with
    | 0 => exact absurd rfl hu0
    | 1 => simpa only [mul_one] using ring_congruence_mul_zero c (r := 2) hcu
    | 2 => exact hcu
    | 3 =>
      have h := ring_congruence_mul_zero c (r := 2) hcu
      have h23 : (2 * 3 : ZMod 4) = 2 := by decide
      rwa [h23] at h
  intro x y hxy
  rw [ring_congruence_sub_zero_iff]
  have hcast : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]; exact (zmod4Mod2Congruence_rel x y).mp hxy
  match hdiff : x - y with
  | 0 => exact c.refl 0
  | 1 => rw [hdiff] at hcast; exact absurd hcast (by decide)
  | 2 => exact hc20
  | 3 => rw [hdiff] at hcast; exact absurd hcast (by decide)

/-- `zmod4Mod2Congruence` is the unique proper nontrivial congruence on `ZMod 4` over
`Language.ring`. -/
theorem eq_zmod4Mod2Congruence_of_ne_bot_of_ne_top {c : Language.ring.Congruence (ZMod 4)}
    (hbot : c ≠ ⊥) (htop : c ≠ ⊤) : c = zmod4Mod2Congruence := by
  refine le_antisymm (fun x y hxy ↦ ?_) (zmod4Mod2Congruence_isMonolith.le_of_ne_bot hbot)
  have hsub : c (x - y) 0 := (ring_congruence_sub_zero_iff c).mp hxy
  have hc10 : ¬ c 1 0 := fun h10 ↦ htop (ring_congruence_eq_top_of_one_zero c h10)
  rw [zmod4Mod2Congruence_rel, ← sub_eq_zero, ← map_sub]
  match u : x - y with
  | 0 => decide
  | 1 => exact absurd (u ▸ hsub) hc10
  | 2 => decide
  | 3 =>
    have hneg : (3 : ZMod 4) = -1 := by decide
    have h3 : c (-1) 0 := hneg ▸ u ▸ hsub
    have h1 := ring_congruence_mul_zero c (r := -1) h3
    have hneg1 : ((-1) * (-1) : ZMod 4) = 1 := by decide
    exact absurd (hneg1 ▸ h1) hc10

/-- Over `Language.ring`, `ZMod 4` is subdirectly irreducible. -/
theorem zmod4_isSubdirectlyIrreducible : IsSubdirectlyIrreducible Language.ring (ZMod 4) :=
  isSubdirectlyIrreducible_iff_exists_monolith.mpr
    ⟨zmod4Mod2Congruence, zmod4Mod2Congruence_isMonolith⟩

/-- Over `Language.ring`, `ZMod 4` is not simple (so subdirect irreducibility is strictly weaker
than simplicity). -/
theorem not_zmod4_isSimpleStructure : ¬ IsSimpleStructure Language.ring (ZMod 4) := fun h ↦
  (h.eq_bot_or_eq_top zmod4Mod2Congruence).elim zmod4Mod2Congruence_ne_bot
    zmod4Mod2Congruence_ne_top

/-- On `ZMod 4`, the top congruence `⊤` is not a monolith. -/
theorem not_top_isMonolith_zmod4 : ¬ (⊤ : Language.ring.Congruence (ZMod 4)).IsMonolith :=
  fun h ↦ zmod4Mod2Congruence_ne_top (top_unique (h.le_of_ne_bot zmod4Mod2Congruence_ne_bot))

/-- Chinese Remainder `Language.ring`-isomorphism `ZMod 6 ≃[Language.ring] ZMod 2 × ZMod 3`. -/
def zmod6RingEquivProd : ZMod 6 ≃[Language.ring] ZMod 2 × ZMod 3 where
  toEquiv := (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toEquiv
  map_fun' {_} f x := by
    let e := ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)
    cases f
    · exact (e.map_add (x 0) (x 1)).trans rfl
    · exact (e.map_mul (x 0) (x 1)).trans rfl
    · exact (e.map_neg (x 0)).trans rfl
    · exact e.map_zero.trans rfl
    · exact e.map_one.trans rfl
  map_rel' {_} r := Empty.elim r

/-- Definitional equality for the underlying equivalence of `zmod6RingEquivProd`. -/
theorem zmod6RingEquivProd_def :
    zmod6RingEquivProd.toEquiv =
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toEquiv := rfl

/-- Forward action of `zmod6RingEquivProd` via `ZMod.chineseRemainder`. -/
@[simp] theorem zmod6RingEquivProd_apply (x : ZMod 6) :
    zmod6RingEquivProd x = ZMod.chineseRemainder (by decide : Nat.Coprime 2 3) x := rfl

/-- Inverse action of `zmod6RingEquivProd` via `(ZMod.chineseRemainder _).symm`. -/
@[simp] theorem zmod6RingEquivProd_symm_apply (p : ZMod 2 × ZMod 3) :
    zmod6RingEquivProd.symm p =
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm p := rfl

/-- Over `Language.ring`, `ZMod 6` is not subdirectly irreducible because
`ZMod 6 ≃[Language.ring] ZMod 2 × ZMod 3` decomposes as a product of two nontrivial structures. -/
theorem not_zmod6_isSubdirectlyIrreducible :
    ¬ IsSubdirectlyIrreducible Language.ring (ZMod 6) := by
  rw [zmod6RingEquivProd.isSubdirectlyIrreducible_iff]
  exact not_isSubdirectlyIrreducible_prod

/-- Non-vacuity witness: there exists a nontrivial `Language.ring`-structure (`ZMod 2`) that is
simple. -/
theorem exists_isSimpleStructure :
    ∃ (M : Type) (_ : Language.ring.Structure M),
      Nontrivial M ∧ IsSimpleStructure Language.ring M :=
  ⟨ZMod 2, inferInstance, inferInstance, zmod2_isSimpleStructure⟩

/-- Non-tautology witness: there exists a nontrivial `Language.ring`-structure (`ZMod 4`) that is
not simple. -/
theorem exists_not_isSimpleStructure :
    ∃ (M : Type) (_ : Language.ring.Structure M),
      Nontrivial M ∧ ¬ IsSimpleStructure Language.ring M :=
  ⟨ZMod 4, inferInstance, zmod4_nontrivial, not_zmod4_isSimpleStructure⟩

/-- Non-vacuity witness: on the nontrivial ring `ZMod 4`, there exists a proper monolith
congruence `⊥ < μ < ⊤`. -/
theorem Congruence.exists_isMonolith :
    ∃ (M : Type) (_ : Language.ring.Structure M) (μ : Language.ring.Congruence M),
      Nontrivial M ∧ μ ≠ ⊤ ∧ μ.IsMonolith :=
  ⟨ZMod 4, inferInstance, zmod4Mod2Congruence, zmod4_nontrivial,
    zmod4Mod2Congruence_ne_top, zmod4Mod2Congruence_isMonolith⟩

/-- Non-tautology witness: on the nontrivial ring `ZMod 4`, there exists a nonzero congruence
(`⊤ ≠ ⊥`) that is not a monolith. -/
theorem Congruence.exists_not_isMonolith :
    ∃ (M : Type) (_ : Language.ring.Structure M) (c : Language.ring.Congruence M),
      Nontrivial M ∧ c ≠ ⊥ ∧ ¬ c.IsMonolith :=
  ⟨ZMod 4, inferInstance, ⊤, zmod4_nontrivial,
    ((Congruence.bot_ne_top_iff (L := Language.ring)).mpr zmod4_nontrivial).symm,
    not_top_isMonolith_zmod4⟩

/-- Non-vacuity witness: there exists a nontrivial non-simple `Language.ring`-structure (`ZMod 4`)
that is subdirectly irreducible. -/
theorem exists_isSubdirectlyIrreducible :
    ∃ (M : Type) (_ : Language.ring.Structure M),
      Nontrivial M ∧ ¬ IsSimpleStructure Language.ring M ∧
        IsSubdirectlyIrreducible Language.ring M :=
  ⟨ZMod 4, inferInstance, zmod4_nontrivial, not_zmod4_isSimpleStructure,
    zmod4_isSubdirectlyIrreducible⟩

/-- Non-tautology witness: there exists a nontrivial `Language.ring`-structure (`ZMod 6`) that is
not subdirectly irreducible. -/
theorem exists_not_isSubdirectlyIrreducible :
    ∃ (M : Type) (_ : Language.ring.Structure M),
      Nontrivial M ∧ ¬ IsSubdirectlyIrreducible Language.ring M :=
  ⟨ZMod 6, inferInstance, zmod6_nontrivial, not_zmod6_isSubdirectlyIrreducible⟩

/-- Non-vacuity witness: over `Language.ring` and the nontrivial index type `Bool`, there exists a
subdirect embedding between nontrivial structures. -/
theorem Embedding.exists_isSubdirect :
    ∃ (e : ZMod 2 ↪[Language.ring] (Bool → ZMod 2)), e.IsSubdirect :=
  ⟨Embedding.piDiag Language.ring Bool (ZMod 2),
    Embedding.isSubdirect_piDiag Language.ring Bool (ZMod 2)⟩

/-- Non-tautology witness: over `Language.ring` and the nontrivial index type `Bool`, the diagonal
embedding `ZMod 2 ↪[Language.ring] (Bool → ZMod 2 × ZMod 2)` is an `L`-embedding between nontrivial
structures that is not subdirect. -/
theorem Embedding.exists_not_isSubdirect :
    ∃ (e : ZMod 2 ↪[Language.ring] (Bool → ZMod 2 × ZMod 2)), ¬ e.IsSubdirect := by
  refine ⟨(Embedding.piDiag Language.ring Bool (ZMod 2 × ZMod 2)).comp
    (Embedding.diag Language.ring (ZMod 2)), fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.surjective_eval true ((1 : ZMod 2), (0 : ZMod 2))
  simp only [Embedding.comp_apply, Embedding.piDiag_apply, Embedding.diag_apply,
    Prod.mk.injEq] at hx
  have h10 : (1 : ZMod 2) = 0 := hx.1.symm.trans hx.2
  revert h10; decide

end RingWitnesses

end FirstOrder.Language
