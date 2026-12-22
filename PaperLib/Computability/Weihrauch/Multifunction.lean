module

public import Mathlib.Data.PFun

/-!
# Partial Multi-Functions, Relational Operations, and Strengthening

This module develops partial multi-functions $f : \subseteq X \rightrightarrows Y$, represented by
their output-set map `X → Set Y`, as the set-theoretic carrier of computational problems in
Weihrauch reducibility. We establish domains, totality, injectivity, single-valuedness, canonical
embeddings of total and partial functions, relational composition, binary products, finite and
infinite parallelizations, and the problem-strengthening preorder `Weihrauch.Multifunction.Solves`
together with monotonicity under all four operations.

## Main declarations

- `Weihrauch.Multifunction`, `Weihrauch.Multifunction.instNontrivial`: partial multi-function
  `f : ⊆ X ⇉ Y` sending `x : X` to `f x : Set Y`, together with nontriviality on nonempty carriers.
- `Weihrauch.Multifunction.dom`, `Weihrauch.Multifunction.IsTotal`,
  `Weihrauch.Multifunction.IsInjective`, `Weihrauch.Multifunction.IsSingleValued`: domain and
  structural predicates on partial multi-functions.
- `Weihrauch.Multifunction.ofFun`, `Weihrauch.Multifunction.ofPartialFun`,
  `Weihrauch.Multifunction.ofPFun`, `Weihrauch.Multifunction.id`: constructors from total maps,
  domain-restricted maps, and `PFun`.
- `Weihrauch.Multifunction.comp`, `Weihrauch.Multifunction.prod`,
  `Weihrauch.Multifunction.coprod`, `Weihrauch.Multifunction.finParallel`,
  `Weihrauch.Multifunction.infParallel`: relational composition (with inner-image domain guard),
  Cartesian product, binary coproduct $f \sqcup h$, finite parallelization $f^*$, and countable
  parallelization $\widehat{f}$.
- `Weihrauch.Multifunction.Solves`: problem strengthening (`P₂.dom ⊆ P₁.dom` and
  `∀ x ∈ P₂.dom, P₁ x ⊆ P₂ x`), with reflexivity, transitivity, and monotonicity under `comp`,
  `prod`, `coprod`, `finParallel`, and `infParallel`.

## References

* Andrej Bauer, *Instance reducibility and Weihrauch degrees*, arXiv:2106.01734 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Weihrauch

/-- A partial multi-function $f : \subseteq X \rightrightarrows Y$, sending each $x \in X$ to the
set $f(x) \subseteq Y$ of acceptable outputs. -/
structure Multifunction (X Y : Type*) where
  /-- Set of valid outputs in $Y$ for each input $x \in X$. -/
  toFun : X → Set Y

namespace Multifunction

section Core

variable {X Y : Type*}

/-- Coercion of a partial multi-function to its underlying output-set map `X → Set Y`. -/
instance instCoeFun : CoeFun (Multifunction X Y) (fun _ ↦ X → Set Y) :=
  ⟨Multifunction.toFun⟩

/-- Evaluating `Multifunction.mk toFun` at `x` returns `toFun x`. -/
@[simp]
lemma coe_mk (toFun : X → Set Y) (x : X) : (Multifunction.mk toFun) x = toFun x :=
  rfl

/-- Two partial multi-functions are equal when they assign equal output sets to every input. -/
theorem ext_set {f g : Multifunction X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

/-- Pointwise membership extensionality for partial multi-functions. -/
@[ext]
theorem ext {f g : Multifunction X Y} (h : ∀ x y, y ∈ f x ↔ y ∈ g x) : f = g :=
  ext_set fun x ↦ Set.ext (h x)

/-- The domain $\mathrm{dom}(f) = \{x \in X \mid f(x) \neq \emptyset\}$ of a partial
multi-function $f$. -/
def dom (f : Multifunction X Y) : Set X :=
  {x : X | (f x).Nonempty}

/-- Definitional unfolding of `f.dom`. -/
lemma dom_def (f : Multifunction X Y) : f.dom = {x : X | (f x).Nonempty} :=
  rfl

/-- Membership in `f.dom` is equivalent to nonemptiness of `f x`. -/
@[simp, grind =]
lemma mem_dom_iff (f : Multifunction X Y) {x : X} : x ∈ f.dom ↔ (f x).Nonempty :=
  Iff.rfl

/-- A partial multi-function $f$ is total if $f(x)$ is nonempty for every $x \in X$. -/
def IsTotal (f : Multifunction X Y) : Prop :=
  ∀ x : X, (f x).Nonempty

/-- Definitional unfolding of `f.IsTotal`. -/
lemma isTotal_def (f : Multifunction X Y) : f.IsTotal = ∀ x : X, (f x).Nonempty :=
  rfl

/-- Characterization of totality `f.IsTotal` via pointwise nonemptiness of `f x`. -/
@[simp, grind =]
lemma isTotal_iff (f : Multifunction X Y) : f.IsTotal ↔ ∀ x : X, (f x).Nonempty :=
  Iff.rfl

/-- A partial multi-function is total if and only if its domain is all of `X`. -/
theorem isTotal_iff_dom_eq_univ (f : Multifunction X Y) : f.IsTotal ↔ f.dom = Set.univ := by
  simp [Set.eq_univ_iff_forall]

/-- A partial multi-function $f$ is injective on its domain if distinct domain elements have
disjoint output sets. -/
def IsInjective (f : Multifunction X Y) : Prop :=
  ∀ x ∈ f.dom, ∀ y ∈ f.dom, x ≠ y → Disjoint (f x) (f y)

/-- Definitional unfolding of `f.IsInjective`. -/
lemma isInjective_def (f : Multifunction X Y) :
    f.IsInjective = (∀ x ∈ f.dom, ∀ y ∈ f.dom, x ≠ y → Disjoint (f x) (f y)) :=
  rfl

/-- Characterization of injectivity `f.IsInjective` via disjointness of output sets on `f.dom`. -/
@[grind =]
lemma isInjective_iff (f : Multifunction X Y) :
    f.IsInjective ↔ ∀ x ∈ f.dom, ∀ y ∈ f.dom, x ≠ y → Disjoint (f x) (f y) :=
  Iff.rfl

/-- A partial multi-function $f$ is single-valued if each $f(x)$ contains at most one element. -/
def IsSingleValued (f : Multifunction X Y) : Prop :=
  ∀ x : X, ∀ y₁ ∈ f x, ∀ y₂ ∈ f x, y₁ = y₂

/-- Definitional unfolding of `f.IsSingleValued`. -/
lemma isSingleValued_def (f : Multifunction X Y) :
    f.IsSingleValued = ∀ x : X, ∀ y₁ ∈ f x, ∀ y₂ ∈ f x, y₁ = y₂ :=
  rfl

/-- Characterization of single-valuedness `f.IsSingleValued`. -/
@[grind =]
lemma isSingleValued_iff (f : Multifunction X Y) :
    f.IsSingleValued ↔ ∀ x : X, ∀ y₁ ∈ f x, ∀ y₂ ∈ f x, y₁ = y₂ :=
  Iff.rfl

/-- Single-valuedness of $f$ is equivalent to each output set $f(x)$ being a subsingleton. -/
theorem isSingleValued_iff_subsingleton (f : Multifunction X Y) :
    f.IsSingleValued ↔ ∀ x, (f x).Subsingleton :=
  Iff.rfl

end Core

section Constructors

variable {X Y : Type*}

/-- Total single-valued multi-function $x \mapsto \{g(x)\}$ induced by a function $g : X \to Y$. -/
def ofFun (g : X → Y) : Multifunction X Y :=
  ⟨fun x ↦ {g x}⟩

/-- Definitional unfolding of `ofFun g`. -/
lemma ofFun_def (g : X → Y) : ofFun g = ⟨fun x ↦ {g x}⟩ :=
  rfl

/-- Evaluation of `ofFun g` at `x` returns the singleton `{g x}`. -/
@[simp, grind =]
lemma ofFun_apply (g : X → Y) (x : X) : ofFun g x = {g x} :=
  rfl

/-- Membership characterization for `ofFun g x`. -/
@[grind =]
lemma mem_ofFun_iff (g : X → Y) {x : X} {y : Y} : y ∈ ofFun g x ↔ y = g x :=
  Set.mem_singleton_iff

/-- The domain of `ofFun g` is `Set.univ`. -/
@[simp, grind =]
lemma ofFun_dom (g : X → Y) : (ofFun g).dom = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ ⟨g x, rfl⟩

/-- Every multi-function induced by a total function is total. -/
theorem isTotal_ofFun (g : X → Y) : (ofFun g).IsTotal :=
  fun x ↦ ⟨g x, rfl⟩

/-- Every multi-function induced by a total function is single-valued. -/
theorem isSingleValued_ofFun (g : X → Y) : (ofFun g).IsSingleValued :=
  fun _ _ hy₁ _ hy₂ ↦ hy₁.trans hy₂.symm

/-- The multi-function `ofFun g` is injective if and only if `g` is injective. -/
@[simp, grind =]
theorem isInjective_ofFun_iff (g : X → Y) : (ofFun g).IsInjective ↔ Function.Injective g := by
  refine ⟨fun h x y hxy ↦ ?_, fun hg x _ y _ hne ↦ Set.disjoint_singleton.mpr (hg.ne hne)⟩
  by_contra hne
  exact Set.disjoint_singleton.mp (h x (by simp) y (by simp) hne) hxy

/-- Partial single-valued multi-function sending $x \in D$ to $\{g(x)\}$ and $x \notin D$ to
$\emptyset$. -/
def ofPartialFun (D : Set X) (g : X → Y) : Multifunction X Y :=
  ⟨fun x ↦ {y : Y | x ∈ D ∧ y = g x}⟩

/-- Definitional unfolding of `ofPartialFun D g`. -/
lemma ofPartialFun_def (D : Set X) (g : X → Y) :
    ofPartialFun D g = ⟨fun x ↦ {y : Y | x ∈ D ∧ y = g x}⟩ :=
  rfl

/-- Membership characterization for `ofPartialFun D g x`. -/
@[simp, grind =]
lemma mem_ofPartialFun_iff (D : Set X) (g : X → Y) {x : X} {y : Y} :
    y ∈ ofPartialFun D g x ↔ x ∈ D ∧ y = g x :=
  Iff.rfl

/-- The domain of `ofPartialFun D g` is `D`. -/
@[simp, grind =]
lemma ofPartialFun_dom (D : Set X) (g : X → Y) : (ofPartialFun D g).dom = D :=
  Set.ext fun x ↦ ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨g x, hx, rfl⟩⟩

/-- Every partial multi-function `ofPartialFun D g` is single-valued. -/
theorem isSingleValued_ofPartialFun (D : Set X) (g : X → Y) :
    (ofPartialFun D g).IsSingleValued :=
  fun _ _ hy₁ _ hy₂ ↦ hy₁.2.trans hy₂.2.symm

/-- Partial single-valued multi-function induced by a partial function `g : X →. Y`. -/
def ofPFun (g : X →. Y) : Multifunction X Y :=
  ⟨fun x ↦ {y : Y | y ∈ g x}⟩

/-- Definitional unfolding of `ofPFun g`. -/
lemma ofPFun_def (g : X →. Y) : ofPFun g = ⟨fun x ↦ {y : Y | y ∈ g x}⟩ :=
  rfl

/-- Membership characterization for `ofPFun g x`. -/
@[simp, grind =]
lemma mem_ofPFun_iff (g : X →. Y) {x : X} {y : Y} : y ∈ ofPFun g x ↔ y ∈ g x :=
  Iff.rfl

/-- The domain of `ofPFun g` coincides with `g.Dom`. -/
@[simp, grind =]
lemma ofPFun_dom (g : X →. Y) : (ofPFun g).dom = g.Dom :=
  Set.ext fun x ↦ (PFun.mem_dom g x).symm

/-- Every multi-function induced by a `PFun` is single-valued. -/
theorem isSingleValued_ofPFun (g : X →. Y) : (ofPFun g).IsSingleValued :=
  fun _ _ hy₁ _ hy₂ ↦ Part.mem_unique hy₁ hy₂

/-- The identity multi-function on `X`, sending each `x` to `{x}`. -/
def id (X : Type*) : Multifunction X X :=
  ofFun _root_.id

/-- Definitional unfolding of `Multifunction.id X`. -/
lemma id_def (X : Type*) : Multifunction.id X = ofFun _root_.id :=
  rfl

/-- Evaluation of `Multifunction.id X` at `x` returns `{x}`. -/
@[simp, grind =]
lemma id_apply (X : Type*) (x : X) : Multifunction.id X x = {x} :=
  rfl

/-- Membership characterization for `Multifunction.id X x`. -/
@[grind =]
lemma mem_id_iff {x y : X} : y ∈ Multifunction.id X x ↔ y = x :=
  Set.mem_singleton_iff

/-- The domain of `Multifunction.id X` is `Set.univ`. -/
@[simp, grind =]
lemma id_dom (X : Type*) : (Multifunction.id X).dom = Set.univ :=
  ofFun_dom _root_.id

/-- The identity multi-function is total. -/
theorem isTotal_id (X : Type*) : (Multifunction.id X).IsTotal :=
  isTotal_ofFun _root_.id

/-- The identity multi-function is single-valued. -/
theorem isSingleValued_id (X : Type*) : (Multifunction.id X).IsSingleValued :=
  isSingleValued_ofFun _root_.id

/-- The identity multi-function is injective. -/
theorem isInjective_id (X : Type*) : (Multifunction.id X).IsInjective :=
  (isInjective_ofFun_iff _root_.id).mpr Function.injective_id

end Constructors

section Operations

variable {X Y Z W : Type*}

/-- Relational composition $g \circ f$ of multi-functions $f : \subseteq X \rightrightarrows Y$
and $g : \subseteq Y \rightrightarrows Z$, requiring $f(x) \subseteq \mathrm{dom}(g)$. -/
def comp (g : Multifunction Y Z) (f : Multifunction X Y) : Multifunction X Z :=
  ⟨fun x ↦ {z : Z | f x ⊆ g.dom ∧ ∃ y ∈ f x, z ∈ g y}⟩

/-- Definitional unfolding of `g.comp f`. -/
lemma comp_def (g : Multifunction Y Z) (f : Multifunction X Y) :
    g.comp f = ⟨fun x ↦ {z : Z | f x ⊆ g.dom ∧ ∃ y ∈ f x, z ∈ g y}⟩ :=
  rfl

/-- Membership characterization for relational composition `g.comp f x`. -/
@[simp, grind =]
lemma mem_comp_iff (g : Multifunction Y Z) (f : Multifunction X Y) {x : X} {z : Z} :
    z ∈ g.comp f x ↔ f x ⊆ g.dom ∧ ∃ y ∈ f x, z ∈ g y :=
  Iff.rfl

/-- An input $x$ lies in $\mathrm{dom}(g \circ f)$ iff $x \in \mathrm{dom}(f)$ and
$f(x) \subseteq \mathrm{dom}(g)$. -/
@[grind =]
lemma mem_comp_dom_iff (g : Multifunction Y Z) (f : Multifunction X Y) {x : X} :
    x ∈ (g.comp f).dom ↔ x ∈ f.dom ∧ f x ⊆ g.dom := by
  constructor
  · rintro ⟨z, hsub, y, hy, -⟩
    exact ⟨⟨y, hy⟩, hsub⟩
  · rintro ⟨⟨y, hy⟩, hsub⟩
    obtain ⟨z, hz⟩ := hsub hy
    exact ⟨z, hsub, y, hy, hz⟩

/-- Set-theoretic formula for the domain of relational composition `(g.comp f).dom`. -/
@[simp, grind =]
lemma comp_dom (g : Multifunction Y Z) (f : Multifunction X Y) :
    (g.comp f).dom = {x : X | x ∈ f.dom ∧ f x ⊆ g.dom} :=
  Set.ext fun _ ↦ mem_comp_dom_iff g f

/-- Left identity law `(Multifunction.id Y).comp f = f`. -/
@[simp, grind =]
lemma id_comp (f : Multifunction X Y) : (Multifunction.id Y).comp f = f := by
  ext x y
  simp

/-- Right identity law `f.comp (Multifunction.id X) = f`. -/
@[simp, grind =]
lemma comp_id (f : Multifunction X Y) : f.comp (Multifunction.id X) = f := by
  ext x y
  simp only [mem_comp_iff, id_apply, Set.singleton_subset_iff, mem_dom_iff, Set.mem_singleton_iff,
    exists_eq_left, and_iff_right_iff_imp]
  exact fun hy ↦ ⟨y, hy⟩

/-- Tight relational composition of partial multi-functions is associative. -/
theorem comp_assoc (h : Multifunction Z W) (g : Multifunction Y Z) (f : Multifunction X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x w
  simp only [mem_comp_iff]
  constructor
  · rintro ⟨hf_sub, y, hy, hg_sub, z, hz, hw⟩
    refine ⟨?_, z, ?_, hw⟩
    · rintro z' ⟨_, y', hy', hz'⟩
      exact ((mem_comp_dom_iff h g).mp (hf_sub hy')).2 hz'
    · exact ⟨fun y' hy' ↦ ((mem_comp_dom_iff h g).mp (hf_sub hy')).1, y, hy, hz⟩
  · rintro ⟨hgf_sub, z, ⟨hf_sub, y, hy, hz⟩, hw⟩
    refine ⟨fun y' hy' ↦ (mem_comp_dom_iff h g).mpr ⟨hf_sub hy', ?_⟩, y, hy, ?_⟩
    · exact fun z' hz' ↦ hgf_sub ⟨hf_sub, y', hy', hz'⟩
    · exact ⟨fun z' hz' ↦ hgf_sub ⟨hf_sub, y, hy, hz'⟩, z, hz, hw⟩

/-- Functoriality of `ofFun` with respect to relational composition. -/
@[simp, grind =]
lemma ofFun_comp_ofFun (g : Y → Z) (f : X → Y) :
    (ofFun g).comp (ofFun f) = ofFun (g ∘ f) := by
  ext x z
  exact ⟨fun ⟨_, y, hy, hz⟩ ↦ by rw [hz, hy]; rfl, fun hz ↦ ⟨by simp, f x, rfl, hz⟩⟩

/-- Cartesian product $f \times h : \subseteq X \times Z \rightrightarrows Y \times W$ of two
partial multi-functions. -/
def prod (f : Multifunction X Y) (h : Multifunction Z W) : Multifunction (X × Z) (Y × W) :=
  ⟨fun p ↦ f p.1 ×ˢ h p.2⟩

/-- Definitional unfolding of `f.prod h`. -/
lemma prod_def (f : Multifunction X Y) (h : Multifunction Z W) :
    f.prod h = ⟨fun p ↦ f p.1 ×ˢ h p.2⟩ :=
  rfl

/-- Evaluation of `f.prod h` at a pair `p : X × Z`. -/
@[simp, grind =]
lemma prod_apply (f : Multifunction X Y) (h : Multifunction Z W) (p : X × Z) :
    f.prod h p = f p.1 ×ˢ h p.2 :=
  rfl

/-- Componentwise membership characterization for `f.prod h p`. -/
@[grind =]
lemma mem_prod_iff (f : Multifunction X Y) (h : Multifunction Z W) {p : X × Z} {q : Y × W} :
    q ∈ f.prod h p ↔ q.1 ∈ f p.1 ∧ q.2 ∈ h p.2 :=
  Iff.rfl

/-- The domain of the Cartesian product `f.prod h` is `f.dom ×ˢ h.dom`. -/
@[simp, grind =]
lemma prod_dom (f : Multifunction X Y) (h : Multifunction Z W) :
    (f.prod h).dom = f.dom ×ˢ h.dom := by
  ext ⟨x, z⟩
  simp [dom, Set.prod_nonempty_iff]

/-- Binary coproduct $f \sqcup h : \subseteq X \oplus Z \rightrightarrows Y \oplus W$ of two
partial multi-functions, acting via $f$ on $\mathrm{inl}$ and $h$ on $\mathrm{inr}$. -/
def coprod (f : Multifunction X Y) (h : Multifunction Z W) : Multifunction (X ⊕ Z) (Y ⊕ W) :=
  ⟨Sum.elim (fun x ↦ Sum.inl '' f x) (fun z ↦ Sum.inr '' h z)⟩

/-- Definitional unfolding of `f.coprod h`. -/
lemma coprod_def (f : Multifunction X Y) (h : Multifunction Z W) :
    f.coprod h = ⟨Sum.elim (fun x ↦ Sum.inl '' f x) (fun z ↦ Sum.inr '' h z)⟩ :=
  rfl

/-- Evaluation of `f.coprod h` on the left summand `Sum.inl x`. -/
@[simp, grind =]
lemma coprod_apply_inl (f : Multifunction X Y) (h : Multifunction Z W) (x : X) :
    f.coprod h (Sum.inl x) = Sum.inl '' f x :=
  rfl

/-- Evaluation of `f.coprod h` on the right summand `Sum.inr z`. -/
@[simp, grind =]
lemma coprod_apply_inr (f : Multifunction X Y) (h : Multifunction Z W) (z : Z) :
    f.coprod h (Sum.inr z) = Sum.inr '' h z :=
  rfl

/-- Membership of `Sum.inl x` in `(f.coprod h).dom` is equivalent to `x ∈ f.dom`. -/
@[grind =]
lemma mem_coprod_dom_inl_iff (f : Multifunction X Y) (h : Multifunction Z W) {x : X} :
    Sum.inl x ∈ (f.coprod h).dom ↔ x ∈ f.dom := by
  simp [dom]

/-- Membership of `Sum.inr z` in `(f.coprod h).dom` is equivalent to `z ∈ h.dom`. -/
@[grind =]
lemma mem_coprod_dom_inr_iff (f : Multifunction X Y) (h : Multifunction Z W) {z : Z} :
    Sum.inr z ∈ (f.coprod h).dom ↔ z ∈ h.dom := by
  simp [dom]

/-- The domain of the binary coproduct `f.coprod h` is `Sum.inl '' f.dom ∪ Sum.inr '' h.dom`. -/
@[simp, grind =]
lemma coprod_dom (f : Multifunction X Y) (h : Multifunction Z W) :
    (f.coprod h).dom = Sum.inl '' f.dom ∪ Sum.inr '' h.dom := by
  ext s
  cases s <;> simp [dom]

/-- Finite parallelization $f^*$ of a partial multi-function $f$, acting componentwise on
finite tuples $\Sigma n : \mathbb{N}, \mathrm{Fin}\,n \to X$ of arbitrary length. -/
def finParallel (f : Multifunction X Y) :
    Multifunction (Σ n : ℕ, Fin n → X) (Σ n : ℕ, Fin n → Y) :=
  ⟨fun p ↦ {q | q.1 = p.1 ∧ ∀ k (hp : k < p.1) (hq : k < q.1), q.2 ⟨k, hq⟩ ∈ f (p.2 ⟨k, hp⟩)}⟩

/-- Definitional unfolding of `f.finParallel`. -/
lemma finParallel_def (f : Multifunction X Y) :
    f.finParallel = ⟨fun p ↦ {q |
      q.1 = p.1 ∧ ∀ k (hp : k < p.1) (hq : k < q.1), q.2 ⟨k, hq⟩ ∈ f (p.2 ⟨k, hp⟩)}⟩ :=
  rfl

/-- Membership characterization for finite parallelization `f.finParallel p`. -/
@[simp, grind =]
lemma mem_finParallel_iff (f : Multifunction X Y)
    {p : Σ n : ℕ, Fin n → X} {q : Σ n : ℕ, Fin n → Y} :
    q ∈ f.finParallel p ↔
      q.1 = p.1 ∧ ∀ k (hp : k < p.1) (hq : k < q.1), q.2 ⟨k, hq⟩ ∈ f (p.2 ⟨k, hp⟩) :=
  Iff.rfl

/-- The domain of `f.finParallel` consists of tuples whose entries all lie in `f.dom`. -/
@[simp, grind =]
lemma finParallel_dom (f : Multifunction X Y) :
    f.finParallel.dom = {p | ∀ i : Fin p.1, p.2 i ∈ f.dom} := by
  ext ⟨n, x⟩
  refine ⟨fun ⟨⟨m, y⟩, h_eq, hy⟩ i ↦ ?_, fun hx ↦ ?_⟩
  · dsimp at h_eq
    exact ⟨y ⟨i.val, h_eq.symm ▸ i.isLt⟩, hy i.val i.isLt (h_eq.symm ▸ i.isLt)⟩
  · choose y hy using hx
    exact ⟨⟨n, y⟩, rfl, fun k hk _ ↦ hy ⟨k, hk⟩⟩

/-- Countable infinite parallelization $\widehat{f}$ of a partial multi-function $f$, acting
coordinatewise on sequences $\mathbb{N} \to X$. -/
def infParallel (f : Multifunction X Y) : Multifunction (ℕ → X) (ℕ → Y) :=
  ⟨fun x ↦ {y : ℕ → Y | ∀ n, y n ∈ f (x n)}⟩

/-- Definitional unfolding of `f.infParallel`. -/
lemma infParallel_def (f : Multifunction X Y) :
    f.infParallel = ⟨fun x ↦ {y : ℕ → Y | ∀ n, y n ∈ f (x n)}⟩ :=
  rfl

/-- Membership characterization for countable parallelization `f.infParallel x`. -/
@[simp, grind =]
lemma mem_infParallel_iff (f : Multifunction X Y) {x : ℕ → X} {y : ℕ → Y} :
    y ∈ f.infParallel x ↔ ∀ n, y n ∈ f (x n) :=
  Iff.rfl

/-- The domain of `f.infParallel` consists of sequences whose coordinates all lie in `f.dom`. -/
@[simp, grind =]
lemma infParallel_dom (f : Multifunction X Y) :
    f.infParallel.dom = {x | ∀ n, x n ∈ f.dom} :=
  Set.ext fun _ ↦ ⟨fun ⟨y, hy⟩ n ↦ ⟨y n, hy n⟩, fun hx ↦ Classical.skolem.mp hx⟩

end Operations

section Solves

variable {X Y Z W : Type*}

/-- Multi-function `P₁` solves (strengthens) `P₂` if `P₂.dom ⊆ P₁.dom` and `P₁ x ⊆ P₂ x` for every
`x ∈ P₂.dom`. -/
def Solves (P₁ P₂ : Multifunction X Y) : Prop :=
  P₂.dom ⊆ P₁.dom ∧ ∀ x ∈ P₂.dom, P₁ x ⊆ P₂ x

/-- Definitional unfolding of `P₁.Solves P₂`. -/
lemma solves_def (P₁ P₂ : Multifunction X Y) :
    P₁.Solves P₂ = (P₂.dom ⊆ P₁.dom ∧ ∀ x ∈ P₂.dom, P₁ x ⊆ P₂ x) :=
  rfl

/-- Characterization of multi-function strengthening `P₁.Solves P₂`. -/
@[grind =]
lemma solves_iff (P₁ P₂ : Multifunction X Y) :
    P₁.Solves P₂ ↔ P₂.dom ⊆ P₁.dom ∧ ∀ x ∈ P₂.dom, P₁ x ⊆ P₂ x :=
  Iff.rfl

/-- Reflexivity of multi-function strengthening `Solves`. -/
@[refl]
theorem Solves.refl (P : Multifunction X Y) : P.Solves P :=
  ⟨Set.Subset.rfl, fun _ _ ↦ Set.Subset.rfl⟩

/-- Transitivity of multi-function strengthening `Solves`. -/
theorem Solves.trans {P₁ P₂ P₃ : Multifunction X Y}
    (h₁₂ : P₁.Solves P₂) (h₂₃ : P₂.Solves P₃) : P₁.Solves P₃ :=
  ⟨h₂₃.1.trans h₁₂.1, fun x hx ↦ (h₁₂.2 x (h₂₃.1 hx)).trans (h₂₃.2 x hx)⟩

/-- Monotonicity of multi-function strengthening under relational composition `comp`. -/
theorem Solves.comp {g₁ g₂ : Multifunction Y Z} {f₁ f₂ : Multifunction X Y}
    (hg : g₁.Solves g₂) (hf : f₁.Solves f₂) : (g₁.comp f₁).Solves (g₂.comp f₂) := by
  refine ⟨fun x hx ↦ ?_, fun x hx z hz ↦ ?_⟩
  · rcases (mem_comp_dom_iff g₂ f₂).mp hx with ⟨hx_dom, hx_sub⟩
    exact (mem_comp_dom_iff g₁ f₁).mpr ⟨hf.1 hx_dom, (hf.2 x hx_dom).trans (hx_sub.trans hg.1)⟩
  · rcases (mem_comp_dom_iff g₂ f₂).mp hx with ⟨hx_dom, hx_sub⟩
    rcases hz with ⟨_, y, hy₁, hz₁⟩
    have hy₂ : y ∈ f₂ x := hf.2 x hx_dom hy₁
    exact ⟨hx_sub, y, hy₂, hg.2 y (hx_sub hy₂) hz₁⟩

/-- Monotonicity of multi-function strengthening under Cartesian product `prod`. -/
theorem Solves.prod {f₁ f₂ : Multifunction X Y} {h₁ h₂ : Multifunction Z W}
    (hf : f₁.Solves f₂) (hh : h₁.Solves h₂) : (f₁.prod h₁).Solves (f₂.prod h₂) := by
  refine ⟨?_, fun p hp ↦ ?_⟩
  · simp only [prod_dom]
    exact Set.prod_mono hf.1 hh.1
  · simp only [prod_dom, Set.mem_prod] at hp
    exact Set.prod_mono (hf.2 p.1 hp.1) (hh.2 p.2 hp.2)

/-- Monotonicity of multi-function strengthening under binary coproduct `coprod`. -/
theorem Solves.coprod {f₁ f₂ : Multifunction X Y} {h₁ h₂ : Multifunction Z W}
    (hf : f₁.Solves f₂) (hh : h₁.Solves h₂) : (f₁.coprod h₁).Solves (f₂.coprod h₂) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · cases s with
    | inl x =>
      exact (mem_coprod_dom_inl_iff f₁ h₁).mpr (hf.1 ((mem_coprod_dom_inl_iff f₂ h₂).mp hs))
    | inr z =>
      exact (mem_coprod_dom_inr_iff f₁ h₁).mpr (hh.1 ((mem_coprod_dom_inr_iff f₂ h₂).mp hs))
  · cases s with
    | inl x =>
      exact Set.image_mono (hf.2 x ((mem_coprod_dom_inl_iff f₂ h₂).mp hs))
    | inr z =>
      exact Set.image_mono (hh.2 z ((mem_coprod_dom_inr_iff f₂ h₂).mp hs))

/-- Monotonicity of multi-function strengthening under finite parallelization `finParallel`. -/
theorem Solves.finParallel {f₁ f₂ : Multifunction X Y} (hf : f₁.Solves f₂) :
    f₁.finParallel.Solves f₂.finParallel := by
  refine ⟨fun p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · simp only [finParallel_dom, Set.mem_ofPred_eq] at hp ⊢
    exact fun i ↦ hf.1 (hp i)
  · simp only [finParallel_dom, Set.mem_ofPred_eq] at hp
    exact ⟨hq.1, fun k hk₁ hk₂ ↦ hf.2 (p.2 ⟨k, hk₁⟩) (hp ⟨k, hk₁⟩) (hq.2 k hk₁ hk₂)⟩

/-- Monotonicity of multi-function strengthening under countable parallelization `infParallel`. -/
theorem Solves.infParallel {f₁ f₂ : Multifunction X Y} (hf : f₁.Solves f₂) :
    f₁.infParallel.Solves f₂.infParallel := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy n ↦ ?_⟩
  · simp only [infParallel_dom, Set.mem_ofPred_eq] at hx ⊢
    exact fun n ↦ hf.1 (hx n)
  · simp only [infParallel_dom, Set.mem_ofPred_eq] at hx
    exact hf.2 (x n) (hx n) (hy n)

end Solves

section Witnesses

/-- For nonempty carriers `X` and `Y`, `Multifunction X Y` is nontrivial, separated by the
everywhere-empty and everywhere-universal multi-functions. -/
instance instNontrivial {X Y : Type*} [Nonempty X] [Nonempty Y] :
    Nontrivial (Multifunction X Y) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨⟨⟨fun _ ↦ ∅⟩, ⟨fun _ ↦ Set.univ⟩, fun h ↦ ?_⟩⟩
  have hy : y ∈ (∅ : Set Y) := by
    change y ∈ (⟨fun _ ↦ ∅⟩ : Multifunction X Y) x
    rw [h]
    exact trivial
  exact hy

/-- Positive witness on `ℕ`: the successor map `ofFun (· + 1)` is a total multi-function. -/
theorem exists_isTotal_nat : ∃ f : Multifunction ℕ ℕ, f.IsTotal :=
  ⟨ofFun (· + 1), isTotal_ofFun (· + 1)⟩

/-- Negative witness on `ℕ`: the everywhere-empty multi-function is not total. -/
theorem exists_not_isTotal_nat : ∃ f : Multifunction ℕ ℕ, ¬ f.IsTotal :=
  ⟨⟨fun _ ↦ ∅⟩, fun h ↦ Set.not_nonempty_empty (h 0)⟩

/-- Positive witness on `ℕ`: the successor map `ofFun (· + 1)` is injective as a multi-function. -/
theorem exists_isInjective_nat : ∃ f : Multifunction ℕ ℕ, f.IsInjective :=
  ⟨ofFun (· + 1), (isInjective_ofFun_iff (· + 1)).mpr fun _ _ h ↦ Nat.succ.inj h⟩

/-- Negative witness on `ℕ`: the constant `Set.univ` multi-function is not injective. -/
theorem exists_not_isInjective_nat : ∃ f : Multifunction ℕ ℕ, ¬ f.IsInjective := by
  refine ⟨⟨fun _ ↦ Set.univ⟩, fun h ↦ ?_⟩
  have hd : Disjoint (Set.univ : Set ℕ) Set.univ :=
    h 0 ⟨0, trivial⟩ 1 ⟨0, trivial⟩ Nat.zero_ne_one
  exact Set.notMem_empty 0 (hd.inter_eq ▸ ⟨trivial, trivial⟩)

/-- Positive witness on `ℕ`: the successor map `ofFun (· + 1)` is single-valued. -/
theorem exists_isSingleValued_nat : ∃ f : Multifunction ℕ ℕ, f.IsSingleValued :=
  ⟨ofFun (· + 1), isSingleValued_ofFun (· + 1)⟩

/-- Negative witness on `ℕ`: the constant `Set.univ` multi-function is not single-valued. -/
theorem exists_not_isSingleValued_nat : ∃ f : Multifunction ℕ ℕ, ¬ f.IsSingleValued :=
  ⟨⟨fun _ ↦ Set.univ⟩, fun h ↦ Nat.zero_ne_one (h 0 0 trivial 1 trivial)⟩

/-- Nontrivial positive witness on `ℕ`: `ofFun (· + 1)` solves `⟨fun _ ↦ Set.univ⟩`. -/
theorem exists_solves_nat : ∃ f g : Multifunction ℕ ℕ, f ≠ g ∧ f.Solves g := by
  refine ⟨ofFun (· + 1), ⟨fun _ ↦ Set.univ⟩, fun h ↦ ?_, ?_⟩
  · have hmem : (0 : ℕ) ∈ ofFun (· + 1) 0 := by rw [h]; trivial
    exact Nat.zero_ne_one hmem
  · exact ⟨by simp, fun _ _ _ _ ↦ trivial⟩

/-- Negative witness on `ℕ`: the empty multi-function does not solve `ofFun (· + 1)`. -/
theorem exists_not_solves_nat : ∃ f g : Multifunction ℕ ℕ, ¬ f.Solves g := by
  refine ⟨⟨fun _ ↦ ∅⟩, ofFun (· + 1), fun h ↦ ?_⟩
  exact Set.not_nonempty_empty (h.1 ⟨1, rfl⟩)

end Witnesses

end Multifunction

end Weihrauch
