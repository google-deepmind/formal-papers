module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Graph Products of Groups: Universal Property, Syllables, and Shuffles

For a simple graph `Γ : SimpleGraph V` and vertex groups `G : V → Type*`, this module constructs
`Γ.GraphProduct G` as the quotient of `Monoid.CoprodI G` by edge commutators of `Γ`, establishes
its universal property and induction principles, introduces the syllable word alphabet `Syllable G`,
evaluation `evalWord`, shuffle equivalence `ShuffleEquiv`, and reduced words `IsReducedWord`, and
proves the token-deletion cancellation lemma and existence of reduced representatives.

## Main declarations
- `SimpleGraph.GraphProduct.relators`, `SimpleGraph.GraphProduct`,
  `SimpleGraph.GraphProduct.mk`, `SimpleGraph.GraphProduct.of`,
  `SimpleGraph.GraphProduct.lift`, `SimpleGraph.GraphProduct.liftEquiv`,
  `SimpleGraph.GraphProduct.monoHom`, `SimpleGraph.GraphProduct.mapVertexEquiv`
- `SimpleGraph.GraphProduct.Syllable`, `SimpleGraph.GraphProduct.evalWord`,
  `SimpleGraph.GraphProduct.ShuffleStep`, `SimpleGraph.GraphProduct.ShuffleEquiv`,
  `SimpleGraph.GraphProduct.shuffleSetoid`, `SimpleGraph.GraphProduct.IsReducedWord`
- `SimpleGraph.GraphProduct.exists_isLeast_eraseIdx_of_shuffleEquiv_cons`,
  `SimpleGraph.GraphProduct.isReducedWord_iff_forall_shuffleEquiv_isChain`,
  `SimpleGraph.GraphProduct.exists_isReducedWord_evalWord_eq`
-/

public section

open scoped commutatorElement

namespace SimpleGraph

section Defs

variable {V : Type*}

/-- Inter-vertex commutator relators in `Monoid.CoprodI G` along edges of `Γ`. -/
def GraphProduct.relators (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] :
    Set (Monoid.CoprodI G) :=
  {x | ∃ (u v : V) (g : G u) (k : G v), Γ.Adj u v ∧ x = ⁅Monoid.CoprodI.of g, Monoid.CoprodI.of k⁆}

/-- The graph product `Γ.GraphProduct G` of vertex groups `G` over a simple graph `Γ`. -/
def GraphProduct (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] : Type _ :=
  Monoid.CoprodI G ⧸ Subgroup.normalClosure (GraphProduct.relators Γ G)
deriving Group, Inhabited

end Defs

namespace GraphProduct

section UniversalProperty

variable {V : Type*} {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

/-- Membership in `relators Γ G` characterizes edge commutators of vertex group elements. -/
@[simp, grind =] theorem mem_relators_iff {x : Monoid.CoprodI G} :
    x ∈ relators Γ G ↔
      ∃ (u v : V) (g : G u) (k : G v),
        Γ.Adj u v ∧ x = ⁅Monoid.CoprodI.of g, Monoid.CoprodI.of k⁆ :=
  Iff.rfl

/-- Canonical quotient homomorphism from `Monoid.CoprodI G` onto `GraphProduct Γ G`. -/
def mk (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] :
    Monoid.CoprodI G →* GraphProduct Γ G :=
  QuotientGroup.mk' (Subgroup.normalClosure (relators Γ G))

/-- The canonical quotient map `mk Γ G : Monoid.CoprodI G →* GraphProduct Γ G` is surjective. -/
theorem mk_surjective (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] :
    Function.Surjective (mk Γ G) :=
  QuotientGroup.mk'_surjective _

/-- Canonical homomorphism `ι_v : G v →* GraphProduct Γ G` from the vertex group at `v`. -/
def of (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (v : V) :
    G v →* GraphProduct Γ G :=
  (mk Γ G).comp (Monoid.CoprodI.of (i := v))

/-- Definitional factorization of the vertex homomorphism `of Γ G v`. -/
theorem of_def (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (v : V) :
    of Γ G v = (mk Γ G).comp (Monoid.CoprodI.of (i := v)) := (rfl)

/-- Applying the quotient map `mk Γ G` to `Monoid.CoprodI.of g` yields `of Γ G v g`. -/
@[simp, grind =] theorem mk_coprodI_of (v : V) (g : G v) :
    mk Γ G (Monoid.CoprodI.of g) = of Γ G v g := (rfl)

/-- Elements coming from adjacent vertices commute in `GraphProduct Γ G`. -/
theorem commute_of_adj {u v : V} (h : Γ.Adj u v) (g : G u) (k : G v) :
    Commute (of Γ G u g) (of Γ G v k) := by
  rw [← commutatorElement_eq_one_iff_commute]
  have hmk : mk Γ G ⁅Monoid.CoprodI.of g, Monoid.CoprodI.of k⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨u, v, g, k, h, rfl⟩)
  simpa only [map_commutatorElement, mk_coprodI_of] using hmk

/-- Multiplication of vertex images across an edge of `Γ` commutes. -/
theorem of_mul_of_comm {u v : V} (h : Γ.Adj u v) (g : G u) (k : G v) :
    of Γ G u g * of Γ G v k = of Γ G v k * of Γ G u g :=
  (commute_of_adj h g k).eq

/-- The commutator of vertex elements across an edge of `Γ` is trivial in `GraphProduct Γ G`. -/
@[simp, grind =] theorem commutatorElement_of_eq_one {u v : V} (h : Γ.Adj u v) (g : G u) (k : G v) :
    ⁅of Γ G u g, of Γ G v k⁆ = 1 :=
  commutatorElement_eq_one_iff_commute.mpr (commute_of_adj h g k)

section Hom

variable {H : Type*} [Group H]

/-- Two group homomorphisms out of `GraphProduct Γ G` agree iff they agree on all `of Γ G v`. -/
@[ext] theorem hom_ext {f₁ f₂ : GraphProduct Γ G →* H}
    (h : ∀ v, f₁.comp (of Γ G v) = f₂.comp (of Γ G v)) : f₁ = f₂ :=
  (MonoidHom.cancel_right (mk_surjective Γ G)).mp (Monoid.CoprodI.ext_hom _ _ h)

/-- Pointwise extensionality for group homomorphisms out of `GraphProduct Γ G`. -/
theorem hom_ext' {f₁ f₂ : GraphProduct Γ G →* H}
    (h : ∀ v g, f₁ (of Γ G v g) = f₂ (of Γ G v g)) : f₁ = f₂ :=
  hom_ext fun v ↦ MonoidHom.ext (h v)

/-- Universal property of `GraphProduct Γ G`: vertex homomorphisms `φ v : G v →* H` commuting across
edges of `Γ` descend to `GraphProduct Γ G →* H`. -/
def lift (φ : ∀ v, G v →* H)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (g : G u) (k : G v), Commute (φ u g) (φ v k)) :
    GraphProduct Γ G →* H :=
  QuotientGroup.lift (Subgroup.normalClosure (relators Γ G)) (Monoid.CoprodI.lift φ) <| by
    refine Subgroup.normalClosure_le_normal (N := (Monoid.CoprodI.lift φ).ker) ?_
    rintro _ ⟨u, v, g, k, hadj, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement, Monoid.CoprodI.lift_of,
      Monoid.CoprodI.lift_of, commutatorElement_eq_one_iff_commute]
    exact hφ hadj g k

/-- Evaluating `lift φ hφ` on a vertex generator `of Γ G v g` recovers `φ v g`. -/
@[simp, grind =] theorem lift_of (φ : ∀ v, G v →* H)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (g : G u) (k : G v), Commute (φ u g) (φ v k))
    (v : V) (g : G v) : lift φ hφ (of Γ G v g) = φ v g :=
  Monoid.CoprodI.lift_of φ g

/-- Precomposing `lift φ hφ` with `of Γ G v` recovers `φ v`. -/
@[simp] theorem lift_comp_of (φ : ∀ v, G v →* H)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (g : G u) (k : G v), Commute (φ u g) (φ v k))
    (v : V) : (lift φ hφ).comp (of Γ G v) = φ v :=
  MonoidHom.ext (lift_of φ hφ v)

/-- Bundled equivalence form of the universal property of `GraphProduct Γ G`. -/
def liftEquiv :
    {φ : ∀ v, G v →* H //
      ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (g : G u) (k : G v), Commute (φ u g) (φ v k)} ≃
      (GraphProduct Γ G →* H) where
  toFun φ := lift φ.val φ.property
  invFun Φ := ⟨fun v ↦ Φ.comp (of Γ G v), fun _ _ hadj g k ↦ (commute_of_adj hadj g k).map Φ⟩
  left_inv φ := Subtype.ext (funext fun v ↦ lift_comp_of φ.val φ.property v)
  right_inv _ := hom_ext fun v ↦ lift_comp_of _ _ v

/-- Forward evaluation of `liftEquiv` equals `lift`. -/
@[simp] theorem liftEquiv_apply
    (φ : {φ : ∀ v, G v →* H //
      ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (g : G u) (k : G v), Commute (φ u g) (φ v k)}) :
    liftEquiv φ = lift φ.val φ.property := (rfl)

/-- Inverse evaluation of `liftEquiv` at vertex `v` restricts `Φ` along `of Γ G v`. -/
@[simp] theorem liftEquiv_symm_apply_coe (Φ : GraphProduct Γ G →* H) (v : V) :
    ((liftEquiv (Γ := Γ) (G := G)).symm Φ).val v = Φ.comp (of Γ G v) := (rfl)

/-- Existence and uniqueness of the homomorphism induced by edge-commuting vertex maps. -/
theorem existsUnique_lift (φ : ∀ v, G v →* H)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (g : G u) (k : G v), Commute (φ u g) (φ v k)) :
    ∃! Φ : GraphProduct Γ G →* H, ∀ v, Φ.comp (of Γ G v) = φ v :=
  ⟨lift φ hφ, lift_comp_of φ hφ, fun _ hΦ ↦ hom_ext fun v ↦ (hΦ v).trans (lift_comp_of φ hφ v).symm⟩

end Hom

/-- Left-multiplication induction principle for `GraphProduct Γ G`. -/
@[elab_as_elim] theorem induction_left {motive : GraphProduct Γ G → Prop} (x : GraphProduct Γ G)
    (one : motive 1) (mul_of : ∀ v (g : G v) y, motive y → motive (of Γ G v g * y)) : motive x := by
  obtain ⟨w, rfl⟩ := mk_surjective Γ G x
  induction w using Monoid.CoprodI.induction_left with
  | one => simpa only [map_one] using one
  | mul g y ihy => rw [map_mul, mk_coprodI_of]; exact mul_of _ g _ ihy

/-- Generator-and-multiplication induction principle for `GraphProduct Γ G`. -/
@[elab_as_elim] theorem induction_on {motive : GraphProduct Γ G → Prop} (x : GraphProduct Γ G)
    (one : motive 1) (of : ∀ v (g : G v), motive (GraphProduct.of Γ G v g))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) : motive x :=
  induction_left x one fun v g _ hy ↦ mul _ _ (of v g) hy

/-- The images of the vertex homomorphisms `of Γ G v` generate `GraphProduct Γ G`. -/
@[simp] theorem closure_iUnion_range_of : Subgroup.closure (⋃ v, Set.range (of Γ G v)) = ⊤ := by
  ext x; simp only [Subgroup.mem_top, iff_true]
  induction x using induction_on with
  | one => exact Subgroup.one_mem _
  | of v g => exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨v, g, rfl⟩)
  | mul _ _ hx hy => exact Subgroup.mul_mem _ hx hy

/-- Monotonicity of graph products with respect to subgraph inclusion `Γ₁ ≤ Γ₂`. -/
def monoHom {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) : GraphProduct Γ₁ G →* GraphProduct Γ₂ G :=
  lift (fun v ↦ of Γ₂ G v) fun _ _ hadj g k ↦ commute_of_adj (h hadj) g k

/-- `monoHom h` maps each vertex generator `of Γ₁ G v g` to `of Γ₂ G v g`. -/
@[simp, grind =] theorem monoHom_of {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) (v : V) (g : G v) :
    monoHom h (of Γ₁ G v g) = of Γ₂ G v g := lift_of _ _ v g

/-- Functorial isomorphism of graph products induced by vertex group isomorphisms. -/
def mapVertexEquiv {G₁ G₂ : V → Type*} [∀ v, Group (G₁ v)] [∀ v, Group (G₂ v)]
    (e : ∀ v, G₁ v ≃* G₂ v) : GraphProduct Γ G₁ ≃* GraphProduct Γ G₂ :=
  MonoidHom.toMulEquiv
    (lift (fun v ↦ (of Γ G₂ v).comp (e v).toMonoidHom) fun _ _ h g k ↦
      commute_of_adj h (e _ g) (e _ k))
    (lift (fun v ↦ (of Γ G₁ v).comp (e v).symm.toMonoidHom) fun _ _ h g k ↦
      commute_of_adj h ((e _).symm g) ((e _).symm k))
    (by ext; simp) (by ext; simp)

/-- `mapVertexEquiv e` applies `e v` on each vertex group `G₁ v`. -/
@[simp, grind =] theorem mapVertexEquiv_of {G₁ G₂ : V → Type*} [∀ v, Group (G₁ v)]
    [∀ v, Group (G₂ v)] (e : ∀ v, G₁ v ≃* G₂ v) (v : V) (g : G₁ v) :
    mapVertexEquiv (Γ := Γ) e (of Γ G₁ v g) = of Γ G₂ v (e v g) := by
  simp [mapVertexEquiv]

/-- The inverse of `mapVertexEquiv e` applies `(e v).symm` pointwise. -/
@[simp] theorem mapVertexEquiv_symm {G₁ G₂ : V → Type*} [∀ v, Group (G₁ v)] [∀ v, Group (G₂ v)]
    (e : ∀ v, G₁ v ≃* G₂ v) :
    (mapVertexEquiv (Γ := Γ) e).symm = mapVertexEquiv (Γ := Γ) fun v ↦ (e v).symm := (rfl)

end UniversalProperty

section Syllables

variable {V : Type*}

/-- The syllable alphabet `Σ v : V, {g : G v // g ≠ 1}` of non-identity vertex elements. -/
abbrev Syllable (G : V → Type*) [∀ v, One (G v)] : Type _ := Σ v : V, {g : G v // g ≠ 1}

/-- Evaluates a syllable word in `GraphProduct Γ G` as the product of its vertex images. -/
def evalWord (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)] :
    List (Syllable G) → GraphProduct Γ G
  | [] => 1
  | s :: W => of Γ G s.1 s.2.val * evalWord Γ W

/-- Evaluation of the empty syllable word returns `1`. -/
@[simp, grind =] theorem evalWord_nil (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)] :
    evalWord Γ ([] : List (Syllable G)) = 1 := (rfl)

/-- Evaluation of `s :: W` multiplies `of Γ G s.1 s.2.1` on the left of `evalWord Γ W`. -/
@[simp, grind =] theorem evalWord_cons (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (s : Syllable G) (W : List (Syllable G)) :
    evalWord Γ (s :: W) = of Γ G s.1 s.2.val * evalWord Γ W := (rfl)

/-- Evaluation of a single-syllable word returns the corresponding vertex generator. -/
@[grind =] theorem evalWord_singleton (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (s : Syllable G) : evalWord Γ [s] = of Γ G s.1 s.2.val := mul_one _

/-- Word evaluation distributes multiplicatively over list concatenation. -/
@[simp, grind =] theorem evalWord_append (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (W₁ W₂ : List (Syllable G)) :
    evalWord Γ (W₁ ++ W₂) = evalWord Γ W₁ * evalWord Γ W₂ := by
  induction W₁ with | nil => simp | cons _ _ ih => simp [ih, mul_assoc]

/-- An elementary shuffle swaps two adjacent syllables whose vertices span an edge of `Γ`. -/
inductive ShuffleStep (Γ : SimpleGraph V) {G : V → Type*} [∀ v, One (G v)] :
    List (Syllable G) → List (Syllable G) → Prop
  | swap (pre suf : List (Syllable G)) (s t : Syllable G) (h : Γ.Adj s.1 t.1) :
      ShuffleStep Γ (pre ++ s :: t :: suf) (pre ++ t :: s :: suf)

/-- Shuffle equivalence `≡_sh` on syllable words generated by `ShuffleStep Γ`. -/
def ShuffleEquiv (Γ : SimpleGraph V) {G : V → Type*} [∀ v, One (G v)] :
    List (Syllable G) → List (Syllable G) → Prop :=
  Relation.EqvGen (ShuffleStep Γ)

/-- Definitional equation for `ShuffleEquiv Γ W₁ W₂`. -/
theorem shuffleEquiv_def (Γ : SimpleGraph V) {G : V → Type*} [∀ v, One (G v)]
    (W₁ W₂ : List (Syllable G)) :
    ShuffleEquiv Γ W₁ W₂ = Relation.EqvGen (ShuffleStep Γ) W₁ W₂ := (rfl)

/-- The `Setoid` of syllable words modulo shuffle equivalence `ShuffleEquiv Γ`. -/
def shuffleSetoid (Γ : SimpleGraph V) (G : V → Type*) [∀ v, One (G v)] :
    Setoid (List (Syllable G)) :=
  ⟨ShuffleEquiv Γ, Relation.EqvGen.equivalence _⟩

/-- A syllable word `W` is reduced with respect to `Γ` if between any `i < j` with equal vertex `v`,
some intermediate `i < k < j` has vertex non-adjacent to `v`. -/
def IsReducedWord (Γ : SimpleGraph V) {G : V → Type*} [∀ v, One (G v)] (W : List (Syllable G)) :
    Prop :=
  ∀ i j : Fin W.length, i < j → (W[i]).1 = (W[j]).1 →
    ∃ k : Fin W.length, i < k ∧ k < j ∧ ¬ Γ.Adj (W[i]).1 (W[k]).1

/-- Definitional characterization of `IsReducedWord Γ W`. -/
theorem isReducedWord_def (Γ : SimpleGraph V) {G : V → Type*} [∀ v, One (G v)]
    (W : List (Syllable G)) :
    IsReducedWord Γ W ↔
      ∀ i j : Fin W.length, i < j → (W[i]).1 = (W[j]).1 →
        ∃ k : Fin W.length, i < k ∧ k < j ∧ ¬ Γ.Adj (W[i]).1 (W[k]).1 :=
  Iff.rfl

/-- The empty syllable word is reduced. -/
@[simp] theorem isReducedWord_nil (Γ : SimpleGraph V) {G : V → Type*} [∀ v, One (G v)] :
    IsReducedWord Γ ([] : List (Syllable G)) := fun i ↦ Fin.elim0 i

/-- Every single-syllable word is reduced. -/
@[simp] theorem isReducedWord_singleton (Γ : SimpleGraph V) {G : V → Type*} [∀ v, One (G v)]
    (s : Syllable G) : IsReducedWord Γ [s] := by
  intro i j hij; have : i.val < 1 := i.isLt; have : j.val < 1 :=
    j.isLt; change i.val < j.val at hij; omega

section ShuffleLemmas

variable {Γ : SimpleGraph V} {G : V → Type*} [∀ v, One (G v)]

/-- `ShuffleStep Γ` is symmetric. -/
theorem ShuffleStep.symm {W₁ W₂ : List (Syllable G)} : ShuffleStep Γ W₁ W₂ → ShuffleStep Γ W₂ W₁
  | .swap pre suf s t hadj => .swap pre suf t s hadj.symm

/-- `ShuffleStep Γ` is preserved by prepending a syllable. -/
theorem ShuffleStep.cons (a : Syllable G) {W₁ W₂ : List (Syllable G)} :
    ShuffleStep Γ W₁ W₂ → ShuffleStep Γ (a :: W₁) (a :: W₂)
  | .swap pre suf s t hadj => by simpa using ShuffleStep.swap (a :: pre) suf s t hadj

/-- `ShuffleStep Γ` is preserved by appending a suffix word on the right. -/
theorem ShuffleStep.append_right (R : List (Syllable G)) {W₁ W₂ : List (Syllable G)} :
    ShuffleStep Γ W₁ W₂ → ShuffleStep Γ (W₁ ++ R) (W₂ ++ R)
  | .swap pre suf s t hadj => by
      simpa only [List.append_assoc, List.cons_append] using ShuffleStep.swap pre (suf ++ R) s t
        hadj

/-- An elementary shuffle yields a list permutation. -/
theorem ShuffleStep.perm {W₁ W₂ : List (Syllable G)} : ShuffleStep Γ W₁ W₂ → W₁.Perm W₂
  | .swap pre suf s t _ => List.Perm.append_left pre (List.Perm.swap t s suf)

/-- Reflexivity of `ShuffleEquiv Γ`. -/
@[refl] theorem ShuffleEquiv.refl (W : List (Syllable G)) :
    ShuffleEquiv Γ W W := Relation.EqvGen.refl W

/-- Inclusion of an elementary shuffle into `ShuffleEquiv Γ`. -/
theorem ShuffleEquiv.of_step {W₁ W₂ : List (Syllable G)} (h : ShuffleStep Γ W₁ W₂) :
    ShuffleEquiv Γ W₁ W₂ := .rel _ _ h

/-- Symmetry of `ShuffleEquiv Γ`. -/
@[symm] theorem ShuffleEquiv.symm {W₁ W₂ : List (Syllable G)} (h : ShuffleEquiv Γ W₁ W₂) :
    ShuffleEquiv Γ W₂ W₁ := Relation.EqvGen.symm _ _ h

/-- Transitivity of `ShuffleEquiv Γ`. -/
@[trans] theorem ShuffleEquiv.trans {W₁ W₂ W₃ : List (Syllable G)} (h₁ : ShuffleEquiv Γ W₁ W₂)
    (h₂ : ShuffleEquiv Γ W₂ W₃) : ShuffleEquiv Γ W₁ W₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- `ShuffleEquiv Γ` coincides with the reflexive-transitive closure of `ShuffleStep Γ`. -/
theorem shuffleEquiv_iff_reflTransGen {W₁ W₂ : List (Syllable G)} :
    ShuffleEquiv Γ W₁ W₂ ↔ Relation.ReflTransGen (ShuffleStep Γ) W₁ W₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ hs => exact .single hs
    | refl _ => exact .refl
    | symm _ _ _ ih =>
      clear * - ih; induction ih with
      | refl => exact .refl
      | tail _ hstep ih₂ => exact (Relation.ReflTransGen.single hstep.symm).trans ih₂
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · induction h with | refl => exact .refl _ | tail _ hstep ih => exact ih.trans (.of_step hstep)

/-- Prepending a syllable preserves `ShuffleEquiv Γ`. -/
theorem ShuffleEquiv.cons (a : Syllable G) {W₁ W₂ : List (Syllable G)} (h : ShuffleEquiv Γ W₁ W₂) :
    ShuffleEquiv Γ (a :: W₁) (a :: W₂) := by
  induction h with
  | rel _ _ hs => exact .of_step (hs.cons a)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Appending a prefix word on the left preserves `ShuffleEquiv Γ`. -/
theorem ShuffleEquiv.append_left (L : List (Syllable G)) {W₁ W₂ : List (Syllable G)}
    (h : ShuffleEquiv Γ W₁ W₂) : ShuffleEquiv Γ (L ++ W₁) (L ++ W₂) := by
  induction L with | nil => simpa using h | cons a _ ih => simpa using ih.cons a

/-- Appending a suffix word on the right preserves `ShuffleEquiv Γ`. -/
theorem ShuffleEquiv.append_right (R : List (Syllable G)) {W₁ W₂ : List (Syllable G)}
    (h : ShuffleEquiv Γ W₁ W₂) : ShuffleEquiv Γ (W₁ ++ R) (W₂ ++ R) := by
  induction h with
  | rel _ _ hs => exact .of_step (hs.append_right R)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Concatenation respects `ShuffleEquiv Γ` in both arguments. -/
theorem ShuffleEquiv.append {A₁ A₂ B₁ B₂ : List (Syllable G)} (hA : ShuffleEquiv Γ A₁ A₂)
    (hB : ShuffleEquiv Γ B₁ B₂) : ShuffleEquiv Γ (A₁ ++ B₁) (A₂ ++ B₂) :=
  (hA.append_right B₁).trans (hB.append_left A₂)

/-- Shuffle-equivalent syllable words are permutations of one another. -/
theorem ShuffleEquiv.perm {W₁ W₂ : List (Syllable G)} (h : ShuffleEquiv Γ W₁ W₂) : W₁.Perm W₂ := by
  induction h with
  | rel _ _ hs => exact hs.perm
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Shuffle-equivalent syllable words have the same length. -/
theorem ShuffleEquiv.length_eq {W₁ W₂ : List (Syllable G)} (h : ShuffleEquiv Γ W₁ W₂) :
    W₁.length = W₂.length := h.perm.length_eq

/-- Only the empty word is shuffle-equivalent to `[]`. -/
@[simp] theorem shuffleEquiv_nil_iff {W : List (Syllable G)} : ShuffleEquiv Γ [] W ↔ W = [] :=
  ⟨fun h ↦ List.eq_nil_of_length_eq_zero h.length_eq.symm, by rintro rfl; exact .refl []⟩

/-- Moving a syllable `s` past a prefix `pre` of adjacent-vertex syllables preserves shuffle
equivalence. -/
theorem shuffleEquiv_cons_append_of_adj (s : Syllable G) {pre : List (Syllable G)}
    (suf : List (Syllable G)) (hpre : ∀ a ∈ pre, Γ.Adj s.1 a.1) :
    ShuffleEquiv Γ (s :: (pre ++ suf)) (pre ++ s :: suf) := by
  induction pre with
  | nil => exact .refl _
  | cons a pre ih =>
    refine (ShuffleEquiv.of_step (.swap [] (pre ++ suf) s a (hpre a List.mem_cons_self))).trans ?_
    simpa using (ih fun b hb ↦ hpre b (List.mem_cons_of_mem a hb)).cons a

private lemma split_swap_aux {s x y : Syllable G} {hadj : Γ.Adj x.1 y.1}
    {A B pre suf : List (Syllable G)} (hU' : A ++ x :: y :: B = pre ++ s :: suf)
    (hpre : ∀ a ∈ pre, Γ.Adj s.1 a.1) :
    ∃ pre' suf' : List (Syllable G), A ++ y :: x :: B = pre' ++ s :: suf' ∧
      (∀ a ∈ pre', Γ.Adj s.1 a.1) ∧ ShuffleEquiv (Γ := Γ) (pre ++ suf) (pre' ++ suf') := by
  induction A generalizing pre with
  | nil =>
    rcases pre with _ | ⟨a, _ | ⟨b, pre₂⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at hU'; rcases hU' with ⟨rfl, rfl⟩
      exact ⟨[y], B, rfl, fun a ha ↦ (List.mem_singleton.mp ha) ▸ hadj, .refl _⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hU'
      rcases hU' with ⟨rfl, rfl, rfl⟩; exact ⟨[], x :: B, rfl, by simp, .refl _⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hU'
      rcases hU' with ⟨rfl, rfl, rfl⟩
      refine ⟨y :: x :: pre₂, suf, rfl, fun c hc ↦ hpre c (by simp at hc ⊢; tauto), ?_⟩
      simpa using ShuffleEquiv.of_step (.swap [] (pre₂ ++ suf) x y hadj)
  | cons c A ih =>
    rcases pre with _ | ⟨a, pre₁⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hU'
      rcases hU' with ⟨rfl, rfl⟩
      exact ⟨[], A ++ y :: x :: B, rfl, by simp, by simpa using .of_step (.swap A B x y hadj)⟩
    · simp only [List.cons_append, List.cons.injEq] at hU'; rcases hU' with ⟨rfl, hrest⟩
      obtain ⟨pre', suf', heq', hpre', hsh'⟩ := ih hrest fun d hd ↦ hpre d (List.mem_cons_of_mem _
        hd)
      exact ⟨_ :: pre', suf', by simp [heq'], fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸
        hpre _ List.mem_cons_self) (hpre' d), hsh'.cons _⟩

/-- Characterization of `ShuffleEquiv Γ (s :: U) U'` by splitting `U'` around an occurrence of `s`
preceded only by syllables adjacent to `s.1`. -/
theorem shuffleEquiv_cons_iff {s : Syllable G} {U U' : List (Syllable G)} :
    ShuffleEquiv Γ (s :: U) U' ↔
      ∃ pre suf : List (Syllable G), U' = pre ++ s :: suf ∧
        (∀ a ∈ pre, Γ.Adj s.1 a.1) ∧ ShuffleEquiv Γ U (pre ++ suf) := by
  refine ⟨fun h ↦ ?_, fun ⟨pre, suf, hU', hpre, hsh⟩ ↦ hU' ▸ (hsh.cons s).trans
    (shuffleEquiv_cons_append_of_adj s suf hpre)⟩
  rw [shuffleEquiv_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨[], U, rfl, by simp, .refl U⟩
  | tail _ hstep ih =>
    rcases ih with ⟨pre, suf, hU', hpre, hsh⟩; rcases hstep with ⟨A, B, x, y, hadj⟩
    obtain ⟨pre', suf', hU'', hpre', hsh'⟩ := split_swap_aux (hadj := hadj) hU' hpre
    exact ⟨pre', suf', hU'', hpre', hsh.trans hsh'⟩

/-- Cancellation of leading equal-vertex syllables under `ShuffleEquiv Γ`. -/
theorem shuffleEquiv_cons_cons_of_fst_eq {s s' : Syllable G} {U U' : List (Syllable G)}
    (hv : s'.1 = s.1) (h : ShuffleEquiv Γ (s :: U) (s' :: U')) :
    s = s' ∧ ShuffleEquiv Γ U U' := by
  obtain ⟨_ | ⟨_, _⟩, _, heq, hpre, hsh⟩ := shuffleEquiv_cons_iff.mp h
  · obtain ⟨rfl, rfl⟩ := List.cons.inj heq; exact ⟨rfl, hsh⟩
  · obtain ⟨rfl, _⟩ := List.cons.inj heq
    exact (Γ.loopless.irrefl s.1 (hv ▸ hpre s' List.mem_cons_self)).elim

/-- **Token-Deletion Cancellation Lemma**: if `s :: U` is shuffle-equivalent to `U'`, then the
positions in `U'` of vertex `s.1` have a least index `q`, with `U'[q] = s` and `ShuffleEquiv Γ U
(U'.eraseIdx q)`. -/
theorem exists_isLeast_eraseIdx_of_shuffleEquiv_cons {s : Syllable G} {U U' : List (Syllable G)}
    (h : ShuffleEquiv Γ (s :: U) U') :
    ∃ q : Fin U'.length, IsLeast {r : Fin U'.length | (U'[r]).1 = s.1} q ∧ U'[q] = s ∧
      (∀ r : Fin U'.length, r < q →
        Γ.Adj s.1 (U'[r]).1) ∧ ShuffleEquiv Γ U (U'.eraseIdx q.val) := by
  rcases shuffleEquiv_cons_iff.mp h with ⟨pre, suf, rfl, hpre, hsh⟩
  refine ⟨⟨pre.length, by simp⟩, ⟨by simp, fun r hr ↦ ?_⟩, by simp, fun r hr ↦ ?_, by
    simpa [List.eraseIdx_append_of_length_le (Nat.le_refl pre.length)] using hsh⟩
  · by_contra hlt; have hlt' : r.val < pre.length := Nat.lt_of_not_ge hlt
    have hmem : (pre ++ s :: suf)[r.val] ∈ pre := by
      rw [List.getElem_append_left hlt']; exact List.getElem_mem hlt'
    exact (hpre _ hmem).ne' hr
  · have hlt' : r.val < pre.length := hr; change Γ.Adj s.1 (pre ++ s :: suf)[r.val].1
    rw [List.getElem_append_left hlt']; exact hpre _ (List.getElem_mem hlt')

/-- Dropping the leading syllable of a reduced word preserves reducedness. -/
theorem IsReducedWord.tail {s : Syllable G} {W : List (Syllable G)}
    (hW : IsReducedWord Γ (s :: W)) : IsReducedWord Γ W := fun i j hij hv ↦ by
  obtain ⟨k, hik, hkj, hnotadj⟩ := hW i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hv
  cases k using Fin.cases with
  | zero => exact (Nat.not_lt_zero _ hik).elim
  | succ k' => exact ⟨k', Fin.succ_lt_succ_iff.mp hik, Fin.succ_lt_succ_iff.mp hkj, hnotadj⟩

/-- Suffixes of reduced words are reduced. -/
theorem IsReducedWord.of_isSuffix {W₁ W₂ : List (Syllable G)} (hsuf : W₁ <:+ W₂)
    (hW : IsReducedWord Γ W₂) : IsReducedWord Γ W₁ := by
  rcases hsuf with ⟨pre, rfl⟩
  induction pre with | nil => exact hW | cons _ _ ih => exact ih hW.tail

/-- Prefixes of reduced words are reduced. -/
theorem IsReducedWord.of_isPrefix {W₁ W₂ : List (Syllable G)} (hpre : W₁ <+: W₂)
    (hW : IsReducedWord Γ W₂) : IsReducedWord Γ W₁ := by
  rcases hpre with ⟨suf, rfl⟩; intro i j hij hv
  let i' : Fin (W₁ ++ suf).length := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by simp)⟩
  let j' : Fin (W₁ ++ suf).length := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by simp)⟩
  have hgi : (W₁ ++ suf)[i'] = W₁[i] := List.getElem_append_left i.isLt
  have hgj : (W₁ ++ suf)[j'] = W₁[j] := List.getElem_append_left j.isLt
  obtain ⟨k, hik, hkj, hnotadj⟩ := hW i' j' hij (by simpa [hgi, hgj] using hv)
  have hk_lt : k.val < W₁.length := Nat.lt_trans hkj j.isLt
  exact ⟨⟨k.val, hk_lt⟩, hik, hkj, by simpa [hgi, List.getElem_append_left hk_lt] using hnotadj⟩

/-- Contiguous subwords (`List.IsInfix`) of reduced words are reduced. -/
theorem IsReducedWord.of_isInfix {W₁ W₂ : List (Syllable G)} (hinf : W₁ <:+: W₂)
    (hW : IsReducedWord Γ W₂) : IsReducedWord Γ W₁ := by
  rcases hinf with ⟨pre, suf, rfl⟩; exact (hW.of_isPrefix ⟨suf, rfl⟩).of_isSuffix ⟨pre, rfl⟩

/-- Adjacent syllables in a reduced word lie over distinct vertices. -/
theorem IsReducedWord.isChain {W : List (Syllable G)} (hW : IsReducedWord Γ W) :
    W.IsChain fun s t ↦ s.1 ≠ t.1 := by
  induction W with
  | nil => exact .nil
  | cons s W ih =>
    rcases W with _ | ⟨t, W'⟩
    · exact .singleton s
    · refine .cons_cons (fun hst ↦ ?_) (ih hW.tail)
      obtain ⟨k, hk0, hk1, _⟩ := hW ⟨0, by simp⟩ ⟨1, by simp⟩ Nat.zero_lt_one hst
      change 0 < k.val at hk0; change k.val < 1 at hk1; omega

/-- Inductive characterization of `IsReducedWord Γ (s :: U)` in terms of `ShuffleEquiv`. -/
theorem isReducedWord_cons_iff_not_exists_shuffleEquiv {s : Syllable G} {U : List (Syllable G)} :
    IsReducedWord Γ (s :: U) ↔
      IsReducedWord Γ U ∧ ¬ ∃ (t : Syllable G) (Z : List (Syllable G)),
        t.1 = s.1 ∧ ShuffleEquiv Γ U (t :: Z) := by
  refine ⟨fun h ↦ ⟨h.tail, fun ⟨t, Z, htv, hsh⟩ ↦ ?_⟩, fun ⟨hU, hno⟩ i j hij hv ↦ ?_⟩
  · rcases shuffleEquiv_cons_iff.mp hsh.symm with ⟨pre, suf, rfl, hpre, _⟩
    obtain ⟨k, hk0, hkj, hnotadj⟩ := h ⟨0, by simp⟩ ⟨pre.length + 1, by simp⟩ (Nat.succ_pos _) (by
      simp [htv])
    cases k using Fin.cases with
    | zero => exact Nat.lt_irrefl 0 hk0
    | succ k' =>
      have hk'_lt : k'.val < pre.length := Nat.lt_of_succ_lt_succ hkj
      have hgk : (s :: (pre ++ t :: suf))[k'.succ] = pre[k'.val] := List.getElem_append_left hk'_lt
      exact hnotadj (by simpa [hgk] using (htv ▸ hpre _ (List.getElem_mem hk'_lt)))
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (Nat.lt_irrefl 0 hij).elim
      | succ j' =>
        classical by_contra! hall; apply hno
        have hsp : U = U.take j'.val ++ U[j'.val] :: U.drop (j'.val + 1) := by
          simp [List.take_append_drop]
        refine ⟨U[j'.val], U.take j'.val ++ U.drop (j'.val + 1), by simpa using hv.symm,
          (shuffleEquiv_cons_iff.mpr ⟨U.take j'.val, U.drop (j'.val + 1), hsp, fun a ha ↦ ?_, .refl
          _⟩).symm⟩
        obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp ha
        have hk'_lt : k' < j'.val := by
          simpa [List.length_take, Nat.min_eq_left j'.isLt.le] using hk'
        rw [show (U.take j'.val)[k'] = U[k'] from List.getElem_take]
        simpa [show (U[j'.val]).1 = s.1 by simpa using hv.symm] using hall ⟨k' + 1, Nat.succ_lt_succ
          (hk'_lt.trans j'.isLt)⟩ (Nat.succ_pos _) (Nat.succ_lt_succ hk'_lt)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ hij).elim
      | succ j' =>
        obtain ⟨k', hik', hkj', hnotadj⟩ := hU i' j' (Fin.succ_lt_succ_iff.mp hij) hv
        exact ⟨k'.succ, Fin.succ_lt_succ_iff.mpr hik', Fin.succ_lt_succ_iff.mpr hkj', hnotadj⟩

/-- Reducedness is preserved by a single `ShuffleStep Γ`. -/
theorem ShuffleStep.isReducedWord {W₁ W₂ : List (Syllable G)} (hstep : ShuffleStep Γ W₁ W₂)
    (hW : IsReducedWord Γ W₁) : IsReducedWord Γ W₂ := by
  rcases hstep with ⟨pre, suf, s, t, hadj⟩
  induction pre with
  | nil =>
    simp only [List.nil_append, isReducedWord_cons_iff_not_exists_shuffleEquiv] at hW ⊢
    rcases hW with ⟨⟨hsuf, hno_t⟩, hno_s⟩
    refine ⟨⟨hsuf, fun ⟨x, Z, hxv, hsh⟩ ↦ hno_s ⟨x, t :: Z, hxv, (hsh.cons t).trans (.of_step (.swap
      [] Z t x (hxv ▸ hadj.symm)))⟩⟩, fun ⟨y, Z, hyv, hsh⟩ ↦ ?_⟩
    obtain ⟨_ | ⟨_, pre'⟩, suf', heq, _, hsh'⟩ := shuffleEquiv_cons_iff.mp hsh
    · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hadj.ne hyv
    · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hno_t ⟨y, pre' ++ suf', hyv, hsh'⟩
  | cons _ pre ih =>
    simp only [List.cons_append, isReducedWord_cons_iff_not_exists_shuffleEquiv] at hW ⊢
    exact ⟨ih hW.1, fun ⟨x, Z, hxv, hsh⟩ ↦ hW.2 ⟨x, Z, hxv, (ShuffleEquiv.of_step (.swap pre suf s t
      hadj)).trans hsh⟩⟩

/-- Reducedness is invariant under shuffle equivalence (`≡_sh`-saturation of `R`). -/
theorem ShuffleEquiv.isReducedWord_iff {W₁ W₂ : List (Syllable G)} (h : ShuffleEquiv Γ W₁ W₂) :
    IsReducedWord Γ W₁ ↔ IsReducedWord Γ W₂ := by
  rw [shuffleEquiv_iff_reflTransGen] at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans ⟨hstep.isReducedWord, hstep.symm.isReducedWord⟩

/-- **Shuffle Characterization of Reduced Words**: `W` is reduced iff every shuffle-equivalent word
`W'` has distinct vertices on adjacent syllables. -/
theorem isReducedWord_iff_forall_shuffleEquiv_isChain {W : List (Syllable G)} :
    IsReducedWord Γ W ↔ ∀ W', ShuffleEquiv Γ W W' → W'.IsChain fun s t ↦ s.1 ≠ t.1 := by
  refine ⟨fun hW _ hsh ↦ ((hsh.isReducedWord_iff).mp hW).isChain, ?_⟩
  induction W with
  | nil => intro _; exact isReducedWord_nil Γ
  | cons s U ih =>
    intro hall; rw [isReducedWord_cons_iff_not_exists_shuffleEquiv]
    refine ⟨ih fun U' hsh ↦ (hall (s :: U') (hsh.cons s)).tail, fun ⟨t, Z, htv, hsh⟩ ↦ ?_⟩
    cases hall (s :: t :: Z) (hsh.cons s) with | cons_cons hne _ => exact hne htv.symm

end ShuffleLemmas

section EvalAndReduction

variable {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

/-- Elementary shuffles preserve `evalWord Γ`. -/
theorem ShuffleStep.evalWord_eq {W₁ W₂ : List (Syllable G)} :
    ShuffleStep Γ W₁ W₂ → evalWord Γ W₁ = evalWord Γ W₂
  | .swap pre suf s t hadj => by
    simp only [evalWord_append, evalWord_cons, ← mul_assoc]
    rw [mul_assoc (evalWord Γ pre), of_mul_of_comm hadj, ← mul_assoc]

/-- Shuffle-equivalent syllable words evaluate to the same element of `GraphProduct Γ G`. -/
theorem ShuffleEquiv.evalWord_eq {W₁ W₂ : List (Syllable G)} (h : ShuffleEquiv Γ W₁ W₂) :
    evalWord Γ W₁ = evalWord Γ W₂ := by
  induction h with
  | rel _ _ hs => exact hs.evalWord_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma not_isChain_split {W : List (Syllable G)} (h : ¬ W.IsChain fun s t ↦ s.1 ≠ t.1) :
    ∃ (pre : List (Syllable G)) (s t : Syllable G) (suf : List (Syllable G)),
      W = pre ++ s :: t :: suf ∧ s.1 = t.1 := by
  induction W with
  | nil => exact (h .nil).elim
  | cons a W ih =>
    rcases W with _ | ⟨b, W'⟩
    · exact (h (.singleton a)).elim
    · classical
      if hab : a.1 = b.1 then exact ⟨[], a, b, W', rfl, hab⟩
      else
        obtain ⟨pre, s, t, suf, heq, hst⟩ := ih fun hc ↦ h (.cons_cons hab hc)
        exact ⟨a :: pre, s, t, suf, by simp [heq], hst⟩

/-- Every syllable word `W` admits a reduced word `W'` with `W'.length ≤ W.length` evaluating to
the same element of `GraphProduct Γ G`. -/
theorem exists_isReducedWord_le_length_evalWord_eq (W : List (Syllable G)) :
    ∃ W' : List (Syllable G), IsReducedWord Γ W' ∧ W'.length ≤ W.length ∧
      evalWord Γ W' = evalWord Γ W := by classical
  suffices ∀ n : ℕ, ∀ W : List (Syllable G), W.length = n → ∃ W' : List (Syllable G),
      IsReducedWord Γ W' ∧ W'.length ≤ W.length ∧ evalWord Γ W' = evalWord Γ W from
    this W.length W rfl
  intro n; refine Nat.strong_induction_on n fun n ih W hlen ↦ ?_
  if hred : IsReducedWord Γ W then exact ⟨W, hred, Nat.le_refl _, rfl⟩
  else
    rw [isReducedWord_iff_forall_shuffleEquiv_isChain] at hred; push Not at hred
    obtain ⟨W₁, hsh, hnotchain⟩ := hred
    obtain ⟨pre, ⟨v, x, _⟩, ⟨v', y, _⟩, suf, hW₁, hv⟩ := not_isChain_split hnotchain
    dsimp only at hv; subst hv; have hlen₁ : W₁.length = n := hsh.length_eq.symm.trans hlen
    if hxy : x * y = 1 then
      have hlt : (pre ++ suf).length < n := by simp [← hlen₁, hW₁]
      obtain ⟨W', hW', hlen', heval'⟩ := ih _ hlt (pre ++ suf) rfl
      exact ⟨W', hW', hlen'.trans (hlen ▸ hlt).le, heval'.trans <| by
        rw [← hsh.symm.evalWord_eq, hW₁]; simp [← mul_assoc, ← map_mul, hxy]⟩
    else
      let W₂ := pre ++ ⟨v, ⟨x * y, hxy⟩⟩ :: suf
      have hlt : W₂.length < n := by simp [W₂, ← hlen₁, hW₁]
      obtain ⟨W', hW', hlen', heval'⟩ := ih W₂.length hlt W₂ rfl
      exact ⟨W', hW', hlen'.trans (hlen ▸ hlt).le, heval'.trans <| by
        rw [← hsh.symm.evalWord_eq, hW₁]
        simp only [W₂, evalWord_append, evalWord_cons, map_mul, mul_assoc]⟩

/-- Every element of `GraphProduct Γ G` is the evaluation of at least one reduced syllable word. -/
theorem exists_isReducedWord_evalWord_eq (g : GraphProduct Γ G) :
    ∃ W : List (Syllable G), IsReducedWord Γ W ∧ evalWord Γ W = g := by
  have ⟨W₀, hW₀⟩ : ∃ W : List (Syllable G), evalWord Γ W = g := by
    induction g using induction_left with
    | one => exact ⟨[], rfl⟩
    | mul_of v x _ ih =>
      obtain ⟨W, rfl⟩ := ih; classical
      exact if hx : x = 1 then ⟨W, by simp [hx]⟩ else ⟨⟨v, ⟨x, hx⟩⟩ :: W, rfl⟩
  obtain ⟨W', hW', _, heval⟩ := exists_isReducedWord_le_length_evalWord_eq (Γ := Γ) W₀
  exact ⟨W', hW', heval.trans hW₀⟩

end EvalAndReduction

end Syllables

end GraphProduct

end SimpleGraph
