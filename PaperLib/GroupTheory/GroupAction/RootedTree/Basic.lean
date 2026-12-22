module

public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Full Rooted Tree Automorphisms, Vertex Sections, and Wreath Recursion

This module develops the core theory of automorphisms of regular rooted trees $X^*$ of finite
words over an alphabet $X$ and their canonical permutation wreath product recursion, building on
Layer 2 permutation wreath products (`TauCeti.WreathProduct`):

1. **Full rooted tree automorphisms and vertex sections (`TreeAut X`)**:
   Length- and prefix-preserving permutations of `List X` (`IsTreeAutPerm`), the automorphism group
   `TreeAut X` with `EquivLike`, `Nontrivial`, and `MulAction` instances on words and fixed-length
   vectors `List.Vector X n`, unique vertex sections `TreeAut.restrict` and single-letter sections
   `TreeAut.restrictLetter` satisfying the section cocycle laws, and level action homomorphisms
   `TreeAut.levelHom` and `TreeAut.firstLevelHom`.
2. **Canonical wreath product isomorphism (`TreeAut.wreathMulEquiv`)**:
   Reconstruction of tree automorphisms from a root permutation and first-level sections via
   `TreeAut.wreathMk`, yielding the canonical group isomorphism
   `TreeAut.wreathMulEquiv : TreeAut X ≃* TauCeti.WreathProduct (TreeAut X) X`.

Spherically transitive odometers, invertible Mealy automata, and self-similar subgroups are
developed in `PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar`.

## Main declarations

- `List.Vector.singletonEquiv`, `List.Vector.eq_of_length_zero`, `IsTreeAutPerm`,
  `treeAutSubgroup`, `TreeAut`, `TreeAut.instNontrivial`, `exists_ne_one_isTreeAutPerm`,
  `TreeAut.restrict`, `TreeAut.restrictLetter`, `TreeAut.levelHom`, `TreeAut.firstLevelPerm`,
  `TreeAut.firstLevelHom`
- `TreeAut.wreathMk`, `TreeAut.wreathMulEquiv`

## References

* Ruslan Skuratovskii, *Normal subgroups of iterated wreath products of symmetric groups and
  alternating with symmetric groups*, arXiv:2108.03752 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### 1. Full Rooted Tree Automorphisms and Vertex Sections -/

section RootedTreeAutomorphisms

/-- The canonical bijection $X \simeq X^1$ identifying each letter with a length-$1$ word in
`List.Vector X 1`. -/
@[simps]
def List.Vector.singletonEquiv {X : Type*} : X ≃ List.Vector X 1 where
  toFun x := ⟨[x], rfl⟩
  invFun w := w.head
  left_inv _ := rfl
  right_inv w := by
    obtain ⟨x, v, rfl⟩ := List.Vector.exists_eq_cons w
    rw [Subsingleton.elim v .nil]
    rfl

/-- Converting `List.Vector.singletonEquiv x` to a list yields `[x]`. -/
@[simp, grind =]
theorem List.Vector.toList_singletonEquiv {X : Type*} (x : X) :
    (List.Vector.singletonEquiv x).toList = [x] := rfl

/-- Any two vectors of length $n = 0$ over $X$ are equal. -/
theorem List.Vector.eq_of_length_zero {X : Type*} {n : ℕ} (hn : n = 0)
    (u v : List.Vector X n) : u = v :=
  List.Vector.eq _ _ <|
    (List.length_eq_zero_iff.mp (u.toList_length.trans hn)).trans
      (List.length_eq_zero_iff.mp (v.toList_length.trans hn)).symm

/-- A permutation $g \in \mathrm{Sym}(X^*)$ of finite words over $X$ is a rooted tree automorphism
if it preserves word lengths and the prefix relation `List.IsPrefix`. -/
def IsTreeAutPerm {X : Type*} (g : Equiv.Perm (List X)) : Prop :=
  (∀ v : List X, (g v).length = v.length) ∧ ∀ ⦃v w : List X⦄, v <+: w → g v <+: g w

/-- Definitional unfolding of `IsTreeAutPerm g`. -/
theorem isTreeAutPerm_def {X : Type*} (g : Equiv.Perm (List X)) :
    IsTreeAutPerm g =
      ((∀ v : List X, (g v).length = v.length) ∧ ∀ ⦃v w : List X⦄, v <+: w → g v <+: g w) := rfl

/-- `IsTreeAutPerm g` holds iff `g` preserves word lengths and prefixes on `List X`. -/
@[grind =]
theorem isTreeAutPerm_iff {X : Type*} {g : Equiv.Perm (List X)} :
    IsTreeAutPerm g ↔
      (∀ v : List X, (g v).length = v.length) ∧ ∀ ⦃v w : List X⦄, v <+: w → g v <+: g w :=
  Iff.rfl

/-- The identity permutation of `List X` is a rooted tree automorphism. -/
theorem isTreeAutPerm_one {X : Type*} : IsTreeAutPerm (1 : Equiv.Perm (List X)) :=
  ⟨fun _ ↦ rfl, fun _ _ h ↦ h⟩

/-- Swapping $[]$ and $[0]$ in `List (Fin 2)` does not preserve word length and is therefore not a
rooted tree automorphism. -/
theorem not_isTreeAutPerm_swap_nil_singleton :
    ¬ IsTreeAutPerm (Equiv.swap ([] : List (Fin 2)) [0]) := fun h ↦ by
  have hlen := h.1 []
  simp at hlen

/-- Subgroup $\mathrm{Aut}(X^*) \le \mathrm{Sym}(X^*)$ of length- and prefix-preserving
permutations of `List X`. -/
def treeAutSubgroup (X : Type*) : Subgroup (Equiv.Perm (List X)) where
  carrier := {g | IsTreeAutPerm g}
  one_mem' := isTreeAutPerm_one
  mul_mem' hg hh := ⟨fun v ↦ (hg.1 _).trans (hh.1 v), fun _ _ hvw ↦ hg.2 (hh.2 hvw)⟩
  inv_mem' {g} hg := by
    refine ⟨fun v ↦ by simpa using (hg.1 (g⁻¹ v)).symm, fun v w hvw ↦ ?_⟩
    have hlen_v : (g⁻¹ v).length = v.length := by simpa using (hg.1 (g⁻¹ v)).symm
    have hle : (g⁻¹ v).length ≤ (g⁻¹ w).length := by
      rw [hlen_v, show (g⁻¹ w).length = w.length by simpa using (hg.1 (g⁻¹ w)).symm]
      exact hvw.length_le
    set u := (g⁻¹ w).take (g⁻¹ v).length
    have hgu_pref : g u <+: w := by simpa [u] using hg.2 (List.take_prefix (g⁻¹ v).length (g⁻¹ w))
    have hgu_eq : g u = v := by
      rw [List.prefix_iff_eq_take] at hgu_pref hvw
      rw [hgu_pref, hg.1, List.length_take, Nat.min_eq_left hle, hlen_v, ← hvw]
    exact (show u = g⁻¹ v from g.injective (by simpa using hgu_eq)) ▸ List.take_prefix _ _

/-- Membership in `treeAutSubgroup X` holds iff `IsTreeAutPerm g`. -/
@[simp, grind =]
theorem mem_treeAutSubgroup_iff {X : Type*} {g : Equiv.Perm (List X)} :
    g ∈ treeAutSubgroup X ↔ IsTreeAutPerm g := Iff.rfl

/-- Group $\mathrm{Aut}(X^*)$ of automorphisms of the regular rooted tree $X^*$ of finite words
over an alphabet $X$. -/
def TreeAut (X : Type*) : Type _ := ↥(treeAutSubgroup X)

namespace TreeAut

variable {X : Type*}

/-- Group structure on `TreeAut X`, where multiplication is composition of automorphisms. -/
instance instGroup : Group (TreeAut X) := Subgroup.toGroup (treeAutSubgroup X)

/-- Inhabited instance on `TreeAut X`, witnessed by the identity automorphism. -/
instance instInhabited : Inhabited (TreeAut X) := ⟨1⟩

/-- Equivalence-like coercion of a rooted tree automorphism as a bijection of `List X`. -/
instance instEquivLike : EquivLike (TreeAut X) (List X) (List X) where
  coe g := g.val
  inv g := g.val.symm
  left_inv g := g.val.left_inv
  right_inv g := g.val.right_inv
  coe_injective' _ _ heq _ := Subtype.ext (Equiv.ext (congrFun heq))

/-- Coercion of a rooted tree automorphism to a function `List X → List X`. -/
instance instFunLike : FunLike (TreeAut X) (List X) (List X) := EquivLike.toFunLike

/-- Canonical subgroup inclusion homomorphism `TreeAut X →* Equiv.Perm (List X)`. -/
def toPerm : TreeAut X →* Equiv.Perm (List X) := (treeAutSubgroup X).subtype

/-- Definitional unfolding of `toPerm g` as `g.1`. -/
theorem toPerm_def (g : TreeAut X) : toPerm g = g.val := rfl

/-- Evaluation of `toPerm g` at `v` coincides with `g v`. -/
@[simp, grind =]
theorem toPerm_apply (g : TreeAut X) (v : List X) : toPerm g v = g v := rfl

/-- The inclusion `TreeAut.toPerm` into `Equiv.Perm (List X)` is injective. -/
theorem toPerm_injective : Function.Injective (toPerm (X := X)) := Subtype.val_injective

/-- Natural left multiplication action of `TreeAut X` on finite words `List X`. -/
instance instMulActionList : MulAction (TreeAut X) (List X) where
  smul g v := g v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The `TreeAut X`-action on `List X` acts by `g v`. -/
@[simp, grind =]
theorem smul_list_apply (g : TreeAut X) (v : List X) : g • v = g v := rfl

/-- Extensionality for `TreeAut X` via pointwise equality on `List X`. -/
@[ext]
theorem ext {g h : TreeAut X} (H : ∀ v : List X, g v = h v) : g = h := DFunLike.ext g h H

/-- The identity rooted tree automorphism fixes every word. -/
@[simp, grind =]
theorem one_apply (v : List X) : (1 : TreeAut X) v = v := rfl

/-- Multiplication in `TreeAut X` acts by composition on `List X`. -/
@[simp, grind =]
theorem mul_apply (g h : TreeAut X) (v : List X) : (g * h) v = g (h v) := rfl

/-- Inversion in `TreeAut X` acts by `(toPerm g)⁻¹`. -/
theorem inv_apply (g : TreeAut X) (v : List X) : g⁻¹ v = (toPerm g)⁻¹ v := rfl

/-- Left inverse cancellation `g⁻¹ (g v) = v` for `TreeAut X`. -/
@[simp, grind =]
theorem inv_apply_self (g : TreeAut X) (v : List X) : g⁻¹ (g v) = v := g.val.symm_apply_apply v

/-- Right inverse cancellation `g (g⁻¹ v) = v` for `TreeAut X`. -/
@[simp, grind =]
theorem apply_inv_self (g : TreeAut X) (v : List X) : g (g⁻¹ v) = v := g.val.apply_symm_apply v

/-- `g⁻¹ u = v` holds iff `u = g v`. -/
theorem inv_apply_eq_iff (g : TreeAut X) {u v : List X} : g⁻¹ u = v ↔ u = g v := g.val.symm_apply_eq

/-- `g u = v` holds iff `u = g⁻¹ v`. -/
theorem apply_eq_iff_eq_inv_apply (g : TreeAut X) {u v : List X} : g u = v ↔ u = g⁻¹ v :=
  g.val.eq_symm_apply.symm

/-- Every rooted tree automorphism preserves word length. -/
@[simp, grind =]
theorem length_apply (g : TreeAut X) (v : List X) : (g v).length = v.length := g.property.1 v

/-- Every rooted tree automorphism fixes the root `[]`. -/
@[simp, grind =]
theorem apply_nil (g : TreeAut X) : g [] = [] := by
  rw [← List.length_eq_zero_iff, length_apply, List.length_nil]

/-- `g v = []` holds iff `v = []`. -/
@[simp, grind =]
theorem apply_eq_nil_iff (g : TreeAut X) (v : List X) : g v = [] ↔ v = [] := by
  rw [← List.length_eq_zero_iff, length_apply, List.length_eq_zero_iff]

/-- Every rooted tree automorphism preserves the prefix order on words. -/
theorem isPrefix_apply (g : TreeAut X) {v w : List X} (h : v <+: w) : g v <+: g w := g.property.2 h

/-- A rooted tree automorphism preserves and reflects the prefix order on `List X`. -/
@[simp, grind =]
theorem prefix_iff (g : TreeAut X) {v w : List X} : g v <+: g w ↔ v <+: w :=
  ⟨fun h ↦ by simpa using g⁻¹.isPrefix_apply h, fun h ↦ g.isPrefix_apply h⟩

/-- Every rooted tree automorphism is injective on `List X`. -/
theorem injective (g : TreeAut X) : Function.Injective g := EquivLike.injective g

/-- Every rooted tree automorphism is surjective on `List X`. -/
theorem surjective (g : TreeAut X) : Function.Surjective g := EquivLike.surjective g

/-- Every rooted tree automorphism is bijective on `List X`. -/
theorem bijective (g : TreeAut X) : Function.Bijective g := EquivLike.bijective g

/-- Action of $g \in \mathrm{Aut}(X^*)$ on $v w$ after stripping the length-$|v|$ prefix $g(v)$. -/
def restrictFun (g : TreeAut X) (v w : List X) : List X := (g (v ++ w)).drop v.length

/-- `g (v ++ w)` splits as `g v ++ restrictFun g v w`. -/
theorem apply_append_eq_append_restrictFun (g : TreeAut X) (v w : List X) :
    g (v ++ w) = g v ++ restrictFun g v w := by
  have hpref : g v <+: g (v ++ w) := g.isPrefix_apply (List.prefix_append v w)
  rw [List.prefix_iff_eq_take, length_apply] at hpref
  conv_lhs => rw [← List.take_append_drop v.length (g (v ++ w)), ← hpref]
  rfl

/-- Cocycle property of `restrictFun` on concatenated suffixes `w₁ ++ w₂`. -/
theorem restrictFun_append (g : TreeAut X) (v w₁ w₂ : List X) :
    restrictFun g v (w₁ ++ w₂) = restrictFun g v w₁ ++ restrictFun g (v ++ w₁) w₂ := by
  apply List.append_cancel_left (as := g v)
  rw [← apply_append_eq_append_restrictFun, ← List.append_assoc,
    apply_append_eq_append_restrictFun g (v ++ w₁) w₂,
    apply_append_eq_append_restrictFun g v w₁, List.append_assoc]

/-- Cocycle property of `restrictFun` for a product `g * h`. -/
theorem restrictFun_mul (g h : TreeAut X) (v w : List X) :
    restrictFun (g * h) v w = restrictFun g (h v) (restrictFun h v w) := by
  apply List.append_cancel_left (as := g (h v))
  rw [← apply_append_eq_append_restrictFun, ← mul_apply, ← apply_append_eq_append_restrictFun,
    mul_apply, apply_append_eq_append_restrictFun]

/-- Underlying permutation of `List X` induced by the vertex section $g|_v$. -/
def restrictPerm (g : TreeAut X) (v : List X) : Equiv.Perm (List X) where
  toFun := restrictFun g v
  invFun := restrictFun g⁻¹ (g v)
  left_inv w := by rw [← restrictFun_mul, inv_mul_cancel]; simp [restrictFun]
  right_inv w := by
    have h := restrictFun_mul g g⁻¹ (g v) w
    rw [mul_inv_cancel, inv_apply_self] at h
    simpa [restrictFun] using h.symm

/-- Vertex section $g|_v \in \mathrm{Aut}(X^*)$ uniquely determined by
$g(v w) = g(v)\,g|_v(w)$ for all $w \in X^*$. -/
def restrict (g : TreeAut X) (v : List X) : TreeAut X :=
  ⟨restrictPerm g v,
    fun w ↦ by
      have h := congrArg List.length (apply_append_eq_append_restrictFun g v w)
      rw [length_apply, List.length_append, List.length_append, length_apply] at h
      exact Nat.add_left_cancel h.symm,
    fun {_ _} ⟨u, hu⟩ ↦
      hu ▸ ⟨restrictFun g (v ++ _) u, (restrictFun_append g v _ u).symm⟩⟩

/-- Prefix-section identity $g(v w) = g(v)\,g|_v(w)$ for $g \in \mathrm{Aut}(X^*)$. -/
@[simp, grind =]
theorem apply_append (g : TreeAut X) (v w : List X) :
    g (v ++ w) = g v ++ g.restrict v w :=
  apply_append_eq_append_restrictFun g v w

/-- Evaluation of `g.restrict v` at `w` drops `v.length` letters from `g (v ++ w)`. -/
theorem restrict_apply (g : TreeAut X) (v w : List X) :
    g.restrict v w = (g (v ++ w)).drop v.length := rfl

/-- Uniqueness of the vertex section: an automorphism $h$ equals $g|_v$ if and only if
$g(v w) = g(v)\,h(w)$ for all $w \in X^*$. -/
theorem eq_restrict_iff (g : TreeAut X) (v : List X) {h : TreeAut X} :
    h = g.restrict v ↔ ∀ w : List X, g (v ++ w) = g v ++ h w :=
  ⟨fun hh w ↦ hh ▸ apply_append g v w,
    fun hh ↦ ext fun w ↦ List.append_cancel_left ((hh w).symm.trans (apply_append g v w))⟩

/-- Section at the root word $[]$ is the automorphism itself: $g|_{\emptyset} = g$. -/
@[simp, grind =]
theorem restrict_nil (g : TreeAut X) : g.restrict [] = g := by
  ext1 w; rw [restrict_apply, List.nil_append, List.length_nil, List.drop_zero]

/-- Any vertex section of the identity automorphism is the identity: $1|_v = 1$. -/
@[simp, grind =]
theorem one_restrict (v : List X) : (1 : TreeAut X).restrict v = 1 := by
  ext1 w; rw [restrict_apply, one_apply, one_apply, List.drop_left]

/-- Functoriality of vertex sections along word concatenation: $g|_{v w} = (g|_v)|_w$. -/
@[simp, grind =]
theorem restrict_append (g : TreeAut X) (v w : List X) :
    g.restrict (v ++ w) = (g.restrict v).restrict w := by
  ext1 u
  apply List.append_cancel_left (as := g.restrict v w)
  rw [← apply_append]
  exact (restrictFun_append g v w u).symm

/-- Cocycle identity for vertex sections of a product: $(g h)|_v = g|_{h(v)}\,h|_v$. -/
@[simp, grind =]
theorem restrict_mul (g h : TreeAut X) (v : List X) :
    (g * h).restrict v = g.restrict (h v) * h.restrict v :=
  ext (restrictFun_mul g h v)

/-- Inversion identity for vertex sections: $(g^{-1})|_v = (g|_{g^{-1}(v)})^{-1}$. -/
@[simp, grind =]
theorem restrict_inv (g : TreeAut X) (v : List X) :
    g⁻¹.restrict v = (g.restrict (g⁻¹ v))⁻¹ := by
  apply mul_left_cancel (a := g.restrict (g⁻¹ v))
  rw [← restrict_mul, mul_inv_cancel, one_restrict, mul_inv_cancel]

/-- Single-letter section $g|_x := g|_{[x]} \in \mathrm{Aut}(X^*)$ at $x \in X$. -/
def restrictLetter (g : TreeAut X) (x : X) : TreeAut X := g.restrict [x]

/-- Definitional unfolding of `g.restrictLetter x` as `g.restrict [x]`. -/
theorem restrictLetter_def (g : TreeAut X) (x : X) : g.restrictLetter x = g.restrict [x] := rfl

/-- Restricting `g` to a singleton `[x]` equals `g.restrictLetter x`. -/
@[simp, grind =]
theorem restrict_singleton (g : TreeAut X) (x : X) : g.restrict [x] = g.restrictLetter x := rfl

/-- Every first-level section of the identity automorphism is `1`. -/
@[simp, grind =]
theorem one_restrictLetter (x : X) : (1 : TreeAut X).restrictLetter x = 1 := one_restrict [x]

/-- Restricting `g` to `x :: v` equals `(g.restrictLetter x).restrict v`. -/
@[simp, grind =]
theorem restrict_cons (g : TreeAut X) (x : X) (v : List X) :
    g.restrict (x :: v) = (g.restrictLetter x).restrict v := by
  rw [← List.singleton_append, restrict_append, restrict_singleton]

/-- Level-$n$ action homomorphism $\pi_n : \mathrm{Aut}(X^*) \to \mathrm{Sym}(X^n)$ induced by
restricting $g$ to words of length $n$. -/
def levelHom (n : ℕ) : TreeAut X →* Equiv.Perm (List.Vector X n) where
  toFun g :=
    { toFun := fun v ↦ ⟨g v.val, by simp [v.property]⟩
      invFun := fun v ↦ ⟨g⁻¹ v.val, by simp [v.property]⟩
      left_inv := fun v ↦ Subtype.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (by simp) }
  map_one' := by ext1 v; rfl
  map_mul' _ _ := by ext1 v; rfl

/-- Underlying list of `levelHom n g v` equals `g v.1`. -/
@[simp, grind =]
theorem levelHom_val (n : ℕ) (g : TreeAut X) (v : List.Vector X n) :
    (levelHom n g v).val = g v.val := rfl

/-- `toList` of `levelHom n g v` equals `g v.toList`. -/
theorem levelHom_toList (n : ℕ) (g : TreeAut X) (v : List.Vector X n) :
    (levelHom n g v).toList = g v.toList := rfl

/-- Natural left action of `TreeAut X` on length-$n$ words `List.Vector X n` via `levelHom n`. -/
instance instMulActionVector (n : ℕ) : MulAction (TreeAut X) (List.Vector X n) where
  smul g v := levelHom n g v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `toList` of `g • v` on `List.Vector X n` equals `g v.toList`. -/
@[simp, grind =]
theorem smul_vector_toList {n : ℕ} (g : TreeAut X) (v : List.Vector X n) :
    (g • v).toList = g v.toList := rfl

/-- First-level permutation $\sigma_g \in \mathrm{Sym}(X)$ induced by $g \in \mathrm{Aut}(X^*)$
on level $1$ via `List.Vector.singletonEquiv`. -/
def firstLevelPerm (g : TreeAut X) : Equiv.Perm X :=
  List.Vector.singletonEquiv.permCongr.symm (levelHom 1 g)

/-- Definitional unfolding of `g.firstLevelPerm` via `levelHom 1 g`. -/
theorem firstLevelPerm_def (g : TreeAut X) :
    g.firstLevelPerm = List.Vector.singletonEquiv.permCongr.symm (levelHom 1 g) := rfl

/-- `g [x]` equals `[g.firstLevelPerm x]`. -/
@[simp high, grind =]
theorem apply_singleton (g : TreeAut X) (x : X) : g [x] = [g.firstLevelPerm x] :=
  (congrArg Subtype.val (List.Vector.singletonEquiv.apply_symm_apply
    (levelHom 1 g (List.Vector.singletonEquiv x)))).symm

/-- `g (x :: w)` decomposes as `g.firstLevelPerm x :: g.restrictLetter x w`. -/
@[simp, grind =]
theorem apply_cons (g : TreeAut X) (x : X) (w : List X) :
    g (x :: w) = g.firstLevelPerm x :: g.restrictLetter x w := by
  rw [← List.singleton_append, apply_append, apply_singleton, restrict_singleton,
    List.singleton_append]

/-- First-level action homomorphism $\sigma : \mathrm{Aut}(X^*) \to \mathrm{Sym}(X)$ sending
$g \mapsto \sigma_g$. -/
def firstLevelHom : TreeAut X →* Equiv.Perm X :=
  List.Vector.singletonEquiv.symm.permCongrHom.toMonoidHom.comp (levelHom 1)

/-- Evaluation of `firstLevelHom g` is `g.firstLevelPerm`. -/
@[simp, grind =]
theorem firstLevelHom_apply (g : TreeAut X) : firstLevelHom g = g.firstLevelPerm := rfl

/-- The first-level permutation of `1` is `1`. -/
@[simp, grind =]
theorem firstLevelPerm_one : (1 : TreeAut X).firstLevelPerm = 1 := map_one firstLevelHom

/-- First-level permutation of a product: $\sigma_{g h} = \sigma_g \sigma_h$. -/
@[simp, grind =]
theorem firstLevelPerm_mul (g h : TreeAut X) :
    (g * h).firstLevelPerm = g.firstLevelPerm * h.firstLevelPerm :=
  map_mul firstLevelHom g h

/-- First-level permutation of an inverse: $\sigma_{g^{-1}} = \sigma_g^{-1}$. -/
@[simp, grind =]
theorem firstLevelPerm_inv (g : TreeAut X) : g⁻¹.firstLevelPerm = g.firstLevelPerm⁻¹ :=
  map_inv firstLevelHom g

/-- First-level permutation commutes with natural powers. -/
@[simp, grind =]
theorem firstLevelPerm_pow (g : TreeAut X) (n : ℕ) :
    (g ^ n).firstLevelPerm = g.firstLevelPerm ^ n := map_pow firstLevelHom g n

/-- First-level permutation commutes with integer powers. -/
@[simp, grind =]
theorem firstLevelPerm_zpow (g : TreeAut X) (k : ℤ) :
    (g ^ k).firstLevelPerm = g.firstLevelPerm ^ k := map_zpow firstLevelHom g k

/-- Cocycle identity for single-letter sections: $(g h)|_x = g|_{\sigma_h(x)}\,h|_x$. -/
@[simp, grind =]
theorem restrictLetter_mul (g h : TreeAut X) (x : X) :
    (g * h).restrictLetter x = g.restrictLetter (h.firstLevelPerm x) * h.restrictLetter x := by
  rw [← restrict_singleton, restrict_mul, apply_singleton, restrict_singleton, restrict_singleton]

/-- Inversion identity for single-letter sections:
$(g^{-1})|_x = (g|_{\sigma_{g^{-1}}(x)})^{-1}$. -/
@[simp, grind =]
theorem restrictLetter_inv (g : TreeAut X) (x : X) :
    g⁻¹.restrictLetter x = (g.restrictLetter (g⁻¹.firstLevelPerm x))⁻¹ := by
  rw [← restrict_singleton, restrict_inv, apply_singleton, restrict_singleton]

/-! ### 2. Canonical Wreath Product Isomorphism with `TauCeti.WreathProduct` -/

/-- Action on `List X` of the automorphism with root permutation $\sigma$ and sections $f$. -/
def wreathFun (σ : Equiv.Perm X) (f : X → TreeAut X) : List X → List X
  | [] => []
  | x :: w => σ x :: f x w

/-- Underlying permutation of `List X` defined by $\sigma \in \mathrm{Sym}(X)$ and sections $f$. -/
def wreathPerm (σ : Equiv.Perm X) (f : X → TreeAut X) : Equiv.Perm (List X) where
  toFun := wreathFun σ f
  invFun := wreathFun σ⁻¹ (fun x ↦ (f (σ⁻¹ x))⁻¹)
  left_inv w := by cases w <;> simp [wreathFun]
  right_inv w := by cases w <;> simp [wreathFun]

/-- Tree automorphism $\sigma(f_x)_{x \in X} \in \mathrm{Aut}(X^*)$ assembled from a first-level
permutation $\sigma \in \mathrm{Sym}(X)$ and single-letter sections $f : X \to \mathrm{Aut}(X^*)$.
-/
def wreathMk (σ : Equiv.Perm X) (f : X → TreeAut X) : TreeAut X :=
  ⟨wreathPerm σ f,
    fun w ↦ by cases w <;> simp [wreathPerm, wreathFun],
    fun {v w} h ↦ by
      rcases v with _ | ⟨x, v⟩
      · exact List.nil_prefix
      rcases w with _ | ⟨y, w⟩
      · simp at h
      obtain ⟨rfl, hvw⟩ := List.cons_prefix_cons.mp h
      exact List.cons_prefix_cons.mpr ⟨rfl, (f x).isPrefix_apply hvw⟩⟩

/-- `wreathMk σ f` acts on `x :: w` by `σ x :: f x w`. -/
@[simp, grind =]
theorem wreathMk_cons (σ : Equiv.Perm X) (f : X → TreeAut X) (x : X) (w : List X) :
    wreathMk σ f (x :: w) = σ x :: f x w := rfl

/-- The first-level permutation of `wreathMk σ f` is `σ`. -/
@[simp, grind =]
theorem firstLevelPerm_wreathMk (σ : Equiv.Perm X) (f : X → TreeAut X) :
    (wreathMk σ f).firstLevelPerm = σ := by
  ext x
  have h := apply_singleton (wreathMk σ f) x
  rw [wreathMk_cons, apply_nil, List.singleton_inj] at h
  exact h.symm

/-- The first-level section of `wreathMk σ f` at `x` is `f x`. -/
@[simp, grind =]
theorem restrictLetter_wreathMk (σ : Equiv.Perm X) (f : X → TreeAut X) (x : X) :
    (wreathMk σ f).restrictLetter x = f x := by
  ext1 w
  rw [restrictLetter, restrict_apply, List.singleton_append, wreathMk_cons,
    List.length_singleton, List.drop_succ_cons, List.drop_zero]

/-- Wreath recursion decomposition $g = \sigma_g(g|_x)_{x \in X}$ in $\mathrm{Aut}(X^*)$. -/
@[simp, grind =]
theorem wreathMk_firstLevelPerm_restrictLetter (g : TreeAut X) :
    wreathMk g.firstLevelPerm g.restrictLetter = g := by
  ext1 w; cases w <;> simp

/-- `TreeAut.wreathMk` with trivial root permutation and trivial sections is $1$. -/
@[simp, grind =]
theorem wreathMk_one : wreathMk (1 : Equiv.Perm X) 1 = 1 := by
  ext1 w; cases w <;> rfl

/-- Product formula for `TreeAut.wreathMk` under composition of tree automorphisms. -/
@[simp, grind =]
theorem wreathMk_mul (σ₁ σ₂ : Equiv.Perm X) (f₁ f₂ : X → TreeAut X) :
    wreathMk σ₁ f₁ * wreathMk σ₂ f₂ = wreathMk (σ₁ * σ₂) (fun x ↦ f₁ (σ₂ x) * f₂ x) := by
  ext1 w; cases w <;> simp

/-- Inversion formula $(\sigma(f_x))^{-1} = \sigma^{-1}((f_{\sigma^{-1}(x)})^{-1})$ for
`TreeAut.wreathMk`. -/
@[simp, grind =]
theorem wreathMk_inv (σ : Equiv.Perm X) (f : X → TreeAut X) :
    (wreathMk σ f)⁻¹ = wreathMk σ⁻¹ (fun x ↦ (f (σ⁻¹ x))⁻¹) := by
  apply mul_left_cancel (a := wreathMk σ f)
  rw [mul_inv_cancel, wreathMk_mul]
  ext1 w; cases w <;> simp

/-- Over a nontrivial alphabet $X$, the rooted tree automorphism group $\mathrm{Aut}(X^*)$ is
nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (TreeAut X) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨⟨wreathMk (Equiv.swap x y) 1, 1, fun h ↦ hxy.symm ?_⟩⟩
  simpa using congrArg (fun g : TreeAut X ↦ g.firstLevelPerm x) h

/-- Canonical wreath recursion isomorphism
$\Psi : \mathrm{Aut}(X^*) \xrightarrow{\sim} \mathrm{Aut}(X^*) \wr \mathrm{Sym}(X)$ sending
$g \mapsto (y \mapsto g|_{\sigma_g^{-1}(y)},\; \sigma_g)$, where the target is the Layer 2
permutation wreath product `TauCeti.WreathProduct (TreeAut X) X`. -/
def wreathMulEquiv : TreeAut X ≃* TauCeti.WreathProduct (TreeAut X) X where
  toFun g := ⟨fun y ↦ g.restrictLetter ((firstLevelHom g)⁻¹ y), firstLevelHom g⟩
  invFun w := wreathMk w.right (fun x ↦ w.left (w.right x))
  left_inv g := by simp [wreathMk_firstLevelPerm_restrictLetter]
  right_inv w := by
    apply SemidirectProduct.ext
    · funext y; simp
    · exact firstLevelPerm_wreathMk w.right (fun x ↦ w.left (w.right x))
  map_mul' g h := by
    apply SemidirectProduct.ext
    · funext y
      simp [TauCeti.PermutationWreathProduct.mul_left, firstLevelPerm_mul, mul_inv_rev,
        restrictLetter_mul, Equiv.Perm.smul_def]
    · exact firstLevelPerm_mul g h

/-- Left coordinate of `wreathMulEquiv g` at `y` is
`g.restrictLetter (g.firstLevelPerm⁻¹ y)`. -/
@[simp, grind =]
theorem wreathMulEquiv_apply_left (g : TreeAut X) (y : X) :
    (wreathMulEquiv g).left y = g.restrictLetter (g.firstLevelPerm⁻¹ y) := rfl

/-- Right coordinate of `wreathMulEquiv g` is `g.firstLevelPerm`. -/
@[simp, grind =]
theorem wreathMulEquiv_apply_right (g : TreeAut X) :
    (wreathMulEquiv g).right = g.firstLevelPerm := rfl

/-- Inverse of `wreathMulEquiv` on `w` constructs
`wreathMk w.right (fun x ↦ w.left (w.right x))`. -/
theorem wreathMulEquiv_symm_apply (w : TauCeti.WreathProduct (TreeAut X) X) :
    wreathMulEquiv.symm w = wreathMk w.right (fun x ↦ w.left (w.right x)) := rfl

/-- `wreathMulEquiv.symm w` fixes the root `[]`. -/
theorem wreathMulEquiv_symm_apply_nil (w : TauCeti.WreathProduct (TreeAut X) X) :
    wreathMulEquiv.symm w [] = [] := rfl

/-- `wreathMulEquiv.symm w` acts on `x :: v` by `w.right x :: w.left (w.right x) v`. -/
@[simp, grind =]
theorem wreathMulEquiv_symm_apply_cons (w : TauCeti.WreathProduct (TreeAut X) X)
    (x : X) (v : List X) :
    wreathMulEquiv.symm w (x :: v) = w.right x :: w.left (w.right x) v := rfl

/-- First-level permutation of `wreathMulEquiv.symm w` is `w.right`. -/
@[simp, grind =]
theorem firstLevelPerm_wreathMulEquiv_symm (w : TauCeti.WreathProduct (TreeAut X) X) :
    (wreathMulEquiv.symm w).firstLevelPerm = w.right :=
  firstLevelPerm_wreathMk w.right (fun x ↦ w.left (w.right x))

/-- First-level section of `wreathMulEquiv.symm w` at `x` is `w.left (w.right x)`. -/
@[simp, grind =]
theorem restrictLetter_wreathMulEquiv_symm (w : TauCeti.WreathProduct (TreeAut X) X) (x : X) :
    (wreathMulEquiv.symm w).restrictLetter x = w.left (w.right x) :=
  restrictLetter_wreathMk w.right (fun x ↦ w.left (w.right x)) x

end TreeAut

/-- Over a nontrivial alphabet $X$, there exists a non-identity permutation of `List X` satisfying
`IsTreeAutPerm`. -/
theorem exists_ne_one_isTreeAutPerm {X : Type*} [Nontrivial X] :
    ∃ g : Equiv.Perm (List X), g ≠ 1 ∧ IsTreeAutPerm g := by
  obtain ⟨g, hg⟩ := exists_ne (1 : TreeAut X)
  exact ⟨g.val, Subtype.coe_ne_coe.mpr hg, g.property⟩

end RootedTreeAutomorphisms
