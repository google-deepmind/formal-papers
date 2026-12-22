module

public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Sym.Basic

/-!
# Symmetric-power monadic operations and n-valued groups

This file introduces monadic `PaperLib.Sym.join` and `PaperLib.Sym.bind` operations on finite
symmetric powers `Sym α n`, together with the core algebraic structure of an `n`-valued group
`PaperLib.Group.NValuedGroup`, bundled homomorphisms `PaperLib.Group.NValuedGroupHom`, and
isomorphisms `PaperLib.Group.NValuedGroupEquiv`.

An `n`-valued group on a type `X` (Buchstaber–Novikov, 1971; Buchstaber, 2006) equips `X` with a
multiplication `nvMul : X → X → Sym X n` taking values in the `n`-th symmetric power (multiset of
exact cardinality `n`), a unit `one : X`, and an inversion `nvInv : X → X`, satisfying:
* associativity in `Sym X (n * n)`:
  `PaperLib.Sym.bind (nvMul y z) (nvMul x) = PaperLib.Sym.bind (nvMul x y) (fun t ↦ nvMul t z)`,
* unit laws: `nvMul one x = Sym.replicate n x` and `nvMul x one = Sym.replicate n x`,
* inverse laws: `one ∈ nvMul (nvInv x) x` and `one ∈ nvMul x (nvInv x)`.

## Main definitions

* `PaperLib.Sym.join` and `PaperLib.Sym.bind`: flatten `Sym (Sym α n) m` to `Sym α (m * n)` and
  bind `Sym α m` along `α → Sym β n`.
* `PaperLib.Group.NValuedGroup`: typeclass for an `n`-valued group structure on a type `X`.
* `PaperLib.Group.NValuedGroupHom`: bundled homomorphism between `n`-valued groups, with `FunLike`
  instance.
* `PaperLib.Group.NValuedGroupEquiv`: bundled isomorphism between `n`-valued groups, with
  `EquivLike` instance.

## Main results

* `PaperLib.Sym.bind_assoc` and `PaperLib.Sym.bind_comm`: associativity and Fubini symmetry of
  symmetric-power monadic bind.
* `PaperLib.Group.NValuedGroup.n_pos` and `PaperLib.Group.NValuedGroup.nvInv_one`: positivity of
  arity and unit-preservation of inversion in any `n`-valued group.

## References

* V. M. Buchstaber and S. P. Novikov, *Formal groups, power systems and Adams operators*,
  Mat. Sb. (N.S.) **84 (126)** (1971), 81–118; English transl. Math. USSR-Sb. **13** (1971),
  80–116, DOI `10.1070/sm1971v013n01abeh001030`.
* V. M. Buchstaber and E. G. Rees, *Multivalued groups, their representations and Hopf algebras*,
  Transform. Groups **2** (1997), 325–349, DOI `10.1007/bf01234539`.
* V. M. Buchstaber, *n-valued groups: theory and applications*, Moscow Math. J. **6** (2006),
  57–84, DOI `10.17323/1609-4514-2006-6-1-57-84`.
* Mikhail Kornev, *$n$-valued Coset Groups and Dynamics*, arXiv:2401.12718 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Sym

variable {α β γ : Type*} {n m k : ℕ}

/-- Flatten a nested symmetric power `S : Sym (Sym α n) m` into `Sym α (m * n)`. -/
@[expose]
def join (S : Sym (Sym α n) m) : Sym α (m * n) :=
  ⟨(S.val.map (fun s : Sym α n ↦ s.val)).join, by
    have hcard : ∀ M : Multiset (Sym α n),
        Multiset.card (M.map (fun s : Sym α n ↦ s.val)).join = Multiset.card M * n := by
      intro M
      induction M using Multiset.induction with
      | empty => simp
      | cons s M ih =>
        simp only [Multiset.map_cons, Multiset.join_cons, Multiset.card_add,
          Multiset.card_cons, Nat.succ_mul]
        rw [ih, s.property, add_comm]
    exact (hcard S.val).trans (congrArg (· * n) S.property)⟩

/-- Defining characterization of `PaperLib.Sym.join`. -/
theorem join_def (S : Sym (Sym α n) m) :
    join S = ⟨(S.val.map (fun s : Sym α n ↦ s.val)).join, (join S).property⟩ :=
  rfl

/-- Coercing `join S` to a multiset flattens the coerced inner multisets. -/
@[simp]
theorem coe_join (S : Sym (Sym α n) m) :
    (join S : Multiset α) =
      ((S : Multiset (Sym α n)).map (fun s : Sym α n ↦ (s : Multiset α))).join :=
  rfl

/-- Membership in `join S` holds iff the element belongs to some entry of `S`. -/
@[simp]
theorem mem_join {a : α} {S : Sym (Sym α n) m} : a ∈ join S ↔ ∃ s ∈ S, a ∈ s := by
  rw [← Sym.mem_coe, coe_join, Multiset.mem_join]
  simp

/-- Joining the empty symmetric power yields the cast empty symmetric power. -/
@[simp]
theorem join_nil :
    join (Sym.nil : Sym (Sym α n) 0) = Sym.cast (Nat.zero_mul n).symm Sym.nil := by
  ext
  simp

/-- Joining a `cons` of symmetric powers yields the cast append of the head and tail join. -/
@[simp]
theorem join_cons (s : Sym α n) (S : Sym (Sym α n) m) :
    join (s ::ₛ S) = Sym.cast (by rw [Nat.succ_mul, add_comm]) (s.append (join S)) := by
  ext
  simp [Sym.coe_cons]

/-- Joining a singleton symmetric power recovers its unique entry up to length cast. -/
theorem join_oneEquiv (s : Sym α n) :
    join (Sym.oneEquiv s) = Sym.cast (Nat.one_mul n).symm s := by
  ext
  rw [coe_join, Sym.coe_cast, Sym.oneEquiv_apply]
  simp

/-- Mapping across `join S` commutes with mapping inside each entry of `S`. -/
@[simp]
theorem map_join (f : α → β) (S : Sym (Sym α n) m) :
    (join S).map f = join (S.map (Sym.map f)) := by
  ext
  simp [Multiset.map_map, Function.comp_def]

/-- Mapping a function over a length-cast symmetric power commutes with the cast. -/
@[scoped simp]
theorem map_cast (h : m = k) (f : α → β) (s : Sym α m) :
    (Sym.cast h s).map f = Sym.cast h (s.map f) :=
  rfl

/-- Casting a replicated symmetric power updates the replication count. -/
@[scoped simp]
theorem cast_replicate (h : m = k) (a : α) :
    Sym.cast h (Sym.replicate m a) = Sym.replicate k a := by
  subst h
  rfl

/-- Any element belonging to a length-1 symmetric power determines it via `Sym.oneEquiv`. -/
theorem eq_oneEquiv_of_mem {a : α} {s : Sym α 1} (h : a ∈ s) : s = Sym.oneEquiv a := by
  obtain ⟨t, ht⟩ := Sym.exists_cons_of_mem h
  have ht0 : t = Sym.nil := Sym.eq_nil_of_card_zero t
  subst ht0
  ext
  simp [ht, Sym.coe_cons, Sym.oneEquiv_apply]

/-- If `a ∈ s` for `s : Sym α 1`, then `Sym.oneEquiv.symm s = a`. -/
theorem oneEquiv_symm_eq_of_mem {a : α} {s : Sym α 1} (h : a ∈ s) :
    Sym.oneEquiv.symm s = a := by
  rw [eq_oneEquiv_of_mem h, Equiv.symm_apply_apply]

/-- Monadic bind on symmetric powers: apply `f : α → Sym β n` to each element of `s : Sym α m`
and flatten the resulting `Sym (Sym β n) m` into `Sym β (m * n)`. -/
def bind (s : Sym α m) (f : α → Sym β n) : Sym β (m * n) :=
  join (s.map f)

/-- Unfolding definition of `PaperLib.Sym.bind` in terms of `Sym.map` and `PaperLib.Sym.join`. -/
theorem bind_def (s : Sym α m) (f : α → Sym β n) : bind s f = join (s.map f) := by
  rfl

/-- Coercing `bind s f` to a multiset agrees with `Multiset.bind`. -/
@[simp]
theorem coe_bind (s : Sym α m) (f : α → Sym β n) :
    (bind s f : Multiset β) = (s : Multiset α).bind (fun a ↦ (f a : Multiset β)) := by
  simp [bind_def, Multiset.bind, Multiset.map_map]

/-- Membership in `bind s f` holds iff the element lies in `f a` for some `a ∈ s`. -/
@[simp]
theorem mem_bind {b : β} {s : Sym α m} {f : α → Sym β n} :
    b ∈ bind s f ↔ ∃ a ∈ s, b ∈ f a := by
  simp [bind_def]

/-- Congruence for `PaperLib.Sym.bind` when `f` and `g` agree on all elements of `s`. -/
@[congr]
theorem bind_congr {s : Sym α m} {f g : α → Sym β n} (h : ∀ a ∈ s, f a = g a) :
    bind s f = bind s g := by
  rw [bind_def, bind_def, Sym.map_congr rfl h]

/-- Binding over the empty symmetric power yields the cast empty symmetric power. -/
@[simp]
theorem bind_nil (f : α → Sym β n) :
    bind (Sym.nil : Sym α 0) f = Sym.cast (Nat.zero_mul n).symm Sym.nil := by
  ext
  simp

/-- Binding over `a ::ₛ s` yields the cast append of `f a` and `bind s f`. -/
@[simp]
theorem bind_cons (a : α) (s : Sym α m) (f : α → Sym β n) :
    bind (a ::ₛ s) f = Sym.cast (by rw [Nat.succ_mul, add_comm]) ((f a).append (bind s f)) := by
  ext
  simp [Sym.coe_cons]

/-- Left unit law for `PaperLib.Sym.bind` on `Sym.oneEquiv`. -/
theorem bind_oneEquiv (a : α) (f : α → Sym β n) :
    bind (Sym.oneEquiv a) f = Sym.cast (Nat.one_mul n).symm (f a) := by
  ext
  rw [coe_bind, Sym.coe_cast, Sym.oneEquiv_apply]
  simp

/-- Right unit law for `PaperLib.Sym.bind` with `Sym.oneEquiv`. -/
@[simp]
theorem bind_oneEquiv_right (s : Sym α m) :
    bind s Sym.oneEquiv = Sym.cast (Nat.mul_one m).symm s := by
  ext
  rw [coe_bind, Sym.coe_cast]
  simp only [Sym.oneEquiv_apply, Sym.coe_mk]
  exact (Multiset.bind_singleton (s : Multiset α) id).trans (Multiset.map_id _)

/-- Binding `Sym.replicate m a` with a constant replicate yields `Sym.replicate (m * n) b`. -/
@[simp]
theorem bind_replicate_const (m n : ℕ) (a : α) (b : β) :
    bind (Sym.replicate m a) (fun _ ↦ Sym.replicate n b) = Sym.replicate (m * n) b := by
  ext
  simp only [coe_bind, Sym.coe_replicate]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Multiset.replicate_succ, Multiset.cons_bind, ih, Nat.succ_mul, add_comm (m * n) n,
      Multiset.replicate_add]

/-- Binding `s : Sym α m` with `Sym.replicate k` agrees with binding `Sym.replicate k a` to `s`
up to `Nat.mul_comm`. -/
theorem bind_const_eq_comm (s : Sym α m) (a : β) (k : ℕ) :
    bind s (fun b ↦ Sym.replicate k b) =
      Sym.cast (Nat.mul_comm k m) (bind (Sym.replicate k a) (fun _ ↦ s)) := by
  ext
  simp only [coe_bind, Sym.coe_replicate, Sym.coe_cast]
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Multiset.replicate_succ, Multiset.cons_bind, Multiset.bind_cons,
      Multiset.map_id', ih]

/-- Mapping after `PaperLib.Sym.bind` pushes the map into the bound family. -/
@[simp]
theorem map_bind (s : Sym α m) (f : α → Sym β n) (g : β → γ) :
    (bind s f).map g = bind s (fun a ↦ (f a).map g) := by
  ext
  simp [Multiset.map_bind]

/-- Binding after `Sym.map` composes the mapped function into the bound family. -/
@[simp]
theorem bind_map (s : Sym α m) (f : α → β) (g : β → Sym γ n) :
    bind (s.map f) g = bind s (fun a ↦ g (f a)) := by
  ext
  simp [Multiset.bind_map]

/-- Associativity of `PaperLib.Sym.bind` up to `Nat.mul_assoc`. -/
theorem bind_assoc (s : Sym α k) (f : α → Sym β m) (g : β → Sym γ n) :
    bind (bind s f) g =
      Sym.cast (Nat.mul_assoc k m n).symm (bind s (fun a ↦ bind (f a) g)) := by
  ext
  simp [Multiset.bind_assoc]

/-- Binding a length-cast symmetric power commutes with the length cast. -/
@[simp]
theorem bind_cast_left (h : m = k) (s : Sym α m) (f : α → Sym β n) :
    bind (Sym.cast h s) f = Sym.cast (congrArg (· * n) h) (bind s f) := by
  ext
  simp

/-- Binding a family of length-cast symmetric powers commutes with the length cast. -/
@[simp]
theorem bind_cast_right (h : n = k) (s : Sym α m) (f : α → Sym β n) :
    bind s (fun a ↦ Sym.cast h (f a)) = Sym.cast (congrArg (m * ·) h) (bind s f) := by
  ext
  simp

/-- Fubini symmetry for nested `PaperLib.Sym.bind` operations up to `Nat.mul_left_comm`. -/
theorem bind_comm (s : Sym α m) (t : Sym β k) (f : α → β → Sym γ n) :
    bind s (fun a ↦ bind t (f a)) =
      Sym.cast (Nat.mul_left_comm k m n) (bind t (fun b ↦ bind s (fun a ↦ f a b))) := by
  ext
  simp only [coe_bind, Sym.coe_cast]
  rw [Multiset.bind_bind]

end PaperLib.Sym

namespace PaperLib.Group

/-- An `n`-valued group structure on `X` (Buchstaber–Novikov).
Multiplication `nvMul x y` takes values in the `n`-th symmetric power `Sym X n`,
with unit `one : X` and inversion `nvInv : X → X`. -/
class NValuedGroup (X : Type*) (n : ℕ) where
  /-- The `n`-valued multiplication sending two elements to an unordered `n`-tuple. -/
  nvMul : X → X → Sym X n
  /-- The unit element. -/
  one : X
  /-- The inversion map. -/
  nvInv : X → X
  /-- Associativity in `Sym X (n * n)`. -/
  nvMul_assoc : ∀ x y z : X,
    PaperLib.Sym.bind (nvMul y z) (nvMul x) = PaperLib.Sym.bind (nvMul x y) (fun t ↦ nvMul t z)
  /-- Left unit law: `one * x` is `x` repeated `n` times. -/
  one_nvMul : ∀ x : X, nvMul one x = Sym.replicate n x
  /-- Right unit law: `x * one` is `x` repeated `n` times. -/
  nvMul_one : ∀ x : X, nvMul x one = Sym.replicate n x
  /-- Left inverse law: `one` occurs in `(nvInv x) * x`. -/
  nvInv_nvMul : ∀ x : X, one ∈ nvMul (nvInv x) x
  /-- Right inverse law: `one` occurs in `x * (nvInv x)`. -/
  nvMul_nvInv : ∀ x : X, one ∈ nvMul x (nvInv x)

namespace NValuedGroup

attribute [simp] one_nvMul nvMul_one nvInv_nvMul nvMul_nvInv

/-- Any `n`-valued group has strictly positive arity `0 < n`. -/
theorem n_pos {X : Type*} {n : ℕ} [NValuedGroup X n] : 0 < n := by
  have hmem : one (X := X) n ∈ nvMul (n := n) (nvInv n (one n)) (one n) :=
    nvInv_nvMul _
  rw [nvMul_one, Sym.mem_replicate] at hmem
  exact Nat.pos_of_ne_zero hmem.1

/-- Inversion fixes the unit element in every `n`-valued group. -/
@[simp]
theorem nvInv_one {X : Type*} {n : ℕ} [NValuedGroup X n] :
    nvInv (X := X) n (one n) = one n := by
  have hmem : one (X := X) n ∈ nvMul (n := n) (nvInv n (one n)) (one n) :=
    nvInv_nvMul _
  rw [nvMul_one, Sym.mem_replicate] at hmem
  exact hmem.2.symm

/-- Membership in `one * x` characterizes equality with `x`. -/
theorem mem_one_nvMul {X : Type*} {n : ℕ} [NValuedGroup X n] (x y : X) :
    y ∈ nvMul (n := n) (one n) x ↔ y = x := by
  rw [one_nvMul, Sym.mem_replicate, and_iff_right (n_pos (X := X) (n := n)).ne']

/-- Membership in `x * one` characterizes equality with `x`. -/
theorem mem_nvMul_one {X : Type*} {n : ℕ} [NValuedGroup X n] (x y : X) :
    y ∈ nvMul (n := n) x (one n) ↔ y = x := by
  rw [nvMul_one, Sym.mem_replicate, and_iff_right (n_pos (X := X) (n := n)).ne']

/-- Extensionality for `n`-valued group structures with identical operations. -/
theorem ext {X : Type*} {n : ℕ} {G₁ G₂ : NValuedGroup X n}
    (hmul : ∀ x y : X, G₁.nvMul x y = G₂.nvMul x y)
    (hone : G₁.one = G₂.one)
    (hinv : ∀ x : X, G₁.nvInv x = G₂.nvInv x) : G₁ = G₂ := by
  cases G₁ with
  | mk mul₁ one₁ inv₁ _ _ _ _ _ =>
  cases G₂ with
  | mk mul₂ one₂ inv₂ _ _ _ _ _ =>
  have h1 : mul₁ = mul₂ := funext fun x ↦ funext fun y ↦ hmul x y
  have h2 : one₁ = one₂ := hone
  have h3 : inv₁ = inv₂ := funext hinv
  subst h1 h2 h3
  rfl

end NValuedGroup

/-- A homomorphism of `n`-valued groups is a map preserving the unit, inversion, and `n`-valued
multiplication. -/
structure NValuedGroupHom (X Y : Type*) (n : ℕ) [NValuedGroup X n] [NValuedGroup Y n] where
  /-- The underlying function. -/
  toFun : X → Y
  /-- Homomorphisms preserve the unit element. -/
  map_one' : toFun (NValuedGroup.one n) = NValuedGroup.one n
  /-- Homomorphisms preserve inversion. -/
  map_nvInv' : ∀ x : X,
    toFun (NValuedGroup.nvInv n x) = NValuedGroup.nvInv n (toFun x)
  /-- Homomorphisms preserve `n`-valued multiplication. -/
  map_nvMul' : ∀ x y : X,
    NValuedGroup.nvMul (n := n) (toFun x) (toFun y) =
      (NValuedGroup.nvMul (n := n) x y).map toFun

namespace NValuedGroupHom

/-- `FunLike` instance for `NValuedGroupHom`. -/
instance instFunLike {X Y : Type*} {n : ℕ} [NValuedGroup X n] [NValuedGroup Y n] :
    FunLike (NValuedGroupHom X Y n) X Y where
  coe := NValuedGroupHom.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- The identity homomorphism of an `n`-valued group. -/
def id (X : Type*) (n : ℕ) [NValuedGroup X n] : NValuedGroupHom X X n where
  toFun x := x
  map_one' := rfl
  map_nvInv' _ := rfl
  map_nvMul' _ _ := by simp

/-- The identity homomorphism acts as the identity function. -/
@[simp]
theorem id_apply {X : Type*} {n : ℕ} [NValuedGroup X n] (x : X) : id X n x = x := by
  rfl

variable {X Y Z W : Type*} {n : ℕ}
variable [NValuedGroup X n] [NValuedGroup Y n] [NValuedGroup Z n] [NValuedGroup W n]

/-- Extensionality for homomorphisms of `n`-valued groups. -/
@[ext]
theorem ext {f g : NValuedGroupHom X Y n} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercing `NValuedGroupHom.mk` applies its underlying function. -/
@[simp]
theorem coe_mk (f : X → Y) (h1 h2 h3) :
    ⇑(NValuedGroupHom.mk (n := n) f h1 h2 h3) = f :=
  rfl

/-- Underlying `toFun` equals function coercion. -/
@[simp]
theorem toFun_eq_coe (f : NValuedGroupHom X Y n) : f.toFun = ⇑f :=
  rfl

/-- Homomorphisms map the unit element to the unit element. -/
@[simp]
theorem map_one (f : NValuedGroupHom X Y n) :
    f (NValuedGroup.one n) = NValuedGroup.one n :=
  f.map_one'

/-- Homomorphisms commute with inversion. -/
@[simp]
theorem map_nvInv (f : NValuedGroupHom X Y n) (x : X) :
    f (NValuedGroup.nvInv n x) = NValuedGroup.nvInv n (f x) :=
  f.map_nvInv' x

/-- Homomorphisms commute with `n`-valued multiplication. -/
@[simp]
theorem map_nvMul (f : NValuedGroupHom X Y n) (x y : X) :
    NValuedGroup.nvMul (n := n) (f x) (f y) = (NValuedGroup.nvMul (n := n) x y).map f :=
  f.map_nvMul' x y

/-- Composition of homomorphisms of `n`-valued groups. -/
def comp (g : NValuedGroupHom Y Z n) (f : NValuedGroupHom X Y n) : NValuedGroupHom X Z n where
  toFun x := g (f x)
  map_one' := by simp
  map_nvInv' x := by simp
  map_nvMul' x y := by
    rw [g.map_nvMul, f.map_nvMul, Sym.map_map]
    rfl

/-- Composition acts by function composition. -/
@[simp]
theorem comp_apply (g : NValuedGroupHom Y Z n) (f : NValuedGroupHom X Y n) (x : X) :
    g.comp f x = g (f x) := by
  rfl

/-- Composition of `n`-valued group homomorphisms is associative. -/
theorem comp_assoc (h : NValuedGroupHom Z W n) (g : NValuedGroupHom Y Z n)
    (f : NValuedGroupHom X Y n) : (h.comp g).comp f = h.comp (g.comp f) := by
  rfl

/-- Left identity law for homomorphism composition. -/
@[simp]
theorem id_comp (f : NValuedGroupHom X Y n) : (id Y n).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity law for homomorphism composition. -/
@[simp]
theorem comp_id (f : NValuedGroupHom X Y n) : f.comp (id X n) = f :=
  ext fun _ ↦ rfl

end NValuedGroupHom

/-- An isomorphism of `n`-valued groups is a bijection preserving unit, inversion, and `n`-valued
multiplication. -/
structure NValuedGroupEquiv (X Y : Type*) (n : ℕ) [NValuedGroup X n] [NValuedGroup Y n] extends
    X ≃ Y where
  /-- Isomorphisms preserve the unit element. -/
  map_one' : toFun (NValuedGroup.one n) = NValuedGroup.one n
  /-- Isomorphisms preserve inversion. -/
  map_nvInv' : ∀ x : X,
    toFun (NValuedGroup.nvInv n x) = NValuedGroup.nvInv n (toFun x)
  /-- Isomorphisms preserve `n`-valued multiplication. -/
  map_nvMul' : ∀ x y : X,
    NValuedGroup.nvMul (n := n) (toFun x) (toFun y) =
      (NValuedGroup.nvMul (n := n) x y).map toFun

namespace NValuedGroupEquiv

/-- `EquivLike` instance for `NValuedGroupEquiv`. -/
instance instEquivLike {X Y : Type*} {n : ℕ} [NValuedGroup X n] [NValuedGroup Y n] :
    EquivLike (NValuedGroupEquiv X Y n) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact Equiv.coe_fn_injective h₁

/-- The identity isomorphism of an `n`-valued group. -/
def refl (X : Type*) (n : ℕ) [NValuedGroup X n] : NValuedGroupEquiv X X n where
  toEquiv := Equiv.refl X
  map_one' := rfl
  map_nvInv' _ := rfl
  map_nvMul' _ _ := by simp

/-- The identity isomorphism acts as the identity function. -/
@[simp]
theorem refl_apply {X : Type*} {n : ℕ} [NValuedGroup X n] (x : X) : refl X n x = x := by
  rfl

variable {X Y Z : Type*} {n : ℕ}
variable [NValuedGroup X n] [NValuedGroup Y n] [NValuedGroup Z n]

/-- Extensionality for isomorphisms of `n`-valued groups. -/
@[ext]
theorem ext {e₁ e₂ : NValuedGroupEquiv X Y n} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Applying the underlying `Equiv` agrees with applying the `NValuedGroupEquiv`. -/
@[simp]
theorem coe_toEquiv (e : NValuedGroupEquiv X Y n) : ⇑e.toEquiv = e :=
  rfl

/-- Isomorphisms map the unit element to the unit element. -/
@[simp]
theorem map_one (e : NValuedGroupEquiv X Y n) :
    e (NValuedGroup.one n) = NValuedGroup.one n :=
  e.map_one'

/-- Isomorphisms commute with inversion. -/
@[simp]
theorem map_nvInv (e : NValuedGroupEquiv X Y n) (x : X) :
    e (NValuedGroup.nvInv n x) = NValuedGroup.nvInv n (e x) :=
  e.map_nvInv' x

/-- Isomorphisms commute with `n`-valued multiplication. -/
@[simp]
theorem map_nvMul (e : NValuedGroupEquiv X Y n) (x y : X) :
    NValuedGroup.nvMul (n := n) (e x) (e y) = (NValuedGroup.nvMul (n := n) x y).map e :=
  e.map_nvMul' x y

/-- Forget the inverse map of an isomorphism to obtain a homomorphism. -/
def toNValuedGroupHom (e : NValuedGroupEquiv X Y n) : NValuedGroupHom X Y n where
  toFun := e
  map_one' := e.map_one
  map_nvInv' := e.map_nvInv
  map_nvMul' := e.map_nvMul

/-- Applying the underlying homomorphism agrees with applying the isomorphism. -/
@[simp]
theorem toNValuedGroupHom_apply (e : NValuedGroupEquiv X Y n) (x : X) :
    e.toNValuedGroupHom x = e x := by
  rfl

/-- The forgetful map from isomorphisms to homomorphisms is injective. -/
theorem toNValuedGroupHom_injective :
    Function.Injective (toNValuedGroupHom (X := X) (Y := Y) (n := n)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- The inverse of an isomorphism of `n`-valued groups. -/
def symm (e : NValuedGroupEquiv X Y n) : NValuedGroupEquiv Y X n where
  toEquiv := e.toEquiv.symm
  map_one' := by
    apply e.toEquiv.injective
    change e.toEquiv (e.toEquiv.symm (NValuedGroup.one n)) = e.toEquiv (NValuedGroup.one n)
    rw [e.toEquiv.apply_symm_apply]
    exact e.map_one'.symm
  map_nvInv' y := by
    apply e.toEquiv.injective
    change e.toEquiv (e.toEquiv.symm (NValuedGroup.nvInv n y)) =
      e.toEquiv (NValuedGroup.nvInv n (e.toEquiv.symm y))
    rw [e.toEquiv.apply_symm_apply]
    change NValuedGroup.nvInv n y = e (NValuedGroup.nvInv n (e.toEquiv.symm y))
    rw [e.map_nvInv]
    change NValuedGroup.nvInv n y = NValuedGroup.nvInv n (e.toEquiv (e.toEquiv.symm y))
    rw [e.toEquiv.apply_symm_apply]
  map_nvMul' y₁ y₂ := by
    apply Sym.map_injective e.toEquiv.injective n
    have hl : (NValuedGroup.nvMul (n := n) (e.toEquiv.symm y₁) (e.toEquiv.symm y₂)).map
        e.toEquiv = NValuedGroup.nvMul (n := n) y₁ y₂ := by
      rw [coe_toEquiv, ← e.map_nvMul]
      change NValuedGroup.nvMul (n := n) (e.toEquiv (e.toEquiv.symm y₁))
        (e.toEquiv (e.toEquiv.symm y₂)) = NValuedGroup.nvMul (n := n) y₁ y₂
      rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
    have hr : ((NValuedGroup.nvMul (n := n) y₁ y₂).map e.toEquiv.symm).map
        (e.toEquiv : X → Y) = NValuedGroup.nvMul (n := n) y₁ y₂ := by
      rw [Sym.map_map, Equiv.self_comp_symm, Sym.map_id]
    exact hl.trans hr.symm

/-- Left inverse cancellation for `NValuedGroupEquiv.symm`. -/
@[simp]
theorem symm_apply_apply (e : NValuedGroupEquiv X Y n) (x : X) : e.symm (e x) = x :=
  e.left_inv x

/-- Right inverse cancellation for `NValuedGroupEquiv.symm`. -/
@[simp]
theorem apply_symm_apply (e : NValuedGroupEquiv X Y n) (y : Y) : e (e.symm y) = y :=
  e.right_inv y

/-- Double inversion of an isomorphism recovers the original isomorphism. -/
@[simp]
theorem symm_symm (e : NValuedGroupEquiv X Y n) : e.symm.symm = e :=
  ext fun _ ↦ rfl

/-- The inverse of the identity isomorphism is the identity isomorphism. -/
@[simp]
theorem symm_refl : (refl X n).symm = refl X n := by
  rfl

/-- Composition of isomorphisms of `n`-valued groups. -/
def trans (e₁ : NValuedGroupEquiv X Y n) (e₂ : NValuedGroupEquiv Y Z n) :
    NValuedGroupEquiv X Z n where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_one' := by simp
  map_nvInv' x := by simp
  map_nvMul' x y := by
    change NValuedGroup.nvMul (n := n) (e₂ (e₁ x)) (e₂ (e₁ y)) =
      (NValuedGroup.nvMul (n := n) x y).map (e₂ ∘ e₁)
    rw [e₂.map_nvMul, e₁.map_nvMul, Sym.map_map]

/-- Composition of isomorphisms acts as function composition. -/
@[simp]
theorem trans_apply (e₁ : NValuedGroupEquiv X Y n) (e₂ : NValuedGroupEquiv Y Z n) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by
  rfl

/-- Inverting a composition reverses the order of isomorphisms. -/
@[simp]
theorem symm_trans (e₁ : NValuedGroupEquiv X Y n) (e₂ : NValuedGroupEquiv Y Z n) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm :=
  ext fun _ ↦ rfl

end NValuedGroupEquiv

end PaperLib.Group
