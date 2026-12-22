module

public import PaperLib.GroupTheory.GroupAction.RootedTree.Basic

/-!
# Finite Truncated Rooted Tree Automorphisms and Iterated Wreath Products

This module develops automorphisms of finite-depth truncated regular rooted trees
$X^{[d]} = \bigsqcup_{k=0}^d X^k$ over an alphabet $X$ and their iterated permutation wreath
product decomposition, building on `PaperLib.GroupTheory.GroupAction.RootedTree.Basic` and
Layer 2 permutation wreath products (`TauCeti.WreathProduct`):

1. **Finite-depth truncated rooted tree automorphisms (`TruncatedTreeAut X d`)**:
   Prefix-preserving families of level permutations up to depth $d$ (`IsTruncatedTreeAut`), the
   group `TruncatedTreeAut X d`, level evaluation homomorphisms `levelHom` and `bottomHom` (with
   `bottomHom_injective`), depth-$0$ uniqueness (`instUniqueZero`), and the depth-$1$ group
   isomorphism `depthOneMulEquiv : TruncatedTreeAut X 1 ≃* Equiv.Perm X`.
2. **Truncation, trivial extension, and transition homomorphisms**:
   The depth-$d$ truncation homomorphism `TreeAut.truncHom`, its trivial-extension right inverse
   `TruncatedTreeAut.extendHom` (`TreeAut.truncHom_extendHom`, `TreeAut.truncHom_surjective`,
   `TruncatedTreeAut.extendHom_injective`), and surjective transition homomorphisms
   `TruncatedTreeAut.castLE` and `TruncatedTreeAut.castSucc`.
3. **Truncated sections, iterated wreath products, and finite-alphabet cardinalities**:
   Truncated vertex sections `TruncatedTreeAut.restrict` and single-letter sections
   `TruncatedTreeAut.restrictLetter`, the iterated wreath product isomorphism
   `TruncatedTreeAut.wreathMulEquiv : TruncatedTreeAut X (d + 1) ≃*
     TauCeti.WreathProduct (TruncatedTreeAut X d) X`,
   compatibility `TruncatedTreeAut.wreathMulEquiv_truncHom` with `TreeAut.wreathMulEquiv`, and
   cardinality formulas `card_zero`, `card_one_eq_card_perm`, `card_one`, and `card_succ`.

## Main declarations

- `IsTruncatedTreeAut`, `isTruncatedTreeAut_one`, `not_isTruncatedTreeAut_swap_fin2`,
  `TruncatedTreeAut.exists_ne_one_isTruncatedTreeAut`, `truncatedTreeAutSubgroup`,
  `TruncatedTreeAut`
- `TruncatedTreeAut.levelHom`, `TruncatedTreeAut.levelPerm`, `TruncatedTreeAut.bottomHom`,
  `TruncatedTreeAut.bottomHom_injective`, `TruncatedTreeAut.firstLevelPerm`,
  `TruncatedTreeAut.firstLevelHom`, `TruncatedTreeAut.instUniqueZero`,
  `TruncatedTreeAut.depthOneMulEquiv`, `TruncatedTreeAut.instNontrivial`
- `TreeAut.truncHom`, `TruncatedTreeAut.extendHom`, `TreeAut.truncHom_extendHom`,
  `TreeAut.truncHom_surjective`, `TruncatedTreeAut.extendHom_injective`,
  `TruncatedTreeAut.castLE`, `TruncatedTreeAut.castSucc`, `TruncatedTreeAut.castLE_truncHom`,
  `TruncatedTreeAut.castLE_surjective`
- `TruncatedTreeAut.restrict`, `TruncatedTreeAut.restrictLetter`, `TruncatedTreeAut.wreathMk`,
  `TruncatedTreeAut.wreathMulEquiv`, `TruncatedTreeAut.wreathMulEquiv_truncHom`,
  `TruncatedTreeAut.card_zero`, `TruncatedTreeAut.card_one_eq_card_perm`,
  `TruncatedTreeAut.card_one`, `TruncatedTreeAut.card_succ`

## References

* Ruslan Skuratovskii, *Normal subgroups of iterated wreath products of symmetric groups and
  alternating with symmetric groups*, arXiv:2108.03752 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### 1. Finite-Depth Truncated Rooted Tree Automorphisms -/

section TruncatedTreeAutomorphisms

/-- A family of level permutations $p = (p_k)_{0 \le k \le d} \in \prod_{k=0}^d \mathrm{Sym}(X^k)$
is a depth-$d$ truncated tree automorphism if it preserves the prefix relation across all levels
$0 \le i, j \le d$. -/
def IsTruncatedTreeAut {X : Type*} {d : ℕ}
    (p : ∀ k : Fin (d + 1), Equiv.Perm (List.Vector X k.val)) : Prop :=
  ∀ ⦃i j : Fin (d + 1)⦄ ⦃v : List.Vector X i.val⦄ ⦃w : List.Vector X j.val⦄,
    v.toList <+: w.toList → (p i v).toList <+: (p j w).toList

/-- Definitional unfolding of `IsTruncatedTreeAut p`. -/
theorem isTruncatedTreeAut_def {X : Type*} {d : ℕ}
    (p : ∀ k : Fin (d + 1), Equiv.Perm (List.Vector X k.val)) :
    IsTruncatedTreeAut p =
      ∀ ⦃i j : Fin (d + 1)⦄ ⦃v : List.Vector X i.val⦄ ⦃w : List.Vector X j.val⦄,
        v.toList <+: w.toList → (p i v).toList <+: (p j w).toList := rfl

/-- `IsTruncatedTreeAut p` holds iff the level permutations `p` preserve prefix
inclusions. -/
@[grind =]
theorem isTruncatedTreeAut_iff {X : Type*} {d : ℕ}
    {p : ∀ k : Fin (d + 1), Equiv.Perm (List.Vector X k.val)} :
    IsTruncatedTreeAut p ↔
      ∀ ⦃i j : Fin (d + 1)⦄ ⦃v : List.Vector X i.val⦄ ⦃w : List.Vector X j.val⦄,
        v.toList <+: w.toList → (p i v).toList <+: (p j w).toList := Iff.rfl

/-- The identity family of level permutations is a depth-$d$ truncated tree automorphism. -/
theorem isTruncatedTreeAut_one {X : Type*} {d : ℕ} :
    IsTruncatedTreeAut (1 : ∀ k : Fin (d + 1), Equiv.Perm (List.Vector X k.val)) :=
  fun _ _ _ _ hvw ↦ hvw

/-- On the binary tree of depth $2$, fixing level $1$ while swapping $[0, 0]$ and $[1, 0]$ on
level $2$ violates prefix preservation. -/
theorem not_isTruncatedTreeAut_swap_fin2 :
    ¬ IsTruncatedTreeAut (X := Fin 2) (d := 2)
      (fun k ↦ match k with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => 1
        | ⟨2, _⟩ => Equiv.swap ⟨[0, 0], rfl⟩ ⟨[1, 0], rfl⟩) := by
  intro h
  let v : List.Vector (Fin 2) 1 := ⟨[0], rfl⟩
  let w₀ : List.Vector (Fin 2) 2 := ⟨[0, 0], rfl⟩
  let w₁ : List.Vector (Fin 2) 2 := ⟨[1, 0], rfl⟩
  have hpref : ((1 : Equiv.Perm (List.Vector (Fin 2) 1)) v).toList <+:
      (Equiv.swap w₀ w₁ w₀).toList :=
    @h ⟨1, by omega⟩ ⟨2, by omega⟩ v w₀ ⟨[0], rfl⟩
  rw [Equiv.Perm.one_apply, Equiv.swap_apply_left] at hpref
  simp [v, w₁, List.Vector.toList] at hpref

/-- Subgroup $\mathrm{Aut}(X^{[d]}) \le \prod_{k=0}^d \mathrm{Sym}(X^k)$ of prefix-preserving
families of level permutations up to depth $d$. -/
def truncatedTreeAutSubgroup (X : Type*) (d : ℕ) :
    Subgroup (∀ k : Fin (d + 1), Equiv.Perm (List.Vector X k.val)) where
  carrier := {p | IsTruncatedTreeAut p}
  one_mem' := isTruncatedTreeAut_one
  mul_mem' hp hq _ _ _ _ hvw := hp (hq hvw)
  inv_mem' {p} hp i j v w hvw := by
    have hij : i.val ≤ j.val := by simpa [v.toList_length, w.toList_length] using hvw.length_le
    let u : List.Vector X i.val :=
      ⟨(p⁻¹ j w).toList.take i.val,
        by rw [List.length_take, (p⁻¹ j w).toList_length, Nat.min_eq_left hij]⟩
    have hpu_pref : (p i u).toList <+: w.toList := by
      simpa using hp (v := u) (w := p⁻¹ j w) (List.take_prefix i.val (p⁻¹ j w).toList)
    have hpu_eq : p i u = v := List.Vector.eq _ _ <| by
      rw [List.prefix_iff_eq_take, v.toList_length] at hvw
      rw [List.prefix_iff_eq_take, (p i u).toList_length] at hpu_pref
      exact hpu_pref.trans hvw.symm
    have hu_eq : u = p⁻¹ i v := (p i).injective (by simp [hpu_eq])
    exact hu_eq ▸ List.take_prefix i.val (p⁻¹ j w).toList

/-- Membership in `truncatedTreeAutSubgroup X d` holds iff `IsTruncatedTreeAut p`. -/
@[simp, grind =]
theorem mem_truncatedTreeAutSubgroup_iff {X : Type*} {d : ℕ}
    {p : ∀ k : Fin (d + 1), Equiv.Perm (List.Vector X k.val)} :
    p ∈ truncatedTreeAutSubgroup X d ↔ IsTruncatedTreeAut p := Iff.rfl

/-- Group $\mathrm{Aut}(X^{[d]})$ of automorphisms of the finite-depth rooted tree
$X^{[d]} = \bigsqcup_{k=0}^d X^k$ of words of length at most $d$ over $X$. -/
def TruncatedTreeAut (X : Type*) (d : ℕ) : Type _ := ↥(truncatedTreeAutSubgroup X d)

namespace TruncatedTreeAut

variable {X : Type*}

/-- Group structure on `TruncatedTreeAut X d` under levelwise composition. -/
instance instGroup (d : ℕ) : Group (TruncatedTreeAut X d) :=
  Subgroup.toGroup (truncatedTreeAutSubgroup X d)

/-- Inhabited instance on `TruncatedTreeAut X d`, witnessed by $1$. -/
instance instInhabited (d : ℕ) : Inhabited (TruncatedTreeAut X d) := ⟨1⟩

/-- `TruncatedTreeAut X d` over a finite alphabet $X$ is finite at every depth $d$. -/
instance instFinite [Finite X] (d : ℕ) : Finite (TruncatedTreeAut X d) := Subtype.finite

/-- Level-$k$ evaluation homomorphism $\mathrm{Aut}(X^{[d]}) \to \mathrm{Sym}(X^k)$ for
$k \in \{0, \dots, d\}$. -/
def levelHom {d : ℕ} (k : Fin (d + 1)) :
    TruncatedTreeAut X d →* Equiv.Perm (List.Vector X k.val) where
  toFun p := p.val k
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `levelHom k p` as `p.1 k`. -/
theorem levelHom_def {d : ℕ} (k : Fin (d + 1)) (p : TruncatedTreeAut X d) :
    levelHom k p = p.val k := rfl

/-- Extensionality for `TruncatedTreeAut X d` via levelwise equality. -/
@[ext]
theorem ext {d : ℕ} {p q : TruncatedTreeAut X d}
    (h : ∀ (k : Fin (d + 1)) (v : List.Vector X k.val), levelHom k p v = levelHom k q v) :
    p = q :=
  Subtype.ext <| funext fun k ↦ Equiv.ext (h k)

/-- At depth $0$, the root-only tree $X^{[0]}$ admits at most one automorphism. -/
instance instSubsingletonZero : Subsingleton (TruncatedTreeAut X 0) :=
  ⟨fun _ _ ↦ ext fun ⟨_, hk⟩ _ ↦ List.Vector.eq_of_length_zero (by omega) _ _⟩

/-- `Unique` instance on `TruncatedTreeAut X 0`, with unique element $1$. -/
instance instUniqueZero : Unique (TruncatedTreeAut X 0) :=
  ⟨⟨1⟩, fun _ ↦ Subsingleton.elim _ _⟩

/-- Every truncated tree automorphism preserves the prefix relation across levels. -/
theorem isPrefix_apply {d : ℕ} (p : TruncatedTreeAut X d) {i j : Fin (d + 1)}
    {v : List.Vector X i.val} {w : List.Vector X j.val} (h : v.toList <+: w.toList) :
    (levelHom i p v).toList <+: (levelHom j p w).toList := p.property h

/-- Level-$k$ permutation induced by $p \in \mathrm{Aut}(X^{[d]})$ for $k \le d$. -/
def levelPerm {d k : ℕ} (hk : k ≤ d) (p : TruncatedTreeAut X d) :
    Equiv.Perm (List.Vector X k) :=
  levelHom ⟨k, Nat.lt_succ_of_le hk⟩ p

/-- Definitional unfolding of `p.levelPerm hk` via `levelHom`. -/
theorem levelPerm_def {d k : ℕ} (hk : k ≤ d) (p : TruncatedTreeAut X d) :
    p.levelPerm hk = levelHom ⟨k, Nat.lt_succ_of_le hk⟩ p := rfl

/-- Group homomorphism $\mathrm{Aut}(X^{[d]}) \to \mathrm{Sym}(X^k)$ for $k \le d$. -/
def levelHomOfLE {d k : ℕ} (hk : k ≤ d) :
    TruncatedTreeAut X d →* Equiv.Perm (List.Vector X k) :=
  levelHom ⟨k, Nat.lt_succ_of_le hk⟩

/-- Definitional unfolding of `levelHomOfLE hk`. -/
theorem levelHomOfLE_def {d k : ℕ} (hk : k ≤ d) :
    levelHomOfLE (X := X) hk = levelHom ⟨k, Nat.lt_succ_of_le hk⟩ := rfl

/-- Evaluation of `levelHomOfLE hk p` is `p.levelPerm hk`. -/
@[simp, grind =]
theorem levelHomOfLE_apply {d k : ℕ} (hk : k ≤ d) (p : TruncatedTreeAut X d) :
    levelHomOfLE hk p = p.levelPerm hk := rfl

/-- Bottom-level action homomorphism $\mathrm{Aut}(X^{[d]}) \to \mathrm{Sym}(X^d)$. -/
def bottomHom {d : ℕ} : TruncatedTreeAut X d →* Equiv.Perm (List.Vector X d) :=
  levelHom (Fin.last d)

/-- Definitional unfolding of `bottomHom` as `levelHom (Fin.last d)`. -/
theorem bottomHom_def {d : ℕ} : bottomHom (X := X) (d := d) = levelHom (Fin.last d) := rfl

/-- Prefix compatibility between `bottomHom p u` and `p.levelPerm hk`. -/
theorem take_bottomHom_apply {d : ℕ} (p : TruncatedTreeAut X d) {k : ℕ} (hk : k ≤ d)
    (u : List.Vector X d) :
    (bottomHom p u).toList.take k =
      (p.levelPerm hk ⟨u.toList.take k,
        by rw [List.length_take, u.toList_length, Nat.min_eq_left hk]⟩).toList := by
  let vk : List.Vector X k :=
    ⟨u.toList.take k, by rw [List.length_take, u.toList_length, Nat.min_eq_left hk]⟩
  have hpref : (p.levelPerm hk vk).toList <+: (bottomHom p u).toList :=
    p.isPrefix_apply (i := ⟨k, Nat.lt_succ_of_le hk⟩) (j := Fin.last d) (v := vk) (w := u)
      (List.take_prefix k u.toList : vk.toList <+: u.toList)
  have hlen : (p.levelPerm hk vk).toList.length = k := (p.levelPerm hk vk).toList_length
  rw [List.prefix_iff_eq_take, hlen] at hpref
  exact hpref.symm

/-- The bottom-level action homomorphism $\mathrm{Aut}(X^{[d]}) \to \mathrm{Sym}(X^d)$ is
injective for every alphabet $X$ and depth $d$. -/
theorem bottomHom_injective {d : ℕ} : Function.Injective (bottomHom (X := X) (d := d)) := by
  intro p q hpq
  refine ext fun ⟨k, hk⟩ v ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact List.Vector.eq_of_length_zero rfl _ _
  · have hv_len : v.toList.length = k := v.toList_length
    have hv_ne : v.toList ≠ [] := List.ne_nil_of_length_pos (hv_len.symm ▸ hk_pos)
    let x₀ : X := v.toList.head hv_ne
    let u : List.Vector X d := ⟨v.toList ++ List.replicate (d - k) x₀,
      by rw [List.length_append, hv_len, List.length_replicate]; omega⟩
    have hu_val : u.toList = v.toList ++ List.replicate (d - k) x₀ := rfl
    have htake : u.toList.take k = v.toList := by
      rw [hu_val]; exact List.take_left' hv_len
    have hp := take_bottomHom_apply p (Nat.le_of_lt_succ hk) u
    have hq := take_bottomHom_apply q (Nat.le_of_lt_succ hk) u
    have huv : (⟨u.toList.take k,
        by rw [List.length_take, u.toList_length, Nat.min_eq_left (Nat.le_of_lt_succ hk)]⟩ :
        List.Vector X k) = v := List.Vector.eq _ _ htake
    rw [huv] at hp hq
    exact List.Vector.eq _ _ (hp.symm.trans ((congrArg (fun z : List.Vector X d ↦ z.toList.take k)
      (DFunLike.congr_fun hpq u)).trans hq))

/-- First-level permutation on $X$ induced by $p \in \mathrm{Aut}(X^{[d+1]})$. -/
def firstLevelPerm {d : ℕ} (p : TruncatedTreeAut X (d + 1)) : Equiv.Perm X :=
  List.Vector.singletonEquiv.permCongr.symm (levelHom ⟨1, Nat.succ_lt_succ (Nat.succ_pos d)⟩ p)

/-- Definitional unfolding of `p.firstLevelPerm` via `levelHom 1 p`. -/
theorem firstLevelPerm_def {d : ℕ} (p : TruncatedTreeAut X (d + 1)) :
    p.firstLevelPerm =
      List.Vector.singletonEquiv.permCongr.symm
        (levelHom ⟨1, Nat.succ_lt_succ (Nat.succ_pos d)⟩ p) := rfl

/-- First-level permutation homomorphism $\mathrm{Aut}(X^{[d+1]}) \to \mathrm{Sym}(X)$. -/
def firstLevelHom (d : ℕ) : TruncatedTreeAut X (d + 1) →* Equiv.Perm X :=
  List.Vector.singletonEquiv.symm.permCongrHom.toMonoidHom.comp
    (levelHom ⟨1, Nat.succ_lt_succ (Nat.succ_pos d)⟩)

/-- Evaluation of `firstLevelHom d p` is `p.firstLevelPerm`. -/
@[simp, grind =]
theorem firstLevelHom_apply {d : ℕ} (p : TruncatedTreeAut X (d + 1)) :
    firstLevelHom d p = p.firstLevelPerm := rfl

/-- The first-level permutation of `1` is `1`. -/
@[simp, grind =]
theorem firstLevelPerm_one {d : ℕ} :
    (1 : TruncatedTreeAut X (d + 1)).firstLevelPerm = 1 := map_one (firstLevelHom d)

/-- First-level permutation preserves multiplication. -/
@[simp, grind =]
theorem firstLevelPerm_mul {d : ℕ} (p q : TruncatedTreeAut X (d + 1)) :
    (p * q).firstLevelPerm = p.firstLevelPerm * q.firstLevelPerm := map_mul (firstLevelHom d) p q

/-- First-level permutation commutes with inversion. -/
@[simp, grind =]
theorem firstLevelPerm_inv {d : ℕ} (p : TruncatedTreeAut X (d + 1)) :
    p⁻¹.firstLevelPerm = p.firstLevelPerm⁻¹ := map_inv (firstLevelHom d) p

/-- Level-`1` action of `p` on a singleton vector applies `p.firstLevelPerm`. -/
@[simp, grind =]
theorem levelPerm_one_singleton {d : ℕ} (p : TruncatedTreeAut X (d + 1)) (x : X) :
    p.levelPerm (Nat.succ_le_succ (Nat.zero_le d)) (List.Vector.singletonEquiv x) =
      List.Vector.singletonEquiv (p.firstLevelPerm x) :=
  (List.Vector.singletonEquiv.apply_symm_apply _).symm

/-- Depth-$1$ truncated tree automorphism induced by a permutation $\sigma \in \mathrm{Sym}(X)$. -/
def depthOneOfPerm (σ : Equiv.Perm X) : TruncatedTreeAut X 1 :=
  ⟨fun k ↦ match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => List.Vector.singletonEquiv.permCongr σ, by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ v w hvw
    match i, hi with
    | 0, _ =>
      have hv0 : ((1 : Equiv.Perm (List.Vector X 0)) v).toList = [] :=
        List.length_eq_zero_iff.mp v.toList_length
      exact hv0 ▸ List.nil_prefix
    | 1, _ =>
      match j, hj with
      | 0, _ =>
        exfalso
        have hlen := hvw.length_le
        have hv1 : v.toList.length = 1 := v.toList_length
        have hw0 : w.toList.length = 0 := w.toList_length
        omega
      | 1, _ =>
        have hv1 : v.toList.length = 1 := v.toList_length
        have hw1 : w.toList.length = 1 := w.toList_length
        rw [List.prefix_iff_eq_take, hv1] at hvw
        have hvw_eq : v = w := List.Vector.eq _ _ (hvw.trans (List.take_of_length_le hw1.le))
        subst hvw_eq
        exact List.prefix_rfl⟩

/-- The first-level permutation of `depthOneOfPerm σ` is `σ`. -/
theorem firstLevelPerm_depthOneOfPerm (σ : Equiv.Perm X) :
    (depthOneOfPerm σ).firstLevelPerm = σ :=
  Equiv.ext fun x ↦ List.Vector.singletonEquiv.symm_apply_apply (σ x)

/-- Canonical group isomorphism $\mathrm{Aut}(X^{[1]}) \cong \mathrm{Sym}(X)$. -/
@[simps apply]
def depthOneMulEquiv : TruncatedTreeAut X 1 ≃* Equiv.Perm X where
  toFun p := p.firstLevelPerm
  invFun := depthOneOfPerm
  left_inv p := by
    refine ext fun ⟨k, hk⟩ v ↦ ?_
    match k, hk with
    | 0, _ => exact List.Vector.eq_of_length_zero rfl _ _
    | 1, _ =>
      obtain ⟨x, rfl⟩ := List.Vector.singletonEquiv.surjective v
      exact List.Vector.singletonEquiv.apply_symm_apply
        ((levelHom 1 p) (List.Vector.singletonEquiv x))
  right_inv := firstLevelPerm_depthOneOfPerm
  map_mul' := firstLevelPerm_mul

/-- The first-level permutation of `depthOneMulEquiv.symm σ` is `σ`. -/
@[simp, grind =]
theorem firstLevelPerm_depthOneMulEquiv_symm (σ : Equiv.Perm X) :
    (depthOneMulEquiv.symm σ).firstLevelPerm = σ :=
  firstLevelPerm_depthOneOfPerm σ

end TruncatedTreeAut

/-! ### 2. Truncation, Trivial Extension, and Transition Homomorphisms -/

/-- Depth-$d$ truncation homomorphism $\mathrm{res}_d : \mathrm{Aut}(X^*) \to \mathrm{Aut}(X^{[d]})$
restricting a full rooted tree automorphism to levels $0 \le k \le d$. -/
def TreeAut.truncHom {X : Type*} (d : ℕ) : TreeAut X →* TruncatedTreeAut X d where
  toFun g := ⟨fun k ↦ TreeAut.levelHom k.val g, fun _ _ _ _ hvw ↦ g.isPrefix_apply hvw⟩
  map_one' := rfl
  map_mul' _ _ := rfl

namespace TruncatedTreeAut

variable {X : Type*}

/-- Level-`k` action of `truncHom d g` agrees with `TreeAut.levelHom k.1 g`. -/
@[simp, grind =]
theorem levelHom_truncHom {d : ℕ} (k : Fin (d + 1)) (g : TreeAut X) :
    levelHom k (TreeAut.truncHom d g) = TreeAut.levelHom k.val g := rfl

/-- `levelPerm hk` of `truncHom d g` agrees with `TreeAut.levelHom k g`. -/
@[simp, grind =]
theorem levelPerm_truncHom {d k : ℕ} (hk : k ≤ d) (g : TreeAut X) :
    (TreeAut.truncHom d g).levelPerm hk = TreeAut.levelHom k g := rfl

/-- `bottomHom` of `truncHom d g` agrees with `TreeAut.levelHom d g`. -/
@[simp, grind =]
theorem bottomHom_truncHom (d : ℕ) (g : TreeAut X) :
    bottomHom (TreeAut.truncHom d g) = TreeAut.levelHom d g := rfl

/-- First-level permutation of `truncHom (d + 1) g` equals `g.firstLevelPerm`. -/
@[simp, grind =]
theorem firstLevelPerm_truncHom (d : ℕ) (g : TreeAut X) :
    (TreeAut.truncHom (d + 1) g).firstLevelPerm = g.firstLevelPerm := rfl

/-- `firstLevelHom d` composed with `truncHom (d + 1)` equals `TreeAut.firstLevelHom`. -/
@[simp, grind =]
theorem firstLevelHom_comp_truncHom (d : ℕ) :
    (firstLevelHom (X := X) d).comp (TreeAut.truncHom (d + 1)) = TreeAut.firstLevelHom := rfl

/-- Action of $p \in \mathrm{Aut}(X^{[d]})$ extended trivially below depth $d$ to `List X`. -/
def extendFun {d : ℕ} (p : TruncatedTreeAut X d) (w : List X) : List X :=
  if hw : w.length ≤ d then
    (p.levelPerm hw ⟨w, rfl⟩).toList
  else
    (bottomHom p ⟨w.take d, by rw [List.length_take]; omega⟩).toList ++ w.drop d

/-- On words of length `k ≤ d`, `extendFun p` agrees with `p.levelPerm hk`. -/
theorem extendFun_toList_of_le {d k : ℕ} (hk : k ≤ d) (p : TruncatedTreeAut X d)
    (v : List.Vector X k) :
    extendFun p v.toList = (p.levelPerm hk v).toList := by
  rcases v with ⟨l, rfl⟩
  exact dite_eq_left_of_eq_true (eq_true hk)

/-- On words `u ++ s` of length `≥ d`, `extendFun p` acts via `bottomHom p u ++ s`. -/
theorem extendFun_append_of_bottom {d : ℕ} (p : TruncatedTreeAut X d) (u : List.Vector X d)
    (s : List X) :
    extendFun p (u.toList ++ s) = (bottomHom p u).toList ++ s := by
  rcases s with _ | ⟨x, s⟩
  · rw [List.append_nil, List.append_nil, extendFun_toList_of_le le_rfl p u]; rfl
  · have hlen : ¬ (u.toList ++ (x :: s)).length ≤ d := by
      rw [List.length_append, u.toList_length, List.length_cons]; omega
    simp only [extendFun, hlen, ↓reduceDIte]
    have htake : (⟨(u.toList ++ (x :: s)).take d,
        by rw [List.length_take]; omega⟩ : List.Vector X d) = u :=
      List.Vector.eq _ _ (List.take_left' u.toList_length)
    rw [htake, List.drop_left' u.toList_length]

/-- `extendFun p` preserves word length. -/
theorem length_extendFun {d : ℕ} (p : TruncatedTreeAut X d) (w : List X) :
    (extendFun p w).length = w.length := by
  by_cases hw : w.length ≤ d
  · let v : List.Vector X w.length := ⟨w, rfl⟩
    have hw_val : w = v.toList := rfl
    conv_lhs => rw [hw_val, extendFun_toList_of_le hw p v]
    exact (p.levelPerm hw v).toList_length
  · let u : List.Vector X d := ⟨w.take d, by rw [List.length_take]; omega⟩
    have hw_eq : w = u.toList ++ w.drop d := (List.take_append_drop d w).symm
    conv_lhs => rw [hw_eq, extendFun_append_of_bottom p u (w.drop d)]
    rw [List.length_append, (bottomHom p u).toList_length, List.length_drop]
    omega

/-- `extendFun 1` is the identity on `List X`. -/
theorem extendFun_one {d : ℕ} (w : List X) :
    extendFun (1 : TruncatedTreeAut X d) w = w := by
  by_cases hw : w.length ≤ d
  · exact extendFun_toList_of_le hw 1 ⟨w, rfl⟩
  · let u : List.Vector X d := ⟨w.take d, by rw [List.length_take]; omega⟩
    have hw_eq : w = u.toList ++ w.drop d := (List.take_append_drop d w).symm
    conv_lhs => rw [hw_eq, extendFun_append_of_bottom 1 u (w.drop d)]
    exact hw_eq.symm

/-- `extendFun` sends multiplication in `TruncatedTreeAut X d` to composition. -/
theorem extendFun_mul {d : ℕ} (p q : TruncatedTreeAut X d) (w : List X) :
    extendFun (p * q) w = extendFun p (extendFun q w) := by
  by_cases hw : w.length ≤ d
  · let v : List.Vector X w.length := ⟨w, rfl⟩
    have hv : w = v.toList := rfl
    rw [hv, extendFun_toList_of_le hw (p * q) v, extendFun_toList_of_le hw q v,
      extendFun_toList_of_le hw p (q.levelPerm hw v)]
    rfl
  · let u : List.Vector X d := ⟨w.take d, by rw [List.length_take]; omega⟩
    have hw_eq : w = u.toList ++ w.drop d := (List.take_append_drop d w).symm
    conv_lhs => rw [hw_eq, extendFun_append_of_bottom (p * q) u (w.drop d)]
    conv_rhs => rw [hw_eq, extendFun_append_of_bottom q u (w.drop d),
      extendFun_append_of_bottom p (bottomHom q u) (w.drop d)]
    rfl

/-- `extendFun p` preserves the prefix relation on `List X`. -/
theorem isPrefix_extendFun {d : ℕ} (p : TruncatedTreeAut X d) {v w : List X}
    (hvw : v <+: w) : extendFun p v <+: extendFun p w := by
  by_cases hw : w.length ≤ d
  · have hv : v.length ≤ d := hvw.length_le.trans hw
    let vv : List.Vector X v.length := ⟨v, rfl⟩
    let wv : List.Vector X w.length := ⟨w, rfl⟩
    have hvv : v = vv.toList := rfl
    have hwv : w = wv.toList := rfl
    rw [hvv, hwv, extendFun_toList_of_le hv p vv, extendFun_toList_of_le hw p wv]
    exact p.isPrefix_apply hvw
  · by_cases hv : v.length ≤ d
    · let vv : List.Vector X v.length := ⟨v, rfl⟩
      let u : List.Vector X d := ⟨w.take d, by rw [List.length_take]; omega⟩
      have hvv : v = vv.toList := rfl
      have hw_eq : w = u.toList ++ w.drop d := (List.take_append_drop d w).symm
      have hvu : vv.toList <+: u.toList := by
        have hu_val : u.toList = w.take d := rfl
        rw [List.prefix_iff_eq_take] at hvw ⊢
        rw [hu_val, vv.toList_length, List.take_take, Nat.min_eq_left hv]
        exact hvw
      rw [hvv, extendFun_toList_of_le hv p vv, hw_eq, extendFun_append_of_bottom p u (w.drop d)]
      exact (p.isPrefix_apply hvu).trans (List.prefix_append _ _)
    · obtain ⟨t, rfl⟩ := hvw
      let u : List.Vector X d := ⟨v.take d, by rw [List.length_take]; omega⟩
      have hv_eq : v = u.toList ++ v.drop d := (List.take_append_drop d v).symm
      have hvt_eq : v ++ t = u.toList ++ (v.drop d ++ t) := by
        rw [← List.append_assoc, ← hv_eq]
      conv_lhs => rw [hv_eq, extendFun_append_of_bottom p u (v.drop d)]
      rw [hvt_eq, extendFun_append_of_bottom p u (v.drop d ++ t), ← List.append_assoc]
      exact List.prefix_append _ _

/-- Underlying permutation of `List X` extending $p \in \mathrm{Aut}(X^{[d]})$ trivially. -/
def extendPerm {d : ℕ} (p : TruncatedTreeAut X d) : Equiv.Perm (List X) where
  toFun := extendFun p
  invFun := extendFun p⁻¹
  left_inv w := by rw [← extendFun_mul, inv_mul_cancel, extendFun_one]
  right_inv w := by rw [← extendFun_mul, mul_inv_cancel, extendFun_one]

/-- Full tree automorphism $\mathrm{ext}_d(p) \in \mathrm{Aut}(X^*)$ extending $p$ trivially. -/
def extend {d : ℕ} (p : TruncatedTreeAut X d) : TreeAut X :=
  ⟨extendPerm p, length_extendFun p, fun {_ _} hvw ↦ isPrefix_extendFun p hvw⟩

/-- Extension homomorphism $\mathrm{ext}_d : \mathrm{Aut}(X^{[d]}) \to \mathrm{Aut}(X^*)$
extending depth-$d$ automorphisms trivially below depth $d$. -/
def extendHom (d : ℕ) : TruncatedTreeAut X d →* TreeAut X where
  toFun := extend
  map_one' := TreeAut.ext extendFun_one
  map_mul' p q := TreeAut.ext (extendFun_mul p q)

/-- On words of length `k ≤ d`, `extendHom d p` agrees with `p.levelPerm hk`. -/
@[simp, grind =]
theorem extendHom_apply_of_le {d k : ℕ} (hk : k ≤ d) (p : TruncatedTreeAut X d)
    (v : List.Vector X k) : extendHom d p v.toList = (p.levelPerm hk v).toList :=
  extendFun_toList_of_le hk p v

/-- On words `u ++ s` of length `≥ d`, `extendHom d p` acts via `bottomHom p u ++ s`. -/
theorem extendHom_apply_append_bottom {d : ℕ} (p : TruncatedTreeAut X d)
    (u : List.Vector X d) (s : List X) :
    extendHom d p (u.toList ++ s) = (bottomHom p u).toList ++ s :=
  extendFun_append_of_bottom p u s

/-- Every section of `extendHom d p` at depth `d` is `1`. -/
@[simp, grind =]
theorem restrict_extendHom_bottom {d : ℕ} (p : TruncatedTreeAut X d)
    (u : List.Vector X d) : (extendHom d p).restrict u.toList = 1 := by
  refine TreeAut.ext fun s ↦ (List.append_right_inj (extendHom d p u.toList)).mp ?_
  rw [← TreeAut.apply_append, extendHom_apply_append_bottom, extendHom_apply_of_le le_rfl p u]
  rfl

end TruncatedTreeAut

/-- `TruncatedTreeAut.extendHom d` is a right inverse to `TreeAut.truncHom d`:
$\mathrm{res}_d(\mathrm{ext}_d(p)) = p$. -/
@[simp, grind =]
theorem TreeAut.truncHom_extendHom {X : Type*} (d : ℕ) (p : TruncatedTreeAut X d) :
    TreeAut.truncHom d (TruncatedTreeAut.extendHom d p) = p := by
  refine TruncatedTreeAut.ext fun ⟨k, hk⟩ v ↦ List.Vector.eq _ _ ?_
  exact TruncatedTreeAut.extendHom_apply_of_le (Nat.le_of_lt_succ hk) p v

/-- `TruncatedTreeAut.extendHom d` is a right inverse to `TreeAut.truncHom d`. -/
theorem TreeAut.rightInverse_extendHom_truncHom {X : Type*} (d : ℕ) :
    Function.RightInverse (TruncatedTreeAut.extendHom (X := X) d) (TreeAut.truncHom d) :=
  TreeAut.truncHom_extendHom d

/-- Depth-$d$ truncation $\mathrm{res}_d : \mathrm{Aut}(X^*) \to \mathrm{Aut}(X^{[d]})$ is
surjective for every depth $d$. -/
theorem TreeAut.truncHom_surjective {X : Type*} (d : ℕ) :
    Function.Surjective (TreeAut.truncHom (X := X) d) :=
  (TreeAut.rightInverse_extendHom_truncHom d).surjective

namespace TruncatedTreeAut

variable {X : Type*}

/-- The extension homomorphism $\mathrm{ext}_d : \mathrm{Aut}(X^{[d]}) \to \mathrm{Aut}(X^*)$ is
injective for every depth $d$. -/
theorem extendHom_injective (d : ℕ) : Function.Injective (extendHom (X := X) d) :=
  (TreeAut.rightInverse_extendHom_truncHom d).injective

/-- Natural left action of `TruncatedTreeAut X d` on `List.Vector X k` via `extendHom d`. -/
instance instMulActionVector (d k : ℕ) : MulAction (TruncatedTreeAut X d) (List.Vector X k) :=
  MulAction.compHom (List.Vector X k) (extendHom (X := X) d)

/-- `toList` of `p • v` equals `extendHom d p v.toList`. -/
theorem smul_toList {d k : ℕ} (p : TruncatedTreeAut X d) (v : List.Vector X k) :
    (p • v).toList = extendHom d p v.toList := rfl

/-- For `k ≤ d`, `p • v` equals `p.levelPerm hk v`. -/
@[simp, grind =]
theorem smul_eq_levelPerm {d k : ℕ} (hk : k ≤ d) (p : TruncatedTreeAut X d)
    (v : List.Vector X k) : p • v = p.levelPerm hk v :=
  List.Vector.eq _ _ (extendHom_apply_of_le hk p v)

/-- Transition homomorphism $\rho_{d_1, d_2} : \mathrm{Aut}(X^{[d_2]}) \to \mathrm{Aut}(X^{[d_1]})$
forgetting levels above $d_1 \le d_2$. -/
def castLE {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : TruncatedTreeAut X d₂ →* TruncatedTreeAut X d₁ where
  toFun p := ⟨fun k ↦ levelHom (Fin.castLE (Nat.add_le_add_right h 1) k) p,
    fun _ _ _ _ hvw ↦ p.isPrefix_apply hvw⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Single-step transition homomorphism $\mathrm{Aut}(X^{[d+1]}) \to \mathrm{Aut}(X^{[d]})$. -/
def castSucc (d : ℕ) : TruncatedTreeAut X (d + 1) →* TruncatedTreeAut X d :=
  castLE (Nat.le_succ d)

/-- Definitional unfolding of `castSucc d` as `castLE (Nat.le_succ d)`. -/
theorem castSucc_def (d : ℕ) : castSucc (X := X) d = castLE (Nat.le_succ d) := rfl

/-- Level-`k` action of `castLE h p` restricts `p` along `Fin.castLE`. -/
@[simp, grind =]
theorem levelHom_castLE {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (k : Fin (d₁ + 1))
    (p : TruncatedTreeAut X d₂) :
    levelHom k (castLE h p) = levelHom (Fin.castLE (Nat.add_le_add_right h 1) k) p := rfl

/-- `levelPerm hk` of `castLE h p` equals `p.levelPerm (hk.trans h)`. -/
@[simp, grind =]
theorem levelPerm_castLE {d₁ d₂ k : ℕ} (h : d₁ ≤ d₂) (hk : k ≤ d₁)
    (p : TruncatedTreeAut X d₂) : (castLE h p).levelPerm hk = p.levelPerm (hk.trans h) := rfl

/-- The identity transition map `TruncatedTreeAut.castLE` at depth $d$ acts as the identity. -/
@[simp, grind =]
theorem castLE_refl {d : ℕ} (p : TruncatedTreeAut X d) : castLE (le_refl d) p = p := rfl

/-- Composition law for transition homomorphisms `TruncatedTreeAut.castLE`. -/
@[simp, grind =]
theorem castLE_trans {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (p : TruncatedTreeAut X d₃) : castLE h₁₂ (castLE h₂₃ p) = castLE (h₁₂.trans h₂₃) p := rfl

/-- Transition homomorphisms `castLE` compose transitively. -/
@[simp, grind =]
theorem castLE_comp_castLE {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃) :
    (castLE (X := X) h₁₂).comp (castLE h₂₃) = castLE (h₁₂.trans h₂₃) := rfl

/-- Compatibility of `TruncatedTreeAut.castLE` with `TreeAut.truncHom`:
$\rho_{d_1, d_2} \circ \mathrm{res}_{d_2} = \mathrm{res}_{d_1}$. -/
@[simp, grind =]
theorem castLE_truncHom {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (g : TreeAut X) :
    castLE h (TreeAut.truncHom d₂ g) = TreeAut.truncHom d₁ g := rfl

/-- `castSucc d` composed with `truncHom (d + 1)` equals `truncHom d`. -/
@[simp, grind =]
theorem castSucc_truncHom (d : ℕ) (g : TreeAut X) :
    castSucc d (TreeAut.truncHom (d + 1) g) = TreeAut.truncHom d g := rfl

/-- Every transition homomorphism $\rho_{d_1, d_2}$ for $d_1 \le d_2$ is surjective. -/
theorem castLE_surjective {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : Function.Surjective (castLE (X := X) h) :=
  fun p ↦ ⟨TreeAut.truncHom d₂ (extendHom d₁ p),
    (castLE_truncHom h (extendHom d₁ p)).trans (TreeAut.truncHom_extendHom d₁ p)⟩

/-- Every single-step transition homomorphism `TruncatedTreeAut.castSucc` is surjective. -/
theorem castSucc_surjective (d : ℕ) : Function.Surjective (castSucc (X := X) d) :=
  castLE_surjective (Nat.le_succ d)

/-- Over a nontrivial alphabet $X$, `TruncatedTreeAut X d` is nontrivial for every depth $d \ge 1$.
-/
theorem nontrivial_of_one_le [Nontrivial X] {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (TruncatedTreeAut X d) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let p₁ : TruncatedTreeAut X 1 := depthOneMulEquiv.symm (Equiv.swap x y)
  have hp₁ : p₁ ≠ 1 := by
    intro h
    have hswap : Equiv.swap x y = 1 := by simpa [p₁] using congrArg depthOneMulEquiv h
    exact hxy.symm (by simpa using DFunLike.congr_fun hswap x)
  refine ⟨TreeAut.truncHom d (extendHom 1 p₁), 1, fun h ↦ hp₁ ?_⟩
  simpa using congrArg (castLE hd) h

/-- Over a nontrivial alphabet $X$, `TruncatedTreeAut X d` is nontrivial at every nonzero depth. -/
instance instNontrivial [Nontrivial X] (d : ℕ) [NeZero d] : Nontrivial (TruncatedTreeAut X d) :=
  nontrivial_of_one_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))

/-- Over a nontrivial alphabet $X$ and depth $d \ge 1$, there exists a non-identity family
satisfying `IsTruncatedTreeAut`. -/
theorem exists_ne_one_isTruncatedTreeAut [Nontrivial X] {d : ℕ} (hd : 1 ≤ d) :
    ∃ p : ∀ k : Fin (d + 1), Equiv.Perm (List.Vector X k.val),
      p ≠ 1 ∧ IsTruncatedTreeAut p := by
  have := nontrivial_of_one_le (X := X) hd
  obtain ⟨q, hq⟩ := exists_ne (1 : TruncatedTreeAut X d)
  exact ⟨q.val, Subtype.coe_ne_coe.mpr hq, q.property⟩

/-! ### 3. Truncated Sections, Iterated Wreath Products, and Cardinalities -/

/-- Truncated section $p|_v \in \mathrm{Aut}(X^{[d-k]})$ of $p \in \mathrm{Aut}(X^{[d]})$ at a
word $v \in X^k$ (taking values in the trivial depth-$0$ group when $k \ge d$). -/
def restrict {d k : ℕ} (p : TruncatedTreeAut X d) (v : List.Vector X k) :
    TruncatedTreeAut X (d - k) :=
  TreeAut.truncHom (d - k) ((extendHom d p).restrict v.toList)

/-- Definitional unfolding of `p.restrict v` via `extendHom d` and `truncHom`. -/
theorem restrict_def {d k : ℕ} (p : TruncatedTreeAut X d) (v : List.Vector X k) :
    p.restrict v = TreeAut.truncHom (d - k) ((extendHom d p).restrict v.toList) := rfl

/-- Compatibility of `TruncatedTreeAut.restrict` with `TreeAut.truncHom`. -/
@[simp, grind =]
theorem truncHom_restrict {d k : ℕ} (g : TreeAut X) (v : List.Vector X k) :
    (TreeAut.truncHom d g).restrict v = TreeAut.truncHom (d - k) (g.restrict v.toList) := by
  by_cases hk : k ≤ d
  · refine ext fun ⟨j, hj⟩ w ↦ List.Vector.eq _ _ ?_
    have hkj : k + j ≤ d := by omega
    let vw : List.Vector X (k + j) :=
      ⟨v.toList ++ w.toList, by rw [List.length_append, v.toList_length, w.toList_length]⟩
    have hvw_val : vw.toList = v.toList ++ w.toList := rfl
    have hext := extendHom_apply_of_le hkj (TreeAut.truncHom d g) vw
    rw [levelPerm_truncHom] at hext
    have hg_val : (TreeAut.levelHom (k + j) g vw).toList = g (v.toList ++ w.toList) := rfl
    have hlhs : (levelHom ⟨j, hj⟩ ((TreeAut.truncHom d g).restrict v) w).toList =
        ((extendHom d (TreeAut.truncHom d g)).restrict v.toList) w.toList := rfl
    have hrhs : (levelHom ⟨j, hj⟩ (TreeAut.truncHom (d - k) (g.restrict v.toList)) w).toList =
        (g.restrict v.toList) w.toList := rfl
    rw [hlhs, hrhs, TreeAut.restrict_apply, TreeAut.restrict_apply, ← hvw_val, hext, hg_val,
      hvw_val]
  · refine ext fun ⟨_, hj⟩ _ ↦ List.Vector.eq_of_length_zero (by omega) _ _

/-- Compatibility of `TruncatedTreeAut.restrict` and `TruncatedTreeAut.castLE` on full tree
automorphisms when $d_1 + k \le d_2$. -/
theorem castLE_restrict_truncHom {d₁ d₂ k : ℕ} (hd : d₁ + k ≤ d₂) (g : TreeAut X)
    (v : List.Vector X k) :
    castLE (Nat.le_sub_of_add_le hd) ((TreeAut.truncHom d₂ g).restrict v) =
      TreeAut.truncHom d₁ (g.restrict v.toList) := by
  rw [truncHom_restrict, castLE_truncHom]

/-- Every section of the identity truncated tree automorphism is `1`. -/
@[simp, grind =]
theorem one_restrict {d k : ℕ} (v : List.Vector X k) :
    (1 : TruncatedTreeAut X d).restrict v = 1 := by
  simp [TruncatedTreeAut.restrict]

/-- Cocycle law $(p q)|_v = p|_{q \cdot v}\,q|_v$ for truncated sections. -/
@[simp, grind =]
theorem restrict_mul {d k : ℕ} (p q : TruncatedTreeAut X d)
    (v : List.Vector X k) : (p * q).restrict v = p.restrict (q • v) * q.restrict v := by
  simp [TruncatedTreeAut.restrict, smul_toList]

/-- Inversion law $(p^{-1})|_v = (p|_{p^{-1} \cdot v})^{-1}$ for truncated sections. -/
@[simp, grind =]
theorem restrict_inv {d k : ℕ} (p : TruncatedTreeAut X d) (v : List.Vector X k) :
    p⁻¹.restrict v = (p.restrict (p⁻¹ • v))⁻¹ := by
  apply mul_left_cancel (a := p.restrict (p⁻¹ • v))
  rw [← restrict_mul, mul_inv_cancel, one_restrict, mul_inv_cancel]

/-- Compatibility of `TruncatedTreeAut.restrict` with transition maps `TruncatedTreeAut.castLE`. -/
@[simp, grind =]
theorem castLE_restrict {d₁ d₂ k : ℕ} (h : d₁ ≤ d₂)
    (p : TruncatedTreeAut X d₂) (v : List.Vector X k) :
    castLE (Nat.sub_le_sub_right h k) (p.restrict v) = (castLE h p).restrict v := by
  obtain ⟨g, rfl⟩ := TreeAut.truncHom_surjective d₂ p
  rw [castLE_truncHom, truncHom_restrict, truncHom_restrict, castLE_truncHom]

/-- Intrinsic prefix-section identity $p(v w) = (p \cdot v)\,(p|_v)(w)$ on levels $k + j \le d$. -/
theorem levelPerm_append_eq {d k j : ℕ} (hkj : k + j ≤ d) (p : TruncatedTreeAut X d)
    (v : List.Vector X k) (w : List.Vector X j) :
    (p.levelPerm hkj ⟨v.toList ++ w.toList,
      by rw [List.length_append, v.toList_length, w.toList_length]⟩).toList =
      (p • v).toList ++ ((p.restrict v).levelPerm (by omega : j ≤ d - k) w).toList := by
  obtain ⟨g, rfl⟩ := TreeAut.truncHom_surjective d p
  have hk : k ≤ d := by omega
  rw [smul_eq_levelPerm hk, truncHom_restrict, levelPerm_truncHom, levelPerm_truncHom,
    levelPerm_truncHom]
  exact g.apply_append v.toList w.toList

/-- Single-letter truncated section $p|_x = \mathrm{res}_d(\mathrm{ext}_{d+1}(p)|_x) \in
\mathrm{Aut}(X^{[d]})$ of $p \in \mathrm{Aut}(X^{[d+1]})$ at $x \in X$. -/
def restrictLetter {d : ℕ} (p : TruncatedTreeAut X (d + 1)) (x : X) : TruncatedTreeAut X d :=
  p.restrict (List.Vector.singletonEquiv x)

/-- Definitional unfolding of `p.restrictLetter x` at singleton `[x]`. -/
theorem restrictLetter_def {d : ℕ} (p : TruncatedTreeAut X (d + 1)) (x : X) :
    p.restrictLetter x = p.restrict (List.Vector.singletonEquiv x) := rfl

/-- Restricting `p` to a singleton vector `[x]` equals `p.restrictLetter x`. -/
@[simp, grind =]
theorem restrict_singleton {d : ℕ} (p : TruncatedTreeAut X (d + 1)) (x : X) :
    p.restrict (List.Vector.singletonEquiv x) = p.restrictLetter x := rfl

/-- Every first-level section of `1 : TruncatedTreeAut X (d + 1)` is `1`. -/
@[simp, grind =]
theorem one_restrictLetter {d : ℕ} (x : X) :
    (1 : TruncatedTreeAut X (d + 1)).restrictLetter x = 1 :=
  one_restrict (List.Vector.singletonEquiv x)

/-- Compatibility of `TruncatedTreeAut.restrictLetter` with `TreeAut.truncHom`. -/
@[simp, grind =]
theorem truncHom_restrictLetter (d : ℕ) (g : TreeAut X) (x : X) :
    (TreeAut.truncHom (d + 1) g).restrictLetter x = TreeAut.truncHom d (g.restrictLetter x) :=
  truncHom_restrict g (List.Vector.singletonEquiv x)

/-- Cocycle law $(p q)|_x = p|_{\sigma_q(x)}\,q|_x$ for single-letter truncated sections. -/
@[simp, grind =]
theorem restrictLetter_mul {d : ℕ} (p q : TruncatedTreeAut X (d + 1)) (x : X) :
    (p * q).restrictLetter x = p.restrictLetter (q.firstLevelPerm x) * q.restrictLetter x := by
  rw [← restrict_singleton, restrict_mul, smul_eq_levelPerm (Nat.succ_le_succ (Nat.zero_le d)),
    levelPerm_one_singleton, restrict_singleton, restrict_singleton]

/-- First-level section formula for the inverse `p⁻¹`. -/
@[simp, grind =]
theorem restrictLetter_inv {d : ℕ} (p : TruncatedTreeAut X (d + 1)) (x : X) :
    p⁻¹.restrictLetter x = (p.restrictLetter (p⁻¹.firstLevelPerm x))⁻¹ := by
  rw [← restrict_singleton, restrict_inv, smul_eq_levelPerm (Nat.succ_le_succ (Nat.zero_le d)),
    levelPerm_one_singleton, restrict_singleton]

/-- Compatibility of `TruncatedTreeAut.restrictLetter` with `TruncatedTreeAut.castLE`. -/
@[simp, grind =]
theorem castLE_restrictLetter {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (p : TruncatedTreeAut X (d₂ + 1)) (x : X) :
    castLE h (p.restrictLetter x) = (castLE (Nat.add_le_add_right h 1) p).restrictLetter x :=
  castLE_restrict (Nat.add_le_add_right h 1) p (List.Vector.singletonEquiv x)

/-- Extensionality at depth $d + 1$: two automorphisms in $\mathrm{Aut}(X^{[d+1]})$ are equal if
they induce the same first-level permutation and the same single-letter sections. -/
theorem ext_succ {d : ℕ} {p q : TruncatedTreeAut X (d + 1)}
    (hfirst : p.firstLevelPerm = q.firstLevelPerm)
    (hsec : ∀ x : X, p.restrictLetter x = q.restrictLetter x) : p = q := by
  obtain ⟨g, rfl⟩ := TreeAut.truncHom_surjective (d + 1) p
  obtain ⟨h, rfl⟩ := TreeAut.truncHom_surjective (d + 1) q
  rw [firstLevelPerm_truncHom, firstLevelPerm_truncHom] at hfirst
  have hsec' : ∀ x : X, TreeAut.truncHom d (g.restrictLetter x) =
      TreeAut.truncHom d (h.restrictLetter x) := fun x ↦ by simpa using hsec x
  refine ext fun ⟨k, hk⟩ u ↦ ?_
  rcases k with _ | m
  · exact List.Vector.eq_of_length_zero rfl _ _
  · obtain ⟨x, w, rfl⟩ := List.Vector.exists_eq_cons u
    have hm : m ≤ d := by omega
    refine List.Vector.eq _ _ ?_
    have hg : (levelHom ⟨m + 1, hk⟩ (TreeAut.truncHom (d + 1) g) (x ::ᵥ w)).toList =
        g.firstLevelPerm x :: (TreeAut.levelHom m (g.restrictLetter x) w).toList :=
      g.apply_cons x w.toList
    have hh : (levelHom ⟨m + 1, hk⟩ (TreeAut.truncHom (d + 1) h) (x ::ᵥ w)).toList =
        h.firstLevelPerm x :: (TreeAut.levelHom m (h.restrictLetter x) w).toList :=
      h.apply_cons x w.toList
    have hw_eq : TreeAut.levelHom m (g.restrictLetter x) w =
        TreeAut.levelHom m (h.restrictLetter x) w := by
      simpa using DFunLike.congr_fun (congrArg (levelPerm hm) (hsec' x)) w
    rw [hg, hh, hfirst, hw_eq]

/-- Two automorphisms in $\mathrm{Aut}(X^{[d+1]})$ are equal if and only if they induce the same
first-level permutation and the same single-letter sections. -/
theorem ext_succ_iff {d : ℕ} {p q : TruncatedTreeAut X (d + 1)} :
    p = q ↔
      p.firstLevelPerm = q.firstLevelPerm ∧ ∀ x : X, p.restrictLetter x = q.restrictLetter x :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩, fun ⟨hfirst, hsec⟩ ↦ ext_succ hfirst hsec⟩

/-- Truncated wreath constructor $\sigma(f_x)_{x \in X} \in \mathrm{Aut}(X^{[d+1]})$ from
$\sigma \in \mathrm{Sym}(X)$ and sections $f : X \to \mathrm{Aut}(X^{[d]})$. -/
def wreathMk {d : ℕ} (σ : Equiv.Perm X) (f : X → TruncatedTreeAut X d) :
    TruncatedTreeAut X (d + 1) :=
  TreeAut.truncHom (d + 1) (TreeAut.wreathMk σ (fun x ↦ extendHom d (f x)))

/-- Definitional unfolding of `wreathMk σ f` via `TreeAut.wreathMk` and `truncHom`. -/
theorem wreathMk_def {d : ℕ} (σ : Equiv.Perm X) (f : X → TruncatedTreeAut X d) :
    wreathMk σ f = TreeAut.truncHom (d + 1) (TreeAut.wreathMk σ (fun x ↦ extendHom d (f x))) := rfl

/-- The first-level permutation of `wreathMk σ f` is `σ`. -/
@[simp, grind =]
theorem firstLevelPerm_wreathMk {d : ℕ} (σ : Equiv.Perm X)
    (f : X → TruncatedTreeAut X d) : (wreathMk σ f).firstLevelPerm = σ := by
  simp [TruncatedTreeAut.wreathMk]

/-- The first-level section of `wreathMk σ f` at `x` is `f x`. -/
@[simp, grind =]
theorem restrictLetter_wreathMk {d : ℕ} (σ : Equiv.Perm X)
    (f : X → TruncatedTreeAut X d) (x : X) :
    (wreathMk σ f).restrictLetter x = f x := by
  simp [TruncatedTreeAut.wreathMk]

/-- Wreath recursion decomposition $p = \sigma_p(p|_x)_{x \in X}$ in $\mathrm{Aut}(X^{[d+1]})$. -/
@[simp, grind =]
theorem wreathMk_firstLevelPerm_restrictLetter {d : ℕ}
    (p : TruncatedTreeAut X (d + 1)) : wreathMk p.firstLevelPerm p.restrictLetter = p :=
  ext_succ (by simp) (by simp)

/-- `wreathMk 1 1` is the identity truncated tree automorphism. -/
@[simp, grind =]
theorem wreathMk_one {d : ℕ} :
    wreathMk (1 : Equiv.Perm X) (1 : X → TruncatedTreeAut X d) = 1 :=
  ext_succ (by simp) (by simp)

/-- Multiplication formula for `wreathMk`. -/
@[simp, grind =]
theorem wreathMk_mul {d : ℕ} (σ₁ σ₂ : Equiv.Perm X)
    (f₁ f₂ : X → TruncatedTreeAut X d) :
    wreathMk σ₁ f₁ * wreathMk σ₂ f₂ = wreathMk (σ₁ * σ₂) (fun x ↦ f₁ (σ₂ x) * f₂ x) :=
  ext_succ (by simp) (by simp)

/-- Inversion formula for `wreathMk`. -/
@[simp, grind =]
theorem wreathMk_inv {d : ℕ} (σ : Equiv.Perm X) (f : X → TruncatedTreeAut X d) :
    (wreathMk σ f)⁻¹ = wreathMk σ⁻¹ (fun x ↦ (f (σ⁻¹ x))⁻¹) :=
  ext_succ (by simp) (by simp)

/-- Compatibility of `TreeAut.truncHom` with `TreeAut.wreathMk` and `TruncatedTreeAut.wreathMk`. -/
@[simp, grind =]
theorem truncHom_wreathMk (d : ℕ) (σ : Equiv.Perm X) (f : X → TreeAut X) :
    TreeAut.truncHom (d + 1) (TreeAut.wreathMk σ f) =
      wreathMk σ (fun x ↦ TreeAut.truncHom d (f x)) :=
  ext_succ (by simp) (by simp)

/-- Canonical iterated wreath product isomorphism
$\Psi_d : \mathrm{Aut}(X^{[d+1]}) \xrightarrow{\sim} \mathrm{Aut}(X^{[d]}) \wr \mathrm{Sym}(X)$
into the Layer 2 permutation wreath product `TauCeti.WreathProduct (TruncatedTreeAut X d) X`. -/
def wreathMulEquiv (d : ℕ) :
    TruncatedTreeAut X (d + 1) ≃* TauCeti.WreathProduct (TruncatedTreeAut X d) X where
  toFun p := ⟨fun y ↦ p.restrictLetter ((firstLevelHom d p)⁻¹ y), firstLevelHom d p⟩
  invFun w := wreathMk w.right (fun x ↦ w.left (w.right x))
  left_inv p := by simp [wreathMk_firstLevelPerm_restrictLetter]
  right_inv w := by
    apply SemidirectProduct.ext
    · funext y; simp
    · exact firstLevelPerm_wreathMk w.right (fun x ↦ w.left (w.right x))
  map_mul' p q := by
    apply SemidirectProduct.ext
    · funext y
      simp [TauCeti.PermutationWreathProduct.mul_left, firstLevelPerm_mul, mul_inv_rev,
        restrictLetter_mul, Equiv.Perm.smul_def]
    · exact firstLevelPerm_mul p q

/-- Left coordinate of `wreathMulEquiv d p` at `y` is
`p.restrictLetter (p.firstLevelPerm⁻¹ y)`. -/
@[simp, grind =]
theorem wreathMulEquiv_apply_left (d : ℕ) (p : TruncatedTreeAut X (d + 1)) (y : X) :
    (wreathMulEquiv d p).left y = p.restrictLetter (p.firstLevelPerm⁻¹ y) := rfl

/-- Right coordinate of `wreathMulEquiv d p` is `p.firstLevelPerm`. -/
@[simp, grind =]
theorem wreathMulEquiv_apply_right (d : ℕ) (p : TruncatedTreeAut X (d + 1)) :
    (wreathMulEquiv d p).right = p.firstLevelPerm := rfl

/-- Inverse of `wreathMulEquiv d` constructs
`wreathMk w.right (fun x ↦ w.left (w.right x))`. -/
theorem wreathMulEquiv_symm_apply (d : ℕ)
    (w : TauCeti.WreathProduct (TruncatedTreeAut X d) X) :
    (wreathMulEquiv d).symm w = wreathMk w.right (fun x ↦ w.left (w.right x)) := rfl

/-- First-level permutation of `(wreathMulEquiv d).symm w` is `w.right`. -/
@[simp, grind =]
theorem firstLevelPerm_wreathMulEquiv_symm (d : ℕ)
    (w : TauCeti.WreathProduct (TruncatedTreeAut X d) X) :
    ((wreathMulEquiv d).symm w).firstLevelPerm = w.right :=
  firstLevelPerm_wreathMk w.right (fun x ↦ w.left (w.right x))

/-- First-level section of `(wreathMulEquiv d).symm w` at `x` is `w.left (w.right x)`. -/
@[simp, grind =]
theorem restrictLetter_wreathMulEquiv_symm (d : ℕ)
    (w : TauCeti.WreathProduct (TruncatedTreeAut X d) X) (x : X) :
    ((wreathMulEquiv d).symm w).restrictLetter x = w.left (w.right x) :=
  restrictLetter_wreathMk w.right (fun y ↦ w.left (w.right y)) x

/-- Compatibility of `TruncatedTreeAut.wreathMulEquiv` with `TreeAut.wreathMulEquiv` under
`TreeAut.truncHom` and `TauCeti.WreathProduct.map`. -/
theorem wreathMulEquiv_truncHom (d : ℕ) (g : TreeAut X) :
    wreathMulEquiv d (TreeAut.truncHom (d + 1) g) =
      TauCeti.WreathProduct.map (TreeAut.truncHom d) (TreeAut.wreathMulEquiv g) := by
  apply SemidirectProduct.ext
  · funext y; simp
  · simp

/-- The cardinality of $\mathrm{Aut}(X^{[0]})$ is $1$. -/
@[grind =]
theorem card_zero : Nat.card (TruncatedTreeAut X 0) = 1 := Nat.card_unique

/-- `Nat.card` of $\mathrm{Aut}(X^{[1]})$ equals `Nat.card (Equiv.Perm X)` (both $0$ if infinite).
-/
theorem card_one_eq_card_perm :
    Nat.card (TruncatedTreeAut X 1) = Nat.card (Equiv.Perm X) :=
  Nat.card_congr depthOneMulEquiv.toEquiv

/-- Over a finite alphabet $X$, $|\mathrm{Aut}(X^{[1]})| = |X|!$. -/
@[simp, grind =]
theorem card_one [Finite X] :
    Nat.card (TruncatedTreeAut X 1) = (Nat.card X).factorial :=
  card_one_eq_card_perm.trans Nat.card_perm

/-- Over a finite alphabet $X$,
$|\mathrm{Aut}(X^{[d+1]})| = |\mathrm{Aut}(X^{[d]})|^{|X|} \cdot |X|!$. -/
theorem card_succ [Finite X] (d : ℕ) :
    Nat.card (TruncatedTreeAut X (d + 1)) =
      Nat.card (TruncatedTreeAut X d) ^ Nat.card X * (Nat.card X).factorial :=
  (Nat.card_congr (wreathMulEquiv d).toEquiv).trans TauCeti.WreathProduct.card

end TruncatedTreeAut

end TruncatedTreeAutomorphisms
