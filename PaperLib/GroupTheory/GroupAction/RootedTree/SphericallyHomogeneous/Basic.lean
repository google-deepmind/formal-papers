module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.GroupTheory.GroupAction.RootedTree.Basic

/-!
# Spherically Homogeneous Rooted Trees, Vertex Sections, and Wreath Recursion

This module develops spherically homogeneous rooted trees $\mathcal{T}_X = \bigsqcup_{n \ge 0}
\prod_{i < n} X_i$ over a level-indexed alphabet sequence $X : \mathbb{N} \to \mathrm{Type}^*$,
their rooted automorphism groups `SeqTreeAut X`, vertex sections, shift and relabeling
isomorphisms, and the first-level permutational wreath decomposition:

1. **Level shifts, finite level words, and tree words**:
   `SeqTreeShift`, `LevelWord`, and `SeqTreeWord` with `nil`, `cons`, `snoc`, `append`, `take`,
   `takeLevel`, `drop`, the prefix partial order `SeqTreeWord.IsPrefix` (`≤_pref`), and canonical
   equivalences `seqTreeWordEquivList` and `seqTreeWordEquivSphericallySymmetricVertex` (with
   adjacency correspondence to `SimpleGraph.sphericallySymmetricTree`).
2. **Automorphism groups, level actions, and vertex sections**:
   `IsSeqTreeAutPerm`, `seqTreeAutSubgroup`, and `SeqTreeAut X` with `Group`, `EquivLike`,
   `MulAction` on `SeqTreeWord X` and `LevelWord X n`, `levelHom`, `firstLevelPerm`,
   `firstLevelHom`, vertex sections `SeqTreeAut.restrict`, and single-letter sections
   `SeqTreeAut.restrictLetter` satisfying the section cocycle laws.
3. **Relabeling, shift isomorphisms, `TreeAut` specialization, and wreath recursion**:
   `SeqTreeAut.relabelMulEquiv`, `SeqTreeAut.shiftZeroMulEquiv`, `SeqTreeAut.shiftAddMulEquiv`
   (giving `SeqTreeAut.restrict_append`), `seqTreeAutEquivTreeAut`, `SeqTreeAut.wreathMk`,
   `SeqTreeAut.instNontrivial`, `SeqTreeAut.wreathMulEquiv`, and `exists_ne_one_isSeqTreeAutPerm`.

Rooted, truncated, and finitary automorphisms and level transitivity are developed in
`PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Truncated`.

## Main declarations

- `SeqTreeShift`, `LevelWord`, `LevelWord.singletonEquiv`, `LevelWord.append`, `SeqTreeWord`,
  `SeqTreeWord.nil`, `SeqTreeWord.cons`, `SeqTreeWord.snoc`, `SeqTreeWord.append`,
  `SeqTreeWord.take`, `SeqTreeWord.drop`, `SeqTreeWord.IsPrefix`
- `seqTreeWordEquivList`, `seqTreeWordEquivSphericallySymmetricVertex`,
  `sphericallySymmetricTree_adj_seqTreeWordEquiv_iff`
- `IsSeqTreeAutPerm`, `seqTreeAutSubgroup`, `SeqTreeAut`, `SeqTreeAut.levelHom`,
  `SeqTreeAut.firstLevelPerm`, `SeqTreeAut.firstLevelHom`, `SeqTreeAut.restrict`,
  `SeqTreeAut.restrictLetter`
- `SeqTreeAut.relabelMulEquiv`, `SeqTreeAut.shiftZeroMulEquiv`, `SeqTreeAut.shiftAddMulEquiv`,
  `SeqTreeAut.restrict_append`, `seqTreeAutEquivTreeAut`, `SeqTreeAut.wreathMk`,
  `SeqTreeAut.instNontrivial`, `SeqTreeAut.wreathMulEquiv`, `exists_ne_one_isSeqTreeAutPerm`

## References

* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Alphabet Shifts, Level Words, and Spherically Homogeneous Tree Words -/

/-- Shifted alphabet sequence $X^{[\ell]}_k := X_{\ell + k}$ below any vertex of level $\ell$. -/
abbrev SeqTreeShift (X : ℕ → Type*) (ℓ : ℕ) : ℕ → Type _ := fun k ↦ X (ℓ + k)

theorem seqTreeShift_def (X : ℕ → Type*) (ℓ : ℕ) : SeqTreeShift X ℓ = fun k ↦ X (ℓ + k) := rfl

theorem seqTreeShift_apply (X : ℕ → Type*) (ℓ k : ℕ) : SeqTreeShift X ℓ k = X (ℓ + k) := rfl

/-- Words $\prod_{i < n} X_i$ of exact length $n$ over a level-indexed alphabet sequence $X$. -/
abbrev LevelWord (X : ℕ → Type*) (n : ℕ) : Type _ := ∀ i : Fin n, X i

namespace LevelWord

variable {X : ℕ → Type*}

/-- The unique empty word of length $0$ over $X$. -/
@[expose] def nil : LevelWord X 0 := fun i ↦ i.elim0

/-- Any two words of length $n = 0$ over $X$ coincide. -/
theorem eq_of_zero {n : ℕ} (hn : n = 0) (u v : LevelWord X n) : u = v := by
  subst hn; exact funext fun i ↦ i.elim0

/-- Level $0$ has `LevelWord.nil` as its unique inhabitant. -/
instance instUniqueZero : Unique (LevelWord X 0) where
  default := nil
  uniq u := eq_of_zero rfl u nil

/-- Canonical bijection $X_0 \simeq X^1$ identifying a first-level letter with a length-$1$ word. -/
@[expose] def singletonEquiv : X 0 ≃ LevelWord X 1 where
  toFun x := Fin.cases x (fun i ↦ i.elim0)
  invFun w := w 0
  left_inv _ := rfl
  right_inv _ := funext (Fin.cases rfl (fun i ↦ i.elim0))

@[simp, grind =]
theorem singletonEquiv_zero (x : X 0) : singletonEquiv x 0 = x := rfl

@[simp, grind =]
theorem singletonEquiv_symm_apply (w : LevelWord X 1) : singletonEquiv.symm w = w 0 := rfl

/-- Concatenation $v u \in X^{\ell + d}$ of $v \in X^\ell$ and $u \in (X^{[\ell]})^d$. -/
@[expose] def append {ℓ d : ℕ} (v : LevelWord X ℓ) (u : LevelWord (SeqTreeShift X ℓ) d) :
    LevelWord X (ℓ + d) :=
  @Fin.addCases ℓ d (fun j ↦ X j.val) v u

@[simp, grind =]
theorem append_castAdd {ℓ d : ℕ} (v : LevelWord X ℓ) (u : LevelWord (SeqTreeShift X ℓ) d)
    (i : Fin ℓ) : append v u (Fin.castAdd d i) = v i :=
  Fin.addCases_left i

@[simp, grind =]
theorem append_natAdd {ℓ d : ℕ} (v : LevelWord X ℓ) (u : LevelWord (SeqTreeShift X ℓ) d)
    (i : Fin d) : append v u (Fin.natAdd ℓ i) = u i :=
  Fin.addCases_right i

/-- Every word in `LevelWord X (ℓ + d)` splits as `append` of its `ℓ`-prefix and `d`-suffix. -/
theorem append_castAdd_natAdd {ℓ d : ℕ} (v : LevelWord X (ℓ + d)) :
    append (fun i ↦ v (Fin.castAdd d i)) (fun i ↦ v (Fin.natAdd ℓ i)) = v :=
  funext (Fin.addCases (fun i ↦ append_castAdd _ _ i) (fun i ↦ append_natAdd _ _ i))

/-- Truncation of $v \in X^n$ to its length-$k$ prefix for $k \le n$. -/
@[expose] def take {n k : ℕ} (hk : k ≤ n) (v : LevelWord X n) : LevelWord X k :=
  fun i ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

@[simp, grind =]
theorem take_apply {n k : ℕ} (hk : k ≤ n) (v : LevelWord X n) (i : Fin k) :
    v.take hk i = v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := rfl

/-- Coordinatewise cast along an index equality `hab : a = b`. -/
theorem cast_apply {m a b : ℕ} (w : LevelWord X m) (hab : a = b) (ha : a < m) (hb : b < m) :
    Equiv.cast (congrArg X hab.symm) (w ⟨b, hb⟩) = w ⟨a, ha⟩ := by
  subst hab; rfl

end LevelWord

/-- Vertex set $\mathcal{T}_X = \bigsqcup_{n \in \mathbb{N}} \prod_{i < n} X_i$ of the spherically
homogeneous rooted tree associated with $X$. -/
abbrev SeqTreeWord (X : ℕ → Type*) : Type _ := Σ n : ℕ, LevelWord X n

namespace SeqTreeWord

variable {X : ℕ → Type*}

/-- Pointwise extensionality for `SeqTreeWord X` via homogeneous coordinate equality. -/
theorem ext {u v : SeqTreeWord X} (h₁ : u.1 = v.1)
    (h₂ : ∀ (i : ℕ) (hi : i < u.1), u.2 ⟨i, hi⟩ = v.2 ⟨i, hi.trans_eq h₁⟩) : u = v := by
  rcases u with ⟨n, f⟩; rcases v with ⟨m, g⟩
  dsimp only at h₁ h₂; subst h₁
  exact congrArg (Sigma.mk n) (funext fun ⟨i, hi⟩ ↦ h₂ i hi)

/-- Root vertex $\emptyset = \langle 0, \mathrm{nil} \rangle$ of `SeqTreeWord X`. -/
@[expose] def nil : SeqTreeWord X := ⟨0, LevelWord.nil⟩

/-- Inhabited instance on `SeqTreeWord X`, witnessed by `nil`. -/
instance instInhabited : Inhabited (SeqTreeWord X) := ⟨nil⟩

@[simp, grind =]
theorem fst_nil : (nil : SeqTreeWord X).1 = 0 := rfl

@[simp]
theorem eq_nil_iff_fst_eq_zero {u : SeqTreeWord X} : u = nil ↔ u.1 = 0 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ ext h fun _ hi ↦ absurd hi (h ▸ Nat.not_lt_zero _)⟩

/-- Concatenation $v w \in \mathcal{T}_X$ of length $\ell + |w|$ combining $v \in X^\ell$ and
$w \in \mathcal{T}_{X^{[\ell]}}$. -/
@[expose]
def append {ℓ : ℕ} (v : LevelWord X ℓ) (w : SeqTreeWord (SeqTreeShift X ℓ)) : SeqTreeWord X :=
  ⟨ℓ + w.1, LevelWord.append v w.2⟩

@[simp, grind =]
theorem fst_append {ℓ : ℕ} (v : LevelWord X ℓ) (w : SeqTreeWord (SeqTreeShift X ℓ)) :
    (append v w).1 = ℓ + w.1 := rfl

@[simp, grind =]
theorem append_snd_lt {ℓ : ℕ} (v : LevelWord X ℓ) (w : SeqTreeWord (SeqTreeShift X ℓ))
    {i : ℕ} (hi : i < (append v w).1) (h : i < ℓ) : (append v w).2 ⟨i, hi⟩ = v ⟨i, h⟩ :=
  LevelWord.append_castAdd v w.2 ⟨i, h⟩

@[simp, grind =]
theorem append_snd_add {ℓ : ℕ} (v : LevelWord X ℓ) (w : SeqTreeWord (SeqTreeShift X ℓ))
    (j : ℕ) (hj : ℓ + j < (append v w).1) :
    (append v w).2 ⟨ℓ + j, hj⟩ = w.2 ⟨j, Nat.lt_of_add_lt_add_left hj⟩ :=
  LevelWord.append_natAdd v w.2 ⟨j, Nat.lt_of_add_lt_add_left hj⟩

@[simp, grind =]
theorem append_nil_right {ℓ : ℕ} (v : LevelWord X ℓ) :
    append v (nil : SeqTreeWord (SeqTreeShift X ℓ)) = ⟨ℓ, v⟩ :=
  ext (Nat.add_zero ℓ) fun _ hi ↦ append_snd_lt v nil hi (hi.trans_eq (Nat.add_zero ℓ))

/-- Prepending $x \in X_0$ to a shifted tree word $w \in \mathcal{T}_{X^{[1]}}$. -/
@[expose] def cons (x : X 0) (w : SeqTreeWord (SeqTreeShift X 1)) : SeqTreeWord X :=
  append (LevelWord.singletonEquiv x) w

theorem cons_def (x : X 0) (w : SeqTreeWord (SeqTreeShift X 1)) :
    cons x w = append (LevelWord.singletonEquiv x) w := rfl

@[simp, grind =]
theorem fst_cons (x : X 0) (w : SeqTreeWord (SeqTreeShift X 1)) : (cons x w).1 = 1 + w.1 := rfl

/-- Appending a child letter $x \in X_{|u|}$ at the end of a tree word $u \in \mathcal{T}_X$. -/
@[expose] def snoc (u : SeqTreeWord X) (x : X u.1) : SeqTreeWord X :=
  ⟨u.1 + 1, @Fin.lastCases u.1 (fun j ↦ X j.val) x u.2⟩

@[simp, grind =]
theorem fst_snoc (u : SeqTreeWord X) (x : X u.1) : (u.snoc x).1 = u.1 + 1 := rfl

@[simp, grind =]
theorem snoc_snd_lt (u : SeqTreeWord X) (x : X u.1) {i : ℕ} (hi : i < (u.snoc x).1)
    (h : i < u.1) : (u.snoc x).2 ⟨i, hi⟩ = u.2 ⟨i, h⟩ :=
  @Fin.lastCases_castSucc u.1 (fun j ↦ X j.val) x u.2 ⟨i, h⟩

@[simp, grind =]
theorem snoc_snd_self (u : SeqTreeWord X) (x : X u.1) :
    (u.snoc x).2 ⟨u.1, Nat.lt_succ_self u.1⟩ = x :=
  @Fin.lastCases_last u.1 (fun j ↦ X j.val) x u.2

/-- Prefix truncation of $u \in \mathcal{T}_X$ to at most $\ell$ letters. -/
@[expose] def take (ℓ : ℕ) (u : SeqTreeWord X) : SeqTreeWord X :=
  ⟨min ℓ u.1, fun i ↦ u.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_right ℓ u.1)⟩⟩

@[simp, grind =]
theorem fst_take (ℓ : ℕ) (u : SeqTreeWord X) : (u.take ℓ).1 = min ℓ u.1 := rfl

/-- Exact level-$\ell$ prefix of $u \in \mathcal{T}_X$ when $\ell \le |u|$. -/
@[expose] def takeLevel {ℓ : ℕ} (u : SeqTreeWord X) (h : ℓ ≤ u.1) : LevelWord X ℓ := u.2.take h

@[simp, grind =]
theorem takeLevel_apply {ℓ : ℕ} (u : SeqTreeWord X) (h : ℓ ≤ u.1) (i : Fin ℓ) :
    u.takeLevel h i = u.2 ⟨i.val, lt_of_lt_of_le i.isLt h⟩ := rfl

/-- Suffix of $u \in \mathcal{T}_X$ in $\mathcal{T}_{X^{[\ell]}}$ after dropping $\ell$ letters. -/
@[expose] def drop (ℓ : ℕ) (u : SeqTreeWord X) : SeqTreeWord (SeqTreeShift X ℓ) :=
  ⟨u.1 - ℓ, fun i ↦ u.2 ⟨ℓ + i.val, by omega⟩⟩

@[simp, grind =]
theorem fst_drop (ℓ : ℕ) (u : SeqTreeWord X) : (u.drop ℓ).1 = u.1 - ℓ := rfl

@[simp, grind =]
theorem takeLevel_append {ℓ : ℕ} (v : LevelWord X ℓ) (w : SeqTreeWord (SeqTreeShift X ℓ)) :
    (append v w).takeLevel (Nat.le_add_right ℓ w.1) = v :=
  funext fun i ↦ append_snd_lt v w (lt_of_lt_of_le i.isLt (Nat.le_add_right ℓ w.1)) i.isLt

@[simp, grind =]
theorem drop_append {ℓ : ℕ} (v : LevelWord X ℓ) (w : SeqTreeWord (SeqTreeShift X ℓ)) :
    (append v w).drop ℓ = w :=
  ext (by simp) fun i hi ↦ by
    have hi' : ℓ + i < (append v w).1 := by simp [fst_drop] at hi; simp [hi]
    exact append_snd_add v w i hi'

/-- Every word $u \in \mathcal{T}_X$ of length $\ge \ell$ decomposes as
`append (u.takeLevel h) (u.drop ℓ)`. -/
@[simp, grind =]
theorem append_takeLevel_drop {ℓ : ℕ} (u : SeqTreeWord X) (h : ℓ ≤ u.1) :
    append (u.takeLevel h) (u.drop ℓ) = u := by
  refine ext (by simp [Nat.add_sub_of_le h]) fun i hi ↦ ?_
  by_cases hlt : i < ℓ
  · rw [append_snd_lt _ _ hi hlt, takeLevel_apply]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    exact append_snd_add (u.takeLevel h) (u.drop ℓ) k hi

/-- Left cancellation for `SeqTreeWord.append` at a fixed prefix word `v`. -/
theorem append_right_injective {ℓ : ℕ} (v : LevelWord X ℓ) : Function.Injective (append v) :=
  fun _ _ h ↦ by simpa using congrArg (drop ℓ) h

/-- First letter $u_0 \in X_0$ of a non-root word $u \in \mathcal{T}_X$. -/
@[expose] def head (u : SeqTreeWord X) (h : u.1 ≠ 0) : X 0 := u.2 ⟨0, Nat.pos_of_ne_zero h⟩

@[simp, grind =]
theorem head_cons (x : X 0) (w : SeqTreeWord (SeqTreeShift X 1)) (h : (cons x w).1 ≠ 0) :
    (cons x w).head h = x :=
  (append_snd_lt (LevelWord.singletonEquiv x) w (Nat.pos_of_ne_zero h) Nat.one_pos).trans rfl

@[simp, grind =]
theorem drop_one_cons (x : X 0) (w : SeqTreeWord (SeqTreeShift X 1)) : (cons x w).drop 1 = w :=
  drop_append (LevelWord.singletonEquiv x) w

theorem cons_head_drop_one {u : SeqTreeWord X} (h : u.1 ≠ 0) :
    cons (u.head h) (u.drop 1) = u := by
  have h1 : 1 ≤ u.1 := Nat.one_le_iff_ne_zero.mpr h
  have htake : LevelWord.singletonEquiv (u.head h) = u.takeLevel h1 :=
    funext (Fin.cases rfl (fun i ↦ i.elim0))
  rw [cons_def, htake, append_takeLevel_drop u h1]

/-- Prefix partial order $u \le_{\mathrm{pref}} v$ on `SeqTreeWord X`. -/
@[expose] def IsPrefix (u v : SeqTreeWord X) : Prop :=
  ∃ h : u.1 ≤ v.1, ∀ i : Fin u.1, u.2 i = v.2 ⟨i.val, lt_of_lt_of_le i.isLt h⟩

/-- Scoped notation `u ≤_pref v` for `SeqTreeWord.IsPrefix u v`. -/
scoped infix:50 " ≤_pref " => SeqTreeWord.IsPrefix

theorem isPrefix_def (u v : SeqTreeWord X) :
    (u ≤_pref v) = ∃ h : u.1 ≤ v.1, ∀ i : Fin u.1, u.2 i =
        v.2 ⟨i.val, lt_of_lt_of_le i.isLt h⟩ := rfl

@[grind =]
theorem isPrefix_iff {u v : SeqTreeWord X} :
    u ≤_pref v ↔ ∃ h : u.1 ≤ v.1, ∀ i : Fin u.1, u.2 i = v.2 ⟨i.val, lt_of_lt_of_le i.isLt h⟩ :=
  Iff.rfl

theorem IsPrefix.fst_le {u v : SeqTreeWord X} (h : u ≤_pref v) : u.1 ≤ v.1 := h.1

/-- `u ≤_pref v` holds iff `v = append u.2 w` for some suffix `w`. -/
theorem isPrefix_iff_exists_append {u v : SeqTreeWord X} :
    u ≤_pref v ↔ ∃ w : SeqTreeWord (SeqTreeShift X u.1), v = append u.2 w := by
  refine ⟨fun ⟨hle, h⟩ ↦ ⟨v.drop u.1, ?_⟩, fun ⟨w, hv⟩ ↦ ?_⟩
  · have htake : v.takeLevel hle = u.2 := funext fun i ↦ (h i).symm
    conv_lhs => rw [← append_takeLevel_drop v hle]
    rw [htake]
  · subst hv
    exact ⟨Nat.le_add_right u.1 w.1,
      fun i ↦ (append_snd_lt u.2 w (lt_of_lt_of_le i.isLt (Nat.le_add_right u.1 w.1)) i.isLt).symm⟩

@[refl, simp]
theorem IsPrefix.refl (u : SeqTreeWord X) : u ≤_pref u := ⟨le_rfl, fun _ ↦ rfl⟩

theorem IsPrefix.trans {u v w : SeqTreeWord X} (huv : u ≤_pref v) (hvw : v ≤_pref w) :
    u ≤_pref w :=
  ⟨huv.1.trans hvw.1, fun i ↦ (huv.2 i).trans (hvw.2 ⟨i.val, lt_of_lt_of_le i.isLt huv.1⟩)⟩

theorem IsPrefix.antisymm {u v : SeqTreeWord X} (huv : u ≤_pref v) (hvu : v ≤_pref u) : u = v :=
  ext (le_antisymm huv.1 hvu.1) fun i hi ↦ huv.2 ⟨i, hi⟩

@[simp]
theorem nil_isPrefix (u : SeqTreeWord X) : nil ≤_pref u := ⟨Nat.zero_le u.1, fun i ↦ i.elim0⟩

@[simp]
theorem isPrefix_nil_iff {u : SeqTreeWord X} : u ≤_pref nil ↔ u = nil :=
  ⟨fun h ↦ h.antisymm (nil_isPrefix u), fun h ↦ h ▸ IsPrefix.refl nil⟩

/-- The level-`ℓ` word `⟨ℓ, v⟩` is a prefix of `append v w` for every suffix `w`. -/
theorem isPrefix_append {ℓ : ℕ} (v : LevelWord X ℓ) (w : SeqTreeWord (SeqTreeShift X ℓ)) :
    (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref append v w :=
  isPrefix_iff_exists_append.mpr ⟨w, rfl⟩

@[simp]
theorem append_isPrefix_append_iff {ℓ : ℕ} (v : LevelWord X ℓ)
    {w₁ w₂ : SeqTreeWord (SeqTreeShift X ℓ)} :
    append v w₁ ≤_pref append v w₂ ↔ w₁ ≤_pref w₂ := by
  refine ⟨fun ⟨hle, h⟩ ↦ ⟨by simpa using hle, fun i ↦ ?_⟩,
    fun ⟨hle, h⟩ ↦ ⟨by simpa using hle, ?_⟩⟩
  · have hi := h (Fin.natAdd ℓ i)
    exact (append_snd_add v w₁ i.val _).symm.trans (hi.trans (append_snd_add v w₂ i.val _))
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
    · exact (append_snd_lt v w₁ _ i.isLt).trans (append_snd_lt v w₂ _ i.isLt).symm
    · exact (append_snd_add v w₁ i.val _).trans ((h i).trans (append_snd_add v w₂ i.val _).symm)

@[simp]
theorem cons_isPrefix_cons_iff {x y : X 0} {w₁ w₂ : SeqTreeWord (SeqTreeShift X 1)} :
    cons x w₁ ≤_pref cons y w₂ ↔ x = y ∧ w₁ ≤_pref w₂ := by
  refine ⟨fun ⟨hle, h⟩ ↦ ?_, fun ⟨rfl, hw⟩ ↦ (append_isPrefix_append_iff _).mpr hw⟩
  have hxy : x = y := by
    have h0 := h ⟨0, by simp⟩
    exact (append_snd_lt (LevelWord.singletonEquiv x) w₁ _ Nat.one_pos).symm.trans
      (h0.trans (append_snd_lt (LevelWord.singletonEquiv y) w₂ _ Nat.one_pos))
  subst hxy
  exact ⟨rfl, (append_isPrefix_append_iff _).mp ⟨hle, h⟩⟩

@[simp]
theorem take_isPrefix (ℓ : ℕ) (u : SeqTreeWord X) : u.take ℓ ≤_pref u :=
  ⟨Nat.min_le_right ℓ u.1, fun _ ↦ rfl⟩

end SeqTreeWord

/-! ### 2. Canonical Word Equivalences with `List` and `SphericallySymmetricVertex` -/

open scoped SeqTreeWord

/-- Canonical equivalence identifying `SeqTreeWord (fun _ ↦ A)` with `List A`. -/
@[expose] def seqTreeWordEquivList (A : Type*) : SeqTreeWord (fun _ ↦ A) ≃ List A where
  toFun u := List.ofFn u.2
  invFun l := ⟨l.length, l.get⟩
  left_inv _ := SeqTreeWord.ext List.length_ofFn fun _ _ ↦ List.getElem_ofFn _
  right_inv l := List.ofFn_get l

@[simp, grind =]
theorem length_seqTreeWordEquivList {A : Type*} (u : SeqTreeWord (fun _ ↦ A)) :
    (seqTreeWordEquivList A u).length = u.1 := List.length_ofFn

@[simp, grind =]
theorem fst_seqTreeWordEquivList_symm {A : Type*} (l : List A) :
    ((seqTreeWordEquivList A).symm l).1 = l.length := rfl

@[simp, grind =]
theorem seqTreeWordEquivList_nil (A : Type*) :
    seqTreeWordEquivList A SeqTreeWord.nil = [] := rfl

@[simp]
theorem isPrefix_seqTreeWordEquivList_iff {A : Type*} {u v : SeqTreeWord (fun _ ↦ A)} :
    seqTreeWordEquivList A u <+: seqTreeWordEquivList A v ↔ u ≤_pref v := by
  rw [List.prefix_iff_eq_take]
  refine ⟨fun h ↦ ?_, fun ⟨hle, h⟩ ↦ ?_⟩
  · have hlen : u.1 ≤ v.1 := by
      have hl := congrArg List.length h
      simp only [length_seqTreeWordEquivList, List.length_take] at hl; omega
    refine ⟨hlen, fun i ↦ ?_⟩
    have hi := congrArg (fun l : List A ↦ l[i.val]?) h
    rw [length_seqTreeWordEquivList] at hi
    have h₁ : (seqTreeWordEquivList A u)[i.val]? = some (u.2 i) := by
      rw [List.getElem?_eq_getElem (by simp [i.isLt])]; simp [seqTreeWordEquivList]
    have h₂ : ((seqTreeWordEquivList A v).take u.1)[i.val]? =
        some (v.2 ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩) := by
      rw [List.getElem?_take_of_lt i.isLt,
        List.getElem?_eq_getElem (by simp [lt_of_lt_of_le i.isLt hlen])]
      simp [seqTreeWordEquivList]
    exact Option.some.inj (h₁.symm.trans (hi.trans h₂))
  · refine List.ext_getElem (by simp [Nat.min_eq_left hle]) fun i hi₁ hi₂ ↦ ?_
    simp only [seqTreeWordEquivList, Equiv.coe_fn_mk, List.getElem_take, List.getElem_ofFn]
    exact h ⟨i, by simpa using hi₁⟩

/-- Canonical equivalence identifying `SeqTreeWord (fun n ↦ Fin (deg n))` with
`SimpleGraph.SphericallySymmetricVertex deg`. -/
@[expose] def seqTreeWordEquivSphericallySymmetricVertex (deg : ℕ → ℕ) :
    SeqTreeWord (fun n ↦ Fin (deg n)) ≃ SimpleGraph.SphericallySymmetricVertex deg where
  toFun u := ⟨List.ofFn (fun i : Fin u.1 ↦ (u.2 i).val), fun i hi ↦ by
    rw [List.length_ofFn] at hi; rw [List.getElem_ofFn]; exact (u.2 ⟨i, hi⟩).isLt⟩
  invFun v := ⟨v.val.length, fun i ↦ ⟨v.val[i.val], v.property i.val i.isLt⟩⟩
  left_inv _ := SeqTreeWord.ext List.length_ofFn fun _ _ ↦ Fin.ext (List.getElem_ofFn _)
  right_inv _ := Subtype.ext <| List.ext_getElem List.length_ofFn fun _ _ _ ↦ List.getElem_ofFn _

@[simp, grind =]
theorem seqTreeWordEquivSphericallySymmetricVertex_nil (deg : ℕ → ℕ) :
    seqTreeWordEquivSphericallySymmetricVertex deg SeqTreeWord.nil = .root deg := Subtype.ext rfl

@[simp, grind =]
theorem length_val_seqTreeWordEquivSphericallySymmetricVertex (deg : ℕ → ℕ)
    (u : SeqTreeWord (fun n ↦ Fin (deg n))) :
    (seqTreeWordEquivSphericallySymmetricVertex deg u).val.length = u.1 := List.length_ofFn

@[simp, grind =]
theorem seqTreeWordEquivSphericallySymmetricVertex_snoc (deg : ℕ → ℕ)
    (u : SeqTreeWord (fun n ↦ Fin (deg n))) (x : Fin (deg u.1)) :
    seqTreeWordEquivSphericallySymmetricVertex deg (u.snoc x) =
      (seqTreeWordEquivSphericallySymmetricVertex deg u).snoc x.val
        (by rw [length_val_seqTreeWordEquivSphericallySymmetricVertex]; exact x.isLt) := by
  apply Subtype.ext
  rw [SimpleGraph.SphericallySymmetricVertex.snoc_val]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [seqTreeWordEquivSphericallySymmetricVertex, Equiv.coe_fn_mk] at hi₁ ⊢
  rw [List.getElem_ofFn]
  by_cases h : i < u.1
  · rw [List.getElem_append_left (by simpa using h), List.getElem_ofFn,
      SeqTreeWord.snoc_snd_lt u x _ h]
  · have hi_eq : i = u.1 := by rw [List.length_ofFn, SeqTreeWord.fst_snoc] at hi₁; omega
    subst hi_eq
    rw [List.getElem_append_right (by simp)]
    simpa [List.length_ofFn] using congrArg Fin.val (SeqTreeWord.snoc_snd_self u x)

/-- Adjacency in `SimpleGraph.sphericallySymmetricTree deg` corresponds under
`seqTreeWordEquivSphericallySymmetricVertex deg` to appending a child letter via `snoc`. -/
theorem sphericallySymmetricTree_adj_seqTreeWordEquiv_iff (deg : ℕ → ℕ)
    {u v : SeqTreeWord (fun n ↦ Fin (deg n))} :
    (SimpleGraph.sphericallySymmetricTree deg).Adj
        (seqTreeWordEquivSphericallySymmetricVertex deg u)
        (seqTreeWordEquivSphericallySymmetricVertex deg v) ↔
      (∃ x : Fin (deg u.1), v = u.snoc x) ∨ (∃ x : Fin (deg v.1), u = v.snoc x) := by
  let e := seqTreeWordEquivSphericallySymmetricVertex deg
  have hstep : ∀ a b : SeqTreeWord (fun n ↦ Fin (deg n)),
      (∃ (k : ℕ) (hk : k < deg (e a).val.length), e b = (e a).snoc k hk) ↔
        ∃ x : Fin (deg a.1), b = a.snoc x := fun a b ↦
    ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, by simpa [e] using hk⟩, e.injective (by rw [h]; simp [e])⟩,
      fun ⟨x, hb⟩ ↦ hb ▸ ⟨x.val, by simp [e, x.isLt], by simp [e]⟩⟩
  rw [SimpleGraph.sphericallySymmetricTree_adj, hstep u v, hstep v u]

/-! ### 3. Automorphism Group `SeqTreeAut X`, Level Actions, and Vertex Sections -/

/-- A permutation $g \in \mathrm{Sym}(\mathcal{T}_X)$ is a rooted tree automorphism if it preserves
word lengths and the prefix order `≤_pref`. -/
@[expose] def IsSeqTreeAutPerm {X : ℕ → Type*} (g : Equiv.Perm (SeqTreeWord X)) : Prop :=
  (∀ v : SeqTreeWord X, (g v).1 = v.1) ∧ ∀ ⦃v w : SeqTreeWord X⦄, v ≤_pref w → g v ≤_pref g w

theorem isSeqTreeAutPerm_def {X : ℕ → Type*} (g : Equiv.Perm (SeqTreeWord X)) :
    IsSeqTreeAutPerm g =
      ((∀ v : SeqTreeWord X, (g v).1 = v.1) ∧
        ∀ ⦃v w : SeqTreeWord X⦄, v ≤_pref w → g v ≤_pref g w) := rfl

@[grind =]
theorem isSeqTreeAutPerm_iff {X : ℕ → Type*} {g : Equiv.Perm (SeqTreeWord X)} :
    IsSeqTreeAutPerm g ↔
      (∀ v : SeqTreeWord X, (g v).1 = v.1) ∧
        ∀ ⦃v w : SeqTreeWord X⦄, v ≤_pref w → g v ≤_pref g w := Iff.rfl

theorem isSeqTreeAutPerm_one {X : ℕ → Type*} :
    IsSeqTreeAutPerm (1 : Equiv.Perm (SeqTreeWord X)) := ⟨fun _ ↦ rfl, fun _ _ h ↦ h⟩

/-- Swapping `nil` with a length-$1$ word on `fun n ↦ Fin (n + 2)` fails length preservation. -/
theorem not_isSeqTreeAutPerm_swap_nil_cons :
    ¬ IsSeqTreeAutPerm (X := fun n ↦ Fin (n + 2))
      (Equiv.swap SeqTreeWord.nil (SeqTreeWord.cons 0 SeqTreeWord.nil)) := fun h ↦ by
  have hlen := h.1 SeqTreeWord.nil
  simp at hlen

/-- Subgroup $\mathrm{Aut}(\mathcal{T}_X) \le \mathrm{Sym}(\mathcal{T}_X)$ of length- and
prefix-preserving permutations of `SeqTreeWord X`. -/
@[expose] def seqTreeAutSubgroup (X : ℕ → Type*) : Subgroup (Equiv.Perm (SeqTreeWord X)) where
  carrier := {g | IsSeqTreeAutPerm g}
  one_mem' := isSeqTreeAutPerm_one
  mul_mem' hg hh := ⟨fun v ↦ (hg.1 _).trans (hh.1 v), fun _ _ hvw ↦ hg.2 (hh.2 hvw)⟩
  inv_mem' {g} hg := by
    refine ⟨fun v ↦ by simpa using (hg.1 (g⁻¹ v)).symm, fun v w hvw ↦ ?_⟩
    have hlen_v : (g⁻¹ v).1 = v.1 := by simpa using (hg.1 (g⁻¹ v)).symm
    have hle : (g⁻¹ v).1 ≤ (g⁻¹ w).1 := by
      rw [hlen_v, show (g⁻¹ w).1 = w.1 by simpa using (hg.1 (g⁻¹ w)).symm]; exact hvw.fst_le
    let u := (g⁻¹ w).take (g⁻¹ v).1
    have hgu_pref : g u ≤_pref w := by
      simpa [u] using hg.2 (SeqTreeWord.take_isPrefix (g⁻¹ v).1 (g⁻¹ w))
    have hlen_gu : (g u).1 = v.1 := by
      rw [hg.1 u, SeqTreeWord.fst_take, Nat.min_eq_left hle, hlen_v]
    have hgu_eq : g u = v := SeqTreeWord.ext hlen_gu fun i hi ↦
      (hgu_pref.2 ⟨i, hi⟩).trans (hvw.2 ⟨i, hi.trans_eq hlen_gu⟩).symm
    exact (g.injective (by simpa using hgu_eq) : u = g⁻¹ v) ▸
      SeqTreeWord.take_isPrefix (g⁻¹ v).1 (g⁻¹ w)

@[simp, grind =]
theorem mem_seqTreeAutSubgroup_iff {X : ℕ → Type*} {g : Equiv.Perm (SeqTreeWord X)} :
    g ∈ seqTreeAutSubgroup X ↔ IsSeqTreeAutPerm g := Iff.rfl

/-- Rooted automorphism group $\mathrm{Aut}(\mathcal{T}_X)$ of the spherically homogeneous rooted
tree associated with $X$. -/
@[expose] def SeqTreeAut (X : ℕ → Type*) : Type _ := ↥(seqTreeAutSubgroup X)

namespace SeqTreeAut

variable {X : ℕ → Type*}

/-- Group structure on `SeqTreeAut X` under composition of automorphisms. -/
instance instGroup : Group (SeqTreeAut X) := Subgroup.toGroup (seqTreeAutSubgroup X)

/-- Inhabited instance on `SeqTreeAut X`, witnessed by $1$. -/
instance instInhabited : Inhabited (SeqTreeAut X) := ⟨1⟩

/-- `EquivLike` coercion of `SeqTreeAut X` as bijections of `SeqTreeWord X`. -/
instance instEquivLike : EquivLike (SeqTreeAut X) (SeqTreeWord X) (SeqTreeWord X) where
  coe g := g.val
  inv g := g.val.symm
  left_inv g := g.val.left_inv
  right_inv g := g.val.right_inv
  coe_injective' _ _ heq _ := Subtype.ext (Equiv.ext (congrFun heq))

/-- `FunLike` coercion of `SeqTreeAut X` to `SeqTreeWord X → SeqTreeWord X`. -/
instance instFunLike : FunLike (SeqTreeAut X) (SeqTreeWord X) (SeqTreeWord X) :=
  EquivLike.toFunLike

/-- Subgroup inclusion homomorphism `SeqTreeAut X →* Equiv.Perm (SeqTreeWord X)`. -/
@[expose] def toPerm : SeqTreeAut X →* Equiv.Perm (SeqTreeWord X) := (seqTreeAutSubgroup X).subtype

theorem toPerm_def (g : SeqTreeAut X) : toPerm g = g.val := rfl

@[simp, grind =]
theorem toPerm_apply (g : SeqTreeAut X) (v : SeqTreeWord X) : toPerm g v = g v := rfl

theorem toPerm_injective : Function.Injective (toPerm (X := X)) := Subtype.val_injective

/-- Natural left action of `SeqTreeAut X` on `SeqTreeWord X`. -/
instance instMulActionSeqTreeWord : MulAction (SeqTreeAut X) (SeqTreeWord X) where
  smul g v := g v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp, grind =]
theorem smul_seqTreeWord_apply (g : SeqTreeAut X) (v : SeqTreeWord X) : g • v = g v := rfl

@[ext]
theorem ext {g h : SeqTreeAut X} (H : ∀ v : SeqTreeWord X, g v = h v) : g = h :=
  DFunLike.ext g h H

@[simp, grind =]
theorem one_apply (v : SeqTreeWord X) : (1 : SeqTreeAut X) v = v := rfl

@[simp, grind =]
theorem mul_apply (g h : SeqTreeAut X) (v : SeqTreeWord X) : (g * h) v = g (h v) := rfl

theorem inv_apply (g : SeqTreeAut X) (v : SeqTreeWord X) : g⁻¹ v = (toPerm g)⁻¹ v := rfl

@[simp, grind =]
theorem inv_apply_self (g : SeqTreeAut X) (v : SeqTreeWord X) : g⁻¹ (g v) = v :=
  g.val.symm_apply_apply v

@[simp, grind =]
theorem apply_inv_self (g : SeqTreeAut X) (v : SeqTreeWord X) : g (g⁻¹ v) = v :=
  g.val.apply_symm_apply v

/-- Every automorphism in `SeqTreeAut X` preserves word length (level). -/
@[simp, grind =]
theorem length_apply (g : SeqTreeAut X) (v : SeqTreeWord X) : (g v).1 = v.1 := g.property.1 v

/-- Every automorphism in `SeqTreeAut X` fixes the root `SeqTreeWord.nil`. -/
@[simp, grind =]
theorem apply_nil (g : SeqTreeAut X) : g SeqTreeWord.nil = SeqTreeWord.nil := by
  rw [SeqTreeWord.eq_nil_iff_fst_eq_zero, length_apply, SeqTreeWord.fst_nil]

@[grind =]
theorem apply_eq_nil_iff (g : SeqTreeAut X) (v : SeqTreeWord X) :
    g v = SeqTreeWord.nil ↔ v = SeqTreeWord.nil := by
  rw [SeqTreeWord.eq_nil_iff_fst_eq_zero, length_apply, ← SeqTreeWord.eq_nil_iff_fst_eq_zero]

/-- Every automorphism in `SeqTreeAut X` preserves the prefix order `≤_pref`. -/
theorem isPrefix_apply (g : SeqTreeAut X) {v w : SeqTreeWord X} (h : v ≤_pref w) :
    g v ≤_pref g w := g.property.2 h

@[simp]
theorem prefix_iff (g : SeqTreeAut X) {v w : SeqTreeWord X} : g v ≤_pref g w ↔ v ≤_pref w :=
  ⟨fun h ↦ by simpa using g⁻¹.isPrefix_apply h, fun h ↦ g.isPrefix_apply h⟩

theorem injective (g : SeqTreeAut X) : Function.Injective g := EquivLike.injective g

theorem surjective (g : SeqTreeAut X) : Function.Surjective g := EquivLike.surjective g

theorem bijective (g : SeqTreeAut X) : Function.Bijective g := EquivLike.bijective g

/-- Action of $g \in \mathrm{Aut}(\mathcal{T}_X)$ on a level-$n$ word $v \in X^n$. -/
@[expose] def levelFun (n : ℕ) (g : SeqTreeAut X) (v : LevelWord X n) : LevelWord X n :=
  fun i ↦ (g ⟨n, v⟩).2 ⟨i.val, i.isLt.trans_eq (g.length_apply ⟨n, v⟩).symm⟩

private lemma mk_levelFun (n : ℕ) (g : SeqTreeAut X) (v : LevelWord X n) :
    (⟨n, levelFun n g v⟩ : SeqTreeWord X) = g ⟨n, v⟩ :=
  SeqTreeWord.ext (g.length_apply ⟨n, v⟩).symm fun _ _ ↦ rfl

private lemma levelFun_mul (n : ℕ) (g h : SeqTreeAut X) (v : LevelWord X n) :
    levelFun n (g * h) v = levelFun n g (levelFun n h v) := by
  have heq : (⟨n, levelFun n (g * h) v⟩ : SeqTreeWord X) =
      ⟨n, levelFun n g (levelFun n h v)⟩ := by
    rw [mk_levelFun, mk_levelFun, mk_levelFun, mul_apply]
  exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2

/-- Level-$n$ action homomorphism $\pi_n : \mathrm{Aut}(\mathcal{T}_X) \to \mathrm{Sym}(X^n)$. -/
@[expose] def levelHom (n : ℕ) : SeqTreeAut X →* Equiv.Perm (LevelWord X n) where
  toFun g :=
    { toFun := levelFun n g
      invFun := levelFun n g⁻¹
      left_inv := fun v ↦ by rw [← levelFun_mul, inv_mul_cancel]; rfl
      right_inv := fun v ↦ by rw [← levelFun_mul, mul_inv_cancel]; rfl }
  map_one' := Equiv.ext fun _ ↦ rfl
  map_mul' g h := by exact Equiv.ext (levelFun_mul n g h)

/-- Natural left action of `SeqTreeAut X` on `LevelWord X n` via `levelHom n`. -/
instance instMulActionLevelWord (n : ℕ) : MulAction (SeqTreeAut X) (LevelWord X n) where
  smul g v := levelHom n g v
  one_smul _ := rfl
  mul_smul g h v := by exact levelFun_mul n g h v

theorem smul_levelWord_def {n : ℕ} (g : SeqTreeAut X) (v : LevelWord X n) :
    g • v = levelHom n g v := rfl

@[simp, grind =]
theorem mk_levelHom (n : ℕ) (g : SeqTreeAut X) (v : LevelWord X n) :
    (⟨n, levelHom n g v⟩ : SeqTreeWord X) = g ⟨n, v⟩ := mk_levelFun n g v

@[simp, grind =]
theorem mk_smul_levelWord {n : ℕ} (g : SeqTreeAut X) (v : LevelWord X n) :
    (⟨n, g • v⟩ : SeqTreeWord X) = g ⟨n, v⟩ := mk_levelFun n g v

/-- First-level permutation $\sigma_g \in \mathrm{Sym}(X_0)$ induced by $g$. -/
@[expose] def firstLevelPerm (g : SeqTreeAut X) : Equiv.Perm (X 0) :=
  LevelWord.singletonEquiv.permCongr.symm (levelHom 1 g)

theorem firstLevelPerm_def (g : SeqTreeAut X) :
    g.firstLevelPerm = LevelWord.singletonEquiv.permCongr.symm (levelHom 1 g) := rfl

/-- First-level action homomorphism $\sigma : \mathrm{Aut}(\mathcal{T}_X) \to \mathrm{Sym}(X_0)$. -/
@[expose] def firstLevelHom : SeqTreeAut X →* Equiv.Perm (X 0) :=
  LevelWord.singletonEquiv.symm.permCongrHom.toMonoidHom.comp (levelHom 1)

@[simp, grind =]
theorem firstLevelHom_apply (g : SeqTreeAut X) : firstLevelHom g = g.firstLevelPerm := rfl

@[simp, grind =]
theorem firstLevelPerm_one : (1 : SeqTreeAut X).firstLevelPerm = 1 := map_one firstLevelHom

@[simp, grind =]
theorem firstLevelPerm_mul (g h : SeqTreeAut X) :
    (g * h).firstLevelPerm = g.firstLevelPerm * h.firstLevelPerm := map_mul firstLevelHom g h

@[simp, grind =]
theorem firstLevelPerm_inv (g : SeqTreeAut X) : g⁻¹.firstLevelPerm = g.firstLevelPerm⁻¹ :=
  map_inv firstLevelHom g

@[simp, grind =]
theorem levelHom_one_singletonEquiv (g : SeqTreeAut X) (x : X 0) :
    levelHom 1 g (LevelWord.singletonEquiv x) = LevelWord.singletonEquiv (g.firstLevelPerm x) :=
  (LevelWord.singletonEquiv.apply_symm_apply _).symm

@[simp, grind =]
theorem smul_singletonEquiv (g : SeqTreeAut X) (x : X 0) :
    g • LevelWord.singletonEquiv x = LevelWord.singletonEquiv (g.firstLevelPerm x) :=
  levelHom_one_singletonEquiv g x

/-- Action of $g \in \mathrm{Aut}(\mathcal{T}_X)$ on the shifted tree below $v \in X^\ell$. -/
@[expose] def restrictFun (g : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ)
    (w : SeqTreeWord (SeqTreeShift X ℓ)) : SeqTreeWord (SeqTreeShift X ℓ) :=
  (g (SeqTreeWord.append v w)).drop ℓ

theorem apply_append_eq_append_restrictFun (g : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ)
    (w : SeqTreeWord (SeqTreeShift X ℓ)) :
    g (SeqTreeWord.append v w) = SeqTreeWord.append (g • v) (restrictFun g v w) := by
  have hpref : g ⟨ℓ, v⟩ ≤_pref g (SeqTreeWord.append v w) :=
    g.isPrefix_apply (SeqTreeWord.isPrefix_append v w)
  rw [← mk_smul_levelWord] at hpref
  have htake : (g (SeqTreeWord.append v w)).takeLevel hpref.fst_le = g • v :=
    funext fun i ↦ (hpref.2 i).symm
  conv_lhs =>
    rw [← SeqTreeWord.append_takeLevel_drop (g (SeqTreeWord.append v w)) hpref.fst_le, htake]
  rfl

theorem restrictFun_mul (g h : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ)
    (w : SeqTreeWord (SeqTreeShift X ℓ)) :
    restrictFun (g * h) v w = restrictFun g (h • v) (restrictFun h v w) := by
  apply SeqTreeWord.append_right_injective ((g * h) • v)
  rw [← apply_append_eq_append_restrictFun, mul_apply, mul_smul,
    apply_append_eq_append_restrictFun h v w,
    apply_append_eq_append_restrictFun g (h • v) (restrictFun h v w)]

/-- Underlying permutation of `SeqTreeWord (SeqTreeShift X ℓ)` induced by the section $g|_v$. -/
@[expose] def restrictPerm (g : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ) :
    Equiv.Perm (SeqTreeWord (SeqTreeShift X ℓ)) where
  toFun := restrictFun g v
  invFun := restrictFun g⁻¹ (g • v)
  left_inv w := by rw [← restrictFun_mul, inv_mul_cancel]; simp [restrictFun]
  right_inv w := by
    have h := restrictFun_mul g g⁻¹ (g • v) w
    rw [mul_inv_cancel, inv_smul_smul] at h; simpa [restrictFun] using h.symm

/-- Vertex section $g|_v \in \mathrm{Aut}(\mathcal{T}_{X^{[\ell]}})$ at $v \in X^\ell$, uniquely
determined by $g(v w) = (g \cdot v)\,g|_v(w)$ for all $w \in \mathcal{T}_{X^{[\ell]}}$. -/
@[expose]
def restrict (g : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ) : SeqTreeAut (SeqTreeShift X ℓ) :=
  ⟨restrictPerm g v,
    fun w ↦ by
      have hlen := congrArg Sigma.fst (apply_append_eq_append_restrictFun g v w)
      rw [length_apply, SeqTreeWord.fst_append, SeqTreeWord.fst_append] at hlen
      exact Nat.add_left_cancel hlen.symm,
    fun {w₁ w₂} hw ↦ by
      have hpref := g.isPrefix_apply ((SeqTreeWord.append_isPrefix_append_iff v).mpr hw)
      rwa [apply_append_eq_append_restrictFun g v w₁, apply_append_eq_append_restrictFun g v w₂,
        SeqTreeWord.append_isPrefix_append_iff] at hpref⟩

@[simp, grind =]
theorem apply_append (g : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ)
    (w : SeqTreeWord (SeqTreeShift X ℓ)) :
    g (SeqTreeWord.append v w) = SeqTreeWord.append (g • v) (g.restrict v w) :=
  apply_append_eq_append_restrictFun g v w

theorem restrict_apply (g : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ)
    (w : SeqTreeWord (SeqTreeShift X ℓ)) :
    g.restrict v w = (g (SeqTreeWord.append v w)).drop ℓ := rfl

/-- Uniqueness of vertex sections: $h = g|_v$ iff $g(v w) = (g \cdot v)\,h(w)$ for all $w$. -/
theorem eq_restrict_iff (g : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ)
    {h : SeqTreeAut (SeqTreeShift X ℓ)} :
    h = g.restrict v ↔
      ∀ w : SeqTreeWord (SeqTreeShift X ℓ),
        g (SeqTreeWord.append v w) = SeqTreeWord.append (g • v) (h w) :=
  ⟨fun hh w ↦ hh ▸ apply_append g v w,
    fun hh ↦ ext fun w ↦
      SeqTreeWord.append_right_injective (g • v) ((hh w).symm.trans (apply_append g v w))⟩

@[simp, grind =]
theorem one_restrict {ℓ : ℕ} (v : LevelWord X ℓ) : (1 : SeqTreeAut X).restrict v = 1 :=
  ((eq_restrict_iff 1 v).mpr fun w ↦ by rw [one_apply, one_smul, one_apply]).symm

/-- Section cocycle law $(g h)|_v = g|_{h \cdot v}\,h|_v$ in `SeqTreeAut (SeqTreeShift X ℓ)`. -/
@[simp, grind =]
theorem restrict_mul (g h : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ) :
    (g * h).restrict v = g.restrict (h • v) * h.restrict v :=
  ext (restrictFun_mul g h v)

/-- Section inversion law $(g^{-1})|_v = (g|_{g^{-1} \cdot v})^{-1}$. -/
@[simp, grind =]
theorem restrict_inv (g : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ) :
    g⁻¹.restrict v = (g.restrict (g⁻¹ • v))⁻¹ := by
  apply mul_left_cancel (a := g.restrict (g⁻¹ • v))
  rw [← restrict_mul, mul_inv_cancel, one_restrict, mul_inv_cancel]

/-- First-level section $g|_x \in \mathrm{Aut}(\mathcal{T}_{X^{[1]}})$ at a letter $x \in X_0$. -/
@[expose] def restrictLetter (g : SeqTreeAut X) (x : X 0) : SeqTreeAut (SeqTreeShift X 1) :=
  g.restrict (LevelWord.singletonEquiv x)

theorem restrictLetter_def (g : SeqTreeAut X) (x : X 0) :
    g.restrictLetter x = g.restrict (LevelWord.singletonEquiv x) := rfl

@[simp, grind =]
theorem restrict_singletonEquiv (g : SeqTreeAut X) (x : X 0) :
    g.restrict (LevelWord.singletonEquiv x) = g.restrictLetter x := rfl

@[simp, grind =]
theorem one_restrictLetter (x : X 0) : (1 : SeqTreeAut X).restrictLetter x = 1 :=
  one_restrict (LevelWord.singletonEquiv x)

@[simp, grind =]
theorem apply_cons (g : SeqTreeAut X) (x : X 0) (w : SeqTreeWord (SeqTreeShift X 1)) :
    g (SeqTreeWord.cons x w) = SeqTreeWord.cons (g.firstLevelPerm x) (g.restrictLetter x w) := by
  rw [SeqTreeWord.cons_def, apply_append, smul_singletonEquiv, restrict_singletonEquiv,
    SeqTreeWord.cons_def]

/-- First-level section cocycle law $(g h)|_x = g|_{\sigma_h(x)}\,h|_x$. -/
@[simp, grind =]
theorem restrictLetter_mul (g h : SeqTreeAut X) (x : X 0) :
    (g * h).restrictLetter x = g.restrictLetter (h.firstLevelPerm x) * h.restrictLetter x := by
  rw [restrictLetter_def, restrict_mul, smul_singletonEquiv, restrict_singletonEquiv,
    restrict_singletonEquiv]

/-- First-level section inversion law $(g^{-1})|_x = (g|_{\sigma_{g^{-1}}(x)})^{-1}$. -/
@[simp, grind =]
theorem restrictLetter_inv (g : SeqTreeAut X) (x : X 0) :
    g⁻¹.restrictLetter x = (g.restrictLetter (g⁻¹.firstLevelPerm x))⁻¹ := by
  rw [restrictLetter_def, restrict_inv, smul_singletonEquiv, restrict_singletonEquiv]

end SeqTreeAut

/-! ### 4. Relabeling, Shift Isomorphisms, `restrict_append`, and `TreeAut` Equivalence -/

/-- Coordinatewise bijection `SeqTreeWord X ≃ SeqTreeWord Y` induced by `e : ∀ n, X n ≃ Y n`. -/
@[expose] def SeqTreeWord.relabelEquiv {X Y : ℕ → Type*} (e : ∀ n, X n ≃ Y n) :
    SeqTreeWord X ≃ SeqTreeWord Y where
  toFun u := ⟨u.1, fun i ↦ e i.val (u.2 i)⟩
  invFun u := ⟨u.1, fun i ↦ (e i.val).symm (u.2 i)⟩
  left_inv _ := SeqTreeWord.ext rfl fun i _ ↦ (e i).symm_apply_apply _
  right_inv _ := SeqTreeWord.ext rfl fun i _ ↦ (e i).apply_symm_apply _

@[simp, grind =]
theorem SeqTreeWord.fst_relabelEquiv {X Y : ℕ → Type*} (e : ∀ n, X n ≃ Y n) (u : SeqTreeWord X) :
    (SeqTreeWord.relabelEquiv e u).1 = u.1 := rfl

theorem SeqTreeWord.relabelEquiv_symm {X Y : ℕ → Type*} (e : ∀ n, X n ≃ Y n) :
    (SeqTreeWord.relabelEquiv e).symm = SeqTreeWord.relabelEquiv (fun n ↦ (e n).symm) := rfl

@[simp]
theorem SeqTreeWord.relabelEquiv_isPrefix_iff {X Y : ℕ → Type*} (e : ∀ n, X n ≃ Y n)
    {u v : SeqTreeWord X} :
    SeqTreeWord.relabelEquiv e u ≤_pref SeqTreeWord.relabelEquiv e v ↔ u ≤_pref v :=
  exists_congr fun _ ↦ forall_congr' fun i ↦ (e i.val).injective.eq_iff

namespace SeqTreeAut

/-- Group isomorphism `SeqTreeAut X ≃* SeqTreeAut Y` induced by `e : ∀ n, X n ≃ Y n`. -/
@[expose]
def relabelMulEquiv {X Y : ℕ → Type*} (e : ∀ n, X n ≃ Y n) : SeqTreeAut X ≃* SeqTreeAut Y where
  toFun g :=
    ⟨(SeqTreeWord.relabelEquiv e).permCongr g.val,
      fun u ↦ by
        change (SeqTreeWord.relabelEquiv e (g ((SeqTreeWord.relabelEquiv e).symm u))).1 = u.1
        rw [SeqTreeWord.fst_relabelEquiv, g.length_apply]; rfl,
      fun {_ _} h ↦ by
        change SeqTreeWord.relabelEquiv e (g _) ≤_pref SeqTreeWord.relabelEquiv e (g _)
        rw [SeqTreeWord.relabelEquiv_isPrefix_iff, SeqTreeWord.relabelEquiv_symm]
        exact g.isPrefix_apply
          ((SeqTreeWord.relabelEquiv_isPrefix_iff (fun n ↦ (e n).symm)).mpr h)⟩
  invFun g :=
    ⟨(SeqTreeWord.relabelEquiv e).symm.permCongr g.val,
      fun u ↦ by
        change ((SeqTreeWord.relabelEquiv e).symm (g (SeqTreeWord.relabelEquiv e u))).1 = u.1
        rw [SeqTreeWord.relabelEquiv_symm, SeqTreeWord.fst_relabelEquiv, g.length_apply]; rfl,
      fun {_ _} h ↦ by
        change (SeqTreeWord.relabelEquiv e).symm (g _) ≤_pref
          (SeqTreeWord.relabelEquiv e).symm (g _)
        rw [SeqTreeWord.relabelEquiv_symm, SeqTreeWord.relabelEquiv_isPrefix_iff]
        exact g.isPrefix_apply ((SeqTreeWord.relabelEquiv_isPrefix_iff e).mpr h)⟩
  left_inv g := ext fun u ↦ by
    change (SeqTreeWord.relabelEquiv e).symm (SeqTreeWord.relabelEquiv e
      (g ((SeqTreeWord.relabelEquiv e).symm (SeqTreeWord.relabelEquiv e u)))) = g u
    simp
  right_inv g := ext fun u ↦ by
    change SeqTreeWord.relabelEquiv e ((SeqTreeWord.relabelEquiv e).symm
      (g (SeqTreeWord.relabelEquiv e ((SeqTreeWord.relabelEquiv e).symm u)))) = g u
    simp
  map_mul' g h := ext fun u ↦ by
    change SeqTreeWord.relabelEquiv e (g (h ((SeqTreeWord.relabelEquiv e).symm u))) =
      SeqTreeWord.relabelEquiv e (g ((SeqTreeWord.relabelEquiv e).symm
        (SeqTreeWord.relabelEquiv e (h ((SeqTreeWord.relabelEquiv e).symm u)))))
    simp

@[simp, grind =]
theorem relabelMulEquiv_apply {X Y : ℕ → Type*} (e : ∀ n, X n ≃ Y n) (g : SeqTreeAut X)
    (v : SeqTreeWord Y) :
    relabelMulEquiv e g v =
      SeqTreeWord.relabelEquiv e (g ((SeqTreeWord.relabelEquiv e).symm v)) := rfl

@[simp, grind =]
theorem relabelMulEquiv_symm {X Y : ℕ → Type*} (e : ∀ n, X n ≃ Y n) :
    (relabelMulEquiv e).symm = relabelMulEquiv (fun n ↦ (e n).symm) := rfl

/-- Canonical isomorphism `SeqTreeAut (SeqTreeShift X 0) ≃* SeqTreeAut X`. -/
@[expose] def shiftZeroMulEquiv {X : ℕ → Type*} : SeqTreeAut (SeqTreeShift X 0) ≃* SeqTreeAut X :=
  relabelMulEquiv (fun k ↦ Equiv.cast (congrArg X (Nat.zero_add k)))

/-- Canonical isomorphism `SeqTreeAut (SeqTreeShift (SeqTreeShift X ℓ) d) ≃*
SeqTreeAut (SeqTreeShift X (ℓ + d))`. -/
@[expose] def shiftAddMulEquiv {X : ℕ → Type*} (ℓ d : ℕ) :
    SeqTreeAut (SeqTreeShift (SeqTreeShift X ℓ) d) ≃* SeqTreeAut (SeqTreeShift X (ℓ + d)) :=
  relabelMulEquiv (fun k ↦ Equiv.cast (congrArg X (Nat.add_assoc ℓ d k).symm))

private lemma append_relabel_shiftAdd {X : ℕ → Type*} {ℓ d : ℕ} (v : LevelWord X ℓ)
    (u : LevelWord (SeqTreeShift X ℓ) d)
    (w : SeqTreeWord (SeqTreeShift (SeqTreeShift X ℓ) d)) :
    SeqTreeWord.append (LevelWord.append v u)
      (SeqTreeWord.relabelEquiv (fun k ↦ Equiv.cast (congrArg X (Nat.add_assoc ℓ d k).symm)) w) =
      SeqTreeWord.append v (SeqTreeWord.append u w) := by
  let e : ∀ k, SeqTreeShift (SeqTreeShift X ℓ) d k ≃ SeqTreeShift X (ℓ + d) k :=
    fun k ↦ Equiv.cast (congrArg X (Nat.add_assoc ℓ d k).symm)
  refine SeqTreeWord.ext (Nat.add_assoc ℓ d w.1) fun i hi ↦ ?_
  by_cases h₁ : i < ℓ
  · rw [SeqTreeWord.append_snd_lt _ _ hi (by omega), SeqTreeWord.append_snd_lt _ _ _ h₁]
    exact LevelWord.append_castAdd v u ⟨i, h₁⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h₁)
    by_cases h₂ : m < d
    · rw [SeqTreeWord.append_snd_lt _ _ hi (by omega), SeqTreeWord.append_snd_add,
        SeqTreeWord.append_snd_lt _ _ _ h₂]
      exact LevelWord.append_natAdd v u ⟨m, h₂⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h₂)
      have hassoc : (ℓ + d) + k = ℓ + (d + k) := Nat.add_assoc ℓ d k
      have hi' : (ℓ + d) + k <
          (SeqTreeWord.append (LevelWord.append v u) (SeqTreeWord.relabelEquiv e w)).1 := by
        simpa [hassoc] using hi
      have hidx := (LevelWord.cast_apply
        (SeqTreeWord.append (LevelWord.append v u) (SeqTreeWord.relabelEquiv e w)).2
        hassoc.symm hi hi').symm
      rw [hidx, SeqTreeWord.append_snd_add (LevelWord.append v u) _ k hi',
        SeqTreeWord.append_snd_add, SeqTreeWord.append_snd_add]
      exact Equiv.apply_symm_apply (Equiv.cast (congrArg X hassoc)) _

/-- Action of $g \in \mathrm{Aut}(\mathcal{T}_X)$ on `LevelWord.append v u`. -/
@[simp, grind =]
theorem smul_levelWord_append {X : ℕ → Type*} (g : SeqTreeAut X) {ℓ d : ℕ} (v : LevelWord X ℓ)
    (u : LevelWord (SeqTreeShift X ℓ) d) :
    g • LevelWord.append v u = LevelWord.append (g • v) (g.restrict v • u) := by
  have h := append_relabel_shiftAdd v u SeqTreeWord.nil
  have hnil : SeqTreeWord.relabelEquiv
      (fun k ↦ Equiv.cast (congrArg X (Nat.add_assoc ℓ d k).symm))
      (SeqTreeWord.nil : SeqTreeWord (SeqTreeShift (SeqTreeShift X ℓ) d)) = SeqTreeWord.nil :=
    SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr rfl
  rw [hnil, SeqTreeWord.append_nil_right (LevelWord.append v u),
    SeqTreeWord.append_nil_right u] at h
  have hg := congrArg g h
  rw [← mk_smul_levelWord, apply_append, ← mk_smul_levelWord] at hg
  exact eq_of_heq (Sigma.mk.inj_iff.mp hg).2

/-- Restricting at the root word `LevelWord.nil` recovers `g` via `shiftZeroMulEquiv`. -/
@[simp, grind =]
theorem shiftZeroMulEquiv_restrict_nil {X : ℕ → Type*} (g : SeqTreeAut X) :
    shiftZeroMulEquiv (g.restrict LevelWord.nil) = g := by
  ext1 w
  let e : ∀ k, SeqTreeShift X 0 k ≃ X k := fun k ↦ Equiv.cast (congrArg X (Nat.zero_add k))
  have happ : SeqTreeWord.append (LevelWord.nil : LevelWord X 0)
      ((SeqTreeWord.relabelEquiv e).symm w) = w := by
    refine SeqTreeWord.ext (Nat.zero_add w.1) fun i hi ↦ ?_
    have hi0 : 0 + i <
        (SeqTreeWord.append (LevelWord.nil : LevelWord X 0)
          ((SeqTreeWord.relabelEquiv e).symm w)).1 := by simpa using hi
    have hcast := (LevelWord.cast_apply
      (SeqTreeWord.append (LevelWord.nil : LevelWord X 0)
        ((SeqTreeWord.relabelEquiv e).symm w)).2 (Nat.zero_add i).symm hi hi0).symm
    rw [hcast, SeqTreeWord.append_snd_add _ _ i hi0]
    exact (e i).apply_symm_apply _
  change SeqTreeWord.relabelEquiv e ((g (SeqTreeWord.append LevelWord.nil
    ((SeqTreeWord.relabelEquiv e).symm w))).drop 0) = g w
  rw [happ]
  exact SeqTreeWord.ext (Nat.sub_zero _) fun i hi ↦
    LevelWord.cast_apply (g w).2 (Nat.zero_add i).symm (Nat.sub_zero (g w).1 ▸ hi)
      ((Nat.zero_add i).symm ▸ Nat.sub_zero (g w).1 ▸ hi)

/-- Functoriality of vertex sections along `LevelWord.append` via `shiftAddMulEquiv`. -/
@[simp, grind =]
theorem restrict_append {X : ℕ → Type*} (g : SeqTreeAut X) {ℓ d : ℕ} (v : LevelWord X ℓ)
    (u : LevelWord (SeqTreeShift X ℓ) d) :
    g.restrict (LevelWord.append v u) = shiftAddMulEquiv ℓ d ((g.restrict v).restrict u) := by
  symm; rw [eq_restrict_iff]; intro w
  let e : ∀ k, SeqTreeShift (SeqTreeShift X ℓ) d k ≃ SeqTreeShift X (ℓ + d) k :=
    fun k ↦ Equiv.cast (congrArg X (Nat.add_assoc ℓ d k).symm)
  let w' := (SeqTreeWord.relabelEquiv e).symm w
  have hw : w = SeqTreeWord.relabelEquiv e w' := (Equiv.apply_symm_apply _ w).symm
  rw [hw, append_relabel_shiftAdd, apply_append, apply_append, smul_levelWord_append,
    ← append_relabel_shiftAdd]
  simp [shiftAddMulEquiv, e]

end SeqTreeAut

/-- Canonical group isomorphism identifying `SeqTreeAut (fun _ ↦ A)` with `TreeAut A`. -/
@[expose] def seqTreeAutEquivTreeAut (A : Type*) : SeqTreeAut (fun _ ↦ A) ≃* TreeAut A where
  toFun g :=
    ⟨(seqTreeWordEquivList A).permCongr g.val,
      isTreeAutPerm_iff.mpr
        ⟨fun l ↦ by
          change (seqTreeWordEquivList A (g ((seqTreeWordEquivList A).symm l))).length = l.length
          rw [length_seqTreeWordEquivList, g.length_apply]; rfl,
          fun {_ _} h ↦ by
            change seqTreeWordEquivList A (g _) <+: seqTreeWordEquivList A (g _)
            rw [isPrefix_seqTreeWordEquivList_iff]
            exact g.isPrefix_apply (isPrefix_seqTreeWordEquivList_iff.mp (by simpa using h))⟩⟩
  invFun g :=
    ⟨(seqTreeWordEquivList A).symm.permCongr g.val,
      isSeqTreeAutPerm_iff.mpr
        ⟨fun u ↦ by
          change ((seqTreeWordEquivList A).symm (g (seqTreeWordEquivList A u))).1 = u.1
          rw [fst_seqTreeWordEquivList_symm, TreeAut.length_apply, length_seqTreeWordEquivList],
          fun {_ _} h ↦ by
            rw [← isPrefix_seqTreeWordEquivList_iff]
            change seqTreeWordEquivList A ((seqTreeWordEquivList A).symm (g _)) <+:
              seqTreeWordEquivList A ((seqTreeWordEquivList A).symm (g _))
            simp only [Equiv.apply_symm_apply]
            exact g.isPrefix_apply (isPrefix_seqTreeWordEquivList_iff.mpr h)⟩⟩
  left_inv g := SeqTreeAut.ext fun u ↦ by
    change (seqTreeWordEquivList A).symm (seqTreeWordEquivList A (g _)) = g u; simp
  right_inv g := TreeAut.ext fun l ↦ by
    change seqTreeWordEquivList A ((seqTreeWordEquivList A).symm (g _)) = g l; simp
  map_mul' g h := TreeAut.ext fun l ↦ by
    change seqTreeWordEquivList A (g (h _)) =
      seqTreeWordEquivList A (g ((seqTreeWordEquivList A).symm (seqTreeWordEquivList A (h _))))
    simp

@[simp, grind =]
theorem seqTreeAutEquivTreeAut_apply {A : Type*} (g : SeqTreeAut (fun _ ↦ A)) (l : List A) :
    seqTreeAutEquivTreeAut A g l =
      seqTreeWordEquivList A (g ((seqTreeWordEquivList A).symm l)) := rfl

@[simp, grind =]
theorem seqTreeAutEquivTreeAut_symm_apply {A : Type*} (g : TreeAut A)
    (u : SeqTreeWord (fun _ ↦ A)) :
    (seqTreeAutEquivTreeAut A).symm g u =
      (seqTreeWordEquivList A).symm (g (seqTreeWordEquivList A u)) := rfl

/-! ### 5. Wreath Product Decomposition and Nontriviality -/

namespace SeqTreeAut

variable {X : ℕ → Type*}

/-- Action on `SeqTreeWord X` of the automorphism with root permutation $\sigma$ and sections $f$.
-/
@[expose] def wreathFun (σ : Equiv.Perm (X 0)) (f : X 0 → SeqTreeAut (SeqTreeShift X 1))
    (u : SeqTreeWord X) : SeqTreeWord X :=
  if h : u.1 = 0 then SeqTreeWord.nil else SeqTreeWord.cons (σ (u.head h)) (f (u.head h) (u.drop 1))

@[simp, grind =]
theorem wreathFun_nil (σ : Equiv.Perm (X 0)) (f : X 0 → SeqTreeAut (SeqTreeShift X 1)) :
    wreathFun σ f SeqTreeWord.nil = SeqTreeWord.nil := rfl

@[simp, grind =]
theorem wreathFun_cons (σ : Equiv.Perm (X 0)) (f : X 0 → SeqTreeAut (SeqTreeShift X 1))
    (x : X 0) (w : SeqTreeWord (SeqTreeShift X 1)) :
    wreathFun σ f (SeqTreeWord.cons x w) = SeqTreeWord.cons (σ x) (f x w) := by
  have hne : (SeqTreeWord.cons x w).1 ≠ 0 := by simp
  simp only [wreathFun, hne, ↓reduceDIte, SeqTreeWord.head_cons, SeqTreeWord.drop_one_cons]

/-- Underlying permutation of `SeqTreeWord X` defined by $\sigma$ and first-level sections $f$. -/
@[expose] def wreathPerm (σ : Equiv.Perm (X 0)) (f : X 0 → SeqTreeAut (SeqTreeShift X 1)) :
    Equiv.Perm (SeqTreeWord X) where
  toFun := wreathFun σ f
  invFun := wreathFun σ⁻¹ (fun x ↦ (f (σ⁻¹ x))⁻¹)
  left_inv u := by
    by_cases h : u.1 = 0
    · rw [SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr h]; simp
    · rw [← SeqTreeWord.cons_head_drop_one h]; simp
  right_inv u := by
    by_cases h : u.1 = 0
    · rw [SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr h]; simp
    · rw [← SeqTreeWord.cons_head_drop_one h]; simp

/-- Tree automorphism $\sigma\,(f_x)_{x \in X_0} \in \mathrm{Aut}(\mathcal{T}_X)$ assembled from
$\sigma \in \mathrm{Sym}(X_0)$ and sections $f : X_0 \to \mathrm{Aut}(\mathcal{T}_{X^{[1]}})$. -/
@[expose]
def wreathMk (σ : Equiv.Perm (X 0)) (f : X 0 → SeqTreeAut (SeqTreeShift X 1)) : SeqTreeAut X :=
  ⟨wreathPerm σ f,
    fun u ↦ by
      dsimp [wreathPerm]
      by_cases h : u.1 = 0
      · rw [SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr h]; simp
      · rw [← SeqTreeWord.cons_head_drop_one h]; simp,
    fun {u v} huv ↦ by
      dsimp [wreathPerm]
      by_cases hu : u.1 = 0
      · rw [SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr hu, wreathFun_nil]
        exact SeqTreeWord.nil_isPrefix _
      · have hv : v.1 ≠ 0 := by have := huv.fst_le; omega
        rw [← SeqTreeWord.cons_head_drop_one hu, ← SeqTreeWord.cons_head_drop_one hv] at huv ⊢
        obtain ⟨hxy, hw⟩ := SeqTreeWord.cons_isPrefix_cons_iff.mp huv
        rw [wreathFun_cons, wreathFun_cons, hxy]
        exact SeqTreeWord.cons_isPrefix_cons_iff.mpr ⟨rfl, (f (v.head hv)).isPrefix_apply hw⟩⟩

@[grind =]
theorem wreathMk_cons (σ : Equiv.Perm (X 0)) (f : X 0 → SeqTreeAut (SeqTreeShift X 1))
    (x : X 0) (w : SeqTreeWord (SeqTreeShift X 1)) :
    wreathMk σ f (SeqTreeWord.cons x w) = SeqTreeWord.cons (σ x) (f x w) :=
  wreathFun_cons σ f x w

@[simp, grind =]
theorem firstLevelPerm_wreathMk (σ : Equiv.Perm (X 0)) (f : X 0 → SeqTreeAut (SeqTreeShift X 1)) :
    (wreathMk σ f).firstLevelPerm = σ := by
  ext x
  have h := apply_cons (wreathMk σ f) x SeqTreeWord.nil
  rw [wreathMk_cons, apply_nil, apply_nil] at h
  have hpref : SeqTreeWord.cons (σ x) SeqTreeWord.nil ≤_pref
      SeqTreeWord.cons ((wreathMk σ f).firstLevelPerm x) SeqTreeWord.nil := by
    rw [← h]
  exact (SeqTreeWord.cons_isPrefix_cons_iff.mp hpref).1.symm

@[simp, grind =]
theorem restrictLetter_wreathMk (σ : Equiv.Perm (X 0)) (f : X 0 → SeqTreeAut (SeqTreeShift X 1))
    (x : X 0) : (wreathMk σ f).restrictLetter x = f x := by
  ext1 w
  have h := apply_cons (wreathMk σ f) x w
  rw [wreathMk_cons, firstLevelPerm_wreathMk, SeqTreeWord.cons_def, SeqTreeWord.cons_def] at h
  exact SeqTreeWord.append_right_injective _ h.symm

@[simp, grind =]
theorem wreathMk_firstLevelPerm_restrictLetter (g : SeqTreeAut X) :
    wreathMk g.firstLevelPerm g.restrictLetter = g := by
  ext1 u
  by_cases h : u.1 = 0
  · rw [SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr h, apply_nil, apply_nil]
  · rw [← SeqTreeWord.cons_head_drop_one h, wreathMk_cons, apply_cons]

@[simp, grind =]
theorem wreathMk_one : wreathMk (1 : Equiv.Perm (X 0)) 1 = 1 := by
  ext1 u
  by_cases h : u.1 = 0
  · rw [SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr h, apply_nil, apply_nil]
  · rw [← SeqTreeWord.cons_head_drop_one h, wreathMk_cons]; rfl

@[simp, grind =]
theorem wreathMk_mul (σ₁ σ₂ : Equiv.Perm (X 0))
    (f₁ f₂ : X 0 → SeqTreeAut (SeqTreeShift X 1)) :
    wreathMk σ₁ f₁ * wreathMk σ₂ f₂ = wreathMk (σ₁ * σ₂) (fun x ↦ f₁ (σ₂ x) * f₂ x) := by
  ext1 u
  by_cases h : u.1 = 0
  · rw [SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr h]; simp
  · rw [← SeqTreeWord.cons_head_drop_one h]; simp

@[simp, grind =]
theorem wreathMk_inv (σ : Equiv.Perm (X 0)) (f : X 0 → SeqTreeAut (SeqTreeShift X 1)) :
    (wreathMk σ f)⁻¹ = wreathMk σ⁻¹ (fun x ↦ (f (σ⁻¹ x))⁻¹) := by
  apply mul_left_cancel (a := wreathMk σ f)
  rw [mul_inv_cancel, wreathMk_mul]
  ext1 u
  by_cases h : u.1 = 0
  · rw [SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr h]; simp
  · rw [← SeqTreeWord.cons_head_drop_one h]; simp

/-- When the first-level alphabet $X_0$ has at least two elements, `SeqTreeAut X` is nontrivial. -/
instance instNontrivial [Nontrivial (X 0)] : Nontrivial (SeqTreeAut X) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (X 0)
  refine ⟨⟨wreathMk (Equiv.swap x y) 1, 1, fun h ↦ hxy.symm ?_⟩⟩
  simpa using congrArg (fun g : SeqTreeAut X ↦ g.firstLevelPerm x) h

/-- Canonical first-level permutational wreath isomorphism
$\mathrm{Aut}(\mathcal{T}_X) \xrightarrow{\sim} \mathrm{Aut}(\mathcal{T}_{X^{[1]}}) \wr
\mathrm{Sym}(X_0)$. -/
@[expose] def wreathMulEquiv :
    SeqTreeAut X ≃*
      SemidirectProduct (X 0 → SeqTreeAut (SeqTreeShift X 1)) (Equiv.Perm (X 0)) mulAutArrow where
  toFun g := ⟨fun y ↦ g.restrictLetter ((firstLevelHom g)⁻¹ y), firstLevelHom g⟩
  invFun w := wreathMk w.right (fun x ↦ w.left (w.right x))
  left_inv g := by simp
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

@[simp, grind =]
theorem wreathMulEquiv_left (g : SeqTreeAut X) (y : X 0) :
    (wreathMulEquiv g).left y = g.restrictLetter (g.firstLevelPerm⁻¹ y) := rfl

@[simp, grind =]
theorem wreathMulEquiv_right (g : SeqTreeAut X) :
    (wreathMulEquiv g).right = g.firstLevelPerm := rfl

@[simp, grind =]
theorem wreathMulEquiv_symm_apply
    (w : SemidirectProduct (X 0 → SeqTreeAut (SeqTreeShift X 1)) (Equiv.Perm (X 0)) mulAutArrow) :
    wreathMulEquiv.symm w = wreathMk w.right (fun x ↦ w.left (w.right x)) := rfl

end SeqTreeAut

/-- Over any alphabet sequence $X$ with nontrivial $X_0$, there exists a non-identity permutation
of `SeqTreeWord X` satisfying `IsSeqTreeAutPerm`. -/
theorem exists_ne_one_isSeqTreeAutPerm {X : ℕ → Type*} [Nontrivial (X 0)] :
    ∃ g : Equiv.Perm (SeqTreeWord X), g ≠ 1 ∧ IsSeqTreeAutPerm g := by
  obtain ⟨g, hg⟩ := exists_ne (1 : SeqTreeAut X)
  exact ⟨g.val, Subtype.coe_ne_coe.mpr hg, g.property⟩
