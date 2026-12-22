module

public import PaperLib.GroupTheory.GroupAction.RootedTree.Boundary

/-!
# Prefix-Block Coding and Intertwined Subgroup Equivalences on Rooted Trees

This module develops prefix-block word and boundary coding along a fixed-length block bijection
`e : X ≃ List.Vector Y (d + 1)` and proves canonical subgroup range isomorphisms for intertwined
left and right (`MulOpposite`) rooted tree actions under standard Lean axioms, building on
`PaperLib.GroupTheory.GroupAction.RootedTree.Boundary`:

1. **Finite-word and boundary block coding (`TreeAut.blockEncodeWord`, `TreeAut.blockEncodeInf`,
   `TreeAut.blockEncodeEquiv`)**:
   Injective finite-word block concatenation `blockEncodeWord e : List X → List Y`, length scaling
   by `d + 1`, the boundary bijection `blockEncodeEquiv e : (ℕ → X) ≃ (ℕ → Y)` with inverse
   `blockDecodeInf e`, and prefix compatibility `wordPrefix_blockEncodeInf_mul`.
2. **Automaton family lifting and intertwined subgroup isomorphisms
   (`TreeAut.blockEncodeWord_family`, `TreeAut.blockEncodeRangeEquiv`,
   `TreeAut.blockEncodeOpRangeEquiv`)**:
   Coinductive lifting of single-block transitions to arbitrary finite words, equivalence between
   finite-word and infinite-boundary intertwining (`blockEncodeInf_smul_eq_iff`), intertwining
   subgroups, and subgroup range isomorphisms `φ.range ≃* ψ.range`.

## Main declarations

- `TreeAut.blockEncodeWord`, `TreeAut.blockEncodeInf`, `TreeAut.blockDecodeInf`,
  `TreeAut.blockEncodeEquiv`, `TreeAut.wordPrefix_blockEncodeInf_mul`
- `TreeAut.blockEncodeWord_family`, `TreeAut.blockEncodeInf_smul_eq_iff`,
  `TreeAut.blockEncodeIntertwineSubgroup`, `TreeAut.blockEncodeOpIntertwineSubgroup`,
  `TreeAut.eq_iff_of_blockEncode`, `TreeAut.op_eq_iff_of_blockEncode`,
  `TreeAut.blockEncodeRangeEquiv`, `TreeAut.blockEncodeOpRangeEquiv`

## References

* Andriy Oliynyk, Veronika Prokhorchuk, *On a finite state representation of
  $GL(n,\mathbb{Z})$*, arXiv:2309.01241 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace TreeAut

section BlockCoding

variable {X Y : Type*} {d : ℕ}

/-- Finite-word block encoding induced by a bijection `e : X ≃ List.Vector Y (d + 1)`. -/
def blockEncodeWord (e : X ≃ List.Vector Y (d + 1)) (u : List X) : List Y :=
  (u.map fun x ↦ (e x).toList).flatten

/-- Definitional unfolding of `blockEncodeWord`. -/
theorem blockEncodeWord_def (e : X ≃ List.Vector Y (d + 1)) (u : List X) :
    blockEncodeWord e u = (u.map fun x ↦ (e x).toList).flatten := by rfl

/-- Block encoding the empty word gives the empty word. -/
@[simp, grind =]
theorem blockEncodeWord_nil (e : X ≃ List.Vector Y (d + 1)) :
    blockEncodeWord e [] = [] := by rfl

/-- Block encoding `x :: u` prepends `(e x).toList` to `blockEncodeWord e u`. -/
@[simp, grind =]
theorem blockEncodeWord_cons (e : X ≃ List.Vector Y (d + 1)) (x : X) (u : List X) :
    blockEncodeWord e (x :: u) = (e x).toList ++ blockEncodeWord e u := by rfl

/-- Block encoding preserves word concatenation. -/
@[simp, grind =]
theorem blockEncodeWord_append (e : X ≃ List.Vector Y (d + 1)) (u v : List X) :
    blockEncodeWord e (u ++ v) = blockEncodeWord e u ++ blockEncodeWord e v := by
  simp [blockEncodeWord]

/-- Block encoding scales word lengths by `d + 1`. -/
@[simp, grind =]
theorem length_blockEncodeWord (e : X ≃ List.Vector Y (d + 1)) (u : List X) :
    (blockEncodeWord e u).length = u.length * (d + 1) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [blockEncodeWord_cons, List.length_append, (e x).toList_length, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Finite-word block encoding `blockEncodeWord e` is injective. -/
theorem blockEncodeWord_injective (e : X ≃ List.Vector Y (d + 1)) :
    Function.Injective (blockEncodeWord e) := by
  intro u₁ u₂ h
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => rfl
    | cons y v =>
      have hlen := congrArg List.length h
      simp at hlen
      omega
  | cons x₁ v₁ ih =>
    cases u₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp at hlen
    | cons x₂ v₂ =>
      simp only [blockEncodeWord_cons] at h
      have hlen : (e x₁).toList.length = (e x₂).toList.length := by simp
      obtain ⟨hx, hv⟩ := List.append_inj h hlen
      have hx' : x₁ = x₂ := e.injective (List.Vector.eq _ _ hx)
      exact congrArg₂ List.cons hx' (ih hv)

/-- Infinite-word block encoding `blockEncodeInf e : (ℕ → X) → (ℕ → Y)` splitting each block of
length `d + 1` along `e : X ≃ List.Vector Y (d + 1)`. -/
def blockEncodeInf (e : X ≃ List.Vector Y (d + 1)) (w : ℕ → X) : ℕ → Y :=
  fun n ↦ (e (w (n / (d + 1)))).get ⟨n % (d + 1), Nat.mod_lt n (Nat.succ_pos d)⟩

/-- Definitional unfolding of `blockEncodeInf`. -/
theorem blockEncodeInf_def (e : X ≃ List.Vector Y (d + 1)) (w : ℕ → X) :
    blockEncodeInf e w = fun n ↦
      (e (w (n / (d + 1)))).get ⟨n % (d + 1), Nat.mod_lt n (Nat.succ_pos d)⟩ := by rfl

/-- Infinite-word block decoding inverse to `blockEncodeInf e`. -/
def blockDecodeInf (e : X ≃ List.Vector Y (d + 1)) (v : ℕ → Y) : ℕ → X :=
  fun m ↦ e.symm (List.Vector.ofFn fun k : Fin (d + 1) ↦ v (m * (d + 1) + k.val))

/-- Canonical bijection `blockEncodeEquiv e : (ℕ → X) ≃ (ℕ → Y)` on boundary infinite words. -/
def blockEncodeEquiv (e : X ≃ List.Vector Y (d + 1)) : (ℕ → X) ≃ (ℕ → Y) where
  toFun := blockEncodeInf e
  invFun := blockDecodeInf e
  left_inv w := by
    funext m
    rw [blockDecodeInf, Equiv.symm_apply_eq]
    apply List.Vector.ext
    intro k
    rw [List.Vector.get_ofFn, blockEncodeInf]
    have hdiv : (m * (d + 1) + k.val) / (d + 1) = m := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos d), Nat.div_eq_of_lt k.isLt,
        Nat.zero_add]
    have hmod : (m * (d + 1) + k.val) % (d + 1) = k.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    congr 2
    exact congrArg w hdiv
  right_inv v := by
    funext n
    rw [blockEncodeInf, blockDecodeInf, Equiv.apply_symm_apply, List.Vector.get_ofFn]
    exact congrArg v (Nat.div_add_mod' n (d + 1))

/-- Forward evaluation of `blockEncodeEquiv e`. -/
@[simp, grind =]
theorem blockEncodeEquiv_apply (e : X ≃ List.Vector Y (d + 1)) (w : ℕ → X) :
    blockEncodeEquiv e w = blockEncodeInf e w := by rfl

/-- Inverse evaluation of `blockEncodeEquiv e`. -/
@[simp, grind =]
theorem blockEncodeEquiv_symm_apply (e : X ≃ List.Vector Y (d + 1)) (v : ℕ → Y) :
    (blockEncodeEquiv e).symm v = blockDecodeInf e v := by rfl

/-- `blockEncodeInf e` is bijective on infinite words. -/
theorem blockEncodeInf_bijective (e : X ≃ List.Vector Y (d + 1)) :
    Function.Bijective (blockEncodeInf e) :=
  (blockEncodeEquiv e).bijective

private theorem wordPrefix_take {Z : Type*} (v : ℕ → Z) {n m : ℕ} (hnm : n ≤ m) :
    (wordPrefix v m).take n = wordPrefix v n := by
  refine List.ext_getElem (by simp [hnm]) fun i h₁ h₂ ↦ ?_
  have hi : i < n := by simpa [hnm] using h₁
  rw [List.getElem_take, getElem_wordPrefix _ _ _ (by simp; omega), getElem_wordPrefix]

private theorem listVector_ofFn_get {Z : Type*} {m : ℕ} (u : List.Vector Z m) :
    List.ofFn (fun k : Fin m ↦ u.get k) = u.toList := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  rw [List.getElem_ofFn, List.Vector.get_eq_get_toList, List.get_eq_getElem]
  rfl

/-- Taking a prefix of length `m * (d + 1)` of `blockEncodeInf e w` recovers `blockEncodeWord e
(wordPrefix w m)`. -/
@[simp, grind =]
theorem wordPrefix_blockEncodeInf_mul (e : X ≃ List.Vector Y (d + 1)) (w : ℕ → X) (m : ℕ) :
    wordPrefix (blockEncodeInf e w) (m * (d + 1)) = blockEncodeWord e (wordPrefix w m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, wordPrefix_add, ih]
    conv_rhs =>
      rw [wordPrefix_succ, blockEncodeWord_append, blockEncodeWord_cons, blockEncodeWord_nil,
        List.append_nil]
    congr 1
    rw [wordPrefix_def, ← listVector_ofFn_get (e (w m))]
    refine congrArg List.ofFn ?_
    funext k
    rw [wordDrop_apply, blockEncodeInf]
    have hdiv : (m * (d + 1) + k.val) / (d + 1) = m := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos d), Nat.div_eq_of_lt k.isLt,
        Nat.zero_add]
    have hmod : (m * (d + 1) + k.val) % (d + 1) = k.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    congr 2
    exact congrArg w hdiv

/-- A family of automorphisms `(g q, h q)` indexed by `Q` intertwines `blockEncodeWord e`
whenever every single-letter block `(e x).toList` matches `(g q).firstLevelPerm x` and transitions
consistently along `step : Q → X → Q`. -/
theorem blockEncodeWord_family (e : X ≃ List.Vector Y (d + 1)) {Q : Type*}
    (g : Q → TreeAut X) (h : Q → TreeAut Y) (step : Q → X → Q)
    (hout : ∀ q x, h q (e x).toList = (e ((g q).firstLevelPerm x)).toList)
    (hstepH : ∀ q x, (h q).restrict (e x).toList = h (step q x))
    (hstepG : ∀ q x, (g q).restrictLetter x = g (step q x)) (q : Q) (u : List X) :
    h q (blockEncodeWord e u) = blockEncodeWord e (g q u) := by
  induction u generalizing q with
  | nil => simp
  | cons x u ih =>
    rw [blockEncodeWord_cons, apply_append, hout q x, hstepH q x, ih (step q x), ← hstepG q x,
      ← blockEncodeWord_cons, ← apply_cons]

/-- Infinite-word intertwining `h • blockEncodeInf e w = blockEncodeInf e (g • w)` is equivalent
to finite-word intertwining `h (blockEncodeWord e u) = blockEncodeWord e (g u)`. -/
theorem blockEncodeInf_smul_eq_iff (e : X ≃ List.Vector Y (d + 1))
    (g : TreeAut X) (h : TreeAut Y) :
    (∀ w : ℕ → X, h • blockEncodeInf e w = blockEncodeInf e (g • w)) ↔
      ∀ u : List X, h (blockEncodeWord e u) = blockEncodeWord e (g u) := by
  refine ⟨fun hw u ↦ ?_, fun hu w ↦ ?_⟩
  · cases u with
    | nil => simp
    | cons x₀ u' =>
      let w : ℕ → X := prependWord (x₀ :: u') (fun _ ↦ x₀)
      have hp := congrArg (fun v ↦ wordPrefix v ((x₀ :: u').length * (d + 1))) (hw w)
      have hwu : wordPrefix w (x₀ :: u').length = x₀ :: u' :=
        wordPrefix_prependWord_self (x₀ :: u') (fun _ ↦ x₀)
      rwa [wordPrefix_smul, wordPrefix_blockEncodeInf_mul, wordPrefix_blockEncodeInf_mul,
        wordPrefix_smul, hwu] at hp
  · apply eq_of_forall_wordPrefix_eq
    intro n
    have hle : n ≤ n * (d + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos d)
    have hp : wordPrefix (h • blockEncodeInf e w) (n * (d + 1)) =
        wordPrefix (blockEncodeInf e (g • w)) (n * (d + 1)) := by
      rw [wordPrefix_smul, wordPrefix_blockEncodeInf_mul, hu (wordPrefix w n),
        wordPrefix_blockEncodeInf_mul, wordPrefix_smul]
    calc
      wordPrefix (h • blockEncodeInf e w) n =
          (wordPrefix (h • blockEncodeInf e w) (n * (d + 1))).take n :=
        (wordPrefix_take _ hle).symm
      _ = (wordPrefix (blockEncodeInf e (g • w)) (n * (d + 1))).take n := by rw [hp]
      _ = wordPrefix (blockEncodeInf e (g • w)) n := wordPrefix_take _ hle

/-- Canonical subgroup of `G` consisting of elements whose images under `φ : G →* TreeAut X` and
`ψ : G →* TreeAut Y` intertwine `blockEncodeWord e`. -/
def blockEncodeIntertwineSubgroup {G : Type*} [Group G] (e : X ≃ List.Vector Y (d + 1))
    (φ : G →* TreeAut X) (ψ : G →* TreeAut Y) : Subgroup G where
  carrier := {a | ∀ u : List X, ψ a (blockEncodeWord e u) = blockEncodeWord e (φ a u)}
  one_mem' u := by simp
  mul_mem' {a b} ha hb u := by
    rw [map_mul, map_mul, mul_apply, mul_apply, hb u, ha (φ b u)]
  inv_mem' {a} ha u := by
    have h1 := ((blockEncodeInf_smul_eq_iff e (φ a) (ψ a)).mpr ha)
    refine (blockEncodeInf_smul_eq_iff e (φ a⁻¹) (ψ a⁻¹)).mp (fun w ↦ ?_) u
    rw [map_inv, map_inv]
    have hw := h1 ((φ a)⁻¹ • w)
    rw [smul_inv_smul] at hw
    have hw' := congrArg (fun v ↦ (ψ a)⁻¹ • v) hw
    simpa [inv_smul_smul] using hw'.symm

/-- Membership in `blockEncodeIntertwineSubgroup e φ ψ` holds iff `φ a` and `ψ a` intertwine
`blockEncodeWord e`. -/
@[simp, grind =]
theorem mem_blockEncodeIntertwineSubgroup_iff {G : Type*} [Group G]
    (e : X ≃ List.Vector Y (d + 1)) (φ : G →* TreeAut X) (ψ : G →* TreeAut Y) {a : G} :
    a ∈ blockEncodeIntertwineSubgroup e φ ψ ↔
      ∀ u : List X, ψ a (blockEncodeWord e u) = blockEncodeWord e (φ a u) :=
  Iff.rfl

/-- Canonical subgroup of `G` consisting of elements whose right-action images under `φ : G →*
(TreeAut X)ᵐᵒᵖ` and `ψ : G →* (TreeAut Y)ᵐᵒᵖ` intertwine `blockEncodeWord e`. -/
def blockEncodeOpIntertwineSubgroup {G : Type*} [Group G] (e : X ≃ List.Vector Y (d + 1))
    (φ : G →* (TreeAut X)ᵐᵒᵖ) (ψ : G →* (TreeAut Y)ᵐᵒᵖ) : Subgroup G where
  carrier := {a | ∀ u : List X, (ψ a).unop (blockEncodeWord e u) =
    blockEncodeWord e ((φ a).unop u)}
  one_mem' u := by simp
  mul_mem' {a b} ha hb u := by
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, mul_apply, mul_apply,
      ha u, hb ((φ a).unop u)]
  inv_mem' {a} ha u := by
    have h1 := ((blockEncodeInf_smul_eq_iff e (φ a).unop (ψ a).unop).mpr ha)
    refine (blockEncodeInf_smul_eq_iff e (φ a⁻¹).unop (ψ a⁻¹).unop).mp (fun w ↦ ?_) u
    rw [map_inv, map_inv, MulOpposite.unop_inv, MulOpposite.unop_inv]
    have hw := h1 ((φ a).unop⁻¹ • w)
    rw [smul_inv_smul] at hw
    have hw' := congrArg (fun v ↦ (ψ a).unop⁻¹ • v) hw
    simpa [inv_smul_smul] using hw'.symm

/-- Membership in `blockEncodeOpIntertwineSubgroup e φ ψ` holds iff `φ a` and `ψ a` intertwine
`blockEncodeWord e`. -/
@[simp, grind =]
theorem mem_blockEncodeOpIntertwineSubgroup_iff {G : Type*} [Group G]
    (e : X ≃ List.Vector Y (d + 1)) (φ : G →* (TreeAut X)ᵐᵒᵖ)
    (ψ : G →* (TreeAut Y)ᵐᵒᵖ) {a : G} :
    a ∈ blockEncodeOpIntertwineSubgroup e φ ψ ↔
      ∀ u : List X, (ψ a).unop (blockEncodeWord e u) = blockEncodeWord e ((φ a).unop u) :=
  Iff.rfl

/-- An intertwined pair `(φ, ψ)` of homomorphisms into `TreeAut X` and `TreeAut Y` yields an
equality criterion `ψ a = ψ b ↔ φ a = φ b`. -/
theorem eq_iff_of_blockEncode {G : Type*} [Group G] (e : X ≃ List.Vector Y (d + 1))
    {φ : G →* TreeAut X} {ψ : G →* TreeAut Y}
    (h : ∀ (a : G) (u : List X), ψ a (blockEncodeWord e u) = blockEncodeWord e (φ a u))
    (a b : G) : ψ a = ψ b ↔ φ a = φ b := by
  have hw (x : G) (w : ℕ → X) : ψ x • blockEncodeInf e w = blockEncodeInf e (φ x • w) :=
    (blockEncodeInf_smul_eq_iff e (φ x) (ψ x)).mpr (h x) w
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
  · apply eq_of_smul_eq_smul (α := ℕ → X)
    intro w
    apply (blockEncodeEquiv e).injective
    rw [blockEncodeEquiv_apply, blockEncodeEquiv_apply, ← hw a w, ← hw b w, hab]
  · apply eq_of_smul_eq_smul (α := ℕ → Y)
    intro v
    obtain ⟨w, rfl⟩ := (blockEncodeEquiv e).surjective v
    rw [blockEncodeEquiv_apply, hw a w, hw b w, hab]

/-- An intertwined pair `(φ, ψ)` of homomorphisms into `(TreeAut X)ᵐᵒᵖ` and `(TreeAut Y)ᵐᵒᵖ`
yields `ψ a = ψ b ↔ φ a = φ b`. -/
theorem op_eq_iff_of_blockEncode {G : Type*} [Group G] (e : X ≃ List.Vector Y (d + 1))
    {φ : G →* (TreeAut X)ᵐᵒᵖ} {ψ : G →* (TreeAut Y)ᵐᵒᵖ}
    (h : ∀ (a : G) (u : List X),
      (ψ a).unop (blockEncodeWord e u) = blockEncodeWord e ((φ a).unop u))
    (a b : G) : ψ a = ψ b ↔ φ a = φ b := by
  have hw (x : G) (w : ℕ → X) :
      (ψ x).unop • blockEncodeInf e w = blockEncodeInf e ((φ x).unop • w) :=
    (blockEncodeInf_smul_eq_iff e (φ x).unop (ψ x).unop).mpr (h x) w
  refine ⟨fun hab ↦ MulOpposite.unop_injective ?_, fun hab ↦ MulOpposite.unop_injective ?_⟩
  · apply eq_of_smul_eq_smul (α := ℕ → X)
    intro w
    apply (blockEncodeEquiv e).injective
    rw [blockEncodeEquiv_apply, blockEncodeEquiv_apply, ← hw a w, ← hw b w, hab]
  · apply eq_of_smul_eq_smul (α := ℕ → Y)
    intro v
    obtain ⟨w, rfl⟩ := (blockEncodeEquiv e).surjective v
    rw [blockEncodeEquiv_apply, hw a w, hw b w, hab]

/-- Subgroup range isomorphism `φ.range ≃* ψ.range` for left-action homomorphisms intertwining
`blockEncodeWord e`. -/
noncomputable def blockEncodeRangeEquiv {G : Type*} [Group G] (e : X ≃ List.Vector Y (d + 1))
    {φ : G →* TreeAut X} {ψ : G →* TreeAut Y}
    (h : ∀ (a : G) (u : List X), ψ a (blockEncodeWord e u) = blockEncodeWord e (φ a u)) :
    φ.range ≃* ψ.range where
  toFun g := ⟨ψ g.property.choose, MonoidHom.mem_range.mpr ⟨g.property.choose, rfl⟩⟩
  invFun k := ⟨φ k.property.choose, MonoidHom.mem_range.mpr ⟨k.property.choose, rfl⟩⟩
  left_inv g := by
    ext1
    let k : ψ.range := ⟨ψ g.property.choose, MonoidHom.mem_range.mpr ⟨g.property.choose, rfl⟩⟩
    exact ((eq_iff_of_blockEncode e h _ _).mp k.property.choose_spec).trans g.property.choose_spec
  right_inv k := by
    ext1
    let g : φ.range := ⟨φ k.property.choose, MonoidHom.mem_range.mpr ⟨k.property.choose, rfl⟩⟩
    exact ((eq_iff_of_blockEncode e h _ _).mpr g.property.choose_spec).trans k.property.choose_spec
  map_mul' g₁ g₂ := by
    ext1
    have hmul : φ (g₁.property.choose * g₂.property.choose) = (g₁ * g₂).val := by
      rw [map_mul, g₁.property.choose_spec, g₂.property.choose_spec]; rfl
    have heq := (eq_iff_of_blockEncode e h _ _).mpr ((g₁ * g₂).property.choose_spec.trans hmul.symm)
    simpa [map_mul] using heq

/-- Evaluating `blockEncodeRangeEquiv e h` on `⟨φ a, ha⟩` yields underlying element `ψ a`. -/
@[simp]
theorem coe_blockEncodeRangeEquiv_apply {G : Type*} [Group G]
    (e : X ≃ List.Vector Y (d + 1)) {φ : G →* TreeAut X} {ψ : G →* TreeAut Y}
    (h : ∀ (a : G) (u : List X), ψ a (blockEncodeWord e u) = blockEncodeWord e (φ a u))
    (a : G) (ha : φ a ∈ φ.range) :
    ((blockEncodeRangeEquiv e h ⟨φ a, ha⟩ : ψ.range) : TreeAut Y) = ψ a :=
  (eq_iff_of_blockEncode e h _ _).mpr (⟨φ a, ha⟩ : φ.range).property.choose_spec

/-- Evaluating `(blockEncodeRangeEquiv e h).symm` on `⟨ψ a, ha⟩` yields underlying element `φ a`. -/
@[simp]
theorem coe_blockEncodeRangeEquiv_symm_apply {G : Type*} [Group G]
    (e : X ≃ List.Vector Y (d + 1)) {φ : G →* TreeAut X} {ψ : G →* TreeAut Y}
    (h : ∀ (a : G) (u : List X), ψ a (blockEncodeWord e u) = blockEncodeWord e (φ a u))
    (a : G) (ha : ψ a ∈ ψ.range) :
    (((blockEncodeRangeEquiv e h).symm ⟨ψ a, ha⟩ : φ.range) : TreeAut X) = φ a :=
  (eq_iff_of_blockEncode e h _ _).mp (⟨ψ a, ha⟩ : ψ.range).property.choose_spec

/-- Subgroup range isomorphism `φ.range ≃* ψ.range` for right-action (`MulOpposite`)
homomorphisms intertwining `blockEncodeWord e`. -/
noncomputable def blockEncodeOpRangeEquiv {G : Type*} [Group G] (e : X ≃ List.Vector Y (d + 1))
    {φ : G →* (TreeAut X)ᵐᵒᵖ} {ψ : G →* (TreeAut Y)ᵐᵒᵖ}
    (h : ∀ (a : G) (u : List X),
      (ψ a).unop (blockEncodeWord e u) = blockEncodeWord e ((φ a).unop u)) :
    φ.range ≃* ψ.range where
  toFun g := ⟨ψ g.property.choose, MonoidHom.mem_range.mpr ⟨g.property.choose, rfl⟩⟩
  invFun k := ⟨φ k.property.choose, MonoidHom.mem_range.mpr ⟨k.property.choose, rfl⟩⟩
  left_inv g := by
    ext1
    let k : ψ.range := ⟨ψ g.property.choose, MonoidHom.mem_range.mpr ⟨g.property.choose, rfl⟩⟩
    exact ((op_eq_iff_of_blockEncode e h _ _).mp k.property.choose_spec).trans
        g.property.choose_spec
  right_inv k := by
    ext1
    let g : φ.range := ⟨φ k.property.choose, MonoidHom.mem_range.mpr ⟨k.property.choose, rfl⟩⟩
    exact ((op_eq_iff_of_blockEncode e h _ _).mpr g.property.choose_spec).trans
        k.property.choose_spec
  map_mul' g₁ g₂ := by
    ext1
    have hmul : φ (g₁.property.choose * g₂.property.choose) = (g₁ * g₂).val := by
      rw [map_mul, g₁.property.choose_spec, g₂.property.choose_spec]; rfl
    have heq := (op_eq_iff_of_blockEncode e h _ _).mpr
        ((g₁ * g₂).property.choose_spec.trans hmul.symm)
    simpa [map_mul] using heq

/-- Evaluating `blockEncodeOpRangeEquiv e h` on `⟨φ a, ha⟩` yields underlying element `ψ a`. -/
@[simp]
theorem coe_blockEncodeOpRangeEquiv_apply {G : Type*} [Group G]
    (e : X ≃ List.Vector Y (d + 1)) {φ : G →* (TreeAut X)ᵐᵒᵖ} {ψ : G →* (TreeAut Y)ᵐᵒᵖ}
    (h : ∀ (a : G) (u : List X),
      (ψ a).unop (blockEncodeWord e u) = blockEncodeWord e ((φ a).unop u))
    (a : G) (ha : φ a ∈ φ.range) :
    ((blockEncodeOpRangeEquiv e h ⟨φ a, ha⟩ : ψ.range) : (TreeAut Y)ᵐᵒᵖ) = ψ a :=
  (op_eq_iff_of_blockEncode e h _ _).mpr (⟨φ a, ha⟩ : φ.range).property.choose_spec

/-- Evaluating `(blockEncodeOpRangeEquiv e h).symm` on `⟨ψ a, ha⟩` yields underlying element
`φ a`. -/
@[simp]
theorem coe_blockEncodeOpRangeEquiv_symm_apply {G : Type*} [Group G]
    (e : X ≃ List.Vector Y (d + 1)) {φ : G →* (TreeAut X)ᵐᵒᵖ} {ψ : G →* (TreeAut Y)ᵐᵒᵖ}
    (h : ∀ (a : G) (u : List X),
      (ψ a).unop (blockEncodeWord e u) = blockEncodeWord e ((φ a).unop u))
    (a : G) (ha : ψ a ∈ ψ.range) :
    (((blockEncodeOpRangeEquiv e h).symm ⟨ψ a, ha⟩ : φ.range) : (TreeAut X)ᵐᵒᵖ) = φ a :=
  (op_eq_iff_of_blockEncode e h _ _).mp (⟨ψ a, ha⟩ : ψ.range).property.choose_spec

end BlockCoding

end TreeAut
