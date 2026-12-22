module

public import PaperLib.Dynamics.HybridSystem.Preisach.Grid

/-!
# Nonempty Finite Input Words for Discrete-Time Hysteresis

Nonempty finite input words `Dynamics.NonemptyWord α` over an alphabet `α`, serving as the domain
for discrete-time rate-independent functionals and sequential Preisach stack evaluation:

1. **Constructors and projections (`Dynamics.NonemptyWord`)**: `singleton`, `cons`, `snoc`, `ofFn`,
   `prefix`, `map`, `toRealWord`, `length`, and `getLast` with complete `_def` and
   `@[simp, grind =]` APIs.
2. **Prefix and induction structure**: `prefix_zero`, `prefix_of_length_le`,
   `prefix_length_sub_one`, `prefix_succ`, `prefix_ofFn_last`, `prefix_ofFn_succ`, and the
   snoc-induction principle `NonemptyWord.snocInduction`.
3. **Encodability and denumerability**: `NonemptyWord.equivProdList`, `Encodable`, `Primcodable`,
   `Infinite`, and `Denumerable` instances for `NonemptyWord α` and for discrete stack pair lists
   `List (PreisachGrid L × PreisachGrid L)`.

## Main declarations

- `Dynamics.NonemptyWord`, `Dynamics.NonemptyWord.singleton`, `Dynamics.NonemptyWord.cons`,
  `Dynamics.NonemptyWord.snoc`, `Dynamics.NonemptyWord.ofFn`, `Dynamics.NonemptyWord.prefix`,
  `Dynamics.NonemptyWord.map`, `Dynamics.NonemptyWord.toRealWord`, `Dynamics.NonemptyWord.length`,
  `Dynamics.NonemptyWord.getLast`: nonempty input words and operations.
- `Dynamics.NonemptyWord.prefix_zero`, `Dynamics.NonemptyWord.prefix_of_length_le`,
  `Dynamics.NonemptyWord.prefix_length_sub_one`, `Dynamics.NonemptyWord.prefix_succ`,
  `Dynamics.NonemptyWord.prefix_ofFn_last`, `Dynamics.NonemptyWord.prefix_ofFn_succ`,
  `Dynamics.NonemptyWord.snocInduction`: prefix decomposition and snoc induction.
- `Dynamics.NonemptyWord.equivProdList`: canonical equivalence `NonemptyWord α ≃ α × List α` and
  derived `Primcodable` / `Denumerable` instances.

## References

* Piotr Frydrych, *The Preisach Extremum Stack is a Shannon-Minimal Sufficient Statistic for
  Rate-Independent Functionals*, arXiv:2606.04784 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section NonemptyWordSection

/-- Nonempty finite input word over an alphabet `α`, represented as a nonempty list. -/
@[ext]
structure NonemptyWord (α : Type*) where
  /-- Underlying nonempty list of samples. -/
  toList : List α
  /-- Nonemptiness invariant `toList ≠ []`. -/
  nonempty : toList ≠ []

namespace NonemptyWord

/-- Single-letter nonempty word `[x]`. -/
def singleton {α : Type*} (x : α) : NonemptyWord α :=
  ⟨[x], List.cons_ne_nil x []⟩

/-- Definitional expansion of `NonemptyWord.singleton`. -/
theorem singleton_def {α : Type*} (x : α) :
    singleton x = ⟨[x], List.cons_ne_nil x []⟩ :=
  rfl

/-- Underlying list of `NonemptyWord.singleton x`. -/
@[simp, grind =]
theorem toList_singleton {α : Type*} (x : α) :
    (singleton x).toList = [x] :=
  rfl

/-- Prepending a sample `x` to a nonempty word `w`. -/
def cons {α : Type*} (x : α) (w : NonemptyWord α) : NonemptyWord α :=
  ⟨x :: w.toList, List.cons_ne_nil x w.toList⟩

/-- Definitional expansion of `NonemptyWord.cons`. -/
theorem cons_def {α : Type*} (x : α) (w : NonemptyWord α) :
    cons x w = ⟨x :: w.toList, List.cons_ne_nil x w.toList⟩ :=
  rfl

/-- Underlying list of `NonemptyWord.cons x w`. -/
@[simp, grind =]
theorem toList_cons {α : Type*} (x : α) (w : NonemptyWord α) :
    (cons x w).toList = x :: w.toList :=
  rfl

/-- Appending a sample `x` to the end of a nonempty word `w`. -/
def snoc {α : Type*} (w : NonemptyWord α) (x : α) : NonemptyWord α :=
  ⟨w.toList ++ [x], List.append_ne_nil_of_right_ne_nil w.toList (List.cons_ne_nil x [])⟩

/-- Definitional expansion of `NonemptyWord.snoc`. -/
theorem snoc_def {α : Type*} (w : NonemptyWord α) (x : α) :
    w.snoc x =
      ⟨w.toList ++ [x], List.append_ne_nil_of_right_ne_nil w.toList (List.cons_ne_nil x [])⟩ :=
  rfl

/-- Underlying list of `w.snoc x`. -/
@[simp, grind =]
theorem toList_snoc {α : Type*} (w : NonemptyWord α) (x : α) :
    (w.snoc x).toList = w.toList ++ [x] :=
  rfl

/-- Nonempty word formed from a finite sequence `u : Fin (n + 1) → α`. -/
def ofFn {α : Type*} {n : ℕ} (u : Fin (n + 1) → α) : NonemptyWord α :=
  ⟨List.ofFn u, by simp⟩

/-- Definitional expansion of `NonemptyWord.ofFn`. -/
theorem ofFn_def {α : Type*} {n : ℕ} (u : Fin (n + 1) → α) :
    ofFn u = ⟨List.ofFn u, by simp⟩ :=
  rfl

/-- Underlying list of `NonemptyWord.ofFn u`. -/
@[simp, grind =]
theorem toList_ofFn {α : Type*} {n : ℕ} (u : Fin (n + 1) → α) :
    (ofFn u).toList = List.ofFn u :=
  rfl

/-- Nonempty prefix of `w` up to time index `t`. -/
def «prefix» {α : Type*} (w : NonemptyWord α) (t : ℕ) : NonemptyWord α :=
  ⟨w.toList.take (t + 1), by simp [w.nonempty]⟩

/-- Definitional expansion of `NonemptyWord.prefix`. -/
theorem prefix_def {α : Type*} (w : NonemptyWord α) (t : ℕ) :
    w.«prefix» t = ⟨w.toList.take (t + 1), by simp [w.nonempty]⟩ :=
  rfl

/-- Underlying list of `w.prefix t`. -/
@[simp, grind =]
theorem toList_prefix {α : Type*} (w : NonemptyWord α) (t : ℕ) :
    (w.«prefix» t).toList = w.toList.take (t + 1) :=
  rfl

/-- Mapping a function `f : α → β` letterwise over a nonempty word. -/
def map {α β : Type*} (f : α → β) (w : NonemptyWord α) : NonemptyWord β :=
  ⟨w.toList.map f, by simp [w.nonempty]⟩

/-- Definitional expansion of `NonemptyWord.map`. -/
theorem map_def {α β : Type*} (f : α → β) (w : NonemptyWord α) :
    w.map f = ⟨w.toList.map f, by simp [w.nonempty]⟩ :=
  rfl

/-- Underlying list of `w.map f`. -/
@[simp, grind =]
theorem toList_map {α β : Type*} (f : α → β) (w : NonemptyWord α) :
    (w.map f).toList = w.toList.map f :=
  rfl

/-- Embedding a nonempty word over `PreisachGrid L` into `NonemptyWord ℝ`. -/
noncomputable def toRealWord {L : ℕ} (w : NonemptyWord (PreisachGrid L)) : NonemptyWord ℝ :=
  w.map PreisachGrid.toReal

/-- Definitional expansion of `NonemptyWord.toRealWord`. -/
theorem toRealWord_def {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    w.toRealWord = w.map PreisachGrid.toReal :=
  rfl

/-- Underlying list of `w.toRealWord`. -/
@[simp, grind =]
theorem toList_toRealWord {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    w.toRealWord.toList = w.toList.map PreisachGrid.toReal :=
  rfl

/-- Length of a nonempty word `w : NonemptyWord α`. -/
def length {α : Type*} (w : NonemptyWord α) : ℕ :=
  w.toList.length

/-- Definitional expansion of `NonemptyWord.length`. -/
theorem length_def {α : Type*} (w : NonemptyWord α) :
    w.length = w.toList.length :=
  rfl

/-- Every nonempty word has positive length. -/
theorem length_pos {α : Type*} (w : NonemptyWord α) :
    0 < w.length :=
  List.length_pos_of_ne_nil w.nonempty

/-- The underlying list of a nonempty word has positive length. -/
theorem toList_length_pos {α : Type*} (w : NonemptyWord α) :
    0 < w.toList.length :=
  List.length_pos_of_ne_nil w.nonempty

/-- Length of `NonemptyWord.singleton x` is `1`. -/
@[simp, grind =]
theorem length_singleton {α : Type*} (x : α) :
    (singleton x).length = 1 :=
  rfl

/-- Length of `NonemptyWord.cons x w` is `w.length + 1`. -/
@[simp, grind =]
theorem length_cons {α : Type*} (x : α) (w : NonemptyWord α) :
    (cons x w).length = w.length + 1 :=
  rfl

/-- Length of `w.snoc x` is `w.length + 1`. -/
@[simp, grind =]
theorem length_snoc {α : Type*} (w : NonemptyWord α) (x : α) :
    (w.snoc x).length = w.length + 1 := by
  simp [length_def]

/-- Length of `NonemptyWord.ofFn u` is `n + 1`. -/
@[simp, grind =]
theorem length_ofFn {α : Type*} {n : ℕ} (u : Fin (n + 1) → α) :
    (ofFn u).length = n + 1 := by
  simp [length_def]

/-- Length of `w.map f` equals `w.length`. -/
@[simp, grind =]
theorem length_map {α β : Type*} (f : α → β) (w : NonemptyWord α) :
    (w.map f).length = w.length := by
  simp [length_def]

/-- Length of `w.toRealWord` equals `w.length`. -/
@[simp, grind =]
theorem length_toRealWord {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    w.toRealWord.length = w.length := by
  simp [length_def]

/-- Final sample of a nonempty word `w : NonemptyWord α`. -/
def getLast {α : Type*} (w : NonemptyWord α) : α :=
  w.toList.getLast w.nonempty

/-- Definitional expansion of `NonemptyWord.getLast`. -/
theorem getLast_def {α : Type*} (w : NonemptyWord α) :
    w.getLast = w.toList.getLast w.nonempty :=
  rfl

/-- Final sample of `NonemptyWord.singleton x` is `x`. -/
@[simp, grind =]
theorem getLast_singleton {α : Type*} (x : α) :
    (singleton x).getLast = x :=
  rfl

/-- Final sample of `NonemptyWord.cons x w` is `w.getLast`. -/
@[simp, grind =]
theorem getLast_cons {α : Type*} (x : α) (w : NonemptyWord α) :
    (cons x w).getLast = w.getLast :=
  List.getLast_cons w.nonempty

/-- Final sample of `w.snoc x` is `x`. -/
@[simp, grind =]
theorem getLast_snoc {α : Type*} (w : NonemptyWord α) (x : α) :
    (w.snoc x).getLast = x := by
  simp [getLast_def]

/-- A 1-element `ofFn` word reduces to `singleton (u 0)`. -/
@[simp, grind =]
theorem ofFn_zero {α : Type*} (u : Fin 1 → α) :
    ofFn u = singleton (u 0) := by
  ext1
  simp [List.ofFn_succ]

/-- Splitting `ofFn` on `Fin (n + 2)` into its `Fin (n + 1)` prefix and final entry. -/
@[simp, grind =]
theorem ofFn_succ {α : Type*} {n : ℕ} (u : Fin (n + 2) → α) :
    ofFn u = (ofFn (fun i : Fin (n + 1) ↦ u i.castSucc)).snoc (u (Fin.last (n + 1))) := by
  ext1
  rw [toList_ofFn, toList_snoc, toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.length_ofFn] at hi₁
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi₁ with hi' | rfl
    · have hiL : i < (List.ofFn (fun j : Fin (n + 1) ↦ u j.castSucc)).length := by
        simpa using hi'
      simp only [List.getElem_append_left hiL, List.getElem_ofFn]
      rfl
    · have hiR : (List.ofFn (fun j : Fin (n + 1) ↦ u j.castSucc)).length ≤ n + 1 := by simp
      simp only [List.getElem_append_right hiR, List.length_ofFn, Nat.sub_self,
        List.getElem_singleton, List.getElem_ofFn]
      rfl

/-- Final sample of `NonemptyWord.ofFn u` is `u (Fin.last n)`. -/
@[simp, grind =]
theorem getLast_ofFn {α : Type*} {n : ℕ} (u : Fin (n + 1) → α) :
    (ofFn u).getLast = u (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n _ => rw [ofFn_succ, getLast_snoc]

/-- Final sample of `w.map f` is `f w.getLast`. -/
@[simp, grind =]
theorem getLast_map {α β : Type*} (f : α → β) (w : NonemptyWord α) :
    (w.map f).getLast = f w.getLast := by
  simp [getLast_def, List.getLast_map]

/-- Final sample of `w.toRealWord` is `w.getLast.toReal`. -/
@[simp, grind =]
theorem getLast_toRealWord {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    w.toRealWord.getLast = w.getLast.toReal := by
  simp [toRealWord_def]

/-- Mapping over `singleton x` yields `singleton (f x)`. -/
@[simp, grind =]
theorem map_singleton {α β : Type*} (f : α → β) (x : α) :
    (singleton x).map f = singleton (f x) :=
  rfl

/-- Mapping over `cons x w` yields `cons (f x) (w.map f)`. -/
@[simp, grind =]
theorem map_cons {α β : Type*} (f : α → β) (x : α) (w : NonemptyWord α) :
    (cons x w).map f = cons (f x) (w.map f) :=
  rfl

/-- Mapping over `w.snoc x` yields `(w.map f).snoc (f x)`. -/
@[simp, grind =]
theorem map_snoc {α β : Type*} (f : α → β) (w : NonemptyWord α) (x : α) :
    (w.snoc x).map f = (w.map f).snoc (f x) := by
  ext1
  simp

/-- Mapping `f` over `ofFn u` yields `ofFn (f ∘ u)`. -/
@[simp, grind =]
theorem map_ofFn {α β : Type*} {n : ℕ} (f : α → β) (u : Fin (n + 1) → α) :
    (ofFn u).map f = ofFn (f ∘ u) := by
  ext1
  simp [List.map_ofFn]
  rfl

/-- Mapping the identity function fixes every nonempty word. -/
@[simp, grind =]
theorem map_id {α : Type*} (w : NonemptyWord α) :
    w.map id = w := by
  ext1
  simp

/-- Functoriality of `NonemptyWord.map` under function composition. -/
theorem map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (w : NonemptyWord α) :
    w.map (g ∘ f) = (w.map f).map g := by
  ext1
  simp

/-- Time-0 prefix of `w` is the singleton of its initial sample. -/
@[simp, grind =]
theorem prefix_zero {α : Type*} (w : NonemptyWord α) :
    w.«prefix» 0 = singleton (w.toList.head w.nonempty) := by
  obtain ⟨l, hl⟩ := w
  rcases l with - | ⟨x, xs⟩
  · exact absurd rfl hl
  · rfl

/-- Prefix of `w` at or beyond `w.toList.length - 1` equals `w`. -/
theorem prefix_of_length_le {α : Type*} (w : NonemptyWord α) {t : ℕ}
    (ht : w.toList.length ≤ t + 1) :
    w.«prefix» t = w := by
  ext1
  exact List.take_of_length_le ht

/-- Full-length prefix of `w` recovers `w`. -/
theorem prefix_length_sub_one {α : Type*} (w : NonemptyWord α) :
    w.«prefix» (w.toList.length - 1) = w := by
  refine prefix_of_length_le w ?_
  have hpos := w.toList_length_pos
  omega

/-- Advancing a prefix by one sample within `w` appends `w.toList[t + 1]`. -/
theorem prefix_succ {α : Type*} (w : NonemptyWord α) {t : ℕ}
    (ht : t + 1 < w.toList.length) :
    w.«prefix» (t + 1) = (w.«prefix» t).snoc (w.toList[t + 1]) := by
  ext1
  simp [List.take_add_one, ht]

/-- Full-horizon prefix of `ofFn u` recovers `ofFn u`. -/
@[simp, grind =]
theorem prefix_ofFn_last {α : Type*} {n : ℕ} (u : Fin (n + 1) → α) :
    (ofFn u).«prefix» n = ofFn u :=
  prefix_of_length_le (ofFn u) (by simp)

/-- Advancing a prefix of `ofFn u` from `t : Fin n` to `t.succ` appends `u t.succ`. -/
theorem prefix_ofFn_succ {α : Type*} {n : ℕ} (u : Fin (n + 1) → α) (t : Fin n) :
    (ofFn u).«prefix» t.succ.val = ((ofFn u).«prefix» t.val).snoc (u t.succ) := by
  have hlt : t.val + 1 < (ofFn u).toList.length := by simp [t.isLt]
  simp [Fin.val_succ, prefix_succ (ofFn u) hlt]

/-- Induction principle for `NonemptyWord` by appending single letters (`singleton` and `snoc`). -/
theorem snocInduction {α : Type*} {motive : NonemptyWord α → Prop}
    (singleton : ∀ x : α, motive (NonemptyWord.singleton x))
    (snoc : ∀ (w : NonemptyWord α) (x : α), motive w → motive (w.snoc x))
    (w : NonemptyWord α) : motive w := by
  obtain ⟨l, hl⟩ := w
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton xs x ih =>
    rcases xs with - | ⟨y, ys⟩
    · exact singleton x
    · have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
      exact snoc ⟨y :: ys, hne⟩ x (ih hne)

instance {α : Type*} [DecidableEq α] : DecidableEq (NonemptyWord α) :=
  fun a b ↦ decidable_of_iff (a.toList = b.toList)
    ⟨fun h ↦ NonemptyWord.ext h, fun h ↦ congrArg NonemptyWord.toList h⟩

instance {α : Type*} [Inhabited α] : Inhabited (NonemptyWord α) :=
  ⟨singleton default⟩

instance {α : Type*} [Nonempty α] : Nonempty (NonemptyWord α) :=
  ⟨singleton (Classical.arbitrary α)⟩

/-- Canonical equivalence between `NonemptyWord α` and `α × List α` splitting off the first
letter. -/
def equivProdList (α : Type*) : NonemptyWord α ≃ α × List α where
  toFun w := ⟨w.toList.head w.nonempty, w.toList.tail⟩
  invFun p := ⟨p.1 :: p.2, List.cons_ne_nil p.1 p.2⟩
  left_inv w := NonemptyWord.ext (List.cons_head_tail w.nonempty)
  right_inv _ := rfl

/-- Definitional expansion of `NonemptyWord.equivProdList`. -/
theorem equivProdList_def (α : Type*) :
    equivProdList α =
      { toFun := fun w ↦ ⟨w.toList.head w.nonempty, w.toList.tail⟩
        invFun := fun p ↦ ⟨p.1 :: p.2, List.cons_ne_nil p.1 p.2⟩
        left_inv := fun w ↦ NonemptyWord.ext (List.cons_head_tail w.nonempty)
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- First projection of `NonemptyWord.equivProdList`. -/
@[simp, grind =]
theorem equivProdList_apply_fst {α : Type*} (w : NonemptyWord α) :
    (equivProdList α w).1 = w.toList.head w.nonempty :=
  rfl

/-- Second projection of `NonemptyWord.equivProdList`. -/
@[simp, grind =]
theorem equivProdList_apply_snd {α : Type*} (w : NonemptyWord α) :
    (equivProdList α w).2 = w.toList.tail :=
  rfl

/-- Inverse evaluation of `NonemptyWord.equivProdList`. -/
@[simp, grind =]
theorem equivProdList_symm_apply {α : Type*} (p : α × List α) :
    (equivProdList α).symm p = ⟨p.1 :: p.2, List.cons_ne_nil p.1 p.2⟩ :=
  rfl

instance {α : Type*} [Encodable α] : Encodable (NonemptyWord α) :=
  Encodable.ofEquiv (α × List α) (equivProdList α)

instance {α : Type*} [Primcodable α] : Primcodable (NonemptyWord α) :=
  Primcodable.ofEquiv (α × List α) (equivProdList α)

instance {α : Type*} [Nonempty α] : Infinite (NonemptyWord α) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨List.replicate (n + 1) x, by simp⟩ : NonemptyWord α))
    fun m n h ↦ ?_
  have hlen := congrArg (fun w : NonemptyWord α ↦ w.toList.length) h
  simp only [List.length_replicate] at hlen
  omega

noncomputable instance {α : Type*} [Primcodable α] [Nonempty α] :
    Denumerable (NonemptyWord α) :=
  Denumerable.ofEncodableOfInfinite (NonemptyWord α)

end NonemptyWord

noncomputable instance {L : ℕ} :
    Denumerable (List (PreisachGrid L × PreisachGrid L)) := by
  have hinf : Infinite (List (PreisachGrid L × PreisachGrid L)) := by
    let p₀ : PreisachGrid L × PreisachGrid L := (PreisachGrid.zero L, PreisachGrid.zero L)
    refine Infinite.of_injective (fun n : ℕ ↦ List.replicate n p₀) fun m n h ↦ ?_
    have hlen := congrArg List.length h
    simpa using hlen
  exact Denumerable.ofEncodableOfInfinite (List (PreisachGrid L × PreisachGrid L))

end NonemptyWordSection

end Dynamics

end
