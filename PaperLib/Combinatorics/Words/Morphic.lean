module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Morphic Infinite Words and the Ehrenfeucht–Lee–Rozenberg Complexity Theorem

General free-monoid word morphisms (`WordMorphism`), prolongable fixed points, pure morphic and
morphic right-infinite words (`InfiniteWord.IsPureMorphic`, `InfiniteWord.IsMorphic`), bridges to
`Monoid.End (FreeMonoid α)`, constant words, `List.fibonacciWord`, `TauCeti.UniformMorphism`, and
`TauCeti.IsAutomatic`, the **Ehrenfeucht–Lee–Rozenberg subword complexity theorem**
(`p_w(n) = O(n^2)`), and an explicit binary universal word of complexity `2^n` refuting `IsMorphic`.

## Main declarations

* `WordMorphism`, `WordMorphism.expand`, `WordMorphism.id`, `WordMorphism.comp`,
  `WordMorphism.pow`, `WordMorphism.reverse`, `WordMorphism.reindex`, `WordMorphism.iterWord`,
  `WordMorphism.IsProlongable`, `WordMorphism.fixedPoint`, `WordMorphism.toEnd`,
  `WordMorphism.ofEnd`, `WordMorphism.endEquiv`, `WordMorphism.ofUniformMorphism`,
  `WordMorphism.fibonacci`.
* `InfiniteWord.IsPureMorphic`, `InfiniteWord.IsMorphic`, `InfiniteWord.IsMorphic.of_finite`,
  `InfiniteWord.IsPureMorphic.isMorphic`, `InfiniteWord.isPureMorphic_fibonacciWord`,
  `InfiniteWord.isMorphic_fibonacciWord`, `InfiniteWord.IsMorphic.of_uniformMorphism`,
  `InfiniteWord.IsMorphic.of_isAutomatic`.
* `InfiniteWord.IsMorphic.exists_oneSidedComplexity_le_mul_sq`,
  `InfiniteWord.IsMorphic.isPolynomiallyBounded_oneSidedComplexity`,
  `InfiniteWord.IsMorphic.isSubexponentialSeq_oneSidedComplexity`,
  `InfiniteWord.not_isMorphic_of_not_isPolynomiallyBounded_oneSidedComplexity`,
  `InfiniteWord.binaryUniversalWord`, `InfiniteWord.oneSidedComplexity_binaryUniversalWord`,
  `InfiniteWord.not_isMorphic_binaryUniversalWord`.

## References

* Jeffrey Shallit, *Brik's sequence: a strange recursion*, arXiv:2605.07542 (2026) (source
  licensed under CC BY 4.0). -/

public section

universe u v

/-! ### 1. General Word Morphisms and Prolongable Fixed Points -/

/-- A word morphism (free-monoid endomorphism) on an alphabet `α`, specified by the finite word
`mapLetter a : List α` assigned to each letter `a : α`. -/
@[ext]
structure WordMorphism (α : Type u) where
  /-- The finite image word assigned to each letter `a : α`. -/
  mapLetter : α → List α

namespace WordMorphism

section Basic

variable {α : Type u} {β : Type v}

/-- Extend `φ : WordMorphism α` to finite words `List α → List α` by concatenating letter images. -/
@[expose] def expand (φ : WordMorphism α) (w : List α) : List α := w.flatMap φ.mapLetter
theorem expand_def (φ : WordMorphism α) (w : List α) : φ.expand w = w.flatMap φ.mapLetter := rfl
@[simp, grind =] theorem expand_nil (φ : WordMorphism α) : φ.expand [] = [] := rfl
@[simp, grind =] theorem expand_cons (φ : WordMorphism α) (a : α) (w : List α) :
    φ.expand (a :: w) = φ.mapLetter a ++ φ.expand w := rfl
/-- Expanding a single-letter word `[a]` produces `φ.mapLetter a`. -/
theorem expand_singleton (φ : WordMorphism α) (a : α) : φ.expand [a] = φ.mapLetter a := by simp
@[simp, grind =] theorem expand_append (φ : WordMorphism α) (u v : List α) :
    φ.expand (u ++ v) = φ.expand u ++ φ.expand v := by simp [expand_def]
/-- Word morphisms preserve the prefix relation on finite words. -/
theorem expand_prefix_of_prefix (φ : WordMorphism α) {u v : List α} (h : u <+: v) :
    φ.expand u <+: φ.expand v := let ⟨t, ht⟩ := h; ⟨φ.expand t, ht ▸ (φ.expand_append u t).symm⟩
/-- Word morphisms preserve the suffix relation on finite words. -/
theorem expand_suffix_of_suffix (φ : WordMorphism α) {u v : List α} (h : u <:+ v) :
    φ.expand u <:+ φ.expand v := let ⟨s, hs⟩ := h; ⟨φ.expand s, hs ▸ (φ.expand_append s u).symm⟩
/-- Word morphisms preserve the contiguous factor (infix) relation on finite words. -/
theorem expand_infix_of_infix (φ : WordMorphism α) {u v : List α} (h : u <:+: v) :
    φ.expand u <:+: φ.expand v := by
  rcases h with ⟨s, t, rfl⟩; exact ⟨φ.expand s, φ.expand t, by simp⟩

/-- Identity word morphism sending each letter `a` to `[a]`. -/
@[expose] def id : WordMorphism α := ⟨fun a ↦ [a]⟩
theorem id_def : (WordMorphism.id : WordMorphism α) = ⟨fun a ↦ [a]⟩ := rfl
@[simp, grind =] theorem id_mapLetter (a : α) :
    (WordMorphism.id : WordMorphism α).mapLetter a = [a] := rfl
@[simp, grind =] theorem expand_id (w : List α) :
    (WordMorphism.id : WordMorphism α).expand w = w := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

/-- Composition `ψ.comp φ` of two word morphisms (`a ↦ ψ.expand (φ.mapLetter a)`). -/
@[expose] def comp (ψ φ : WordMorphism α) : WordMorphism α := ⟨fun a ↦ ψ.expand (φ.mapLetter a)⟩
theorem comp_def (ψ φ : WordMorphism α) : ψ.comp φ = ⟨fun a ↦ ψ.expand (φ.mapLetter a)⟩ := rfl
@[simp, grind =] theorem comp_mapLetter (ψ φ : WordMorphism α) (a : α) :
    (ψ.comp φ).mapLetter a = ψ.expand (φ.mapLetter a) := rfl
@[simp, grind =] theorem expand_comp (ψ φ : WordMorphism α) (w : List α) :
    (ψ.comp φ).expand w = ψ.expand (φ.expand w) := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]
/-- Associativity of word morphism composition. -/
theorem comp_assoc (χ ψ φ : WordMorphism α) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  ext a; simp
@[simp, grind =] theorem id_comp (φ : WordMorphism α) : WordMorphism.id.comp φ = φ := by
  ext a; simp
@[simp, grind =] theorem comp_id (φ : WordMorphism α) : φ.comp WordMorphism.id = φ := by
  ext a; simp

/-- The `k`-th iteration power of a word morphism `φ : WordMorphism α`. -/
@[expose] def pow (φ : WordMorphism α) : ℕ → WordMorphism α
  | 0 => WordMorphism.id
  | k + 1 => φ.comp (φ.pow k)
theorem pow_zero (φ : WordMorphism α) : φ.pow 0 = WordMorphism.id := rfl
theorem pow_succ (φ : WordMorphism α) (k : ℕ) : φ.pow (k + 1) = φ.comp (φ.pow k) := rfl
@[simp, grind =] theorem pow_zero_mapLetter (φ : WordMorphism α) (a : α) :
    (φ.pow 0).mapLetter a = [a] := rfl
@[simp, grind =] theorem pow_one (φ : WordMorphism α) : φ.pow 1 = φ := by
  rw [pow_succ, pow_zero, comp_id]
/-- Expanding `w` under `φ.pow k` equals `k`-fold iteration of `φ.expand` on `w`. -/
theorem expand_pow (φ : WordMorphism α) (k : ℕ) (w : List α) :
    (φ.pow k).expand w = φ.expand^[k] w := by
  induction k with
  | zero => simp [pow_zero]
  | succ k ih => rw [pow_succ, expand_comp, ih, Function.iterate_succ_apply']
/-- Addition law `φ.pow (j + k) = (φ.pow j).comp (φ.pow k)` for morphism powers. -/
theorem pow_add (φ : WordMorphism α) (j k : ℕ) : φ.pow (j + k) = (φ.pow j).comp (φ.pow k) := by
  induction j with
  | zero => rw [Nat.zero_add, pow_zero, id_comp]
  | succ j ih => rw [Nat.succ_add, pow_succ, pow_succ, ih, comp_assoc]
/-- Multiplication law `φ.pow (j * k) = (φ.pow j).pow k` for morphism powers. -/
theorem pow_mul (φ : WordMorphism α) (j k : ℕ) : φ.pow (j * k) = (φ.pow j).pow k := by
  induction k with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih => rw [Nat.mul_succ, Nat.add_comm, pow_add, ih, pow_succ]
theorem mapLetter_pow_succ_right (φ : WordMorphism α) (k : ℕ) (a : α) :
    (φ.pow (k + 1)).mapLetter a = (φ.pow k).expand (φ.mapLetter a) := by
  rw [pow_add, pow_one, comp_mapLetter]

/-- Mirror-reversal word morphism sending each letter `a` to `(φ.mapLetter a).reverse`. -/
@[expose] def reverse (φ : WordMorphism α) : WordMorphism α := ⟨fun a ↦ (φ.mapLetter a).reverse⟩
theorem reverse_def (φ : WordMorphism α) : φ.reverse = ⟨fun a ↦ (φ.mapLetter a).reverse⟩ := rfl
@[simp, grind =] theorem reverse_mapLetter (φ : WordMorphism α) (a : α) :
    φ.reverse.mapLetter a = (φ.mapLetter a).reverse := rfl
@[simp, grind =] theorem reverse_reverse (φ : WordMorphism α) : φ.reverse.reverse = φ := by
  ext a; simp
/-- Expanding `w.reverse` under `φ.reverse` reverses `φ.expand w`. -/
theorem expand_reverse (φ : WordMorphism α) (w : List α) :
    φ.reverse.expand w.reverse = (φ.expand w).reverse := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]
/-- Expanding `w.reverse` under `φ.reverse.pow k` reverses `(φ.pow k).expand w`. -/
theorem expand_pow_reverse (φ : WordMorphism α) (k : ℕ) (w : List α) :
    (φ.reverse.pow k).expand w.reverse = ((φ.pow k).expand w).reverse := by
  induction k with
  | zero => simp [pow_zero]
  | succ k ih => rw [pow_succ, expand_comp, ih, expand_reverse, ← expand_comp, ← pow_succ]

/-- Transport `φ : WordMorphism α` across an alphabet equivalence `e : α ≃ β`. -/
@[expose] def reindex (e : α ≃ β) (φ : WordMorphism α) : WordMorphism β :=
  ⟨fun b ↦ (φ.mapLetter (e.symm b)).map e⟩
theorem reindex_def (e : α ≃ β) (φ : WordMorphism α) :
    φ.reindex e = ⟨fun b ↦ (φ.mapLetter (e.symm b)).map e⟩ := rfl
@[simp, grind =] theorem reindex_mapLetter (e : α ≃ β) (φ : WordMorphism α) (b : β) :
    (φ.reindex e).mapLetter b = (φ.mapLetter (e.symm b)).map e := rfl
@[simp, grind =] theorem expand_reindex_map (e : α ≃ β) (φ : WordMorphism α) (w : List α) :
    (φ.reindex e).expand (w.map e) = (φ.expand w).map e := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]
theorem expand_pow_reindex_map (e : α ≃ β) (φ : WordMorphism α) (k : ℕ) (w : List α) :
    ((φ.reindex e).pow k).expand (w.map e) = ((φ.pow k).expand w).map e := by
  induction k with
  | zero => simp [pow_zero]
  | succ k ih => rw [pow_succ, expand_comp, ih, expand_reindex_map, ← expand_comp, ← pow_succ]

/-- The `k`-th iterated word `(φ.pow k).expand [a]` starting from a letter `a : α`. -/
@[expose] def iterWord (φ : WordMorphism α) (a : α) (k : ℕ) : List α := (φ.pow k).expand [a]
theorem iterWord_def (φ : WordMorphism α) (a : α) (k : ℕ) :
    φ.iterWord a k = (φ.pow k).expand [a] := rfl
@[simp, grind =] theorem iterWord_zero (φ : WordMorphism α) (a : α) : φ.iterWord a 0 = [a] := by
  simp [iterWord_def, pow_zero]
theorem iterWord_one (φ : WordMorphism α) (a : α) : φ.iterWord a 1 = φ.mapLetter a := by
  simp [iterWord_def]
theorem iterWord_succ (φ : WordMorphism α) (a : α) (k : ℕ) :
    φ.iterWord a (k + 1) = φ.expand (φ.iterWord a k) := by
  rw [iterWord_def, pow_succ, expand_comp, ← iterWord_def]
theorem iterWord_eq_mapLetter_pow (φ : WordMorphism α) (a : α) (k : ℕ) :
    φ.iterWord a k = (φ.pow k).mapLetter a := by simp [iterWord_def]
theorem iterWord_reindex (e : α ≃ β) (φ : WordMorphism α) (a : α) (k : ℕ) :
    (φ.reindex e).iterWord (e a) k = (φ.iterWord a k).map e := by
  simpa [iterWord_def] using expand_pow_reindex_map e φ k [a]

/-- A word morphism `φ` is prolongable on `a : α` if `φ.mapLetter a` begins with `a` and the
iterated word lengths `|φ^k(a)|` grow without bound. -/
@[expose] def IsProlongable (φ : WordMorphism α) (a : α) : Prop :=
  [a] <+: φ.mapLetter a ∧ ∀ n : ℕ, ∃ k : ℕ, n < (φ.iterWord a k).length
theorem isProlongable_def (φ : WordMorphism α) (a : α) : φ.IsProlongable a =
    ([a] <+: φ.mapLetter a ∧ ∀ n : ℕ, ∃ k : ℕ, n < (φ.iterWord a k).length) := rfl
@[simp, grind =] theorem isProlongable_iff {φ : WordMorphism α} {a : α} : φ.IsProlongable a ↔
    [a] <+: φ.mapLetter a ∧ ∀ n : ℕ, ∃ k : ℕ, n < (φ.iterWord a k).length := Iff.rfl
/-- Successive iterated words of a prolongable morphism form a chain of prefixes. -/
theorem IsProlongable.iterWord_isPrefix_succ {φ : WordMorphism α} {a : α}
    (ha : φ.IsProlongable a) (k : ℕ) : φ.iterWord a k <+: φ.iterWord a (k + 1) := by
  induction k with
  | zero => simpa [iterWord_zero, iterWord_one] using ha.1
  | succ k ih => rw [iterWord_succ, iterWord_succ]; exact φ.expand_prefix_of_prefix ih
/-- Prefix monotonicity of `φ.iterWord a` for `k₁ ≤ k₂` when `φ` is prolongable on `a`. -/
theorem IsProlongable.iterWord_isPrefix_of_le {φ : WordMorphism α} {a : α}
    (ha : φ.IsProlongable a) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    φ.iterWord a k₁ <+: φ.iterWord a k₂ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k _ ih => exact ih.trans (ha.iterWord_isPrefix_succ k)
/-- Prolongability is preserved under alphabet equivalences. -/
theorem IsProlongable.reindex (e : α ≃ β) {φ : WordMorphism α} {a : α}
    (ha : φ.IsProlongable a) : (φ.reindex e).IsProlongable (e a) :=
  ⟨by simpa using ha.1.map e, fun n ↦
    let ⟨k, hk⟩ := ha.2 n; ⟨k, by rw [iterWord_reindex, List.length_map]; exact hk⟩⟩

/-- The right-infinite fixed point `φ^ω(a) : ℕ → α` of a morphism `φ` prolongable on `a`. -/
@[expose] noncomputable def fixedPoint {φ : WordMorphism α} {a : α} (ha : φ.IsProlongable a)
    (n : ℕ) : α :=
  (φ.iterWord a (Nat.find (ha.2 n)))[n]'(Nat.find_spec (ha.2 n))
theorem fixedPoint_def {φ : WordMorphism α} {a : α} (ha : φ.IsProlongable a) (n : ℕ) :
    φ.fixedPoint ha n = (φ.iterWord a (Nat.find (ha.2 n)))[n]'(Nat.find_spec (ha.2 n)) := rfl
/-- Every in-bounds entry of `φ.iterWord a k` agrees with `φ.fixedPoint ha`. -/
theorem getElem_iterWord_eq_fixedPoint {φ : WordMorphism α} {a : α}
    (ha : φ.IsProlongable a) (k : ℕ) {i : ℕ} (hi : i < (φ.iterWord a k).length) :
    (φ.iterWord a k)[i] = φ.fixedPoint ha i :=
  ((ha.iterWord_isPrefix_of_le (Nat.find_min' (ha.2 i) hi)).getElem (Nat.find_spec (ha.2 i))).symm
@[simp, grind =] theorem fixedPoint_zero {φ : WordMorphism α} {a : α} (ha : φ.IsProlongable a) :
    φ.fixedPoint ha 0 = a := by
  rw [← getElem_iterWord_eq_fixedPoint ha 0 (by simp)]; simp
/-- The prefix of `φ.fixedPoint ha` of length `(φ.iterWord a k).length` is `φ.iterWord a k`. -/
theorem infPrefix_fixedPoint_iterWord {φ : WordMorphism α} {a : α}
    (ha : φ.IsProlongable a) (k : ℕ) :
    List.infPrefix (φ.fixedPoint ha) (φ.iterWord a k).length = φ.iterWord a k :=
  List.ext_getElem (by simp) fun i _ hi₂ ↦ by
    rw [List.getElem_infPrefix, getElem_iterWord_eq_fixedPoint ha k hi₂]
/-- Unique characterization of `φ.fixedPoint ha` by agreement with all iterated words `φ^k(a)`. -/
theorem eq_fixedPoint_iff {φ : WordMorphism α} {a : α} (ha : φ.IsProlongable a) {w : ℕ → α} :
    w = φ.fixedPoint ha ↔
      ∀ k : ℕ, List.infPrefix w (φ.iterWord a k).length = φ.iterWord a k := by
  refine ⟨fun h k ↦ h ▸ infPrefix_fixedPoint_iterWord ha k, fun hw ↦ funext fun n ↦ ?_⟩
  obtain ⟨k, hk⟩ := ha.2 n
  have hget := congrArg (·[n]?) (hw k)
  simp only [List.getElem?_infPrefix, hk, ↓reduceIte, List.getElem?_eq_getElem hk,
    getElem_iterWord_eq_fixedPoint ha k hk] at hget
  exact Option.some.inj hget
/-- Compatibility of `WordMorphism.fixedPoint` with alphabet equivalences. -/
theorem fixedPoint_reindex (e : α ≃ β) {φ : WordMorphism α} {a : α} (ha : φ.IsProlongable a) :
    (φ.reindex e).fixedPoint (ha.reindex e) = e ∘ φ.fixedPoint ha :=
  ((eq_fixedPoint_iff _).2 fun k ↦ by
    rw [iterWord_reindex, List.length_map, List.infPrefix_comp, infPrefix_fixedPoint_iterWord]).symm
/-- Pointwise compatibility of `WordMorphism.fixedPoint` with alphabet equivalences. -/
theorem fixedPoint_reindex_apply (e : α ≃ β) {φ : WordMorphism α} {a : α}
    (ha : φ.IsProlongable a) (n : ℕ) :
    (φ.reindex e).fixedPoint (ha.reindex e) n = e (φ.fixedPoint ha n) :=
  congrFun (fixedPoint_reindex e ha) n

private lemma mem_oneSidedWordFactors_iff_isFactorOfInf {w : ℕ → α} {u : List α} :
    u ∈ InfiniteWord.oneSidedWordFactors w ↔ List.IsFactorOfInf u w := by
  rw [InfiniteWord.mem_oneSidedWordFactors_iff, List.isFactorOfInf_iff]
  exact exists_congr fun _ ↦ by rw [InfiniteWord.infSlice_def, List.infSlice_eq_ofFn]

/-- A finite word `u` is a factor of `φ.fixedPoint ha` if and only if `u` is an infix of some
iterated word `φ.iterWord a k`. -/
theorem mem_oneSidedWordFactors_fixedPoint_iff {φ : WordMorphism α} {a : α}
    (ha : φ.IsProlongable a) {u : List α} :
    u ∈ InfiniteWord.oneSidedWordFactors (φ.fixedPoint ha) ↔ ∃ k : ℕ, u <:+: φ.iterWord a k := by
  rw [mem_oneSidedWordFactors_iff_isFactorOfInf, List.isFactorOfInf_iff_exists_infix_infPrefix]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨(φ.iterWord a k).length, ?_⟩⟩
  · obtain ⟨k, hk⟩ := ha.2 n
    exact ⟨k, infPrefix_fixedPoint_iterWord ha k ▸
      hn.trans (List.infPrefix_prefix_of_le hk.le).isInfix⟩
  · rwa [infPrefix_fixedPoint_iterWord]

end Basic

section EndEquiv

variable {α : Type u}

/-- Lift `φ : WordMorphism α` to a free-monoid endomorphism `Monoid.End (FreeMonoid α)`. -/
@[expose] def toEnd (φ : WordMorphism α) : Monoid.End (FreeMonoid α) :=
  FreeMonoid.lift fun a ↦ FreeMonoid.ofList (φ.mapLetter a)
theorem toEnd_def (φ : WordMorphism α) :
    φ.toEnd = FreeMonoid.lift fun a ↦ FreeMonoid.ofList (φ.mapLetter a) := rfl
@[simp, grind =] theorem toEnd_of (φ : WordMorphism α) (a : α) :
    φ.toEnd (.of a) = FreeMonoid.ofList (φ.mapLetter a) := rfl
@[simp, grind =] theorem toList_toEnd_ofList (φ : WordMorphism α) (w : List α) :
    (φ.toEnd (FreeMonoid.ofList w)).toList = φ.expand w := by
  induction w with
  | nil => simp
  | cons _ _ ih => rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.toList_mul, toEnd_of,
      FreeMonoid.toList_ofList, expand_cons, ih]
@[simp, grind =] theorem toEnd_id : (WordMorphism.id : WordMorphism α).toEnd = 1 :=
  FreeMonoid.hom_eq (f := (WordMorphism.id.toEnd : FreeMonoid α →* _))
    (g := ((1 : Monoid.End (FreeMonoid α)) : FreeMonoid α →* _)) fun _ ↦ rfl
@[simp, grind =] theorem toEnd_comp (ψ φ : WordMorphism α) :
    (ψ.comp φ).toEnd = ψ.toEnd * φ.toEnd :=
  FreeMonoid.hom_eq (f := ((ψ.comp φ).toEnd : FreeMonoid α →* _))
    (g := ((ψ.toEnd * φ.toEnd : Monoid.End (FreeMonoid α)) : FreeMonoid α →* _)) fun a ↦
    FreeMonoid.ext (by
      change ((ψ.comp φ).toEnd (.of a)).toList = (ψ.toEnd (φ.toEnd (.of a))).toList
      rw [toEnd_of, FreeMonoid.toList_ofList, comp_mapLetter,
        ← FreeMonoid.ofList_toList (φ.toEnd (.of a)), toList_toEnd_ofList, toEnd_of,
        FreeMonoid.toList_ofList])
@[simp, grind =] theorem toEnd_pow (φ : WordMorphism α) (k : ℕ) :
    (φ.pow k).toEnd = φ.toEnd ^ k := by
  induction k with | zero => simp [pow_zero] | succ _ ih => rw [pow_succ, pow_succ', toEnd_comp, ih]
theorem toList_toEnd_pow_of (φ : WordMorphism α) (a : α) (k : ℕ) :
    ((φ.toEnd ^ k) (.of a)).toList = φ.iterWord a k := by
  rw [← toEnd_pow, iterWord_def, ← FreeMonoid.ofList_singleton, toList_toEnd_ofList]

/-- View a free-monoid endomorphism `σ : Monoid.End (FreeMonoid α)` as a `WordMorphism α`. -/
@[expose] def ofEnd (σ : Monoid.End (FreeMonoid α)) : WordMorphism α :=
  ⟨fun a ↦ (σ (.of a)).toList⟩
theorem ofEnd_def (σ : Monoid.End (FreeMonoid α)) :
    ofEnd σ = ⟨fun a ↦ (σ (.of a)).toList⟩ := rfl
@[simp, grind =] theorem ofEnd_mapLetter (σ : Monoid.End (FreeMonoid α)) (a : α) :
    (ofEnd σ).mapLetter a = (σ (.of a)).toList := rfl
@[simp, grind =] theorem ofEnd_toEnd (φ : WordMorphism α) : ofEnd φ.toEnd = φ := by ext a; simp
@[simp, grind =] theorem toEnd_ofEnd (σ : Monoid.End (FreeMonoid α)) : (ofEnd σ).toEnd = σ :=
  FreeMonoid.hom_eq (f := ((ofEnd σ).toEnd : FreeMonoid α →* _)) (g := σ) fun a ↦
    FreeMonoid.ofList_toList (σ (.of a))
@[simp, grind =] theorem expand_ofEnd (σ : Monoid.End (FreeMonoid α)) (w : List α) :
    (ofEnd σ).expand w = (σ (FreeMonoid.ofList w)).toList := by
  simpa using (toList_toEnd_ofList (ofEnd σ) w).symm
@[simp, grind =] theorem iterWord_ofEnd (σ : Monoid.End (FreeMonoid α)) (a : α) (k : ℕ) :
    (ofEnd σ).iterWord a k = ((σ ^ k) (.of a)).toList := by
  simpa using (toList_toEnd_pow_of (ofEnd σ) a k).symm
/-- Equivalence between `WordMorphism α` and `Monoid.End (FreeMonoid α)`. -/
@[expose] def endEquiv : WordMorphism α ≃ Monoid.End (FreeMonoid α) :=
  ⟨toEnd, ofEnd, ofEnd_toEnd, toEnd_ofEnd⟩

end EndEquiv

section Bridges

/-- View a `k`-uniform morphism `ψ : TauCeti.UniformMorphism k α` as a general `WordMorphism α`. -/
@[expose] def ofUniformMorphism {k : ℕ} {α : Type u} (ψ : TauCeti.UniformMorphism k α) :
    WordMorphism α :=
  ⟨ψ.wordBlock⟩
theorem ofUniformMorphism_def {k : ℕ} {α : Type u} (ψ : TauCeti.UniformMorphism k α) :
    ofUniformMorphism ψ = ⟨ψ.wordBlock⟩ := rfl
@[simp, grind =] theorem ofUniformMorphism_mapLetter {k : ℕ} {α : Type u}
    (ψ : TauCeti.UniformMorphism k α) (a : α) :
    (ofUniformMorphism ψ).mapLetter a = ψ.wordBlock a := rfl
@[simp, grind =] theorem expand_ofUniformMorphism {k : ℕ} {α : Type u}
    (ψ : TauCeti.UniformMorphism k α) (w : List α) :
    (ofUniformMorphism ψ).expand w = ψ.expandWord w := by
  rw [expand_def, TauCeti.UniformMorphism.expandWord_def, ofUniformMorphism_def]
@[simp, grind =] theorem iterWord_ofUniformMorphism {k : ℕ} {α : Type u}
    (ψ : TauCeti.UniformMorphism k α) (a₀ : α) (m : ℕ) :
    (ofUniformMorphism ψ).iterWord a₀ m = ψ.iterWord a₀ m := by
  rw [iterWord_def, expand_pow, funext (expand_ofUniformMorphism ψ),
    TauCeti.UniformMorphism.iterWord_def]
/-- For `2 ≤ k`, any `k`-uniform morphism prolongable at `a₀` is prolongable as a general
`WordMorphism`. -/
theorem isProlongable_ofUniformMorphism {k : ℕ} [NeZero k] {α : Type u}
    {ψ : TauCeti.UniformMorphism k α} {a₀ : α} (hk : 2 ≤ k) (hψ : ψ.IsProlongable a₀) :
    (ofUniformMorphism ψ).IsProlongable a₀ := by
  refine ⟨?_, fun n ↦ ⟨n + 1, ?_⟩⟩
  · have htake : (ψ.wordBlock a₀).take 1 = [a₀] :=
      List.ext_getElem (by rw [List.length_take, ψ.length_wordBlock]; simp; omega) fun i hi _ ↦ by
        obtain rfl : i = 0 := by rw [List.length_take, ψ.length_wordBlock] at hi; omega
        rw [List.getElem_take, ψ.getElem_wordBlock, List.getElem_singleton]; exact hψ.block_zero
    rw [ofUniformMorphism_mapLetter, ← htake]; exact List.take_prefix 1 (ψ.wordBlock a₀)
  · rw [iterWord_ofUniformMorphism, ψ.length_iterWord]
    exact (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) Nat.lt_two_pow_self.le).trans_le
      (Nat.pow_le_pow_left hk (n + 1))
/-- For `2 ≤ k`, the general morphic fixed point of `ofUniformMorphism ψ` coincides with
`ψ.fixedPoint a₀`. -/
theorem fixedPoint_ofUniformMorphism {k : ℕ} [NeZero k] {α : Type u}
    {ψ : TauCeti.UniformMorphism k α} {a₀ : α} (hk : 2 ≤ k) (hψ : ψ.IsProlongable a₀) :
    (ofUniformMorphism ψ).fixedPoint (isProlongable_ofUniformMorphism hk hψ) = ψ.fixedPoint a₀ :=
  ((eq_fixedPoint_iff _).2 fun m ↦ by
    rw [iterWord_ofUniformMorphism, ψ.length_iterWord, List.infPrefix_def,
      hψ.iterWord_eq_map_range hk m]).symm

/-- The binary Fibonacci morphism `false ↦ [false, true]`, `true ↦ [false]` as a `WordMorphism`. -/
@[expose] def fibonacci : WordMorphism Bool := ⟨fun b ↦ if b then [false] else [false, true]⟩
theorem fibonacci_def : fibonacci = ⟨fun b : Bool ↦ if b then [false] else [false, true]⟩ := rfl
@[simp, grind =] theorem fibonacci_mapLetter (b : Bool) :
    fibonacci.mapLetter b = if b then [false] else [false, true] := rfl
@[simp, grind =] theorem expand_fibonacci (ω : List Bool) :
    fibonacci.expand ω = List.fibonacciSubst ω := by
  rw [expand_def, List.fibonacciSubst_def, fibonacci_def]
@[simp, grind =] theorem iterWord_fibonacci (k : ℕ) :
    fibonacci.iterWord false k = List.fibonacciWordIter k := by
  induction k with
  | zero => rw [iterWord_zero, List.fibonacciWordIter_zero]
  | succ k ih => rw [iterWord_succ, ih, expand_fibonacci, List.fibonacciWordIter_succ]
private lemma lt_fib_add_two_aux (n : ℕ) : n < Nat.fib (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hlt : Nat.fib (n + 2) < Nat.fib (n + 1 + 2) :=
      Nat.fib_add_two_strictMono (Nat.lt_succ_self n)
    omega
/-- The Fibonacci word morphism is prolongable on `false`. -/
theorem isProlongable_fibonacci : fibonacci.IsProlongable false :=
  ⟨⟨[true], rfl⟩, fun n ↦ ⟨n, by
    rw [iterWord_fibonacci, List.length_fibonacciWordIter]; exact lt_fib_add_two_aux n⟩⟩
/-- The prolongable fixed point of `WordMorphism.fibonacci` at `false` is `List.fibonacciWord`. -/
theorem fixedPoint_fibonacci :
    fibonacci.fixedPoint isProlongable_fibonacci = List.fibonacciWord :=
  ((eq_fixedPoint_iff _).2 fun k ↦ by
    rw [iterWord_fibonacci, List.length_fibonacciWordIter, List.infPrefix_eq_ofFn,
      List.ofFn_fibonacciWord_eq_iter]).symm

end Bridges

end WordMorphism

/-! ### 2. Pure Morphic and Morphic Infinite Words -/

namespace InfiniteWord

section MorphicDefs

/-- A right-infinite word `w : ℕ → α` is pure morphic if `α` is finite and `w` is the fixed point
of a prolongable word morphism on `α` (Allouche–Shallit 2003). -/
@[expose] def IsPureMorphic {α : Type*} (w : ℕ → α) : Prop :=
  Finite α ∧ ∃ (φ : WordMorphism α) (a : α) (ha : φ.IsProlongable a), w = φ.fixedPoint ha
theorem isPureMorphic_def {α : Type*} (w : ℕ → α) : IsPureMorphic w =
    (Finite α ∧ ∃ (φ : WordMorphism α) (a : α) (ha : φ.IsProlongable a), w = φ.fixedPoint ha) :=
  rfl
@[simp, grind =] theorem isPureMorphic_iff {α : Type*} {w : ℕ → α} : IsPureMorphic w ↔
    Finite α ∧ ∃ (φ : WordMorphism α) (a : α) (ha : φ.IsProlongable a), w = φ.fixedPoint ha :=
  Iff.rfl

/-- A right-infinite word `w : ℕ → Δ` is morphic if it is the image under a letter-to-letter
coding `τ : σ → Δ` of the fixed point of a prolongable word morphism over a finite alphabet `σ`
(Allouche–Shallit 2003). -/
@[expose] def IsMorphic {Δ : Type*} (w : ℕ → Δ) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (φ : WordMorphism σ) (a : σ) (ha : φ.IsProlongable a)
    (τ : σ → Δ), w = τ ∘ φ.fixedPoint ha
theorem isMorphic_def {Δ : Type*} (w : ℕ → Δ) : IsMorphic w =
    ∃ (σ : Type) (_ : Finite σ) (φ : WordMorphism σ) (a : σ) (ha : φ.IsProlongable a)
      (τ : σ → Δ), w = τ ∘ φ.fixedPoint ha := rfl
@[simp, grind =] theorem isMorphic_iff {Δ : Type*} {w : ℕ → Δ} : IsMorphic w ↔
    ∃ (σ : Type) (_ : Finite σ) (φ : WordMorphism σ) (a : σ) (ha : φ.IsProlongable a)
      (τ : σ → Δ), w = τ ∘ φ.fixedPoint ha := Iff.rfl

/-- Universe-polymorphic constructor for `IsMorphic`: any coding `τ ∘ φ.fixedPoint ha` over an
arbitrary `Finite` alphabet `σ : Type*` is morphic via canonical reindexing to `Fin m : Type`. -/
theorem IsMorphic.of_finite {σ : Type*} {Δ : Type*} [Finite σ] (φ : WordMorphism σ)
    {a : σ} (ha : φ.IsProlongable a) (τ : σ → Δ) : IsMorphic (τ ∘ φ.fixedPoint ha) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  refine ⟨Fin m, inferInstance, φ.reindex e, e a, ha.reindex e, τ ∘ e.symm, funext fun n ↦ ?_⟩
  simp only [Function.comp_apply]
  rw [WordMorphism.fixedPoint_reindex_apply, Equiv.symm_apply_apply]
/-- Every pure morphic infinite word is morphic. -/
theorem IsPureMorphic.isMorphic {α : Type*} {w : ℕ → α} (hw : IsPureMorphic w) : IsMorphic w := by
  obtain ⟨_, φ, a, ha, rfl⟩ := hw; exact IsMorphic.of_finite φ ha _root_.id
/-- Morphic infinite words are closed under post-composition by any map `f : Δ → Δ'`. -/
theorem IsMorphic.comp {Δ Δ' : Type*} (f : Δ → Δ') {w : ℕ → Δ} (hw : IsMorphic w) :
    IsMorphic (f ∘ w) := by
  obtain ⟨σ, hfin, φ, a, ha, τ, rfl⟩ := hw; exact ⟨σ, hfin, φ, a, ha, f ∘ τ, rfl⟩

/-- Every constant right-infinite word over a finite alphabet is pure morphic. -/
theorem isPureMorphic_const {α : Type*} [Finite α] (c : α) : IsPureMorphic (fun _ : ℕ ↦ c) := by
  let φ : WordMorphism α := ⟨fun x ↦ [x, x]⟩
  have hexp : ∀ m : ℕ, φ.expand (List.replicate m c) = List.replicate (2 * m) c := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, WordMorphism.expand_cons, φ, ih]
      rw [Nat.mul_succ, add_comm (2 * m) 2, List.replicate_add]; rfl
  have hiter : ∀ k : ℕ, φ.iterWord c k = List.replicate (2 ^ k) c := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [WordMorphism.iterWord_succ, ih, hexp, pow_succ']
  have hprol : φ.IsProlongable c :=
    ⟨⟨[c], rfl⟩, fun n ↦ ⟨n, by rw [hiter, List.length_replicate]; exact Nat.lt_two_pow_self⟩⟩
  refine ⟨‹Finite α›, φ, c, hprol, (WordMorphism.eq_fixedPoint_iff hprol).2 fun k ↦ ?_⟩
  refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  rw [List.getElem_infPrefix]; simp only [hiter] at hi₂ ⊢; rw [List.getElem_replicate]
/-- Every constant right-infinite word `fun _ : ℕ ↦ c` over any alphabet `Δ` is morphic. -/
theorem isMorphic_const {Δ : Type*} (c : Δ) : IsMorphic (fun _ : ℕ ↦ c) :=
  (isPureMorphic_const ()).isMorphic.comp (fun _ : Unit ↦ c)
/-- The infinite Fibonacci word `List.fibonacciWord` is pure morphic. -/
theorem isPureMorphic_fibonacciWord : IsPureMorphic List.fibonacciWord :=
  ⟨inferInstance, WordMorphism.fibonacci, false, WordMorphism.isProlongable_fibonacci,
    WordMorphism.fixedPoint_fibonacci.symm⟩
/-- The infinite Fibonacci word `List.fibonacciWord` is morphic. -/
theorem isMorphic_fibonacciWord : IsMorphic List.fibonacciWord :=
  isPureMorphic_fibonacciWord.isMorphic
/-- For `2 ≤ k`, the fixed point of a prolongable `k`-uniform morphism over a finite alphabet is
pure morphic. -/
theorem IsPureMorphic.of_uniformMorphism {k : ℕ} [NeZero k] {α : Type*} [Finite α]
    {ψ : TauCeti.UniformMorphism k α} {a₀ : α} (hk : 2 ≤ k) (hψ : ψ.IsProlongable a₀) :
    IsPureMorphic (ψ.fixedPoint a₀) :=
  ⟨‹Finite α›, WordMorphism.ofUniformMorphism ψ, a₀,
    WordMorphism.isProlongable_ofUniformMorphism hk hψ,
    (WordMorphism.fixedPoint_ofUniformMorphism hk hψ).symm⟩
/-- For `2 ≤ k`, any letter-to-letter coding of the fixed point of a prolongable `k`-uniform
morphism over a finite alphabet is morphic. -/
theorem IsMorphic.of_uniformMorphism {k : ℕ} [NeZero k] {α : Type*} {Δ : Type*} [Finite α]
    {ψ : TauCeti.UniformMorphism k α} {a₀ : α} (τ : α → Δ) (hk : 2 ≤ k)
    (hψ : ψ.IsProlongable a₀) : IsMorphic (τ ∘ ψ.fixedPoint a₀) :=
  (IsPureMorphic.of_uniformMorphism hk hψ).isMorphic.comp τ
/-- Every `k`-automatic sequence (`2 ≤ k`) is morphic (via Cobham's uniform-morphism theorem). -/
theorem IsMorphic.of_isAutomatic {k : ℕ} [NeZero k] {Δ : Type*} {w : ℕ → Δ}
    (hk : 2 ≤ k) (hw : TauCeti.IsAutomatic k w) : IsMorphic w := by
  obtain ⟨α, hfin, ψ, a₀, τ, hψ, heq⟩ := hw.exists_uniformMorphism hk
  have : Finite α := Fintype.finite hfin
  exact (funext heq) ▸ IsMorphic.of_uniformMorphism τ hk hψ

end MorphicDefs

/-! ### 3. Ehrenfeucht–Lee–Rozenberg Subword Complexity Theorem -/

section EhrenfeuchtLeeRozenberg

private lemma infSlice_comp_map {α β : Type*} (τ : α → β) (w : ℕ → α) (i n : ℕ) :
    infSlice (τ ∘ w) i n = (infSlice w i n).map τ :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [List.getElem_map, getElem_infSlice, Function.comp_apply]

private lemma oneSidedComplexity_comp_le {α β : Type*} [Finite α] (τ : α → β) (w : ℕ → α)
    (n : ℕ) : oneSidedComplexity (τ ∘ w) n ≤ oneSidedComplexity w n := by
  have hlang : oneSidedLanguageOfLength (τ ∘ w) n = List.map τ '' oneSidedLanguageOfLength w n := by
    ext u; simp only [mem_oneSidedLanguageOfLength_iff, Set.mem_image, infSlice_comp_map]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨infSlice w i n, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
  rw [oneSidedComplexity_def, oneSidedComplexity_def, hlang]
  exact Set.ncard_image_le (oneSidedLanguageOfLength_finite w n)

private lemma length_expand_le_mul_of_forall_le {α : Type*} (ψ : WordMorphism α) (w : List α)
    (M : ℕ) (h : ∀ d ∈ w, (ψ.mapLetter d).length ≤ M) : (ψ.expand w).length ≤ M * w.length := by
  induction w with
  | nil => simp
  | cons d u ih =>
    have hd := h d List.mem_cons_self
    have hu := ih (fun x hx ↦ h x (List.mem_cons_of_mem d hx))
    simp only [WordMorphism.expand_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega

private lemma expand_eq_nil_iff {α : Type*} {ψ : WordMorphism α} {w : List α} :
    ψ.expand w = [] ↔ ∀ x ∈ w, ψ.mapLetter x = [] := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

private lemma length_le_length_expand_of_ne_nil {α : Type*} {η : WordMorphism α}
    (hη : ∀ x : α, η.mapLetter x ≠ []) (w : List α) : w.length ≤ (η.expand w).length := by
  induction w with
  | nil => simp
  | cons x u ih =>
    have := List.length_pos_of_ne_nil (hη x)
    simp only [WordMorphism.expand_cons, List.length_append, List.length_cons]; omega

private lemma expand_ne_nil_of_ne_nil {α : Type*} {η : WordMorphism α}
    (hη : ∀ x : α, η.mapLetter x ≠ []) {w : List α} (hw : w ≠ []) : η.expand w ≠ [] := by
  cases w with | nil => contradiction | cons x _ => simp [hη x]

private lemma pow_mapLetter_ne_nil {α : Type*} {η : WordMorphism α}
    (hη : ∀ x : α, η.mapLetter x ≠ []) (k : ℕ) (x : α) : (η.pow k).mapLetter x ≠ [] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [WordMorphism.pow_succ, WordMorphism.comp_mapLetter]; exact expand_ne_nil_of_ne_nil hη ih

private def firstLetter {α : Type*} {η : WordMorphism α} (hη : ∀ x : α, η.mapLetter x ≠ [])
    (x : α) : α := (η.mapLetter x).head (hη x)

private lemma firstLetter_pow {α : Type*} {η : WordMorphism α}
    (hη : ∀ x : α, η.mapLetter x ≠ []) (k : ℕ) (x : α) :
    firstLetter (pow_mapLetter_ne_nil hη k) x = (firstLetter hη)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    cases h : (η.pow k).mapLetter x with
    | nil => exact absurd h (pow_mapLetter_ne_nil hη k x)
    | cons y rest =>
      simp only [firstLetter, WordMorphism.pow_succ, WordMorphism.comp_mapLetter, h,
        WordMorphism.expand_cons, List.head_cons]
      exact List.head_append_of_ne_nil (hη y)

private lemma iterate_idempotent_of_card_le {β : Type*} [Fintype β] {s : ℕ}
    (hcard : Fintype.card β ≤ s) (f : β → β) (x : β) :
    f^[s * s.factorial] (f^[s * s.factorial] x) = f^[s * s.factorial] x := by
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (s + 1) ↦ f^[k.val] x) (by simp; omega)
  have hwlog : ∃ a d : ℕ, a ≤ s ∧ 1 ≤ d ∧ d ≤ s ∧ f^[a + d] x = f^[a] x := by
    have hi := i.isLt; have hj := j.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hji
    · exact ⟨i.val, j.val - i.val, by omega, by omega, by omega,
        by rw [Nat.add_sub_of_le hij.le]; exact heq.symm⟩
    · exact ⟨j.val, i.val - j.val, by omega, by omega, by omega,
        by rw [Nat.add_sub_of_le hji.le]; exact heq⟩
  obtain ⟨a, d, has, hd1, hds, hloop⟩ := hwlog
  have hmul : ∀ m : ℕ, f^[a + m * d] x = f^[a] x := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm (a + m * d) d,
        Function.iterate_add_apply, ih, ← Function.iterate_add_apply, Nat.add_comm d a, hloop]
  have haP : a ≤ s * s.factorial := has.trans (Nat.le_mul_of_pos_right s (Nat.factorial_pos s))
  obtain ⟨m, hm⟩ : d ∣ s * s.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hd1 hds) s
  have hsum : s * s.factorial + s * s.factorial = (s * s.factorial - a) + (a + m * d) := by
    rw [Nat.mul_comm m d, ← hm]; omega
  rw [← Function.iterate_add_apply, hsum, Function.iterate_add_apply, hmul m,
    ← Function.iterate_add_apply, Nat.sub_add_cancel haP]

private lemma take_expand_eq_of_forall_ne_nil {α : Type*} (ψ : WordMorphism α) (l : List α)
    (hl : ∀ c ∈ l, ψ.mapLetter c ≠ []) (m : ℕ) :
    (ψ.expand l).take m = (ψ.expand (l.take m)).take m := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp
    | cons c u =>
      have hc := List.length_pos_of_ne_nil (hl c List.mem_cons_self)
      have hu : ∀ d ∈ u, ψ.mapLetter d ≠ [] := fun d hd ↦ hl d (List.mem_cons_of_mem c hd)
      simp only [List.take_succ_cons, WordMorphism.expand_cons]
      by_cases hle : m + 1 ≤ (ψ.mapLetter c).length
      · rw [List.take_append_of_le_length hle, List.take_append_of_le_length hle]
      · rw [List.take_append, List.take_append]; congr 1
        have hsub : m + 1 - (ψ.mapLetter c).length ≤ m := by omega
        have hmin : ∀ x : List α, (x.take m).take (m + 1 - (ψ.mapLetter c).length) =
            x.take (m + 1 - (ψ.mapLetter c).length) := fun x ↦ by
          rw [List.take_take, Nat.min_eq_left hsub]
        rw [← hmin (ψ.expand u), ih u hu, hmin]

private def tailIter {α : Type*} (η : WordMorphism α) (t : List α) : ℕ → List α → List α
  | 0, v => v
  | r + 1, v => t ++ η.expand (tailIter η t r v)

private lemma expand_pow_cons_eq_tailIter {α : Type*} {η : WordMorphism α} {a₀ : α} {t : List α}
    (ha₀ : η.mapLetter a₀ = a₀ :: t) (r : ℕ) (v : List α) :
    (η.pow r).expand (a₀ :: v) = a₀ :: tailIter η t r v := by
  induction r with
  | zero => simp [WordMorphism.pow_zero, tailIter]
  | succ r ih =>
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp, ih, WordMorphism.expand_cons, ha₀,
      List.cons_append, tailIter]

private lemma tailIter_eq_expand_pow_of_nil {α : Type*} (η : WordMorphism α) (r : ℕ)
    (v : List α) : tailIter η [] r v = (η.pow r).expand v := by
  induction r with
  | zero => simp [WordMorphism.pow_zero, tailIter]
  | succ r ih => rw [tailIter, List.nil_append, ih, ← WordMorphism.expand_comp, ← η.pow_succ]

private lemma take_tailIter_eq_of_ne_nil {α : Type*} {η : WordMorphism α}
    (hη : ∀ x : α, η.mapLetter x ≠ []) {t : List α} (ht : t ≠ []) (v : List α) :
    ∀ k r : ℕ, k ≤ r → (tailIter η t r v).take k = (tailIter η t k v).take k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hkr
    cases k with
    | zero => simp
    | succ k' =>
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simp only [tailIter]
      by_cases hle : k' + 1 ≤ t.length
      · rw [List.take_append_of_le_length hle, List.take_append_of_le_length hle]
      · rw [List.take_append, List.take_append]; congr 1
        have htpos := List.length_pos_of_ne_nil ht
        have hjk : k' + 1 - t.length < k' + 1 := by omega
        have hj := (ih _ hjk r' (by omega)).trans (ih _ hjk k' (by omega)).symm
        rw [take_expand_eq_of_forall_ne_nil η (tailIter η t r' v) (fun x _ ↦ hη x),
          take_expand_eq_of_forall_ne_nil η (tailIter η t k' v) (fun x _ ↦ hη x), hj]

private lemma take_expand_pow_eq_of_idempotent_firstLetter {α : Type*} {η : WordMorphism α}
    (hη : ∀ x : α, η.mapLetter x ≠ [])
    (hidem : ∀ x : α, firstLetter hη (firstLetter hη x) = firstLetter hη x) :
    ∀ (m : ℕ) (w : List α) {q : ℕ}, m ≤ q →
      ((η.pow q).expand w).take m = ((η.pow m).expand w).take m := by
  intro m
  induction m with
  | zero => intro _ _ _; simp
  | succ m ih =>
    intro w q hmq
    cases w with
    | nil => simp
    | cons x u =>
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      let a₀ := firstLetter hη x
      let v := (η.mapLetter x).tail ++ η.expand u
      have hw₁ : η.expand (x :: u) = a₀ :: v := by
        rw [WordMorphism.expand_cons, ← List.cons_append]
        exact congrArg (· ++ _) (List.cons_head_tail (hη x)).symm
      let t := (η.mapLetter a₀).tail
      have ha₀ : η.mapLetter a₀ = a₀ :: t := by
        have hhead : (η.mapLetter a₀).head (hη a₀) = a₀ := hidem x
        conv_lhs => rw [← List.cons_head_tail (hη a₀), hhead]
      have hpow : ∀ k : ℕ, (η.pow (k + 1)).expand (x :: u) = a₀ :: tailIter η t k v := fun k ↦ by
        rw [WordMorphism.pow_add, WordMorphism.pow_one, WordMorphism.expand_comp, hw₁,
          expand_pow_cons_eq_tailIter ha₀]
      rw [hpow r, hpow m, List.take_succ_cons, List.take_succ_cons]; congr 1
      by_cases ht : t = []
      · rw [ht, tailIter_eq_expand_pow_of_nil, tailIter_eq_expand_pow_of_nil]
        exact ih v (by omega)
      · exact take_tailIter_eq_of_ne_nil hη ht v m r (by omega)

private lemma prefix_flatMap_split {α β : Type*} (f : α → List β) {w : List α} {u : List β}
    (hu : u ≠ []) (hpref : u <+: w.flatMap f) :
    ∃ (v_mid v₂ : List α) (d₂ : α) (u_suff : List β),
      w = v_mid ++ [d₂] ++ v₂ ∧ u = v_mid.flatMap f ++ u_suff ∧
        u_suff ≠ [] ∧ u_suff <+: f d₂ := by
  induction w generalizing u with
  | nil => rw [List.flatMap_nil, List.prefix_nil] at hpref; exact absurd hpref hu
  | cons b w' ih =>
    rw [List.flatMap_cons] at hpref; rcases hpref with ⟨q, hq⟩
    by_cases hle : u.length ≤ (f b).length
    · have htake := congrArg (List.take u.length) hq
      rw [List.take_left, List.take_append_of_le_length hle] at htake
      exact ⟨[], w', b, u, rfl, rfl, hu, htake ▸ List.take_prefix u.length (f b)⟩
    · have hlt : (f b).length < u.length := Nat.lt_of_not_ge hle
      let u' := u.drop (f b).length
      have hu_eq : u = f b ++ u' := by
        have h := congrArg (List.take (f b).length) hq
        rw [List.take_append_of_le_length hlt.le, List.take_left] at h
        conv_lhs => rw [← List.take_append_drop (f b).length u, h]
      rw [hu_eq, List.append_assoc] at hq
      obtain ⟨v_mid', v₂, d₂, u_suff, hw', hu', hs_ne, hs_pref⟩ :=
        ih (List.ne_nil_of_length_pos (by simp [u']; omega)) ⟨q, List.append_cancel_left hq⟩
      exact ⟨b :: v_mid', v₂, d₂, u_suff, by simp [hw'],
        by rw [hu_eq, hu', List.flatMap_cons, List.append_assoc], hs_ne, hs_pref⟩

private lemma infix_flatMap_split {α β : Type*} (f : α → List β) {v : List α} {u : List β}
    (hu : u ≠ []) (hinf : u <:+: v.flatMap f) (hno : ∀ d ∈ v, ¬ u <:+: f d) :
    ∃ (v₁ v_mid v₂ : List α) (d₁ d₂ : α) (u_pref u_suff : List β),
      v = v₁ ++ [d₁] ++ v_mid ++ [d₂] ++ v₂ ∧ u = u_pref ++ v_mid.flatMap f ++ u_suff ∧
        u_pref ≠ [] ∧ u_pref <:+ f d₁ ∧ u_suff ≠ [] ∧ u_suff <+: f d₂ := by
  induction v with
  | nil => rw [List.flatMap_nil, List.infix_nil] at hinf; exact absurd hinf hu
  | cons a w ih =>
    rw [List.flatMap_cons] at hinf; rcases hinf with ⟨p, q, hpq⟩
    by_cases hp : (f a).length ≤ p.length
    · have hp_eq : p = f a ++ p.drop (f a).length := by
        have h := congrArg (List.take (f a).length) hpq
        rw [List.append_assoc, List.take_append_of_le_length hp, List.take_left] at h
        conv_lhs => rw [← List.take_append_drop (f a).length p, h]
      rw [hp_eq, List.append_assoc, List.append_assoc] at hpq
      obtain ⟨v₁, v_mid, v₂, d₁, d₂, u_pref, u_suff, hw, hu_eq, h1, h2, h3, h4⟩ :=
        ih ⟨p.drop (f a).length, q, by simpa [List.append_assoc] using List.append_cancel_left hpq⟩
          (fun d hd ↦ hno d (List.mem_cons_of_mem a hd))
      exact ⟨a :: v₁, v_mid, v₂, d₁, d₂, u_pref, u_suff, by simp [hw], hu_eq, h1, h2, h3, h4⟩
    · by_cases hpu : (p ++ u).length ≤ (f a).length
      · exfalso
        have htake := congrArg (List.take (p ++ u).length) hpq
        rw [List.take_left, List.take_append_of_le_length hpu] at htake
        exact hno a List.mem_cons_self
          ⟨p, (f a).drop (p ++ u).length, by nth_rw 1 [htake]; exact List.take_append_drop _ _⟩
      · let k₁ := (f a).length - p.length
        have hk₁_lt : k₁ < u.length := by simp [List.length_append] at hpu; omega
        have hu_split : u = u.take k₁ ++ u.drop k₁ := (List.take_append_drop k₁ u).symm
        have hlen_pu₁ : (p ++ u.take k₁).length = (f a).length := by
          rw [List.length_append, List.length_take_of_le hk₁_lt.le]; omega
        have hcomb : (p ++ u.take k₁) ++ (u.drop k₁ ++ q) = f a ++ w.flatMap f := by
          rw [List.append_assoc, ← List.append_assoc (u.take k₁), ← hu_split, ← List.append_assoc]
          exact hpq
        have hu₁_ne : u.take k₁ ≠ [] := List.ne_nil_of_length_pos
          (by rw [List.length_take_of_le hk₁_lt.le]; simp [List.length_append] at hpu; omega)
        obtain ⟨v_mid, v₂, d₂, u_suff, hw, hu₂_eq, hs_ne, hs_pref⟩ :=
          prefix_flatMap_split f (List.ne_nil_of_length_pos (by rw [List.length_drop]; omega))
            ⟨q, (List.append_inj hcomb hlen_pu₁).2⟩
        have hu_out : u = u.take k₁ ++ v_mid.flatMap f ++ u_suff := by
          conv_lhs => rw [hu_split, hu₂_eq, ← List.append_assoc]
        exact ⟨[], v_mid, v₂, a, d₂, u.take k₁, u_suff, by simp [hw], hu_out, hu₁_ne,
          ⟨p, (List.append_inj hcomb hlen_pu₁).1⟩, hs_ne, hs_pref⟩

section FinAlphabet

variable {s : ℕ}

private def maxBlockLen (φ : WordMorphism (Fin s)) : ℕ :=
  1 + Finset.univ.sup fun c : Fin s ↦ (φ.mapLetter c).length

private lemma length_mapLetter_lt_maxBlockLen (φ : WordMorphism (Fin s)) (c : Fin s) :
    (φ.mapLetter c).length < maxBlockLen φ := by
  have := Finset.le_sup (f := fun d : Fin s ↦ (φ.mapLetter d).length) (Finset.mem_univ c)
  dsimp only [maxBlockLen]; omega

private lemma length_expand_pow_le (φ : WordMorphism (Fin s)) (k : ℕ) (w : List (Fin s)) :
    ((φ.pow k).expand w).length ≤ maxBlockLen φ ^ k * w.length := by
  induction k with
  | zero => simp [WordMorphism.pow_zero]
  | succ k ih =>
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp, pow_succ', Nat.mul_assoc]
    exact (length_expand_le_mul_of_forall_le φ _ _ fun c _ ↦
      (length_mapLetter_lt_maxBlockLen φ c).le).trans (Nat.mul_le_mul_left _ ih)

private def mortalAt (φ : WordMorphism (Fin s)) (j : ℕ) : Finset (Fin s) :=
  Finset.univ.filter fun c ↦ (φ.pow j).mapLetter c = []
private lemma mem_mortalAt_iff {φ : WordMorphism (Fin s)} {j : ℕ} {c : Fin s} :
    c ∈ mortalAt φ j ↔ (φ.pow j).mapLetter c = [] := by simp [mortalAt]
private lemma mortalAt_subset_succ (φ : WordMorphism (Fin s)) (j : ℕ) :
    mortalAt φ j ⊆ mortalAt φ (j + 1) := fun c hc ↦ by
  rw [mem_mortalAt_iff] at hc ⊢
  rw [WordMorphism.pow_succ, WordMorphism.comp_mapLetter, hc, WordMorphism.expand_nil]
private lemma mem_mortalAt_succ_iff (φ : WordMorphism (Fin s)) (j : ℕ) (c : Fin s) :
    c ∈ mortalAt φ (j + 1) ↔ ∀ d ∈ φ.mapLetter c, d ∈ mortalAt φ j := by
  rw [mem_mortalAt_iff, φ.mapLetter_pow_succ_right, expand_eq_nil_iff]; simp only [mem_mortalAt_iff]

private lemma mortalAt_eq_of_ge (φ : WordMorphism (Fin s)) {k : ℕ} (hk : s ≤ k) :
    mortalAt φ k = mortalAt φ s := by
  have hex : ∃ j ≤ s, mortalAt φ (j + 1) = mortalAt φ j := by
    by_contra! hne
    have hgrow : ∀ m ≤ s + 1, m ≤ (mortalAt φ m).card := fun m ↦ by
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm; have := ih (by omega)
        have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.2
          ⟨mortalAt_subset_succ φ m, (hne m (by omega)).symm⟩)
        omega
    have := hgrow (s + 1) le_rfl
    have := (Finset.card_le_univ (mortalAt φ (s + 1))).trans_eq (Fintype.card_fin s); omega
  obtain ⟨j, hjs, hj⟩ := hex
  have hadd : ∀ t : ℕ, mortalAt φ (j + t) = mortalAt φ j := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      ext c; rw [show j + (t + 1) = (j + t) + 1 by omega, mem_mortalAt_succ_iff, ih,
        ← mem_mortalAt_succ_iff, hj]
  have hk_eq : mortalAt φ k = mortalAt φ j :=
    (congrArg (mortalAt φ) (Nat.add_sub_of_le (hjs.trans hk))).symm.trans (hadd (k - j))
  have hs_eq : mortalAt φ s = mortalAt φ j :=
    (congrArg (mortalAt φ) (Nat.add_sub_of_le hjs)).symm.trans (hadd (s - j))
  exact hk_eq.trans hs_eq.symm

private abbrev NonMortal (φ : WordMorphism (Fin s)) : Type := { c : Fin s // c ∉ mortalAt φ s }

private def nmProj (φ : WordMorphism (Fin s)) : List (Fin s) → List (NonMortal φ)
  | [] => []
  | c :: u => if hc : c ∈ mortalAt φ s then nmProj φ u else ⟨c, hc⟩ :: nmProj φ u

private lemma nmProj_append (φ : WordMorphism (Fin s)) (u v : List (Fin s)) :
    nmProj φ (u ++ v) = nmProj φ u ++ nmProj φ v := by
  induction u with
  | nil => rfl
  | cons c _ ih => by_cases hc : c ∈ mortalAt φ s <;> simp [nmProj, hc, ih]

private lemma nmProj_eq_nil_iff {φ : WordMorphism (Fin s)} {w : List (Fin s)} :
    nmProj φ w = [] ↔ ∀ c ∈ w, c ∈ mortalAt φ s := by
  induction w with
  | nil => simp [nmProj]
  | cons c _ ih => by_cases hc : c ∈ mortalAt φ s <;> simp [nmProj, hc, ih]

private lemma nmProj_mapLetter_pow_of_mem {φ : WordMorphism (Fin s)} {c : Fin s}
    (hc : c ∈ mortalAt φ s) (k : ℕ) : nmProj φ ((φ.pow k).mapLetter c) = [] := by
  rw [nmProj_eq_nil_iff]; intro d hd
  have hsk : c ∈ mortalAt φ (s + k) := by rwa [mortalAt_eq_of_ge φ (Nat.le_add_right s k)]
  rw [mem_mortalAt_iff, WordMorphism.pow_add, WordMorphism.comp_mapLetter,
    expand_eq_nil_iff] at hsk
  exact mem_mortalAt_iff.2 (hsk d hd)

private def nmMorphism (φ : WordMorphism (Fin s)) : WordMorphism (NonMortal φ) :=
  ⟨fun x ↦ nmProj φ (φ.mapLetter x.val)⟩

private lemma nmMorphism_ne_nil (φ : WordMorphism (Fin s)) (x : NonMortal φ) :
    (nmMorphism φ).mapLetter x ≠ [] := fun h ↦ by
  have h1 : x.val ∈ mortalAt φ (s + 1) :=
      (mem_mortalAt_succ_iff φ s x.val).2 (nmProj_eq_nil_iff.1 h)
  rw [mortalAt_eq_of_ge φ (Nat.le_succ s)] at h1
  exact x.property h1

private lemma nmProj_expand (φ : WordMorphism (Fin s)) (w : List (Fin s)) :
    nmProj φ (φ.expand w) = (nmMorphism φ).expand (nmProj φ w) := by
  induction w with
  | nil => rfl
  | cons c u ih =>
    rw [WordMorphism.expand_cons, nmProj_append, ih]
    by_cases hc : c ∈ mortalAt φ s
    · simp only [nmProj, hc, ↓reduceDIte]
      have h0 := nmProj_mapLetter_pow_of_mem hc 1
      rw [WordMorphism.pow_one] at h0; rw [h0, List.nil_append]
    · simp only [nmProj, hc, ↓reduceDIte, WordMorphism.expand_cons]; rfl

private lemma nmProj_expand_pow (φ : WordMorphism (Fin s)) (k : ℕ) (w : List (Fin s)) :
    nmProj φ ((φ.pow k).expand w) = ((nmMorphism φ).pow k).expand (nmProj φ w) := by
  induction k with
  | zero => simp [WordMorphism.pow_zero]
  | succ k ih =>
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp, nmProj_expand, ih,
      ← WordMorphism.expand_comp, ← WordMorphism.pow_succ]

private def nmCount (φ : WordMorphism (Fin s)) (w : List (Fin s)) : ℕ := (nmProj φ w).length
private lemma nmCount_append (φ : WordMorphism (Fin s)) (u v : List (Fin s)) :
    nmCount φ (u ++ v) = nmCount φ u + nmCount φ v := by simp [nmCount, nmProj_append]
private lemma nmCount_cons_of_notMem {φ : WordMorphism (Fin s)} {c : Fin s}
    (hc : c ∉ mortalAt φ s) (u : List (Fin s)) : nmCount φ (c :: u) = nmCount φ u + 1 := by
  simp [nmCount, nmProj, hc]
private lemma nmCount_le_length (φ : WordMorphism (Fin s)) (w : List (Fin s)) :
    nmCount φ w ≤ w.length := by
  induction w with
  | nil => rfl
  | cons c u ih =>
    by_cases hc : c ∈ mortalAt φ s <;> simp [nmCount, nmProj, hc] at ih ⊢ <;> omega

private lemma nmCount_pow_mono (φ : WordMorphism (Fin s)) (w : List (Fin s))
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    nmCount φ ((φ.pow k₁).expand w) ≤ nmCount φ ((φ.pow k₂).expand w) := by
  rw [show k₂ = (k₂ - k₁) + k₁ by omega, WordMorphism.pow_add, WordMorphism.expand_comp,
    nmCount, nmCount, nmProj_expand_pow φ (k₂ - k₁) ((φ.pow k₁).expand w)]
  exact length_le_length_expand_of_ne_nil (pow_mapLetter_ne_nil (nmMorphism_ne_nil φ) (k₂ - k₁)) _

private lemma nmCount_expand_pow_eq_zero {φ : WordMorphism (Fin s)} {w : List (Fin s)}
    (hw : nmCount φ w = 0) (k : ℕ) : nmCount φ ((φ.pow k).expand w) = 0 := by
  rw [nmCount, nmProj_expand_pow, List.eq_nil_of_length_eq_zero hw, WordMorphism.expand_nil]; rfl

private lemma expand_pow_s_map_nmProj (φ : WordMorphism (Fin s)) (w : List (Fin s)) :
    (φ.pow s).expand ((nmProj φ w).map Subtype.val) = (φ.pow s).expand w := by
  induction w with
  | nil => rfl
  | cons c u ih =>
    by_cases hc : c ∈ mortalAt φ s
    · simp only [nmProj, hc, ↓reduceDIte, ih, WordMorphism.expand_cons,
        mem_mortalAt_iff.1 hc, List.nil_append]
    · simp only [nmProj, hc, ↓reduceDIte, List.map_cons, WordMorphism.expand_cons, ih]

private lemma nmCount_le_length_expand_pow_s (φ : WordMorphism (Fin s)) (w : List (Fin s)) :
    nmCount φ w ≤ ((φ.pow s).expand w).length := by
  rw [nmCount, ← expand_pow_s_map_nmProj]
  induction nmProj φ w with
  | nil => simp
  | cons x y ih =>
    have := List.length_pos_of_ne_nil fun h ↦ x.property (mem_mortalAt_iff.2 h)
    simp only [List.map_cons, WordMorphism.expand_cons, List.length_append, List.length_cons]
    omega

private lemma length_expand_pow_s_le_nmCount (φ : WordMorphism (Fin s)) (w : List (Fin s)) :
    ((φ.pow s).expand w).length ≤ maxBlockLen φ ^ s * nmCount φ w := by
  rw [nmCount, ← expand_pow_s_map_nmProj]
  simpa using length_expand_pow_le φ s ((nmProj φ w).map Subtype.val)

private def IsBoundedLetter (φ : WordMorphism (Fin s)) (c : Fin s) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, ((φ.pow k).mapLetter c).length ≤ B

private lemma isBoundedLetter_iff_nmCount {φ : WordMorphism (Fin s)} {c : Fin s} :
    IsBoundedLetter φ c ↔ ∃ B' : ℕ, ∀ k : ℕ, nmCount φ ((φ.pow k).mapLetter c) ≤ B' := by
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun k ↦ (nmCount_le_length φ _).trans (hB k)⟩,
    fun ⟨B', hB'⟩ ↦ ⟨maxBlockLen φ ^ s * (B' + 1), fun k ↦ ?_⟩⟩
  by_cases hks : k < s
  · have hk : ((φ.pow k).mapLetter c).length ≤ maxBlockLen φ ^ k := by
      simpa using length_expand_pow_le φ k [c]
    exact hk.trans ((Nat.pow_le_pow_right (by simp [maxBlockLen]) hks.le).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos B')))
  · have heq : (φ.pow k).mapLetter c = (φ.pow s).expand ((φ.pow (k - s)).mapLetter c) := by
      rw [← WordMorphism.comp_mapLetter, ← WordMorphism.pow_add,
        Nat.add_sub_of_le (Nat.le_of_not_lt hks)]
    rw [heq]; exact (length_expand_pow_s_le_nmCount φ _).trans
      (Nat.mul_le_mul_left _ ((hB' (k - s)).trans (Nat.le_succ B')))

private noncomputable def boundedCapOf (φ : WordMorphism (Fin s)) (d : Fin s) : ℕ :=
  have := Classical.propDecidable (IsBoundedLetter φ d)
  if h : IsBoundedLetter φ d then h.choose else 0

private lemma length_le_boundedCapOf {φ : WordMorphism (Fin s)} {d : Fin s}
    (hd : IsBoundedLetter φ d) (k : ℕ) : ((φ.pow k).mapLetter d).length ≤ boundedCapOf φ d := by
  classical simp only [boundedCapOf, hd, ↓reduceDIte]; exact hd.choose_spec k

private lemma isBoundedLetter_iff_forall_mem {φ : WordMorphism (Fin s)} {c : Fin s} :
    IsBoundedLetter φ c ↔ ∀ d ∈ φ.mapLetter c, IsBoundedLetter φ d := by
  refine ⟨fun ⟨B, hB⟩ d hd ↦ ⟨B, fun k ↦ ?_⟩, fun hd ↦ ?_⟩
  · rcases List.append_of_mem hd with ⟨u, v, huv⟩
    have h := hB (k + 1)
    rw [φ.mapLetter_pow_succ_right, huv, WordMorphism.expand_append, WordMorphism.expand_cons,
      List.length_append, List.length_append] at h; omega
  · let M : ℕ := Finset.univ.sup (boundedCapOf φ)
    refine ⟨max 1 (M * (φ.mapLetter c).length), fun k ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k =>
      rw [φ.mapLetter_pow_succ_right]
      exact (length_expand_le_mul_of_forall_le (φ.pow k) (φ.mapLetter c) M fun d hmem ↦
        (length_le_boundedCapOf (hd d hmem) k).trans
          (Finset.le_sup (f := boundedCapOf φ) (Finset.mem_univ d))).trans (le_max_right _ _)

private lemma mem_pow_mapLetter_iff_walk (φ : WordMorphism (Fin s)) (k : ℕ) (c d : Fin s) :
    d ∈ (φ.pow k).mapLetter c ↔
      ∃ f : ℕ → Fin s, f 0 = c ∧ f k = d ∧ ∀ i < k, f (i + 1) ∈ φ.mapLetter (f i) := by
  induction k generalizing c with
  | zero =>
    simp only [WordMorphism.pow_zero_mapLetter, List.mem_singleton]
    exact ⟨fun h ↦ ⟨fun _ ↦ c, rfl, h.symm, by simp⟩, fun ⟨f, h0, hk, _⟩ ↦ hk.symm.trans h0⟩
  | succ k ih =>
    rw [φ.mapLetter_pow_succ_right, WordMorphism.expand_def, List.mem_flatMap]
    refine ⟨?_, fun ⟨f, hf0, hfk, hf⟩ ↦ ⟨f 1, hf0 ▸ hf 0 (Nat.succ_pos k),
      (ih (f 1)).2 ⟨fun j ↦ f (j + 1), rfl, hfk, fun j hj ↦ hf (j + 1) (Nat.succ_lt_succ hj)⟩⟩⟩
    rintro ⟨x, hx, hdx⟩
    obtain ⟨g, g0, gk, gstep⟩ := (ih x).1 hdx
    refine ⟨fun i ↦ match i with | 0 => c | j + 1 => g j, rfl, gk, fun i hi ↦ ?_⟩
    cases i with
    | zero => dsimp only; rwa [g0]
    | succ j => exact gstep j (Nat.lt_of_succ_lt_succ hi)

private lemma exists_lt_mem_pow_mapLetter (φ : WordMorphism (Fin s))
    {c d : Fin s} (h : ∃ k : ℕ, d ∈ (φ.pow k).mapLetter c) :
    ∃ j < s, d ∈ (φ.pow j).mapLetter c := by
  classical
  have hk : d ∈ (φ.pow (Nat.find h)).mapLetter c := Nat.find_spec h
  by_cases hlt : Nat.find h < s
  · exact ⟨Nat.find h, hlt, hk⟩
  · exfalso
    set k := Nat.find h
    obtain ⟨f, hf0, hfk, hfstep⟩ := (mem_pow_mapLetter_iff_walk φ k c d).1 hk
    obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (s + 1) ↦ f i.val) (by simp)
    have hwlog : ∃ a b : ℕ, a < b ∧ b ≤ s ∧ f a = f b := by
      have := i₁.isLt; have := i₂.isLt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
      · exact ⟨i₁.val, i₂.val, h12, by omega, heq⟩
      · exact ⟨i₂.val, i₁.val, h21, by omega, heq.symm⟩
    obtain ⟨a, b, hab, hbs, hfab⟩ := hwlog
    let g : ℕ → Fin s := fun t ↦ if t ≤ a then f t else f (t + (b - a))
    have hshort : d ∈ (φ.pow (k - (b - a))).mapLetter c := by
      refine (mem_pow_mapLetter_iff_walk φ (k - (b - a)) c d).2 ⟨g, by simp [g, hf0], ?_, ?_⟩
      · simp only [g]; split_ifs with hle
        · rw [show k - (b - a) = a by omega, hfab, show b = k by omega, hfk]
        · rw [show k - (b - a) + (b - a) = k by omega, hfk]
      · intro t ht; simp only [g]
        by_cases hta : t < a
        · simp only [show t + 1 ≤ a by omega, ↓reduceIte, hta.le]; exact hfstep t (by omega)
        · by_cases hteq : t = a
          · subst hteq
            simp only [show ¬(t + 1 ≤ t) by omega, ↓reduceIte, le_rfl, hfab,
              show t + 1 + (b - t) = b + 1 by omega]
            exact hfstep b (by omega)
          · simp only [show ¬(t + 1 ≤ a) by omega, show ¬(t ≤ a) by omega, ↓reduceIte,
              show t + 1 + (b - a) = t + (b - a) + 1 by omega]
            exact hfstep (t + (b - a)) (by omega)
    exact Nat.find_min h (by omega : k - (b - a) < Nat.find h) hshort

private lemma isBoundedLetter_of_cycle_nmCount_le_one {φ : WordMorphism (Fin s)}
    {c : Fin s} {p : ℕ} (hc : c ∉ mortalAt φ s) (hp : 1 ≤ p)
    (hmem : c ∈ (φ.pow p).mapLetter c) (hnm : nmCount φ ((φ.pow p).mapLetter c) ≤ 1) :
    IsBoundedLetter φ c := by
  rcases List.append_of_mem hmem with ⟨u₁, u₂, hu⟩
  have hsum : nmCount φ u₁ + nmCount φ u₂ = 0 := by
    have := hnm; rw [hu, nmCount_append, nmCount_cons_of_notMem hc] at this; omega
  have hiter : ∀ m : ℕ, nmCount φ ((φ.pow (m * p)).mapLetter c) = 1 := fun m ↦ by
    induction m with
    | zero => simp [nmCount, nmProj, hc]
    | succ m ih =>
      rw [Nat.succ_mul, WordMorphism.pow_add, WordMorphism.comp_mapLetter, hu,
        WordMorphism.expand_append, WordMorphism.expand_cons, nmCount_append, nmCount_append,
        nmCount_expand_pow_eq_zero (by omega), nmCount_expand_pow_eq_zero (by omega), ih]
  refine isBoundedLetter_iff_nmCount.2 ⟨1, fun k ↦ ?_⟩
  simpa [WordMorphism.iterWord_def, WordMorphism.iterWord_eq_mapLetter_pow, hiter k] using
    nmCount_pow_mono φ [c] (Nat.le_mul_of_pos_right k hp)

private lemma nmCount_cycle_linear_lower {φ : WordMorphism (Fin s)}
    {v : Fin s} {p : ℕ} (hv : v ∉ mortalAt φ s) (hmem : v ∈ (φ.pow p).mapLetter v)
    (hnm : 2 ≤ nmCount φ ((φ.pow p).mapLetter v)) (m : ℕ) :
    m + 1 ≤ nmCount φ ((φ.pow (m * p)).mapLetter v) := by
  rcases List.append_of_mem hmem with ⟨u₁, u₂, hu⟩
  have h12 : 1 ≤ nmCount φ u₁ + nmCount φ u₂ := by
    have := hnm; rw [hu, nmCount_append, nmCount_cons_of_notMem hv] at this; omega
  induction m with
  | zero => simp [nmCount, nmProj, hv]
  | succ m ih =>
    rw [Nat.succ_mul, WordMorphism.pow_add, WordMorphism.comp_mapLetter, hu,
      WordMorphism.expand_append, WordMorphism.expand_cons, nmCount_append, nmCount_append]
    have h₁ : nmCount φ u₁ ≤ nmCount φ ((φ.pow (m * p)).expand u₁) := by
      simpa [WordMorphism.pow_zero] using nmCount_pow_mono φ u₁ (Nat.zero_le _)
    have h₂ : nmCount φ u₂ ≤ nmCount φ ((φ.pow (m * p)).expand u₂) := by
      simpa [WordMorphism.pow_zero] using nmCount_pow_mono φ u₂ (Nat.zero_le _)
    omega

private lemma exists_branching_cycle_of_not_isBoundedLetter (hs : 1 ≤ s)
    {φ : WordMorphism (Fin s)} {g : Fin s} (hg : ¬ IsBoundedLetter φ g) :
    ∃ (v : Fin s) (j p : ℕ),
      j < s ∧ v ∉ mortalAt φ s ∧ v ∈ (φ.pow j).mapLetter g ∧
        1 ≤ p ∧ p ≤ s ∧ v ∈ (φ.pow p).mapLetter v ∧ 2 ≤ nmCount φ ((φ.pow p).mapLetter v) := by
  let reach (c : Fin s) : Finset (Fin s) :=
    Finset.univ.filter fun d ↦ d ∉ mortalAt φ s ∧ ∃ j < s, d ∈ (φ.pow j).mapLetter c
  suffices haux : ∀ N : ℕ, ∀ c : Fin s, (reach c).card = N → ¬ IsBoundedLetter φ c →
      ∃ v : Fin s, v ∉ mortalAt φ s ∧ (∃ k : ℕ, v ∈ (φ.pow k).mapLetter c) ∧
        ∃ p : ℕ, 1 ≤ p ∧ p ≤ s ∧ v ∈ (φ.pow p).mapLetter v ∧
          2 ≤ nmCount φ ((φ.pow p).mapLetter v) by
    obtain ⟨v, hv, hk, p, hp1, hps, hvp, hvnm⟩ := haux _ g rfl hg
    obtain ⟨j, hjs, hjv⟩ := exists_lt_mem_pow_mapLetter φ hk
    exact ⟨v, j, p, hjs, hv, hjv, hp1, hps, hvp, hvnm⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro c hcard hc
    have hcm : c ∉ mortalAt φ s := fun hm ↦ hc (isBoundedLetter_iff_nmCount.2
      ⟨0, fun k ↦ by simp [nmCount, nmProj_mapLetter_pow_of_mem hm k]⟩)
    by_cases hcyc : ∃ k : ℕ, 1 ≤ k ∧ c ∈ (φ.pow k).mapLetter c
    · obtain ⟨k, hk1, hmem⟩ := hcyc
      rw [show k = (k - 1) + 1 by omega, φ.mapLetter_pow_succ_right, WordMorphism.expand_def,
        List.mem_flatMap] at hmem
      obtain ⟨d, hd, hcd⟩ := hmem
      obtain ⟨j, hjs, hjd⟩ := exists_lt_mem_pow_mapLetter φ ⟨k - 1, hcd⟩
      have hcp : c ∈ (φ.pow (j + 1)).mapLetter c := by
        rw [φ.mapLetter_pow_succ_right, WordMorphism.expand_def, List.mem_flatMap]
        exact ⟨d, hd, hjd⟩
      have hnm2 : 2 ≤ nmCount φ ((φ.pow (j + 1)).mapLetter c) := by
        by_contra! hlt
        exact hc (isBoundedLetter_of_cycle_nmCount_le_one hcm (by omega) hcp (by omega))
      exact ⟨c, hcm, ⟨0, by simp⟩, j + 1, by omega, by omega, hcp, hnm2⟩
    · rw [isBoundedLetter_iff_forall_mem] at hc; push Not at hc hcyc
      obtain ⟨d, hd_mem, hd_unb⟩ := hc
      have hstep_mem : ∀ {x j₀}, x ∈ (φ.pow j₀).mapLetter d → x ∈ (φ.pow (j₀ + 1)).mapLetter c :=
        fun hx ↦ by
          rw [φ.mapLetter_pow_succ_right, WordMorphism.expand_def, List.mem_flatMap]
          exact ⟨d, hd_mem, hx⟩
      have hsub : reach d ⊆ reach c := fun x hx ↦ by
        simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨hxm, j₀, _, hj₀⟩ := hx
        exact ⟨hxm, exists_lt_mem_pow_mapLetter φ ⟨j₀ + 1, hstep_mem hj₀⟩⟩
      have hc_in : c ∈ reach c :=
        Finset.mem_filter.2 ⟨Finset.mem_univ c, hcm, 0, hs, by simp⟩
      have hc_not : c ∉ reach d := by
        simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        exact fun _ ⟨j₀, _, hj₀⟩ ↦ hcyc (j₀ + 1) (Nat.succ_pos j₀) (hstep_mem hj₀)
      have hlt_card : (reach d).card < N := hcard ▸ Finset.card_lt_card
        (ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hc_not (heq ▸ hc_in)⟩)
      obtain ⟨v, hv, ⟨k₀, hk₀⟩, hp⟩ := ih _ hlt_card d rfl hd_unb
      exact ⟨v, hv, ⟨k₀ + 1, hstep_mem hk₀⟩, hp⟩

private lemma lt_mul_of_not_isBoundedLetter_of_length_lt (hs : 1 ≤ s)
    {φ : WordMorphism (Fin s)} {g : Fin s} (hg : ¬ IsBoundedLetter φ g) {k n : ℕ}
    (hlen : ((φ.pow k).mapLetter g).length < n) : k < s * (n + 2) := by
  by_contra! hge
  obtain ⟨v, j, p, hjs, hv, hjv, _, hps, hvp, hvnm⟩ :=
    exists_branching_cycle_of_not_isBoundedLetter hs hg
  have hk_s : s ≤ k := by nlinarith
  have hjnp : j + n * p ≤ k - s := by
    have := Nat.mul_le_mul_left n hps; have : j + n * s + s ≤ k := by nlinarith
    omega
  have h1 := nmCount_cycle_linear_lower hv hvp hvnm n
  have h2 : nmCount φ ((φ.pow (n * p)).mapLetter v) ≤
      nmCount φ ((φ.pow (j + n * p)).mapLetter g) := by
    rcases List.append_of_mem hjv with ⟨u₁, u₂, hu⟩
    rw [Nat.add_comm, WordMorphism.pow_add, WordMorphism.comp_mapLetter, hu,
      WordMorphism.expand_append, WordMorphism.expand_cons, nmCount_append, nmCount_append]; omega
  have h3 : nmCount φ ((φ.pow (j + n * p)).mapLetter g) ≤
      nmCount φ ((φ.pow (k - s)).mapLetter g) := by
    simpa [WordMorphism.iterWord_def, WordMorphism.iterWord_eq_mapLetter_pow] using
      nmCount_pow_mono φ [g] hjnp
  have h4 : nmCount φ ((φ.pow (k - s)).mapLetter g) ≤ ((φ.pow k).mapLetter g).length := by
    have heq : (φ.pow k).mapLetter g = (φ.pow s).expand ((φ.pow (k - s)).mapLetter g) := by
      rw [← WordMorphism.comp_mapLetter, ← WordMorphism.pow_add, Nat.add_sub_of_le hk_s]
    rw [heq]; exact nmCount_le_length_expand_pow_s φ _
  omega

private lemma take_expand_pow_stabilize (ψ : WordMorphism (Fin s))
    {m q₁ q₂ : ℕ} (hq₁ : m ≤ q₁) (hq₂ : m ≤ q₂) (rem : ℕ) (w : List (Fin s)) :
    ((ψ.pow (s + q₁ * (s * s.factorial) + rem)).expand w).take m =
      ((ψ.pow (s + q₂ * (s * s.factorial) + rem)).expand w).take m := by
  let P := s * s.factorial
  have hψ' := nmMorphism_ne_nil ψ
  let η := (nmMorphism ψ).pow P
  have hη : ∀ x : NonMortal ψ, η.mapLetter x ≠ [] := pow_mapLetter_ne_nil hψ' P
  have hidem : ∀ x : NonMortal ψ, firstLetter hη (firstLetter hη x) = firstLetter hη x := fun x ↦ by
    rw [firstLetter_pow, firstLetter_pow]
    exact iterate_idempotent_of_card_le
      ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin s)) (firstLetter hψ') x
  let w₀ := (ψ.pow rem).expand w
  have hexp : ∀ q : ℕ, (ψ.pow (s + q * P + rem)).expand w =
      (ψ.pow s).expand (((η.pow q).expand (nmProj ψ w₀)).map Subtype.val) := fun q ↦ by
    rw [WordMorphism.pow_add _ (s + q * P) rem, WordMorphism.expand_comp, WordMorphism.pow_add,
      WordMorphism.expand_comp, ← expand_pow_s_map_nmProj, nmProj_expand_pow,
      Nat.mul_comm q P, WordMorphism.pow_mul]
  have hne_s : ∀ y : List (NonMortal ψ), ∀ c ∈ y.map Subtype.val, (ψ.pow s).mapLetter c ≠ [] := by
    intro y c hc; simp only [List.mem_map] at hc
    obtain ⟨z, _, rfl⟩ := hc; exact fun h ↦ z.property (mem_mortalAt_iff.2 h)
  have htake_η : ((η.pow q₁).expand (nmProj ψ w₀)).take m =
      ((η.pow q₂).expand (nmProj ψ w₀)).take m :=
    (take_expand_pow_eq_of_idempotent_firstLetter hη hidem m _ hq₁).trans
      (take_expand_pow_eq_of_idempotent_firstLetter hη hidem m _ hq₂).symm
  rw [hexp q₁, hexp q₂, take_expand_eq_of_forall_ne_nil (ψ.pow s) _ (hne_s _) m,
    take_expand_eq_of_forall_ne_nil (ψ.pow s) _ (hne_s _) m, ← List.map_take, ← List.map_take,
    htake_η]

private lemma reverse_take_reverse {α : Type*} (l : List α) (m : ℕ) :
    (l.reverse.take m).reverse = l.drop (l.length - m) := by
  by_cases hm : l.length ≤ m
  · rw [Nat.sub_eq_zero_of_le hm, List.drop_zero,
      List.take_of_length_le (by rw [List.length_reverse]; exact hm), List.reverse_reverse]
  · have htake : l.reverse.take m = (l.drop (l.length - m)).reverse := by
      have hsplit : l = l.take (l.length - m) ++ l.drop (l.length - m) :=
        (List.take_append_drop _ l).symm
      have hdlen : (l.drop (l.length - m)).length = m := by rw [List.length_drop]; omega
      conv_lhs => rw [hsplit, List.reverse_append]
      exact List.take_left' (by rw [List.length_reverse, hdlen])
    rw [htake, List.reverse_reverse]

private lemma drop_expand_pow_stabilize (φ : WordMorphism (Fin s))
    {m q₁ q₂ : ℕ} (hq₁ : m ≤ q₁) (hq₂ : m ≤ q₂) (rem : ℕ) (w : List (Fin s)) :
    let l₁ := (φ.pow (s + q₁ * (s * s.factorial) + rem)).expand w
    let l₂ := (φ.pow (s + q₂ * (s * s.factorial) + rem)).expand w
    l₁.drop (l₁.length - m) = l₂.drop (l₂.length - m) := by
  intro l₁ l₂
  rw [← reverse_take_reverse l₁ m, ← reverse_take_reverse l₂ m,
    ← WordMorphism.expand_pow_reverse φ _ w, ← WordMorphism.expand_pow_reverse φ _ w,
    take_expand_pow_stabilize φ.reverse hq₁ hq₂ rem w.reverse]

private def splitPieceAt (φ : WordMorphism (Fin s)) (c : Fin s) (i₁ len : ℕ) :
    Fin s × List (Fin s) × Fin s :=
  let v := φ.mapLetter c
  ((v[i₁]?).getD c, (v.drop (i₁ + 1)).take len, (v[i₁ + 1 + len]?).getD c)

private lemma splitPieceAt_eq_of_decomp (φ : WordMorphism (Fin s)) (c d₁ d₂ : Fin s)
    (v₁ v_mid v₂ : List (Fin s)) (hv : φ.mapLetter c = v₁ ++ [d₁] ++ v_mid ++ [d₂] ++ v₂) :
    splitPieceAt φ c v₁.length v_mid.length = (d₁, v_mid, d₂) := by
  simp only [splitPieceAt, hv]
  have hd₁ : ((v₁ ++ [d₁] ++ v_mid ++ [d₂] ++ v₂)[v₁.length]?).getD c = d₁ := by
    rw [List.append_assoc v₁, List.append_assoc v₁, List.append_assoc v₁,
      List.getElem?_append_right le_rfl, Nat.sub_self]; simp
  have hmid : ((v₁ ++ [d₁] ++ v_mid ++ [d₂] ++ v₂).drop (v₁.length + 1)).take v_mid.length =
      v_mid := by
    rw [show v₁.length + 1 = (v₁ ++ [d₁]).length by simp, List.append_assoc (v₁ ++ [d₁]),
      List.append_assoc (v₁ ++ [d₁]), List.drop_left, List.append_assoc v_mid, List.take_left]
  have hd₂ : ((v₁ ++ [d₁] ++ v_mid ++ [d₂] ++ v₂)[v₁.length + 1 + v_mid.length]?).getD c = d₂ := by
    rw [show v₁.length + 1 + v_mid.length = (v₁ ++ [d₁] ++ v_mid).length by simp; omega,
      List.append_assoc (v₁ ++ [d₁] ++ v_mid), List.getElem?_append_right le_rfl, Nat.sub_self]
    simp
  rw [hd₁, hmid, hd₂]

private def buildFactor (φ : WordMorphism (Fin s)) (d₁ : Fin s) (W_mid : List (Fin s))
    (d₂ : Fin s) (r' ℓ₁ n : ℕ) : List (Fin s) :=
  let w₁ := (φ.pow r').mapLetter d₁; let w₂ := (φ.pow r').mapLetter d₂
  w₁.drop (w₁.length - ℓ₁) ++ W_mid ++ w₂.take (n - ℓ₁ - W_mid.length)

private lemma buildFactor_eq_of_split (φ : WordMorphism (Fin s)) (d₁ : Fin s)
    (W_mid : List (Fin s)) (d₂ : Fin s) (r' n : ℕ) {u u_pref u_suff : List (Fin s)}
    (hu : u = u_pref ++ W_mid ++ u_suff) (hlen : u.length = n)
    (hpref : u_pref <:+ (φ.pow r').mapLetter d₁) (hsuff : u_suff <+: (φ.pow r').mapLetter d₂) :
    buildFactor φ d₁ W_mid d₂ r' u_pref.length n = u := by
  simp only [buildFactor]; rcases hpref with ⟨p, hp⟩; rcases hsuff with ⟨q, hq⟩
  have h1 : ((φ.pow r').mapLetter d₁).drop (((φ.pow r').mapLetter d₁).length - u_pref.length) =
      u_pref := by rw [← hp, List.length_append, Nat.add_sub_cancel, List.drop_left]
  have hlen_suff : n - u_pref.length - W_mid.length = u_suff.length := by
    rw [← hlen, hu, List.length_append, List.length_append]; omega
  rw [h1, hlen_suff, ← hq, List.take_left, hu]

private lemma exists_oneSidedComplexity_fixedPoint_le_mul_sq (hs : 1 ≤ s)
    (φ : WordMorphism (Fin s)) {a : Fin s} (ha : φ.IsProlongable a) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → oneSidedComplexity (φ.fixedPoint ha) n ≤ C * n ^ 2 := by
  let L := maxBlockLen φ; let P := s * s.factorial
  have hP_pos : 0 < P := Nat.mul_pos hs (Nat.factorial_pos s)
  let M_B : ℕ := Finset.univ.sup (boundedCapOf φ)
  let bddWords := (Finset.range (M_B * L + 1)).biUnion (List.wordsOfLength (Fin s))
  let C₁ := (s + 1) * (s * (L ^ s + 1))
  let C₂ := 2 * s * L * L * (4 * s + 3 * P)
  let C₃ := 2 * s * L * L * P * bddWords.card
  refine ⟨C₁ + C₂ + C₃, fun n hn ↦ ?_⟩
  let Rmax := (4 * s + 3 * P) * n
  let U : Finset (Fin s) := Finset.univ
  let S₁ := (Finset.range (s + 1) ×ˢ U ×ˢ Finset.range (L ^ s + 1)).image
    fun ⟨r, c, i⟩ ↦ (((φ.pow r).mapLetter c).drop i).take n
  let S₂ := (U ×ˢ Finset.range L ×ˢ Finset.range L ×ˢ Finset.range Rmax ×ˢ
    Finset.range (n + 1)).image fun ⟨c, i₁, len, r', ℓ₁⟩ ↦
      let p := splitPieceAt φ c i₁ len; buildFactor φ p.1 ((φ.pow r').expand p.2.1) p.2.2 r' ℓ₁ n
  let S₃ := (U ×ˢ Finset.range L ×ˢ Finset.range L ×ˢ Finset.range P ×ˢ bddWords ×ˢ
    Finset.range (n + 1)).image fun ⟨c, i₁, len, rem, W_mid, ℓ₁⟩ ↦
      let p := splitPieceAt φ c i₁ len; buildFactor φ p.1 W_mid p.2.2 (s + (n + 1) * P + rem) ℓ₁ n
  have hsub : oneSidedLanguageOfLength (φ.fixedPoint ha) n ⊆ ↑(S₁ ∪ S₂ ∪ S₃) := by
    intro u hu
    have hu_len : u.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hu_fac : u ∈ oneSidedWordFactors (φ.fixedPoint ha) := by
      rw [mem_oneSidedLanguageOfLength_iff] at hu; rwa [mem_oneSidedWordFactors_iff, hu_len]
    obtain ⟨K, hK⟩ := (WordMorphism.mem_oneSidedWordFactors_fixedPoint_iff ha).1 hu_fac
    rw [WordMorphism.iterWord_eq_mapLetter_pow] at hK
    let Jset : Finset ℕ := (Finset.range (K + 1)).filter fun j ↦
      ∃ c ∈ (φ.pow j).mapLetter a, u <:+: (φ.pow (K - j)).mapLetter c
    have h0J : 0 ∈ Jset := Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.succ_pos K), a, by simp, by simpa using hK⟩
    let jStar := Jset.max' ⟨0, h0J⟩
    obtain ⟨hj_lt, c, hc_mem, h_inf⟩ :=
      by simpa only [Jset, Finset.mem_filter, Finset.mem_range] using Finset.max'_mem Jset ⟨0, h0J⟩
    set r := K - jStar
    change u ∈ (S₁ ∪ S₂ ∪ S₃ : Finset (List (Fin s)))
    by_cases hrs : r ≤ s
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rcases h_inf with ⟨p, q, hpq⟩
      have hlen_r : ((φ.pow r).mapLetter c).length ≤ L ^ r := by
        simpa using length_expand_pow_le φ r [c]
      have hlen_W : ((φ.pow r).mapLetter c).length ≤ L ^ s :=
        hlen_r.trans (Nat.pow_le_pow_right (by dsimp only [L, maxBlockLen]; omega) hrs)
      have hp_le : p.length ≤ L ^ s := by
        have hlen_pq := congrArg List.length hpq; simp only [List.length_append] at hlen_pq; omega
      refine Finset.mem_image.2 ⟨(r, c, p.length), by simp [U, hrs, hp_le], ?_⟩
      dsimp only; rw [← hpq, List.append_assoc, List.drop_left, ← hu_len, List.take_left]
    · set r' := r - 1
      have hr_eq : r = r' + 1 := by omega
      have hno : ∀ d ∈ φ.mapLetter c, ¬ u <:+: (φ.pow r').mapLetter d := fun d hd hdu ↦ by
        have hj1_mem : jStar + 1 ∈ Jset := Finset.mem_filter.2
          ⟨Finset.mem_range.2 (by omega), d, by
            rw [WordMorphism.pow_succ, WordMorphism.comp_mapLetter, WordMorphism.expand_def,
              List.mem_flatMap]; exact ⟨c, hc_mem, hd⟩,
            by simpa [show K - (jStar + 1) = r' by omega] using hdu⟩
        have := Finset.le_max' Jset (jStar + 1) hj1_mem; omega
      have h_inf' : u <:+: (φ.mapLetter c).flatMap (φ.pow r').mapLetter := by
        rwa [hr_eq, φ.mapLetter_pow_succ_right, WordMorphism.expand_def] at h_inf
      obtain ⟨v₁, v_mid, v₂, d₁, d₂, u_pref, u_suff, hv_eq, hu_eq, hp_ne, hp_suf, hs_ne, hs_pre⟩ :=
        infix_flatMap_split (φ.pow r').mapLetter hu_ne h_inf' hno
      have hv_lt : (φ.mapLetter c).length < L := length_mapLetter_lt_maxBlockLen φ c
      have hi₁_lt : v₁.length < L := by
        rw [hv_eq] at hv_lt; simp only [List.length_append, List.length_singleton] at hv_lt; omega
      have hlen_lt : v_mid.length < L := by
        rw [hv_eq] at hv_lt; simp only [List.length_append, List.length_singleton] at hv_lt; omega
      have hpiece := splitPieceAt_eq_of_decomp φ c d₁ d₂ v₁ v_mid v₂ hv_eq
      have hℓ₁_le : u_pref.length ≤ n := by
        rw [← hu_len, hu_eq, List.length_append, List.length_append]; omega
      have hbuild := buildFactor_eq_of_split φ d₁ ((φ.pow r').expand v_mid) d₂ r' n
        (by simpa [WordMorphism.expand_def] using hu_eq) hu_len hp_suf hs_pre
      by_cases hr'_lt : r' < Rmax
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_image.2 ⟨(c, v₁.length, v_mid.length, r', u_pref.length),
          by simp [U, hi₁_lt, hlen_lt, hr'_lt, Nat.lt_succ_of_le hℓ₁_le], ?_⟩
        dsimp only; rw [hpiece, hbuild]
      · refine Finset.mem_union_right _ ?_
        have hr'_ge : (4 * s + 3 * P) * n ≤ r' := Nat.le_of_not_lt hr'_lt
        have hall_bdd : ∀ b ∈ v_mid, IsBoundedLetter φ b := fun b hb ↦ by
          by_contra hgb
          have hmid_lt : ((φ.pow r').mapLetter b).length < n := by
            rcases List.append_of_mem hb with ⟨x₁, x₂, hx⟩
            have htot := hu_len
            have := List.length_pos_of_ne_nil hp_ne; have := List.length_pos_of_ne_nil hs_ne
            rw [hu_eq, hx, List.flatMap_append, List.flatMap_cons, List.length_append,
              List.length_append, List.length_append, List.length_append] at htot; omega
          have := lt_mul_of_not_isBoundedLetter_of_length_lt hs hgb hmid_lt; nlinarith
        have hW_len : ((φ.pow r').expand v_mid).length ≤ M_B * L :=
          (length_expand_le_mul_of_forall_le (φ.pow r') v_mid M_B fun b hb ↦
            (length_le_boundedCapOf (hall_bdd b hb) r').trans
              (Finset.le_sup (f := boundedCapOf φ) (Finset.mem_univ b))).trans
            (Nat.mul_le_mul_left M_B hlen_lt.le)
        have hW_mem : (φ.pow r').expand v_mid ∈ bddWords := by
          simp only [bddWords, Finset.mem_biUnion, Finset.mem_range, List.mem_wordsOfLength]
          exact ⟨((φ.pow r').expand v_mid).length, by omega, rfl⟩
        have hr'_s : s ≤ r' := by nlinarith
        set q := (r' - s) / P; set rem := (r' - s) % P
        have hrem_lt : rem < P := Nat.mod_lt _ hP_pos
        have hr'_decomp : r' = s + q * P + rem := by
          have hdiv := Nat.div_add_mod (r' - s) P; rw [Nat.mul_comm P q] at hdiv; omega
        have hmul_P : (n + 1) * P + s ≤ (4 * s + 3 * P) * n := by nlinarith
        have hq_ge : n + 1 ≤ q := (Nat.le_div_iff_mul_le hP_pos).2 (by omega)
        refine Finset.mem_image.2
          ⟨(c, v₁.length, v_mid.length, rem, (φ.pow r').expand v_mid, u_pref.length),
            by simp [U, hi₁_lt, hlen_lt, hrem_lt, hW_mem, Nat.lt_succ_of_le hℓ₁_le], ?_⟩
        dsimp only [P] at hr'_decomp ⊢
        rw [hpiece, ← hbuild, hr'_decomp]
        simp only [buildFactor, ← WordMorphism.iterWord_eq_mapLetter_pow,
          WordMorphism.iterWord_def]
        let m₂ :=
          n - u_pref.length - ((φ.pow (s + q * (s * s.factorial) + rem)).expand v_mid).length
        rw [drop_expand_pow_stabilize φ (m := u_pref.length) (q₁ := n + 1) (q₂ := q)
            (by omega) (by omega) rem [d₁],
          take_expand_pow_stabilize φ (m := m₂) (q₁ := n + 1) (q₂ := q)
            (by omega) (by omega) rem [d₂]]
  have hncard : oneSidedComplexity (φ.fixedPoint ha) n ≤ (S₁ ∪ S₂ ∪ S₃).card := by
    rw [oneSidedComplexity_def]
    exact (Set.ncard_le_ncard hsub (S₁ ∪ S₂ ∪ S₃).finite_toSet).trans_eq (Set.ncard_coe_finset _)
  have hS₁ : S₁.card ≤ C₁ * n ^ 2 :=
    (Finset.card_image_le.trans (by simp [U, C₁])).trans
      (Nat.le_mul_of_pos_right C₁ (by positivity))
  have hS₂ : S₂.card ≤ C₂ * n ^ 2 := by
    have h1 : S₂.card ≤ (s * L * L * (4 * s + 3 * P)) * (n * (n + 1)) :=
      Finset.card_image_le.trans (by simp [U, Rmax]; ring_nf; exact le_rfl)
    exact h1.trans ((Nat.mul_le_mul_left _ (by nlinarith : n * (n + 1) ≤ 2 * n ^ 2)).trans_eq
      (by dsimp only [C₂]; ring))
  have hS₃ : S₃.card ≤ C₃ * n ^ 2 := by
    have h1 : S₃.card ≤ (s * L * L * P * bddWords.card) * (n + 1) :=
      Finset.card_image_le.trans (by simp [U]; ring_nf; exact le_rfl)
    exact h1.trans ((Nat.mul_le_mul_left _ (by nlinarith : n + 1 ≤ 2 * n ^ 2)).trans_eq
      (by dsimp only [C₃]; ring))
  calc
    oneSidedComplexity (φ.fixedPoint ha) n ≤ (S₁ ∪ S₂ ∪ S₃).card := hncard
    _ ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
    _ ≤ S₁.card + S₂.card + S₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ C₁ * n ^ 2 + C₂ * n ^ 2 + C₃ * n ^ 2 := Nat.add_le_add (Nat.add_le_add hS₁ hS₂) hS₃
    _ = (C₁ + C₂ + C₃) * n ^ 2 := by ring

end FinAlphabet

/-- **Ehrenfeucht–Lee–Rozenberg subword complexity theorem** (1975): every morphic right-infinite
word `w : ℕ → Δ` has at most quadratic subword complexity `p_w(n) ≤ C * n ^ 2` for all `n ≥ 1`. -/
theorem IsMorphic.exists_oneSidedComplexity_le_mul_sq {Δ : Type*} {w : ℕ → Δ} (hw : IsMorphic w) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → oneSidedComplexity w n ≤ C * n ^ 2 := by
  obtain ⟨σ, hfin, φ₀, a₀, ha₀, τ, rfl⟩ := hw
  obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have hs : 1 ≤ s := by have := (e a₀).isLt; omega
  obtain ⟨C, hC⟩ := exists_oneSidedComplexity_fixedPoint_le_mul_sq hs
    (φ₀.reindex e) (ha₀.reindex e)
  refine ⟨C, fun n hn ↦ ?_⟩
  have hcomp : τ ∘ φ₀.fixedPoint ha₀ =
      (τ ∘ e.symm) ∘ (φ₀.reindex e).fixedPoint (ha₀.reindex e) := by
    funext k; simp only [Function.comp_apply]
    rw [WordMorphism.fixedPoint_reindex_apply, Equiv.symm_apply_apply]
  rw [hcomp]; exact (oneSidedComplexity_comp_le (τ ∘ e.symm) _ n).trans (hC n hn)

/-- Every pure morphic right-infinite word has subword complexity `p_w(n) ≤ C * n ^ 2` for all
`n ≥ 1`. -/
theorem IsPureMorphic.exists_oneSidedComplexity_le_mul_sq {α : Type*} {w : ℕ → α}
    (hw : IsPureMorphic w) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → oneSidedComplexity w n ≤ C * n ^ 2 :=
  hw.isMorphic.exists_oneSidedComplexity_le_mul_sq

/-- Every morphic right-infinite word has polynomially bounded subword complexity. -/
theorem IsMorphic.isPolynomiallyBounded_oneSidedComplexity {Δ : Type*} {w : ℕ → Δ}
    (hw : IsMorphic w) : IsPolynomiallyBounded (oneSidedComplexity w) :=
  let ⟨C, hC⟩ := hw.exists_oneSidedComplexity_le_mul_sq; isPolynomiallyBounded_iff.2 ⟨C, 2, hC⟩

/-- Every pure morphic right-infinite word has polynomially bounded subword complexity. -/
theorem IsPureMorphic.isPolynomiallyBounded_oneSidedComplexity {α : Type*} {w : ℕ → α}
    (hw : IsPureMorphic w) : IsPolynomiallyBounded (oneSidedComplexity w) :=
  hw.isMorphic.isPolynomiallyBounded_oneSidedComplexity

/-- Every morphic right-infinite word has subexponential subword complexity. -/
theorem IsMorphic.isSubexponentialSeq_oneSidedComplexity {Δ : Type*} {w : ℕ → Δ}
    (hw : IsMorphic w) : IsSubexponentialSeq (oneSidedComplexity w) :=
  hw.isPolynomiallyBounded_oneSidedComplexity.isSubexponentialSeq

/-- Every pure morphic right-infinite word has subexponential subword complexity. -/
theorem IsPureMorphic.isSubexponentialSeq_oneSidedComplexity {α : Type*} {w : ℕ → α}
    (hw : IsPureMorphic w) : IsSubexponentialSeq (oneSidedComplexity w) :=
  hw.isMorphic.isSubexponentialSeq_oneSidedComplexity

/-- Any right-infinite word whose subword complexity is not polynomially bounded cannot be
morphic. -/
theorem not_isMorphic_of_not_isPolynomiallyBounded_oneSidedComplexity {Δ : Type*} {w : ℕ → Δ}
    (h : ¬ IsPolynomiallyBounded (oneSidedComplexity w)) : ¬ IsMorphic w :=
  fun hw ↦ h hw.isPolynomiallyBounded_oneSidedComplexity

/-- Any right-infinite word whose subword complexity is not subexponential cannot be morphic. -/
theorem not_isMorphic_of_not_isSubexponentialSeq_oneSidedComplexity {Δ : Type*} {w : ℕ → Δ}
    (h : ¬ IsSubexponentialSeq (oneSidedComplexity w)) : ¬ IsMorphic w :=
  fun hw ↦ h hw.isSubexponentialSeq_oneSidedComplexity

end EhrenfeuchtLeeRozenberg

/-! ### 4. Concrete Binary Full-Complexity Non-Morphic Witness -/

section NonMorphicWitness

/-- Explicit binary universal right-infinite word reading the `(i - (Nat.sqrt i)^2)`-th binary bit
of `Nat.sqrt i`, containing every finite binary word as a contiguous factor. -/
@[expose] def binaryUniversalWord (i : ℕ) : Bool :=
  decide (((Nat.sqrt i / 2 ^ (i - Nat.sqrt i ^ 2)) % 2) = 1)
theorem binaryUniversalWord_def (i : ℕ) :
    binaryUniversalWord i = decide (((Nat.sqrt i / 2 ^ (i - Nat.sqrt i ^ 2)) % 2) = 1) := rfl

private def boolWordCode : List Bool → ℕ
  | [] => 1
  | b :: u => 2 * boolWordCode u + if b then 1 else 0

private lemma two_pow_le_boolWordCode (u : List Bool) : 2 ^ u.length ≤ boolWordCode u := by
  induction u with
  | nil => decide
  | cons b u ih => simp only [List.length_cons, pow_succ', boolWordCode]; cases b <;> omega

private lemma bit_boolWordCode (u : List Bool) {r : ℕ} (hr : r < u.length) :
    decide (((boolWordCode u / 2 ^ r) % 2) = 1) = u[r] := by
  induction u generalizing r with
  | nil => simp at hr
  | cons b u ih =>
    cases r with
    | zero =>
      simp only [pow_zero, Nat.div_one, boolWordCode, List.getElem_cons_zero]; cases b <;> simp
    | succ r =>
      have hdiv : (2 * boolWordCode u + if b then 1 else 0) / 2 ^ (r + 1) =
          boolWordCode u / 2 ^ r := by
        have hlt2 : (if b then 1 else 0) < 2 := by cases b <;> decide
        rw [pow_succ', ← Nat.div_div_eq_div_mul]; congr 1; omega
      simp only [boolWordCode, hdiv, List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hr)

private lemma sqrt_sq_add_of_lt {M r : ℕ} (hr : r < M) : Nat.sqrt (M ^ 2 + r) = M :=
  le_antisymm (by by_contra! hgt; have := Nat.le_sqrt.1 (Nat.succ_le_of_lt hgt); nlinarith)
    (Nat.le_sqrt.2 (by nlinarith))

/-- The subword complexity of `binaryUniversalWord` at length `n` is `2 ^ n`. -/
theorem oneSidedComplexity_binaryUniversalWord (n : ℕ) :
    oneSidedComplexity binaryUniversalWord n = 2 ^ n := by
  have hset : oneSidedLanguageOfLength binaryUniversalWord n = ↑(List.wordsOfLength Bool n) := by
    ext u
    rw [mem_oneSidedLanguageOfLength_iff, Finset.mem_coe, List.mem_wordsOfLength]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ length_infSlice binaryUniversalWord i n, fun hlen ↦ ?_⟩
    let M := boolWordCode u
    have hM : u.length < M := Nat.lt_two_pow_self.trans_le (two_pow_le_boolWordCode u)
    refine ⟨M ^ 2, List.ext_getElem (by simp [hlen]) fun r hr₁ _ ↦ ?_⟩
    rw [getElem_infSlice]
    have hrM : r < M := by rw [length_infSlice, ← hlen] at hr₁; exact hr₁.trans hM
    rw [binaryUniversalWord_def, sqrt_sq_add_of_lt hrM, Nat.add_sub_cancel_left,
      bit_boolWordCode u (hlen ▸ (length_infSlice binaryUniversalWord (M ^ 2) n ▸ hr₁))]
  rw [oneSidedComplexity_def, hset, Set.ncard_coe_finset, List.card_wordsOfLength,
    Fintype.card_bool]

/-- The binary universal word `binaryUniversalWord` is not morphic. -/
theorem not_isMorphic_binaryUniversalWord : ¬ IsMorphic binaryUniversalWord := by
  apply not_isMorphic_of_not_isPolynomiallyBounded_oneSidedComplexity
  rw [funext oneSidedComplexity_binaryUniversalWord]
  exact not_isPolynomiallyBounded_two_pow

end NonMorphicWitness

end InfiniteWord
