module

public import PaperLib.Combinatorics.Words.BlockSubstitution
public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Algebra.FreeMonoid.Basic

import Mathlib.Data.Fintype.Card

/-!
# Non-Erasing Free Monoid Morphisms, Bounded Letters, and Morphic Words

Non-erasing morphisms `FreeMonoid A →* FreeMonoid B`, bounded and unbounded letters under
endomorphisms, infinite-word substitutions, bridges to `FreeMonoid.IsProlongableAt` /
`FreeMonoid.morphicFixedPoint` (`PaperLib.Combinatorics.Words.BlockSubstitution`) and
`WordMorphism` / `InfiniteWord.IsPureMorphic` / `InfiniteWord.IsMorphic`
(`PaperLib.Combinatorics.Words.Morphic`), primitive morphic words, the equivalence with
`TauCeti.IsAutomatic` via `TauCeti.isAutomatic_iff_exists_uniformMorphism`, and canonical pure
morphic witnesses:

1. **Free monoid morphisms and `WordMorphism` / `Monoid.End` bridges (`FreeMonoid`)**: `iterHom`,
   `iterHom_eq_end_pow`, `coe_iterHom_eq_coe_pow`, `IsNonErasing`, `IsUniformOf`, `IsUniform`,
   `IsCoding`, `IsPrimitive`, `toWordMorphism`, `ofWordMorphism`, `isProlongableAt_of_nonErasing`,
   `isProlongableAt_iff_nonErasing`, `isProlongableAt_iff_wordMorphism`, and
   `isProlongableAt_ofWordMorphism_iff`.
2. **Bounded and unbounded letters (`FreeMonoid`)**: `IsBoundedLetter`, `IsUnboundedLetter`,
   subword invariance, eventual periodicity on bounded letters, divergence on unbounded letters,
   and `isUnboundedLetter_of_isProlongableAt`.
3. **Infinite action, fixed points, morphic words, and automaticity bridge (`InfiniteWord`)**:
   `subst`, `subst_eq_self_iff_isInfiniteFixedPoint`, `subst_morphicFixedPoint`,
   `morphicFixedPoint_eq_wordMorphism_fixedPoint`, `wordMorphism_fixedPoint_eq_morphicFixedPoint`,
   `IsPureMorphicWith`, `isPureMorphicWith_morphicFixedPoint`, `IsPureMorphicWith.isPureMorphic`,
   `IsNonErasingPureMorphic`, `IsNonErasingPureMorphic.finite`,
   `IsNonErasingPureMorphic.isPureMorphic`, `IsNonErasingMorphic`,
   `IsNonErasingMorphic.isMorphic`, `IsPrimitiveMorphic`, `IsPrimitiveMorphic.isMorphic`,
   `isAutomatic_iff_exists_isUniformOf_isPureMorphicWith`, and `isNonErasingMorphic_of_isAutomatic`.
4. **Canonical witnesses (`InfiniteWord`)**: `fibonacciWord_isPureMorphic`,
   `fibonacciWord_isNonErasingPureMorphic`, `zeroOneOmega_isPureMorphic`, and
   `zeroOneOmega_isNonErasingPureMorphic`.

## References

* Shuo Li, *Letter frequency vs factor frequency in pure morphic words*, arXiv:2405.18696 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter

private lemma eventually_periodic_of_step {S : Type*} [Finite S] (s : ℕ → S)
    (hstep : ∀ m n : ℕ, s m = s n → s (m + 1) = s (n + 1)) :
    ∃ P N₀ : ℕ, 0 < P ∧ ∀ n : ℕ, N₀ ≤ n → s (n + P) = s n := by
  have hnotinj : ¬ Function.Injective s := fun h ↦ by
    have _ : Finite ℕ := Finite.of_injective s h; exact not_finite ℕ
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨n₁, n₂, heq, hne⟩ := hnotinj
  let N₀ : ℕ := min n₁ n₂; let P : ℕ := max n₁ n₂ - N₀
  have hinit : s (N₀ + P) = s N₀ := by
    rcases le_or_gt n₁ n₂ with hle | hlt
    · rw [show N₀ = n₁ by omega, show P = n₂ - n₁ by omega, Nat.add_sub_cancel' hle]
      exact heq.symm
    · rw [show N₀ = n₂ by omega, show P = n₁ - n₂ by omega, Nat.add_sub_cancel' hlt.le]
      exact heq
  refine ⟨P, N₀, by omega, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => exact hinit
  | succ m ih =>
    rw [show N₀ + (m + 1) + P = (N₀ + m + P) + 1 by omega,
      show N₀ + (m + 1) = (N₀ + m) + 1 by omega]
    exact hstep _ _ (ih (Nat.le_add_right N₀ m))

/-! ### 1. Free Monoid Morphisms, Iteration, and Structural Classes -/

namespace FreeMonoid

section Morphisms

variable {A B C : Type*}

/-- The `k`-fold iterate of a free monoid endomorphism, bundled as a monoid homomorphism. -/
@[expose] def iterHom (φ : FreeMonoid A →* FreeMonoid A) : ℕ → (FreeMonoid A →* FreeMonoid A)
  | 0 => MonoidHom.id (FreeMonoid A)
  | k + 1 => φ.comp (iterHom φ k)

@[simp, grind =] theorem iterHom_zero (φ : FreeMonoid A →* FreeMonoid A) :
    iterHom φ 0 = MonoidHom.id (FreeMonoid A) := (rfl)

@[simp, grind =] theorem iterHom_succ (φ : FreeMonoid A →* FreeMonoid A) (k : ℕ) :
    iterHom φ (k + 1) = φ.comp (iterHom φ k) := (rfl)

@[simp, grind =] theorem iterHom_apply (φ : FreeMonoid A →* FreeMonoid A) (k : ℕ)
    (x : FreeMonoid A) : iterHom φ k x = φ^[k] x := by
  induction k with | zero => rfl | succ k ih => simp [Function.iterate_succ_apply', ih]

/-- Coercion of `iterHom φ k` to functions equals `φ^[k]`. -/
theorem coe_iterHom (φ : FreeMonoid A →* FreeMonoid A) (k : ℕ) :
    ⇑(iterHom φ k) = φ^[k] := by ext x; simp

/-- Composition law for `iterHom`: `iterHom φ (m + n) = (iterHom φ m).comp (iterHom φ n)`. -/
theorem iterHom_add (φ : FreeMonoid A →* FreeMonoid A) (m n : ℕ) :
    iterHom φ (m + n) = (iterHom φ m).comp (iterHom φ n) := by
  ext x; simp [Function.iterate_add_apply]

/-- `iterHom φ k` coincides with the monoid endomorphism power `φ ^ k` on `Monoid.End`. -/
theorem iterHom_eq_end_pow (φ : Monoid.End (FreeMonoid A)) (k : ℕ) :
    iterHom φ k = φ ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : iterHom (φ : FreeMonoid A →* FreeMonoid A) (k + 1) =
        (φ : FreeMonoid A →* FreeMonoid A).comp (iterHom φ k) := iterHom_succ _ k
    rw [h1, ih, pow_succ']; rfl

/-- Coercion of `iterHom φ k` coincides with coercion of `φ ^ k` on `Monoid.End`. -/
theorem coe_iterHom_eq_coe_pow (φ : Monoid.End (FreeMonoid A)) (k : ℕ) :
    ⇑(iterHom φ k) = ⇑(φ ^ k) := by
  rw [iterHom_eq_end_pow]; rfl

/-- Underlying list of `φ (ofList u)` via `List.flatMap`. -/
theorem toList_map_ofList (φ : FreeMonoid A →* FreeMonoid B) (u : List A) :
    (φ (ofList u)).toList = u.flatMap (fun a ↦ (φ (of a)).toList) := by
  induction u with
  | nil => simp
  | cons a u ih => rw [ofList_cons, map_mul, toList_mul, ih, List.flatMap_cons]

/-- Length of `(φ (ofList u)).toList` as a sum of image letter lengths. -/
theorem length_toList_map_ofList (φ : FreeMonoid A →* FreeMonoid B) (u : List A) :
    (φ (ofList u)).toList.length = (u.map fun a ↦ (φ (of a)).toList.length).sum := by
  rw [toList_map_ofList, List.length_flatMap]

/-- Letter membership in `φ^[m + n] x` factors through an intermediate letter in `φ^[m] x`. -/
theorem mem_toList_iterate_add (φ : FreeMonoid A →* FreeMonoid A) (m n : ℕ)
    (x : FreeMonoid A) (a : A) :
    a ∈ (φ^[m + n] x).toList ↔ ∃ c ∈ (φ^[m] x).toList, a ∈ (φ^[n] (of c)).toList := by
  rw [Nat.add_comm m n, Function.iterate_add_apply, ← ofList_toList (φ^[m] x),
    ← iterHom_apply, toList_map_ofList, List.mem_flatMap]
  simp only [iterHom_apply]

/-- A free monoid morphism `φ` is non-erasing if `φ (of a) ≠ 1` for every letter `a`. -/
@[expose] def IsNonErasing (φ : FreeMonoid A →* FreeMonoid B) : Prop := ∀ a : A, φ (of a) ≠ 1

theorem isNonErasing_def (φ : FreeMonoid A →* FreeMonoid B) :
    IsNonErasing φ = ∀ a : A, φ (of a) ≠ 1 := (rfl)

@[grind =] theorem isNonErasing_iff {φ : FreeMonoid A →* FreeMonoid B} :
    IsNonErasing φ ↔ ∀ a : A, φ (of a) ≠ 1 := Iff.rfl

/-- `φ` is non-erasing iff every letter image has a nonempty underlying list. -/
theorem isNonErasing_iff_toList_ne_nil {φ : FreeMonoid A →* FreeMonoid B} :
    IsNonErasing φ ↔ ∀ a : A, (φ (of a)).toList ≠ [] :=
  forall_congr' fun a ↦ by rw [ne_eq, ne_eq, FreeMonoid.ext_iff, toList_one]

/-- `φ` is non-erasing iff every letter image has positive length. -/
theorem isNonErasing_iff_length_pos {φ : FreeMonoid A →* FreeMonoid B} :
    IsNonErasing φ ↔ ∀ a : A, 0 < (φ (of a)).toList.length :=
  forall_congr' fun a ↦ by rw [ne_eq, FreeMonoid.ext_iff, toList_one, List.length_pos_iff_ne_nil]

/-- Non-erasing morphisms never decrease word length. -/
theorem IsNonErasing.length_le {φ : FreeMonoid A →* FreeMonoid B}
    (hφ : IsNonErasing φ) (u : List A) : u.length ≤ (φ (ofList u)).toList.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have ha := isNonErasing_iff_length_pos.mp hφ a
    rw [ofList_cons, map_mul, toList_mul, List.length_append, List.length_cons]; omega

/-- Non-erasing morphisms preserve non-emptiness (`x ≠ 1`). -/
theorem IsNonErasing.map_ne_one {φ : FreeMonoid A →* FreeMonoid B}
    (hφ : IsNonErasing φ) {x : FreeMonoid A} (hx : x ≠ 1) : φ x ≠ 1 := fun h1 ↦ by
  have hlen := hφ.length_le x.toList
  rw [ofList_toList, h1, toList_one, List.length_nil] at hlen
  exact hx (FreeMonoid.ext (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)))

/-- Morphisms preserve prefixes on underlying lists. -/
theorem prefix_map {φ : FreeMonoid A →* FreeMonoid B} {u v : List A} (h : u <+: v) :
    (φ (ofList u)).toList <+: (φ (ofList v)).toList := by
  rw [toList_map_ofList, toList_map_ofList]; exact h.flatMap _

/-- Non-erasing morphisms are closed under composition. -/
theorem IsNonErasing.comp {φ : FreeMonoid A →* FreeMonoid B} {ψ : FreeMonoid B →* FreeMonoid C}
    (hψ : IsNonErasing ψ) (hφ : IsNonErasing φ) : IsNonErasing (ψ.comp φ) :=
  fun a ↦ hψ.map_ne_one (hφ a)

/-- Iterates of a non-erasing endomorphism are non-erasing. -/
theorem IsNonErasing.iterate {φ : FreeMonoid A →* FreeMonoid A}
    (hφ : IsNonErasing φ) (k : ℕ) : IsNonErasing (iterHom φ k) := by
  induction k with | zero => intro a; simp | succ k ih => rw [iterHom_succ]; exact hφ.comp ih

/-- Under a non-erasing endomorphism, `k ↦ (φ^[k] x).toList.length` is monotone nondecreasing. -/
theorem IsNonErasing.iterate_length_mono {φ : FreeMonoid A →* FreeMonoid A}
    (hφ : IsNonErasing φ) (x : FreeMonoid A) :
    Monotone (fun k : ℕ ↦ (φ^[k] x).toList.length) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [Function.iterate_succ_apply', ← ofList_toList (φ^[k] x)]; exact hφ.length_le _

/-- `φ` is `k`-uniform if `0 < k` and every letter image has length `k`. -/
@[expose] def IsUniformOf (φ : FreeMonoid A →* FreeMonoid B) (k : ℕ) : Prop :=
  0 < k ∧ ∀ a : A, (φ (of a)).toList.length = k

theorem isUniformOf_def (φ : FreeMonoid A →* FreeMonoid B) (k : ℕ) :
    IsUniformOf φ k = (0 < k ∧ ∀ a : A, (φ (of a)).toList.length = k) := (rfl)

@[grind =] theorem isUniformOf_iff {φ : FreeMonoid A →* FreeMonoid B} {k : ℕ} :
    IsUniformOf φ k ↔ 0 < k ∧ ∀ a : A, (φ (of a)).toList.length = k := Iff.rfl

/-- Every `k`-uniform morphism is non-erasing. -/
theorem IsUniformOf.isNonErasing {φ : FreeMonoid A →* FreeMonoid B} {k : ℕ}
    (h : IsUniformOf φ k) : IsNonErasing φ :=
  isNonErasing_iff_length_pos.mpr fun a ↦ by rw [h.2 a]; exact h.1

/-- `φ` is uniform if it is `k`-uniform for some positive integer `k`. -/
@[expose] def IsUniform (φ : FreeMonoid A →* FreeMonoid B) : Prop := ∃ k : ℕ, IsUniformOf φ k

theorem isUniform_def (φ : FreeMonoid A →* FreeMonoid B) :
    IsUniform φ = ∃ k : ℕ, IsUniformOf φ k := (rfl)

@[grind =] theorem isUniform_iff {φ : FreeMonoid A →* FreeMonoid B} :
    IsUniform φ ↔ ∃ k : ℕ, IsUniformOf φ k := Iff.rfl

/-- Every uniform morphism is non-erasing. -/
theorem IsUniform.isNonErasing {φ : FreeMonoid A →* FreeMonoid B} (h : IsUniform φ) :
    IsNonErasing φ := let ⟨_, hk⟩ := h; hk.isNonErasing

/-- `φ` is a coding if it is `1`-uniform. -/
@[expose] def IsCoding (φ : FreeMonoid A →* FreeMonoid B) : Prop := IsUniformOf φ 1

theorem isCoding_def (φ : FreeMonoid A →* FreeMonoid B) : IsCoding φ = IsUniformOf φ 1 := (rfl)

@[grind =] theorem isCoding_iff {φ : FreeMonoid A →* FreeMonoid B} :
    IsCoding φ ↔ ∀ a : A, (φ (of a)).toList.length = 1 := by
  rw [isCoding_def, isUniformOf_iff]; simp

/-- Every coding is non-erasing. -/
theorem IsCoding.isNonErasing {φ : FreeMonoid A →* FreeMonoid B} (h : IsCoding φ) :
    IsNonErasing φ := IsUniformOf.isNonErasing h

/-- `φ` is a coding iff `φ = FreeMonoid.map ψ` for some letter map `ψ : A → B`. -/
theorem isCoding_iff_exists_map {φ : FreeMonoid A →* FreeMonoid B} :
    IsCoding φ ↔ ∃ ψ : A → B, φ = FreeMonoid.map ψ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨ψ, hψ⟩ ↦ isCoding_iff.mpr fun a ↦ by simp [hψ]⟩
  have hlen : ∀ a : A, ∃ b : B, φ (of a) = of b := fun a ↦ by
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (isCoding_iff.mp h a); exact ⟨b, FreeMonoid.ext hb⟩
  choose ψ hψ using hlen; exact ⟨ψ, FreeMonoid.hom_eq fun a ↦ by simp [hψ a]⟩

/-- An endomorphism `φ` is primitive if some positive iterate `φ^[n] (of b)` contains every
letter `a`. -/
@[expose] def IsPrimitive (φ : FreeMonoid A →* FreeMonoid A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ a b : A, a ∈ (φ^[n] (of b)).toList

theorem isPrimitive_def (φ : FreeMonoid A →* FreeMonoid A) :
    IsPrimitive φ = ∃ n : ℕ, 0 < n ∧ ∀ a b : A, a ∈ (φ^[n] (of b)).toList := (rfl)

@[grind =] theorem isPrimitive_iff {φ : FreeMonoid A →* FreeMonoid A} :
    IsPrimitive φ ↔ ∃ n : ℕ, 0 < n ∧ ∀ a b : A, a ∈ (φ^[n] (of b)).toList := Iff.rfl

/-- View an endomorphism `φ : FreeMonoid A →* FreeMonoid A` as a `WordMorphism A`. -/
@[expose] def toWordMorphism (φ : FreeMonoid A →* FreeMonoid A) : WordMorphism A :=
  WordMorphism.ofEnd φ

theorem toWordMorphism_def (φ : FreeMonoid A →* FreeMonoid A) :
    toWordMorphism φ = ⟨fun a ↦ (φ (of a)).toList⟩ := (rfl)

@[simp, grind =] theorem toWordMorphism_mapLetter (φ : FreeMonoid A →* FreeMonoid A) (a : A) :
    (toWordMorphism φ).mapLetter a = (φ (of a)).toList := (rfl)

@[simp, grind =] theorem expand_toWordMorphism (φ : FreeMonoid A →* FreeMonoid A) (u : List A) :
    (toWordMorphism φ).expand u = (φ (ofList u)).toList :=
  WordMorphism.expand_ofEnd φ u

@[simp, grind =] theorem iterWord_toWordMorphism (φ : FreeMonoid A →* FreeMonoid A)
    (a : A) (k : ℕ) :
    (toWordMorphism φ).iterWord a k = (φ^[k] (of a)).toList := by
  let φ' : Monoid.End (FreeMonoid A) := φ
  rw [show toWordMorphism φ = WordMorphism.ofEnd φ' from rfl, WordMorphism.iterWord_ofEnd,
    ← coe_iterHom_eq_coe_pow φ' k]
  exact congrArg FreeMonoid.toList (iterHom_apply φ k (of a))

/-- Lift a `WordMorphism A` to a free monoid endomorphism `FreeMonoid A →* FreeMonoid A`. -/
@[expose] def ofWordMorphism (ψ : WordMorphism A) : FreeMonoid A →* FreeMonoid A :=
  ψ.toEnd

theorem ofWordMorphism_def (ψ : WordMorphism A) :
    ofWordMorphism ψ = FreeMonoid.lift fun a ↦ ofList (ψ.mapLetter a) := (rfl)

@[simp, grind =] theorem ofWordMorphism_of (ψ : WordMorphism A) (a : A) :
    ofWordMorphism ψ (of a) = ofList (ψ.mapLetter a) := (rfl)

@[simp, grind =] theorem toList_ofWordMorphism_ofList (ψ : WordMorphism A) (u : List A) :
    (ofWordMorphism ψ (ofList u)).toList = ψ.expand u :=
  WordMorphism.toList_toEnd_ofList ψ u

@[simp, grind =] theorem toList_iterate_ofWordMorphism (ψ : WordMorphism A) (a : A) (k : ℕ) :
    ((ofWordMorphism ψ)^[k] (of a)).toList = ψ.iterWord a k := by
  rw [← iterWord_toWordMorphism, toWordMorphism, ofWordMorphism, WordMorphism.ofEnd_toEnd]

@[simp, grind =] theorem toWordMorphism_ofWordMorphism (ψ : WordMorphism A) :
    toWordMorphism (ofWordMorphism ψ) = ψ :=
  WordMorphism.ofEnd_toEnd ψ

@[simp, grind =] theorem ofWordMorphism_toWordMorphism (φ : FreeMonoid A →* FreeMonoid A) :
    ofWordMorphism (toWordMorphism φ) = φ :=
  WordMorphism.toEnd_ofEnd φ

/-- A non-erasing endomorphism `φ` with `φ (of b) = of b * ofList v` (`v ≠ []`) is prolongable
at `b` in the sense of `FreeMonoid.IsProlongableAt`. -/
theorem isProlongableAt_of_nonErasing {φ : Monoid.End (FreeMonoid A)}
    (hφ : IsNonErasing φ) {b : A} {v : List A} (hv : v ≠ [])
    (hb : φ (of b) = of b * ofList v) : IsProlongableAt φ b := by
  refine IsProlongableAt.of_nonErasing (isNonErasing_iff_toList_ne_nil.mp hφ) ⟨v, by simp [hb]⟩ ?_
  have hlen : 0 < v.length := List.length_pos_iff.mpr hv
  simp only [hb, toList_mul, toList_of, List.singleton_append, List.length_cons]
  omega

/-- For a non-erasing endomorphism `φ`, `IsProlongableAt φ b` is equivalent to the existence of
a nonempty word `v` with `φ (of b) = of b * ofList v`. -/
theorem isProlongableAt_iff_nonErasing {φ : Monoid.End (FreeMonoid A)}
    (hφ : IsNonErasing φ) {b : A} :
    IsProlongableAt φ b ↔ ∃ v : List A, v ≠ [] ∧ φ (of b) = of b * ofList v := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hb⟩ ↦ isProlongableAt_of_nonErasing hφ hv hb⟩
  obtain ⟨v, hv_eq⟩ := (isProlongableAt_iff.mp h).1
  refine ⟨v, fun hnil ↦ ?_, FreeMonoid.ext (by simp [← hv_eq])⟩
  have h1 : φ (of b) = of b := FreeMonoid.ext (by simp [← hv_eq, hnil])
  have hpow : ∀ n : ℕ, (φ ^ n) (of b) = of b := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply, ih, h1]
  obtain ⟨n, hn⟩ := h.2 1
  rw [WordMorphism.iterWord_ofEnd, hpow n, toList_of, List.length_singleton] at hn
  omega

/-- Prolongability `FreeMonoid.IsProlongableAt φ b` coincides with `WordMorphism.IsProlongable`
on `FreeMonoid.toWordMorphism φ`. -/
theorem isProlongableAt_iff_wordMorphism {φ : Monoid.End (FreeMonoid A)} {b : A} :
    IsProlongableAt φ b ↔ (toWordMorphism φ).IsProlongable b :=
  Iff.rfl

/-- Prolongability `WordMorphism.IsProlongable ψ b` coincides with
`FreeMonoid.IsProlongableAt (ofWordMorphism ψ) b`. -/
theorem isProlongableAt_ofWordMorphism_iff {ψ : WordMorphism A} {b : A} :
    IsProlongableAt (ofWordMorphism ψ) b ↔ ψ.IsProlongable b :=
  (isProlongableAt_iff_wordMorphism (φ := (ofWordMorphism ψ : Monoid.End (FreeMonoid A)))).trans
    (by simp only [toWordMorphism_ofWordMorphism])

end Morphisms

/-! ### 2. Bounded and Unbounded Letters -/

section BoundedUnbounded

variable {A : Type*}

/-- A letter `a` is bounded under `φ` if `(φ^[k] (of a)).toList.length` is bounded above. -/
@[expose] def IsBoundedLetter (φ : FreeMonoid A →* FreeMonoid A) (a : A) : Prop :=
  BddAbove (Set.range fun k : ℕ ↦ (φ^[k] (of a)).toList.length)

theorem isBoundedLetter_def (φ : FreeMonoid A →* FreeMonoid A) (a : A) :
    IsBoundedLetter φ a = BddAbove (Set.range fun k : ℕ ↦ (φ^[k] (of a)).toList.length) := (rfl)

/-- Characterization of `IsBoundedLetter` via an explicit constant bound for `0 < k`. -/
theorem isBoundedLetter_iff_exists_pos {φ : FreeMonoid A →* FreeMonoid A} {a : A} :
    IsBoundedLetter φ a ↔ ∃ C : ℕ, ∀ k : ℕ, 0 < k → (φ^[k] (of a)).toList.length ≤ C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun k _ ↦ hC ⟨k, rfl⟩⟩, fun ⟨C, hC⟩ ↦ ⟨max C 1, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  cases k with
  | zero => simp
  | succ k => exact (hC (k + 1) (Nat.succ_pos k)).trans (le_max_left _ _)

@[grind =] theorem isBoundedLetter_iff {φ : FreeMonoid A →* FreeMonoid A} {a : A} :
    IsBoundedLetter φ a ↔ ∃ C : ℕ, ∀ k : ℕ, (φ^[k] (of a)).toList.length ≤ C :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun k ↦ hC ⟨k, rfl⟩⟩, fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩⟩

/-- A letter `a` is unbounded under `φ` if it is not bounded under `φ`. -/
@[expose] def IsUnboundedLetter (φ : FreeMonoid A →* FreeMonoid A) (a : A) : Prop :=
  ¬ IsBoundedLetter φ a

theorem isUnboundedLetter_def (φ : FreeMonoid A →* FreeMonoid A) (a : A) :
    IsUnboundedLetter φ a = ¬ IsBoundedLetter φ a := (rfl)

@[grind =] theorem isUnboundedLetter_iff {φ : FreeMonoid A →* FreeMonoid A} {a : A} :
    IsUnboundedLetter φ a ↔ ∀ C : ℕ, ∃ k : ℕ, C < (φ^[k] (of a)).toList.length := by
  rw [IsUnboundedLetter, isBoundedLetter_iff]; push Not; rfl

/-- Any letter occurring in an iterate of a bounded letter is bounded. -/
theorem isBoundedLetter_of_mem_iterate {φ : FreeMonoid A →* FreeMonoid A}
    {a c : A} {n : ℕ} (ha : IsBoundedLetter φ a) (hc : c ∈ (φ^[n] (of a)).toList) :
    IsBoundedLetter φ c := by
  obtain ⟨C, hC⟩ := isBoundedLetter_iff.mp ha; refine isBoundedLetter_iff.mpr ⟨C, fun m ↦ ?_⟩
  obtain ⟨s, t, hst⟩ := List.append_of_mem hc
  have hlen : (φ^[m] (of c)).toList.length ≤ (φ^[m + n] (of a)).toList.length := by
    rw [Function.iterate_add_apply, ← ofList_toList (φ^[n] (of a)), hst, ofList_append,
      ofList_cons, iterate_map_mul, iterate_map_mul, toList_mul, toList_mul,
      List.length_append, List.length_append]; omega
  exact hlen.trans (hC (m + n))

/-- Contrapositive of `isBoundedLetter_of_mem_iterate`: if an unbounded letter occurs in an
iterate of `a`, then `a` is unbounded. -/
theorem isUnboundedLetter_of_mem_iterate {φ : FreeMonoid A →* FreeMonoid A}
    {a c : A} {n : ℕ} (hc : IsUnboundedLetter φ c) (hmem : c ∈ (φ^[n] (of a)).toList) :
    IsUnboundedLetter φ a := fun ha ↦ hc (isBoundedLetter_of_mem_iterate ha hmem)

/-- Over a finite alphabet, `k₁ > 1` strictly bounds `(φ^[n] (of a)).toList.length` for all
bounded letters `a` and all `n : ℕ`. -/
theorem exists_bounded_length_lt [Finite A] (φ : FreeMonoid A →* FreeMonoid A) :
    ∃ k₁ : ℕ, 1 < k₁ ∧
      ∀ a : A, IsBoundedLetter φ a → ∀ n : ℕ, (φ^[n] (of a)).toList.length < k₁ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let bd : A → ℕ := fun a ↦
    if ha : IsBoundedLetter φ a then Classical.choose (isBoundedLetter_iff.mp ha) else 0
  refine ⟨Finset.univ.sup bd + 2, by omega, fun a ha n ↦ ?_⟩
  have hle : (φ^[n] (of a)).toList.length ≤ bd a := by
    dsimp only [bd]; split_ifs; exact Classical.choose_spec (isBoundedLetter_iff.mp ha) n
  have hsup : bd a ≤ Finset.univ.sup bd := Finset.le_sup (Finset.mem_univ a); omega

/-- Over a finite alphabet, bounded letters under any endomorphism have uniformly eventually
periodic iterates. -/
theorem eventually_periodic_of_isBoundedLetter [Finite A] (φ : FreeMonoid A →* FreeMonoid A) :
    ∃ P N₀ : ℕ, 0 < P ∧ ∀ a : A, IsBoundedLetter φ a →
      ∀ n : ℕ, N₀ ≤ n → φ^[n + P] (of a) = φ^[n] (of a) := by
  classical
  obtain ⟨k₁, hk₁_gt, hk₁⟩ := exists_bounded_length_lt φ
  let W := {u : List A // u.length < k₁}
  have hinj : Function.Injective (fun (u : W) (i : Fin k₁) ↦ u.val[i.val]?) := fun u v heq ↦ by
    ext1; refine List.ext_getElem? fun j ↦ ?_
    by_cases hj : j < k₁
    · exact congrFun heq ⟨j, hj⟩
    · rw [List.getElem?_eq_none (by have := u.property; omega),
        List.getElem?_eq_none (by have := v.property; omega)]
  have _ : Finite W := Finite.of_injective _ hinj
  let state : ℕ → (A → W) := fun n a ↦
    if ha : IsBoundedLetter φ a then ⟨(φ^[n] (of a)).toList, hk₁ a ha n⟩
    else ⟨[], by simp; omega⟩
  obtain ⟨P, N₀, hP, hper⟩ := eventually_periodic_of_step state fun m n heq ↦ by
    ext1 a; dsimp only [state] at heq ⊢
    split_ifs with ha
    · have hval : (φ^[m] (of a)).toList = (φ^[n] (of a)).toList := by
        have h := congrArg (fun f : A → W ↦ (f a).val) heq
        split_ifs at h; exact h
      congr 1; simp only [Function.iterate_succ_apply']
      exact congrArg FreeMonoid.toList (congrArg φ (FreeMonoid.ext hval))
    · rfl
  refine ⟨P, N₀, hP, fun a ha n hn ↦ ?_⟩
  have hst := congrArg (fun f : A → W ↦ (f a).val) (hper n hn)
  dsimp only [state] at hst; split_ifs at hst; exact FreeMonoid.ext hst

/-- Under a non-erasing morphism, the word length of iterates of any unbounded letter diverges
to `+∞`. -/
theorem IsUnboundedLetter.tendsto_length {φ : FreeMonoid A →* FreeMonoid A}
    (hφ : IsNonErasing φ) {a : A} (ha : IsUnboundedLetter φ a) :
    Tendsto (fun k : ℕ ↦ (φ^[k] (of a)).toList.length) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨k, hk⟩ := isUnboundedLetter_iff.mp ha B
  exact ⟨k, fun m hm ↦ hk.le.trans (hφ.iterate_length_mono (of a) hm)⟩

/-- Over a finite alphabet and a non-erasing morphism, for every threshold `B` there exists
`M > 0` such that `B ≤ (φ^[M] (of a)).toList.length` for all unbounded letters `a`. -/
theorem exists_iterate_length_ge_of_isUnboundedLetter [Finite A]
    {φ : FreeMonoid A →* FreeMonoid A} (hφ : IsNonErasing φ) (B : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ a : A, IsUnboundedLetter φ a → B ≤ (φ^[M] (of a)).toList.length := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let idx : A → ℕ := fun a ↦
    if ha : IsUnboundedLetter φ a then Classical.choose (isUnboundedLetter_iff.mp ha B) else 0
  let M : ℕ := Finset.univ.sup idx + 1
  refine ⟨M, Nat.succ_pos _, fun a ha ↦ ?_⟩
  have hk_lt : B < (φ^[idx a] (of a)).toList.length := by
    dsimp only [idx]; split_ifs; exact Classical.choose_spec (isUnboundedLetter_iff.mp ha B)
  exact hk_lt.le.trans (hφ.iterate_length_mono (of a)
    ((Finset.le_sup (Finset.mem_univ a)).trans (Nat.le_succ _)))

/-- Any letter `b` at which `φ` is prolongable (`FreeMonoid.IsProlongableAt`) is unbounded. -/
theorem isUnboundedLetter_of_isProlongableAt {φ : Monoid.End (FreeMonoid A)} {b : A}
    (hb : IsProlongableAt φ b) : IsUnboundedLetter φ b :=
  isUnboundedLetter_iff.mpr fun C ↦ by
    obtain ⟨k, hk⟩ := hb.2 C
    rw [WordMorphism.iterWord_ofEnd, ← coe_iterHom_eq_coe_pow] at hk
    exact ⟨k, by rwa [iterHom_apply (φ : FreeMonoid A →* FreeMonoid A)] at hk⟩

end BoundedUnbounded

end FreeMonoid

/-! ### 3. Infinite Action, Prolongable Fixed Points, and Morphic Words -/

namespace InfiniteWord

section InfiniteAction

variable {A B C : Type*}

/-- Infinite substitution `φ(w) : ℕ → B` of a right-infinite word `w : ℕ → A` by a non-erasing
morphism `φ : FreeMonoid A →* FreeMonoid B`. -/
@[expose] def subst (φ : FreeMonoid A →* FreeMonoid B) (hφ : FreeMonoid.IsNonErasing φ)
    (w : ℕ → A) (i : ℕ) : B :=
  (φ (FreeMonoid.ofList (infSlice w 0 (i + 1)))).toList[i]'(
    (Nat.lt_succ_self i).trans_le
      ((length_infSlice w 0 (i + 1)).symm.le.trans (hφ.length_le (infSlice w 0 (i + 1)))))

theorem subst_def (φ : FreeMonoid A →* FreeMonoid B) (hφ : FreeMonoid.IsNonErasing φ)
    (w : ℕ → A) (i : ℕ) : subst φ hφ w i =
      (φ (FreeMonoid.ofList (infSlice w 0 (i + 1)))).toList[i]'(
        (Nat.lt_succ_self i).trans_le ((length_infSlice w 0 (i + 1)).symm.le.trans
          (hφ.length_le (infSlice w 0 (i + 1))))) := (rfl)

private lemma infSlice_zero_prefix_of_le {w : ℕ → A} {m n : ℕ} (hmn : m ≤ n) :
    infSlice w 0 m <+: infSlice w 0 n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; rw [infSlice_add]; exact List.prefix_append _ _

private lemma infSlice_zero_eq_infPrefix_aux (w : ℕ → A) (n : ℕ) :
    infSlice w 0 n = List.infPrefix w n :=
  List.ext_getElem (by simp) fun i _ _ ↦ by
    rw [getElem_infSlice, List.getElem_infPrefix, Nat.zero_add]

/-- Every prefix `infSlice w 0 n` maps under `φ` to the corresponding prefix of `subst φ hφ w`. -/
theorem infSlice_zero_subst_length (φ : FreeMonoid A →* FreeMonoid B)
    (hφ : FreeMonoid.IsNonErasing φ) (w : ℕ → A) (n : ℕ) :
    infSlice (subst φ hφ w) 0 (φ (FreeMonoid.ofList (infSlice w 0 n))).toList.length =
      (φ (FreeMonoid.ofList (infSlice w 0 n))).toList := by
  refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  rw [getElem_infSlice, Nat.zero_add, subst_def]
  have h1 := FreeMonoid.prefix_map (φ := φ)
    (infSlice_zero_prefix_of_le (w := w) (le_max_right n (i + 1)))
  have h2 := FreeMonoid.prefix_map (φ := φ)
    (infSlice_zero_prefix_of_le (w := w) (le_max_left n (i + 1)))
  have hi_len : i < (φ (FreeMonoid.ofList (infSlice w 0 (i + 1)))).toList.length :=
    (Nat.lt_succ_self i).trans_le
      ((length_infSlice w 0 (i + 1)).symm.le.trans (hφ.length_le (infSlice w 0 (i + 1))))
  exact (h1.getElem hi_len).trans (h2.getElem hi₂).symm

/-- Functoriality of `InfiniteWord.subst` with respect to morphism composition. -/
theorem subst_comp (ψ : FreeMonoid B →* FreeMonoid C) (hψ : FreeMonoid.IsNonErasing ψ)
    (φ : FreeMonoid A →* FreeMonoid B) (hφ : FreeMonoid.IsNonErasing φ) (w : ℕ → A) :
    subst (ψ.comp φ) (hψ.comp hφ) w = subst ψ hψ (subst φ hφ w) := by
  ext i
  let L := (φ (FreeMonoid.ofList (infSlice w 0 (i + 1)))).toList
  have hiL : i + 1 ≤ L.length := by
    rw [← length_infSlice w 0 (i + 1)]; exact hφ.length_le (infSlice w 0 (i + 1))
  have hpre : infSlice (subst φ hφ w) 0 (i + 1) <+: L := by
    dsimp only [L]; rw [← infSlice_zero_subst_length φ hφ w (i + 1)]
    exact infSlice_zero_prefix_of_le hiL
  have hmap : (ψ (FreeMonoid.ofList (infSlice (subst φ hφ w) 0 (i + 1)))).toList <+:
      ((ψ.comp φ) (FreeMonoid.ofList (infSlice w 0 (i + 1)))).toList := by
    simpa only [MonoidHom.comp_apply, FreeMonoid.ofList_toList] using
      FreeMonoid.prefix_map (φ := ψ) hpre
  have hi_lhs : i < (ψ (FreeMonoid.ofList (infSlice (subst φ hφ w) 0 (i + 1)))).toList.length :=
    (Nat.lt_succ_self i).trans_le ((length_infSlice (subst φ hφ w) 0 (i + 1)).symm.le.trans
      (hψ.length_le (infSlice (subst φ hφ w) 0 (i + 1))))
  exact (hmap.getElem hi_lhs).symm

/-- Iterating `subst φ hφ` matches substituting by `FreeMonoid.iterHom φ k`. -/
theorem subst_iterate (φ : FreeMonoid A →* FreeMonoid A) (hφ : FreeMonoid.IsNonErasing φ)
    (k : ℕ) (w : ℕ → A) :
    subst (FreeMonoid.iterHom φ k) (hφ.iterate k) w = (subst φ hφ)^[k] w := by
  induction k with
  | zero => ext i; simp [subst_def]
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, ← subst_comp]; rfl

@[simp] theorem subst_map (f : A → B) (w : ℕ → A) :
    subst (FreeMonoid.map f)
      ((FreeMonoid.isCoding_iff_exists_map.mpr ⟨f, rfl⟩).isNonErasing) w = f ∘ w := by
  ext i; rw [subst_def]
  simp only [FreeMonoid.toList_map, List.getElem_map, getElem_infSlice, Nat.zero_add,
    Function.comp_apply]

/-- For a non-erasing endomorphism `φ : Monoid.End (FreeMonoid A)`, `subst φ hφ w = w` holds iff
`w` is an infinite fixed point of `φ` in the sense of `FreeMonoid.IsInfiniteFixedPoint`. -/
theorem subst_eq_self_iff_isInfiniteFixedPoint {φ : Monoid.End (FreeMonoid A)}
    (hφ : FreeMonoid.IsNonErasing φ) {w : ℕ → A} :
    subst φ hφ w = w ↔ FreeMonoid.IsInfiniteFixedPoint φ w := by
  have hne : ∀ m : ℕ, (φ (FreeMonoid.of (w m))).toList ≠ [] := fun m ↦
    FreeMonoid.isNonErasing_iff_toList_ne_nil.mp hφ (w m)
  rw [FreeMonoid.isInfiniteFixedPoint_iff, concatStreamsTo_iff_of_ne_nil hne]
  have hflat : ∀ M : ℕ, (List.range M).flatMap (fun m ↦ (φ (FreeMonoid.of (w m))).toList) =
      (φ (FreeMonoid.ofList (infSlice w 0 M))).toList := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, infSlice_add,
        Nat.zero_add, infSlice_one, FreeMonoid.ofList_append, FreeMonoid.ofList_singleton,
        map_mul, FreeMonoid.toList_mul]
  constructor
  · intro hfix M
    rw [hflat M, ← infSlice_zero_eq_infPrefix_aux]
    conv_lhs => arg 1; rw [← hfix]
    exact infSlice_zero_subst_length φ hφ w M
  · intro hpre
    ext i
    have hi := hpre (i + 1)
    rw [hflat (i + 1), ← infSlice_zero_eq_infPrefix_aux] at hi
    have hlen : i < (φ (FreeMonoid.ofList (infSlice w 0 (i + 1)))).toList.length :=
      (Nat.lt_succ_self i).trans_le
        ((length_infSlice w 0 (i + 1)).symm.le.trans (hφ.length_le (infSlice w 0 (i + 1))))
    have hget := congrArg (fun l : List A ↦ l[i]?) hi
    rw [List.getElem?_eq_getElem (by simpa only [length_infSlice] using hlen),
      List.getElem?_eq_getElem hlen, getElem_infSlice, Nat.zero_add] at hget
    dsimp only [subst]
    exact (Option.some.inj hget).symm

end InfiniteAction

section MorphicWords

universe u v

section PureMorphic

variable {A : Type*}

/-- `FreeMonoid.morphicFixedPoint` coincides with `WordMorphism.fixedPoint` under
`FreeMonoid.toWordMorphism`. -/
theorem morphicFixedPoint_eq_wordMorphism_fixedPoint (φ : Monoid.End (FreeMonoid A)) (b : A)
    (hb : FreeMonoid.IsProlongableAt φ b) :
    FreeMonoid.morphicFixedPoint φ b hb =
      (FreeMonoid.toWordMorphism φ).fixedPoint
        (FreeMonoid.isProlongableAt_iff_wordMorphism.mp hb) :=
  rfl

/-- `WordMorphism.fixedPoint` coincides with `FreeMonoid.morphicFixedPoint` under
`FreeMonoid.ofWordMorphism`. -/
theorem wordMorphism_fixedPoint_eq_morphicFixedPoint (ψ : WordMorphism A) (b : A)
    (hb : ψ.IsProlongable b) :
    ψ.fixedPoint hb =
      FreeMonoid.morphicFixedPoint (FreeMonoid.ofWordMorphism ψ) b
        (FreeMonoid.isProlongableAt_ofWordMorphism_iff.mpr hb) :=
  ((WordMorphism.eq_fixedPoint_iff hb).2 fun k ↦ by
    have hk := FreeMonoid.infPrefix_morphicFixedPoint ψ.toEnd b
      (FreeMonoid.isProlongableAt_ofWordMorphism_iff.mpr hb) k
    rwa [WordMorphism.toList_toEnd_pow_of] at hk).symm

/-- Fixed-point equation `φ(morphicFixedPoint φ b hb) = morphicFixedPoint φ b hb` for a
non-erasing prolongable endomorphism. -/
theorem subst_morphicFixedPoint (φ : Monoid.End (FreeMonoid A))
    (hφ : FreeMonoid.IsNonErasing φ) (b : A) (hb : FreeMonoid.IsProlongableAt φ b) :
    subst φ hφ (FreeMonoid.morphicFixedPoint φ b hb) = FreeMonoid.morphicFixedPoint φ b hb :=
  (subst_eq_self_iff_isInfiniteFixedPoint hφ).mpr
    (FreeMonoid.isInfiniteFixedPoint_morphicFixedPoint φ b hb)

/-- Every prolongable letter `b` is unbounded under `φ`. -/
theorem isUnboundedLetter_of_prolongable {φ : FreeMonoid A →* FreeMonoid A}
    (hφ : FreeMonoid.IsNonErasing φ) {b : A} {v : List A} (hv : v ≠ [])
    (hb : φ (FreeMonoid.of b) = FreeMonoid.of b * FreeMonoid.ofList v) :
    FreeMonoid.IsUnboundedLetter φ b :=
  FreeMonoid.isUnboundedLetter_of_isProlongableAt
    (FreeMonoid.isProlongableAt_of_nonErasing hφ hv hb)

/-- `w : ℕ → A` is pure morphic generated by `φ` if `φ` is non-erasing and `w = φ^ω(b)` for
some prolongable letter `b` with nonempty tail `v`. -/
@[expose] def IsPureMorphicWith (w : ℕ → A) (φ : FreeMonoid A →* FreeMonoid A) : Prop :=
  FreeMonoid.IsNonErasing φ ∧ ∃ (b : A) (v : List A), v ≠ [] ∧
    φ (FreeMonoid.of b) = FreeMonoid.of b * FreeMonoid.ofList v ∧
    ∀ n : ℕ, infSlice w 0 (φ^[n] (FreeMonoid.of b)).toList.length = (φ^[n] (FreeMonoid.of b)).toList

theorem isPureMorphicWith_def (w : ℕ → A) (φ : FreeMonoid A →* FreeMonoid A) :
    IsPureMorphicWith w φ = (FreeMonoid.IsNonErasing φ ∧ ∃ (b : A) (v : List A), v ≠ [] ∧
      φ (FreeMonoid.of b) = FreeMonoid.of b * FreeMonoid.ofList v ∧ ∀ n : ℕ,
        infSlice w 0 (φ^[n] (FreeMonoid.of b)).toList.length =
          (φ^[n] (FreeMonoid.of b)).toList) := (rfl)

@[grind =] theorem isPureMorphicWith_iff {w : ℕ → A} {φ : FreeMonoid A →* FreeMonoid A} :
    IsPureMorphicWith w φ ↔ FreeMonoid.IsNonErasing φ ∧ ∃ (b : A) (v : List A), v ≠ [] ∧
      φ (FreeMonoid.of b) = FreeMonoid.of b * FreeMonoid.ofList v ∧ ∀ n : ℕ,
        infSlice w 0 (φ^[n] (FreeMonoid.of b)).toList.length =
          (φ^[n] (FreeMonoid.of b)).toList := Iff.rfl

/-- Extract `FreeMonoid.IsNonErasing φ` from `IsPureMorphicWith w φ`. -/
theorem IsPureMorphicWith.isNonErasing {w : ℕ → A} {φ : FreeMonoid A →* FreeMonoid A}
    (hw : IsPureMorphicWith w φ) : FreeMonoid.IsNonErasing φ := hw.1

/-- Transfer `IsPureMorphicWith` along pointwise equality of infinite words. -/
theorem IsPureMorphicWith.congr {w₁ w₂ : ℕ → A} {φ : FreeMonoid A →* FreeMonoid A}
    (hw : IsPureMorphicWith w₁ φ) (h : ∀ i : ℕ, w₁ i = w₂ i) : IsPureMorphicWith w₂ φ :=
  (funext h) ▸ hw

/-- Any pure morphic word `IsPureMorphicWith w φ` is prolongable at its initial letter `w 0`. -/
theorem IsPureMorphicWith.isProlongableAt {w : ℕ → A} {φ : Monoid.End (FreeMonoid A)}
    (hw : IsPureMorphicWith w φ) : FreeMonoid.IsProlongableAt φ (w 0) := by
  obtain ⟨hφ, b, v, hv, hb, hpre⟩ := hw
  have h0 : w 0 = b := by
    have h := hpre 0
    simpa only [Function.iterate_zero, id_eq, FreeMonoid.toList_of, List.length_singleton,
      infSlice_one, List.cons.injEq, and_true] using h
  exact FreeMonoid.isProlongableAt_of_nonErasing hφ hv (h0 ▸ hb)

/-- Any word satisfying `IsPureMorphicWith w φ` equals
`FreeMonoid.morphicFixedPoint φ (w 0) hw.isProlongableAt`. -/
theorem IsPureMorphicWith.eq_morphicFixedPoint {w : ℕ → A} {φ : Monoid.End (FreeMonoid A)}
    (hw : IsPureMorphicWith w φ) :
    w = FreeMonoid.morphicFixedPoint φ (w 0) hw.isProlongableAt := by
  have hprol := hw.isProlongableAt
  obtain ⟨_, b, _, _, _, hpre⟩ := hw
  have h0 : w 0 = b := by
    have h := hpre 0
    simpa only [Function.iterate_zero, id_eq, FreeMonoid.toList_of, List.length_singleton,
      infSlice_one, List.cons.injEq, and_true] using h
  ext i
  obtain ⟨n, hn⟩ := hprol.2 i
  have hlen : i < ((φ ^ n) (FreeMonoid.of (w 0))).toList.length := by
    rwa [← WordMorphism.iterWord_ofEnd]
  have hp1 : List.infPrefix w ((φ ^ n) (FreeMonoid.of (w 0))).toList.length =
      ((φ ^ n) (FreeMonoid.of (w 0))).toList := by
    rw [← infSlice_zero_eq_infPrefix_aux, h0, Monoid.End.coe_pow]
    exact hpre n
  have hget := congrArg (fun l : List A ↦ l[i]?)
    (hp1.trans (FreeMonoid.infPrefix_morphicFixedPoint φ (w 0) hprol n).symm)
  rw [← infSlice_zero_eq_infPrefix_aux, ← infSlice_zero_eq_infPrefix_aux,
    List.getElem?_eq_getElem (by simpa only [length_infSlice] using hlen),
    List.getElem?_eq_getElem (by simpa only [length_infSlice] using hlen),
    getElem_infSlice, getElem_infSlice] at hget
  simpa only [Nat.zero_add] using Option.some.inj hget

/-- Every pure morphic word generated by `φ` satisfies `FreeMonoid.IsInfiniteFixedPoint φ w`. -/
theorem IsPureMorphicWith.isInfiniteFixedPoint {w : ℕ → A} {φ : Monoid.End (FreeMonoid A)}
    (hw : IsPureMorphicWith w φ) : FreeMonoid.IsInfiniteFixedPoint φ w := by
  conv_rhs => rw [hw.eq_morphicFixedPoint]
  exact FreeMonoid.isInfiniteFixedPoint_morphicFixedPoint φ (w 0) hw.isProlongableAt

/-- Every `FreeMonoid.morphicFixedPoint` of a non-erasing prolongable endomorphism satisfies
`IsPureMorphicWith`. -/
theorem isPureMorphicWith_morphicFixedPoint (φ : Monoid.End (FreeMonoid A))
    (hφ : FreeMonoid.IsNonErasing φ) (b : A) (hb : FreeMonoid.IsProlongableAt φ b) :
    IsPureMorphicWith (FreeMonoid.morphicFixedPoint φ b hb) φ := by
  obtain ⟨v, hv, hbv⟩ := (FreeMonoid.isProlongableAt_iff_nonErasing hφ).mp hb
  refine ⟨hφ, b, v, hv, hbv, fun n ↦ ?_⟩
  have hk := FreeMonoid.infPrefix_morphicFixedPoint φ b hb n
  have hpow : (φ ^ n) (FreeMonoid.of b) =
      (φ : FreeMonoid A →* FreeMonoid A)^[n] (FreeMonoid.of b) :=
    (congrFun (FreeMonoid.coe_iterHom_eq_coe_pow φ n).symm _).trans
      (FreeMonoid.iterHom_apply (φ : FreeMonoid A →* FreeMonoid A) n _)
  rw [hpow, ← infSlice_zero_eq_infPrefix_aux] at hk
  exact hk

/-- Every pure morphic word generated by `φ` is a fixed point `subst φ hφ w = w`. -/
theorem IsPureMorphicWith.subst_eq_self {w : ℕ → A} {φ : FreeMonoid A →* FreeMonoid A}
    (hw : IsPureMorphicWith w φ) (hφ : FreeMonoid.IsNonErasing φ) : subst φ hφ w = w :=
  (subst_eq_self_iff_isInfiniteFixedPoint hφ).mpr
    (hw.isInfiniteFixedPoint (φ := (φ : Monoid.End (FreeMonoid A))))

/-- Iterated fixed-point property: `subst (iterHom φ M) (hφ.iterate M) w = w`. -/
theorem IsPureMorphicWith.subst_iterate_eq_self {w : ℕ → A}
    {φ : FreeMonoid A →* FreeMonoid A} (hw : IsPureMorphicWith w φ)
    (hφ : FreeMonoid.IsNonErasing φ) (M : ℕ) :
    subst (FreeMonoid.iterHom φ M) (hφ.iterate M) w = w := by
  rw [subst_iterate φ hφ M w]
  induction M with
  | zero => rfl
  | succ M ih => rw [Function.iterate_succ_apply', ih, hw.subst_eq_self hφ]

/-- Over a finite alphabet `A`, every word satisfying `IsPureMorphicWith w φ` is pure morphic
in the sense of `InfiniteWord.IsPureMorphic`. -/
theorem IsPureMorphicWith.isPureMorphic [Finite A] {w : ℕ → A}
    {φ : FreeMonoid A →* FreeMonoid A} (hw : IsPureMorphicWith w φ) :
    IsPureMorphic w :=
  ⟨‹Finite A›, FreeMonoid.toWordMorphism φ, w 0,
    FreeMonoid.isProlongableAt_iff_wordMorphism.mp hw.isProlongableAt,
    hw.eq_morphicFixedPoint.trans
      (morphicFixedPoint_eq_wordMorphism_fixedPoint φ (w 0) hw.isProlongableAt)⟩

/-- An infinite word `w : ℕ → A` is non-erasing pure morphic if `A` is finite and `w` is
generated by some non-erasing endomorphism on `A`. -/
@[expose] def IsNonErasingPureMorphic (w : ℕ → A) : Prop :=
  Finite A ∧ ∃ φ : FreeMonoid A →* FreeMonoid A, IsPureMorphicWith w φ

theorem isNonErasingPureMorphic_def (w : ℕ → A) :
    IsNonErasingPureMorphic w =
      (Finite A ∧ ∃ φ : FreeMonoid A →* FreeMonoid A, IsPureMorphicWith w φ) := (rfl)

@[grind =] theorem isNonErasingPureMorphic_iff {w : ℕ → A} :
    IsNonErasingPureMorphic w ↔
      Finite A ∧ ∃ φ : FreeMonoid A →* FreeMonoid A, IsPureMorphicWith w φ :=
  Iff.rfl

/-- Extract `Finite A` from `IsNonErasingPureMorphic w`. -/
theorem IsNonErasingPureMorphic.finite {w : ℕ → A} (hw : IsNonErasingPureMorphic w) :
    Finite A := hw.1

/-- Every non-erasing pure morphic word is pure morphic in the sense of
`InfiniteWord.IsPureMorphic`. -/
theorem IsNonErasingPureMorphic.isPureMorphic {w : ℕ → A} (hw : IsNonErasingPureMorphic w) :
    IsPureMorphic w :=
  have : Finite A := hw.1
  hw.2.choose_spec.isPureMorphic

end PureMorphic

private lemma conjugate_iterate {B : Type u} {B' : Type v} (e : B ≃ B')
    (φ : FreeMonoid B →* FreeMonoid B) (n : ℕ) (x : FreeMonoid B) :
    ((FreeMonoid.map e).comp (φ.comp (FreeMonoid.map e.symm)))^[n] (FreeMonoid.map e x) =
      FreeMonoid.map e (φ^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hid : FreeMonoid.map e.symm (FreeMonoid.map e (φ^[n] x)) = φ^[n] x :=
      FreeMonoid.ext (by simp)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, MonoidHom.comp_apply,
      MonoidHom.comp_apply, hid]

private lemma isPureMorphicWith_map_equiv {B : Type u} {B' : Type v} (e : B ≃ B')
    {φ : FreeMonoid B →* FreeMonoid B} {u : ℕ → B} (hu : IsPureMorphicWith u φ) :
    IsPureMorphicWith (e ∘ u) ((FreeMonoid.map e).comp (φ.comp (FreeMonoid.map e.symm))) := by
  obtain ⟨hφ, b, v, hv, hb, hpre⟩ := hu
  let φ' := (FreeMonoid.map e).comp (φ.comp (FreeMonoid.map e.symm))
  have hφ' : FreeMonoid.IsNonErasing φ' := fun b' ↦
    ((FreeMonoid.isCoding_iff_exists_map.mpr ⟨e, rfl⟩).isNonErasing).map_ne_one (hφ (e.symm b'))
  have hb' : φ' (FreeMonoid.of (e b)) = FreeMonoid.of (e b) * FreeMonoid.ofList (v.map e) :=
    FreeMonoid.ext (by simp [φ', hb])
  refine ⟨hφ', e b, v.map e, by simp [hv], hb', fun n ↦ ?_⟩
  have hiter : (φ'^[n] (FreeMonoid.of (e b))).toList =
      (φ^[n] (FreeMonoid.of b)).toList.map e := by
    change (φ'^[n] (FreeMonoid.map e (FreeMonoid.of b))).toList = _
    rw [conjugate_iterate, FreeMonoid.toList_map]
  rw [hiter, List.length_map, ← hpre n]
  exact List.ext_getElem (by simp) fun i _ _ ↦ by
    simp only [getElem_infSlice, List.getElem_map, Function.comp_apply]

/-- An infinite word `w : ℕ → A` is non-erasing morphic if it is the coding image `ψ ∘ u` of a
pure morphic word `u : ℕ → B` generated by a non-erasing morphism over a finite alphabet
`B : Type`. -/
@[expose] def IsNonErasingMorphic {A : Type u} (w : ℕ → A) : Prop :=
  ∃ (B : Type) (_ : Finite B) (φ : FreeMonoid B →* FreeMonoid B) (ψ : B → A)
    (u : ℕ → B), IsPureMorphicWith u φ ∧ w = ψ ∘ u

theorem isNonErasingMorphic_def {A : Type u} (w : ℕ → A) :
    IsNonErasingMorphic w = ∃ (B : Type) (_ : Finite B) (φ : FreeMonoid B →* FreeMonoid B)
      (ψ : B → A) (u : ℕ → B), IsPureMorphicWith u φ ∧ w = ψ ∘ u := (rfl)

@[grind =] theorem isNonErasingMorphic_iff {A : Type u} {w : ℕ → A} :
    IsNonErasingMorphic w ↔ ∃ (B : Type) (_ : Finite B) (φ : FreeMonoid B →* FreeMonoid B)
      (ψ : B → A) (u : ℕ → B), IsPureMorphicWith u φ ∧ w = ψ ∘ u := Iff.rfl

/-- Any coding image of a non-erasing pure morphic word over a finite alphabet `B : Type v` is
non-erasing morphic. -/
theorem IsNonErasingMorphic.of_pureMorphicWith {A : Type u} {B : Type v} [Finite B]
    {w : ℕ → A} {φ : FreeMonoid B →* FreeMonoid B} {ψ : B → A} {u : ℕ → B}
    (hu : IsPureMorphicWith u φ) (hw : w = ψ ∘ u) : IsNonErasingMorphic w := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  exact ⟨Fin m, inferInstance, (FreeMonoid.map e).comp (φ.comp (FreeMonoid.map e.symm)),
    ψ ∘ e.symm, e ∘ u, isPureMorphicWith_map_equiv e hu, funext fun i ↦ by simp [hw]⟩

/-- Every non-erasing pure morphic word is non-erasing morphic. -/
theorem IsNonErasingPureMorphic.isNonErasingMorphic {A : Type u} {w : ℕ → A}
    (hw : IsNonErasingPureMorphic w) : IsNonErasingMorphic w :=
  have : Finite A := hw.1
  let ⟨_, _, hφ⟩ := hw
  IsNonErasingMorphic.of_pureMorphicWith (ψ := id) hφ rfl

/-- Every non-erasing morphic word is morphic in the sense of `InfiniteWord.IsMorphic`. -/
theorem IsNonErasingMorphic.isMorphic {A : Type u} {w : ℕ → A}
    (hw : IsNonErasingMorphic w) : IsMorphic w := by
  obtain ⟨B, hB, φ, ψ, u, hu, rfl⟩ := hw
  refine ⟨B, hB, FreeMonoid.toWordMorphism φ, u 0,
    FreeMonoid.isProlongableAt_iff_wordMorphism.mp hu.isProlongableAt, ψ, funext fun i ↦ ?_⟩
  exact congrArg ψ (congrFun (hu.eq_morphicFixedPoint.trans
    (morphicFixedPoint_eq_wordMorphism_fixedPoint φ (u 0) hu.isProlongableAt)) i)

/-- An infinite word `w : ℕ → A` is primitive morphic if it is non-erasing morphic with a
primitive generating morphism. -/
@[expose] def IsPrimitiveMorphic {A : Type u} (w : ℕ → A) : Prop :=
  ∃ (B : Type) (_ : Finite B) (φ : FreeMonoid B →* FreeMonoid B) (ψ : B → A)
    (u : ℕ → B), FreeMonoid.IsPrimitive φ ∧ IsPureMorphicWith u φ ∧ w = ψ ∘ u

theorem isPrimitiveMorphic_def {A : Type u} (w : ℕ → A) :
    IsPrimitiveMorphic w = ∃ (B : Type) (_ : Finite B) (φ : FreeMonoid B →* FreeMonoid B)
      (ψ : B → A) (u : ℕ → B), FreeMonoid.IsPrimitive φ ∧ IsPureMorphicWith u φ ∧ w = ψ ∘ u :=
  (rfl)

@[grind =] theorem isPrimitiveMorphic_iff {A : Type u} {w : ℕ → A} :
    IsPrimitiveMorphic w ↔ ∃ (B : Type) (_ : Finite B) (φ : FreeMonoid B →* FreeMonoid B)
      (ψ : B → A) (u : ℕ → B), FreeMonoid.IsPrimitive φ ∧ IsPureMorphicWith u φ ∧ w = ψ ∘ u :=
  Iff.rfl

/-- Any coding image of a pure morphic word with a primitive morphism over a finite alphabet
`B : Type v` is primitive morphic. -/
theorem IsPrimitiveMorphic.of_pureMorphicWith {A : Type u} {B : Type v} [Finite B]
    {w : ℕ → A} {φ : FreeMonoid B →* FreeMonoid B} {ψ : B → A} {u : ℕ → B}
    (hφ : FreeMonoid.IsPrimitive φ) (hu : IsPureMorphicWith u φ) (hw : w = ψ ∘ u) :
    IsPrimitiveMorphic w := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin B; obtain ⟨n, hn, hmem⟩ := hφ
  refine ⟨Fin m, inferInstance, (FreeMonoid.map e).comp (φ.comp (FreeMonoid.map e.symm)),
    ψ ∘ e.symm, e ∘ u, ⟨n, hn, fun a b ↦ ?_⟩, isPureMorphicWith_map_equiv e hu,
    funext fun i ↦ by simp [hw]⟩
  have hb_eq : FreeMonoid.of b = FreeMonoid.map e (FreeMonoid.of (e.symm b)) := by simp
  rw [hb_eq, conjugate_iterate, FreeMonoid.toList_map, List.mem_map]
  exact ⟨e.symm a, hmem (e.symm a) (e.symm b), e.apply_symm_apply a⟩

/-- Every primitive morphic word is non-erasing morphic. -/
theorem IsPrimitiveMorphic.isNonErasingMorphic {A : Type u} {w : ℕ → A}
    (hw : IsPrimitiveMorphic w) : IsNonErasingMorphic w :=
  let ⟨B, hB, φ, ψ, u, _, hu, heq⟩ := hw; ⟨B, hB, φ, ψ, u, hu, heq⟩

/-- Every primitive morphic word is morphic in the sense of `InfiniteWord.IsMorphic`. -/
theorem IsPrimitiveMorphic.isMorphic {A : Type u} {w : ℕ → A}
    (hw : IsPrimitiveMorphic w) : IsMorphic w :=
  hw.isNonErasingMorphic.isMorphic

/-- **Cobham's morphism equivalence**: for `2 ≤ k`, `w : ℕ → A` is `k`-automatic in the sense of
`TauCeti.IsAutomatic` iff it is a coding of a pure morphic word generated by a `k`-uniform
free monoid endomorphism over a finite alphabet. -/
theorem isAutomatic_iff_exists_isUniformOf_isPureMorphicWith {A : Type u} {k : ℕ} [NeZero k]
    (hk : 2 ≤ k) {w : ℕ → A} :
    TauCeti.IsAutomatic k w ↔
      ∃ (B : Type) (_ : Finite B) (φ : FreeMonoid B →* FreeMonoid B) (ψ : B → A)
        (u : ℕ → B), FreeMonoid.IsUniformOf φ k ∧ IsPureMorphicWith u φ ∧ w = ψ ∘ u := by
  rw [TauCeti.isAutomatic_iff_exists_uniformMorphism hk]; constructor
  · rintro ⟨B, _, φᵤ, b₀, ψ, hprol, hw⟩
    let φ : FreeMonoid B →* FreeMonoid B :=
      FreeMonoid.ofWordMorphism (WordMorphism.ofUniformMorphism φᵤ)
    have hiter : ∀ n : ℕ, (φ^[n] (FreeMonoid.of b₀)).toList = φᵤ.iterWord b₀ n := fun n ↦ by
      rw [FreeMonoid.toList_iterate_ofWordMorphism, WordMorphism.iterWord_ofUniformMorphism]
    rcases hwb : φᵤ.wordBlock b₀ with _ | ⟨c, v⟩
    · have hlen := φᵤ.length_wordBlock b₀; rw [hwb, List.length_nil] at hlen; omega
    · have hc : c = b₀ := by
        have hg := φᵤ.getElem_wordBlock b₀ 0 (by rw [φᵤ.length_wordBlock]; omega)
        simp only [hwb, List.getElem_cons_zero] at hg
        exact hg.trans ((TauCeti.UniformMorphism.isProlongable_iff φᵤ b₀).mp hprol)
      have hv : v ≠ [] := fun hv_nil ↦ by
        have hlen := φᵤ.length_wordBlock b₀; rw [hwb, hv_nil, List.length_singleton] at hlen
        omega
      have huni : FreeMonoid.IsUniformOf φ k :=
        ⟨by omega, fun b ↦ by simp [φ, φᵤ.length_wordBlock]⟩
      refine ⟨B, inferInstance, φ, ψ, φᵤ.fixedPoint b₀, huni,
        ⟨huni.isNonErasing, b₀, v, hv, FreeMonoid.ext (by simp [φ, hwb, hc]), fun n ↦ ?_⟩,
        funext hw⟩
      rw [hiter n]
      exact List.ext_getElem (by simp) fun i _ hi₂ ↦ by
        rw [getElem_infSlice, Nat.zero_add, hprol.getElem_iterWord hk n hi₂]
  · rintro ⟨B, _, φ, ψ, u, huni, ⟨hφ, b₀, v, hv, hb₀, hpre⟩, rfl⟩
    let _ : Fintype B := Fintype.ofFinite B
    let φᵤ : TauCeti.UniformMorphism k B :=
      ⟨fun b d ↦ (φ (FreeMonoid.of b)).toList[d.val]'(by rw [huni.2 b]; exact d.isLt)⟩
    have hprol : φᵤ.IsProlongable b₀ := by
      rw [TauCeti.UniformMorphism.isProlongable_iff]
      simp only [φᵤ, Fin.val_zero, hb₀, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        List.singleton_append, List.getElem_cons_zero]
    have hwb : ∀ b : B, φᵤ.wordBlock b = (φ (FreeMonoid.of b)).toList := fun b ↦
      List.ext_getElem (by simp [φᵤ.length_wordBlock, huni.2 b]) fun i hi₁ _ ↦
        φᵤ.getElem_wordBlock b i hi₁
    have hexp : ∀ l : List B, φᵤ.expandWord l = (φ (FreeMonoid.ofList l)).toList := fun l ↦ by
      rw [φᵤ.expandWord_def, FreeMonoid.toList_map_ofList, funext hwb]
    have hiter : ∀ n : ℕ, φᵤ.iterWord b₀ n = (φ^[n] (FreeMonoid.of b₀)).toList := fun n ↦ by
      induction n with
      | zero => simp [φᵤ.iterWord_zero]
      | succ n ih =>
        rw [φᵤ.iterWord_succ, ih, Function.iterate_succ_apply',
          ← FreeMonoid.ofList_toList (φ^[n] _), hexp]
    refine ⟨B, inferInstance, φᵤ, b₀, ψ, hprol, fun n ↦ ?_⟩
    let φ' : Monoid.End (FreeMonoid B) := φ
    obtain ⟨m, hm⟩ := (FreeMonoid.isProlongableAt_of_nonErasing (φ := φ') hφ hv hb₀).2 n
    have hn_lt : n < (φ^[m] (FreeMonoid.of b₀)).toList.length := by
      rwa [WordMorphism.iterWord_ofEnd, ← FreeMonoid.coe_iterHom_eq_coe_pow,
        FreeMonoid.iterHom_apply] at hm
    have hn_iter : n < (φᵤ.iterWord b₀ m).length := by rwa [hiter m]
    have hget := congrArg (fun l : List B ↦ l[n]?) (hpre m)
    rw [List.getElem?_eq_getElem (by simpa only [length_infSlice] using hn_lt),
      List.getElem?_eq_getElem hn_lt, getElem_infSlice, Nat.zero_add] at hget
    have hget2 := congrArg (fun l : List B ↦ l[n]?) (hiter m).symm
    rw [List.getElem?_eq_getElem hn_lt, List.getElem?_eq_getElem hn_iter] at hget2
    exact congrArg ψ ((Option.some.inj hget).trans
      ((Option.some.inj hget2).trans (hprol.getElem_iterWord hk m hn_iter)))

/-- Every `k`-automatic sequence (`k ≥ 1`) in the sense of `TauCeti.IsAutomatic` is non-erasing
morphic. -/
theorem isNonErasingMorphic_of_isAutomatic {A : Type u} {k : ℕ} [NeZero k] {w : ℕ → A}
    (hw : TauCeti.IsAutomatic k w) : IsNonErasingMorphic w := by
  by_cases hk : 2 ≤ k
  · obtain ⟨B, hB, φ, ψ, u, _, hu, heq⟩ :=
      (isAutomatic_iff_exists_isUniformOf_isPureMorphicWith hk).mp hw
    exact ⟨B, hB, φ, ψ, u, hu, heq⟩
  · have hk1 : k = 1 := by have := NeZero.pos k; omega
    subst hk1; obtain ⟨σ, _, M, hM⟩ := TauCeti.isAutomatic_iff.mp hw
    let s : ℕ → σ := fun n ↦ M.eval ((Nat.digits 1 n).map (Fin.ofNat 1))
    have hs_step : ∀ n : ℕ, s (n + 1) = M.step (s n) 0 := fun n ↦ by
      have h1 : Fin.ofNat 1 1 = 0 := Subsingleton.elim _ _
      have hd : (Nat.digits 1 (n + 1)).map (Fin.ofNat 1) =
          (Nat.digits 1 n).map (Fin.ofNat 1) ++ [0] := by
        rw [Nat.digits_one, Nat.digits_one, List.replicate_succ', List.map_append,
          List.map_singleton, h1]
      simp only [s, hd, TauCeti.DFAO.eval_append_singleton]
    obtain ⟨p, N, hp, hs_per⟩ := eventually_periodic_of_step s fun m n hmn ↦ by
      rw [hs_step, hs_step, hmn]
    have hw2 : TauCeti.IsAutomatic 2 w :=
      TauCeti.isAutomatic_of_eventually_periodic hp fun n hn ↦ by
        rw [hM (n + p), hM n]; exact congrArg M.output (hs_per n hn)
    obtain ⟨B, hB, φ, ψ, u, _, hu, heq'⟩ :=
      (isAutomatic_iff_exists_isUniformOf_isPureMorphicWith (k := 2) (by decide)).mp hw2
    exact ⟨B, hB, φ, ψ, u, hu, heq'⟩

end MorphicWords

/-! ### 4. Canonical Pure Morphic Witnesses -/

section Witnesses

/-- The infinite Fibonacci word `List.fibonacciWord : ℕ → Bool` is pure morphic under
`false ↦ [false, true], true ↦ [false]`, where both `false` and `true` are unbounded. -/
theorem fibonacciWord_isPureMorphic :
    let φ : FreeMonoid Bool →* FreeMonoid Bool :=
      FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [false] else [false, true])
    IsPureMorphicWith List.fibonacciWord φ ∧
      FreeMonoid.IsUnboundedLetter φ false ∧ FreeMonoid.IsUnboundedLetter φ true := by
  intro φ
  have hφ_eq : φ = FreeMonoid.ofWordMorphism WordMorphism.fibonacci := rfl
  have hφ : FreeMonoid.IsNonErasing φ := FreeMonoid.isNonErasing_iff_length_pos.mpr fun b ↦ by
    cases b <;> simp [φ]
  have hb : φ (FreeMonoid.of false) = FreeMonoid.of false * FreeMonoid.ofList [true] := rfl
  have hprol : FreeMonoid.IsProlongableAt φ false :=
    hφ_eq ▸ FreeMonoid.isProlongableAt_ofWordMorphism_iff.mpr WordMorphism.isProlongable_fibonacci
  have hfalse : FreeMonoid.IsUnboundedLetter φ false :=
    FreeMonoid.isUnboundedLetter_of_isProlongableAt hprol
  have htrue : FreeMonoid.IsUnboundedLetter φ true :=
    FreeMonoid.isUnboundedLetter_of_mem_iterate hfalse (n := 1) (by simp [φ])
  refine ⟨⟨hφ, false, [true], by simp, hb, fun n ↦ ?_⟩, hfalse, htrue⟩
  have hpre := WordMorphism.infPrefix_fixedPoint_iterWord WordMorphism.isProlongable_fibonacci n
  rw [WordMorphism.fixedPoint_fibonacci] at hpre
  have hiter : (φ^[n] (FreeMonoid.of false)).toList = WordMorphism.fibonacci.iterWord false n := by
    rw [hφ_eq, FreeMonoid.toList_iterate_ofWordMorphism]
  rw [infSlice_zero_eq_infPrefix_aux, hiter]
  exact hpre

/-- The infinite Fibonacci word `List.fibonacciWord : ℕ → Bool` is non-erasing pure morphic. -/
theorem fibonacciWord_isNonErasingPureMorphic :
    IsNonErasingPureMorphic List.fibonacciWord :=
  ⟨inferInstance, _, fibonacciWord_isPureMorphic.1⟩

/-- The eventually constant binary word `0 1^ω` (`fun i ↦ decide (0 < i)`) is pure morphic
under `false ↦ [false, true], true ↦ [true]`, where `false` is unbounded and `true` is bounded. -/
theorem zeroOneOmega_isPureMorphic :
    let φ : FreeMonoid Bool →* FreeMonoid Bool :=
      FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [true] else [false, true])
    IsPureMorphicWith (fun i : ℕ ↦ decide (0 < i)) φ ∧
      FreeMonoid.IsUnboundedLetter φ false ∧ FreeMonoid.IsBoundedLetter φ true := by
  intro φ
  have hφ : FreeMonoid.IsNonErasing φ := FreeMonoid.isNonErasing_iff_length_pos.mpr fun b ↦ by
    cases b <;> simp [φ]
  have hb : φ (FreeMonoid.of false) = FreeMonoid.of false * FreeMonoid.ofList [true] := rfl
  have htrue : ∀ n : ℕ, φ^[n] (FreeMonoid.of true) = FreeMonoid.of true := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hfalse : ∀ n : ℕ, (φ^[n] (FreeMonoid.of false)).toList =
      false :: List.replicate n true := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← FreeMonoid.ofList_toList (φ^[n] _), ih,
        FreeMonoid.toList_map_ofList, List.flatMap_cons, List.flatMap_replicate]
      simp [φ, List.replicate_succ]
  refine ⟨⟨hφ, false, [true], by simp, hb, fun n ↦ ?_⟩,
    isUnboundedLetter_of_prolongable hφ (by simp) hb,
    FreeMonoid.isBoundedLetter_iff.mpr ⟨1, fun k ↦ by rw [htrue k]; simp⟩⟩
  rw [hfalse n, List.length_cons, List.length_replicate]
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  rw [getElem_infSlice, Nat.zero_add]; cases i with | zero => rfl | succ j => simp

/-- The eventually constant binary word `0 1^ω` (`fun i ↦ decide (0 < i)`) is non-erasing pure
morphic. -/
theorem zeroOneOmega_isNonErasingPureMorphic :
    IsNonErasingPureMorphic (fun i : ℕ ↦ decide (0 < i)) :=
  ⟨inferInstance, _, zeroOneOmega_isPureMorphic.1⟩

end Witnesses

end InfiniteWord
