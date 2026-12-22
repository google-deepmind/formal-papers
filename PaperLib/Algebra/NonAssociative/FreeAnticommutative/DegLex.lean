module

public import PaperLib.Algebra.PolynomialIdentity.Defs.FreePoly
public import PaperLib.RingTheory.Groebner.WordReduction
public import Mathlib.Algebra.Free
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Algebra.CyclicQuotient

/-!
# Degree-Lexicographic Orders, Regular Non-Associative Words, and Free-Algebra Utilities

Foundational infrastructure on degree-lexicographic (`DegLex`) orders for non-associative and
associative free words, Shirshov regular words in `FreeMagma X`, triangular leading-monomial
linear independence, and augmentation, homogeneous grading, unimodularity, and commutator
quotients on `FreeAlgebra R X`:

1. **Degree-lexicographic order and Shirshov regularity on `FreeMagma X`**: the type synonym
   `PaperLib.FreeMagma.DegLex X` (`PaperLib.FreeMagma.toDegLex`, `PaperLib.FreeMagma.ofDegLex`)
   equipped with the degree-lexicographic `LinearOrder`, well-foundedness when `X` is
   well-founded, strict monotonicity of both left and right multiplication
   (`PaperLib.FreeMagma.degLex_mul_lt_mul_left`, `PaperLib.FreeMagma.degLex_mul_lt_mul_right`),
   Shirshov regular non-associative words (`PaperLib.FreeMagma.IsRegular`), submonomial
   characterization (`PaperLib.FreeMagma.Submonomial`,
   `PaperLib.FreeMagma.isRegular_iff_forall_submonomial`), and `Fin 3` benchmarks.
2. **Degree-lexicographic order on `FreeMonoid X` and leading-monomial linear independence**:
   wrappers over `FreeMonoid.DegLex X` (`PaperLib.FreeMonoid.degLex_mul_lt_mul_left`,
   `PaperLib.FreeMonoid.degLex_mul_lt_mul_right`) and general triangular leading-monomial linear
   independence (`PaperLib.Finsupp.linearIndependent_of_leading_isRightRegular`,
   `PaperLib.Finsupp.linearIndependent_of_leading`,
   `PaperLib.Finsupp.linearIndependent_of_leading_one`).
3. **`FreeAlgebra R X` augmentation (`FreeAlgebra.algebraMapInv`), homogeneous grading,
   unimodularity, and commutators**: homogeneous word-length projection
   `PaperLib.FreeAlgebra.wordLengthProj`, `PaperLib.FreeAlgebra.maxWordLength`,
   augmentation-kernel and left-unimodularity vanishing lemmas
   (`PaperLib.FreeAlgebra.eq_zero_of_mem_ker_algebraMapInv_of_one_add_mul_eq_one`,
   `PaperLib.FreeAlgebra.eq_zero_of_mem_ker_algebraMapInv_of_mul_one_add_eq_one`,
   `PaperLib.FreeAlgebra.mul_ι_eq_mul_ι_iff`,
   `PaperLib.FreeAlgebra.eq_zero_of_unimodular_one_add_ι_mul`), and generator non-membership
   and matrix trace cyclicity modulo `TauCeti.commutatorSubmodule`
   (`PaperLib.FreeAlgebra.wordCoeff_of_eq_of_mem_commutatorSubmodule`,
   `PaperLib.FreeAlgebra.ι_notMem_commutatorSubmodule`,
   `PaperLib.FreeAlgebra.neg_ι_notMem_commutatorSubmodule`,
   `PaperLib.Matrix.trace_mul_sub_trace_mul_mem_commutatorSubmodule`,
   `PaperLib.Matrix.mkQ_commutatorSubmodule_trace_mul_comm`).

## Main declarations

- `PaperLib.FreeMagma.DegLex`, `PaperLib.FreeMagma.toDegLex`, `PaperLib.FreeMagma.ofDegLex`,
  `PaperLib.FreeMagma.degLex_of_lt_of_iff`, `PaperLib.FreeMagma.degLex_lt_of_length_lt`,
  `PaperLib.FreeMagma.degLex_lt_of_degree_lt`, `PaperLib.FreeMagma.degLex_length_le_of_le`,
  `PaperLib.FreeMagma.degLex_degree_le_of_le`, `PaperLib.FreeMagma.degLex_mul_lt_mul_iff`,
  `PaperLib.FreeMagma.degLex_mul_lt_mul_left`, `PaperLib.FreeMagma.degLex_mul_lt_mul_right`,
  `PaperLib.FreeMagma.IsRegular`, `PaperLib.FreeMagma.Submonomial`,
  `PaperLib.FreeMagma.isRegular_iff_forall_submonomial`, `PaperLib.FreeMagma.isRegular_fin3_210`,
  `PaperLib.FreeMagma.not_isRegular_fin3_01`
- `PaperLib.FreeMonoid.degLex_mul_lt_mul_left`, `PaperLib.FreeMonoid.degLex_mul_lt_mul_right`,
  `PaperLib.Finsupp.linearIndependent_of_leading_isRightRegular`,
  `PaperLib.Finsupp.linearIndependent_of_leading`,
  `PaperLib.Finsupp.linearIndependent_of_leading_one`
- `PaperLib.FreeAlgebra.algebraMapInv_eq_wordCoeff_one`,
  `PaperLib.FreeAlgebra.mem_ker_algebraMapInv_iff`, `PaperLib.FreeAlgebra.wordLengthProj`,
  `PaperLib.FreeAlgebra.maxWordLength`,
  `PaperLib.FreeAlgebra.eq_zero_of_mem_ker_algebraMapInv_of_one_add_mul_eq_one`,
  `PaperLib.FreeAlgebra.eq_zero_of_mem_ker_algebraMapInv_of_mul_one_add_eq_one`,
  `PaperLib.FreeAlgebra.mul_ι_eq_mul_ι_iff`,
  `PaperLib.FreeAlgebra.eq_zero_of_unimodular_one_add_ι_mul`,
  `PaperLib.FreeAlgebra.wordCoeff_of_eq_of_mem_commutatorSubmodule`,
  `PaperLib.FreeAlgebra.ι_notMem_commutatorSubmodule`,
  `PaperLib.FreeAlgebra.neg_ι_notMem_commutatorSubmodule`,
  `PaperLib.Matrix.trace_mul_sub_trace_mul_mem_commutatorSubmodule`,
  `PaperLib.Matrix.mkQ_commutatorSubmodule_trace_mul_comm`

## References

* Ruslan Nauryzbaev, Ivan Shestakov, Ualbai Umirbaev, *Chein Automorphisms of Free Metabelian
  Anticommutative Algebras*, arXiv:2512.11688 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace FreeMagma

/-! ### 1. Degree-lexicographic order and Shirshov regularity on `FreeMagma X` -/

section DegLex

/-- Type synonym for `FreeMagma X` equipped with the degree-lexicographic (`DegLex`) linear order
comparing word length (`FreeMagma.length`) first and breaking ties on generators via `<` on `X`
and on composite words `u₁ * u₂`, `v₁ * v₂` lexicographically in `(u₁, u₂)`. -/
@[expose] def DegLex (X : Type*) : Type _ := _root_.FreeMagma X

/-- Multiplicative structure on `PaperLib.FreeMagma.DegLex X` inherited from `FreeMagma X`. -/
instance instMulDegLex {X : Type*} : Mul (DegLex X) :=
  inferInstanceAs (Mul (_root_.FreeMagma X))

/-- Decidable equality on `PaperLib.FreeMagma.DegLex X` when `X` has decidable equality. -/
instance instDecidableEqDegLex {X : Type*} [DecidableEq X] : DecidableEq (DegLex X) :=
  inferInstanceAs (DecidableEq (_root_.FreeMagma X))

/-- Inhabited instance on `PaperLib.FreeMagma.DegLex X` when `X` is inhabited. -/
instance instInhabitedDegLex {X : Type*} [Inhabited X] : Inhabited (DegLex X) :=
  inferInstanceAs (Inhabited (_root_.FreeMagma X))

/-- Multiplicative isomorphism from `FreeMagma X` to `PaperLib.FreeMagma.DegLex X`. -/
@[expose] def toDegLex {X : Type*} : _root_.FreeMagma X ≃* DegLex X where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Multiplicative isomorphism from `PaperLib.FreeMagma.DegLex X` to `FreeMagma X`. -/
@[expose] def ofDegLex {X : Type*} : DegLex X ≃* _root_.FreeMagma X := toDegLex.symm

@[simp, grind =]
theorem ofDegLex_toDegLex {X : Type*} (u : _root_.FreeMagma X) :
    ofDegLex (toDegLex u) = u := rfl

@[simp, grind =]
theorem toDegLex_ofDegLex {X : Type*} (u : DegLex X) : toDegLex (ofDegLex u) = u := rfl

@[simp]
theorem toDegLex_symm {X : Type*} : (@toDegLex X).symm = ofDegLex := rfl

@[simp]
theorem ofDegLex_symm {X : Type*} : (@ofDegLex X).symm = toDegLex := rfl

/-- Multiplication is preserved by `PaperLib.FreeMagma.toDegLex`. -/
@[grind =]
theorem toDegLex_mul {X : Type*} (u v : _root_.FreeMagma X) :
    toDegLex (u * v) = toDegLex u * toDegLex v := rfl

/-- Multiplication is preserved by `PaperLib.FreeMagma.ofDegLex`. -/
@[grind =]
theorem ofDegLex_mul {X : Type*} (u v : DegLex X) :
    ofDegLex (u * v) = ofDegLex u * ofDegLex v := rfl

/-- Injectivity equivalence for `PaperLib.FreeMagma.toDegLex`. -/
theorem toDegLex_inj {X : Type*} {u v : _root_.FreeMagma X} :
    toDegLex u = toDegLex v ↔ u = v :=
  toDegLex.injective.eq_iff

/-- Injectivity equivalence for `PaperLib.FreeMagma.ofDegLex`. -/
theorem ofDegLex_inj {X : Type*} {u v : DegLex X} : ofDegLex u = ofDegLex v ↔ u = v :=
  ofDegLex.injective.eq_iff

private lemma length_of_lt_mul {X : Type*} (x : X) (v₁ v₂ : _root_.FreeMagma X) :
    (_root_.FreeMagma.of x).length < (v₁ * v₂).length := by
  have h1 := v₁.length_pos
  have h2 := v₂.length_pos
  simp only [_root_.FreeMagma.length]
  omega

section Order

variable {X : Type*} [LinearOrder X]

/-- Same-length lexicographic tie-breaker on `FreeMagma X` used when `u.length = v.length`. -/
@[expose] def degLexSameLenLT : _root_.FreeMagma X → _root_.FreeMagma X → Prop
  | .of x, .of y => x < y
  | .of _, _ * _ => True
  | _ * _, .of _ => False
  | u₁ * u₂, v₁ * v₂ =>
      u₁.length < v₁.length ∨
        (u₁.length = v₁.length ∧
          (degLexSameLenLT u₁ v₁ ∨ (u₁ = v₁ ∧ degLexSameLenLT u₂ v₂)))

/-- Underlying strict degree-lexicographic comparison on `FreeMagma X`. -/
@[expose] def degLexLT (u v : _root_.FreeMagma X) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ degLexSameLenLT u v)

private lemma degLexSameLenLT_iff_degLexLT {u₁ v₁ u₂ v₂ : _root_.FreeMagma X}
    (hlen : (u₁ * u₂).length = (v₁ * v₂).length) :
    degLexSameLenLT (u₁ * u₂) (v₁ * v₂) ↔
      degLexLT u₁ v₁ ∨ (u₁ = v₁ ∧ degLexLT u₂ v₂) := by
  simp only [_root_.FreeMagma.length] at hlen
  simp only [degLexSameLenLT, degLexLT]
  refine ⟨?_, ?_⟩
  · rintro (h1 | ⟨h1, hlex | ⟨rfl, h2⟩⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨h1, hlex⟩)
    · exact Or.inr ⟨rfl, Or.inr ⟨by omega, h2⟩⟩
  · rintro ((h1 | ⟨h1, hlex⟩) | ⟨rfl, h2 | ⟨_, h2⟩⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inl hlex⟩
    · omega
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, h2⟩⟩

private lemma not_degLexLT_mul_of (u₁ u₂ : _root_.FreeMagma X) (y : X) :
    ¬ degLexLT (u₁ * u₂) (_root_.FreeMagma.of y) := by
  have h := length_of_lt_mul y u₁ u₂
  rintro (hlen | ⟨hlen, _⟩) <;> omega

private lemma degLexLT_irrefl : ∀ u : _root_.FreeMagma X, ¬ degLexLT u u
  | .of x => by simp [degLexLT, degLexSameLenLT]
  | u₁ * u₂ => fun h ↦ by
      rcases h with hlen | ⟨hlen, hsame⟩
      · exact Nat.lt_irrefl _ hlen
      · rcases (degLexSameLenLT_iff_degLexLT hlen).mp hsame with h1 | ⟨_, h2⟩
        · exact degLexLT_irrefl u₁ h1
        · exact degLexLT_irrefl u₂ h2

private lemma degLexLT_trans :
    ∀ {u v w : _root_.FreeMagma X}, degLexLT u v → degLexLT v w → degLexLT u w
  | .of _, .of _, .of _, huv, hvw => by
      simp only [degLexLT, _root_.FreeMagma.length, lt_self_iff_false, false_or, true_and,
        degLexSameLenLT] at huv hvw ⊢
      exact lt_trans huv hvw
  | .of x, .of _, w₁ * w₂, _, _ => Or.inl (length_of_lt_mul x w₁ w₂)
  | .of _, v₁ * v₂, .of z, _, hvw => (not_degLexLT_mul_of v₁ v₂ z hvw).elim
  | .of x, _ * _, w₁ * w₂, _, _ => Or.inl (length_of_lt_mul x w₁ w₂)
  | u₁ * u₂, .of y, _, huv, _ => (not_degLexLT_mul_of u₁ u₂ y huv).elim
  | _ * _, v₁ * v₂, .of z, _, hvw => (not_degLexLT_mul_of v₁ v₂ z hvw).elim
  | u₁ * u₂, v₁ * v₂, w₁ * w₂, huv, hvw => by
      rcases huv with hlen1 | ⟨hlen1, hsame1⟩
      · rcases hvw with hlen2 | ⟨hlen2, _⟩
        · exact Or.inl (lt_trans hlen1 hlen2)
        · exact Or.inl (hlen1.trans_eq hlen2)
      · rcases hvw with hlen2 | ⟨hlen2, hsame2⟩
        · exact Or.inl (hlen1.trans_lt hlen2)
        · refine Or.inr ⟨hlen1.trans hlen2,
            (degLexSameLenLT_iff_degLexLT (hlen1.trans hlen2)).mpr ?_⟩
          rcases (degLexSameLenLT_iff_degLexLT hlen1).mp hsame1 with h1 | ⟨rfl, h2⟩
          · rcases (degLexSameLenLT_iff_degLexLT hlen2).mp hsame2 with h1' | ⟨rfl, _⟩
            · exact Or.inl (degLexLT_trans h1 h1')
            · exact Or.inl h1
          · rcases (degLexSameLenLT_iff_degLexLT hlen2).mp hsame2 with h1' | ⟨rfl, h2'⟩
            · exact Or.inl h1'
            · exact Or.inr ⟨rfl, degLexLT_trans h2 h2'⟩

private lemma degLexLT_trichotomous :
    ∀ u v : _root_.FreeMagma X, degLexLT u v ∨ u = v ∨ degLexLT v u
  | .of x, .of y => by
      simp only [degLexLT, _root_.FreeMagma.length, lt_self_iff_false, false_or, true_and,
        degLexSameLenLT]
      rcases lt_trichotomy x y with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
  | .of x, v₁ * v₂ => Or.inl (Or.inl (length_of_lt_mul x v₁ v₂))
  | u₁ * u₂, .of y => Or.inr (Or.inr (Or.inl (length_of_lt_mul y u₁ u₂)))
  | u₁ * u₂, v₁ * v₂ => by
      rcases lt_trichotomy (u₁ * u₂).length (v₁ * v₂).length with hlen | hlen | hlen
      · exact Or.inl (Or.inl hlen)
      · rcases degLexLT_trichotomous u₁ v₁ with h1 | rfl | h1
        · exact Or.inl (Or.inr ⟨hlen, (degLexSameLenLT_iff_degLexLT hlen).mpr (Or.inl h1)⟩)
        · rcases degLexLT_trichotomous u₂ v₂ with h2 | rfl | h2
          · exact Or.inl (Or.inr ⟨hlen,
              (degLexSameLenLT_iff_degLexLT hlen).mpr (Or.inr ⟨rfl, h2⟩)⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨hlen.symm,
              (degLexSameLenLT_iff_degLexLT hlen.symm).mpr (Or.inr ⟨rfl, h2⟩)⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hlen.symm,
            (degLexSameLenLT_iff_degLexLT hlen.symm).mpr (Or.inl h1)⟩))
      · exact Or.inr (Or.inr (Or.inl hlen))

/-- Decidability of `degLexSameLenLT` over a linearly ordered alphabet `X`. -/
@[expose] def decidableDegLexSameLenLT :
    ∀ u v : _root_.FreeMagma X, Decidable (degLexSameLenLT u v)
  | .of x, .of y => inferInstanceAs (Decidable (x < y))
  | .of _, _ * _ => isTrue trivial
  | _ * _, .of _ => isFalse not_false
  | u₁ * u₂, v₁ * v₂ =>
      let _ := decidableDegLexSameLenLT u₁ v₁
      let _ := decidableDegLexSameLenLT u₂ v₂
      inferInstanceAs (Decidable
        (u₁.length < v₁.length ∨
          (u₁.length = v₁.length ∧
            (degLexSameLenLT u₁ v₁ ∨ (u₁ = v₁ ∧ degLexSameLenLT u₂ v₂)))))

/-- Decidability of `degLexLT` over a linearly ordered alphabet `X`. -/
@[expose] def decidableDegLexLT (u v : _root_.FreeMagma X) : Decidable (degLexLT u v) :=
  let _ := decidableDegLexSameLenLT u v
  inferInstanceAs (Decidable (u.length < v.length ∨ (u.length = v.length ∧ degLexSameLenLT u v)))

/-- Degree-lexicographic `LinearOrder` on `PaperLib.FreeMagma.DegLex X`, comparing word length
first and breaking ties on generators via `<` on `X` and on products `u₁ * u₂`, `v₁ * v₂`
lexicographically in `(u₁, u₂)`. -/
@[expose, instance_reducible]
def instLinearOrderDegLex : LinearOrder (DegLex X) where
  le u v := degLexLT (ofDegLex u) (ofDegLex v) ∨ u = v
  lt u v := degLexLT (ofDegLex u) (ofDegLex v)
  le_refl _ := Or.inr rfl
  le_trans u v w huv hvw := by
    rcases huv with huv | rfl
    · rcases hvw with hvw | rfl
      · exact Or.inl (degLexLT_trans huv hvw)
      · exact Or.inl huv
    · exact hvw
  lt_iff_le_not_ge u v := by
    refine ⟨fun h ↦ ⟨Or.inl h, ?_⟩,
      fun ⟨huv, hvu⟩ ↦ huv.resolve_right fun heq ↦ hvu (Or.inr heq.symm)⟩
    rintro (hvu | rfl)
    · exact degLexLT_irrefl _ (degLexLT_trans h hvu)
    · exact degLexLT_irrefl _ h
  le_antisymm u v huv hvu := by
    rcases huv with huv | rfl
    · rcases hvu with hvu | rfl
      · exact False.elim (degLexLT_irrefl _ (degLexLT_trans huv hvu))
      · rfl
    · rfl
  le_total u v := by
    rcases degLexLT_trichotomous (ofDegLex u) (ofDegLex v) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (ofDegLex.injective h))
    · exact Or.inr (Or.inl h)
  toDecidableLE u v :=
    let _ := decidableDegLexLT (ofDegLex u) (ofDegLex v)
    let _ : Decidable (u = v) := ofDegLex.injective.decidableEq u v
    inferInstanceAs (Decidable (degLexLT (ofDegLex u) (ofDegLex v) ∨ u = v))
  toDecidableLT u v := decidableDegLexLT (ofDegLex u) (ofDegLex v)
  toDecidableEq := ofDegLex.injective.decidableEq

attribute [instance] instLinearOrderDegLex

/-- Characterization of `<` on `PaperLib.FreeMagma.DegLex X` via `degLexLT`. -/
theorem degLex_lt_def {u v : DegLex X} : u < v ↔ degLexLT (ofDegLex u) (ofDegLex v) := Iff.rfl

/-- Characterization of `≤` on `PaperLib.FreeMagma.DegLex X` via `degLexLT`. -/
theorem degLex_le_def {u v : DegLex X} :
    u ≤ v ↔ degLexLT (ofDegLex u) (ofDegLex v) ∨ u = v := Iff.rfl

/-- Generators in `PaperLib.FreeMagma.DegLex X` are ordered exactly as in `X`. -/
@[simp, grind =]
theorem degLex_of_lt_of_iff {x y : X} :
    toDegLex (_root_.FreeMagma.of x) < toDegLex (_root_.FreeMagma.of y) ↔ x < y := by
  simp [degLex_lt_def, degLexLT, degLexSameLenLT]

/-- Weak comparison of generators in `PaperLib.FreeMagma.DegLex X` agrees with `≤` on `X`. -/
@[simp, grind =]
theorem degLex_of_le_of_iff {x y : X} :
    toDegLex (_root_.FreeMagma.of x) ≤ toDegLex (_root_.FreeMagma.of y) ↔ x ≤ y := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, degLex_of_lt_of_iff, toDegLex_inj]
  exact or_congr_right ⟨fun h ↦ by cases h; rfl, congrArg _root_.FreeMagma.of⟩

/-- Strict length inequality implies strict `DegLex` inequality on `FreeMagma X`. -/
theorem degLex_lt_of_length_lt {u v : _root_.FreeMagma X} (h : u.length < v.length) :
    toDegLex u < toDegLex v := Or.inl h

/-- Strict degree (`FreeMagma.length`) inequality implies strict `DegLex` inequality on
`FreeMagma X`. -/
theorem degLex_lt_of_degree_lt {u v : _root_.FreeMagma X} (h : u.length < v.length) :
    toDegLex u < toDegLex v := Or.inl h

/-- Weak `DegLex` inequality implies weak length inequality on `FreeMagma X`. -/
theorem degLex_length_le_of_le {u v : _root_.FreeMagma X} (h : toDegLex u ≤ toDegLex v) :
    u.length ≤ v.length := by
  rcases h with (hlen | ⟨hlen, _⟩) | heq
  · exact Nat.le_of_lt hlen
  · exact Nat.le_of_eq hlen
  · rw [toDegLex.injective heq]

/-- Weak `DegLex` inequality implies weak degree (`FreeMagma.length`) inequality on
`FreeMagma X`. -/
theorem degLex_degree_le_of_le {u v : _root_.FreeMagma X} (h : toDegLex u ≤ toDegLex v) :
    u.length ≤ v.length :=
  degLex_length_le_of_le h

/-- Every generator is strictly smaller in `DegLex` than every composite product. -/
theorem degLex_of_lt_mul (x : X) (v₁ v₂ : _root_.FreeMagma X) :
    toDegLex (_root_.FreeMagma.of x) < toDegLex (v₁ * v₂) :=
  degLex_lt_of_length_lt (length_of_lt_mul x v₁ v₂)

/-- No composite product is `≤` a generator in `DegLex`. -/
theorem not_degLex_mul_le_of (u₁ u₂ : _root_.FreeMagma X) (x : X) :
    ¬ toDegLex (u₁ * u₂) ≤ toDegLex (_root_.FreeMagma.of x) :=
  not_le_of_gt (degLex_of_lt_mul x u₁ u₂)

/-- Explicit characterization of strict `DegLex` inequality between composite words `u₁ * u₂` and
`v₁ * v₂`: compares total length first, then `u₁` vs `v₁`, then `u₂` vs `v₂`. -/
@[grind =]
theorem degLex_mul_lt_mul_iff {u₁ u₂ v₁ v₂ : _root_.FreeMagma X} :
    toDegLex (u₁ * u₂) < toDegLex (v₁ * v₂) ↔
      (u₁ * u₂).length < (v₁ * v₂).length ∨
        ((u₁ * u₂).length = (v₁ * v₂).length ∧
          (toDegLex u₁ < toDegLex v₁ ∨ (u₁ = v₁ ∧ toDegLex u₂ < toDegLex v₂))) := by
  change degLexLT (u₁ * u₂) (v₁ * v₂) ↔ _
  simp only [degLexLT]
  exact or_congr_right ⟨fun ⟨hlen, hsame⟩ ↦ ⟨hlen, (degLexSameLenLT_iff_degLexLT hlen).mp hsame⟩,
    fun ⟨hlen, hlex⟩ ↦ ⟨hlen, (degLexSameLenLT_iff_degLexLT hlen).mpr hlex⟩⟩

/-- Right multiplication on `FreeMagma X` is strictly monotone with respect to `DegLex`:
`toDegLex u < toDegLex v → toDegLex (u * w) < toDegLex (v * w)`. -/
theorem degLex_mul_lt_mul_left {u v : _root_.FreeMagma X} (h : toDegLex u < toDegLex v)
    (w : _root_.FreeMagma X) : toDegLex (u * w) < toDegLex (v * w) := by
  rw [degLex_mul_lt_mul_iff]
  change degLexLT u v at h
  rcases h with hlen | ⟨hlen, hsame⟩
  · exact Or.inl (by simp only [_root_.FreeMagma.length]; omega)
  · exact Or.inr ⟨by simp only [_root_.FreeMagma.length, hlen], Or.inl (Or.inr ⟨hlen, hsame⟩)⟩

/-- Left multiplication on `FreeMagma X` is strictly monotone with respect to `DegLex`:
`toDegLex u < toDegLex v → toDegLex (w * u) < toDegLex (w * v)`. -/
theorem degLex_mul_lt_mul_right {u v : _root_.FreeMagma X} (h : toDegLex u < toDegLex v)
    (w : _root_.FreeMagma X) : toDegLex (w * u) < toDegLex (w * v) := by
  rw [degLex_mul_lt_mul_iff]
  change degLexLT u v at h
  rcases h with hlen | ⟨hlen, hsame⟩
  · exact Or.inl (by simp only [_root_.FreeMagma.length]; omega)
  · exact Or.inr ⟨by simp only [_root_.FreeMagma.length, hlen],
      Or.inr ⟨rfl, Or.inr ⟨hlen, hsame⟩⟩⟩

private lemma acc_degLexLT [WellFoundedLT X] : ∀ u : _root_.FreeMagma X, Acc degLexLT u := by
  have hmain : ∀ n : ℕ, ∀ u : _root_.FreeMagma X, u.length = n → Acc degLexLT u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih_len =>
      intro u hu
      induction u generalizing n with
      | ih1 x =>
        subst hu
        refine wellFounded_lt.induction
          (C := fun z ↦ Acc degLexLT (_root_.FreeMagma.of z)) x fun x ihx ↦ ?_
        refine Acc.intro (_root_.FreeMagma.of x) fun y hy ↦ ?_
        cases y with
        | of y =>
          simp only [degLexLT, _root_.FreeMagma.length, lt_self_iff_false, false_or, true_and,
            degLexSameLenLT] at hy
          exact ihx y hy
        | mul y₁ y₂ => exact (not_degLexLT_mul_of y₁ y₂ x hy).elim
      | ih2 u₁ u₂ _ _ =>
        subst hu
        have hu₁_lt : u₁.length < (u₁ * u₂).length := by
          have := u₂.length_pos; simp only [_root_.FreeMagma.length]; omega
        have hu₂_lt : u₂.length < (u₁ * u₂).length := by
          have := u₁.length_pos; simp only [_root_.FreeMagma.length]; omega
        have hpair :
            ∀ {a : _root_.FreeMagma X}, Acc degLexLT a →
              (∀ y : _root_.FreeMagma X, y.length < a.length → Acc degLexLT y) →
              ∀ {b : _root_.FreeMagma X}, Acc degLexLT b →
                (∀ z : _root_.FreeMagma X, z.length < (a * b).length → Acc degLexLT z) →
                Acc degLexLT (a * b) := by
          intro a ha
          induction ha with
          | intro a _ iha =>
            intro hlt_a b hb
            induction hb with
            | intro b _ ihb =>
              intro hlt_ab
              refine Acc.intro (a * b) fun w hw ↦ ?_
              rcases hw with hlen | ⟨hlen, hsame⟩
              · exact hlt_ab w hlen
              · cases w with
                | of z =>
                  have := length_of_lt_mul z a b; omega
                | mul w₁ w₂ =>
                  rw [_root_.FreeMagma.mul_eq] at hlen hsame ⊢
                  rcases (degLexSameLenLT_iff_degLexLT hlen).mp hsame with hw₁ | ⟨rfl, hw₂⟩
                  · have hw₂_lt : w₂.length < (w₁ * w₂).length := by
                      have := w₁.length_pos; simp only [_root_.FreeMagma.length]; omega
                    refine iha w₁ hw₁ (fun y hy ↦ hlt_ab y ?_) (hlt_ab w₂ (hw₂_lt.trans_eq hlen))
                      (fun z hz ↦ hlt_ab z (hz.trans_eq hlen))
                    have hle :=
                      degLex_length_le_of_le (le_of_lt (show toDegLex w₁ < toDegLex a from hw₁))
                    have := b.length_pos; simp only [_root_.FreeMagma.length]; omega
                  · exact ihb w₂ hw₂ fun z hz ↦ hlt_ab z (hz.trans_eq hlen)
        exact hpair (ih_len u₁.length hu₁_lt u₁ rfl)
          (fun y hy ↦ ih_len y.length (hy.trans hu₁_lt) y rfl)
          (ih_len u₂.length hu₂_lt u₂ rfl) (fun z hz ↦ ih_len z.length hz z rfl)
  exact fun u ↦ hmain u.length u rfl

/-- When `X` is well-founded under `<`, the degree-lexicographic order on
`PaperLib.FreeMagma.DegLex X` is well-founded. -/
instance instWellFoundedLTDegLex [WellFoundedLT X] : WellFoundedLT (DegLex X) :=
  ⟨fun u ↦ InvImage.accessible ofDegLex (acc_degLexLT (ofDegLex u))⟩

/-! #### Shirshov regular words and submonomial characterization -/

/-- A non-associative word in `FreeMagma X` is **Shirshov regular** if every generator is regular
and a composite product `u * v` is regular iff both factors `u` and `v` are regular and
`toDegLex v < toDegLex u` (i.e., `u > v` in `DegLex`, after Shirshov 1954). -/
@[expose] def IsRegular : _root_.FreeMagma X → Prop
  | .of _ => True
  | u * v => IsRegular u ∧ IsRegular v ∧ toDegLex v < toDegLex u

/-- Definitional unfolding of `PaperLib.FreeMagma.IsRegular`. -/
theorem isRegular_def (w : _root_.FreeMagma X) :
    IsRegular w = match w with
      | .of _ => True
      | u * v => IsRegular u ∧ IsRegular v ∧ toDegLex v < toDegLex u := by
  cases w <;> rfl

/-- Every generator `FreeMagma.of x` is Shirshov regular. -/
@[simp]
theorem isRegular_of (x : X) : IsRegular (_root_.FreeMagma.of x) := trivial

/-- A composite word `u * v` is Shirshov regular iff `u` and `v` are regular and
`toDegLex v < toDegLex u`. -/
@[grind =]
theorem isRegular_mul_iff {u v : _root_.FreeMagma X} :
    IsRegular (u * v) ↔ IsRegular u ∧ IsRegular v ∧ toDegLex v < toDegLex u := Iff.rfl

/-- Decidability of `PaperLib.FreeMagma.IsRegular` over any `LinearOrder X`. -/
instance instDecidablePredIsRegular : DecidablePred (IsRegular (X := X))
  | .of _ => isTrue trivial
  | u * v =>
      let _ := instDecidablePredIsRegular u
      let _ := instDecidablePredIsRegular v
      inferInstanceAs (Decidable (IsRegular u ∧ IsRegular v ∧ toDegLex v < toDegLex u))

end Order

section Submonomial

/-- `Submonomial s w` holds when `s` occurs as a non-associative subword (subtree) of `w`. -/
inductive Submonomial {X : Type*} : _root_.FreeMagma X → _root_.FreeMagma X → Prop
  | refl (w : _root_.FreeMagma X) : Submonomial w w
  | left {s u v : _root_.FreeMagma X} : Submonomial s u → Submonomial s (u * v)
  | right {s u v : _root_.FreeMagma X} : Submonomial s v → Submonomial s (u * v)

@[simp, grind =]
theorem submonomial_of_iff {X : Type*} {s : _root_.FreeMagma X} {x : X} :
    Submonomial s (_root_.FreeMagma.of x) ↔ s = _root_.FreeMagma.of x :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .refl _⟩

@[simp, grind =]
theorem submonomial_mul_iff {X : Type*} {s u v : _root_.FreeMagma X} :
    Submonomial s (u * v) ↔ s = u * v ∨ Submonomial s u ∨ Submonomial s v :=
  ⟨fun h ↦ by cases h with
    | refl => exact Or.inl rfl
    | left h => exact Or.inr (Or.inl h)
    | right h => exact Or.inr (Or.inr h),
   fun h ↦ h.elim (· ▸ .refl _) (Or.elim · .left .right)⟩

/-- Transitivity of the non-associative `Submonomial` relation on `FreeMagma X`. -/
theorem Submonomial.trans {X : Type*} {a b c : _root_.FreeMagma X}
    (hab : Submonomial a b) (hbc : Submonomial b c) : Submonomial a c := by
  induction hbc with
  | refl => exact hab
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- **Submonomial characterization of Shirshov regularity**: a non-associative word `w` is regular
if and only if every product submonomial `u * v` of `w` satisfies `toDegLex v < toDegLex u`
(equivalently, `w` contains no submonomial `u * v` with `toDegLex u ≤ toDegLex v`). -/
theorem isRegular_iff_forall_submonomial {X : Type*} [LinearOrder X] {w : _root_.FreeMagma X} :
    IsRegular w ↔ ∀ u v : _root_.FreeMagma X, Submonomial (u * v) w → toDegLex v < toDegLex u := by
  induction w with
  | ih1 x =>
    simp only [isRegular_of, submonomial_of_iff, true_iff]
    intro _ _ h; nomatch h
  | ih2 w₁ w₂ ih₁ ih₂ =>
    rw [isRegular_mul_iff, ih₁, ih₂]
    refine ⟨fun ⟨h₁, h₂, hlt⟩ u v hsub ↦ ?_, fun h ↦
      ⟨fun u v hs ↦ h u v (.left hs), fun u v hs ↦ h u v (.right hs), h w₁ w₂ (.refl _)⟩⟩
    rcases submonomial_mul_iff.mp hsub with heq | hsub₁ | hsub₂
    · injection heq with hu hv; subst hu hv; exact hlt
    · exact h₁ u v hsub₁
    · exact h₂ u v hsub₂

/-- Positive benchmark in `Fin 3`: the word `((x₂ * x₁) * x₀)` (representing `(ξ₃ ξ₂) ξ₁` under
0-indexed `Fin 3`) is Shirshov regular. -/
theorem isRegular_fin3_210 :
    IsRegular ((_root_.FreeMagma.of (2 : Fin 3) * _root_.FreeMagma.of 1) *
      _root_.FreeMagma.of 0) := by
  simp only [isRegular_mul_iff, isRegular_of, degLex_of_lt_of_iff, degLex_of_lt_mul, true_and]
  decide

/-- Negative benchmark in `Fin 3`: the word `x₀ * x₁` is not Shirshov regular since `0 < 1`. -/
theorem not_isRegular_fin3_01 :
    ¬ IsRegular (_root_.FreeMagma.of (0 : Fin 3) * _root_.FreeMagma.of 1) := by
  simp [isRegular_mul_iff]

end Submonomial

end DegLex

end FreeMagma

/-! ### 2. `FreeMonoid.DegLex` monotonicity wrappers and leading-monomial linear independence -/

namespace FreeMonoid

section DegLexMonotone

variable {X : Type*} [LinearOrder X]

/-- Right concatenation on `FreeMonoid X` is strictly monotone in `FreeMonoid.DegLex X`. -/
theorem degLex_mul_lt_mul_left {u v : _root_.FreeMonoid X}
    (h : _root_.FreeMonoid.toDegLex u < _root_.FreeMonoid.toDegLex v) (w : _root_.FreeMonoid X) :
    _root_.FreeMonoid.toDegLex (u * w) < _root_.FreeMonoid.toDegLex (v * w) :=
  _root_.FreeMonoid.DegLex.mul_lt_mul_right h (_root_.FreeMonoid.toDegLex w)

/-- Left concatenation on `FreeMonoid X` is strictly monotone in `FreeMonoid.DegLex X`. -/
theorem degLex_mul_lt_mul_right {u v : _root_.FreeMonoid X}
    (h : _root_.FreeMonoid.toDegLex u < _root_.FreeMonoid.toDegLex v) (w : _root_.FreeMonoid X) :
    _root_.FreeMonoid.toDegLex (w * u) < _root_.FreeMonoid.toDegLex (w * v) :=
  _root_.FreeMonoid.DegLex.mul_lt_mul_left h (_root_.FreeMonoid.toDegLex w)

end DegLexMonotone

end FreeMonoid

namespace Finsupp

section LeadingLinearIndependent

/-- **Triangular leading-monomial linear independence over cancellative semirings**: if a family
`v : ι → (β →₀ R)` over `[Semiring R] [IsRightCancelAdd R]` admits an injective leading-exponent
map `lead : ι → β` into `[LinearOrder β]` such that `IsRightRegular (v i (lead i))` and
`v i b = 0` for all `b > lead i`, then `LinearIndependent R v`. -/
theorem linearIndependent_of_leading_isRightRegular {ι β R : Type*} [LinearOrder β]
    [Semiring R] [IsRightCancelAdd R] {v : ι → β →₀ R} {lead : ι → β}
    (hreg : ∀ i, IsRightRegular (v i (lead i)))
    (hgt : ∀ i b, lead i < b → v i b = 0)
    (hinj : Function.Injective lead) :
    LinearIndependent R v := by
  classical
  refine linearIndependent_iff'ₛ.mpr fun s f g hsum ↦ ?_
  have hfin_apply : ∀ (u : Finset ι) (h : ι → β →₀ R) (b : β),
      (∑ j ∈ u, h j) b = ∑ j ∈ u, h j b := fun u h b ↦ by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  have haux : ∀ n : ℕ, ∀ t : Finset ι, t.card = n →
      ∀ f g : ι → R, ∑ i ∈ t, f i • v i = ∑ i ∈ t, g i • v i → ∀ i ∈ t, f i = g i := by
    intro n
    induction n with
    | zero =>
      intro t ht _ _ _ i hi
      exact absurd (Finset.card_eq_zero.mp ht ▸ hi) (Finset.notMem_empty i)
    | succ n ih =>
      intro t ht f g hfg
      have himg : (t.image lead).Nonempty := (Finset.card_pos.mp (by omega)).image lead
      obtain ⟨i₀, hi₀_mem, hi₀_lead⟩ := Finset.mem_image.mp ((t.image lead).max'_mem himg)
      have hother_zero : ∀ j ∈ t.erase i₀, v j (lead i₀) = 0 := fun j hj ↦ by
        obtain ⟨hj_ne, hj_mem⟩ := Finset.mem_erase.mp hj
        have hle : lead j ≤ lead i₀ :=
          hi₀_lead ▸ Finset.le_max' (t.image lead) (lead j) (Finset.mem_image_of_mem lead hj_mem)
        exact hgt j (lead i₀) (lt_of_le_of_ne hle (fun heq ↦ hj_ne (hinj heq)))
      have heval : ∀ c : ι → R, (∑ j ∈ t, c j • v j) (lead i₀) = c i₀ * v i₀ (lead i₀) := fun c ↦ by
        rw [← Finset.add_sum_erase t _ hi₀_mem, add_apply, hfin_apply,
          Finset.sum_eq_zero (fun j hj ↦ by simp [hother_zero j hj]), add_zero,
          smul_apply, smul_eq_mul]
      have hfi₀ : f i₀ = g i₀ := hreg i₀ <| by
        simpa only [heval] using congrArg (fun u : β →₀ R ↦ u (lead i₀)) hfg
      have _ : IsLeftCancelAdd R := AddCommMagma.IsRightCancelAdd.toIsLeftCancelAdd R
      have herase_sum : ∑ j ∈ t.erase i₀, f j • v j = ∑ j ∈ t.erase i₀, g j • v j := by
        rw [← Finset.add_sum_erase t _ hi₀_mem, ← Finset.add_sum_erase t _ hi₀_mem, hfi₀] at hfg
        ext b
        exact add_left_cancel (a := (g i₀ • v i₀) b)
          (by simpa only [add_apply] using congrArg (fun u : β →₀ R ↦ u b) hfg)
      have hcard_erase : (t.erase i₀).card = n := by
        have := Finset.card_erase_of_mem hi₀_mem; omega
      intro i hi
      by_cases hi_eq : i = i₀
      · exact hi_eq ▸ hfi₀
      · exact ih (t.erase i₀) hcard_erase f g herase_sum i (Finset.mem_erase.mpr ⟨hi_eq, hi⟩)
  exact haux s.card s rfl f g hsum

/-- **Triangular leading-monomial linear independence with unit leading coefficients**: if a family
`v : ι → (β →₀ R)` over any `[Ring R]` has injective leading-monomial map `lead : ι → β` with
`IsUnit (v i (lead i))` and `v i b = 0` for all `b > lead i`, then `LinearIndependent R v`
(without requiring `[Nontrivial R]` or `[CommRing R]`). -/
theorem linearIndependent_of_leading {ι β R : Type*} [LinearOrder β] [Ring R]
    {v : ι → β →₀ R} {lead : ι → β}
    (hunit : ∀ i, IsUnit (v i (lead i)))
    (hgt : ∀ i b, lead i < b → v i b = 0)
    (hinj : Function.Injective lead) :
    LinearIndependent R v :=
  linearIndependent_of_leading_isRightRegular (fun i ↦ (hunit i).isRegular.right) hgt hinj

/-- **Monic triangular leading-monomial linear independence**: if `v : ι → (β →₀ R)` over any
`[Ring R]` satisfies `v i (lead i) = 1`, `v i b = 0` for `b > lead i`, and `Injective lead`, then
`LinearIndependent R v` unconditionally (including over the zero ring). -/
theorem linearIndependent_of_leading_one {ι β R : Type*} [LinearOrder β] [Ring R]
    {v : ι → β →₀ R} {lead : ι → β}
    (hone : ∀ i, v i (lead i) = 1)
    (hgt : ∀ i b, lead i < b → v i b = 0)
    (hinj : Function.Injective lead) :
    LinearIndependent R v :=
  linearIndependent_of_leading (fun i ↦ (hone i).symm ▸ isUnit_one) hgt hinj

end LeadingLinearIndependent

end Finsupp

/-! ### 3. `FreeAlgebra R X`: augmentation, homogeneous grading, unimodularity, and commutators -/

namespace FreeAlgebra

section AugmentationAndGrading

variable {R X : Type*} [CommSemiring R]

/-- On `FreeAlgebra R X`, the augmentation `FreeAlgebra.algebraMapInv` of `f` equals its
empty-word coefficient `FreeAlgebra.wordCoeff f 1`. -/
theorem algebraMapInv_eq_wordCoeff_one (f : _root_.FreeAlgebra R X) :
    _root_.FreeAlgebra.algebraMapInv f = _root_.FreeAlgebra.wordCoeff f 1 := by
  classical
  let εMon : MonoidAlgebra R (_root_.FreeMonoid X) →ₐ[R] R :=
    MonoidAlgebra.liftNCAlgHom (AlgHom.id R R)
      { toFun := fun w ↦ if w = 1 then 1 else 0
        map_one' := by simp
        map_mul' := fun u v ↦ by
          by_cases hu : u = 1 <;> by_cases hv : v = 1
          · subst hu hv; simp
          · subst hu; simp [hv]
          · subst hv; simp [hu]
          · have huv : u * v ≠ 1 := fun h ↦ hu <| _root_.FreeMonoid.ext <| by
              have hlen := congrArg (fun z : _root_.FreeMonoid X ↦ z.toList.length) h
              simp only [_root_.FreeMonoid.toList_mul, List.length_append,
                _root_.FreeMonoid.toList_one, List.length_nil] at hlen
              exact List.length_eq_zero_iff.mp (by omega)
            simp [hu, hv, huv] }
      (fun _ _ ↦ Commute.all _ _)
  have hcomp :
      _root_.FreeAlgebra.algebraMapInv (R := R) (X := X) =
        εMon.comp _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom := by
    ext x
    simp [_root_.FreeAlgebra.algebraMapInv, εMon, _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid,
      MonoidAlgebra.of_apply, MonoidAlgebra.liftNC_single]
  rw [hcomp, AlgHom.comp_apply, _root_.FreeAlgebra.wordCoeff_def]
  refine MonoidAlgebra.induction_linear (_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid f)
    (by simp) (fun p q hp hq ↦ by simp [hp, hq]) fun w r ↦ ?_
  simp only [εMon, MonoidAlgebra.coe_liftNCAlgHom, MonoidAlgebra.liftNC_single,
    MonoidHom.coe_mk, OneHom.coe_mk, MonoidAlgebra.coeff_single, _root_.Finsupp.single_apply]
  by_cases hw : w = 1
  · subst hw; simp
  · simp [hw, Ne.symm hw]

/-- A noncommutative polynomial `f : FreeAlgebra R X` lies in the augmentation ideal
`RingHom.ker FreeAlgebra.algebraMapInv.toRingHom` if and only if its constant term `wordCoeff f 1`
vanishes. -/
@[grind =]
theorem mem_ker_algebraMapInv_iff {f : _root_.FreeAlgebra R X} :
    f ∈ RingHom.ker (_root_.FreeAlgebra.algebraMapInv (R := R) (X := X)).toRingHom ↔
      _root_.FreeAlgebra.wordCoeff f 1 = 0 := by
  rw [RingHom.mem_ker]
  exact (algebraMapInv_eq_wordCoeff_one f).symm ▸ Iff.rfl

variable (R X) in
/-- Homogeneous word-length projection on `FreeAlgebra R X` extracting the sum of all word terms of
length `d : ℕ` via `FreeAlgebra.equivMonoidAlgebraFreeMonoid`. -/
noncomputable def wordLengthProj (d : ℕ) :
    _root_.FreeAlgebra R X →ₗ[R] _root_.FreeAlgebra R X where
  toFun f :=
    _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm <|
      MonoidAlgebra.ofCoeff
        ((_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.filter
          (fun w ↦ w.toList.length = d))
  map_add' f g := _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective <| by
    simp only [AlgEquiv.apply_symm_apply, map_add]; ext w; simp [_root_.Finsupp.filter_apply]
  map_smul' r f := _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective <| by
    simp only [AlgEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
    ext w; simp [_root_.Finsupp.filter_apply]

/-- Definitional characterization of `PaperLib.FreeAlgebra.wordLengthProj` via word
coefficients. -/
@[simp, grind =]
theorem wordCoeff_wordLengthProj (d : ℕ) (f : _root_.FreeAlgebra R X)
    (w : _root_.FreeMonoid X) :
    _root_.FreeAlgebra.wordCoeff (wordLengthProj R X d f) w =
      if w.toList.length = d then _root_.FreeAlgebra.wordCoeff f w else 0 := by
  simp [wordLengthProj, _root_.FreeAlgebra.wordCoeff_def, _root_.Finsupp.filter_apply]

/-- Definitional unfolding of `PaperLib.FreeAlgebra.wordLengthProj` on
`equivMonoidAlgebraFreeMonoid`. -/
theorem wordLengthProj_def (d : ℕ) (f : _root_.FreeAlgebra R X) :
    _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid (wordLengthProj R X d f) =
      MonoidAlgebra.ofCoeff
        ((_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.filter
          (fun w ↦ w.toList.length = d)) := by
  simp [wordLengthProj]

@[simp]
theorem wordLengthProj_one_zero :
    wordLengthProj R X 0 (1 : _root_.FreeAlgebra R X) = 1 := by
  apply _root_.FreeAlgebra.ext; intro w
  rw [wordCoeff_wordLengthProj, _root_.FreeAlgebra.wordCoeff_one]
  by_cases hw : w.toList = []
  · simp [hw]
  · simp [hw, List.length_eq_zero_iff.not.mpr hw]

@[simp]
theorem wordLengthProj_one_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    wordLengthProj R X d (1 : _root_.FreeAlgebra R X) = 0 := by
  apply _root_.FreeAlgebra.ext; intro w
  rw [wordCoeff_wordLengthProj, _root_.FreeAlgebra.wordCoeff_one, _root_.FreeAlgebra.wordCoeff_zero]
  by_cases hw : w.toList = [] <;> simp [hw, hd.symm]

@[simp]
theorem wordLengthProj_algebraMap_zero (r : R) :
    wordLengthProj R X 0 (algebraMap R (_root_.FreeAlgebra R X) r) =
      algebraMap R (_root_.FreeAlgebra R X) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, wordLengthProj_one_zero]

@[simp]
theorem wordLengthProj_algebraMap_of_ne_zero (r : R) {d : ℕ} (hd : d ≠ 0) :
    wordLengthProj R X d (algebraMap R (_root_.FreeAlgebra R X) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, wordLengthProj_one_of_ne_zero hd, smul_zero]

@[simp]
theorem wordLengthProj_ι_one (x : X) :
    wordLengthProj R X 1 (_root_.FreeAlgebra.ι R x) = _root_.FreeAlgebra.ι R x := by
  classical
  apply _root_.FreeAlgebra.ext; intro w
  rw [wordCoeff_wordLengthProj, _root_.FreeAlgebra.wordCoeff_ι]
  by_cases hw : w.toList = [x] <;> simp [hw]

@[simp]
theorem wordLengthProj_ι_of_ne_one (x : X) {d : ℕ} (hd : d ≠ 1) :
    wordLengthProj R X d (_root_.FreeAlgebra.ι R x) = 0 := by
  classical
  apply _root_.FreeAlgebra.ext; intro w
  rw [wordCoeff_wordLengthProj, _root_.FreeAlgebra.wordCoeff_ι, _root_.FreeAlgebra.wordCoeff_zero]
  by_cases hw : w.toList = [x] <;> simp [hw, hd.symm]

@[simp]
theorem wordLengthProj_idem (d : ℕ) (f : _root_.FreeAlgebra R X) :
    wordLengthProj R X d (wordLengthProj R X d f) = wordLengthProj R X d f := by
  apply _root_.FreeAlgebra.ext; intro w; simp only [wordCoeff_wordLengthProj]; split_ifs <;> rfl

/-- Word-coefficient convolution formula in `FreeAlgebra R X`: a nonzero coefficient of `f * g` at
`w` witnesses words `u, v` with `u * v = w` and `wordCoeff f u * wordCoeff g v ≠ 0`. -/
theorem exists_mul_eq_of_wordCoeff_mul_ne_zero {f g : _root_.FreeAlgebra R X}
    {w : _root_.FreeMonoid X} (hw : _root_.FreeAlgebra.wordCoeff (f * g) w ≠ 0) :
    ∃ u v : _root_.FreeMonoid X,
      u * v = w ∧ _root_.FreeAlgebra.wordCoeff f u * _root_.FreeAlgebra.wordCoeff g v ≠ 0 := by
  classical
  rw [_root_.FreeAlgebra.wordCoeff_def, map_mul, MonoidAlgebra.coeff_mul, _root_.Finsupp.sum] at hw
  obtain ⟨u, _, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [_root_.Finsupp.sum] at hsum
  obtain ⟨v, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  by_cases huv : u * v = w
  · exact ⟨u, v, huv, by simpa [huv, _root_.FreeAlgebra.wordCoeff_def] using hterm⟩
  · simp [huv] at hterm

/-- Product of homogeneous elements: if `wordLengthProj R X d₁ f = f` and
`wordLengthProj R X d₂ g = g`, then `wordLengthProj R X (d₁ + d₂) (f * g) = f * g`. -/
theorem wordLengthProj_mul_of_eq {d₁ d₂ : ℕ} {f g : _root_.FreeAlgebra R X}
    (hf : wordLengthProj R X d₁ f = f) (hg : wordLengthProj R X d₂ g = g) :
    wordLengthProj R X (d₁ + d₂) (f * g) = f * g := by
  apply _root_.FreeAlgebra.ext; intro w
  rw [wordCoeff_wordLengthProj]
  by_cases hw : w.toList.length = d₁ + d₂
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    by_contra hne
    obtain ⟨u, v, rfl, huv_ne⟩ := exists_mul_eq_of_wordCoeff_mul_ne_zero (Ne.symm hne)
    have hhom {d : ℕ} {p : _root_.FreeAlgebra R X} (hp : wordLengthProj R X d p = p)
        {z : _root_.FreeMonoid X} (hz : _root_.FreeAlgebra.wordCoeff p z ≠ 0) :
        z.toList.length = d := by
      have h1 := congrArg (fun q ↦ _root_.FreeAlgebra.wordCoeff q z) hp
      rw [wordCoeff_wordLengthProj] at h1
      by_contra hne1
      exact hz (ite_eq_right hne1 ▸ h1).symm
    exact hw (by simp [hhom hf (left_ne_zero_of_mul huv_ne),
      hhom hg (right_ne_zero_of_mul huv_ne)])

/-- Maximum word length occurring in the support of `f : FreeAlgebra R X` (`0` on `0` and
scalars). -/
noncomputable def maxWordLength (f : _root_.FreeAlgebra R X) : ℕ :=
  (_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support.sup (fun w ↦ w.toList.length)

/-- Definitional unfolding of `PaperLib.FreeAlgebra.maxWordLength`. -/
theorem maxWordLength_def (f : _root_.FreeAlgebra R X) :
    maxWordLength f =
      (_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support.sup
        (fun w ↦ w.toList.length) := by rfl

@[simp, grind =]
theorem maxWordLength_zero : maxWordLength (0 : _root_.FreeAlgebra R X) = 0 := by
  simp [maxWordLength]

@[simp, grind =]
theorem maxWordLength_algebraMap (r : R) :
    maxWordLength (algebraMap R (_root_.FreeAlgebra R X) r) = 0 := by
  rw [maxWordLength, AlgEquiv.commutes]
  refine Nat.eq_zero_of_le_zero <| Finset.sup_le fun w hw ↦ ?_
  simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, MonoidAlgebra.coeff_single, _root_.Finsupp.mem_support_single] at hw
  simp [hw.1]

@[simp, grind =]
theorem maxWordLength_one : maxWordLength (1 : _root_.FreeAlgebra R X) = 0 :=
  maxWordLength_algebraMap 1

@[simp, grind =]
theorem maxWordLength_ι [Nontrivial R] (x : X) :
    maxWordLength (_root_.FreeAlgebra.ι R x) = 1 := by
  have hx : _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid (_root_.FreeAlgebra.ι R x) =
      MonoidAlgebra.single (_root_.FreeMonoid.of x) (1 : R) := by
    simp [_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [maxWordLength, hx, MonoidAlgebra.coeff_single,
    _root_.Finsupp.support_single (_root_.FreeMonoid.of x) one_ne_zero]
  simp

/-- Every word with nonzero coefficient in `f` has length at most `maxWordLength f`. -/
theorem length_le_maxWordLength_of_wordCoeff_ne_zero {f : _root_.FreeAlgebra R X}
    {w : _root_.FreeMonoid X} (hw : _root_.FreeAlgebra.wordCoeff f w ≠ 0) :
    w.toList.length ≤ maxWordLength f :=
  Finset.le_sup (f := fun u : _root_.FreeMonoid X ↦ u.toList.length)
    (_root_.Finsupp.mem_support_iff.mpr hw)

/-- Word coefficients vanish strictly above `maxWordLength f`. -/
theorem wordCoeff_eq_zero_of_maxWordLength_lt {f : _root_.FreeAlgebra R X}
    {w : _root_.FreeMonoid X} (h : maxWordLength f < w.toList.length) :
    _root_.FreeAlgebra.wordCoeff f w = 0 := by
  by_contra hw
  exact Nat.not_lt.mpr (length_le_maxWordLength_of_wordCoeff_ne_zero hw) h

/-- Every nonzero polynomial `f : FreeAlgebra R X` attains `maxWordLength f` at some word with
nonzero coefficient. -/
theorem exists_wordCoeff_ne_zero_length_eq_maxWordLength {f : _root_.FreeAlgebra R X}
    (hf : f ≠ 0) :
    ∃ w : _root_.FreeMonoid X,
      _root_.FreeAlgebra.wordCoeff f w ≠ 0 ∧ w.toList.length = maxWordLength f := by
  have hsupp : (_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support.Nonempty :=
    _root_.Finsupp.support_nonempty_iff.mpr fun h0 ↦
      hf (_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
        (by simpa using MonoidAlgebra.coeff_inj.mp h0))
  obtain ⟨w, hw, hsup⟩ :=
    Finset.exists_mem_eq_sup _ hsupp (fun u : _root_.FreeMonoid X ↦ u.toList.length)
  exact ⟨w, _root_.Finsupp.mem_support_iff.mp hw, hsup.symm⟩

/-- Subadditivity (ultrametric bound) of `maxWordLength` under addition on `FreeAlgebra R X`. -/
theorem maxWordLength_add_le (f g : _root_.FreeAlgebra R X) :
    maxWordLength (f + g) ≤ max (maxWordLength f) (maxWordLength g) := by
  refine Finset.sup_le fun w hw ↦ ?_
  have hne : _root_.FreeAlgebra.wordCoeff (f + g) w ≠ 0 := _root_.Finsupp.mem_support_iff.mp hw
  rw [_root_.FreeAlgebra.wordCoeff_add] at hne
  by_cases hfw : _root_.FreeAlgebra.wordCoeff f w = 0
  · exact le_trans (length_le_maxWordLength_of_wordCoeff_ne_zero
      (fun hg ↦ hne (by simp [hfw, hg]))) (le_max_right _ _)
  · exact le_trans (length_le_maxWordLength_of_wordCoeff_ne_zero hfw) (le_max_left _ _)

/-- Top homogeneous component multiplicativity: for any `d₁ ≥ maxWordLength f` and
`d₂ ≥ maxWordLength g`, the homogeneous projection of `f * g` in degree `d₁ + d₂` equals the
product of the homogeneous projections in degrees `d₁` and `d₂`. -/
theorem wordLengthProj_mul_of_maxWordLength_le {d₁ d₂ : ℕ} {f g : _root_.FreeAlgebra R X}
    (hf : maxWordLength f ≤ d₁) (hg : maxWordLength g ≤ d₂) :
    wordLengthProj R X (d₁ + d₂) (f * g) =
      wordLengthProj R X d₁ f * wordLengthProj R X d₂ g := by
  classical
  apply _root_.FreeAlgebra.ext; intro w
  rw [wordCoeff_wordLengthProj]
  by_cases hw : w.toList.length = d₁ + d₂
  · simp only [hw, ↓reduceIte, _root_.FreeAlgebra.wordCoeff_def, map_mul, MonoidAlgebra.coeff_mul]
    let p₁ := _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid (wordLengthProj R X d₁ f)
    let p₂ := _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid (wordLengthProj R X d₂ g)
    let q₁ := _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid f
    let q₂ := _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid g
    change q₁.coeff.sum (fun u a ↦ q₂.coeff.sum (fun v b ↦ if u * v = w then a * b else 0)) =
      p₁.coeff.sum (fun u a ↦ p₂.coeff.sum (fun v b ↦ if u * v = w then a * b else 0))
    have hsub {d : ℕ} (q : _root_.FreeAlgebra R X) :
        (_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid (wordLengthProj R X d q)).coeff.support ⊆
          (_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid q).coeff.support := fun u hu ↦ by
      have hne : _root_.FreeAlgebra.wordCoeff (wordLengthProj R X d q) u ≠ 0 :=
        _root_.Finsupp.mem_support_iff.mp hu
      rw [wordCoeff_wordLengthProj] at hne
      have hqu : _root_.FreeAlgebra.wordCoeff q u ≠ 0 := by by_contra h0; simp [h0] at hne
      exact _root_.Finsupp.mem_support_iff.mpr hqu
    rw [_root_.Finsupp.sum_of_support_subset p₁.coeff (hsub f) _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [_root_.Finsupp.sum_of_support_subset p₂.coeff (hsub g) _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    by_cases huv : u * v = w
    · have hu_le :=
        (length_le_maxWordLength_of_wordCoeff_ne_zero
          (_root_.Finsupp.mem_support_iff.mp hu)).trans hf
      have hv_le :=
        (length_le_maxWordLength_of_wordCoeff_ne_zero
          (_root_.Finsupp.mem_support_iff.mp hv)).trans hg
      have hsum_len : u.toList.length + v.toList.length = d₁ + d₂ := by simpa [← huv] using hw
      have hu_eq : u.toList.length = d₁ := by omega
      have hv_eq : v.toList.length = d₂ := by omega
      have hp₁_u : p₁.coeff u = q₁.coeff u := by
        simpa [p₁, q₁, _root_.FreeAlgebra.wordCoeff_def, hu_eq] using
          wordCoeff_wordLengthProj d₁ f u
      have hp₂_v : p₂.coeff v = q₂.coeff v := by
        simpa [p₂, q₂, _root_.FreeAlgebra.wordCoeff_def, hv_eq] using
          wordCoeff_wordLengthProj d₂ g v
      rw [hp₁_u, hp₂_v]
    · simp [huv]
  · simp only [hw, ↓reduceIte]
    have h0 := congrArg (fun p ↦ _root_.FreeAlgebra.wordCoeff p w)
      (wordLengthProj_mul_of_eq (wordLengthProj_idem d₁ f) (wordLengthProj_idem d₂ g))
    rw [wordCoeff_wordLengthProj, ite_eq_right hw] at h0
    exact h0

/-- Nonzero polynomial characterization via its top homogeneous projection: `f ≠ 0` iff
`wordLengthProj R X (maxWordLength f) f ≠ 0`. -/
theorem wordLengthProj_maxWordLength_ne_zero {f : _root_.FreeAlgebra R X} (hf : f ≠ 0) :
    wordLengthProj R X (maxWordLength f) f ≠ 0 := by
  obtain ⟨w, hw_ne, hw_len⟩ := exists_wordCoeff_ne_zero_length_eq_maxWordLength hf
  intro h0
  have := congrArg (fun p ↦ _root_.FreeAlgebra.wordCoeff p w) h0
  simp [hw_len, hw_ne] at this

end AugmentationAndGrading

section RingAndDomain

variable {R X : Type*} [CommRing R]

@[simp, grind =]
theorem maxWordLength_neg (f : _root_.FreeAlgebra R X) :
    maxWordLength (-f) = maxWordLength f := by
  simp [maxWordLength]

/-- Ultrametric bound on `maxWordLength` under subtraction on `FreeAlgebra R X`. -/
theorem maxWordLength_sub_le (f g : _root_.FreeAlgebra R X) :
    maxWordLength (f - g) ≤ max (maxWordLength f) (maxWordLength g) := by
  simpa [sub_eq_add_neg] using maxWordLength_add_le f (-g)

/-- Exact degree additivity of `maxWordLength` over `[NoZeroDivisors R]`: for nonzero
`f, g : FreeAlgebra R X`, `maxWordLength (f * g) = maxWordLength f + maxWordLength g`. -/
theorem maxWordLength_mul [NoZeroDivisors R] {f g : _root_.FreeAlgebra R X}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    maxWordLength (f * g) = maxWordLength f + maxWordLength g := by
  apply le_antisymm
  · refine Finset.sup_le fun w hw ↦ ?_
    obtain ⟨u, v, rfl, huv_ne⟩ :=
      exists_mul_eq_of_wordCoeff_mul_ne_zero (_root_.Finsupp.mem_support_iff.mp hw)
    have hu := length_le_maxWordLength_of_wordCoeff_ne_zero (left_ne_zero_of_mul huv_ne)
    have hv := length_le_maxWordLength_of_wordCoeff_ne_zero (right_ne_zero_of_mul huv_ne)
    simp only [_root_.FreeMonoid.toList_mul, List.length_append]; omega
  · have hprod_ne :
        wordLengthProj R X (maxWordLength f) f *
          wordLengthProj R X (maxWordLength g) g ≠ 0 :=
      mul_ne_zero (wordLengthProj_maxWordLength_ne_zero hf)
        (wordLengthProj_maxWordLength_ne_zero hg)
    rw [← wordLengthProj_mul_of_maxWordLength_le le_rfl le_rfl] at hprod_ne
    by_contra hlt
    refine hprod_ne (_root_.FreeAlgebra.ext fun w ↦ ?_)
    rw [wordCoeff_wordLengthProj, _root_.FreeAlgebra.wordCoeff_zero]
    split_ifs with hw
    · exact wordCoeff_eq_zero_of_maxWordLength_lt (by omega)
    · rfl

private lemma maxWordLength_one_add_of_mem_ker [Nontrivial R] {f : _root_.FreeAlgebra R X}
    (hf : f ∈ RingHom.ker (_root_.FreeAlgebra.algebraMapInv (R := R) (X := X)).toRingHom)
    (hf0 : f ≠ 0) :
    1 + f ≠ 0 ∧ 0 < maxWordLength f ∧ maxWordLength (1 + f) = maxWordLength f := by
  have h1f_ne : 1 + f ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (_root_.FreeAlgebra.algebraMapInv (R := R) (X := X)) h0
    have hf_aug : _root_.FreeAlgebra.algebraMapInv f = 0 := RingHom.mem_ker.mp hf
    rw [map_add, map_one, hf_aug, add_zero, map_zero] at h1
    exact one_ne_zero h1
  obtain ⟨w, hw_ne, hw_len⟩ := exists_wordCoeff_ne_zero_length_eq_maxWordLength hf0
  have hw_ne_one : w ≠ 1 := fun hw1 ↦ hw_ne (hw1 ▸ mem_ker_algebraMapInv_iff.mp hf)
  have hw_pos : 0 < w.toList.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hw_ne_one (_root_.FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
  have hw_nil : w.toList ≠ [] := fun hnil ↦ by simp [hnil] at hw_pos
  refine ⟨h1f_ne, by omega, le_antisymm ?_ ?_⟩
  · refine (maxWordLength_add_le (1 : _root_.FreeAlgebra R X) f).trans ?_
    rw [maxWordLength_one (R := R) (X := X), Nat.zero_max]
  · have hw_1f : _root_.FreeAlgebra.wordCoeff (1 + f) w ≠ 0 := by
      rw [_root_.FreeAlgebra.wordCoeff_add, _root_.FreeAlgebra.wordCoeff_one]
      simpa [hw_nil] using hw_ne
    exact hw_len ▸ length_le_maxWordLength_of_wordCoeff_ne_zero hw_1f

/-- Over a domain, if `f ∈ RingHom.ker FreeAlgebra.algebraMapInv.toRingHom` and `1 + f` is
right-invertible (`(1 + f) * g = 1`), then `f = 0`. -/
theorem eq_zero_of_mem_ker_algebraMapInv_of_one_add_mul_eq_one [Nontrivial R] [NoZeroDivisors R]
    {f g : _root_.FreeAlgebra R X}
    (hf : f ∈ RingHom.ker (_root_.FreeAlgebra.algebraMapInv (R := R) (X := X)).toRingHom)
    (hfg : (1 + f) * g = 1) : f = 0 := by
  by_contra hf0
  obtain ⟨h1f_ne, hf_pos, hlen_1f⟩ := maxWordLength_one_add_of_mem_ker hf hf0
  have hg_ne : g ≠ 0 := fun hg0 ↦
    (one_ne_zero (α := _root_.FreeAlgebra R X)) (by simpa [hg0] using hfg.symm)
  have hlen_eq := congrArg maxWordLength hfg
  rw [maxWordLength_mul h1f_ne hg_ne, hlen_1f, maxWordLength_one (R := R) (X := X)] at hlen_eq
  omega

/-- Over a domain, if `f ∈ RingHom.ker FreeAlgebra.algebraMapInv.toRingHom` and `1 + f` is
left-invertible (`g * (1 + f) = 1`), then `f = 0`. -/
theorem eq_zero_of_mem_ker_algebraMapInv_of_mul_one_add_eq_one [Nontrivial R] [NoZeroDivisors R]
    {f g : _root_.FreeAlgebra R X}
    (hf : f ∈ RingHom.ker (_root_.FreeAlgebra.algebraMapInv (R := R) (X := X)).toRingHom)
    (hgf : g * (1 + f) = 1) : f = 0 := by
  by_contra hf0
  obtain ⟨h1f_ne, hf_pos, hlen_1f⟩ := maxWordLength_one_add_of_mem_ker hf hf0
  have hg_ne : g ≠ 0 := fun hg0 ↦
    (one_ne_zero (α := _root_.FreeAlgebra R X)) (by simpa [hg0] using hgf.symm)
  have hlen_eq := congrArg maxWordLength hgf
  rw [maxWordLength_mul hg_ne h1f_ne, hlen_1f, maxWordLength_one (R := R) (X := X)] at hlen_eq
  omega

private lemma wordCoeff_mul_ι_self (u : _root_.FreeAlgebra R X) (x : X) (w : _root_.FreeMonoid X) :
    _root_.FreeAlgebra.wordCoeff (u * _root_.FreeAlgebra.ι R x) (w * _root_.FreeMonoid.of x) =
      _root_.FreeAlgebra.wordCoeff u w := by
  classical
  have hx : _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid (_root_.FreeAlgebra.ι R x) =
      MonoidAlgebra.single (_root_.FreeMonoid.of x) (1 : R) := by
    simp [_root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [_root_.FreeAlgebra.wordCoeff_def, map_mul _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid, hx,
    MonoidAlgebra.coeff_mul_single_eq_coeff_mul w
      (fun m' _ ↦ mul_right_cancel_iff (a := _root_.FreeMonoid.of x)),
    mul_one, _root_.FreeAlgebra.wordCoeff_def]

private lemma wordCoeff_mul_ι_eq_zero_of_ne (u : _root_.FreeAlgebra R X) {x₁ x₂ : X}
    (hne : x₁ ≠ x₂) (w : _root_.FreeMonoid X) :
    _root_.FreeAlgebra.wordCoeff (u * _root_.FreeAlgebra.ι R x₂)
      (w * _root_.FreeMonoid.of x₁) = 0 := by
  classical
  by_contra h0
  obtain ⟨a, b, hab, hab_ne⟩ := exists_mul_eq_of_wordCoeff_mul_ne_zero h0
  have hb_ne : _root_.FreeAlgebra.wordCoeff (_root_.FreeAlgebra.ι R x₂) b ≠ 0 :=
    right_ne_zero_of_mul hab_ne
  rw [_root_.FreeAlgebra.wordCoeff_ι] at hb_ne
  have hb_eq : b.toList = [x₂] := by by_contra h; simp [h] at hb_ne
  have hlist := congrArg _root_.FreeMonoid.toList hab
  rw [_root_.FreeMonoid.toList_mul, _root_.FreeMonoid.toList_mul, hb_eq,
    _root_.FreeMonoid.toList_of] at hlist
  exact hne (List.singleton_inj.mp (List.append_inj_right' hlist (by simp))).symm

/-- Right-multiplication independence of distinct generators in `FreeAlgebra R X`: for `x₁ ≠ x₂ : X`
and `u₁ u₂ : FreeAlgebra R X`, `u₁ * ι R x₁ = u₂ * ι R x₂ ↔ u₁ = 0 ∧ u₂ = 0`. -/
theorem mul_ι_eq_mul_ι_iff {x₁ x₂ : X} (hne : x₁ ≠ x₂)
    {u₁ u₂ : _root_.FreeAlgebra R X} :
    u₁ * _root_.FreeAlgebra.ι R x₁ = u₂ * _root_.FreeAlgebra.ι R x₂ ↔ u₁ = 0 ∧ u₂ = 0 := by
  refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  · apply _root_.FreeAlgebra.ext; intro w
    have h := congrArg (fun p ↦ _root_.FreeAlgebra.wordCoeff p (w * _root_.FreeMonoid.of x₁)) heq
    rw [wordCoeff_mul_ι_self, wordCoeff_mul_ι_eq_zero_of_ne u₂ hne] at h
    rw [_root_.FreeAlgebra.wordCoeff_zero]
    exact h
  · apply _root_.FreeAlgebra.ext; intro w
    have h :=
      congrArg (fun p ↦ _root_.FreeAlgebra.wordCoeff p (w * _root_.FreeMonoid.of x₂)) heq.symm
    rw [wordCoeff_mul_ι_self, wordCoeff_mul_ι_eq_zero_of_ne u₁ hne.symm] at h
    rw [_root_.FreeAlgebra.wordCoeff_zero]
    exact h

/-- **Left-unimodularity obstruction in `FreeAlgebra R X`**: over a domain `[NoZeroDivisors R]`,
if `x₁ ≠ x₂ : X` and the column `(1 + ι R x₂ * h, - ι R x₁ * h)` is left-unimodular via
`u₁ * (1 + ι R x₂ * h) + u₂ * (-(ι R x₁ * h)) = 1`, then `h = 0`. -/
theorem eq_zero_of_unimodular_one_add_ι_mul [Nontrivial R] [NoZeroDivisors R]
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) {u₁ u₂ h : _root_.FreeAlgebra R X}
    (hunimod :
      u₁ * (1 + _root_.FreeAlgebra.ι R x₂ * h) + u₂ * (-(_root_.FreeAlgebra.ι R x₁ * h)) = 1) :
    h = 0 := by
  by_contra hh
  have hrel :
      u₁ - 1 = (u₂ * _root_.FreeAlgebra.ι R x₁ - u₁ * _root_.FreeAlgebra.ι R x₂) * h := by
    calc
      u₁ - 1 =
          u₁ - (u₁ * (1 + _root_.FreeAlgebra.ι R x₂ * h) +
            u₂ * (-(_root_.FreeAlgebra.ι R x₁ * h))) := by
        rw [hunimod]
      _ = u₁ - (u₁ + u₁ * _root_.FreeAlgebra.ι R x₂ * h -
            u₂ * _root_.FreeAlgebra.ι R x₁ * h) := by
        simp [mul_add, mul_assoc, sub_eq_add_neg]
      _ = u₂ * _root_.FreeAlgebra.ι R x₁ * h - u₁ * _root_.FreeAlgebra.ι R x₂ * h := by abel
      _ = (u₂ * _root_.FreeAlgebra.ι R x₁ - u₁ * _root_.FreeAlgebra.ι R x₂) * h := by
        rw [sub_mul]
  let d : _root_.FreeAlgebra R X :=
    u₂ * _root_.FreeAlgebra.ι R x₁ - u₁ * _root_.FreeAlgebra.ι R x₂
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    obtain ⟨_, hu₁0⟩ := (mul_ι_eq_mul_ι_iff hne).mp (sub_eq_zero.mp hd0)
    rw [show u₂ * _root_.FreeAlgebra.ι R x₁ - u₁ * _root_.FreeAlgebra.ι R x₂ = 0 from hd0,
      zero_mul, hu₁0, zero_sub] at hrel
    exact one_ne_zero (neg_eq_zero.mp hrel)
  let M : ℕ := max (maxWordLength u₁) (maxWordLength u₂)
  have hlhs_le : maxWordLength (u₁ - 1) ≤ M := by
    refine (maxWordLength_sub_le u₁ 1).trans ?_
    rw [maxWordLength_one, Nat.max_zero]
    exact le_max_left _ _
  have hd_ge : M + 1 ≤ maxWordLength d := by
    by_cases hu_both : u₁ = 0 ∧ u₂ = 0
    · rcases hu_both with ⟨rfl, rfl⟩; exact absurd (by simp [d]) hd_ne
    · by_cases hcmp : maxWordLength u₁ ≤ maxWordLength u₂
      · by_cases hu₂0 : u₂ = 0
        · subst hu₂0
          rw [maxWordLength_zero, Nat.le_zero] at hcmp
          obtain ⟨w, hw_ne, hw_len⟩ := exists_wordCoeff_ne_zero_length_eq_maxWordLength
            (fun hu₁0 ↦ hu_both ⟨hu₁0, rfl⟩)
          have hw1 : w = 1 :=
            _root_.FreeMonoid.ext (List.length_eq_zero_iff.mp (hcmp ▸ hw_len))
          subst hw1
          have hd_coeff : _root_.FreeAlgebra.wordCoeff d (_root_.FreeMonoid.of x₂) ≠ 0 := by
            have hself := wordCoeff_mul_ι_self u₁ x₂ 1
            simp only [d, zero_mul, zero_sub, _root_.FreeAlgebra.wordCoeff_neg,
              one_mul] at hself ⊢
            exact neg_ne_zero.mpr (hself ▸ hw_ne)
          have hM0 : M = 0 := by simp [M, hcmp]
          rw [hM0]; simpa using length_le_maxWordLength_of_wordCoeff_ne_zero hd_coeff
        · obtain ⟨w, hw_ne, hw_len⟩ := exists_wordCoeff_ne_zero_length_eq_maxWordLength hu₂0
          have hd_w : _root_.FreeAlgebra.wordCoeff d (w * _root_.FreeMonoid.of x₁) ≠ 0 := by
            simp only [d, _root_.FreeAlgebra.wordCoeff_sub, wordCoeff_mul_ι_self,
              wordCoeff_mul_ι_eq_zero_of_ne u₁ hne, sub_zero]
            exact hw_ne
          have hlen_w : (w * _root_.FreeMonoid.of x₁).toList.length = M + 1 := by
            simp [M, max_eq_right hcmp, hw_len]
          exact hlen_w ▸ length_le_maxWordLength_of_wordCoeff_ne_zero hd_w
      · push Not at hcmp
        have hu₁_ne : u₁ ≠ 0 := by rintro rfl; simp at hcmp
        obtain ⟨w, hw_ne, hw_len⟩ := exists_wordCoeff_ne_zero_length_eq_maxWordLength hu₁_ne
        have hd_w : _root_.FreeAlgebra.wordCoeff d (w * _root_.FreeMonoid.of x₂) ≠ 0 := by
          simp only [d, _root_.FreeAlgebra.wordCoeff_sub, wordCoeff_mul_ι_self,
            wordCoeff_mul_ι_eq_zero_of_ne u₂ hne.symm, zero_sub, neg_ne_zero]
          exact hw_ne
        have hlen_w : (w * _root_.FreeMonoid.of x₂).toList.length = M + 1 := by
          simp [M, max_eq_left (le_of_lt hcmp), hw_len]
        exact hlen_w ▸ length_le_maxWordLength_of_wordCoeff_ne_zero hd_w
  have hrhs_eq : maxWordLength (d * h) = maxWordLength d + maxWordLength h :=
    maxWordLength_mul hd_ne hh
  have hlen_rel : maxWordLength (u₁ - 1) = maxWordLength (d * h) := congrArg maxWordLength hrel
  omega

/-! #### Generator non-membership in `TauCeti.commutatorSubmodule` on `FreeAlgebra R X` -/

/-- Every length-`1` word coefficient `wordCoeff c (FreeMonoid.of x)` vanishes on the commutator
submodule `TauCeti.commutatorSubmodule R (FreeAlgebra R X)`. -/
theorem wordCoeff_of_eq_of_mem_commutatorSubmodule {c : _root_.FreeAlgebra R X}
    (hc : c ∈ TauCeti.commutatorSubmodule R (_root_.FreeAlgebra R X)) (x : X) :
    _root_.FreeAlgebra.wordCoeff c (_root_.FreeMonoid.of x) = 0 := by
  refine TauCeti.commutatorSubmodule_induction ?_
    (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hc
  intro u v
  rw [_root_.FreeAlgebra.wordCoeff_sub, sub_eq_zero]
  classical
  rw [_root_.FreeAlgebra.wordCoeff_def, _root_.FreeAlgebra.wordCoeff_def, map_mul, map_mul,
    MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
  let U := _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid u
  let V := _root_.FreeAlgebra.equivMonoidAlgebraFreeMonoid v
  change U.coeff.sum (fun w₁ a ↦ V.coeff.sum (fun w₂ b ↦
      if w₁ * w₂ = _root_.FreeMonoid.of x then a * b else 0)) =
    V.coeff.sum (fun w₂ b ↦ U.coeff.sum (fun w₁ a ↦
      if w₂ * w₁ = _root_.FreeMonoid.of x then b * a else 0))
  rw [_root_.Finsupp.sum_comm]
  refine _root_.Finsupp.sum_congr fun w₁ _ ↦ _root_.Finsupp.sum_congr fun w₂ _ ↦ ?_
  have aux : ∀ a b : _root_.FreeMonoid X,
      a * b = _root_.FreeMonoid.of x → b * a = _root_.FreeMonoid.of x := by
    intro a b hab
    have hlen := congrArg (fun z : _root_.FreeMonoid X ↦ z.toList.length) hab
    simp only [_root_.FreeMonoid.toList_mul, List.length_append, _root_.FreeMonoid.toList_of,
      List.length_singleton] at hlen
    rcases (show a.toList.length = 0 ∨ b.toList.length = 0 by omega) with ha0 | hb0
    · simpa [_root_.FreeMonoid.ext (List.length_eq_zero_iff.mp ha0)] using hab
    · simpa [_root_.FreeMonoid.ext (List.length_eq_zero_iff.mp hb0)] using hab
  have hswap : w₁ * w₂ = _root_.FreeMonoid.of x ↔ w₂ * w₁ = _root_.FreeMonoid.of x :=
    ⟨aux w₁ w₂, aux w₂ w₁⟩
  by_cases h1 : w₁ * w₂ = _root_.FreeMonoid.of x
  · simp [h1, hswap.mp h1, mul_comm]
  · simp [h1, hswap.not.mp h1]

/-- Over a nontrivial commutative ring `R`, no generator `FreeAlgebra.ι R x` belongs to the
commutator submodule `TauCeti.commutatorSubmodule R (FreeAlgebra R X)`. -/
theorem ι_notMem_commutatorSubmodule [Nontrivial R] (x : X) :
    _root_.FreeAlgebra.ι R x ∉ TauCeti.commutatorSubmodule R (_root_.FreeAlgebra R X) := fun hx ↦
  one_ne_zero
    (_root_.FreeAlgebra.wordCoeff_ι_self (R := R) x ▸
      wordCoeff_of_eq_of_mem_commutatorSubmodule hx x)

/-- Over a nontrivial commutative ring `R`, `- FreeAlgebra.ι R x` never belongs to
`TauCeti.commutatorSubmodule R (FreeAlgebra R X)`. -/
theorem neg_ι_notMem_commutatorSubmodule [Nontrivial R] (x : X) :
    -_root_.FreeAlgebra.ι R x ∉ TauCeti.commutatorSubmodule R (_root_.FreeAlgebra R X) := fun hx ↦
  ι_notMem_commutatorSubmodule x (neg_neg (_root_.FreeAlgebra.ι R x) ▸ Submodule.neg_mem _ hx)

end RingAndDomain

end FreeAlgebra

namespace Matrix

/-- Cyclic invariance of matrix traces modulo `TauCeti.commutatorSubmodule`: for matrices
`A : Matrix m n S` and `B : Matrix n m S` over a `k`-module non-unital non-associative ring `S`,
`trace (A * B) - trace (B * A)` lies in `TauCeti.commutatorSubmodule k S`. -/
theorem trace_mul_sub_trace_mul_mem_commutatorSubmodule {k S m n : Type*} [Semiring k]
    [NonUnitalNonAssocRing S] [Module k S] [Fintype m] [Fintype n]
    (A : _root_.Matrix m n S) (B : _root_.Matrix n m S) :
    _root_.Matrix.trace (A * B) - _root_.Matrix.trace (B * A) ∈
      TauCeti.commutatorSubmodule k S := by
  simp only [_root_.Matrix.trace, _root_.Matrix.diag_apply, _root_.Matrix.mul_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ B i j * A j i),
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun j _ ↦
    TauCeti.mul_sub_mul_mem_commutatorSubmodule k S (A i j) (B j i)

/-- Cyclic invariance of matrix traces in the cyclic quotient `TauCeti.cyclicQuotient k S`:
for `A : Matrix m n S` and `B : Matrix n m S`, `trace (A * B)` and `trace (B * A)` have equal
images under `(TauCeti.commutatorSubmodule k S).mkQ`. -/
theorem mkQ_commutatorSubmodule_trace_mul_comm {k S m n : Type*} [Ring k]
    [NonUnitalNonAssocRing S] [Module k S] [Fintype m] [Fintype n]
    (A : _root_.Matrix m n S) (B : _root_.Matrix n m S) :
    (TauCeti.commutatorSubmodule k S).mkQ (_root_.Matrix.trace (A * B)) =
      (TauCeti.commutatorSubmodule k S).mkQ (_root_.Matrix.trace (B * A)) := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact trace_mul_sub_trace_mul_mem_commutatorSubmodule A B

end Matrix

end PaperLib

end
