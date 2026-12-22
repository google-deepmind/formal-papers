module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Fintype.Perm

/-!
# Free Associative Polynomials, Word Coefficients, and Multilinear Polynomials

This module develops word-level coordinate extraction, functorial variable renaming,
disjoint-alphabet multiplication, word-reversing opposite duality, homogeneous multilinear
polynomials, and the degree-`2` commutator polynomial in `FreeAlgebra R X`:

1. **Word coefficients and unit-coefficient polynomials (`FreeAlgebra.wordCoeff`,
   `FreeAlgebra.HasUnitWordCoeff`)**: word-level coordinate extraction via
   `FreeAlgebra.equivMonoidAlgebraFreeMonoid`, extensionality, and unit-coefficient non-degeneracy
   (with equivalence to `f ≠ 0` over fields).
2. **Variable renaming and disjoint-alphabet products (`FreeAlgebra.rename`)**: functorial
   renaming `FreeAlgebra R X →ₐ[R] FreeAlgebra R Y`, preservation of word coefficients under
   injective renaming, and coefficient factorization for disjoint-alphabet products
   `rename (Fin.castAdd n) f * rename (Fin.natAdd m) g`.
3. **Opposite equivalence, multilinear, and commutator polynomials (`FreeAlgebra.reverseOpEquiv`,
   `FreeAlgebra.multilinearPoly`, `FreeAlgebra.commutatorPoly`)**: canonical word-reversing
   isomorphism `FreeAlgebra R X ≃ₐ[R] (FreeAlgebra R X)ᵐᵒᵖ`, permutation multilinear polynomials
   of degree `d`, and the degree-`2` commutator polynomial $X_0 X_1 - X_1 X_0$.

## Main declarations

- `FreeAlgebra.wordCoeff`, `FreeAlgebra.HasUnitWordCoeff`,
  `FreeAlgebra.hasUnitWordCoeff_iff_ne_zero`, `FreeAlgebra.not_hasUnitWordCoeff_two_smul_ι_int`.
- `FreeAlgebra.rename`, `FreeAlgebra.wordCoeff_rename_of_injective`,
  `FreeAlgebra.wordCoeff_rename_castAdd_mul_rename_natAdd`,
  `FreeAlgebra.HasUnitWordCoeff.rename_castAdd_mul_rename_natAdd`.
- `FreeAlgebra.reverseOpEquiv`, `FreeAlgebra.wordCoeff_unop_reverseOpEquiv`,
  `FreeAlgebra.hasUnitWordCoeff_unop_reverseOpEquiv_iff`.
- `FreeAlgebra.multilinearPoly`, `FreeAlgebra.wordCoeff_multilinearPoly_ofFn`,
  `FreeAlgebra.hasUnitWordCoeff_multilinearPoly_iff`, `FreeAlgebra.commutatorPoly`,
  `FreeAlgebra.hasUnitWordCoeff_commutatorPoly`.
-/

@[expose] public section

namespace FreeAlgebra

/-! ### 1. Word coefficients and unit-coefficient polynomials -/

section WordCoeff

variable {R X : Type*} [CommSemiring R]

/-- The scalar coefficient of a free-monoid word `w : FreeMonoid X` in `f : FreeAlgebra R X`,
extracted via `FreeAlgebra.equivMonoidAlgebraFreeMonoid`. -/
noncomputable def wordCoeff (f : FreeAlgebra R X) (w : FreeMonoid X) : R :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff w

/-- Definitional characterization of `FreeAlgebra.wordCoeff` via
`FreeAlgebra.equivMonoidAlgebraFreeMonoid`. -/
theorem wordCoeff_def (f : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff f w = (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff w := rfl

/-- Every word coefficient of `0 : FreeAlgebra R X` is `0`. -/
@[simp, grind =]
theorem wordCoeff_zero (w : FreeMonoid X) : wordCoeff (0 : FreeAlgebra R X) w = 0 := by
  simp [wordCoeff]

/-- Word coefficients are additive in `FreeAlgebra R X`. -/
@[simp, grind =]
theorem wordCoeff_add (f g : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (f + g) w = wordCoeff f w + wordCoeff g w := by
  simp [wordCoeff]

/-- Word coefficients are homogeneous under `R`-scalar multiplication. -/
@[simp, grind =]
theorem wordCoeff_smul (r : R) (f : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (r • f) w = r • wordCoeff f w := by
  simp [wordCoeff]

/-- Word coefficients commute with finite sums in `FreeAlgebra R X`. -/
@[simp, grind =]
theorem wordCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (∑ i ∈ s, f i) w = ∑ i ∈ s, wordCoeff (f i) w := by
  simp [wordCoeff]

/-- Word coefficient of a scalar `algebraMap R (FreeAlgebra R X) r` at `w`: equals `r` on the
empty word and `0` otherwise. -/
@[simp, grind =]
theorem wordCoeff_algebraMap (r : R) (w : FreeMonoid X) :
    wordCoeff (algebraMap R (FreeAlgebra R X) r) w = if w.toList = [] then r else 0 := by
  let _ : DecidableEq (FreeMonoid X) := Classical.decEq _
  rw [wordCoeff, AlgEquiv.commutes]
  simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h1 : (w = (1 : FreeMonoid X)) ↔ w.toList = [] := by
    rw [FreeMonoid.ext_iff, FreeMonoid.toList_one]
  by_cases hw : w.toList = [] <;> simp [h1, hw]

/-- The empty-word coefficient of `algebraMap R (FreeAlgebra R X) r` is `r`. -/
@[grind =]
theorem wordCoeff_algebraMap_one (r : R) :
    wordCoeff (algebraMap R (FreeAlgebra R X) r) 1 = r := by simp

/-- Word coefficient of `1 : FreeAlgebra R X` at `w`: equals `1` on the empty word and `0`
otherwise. -/
@[simp, grind =]
theorem wordCoeff_one (w : FreeMonoid X) :
    wordCoeff (1 : FreeAlgebra R X) w = if w.toList = [] then 1 else 0 := by
  simpa using wordCoeff_algebraMap (R := R) (1 : R) w

/-- The empty-word coefficient of `1 : FreeAlgebra R X` is `1`. -/
@[grind =]
theorem wordCoeff_one_one : wordCoeff (1 : FreeAlgebra R X) 1 = 1 := by simp

/-- Word coefficient of a generator `FreeAlgebra.ι R x` at `w`: equals `1` if `w.toList = [x]`
and `0` otherwise. -/
@[simp, grind =]
theorem wordCoeff_ι [DecidableEq X] (x : X) (w : FreeMonoid X) :
    wordCoeff (FreeAlgebra.ι R x) w = if w.toList = [x] then 1 else 0 := by
  let _ : DecidableEq (FreeMonoid X) := FreeMonoid.toListEquiv.decidableEq
  simp only [wordCoeff, equivMonoidAlgebraFreeMonoid, AlgEquiv.ofAlgHom_apply, lift_ι_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hx : (w = FreeMonoid.of x) ↔ w.toList = [x] := by
    rw [FreeMonoid.ext_iff, FreeMonoid.toList_of]
  by_cases hw : w.toList = [x] <;> simp [hx, hw]

/-- The coefficient of the length-`1` word `FreeMonoid.of x` in `FreeAlgebra.ι R x` is `1`. -/
@[simp, grind =]
theorem wordCoeff_ι_self (x : X) :
    wordCoeff (FreeAlgebra.ι R x) (FreeMonoid.of x) = 1 := by
  classical simp

/-- Under `FreeAlgebra.equivMonoidAlgebraFreeMonoid`, a generator product
`(l.map (FreeAlgebra.ι R)).prod` maps to `MonoidAlgebra.single (FreeMonoid.ofList l) 1`. -/
@[simp, grind =]
theorem equivMonoidAlgebraFreeMonoid_list_prod_map_ι (l : List X) :
    equivMonoidAlgebraFreeMonoid ((l.map (FreeAlgebra.ι R)).prod) =
      MonoidAlgebra.single (FreeMonoid.ofList l) 1 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, FreeMonoid.ofList_nil]
    rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih, FreeMonoid.ofList_cons]
    have hx : equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R x) =
        MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := by
      simp [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
    rw [hx, MonoidAlgebra.single_mul_single, mul_one]

/-- Word coefficient of a generator monomial `(l.map (FreeAlgebra.ι R)).prod` at `w`: equals `1`
if `w.toList = l` and `0` otherwise. -/
@[simp, grind =]
theorem wordCoeff_list_prod_map_ι [DecidableEq X] (l : List X) (w : FreeMonoid X) :
    wordCoeff ((l.map (FreeAlgebra.ι R)).prod) w = if w.toList = l then 1 else 0 := by
  let _ : DecidableEq (FreeMonoid X) := FreeMonoid.toListEquiv.decidableEq
  rw [wordCoeff, equivMonoidAlgebraFreeMonoid_list_prod_map_ι, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  have hl : (w = FreeMonoid.ofList l) ↔ w.toList = l := by
    rw [FreeMonoid.ext_iff, FreeMonoid.toList_ofList]
  by_cases hw : w.toList = l <;> simp [hl, hw]

/-- Two elements of `FreeAlgebra R X` are equal if and only if all of their word coefficients
agree. -/
theorem ext_iff {f g : FreeAlgebra R X} :
    f = g ↔ ∀ w : FreeMonoid X, wordCoeff f w = wordCoeff g w := by
  rw [← equivMonoidAlgebraFreeMonoid.injective.eq_iff, ← MonoidAlgebra.coeff_inj, Finsupp.ext_iff]
  rfl

/-- Extensionality for `FreeAlgebra R X`: two polynomials with identical word coefficients are
equal. -/
theorem ext {f g : FreeAlgebra R X}
    (h : ∀ w : FreeMonoid X, wordCoeff f w = wordCoeff g w) : f = g :=
  ext_iff.mpr h

/-- A noncommutative polynomial `f : FreeAlgebra R X` has a **unit word coefficient** if some word
`w : FreeMonoid X` appears in `f` with invertible scalar coefficient `IsUnit (wordCoeff f w)`. -/
def HasUnitWordCoeff (f : FreeAlgebra R X) : Prop :=
  ∃ w : FreeMonoid X, IsUnit (wordCoeff f w)

/-- Definitional equality expanding `FreeAlgebra.HasUnitWordCoeff`. -/
theorem hasUnitWordCoeff_def (f : FreeAlgebra R X) :
    f.HasUnitWordCoeff = ∃ w : FreeMonoid X, IsUnit (wordCoeff f w) := rfl

/-- Characterization of `FreeAlgebra.HasUnitWordCoeff` as existence of a word with invertible
scalar coefficient. -/
@[grind =]
theorem hasUnitWordCoeff_iff {f : FreeAlgebra R X} :
    f.HasUnitWordCoeff ↔ ∃ w : FreeMonoid X, IsUnit (wordCoeff f w) := Iff.rfl

/-- Every polynomial with a unit word coefficient over a nontrivial base semiring is nonzero. -/
theorem HasUnitWordCoeff.ne_zero [Nontrivial R] {f : FreeAlgebra R X}
    (hf : f.HasUnitWordCoeff) : f ≠ 0 := by
  rintro rfl
  obtain ⟨w, hw⟩ := hf
  exact hw.ne_zero (wordCoeff_zero w)

/-- Over a nontrivial commutative semiring `R`, the zero polynomial has no unit word
coefficient. -/
@[simp]
theorem not_hasUnitWordCoeff_zero [Nontrivial R] :
    ¬ (0 : FreeAlgebra R X).HasUnitWordCoeff :=
  fun h ↦ h.ne_zero rfl

/-- The constant polynomial `1 : FreeAlgebra R X` has a unit word coefficient (at the empty
word). -/
@[simp]
theorem hasUnitWordCoeff_one :
    (1 : FreeAlgebra R X).HasUnitWordCoeff :=
  ⟨1, by simp⟩

end WordCoeff

section WordCoeffRing

variable {R X : Type*} [CommRing R]

/-- Word coefficients commute with negation in `FreeAlgebra R X` over a commutative ring `R`. -/
@[simp, grind =]
theorem wordCoeff_neg (f : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (-f) w = -wordCoeff f w := by simp [wordCoeff]

/-- Word coefficients commute with subtraction in `FreeAlgebra R X` over a commutative ring `R`. -/
@[simp, grind =]
theorem wordCoeff_sub (f g : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (f - g) w = wordCoeff f w - wordCoeff g w := by simp [wordCoeff]

/-- Nonzero negative witness over `ℤ`: the polynomial `2 • FreeAlgebra.ι ℤ x` has no unit word
coefficient in `ℤ`. -/
theorem not_hasUnitWordCoeff_two_smul_ι_int (x : X) :
    ¬ ((2 : ℤ) • FreeAlgebra.ι ℤ x).HasUnitWordCoeff := by
  classical
  rintro ⟨w, hw⟩
  rw [two_smul, wordCoeff_add, wordCoeff_ι] at hw
  by_cases h : w.toList = [x]
  · simp only [h, ↓reduceIte] at hw
    exact absurd (Int.isUnit_iff.mp hw) (by decide)
  · simp [h] at hw

end WordCoeffRing

section WordCoeffField

variable {K X : Type*} [Field K]

/-- Over a field `K`, a noncommutative polynomial has a unit word coefficient if and only if it is
nonzero. -/
@[simp]
theorem hasUnitWordCoeff_iff_ne_zero {f : FreeAlgebra K X} :
    f.HasUnitWordCoeff ↔ f ≠ 0 := by
  refine ⟨HasUnitWordCoeff.ne_zero, fun hf ↦ ?_⟩
  have hcoeff : (equivMonoidAlgebraFreeMonoid f).coeff ≠ 0 := by
    simpa using equivMonoidAlgebraFreeMonoid.map_ne_zero_iff.mpr hf
  obtain ⟨w, hw⟩ := Finsupp.ne_iff.mp hcoeff
  exact ⟨w, hw.isUnit⟩

end WordCoeffField

/-! ### 2. Variable renaming and disjoint-alphabet products -/

section Rename

variable {R X Y Z : Type*} [CommSemiring R]

/-- Functorial variable renaming `FreeAlgebra R X →ₐ[R] FreeAlgebra R Y` induced by `e : X → Y`. -/
def rename (e : X → Y) : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y :=
  FreeAlgebra.lift R (FreeAlgebra.ι R ∘ e)

/-- Definitional characterization of `FreeAlgebra.rename` via `FreeAlgebra.lift`. -/
theorem rename_def (e : X → Y) :
    rename (R := R) e = FreeAlgebra.lift R (FreeAlgebra.ι R ∘ e) := rfl

/-- Variable renaming `FreeAlgebra.rename e` sends generator `FreeAlgebra.ι R x` to
`FreeAlgebra.ι R (e x)`. -/
@[simp, grind =]
theorem rename_ι (e : X → Y) (x : X) :
    rename (R := R) e (FreeAlgebra.ι R x) = FreeAlgebra.ι R (e x) := by simp [rename]

/-- Renaming along `id : X → X` is the identity `R`-algebra endomorphism on `FreeAlgebra R X`. -/
@[simp]
theorem rename_id : rename (R := R) (@id X) = AlgHom.id R (FreeAlgebra R X) := by
  ext x; simp

/-- Functorial composition of `FreeAlgebra.rename` along `g ∘ e`. -/
theorem rename_comp (g : Y → Z) (e : X → Y) :
    rename (R := R) (g ∘ e) = (rename (R := R) g).comp (rename (R := R) e) := by
  ext x; simp

/-- Applying `FreeAlgebra.rename e` followed by `FreeAlgebra.rename g` equals
`FreeAlgebra.rename (g ∘ e)`. -/
@[simp]
theorem rename_rename (g : Y → Z) (e : X → Y) (f : FreeAlgebra R X) :
    rename (R := R) g (rename (R := R) e f) = rename (R := R) (g ∘ e) f := by
  rw [rename_comp, AlgHom.comp_apply]

/-- Composing `FreeAlgebra.lift R v` with `FreeAlgebra.rename e` equals
`FreeAlgebra.lift R (v ∘ e)`. -/
@[simp]
theorem lift_comp_rename {A : Type*} [Semiring A] [Algebra R A] (v : Y → A) (e : X → Y) :
    (FreeAlgebra.lift R v).comp (rename (R := R) e) = FreeAlgebra.lift R (v ∘ e) := by
  ext x; simp

/-- Evaluating `FreeAlgebra.lift R v` on `FreeAlgebra.rename e f` equals
`FreeAlgebra.lift R (v ∘ e) f`. -/
@[simp]
theorem lift_rename_apply {A : Type*} [Semiring A] [Algebra R A] (v : Y → A) (e : X → Y)
    (f : FreeAlgebra R X) :
    FreeAlgebra.lift R v (rename (R := R) e f) = FreeAlgebra.lift R (v ∘ e) f := by
  rw [← AlgHom.comp_apply, lift_comp_rename]

/-- Under `FreeAlgebra.equivMonoidAlgebraFreeMonoid`, `FreeAlgebra.rename e` corresponds to
`MonoidAlgebra.mapDomain (FreeMonoid.map e)`. -/
theorem equivMonoidAlgebraFreeMonoid_rename (e : X → Y) (f : FreeAlgebra R X) :
    equivMonoidAlgebraFreeMonoid (rename (R := R) e f) =
      MonoidAlgebra.mapDomain (FreeMonoid.map e) (equivMonoidAlgebraFreeMonoid f) := by
  have h : equivMonoidAlgebraFreeMonoid.toAlgHom.comp (rename (R := R) e) =
      (MonoidAlgebra.mapDomainAlgHom R R (FreeMonoid.map e)).comp
        equivMonoidAlgebraFreeMonoid.toAlgHom := by
    ext x
    simp [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  exact DFunLike.congr_fun h f

/-- Injective variable renaming preserves word coefficients along `FreeMonoid.map e`. -/
theorem wordCoeff_rename_of_injective {e : X → Y} (he : Function.Injective e)
    (f : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (rename (R := R) e f) (FreeMonoid.map e w) = wordCoeff f w := by
  have hmap : Function.Injective (FreeMonoid.map e) := fun u v huv ↦ FreeMonoid.ext <|
    List.map_injective_iff.mpr he (by simpa using congrArg FreeMonoid.toList huv)
  rw [wordCoeff, equivMonoidAlgebraFreeMonoid_rename, MonoidAlgebra.mapDomain,
    MonoidAlgebra.coeff_ofCoeff, Finsupp.mapDomain_apply_of_injective hmap, wordCoeff]

/-- Word coefficients of `rename e f` vanish outside the range of `FreeMonoid.map e`. -/
theorem wordCoeff_rename_eq_zero_of_notMem_range {e : X → Y} (f : FreeAlgebra R X)
    {u : FreeMonoid Y} (hu : u ∉ Set.range (FreeMonoid.map e)) :
    wordCoeff (rename (R := R) e f) u = 0 := by
  rw [wordCoeff, equivMonoidAlgebraFreeMonoid_rename, MonoidAlgebra.mapDomain,
    MonoidAlgebra.coeff_ofCoeff, Finsupp.mapDomain_of_notMem_range _ _ hu]

/-- Injective variable renaming preserves `FreeAlgebra.HasUnitWordCoeff`. -/
theorem HasUnitWordCoeff.rename_of_injective {e : X → Y} (he : Function.Injective e)
    {f : FreeAlgebra R X} (hf : f.HasUnitWordCoeff) :
    (rename (R := R) e f).HasUnitWordCoeff := by
  obtain ⟨w, hw⟩ := hf
  exact ⟨FreeMonoid.map e w, by rwa [wordCoeff_rename_of_injective he]⟩

private theorem list_append_eq_of_lt_ge {m : ℕ} {l₁ l₁' l₂ l₂' : List ℕ}
    (h₁ : ∀ x ∈ l₁, x < m) (h₁' : ∀ x ∈ l₁', x < m)
    (h₂ : ∀ x ∈ l₂, m ≤ x) (h₂' : ∀ x ∈ l₂', m ≤ x)
    (heq : l₁ ++ l₂ = l₁' ++ l₂') : l₁ = l₁' ∧ l₂ = l₂' := by
  induction l₁ generalizing l₁' with
  | nil =>
    cases l₁' with
    | nil => exact ⟨rfl, heq⟩
    | cons b _ =>
      have hb : b ∈ l₂ := by simpa using congrArg (b ∈ ·) heq |>.mpr (by simp)
      exact absurd (h₁' b List.mem_cons_self) (Nat.not_lt.mpr (h₂ b hb))
  | cons a as ih =>
    cases l₁' with
    | nil =>
      have ha : a ∈ l₂' := by simpa using congrArg (a ∈ ·) heq |>.mp (by simp)
      exact absurd (h₁ a List.mem_cons_self) (Nat.not_lt.mpr (h₂' a ha))
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      obtain ⟨rfl, rfl⟩ := ih (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ h₁' x (List.mem_cons_of_mem _ hx)) htail
      exact ⟨rfl, rfl⟩

/-- When `f : FreeAlgebra R (Fin m)` and `g : FreeAlgebra R (Fin n)` are placed in disjoint
variable blocks `Fin (m + n)` via `Fin.castAdd n` and `Fin.natAdd m`, the coefficient of
`w₁.map (Fin.castAdd n) * w₂.map (Fin.natAdd m)` equals `wordCoeff f w₁ * wordCoeff g w₂`. -/
theorem wordCoeff_rename_castAdd_mul_rename_natAdd {m n : ℕ}
    (f : FreeAlgebra R (Fin m)) (g : FreeAlgebra R (Fin n))
    (w₁ : FreeMonoid (Fin m)) (w₂ : FreeMonoid (Fin n)) :
    wordCoeff (rename (Fin.castAdd n) f * rename (Fin.natAdd m) g)
      (FreeMonoid.map (Fin.castAdd n) w₁ * FreeMonoid.map (Fin.natAdd m) w₂) =
      wordCoeff f w₁ * wordCoeff g w₂ := by
  let _ : DecidableEq (FreeMonoid (Fin (m + n))) := FreeMonoid.toListEquiv.decidableEq
  let F := rename (R := R) (Fin.castAdd n) f
  let G := rename (R := R) (Fin.natAdd m) g
  let w₁' := FreeMonoid.map (Fin.castAdd n) w₁
  let w₂' := FreeMonoid.map (Fin.natAdd m) w₂
  have hFw : (equivMonoidAlgebraFreeMonoid F).coeff w₁' = wordCoeff f w₁ :=
    wordCoeff_rename_of_injective (Fin.castAdd_injective m n) f w₁
  have hGw : (equivMonoidAlgebraFreeMonoid G).coeff w₂' = wordCoeff g w₂ :=
    wordCoeff_rename_of_injective (Fin.natAdd_injective n m) g w₂
  have hfact : ∀ u v : FreeMonoid (Fin (m + n)),
      u ∈ Set.range (FreeMonoid.map (Fin.castAdd n)) →
      v ∈ Set.range (FreeMonoid.map (Fin.natAdd m)) →
      u * v = w₁' * w₂' → u = w₁' ∧ v = w₂' := by
    rintro _ _ ⟨u₀, rfl⟩ ⟨v₀, rfl⟩ huv
    have hlist :
        ((u₀.toList.map (Fin.castAdd n)).map Fin.val) ++
          ((v₀.toList.map (Fin.natAdd m)).map Fin.val) =
        ((w₁.toList.map (Fin.castAdd n)).map Fin.val) ++
          ((w₂.toList.map (Fin.natAdd m)).map Fin.val) := by
      simpa [w₁', w₂', List.map_append] using
        congrArg (fun z : FreeMonoid (Fin (m + n)) ↦ z.toList.map Fin.val) huv
    have hlt : ∀ l : List (Fin m), ∀ x ∈ (l.map (Fin.castAdd n)).map Fin.val, x < m := by
      intro l x hx
      rcases List.mem_map.mp hx with ⟨_, hy, rfl⟩
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      exact z.isLt
    have hge : ∀ l : List (Fin n), ∀ x ∈ (l.map (Fin.natAdd m)).map Fin.val, m ≤ x := by
      intro l x hx
      rcases List.mem_map.mp hx with ⟨_, hy, rfl⟩
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      exact Nat.le_add_right m z.val
    obtain ⟨hl₁, hl₂⟩ := list_append_eq_of_lt_ge
      (hlt u₀.toList) (hlt w₁.toList) (hge v₀.toList) (hge w₂.toList) hlist
    exact ⟨FreeMonoid.ext (List.map_injective_iff.mpr Fin.val_injective hl₁),
      FreeMonoid.ext (List.map_injective_iff.mpr Fin.val_injective hl₂)⟩
  change wordCoeff (F * G) (w₁' * w₂') = wordCoeff f w₁ * wordCoeff g w₂
  rw [wordCoeff_def (F * G), map_mul equivMonoidAlgebraFreeMonoid F G, MonoidAlgebra.coeff_mul,
    ← hFw, ← hGw, Finsupp.sum_eq_single w₁']
  · rw [Finsupp.sum_eq_single w₂']
    · simp
    · intro v hv hvw₂
      by_cases hv_mem : v ∈ Set.range (FreeMonoid.map (Fin.natAdd m))
      · simp [show w₁' * v ≠ w₁' * w₂' from fun heq ↦ hvw₂ (hfact w₁' v ⟨w₁, rfl⟩ hv_mem heq).2]
      · exact absurd (wordCoeff_rename_eq_zero_of_notMem_range g hv_mem) hv
    · intro hw₂
      simp
  · intro u hu huw₁
    by_cases hu_mem : u ∈ Set.range (FreeMonoid.map (Fin.castAdd n))
    · rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      by_cases hv_mem : v ∈ Set.range (FreeMonoid.map (Fin.natAdd m))
      · simp [show u * v ≠ w₁' * w₂' from fun heq ↦ huw₁ (hfact u v hu_mem hv_mem heq).1]
      · exact absurd (wordCoeff_rename_eq_zero_of_notMem_range g hv_mem)
          (Finsupp.mem_support_iff.mp hv)
    · exact absurd (wordCoeff_rename_eq_zero_of_notMem_range f hu_mem) hu
  · intro hw₁
    rw [Finsupp.sum]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp

/-- Disjoint-alphabet multiplication preserves `FreeAlgebra.HasUnitWordCoeff`. -/
theorem HasUnitWordCoeff.rename_castAdd_mul_rename_natAdd {m n : ℕ}
    {f : FreeAlgebra R (Fin m)} {g : FreeAlgebra R (Fin n)}
    (hf : f.HasUnitWordCoeff) (hg : g.HasUnitWordCoeff) :
    (rename (Fin.castAdd n) f * rename (Fin.natAdd m) g).HasUnitWordCoeff := by
  obtain ⟨w₁, hw₁⟩ := hf
  obtain ⟨w₂, hw₂⟩ := hg
  refine ⟨FreeMonoid.map (Fin.castAdd n) w₁ * FreeMonoid.map (Fin.natAdd m) w₂, ?_⟩
  rw [wordCoeff_rename_castAdd_mul_rename_natAdd]
  exact hw₁.mul hw₂

end Rename

/-! ### 3. Multiplication-reversing opposite equivalence and multilinear polynomials -/

section ReverseOp

variable (R X : Type*) [CommSemiring R]

/-- The canonical `R`-algebra isomorphism `FreeAlgebra R X ≃ₐ[R] (FreeAlgebra R X)ᵐᵒᵖ` fixing every
generator `FreeAlgebra.ι R x ↦ MulOpposite.op (FreeAlgebra.ι R x)` and reversing words. -/
def reverseOpEquiv : FreeAlgebra R X ≃ₐ[R] (FreeAlgebra R X)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift R (fun x : X ↦ MulOpposite.op (FreeAlgebra.ι R x)))
    (AlgHom.opComm (FreeAlgebra.lift R (fun x : X ↦ MulOpposite.op (FreeAlgebra.ι R x))))
    (by
      apply AlgHom.ext; intro y; refine MulOpposite.rec' (fun g ↦ ?_) y
      apply MulOpposite.unop_injective
      change (FreeAlgebra.lift R (fun x : X ↦ MulOpposite.op (FreeAlgebra.ι R x))
        (FreeAlgebra.lift R (fun x : X ↦ MulOpposite.op (FreeAlgebra.ι R x)) g).unop).unop = g
      induction g using FreeAlgebra.induction <;> simp [AlgHom.commutes, *])
    (by ext x; simp)

variable {R X}

/-- `FreeAlgebra.reverseOpEquiv R X` sends generator `FreeAlgebra.ι R x` to
`MulOpposite.op (FreeAlgebra.ι R x)`. -/
@[simp, grind =]
theorem reverseOpEquiv_ι (x : X) :
    reverseOpEquiv R X (FreeAlgebra.ι R x) = MulOpposite.op (FreeAlgebra.ι R x) := by
  simp [reverseOpEquiv]

/-- The inverse `(FreeAlgebra.reverseOpEquiv R X).symm` acts on `MulOpposite.op f` by
`(reverseOpEquiv R X f).unop`. -/
@[simp, grind =]
theorem reverseOpEquiv_symm_op (f : FreeAlgebra R X) :
    (reverseOpEquiv R X).symm (MulOpposite.op f) = (reverseOpEquiv R X f).unop := rfl

/-- The word-reversal map `f ↦ (FreeAlgebra.reverseOpEquiv R X f).unop` is an involution on
`FreeAlgebra R X`. -/
@[simp, grind =]
theorem unop_reverseOpEquiv_unop_reverseOpEquiv (f : FreeAlgebra R X) :
    (reverseOpEquiv R X (reverseOpEquiv R X f).unop).unop = f := by
  calc
    (reverseOpEquiv R X (reverseOpEquiv R X f).unop).unop
      = (reverseOpEquiv R X).symm (MulOpposite.op (reverseOpEquiv R X f).unop) := rfl
    _ = (reverseOpEquiv R X).symm (reverseOpEquiv R X f) := by rw [MulOpposite.op_unop]
    _ = f := (reverseOpEquiv R X).symm_apply_apply f

/-- Under `equivMonoidAlgebraFreeMonoid`, `reverseOpEquiv` maps words by list reversal. -/
theorem equivMonoidAlgebraFreeMonoid_unop_reverseOpEquiv (f : FreeAlgebra R X) :
    equivMonoidAlgebraFreeMonoid (reverseOpEquiv R X f).unop =
      MonoidAlgebra.mapDomain (fun w : FreeMonoid X ↦ FreeMonoid.ofList w.toList.reverse)
        (equivMonoidAlgebraFreeMonoid f) := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    have hr : (reverseOpEquiv R X (algebraMap R (FreeAlgebra R X) r)).unop =
        algebraMap R (FreeAlgebra R X) r := by simp [AlgEquiv.commutes]
    rw [hr, AlgEquiv.commutes]
    simp [MonoidAlgebra.coe_algebraMap, FreeMonoid.ofList_nil]
  | grade1 x => simp [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  | add a b ha hb =>
    rw [map_add, MulOpposite.unop_add, map_add, ha, hb, map_add, MonoidAlgebra.mapDomain_add]
  | mul a b ha hb =>
    rw [map_mul, MulOpposite.unop_mul, map_mul, ha, hb, map_mul]
    set ma := equivMonoidAlgebraFreeMonoid a
    set mb := equivMonoidAlgebraFreeMonoid b
    let rev : FreeMonoid X → FreeMonoid X := fun w ↦ FreeMonoid.ofList w.toList.reverse
    change MonoidAlgebra.mapDomain rev mb * MonoidAlgebra.mapDomain rev ma =
      MonoidAlgebra.mapDomain rev (ma * mb)
    induction ma using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [MonoidAlgebra.mapDomain_add, mul_add, add_mul, hx, hy, MonoidAlgebra.mapDomain_add]
    | single u r =>
      induction mb using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [MonoidAlgebra.mapDomain_add, add_mul, mul_add, hx, hy, MonoidAlgebra.mapDomain_add]
      | single v s =>
        simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, mul_comm s r]
        congr 1
        simp [rev, List.reverse_append]

/-- Reversing multiplication order via `FreeAlgebra.reverseOpEquiv` reverses word coefficients. -/
@[simp, grind =]
theorem wordCoeff_unop_reverseOpEquiv (f : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (reverseOpEquiv R X f).unop (FreeMonoid.ofList w.toList.reverse) =
      wordCoeff f w := by
  let rev : FreeMonoid X → FreeMonoid X := fun u ↦ FreeMonoid.ofList u.toList.reverse
  have hrev : Function.Injective rev := fun u v huv ↦ FreeMonoid.ext <|
    List.reverse_injective (by simpa [rev] using congrArg FreeMonoid.toList huv)
  rw [wordCoeff, equivMonoidAlgebraFreeMonoid_unop_reverseOpEquiv]
  change (MonoidAlgebra.mapDomain rev (equivMonoidAlgebraFreeMonoid f)).coeff (rev w) =
    wordCoeff f w
  rw [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.mapDomain_apply_of_injective hrev, wordCoeff]

/-- Word reversal via `FreeAlgebra.reverseOpEquiv` preserves `FreeAlgebra.HasUnitWordCoeff`. -/
@[simp]
theorem hasUnitWordCoeff_unop_reverseOpEquiv_iff {f : FreeAlgebra R X} :
    (reverseOpEquiv R X f).unop.HasUnitWordCoeff ↔ f.HasUnitWordCoeff := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨FreeMonoid.ofList u.toList.reverse, ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨FreeMonoid.ofList w.toList.reverse, by rwa [wordCoeff_unop_reverseOpEquiv]⟩⟩
  have hu' : FreeMonoid.ofList (FreeMonoid.ofList u.toList.reverse).toList.reverse = u := by
    ext1; simp
  rwa [← wordCoeff_unop_reverseOpEquiv, hu']

end ReverseOp

section Multilinear

variable (R : Type*) [CommSemiring R]

/-- The homogeneous multilinear noncommutative polynomial of degree `d` in `FreeAlgebra R (Fin d)`
with permutation coefficients `c : Equiv.Perm (Fin d) → R`,
$\sum_{\sigma \in S_d} c(\sigma)\, X_{\sigma(0)} \cdots X_{\sigma(d - 1)}$. -/
def multilinearPoly {d : ℕ} (c : Equiv.Perm (Fin d) → R) : FreeAlgebra R (Fin d) :=
  ∑ σ : Equiv.Perm (Fin d), c σ • (List.ofFn fun i : Fin d ↦ FreeAlgebra.ι R (σ i)).prod

/-- Definitional expansion of `FreeAlgebra.multilinearPoly`. -/
theorem multilinearPoly_def {d : ℕ} (c : Equiv.Perm (Fin d) → R) :
    multilinearPoly R c =
      ∑ σ : Equiv.Perm (Fin d), c σ • (List.ofFn fun i : Fin d ↦ FreeAlgebra.ι R (σ i)).prod :=
  rfl

/-- Evaluating `FreeAlgebra.multilinearPoly R c` via `FreeAlgebra.lift R v` yields the weighted
sum of permuted products over `Equiv.Perm (Fin d)`. -/
@[simp, grind =]
theorem lift_multilinearPoly {A : Type*} [Semiring A] [Algebra R A] {d : ℕ}
    (c : Equiv.Perm (Fin d) → R) (v : Fin d → A) :
    FreeAlgebra.lift R v (multilinearPoly R c) =
      ∑ σ : Equiv.Perm (Fin d), c σ • (List.ofFn fun i : Fin d ↦ v (σ i)).prod := by
  simp only [multilinearPoly, map_sum, map_smul, map_list_prod]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 2; ext1 i; simp

private theorem ofFn_perm_eq_iff {d : ℕ} {τ σ : Equiv.Perm (Fin d)} :
    List.ofFn τ = List.ofFn σ ↔ τ = σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext i
  exact congrArg Fin.val (show τ i =
    σ i by simpa using congrArg (fun l : List (Fin d) ↦ l[i.val]?) h)

/-- The coefficient of the permutation word `X_{σ(0)} ⋯ X_{σ(d-1)}` in
`FreeAlgebra.multilinearPoly R c` is `c σ`. -/
@[simp, grind =]
theorem wordCoeff_multilinearPoly_ofFn {d : ℕ} (c : Equiv.Perm (Fin d) → R)
    (σ : Equiv.Perm (Fin d)) :
    wordCoeff (multilinearPoly R c) (FreeMonoid.ofList (List.ofFn σ)) = c σ := by
  have hofFn : ∀ τ : Equiv.Perm (Fin d),
      (List.ofFn fun i : Fin d ↦ FreeAlgebra.ι R (τ i)) =
        (List.ofFn τ).map (FreeAlgebra.ι R) := fun τ ↦ by rw [List.map_ofFn]; rfl
  simp only [multilinearPoly, wordCoeff_sum, wordCoeff_smul, hofFn, wordCoeff_list_prod_map_ι,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτσ
    simp [show List.ofFn σ ≠ List.ofFn τ from fun h ↦ hτσ (ofFn_perm_eq_iff.mp h.symm)]
  · exact fun hσ ↦ absurd (Finset.mem_univ σ) hσ

/-- Every word in the support of `multilinearPoly R c` is a permutation word `ofFn σ`. -/
theorem wordCoeff_multilinearPoly_eq_zero_of_forall_ne {d : ℕ} (c : Equiv.Perm (Fin d) → R)
    {w : FreeMonoid (Fin d)} (hw : ∀ σ : Equiv.Perm (Fin d), w ≠ FreeMonoid.ofList (List.ofFn σ)) :
    wordCoeff (multilinearPoly R c) w = 0 := by
  have hofFn : ∀ τ : Equiv.Perm (Fin d),
      (List.ofFn fun i : Fin d ↦ FreeAlgebra.ι R (τ i)) =
        (List.ofFn τ).map (FreeAlgebra.ι R) := fun τ ↦ by rw [List.map_ofFn]; rfl
  simp only [multilinearPoly, wordCoeff_sum, wordCoeff_smul, hofFn, wordCoeff_list_prod_map_ι,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  simp [show w.toList ≠ List.ofFn τ from fun h ↦ hw τ (FreeMonoid.ext (by simpa using h))]

variable {R}

/-- A multilinear polynomial `multilinearPoly R c` has a unit word coefficient if and only if some
permutation coefficient `c σ` is a unit in `R`. -/
@[simp]
theorem hasUnitWordCoeff_multilinearPoly_iff {d : ℕ} {c : Equiv.Perm (Fin d) → R} :
    (multilinearPoly R c).HasUnitWordCoeff ↔ ∃ σ : Equiv.Perm (Fin d), IsUnit (c σ) := by
  constructor
  · rintro ⟨w, hw⟩
    by_cases hex : ∃ σ : Equiv.Perm (Fin d), w = FreeMonoid.ofList (List.ofFn σ)
    · obtain ⟨σ, rfl⟩ := hex
      exact ⟨σ, by simpa using hw⟩
    · push Not at hex
      rw [wordCoeff_multilinearPoly_eq_zero_of_forall_ne R c hex] at hw
      have : Subsingleton R := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hw)
      exact ⟨1, Subsingleton.elim (1 : R) (c 1) ▸ isUnit_one⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨FreeMonoid.ofList (List.ofFn σ), by simpa using hσ⟩

end Multilinear

section CommutatorPoly

/-- The degree-`2` commutator polynomial $X_0 X_1 - X_1 X_0 \in R\langle X_0, X_1\rangle$. -/
def commutatorPoly (R : Type*) [CommRing R] : FreeAlgebra R (Fin 2) :=
  FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 - FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0

/-- Definitional expansion of `FreeAlgebra.commutatorPoly`. -/
theorem commutatorPoly_def (R : Type*) [CommRing R] :
    commutatorPoly R =
      FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 - FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 := rfl

/-- Evaluating `FreeAlgebra.commutatorPoly R` at `v : Fin 2 → A` yields the commutator
`v 0 * v 1 - v 1 * v 0`. -/
@[simp, grind =]
theorem lift_commutatorPoly {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (v : Fin 2 → A) :
    FreeAlgebra.lift R v (commutatorPoly R) = v 0 * v 1 - v 1 * v 0 := by
  simp [commutatorPoly]

/-- The commutator polynomial `FreeAlgebra.commutatorPoly R` has a unit word coefficient (at the
word `[0, 1]`). -/
@[simp]
theorem hasUnitWordCoeff_commutatorPoly {R : Type*} [CommRing R] :
    (commutatorPoly R).HasUnitWordCoeff := by
  refine ⟨FreeMonoid.ofList [0, 1], ?_⟩
  have h01 : FreeAlgebra.ι R (0 : Fin 2) * FreeAlgebra.ι R 1 =
      (([0, 1] : List (Fin 2)).map (FreeAlgebra.ι R)).prod := by simp
  have h10 : FreeAlgebra.ι R (1 : Fin 2) * FreeAlgebra.ι R 0 =
      (([1, 0] : List (Fin 2)).map (FreeAlgebra.ι R)).prod := by simp
  rw [commutatorPoly_def, wordCoeff_sub, h01, h10, wordCoeff_list_prod_map_ι,
    wordCoeff_list_prod_map_ι]
  simp

end CommutatorPoly

end FreeAlgebra
