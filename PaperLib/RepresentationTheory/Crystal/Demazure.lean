module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.RankOne
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral
public import TauCeti.RepresentationTheory.Crystal.Character
public import TauCeti.RepresentationTheory.Crystal.Word

import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement

/-!
# Crystal String Saturation, Kashiwara's Demazure Dichotomy, and Demazure Operators

For a normal crystal `c : NormalCrystal P b B` over a root datum `P : RootDatum ι X Y` with base
`b : P.Base`, this module develops the crystal-theoretic avatar of the integral Demazure operators
`P.demazureOperator i : AddMonoidAlgebra ℤ X →ₗ[ℤ] AddMonoidAlgebra ℤ X`:

1. **`i`-string heads, fibers, and single-string Demazure characters (`stringHead`, `stringElem`,
   `stringFiberEquiv`, `sum_stringElem_single_wt`)**: raising `x : B` along `e i` by `c.ε i x`
   reaches the `i`-string head `c.stringHead i x` (`e i = none`), whose `i`-string fiber
   `{x : B // c.stringHead i x = u}` corresponds bijectively to `Fin (c.φ i u + 1)` with weight sum
   `P.demazureOperator i (AddMonoidAlgebra.single (c.wt u) 1)`.
2. **Subset formal characters, lowering saturation, and Demazure string dichotomy
   (`subsetCharacter`, `setCharacter`, `stringSaturate`, `wordSaturate`, `HasDemazureStringProp`,
   `hasDemazureStringProp_iff_fiber_dichotomy`)**: subset characters in `AddMonoidAlgebra ℤ X`,
   lowering saturations $\mathfrak{F}_i$ and $\mathfrak{F}_\omega$, and Kashiwara's Demazure
   `i`-string condition, equivalent to every `i`-string meeting `S` in `∅`, `{u}`, or the full
   string.
3. **Kashiwara--Littelmann Demazure character formula and Weyl character formula
   (`setCharacter_stringSaturate`, `setCharacter_wordSaturate`,
   `formalCharacter_eq_prod_demazureOperator`, `weylDenominator_mul_formalCharacter`)**: downward
   `i`-string saturation acts on `c.setCharacter S` by `P.demazureOperator i` whenever
   `c.HasDemazureStringProp i S` holds, iterating to arbitrary words and specializing on longest
   Weyl words to the Weyl character formula.
4. **Rank-one symmetric-square crystal witnesses (`typeA1SymSqCrystal`)**: positive and negative
   witnesses on `Fin 3` over `TauCeti.DynkinType.typeASimplyConnectedRootDatum 1`, proving sharpness
   of `HasDemazureStringProp` in `setCharacter_stringSaturate`.

## Main declarations

* `TauCeti.NormalCrystal.stringHead`, `TauCeti.NormalCrystal.stringElem`,
  `TauCeti.NormalCrystal.stringFiberEquiv`, `TauCeti.NormalCrystal.sum_stringElem_single_wt`,
  `TauCeti.NormalCrystal.sum_stringFiber_single_wt`: `i`-string heads, fiber parameterization, and
  single-string Demazure character identity.
* `TauCeti.NormalCrystal.subsetCharacter`, `TauCeti.NormalCrystal.setCharacter`,
  `TauCeti.NormalCrystal.stringSaturate`, `TauCeti.NormalCrystal.wordSaturate`: subset characters
  and lowering string/word saturations.
* `TauCeti.NormalCrystal.HasDemazureStringProp`,
  `TauCeti.NormalCrystal.hasDemazureStringProp_iff_fiber_dichotomy`: Kashiwara's Demazure `i`-string
  property and 3-way fiber dichotomy.
* `TauCeti.NormalCrystal.setCharacter_stringSaturate`,
  `TauCeti.NormalCrystal.setCharacter_wordSaturate`,
  `TauCeti.NormalCrystal.formalCharacter_eq_prod_demazureOperator`,
  `TauCeti.NormalCrystal.weylDenominator_mul_formalCharacter`: Demazure and Weyl character formulas.
* `TauCeti.NormalCrystal.typeA1SimpleRoot`, `TauCeti.NormalCrystal.typeA1SymSqCrystal`: rank-one
  symmetric-square crystal and sharpness witnesses.
-/

public section

namespace TauCeti.NormalCrystal

/-! ### Iterated root operators, `i`-string heads, and single-string Demazure characters -/

section StringHead

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystal P b B)

/-- Addition law for iterated raising operators: `e i ^ (m + n)` binds `e i ^ m` with `e i ^ n`. -/
theorem eIter_add_demazure (i : b.support) (m n : ℕ) (x : B) :
    c.eIter i (m + n) x = (c.eIter i m x).bind (c.eIter i n) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, eIter_succ, ih, Option.bind_assoc]

/-- Addition law for iterated lowering operators: `f i ^ (m + n)` binds `f i ^ m` with `f i ^ n`. -/
theorem fIter_add_demazure (i : b.support) (m n : ℕ) (x : B) :
    c.fIter i (m + n) x = (c.fIter i m x).bind (c.fIter i n) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, fIter_succ, ih, Option.bind_assoc]

/-- Acting by a constant raising word `List.replicate n i` agrees with `c.eIter i n`. -/
theorem eWord_replicate_eq_eIter (i : b.support) (n : ℕ) (x : B) :
    c.eWord (List.replicate n i) x = c.eIter i n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, eWord_cons, eIter_succ]
    cases c.e i x <;> simp [ih]

/-- Acting by a constant lowering word `List.replicate n i` agrees with `c.fIter i n`. -/
theorem fWord_replicate_eq_fIter (i : b.support) (n : ℕ) (x : B) :
    c.fWord (List.replicate n i) x = c.fIter i n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, fWord_cons, fIter_succ]
    cases c.f i x <;> simp [ih]

/-- The highest element $\mathrm{top}_i(x) = \tilde{e}_i^{\varepsilon_i(x)}(x)$ of the `i`-string
through `x` in a normal crystal. -/
noncomputable def stringHead (i : b.support) (x : B) : B :=
  (c.eIter i (c.ε i x) x).get (c.isSome_eIter_iff.mpr le_rfl)

/-- Definitional unfolding of `TauCeti.NormalCrystal.stringHead`. -/
theorem stringHead_def (i : b.support) (x : B) :
    c.stringHead i x = (c.eIter i (c.ε i x) x).get (c.isSome_eIter_iff.mpr le_rfl) := (rfl)

/-- Raising `x` by `c.ε i x` steps along `i` reaches `c.stringHead i x`. -/
theorem eIter_ε_eq_some_stringHead (i : b.support) (x : B) :
    c.eIter i (c.ε i x) x = some (c.stringHead i x) :=
  (Option.some_get _).symm

/-- Lowering `c.stringHead i x` by `c.ε i x` steps along `i` recovers `x`. -/
theorem fIter_ε_stringHead (i : b.support) (x : B) :
    c.fIter i (c.ε i x) (c.stringHead i x) = some x :=
  c.fIter_eq_some_iff.mpr (c.eIter_ε_eq_some_stringHead i x)

/-- The raising string length `ε i` vanishes at `c.stringHead i x`. -/
@[simp, grind =] theorem ε_stringHead (i : b.support) (x : B) : c.ε i (c.stringHead i x) = 0 := by
  have h := c.ε_of_eIter_eq_some (c.eIter_ε_eq_some_stringHead i x)
  omega

/-- The raising operator `e i` vanishes at `c.stringHead i x`. -/
@[simp, grind =] theorem e_stringHead (i : b.support) (x : B) : c.e i (c.stringHead i x) = none :=
  c.ε_eq_zero_iff.mp (c.ε_stringHead i x)

/-- The weight of `c.stringHead i x` equals `c.wt x + c.ε i x • P.root i`. -/
theorem wt_stringHead (i : b.support) (x : B) :
    c.wt (c.stringHead i x) = c.wt x + c.ε i x • P.root i :=
  c.wt_of_eIter_eq_some (c.eIter_ε_eq_some_stringHead i x)

/-- The lowering string length at `c.stringHead i x` is the total string length `φ i x + ε i x`. -/
theorem φ_stringHead (i : b.support) (x : B) :
    c.φ i (c.stringHead i x) = c.φ i x + c.ε i x :=
  c.φ_of_eIter_eq_some (c.eIter_ε_eq_some_stringHead i x)

/-- Pairing the weight of `c.stringHead i x` with `P.coroot i` gives its lowering string length. -/
theorem toLinearMap_wt_stringHead_coroot (i : b.support) (x : B) :
    P.toLinearMap (c.wt (c.stringHead i x)) (P.coroot i) = (c.φ i (c.stringHead i x) : ℤ) := by
  have h := c.φ_sub_ε i (c.stringHead i x)
  rw [c.ε_stringHead i x, Nat.cast_zero, sub_zero] at h
  exact h.symm

/-- Dual-pairing form of `toLinearMap_wt_stringHead_coroot`:
`⟨wt (stringHead i x), α_i^∨⟩ = φ i (stringHead i x)`. -/
theorem coroot'_wt_stringHead (i : b.support) (x : B) :
    P.coroot' i (c.wt (c.stringHead i x)) = (c.φ i (c.stringHead i x) : ℤ) :=
  c.toLinearMap_wt_stringHead_coroot i x

/-- Taking the `i`-string head is idempotent. -/
@[simp, grind =] theorem stringHead_stringHead (i : b.support) (x : B) :
    c.stringHead i (c.stringHead i x) = c.stringHead i x := by
  have h := c.eIter_ε_eq_some_stringHead i (c.stringHead i x)
  rw [c.ε_stringHead i x, eIter_zero, Option.some.injEq] at h
  exact h.symm

/-- An element is its own `i`-string head if and only if `c.e i x = none`. -/
theorem stringHead_eq_self_iff (i : b.support) {x : B} : c.stringHead i x = x ↔ c.e i x = none := by
  refine ⟨fun h ↦ h ▸ c.e_stringHead i x, fun h ↦ ?_⟩
  have hε : c.ε i x = 0 := c.ε_eq_zero_iff.mpr h
  have he := c.eIter_ε_eq_some_stringHead i x
  rw [hε, eIter_zero, Option.some.injEq] at he
  exact he.symm

/-- An `i`-highest element (`c.e i x = none`) equals its own `i`-string head. -/
theorem stringHead_eq_of_e_eq_none (i : b.support) {x : B} (h : c.e i x = none) :
    c.stringHead i x = x :=
  (c.stringHead_eq_self_iff i).mpr h

/-- Raising along `e i` preserves the `i`-string head. -/
theorem stringHead_of_e_eq_some (i : b.support) {x y : B} (h : c.e i x = some y) :
    c.stringHead i y = c.stringHead i x := by
  have hε : c.ε i x = c.ε i y + 1 := (c.ε_of_e_eq_some h).symm
  have hx := c.eIter_ε_eq_some_stringHead i x
  rw [hε, eIter_succ, h, Option.bind_some, c.eIter_ε_eq_some_stringHead i y] at hx
  exact Option.some.inj hx

/-- Lowering along `f i` preserves the `i`-string head. -/
theorem stringHead_of_f_eq_some (i : b.support) {x y : B} (h : c.f i x = some y) :
    c.stringHead i y = c.stringHead i x :=
  (c.stringHead_of_e_eq_some i (c.f_eq_some_iff.mp h)).symm

/-- Iterated raising along `eIter i` preserves the `i`-string head. -/
theorem stringHead_of_eIter_eq_some (i : b.support) {n : ℕ} {x y : B}
    (h : c.eIter i n x = some y) : c.stringHead i y = c.stringHead i x := by
  induction n generalizing x with
  | zero =>
    rw [eIter_zero, Option.some.injEq] at h
    exact h ▸ rfl
  | succ n ih =>
    rw [eIter_succ, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, hy⟩ := h
    rw [ih hy, c.stringHead_of_e_eq_some i hz]

/-- Iterated lowering along `fIter i` preserves the `i`-string head. -/
theorem stringHead_of_fIter_eq_some (i : b.support) {n : ℕ} {x y : B}
    (h : c.fIter i n x = some y) : c.stringHead i y = c.stringHead i x :=
  (c.stringHead_of_eIter_eq_some i (c.fIter_eq_some_iff.mp h)).symm

/-- Kashiwara's `i`-string reflection preserves `i`-string heads. -/
@[simp, grind =] theorem stringHead_stringReflection (i : b.support) (x : B) :
    c.stringHead i (c.stringReflection i x) = c.stringHead i x := by
  rcases le_total (c.ε i x) (c.φ i x) with h | h
  · exact c.stringHead_of_fIter_eq_some i (c.fIter_eq_some_stringReflection i h)
  · exact c.stringHead_of_eIter_eq_some i (c.eIter_eq_some_stringReflection i h)

/-- The `k`-th element $\tilde{f}_i^k(u)$ along the lowering `i`-string from `u`, indexed by
`k : Fin (c.φ i u + 1)`. -/
noncomputable def stringElem (i : b.support) (u : B) (k : Fin (c.φ i u + 1)) : B :=
  (c.fIter i k.val u).get (c.isSome_fIter_iff.mpr (Nat.lt_succ_iff.mp k.isLt))

/-- Definitional unfolding of `TauCeti.NormalCrystal.stringElem`. -/
theorem stringElem_def (i : b.support) (u : B) (k : Fin (c.φ i u + 1)) :
    c.stringElem i u k =
      (c.fIter i k.val u).get (c.isSome_fIter_iff.mpr (Nat.lt_succ_iff.mp k.isLt)) := (rfl)

/-- Lowering `u` by `k.1` steps along `i` evaluates to `some (c.stringElem i u k)`. -/
theorem fIter_eq_some_stringElem (i : b.support) (u : B) (k : Fin (c.φ i u + 1)) :
    c.fIter i k.val u = some (c.stringElem i u k) :=
  (Option.some_get _).symm

/-- The `0`-th element along the `i`-string from `u` is `u` itself. -/
@[simp, grind =] theorem stringElem_zero (i : b.support) (u : B) : c.stringElem i u 0 = u := by
  simpa using (c.fIter_eq_some_stringElem i u 0).symm

/-- The weight of `c.stringElem i u k` is `c.wt u - k • P.root i`. -/
@[simp, grind =] theorem wt_stringElem (i : b.support) (u : B) (k : Fin (c.φ i u + 1)) :
    c.wt (c.stringElem i u k) = c.wt u - k.val • P.root i :=
  c.wt_of_fIter_eq_some (c.fIter_eq_some_stringElem i u k)

/-- Along the `i`-string from an `i`-highest element `u`, the `k`-th element has raising length
`k`. -/
theorem ε_stringElem (i : b.support) {u : B} (hu : c.e i u = none) (k : Fin (c.φ i u + 1)) :
    c.ε i (c.stringElem i u k) = k.val := by
  have h := c.ε_of_fIter_eq_some (c.fIter_eq_some_stringElem i u k)
  rw [c.ε_eq_zero_iff.mpr hu, zero_add] at h
  exact h

/-- Every element `c.stringElem i u k` along the `i`-string of `u` (`c.e i u = none`) has head
`u`. -/
theorem stringHead_stringElem (i : b.support) {u : B} (hu : c.e i u = none)
    (k : Fin (c.φ i u + 1)) : c.stringHead i (c.stringElem i u k) = u := by
  rw [c.stringHead_of_fIter_eq_some i (c.fIter_eq_some_stringElem i u k),
    c.stringHead_eq_of_e_eq_none i hu]

/-- The raising length `c.ε i x` never exceeds the lowering length at `c.stringHead i x`. -/
theorem ε_le_φ_stringHead (i : b.support) (x : B) : c.ε i x ≤ c.φ i (c.stringHead i x) :=
  c.isSome_fIter_iff.mp (Option.isSome_iff_exists.mpr ⟨x, c.fIter_ε_stringHead i x⟩)

/-- If `x` has `i`-string head `u`, then `c.ε i x ≤ c.φ i u`. -/
theorem ε_le_φ_of_stringHead_eq (i : b.support) {x u : B} (hx : c.stringHead i x = u) :
    c.ε i x ≤ c.φ i u :=
  hx ▸ c.ε_le_φ_stringHead i x

/-- If `x` has `i`-string head `u`, lowering `u` by `c.ε i x` steps yields `some x`. -/
theorem fIter_ε_of_stringHead_eq (i : b.support) {x u : B} (hx : c.stringHead i x = u) :
    c.fIter i (c.ε i x) u = some x :=
  hx ▸ c.fIter_ε_stringHead i x

/-- Bijection between `Fin (c.φ i u + 1)` and the `i`-string fiber `{x : B // c.stringHead i x = u}`
of an `i`-highest element `u` (`c.e i u = none`), sending `k` to `c.stringElem i u k` and `x` to
`c.ε i x`. -/
noncomputable def stringFiberEquiv (i : b.support) {u : B} (hu : c.e i u = none) :
    Fin (c.φ i u + 1) ≃ {x : B // c.stringHead i x = u} where
  toFun k := ⟨c.stringElem i u k, c.stringHead_stringElem i hu k⟩
  invFun x := ⟨c.ε i x.val, Nat.lt_succ_of_le (c.ε_le_φ_of_stringHead_eq i x.property)⟩
  left_inv k := Fin.ext (c.ε_stringElem i hu k)
  right_inv x := Subtype.ext <| by
    have hf := c.fIter_eq_some_stringElem i u
      ⟨c.ε i x.val, Nat.lt_succ_of_le (c.ε_le_φ_of_stringHead_eq i x.property)⟩
    exact Option.some.inj (hf.symm.trans (c.fIter_ε_of_stringHead_eq i x.property))

/-- Underlying crystal element of `c.stringFiberEquiv i hu k`. -/
@[simp, grind =] theorem stringFiberEquiv_apply_val (i : b.support) {u : B} (hu : c.e i u = none)
    (k : Fin (c.φ i u + 1)) : (c.stringFiberEquiv i hu k).val = c.stringElem i u k := (rfl)

/-- Underlying natural-number index of `(c.stringFiberEquiv i hu).symm x`. -/
@[simp, grind =]
theorem stringFiberEquiv_symm_apply_val (i : b.support) {u : B} (hu : c.e i u = none)
    (x : {x : B // c.stringHead i x = u}) :
    ((c.stringFiberEquiv i hu).symm x).val = c.ε i x.val := (rfl)

/-- Single-string Demazure identity: for an `i`-highest element `u` (`c.e i u = none`), the sum of
weight monomials along its `i`-string equals `P.demazureOperator i (single (c.wt u) 1)`. -/
theorem sum_stringElem_single_wt (i : b.support) {u : B} (hu : c.e i u = none) :
    (∑ k : Fin (c.φ i u + 1), AddMonoidAlgebra.single (c.wt (c.stringElem i u k)) (1 : ℤ)) =
      P.demazureOperator i (AddMonoidAlgebra.single (c.wt u) 1) := by
  have hpair : P.coroot' i (c.wt u) = (c.φ i u : ℤ) := by
    simpa [c.stringHead_eq_of_e_eq_none i hu] using c.coroot'_wt_stringHead i u
  simp only [wt_stringElem]
  rw [P.demazureOperator_single_of_coroot'_eq_natCast i hpair,
    ← Fin.sum_univ_eq_sum_range
      (fun j ↦ AddMonoidAlgebra.single (c.wt u - j • P.root i) (1 : ℤ)) (c.φ i u + 1)]

/-- Fiber form of the single-string Demazure identity over a finite crystal carrier. -/
theorem sum_stringFiber_single_wt [Fintype B] [DecidableEq B] (i : b.support) {u : B}
    (hu : c.e i u = none) :
    (∑ x : {x : B // c.stringHead i x = u}, AddMonoidAlgebra.single (c.wt x.val) (1 : ℤ)) =
      P.demazureOperator i (AddMonoidAlgebra.single (c.wt u) 1) := by
  rw [← (c.stringFiberEquiv i hu).sum_comp]
  exact c.sum_stringElem_single_wt i hu

end StringHead

/-! ### Subset formal characters, lowering saturation, and Demazure string dichotomy -/

section SubsetAndSaturation

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystal P b B)

/-- The formal character $\sum_{x \in S} e^{\mathrm{wt}(x)}$ of a finite subset `S : Finset B` in
the integral group algebra `AddMonoidAlgebra ℤ X`. -/
noncomputable def subsetCharacter (S : Finset B) : AddMonoidAlgebra ℤ X :=
  ∑ x ∈ S, AddMonoidAlgebra.single (c.wt x) 1

/-- Definitional sum formula for `TauCeti.NormalCrystal.subsetCharacter`. -/
theorem subsetCharacter_def (S : Finset B) :
    c.subsetCharacter S = ∑ x ∈ S, AddMonoidAlgebra.single (c.wt x) 1 := (rfl)

/-- The subset formal character of the empty finset is `0`. -/
@[simp, grind =] theorem subsetCharacter_empty : c.subsetCharacter ∅ = 0 := Finset.sum_empty

/-- The subset formal character of a singleton `{x}` is `AddMonoidAlgebra.single (c.wt x) 1`. -/
@[simp, grind =] theorem subsetCharacter_singleton (x : B) :
    c.subsetCharacter {x} = AddMonoidAlgebra.single (c.wt x) 1 := Finset.sum_singleton _ _

/-- The subset formal character of `Finset.univ` equals `c.formalCharacter`. -/
@[simp, grind =] theorem subsetCharacter_univ [Fintype B] :
    c.subsetCharacter Finset.univ = c.formalCharacter := c.formalCharacter_def.symm

/-- The `μ`-coefficient of `c.subsetCharacter S` counts elements of `S` of weight `μ`. -/
@[simp, grind =] theorem coeff_subsetCharacter (S : Finset B) (μ : X) :
    (c.subsetCharacter S).coeff μ = (Nat.card {x : B // x ∈ S ∧ c.wt x = μ} : ℤ) := by
  classical
  let e : {x : B // x ∈ S ∧ c.wt x = μ} ≃ ↥(S.filter fun x : B ↦ c.wt x = μ) :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [subsetCharacter_def, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply, eq_comm]

/-- The formal character $\mathrm{ch}_B(S) = \sum_{x \in S} e^{\mathrm{wt}(x)}$ of an arbitrary
subset `S : Set B` of a finite normal crystal `[Fintype B]`. -/
noncomputable def setCharacter [Fintype B] (S : Set B) : AddMonoidAlgebra ℤ X :=
  have := Classical.propDecidable
  ∑ x : B, if x ∈ S then AddMonoidAlgebra.single (c.wt x) 1 else 0

/-- Definitional sum formula for `TauCeti.NormalCrystal.setCharacter`. -/
theorem setCharacter_def [Fintype B] (S : Set B) :
    c.setCharacter S =
      @Finset.sum B (AddMonoidAlgebra ℤ X) _ Finset.univ fun x ↦
        @ite _ (x ∈ S) (Classical.propDecidable _) (AddMonoidAlgebra.single (c.wt x) 1) 0 := (rfl)

/-- The set formal character of `∅` is `0`. -/
@[simp, grind =] theorem setCharacter_empty [Fintype B] : c.setCharacter ∅ = 0 := by
  classical
  simp [setCharacter]

/-- The set formal character of `Set.univ` equals `c.formalCharacter`. -/
@[simp, grind =]
theorem setCharacter_univ [Fintype B] : c.setCharacter Set.univ = c.formalCharacter := by
  classical
  simp [setCharacter, formalCharacter_def]

/-- The set formal character of a singleton `{x}` is `AddMonoidAlgebra.single (c.wt x) 1`. -/
@[simp, grind =] theorem setCharacter_singleton [Fintype B] (x : B) :
    c.setCharacter {x} = AddMonoidAlgebra.single (c.wt x) 1 := by classical simp [setCharacter]

/-- On a coerced finset `(S : Set B)`, `c.setCharacter` agrees with `c.subsetCharacter S`. -/
@[simp, grind =] theorem setCharacter_coe_finset [Fintype B] (S : Finset B) :
    c.setCharacter (S : Set B) = c.subsetCharacter S := by
  classical
  simp [setCharacter, subsetCharacter]

/-- The `μ`-coefficient of `c.setCharacter S` counts elements of `S` of weight `μ`. -/
@[simp, grind =] theorem coeff_setCharacter [Fintype B] (S : Set B) (μ : X) :
    (c.setCharacter S).coeff μ = (Nat.card {x : B // x ∈ S ∧ c.wt x = μ} : ℤ) := by
  classical
  have hS : S = ((Finset.univ.filter fun x : B ↦ x ∈ S) : Set B) := by ext x; simp
  conv_lhs => rw [hS, c.setCharacter_coe_finset, c.coeff_subsetCharacter]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)

/-- Additivity of `c.setCharacter` across disjoint subsets. -/
theorem setCharacter_union_disjoint [Fintype B] {S T : Set B} (hST : Disjoint S T) :
    c.setCharacter (S ∪ T) = c.setCharacter S + c.setCharacter T := by
  classical
  simp only [setCharacter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxS : x ∈ S
  · simp [hxS, Set.disjoint_left.mp hST hxS]
  · simp [hxS]

/-- Lowering `i`-string saturation $\mathfrak{F}_i(S) = \{y \in B \mid \exists x \in S, \exists n
\in \mathbb{N}, \tilde{f}_i^n(x) = y\}$ of a subset `S : Set B`. -/
def stringSaturate (i : b.support) (S : Set B) : Set B :=
  {y : B | ∃ x ∈ S, ∃ n : ℕ, c.fIter i n x = some y}

/-- Definitional set-builder formula for `TauCeti.NormalCrystal.stringSaturate`. -/
theorem stringSaturate_def (i : b.support) (S : Set B) :
    c.stringSaturate i S = {y : B | ∃ x ∈ S, ∃ n : ℕ, c.fIter i n x = some y} := (rfl)

/-- Membership characterization for `c.stringSaturate i S`. -/
@[simp, grind =] theorem mem_stringSaturate_iff {i : b.support} {S : Set B} {y : B} :
    y ∈ c.stringSaturate i S ↔ ∃ x ∈ S, ∃ n : ℕ, c.fIter i n x = some y := Iff.rfl

/-- Every subset `S` is contained in its lowering saturation `c.stringSaturate i S`. -/
theorem subset_stringSaturate (i : b.support) (S : Set B) : S ⊆ c.stringSaturate i S :=
  fun x hx ↦ ⟨x, hx, 0, c.fIter_zero x⟩

/-- Lowering `i`-string saturation is monotone with respect to subset inclusion. -/
theorem stringSaturate_mono (i : b.support) {S T : Set B} (h : S ⊆ T) :
    c.stringSaturate i S ⊆ c.stringSaturate i T :=
  fun _ ⟨x, hx, n, hn⟩ ↦ ⟨x, h hx, n, hn⟩

/-- Lowering `i`-string saturation of `∅` is `∅`. -/
@[simp, grind =] theorem stringSaturate_empty (i : b.support) : c.stringSaturate i ∅ = ∅ := by
  ext y; simp

/-- Lowering `i`-string saturation of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem stringSaturate_univ (i : b.support) : c.stringSaturate i Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (c.subset_stringSaturate i Set.univ)

/-- Lowering `i`-string saturation distributes over binary unions. -/
theorem stringSaturate_union (i : b.support) (S T : Set B) :
    c.stringSaturate i (S ∪ T) = c.stringSaturate i S ∪ c.stringSaturate i T := by
  ext y
  simp only [mem_stringSaturate_iff, Set.mem_union]
  exact ⟨fun ⟨x, hST, n, hn⟩ ↦ hST.elim (fun hx ↦ .inl ⟨x, hx, n, hn⟩)
      (fun hx ↦ .inr ⟨x, hx, n, hn⟩),
    fun h ↦ h.elim (fun ⟨x, hx, n, hn⟩ ↦ ⟨x, .inl hx, n, hn⟩)
      (fun ⟨x, hx, n, hn⟩ ↦ ⟨x, .inr hx, n, hn⟩)⟩

/-- Lowering `i`-string saturation is idempotent. -/
@[simp, grind =] theorem stringSaturate_stringSaturate (i : b.support) (S : Set B) :
    c.stringSaturate i (c.stringSaturate i S) = c.stringSaturate i S := by
  refine Set.Subset.antisymm ?_ (c.subset_stringSaturate i _)
  rintro z ⟨y, ⟨x, hx, m, hm⟩, n, hn⟩
  refine ⟨x, hx, m + n, ?_⟩
  rw [c.fIter_add_demazure i m n x, hm, Option.bind_some, hn]

/-- Iterated lowering saturation $\mathfrak{F}_\omega(S) = \mathfrak{F}_{i_1}(\cdots
\mathfrak{F}_{i_r}(S)\cdots)$ along a word `ω : List b.support`. -/
def wordSaturate (ω : List b.support) (S : Set B) : Set B :=
  ω.foldr (fun i T ↦ c.stringSaturate i T) S

/-- Definitional right-fold formula for `TauCeti.NormalCrystal.wordSaturate`. -/
theorem wordSaturate_def (ω : List b.support) (S : Set B) :
    c.wordSaturate ω S = ω.foldr (fun i T ↦ c.stringSaturate i T) S := (rfl)

/-- Iterated lowering saturation along the empty word `[]` is the identity on subsets. -/
@[simp, grind =] theorem wordSaturate_nil (S : Set B) : c.wordSaturate [] S = S := (rfl)

/-- Recursive step of `wordSaturate` on a cons word `i :: ω`. -/
@[simp, grind =] theorem wordSaturate_cons (i : b.support) (ω : List b.support) (S : Set B) :
    c.wordSaturate (i :: ω) S = c.stringSaturate i (c.wordSaturate ω S) := (rfl)

/-- Lowering saturation along a single-letter word `[i]` equals `c.stringSaturate i S`. -/
theorem wordSaturate_singleton (i : b.support) (S : Set B) :
    c.wordSaturate [i] S = c.stringSaturate i S := (rfl)

/-- Iterated lowering saturation along `ω₁ ++ ω₂` composes `wordSaturate ω₁` and
`wordSaturate ω₂`. -/
theorem wordSaturate_append (ω₁ ω₂ : List b.support) (S : Set B) :
    c.wordSaturate (ω₁ ++ ω₂) S = c.wordSaturate ω₁ (c.wordSaturate ω₂ S) := by
  induction ω₁ with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Every subset `S` is contained in `c.wordSaturate ω S`. -/
theorem subset_wordSaturate (ω : List b.support) (S : Set B) : S ⊆ c.wordSaturate ω S := by
  induction ω with
  | nil => exact Set.Subset.rfl
  | cons i _ ih => exact ih.trans (c.subset_stringSaturate i _)

/-- Iterated lowering saturation is monotone with respect to subset inclusion. -/
theorem wordSaturate_mono (ω : List b.support) {S T : Set B} (h : S ⊆ T) :
    c.wordSaturate ω S ⊆ c.wordSaturate ω T := by
  induction ω with
  | nil => exact h
  | cons i _ ih => exact c.stringSaturate_mono i ih

/-- Iterated lowering saturation of `∅` is `∅`. -/
@[simp, grind =] theorem wordSaturate_empty (ω : List b.support) : c.wordSaturate ω ∅ = ∅ := by
  induction ω with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Iterated lowering saturation of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem wordSaturate_univ (ω : List b.support) : c.wordSaturate ω Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (c.subset_wordSaturate ω Set.univ)

/-- Iterated lowering saturation distributes over binary unions. -/
theorem wordSaturate_union (ω : List b.support) (S T : Set B) :
    c.wordSaturate ω (S ∪ T) = c.wordSaturate ω S ∪ c.wordSaturate ω T := by
  induction ω with
  | nil => rfl
  | cons i _ ih => simp only [wordSaturate_cons, ih, c.stringSaturate_union]

/-- Characterization of `c.wordSaturate ω S` via lowering crystal words `c.fWord`: an element `y`
belongs to $\mathfrak{F}_{(i_1, \dots, i_r)}(S)$ iff it is obtained from some `x ∈ S` by applying
blocks of lowering operators $\tilde{f}_{i_r}^{k_r}, \dots, \tilde{f}_{i_1}^{k_1}$ in `ω.reverse`
order. -/
theorem mem_wordSaturate_iff_exists_fWord {ω : List b.support} {S : Set B} {y : B} :
    y ∈ c.wordSaturate ω S ↔
      ∃ x ∈ S, ∃ ks : List ℕ, ks.length = ω.length ∧
        c.fWord ((ω.reverse.zipWith (fun i n ↦ List.replicate n i) ks.reverse).flatten) x =
          some y := by
  induction ω generalizing y with
  | nil =>
    simp only [wordSaturate_nil, List.length_nil, List.length_eq_zero_iff, List.reverse_nil,
      List.zipWith_nil_left, List.flatten_nil, fWord_nil, Option.some.injEq, exists_eq_left]
    exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx⟩
  | cons i ω ih =>
    rw [wordSaturate_cons, mem_stringSaturate_iff]
    constructor
    · rintro ⟨z, hz, n, hnz⟩
      obtain ⟨x, hx, ks, hlen, hxz⟩ := ih.mp hz
      refine ⟨x, hx, n :: ks, by simp [hlen], ?_⟩
      rw [List.reverse_cons, List.reverse_cons,
        List.zipWith_append (by simp [hlen]), List.flatten_append,
        fWord_append, hxz, Option.bind_some]
      simp [c.fWord_replicate_eq_fIter i n z, hnz]
    · rintro ⟨x, hx, ks, hlen, hxy⟩
      cases ks with
      | nil => simp at hlen
      | cons n ks =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        rw [List.reverse_cons, List.reverse_cons,
          List.zipWith_append (by simp [hlen]), List.flatten_append,
          fWord_append, Option.bind_eq_some_iff] at hxy
        obtain ⟨z, hxz, hzy⟩ := hxy
        simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.flatten_cons,
          List.flatten_nil, List.append_nil, c.fWord_replicate_eq_fIter] at hzy
        exact ⟨z, ih.mpr ⟨x, hx, ks, hlen, hxz⟩, n, hzy⟩

/-- Kashiwara's **Demazure `i`-string property** on `S : Set B`: `S` is closed under raising `e i`,
and whenever `x ∈ S` has `c.e i x ≠ none`, lowering `c.f i x = some z` also stays in `S`. -/
def HasDemazureStringProp (i : b.support) (S : Set B) : Prop :=
  (∀ ⦃x y : B⦄, x ∈ S → c.e i x = some y → y ∈ S) ∧
    (∀ ⦃x z : B⦄, x ∈ S → c.e i x ≠ none → c.f i x = some z → z ∈ S)

/-- Definitional unfolding of `TauCeti.NormalCrystal.HasDemazureStringProp`. -/
@[simp, grind =] theorem hasDemazureStringProp_iff {i : b.support} {S : Set B} :
    c.HasDemazureStringProp i S ↔
      (∀ ⦃x y : B⦄, x ∈ S → c.e i x = some y → y ∈ S) ∧
        (∀ ⦃x z : B⦄, x ∈ S → c.e i x ≠ none → c.f i x = some z → z ∈ S) := Iff.rfl

/-- The empty subset satisfies `HasDemazureStringProp`. -/
theorem hasDemazureStringProp_empty (i : b.support) : c.HasDemazureStringProp i ∅ :=
  ⟨fun _ _ hx _ ↦ False.elim hx, fun _ _ hx _ _ ↦ False.elim hx⟩

/-- The full carrier `Set.univ` satisfies `HasDemazureStringProp`. -/
theorem hasDemazureStringProp_univ (i : b.support) : c.HasDemazureStringProp i Set.univ :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- Binary unions preserve `HasDemazureStringProp`. -/
theorem HasDemazureStringProp.union {i : b.support} {S T : Set B}
    (hS : c.HasDemazureStringProp i S) (hT : c.HasDemazureStringProp i T) :
    c.HasDemazureStringProp i (S ∪ T) :=
  ⟨fun _ _ hx he ↦ hx.elim (fun h ↦ .inl (hS.1 h he)) (fun h ↦ .inr (hT.1 h he)),
    fun _ _ hx hne hf ↦ hx.elim (fun h ↦ .inl (hS.2 h hne hf)) (fun h ↦ .inr (hT.2 h hne hf))⟩

/-- Binary intersections preserve `HasDemazureStringProp`. -/
theorem HasDemazureStringProp.inter {i : b.support} {S T : Set B}
    (hS : c.HasDemazureStringProp i S) (hT : c.HasDemazureStringProp i T) :
    c.HasDemazureStringProp i (S ∩ T) :=
  ⟨fun _ _ hx he ↦ ⟨hS.1 hx.1 he, hT.1 hx.2 he⟩,
    fun _ _ hx hne hf ↦ ⟨hS.2 hx.1 hne hf, hT.2 hx.2 hne hf⟩⟩

/-- Any singleton `{h}` whose element satisfies `c.e i h = none` has the Demazure `i`-string
property. -/
theorem hasDemazureStringProp_singleton_of_e_eq_none (i : b.support) {h : B}
    (hh : c.e i h = none) : c.HasDemazureStringProp i {h} := by
  refine ⟨fun x y hx he ↦ ?_, fun x z hx hne _ ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hx; subst hx; rw [hh] at he; cases he
  · rw [Set.mem_singleton_iff] at hx; subst hx; exact False.elim (hne hh)

/-- A subset closed under `c.e i` is closed under iterated raising `c.eIter i n`. -/
theorem mem_of_eIter_eq_some_of_e_closed {i : b.support} {S : Set B}
    (he : ∀ ⦃x y : B⦄, x ∈ S → c.e i x = some y → y ∈ S)
    {n : ℕ} {x y : B} (hx : x ∈ S) (h : c.eIter i n x = some y) : y ∈ S := by
  induction n generalizing x with
  | zero => rw [eIter_zero, Option.some.injEq] at h; exact h ▸ hx
  | succ _ ih =>
    rw [eIter_succ, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, hy⟩ := h
    exact ih (he hx hz) hy

/-- A subset closed under `c.e i` contains the `i`-string head of each of its elements. -/
theorem stringHead_mem_of_e_closed {i : b.support} {S : Set B}
    (he : ∀ ⦃x y : B⦄, x ∈ S → c.e i x = some y → y ∈ S)
    {x : B} (hx : x ∈ S) : c.stringHead i x ∈ S :=
  c.mem_of_eIter_eq_some_of_e_closed he hx (c.eIter_ε_eq_some_stringHead i x)

/-- If `S` is closed under `c.e i`, then `c.stringSaturate i S` is a union of full `i`-strings and
therefore satisfies `HasDemazureStringProp i`. -/
theorem hasDemazureStringProp_stringSaturate_of_e_closed (i : b.support) {S : Set B}
    (he : ∀ ⦃x y : B⦄, x ∈ S → c.e i x = some y → y ∈ S) :
    c.HasDemazureStringProp i (c.stringSaturate i S) := by
  refine ⟨fun x y ⟨w, hw, n, hwx⟩ hexy ↦ ?_, fun x z ⟨w, hw, n, hwx⟩ _ hfxz ↦ ?_⟩
  · refine ⟨c.stringHead i x, ?_, c.ε i y, ?_⟩
    · rw [c.stringHead_of_fIter_eq_some i hwx]
      exact c.stringHead_mem_of_e_closed he hw
    · rw [← c.stringHead_of_e_eq_some i hexy]
      exact c.fIter_ε_stringHead i y
  · exact ⟨w, hw, n + 1, by rw [c.fIter_succ' n w, hwx, Option.bind_some, hfxz]⟩

/-- Lowering saturation `c.stringSaturate i S` preserves `HasDemazureStringProp i`. -/
theorem hasDemazureStringProp_stringSaturate (i : b.support) {S : Set B}
    (hS : c.HasDemazureStringProp i S) :
    c.HasDemazureStringProp i (c.stringSaturate i S) :=
  c.hasDemazureStringProp_stringSaturate_of_e_closed i hS.1

private lemma mem_of_fIter_of_hasDemazureStringProp {i : b.support} {S : Set B}
    (hS : c.HasDemazureStringProp i S) {u z : B} (hu : c.e i u = none)
    {x : B} (hx : x ∈ S) (hxu : c.stringHead i x = u) (hxne : x ≠ u)
    {j : ℕ} (hz : c.fIter i j u = some z) : z ∈ S := by
  have huS : u ∈ S := hxu ▸ c.stringHead_mem_of_e_closed hS.1 hx
  have hεpos : 1 ≤ c.ε i x := by
    by_contra h0
    have hε0 : c.ε i x = 0 := by omega
    exact hxne ((c.stringHead_eq_of_e_eq_none i (c.ε_eq_zero_iff.mp hε0)).symm.trans hxu)
  have hf1 : ∃ u₁, c.f i u = some u₁ ∧ u₁ ∈ S := by
    have hfx : c.fIter i (c.ε i x) u = some x := c.fIter_ε_of_stringHead_eq i hxu
    obtain ⟨m, hm⟩ : ∃ m, c.ε i x = 1 + m := ⟨c.ε i x - 1, by omega⟩
    rw [hm, c.fIter_add_demazure i 1 m u, fIter_one, Option.bind_eq_some_iff] at hfx
    obtain ⟨u₁, hu₁, hu₁x⟩ := hfx
    exact ⟨u₁, hu₁, c.mem_of_eIter_eq_some_of_e_closed hS.1 hx (c.fIter_eq_some_iff.mp hu₁x)⟩
  obtain ⟨u₁, hu₁, hu₁S⟩ := hf1
  induction j generalizing z with
  | zero => rw [fIter_zero, Option.some.injEq] at hz; exact hz ▸ huS
  | succ j ih =>
    cases j with
    | zero => rw [Nat.zero_add, fIter_one] at hz; exact Option.some.inj (hu₁.symm.trans hz) ▸ hu₁S
    | succ j =>
      rw [c.fIter_succ' (j + 1) u, Option.bind_eq_some_iff] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      have hεw : c.ε i w = j + 1 := by
        have := c.ε_of_fIter_eq_some hw
        rw [c.ε_eq_zero_iff.mpr hu, zero_add] at this
        exact this
      exact hS.2 (ih hw) (c.e_ne_none_iff.mpr (by omega)) hwz

/-- **Kashiwara's 3-way `i`-string dichotomy**: `c.HasDemazureStringProp i S` holds if and only if
for every `i`-string head `u` (`c.e i u = none`), the intersection of `S` with the `i`-string fiber
of `u` is empty, the singleton `{u}`, or the entire `i`-string fiber. -/
theorem hasDemazureStringProp_iff_fiber_dichotomy (i : b.support) (S : Set B) :
    c.HasDemazureStringProp i S ↔
      ∀ u : B, c.e i u = none →
        {x : B | c.stringHead i x = u ∧ x ∈ S} = ∅ ∨
          {x : B | c.stringHead i x = u ∧ x ∈ S} = {u} ∨
          {x : B | c.stringHead i x = u ∧ x ∈ S} = {x : B | c.stringHead i x = u} := by
  constructor
  · intro hS u hu
    by_cases hempty : {x : B | c.stringHead i x = u ∧ x ∈ S} = ∅
    · exact .inl hempty
    · obtain ⟨x₀, hx₀u, hx₀S⟩ := Set.ne_empty_iff_nonempty.mp hempty
      have huS : u ∈ S := hx₀u ▸ c.stringHead_mem_of_e_closed hS.1 hx₀S
      by_cases hother : ∃ x, c.stringHead i x = u ∧ x ∈ S ∧ x ≠ u
      · obtain ⟨x₁, hx₁u, hx₁S, hx₁ne⟩ := hother
        refine .inr (.inr (Set.ext fun y ↦ ⟨fun hy ↦ hy.1, fun hyu ↦ ⟨hyu, ?_⟩⟩))
        exact c.mem_of_fIter_of_hasDemazureStringProp hS hu hx₁S hx₁u hx₁ne
          (c.fIter_ε_of_stringHead_eq i hyu)
      · push Not at hother
        refine .inr (.inl (Set.ext fun y ↦ ?_))
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨hyu, hyS⟩ ↦ hother y hyu hyS,
          fun hy ↦ by subst hy; exact ⟨c.stringHead_eq_of_e_eq_none i hu, huS⟩⟩
  · intro hdich
    refine ⟨fun x y hxS hexy ↦ ?_, fun x z hxS hexne hfxz ↦ ?_⟩
    · set u := c.stringHead i x
      have hxin : x ∈ {w : B | c.stringHead i w = u ∧ w ∈ S} := ⟨rfl, hxS⟩
      rcases hdich u (c.e_stringHead i x) with h0 | h1 | hall
      · rw [h0] at hxin; exact False.elim hxin
      · have hxu : x = u := by simpa [h1] using hxin
        rw [hxu, c.e_stringHead i x] at hexy; cases hexy
      · have hyin : y ∈ {w : B | c.stringHead i w = u ∧ w ∈ S} := by
          rw [hall]; exact c.stringHead_of_e_eq_some i hexy
        exact hyin.2
    · set u := c.stringHead i x
      have hxin : x ∈ {w : B | c.stringHead i w = u ∧ w ∈ S} := ⟨rfl, hxS⟩
      rcases hdich u (c.e_stringHead i x) with h0 | h1 | hall
      · rw [h0] at hxin; exact False.elim hxin
      · have hxu : x = u := by simpa [h1] using hxin
        exact False.elim (hexne (hxu ▸ c.e_stringHead i x))
      · have hzin : z ∈ {w : B | c.stringHead i w = u ∧ w ∈ S} := by
          rw [hall]; exact c.stringHead_of_f_eq_some i hfxz
        exact hzin.2

end SubsetAndSaturation

/-! ### Kashiwara--Littelmann Demazure character theorem and Weyl character corollary -/

section DemazureCharacterTheorem

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystal P b B)

private lemma stringSaturate_inter_fiber (i : b.support) (S : Set B) (u : B) :
    {y : B | c.stringHead i y = u ∧ y ∈ c.stringSaturate i S} =
      {y : B | c.stringHead i y = u ∧
        y ∈ c.stringSaturate i {x : B | c.stringHead i x = u ∧ x ∈ S}} := by
  ext y
  simp only [Set.mem_ofPred_eq, mem_stringSaturate_iff]
  refine ⟨fun ⟨hyu, x, hxS, n, hxy⟩ ↦ ⟨hyu, x, ⟨?_, hxS⟩, n, hxy⟩,
    fun ⟨hyu, x, ⟨_, hxS⟩, n, hxy⟩ ↦ ⟨hyu, x, hxS, n, hxy⟩⟩
  rw [← c.stringHead_of_fIter_eq_some i hxy, hyu]

private lemma setCharacter_eq_sum_stringHeads [Fintype B] (i : b.support) (S : Set B) :
    c.setCharacter S =
      ∑ u ∈ Finset.univ.filter (fun u : B ↦ (c.e i u).isNone),
        c.setCharacter {x : B | c.stringHead i x = u ∧ x ∈ S} := by
  classical
  simp only [setCharacter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmem : c.stringHead i x ∈ Finset.univ.filter (fun u : B ↦ (c.e i u).isNone) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isNone_iff_eq_none.mpr (c.e_stringHead i x)⟩
  rw [Finset.sum_eq_single (c.stringHead i x)]
  · simp
  · intro u _ hne; simp [hne.symm]
  · intro habs; exact False.elim (habs hmem)

/-- The formal character of a single `i`-string fiber `{x : B | c.stringHead i x = u}` (with
`c.e i u = none`) equals `P.demazureOperator i (single (c.wt u) 1)`. -/
theorem setCharacter_fiber_eq_demazureOperator [Fintype B] (i : b.support) {u : B}
    (hu : c.e i u = none) :
    c.setCharacter {x : B | c.stringHead i x = u} =
      P.demazureOperator i (AddMonoidAlgebra.single (c.wt u) 1) := by
  classical
  have hchar : c.setCharacter {x : B | c.stringHead i x = u} =
      ∑ x : {x : B // c.stringHead i x = u}, AddMonoidAlgebra.single (c.wt x.val) (1 : ℤ) := by
    simp only [setCharacter, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter,
      ← Finset.sum_coe_sort (Finset.univ.filter fun x ↦ c.stringHead i x = u)]
    exact Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
      _ _ fun _ ↦ rfl
  rw [hchar, c.sum_stringFiber_single_wt i hu]

/-- **Kashiwara--Littelmann Demazure operator step**: for any subset `S` of a finite normal crystal
satisfying Kashiwara's Demazure `i`-string property `c.HasDemazureStringProp i S`, saturating `S`
downward along `i`-strings acts on its subset character by the integral Demazure operator
`P.demazureOperator i`. -/
theorem setCharacter_stringSaturate [Fintype B] (i : b.support) {S : Set B}
    (hS : c.HasDemazureStringProp i S) :
    c.setCharacter (c.stringSaturate i S) = P.demazureOperator i (c.setCharacter S) := by
  classical
  rw [c.setCharacter_eq_sum_stringHeads i (c.stringSaturate i S),
    c.setCharacter_eq_sum_stringHeads i S, map_sum]
  refine Finset.sum_congr rfl fun u hu_mem ↦ ?_
  have hu : c.e i u = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hu_mem).2
  rw [c.stringSaturate_inter_fiber i S u]
  rcases (c.hasDemazureStringProp_iff_fiber_dichotomy i S).mp hS u hu with h0 | h1 | hall
  · have hsat0 : {y : B | c.stringHead i y = u ∧
        y ∈ c.stringSaturate i {x : B | c.stringHead i x = u ∧ x ∈ S}} = ∅ := by
      rw [h0]; ext y; simp
    rw [hsat0, h0, c.setCharacter_empty, map_zero]
  · have hsat1 : {y : B | c.stringHead i y = u ∧
        y ∈ c.stringSaturate i {x : B | c.stringHead i x = u ∧ x ∈ S}} =
        {y : B | c.stringHead i y = u} := by
      rw [h1]; ext y
      simp only [Set.mem_ofPred_eq, mem_stringSaturate_iff, Set.mem_singleton_iff, exists_eq_left]
      exact ⟨fun hy ↦ hy.1, fun hyu ↦ ⟨hyu, c.ε i y, c.fIter_ε_of_stringHead_eq i hyu⟩⟩
    rw [hsat1, h1, c.setCharacter_singleton, c.setCharacter_fiber_eq_demazureOperator i hu]
  · have hsat_all : {y : B | c.stringHead i y = u ∧
        y ∈ c.stringSaturate i {x : B | c.stringHead i x = u ∧ x ∈ S}} =
        {y : B | c.stringHead i y = u} := by
      rw [hall]; ext y
      simp only [Set.mem_ofPred_eq, mem_stringSaturate_iff]
      exact ⟨fun hy ↦ hy.1, fun hyu ↦ ⟨hyu, y, hyu, 0, c.fIter_zero y⟩⟩
    rw [hsat_all, hall, c.setCharacter_fiber_eq_demazureOperator i hu,
      P.demazureOperator_demazureOperator]

/-- **Iterated Demazure operator formula for crystal word saturation**: if every intermediate suffix
saturation `c.wordSaturate (ω.drop (k + 1)) S₀` satisfies `c.HasDemazureStringProp ω[k]`, then
`c.setCharacter (c.wordSaturate ω S₀)` equals the product of the Demazure operators along `ω`
applied to `c.setCharacter S₀`. -/
theorem setCharacter_wordSaturate [Fintype B] (ω : List b.support) {S₀ : Set B}
    (hS : ∀ k (hk : k < ω.length),
      c.HasDemazureStringProp ω[k] (c.wordSaturate (ω.drop (k + 1)) S₀)) :
    c.setCharacter (c.wordSaturate ω S₀) =
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod (c.setCharacter S₀) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have h0 : c.HasDemazureStringProp i (c.wordSaturate ω S₀) := by
      simpa using hS 0 (Nat.zero_lt_succ _)
    have htail : ∀ k (hk : k < ω.length),
        c.HasDemazureStringProp ω[k] (c.wordSaturate (ω.drop (k + 1)) S₀) :=
      fun k hk ↦ by simpa using hS (k + 1) (Nat.succ_lt_succ hk)
    rw [wordSaturate_cons, c.setCharacter_stringSaturate i h0, ih htail, List.map_cons,
      List.prod_cons, mul_apply_eq_comp]

/-- **Demazure character formula for a highest-element-generated finite normal crystal**: if `h : B`
is highest (`∀ i, c.e i h = none`), `c.wordSaturate ω {h} = Set.univ`, and every proper suffix
saturation `c.wordSaturate (ω.drop (k + 1)) {h}` (`k + 1 < ω.length`) satisfies the Demazure
`ω[k]`-string property (with the base step `{h}` automatic from `hh`), then `c.formalCharacter`
equals the product of Demazure operators along `ω` applied to `single (c.wt h) 1`. -/
theorem formalCharacter_eq_prod_demazureOperator [Fintype B] {h : B}
    (hh : ∀ i, c.e i h = none) {ω : List b.support}
    (hgen : c.wordSaturate ω {h} = Set.univ)
    (hS : ∀ k (hk : k + 1 < ω.length),
      c.HasDemazureStringProp ω[k] (c.wordSaturate (ω.drop (k + 1)) {h})) :
    c.formalCharacter =
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod
        (AddMonoidAlgebra.single (c.wt h) 1) := by
  have hS_all : ∀ k (hk : k < ω.length),
      c.HasDemazureStringProp ω[k] (c.wordSaturate (ω.drop (k + 1)) {h}) := by
    intro k hk
    by_cases hk1 : k + 1 < ω.length
    · exact hS k hk1
    · have hdrop : ω.drop (k + 1) = [] := List.drop_eq_nil_of_le (Nat.not_lt.mp hk1)
      rw [hdrop, wordSaturate_nil]
      exact c.hasDemazureStringProp_singleton_of_e_eq_none ω[k] (hh ω[k])
  rw [← c.setCharacter_univ, ← hgen, c.setCharacter_wordSaturate ω hS_all, c.setCharacter_singleton]

/-- **Weyl character formula for a finite normal crystal**: if `c` is generated via `wordSaturate ω`
from a highest element `h` (`∀ i, c.e i h = none`) along a reduced word `ω` of the longest Weyl
element (every simple reflection is a left descent) whose proper suffix saturations satisfy
`HasDemazureStringProp`, then `weylDenominator P b * c.formalCharacter` equals the dot
alternatization `P.dotAlternatization b (single (c.wt h) 1)`. -/
theorem weylDenominator_mul_formalCharacter [Finite ι] [P.IsReduced] [Fintype B]
    [Fintype P.weylGroup] {h : B} (hh : ∀ i, c.e i h = none) {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i)
    (hgen : c.wordSaturate ω {h} = Set.univ)
    (hS : ∀ k (hk : k + 1 < ω.length),
      c.HasDemazureStringProp ω[k] (c.wordSaturate (ω.drop (k + 1)) {h})) :
    weylDenominator P b * c.formalCharacter =
      P.dotAlternatization b (AddMonoidAlgebra.single (c.wt h) 1) := by
  rw [c.formalCharacter_eq_prod_demazureOperator hh hgen hS,
    P.weylDenominator_mul_prod_map_demazureOperator b hω hdesc]

end DemazureCharacterTheorem

/-! ### Rank-one symmetric-square crystal witnesses and sharpness -/

section Witnesses

open DynkinType

/-- The unique simple root index in `(typeASimplyConnectedBase 1).support`. -/
def typeA1SimpleRoot : (typeASimplyConnectedBase 1).support :=
  ⟨typeASimpleIndex 1 0,
    mem_typeASimplyConnectedBase_support.mpr (by rw [typeASimpleIndex_val]; decide)⟩

/-- Definitional unfolding of `TauCeti.NormalCrystal.typeA1SimpleRoot`. -/
theorem typeA1SimpleRoot_def :
    typeA1SimpleRoot =
      ⟨typeASimpleIndex 1 0,
        mem_typeASimplyConnectedBase_support.mpr (by rw [typeASimpleIndex_val]; decide)⟩ := (rfl)

private lemma eq_typeA1SimpleRoot (i : (typeASimplyConnectedBase 1).support) :
    i = typeA1SimpleRoot := by
  apply Subtype.ext; apply Fin.ext
  have hi := mem_typeASimplyConnectedBase_support.mp i.property
  have ha : (typeA1SimpleRoot.val : ℕ) = 0 := typeASimpleIndex_val 0
  omega

private lemma typeA1SimpleRoot_root :
    (typeASimplyConnectedRootDatum 1).root typeA1SimpleRoot = fun _ ↦ 2 := by
  ext k; fin_cases k; rw [typeA1SimpleRoot, root_typeASimpleIndex]; decide

private lemma typeA1SimpleRoot_coroot' (w : Fin 1 → ℤ) :
    (typeASimplyConnectedRootDatum 1).coroot' typeA1SimpleRoot w = w 0 := by
  change (typeASimplyConnectedRootDatum 1).toLinearMap w
    ((typeASimplyConnectedRootDatum 1).coroot typeA1SimpleRoot) = w 0
  rw [toLinearMap_typeASimplyConnectedRootDatum, typeA1SimpleRoot, coroot_typeASimpleIndex,
    dotProduct_single, mul_one]

/-- The 3-element normal crystal of the symmetric-square representation
$\mathrm{Sym}^2(\mathbb{C}^2)$ on `Fin 3` over `typeASimplyConnectedRootDatum 1`, with a single
`α₀`-string `0 → 1 → 2` of weights `2`, `0`, `-2`. -/
def typeA1SymSqCrystal : NormalCrystal (typeASimplyConnectedRootDatum 1)
    (typeASimplyConnectedBase 1) (Fin 3) where
  wt x := fun _ ↦ 2 - 2 * (x.val : ℤ)
  e _ x := match x with
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some 0
    | ⟨2, _⟩ => some 1
  f _ x := match x with
    | ⟨0, _⟩ => some 1
    | ⟨1, _⟩ => some 2
    | ⟨2, _⟩ => none
  ε _ x := x.val
  φ _ x := 2 - x.val
  f_eq_some_iff {_ x y} := by fin_cases x <;> fin_cases y <;> decide
  wt_of_e_eq_some {i x y} h := by
    rw [eq_typeA1SimpleRoot i, typeA1SimpleRoot_root]
    ext k; fin_cases x <;> fin_cases y <;> simp at h ⊢
  ε_eq_zero_iff {_ x} := by fin_cases x <;> decide
  ε_of_e_eq_some {_ x y} h := by fin_cases x <;> fin_cases y <;> simp at h ⊢
  φ_eq_zero_iff {_ x} := by fin_cases x <;> decide
  φ_sub_ε i x := by
    rw [eq_typeA1SimpleRoot i]
    have hc := typeA1SimpleRoot_coroot' (fun _ : Fin 1 ↦ 2 - 2 * (x.val : ℤ))
    change ((2 - x.val : ℕ) : ℤ) - (x.val : ℤ) =
      (typeASimplyConnectedRootDatum 1).coroot' typeA1SimpleRoot _
    rw [hc]; fin_cases x <;> decide

/-- Weight coordinate of `x : Fin 3` in `typeA1SymSqCrystal`. -/
@[simp, grind =] theorem typeA1SymSqCrystal_wt (x : Fin 3) (k : Fin 1) :
    typeA1SymSqCrystal.wt x k = 2 - 2 * (x.val : ℤ) := (rfl)

/-- Raising string length `ε i` of `x : Fin 3` in `typeA1SymSqCrystal`. -/
@[simp, grind =]
theorem typeA1SymSqCrystal_ε (i : (typeASimplyConnectedBase 1).support) (x : Fin 3) :
    typeA1SymSqCrystal.ε i x = x.val := (rfl)

/-- Lowering string length `φ i` of `x : Fin 3` in `typeA1SymSqCrystal`. -/
@[simp, grind =]
theorem typeA1SymSqCrystal_φ (i : (typeASimplyConnectedBase 1).support) (x : Fin 3) :
    typeA1SymSqCrystal.φ i x = 2 - x.val := (rfl)

/-- Positive witness (highest-singleton case): `{0}` in `typeA1SymSqCrystal` satisfies
`HasDemazureStringProp`. -/
theorem hasDemazureStringProp_typeA1SymSqCrystal_singleton :
    typeA1SymSqCrystal.HasDemazureStringProp typeA1SimpleRoot ({0} : Set (Fin 3)) :=
  typeA1SymSqCrystal.hasDemazureStringProp_singleton_of_e_eq_none typeA1SimpleRoot rfl

/-- Positive witness (full-string case): `{0, 1, 2}` in `typeA1SymSqCrystal` satisfies
`HasDemazureStringProp`. -/
theorem hasDemazureStringProp_typeA1SymSqCrystal_triple :
    typeA1SymSqCrystal.HasDemazureStringProp typeA1SimpleRoot ({0, 1, 2} : Set (Fin 3)) := by
  have huniv : ({0, 1, 2} : Set (Fin 3)) = Set.univ := by ext x; fin_cases x <;> simp
  rw [huniv]
  exact typeA1SymSqCrystal.hasDemazureStringProp_univ typeA1SimpleRoot

/-- Negative witness: the 2-element prefix `{0, 1}` of the 3-element string `0 → 1 → 2` in
`typeA1SymSqCrystal` is closed under `e`, yet fails `HasDemazureStringProp`. -/
theorem not_hasDemazureStringProp_typeA1SymSqCrystal_pair :
    ¬ typeA1SymSqCrystal.HasDemazureStringProp typeA1SimpleRoot ({0, 1} : Set (Fin 3)) := by
  intro h
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
    h.2 (x := 1) (z := 2) (by simp) (by decide) rfl
  simp at h2

/-- Sharpness witness for `setCharacter_stringSaturate`: for the 2-element prefix `{0, 1}` failing
`HasDemazureStringProp`, the character of its lowering saturation (`e^2 + e^0 + e^{-2}`) does not
equal `D₀(ch({0, 1})) = e^2 + 2 e^0 + e^{-2}`. -/
theorem setCharacter_stringSaturate_typeA1SymSqCrystal_pair_ne :
    typeA1SymSqCrystal.setCharacter
        (typeA1SymSqCrystal.stringSaturate typeA1SimpleRoot ({0, 1} : Set (Fin 3))) ≠
      (typeASimplyConnectedRootDatum 1).demazureOperator typeA1SimpleRoot
        (typeA1SymSqCrystal.setCharacter ({0, 1} : Set (Fin 3))) := by
  intro heq
  have hsat :
      typeA1SymSqCrystal.stringSaturate typeA1SimpleRoot ({0, 1} : Set (Fin 3)) = Set.univ := by
    ext y
    simp only [mem_stringSaturate_iff, Set.mem_univ, iff_true]
    fin_cases y
    · exact ⟨0, by simp, 0, typeA1SymSqCrystal.fIter_zero 0⟩
    · exact ⟨1, by simp, 0, typeA1SymSqCrystal.fIter_zero 1⟩
    · exact ⟨1, by simp, 1, by rw [fIter_one]; rfl⟩
  have hw0 : typeA1SymSqCrystal.wt 0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
  have hw1 : typeA1SymSqCrystal.wt 1 = 0 := by ext k; fin_cases k; rfl
  have hw2 : typeA1SymSqCrystal.wt 2 ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
  have hlhs : (typeA1SymSqCrystal.setCharacter
      (typeA1SymSqCrystal.stringSaturate typeA1SimpleRoot ({0, 1} : Set (Fin 3)))).coeff 0 = 1 := by
    classical
    rw [hsat]
    simp [setCharacter, Fin.sum_univ_three, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, hw0, hw1, hw2]
  have hrhs_set : typeA1SymSqCrystal.setCharacter ({0, 1} : Set (Fin 3)) =
      AddMonoidAlgebra.single (typeA1SymSqCrystal.wt 0) 1 +
        AddMonoidAlgebra.single (typeA1SymSqCrystal.wt 1) 1 := by
    classical
    simp only [setCharacter, Fin.sum_univ_three]
    have h0 : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
    have h1 : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
    have h2 : (2 : Fin 3) ∉ ({0, 1} : Set (Fin 3)) := by decide
    simp [h0, h1, h2]
  have hd0 : (typeASimplyConnectedRootDatum 1).demazureOperator typeA1SimpleRoot
      (AddMonoidAlgebra.single (typeA1SymSqCrystal.wt 0) 1) =
      AddMonoidAlgebra.single (typeA1SymSqCrystal.wt 0) 1 +
        AddMonoidAlgebra.single 0 1 +
        AddMonoidAlgebra.single (typeA1SymSqCrystal.wt 2) 1 := by
    have hc0 : (typeASimplyConnectedRootDatum 1).coroot' typeA1SimpleRoot
        (typeA1SymSqCrystal.wt 0) = (2 : ℕ) := by rw [typeA1SimpleRoot_coroot']; rfl
    rw [(typeASimplyConnectedRootDatum 1).demazureOperator_single_of_coroot'_eq_natCast
      typeA1SimpleRoot hc0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    congr 2
    · simp
    · congr 1; rw [typeA1SimpleRoot_root]; ext k; fin_cases k; simp
    · congr 1; rw [typeA1SimpleRoot_root]; ext k; fin_cases k; simp
  have hd1 : (typeASimplyConnectedRootDatum 1).demazureOperator typeA1SimpleRoot
      (AddMonoidAlgebra.single (typeA1SymSqCrystal.wt 1) 1) = AddMonoidAlgebra.single 0 1 := by
    rw [hw1, ← AddMonoidAlgebra.one_def, RootPairing.demazureOperator_one]
  have hrhs : ((typeASimplyConnectedRootDatum 1).demazureOperator typeA1SimpleRoot
      (typeA1SymSqCrystal.setCharacter ({0, 1} : Set (Fin 3)))).coeff 0 = 2 := by
    rw [hrhs_set, map_add, hd0, hd1]
    simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, hw0, hw2]
  have h12 : (1 : ℤ) = 2 := by rw [← hlhs, heq, hrhs]
  omega

end Witnesses

end TauCeti.NormalCrystal
