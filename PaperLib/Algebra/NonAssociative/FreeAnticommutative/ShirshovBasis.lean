module

public import PaperLib.Algebra.NonAssociative.FreeAnticommutative.DegLex
public import PaperLib.Algebra.NonAssociative.FreeAnticommutative.Ideal
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Shirshov's Regular Word Basis Theorem for Free Anticommutative Algebras

This module establishes Shirshov's regular word basis theorem (1954) for the free non-associative
anticommutative algebra `PaperLib.FreeAnticommAlgebra R X` over an arbitrary commutative ring `R`
(with no restriction on characteristic) and linearly ordered generating alphabet `X`:

1. **Shirshov word rewriting and spanning (`PaperLib.FreeAnticommAlgebra.exists_regular_word_eq`,
   `PaperLib.FreeAnticommAlgebra.span_regular_word_eq_top`)**: every non-associative word
   `w : FreeMagma X` evaluates in `PaperLib.FreeAnticommAlgebra R X` either to `0` or to
   `± word R u.1` for a Shirshov regular word `u` (`PaperLib.FreeMagma.IsRegular u.1`) of the same
   length, so the regular words span `PaperLib.FreeAnticommAlgebra R X` over `R`.
2. **Explicit anticommutative algebra model on regular words (`PaperLib.RegularWordAlg R X`)**:
   the free `R`-module `{w : FreeMagma X // PaperLib.FreeMagma.IsRegular w} →₀ R` equipped with
   the bilinear multiplication defined on basis elements `u, v` by `u * v` if
   `PaperLib.FreeMagma.toDegLex v < PaperLib.FreeMagma.toDegLex u`, `-(v * u)` if
   `PaperLib.FreeMagma.toDegLex u < PaperLib.FreeMagma.toDegLex v`, and `0` if `u = v`, proved to
   form a non-unital non-associative anticommutative `R`-algebra
   (`NonAssocAlg.IsAnticommutativeMul`) in arbitrary characteristic.
3. **Canonical algebra isomorphism and `Module.Basis`
   (`PaperLib.FreeAnticommAlgebra.equivRegularWordAlg`,
   `PaperLib.FreeAnticommAlgebra.regularBasis`,
   `PaperLib.FreeAnticommAlgebra.linearIndependent_regular_word`)**: the universal property of
   `PaperLib.FreeAnticommAlgebra R X` yields a canonical non-unital `R`-algebra isomorphism
   `PaperLib.FreeAnticommAlgebra R X ≃ₙₐ[R] PaperLib.RegularWordAlg R X` sending each regular word
   `word R u.1` to `Finsupp.single u 1`, exhibiting `{word R u.1 | IsRegular u}` as a free
   `R`-module basis of `PaperLib.FreeAnticommAlgebra R X`.
4. **Characteristic-free non-degeneracy corollaries**: non-vanishing of regular words, generators,
   and distinct-generator products over any `[Nontrivial R]`, and `[Nontrivial]` of
   `PaperLib.FreeAnticommAlgebra R X` whenever `[Nontrivial R]` and `[Nonempty X]`.

## Main declarations

- `PaperLib.FreeAnticommAlgebra.exists_regular_word_eq`,
  `PaperLib.FreeAnticommAlgebra.word_mem_span_regular_word`,
  `PaperLib.FreeAnticommAlgebra.span_regular_word_eq_top`
- `PaperLib.RegularWordAlg`, `PaperLib.RegularWordAlg.mulBasis`,
  `PaperLib.RegularWordAlg.mulBasis_self`, `PaperLib.RegularWordAlg.mulBasis_of_gt`,
  `PaperLib.RegularWordAlg.mulBasis_of_lt`, `PaperLib.RegularWordAlg.mulBasis_add_swap`,
  `PaperLib.RegularWordAlg.mulBasis_swap`, `PaperLib.RegularWordAlg.single_mul_single`,
  `PaperLib.RegularWordAlg.isAnticommutativeMul`
- `PaperLib.FreeAnticommAlgebra.equivRegularWordAlg`,
  `PaperLib.FreeAnticommAlgebra.equivRegularWordAlg_of`,
  `PaperLib.FreeAnticommAlgebra.equivRegularWordAlg_word`,
  `PaperLib.FreeAnticommAlgebra.equivRegularWordAlg_symm_single`,
  `PaperLib.FreeAnticommAlgebra.regularBasis`,
  `PaperLib.FreeAnticommAlgebra.regularBasis_apply`,
  `PaperLib.FreeAnticommAlgebra.regularBasis_repr_apply`,
  `PaperLib.FreeAnticommAlgebra.linearIndependent_regular_word`
- `PaperLib.FreeAnticommAlgebra.word_regular_ne_zero`,
  `PaperLib.FreeAnticommAlgebra.of_ne_zero`,
  `PaperLib.FreeAnticommAlgebra.of_mul_of_ne_zero`,
  `PaperLib.FreeAnticommAlgebra.instNontrivial`

## References

* Ruslan Nauryzbaev, Ivan Shestakov, Ualbai Umirbaev, *Chein Automorphisms of Free Metabelian
  Anticommutative Algebras*, arXiv:2512.11688 (2025) (source licensed under CC BY 4.0).
-/

open scoped NonUnitalAlgEquiv

public section

namespace PaperLib

/-! ### 1. Shirshov Word Rewriting and Regular Spanning -/

namespace FreeAnticommAlgebra

section Spanning

private lemma signed_mul_of_signed {A : Type*} [NonUnitalNonAssocRing A] {a a' b b' : A}
    (ha : a = a' ∨ a = -a') (hb : b = b' ∨ b = -b') :
    a * b = a' * b' ∨ a * b = -(a' * b') := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · exact Or.inl rfl
  · exact Or.inr (mul_neg a' b')
  · exact Or.inr (neg_mul a' b')
  · exact Or.inl (neg_mul_neg a' b')

private lemma signed_mul_eq_zero_of_mul_eq_zero {A : Type*} [NonUnitalNonAssocRing A]
    {a a' b b' : A} (ha : a = a' ∨ a = -a') (hb : b = b' ∨ b = -b') (h0 : a' * b' = 0) :
    a * b = 0 := by
  rcases signed_mul_of_signed ha hb with h | h <;> simp [h, h0]

variable (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]

/-- **Shirshov word rewriting lemma**: in `FreeAnticommAlgebra R X`, every magma word `w`
either evaluates to `0` or equals `± word R u.1` for a Shirshov regular word `u` of the same
length `u.1.length = w.length`. -/
theorem exists_regular_word_eq (w : _root_.FreeMagma X) :
    word R w = 0 ∨
      ∃ u : {u : _root_.FreeMagma X // FreeMagma.IsRegular u},
        u.val.length = w.length ∧ (word R w = word R u.val ∨ word R w = -word R u.val) := by
  induction w with
  | ih1 x =>
    exact Or.inr ⟨⟨_root_.FreeMagma.of x, FreeMagma.isRegular_of x⟩, rfl, Or.inl rfl⟩
  | ih2 w₁ w₂ ih₁ ih₂ =>
    rw [word_mul]
    rcases ih₁ with h₁ | ⟨u₁, hlen₁, hs₁⟩
    · rw [h₁, zero_mul]; exact Or.inl rfl
    · rcases ih₂ with h₂ | ⟨u₂, hlen₂, hs₂⟩
      · rw [h₂, mul_zero]; exact Or.inl rfl
      · rcases lt_trichotomy (FreeMagma.toDegLex u₁.val) (FreeMagma.toDegLex u₂.val) with
          hlt | heq | hgt
        · let u : {u : _root_.FreeMagma X // FreeMagma.IsRegular u} :=
            ⟨u₂.val * u₁.val, FreeMagma.isRegular_mul_iff.mpr ⟨u₂.property, u₁.property, hlt⟩⟩
          refine Or.inr ⟨u, ?_, ?_⟩
          · change (u₂.val * u₁.val).length = (w₁ * w₂).length
            simp only [_root_.FreeMagma.length, hlen₁, hlen₂]; omega
          · rcases signed_mul_of_signed hs₁ hs₂ with hpos | hneg
            · refine Or.inr ?_
              rw [hpos, mul_swap R (word R u₁.val) (word R u₂.val), ← word_mul]
            · refine Or.inl ?_
              rw [hneg, mul_swap R (word R u₁.val) (word R u₂.val), neg_neg, ← word_mul]
        · have hu : u₁.val = u₂.val := FreeMagma.toDegLex.injective heq
          refine Or.inl (signed_mul_eq_zero_of_mul_eq_zero hs₁ hs₂ ?_)
          rw [hu, mul_self]
        · let u : {u : _root_.FreeMagma X // FreeMagma.IsRegular u} :=
            ⟨u₁.val * u₂.val, FreeMagma.isRegular_mul_iff.mpr ⟨u₁.property, u₂.property, hgt⟩⟩
          refine Or.inr ⟨u, ?_, ?_⟩
          · change (u₁.val * u₂.val).length = (w₁ * w₂).length
            simp only [_root_.FreeMagma.length, hlen₁, hlen₂]
          · change word R w₁ * word R w₂ = word R (u₁.val * u₂.val) ∨
              word R w₁ * word R w₂ = -word R (u₁.val * u₂.val)
            simpa only [word_mul] using signed_mul_of_signed hs₁ hs₂

/-- Every magma word `word R w` belongs to the `R`-span of regular words in
`FreeAnticommAlgebra R X`. -/
theorem word_mem_span_regular_word (w : _root_.FreeMagma X) :
    word R w ∈
      Submodule.span R
        (Set.range fun u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w} ↦ word R u.val) := by
  rcases exists_regular_word_eq R w with h0 | ⟨u, _, hpos | hneg⟩
  · rw [h0]; exact zero_mem _
  · rw [hpos]; exact Submodule.subset_span ⟨u, rfl⟩
  · rw [hneg]; exact neg_mem (Submodule.subset_span ⟨u, rfl⟩)

variable (X) in
/-- **Shirshov spanning theorem**: `FreeAnticommAlgebra R X` is spanned as an `R`-module by the
images `word R u.1` of Shirshov regular words `u`. -/
theorem span_regular_word_eq_top :
    Submodule.span R
        (Set.range fun u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w} ↦ word R u.val) =
            ⊤ := by
  rw [eq_top_iff, ← span_word_eq_top R X, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact word_mem_span_regular_word R w

end Spanning

end FreeAnticommAlgebra

/-! ### 2. Explicit Anticommutative Algebra Model on Regular Words (`RegularWordAlg`) -/

/-- Explicit free `R`-module model on Shirshov regular words
`{w : FreeMagma X // FreeMagma.IsRegular w} →₀ R`, equipped with the bilinear
multiplication defined on basis elements `u, v` by `u * v` if `toDegLex v < toDegLex u`,
`-(v * u)` if `toDegLex u < toDegLex v`, and `0` if `u = v`. -/
abbrev RegularWordAlg (R X : Type*) [CommRing R] [LinearOrder X] : Type _ :=
  {w : _root_.FreeMagma X // FreeMagma.IsRegular w} →₀ R

namespace RegularWordAlg

section Model

variable (R X : Type*) [CommRing R] [LinearOrder X]

/-- Product of two regular basis words `u` and `v` in `RegularWordAlg R X`. -/
@[expose] noncomputable def mulBasis (u v : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}) :
    RegularWordAlg R X :=
  if h : FreeMagma.toDegLex v.val < FreeMagma.toDegLex u.val then
    Finsupp.single ⟨u.val * v.val, FreeMagma.isRegular_mul_iff.mpr ⟨u.property, v.property, h⟩⟩ 1
  else if h' : FreeMagma.toDegLex u.val < FreeMagma.toDegLex v.val then
    -Finsupp.single ⟨v.val * u.val, FreeMagma.isRegular_mul_iff.mpr ⟨v.property, u.property, h'⟩⟩ 1
  else
    0

theorem mulBasis_def (u v : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}) :
    mulBasis R X u v =
      if h : FreeMagma.toDegLex v.val < FreeMagma.toDegLex u.val then
        Finsupp.single ⟨u.val * v.val, FreeMagma.isRegular_mul_iff.mpr ⟨u.property, v.property,
            h⟩⟩ 1
      else if h' : FreeMagma.toDegLex u.val < FreeMagma.toDegLex v.val then
        -Finsupp.single ⟨v.val * u.val, FreeMagma.isRegular_mul_iff.mpr ⟨v.property, u.property,
            h'⟩⟩ 1
      else
        0 := rfl

variable {R X}

/-- Diagonal basis products vanish: `mulBasis u u = 0`. -/
@[simp, grind =]
theorem mulBasis_self (u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}) :
    mulBasis R X u u = 0 := by
  simp [mulBasis_def]

/-- When `toDegLex v.1 < toDegLex u.1`, `mulBasis u v` is the regular word `u.1 * v.1`. -/
theorem mulBasis_of_gt {u v : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}}
    (h : FreeMagma.toDegLex v.val < FreeMagma.toDegLex u.val) :
    mulBasis R X u v =
      Finsupp.single ⟨u.val * v.val, FreeMagma.isRegular_mul_iff.mpr ⟨u.property, v.property, h⟩⟩
          1 := by
  rw [mulBasis_def]; split_ifs; rfl

/-- When `toDegLex u.1 < toDegLex v.1`, `mulBasis u v` is `-(v.1 * u.1)`. -/
theorem mulBasis_of_lt {u v : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}}
    (h : FreeMagma.toDegLex u.val < FreeMagma.toDegLex v.val) :
    mulBasis R X u v =
      -Finsupp.single ⟨v.val * u.val, FreeMagma.isRegular_mul_iff.mpr ⟨v.property, u.property, h⟩⟩
          1 := by
  rw [mulBasis_def]; split_ifs with h1; · exact absurd h (not_lt_of_gt h1)
  · rfl

/-- Skew-symmetry of `mulBasis`: `mulBasis u v + mulBasis v u = 0`. -/
theorem mulBasis_add_swap (u v : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}) :
    mulBasis R X u v + mulBasis R X v u = 0 := by
  have htri := lt_trichotomy (FreeMagma.toDegLex u.val) (FreeMagma.toDegLex v.val)
  rcases htri with hlt | heq | hgt
  · rw [mulBasis_of_lt hlt, mulBasis_of_gt hlt, neg_add_cancel]
  · obtain rfl : u = v := Subtype.ext (FreeMagma.toDegLex.injective heq)
    simp
  · rw [mulBasis_of_gt hgt, mulBasis_of_lt hgt, add_neg_cancel]

/-- Negation swap for `mulBasis`: `mulBasis u v = -mulBasis v u`. -/
theorem mulBasis_swap (u v : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}) :
    mulBasis R X u v = -mulBasis R X v u :=
  eq_neg_of_add_eq_zero_left (mulBasis_add_swap u v)

/-- Bilinear multiplication on `RegularWordAlg R X` extending `mulBasis`. -/
noncomputable instance instMul : Mul (RegularWordAlg R X) where
  mul f g := f.sum fun u c ↦ g.sum fun v d ↦ (c * d) • mulBasis R X u v

theorem mul_def (f g : RegularWordAlg R X) :
    f * g = f.sum fun u c ↦ g.sum fun v d ↦ (c * d) • mulBasis R X u v := rfl

/-- Product of two basis singletons in `RegularWordAlg R X`. -/
@[simp, grind =]
theorem single_mul_single (u v : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}) (c d : R) :
    (Finsupp.single u c : RegularWordAlg R X) * Finsupp.single v d =
      (c * d) • mulBasis R X u v := by
  rw [mul_def, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- Non-unital non-associative ring structure on `RegularWordAlg R X`. -/
noncomputable instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (RegularWordAlg R X) where
  left_distrib f g₁ g₂ := by
    simp only [mul_def]
    have hinner : ∀ u c,
        (g₁ + g₂).sum (fun v d ↦ (c * d) • mulBasis R X u v) =
          g₁.sum (fun v d ↦ (c * d) • mulBasis R X u v) +
            g₂.sum (fun v d ↦ (c * d) • mulBasis R X u v) := fun u c ↦
      Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [mul_add, add_smul]
    simp only [hinner, Finsupp.sum_add]
  right_distrib f₁ f₂ g := by
    simp only [mul_def]
    refine Finsupp.sum_add_index' (fun u ↦ by simp) fun u c₁ c₂ ↦ ?_
    simp only [add_mul, add_smul, Finsupp.sum_add]
  zero_mul g := by
    simp only [mul_def, Finsupp.sum_zero_index]
  mul_zero f := by
    simp [mul_def]

/-- Left scalar associativity on `RegularWordAlg R X`. -/
instance instIsScalarTower :
    IsScalarTower R (RegularWordAlg R X) (RegularWordAlg R X) where
  smul_assoc r f g := by
    change (r • f) * g = r • (f * g)
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => rw [smul_add, add_mul, add_mul, smul_add, ih₁, ih₂]
    | single u c =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => rw [mul_add, mul_add, smul_add, ih₁, ih₂]
      | single v d =>
        rw [Finsupp.smul_single, single_mul_single, single_mul_single, smul_eq_mul, mul_assoc,
          smul_smul]

/-- Right scalar commutativity on `RegularWordAlg R X`. -/
instance instSMulCommClass :
    SMulCommClass R (RegularWordAlg R X) (RegularWordAlg R X) where
  smul_comm r f g := by
    change r • (f * g) = f * (r • g)
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => rw [add_mul, smul_add, add_mul, ih₁, ih₂]
    | single u c =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => rw [mul_add, smul_add, smul_add, mul_add, ih₁, ih₂]
      | single v d =>
        rw [Finsupp.smul_single, single_mul_single, single_mul_single, smul_eq_mul,
          mul_left_comm, smul_smul]

private lemma sum_pair_anticomm {α M : Type*} [AddCommGroup M] (t : α → α → M)
    (hdiag : ∀ u, t u u = 0) (hsym : ∀ u v, t u v + t v u = 0) (s : Finset α) :
    ∑ u ∈ s, ∑ v ∈ s, t u v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, hdiag a, zero_add]
    have hpairs : ∑ x ∈ s, (t a x + t x a) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ hsym a x
    calc
      (∑ x ∈ s, t a x) + ∑ x ∈ s, (t x a + ∑ v ∈ s, t x v)
        = (∑ x ∈ s, (t a x + t x a)) + ∑ x ∈ s, ∑ v ∈ s, t x v := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; abel
      _ = 0 := by rw [hpairs, ih, add_zero]

variable (R X) in
/-- **Characteristic-free anticommutativity of `RegularWordAlg R X`**: `z * z = 0` for every
`z : RegularWordAlg R X` over any commutative ring `R` (including characteristic `2`). -/
theorem isAnticommutativeMul : _root_.NonAssocAlg.IsAnticommutativeMul (RegularWordAlg R X) := by
  intro z
  rw [mul_def]
  exact sum_pair_anticomm
    (fun u v ↦ (z u * z v) • mulBasis R X u v)
    (fun u ↦ by simp)
    (fun u v ↦ by
      rw [mul_comm (z v) (z u), ← smul_add, mulBasis_add_swap, smul_zero])
    z.support

/-- Every element of `RegularWordAlg R X` squares to zero. -/
@[simp, grind =]
theorem mul_self (z : RegularWordAlg R X) : z * z = 0 :=
  isAnticommutativeMul R X z

/-- Anticommutative sum identity `a * b + b * a = 0` in `RegularWordAlg R X`. -/
theorem mul_add_swap (a b : RegularWordAlg R X) : a * b + b * a = 0 :=
  (isAnticommutativeMul R X).mul_add_swap a b

/-- Anticommutative swap identity `a * b = -(b * a)` in `RegularWordAlg R X`. -/
theorem mul_swap (a b : RegularWordAlg R X) : a * b = -(b * a) :=
  (isAnticommutativeMul R X).mul_swap a b

end Model

end RegularWordAlg

/-! ### 3. Canonical Isomorphism and Shirshov Regular Word Basis -/

namespace FreeAnticommAlgebra

section Basis

variable (R X : Type*) [CommRing R] [LinearOrder X]

/-- **Canonical algebra isomorphism** between `FreeAnticommAlgebra R X` and the explicit
regular-word algebra `RegularWordAlg R X`, mapping each generator `of R x` to
`Finsupp.single ⟨FreeMagma.of x, _⟩ 1` and each regular word `word R u.1` to
`Finsupp.single u 1`. -/
@[expose] noncomputable def equivRegularWordAlg :
    FreeAnticommAlgebra R X ≃ₙₐ[R] RegularWordAlg R X where
  toFun := lift R (RegularWordAlg.isAnticommutativeMul R X) fun x ↦
    Finsupp.single ⟨_root_.FreeMagma.of x, FreeMagma.isRegular_of x⟩ 1
  invFun z := z.sum fun u c ↦ c • word R u.val
  left_inv a := by
    let φ : FreeAnticommAlgebra R X →ₙₐ[R] RegularWordAlg R X :=
      lift R (RegularWordAlg.isAnticommutativeMul R X) fun x ↦
        Finsupp.single ⟨_root_.FreeMagma.of x, FreeMagma.isRegular_of x⟩ 1
    have hword : ∀ u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w},
        φ (word R u.val) = Finsupp.single u 1 := by
      rintro ⟨w, hw⟩
      induction w with
      | ih1 x =>
        rw [word_of]
        exact lift_of_apply R (RegularWordAlg.isAnticommutativeMul R X) _ x
      | ih2 w₁ w₂ ih₁ ih₂ =>
        obtain ⟨hw₁, hw₂, hlt⟩ := FreeMagma.isRegular_mul_iff.mp hw
        rw [word_mul, map_mul, ih₁ hw₁, ih₂ hw₂, RegularWordAlg.single_mul_single, one_mul,
          one_smul, RegularWordAlg.mulBasis_of_gt hlt]
    have hadd : ∀ z₁ z₂ : RegularWordAlg R X,
        ((z₁ + z₂).sum fun u c ↦ c • word R u.val) =
          (z₁.sum fun u c ↦ c • word R u.val) + (z₂.sum fun u c ↦ c • word R u.val) := fun z₁ z₂ ↦
      Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) fun _ _ _ ↦ add_smul _ _ _
    have hsmul : ∀ (r : R) (z : RegularWordAlg R X),
        ((r • z).sum fun u c ↦ c • word R u.val) = r • (z.sum fun u c ↦ c • word R u.val) := by
      intro r z
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ ih₁ ih₂ => rw [smul_add, hadd, hadd, smul_add, ih₁, ih₂]
      | single u c =>
        rw [Finsupp.smul_single, Finsupp.sum_single_index (zero_smul R (word R u.val)),
          Finsupp.sum_single_index (zero_smul R (word R u.val)), smul_eq_mul, mul_smul]
    have ha : a ∈ Submodule.span R
        (Set.range fun u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w} ↦ word R u.val) := by
      rw [span_regular_word_eq_top]; exact Submodule.mem_top
    refine Submodule.span_induction
      (p := fun x _ ↦ ((φ x).sum fun u c ↦ c • word R u.val) = x)
      ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, hadd, hx, hy])
      (fun r _ _ hx ↦ by rw [map_smul, hsmul, hx]) ha
    rintro _ ⟨u, rfl⟩
    rw [hword u, Finsupp.sum_single_index (zero_smul R (word R u.val)), one_smul]
  right_inv z := by
    let φ : FreeAnticommAlgebra R X →ₙₐ[R] RegularWordAlg R X :=
      lift R (RegularWordAlg.isAnticommutativeMul R X) fun x ↦
        Finsupp.single ⟨_root_.FreeMagma.of x, FreeMagma.isRegular_of x⟩ 1
    have hword : ∀ u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w},
        φ (word R u.val) = Finsupp.single u 1 := by
      rintro ⟨w, hw⟩
      induction w with
      | ih1 x =>
        rw [word_of]
        exact lift_of_apply R (RegularWordAlg.isAnticommutativeMul R X) _ x
      | ih2 w₁ w₂ ih₁ ih₂ =>
        obtain ⟨hw₁, hw₂, hlt⟩ := FreeMagma.isRegular_mul_iff.mp hw
        rw [word_mul, map_mul, ih₁ hw₁, ih₂ hw₂, RegularWordAlg.single_mul_single, one_mul,
          one_smul, RegularWordAlg.mulBasis_of_gt hlt]
    have hadd : ∀ z₁ z₂ : RegularWordAlg R X,
        ((z₁ + z₂).sum fun u c ↦ c • word R u.val) =
          (z₁.sum fun u c ↦ c • word R u.val) + (z₂.sum fun u c ↦ c • word R u.val) := fun z₁ z₂ ↦
      Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) fun _ _ _ ↦ add_smul _ _ _
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ =>
      dsimp only at ih₁ ih₂ ⊢
      rw [hadd, map_add, ih₁, ih₂]
    | single u c =>
      dsimp only
      rw [Finsupp.sum_single_index (zero_smul R (word R u.val)), map_smul, hword u,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  map_mul' := map_mul (lift R (RegularWordAlg.isAnticommutativeMul R X) fun x ↦
    Finsupp.single ⟨_root_.FreeMagma.of x, FreeMagma.isRegular_of x⟩ 1)
  map_add' := map_add (lift R (RegularWordAlg.isAnticommutativeMul R X) fun x ↦
    Finsupp.single ⟨_root_.FreeMagma.of x, FreeMagma.isRegular_of x⟩ 1)
  map_smul' := map_smul (lift R (RegularWordAlg.isAnticommutativeMul R X) fun x ↦
    Finsupp.single ⟨_root_.FreeMagma.of x, FreeMagma.isRegular_of x⟩ 1)

variable {R X}

/-- `equivRegularWordAlg` sends each generator `of R x` to its regular singleton. -/
@[simp, grind =]
theorem equivRegularWordAlg_of (x : X) :
    equivRegularWordAlg R X (of R x) =
      Finsupp.single ⟨_root_.FreeMagma.of x, FreeMagma.isRegular_of x⟩ 1 :=
  lift_of_apply R (RegularWordAlg.isAnticommutativeMul R X) _ x

/-- `equivRegularWordAlg` sends every regular word `word R u.1` to `Finsupp.single u 1`. -/
@[simp, grind =]
theorem equivRegularWordAlg_word (u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}) :
    equivRegularWordAlg R X (word R u.val) = Finsupp.single u 1 := by
  rcases u with ⟨w, hw⟩
  induction w with
  | ih1 x =>
    rw [word_of, equivRegularWordAlg_of]
  | ih2 w₁ w₂ ih₁ ih₂ =>
    obtain ⟨hw₁, hw₂, hlt⟩ := FreeMagma.isRegular_mul_iff.mp hw
    rw [word_mul, map_mul, ih₁ hw₁, ih₂ hw₂, RegularWordAlg.single_mul_single, one_mul, one_smul,
      RegularWordAlg.mulBasis_of_gt hlt]

/-- The inverse of `equivRegularWordAlg` sends `Finsupp.single u c` to `c • word R u.1`. -/
@[simp, grind =]
theorem equivRegularWordAlg_symm_single
    (u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}) (c : R) :
    (equivRegularWordAlg R X).symm (Finsupp.single u c) = c • word R u.val := by
  change (Finsupp.single u c).sum (fun v d ↦ d • word R v.val) = c • word R u.val
  exact Finsupp.sum_single_index (zero_smul R (word R u.val))

variable (R X)

/-- **Shirshov's regular word basis theorem (1954)**: the family of Shirshov regular words
`{word R u.1 | FreeMagma.IsRegular u.1}` forms a free `R`-module basis of
`FreeAnticommAlgebra R X` over any commutative ring `R`. -/
@[expose] noncomputable def regularBasis :
    Module.Basis {w : _root_.FreeMagma X // FreeMagma.IsRegular w} R (FreeAnticommAlgebra R X) :=
  Module.Basis.ofRepr (_root_.NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (equivRegularWordAlg R X))

theorem regularBasis_def :
    regularBasis R X =
      Module.Basis.ofRepr
        (_root_.NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (equivRegularWordAlg R X)) := rfl

variable {R X}

/-- Evaluation of `FreeAnticommAlgebra.regularBasis` at a regular word `u`. -/
@[simp, grind =]
theorem regularBasis_apply (u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}) :
    regularBasis R X u = word R u.val := by
  rw [regularBasis_def, Module.Basis.coe_ofRepr]
  change (equivRegularWordAlg R X).symm (Finsupp.single u 1) = word R u.val
  rw [equivRegularWordAlg_symm_single, one_smul]

/-- Coordinate representation of an element of `FreeAnticommAlgebra R X` in `regularBasis R X`. -/
theorem regularBasis_repr_apply (a : FreeAnticommAlgebra R X) :
    (regularBasis R X).repr a = equivRegularWordAlg R X a := rfl

variable (R X) in
/-- **Linear independence of Shirshov regular words**: over any commutative ring `R`, the family
`fun u : {w : FreeMagma X // FreeMagma.IsRegular w} ↦ word R u.1` is `R`-linearly independent in
`FreeAnticommAlgebra R X`. -/
theorem linearIndependent_regular_word :
    LinearIndependent R
      (fun u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w} ↦ word R u.val) := by
  have hli := (regularBasis R X).linearIndependent
  have hfun : (⇑(regularBasis R X) :
      {w : _root_.FreeMagma X // FreeMagma.IsRegular w} → FreeAnticommAlgebra R X) =
        fun u ↦ word R u.val :=
    funext regularBasis_apply
  rwa [hfun] at hli

end Basis

/-! ### 4. Characteristic-Free Non-Degeneracy Corollaries -/

section NonDegeneracy

variable (R : Type*) [CommRing R] [Nontrivial R] {X : Type*} [LinearOrder X]

/-- Every Shirshov regular word `word R u.1` is nonzero in `FreeAnticommAlgebra R X` whenever
`R` is nontrivial. -/
theorem word_regular_ne_zero (u : {w : _root_.FreeMagma X // FreeMagma.IsRegular w}) :
    word R u.val ≠ 0 := by
  rw [← regularBasis_apply (R := R) u]
  exact (regularBasis R X).ne_zero u

/-- Every canonical generator `of R x` is nonzero in `FreeAnticommAlgebra R X` whenever `R` is
nontrivial. -/
theorem of_ne_zero (x : X) : of R x ≠ 0 :=
  word_regular_ne_zero R ⟨_root_.FreeMagma.of x, FreeMagma.isRegular_of x⟩

/-- For distinct generators `x ≠ y`, the product `of R x * of R y` is nonzero in
`FreeAnticommAlgebra R X` whenever `R` is nontrivial. -/
theorem of_mul_of_ne_zero {x y : X} (hxy : x ≠ y) : of R x * of R y ≠ 0 := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hreg : FreeMagma.IsRegular (_root_.FreeMagma.of y * _root_.FreeMagma.of x) := by
      simp [FreeMagma.isRegular_mul_iff, hlt]
    have hne : word R (_root_.FreeMagma.of y * _root_.FreeMagma.of x) ≠ 0 :=
      word_regular_ne_zero R ⟨_root_.FreeMagma.of y * _root_.FreeMagma.of x, hreg⟩
    rw [← word_of R x, ← word_of R y,
      mul_swap R (word R (_root_.FreeMagma.of x)) (word R (_root_.FreeMagma.of y)), ← word_mul]
    exact neg_ne_zero.mpr hne
  · exact absurd rfl hxy
  · have hreg : FreeMagma.IsRegular (_root_.FreeMagma.of x * _root_.FreeMagma.of y) := by
      simp [FreeMagma.isRegular_mul_iff, hgt]
    rw [← word_of R x, ← word_of R y, ← word_mul]
    exact word_regular_ne_zero R ⟨_root_.FreeMagma.of x * _root_.FreeMagma.of y, hreg⟩

variable (X) in
/-- `FreeAnticommAlgebra R X` is nontrivial whenever `R` is nontrivial and `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (FreeAnticommAlgebra R X) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨⟨of R x, 0, of_ne_zero R x⟩⟩

end NonDegeneracy

end FreeAnticommAlgebra

end PaperLib

end
