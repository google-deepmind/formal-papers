module

public import TauCeti.Algebra.Lie.Free.Grading

/-!
# Free Lie Algebras on One and Multiple Generators

This module develops the structural theory of free Lie algebras `FreeLieAlgebra R α` on singleton
and multi-generator alphabets (Weibel, *An Introduction to Homological Algebra*, Exercise 7.2.4;
Bourbaki, *Lie Groups and Lie Algebras*, Chapter II, §2):

1. **Singleton and subsingleton generators**: for any commutative ring `R` and `[Unique α]`,
   `FreeLieAlgebra R α` is canonically isomorphic as an `R`-Lie algebra to the one-dimensional
   abelian Lie algebra `R` (`FreeLieAlgebra.uniqueLieEquiv`). For any `[Subsingleton α]`,
   `FreeLieAlgebra R α` is abelian (`FreeLieAlgebra.isLieAbelian_of_subsingleton`), and over a
   field `k` with `[Unique α]`, `Module.finrank k (FreeLieAlgebra k α) = 1`.
2. **Right-shift representation and infinite `R`-linear independence**: for any commutative ring
   `R` and any two distinct generators `x ≠ y` in `α`, lifting right-appending operators on
   `List Bool → R` yields a representation `FreeLieAlgebra R α →ₗ⁅R⁆ Module.End R (List Bool → R)`
   whose coordinate functionals have unit (`±1`) diagonal values and zero off-diagonal values on an
   infinite family of bracketed words containing eight explicit right-nested and commutator
   monomials of degree `≤ 4`.
   Consequently:
   - the family is `R`-linearly independent over *every* commutative ring `R`
     (`FreeLieAlgebra.linearIndependent_pairFamily_of_ne`);
   - over any nontrivial commutative ring `R`, `FreeLieAlgebra R α` is abelian if and only if
     `Subsingleton α` (`FreeLieAlgebra.isLieAbelian_iff_subsingleton`);
   - over any nontrivial commutative ring `R` and `[Nontrivial α]`, `FreeLieAlgebra R α` is not
     finitely generated as an `R`-module (`FreeLieAlgebra.not_module_finite_of_nontrivial`).
3. **Graded infinite monomial basis**: combining the internal word-length grading
   `TauCeti.FreeLieAlgebra.isInternal_homogeneousSubmodule` with the infinite linearly independent
   family of bracketed words produces, over any field `k` and any `x ≠ y : α`, an infinite basis
   of bracketed words (`TauCeti.FreeLieAlgebra.word k`) containing all eight Weibel monomials
   (`FreeLieAlgebra.exists_infinite_monomial_basis_of_ne`), specializing to Weibel's Exercise 7.2.4
   characterization on `Unit` and `Bool` (`FreeLieAlgebra.freeLieAlgebra_singleton_and_pair`).
4. **Concrete `[Nontrivial]` separation witnesses over `ℚ`**: `FreeLieAlgebra ℚ Unit` is
   nontrivial, abelian, and one-dimensional, whereas `FreeLieAlgebra ℚ Bool` is nontrivial,
   non-abelian, and infinite-dimensional.

## Main declarations

* `FreeLieAlgebra.uniqueLieEquiv`: canonical `R`-Lie algebra isomorphism
  `FreeLieAlgebra R α ≃ₗ⁅R⁆ R` for `[Unique α]`.
* `FreeLieAlgebra.isLieAbelian_of_subsingleton` and `FreeLieAlgebra.finrank_of_unique`:
  abelianness for `[Subsingleton α]` and dimension `1` for `[Unique α]` over a field.
* `FreeLieAlgebra.pairFamily`, `FreeLieAlgebra.linearIndependent_pairFamily_of_ne`: explicit
  infinite family of bracketed words (containing the eight Weibel monomials) that is `R`-linearly
  independent over any commutative ring `R` whenever `x ≠ y`.
* `FreeLieAlgebra.not_isLieAbelian_of_nontrivial`,
  `FreeLieAlgebra.isLieAbelian_iff_subsingleton`,
  `FreeLieAlgebra.not_module_finite_of_nontrivial`: characterization of abelianness and
  infinite-dimensionality for `[Nontrivial α]`.
* `FreeLieAlgebra.exists_infinite_monomial_basis_of_ne` and
  `FreeLieAlgebra.freeLieAlgebra_singleton_and_pair`: graded infinite monomial basis for any
  `x ≠ y` and the singleton-and-pair theorem (Weibel, Exercise 7.2.4).
* `FreeLieAlgebra.rat_unit_witness` and `FreeLieAlgebra.rat_bool_witness`: positive and negative
  `[Nontrivial]` witnesses over `ℚ`.
-/

public section

namespace FreeLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Singleton

variable (R : Type*) [CommRing R]

/-- The Lie homomorphism `FreeLieAlgebra R α →ₗ⁅R⁆ R` sending every generator to `1`. -/
private noncomputable def uniqueToRing {α : Type*} : FreeLieAlgebra R α →ₗ⁅R⁆ R :=
  FreeLieAlgebra.lift R (fun _ ↦ (1 : R))

/-- The Lie homomorphism `R →ₗ⁅R⁆ FreeLieAlgebra R α` sending `r ↦ r • of R default`. -/
private noncomputable def ringToUnique {α : Type*} [Unique α] : R →ₗ⁅R⁆ FreeLieAlgebra R α where
  toFun c := c • FreeLieAlgebra.of R default
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _
  map_lie' {a b} := by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self, zero_smul, smul_lie, lie_smul,
      lie_self, smul_zero, smul_zero]

/-- For any commutative ring `R` and `[Unique α]`, the free Lie algebra `FreeLieAlgebra R α` is
canonically isomorphic as an `R`-Lie algebra to the abelian Lie algebra `R`. -/
noncomputable def uniqueLieEquiv {α : Type*} [Unique α] : FreeLieAlgebra R α ≃ₗ⁅R⁆ R where
  toLieHom := uniqueToRing R
  invFun := ringToUnique R
  left_inv z := by
    have h : (ringToUnique R (α := α)).comp (uniqueToRing R) = LieHom.id := by
      ext a
      rw [Subsingleton.elim a default]
      simp [ringToUnique, uniqueToRing]
    exact DFunLike.congr_fun h z
  right_inv c := by
    change uniqueToRing R (c • FreeLieAlgebra.of R default) = c
    rw [map_smul, uniqueToRing, FreeLieAlgebra.lift_of_apply, smul_eq_mul, mul_one]

@[simp, grind =]
theorem uniqueLieEquiv_of {α : Type*} [Unique α] (a : α) :
    uniqueLieEquiv R (FreeLieAlgebra.of R a) = 1 := by
  change FreeLieAlgebra.lift R (fun _ ↦ (1 : R)) (FreeLieAlgebra.of R a) = 1
  exact FreeLieAlgebra.lift_of_apply _ _

@[simp, grind =]
theorem uniqueLieEquiv_symm_apply {α : Type*} [Unique α] (c : R) :
    (uniqueLieEquiv R (α := α)).symm c = c • FreeLieAlgebra.of R default := by rfl

/-- Over any commutative ring `R`, a free Lie algebra on a subsingleton alphabet is abelian. -/
theorem isLieAbelian_of_subsingleton {α : Type*} [Subsingleton α] :
    IsLieAbelian (FreeLieAlgebra R α) := by
  by_cases hne : Nonempty α
  · obtain ⟨a⟩ := hne
    let _ : Unique α := ⟨⟨a⟩, fun b ↦ Subsingleton.elim b a⟩
    refine ⟨fun u v ↦ ?_⟩
    apply (uniqueLieEquiv R (α := α)).injective
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
  · have hid : (LieHom.id : FreeLieAlgebra R α →ₗ⁅R⁆ FreeLieAlgebra R α) = 0 := by
      ext a
      exact False.elim (hne ⟨a⟩)
    refine ⟨fun u v ↦ ?_⟩
    have hu : u = 0 := DFunLike.congr_fun hid u
    rw [hu, zero_lie]

/-- Over any field `k` and `[Unique α]`, `FreeLieAlgebra k α` has dimension `1`. -/
theorem finrank_of_unique (k : Type*) [Field k] {α : Type*} [Unique α] :
    Module.finrank k (FreeLieAlgebra k α) = 1 := by
  rw [(uniqueLieEquiv k (α := α)).toLinearEquiv.finrank_eq, Module.finrank_self]

end Singleton

section PairIndependence

/-- Right-appending shift operator on `List Bool → R`. -/
private def shiftRight (R : Type*) [CommRing R] (b : Bool) : Module.End R (List Bool → R) where
  toFun f w := f (w ++ [b])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma shiftRight_apply (R : Type*) [CommRing R] (b : Bool) (f : List Bool → R)
    (w : List Bool) :
    shiftRight R b f w = f (w ++ [b]) := rfl

/-- Right-shift representation of `FreeLieAlgebra R Bool` into `Module.End R (List Bool → R)`. -/
private noncomputable def shiftRep (R : Type*) [CommRing R] :
    FreeLieAlgebra R Bool →ₗ⁅R⁆ Module.End R (List Bool → R) :=
  FreeLieAlgebra.lift R (shiftRight R)

@[simp]
private lemma shiftRep_of (R : Type*) [CommRing R] (b : Bool) :
    shiftRep R (FreeLieAlgebra.of R b) = shiftRight R b :=
  FreeLieAlgebra.lift_of_apply _ _

/-- Number of occurrences of a boolean letter in a formal bracket tree. -/
private def magmaCount (b : Bool) : FreeMagma Bool → ℕ
  | .of a => if a == b then 1 else 0
  | .mul u v => magmaCount b u + magmaCount b v

private lemma shiftRep_eq_zero_of_count (R : Type*) [CommRing R] (m : FreeMagma Bool)
    (g : List Bool → R) (u : List Bool)
    (hg : ∀ w : List Bool,
      w.count false = u.count false + magmaCount false m →
      w.count true = u.count true + magmaCount true m → g w = 0) :
    shiftRep R (TauCeti.FreeLieAlgebra.word R m) g u = 0 := by
  revert g u
  refine FreeMagma.recOn m (fun a g u hg ↦ ?_) (fun m₁ m₂ ih₁ ih₂ g u hg ↦ ?_)
  · simp only [TauCeti.FreeLieAlgebra.word_of, shiftRep_of, shiftRight_apply]
    apply hg
    · cases a <;> simp [magmaCount]
    · cases a <;> simp [magmaCount]
  · change shiftRep R (TauCeti.FreeLieAlgebra.word R (m₁ * m₂)) g u = 0
    simp only [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply]
    rw [ih₁ (shiftRep R (TauCeti.FreeLieAlgebra.word R m₂) g) u (fun v hv₁ hv₂ ↦
          ih₂ g v (fun w hw₁ hw₂ ↦ hg w (by simp only [magmaCount]; omega)
            (by simp only [magmaCount]; omega))),
      ih₂ (shiftRep R (TauCeti.FreeLieAlgebra.word R m₁) g) u (fun v hv₁ hv₂ ↦
          ih₁ g v (fun w hw₁ hw₂ ↦ hg w (by simp only [magmaCount]; omega)
            (by simp only [magmaCount]; omega))),
      sub_self]

/-- Formal bracket tree representing `ad_x^n(y)` in `FreeMagma α`. -/
@[expose]
def adPowWord {α : Type*} (x y : α) : ℕ → FreeMagma α
  | 0 => .of y
  | n + 1 => .mul (.of x) (adPowWord x y n)

/-- Base case `ad_x^0(y) = y`. -/
@[simp, grind =]
theorem adPowWord_zero {α : Type*} (x y : α) : adPowWord x y 0 = FreeMagma.of y := by rfl

/-- Recursive step `ad_x^{n+1}(y) = x * ad_x^n(y)`. -/
@[simp, grind =]
theorem adPowWord_succ {α : Type*} (x y : α) (n : ℕ) :
    adPowWord x y (n + 1) = FreeMagma.of x * adPowWord x y n := by rfl

/-- Explicit infinite family of formal bracket words on two generators `x, y : α`, containing eight
explicit right-nested and commutator monomials of degree `≤ 4` together with all right-nested
brackets `ad_x^n(y)`. -/
@[expose]
def pairFamily {α : Type*} (x y : α) : Fin 4 ⊕ ℕ → FreeMagma α
  | .inl 0 => .of x
  | .inl 1 => .mul (.of y) (.mul (.of x) (.of y))
  | .inl 2 => .mul (.of x) (.mul (.of y) (.mul (.of x) (.of y)))
  | .inl 3 => .mul (.of y) (.mul (.of y) (.mul (.of x) (.of y)))
  | .inr n => adPowWord x y n

/-- Evaluation of `pairFamily` at `.inl 0`: the generator `x`. -/
@[simp, grind =]
theorem pairFamily_inl_zero {α : Type*} (x y : α) :
    pairFamily x y (.inl 0) = FreeMagma.of x := rfl

/-- Evaluation of `pairFamily` at `.inl 1`: `y * (x * y)`. -/
@[simp, grind =]
theorem pairFamily_inl_one {α : Type*} (x y : α) :
    pairFamily x y (.inl 1) = FreeMagma.of y * (FreeMagma.of x * FreeMagma.of y) := rfl

/-- Evaluation of `pairFamily` at `.inl 2`: `x * (y * (x * y))`. -/
@[simp, grind =]
theorem pairFamily_inl_two {α : Type*} (x y : α) :
    pairFamily x y (.inl 2) =
      FreeMagma.of x * (FreeMagma.of y * (FreeMagma.of x * FreeMagma.of y)) := rfl

/-- Evaluation of `pairFamily` at `.inl 3`: `y * (y * (x * y))`. -/
@[simp, grind =]
theorem pairFamily_inl_three {α : Type*} (x y : α) :
    pairFamily x y (.inl 3) =
      FreeMagma.of y * (FreeMagma.of y * (FreeMagma.of x * FreeMagma.of y)) := rfl

/-- Evaluation of `pairFamily` at `.inr n`: the right-nested bracket `adPowWord x y n`. -/
@[simp, grind =]
theorem pairFamily_inr {α : Type*} (x y : α) (n : ℕ) :
    pairFamily x y (.inr n) = adPowWord x y n := rfl

/-- Target words in `List Bool` separating the family `pairFamily false true`. -/
private def sepWord : Fin 4 ⊕ ℕ → List Bool
  | .inl 0 => [false]
  | .inl 1 => [false, true, true]
  | .inl 2 => [false, false, true, true]
  | .inl 3 => [false, true, true, true]
  | .inr n => List.replicate n false ++ [true]

private lemma shiftRep_adPowWord (R : Type*) [CommRing R] (n : ℕ) (g : List Bool → R)
    (hg : ∀ u, g (u ++ [false]) = 0) (u : List Bool) :
    shiftRep R (TauCeti.FreeLieAlgebra.word R (adPowWord false true n)) g u =
      g (u ++ (List.replicate n false ++ [true])) := by
  induction n generalizing g u with
  | zero =>
    simp only [adPowWord, TauCeti.FreeLieAlgebra.word_of, shiftRep_of, shiftRight_apply,
      List.replicate_zero, List.nil_append]
  | succ n ih =>
    simp only [adPowWord_succ, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of,
      LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      mul_apply_eq_comp, shiftRep_of]
    change shiftRep R (TauCeti.FreeLieAlgebra.word R (adPowWord false true n)) g (u ++ [false]) -
      shiftRep R (TauCeti.FreeLieAlgebra.word R (adPowWord false true n))
        (shiftRight R false g) u = _
    rw [ih g hg (u ++ [false]), ih (shiftRight R false g) (fun v ↦ hg _) u]
    have h0 : g (u ++ List.replicate n false ++ [true] ++ [false]) = 0 := hg _
    simpa [List.replicate_succ, List.append_assoc] using h0

private lemma pairFamily_bool_counts (i : Fin 4 ⊕ ℕ) :
    (magmaCount false (pairFamily false true i), magmaCount true (pairFamily false true i)) =
      match i with
      | .inl 0 => (1, 0)
      | .inl 1 => (1, 2)
      | .inl 2 => (2, 2)
      | .inl 3 => (1, 3)
      | .inr n => (n, 1) := by
  rcases i with (i | n)
  · fin_cases i <;> rfl
  · induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pairFamily, adPowWord, magmaCount] at ih ⊢
      obtain ⟨h1, h2⟩ := Prod.mk.inj ih
      exact Prod.ext (by simp; omega) (by simp [h2])

private lemma sepWord_counts (i : Fin 4 ⊕ ℕ) :
    ((sepWord i).count false, (sepWord i).count true) =
      (magmaCount false (pairFamily false true i), magmaCount true (pairFamily false true i)) := by
  rw [pairFamily_bool_counts]
  rcases i with (i | n)
  · fin_cases i <;> rfl
  · simp [sepWord, List.count_replicate]

private lemma pairFamily_bool_counts_injective (i j : Fin 4 ⊕ ℕ)
    (h : (magmaCount false (pairFamily false true i),
          magmaCount true (pairFamily false true i)) =
         (magmaCount false (pairFamily false true j),
          magmaCount true (pairFamily false true j))) :
    i = j := by
  rw [pairFamily_bool_counts, pairFamily_bool_counts] at h
  rcases i with (i | n) <;> rcases j with (j | m)
  · fin_cases i <;> fin_cases j <;> simp at h <;> rfl
  · fin_cases i <;> simp at h
  · fin_cases j <;> simp at h
  · simp only [Prod.mk.injEq, and_true] at h
    exact congrArg Sum.inr h

/-- Coordinate linear functional on `FreeLieAlgebra R Bool` extracting the coefficient at
`sepWord j` under `shiftRep R`. -/
private noncomputable def dualFunctional (R : Type*) [CommRing R] (j : Fin 4 ⊕ ℕ) :
    FreeLieAlgebra R Bool →ₗ[R] R where
  toFun z := shiftRep R z (fun w ↦ if w = sepWord j then (1 : R) else 0) []
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply, Pi.add_apply]
  map_smul' _ _ := by simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply]

@[simp]
private lemma dualFunctional_apply (R : Type*) [CommRing R] (j : Fin 4 ⊕ ℕ)
    (z : FreeLieAlgebra R Bool) :
    dualFunctional R j z = shiftRep R z (fun w ↦ if w = sepWord j then (1 : R) else 0) [] := rfl

private lemma dualFunctional_diag_isUnit (R : Type*) [CommRing R] (i : Fin 4 ⊕ ℕ) :
    IsUnit (dualFunctional R i (TauCeti.FreeLieAlgebra.word R (pairFamily false true i))) := by
  rcases i with (i | n)
  · fin_cases i
    · change IsUnit (dualFunctional R (.inl 0)
        (TauCeti.FreeLieAlgebra.word R (pairFamily false true (.inl 0))))
      have hval : dualFunctional R (.inl 0)
          (TauCeti.FreeLieAlgebra.word R (pairFamily false true (.inl 0))) = 1 := by
        simp [pairFamily, sepWord, TauCeti.FreeLieAlgebra.word_of]
      rw [hval]
      exact isUnit_one
    · change IsUnit (dualFunctional R (.inl 1)
        (TauCeti.FreeLieAlgebra.word R (pairFamily false true (.inl 1))))
      have hval : dualFunctional R (.inl 1)
          (TauCeti.FreeLieAlgebra.word R (pairFamily false true (.inl 1))) = -1 := by
        simp [pairFamily, sepWord, TauCeti.FreeLieAlgebra.word_of, TauCeti.FreeLieAlgebra.word_mul,
          LieRing.of_associative_ring_bracket, mul_apply_eq_comp]
      rw [hval]
      exact isUnit_one.neg
    · change IsUnit (dualFunctional R (.inl 2)
        (TauCeti.FreeLieAlgebra.word R (pairFamily false true (.inl 2))))
      have hval : dualFunctional R (.inl 2)
          (TauCeti.FreeLieAlgebra.word R (pairFamily false true (.inl 2))) = -1 := by
        simp [pairFamily, sepWord, TauCeti.FreeLieAlgebra.word_of, TauCeti.FreeLieAlgebra.word_mul,
          LieRing.of_associative_ring_bracket, mul_apply_eq_comp]
      rw [hval]
      exact isUnit_one.neg
    · change IsUnit (dualFunctional R (.inl 3)
        (TauCeti.FreeLieAlgebra.word R (pairFamily false true (.inl 3))))
      have hval : dualFunctional R (.inl 3)
          (TauCeti.FreeLieAlgebra.word R (pairFamily false true (.inl 3))) = 1 := by
        simp [pairFamily, sepWord, TauCeti.FreeLieAlgebra.word_of, TauCeti.FreeLieAlgebra.word_mul,
          LieRing.of_associative_ring_bracket, mul_apply_eq_comp]
      rw [hval]
      exact isUnit_one
  · simp only [dualFunctional_apply, pairFamily]
    have hg : ∀ u : List Bool, (if u ++ [false] = sepWord (.inr n) then (1 : R) else 0) = 0 := by
      intro u
      have hne : u ++ [false] ≠ sepWord (.inr n) := by
        intro h
        have hlast := congrArg List.getLast? h
        simp [sepWord] at hlast
      simp [hne]
    rw [shiftRep_adPowWord R n _ hg []]
    simp [sepWord]

private lemma dualFunctional_offdiag_eq_zero (R : Type*) [CommRing R]
    {i j : Fin 4 ⊕ ℕ} (hij : i ≠ j) :
    dualFunctional R j (TauCeti.FreeLieAlgebra.word R (pairFamily false true i)) = 0 := by
  apply shiftRep_eq_zero_of_count R (pairFamily false true i) _ []
  intro w hw₁ hw₂
  have hne : w ≠ sepWord j := by
    rintro rfl
    apply hij
    apply pairFamily_bool_counts_injective i j
    have hc := sepWord_counts j
    simp only [List.count_nil, zero_add] at hw₁ hw₂
    rw [← hw₁, ← hw₂, hc]
  simp [hne]

private lemma lift_of_comp_word {R : Type*} [CommRing R] {α β : Type*} (f : α → β)
    (m : FreeMagma α) :
    FreeLieAlgebra.lift R (FreeLieAlgebra.of R ∘ f) (TauCeti.FreeLieAlgebra.word R m) =
      TauCeti.FreeLieAlgebra.word R (FreeMagma.map f m) := by
  refine FreeMagma.recOn m (fun a ↦ ?_) (fun u v ihu ihv ↦ ?_)
  · simp [TauCeti.FreeLieAlgebra.word_of]
  · simp [TauCeti.FreeLieAlgebra.word_mul, ihu, ihv]

private lemma freeMagma_map_pairFamily {α β : Type*} (f : α → β) (x y : α) (i : Fin 4 ⊕ ℕ) :
    FreeMagma.map f (pairFamily x y i) = pairFamily (f x) (f y) i := by
  rcases i with (i | n)
  · fin_cases i <;> rfl
  · induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pairFamily, adPowWord_succ, map_mul, FreeMagma.map_of] at ih ⊢
      rw [ih]

/-- Over *any* commutative ring `R` and *any* two distinct generators `x ≠ y` in an alphabet `α`,
the infinite family `TauCeti.FreeLieAlgebra.word R (pairFamily x y i)` (`i : Fin 4 ⊕ ℕ`) is
`R`-linearly independent in `FreeLieAlgebra R α`. -/
theorem linearIndependent_pairFamily_of_ne (R : Type*) [CommRing R] {α : Type*}
    {x y : α} (hxy : x ≠ y) :
    LinearIndependent R (fun i : Fin 4 ⊕ ℕ ↦ TauCeti.FreeLieAlgebra.word R (pairFamily x y i)) := by
  classical
  let proj : α → Bool := fun a ↦ decide (a = y)
  have hpx : proj x = false := decide_eq_false hxy
  have hpy : proj y = true := decide_eq_true rfl
  let φ : FreeLieAlgebra R α →ₗ⁅R⁆ FreeLieAlgebra R Bool :=
    FreeLieAlgebra.lift R (FreeLieAlgebra.of R ∘ proj)
  rw [linearIndependent_iff']
  intro s g hg i hi
  let ψ : FreeLieAlgebra R α →ₗ[R] R := (dualFunctional R i).comp φ.toLinearMap
  have hcov := congrArg ψ hg
  rw [map_zero, map_sum] at hcov
  have hterm : ∀ j : Fin 4 ⊕ ℕ,
      ψ (TauCeti.FreeLieAlgebra.word R (pairFamily x y j)) =
        dualFunctional R i (TauCeti.FreeLieAlgebra.word R (pairFamily false true j)) := by
    intro j
    change dualFunctional R i (φ (TauCeti.FreeLieAlgebra.word R (pairFamily x y j))) = _
    rw [lift_of_comp_word, freeMagma_map_pairFamily, hpx, hpy]
  have hsum : ∑ j ∈ s, g j • ψ (TauCeti.FreeLieAlgebra.word R (pairFamily x y j)) =
      g i * dualFunctional R i (TauCeti.FreeLieAlgebra.word R (pairFamily false true i)) := by
    rw [Finset.sum_eq_single i]
    · rw [hterm, smul_eq_mul]
    · intro j _ hji
      rw [hterm, dualFunctional_offdiag_eq_zero R hji, smul_zero]
    · intro hni
      exact absurd hi hni
  simp_rw [map_smul] at hcov
  have hmul :
      g i * dualFunctional R i (TauCeti.FreeLieAlgebra.word R (pairFamily false true i)) = 0 :=
    hsum.symm.trans hcov
  exact (dualFunctional_diag_isUnit R i).mul_left_eq_zero.mp hmul

/-- Over any nontrivial commutative ring `R`, a free Lie algebra on an alphabet with at least two
elements is non-abelian. -/
theorem not_isLieAbelian_of_nontrivial (R : Type*) [CommRing R] [Nontrivial R]
    {α : Type*} [Nontrivial α] :
    ¬ IsLieAbelian (FreeLieAlgebra R α) := by
  intro hab
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hli := linearIndependent_pairFamily_of_ne R hxy
  have hne : TauCeti.FreeLieAlgebra.word R (pairFamily x y (.inr 1)) ≠ 0 := hli.ne_zero (.inr 1)
  have hzero : TauCeti.FreeLieAlgebra.word R (pairFamily x y (.inr 1)) = 0 := by
    simp only [pairFamily, adPowWord_succ, adPowWord_zero, TauCeti.FreeLieAlgebra.word_mul,
      TauCeti.FreeLieAlgebra.word_of]
    exact hab.trivial _ _
  exact hne hzero

/-- **Complete abelianness dichotomy for free Lie algebras**: over any nontrivial commutative ring
`R`, `FreeLieAlgebra R α` is abelian if and only if `α` has at most one element. -/
theorem isLieAbelian_iff_subsingleton (R : Type*) [CommRing R] [Nontrivial R] {α : Type*} :
    IsLieAbelian (FreeLieAlgebra R α) ↔ Subsingleton α := by
  constructor
  · intro hab
    by_contra hns
    have _ : Nontrivial α := not_subsingleton_iff_nontrivial.mp hns
    exact not_isLieAbelian_of_nontrivial R hab
  · intro _
    exact isLieAbelian_of_subsingleton R

/-- Over any nontrivial commutative ring `R`, a free Lie algebra on at least two generators is not
finitely generated as an `R`-module. -/
theorem not_module_finite_of_nontrivial (R : Type*) [CommRing R] [Nontrivial R]
    {α : Type*} [Nontrivial α] :
    ¬ Module.Finite R (FreeLieAlgebra R α) := by
  intro hfin
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hli := linearIndependent_pairFamily_of_ne R hxy
  have _ : Finite (Fin 4 ⊕ ℕ) := hli.finite
  exact not_finite (Fin 4 ⊕ ℕ)

end PairIndependence

section GradedMonomialBasis

/-- **Infinite monomial basis theorem for multi-generator free Lie algebras**: over any field `k`
and for any two distinct generators `x ≠ y` in `α`, `FreeLieAlgebra k α` admits an infinite basis
consisting of bracketed words `TauCeti.FreeLieAlgebra.word k m` (`m ∈ S`) containing eight explicit
right-nested and commutator monomials of degree `≤ 4` in `x` and `y`. -/
theorem exists_infinite_monomial_basis_of_ne (k : Type*) [Field k] {α : Type*}
    {x y : α} (hxy : x ≠ y) :
    let X : FreeLieAlgebra k α := FreeLieAlgebra.of k x
    let Y : FreeLieAlgebra k α := FreeLieAlgebra.of k y
    ∃ (S : Set (FreeMagma α)) (b : Module.Basis S k (FreeLieAlgebra k α)),
      S.Infinite ∧
      (∀ m : S, b m = TauCeti.FreeLieAlgebra.word k m.val) ∧
      ({X, Y, ⁅X, Y⁆, ⁅X, ⁅X, Y⁆⁆, ⁅Y, ⁅X, Y⁆⁆,
        ⁅X, ⁅X, ⁅X, Y⁆⁆⁆, ⁅X, ⁅Y, ⁅X, Y⁆⁆⁆, ⁅Y, ⁅Y, ⁅X, Y⁆⁆⁆} :
          Set (FreeLieAlgebra k α)) ⊆ Set.range b := by
  have hli_f := linearIndependent_pairFamily_of_ne k hxy
  have hinj_m : Function.Injective (pairFamily x y) :=
    fun _ _ h ↦ hli_f.injective (congrArg _ h)
  have hli_on : LinearIndepOn k (TauCeti.FreeLieAlgebra.word k) (Set.range (pairFamily x y)) := by
    let e := Equiv.ofInjective (pairFamily x y) hinj_m
    refine (linearIndependent_equiv' e.symm ?_).mpr hli_f
    ext i
    exact congrArg _ (Equiv.apply_ofInjective_symm hinj_m i)
  obtain ⟨S, -, hsub, hspan_le, hli_S⟩ :=
    exists_linearIndepOn_extension hli_on (Set.subset_univ _)
  have htop_S : ⊤ ≤ Submodule.span k
      (Set.range (fun m : S ↦ TauCeti.FreeLieAlgebra.word k m.val)) := by
    have hrange : Set.range (fun m : S ↦ TauCeti.FreeLieAlgebra.word k m.val) =
        TauCeti.FreeLieAlgebra.word k '' S := by
      ext z
      simp only [Set.mem_range, Subtype.exists, exists_prop, Set.mem_image]
    rw [hrange, ← TauCeti.FreeLieAlgebra.span_range_word k α]
    apply Submodule.span_le.mpr
    simpa only [Set.image_univ] using hspan_le
  let b : Module.Basis S k (FreeLieAlgebra k α) := Module.Basis.mk hli_S htop_S
  refine ⟨S, b, (Set.infinite_range_of_injective hinj_m).mono hsub,
    fun m ↦ Module.Basis.mk_apply hli_S htop_S m, ?_⟩
  have mem_b : ∀ i : Fin 4 ⊕ ℕ,
      TauCeti.FreeLieAlgebra.word k (pairFamily x y i) ∈ Set.range b :=
    fun i ↦ ⟨⟨pairFamily x y i, hsub ⟨i, rfl⟩⟩, Module.Basis.mk_apply hli_S htop_S _⟩
  intro z hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [pairFamily, TauCeti.FreeLieAlgebra.word_of] using mem_b (.inl 0)
  · simpa [pairFamily, adPowWord_zero, TauCeti.FreeLieAlgebra.word_of] using mem_b (.inr 0)
  · simpa [pairFamily, adPowWord_succ, adPowWord_zero, TauCeti.FreeLieAlgebra.word_mul,
      TauCeti.FreeLieAlgebra.word_of] using mem_b (.inr 1)
  · simpa [pairFamily, adPowWord_succ, adPowWord_zero, TauCeti.FreeLieAlgebra.word_mul,
      TauCeti.FreeLieAlgebra.word_of] using mem_b (.inr 2)
  · simpa [pairFamily, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of] using
      mem_b (.inl 1)
  · simpa [pairFamily, adPowWord_succ, adPowWord_zero, TauCeti.FreeLieAlgebra.word_mul,
      TauCeti.FreeLieAlgebra.word_of] using mem_b (.inr 3)
  · simpa [pairFamily, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of] using
      mem_b (.inl 2)
  · simpa [pairFamily, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of] using
      mem_b (.inl 3)

/-- **Structure of free Lie algebras on one and two generators**: over any field `k`:
1. `FreeLieAlgebra k Unit` is isomorphic as a `k`-Lie algebra to `k`, is abelian, and has
   `Module.finrank k = 1`;
2. `FreeLieAlgebra k Bool` is internally graded by word length
   (`TauCeti.FreeLieAlgebra.homogeneousSubmodule k Bool`), is a free `k`-module, is non-abelian,
   and admits an infinite monomial basis containing
   `x, y, [x, y], [x, [x, y]], [y, [x, y]], [x, [x, [x, y]]], [x, [y, [x, y]]], [y, [y, [x, y]]]`.
-/
theorem freeLieAlgebra_singleton_and_pair (k : Type*) [Field k] :
    (Nonempty (FreeLieAlgebra k Unit ≃ₗ⁅k⁆ k) ∧
      IsLieAbelian (FreeLieAlgebra k Unit) ∧
      Module.finrank k (FreeLieAlgebra k Unit) = 1) ∧
    (DirectSum.IsInternal (TauCeti.FreeLieAlgebra.homogeneousSubmodule k Bool) ∧
      Module.Free k (FreeLieAlgebra k Bool) ∧
      ¬ IsLieAbelian (FreeLieAlgebra k Bool) ∧
      let x : FreeLieAlgebra k Bool := FreeLieAlgebra.of k false
      let y : FreeLieAlgebra k Bool := FreeLieAlgebra.of k true
      ∃ (S : Set (FreeMagma Bool)) (b : Module.Basis S k (FreeLieAlgebra k Bool)),
        S.Infinite ∧
        (∀ m : S, b m = TauCeti.FreeLieAlgebra.word k m.val) ∧
        ({x, y, ⁅x, y⁆, ⁅x, ⁅x, y⁆⁆, ⁅y, ⁅x, y⁆⁆,
          ⁅x, ⁅x, ⁅x, y⁆⁆⁆, ⁅x, ⁅y, ⁅x, y⁆⁆⁆, ⁅y, ⁅y, ⁅x, y⁆⁆⁆} :
            Set (FreeLieAlgebra k Bool)) ⊆ Set.range b) :=
  ⟨⟨⟨uniqueLieEquiv k⟩, isLieAbelian_of_subsingleton k, finrank_of_unique k⟩,
    TauCeti.FreeLieAlgebra.isInternal_homogeneousSubmodule k Bool,
    inferInstance,
    not_isLieAbelian_of_nontrivial k,
    exists_infinite_monomial_basis_of_ne k Bool.false_ne_true⟩

end GradedMonomialBasis

section Witnesses

/-- Concrete positive `[Nontrivial]` witness: `FreeLieAlgebra ℚ Unit` is nontrivial, abelian,
and one-dimensional over `ℚ`. -/
theorem rat_unit_witness :
    Nontrivial (FreeLieAlgebra ℚ Unit) ∧
      IsLieAbelian (FreeLieAlgebra ℚ Unit) ∧
      Module.finrank ℚ (FreeLieAlgebra ℚ Unit) = 1 :=
  ⟨(uniqueLieEquiv ℚ (α := Unit)).toLinearEquiv.toEquiv.nontrivial,
    isLieAbelian_of_subsingleton ℚ, finrank_of_unique ℚ⟩

/-- Concrete negative `[Nontrivial]` witness: `FreeLieAlgebra ℚ Bool` is nontrivial, non-abelian,
and infinite-dimensional over `ℚ`. -/
theorem rat_bool_witness :
    Nontrivial (FreeLieAlgebra ℚ Bool) ∧
      ¬ IsLieAbelian (FreeLieAlgebra ℚ Bool) ∧
      ¬ Module.Finite ℚ (FreeLieAlgebra ℚ Bool) := by
  have hnab := not_isLieAbelian_of_nontrivial ℚ (α := Bool)
  have hnt : Nontrivial (FreeLieAlgebra ℚ Bool) := by
    by_contra hsub
    have _ : Subsingleton (FreeLieAlgebra ℚ Bool) := not_nontrivial_iff_subsingleton.mp hsub
    exact hnab ⟨fun _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨hnt, hnab, not_module_finite_of_nontrivial ℚ⟩

end Witnesses

end FreeLieAlgebra
