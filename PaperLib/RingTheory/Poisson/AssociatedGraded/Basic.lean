module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.FilteredAlgebra.Basic

/-!
# Increasing `ℕ`-Filtrations, Associated Graded Algebras, and Almost-Commutative Filtrations

For an increasing `ℕ`-filtration `F : ℕ → Submodule R A` on a unital associative `R`-algebra `A`
satisfying `[IsRingFiltration F (Algebra.Filtration.prev F)]`, this module constructs the
associated graded `R`-algebra `Algebra.Filtration.AssociatedGraded F = ⨁ n, GradedPiece F n`
together with its principal symbol maps `principalSymbol` and `symbol`, functoriality
`mapAssociatedGraded` along filtered `R`-algebra homomorphisms (`IsFilteredAlgHom`), and the
almost-commutative and commutator-degree conditions `IsAlmostCommutative` and
`HasCommutatorDegree F d` (`1 ≤ d`) inducing `CommRing (AssociatedGraded F)` without diamonds.

## Main declarations

- `Algebra.Filtration.prev`, `Algebra.Filtration.isRingFiltration`,
  `Algebra.Filtration.GradedPiece`, `Algebra.Filtration.AssociatedGraded`,
  `Algebra.Filtration.principalSymbol`, `Algebra.Filtration.symbol`.
- `Algebra.Filtration.IsFilteredAlgHom`, `Algebra.Filtration.mapAssociatedGraded`,
  `Algebra.Filtration.IsAlmostCommutative`, `Algebra.Filtration.HasCommutatorDegree`,
  `Algebra.Filtration.instGCommRing`,
  `Algebra.Filtration.HasCommutatorDegree.commRingAssociatedGraded`,
  `Algebra.Filtration.isAlmostCommutative_iff_mul_comm`.

## References

* Andrey P. Jivkov, Muhammad Azeem, Aneirin Griffiths, Pieter D. Boom, *Incidence-based
  Combinatorial Geometry on Cell Complexes*, arXiv:2608.05186 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open scoped DirectSum

namespace Algebra.Filtration

/-! ### Increasing `ℕ`-filtrations, associated graded algebras, and filtered morphisms -/
section AlgebraFiltration
variable {R A B C : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [Ring B] [_root_.Algebra R B] [Ring C] [_root_.Algebra R C]

/-- Preceding filtration step `F_{n-1}` of `F : ℕ → Submodule R A`, with `prev F 0 = ⊥` and
`prev F (n + 1) = F n`. -/
def prev (F : ℕ → Submodule R A) : ℕ → Submodule R A
  | 0 => ⊥
  | n + 1 => F n

/-- Definitional unfolding of `Algebra.Filtration.prev`. -/
theorem prev_def (F : ℕ → Submodule R A) (n : ℕ) :
    prev F n = match n with | 0 => ⊥ | k + 1 => F k := by rfl

/-- The preceding filtration step at degree `0` is `⊥`. -/
@[simp, grind =] theorem prev_zero (F : ℕ → Submodule R A) : prev F 0 = ⊥ := by rfl

/-- The preceding filtration step at degree `n + 1` is `F n`. -/
@[simp, grind =] theorem prev_succ (F : ℕ → Submodule R A) (n : ℕ) : prev F (n + 1) = F n := by rfl

/-- Any monotone `ℕ`-indexed family of `R`-submodules forming a `SetLike.GradedMonoid` satisfies
`IsRingFiltration F (prev F)`. -/
theorem isRingFiltration {F : ℕ → Submodule R A} (hF : Monotone F) [SetLike.GradedMonoid F] :
    IsRingFiltration F (prev F) where
  mono := hF
  is_le {_ j} hij := by cases j with | zero => omega | succ j => exact hF (Nat.le_of_lt_succ hij)
  is_sup _ j hB := by
    cases j with | zero => exact bot_le | succ j => exact hB j (Nat.lt_succ_self j)

/-- Degree-`n` graded piece `F_n A / F_{n-1} A` of `F : ℕ → Submodule R A`. -/
abbrev GradedPiece (F : ℕ → Submodule R A) (n : ℕ) : Type _ :=
  F n ⧸ (prev F n).comap (F n).subtype

/-- Associated graded `R`-module/algebra `⨁ n : ℕ, GradedPiece F n` of `F : ℕ → Submodule R A`. -/
abbrev AssociatedGraded (F : ℕ → Submodule R A) : Type _ :=
  ⨁ n : ℕ, GradedPiece F n

/-- Degree-`n` principal symbol projection `F n →ₗ[R] GradedPiece F n`. -/
@[expose]
def principalSymbol (F : ℕ → Submodule R A) (n : ℕ) : F n →ₗ[R] GradedPiece F n :=
  Submodule.mkQ ((prev F n).comap (F n).subtype)

/-- Definitional unfolding of `Algebra.Filtration.principalSymbol`. -/
theorem principalSymbol_def (F : ℕ → Submodule R A) (n : ℕ) :
    principalSymbol F n = Submodule.mkQ ((prev F n).comap (F n).subtype) := by rfl

/-- `principalSymbol F n` is surjective onto `GradedPiece F n`. -/
theorem principalSymbol_surjective (F : ℕ → Submodule R A) (n : ℕ) :
    Function.Surjective (principalSymbol F n) :=
  Submodule.Quotient.mk_surjective _

/-- The principal symbol of `x : F n` vanishes iff `(x : A)` lies in `prev F n`. -/
@[simp, grind =]
theorem principalSymbol_eq_zero_iff (F : ℕ → Submodule R A) {n : ℕ} (x : F n) :
    principalSymbol F n x = 0 ↔ (x : A) ∈ prev F n := by
  rw [principalSymbol_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply]

/-- Homogeneous degree-`n` symbol map `F n →ₗ[R] AssociatedGraded F`. -/
@[expose]
noncomputable def symbol (F : ℕ → Submodule R A) (n : ℕ) : F n →ₗ[R] AssociatedGraded F :=
  DirectSum.lof R ℕ (GradedPiece F) n ∘ₗ principalSymbol F n

/-- Definitional unfolding of `Algebra.Filtration.symbol`. -/
theorem symbol_def (F : ℕ → Submodule R A) (n : ℕ) :
    symbol F n = DirectSum.lof R ℕ (GradedPiece F) n ∘ₗ principalSymbol F n := by rfl

/-- Rewrites `DirectSum.lof` composed with `principalSymbol` to `symbol`. -/
@[simp]
theorem lof_principalSymbol (F : ℕ → Submodule R A) (n : ℕ) (x : F n) :
    DirectSum.lof R ℕ (GradedPiece F) n (principalSymbol F n x) = symbol F n x := by rfl

/-- The homogeneous symbol `symbol F n x` vanishes iff `(x : A)` lies in `prev F n`. -/
@[simp, grind =]
theorem symbol_eq_zero_iff (F : ℕ → Submodule R A) {n : ℕ} (x : F n) :
    symbol F n x = 0 ↔ (x : A) ∈ prev F n := by
  refine ⟨fun h ↦ (principalSymbol_eq_zero_iff F x).mp ?_, fun hx ↦ ?_⟩
  · have hn := congrArg (fun z : AssociatedGraded F ↦ z n) h
    rw [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
      DirectSum.zero_apply] at hn
    exact hn
  · rw [symbol_def, LinearMap.comp_apply, (principalSymbol_eq_zero_iff F x).mpr hx, map_zero]

@[elab_as_elim]
private lemma symbol_induction {F : ℕ → Submodule R A} {motive : AssociatedGraded F → Prop}
    (u : AssociatedGraded F) (zero : motive 0)
    (of : ∀ (n : ℕ) (x : F n), motive (symbol F n x))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive u := by
  induction u using DirectSum.induction_on with
  | zero => exact zero
  | of n a => obtain ⟨x, rfl⟩ := principalSymbol_surjective F n a; exact of n x
  | add _ _ ih₁ ih₂ => exact add _ _ ih₁ ih₂

private lemma linearMap_ext_symbol {F : ℕ → Submodule R A} {M : Type*} [AddCommGroup M]
    [Module R M] {f g : AssociatedGraded F →ₗ[R] M}
    (h : ∀ (n : ℕ) (x : F n), f (symbol F n x) = g (symbol F n x)) : f = g :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ by
    obtain ⟨x, rfl⟩ := principalSymbol_surjective F n u
    exact h n x

private lemma coe_cast_filtration (F : ℕ → Submodule R A) {i j : ℕ} (h : i = j) (x : F i) :
    ((_root_.cast (congrArg (fun k ↦ ↥(F k)) h) x : F j) : A) = x.val := by subst h; rfl

private lemma gradedPiece_cast_mk (F : ℕ → Submodule R A) {i j : ℕ} (h : i = j) (x : F i) :
    _root_.cast (congrArg (GradedPiece F) h) (principalSymbol F i x) =
      principalSymbol F j (_root_.cast (congrArg (fun k ↦ ↥(F k)) h) x) := by subst h; rfl

private lemma symbol_congr_deg {F : ℕ → Submodule R A} {m n : ℕ} (h : m = n) {a b : A}
    (ha : a ∈ F m) (hb : b ∈ F n) (hab : a = b) : symbol F m ⟨a, ha⟩ = symbol F n ⟨b, hb⟩ := by
  subst h; subst hab; rfl
section RingStructure
variable (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]

/-- Monotonicity of `F` from `[IsRingFiltration F (prev F)]`. -/
theorem mono : Monotone F := IsFiltration.mono (F_lt := prev F)

/-- `algebraMap R A r` lies in filtration degree `0`. -/
theorem algebraMap_mem_zero (r : R) : algebraMap R A r ∈ F 0 :=
  _root_.Algebra.algebraMap_eq_smul_one (A := A) r ▸ (F 0).smul_mem r (SetLike.one_mem_graded F)

private lemma mul_mem_prev_left {i j : ℕ} {a b : A} (ha : a ∈ prev F i) (hb : b ∈ F j) :
    a * b ∈ prev F (i + j) := by
  cases i with
  | zero => rw [prev_zero, Submodule.mem_bot] at ha; simp [ha]
  | succ i => rw [Nat.succ_add, prev_succ]; exact SetLike.mul_mem_graded ha hb

private lemma mul_mem_prev_right {i j : ℕ} {a b : A} (ha : a ∈ F i) (hb : b ∈ prev F j) :
    a * b ∈ prev F (i + j) := by
  cases j with
  | zero => rw [prev_zero, Submodule.mem_bot] at hb; simp [hb]
  | succ j => rw [Nat.add_succ, prev_succ]; exact SetLike.mul_mem_graded ha hb

/-- Induced `R`-bilinear multiplication on homogeneous graded pieces. -/
def gradedMul (i j : ℕ) : GradedPiece F i →ₗ[R] GradedPiece F j →ₗ[R] GradedPiece F (i + j) :=
  LinearMap.liftQ₂ ((prev F i).comap (F i).subtype) ((prev F j).comap (F j).subtype)
    { toFun := fun x ↦
        { toFun := fun y ↦ principalSymbol F (i +
          j) ⟨x.val * y.val, SetLike.mul_mem_graded x.property y.property⟩
          map_add' := fun y₁ y₂ ↦ by
            rw [← map_add]; exact congrArg _ (Subtype.ext (mul_add x.val y₁.val y₂.val))
          map_smul' := fun r y ↦ by
            rw [← map_smul]; exact congrArg _ (Subtype.ext (mul_smul_comm r x.val y.val)) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← map_add]
        exact congrArg _ (Subtype.ext (add_mul x₁.val x₂.val y.val))
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ← map_smul]
        exact congrArg _ (Subtype.ext (smul_mul_assoc r x.val y.val)) }
    (fun _ hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦
      (principalSymbol_eq_zero_iff F _).mpr (mul_mem_prev_left F hx y.property))
    (fun _ hy ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun x ↦
      (principalSymbol_eq_zero_iff F _).mpr (mul_mem_prev_right F x.property hy))

/-- Multiplying principal symbols of `x : F i` and `y : F j` via `gradedMul F i j` yields the
principal symbol of `x * y` in degree `i + j`. -/
@[simp]
theorem gradedMul_principalSymbol (i j : ℕ) (x : F i) (y : F j) :
    gradedMul F i j (principalSymbol F i x) (principalSymbol F j y) =
      principalSymbol F (i + j) ⟨x.val * y.val, SetLike.mul_mem_graded x.property y.property⟩ := by
  rw [gradedMul]; exact LinearMap.liftQ₂_mk _ _ x y

private lemma gradedMul_mk_eq_cast {i j k : ℕ} (h : i + j = k) (x : F i) (y : F j) (z : F k)
    (hz : x.val * y.val = z.val) :
    _root_.cast (congrArg (GradedPiece F) h)
        (gradedMul F i j (principalSymbol F i x) (principalSymbol F j y)) =
      principalSymbol F k z := by
  rw [gradedMul_principalSymbol, gradedPiece_cast_mk F h]
  exact congrArg (principalSymbol F k) (Subtype.ext ((coe_cast_filtration F h _).trans hz))

/-- Degree-zero multiplicative identity `σ_0(1)` in `GradedPiece F 0`. -/
@[expose]
def gradedOne : GradedPiece F 0 := principalSymbol F 0 ⟨1, SetLike.one_mem_graded F⟩

/-- Definitional unfolding of `Algebra.Filtration.gradedOne`. -/
lemma gradedOne_def :
    gradedOne F = principalSymbol F 0 ⟨1, SetLike.one_mem_graded F⟩ :=
  rfl

/-- Additive degree-zero scalar map `R →+ GradedPiece F 0`. -/
@[expose]
def gradedAlgebraMapZero : R →+ GradedPiece F 0 where
  toFun r := principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩
  map_zero' := by rw [principalSymbol_eq_zero_iff]; simp
  map_add' r s := by
    rw [← map_add]
    exact congrArg (principalSymbol F 0) (Subtype.ext (map_add (algebraMap R A) r s))

/-- Evaluation of `Algebra.Filtration.gradedAlgebraMapZero` on `r : R`. -/
@[simp, grind =]
lemma gradedAlgebraMapZero_apply (r : R) :
    gradedAlgebraMapZero F r = principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩ :=
  rfl

/-- `GradedMonoid.GOne` instance on `GradedPiece F`. -/
instance instGOne : GradedMonoid.GOne (GradedPiece F) where one := gradedOne F

/-- `GradedMonoid.GMul` instance on `GradedPiece F`. -/
instance instGMul : GradedMonoid.GMul (GradedPiece F) where mul {_ _} x y := gradedMul F _ _ x y

/-- `GradedMonoid.GMonoid` instance on `GradedPiece F`. -/
instance instGMonoid : GradedMonoid.GMonoid (GradedPiece F) :=
  { instGMul F, instGOne F with
    one_mul := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.zero_add k) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.zero_add k)) <| by
        obtain ⟨x, rfl⟩ := principalSymbol_surjective F k x
        exact gradedMul_mk_eq_cast F (Nat.zero_add k) ⟨1, SetLike.one_mem_graded F⟩ x x
          (one_mul x.val)
    mul_one := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.add_zero k) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.add_zero k)) <| by
        obtain ⟨x, rfl⟩ := principalSymbol_surjective F k x
        exact gradedMul_mk_eq_cast F (Nat.add_zero k) x ⟨1, SetLike.one_mem_graded F⟩ x
          (mul_one x.val)
    mul_assoc := fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ↦ Sigma.ext (Nat.add_assoc i j k) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.add_assoc i j k)) <| by
        obtain ⟨x, rfl⟩ := principalSymbol_surjective F i x
        obtain ⟨y, rfl⟩ := principalSymbol_surjective F j y
        obtain ⟨z, rfl⟩ := principalSymbol_surjective F k z
        change _root_.cast _ (gradedMul F (i + j) k
            (gradedMul F i j (principalSymbol F i x) (principalSymbol F j y))
            (principalSymbol F k z)) =
          gradedMul F i (j + k) (principalSymbol F i x)
            (gradedMul F j k (principalSymbol F j y) (principalSymbol F k z))
        rw [gradedMul_principalSymbol, gradedMul_principalSymbol, gradedMul_principalSymbol]
        exact gradedMul_mk_eq_cast F (Nat.add_assoc i j k)
          ⟨x.val * y.val, SetLike.mul_mem_graded x.property y.property⟩ z
          ⟨x.val * (y.val * z.val),
            SetLike.mul_mem_graded x.property (SetLike.mul_mem_graded y.property z.property)⟩
          (mul_assoc x.val y.val z.val) }

/-- `DirectSum.GRing` instance on `GradedPiece F`. -/
instance instGRing : DirectSum.GRing (GradedPiece F) where
  mul_zero x := (gradedMul F _ _ x).map_zero
  zero_mul x := by change gradedMul F _ _ 0 x = 0; rw [LinearMap.map_zero]; rfl
  mul_add x y z := (gradedMul F _ _ x).map_add y z
  add_mul x y z := by change gradedMul F _ _ (x + y) z = _; rw [LinearMap.map_add]; rfl
  natCast n := gradedAlgebraMapZero F n
  natCast_zero := by change gradedAlgebraMapZero F (0 : ℕ) = 0; rw [Nat.cast_zero, map_zero]
  natCast_succ n := by
    change gradedAlgebraMapZero F ((n + 1 : ℕ) : R) = gradedAlgebraMapZero F n + gradedOne F
    rw [Nat.cast_succ, map_add]; congr 1
    exact congrArg (principalSymbol F 0) (Subtype.ext (map_one (algebraMap R A)))
  intCast z := gradedAlgebraMapZero F z
  intCast_ofNat n := by
    change gradedAlgebraMapZero F ((n : ℤ) : R) = gradedAlgebraMapZero F n; norm_cast
  intCast_negSucc_ofNat n := by
    change gradedAlgebraMapZero F ((Int.negSucc n : ℤ) : R) =
      -gradedAlgebraMapZero F ((n + 1 : ℕ) : R)
    rw [Int.cast_negSucc, map_neg]

/-- `DirectSum.GSemiring` instance on `GradedPiece F`. -/
instance instGSemiring : DirectSum.GSemiring (GradedPiece F) :=
  @DirectSum.GRing.toGSemiring ℕ (GradedPiece F) _ _ (instGRing F)

/-- `DirectSum.GAlgebra` instance on `GradedPiece F`. -/
instance instGAlgebra : DirectSum.GAlgebra R (GradedPiece F) where
  toFun := gradedAlgebraMapZero F
  map_one := congrArg (principalSymbol F 0) (Subtype.ext (map_one (algebraMap R A)))
  map_mul r s := Sigma.ext rfl <| heq_of_eq <| by
    change principalSymbol F 0 ⟨algebraMap R A (r * s), algebraMap_mem_zero F (r * s)⟩ =
      gradedMul F 0 0 (principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩)
        (principalSymbol F 0 ⟨algebraMap R A s, algebraMap_mem_zero F s⟩)
    rw [gradedMul_principalSymbol]
    exact congrArg (principalSymbol F 0) (Subtype.ext (map_mul (algebraMap R A) r s))
  commutes r := fun ⟨k, x⟩ ↦ Sigma.ext ((Nat.zero_add k).trans (Nat.add_zero k).symm) <|
    heq_of_cast_eq (congrArg (GradedPiece F) ((Nat.zero_add k).trans (Nat.add_zero k).symm)) <| by
      obtain ⟨x, rfl⟩ := principalSymbol_surjective F k x
      change _root_.cast _ (gradedMul F 0 k
          (principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩)
          (principalSymbol F k x)) =
        gradedMul F k 0 (principalSymbol F k x)
          (principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩)
      conv_rhs => rw [gradedMul_principalSymbol]
      exact gradedMul_mk_eq_cast F ((Nat.zero_add k).trans (Nat.add_zero k).symm)
        ⟨algebraMap R A r, algebraMap_mem_zero F r⟩ x
        ⟨x.val * algebraMap R A r, SetLike.mul_mem_graded x.property (algebraMap_mem_zero F r)⟩
        (_root_.Algebra.commutes r x.val)
  smul_def r := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.zero_add k).symm <|
    heq_of_cast_eq (congrArg (GradedPiece F) (Nat.zero_add k).symm) <| by
      obtain ⟨x, rfl⟩ := principalSymbol_surjective F k x
      change _root_.cast _ (r • principalSymbol F k x) =
        gradedMul F 0 k (principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩)
          (principalSymbol F k x)
      symm; rw [← map_smul]
      simpa only [_root_.cast_cast, _root_.cast_eq] using
        congrArg (_root_.cast (congrArg (GradedPiece F) (Nat.zero_add k).symm))
          (gradedMul_mk_eq_cast F (Nat.zero_add k)
            ⟨algebraMap R A r, algebraMap_mem_zero F r⟩ x (r • x)
            (_root_.Algebra.smul_def r x.val).symm)

/-- Associated graded `Ring` structure on `AssociatedGraded F`. -/
noncomputable instance instRingAssociatedGraded : Ring (AssociatedGraded F) :=
  DirectSum.ring (GradedPiece F)

/-- Multiplication of homogeneous symbols satisfies
`symbol F i x * symbol F j y = symbol F (i + j) (x * y)`. -/
@[simp, grind =]
theorem symbol_mul_symbol {i j : ℕ} (x : F i) (y : F j) :
    symbol F i x * symbol F j y =
      symbol F (i + j) ⟨x.val * y.val, SetLike.mul_mem_graded x.property y.property⟩ := by
  simp only [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_mul_of]
  exact congrArg (DirectSum.of (GradedPiece F) (i + j)) (gradedMul_principalSymbol F i j x y)

/-- The homogeneous symbol of `1 : F 0` is `1 : AssociatedGraded F`. -/
@[simp, grind =]
theorem symbol_one : symbol F 0 ⟨1, SetLike.one_mem_graded F⟩ = 1 := by rfl

/-- The homogeneous symbol of `algebraMap R A r` in degree `0` equals
`algebraMap R (AssociatedGraded F) r`. -/
@[simp, grind =]
theorem symbol_algebraMap (r : R) :
    symbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩ =
      algebraMap R (AssociatedGraded F) r := by
  change DirectSum.of (GradedPiece F) 0 (gradedAlgebraMapZero F r) = _; rfl
end RingStructure

/-- A unital `R`-algebra homomorphism `φ : A →ₐ[R] B` is filtered with respect to `FA` and `FB` if
`φ (FA n) ⊆ FB n` for every `n : ℕ`. -/
def IsFilteredAlgHom (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (φ : A →ₐ[R] B) : Prop :=
  ∀ (n : ℕ) ⦃a : A⦄, a ∈ FA n → φ a ∈ FB n

/-- Characterization of `IsFilteredAlgHom` as degree-preserving membership on every `FA n`. -/
@[grind =]
theorem isFilteredAlgHom_iff (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (φ : A →ₐ[R] B) :
    IsFilteredAlgHom FA FB φ ↔ ∀ (n : ℕ) ⦃a : A⦄, a ∈ FA n → φ a ∈ FB n := Iff.rfl

/-- The identity `R`-algebra morphism is a filtered algebra morphism. -/
theorem isFilteredAlgHom_id (FA : ℕ → Submodule R A) :
    IsFilteredAlgHom FA FA (AlgHom.id R A) := fun _ _ ha ↦ ha

/-- Composition of filtered `R`-algebra morphisms is a filtered `R`-algebra morphism. -/
theorem IsFilteredAlgHom.comp {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    {FC : ℕ → Submodule R C} {ψ : B →ₐ[R] C} {φ : A →ₐ[R] B}
    (hψ : IsFilteredAlgHom FB FC ψ) (hφ : IsFilteredAlgHom FA FB φ) :
    IsFilteredAlgHom FA FC (ψ.comp φ) := fun n _ ha ↦ hψ n (hφ n ha)

/-- Induced `R`-linear map on the `n`-th graded piece from `hφ : IsFilteredAlgHom FA FB φ`. -/
def mapGradedPiece {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B} {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) (n : ℕ) : GradedPiece FA n →ₗ[R] GradedPiece FB n :=
  Submodule.mapQ ((prev FA n).comap (FA n).subtype) ((prev FB n).comap (FB n).subtype)
    { toFun := fun x ↦ ⟨φ x.val, (isFilteredAlgHom_iff FA FB φ).mp hφ n x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add φ x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul φ r x.val) }
    (fun x hx ↦ by
      cases n with
      | zero =>
        change x.val ∈ (⊥ : Submodule R A) at hx; rw [Submodule.mem_bot] at hx
        change φ x.val ∈ (⊥ : Submodule R B); simp [hx]
      | succ n => exact (isFilteredAlgHom_iff FA FB φ).mp hφ n hx)

/-- `mapGradedPiece hφ n` sends the principal symbol of `x : FA n` to that of `φ x`. -/
@[simp]
theorem mapGradedPiece_principalSymbol {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) (n : ℕ) (x : FA n) :
    mapGradedPiece hφ n (principalSymbol FA n x) =
      principalSymbol FB n ⟨φ x.val, (isFilteredAlgHom_iff FA FB φ).mp hφ n x.property⟩ := by rfl

/-- Induced graded `R`-algebra homomorphism `AssociatedGraded FA →ₐ[R] AssociatedGraded FB` of a
filtered `R`-algebra homomorphism `φ : A →ₐ[R] B`. -/
noncomputable def mapAssociatedGraded {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) : AssociatedGraded FA →ₐ[R] AssociatedGraded FB :=
  AlgHom.ofLinearMap
    (DirectSum.toModule R ℕ (AssociatedGraded FB) fun n ↦
      DirectSum.lof R ℕ (GradedPiece FB) n ∘ₗ mapGradedPiece hφ n)
    (by
      rw [← symbol_one FA, symbol_def, LinearMap.comp_apply, DirectSum.toModule_lof,
        LinearMap.comp_apply, mapGradedPiece_principalSymbol, lof_principalSymbol, ← symbol_one FB]
      exact congrArg (symbol FB 0) (Subtype.ext (map_one φ)))
    (fun x y ↦ by
      let L := DirectSum.toModule R ℕ (AssociatedGraded FB) fun n ↦
        DirectSum.lof R ℕ (GradedPiece FB) n ∘ₗ mapGradedPiece hφ n
      have hl : ∀ (k : ℕ) (z : FA k), L (symbol FA k z) =
          symbol FB k ⟨φ z.val, (isFilteredAlgHom_iff FA FB φ).mp hφ k z.property⟩ := fun k z ↦ by
        rw [symbol_def, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.comp_apply,
          mapGradedPiece_principalSymbol, lof_principalSymbol]
      refine symbol_induction x (by simp) (fun i a ↦ symbol_induction y (by simp) (fun j b ↦ ?_)
        (fun _ _ ih₁ ih₂ ↦ by rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add]))
        (fun _ _ ih₁ ih₂ ↦ by rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul])
      change L (symbol FA i a * symbol FA j b) = L (symbol FA i a) * L (symbol FA j b)
      rw [symbol_mul_symbol, hl, hl, hl, symbol_mul_symbol]
      exact congrArg (symbol FB (i + j)) (Subtype.ext (map_mul φ a.val b.val)))

/-- Underlying `R`-linear map formula for `Algebra.Filtration.mapAssociatedGraded`. -/
theorem mapAssociatedGraded_def {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) :
    (mapAssociatedGraded hφ).toLinearMap =
      DirectSum.toModule R ℕ (AssociatedGraded FB) fun n ↦
        DirectSum.lof R ℕ (GradedPiece FB) n ∘ₗ mapGradedPiece hφ n := by rfl

/-- `mapAssociatedGraded hφ` maps homogeneous symbols `symbol FA n x` to `symbol FB n (φ x)`. -/
@[simp, grind =]
theorem mapAssociatedGraded_symbol {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) {n : ℕ} (x : FA n) :
    mapAssociatedGraded hφ (symbol FA n x) =
      symbol FB n ⟨φ x.val, (isFilteredAlgHom_iff FA FB φ).mp hφ n x.property⟩ := by
  change (mapAssociatedGraded hφ).toLinearMap (DirectSum.lof R ℕ _ n (principalSymbol FA n x)) = _
  rw [mapAssociatedGraded_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    mapGradedPiece_principalSymbol, lof_principalSymbol]

/-- Functoriality of `mapAssociatedGraded` on the identity filtered algebra morphism. -/
@[simp]
theorem mapAssociatedGraded_id (FA : ℕ → Submodule R A) [IsRingFiltration FA (prev FA)] :
    mapAssociatedGraded (isFilteredAlgHom_id FA) = AlgHom.id R (AssociatedGraded FA) :=
  AlgHom.toLinearMap_injective <| linearMap_ext_symbol fun _ x ↦
    mapAssociatedGraded_symbol (isFilteredAlgHom_id FA) x

/-- Functoriality of `mapAssociatedGraded` under composition of filtered `R`-algebra morphisms. -/
theorem mapAssociatedGraded_comp {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    {FC : ℕ → Submodule R C} [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)]
    [IsRingFiltration FC (prev FC)] {ψ : B →ₐ[R] C} {φ : A →ₐ[R] B}
    (hψ : IsFilteredAlgHom FB FC ψ) (hφ : IsFilteredAlgHom FA FB φ) :
    mapAssociatedGraded (hψ.comp hφ) = (mapAssociatedGraded hψ).comp (mapAssociatedGraded hφ) :=
  AlgHom.toLinearMap_injective <| linearMap_ext_symbol fun _ x ↦ by
    change mapAssociatedGraded (hψ.comp hφ) (symbol FA _ x) =
      mapAssociatedGraded hψ (mapAssociatedGraded hφ (symbol FA _ x))
    simp

/-! ### Almost-commutative filtrations and commutator degree -/

/-- An increasing `ℕ`-filtration `F` has commutator degree `d` (`1 ≤ d`) if `[a, b] = 0` whenever
`a ∈ F i`, `b ∈ F j`, `i + j < d` and `[a, b] ∈ F (i + j - d)` whenever `d ≤ i + j`. -/
def HasCommutatorDegree (F : ℕ → Submodule R A) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∀ ⦃i j : ℕ⦄ ⦃a b : A⦄, a ∈ F i → b ∈ F j →
    (i + j < d → a * b - b * a = 0) ∧ (d ≤ i + j → a * b - b * a ∈ F (i + j - d))

/-- Characterization of `HasCommutatorDegree F d` in terms of `1 ≤ d`, commutator vanishing below
degree `d`, and commutator degree drop by `d` at or above degree `d`. -/
@[grind =]
theorem hasCommutatorDegree_iff (F : ℕ → Submodule R A) (d : ℕ) :
    HasCommutatorDegree F d ↔
      1 ≤ d ∧ ∀ ⦃i j : ℕ⦄ ⦃a b : A⦄, a ∈ F i → b ∈ F j →
        (i + j < d → a * b - b * a = 0) ∧ (d ≤ i + j → a * b - b * a ∈ F (i + j - d)) := Iff.rfl

/-- Positivity `1 ≤ d` of the commutator degree. -/
theorem HasCommutatorDegree.one_le {F : ℕ → Submodule R A} {d : ℕ} (hd : HasCommutatorDegree F d) :
    1 ≤ d := hd.1

/-- Commutator vanishing `a * b - b * a = 0` below total filtration degree `d`. -/
theorem HasCommutatorDegree.commutator_eq_zero_of_lt {F : ℕ → Submodule R A} {d i j : ℕ}
    (hd : HasCommutatorDegree F d) {a b : A} (ha : a ∈ F i) (hb : b ∈ F j) (hij : i + j < d) :
    a * b - b * a = 0 := (hd.2 ha hb).1 hij

/-- Commutator order bound `a * b - b * a ∈ F (i + j - d)` at or above total degree `d`. -/
theorem HasCommutatorDegree.commutator_mem_of_le {F : ℕ → Submodule R A} {d i j : ℕ}
    (hd : HasCommutatorDegree F d) {a b : A} (ha : a ∈ F i) (hb : b ∈ F j) (hij : d ≤ i + j) :
    a * b - b * a ∈ F (i + j - d) := (hd.2 ha hb).2 hij

/-- An `ℕ`-filtration `F` is almost commutative if every commutator of elements in `F i` and `F j`
lies in `prev F (i + j)`. -/
class IsAlmostCommutative (F : ℕ → Submodule R A) : Prop where
  /-- Commutators drop total filtration degree by at least `1`. -/
  commutator_mem_prev : ∀ ⦃i j : ℕ⦄ ⦃a b : A⦄, a ∈ F i → b ∈ F j → a * b - b * a ∈ prev F (i + j)

/-- Characterization of `IsAlmostCommutative F` in terms of commutators landing in
`prev F (i + j)`. -/
@[grind =]
theorem isAlmostCommutative_iff (F : ℕ → Submodule R A) :
    IsAlmostCommutative F ↔
      ∀ ⦃i j : ℕ⦄ ⦃a b : A⦄, a ∈ F i → b ∈ F j → a * b - b * a ∈ prev F (i + j) :=
  ⟨fun h ↦ h.commutator_mem_prev, fun h ↦ ⟨h⟩⟩

/-- Every filtration on a commutative ring is almost commutative. -/
instance isAlmostCommutative_of_commRing {P : Type*} [CommRing P] [_root_.Algebra R P]
    (F : ℕ → Submodule R P) : IsAlmostCommutative F where
  commutator_mem_prev _ _ a b _ _ := by rw [mul_comm a b, sub_self]; exact zero_mem _

/-- `IsAlmostCommutative F` is equivalent to `HasCommutatorDegree F 1`. -/
theorem isAlmostCommutative_iff_hasCommutatorDegree_one (F : ℕ → Submodule R A) :
    IsAlmostCommutative F ↔ HasCommutatorDegree F 1 := by
  rw [isAlmostCommutative_iff, hasCommutatorDegree_iff]
  refine ⟨fun h ↦ ⟨le_rfl, fun {i j a b} ha hb ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩⟩,
    fun ⟨_, h⟩ i j a b ha hb ↦ ?_⟩
  · have hij0 : i + j = 0 := by omega
    simpa [hij0] using h ha hb
  · obtain ⟨k, hk⟩ : ∃ k, i + j = k + 1 := ⟨i + j - 1, by omega⟩
    simpa [hk] using h ha hb
  · cases hk : i + j with
    | zero => rw [(h ha hb).1 (by omega)]; exact zero_mem _
    | succ k =>
      have hk' : i + j - 1 = k := by omega
      rw [prev_succ, ← hk']; exact (h ha hb).2 (by omega)

/-- Any increasing algebra filtration of commutator degree `d` is almost commutative. -/
theorem HasCommutatorDegree.isAlmostCommutative {F : ℕ → Submodule R A}
    [IsRingFiltration F (prev F)] {d : ℕ} (hd : HasCommutatorDegree F d) :
    IsAlmostCommutative F where
  commutator_mem_prev {i j a b} ha hb := by
    have hd1 := hd.one_le
    cases hk : i + j with
    | zero => rw [hd.commutator_eq_zero_of_lt ha hb (by omega)]; exact zero_mem _
    | succ k =>
      rw [prev_succ]
      by_cases hij : i + j < d
      · rw [hd.commutator_eq_zero_of_lt ha hb hij]; exact zero_mem _
      · exact mono F (by omega : i + j - d ≤ k)
          (hd.commutator_mem_of_le ha hb (Nat.le_of_not_lt hij))

/-- `DirectSum.GCommRing` structure on `GradedPiece F` for an almost-commutative filtration. -/
instance instGCommRing (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    [IsAlmostCommutative F] : DirectSum.GCommRing (GradedPiece F) :=
  { instGRing F with
    mul_comm := fun ⟨i, u⟩ ⟨j, v⟩ ↦ Sigma.ext (Nat.add_comm i j) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.add_comm i j)) <| by
        obtain ⟨x, rfl⟩ := principalSymbol_surjective F i u
        obtain ⟨y, rfl⟩ := principalSymbol_surjective F j v
        change _root_.cast _ (gradedMul F i j (principalSymbol F i x) (principalSymbol F j y)) =
          gradedMul F j i (principalSymbol F j y) (principalSymbol F i x)
        rw [gradedMul_principalSymbol, gradedMul_principalSymbol,
          gradedPiece_cast_mk F (Nat.add_comm i j), ← sub_eq_zero, ← map_sub,
          principalSymbol_eq_zero_iff]
        change ((_root_.cast (congrArg (fun k ↦ ↥(F k)) (Nat.add_comm i j))
            (⟨x.val * y.val, SetLike.mul_mem_graded x.property y.property⟩ : F (i + j)) : F (j +
              i)) : A) -
            (y.val * x.val) ∈ prev F (j + i)
        rw [coe_cast_filtration F (Nat.add_comm i j), Nat.add_comm j i]
        exact IsAlmostCommutative.commutator_mem_prev x.property y.property }

/-- Associated graded `CommRing` structure on `AssociatedGraded F` for an almost-commutative
filtration, sharing `instRingAssociatedGraded F` definitionally (`rfl`). -/
noncomputable instance instCommRingAssociatedGraded (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F] : CommRing (AssociatedGraded F) :=
  DirectSum.commRing (GradedPiece F)

/-- `DirectSum.GCommRing` witness from `hd : HasCommutatorDegree F d`. -/
@[expose, instance_reducible]
def HasCommutatorDegree.gCommRing {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)] {d : ℕ}
    (hd : HasCommutatorDegree F d) : DirectSum.GCommRing (GradedPiece F) :=
  let _ := hd.isAlmostCommutative; inferInstance

/-- Explicit `CommRing (AssociatedGraded F)` induced by `hd : HasCommutatorDegree F d`, sharing
`instRingAssociatedGraded F` definitionally (`toRing = instRingAssociatedGraded F` by `rfl`). -/
@[expose, instance_reducible]
noncomputable def HasCommutatorDegree.commRingAssociatedGraded {F : ℕ → Submodule R A}
    [IsRingFiltration F (prev F)] {d : ℕ} (hd : HasCommutatorDegree F d) :
    CommRing (AssociatedGraded F) :=
  let _ := hd.isAlmostCommutative; inferInstance

/-- The induced `CommRing` on `AssociatedGraded F` shares `instRingAssociatedGraded F`
definitionally (`rfl`). -/
theorem HasCommutatorDegree.commRingAssociatedGraded_toRing {F : ℕ → Submodule R A}
    [IsRingFiltration F (prev F)] {d : ℕ} (hd : HasCommutatorDegree F d) :
    hd.commRingAssociatedGraded.toRing = instRingAssociatedGraded F := by rfl

/-- `IsAlmostCommutative F` holds if and only if multiplication on `AssociatedGraded F` is
commutative. -/
theorem isAlmostCommutative_iff_mul_comm (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] :
    IsAlmostCommutative F ↔ ∀ x y : AssociatedGraded F, x * y = y * x := by
  refine ⟨fun h x y ↦ by let _ := h; exact mul_comm x y, fun hcomm ↦ ⟨fun {i j a b} ha hb ↦ ?_⟩⟩
  have hxy := hcomm (symbol F i ⟨a, ha⟩) (symbol F j ⟨b, hb⟩)
  rw [symbol_mul_symbol, symbol_mul_symbol] at hxy
  have hdeg : symbol F (j + i) ⟨b * a, SetLike.mul_mem_graded hb ha⟩ =
      symbol F (i + j) ⟨b * a, Nat.add_comm j i ▸ SetLike.mul_mem_graded hb ha⟩ :=
    symbol_congr_deg (Nat.add_comm j i) _ _ rfl
  have hsub : symbol F (i + j) ⟨a * b, SetLike.mul_mem_graded ha hb⟩ -
      symbol F (i + j) ⟨b * a, Nat.add_comm j i ▸ SetLike.mul_mem_graded hb ha⟩ = 0 := by
    rw [hxy, hdeg, sub_self]
  rw [← map_sub, symbol_eq_zero_iff] at hsub
  exact hsub
end AlgebraFiltration

/-! ### `[Nontrivial R]` non-vacuity and separation witnesses -/

section Witnesses

/-- Over `[Nontrivial R]`, the constant `⊤`-filtration on `Module.End R (R × R)` is a ring
filtration that is not almost commutative. -/
theorem not_isAlmostCommutative_const_top_end (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsAlmostCommutative
      (fun _ : ℕ ↦ (⊤ : Submodule R (Module.End R (R × R)))) := by
  intro h
  let F : ℕ → Submodule R (Module.End R (R × R)) := fun _ ↦ ⊤
  let f : Module.End R (R × R) := LinearMap.inl R R R ∘ₗ LinearMap.snd R R R
  let g : Module.End R (R × R) := LinearMap.inr R R R ∘ₗ LinearMap.fst R R R
  have hmem : f * g - g * f ∈ prev F (0 + 0) :=
    h.commutator_mem_prev (i := 0) (j := 0) Submodule.mem_top Submodule.mem_top
  rw [Nat.add_zero, prev_zero, Submodule.mem_bot] at hmem
  have h0 : ((f * g - g * f) (1, 0)).1 = 0 := by rw [hmem]; rfl
  have h1 : ((f * g - g * f) (1, 0)).1 = 1 := by
    change (f (g (1, 0)) - g (f (1, 0))).1 = 1
    simp [f, g]
  exact one_ne_zero (h1.symm.trans h0)

end Witnesses
end Algebra.Filtration
