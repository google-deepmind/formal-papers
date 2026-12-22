module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal
public import TauCeti.Algebra.Lie.SpecialLinear.OffDiagonal

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Finrank

/-!
# Diagonal Cartan, Parabolic, Borel, and Seaweed Subalgebras of `sl n R`

Structural theory of Cartan-containing, parabolic, Borel, and seaweed (biparabolic) Lie subalgebras
of `sl n R` over any commutative ring `R`, together with Kostant's principal diagonal element and
the Frobenius theorem for `firstMaxParabolic m R` in `sl (Fin m) R`.

## Main declarations

* `LieAlgebra.SpecialLinear.diagonalCartan`, `LieAlgebra.SpecialLinear.tracelessDiagUnit`,
  `LieAlgebra.SpecialLinear.diagPart`, `LieAlgebra.SpecialLinear.offDiagPart`,
  `LieAlgebra.SpecialLinear.normalizer_eq_self_of_diagonalCartan_le`.
* `LieAlgebra.SpecialLinear.upperBlockParabolic`, `LieAlgebra.SpecialLinear.lowerBlockParabolic`,
  `LieAlgebra.SpecialLinear.seaweed`, `LieAlgebra.SpecialLinear.upperBorel`,
  `LieAlgebra.SpecialLinear.maxParabolic`, `LieAlgebra.SpecialLinear.firstMaxParabolic`.
* `LieAlgebra.SpecialLinear.kostantPrincipalDiag`,
  `LieAlgebra.SpecialLinear.firstMaxParabolicPrincipalDiag`,
  `LieAlgebra.SpecialLinear.firstMaxParabolicFunctional`,
  `LieAlgebra.SpecialLinear.bijective_kirillovForm_firstMaxParabolicFunctional`.
-/

@[expose] public section
namespace LieAlgebra.SpecialLinear
open Matrix Module
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isUnit_inv_mul {R : Type*} [CommRing R] {a : R} (ha : IsUnit a) :
    ha.unit.inv * a = 1 := by have h := ha.unit.inv_val; rwa [ha.unit_spec] at h

private theorem mul_isUnit_inv {R : Type*} [CommRing R] {a : R} (ha : IsUnit a) :
    a * ha.unit.inv = 1 := by have h := ha.unit.val_inv; rwa [ha.unit_spec] at h

private theorem val_sum {n R ι : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (s : Finset ι) (f : ι → sl n R) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  change (sl n R).incl (∑ i ∈ s, f i) = _; simp only [map_sum, LieSubalgebra.coe_incl]

private theorem subsingleton_of_isEmpty {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [IsEmpty n] (f : LieSubalgebra R (sl n R)) : Subsingleton f :=
  ⟨fun _ _ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i ↦ isEmptyElim i⟩

private theorem card_filter_lt_fin {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ j.val < k).card = k := by
  suffices h : (Finset.univ.filter fun j : Fin m ↦ j.val < k).card = (Finset.range k).card by
    rwa [Finset.card_range] at h
  exact Finset.card_bij (fun j _ ↦ j.val)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)

/-! ### 1. Diagonal Cartan subalgebra, coordinates, and traceless diagonal units -/
section DiagonalCartan
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
variable (n R) in
/-- The diagonal Cartan subalgebra of `sl n R`, pulled back from `TauCeti.diagonalCartan`. -/
def diagonalCartan : LieSubalgebra R (sl n R) := (TauCeti.diagonalCartan R n).comap (sl n R).incl

variable (n R) in
/-- Definitional unfolding of `diagonalCartan`. -/
theorem diagonalCartan_def :
    diagonalCartan n R = (TauCeti.diagonalCartan R n).comap (sl n R).incl := rfl

/-- Membership in `diagonalCartan n R` is equivalent to `Matrix.IsDiag`. -/
@[simp] theorem mem_diagonalCartan_iff {X : sl n R} : X ∈ diagonalCartan n R ↔ X.val.IsDiag := by
  rw [diagonalCartan, LieSubalgebra.mem_comap, TauCeti.mem_diagonalCartan_iff_isDiag]; rfl

/-- Entrywise characterization of membership in `diagonalCartan n R`. -/
theorem mem_diagonalCartan_iff_apply {X : sl n R} :
    X ∈ diagonalCartan n R ↔ ∀ i j : n, i ≠ j → X.val i j = 0 :=
  mem_diagonalCartan_iff.trans ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩

/-- On `Fin (r + 1)`, `diagonalCartan` coincides with `TauCeti.specialLinearDiagonalCartan`. -/
theorem diagonalCartan_fin_succ_eq_specialLinearDiagonalCartan (r : ℕ) (A : Type*) [CommRing A] :
    diagonalCartan (Fin (r + 1)) A = TauCeti.specialLinearDiagonalCartan r A := by ext X; simp

/-- Two elements of `diagonalCartan n R` have vanishing Lie bracket in `sl n R`. -/
theorem lie_eq_zero_of_mem_diagonalCartan {X Y : sl n R}
    (hX : X ∈ diagonalCartan n R) (hY : Y ∈ diagonalCartan n R) : ⁅X, Y⁆ = 0 :=
  Subtype.ext <| TauCeti.lie_eq_zero_of_isDiag
    (mem_diagonalCartan_iff.mp hX) (mem_diagonalCartan_iff.mp hY)

/-- The diagonal Cartan subalgebra of `sl n R` is abelian. -/
instance instIsLieAbelianDiagonalCartan : IsLieAbelian (diagonalCartan n R) where
  trivial X Y := Subtype.ext <| lie_eq_zero_of_mem_diagonalCartan X.property Y.property

/-- Entrywise adjoint action of a diagonal element of `sl n R`. -/
theorem lie_apply_of_mem_diagonalCartan {X : sl n R} (hX : X ∈ diagonalCartan n R)
    (Y : sl n R) (a b : n) : ⁅X, Y⁆.val a b = (X.val a a - X.val b b) * Y.val a b :=
  TauCeti.lie_apply_of_mem_diagonalCartan
    (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (mem_diagonalCartan_iff.mp hX)) Y.val a b

/-- A diagonal element acts on `single i j hij c` by `X_{ii} - X_{jj}`. -/
theorem lie_single_of_mem_diagonalCartan {X : sl n R} (hX : X ∈ diagonalCartan n R)
    {i j : n} (hij : i ≠ j) (c : R) :
    ⁅X, single i j hij c⁆ = (X.val i i - X.val j j) • single i j hij c :=
  lie_single_of_isDiag (mem_diagonalCartan_iff.mp hX) hij c

/-- Entrywise formula for bracketing `X : sl n R` on the right by `single u v huv r`. -/
theorem lie_single_right_apply (X : sl n R) {u v : n} (huv : u ≠ v) (r : R) (a b : n) :
    ⁅X, single u v huv r⁆.val a b =
      (if v = b then X.val a u * r else 0) - (if u = a then r * X.val v b else 0) := by
  rw [sl_bracket, val_single, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]; congr 1
  · by_cases h : v = b <;> simp [Matrix.single_apply, h]
  · by_cases h : u = a <;> simp [Matrix.single_apply, h]

/-- Every coroot `singleSubSingle i j r` lies in `diagonalCartan n R`. -/
theorem singleSubSingle_mem_diagonalCartan (i j : n) (r : R) :
    singleSubSingle i j r ∈ diagonalCartan n R := by
  rw [mem_diagonalCartan_iff, val_singleSubSingle]
  exact TauCeti.mem_diagonalCartan_iff_isDiag.mp <| (TauCeti.diagonalCartan R n).sub_mem
    (TauCeti.single_self_mem_diagonalCartan i r) (TauCeti.single_self_mem_diagonalCartan j r)

/-- A nonzero off-diagonal root vector does not lie in `diagonalCartan n R`. -/
theorem single_not_mem_diagonalCartan {i j : n} (hij : i ≠ j) {r : R} (hr : r ≠ 0) :
    single i j hij r ∉ diagonalCartan n R := fun h ↦
  hr (by simpa [val_single] using mem_diagonalCartan_iff_apply.mp h i j hij)

/-- The diagonal part of `X : sl n R`, as an `R`-linear endomorphism. -/
def diagPart : sl n R →ₗ[R] sl n R where
  toFun X := ⟨Matrix.diagonal (Matrix.diag X.val), by
    rw [mem_sl_iff, Matrix.trace_diagonal]; exact mem_sl_iff.mp X.property⟩
  map_add' _ _ := Subtype.ext <| Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]
  map_smul' _ _ := Subtype.ext <| Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]

/-- Underlying matrix of `diagPart X`. -/
@[simp] theorem diagPart_val (X : sl n R) :
    (diagPart X).val = Matrix.diagonal (Matrix.diag X.val) := rfl

/-- `diagPart X` lies in `diagonalCartan n R`. -/
theorem diagPart_mem_diagonalCartan (X : sl n R) : diagPart X ∈ diagonalCartan n R :=
  mem_diagonalCartan_iff.mpr (Matrix.isDiag_diagonal _)

/-- The off-diagonal part `X - diagPart X` of `X : sl n R`, as an `R`-linear endomorphism. -/
def offDiagPart : sl n R →ₗ[R] sl n R := LinearMap.id - diagPart

/-- Identity `diagPart X + offDiagPart X = X`. -/
theorem diagPart_add_offDiagPart (X : sl n R) : diagPart X + offDiagPart X = X := by
  simp [offDiagPart]

/-- Diagonal entries of `offDiagPart X` vanish. -/
@[simp] theorem offDiagPart_apply_diag (X : sl n R) (i : n) : (offDiagPart X).val i i = 0 := by
  simp [offDiagPart]

/-- Off-diagonal entries of `offDiagPart X` agree with `X`. -/
@[simp] theorem offDiagPart_apply_of_ne (X : sl n R) {i j : n} (hij : i ≠ j) :
    (offDiagPart X).val i j = X.val i j := by simp [offDiagPart, Matrix.diagonal_apply_ne _ hij]

/-- `offDiagPart X` belongs to `TauCeti.specialLinearOffDiagonal n R`. -/
theorem offDiagPart_mem_specialLinearOffDiagonal (X : sl n R) :
    offDiagPart X ∈ TauCeti.specialLinearOffDiagonal n R :=
  (TauCeti.mem_specialLinearOffDiagonal_iff n R _).mpr (offDiagPart_apply_diag X)

/-- Expansion of `offDiagPart X` as a sum of off-diagonal matrix units `single`. -/
theorem offDiagPart_eq_sum_single (X : sl n R) :
    offDiagPart X = ∑ i : n, ∑ j : n, if h : i ≠ j then single i j h (X.val i j) else 0 := by
  apply Subtype.ext; ext a b; rw [val_sum]; simp_rw [val_sum]; simp only [Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab; rw [offDiagPart_apply_diag]; symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · exact ite_eq_right_iff.mpr fun ⟨hi, hj⟩ ↦ absurd (hi.trans hj.symm) h
    · rfl
  · rw [offDiagPart_apply_of_ne X hab]; symm
    rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with h <;> simp [val_single, hia]) (by simp),
      Finset.sum_eq_single b (fun j _ hjb ↦ by split_ifs with h <;> simp [val_single, hjb])
        (by simp)]; simp [hab, val_single]

/-- The coordinate linear functional `e_{ij}^* : sl n R →ₗ[R] R` sending `X` to `X.val i j`. -/
def entryDual (i j : n) : Dual R (sl n R) where
  toFun X := X.val i j; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation of `entryDual i j` on `X : sl n R`. -/
@[simp] theorem entryDual_apply (i j : n) (X : sl n R) : entryDual i j X = X.val i j := rfl

/-- Evaluation of `entryDual` on an off-diagonal root vector `single`. -/
theorem entryDual_single (i j a b : n) (hab : a ≠ b) (r : R) :
    entryDual i j (single a b hab r) = if a = i ∧ b = j then r else 0 := by
  simp [val_single, Matrix.single_apply]

/-- Evaluation of `entryDual` on `singleSubSingle`. -/
theorem entryDual_singleSubSingle (i j a b : n) (r : R) :
    entryDual i j (singleSubSingle a b r) =
      (if a = i ∧ a = j then r else 0) - (if b = i ∧ b = j then r else 0) := by
  simp [val_singleSubSingle, Matrix.single_apply]

/-- Off-diagonal coordinate functionals vanish on `diagonalCartan n R`. -/
theorem entryDual_eq_zero_of_mem_diagonalCartan {i j : n} (hij : i ≠ j)
    {X : sl n R} (hX : X ∈ diagonalCartan n R) : entryDual i j X = 0 :=
  mem_diagonalCartan_iff_apply.mp hX i j hij

/-- The sum of the diagonal coordinate functionals vanishes identically on `sl n R`. -/
theorem sum_entryDual_diag (X : sl n R) : ∑ i : n, entryDual i i X = 0 := mem_sl_iff.mp X.property

/-- Traceless diagonal unit `E_{ii} - (card n)⁻¹ • I_n` for `hu : IsUnit (Fintype.card n : R)`. -/
noncomputable def tracelessDiagUnit (hu : IsUnit (Fintype.card n : R)) (i : n) : sl n R :=
  ⟨Matrix.single i i (1 : R) - hu.unit.inv • (1 : Matrix n n R), by
    rw [mem_sl_iff, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_single_eq_same,
      Matrix.trace_one, smul_eq_mul, isUnit_inv_mul hu, sub_self]⟩

/-- Underlying matrix of `tracelessDiagUnit hu i`. -/
theorem tracelessDiagUnit_val (hu : IsUnit (Fintype.card n : R)) (i : n) :
    (tracelessDiagUnit hu i).val =
      Matrix.single i i (1 : R) - hu.unit.inv • (1 : Matrix n n R) := rfl

/-- Entrywise evaluation of `tracelessDiagUnit hu i`. -/
theorem tracelessDiagUnit_apply (hu : IsUnit (Fintype.card n : R)) (i a b : n) :
    (tracelessDiagUnit hu i).val a b =
      (if i = a ∧ i = b then (1 : R) else 0) - if a = b then hu.unit.inv else 0 := by
  by_cases h : a = b <;> simp [tracelessDiagUnit_val, Matrix.single_apply, h]

/-- Diagonal entry of `tracelessDiagUnit hu i`. -/
@[simp] theorem tracelessDiagUnit_apply_diag (hu : IsUnit (Fintype.card n : R)) (i a : n) :
    (tracelessDiagUnit hu i).val a a = (if i = a then (1 : R) else 0) - hu.unit.inv := by
  simp [tracelessDiagUnit_apply]

/-- Off-diagonal entries of `tracelessDiagUnit hu i` vanish. -/
@[simp] theorem tracelessDiagUnit_apply_of_ne (hu : IsUnit (Fintype.card n : R)) (i : n)
    {a b : n} (hab : a ≠ b) : (tracelessDiagUnit hu i).val a b = 0 := by
  rw [tracelessDiagUnit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hab, sub_zero,
    ite_eq_right_iff]; exact fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hab

/-- Every `tracelessDiagUnit hu i` lies in `diagonalCartan n R`. -/
theorem tracelessDiagUnit_mem_diagonalCartan (hu : IsUnit (Fintype.card n : R)) (i : n) :
    tracelessDiagUnit hu i ∈ diagonalCartan n R :=
  mem_diagonalCartan_iff_apply.mpr fun _ _ hab ↦ tracelessDiagUnit_apply_of_ne hu i hab

/-- The sum of all `tracelessDiagUnit hu i` is zero. -/
theorem sum_tracelessDiagUnit (hu : IsUnit (Fintype.card n : R)) :
    ∑ i : n, tracelessDiagUnit hu i = 0 := by
  apply Subtype.ext; ext a b; rw [val_sum, ZeroMemClass.coe_zero, Matrix.zero_apply,
    Matrix.sum_apply]; by_cases hab : a = b
  · subst hab; simp only [tracelessDiagUnit_apply_diag, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_isUnit_inv hu, sub_self]
  · exact Finset.sum_eq_zero fun i _ ↦ tracelessDiagUnit_apply_of_ne hu i hab

/-- The difference of two traceless diagonal units is `singleSubSingle i j 1`. -/
theorem tracelessDiagUnit_sub_tracelessDiagUnit (hu : IsUnit (Fintype.card n : R)) (i j : n) :
    tracelessDiagUnit hu i - tracelessDiagUnit hu j = singleSubSingle i j 1 := Subtype.ext <| by
  rw [Submodule.coe_sub, val_singleSubSingle, tracelessDiagUnit_val, tracelessDiagUnit_val]; abel

/-- Adjoint action of `tracelessDiagUnit hu i` on `single a b hab r`. -/
theorem lie_tracelessDiagUnit_single (hu : IsUnit (Fintype.card n : R)) (i : n)
    {a b : n} (hab : a ≠ b) (r : R) :
    ⁅tracelessDiagUnit hu i, single a b hab r⁆ =
      ((if i = a then (1 : R) else 0) - (if i = b then 1 else 0)) • single a b hab r := by
  rw [lie_single_of_mem_diagonalCartan (tracelessDiagUnit_mem_diagonalCartan hu i) hab r,
    tracelessDiagUnit_apply_diag, tracelessDiagUnit_apply_diag, sub_sub_sub_cancel_right]

private def entryPatternEquiv {P : n → n → Prop} [DecidableRel P] (hP : ∀ i, P i i)
    (f : LieSubalgebra R (sl n R))
    (hf : ∀ X : sl n R, X ∈ f ↔ ∀ i j : n, ¬ P i j → X.val i j = 0) (i₀ : n) :
    f ≃ₗ[R] ({p : n × n // p ≠ (i₀, i₀) ∧ P p.1 p.2} → R) where
  toFun X p := X.val.val p.val.1 p.val.2; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun g :=
    let diag (k : {k : n // k ≠ i₀}) : R :=
      g ⟨(k.val, k.val), fun h' ↦ k.property (congrArg Prod.fst h'), hP k.val⟩
    ⟨⟨Matrix.of fun i j ↦ if h : (i, j) = (i₀, i₀) then -∑ k : {k : n // k ≠ i₀}, diag k
        else if hp : P i j then g ⟨(i, j), h, hp⟩ else 0, by
      rw [mem_sl_iff]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]; simp only [↓reduceDIte]
      have hc : (∑ k : {k : n // k ≠ i₀}, if h : (k.val, k.val) = (i₀, i₀) then
          -∑ j : {j : n // j ≠ i₀}, diag j else if hp : P k.val k.val then
            g ⟨(k.val, k.val), h, hp⟩ else 0) = ∑ k : {k : n // k ≠ i₀}, diag k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [dite_eq_right fun h ↦ k.property (congrArg Prod.fst h), dite_eq_left (hP k.val)]
      rw [hc, neg_add_cancel]⟩,
    (hf _).mpr fun i j hij ↦ by
      simp only [Matrix.of_apply]
      have hne : (i, j) ≠ (i₀, i₀) := fun h ↦ by
        obtain ⟨hi, hj⟩ := Prod.mk.inj h; rw [hi, hj] at hij; exact hij (hP i₀)
      rw [dite_eq_right hne, dite_eq_right hij]⟩
  left_inv X := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]; split_ifs with h hp
    · obtain ⟨hi, hj⟩ := Prod.mk.inj h; rw [hi, hj]
      have htr : ∑ k : n, X.val.val k k = 0 := mem_sl_iff.mp X.val.property
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀] at htr; exact neg_eq_of_add_eq_zero_left htr
    · rfl
    · exact ((hf X.val).mp X.property i j hp).symm
  right_inv g := funext fun p ↦ by
    simp only [Matrix.of_apply]; rw [dite_eq_right p.property.1, dite_eq_left p.property.2]

private def diagonalCartanEquiv (i₀ : n) : diagonalCartan n R ≃ₗ[R] ({k : n // k ≠ i₀} → R) :=
  (entryPatternEquiv (P := Eq) (fun _ ↦ rfl) (diagonalCartan n R)
    (fun _ ↦ mem_diagonalCartan_iff_apply) i₀).trans (LinearEquiv.funCongrLeft R R
      ⟨fun k ↦ ⟨(k.val, k.val), fun h ↦ k.property (congrArg Prod.fst h), rfl⟩,
       fun p ↦ ⟨p.val.1, fun h ↦ p.property.1 (Prod.ext h (p.property.2.symm.trans h))⟩,
       fun _ ↦ rfl, fun p ↦ Subtype.ext (Prod.ext rfl p.property.2)⟩)

/-- `diagonalCartan n R` is a free `R`-module for every finite index type `n`. -/
instance instModuleFreeDiagonalCartan : Module.Free R (diagonalCartan n R) := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn; exact Module.Free.of_equiv (diagonalCartanEquiv (R := R) i₀).symm
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have := subsingleton_of_isEmpty (diagonalCartan n R); infer_instance

/-- `diagonalCartan n R` is a finite `R`-module for every finite index type `n`. -/
instance instModuleFiniteDiagonalCartan : Module.Finite R (diagonalCartan n R) := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn; exact Module.Finite.equiv (diagonalCartanEquiv (R := R) i₀).symm
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have := subsingleton_of_isEmpty (diagonalCartan n R); infer_instance

/-- Over any ring with `StrongRankCondition`, `finrank R (diagonalCartan n R) = card n - 1`. -/
theorem finrank_diagonalCartan [StrongRankCondition R] :
    Module.finrank R (diagonalCartan n R) = Fintype.card n - 1 := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn; rw [(diagonalCartanEquiv (R := R) i₀).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have := subsingleton_of_isEmpty (diagonalCartan n R)
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero]

/-- Untruncated rank formula `finrank R (diagonalCartan n R) + 1 = Fintype.card n`. -/
theorem finrank_diagonalCartan_add_one [StrongRankCondition R] [Nonempty n] :
    Module.finrank R (diagonalCartan n R) + 1 = Fintype.card n := by
  rw [finrank_diagonalCartan]; exact Nat.sub_add_cancel Fintype.card_pos
end DiagonalCartan

/-! ### 2. Weight projection, support closure, and saturation -/
section WeightAndNormalizer
private theorem exists_notMem_finset {n : Type*} [Fintype n] (s : Finset n)
    (hs : s.card < Fintype.card n) : ∃ k : n, k ∉ s := by
  have hlt : s.card < (Finset.univ : Finset n).card := by rwa [Finset.card_univ]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt; exact ⟨k, hk⟩
variable {n : Type*} [Fintype n] [DecidableEq n]

section RootWeights
variable {R : Type*} [CommRing R]
/-- The root weight `α_{ij} : diagonalCartan n R →ₗ[R] R` sending `H` to `H_{ii} - H_{jj}`. -/
def rootWeight (i j : n) : Dual R (diagonalCartan n R) where
  toFun H := H.val.val i i - H.val.val j j
  map_add' X Y := by
    change (X.val.val i i + Y.val.val i i) - (X.val.val j j + Y.val.val j j) = _; ring
  map_smul' c X := by
    change (c * X.val.val i i) - (c * X.val.val j j) = c * (X.val.val i i - X.val.val j j); ring

/-- Evaluation of `rootWeight i j` on a diagonal matrix. -/
@[simp] theorem rootWeight_apply (i j : n) (H : diagonalCartan n R) :
    rootWeight i j H = H.val.val i i - H.val.val j j := rfl

/-- Diagonal root weight `α_{ii}` vanishes. -/
@[simp] theorem rootWeight_self (i : n) : rootWeight (R := R) i i = 0 := by ext H; simp

/-- For distinct `i ≠ j`, `rootWeight i j ≠ 0` when `card n ≠ 2` or `(2 : R) ≠ 0`. -/
theorem rootWeight_ne_zero_of_ne [Nontrivial R]
    (hcard : Fintype.card n ≠ 2 ∨ (2 : R) ≠ 0) {i j : n} (hij : i ≠ j) :
    rootWeight (R := R) i j ≠ 0 := by
  intro heq
  have ev (u : n) := LinearMap.congr_fun heq
    ⟨singleSubSingle i u 1, singleSubSingle_mem_diagonalCartan i u 1⟩
  rcases hcard with hc | h2
  · have : 2 ≤ Fintype.card n := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
    obtain ⟨k, hk⟩ := exists_notMem_finset ({i, j} : Finset n)
      (lt_of_le_of_lt Finset.card_le_two (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h0 := ev k; simp only [rootWeight_apply, LinearMap.zero_apply, val_singleSubSingle,
      Matrix.sub_apply, Matrix.single_apply, hij, hk.1, hk.2, and_self, ↓reduceIte, sub_zero] at h0
    exact one_ne_zero h0
  · have h0 := ev j; simp only [rootWeight_apply, LinearMap.zero_apply, val_singleSubSingle,
      Matrix.sub_apply, Matrix.single_apply, hij, hij.symm, and_self, ↓reduceIte, sub_zero,
      zero_sub] at h0; exact h2 (by linear_combination h0)
end RootWeights

section FieldWeightProjection
variable {K : Type*} [Field K]
/-- Distinct off-diagonal root weights under `(2 : K) ≠ 0` and `card n ≠ 3 ∨ (3 : K) ≠ 0`. -/
theorem rootWeight_ne_of_ne (h2 : (2 : K) ≠ 0) (h3 : Fintype.card n ≠ 3 ∨ (3 : K) ≠ 0)
    {i j a b : n} (hij : i ≠ j) (hab : a ≠ b) (hne : (i, j) ≠ (a, b)) :
    rootWeight (R := K) i j ≠ rootWeight (R := K) a b := by
  intro heq
  let w (x : n) : K := (if x = i then 1 else 0) - (if x = j then 1 else 0) -
    ((if x = a then 1 else 0) - (if x = b then 1 else 0))
  have hw (u v : n) : w u = w v := by
    have h := LinearMap.congr_fun heq
      ⟨singleSubSingle u v 1, singleSubSingle_mem_diagonalCartan u v 1⟩
    simp only [rootWeight_apply, val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
      and_self] at h; dsimp only [w]; linear_combination h
  have htri (u v c : n) (h1 : u ≠ v) (h2' : u ≠ c) (h3' : v ≠ c) (hc : Fintype.card n ≠ 3) :
      ∃ k : n, k ≠ u ∧ k ≠ v ∧ k ≠ c := by
    have h3s : ({u, v, c} : Finset n).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h1, h2']),
        Finset.card_insert_of_notMem (by simp [h3']), Finset.card_singleton]
    have : 3 ≤ Fintype.card n := h3s ▸ Finset.card_le_univ _
    obtain ⟨k, hk⟩ := exists_notMem_finset {u, v, c} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, hk.1, hk.2.1, hk.2.2⟩
  by_cases hia : i = a
  · subst hia; have hjb : j ≠ b := fun h ↦ hne (Prod.ext rfl h)
    have h := hw j b; simp only [w, hij.symm, hab.symm, hjb, hjb.symm, ↓reduceIte, sub_zero,
      zero_sub, sub_self, neg_neg] at h; exact h2 (by linear_combination -h)
  · by_cases hjb : j = b
    · subst hjb; have h := hw i a; simp only [w, hij, hab, hia, Ne.symm hia, ↓reduceIte, sub_zero,
        zero_sub, sub_self] at h; exact h2 (by linear_combination h)
    · by_cases hib : i = b
      · subst hib; by_cases hja : j = a
        · subst hja; have h := hw i j; simp only [w, hij, hij.symm, ↓reduceIte, sub_zero,
            zero_sub] at h; exact mul_ne_zero h2 h2 (by linear_combination h)
        · rcases h3 with hc3 | h3nz
          · obtain ⟨k, hki, hkj, hka⟩ := htri i j a hij hia hja hc3
            have hk := hw k j; simp [w, hki, hkj, hka, hij.symm, hja] at hk
          · have h := hw i j; simp only [w, hij, hij.symm, hia, hja, ↓reduceIte, sub_zero,
              zero_sub] at h; exact h3nz (by linear_combination h)
      · by_cases hja : j = a
        · subst hja; rcases h3 with hc3 | h3nz
          · obtain ⟨k, hki, hkj, hkb⟩ := htri i j b hij hib hjb hc3
            have hk := hw i k; simp [w, hij, hib, hki, hkj, hkb] at hk
          · have h := hw i j; simp only [w, hij, hij.symm, hib, hjb, ↓reduceIte, sub_zero,
              zero_sub] at h; exact h3nz (by linear_combination h)
        · have h := hw i a; simp only [w, hij, hab, hia, Ne.symm hia, hib, Ne.symm hja,
            ↓reduceIte, sub_zero, zero_sub] at h; exact h2 (by linear_combination h)

/-- The `lam`-weight component of `X : sl n K` relative to `diagonalCartan n K`. -/
noncomputable def weightComponent (lam : Dual K (diagonalCartan n K)) (X : sl n K) : sl n K := by
  classical
  exact (if lam = 0 then diagPart X else 0) + ∑ i : n, ∑ j : n,
    if h : i ≠ j then if rootWeight (R := K) i j = lam then single i j h (X.val i j) else 0 else 0

/-- Every `weightComponent lam X` is a simultaneous eigenvector of `diagonalCartan n K`. -/
theorem lie_weightComponent (lam : Dual K (diagonalCartan n K))
    (H : diagonalCartan n K) (X : sl n K) :
    ⁅H.val, weightComponent lam X⁆ = lam H • weightComponent lam X := by
  classical
  rw [weightComponent, lie_add, smul_add]; congr 1
  · split_ifs with h0
    · subst h0; simp [lie_eq_zero_of_mem_diagonalCartan H.property (diagPart_mem_diagonalCartan X)]
    · simp
  · rw [lie_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij hwt
    · rw [lie_single_of_mem_diagonalCartan H.property hij, ← hwt, rootWeight_apply]
    all_goals simp

/-- `weightComponent lam` applied to `⁅H, X⁆` scales `weightComponent lam X` by `lam H`. -/
theorem weightComponent_lie_of_mem_diagonalCartan (lam : Dual K (diagonalCartan n K))
    (H : diagonalCartan n K) (X : sl n K) :
    weightComponent lam ⁅H.val, X⁆ = lam H • weightComponent lam X := by
  classical
  rw [weightComponent, weightComponent, smul_add]; congr 1
  · split_ifs with h0
    · subst h0; simp only [LinearMap.zero_apply, zero_smul]; apply Subtype.ext; ext a b
      by_cases hab : a = b
      · subst hab; rw [diagPart_val, Matrix.diagonal_apply_eq, Matrix.diag_apply,
          lie_apply_of_mem_diagonalCartan H.property]; simp
      · simp [Matrix.diagonal_apply_ne _ hab]
    · simp
  · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij hwt
    · rw [lie_apply_of_mem_diagonalCartan H.property, ← hwt, rootWeight_apply, ← smul_eq_mul,
      map_smul]
    all_goals simp

private noncomputable def allWeights : Finset (Dual K (diagonalCartan n K)) := by
  classical
  exact insert 0 (Finset.univ.biUnion fun i : n ↦
    Finset.univ.image fun j : n ↦ rootWeight (R := K) i j)

private theorem sum_weightComponent (X : sl n K) :
    ∑ lam ∈ allWeights (n := n) (K := K), weightComponent lam X = X := by
  classical
  have h0 : (0 : Dual K (diagonalCartan n K)) ∈ allWeights := Finset.mem_insert_self _ _
  have hr (i j : n) : rootWeight (R := K) i j ∈ allWeights := Finset.mem_insert_of_mem <|
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  refine Eq.trans ?_ (diagPart_add_offDiagPart X)
  simp_rw [weightComponent, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
  · rw [offDiagPart_eq_sum_single, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (hr i j) h]
    · simp

private theorem mem_of_sum_eigenvectors_mem
    {f : LieSubalgebra K (sl n K)} (hf : diagonalCartan n K ≤ f)
    (S : Finset (Dual K (diagonalCartan n K))) (v : Dual K (diagonalCartan n K) → sl n K)
    (hv : ∀ mu ∈ S, ∀ H : diagonalCartan n K, ⁅H.val, v mu⁆ = mu H • v mu)
    (hsum : ∑ mu ∈ S, v mu ∈ f) : ∀ lam ∈ S, v lam ∈ f := by
  classical
  induction S using Finset.induction_on generalizing v with
  | empty => intro _ h; exact absurd h (Finset.notMem_empty _)
  | insert mu₀ T hmu₀ ih =>
    intro lam hlam
    have hstep (H : diagonalCartan n K) : ∑ mu ∈ T, (mu H - mu₀ H) • v mu ∈ f := by
      have hsub := f.sub_mem (f.lie_mem (hf H.property) hsum) (f.smul_mem (mu₀ H) hsum)
      rwa [show ⁅H.val, ∑ mu ∈ insert mu₀ T, v mu⁆ - mu₀ H • ∑ mu ∈ insert mu₀ T, v mu =
          ∑ mu ∈ T, (mu H - mu₀ H) • v mu by
        rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hmu₀,
          hv mu₀ (Finset.mem_insert_self _ _) H, sub_self, zero_add]
        exact Finset.sum_congr rfl fun mu hm ↦ by
          rw [hv mu (Finset.mem_insert_of_mem hm) H, sub_smul]] at hsub
    have hT : ∀ mu ∈ T, v mu ∈ f := fun mu hmu ↦ by
      have ⟨H, hH⟩ : ∃ H : diagonalCartan n K, mu H ≠ mu₀ H := by
        by_contra hall; push Not at hall; exact hmu₀ (LinearMap.ext hall ▸ hmu)
      have hm := ih (fun nu ↦ (nu H - mu₀ H) • v nu) (fun nu hnu H' ↦ by
        rw [lie_smul, hv nu (Finset.mem_insert_of_mem hnu) H', smul_comm]) (hstep H) mu hmu
      simpa [inv_smul_smul₀ (sub_ne_zero.mpr hH)] using f.smul_mem (mu H - mu₀ H)⁻¹ hm
    rcases Finset.mem_insert.mp hlam with rfl | hlamT
    · rw [Finset.sum_insert hmu₀] at hsum; simpa using f.sub_mem hsum (f.sum_mem hT)
    · exact hT lam hlamT

/-- Weight projection: if `diagonalCartan n K ≤ f` and `X ∈ f`, then `weightComponent lam X ∈ f`. -/
theorem weightComponent_mem_of_diagonalCartan_le
    {f : LieSubalgebra K (sl n K)} (hf : diagonalCartan n K ≤ f)
    {X : sl n K} (hX : X ∈ f) (lam : Dual K (diagonalCartan n K)) :
    weightComponent lam X ∈ f := by
  classical
  by_cases hmem : lam ∈ allWeights (n := n) (K := K)
  · exact mem_of_sum_eigenvectors_mem hf allWeights (fun mu ↦ weightComponent mu X)
      (fun mu _ H ↦ lie_weightComponent mu H X) (by rwa [sum_weightComponent]) lam hmem
  · suffices weightComponent lam X = 0 by rw [this]; exact f.zero_mem
    have h0 : lam ≠ 0 := fun h ↦ hmem (h ▸ Finset.mem_insert_self _ _)
    rw [weightComponent, ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij hwt
    · exact absurd (hwt ▸ Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)) hmem
    all_goals rfl

/-- Saturation: under `card n ≠ 2 ∨ (2 : K) ≠ 0`, `diagonalCartan ≤ f → f.normalizer = f`. -/
theorem normalizer_eq_self_of_diagonalCartan_le
    (hcard : Fintype.card n ≠ 2 ∨ (2 : K) ≠ 0)
    {f : LieSubalgebra K (sl n K)} (hf : diagonalCartan n K ≤ f) : f.normalizer = f := by
  classical
  refine le_antisymm ?_ f.le_normalizer
  intro X hX; rw [← sum_weightComponent X]; refine f.sum_mem fun lam _ ↦ ?_
  by_cases h0 : lam = 0
  · subst h0
    have hwc : weightComponent 0 X = diagPart X := by
      rw [weightComponent, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine add_eq_left.mpr (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
      split_ifs with hij hwt
      · exact absurd hwt (rootWeight_ne_zero_of_ne hcard hij)
      all_goals rfl
    rw [hwc]; exact hf (diagPart_mem_diagonalCartan X)
  · have ⟨H, hH⟩ : ∃ H : diagonalCartan n K, lam H ≠ 0 := by
      by_contra hall; push Not at hall; exact h0 (LinearMap.ext hall)
    have hHX : ⁅H.val, X⁆ ∈ f := by
      have hm := (f.mem_normalizer_iff X).mp hX H.val (hf H.property)
      rw [← lie_skew] at hm; simpa using f.neg_mem hm
    have hwc := weightComponent_mem_of_diagonalCartan_le hf hHX lam
    rw [weightComponent_lie_of_mem_diagonalCartan] at hwc
    simpa [inv_smul_smul₀ hH] using f.smul_mem (lam H)⁻¹ hwc

/-- Root-support closure: for `2 ≠ 0`, `|n| ≠ 3 ∨ 3 ≠ 0`, `X ∈ f`, `X_{ij} ≠ 0` gives
`E_{ij} ∈ f`. -/
theorem single_mem_of_diagonalCartan_le (h2 : (2 : K) ≠ 0)
    (h3 : Fintype.card n ≠ 3 ∨ (3 : K) ≠ 0)
    {f : LieSubalgebra K (sl n K)} (hf : diagonalCartan n K ≤ f)
    {X : sl n K} (hX : X ∈ f) {i j : n} (hij : i ≠ j) (hval : X.val i j ≠ 0) :
    single i j hij (1 : K) ∈ f := by
  classical
  have hwc := weightComponent_mem_of_diagonalCartan_le hf hX (rootWeight (R := K) i j)
  have hne0 : rootWeight (R := K) i j ≠ 0 := rootWeight_ne_zero_of_ne (Or.inr h2) hij
  rw [show weightComponent (rootWeight (R := K) i j) X = single i j hij (X.val i j) by
    rw [weightComponent, ite_eq_right_iff.mpr fun h ↦ absurd h hne0, zero_add,
      Finset.sum_eq_single i (fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by
        split_ifs with hab hwt
        · exact absurd hwt.symm (rootWeight_ne_of_ne h2 h3 hij hab (by simp [hai.symm]))
        all_goals rfl) (by simp),
      Finset.sum_eq_single j (fun b _ hbj ↦ by
        split_ifs with hib hwt
        · exact absurd hwt.symm (rootWeight_ne_of_ne h2 h3 hij hib (by simp [hbj.symm]))
        all_goals rfl) (by simp)]; simp [hij]] at hwc
  have hsm := f.smul_mem (X.val i j)⁻¹ hwc
  rwa [← map_smul, smul_eq_mul, inv_mul_cancel₀ hval] at hsm

/-- Characterization of membership in a Cartan-containing Lie subalgebra by its root support. -/
theorem mem_iff_forall_single_mem_of_diagonalCartan_le (h2 : (2 : K) ≠ 0)
    (h3 : Fintype.card n ≠ 3 ∨ (3 : K) ≠ 0)
    {f : LieSubalgebra K (sl n K)} (hf : diagonalCartan n K ≤ f) (X : sl n K) :
    X ∈ f ↔ ∀ (i j : n) (hij : i ≠ j), X.val i j ≠ 0 → single i j hij (1 : K) ∈ f := by
  refine ⟨fun hX _ _ hij hv ↦ single_mem_of_diagonalCartan_le h2 h3 hf hX hij hv, fun hall ↦ ?_⟩
  rw [← diagPart_add_offDiagPart X]; refine f.add_mem (hf (diagPart_mem_diagonalCartan X)) ?_
  rw [offDiagPart_eq_sum_single]; refine f.sum_mem fun i _ ↦ f.sum_mem fun j _ ↦ ?_
  split_ifs with hij
  · by_cases hv : X.val i j = 0
    · simp [hv]
    · simpa [← map_smul] using f.smul_mem (X.val i j) (hall i j hij hv)
  · exact f.zero_mem
end FieldWeightProjection

section SharpnessCounterexamples
private def spanDiagWith {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (C : sl m R) (w : diagonalCartan m R → R)
    (hC : ∀ H : diagonalCartan m R, ⁅H.val, C⁆ = w H • C) : LieSubalgebra R (sl m R) where
  carrier := {X | ∃ (D : sl m R), D ∈ diagonalCartan m R ∧ ∃ c : R, X = D + c • C}
  zero_mem' := ⟨0, (diagonalCartan m R).zero_mem, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨D₁, h1, c₁, rfl⟩ ⟨D₂, h2, c₂, rfl⟩; exact ⟨D₁ + D₂,
    (diagonalCartan m R).add_mem h1 h2, c₁ + c₂, by rw [add_smul]; abel⟩
  smul_mem' := by rintro r _ ⟨D, hD, c, rfl⟩; exact ⟨r • D,
    (diagonalCartan m R).smul_mem r hD, r * c, by rw [smul_add, mul_smul]⟩
  lie_mem' := by
    rintro _ _ ⟨D₁, h1, c₁, rfl⟩ ⟨D₂, h2, c₂, rfl⟩
    refine ⟨0, (diagonalCartan m R).zero_mem, c₂ * w ⟨D₁, h1⟩ - c₁ * w ⟨D₂, h2⟩, ?_⟩
    have hCD : ⁅C, D₂⁆ = -(w ⟨D₂, h2⟩ • C) := by rw [← lie_skew, hC ⟨D₂, h2⟩]
    rw [add_lie, lie_add, lie_add, lie_eq_zero_of_mem_diagonalCartan h1 h2, lie_smul, smul_lie,
      lie_smul, smul_lie, lie_self, smul_zero, smul_zero, zero_add, add_zero, hC ⟨D₁, h1⟩, hCD,
      smul_neg, smul_smul, smul_smul, sub_smul, sub_eq_add_neg, zero_add]

private theorem spanDiagWith_single_not_mem {R : Type*} [CommRing R] [Nontrivial R]
    (C : sl (Fin 3) R) (w : diagonalCartan (Fin 3) R → R)
    (hC : ∀ H : diagonalCartan (Fin 3) R, ⁅H.val, C⁆ = w H • C)
    {a b : Fin 3} (hab : a ≠ b) (h01 : C.val 0 1 = 1) (hab1 : C.val a b = 1)
    (hne : (0, 1) ≠ (a, b)) :
    ∃ f : LieSubalgebra R (sl (Fin 3) R), diagonalCartan (Fin 3) R ≤ f ∧
      (∃ X ∈ f, X.val 0 1 ≠ 0) ∧ single (0 : Fin 3) 1 (by decide) (1 : R) ∉ f := by
  refine ⟨spanDiagWith C w hC, fun D hD ↦ ⟨D, hD, 0, by simp⟩,
    ⟨C, ⟨0, (diagonalCartan (Fin 3) R).zero_mem, 1, by simp⟩, by simp [h01]⟩, ?_⟩
  rintro ⟨D, hD, c, heq⟩
  have e1 : (1 : R) = c := by
    simpa [val_single, mem_diagonalCartan_iff_apply.mp hD 0 1 (by decide), h01] using
      congrArg (fun X : sl (Fin 3) R ↦ X.val 0 1) heq
  have e2 : (0 : R) = c := by
    have h' := congrArg (fun X : sl (Fin 3) R ↦ X.val a b) heq
    rw [show (single (0 : Fin 3) 1 (by decide) (1 : R)).val a b = 0 by
      rw [val_single, Matrix.single_apply, ite_eq_right_iff]
      exact fun ⟨h0, h1⟩ ↦ absurd (Prod.ext h0 h1) hne] at h'
    simpa [mem_diagonalCartan_iff_apply.mp hD a b hab, hab1] using h'
  exact one_ne_zero (e1.trans e2.symm)

/-- Sharpness: when `(2 : R) = 0`, `diagonalCartan (Fin 2) R` is central with normalizer `⊤`. -/
theorem normalizer_diagonalCartan_fin_two_of_two_eq_zero {R : Type*} [CommRing R]
    (h2 : (2 : R) = 0) : (diagonalCartan (Fin 2) R).normalizer = ⊤ := by
  refine eq_top_iff.mpr fun X _ ↦ (LieSubalgebra.mem_normalizer_iff _ _).mpr fun H hH ↦ ?_
  have htr : H.val 0 0 + H.val 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using mem_sl_iff.mp H.property
  have heq : H.val 0 0 = H.val 1 1 := by linear_combination -htr + H.val 0 0 * h2
  refine mem_diagonalCartan_iff_apply.mpr fun i j hij ↦ ?_
  rw [← lie_skew, NegMemClass.coe_neg, Matrix.neg_apply, lie_apply_of_mem_diagonalCartan hH]
  fin_cases i <;> fin_cases j <;> simp_all

/-- Sharpness for `2 ≠ 0`: if `(2 : R) = 0`, `sl (Fin 3) R` has a non-root-closed subalgebra. -/
theorem exists_subalgebra_not_root_closed_fin_three_of_two_eq_zero {R : Type*} [CommRing R]
    [Nontrivial R] (h2 : (2 : R) = 0) :
    ∃ f : LieSubalgebra R (sl (Fin 3) R), diagonalCartan (Fin 3) R ≤ f ∧
      (∃ X ∈ f, X.val 0 1 ≠ 0) ∧ single (0 : Fin 3) 1 (by decide) (1 : R) ∉ f := by
  let C : sl (Fin 3) R := single 0 1 (by decide) 1 + single 1 0 (by decide) 1
  refine spanDiagWith_single_not_mem C (fun H ↦ H.val.val 0 0 - H.val.val 1 1) (fun H ↦ ?_)
    (a := 1) (b := 0) (by decide) (by simp [C, val_single]) (by simp [C, val_single]) (by decide)
  have hneg : H.val.val 1 1 - H.val.val 0 0 = H.val.val 0 0 - H.val.val 1 1 := by
    linear_combination (H.val.val 1 1 - H.val.val 0 0) * h2
  rw [lie_add, lie_single_of_mem_diagonalCartan H.property,
    lie_single_of_mem_diagonalCartan H.property,
    hneg, smul_add]

/-- Sharpness for `3 ≠ 0`: if `(3 : R) = 0`, `sl (Fin 3) R` has a non-root-closed subalgebra. -/
theorem exists_subalgebra_not_root_closed_fin_three_of_three_eq_zero {R : Type*} [CommRing R]
    [Nontrivial R] (h3 : (3 : R) = 0) :
    ∃ f : LieSubalgebra R (sl (Fin 3) R), diagonalCartan (Fin 3) R ≤ f ∧
      (∃ X ∈ f, X.val 0 1 ≠ 0) ∧ single (0 : Fin 3) 1 (by decide) (1 : R) ∉ f := by
  let C : sl (Fin 3) R :=
    single 0 1 (by decide) 1 + single 1 2 (by decide) 1 + single 2 0 (by decide) 1
  refine spanDiagWith_single_not_mem C (fun H ↦ H.val.val 0 0 - H.val.val 1 1) (fun H ↦ ?_)
    (a := 1) (b := 2) (by decide) (by simp [C, val_single]) (by simp [C, val_single]) (by decide)
  have htr : H.val.val 0 0 + H.val.val 1 1 + H.val.val 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using mem_sl_iff.mp H.val.property
  have e1 : H.val.val 1 1 - H.val.val 2 2 = H.val.val 0 0 - H.val.val 1 1 := by
    linear_combination -htr + H.val.val 1 1 * h3
  have e2 : H.val.val 2 2 - H.val.val 0 0 = H.val.val 0 0 - H.val.val 1 1 := by
    linear_combination htr - H.val.val 0 0 * h3
  rw [lie_add, lie_add, lie_single_of_mem_diagonalCartan H.property,
    lie_single_of_mem_diagonalCartan H.property, lie_single_of_mem_diagonalCartan H.property, e1,
      e2,
    smul_add, smul_add]
end SharpnessCounterexamples
end WeightAndNormalizer

/-! ### 3. Standard parabolic, Borel, and seaweed (biparabolic) subalgebras -/
section ParabolicAndSeaweed
variable {n β β₁ β₂ : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- Upper block-parabolic subalgebra of `sl n A`: `X.val i j = 0` when `¬ block i ≤ block j`. -/
def upperBlockParabolic [Preorder β] (block : n → β) (A : Type*) [CommRing A] :
    LieSubalgebra A (sl n A) where
  carrier := {X | ∀ i j : n, ¬ block i ≤ block j → X.val i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hX hY i j hij := by simp [hX i j hij, hY i j hij]
  smul_mem' _ _ hX i j hij := by simp [hX i j hij]
  lie_mem' {X Y} hX hY i j hij := by
    rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hm (U V : sl n A) (hU : ∀ a b, ¬ block a ≤ block b → U.val a b = 0)
        (hV : ∀ a b, ¬ block a ≤ block b → V.val a b = 0) :
        ∑ k : n, U.val i k * V.val k j = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : block i ≤ block k
      · simp [hV k j fun h ↦ hij (hik.trans h)]
      · simp [hU i k hik]
    rw [hm X Y hX hY, hm Y X hY hX, sub_self]

/-- Membership in `upperBlockParabolic block R`. -/
@[simp] theorem mem_upperBlockParabolic_iff [Preorder β] {block : n → β} {X : sl n R} :
    X ∈ upperBlockParabolic block R ↔ ∀ i j : n, ¬ block i ≤ block j → X.val i j = 0 := Iff.rfl

/-- `diagonalCartan n R` is contained in every `upperBlockParabolic block R`. -/
theorem diagonalCartan_le_upperBlockParabolic [Preorder β] (block : n → β) :
    diagonalCartan n R ≤ upperBlockParabolic block R :=
  fun _ hX i j hij ↦ mem_diagonalCartan_iff_apply.mp hX i j fun h ↦ hij (h ▸ le_rfl)

/-- Over a nontrivial ring, root-unit membership in `upperBlockParabolic block R`. -/
theorem single_mem_upperBlockParabolic_iff [Nontrivial R] [Preorder β] {block : n → β}
    {i j : n} (hij : i ≠ j) :
    single i j hij (1 : R) ∈ upperBlockParabolic block R ↔ block i ≤ block j := by
  rw [mem_upperBlockParabolic_iff]
  refine ⟨fun h ↦ by_contra fun hn ↦ ?_, fun hle a b hab ↦ ?_⟩
  · have h0 := h i j hn; rw [val_single, Matrix.single_apply_same] at h0; exact one_ne_zero h0
  · rw [val_single, Matrix.single_apply]
    exact ite_eq_right_iff.mpr fun ⟨hi, hj⟩ ↦ absurd (hi ▸ hj ▸ hle) hab

/-- Lower block-parabolic subalgebra of `sl n A`: `X.val i j = 0` when `¬ block j ≤ block i`. -/
def lowerBlockParabolic [Preorder β] (block : n → β) (A : Type*) [CommRing A] :
    LieSubalgebra A (sl n A) := upperBlockParabolic (OrderDual.toDual ∘ block) A

/-- Membership in `lowerBlockParabolic block R`. -/
@[simp] theorem mem_lowerBlockParabolic_iff [Preorder β] {block : n → β} {X : sl n R} :
    X ∈ lowerBlockParabolic block R ↔ ∀ i j : n, ¬ block j ≤ block i → X.val i j = 0 := Iff.rfl

/-- `diagonalCartan n R` is contained in every `lowerBlockParabolic block R`. -/
theorem diagonalCartan_le_lowerBlockParabolic [Preorder β] (block : n → β) :
    diagonalCartan n R ≤ lowerBlockParabolic block R :=
  diagonalCartan_le_upperBlockParabolic (OrderDual.toDual ∘ block)

/-- Over a nontrivial ring, root-unit membership in `lowerBlockParabolic block R`. -/
theorem single_mem_lowerBlockParabolic_iff [Nontrivial R] [Preorder β] {block : n → β}
    {i j : n} (hij : i ≠ j) :
    single i j hij (1 : R) ∈ lowerBlockParabolic block R ↔ block j ≤ block i :=
  single_mem_upperBlockParabolic_iff (block := OrderDual.toDual ∘ block) hij

/-- Seaweed (biparabolic) subalgebra `upperBlockParabolic b₁ A ⊓ lowerBlockParabolic b₂ A`. -/
def seaweed [Preorder β₁] [Preorder β₂] (b₁ : n → β₁) (b₂ : n → β₂) (A : Type*) [CommRing A] :
    LieSubalgebra A (sl n A) := upperBlockParabolic b₁ A ⊓ lowerBlockParabolic b₂ A

/-- Definitional unfolding of `seaweed`. -/
theorem seaweed_def [Preorder β₁] [Preorder β₂] (b₁ : n → β₁) (b₂ : n → β₂) :
    seaweed b₁ b₂ R = upperBlockParabolic b₁ R ⊓ lowerBlockParabolic b₂ R := rfl

/-- Membership in `seaweed b₁ b₂ R`. -/
@[simp] theorem mem_seaweed_iff [Preorder β₁] [Preorder β₂]
    {b₁ : n → β₁} {b₂ : n → β₂} {X : sl n R} :
    X ∈ seaweed b₁ b₂ R ↔ (∀ i j : n, ¬ b₁ i ≤ b₁ j → X.val i j = 0) ∧
      (∀ i j : n, ¬ b₂ j ≤ b₂ i → X.val i j = 0) := Iff.rfl

/-- `diagonalCartan n R` is contained in every seaweed subalgebra. -/
theorem diagonalCartan_le_seaweed [Preorder β₁] [Preorder β₂] (b₁ : n → β₁) (b₂ : n → β₂) :
    diagonalCartan n R ≤ seaweed b₁ b₂ R :=
  le_inf (diagonalCartan_le_upperBlockParabolic b₁) (diagonalCartan_le_lowerBlockParabolic b₂)

/-- Root-unit membership in `seaweed b₁ b₂ R`. -/
theorem single_mem_seaweed_iff [Nontrivial R] [Preorder β₁] [Preorder β₂]
    {b₁ : n → β₁} {b₂ : n → β₂} {i j : n} (hij : i ≠ j) :
    single i j hij (1 : R) ∈ seaweed b₁ b₂ R ↔ b₁ i ≤ b₁ j ∧ b₂ j ≤ b₂ i := by
  rw [seaweed, LieSubalgebra.mem_inf, single_mem_upperBlockParabolic_iff hij,
    single_mem_lowerBlockParabolic_iff hij]

/-- Every seaweed subalgebra over a field `K` with `card n ≠ 2 ∨ (2 : K) ≠ 0` is saturated. -/
theorem seaweed_normalizer_eq_self {K : Type*} [Field K] [Preorder β₁] [Preorder β₂]
    (hcard : Fintype.card n ≠ 2 ∨ (2 : K) ≠ 0) (b₁ : n → β₁) (b₂ : n → β₂) :
    (seaweed b₁ b₂ K).normalizer = seaweed b₁ b₂ K :=
  normalizer_eq_self_of_diagonalCartan_le hcard (diagonalCartan_le_seaweed b₁ b₂)
end ParabolicAndSeaweed

section FinParabolic
variable {β : Type*} {R : Type*} [CommRing R]
/-- Standard upper Borel subalgebra of `sl (Fin m) A` (`X.val i j = 0` for `j < i`). -/
def upperBorel (m : ℕ) (A : Type*) [CommRing A] : LieSubalgebra A (sl (Fin m) A) :=
  upperBlockParabolic (id : Fin m → Fin m) A

/-- Membership in `upperBorel m R`: strictly lower-triangular entries vanish. -/
@[simp] theorem mem_upperBorel_iff {m : ℕ} {X : sl (Fin m) R} :
    X ∈ upperBorel m R ↔ ∀ i j : Fin m, j < i → X.val i j = 0 := by
  simp only [upperBorel, mem_upperBlockParabolic_iff, id_eq, not_le]

/-- `diagonalCartan (Fin m) R` is contained in `upperBorel m R`. -/
theorem diagonalCartan_le_upperBorel (m : ℕ) : diagonalCartan (Fin m) R ≤ upperBorel m R :=
  diagonalCartan_le_upperBlockParabolic _

/-- For any monotone `block : Fin m → β`, `upperBorel m R ≤ upperBlockParabolic block R`. -/
theorem upperBorel_le_upperBlockParabolic {m : ℕ} [Preorder β] {block : Fin m → β}
    (hmono : Monotone block) : upperBorel m R ≤ upperBlockParabolic block R := fun _ hX i j hij ↦
  mem_upperBorel_iff.mp hX i j (by_contra fun hle ↦ hij (hmono (not_lt.mp hle)))

/-- Over a nontrivial ring, `single i j hij 1 ∈ upperBorel m R ↔ i < j`. -/
theorem single_mem_upperBorel_iff [Nontrivial R] {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    single i j hij (1 : R) ∈ upperBorel m R ↔ i < j := by
  rw [upperBorel, single_mem_upperBlockParabolic_iff hij, id_eq, id_eq, lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨h, hij⟩, fun h ↦ h.1⟩

/-- Standard lower Borel subalgebra of `sl (Fin m) A` (`X.val i j = 0` for `i < j`). -/
def lowerBorel (m : ℕ) (A : Type*) [CommRing A] : LieSubalgebra A (sl (Fin m) A) :=
  lowerBlockParabolic (id : Fin m → Fin m) A

/-- Membership in `lowerBorel m R`: strictly upper-triangular entries vanish. -/
@[simp] theorem mem_lowerBorel_iff {m : ℕ} {X : sl (Fin m) R} :
    X ∈ lowerBorel m R ↔ ∀ i j : Fin m, i < j → X.val i j = 0 := by
  simp only [lowerBorel, mem_lowerBlockParabolic_iff, id_eq, not_le]

/-- `diagonalCartan (Fin m) R` is contained in `lowerBorel m R`. -/
theorem diagonalCartan_le_lowerBorel (m : ℕ) : diagonalCartan (Fin m) R ≤ lowerBorel m R :=
  diagonalCartan_le_lowerBlockParabolic _

/-- For any monotone `block : Fin m → β`, `lowerBorel m R ≤ lowerBlockParabolic block R`. -/
theorem lowerBorel_le_lowerBlockParabolic {m : ℕ} [Preorder β] {block : Fin m → β}
    (hmono : Monotone block) : lowerBorel m R ≤ lowerBlockParabolic block R := fun _ hX i j hij ↦
  mem_lowerBorel_iff.mp hX i j (by_contra fun hle ↦ hij (hmono (not_lt.mp hle)))

/-- The intersection of `upperBorel m R` and `lowerBorel m R` is `diagonalCartan (Fin m) R`. -/
theorem upperBorel_inf_lowerBorel (m : ℕ) :
    upperBorel m R ⊓ lowerBorel m R = diagonalCartan (Fin m) R := by
  refine le_antisymm ?_ (le_inf (diagonalCartan_le_upperBorel m) (diagonalCartan_le_lowerBorel m))
  intro X ⟨hu, hl⟩; rw [mem_diagonalCartan_iff_apply]; intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact mem_lowerBorel_iff.mp hl i j hlt
  · exact mem_upperBorel_iff.mp hu i j hgt

/-- Maximal parabolic subalgebra `maxParabolic m k A`: vanishes on `k ≤ i` and `j < k`. -/
def maxParabolic (m k : ℕ) (A : Type*) [CommRing A] : LieSubalgebra A (sl (Fin m) A) :=
  upperBlockParabolic (fun i : Fin m ↦ if i.val < k then (0 : ℕ) else 1) A

/-- Membership in `maxParabolic m k R`. -/
@[simp] theorem mem_maxParabolic_iff {m k : ℕ} {X : sl (Fin m) R} :
    X ∈ maxParabolic m k R ↔ ∀ i j : Fin m, k ≤ i.val → j.val < k → X.val i j = 0 := by
  simp only [maxParabolic, mem_upperBlockParabolic_iff, not_le]
  refine ⟨fun h i j hi hj ↦ h i j (by simp [hj, not_lt.mpr hi]), fun h i j hlt ↦ ?_⟩
  split_ifs at hlt with hj hi <;> (try omega); exact h i j (not_lt.mp hi) hj

/-- `diagonalCartan (Fin m) R` is contained in `maxParabolic m k R`. -/
theorem diagonalCartan_le_maxParabolic (m k : ℕ) :
    diagonalCartan (Fin m) R ≤ maxParabolic m k R := diagonalCartan_le_upperBlockParabolic _

/-- `upperBorel m R` is contained in `maxParabolic m k R`. -/
theorem upperBorel_le_maxParabolic (m k : ℕ) : upperBorel m R ≤ maxParabolic m k R :=
  upperBorel_le_upperBlockParabolic fun i j hij ↦ by have := Fin.le_def.mp hij; split_ifs <;> omega

/-- Over a nontrivial ring, root-unit membership in `maxParabolic m k R`. -/
theorem single_mem_maxParabolic_iff [Nontrivial R] {m k : ℕ} {i j : Fin m}
    (hij : i ≠ j) : single i j hij (1 : R) ∈ maxParabolic m k R ↔ i.val < k ∨ k ≤ j.val := by
  rw [maxParabolic, single_mem_upperBlockParabolic_iff hij]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [hi, hj]; omega

private def maxParabolicEquiv (m k : ℕ) (hm : 0 < m) :
    maxParabolic m k R ≃ₗ[R]
      ({p : Fin m × Fin m // p ≠ (⟨0, hm⟩, ⟨0, hm⟩) ∧ (p.1.val < k ∨ k ≤ p.2.val)} → R) :=
  entryPatternEquiv (P := fun i j : Fin m ↦ i.val < k ∨ k ≤ j.val)
    (fun i ↦ lt_or_ge i.val k) (maxParabolic m k R) (fun _ ↦ by
      rw [mem_maxParabolic_iff]; exact ⟨fun h i j hn ↦ by push Not at hn; exact h i j hn.1 hn.2,
        fun h i j hi hj ↦ h i j (by omega)⟩) ⟨0, hm⟩

/-- `maxParabolic m k R` is a free `R`-module. -/
instance instModuleFreeMaxParabolic (m k : ℕ) : Module.Free R (maxParabolic m k R) := by
  cases m with
  | zero => have := subsingleton_of_isEmpty (maxParabolic 0 k R); infer_instance
  | succ d =>
    exact Module.Free.of_equiv (maxParabolicEquiv (R := R) (d + 1) k (Nat.succ_pos d)).symm

/-- `maxParabolic m k R` is a finite `R`-module. -/
instance instModuleFiniteMaxParabolic (m k : ℕ) : Module.Finite R (maxParabolic m k R) := by
  cases m with
  | zero => have := subsingleton_of_isEmpty (maxParabolic 0 k R); infer_instance
  | succ d =>
    exact Module.Finite.equiv (maxParabolicEquiv (R := R) (d + 1) k (Nat.succ_pos d)).symm

/-- Untruncated rank (`0 < m`, `k ≤ m`): `finrank (maxParabolic m k R) + k * (m - k) + 1 = m * m`.
-/
theorem finrank_maxParabolic_add [StrongRankCondition R] {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    Module.finrank R (maxParabolic m k R) + k * (m - k) + 1 = m * m := by
  let i₀ : Fin m := ⟨0, hm⟩
  rw [(maxParabolicEquiv (R := R) m k hm).finrank_eq, Module.finrank_fintype_fun_eq_card]
  let bad : Finset (Fin m × Fin m) := (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val) ×ˢ
    (Finset.univ.filter fun j : Fin m ↦ j.val < k)
  have h1 := card_filter_lt_fin hk
  have h2 : (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val).card = m - k := by
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m ↦ i.val < k)
    rw [show (Finset.univ.filter fun i : Fin m ↦ ¬ i.val < k) =
      Finset.univ.filter fun i : Fin m ↦ k ≤ i.val by ext i; simp [not_lt], h1,
      Finset.card_univ, Fintype.card_fin] at hc; omega
  have hgood :
      Fintype.card {p : Fin m × Fin m // p ≠ (i₀, i₀) ∧ (p.1.val < k ∨ k ≤ p.2.val)} =
      ((Finset.univ : Finset (Fin m × Fin m)) \ insert (i₀, i₀) bad).card := by
    rw [Fintype.card_subtype]; congr 1; ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_product, bad, not_or, not_and, not_lt]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun hi ↦ h.resolve_left (by omega)⟩,
      fun ⟨hne, h⟩ ↦ ⟨hne, if hi : i.val < k then Or.inl hi else Or.inr (h (by omega))⟩⟩
  have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert (i₀, i₀) bad))
  rw [Finset.card_insert_of_notMem (by simp [bad, i₀]), Finset.card_product, h1, h2, mul_comm,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsub; rw [hgood]; omega

/-- First maximal parabolic subalgebra `maxParabolic m 1 A` of `sl (Fin m) A`. -/
def firstMaxParabolic (m : ℕ) (A : Type*) [CommRing A] : LieSubalgebra A (sl (Fin m) A) :=
  maxParabolic m 1 A

/-- Definitional unfolding of `firstMaxParabolic`. -/
theorem firstMaxParabolic_def (m : ℕ) : firstMaxParabolic m R = maxParabolic m 1 R := rfl

/-- Membership in `firstMaxParabolic m R`. -/
@[simp] theorem mem_firstMaxParabolic_iff {m : ℕ} {X : sl (Fin m) R} :
    X ∈ firstMaxParabolic m R ↔ ∀ i j : Fin m, 0 < i.val → j.val = 0 → X.val i j = 0 := by
  rw [firstMaxParabolic, mem_maxParabolic_iff]
  exact ⟨fun h i j hi hj ↦ h i j hi (by omega), fun h i j hi hj ↦ h i j (by omega) (by omega)⟩

/-- `diagonalCartan (Fin m) R` is contained in `firstMaxParabolic m R`. -/
theorem diagonalCartan_le_firstMaxParabolic (m : ℕ) :
    diagonalCartan (Fin m) R ≤ firstMaxParabolic m R := diagonalCartan_le_maxParabolic m 1

/-- `upperBorel m R` is contained in `firstMaxParabolic m R`. -/
theorem upperBorel_le_firstMaxParabolic (m : ℕ) :
    upperBorel m R ≤ firstMaxParabolic m R := upperBorel_le_maxParabolic m 1

/-- Over a nontrivial ring, `single i j hij 1 ∈ firstMaxParabolic m R ↔ j.val ≠ 0`. -/
theorem single_mem_firstMaxParabolic_iff [Nontrivial R] {m : ℕ} {i j : Fin m}
    (hij : i ≠ j) : single i j hij (1 : R) ∈ firstMaxParabolic m R ↔ j.val ≠ 0 := by
  rw [firstMaxParabolic, single_mem_maxParabolic_iff hij]
  refine ⟨fun h ↦ h.elim (fun hi hj0 ↦ hij (Fin.ext (by omega))) (by omega),
    fun hj0 ↦ Or.inr (Nat.one_le_iff_ne_zero.mpr hj0)⟩

/-- In `sl (Fin 2) R`, `firstMaxParabolic 2 R` coincides with `upperBorel 2 R`. -/
theorem firstMaxParabolic_two_eq_upperBorel : firstMaxParabolic 2 R = upperBorel 2 R := by
  refine le_antisymm ?_ (upperBorel_le_firstMaxParabolic 2)
  intro X hX; rw [mem_upperBorel_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide) | exact mem_firstMaxParabolic_iff.mp hX 1 0 (by decide) rfl

/-- `firstMaxParabolic m R` is a free `R`-module. -/
instance instModuleFreeFirstMaxParabolic (m : ℕ) : Module.Free R (firstMaxParabolic m R) :=
  instModuleFreeMaxParabolic m 1

/-- `firstMaxParabolic m R` is a finite `R`-module. -/
instance instModuleFiniteFirstMaxParabolic (m : ℕ) : Module.Finite R (firstMaxParabolic m R) :=
  instModuleFiniteMaxParabolic m 1

/-- Exact rank: `finrank R (firstMaxParabolic m R) = m * (m - 1)` for all `m : ℕ`. -/
theorem finrank_firstMaxParabolic [StrongRankCondition R] (m : ℕ) :
    Module.finrank R (firstMaxParabolic m R) = m * (m - 1) := by
  cases m with
  | zero =>
    have := subsingleton_of_isEmpty (firstMaxParabolic 0 R)
    exact Module.finrank_zero_of_subsingleton
  | succ d =>
    have h := finrank_maxParabolic_add (R := R) (m := d + 1) (k := 1) (Nat.succ_pos d) (by omega)
    simp only [one_mul, Nat.add_sub_cancel] at h
    change Module.finrank R (maxParabolic (d + 1) 1 R) = (d + 1) * d; nlinarith
end FinParabolic

/-! ### 4. Kostant principal element and the first maximal parabolic theorem -/
section KostantAndFirstMaxParabolic
variable {R : Type*} [CommRing R]

private theorem sum_kostant_int (m : ℕ) : ∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i.val : ℤ)) = 0 := by
  have hp : ∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i.val : ℤ)) =
      ∑ i : Fin m, -((m : ℤ) - 1 - 2 * (i.val : ℤ)) :=
    Fintype.sum_equiv (Equiv.ofBijective Fin.rev Fin.rev_bijective) _ _ fun i ↦ by
      simp only [Equiv.ofBijective_apply, Fin.val_rev]; have := i.isLt; omega
  rw [Finset.sum_neg_distrib] at hp; omega

/-- Kostant's principal diagonal element in `sl (Fin m) A` with diagonal entries `m - 1 - 2i`. -/
def kostantPrincipalDiag (m : ℕ) (A : Type*) [CommRing A] : sl (Fin m) A :=
  ⟨Matrix.diagonal fun i : Fin m ↦ (((m : ℤ) - 1 - 2 * (i.val : ℤ)) : A), by
    rw [mem_sl_iff, Matrix.trace_diagonal]
    have hcast : (∑ i : Fin m, (((m : ℤ) - 1 - 2 * (i.val : ℤ)) : A)) =
        (((∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i.val : ℤ))) : ℤ) : A) := by
      simp only [Int.cast_sum, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_mul,
        Int.cast_ofNat]
    rw [hcast, sum_kostant_int, Int.cast_zero]⟩

/-- Underlying matrix of `kostantPrincipalDiag m R`. -/
theorem kostantPrincipalDiag_val (m : ℕ) : (kostantPrincipalDiag m R).val =
    Matrix.diagonal fun i : Fin m ↦ (((m : ℤ) - 1 - 2 * (i.val : ℤ)) : R) := rfl

/-- Diagonal entry of `kostantPrincipalDiag m R`. -/
@[simp] theorem kostantPrincipalDiag_apply_diag (m : ℕ) (i : Fin m) :
    (kostantPrincipalDiag m R).val i i = (m : R) - 1 - 2 * (i.val : R) := by
  simp [kostantPrincipalDiag_val]

/-- Off-diagonal entries of `kostantPrincipalDiag m R` vanish. -/
@[simp] theorem kostantPrincipalDiag_apply_of_ne (m : ℕ) {i j : Fin m} (hij : i ≠ j) :
    (kostantPrincipalDiag m R).val i j = 0 := by
  simp [kostantPrincipalDiag_val, Matrix.diagonal_apply_ne _ hij]

/-- `kostantPrincipalDiag m R` lies in `diagonalCartan (Fin m) R`. -/
theorem kostantPrincipalDiag_mem_diagonalCartan (m : ℕ) :
    kostantPrincipalDiag m R ∈ diagonalCartan (Fin m) R :=
  mem_diagonalCartan_iff.mpr (Matrix.isDiag_diagonal _)

/-- Adjoint action of `kostantPrincipalDiag m R` on `single i j hij r`. -/
theorem lie_kostantPrincipalDiag_single (m : ℕ) {i j : Fin m} (hij : i ≠ j) (r : R) :
    ⁅kostantPrincipalDiag m R, single i j hij r⁆ =
      (2 * ((j.val : R) - (i.val : R))) • single i j hij r := by
  rw [lie_single_of_mem_diagonalCartan (kostantPrincipalDiag_mem_diagonalCartan m) hij r]
  congr 1; simp only [kostantPrincipalDiag_apply_diag]; ring

/-- Canonical principal element of `firstMaxParabolic m R` for `IsUnit (m : R)` (even char `2`). -/
noncomputable def firstMaxParabolicPrincipalDiag (m : ℕ) (hm : IsUnit (m : R)) :
    firstMaxParabolic m R :=
  ⟨⟨Matrix.diagonal fun i : Fin m ↦
      hm.unit.inv * ((m * (m - 1) / 2 : ℕ) : R) - (i.val : R), by
    have htri : ∑ i : Fin m, i.val = m * (m - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) m]; exact Finset.sum_range_id m
    rw [mem_sl_iff, Matrix.trace_diagonal, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_isUnit_inv hm,
      one_mul, ← Nat.cast_sum, htri, sub_self]⟩,
    diagonalCartan_le_firstMaxParabolic m (mem_diagonalCartan_iff.mpr (Matrix.isDiag_diagonal _))⟩

/-- Diagonal entry of `firstMaxParabolicPrincipalDiag m hm`. -/
@[simp] theorem firstMaxParabolicPrincipalDiag_apply_diag (m : ℕ) (hm : IsUnit (m : R))
    (i : Fin m) : (firstMaxParabolicPrincipalDiag m hm).val.val i i =
      hm.unit.inv * ((m * (m - 1) / 2 : ℕ) : R) - (i.val : R) := by
  simp [firstMaxParabolicPrincipalDiag]

/-- Off-diagonal entries of `firstMaxParabolicPrincipalDiag m hm` vanish. -/
@[simp] theorem firstMaxParabolicPrincipalDiag_apply_of_ne (m : ℕ) (hm : IsUnit (m : R))
    {i j : Fin m} (hij : i ≠ j) : (firstMaxParabolicPrincipalDiag m hm).val.val i j = 0 := by
  simp [firstMaxParabolicPrincipalDiag, Matrix.diagonal_apply_ne _ hij]

/-- `firstMaxParabolicPrincipalDiag m hm` lies in `diagonalCartan (Fin m) R`. -/
theorem firstMaxParabolicPrincipalDiag_mem_diagonalCartan (m : ℕ) (hm : IsUnit (m : R)) :
    (firstMaxParabolicPrincipalDiag m hm : sl (Fin m) R) ∈ diagonalCartan (Fin m) R :=
  mem_diagonalCartan_iff.mpr (Matrix.isDiag_diagonal _)

/-- Diagonal differences of `firstMaxParabolicPrincipalDiag m hm` equal `j - i`. -/
theorem firstMaxParabolicPrincipalDiag_val_sub_diag (m : ℕ) (hm : IsUnit (m : R)) (i j : Fin m) :
    (firstMaxParabolicPrincipalDiag m hm).val.val i i -
      (firstMaxParabolicPrincipalDiag m hm).val.val j j = (j.val : R) - (i.val : R) := by
  simp only [firstMaxParabolicPrincipalDiag_apply_diag]; ring

/-- If `IsUnit (2 : R)`, `firstMaxParabolicPrincipalDiag m hm = 2⁻¹ • kostantPrincipalDiag m R`. -/
theorem firstMaxParabolicPrincipalDiag_eq_half_kostantPrincipalDiag (m : ℕ)
    (hm : IsUnit (m : R)) (h2 : IsUnit (2 : R)) :
    (firstMaxParabolicPrincipalDiag m hm : sl (Fin m) R) =
      h2.unit.inv • kostantPrincipalDiag m R := by
  apply Subtype.ext; ext i j; by_cases hij : i = j
  · subst hij; rw [firstMaxParabolicPrincipalDiag_apply_diag, SetLike.val_smul, Matrix.smul_apply,
      smul_eq_mul, kostantPrincipalDiag_apply_diag]
    have h2_cast : (2 : R) * ((m * (m - 1) / 2 : ℕ) : R) = (m : R) * ((m : R) - 1) := by
      have htri : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
      cases m with
      | zero => simp
      | succ d => have h' := congrArg (Nat.cast : ℕ → R) htri; push_cast at h'; simpa using h'
    linear_combination h2.unit.inv * hm.unit.inv * h2_cast -
      (hm.unit.inv * ((m * (m - 1) / 2 : ℕ) : R) - (i.val : R)) * isUnit_inv_mul h2 +
      h2.unit.inv * ((m : R) - 1) * isUnit_inv_mul hm
  · simp [hij]

/-- Adjoint action of `firstMaxParabolicPrincipalDiag m hm` on `single i j hij r`. -/
theorem lie_firstMaxParabolicPrincipalDiag_single (m : ℕ) (hm : IsUnit (m : R))
    {i j : Fin m} (hij : i ≠ j) (r : R) :
    ⁅(firstMaxParabolicPrincipalDiag m hm : sl (Fin m) R), single i j hij r⁆ =
      ((j.val : R) - (i.val : R)) • single i j hij r := by
  rw [lie_single_of_mem_diagonalCartan (firstMaxParabolicPrincipalDiag_mem_diagonalCartan m hm)
    hij r, firstMaxParabolicPrincipalDiag_val_sub_diag]

/-- The superdiagonal functional `∑ k : Fin (m - 1), e_{k, k+1}^*` on `sl (Fin m) A`. -/
def superdiagFunctional (m : ℕ) (A : Type*) [CommRing A] : Dual A (sl (Fin m) A) :=
  ∑ k : Fin (m - 1), entryDual ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩

/-- Evaluation of `superdiagFunctional m R` on `X : sl (Fin m) R`. -/
@[simp] theorem superdiagFunctional_apply (m : ℕ) (X : sl (Fin m) R) :
    superdiagFunctional m R X =
      ∑ k : Fin (m - 1), X.val ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by
  simp [superdiagFunctional]

/-- Restriction of `superdiagFunctional m A` to `firstMaxParabolic m A`. -/
def firstMaxParabolicFunctional (m : ℕ) (A : Type*) [CommRing A] :
    Dual A (firstMaxParabolic m A) :=
  (superdiagFunctional m A).comp (firstMaxParabolic m A).incl.toLinearMap

/-- Evaluation of `firstMaxParabolicFunctional m R` on `X : firstMaxParabolic m R`. -/
@[simp] theorem firstMaxParabolicFunctional_apply (m : ℕ) (X : firstMaxParabolic m R) :
    firstMaxParabolicFunctional m R X =
      ∑ k : Fin (m - 1), X.val.val ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by
  simp [firstMaxParabolicFunctional]

/-- Principal equation `F ⁅h, X⁆ = F X` for `h = firstMaxParabolicPrincipalDiag m hm`. -/
theorem firstMaxParabolicFunctional_lie_principalDiag (m : ℕ) (hm : IsUnit (m : R))
    (X : firstMaxParabolic m R) :
    firstMaxParabolicFunctional m R ⁅firstMaxParabolicPrincipalDiag m hm, X⁆ =
      firstMaxParabolicFunctional m R X := by
  simp only [firstMaxParabolicFunctional_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ⁅(firstMaxParabolicPrincipalDiag m hm : sl (Fin m) R), X.val⁆.val _ _ = _
  rw [lie_apply_of_mem_diagonalCartan (firstMaxParabolicPrincipalDiag_mem_diagonalCartan m hm),
    firstMaxParabolicPrincipalDiag_val_sub_diag]; push_cast; ring

private theorem superdiagFunctional_succ_lie_single_one (d : ℕ) (X : sl (Fin (d + 1)) R)
    {u v : Fin (d + 1)} (huv : u ≠ v) :
    superdiagFunctional (d + 1) R ⁅X, single u v huv (1 : R)⁆ =
      (∑ k : Fin d, if v = k.succ then X.val k.castSucc u else 0) -
        (∑ k : Fin d, if u = k.castSucc then X.val v k.succ else 0) := by
  rw [superdiagFunctional_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    change ⁅X, single u v huv (1 : R)⁆.val k.castSucc k.succ = _
    simpa only [mul_one, one_mul] using lie_single_right_apply X huv (1 : R) k.castSucc k.succ

private theorem firstMaxParabolicFunctional_ker_zero_succ (d : ℕ)
    (hm : IsUnit ((d + 1 : ℕ) : R)) (X : firstMaxParabolic (d + 1) R)
    (hX : ∀ Y : firstMaxParabolic (d + 1) R,
      firstMaxParabolicFunctional (d + 1) R ⁅X, Y⁆ = 0) : X = 0 := by
  have h_super (i₀ : Fin d) : X.val.val i₀.castSucc i₀.succ = 0 := by
    let D : sl (Fin (d + 1)) R := ⟨Matrix.diagonal fun j : Fin (d + 1) ↦
      (if j.val < i₀.val + 1 then (1 : R) else 0) - ((i₀.val + 1 : ℕ) : R) * hm.unit.inv, by
      rw [mem_sl_iff, Matrix.trace_diagonal, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole,
        card_filter_lt_fin (by omega : i₀.val + 1 ≤ d + 1)]
      linear_combination -(((i₀.val + 1 : ℕ) : R) * mul_isUnit_inv hm)⟩
    have hD : D ∈ diagonalCartan (Fin (d + 1)) R :=
      mem_diagonalCartan_iff.mpr (Matrix.isDiag_diagonal _)
    have h0 : ∑ k : Fin d, ⁅D, X.val⁆.val k.castSucc k.succ = 0 := by
      have hXD := hX ⟨D, diagonalCartan_le_firstMaxParabolic (d + 1) hD⟩
      change superdiagFunctional (d + 1) R ⁅X.val, D⁆ = 0 at hXD
      rw [← lie_skew, map_neg, neg_eq_zero, superdiagFunctional_apply] at hXD; exact hXD
    have hc (k : Fin d) : ⁅D, X.val⁆.val k.castSucc k.succ =
        if k = i₀ then X.val.val k.castSucc k.succ else 0 := by
      rw [lie_apply_of_mem_diagonalCartan hD]
      have hd : D.val k.castSucc k.castSucc - D.val k.succ k.succ =
          if k = i₀ then (1 : R) else 0 := by
        simp only [D, Matrix.diagonal_apply_eq, sub_sub_sub_cancel_right, Fin.val_castSucc,
          Fin.val_succ]
        rcases lt_trichotomy k.val i₀.val with h | h | h
        · have hne : k ≠ i₀ := fun e ↦ by subst e; omega
          simp [hne, show k.val < i₀.val + 1 by omega, show k.val + 1 < i₀.val + 1 by omega]
        · simp [Fin.ext h]
        · have hne : k ≠ i₀ := fun e ↦ by subst e; omega
          simp [hne, show ¬ k.val < i₀.val + 1 by omega, show ¬ k.val + 1 < i₀.val + 1 by omega]
      rw [hd]; split_ifs <;> simp
    simpa [hc] using h0
  have hsingle {u : Fin (d + 1)} (i₀ : Fin d) (hne : u ≠ i₀.succ) :
      (∑ k : Fin d, if i₀.succ = k.succ then X.val.val k.castSucc u else 0) -
        (∑ k : Fin d, if u = k.castSucc then X.val.val i₀.succ k.succ else 0) = 0 := by
    have hmem : single u i₀.succ hne (1 : R) ∈ firstMaxParabolic (d + 1) R :=
      mem_firstMaxParabolic_iff.mpr fun a b _ hb ↦ by
        rw [val_single, Matrix.single_apply]; exact ite_eq_right_iff.mpr fun ⟨_, h0⟩ ↦ by
          have := congrArg Fin.val h0; simp [hb] at this
    have hxy := hX ⟨single u i₀.succ hne 1, hmem⟩
    change superdiagFunctional (d + 1) R ⁅X.val, single u i₀.succ hne 1⁆ = 0 at hxy
    rwa [superdiagFunctional_succ_lie_single_one] at hxy
  have h_shift (i₀ j₀ : Fin d) (hne : j₀.castSucc ≠ i₀.succ) :
      X.val.val i₀.castSucc j₀.castSucc = X.val.val i₀.succ j₀.succ := by
    simpa only [Fin.succ_inj, Fin.castSucc_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_eq_zero] using hsingle i₀ hne
  have h_last (i₀ : Fin d) : X.val.val i₀.castSucc (Fin.last d) = 0 := by
    by_cases hl : Fin.last d = i₀.succ
    · rw [hl]; exact h_super i₀
    · have hno : ∀ k : Fin d, Fin.last d ≠ k.castSucc := fun k ↦ (Fin.castSucc_ne_last k).symm
      simpa only [Fin.succ_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hno,
        Finset.sum_const_zero, sub_zero] using hsingle i₀ hl
  have hsn (a b : ℕ) (ha : a + 1 < d + 1) (hb : b + 1 < d + 1) (hne : b ≠ a + 1) :
      X.val.val ⟨a, by omega⟩ ⟨b, by omega⟩ = X.val.val ⟨a + 1, ha⟩ ⟨b + 1, hb⟩ :=
    h_shift ⟨a, by omega⟩ ⟨b, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
  have h_up : ∀ (k a b : ℕ) (ha : a < d + 1) (hb : b < d + 1),
      a < b → d - b = k → X.val.val ⟨a, ha⟩ ⟨b, hb⟩ = 0 := fun k ↦ by
    induction k with
    | zero =>
      intro a b ha hb hab hdb; rw [show (⟨b, hb⟩ : Fin (d + 1)) = Fin.last d from
        Fin.ext (by dsimp [Fin.last]; omega)]; exact h_last ⟨a, by omega⟩
    | succ k ih =>
      intro a b ha hb hab hdb; by_cases hba : b = a + 1
      · subst hba; exact h_super ⟨a, by omega⟩
      · rw [hsn a b (by omega) (by omega) hba]
        exact ih (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)
  have h_lo : ∀ (b a : ℕ) (ha : a < d + 1) (hb : b < d + 1),
      b < a → X.val.val ⟨a, ha⟩ ⟨b, hb⟩ = 0 := fun b ↦ by
    induction b with
    | zero =>
      intro a ha hb hba
      exact mem_firstMaxParabolic_iff.mp X.property ⟨a, ha⟩ ⟨0, hb⟩ hba rfl
    | succ b ih =>
      intro a ha hb hba; cases a with
      | zero => omega
      | succ a => rw [← hsn a b ha hb (by omega)]; exact ih a (by omega) (by omega) (by omega)
  have h_dg : ∀ (a : ℕ) (ha : a < d + 1), X.val.val ⟨a, ha⟩ ⟨a, ha⟩ = X.val.val 0 0 := fun a ↦ by
    induction a with
    | zero => intro _; rfl
    | succ a ih => intro ha; rw [← hsn a a ha ha (by omega)]; exact ih (by omega)
  have h_d0 : X.val.val 0 0 = 0 := by
    have htr : ∑ i : Fin (d + 1), X.val.val i i = 0 := mem_sl_iff.mp X.val.property
    have hall : ∀ i : Fin (d + 1), X.val.val i i = X.val.val 0 0 := fun i ↦ h_dg i.val i.isLt
    simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
    linear_combination hm.unit.inv * htr - X.val.val 0 0 * isUnit_inv_mul hm
  apply Subtype.ext; apply Subtype.ext; ext i j
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact h_up (d - j.val) i.val j.val i.isLt j.isLt hij rfl
  · have hij' : i = j := Fin.ext hij; subst hij'; exact (h_dg i.val i.isLt).trans h_d0
  · exact h_lo j.val i.val i.isLt j.isLt hij

/-- Kirillov kernel of `firstMaxParabolicFunctional m R` is `⊥` when `m = 0 ∨ IsUnit (m : R)`. -/
theorem ker_kirillovForm_firstMaxParabolicFunctional (m : ℕ) (hm : m = 0 ∨ IsUnit (m : R)) :
    LinearMap.ker (firstMaxParabolicFunctional m R).kirillovForm = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro X hX; rw [LinearMap.mem_ker] at hX
  cases m with
  | zero => exact Subtype.ext <| Subtype.ext <| Matrix.ext fun i ↦ Fin.elim0 i
  | succ d =>
    rcases hm with h0 | hu
    · exact absurd h0 (Nat.succ_ne_zero d)
    · exact firstMaxParabolicFunctional_ker_zero_succ d hu X fun Y ↦ by
        simpa [Module.Dual.kirillovForm_apply] using LinearMap.congr_fun hX Y

/-- Injectivity of `(firstMaxParabolicFunctional m R).kirillovForm` for `m = 0 ∨ IsUnit (m : R)`. -/
theorem injective_kirillovForm_firstMaxParabolicFunctional (m : ℕ) (hm : m = 0 ∨ IsUnit (m : R)) :
    Function.Injective (firstMaxParabolicFunctional m R).kirillovForm :=
  LinearMap.ker_eq_bot.mp (ker_kirillovForm_firstMaxParabolicFunctional m hm)

/-- Frobenius theorem: for a field `K` with `m = 0 ∨ (m : K) ≠ 0`,
`firstMaxParabolic m K` is Frobenius. -/
theorem bijective_kirillovForm_firstMaxParabolicFunctional {K : Type*} [Field K] (m : ℕ)
    (hm : m = 0 ∨ (m : K) ≠ 0) :
    Function.Bijective (firstMaxParabolicFunctional m K).kirillovForm := by
  have hinj := injective_kirillovForm_firstMaxParabolicFunctional m
    (hm.imp id isUnit_iff_ne_zero.mpr)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩

/-- Uniqueness: `firstMaxParabolicPrincipalDiag m hm` is the unique `h` with `F ⁅h, X⁆ = F X`. -/
theorem eq_firstMaxParabolicPrincipalDiag_of_forall_lie_eq (m : ℕ) (hm : IsUnit (m : R))
    {h : firstMaxParabolic m R} (hh : ∀ X : firstMaxParabolic m R,
      firstMaxParabolicFunctional m R ⁅h, X⁆ = firstMaxParabolicFunctional m R X) :
    h = firstMaxParabolicPrincipalDiag m hm := by
  apply injective_kirillovForm_firstMaxParabolicFunctional m (Or.inr hm)
  ext X; simp only [Module.Dual.kirillovForm_apply]
  rw [hh X, firstMaxParabolicFunctional_lie_principalDiag m hm X]

/-- Eigenvalue bounds: every root vector in `firstMaxParabolic m R` has `j - i ∈ [2 - m, m - 1]`. -/
theorem single_eigenvalue_bounds_firstMaxParabolic [Nontrivial R] {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (hmem : single i j hij (1 : R) ∈ firstMaxParabolic m R) :
    2 - (m : ℤ) ≤ (j.val : ℤ) - (i.val : ℤ) ∧ (j.val : ℤ) - (i.val : ℤ) ≤ (m : ℤ) - 1 := by
  have hj0 : j.val ≠ 0 := (single_mem_firstMaxParabolic_iff hij).mp hmem
  have := i.isLt; have := j.isLt; omega

/-- Spectrum completeness: every nonzero `lam ∈ [2 - m, m - 1]` is a root eigenvalue on `p₁`. -/
theorem exists_single_mem_firstMaxParabolic_with_eigenvalue [Nontrivial R] {m : ℕ}
    {lam : ℤ} (hlow : 2 - (m : ℤ) ≤ lam) (hhigh : lam ≤ (m : ℤ) - 1) (hne : lam ≠ 0) :
    ∃ (i j : Fin m) (hij : i ≠ j),
      single i j hij (1 : R) ∈ firstMaxParabolic m R ∧ (j.val : ℤ) - (i.val : ℤ) = lam := by
  by_cases hpos : 0 < lam
  · refine ⟨⟨0, by omega⟩, ⟨lam.toNat, by omega⟩, fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega,
      (single_mem_firstMaxParabolic_iff _).mpr (by dsimp; omega), by dsimp; omega⟩
  · refine ⟨⟨(1 - lam).toNat, by omega⟩, ⟨1, by omega⟩, fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega,
      (single_mem_firstMaxParabolic_iff _).mpr (by dsimp; omega), by dsimp; omega⟩

/-! ### 5. Positive and negative witnesses -/
/-- Positive witness (`m = 2`): if `(2 : K) ≠ 0`, `firstMaxParabolic 2 K` is Frobenius. -/
theorem bijective_kirillovForm_firstMaxParabolicFunctional_two {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) : Function.Bijective (firstMaxParabolicFunctional 2 K).kirillovForm :=
  bijective_kirillovForm_firstMaxParabolicFunctional 2 (Or.inr (by simpa using h2))

/-- Positive witness (`m = 3`): if `(3 : K) ≠ 0` (`char = 2` allowed), `p₁` is Frobenius. -/
theorem bijective_kirillovForm_firstMaxParabolicFunctional_three {K : Type*} [Field K]
    (h3 : (3 : K) ≠ 0) : Function.Bijective (firstMaxParabolicFunctional 3 K).kirillovForm :=
  bijective_kirillovForm_firstMaxParabolicFunctional 3 (Or.inr (by simpa using h3))

/-- Dimension witness: `firstMaxParabolic 3 R` has rank `6`. -/
theorem finrank_firstMaxParabolic_three [StrongRankCondition R] :
    Module.finrank R (firstMaxParabolic 3 R) = 6 := by rw [finrank_firstMaxParabolic]

/-- Sharpness witness: if `2 ≤ m` and `(m : R) = 0`, `I_m` is central so no form is injective. -/
theorem not_injective_kirillovForm_firstMaxParabolic_of_cast_eq_zero [Nontrivial R]
    {m : ℕ} (hm2 : 2 ≤ m) (hcast : (m : R) = 0) (F : Dual R (firstMaxParabolic m R)) :
    ¬ Function.Injective F.kirillovForm := by
  intro hinj
  let Imem : firstMaxParabolic m R :=
    ⟨⟨1, by rw [mem_sl_iff, Matrix.trace_one, Fintype.card_fin, hcast]⟩,
      diagonalCartan_le_firstMaxParabolic m (mem_diagonalCartan_iff.mpr Matrix.isDiag_one)⟩
  have hI0 : Imem = 0 := hinj <| by
    rw [map_zero]; ext Y; simp only [Module.Dual.kirillovForm_apply, LinearMap.zero_apply]
    rw [show ⁅Imem, Y⁆ = 0 from Subtype.ext <| Subtype.ext <| by
      change (1 : Matrix (Fin m) (Fin m) R) * Y.val.val - Y.val.val * 1 = 0; simp, map_zero]
  have h00 : Imem.val.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by rw [hI0]; rfl
  simp [Imem] at h00

/-- Negative witness: over any nontrivial ring `R`, `sl (Fin 2) R` has no injective Kirillov form.
-/
theorem not_injective_kirillovForm_sl_fin_two [Nontrivial R] (F : Dual R (sl (Fin 2) R)) :
    ¬ Function.Injective F.kirillovForm := by
  intro hinj
  let H : sl (Fin 2) R := singleSubSingle 0 1 1
  let E : sl (Fin 2) R := single 0 1 (by decide) 1
  let G : sl (Fin 2) R := single 1 0 (by decide) 1
  have hdec (Y : sl (Fin 2) R) : Y = Y.val 0 0 • H + Y.val 0 1 • E + Y.val 1 0 • G := by
    have h11 : Y.val 1 1 = -Y.val 0 0 := eq_neg_of_add_eq_zero_right <| by
      simpa [Matrix.trace, Fin.sum_univ_two] using mem_sl_iff.mp Y.property
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [H, E, G, val_singleSubSingle, val_single, h11]
  have hskew (X Y : sl (Fin 2) R) : F ⁅X, Y⁆ = -F ⁅Y, X⁆ := by rw [← lie_skew, map_neg]
  let α : R := F ⁅H, E⁆; let β : R := F ⁅H, G⁆; let γ : R := F ⁅E, G⁆
  let v : sl (Fin 2) R := γ • H - β • E + α • G
  have hv0 : v = 0 := hinj <| by
    rw [map_zero]; ext Y; rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply, hdec Y]
    have h1 : F ⁅v, H⁆ = 0 := by
      simp only [v, add_lie, sub_lie, smul_lie, lie_self, smul_zero, zero_sub, map_add, map_neg,
        map_smul, smul_eq_mul, hskew E H, hskew G H]; dsimp only [α, β]; ring
    have h2 : F ⁅v, E⁆ = 0 := by
      simp only [v, add_lie, sub_lie, smul_lie, lie_self, smul_zero, sub_zero, map_add, map_smul,
        smul_eq_mul, hskew G E]; dsimp only [α, γ]; ring
    have h3 : F ⁅v, G⁆ = 0 := by
      simp only [v, add_lie, sub_lie, smul_lie, lie_self, smul_zero, add_zero, map_sub, map_smul,
        smul_eq_mul]; dsimp only [β, γ]; ring
    simp [lie_add, lie_smul, h1, h2, h3]
  have ev (a b : Fin 2) := congrArg (fun X : sl (Fin 2) R ↦ X.val a b) hv0
  have hβ : β = 0 := neg_eq_zero.mp <| by
    simpa [v, H, E, G, val_singleSubSingle, val_single] using ev 0 1
  have hα : α = 0 := by simpa [v, H, E, G, val_singleSubSingle, val_single] using ev 1 0
  have hH0 : H = 0 := hinj <| by
    rw [map_zero]; ext Y; rw [Module.Dual.kirillovForm_apply, LinearMap.zero_apply, hdec Y]
    simp [lie_add, lie_smul, show F ⁅H, E⁆ = 0 from hα, show F ⁅H, G⁆ = 0 from hβ]
  have hH00 := congrArg (fun X : sl (Fin 2) R ↦ X.val 0 0) hH0
  simp [H, val_singleSubSingle] at hH00

/-- Negative witness: over ANY field `K`, `sl (Fin 2) K` has no Frobenius functional. -/
theorem not_bijective_kirillovForm_sl_fin_two {K : Type*} [Field K]
    (F : Dual K (sl (Fin 2) K)) : ¬ Function.Bijective F.kirillovForm :=
  fun h ↦ not_injective_kirillovForm_sl_fin_two F h.1
end KostantAndFirstMaxParabolic
end LieAlgebra.SpecialLinear
