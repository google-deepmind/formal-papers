module

public import PaperLib.LinearAlgebra.Tensor.StrassenPreorder
public import PaperLib.LinearAlgebra.Tensor.TensorArray

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Order-`k` Tensor Semiring, Rank, Subrank, and Spectral Duality

For `k ≥ 1` and a nonzero-divisor commutative semiring `R`, the *`k`-th order tensor semiring*
`PaperLib.TensorSemiring k R` is the disjoint union of coordinate-permutation classes of nonzero
`k`-th order tensor arrays with a formal zero element `0`. Equipped with Kronecker direct sum `+`
(`⊕_K`), Kronecker product `*` (`⊗_K`), multiplicative unit `1 = [Id_k(1)]`, and restriction
preorder `≤` (`≼`), `TensorSemiring k R` is a preordered commutative semiring.

Over any field `F` and order `k ≥ 2` (`[Fact (2 ≤ k)]`), restriction is a `StrassenPreorder` on
`TensorSemiring k F`, yielding:

1. **Rank, subrank, asymptotic rank, and asymptotic subrank** (`tensorRank`, `tensorSubrank`,
   `asymptoticRank`, `asymptoticSubrank`), together with Fekete limit formulas for both asymptotic
   rank (`inf_{N ≥ 1} R(T^N)^(1/N)`) and asymptotic subrank (`sup_{N ≥ 1} Q(T^N)^(1/N)`).
2. **Strassen's spectral duality for tensors** (`asymptoticRank_eq_iSup_spectralPoint`,
   `isGreatest_spectralPoint_eval`, `asymptoticLe_iff_forall_spectralPoint_le`).

Polynomial degeneration (`⊴`), monomial weight degenerations, Bini coefficient extraction, and
rational interpolation specialization over `RatFunc F` are proved in
`PaperLib.LinearAlgebra.Tensor.TensorDegeneration`.

## Main definitions

- `PaperLib.TensorSemiring`: `k`-th order tensors modulo within-leg coordinate permutations, with
  formal `0`.
- `PaperLib.TensorSemiring.ofArray`, `diagTensor`, `flatteningRank`, `permuteLegs`, `mapRingHom`.
- `PaperLib.TensorSemiring.tensorRank`, `tensorSubrank`, `asymptoticRank`, `asymptoticSubrank`.

## Main results

- `PaperLib.TensorSemiring.instCommSemiring`, `instPreorder`, `instIsStrassenPreorder`.
- `PaperLib.TensorSemiring.permuteLegs_add`, `permuteLegs_mul`, `permuteLegs_mono`: semiring and
  order compatibility of leg permutations.
- `PaperLib.TensorSemiring.tendsto_asymptoticRank`, `tendsto_asymptoticSubrank`: Fekete limit
  convergence of `R(T^N)^(1/N)` and `Q(T^N)^(1/N)`.
- `PaperLib.TensorSemiring.isGreatest_spectralPoint_eval`,
  `asymptoticLe_iff_forall_spectralPoint_le`: Strassen's spectral duality on `TensorSemiring k F`.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
  doi:10.1515/crll.1988.384.102
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: Theory, applications, and extensions*, 2026.
* Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*,
  arXiv:2610.34273 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib

/-- Setoid of coordinate-permutation equivalence on nonzero `k`-th order tensor arrays. -/
@[expose] def nonzeroArrayPermSetoid (k : ℕ) (R : Type u) [CommSemiring R] :
    Setoid {A : TensorArray k R // A.IsNonzero} where
  r A B := A.val.CoordPermEquiv B.val
  iseqv := ⟨fun A ↦ TensorArray.CoordPermEquiv.refl A.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The *`k`-th order tensor semiring* `Tens_k(R)`: coordinate-permutation classes of nonzero
`k`-th order tensor arrays adjoined with a formal zero element (`none`). -/
@[expose] def TensorSemiring (k : ℕ) (R : Type u) [CommSemiring R] : Type u :=
  Option (Quotient (nonzeroArrayPermSetoid k R))

namespace TensorSemiring

private theorem ifPos {P : Prop} {_ : Decidable P} {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs; rfl

private theorem ifNeg {P : Prop} {_ : Decidable P} {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split_ifs; rfl

private theorem difPos {P : Prop} {_ : Decidable P} {α : Sort*} {a : P → α} {b : ¬ P → α}
    (h : P) : (if h' : P then a h' else b h') = a h := by
  split_ifs; rfl

private theorem difNeg {P : Prop} {_ : Decidable P} {α : Sort*} {a : P → α} {b : ¬ P → α}
    (h : ¬ P) : (if h' : P then a h' else b h') = b h := by
  split_ifs; rfl

section SemiringAndPreorder

variable {k : ℕ} {R : Type u} [CommSemiring R] [NoZeroDivisors R] [Nontrivial R]

instance instZero : Zero (TensorSemiring k R) := ⟨Option.none⟩

omit [NoZeroDivisors R] [Nontrivial R] in
/-- Project any `TensorArray k R` to `TensorSemiring k R`, sending zero arrays to `0`. -/
@[expose] noncomputable def ofArray (A : TensorArray k R) : TensorSemiring k R :=
  @dite _ A.IsNonzero (Classical.propDecidable _)
    (fun h ↦ (Option.some ⟦⟨A, h⟩⟧ : TensorSemiring k R))
    (fun _ ↦ (0 : TensorSemiring k R))

omit [NoZeroDivisors R] [Nontrivial R] in
theorem ofArray_eq_some {A : TensorArray k R} (h : A.IsNonzero) :
    ofArray A = Option.some (Quotient.mk (nonzeroArrayPermSetoid k R) ⟨A, h⟩) := by
  unfold ofArray
  exact difPos h

omit [NoZeroDivisors R] [Nontrivial R] in
theorem ofArray_eq_zero_of_not {A : TensorArray k R} (h : ¬ A.IsNonzero) :
    ofArray A = 0 := by
  unfold ofArray
  exact difNeg h

omit [NoZeroDivisors R] [Nontrivial R] in
@[simp]
theorem ofArray_eq_zero_iff {A : TensorArray k R} :
    ofArray A = 0 ↔ ¬ A.IsNonzero := by
  refine ⟨fun h0 hA ↦ ?_, ofArray_eq_zero_of_not⟩
  rw [ofArray_eq_some hA] at h0
  change Option.some (Quotient.mk (nonzeroArrayPermSetoid k R) ⟨A, hA⟩) = Option.none at h0
  cases h0

omit [NoZeroDivisors R] [Nontrivial R] in
theorem ofArray_ne_zero_iff {A : TensorArray k R} :
    ofArray A ≠ 0 ↔ A.IsNonzero := by
  rw [ne_eq, ofArray_eq_zero_iff, not_not]

omit [NoZeroDivisors R] [Nontrivial R] in
theorem ofArray_eq_of_coordPermEquiv {A B : TensorArray k R} (h : A.CoordPermEquiv B) :
    ofArray A = ofArray B := by
  by_cases hA : A.IsNonzero
  · have hB : B.IsNonzero := h.isNonzero_iff.mp hA
    rw [ofArray_eq_some hA, ofArray_eq_some hB]
    exact congrArg Option.some (Quotient.sound h)
  · have hB : ¬ B.IsNonzero := mt h.isNonzero_iff.mpr hA
    rw [ofArray_eq_zero_of_not hA, ofArray_eq_zero_of_not hB]

omit [NoZeroDivisors R] [Nontrivial R] in
theorem exists_rep_of_ne_zero {T : TensorSemiring k R} (hT : T ≠ 0) :
    ∃ A : TensorArray k R, A.IsNonzero ∧ ofArray A = T := by
  cases T with
  | none => exact absurd rfl hT
  | some q =>
    obtain ⟨⟨A, hA⟩, rfl⟩ := Quotient.exists_rep q
    exact ⟨A, hA, ofArray_eq_some hA⟩

omit [NoZeroDivisors R] [Nontrivial R] in
private noncomputable def toScalar0 : TensorSemiring 0 R → R
  | Option.none => 0
  | Option.some q =>
    Quotient.lift
      (fun A : {X : TensorArray 0 R // X.IsNonzero} ↦ A.val.entry (fun d ↦ d.elim0))
      (fun A B hAB ↦
        let ⟨_, hσ⟩ := (hAB : A.val.CoordPermEquiv B.val)
        (congrArg A.val.entry (funext fun d ↦ d.elim0)).trans (hσ (fun d ↦ d.elim0)).symm)
      q

omit [NoZeroDivisors R] [Nontrivial R] in
private noncomputable def ofScalar0 (r : R) : TensorSemiring 0 R :=
  ofArray ⟨Fin.elim0, fun d ↦ Fin.elim0 d, fun _ ↦ r⟩

omit [NoZeroDivisors R] [Nontrivial R] in
private theorem toScalar0_ofScalar0 (r : R) : toScalar0 (ofScalar0 r) = r := by
  dsimp [ofScalar0]
  by_cases hr : r = 0
  · subst hr
    have hnot : ¬ (TensorArray.mk (R := R) Fin.elim0 (fun d ↦ Fin.elim0 d)
        (fun _ ↦ 0)).IsNonzero := by rintro ⟨_, h⟩; exact h rfl
    rw [ofArray_eq_zero_of_not hnot]; rfl
  · have hnz : (TensorArray.mk (R := R) Fin.elim0 (fun d ↦ Fin.elim0 d)
        (fun _ ↦ r)).IsNonzero := ⟨fun d ↦ d.elim0, hr⟩
    rw [ofArray_eq_some hnz]; rfl

omit [NoZeroDivisors R] [Nontrivial R] in
private theorem ofScalar0_toScalar0 (X : TensorSemiring 0 R) : ofScalar0 (toScalar0 X) = X := by
  rcases X with _ | q
  · dsimp [toScalar0, ofScalar0]
    have hnot : ¬ (TensorArray.mk (R := R) Fin.elim0 (fun d ↦ Fin.elim0 d)
        (fun _ ↦ 0)).IsNonzero := by rintro ⟨_, h⟩; exact h rfl
    exact ofArray_eq_zero_of_not hnot
  · obtain ⟨⟨A, i₀, hi₀⟩, rfl⟩ := Quotient.exists_rep q
    dsimp [toScalar0, ofScalar0]
    have hi_eq : i₀ = fun d ↦ d.elim0 := Subsingleton.elim _ _
    have hnz : (TensorArray.mk (R := R) Fin.elim0 (fun d ↦ Fin.elim0 d)
        (fun _ ↦ A.entry (fun d ↦ d.elim0))).IsNonzero := ⟨fun d ↦ d.elim0, hi_eq ▸ hi₀⟩
    rw [ofArray_eq_some hnz]
    refine congrArg Option.some (Quotient.sound ⟨fun d ↦ Fin.elim0 d, fun j ↦ ?_⟩)
    exact congrArg A.entry (Subsingleton.elim _ _)

/-- Addition on `TensorSemiring k R`: Kronecker direct sum for `k ≥ 1`, scalar addition at `k = 0`.
-/
noncomputable def add :
    ∀ {k : ℕ}, TensorSemiring k R → TensorSemiring k R → TensorSemiring k R
  | 0, S, T => ofScalar0 (toScalar0 S + toScalar0 T)
  | _ + 1, Option.none, y => y
  | _ + 1, x, Option.none => x
  | _ + 1, Option.some qA, Option.some qB =>
    Option.some <| Quotient.lift₂
      (fun A B : {X : TensorArray _ R // X.IsNonzero} ↦
        Quotient.mk (nonzeroArrayPermSetoid _ R)
          ⟨A.val.kroneckerAdd B.val, TensorArray.kroneckerAdd_isNonzero_left A.property⟩)
      (fun _ _ _ _ hA hB ↦ Quotient.sound (TensorArray.kroneckerAdd_coordPermEquiv hA hB))
      qA qB

/-- Kronecker product `*` on `TensorSemiring k R`. -/
noncomputable def mul (S T : TensorSemiring k R) : TensorSemiring k R :=
  match S, T with
  | Option.none, _ => Option.none
  | _, Option.none => Option.none
  | Option.some qA, Option.some qB =>
    Option.some <| Quotient.lift₂
      (fun A B : {X : TensorArray k R // X.IsNonzero} ↦
        Quotient.mk (nonzeroArrayPermSetoid k R)
          ⟨A.val.kroneckerMul B.val, TensorArray.kroneckerMul_isNonzero A.property B.property⟩)
      (fun _ _ _ _ hA hB ↦ Quotient.sound (TensorArray.kroneckerMul_coordPermEquiv hA hB))
      qA qB

omit [Nontrivial R] in
private theorem toScalar0_mul (S T : TensorSemiring 0 R) :
    toScalar0 (mul S T) = toScalar0 S * toScalar0 T := by
  rcases S with _ | qA <;> rcases T with _ | qB
  · exact (zero_mul _).symm
  · exact (zero_mul _).symm
  · exact (mul_zero _).symm
  · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
    obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
    dsimp [mul, toScalar0]
    rw [TensorArray.kroneckerMul_entry]
    exact congrArg₂ (· * ·) (congrArg A.val.entry (Subsingleton.elim _ _))
      (congrArg B.val.entry (Subsingleton.elim _ _))

omit [NoZeroDivisors R] [Nontrivial R] in
/-- Diagonal tensor `Id_k(q)` in `TensorSemiring k R` (`Id_k(0) = 0`). -/
@[expose] noncomputable def diagTensor (k q : ℕ) : TensorSemiring k R :=
  if hq : 0 < q then ofArray (TensorArray.diagArray k q hq) else 0

omit [NoZeroDivisors R] [Nontrivial R] in
@[simp]
theorem diagTensor_zero : diagTensor (R := R) k 0 = 0 := by
  simp [diagTensor]

omit [NoZeroDivisors R] [Nontrivial R] in
theorem diagTensor_pos {q : ℕ} (hq : 0 < q) :
    diagTensor (R := R) k q = ofArray (TensorArray.diagArray k q hq) := by
  simp [diagTensor, hq]

omit [NoZeroDivisors R] in
private theorem diagArray_one_isNonzero (k : ℕ) :
    (TensorArray.diagArray (R := R) k 1 Nat.one_pos).IsNonzero := by
  rw [TensorArray.isNonzero_iff]
  dsimp only [TensorArray.diagArray_dims]
  exact ⟨fun _ ↦ ⟨0, Nat.one_pos⟩, by rw [TensorArray.diagArray_one_entry]; exact one_ne_zero⟩

noncomputable instance instOne : One (TensorSemiring k R) :=
  ⟨diagTensor k 1⟩

noncomputable instance instAdd : Add (TensorSemiring k R) := ⟨add⟩

noncomputable instance instMul : Mul (TensorSemiring k R) := ⟨mul⟩

omit [NoZeroDivisors R] [Nontrivial R] in
theorem some_add_some [NeZero k] (A B : {X : TensorArray k R // X.IsNonzero}) :
    @HAdd.hAdd (TensorSemiring k R) (TensorSemiring k R) (TensorSemiring k R) _
      (Option.some (Quotient.mk (nonzeroArrayPermSetoid k R) A))
      (Option.some (Quotient.mk (nonzeroArrayPermSetoid k R) B)) =
      Option.some (Quotient.mk (nonzeroArrayPermSetoid k R)
        ⟨A.val.kroneckerAdd B.val, TensorArray.kroneckerAdd_isNonzero_left A.property⟩) := by
  rcases k with _ | k'
  · exact absurd rfl (NeZero.ne 0)
  · rfl

omit [Nontrivial R] in
theorem some_mul_some (A B : {X : TensorArray k R // X.IsNonzero}) :
    @HMul.hMul (TensorSemiring k R) (TensorSemiring k R) (TensorSemiring k R) _
      (Option.some (Quotient.mk (nonzeroArrayPermSetoid k R) A))
      (Option.some (Quotient.mk (nonzeroArrayPermSetoid k R) B)) =
      Option.some (Quotient.mk (nonzeroArrayPermSetoid k R)
        ⟨A.val.kroneckerMul B.val, TensorArray.kroneckerMul_isNonzero A.property B.property⟩) := by
  rfl

omit [NoZeroDivisors R] [Nontrivial R] in
theorem ofArray_kroneckerAdd [NeZero k] {A B : TensorArray k R}
    (hA : A.IsNonzero) (hB : B.IsNonzero) :
    ofArray (A.kroneckerAdd B) = ofArray A + ofArray B := by
  have hAB : (A.kroneckerAdd B).IsNonzero := TensorArray.kroneckerAdd_isNonzero_left hA
  rw [ofArray_eq_some hAB, ofArray_eq_some hA, ofArray_eq_some hB, some_add_some]

omit [Nontrivial R] in
theorem ofArray_kroneckerMul (A B : TensorArray k R) :
    ofArray (A.kroneckerMul B) = ofArray A * ofArray B := by
  by_cases hA : A.IsNonzero <;> by_cases hB : B.IsNonzero
  · have hAB := TensorArray.kroneckerMul_isNonzero hA hB
    rw [ofArray_eq_some hAB, ofArray_eq_some hA, ofArray_eq_some hB, some_mul_some]
  · have hAB : ¬ (A.kroneckerMul B).IsNonzero := by
      rintro ⟨u, hu⟩; apply hB
      refine ⟨fun d ↦ (finProdFinEquiv.symm (u d)).2, fun hb0 ↦ hu ?_⟩
      exact (TensorArray.kroneckerMul_entry A B u).trans (by rw [hb0, mul_zero])
    rw [ofArray_eq_zero_of_not hAB, ofArray_eq_zero_of_not hB]
    rcases ofArray A with _ | qA <;> rfl
  · have hAB : ¬ (A.kroneckerMul B).IsNonzero := by
      rintro ⟨u, hu⟩; apply hA
      refine ⟨fun d ↦ (finProdFinEquiv.symm (u d)).1, fun ha0 ↦ hu ?_⟩
      exact (TensorArray.kroneckerMul_entry A B u).trans (by rw [ha0, zero_mul])
    rw [ofArray_eq_zero_of_not hAB, ofArray_eq_zero_of_not hA]
    rfl
  · have hAB : ¬ (A.kroneckerMul B).IsNonzero := by
      rintro ⟨u, hu⟩; apply hA
      refine ⟨fun d ↦ (finProdFinEquiv.symm (u d)).1, fun ha0 ↦ hu ?_⟩
      exact (TensorArray.kroneckerMul_entry A B u).trans (by rw [ha0, zero_mul])
    rw [ofArray_eq_zero_of_not hAB, ofArray_eq_zero_of_not hA]
    rfl

noncomputable instance instCommSemiring : CommSemiring (TensorSemiring k R) where
  add := (· + ·)
  add_assoc a b c := by
    rcases k with _ | k'
    · apply (Function.LeftInverse.injective ofScalar0_toScalar0)
      change toScalar0 (ofScalar0 (toScalar0 (ofScalar0 (toScalar0 a + toScalar0 b)) +
        toScalar0 c)) =
        toScalar0 (ofScalar0 (toScalar0 a + toScalar0 (ofScalar0 (toScalar0 b + toScalar0 c))))
      simp only [toScalar0_ofScalar0, add_assoc]
    · rcases a with _ | qA <;> rcases b with _ | qB <;> rcases c with _ | qC
      any_goals rfl
      obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
      obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
      obtain ⟨C, rfl⟩ := Quotient.exists_rep qC
      exact congrArg Option.some
        (Quotient.sound (TensorArray.kroneckerAdd_assoc_coordPermEquiv A.val B.val C.val))
  zero := 0
  zero_add a := by
    rcases k with _ | k'
    · change ofScalar0 (0 + toScalar0 a) = a
      rw [zero_add, ofScalar0_toScalar0]
    · cases a <;> rfl
  add_zero a := by
    rcases k with _ | k'
    · change ofScalar0 (toScalar0 a + 0) = a
      rw [add_zero, ofScalar0_toScalar0]
    · cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by
    rcases k with _ | k'
    · change ofScalar0 (toScalar0 a + toScalar0 b) = ofScalar0 (toScalar0 b + toScalar0 a)
      rw [add_comm]
    · rcases a with _ | qA <;> rcases b with _ | qB
      any_goals rfl
      obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
      obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
      exact congrArg Option.some
        (Quotient.sound (TensorArray.kroneckerAdd_comm_coordPermEquiv A.val B.val))
  mul := (· * ·)
  left_distrib a b c := by
    rcases k with _ | k'
    · apply (Function.LeftInverse.injective ofScalar0_toScalar0)
      change toScalar0 (mul a (ofScalar0 (toScalar0 b + toScalar0 c))) =
        toScalar0 (ofScalar0 (toScalar0 (mul a b) + toScalar0 (mul a c)))
      simp only [toScalar0_mul, toScalar0_ofScalar0, left_distrib]
    · rcases a with _ | qA <;> rcases b with _ | qB <;> rcases c with _ | qC
      any_goals rfl
      obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
      obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
      obtain ⟨C, rfl⟩ := Quotient.exists_rep qC
      exact congrArg Option.some
        (Quotient.sound (TensorArray.kroneckerMul_kroneckerAdd_distrib A.val B.val C.val))
  right_distrib a b c := by
    rcases k with _ | k'
    · apply (Function.LeftInverse.injective ofScalar0_toScalar0)
      change toScalar0 (mul (ofScalar0 (toScalar0 a + toScalar0 b)) c) =
        toScalar0 (ofScalar0 (toScalar0 (mul a c) + toScalar0 (mul b c)))
      simp only [toScalar0_mul, toScalar0_ofScalar0, right_distrib]
    · rcases a with _ | qA <;> rcases b with _ | qB <;> rcases c with _ | qC
      any_goals rfl
      obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
      obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
      obtain ⟨C, rfl⟩ := Quotient.exists_rep qC
      have h1 := TensorArray.kroneckerMul_comm_coordPermEquiv (A.val.kroneckerAdd B.val) C.val
      have h2 := TensorArray.kroneckerMul_kroneckerAdd_distrib C.val A.val B.val
      have h3 := TensorArray.kroneckerAdd_coordPermEquiv
        (TensorArray.kroneckerMul_comm_coordPermEquiv C.val A.val)
        (TensorArray.kroneckerMul_comm_coordPermEquiv C.val B.val)
      exact congrArg Option.some (Quotient.sound (h1.trans (h2.trans h3)))
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by
    rcases a with _ | qA <;> rcases b with _ | qB <;> rcases c with _ | qC
    any_goals rfl
    obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
    obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
    obtain ⟨C, rfl⟩ := Quotient.exists_rep qC
    exact congrArg Option.some
      (Quotient.sound (TensorArray.kroneckerMul_assoc_coordPermEquiv A.val B.val C.val))
  one := 1
  one_mul a := by
    rcases a with _ | qA
    · cases (1 : TensorSemiring k R) <;> rfl
    · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
      change mul (diagTensor k 1) (Option.some ⟦A⟧) = Option.some ⟦A⟧
      rw [diagTensor_pos Nat.one_pos, ofArray_eq_some (diagArray_one_isNonzero k)]
      exact congrArg Option.some
        (Quotient.sound (TensorArray.diagArray_one_kroneckerMul_coordPermEquiv A.val))
  mul_one a := by
    rcases a with _ | qA
    · cases (1 : TensorSemiring k R) <;> rfl
    · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
      change mul (Option.some ⟦A⟧) (diagTensor k 1) = Option.some ⟦A⟧
      rw [diagTensor_pos Nat.one_pos, ofArray_eq_some (diagArray_one_isNonzero k)]
      exact congrArg Option.some (Quotient.sound
        ((TensorArray.kroneckerMul_comm_coordPermEquiv A.val _).trans
          (TensorArray.diagArray_one_kroneckerMul_coordPermEquiv A.val)))
  mul_comm a b := by
    rcases a with _ | qA <;> rcases b with _ | qB
    any_goals rfl
    obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
    obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
    exact congrArg Option.some
      (Quotient.sound (TensorArray.kroneckerMul_comm_coordPermEquiv A.val B.val))

theorem natCast_eq_diagTensor [NeZero k] (q : ℕ) :
    (q : TensorSemiring k R) = diagTensor k q := by
  induction q with
  | zero => simp [diagTensor]
  | succ q ih =>
    rw [Nat.cast_succ, ih]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [diagTensor_zero, zero_add]; rfl
    · have h1 : (1 : TensorSemiring k R) = ofArray (TensorArray.diagArray k 1 Nat.one_pos) :=
        diagTensor_pos Nat.one_pos
      rw [h1, diagTensor_pos hq, diagTensor_pos (Nat.succ_pos q),
        ← ofArray_kroneckerAdd (TensorArray.diagArray_isNonzero hq) (diagArray_one_isNonzero k)]
      exact ofArray_eq_of_coordPermEquiv (TensorArray.diagArray_add_coordPermEquiv hq Nat.one_pos)

omit [NoZeroDivisors R] [Nontrivial R] in
/-- Restriction preorder on `TensorSemiring k R`: `0 ≤ T` for all `T`, `S ≤ 0` iff `S = 0`, and
`ofArray A ≤ ofArray B` for nonzero `A, B` iff `A.RestrictsTo B`. -/
@[expose] def restrictsRel : TensorSemiring k R → TensorSemiring k R → Prop
  | Option.none, _ => True
  | Option.some _, Option.none => False
  | Option.some qA, Option.some qB =>
    Quotient.lift₂ (fun A B : {X : TensorArray k R // X.IsNonzero} ↦ A.val.RestrictsTo B.val)
      (fun A B C D hA hB ↦
        let hA' : A.val.CoordPermEquiv C.val := hA
        let hB' : B.val.CoordPermEquiv D.val := hB
        propext
          ⟨fun h ↦ hA'.symm.restrictsTo.trans (h.trans hB'.restrictsTo),
           fun h ↦ hA'.restrictsTo.trans (h.trans hB'.symm.restrictsTo)⟩)
      qA qB

omit [NoZeroDivisors R] [Nontrivial R] in
instance instPreorder : Preorder (TensorSemiring k R) where
  le := restrictsRel
  le_refl a := by
    rcases a with _ | qA
    · trivial
    · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
      exact TensorArray.RestrictsTo.refl A.val
  le_trans a b c hab hbc := by
    rcases a with _ | qA
    · trivial
    · rcases b with _ | qB
      · exact False.elim hab
      · rcases c with _ | qC
        · exact False.elim hbc
        · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
          obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
          obtain ⟨C, rfl⟩ := Quotient.exists_rep qC
          exact hab.trans hbc

omit [NoZeroDivisors R] [Nontrivial R] in
theorem some_le_some_iff (A B : {X : TensorArray k R // X.IsNonzero}) :
    @LE.le (TensorSemiring k R) _
      (Option.some (Quotient.mk (nonzeroArrayPermSetoid k R) A))
      (Option.some (Quotient.mk (nonzeroArrayPermSetoid k R) B)) ↔
      A.val.RestrictsTo B.val :=
  Iff.rfl

omit [NoZeroDivisors R] [Nontrivial R] in
theorem not_some_le_zero (q : Quotient (nonzeroArrayPermSetoid k R)) :
    ¬ @LE.le (TensorSemiring k R) _ (Option.some q) (0 : TensorSemiring k R) :=
  id

omit [NoZeroDivisors R] [Nontrivial R] in
@[simp]
theorem zero_le_all (T : TensorSemiring k R) : (0 : TensorSemiring k R) ≤ T := trivial

omit [NoZeroDivisors R] [Nontrivial R] in
@[simp]
theorem le_zero_iff {T : TensorSemiring k R} : T ≤ 0 ↔ T = 0 := by
  rcases T with _ | qA
  · exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  · refine ⟨False.elim, fun h ↦ ?_⟩
    change Option.some qA = Option.none at h
    cases h

omit [NoZeroDivisors R] [Nontrivial R] in
private theorem isNonzero_of_restrictsTo {A B : TensorArray k R}
    (h : A.RestrictsTo B) (hA : A.IsNonzero) : B.IsNonzero := by
  rcases A with ⟨ad, ap, ae⟩
  obtain ⟨L, hL⟩ := h
  obtain ⟨j, hj⟩ := hA
  by_contra hB0
  have hall0 : ∀ i, B.entry i = 0 := fun i ↦ by_contra fun hne ↦ hB0 ⟨i, hne⟩
  change TensorArray.mk ad ap (B.applyLocal ap L).entry = TensorArray.mk ad ap ae at hL
  injection hL with _ he
  apply hj
  change ae j = 0
  rw [← he, TensorArray.applyLocal_entry]
  simp [hall0]

omit [NoZeroDivisors R] [Nontrivial R] in
theorem ofArray_le_ofArray_of_restrictsTo {A B : TensorArray k R} (h : A.RestrictsTo B) :
    ofArray A ≤ ofArray B := by
  by_cases hA : A.IsNonzero
  · rw [ofArray_eq_some hA, ofArray_eq_some (isNonzero_of_restrictsTo h hA)]
    exact h
  · rw [ofArray_eq_zero_of_not hA]
    exact trivial

omit [NoZeroDivisors R] [Nontrivial R] in
theorem restrictsTo_of_ofArray_le {A B : TensorArray k R}
    (hA : A.IsNonzero) (hB : B.IsNonzero) (hle : ofArray A ≤ ofArray B) :
    A.RestrictsTo B := by
  rw [ofArray_eq_some hA, ofArray_eq_some hB] at hle
  exact hle

omit [NoZeroDivisors R] [Nontrivial R] in
private theorem array_isomorphic_trans {A B C : TensorArray k R}
    (hAB : A.Isomorphic B) (hBC : B.Isomorphic C) : A.Isomorphic C := by
  rcases A with ⟨ad, ap, ae⟩
  rcases B with ⟨bd, bp, be⟩
  obtain ⟨L₁, Linv₁, h1, h2, hEq₁⟩ := hAB
  obtain ⟨L₂, Linv₂, h3, h4, hEq₂⟩ := hBC
  dsimp only at L₁ Linv₁ h1 h2 hEq₁ L₂ Linv₂ h3 h4 hEq₂
  have he₂ : be = (C.applyLocal bp L₂).entry := by
    change TensorArray.mk bd bp (C.applyLocal bp L₂).entry = TensorArray.mk bd bp be at hEq₂
    injection hEq₂ with _ h
    exact h.symm
  subst he₂
  refine ⟨fun d ↦ L₁ d * L₂ d, fun d ↦ Linv₂ d * Linv₁ d, fun d ↦ ?_, fun d ↦ ?_,
    (TensorArray.applyLocal_comp C bp ap L₁ L₂).symm.trans hEq₁⟩
  · calc (L₁ d * L₂ d) * (Linv₂ d * Linv₁ d)
        = L₁ d * (L₂ d * Linv₂ d) * Linv₁ d := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h3 d, Matrix.mul_one, h1 d]
  · calc (Linv₂ d * Linv₁ d) * (L₁ d * L₂ d)
        = Linv₂ d * (Linv₁ d * L₁ d) * L₂ d := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2 d, Matrix.mul_one, h4 d]

omit [NoZeroDivisors R] [Nontrivial R] in
/-- Local isomorphism `S ≅ T` lifted to `TensorSemiring k R`. -/
def Isomorphic : TensorSemiring k R → TensorSemiring k R → Prop
  | Option.none, Option.none => True
  | Option.none, Option.some _ => False
  | Option.some _, Option.none => False
  | Option.some qA, Option.some qB =>
    Quotient.lift₂ (fun A B : {X : TensorArray k R // X.IsNonzero} ↦ A.val.Isomorphic B.val)
      (fun A B C D hA hB ↦
        let hA' : A.val.CoordPermEquiv C.val := hA
        let hB' : B.val.CoordPermEquiv D.val := hB
        propext
          ⟨fun h ↦
            array_isomorphic_trans hA'.isomorphic
              (array_isomorphic_trans h hB'.symm.isomorphic),
           fun h ↦
            array_isomorphic_trans hA'.symm.isomorphic
              (array_isomorphic_trans h hB'.isomorphic)⟩)
      qA qB

omit [NoZeroDivisors R] [Nontrivial R] in
theorem Isomorphic.of_array {A B : TensorArray k R} (h : A.Isomorphic B) :
    Isomorphic (ofArray A) (ofArray B) := by
  by_cases hA : A.IsNonzero
  · rw [ofArray_eq_some hA, ofArray_eq_some (isNonzero_of_restrictsTo h.restrictsTo hA)]
    exact h
  · have hB : ¬ B.IsNonzero :=
      fun hB0 ↦ hA (isNonzero_of_restrictsTo h.symm.restrictsTo hB0)
    rw [ofArray_eq_zero_of_not hA, ofArray_eq_zero_of_not hB]
    exact trivial

omit [NoZeroDivisors R] [Nontrivial R] in
theorem Isomorphic.le {S T : TensorSemiring k R} (h : Isomorphic S T) : S ≤ T := by
  rcases S with _ | qA <;> rcases T with _ | qB
  · trivial
  · exact False.elim h
  · exact False.elim h
  · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
    obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
    exact h.restrictsTo

omit [NoZeroDivisors R] [Nontrivial R] in
theorem Isomorphic.symm {S T : TensorSemiring k R} (h : Isomorphic S T) : Isomorphic T S := by
  rcases S with _ | qA <;> rcases T with _ | qB
  · trivial
  · exact False.elim h
  · exact False.elim h
  · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
    obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
    exact TensorArray.Isomorphic.symm h

omit [NoZeroDivisors R] [Nontrivial R] in
/-- Mutual restriction `S ∼ T` on `TensorSemiring k R`. -/
def MutuallyRestricts (S T : TensorSemiring k R) : Prop :=
  S ≤ T ∧ T ≤ S

omit [CommSemiring R] [NoZeroDivisors R] [Nontrivial R] in
private theorem isNonzero_permuteLegs [Zero R] (π : Equiv.Perm (Fin k)) {A : TensorArray k R}
    (hA : A.IsNonzero) : (A.permuteLegs π).IsNonzero := by
  obtain ⟨i, hi⟩ := hA
  refine ⟨fun d ↦ i (π.symm d), ?_⟩
  change A.entry (fun d ↦ Fin.cast _ (i (π.symm (π d)))) ≠ 0
  have heq : (fun d ↦ Fin.cast (by simp) (i (π.symm (π d)))) = i :=
    funext fun d ↦ Fin.ext (by
      have hv : ∀ (x : Fin k), x = d → (i x).val = (i d).val := by rintro _ rfl; rfl
      exact hv (π.symm (π d)) (π.symm_apply_apply d))
  rwa [heq]

omit [NoZeroDivisors R] [Nontrivial R] in
/-- Permute the legs of a tensor in `TensorSemiring k R` (`π 0 = 0`). -/
noncomputable def permuteLegs (π : Equiv.Perm (Fin k)) :
    TensorSemiring k R → TensorSemiring k R
  | Option.none => Option.none
  | Option.some qA =>
    Option.some <| Quotient.lift
      (fun A : {X : TensorArray k R // X.IsNonzero} ↦
        Quotient.mk (nonzeroArrayPermSetoid k R)
          ⟨A.val.permuteLegs π, isNonzero_permuteLegs π A.property⟩)
      (fun A B hAB ↦ Quotient.sound <| by
        obtain ⟨σ, hσ⟩ := (hAB : A.val.CoordPermEquiv B.val)
        refine ⟨fun d ↦ σ (π.symm d), fun j ↦ ?_⟩
        refine (TensorArray.permuteLegs_entry π B.val j).trans ?_
        refine (hσ _).trans ?_
        refine (congrArg A.val.entry (funext fun d ↦ ?_)).trans
          (TensorArray.permuteLegs_entry π A.val (fun d ↦ σ (π.symm d) (j d))).symm
        have hcast : ∀ (x : Fin k) (hx : x = d) (u : Fin (B.val.dims x)),
            Fin.cast (congrArg A.val.dims hx) (σ x u) =
              σ d (Fin.cast (congrArg B.val.dims hx) u) := by
          rintro _ rfl _; rfl
        exact (hcast (π.symm (π d)) (π.symm_apply_apply d) (j (π d))).symm)
      qA

omit [NoZeroDivisors R] [Nontrivial R] in
@[simp]
theorem permuteLegs_zero (π : Equiv.Perm (Fin k)) :
    permuteLegs π (0 : TensorSemiring k R) = 0 := by rfl

omit [NoZeroDivisors R] [Nontrivial R] in
theorem permuteLegs_ofArray (π : Equiv.Perm (Fin k)) (A : TensorArray k R) :
    permuteLegs π (ofArray A) = ofArray (A.permuteLegs π) := by
  by_cases hA : A.IsNonzero
  · rw [ofArray_eq_some hA, ofArray_eq_some (isNonzero_permuteLegs π hA)]
    rfl
  · have hAp : ¬ (A.permuteLegs π).IsNonzero := fun ⟨j, hj⟩ ↦ hA ⟨_, hj⟩
    rw [ofArray_eq_zero_of_not hA, ofArray_eq_zero_of_not hAp, permuteLegs_zero]

omit [NoZeroDivisors R] [Nontrivial R] in
theorem permuteLegs_comp (π σ : Equiv.Perm (Fin k)) (T : TensorSemiring k R) :
    permuteLegs π (permuteLegs σ T) = permuteLegs (π * σ) T := by
  rcases T with _ | qA
  · rfl
  · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
    refine congrArg Option.some <| Quotient.sound ⟨fun _ ↦ Equiv.refl _, fun j ↦ ?_⟩
    exact (TensorArray.permuteLegs_entry (π * σ) A.val j).trans <|
      (congrArg A.val.entry (funext fun _ ↦ Fin.ext rfl)).trans <|
      (TensorArray.permuteLegs_entry σ A.val _).symm.trans
        (TensorArray.permuteLegs_entry π (A.val.permuteLegs σ) j).symm

omit [NoZeroDivisors R] [Nontrivial R] in
@[simp]
theorem permuteLegs_one (π : Equiv.Perm (Fin k)) :
    permuteLegs π (1 : TensorSemiring k R) = 1 := by
  have h1 : (1 : TensorSemiring k R) = ofArray (TensorArray.diagArray k 1 Nat.one_pos) :=
    diagTensor_pos Nat.one_pos
  rw [h1, permuteLegs_ofArray]
  refine ofArray_eq_of_coordPermEquiv ⟨fun _ ↦ Equiv.refl _, fun j ↦ ?_⟩
  exact (TensorArray.diagArray_one_entry k j).trans <|
    (TensorArray.diagArray_one_entry k _).symm.trans
      (TensorArray.permuteLegs_entry π (TensorArray.diagArray k 1 Nat.one_pos) j).symm

omit [NoZeroDivisors R] [Nontrivial R] in
theorem permuteLegs_add (π : Equiv.Perm (Fin k)) (S T : TensorSemiring k R) :
    permuteLegs π (S + T) = permuteLegs π S + permuteLegs π T := by
  rcases k with _ | k'
  · have hsub : ∀ X : TensorSemiring 0 R, permuteLegs π X = X := by
      rintro (_ | qX)
      · rfl
      · obtain ⟨A, rfl⟩ := Quotient.exists_rep qX
        refine congrArg Option.some <| Quotient.sound ⟨fun d ↦ Fin.elim0 d, fun j ↦ ?_⟩
        exact congrArg A.val.entry (Subsingleton.elim _ _)
    rw [hsub, hsub, hsub]
  · rcases S with _ | qA <;> rcases T with _ | qB
    · rfl
    · rfl
    · rfl
    · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
      obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
      have hentry : ∀ (X Y : TensorArray (k' + 1) R)
          (j : ∀ d : Fin (k' + 1), Fin (X.dims (π.symm d) + Y.dims (π.symm d))),
          ((X.permuteLegs π).kroneckerAdd (Y.permuteLegs π)).entry j =
            ((X.kroneckerAdd Y).permuteLegs π).entry j := by
        intro X Y j
        have hj_val : ∀ (x y : Fin (k' + 1)), x = y → (j x).val = (j y).val := by
          rintro _ _ rfl; rfl
        have hdim_eq : ∀ d : Fin (k' + 1),
            X.dims (π.symm (π d)) + Y.dims (π.symm (π d)) = X.dims d + Y.dims d := fun d ↦ by
          rw [π.symm_apply_apply]
        have hL : (∀ d : Fin (k' + 1),
            (Fin.cast (hdim_eq d) (j (π d))).val < X.dims d) ↔
            (∀ d : Fin (k' + 1), (j d).val < X.dims (π.symm d)) := by
          simp only [Fin.val_cast]
          exact ⟨fun h d ↦ (hj_val d (π (π.symm d)) (π.apply_symm_apply d).symm).trans_lt
              (h (π.symm d)),
            fun h d ↦ by simpa using h (π d)⟩
        have hR : (∀ d : Fin (k' + 1),
            X.dims d ≤ (Fin.cast (hdim_eq d) (j (π d))).val) ↔
            (∀ d : Fin (k' + 1), X.dims (π.symm d) ≤ (j d).val) := by
          simp only [Fin.val_cast]
          exact ⟨fun h d ↦ (h (π.symm d)).trans_eq (hj_val (π (π.symm d)) d (π.apply_symm_apply d)),
            fun h d ↦ by simpa using h (π d)⟩
        by_cases hX_lt : ∀ d : Fin (k' + 1), (j d).val < X.dims (π.symm d)
        · exact (TensorArray.kroneckerAdd_entry_of_lt (X.permuteLegs π) (Y.permuteLegs π) j
              hX_lt).trans <|
            (TensorArray.permuteLegs_entry π X _).trans <|
            (congrArg X.entry (funext fun _ ↦ Fin.ext rfl)).trans <|
            (TensorArray.kroneckerAdd_entry_of_lt X Y _ (hL.mpr hX_lt)).symm.trans
            (TensorArray.permuteLegs_entry π (X.kroneckerAdd Y) j).symm
        · by_cases hX_ge : ∀ d : Fin (k' + 1), X.dims (π.symm d) ≤ (j d).val
          · exact (TensorArray.kroneckerAdd_entry_of_ge (X.permuteLegs π) (Y.permuteLegs π) j
                hX_lt hX_ge).trans <|
              (TensorArray.permuteLegs_entry π Y _).trans <|
              (congrArg Y.entry (funext fun _ ↦ Fin.ext (by simp))).trans <|
              (TensorArray.kroneckerAdd_entry_of_ge X Y _ (mt hL.mp hX_lt)
                (hR.mpr hX_ge)).symm.trans
              (TensorArray.permuteLegs_entry π (X.kroneckerAdd Y) j).symm
          · exact (TensorArray.kroneckerAdd_entry_of_mixed (X.permuteLegs π) (Y.permuteLegs π) j
                hX_lt hX_ge).trans <|
              (TensorArray.kroneckerAdd_entry_of_mixed X Y _ (mt hL.mp hX_lt)
                (mt hR.mp hX_ge)).symm.trans
              (TensorArray.permuteLegs_entry π (X.kroneckerAdd Y) j).symm
      refine congrArg Option.some <| Quotient.sound ⟨fun _ ↦ Equiv.refl _, fun j ↦ ?_⟩
      exact hentry A.val B.val j

omit [Nontrivial R] in
theorem permuteLegs_mul (π : Equiv.Perm (Fin k)) (S T : TensorSemiring k R) :
    permuteLegs π (S * T) = permuteLegs π S * permuteLegs π T := by
  rcases S with _ | qA <;> rcases T with _ | qB
  · rfl
  · rfl
  · rfl
  · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
    obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
    refine congrArg Option.some <| Quotient.sound ⟨fun _ ↦ Equiv.refl _, fun j ↦ ?_⟩
    have hcast : ∀ {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (u : Fin (m₁ * n₁)),
        finProdFinEquiv.symm (Fin.cast (by rw [hm, hn]) u) =
          (Fin.cast hm (finProdFinEquiv.symm u).1, Fin.cast hn (finProdFinEquiv.symm u).2) := by
      rintro _ _ _ _ rfl rfl _; rfl
    refine (TensorArray.kroneckerMul_entry (A.val.permuteLegs π) (B.val.permuteLegs π) j).trans ?_
    refine (congrArg₂ (· * ·) (TensorArray.permuteLegs_entry π A.val _)
      (TensorArray.permuteLegs_entry π B.val _)).trans ?_
    refine (congrArg₂ (· * ·) (congrArg A.val.entry (funext fun d ↦ ?_))
        (congrArg B.val.entry (funext fun d ↦ ?_))).trans
      ((TensorArray.kroneckerMul_entry A.val B.val _).symm.trans
        (TensorArray.permuteLegs_entry π (A.val.kroneckerMul B.val) j).symm)
    · exact (congrArg Prod.fst (hcast (congrArg A.val.dims (π.symm_apply_apply d))
        (congrArg B.val.dims (π.symm_apply_apply d)) (j (π d)))).symm
    · exact (congrArg Prod.snd (hcast (congrArg A.val.dims (π.symm_apply_apply d))
        (congrArg B.val.dims (π.symm_apply_apply d)) (j (π d)))).symm

omit [NoZeroDivisors R] [Nontrivial R] in
theorem permuteLegs_mono (π : Equiv.Perm (Fin k)) {S T : TensorSemiring k R} (h : S ≤ T) :
    permuteLegs π S ≤ permuteLegs π T := by
  rcases S with _ | qA <;> rcases T with _ | qB
  · trivial
  · trivial
  · exact False.elim h
  · obtain ⟨⟨⟨ad, ap, ae⟩, _⟩, rfl⟩ := Quotient.exists_rep qA
    obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
    obtain ⟨L, hL⟩ := h
    dsimp only at L hL
    change TensorArray.mk ad ap (B.val.applyLocal ap L).entry = TensorArray.mk ad ap ae at hL
    injection hL with _ he
    refine ⟨fun d ↦ L (π.symm d), ?_⟩
    refine TensorArray.ext_entry rfl fun j ↦ ?_
    refine (TensorArray.applyLocal_entry (B.val.permuteLegs π) (fun d ↦ ap (π.symm d))
      (fun d ↦ L (π.symm d)) j).trans ?_
    refine Eq.trans ?_ (TensorArray.permuteLegs_entry π ⟨ad, ap, ae⟩ j).symm
    let j' : ∀ d : Fin k, Fin (ad d) :=
      fun d ↦ Fin.cast (congrArg ad (π.symm_apply_apply d)) (j (π d))
    have hj : (∑ i, B.val.entry i * ∏ d, L d (j' d) (i d)) = ae j' := congrFun he j'
    refine Eq.trans ?_ hj
    let idxEquiv : (∀ d : Fin k, Fin (B.val.dims d)) ≃ (∀ d : Fin k, Fin (B.val.dims (π.symm d))) :=
      { toFun := fun i d ↦ i (π.symm d)
        invFun := fun i d ↦ Fin.cast (by simp) (i (π d))
        left_inv := fun i ↦ funext fun d ↦ Fin.ext (by
          have hv : ∀ x : Fin k, x = d → (i x).val = (i d).val := by rintro _ rfl; rfl
          exact hv (π.symm (π d)) (π.symm_apply_apply d))
        right_inv := fun i ↦ funext fun d ↦ Fin.ext (by
          have hv : ∀ x : Fin k, x = d → (i x).val = (i d).val := by rintro _ rfl; rfl
          exact hv (π (π.symm d)) (π.apply_symm_apply d)) }
    refine Eq.trans (idxEquiv.sum_comp _).symm ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_eq :
        (fun d ↦ Fin.cast (congrArg B.val.dims (π.symm_apply_apply d)) (i (π.symm (π d)))) =
        i := funext fun d ↦ Fin.ext (by
      have hv : ∀ x : Fin k, x = d → (i x).val = (i d).val := by rintro _ rfl; rfl
      simpa using hv (π.symm (π d)) (π.symm_apply_apply d))
    refine congrArg₂ (· * ·)
      ((TensorArray.permuteLegs_entry π B.val _).trans (congrArg B.val.entry hi_eq)) ?_
    refine Eq.trans (Equiv.prod_comp π _).symm ?_
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    have hcast : ∀ (x : Fin k) (hx : x = d) (u : Fin (ad x)) (v : Fin (B.val.dims x)),
        L x u v = L d (Fin.cast (congrArg ad hx) u) (Fin.cast (congrArg B.val.dims hx) v) := by
      rintro _ rfl _ _; rfl
    have hv_eq : Fin.cast (congrArg B.val.dims (π.symm_apply_apply d)) (i (π.symm (π d))) = i d :=
      congrFun hi_eq d
    exact (hcast (π.symm (π d)) (π.symm_apply_apply d) (j (π d)) (i (π.symm (π d)))).trans
      (congrArg (L d _) hv_eq)

omit [NoZeroDivisors R] [Nontrivial R] in
/-- Scalar extension of `TensorSemiring k R` along an injective semiring homomorphism
`f : R →+* R'`. -/
noncomputable def mapRingHom {R' : Type*} [CommSemiring R']
    (f : R →+* R') (hf : Function.Injective f) :
    TensorSemiring k R → TensorSemiring k R'
  | Option.none => Option.none
  | Option.some qA =>
    Option.some <| Quotient.lift
      (fun A : {X : TensorArray k R // X.IsNonzero} ↦
        Quotient.mk (nonzeroArrayPermSetoid k R')
          ⟨{ dims := A.val.dims
             dims_pos := A.val.dims_pos
             entry := fun i ↦ f (A.val.entry i) },
           let ⟨i, hi⟩ := A.property
           ⟨i, fun h0 ↦ hi (hf (h0.trans f.map_zero.symm))⟩⟩)
      (fun A B hAB ↦
        let ⟨σ, hσ⟩ := (hAB : A.val.CoordPermEquiv B.val)
        Quotient.sound ⟨σ, fun i ↦ congrArg f (hσ i)⟩)
      qA

omit [NoZeroDivisors R] [Nontrivial R] in
theorem mapRingHom_ofArray {R' : Type*} [CommSemiring R']
    (f : R →+* R') (hf : Function.Injective f) (A : TensorArray k R) :
    mapRingHom f hf (ofArray A) =
      ofArray ⟨A.dims, A.dims_pos, fun i ↦ f (A.entry i)⟩ := by
  by_cases hA : A.IsNonzero
  · have hA' : (TensorArray.mk A.dims A.dims_pos fun i ↦ f (A.entry i)).IsNonzero := by
      obtain ⟨i, hi⟩ := hA
      exact ⟨i, fun h0 ↦ hi (hf (h0.trans f.map_zero.symm))⟩
    rw [ofArray_eq_some hA, ofArray_eq_some hA']
    rfl
  · have hA' : ¬ (TensorArray.mk A.dims A.dims_pos fun i ↦ f (A.entry i)).IsNonzero := by
      rintro ⟨i, hi⟩
      exact hA ⟨i, fun h0 ↦ hi (by simp [h0])⟩
    rw [ofArray_eq_zero_of_not hA, ofArray_eq_zero_of_not hA']
    rfl

end SemiringAndPreorder

/-! ### Field Theory (`k ≥ 2`): Flattening Rank, Strassen Preorder, Rank, Subrank -/

section OverField

variable {k : ℕ} {F : Type*} [Field F]

/-- Flattening rank `FR_U(T)` on `TensorSemiring k F` (`FR_U(0) = 0`). -/
@[expose] noncomputable def flatteningRank (U : Set (Fin k)) : TensorSemiring k F → ℕ
  | Option.none => 0
  | Option.some qA =>
    Quotient.lift (fun A : {X : TensorArray k F // X.IsNonzero} ↦ A.val.flatteningRank U)
      (fun A B hAB ↦ (hAB : A.val.CoordPermEquiv B.val).flatteningRank_eq U) qA

@[simp]
theorem flatteningRank_zero (U : Set (Fin k)) :
    flatteningRank U (0 : TensorSemiring k F) = 0 := by rfl

theorem flatteningRank_ofArray (U : Set (Fin k)) (A : TensorArray k F) :
    flatteningRank U (ofArray A) = A.flatteningRank U := by
  by_cases hA : A.IsNonzero
  · rw [ofArray_eq_some hA]; rfl
  · rw [ofArray_eq_zero_of_not hA, flatteningRank_zero,
      TensorArray.flatteningRank_eq_zero_of_not_isNonzero U hA]

theorem flatteningRank_mono (U : Set (Fin k)) {S T : TensorSemiring k F} (h : S ≤ T) :
    flatteningRank U S ≤ flatteningRank U T := by
  rcases S with _ | qA <;> rcases T with _ | qB
  · exact le_rfl
  · exact Nat.zero_le _
  · exact False.elim h
  · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
    obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
    exact TensorArray.flatteningRank_mono_of_restrictsTo U h

theorem flatteningRank_add [NeZero k] {U : Set (Fin k)} (hU : U.Nonempty) (hUc : Uᶜ.Nonempty)
    (A B : TensorSemiring k F) :
    flatteningRank U (A + B) = flatteningRank U A + flatteningRank U B := by
  by_cases hA : A = 0
  · subst hA; simp
  · by_cases hB : B = 0
    · subst hB; simp
    · obtain ⟨AA, hAA, rfl⟩ := exists_rep_of_ne_zero hA
      obtain ⟨BA, hBA, rfl⟩ := exists_rep_of_ne_zero hB
      rw [← ofArray_kroneckerAdd hAA hBA, flatteningRank_ofArray, flatteningRank_ofArray,
        flatteningRank_ofArray]
      exact TensorArray.flatteningRank_kroneckerAdd hU hUc AA BA

theorem flatteningRank_mul (U : Set (Fin k)) (A B : TensorSemiring k F) :
    flatteningRank U (A * B) = flatteningRank U A * flatteningRank U B := by
  by_cases hA : A = 0
  · subst hA; simp
  · by_cases hB : B = 0
    · subst hB; simp
    · obtain ⟨AA, _, rfl⟩ := exists_rep_of_ne_zero hA
      obtain ⟨BA, _, rfl⟩ := exists_rep_of_ne_zero hB
      rw [← ofArray_kroneckerMul, flatteningRank_ofArray, flatteningRank_ofArray,
        flatteningRank_ofArray]
      exact TensorArray.flatteningRank_kroneckerMul U AA BA

theorem flatteningRank_natCast [NeZero k] {U : Set (Fin k)} (hU : U.Nonempty) (hUc : Uᶜ.Nonempty)
    (r : ℕ) : flatteningRank U (r : TensorSemiring k F) = r := by
  rw [natCast_eq_diagTensor]
  dsimp [diagTensor]
  split_ifs with hr
  · rw [flatteningRank_ofArray]
    exact TensorArray.flatteningRank_diagArray hU hUc hr
  · have : r = 0 := by omega
    subst this; simp

/-- Every nonzero tensor array over a field restricts from `Id_k(1)` (`1 ≤ T`). -/
theorem one_le_of_ne_zero [NeZero k] {T : TensorSemiring k F} (hT : T ≠ 0) :
    (1 : TensorSemiring k F) ≤ T := by
  obtain ⟨A, ⟨i₀, hi₀⟩, rfl⟩ := exists_rep_of_ne_zero hT
  have h1_eq : (1 : TensorSemiring k F) = ofArray (TensorArray.diagArray k 1 Nat.one_pos) :=
    diagTensor_pos Nat.one_pos
  rw [h1_eq]
  refine ofArray_le_ofArray_of_restrictsTo ?_
  let d₀ : Fin k := ⟨0, NeZero.pos k⟩
  let L : ∀ d : Fin k, Matrix (Fin 1) (Fin (A.dims d)) F := fun d ↦
    Matrix.of fun _ i ↦
      if i = i₀ d then (if d = d₀ then (A.entry i₀)⁻¹ else 1) else 0
  refine ⟨L, ?_⟩
  have hfun : ∀ j : Fin k → Fin 1,
      (∑ i : ∀ d, Fin (A.dims d), A.entry i * ∏ d : Fin k, L d (j d) (i d)) =
        (TensorArray.diagArray (R := F) k 1 Nat.one_pos).entry j := fun j ↦ by
    rw [TensorArray.diagArray_one_entry, Finset.sum_eq_single i₀]
    · have hprod : ∏ d : Fin k, L d (j d) (i₀ d) = (A.entry i₀)⁻¹ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d₀)]
        have h0 : L d₀ (j d₀) (i₀ d₀) = (A.entry i₀)⁻¹ := by simp [L]
        have hrest : ∏ d ∈ Finset.univ.erase d₀, L d (j d) (i₀ d) = 1 :=
          Finset.prod_eq_one fun d hd ↦ by simp [L, Finset.ne_of_mem_erase hd]
        rw [h0, hrest, mul_one]
      rw [hprod, mul_inv_cancel₀ hi₀]
    · intro i _ hij
      have hex : ∃ d, i d ≠ i₀ d := by
        by_contra hall; push Not at hall; exact hij (funext hall)
      obtain ⟨d, hd⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [L, hd]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact congrArg (TensorArray.mk (fun _ ↦ 1) (fun _ ↦ Nat.one_pos)) (funext hfun)

/-- Every tensor array `A` restricts to `Id_k(∏ d, A.dims d)` via its standard basis expansion. -/
private theorem array_restrictsTo_diag_prod [NeZero k] (A : TensorArray k F) :
    ∃ (r : ℕ) (hr : 1 ≤ r), A.RestrictsTo (TensorArray.diagArray k r hr) := by
  classical
  set r : ℕ := Fintype.card (∀ d : Fin k, Fin (A.dims d))
  have hr_pos : 1 ≤ r := Fintype.card_pos_iff.mpr ⟨fun d ↦ ⟨0, A.dims_pos d⟩⟩
  let e : Fin r ≃ (∀ d : Fin k, Fin (A.dims d)) := (Fintype.equivFin _).symm
  let d₀ : Fin k := ⟨0, NeZero.pos k⟩
  let L : ∀ d : Fin k, Matrix (Fin (A.dims d)) (Fin r) F := fun d ↦
    Matrix.of fun j a ↦
      if e a d = j then (if d = d₀ then A.entry (e a) else 1) else 0
  refine ⟨r, hr_pos, L, ?_⟩
  have hfun : ∀ j : ∀ d : Fin k, Fin (A.dims d),
      (∑ i : Fin k → Fin r,
        (TensorArray.diagArray (R := F) k r hr_pos).entry i * ∏ d : Fin k, L d (j d) (i d)) =
        A.entry j := fun j ↦ by
    let diagEmb : Fin r ↪ (Fin k → Fin r) := ⟨fun a _ ↦ a, fun a₁ a₂ h ↦ congrFun h d₀⟩
    have hd_app : ∀ (a : Fin r) (d : Fin k), diagEmb a d = a := fun _ _ ↦ rfl
    have hvanish : ∀ i : Fin k → Fin r, i ∉ Finset.univ.map diagEmb →
        (TensorArray.diagArray (R := F) k r hr_pos).entry i * ∏ d : Fin k, L d (j d) (i d) = 0 := by
      intro i hi
      rw [TensorArray.diagArray_entry_eq_ite hr_pos, ifNeg, zero_mul]
      intro hall
      exact hi (Finset.mem_map.mpr ⟨i d₀, Finset.mem_univ _, funext fun d ↦ (hall d).symm⟩)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map diagEmb))
      (fun i _ hi ↦ hvanish i hi), Finset.sum_map, Finset.sum_eq_single (e.symm j)]
    · have hall_diag : ∀ h : Fin k,
          diagEmb (e.symm j) h = diagEmb (e.symm j) ⟨0, NeZero.pos k⟩ := fun _ ↦ rfl
      have hdiag1 :
          (TensorArray.diagArray (R := F) k r hr_pos).entry (diagEmb (e.symm j)) = 1 := by
        rw [TensorArray.diagArray_entry_eq_ite hr_pos, ifPos hall_diag]
      rw [hdiag1, one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d₀)]
      have h0 : L d₀ (j d₀) (diagEmb (e.symm j) d₀) = A.entry j := by simp [L, hd_app]
      have hrest : ∏ d ∈ Finset.univ.erase d₀, L d (j d) (diagEmb (e.symm j) d) = 1 :=
        Finset.prod_eq_one fun d hd ↦ by simp [L, hd_app, Finset.ne_of_mem_erase hd]
      rw [h0, hrest, mul_one]
    · intro a _ ha
      have hne : e a ≠ j := fun heq ↦ ha (e.symm_apply_eq.mpr heq.symm).symm
      have hex : ∃ d, e a d ≠ j d := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨d, hd⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [L, hd_app, hd]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (congrArg (TensorArray.mk A.dims A.dims_pos) (funext hfun)).trans
    (by cases A; rfl)

/-- For `k ≥ 2` and any field `F`, restriction is a `StrassenPreorder` on `TensorSemiring k F`. -/
instance instIsStrassenPreorder [Fact (2 ≤ k)] : IsStrassenPreorder (TensorSemiring k F) := by
  have hk2 : 2 ≤ k := Fact.out
  rcases k with _ | k'; · omega
  refine {
    natCast_le_natCast_iff := fun r s ↦ ?_
    add_le_add_right := fun a b hab c ↦ ?_
    mul_le_mul_right := fun a b hab c ↦ ?_
    exists_le_natCast_mul := fun {a b} hb ↦ ?_
  }
  · refine ⟨fun hle ↦ ?_, fun hrs ↦ ?_⟩
    · let U : Set (Fin (k' + 1)) := {⟨0, by omega⟩}
      have hU : U.Nonempty := ⟨⟨0, by omega⟩, rfl⟩
      have hUc : Uᶜ.Nonempty := ⟨⟨1, by omega⟩, by simp [U]⟩
      have hrk := flatteningRank_mono U hle
      rwa [flatteningRank_natCast hU hUc, flatteningRank_natCast hU hUc] at hrk
    · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp
      · have hs_pos : 0 < s := lt_of_lt_of_le hr_pos hrs
        rw [natCast_eq_diagTensor, natCast_eq_diagTensor,
          diagTensor_pos hr_pos, diagTensor_pos hs_pos]
        refine ofArray_le_ofArray_of_restrictsTo ?_
        let L : ∀ _ : Fin (k' + 1), Matrix (Fin r) (Fin s) F := fun _ ↦
          Matrix.of fun j i ↦ if i.val = j.val then 1 else 0
        refine ⟨L, ?_⟩
        have hfun : ∀ j : Fin (k' + 1) → Fin r,
            (∑ i : Fin (k' + 1) → Fin s,
              (TensorArray.diagArray (R := F) (k' + 1) s hs_pos).entry i *
                ∏ d : Fin (k' + 1), L d (j d) (i d)) =
              (TensorArray.diagArray (R := F) (k' + 1) r hr_pos).entry j := fun j ↦ by
          let d₀ : Fin (k' + 1) := ⟨0, NeZero.pos (k' + 1)⟩
          rw [TensorArray.diagArray_entry_eq_ite hr_pos]
          by_cases hall : ∀ h : Fin (k' + 1), j h = j d₀
          · rw [ifPos hall, Finset.sum_eq_single (fun h ↦ Fin.castLE hrs (j h))]
            · have hall' : ∀ h : Fin (k' + 1),
                  Fin.castLE hrs (j h) = Fin.castLE hrs (j ⟨0, NeZero.pos (k' + 1)⟩) :=
                fun h ↦ congrArg (Fin.castLE hrs) (hall h)
              rw [TensorArray.diagArray_entry_eq_ite hs_pos, ifPos hall']
              simp [L]
            · intro i _ hij
              have hex : ∃ d, (i d).val ≠ (j d).val := by
                by_contra h'; push Not at h'; exact hij (funext fun d ↦ Fin.ext (h' d))
              obtain ⟨d, hd⟩ := hex
              rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [L, hd]), mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ifNeg hall]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hi : ∀ h : Fin (k' + 1), i h = i d₀
            · have hex : ∃ d, (i d).val ≠ (j d).val := by
                by_contra h'; push Not at h'
                apply hall; intro h; ext; rw [← h' h, ← h' d₀, hi h]
              obtain ⟨d, hd⟩ := hex
              rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [L, hd]), mul_zero]
            · rw [TensorArray.diagArray_entry_eq_ite hs_pos, ifNeg hi, zero_mul]
        exact congrArg (TensorArray.mk (fun _ ↦ r) (fun _ ↦ hr_pos)) (funext hfun)
  · rcases a with _ | qA
    · rcases b with _ | qB
      · exact le_rfl
      · rcases c with _ | qC
        · trivial
        · obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
          obtain ⟨C, rfl⟩ := Quotient.exists_rep qC
          exact (TensorArray.RestrictsTo.kroneckerAdd_left C.val B.val).trans
            (TensorArray.kroneckerAdd_comm_coordPermEquiv B.val C.val).symm.restrictsTo
    · rcases b with _ | qB
      · exact False.elim hab
      · rcases c with _ | qC
        · exact hab
        · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
          obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
          obtain ⟨C, rfl⟩ := Quotient.exists_rep qC
          exact TensorArray.RestrictsTo.kroneckerAdd hab (TensorArray.RestrictsTo.refl C.val)
  · rcases a with _ | qA
    · trivial
    · rcases b with _ | qB
      · exact False.elim hab
      · rcases c with _ | qC
        · trivial
        · obtain ⟨A, rfl⟩ := Quotient.exists_rep qA
          obtain ⟨B, rfl⟩ := Quotient.exists_rep qB
          obtain ⟨C, rfl⟩ := Quotient.exists_rep qC
          exact TensorArray.RestrictsTo.kroneckerMul hab (TensorArray.RestrictsTo.refl C.val)
  · by_cases ha0 : a = 0
    · subst ha0
      exact ⟨1, le_rfl, zero_le_all _⟩
    · obtain ⟨A, _, rfl⟩ := exists_rep_of_ne_zero ha0
      obtain ⟨r, hr1, hAr⟩ := array_restrictsTo_diag_prod A
      have har : ofArray A ≤ (r : TensorSemiring (k' + 1) F) := by
        rw [natCast_eq_diagTensor, diagTensor_pos hr1]
        exact ofArray_le_ofArray_of_restrictsTo hAr
      obtain ⟨B, hB_nz, rfl⟩ := exists_rep_of_ne_zero hb
      have h1B : (TensorArray.diagArray (R := F) (k' + 1) 1 Nat.one_pos).RestrictsTo B := by
        refine restrictsTo_of_ofArray_le (diagArray_one_isNonzero (k' + 1)) hB_nz ?_
        have h1_eq : (1 : TensorSemiring (k' + 1) F) =
            ofArray (TensorArray.diagArray (k' + 1) 1 Nat.one_pos) :=
          diagTensor_pos Nat.one_pos
        rw [← h1_eq]
        exact one_le_of_ne_zero hb
      have hprod := TensorArray.RestrictsTo.kroneckerMul
        (TensorArray.RestrictsTo.refl (TensorArray.diagArray (R := F) (k' + 1) r hr1)) h1B
      have hunit := (TensorArray.diagArray_one_kroneckerMul_coordPermEquiv
        (TensorArray.diagArray (R := F) (k' + 1) r hr1)).symm.trans
        (TensorArray.kroneckerMul_comm_coordPermEquiv
          (TensorArray.diagArray (R := F) (k' + 1) r hr1)
          (TensorArray.diagArray (k' + 1) 1 Nat.one_pos)).symm
      refine ⟨r, hr1, har.trans ?_⟩
      rw [natCast_eq_diagTensor, diagTensor_pos hr1, ← ofArray_kroneckerMul]
      exact ofArray_le_ofArray_of_restrictsTo (hunit.restrictsTo.trans hprod)

/-! ### Tensor Rank, Subrank, Asymptotic Rank, Asymptotic Subrank, and Spectral Duality -/

section RankAndSpectrum

variable [Fact (2 ≤ k)]

/-- **Tensor rank** `R_F(T)`: the minimal `r : ℕ` with `T ≤ (r : TensorSemiring k F)`. -/
noncomputable abbrev tensorRank (T : TensorSemiring k F) : ℕ :=
  StrassenPreorder.abstractRank T

/-- **Tensor subrank** `Q_F(T)`: the greatest `q : ℕ` with `(q : TensorSemiring k F) ≤ T`. -/
noncomputable def tensorSubrank (T : TensorSemiring k F) : ℕ :=
  sSup {q : ℕ | (q : TensorSemiring k F) ≤ T}

theorem bddAbove_subrankSet (T : TensorSemiring k F) :
    BddAbove {q : ℕ | (q : TensorSemiring k F) ≤ T} := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  let U : Set (Fin k) := {⟨0, by omega⟩}
  have hU : U.Nonempty := ⟨⟨0, by omega⟩, rfl⟩
  have hUc : Uᶜ.Nonempty := ⟨⟨1, by omega⟩, by simp [U]⟩
  refine ⟨flatteningRank U T, fun q hq ↦ ?_⟩
  have := flatteningRank_mono U hq
  rwa [flatteningRank_natCast hU hUc] at this

@[simp]
theorem tensorSubrank_zero : tensorSubrank (0 : TensorSemiring k F) = 0 := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  unfold tensorSubrank
  have hset : {q : ℕ | (q : TensorSemiring k F) ≤ 0} = {0} := by
    ext q
    simp only [Set.mem_ofPred_eq, le_zero_iff, Set.mem_singleton_iff]
    refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ Nat.cast_zero⟩
    have hle : (q : TensorSemiring k F) ≤ ((0 : ℕ) : TensorSemiring k F) := by simp [h0]
    exact Nat.eq_zero_of_le_zero ((IsStrassenPreorder.natCast_le_natCast_iff q 0).mp hle)
  rw [hset, csSup_singleton]

theorem natCast_tensorSubrank_le (T : TensorSemiring k F) :
    (tensorSubrank T : TensorSemiring k F) ≤ T :=
  Nat.sSup_mem ⟨0, by simp⟩ (bddAbove_subrankSet T)

theorem le_tensorSubrank_iff {T : TensorSemiring k F} {q : ℕ} :
    q ≤ tensorSubrank T ↔ (q : TensorSemiring k F) ≤ T :=
  ⟨fun h ↦ (StrassenPreorder.natCast_le_natCast h).trans (natCast_tensorSubrank_le T),
   fun h ↦ le_csSup (bddAbove_subrankSet T) h⟩

theorem tensorSubrank_mono {S T : TensorSemiring k F} (h : S ≤ T) :
    tensorSubrank S ≤ tensorSubrank T :=
  le_tensorSubrank_iff.mpr ((natCast_tensorSubrank_le S).trans h)

theorem tensorSubrank_le_flatteningRank {U : Set (Fin k)} (hU : U.Nonempty) (hUc : Uᶜ.Nonempty)
    (T : TensorSemiring k F) : tensorSubrank T ≤ flatteningRank U T := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  have h := flatteningRank_mono U (natCast_tensorSubrank_le T)
  rwa [flatteningRank_natCast hU hUc] at h

theorem tensorSubrank_le_tensorRank (T : TensorSemiring k F) :
    tensorSubrank T ≤ tensorRank T :=
  (IsStrassenPreorder.natCast_le_natCast_iff _ _).mp
    ((natCast_tensorSubrank_le T).trans (StrassenPreorder.le_natCast_abstractRank T))

theorem tensorSubrank_pos_of_ne_zero {T : TensorSemiring k F} (hT : T ≠ 0) :
    1 ≤ tensorSubrank T := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  exact le_tensorSubrank_iff.mpr (by simpa using one_le_of_ne_zero hT)

theorem tensorSubrank_mul_ge (A B : TensorSemiring k F) :
    tensorSubrank A * tensorSubrank B ≤ tensorSubrank (A * B) := by
  rw [le_tensorSubrank_iff, Nat.cast_mul]
  exact StrassenPreorder.mul_le_mul (natCast_tensorSubrank_le A) (natCast_tensorSubrank_le B)

/-- **Asymptotic rank** `aR_F(T) = lim_{N → ∞} R_F(T^N)^(1/N)`. -/
noncomputable abbrev asymptoticRank (T : TensorSemiring k F) : ℝ :=
  StrassenPreorder.asymptoticRank T

/-- **Asymptotic subrank** `aQ_F(T) = sup_{N ≥ 1} Q_F(T^N)^(1/N)` (`0` at `T = 0`). -/
noncomputable def asymptoticSubrank (T : TensorSemiring k F) : ℝ :=
  @ite _ (T = 0) (Classical.propDecidable _) 0
    (sSup ((fun n : ℕ ↦ (tensorSubrank (T ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1))

omit [Fact (2 ≤ k)] in
@[simp]
theorem asymptoticSubrank_zero : asymptoticSubrank (0 : TensorSemiring k F) = 0 := by
  unfold asymptoticSubrank; exact ifPos rfl

theorem tendsto_asymptoticRank (T : TensorSemiring k F) :
    Filter.Tendsto (fun n : ℕ ↦ (tensorRank (T ^ n) : ℝ) ^ (n : ℝ)⁻¹)
      Filter.atTop (nhds (asymptoticRank T)) :=
  StrassenPreorder.tendsto_asymptoticRank T

/-- **Fekete convergence for asymptotic subrank**: for every `T : TensorSemiring k F`,
`Q_F(T ^ N) ^ (1 / N)` converges to `asymptoticSubrank T` as `N → ∞`. -/
theorem tendsto_asymptoticSubrank (T : TensorSemiring k F) :
    Filter.Tendsto (fun n : ℕ ↦ (tensorSubrank (T ^ n) : ℝ) ^ (n : ℝ)⁻¹)
      Filter.atTop (nhds (asymptoticSubrank T)) := by
  classical
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  by_cases hT0 : T = 0
  · subst hT0
    simp only [asymptoticSubrank_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega), tensorSubrank_zero, Nat.cast_zero,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  · have hpow_ne0 : ∀ n : ℕ, T ^ n ≠ 0 := by
      obtain ⟨A, hA_nz, rfl⟩ := exists_rep_of_ne_zero hT0
      intro n; induction n with
      | zero => exact StrassenPreorder.one_ne_zero_in_strassen
      | succ n ih =>
        obtain ⟨B, hB_nz, hB_eq⟩ := exists_rep_of_ne_zero ih
        rw [pow_succ, ← hB_eq, ← ofArray_kroneckerMul]
        exact ofArray_ne_zero_iff.mpr (TensorArray.kroneckerMul_isNonzero hB_nz hA_nz)
    set R0 : ℝ := (tensorRank T : ℝ)
    have hR0_ge1 : (1 : ℝ) ≤ R0 := by
      have h1 : 1 ≤ tensorRank T :=
        (tensorSubrank_pos_of_ne_zero hT0).trans (tensorSubrank_le_tensorRank T)
      dsimp [R0]; exact_mod_cast h1
    let u : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.log R0 - Real.log (tensorSubrank (T ^ n) : ℝ)
    have hQ_pos : ∀ n : ℕ, 1 ≤ tensorSubrank (T ^ n) := fun n ↦
      tensorSubrank_pos_of_ne_zero (hpow_ne0 n)
    have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by
      have hrk : tensorSubrank (T ^ n) ≤ (tensorRank T) ^ n := by
        refine (tensorSubrank_le_tensorRank (T ^ n)).trans ?_
        induction n with
        | zero => simpa using (StrassenPreorder.abstractRank_natCast (S := TensorSemiring k F) 1).le
        | succ n ih =>
          rw [pow_succ, pow_succ]
          exact (StrassenPreorder.abstractRank_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)
      have hposQ : (0 : ℝ) < (tensorSubrank (T ^ n) : ℝ) := by exact_mod_cast hQ_pos n
      have hle_R : (tensorSubrank (T ^ n) : ℝ) ≤ R0 ^ n := by dsimp [R0]; exact_mod_cast hrk
      have hlog_le : Real.log (tensorSubrank (T ^ n) : ℝ) ≤ (n : ℝ) * Real.log R0 := by
        simpa [Real.log_pow] using Real.log_le_log hposQ hle_R
      dsimp [u]; linarith
    have hu_sub : Subadditive u := fun m n ↦ by
      have hmul := tensorSubrank_mul_ge (T ^ m) (T ^ n)
      rw [← pow_add] at hmul
      have hp_m : (0 : ℝ) < (tensorSubrank (T ^ m) : ℝ) := by exact_mod_cast hQ_pos m
      have hp_n : (0 : ℝ) < (tensorSubrank (T ^ n) : ℝ) := by exact_mod_cast hQ_pos n
      have hlog_ge :
          Real.log (tensorSubrank (T ^ m) : ℝ) + Real.log (tensorSubrank (T ^ n) : ℝ) ≤
            Real.log (tensorSubrank (T ^ (m + n)) : ℝ) := by
        rw [← Real.log_mul hp_m.ne' hp_n.ne']
        exact Real.log_le_log (mul_pos hp_m hp_n) (by exact_mod_cast hmul)
      dsimp [u]; push_cast; linarith
    have hbdd_u : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)⟩
    have hlim_exp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (Real.log R0 - u n / (n : ℝ)))
        Filter.atTop (nhds (Real.exp (Real.log R0 - hu_sub.lim))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (hu_sub.tendsto_lim hbdd_u))
    have htend : Filter.Tendsto (fun n : ℕ ↦ (tensorSubrank (T ^ n) : ℝ) ^ (n : ℝ)⁻¹)
        Filter.atTop (nhds (Real.exp (Real.log R0 - hu_sub.lim))) :=
      hlim_exp.congr' <| by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hpQ : (0 : ℝ) < (tensorSubrank (T ^ n) : ℝ) := by exact_mod_cast hQ_pos n
        have hexp_arg : Real.log R0 - u n / (n : ℝ) =
            Real.log (tensorSubrank (T ^ n) : ℝ) * (n : ℝ)⁻¹ := by
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          dsimp [u]; field_simp; ring
        rw [hexp_arg, ← Real.rpow_def_of_pos hpQ]
    set S_set := (fun n : ℕ ↦ (tensorSubrank (T ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1
    have hS_bdd : BddAbove S_set := by
      refine ⟨R0, ?_⟩
      rintro _ ⟨n, hn, rfl⟩
      dsimp only
      have hn_pos : 0 < n := Set.mem_Ici.mp hn
      have hpQ : (0 : ℝ) < (tensorSubrank (T ^ n) : ℝ) := by exact_mod_cast hQ_pos n
      have hul : 0 ≤ u n / (n : ℝ) := div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)
      have hexp_eq : (tensorSubrank (T ^ n) : ℝ) ^ (n : ℝ)⁻¹ =
          Real.exp (Real.log R0 - u n / (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hpQ]
        congr 1; dsimp [u]; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'; field_simp; ring
      rw [hexp_eq]
      calc Real.exp (Real.log R0 - u n / (n : ℝ))
          ≤ Real.exp (Real.log R0) := Real.exp_le_exp.mpr (by linarith)
        _ = R0 := Real.exp_log (by linarith)
    have hlim_eq : Real.exp (Real.log R0 - hu_sub.lim) = sSup S_set := by
      refine le_antisymm
        (le_of_tendsto htend <| (Filter.eventually_ge_atTop 1).mono fun n hn ↦
          le_csSup hS_bdd ⟨n, hn, rfl⟩) ?_
      refine csSup_le ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      dsimp only
      have hn_pos : 0 < n := Set.mem_Ici.mp hn
      have hpQ : (0 : ℝ) < (tensorSubrank (T ^ n) : ℝ) := by exact_mod_cast hQ_pos n
      have hul : hu_sub.lim ≤ u n / (n : ℝ) := hu_sub.lim_le_div hbdd_u hn_pos.ne'
      rw [Real.rpow_def_of_pos hpQ]
      have harg : Real.log (tensorSubrank (T ^ n) : ℝ) * (n : ℝ)⁻¹ =
          Real.log R0 - u n / (n : ℝ) := by
        dsimp [u]; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'; field_simp; ring
      rw [harg]
      exact Real.exp_le_exp.mpr (by linarith)
    unfold asymptoticSubrank
    rw [ifNeg hT0, ← hlim_eq]
    exact htend

theorem rpow_tensorSubrank_le_asymptoticSubrank (T : TensorSemiring k F) {n : ℕ} (hn : 1 ≤ n) :
    (tensorSubrank (T ^ n) : ℝ) ^ (n : ℝ)⁻¹ ≤ asymptoticSubrank T := by
  classical
  by_cases hT0 : T = 0
  · subst hT0
    rw [zero_pow (by omega), tensorSubrank_zero, Nat.cast_zero,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))), asymptoticSubrank_zero]
  · unfold asymptoticSubrank
    rw [ifNeg hT0]
    have hrk_all : ∀ q : ℕ, tensorSubrank (T ^ q) ≤ (tensorRank T) ^ q := fun q ↦ by
      refine (tensorSubrank_le_tensorRank (T ^ q)).trans ?_
      induction q with
      | zero => simpa using (StrassenPreorder.abstractRank_natCast (S := TensorSemiring k F) 1).le
      | succ q ih =>
        rw [pow_succ, pow_succ]
        exact (StrassenPreorder.abstractRank_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)
    have hbdd : BddAbove ((fun m : ℕ ↦ (tensorSubrank (T ^ m) : ℝ) ^ (m : ℝ)⁻¹) '' Set.Ici 1) := by
      refine ⟨(tensorRank T : ℝ), ?_⟩
      rintro _ ⟨m, hm, rfl⟩
      dsimp only
      have hm_pos : 0 < m := Set.mem_Ici.mp hm
      have hrk : tensorSubrank (T ^ m) ≤ (tensorRank T) ^ m := hrk_all m
      calc (tensorSubrank (T ^ m) : ℝ) ^ (m : ℝ)⁻¹
          ≤ (((tensorRank T : ℝ)) ^ m) ^ (m : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrk) (by positivity)
        _ = (tensorRank T : ℝ) := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hm_pos.ne'
    exact le_csSup hbdd ⟨n, hn, rfl⟩

theorem asymptoticSubrank_pos_of_ne_zero {T : TensorSemiring k F} (hT : T ≠ 0) :
    1 ≤ asymptoticSubrank T := by
  have h1 : (tensorSubrank T : ℝ) ≤ asymptoticSubrank T := by
    simpa using rpow_tensorSubrank_le_asymptoticSubrank T (le_rfl : 1 ≤ 1)
  have hq1 : (1 : ℝ) ≤ (tensorSubrank T : ℝ) := by
    exact_mod_cast tensorSubrank_pos_of_ne_zero hT
  exact hq1.trans h1

theorem asymptoticSubrank_mono {S T : TensorSemiring k F} (hST : S ≤ T) :
    asymptoticSubrank S ≤ asymptoticSubrank T := by
  refine le_of_tendsto_of_tendsto (tendsto_asymptoticSubrank S) (tendsto_asymptoticSubrank T) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  exact Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (tensorSubrank_mono (StrassenPreorder.pow_le_pow_left hST n)))
    (by positivity)

theorem asymptoticSubrank_pow {T : TensorSemiring k F} {s : ℕ} (hs : 1 ≤ s) :
    asymptoticSubrank (T ^ s) = (asymptoticSubrank T) ^ s := by
  have hs_ne : s ≠ 0 := by omega
  by_cases hT0 : T = 0
  · subst hT0
    rw [zero_pow hs_ne, asymptoticSubrank_zero, zero_pow hs_ne]
  · have hmul_tend : Filter.Tendsto (fun n : ℕ ↦ s * (n + 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by nlinarith⟩
    have hpow_lim : Filter.Tendsto
        ((fun n : ℕ ↦ (tensorSubrank ((T ^ s) ^ n) : ℝ) ^ (n : ℝ)⁻¹) ∘ (· + 1))
        Filter.atTop (nhds ((asymptoticSubrank T) ^ s)) :=
      (((tendsto_asymptoticSubrank T).comp hmul_tend).pow s).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_ne
        push_cast; field_simp [hsR]
    exact tendsto_nhds_unique
      ((tendsto_asymptoticSubrank (T ^ s)).comp (Filter.tendsto_add_atTop_nat 1))
      hpow_lim

/-- **Strassen's Spectral Duality (Attainment Form)** on `TensorSemiring k F`. -/
theorem isGreatest_spectralPoint_eval (T : TensorSemiring k F) :
    IsGreatest (Set.range fun φ : SpectralPoint (TensorSemiring k F) ↦ φ T)
      (asymptoticRank T) := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  refine StrassenPreorder.isGreatest_spectralPoint_eval ?_
  by_cases hT0 : T = 0
  · exact .inl hT0
  · exact .inr (one_le_of_ne_zero hT0)

/-- **Strassen's Spectral Duality (`⨆` Form)** on `TensorSemiring k F`. -/
theorem asymptoticRank_eq_iSup_spectralPoint (T : TensorSemiring k F) :
    asymptoticRank T = ⨆ φ : SpectralPoint (TensorSemiring k F), φ T := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  refine StrassenPreorder.asymptoticRank_eq_iSup ?_
  by_cases hT0 : T = 0
  · exact .inl hT0
  · exact .inr (one_le_of_ne_zero hT0)

/-- **Strassen's Spectral Duality for Asymptotic Restriction** on `TensorSemiring k F`. -/
theorem asymptoticLe_iff_forall_spectralPoint_le (S T : TensorSemiring k F) :
    StrassenPreorder.AsymptoticLe S T ↔
      ∀ φ : SpectralPoint (TensorSemiring k F), φ S ≤ φ T :=
  StrassenPreorder.asymptoticLe_iff_forall_le S T

theorem asymptoticRank_mono {S T : TensorSemiring k F} (hST : S ≤ T) :
    asymptoticRank S ≤ asymptoticRank T := by
  obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_spectralPoint_eval S
  obtain ⟨_, hT⟩ := isGreatest_spectralPoint_eval T
  rw [← hφ]
  exact (φ.apply_mono hST).trans (hT ⟨φ, rfl⟩)

theorem asymptoticRank_pos_of_ne_zero {T : TensorSemiring k F} (hT : T ≠ 0) :
    1 ≤ asymptoticRank T := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  obtain ⟨⟨φ, _⟩, hmax⟩ := isGreatest_spectralPoint_eval T
  have h1 : (1 : ℝ) ≤ φ T := by simpa using φ.apply_mono (one_le_of_ne_zero hT)
  exact h1.trans (hmax ⟨φ, rfl⟩)

theorem asymptoticRank_pow (T : TensorSemiring k F) (s : ℕ) :
    asymptoticRank (T ^ s) = (asymptoticRank T) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_spectralPoint_eval (1 : TensorSemiring k F)
    dsimp only at hφ
    simp [← hφ]
  · obtain ⟨⟨φT, hφT⟩, hmaxT⟩ := isGreatest_spectralPoint_eval T
    obtain ⟨⟨φTs, hφTs⟩, hmaxTs⟩ := isGreatest_spectralPoint_eval (T ^ s)
    dsimp only at hφT hφTs
    refine le_antisymm ?_ ?_
    · rw [← hφTs, φTs.map_pow]
      exact pow_le_pow_left₀ (φTs.apply_nonneg T) (hmaxT ⟨φTs, rfl⟩) s
    · rw [← hφT, ← φT.map_pow]
      exact hmaxTs ⟨φT, rfl⟩

end RankAndSpectrum

/-! ### Private Non-Vacuity Witness -/

private instance instFactTwoLeTwo : Fact (2 ≤ 2) := ⟨le_rfl⟩

example : asymptoticRank (2 : TensorSemiring 2 ℚ) = 2 := by
  obtain ⟨⟨φ, hφ⟩, hmax⟩ := isGreatest_spectralPoint_eval (2 : TensorSemiring 2 ℚ)
  dsimp only at hφ
  have h2 : φ (2 : TensorSemiring 2 ℚ) = 2 := by simpa using φ.map_natCast 2
  refine le_antisymm ?_ ?_
  · rw [← hφ, h2]
  · rw [← h2]; exact hmax ⟨φ, rfl⟩

end OverField

end TensorSemiring

end PaperLib
