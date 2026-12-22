module

public import PaperLib.Computability.Halting.Completeness
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.NumberTheory.Dioph
public import TauCeti.Computability.RE

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.SumFourSquares

/-!
# Multivariate Existential Diophantine Sets and Computable Enumerability

This module develops existential polynomial definability over `ℕ` and `ℤ` on finite-tuple
carriers `Fin n → ℕ` and `Fin n → ℤ`, establishes exact equivalence with Mathlib's
type-indexed polynomial Diophantine predicate `Dioph`, proves positive-existential lattice
closure and Lagrange's four-square transfer between `ℕ` and `ℤ`, and establishes primitive
recursiveness of multivariate polynomial evaluation (reusing the integer `Primrec` operations
from `PaperLib.Computability.ComputableAnalysis.EffectiveEncoding`) together with computable
enumerability of Diophantine predicates, Matiyasevič's exponential graph witness, and explicit
non-Diophantine separation via the diagonal halting set.

## Main declarations

- `MvPolynomial.IsNatDiophantine`, `MvPolynomial.IsIntDiophantine`: existential polynomial
  definability on `Fin n → ℕ` and `Fin n → ℤ`, with `_def`, `_iff`, and `_congr` APIs.
- `MvPolynomial.isNatDiophantine_iff_dioph`: equivalence with Mathlib's `Dioph`, alongside
  zero loci, `∅`/`Set.univ`, `inter`, `union`, `preimage_comp`, and `proj_finAdd`.
- `MvPolynomial.natDiffTuple`, `MvPolynomial.isIntDiophantine_iff_preimage_natDiffTuple`,
  `MvPolynomial.IsIntDiophantine.preimage_natCast`,
  `MvPolynomial.isNatDiophantine_iff_image_natCast`,
  `MvPolynomial.exists_four_mul_poly_nonnegOrthant`,
  `MvPolynomial.isIntDiophantine_nonnegOrthant`: signed difference pullback and Lagrange
  four-square transfer between `ℕ` and `ℤ`.
- `Primrec.mvPolynomial_eval_int`, `Primrec.mvPolynomial_eval_nat`: primitive recursiveness of
  multivariate polynomial evaluation over `ℤ` and `ℕ`.
- `MvPolynomial.IsIntDiophantine.rePred`, `MvPolynomial.IsNatDiophantine.rePred`,
  `MvPolynomial.isNatDiophantine_powGraph`, `MvPolynomial.isIntDiophantine_image_powGraph`,
  `MvPolynomial.not_isNatDiophantine_diagonalHaltingCompl`,
  `MvPolynomial.not_isIntDiophantine_diagonalHaltingCompl`,
  `MvPolynomial.exists_nontrivial_isNatDiophantine`,
  `MvPolynomial.exists_nontrivial_isIntDiophantine`,
  `MvPolynomial.exists_not_isNatDiophantine`, `MvPolynomial.exists_not_isIntDiophantine`:
  computable enumerability, exponential graph witness, and separation witnesses.
-/

public section

namespace MvPolynomial

/-! ### Existential Diophantine sets over `ℕ` and `ℤ` -/

/-- A subset `S ⊆ (Fin n → ℕ)` is **existentially Diophantine over `ℕ`** if there exist a
witness arity `m : ℕ` and an integer polynomial `P ∈ MvPolynomial (Fin n ⊕ Fin m) ℤ` whose
existential natural-number zero locus cuts out `S`. -/
def IsNatDiophantine {n : ℕ} (S : Set (Fin n → ℕ)) : Prop :=
  ∃ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin m) ℤ), ∀ v : Fin n → ℕ,
    v ∈ S ↔ ∃ w : Fin m → ℕ,
      MvPolynomial.eval (Sum.elim (fun i ↦ (v i : ℤ)) (fun j ↦ (w j : ℤ))) P = 0

/-- Definitional unfolding of `MvPolynomial.IsNatDiophantine`. -/
theorem isNatDiophantine_def {n : ℕ} (S : Set (Fin n → ℕ)) :
    IsNatDiophantine S = ∃ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin m) ℤ), ∀ v : Fin n → ℕ,
      v ∈ S ↔ ∃ w : Fin m → ℕ,
        MvPolynomial.eval (Sum.elim (fun i ↦ (v i : ℤ)) (fun j ↦ (w j : ℤ))) P = 0 :=
  (rfl)

/-- Characterization of `MvPolynomial.IsNatDiophantine`. -/
@[grind =]
theorem isNatDiophantine_iff {n : ℕ} {S : Set (Fin n → ℕ)} :
    IsNatDiophantine S ↔ ∃ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin m) ℤ), ∀ v : Fin n → ℕ,
      v ∈ S ↔ ∃ w : Fin m → ℕ,
        MvPolynomial.eval (Sum.elim (fun i ↦ (v i : ℤ)) (fun j ↦ (w j : ℤ))) P = 0 :=
  Iff.rfl

/-- Pointwise membership equivalence transfers `MvPolynomial.IsNatDiophantine`. -/
theorem IsNatDiophantine.congr {n : ℕ} {S S' : Set (Fin n → ℕ)}
    (hS : IsNatDiophantine S) (h : ∀ v, v ∈ S ↔ v ∈ S') : IsNatDiophantine S' := by
  rwa [← Set.ext h]

/-- Pointwise membership equivalence preserves and reflects `MvPolynomial.IsNatDiophantine`. -/
theorem isNatDiophantine_congr {n : ℕ} {S S' : Set (Fin n → ℕ)}
    (h : ∀ v, v ∈ S ↔ v ∈ S') : IsNatDiophantine S ↔ IsNatDiophantine S' :=
  ⟨fun hS ↦ hS.congr h, fun hS' ↦ hS'.congr fun v ↦ (h v).symm⟩

/-- A subset `T ⊆ (Fin n → ℤ)` is **existentially Diophantine over `ℤ`** if there exist a
witness arity `m : ℕ` and an integer polynomial `P ∈ MvPolynomial (Fin n ⊕ Fin m) ℤ` whose
existential integer zero locus cuts out `T`. -/
def IsIntDiophantine {n : ℕ} (T : Set (Fin n → ℤ)) : Prop :=
  ∃ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin m) ℤ), ∀ x : Fin n → ℤ,
    x ∈ T ↔ ∃ y : Fin m → ℤ, MvPolynomial.eval (Sum.elim x y) P = 0

/-- Definitional unfolding of `MvPolynomial.IsIntDiophantine`. -/
theorem isIntDiophantine_def {n : ℕ} (T : Set (Fin n → ℤ)) :
    IsIntDiophantine T = ∃ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin m) ℤ), ∀ x : Fin n → ℤ,
      x ∈ T ↔ ∃ y : Fin m → ℤ, MvPolynomial.eval (Sum.elim x y) P = 0 :=
  (rfl)

/-- Characterization of `MvPolynomial.IsIntDiophantine`. -/
@[grind =]
theorem isIntDiophantine_iff {n : ℕ} {T : Set (Fin n → ℤ)} :
    IsIntDiophantine T ↔ ∃ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin m) ℤ), ∀ x : Fin n → ℤ,
      x ∈ T ↔ ∃ y : Fin m → ℤ, MvPolynomial.eval (Sum.elim x y) P = 0 :=
  Iff.rfl

/-- Pointwise membership equivalence transfers `MvPolynomial.IsIntDiophantine`. -/
theorem IsIntDiophantine.congr {n : ℕ} {T T' : Set (Fin n → ℤ)}
    (hT : IsIntDiophantine T) (h : ∀ x, x ∈ T ↔ x ∈ T') : IsIntDiophantine T' := by
  rwa [← Set.ext h]

/-- Pointwise membership equivalence preserves and reflects `MvPolynomial.IsIntDiophantine`. -/
theorem isIntDiophantine_congr {n : ℕ} {T T' : Set (Fin n → ℤ)}
    (h : ∀ x, x ∈ T ↔ x ∈ T') : IsIntDiophantine T ↔ IsIntDiophantine T' :=
  ⟨fun hT ↦ hT.congr h, fun hT' ↦ hT'.congr fun x ↦ (h x).symm⟩

/-! ### Equivalence with `Dioph` and positive-existential closure -/

private theorem isPoly_eval_mvPolynomial {α : Type*} (P : MvPolynomial α ℤ) :
    IsPoly (fun u : α → ℕ ↦ MvPolynomial.eval (fun i ↦ (u i : ℤ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using IsPoly.const c
  | add p q hp hq => convert hp.add hq using 1; ext u; exact MvPolynomial.eval_add
  | mul_X p i hp => convert hp.mul (IsPoly.proj i) using 1; ext u; simp

private theorem exists_finset_mvPolynomial_of_poly {n : ℕ} {β : Type} (p : Poly (Fin n ⊕ β)) :
    ∃ (B : Finset β) (P : MvPolynomial (Fin n ⊕ B) ℤ),
      ∀ (v : Fin n → ℕ) (t : β → ℕ),
        p (Sum.elim v t) =
          MvPolynomial.eval (Sum.elim (fun i ↦ (v i : ℤ)) (fun b : B ↦ (t b.val : ℤ))) P := by
  classical
  have hBin {B₁ B₂ : Finset β} {f g : Poly (Fin n ⊕ β)} {P₁ : MvPolynomial (Fin n ⊕ B₁) ℤ}
      {P₂ : MvPolynomial (Fin n ⊕ B₂) ℤ} {op : ℤ → ℤ → ℤ}
      {opP : MvPolynomial (Fin n ⊕ ↥(B₁ ∪ B₂)) ℤ → MvPolynomial (Fin n ⊕ ↥(B₁ ∪ B₂)) ℤ →
        MvPolynomial (Fin n ⊕ ↥(B₁ ∪ B₂)) ℤ}
      (hop : ∀ x Q₁ Q₂, MvPolynomial.eval x (opP Q₁ Q₂) =
        op (MvPolynomial.eval x Q₁) (MvPolynomial.eval x Q₂))
      (hP₁ : ∀ v t, f (Sum.elim v t) =
        MvPolynomial.eval (Sum.elim (fun i ↦ (v i : ℤ)) (fun b : B₁ ↦ (t b.val : ℤ))) P₁)
      (hP₂ : ∀ v t, g (Sum.elim v t) =
        MvPolynomial.eval (Sum.elim (fun i ↦ (v i : ℤ)) (fun b : B₂ ↦ (t b.val : ℤ))) P₂) :
      ∃ (B : Finset β) (P : MvPolynomial (Fin n ⊕ B) ℤ), ∀ v t,
        op (f (Sum.elim v t)) (g (Sum.elim v t)) =
          MvPolynomial.eval (Sum.elim (fun i ↦ (v i : ℤ)) (fun b : B ↦ (t b.val : ℤ))) P := by
    let ι₁ : Fin n ⊕ B₁ → Fin n ⊕ ↥(B₁ ∪ B₂) :=
      Sum.map id fun b ↦ ⟨b.val, Finset.mem_union_left B₂ b.property⟩
    let ι₂ : Fin n ⊕ B₂ → Fin n ⊕ ↥(B₁ ∪ B₂) :=
      Sum.map id fun b ↦ ⟨b.val, Finset.mem_union_right B₁ b.property⟩
    refine ⟨B₁ ∪ B₂, opP (MvPolynomial.rename ι₁ P₁) (MvPolynomial.rename ι₂ P₂), fun v t ↦ ?_⟩
    have he₁ : (Sum.elim (fun i ↦ (v i : ℤ)) fun b : ↥(B₁ ∪ B₂) ↦ (t b.val : ℤ)) ∘ ι₁ =
        Sum.elim (fun i ↦ (v i : ℤ)) fun b : B₁ ↦ (t b.val : ℤ) := by ext s; cases s <;> rfl
    have he₂ : (Sum.elim (fun i ↦ (v i : ℤ)) fun b : ↥(B₁ ∪ B₂) ↦ (t b.val : ℤ)) ∘ ι₂ =
        Sum.elim (fun i ↦ (v i : ℤ)) fun b : B₂ ↦ (t b.val : ℤ) := by ext s; cases s <;> rfl
    rw [hop, MvPolynomial.eval_rename, MvPolynomial.eval_rename, he₁, he₂, hP₁, hP₂]
  refine Poly.induction (C := fun p : Poly (Fin n ⊕ β) ↦
      ∃ (B : Finset β) (P : MvPolynomial (Fin n ⊕ B) ℤ), ∀ v t,
        p (Sum.elim v t) =
          MvPolynomial.eval (Sum.elim (fun i ↦ (v i : ℤ)) (fun b : B ↦ (t b.val : ℤ))) P)
    (fun s ↦ Sum.casesOn s (fun i ↦ ⟨∅, MvPolynomial.X (Sum.inl i), fun _ _ ↦ by simp⟩)
      fun b ↦ ⟨{b}, MvPolynomial.X (Sum.inr ⟨b, Finset.mem_singleton_self b⟩), fun _ _ ↦ by simp⟩)
    (fun c ↦ ⟨∅, MvPolynomial.C c, fun _ _ ↦ by simp⟩)
    (fun _ _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ hBin (fun _ _ _ ↦ map_sub _ _ _) h₁ h₂)
    (fun _ _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ hBin (fun _ _ _ ↦ map_mul _ _ _) h₁ h₂) p

/-- A subset `S ⊆ (Fin n → ℕ)` is existentially Diophantine via `MvPolynomial` over `ℕ` if and
only if it satisfies Mathlib's type-indexed polynomial Diophantine predicate `Dioph S`. -/
theorem isNatDiophantine_iff_dioph {n : ℕ} {S : Set (Fin n → ℕ)} :
    IsNatDiophantine S ↔ Dioph S := by
  classical
  constructor
  · rintro ⟨m, P, hP⟩
    refine ⟨Fin m, ⟨fun u ↦ MvPolynomial.eval (fun s ↦ (u s : ℤ)) P,
      isPoly_eval_mvPolynomial P⟩, fun v ↦ (hP v).trans (exists_congr fun w ↦ ?_)⟩
    have hEq : (fun s : Fin n ⊕ Fin m ↦ ((Sum.elim v w s : ℕ) : ℤ)) =
        Sum.elim (fun i ↦ (v i : ℤ)) (fun j ↦ (w j : ℤ)) := by ext s; cases s <;> rfl
    change _ ↔ MvPolynomial.eval (fun s ↦ ((Sum.elim v w s : ℕ) : ℤ)) P = 0
    rw [hEq]
  · rintro ⟨β, p, hp⟩
    obtain ⟨B, P, hB⟩ := exists_finset_mvPolynomial_of_poly p
    let e : Fin B.card ≃ B := B.equivFin.symm
    refine ⟨B.card, MvPolynomial.rename (Sum.map id e.symm) P, fun v ↦ (hp v).trans ?_⟩
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨fun j ↦ t (e j).val, ?_⟩
      rw [MvPolynomial.eval_rename]
      have hEq : (Sum.elim (fun i ↦ (v i : ℤ)) (fun j : Fin B.card ↦ (t (e j).val : ℤ)) ∘
          Sum.map id e.symm) =
          Sum.elim (fun i ↦ (v i : ℤ)) (fun b : B ↦ (t b.val : ℤ)) := by ext s; cases s <;> simp
      rw [hEq, ← hB v t]; exact ht
    · rintro ⟨w, hw⟩
      let t : β → ℕ := fun b ↦ if hb : b ∈ B then w (e.symm ⟨b, hb⟩) else 0
      refine ⟨t, ?_⟩
      rw [hB v t]; rw [MvPolynomial.eval_rename] at hw
      have hEq : Sum.elim (fun i ↦ (v i : ℤ)) (fun b : B ↦ (t b.val : ℤ)) =
          Sum.elim (fun i ↦ (v i : ℤ)) (fun j ↦ (w j : ℤ)) ∘ Sum.map id e.symm := by
        ext s; rcases s with i | ⟨b, hb⟩; · rfl
        simp [t]
      rwa [hEq]

/-- For every integer polynomial `P ∈ MvPolynomial (Fin n) ℤ`, its affine natural-number zero
locus `{v : Fin n → ℕ | P(v) = 0}` is existentially Diophantine over `ℕ`. -/
theorem isNatDiophantine_zeroLocus {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    IsNatDiophantine {v : Fin n → ℕ | MvPolynomial.eval (fun i ↦ (v i : ℤ)) P = 0} := by
  refine ⟨0, MvPolynomial.rename Sum.inl P, fun v ↦ ?_⟩
  have hEq (w : Fin 0 → ℕ) :
      (Sum.elim (fun i ↦ (v i : ℤ)) (fun j ↦ (w j : ℤ)) ∘ Sum.inl) = fun i ↦ (v i : ℤ) := rfl
  simp only [Set.mem_ofPred_eq, MvPolynomial.eval_rename, hEq]
  exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- For every integer polynomial `P ∈ MvPolynomial (Fin n) ℤ`, its affine integer zero locus
`{x : Fin n → ℤ | P(x) = 0}` is existentially Diophantine over `ℤ`. -/
theorem isIntDiophantine_zeroLocus {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    IsIntDiophantine {x : Fin n → ℤ | MvPolynomial.eval x P = 0} := by
  refine ⟨0, MvPolynomial.rename Sum.inl P, fun x ↦ ?_⟩
  have hEq (y : Fin 0 → ℤ) : (Sum.elim x y ∘ Sum.inl) = x := rfl
  simp only [Set.mem_ofPred_eq, MvPolynomial.eval_rename, hEq]
  exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The empty subset of `Fin n → ℕ` is existentially Diophantine over `ℕ`. -/
theorem isNatDiophantine_empty {n : ℕ} : IsNatDiophantine (∅ : Set (Fin n → ℕ)) :=
  (isNatDiophantine_zeroLocus (1 : MvPolynomial (Fin n) ℤ)).congr fun _ ↦ by simp

/-- The full ambient space `Set.univ : Set (Fin n → ℕ)` is existentially Diophantine over `ℕ`. -/
theorem isNatDiophantine_univ {n : ℕ} : IsNatDiophantine (Set.univ : Set (Fin n → ℕ)) :=
  (isNatDiophantine_zeroLocus (0 : MvPolynomial (Fin n) ℤ)).congr fun _ ↦ by simp

/-- The empty subset of `Fin n → ℤ` is existentially Diophantine over `ℤ`. -/
theorem isIntDiophantine_empty {n : ℕ} : IsIntDiophantine (∅ : Set (Fin n → ℤ)) :=
  (isIntDiophantine_zeroLocus (1 : MvPolynomial (Fin n) ℤ)).congr fun _ ↦ by simp

/-- The full ambient space `Set.univ : Set (Fin n → ℤ)` is existentially Diophantine over `ℤ`. -/
theorem isIntDiophantine_univ {n : ℕ} : IsIntDiophantine (Set.univ : Set (Fin n → ℤ)) :=
  (isIntDiophantine_zeroLocus (0 : MvPolynomial (Fin n) ℤ)).congr fun _ ↦ by simp

private theorem natCast_fin_append {m₁ m₂ : ℕ} (w₁ : Fin m₁ → ℕ) (w₂ : Fin m₂ → ℕ) :
    (fun k ↦ ((Fin.append (α := ℕ) w₁ w₂ k : ℕ) : ℤ)) =
      Fin.append (fun j ↦ (w₁ j : ℤ)) (fun j ↦ (w₂ j : ℤ)) := by
  ext k; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k <;> simp

private theorem sumElim_append_left {α : Type*} {n m₁ m₂ : ℕ}
    (x : Fin n → α) (y₁ : Fin m₁ → α) (y₂ : Fin m₂ → α) :
    Sum.elim x (Fin.append y₁ y₂) ∘ Sum.map id (Fin.castAdd m₂) = Sum.elim x y₁ := by
  ext s; rcases s with i | j <;> simp

private theorem sumElim_append_right {α : Type*} {n m₁ m₂ : ℕ}
    (x : Fin n → α) (y₁ : Fin m₁ → α) (y₂ : Fin m₂ → α) :
    Sum.elim x (Fin.append y₁ y₂) ∘ Sum.map id (Fin.natAdd m₁) = Sum.elim x y₂ := by
  ext s; rcases s with i | j <;> simp

private theorem sumElim_castAdd {α : Type*} {n m₁ m₂ : ℕ}
    (x : Fin n → α) (y : Fin (m₁ + m₂) → α) :
    Sum.elim x y ∘ Sum.map id (Fin.castAdd m₂) = Sum.elim x (fun j ↦ y (Fin.castAdd m₂ j)) := by
  ext s; rcases s with i | j <;> rfl

private theorem sumElim_natAdd {α : Type*} {n m₁ m₂ : ℕ}
    (x : Fin n → α) (y : Fin (m₁ + m₂) → α) :
    Sum.elim x y ∘ Sum.map id (Fin.natAdd m₁) = Sum.elim x (fun j ↦ y (Fin.natAdd m₁ j)) := by
  ext s; rcases s with i | j <;> rfl

/-- Existentially Diophantine subsets over `ℤ` are closed under binary intersection, witnessed
by the sum of squares `P₁ ^ 2 + P₂ ^ 2` on `Fin (m₁ + m₂)`. -/
theorem IsIntDiophantine.inter {n : ℕ} {T₁ T₂ : Set (Fin n → ℤ)}
    (hT₁ : IsIntDiophantine T₁) (hT₂ : IsIntDiophantine T₂) :
    IsIntDiophantine (T₁ ∩ T₂) := by
  obtain ⟨m₁, P₁, hP₁⟩ := hT₁; obtain ⟨m₂, P₂, hP₂⟩ := hT₂
  let Q₁ := MvPolynomial.rename (Sum.map id (Fin.castAdd m₂)) P₁
  let Q₂ := MvPolynomial.rename (Sum.map id (Fin.natAdd m₁)) P₂
  refine ⟨m₁ + m₂, Q₁ ^ 2 + Q₂ ^ 2, fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, hP₁, hP₂, map_add, map_pow, sq_add_sq_eq_zero,
    Q₁, Q₂, MvPolynomial.eval_rename]
  exact ⟨fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦
      ⟨Fin.append y₁ y₂, by rwa [sumElim_append_left], by rwa [sumElim_append_right]⟩,
    fun ⟨y, hy₁, hy₂⟩ ↦
      ⟨⟨fun j ↦ y (Fin.castAdd m₂ j), by rwa [← sumElim_castAdd]⟩,
        ⟨fun j ↦ y (Fin.natAdd m₁ j), by rwa [← sumElim_natAdd]⟩⟩⟩

/-- Existentially Diophantine subsets over `ℕ` are closed under binary intersection, witnessed
by the sum of squares `P₁ ^ 2 + P₂ ^ 2` on `Fin (m₁ + m₂)`. -/
theorem IsNatDiophantine.inter {n : ℕ} {S₁ S₂ : Set (Fin n → ℕ)}
    (hS₁ : IsNatDiophantine S₁) (hS₂ : IsNatDiophantine S₂) :
    IsNatDiophantine (S₁ ∩ S₂) := by
  obtain ⟨m₁, P₁, hP₁⟩ := hS₁; obtain ⟨m₂, P₂, hP₂⟩ := hS₂
  let Q₁ := MvPolynomial.rename (Sum.map id (Fin.castAdd m₂)) P₁
  let Q₂ := MvPolynomial.rename (Sum.map id (Fin.natAdd m₁)) P₂
  refine ⟨m₁ + m₂, Q₁ ^ 2 + Q₂ ^ 2, fun v ↦ ?_⟩
  simp only [Set.mem_inter_iff, hP₁, hP₂, map_add, map_pow, sq_add_sq_eq_zero,
    Q₁, Q₂, MvPolynomial.eval_rename]
  constructor
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    exact ⟨Fin.append (α := ℕ) w₁ w₂, by rwa [natCast_fin_append, sumElim_append_left],
      by rwa [natCast_fin_append, sumElim_append_right]⟩
  · rintro ⟨w, hw₁, hw₂⟩
    rw [sumElim_castAdd] at hw₁; rw [sumElim_natAdd] at hw₂
    exact ⟨⟨fun j ↦ w (Fin.castAdd m₂ j), hw₁⟩, ⟨fun j ↦ w (Fin.natAdd m₁ j), hw₂⟩⟩

/-- Existentially Diophantine subsets over `ℤ` are closed under binary union, witnessed by the
product `P₁ * P₂` on `Fin (m₁ + m₂)`. -/
theorem IsIntDiophantine.union {n : ℕ} {T₁ T₂ : Set (Fin n → ℤ)}
    (hT₁ : IsIntDiophantine T₁) (hT₂ : IsIntDiophantine T₂) :
    IsIntDiophantine (T₁ ∪ T₂) := by
  obtain ⟨m₁, P₁, hP₁⟩ := hT₁; obtain ⟨m₂, P₂, hP₂⟩ := hT₂
  let Q₁ := MvPolynomial.rename (Sum.map id (Fin.castAdd m₂)) P₁
  let Q₂ := MvPolynomial.rename (Sum.map id (Fin.natAdd m₁)) P₂
  refine ⟨m₁ + m₂, Q₁ * Q₂, fun x ↦ ?_⟩
  simp only [Set.mem_union, hP₁, hP₂, map_mul, mul_eq_zero, Q₁, Q₂, MvPolynomial.eval_rename]
  exact ⟨fun h ↦ h.elim (fun ⟨y₁, hy₁⟩ ↦ ⟨Fin.append y₁ 0, Or.inl (by rwa [sumElim_append_left])⟩)
      fun ⟨y₂, hy₂⟩ ↦ ⟨Fin.append 0 y₂, Or.inr (by rwa [sumElim_append_right])⟩,
    fun ⟨y, h⟩ ↦ h.elim
      (fun hy₁ ↦ Or.inl ⟨fun j ↦ y (Fin.castAdd m₂ j), by rwa [← sumElim_castAdd]⟩)
      fun hy₂ ↦ Or.inr ⟨fun j ↦ y (Fin.natAdd m₁ j), by rwa [← sumElim_natAdd]⟩⟩

/-- Existentially Diophantine subsets over `ℕ` are closed under binary union, witnessed by the
product `P₁ * P₂` on `Fin (m₁ + m₂)`. -/
theorem IsNatDiophantine.union {n : ℕ} {S₁ S₂ : Set (Fin n → ℕ)}
    (hS₁ : IsNatDiophantine S₁) (hS₂ : IsNatDiophantine S₂) :
    IsNatDiophantine (S₁ ∪ S₂) := by
  obtain ⟨m₁, P₁, hP₁⟩ := hS₁; obtain ⟨m₂, P₂, hP₂⟩ := hS₂
  let Q₁ := MvPolynomial.rename (Sum.map id (Fin.castAdd m₂)) P₁
  let Q₂ := MvPolynomial.rename (Sum.map id (Fin.natAdd m₁)) P₂
  refine ⟨m₁ + m₂, Q₁ * Q₂, fun v ↦ ?_⟩
  simp only [Set.mem_union, hP₁, hP₂, map_mul, mul_eq_zero, Q₁, Q₂, MvPolynomial.eval_rename]
  constructor
  · rintro (⟨w₁, hw₁⟩ | ⟨w₂, hw₂⟩)
    · exact ⟨Fin.append (α := ℕ) w₁ 0, Or.inl (by rwa [natCast_fin_append, sumElim_append_left])⟩
    · exact ⟨Fin.append (α := ℕ) 0 w₂, Or.inr (by rwa [natCast_fin_append, sumElim_append_right])⟩
  · rintro ⟨w, hw₁ | hw₂⟩
    · rw [sumElim_castAdd] at hw₁; exact Or.inl ⟨fun j ↦ w (Fin.castAdd m₂ j), hw₁⟩
    · rw [sumElim_natAdd] at hw₂; exact Or.inr ⟨fun j ↦ w (Fin.natAdd m₁ j), hw₂⟩

/-- Pulling back an existentially Diophantine subset `S ⊆ (Fin n → ℕ)` along coordinate
precomposition `u ↦ u ∘ σ` (`σ : Fin n → Fin k`) preserves `MvPolynomial.IsNatDiophantine`. -/
theorem IsNatDiophantine.preimage_comp {n k : ℕ} {S : Set (Fin n → ℕ)}
    (hS : IsNatDiophantine S) (σ : Fin n → Fin k) :
    IsNatDiophantine ((fun u : Fin k → ℕ ↦ u ∘ σ) ⁻¹' S) := by
  obtain ⟨m, P, hP⟩ := hS
  refine ⟨m, MvPolynomial.rename (Sum.map σ id) P, fun u ↦ ?_⟩
  simp only [Set.mem_preimage, hP, MvPolynomial.eval_rename]
  refine exists_congr fun w ↦ ?_
  have hEq : (Sum.elim (fun i ↦ (u i : ℤ)) (fun j ↦ (w j : ℤ)) ∘ Sum.map σ id) =
      Sum.elim (fun i ↦ (u (σ i) : ℤ)) (fun j ↦ (w j : ℤ)) := by ext s; cases s <;> rfl
  rw [hEq]; rfl

/-- Pulling back an existentially Diophantine subset `T ⊆ (Fin n → ℤ)` along coordinate
precomposition `z ↦ z ∘ σ` (`σ : Fin n → Fin k`) preserves `MvPolynomial.IsIntDiophantine`. -/
theorem IsIntDiophantine.preimage_comp {n k : ℕ} {T : Set (Fin n → ℤ)}
    (hT : IsIntDiophantine T) (σ : Fin n → Fin k) :
    IsIntDiophantine ((fun z : Fin k → ℤ ↦ z ∘ σ) ⁻¹' T) := by
  obtain ⟨m, P, hP⟩ := hT
  refine ⟨m, MvPolynomial.rename (Sum.map σ id) P, fun z ↦ ?_⟩
  simp only [Set.mem_preimage, hP, MvPolynomial.eval_rename]
  refine exists_congr fun y ↦ ?_
  have hEq : (Sum.elim z y ∘ Sum.map σ id) = Sum.elim (z ∘ σ) y := by ext s; cases s <;> rfl
  rw [hEq]

private def projIndexMap (n k m : ℕ) : Fin (n + k) ⊕ Fin m → Fin n ⊕ Fin (k + m) :=
  Sum.elim (Fin.addCases Sum.inl fun i ↦ Sum.inr (Fin.castAdd m i))
    fun j ↦ Sum.inr (Fin.natAdd k j)

private theorem sumElim_comp_projIndexMap {α : Type*} {n k m : ℕ}
    (x : Fin n → α) (z : Fin k → α) (y : Fin m → α) :
    Sum.elim x (Fin.append z y) ∘ projIndexMap n k m = Sum.elim (Fin.append x z) y := by
  ext s; rcases s with idx | j
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx <;> simp [projIndexMap]
  · simp [projIndexMap]

private theorem sumElim_split_projIndexMap {α : Type*} {n k m : ℕ}
    (x : Fin n → α) (zy : Fin (k + m) → α) :
    Sum.elim (Fin.append x fun i ↦ zy (Fin.castAdd m i)) (fun j ↦ zy (Fin.natAdd k j)) =
      Sum.elim x zy ∘ projIndexMap n k m := by
  ext s; rcases s with idx | j
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx <;> simp [projIndexMap]
  · simp [projIndexMap]

/-- Existential projection of an existentially Diophantine subset `V ⊆ (Fin (n + k) → ℤ)` along
the last `k` coordinates via `Fin.append` is existentially Diophantine over `ℤ`. -/
theorem IsIntDiophantine.proj_finAdd {n k : ℕ} {V : Set (Fin (n + k) → ℤ)}
    (hV : IsIntDiophantine V) :
    IsIntDiophantine {x : Fin n → ℤ | ∃ z : Fin k → ℤ, Fin.append x z ∈ V} := by
  obtain ⟨m, P, hP⟩ := hV
  refine ⟨k + m, MvPolynomial.rename (projIndexMap n k m) P, fun x ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hP, MvPolynomial.eval_rename]
  exact ⟨fun ⟨z, y, hy⟩ ↦ ⟨Fin.append z y, by rwa [sumElim_comp_projIndexMap]⟩,
    fun ⟨zy, hzy⟩ ↦ ⟨fun i ↦ zy (Fin.castAdd m i), fun j ↦ zy (Fin.natAdd k j),
      by rwa [sumElim_split_projIndexMap]⟩⟩

/-- Existential projection of an existentially Diophantine subset `U ⊆ (Fin (n + k) → ℕ)` along
the last `k` coordinates via `Fin.append` is existentially Diophantine over `ℕ`. -/
theorem IsNatDiophantine.proj_finAdd {n k : ℕ} {U : Set (Fin (n + k) → ℕ)}
    (hU : IsNatDiophantine U) :
    IsNatDiophantine {v : Fin n → ℕ | ∃ u : Fin k → ℕ, Fin.append v u ∈ U} := by
  obtain ⟨m, P, hP⟩ := hU
  refine ⟨k + m, MvPolynomial.rename (projIndexMap n k m) P, fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hP, MvPolynomial.eval_rename]
  constructor
  · rintro ⟨u, w, hw⟩
    exact ⟨Fin.append (α := ℕ) u w,
      by rwa [natCast_fin_append, sumElim_comp_projIndexMap, ← natCast_fin_append]⟩
  · rintro ⟨uw, huw⟩
    refine ⟨fun i ↦ uw (Fin.castAdd m i), fun j ↦ uw (Fin.natAdd k j), ?_⟩
    rw [natCast_fin_append]
    exact (sumElim_split_projIndexMap (fun j ↦ (v j : ℤ)) (fun j ↦ (uw j : ℤ))) ▸ huw

/-! ### Lagrange four-square transfer between `ℕ` and `ℤ` -/

/-- Signed difference map sending `u : Fin (n + n) → ℕ` to the integer tuple
`i ↦ (u (Fin.castAdd n i) : ℤ) - (u (Fin.natAdd n i) : ℤ)`. -/
def natDiffTuple {n : ℕ} (u : Fin (n + n) → ℕ) : Fin n → ℤ :=
  fun i ↦ (u (Fin.castAdd n i) : ℤ) - (u (Fin.natAdd n i) : ℤ)

/-- Definitional unfolding of `MvPolynomial.natDiffTuple`. -/
theorem natDiffTuple_def {n : ℕ} (u : Fin (n + n) → ℕ) :
    natDiffTuple u = fun i ↦ (u (Fin.castAdd n i) : ℤ) - (u (Fin.natAdd n i) : ℤ) :=
  (rfl)

/-- Coordinatewise evaluation of `MvPolynomial.natDiffTuple`. -/
@[simp, grind =]
theorem natDiffTuple_apply {n : ℕ} (u : Fin (n + n) → ℕ) (i : Fin n) :
    natDiffTuple u i = (u (Fin.castAdd n i) : ℤ) - (u (Fin.natAdd n i) : ℤ) :=
  (rfl)

private theorem natDiffTuple_append {n : ℕ} (a b : Fin n → ℕ) (i : Fin n) :
    natDiffTuple (Fin.append a b) i = (a i : ℤ) - (b i : ℤ) := by
  rw [natDiffTuple_apply, Fin.append_left, Fin.append_right]

private theorem nonneg_iff_exists_fin4_sq_sum (z : ℤ) :
    0 ≤ z ↔ ∃ t : Fin 4 → ℤ, ∑ r : Fin 4, t r ^ 2 = z := by
  constructor
  · intro hz
    lift z to ℕ using hz
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares z
    let t : Fin 4 → ℤ := fun r ↦
      if r = 0 then a else if r = 1 then b else if r = 2 then c else d
    refine ⟨t, ?_⟩; rw [Fin.sum_univ_four]; dsimp [t]; exact_mod_cast h
  · rintro ⟨t, rfl⟩; exact Finset.sum_nonneg fun r _ ↦ sq_nonneg (t r)

private def fourSqEquiv (n : ℕ) : Fin n × Fin 4 ≃ Fin (4 * n) :=
  (Equiv.prodComm (Fin n) (Fin 4)).trans finProdFinEquiv

private theorem exists_nat_sub_nat (z : ℤ) : ∃ a b : ℕ, (a : ℤ) - (b : ℤ) = z := by
  cases z with
  | ofNat a => exact ⟨a, 0, by simp⟩
  | negSucc a => exact ⟨0, a + 1, by omega⟩

/-- The nonnegative orthant `{x : Fin n → ℤ | ∀ i, 0 ≤ x i}` is cut out over `ℤ` by a single
polynomial in `4 * n` existential witness variables via Lagrange's four-square theorem. -/
theorem exists_four_mul_poly_nonnegOrthant (n : ℕ) :
    ∃ P : MvPolynomial (Fin n ⊕ Fin (4 * n)) ℤ, ∀ x : Fin n → ℤ,
      (∀ i : Fin n, 0 ≤ x i) ↔
        ∃ y : Fin (4 * n) → ℤ, MvPolynomial.eval (Sum.elim x y) P = 0 := by
  let e := fourSqEquiv n
  let P : MvPolynomial (Fin n ⊕ Fin (4 * n)) ℤ :=
    ∑ i : Fin n,
      (MvPolynomial.X (Sum.inl i) - ∑ r : Fin 4, MvPolynomial.X (Sum.inr (e (i, r))) ^ 2) ^ 2
  refine ⟨P, fun x ↦ ?_⟩
  have heval (y : Fin (4 * n) → ℤ) :
      MvPolynomial.eval (Sum.elim x y) P = 0 ↔
        ∀ i : Fin n, x i = ∑ r : Fin 4, y (e (i, r)) ^ 2 := by
    simp only [P, map_sum, map_pow, map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]; simp [sub_eq_zero]
  constructor
  · intro hx
    choose t ht using fun i : Fin n ↦ (nonneg_iff_exists_fin4_sq_sum (x i)).1 (hx i)
    exact ⟨fun k ↦ t (e.symm k).1 (e.symm k).2, (heval _).2 fun i ↦ by simp [← ht i]⟩
  · rintro ⟨y, hy⟩ i
    rw [(heval y).1 hy i]; exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _

/-- The nonnegative orthant `{x : Fin n → ℤ | ∀ i, 0 ≤ x i}` is existentially Diophantine
over `ℤ`. -/
theorem isIntDiophantine_nonnegOrthant (n : ℕ) :
    IsIntDiophantine {x : Fin n → ℤ | ∀ i : Fin n, 0 ≤ x i} :=
  let ⟨P, hP⟩ := exists_four_mul_poly_nonnegOrthant n
  ⟨4 * n, P, hP⟩

private noncomputable def witDiffSubst {k n m : ℕ}
    (φ : Fin n → MvPolynomial (Fin k ⊕ Fin (m + m)) ℤ) :
    Fin n ⊕ Fin m → MvPolynomial (Fin k ⊕ Fin (m + m)) ℤ :=
  Sum.elim φ fun j ↦ MvPolynomial.X (Sum.inr (Fin.castAdd m j)) -
    MvPolynomial.X (Sum.inr (Fin.natAdd m j))

private theorem exists_natDiff_eval_eq_zero {k n m : ℕ} {f : (Fin k → ℕ) → Fin n → ℤ}
    (φ : Fin n → MvPolynomial (Fin k ⊕ Fin (m + m)) ℤ)
    (hφ : ∀ (u : Fin k → ℕ) (w : Fin (m + m) → ℕ) (i : Fin n),
      MvPolynomial.eval (Sum.elim (fun r ↦ (u r : ℤ)) (fun j ↦ (w j : ℤ))) (φ i) = f u i)
    (P : MvPolynomial (Fin n ⊕ Fin m) ℤ) (u : Fin k → ℕ) :
    (∃ y : Fin m → ℤ, MvPolynomial.eval (Sum.elim (f u) y) P = 0) ↔
      ∃ w : Fin (m + m) → ℕ,
        MvPolynomial.eval (Sum.elim (fun r ↦ (u r : ℤ)) (fun j ↦ (w j : ℤ)))
          (MvPolynomial.eval₂ MvPolynomial.C (witDiffSubst φ) P) = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    choose a b hab using fun j ↦ exists_nat_sub_nat (y j)
    let w : Fin (m + m) → ℕ := Fin.append a b
    refine ⟨w, ?_⟩; rw [← MvPolynomial.eval_assoc]
    have hEq : (MvPolynomial.eval
          (Sum.elim (fun r ↦ (u r : ℤ)) (fun j ↦ (w j : ℤ))) ∘ witDiffSubst φ) =
        Sum.elim (f u) y := by
      ext s; rcases s with i | j; · exact hφ u w i
      simp only [Function.comp_apply, witDiffSubst, Sum.elim_inr, map_sub, MvPolynomial.eval_X,
        w, Fin.append_left, Fin.append_right, hab j]
    rw [hEq, hy]
  · rintro ⟨w, hw⟩
    refine ⟨natDiffTuple w, ?_⟩; rw [← MvPolynomial.eval_assoc] at hw
    have hEq : (MvPolynomial.eval
          (Sum.elim (fun r ↦ (u r : ℤ)) (fun j ↦ (w j : ℤ))) ∘ witDiffSubst φ) =
        Sum.elim (f u) (natDiffTuple w) := by
      ext s; rcases s with i | j; · exact hφ u w i
      simp [witDiffSubst]
    rwa [hEq] at hw

/-- Nonnegative trace: pulling back an existentially Diophantine subset `T ⊆ (Fin n → ℤ)` along
the canonical coordinatewise cast `(Fin n → ℕ) → (Fin n → ℤ)` yields an existentially
Diophantine subset over `ℕ`. -/
theorem IsIntDiophantine.preimage_natCast {n : ℕ} {T : Set (Fin n → ℤ)}
    (hT : IsIntDiophantine T) :
    IsNatDiophantine ((fun (v : Fin n → ℕ) i ↦ (v i : ℤ)) ⁻¹' T) := by
  obtain ⟨m, P, hP⟩ := hT
  refine ⟨m + m, MvPolynomial.eval₂ MvPolynomial.C
    (witDiffSubst fun i ↦ MvPolynomial.X (Sum.inl i)) P, fun v ↦ ?_⟩
  simp only [Set.mem_preimage]
  exact (hP _).trans (exists_natDiff_eval_eq_zero (f := fun v i ↦ (v i : ℤ))
    (fun i ↦ MvPolynomial.X (Sum.inl i)) (fun _ _ _ ↦ by simp) P v)

private theorem IsNatDiophantine.image_natCast {n : ℕ} {S : Set (Fin n → ℕ)}
    (hS : IsNatDiophantine S) :
    IsIntDiophantine ((fun (v : Fin n → ℕ) i ↦ (v i : ℤ)) '' S) := by
  obtain ⟨m, P, hP⟩ := hS
  let e₁ := fourSqEquiv n; let e₂ := fourSqEquiv m
  let inlW : Fin (4 * n) → Fin (4 * n + 4 * m) := Fin.castAdd (4 * m)
  let inrW : Fin (4 * m) → Fin (4 * n + 4 * m) := Fin.natAdd (4 * n)
  let σ : Fin n ⊕ Fin m → MvPolynomial (Fin n ⊕ Fin (4 * n + 4 * m)) ℤ :=
    Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl i))
      (fun j ↦ ∑ r : Fin 4, MvPolynomial.X (Sum.inr (inrW (e₂ (j, r)))) ^ 2)
  let Q : MvPolynomial (Fin n ⊕ Fin (4 * n + 4 * m)) ℤ :=
    (MvPolynomial.eval₂ MvPolynomial.C σ P) ^ 2 +
      ∑ i : Fin n,
        (MvPolynomial.X (Sum.inl i) -
          ∑ r : Fin 4, MvPolynomial.X (Sum.inr (inlW (e₁ (i, r)))) ^ 2) ^ 2
  refine ⟨4 * n + 4 * m, Q, fun x ↦ ?_⟩
  have hQ (y : Fin (4 * n + 4 * m) → ℤ) :
      MvPolynomial.eval (Sum.elim x y) Q = 0 ↔
        MvPolynomial.eval (Sum.elim x y) (MvPolynomial.eval₂ MvPolynomial.C σ P) = 0 ∧
          ∀ i : Fin n, x i = ∑ r : Fin 4, y (inlW (e₁ (i, r))) ^ 2 := by
    simp only [Q, map_add, map_pow, map_sum, map_sub, MvPolynomial.eval_X, Sum.elim_inl,
      Sum.elim_inr]
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      sq_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
    simp [sub_eq_zero]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw⟩ := (hP v).1 hv
    choose ta hta using fun i : Fin n ↦
      (nonneg_iff_exists_fin4_sq_sum (v i : ℤ)).1 (Nat.cast_nonneg (v i))
    choose tb htb using fun j : Fin m ↦
      (nonneg_iff_exists_fin4_sq_sum (w j : ℤ)).1 (Nat.cast_nonneg (w j))
    let ya : Fin (4 * n) → ℤ := fun k ↦ ta (e₁.symm k).1 (e₁.symm k).2
    let yb : Fin (4 * m) → ℤ := fun k ↦ tb (e₂.symm k).1 (e₂.symm k).2
    refine ⟨Fin.append ya yb, (hQ _).2 ⟨?_, fun i ↦ by simp [inlW, ya, hta i]⟩⟩
    rw [← MvPolynomial.eval_assoc]
    have hEq : (MvPolynomial.eval (Sum.elim (fun i ↦ (v i : ℤ)) (Fin.append ya yb)) ∘ σ) =
        Sum.elim (fun i ↦ (v i : ℤ)) (fun j ↦ (w j : ℤ)) := by
      ext s; rcases s with i | j; · simp [σ]
      simp [σ, inrW, yb, htb j]
    rw [hEq, hw]
  · rintro ⟨y, hy⟩
    obtain ⟨hP0, hx⟩ := (hQ y).1 hy
    have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun i ↦ by
      rw [hx i]; exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _
    let v : Fin n → ℕ := fun i ↦ (x i).toNat
    have hvx : (fun i ↦ (v i : ℤ)) = x := funext fun i ↦ Int.toNat_of_nonneg (hx_nn i)
    let w : Fin m → ℕ := fun j ↦ (∑ r : Fin 4, y (inrW (e₂ (j, r))) ^ 2).toNat
    have hw_cast (j : Fin m) : (w j : ℤ) = ∑ r : Fin 4, y (inrW (e₂ (j, r))) ^ 2 :=
      Int.toNat_of_nonneg (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
    refine ⟨v, (hP v).2 ⟨w, ?_⟩, hvx⟩
    rw [← MvPolynomial.eval_assoc] at hP0
    have hEq : (MvPolynomial.eval (Sum.elim x y) ∘ σ) =
        Sum.elim (fun i ↦ (v i : ℤ)) (fun j ↦ (w j : ℤ)) := by
      ext s; rcases s with i | j; · simp [σ, hvx]
      simp [σ, hw_cast j]
    rwa [hEq] at hP0

/-- **Lagrange Four-Square Embedding**: a subset `S ⊆ (Fin n → ℕ)` is existentially Diophantine
over `ℕ` if and only if its canonical cast image in `Fin n → ℤ` is existentially Diophantine
over `ℤ`. -/
theorem isNatDiophantine_iff_image_natCast {n : ℕ} {S : Set (Fin n → ℕ)} :
    IsNatDiophantine S ↔
      IsIntDiophantine ((fun (v : Fin n → ℕ) i ↦ (v i : ℤ)) '' S) := by
  refine ⟨IsNatDiophantine.image_natCast, fun hImg ↦ ?_⟩
  have hinj : Function.Injective (fun (v : Fin n → ℕ) i ↦ (v i : ℤ)) :=
    fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i)
  exact hImg.preimage_natCast.congr fun v ↦ by rw [Set.preimage_image_eq S hinj]

/-- **Difference Pullback Equivalence**: a subset `T ⊆ (Fin n → ℤ)` is existentially Diophantine
over `ℤ` if and only if its signed-difference pullback `natDiffTuple ⁻¹' T ⊆ (Fin (n + n) → ℕ)`
is existentially Diophantine over `ℕ`. -/
theorem isIntDiophantine_iff_preimage_natDiffTuple {n : ℕ} {T : Set (Fin n → ℤ)} :
    IsIntDiophantine T ↔ IsNatDiophantine (natDiffTuple ⁻¹' T) := by
  constructor
  · rintro ⟨m, P, hP⟩
    let φ : Fin n → MvPolynomial (Fin (n + n) ⊕ Fin (m + m)) ℤ := fun i ↦
      MvPolynomial.X (Sum.inl (Fin.castAdd n i)) - MvPolynomial.X (Sum.inl (Fin.natAdd n i))
    refine ⟨m + m, MvPolynomial.eval₂ MvPolynomial.C (witDiffSubst φ) P, fun u ↦ ?_⟩
    simp only [Set.mem_preimage]
    exact (hP (natDiffTuple u)).trans
      (exists_natDiff_eval_eq_zero (f := natDiffTuple) φ (fun _ _ _ ↦ by simp [φ]) P u)
  · intro hNat
    have hPull := hNat.image_natCast.preimage_comp (Fin.natAdd n : Fin (n + n) → Fin (n + (n + n)))
    let Pdiff : MvPolynomial (Fin (n + (n + n))) ℤ :=
      ∑ i : Fin n,
        (MvPolynomial.X (Fin.castAdd (n + n) i) -
          (MvPolynomial.X (Fin.natAdd n (Fin.castAdd n i)) -
            MvPolynomial.X (Fin.natAdd n (Fin.natAdd n i)))) ^ 2
    refine (hPull.inter (isIntDiophantine_zeroLocus Pdiff)).proj_finAdd.congr fun x ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Pdiff, map_sum,
      map_pow, map_sub, MvPolynomial.eval_X]
    constructor
    · rintro ⟨z, ⟨u, huT, huz⟩, hPz⟩
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hPz
      have hx_eq : x = natDiffTuple u := by
        ext i
        have hi := sq_eq_zero_iff.1 (hPz i (Finset.mem_univ i))
        have h1 : Fin.append x z (Fin.castAdd (n + n) i) = x i := Fin.append_left x z i
        have h2 : Fin.append x z (Fin.natAdd n (Fin.castAdd n i)) = (u (Fin.castAdd n i) : ℤ) :=
          (congrFun huz (Fin.castAdd n i)).symm
        have h3 : Fin.append x z (Fin.natAdd n (Fin.natAdd n i)) = (u (Fin.natAdd n i) : ℤ) :=
          (congrFun huz (Fin.natAdd n i)).symm
        rwa [h1, h2, h3, sub_eq_zero] at hi
      rwa [hx_eq]
    · intro hxT
      choose a b hab using fun i ↦ exists_nat_sub_nat (x i)
      let u : Fin (n + n) → ℕ := Fin.append a b
      have hu_diff : natDiffTuple u = x := funext fun i ↦ by rw [natDiffTuple_append, hab i]
      let z : Fin (n + n) → ℤ := fun k ↦ (u k : ℤ)
      refine ⟨z, ⟨u, by simpa [hu_diff] using hxT, funext fun k ↦ by simp [z]⟩, ?_⟩
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
      intro i _
      rw [Fin.append_left, Fin.append_right, Fin.append_right]
      simp only [z, u, Fin.append_left, Fin.append_right, hab i, sub_self, sq_eq_zero_iff]

end MvPolynomial

/-! ### Primitive recursiveness of polynomial evaluation -/

private theorem primrec_mvPolynomial_eval_of {α σ : Type*} [Primcodable α]
    {v : α → σ → ℤ} (hv : ∀ s : σ, Primrec fun a : α ↦ v a s) (P : MvPolynomial σ ℤ) :
    Primrec fun a : α ↦ MvPolynomial.eval (v a) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact (Primrec.const c).of_eq fun _ ↦ (MvPolynomial.eval_C c).symm
  | add p q hp hq =>
    exact (Computability.primrec_int_add.comp hp hq).of_eq fun a ↦
      (MvPolynomial.eval_add (f := v a)).symm
  | mul_X p s hp =>
    exact (Computability.primrec_int_mul.comp hp (hv s)).of_eq fun a ↦ by simp

/-- Evaluating a fixed multivariate polynomial `P ∈ MvPolynomial (Fin n) ℤ` on integer tuples
`Fin n → ℤ` is primitive recursive. -/
theorem Primrec.mvPolynomial_eval_int {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    Primrec fun x : Fin n → ℤ ↦ MvPolynomial.eval x P :=
  primrec_mvPolynomial_eval_of (fun i ↦ Primrec.fin_app.comp Primrec.id (Primrec.const i)) P

/-- Evaluating a fixed multivariate polynomial `P ∈ MvPolynomial (Fin n) ℤ` on natural-number
tuples `Fin n → ℕ` (along `ℕ ↪ ℤ`) is primitive recursive. -/
theorem Primrec.mvPolynomial_eval_nat {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    Primrec fun v : Fin n → ℕ ↦ MvPolynomial.eval (fun i ↦ (v i : ℤ)) P :=
  primrec_mvPolynomial_eval_of
    (fun i ↦ (Computability.primrec_int_ofNat.comp
      (Primrec.fin_app.comp Primrec.id (Primrec.const i))).of_eq fun _ ↦ rfl) P

namespace MvPolynomial

/-- The affine zero-locus predicate `P(x) = 0` on `Fin n → ℤ` is primitive recursive. -/
theorem primrecPred_eval_int_eq_zero {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    PrimrecPred fun x : Fin n → ℤ ↦ MvPolynomial.eval x P = 0 :=
  Primrec.eq.comp (Primrec.mvPolynomial_eval_int P) (Primrec.const 0)

/-- The affine zero-locus predicate `P(v) = 0` on `Fin n → ℕ` is primitive recursive. -/
theorem primrecPred_eval_nat_eq_zero {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    PrimrecPred fun v : Fin n → ℕ ↦ MvPolynomial.eval (fun i ↦ (v i : ℤ)) P = 0 :=
  Primrec.eq.comp (Primrec.mvPolynomial_eval_nat P) (Primrec.const 0)

/-- The affine zero-locus predicate `P(x) = 0` on `Fin n → ℤ` is computable. -/
theorem computablePred_eval_int_eq_zero {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    ComputablePred fun x : Fin n → ℤ ↦ MvPolynomial.eval x P = 0 :=
  Computable.computablePred (primrecPred_eval_int_eq_zero P).decide.to_comp

/-- The affine zero-locus predicate `P(v) = 0` on `Fin n → ℕ` is computable. -/
theorem computablePred_eval_nat_eq_zero {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    ComputablePred fun v : Fin n → ℕ ↦ MvPolynomial.eval (fun i ↦ (v i : ℤ)) P = 0 :=
  Computable.computablePred (primrecPred_eval_nat_eq_zero P).decide.to_comp

/-! ### Computable enumerability, exponential witness, and non-Diophantine separation -/

private theorem primrec_fin_ofFn {α σ : Type*} [Primcodable α] [Primcodable σ] {n : ℕ}
    {f : Fin n → α → σ} (hf : ∀ i, Primrec (f i)) :
    Primrec fun a : α ↦ fun i : Fin n ↦ f i a :=
  Primrec.fin_curry.2 <| Primrec₂.swap <| Primrec.fin_curry₁.2 hf

/-- Every existentially Diophantine subset `T ⊆ (Fin n → ℤ)` is computably enumerable. -/
theorem IsIntDiophantine.rePred {n : ℕ} {T : Set (Fin n → ℤ)}
    (hT : IsIntDiophantine T) : REPred (· ∈ T) := by
  obtain ⟨m, P, hP⟩ := hT
  have hP_zero : PrimrecPred fun p : ((Fin n → ℤ) × ℕ) × List.Vector ℤ m ↦
      MvPolynomial.eval (Sum.elim p.1.1 p.2.get) P = 0 :=
    Primrec.eq.comp (primrec_mvPolynomial_eval_of
      (fun s ↦ s.casesOn
        (fun i ↦ Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst) (Primrec.const i))
        (fun j ↦ Primrec.vector_get.comp Primrec.snd (Primrec.const j))) P) (Primrec.const 0)
  have hdec : ComputablePred fun p : (Fin n → ℤ) × ℕ ↦
      ∃ y : List.Vector ℤ m, Encodable.decode (α := List.Vector ℤ m) p.2 = some y ∧
        MvPolynomial.eval (Sum.elim p.1 y.get) P = 0 :=
    ComputablePred.exists_eq_some_and (Computable.decode.comp Computable.snd)
      (Computable.computablePred hP_zero.decide.to_comp)
  refine (ComputablePred.rePred_exists
    (p := fun (x : Fin n → ℤ) (k : ℕ) ↦
      ∃ y : List.Vector ℤ m, Encodable.decode (α := List.Vector ℤ m) k = some y ∧
        MvPolynomial.eval (Sum.elim x y.get) P = 0) hdec).of_eq fun x ↦ ?_
  refine ⟨fun ⟨_, y, _, hy⟩ ↦ (hP x).2 ⟨y.get, hy⟩, fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := (hP x).1 hx
  let v : List.Vector ℤ m := List.Vector.ofFn y
  have hv_get : v.get = y := funext (List.Vector.get_ofFn y)
  exact ⟨Encodable.encode v, v, Encodable.encodek v, by rwa [hv_get]⟩

/-- Every existentially Diophantine subset `S ⊆ (Fin n → ℕ)` is computably enumerable. -/
theorem IsNatDiophantine.rePred {n : ℕ} {S : Set (Fin n → ℕ)}
    (hS : IsNatDiophantine S) : REPred (· ∈ S) := by
  have hcast : Primrec fun v : Fin n → ℕ ↦ fun i : Fin n ↦ (v i : ℤ) :=
    primrec_fin_ofFn fun i ↦
      (Computability.primrec_int_ofNat.comp
        (Primrec.fin_app.comp Primrec.id (Primrec.const i))).of_eq fun _ ↦ rfl
  have hinj : Function.Injective (fun (v : Fin n → ℕ) i ↦ (v i : ℤ)) :=
    fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i)
  have hred : (· ∈ S) ≤₀ (· ∈ (fun (v : Fin n → ℕ) i ↦ (v i : ℤ)) '' S) :=
    ⟨fun v i ↦ (v i : ℤ), hcast.to_comp, fun v ↦ (hinj.mem_set_image).symm⟩
  exact REPred.of_manyOneReducible hred hS.image_natCast.rePred

/-- **Matiyasevič's Exponential Graph Theorem**: the exponential graph
`{v : Fin 3 → ℕ | v 0 ^ v 1 = v 2}` is existentially Diophantine over `ℕ`. -/
theorem isNatDiophantine_powGraph :
    IsNatDiophantine {v : Fin 3 → ℕ | v 0 ^ v 1 = v 2} := by
  rw [isNatDiophantine_iff_dioph]
  exact Dioph.eq_dioph
    (Dioph.pow_dioph (Dioph.proj_dioph (0 : Fin 3)) (Dioph.proj_dioph (1 : Fin 3)))
    (Dioph.proj_dioph (2 : Fin 3))

/-- The canonical cast image of the natural-number exponential graph
`{v : Fin 3 → ℕ | v 0 ^ v 1 = v 2}` inside `Fin 3 → ℤ` is existentially Diophantine over `ℤ`. -/
theorem isIntDiophantine_image_powGraph :
    IsIntDiophantine
      ((fun (v : Fin 3 → ℕ) i ↦ (v i : ℤ)) '' {v : Fin 3 → ℕ | v 0 ^ v 1 = v 2}) :=
  isNatDiophantine_iff_image_natCast.1 isNatDiophantine_powGraph

/-- For every `n ≥ 1`, there exists a nontrivial (`S.Nonempty ∧ Sᶜ.Nonempty`) existentially
Diophantine subset of `Fin n → ℕ`. -/
theorem exists_nontrivial_isNatDiophantine {n : ℕ} [NeZero n] :
    ∃ S : Set (Fin n → ℕ), S.Nonempty ∧ Sᶜ.Nonempty ∧ IsNatDiophantine S :=
  ⟨{v | v 0 = 0}, ⟨0, rfl⟩, ⟨fun _ ↦ 1, by simp⟩,
    (isNatDiophantine_zeroLocus (MvPolynomial.X (0 : Fin n))).congr fun _ ↦ by simp⟩

/-- For every `n ≥ 1`, there exists a nontrivial (`T.Nonempty ∧ Tᶜ.Nonempty`) existentially
Diophantine subset of `Fin n → ℤ`. -/
theorem exists_nontrivial_isIntDiophantine {n : ℕ} [NeZero n] :
    ∃ T : Set (Fin n → ℤ), T.Nonempty ∧ Tᶜ.Nonempty ∧ IsIntDiophantine T :=
  ⟨{x | x 0 = 0}, ⟨0, rfl⟩, ⟨fun _ ↦ 1, by simp⟩,
    (isIntDiophantine_zeroLocus (MvPolynomial.X (0 : Fin n))).congr fun _ ↦ by simp⟩

/-- For every `n ≥ 1`, the coordinate cylinder `{v : Fin n → ℕ | v 0 ∉ diagonalHaltingSet}` over
the complement of the diagonal halting set is not existentially Diophantine over `ℕ`. -/
theorem not_isNatDiophantine_diagonalHaltingCompl {n : ℕ} [NeZero n] :
    ¬ IsNatDiophantine {v : Fin n → ℕ | v 0 ∉ Nat.Partrec.diagonalHaltingSet} := by
  intro hS
  let f : ℕ → Fin n → ℕ := fun e i ↦ if i = 0 then e else 0
  have hf : Primrec f := primrec_fin_ofFn fun i ↦
    if hi : i = 0 then Primrec.id.of_eq fun _ ↦ by simp [hi]
    else (Primrec.const 0).of_eq fun _ ↦ by simp [hi]
  have hred : (fun e : ℕ ↦ e ∉ Nat.Partrec.diagonalHaltingSet) ≤₀
      (· ∈ {v : Fin n → ℕ | v 0 ∉ Nat.Partrec.diagonalHaltingSet}) :=
    ⟨f, hf.to_comp, fun e ↦ by simp [f]⟩
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not
    (REPred.of_manyOneReducible hred hS.rePred)

/-- For every `n ≥ 1`, the integer cylinder `{x : Fin n → ℤ | (x 0).natAbs ∉ diagonalHaltingSet}`
over the complement of the diagonal halting set is not existentially Diophantine over `ℤ`. -/
theorem not_isIntDiophantine_diagonalHaltingCompl {n : ℕ} [NeZero n] :
    ¬ IsIntDiophantine {x : Fin n → ℤ | (x 0).natAbs ∉ Nat.Partrec.diagonalHaltingSet} := by
  intro hT
  let f : ℕ → Fin n → ℤ := fun e i ↦ if i = 0 then (e : ℤ) else 0
  have hf : Primrec f := primrec_fin_ofFn fun i ↦
    if hi : i = 0 then Computability.primrec_int_ofNat.of_eq fun _ ↦ by simp [hi]
    else (Primrec.const (0 : ℤ)).of_eq fun _ ↦ by simp [hi]
  have hred : (fun e : ℕ ↦ e ∉ Nat.Partrec.diagonalHaltingSet) ≤₀
      (· ∈ {x : Fin n → ℤ | (x 0).natAbs ∉ Nat.Partrec.diagonalHaltingSet}) :=
    ⟨f, hf.to_comp, fun e ↦ by simp [f]⟩
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not
    (REPred.of_manyOneReducible hred hT.rePred)

/-- For every `n ≥ 1`, there exists a nontrivial subset of `Fin n → ℕ` that is not existentially
Diophantine over `ℕ`. -/
theorem exists_not_isNatDiophantine {n : ℕ} [NeZero n] :
    ∃ S : Set (Fin n → ℕ), S.Nonempty ∧ Sᶜ.Nonempty ∧ ¬ IsNatDiophantine S := by
  obtain ⟨e₁, he₁⟩ := Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.exists_neg
  obtain ⟨e₀, he₀⟩ := Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.exists_pos
  exact ⟨{v : Fin n → ℕ | v 0 ∉ Nat.Partrec.diagonalHaltingSet},
    ⟨fun _ ↦ e₁, he₁⟩, ⟨fun _ ↦ e₀, by simpa using he₀⟩,
    not_isNatDiophantine_diagonalHaltingCompl⟩

/-- For every `n ≥ 1`, there exists a nontrivial subset of `Fin n → ℤ` that is not existentially
Diophantine over `ℤ`. -/
theorem exists_not_isIntDiophantine {n : ℕ} [NeZero n] :
    ∃ T : Set (Fin n → ℤ), T.Nonempty ∧ Tᶜ.Nonempty ∧ ¬ IsIntDiophantine T := by
  obtain ⟨e₁, he₁⟩ := Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.exists_neg
  obtain ⟨e₀, he₀⟩ := Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.exists_pos
  exact ⟨{x : Fin n → ℤ | (x 0).natAbs ∉ Nat.Partrec.diagonalHaltingSet},
    ⟨fun _ ↦ (e₁ : ℤ), by simpa using he₁⟩, ⟨fun _ ↦ (e₀ : ℤ), by simpa using he₀⟩,
    not_isIntDiophantine_diagonalHaltingCompl⟩

end MvPolynomial

end
