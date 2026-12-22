/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.TwoSortedDefinable

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# Invertible-Map Game Invariant for Uniform Rank Logic (`FP + rk`)

This module formalizes an algebraic back-and-forth invariant (`RankGameInvariant`) capturing
indistinguishability in two-sorted inflationary fixed-point logic with the uniform matrix rank
operator (`FP + rk`), following Dawar–Holm (2017) and Lichter (2023).

A `RankGameInvariant S₁ S₂ K` consists of a reindexing-closed family of partial equivalences on
`k`-tuples (`k ≤ K`) preserving atomic relations and supporting both bijective single-pebble
extensions (for counting quantifiers) and invertible linear intertwiners over `ZMod p` for every
prime `p` (for the uniform matrix rank operator). Every `FP + rk` formula of element-variable
depth `≤ K` is invariant under such a `RankGameInvariant`.

## Main definitions

* `PaperLib.FiniteModelTheory.Formula.elemVarDepth`: syntactic bound on the element-variable depth
  of an `FP + rk` formula.
* `PaperLib.FiniteModelTheory.RankGameInvariant`: algebraic back-and-forth invariant combining
  partial isomorphisms, bijective pebble extensions, and prime-uniform invertible linear maps.
* `PaperLib.FiniteModelTheory.RankGameInvariant.RelEnvCompat`: compatibility of second-order
  relation valuations with a `RankGameInvariant`.

## Main results

* `PaperLib.FiniteModelTheory.RankGameInvariant.realize_iff`: every `FP + rk` formula whose free
  element variables and element-variable depth fit within `K` has identical truth values on
  `RankGameInvariant`-related tuples.
* `PaperLib.FiniteModelTheory.RankGameInvariant.realize_iff_sentence`: sentence specialization
  showing `S₁ ⊨ φ ↔ S₂ ⊨ φ` for every `FP + rk` sentence `φ` with `φ.elemVarDepth ≤ K`.

## References

* A. Dawar and B. Holm, *Pebble games with algebraic rules*, Fundamenta Informaticae **150**(3–4),
  pp. 281–316, 2017.
* M. Lichter, *Separating Rank Logic from Polynomial Time*, Journal of the ACM **70**(2),
  pp. 14:1–14:53, 2023, DOI `10.1145/3572916`.
* Anatole Dahan, *Group Order Logic*, arXiv:2505.15359 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FiniteModelTheory

universe u v

/-- Syntactic bound on the additional element variables introduced while evaluating an `FP + rk`
formula (counting domain quantifiers, counting quantifiers, IFP binders, and rank matrix
coordinates). -/
@[expose] def Formula.elemVarDepth {sig : TypedSignature} :
    {Γ : List (ℕ × ℕ)} → {α β : Type} → Formula sig .fpRk Γ α β → ℕ
  | _, _, _, .eqE _ _ => 0
  | _, _, _, .eqN _ _ => 0
  | _, _, _, .leN _ _ => 0
  | _, _, _, .rel _ _ _ => 0
  | _, _, _, .relVar _ _ _ => 0
  | _, _, _, .neg φ => φ.elemVarDepth
  | _, _, _, .conj φ ψ => max φ.elemVarDepth ψ.elemVarDepth
  | _, _, _, .exE φ => φ.elemVarDepth + 1
  | _, _, _, .exN φ => φ.elemVarDepth
  | _, _, _, .count φ _ => φ.elemVarDepth + 1
  | _, _, _, .ifp e _ body _ _ => e + body.elemVarDepth
  | _, _, _, .rk _ xe _ ye _ _ body _ _ => xe + ye + body.elemVarDepth
  | _, _, _, .ord h _ _ _ _ _ _ => nomatch h

@[simp] theorem Formula.elemVarDepth_neg {sig : TypedSignature} {Γ : List (ℕ × ℕ)} {α β : Type}
    (φ : Formula sig .fpRk Γ α β) : (Formula.neg φ).elemVarDepth = φ.elemVarDepth := rfl

@[simp] theorem Formula.elemVarDepth_conj {sig : TypedSignature} {Γ : List (ℕ × ℕ)} {α β : Type}
    (φ ψ : Formula sig .fpRk Γ α β) :
    (Formula.conj φ ψ).elemVarDepth = max φ.elemVarDepth ψ.elemVarDepth := rfl

@[simp] theorem Formula.elemVarDepth_exE {sig : TypedSignature} {Γ : List (ℕ × ℕ)} {α β : Type}
    (φ : Formula sig .fpRk Γ (Option α) β) :
    (Formula.exE φ).elemVarDepth = φ.elemVarDepth + 1 := rfl

@[simp] theorem Formula.elemVarDepth_exN {sig : TypedSignature} {Γ : List (ℕ × ℕ)} {α β : Type}
    (φ : Formula sig .fpRk Γ α (Option β)) :
    (Formula.exN φ).elemVarDepth = φ.elemVarDepth := rfl

@[simp] theorem Formula.elemVarDepth_count {sig : TypedSignature} {Γ : List (ℕ × ℕ)} {α β : Type}
    (φ : Formula sig .fpRk Γ (Option α) β) (b : β) :
    (Formula.count φ b).elemVarDepth = φ.elemVarDepth + 1 := rfl

/-- An algebraic `K`-pebble back-and-forth invariant between two finite two-sorted structures
`S₁` and `S₂` of equal cardinality, supporting bijective pebble extensions and prime-uniform
invertible linear intertwiners on tuple spaces. -/
structure RankGameInvariant {sig : TypedSignature}
    (S₁ : TwoSortedStructure.{u} sig) (S₂ : TwoSortedStructure.{v} sig) (K : ℕ) where
  /-- Equal domain cardinalities (so `NumSort S₁.A` and `NumSort S₂.A` match canonically). -/
  card_eq : Fintype.card S₁.A = Fintype.card S₂.A
  /-- Back-and-forth relation set on `k`-tuples for `k ≤ K`. -/
  relSet : ∀ {k : ℕ}, k ≤ K → Set ((Fin k → S₁.A) × (Fin k → S₂.A))
  /-- Closure under arbitrary tuple reindexing and restriction. -/
  reindex : ∀ {k₁ k₂ : ℕ} (h₁ : k₁ ≤ K) (h₂ : k₂ ≤ K) (g : Fin k₁ → Fin k₂)
      {u : Fin k₂ → S₁.A} {v : Fin k₂ → S₂.A},
      (u, v) ∈ relSet h₂ → (u ∘ g, v ∘ g) ∈ relSet h₁
  /-- Preservation of element equality. -/
  eq_iff : ∀ {k : ℕ} (hk : k ≤ K) {u : Fin k → S₁.A} {v : Fin k → S₂.A},
      (u, v) ∈ relSet hk → ∀ i j : Fin k, u i = u j ↔ v i = v j
  /-- Preservation of all signature relations. -/
  rel_iff : ∀ {k : ℕ} (hk : k ≤ K) {u : Fin k → S₁.A} {v : Fin k → S₂.A},
      (u, v) ∈ relSet hk → ∀ (r : sig.Rel) (aE : Fin (sig.arity r).1 → Fin k)
      (ns : Fin (sig.arity r).2 → NumSort S₁.A),
      (u ∘ aE, ns) ∈ S₁.relMap r ↔
        (v ∘ aE, Fin.cast (congrArg (· + 1) card_eq) ∘ ns) ∈ S₂.relMap r
  /-- Single-pebble bijective extension. -/
  bij_ext : ∀ {k : ℕ} (hk : k + 1 ≤ K) {u : Fin k → S₁.A} {v : Fin k → S₂.A},
      (u, v) ∈ relSet (Nat.le_of_succ_le hk) →
      ∃ f : S₁.A ≃ S₂.A, ∀ a : S₁.A, (Fin.cons a u, Fin.cons (f a) v) ∈ relSet hk
  /-- Prime-uniform invertible-map extension for matrix rank operators. -/
  inv_map : ∀ {k xe ye : ℕ} (hk : k + xe + ye ≤ K)
      {u : Fin k → S₁.A} {v : Fin k → S₂.A},
      (u, v) ∈ relSet (by omega) →
      ∀ (p : ℕ) [Fact p.Prime],
      ∃ (L₁ : Matrix (Fin xe → S₂.A) (Fin xe → S₁.A) (ZMod p))
        (L₁' : Matrix (Fin xe → S₁.A) (Fin xe → S₂.A) (ZMod p))
        (L₂ : Matrix (Fin ye → S₂.A) (Fin ye → S₁.A) (ZMod p))
        (L₂' : Matrix (Fin ye → S₁.A) (Fin ye → S₂.A) (ZMod p)),
        L₁ * L₁' = 1 ∧ L₁' * L₁ = 1 ∧ L₂ * L₂' = 1 ∧ L₂' * L₂ = 1 ∧
        ∀ (R₁ : Set ((Fin xe → S₁.A) × (Fin ye → S₁.A)))
          (R₂ : Set ((Fin xe → S₂.A) × (Fin ye → S₂.A))),
          (∀ x₁ y₁ x₂ y₂,
            (Fin.append (Fin.append u x₁) y₁, Fin.append (Fin.append v x₂) y₂) ∈ relSet hk →
            ((x₁, y₁) ∈ R₁ ↔ (x₂, y₂) ∈ R₂)) →
          (let _ := Classical.decPred (fun p => p ∈ R₁)
           let _ := Classical.decPred (fun p => p ∈ R₂)
           L₁ * Matrix.of (fun x y => if (x, y) ∈ R₁ then (1 : ZMod p) else 0) =
             Matrix.of (fun x y => if (x, y) ∈ R₂ then (1 : ZMod p) else 0) * L₂)

namespace RankGameInvariant

variable {sig : TypedSignature} {S₁ : TwoSortedStructure.{u} sig}
  {S₂ : TwoSortedStructure.{v} sig} {K : ℕ} (I : RankGameInvariant S₁ S₂ K)

/-- Predicate view of `relSet`: `(u, v)` belongs to the `k`-tuple back-and-forth relation. -/
@[expose] def rel {k : ℕ} (hk : k ≤ K) (u : Fin k → S₁.A) (v : Fin k → S₂.A) : Prop :=
  (u, v) ∈ I.relSet hk

/-- Compatibility of second-order relation valuations `(ρ₁, ρ₂)` relative to a pebbled pair
`(u, v)`: any relation variable agrees on all tuples extracted from any `I`-related extension of
`(u, v)`. -/
def RelEnvCompat {Γ : List (ℕ × ℕ)} {k : ℕ} (u : Fin k → S₁.A) (v : Fin k → S₂.A)
    (ρ₁ : RelEnv Γ S₁.A) (ρ₂ : RelEnv Γ S₂.A) : Prop :=
  ∀ {ar : ℕ × ℕ} (r : RelVar Γ ar) {k' : ℕ} (hk' : k' ≤ K)
    (u' : Fin k' → S₁.A) (v' : Fin k' → S₂.A), I.rel hk' u' v' →
    ∀ (g₀ : Fin k → Fin k'), u' ∘ g₀ = u → v' ∘ g₀ = v →
    ∀ (g : Fin ar.1 → Fin k') (ns : Fin ar.2 → NumSort S₁.A),
      (u' ∘ g, ns) ∈ ρ₁ r ↔
        (v' ∘ g, Fin.cast (congrArg (· + 1) I.card_eq) ∘ ns) ∈ ρ₂ r

/-- Empty relation valuations are vacuously compatible. -/
theorem relEnvCompat_empty {k : ℕ} (u : Fin k → S₁.A) (v : Fin k → S₂.A) :
    I.RelEnvCompat (Γ := []) u v RelEnv.empty RelEnv.empty :=
  fun r => nomatch r

/-- Compatibility of relation valuations is preserved when extending `(u, v)` along a map
`h : Fin k → Fin k₁`. -/
theorem RelEnvCompat.comp {I : RankGameInvariant S₁ S₂ K}
    {Γ : List (ℕ × ℕ)} {k k₁ : ℕ} {u : Fin k → S₁.A} {v : Fin k → S₂.A}
    {u₁ : Fin k₁ → S₁.A} {v₁ : Fin k₁ → S₂.A} {ρ₁ : RelEnv Γ S₁.A} {ρ₂ : RelEnv Γ S₂.A}
    (hcompat : I.RelEnvCompat u v ρ₁ ρ₂) (h : Fin k → Fin k₁)
    (hu : u₁ ∘ h = u) (hv : v₁ ∘ h = v) :
    I.RelEnvCompat u₁ v₁ ρ₁ ρ₂ := by
  intro ar r k' hk' u' v' hrel g₀ hu' hv' g ns
  refine hcompat r hk' u' v' hrel (g₀ ∘ h) ?_ ?_ g ns
  · exact (Function.comp_assoc u' g₀ h).symm.trans (by rw [hu', hu])
  · exact (Function.comp_assoc v' g₀ h).symm.trans (by rw [hv', hv])

/-- Iterated bijective extension produces, for any left tuple `x₁ : Fin r → S₁.A`, a right tuple
`x₂ : Fin r → S₂.A` extending `(u, v)` in `I`. -/
theorem exists_right_ext {k r : ℕ} (hkr : k + r ≤ K) {u : Fin k → S₁.A} {v : Fin k → S₂.A}
    (huv : I.rel (by omega) u v) (x₁ : Fin r → S₁.A) :
    ∃ x₂ : Fin r → S₂.A, I.rel hkr (Fin.append u x₁) (Fin.append v x₂) := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have h1 : Fin.append u x₁ = u ∘ Fin.cast (Nat.add_zero k) := by
      funext i
      have hi : i.val < k := by omega
      have : i = Fin.castAdd 0 ⟨i.val, hi⟩ := Fin.ext rfl
      rw [this, Fin.append_left]; rfl
    have h2 : Fin.append v Fin.elim0 = v ∘ Fin.cast (Nat.add_zero k) := by
      funext i
      have hi : i.val < k := by omega
      have : i = Fin.castAdd 0 ⟨i.val, hi⟩ := Fin.ext rfl
      rw [this, Fin.append_left]; rfl
    rw [h1, h2]
    exact I.reindex hkr (by omega) (Fin.cast (Nat.add_zero k)) huv
  | succ r ih =>
    obtain ⟨x₂, hx₂⟩ := ih (by omega) huv (fun i => x₁ i.castSucc)
    obtain ⟨f, hf⟩ := I.bij_ext (by omega : (k + r) + 1 ≤ K) hx₂
    have hcons := hf (x₁ (Fin.last r))
    let g : Fin (k + (r + 1)) → Fin ((k + r) + 1) :=
      Fin.addCases (fun i => (Fin.castAdd r i).succ)
        (Fin.lastCases 0 (fun j => (Fin.natAdd k j).succ))
    refine ⟨Fin.snoc x₂ (f (x₁ (Fin.last r))), ?_⟩
    have h1 : Fin.append u x₁ = Fin.cons (x₁ (Fin.last r)) (Fin.append u (fun i => x₁ i.castSucc))
        ∘ g := by
      funext z
      refine Fin.addCases (fun i => ?_) (fun j => ?_) z
      · simp [g, Fin.append_left]
      · simp only [Function.comp_apply, g, Fin.addCases_right, Fin.append_right]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp
        · simp [Fin.append_right]
    have h2 : Fin.append v (Fin.snoc x₂ (f (x₁ (Fin.last r)))) =
        Fin.cons (f (x₁ (Fin.last r))) (Fin.append v x₂) ∘ g := by
      funext z
      refine Fin.addCases (fun i => ?_) (fun j => ?_) z
      · simp [g, Fin.append_left]
      · simp only [Function.comp_apply, g, Fin.addCases_right, Fin.append_right]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp
        · simp [Fin.append_right]
    rw [h1, h2]
    exact I.reindex hkr (by omega) g hcons

/-- Iterated bijective extension produces, for any right tuple `x₂ : Fin r → S₂.A`, a left tuple
`x₁ : Fin r → S₁.A` extending `(u, v)` in `I`. -/
theorem exists_left_ext {k r : ℕ} (hkr : k + r ≤ K) {u : Fin k → S₁.A} {v : Fin k → S₂.A}
    (huv : I.rel (by omega) u v) (x₂ : Fin r → S₂.A) :
    ∃ x₁ : Fin r → S₁.A, I.rel hkr (Fin.append u x₁) (Fin.append v x₂) := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have h1 : Fin.append u Fin.elim0 = u ∘ Fin.cast (Nat.add_zero k) := by
      funext i
      have hi : i.val < k := by omega
      have : i = Fin.castAdd 0 ⟨i.val, hi⟩ := Fin.ext rfl
      rw [this, Fin.append_left]; rfl
    have h2 : Fin.append v x₂ = v ∘ Fin.cast (Nat.add_zero k) := by
      funext i
      have hi : i.val < k := by omega
      have : i = Fin.castAdd 0 ⟨i.val, hi⟩ := Fin.ext rfl
      rw [this, Fin.append_left]; rfl
    rw [h1, h2]
    exact I.reindex hkr (by omega) (Fin.cast (Nat.add_zero k)) huv
  | succ r ih =>
    obtain ⟨x₁, hx₁⟩ := ih (by omega) huv (fun i => x₂ i.castSucc)
    obtain ⟨f, hf⟩ := I.bij_ext (by omega : (k + r) + 1 ≤ K) hx₁
    have hcons := hf (f.symm (x₂ (Fin.last r)))
    rw [f.apply_symm_apply] at hcons
    let g : Fin (k + (r + 1)) → Fin ((k + r) + 1) :=
      Fin.addCases (fun i => (Fin.castAdd r i).succ)
        (Fin.lastCases 0 (fun j => (Fin.natAdd k j).succ))
    refine ⟨Fin.snoc x₁ (f.symm (x₂ (Fin.last r))), ?_⟩
    have h1 : Fin.append u (Fin.snoc x₁ (f.symm (x₂ (Fin.last r)))) =
        Fin.cons (f.symm (x₂ (Fin.last r))) (Fin.append u x₁) ∘ g := by
      funext z
      refine Fin.addCases (fun i => ?_) (fun j => ?_) z
      · simp [g, Fin.append_left]
      · simp only [Function.comp_apply, g, Fin.addCases_right, Fin.append_right]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp
        · simp [Fin.append_right]
    have h2 : Fin.append v x₂ = Fin.cons (x₂ (Fin.last r)) (Fin.append v (fun i => x₂ i.castSucc))
        ∘ g := by
      funext z
      refine Fin.addCases (fun i => ?_) (fun j => ?_) z
      · simp [g, Fin.append_left]
      · simp only [Function.comp_apply, g, Fin.addCases_right, Fin.append_right]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp
        · simp [Fin.append_right]
    rw [h1, h2]
    exact I.reindex hkr (by omega) g hcons

private theorem matrixRankMod_eq_of_intertwine
    {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq X₂] [DecidableEq Y₂]
    (R₁ : Set (X₁ × Y₁ × ℕ)) (h₁ : DefinesMatrix R₁)
    (R₂ : Set (X₂ × Y₂ × ℕ)) (h₂ : DefinesMatrix R₂)
    (p : ℕ) [Fact p.Prime]
    (P₁ : Matrix X₂ X₁ (ZMod p)) (P₁' : Matrix X₁ X₂ (ZMod p))
    (P₂ : Matrix Y₂ Y₁ (ZMod p)) (P₂' : Matrix Y₁ Y₂ (ZMod p))
    (h1 : P₁ * P₁' = 1) (h1' : P₁' * P₁ = 1)
    (h2 : P₂ * P₂' = 1) (h2' : P₂' * P₂ = 1)
    (hint : P₁ * matrixOfRel R₁ h₁ p = matrixOfRel R₂ h₂ p * P₂) :
    matrixRankMod R₁ h₁ p = matrixRankMod R₂ h₂ p := by
  have hM₂ : matrixOfRel R₂ h₂ p = P₁ * matrixOfRel R₁ h₁ p * P₂' := by
    calc matrixOfRel R₂ h₂ p = matrixOfRel R₂ h₂ p * 1 := (Matrix.mul_one _).symm
      _ = matrixOfRel R₂ h₂ p * (P₂ * P₂') := by rw [h2]
      _ = (matrixOfRel R₂ h₂ p * P₂) * P₂' := (Matrix.mul_assoc _ P₂ P₂').symm
      _ = (P₁ * matrixOfRel R₁ h₁ p) * P₂' := by rw [hint]
  have hT : (matrixOfRel R₂ h₂ p).transpose =
      P₂'.transpose * (matrixOfRel R₁ h₁ p).transpose * P₁.transpose := by
    rw [hM₂, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have hL₁ : matrixLinearMap R₁ h₁ p = Matrix.mulVecLin (matrixOfRel R₁ h₁ p).transpose :=
    LinearMap.ext fun u => funext fun y => by
      simp only [matrixLinearMap_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
  have hL₂ : matrixLinearMap R₂ h₂ p = Matrix.mulVecLin (matrixOfRel R₂ h₂ p).transpose :=
    LinearMap.ext fun u => funext fun y => by
      simp only [matrixLinearMap_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
  have hP₁T1 : P₁.transpose * P₁'.transpose = 1 := by
    rw [← Matrix.transpose_mul, h1', Matrix.transpose_one]
  have hP₁T2 : P₁'.transpose * P₁.transpose = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have hP₂T1 : P₂'.transpose * P₂.transpose = 1 := by
    rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have hP₂T2 : P₂.transpose * P₂'.transpose = 1 := by
    rw [← Matrix.transpose_mul, h2', Matrix.transpose_one]
  let eX : (X₂ → ZMod p) ≃ₗ[ZMod p] (X₁ → ZMod p) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin P₁.transpose) (Matrix.mulVecLin P₁'.transpose)
      (by rw [← Matrix.mulVecLin_mul, hP₁T1, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hP₁T2, Matrix.mulVecLin_one])
  let eY : (Y₁ → ZMod p) ≃ₗ[ZMod p] (Y₂ → ZMod p) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin P₂'.transpose) (Matrix.mulVecLin P₂.transpose)
      (by rw [← Matrix.mulVecLin_mul, hP₂T1, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hP₂T2, Matrix.mulVecLin_one])
  have hcomp : matrixLinearMap R₂ h₂ p =
      eY.toLinearMap.comp ((matrixLinearMap R₁ h₁ p).comp eX.toLinearMap) := by
    rw [hL₁, hL₂, hT, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
    rfl
  have hrange : LinearMap.range (matrixLinearMap R₂ h₂ p) =
      (LinearMap.range (matrixLinearMap R₁ h₁ p)).map eY.toLinearMap := by
    rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range eX, Submodule.map_top]
  have hcard : Nat.card (LinearMap.range (matrixLinearMap R₁ h₁ p)) =
      Nat.card (LinearMap.range (matrixLinearMap R₂ h₂ p)) := by
    rw [hrange]
    exact Nat.card_congr (eY.submoduleMap (LinearMap.range (matrixLinearMap R₁ h₁ p))).toEquiv
  have hpow : p ^ matrixRankMod R₁ h₁ p = p ^ matrixRankMod R₂ h₂ p := by
    rw [pow_matrixRankMod_eq_card_range, pow_matrixRankMod_eq_card_range, hcard]
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hpow

private theorem radixVal_cast_eq {m₁ m₂ k : ℕ} (h : m₁ = m₂) (xs : Fin k → Fin m₁) :
    radixVal m₂ (Fin.cast h ∘ xs) = radixVal m₁ xs := by
  subst h; rfl

/-- **Main Invariance Theorem for `FP + rk`**: every `FP + rk` formula of element-variable depth
`≤ K - k` has identical realization on `RankGameInvariant`-related tuples `(u, v)` and compatible
second-order environments `(ρ₁, ρ₂)`. -/
theorem realize_iff {Γ : List (ℕ × ℕ)} {α β : Type} (φ : Formula sig .fpRk Γ α β) :
    ∀ {k : ℕ} (hk : k + φ.elemVarDepth ≤ K) (idx : α → Fin k)
      {u : Fin k → S₁.A} {v : Fin k → S₂.A}, I.rel (by omega) u v →
      ∀ {ρ₁ : RelEnv Γ S₁.A} {ρ₂ : RelEnv Γ S₂.A}, I.RelEnvCompat u v ρ₁ ρ₂ →
      ∀ (vN : β → NumSort S₁.A),
        φ.Realize S₁ ρ₁ (u ∘ idx) vN ↔
          φ.Realize S₂ ρ₂ (v ∘ idx) (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) := by
  induction φ with
  | eqE x y =>
    intro k hk idx u v huv _ _ _ _
    exact I.eq_iff (by omega) huv (idx x) (idx y)
  | eqN x y =>
    intro _ _ _ _ _ _ _ _ _ vN
    simp only [Formula.realize_eqN, Function.comp_apply, Fin.cast_inj]
  | leN x y =>
    intro _ _ _ _ _ _ _ _ _ vN
    simp only [Formula.realize_leN, Function.comp_apply, Fin.le_def, Fin.val_cast]
  | rel r aE aN =>
    intro k hk idx u v huv _ _ _ vN
    simpa only [Formula.realize_rel, Function.comp_assoc] using
      I.rel_iff (by omega) huv r (idx ∘ aE) (vN ∘ aN)
  | relVar r aE aN =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    simpa only [Formula.realize_relVar, Function.comp_assoc] using
      hρ r (by omega) u v huv id rfl rfl (idx ∘ aE) (vN ∘ aN)
  | neg φ ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    exact not_congr (ih hk idx huv hρ vN)
  | conj φ ψ ih₁ ih₂ =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    have h1 : k + φ.elemVarDepth ≤ K := by
      simp only [Formula.elemVarDepth] at hk; omega
    have h2 : k + ψ.elemVarDepth ≤ K := by
      simp only [Formula.elemVarDepth] at hk; omega
    exact and_congr (ih₁ h1 idx huv hρ vN) (ih₂ h2 idx huv hρ vN)
  | exE φ ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    have hk' : k + 1 + φ.elemVarDepth ≤ K := by
      simp only [Formula.elemVarDepth] at hk; omega
    obtain ⟨f, hf⟩ := I.bij_ext (by omega : k + 1 ≤ K) huv
    let idx' : Option _ → Fin (k + 1) := fun x => Option.elim x 0 (fun a => (idx a).succ)
    have hcomp_u : ∀ a : S₁.A, Fin.cons a u ∘ idx' = fun x => Option.elim x a (u ∘ idx) :=
      fun a => by funext x; cases x <;> rfl
    have hcomp_v : ∀ a : S₁.A, Fin.cons (f a) v ∘ idx' = fun x => Option.elim x (f a) (v ∘ idx) :=
      fun a => by funext x; cases x <;> rfl
    simp only [Formula.realize_exE]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨f a, ?_⟩
      have hρ' : I.RelEnvCompat (Fin.cons a u) (Fin.cons (f a) v) ρ₁ ρ₂ :=
        hρ.comp Fin.succ rfl rfl
      have hiff := ih hk' idx' (hf a) hρ' vN
      rw [hcomp_u a, hcomp_v a] at hiff
      exact hiff.mp ha
    · rintro ⟨b, hb⟩
      refine ⟨f.symm b, ?_⟩
      have hρ' : I.RelEnvCompat (Fin.cons (f.symm b) u) (Fin.cons (f (f.symm b)) v) ρ₁ ρ₂ :=
        hρ.comp Fin.succ rfl rfl
      have hiff := ih hk' idx' (hf (f.symm b)) hρ' vN
      rw [hcomp_u, hcomp_v, f.apply_symm_apply] at hiff
      exact hiff.mpr hb
  | exN φ ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    simp only [Formula.realize_exN]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨Fin.cast (congrArg (· + 1) I.card_eq) m, ?_⟩
      have hsub : Fin.cast (congrArg (· + 1) I.card_eq) ∘ (fun x => Option.elim x m vN) =
          fun x => Option.elim x (Fin.cast (congrArg (· + 1) I.card_eq) m)
            (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) := by
        funext x; cases x <;> rfl
      rw [← hsub]
      exact (ih hk idx huv hρ _).mp hm
    · rintro ⟨m, hm⟩
      refine ⟨Fin.cast (congrArg (· + 1) I.card_eq.symm) m, ?_⟩
      have hsub : Fin.cast (congrArg (· + 1) I.card_eq) ∘
          (fun x => Option.elim x (Fin.cast (congrArg (· + 1) I.card_eq.symm) m) vN) =
          fun x => Option.elim x m (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) := by
        funext x; cases x <;> simp
      rw [← hsub] at hm
      exact (ih hk idx huv hρ _).mpr hm
  | count φ μ ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    have hk' : k + 1 + φ.elemVarDepth ≤ K := by
      simp only [Formula.elemVarDepth] at hk; omega
    obtain ⟨f, hf⟩ := I.bij_ext (by omega : k + 1 ≤ K) huv
    let idx' : Option _ → Fin (k + 1) := fun x => Option.elim x 0 (fun a => (idx a).succ)
    have hcomp_u : ∀ a : S₁.A, Fin.cons a u ∘ idx' = fun x => Option.elim x a (u ∘ idx) :=
      fun a => by funext x; cases x <;> rfl
    have hcomp_v : ∀ a : S₁.A, Fin.cons (f a) v ∘ idx' = fun x => Option.elim x (f a) (v ∘ idx) :=
      fun a => by funext x; cases x <;> rfl
    simp only [Formula.realize_count, Function.comp_apply, Fin.val_cast]
    have heqv : {a : S₁.A // φ.Realize S₁ ρ₁ (fun x => Option.elim x a (u ∘ idx)) vN} ≃
        {b : S₂.A // φ.Realize S₂ ρ₂ (fun x => Option.elim x b (v ∘ idx))
          (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN)} :=
      Equiv.subtypeEquiv f fun a => by
        have hρ' : I.RelEnvCompat (Fin.cons a u) (Fin.cons (f a) v) ρ₁ ρ₂ :=
          hρ.comp Fin.succ rfl rfl
        have hiff := ih hk' idx' (hf a) hρ' vN
        rwa [hcomp_u a, hcomp_v a] at hiff
    rw [Nat.card_congr heqv]
  | ifp e n body aE aN ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    have hk' : k + e + body.elemVarDepth ≤ K := by
      simp only [Formula.elemVarDepth] at hk; omega
    let F₁ : Set (Tuple S₁.A (e, n)) → Set (Tuple S₁.A (e, n)) :=
      fun R => {t | body.Realize S₁ (RelEnv.cons R ρ₁) (Sum.elim (u ∘ idx) t.1) (Sum.elim vN t.2)}
    let F₂ : Set (Tuple S₂.A (e, n)) → Set (Tuple S₂.A (e, n)) :=
      fun R => {t | body.Realize S₂ (RelEnv.cons R ρ₂) (Sum.elim (v ∘ idx) t.1)
        (Sum.elim (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) t.2)}
    let idx' : _ ⊕ Fin e → Fin (k + e) :=
      Sum.elim (fun a => Fin.castAdd e (idx a)) (Fin.natAdd k)
    have hiter : ∀ t : ℕ,
        I.RelEnvCompat u v (RelEnv.cons ((ifpStep F₁)^[t] ∅) ρ₁)
          (RelEnv.cons ((ifpStep F₂)^[t] ∅) ρ₂) := by
      intro t
      induction t with
      | zero =>
        intro ar r k' hk_k' u' v' hrel g₀ hu' hv' g ns
        cases r with
        | here => simp only [Function.iterate_zero_apply, RelEnv.cons_here, Set.mem_empty_iff_false]
        | there r' =>
          simp only [RelEnv.cons_there]
          exact hρ r' hk_k' u' v' hrel g₀ hu' hv' g ns
      | succ t iht =>
        intro ar r k' hk_k' u' v' hrel g₀ hu' hv' g ns
        cases r with
        | here =>
          simp only [RelEnv.cons_here, Function.iterate_succ_apply', ifpStep_eq_union,
            Set.mem_union]
          refine or_congr (iht .here hk_k' u' v' hrel g₀ hu' hv' g ns) ?_
          simp only [F₁, F₂, Set.mem_ofPred_eq]
          let gcomb : Fin (k + e) → Fin k' := Fin.addCases g₀ g
          have hrel_ke : I.rel (by omega : k + e ≤ K)
              (Fin.append u (u' ∘ g)) (Fin.append v (v' ∘ g)) := by
            have h1 : Fin.append u (u' ∘ g) = u' ∘ gcomb := by
              funext z
              refine Fin.addCases (fun i => ?_) (fun j => ?_) z
              · simp [gcomb, Fin.append_left, ← hu']
              · simp [gcomb, Fin.append_right]
            have h2 : Fin.append v (v' ∘ g) = v' ∘ gcomb := by
              funext z
              refine Fin.addCases (fun i => ?_) (fun j => ?_) z
              · simp [gcomb, Fin.append_left, ← hv']
              · simp [gcomb, Fin.append_right]
            rw [h1, h2]
            exact I.reindex (by omega) hk_k' gcomb hrel
          have hcompat_ke : I.RelEnvCompat (Fin.append u (u' ∘ g)) (Fin.append v (v' ∘ g))
              (RelEnv.cons ((ifpStep F₁)^[t] ∅) ρ₁) (RelEnv.cons ((ifpStep F₂)^[t] ∅) ρ₂) :=
            iht.comp (Fin.castAdd e) (by funext i; simp)
              (by funext i; simp)
          have hiff := ih hk' idx' hrel_ke hcompat_ke (Sum.elim vN ns)
          have hE1 : Fin.append u (u' ∘ g) ∘ idx' = Sum.elim (u ∘ idx) (u' ∘ g) := by
            funext z; cases z <;> simp [idx', Fin.append_left, Fin.append_right]
          have hE2 : Fin.append v (v' ∘ g) ∘ idx' = Sum.elim (v ∘ idx) (v' ∘ g) := by
            funext z; cases z <;> simp [idx', Fin.append_left, Fin.append_right]
          have hN : Fin.cast (congrArg (· + 1) I.card_eq) ∘ Sum.elim vN ns =
              Sum.elim (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN)
                (Fin.cast (congrArg (· + 1) I.card_eq) ∘ ns) := by
            funext z; cases z <;> rfl
          rwa [hE1, hE2, hN] at hiff
        | there r' =>
          simp only [RelEnv.cons_there]
          exact hρ r' hk_k' u' v' hrel g₀ hu' hv' g ns
    have hcardT : Fintype.card (Tuple S₁.A (e, n)) = Fintype.card (Tuple S₂.A (e, n)) := by
      rw [card_tuple, card_tuple, I.card_eq]
    simp only [Formula.realize_ifp, ifpOf_eq_iterate, ← hcardT]
    have hstep := hiter (Fintype.card (Tuple S₁.A (e, n))) .here (by omega) u v huv id rfl rfl
      (idx ∘ aE) (vN ∘ aN)
    simpa only [RelEnv.cons_here, Function.comp_assoc] using hstep
  | ord h _ _ _ _ _ _ => cases h
  | rk _ xe xn ye yn mn body piA outA ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    have hk' : k + xe + ye + body.elemVarDepth ≤ K := by
      simp only [Formula.elemVarDepth] at hk; omega
    simp only [Formula.realize_rk]
    let R₁ : Set (Tuple S₁.A (xe, xn) × Tuple S₁.A (ye, yn) × ℕ) :=
      {q | ∃ m : Fin mn → NumSort S₁.A, radixVal (Fintype.card S₁.A + 1) m = q.2.2 ∧
        body.Realize S₁ ρ₁ (Sum.elim (Sum.elim (u ∘ idx) q.1.1) q.2.1.1)
          (Sum.elim (Sum.elim (Sum.elim vN q.1.2) q.2.1.2) m)}
    let R₂ : Set (Tuple S₂.A (xe, xn) × Tuple S₂.A (ye, yn) × ℕ) :=
      {q | ∃ m : Fin mn → NumSort S₂.A, radixVal (Fintype.card S₂.A + 1) m = q.2.2 ∧
        body.Realize S₂ ρ₂ (Sum.elim (Sum.elim (v ∘ idx) q.1.1) q.2.1.1)
          (Sum.elim (Sum.elim (Sum.elim (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) q.1.2)
            q.2.1.2) m)}
    let idx' : (_ ⊕ Fin xe) ⊕ Fin ye → Fin (k + xe + ye) :=
      Sum.elim (Sum.elim (fun a => Fin.castAdd ye (Fin.castAdd xe (idx a)))
        (fun i => Fin.castAdd ye (Fin.natAdd k i))) (Fin.natAdd (k + xe))
    have hR_compat : ∀ (x₁ : Fin xe → S₁.A) (y₁ : Fin ye → S₁.A)
        (x₂ : Fin xe → S₂.A) (y₂ : Fin ye → S₂.A),
        I.rel (by omega : k + xe + ye ≤ K) (Fin.append (Fin.append u x₁) y₁)
          (Fin.append (Fin.append v x₂) y₂) →
        ∀ (xN : Fin xn → NumSort S₁.A) (yN : Fin yn → NumSort S₁.A) (d : ℕ),
          ((x₁, xN), (y₁, yN), d) ∈ R₁ ↔
            ((x₂, Fin.cast (congrArg (· + 1) I.card_eq) ∘ xN),
             (y₂, Fin.cast (congrArg (· + 1) I.card_eq) ∘ yN), d) ∈ R₂ := by
      intro x₁ y₁ x₂ y₂ hrel xN yN d
      have hρ' : I.RelEnvCompat (Fin.append (Fin.append u x₁) y₁)
          (Fin.append (Fin.append v x₂) y₂) ρ₁ ρ₂ :=
        hρ.comp (fun i => Fin.castAdd ye (Fin.castAdd xe i))
          (by funext i; simp) (by funext i; simp)
      have hE1 : Fin.append (Fin.append u x₁) y₁ ∘ idx' = Sum.elim (Sum.elim (u ∘ idx) x₁) y₁ := by
        funext z; rcases z with (z | z) | z <;> simp [idx', Fin.append_left, Fin.append_right]
      have hE2 : Fin.append (Fin.append v x₂) y₂ ∘ idx' = Sum.elim (Sum.elim (v ∘ idx) x₂) y₂ := by
        funext z; rcases z with (z | z) | z <;> simp [idx', Fin.append_left, Fin.append_right]
      simp only [R₁, R₂, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨m, hm, hb⟩
        refine ⟨Fin.cast (congrArg (· + 1) I.card_eq) ∘ m,
          (radixVal_cast_eq (congrArg (· + 1) I.card_eq) m).trans hm, ?_⟩
        have hiff := ih hk' idx' hrel hρ' (Sum.elim (Sum.elim (Sum.elim vN xN) yN) m)
        rw [hE1, hE2] at hiff
        have hN : Fin.cast (congrArg (· + 1) I.card_eq) ∘
            Sum.elim (Sum.elim (Sum.elim vN xN) yN) m =
            Sum.elim (Sum.elim (Sum.elim (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN)
              (Fin.cast (congrArg (· + 1) I.card_eq) ∘ xN))
              (Fin.cast (congrArg (· + 1) I.card_eq) ∘ yN))
              (Fin.cast (congrArg (· + 1) I.card_eq) ∘ m) := by
          funext z; rcases z with ((z | z) | z) | z <;> rfl
        rw [hN] at hiff
        exact hiff.mp hb
      · rintro ⟨m, hm, hb⟩
        let m₁ := Fin.cast (congrArg (· + 1) I.card_eq.symm) ∘ m
        have hm_eq : Fin.cast (congrArg (· + 1) I.card_eq) ∘ m₁ = m := by
          funext z; simp [m₁]
        refine ⟨m₁, ?_, ?_⟩
        · rw [← hm_eq, radixVal_cast_eq (congrArg (· + 1) I.card_eq) m₁] at hm; exact hm
        · have hiff := ih hk' idx' hrel hρ' (Sum.elim (Sum.elim (Sum.elim vN xN) yN) m₁)
          rw [hE1, hE2] at hiff
          have hN : Fin.cast (congrArg (· + 1) I.card_eq) ∘
              Sum.elim (Sum.elim (Sum.elim vN xN) yN) m₁ =
              Sum.elim (Sum.elim (Sum.elim (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN)
                (Fin.cast (congrArg (· + 1) I.card_eq) ∘ xN))
                (Fin.cast (congrArg (· + 1) I.card_eq) ∘ yN)) m := by
            funext z; rcases z with ((z | z) | z) | z <;> simp [m₁]
          rw [hN] at hiff
          exact hiff.mpr hb
    have hdef : DefinesMatrix R₁ ↔ DefinesMatrix R₂ := by
      constructor
      · intro h1 ⟨x₂, xN₂⟩ ⟨y₂, yN₂⟩
        obtain ⟨x₁, hx₁⟩ := I.exists_left_ext (by omega : k + xe ≤ K) huv x₂
        obtain ⟨y₁, hy₁⟩ := I.exists_left_ext (by omega : (k + xe) + ye ≤ K) hx₁ y₂
        let xN₁ := Fin.cast (congrArg (· + 1) I.card_eq.symm) ∘ xN₂
        let yN₁ := Fin.cast (congrArg (· + 1) I.card_eq.symm) ∘ yN₂
        have hxN : Fin.cast (congrArg (· + 1) I.card_eq) ∘ xN₁ = xN₂ := by funext z; simp [xN₁]
        have hyN : Fin.cast (congrArg (· + 1) I.card_eq) ∘ yN₁ = yN₂ := by funext z; simp [yN₁]
        obtain ⟨d, hd, huniq⟩ := h1 (x₁, xN₁) (y₁, yN₁)
        refine ⟨d, ?_, fun d' hd' => ?_⟩
        · have := (hR_compat x₁ y₁ x₂ y₂ hy₁ xN₁ yN₁ d).mp hd
          rwa [hxN, hyN] at this
        · have := (hR_compat x₁ y₁ x₂ y₂ hy₁ xN₁ yN₁ d').mpr (by rwa [hxN, hyN])
          exact huniq d' this
      · intro h2 ⟨x₁, xN₁⟩ ⟨y₁, yN₁⟩
        obtain ⟨x₂, hx₂⟩ := I.exists_right_ext (by omega : k + xe ≤ K) huv x₁
        obtain ⟨y₂, hy₂⟩ := I.exists_right_ext (by omega : (k + xe) + ye ≤ K) hx₂ y₁
        obtain ⟨d, hd, huniq⟩ := h2 (x₂, Fin.cast (congrArg (· + 1) I.card_eq) ∘ xN₁)
          (y₂, Fin.cast (congrArg (· + 1) I.card_eq) ∘ yN₁)
        exact ⟨d, (hR_compat x₁ y₁ x₂ y₂ hy₂ xN₁ yN₁ d).mpr hd,
          fun d' hd' => huniq d' ((hR_compat x₁ y₁ x₂ y₂ hy₂ xN₁ yN₁ d').mp hd')⟩
    have hpi : radixVal (Fintype.card S₂.A + 1)
        ((Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) ∘ piA) =
        radixVal (Fintype.card S₁.A + 1) (vN ∘ piA) :=
      radixVal_cast_eq (congrArg (· + 1) I.card_eq) (vN ∘ piA)
    have hout : radixVal (Fintype.card S₂.A + 1)
        ((Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) ∘ outA) =
        radixVal (Fintype.card S₁.A + 1) (vN ∘ outA) :=
      radixVal_cast_eq (congrArg (· + 1) I.card_eq) (vN ∘ outA)
    rw [hpi, hout]
    have hrank : ∀ (h1 : DefinesMatrix R₁) (h2 : DefinesMatrix R₂) (p : ℕ), p.Prime →
        matrixRankMod R₁ h1 p = matrixRankMod R₂ h2 p := by
      intro h1 h2 p hp
      classical
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨L₁, L₁', L₂, L₂', hL1, hL1', hL2, hL2', hint⟩ :=
        I.inv_map (by omega : k + xe + ye ≤ K) huv p
      let eN : NumSort S₁.A ≃ NumSort S₂.A := finCongr (congrArg (· + 1) I.card_eq)
      let P₁ : Matrix (Tuple S₂.A (xe, xn)) (Tuple S₁.A (xe, xn)) (ZMod p) :=
        Matrix.of fun t₂ t₁ => if t₂.2 = eN ∘ t₁.2 then L₁ t₂.1 t₁.1 else 0
      let P₁' : Matrix (Tuple S₁.A (xe, xn)) (Tuple S₂.A (xe, xn)) (ZMod p) :=
        Matrix.of fun t₁ t₂ => if t₂.2 = eN ∘ t₁.2 then L₁' t₁.1 t₂.1 else 0
      let P₂ : Matrix (Tuple S₂.A (ye, yn)) (Tuple S₁.A (ye, yn)) (ZMod p) :=
        Matrix.of fun t₂ t₁ => if t₂.2 = eN ∘ t₁.2 then L₂ t₂.1 t₁.1 else 0
      let P₂' : Matrix (Tuple S₁.A (ye, yn)) (Tuple S₂.A (ye, yn)) (ZMod p) :=
        Matrix.of fun t₁ t₂ => if t₂.2 = eN ∘ t₁.2 then L₂' t₁.1 t₂.1 else 0
      have hP1 : P₁ * P₁' = 1 := by
        ext ⟨x₂, n₂⟩ ⟨x₂', n₂'⟩
        simp only [Matrix.mul_apply, P₁, P₁', Matrix.of_apply, Matrix.one_apply,
          Fintype.sum_prod_type]
        have huniq : ∀ n₁ : Fin xn → NumSort S₁.A, eN ∘ n₁ = n₂ ↔ n₁ = eN.symm ∘ n₂ := fun n₁ =>
          ⟨fun h => by funext j; simp [← h], fun h => by funext j; simp [h]⟩
        calc ∑ x₁, ∑ n₁, (if n₂ = eN ∘ n₁ then L₁ x₂ x₁ else 0) *
              (if n₂' = eN ∘ n₁ then L₁' x₁ x₂' else 0)
            = ∑ x₁, (L₁ x₂ x₁ * if n₂' = n₂ then L₁' x₁ x₂' else 0) := by
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.sum_eq_single (eN.symm ∘ n₂)]
              · have heq : eN ∘ (eN.symm ∘ n₂) = n₂ := by funext j; simp
                simp [heq]
              · intro n₁ _ hne
                have : n₂ ≠ eN ∘ n₁ := fun h => hne ((huniq n₁).mp h.symm)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = if (x₂, n₂) = (x₂', n₂') then 1 else 0 := by
              by_cases hn : n₂' = n₂
              · subst hn
                have hmul := congrFun (congrFun hL1 x₂) x₂'
                simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
                simp [hmul]
              · have hne : (x₂, n₂) ≠ (x₂', n₂') := fun h => hn (congrArg Prod.snd h).symm
                simp [hn, hne]
      have hP1' : P₁' * P₁ = 1 := by
        ext ⟨x₁, n₁⟩ ⟨x₁', n₁'⟩
        simp only [Matrix.mul_apply, P₁, P₁', Matrix.of_apply, Matrix.one_apply,
          Fintype.sum_prod_type]
        calc ∑ x₂, ∑ n₂, (if n₂ = eN ∘ n₁ then L₁' x₁ x₂ else 0) *
              (if n₂ = eN ∘ n₁' then L₁ x₂ x₁' else 0)
            = ∑ x₂, (L₁' x₁ x₂ * if eN ∘ n₁ = eN ∘ n₁' then L₁ x₂ x₁' else 0) := by
              refine Finset.sum_congr rfl fun x₂ _ => ?_
              rw [Finset.sum_eq_single (eN ∘ n₁)]
              · simp
              · intro n₂ _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = if (x₁, n₁) = (x₁', n₁') then 1 else 0 := by
              by_cases hn : n₁ = n₁'
              · subst hn
                have hmul := congrFun (congrFun hL1' x₁) x₁'
                simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
                simp [hmul]
              · have hene : eN ∘ n₁ ≠ eN ∘ n₁' := fun h => hn (by
                  funext j; exact eN.injective (congrFun h j))
                have hne : (x₁, n₁) ≠ (x₁', n₁') := fun h => hn (congrArg Prod.snd h)
                simp [hene, hne]
      have hP2 : P₂ * P₂' = 1 := by
        ext ⟨y₂, m₂⟩ ⟨y₂', m₂'⟩
        simp only [Matrix.mul_apply, P₂, P₂', Matrix.of_apply, Matrix.one_apply,
          Fintype.sum_prod_type]
        have huniq : ∀ m₁ : Fin yn → NumSort S₁.A, eN ∘ m₁ = m₂ ↔ m₁ = eN.symm ∘ m₂ := fun m₁ =>
          ⟨fun h => by funext j; simp [← h], fun h => by funext j; simp [h]⟩
        calc ∑ y₁, ∑ m₁, (if m₂ = eN ∘ m₁ then L₂ y₂ y₁ else 0) *
              (if m₂' = eN ∘ m₁ then L₂' y₁ y₂' else 0)
            = ∑ y₁, (L₂ y₂ y₁ * if m₂' = m₂ then L₂' y₁ y₂' else 0) := by
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              rw [Finset.sum_eq_single (eN.symm ∘ m₂)]
              · have heq : eN ∘ (eN.symm ∘ m₂) = m₂ := by funext j; simp
                simp [heq]
              · intro m₁ _ hne
                have : m₂ ≠ eN ∘ m₁ := fun h => hne ((huniq m₁).mp h.symm)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = if (y₂, m₂) = (y₂', m₂') then 1 else 0 := by
              by_cases hm : m₂' = m₂
              · subst hm
                have hmul := congrFun (congrFun hL2 y₂) y₂'
                simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
                simp [hmul]
              · have hne : (y₂, m₂) ≠ (y₂', m₂') := fun h => hm (congrArg Prod.snd h).symm
                simp [hm, hne]
      have hP2' : P₂' * P₂ = 1 := by
        ext ⟨y₁, m₁⟩ ⟨y₁', m₁'⟩
        simp only [Matrix.mul_apply, P₂, P₂', Matrix.of_apply, Matrix.one_apply,
          Fintype.sum_prod_type]
        calc ∑ y₂, ∑ m₂, (if m₂ = eN ∘ m₁ then L₂' y₁ y₂ else 0) *
              (if m₂ = eN ∘ m₁' then L₂ y₂ y₁' else 0)
            = ∑ y₂, (L₂' y₁ y₂ * if eN ∘ m₁ = eN ∘ m₁' then L₂ y₂ y₁' else 0) := by
              refine Finset.sum_congr rfl fun y₂ _ => ?_
              rw [Finset.sum_eq_single (eN ∘ m₁)]
              · simp
              · intro m₂ _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = if (y₁, m₁) = (y₁', m₁') then 1 else 0 := by
              by_cases hm : m₁ = m₁'
              · subst hm
                have hmul := congrFun (congrFun hL2' y₁) y₁'
                simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
                simp [hmul]
              · have hene : eN ∘ m₁ ≠ eN ∘ m₁' := fun h => hm (by
                  funext j; exact eN.injective (congrFun h j))
                have hne : (y₁, m₁) ≠ (y₁', m₁') := fun h => hm (congrArg Prod.snd h)
                simp [hene, hne]
      have hPM : P₁ * matrixOfRel R₁ h1 p = matrixOfRel R₂ h2 p * P₂ := by
        ext ⟨x₂, n₂⟩ ⟨y₁, m₁⟩
        let n₁ : Fin xn → NumSort S₁.A := eN.symm ∘ n₂
        have hn2 : eN ∘ n₁ = n₂ := by funext j; simp [n₁]
        have huniq : ∀ n₁' : Fin xn → NumSort S₁.A, eN ∘ n₁' = n₂ ↔ n₁' = n₁ := fun n₁' =>
          ⟨fun h => by funext j; simp [n₁, ← h], fun h => by rw [h, hn2]⟩
        have hLHS : (P₁ * matrixOfRel R₁ h1 p) (x₂, n₂) (y₁, m₁) =
            ∑ x₁, L₁ x₂ x₁ * matrixOfRel R₁ h1 p (x₁, n₁) (y₁, m₁) := by
          simp only [Matrix.mul_apply, P₁, Matrix.of_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_eq_single n₁]
          · simp [hn2]
          · intro n₁' _ hne
            have : n₂ ≠ eN ∘ n₁' := fun h => hne ((huniq n₁').mp h.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hRHS : (matrixOfRel R₂ h2 p * P₂) (x₂, n₂) (y₁, m₁) =
            ∑ y₂, matrixOfRel R₂ h2 p (x₂, n₂) (y₂, eN ∘ m₁) * L₂ y₂ y₁ := by
          simp only [Matrix.mul_apply, P₂, Matrix.of_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_eq_single (eN ∘ m₁)]
          · simp
          · intro m₂ _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS, hRHS]
        have hdecomp1 : ∀ x₁, matrixOfRel R₁ h1 p (x₁, n₁) (y₁, m₁) =
            ∑ c : ZMod p, c * (if matrixOfRel R₁ h1 p (x₁, n₁) (y₁, m₁) = c then 1 else 0) :=
          fun x₁ => by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hdecomp2 : ∀ y₂, matrixOfRel R₂ h2 p (x₂, n₂) (y₂, eN ∘ m₁) =
            ∑ c : ZMod p, c * (if matrixOfRel R₂ h2 p (x₂, n₂) (y₂, eN ∘ m₁) = c then 1 else 0) :=
          fun y₂ => by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hLHS' : ∑ x₁, L₁ x₂ x₁ * matrixOfRel R₁ h1 p (x₁, n₁) (y₁, m₁) =
            ∑ x₁, ∑ c : ZMod p,
              L₁ x₂ x₁ * (c * if matrixOfRel R₁ h1 p (x₁, n₁) (y₁, m₁) = c then 1 else 0) :=
          Finset.sum_congr rfl fun x₁ _ => by
            conv_lhs => rw [hdecomp1 x₁]
            rw [Finset.mul_sum]
        have hRHS' : ∑ y₂, matrixOfRel R₂ h2 p (x₂, n₂) (y₂, eN ∘ m₁) * L₂ y₂ y₁ =
            ∑ y₂, ∑ c : ZMod p,
              (c * if matrixOfRel R₂ h2 p (x₂, n₂) (y₂, eN ∘ m₁) = c then 1 else 0) * L₂ y₂ y₁ :=
          Finset.sum_congr rfl fun y₂ _ => by
            conv_lhs => rw [hdecomp2 y₂]
            rw [Finset.sum_mul]
        rw [hLHS', hRHS']
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcompat_c : ∀ x₁ y₁' x₂' y₂',
            I.rel (by omega : k + xe + ye ≤ K)
              (Fin.append (Fin.append u x₁) y₁') (Fin.append (Fin.append v x₂') y₂') →
            (matrixOfRel R₁ h1 p (x₁, n₁) (y₁', m₁) = c ↔
              matrixOfRel R₂ h2 p (x₂', n₂) (y₂', eN ∘ m₁) = c) := by
          intro x₁ y₁' x₂' y₂' hrel
          have hch1 := (h1 (x₁, n₁) (y₁', m₁)).choose_spec
          have hch2 := (h2 (x₂', n₂) (y₂', eN ∘ m₁)).choose_spec
          have hm := (hR_compat x₁ y₁' x₂' y₂' hrel n₁ m₁ _).mp hch1.1
          have heN_cast : ∀ {a : ℕ} (f : Fin a → NumSort S₁.A),
              Fin.cast (congrArg (· + 1) I.card_eq) ∘ f = eN ∘ f := fun _ => rfl
          rw [heN_cast, heN_cast, hn2] at hm
          have hval : (h1 (x₁, n₁) (y₁', m₁)).choose = (h2 (x₂', n₂) (y₂', eN ∘ m₁)).choose :=
            hch2.2 _ hm
          simp only [matrixOfRel_apply, hval]
        have hint_c := congrFun (congrFun (hint
          {q | matrixOfRel R₁ h1 p (q.1, n₁) (q.2, m₁) = c}
          {q | matrixOfRel R₂ h2 p (q.1, n₂) (q.2, eN ∘ m₁) = c}
          hcompat_c) x₂) y₁
        simp only [Matrix.mul_apply, Matrix.of_apply, Set.mem_ofPred_eq] at hint_c
        have hL : ∑ x₁, L₁ x₂ x₁ * (c * if matrixOfRel R₁ h1 p (x₁, n₁) (y₁, m₁) = c then 1 else 0)
            = c * ∑ x₁, L₁ x₂ x₁ *
                (if matrixOfRel R₁ h1 p (x₁, n₁) (y₁, m₁) = c then 1 else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ => by ring
        have hR : ∑ y₂, (c * if matrixOfRel R₂ h2 p (x₂, n₂) (y₂, eN ∘ m₁) = c then 1 else 0) *
              L₂ y₂ y₁ =
            c * ∑ y₂, (if matrixOfRel R₂ h2 p (x₂, n₂) (y₂, eN ∘ m₁) = c then 1 else 0) *
              L₂ y₂ y₁ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => by ring
        rw [hL, hR]
        exact congrArg (c * ·) (by convert hint_c using 2 <;> split_ifs <;> rfl)
      exact matrixRankMod_eq_of_intertwine R₁ h1 R₂ h2 p P₁ P₁' P₂ P₂' hP1 hP1' hP2 hP2' hPM
    constructor
    · rintro ⟨h1, hp, hrk⟩
      have h2 := hdef.mp h1
      exact ⟨h2, hp, hrk.trans (hrank h1 h2 _ hp)⟩
    · rintro ⟨h2, hp, hrk⟩
      have h1 := hdef.mpr h2
      exact ⟨h1, hp, hrk.trans (hrank h1 h2 _ hp).symm⟩

/-- Sentence specialization of `RankGameInvariant.realize_iff`: any `FP + rk` sentence of
element-variable depth `≤ K` agrees on `S₁` and `S₂`. -/
theorem realize_iff_sentence (h0 : I.rel (Nat.zero_le K) Fin.elim0 Fin.elim0)
    (φ : Formula sig .fpRk [] Empty Empty) (hφ : φ.elemVarDepth ≤ K) :
    φ.Realize S₁ RelEnv.empty Empty.elim Empty.elim ↔
      φ.Realize S₂ RelEnv.empty Empty.elim Empty.elim := by
  have h := I.realize_iff φ (k := 0) (by omega) Empty.elim h0
    (I.relEnvCompat_empty Fin.elim0 Fin.elim0) Empty.elim
  have h1 : Fin.elim0 ∘ Empty.elim = (Empty.elim : Empty → S₁.A) := funext fun x => x.elim
  have h2 : Fin.elim0 ∘ Empty.elim = (Empty.elim : Empty → S₂.A) := funext fun x => x.elim
  have h3 : Fin.cast (congrArg (· + 1) I.card_eq) ∘ Empty.elim =
      (Empty.elim : Empty → NumSort S₂.A) := funext fun x => x.elim
  rwa [h1, h2, h3] at h

end RankGameInvariant

end PaperLib.FiniteModelTheory
