module

public import PaperLib.Combinatorics.Additive.TensorAnalyticRank
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Finite-Field Extension Bounds for Tensor Bias, Analytic Rank, and Partition Rank

Existence of finite field extensions of any positive degree, a combinatorial box-power inequality
from iterated convexity, base-change monotonicity of tensor bias and analytic rank under finite
field extensions, and the degree-factor comparison for partition rank under scalar extension.

## Main declarations

* `TensorRank.exists_finiteField_extension_card`
* `TensorRank.card_boxPower_ge`
* `TensorRank.piTensorBias_map_algebraMap_ge`
* `TensorRank.piAnalyticRank_map_algebraMap_le`
* `TensorRank.partitionRank_le_finrank_mul_map_algebraMap`

## References

* W. T. Gowers, Thomas Karam, *Equidistribution of high-rank polynomials with variables
  restricted to subsets of $\mathbb{F}_p$*, arXiv:2209.04932 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function PaperLib PaperLib.Function
open scoped BigOperators

universe u v w

namespace TensorRank

/-! ### Existence of degree-`s` extensions of finite fields -/

/-- Every finite field `F` admits a finite field extension `E` of any prescribed positive degree
`s ≥ 1`, with cardinality `|E| = |F| ^ s`. -/
theorem exists_finiteField_extension_card (F : Type u) [Field F] [Fintype F]
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Module.finrank F E = s ∧ Fintype.card E = Fintype.card F ^ s := by
  let p : ℕ := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have _ : Module.Finite (ZMod p) F := Module.Finite.of_finite
  set n : ℕ := Module.finrank (ZMod p) F
  have hcardF : Fintype.card F = p ^ n := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := F)
  have hn : n ≠ 0 := by
    intro h0
    have h1 : Fintype.card F = 1 := by simpa [h0] using hcardF
    exact (Fintype.one_lt_card (α := F)).ne' h1
  have hns : n * s ≠ 0 := mul_ne_zero hn (by omega)
  let E : Type := GaloisField p (n * s)
  let _ : Fintype E := Fintype.ofFinite E
  have hfinE : Module.finrank (ZMod p) E = n * s := GaloisField.finrank p hns
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) E := ⟨s, hfinE⟩
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := E) hdvd
  let _ : Algebra F E := f.toRingHom.toAlgebra
  have _ : Module.Finite F E := Module.Finite.of_finite
  have hcardE : Fintype.card E = Fintype.card F ^ s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (n * s) hns, pow_mul, hcardF]
  have hfinFE : Module.finrank F E = s := by
    have h1 : Fintype.card E = Fintype.card F ^ Module.finrank F E :=
      Module.card_eq_pow_finrank (K := F) (V := E)
    exact Nat.pow_right_injective Fintype.one_lt_card (h1.symm.trans hcardE)
  exact ⟨E, inferInstance, inferInstance, f.toRingHom.toAlgebra, hfinFE, hcardE⟩

/-! ### Combinatorial box-power inequality -/

private lemma avg_pow_le_avg {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {k : ℕ} (hk : 1 ≤ k) :
    ((∑ i : ι, f i) / (Fintype.card ι : ℝ)) ^ k ≤
      (∑ i : ι, f i ^ k) / (Fintype.card ι : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := f) (fun i _ ↦ hf i) m
  rw [Finset.card_univ] at hpow
  rw [div_pow, div_le_div_iff₀ (pow_pos hc _) hc]
  calc (∑ i : ι, f i) ^ (m + 1) * (Fintype.card ι : ℝ)
      ≤ ((Fintype.card ι : ℝ) ^ m * ∑ i : ι, f i ^ (m + 1)) * (Fintype.card ι : ℝ) :=
        mul_le_mul_of_nonneg_right hpow hc.le
    _ = (∑ i : ι, f i ^ (m + 1)) * (Fintype.card ι : ℝ) ^ (m + 1) := by
        rw [pow_succ]; ring

private def finConsEquiv {d' : ℕ} (α : Fin (d' + 1) → Type*) :
    (α 0 × ∀ i : Fin d', α i.succ) ≃ ∀ i : Fin (d' + 1), α i where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

/-- Combinatorial box-power lemma: for any predicate `P` on a finite product `∀ i : Fin d', A i`
of nonempty finite sets and any integer `s ≥ 1`, the density of `d'`-dimensional `s`-boxes all of
whose `s ^ d'` vertices satisfy `P` is at least the `s ^ d'`-th power of the density of `P`. -/
theorem card_boxPower_ge {d' : ℕ} {A : Fin d' → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (P : (∀ i, A i) → Prop) [DecidablePred P] {s : ℕ} (hs : 1 ≤ s) :
    ((Finset.univ.filter (fun x : ∀ i, A i ↦ P x)).card : ℝ) ^ (s ^ d') /
        ((Fintype.card (∀ i, A i) : ℝ) ^ (s ^ d')) ≤
      ((Finset.univ.filter (fun y : ∀ i, Fin s → A i ↦
          ∀ a : Fin d' → Fin s, P (fun i ↦ y i (a i)))).card : ℝ) /
        (Fintype.card (∀ i, Fin s → A i) : ℝ) := by
  induction d' with
  | zero =>
    rw [pow_zero, pow_one, pow_one]
    have hcard :
        (Finset.univ.filter (fun x : ∀ i : Fin 0, A i ↦ P x)).card =
          (Finset.univ.filter (fun y : ∀ i : Fin 0, Fin s → A i ↦
            ∀ a : Fin 0 → Fin s, P (fun i ↦ y i (a i)))).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨isEmptyElim, fun a ↦ by
            have heq : (fun i : Fin 0 ↦ isEmptyElim i (a i)) = x.val := funext fun i ↦ Fin.elim0 i
            simpa only [heq] using x.property⟩
          invFun := fun y ↦ ⟨isEmptyElim, by
            have hy := y.property isEmptyElim
            have heq : (fun i : Fin 0 ↦ y.val i (isEmptyElim i)) = isEmptyElim :=
              funext fun i ↦ Fin.elim0 i
            simpa only [heq] using hy⟩
          left_inv := fun x ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)
          right_inv := fun y ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
    have htot :
        Fintype.card (∀ i : Fin 0, A i) = Fintype.card (∀ i : Fin 0, Fin s → A i) :=
      Fintype.card_congr (Equiv.ofUnique _ _)
    rw [hcard, htot]
  | succ d' ih =>
    classical
    let A' : Fin d' → Type _ := fun i ↦ A i.succ
    let eX : (A 0 × ∀ i : Fin d', A' i) ≃ ∀ i : Fin (d' + 1), A i := finConsEquiv A
    let eY : ((Fin s → A 0) × ∀ i : Fin d', Fin s → A' i) ≃
        ∀ i : Fin (d' + 1), Fin s → A i := finConsEquiv (fun i ↦ Fin s → A i)
    let Q : (Fin s → A 0) → (∀ i : Fin d', A' i) → Prop :=
      fun y0 x' ↦ ∀ j : Fin s, P (Fin.cons (y0 j) x')
    have hcardX : Fintype.card (∀ i : Fin (d' + 1), A i) =
        Fintype.card (A 0) * Fintype.card (∀ i : Fin d', A' i) := by
      rw [← Fintype.card_prod]; exact Fintype.card_congr eX.symm
    have hcardY : Fintype.card (∀ i : Fin (d' + 1), Fin s → A i) =
        Fintype.card (Fin s → A 0) * Fintype.card (∀ i : Fin d', Fin s → A' i) := by
      rw [← Fintype.card_prod]; exact Fintype.card_congr eY.symm
    have hnumY :
        ((Finset.univ.filter (fun y : ∀ i : Fin (d' + 1), Fin s → A i ↦
            ∀ a : Fin (d' + 1) → Fin s, P (fun i ↦ y i (a i)))).card : ℝ) =
          ∑ y0 : Fin s → A 0,
            ((Finset.univ.filter (fun y' : ∀ i : Fin d', Fin s → A' i ↦
              ∀ a' : Fin d' → Fin s, Q y0 (fun i ↦ y' i (a' i)))).card : ℝ) := by
      norm_cast
      rw [← Fintype.card_subtype]
      have hiff (p : (Fin s → A 0) × ∀ i : Fin d', Fin s → A' i) :
          (∀ a : Fin (d' + 1) → Fin s, P (fun i ↦ eY p i (a i))) ↔
            ∀ a' : Fin d' → Fin s, Q p.1 (fun i ↦ p.2 i (a' i)) := by
        constructor
        · intro h a' j
          have ha := h (Fin.cons (α := fun _ ↦ Fin s) j a')
          have heq : (fun i : Fin (d' + 1) ↦ eY p i (Fin.cons (α := fun _ ↦ Fin s) j a' i)) =
              Fin.cons (p.1 j) (fun i ↦ p.2 i (a' i)) :=
            funext fun i ↦ Fin.cases (by simp [eY, finConsEquiv])
              (fun _ ↦ by simp [eY, finConsEquiv]) i
          simpa only [heq] using ha
        · intro h a
          have ha := h (fun i ↦ a i.succ) (a 0)
          have heq : Fin.cons (p.1 (a 0)) (fun i ↦ p.2 i (a i.succ)) =
              (fun i : Fin (d' + 1) ↦ eY p i (a i)) :=
            funext fun i ↦ Fin.cases (by simp [eY, finConsEquiv])
              (fun _ ↦ by simp [eY, finConsEquiv]) i
          simpa only [heq] using ha
      calc Fintype.card { y : ∀ i : Fin (d' + 1), Fin s → A i //
              ∀ a : Fin (d' + 1) → Fin s, P (fun i ↦ y i (a i)) }
          = Fintype.card { p : (Fin s → A 0) × ∀ i : Fin d', Fin s → A' i //
              ∀ a' : Fin d' → Fin s, Q p.1 (fun i ↦ p.2 i (a' i)) } :=
            Fintype.card_congr
              { toFun := fun y ↦ ⟨eY.symm y.val, (hiff (eY.symm y.val)).mp (by
                  simpa only [eY.apply_symm_apply] using y.property)⟩
                invFun := fun p ↦ ⟨eY p.val, (hiff p.val).mpr p.property⟩
                left_inv := fun y ↦ Subtype.ext (eY.apply_symm_apply y.val)
                right_inv := fun p ↦ Subtype.ext (eY.symm_apply_apply p.val) }
        _ = ∑ y0 : Fin s → A 0,
              (Finset.univ.filter (fun y' : ∀ i : Fin d', Fin s → A' i ↦
                ∀ a' : Fin d' → Fin s, Q y0 (fun i ↦ y' i (a' i)))).card := by
            rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y0 _ ↦ ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hswap :
        ∑ y0 : Fin s → A 0,
          ((Finset.univ.filter (fun x' : ∀ i : Fin d', A' i ↦ Q y0 x')).card : ℝ) =
          ∑ x' : ∀ i : Fin d', A' i,
            ((Finset.univ.filter (fun u : A 0 ↦ P (Fin.cons u x'))).card : ℝ) ^ s := by
      norm_cast
      have h1 : ∀ y0 : Fin s → A 0,
          (Finset.univ.filter (fun x' : ∀ i : Fin d', A' i ↦ Q y0 x')).card =
            ∑ x' : ∀ i : Fin d', A' i, if Q y0 x' then 1 else 0 := fun y0 ↦ by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← Fintype.card_subtype]
      have hbox : Fintype.card { y0 : Fin s → A 0 // Q y0 x' } =
          Fintype.card (Fin s → { u : A 0 // P (Fin.cons u x') }) :=
        Fintype.card_congr
          { toFun := fun y0 j ↦ ⟨y0.val j, y0.property j⟩
            invFun := fun f ↦ ⟨fun j ↦ (f j).val, fun j ↦ (f j).property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hbox, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
    have hnumX :
        ((Finset.univ.filter (fun x : ∀ i : Fin (d' + 1), A i ↦ P x)).card : ℝ) =
          ∑ x' : ∀ i : Fin d', A' i,
            ((Finset.univ.filter (fun u : A 0 ↦ P (Fin.cons u x'))).card : ℝ) := by
      norm_cast
      rw [← Fintype.card_subtype]
      calc Fintype.card { x : ∀ i : Fin (d' + 1), A i // P x }
          = Fintype.card { p : A 0 × ∀ i : Fin d', A' i // P (Fin.cons p.1 p.2) } :=
            Fintype.card_congr
              { toFun := fun x ↦ ⟨eX.symm x.val, by
                  have heq : Fin.cons (eX.symm x.val).1 (eX.symm x.val).2 = x.val :=
                    eX.apply_symm_apply x.val
                  simpa only [heq] using x.property⟩
                invFun := fun p ↦ ⟨eX p.val, p.property⟩
                left_inv := fun x ↦ Subtype.ext (eX.apply_symm_apply x.val)
                right_inv := fun p ↦ Subtype.ext (eX.symm_apply_apply p.val) }
        _ = ∑ x' : ∀ i : Fin d', A' i,
              (Finset.univ.filter (fun u : A 0 ↦ P (Fin.cons u x'))).card := by
            rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
              Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hpos0 : (0 : ℝ) < Fintype.card (A 0) := Nat.cast_pos.mpr Fintype.card_pos
    have hpos' : (0 : ℝ) < Fintype.card (∀ i : Fin d', A' i) := Nat.cast_pos.mpr Fintype.card_pos
    have hposY0 : (0 : ℝ) < Fintype.card (Fin s → A 0) := Nat.cast_pos.mpr Fintype.card_pos
    have hcardY0 : (Fintype.card (Fin s → A 0) : ℝ) = (Fintype.card (A 0) : ℝ) ^ s := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hstep1 :
        ((Finset.univ.filter (fun x : ∀ i : Fin (d' + 1), A i ↦ P x)).card : ℝ) ^ s /
            ((Fintype.card (∀ i : Fin (d' + 1), A i) : ℝ) ^ s) ≤
          (∑ y0 : Fin s → A 0,
              ((Finset.univ.filter (fun x' : ∀ i : Fin d', A' i ↦ Q y0 x')).card : ℝ) /
                (Fintype.card (∀ i : Fin d', A' i) : ℝ)) /
            (Fintype.card (Fin s → A 0) : ℝ) := by
      rw [← div_pow, hnumX, hcardX, Nat.cast_mul, ← Finset.sum_div, hswap, hcardY0]
      have havg := avg_pow_le_avg
        (f := fun x' : ∀ i : Fin d', A' i ↦
          ((Finset.univ.filter (fun u : A 0 ↦ P (Fin.cons u x'))).card : ℝ) /
            (Fintype.card (A 0) : ℝ))
        (fun _ ↦ by positivity) hs
      simpa only [← Finset.sum_div, div_div, div_pow, mul_comm] using havg
    have hstep2 :
        ((∑ y0 : Fin s → A 0,
              ((Finset.univ.filter (fun x' : ∀ i : Fin d', A' i ↦ Q y0 x')).card : ℝ) /
                (Fintype.card (∀ i : Fin d', A' i) : ℝ)) /
            (Fintype.card (Fin s → A 0) : ℝ)) ^ (s ^ d') ≤
          (∑ y0 : Fin s → A 0,
              (((Finset.univ.filter (fun x' : ∀ i : Fin d', A' i ↦ Q y0 x')).card : ℝ) /
                (Fintype.card (∀ i : Fin d', A' i) : ℝ)) ^ (s ^ d')) /
            (Fintype.card (Fin s → A 0) : ℝ) :=
      avg_pow_le_avg
        (f := fun y0 : Fin s → A 0 ↦
          ((Finset.univ.filter (fun x' : ∀ i : Fin d', A' i ↦ Q y0 x')).card : ℝ) /
            (Fintype.card (∀ i : Fin d', A' i) : ℝ))
        (fun _ ↦ by positivity) (Nat.one_le_pow d' s hs)
    have hstep3 :
        (∑ y0 : Fin s → A 0,
            (((Finset.univ.filter (fun x' : ∀ i : Fin d', A' i ↦ Q y0 x')).card : ℝ) /
              (Fintype.card (∀ i : Fin d', A' i) : ℝ)) ^ (s ^ d')) /
          (Fintype.card (Fin s → A 0) : ℝ) ≤
        ((Finset.univ.filter (fun y : ∀ i : Fin (d' + 1), Fin s → A i ↦
            ∀ a : Fin (d' + 1) → Fin s, P (fun i ↦ y i (a i)))).card : ℝ) /
          (Fintype.card (∀ i : Fin (d' + 1), Fin s → A i) : ℝ) := by
      rw [hnumY, hcardY, Nat.cast_mul, mul_comm (Fintype.card (Fin s → A 0) : ℝ), ← div_div]
      refine div_le_div_of_nonneg_right ?_ hposY0.le
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun y0 _ ↦ ?_
      simpa only [div_pow] using ih (Q y0)
    calc ((Finset.univ.filter (fun x : ∀ i : Fin (d' + 1), A i ↦ P x)).card : ℝ) ^ (s ^ (d' + 1)) /
            ((Fintype.card (∀ i : Fin (d' + 1), A i) : ℝ) ^ (s ^ (d' + 1)))
        = (((Finset.univ.filter (fun x : ∀ i : Fin (d' + 1), A i ↦ P x)).card : ℝ) ^ s /
            ((Fintype.card (∀ i : Fin (d' + 1), A i) : ℝ) ^ s)) ^ (s ^ d') := by
          rw [pow_succ', ← div_pow, ← div_pow, ← pow_mul]
      _ ≤ ((∑ y0 : Fin s → A 0,
              ((Finset.univ.filter (fun x' : ∀ i : Fin d', A' i ↦ Q y0 x')).card : ℝ) /
                (Fintype.card (∀ i : Fin d', A' i) : ℝ)) /
            (Fintype.card (Fin s → A 0) : ℝ)) ^ (s ^ d') :=
          pow_le_pow_left₀ (by positivity) hstep1 _
      _ ≤ _ := hstep2.trans hstep3

/-! ### Base-change monotonicity of tensor bias and analytic rank -/

/-- Extending scalars from a finite field `F` to a finite extension `E` raises tensor bias by at
least the power `[E : F] ^ d'` for an order-`(d' + 1)` tensor. -/
theorem piTensorBias_map_algebraMap_ge {d' : ℕ} {F : Type u} [Field F] [Finite F]
    {E : Type w} [Field E] [Finite E] [Algebra F E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → F) :
    piTensorBias T ^ (Module.finrank F E ^ d') ≤
      piTensorBias (fun idx ↦ algebraMap F E (T idx)) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  have _ : Module.Finite F E := Module.Finite.of_finite
  set s : ℕ := Module.finrank F E
  have hs : 1 ≤ s := Module.finrank_pos
  let b : Module.Basis (Fin s) F E := Module.finBasis F E
  let coordEquiv : ∀ i : Fin d', (X i.succ → E) ≃ (Fin s → X i.succ → F) := fun i ↦
    { toFun := fun f j a ↦ b.repr (f a) j
      invFun := fun g a ↦ ∑ j : Fin s, g j a • b j
      left_inv := fun f ↦ funext fun a ↦ b.sum_repr (f a)
      right_inv := fun g ↦ funext fun j ↦ funext fun a ↦ by
        simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] }
  let e : (∀ i : Fin d', X i.succ → E) ≃ (∀ i : Fin d', Fin s → X i.succ → F) :=
    Equiv.piCongrRight coordEquiv
  let P : (∀ i : Fin d', X i.succ → F) → Prop := fun x ↦
    ∀ v : X 0 → F, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) v x) = 0
  let T_E : (∀ i : Fin (d' + 1), X i) → E := fun idx ↦ algebraMap F E (T idx)
  have hmap : ∀ y : ∀ i : Fin d', Fin s → X i.succ → F,
      (∀ a : Fin d' → Fin s, P (fun i ↦ y i (a i))) →
      ∀ u : X 0 → E, toMultilinearMap T_E (Fin.cons (α := fun i ↦ X i → E) u (e.symm y)) = 0 := by
    intro y hy u
    rw [toMultilinearMap_apply]
    have hterm (idx : ∀ i : Fin (d' + 1), X i) :
        T_E idx * ∏ i : Fin (d' + 1),
            Fin.cons (α := fun i ↦ X i → E) u (e.symm y) i (idx i) =
          ∑ k : Fin s, ∑ a : Fin d' → Fin s,
            (b k * ∏ i : Fin d', b (a i)) *
              algebraMap F E (T idx * (b.repr (u (idx 0)) k *
                ∏ i : Fin d', y i (a i) (idx i.succ))) := by
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
      have hu : u (idx 0) = ∑ k : Fin s, algebraMap F E (b.repr (u (idx 0)) k) * b k := by
        simpa only [Algebra.smul_def] using (b.sum_repr (u (idx 0))).symm
      have hy_prod :
          ∏ i : Fin d', (e.symm y i) (idx i.succ) =
            ∑ a : Fin d' → Fin s,
              algebraMap F E (∏ i : Fin d', y i (a i) (idx i.succ)) * ∏ i : Fin d', b (a i) := by
        have hcoord (i : Fin d') :
            (e.symm y i) (idx i.succ) =
              ∑ j : Fin s, algebraMap F E (y i j (idx i.succ)) * b j := by
          change ∑ j : Fin s, y i j (idx i.succ) • b j = _
          simp_rw [Algebra.smul_def]
        simp_rw [hcoord, Fintype.prod_sum, Finset.prod_mul_distrib, map_prod]
      conv_lhs => rw [hu, hy_prod]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [T_E, map_mul]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.mul_sum, ← map_sum]
    have hzero :
        ∑ idx : ∀ i : Fin (d' + 1), X i,
            T idx * (b.repr (u (idx 0)) k * ∏ i : Fin d', y i (a i) (idx i.succ)) = 0 := by
      have hml := hy a (fun a₀ ↦ b.repr (u a₀) k)
      rw [toMultilinearMap_apply] at hml
      refine (Finset.sum_congr rfl fun idx _ ↦ ?_).trans hml
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
    rw [hzero, map_zero, mul_zero]
  have hcard_le :
      (Finset.univ.filter (fun y : ∀ i : Fin d', Fin s → X i.succ → F ↦
          ∀ a : Fin d' → Fin s, P (fun i ↦ y i (a i)))).card ≤
        (Finset.univ.filter (fun x : ∀ i : Fin d', X i.succ → E ↦
          ∀ u : X 0 → E, toMultilinearMap T_E (Fin.cons (α := fun i ↦ X i → E) u x) = 0)).card := by
    refine Finset.card_le_card_of_injOn e.symm ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, hmap y hy.2⟩
    · intro y₁ _ y₂ _ h
      exact e.symm.injective h
  have hbox := card_boxPower_ge (A := fun i : Fin d' ↦ X i.succ → F) P hs
  rw [piTensorBias_succ, piTensorBias_succ]
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [div_pow]
  refine hbox.trans ?_
  rw [Fintype.card_congr e.symm]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg _)

/-- Extending scalars from a finite field `F` to a finite extension `E` multiplies analytic rank by
at most `[E : F] ^ (d - 2)` for every order-`d` tensor with `d ≥ 2`. -/
theorem piAnalyticRank_map_algebraMap_le {d : ℕ} (hd : 2 ≤ d)
    {F : Type u} [Field F] [Fintype F]
    {E : Type w} [Field E] [Fintype E] [Algebra F E]
    {X : Fin d → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin d, X i) → F) :
    piAnalyticRank (fun idx ↦ algebraMap F E (T idx)) ≤
      ((Module.finrank F E : ℝ) ^ (d - 2)) * piAnalyticRank T := by
  obtain ⟨d'', rfl⟩ := Nat.exists_eq_add_of_le' hd
  have _ : Module.Finite F E := Module.Finite.of_finite
  set s : ℕ := Module.finrank F E
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr Module.finrank_pos
  let T_E : (∀ i : Fin (d'' + 2), X i) → E := fun idx ↦ algebraMap F E (T idx)
  have hbias := piTensorBias_map_algebraMap_ge (d' := d'' + 1) (E := E) T
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq_nonneg : (0 : ℝ) ≤ Fintype.card F := (zero_lt_one.trans hq).le
  have hcardE : (Fintype.card E : ℝ) = (Fintype.card F : ℝ) ^ s := by
    have hc := Module.card_eq_pow_finrank (K := F) (V := E)
    exact_mod_cast hc
  have h1 : piTensorBias T ^ (s ^ (d'' + 1)) =
      (Fintype.card F : ℝ) ^ (-(((s : ℝ) ^ (d'' + 1)) * piAnalyticRank T)) := by
    rw [piTensorBias_eq_rpow_neg_piAnalyticRank (by omega) T,
      ← Real.rpow_natCast, ← Real.rpow_mul hq_nonneg]
    congr 1
    push_cast
    ring
  have h2 : piTensorBias T_E =
      (Fintype.card F : ℝ) ^ (-((s : ℝ) * piAnalyticRank T_E)) := by
    rw [piTensorBias_eq_rpow_neg_piAnalyticRank (by omega) T_E, hcardE,
      ← Real.rpow_natCast, ← Real.rpow_mul hq_nonneg]
    congr 1
    ring
  rw [h1, h2, Real.rpow_le_rpow_left_iff hq] at hbias
  have hle : (s : ℝ) * piAnalyticRank T_E ≤ (s : ℝ) * ((s : ℝ) ^ d'' * piAnalyticRank T) := by
    have hpow : (s : ℝ) ^ (d'' + 1) = (s : ℝ) * (s : ℝ) ^ d'' := pow_succ' (s : ℝ) d''
    rw [hpow] at hbias
    linarith
  have hfin : piAnalyticRank T_E ≤ (s : ℝ) ^ d'' * piAnalyticRank T :=
    le_of_mul_le_mul_left hle hs_pos
  simpa only [Nat.add_sub_cancel] using hfin

/-! ### Partition rank under finite field extensions -/

/-- Extending scalars from a field `F` to a finite-dimensional extension `E` decreases partition
rank by at most a factor of `[E : F]`:
`partitionRank T ≤ [E : F] * partitionRank (algebraMap F E ∘ T)`. -/
theorem partitionRank_le_finrank_mul_map_algebraMap {d : ℕ} (hd : 2 ≤ d)
    {F : Type u} [Field F]
    {E : Type w} [Field E] [Algebra F E] [Module.Finite F E]
    {X : Fin d → Type v} [∀ i, Finite (X i)]
    (T : (∀ i : Fin d, X i) → F) :
    Function.partitionRank T ≤
      Module.finrank F E * Function.partitionRank (fun idx ↦ algebraMap F E (T idx)) := by
  set s : ℕ := Module.finrank F E
  let b : Module.Basis (Fin s) F E := Module.finBasis F E
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span F ({(1 : E)} : Set E))
  let e1 : F ≃ₗ[F] Submodule.span F ({(1 : E)} : Set E) :=
    LinearEquiv.toSpanNonzeroSingleton F E 1 one_ne_zero
  let φ : E →ₗ[F] F := e1.symm.toLinearMap.comp (Submodule.projectionOnto _ Q hQ)
  have hφ_one : φ 1 = 1 := by
    change e1.symm (Submodule.projectionOnto _ Q hQ 1) = 1
    have hmem : (1 : E) ∈ Submodule.span F ({(1 : E)} : Set E) :=
      Submodule.mem_span_singleton_self 1
    rw [Submodule.projectionOnto_apply_left hQ ⟨1, hmem⟩]
    rw [← LinearEquiv.toSpanNonzeroSingleton_one F E 1 one_ne_zero]
    exact e1.symm_apply_apply 1
  have hφ_alg (c : F) : φ (algebraMap F E c) = c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ_one, smul_eq_mul, mul_one]
  let T_E : (∀ i : Fin d, X i) → E := fun idx ↦ algebraMap F E (T idx)
  have hpr : Function.HasPartitionRankLe T_E (Function.partitionRank T_E) :=
    Function.hasPartitionRankLe_partitionRank (by simpa [Fintype.card_fin] using hd) T_E
  rw [Function.hasPartitionRankLe_def] at hpr
  obtain ⟨m, S, hm, hS1, hSsum⟩ := hpr
  have hcomp_one (a : Fin m) : Function.HasPartitionRankLe (fun x ↦ φ (S a x)) s := by
    obtain ⟨I, hI, hI_ne, f, g, hfg⟩ := isPartitionRankOne_fin_iff.mp (hS1 a)
    let R : Fin s → (∀ i : Fin d, X i) → F := fun j x ↦
      b.repr (f (fun i ↦ x i.val)) j * φ (b j * g (fun i ↦ x i.val))
    rw [Function.hasPartitionRankLe_def]
    refine ⟨s, R, le_rfl, fun j ↦ isPartitionRankOne_fin_iff.mpr
      ⟨I, hI, hI_ne, fun u ↦ b.repr (f u) j, fun v ↦ φ (b j * g v), fun _ ↦ rfl⟩, ?_⟩
    funext x
    rw [Finset.sum_apply, hfg x, ← b.sum_repr (f (fun i ↦ x i.val)), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
  have hT_eq : T = ∑ a : Fin m, (fun x ↦ φ (S a x)) := by
    funext x
    rw [Finset.sum_apply, ← map_sum, ← Finset.sum_apply, ← hSsum]
    exact (hφ_alg (T x)).symm
  have hT_le : Function.HasPartitionRankLe T (∑ _a : Fin m, s) := by
    rw [hT_eq]
    exact Function.hasPartitionRankLe_sum Finset.univ (fun a _ ↦ hcomp_one a)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hT_le
  exact hT_le.partitionRank_le.trans (Nat.mul_le_mul_left s hm)

end TensorRank
