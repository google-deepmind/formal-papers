module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import PaperLib.LinearAlgebra.Tensor.TensorSemiring

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor Degeneration, Weight Degeneration, Bini Extraction, and Rational Specialization

Over any field `F` and tensor order `k ≥ 2`, a `k`-th order tensor `T` *degenerates* to `S` with
leading degree `a` (`DegeneratesToWithOrder a S T`) if polynomial local matrices `L_d(ε)` over
`Polynomial F` yield vanishing coefficients in all degrees `< a` and degree-`a` coefficient `S`.

This module develops the calculus of polynomial degenerations on `PaperLib.TensorSemiring k F`:

1. **Preorder and semiring compatibility** (`DegeneratesTo.refl`, `DegeneratesTo.trans`,
   `DegeneratesTo.add`, `DegeneratesTo.mul`, `DegeneratesTo.pow`).
2. **Monomial weight degeneration** (`degeneratesTo_of_weights`): assigning integer weights
   `w d j : ℤ` to coordinates degenerates any array to its minimum-weight homogeneous component.
3. **Bini coefficient extraction** (`DegeneratesToWithOrder.pow_le_choose_mul`,
   `DegeneratesTo.asymptoticLe`, `DegeneratesTo.spectralPoint_le`): a degree-`a` degeneration yields
   `S ^ N ≤ Nat.choose (a * N + k - 1) (k - 1) * T ^ N` for all `N : ℕ`, hence `S ≲ T`.
4. **Rational specialization** (`degeneratesTo_natCast_of_rank_ratFunc_le`): a rank-`r`
   expression over `RatFunc F` clears denominators to give a degeneration `T ⊴ r` over `F`.

## Main definitions

- `PaperLib.TensorSemiring.ArrayDegeneratesWithOrder`: array-level polynomial degeneration of
  leading degree `a`.
- `PaperLib.TensorSemiring.DegeneratesToWithOrder`, `PaperLib.TensorSemiring.DegeneratesTo`:
  degeneration on `TensorSemiring k F`.

## Main results

- `PaperLib.TensorSemiring.DegeneratesTo.trans`, `DegeneratesTo.add`, `DegeneratesTo.mul`:
  transitivity and semiring compatibility of degeneration.
- `PaperLib.TensorSemiring.degeneratesTo_of_weights`: monomial weight degeneration.
- `PaperLib.TensorSemiring.DegeneratesToWithOrder.pow_le_choose_mul`,
  `PaperLib.TensorSemiring.DegeneratesTo.asymptoticLe`: Bini coefficient extraction.
- `PaperLib.TensorSemiring.degeneratesTo_natCast_of_rank_ratFunc_le`: rational specialization over
  `RatFunc F`.

## References

* D. Bini, *Relations between exact and approximate bilinear algorithms. Applications*, Calcolo 17
  (1980), 87–97. doi:10.1007/BF02575865
* P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer, 1997.
  doi:10.1007/978-3-662-03338-8
* Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*,
  arXiv:2610.34273 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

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

private theorem applyLocal_entry_eq {k : ℕ} {R : Type*} [CommSemiring R]
    {S T : TensorArray k R}
    {L : ∀ d : Fin k, Matrix (Fin (S.dims d)) (Fin (T.dims d)) R}
    (h : T.applyLocal S.dims_pos L = S) (j : ∀ d, Fin (S.dims d)) :
    (∑ i : ∀ d, Fin (T.dims d), T.entry i * ∏ d, L d (j d) (i d)) = S.entry j := by
  rcases S with ⟨sd, sp, se⟩
  change TensorArray.mk sd sp (T.applyLocal sp L).entry = TensorArray.mk sd sp se at h
  injection h with _ he
  exact congrFun he j

section Degeneration

variable {k : ℕ} [Fact (2 ≤ k)] {F : Type*} [Field F]

/-- Array-level polynomial degeneration of leading degree `a`: `L(ε) · T` has zero coefficients in
all degrees `< a` and degree-`a` coefficient equal to `S`. -/
@[expose] def ArrayDegeneratesWithOrder (a : ℕ) (S T : TensorArray k F) : Prop :=
  ∃ L : ∀ d : Fin k, Matrix (Fin (S.dims d)) (Fin (T.dims d)) (Polynomial F),
    ∀ j : ∀ d, Fin (S.dims d),
      let P : Polynomial F :=
        ∑ i : ∀ d, Fin (T.dims d), Polynomial.C (T.entry i) * ∏ d : Fin k, L d (j d) (i d)
      (∀ t < a, P.coeff t = 0) ∧ P.coeff a = S.entry j

/-- **Degeneration with leading degree `a`** on `TensorSemiring k F` (`0 ⊴ T` always; `S ⊴ 0` iff
`S = 0`). -/
@[expose] def DegeneratesToWithOrder (a : ℕ) : TensorSemiring k F → TensorSemiring k F → Prop
  | Option.none, _ => True
  | Option.some _, Option.none => False
  | Option.some qS, Option.some qT =>
    Quotient.lift₂ (fun S T : {X : TensorArray k F // X.IsNonzero} ↦
      ArrayDegeneratesWithOrder a S.val T.val)
      (fun S₁ T₁ S₂ T₂ hS hT ↦ propext <| by
        have hcongr : ∀ {X₁ Y₁ X₂ Y₂ : TensorArray k F},
            X₁.CoordPermEquiv X₂ → Y₁.CoordPermEquiv Y₂ →
            ArrayDegeneratesWithOrder a X₁ Y₁ → ArrayDegeneratesWithOrder a X₂ Y₂ := by
          intro X₁ Y₁ X₂ Y₂ ⟨σX, hσX⟩ ⟨σY, hσY⟩ ⟨L, hL⟩
          let L' : ∀ d : Fin k, Matrix (Fin (X₂.dims d)) (Fin (Y₂.dims d)) (Polynomial F) :=
            fun d ↦ Matrix.of fun j₂ i₂ ↦ L d (σX d j₂) (σY d i₂)
          refine ⟨L', fun j₂ ↦ ?_⟩
          have hsum_eq :
              (∑ i₂ : ∀ d, Fin (Y₂.dims d),
                Polynomial.C (Y₂.entry i₂) * ∏ d, L' d (j₂ d) (i₂ d)) =
              ∑ i₁ : ∀ d, Fin (Y₁.dims d),
                Polynomial.C (Y₁.entry i₁) * ∏ d, L d (σX d (j₂ d)) (i₁ d) := by
            let eY : (∀ d, Fin (Y₂.dims d)) ≃ (∀ d, Fin (Y₁.dims d)) :=
              { toFun := fun i₂ d ↦ σY d (i₂ d)
                invFun := fun i₁ d ↦ (σY d).symm (i₁ d)
                left_inv := fun i₂ ↦ funext fun d ↦ (σY d).symm_apply_apply (i₂ d)
                right_inv := fun i₁ ↦ funext fun d ↦ (σY d).apply_symm_apply (i₁ d) }
            rw [← eY.sum_comp]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [hσY i₂]
            dsimp only [L', eY, Equiv.coe_fn_mk, Matrix.of_apply]
          dsimp only
          rw [hsum_eq, hσX j₂]
          exact hL (fun d ↦ σX d (j₂ d))
        exact ⟨hcongr hS hT, hcongr hS.symm hT.symm⟩)
      qS qT

/-- **Degeneration** `S ⊴ T`: `DegeneratesToWithOrder a S T` for some leading degree `a : ℕ`. -/
@[expose] def DegeneratesTo (S T : TensorSemiring k F) : Prop :=
  ∃ a : ℕ, DegeneratesToWithOrder a S T

omit [Fact (2 ≤ k)] in
@[simp]
theorem degeneratesToWithOrder_zero_left (a : ℕ) (T : TensorSemiring k F) :
    DegeneratesToWithOrder a (0 : TensorSemiring k F) T := trivial

omit [Fact (2 ≤ k)] in
@[simp]
theorem degeneratesTo_zero_left (T : TensorSemiring k F) :
    DegeneratesTo (0 : TensorSemiring k F) T := ⟨0, trivial⟩

omit [Fact (2 ≤ k)] in
theorem DegeneratesToWithOrder.of_le {S T : TensorSemiring k F} (h : S ≤ T) :
    DegeneratesToWithOrder 0 S T := by
  rcases S with _ | qS <;> rcases T with _ | qT
  · trivial
  · trivial
  · exact False.elim (not_some_le_zero qS h)
  · obtain ⟨S, rfl⟩ := Quotient.exists_rep qS
    obtain ⟨T, rfl⟩ := Quotient.exists_rep qT
    obtain ⟨L, hL⟩ := (some_le_some_iff S T).mp h
    refine ⟨fun d ↦ (L d).map Polynomial.C, fun j ↦ ⟨fun t ht ↦ by omega, ?_⟩⟩
    have hj := applyLocal_entry_eq hL j
    have hpoly : (∑ i, Polynomial.C (T.val.entry i) * ∏ d, (L d).map Polynomial.C (j d) (i d)) =
        Polynomial.C (S.val.entry j) := by
      rw [← hj, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_prod]; rfl
    exact (congrArg (fun P : Polynomial F ↦ P.coeff 0) hpoly).trans Polynomial.coeff_C_zero

omit [Fact (2 ≤ k)] in
theorem DegeneratesTo.of_le {S T : TensorSemiring k F} (h : S ≤ T) : DegeneratesTo S T :=
  ⟨0, DegeneratesToWithOrder.of_le h⟩

omit [Fact (2 ≤ k)] in
theorem DegeneratesTo.refl (T : TensorSemiring k F) : DegeneratesTo T T :=
  DegeneratesTo.of_le le_rfl

/-- Shift the leading degree of a degeneration upward by multiplying leg `0` by `X ^ b`. -/
theorem DegeneratesToWithOrder.shift {a : ℕ} {S T : TensorSemiring k F}
    (h : DegeneratesToWithOrder a S T) (b : ℕ) : DegeneratesToWithOrder (a + b) S T := by
  have hk2 : 2 ≤ k := Fact.out
  rcases S with _ | qS <;> rcases T with _ | qT
  · trivial
  · trivial
  · exact False.elim h
  · obtain ⟨S, rfl⟩ := Quotient.exists_rep qS
    obtain ⟨T, rfl⟩ := Quotient.exists_rep qT
    obtain ⟨L, hL⟩ := h
    let d₀ : Fin k := ⟨0, by omega⟩
    let L' : ∀ d : Fin k, Matrix (Fin (S.val.dims d)) (Fin (T.val.dims d)) (Polynomial F) :=
      fun d ↦ Matrix.of fun j i ↦ (if d = d₀ then Polynomial.X ^ b else 1) * L d j i
    refine ⟨L', fun j ↦ ?_⟩
    have hP : (∑ i, Polynomial.C (T.val.entry i) * ∏ d, L' d (j d) (i d)) =
        Polynomial.X ^ b * (∑ i, Polynomial.C (T.val.entry i) * ∏ d, L d (j d) (i d)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hprod : ∏ d, L' d (j d) (i d) = Polynomial.X ^ b * ∏ d, L d (j d) (i d) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d₀),
          ← Finset.mul_prod_erase Finset.univ (fun d ↦ L d (j d) (i d)) (Finset.mem_univ d₀)]
        have h0 : L' d₀ (j d₀) (i d₀) = Polynomial.X ^ b * L d₀ (j d₀) (i d₀) := by simp [L']
        have hrest : ∏ d ∈ Finset.univ.erase d₀, L' d (j d) (i d) =
            ∏ d ∈ Finset.univ.erase d₀, L d (j d) (i d) :=
          Finset.prod_congr rfl fun d hd ↦ by simp [L', Finset.ne_of_mem_erase hd]
        rw [h0, hrest]; ring
      rw [hprod]; ring
    dsimp only; rw [hP]
    obtain ⟨hvan, hlead⟩ := hL j
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · by_cases htb : t < b
      · rw [Polynomial.coeff_X_pow_mul', ifNeg (not_le_of_gt htb)]
      · have hle : b ≤ t := Nat.not_lt.mp htb
        rw [Polynomial.coeff_X_pow_mul', ifPos hle, hvan (t - b) (by omega)]
    · rw [Polynomial.coeff_X_pow_mul, hlead]

omit [Fact (2 ≤ k)] in
/-- **Transitivity of degeneration**: `A ⊴ B → B ⊴ C → A ⊴ C`. -/
theorem DegeneratesTo.trans {A B C : TensorSemiring k F}
    (hAB : DegeneratesTo A B) (hBC : DegeneratesTo B C) : DegeneratesTo A C := by
  obtain ⟨a₁, h₁⟩ := hAB
  obtain ⟨a₂, h₂⟩ := hBC
  rcases A with _ | qA
  · exact ⟨0, trivial⟩
  · rcases B with _ | qB
    · exact False.elim h₁
    · rcases C with _ | qC
      · exact False.elim h₂
      · obtain ⟨⟨AA, _⟩, rfl⟩ := Quotient.exists_rep qA
        obtain ⟨⟨BA, _⟩, rfl⟩ := Quotient.exists_rep qB
        obtain ⟨⟨CA, _⟩, rfl⟩ := Quotient.exists_rep qC
        obtain ⟨L₁, hL₁⟩ := h₁
        obtain ⟨L₂, hL₂⟩ := h₂
        classical
        let Q₁ : (∀ d, Fin (AA.dims d)) → (∀ d, Fin (BA.dims d)) → Polynomial F :=
          fun jA iB ↦ ∏ d : Fin k, L₁ d (jA d) (iB d)
        let P₂ : (∀ d, Fin (BA.dims d)) → Polynomial F := fun iB ↦
          ∑ iC, Polynomial.C (CA.entry iC) * ∏ d, L₂ d (iB d) (iC d)
        let D : ℕ := (Finset.univ.sup fun p : (∀ d, Fin (AA.dims d)) × (∀ d, Fin (BA.dims d)) ↦
          (Q₁ p.1 p.2).natDegree) + a₁ + 1
        have hD_pos : 1 ≤ D := by dsimp [D]; omega
        have ha₁_lt : a₁ < D := by dsimp [D]; omega
        have hQ₁_lt : ∀ jA iB, (Q₁ jA iB).natDegree < D := fun jA iB ↦ by
          have hle := Finset.le_sup
            (f := fun p : (∀ d, Fin (AA.dims d)) × (∀ d, Fin (BA.dims d)) ↦ (Q₁ p.1 p.2).natDegree)
            (Finset.mem_univ (jA, iB))
          dsimp only at hle
          dsimp [D]; omega
        let L₂_sub : ∀ d : Fin k, Matrix (Fin (BA.dims d)) (Fin (CA.dims d)) (Polynomial F) :=
          fun d ↦ (L₂ d).map (Polynomial.expand F D)
        let L : ∀ d : Fin k, Matrix (Fin (AA.dims d)) (Fin (CA.dims d)) (Polynomial F) :=
          fun d ↦ L₁ d * L₂_sub d
        refine ⟨a₂ * D + a₁, L, fun jA ↦ ?_⟩
        have hP_eq : (∑ iC : ∀ d, Fin (CA.dims d),
            Polynomial.C (CA.entry iC) * ∏ d, L d (jA d) (iC d)) =
            ∑ iB, Polynomial.expand F D (P₂ iB) * Q₁ jA iB := by
          have hprod_expand : ∀ iC : ∀ d, Fin (CA.dims d), (∏ d : Fin k, L d (jA d) (iC d)) =
              ∑ iB : ∀ d, Fin (BA.dims d),
                Q₁ jA iB * ∏ d, Polynomial.expand F D (L₂ d (iB d) (iC d)) := fun iC ↦ by
            simp only [L, Matrix.mul_apply]
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun iB _ ↦ ?_
            simp only [L₂_sub, Q₁, Matrix.map_apply, Finset.prod_mul_distrib]
          simp_rw [hprod_expand, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun iB _ ↦ ?_
          dsimp [P₂]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun iC _ ↦ by
            rw [map_mul, Polynomial.expand_C, map_prod]; ring
        have hexpand_coeff : ∀ (q p : Polynomial F) (_ : p.natDegree < D) (m r : ℕ) (_ : r < D),
            (Polynomial.expand F D q * p).coeff (m * D + r) = q.coeff m * p.coeff r := by
          intro q p hp m r hr
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ ih₁ ih₂ =>
            simp only [map_add, add_mul, Polynomial.coeff_add, ih₁, ih₂]
          | monomial s c =>
            rw [Polynomial.expand_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc,
              Polynomial.coeff_C_mul, Polynomial.coeff_monomial_apply]
            by_cases hsm : s = m
            · subst hsm
              rw [ifPos rfl, add_comm (s * D) r, Polynomial.coeff_X_pow_mul]
            · rw [ifNeg (Ne.symm hsm), zero_mul]
              rcases lt_trichotomy s m with hlt | heq | hgt
              · by_cases hp0 : p = 0
                · simp [hp0]
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
                  calc (Polynomial.X ^ (s * D) * p).natDegree
                      ≤ (Polynomial.X ^ (s * D) : Polynomial F).natDegree + p.natDegree :=
                        Polynomial.natDegree_mul_le
                    _ = s * D + p.natDegree := by rw [Polynomial.natDegree_X_pow]
                    _ < s * D + D := by omega
                    _ = (s + 1) * D := by ring
                    _ ≤ m * D := Nat.mul_le_mul_right D hlt
                    _ ≤ m * D + r := by omega
              · exact absurd heq hsm
              · have hlt_deg : m * D + r < s * D := by
                  calc m * D + r < m * D + D := by omega
                    _ = (m + 1) * D := by ring
                    _ ≤ s * D := Nat.mul_le_mul_right D hgt
                rw [Polynomial.coeff_X_pow_mul', ifNeg (not_le_of_gt hlt_deg), mul_zero]
        have hP₁_coeff : ∀ r : ℕ, ∑ iB, BA.entry iB * (Q₁ jA iB).coeff r =
            (∑ iB, Polynomial.C (BA.entry iB) * Q₁ jA iB).coeff r := fun r ↦ by
          rw [Polynomial.finsetSum_coeff]
          exact Finset.sum_congr rfl fun iB _ ↦ (Polynomial.coeff_C_mul (Q₁ jA iB)).symm
        dsimp only
        rw [hP_eq]
        refine ⟨fun t ht ↦ ?_, ?_⟩
        · rw [Polynomial.finsetSum_coeff]
          set m : ℕ := t / D
          set r : ℕ := t % D
          have ht_eq : m * D + r = t := by rw [mul_comm]; exact Nat.div_add_mod t D
          have hr_lt : r < D := Nat.mod_lt t hD_pos
          rw [← ht_eq]
          have hsum_mr : ∑ iB, (Polynomial.expand F D (P₂ iB) * Q₁ jA iB).coeff (m * D + r) =
              ∑ iB, (P₂ iB).coeff m * (Q₁ jA iB).coeff r :=
            Finset.sum_congr rfl fun iB _ ↦
              hexpand_coeff (P₂ iB) (Q₁ jA iB) (hQ₁_lt jA iB) m r hr_lt
          rw [hsum_mr]
          by_cases hm_lt : m < a₂
          · exact Finset.sum_eq_zero fun iB _ ↦ by rw [(hL₂ iB).1 m hm_lt, zero_mul]
          · have hm_eq : m = a₂ := by
              have hge : a₂ ≤ m := Nat.not_lt.mp hm_lt
              by_contra hne
              have hgt : a₂ + 1 ≤ m := by omega
              have : (a₂ + 1) * D ≤ m * D := Nat.mul_le_mul_right D hgt
              nlinarith
            rw [hm_eq] at ht_eq ⊢
            have hr_a₁ : r < a₁ := by omega
            have hlead₂ : ∀ iB, (P₂ iB).coeff a₂ = BA.entry iB := fun iB ↦ (hL₂ iB).2
            simp_rw [hlead₂]
            rw [hP₁_coeff r]
            exact (hL₁ jA).1 r hr_a₁
        · rw [Polynomial.finsetSum_coeff]
          have hsum_eq : ∑ iB, (Polynomial.expand F D (P₂ iB) * Q₁ jA iB).coeff (a₂ * D + a₁) =
              ∑ iB, BA.entry iB * (Q₁ jA iB).coeff a₁ := by
            refine Finset.sum_congr rfl fun iB _ ↦ ?_
            rw [hexpand_coeff (P₂ iB) (Q₁ jA iB) (hQ₁_lt jA iB) a₂ a₁ ha₁_lt, (hL₂ iB).2]
          rw [hsum_eq, hP₁_coeff a₁]
          exact (hL₁ jA).2

omit [Fact (2 ≤ k)] in
/-- **Compatibility of degeneration with Kronecker product** (tracking leading degrees). -/
theorem DegeneratesToWithOrder.mul {a₁ a₂ : ℕ} {A₁ B₁ A₂ B₂ : TensorSemiring k F}
    (h₁ : DegeneratesToWithOrder a₁ A₁ B₁) (h₂ : DegeneratesToWithOrder a₂ A₂ B₂) :
    DegeneratesToWithOrder (a₁ + a₂) (A₁ * A₂) (B₁ * B₂) := by
  by_cases hA₁ : A₁ = 0
  · subst hA₁; rw [zero_mul]; trivial
  · by_cases hA₂ : A₂ = 0
    · subst hA₂; rw [mul_zero]; trivial
    · rcases A₁ with _ | qA₁; · exact absurd rfl hA₁
      rcases A₂ with _ | qA₂; · exact absurd rfl hA₂
      rcases B₁ with _ | qB₁; · exact False.elim h₁
      rcases B₂ with _ | qB₂; · exact False.elim h₂
      obtain ⟨A₁, rfl⟩ := Quotient.exists_rep qA₁
      obtain ⟨B₁, rfl⟩ := Quotient.exists_rep qB₁
      obtain ⟨A₂, rfl⟩ := Quotient.exists_rep qA₂
      obtain ⟨B₂, rfl⟩ := Quotient.exists_rep qB₂
      rw [some_mul_some, some_mul_some]
      obtain ⟨L₁, hL₁⟩ := h₁
      obtain ⟨L₂, hL₂⟩ := h₂
      set SA := A₁.val.kroneckerMul A₂.val
      set TB := B₁.val.kroneckerMul B₂.val
      let L : ∀ d : Fin k,
          Matrix (Fin (SA.dims d)) (Fin (TB.dims d)) (Polynomial F) :=
        fun d ↦ Matrix.of fun j i ↦
          L₁ d (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm i).1 *
            L₂ d (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm i).2
      have hL_app : ∀ (d : Fin k) (j : Fin (SA.dims d)) (i : Fin (TB.dims d)),
          L d j i =
            L₁ d (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm i).1 *
              L₂ d (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm i).2 := fun _ _ _ ↦ rfl
      refine ⟨L, fun u ↦ ?_⟩
      let j₁ : ∀ d, Fin (A₁.val.dims d) := fun d ↦ (finProdFinEquiv.symm (u d)).1
      let j₂ : ∀ d, Fin (A₂.val.dims d) := fun d ↦ (finProdFinEquiv.symm (u d)).2
      let P₁ : Polynomial F := ∑ i₁, Polynomial.C (B₁.val.entry i₁) * ∏ d, L₁ d (j₁ d) (i₁ d)
      let P₂ : Polynomial F := ∑ i₂, Polynomial.C (B₂.val.entry i₂) * ∏ d, L₂ d (j₂ d) (i₂ d)
      have hprod_P : (∑ i : ∀ d, Fin (TB.dims d), Polynomial.C (TB.entry i) *
          ∏ d, L d (u d) (i d)) = P₁ * P₂ := by
        let pairEquiv : ((∀ d, Fin (B₁.val.dims d)) × (∀ d, Fin (B₂.val.dims d))) ≃
            (∀ d, Fin (TB.dims d)) :=
          { toFun := fun p d ↦ finProdFinEquiv (p.1 d, p.2 d)
            invFun := fun i ↦ (fun d ↦ (finProdFinEquiv.symm (i d)).1,
              fun d ↦ (finProdFinEquiv.symm (i d)).2)
            left_inv := fun p ↦ Prod.ext (funext fun d ↦ by simp) (funext fun d ↦ by simp)
            right_inv := fun i ↦ funext fun d ↦ finProdFinEquiv.apply_symm_apply (i d) }
        have hpair : ∀ p, pairEquiv p = fun d ↦ finProdFinEquiv (p.1 d, p.2 d) := fun _ ↦ rfl
        rw [← pairEquiv.sum_comp, ← Finset.univ_product_univ, Finset.sum_product]
        dsimp [P₁, P₂]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
        simp_rw [hL_app]
        rw [hpair]
        dsimp only [TB, j₁, j₂]
        rw [TensorArray.kroneckerMul_entry_pair]
        simp only [Equiv.symm_apply_apply, map_mul, Finset.prod_mul_distrib]
        ring
      dsimp only
      rw [hprod_P]
      obtain ⟨hv₁, hl₁⟩ := hL₁ j₁
      obtain ⟨hv₂, hl₂⟩ := hL₂ j₂
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 < a₁
        · rw [hv₁ x.1 hx1, zero_mul]
        · rw [hv₂ x.2 (by omega), mul_zero]
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (a₁, a₂)]
        · rw [hl₁, hl₂]; rfl
        · intro x hx hne
          have hsum := Finset.mem_antidiagonal.mp hx
          by_cases hx1 : x.1 < a₁
          · rw [hv₁ x.1 hx1, zero_mul]
          · have hx2 : x.2 < a₂ := by
              rcases eq_or_lt_of_le (Nat.not_lt.mp hx1) with h1 | h1
              · exfalso; exact hne (Prod.ext h1.symm (by omega))
              · omega
            rw [hv₂ x.2 hx2, mul_zero]
        · intro h
          exact absurd
            (Finset.mem_antidiagonal.mpr rfl : (a₁, a₂) ∈ Finset.antidiagonal (a₁ + a₂)) h

omit [Fact (2 ≤ k)] in
theorem DegeneratesTo.mul {A₁ B₁ A₂ B₂ : TensorSemiring k F}
    (h₁ : DegeneratesTo A₁ B₁) (h₂ : DegeneratesTo A₂ B₂) :
    DegeneratesTo (A₁ * A₂) (B₁ * B₂) := by
  obtain ⟨a₁, h₁⟩ := h₁; obtain ⟨a₂, h₂⟩ := h₂
  exact ⟨a₁ + a₂, h₁.mul h₂⟩

theorem DegeneratesToWithOrder.pow {a : ℕ} {S T : TensorSemiring k F}
    (h : DegeneratesToWithOrder a S T) (N : ℕ) :
    DegeneratesToWithOrder (a * N) (S ^ N) (T ^ N) := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  induction N with
  | zero =>
    rw [Nat.mul_zero, pow_zero, pow_zero]
    exact DegeneratesToWithOrder.of_le le_rfl
  | succ N ih =>
    rw [Nat.mul_succ, pow_succ, pow_succ]
    exact ih.mul h

theorem DegeneratesTo.pow {S T : TensorSemiring k F} (h : DegeneratesTo S T) (N : ℕ) :
    DegeneratesTo (S ^ N) (T ^ N) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a * N, ha.pow N⟩

private theorem finSumSymm_inl {m n : ℕ} (x : Fin (m + n)) (hlt : x.val < m) :
    finSumFinEquiv.symm x = Sum.inl ⟨x.val, hlt⟩ :=
  finSumFinEquiv.injective (by simp [Fin.castAdd])

private theorem finSumSymm_inr {m n : ℕ} (x : Fin (m + n)) (hge : m ≤ x.val) :
    finSumFinEquiv.symm x = Sum.inr ⟨x.val - m, Nat.sub_lt_left_of_lt_add hge x.isLt⟩ :=
  finSumFinEquiv.injective (by ext; simp [Fin.natAdd]; omega)

/-- **Compatibility of degeneration with Kronecker direct sum**. -/
theorem DegeneratesTo.add {A₁ B₁ A₂ B₂ : TensorSemiring k F}
    (h₁ : DegeneratesTo A₁ B₁) (h₂ : DegeneratesTo A₂ B₂) :
    DegeneratesTo (A₁ + A₂) (B₁ + B₂) := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  by_cases hA₁ : A₁ = 0
  · subst hA₁; rw [zero_add]
    exact h₂.trans (DegeneratesTo.of_le (by
      simpa [add_comm] using IsStrassenPreorder.add_le_add_right 0 B₁ (zero_le_all B₁) B₂))
  · by_cases hA₂ : A₂ = 0
    · subst hA₂; rw [add_zero]
      exact h₁.trans (DegeneratesTo.of_le (by
        simpa [add_comm] using IsStrassenPreorder.add_le_add_right 0 B₂ (zero_le_all B₂) B₁))
    · obtain ⟨a₁, hd₁⟩ := h₁
      obtain ⟨a₂, hd₂⟩ := h₂
      set a := max a₁ a₂
      have hs₁ : DegeneratesToWithOrder a A₁ B₁ := by
        have := hd₁.shift (a - a₁)
        rwa [Nat.add_sub_of_le (le_max_left a₁ a₂)] at this
      have hs₂ : DegeneratesToWithOrder a A₂ B₂ := by
        have := hd₂.shift (a - a₂)
        rwa [Nat.add_sub_of_le (le_max_right a₁ a₂)] at this
      rcases A₁ with _ | qA₁; · exact absurd rfl hA₁
      rcases A₂ with _ | qA₂; · exact absurd rfl hA₂
      rcases B₁ with _ | qB₁; · exact False.elim hs₁
      rcases B₂ with _ | qB₂; · exact False.elim hs₂
      obtain ⟨A₁, rfl⟩ := Quotient.exists_rep qA₁
      obtain ⟨A₂, rfl⟩ := Quotient.exists_rep qA₂
      obtain ⟨B₁, rfl⟩ := Quotient.exists_rep qB₁
      obtain ⟨B₂, rfl⟩ := Quotient.exists_rep qB₂
      rw [some_add_some, some_add_some]
      obtain ⟨L₁, hL₁⟩ := hs₁
      obtain ⟨L₂, hL₂⟩ := hs₂
      set SA := A₁.val.kroneckerAdd A₂.val
      set TB := B₁.val.kroneckerAdd B₂.val
      let L : ∀ d : Fin k, Matrix (Fin (SA.dims d)) (Fin (TB.dims d)) (Polynomial F) :=
        fun d ↦ Matrix.of fun j i ↦
          match finSumFinEquiv.symm j, finSumFinEquiv.symm i with
          | .inl j₁, .inl i₁ => L₁ d j₁ i₁
          | .inr j₂, .inr i₂ => L₂ d j₂ i₂
          | _, _ => 0
      refine ⟨a, L, fun u ↦ ?_⟩
      by_cases huL : ∀ d : Fin k, (u d).val < A₁.val.dims d
      · let emb₁ : (∀ d, Fin (B₁.val.dims d)) ↪ (∀ d, Fin (TB.dims d)) :=
          ⟨fun i₁ d ↦ Fin.castAdd (B₂.val.dims d) (i₁ d), fun x y h ↦ funext fun d ↦
            Fin.castAdd_injective _ _ (congrFun h d)⟩
        have hvan : ∀ i : ∀ d, Fin (TB.dims d), i ∉ Finset.univ.map emb₁ →
            Polynomial.C (TB.entry i) * ∏ d, L d (u d) (i d) = 0 := by
          intro i hi
          have hex : ∃ d : Fin k, ¬ (i d).val < B₁.val.dims d := by
            by_contra hall; push Not at hall
            exact hi (Finset.mem_map.mpr ⟨fun d ↦ ⟨(i d).val, hall d⟩, Finset.mem_univ _,
              funext fun _ ↦ Fin.ext rfl⟩)
          obtain ⟨d, hd⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ d), mul_zero]
          have hud := finSumSymm_inl (u d) (huL d)
          have hi₂ := finSumSymm_inr (i d) (Nat.not_lt.mp hd)
          dsimp only [L]; rw [Matrix.of_apply, hud, hi₂]
        have hP_eq : (∑ i : ∀ d, Fin (TB.dims d), Polynomial.C (TB.entry i) *
            ∏ d, L d (u d) (i d)) =
            ∑ i₁, Polynomial.C (B₁.val.entry i₁) * ∏ d, L₁ d ⟨(u d).val, huL d⟩ (i₁ d) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb₁))
            (fun i _ hi ↦ hvan i hi), Finset.sum_map]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [show TB.entry (emb₁ i₁) = B₁.val.entry i₁ from
            TensorArray.kroneckerAdd_entry_left B₁.val B₂.val i₁]
          congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
          have hud := finSumSymm_inl (u d) (huL d)
          have hemb : finSumFinEquiv.symm (emb₁ i₁ d) = .inl (i₁ d) :=
            finSumSymm_inl (emb₁ i₁ d) (i₁ d).isLt
          dsimp only [L]; rw [Matrix.of_apply, hud, hemb]
        dsimp only; rw [hP_eq]
        have hRHS : SA.entry u = A₁.val.entry (fun d ↦ ⟨(u d).val, huL d⟩) :=
          TensorArray.kroneckerAdd_entry_of_lt A₁.val A₂.val u huL
        rw [hRHS]; exact hL₁ (fun d ↦ ⟨(u d).val, huL d⟩)
      · by_cases huR : ∀ d : Fin k, A₁.val.dims d ≤ (u d).val
        · let emb₂ : (∀ d, Fin (B₂.val.dims d)) ↪ (∀ d, Fin (TB.dims d)) :=
            ⟨fun i₂ d ↦ Fin.natAdd (B₁.val.dims d) (i₂ d), fun x y h ↦ funext fun d ↦
              Fin.natAdd_injective _ _ (congrFun h d)⟩
          have hemb₂_app : ∀ i₂ d, emb₂ i₂ d = Fin.natAdd (B₁.val.dims d) (i₂ d) := fun _ _ ↦ rfl
          have hvan : ∀ i : ∀ d, Fin (TB.dims d), i ∉ Finset.univ.map emb₂ →
              Polynomial.C (TB.entry i) * ∏ d, L d (u d) (i d) = 0 := by
            intro i hi
            have hex : ∃ d : Fin k, (i d).val < B₁.val.dims d := by
              by_contra hall; push Not at hall
              exact hi (Finset.mem_map.mpr ⟨fun d ↦ ⟨(i d).val - B₁.val.dims d,
                Nat.sub_lt_left_of_lt_add (hall d) (i d).isLt⟩, Finset.mem_univ _,
                funext fun d ↦ Fin.ext (by
                  have hv := Fin.val_natAdd (B₁.val.dims d)
                    ⟨(i d).val - B₁.val.dims d, Nat.sub_lt_left_of_lt_add (hall d) (i d).isLt⟩
                  change (Fin.natAdd (B₁.val.dims d) _).val = (i d).val
                  rw [hv]; dsimp; have := hall d; omega)⟩)
            obtain ⟨d, hd⟩ := hex
            rw [Finset.prod_eq_zero (Finset.mem_univ d), mul_zero]
            have hud := finSumSymm_inr (u d) (huR d)
            have hid := finSumSymm_inl (i d) hd
            dsimp only [L]; rw [Matrix.of_apply, hud, hid]
          let j₂ : ∀ d, Fin (A₂.val.dims d) := fun d ↦
            ⟨(u d).val - A₁.val.dims d, Nat.sub_lt_left_of_lt_add (huR d) (u d).isLt⟩
          have hP_eq : (∑ i : ∀ d, Fin (TB.dims d), Polynomial.C (TB.entry i) *
              ∏ d, L d (u d) (i d)) =
              ∑ i₂, Polynomial.C (B₂.val.entry i₂) * ∏ d, L₂ d (j₂ d) (i₂ d) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb₂))
              (fun i _ hi ↦ hvan i hi), Finset.sum_map]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [show TB.entry (emb₂ i₂) = B₂.val.entry i₂ from
              TensorArray.kroneckerAdd_entry_right B₁.val B₂.val i₂]
            congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
            have hud : finSumFinEquiv.symm (u d) = .inr (j₂ d) := finSumSymm_inr (u d) (huR d)
            have hemb : finSumFinEquiv.symm (emb₂ i₂ d) = .inr (i₂ d) := by
              rw [hemb₂_app, finSumSymm_inr _ (Nat.le_add_right _ _)]
              congr 1; ext; simp
            dsimp only [L]; rw [Matrix.of_apply, hud, hemb]
          dsimp only; rw [hP_eq]
          have hRHS : SA.entry u = A₂.val.entry j₂ :=
            TensorArray.kroneckerAdd_entry_of_ge A₁.val A₂.val u huL huR
          rw [hRHS]; exact hL₂ j₂
        · push Not at huL huR
          obtain ⟨d₁, hd₁⟩ := huL
          obtain ⟨d₂, hd₂⟩ := huR
          have hRHS0 : SA.entry u = 0 :=
            TensorArray.kroneckerAdd_entry_of_mixed A₁.val A₂.val u
              (fun h ↦ not_lt_of_ge hd₁ (h d₁)) (fun h ↦ not_le_of_gt hd₂ (h d₂))
          have hP0 : (∑ i : ∀ d, Fin (TB.dims d), Polynomial.C (TB.entry i) *
              ∏ d, L d (u d) (i d)) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hi1 : (i d₁).val < B₁.val.dims d₁
            · rw [Finset.prod_eq_zero (Finset.mem_univ d₁), mul_zero]
              have hud1 := finSumSymm_inr (u d₁) hd₁
              have hid1 := finSumSymm_inl (i d₁) hi1
              dsimp only [L]; rw [Matrix.of_apply, hud1, hid1]
            · by_cases hi2 : (i d₂).val < B₁.val.dims d₂
              · have hentry0 : TB.entry i = 0 :=
                  TensorArray.kroneckerAdd_entry_of_mixed B₁.val B₂.val i
                    (fun h ↦ hi1 (h d₁)) (fun h ↦ not_le_of_gt hi2 (h d₂))
                rw [hentry0, map_zero, zero_mul]
              · rw [Finset.prod_eq_zero (Finset.mem_univ d₂), mul_zero]
                have hud2 := finSumSymm_inl (u d₂) hd₂
                have hid2 := finSumSymm_inr (i d₂) (Nat.not_lt.mp hi2)
                dsimp only [L]; rw [Matrix.of_apply, hud2, hid2]
          dsimp only; rw [hP0, hRHS0]
          exact ⟨fun _ _ ↦ Polynomial.coeff_zero _, Polynomial.coeff_zero _⟩

omit [Fact (2 ≤ k)] in
/-- **Monomial weight degeneration**: given integer coordinate weights `w d j : ℤ` on an array `T`
such that every supported coordinate `i ∈ T.support` satisfies `m₀ ≤ ∑ d, w d (i d)`, `T`
degenerates to the array `S` obtained by keeping only terms of total weight `m₀`. -/
theorem degeneratesTo_of_weights (T : TensorArray k F)
    (w : ∀ d : Fin k, Fin (T.dims d) → ℤ) (m₀ : ℤ)
    (hmin : ∀ i : ∀ d, Fin (T.dims d), T.entry i ≠ 0 → m₀ ≤ ∑ d : Fin k, w d (i d)) :
    DegeneratesTo
      (ofArray ⟨T.dims, T.dims_pos,
        fun i ↦ if ∑ d : Fin k, w d (i d) = m₀ then T.entry i else 0⟩)
      (ofArray T) := by
  classical
  set S : TensorArray k F := ⟨T.dims, T.dims_pos,
    fun i ↦ if ∑ d : Fin k, w d (i d) = m₀ then T.entry i else 0⟩
  by_cases hS : S.IsNonzero
  · obtain ⟨i₀, hi₀⟩ := id hS
    have hTi₀ : T.entry i₀ ≠ 0 := by
      intro h0; apply hi₀; simp [S, h0]
    have hwt_i₀ : ∑ d : Fin k, w d (i₀ d) = m₀ := by
      by_contra hne; apply hi₀; simp [S, hne]
    have hT_nz : T.IsNonzero := ⟨i₀, hTi₀⟩
    let M : ℕ := Finset.univ.sup fun d : Fin k ↦
      Finset.univ.sup fun j : Fin (T.dims d) ↦ Int.natAbs (w d j)
    have hw_bound : ∀ (d : Fin k) (j : Fin (T.dims d)), 0 ≤ w d j + (M : ℤ) := fun d j ↦ by
      have h1 : Int.natAbs (w d j) ≤ Finset.univ.sup fun j' ↦ Int.natAbs (w d j') :=
        Finset.le_sup (f := fun j' ↦ Int.natAbs (w d j')) (Finset.mem_univ j)
      have h2 : (Finset.univ.sup fun j' ↦ Int.natAbs (w d j')) ≤ M :=
        Finset.le_sup (f := fun d' : Fin k ↦ Finset.univ.sup fun j' ↦ Int.natAbs (w d' j'))
          (Finset.mem_univ d)
      have habs : (Int.natAbs (w d j) : ℤ) ≤ (M : ℤ) := by exact_mod_cast h1.trans h2
      linarith [neg_le_abs (w d j), Int.natCast_natAbs (w d j)]
    let e : ∀ d : Fin k, Fin (T.dims d) → ℕ := fun d j ↦ (w d j + (M : ℤ)).toNat
    have he_cast : ∀ d j, (e d j : ℤ) = w d j + (M : ℤ) := fun d j ↦
      Int.toNat_of_nonneg (hw_bound d j)
    have hsum_e : ∀ i : ∀ d, Fin (T.dims d),
        ((∑ d : Fin k, e d (i d) : ℕ) : ℤ) = (∑ d : Fin k, w d (i d)) + (k : ℤ) * (M : ℤ) := by
      intro i
      rw [Nat.cast_sum]
      simp_rw [he_cast, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    have hm₀_nn : 0 ≤ m₀ + (k : ℤ) * (M : ℤ) := by
      rw [← hwt_i₀, ← hsum_e i₀]
      exact Nat.cast_nonneg _
    set a : ℕ := (m₀ + (k : ℤ) * (M : ℤ)).toNat
    have ha_cast : (a : ℤ) = m₀ + (k : ℤ) * (M : ℤ) := Int.toNat_of_nonneg hm₀_nn
    refine ⟨a, ?_⟩
    rw [ofArray_eq_some hS, ofArray_eq_some hT_nz]
    let L : ∀ d : Fin k, Matrix (Fin (T.dims d)) (Fin (T.dims d)) (Polynomial F) :=
      fun d ↦ Matrix.of fun j i ↦ if i = j then Polynomial.X ^ (e d j) else 0
    refine ⟨L, fun j ↦ ?_⟩
    have hP_eq : (∑ i, Polynomial.C (T.entry i) * ∏ d, L d (j d) (i d)) =
        Polynomial.monomial (∑ d : Fin k, e d (j d)) (T.entry j) := by
      rw [Finset.sum_eq_single j]
      · have hprod : ∏ d : Fin k, L d (j d) (j d) = Polynomial.X ^ (∑ d : Fin k, e d (j d)) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_congr rfl fun d _ ↦ by simp [L]
        rw [hprod, Polynomial.C_mul_X_pow_eq_monomial]
      · intro i _ hij
        have hex : ∃ d, i d ≠ j d := by
          by_contra hall; push Not at hall; exact hij (funext hall)
        obtain ⟨d, hd⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [L, hd]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    dsimp only; rw [hP_eq]
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · rw [Polynomial.coeff_monomial_apply]
      split_ifs with heq
      · by_cases hTj0 : T.entry j = 0
        · exact hTj0
        · exfalso
          have hge := hmin j hTj0
          have hge_Z : (a : ℤ) ≤ ((∑ d : Fin k, e d (j d) : ℕ) : ℤ) := by
            rw [ha_cast, hsum_e]; linarith
          have hge_N : a ≤ ∑ d : Fin k, e d (j d) := Int.ofNat_le.mp hge_Z
          omega
      · rfl
    · rw [Polynomial.coeff_monomial_apply]
      dsimp [S]
      by_cases hw_eq : ∑ d : Fin k, w d (j d) = m₀
      · have he_eq : ∑ d : Fin k, e d (j d) = a := by
          apply Int.ofNat_inj.mp
          rw [hsum_e, ha_cast, hw_eq]
        rw [ifPos he_eq.symm, ifPos hw_eq]
      · have he_ne : ∑ d : Fin k, e d (j d) ≠ a := by
          intro heq
          apply hw_eq
          have hZ : ((∑ d : Fin k, e d (j d) : ℕ) : ℤ) = (a : ℤ) := congrArg Nat.cast heq
          rw [hsum_e, ha_cast] at hZ
          linarith
        rw [ifNeg he_ne.symm, ifNeg hw_eq]
  · have h0 : ofArray S = 0 := ofArray_eq_zero_iff.mpr hS
    rw [h0]
    exact ⟨0, trivial⟩

/-! ### Bini Coefficient Extraction and Asymptotic Restriction -/

private theorem card_antidiagonalTuple : ∀ (m n : ℕ), 1 ≤ m →
    (Finset.Nat.antidiagonalTuple m n).card = (n + m - 1).choose (m - 1)
  | 0, _, hm => by omega
  | 1, n, _ => by simp
  | m + 2, n, _ => by
    change (List.Nat.antidiagonalTuple (m + 2) n).length = (n + m + 1).choose (m + 1)
    rw [List.Nat.antidiagonalTuple, List.length_flatMap]
    have hmap : List.map (fun ni : ℕ × ℕ ↦
        List.length (List.map (fun x : Fin (m + 1) → ℕ ↦ @Fin.cons (m + 1) (fun _ ↦ ℕ) ni.1 x)
          (List.Nat.antidiagonalTuple (m + 1) ni.2)))
        (List.Nat.antidiagonal n) =
        List.map (fun ni : ℕ × ℕ ↦ (ni.2 + m).choose m) (List.Nat.antidiagonal n) := by
      refine List.map_congr_left fun ni _ ↦ ?_
      rw [List.length_map]
      exact card_antidiagonalTuple (m + 1) ni.2 (by omega)
    rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe]
    change ∑ ni ∈ Finset.antidiagonal n, (ni.2 + m).choose m = (n + m + 1).choose (m + 1)
    rw [Finset.Nat.antidiagonal_eq_map', Finset.sum_map]
    exact Nat.sum_range_add_choose n m

private theorem coeff_prod_fin : ∀ {m : ℕ} (p : Fin m → Polynomial F) (n : ℕ),
    (∏ d : Fin m, p d).coeff n =
      ∑ x ∈ Finset.Nat.antidiagonalTuple m n, ∏ d : Fin m, (p d).coeff (x d)
  | 0, _, 0 => by simp
  | 0, _, _ + 1 => by simp [Polynomial.coeff_one]
  | m + 1, p, n => by
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul]
    have hflat : (Finset.Nat.antidiagonalTuple (m + 1) n).val =
        ((Finset.antidiagonal n).val.bind fun ni ↦
          (Finset.Nat.antidiagonalTuple m ni.2).val.map
            (fun x : Fin m → ℕ ↦ @Fin.cons m (fun _ ↦ ℕ) ni.1 x)) := by
      change Multiset.ofList (List.Nat.antidiagonalTuple (m + 1) n) = _
      rw [List.Nat.antidiagonalTuple]
      exact (Multiset.coe_bind (List.Nat.antidiagonal n) _) ▸ rfl
    change _ = ((Finset.Nat.antidiagonalTuple (m + 1) n).val.map
      fun x : Fin (m + 1) → ℕ ↦ ∏ d : Fin (m + 1), (p d).coeff (x d)).sum
    rw [hflat, Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_map, Function.comp_def]
    change _ = ∑ ni ∈ Finset.antidiagonal n,
      ((Finset.Nat.antidiagonalTuple m ni.2).val.map
        (fun x : Fin m → ℕ ↦
          ∏ d : Fin (m + 1), (p d).coeff (@Fin.cons m (fun _ ↦ ℕ) ni.1 x d))).sum
    refine Finset.sum_congr rfl fun ni _ ↦ ?_
    rw [coeff_prod_fin (fun d ↦ p d.succ) ni.2, Finset.mul_sum]
    change _ = ∑ x ∈ Finset.Nat.antidiagonalTuple m ni.2,
      ∏ d : Fin (m + 1), (p d).coeff (@Fin.cons m (fun _ ↦ ℕ) ni.1 x d)
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp

/-- **Single-shot Bini extraction**: if `DegeneratesToWithOrder b S T`, then
`S ≤ (Nat.choose (b + k - 1) (k - 1) : TensorSemiring k F) * T`. -/
theorem DegeneratesToWithOrder.le_choose_mul {b : ℕ} {S T : TensorSemiring k F}
    (h : DegeneratesToWithOrder b S T) :
    S ≤ (Nat.choose (b + k - 1) (k - 1) : TensorSemiring k F) * T := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  rcases S with _ | qS
  · exact zero_le_all _
  rcases T with _ | qT
  · exact False.elim h
  obtain ⟨SA, rfl⟩ := Quotient.exists_rep qS
  obtain ⟨TA, rfl⟩ := Quotient.exists_rep qT
  obtain ⟨L, hL⟩ := h
  set q : ℕ := (b + k - 1).choose (k - 1)
  have hcard : (Finset.Nat.antidiagonalTuple k b).card = q :=
    card_antidiagonalTuple k b (by omega)
  have hq_pos : 0 < q := Nat.choose_pos (by omega)
  let xEquiv : Fin q ≃ {x : Fin k → ℕ // x ∈ Finset.Nat.antidiagonalTuple k b} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  set D_arr := TensorArray.diagArray (R := F) k q hq_pos
  set K_arr := D_arr.kroneckerMul TA.val
  let L_ext : ∀ d : Fin k, Matrix (Fin (SA.val.dims d)) (Fin (K_arr.dims d)) F :=
    fun d ↦ Matrix.of fun j u ↦
      (L d j (finProdFinEquiv.symm u).2).coeff ((xEquiv (finProdFinEquiv.symm u).1).val d)
  have hrest : SA.val.RestrictsTo K_arr := by
    refine ⟨L_ext, ?_⟩
    have hfun : ∀ j : ∀ d, Fin (SA.val.dims d),
        (∑ u : ∀ d, Fin (K_arr.dims d),
          K_arr.entry u * ∏ d : Fin k, L_ext d (j d) (u d)) = SA.val.entry j := fun j ↦ by
      let d₀ : Fin k := ⟨0, NeZero.pos k⟩
      let pairEquiv : ((Fin k → Fin q) × (∀ d, Fin (TA.val.dims d))) ≃
          (∀ d, Fin (K_arr.dims d)) :=
        { toFun := fun p d ↦ finProdFinEquiv (p.1 d, p.2 d)
          invFun := fun u ↦ (fun d ↦ (finProdFinEquiv.symm (u d)).1,
            fun d ↦ (finProdFinEquiv.symm (u d)).2)
          left_inv := fun p ↦ Prod.ext (funext fun d ↦ by simp) (funext fun d ↦ by simp)
          right_inv := fun u ↦ funext fun d ↦ finProdFinEquiv.apply_symm_apply (u d) }
      have hpair : ∀ p, pairEquiv p = fun d ↦ finProdFinEquiv (p.1 d, p.2 d) := fun _ ↦ rfl
      rw [← pairEquiv.sum_comp, ← Finset.univ_product_univ, Finset.sum_product]
      let diagEmb : Fin q ↪ (Fin k → Fin q) :=
        ⟨fun a _ ↦ a, fun a₁ a₂ h' ↦ congrFun h' d₀⟩
      have hdiagEmb : ∀ a, diagEmb a = fun _ ↦ a := fun _ ↦ rfl
      have hK_entry : ∀ (α : Fin k → Fin q) (i : ∀ d, Fin (TA.val.dims d)),
          K_arr.entry (pairEquiv (α, i)) = D_arr.entry α * TA.val.entry i := fun α i ↦ by
        rw [hpair]; exact TensorArray.kroneckerMul_entry_pair D_arr TA.val α i
      have hL_ext_app : ∀ (d : Fin k) (j' : Fin (SA.val.dims d)) (a : Fin q)
          (b' : Fin (TA.val.dims d)),
          L_ext d j' (finProdFinEquiv (a, b')) = (L d j' b').coeff ((xEquiv a).val d) :=
        fun d j' a b' ↦ by
          change (L d j' (finProdFinEquiv.symm (finProdFinEquiv (a, b'))).2).coeff
            ((xEquiv (finProdFinEquiv.symm (finProdFinEquiv (a, b'))).1).val d) = _
          simp only [Equiv.symm_apply_apply]
      have hvan : ∀ α : Fin k → Fin q, α ∉ Finset.univ.map diagEmb →
          ∑ i, K_arr.entry (pairEquiv (α, i)) *
            ∏ d, L_ext d (j d) (pairEquiv (α, i) d) = 0 := by
        intro α hα
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : ¬ ∀ h : Fin k, α h = α d₀ := fun hall ↦
          hα (Finset.mem_map.mpr ⟨α d₀, Finset.mem_univ _, funext fun h ↦ (hall h).symm⟩)
        rw [hK_entry]
        dsimp only [D_arr]
        rw [TensorArray.diagArray_entry_eq_ite hq_pos, ifNeg hne, zero_mul, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map diagEmb))
        (fun α _ hα ↦ hvan α hα), Finset.sum_map, Finset.sum_comm]
      have hsum_eq :
          (∑ i, ∑ a : Fin q,
            K_arr.entry (pairEquiv (diagEmb a, i)) *
              ∏ d, L_ext d (j d) (pairEquiv (diagEmb a, i) d)) =
          (∑ i, Polynomial.C (TA.val.entry i) * ∏ d, L d (j d) (i d)).coeff b := by
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.coeff_C_mul, coeff_prod_fin]
        have h1 : ∀ a : Fin q,
            K_arr.entry (pairEquiv (diagEmb a, i)) *
              ∏ d, L_ext d (j d) (pairEquiv (diagEmb a, i) d) =
            TA.val.entry i * ∏ d, (L d (j d) (i d)).coeff ((xEquiv a).val d) := fun a ↦ by
          rw [hK_entry]
          have hprod_eq : (∏ d : Fin k, L_ext d (j d) (pairEquiv (diagEmb a, i) d)) =
              ∏ d : Fin k, (L d (j d) (i d)).coeff ((xEquiv a).val d) :=
            Finset.prod_congr rfl fun d _ ↦ by
              rw [hpair, hdiagEmb]
              exact hL_ext_app d (j d) a (i d)
          rw [hprod_eq]
          dsimp only [D_arr]
          rw [hdiagEmb, TensorArray.diagArray_entry_eq_ite hq_pos, ifPos (fun _ ↦ rfl), one_mul]
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple k b)]
        exact xEquiv.sum_comp (fun x ↦ ∏ d, (L d (j d) (i d)).coeff (x.val d))
      rw [hsum_eq]
      exact (hL j).2
    exact (congrArg (TensorArray.mk SA.val.dims SA.val.dims_pos) (funext hfun)).trans
      (by rcases SA with ⟨⟨_, _, _⟩, _⟩; rfl)
  rw [← ofArray_eq_some SA.property, ← ofArray_eq_some TA.property, natCast_eq_diagTensor,
    diagTensor_pos hq_pos, ← ofArray_kroneckerMul]
  exact ofArray_le_ofArray_of_restrictsTo hrest

/-- **Bini coefficient extraction along Kronecker powers**: if `DegeneratesToWithOrder a S T`, then
`S ^ N ≤ (Nat.choose (a * N + k - 1) (k - 1) : TensorSemiring k F) * T ^ N` for all `N : ℕ`. -/
theorem DegeneratesToWithOrder.pow_le_choose_mul {a : ℕ} {S T : TensorSemiring k F}
    (h : DegeneratesToWithOrder a S T) (N : ℕ) :
    S ^ N ≤ (Nat.choose (a * N + k - 1) (k - 1) : TensorSemiring k F) * T ^ N :=
  (h.pow N).le_choose_mul

private theorem choose_le_add_one_pow : ∀ (m r : ℕ), m.choose r ≤ (m + 1) ^ r
  | m, 0 => by simp
  | 0, r + 1 => by simp
  | m + 1, r + 1 => by
    rw [Nat.choose_succ_succ]
    calc m.choose r + m.choose (r + 1)
        ≤ (m + 1) ^ r + (m + 1) ^ (r + 1) :=
          Nat.add_le_add (choose_le_add_one_pow m r) (choose_le_add_one_pow m (r + 1))
      _ = (m + 1) ^ r * (m + 2) := by rw [pow_succ]; ring
      _ ≤ (m + 2) ^ r * (m + 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r)
      _ = (m + 2) ^ (r + 1) := (pow_succ _ _).symm

/-- **Degeneration implies asymptotic restriction**: `S ⊴ T → S ≲ T` over every field `F`. -/
theorem DegeneratesTo.asymptoticLe {S T : TensorSemiring k F} (h : DegeneratesTo S T) :
    StrassenPreorder.AsymptoticLe S T := by
  have hk2 : 2 ≤ k := Fact.out
  obtain ⟨a, ha⟩ := h
  let hN : ℕ → ℕ := fun N ↦ (a * N + k - 1).choose (k - 1)
  have hhN_pos : ∀ N : ℕ, 1 ≤ hN N := fun N ↦ Nat.choose_pos (by omega)
  refine ⟨hN, fun N _ ↦ hhN_pos N, ?_, Filter.Eventually.of_forall fun N ↦ ha.pow_le_choose_mul N⟩
  have hsqrt_tend : Filter.Tendsto
      (fun N : ℕ ↦ ((k - 1 : ℕ) : ℝ) *
        (Real.log ((a + k + 1 : ℕ) : ℝ) / (N : ℝ) + 2 * (Real.sqrt (N : ℝ))⁻¹))
      Filter.atTop (nhds (((k - 1 : ℕ) : ℝ) * (0 + 2 * 0))) := by
    refine Filter.Tendsto.const_mul _ (Filter.Tendsto.add ?_ ?_)
    · simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    · refine Filter.Tendsto.const_mul 2 (tendsto_inv_atTop_zero.comp ?_)
      exact Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨Nat.ceil (max 0 b ^ 2), fun N hN' ↦ by
          by_cases hb : b ≤ 0
          · exact hb.trans (Real.sqrt_nonneg _)
          · push Not at hb
            have hmax : max 0 b = b := max_eq_right hb.le
            have hle : b ^ 2 ≤ (N : ℝ) := by
              have h1 := (Nat.le_ceil (max 0 b ^ 2)).trans (Nat.cast_le.mpr hN')
              rwa [hmax] at h1
            simpa [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt hle⟩
  simp only [mul_zero, add_zero] at hsqrt_tend
  refine squeeze_zero' (Filter.eventually_ge_atTop 1 |>.mono fun N _ ↦
      div_nonneg (Real.log_nonneg (by exact_mod_cast hhN_pos N)) (Nat.cast_nonneg N))
    ?_ hsqrt_tend
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hhN_bound : hN N ≤ ((a + k + 1) * N) ^ (k - 1) := by
    refine (choose_le_add_one_pow (a * N + k - 1) (k - 1)).trans ?_
    refine Nat.pow_le_pow_left ?_ (k - 1)
    calc a * N + k - 1 + 1 = a * N + k := by omega
      _ ≤ a * N + (k + 1) * N := by nlinarith
      _ = (a + k + 1) * N := by ring
  have hlog_N : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR_pos
    have hsq_eq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNR_pos.le
    calc Real.log (N : ℝ) = Real.log ((Real.sqrt (N : ℝ)) ^ 2) := by rw [hsq_eq]
      _ = 2 * Real.log (Real.sqrt (N : ℝ)) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * (Real.sqrt (N : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hsq_pos) (by positivity)
      _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith
  have hlog_hN : Real.log (hN N : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * (Real.log ((a + k + 1 : ℕ) : ℝ) + 2 * Real.sqrt (N : ℝ)) := by
    have hp1 : (0 : ℝ) < (hN N : ℝ) := by exact_mod_cast hhN_pos N
    have hp2 : (0 : ℝ) < ((a + k + 1 : ℕ) : ℝ) := by positivity
    have hle_R : (hN N : ℝ) ≤ (((a + k + 1 : ℕ) : ℝ) * (N : ℝ)) ^ (k - 1) := by
      exact_mod_cast hhN_bound
    calc Real.log (hN N : ℝ)
        ≤ Real.log ((((a + k + 1 : ℕ) : ℝ) * (N : ℝ)) ^ (k - 1)) := Real.log_le_log hp1 hle_R
      _ = ((k - 1 : ℕ) : ℝ) * (Real.log ((a + k + 1 : ℕ) : ℝ) + Real.log (N : ℝ)) := by
          rw [Real.log_pow, Real.log_mul hp2.ne' hNR_pos.ne']
      _ ≤ ((k - 1 : ℕ) : ℝ) * (Real.log ((a + k + 1 : ℕ) : ℝ) + 2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  calc Real.log (hN N : ℝ) / (N : ℝ)
      ≤ (((k - 1 : ℕ) : ℝ) *
          (Real.log ((a + k + 1 : ℕ) : ℝ) + 2 * Real.sqrt (N : ℝ))) / (N : ℝ) :=
        div_le_div_of_nonneg_right hlog_hN hNR_pos.le
    _ = ((k - 1 : ℕ) : ℝ) *
          (Real.log ((a + k + 1 : ℕ) : ℝ) / (N : ℝ) + 2 * (Real.sqrt (N : ℝ))⁻¹) := by
        have hsq_div : Real.sqrt (N : ℝ) / (N : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
            Real.mul_self_sqrt hNR_pos.le
          have hsq_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNR_pos).ne'
          field_simp [hNR_pos.ne', hsq_ne]
          linarith
        rw [mul_div_assoc, add_div, mul_div_assoc, hsq_div]

theorem DegeneratesTo.spectralPoint_le {S T : TensorSemiring k F} (h : DegeneratesTo S T)
    (φ : SpectralPoint (TensorSemiring k F)) : φ S ≤ φ T :=
  h.asymptoticLe.spectralPoint_le φ

/-! ### Rational Interpolation Specialization over `RatFunc F` -/

/-- **Rational interpolation as a degeneration**: if the scalar extension of
`T : TensorSemiring k F` to `RatFunc F` restricts to `(r : TensorSemiring k (RatFunc F))`, then
`T` degenerates to `(r : TensorSemiring k F)` over `F`. -/
theorem degeneratesTo_natCast_of_rank_ratFunc_le (T : TensorSemiring k F) (r : ℕ)
    (hle : mapRingHom (algebraMap F (RatFunc F))
      (FaithfulSMul.algebraMap_injective F (RatFunc F)) T ≤
      (r : TensorSemiring k (RatFunc F))) :
    DegeneratesTo T (r : TensorSemiring k F) := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  by_cases hT0 : T = 0
  · subst hT0; exact ⟨0, trivial⟩
  · obtain ⟨A, hA_nz, rfl⟩ := exists_rep_of_ne_zero hT0
    set injF := FaithfulSMul.algebraMap_injective F (RatFunc F)
    rw [mapRingHom_ofArray] at hle
    let A_RF : TensorArray k (RatFunc F) :=
      ⟨A.dims, A.dims_pos, fun i ↦ algebraMap F (RatFunc F) (A.entry i)⟩
    have hARF_nz : A_RF.IsNonzero := by
      obtain ⟨i, hi⟩ := hA_nz
      exact ⟨i, fun h0 ↦ hi (injF (h0.trans (map_zero _).symm))⟩
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      subst hr_eq
      simp only [Nat.cast_zero, le_zero_iff, ofArray_eq_zero_iff] at hle
      exact hle hARF_nz
    rw [natCast_eq_diagTensor, diagTensor_pos hr_pos] at hle ⊢
    set D_rat := TensorArray.diagArray (R := RatFunc F) k r hr_pos
    set D_F := TensorArray.diagArray (R := F) k r hr_pos
    have hrest : A_RF.RestrictsTo D_rat := restrictsTo_of_ofArray_le hARF_nz
      (TensorArray.diagArray_isNonzero hr_pos) hle
    obtain ⟨L, hL⟩ := hrest
    classical
    let f_leg : Fin k → Polynomial F := fun d ↦
      ∏ p : Fin (A.dims d) × Fin (D_rat.dims d), (L d p.1 p.2).denom
    have hf_leg_ne : ∀ d, f_leg d ≠ 0 := fun d ↦
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ RatFunc.denom_ne_zero _
    let B : ∀ d : Fin k, Matrix (Fin (A.dims d)) (Fin (D_F.dims d)) (Polynomial F) := fun d ↦
      Matrix.of fun j b ↦
        (L d j b).num * ∏ p ∈ Finset.univ.erase (j, b), (L d p.1 p.2).denom
    have hB_eq : ∀ (d : Fin k) (j : Fin (A.dims d)) (b : Fin (D_F.dims d)),
        algebraMap (Polynomial F) (RatFunc F) (B d j b) =
          algebraMap (Polynomial F) (RatFunc F) (f_leg d) * L d j b := fun d j b ↦ by
      have hf_split : f_leg d =
          (L d j b).denom * ∏ p ∈ Finset.univ.erase (j, b), (L d p.1 p.2).denom :=
        (Finset.mul_prod_erase Finset.univ
          (fun p : Fin (A.dims d) × Fin (D_rat.dims d) ↦ (L d p.1 p.2).denom)
          (Finset.mem_univ (j, b))).symm
      have hden_ne : algebraMap (Polynomial F) (RatFunc F) (L d j b).denom ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr (RatFunc.denom_ne_zero _)
      have hnum : algebraMap (Polynomial F) (RatFunc F) (L d j b).num =
          algebraMap (Polynomial F) (RatFunc F) (L d j b).denom * L d j b := by
        have := RatFunc.num_div_denom (L d j b)
        rwa [div_eq_iff hden_ne, mul_comm] at this
      dsimp [B]
      rw [hf_split, map_mul, map_mul, hnum]
      ring
    set f : Polynomial F := ∏ d : Fin k, f_leg d
    have hf_ne : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ ↦ hf_leg_ne d
    have hpoly_id : ∀ j : ∀ d, Fin (A.dims d),
        (∑ i : ∀ d, Fin (D_F.dims d),
          Polynomial.C (D_F.entry i) * ∏ d : Fin k, B d (j d) (i d)) =
            f * Polynomial.C (A.entry j) := by
      intro j
      apply RatFunc.algebraMap_injective F
      have halg_C : ∀ x : F,
          algebraMap (Polynomial F) (RatFunc F) (Polynomial.C x) = algebraMap F (RatFunc F) x :=
        fun x ↦ (IsScalarTower.algebraMap_apply F (Polynomial F) (RatFunc F) x).symm
      rw [map_sum, map_mul, halg_C]
      have hj := applyLocal_entry_eq hL j
      dsimp only [A_RF] at hj
      rw [← hj]
      have hdiag_map : ∀ i : ∀ d, Fin (D_F.dims d),
          algebraMap F (RatFunc F) (D_F.entry i) = D_rat.entry i := fun i ↦ by
        refine (congrArg (algebraMap F (RatFunc F))
          (TensorArray.diagArray_entry k r hr_pos i)).trans
          (Eq.trans ?_ (TensorArray.diagArray_entry k r hr_pos i).symm)
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_prod]
        exact Finset.prod_congr rfl fun h _ ↦ by split_ifs <;> simp
      have hf_map : algebraMap (Polynomial F) (RatFunc F) f =
          ∏ d : Fin k, algebraMap (Polynomial F) (RatFunc F) (f_leg d) := map_prod _ _ _
      rw [hf_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, halg_C, hdiag_map, map_prod]
      simp_rw [hB_eq, Finset.prod_mul_distrib]
      ring
    set a : ℕ := f.natTrailingDegree
    set c : F := f.coeff a
    have hc_ne : c ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf_ne
    let d₀ : Fin k := ⟨0, by omega⟩
    let B' : ∀ d : Fin k, Matrix (Fin (A.dims d)) (Fin (D_F.dims d)) (Polynomial F) :=
      fun d ↦ Matrix.of fun j b ↦ (if d = d₀ then Polynomial.C c⁻¹ else 1) * B d j b
    refine ⟨a, ?_⟩
    rw [ofArray_eq_some hA_nz, ofArray_eq_some (TensorArray.diagArray_isNonzero hr_pos)]
    refine ⟨B', fun j ↦ ?_⟩
    have hP_eq : (∑ i : ∀ d, Fin (D_F.dims d),
        Polynomial.C (D_F.entry i) * ∏ d : Fin k, B' d (j d) (i d)) =
        Polynomial.C (c⁻¹ * A.entry j) * f := by
      have h1 : (∑ i : ∀ d, Fin (D_F.dims d),
          Polynomial.C (D_F.entry i) * ∏ d : Fin k, B' d (j d) (i d)) =
          Polynomial.C c⁻¹ * (f * Polynomial.C (A.entry j)) := by
        rw [← hpoly_id j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hprod : ∏ d, B' d (j d) (i d) = Polynomial.C c⁻¹ * ∏ d, B d (j d) (i d) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d₀),
            ← Finset.mul_prod_erase Finset.univ (fun d ↦ B d (j d) (i d)) (Finset.mem_univ d₀)]
          have h0 : B' d₀ (j d₀) (i d₀) = Polynomial.C c⁻¹ * B d₀ (j d₀) (i d₀) := by simp [B']
          have hrest' : ∏ d ∈ Finset.univ.erase d₀, B' d (j d) (i d) =
              ∏ d ∈ Finset.univ.erase d₀, B d (j d) (i d) :=
            Finset.prod_congr rfl fun d hd ↦ by simp [B', Finset.ne_of_mem_erase hd]
          rw [h0, hrest']; ring
        rw [hprod]; ring
      rw [h1, Polynomial.C_mul]; ring
    dsimp only
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · rw [congrArg (fun P : Polynomial F ↦ P.coeff t) hP_eq, Polynomial.coeff_C_mul]
      have hft0 : f.coeff t = 0 := by
        apply Polynomial.coeff_eq_zero_of_lt_trailingDegree
        rw [Polynomial.trailingDegree_eq_natTrailingDegree hf_ne]
        exact_mod_cast ht
      rw [hft0, mul_zero]
    · rw [congrArg (fun P : Polynomial F ↦ P.coeff a) hP_eq, Polynomial.coeff_C_mul]
      dsimp [c]
      rw [mul_comm c⁻¹ (A.entry j), mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]

/-! ### Private Non-Vacuity Witness -/

private instance instFactTwoLeTwoDeg : Fact (2 ≤ 2) := ⟨le_rfl⟩

example : DegeneratesTo (2 : TensorSemiring 2 ℚ) (2 : TensorSemiring 2 ℚ) :=
  DegeneratesTo.refl _

end Degeneration

end TensorSemiring

end PaperLib
