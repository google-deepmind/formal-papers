module

public import PaperLib.Combinatorics.Young.SkewDecomposition
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.Young.HookLength.Formula

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Order.Prod.Lex.Basic

/-!
# Lattice Walks and the Gessel–Zeilberger Reflection Formula for Skew Tableaux

This module proves the lattice-walk bijection, multinomial enumeration, Gessel–Zeilberger / André
reflection formula, and Frobenius–Gessel–Zeilberger falling-factorial determinant identity for
`YoungDiagram.skewStandardCount`:

1. **Unconstrained and subdiagonal lattice walks (`YoungDiagram.UnconstrainedWalk`,
   `YoungDiagram.SubdiagWalk`, `YoungDiagram.walkCount`)**: counts unconstrained positive unit-step
   walks in `ℤ^k` via multinomial coefficients (`YoungDiagram.walkCount_eq_multinomial`,
   `YoungDiagram.walkCount_eq_ite`).
2. **Tableau–walk bijection (`YoungDiagram.skewStandardEquivSubdiagWalk`)**: for `ν ≤ μ` and
   `μ.colLen 0 ≤ k`, establishes an explicit bijection between `TauCeti.SkewStandardYoungTableau
   ν μ` and `SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ)`.
3. **Gessel–Zeilberger / André reflection formula
   (`YoungDiagram.skewStandardCount_eq_gesselZeilbergerSum`)**: via a first-collision
   sign-reversing involution on signed unconstrained walks, proves
   `ν.skewStandardCount μ = ∑ w : Equiv.Perm (Fin k), Equiv.Perm.sign w *
   walkCount k (shiftedImage k w ν) (rowLenInt k μ)`.
4. **Frobenius–Gessel–Zeilberger determinant and ratio formula**: proves the polynomial
   falling-factorial determinant identity
   `YoungDiagram.skewStandardCount_mul_prod_factorial_betaNumber_eq_det`,
   eliminates beta-number factorials via `TauCeti.standardCount_mul_prod_factorial_betaNumber`
   (`YoungDiagram.skewStandardCount_mul_prod_betaNumber_sub`), and derives the characteristic-zero
   rational ratio `YoungDiagram.skewStandardCount_div_standardCount_eq`.

## Main declarations

* `YoungDiagram.rowLenInt`, `YoungDiagram.walkPos`, `YoungDiagram.UnconstrainedWalk`,
  `YoungDiagram.SubdiagWalk`, `YoungDiagram.walkCount`, `YoungDiagram.prod_factorial_mul_walkCount`,
  `YoungDiagram.walkCount_eq_multinomial`, `YoungDiagram.walkCount_eq_ite`.
* `YoungDiagram.skewStandardEquivSubdiagWalk`, `YoungDiagram.skewStandardCount_eq_card_subdiagWalk`.
* `YoungDiagram.shiftedImage`, `YoungDiagram.gesselZeilbergerSum`,
  `YoungDiagram.skewStandardCount_eq_gesselZeilbergerSum_of_colLen_le`,
  `YoungDiagram.skewStandardCount_eq_gesselZeilbergerSum`.
* `YoungDiagram.walkCount_shiftedImage_mul_prod_factorial_betaNumber`,
  `YoungDiagram.skewStandardCount_mul_prod_factorial_betaNumber`,
  `YoungDiagram.skewStandardCount_mul_prod_factorial_betaNumber_eq_det`,
  `YoungDiagram.skewStandardCount_mul_prod_betaNumber_sub`,
  `YoungDiagram.skewStandardCount_div_standardCount_eq`.

## References

* Shalosh B. Ekhad, Doron Zeilberger, *Experimenting with Standard Young Tableaux*,
  arXiv:2303.17023 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace YoungDiagram

open scoped BigOperators Nat
open TauCeti (SkewStandardYoungTableau standardCount)

/-! ### Lattice walks and multinomial enumeration -/

section LatticeWalks

/-- Integer row-length vector of a Young diagram `μ` truncated to `Fin k`. -/
def rowLenInt (k : ℕ) (μ : YoungDiagram) : Fin k → ℤ := fun r ↦ (μ.rowLen r : ℤ)

/-- Defining equation for `YoungDiagram.rowLenInt`. -/
theorem rowLenInt_def (k : ℕ) (μ : YoungDiagram) (r : Fin k) :
    rowLenInt k μ r = (μ.rowLen r : ℤ) := (rfl)

/-- Position in `Fin k → ℤ` reached from `a` after executing step list `s : List (Fin k)`. -/
def walkPos {k : ℕ} (a : Fin k → ℤ) (s : List (Fin k)) : Fin k → ℤ :=
  fun r ↦ a r + (s.count r : ℤ)

@[simp, grind =]
theorem walkPos_nil {k : ℕ} (a : Fin k → ℤ) : walkPos a [] = a := by
  ext r; simp [walkPos]

@[simp, grind =]
theorem walkPos_append {k : ℕ} (a : Fin k → ℤ) (s t : List (Fin k)) :
    walkPos a (s ++ t) = walkPos (walkPos a s) t := by
  ext r; simp only [walkPos, List.count_append, Nat.cast_add, add_assoc]

/-- An unconstrained positive unit-step lattice walk from `a` to `b` in `Fin k → ℤ`. -/
@[ext]
structure UnconstrainedWalk (k : ℕ) (a b : Fin k → ℤ) where
  /-- Sequence of coordinate step indices. -/
  steps : List (Fin k)
  /-- Endpoint condition `walkPos a steps = b`. -/
  end_eq : walkPos a steps = b

/-- A subdiagonal (antitone) lattice walk from `a` to `b` in `Fin k → ℤ`, remaining in
`{ x : Fin k → ℤ | Antitone x }` at every prefix. -/
@[ext]
structure SubdiagWalk (k : ℕ) (a b : Fin k → ℤ) where
  /-- Sequence of coordinate step indices. -/
  steps : List (Fin k)
  /-- Endpoint condition `walkPos a steps = b`. -/
  end_eq : walkPos a steps = b
  /-- Antitonicity at every prefix length `t ≤ steps.length`. -/
  antitone_prefix : ∀ t ≤ steps.length, Antitone (walkPos a (steps.take t))

private theorem list_sum_count {k : ℕ} (s : List (Fin k)) : ∑ r : Fin k, s.count r = s.length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, List.length_cons, ih]; simp

private theorem walkPos_length_eq {k : ℕ} {a b : Fin k → ℤ} {s : List (Fin k)}
    (hs : walkPos a s = b) : s.length = ∑ r : Fin k, (b r - a r).toNat := by
  rw [← list_sum_count s]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr := congrFun hs r; dsimp only [walkPos] at hr; omega

private theorem count_ofFn {L : ℕ} {α : Type*} [DecidableEq α] (f : Fin L → α) (r : α) :
    (List.ofFn f).count r = (Finset.univ.filter fun t : Fin L ↦ f t = r).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ, add_comm]
    simp [beq_iff_eq]

private def walkLen {k : ℕ} (a b : Fin k → ℤ) : ℕ := ∑ r : Fin k, (b r - a r).toNat

private def unconstrainedWalkEquivFun {k : ℕ} (a b : Fin k → ℤ) :
    UnconstrainedWalk k a b ≃
      { f : Fin (walkLen a b) → Fin k //
        ∀ r : Fin k, a r + ((Finset.univ.filter fun t ↦ f t = r).card : ℤ) = b r } where
  toFun w := ⟨fun t ↦ w.steps[t.val]'(t.isLt.trans_eq (walkPos_length_eq w.end_eq).symm), fun r ↦ by
    have hof : List.ofFn (fun t : Fin (walkLen a b) ↦
        w.steps[t.val]'(t.isLt.trans_eq (walkPos_length_eq w.end_eq).symm)) = w.steps :=
      List.ext_getElem (by simp [walkPos_length_eq w.end_eq, walkLen]) fun i hi _ ↦ by simp
    rw [← count_ofFn, hof]; exact congrFun w.end_eq r⟩
  invFun f :=
    ⟨List.ofFn f.val, funext fun r ↦ by
      change a r + ((List.ofFn f.val).count r : ℤ) = b r
      rw [count_ofFn]; exact f.property r⟩
  left_inv w := UnconstrainedWalk.ext <|
    List.ext_getElem (by simp [walkPos_length_eq w.end_eq, walkLen]) fun i hi _ ↦ by simp
  right_inv f := Subtype.ext <| funext fun t ↦ by simp

/-- Finiteness of unconstrained walks between two fixed lattice points. -/
noncomputable instance instFintypeUnconstrainedWalk {k : ℕ} (a b : Fin k → ℤ) :
    Fintype (UnconstrainedWalk k a b) := by
  classical
  have hsum : ∀ s : List (Fin k), ∑ r : Fin k, s.count r = s.length := fun s ↦ by
    induction s with
    | nil => simp
    | cons x xs ih =>
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, List.length_cons, ih]; simp
  have hlen : ∀ w : UnconstrainedWalk k a b,
      w.steps.length = ∑ r : Fin k, (b r - a r).toNat := fun w ↦ by
    rw [← hsum w.steps]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := congrFun w.end_eq r; dsimp only [walkPos] at hr; omega
  have hinj : Function.Injective (fun w : UnconstrainedWalk k a b ↦
      (fun t : Fin (∑ r : Fin k, (b r - a r).toNat) ↦
        w.steps[t.val]'(t.isLt.trans_eq (hlen w).symm))) := fun w₁ w₂ h ↦ by
    ext1
    exact List.ext_getElem ((hlen w₁).trans (hlen w₂).symm)
      fun i hi _ ↦ congrFun h ⟨i, hi.trans_eq (hlen w₁)⟩
  exact @Fintype.ofFinite _ (Finite.of_injective _ hinj)

/-- Finiteness of subdiagonal walks between two fixed lattice points. -/
noncomputable instance instFintypeSubdiagWalk {k : ℕ} (a b : Fin k → ℤ) :
    Fintype (SubdiagWalk k a b) := by
  classical
  have hinj : Function.Injective (fun w : SubdiagWalk k a b ↦
      (⟨w.steps, w.end_eq⟩ : UnconstrainedWalk k a b)) := fun w₁ w₂ h ↦ by
    ext1; exact congrArg UnconstrainedWalk.steps h
  exact @Fintype.ofFinite _ (Finite.of_injective _ hinj)

/-- The number of unconstrained positive unit-step walks from `a` to `b` in `Fin k → ℤ`. -/
noncomputable def walkCount (k : ℕ) (a b : Fin k → ℤ) : ℕ :=
  Fintype.card (UnconstrainedWalk k a b)

/-- Explicit cardinality definition of `YoungDiagram.walkCount`. -/
theorem walkCount_def (k : ℕ) (a b : Fin k → ℤ) :
    walkCount k a b = Fintype.card (UnconstrainedWalk k a b) := (rfl)

/-- If some coordinate of `b` is strictly less than the corresponding coordinate of `a`, there are
no positive unit-step walks from `a` to `b`. -/
theorem walkCount_eq_zero_of_lt {k : ℕ} {a b : Fin k → ℤ} (h : ∃ r, b r < a r) :
    walkCount k a b = 0 := by
  obtain ⟨r, hr⟩ := h
  have : IsEmpty (UnconstrainedWalk k a b) := ⟨fun w ↦ by
    have hpos := congrFun w.end_eq r; dsimp only [walkPos] at hpos; omega⟩
  rw [walkCount_def, Fintype.card_eq_zero]

private theorem prod_factorial_mul_card_fun_eq {k : ℕ} :
    ∀ (L : ℕ) (d : Fin k → ℕ), ∑ r : Fin k, d r = L →
      (∏ r : Fin k, (d r)!) * Fintype.card { f : Fin L → Fin k //
          ∀ r : Fin k, (Finset.univ.filter fun t ↦ f t = r).card = d r } = L !
  | 0, d, hsum => by
    have hd : ∀ r, d r = 0 := fun r ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans_eq hsum)
    have huniq : Unique { f : Fin 0 → Fin k //
        ∀ r : Fin k, (Finset.univ.filter fun t ↦ f t = r).card = d r } :=
      ⟨⟨Fin.elim0, fun r ↦ by simp [hd r]⟩, fun f ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x)⟩
    simp [hd, Fintype.card_unique]
  | L + 1, d, hsum => by
    classical
    let W := { f : Fin (L + 1) → Fin k //
      ∀ r : Fin k, (Finset.univ.filter fun t ↦ f t = r).card = d r }
    have hsplit : Fintype.card W = ∑ r₀ : Fin k, Fintype.card { f : W // f.val 0 = r₀ } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun f : W ↦ f.val 0).symm
    have hterm : ∀ r₀ : Fin k, (∏ r : Fin k, (d r)!) * Fintype.card { f : W // f.val 0 = r₀ } =
        d r₀ * L ! := fun r₀ ↦ by
      by_cases hdr : d r₀ = 0
      · have : IsEmpty { f : W // f.val 0 = r₀ } := ⟨fun ⟨f, hf⟩ ↦ by
          have hp : 0 < (Finset.univ.filter fun t : Fin (L + 1) ↦ f.val t = r₀).card :=
            Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
          rw [f.property r₀, hdr] at hp; exact Nat.lt_irrefl 0 hp⟩
        simp [hdr, Fintype.card_eq_zero]
      · have hpos : 0 < d r₀ := Nat.pos_of_ne_zero hdr
        let d' := Function.update d r₀ (d r₀ - 1)
        let e : { f : W // f.val 0 = r₀ } ≃ { g : Fin L → Fin k //
            ∀ r : Fin k, (Finset.univ.filter fun t ↦ g t = r).card = d' r } :=
          { toFun := fun ⟨f, hf⟩ ↦ ⟨fun t ↦ f.val t.succ, fun r ↦ by
              have hcard := f.property r
              rw [Finset.card_filter, Fin.sum_univ_succ, hf] at hcard
              rw [Finset.card_filter]
              by_cases hr : r = r₀
              · subst hr; simp only [↓reduceIte, d', Function.update_self] at hcard ⊢; omega
              · have hne : r₀ ≠ r := Ne.symm hr
                simp only [hne, ↓reduceIte, zero_add, d', Function.update_of_ne hr] at hcard ⊢
                exact hcard⟩
            invFun := fun g ↦ ⟨⟨Fin.cons r₀ g.val, fun r ↦ by
              have hcard := g.property r
              rw [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
              simp only [Fin.cons_succ]
              rw [Finset.card_filter] at hcard
              by_cases hr : r = r₀
              · subst hr; simp only [↓reduceIte, d', Function.update_self] at hcard ⊢; omega
              · have hne : r₀ ≠ r := Ne.symm hr
                simp only [hne, ↓reduceIte, zero_add, d', Function.update_of_ne hr] at hcard ⊢
                exact hcard⟩, by simp⟩
            left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun t ↦ by
              cases t using Fin.cases with | zero => exact hf.symm | succ _ => rfl
            right_inv := fun g ↦ Subtype.ext <| funext fun t ↦ by simp }
        have hih : (∏ r : Fin k, (d' r)!) * Fintype.card { g : Fin L → Fin k //
            ∀ r : Fin k, (Finset.univ.filter fun t ↦ g t = r).card = d' r } = L ! := by
          refine prod_factorial_mul_card_fun_eq L d' ?_
          rw [← Finset.add_sum_erase Finset.univ d' (Finset.mem_univ r₀)]
          have hrest : ∑ r ∈ Finset.univ.erase r₀, d' r = ∑ r ∈ Finset.univ.erase r₀, d r :=
            Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.ne_of_mem_erase hr) _ d
          rw [hrest, show d' r₀ = d r₀ - 1 from Function.update_self _ _ _]
          rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ r₀)] at hsum; omega
        have hother : ∏ r ∈ Finset.univ.erase r₀, (d r)! =
            ∏ r ∈ Finset.univ.erase r₀, (d' r)! :=
          Finset.prod_congr rfl fun r hr ↦
            congrArg Nat.factorial (Function.update_of_ne (Finset.ne_of_mem_erase hr) _ d).symm
        rw [Fintype.card_congr e,
          ← Finset.mul_prod_erase Finset.univ (fun r ↦ (d r)!) (Finset.mem_univ r₀),
          ← Nat.mul_factorial_pred hdr, hother,
          show (d r₀ - 1)! = (d' r₀)! from
            (congrArg Nat.factorial (Function.update_self _ _ _)).symm]
        let cCard := Fintype.card { g : Fin L → Fin k //
          ∀ r : Fin k, (Finset.univ.filter fun t ↦ g t = r).card = d' r }
        calc d r₀ * (d' r₀)! * (∏ r ∈ Finset.univ.erase r₀, (d' r)!) * cCard
            = d r₀ * (((d' r₀)! * ∏ r ∈ Finset.univ.erase r₀, (d' r)!) * cCard) := by ring
          _ = d r₀ * ((∏ r : Fin k, (d' r)!) * cCard) := by
              rw [Finset.mul_prod_erase Finset.univ (fun r ↦ (d' r)!) (Finset.mem_univ r₀)]
          _ = d r₀ * L ! := by rw [hih]
    calc (∏ r : Fin k, (d r)!) * Fintype.card W
        = ∑ r₀ : Fin k, (∏ r : Fin k, (d r)!) * Fintype.card { f : W // f.val 0 = r₀ } := by
          rw [hsplit, Finset.mul_sum]
      _ = ∑ r₀ : Fin k, d r₀ * L ! := Finset.sum_congr rfl fun r₀ _ ↦ hterm r₀
      _ = (L + 1) * L ! := by rw [← Finset.sum_mul, hsum]
      _ = (L + 1)! := Nat.factorial_succ L

/-- Factorial-product equation for `YoungDiagram.walkCount` whenever `a ≤ b` pointwise. -/
theorem prod_factorial_mul_walkCount {k : ℕ} {a b : Fin k → ℤ} (h : ∀ r, a r ≤ b r) :
    (∏ r : Fin k, (b r - a r).toNat !) * walkCount k a b =
      (∑ r : Fin k, (b r - a r).toNat)! := by
  classical
  rw [walkCount_def, Fintype.card_congr (unconstrainedWalkEquivFun a b)]
  have heq : { f : Fin (walkLen a b) → Fin k //
        ∀ r : Fin k, a r + ((Finset.univ.filter fun t ↦ f t = r).card : ℤ) = b r } ≃
      { f : Fin (walkLen a b) → Fin k //
        ∀ r : Fin k, (Finset.univ.filter fun t ↦ f t = r).card = (b r - a r).toNat } :=
    Equiv.subtypeEquivRight fun f ↦ forall_congr' fun r ↦ by have := h r; omega
  rw [Fintype.card_congr heq]
  exact prod_factorial_mul_card_fun_eq (walkLen a b) (fun r ↦ (b r - a r).toNat) rfl

/-- Multinomial formula for `YoungDiagram.walkCount` whenever `a ≤ b` pointwise. -/
theorem walkCount_eq_multinomial {k : ℕ} {a b : Fin k → ℤ} (h : ∀ r, a r ≤ b r) :
    walkCount k a b = Nat.multinomial Finset.univ (fun r ↦ (b r - a r).toNat) := by
  have hpos : 0 < ∏ r : Fin k, (b r - a r).toNat ! := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_left hpos
    ((prod_factorial_mul_walkCount h).trans (Nat.multinomial_spec _ _).symm)

/-- Closed-form conditional factorial-quotient formula for `YoungDiagram.walkCount`. -/
theorem walkCount_eq_ite {k : ℕ} (a b : Fin k → ℤ) :
    walkCount k a b =
      if ∀ r, a r ≤ b r then
        (∑ r : Fin k, (b r - a r).toNat)! / ∏ r : Fin k, (b r - a r).toNat !
      else 0 := by
  split_ifs with h
  · exact walkCount_eq_multinomial h
  · push Not at h; exact walkCount_eq_zero_of_lt h

end LatticeWalks

/-! ### Bijection between skew standard Young tableaux and subdiagonal walks -/

section SubdiagWalkBijection

private def subSkewDiagram {ν μ : YoungDiagram} (T : SkewStandardYoungTableau ν μ) (t : ℕ) :
    YoungDiagram where
  cells := ν.cells ∪ (μ.cells.filter fun c ↦ ∃ h : c ∈ μ.cells \ ν.cells, (T ⟨c, h⟩).val < t)
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem
    simp only [Finset.coe_union, Finset.coe_filter, Set.mem_union, Finset.mem_coe, mem_cells,
      Set.mem_ofPred_eq] at hmem ⊢
    rcases hmem with hν | ⟨hμ, hc, hlt⟩
    · exact Or.inl (ν.isLowerSet hle hν)
    · by_cases h₁ν : (i₁, j₁) ∈ ν
      · exact Or.inl h₁ν
      · refine Or.inr ⟨μ.isLowerSet hle hμ, Finset.mem_sdiff.mpr
          ⟨(mem_cells _).mpr (μ.isLowerSet hle hμ), fun h ↦ h₁ν ((mem_cells _).mp h)⟩, ?_⟩
        obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hle
        have hmidμ : (i₁, j₂) ∈ μ := μ.up_left_mem hi le_rfl hμ
        have hmidν : (i₁, j₂) ∉ ν := fun h ↦ h₁ν (ν.up_left_mem le_rfl hj h)
        have hc₁ : (i₁, j₁) ∈ μ.cells \ ν.cells :=
          Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr (μ.isLowerSet hle hμ),
            fun h ↦ h₁ν ((mem_cells _).mp h)⟩
        have hmid : (i₁, j₂) ∈ μ.cells \ ν.cells :=
          Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hmidμ, fun h ↦ hmidν ((mem_cells _).mp h)⟩
        have h1 : (T ⟨(i₁, j₁), hc₁⟩).val ≤ (T ⟨(i₁, j₂), hmid⟩).val := by
          rcases eq_or_lt_of_le hj with rfl | hltj
          · exact le_rfl
          · exact (T.row_strict ⟨(i₁, j₁), hc₁⟩ ⟨(i₁, j₂), hmid⟩ rfl hltj).le
        have h2 : (T ⟨(i₁, j₂), hmid⟩).val ≤ (T ⟨(i₂, j₂), hc⟩).val := by
          rcases eq_or_lt_of_le hi with rfl | hlti
          · exact le_rfl
          · exact (T.col_strict ⟨(i₁, j₂), hmid⟩ ⟨(i₂, j₂), hc⟩ rfl hlti).le
        exact (h1.trans h2).trans_lt hlt

private theorem mem_subSkewDiagram {ν μ : YoungDiagram} (T : SkewStandardYoungTableau ν μ)
    (t : ℕ) (c : ℕ × ℕ) :
    c ∈ subSkewDiagram T t ↔ c ∈ ν ∨ ∃ h : c ∈ μ.cells \ ν.cells, (T ⟨c, h⟩).val < t := by
  change c ∈ (subSkewDiagram T t).cells ↔ _
  simp only [subSkewDiagram, Finset.mem_union, Finset.mem_filter, mem_cells]
  exact ⟨fun h ↦ h.imp_right fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩,
    fun h ↦ h.imp_right fun ⟨h1, h2⟩ ↦ ⟨(Finset.mem_sdiff.mp h1).1, h1, h2⟩⟩

private theorem take_ofFn_count_eq {L k : ℕ} (f : Fin L → Fin k) {t : ℕ} (ht : t ≤ L) (r : Fin k) :
    ((List.ofFn f).take t).count r =
      (Finset.univ.filter fun u : Fin L ↦ u.val < t ∧ f u = r).card := by
  have htake : (List.ofFn f).take t = List.ofFn (fun u : Fin t ↦ f ⟨u.val, u.isLt.trans_le ht⟩) :=
    List.ext_getElem (by simp [ht]) fun i hi _ ↦ by simp
  rw [htake, count_ofFn]
  refine Finset.card_bij (fun u _ ↦ ⟨u.val, u.isLt.trans_le ht⟩) (fun u hu ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin L → ℕ) h)) (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact ⟨u.isLt, hu⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨⟨u.val, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, Fin.ext rfl⟩

private theorem take_add_one {α : Type*} (s : List α) {t : ℕ} (ht : t < s.length) :
    s.take (t + 1) = s.take t ++ [s[t]] := by
  induction s generalizing t with
  | nil => cases ht
  | cons a l ih =>
    cases t with
    | zero => simp
    | succ t =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (a :: ·) (ih (Nat.lt_of_succ_lt_succ ht))

private theorem count_take_mono {α : Type*} [DecidableEq α] (s : List α) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (r : α) : (s.take t₁).count r ≤ (s.take t₂).count r := by
  induction s generalizing t₁ t₂ with
  | nil => simp
  | cons a l ih =>
    cases t₁ with
    | zero => simp
    | succ t₁ =>
      cases t₂ with
      | zero => omega
      | succ t₂ =>
        simp only [List.take_succ_cons, List.count_cons]
        have := ih (Nat.le_of_succ_le_succ hle); omega

private theorem count_take_le {α : Type*} [DecidableEq α] (s : List α) (t : ℕ) (r : α) :
    (s.take t).count r ≤ s.count r := by
  induction s generalizing t with
  | nil => simp
  | cons a l ih =>
    cases t with
    | zero => simp
    | succ t =>
      simp only [List.take_succ_cons, List.count_cons]
      have := ih t; split_ifs <;> omega

private theorem card_filter_fst_eq (D : YoungDiagram) (r : ℕ) :
    (D.cells.filter fun c ↦ c.1 = r).card = D.rowLen r := by
  rw [← Finset.card_range (D.rowLen r)]
  refine Finset.card_bij (fun c _ ↦ c.2) (fun c hc ↦ ?_) (fun a ha b hb h ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, mem_cells] at hc
    exact Finset.mem_range.mpr (mem_iff_lt_rowLen.mp (hc.2 ▸ hc.1))
  · simp only [Finset.mem_filter] at ha hb; exact Prod.ext (ha.2.trans hb.2.symm) h
  · exact ⟨(r, j), Finset.mem_filter.mpr
      ⟨(mem_cells _).mpr (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj)), rfl⟩, rfl⟩

private theorem subdiagWalk_length_eq {k : ℕ} {ν μ : YoungDiagram} (hle : ν ≤ μ)
    (hk : μ.colLen 0 ≤ k) {s : List (Fin k)} (hs : walkPos (rowLenInt k ν) s = rowLenInt k μ) :
    s.length = μ.card - ν.card := by
  rw [walkPos_length_eq hs]
  have hνk : ν.colLen 0 ≤ k := (colLen_le_of_le hle 0).trans hk
  have hsub : ∀ r : Fin k,
      (rowLenInt k μ r - rowLenInt k ν r).toNat = μ.rowLen r.val - ν.rowLen r.val :=
    fun r ↦ by have := rowLen_le_of_le hle r.val; simp only [rowLenInt_def]; omega
  simp_rw [hsub]
  have hadd : ∑ r : Fin k, (μ.rowLen r.val - ν.rowLen r.val) + ∑ r : Fin k, ν.rowLen r.val =
      ∑ r : Fin k, μ.rowLen r.val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (rowLen_le_of_le hle r.val)
  have hμc : ∑ r : Fin k, μ.rowLen r.val = μ.card := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ μ.rowLen r) k, card_eq_sum_range_rowLen μ hk]
  have hνc : ∑ r : Fin k, ν.rowLen r.val = ν.card := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ ν.rowLen r) k, card_eq_sum_range_rowLen ν hνk]
  omega

private def skewSteps {k : ℕ} {ν μ : YoungDiagram} (hk : μ.colLen 0 ≤ k)
    (T : SkewStandardYoungTableau ν μ) : List (Fin k) :=
  List.ofFn fun u : Fin (μ.card - ν.card) ↦
    (⟨(T.labeling.symm u).val.1, (lt_colLen_zero_of_mem
      ((mem_cells _).mp (Finset.mem_sdiff.mp (T.labeling.symm u).property).1)).trans_le hk⟩ : Fin k)

private theorem walkPos_skewSteps {k : ℕ} {ν μ : YoungDiagram} (hk : μ.colLen 0 ≤ k)
    (T : SkewStandardYoungTableau ν μ) {t : ℕ} (ht : t ≤ μ.card - ν.card) (r : Fin k) :
    walkPos (rowLenInt k ν) ((skewSteps hk T).take t) r =
      ((subSkewDiagram T t).rowLen r.val : ℤ) := by
  dsimp only [walkPos, rowLenInt, skewSteps]
  rw [take_ofFn_count_eq _ ht]
  have hdisj : Disjoint (ν.cells.filter fun c ↦ c.1 = r.val)
      (μ.cells.filter fun c ↦ c.1 = r.val ∧ ∃ h : c ∈ μ.cells \ ν.cells, (T ⟨c, h⟩).val < t) :=
    Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
      rw [Finset.mem_filter] at hc1 hc2; exact (Finset.mem_sdiff.mp hc2.2.2.choose).2 hc1.1
  have hunion : (subSkewDiagram T t).cells.filter (·.1 = r.val) = (ν.cells.filter (·.1 = r.val)) ∪
      (μ.cells.filter fun c ↦ c.1 = r.val ∧ ∃ h : c ∈ μ.cells \ ν.cells, (T ⟨c, h⟩).val < t) := by
    ext c; simp only [subSkewDiagram, Finset.mem_filter, Finset.mem_union]; tauto
  let fBij : ∀ c, c ∈ (μ.cells.filter fun c ↦ c.1 = r.val ∧ ∃ h : c ∈ μ.cells \ ν.cells,
      (T ⟨c, h⟩).val < t) → Fin (μ.card - ν.card) :=
    fun c hc ↦ T ⟨c, (Finset.mem_filter.mp hc).2.2.choose⟩
  have hbij : (μ.cells.filter fun c ↦ c.1 = r.val ∧ ∃ h : c ∈ μ.cells \ ν.cells,
      (T ⟨c, h⟩).val < t).card =
      (Finset.univ.filter fun u : Fin (μ.card - ν.card) ↦
        u.val < t ∧ (⟨(T.labeling.symm u).val.1, (lt_colLen_zero_of_mem ((mem_cells _).mp
          (Finset.mem_sdiff.mp (T.labeling.symm u).property).1)).trans_le hk⟩ : Fin k) =
          r).card := by
    refine Finset.card_bij fBij
      (fun c hc ↦ ?_) (fun a ha b hb h ↦ congrArg Subtype.val (T.labeling.injective h))
      (fun u hu ↦ ?_)
    · obtain ⟨_, hr, hdiff, hlt⟩ := Finset.mem_filter.mp hc
      dsimp only [fBij]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, Fin.ext ?_⟩
      change (T.labeling.symm (T.labeling ⟨c, hdiff⟩)).val.1 = r.val
      rw [T.labeling.symm_apply_apply]; exact hr
    · obtain ⟨hlt, hr⟩ := (Finset.mem_filter.mp hu).2
      let hsub := T.labeling.symm u
      refine ⟨hsub.val, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hsub.property).1,
        show hsub.val.1 = r.val from congrArg Fin.val hr, hsub.property, ?_⟩, ?_⟩
      · change (T.labeling (T.labeling.symm u)).val < t
        rw [T.labeling.apply_symm_apply]; exact hlt
      · dsimp only [fBij]; exact T.labeling.apply_symm_apply u
  have hcard := congrArg Finset.card hunion
  rw [card_filter_fst_eq, Finset.card_union_of_disjoint hdisj, card_filter_fst_eq, hbij] at hcard
  have hcard_z := congrArg (Nat.cast : ℕ → ℤ) hcard
  push_cast at hcard_z
  exact hcard_z.symm

private def skewToWalk {k : ℕ} {ν μ : YoungDiagram} (hle : ν ≤ μ) (hk : μ.colLen 0 ≤ k)
    (T : SkewStandardYoungTableau ν μ) : SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ) where
  steps := skewSteps hk T
  end_eq := by
    ext r
    have hlen : (skewSteps hk T).length = μ.card - ν.card := List.length_ofFn
    have h := walkPos_skewSteps hk T (le_refl (μ.card - ν.card)) r
    rw [← hlen, List.take_length] at h; rw [h, rowLenInt_def]
    congr 1; refine congrArg (fun D : YoungDiagram ↦ D.rowLen r.val) ?_
    ext c; rw [mem_cells, mem_cells, mem_subSkewDiagram, hlen]
    refine ⟨fun hc ↦ hc.elim (fun hν ↦ hle hν) (fun ⟨hc, _⟩ ↦
      (mem_cells _).mp (Finset.mem_sdiff.mp hc).1), fun hc ↦ ?_⟩
    by_cases hν : c ∈ ν
    · exact Or.inl hν
    · have hc' : c ∈ μ.cells \ ν.cells :=
        Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hc, fun h ↦ hν ((mem_cells _).mp h)⟩
      exact Or.inr ⟨hc', (T ⟨c, hc'⟩).isLt⟩
  antitone_prefix := fun t ht i j hij ↦ by
    have ht' : t ≤ μ.card - ν.card := ht.trans_eq List.length_ofFn
    rw [walkPos_skewSteps hk T ht' i, walkPos_skewSteps hk T ht' j]
    exact Int.ofNat_le.mpr ((subSkewDiagram T t).rowLen_anti i.val j.val hij)

private def walkCell {k : ℕ} (ν : YoungDiagram) (s : List (Fin k)) (u : Fin s.length) : ℕ × ℕ :=
  (s[u.val].val, ν.rowLen s[u.val].val + (s.take u.val).count s[u.val])

private theorem walkCell_mem {k : ℕ} {ν μ : YoungDiagram}
    (w : SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ)) (u : Fin w.steps.length) :
    walkCell ν w.steps u ∈ μ.cells \ ν.cells := by
  have hcnt : (w.steps.take u.val).count w.steps[u.val] + 1 ≤ w.steps.count w.steps[u.val] := by
    have h1 : (w.steps.take (u.val + 1)).count w.steps[u.val] =
        (w.steps.take u.val).count w.steps[u.val] + 1 := by
      rw [take_add_one _ u.isLt, List.count_append]; simp
    exact h1 ▸ count_take_le w.steps (u.val + 1) w.steps[u.val]
  have hend := congrFun w.end_eq w.steps[u.val]; dsimp only [walkPos, rowLenInt] at hend
  have hj_lt : ν.rowLen w.steps[u.val].val + (w.steps.take u.val).count w.steps[u.val] <
      μ.rowLen w.steps[u.val].val := by omega
  exact Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr (mem_iff_lt_rowLen.mpr hj_lt),
    fun h ↦ by have := mem_iff_lt_rowLen.mp ((mem_cells _).mp h); omega⟩

private theorem walkCell_inj {k : ℕ} (ν : YoungDiagram) (s : List (Fin k)) :
    Function.Injective (walkCell ν s) := fun u₁ u₂ h ↦ by
  have hr : s[u₁.val] = s[u₂.val] := Fin.ext (congrArg Prod.fst h)
  have hcnt : (s.take u₁.val).count s[u₁.val] = (s.take u₂.val).count s[u₁.val] := by
    have h2 := congrArg Prod.snd h; dsimp only [walkCell] at h2; rw [← hr] at h2; omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have h1 : (s.take (u₁.val + 1)).count s[u₁.val] = (s.take u₁.val).count s[u₁.val] + 1 := by
      rw [take_add_one _ u₁.isLt, List.count_append]; simp
    have hle : u₁.val + 1 ≤ u₂.val := hlt
    have h2 := count_take_mono s hle s[u₁.val]; omega
  · have h1 : (s.take (u₂.val + 1)).count s[u₁.val] = (s.take u₂.val).count s[u₁.val] + 1 := by
      rw [take_add_one _ u₂.isLt, List.count_append, hr]; simp
    have hle : u₂.val + 1 ≤ u₁.val := hlt
    have h2 := count_take_mono s hle s[u₁.val]; omega

private noncomputable def walkCellEquiv {k : ℕ} {ν μ : YoungDiagram} (hle : ν ≤ μ)
    (hk : μ.colLen 0 ≤ k) (w : SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ)) :
    Fin w.steps.length ≃ ↥(μ.cells \ ν.cells) :=
  Equiv.ofBijective (fun u ↦ ⟨walkCell ν w.steps u, walkCell_mem w u⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun u₁ u₂ h ↦ walkCell_inj ν w.steps (congrArg Subtype.val h), by
        rw [Fintype.card_fin, Fintype.card_coe,
          Finset.card_sdiff_of_subset (cells_subset_iff.mpr hle),
          subdiagWalk_length_eq hle hk w.end_eq]⟩)

private theorem walkCellEquiv_apply {k : ℕ} {ν μ : YoungDiagram} (hle : ν ≤ μ)
    (hk : μ.colLen 0 ≤ k) (w : SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ))
    (u : Fin w.steps.length) :
    (walkCellEquiv hle hk w u).val = walkCell ν w.steps u :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ u)

private noncomputable def walkToSkew {k : ℕ} {ν μ : YoungDiagram} (hle : ν ≤ μ)
    (hk : μ.colLen 0 ≤ k) (w : SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ)) :
    SkewStandardYoungTableau ν μ where
  le := hle
  labeling := (walkCellEquiv hle hk w).symm.trans
    (finCongr (subdiagWalk_length_eq hle hk w.end_eq))
  row_strict' := fun a b hi hj ↦ by
    set u₁ := (walkCellEquiv hle hk w).symm a
    set u₂ := (walkCellEquiv hle hk w).symm b
    have ha : walkCell ν w.steps u₁ = a.val :=
      (walkCellEquiv_apply hle hk w u₁).symm.trans
        (congrArg Subtype.val ((walkCellEquiv hle hk w).apply_symm_apply a))
    have hb : walkCell ν w.steps u₂ = b.val :=
      (walkCellEquiv_apply hle hk w u₂).symm.trans
        (congrArg Subtype.val ((walkCellEquiv hle hk w).apply_symm_apply b))
    have hr : w.steps[u₁.val] = w.steps[u₂.val] :=
      Fin.ext ((congrArg Prod.fst ha).trans (hi.trans (congrArg Prod.fst hb).symm))
    have hcnt : (w.steps.take u₁.val).count w.steps[u₁.val] <
        (w.steps.take u₂.val).count w.steps[u₁.val] := by
      have h2a := congrArg Prod.snd ha; have h2b := congrArg Prod.snd hb
      dsimp only [walkCell] at h2a h2b; rw [← hr] at h2b; omega
    change u₁.val < u₂.val; by_contra hge
    have := count_take_mono w.steps (Nat.not_lt.mp hge) w.steps[u₁.val]; omega
  col_strict' := fun a b hj hi ↦ by
    set u₁ := (walkCellEquiv hle hk w).symm a
    set u₂ := (walkCellEquiv hle hk w).symm b
    have ha : walkCell ν w.steps u₁ = a.val :=
      (walkCellEquiv_apply hle hk w u₁).symm.trans
        (congrArg Subtype.val ((walkCellEquiv hle hk w).apply_symm_apply a))
    have hb : walkCell ν w.steps u₂ = b.val :=
      (walkCellEquiv_apply hle hk w u₂).symm.trans
        (congrArg Subtype.val ((walkCellEquiv hle hk w).apply_symm_apply b))
    change u₁.val < u₂.val; by_contra hge
    have hne : u₁ ≠ u₂ := fun h ↦ by
      have heq : a.val.1 = b.val.1 :=
        congrArg Prod.fst (ha.symm.trans ((congrArg (walkCell ν w.steps) h).trans hb))
      exact hi.ne heq
    have hlt : u₂.val + 1 ≤ u₁.val := by
      have h1 : u₂.val ≤ u₁.val := Nat.not_lt.mp hge
      have h2 : u₂.val ≠ u₁.val := Ne.symm (Fin.val_ne_of_ne hne)
      omega
    have hr_lt : w.steps[u₁.val] < w.steps[u₂.val] := Fin.lt_def.mpr
      ((congrArg Prod.fst ha).trans_lt (hi.trans_eq (congrArg Prod.fst hb).symm))
    have hanti := w.antitone_prefix (u₂.val + 1) u₂.isLt hr_lt.le
    dsimp only [walkPos, rowLenInt] at hanti
    have h1 := count_take_mono w.steps hlt w.steps[u₁.val]
    have h2 : (w.steps.take (u₂.val + 1)).count w.steps[u₂.val] =
        (w.steps.take u₂.val).count w.steps[u₂.val] + 1 := by
      rw [take_add_one _ u₂.isLt, List.count_append]; simp
    have h2a := congrArg Prod.snd ha; have h2b := congrArg Prod.snd hb
    dsimp only [walkCell] at h2a h2b; omega

private theorem walkToSkew_skewToWalk {k : ℕ} {ν μ : YoungDiagram} (hle : ν ≤ μ)
    (hk : μ.colLen 0 ≤ k) (T : SkewStandardYoungTableau ν μ) :
    walkToSkew hle hk (skewToWalk hle hk T) = T := by
  refine SkewStandardYoungTableau.ext fun c ↦ Fin.ext ?_
  change ((walkCellEquiv hle hk (skewToWalk hle hk T)).symm c).val = (T c).val
  have hlen : (skewSteps hk T).length = μ.card - ν.card := List.length_ofFn
  set u : Fin (skewSteps hk T).length := ⟨(T c).val, (T c).isLt.trans_eq hlen.symm⟩
  have hu_val : u.val = (T c).val := rfl
  let r₀ : Fin k := ⟨c.val.1, (lt_colLen_zero_of_mem
    ((mem_cells _).mp (Finset.mem_sdiff.mp c.property).1)).trans_le hk⟩
  have hr : (skewSteps hk T)[u.val] = r₀ := by
    simp only [skewSteps, List.getElem_ofFn, u, r₀]
    exact Fin.ext (congrArg (fun x : ↥(μ.cells \ ν.cells) ↦ x.val.1)
      (T.labeling.symm_apply_apply c))
  have hr_val : ((skewSteps hk T)[u.val]).val = c.val.1 := congrArg Fin.val hr
  have hcnt : ((skewSteps hk T).take u.val).count (skewSteps hk T)[u.val] + ν.rowLen c.val.1 =
      c.val.2 := by
    have hpos := walkPos_skewSteps hk T (T c).isLt.le r₀
    have hpos' : (ν.rowLen c.val.1 : ℤ) + (((skewSteps hk T).take (T c).val).count r₀ : ℤ) =
        ((subSkewDiagram T (T c).val).rowLen c.val.1 : ℤ) := hpos
    have hrow : (subSkewDiagram T (T c).val).rowLen c.val.1 = c.val.2 := by
      apply le_antisymm
      · by_contra hgt
        have hmem := mem_iff_lt_rowLen.mpr (Nat.not_le.mp hgt)
        rw [mem_subSkewDiagram] at hmem
        rcases hmem with hν | ⟨_, hlt⟩
        · exact (Finset.mem_sdiff.mp c.property).2 ((mem_cells _).mpr hν)
        · exact lt_irrefl _ hlt
      · refine le_rowLen_iff_forall_mem.mpr fun j hj ↦ ?_
        rw [mem_subSkewDiagram]
        by_cases hjν : (c.val.1, j) ∈ ν
        · exact Or.inl hjν
        · have hmem : (c.val.1, j) ∈ μ.cells \ ν.cells := Finset.mem_sdiff.mpr
            ⟨(mem_cells _).mpr (μ.up_left_mem le_rfl hj.le
              ((mem_cells _).mp (Finset.mem_sdiff.mp c.property).1)),
             fun h ↦ hjν ((mem_cells _).mp h)⟩
          exact Or.inr ⟨hmem, T.row_strict ⟨_, hmem⟩ c rfl hj⟩
    rw [hrow, ← hu_val, ← hr] at hpos'
    omega
  have hcell : walkCell ν (skewSteps hk T) u = c.val :=
    Prod.ext hr_val (by dsimp only [walkCell]; rw [hr_val]; omega)
  have heq : (walkCellEquiv hle hk (skewToWalk hle hk T)).symm c = u :=
    (Equiv.symm_apply_eq _).mpr
      (Subtype.ext (((walkCellEquiv_apply hle hk (skewToWalk hle hk T) u).trans hcell).symm))
  rw [heq]

private theorem skewToWalk_walkToSkew {k : ℕ} {ν μ : YoungDiagram} (hle : ν ≤ μ)
    (hk : μ.colLen 0 ≤ k) (w : SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ)) :
    skewToWalk hle hk (walkToSkew hle hk w) = w := by
  refine SubdiagWalk.ext ?_
  have hwlen : w.steps.length = μ.card - ν.card := subdiagWalk_length_eq hle hk w.end_eq
  refine List.ext_getElem (by simp [skewToWalk, skewSteps, hwlen]) fun i hi hwi ↦ ?_
  have hi' : i < μ.card - ν.card := hwi.trans_eq hwlen
  set u : Fin w.steps.length := ⟨i, hwi⟩
  let gFn : Fin (μ.card - ν.card) → Fin k := fun v ↦
    ⟨((walkToSkew hle hk w).labeling.symm v).val.1,
      (lt_colLen_zero_of_mem ((mem_cells _).mp
        (Finset.mem_sdiff.mp ((walkToSkew hle hk w).labeling.symm v).property).1)).trans_le hk⟩
  have hget : (skewToWalk hle hk (walkToSkew hle hk w)).steps[i] = gFn ⟨i, hi'⟩ := by
    dsimp only [skewToWalk, skewSteps, gFn]
    exact List.getElem_ofFn hi
  rw [hget]
  have hsymm : (walkToSkew hle hk w).labeling.symm ⟨i, hi'⟩ = walkCellEquiv hle hk w u := by
    dsimp only [walkToSkew, SkewStandardYoungTableau.labeling_apply]
    simp [u]
  refine Fin.ext ?_
  change ((walkToSkew hle hk w).labeling.symm ⟨i, hi'⟩).val.1 = w.steps[u.val].val
  rw [hsymm, walkCellEquiv_apply]
  rfl

/-- **Lattice-walk bijection**: when `ν ≤ μ` and `μ.colLen 0 ≤ k`, standard skew Young tableaux
of shape `μ / ν` correspond bijectively to subdiagonal walks `SubdiagWalk k (rowLenInt k ν)
(rowLenInt k μ)`. -/
noncomputable def skewStandardEquivSubdiagWalk {k : ℕ} {ν μ : YoungDiagram}
    (hle : ν ≤ μ) (hk : μ.colLen 0 ≤ k) :
    SkewStandardYoungTableau ν μ ≃ SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ) where
  toFun := skewToWalk hle hk
  invFun := walkToSkew hle hk
  left_inv := walkToSkew_skewToWalk hle hk
  right_inv := skewToWalk_walkToSkew hle hk

/-- Cardinality form of `YoungDiagram.skewStandardEquivSubdiagWalk`. -/
theorem skewStandardCount_eq_card_subdiagWalk {k : ℕ} {ν μ : YoungDiagram}
    (hle : ν ≤ μ) (hk : μ.colLen 0 ≤ k) :
    ν.skewStandardCount μ = Fintype.card (SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ)) := by
  rw [skewStandardCount_def]
  exact Fintype.card_congr (skewStandardEquivSubdiagWalk hle hk)

end SubdiagWalkBijection

/-! ### Gessel–Zeilberger / André reflection formula -/

section GesselZeilberger

/-- Shifted image `w • ν` in `Fin k → ℤ` appearing in the Gessel–Zeilberger reflection sum:
`(shiftedImage k w ν) r = ν.rowLen (w r) - w r + r`. -/
def shiftedImage (k : ℕ) (w : Equiv.Perm (Fin k)) (ν : YoungDiagram) : Fin k → ℤ :=
  fun r ↦ (ν.rowLen (w r) : ℤ) - (w r : ℤ) + (r : ℤ)

/-- Defining equation for `YoungDiagram.shiftedImage`. -/
theorem shiftedImage_def (k : ℕ) (w : Equiv.Perm (Fin k)) (ν : YoungDiagram) (r : Fin k) :
    shiftedImage k w ν r = (ν.rowLen (w r) : ℤ) - (w r : ℤ) + (r : ℤ) := (rfl)

@[simp]
theorem shiftedImage_one (k : ℕ) (ν : YoungDiagram) :
    shiftedImage k 1 ν = rowLenInt k ν := by
  ext r; simp [shiftedImage, rowLenInt]

/-- The alternating Gessel–Zeilberger walk sum over `Equiv.Perm (Fin k)`. -/
noncomputable def gesselZeilbergerSum (k : ℕ) (ν μ : YoungDiagram) : ℤ :=
  ∑ w : Equiv.Perm (Fin k),
    (Equiv.Perm.sign w : ℤ) * (walkCount k (shiftedImage k w ν) (rowLenInt k μ) : ℤ)

/-- Defining equation for `YoungDiagram.gesselZeilbergerSum`. -/
theorem gesselZeilbergerSum_def (k : ℕ) (ν μ : YoungDiagram) :
    gesselZeilbergerSum k ν μ =
      ∑ w : Equiv.Perm (Fin k),
        (Equiv.Perm.sign w : ℤ) * (walkCount k (shiftedImage k w ν) (rowLenInt k μ) : ℤ) :=
  (rfl)

private def betaVec (k : ℕ) (x : Fin k → ℤ) (r : Fin k) : ℤ :=
  x r + ((k : ℤ) - 1 - (r : ℤ))

private theorem antitone_iff_strictAnti_betaVec {k : ℕ} (x : Fin k → ℤ) :
    Antitone x ↔ StrictAnti (betaVec k x) := by
  refine ⟨fun hx a b hab ↦ ?_, fun hβ a b hab ↦ ?_⟩
  · have := hx hab.le; dsimp only [betaVec]; omega
  · have haux : ∀ d (i : ℕ) (hi : i + d < k),
        x ⟨i + d, hi⟩ ≤ x ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hi⟩ := fun d ↦ by
      induction d with
      | zero => intro i _; exact le_rfl
      | succ d ih =>
        intro i hi
        have hstep := hβ (show (⟨i + d, by omega⟩ : Fin k) < ⟨i + (d + 1), hi⟩ from by
          simp [Fin.lt_def])
        dsimp only [betaVec] at hstep
        have hih := ih i (by omega); omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
    have hbd : a.val + d < k := hd ▸ b.isLt
    have heq1 : (⟨a.val + d, hbd⟩ : Fin k) = b := Fin.ext hd.symm
    have heq2 : (⟨a.val, Nat.lt_of_le_of_lt (Nat.le_add_right a.val d) hbd⟩ : Fin k) = a := rfl
    simpa [heq1, heq2] using haux d a.val hbd

private theorem betaVec_rowLenInt {k : ℕ} (μ : YoungDiagram) (r : Fin k) :
    betaVec k (rowLenInt k μ) r = (μ.betaNumber k r : ℤ) := by
  dsimp only [betaVec, rowLenInt]; rw [betaNumber_def]; have := r.isLt; omega

private theorem betaVec_shiftedImage {k : ℕ} (w : Equiv.Perm (Fin k)) (ν : YoungDiagram)
    (r : Fin k) : betaVec k (shiftedImage k w ν) r = (ν.betaNumber k (w r) : ℤ) := by
  dsimp only [betaVec, shiftedImage]; rw [betaNumber_def]; have := (w r).isLt; omega

private theorem strictMono_id_le_fin {k : ℕ} (f : Fin k → Fin k) (hf : StrictMono f) (i : Fin k) :
    i ≤ f i := by
  have haux : ∀ (n : ℕ) (hn : n < k), n ≤ (f ⟨n, hn⟩).val := fun n ↦ by
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (Nat.lt_of_succ_lt hn)
      have h2 := hf (show (⟨n, by omega⟩ : Fin k) < ⟨n + 1, hn⟩ from by simp [Fin.lt_def])
      change (f ⟨n, _⟩).val < (f ⟨n + 1, hn⟩).val at h2; omega
  exact Fin.le_def.mpr (haux i.val i.isLt)

private theorem perm_exists_inversion {k : ℕ} (w : Equiv.Perm (Fin k)) (hw : w ≠ 1) :
    ∃ a b : Fin k, a < b ∧ w b < w a := by
  by_contra hno; push Not at hno
  have hsm : StrictMono w := fun a b hab ↦
    lt_of_le_of_ne (hno a b hab) (fun heq ↦ hab.ne (w.injective heq))
  have hsm_inv : StrictMono (⇑(w⁻¹)) := fun a b hab ↦ by
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | heq
    · have h := hsm hlt; simp at h; exact not_lt_of_ge h.le hab
    · exact hab.ne ((w⁻¹).injective heq.symm)
  exact hw (Equiv.Perm.ext fun i ↦ le_antisymm
    (by simpa using strictMono_id_le_fin (⇑(w⁻¹)) hsm_inv (w i)) (strictMono_id_le_fin w hsm i))

private theorem discrete_ivt_pos_le {N : ℕ} (g : ℕ → ℤ) (h0 : 0 < g 0) (hN : g N ≤ 0)
    (hstep : ∀ t < N, g t - 1 ≤ g (t + 1) ∧ g (t + 1) ≤ g t + 1) : ∃ t ≤ N, g t = 0 := by
  induction N with
  | zero => exfalso; omega
  | succ N ih =>
    by_cases hNt : g N ≤ 0
    · obtain ⟨t, ht, hgt⟩ := ih hNt (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht))
      exact ⟨t, ht.trans (Nat.le_succ N), hgt⟩
    · have h1 := hstep N (Nat.lt_succ_self N); exact ⟨N + 1, le_rfl, by omega⟩

private theorem discrete_ivt_neg_ge {N : ℕ} (g : ℕ → ℤ) (h0 : g 0 < 0) (hN : 0 ≤ g N)
    (hstep : ∀ t < N, g t - 1 ≤ g (t + 1) ∧ g (t + 1) ≤ g t + 1) : ∃ t ≤ N, g t = 0 := by
  obtain ⟨t, ht, hgt⟩ := discrete_ivt_pos_le (fun t ↦ -g t) (neg_pos.mpr h0)
    (neg_nonpos.mpr hN) (fun t ht ↦ ⟨by have := hstep t ht; omega, by have := hstep t ht; omega⟩)
  exact ⟨t, ht, neg_eq_zero.mp hgt⟩

private abbrev GZConfig (k : ℕ) (ν μ : YoungDiagram) :=
  Σ w : Equiv.Perm (Fin k), UnconstrainedWalk k (shiftedImage k w ν) (rowLenInt k μ)

private def gzPos {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ) (t : ℕ) : Fin k → ℤ :=
  walkPos (shiftedImage k c.1 ν) (c.2.steps.take t)

private def gzBeta {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ) (t : ℕ) : Fin k → ℤ :=
  betaVec k (gzPos c t)

private def GZIsGood {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ) : Prop :=
  c.1 = 1 ∧ ∀ t ≤ c.2.steps.length, Antitone (gzPos c t)

private theorem gzBeta_zero {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ) (r : Fin k) :
    gzBeta c 0 r = (ν.betaNumber k (c.1 r) : ℤ) := by
  dsimp only [gzBeta, gzPos]; rw [List.take_zero, walkPos_nil, betaVec_shiftedImage]

private theorem gzBeta_step {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ) {t : ℕ}
    (ht : t < c.2.steps.length) (r : Fin k) :
    gzBeta c (t + 1) r = gzBeta c t r + if c.2.steps[t] = r then 1 else 0 := by
  dsimp only [gzBeta, betaVec, gzPos, walkPos]
  rw [take_add_one _ ht, List.count_append]; simp only [List.count_singleton, beq_iff_eq]
  split_ifs <;> omega

private theorem gzBeta_not_good_iff_collision {k : ℕ} {ν μ : YoungDiagram}
    (c : GZConfig k ν μ) :
    ¬ GZIsGood c ↔ ∃ t ≤ c.2.steps.length, ∃ a b : Fin k, a < b ∧ gzBeta c t a = gzBeta c t b := by
  constructor
  · intro hnot
    have hstep : ∀ a b : Fin k, ∀ t < c.2.steps.length,
        (gzBeta c t a - gzBeta c t b) - 1 ≤ gzBeta c (t + 1) a - gzBeta c (t + 1) b ∧
        gzBeta c (t + 1) a - gzBeta c (t + 1) b ≤ (gzBeta c t a - gzBeta c t b) + 1 := by
      intro a b t ht; rw [gzBeta_step c ht a, gzBeta_step c ht b]; split_ifs <;> omega
    by_cases hw : c.1 = 1
    · have hex : ∃ t ≤ c.2.steps.length, ¬ Antitone (gzPos c t) := by
        by_contra hall; push Not at hall; exact hnot ⟨hw, hall⟩
      obtain ⟨t₀, ht₀, hna⟩ := hex
      rw [antitone_iff_strictAnti_betaVec] at hna
      change ¬ StrictAnti (gzBeta c t₀) at hna
      have hbad : ∃ a b : Fin k, a < b ∧ gzBeta c t₀ a ≤ gzBeta c t₀ b := by
        by_contra hok; push Not at hok; exact hna hok
      obtain ⟨a, b, hab, hle⟩ := hbad
      have h0 : 0 < gzBeta c 0 a - gzBeta c 0 b := by
        rw [gzBeta_zero, gzBeta_zero, hw]
        have hlt : ν.betaNumber k b < ν.betaNumber k a := ν.strictAnti_betaNumber k hab
        simp only [Equiv.Perm.coe_one, id_eq]; omega
      obtain ⟨t, ht, hEq⟩ := discrete_ivt_pos_le (fun t ↦ gzBeta c t a - gzBeta c t b)
        h0 (sub_nonpos.mpr hle) (fun t ht ↦ hstep a b t (ht.trans_le ht₀))
      exact ⟨t, ht.trans ht₀, a, b, hab, sub_eq_zero.mp hEq⟩
    · obtain ⟨a, b, hab, hinv⟩ := perm_exists_inversion c.1 hw
      have h0 : gzBeta c 0 a - gzBeta c 0 b < 0 := by
        rw [gzBeta_zero, gzBeta_zero]
        have hlt : ν.betaNumber k (c.1 a) < ν.betaNumber k (c.1 b) :=
          ν.strictAnti_betaNumber k hinv
        omega
      have hL : 0 ≤ gzBeta c c.2.steps.length a - gzBeta c c.2.steps.length b := by
        dsimp only [gzBeta, gzPos]
        rw [List.take_length, c.2.end_eq, betaVec_rowLenInt, betaVec_rowLenInt]
        have hlt : μ.betaNumber k b < μ.betaNumber k a := μ.strictAnti_betaNumber k hab
        omega
      obtain ⟨t, ht, hEq⟩ := discrete_ivt_neg_ge (fun t ↦ gzBeta c t a - gzBeta c t b)
        h0 hL (fun t ht ↦ hstep a b t ht)
      exact ⟨t, ht, a, b, hab, sub_eq_zero.mp hEq⟩
  · rintro ⟨t, ht, a, b, hab, hEq⟩ ⟨_, hanti⟩
    have hsa := (antitone_iff_strictAnti_betaVec (gzPos c t)).mp (hanti t ht)
    exact (hsa hab).ne' hEq

private noncomputable def gzFirstTime {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ)
    (hc : ¬ GZIsGood c) : ℕ :=
  let S := (Finset.range (c.2.steps.length + 1)).filter
    fun t ↦ ∃ a b : Fin k, a < b ∧ gzBeta c t a = gzBeta c t b
  S.min' (by
    obtain ⟨t, ht, a, b, hab, hEq⟩ := (gzBeta_not_good_iff_collision c).mp hc
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), a, b, hab, hEq⟩⟩)

private theorem gzFirstTime_spec {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ)
    (hc : ¬ GZIsGood c) :
    gzFirstTime c hc ≤ c.2.steps.length ∧
      (∃ a b : Fin k, a < b ∧ gzBeta c (gzFirstTime c hc) a = gzBeta c (gzFirstTime c hc) b) ∧
      ∀ t < gzFirstTime c hc, ∀ a b : Fin k, a < b → gzBeta c t a ≠ gzBeta c t b := by
  classical
  set S := (Finset.range (c.2.steps.length + 1)).filter
    fun t ↦ ∃ a b : Fin k, a < b ∧ gzBeta c t a = gzBeta c t b
  have hne : S.Nonempty := by
    obtain ⟨t, ht, a, b, hab, hEq⟩ := (gzBeta_not_good_iff_collision c).mp hc
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), a, b, hab, hEq⟩⟩
  have hmem : gzFirstTime c hc ∈ S := Finset.min'_mem S hne
  obtain ⟨ht, hex⟩ := Finset.mem_filter.mp hmem
  refine ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp ht), hex, fun t hlt a b hab hEq ↦ ?_⟩
  have hmin : gzFirstTime c hc ≤ t := Finset.min'_le S t (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)).trans'
      hlt.le)), a, b, hab, hEq⟩)
  omega

private noncomputable def gzFirstPair {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ)
    (hc : ¬ GZIsGood c) : Fin k × Fin k :=
  let t₀ := gzFirstTime c hc
  let P : Finset (Fin k ×ₗ Fin k) := (Finset.univ : Finset (Fin k ×ₗ Fin k)).filter
    fun p ↦ (ofLex p).1 < (ofLex p).2 ∧ gzBeta c t₀ (ofLex p).1 = gzBeta c t₀ (ofLex p).2
  have hne : P.Nonempty := by
    obtain ⟨a, b, hab, hEq⟩ := (gzFirstTime_spec c hc).2.1
    exact ⟨toLex (a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hEq⟩⟩
  ofLex (P.min' hne)

private theorem gzFirstPair_spec {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ)
    (hc : ¬ GZIsGood c) :
    (gzFirstPair c hc).1 < (gzFirstPair c hc).2 ∧
      gzBeta c (gzFirstTime c hc) (gzFirstPair c hc).1 =
        gzBeta c (gzFirstTime c hc) (gzFirstPair c hc).2 ∧
      ∀ a b : Fin k, a < b → gzBeta c (gzFirstTime c hc) a = gzBeta c (gzFirstTime c hc) b →
        toLex (gzFirstPair c hc) ≤ toLex (a, b) := by
  classical
  set t₀ := gzFirstTime c hc
  set P : Finset (Fin k ×ₗ Fin k) := (Finset.univ : Finset (Fin k ×ₗ Fin k)).filter
    fun p ↦ (ofLex p).1 < (ofLex p).2 ∧ gzBeta c t₀ (ofLex p).1 = gzBeta c t₀ (ofLex p).2
  have hne : P.Nonempty := by
    obtain ⟨a, b, hab, hEq⟩ := (gzFirstTime_spec c hc).2.1
    exact ⟨toLex (a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hEq⟩⟩
  obtain ⟨-, hab, hEq⟩ := Finset.mem_filter.mp (Finset.min'_mem P hne)
  exact ⟨hab, hEq, fun a b hab' hEq' ↦
    Finset.min'_le P (toLex (a, b)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab', hEq'⟩)⟩

private theorem count_map_swap {k : ℕ} (s : List (Fin k)) (a b r : Fin k) :
    (s.map (Equiv.swap a b)).count r = s.count (Equiv.swap a b r) := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    have heq : (Equiv.swap a b x == r) = (x == Equiv.swap a b r) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun h ↦ by simpa using congrArg (Equiv.swap a b) h,
        fun h ↦ by simpa using congrArg (Equiv.swap a b) h⟩
    rw [heq]

private theorem betaVec_swap_prefix {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ)
    (t₀ : ℕ) (ht₀ : t₀ ≤ c.2.steps.length) (a b : Fin k) {t : ℕ} (ht : t ≤ t₀) (r : Fin k) :
    betaVec k (walkPos (shiftedImage k (c.1 * Equiv.swap a b) ν)
      (((c.2.steps.take t₀).map (Equiv.swap a b) ++ c.2.steps.drop t₀).take t)) r =
      gzBeta c t (Equiv.swap a b r) := by
  set σ := Equiv.swap a b
  have hlen : ((c.2.steps.take t₀).map σ).length = t₀ := by simp [ht₀]
  have htake : ((c.2.steps.take t₀).map σ ++ c.2.steps.drop t₀).take t =
      (c.2.steps.take t).map σ := by
    rw [List.take_append_of_le_length (ht.trans_eq hlen.symm), ← List.map_take,
      List.take_take, Nat.min_eq_left ht]
  rw [htake]
  have h0 : shiftedImage k (c.1 * σ) ν r + ((k : ℤ) - 1 - (r : ℤ)) =
      (ν.betaNumber k (c.1 (σ r)) : ℤ) := by
    have := betaVec_shiftedImage (c.1 * σ) ν r
    dsimp only [betaVec] at this
    rwa [Equiv.Perm.mul_apply] at this
  have h1 : shiftedImage k c.1 ν (σ r) + ((k : ℤ) - 1 - (σ r : ℤ)) =
      (ν.betaNumber k (c.1 (σ r)) : ℤ) := betaVec_shiftedImage c.1 ν (σ r)
  have hcnt : ((c.2.steps.take t).map (⇑σ)).count r = (c.2.steps.take t).count (σ r) :=
    count_map_swap (c.2.steps.take t) a b r
  dsimp only [gzBeta, gzPos, betaVec, walkPos]
  rw [hcnt]
  linarith

private noncomputable def gzReflect {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ)
    (hc : ¬ GZIsGood c) : GZConfig k ν μ :=
  let t₀ := gzFirstTime c hc
  let p := gzFirstPair c hc
  let σ := Equiv.swap p.1 p.2
  let steps' := (c.2.steps.take t₀).map σ ++ c.2.steps.drop t₀
  have ht₀ : t₀ ≤ c.2.steps.length := (gzFirstTime_spec c hc).1
  have hpos_t0 : walkPos (shiftedImage k (c.1 * σ) ν) (steps'.take t₀) = gzPos c t₀ := by
    ext r
    have h := betaVec_swap_prefix c t₀ ht₀ p.1 p.2 le_rfl r
    have hp := (gzFirstPair_spec c hc).2.1
    have hswap : gzBeta c t₀ (σ r) = gzBeta c t₀ r := by
      dsimp only [σ, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hp]
      · rw [h2, hp]
      · rfl
    change betaVec k (walkPos (shiftedImage k (c.1 * σ) ν) (steps'.take t₀)) r =
      gzBeta c t₀ (σ r) at h
    rw [hswap] at h; dsimp only [gzBeta, betaVec] at h; omega
  have hend : walkPos (shiftedImage k (c.1 * σ) ν) steps' = rowLenInt k μ := by
    have hlen : ((c.2.steps.take t₀).map σ).length = t₀ := by simp [ht₀]
    have hsplit : steps' = steps'.take t₀ ++ c.2.steps.drop t₀ := by
      dsimp only [steps']
      rw [List.take_append_of_le_length hlen.symm.le, List.take_of_length_le hlen.le]
    rw [hsplit, walkPos_append, hpos_t0]
    dsimp only [gzPos]
    rw [← walkPos_append, List.take_append_drop, c.2.end_eq]
  ⟨c.1 * σ, ⟨steps', hend⟩⟩

private theorem gzReflect_spec {k : ℕ} {ν μ : YoungDiagram} (c : GZConfig k ν μ)
    (hc : ¬ GZIsGood c) :
    (∃ hc' : ¬ GZIsGood (gzReflect c hc), gzReflect (gzReflect c hc) hc' = c) ∧
      (Equiv.Perm.sign (gzReflect c hc).1 : ℤ) = - (Equiv.Perm.sign c.1 : ℤ) := by
  classical
  set t₀ := gzFirstTime c hc
  set p := gzFirstPair c hc
  set σ := Equiv.swap p.1 p.2
  set c' := gzReflect c hc
  have ht₀ : t₀ ≤ c.2.steps.length := (gzFirstTime_spec c hc).1
  have hlen_c' : c'.2.steps.length = c.2.steps.length := by
    dsimp only [c', gzReflect]
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop]
    omega
  have hβ_le : ∀ t ≤ t₀, ∀ r : Fin k, gzBeta c' t r = gzBeta c t (σ r) :=
    fun t ht r ↦ betaVec_swap_prefix c t₀ ht₀ p.1 p.2 ht r
  have hβ_t0 : ∀ r : Fin k, gzBeta c' t₀ r = gzBeta c t₀ r := fun r ↦ by
    rw [hβ_le t₀ le_rfl r]
    have hp := (gzFirstPair_spec c hc).2.1
    dsimp only [σ, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hp]
    · rw [h2, hp]
    · rfl
  have hc' : ¬ GZIsGood c' := (gzBeta_not_good_iff_collision c').mpr
    ⟨t₀, ht₀.trans_eq hlen_c'.symm, p.1, p.2, (gzFirstPair_spec c hc).1,
      by rw [hβ_t0 p.1, hβ_t0 p.2]; exact (gzFirstPair_spec c hc).2.1⟩
  have ht_eq : gzFirstTime c' hc' = t₀ := by
    apply le_antisymm
    · refine Finset.min'_le _ t₀ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (ht₀.trans_eq hlen_c'.symm)), p.1, p.2, (gzFirstPair_spec c hc).1,
        by rw [hβ_t0 p.1, hβ_t0 p.2]; exact (gzFirstPair_spec c hc).2.1⟩)
    · by_contra hlt
      have hlt' : gzFirstTime c' hc' < t₀ := Nat.not_le.mp hlt
      obtain ⟨a, b, hab, hEq⟩ := (gzFirstTime_spec c' hc').2.1
      rw [hβ_le _ hlt'.le a, hβ_le _ hlt'.le b] at hEq
      rcases lt_or_gt_of_ne (fun h ↦ hab.ne (σ.injective h)) with h1 | h1
      · exact (gzFirstTime_spec c hc).2.2 _ hlt' (σ a) (σ b) h1 hEq
      · exact (gzFirstTime_spec c hc).2.2 _ hlt' (σ b) (σ a) h1 hEq.symm
  have hp_eq : gzFirstPair c' hc' = p := by
    have h1 : toLex (gzFirstPair c' hc') ≤ toLex p :=
      (gzFirstPair_spec c' hc').2.2 p.1 p.2 (gzFirstPair_spec c hc).1
        (by rw [ht_eq, hβ_t0 p.1, hβ_t0 p.2]; exact (gzFirstPair_spec c hc).2.1)
    have h2 : toLex p ≤ toLex (gzFirstPair c' hc') := by
      obtain ⟨hsp1, hsp2, -⟩ := gzFirstPair_spec c' hc'
      rw [ht_eq, hβ_t0, hβ_t0] at hsp2
      exact (gzFirstPair_spec c hc).2.2 _ _ hsp1 hsp2
    exact congrArg ofLex (le_antisymm h1 h2)
  have hw : (gzReflect c' hc').1 = c.1 := by
    change c'.1 * Equiv.swap (gzFirstPair c' hc').1 (gzFirstPair c' hc').2 = c.1
    have hc1 : c'.1 = c.1 * σ := rfl
    rw [hc1, hp_eq]
    change c.1 * σ * σ = c.1
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hstep_eq : (gzReflect c' hc').2.steps = c.2.steps := by
    change ((c'.2.steps.take (gzFirstTime c' hc')).map
        (Equiv.swap (gzFirstPair c' hc').1 (gzFirstPair c' hc').2) ++
      c'.2.steps.drop (gzFirstTime c' hc')) = c.2.steps
    have hc2 : c'.2.steps = (c.2.steps.take t₀).map σ ++ c.2.steps.drop t₀ := rfl
    rw [ht_eq, hp_eq, hc2]
    change (((c.2.steps.take t₀).map σ ++ c.2.steps.drop t₀).take t₀).map σ ++
      ((c.2.steps.take t₀).map σ ++ c.2.steps.drop t₀).drop t₀ = c.2.steps
    have hlen : ((c.2.steps.take t₀).map σ).length = t₀ := by simp [ht₀]
    rw [List.take_append_of_le_length hlen.symm.le, List.take_of_length_le hlen.le,
      List.drop_append_of_le_length hlen.symm.le, List.drop_of_length_le hlen.le,
      List.nil_append, List.map_map]
    have hid : (σ ∘ σ) = id := funext fun x ↦ Equiv.swap_apply_self _ _ _
    rw [hid, List.map_id, List.take_append_drop]
  refine ⟨⟨hc', ?_⟩, ?_⟩
  · rcases c with ⟨w, s⟩
    set r := gzReflect c' hc'
    rcases r with ⟨w', s'⟩
    dsimp only at hw hstep_eq
    subst hw
    congr 1
    exact UnconstrainedWalk.ext hstep_eq
  · dsimp only [c', gzReflect]
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (gzFirstPair_spec c hc).1.ne]; simp

/-- **Gessel–Zeilberger / André reflection formula** (row-bounded form): whenever
`ν.colLen 0 ≤ k` and `μ.colLen 0 ≤ k`, `ν.skewStandardCount μ` equals the alternating
signed sum `gesselZeilbergerSum k ν μ` over `Equiv.Perm (Fin k)`. -/
theorem skewStandardCount_eq_gesselZeilbergerSum_of_colLen_le {k : ℕ} {ν μ : YoungDiagram}
    (hνk : ν.colLen 0 ≤ k) (hμk : μ.colLen 0 ≤ k) :
    (ν.skewStandardCount μ : ℤ) = gesselZeilbergerSum k ν μ := by
  classical
  let f : GZConfig k ν μ → ℤ := fun c ↦ (Equiv.Perm.sign c.1 : ℤ)
  have hsum_all : ∑ c : GZConfig k ν μ, f c = gesselZeilbergerSum k ν μ := by
    rw [gesselZeilbergerSum_def, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [f, walkCount_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hbad_zero : ∑ c ∈ Finset.univ.filter (fun c : GZConfig k ν μ ↦ ¬ GZIsGood c), f c = 0 := by
    let S := Finset.univ.filter (fun c : GZConfig k ν μ ↦ ¬ GZIsGood c)
    let invMap : GZConfig k ν μ → GZConfig k ν μ := fun c ↦
      if hc : ¬ GZIsGood c then gzReflect c hc else c
    have hinv_inv : ∀ c ∈ S, invMap (invMap c) = c := fun c hc ↦ by
      have hc' : ¬ GZIsGood c := (Finset.mem_filter.mp hc).2
      have hspec := gzReflect_spec c hc'
      have h1 : invMap c = gzReflect c hc' := by simp [invMap, hc']
      have h2 : invMap (gzReflect c hc') = gzReflect (gzReflect c hc') hspec.1.choose := by
        simp [invMap, hspec.1.choose]
      rw [h1, h2, hspec.1.choose_spec]
    have hinv_mem : ∀ c ∈ S, invMap c ∈ S := fun c hc ↦ by
      have hc' : ¬ GZIsGood c := (Finset.mem_filter.mp hc).2
      have h1 : invMap c = gzReflect c hc' := by simp [invMap, hc']
      rw [h1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (gzReflect_spec c hc').1.choose⟩
    have hinv_neg : ∀ c ∈ S, f (invMap c) = - f c := fun c hc ↦ by
      have hc' : ¬ GZIsGood c := (Finset.mem_filter.mp hc).2
      have h1 : invMap c = gzReflect c hc' := by simp [invMap, hc']
      rw [h1]; exact (gzReflect_spec c hc').2
    have hbij : ∑ c ∈ S, f (invMap c) = ∑ c ∈ S, f c :=
      Finset.sum_bij (fun c _ ↦ invMap c) hinv_mem (fun a ha b hb hab ↦ by
        rw [← hinv_inv a ha, ← hinv_inv b hb, hab])
        (fun b hb ↦ ⟨invMap b, hinv_mem b hb, hinv_inv b hb⟩) (fun _ _ ↦ rfl)
    have hneg : ∑ c ∈ S, f (invMap c) = - ∑ c ∈ S, f c := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hinv_neg
    linarith
  have hsplit : ∑ c : GZConfig k ν μ, f c =
      ∑ c ∈ Finset.univ.filter (fun c : GZConfig k ν μ ↦ GZIsGood c), f c := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ GZIsGood f, hbad_zero, add_zero]
  have hgood_eq : ∑ c ∈ Finset.univ.filter (fun c : GZConfig k ν μ ↦ GZIsGood c), f c =
      (Fintype.card (SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ)) : ℤ) := by
    have h1 : ∀ c ∈ Finset.univ.filter (fun c : GZConfig k ν μ ↦ GZIsGood c), f c = 1 :=
      fun c hc ↦ by simp [f, (Finset.mem_filter.mp hc).2.1]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype (fun c : GZConfig k ν μ ↦ GZIsGood c)]
    congr 1
    exact Fintype.card_congr
      { toFun := fun ⟨⟨w, s⟩, ⟨hw, ha⟩⟩ ↦
          ⟨s.steps, by rw [← shiftedImage_one k ν, ← hw]; exact s.end_eq,
            fun t ht ↦ by rw [← shiftedImage_one k ν, ← hw]; exact ha t ht⟩
        invFun := fun s ↦ ⟨⟨1, ⟨s.steps, by rw [shiftedImage_one]; exact s.end_eq⟩⟩,
          ⟨rfl, fun t ht ↦ by simpa [gzPos, shiftedImage_one] using s.antitone_prefix t ht⟩⟩
        left_inv := fun ⟨⟨w, s⟩, hgood⟩ ↦ Subtype.ext <| by
          rcases hgood with ⟨hw, -⟩
          dsimp only at hw
          subst hw
          exact Sigma.ext rfl (heq_of_eq (UnconstrainedWalk.ext rfl))
        right_inv := fun _ ↦ SubdiagWalk.ext rfl }
  rw [← hsum_all, hsplit, hgood_eq]
  by_cases hle : ν ≤ μ
  · rw [skewStandardCount_eq_card_subdiagWalk hle hμk]
  · rw [skewStandardCount_of_not_le hle]
    have : IsEmpty (SubdiagWalk k (rowLenInt k ν) (rowLenInt k μ)) := ⟨fun w ↦ by
      apply hle; intro c hc
      have hrc : c.1 < k := (lt_colLen_zero_of_mem hc).trans_le hνk
      have hc_le : c.2 < ν.rowLen c.1 := mem_iff_lt_rowLen.mp hc
      have hend := congrFun w.end_eq ⟨c.1, hrc⟩; dsimp only [walkPos, rowLenInt] at hend
      exact mem_iff_lt_rowLen.mpr (by omega)⟩
    simp [Fintype.card_eq_zero]

/-- **Gessel–Zeilberger / André reflection formula** under containment `ν ≤ μ` and
`μ.colLen 0 ≤ k`. -/
theorem skewStandardCount_eq_gesselZeilbergerSum {k : ℕ} {ν μ : YoungDiagram}
    (hle : ν ≤ μ) (hk : μ.colLen 0 ≤ k) :
    (ν.skewStandardCount μ : ℤ) = gesselZeilbergerSum k ν μ :=
  skewStandardCount_eq_gesselZeilbergerSum_of_colLen_le ((colLen_le_of_le hle 0).trans hk) hk

end GesselZeilberger

/-! ### Frobenius–Gessel–Zeilberger falling-factorial determinant and rational ratio -/

section FrobeniusDeterminant

private theorem sum_betaNumber_sub_of_colLen_le {k : ℕ} {ν μ : YoungDiagram}
    (hνk : ν.colLen 0 ≤ k) (hμk : μ.colLen 0 ≤ k) (w : Equiv.Perm (Fin k))
    (h : ∀ r : Fin k, ν.betaNumber k (w r) ≤ μ.betaNumber k r) :
    ∑ r : Fin k, (μ.betaNumber k r - ν.betaNumber k (w r)) = μ.card - ν.card := by
  have h1 : ∑ r : Fin k, (μ.betaNumber k r - ν.betaNumber k (w r)) +
      ∑ r : Fin k, ν.betaNumber k (w r) = ∑ r : Fin k, μ.betaNumber k r := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (h r)
  have hw : ∑ r : Fin k, ν.betaNumber k (w r) = ∑ r : Fin k, ν.betaNumber k r :=
    Equiv.sum_comp w (fun r : Fin k ↦ ν.betaNumber k r)
  rw [hw, ν.sum_betaNumber hνk, μ.sum_betaNumber hμk] at h1; omega

/-- Unconditional beta-number falling-factorial conversion for each term `walkCount` in the
Gessel–Zeilberger sum. -/
theorem walkCount_shiftedImage_mul_prod_factorial_betaNumber {k : ℕ} {ν μ : YoungDiagram}
    (hνk : ν.colLen 0 ≤ k) (hμk : μ.colLen 0 ≤ k) (w : Equiv.Perm (Fin k)) :
    walkCount k (shiftedImage k w ν) (rowLenInt k μ) * ∏ r : Fin k, (μ.betaNumber k r)! =
      (μ.card - ν.card)! *
        ∏ r : Fin k, (μ.betaNumber k r).descFactorial (ν.betaNumber k (w r)) := by
  have hdiff : ∀ r : Fin k, rowLenInt k μ r - shiftedImage k w ν r =
      (μ.betaNumber k r : ℤ) - (ν.betaNumber k (w r) : ℤ) := fun r ↦ by
    have h1 := r.isLt; have h2 := (w r).isLt
    simp only [rowLenInt_def, shiftedImage_def, betaNumber_def]; omega
  by_cases hle : ∀ r : Fin k, ν.betaNumber k (w r) ≤ μ.betaNumber k r
  · have hwalk : ∀ r : Fin k, shiftedImage k w ν r ≤ rowLenInt k μ r := fun r ↦ by
      have := hle r; have := hdiff r; omega
    have htonat : ∀ r : Fin k, (rowLenInt k μ r - shiftedImage k w ν r).toNat =
        μ.betaNumber k r - ν.betaNumber k (w r) := fun r ↦ by
      have := hle r; have := hdiff r; omega
    have hsplit : ∏ r : Fin k, (μ.betaNumber k r)! =
        (∏ r : Fin k, (μ.betaNumber k r).descFactorial (ν.betaNumber k (w r))) *
          ∏ r : Fin k, (μ.betaNumber k r - ν.betaNumber k (w r))! := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hd := Nat.descFactorial_mul_descFactorial (n := μ.betaNumber k r) (hle r)
      rw [Nat.descFactorial_self, Nat.descFactorial_self, mul_comm] at hd
      exact hd.symm
    have hpm := prod_factorial_mul_walkCount hwalk
    simp_rw [htonat] at hpm; rw [sum_betaNumber_sub_of_colLen_le hνk hμk w hle] at hpm
    calc walkCount k (shiftedImage k w ν) (rowLenInt k μ) * ∏ r : Fin k, (μ.betaNumber k r)!
        = ((∏ r : Fin k, (μ.betaNumber k r - ν.betaNumber k (w r))!) *
            walkCount k (shiftedImage k w ν) (rowLenInt k μ)) *
            ∏ r : Fin k, (μ.betaNumber k r).descFactorial (ν.betaNumber k (w r)) := by
          rw [hsplit]; ring
      _ = (μ.card - ν.card)! *
            ∏ r : Fin k, (μ.betaNumber k r).descFactorial (ν.betaNumber k (w r)) := by rw [hpm]
  · push Not at hle; obtain ⟨r₀, hr₀⟩ := hle
    have hlt : rowLenInt k μ r₀ < shiftedImage k w ν r₀ := by have := hdiff r₀; omega
    rw [walkCount_eq_zero_of_lt ⟨r₀, hlt⟩, zero_mul,
      Finset.prod_eq_zero (Finset.mem_univ r₀) (Nat.descFactorial_of_lt hr₀), mul_zero]

/-- **Polynomial Frobenius–Gessel–Zeilberger identity**: multiplying `skewStandardCount` by the
product of factorials of the outer beta-numbers yields the alternating sum of falling-factorial
products over `Equiv.Perm (Fin k)`. -/
theorem skewStandardCount_mul_prod_factorial_betaNumber {k : ℕ} {ν μ : YoungDiagram}
    (hνk : ν.colLen 0 ≤ k) (hμk : μ.colLen 0 ≤ k) :
    (ν.skewStandardCount μ : ℤ) * (∏ r : Fin k, ((μ.betaNumber k r)! : ℤ)) =
      ((μ.card - ν.card)! : ℤ) * ∑ w : Equiv.Perm (Fin k),
        (Equiv.Perm.sign w : ℤ) *
          ∏ r : Fin k, ((μ.betaNumber k r).descFactorial (ν.betaNumber k (w r)) : ℤ) := by
  rw [skewStandardCount_eq_gesselZeilbergerSum_of_colLen_le hνk hμk, gesselZeilbergerSum_def,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcast := congrArg (Nat.cast : ℕ → ℤ)
    (walkCount_shiftedImage_mul_prod_factorial_betaNumber hνk hμk w)
  push_cast at hcast
  calc (Equiv.Perm.sign w : ℤ) * (walkCount k (shiftedImage k w ν) (rowLenInt k μ) : ℤ) *
        ∏ r : Fin k, ((μ.betaNumber k r)! : ℤ)
      = (Equiv.Perm.sign w : ℤ) * ((walkCount k (shiftedImage k w ν) (rowLenInt k μ) : ℤ) *
          ∏ r : Fin k, ((μ.betaNumber k r)! : ℤ)) := mul_assoc _ _ _
    _ = ((μ.card - ν.card)! : ℤ) * ((Equiv.Perm.sign w : ℤ) *
          ∏ r : Fin k, ((μ.betaNumber k r).descFactorial (ν.betaNumber k (w r)) : ℤ)) := by
        rw [hcast]; ring

/-- Determinant form of `YoungDiagram.skewStandardCount_mul_prod_factorial_betaNumber`. -/
theorem skewStandardCount_mul_prod_factorial_betaNumber_eq_det {k : ℕ} {ν μ : YoungDiagram}
    (hνk : ν.colLen 0 ≤ k) (hμk : μ.colLen 0 ≤ k) :
    (ν.skewStandardCount μ : ℤ) * (∏ r : Fin k, ((μ.betaNumber k r)! : ℤ)) =
      ((μ.card - ν.card)! : ℤ) *
        (Matrix.of fun i j : Fin k ↦
          ((μ.betaNumber k i).descFactorial (ν.betaNumber k j) : ℤ)).det := by
  rw [skewStandardCount_mul_prod_factorial_betaNumber hνk hμk, ← Matrix.det_transpose,
    Matrix.det_apply']
  refine congrArg (((μ.card - ν.card)! : ℤ) * ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
  simp [Matrix.transpose_apply, Matrix.of_apply]

/-- Polynomial skew-to-straight determinant identity over `ℤ` eliminating beta-number factorials
via `TauCeti.standardCount_mul_prod_factorial_betaNumber`. -/
theorem skewStandardCount_mul_prod_betaNumber_sub {k : ℕ} {ν μ : YoungDiagram}
    (hνk : ν.colLen 0 ≤ k) (hμk : μ.colLen 0 ≤ k) :
    (ν.skewStandardCount μ : ℤ) * (μ.card ! : ℤ) *
        (∏ i ∈ Finset.range k, ∏ j ∈ Finset.Ico (i + 1) k,
          ((μ.betaNumber k i : ℤ) - (μ.betaNumber k j : ℤ))) =
      (standardCount μ : ℤ) * ((μ.card - ν.card)! : ℤ) *
        (Matrix.of fun i j : Fin k ↦
          ((μ.betaNumber k i).descFactorial (ν.betaNumber k j) : ℤ)).det := by
  have hfrob := congrArg (Nat.cast : ℕ → ℤ)
    (TauCeti.standardCount_mul_prod_factorial_betaNumber μ hμk)
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ (μ.betaNumber k i)!) k, Nat.cast_mul,
    Nat.cast_prod, Nat.cast_mul, cast_prod_betaNumber_sub] at hfrob
  have hgz := skewStandardCount_mul_prod_factorial_betaNumber_eq_det hνk hμk
  have hne : (∏ r : Fin k, ((μ.betaNumber k r)! : ℤ)) ≠ 0 :=
    (Finset.prod_pos fun r _ ↦ Int.natCast_pos.mpr (Nat.factorial_pos _)).ne'
  refine mul_right_cancel₀ hne ?_
  calc (ν.skewStandardCount μ : ℤ) * (μ.card ! : ℤ) *
        (∏ i ∈ Finset.range k, ∏ j ∈ Finset.Ico (i + 1) k,
          ((μ.betaNumber k i : ℤ) - (μ.betaNumber k j : ℤ))) *
        ∏ r : Fin k, ((μ.betaNumber k r)! : ℤ)
      = ((ν.skewStandardCount μ : ℤ) * ∏ r : Fin k, ((μ.betaNumber k r)! : ℤ)) *
          ((μ.card ! : ℤ) * ∏ i ∈ Finset.range k, ∏ j ∈ Finset.Ico (i + 1) k,
            ((μ.betaNumber k i : ℤ) - (μ.betaNumber k j : ℤ))) := by ring
    _ = (((μ.card - ν.card)! : ℤ) * (Matrix.of fun i j : Fin k ↦
            ((μ.betaNumber k i).descFactorial (ν.betaNumber k j) : ℤ)).det) *
          ((standardCount μ : ℤ) * ∏ r : Fin k, ((μ.betaNumber k r)! : ℤ)) := by
        rw [hgz, ← hfrob]
    _ = _ := by ring

/-- **Rational skew-to-straight ratio formula** over any characteristic-zero field `K`. -/
theorem skewStandardCount_div_standardCount_eq {K : Type*} [Field K] [CharZero K]
    {k : ℕ} {ν μ : YoungDiagram} (hνk : ν.colLen 0 ≤ k) (hμk : μ.colLen 0 ≤ k) :
    (ν.skewStandardCount μ : K) / (standardCount μ : K) =
      (((μ.card - ν.card)! : K) / (μ.card ! : K)) *
        ((((Matrix.of fun i j : Fin k ↦
          ((μ.betaNumber k i).descFactorial (ν.betaNumber k j) : ℤ)).det : ℤ) : K) /
        ∏ i ∈ Finset.range k, ∏ j ∈ Finset.Ico (i + 1) k,
          ((μ.betaNumber k i : K) - (μ.betaNumber k j : K))) := by
  have hs : (standardCount μ : K) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.standardCount_ne_zero μ)
  have hf : (μ.card ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hv : (∏ i ∈ Finset.range k, ∏ j ∈ Finset.Ico (i + 1) k,
      ((μ.betaNumber k i : K) - (μ.betaNumber k j : K))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    obtain ⟨hij, hjk⟩ := Finset.mem_Ico.mp hj
    exact sub_ne_zero.mpr (Nat.cast_injective.ne
      (μ.betaNumber_lt_betaNumber (show i < j by omega) hjk).ne')
  have hcast := congrArg (Int.cast : ℤ → K) (skewStandardCount_mul_prod_betaNumber_sub hνk hμk)
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_sub, Int.cast_natCast] at hcast
  rw [div_mul_div_comm, div_eq_div_iff hs (mul_ne_zero hf hv)]
  calc (ν.skewStandardCount μ : K) * ((μ.card ! : K) *
        ∏ i ∈ Finset.range k, ∏ j ∈ Finset.Ico (i + 1) k,
          ((μ.betaNumber k i : K) - (μ.betaNumber k j : K)))
      = (ν.skewStandardCount μ : K) * (μ.card ! : K) *
          ∏ i ∈ Finset.range k, ∏ j ∈ Finset.Ico (i + 1) k,
            ((μ.betaNumber k i : K) - (μ.betaNumber k j : K)) := by ring
    _ = (standardCount μ : K) * ((μ.card - ν.card)! : K) *
          (((Matrix.of fun i j : Fin k ↦
            ((μ.betaNumber k i).descFactorial (ν.betaNumber k j) : ℤ)).det : ℤ) : K) := hcast
    _ = _ := by ring

end FrobeniusDeterminant

/-! ### Concrete witnesses -/

section Witnesses

private theorem rowLen_ofRowLens_eq (w : List ℕ) (hw : w.SortedGE) (i : ℕ) :
    (ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases hi : i < w.length
  · rw [show (ofRowLens w hw).rowLen i = w[i] from YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩,
      List.getD_eq_getElem _ _ hi]
  · have hge : w.length ≤ i := Nat.not_lt.mp hi
    have hcol : (ofRowLens w hw).colLen 0 ≤ w.length := by
      by_contra hc
      have hm : (w.length, 0) ∈ ofRowLens w hw := mem_iff_lt_colLen.mpr (Nat.not_le.mp hc)
      rw [mem_ofRowLens] at hm; exact lt_irrefl _ hm.1
    rw [rowLen_eq_zero_iff.mpr (hcol.trans hge), List.getD_eq_default _ _ hge]

private theorem colLen_zero_ofRowLens_le (w : List ℕ) (hw : w.SortedGE) :
    (ofRowLens w hw).colLen 0 ≤ w.length := by
  by_contra hc
  have hm : (w.length, 0) ∈ ofRowLens w hw := mem_iff_lt_colLen.mpr (Nat.not_le.mp hc)
  rw [mem_ofRowLens] at hm; exact lt_irrefl _ hm.1

/-- Concrete skew count witness: `(2, 1).skewStandardCount (4, 3, 2) = 61`. -/
theorem skewStandardCount_twoOne_fourThreeTwo :
    (ofRowLens [2, 1] (by decide)).skewStandardCount
      (ofRowLens [4, 3, 2] (by decide)) = 61 := by
  let ν := ofRowLens [2, 1] (by decide)
  let μ := ofRowLens [4, 3, 2] (by decide)
  have hνk : ν.colLen 0 ≤ 3 := (colLen_zero_ofRowLens_le _ _).trans (by decide)
  have hμk : μ.colLen 0 ≤ 3 := (colLen_zero_ofRowLens_le _ _).trans (by decide)
  have hdet := skewStandardCount_mul_prod_factorial_betaNumber_eq_det hνk hμk
  have hμr0 : μ.rowLen 0 = 4 := rowLen_ofRowLens_eq [4, 3, 2] (by decide) 0
  have hμr1 : μ.rowLen 1 = 3 := rowLen_ofRowLens_eq [4, 3, 2] (by decide) 1
  have hμr2 : μ.rowLen 2 = 2 := rowLen_ofRowLens_eq [4, 3, 2] (by decide) 2
  have hνr0 : ν.rowLen 0 = 2 := rowLen_ofRowLens_eq [2, 1] (by decide) 0
  have hνr1 : ν.rowLen 1 = 1 := rowLen_ofRowLens_eq [2, 1] (by decide) 1
  have hνr2 : ν.rowLen 2 = 0 := rowLen_ofRowLens_eq [2, 1] (by decide) 2
  have hμc : μ.card = 9 := by
    rw [card_eq_sum_range_rowLen μ hμk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hμr0, hμr1, hμr2]
  have hνc : ν.card = 3 := by
    rw [card_eq_sum_range_rowLen ν hνk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hνr0, hνr1, hνr2]
  have hμ0 : μ.betaNumber 3 0 = 6 := by rw [betaNumber_def, hμr0]
  have hμ1 : μ.betaNumber 3 1 = 4 := by rw [betaNumber_def, hμr1]
  have hμ2 : μ.betaNumber 3 2 = 2 := by rw [betaNumber_def, hμr2]
  have hν0 : ν.betaNumber 3 0 = 4 := by rw [betaNumber_def, hνr0]
  have hν1 : ν.betaNumber 3 1 = 2 := by rw [betaNumber_def, hνr1]
  have hν2 : ν.betaNumber 3 2 = 0 := by rw [betaNumber_def, hνr2]
  have hprod : (∏ i : Fin 3, ((μ.betaNumber 3 i)! : ℤ)) = 34560 := by
    rw [Fin.prod_univ_three]
    change ((μ.betaNumber 3 0)! : ℤ) * ((μ.betaNumber 3 1)! : ℤ) *
      ((μ.betaNumber 3 2)! : ℤ) = 34560
    rw [hμ0, hμ1, hμ2]; decide
  have hmat : (Matrix.of fun i j : Fin 3 ↦
      ((μ.betaNumber 3 i).descFactorial (ν.betaNumber 3 j) : ℤ)) =
      Matrix.of fun i j : Fin 3 ↦ (([6, 4, 2].getD i.val 0).descFactorial
        ([4, 2, 0].getD j.val 0) : ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.of_apply, hμ0, hμ1, hμ2, hν0, hν1, hν2]
  have hrhs : ((9 - 3)! : ℤ) *
      (Matrix.of fun i j : Fin 3 ↦
        ((μ.betaNumber 3 i).descFactorial (ν.betaNumber 3 j) : ℤ)).det = 2108160 := by
    rw [hmat, Matrix.det_fin_three]; decide
  rw [hμc, hνc, hprod, hrhs] at hdet
  have h61 : (ν.skewStandardCount μ : ℤ) = (61 : ℕ) := by omega
  exact Int.ofNat.inj h61

/-- Explicit Gessel–Zeilberger computation for `(4, 3, 2) / (2, 1)` (`61`). -/
theorem gesselZeilbergerSum_twoOne_fourThreeTwo :
    gesselZeilbergerSum 3 (ofRowLens [2, 1] (by decide))
      (ofRowLens [4, 3, 2] (by decide)) = 61 := by
  have hνk : (ofRowLens [2, 1] (by decide)).colLen 0 ≤ 3 :=
    (colLen_zero_ofRowLens_le _ _).trans (by decide)
  have hμk : (ofRowLens [4, 3, 2] (by decide)).colLen 0 ≤ 3 :=
    (colLen_zero_ofRowLens_le _ _).trans (by decide)
  rw [← skewStandardCount_eq_gesselZeilbergerSum_of_colLen_le hνk hμk,
    skewStandardCount_twoOne_fourThreeTwo]
  rfl

/-- Non-containment witness: `(3)` is not contained in `(2, 1)`, so its skew count is `0`. -/
theorem skewStandardCount_three_twoOne :
    (ofRowLens [3] (by decide)).skewStandardCount (ofRowLens [2, 1] (by decide)) = 0 := by
  refine skewStandardCount_of_not_le fun hle ↦ ?_
  have hmem : (0, 2) ∈ ofRowLens [3] (by decide) := by rw [mem_ofRowLens]; decide
  have hmem2 := hle hmem
  rw [mem_ofRowLens] at hmem2; revert hmem2; decide

end Witnesses

end YoungDiagram
