module

public import PaperLib.LinearAlgebra.Projectivization.PlanarConic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Six-Point Non-Conic Planar Arcs over Odd-Order Fields

This module constructs an explicit `6`-point planar arc in `ℙ E (Fin 3 → E)` not contained in any
nondegenerate projective conic for every finite field `E` of odd order `|E| ≥ 9`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Starting from the canonical ternary quadratic form
`oddNonConicTernaryForm R : QuadraticForm R (Fin 3 → R)` given by
`x ↦ x 0 * x 1 + x 0 * x 2 - 2 * x 1 * x 2` (which is nondegenerate whenever `(2 : E) ≠ 0`), we
choose five points `B ⊆ projectiveQuadric (oddNonConicTernaryForm E)` — the standard projective
frame together with `[1 : c : c / (2 * c - 1)]` for `c ∉ {0, 1, 2⁻¹}` — and avoid the union of
`projectiveQuadric (oddNonConicTernaryForm E)` and the `10` secant lines spanned by pairs of `B`
to find a sixth point `p₅` completing `A := insert p₅ B` to a non-conic `6`-arc.

## Main definitions

* `PaperLib.Projectivization.oddNonConicTernaryForm`: the ternary quadratic form
  `x ↦ x 0 * x 1 + x 0 * x 2 - 2 * x 1 * x 2` on `Fin 3 → R`.

## Main results

* `PaperLib.Projectivization.nondegenerate_oddNonConicTernaryForm`: nondegeneracy of
  `oddNonConicTernaryForm E` over any field `E` with `(2 : E) ≠ 0`.
* `PaperLib.Projectivization.exists_nonconic_planarArc_six_of_odd`: existence of a `6`-point
  planar arc in `ℙ E (Fin 3 → E)` not contained in `projectiveQuadric Q` for any nondegenerate `Q`,
  whenever `E` is a finite field of odd order `9 ≤ Nat.card E`.
* `PaperLib.Projectivization.exists_nonconic_planarArc_six_galoisField_three_two`: concrete positive
  witness over `GaloisField 3 2` (`|E| = 9`).
* `PaperLib.Projectivization.not_nondegenerate_oddNonConicTernaryForm_zmod_two`: negative witness
  showing that `(oddNonConicTernaryForm (ZMod 2)).Nondegenerate` fails when `(2 : E) = 0`.

## References

* J. W. P. Hirschfeld, *Projective Geometries Over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, Ch. 7–8.
* B. Segre, *Ovals in a finite projective plane*, Canad. J. Math. **7** (1955), 414–416.
* Sam Adriaensen, Simeon Ball, *On additive MDS codes with linear projections*, arXiv:2209.09767
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### 1. Canonical ternary form and nondegeneracy away from characteristic 2 -/

section TernaryForm

/-- Canonical ternary quadratic form `x ↦ x 0 * x 1 + x 0 * x 2 - 2 * x 1 * x 2` over a
commutative ring `R`. -/
@[expose]
def oddNonConicTernaryForm (R : Type*) [CommRing R] : QuadraticForm R (Fin 3 → R) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul R R).compl₁₂ (LinearMap.proj (0 : Fin 3)) (LinearMap.proj 1) +
      (LinearMap.mul R R).compl₁₂ (LinearMap.proj (0 : Fin 3)) (LinearMap.proj 2) -
      (2 : R) •
        (LinearMap.mul R R).compl₁₂ (LinearMap.proj (1 : Fin 3)) (LinearMap.proj 2))

/-- Evaluating `oddNonConicTernaryForm R` at `x : Fin 3 → R`. -/
@[simp, grind =]
theorem oddNonConicTernaryForm_apply {R : Type*} [CommRing R] (x : Fin 3 → R) :
    oddNonConicTernaryForm R x = x 0 * x 1 + x 0 * x 2 - 2 * x 1 * x 2 := by
  change x 0 * x 1 + x 0 * x 2 - (2 : R) * (x 1 * x 2) = _
  ring

private lemma polar_oddNonConicTernaryForm {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    QuadraticMap.polar (oddNonConicTernaryForm R) x y =
      x 0 * y 1 + x 1 * y 0 + x 0 * y 2 + x 2 * y 0 -
        2 * x 1 * y 2 - 2 * x 2 * y 1 := by
  simp only [QuadraticMap.polar, oddNonConicTernaryForm_apply, Pi.add_apply]
  ring

/-- Over any field `E` with `(2 : E) ≠ 0`, `oddNonConicTernaryForm E` is nondegenerate. -/
theorem nondegenerate_oddNonConicTernaryForm {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) :
    (oddNonConicTernaryForm E).Nondegenerate := by
  apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx_pol (y : Fin 3 → E) :
      QuadraticMap.polar (oddNonConicTernaryForm E) x y = 0 := by
    have hy := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
    rwa [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at hy
  have h12 : x 1 + x 2 = 0 := by
    simpa [polar_oddNonConicTernaryForm] using hx_pol ![1, 0, 0]
  have h02 : x 0 - 2 * x 2 = 0 := by
    simpa [polar_oddNonConicTernaryForm] using hx_pol ![0, 1, 0]
  have h01 : x 0 - 2 * x 1 = 0 := by
    simpa [polar_oddNonConicTernaryForm] using hx_pol ![0, 0, 1]
  have h4 : (4 : E) ≠ 0 := by
    rw [show (4 : E) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hx1 : x 1 = 0 :=
    (mul_eq_zero.mp (show (4 : E) * x 1 = 0 by
      linear_combination 2 * h12 + h02 - h01)).resolve_left h4
  have hx2 : x 2 = 0 := by linear_combination h12 - hx1
  have hx0 : x 0 = 0 := by linear_combination h02 + 2 * hx2
  ext i
  fin_cases i <;> simp [hx0, hx1, hx2]

end TernaryForm

/-! ### 2. Construction of a six-point non-conic planar arc for odd |E| ≥ 9 -/

section OddNonConicArc

private lemma two_ne_zero_of_odd_natCard {E : Type*} [Field E] [Finite E]
    (hodd : Odd (Nat.card E)) : (2 : E) ≠ 0 := by
  intro h2
  have : CharP E 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  let : Algebra (ZMod 2) E := ZMod.algebra E 2
  have hpow : 2 ^ Module.finrank (ZMod 2) E = Nat.card E :=
    FiniteField.pow_finrank_eq_natCard 2 E
  have hpos : 0 < Module.finrank (ZMod 2) E := Module.finrank_pos
  have heven : Even (Nat.card E) := by
    rw [← hpow]
    exact even_two.pow_of_ne_zero hpos.ne'
  exact (Nat.not_odd_iff_even.mpr heven) hodd

private lemma exists_good_param {E : Type*} [Field E] [Finite E]
    (h2 : (2 : E) ≠ 0) (h9 : 9 ≤ Nat.card E) :
    ∃ c : E, c ≠ 0 ∧ c ≠ 1 ∧ 2 * c - 1 ≠ 0 := by
  classical
  have : Fintype E := Fintype.ofFinite E
  let S : Finset E := {0, 1, (2 : E)⁻¹}
  have hScard : S.card ≤ 3 := by
    refine (Finset.card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
  have hFcard : 9 ≤ Fintype.card E := by rwa [← Nat.card_eq_fintype_card]
  have hpos : 0 < (Finset.univ \ S).card := by
    have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset E) S
    have hinter : ((Finset.univ : Finset E) ∩ S).card ≤ 3 := by
      simpa using hScard
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hc
  rcases hc with ⟨hc0, hc1, hc2⟩
  refine ⟨c, hc0, hc1, fun hzero ↦ hc2 ?_⟩
  have hmul : 2 * c = 1 := sub_eq_zero.mp hzero
  calc
    c = (2 : E)⁻¹ * (2 * c) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    _ = (2 : E)⁻¹ := by rw [hmul, mul_one]

private lemma five_pts_injective {E : Type*} [Field E] {c d : E}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    Function.Injective
      (![mk E ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0)),
         mk E ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1)),
         mk E ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2)),
         mk E ![1, 1, 1] (fun h ↦ one_ne_zero (congrFun h 0)),
         mk E ![1, c, d] (fun h ↦ one_ne_zero (congrFun h 0))] :
        Fin 5 → ℙ E (Fin 3 → E)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    exfalso
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' E _ _ _ _).mp hij
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one, mul_zero] at h0 h1 h2
    simp_all

private lemma quadraticForm_vanishing_basis_repr {E : Type*} [Field E]
    (Q : QuadraticForm E (Fin 3 → E))
    (h0 : Q ![1, 0, 0] = 0) (h1 : Q ![0, 1, 0] = 0) (h2 : Q ![0, 0, 1] = 0)
    (x : Fin 3 → E) :
    Q x =
      QuadraticMap.polar Q ![1, 0, 0] ![0, 1, 0] * x 0 * x 1 +
        QuadraticMap.polar Q ![1, 0, 0] ![0, 0, 1] * x 0 * x 2 +
        QuadraticMap.polar Q ![0, 1, 0] ![0, 0, 1] * x 1 * x 2 := by
  let e₀ : Fin 3 → E := ![1, 0, 0]
  let e₁ : Fin 3 → E := ![0, 1, 0]
  let e₂ : Fin 3 → E := ![0, 0, 1]
  have hx : x = (x 0 • e₀ + x 1 • e₁) + x 2 • e₂ := by
    ext i
    fin_cases i <;> simp [e₀, e₁, e₂]
  conv_lhs => rw [hx]
  rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q,
    QuadraticMap.map_smul, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [h0, h1, h2, smul_eq_mul, e₀, e₁, e₂]
  ring

/-- For every finite field `E` of odd order `9 ≤ Nat.card E`, there exists a `6`-point planar arc
in `ℙ E (Fin 3 → E)` not contained in any nondegenerate projective conic. -/
theorem exists_nonconic_planarArc_six_of_odd {E : Type*} [Field E] [Finite E]
    (hodd : Odd (Nat.card E)) (h9 : 9 ≤ Nat.card E) :
    ∃ A : Set (ℙ E (Fin 3 → E)),
      IsPlanarArc A ∧ A.ncard = 6 ∧
        ∀ Q : QuadraticForm E (Fin 3 → E), Q.Nondegenerate → ¬ A ⊆ projectiveQuadric Q := by
  classical
  have : Finite (Fin 3 → E) := Module.finite_of_finite E
  have : Finite (ℙ E (Fin 3 → E)) := inferInstance
  have h2 : (2 : E) ≠ 0 := two_ne_zero_of_odd_natCard hodd
  let Q₀ : QuadraticForm E (Fin 3 → E) := oddNonConicTernaryForm E
  have hQ₀ : Q₀.Nondegenerate := nondegenerate_oddNonConicTernaryForm h2
  have hdim : Module.finrank E (Fin 3 → E) = 3 := Module.finrank_fin_fun E
  have hQ₀_arc : IsPlanarArc (projectiveQuadric Q₀) :=
    isPlanarArc_projectiveQuadric_of_nondegenerate hdim hQ₀
  have hQ₀_card : (projectiveQuadric Q₀).ncard = Nat.card E + 1 :=
    ncard_projectiveQuadric_of_nondegenerate_finrank_three hdim hQ₀
  obtain ⟨c, hc0, hc1, hc2⟩ := exists_good_param h2 h9
  let d : E := c / (2 * c - 1)
  have hd1 : d ≠ 1 := fun h ↦ hc1 <| by
    have hm : c = 2 * c - 1 := by
      dsimp only [d] at h
      calc
        c = (c / (2 * c - 1)) * (2 * c - 1) := (div_mul_cancel₀ c hc2).symm
        _ = 1 * (2 * c - 1) := by rw [h]
        _ = 2 * c - 1 := one_mul _
    linear_combination -hm
  have h2cd : (2 * c - 1) * d = c := mul_div_cancel₀ c hc2
  have hcd_rel : c + d - 2 * c * d = 0 := by linear_combination -h2cd
  let pts : Fin 5 → ℙ E (Fin 3 → E) :=
    ![mk E ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0)),
      mk E ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1)),
      mk E ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2)),
      mk E ![1, 1, 1] (fun h ↦ one_ne_zero (congrFun h 0)),
      mk E ![1, c, d] (fun h ↦ one_ne_zero (congrFun h 0))]
  have hpts_inj : Function.Injective pts := five_pts_injective hc0 hc1
  let B : Set (ℙ E (Fin 3 → E)) := Set.range pts
  have hB_card : B.ncard = 5 := by
    rw [Set.ncard_range_of_injective hpts_inj, Nat.card_fin]
  have hB_sub_Q₀ : B ⊆ projectiveQuadric Q₀ := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change mk E ![1, 0, 0] _ ∈ projectiveQuadric Q₀
      rw [mk_mem_projectiveQuadric_iff]
      simp [Q₀, oddNonConicTernaryForm_apply]
    · change mk E ![0, 1, 0] _ ∈ projectiveQuadric Q₀
      rw [mk_mem_projectiveQuadric_iff]
      simp [Q₀, oddNonConicTernaryForm_apply]
    · change mk E ![0, 0, 1] _ ∈ projectiveQuadric Q₀
      rw [mk_mem_projectiveQuadric_iff]
      simp [Q₀, oddNonConicTernaryForm_apply]
    · change mk E ![1, 1, 1] _ ∈ projectiveQuadric Q₀
      rw [mk_mem_projectiveQuadric_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Q₀,
        oddNonConicTernaryForm_apply]
      ring
    · change mk E ![1, c, d] _ ∈ projectiveQuadric Q₀
      rw [mk_mem_projectiveQuadric_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Q₀,
        oddNonConicTernaryForm_apply]
      linear_combination hcd_rel
  have hB_arc : IsPlanarArc B := hQ₀_arc.mono hB_sub_Q₀
  let pairs : Finset (Fin 5 × Fin 5) :=
    Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2)
  have hpairs_card : pairs.card = 10 := by decide
  let Ldiff (p : Fin 5 × Fin 5) : Set (ℙ E (Fin 3 → E)) :=
    (joinLine (pts p.1) (pts p.2) : Set (ℙ E (Fin 3 → E))) \ B
  let Bad : Set (ℙ E (Fin 3 → E)) :=
    projectiveQuadric Q₀ ∪ ⋃ p ∈ pairs, Ldiff p
  have hLdiff_le : ∀ p ∈ pairs, (Ldiff p).ncard ≤ Nat.card E - 1 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : pts p.1 ≠ pts p.2 := hpts_inj.ne hlt.ne
    have hLdim : Module.finrank E (joinLine (pts p.1) (pts p.2)).submodule = 2 :=
      finrank_submodule_joinLine_eq_two_iff.mpr hne
    have hLcard : (joinLine (pts p.1) (pts p.2) : Set (ℙ E (Fin 3 → E))).ncard =
        Nat.card E + 1 := by
      rw [ncard_subspace_eq_qSum, hLdim, qSum_succ, qSum_one, pow_one, add_comm]
    have hpair_sub : ({pts p.1, pts p.2} : Set (ℙ E (Fin 3 → E))) ⊆
        (joinLine (pts p.1) (pts p.2) : Set (ℙ E (Fin 3 → E))) ∩ B := by
      rintro q (rfl | rfl)
      · exact ⟨mem_joinLine_left _ _, Set.mem_range_self _⟩
      · exact ⟨mem_joinLine_right _ _, Set.mem_range_self _⟩
    have hpair_card : ({pts p.1, pts p.2} : Set (ℙ E (Fin 3 → E))).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]
    have hinter_ge : 2 ≤ ((joinLine (pts p.1) (pts p.2) : Set (ℙ E (Fin 3 → E))) ∩ B).ncard :=
      hpair_card ▸ Set.ncard_le_ncard hpair_sub (Set.toFinite _)
    have hdiff_eq : Ldiff p =
        (joinLine (pts p.1) (pts p.2) : Set (ℙ E (Fin 3 → E))) \
          ((joinLine (pts p.1) (pts p.2) : Set (ℙ E (Fin 3 → E))) ∩ B) := by
      ext q
      simp [Ldiff]
    rw [hdiff_eq, Set.ncard_sdiff Set.inter_subset_left (Set.toFinite _), hLcard]
    omega
  have hbiUnion_le : ∀ s : Finset (Fin 5 × Fin 5),
      (⋃ p ∈ s, Ldiff p).ncard ≤ ∑ p ∈ s, (Ldiff p).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hBad_le : Bad.ncard ≤ (Nat.card E + 1) + 10 * (Nat.card E - 1) := by
    refine (Set.ncard_union_le _ _).trans ?_
    rw [hQ₀_card]
    refine Nat.add_le_add_left ((hbiUnion_le pairs).trans ?_) _
    calc
      ∑ p ∈ pairs, (Ldiff p).ncard ≤ ∑ _p ∈ pairs, (Nat.card E - 1) :=
        Finset.sum_le_sum hLdiff_le
      _ = pairs.card * (Nat.card E - 1) := by simp
      _ = 10 * (Nat.card E - 1) := by rw [hpairs_card]
  have huniv_card : (Set.univ : Set (ℙ E (Fin 3 → E))).ncard =
      1 + Nat.card E + Nat.card E ^ 2 := by
    rw [ncard_univ_eq_qSum, hdim, qSum_succ, qSum_succ, qSum_one, pow_one]
  have hBad_lt : Bad.ncard < (Set.univ : Set (ℙ E (Fin 3 → E))).ncard := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h9
    rw [huniv_card]
    have h1 : (Nat.card E + 1) + 10 * (Nat.card E - 1) = 11 * m + 90 := by omega
    have h2' : 1 + Nat.card E + Nat.card E ^ 2 = m ^ 2 + 19 * m + 91 := by
      rw [hm]; ring
    have hm2 : 0 ≤ m ^ 2 := Nat.zero_le _
    omega
  obtain ⟨p₅, hp₅_not_Bad⟩ : ∃ p₅ : ℙ E (Fin 3 → E), p₅ ∉ Bad := by
    by_contra! hall
    have hBad_eq : Bad = Set.univ := Set.eq_univ_of_forall hall
    rw [hBad_eq] at hBad_lt
    exact (lt_irrefl _) hBad_lt
  have hp₅_not_Q₀ : p₅ ∉ projectiveQuadric Q₀ := fun h ↦ hp₅_not_Bad (Or.inl h)
  have hp₅_not_B : p₅ ∉ B := fun h ↦ hp₅_not_Q₀ (hB_sub_Q₀ h)
  have hp₅_not_line : ∀ i j : Fin 5, i ≠ j → p₅ ∉ joinLine (pts i) (pts j) := by
    intro i j hij hmem
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hp_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      exact hp₅_not_Bad (Or.inr (Set.mem_biUnion hp_mem ⟨hmem, hp₅_not_B⟩))
    · have hp_mem : (j, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [joinLine_comm] at hmem
      exact hp₅_not_Bad (Or.inr (Set.mem_biUnion hp_mem ⟨hmem, hp₅_not_B⟩))
  let A : Set (ℙ E (Fin 3 → E)) := insert p₅ B
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [isPlanarArc_iff_forall_line_three_eq]
    intro L hL q₁ q₂ q₃ hq₁ hq₂ hq₃
    by_contra! hne
    rcases hne with ⟨h₁₂, h₁₃, h₂₃⟩
    have hnot_p₅ : ∀ u v : ℙ E (Fin 3 → E), u ∈ B → v ∈ B → u ≠ v →
        u ∈ L → v ∈ L → p₅ ∉ L := by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ huv huL hvL hp₅L
      have hij : i ≠ j := fun h ↦ huv (congrArg pts h)
      have hLeq : L = joinLine (pts i) (pts j) :=
        eq_joinLine_of_mem_linePencil ⟨huL, hL⟩ hvL huv.symm
      exact hp₅_not_line i j hij (hLeq ▸ hp₅L)
    rcases hq₁.2 with hq₁_eq | hq₁B
    · have hq₂_ne : q₂ ≠ p₅ := hq₁_eq ▸ h₁₂.symm
      have hq₃_ne : q₃ ≠ p₅ := hq₁_eq ▸ h₁₃.symm
      have hq₂B : q₂ ∈ B := (Set.mem_insert_iff.mp hq₂.2).resolve_left hq₂_ne
      have hq₃B : q₃ ∈ B := (Set.mem_insert_iff.mp hq₃.2).resolve_left hq₃_ne
      exact hnot_p₅ q₂ q₃ hq₂B hq₃B h₂₃ hq₂.1 hq₃.1 (hq₁_eq ▸ hq₁.1)
    · rcases hq₂.2 with hq₂_eq | hq₂B
      · have hq₃_ne : q₃ ≠ p₅ := hq₂_eq ▸ h₂₃.symm
        have hq₃B : q₃ ∈ B := (Set.mem_insert_iff.mp hq₃.2).resolve_left hq₃_ne
        exact hnot_p₅ q₁ q₃ hq₁B hq₃B h₁₃ hq₁.1 hq₃.1 (hq₂_eq ▸ hq₂.1)
      · rcases hq₃.2 with hq₃_eq | hq₃B
        · exact hnot_p₅ q₁ q₂ hq₁B hq₂B h₁₂ hq₁.1 hq₂.1 (hq₃_eq ▸ hq₃.1)
        · exact hB_arc hq₁B hq₂B hq₃B h₁₂ h₁₃ h₂₃
            ((eq_joinLine_of_mem_linePencil ⟨hq₁.1, hL⟩ hq₂.1 h₁₂.symm) ▸ hq₃.1)
  · rw [Set.ncard_insert_of_notMem hp₅_not_B (Set.toFinite B), hB_card]
  · intro Q hQ hAQ
    have hpts_Q : ∀ i : Fin 5, pts i ∈ projectiveQuadric Q :=
      fun i ↦ hAQ (Set.mem_insert_of_mem p₅ (Set.mem_range_self i))
    have hQ0 : Q ![1, 0, 0] = 0 := (mk_mem_projectiveQuadric_iff _).mp (hpts_Q 0)
    have hQ1 : Q ![0, 1, 0] = 0 := (mk_mem_projectiveQuadric_iff _).mp (hpts_Q 1)
    have hQ2 : Q ![0, 0, 1] = 0 := (mk_mem_projectiveQuadric_iff _).mp (hpts_Q 2)
    have hQ3 : Q ![1, 1, 1] = 0 := (mk_mem_projectiveQuadric_iff _).mp (hpts_Q 3)
    have hQ4 : Q ![1, c, d] = 0 := (mk_mem_projectiveQuadric_iff _).mp (hpts_Q 4)
    let B₀₁ := QuadraticMap.polar Q ![1, 0, 0] ![0, 1, 0]
    let B₀₂ := QuadraticMap.polar Q ![1, 0, 0] ![0, 0, 1]
    let B₁₂ := QuadraticMap.polar Q ![0, 1, 0] ![0, 0, 1]
    have hQrepr (x : Fin 3 → E) : Q x = B₀₁ * x 0 * x 1 + B₀₂ * x 0 * x 2 + B₁₂ * x 1 * x 2 :=
      quadraticForm_vanishing_basis_repr Q hQ0 hQ1 hQ2 x
    have hsum : B₀₁ + B₀₂ + B₁₂ = 0 := by
      simpa [hQrepr ![1, 1, 1]] using hQ3
    have hcdQ : B₀₁ * c + B₀₂ * d + B₁₂ * c * d = 0 := by
      have hv := hQrepr ![1, c, d]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hv
      rw [hQ4] at hv
      linear_combination -hv
    have hdiff_mul : (B₀₁ - B₀₂) * c * (1 - d) = 0 := by
      linear_combination hcdQ - (c * d) * hsum - B₀₂ * hcd_rel
    have h1d : (1 - d : E) ≠ 0 := sub_ne_zero.mpr hd1.symm
    have hB₀₁_eq : B₀₁ = B₀₂ := by
      have h0 : B₀₁ - B₀₂ = 0 :=
        ((mul_eq_zero.mp hdiff_mul).resolve_right h1d |> mul_eq_zero.mp).resolve_right hc0
      exact sub_eq_zero.mp h0
    have hB₁₂_eq : B₁₂ = -2 * B₀₂ := by linear_combination hsum - hB₀₁_eq
    have hQ_scale (x : Fin 3 → E) : Q x = B₀₂ * Q₀ x := by
      rw [hQrepr, hB₀₁_eq, hB₁₂_eq, oddNonConicTernaryForm_apply]
      ring
    have hB₀₂_ne : B₀₂ ≠ 0 := by
      intro hB0
      have hQzero : ∀ x : Fin 3 → E, Q x = 0 := fun x ↦ by rw [hQ_scale x, hB0, zero_mul]
      have hrad : (![1, 0, 0] : Fin 3 → E) ∈ Q.radical :=
        QuadraticMap.mem_radical_iff'.mpr ⟨hQ0, fun n ↦ by rw [hQzero, hQzero]⟩
      rw [hQ.radical_eq_bot, Submodule.mem_bot] at hrad
      exact one_ne_zero (congrFun hrad 0)
    have hp₅Q : p₅ ∈ projectiveQuadric Q := hAQ (Set.mem_insert p₅ B)
    have hQp₅ : Q p₅.rep = 0 := mem_projectiveQuadric_iff_rep.mp hp₅Q
    have hQ₀p₅ : Q₀ p₅.rep = 0 :=
      (mul_eq_zero.mp (by rw [← hQ_scale]; exact hQp₅)).resolve_left hB₀₂_ne
    exact hp₅_not_Q₀ (mem_projectiveQuadric_iff_rep.mpr hQ₀p₅)

end OddNonConicArc

/-! ### 3. Concrete witnesses over `GaloisField 3 2` and `ZMod 2` -/

section Witnesses

/-- **Concrete positive witness over `GaloisField 3 2` (`|E| = 9`)**: in the finite projective
plane `ℙ (GaloisField 3 2) (Fin 3 → GaloisField 3 2)`, there exists a `6`-point planar arc not
contained in any nondegenerate projective conic. -/
theorem exists_nonconic_planarArc_six_galoisField_three_two :
    ∃ A : Set (ℙ (GaloisField 3 2) (Fin 3 → GaloisField 3 2)),
      IsPlanarArc A ∧ A.ncard = 6 ∧
        ∀ Q : QuadraticForm (GaloisField 3 2) (Fin 3 → GaloisField 3 2),
          Q.Nondegenerate → ¬ A ⊆ projectiveQuadric Q := by
  have hcard : Nat.card (GaloisField 3 2) = 9 := by
    rw [GaloisField.card (p := 3) (n := 2) (by decide : 2 ≠ 0)]
    decide
  exact exists_nonconic_planarArc_six_of_odd (hcard ▸ (by decide : Odd 9)) (hcard ▸ le_rfl)

/-- **Concrete negative witness over `ZMod 2`**: when `(2 : E) = 0`, `oddNonConicTernaryForm E`
fails to be nondegenerate because `![0, 1, 1]` lies in its radical. -/
theorem not_nondegenerate_oddNonConicTernaryForm_zmod_two :
    ¬ (oddNonConicTernaryForm (ZMod 2)).Nondegenerate := by
  intro hnd
  let v : Fin 3 → ZMod 2 := ![0, 1, 1]
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hv_rad : v ∈ (oddNonConicTernaryForm (ZMod 2)).radical := by
    refine QuadraticMap.mem_radical_iff'.mpr ⟨?_, fun n ↦ ?_⟩
    · simp only [oddNonConicTernaryForm_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, h2]
      ring
    · simp only [oddNonConicTernaryForm_apply, Pi.add_apply, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (n 0 - n 1 - n 2 - 1) * h2
  rw [hnd.radical_eq_bot, Submodule.mem_bot] at hv_rad
  have h1 := congrFun hv_rad 1
  simp [v] at h1

end Witnesses

end Projectivization

end PaperLib
