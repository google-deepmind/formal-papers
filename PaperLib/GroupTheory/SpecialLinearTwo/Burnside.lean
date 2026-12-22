/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Projective-Line Burnside Counting and Finite Subfield Preliminaries

This module provides reusable projective-line fixed-point counting, a generalized Burnside orbit
formula allowing parabolic elements with a single fixed point, the coprime-order index-`≤ 2` /
order-`≤ 60` dichotomy, the Diophantine classification for parabolic Burnside actions, and the
fixed-point subfield `{ x ∈ k | x ^ (p ^ m) = x }`.

## Main declarations

* `Matrix.SpecialLinearGroup.projectiveMap_injective_of_field`: injectivity of
  `TauCeti.SpecialLinear.projectiveMap 2 f` for any ring homomorphism between fields.
* `Matrix.SpecialLinearGroup.natCard_fixedBy_eq_one_or_two_algClosed`: over an algebraically
  closed field of characteristic `≠ 2`, every nontrivial element of `PSL(2, K)` fixes `1` point
  of `OnePoint K` if parabolic and `2` points otherwise.
* `Matrix.SpecialLinearGroup.burnside_generalized_orbit_formula`: generalized Burnside identity
  `2 - (2 + |S_par|) / |G| = ∑ ω, (1 - 1 / |Stab(ω)|)` for actions with `1` or `2` fixed points.
* `Matrix.SpecialLinearGroup.exists_stab_index_le_two_or_card_le_sixty_of_fixedBy_two`: when every
  nontrivial element fixes exactly `2` points, either `|G| ≤ 60` or some point has stabilizer
  index `≤ 2`.
* `Matrix.SpecialLinearGroup.diophantine_parabolic_burnside`: solves the parabolic Burnside
  Diophantine equation `n_p * d * Q = s * (n_p * (Q - 2) + 2)`.
* `Matrix.SpecialLinearGroup.dvd_of_half_pow_sub_one_dvd`: divisibility `m ∣ n` from
  `d ∣ p ^ m - 1`, `p ^ m - 1 ≤ 2 * d`, and `d ∣ p ^ n - 1` for `p ≥ 3`.
* `Matrix.SpecialLinearGroup.subfieldFixedByPow`: the subfield `{ x ∈ k | x ^ (p ^ m) = x }` and
  its exact cardinality `p ^ m` when `m ∣ n`.

## References

* Marco Barbieri, Pablo Spiga, *On the proportion of derangements and on suborbits in finite
  transitive groups*, arXiv:2402.05089 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped MatrixGroups
open OnePoint

namespace Matrix.SpecialLinearGroup

section ProjectiveLineAndBurnside

/-- For any ring homomorphism `f : F₁ →+* F₂` between fields, the induced homomorphism
`PSL(2, F₁) →* PSL(2, F₂)` is injective. -/
theorem projectiveMap_injective_of_field {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) :
    Function.Injective (TauCeti.SpecialLinear.projectiveMap 2 f) := by
  rw [injective_iff_map_eq_one]; intro g hg
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  rw [TauCeti.SpecialLinear.projectiveMap_mk, QuotientGroup.eq_one_iff,
    mem_center_iff_eq_one_or_eq_neg_one] at hg
  rw [QuotientGroup.eq_one_iff, mem_center_iff_eq_one_or_eq_neg_one]
  rcases hg with h1 | hneg
  · left; apply Subtype.ext; ext i j; apply f.injective
    simpa [map_apply_coe, RingHom.mapMatrix_apply, Matrix.one_apply] using
      congrArg (fun X : SL(2, F₂) ↦ (X : Matrix (Fin 2) (Fin 2) F₂) i j) h1
  · right; apply Subtype.ext; ext i j; apply f.injective
    simpa [map_apply_coe, RingHom.mapMatrix_apply, Matrix.one_apply] using
      congrArg (fun X : SL(2, F₂) ↦ (X : Matrix (Fin 2) (Fin 2) F₂) i j) hneg

/-- Over a field `K` of characteristic `≠ 2`, a matrix `M ∈ SL(2, K)` whose discriminant
`tr(M) ^ 2 - 4` is a nonzero square fixes exactly two points of `OnePoint K`. -/
theorem natCard_fixedBy_eq_two_of_isSquare_discr {K : Type*} [Field K] [DecidableEq K]
    [NeZero (2 : K)] {M : SL(2, K)}
    (hdiscr_ne : (M : Matrix (Fin 2) (Fin 2) K).trace ^ 2 - 4 ≠ 0)
    (hdiscr_sq : IsSquare ((M : Matrix (Fin 2) (Fin 2) K).trace ^ 2 - 4)) :
    Nat.card (MulAction.fixedBy (OnePoint K) (M : PSL(2, K))) = 2 := by
  classical
  set a : K := (M : Matrix (Fin 2) (Fin 2) K) 0 0
  set b : K := (M : Matrix (Fin 2) (Fin 2) K) 0 1
  set c : K := (M : Matrix (Fin 2) (Fin 2) K) 1 0
  set d : K := (M : Matrix (Fin 2) (Fin 2) K) 1 1
  have hdet : a * d - b * c = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have htr : (M : Matrix (Fin 2) (Fin 2) K).trace = a + d := Matrix.trace_fin_two _
  have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
  have hfix_coe : ∀ z : K, (M : PSL(2, K)) • (z : OnePoint K) = (z : OnePoint K) ↔
      c * z ^ 2 + (d - a) * z - b = 0 := by
    intro z
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [coe_GL_coe_matrix]
    change (if c * z + d = 0 then (∞ : OnePoint K)
      else ↑((a * z + b) / (c * z + d))) = ↑z ↔ _
    by_cases hden : c * z + d = 0
    · simp only [hden, ↓reduceIte, OnePoint.infty_ne_coe, false_iff]
      intro hq
      have hbad : a * z + b = 0 := by
        have : c * z ^ 2 + (d - a) * z - b = (c * z + d) * z - (a * z + b) := by ring
        rw [this, hden, zero_mul, zero_sub, neg_eq_zero] at hq; exact hq
      rw [eq_neg_of_add_eq_zero_right hden, eq_neg_of_add_eq_zero_right hbad] at hdet
      exact one_ne_zero (by linear_combination -hdet)
    · simp only [hden, ↓reduceIte, OnePoint.coe_eq_coe, div_eq_iff hden]
      constructor <;> intro h <;> linear_combination -h
  have hfix_inf : (M : PSL(2, K)) • (∞ : OnePoint K) = ∞ ↔ c = 0 :=
    Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff M
  by_cases hc : c = 0
  · have had_ne : d - a ≠ 0 := by
      intro hda; have haeq : d = a := sub_eq_zero.mp hda
      rw [hc, mul_zero, sub_zero, haeq] at hdet; rw [htr, haeq] at hdiscr_ne
      exact hdiscr_ne (by linear_combination 4 * hdet)
    let z₀ : K := b * (d - a)⁻¹
    have hset : (MulAction.fixedBy (OnePoint K) (M : PSL(2, K))) =
        ({∞, (z₀ : OnePoint K)} : Set (OnePoint K)) := by
      ext x; induction x using OnePoint.rec with
      | infty => rw [MulAction.mem_fixedBy, hfix_inf, Set.mem_insert_iff]; simp [hc]
      | coe z =>
        rw [MulAction.mem_fixedBy, hfix_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
        simp only [OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe, hc, zero_mul, zero_add]
        constructor
        · intro hz; dsimp only [z₀]; rw [← sub_eq_zero.mp hz]; field_simp [had_ne]
        · intro hz; subst hz; dsimp only [z₀]; field_simp [had_ne]; ring
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair (OnePoint.infty_ne_coe z₀)]
  · obtain ⟨r, hr⟩ := hdiscr_sq
    have hr_sq : r ^ 2 = (d - a) ^ 2 + 4 * b * c := by
      rw [sq, ← hr, htr]; linear_combination 4 * hdet
    have hr_ne : r ≠ 0 := fun h ↦ hdiscr_ne (by rw [h, mul_zero] at hr; exact hr)
    let z₁ : K := (-(d - a) + r) * (2 * c)⁻¹
    let z₂ : K := (-(d - a) - r) * (2 * c)⁻¹
    have h2c : (2 : K) * c ≠ 0 := mul_ne_zero h2ne hc
    have hz_ne : z₁ ≠ z₂ := by
      intro h
      have h1 := congrArg (· * (2 * c)) h
      simp only [z₁, z₂, inv_mul_cancel_right₀ h2c] at h1
      exact hr_ne ((mul_eq_zero.mp (show (2 : K) * r = 0 by linear_combination h1)).resolve_left
        h2ne)
    have hquad_iff : ∀ z : K, c * z ^ 2 + (d - a) * z - b = 0 ↔ z = z₁ ∨ z = z₂ := by
      intro z
      have h4c : (4 : K) * c ≠ 0 :=
        mul_ne_zero (by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne) hc
      have hfact : (4 * c) * (c * z ^ 2 + (d - a) * z - b) =
          (2 * c * z + (d - a) - r) * (2 * c * z + (d - a) + r) := by linear_combination hr_sq
      constructor
      · intro hz; rw [hz, mul_zero] at hfact
        rcases mul_eq_zero.mp hfact.symm with h1 | h2
        · left; dsimp only [z₁]; apply mul_right_cancel₀ h2c
          rw [inv_mul_cancel_right₀ h2c]; linear_combination h1
        · right; dsimp only [z₂]; apply mul_right_cancel₀ h2c
          rw [inv_mul_cancel_right₀ h2c]; linear_combination h2
      · rintro (rfl | rfl) <;> apply (mul_eq_zero.mp ?_).resolve_left h4c
        · rw [hfact, show 2 * c * z₁ + (d - a) - r = 0 by
            dsimp only [z₁]; field_simp [h2c]; ring, zero_mul]
        · rw [hfact, show 2 * c * z₂ + (d - a) + r = 0 by
            dsimp only [z₂]; field_simp [h2c]; ring, mul_zero]
    have hset : (MulAction.fixedBy (OnePoint K) (M : PSL(2, K))) =
        ({(z₁ : OnePoint K), (z₂ : OnePoint K)} : Set (OnePoint K)) := by
      ext x; induction x using OnePoint.rec with
      | infty => rw [MulAction.mem_fixedBy, hfix_inf]; simp [hc]
      | coe z => rw [MulAction.mem_fixedBy, hfix_coe, hquad_iff]; simp
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair fun h ↦ hz_ne (OnePoint.coe_eq_coe.mp h)]

/-- Over an algebraically closed field `K` of characteristic `≠ 2`, every nontrivial `g ∈ PSL(2, K)`
fixes `1` point of `OnePoint K` if parabolic and `2` points otherwise. -/
theorem natCard_fixedBy_eq_one_or_two_algClosed {K : Type*} [Field K] [DecidableEq K]
    [NeZero (2 : K)] [IsAlgClosed K] {g : PSL(2, K)} (hg : g ≠ 1) :
    (Matrix.ProjectiveSpecialLinearGroup.IsParabolic g →
      Nat.card (MulAction.fixedBy (OnePoint K) g) = 1) ∧
    (¬ Matrix.ProjectiveSpecialLinearGroup.IsParabolic g →
      Nat.card (MulAction.fixedBy (OnePoint K) g) = 2) := by
  constructor
  · intro hpar
    have hset : MulAction.fixedBy (OnePoint K) g =
        {Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint g} := by
      ext x
      rw [MulAction.mem_fixedBy, Set.mem_singleton_iff]
      exact hpar.smul_eq_self_iff
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  · intro hnpar
    obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
    have htr_ne : (M : Matrix (Fin 2) (Fin 2) K).trace ^ 2 - 4 ≠ 0 := by
      intro h0
      have hsq : (M : Matrix (Fin 2) (Fin 2) K).trace ^ 2 = 4 := sub_eq_zero.mp h0
      rcases Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four hsq
        with h1 | hpar
      · exact hg h1
      · exact hnpar hpar
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((M : Matrix (Fin 2) (Fin 2) K).trace ^ 2 - 4)
      zero_lt_two
    exact natCard_fixedBy_eq_two_of_isSquare_discr htr_ne ⟨r, by rw [← sq]; exact hr.symm⟩

/-- **Generalized Burnside orbit formula**: for a finite group `G` acting on a finite set `X`
where elements of `S_par` (`1 ∉ S_par`) fix `1` point and all other nontrivial elements fix `2`
points, `2 - (2 + |S_par|) / |G| = ∑ ω, (1 - 1 / |Stab(ω)|)`. -/
theorem burnside_generalized_orbit_formula {G X : Type*} [Group G] [Fintype G] [Finite X]
    [MulAction G X] [Fintype (Quotient (MulAction.orbitRel G X))]
    (S_par : Finset G) (h1_not : (1 : G) ∉ S_par)
    (hfix1 : ∀ g ∈ S_par, Nat.card (MulAction.fixedBy X g) = 1)
    (hfix2 : ∀ g : G, g ≠ 1 → g ∉ S_par → Nat.card (MulAction.fixedBy X g) = 2) :
    (2 : ℚ) - (2 + (S_par.card : ℚ)) / (Fintype.card G : ℚ) =
      ∑ ω : Quotient (MulAction.orbitRel G X),
        (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let Ω := Quotient (MulAction.orbitRel G X)
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := X)
  have h1_card : Fintype.card (MulAction.fixedBy X (1 : G)) = Fintype.card X :=
    Fintype.card_congr ⟨fun x ↦ x.val, fun x ↦ ⟨x, by simp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hSsub : S_par ⊆ Finset.univ.erase (1 : G) := fun g hg ↦
    Finset.mem_erase.mpr ⟨fun h ↦ h1_not (h ▸ hg), Finset.mem_univ g⟩
  have hsum_split : (∑ g : G, Fintype.card (MulAction.fixedBy X g)) + S_par.card =
      Fintype.card X + 2 * (Fintype.card G - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), h1_card]
    have hsplit_er : ∑ g ∈ Finset.univ.erase (1 : G), Fintype.card (MulAction.fixedBy X g) =
        (∑ g ∈ S_par, Fintype.card (MulAction.fixedBy X g)) +
          ∑ g ∈ (Finset.univ.erase (1 : G)) \ S_par, Fintype.card (MulAction.fixedBy X g) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub]
    have hsum1 : ∑ g ∈ S_par, Fintype.card (MulAction.fixedBy X g) = S_par.card := by
      calc ∑ g ∈ S_par, Fintype.card (MulAction.fixedBy X g)
          = ∑ _g ∈ S_par, 1 := Finset.sum_congr rfl fun g hg ↦ by
              rw [← Nat.card_eq_fintype_card]; exact hfix1 g hg
        _ = S_par.card := by simp
    have hsum2 : ∑ g ∈ (Finset.univ.erase (1 : G)) \ S_par,
        Fintype.card (MulAction.fixedBy X g) =
        2 * ((Finset.univ.erase (1 : G)).card - S_par.card) := by
      calc _ = ∑ _g ∈ (Finset.univ.erase (1 : G)) \ S_par, 2 :=
            Finset.sum_congr rfl fun g hg ↦ by
              rw [Finset.mem_sdiff, Finset.mem_erase] at hg
              rw [← Nat.card_eq_fintype_card]; exact hfix2 g hg.1.1 hg.2
        _ = ((Finset.univ.erase (1 : G)) \ S_par).card * 2 := by simp
        _ = 2 * ((Finset.univ.erase (1 : G)).card - S_par.card) := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, mul_comm]
    have hcard_le : S_par.card ≤ Fintype.card G - 1 := by
      simpa [Finset.card_erase_of_mem (Finset.mem_univ (1 : G))] using Finset.card_le_card hSsub
    rw [hsplit_er, hsum1, hsum2, Finset.card_erase_of_mem (Finset.mem_univ (1 : G)),
      Finset.card_univ]
    omega
  have hX_orbits : Fintype.card X = ∑ ω : Ω, Fintype.card (MulAction.orbit G ω.out) := by
    rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits G X), Fintype.card_sigma]
  have hGne : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hcard_eq : (2 : ℚ) * (Fintype.card G : ℚ) - (2 + (S_par.card : ℚ)) =
      (Fintype.card Ω : ℚ) * (Fintype.card G : ℚ) -
        ∑ ω : Ω, (Fintype.card (MulAction.orbit G ω.out) : ℚ) := by
    have hnat : Fintype.card X + 2 * (Fintype.card G - 1) =
        Fintype.card Ω * Fintype.card G + S_par.card := by
      rw [← hsum_split, hburn]
    have hq := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast [Nat.cast_sub (Fintype.card_pos (α := G))] at hq
    have hXq : (Fintype.card X : ℚ) =
        ∑ ω : Ω, (Fintype.card (MulAction.orbit G ω.out) : ℚ) := by
      rw [hX_orbits]; push_cast; rfl
    linarith
  have horb_div : ∀ ω : Ω,
      (Fintype.card (MulAction.orbit G ω.out) : ℚ) / (Fintype.card G : ℚ) =
        1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ) := by
    intro ω
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G ω.out
    rw [← Nat.card_eq_fintype_card (α := MulAction.stabilizer G ω.out)] at hos
    have hstab_ne : (Nat.card (MulAction.stabilizer G ω.out) : ℚ) ≠ 0 := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast (Fintype.card_pos (α := MulAction.stabilizer G ω.out)).ne'
    have hos_q : (Fintype.card (MulAction.orbit G ω.out) : ℚ) *
        (Nat.card (MulAction.stabilizer G ω.out) : ℚ) = (Fintype.card G : ℚ) := by
      exact_mod_cast hos
    field_simp [hGne, hstab_ne]; linarith
  calc (2 : ℚ) - (2 + (S_par.card : ℚ)) / (Fintype.card G : ℚ)
      = ((2 : ℚ) * (Fintype.card G : ℚ) - (2 + (S_par.card : ℚ))) / (Fintype.card G : ℚ) := by
          field_simp [hGne]
    _ = ((Fintype.card Ω : ℚ) * (Fintype.card G : ℚ) -
          ∑ ω : Ω, (Fintype.card (MulAction.orbit G ω.out) : ℚ)) / (Fintype.card G : ℚ) :=
          congrArg (· / (Fintype.card G : ℚ)) hcard_eq
    _ = (Fintype.card Ω : ℚ) - ∑ ω : Ω,
          (Fintype.card (MulAction.orbit G ω.out) : ℚ) / (Fintype.card G : ℚ) := by
          rw [sub_div, mul_div_cancel_right₀ _ hGne, Finset.sum_div]
    _ = (∑ _ω : Ω, (1 : ℚ)) -
          ∑ ω : Ω, 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, horb_div]
    _ = ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) := by
          rw [Finset.sum_sub_distrib]

private theorem card_le_sixty_of_three_reciprocals {N n₁ n₂ n₃ : ℕ}
    (h2₁ : 2 ≤ n₁) (h2₂ : 2 ≤ n₂) (h2₃ : 2 ≤ n₃)
    (hle₁ : n₁ ≤ n₂) (hle₂ : n₂ ≤ n₃) (hNpos : 0 < N) (hneq : N ≠ 2 * n₃)
    (hsum : (1 : ℚ) / n₁ + 1 / n₂ + 1 / n₃ = 1 + 2 / N) :
    N ≤ 60 := by
  have hNne : (N : ℚ) ≠ 0 := by positivity
  have hgt1 : (1 : ℚ) < 1 / n₁ + 1 / n₂ + 1 / n₃ := by
    have : (0 : ℚ) < 2 / N := by positivity
    linarith
  have hn₁ : n₁ = 2 := by
    have hlt : n₁ < 3 := by
      by_contra hge; push Not at hge
      have h1 : (1 : ℚ) / n₁ ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
      have h2 : (1 : ℚ) / n₂ ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hge hle₁))
      have h3 : (1 : ℚ) / n₃ ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num)
          (by exact_mod_cast (le_trans hge (le_trans hle₁ hle₂)))
      linarith
    omega
  subst hn₁
  have hn₂_cases : n₂ = 2 ∨ n₂ = 3 := by
    have hlt : n₂ < 4 := by
      by_contra hge; push Not at hge
      have h2 : (1 : ℚ) / n₂ ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
      have h3 : (1 : ℚ) / n₃ ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hge hle₂))
      have : (1 : ℚ) < 1 / 2 + 1 / n₂ + 1 / n₃ := by simpa using hgt1
      linarith
    omega
  rcases hn₂_cases with rfl | rfl
  · norm_num at hsum
    have hn₃_ne : (n₃ : ℚ) ≠ 0 := by positivity
    have hEq : (N : ℚ) = 2 * (n₃ : ℚ) := by field_simp [hn₃_ne, hNne] at hsum; linarith
    exact absurd (by exact_mod_cast hEq) hneq
  · have hn₃_cases : n₃ = 3 ∨ n₃ = 4 ∨ n₃ = 5 := by
      have hlt : n₃ < 6 := by
        by_contra hge; push Not at hge
        have h3 : (1 : ℚ) / n₃ ≤ 1 / 6 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
        have : (1 : ℚ) < 1 / 2 + 1 / 3 + 1 / n₃ := by simpa using hgt1
        linarith
      omega
    rcases hn₃_cases with rfl | rfl | rfl
    · have : N = 12 := by
        exact_mod_cast
          (show (N : ℚ) = 12 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
      omega
    · have : N = 24 := by
        exact_mod_cast
          (show (N : ℚ) = 24 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
      omega
    · have : N = 60 := by
        exact_mod_cast
          (show (N : ℚ) = 60 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
      omega

/-- **Coprime-order Burnside dichotomy**: if a finite group `G` acts on a finite set `S` such that
every `1 ≠ g ∈ G` fixes exactly `2` points of `S` and every point of `S` has nontrivial stabilizer,
then either `|G| ≤ 60` or some `x ∈ S` has stabilizer of index `≤ 2`. -/
theorem exists_stab_index_le_two_or_card_le_sixty_of_fixedBy_two {G S : Type*}
    [Group G] [Fintype G] [Finite S] [MulAction G S]
    (hS_fix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2)
    (hS_act : ∀ x : S, ∃ g : G, g ≠ 1 ∧ g • x = x) :
    Fintype.card G ≤ 60 ∨ ∃ x : S, (MulAction.stabilizer G x).index ≤ 2 := by
  classical
  by_cases hG60 : Fintype.card G ≤ 60
  · exact Or.inl hG60
  · push Not at hG60
    by_contra hno
    push Not at hno
    let Ω := Quotient (MulAction.orbitRel G S)
    let _ : Fintype Ω := Fintype.ofFinite Ω
    have hform := burnside_generalized_orbit_formula (G := G) (X := S) ∅ (by simp)
      (by simp) (fun g hg _ ↦ hS_fix2 g hg)
    simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hform
    have hstab_ge2 : ∀ ω : Ω, 2 ≤ Nat.card (MulAction.stabilizer G ω.out) := by
      intro ω; obtain ⟨g, hg1, hgx⟩ := hS_act ω.out
      have : Nontrivial (MulAction.stabilizer G ω.out) :=
        ⟨⟨1, one_mem _⟩, ⟨g, hgx⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩
      rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hstab_idx_gt2 : ∀ ω : Ω, 2 < (MulAction.stabilizer G ω.out).index := fun ω ↦ hno.2 ω.out
    have hstab_lt_G : ∀ ω : Ω, Nat.card (MulAction.stabilizer G ω.out) < Fintype.card G := by
      intro ω
      have hmul := Subgroup.card_mul_index (MulAction.stabilizer G ω.out)
      rw [Nat.card_eq_fintype_card (α := G)] at hmul
      have hidx := hstab_idx_gt2 ω
      have hpos : 0 < Nat.card (MulAction.stabilizer G ω.out) := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
      nlinarith
    have hstab_not_half : ∀ ω : Ω,
        Fintype.card G ≠ 2 * Nat.card (MulAction.stabilizer G ω.out) := by
      intro ω h2
      have hmul := Subgroup.card_mul_index (MulAction.stabilizer G ω.out)
      rw [Nat.card_eq_fintype_card (α := G), h2] at hmul
      have hpos : 0 < Nat.card (MulAction.stabilizer G ω.out) := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
      have hidx := hstab_idx_gt2 ω
      nlinarith
    have hΩ_le3 : Fintype.card Ω ≤ 3 := by
      have hsum_ge : (Fintype.card Ω : ℚ) / 2 ≤
          ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) := by
        calc (Fintype.card Ω : ℚ) / 2 = ∑ _ω : Ω, (1 / 2 : ℚ) := by simp [div_eq_mul_inv]
          _ ≤ _ := Finset.sum_le_sum fun ω _ ↦ by
              have h2 : (2 : ℚ) ≤ Nat.card (MulAction.stabilizer G ω.out) := by
                exact_mod_cast hstab_ge2 ω
              linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2]
      have hpos : (0 : ℚ) < 2 / (Fintype.card G : ℚ) := by
        have := Fintype.card_pos (α := G); positivity
      have : Fintype.card Ω < 4 := by exact_mod_cast (show (Fintype.card Ω : ℚ) < 4 by linarith)
      omega
    have hΩ_ge2 : 2 ≤ Fintype.card Ω := by
      have hsum_le : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) ≤
          (Fintype.card Ω : ℚ) := by
        calc _ ≤ ∑ _ω : Ω, (1 : ℚ) := Finset.sum_le_sum fun ω _ ↦ by
              have : (0 : ℚ) < 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ) := by
                have : 0 < Nat.card (MulAction.stabilizer G ω.out) := by
                  rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
                positivity
              linarith
          _ = (Fintype.card Ω : ℚ) := by simp
      have h2div : (2 : ℚ) / (Fintype.card G : ℚ) ≤ 2 / 60 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hG60.le)
      have : 1 < Fintype.card Ω := by exact_mod_cast (show (1 : ℚ) < Fintype.card Ω by linarith)
      omega
    rcases (show Fintype.card Ω = 2 ∨ Fintype.card Ω = 3 by omega) with h2 | h3
    · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h2
      have hsum2 : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) =
          (1 - 1 / (Nat.card (MulAction.stabilizer G (e.symm 0).out) : ℚ)) +
            (1 - 1 / (Nat.card (MulAction.stabilizer G (e.symm 1).out) : ℚ)) := by
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
      rw [hsum2] at hform
      have hlt0 : (1 : ℚ) / Fintype.card G <
          1 / (Nat.card (MulAction.stabilizer G (e.symm 0).out) : ℚ) :=
        one_div_lt_one_div_of_lt
          (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos)
          (by exact_mod_cast hstab_lt_G (e.symm 0))
      have hlt1 : (1 : ℚ) / Fintype.card G <
          1 / (Nat.card (MulAction.stabilizer G (e.symm 1).out) : ℚ) :=
        one_div_lt_one_div_of_lt
          (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos)
          (by exact_mod_cast hstab_lt_G (e.symm 1))
      linarith [show (2 : ℚ) / Fintype.card G = 1 / Fintype.card G + 1 / Fintype.card G by ring]
    · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h3
      set a := Nat.card (MulAction.stabilizer G (e.symm 0).out)
      set b := Nat.card (MulAction.stabilizer G (e.symm 1).out)
      set c := Nat.card (MulAction.stabilizer G (e.symm 2).out)
      have hsum3 : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) =
          3 - (1 / (a : ℚ) + 1 / (b : ℚ) + 1 / (c : ℚ)) := by
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three]; ring
      rw [hsum3] at hform
      have hrecip : (1 : ℚ) / a + 1 / b + 1 / c = 1 + 2 / Fintype.card G := by linarith
      have ha2 : 2 ≤ a := hstab_ge2 (e.symm 0)
      have hb2 : 2 ≤ b := hstab_ge2 (e.symm 1)
      have hc2 : 2 ≤ c := hstab_ge2 (e.symm 2)
      have ha_nh : Fintype.card G ≠ 2 * a := hstab_not_half (e.symm 0)
      have hb_nh : Fintype.card G ≠ 2 * b := hstab_not_half (e.symm 1)
      have hc_nh : Fintype.card G ≠ 2 * c := hstab_not_half (e.symm 2)
      have hle60 : Fintype.card G ≤ 60 := by
        rcases le_total a b with hab | hba
        · rcases le_total b c with hbc | hcb
          · exact card_le_sixty_of_three_reciprocals ha2 hb2 hc2 hab hbc Fintype.card_pos hc_nh
              hrecip
          · rcases le_total a c with hac | hca
            · exact card_le_sixty_of_three_reciprocals ha2 hc2 hb2 hac hcb Fintype.card_pos hb_nh
                (by linarith)
            · exact card_le_sixty_of_three_reciprocals hc2 ha2 hb2 hca hab Fintype.card_pos hb_nh
                (by linarith)
        · rcases le_total a c with hac | hca
          · exact card_le_sixty_of_three_reciprocals hb2 ha2 hc2 hba hac Fintype.card_pos hc_nh
              (by linarith)
          · rcases le_total b c with hbc | hcb
            · exact card_le_sixty_of_three_reciprocals hb2 hc2 ha2 hbc hca Fintype.card_pos ha_nh
                (by linarith)
            · exact card_le_sixty_of_three_reciprocals hc2 hb2 ha2 hcb hba Fintype.card_pos ha_nh
                (by linarith)
      omega

/-- **Parabolic Burnside Diophantine classification**: solves
`n_p * d * Q = s * (n_p * (Q - 2) + 2)` for `Q ≥ 3`, `0 < d ∣ Q - 1`, `Q + 1 ≤ n_p`, and
`2 ≤ s`, yielding either `n_p * d * Q ≤ 60` or `n_p = Q + 1` with `d ∈ {(Q - 1) / 2, Q - 1}`. -/
theorem diophantine_parabolic_burnside {Q d n_p s : ℕ}
    (hQ3 : 3 ≤ Q) (hd_pos : 0 < d) (hd_dvd : d ∣ Q - 1)
    (hnp_ge : Q + 1 ≤ n_p) (hs2 : 2 ≤ s)
    (heq : n_p * d * Q = s * (n_p * (Q - 2) + 2)) :
    n_p * d * Q ≤ 60 ∨ (n_p = Q + 1 ∧ (2 * d = Q - 1 ∨ d = Q - 1)) := by
  have hs_gt_d : d < s := by
    by_contra hle; push Not at hle
    have h1 : s * (n_p * (Q - 2) + 2) ≤ d * (n_p * (Q - 2) + 2) := Nat.mul_le_mul_right _ hle
    have h2 : n_p * d * Q = d * (n_p * Q) := by ring
    have h3 : n_p * (Q - 2) + 2 < n_p * Q := by
      have : n_p * (Q - 2) + 2 * n_p = n_p * Q := by
        zify [show 2 ≤ Q by omega]; ring
      omega
    have h4 : d * (n_p * (Q - 2) + 2) < d * (n_p * Q) := Nat.mul_lt_mul_of_pos_left h3 hd_pos
    omega
  have hdQ_gt : s * (Q - 2) < d * Q := by
    have h1 : s * n_p * (Q - 2) < n_p * d * Q := by
      have : s * (n_p * (Q - 2) + 2) = s * n_p * (Q - 2) + 2 * s := by ring
      omega
    have hnp_pos : 0 < n_p := by omega
    have h2 : n_p * (s * (Q - 2)) < n_p * (d * Q) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have h2d_ge : Q - 1 ≤ 2 * d := by
    have h1 : (d + 1) * (Q - 2) ≤ s * (Q - 2) := Nat.mul_le_mul_right _ hs_gt_d
    have h2 : (d + 1) * (Q - 2) < d * Q := lt_of_le_of_lt h1 hdQ_gt
    zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at h2 ⊢
    linarith
  obtain ⟨m, hm⟩ := hd_dvd
  have hm_cases : m = 1 ∨ m = 2 := by
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have : m = 0 := by omega
      rw [this, mul_zero] at hm; omega
    have hm_lt : m < 3 := by
      by_contra hge; push Not at hge
      have : 3 * d ≤ d * m := by nlinarith
      omega
    omega
  rcases hm_cases with rfl | rfl
  · have hd_eq : d = Q - 1 := by omega
    by_cases hQ3_eq : Q = 3
    · have hd2 : d = 2 := by omega
      have hnp4 : 4 ≤ n_p := by omega
      rw [hQ3_eq, hd2] at heq
      simp only [Nat.reduceSub, mul_one] at heq
      have hs_lt : s < 6 := by nlinarith
      have hs_ge3 : 3 ≤ s := by omega
      have hs_cases : s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases hs_cases with rfl | rfl | rfl
      · omega
      · left; rw [hQ3_eq, hd2]; omega
      · left; rw [hQ3_eq, hd2]; omega
    · have hQ4 : 4 ≤ Q := by omega
      have hs_lt : s < d + 3 := by
        by_contra hge; push Not at hge
        have h1 : (d + 3) * (Q - 2) ≤ s * (Q - 2) := Nat.mul_le_mul_right _ hge
        have h2 : d * Q ≤ (d + 3) * (Q - 2) := by
          zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at hd_eq hQ4 ⊢
          rw [hd_eq]; nlinarith
        omega
      have hs_cases : s = d + 1 ∨ s = d + 2 := by omega
      rcases hs_cases with hs1 | hs2'
      · exfalso
        have hQ_s : s = Q := by omega
        rw [hQ_s, hd_eq] at heq
        zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at heq hnp_ge
        nlinarith
      · right
        have hQ1_s : s = Q + 1 := by omega
        refine ⟨?_, Or.inr hd_eq⟩
        rw [hQ1_s, hd_eq] at heq
        zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at heq ⊢
        nlinarith
  · have h2d_eq : 2 * d = Q - 1 := by omega
    have hs_eq : s = d + 1 := by
      by_contra hne
      have hs_ge : d + 2 ≤ s := by omega
      have h1 : (d + 2) * (Q - 2) ≤ s * (Q - 2) := Nat.mul_le_mul_right _ hs_ge
      have h2 : d * Q ≤ (d + 2) * (Q - 2) := by
        zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at h2d_eq ⊢
        nlinarith
      omega
    right
    refine ⟨?_, Or.inl h2d_eq⟩
    rw [hs_eq] at heq
    zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega] at heq h2d_eq ⊢
    nlinarith

/-- If `p ≥ 3`, `m > 0`, and `d > 0` divides both `p ^ m - 1` and `p ^ n - 1` with
`p ^ m - 1 ≤ 2 * d`, then `m ∣ n`. -/
theorem dvd_of_half_pow_sub_one_dvd {p m n d : ℕ}
    (hp3 : 3 ≤ p) (hm : 0 < m)
    (hd_ge : p ^ m - 1 ≤ 2 * d) (hd_dvd_m : d ∣ p ^ m - 1) (hd_dvd_n : d ∣ p ^ n - 1) :
    m ∣ n := by
  set r := n % m
  set q := n / m
  have hdiv : n = m * q + r := (Nat.div_add_mod n m).symm
  have hr_lt : r < m := Nat.mod_lt n hm
  have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  have hpr1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  have hpow_mod : ∀ t : ℕ, d ∣ p ^ (m * t) - 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : 1 ≤ p ^ (m * t) := Nat.one_le_pow _ p (by omega)
      have h12 : 1 ≤ p ^ (m * t) * p ^ m := Nat.mul_pos h1 hpm1
      have hsplit : p ^ (m * (t + 1)) - 1 =
          p ^ (m * t) * (p ^ m - 1) + (p ^ (m * t) - 1) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
        zify [h1, hpm1, h12]; ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right hd_dvd_m _) ih
  have hd_dvd_r : d ∣ p ^ r - 1 := by
    have hmq1 : 1 ≤ p ^ (m * q) := Nat.one_le_pow _ p (by omega)
    have h12 : 1 ≤ p ^ (m * q) * p ^ r := Nat.mul_pos hmq1 hpr1
    have hsplit : p ^ n - 1 = p ^ r * (p ^ (m * q) - 1) + (p ^ r - 1) := by
      rw [hdiv, pow_add]
      zify [hpr1, hmq1, h12]; ring
    rw [hsplit] at hd_dvd_n
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (hpow_mod q) _)).mp hd_dvd_n
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hpr_gt1 : 1 < p ^ r := one_lt_pow₀ (by omega) hr_ne
    have hd_le : d ≤ p ^ r - 1 := Nat.le_of_dvd (by omega) hd_dvd_r
    have hpow_le : p ^ (r + 1) ≤ p ^ m := Nat.pow_le_pow_right (by omega) hr_lt
    have h3pr : 3 * p ^ r ≤ p ^ m := by
      calc 3 * p ^ r ≤ p * p ^ r := Nat.mul_le_mul_right _ hp3
        _ = p ^ (r + 1) := by rw [pow_succ']
        _ ≤ p ^ m := hpow_le
    omega
  exact Nat.dvd_of_mod_eq_zero hr0

/-- The subfield `{ x ∈ k | x ^ (p ^ m) = x }` of a field `k` of odd prime characteristic `p`. -/
def subfieldFixedByPow (k : Type*) [Field k] (p m : ℕ) [Fact p.Prime] [CharP k p]
    (hodd : Odd (p ^ m)) : Subfield k where
  carrier := { x : k | x ^ (p ^ m) = x }
  zero_mem' := zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
  one_mem' := one_pow _
  add_mem' := by
    intro a b ha hb
    change (a + b) ^ (p ^ m) = a + b
    rw [add_pow_char_pow, ha, hb]
  neg_mem' := by
    intro a ha
    change (-a) ^ (p ^ m) = -a
    rw [hodd.neg_pow, ha]
  mul_mem' := by
    intro a b ha hb
    change (a * b) ^ (p ^ m) = a * b
    rw [mul_pow, ha, hb]
  inv_mem' := by
    intro a ha
    change (a⁻¹) ^ (p ^ m) = a⁻¹
    rw [inv_pow, ha]

/-- Membership criterion for `subfieldFixedByPow`. -/
@[simp, grind =]
theorem mem_subfieldFixedByPow_iff {k : Type*} [Field k] (p m : ℕ) [Fact p.Prime] [CharP k p]
    (hodd : Odd (p ^ m)) {x : k} :
    x ∈ subfieldFixedByPow k p m hodd ↔ x ^ (p ^ m) = x := by
  rfl

/-- If `Nat.card k = p ^ n` and `m ∣ n` (`0 < m`), then `subfieldFixedByPow k p m hodd` has
exact cardinality `p ^ m`. -/
theorem natCard_subfieldFixedByPow {k : Type*} [Field k] [Finite k] (p m n : ℕ)
    [hp : Fact p.Prime] [CharP k p] (hodd : Odd (p ^ m))
    (hcard_k : Nat.card k = p ^ n) (hm_pos : 0 < m) (hmn : m ∣ n) :
    Nat.card (subfieldFixedByPow k p m hodd) = p ^ m := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  set Q := p ^ m
  have hQ_gt1 : 1 < Q := one_lt_pow₀ hp.out.one_lt hm_pos.ne'
  have hle : Nat.card (subfieldFixedByPow k p m hodd) ≤ Q := by
    let P : Polynomial k := Polynomial.X ^ Q - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg (fun f : Polynomial k ↦ f.coeff Q) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
        Polynomial.coeff_zero, hQ_gt1.ne', ↓reduceIte, sub_zero] at hdeg
      exact one_ne_zero hdeg
    have hP_deg : P.natDegree ≤ Q := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X, max_le_iff, le_refl, true_and]
      omega
    have hsub : (Finset.univ.filter fun x : k ↦ x ^ Q = x) ⊆ P.roots.toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, hx.2]
    have hcard_eq : Nat.card (subfieldFixedByPow k p m hodd) =
        (Finset.univ.filter fun x : k ↦ x ^ Q = x).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    rw [hcard_eq]
    calc (Finset.univ.filter fun x : k ↦ x ^ Q = x).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ Q := hP_deg
  have hge : Q ≤ Nat.card (subfieldFixedByPow k p m hodd) := by
    obtain ⟨t, rfl⟩ := hmn
    have hpow_dvd : ∀ s : ℕ, Q - 1 ∣ p ^ (m * s) - 1 := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        have h1 : 1 ≤ p ^ (m * s) := Nat.one_le_pow _ p hp.out.pos
        have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow _ p hp.out.pos
        have h12 : 1 ≤ p ^ (m * s) * p ^ m := Nat.mul_pos h1 hpm1
        have hsplit : p ^ (m * (s + 1)) - 1 = p ^ (m * s) * (Q - 1) + (p ^ (m * s) - 1) := by
          rw [Nat.mul_add, Nat.mul_one, pow_add]
          dsimp only [Q]
          zify [h1, hpm1, h12]; ring
        rw [hsplit]
        exact dvd_add (dvd_mul_left _ _) ih
    have hdvd : Q - 1 ∣ Fintype.card kˣ := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcard_k]
      exact hpow_dvd t
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
    have hord_g : orderOf g = Fintype.card kˣ := by
      rw [← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hg
    obtain ⟨c, hc⟩ := hdvd
    let u : kˣ := g ^ c
    have hord_u : orderOf u = Q - 1 := by
      rw [orderOf_pow, hord_g, hc, Nat.gcd_eq_right (dvd_mul_left c (Q - 1))]
      have hc_pos : 0 < c := by
        by_contra h0; push Not at h0
        have : c = 0 := by omega
        rw [this, mul_zero] at hc
        exact Fintype.card_ne_zero hc
      exact Nat.mul_div_cancel _ hc_pos
    let H : Subgroup kˣ := Subgroup.zpowers u
    have hcard_H : Nat.card H = Q - 1 := by rw [Nat.card_zpowers, hord_u]
    let f : Option H → subfieldFixedByPow k p m hodd
      | Option.none => ⟨0, zero_mem _⟩
      | Option.some x => ⟨(x.val : k), by
          change ((x.val : kˣ) : k) ^ Q = (x.val : k)
          have hpow1 : x.val ^ (Q - 1) = 1 := by
            have hx_ord : orderOf x.val ∣ Q - 1 := by
              rw [← hcard_H, Nat.card_eq_fintype_card]
              have h1 : orderOf x ∣ Fintype.card H := orderOf_dvd_card
              simpa [Subgroup.orderOf_coe] using h1
            exact orderOf_dvd_iff_pow_eq_one.mp hx_ord
          have hQ1 : Q = (Q - 1) + 1 := by omega
          rw [hQ1, pow_succ, ← Units.val_pow_eq_pow_val, hpow1, Units.val_one, one_mul]⟩
    have hf_inj : Function.Injective f := by
      rintro (⟨⟩ | x) (⟨⟩ | y) h
      · rfl
      · exfalso; exact y.val.ne_zero (congrArg Subtype.val h).symm
      · exfalso; exact x.val.ne_zero (congrArg Subtype.val h)
      · congr 1; apply Subtype.ext; apply Units.ext; exact congrArg Subtype.val h
    have hle_opt : Nat.card (Option H) ≤ Nat.card (subfieldFixedByPow k p m hodd) :=
      Nat.card_le_card_of_injective f hf_inj
    have hopt : Nat.card (Option H) = Q := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard_H]
      omega
    omega
  exact le_antisymm hle hge

/-- If every element of `H' ≤ SL(2, k)` fixes a point `x : OnePoint (AlgebraicClosure k)`, then
`H'` is conjugate in `SL(2, AlgebraicClosure k)` to a subgroup of `TauCeti.SL2Borel`. -/
theorem exists_conj_borel_of_fix_onePoint {k : Type*} [Field k]
    [DecidableEq (AlgebraicClosure k)]
    {H' : Subgroup SL(2, k)} {x : OnePoint (AlgebraicClosure k)}
    (hfix : ∀ h ∈ H',
      TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k (AlgebraicClosure k))
        (h : PSL(2, k)) • x = x) :
    ∃ P : SL(2, AlgebraicClosure k),
      ∀ h ∈ H', P * map (algebraMap k (AlgebraicClosure k)) h * P⁻¹ ∈
        TauCeti.SL2Borel (AlgebraicClosure k) := by
  let L := AlgebraicClosure k
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, L) (∞ : OnePoint L) x
  obtain ⟨Q, rfl⟩ := QuotientGroup.mk_surjective σ
  refine ⟨Q⁻¹, fun h hh ↦ ?_⟩
  rw [TauCeti.SL2Borel.mem_iff]
  rw [← Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_inv,
    mul_smul, mul_smul, hσ]
  have hf := hfix h hh
  rw [TauCeti.SpecialLinear.projectiveMap_mk] at hf
  rw [hf, ← hσ, inv_smul_smul]

/-- Pulling back a subgroup `K ≤ H.map π` along the projection `π : SL(2, k) →* PSL(2, k)`
preserves its index inside `H`. -/
theorem relIndex_pullback_from_psl {k : Type*} [Field k]
    (H : Subgroup SL(2, k)) (K : Subgroup (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))) :
    let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
    let H' : Subgroup SL(2, k) :=
      (K.map (Subgroup.subtype (H.map π))).comap π ⊓ H
    H' ≤ H ∧ H'.relIndex H = K.index := by
  intro π H'
  refine ⟨inf_le_right, ?_⟩
  let πH : H →* H.map π :=
    { toFun := fun x ↦ ⟨π x.val, Subgroup.mem_map_of_mem _ x.property⟩
      map_one' := by apply Subtype.ext; exact map_one π
      map_mul' := fun a b ↦ by apply Subtype.ext; exact map_mul π a.val b.val }
  have hsurj : Function.Surjective πH := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hsub_eq : H'.subgroupOf H = K.comap πH := by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_subgroupOf, H', Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
      Subgroup.coe_subtype, hx, and_true, πH, MonoidHom.coe_mk, OneHom.coe_mk]
    exact ⟨fun ⟨y, hyK, hy⟩ ↦ by
      have : y = ⟨π x, Subgroup.mem_map_of_mem _ hx⟩ := Subtype.ext hy
      rwa [← this], fun h ↦ ⟨⟨π x, Subgroup.mem_map_of_mem _ hx⟩, h, rfl⟩⟩
  rw [Subgroup.relIndex, hsub_eq]
  exact Subgroup.index_comap_of_surjective (H := K) hsurj

end ProjectiveLineAndBurnside

end Matrix.SpecialLinearGroup
