module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Lorentzian Angles and Reverse Cauchy–Schwarz in Pseudo-Euclidean Spaces

This module develops two-dimensional causal subspace characterization, the Lorentzian reverse
Cauchy–Schwarz inequality in Minkowski spaces $E_1^m = (\mathbb{R}^m, \langle \cdot, \cdot \rangle)$
with signature $(m - 1, 1)$, and the four canonical Lorentzian angle existence and uniqueness
theorems:

1. Spacelike vectors spanning a spacelike subspace (`Real.cos`, $\theta \in [0, \pi]$).
2. Spacelike vectors spanning a timelike subspace (`Real.cosh`, $\theta > 0$).
3. A spacelike and a timelike vector (`Real.sinh`, $\theta \in \mathbb{R}$ or $\theta \ge 0$).
4. Timelike vectors in $E_1^m$ (`Real.cosh`, $\theta > 0$ when linearly independent).

## Main declarations

- `PseudoEuclidean.gramDet2`, `PseudoEuclidean.IsSpacelikeSubspace2`,
  `PseudoEuclidean.HasTimelikeSpan2`, `PseudoEuclidean.isSpacelikeSubspace2_iff_gramDet2_pos`,
  `PseudoEuclidean.hasTimelikeSpan2_iff_gramDet2_neg_of_spacelike`,
  `PseudoEuclidean.gramDet2_neg_of_isSpacelikeVec_of_isTimelikeVec`.
- `PseudoEuclidean.pos_of_ortho_timelike_pseudoEuclidean`,
  `PseudoEuclidean.gramDet2_nonpos_of_timelike_pseudoEuclidean`,
  `PseudoEuclidean.gramDet2_neg_of_timelike_pseudoEuclidean_iff`,
  `PseudoEuclidean.pseudoEuclideanInner_neg_iff_timeCoord_mul_pos`.
- `PseudoEuclidean.existsUnique_lorentzianAngle_spacelike_spacelike`,
  `PseudoEuclidean.existsUnique_lorentzianAngle_spacelike_timelikeSpan`,
  `PseudoEuclidean.existsUnique_lorentzianAngle_spacelike_timelikeSpan_pos`,
  `PseudoEuclidean.existsUnique_lorentzianAngle_spacelike_timelike`,
  `PseudoEuclidean.existsUnique_lorentzianAngle_spacelike_timelike_nonneg`,
  `PseudoEuclidean.existsUnique_lorentzianAngle_timelike_timelike`,
  `PseudoEuclidean.existsUnique_lorentzianAngle_timelike_timelike_neg`.
- `PseudoEuclidean.exists_lorentzianAngle_witnesses_minkowski3`.

## References

* Ahmet Kazan, Mustafa Altın, *Loxodromes on Twisted Surfaces in Lorentz-Minkowski 3-Space*,
  arXiv:2111.11147 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open LinearMap.BilinForm (isSpacelike_iff isTimelike_iff)

namespace PseudoEuclidean

section GeneralTwoPlane

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)

/-- Two-vector Gram determinant `B a a * B b b - (B a b) ^ 2` for a bilinear form `B`. -/
@[expose] def gramDet2 (a b : V) : ℝ := B a a * B b b - (B a b) ^ 2

/-- Definitional unfolding of `PseudoEuclidean.gramDet2`. -/
theorem gramDet2_def (a b : V) : gramDet2 B a b = B a a * B b b - (B a b) ^ 2 := rfl

/-- Evaluation formula for `PseudoEuclidean.gramDet2`. -/
@[simp, grind =]
theorem gramDet2_apply (a b : V) : gramDet2 B a b = B a a * B b b - (B a b) ^ 2 := rfl

/-- The two-dimensional span of `a` and `b` is strictly spacelike for `B` if every nontrivial
linear combination `c₁ • a + c₂ • b` is spacelike. -/
@[expose] def IsSpacelikeSubspace2 (a b : V) : Prop :=
  ∀ c₁ c₂ : ℝ, (c₁, c₂) ≠ (0, 0) → 0 < B (c₁ • a + c₂ • b) (c₁ • a + c₂ • b)

/-- Definitional unfolding of `PseudoEuclidean.IsSpacelikeSubspace2`. -/
theorem isSpacelikeSubspace2_def (a b : V) :
    IsSpacelikeSubspace2 B a b =
      (∀ c₁ c₂ : ℝ, (c₁, c₂) ≠ (0, 0) → 0 < B (c₁ • a + c₂ • b) (c₁ • a + c₂ • b)) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsSpacelikeSubspace2`. -/
@[simp, grind =]
theorem isSpacelikeSubspace2_iff (a b : V) :
    IsSpacelikeSubspace2 B a b ↔
      ∀ c₁ c₂ : ℝ, (c₁, c₂) ≠ (0, 0) → 0 < B (c₁ • a + c₂ • b) (c₁ • a + c₂ • b) := Iff.rfl

/-- The subspace spanned by `a` and `b` is timelike (contains a timelike vector) for `B`. -/
@[expose] def HasTimelikeSpan2 (a b : V) : Prop :=
  ∃ c₁ c₂ : ℝ, B (c₁ • a + c₂ • b) (c₁ • a + c₂ • b) < 0

/-- Definitional unfolding of `PseudoEuclidean.HasTimelikeSpan2`. -/
theorem hasTimelikeSpan2_def (a b : V) :
    HasTimelikeSpan2 B a b = (∃ c₁ c₂ : ℝ, B (c₁ • a + c₂ • b) (c₁ • a + c₂ • b) < 0) := rfl

/-- Equivalence unfolding `PseudoEuclidean.HasTimelikeSpan2`. -/
@[simp, grind =]
theorem hasTimelikeSpan2_iff (a b : V) :
    HasTimelikeSpan2 B a b ↔ ∃ c₁ c₂ : ℝ, B (c₁ • a + c₂ • b) (c₁ • a + c₂ • b) < 0 := Iff.rfl

private lemma bilin_combo_eq {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (a b : V)
    (c₁ c₂ : ℝ) :
    B (c₁ • a + c₂ • b) (c₁ • a + c₂ • b) =
      c₁ ^ 2 * B a a + 2 * c₁ * c₂ * B a b + c₂ ^ 2 * B b b := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB.eq b a]
  ring

/-- `a` and `b` span a strictly spacelike `2`-plane iff `0 < B a a` and `0 < gramDet2 B a b`. -/
theorem isSpacelikeSubspace2_iff_gramDet2_pos {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (a b : V) :
    IsSpacelikeSubspace2 B a b ↔ 0 < B a a ∧ 0 < gramDet2 B a b := by
  constructor
  · intro hsp
    have haa : 0 < B a a := by
      have h1 := hsp 1 0 (by simp)
      simpa using h1
    refine ⟨haa, ?_⟩
    have hcombo := hsp (-(B a b)) (B a a) (fun h ↦ by
      have h2 := congrArg Prod.snd h
      simp only at h2
      exact haa.ne' h2)
    rw [bilin_combo_eq hB] at hcombo
    have hfac : (-(B a b)) ^ 2 * B a a + 2 * (-(B a b)) * B a a * B a b + (B a a) ^ 2 * B b b =
        B a a * gramDet2 B a b := by rw [gramDet2_def]; ring
    rw [hfac] at hcombo
    exact pos_of_mul_pos_right hcombo haa.le
  · rintro ⟨haa, hdet⟩ c₁ c₂ hc
    rw [bilin_combo_eq hB]
    have hid : B a a * (c₁ ^ 2 * B a a + 2 * c₁ * c₂ * B a b + c₂ ^ 2 * B b b) =
        (c₁ * B a a + c₂ * B a b) ^ 2 + c₂ ^ 2 * gramDet2 B a b := by
      rw [gramDet2_def]; ring
    have hpos : 0 < B a a * (c₁ ^ 2 * B a a + 2 * c₁ * c₂ * B a b + c₂ ^ 2 * B b b) := by
      rw [hid]
      by_cases hc2 : c₂ = 0
      · subst hc2
        have hc1 : c₁ ≠ 0 := fun h0 ↦ hc (Prod.ext h0 rfl)
        have hsq : 0 < (c₁ * B a a) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hc1 haa.ne')
        simpa using hsq
      · have h1 : 0 ≤ (c₁ * B a a + c₂ * B a b) ^ 2 := sq_nonneg _
        have h2 : 0 < c₂ ^ 2 * gramDet2 B a b := mul_pos (sq_pos_of_ne_zero hc2) hdet
        linarith
    exact pos_of_mul_pos_right hpos haa.le

/-- If `a` is nonzero and spacelike, then `span {a, b}` contains a timelike vector iff
`gramDet2 B a b < 0`. -/
theorem hasTimelikeSpan2_iff_gramDet2_neg_of_spacelike {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) {a b : V} (ha : B.IsSpacelike a) (ha0 : a ≠ 0) :
    HasTimelikeSpan2 B a b ↔ gramDet2 B a b < 0 := by
  have haa : 0 < B a a := (isSpacelike_iff.mp ha).resolve_right ha0
  constructor
  · rintro ⟨c₁, c₂, hlt⟩
    rw [bilin_combo_eq hB] at hlt
    have hid : B a a * (c₁ ^ 2 * B a a + 2 * c₁ * c₂ * B a b + c₂ ^ 2 * B b b) =
        (c₁ * B a a + c₂ * B a b) ^ 2 + c₂ ^ 2 * gramDet2 B a b := by
      rw [gramDet2_def]; ring
    have hmul : B a a * (c₁ ^ 2 * B a a + 2 * c₁ * c₂ * B a b + c₂ ^ 2 * B b b) < 0 :=
      mul_neg_of_pos_of_neg haa hlt
    rw [hid] at hmul
    have hsq : 0 ≤ (c₁ * B a a + c₂ * B a b) ^ 2 := sq_nonneg _
    have hc2det : c₂ ^ 2 * gramDet2 B a b < 0 := by linarith
    exact neg_of_mul_neg_right hc2det (sq_nonneg c₂)
  · intro hdet
    refine ⟨-(B a b), B a a, ?_⟩
    rw [bilin_combo_eq hB]
    have hfac : (-(B a b)) ^ 2 * B a a + 2 * (-(B a b)) * B a a * B a b + (B a a) ^ 2 * B b b =
        B a a * gramDet2 B a b := by rw [gramDet2_def]; ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg haa hdet

/-- A nonzero spacelike vector `a` and a timelike vector `b` have negative Gram determinant and
span a timelike `2`-plane. -/
theorem gramDet2_neg_of_isSpacelikeVec_of_isTimelikeVec {B : LinearMap.BilinForm ℝ V} {a b : V}
    (ha : B.IsSpacelike a) (ha0 : a ≠ 0) (hb : B.IsTimelike b) : gramDet2 B a b < 0 := by
  rw [gramDet2_def]
  have haa : 0 < B a a := (isSpacelike_iff.mp ha).resolve_right ha0
  have hbb : B b b < 0 := isTimelike_iff.mp hb
  have hprod : B a a * B b b < 0 := mul_neg_of_pos_of_neg haa hbb
  have hsq : 0 ≤ (B a b) ^ 2 := sq_nonneg _
  linarith

end GeneralTwoPlane

section LorentzMinkowskiReverseCS

private lemma pseudoEuclideanInner_split {m : ℕ} [NeZero m] (u v : Fin m → ℝ) :
    pseudoEuclideanInner m 1 u v =
      (∑ i : Fin (m - 1), u (Fin.castLT i (by omega)) * v (Fin.castLT i (by omega))) -
        u ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ *
          v ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ := by
  rw [pseudoEuclideanInner_apply]
  have hm : m = (m - 1) + 1 := (Nat.sub_add_cancel (NeZero.one_le)).symm
  let e : Fin m ≃ Fin (m - 1 + 1) := finCongr hm
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin (m - 1), ((e.symm i.castSucc : Fin m) : ℕ) = (i : ℕ) := fun i ↦ by
    simp [e]
  have hlast : ((e.symm (Fin.last (m - 1)) : Fin m) : ℕ) = m - 1 := by simp [e]
  have hsum :
      ∑ x : Fin (m - 1),
          (if ((e.symm x.castSucc : Fin m) : ℕ) < m - 1 then (1 : ℝ) else -1) *
            u (e.symm x.castSucc) * v (e.symm x.castSucc) =
        ∑ i : Fin (m - 1), u (Fin.castLT i (by omega)) * v (Fin.castLT i (by omega)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : ((e.symm i.castSucc : Fin m) : ℕ) < m - 1 := by rw [hcast i]; exact i.isLt
    have heq : e.symm i.castSucc = Fin.castLT i (by omega) := Fin.ext (hcast i)
    simp [heq]
  have hterm :
      (if ((e.symm (Fin.last (m - 1)) : Fin m) : ℕ) < m - 1 then (1 : ℝ) else -1) *
          u (e.symm (Fin.last (m - 1))) * v (e.symm (Fin.last (m - 1))) =
        -(u ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ *
          v ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩) := by
    have hnlt : ¬ ((e.symm (Fin.last (m - 1)) : Fin m) : ℕ) < m - 1 := by rw [hlast]; omega
    have heq : e.symm (Fin.last (m - 1)) = ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ :=
      Fin.ext hlast
    simp only [heq, lt_self_iff_false, ↓reduceIte]
    ring
  rw [hsum, hterm, sub_eq_add_neg]

private lemma spatial_cs_sq {m : ℕ} (a b : Fin (m - 1) → ℝ) :
    (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := by
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m - 1))) a b

/-- In Lorentz-Minkowski space `E_1^m` (`m ≥ 1`), any nonzero vector `w` orthogonal to a timelike
vector `a` is strictly spacelike (`0 < pseudoEuclideanInner m 1 w w`). -/
theorem pos_of_ortho_timelike_pseudoEuclidean {m : ℕ} [NeZero m] {a w : Fin m → ℝ}
    (ha : (signedBilinForm (pseudoEuclideanSign m 1)).IsTimelike a)
    (horth : pseudoEuclideanInner m 1 a w = 0) (hw : w ≠ 0) :
    0 < pseudoEuclideanInner m 1 w w := by
  let k : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
  let as : Fin (m - 1) → ℝ := fun i ↦ a (Fin.castLT i (by omega))
  let ws : Fin (m - 1) → ℝ := fun i ↦ w (Fin.castLT i (by omega))
  let A : ℝ := ∑ i, as i ^ 2
  let W : ℝ := ∑ i, ws i ^ 2
  let C : ℝ := ∑ i, as i * ws i
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have haa_eq : pseudoEuclideanInner m 1 a a = A - a k ^ 2 := by
    rw [pseudoEuclideanInner_split]; simp only [A, as, k, sq]
  have hww_eq : pseudoEuclideanInner m 1 w w = W - w k ^ 2 := by
    rw [pseudoEuclideanInner_split]; simp only [W, ws, k, sq]
  have haw_eq : pseudoEuclideanInner m 1 a w = C - a k * w k := by
    rw [pseudoEuclideanInner_split]
  have ha_lt : A < a k ^ 2 := by
    have h1 := isTimelike_iff.mp ha
    change pseudoEuclideanInner m 1 a a < 0 at h1
    linarith [haa_eq]
  have hak_pos : 0 < a k ^ 2 := hA0.trans_lt ha_lt
  have hC_eq : C = a k * w k := sub_eq_zero.mp (haw_eq ▸ horth)
  have hcs : (a k * w k) ^ 2 ≤ A * W := by rw [← hC_eq]; exact spatial_cs_sq as ws
  by_cases hwk : w k = 0
  · have hws_ne : ∃ i : Fin (m - 1), ws i ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hw
      ext j
      by_cases hj : (j : ℕ) < m - 1
      · exact hnone ⟨j, hj⟩
      · have hjk : j = k := Fin.ext (by change (j : ℕ) = m - 1; omega)
        rw [hjk, hwk]; rfl
    obtain ⟨i₀, hi₀⟩ := hws_ne
    have hW_pos : 0 < W := Finset.sum_pos' (fun i _ ↦ sq_nonneg (ws i))
      ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
    rw [hww_eq, hwk, sq, mul_zero, sub_zero]
    exact hW_pos
  · have hwk_pos : 0 < w k ^ 2 := sq_pos_of_ne_zero hwk
    have hW_pos : 0 < W := by
      by_contra hW0'
      have hW_zero : W = 0 := le_antisymm (not_lt.mp hW0') hW0
      rw [hW_zero, mul_zero] at hcs
      have hprod_pos : 0 < (a k * w k) ^ 2 := by rw [mul_pow]; exact mul_pos hak_pos hwk_pos
      linarith
    have hmul_lt : A * W < a k ^ 2 * W := mul_lt_mul_of_pos_right ha_lt hW_pos
    have hlt_sq : a k ^ 2 * w k ^ 2 < a k ^ 2 * W := by
      calc a k ^ 2 * w k ^ 2 = (a k * w k) ^ 2 := by ring
        _ ≤ A * W := hcs
        _ < a k ^ 2 * W := hmul_lt
    have hwk_lt : w k ^ 2 < W := lt_of_mul_lt_mul_left hlt_sq hak_pos.le
    linarith [hww_eq]

private lemma ortho_proj_inner {m : ℕ} (a b : Fin m → ℝ) :
    let t : ℝ := -(pseudoEuclideanInner m 1 a b) / pseudoEuclideanInner m 1 a a
    pseudoEuclideanInner m 1 a (t • a + b) = 0 ∨ pseudoEuclideanInner m 1 a a = 0 := by
  intro t
  by_cases haa : pseudoEuclideanInner m 1 a a = 0
  · exact Or.inr haa
  · left
    change signedInner (pseudoEuclideanSign m 1) a (t • a + b) = 0
    rw [signedInner_add_right, signedInner_smul_right]
    change t * pseudoEuclideanInner m 1 a a + pseudoEuclideanInner m 1 a b = 0
    dsimp only [t]
    field_simp [haa]
    ring

private lemma pseudoEuclidean_ortho_quad {m : ℕ} (a b : Fin m → ℝ)
    (haa : pseudoEuclideanInner m 1 a a ≠ 0) :
    let t : ℝ := -(pseudoEuclideanInner m 1 a b) / pseudoEuclideanInner m 1 a a
    pseudoEuclideanInner m 1 a a * pseudoEuclideanInner m 1 (t • a + b) (t • a + b) =
      gramDet2 (signedBilinForm (pseudoEuclideanSign m 1)) a b := by
  intro t
  change signedInner (pseudoEuclideanSign m 1) a a *
      signedInner (pseudoEuclideanSign m 1) (t • a + b) (t • a + b) =
    signedInner (pseudoEuclideanSign m 1) a a * signedInner (pseudoEuclideanSign m 1) b b -
      (signedInner (pseudoEuclideanSign m 1) a b) ^ 2
  rw [signedInner_add_left, signedInner_add_right, signedInner_add_right,
    signedInner_smul_left, signedInner_smul_left, signedInner_smul_right,
    signedInner_smul_right, signedInner_comm (pseudoEuclideanSign m 1) b a]
  change pseudoEuclideanInner m 1 a a *
      (t * (t * pseudoEuclideanInner m 1 a a) + t * pseudoEuclideanInner m 1 a b +
        (t * pseudoEuclideanInner m 1 a b + pseudoEuclideanInner m 1 b b)) =
    pseudoEuclideanInner m 1 a a * pseudoEuclideanInner m 1 b b -
      (pseudoEuclideanInner m 1 a b) ^ 2
  dsimp only [t]
  field_simp [haa]
  ring

/-- **Reverse Cauchy–Schwarz inequality in Lorentz-Minkowski space `E_1^m`.**
For any timelike vector `a : Fin m → ℝ` and any vector `b : Fin m → ℝ` (`m ≥ 1`),
`gramDet2 (signedBilinForm (pseudoEuclideanSign m 1)) a b ≤ 0`. -/
theorem gramDet2_nonpos_of_timelike_pseudoEuclidean {m : ℕ} [NeZero m] {a : Fin m → ℝ}
    (ha : (signedBilinForm (pseudoEuclideanSign m 1)).IsTimelike a) (b : Fin m → ℝ) :
    gramDet2 (signedBilinForm (pseudoEuclideanSign m 1)) a b ≤ 0 := by
  have haa : pseudoEuclideanInner m 1 a a < 0 := isTimelike_iff.mp ha
  let t : ℝ := -(pseudoEuclideanInner m 1 a b) / pseudoEuclideanInner m 1 a a
  let w : Fin m → ℝ := t • a + b
  have horth : pseudoEuclideanInner m 1 a w = 0 := (ortho_proj_inner a b).resolve_right haa.ne
  have hw_nonneg : 0 ≤ pseudoEuclideanInner m 1 w w := by
    by_cases hw0 : w = 0
    · rw [hw0]; change signedInner _ 0 0 ≥ 0; simp
    · exact (pos_of_ortho_timelike_pseudoEuclidean ha horth hw0).le
  rw [← pseudoEuclidean_ortho_quad a b haa.ne]
  exact mul_nonpos_of_nonpos_of_nonneg haa.le hw_nonneg

/-- Strict reverse Cauchy–Schwarz in `E_1^m`: for timelike `a`, `gramDet2 < 0` iff `a` and `b`
are linearly independent (`∀ c : ℝ, b ≠ c • a`). -/
theorem gramDet2_neg_of_timelike_pseudoEuclidean_iff {m : ℕ} [NeZero m] {a : Fin m → ℝ}
    (ha : (signedBilinForm (pseudoEuclideanSign m 1)).IsTimelike a) (b : Fin m → ℝ) :
    gramDet2 (signedBilinForm (pseudoEuclideanSign m 1)) a b < 0 ↔ ∀ c : ℝ, b ≠ c • a := by
  have haa : pseudoEuclideanInner m 1 a a < 0 := isTimelike_iff.mp ha
  let t : ℝ := -(pseudoEuclideanInner m 1 a b) / pseudoEuclideanInner m 1 a a
  let w : Fin m → ℝ := t • a + b
  have horth : pseudoEuclideanInner m 1 a w = 0 := (ortho_proj_inner a b).resolve_right haa.ne
  constructor
  · intro hlt c hbc
    subst hbc
    rw [gramDet2_def] at hlt
    change signedInner (pseudoEuclideanSign m 1) a a *
        signedInner (pseudoEuclideanSign m 1) (c • a) (c • a) -
        (signedInner (pseudoEuclideanSign m 1) a (c • a)) ^ 2 < 0 at hlt
    rw [signedInner_smul_left, signedInner_smul_right] at hlt
    linarith [hlt]
  · intro hli
    have hw0 : w ≠ 0 := by
      intro hw
      apply hli (-t)
      have h1 : b = -t • a := by
        have hadd : t • a + b = 0 := hw
        simpa [neg_smul] using eq_neg_of_add_eq_zero_right hadd
      exact h1
    have hw_pos : 0 < pseudoEuclideanInner m 1 w w :=
      pos_of_ortho_timelike_pseudoEuclidean ha horth hw0
    rw [← pseudoEuclidean_ortho_quad a b haa.ne]
    exact mul_neg_of_neg_of_pos haa hw_pos

/-- Two timelike vectors `a, b` in `E_1^m` lie in the same time-cone (`0 < a_{m-1} * b_{m-1}`)
if and only if `pseudoEuclideanInner m 1 a b < 0`. -/
theorem pseudoEuclideanInner_neg_iff_timeCoord_mul_pos {m : ℕ} [NeZero m] {a b : Fin m → ℝ}
    (ha : (signedBilinForm (pseudoEuclideanSign m 1)).IsTimelike a)
    (hb : (signedBilinForm (pseudoEuclideanSign m 1)).IsTimelike b) :
    pseudoEuclideanInner m 1 a b < 0 ↔
      0 < a ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ *
        b ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ := by
  let k : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
  let as : Fin (m - 1) → ℝ := fun i ↦ a (Fin.castLT i (by omega))
  let bs : Fin (m - 1) → ℝ := fun i ↦ b (Fin.castLT i (by omega))
  let A : ℝ := ∑ i, as i ^ 2
  let B : ℝ := ∑ i, bs i ^ 2
  let C : ℝ := ∑ i, as i * bs i
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have haa_eq : pseudoEuclideanInner m 1 a a = A - a k ^ 2 := by
    rw [pseudoEuclideanInner_split]; simp only [A, as, k, sq]
  have hbb_eq : pseudoEuclideanInner m 1 b b = B - b k ^ 2 := by
    rw [pseudoEuclideanInner_split]; simp only [B, bs, k, sq]
  have hab_eq : pseudoEuclideanInner m 1 a b = C - a k * b k := by
    rw [pseudoEuclideanInner_split]
  have ha_lt : A < a k ^ 2 := by
    have h1 := isTimelike_iff.mp ha
    change pseudoEuclideanInner m 1 a a < 0 at h1
    linarith [haa_eq]
  have hb_lt : B < b k ^ 2 := by
    have h1 := isTimelike_iff.mp hb
    change pseudoEuclideanInner m 1 b b < 0 at h1
    linarith [hbb_eq]
  have hCsq : C ^ 2 < (a k * b k) ^ 2 := by
    have hcs : C ^ 2 ≤ A * B := spatial_cs_sq as bs
    have hAB : A * B < a k ^ 2 * b k ^ 2 := by
      have h1 : A * B ≤ a k ^ 2 * B := mul_le_mul_of_nonneg_right ha_lt.le hB0
      have h2 : a k ^ 2 * B < a k ^ 2 * b k ^ 2 :=
        mul_lt_mul_of_pos_left hb_lt (hA0.trans_lt ha_lt)
      exact h1.trans_lt h2
    calc C ^ 2 ≤ A * B := hcs
      _ < a k ^ 2 * b k ^ 2 := hAB
      _ = (a k * b k) ^ 2 := by ring
  have hCabs : |C| < |a k * b k| :=
    abs_lt.mpr (abs_lt_of_sq_lt_sq' (by simpa only [sq_abs] using hCsq) (abs_nonneg _))
  rw [hab_eq]
  rcases abs_cases C with ⟨hC, _⟩ | ⟨hC, _⟩ <;>
    rcases abs_cases (a k * b k) with ⟨hab, hpos⟩ | ⟨hab, hneg⟩
  · constructor <;> intro h <;> linarith [hCabs]
  · constructor <;> intro h <;> linarith [hCabs]
  · constructor <;> intro h <;> linarith [hCabs]
  · constructor <;> intro h <;> linarith [hCabs]

end LorentzMinkowskiReverseCS

section LorentzianAngles

/-- **Lorentzian angle (spacelike vectors spanning a spacelike plane):**
if `a` and `b` are nonzero spacelike vectors in `(Fin m → ℝ, signedInner ε)` with
`0 ≤ gramDet2 (signedBilinForm ε) a b` (in particular when `IsSpacelikeSubspace2`), there is a
unique angle `θ ∈ Set.Icc 0 Real.pi` with
`signedInner ε a b = signedNorm ε a * signedNorm ε b * Real.cos θ`. -/
theorem existsUnique_lorentzianAngle_spacelike_spacelike {m : ℕ} {ε a b : Fin m → ℝ}
    (ha : (signedBilinForm ε).IsSpacelike a) (ha0 : a ≠ 0)
    (hb : (signedBilinForm ε).IsSpacelike b) (hb0 : b ≠ 0)
    (hdet : 0 ≤ gramDet2 (signedBilinForm ε) a b) :
    ∃! θ : ℝ, θ ∈ Set.Icc 0 Real.pi ∧
      signedInner ε a b = signedNorm ε a * signedNorm ε b * Real.cos θ := by
  have haa : 0 < signedInner ε a a := (isSpacelike_iff.mp ha).resolve_right ha0
  have hbb : 0 < signedInner ε b b := (isSpacelike_iff.mp hb).resolve_right hb0
  have hna : 0 < signedNorm ε a := by rw [signedNorm_pos_iff]; exact haa.ne'
  have hnb : 0 < signedNorm ε b := by rw [signedNorm_pos_iff]; exact hbb.ne'
  have hnab : 0 < signedNorm ε a * signedNorm ε b := mul_pos hna hnb
  have hsq_le : (signedInner ε a b) ^ 2 ≤ (signedNorm ε a * signedNorm ε b) ^ 2 := by
    rw [mul_pow, sq_signedNorm, sq_signedNorm, abs_of_pos haa, abs_of_pos hbb]
    rw [gramDet2_def] at hdet
    change signedInner ε a a * signedInner ε b b - (signedInner ε a b) ^ 2 ≥ 0 at hdet
    linarith
  have habs_le : |signedInner ε a b / (signedNorm ε a * signedNorm ε b)| ≤ 1 := by
    rw [abs_div, abs_of_pos hnab, div_le_one hnab]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hnab.le)
  have hbounds := abs_le.mp habs_le
  refine ⟨Real.arccos (signedInner ε a b / (signedNorm ε a * signedNorm ε b)),
    ⟨⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩, ?_⟩
  · rw [Real.cos_arccos hbounds.1 hbounds.2, mul_div_cancel₀ _ hnab.ne']
  · rintro θ ⟨hθ, heq⟩
    have hcos : Real.cos θ = signedInner ε a b / (signedNorm ε a * signedNorm ε b) := by
      field_simp [hnab.ne']; linarith
    rw [← hcos, Real.arccos_cos hθ.1 hθ.2]

/-- **Lorentzian angle (spacelike vectors spanning a timelike plane):**
if `a` and `b` are nonzero spacelike vectors and span a timelike plane (`HasTimelikeSpan2`), there
is a unique `θ > 0` satisfying
`|signedInner ε a b| = signedNorm ε a * signedNorm ε b * Real.cosh θ`. -/
theorem existsUnique_lorentzianAngle_spacelike_timelikeSpan {m : ℕ} {ε a b : Fin m → ℝ}
    (ha : (signedBilinForm ε).IsSpacelike a) (ha0 : a ≠ 0)
    (hb : (signedBilinForm ε).IsSpacelike b) (hb0 : b ≠ 0)
    (htim : HasTimelikeSpan2 (signedBilinForm ε) a b) :
    ∃! θ : ℝ, 0 < θ ∧
      |signedInner ε a b| = signedNorm ε a * signedNorm ε b * Real.cosh θ := by
  have haa : 0 < signedInner ε a a := (isSpacelike_iff.mp ha).resolve_right ha0
  have hbb : 0 < signedInner ε b b := (isSpacelike_iff.mp hb).resolve_right hb0
  have hna : 0 < signedNorm ε a := by rw [signedNorm_pos_iff]; exact haa.ne'
  have hnb : 0 < signedNorm ε b := by rw [signedNorm_pos_iff]; exact hbb.ne'
  have hnab : 0 < signedNorm ε a * signedNorm ε b := mul_pos hna hnb
  have hdet : gramDet2 (signedBilinForm ε) a b < 0 :=
    (hasTimelikeSpan2_iff_gramDet2_neg_of_spacelike (isSymm_signedBilinForm ε) ha ha0).mp htim
  have hlt_sq : (signedNorm ε a * signedNorm ε b) ^ 2 < (signedInner ε a b) ^ 2 := by
    rw [mul_pow, sq_signedNorm, sq_signedNorm, abs_of_pos haa, abs_of_pos hbb]
    rw [gramDet2_def] at hdet
    change signedInner ε a a * signedInner ε b b - (signedInner ε a b) ^ 2 < 0 at hdet
    linarith
  have hgt_one : 1 < |signedInner ε a b| / (signedNorm ε a * signedNorm ε b) := by
    rw [one_lt_div hnab]
    have h1 : (signedNorm ε a * signedNorm ε b) ^ 2 < |signedInner ε a b| ^ 2 := by
      rw [sq_abs]; exact hlt_sq
    nlinarith [abs_nonneg (signedInner ε a b)]
  refine ⟨Real.arcosh (|signedInner ε a b| / (signedNorm ε a * signedNorm ε b)),
    ⟨Real.arcosh_pos hgt_one, ?_⟩, ?_⟩
  · rw [Real.cosh_arcosh hgt_one.le, mul_div_cancel₀ _ hnab.ne']
  · rintro θ ⟨hθ, heq⟩
    have hcosh : Real.cosh θ = |signedInner ε a b| / (signedNorm ε a * signedNorm ε b) := by
      field_simp [hnab.ne']; linarith
    rw [← hcosh, Real.arcosh_cosh hθ.le]

/-- Signed variant of `existsUnique_lorentzianAngle_spacelike_timelikeSpan` when
`0 < signedInner ε a b`. -/
theorem existsUnique_lorentzianAngle_spacelike_timelikeSpan_pos {m : ℕ} {ε a b : Fin m → ℝ}
    (ha : (signedBilinForm ε).IsSpacelike a)
    (hb : (signedBilinForm ε).IsSpacelike b)
    (htim : HasTimelikeSpan2 (signedBilinForm ε) a b)
    (hpos : 0 < signedInner ε a b) :
    ∃! θ : ℝ, 0 < θ ∧
      signedInner ε a b = signedNorm ε a * signedNorm ε b * Real.cosh θ := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at hpos
  have hb0 : b ≠ 0 := by rintro rfl; simp at hpos
  have h := existsUnique_lorentzianAngle_spacelike_timelikeSpan ha ha0 hb hb0 htim
  rw [abs_of_pos hpos] at h
  exact h

/-- **Lorentzian angle (spacelike vector and timelike vector, signed):**
for nonzero spacelike `a` and timelike `b`, there exists a unique `θ : ℝ` satisfying
`signedInner ε a b = signedNorm ε a * signedNorm ε b * Real.sinh θ`. -/
theorem existsUnique_lorentzianAngle_spacelike_timelike {m : ℕ} {ε a b : Fin m → ℝ}
    (ha : (signedBilinForm ε).IsSpacelike a) (ha0 : a ≠ 0)
    (hb : (signedBilinForm ε).IsTimelike b) :
    ∃! θ : ℝ, signedInner ε a b = signedNorm ε a * signedNorm ε b * Real.sinh θ := by
  have hna : 0 < signedNorm ε a := by
    rw [signedNorm_pos_iff]; exact ((isSpacelike_iff.mp ha).resolve_right ha0).ne'
  have hnb : 0 < signedNorm ε b := by
    rw [signedNorm_pos_iff]; exact (isTimelike_iff.mp hb).ne
  have hnab : 0 < signedNorm ε a * signedNorm ε b := mul_pos hna hnb
  refine ⟨Real.arsinh (signedInner ε a b / (signedNorm ε a * signedNorm ε b)), ?_, ?_⟩
  · dsimp only
    rw [Real.sinh_arsinh, mul_div_cancel₀ _ hnab.ne']
  · intro θ heq
    have hsinh : Real.sinh θ = signedInner ε a b / (signedNorm ε a * signedNorm ε b) := by
      field_simp [hnab.ne']; linarith
    rw [← hsinh, Real.arsinh_sinh]

/-- Nonnegative magnitude variant of `existsUnique_lorentzianAngle_spacelike_timelike`:
there is a unique `θ ≥ 0` satisfying
`|signedInner ε a b| = signedNorm ε a * signedNorm ε b * Real.sinh θ`. -/
theorem existsUnique_lorentzianAngle_spacelike_timelike_nonneg {m : ℕ} {ε a b : Fin m → ℝ}
    (ha : (signedBilinForm ε).IsSpacelike a) (ha0 : a ≠ 0)
    (hb : (signedBilinForm ε).IsTimelike b) :
    ∃! θ : ℝ, 0 ≤ θ ∧
      |signedInner ε a b| = signedNorm ε a * signedNorm ε b * Real.sinh θ := by
  have hna : 0 < signedNorm ε a := by
    rw [signedNorm_pos_iff]; exact ((isSpacelike_iff.mp ha).resolve_right ha0).ne'
  have hnb : 0 < signedNorm ε b := by
    rw [signedNorm_pos_iff]; exact (isTimelike_iff.mp hb).ne
  have hnab : 0 < signedNorm ε a * signedNorm ε b := mul_pos hna hnb
  have hnn : 0 ≤ |signedInner ε a b| / (signedNorm ε a * signedNorm ε b) :=
    div_nonneg (abs_nonneg _) hnab.le
  refine ⟨Real.arsinh (|signedInner ε a b| / (signedNorm ε a * signedNorm ε b)),
    ⟨Real.arsinh_nonneg_iff.mpr hnn, ?_⟩, ?_⟩
  · rw [Real.sinh_arsinh, mul_div_cancel₀ _ hnab.ne']
  · rintro θ ⟨_, heq⟩
    have hsinh : Real.sinh θ = |signedInner ε a b| / (signedNorm ε a * signedNorm ε b) := by
      field_simp [hnab.ne']; linarith
    rw [← hsinh, Real.arsinh_sinh]

/-- **Lorentzian angle (timelike vectors in `E_1^m`, magnitude form):**
if `a` and `b` are linearly independent timelike vectors in `E_1^m` (`m ≥ 1`), there is a unique
`θ > 0` satisfying
`|pseudoEuclideanInner m 1 a b| = signedNorm _ a * signedNorm _ b * Real.cosh θ`. -/
theorem existsUnique_lorentzianAngle_timelike_timelike {m : ℕ} [NeZero m] {a b : Fin m → ℝ}
    (ha : (signedBilinForm (pseudoEuclideanSign m 1)).IsTimelike a)
    (hb : (signedBilinForm (pseudoEuclideanSign m 1)).IsTimelike b)
    (hli : ∀ c : ℝ, b ≠ c • a) :
    ∃! θ : ℝ, 0 < θ ∧
      |pseudoEuclideanInner m 1 a b| =
        signedNorm (pseudoEuclideanSign m 1) a *
          signedNorm (pseudoEuclideanSign m 1) b * Real.cosh θ := by
  have haa : pseudoEuclideanInner m 1 a a < 0 := isTimelike_iff.mp ha
  have hbb : pseudoEuclideanInner m 1 b b < 0 := isTimelike_iff.mp hb
  have hna : 0 < signedNorm (pseudoEuclideanSign m 1) a := by
    rw [signedNorm_pos_iff]; exact haa.ne
  have hnb : 0 < signedNorm (pseudoEuclideanSign m 1) b := by
    rw [signedNorm_pos_iff]; exact hbb.ne
  have hnab : 0 < signedNorm (pseudoEuclideanSign m 1) a * signedNorm (pseudoEuclideanSign m 1) b :=
    mul_pos hna hnb
  have hdet : gramDet2 (signedBilinForm (pseudoEuclideanSign m 1)) a b < 0 :=
    (gramDet2_neg_of_timelike_pseudoEuclidean_iff ha b).mpr hli
  have hlt_sq : (signedNorm (pseudoEuclideanSign m 1) a *
      signedNorm (pseudoEuclideanSign m 1) b) ^ 2 < (pseudoEuclideanInner m 1 a b) ^ 2 := by
    rw [mul_pow, sq_signedNorm, sq_signedNorm]
    change |pseudoEuclideanInner m 1 a a| * |pseudoEuclideanInner m 1 b b| <
      (pseudoEuclideanInner m 1 a b) ^ 2
    rw [abs_of_neg haa, abs_of_neg hbb]
    rw [gramDet2_def] at hdet
    change pseudoEuclideanInner m 1 a a * pseudoEuclideanInner m 1 b b -
      (pseudoEuclideanInner m 1 a b) ^ 2 < 0 at hdet
    linarith
  have hgt_one : 1 < |pseudoEuclideanInner m 1 a b| /
      (signedNorm (pseudoEuclideanSign m 1) a * signedNorm (pseudoEuclideanSign m 1) b) := by
    rw [one_lt_div hnab]
    have h1 : (signedNorm (pseudoEuclideanSign m 1) a *
        signedNorm (pseudoEuclideanSign m 1) b) ^ 2 < |pseudoEuclideanInner m 1 a b| ^ 2 := by
      rw [sq_abs]; exact hlt_sq
    nlinarith [abs_nonneg (pseudoEuclideanInner m 1 a b)]
  refine ⟨Real.arcosh (|pseudoEuclideanInner m 1 a b| /
      (signedNorm (pseudoEuclideanSign m 1) a * signedNorm (pseudoEuclideanSign m 1) b)),
    ⟨Real.arcosh_pos hgt_one, ?_⟩, ?_⟩
  · rw [Real.cosh_arcosh hgt_one.le, mul_div_cancel₀ _ hnab.ne']
  · rintro θ ⟨hθ, heq⟩
    have hcosh : Real.cosh θ = |pseudoEuclideanInner m 1 a b| /
        (signedNorm (pseudoEuclideanSign m 1) a * signedNorm (pseudoEuclideanSign m 1) b) := by
      field_simp [hnab.ne']; linarith
    rw [← hcosh, Real.arcosh_cosh hθ.le]

/-- Same-time-cone variant of `existsUnique_lorentzianAngle_timelike_timelike`:
when `pseudoEuclideanInner m 1 a b < 0`, there is a unique `θ > 0` satisfying
`pseudoEuclideanInner m 1 a b = - (signedNorm _ a * signedNorm _ b * Real.cosh θ)`. -/
theorem existsUnique_lorentzianAngle_timelike_timelike_neg {m : ℕ} [NeZero m] {a b : Fin m → ℝ}
    (ha : (signedBilinForm (pseudoEuclideanSign m 1)).IsTimelike a)
    (hb : (signedBilinForm (pseudoEuclideanSign m 1)).IsTimelike b)
    (hli : ∀ c : ℝ, b ≠ c • a) (hneg : pseudoEuclideanInner m 1 a b < 0) :
    ∃! θ : ℝ, 0 < θ ∧
      pseudoEuclideanInner m 1 a b =
        -(signedNorm (pseudoEuclideanSign m 1) a *
          signedNorm (pseudoEuclideanSign m 1) b * Real.cosh θ) := by
  have h := existsUnique_lorentzianAngle_timelike_timelike ha hb hli
  rw [abs_of_neg hneg] at h
  refine h.imp fun θ hθ ↦ ?_
  dsimp only at hθ ⊢
  constructor
  · exact ⟨hθ.1.1, by linarith [hθ.1.2]⟩
  · intro θ' hθ'
    exact hθ.2 θ' ⟨hθ'.1, by linarith [hθ'.2]⟩

end LorentzianAngles

section Minkowski3Witnesses

/-- Concrete causal/angle witnesses in `E_1^3` (`pseudoEuclideanSign 3 1`):
orthogonal spacelike vectors (`θ = π / 2`), spacelike vectors spanning a timelike plane, and
linearly independent timelike vectors in the same time-cone. -/
theorem exists_lorentzianAngle_witnesses_minkowski3 :
    (∃ a b : Fin 3 → ℝ,
      (signedBilinForm (pseudoEuclideanSign 3 1)).IsSpacelike a ∧ a ≠ 0 ∧
      (signedBilinForm (pseudoEuclideanSign 3 1)).IsSpacelike b ∧ b ≠ 0 ∧
      IsSpacelikeSubspace2 (signedBilinForm (pseudoEuclideanSign 3 1)) a b ∧
      pseudoEuclideanInner 3 1 a b = 0) ∧
    (∃ a b : Fin 3 → ℝ,
      (signedBilinForm (pseudoEuclideanSign 3 1)).IsSpacelike a ∧ a ≠ 0 ∧
      (signedBilinForm (pseudoEuclideanSign 3 1)).IsSpacelike b ∧ b ≠ 0 ∧
      HasTimelikeSpan2 (signedBilinForm (pseudoEuclideanSign 3 1)) a b) ∧
    (∃ a b : Fin 3 → ℝ,
      (signedBilinForm (pseudoEuclideanSign 3 1)).IsTimelike a ∧
      (signedBilinForm (pseudoEuclideanSign 3 1)).IsTimelike b ∧
      (∀ c : ℝ, b ≠ c • a) ∧
      pseudoEuclideanInner 3 1 a b < 0) := by
  refine ⟨⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨![2, 0, 1], ![2, 0, -1], ?_, ?_, ?_, ?_, ?_⟩,
    ⟨![0, 0, 1], ![1, 0, 2], ?_, ?_, ?_, ?_⟩⟩
  · simp [isSpacelike_iff, Fin.sum_univ_three]
  · intro h; have h0 := congr_fun h 0; simp at h0
  · simp [isSpacelike_iff, Fin.sum_univ_three]
  · intro h; have h1 := congr_fun h 1; simp at h1
  · rw [isSpacelikeSubspace2_iff_gramDet2_pos (isSymm_signedBilinForm _)]
    simp [Fin.sum_univ_three]
  · simp [pseudoEuclideanInner_apply, Fin.sum_univ_three]
  · rw [isSpacelike_iff]; left; simp [Fin.sum_univ_three]; norm_num
  · intro h; have h0 := congr_fun h 0; norm_num at h0
  · rw [isSpacelike_iff]; left; simp [Fin.sum_univ_three]; norm_num
  · intro h; have h0 := congr_fun h 0; norm_num at h0
  · refine ⟨1, -1, ?_⟩
    simp only [signedBilinForm_apply, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      pseudoEuclideanSign_apply]
    norm_num
  · simp [isTimelike_iff, Fin.sum_univ_three]
  · simp [isTimelike_iff, Fin.sum_univ_three]; norm_num
  · intro c hc
    have h0 := congr_fun hc 0
    simp at h0
  · simp [pseudoEuclideanInner_apply, Fin.sum_univ_three]

end Minkowski3Witnesses

end PseudoEuclidean
