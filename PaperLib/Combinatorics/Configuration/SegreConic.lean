module

public import PaperLib.Combinatorics.Design.ProjectiveArc.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Arcs, Segre's Lemma of Tangents, and Segre's Theorem in `PG(2, p)`

This module develops projective arcs in `PG(2, p)` for odd primes `p` (bridged to the canonical
`PaperLib.Projectivization.IsProjectiveArc` predicate), proves Segre's Lemma of Tangents for
both `(p + 1)`-arcs and `p`-arcs, proves Segre's theorem characterizing every `(p + 1)`-arc as a
smooth conic, and proves that every `5`-arc in `PG(2, p)` (`p ≥ 5`) extends to a `6`-arc. All
theorems are proved under standard Lean axioms.

## Main declarations

- `Configuration.IsProjectiveArc`, `Configuration.isProjectiveArc_iff_projectivization`,
  `Configuration.IsArcTangentLine`, `Configuration.tangents`,
  `Configuration.card_tangents_of_isProjectiveArc`.
- `Configuration.segre_lemma_of_tangents_card_add_one`,
  `Configuration.segre_lemma_of_tangents_card`.
- `Configuration.exists_smooth_conic_eq_of_isProjectiveArc_card_add_one`.
- `Configuration.exists_extend_isProjectiveArc_of_card_five`,
  `Configuration.exists_extend_isProjectiveArc_five`.

## Formalization notes

None.
-/

public section

namespace Configuration

open scoped LinearAlgebra.Projectivization

private lemma det_rows_fin3 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    Matrix.det (Matrix.of ![u, v, w]) = (u 1 * v 2 - u 2 * v 1) * w 0 +
      (u 2 * v 0 - u 0 * v 2) * w 1 + (u 0 * v 1 - u 1 * v 0) * w 2 := by
  rw [Matrix.det_fin_three]; simp; ring

private lemma exists_unit_smul_of_cross_zero {K : Type*} [Field K] {u v : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hdet : ∀ w : Fin 3 → K, Matrix.det (Matrix.of ![u, v, w]) = 0) :
    ∃ a : Kˣ, a • u = v := by
  have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [det_rows_fin3] using hdet ![1, 0, 0]
  have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [det_rows_fin3] using hdet ![0, 1, 0]
  have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [det_rows_fin3] using hdet ![0, 0, 1]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hrel : ∀ k : Fin 3, u j * v k = v j * u k := fun k ↦ by
    fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | ring | linear_combination hc0 | linear_combination -hc0 |
        linear_combination hc1 | linear_combination -hc1 |
        linear_combination hc2 | linear_combination -hc2
  have hvj : v j ≠ 0 := fun h0 ↦ hv (funext fun k ↦ by
    have hk := hrel k; rw [h0, zero_mul] at hk; exact (mul_eq_zero.mp hk).resolve_left hj)
  refine ⟨Units.mk0 (v j / u j) (div_ne_zero hvj hj), funext fun k ↦ ?_⟩
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
  rw [div_mul_eq_mul_div, div_eq_iff hj]; linear_combination -hrel k

private lemma exists_gl_mulVec_last {K : Type*} [Field K] {O : Fin 3 → K} (hO : O ≠ 0) :
    ∃ B : Matrix.GeneralLinearGroup (Fin 3) K, B.val.mulVec ![0, 0, 1] = O := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hO; fin_cases i
  · exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 0, O 0; 1, 0, O 1; 0, 1, O 2]
      (by simpa [Matrix.det_fin_three] using hi),
      by ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0, O 0; 0, 0, O 1; 0, 1, O 2]
      (by simpa [Matrix.det_fin_three] using hi),
      by ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0, O 0; 0, 1, O 1; 0, 0, O 2]
      (by simpa [Matrix.det_fin_three] using hi),
      by ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩

/-! ### Part 1: Projective Arcs and Segre's Lemma of Tangents in `PG(2, p)` -/

section ProjectiveArcs

/-- A finite set `S` of points in `PG(2, p)` is a projective arc if no three distinct points of
`S` are collinear, i.e., their homogeneous coordinate representatives have nonzero determinant. -/
def IsProjectiveArc {p : ℕ} [Fact p.Prime] (S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))) : Prop :=
  ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ P₃ ∈ S,
    P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ → Matrix.det ![P₁.rep, P₂.rep, P₃.rep] ≠ 0

theorem isProjectiveArc_def {p : ℕ} [Fact p.Prime] (S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))) :
    IsProjectiveArc S = (∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ P₃ ∈ S,
      P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ → Matrix.det ![P₁.rep, P₂.rep, P₃.rep] ≠ 0) := by rfl

@[simp] theorem isProjectiveArc_iff {p : ℕ} [Fact p.Prime]
    {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))} :
    IsProjectiveArc S ↔ ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ P₃ ∈ S,
      P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ → Matrix.det ![P₁.rep, P₂.rep, P₃.rep] ≠ 0 := by rfl

/-- Equivalence between `Configuration.IsProjectiveArc S` (for `3 ≤ S.card`) and the canonical
hyperplane-incidence predicate
`PaperLib.Projectivization.IsProjectiveArc (S : Set _) S.card 2`. -/
theorem isProjectiveArc_iff_projectivization {p : ℕ} [Fact p.Prime]
    {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))} (hcard : 3 ≤ S.card) :
    IsProjectiveArc S ↔
      PaperLib.Projectivization.IsProjectiveArc
        (S : Set (ℙ (ZMod p) (Fin 3 → ZMod p))) S.card 2 := by
  classical
  have hfin3 : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := Module.finrank_fin_fun (ZMod p)
  rw [PaperLib.Projectivization.isProjectiveArc_iff, hfin3, Set.ncard_coe_finset]
  constructor
  · intro hS
    have hle2 : ∀ H : Projectivization.Subspace (ZMod p) (Fin 3 → ZMod p),
        PaperLib.Projectivization.IsProjectiveHyperplane H →
          ((S : Set (ℙ (ZMod p) (Fin 3 → ZMod p))) ∩
            (H : Set (ℙ (ZMod p) (Fin 3 → ZMod p)))).ncard ≤ 2 := by
      intro H hH
      have hHdim : Module.finrank (ZMod p) H.submodule = 2 := by
        have := hH.finrank_submodule; rw [hfin3] at this; omega
      let T : Finset (ℙ (ZMod p) (Fin 3 → ZMod p)) := S.filter (· ∈ H)
      have hTeq : ((S : Set (ℙ (ZMod p) (Fin 3 → ZMod p))) ∩
          (H : Set (ℙ (ZMod p) (Fin 3 → ZMod p)))).ncard = T.card := by
        rw [show ((S : Set (ℙ (ZMod p) (Fin 3 → ZMod p))) ∩
            (H : Set (ℙ (ZMod p) (Fin 3 → ZMod p)))) = (T : Set _) by
          ext P; simp [T], Set.ncard_coe_finset]
      rw [hTeq]
      by_contra hgt
      have h3 : 2 < T.card := by omega
      obtain ⟨P₁, h1, P₂, h2, P₃, h3', h12, h13, h23⟩ := Finset.two_lt_card.mp h3
      have hrep : ∀ P ∈ T, P.rep ∈ H.submodule := fun P hP ↦ by
        rw [Projectivization.Subspace.mem_submodule_iff H P.rep_ne_zero, Projectivization.mk_rep]
        exact (Finset.mem_filter.mp hP).2
      let f : Fin 3 → H.submodule :=
        ![⟨P₁.rep, hrep P₁ h1⟩, ⟨P₂.rep, hrep P₂ h2⟩, ⟨P₃.rep, hrep P₃ h3'⟩]
      have hnotli : ¬ LinearIndependent (ZMod p) f := fun hli ↦ by
        have hle := hli.fintype_card_le_finrank
        rw [Fintype.card_fin, hHdim] at hle; omega
      rw [Fintype.not_linearIndependent_iff] at hnotli
      obtain ⟨c, hsum, i₀, hi₀⟩ := hnotli
      have hvecmul : Matrix.vecMul c ![P₁.rep, P₂.rep, P₃.rep] = 0 := by
        ext j
        have hj := congrArg (fun x : H.submodule ↦ x.val j) hsum
        simpa [Matrix.vecMul, dotProduct, f, Fin.sum_univ_three, Finset.sum_apply] using hj
      have hdet0 : Matrix.det ![P₁.rep, P₂.rep, P₃.rep] = 0 :=
        Matrix.exists_vecMul_eq_zero_iff.mp ⟨c, fun hc ↦ hi₀ (congrFun hc i₀), hvecmul⟩
      exact hS P₁ (Finset.mem_filter.mp h1).1 P₂ (Finset.mem_filter.mp h2).1
        P₃ (Finset.mem_filter.mp h3').1 h12 h13 h23 hdet0
    refine ⟨by omega, by omega, rfl, hle2, ?_⟩
    obtain ⟨P₁, h1, P₂, h2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    let H := Projectivization.joinLine P₁ P₂
    have hH : PaperLib.Projectivization.IsProjectiveHyperplane H := by
      rw [PaperLib.Projectivization.isProjectiveHyperplane_iff, hfin3,
        Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr h12]
    refine ⟨H, hH, le_antisymm (hle2 H hH) ?_⟩
    have hsub : ({P₁, P₂} : Finset _) ⊆ S.filter (· ∈ H) := by
      intro Q hQ
      rcases Finset.mem_insert.mp hQ with hQ₁ | hQ
      · rw [hQ₁]; exact Finset.mem_filter.mpr ⟨h1, Projectivization.mem_joinLine_left P₁ P₂⟩
      · rw [Finset.mem_singleton.mp hQ]
        exact Finset.mem_filter.mpr ⟨h2, Projectivization.mem_joinLine_right P₁ P₂⟩
    have hcard_ge : 2 ≤ (S.filter (· ∈ H)).card := by
      calc 2 = ({P₁, P₂} : Finset _).card := (Finset.card_pair h12).symm
        _ ≤ (S.filter (· ∈ H)).card := Finset.card_le_card hsub
    rwa [show ((S : Set (ℙ (ZMod p) (Fin 3 → ZMod p))) ∩
        (H : Set (ℙ (ZMod p) (Fin 3 → ZMod p)))) = ((S.filter (· ∈ H) : Finset _) : Set _) by
      ext Q; simp, Set.ncard_coe_finset]
  · rintro ⟨_, _, _, hle2, _⟩ P₁ h1 P₂ h2 P₃ h3 h12 h13 h23 hdet0
    obtain ⟨c, hc, hvecmul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    have hlin : c 0 • P₁.rep + c 1 • P₂.rep + c 2 • P₃.rep = 0 := by
      ext j
      have hj := congrFun hvecmul j
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hj
    have hc2 : c 2 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hlin
      have hc0 : c 0 ≠ 0 := by
        intro hc0'
        rw [hc0', zero_smul, zero_add] at hlin
        have hc1 : c 1 = 0 := (smul_eq_zero.mp hlin).resolve_right P₂.rep_ne_zero
        exact hc (funext fun i ↦ by fin_cases i <;> assumption)
      have hc1 : c 1 ≠ 0 := by
        intro hc1'
        rw [hc1', zero_smul, add_zero] at hlin
        exact hc0 ((smul_eq_zero.mp hlin).resolve_right P₁.rep_ne_zero)
      have heq : P₁.rep = (-(c 0)⁻¹ * c 1) • P₂.rep := by
        have h1' : c 0 • P₁.rep = (-c 1) • P₂.rep := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hlin
        have := congrArg ((c 0)⁻¹ • ·) h1'
        simpa [smul_smul, inv_mul_cancel₀ hc0] using this
      have hu : -(c 0)⁻¹ * c 1 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc0)) hc1
      have hmk : Projectivization.mk (ZMod p) P₁.rep P₁.rep_ne_zero =
          Projectivization.mk (ZMod p) P₂.rep P₂.rep_ne_zero := by
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 (-(c 0)⁻¹ * c 1) hu, by simp [Units.smul_def, heq]⟩
      rw [Projectivization.mk_rep, Projectivization.mk_rep] at hmk
      exact h12 hmk
    let H := Projectivization.joinLine P₁ P₂
    have hH : PaperLib.Projectivization.IsProjectiveHyperplane H := by
      rw [PaperLib.Projectivization.isProjectiveHyperplane_iff, hfin3,
        Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr h12]
    have hP3H : P₃ ∈ H := by
      rw [← Projectivization.mk_rep P₃,
        ← Projectivization.Subspace.mem_submodule_iff H P₃.rep_ne_zero,
        Projectivization.submodule_joinLine]
      have heq3 : P₃.rep = (-(c 2)⁻¹ * c 0) • P₁.rep + (-(c 2)⁻¹ * c 1) • P₂.rep := by
        have h1' : c 2 • P₃.rep = (-c 0) • P₁.rep + (-c 1) • P₂.rep := by
          rw [neg_smul, neg_smul, ← neg_add]; exact eq_neg_of_add_eq_zero_right hlin
        have := congrArg ((c 2)⁻¹ • ·) h1'
        simpa [smul_add, smul_smul, inv_mul_cancel₀ hc2] using this
      rw [heq3]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (P₁.submodule_eq ▸ Submodule.mem_span_singleton_self P₁.rep))
        (Submodule.smul_mem _ _ (P₂.submodule_eq ▸ Submodule.mem_span_singleton_self P₂.rep))
    have hsub : ({P₁, P₂, P₃} : Finset _) ⊆ S.filter (· ∈ H) := by
      intro Q hQ
      rcases Finset.mem_insert.mp hQ with hQ₁ | hQ
      · rw [hQ₁]; exact Finset.mem_filter.mpr ⟨h1, Projectivization.mem_joinLine_left P₁ P₂⟩
      · rcases Finset.mem_insert.mp hQ with hQ₂ | hQ
        · rw [hQ₂]; exact Finset.mem_filter.mpr ⟨h2, Projectivization.mem_joinLine_right P₁ P₂⟩
        · rw [Finset.mem_singleton.mp hQ]; exact Finset.mem_filter.mpr ⟨h3, hP3H⟩
    have h3le : 3 ≤ (S.filter (· ∈ H)).card := by
      calc 3 = ({P₁, P₂, P₃} : Finset _).card := by
            rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        _ ≤ (S.filter (· ∈ H)).card := Finset.card_le_card hsub
    have hle := hle2 H hH
    rw [show ((S : Set (ℙ (ZMod p) (Fin 3 → ZMod p))) ∩
        (H : Set (ℙ (ZMod p) (Fin 3 → ZMod p)))) = ((S.filter (· ∈ H) : Finset _) : Set _) by
      ext Q; simp, Set.ncard_coe_finset] at hle
    omega

/-- A line `L` in `PG(2, p)` (represented by its dual homogeneous coordinates) is a tangent line to
`S` at `P` if `P` lies on `L` and no other point of `S` lies on `L`. -/
def IsArcTangentLine {p : ℕ} [Fact p.Prime] (S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p)))
    (P L : ℙ (ZMod p) (Fin 3 → ZMod p)) : Prop :=
  (∑ i : Fin 3, L.rep i * P.rep i = 0) ∧ ∀ Q ∈ S, (∑ i : Fin 3, L.rep i * Q.rep i = 0) → Q = P

theorem isArcTangentLine_def {p : ℕ} [Fact p.Prime] (S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p)))
    (P L : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    IsArcTangentLine S P L = ((∑ i : Fin 3, L.rep i * P.rep i = 0) ∧
      ∀ Q ∈ S, (∑ i : Fin 3, L.rep i * Q.rep i = 0) → Q = P) := by rfl

@[simp] theorem isArcTangentLine_iff {p : ℕ} [Fact p.Prime]
    {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))} {P L : ℙ (ZMod p) (Fin 3 → ZMod p)} :
    IsArcTangentLine S P L ↔ (∑ i : Fin 3, L.rep i * P.rep i = 0) ∧
      ∀ Q ∈ S, (∑ i : Fin 3, L.rep i * Q.rep i = 0) → Q = P := by rfl

/-- The finset of tangent lines to `S` at `P` in `PG(2, p)`. -/
noncomputable def tangents {p : ℕ} [Fact p.Prime] (S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p)))
    (P : ℙ (ZMod p) (Fin 3 → ZMod p)) : Finset (ℙ (ZMod p) (Fin 3 → ZMod p)) := by
  classical
  have : Fintype (ℙ (ZMod p) (Fin 3 → ZMod p)) := Fintype.ofFinite _
  exact Finset.univ.filter (IsArcTangentLine S P)

@[simp] theorem mem_tangents_iff {p : ℕ} [Fact p.Prime]
    {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))} {P L : ℙ (ZMod p) (Fin 3 → ZMod p)} :
    L ∈ tangents S P ↔ IsArcTangentLine S P L := by classical simp [tangents]

private lemma mk_eq_of_eq {K : Type*} [Field K] {u v : Fin 3 → K} {hu : u ≠ 0} {hv : v ≠ 0}
    (h : u = v) : Projectivization.mk K u hu = Projectivization.mk K v hv := by subst h; rfl

private lemma exists_unit_smul_rep_mk {K : Type*} [Field K] {v : Fin 3 → K} (hv : v ≠ 0) :
    ∃ a : Kˣ, (Projectivization.mk K v hv).rep = a • v := by
  have h := Projectivization.mk_rep (Projectivization.mk K v hv)
  rw [Projectivization.mk_eq_mk_iff] at h; obtain ⟨a, ha⟩ := h; exact ⟨a, ha.symm⟩

private lemma det_mk_ne_zero_iff {K : Type*} [Field K] {u v w : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Matrix.det ![(Projectivization.mk K u hu).rep, (Projectivization.mk K v hv).rep,
      (Projectivization.mk K w hw).rep] ≠ 0 ↔ Matrix.det (Matrix.of ![u, v, w]) ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_unit_smul_rep_mk hu; obtain ⟨b, hb⟩ := exists_unit_smul_rep_mk hv
  obtain ⟨c, hc⟩ := exists_unit_smul_rep_mk hw; change Matrix.det (Matrix.of ![_, _, _]) ≠ 0 ↔ _
  rw [ha, hb, hc, show Matrix.det (Matrix.of ![a • u, b • v, c • w]) =
    (a : K) * (b : K) * (c : K) * Matrix.det (Matrix.of ![u, v, w]) by
    simp only [det_rows_fin3, Units.smul_def, Pi.smul_apply, smul_eq_mul]; ring]
  simp [Units.ne_zero]

private lemma dot_mk_eq_zero_iff {K : Type*} [Field K] {u v : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (∑ i : Fin 3, (Projectivization.mk K u hu).rep i * (Projectivization.mk K v hv).rep i = 0) ↔
      ∑ i : Fin 3, u i * v i = 0 := by
  obtain ⟨a, ha⟩ := exists_unit_smul_rep_mk hu; obtain ⟨b, hb⟩ := exists_unit_smul_rep_mk hv
  rw [ha, hb, show (∑ i : Fin 3, (a • u) i * (b • v) i) = (a : K) * (b : K) * ∑ i : Fin 3, u i * v i
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Units.smul_def]; ring]
  simp [mul_eq_zero, Units.ne_zero]

private lemma mulVec_ne_zero {K : Type*} [Field K] (A : Matrix.GeneralLinearGroup (Fin 3) K)
    {v : Fin 3 → K} (hv : v ≠ 0) : A.val.mulVec v ≠ 0 := fun h ↦ hv (by
  have := congr_arg (Matrix.mulVec A⁻¹.val) h; rw [Matrix.mulVec_mulVec] at this; simpa using this)

private noncomputable def mapProj {K : Type*} [Field K] (A : Matrix.GeneralLinearGroup (Fin 3) K)
    (P : ℙ K (Fin 3 → K)) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K (A.val.mulVec P.rep) (mulVec_ne_zero A P.rep_ne_zero)

private lemma mapProj_mk {K : Type*} [Field K] (A : Matrix.GeneralLinearGroup (Fin 3) K)
    {v : Fin 3 → K} (hv : v ≠ 0) :
    mapProj A (Projectivization.mk K v hv) =
      Projectivization.mk K (A.val.mulVec v) (mulVec_ne_zero A hv) := by
  obtain ⟨a, ha⟩ := exists_unit_smul_rep_mk hv
  rw [mapProj, Projectivization.mk_eq_mk_iff, ha]; exact ⟨a, by rw [Matrix.mulVec_smul]⟩

private lemma mapProj_inv {K : Type*} [Field K] (A : Matrix.GeneralLinearGroup (Fin 3) K)
    (P : ℙ K (Fin 3 → K)) : mapProj A⁻¹ (mapProj A P) = P := by
  conv_lhs => arg 2; rw [mapProj]
  rw [mapProj_mk]
  exact (mk_eq_of_eq (by rw [Matrix.mulVec_mulVec]; simp)).trans (Projectivization.mk_rep P)

private lemma mapProj_inv_right {K : Type*} [Field K] (A : Matrix.GeneralLinearGroup (Fin 3) K)
    (P : ℙ K (Fin 3 → K)) : mapProj A (mapProj A⁻¹ P) = P := by simpa using mapProj_inv A⁻¹ P

private lemma mapProj_mul {K : Type*} [Field K] (A B : Matrix.GeneralLinearGroup (Fin 3) K)
    (P : ℙ K (Fin 3 → K)) : mapProj (A * B) P = mapProj A (mapProj B P) := by
  conv_rhs => arg 2; rw [mapProj]
  rw [mapProj_mk, mapProj]; exact mk_eq_of_eq (Matrix.mulVec_mulVec _ _ _).symm

private lemma mapProj_injective {K : Type*} [Field K] (A : Matrix.GeneralLinearGroup (Fin 3) K) :
    Function.Injective (mapProj A) := Function.LeftInverse.injective (mapProj_inv A)

private noncomputable def dualGL {K : Type*} [Field K] (A : Matrix.GeneralLinearGroup (Fin 3) K) :
    Matrix.GeneralLinearGroup (Fin 3) K := Matrix.GeneralLinearGroup.mkOfDetNeZero A⁻¹.val.transpose
  (by rw [Matrix.det_transpose]; exact Matrix.GeneralLinearGroup.det_ne_zero A⁻¹)

private lemma dot_mapProj_eq_zero_iff {K : Type*} [Field K]
    (A : Matrix.GeneralLinearGroup (Fin 3) K) (L P : ℙ K (Fin 3 → K)) :
    (∑ i : Fin 3, (mapProj (dualGL A) L).rep i * (mapProj A P).rep i = 0) ↔
      ∑ i : Fin 3, L.rep i * P.rep i = 0 := by
  rw [mapProj, mapProj, dot_mk_eq_zero_iff]
  change dotProduct (A⁻¹.val.transpose.mulVec L.rep) (A.val.mulVec P.rep) = 0 ↔
    dotProduct L.rep P.rep = 0
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]; simp

private lemma det_mapProj_ne_zero_iff {K : Type*} [Field K]
    (A : Matrix.GeneralLinearGroup (Fin 3) K) (P₁ P₂ P₃ : ℙ K (Fin 3 → K)) :
    Matrix.det ![(mapProj A P₁).rep, (mapProj A P₂).rep, (mapProj A P₃).rep] ≠ 0 ↔
      Matrix.det ![P₁.rep, P₂.rep, P₃.rep] ≠ 0 := by
  rw [mapProj, mapProj, mapProj, det_mk_ne_zero_iff,
    show Matrix.of ![A.val.mulVec P₁.rep, A.val.mulVec P₂.rep, A.val.mulVec P₃.rep] =
      Matrix.of ![P₁.rep, P₂.rep, P₃.rep] * A.val.transpose by
      ext i j; fin_cases i <;> simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm],
    Matrix.det_mul, Matrix.det_transpose]
  change _ ≠ 0 ↔ (Matrix.of ![P₁.rep, P₂.rep, P₃.rep]).det ≠ 0
  exact ⟨fun h h0 ↦ h (by rw [h0, zero_mul]),
    fun h ↦ mul_ne_zero h (Matrix.GeneralLinearGroup.det_ne_zero A)⟩

private lemma isProjectiveArc_image_mapProj {p : ℕ} [Fact p.Prime]
    (A : Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))}
    [DecidableEq (ℙ (ZMod p) (Fin 3 → ZMod p))] :
    IsProjectiveArc (S.image (mapProj A)) ↔ IsProjectiveArc S := by
  refine ⟨fun h P₁ h1 P₂ h2 P₃ h3 h12 h13 h23 ↦ (det_mapProj_ne_zero_iff A P₁ P₂ P₃).mp
      (h _ (Finset.mem_image_of_mem _ h1) _ (Finset.mem_image_of_mem _ h2)
        _ (Finset.mem_image_of_mem _ h3) (fun e ↦ h12 (mapProj_injective A e))
        (fun e ↦ h13 (mapProj_injective A e)) (fun e ↦ h23 (mapProj_injective A e))),
    fun h Q₁ h1 Q₂ h2 Q₃ h3 h12 h13 h23 ↦ ?_⟩
  rcases Finset.mem_image.mp h1 with ⟨P₁, hp1, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨P₂, hp2,
    rfl⟩
  rcases Finset.mem_image.mp h3 with ⟨P₃, hp3, rfl⟩
  exact (det_mapProj_ne_zero_iff A P₁ P₂ P₃).mpr
    (h P₁ hp1 P₂ hp2 P₃ hp3 (fun e ↦ h12 (e ▸ rfl)) (fun e ↦ h13 (e ▸ rfl)) (fun e ↦ h23 (e ▸ rfl)))

private lemma isArcTangentLine_image_mapProj {p : ℕ} [Fact p.Prime]
    (A : Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))}
    [DecidableEq (ℙ (ZMod p) (Fin 3 → ZMod p))] (P L : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    IsArcTangentLine (S.image (mapProj A)) (mapProj A P) (mapProj (dualGL A) L) ↔
      IsArcTangentLine S P L := by
  simp only [isArcTangentLine_iff, dot_mapProj_eq_zero_iff]
  refine ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun Q hQ hdot ↦ mapProj_injective A
      (hall _ (Finset.mem_image_of_mem _ hQ) ((dot_mapProj_eq_zero_iff A L Q).mpr hdot))⟩,
    fun ⟨h0, hall⟩ ↦ ⟨h0, fun Q hQ hdot ↦ ?_⟩⟩
  rcases Finset.mem_image.mp hQ with ⟨R, hR, rfl⟩
  exact congr_arg (mapProj A) (hall R hR ((dot_mapProj_eq_zero_iff A L R).mp hdot))

private noncomputable def e0 (p : ℕ) [Fact p.Prime] : ℙ (ZMod p) (Fin 3 → ZMod p) :=
  Projectivization.mk (ZMod p) (![1, 0, 0] : Fin 3 → ZMod p) (by simp)

private noncomputable def e1 (p : ℕ) [Fact p.Prime] : ℙ (ZMod p) (Fin 3 → ZMod p) :=
  Projectivization.mk (ZMod p) (![0, 1, 0] : Fin 3 → ZMod p) (by simp)

private noncomputable def e2 (p : ℕ) [Fact p.Prime] : ℙ (ZMod p) (Fin 3 → ZMod p) :=
  Projectivization.mk (ZMod p) (![0, 0, 1] : Fin 3 → ZMod p) (by simp)

private lemma e0_ne_e1 (p : ℕ) [Fact p.Prime] : e0 p ≠ e1 p := fun h ↦ by
  dsimp only [e0, e1] at h; rw [Projectivization.mk_eq_mk_iff] at h; rcases h with ⟨c, hc⟩
  exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [Units.smul_def] using (congr_fun hc 0).symm)

private lemma e0_ne_e2 (p : ℕ) [Fact p.Prime] : e0 p ≠ e2 p := fun h ↦ by
  dsimp only [e0, e2] at h; rw [Projectivization.mk_eq_mk_iff] at h; rcases h with ⟨c, hc⟩
  exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [Units.smul_def] using (congr_fun hc 0).symm)

private lemma e1_ne_e2 (p : ℕ) [Fact p.Prime] : e1 p ≠ e2 p := fun h ↦ by
  dsimp only [e1, e2] at h; rw [Projectivization.mk_eq_mk_iff] at h; rcases h with ⟨c, hc⟩
  exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [Units.smul_def] using (congr_fun hc 1).symm)

private noncomputable def mkL0 {p : ℕ} [Fact p.Prime] (a : ZMod p) : ℙ (ZMod p) (Fin 3 → ZMod p) :=
  Projectivization.mk (ZMod p) (![0, 1, -a] : Fin 3 → ZMod p) (by simp)

private noncomputable def mkL1 {p : ℕ} [Fact p.Prime] (a : ZMod p) : ℙ (ZMod p) (Fin 3 → ZMod p) :=
  Projectivization.mk (ZMod p) (![-a, 0, 1] : Fin 3 → ZMod p) (by simp)

private noncomputable def mkL2 {p : ℕ} [Fact p.Prime] (a : ZMod p) : ℙ (ZMod p) (Fin 3 → ZMod p) :=
  Projectivization.mk (ZMod p) (![1, -a, 0] : Fin 3 → ZMod p) (by simp)

private noncomputable def diagGL {K : Type*} [Field K] {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : Matrix.GeneralLinearGroup (Fin 3) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, 0, 0; 0, b, 0; 0, 0, c]
    (by simp [Matrix.det_fin_three, ha, hb, hc])

private lemma diagGL_mulVec {K : Type*} [Field K] {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (v : Fin 3 → K) : (diagGL ha hb hc).val.mulVec v = ![a * v 0, b * v 1, c * v 2] := by
  ext i; fin_cases i <;> simp [diagGL, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma dualGL_diagGL {K : Type*} [Field K] {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : dualGL (diagGL ha hb hc) =
      diagGL (inv_ne_zero ha) (inv_ne_zero hb) (inv_ne_zero hc) := by
  apply Units.ext
  have hmul : (diagGL (inv_ne_zero ha) (inv_ne_zero hb) (inv_ne_zero hc)).val *
      (diagGL ha hb hc).val = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_three,
      inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, inv_mul_cancel₀ hc]
  have hinv : (diagGL ha hb hc)⁻¹.val =
      (diagGL (inv_ne_zero ha) (inv_ne_zero hb) (inv_ne_zero hc)).val := by
    calc _ = ((diagGL (inv_ne_zero ha) (inv_ne_zero hb) (inv_ne_zero hc)).val *
              (diagGL ha hb hc).val) * (diagGL ha hb hc)⁻¹.val := by rw [hmul, one_mul]
      _ = _ := by rw [Matrix.mul_assoc]; simp
  change (diagGL ha hb hc)⁻¹.val.transpose = _; rw [hinv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL]

private lemma mapProj_diagGL_e {p : ℕ} [Fact p.Prime] {a b c : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : mapProj (diagGL ha hb hc) (e0 p) = e0 p ∧
      mapProj (diagGL ha hb hc) (e1 p) = e1 p ∧ mapProj (diagGL ha hb hc) (e2 p) = e2 p :=
  ⟨by rw [e0, mapProj_mk, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 a ha, funext fun i ↦ by rw [diagGL_mulVec]; fin_cases i <;> simp⟩,
   by rw [e1, mapProj_mk, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 b hb, funext fun i ↦ by rw [diagGL_mulVec]; fin_cases i <;> simp⟩,
   by rw [e2, mapProj_mk, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 c hc, funext fun i ↦ by rw [diagGL_mulVec]; fin_cases i <;> simp⟩⟩

private lemma exists_mapProj_basis {p : ℕ} [Fact p.Prime] {P₁ P₂ P₃ : ℙ (ZMod p) (Fin 3 → ZMod p)}
    (hdet : Matrix.det ![P₁.rep, P₂.rep, P₃.rep] ≠ 0) :
    ∃ B : Matrix.GeneralLinearGroup (Fin 3) (ZMod p),
      mapProj B P₁ = e0 p ∧ mapProj B P₂ = e1 p ∧ mapProj B P₃ = e2 p := by
  let M0 : Matrix (Fin 3) (Fin 3) (ZMod p) := (Matrix.of ![P₁.rep, P₂.rep, P₃.rep]).transpose
  let B0 := Matrix.GeneralLinearGroup.mkOfDetNeZero M0 (by rw [Matrix.det_transpose]; exact hdet)
  refine ⟨B0⁻¹, ?_, ?_, ?_⟩
  · apply mapProj_injective B0; rw [mapProj_inv_right, e0, mapProj_mk]; symm
    exact (mk_eq_of_eq (by ext i; fin_cases i <;>
      simp [B0, M0, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three])).trans (Projectivization.mk_rep _)
  · apply mapProj_injective B0; rw [mapProj_inv_right, e1, mapProj_mk]; symm
    exact (mk_eq_of_eq (by ext i; fin_cases i <;>
      simp [B0, M0, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three])).trans (Projectivization.mk_rep _)
  · apply mapProj_injective B0; rw [mapProj_inv_right, e2, mapProj_mk]; symm
    exact (mk_eq_of_eq (by ext i; fin_cases i <;>
      simp [B0, M0, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three])).trans (Projectivization.mk_rep _)

/-- Every point `P` of a projective arc `S` in `PG(2, p)` has exactly `p + 2 - #S` tangent lines. -/
theorem card_tangents_of_isProjectiveArc {p : ℕ} [Fact p.Prime]
    {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))} (hS : IsProjectiveArc S)
    {P : ℙ (ZMod p) (Fin 3 → ZMod p)} (hP : P ∈ S) : (tangents S P).card = p + 2 - S.card := by
  classical
  have : Fintype (ℙ (ZMod p) (Fin 3 → ZMod p)) := Fintype.ofFinite _
  let linesP := Finset.univ.filter fun L : ℙ (ZMod p) (Fin 3 → ZMod p) ↦
    ∑ i : Fin 3, L.rep i * P.rep i = 0
  obtain ⟨B, hB⟩ := exists_gl_mulVec_last P.rep_ne_zero
  have hPe2 : mapProj B (e2 p) = P := by
    rw [e2, mapProj_mk]; exact (mk_eq_of_eq hB).trans (Projectivization.mk_rep P)
  let lineOpt : Option (ZMod p) → ℙ (ZMod p) (Fin 3 → ZMod p) := fun o ↦
    mapProj (dualGL B) (match o with
      | none => e0 p
      | some a => Projectivization.mk (ZMod p) (![a, 1, 0] : Fin 3 → ZMod p) (by simp))
  have hlineOpt_inj : Function.Injective lineOpt := fun o₁ o₂ heq ↦ by
    have h := mapProj_injective (dualGL B) heq
    cases o₁ <;> cases o₂ <;> simp only [e0, Projectivization.mk_eq_mk_iff] at h
    · rfl
    · rcases h with ⟨c, hc⟩
      exact (c.ne_zero (by simpa [Units.smul_def] using congr_fun hc 1)).elim
    · rcases h with ⟨c, hc⟩
      exact ((one_ne_zero : (1 : ZMod p) ≠ 0)
        (by simpa [Units.smul_def] using (congr_fun hc 1).symm)).elim
    · rcases h with ⟨c, hc⟩
      have h1 : (c : ZMod p) = 1 := by simpa [Units.smul_def] using congr_fun hc 1
      have h0 := congr_fun hc 0; simp [Units.smul_def, h1] at h0; exact congr_arg some h0.symm
  have hlinesP_eq : linesP = Finset.univ.image lineOpt := by
    ext L; simp only [linesP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hL; let L' := mapProj (dualGL B)⁻¹ L
      have hL' : L = mapProj (dualGL B) L' := (mapProj_inv_right (dualGL B) L).symm
      have hdot : L'.rep 2 = 0 := by
        rw [hL', ← hPe2, dot_mapProj_eq_zero_iff] at hL
        have hmk := (dot_mk_eq_zero_iff L'.rep_ne_zero (v := (![0, 0, 1] : Fin 3 → ZMod p))
          (by simp)).mp (by simpa [e2, Projectivization.mk_rep] using hL)
        simpa [Fin.sum_univ_three] using hmk
      by_cases h1 : L'.rep 1 = 0
      · refine ⟨none, ?_⟩; rw [hL']; dsimp only [lineOpt]; congr 1; symm
        rw [e0, ← Projectivization.mk_rep L', Projectivization.mk_eq_mk_iff]
        have h0 : L'.rep 0 ≠ 0 := fun h0 ↦ L'.rep_ne_zero
          (funext fun i ↦ by fin_cases i <;> assumption)
        exact ⟨Units.mk0 (L'.rep 0) h0, funext fun i ↦ by fin_cases i <;> simp [h1, hdot]⟩
      · refine ⟨some (L'.rep 0 / L'.rep 1), ?_⟩; rw [hL']; dsimp only [lineOpt]; congr 1; symm
        rw [← Projectivization.mk_rep L', Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 (L'.rep 1) h1, funext fun i ↦ by
          fin_cases i
          · simp [Units.smul_def, mul_div_cancel₀ _ h1]
          · simp
          · simp [hdot]⟩
    · rintro ⟨o, rfl⟩; rw [← hPe2, dot_mapProj_eq_zero_iff]
      cases o <;> dsimp only [lineOpt] <;> simp only [e0, e2, dot_mk_eq_zero_iff] <;>
        simp [Fin.sum_univ_three]
  let cross : (Fin 3 → ZMod p) → (Fin 3 → ZMod p) → (Fin 3 → ZMod p) := fun u v ↦
    ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hcross_ne : ∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p), Q ≠ P → cross P.rep Q.rep ≠ 0 :=
    fun Q hne h0 ↦ by
      obtain ⟨a, ha⟩ := exists_unit_smul_of_cross_zero P.rep_ne_zero Q.rep_ne_zero fun w ↦ by
        rw [det_rows_fin3]; have h00 := congr_fun h0 0; have h01 := congr_fun h0 1
        have h02 := congr_fun h0 2
        simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h00 h01 h02
        rw [h00, h01, h02]; ring
      exact hne (by rw [← Projectivization.mk_rep Q, ← Projectivization.mk_rep P,
        Projectivization.mk_eq_mk_iff]; exact ⟨a, ha⟩)
  let secant : ℙ (ZMod p) (Fin 3 → ZMod p) → ℙ (ZMod p) (Fin 3 → ZMod p) := fun Q ↦
    if h : Q = P then P else Projectivization.mk (ZMod p) (cross P.rep Q.rep) (hcross_ne Q h)
  have hsec_eq : ∀ Q (h : Q ≠ P), secant Q =
      Projectivization.mk (ZMod p) (cross P.rep Q.rep) (hcross_ne Q h) := fun Q h ↦ by
    simp [secant, h]
  have hsec_sub : (S.erase P).image secant ⊆ linesP := fun L hL ↦ by
    rcases Finset.mem_image.mp hL with ⟨Q, hQ, rfl⟩; have hne := (Finset.mem_erase.mp hQ).1
    simp only [linesP, Finset.mem_filter, Finset.mem_univ, true_and, hsec_eq Q hne]
    obtain ⟨c, hc⟩ := exists_unit_smul_rep_mk (hcross_ne Q hne)
    rw [hc]; simp only [Fin.sum_univ_three, Units.smul_def, Pi.smul_apply, smul_eq_mul, cross,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring
  have hsec_inj : Set.InjOn secant (S.erase P : Set _) := fun Q₁ h1 Q₂ h2 heq ↦ by
    by_contra h12; have hne1 := (Finset.mem_erase.mp h1).1; have hne2 := (Finset.mem_erase.mp h2).1
    rw [hsec_eq Q₁ hne1, hsec_eq Q₂ hne2, Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨a, ha⟩ := heq
    refine hS P hP Q₁ (Finset.mem_of_mem_erase h1) Q₂ (Finset.mem_of_mem_erase h2)
      hne1.symm hne2.symm h12 (by
        change Matrix.det (Matrix.of ![P.rep, Q₁.rep, Q₂.rep]) = 0; rw [det_rows_fin3]
        have h0 := congr_fun ha 0; have h1' := congr_fun ha 1; have h2' := congr_fun ha 2
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, cross, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons] at h0 h1' h2'
        linear_combination -(Q₂.rep 0 * h0 + Q₂.rep 1 * h1' + Q₂.rep 2 * h2'))
  have htan_eq : tangents S P = linesP \ (S.erase P).image secant := by
    ext L; simp only [mem_tangents_iff, isArcTangentLine_iff, Finset.mem_sdiff, linesP,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun ⟨Q, ⟨hne, hQS⟩, hQL⟩ ↦ hne (hall Q hQS (by
      rw [← hQL, hsec_eq Q hne]; obtain ⟨c, hc⟩ := exists_unit_smul_rep_mk (hcross_ne Q hne)
      rw [hc]; simp only [Fin.sum_univ_three, Units.smul_def, Pi.smul_apply, smul_eq_mul, cross,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; ring))⟩, fun ⟨h0, hnot⟩ ↦ ⟨h0, fun Q hQS hdotQ ↦ ?_⟩⟩
    by_contra hne; apply hnot; refine ⟨Q, ⟨hne, hQS⟩, ?_⟩
    rw [hsec_eq Q hne, ← Projectivization.mk_rep L, Projectivization.mk_eq_mk_iff]
    exact exists_unit_smul_of_cross_zero L.rep_ne_zero (hcross_ne Q hne) fun w ↦ by
      rw [det_rows_fin3]; simp only [Fin.sum_univ_three] at h0 hdotQ
      simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination -(w 0 * Q.rep 0 + w 1 * Q.rep 1 + w 2 * Q.rep 2) * h0 +
        (w 0 * P.rep 0 + w 1 * P.rep 1 + w 2 * P.rep 2) * hdotQ
  rw [htan_eq, Finset.card_sdiff_of_subset hsec_sub, hlinesP_eq,
    Finset.card_image_of_injective _ hlineOpt_inj, Finset.card_univ, Fintype.card_option,
    ZMod.card, Finset.card_image_of_injOn hsec_inj, Finset.card_erase_of_mem hP]
  have : 1 ≤ S.card := Finset.one_le_card.mpr ⟨P, hP⟩; omega

private noncomputable def rotGL (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 3) (ZMod p)
    :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    (by simp [Matrix.det_fin_three])

private lemma dualGL_rotGL (p : ℕ) [Fact p.Prime] : dualGL (rotGL p) = rotGL p := by
  apply Units.ext
  have hmul : (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) (ZMod p)) *
      (rotGL p).val = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotGL, Matrix.mul_apply, Fin.sum_univ_three]
  have hinv : (rotGL p)⁻¹.val = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
    calc _ = (!![0, 0, 1; 1, 0, 0; 0, 1, 0] * (rotGL p).val) * (rotGL p)⁻¹.val := by
          rw [hmul, one_mul]
      _ = _ := by rw [Matrix.mul_assoc]; simp
  change (rotGL p)⁻¹.val.transpose = (rotGL p).val
  rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotGL]

private lemma rotGL_mulVec {p : ℕ} [Fact p.Prime] (x y z : ZMod p) :
    (rotGL p).val.mulVec ![x, y, z] = ![y, z, x] := by
  ext i; fin_cases i <;> simp [rotGL, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mapProj_rot_e (p : ℕ) [Fact p.Prime] :
    mapProj (rotGL p) (e0 p) = e2 p ∧ mapProj (rotGL p) (e1 p) = e0 p ∧
      mapProj (rotGL p) (e2 p) = e1 p :=
  ⟨by rw [e0, e2, mapProj_mk]; exact mk_eq_of_eq (rotGL_mulVec 1 0 0),
   by rw [e1, e0, mapProj_mk]; exact mk_eq_of_eq (rotGL_mulVec 0 1 0),
   by rw [e2, e1, mapProj_mk]; exact mk_eq_of_eq (rotGL_mulVec 0 0 1)⟩

private lemma mapProj_rot_L {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    mapProj (rotGL p) (mkL1 a) = mkL0 a ∧ mapProj (rotGL p) (mkL2 a) = mkL1 a ∧
      mapProj (rotGL p) (mkL0 a) = mkL2 a :=
  ⟨by rw [mkL1, mkL0, mapProj_mk]; exact mk_eq_of_eq (rotGL_mulVec (-a) 0 1),
   by rw [mkL2, mkL1, mapProj_mk]; exact mk_eq_of_eq (rotGL_mulVec 1 (-a) 0),
   by rw [mkL0, mkL2, mapProj_mk]; exact mk_eq_of_eq (rotGL_mulVec 0 1 (-a))⟩

private lemma rot_rep {p : ℕ} [Fact p.Prime] (Q : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    ∃ c : (ZMod p)ˣ, (mapProj (rotGL p) Q).rep = c • ![Q.rep 1, Q.rep 2, Q.rep 0] := by
  obtain ⟨c, hc⟩ := exists_unit_smul_rep_mk (mulVec_ne_zero (rotGL p) Q.rep_ne_zero)
  refine ⟨c, hc.trans (congr_arg (c • ·) (funext fun i ↦ ?_))⟩
  fin_cases i <;> simp [rotGL, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma segre_vertex_e0 {p : ℕ} [Fact p.Prime] {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))}
    [DecidableEq (ℙ (ZMod p) (Fin 3 → ZMod p))] (hS : IsProjectiveArc S)
    (h0 : e0 p ∈ S) (h1 : e1 p ∈ S) (h2 : e2 p ∈ S) :
    let S' := ((S.erase (e0 p)).erase (e1 p)).erase (e2 p)
    (∀ Q ∈ S', Q.rep 0 ≠ 0 ∧ Q.rep 1 ≠ 0 ∧ Q.rep 2 ≠ 0) ∧
    (Set.InjOn (fun Q : ℙ (ZMod p) (Fin 3 → ZMod p) ↦ Q.rep 1 / Q.rep 2) (S' : Set _)) ∧
    (∀ a : ZMod p, IsArcTangentLine S (e0 p) (mkL0 a) →
      a ≠ 0 ∧ ∀ Q ∈ S', Q.rep 1 / Q.rep 2 ≠ a) := by
  dsimp only; set S' := ((S.erase (e0 p)).erase (e1 p)).erase (e2 p)
  have hnz : ∀ Q ∈ S', Q.rep 0 ≠ 0 ∧ Q.rep 1 ≠ 0 ∧ Q.rep 2 ≠ 0 := fun Q hQ ↦ by
    have hQ2 := (Finset.mem_erase.mp hQ).1
    have hQ1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hQ)).1
    have hQ0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ))).1
    have hQS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ))
    refine ⟨?_, ?_, ?_⟩
    · have hd := hS (e1 p) h1 (e2 p) h2 Q hQS (e1_ne_e2 p) hQ1.symm hQ2.symm
      rw [e1, e2, ← Projectivization.mk_rep Q, det_mk_ne_zero_iff,
        det_rows_fin3] at hd; simpa using hd
    · have hd := hS (e0 p) h0 (e2 p) h2 Q hQS (e0_ne_e2 p) hQ0.symm hQ2.symm
      rw [e0, e2, ← Projectivization.mk_rep Q, det_mk_ne_zero_iff,
        det_rows_fin3] at hd; simpa using hd
    · have hd := hS (e0 p) h0 (e1 p) h1 Q hQS (e0_ne_e1 p) hQ0.symm hQ1.symm
      rw [e0, e1, ← Projectivization.mk_rep Q, det_mk_ne_zero_iff,
        det_rows_fin3] at hd; simpa using hd
  refine ⟨hnz, fun Q₁ h1' Q₂ h2' heq ↦ by
    by_contra hne
    have hQ1S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1'))
    have hQ2S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2'))
    have hQ10 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1'))).1
    have hQ20 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2'))).1
    have hd := hS (e0 p) h0 Q₁ hQ1S Q₂ hQ2S hQ10.symm hQ20.symm hne
    rw [e0, ← Projectivization.mk_rep Q₁, ← Projectivization.mk_rep Q₂, det_mk_ne_zero_iff,
      det_rows_fin3] at hd
    rw [div_eq_div_iff (hnz Q₁ h1').2.2 (hnz Q₂ h2').2.2] at heq
    exact hd (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; linear_combination heq),
    fun a hta ↦ ⟨fun ha0 ↦ e0_ne_e2 p (hta.2 (e2 p) h2 (by
      rw [mkL0, e2, dot_mk_eq_zero_iff]; simp [Fin.sum_univ_three, ha0])).symm, fun Q hQ heq ↦ by
      have hQ0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ))).1
      have hQS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ))
      apply hQ0; refine hta.2 Q hQS ?_
      rw [mkL0, ← Projectivization.mk_rep Q, dot_mk_eq_zero_iff]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add]
      have := (div_eq_iff (hnz Q hQ).2.2).mp heq; linear_combination this⟩⟩

private lemma segre_prod_e0_general {p : ℕ} [Fact p.Prime] {S : Finset (ℙ (ZMod p) (Fin 3 →
    ZMod p))}
    [DecidableEq (ℙ (ZMod p) (Fin 3 → ZMod p))] (hS : IsProjectiveArc S)
    (h0 : e0 p ∈ S) (h1 : e1 p ∈ S) (h2 : e2 p ∈ S) (T : Finset (ZMod p))
    (hT : ∀ a ∈ T, IsArcTangentLine S (e0 p) (mkL0 a)) (hTcard : T.card + S.card = p + 2) :
    (∏ a ∈ T, a) * ∏ Q ∈ ((S.erase (e0 p)).erase (e1 p)).erase (e2 p), (Q.rep 1 / Q.rep 2) =
      -1 := by
  classical
  set S' := ((S.erase (e0 p)).erase (e1 p)).erase (e2 p)
  obtain ⟨hnz, hinj, htan⟩ := segre_vertex_e0 hS h0 h1 h2
  have hS'_card : S'.card + 3 = S.card := by
    have h1' : e1 p ∈ S.erase (e0 p) := Finset.mem_erase.mpr ⟨(e0_ne_e1 p).symm, h1⟩
    have h2' : e2 p ∈ (S.erase (e0 p)).erase (e1 p) :=
      Finset.mem_erase.mpr ⟨(e1_ne_e2 p).symm, Finset.mem_erase.mpr ⟨(e0_ne_e2 p).symm, h2⟩⟩
    have h3 : 3 ≤ S.card := by
      have := Finset.one_le_card.mpr ⟨e2 p, h2'⟩
      rw [Finset.card_erase_of_mem h1', Finset.card_erase_of_mem h0] at this; omega
    rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem h1',
      Finset.card_erase_of_mem h0]; omega
  let f : ℙ (ZMod p) (Fin 3 → ZMod p) → (ZMod p)ˣ := fun Q ↦
    if h : Q ∈ S' then Units.mk0 (Q.rep 1 / Q.rep 2)
      (div_ne_zero (hnz Q h).2.1 (hnz Q h).2.2) else 1
  let g : ZMod p → (ZMod p)ˣ := fun a ↦ if h : a ∈ T then Units.mk0 a (htan a (hT a h)).1 else 1
  have hf_val : ∀ Q ∈ S', (f Q : ZMod p) = Q.rep 1 / Q.rep 2 := fun Q hQ ↦ by simp [f, hQ]
  have hg_val : ∀ a ∈ T, (g a : ZMod p) = a := fun a ha ↦ by simp [g, ha]
  have hf_inj : Set.InjOn f (S' : Set _) := fun Q₁ h1' Q₂ h2' heq ↦
    hinj h1' h2' (by dsimp only; rw [← hf_val Q₁ h1', ← hf_val Q₂ h2', heq])
  have hg_inj : Set.InjOn g (T : Set _) := fun a₁ h1' a₂ h2' heq ↦ by
    rw [← hg_val a₁ h1', ← hg_val a₂ h2', heq]
  have hdisj : Disjoint (T.image g) (S'.image f) := Finset.disjoint_left.mpr fun u huT huS ↦ by
    rcases Finset.mem_image.mp huT with ⟨a, ha, rfl⟩; rcases Finset.mem_image.mp huS with ⟨Q, hQ,
      heq⟩
    exact (htan a (hT a ha)).2 Q hQ (by rw [← hf_val Q hQ, heq, hg_val a ha])
  have huniv : T.image g ∪ S'.image f = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hg_inj,
      Finset.card_image_of_injOn hf_inj, Fintype.card_units, ZMod.card]; omega)
  have hprod := congr_arg (fun U : Finset (ZMod p)ˣ ↦ ∏ u ∈ U, (u : ZMod p)) huniv
  have hwilson : ∏ u : (ZMod p)ˣ, (u : ZMod p) = -1 := by
    simpa using congr_arg Units.val (FiniteField.prod_univ_units_id_eq_neg_one (K := ZMod p))
  rw [Finset.prod_union hdisj, Finset.prod_image hg_inj, Finset.prod_image hf_inj, hwilson] at hprod
  rwa [Finset.prod_congr rfl hg_val, Finset.prod_congr rfl hf_val] at hprod

private lemma segre_lemma_general {p : ℕ} [Fact p.Prime] {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))}
    (hS : IsProjectiveArc S) (h0 : e0 p ∈ S) (h1 : e1 p ∈ S) (h2 : e2 p ∈ S)
    (T₀ T₁ T₂ : Finset (ZMod p))
    (hT0 : ∀ a ∈ T₀, IsArcTangentLine S (e0 p) (mkL0 a)) (hc0 : T₀.card + S.card = p + 2)
    (hT1 : ∀ a ∈ T₁, IsArcTangentLine S (e1 p) (mkL1 a)) (hc1 : T₁.card + S.card = p + 2)
    (hT2 : ∀ a ∈ T₂, IsArcTangentLine S (e2 p) (mkL2 a)) (hc2 : T₂.card + S.card = p + 2) :
    (∏ a ∈ T₀, a) * (∏ a ∈ T₁, a) * (∏ a ∈ T₂, a) = -1 := by
  classical
  set S' := ((S.erase (e0 p)).erase (e1 p)).erase (e2 p)
  have hnz := (segre_vertex_e0 hS h0 h1 h2).1; obtain ⟨hr0, hr1, hr2⟩ := mapProj_rot_e p
  have herase : ∀ U : Finset (ℙ (ZMod p) (Fin 3 → ZMod p)),
      (((U.image (mapProj (rotGL p))).erase (e0 p)).erase (e1 p)).erase (e2 p) =
        (((U.erase (e0 p)).erase (e1 p)).erase (e2 p)).image (mapProj (rotGL p)) := fun U ↦ by
    ext Q; simp only [Finset.mem_erase, Finset.mem_image]
    exact ⟨fun ⟨hq2, hq1, hq0, R, hRU, hRQ⟩ ↦ ⟨R, ⟨fun h ↦ hq1 (hRQ ▸ h ▸ hr2),
      fun h ↦ hq0 (hRQ ▸ h ▸ hr1), fun h ↦ hq2 (hRQ ▸ h ▸ hr0), hRU⟩, hRQ⟩,
      fun ⟨R, ⟨hr2', hr1', hr0', hRU⟩, hRQ⟩ ↦
        ⟨fun h ↦ hr0' (mapProj_injective _ (hRQ ▸ h.trans hr0.symm)),
         fun h ↦ hr2' (mapProj_injective _ (hRQ ▸ h.trans hr2.symm)),
         fun h ↦ hr1' (mapProj_injective _ (hRQ ▸ h.trans hr1.symm)), R, hRU, hRQ⟩⟩
  have hp0 := segre_prod_e0_general hS h0 h1 h2 T₀ hT0 hc0
  have hp1 := segre_prod_e0_general ((isProjectiveArc_image_mapProj (rotGL p)).mpr hS)
    (hr1 ▸ Finset.mem_image_of_mem _ h1) (hr2 ▸ Finset.mem_image_of_mem _ h2)
    (hr0 ▸ Finset.mem_image_of_mem _ h0) T₁
    (fun a ha ↦ by have := (isArcTangentLine_image_mapProj (rotGL p) (e1 p) (mkL1 a)).mpr (hT1 a ha)
                   rwa [dualGL_rotGL, hr1, (mapProj_rot_L a).1] at this)
    (by rw [Finset.card_image_of_injective _ (mapProj_injective _)]; exact hc1)
  have hp2 := segre_prod_e0_general
    ((isProjectiveArc_image_mapProj (rotGL p)).mpr
      ((isProjectiveArc_image_mapProj (rotGL p)).mpr hS))
    (hr1 ▸ Finset.mem_image_of_mem _ (hr2 ▸ Finset.mem_image_of_mem _ h2))
    (hr2 ▸ Finset.mem_image_of_mem _ (hr0 ▸ Finset.mem_image_of_mem _ h0))
    (hr0 ▸ Finset.mem_image_of_mem _ (hr1 ▸ Finset.mem_image_of_mem _ h1)) T₂
    (fun a ha ↦ by
      have h1' := (isArcTangentLine_image_mapProj (rotGL p) (e2 p) (mkL2 a)).mpr (hT2 a ha)
      rw [dualGL_rotGL, hr2, (mapProj_rot_L a).2.1] at h1'
      have h2' := (isArcTangentLine_image_mapProj (rotGL p) (e1 p) (mkL1 a)).mpr h1'
      rwa [dualGL_rotGL, hr1, (mapProj_rot_L a).1] at h2')
    (by rw [Finset.card_image_of_injective _ (mapProj_injective _),
        Finset.card_image_of_injective _ (mapProj_injective _)]; exact hc2)
  rw [herase, Finset.prod_image (fun _ _ _ _ h ↦ mapProj_injective _ h)] at hp1
  rw [herase, herase, Finset.prod_image (fun _ _ _ _ h ↦ mapProj_injective _ h),
    Finset.prod_image (fun _ _ _ _ h ↦ mapProj_injective _ h)] at hp2
  have hr1_eq : ∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
      (mapProj (rotGL p) Q).rep 1 / (mapProj (rotGL p) Q).rep 2 = Q.rep 2 / Q.rep 0 := fun Q ↦ by
    obtain ⟨c, hc⟩ := rot_rep Q; rw [hc]
    simpa [Units.smul_def] using mul_div_mul_left (Q.rep 2) (Q.rep 0) c.ne_zero
  have hr2_eq : ∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
      (mapProj (rotGL p) (mapProj (rotGL p) Q)).rep 1 /
        (mapProj (rotGL p) (mapProj (rotGL p) Q)).rep 2 = Q.rep 0 / Q.rep 1 := fun Q ↦ by
    rw [hr1_eq]; obtain ⟨c, hc⟩ := rot_rep Q; rw [hc]
    simpa [Units.smul_def] using mul_div_mul_left (Q.rep 0) (Q.rep 1) c.ne_zero
  simp only [hr1_eq] at hp1; simp only [hr2_eq] at hp2
  have hprod1 : (∏ Q ∈ S', (Q.rep 1 / Q.rep 2)) * (∏ Q ∈ S', (Q.rep 2 / Q.rep 0)) *
      (∏ Q ∈ S', (Q.rep 0 / Q.rep 1)) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun Q hQ ↦ by obtain ⟨h0', h1', h2'⟩ := hnz Q hQ; field_simp
  have hmul : ((∏ a ∈ T₀, a) * (∏ a ∈ T₁, a) * (∏ a ∈ T₂, a)) *
      ((∏ Q ∈ S', (Q.rep 1 / Q.rep 2)) * (∏ Q ∈ S', (Q.rep 2 / Q.rep 0)) *
        (∏ Q ∈ S', (Q.rep 0 / Q.rep 1))) = -1 := by
    calc _ = ((∏ a ∈ T₀, a) * ∏ Q ∈ S', (Q.rep 1 / Q.rep 2)) *
          ((∏ a ∈ T₁, a) * ∏ Q ∈ S', (Q.rep 2 / Q.rep 0)) *
          ((∏ a ∈ T₂, a) * ∏ Q ∈ S', (Q.rep 0 / Q.rep 1)) := by ring
      _ = (-1) * (-1) * (-1) := by rw [hp0, hp1, hp2]
      _ = -1 := by ring
  rwa [hprod1, mul_one] at hmul

/-- **Segre's Lemma of Tangents for a `(p + 1)`-arc** in `PG(2, p)`: if `[1,0,0], [0,1,0], [0,0,1]`
belong to a `(p + 1)`-arc with tangent lines `y = a₁ z`, `z = a₂ x`, `x = a₃ y`, then
`a₁ * a₂ * a₃ = -1`. -/
theorem segre_lemma_of_tangents_card_add_one {p : ℕ} [Fact p.Prime]
    {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))} (hS : IsProjectiveArc S) (hcard : S.card = p + 1)
    (h0 : Projectivization.mk (ZMod p) (![1, 0, 0] : Fin 3 → ZMod p) (by simp) ∈ S)
    (h1 : Projectivization.mk (ZMod p) (![0, 1, 0] : Fin 3 → ZMod p) (by simp) ∈ S)
    (h2 : Projectivization.mk (ZMod p) (![0, 0, 1] : Fin 3 → ZMod p) (by simp) ∈ S)
    {a₁ a₂ a₃ : ZMod p}
    (ht0 : IsArcTangentLine S (Projectivization.mk (ZMod p) (![1, 0, 0] : Fin 3 → ZMod p) (by simp))
      (Projectivization.mk (ZMod p) (![0, 1, -a₁] : Fin 3 → ZMod p) (by simp)))
    (ht1 : IsArcTangentLine S (Projectivization.mk (ZMod p) (![0, 1, 0] : Fin 3 → ZMod p) (by simp))
      (Projectivization.mk (ZMod p) (![-a₂, 0, 1] : Fin 3 → ZMod p) (by simp)))
    (ht2 : IsArcTangentLine S (Projectivization.mk (ZMod p) (![0, 0, 1] : Fin 3 → ZMod p) (by simp))
      (Projectivization.mk (ZMod p) (![1, -a₃, 0] : Fin 3 → ZMod p) (by simp))) :
    a₁ * a₂ * a₃ = -1 := by
  classical
  simpa using segre_lemma_general hS h0 h1 h2 {a₁} {a₂} {a₃}
    (fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; exact ht0)
    (by rw [Finset.card_singleton, hcard]; omega)
    (fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; exact ht1)
    (by rw [Finset.card_singleton, hcard]; omega)
    (fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; exact ht2)
    (by rw [Finset.card_singleton, hcard]; omega)

/-- **Segre's Lemma of Tangents for a `p`-arc** in `PG(2, p)`: if `[1,0,0], [0,1,0], [0,0,1]`
belong to a `p`-arc with distinct pairs of tangent lines `y = a₁ z, y = b₁ z` at `[1,0,0]`,
`z = a₂ x, z = b₂ x` at `[0,1,0]`, and `x = a₃ y, x = b₃ y` at `[0,0,1]`, then
`(a₁ * b₁) * (a₂ * b₂) * (a₃ * b₃) = -1`. -/
theorem segre_lemma_of_tangents_card {p : ℕ} [Fact p.Prime]
    {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))} (hS : IsProjectiveArc S) (hcard : S.card = p)
    (h0 : Projectivization.mk (ZMod p) (![1, 0, 0] : Fin 3 → ZMod p) (by simp) ∈ S)
    (h1 : Projectivization.mk (ZMod p) (![0, 1, 0] : Fin 3 → ZMod p) (by simp) ∈ S)
    (h2 : Projectivization.mk (ZMod p) (![0, 0, 1] : Fin 3 → ZMod p) (by simp) ∈ S)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ZMod p} (h1_ne : a₁ ≠ b₁) (h2_ne : a₂ ≠ b₂) (h3_ne : a₃ ≠ b₃)
    (ht0a : IsArcTangentLine S
      (Projectivization.mk (ZMod p) (![1, 0, 0] : Fin 3 → ZMod p) (by simp))
      (Projectivization.mk (ZMod p) (![0, 1, -a₁] : Fin 3 → ZMod p) (by simp)))
    (ht0b : IsArcTangentLine S
      (Projectivization.mk (ZMod p) (![1, 0, 0] : Fin 3 → ZMod p) (by simp))
      (Projectivization.mk (ZMod p) (![0, 1, -b₁] : Fin 3 → ZMod p) (by simp)))
    (ht1a : IsArcTangentLine S
      (Projectivization.mk (ZMod p) (![0, 1, 0] : Fin 3 → ZMod p) (by simp))
      (Projectivization.mk (ZMod p) (![-a₂, 0, 1] : Fin 3 → ZMod p) (by simp)))
    (ht1b : IsArcTangentLine S
      (Projectivization.mk (ZMod p) (![0, 1, 0] : Fin 3 → ZMod p) (by simp))
      (Projectivization.mk (ZMod p) (![-b₂, 0, 1] : Fin 3 → ZMod p) (by simp)))
    (ht2a : IsArcTangentLine S
      (Projectivization.mk (ZMod p) (![0, 0, 1] : Fin 3 → ZMod p) (by simp))
      (Projectivization.mk (ZMod p) (![1, -a₃, 0] : Fin 3 → ZMod p) (by simp)))
    (ht2b : IsArcTangentLine S
      (Projectivization.mk (ZMod p) (![0, 0, 1] : Fin 3 → ZMod p) (by simp))
      (Projectivization.mk (ZMod p) (![1, -b₃, 0] : Fin 3 → ZMod p) (by simp))) :
    (a₁ * b₁) * (a₂ * b₂) * (a₃ * b₃) = -1 := by
  classical
  have h := segre_lemma_general hS h0 h1 h2 {a₁, b₁} {a₂, b₂} {a₃, b₃}
    (fun a ha ↦ (Finset.mem_insert.mp ha).elim (· ▸ ht0a)
      fun hb ↦ Finset.mem_singleton.mp hb ▸ ht0b)
    (by rw [Finset.card_pair h1_ne, hcard]; omega)
    (fun a ha ↦ (Finset.mem_insert.mp ha).elim (· ▸ ht1a)
      fun hb ↦ Finset.mem_singleton.mp hb ▸ ht1b)
    (by rw [Finset.card_pair h2_ne, hcard]; omega)
    (fun a ha ↦ (Finset.mem_insert.mp ha).elim (· ▸ ht2a)
      fun hb ↦ Finset.mem_singleton.mp hb ▸ ht2b)
    (by rw [Finset.card_pair h3_ne, hcard]; omega)
  simpa [Finset.prod_pair h1_ne, Finset.prod_pair h2_ne, Finset.prod_pair h3_ne] using h

end ProjectiveArcs

/-! ### Part 3 & Part 4: Segre's Theorem and the `p = 5` Extension -/

section SegreTheorem

private noncomputable def standardConic (p : ℕ) [Fact p.Prime] :
    Finset (ℙ (ZMod p) (Fin 3 → ZMod p)) := by
  classical
  have : Fintype (ℙ (ZMod p) (Fin 3 → ZMod p)) := Fintype.ofFinite _
  exact Finset.univ.filter fun P ↦ P.rep 0 * P.rep 1 + P.rep 1 * P.rep 2 + P.rep 2 * P.rep 0 = 0

private lemma mem_standardConic_iff {p : ℕ} [Fact p.Prime] (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    P ∈ standardConic p ↔ P.rep 0 * P.rep 1 + P.rep 1 * P.rep 2 + P.rep 2 * P.rep 0 = 0 := by
  classical simp [standardConic]

private lemma e_mem_standardConic (p : ℕ) [Fact p.Prime] :
    e0 p ∈ standardConic p ∧ e1 p ∈ standardConic p ∧ e2 p ∈ standardConic p := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [mem_standardConic_iff]
  · obtain ⟨c, hc⟩ := exists_unit_smul_rep_mk (v := (![1, 0, 0] : Fin 3 → ZMod p)) (by simp)
    rw [e0, hc]; simp
  · obtain ⟨c, hc⟩ := exists_unit_smul_rep_mk (v := (![0, 1, 0] : Fin 3 → ZMod p)) (by simp)
    rw [e1, hc]; simp
  · obtain ⟨c, hc⟩ := exists_unit_smul_rep_mk (v := (![0, 0, 1] : Fin 3 → ZMod p)) (by simp)
    rw [e2, hc]; simp

private noncomputable def conicParam (p : ℕ) [Fact p.Prime] :
    Option (ZMod p) → ℙ (ZMod p) (Fin 3 → ZMod p)
  | none => e1 p
  | some t => Projectivization.mk (ZMod p) ![-t, t * (t + 1), t + 1] (fun h ↦ by
      have h0 : -t = 0 := by simpa using congr_fun h 0
      have h2 : t + 1 = 0 := by simpa using congr_fun h 2
      exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination h0 + h2))

private lemma conicParam_injective (p : ℕ) [Fact p.Prime] : Function.Injective (conicParam p) := by
  intro o₁ o₂ h; cases o₁ with
  | none => cases o₂ with
    | none => rfl
    | some t =>
      dsimp only [conicParam, e1] at h; rw [Projectivization.mk_eq_mk_iff] at h; rcases h with ⟨c,
        hc⟩
      have h0 : (c : ZMod p) * (-t) = 0 := by simpa [Units.smul_def] using congr_fun hc 0
      have h2 : (c : ZMod p) * t + (c : ZMod p) = 0 := by
        simpa [Units.smul_def, mul_add] using congr_fun hc 2
      exact (c.ne_zero (by linear_combination h0 + h2)).elim
  | some t₁ => cases o₂ with
    | none =>
      dsimp only [conicParam, e1] at h; rw [Projectivization.mk_eq_mk_iff] at h; rcases h with ⟨c,
        hc⟩
      have h0 : (c : ZMod p) * 0 = -t₁ := by simpa [Units.smul_def] using congr_fun hc 0
      have h2 : (c : ZMod p) * 0 = t₁ + 1 := by simpa [Units.smul_def] using congr_fun hc 2
      exact ((one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination -h0 - h2)).elim
    | some t₂ =>
      dsimp only [conicParam] at h; rw [Projectivization.mk_eq_mk_iff] at h; rcases h with ⟨c, hc⟩
      have h0 : (c : ZMod p) * (-t₂) = -t₁ := by simpa [Units.smul_def] using congr_fun hc 0
      have h2 : (c : ZMod p) * t₂ + (c : ZMod p) = t₁ + 1 := by
        simpa [Units.smul_def, mul_add] using congr_fun hc 2
      have hc1 : (c : ZMod p) = 1 := by linear_combination h0 + h2
      rw [hc1, one_mul] at h2; exact congr_arg some (by linear_combination -h2)

private lemma standardConic_eq_image (p : ℕ) [Fact p.Prime]
    [DecidableEq (ℙ (ZMod p) (Fin 3 → ZMod p))] :
    standardConic p = Finset.univ.image (conicParam p) := by
  ext P; simp only [mem_standardConic_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hC; by_cases hz : P.rep 2 = 0
    · by_cases hx : P.rep 0 = 0
      · refine ⟨none, ?_⟩; symm
        rw [conicParam, e1, ← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff]
        have hy : P.rep 1 ≠ 0 :=
          fun hy ↦ P.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
        exact ⟨Units.mk0 (P.rep 1) hy, funext fun i ↦ by fin_cases i <;> simp [hx, hz]⟩
      · refine ⟨some (-1), ?_⟩; symm
        rw [conicParam, ← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff]
        have hy : P.rep 1 = 0 := by
          rw [hz, mul_zero, zero_mul, add_zero, add_zero] at hC
          exact (mul_eq_zero.mp hC).resolve_left hx
        exact ⟨Units.mk0 (P.rep 0) hx, funext fun i ↦ by fin_cases i <;> simp [hy, hz]⟩
    · let t := P.rep 1 / P.rep 2; have hty : P.rep 1 = t * P.rep 2 := (div_mul_cancel₀ _ hz).symm
      have ht1 : t + 1 ≠ 0 := fun h0 ↦ by
        have h1 : P.rep 1 + P.rep 2 = 0 := by rw [hty]; linear_combination P.rep 2 * h0
        rcases mul_eq_zero.mp (by linear_combination hC - P.rep 0 * h1 : P.rep 1 * P.rep 2 = 0)
          with hy | hz'
        · rw [hy, zero_add] at h1; exact hz h1
        · exact hz hz'
      refine ⟨some t, ?_⟩; symm
      rw [conicParam, ← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (P.rep 2 / (t + 1)) (div_ne_zero hz ht1), funext fun i ↦ ?_⟩
      fin_cases i
      · change (P.rep 2 / (t + 1)) * (-t) = P.rep 0
        have hx : P.rep 0 * (t + 1) = -t * P.rep 2 :=
          mul_right_cancel₀ hz (by linear_combination hC - (P.rep 0 + P.rep 2) * hty)
        rw [div_mul_eq_mul_div, div_eq_iff ht1]; linear_combination -hx
      · change (P.rep 2 / (t + 1)) * (t * (t + 1)) = P.rep 1; rw [hty]; field_simp
      · change (P.rep 2 / (t + 1)) * (t + 1) = P.rep 2; exact div_mul_cancel₀ _ ht1
  · rintro ⟨o, rfl⟩; cases o with
    | none => exact (mem_standardConic_iff _).mp (e_mem_standardConic p).2.1
    | some t =>
      obtain ⟨c, hc⟩ := exists_unit_smul_rep_mk (v := ![-t, t * (t + 1), t + 1]) (fun h ↦ by
        have h0 : -t = 0 := by simpa using congr_fun h 0
        have h2 : t + 1 = 0 := by simpa using congr_fun h 2
        exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination h0 + h2))
      rw [conicParam, hc]
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma card_standardConic (p : ℕ) [Fact p.Prime] : (standardConic p).card = p + 1 := by
  classical
  rw [standardConic_eq_image, Finset.card_image_of_injective _ (conicParam_injective p),
    Finset.card_univ, Fintype.card_option, ZMod.card]

private lemma isProjectiveArc_standardConic (p : ℕ) [Fact p.Prime] :
    IsProjectiveArc (standardConic p) := by
  classical
  intro P₁ h1 P₂ h2 P₃ h3 h12 h13 h23; rw [standardConic_eq_image] at h1 h2 h3
  rcases Finset.mem_image.mp h1 with ⟨o₁, -, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨o₂, -, rfl⟩
  rcases Finset.mem_image.mp h3 with ⟨o₃, -, rfl⟩
  have h12' : o₁ ≠ o₂ := fun h ↦ h12 (h ▸ rfl); have h13' : o₁ ≠ o₃ := fun h ↦ h13 (h ▸ rfl)
  have h23' : o₂ ≠ o₃ := fun h ↦ h23 (h ▸ rfl)
  cases o₁ <;> cases o₂ <;> cases o₃
  · exact (h12' rfl).elim
  · exact (h12' rfl).elim
  · exact (h13' rfl).elim
  · rename_i t₂ t₃; rw [conicParam, conicParam, conicParam, e1, det_mk_ne_zero_iff,
      show (Matrix.of ![![(0 : ZMod p), 1, 0], ![-t₂, t₂ * (t₂ + 1), t₂ + 1],
        ![-t₃, t₃ * (t₃ + 1), t₃ + 1]]).det = t₂ - t₃ by rw [det_rows_fin3]; simp; ring]
    exact sub_ne_zero.mpr fun h ↦ h23' (congr_arg some h)
  · exact (h23' rfl).elim
  · rename_i t₁ t₃; rw [conicParam, conicParam, conicParam, e1, det_mk_ne_zero_iff,
      show (Matrix.of ![![-t₁, t₁ * (t₁ + 1), t₁ + 1], ![(0 : ZMod p), 1, 0],
        ![-t₃, t₃ * (t₃ + 1), t₃ + 1]]).det = t₃ - t₁ by rw [det_rows_fin3]; simp; ring]
    exact sub_ne_zero.mpr fun h ↦ h13' (congr_arg some h.symm)
  · rename_i t₁ t₂; rw [conicParam, conicParam, conicParam, e1, det_mk_ne_zero_iff,
      show (Matrix.of ![![-t₁, t₁ * (t₁ + 1), t₁ + 1], ![-t₂, t₂ * (t₂ + 1), t₂ + 1],
        ![(0 : ZMod p), 1, 0]]).det = t₁ - t₂ by rw [det_rows_fin3]; simp; ring]
    exact sub_ne_zero.mpr fun h ↦ h12' (congr_arg some h)
  · rename_i t₁ t₂ t₃; rw [conicParam, conicParam, conicParam, det_mk_ne_zero_iff,
      show (Matrix.of ![![-t₁, t₁ * (t₁ + 1), t₁ + 1], ![-t₂, t₂ * (t₂ + 1), t₂ + 1],
        ![-t₃, t₃ * (t₃ + 1), t₃ + 1]]).det = -(t₁ - t₂) * (t₂ - t₃) * (t₃ - t₁) by
        rw [det_rows_fin3]; simp; ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ h12' (h ▸ rfl)))
      (sub_ne_zero.mpr fun h ↦ h23' (h ▸ rfl))) (sub_ne_zero.mpr fun h ↦ h13' (h.symm ▸ rfl))

private lemma segre_triangle_rel {p : ℕ} [Fact p.Prime] {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))}
    (hS : IsProjectiveArc S) (hcard : S.card =
      p + 1) (h0 : e0 p ∈ S) (h1 : e1 p ∈ S) (h2 : e2 p ∈ S)
    (ht1 : IsArcTangentLine S (e1 p) (mkL1 (-1))) (ht2 : IsArcTangentLine S (e2 p) (mkL2 (-1)))
    {P L : ℙ (ZMod p) (Fin 3 → ZMod p)} (hPS : P ∈ S)
    (hP0 : P ≠ e0 p) (hP1 : P ≠ e1 p) (hP2 : P ≠ e2 p) (htP : IsArcTangentLine S P L) :
    L.rep 2 * (P.rep 0 + P.rep 2) = L.rep 1 * (P.rep 0 + P.rep 1) := by
  classical
  have hP' : P ∈ ((S.erase (e0 p)).erase (e1 p)).erase (e2 p) :=
    Finset.mem_erase.mpr ⟨hP2, Finset.mem_erase.mpr ⟨hP1, Finset.mem_erase.mpr ⟨hP0, hPS⟩⟩⟩
  obtain ⟨hx, -, -⟩ := (segre_vertex_e0 hS h0 h1 h2).1 P hP'
  have hLv : L.rep 1 ≠ 0 := fun h0' ↦ hP1 (htP.2 (e1 p) h1 (by
    rw [e1, ← Projectivization.mk_rep L, dot_mk_eq_zero_iff]; simp [Fin.sum_univ_three, h0'])).symm
  have hxy : P.rep 0 + P.rep 1 ≠ 0 := fun h0' ↦ hP2 (ht2.2 P hPS (by
    rw [mkL2, ← Projectivization.mk_rep P, dot_mk_eq_zero_iff]; simp [Fin.sum_univ_three, h0']))
  let M : Matrix (Fin 3) (Fin 3) (ZMod p) := !![P.rep 0, 0, 0; P.rep 1, 1, 0; P.rep 2, 0, 1]
  let MGL := Matrix.GeneralLinearGroup.mkOfDetNeZero M (by simpa [M, Matrix.det_fin_three] using hx)
  let A := MGL⁻¹
  have hA_P : mapProj A P = e0 p := by
    apply mapProj_injective MGL; rw [mapProj_inv_right, e0, mapProj_mk]; symm
    exact (mk_eq_of_eq (by ext i; fin_cases i <;>
      simp [MGL, M, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three])).trans (Projectivization.mk_rep _)
  have hA_e1 : mapProj A (e1 p) = e1 p := by
    apply mapProj_injective MGL; rw [mapProj_inv_right, e1, mapProj_mk]; symm
    exact mk_eq_of_eq (by ext i; fin_cases i <;>
      simp [MGL, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have hA_e2 : mapProj A (e2 p) = e2 p := by
    apply mapProj_injective MGL; rw [mapProj_inv_right, e2, mapProj_mk]; symm
    exact mk_eq_of_eq (by ext i; fin_cases i <;>
      simp [MGL, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have hdual : (dualGL A).val = M.transpose := by simp [dualGL, A, MGL]
  have hL_im : mapProj (dualGL A) L = mkL0 (-L.rep 2 / L.rep 1) := by
    rw [mapProj, mkL0, Projectivization.mk_eq_mk_iff, hdual]
    refine ⟨Units.mk0 (L.rep 1) hLv, funext fun i ↦ ?_⟩; fin_cases i
    · have hdot := htP.1; simp only [Fin.sum_univ_three] at hdot
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination -hdot
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · change L.rep 1 * -(-L.rep 2 / L.rep 1) = M.transpose.mulVec L.rep 2
      rw [neg_div, neg_neg, mul_div_cancel₀ _ hLv]
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hL1_im : mapProj (dualGL A) (mkL1 (-1)) = mkL1 (-(P.rep 0 + P.rep 2)) := by
    simp only [mkL1, mapProj_mk, Projectivization.mk_eq_mk_iff, hdual]
    exact ⟨1, funext fun i ↦ by fin_cases i <;> simp [M, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]⟩
  have hL2_im : mapProj (dualGL A) (mkL2 (-1)) = mkL2 (-1 / (P.rep 0 + P.rep 1)) := by
    simp only [mkL2, mapProj_mk, Projectivization.mk_eq_mk_iff, hdual]
    refine ⟨Units.mk0 (P.rep 0 + P.rep 1) hxy, funext fun i ↦ ?_⟩; fin_cases i
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Units.smul_def]; field_simp [hxy]
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hseg := segre_lemma_general ((isProjectiveArc_image_mapProj A).mpr hS)
    (hA_P ▸ Finset.mem_image_of_mem _ hPS) (hA_e1 ▸ Finset.mem_image_of_mem _ h1)
    (hA_e2 ▸ Finset.mem_image_of_mem _ h2)
    {-L.rep 2 / L.rep 1} {-(P.rep 0 + P.rep 2)} {-1 / (P.rep 0 + P.rep 1)}
    (fun a ha ↦ by rw [Finset.mem_singleton.mp ha, ← hA_P, ← hL_im]
                   exact (isArcTangentLine_image_mapProj A P L).mpr htP)
    (by rw [Finset.card_singleton, Finset.card_image_of_injective _ (mapProj_injective A),
      hcard]; omega)
    (fun a ha ↦ by rw [Finset.mem_singleton.mp ha, ← hA_e1, ← hL1_im]
                   exact (isArcTangentLine_image_mapProj A (e1 p) _).mpr ht1)
    (by rw [Finset.card_singleton, Finset.card_image_of_injective _ (mapProj_injective A),
      hcard]; omega)
    (fun a ha ↦ by rw [Finset.mem_singleton.mp ha, ← hA_e2, ← hL2_im]
                   exact (isArcTangentLine_image_mapProj A (e2 p) _).mpr ht2)
    (by rw [Finset.card_singleton, Finset.card_image_of_injective _ (mapProj_injective A),
      hcard]; omega)
  simp only [Finset.prod_singleton] at hseg; field_simp [hLv, hxy] at hseg; linear_combination -hseg

/-- **Segre's Theorem**: every `(p + 1)`-arc in `PG(2, p)` for an odd prime `p` is the zero locus
of a non-degenerate symmetric bilinear form (a smooth conic). -/
theorem exists_smooth_conic_eq_of_isProjectiveArc_card_add_one {p : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))}
    (hS : IsProjectiveArc S) (hcard : S.card = p + 1) :
    ∃ M : Matrix (Fin 3) (Fin 3) (ZMod p), M.IsSymm ∧ M.det ≠ 0 ∧
      ∀ P : ℙ (ZMod p) (Fin 3 → ZMod p), P ∈ S ↔ dotProduct P.rep (M.mulVec P.rep) = 0 := by
  classical
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; rcases hp_odd with ⟨k, hk⟩; omega
  have h2ne : (2 : ZMod p) ≠ 0 := fun h20 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)); omega
  obtain ⟨P₁, hP1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨P₂, hP2e⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hP1]; omega)
  obtain ⟨P₃, hP3e⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hP2e, Finset.card_erase_of_mem hP1]; omega)
  obtain ⟨B0, hB1, hB2, hB3⟩ := exists_mapProj_basis
    (hS P₁ hP1 P₂ (Finset.mem_of_mem_erase hP2e) P₃
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hP3e)) (Finset.mem_erase.mp hP2e).1.symm
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hP3e)).1.symm (Finset.mem_erase.mp hP3e).1.symm)
  let S0 := S.image (mapProj B0)
  have hS0 : IsProjectiveArc S0 := (isProjectiveArc_image_mapProj B0).mpr hS
  have hc0 : S0.card = p + 1 := by
    rw [Finset.card_image_of_injective _ (mapProj_injective _), hcard]
  have he0_0 : e0 p ∈ S0 := hB1 ▸ Finset.mem_image_of_mem _ hP1
  have he1_0 : e1 p ∈ S0 := hB2 ▸ Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hP2e)
  have he2_0 : e2 p ∈ S0 :=
    hB3 ▸ Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hP3e))
  have hex_tan : ∀ {T : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))}, IsProjectiveArc T → T.card = p + 1 →
      e0 p ∈ T → e1 p ∈ T → e2 p ∈ T →
      ∃ a : ZMod p, a ≠ 0 ∧ IsArcTangentLine T (e0 p) (mkL0 a) := by
    intro T hT hcT h0' h1' h2'
    obtain ⟨L, hL⟩ := Finset.card_pos.mp
      (by rw [card_tangents_of_isProjectiveArc hT h0', hcT]; omega : 0 < (tangents T (e0 p)).card)
    rw [mem_tangents_iff] at hL
    have hL0 : L.rep 0 = 0 := by
      simpa [Fin.sum_univ_three] using (dot_mk_eq_zero_iff L.rep_ne_zero
        (v := (![1, 0, 0] : Fin 3 → ZMod p)) (by simp)).mp
        (by simpa [e0, Projectivization.mk_rep] using hL.1)
    have hL1 : L.rep 1 ≠ 0 := fun h0'' ↦ (e0_ne_e1 p).symm (hL.2 (e1 p) h1' (by
      rw [e1, ← Projectivization.mk_rep L, dot_mk_eq_zero_iff]; simp [Fin.sum_univ_three, h0'']))
    have hL2 : L.rep 2 ≠ 0 := fun h0'' ↦ (e0_ne_e2 p).symm (hL.2 (e2 p) h2' (by
      rw [e2, ← Projectivization.mk_rep L, dot_mk_eq_zero_iff]; simp [Fin.sum_univ_three, h0'']))
    set a := -L.rep 2 / L.rep 1; refine ⟨a, div_ne_zero (neg_ne_zero.mpr hL2) hL1, ?_⟩
    have hLeq : L = mkL0 a := by
      rw [mkL0, ← Projectivization.mk_rep L, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 (L.rep 1) hL1, funext fun i ↦ by
        fin_cases i
        · simp [hL0]
        · simp
        · simp [a, Units.smul_def, mul_div_cancel₀ _ hL1]⟩
    exact hLeq ▸ hL
  obtain ⟨hr0, hr1, hr2⟩ := mapProj_rot_e p
  obtain ⟨a₁, ha1, ht0_0⟩ := hex_tan hS0 hc0 he0_0 he1_0 he2_0
  obtain ⟨a₂, ha2, ht1_r⟩ := hex_tan ((isProjectiveArc_image_mapProj (rotGL p)).mpr hS0)
    (by rw [Finset.card_image_of_injective _ (mapProj_injective _), hc0])
    (hr1 ▸ Finset.mem_image_of_mem _ he1_0) (hr2 ▸ Finset.mem_image_of_mem _ he2_0)
    (hr0 ▸ Finset.mem_image_of_mem _ he0_0)
  have ht1_0 : IsArcTangentLine S0 (e1 p) (mkL1 a₂) := by
    rw [← isArcTangentLine_image_mapProj (rotGL p), dualGL_rotGL, hr1,
      (mapProj_rot_L a₂).1]; exact ht1_r
  obtain ⟨a₃, ha3, ht2_r⟩ := hex_tan
    ((isProjectiveArc_image_mapProj (rotGL p)).mpr
      ((isProjectiveArc_image_mapProj (rotGL p)).mpr hS0))
    (by rw [Finset.card_image_of_injective _ (mapProj_injective _),
        Finset.card_image_of_injective _ (mapProj_injective _), hc0])
    (hr1 ▸ Finset.mem_image_of_mem _ (hr2 ▸ Finset.mem_image_of_mem _ he2_0))
    (hr2 ▸ Finset.mem_image_of_mem _ (hr0 ▸ Finset.mem_image_of_mem _ he0_0))
    (hr0 ▸ Finset.mem_image_of_mem _ (hr1 ▸ Finset.mem_image_of_mem _ he1_0))
  have ht2_0 : IsArcTangentLine S0 (e2 p) (mkL2 a₃) := by
    rw [← isArcTangentLine_image_mapProj (rotGL p), ← isArcTangentLine_image_mapProj (rotGL p),
      dualGL_rotGL, hr2, hr1, (mapProj_rot_L a₃).2.1, (mapProj_rot_L a₃).1]; exact ht2_r
  have hprod_a : a₁ * a₂ * a₃ = -1 :=
    segre_lemma_of_tangents_card_add_one hS0 hc0 he0_0 he1_0 he2_0 ht0_0 ht1_0 ht2_0
  let D := diagGL (one_ne_zero : (1 : ZMod p) ≠ 0) (inv_ne_zero (mul_ne_zero ha1 ha2))
    (inv_ne_zero (neg_ne_zero.mpr ha2))
  obtain ⟨hDe0, hDe1, hDe2⟩ := mapProj_diagGL_e (one_ne_zero : (1 : ZMod p) ≠ 0)
    (inv_ne_zero (mul_ne_zero ha1 ha2)) (inv_ne_zero (neg_ne_zero.mpr ha2))
  let S1 := S0.image (mapProj D)
  have hS1 : IsProjectiveArc S1 := (isProjectiveArc_image_mapProj D).mpr hS0
  have hc1 : S1.card = p + 1 := by rw [Finset.card_image_of_injective _ (mapProj_injective D), hc0]
  have he0_1 : e0 p ∈ S1 := hDe0 ▸ Finset.mem_image_of_mem _ he0_0
  have he1_1 : e1 p ∈ S1 := hDe1 ▸ Finset.mem_image_of_mem _ he1_0
  have he2_1 : e2 p ∈ S1 := hDe2 ▸ Finset.mem_image_of_mem _ he2_0
  have hDdual : dualGL D = diagGL one_ne_zero (mul_ne_zero ha1 ha2) (neg_ne_zero.mpr ha2) := by
    simp only [D, dualGL_diagGL, inv_one, inv_inv]
  have ht0_1 : IsArcTangentLine S1 (e0 p) (mkL0 (-1)) := by
    have h := (isArcTangentLine_image_mapProj D (e0 p) (mkL0 a₁)).mpr ht0_0
    rw [hDe0, hDdual, mkL0, mapProj_mk] at h; convert h using 1
    rw [mkL0, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (a₁ * a₂)⁻¹ (inv_ne_zero (mul_ne_zero ha1 ha2)), funext fun i ↦ by
      rw [diagGL_mulVec]; fin_cases i <;> simp [Units.smul_def] <;> field_simp⟩
  have ht1_1 : IsArcTangentLine S1 (e1 p) (mkL1 (-1)) := by
    have h := (isArcTangentLine_image_mapProj D (e1 p) (mkL1 a₂)).mpr ht1_0
    rw [hDe1, hDdual, mkL1, mapProj_mk] at h; convert h using 1
    rw [mkL1, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (-a₂)⁻¹ (inv_ne_zero (neg_ne_zero.mpr ha2)), funext fun i ↦ by
      rw [diagGL_mulVec]; fin_cases i <;> simp [Units.smul_def] <;> field_simp⟩
  have ht2_1 : IsArcTangentLine S1 (e2 p) (mkL2 (-1)) := by
    have h := (isArcTangentLine_image_mapProj D (e2 p) (mkL2 a₃)).mpr ht2_0
    rw [hDe2, hDdual, mkL2, mapProj_mk] at h; convert h using 1
    rw [mkL2, Projectivization.mk_eq_mk_iff]
    exact ⟨1, funext fun i ↦ by
      rw [diagGL_mulVec]; fin_cases i <;> simp; linear_combination -hprod_a⟩
  have hS1_sub : S1 ⊆ standardConic p := fun P hP ↦ by
    by_cases hP0 : P = e0 p; · exact hP0 ▸ (e_mem_standardConic p).1
    by_cases hP1 : P = e1 p; · exact hP1 ▸ (e_mem_standardConic p).2.1
    by_cases hP2 : P = e2 p; · exact hP2 ▸ (e_mem_standardConic p).2.2
    rw [mem_standardConic_iff]
    obtain ⟨L, hL⟩ := Finset.card_pos.mp
      (by rw [card_tangents_of_isProjectiveArc hS1 hP, hc1]; omega : 0 < (tangents S1 P).card)
    rw [mem_tangents_iff] at hL
    have hLw : L.rep 2 ≠ 0 := fun h0' ↦ hP2 (hL.2 (e2 p) he2_1 (by
      rw [e2, ← Projectivization.mk_rep L, dot_mk_eq_zero_iff]; simp [Fin.sum_univ_three,
        h0'])).symm
    have heq0 := segre_triangle_rel hS1 hc1 he0_1 he1_1 he2_1 ht1_1 ht2_1 hP hP0 hP1 hP2 hL
    have hT1 : IsArcTangentLine (S1.image (mapProj (rotGL p))) (e1 p) (mkL1 (-1)) := by
      have := (isArcTangentLine_image_mapProj (rotGL p) (e2 p) (mkL2 (-1))).mpr ht2_1
      rwa [dualGL_rotGL, hr2, (mapProj_rot_L (-1)).2.1] at this
    have hT2 : IsArcTangentLine (S1.image (mapProj (rotGL p))) (e2 p) (mkL2 (-1)) := by
      have := (isArcTangentLine_image_mapProj (rotGL p) (e0 p) (mkL0 (-1))).mpr ht0_1
      rwa [dualGL_rotGL, hr0, (mapProj_rot_L (-1)).2.2] at this
    have hL1_tan : IsArcTangentLine (S1.image (mapProj (rotGL p))) (mapProj (rotGL p) P)
        (mapProj (rotGL p) L) := by
      have := (isArcTangentLine_image_mapProj (rotGL p) P L).mpr hL; rwa [dualGL_rotGL] at this
    have hrel1 := segre_triangle_rel ((isProjectiveArc_image_mapProj _).mpr hS1)
      (by rw [Finset.card_image_of_injective _ (mapProj_injective _), hc1])
      (hr1 ▸ Finset.mem_image_of_mem _ he1_1) (hr2 ▸ Finset.mem_image_of_mem _ he2_1)
      (hr0 ▸ Finset.mem_image_of_mem _ he0_1) hT1 hT2 (Finset.mem_image_of_mem _ hP)
      (fun h ↦ hP1 (mapProj_injective _ (h.trans hr1.symm)))
      (fun h ↦ hP2 (mapProj_injective _ (h.trans hr2.symm)))
      (fun h ↦ hP0 (mapProj_injective _ (h.trans hr0.symm))) hL1_tan
    obtain ⟨c1, hc1'⟩ := rot_rep P; obtain ⟨c2, hc2'⟩ := rot_rep L; rw [hc1', hc2'] at hrel1
    have heq1 : L.rep 0 * (P.rep 1 + P.rep 0) = L.rep 2 * (P.rep 1 + P.rep 2) := by
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hrel1
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hrel1 : (c2 : ZMod p) *
        (c1 : ZMod p) * (L.rep 0 * (P.rep 1 + P.rep 0) - L.rep 2 * (P.rep 1 + P.rep 2)) =
          0)).resolve_left (mul_ne_zero c2.ne_zero c1.ne_zero))
    have hdot : L.rep 0 * P.rep 0 + L.rep 1 * P.rep 1 + L.rep 2 * P.rep 2 = 0 := by
      simpa [Fin.sum_univ_three] using hL.1
    exact (mul_eq_zero.mp (by
      linear_combination (P.rep 0 + P.rep 1) * hdot - P.rep 0 * heq1 + P.rep 1 * heq0 :
        (2 : ZMod p) * L.rep 2 *
          (P.rep 0 * P.rep 1 + P.rep 1 * P.rep 2 + P.rep 2 * P.rep 0) = 0)).resolve_left
      (mul_ne_zero h2ne hLw)
  have hS1_eq : S1 = standardConic p :=
    Finset.eq_of_subset_of_card_le hS1_sub (by rw [card_standardConic, hc1])
  let A := D * B0; let Mstd : Matrix (Fin 3) (Fin 3) (ZMod p) := !![0, 1, 1; 1, 0, 1; 1, 1, 0]
  have hMstd_det : Mstd.det ≠ 0 := by
    rw [show Mstd.det = 2 by simp [Mstd, Matrix.det_fin_three]; ring]; exact h2ne
  refine ⟨A.val.transpose * Mstd * A.val, ?_, ?_, fun P ↦ ?_⟩
  · have hsym : Mstd.transpose = Mstd := by ext a b; fin_cases a <;> fin_cases b <;> rfl
    change (A.val.transpose * Mstd * A.val).transpose = _
    simp [Matrix.transpose_mul, Matrix.mul_assoc, hsym]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero A) hMstd_det)
      (Matrix.GeneralLinearGroup.det_ne_zero A)
  · have hmem : P ∈ S ↔ mapProj A P ∈ standardConic p := by
      rw [← hS1_eq, mapProj_mul]
      exact ⟨fun h ↦ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h), fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨Q, hQ, hQD⟩; rcases Finset.mem_image.mp hQ with ⟨R, hR,
          rfl⟩
        exact mapProj_injective B0 (mapProj_injective D hQD) ▸ hR⟩
    rw [hmem, mem_standardConic_iff]
    obtain ⟨c, hc⟩ := exists_unit_smul_rep_mk (mulVec_ne_zero A P.rep_ne_zero)
    rw [mapProj, hc]; set v := A.val.mulVec P.rep
    have hquad : dotProduct P.rep ((A.val.transpose * Mstd * A.val).mulVec P.rep) =
        2 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 0) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]; change dotProduct v (Mstd.mulVec v) = _
      simp [dotProduct, Matrix.mulVec, Mstd, Fin.sum_univ_three]; ring
    have hsc : (c • v) 0 * (c • v) 1 + (c • v) 1 * (c • v) 2 + (c • v) 2 * (c • v) 0 =
        (c : ZMod p) ^ 2 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 0) := by
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul]; ring
    rw [hquad, hsc]; simp [mul_eq_zero, h2ne, c.ne_zero]

/-- Every `5`-arc in `PG(2, p)` (for any prime `p ≥ 5`) extends to a `6`-arc by adding a point of
the unique smooth conic passing through the five points. -/
theorem exists_extend_isProjectiveArc_of_card_five {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    [DecidableEq (ℙ (ZMod p) (Fin 3 → ZMod p))]
    {S : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))} (hS : IsProjectiveArc S) (hcard : S.card = 5) :
    ∃ Q ∉ S, IsProjectiveArc (insert Q S) := by
  obtain ⟨P₁, h1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨P₂, h2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h1]; omega)
  obtain ⟨P₃, h3⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; omega)
  obtain ⟨P₄, h4⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h3,
    Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; omega)
  obtain ⟨P₅, h5⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h4,
    Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; omega)
  have h2' := Finset.mem_erase.mp h2; have h3' := Finset.mem_erase.mp h3
  have h3'' := Finset.mem_erase.mp h3'.2; have h4' := Finset.mem_erase.mp h4
  have h4'' := Finset.mem_erase.mp h4'.2; have h4''' := Finset.mem_erase.mp h4''.2
  have h5' := Finset.mem_erase.mp h5; have h5'' := Finset.mem_erase.mp h5'.2
  have h5''' := Finset.mem_erase.mp h5''.2; have h5'''' := Finset.mem_erase.mp h5'''.2
  have hSeq : S = {P₁, P₂, P₃, P₄, P₅} := by
    symm; refine Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> [exact h1; exact h2'.2; exact h3''.2;
        exact h4'''.2; exact h5''''.2]) ?_
    rw [hcard,
      Finset.card_insert_of_notMem (by simp [h2'.1.symm, h3''.1.symm, h4'''.1.symm, h5''''.1.symm]),
      Finset.card_insert_of_notMem (by simp [h3'.1.symm, h4''.1.symm, h5'''.1.symm]),
      Finset.card_insert_of_notMem (by simp [h4'.1.symm, h5''.1.symm]),
      Finset.card_insert_of_notMem (by simp [h5'.1.symm]), Finset.card_singleton]
  obtain ⟨B0, hB1, hB2, hB3⟩ := exists_mapProj_basis
    (hS P₁ h1 P₂ h2'.2 P₃ h3''.2 h2'.1.symm h3''.1.symm h3'.1.symm)
  let S0 := S.image (mapProj B0); let Q4 := mapProj B0 P₄
  have hS0 : IsProjectiveArc S0 := (isProjectiveArc_image_mapProj B0).mpr hS
  have hQ4_nz := (segre_vertex_e0 hS0 (hB1 ▸ Finset.mem_image_of_mem _ h1)
    (hB2 ▸ Finset.mem_image_of_mem _ h2'.2) (hB3 ▸ Finset.mem_image_of_mem _ h3''.2)).1 Q4
    (Finset.mem_erase.mpr ⟨fun h ↦ h4'.1 (mapProj_injective B0 (h.trans hB3.symm)),
      Finset.mem_erase.mpr ⟨fun h ↦ h4''.1 (mapProj_injective B0 (h.trans hB2.symm)),
        Finset.mem_erase.mpr ⟨fun h ↦ h4'''.1 (mapProj_injective B0 (h.trans hB1.symm)),
          Finset.mem_image_of_mem _ h4'''.2⟩⟩⟩)
  let D1 := diagGL (inv_ne_zero hQ4_nz.1) (inv_ne_zero hQ4_nz.2.1) (inv_ne_zero hQ4_nz.2.2)
  obtain ⟨hD1_e0, hD1_e1, hD1_e2⟩ := mapProj_diagGL_e
    (inv_ne_zero hQ4_nz.1) (inv_ne_zero hQ4_nz.2.1) (inv_ne_zero hQ4_nz.2.2)
  let S1 := S0.image (mapProj D1); let Q5 := mapProj D1 (mapProj B0 P₅)
  let e111 := Projectivization.mk (ZMod p) (![1, 1, 1] : Fin 3 → ZMod p) (by simp)
  have hD1_Q4 : mapProj D1 Q4 = e111 := by
    dsimp only [e111]; rw [mapProj, Projectivization.mk_eq_mk_iff]
    exact ⟨1, funext fun i ↦ by rw [diagGL_mulVec]; fin_cases i <;>
      simp [inv_mul_cancel₀ hQ4_nz.1, inv_mul_cancel₀ hQ4_nz.2.1, inv_mul_cancel₀ hQ4_nz.2.2]⟩
  have hS1 : IsProjectiveArc S1 := (isProjectiveArc_image_mapProj D1).mpr hS0
  have he0_S1 : e0 p ∈ S1 := hD1_e0 ▸ Finset.mem_image_of_mem _ (hB1 ▸ Finset.mem_image_of_mem _ h1)
  have he1_S1 : e1 p ∈ S1 :=
    hD1_e1 ▸ Finset.mem_image_of_mem _ (hB2 ▸ Finset.mem_image_of_mem _ h2'.2)
  have he2_S1 : e2 p ∈ S1 :=
    hD1_e2 ▸ Finset.mem_image_of_mem _ (hB3 ▸ Finset.mem_image_of_mem _ h3''.2)
  have he111_S1 : e111 ∈ S1 :=
    hD1_Q4 ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h4'''.2)
  have hQ5_S1 : Q5 ∈ S1 := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h5''''.2)
  have hQ5_ne0 : Q5 ≠ e0 p := fun h ↦ h5''''.1 (mapProj_injective B0
    (mapProj_injective D1 (h.trans (hD1_e0.symm.trans (congr_arg _ hB1.symm)))))
  have hQ5_ne1 : Q5 ≠ e1 p := fun h ↦ h5'''.1 (mapProj_injective B0
    (mapProj_injective D1 (h.trans (hD1_e1.symm.trans (congr_arg _ hB2.symm)))))
  have hQ5_ne2 : Q5 ≠ e2 p := fun h ↦ h5''.1 (mapProj_injective B0
    (mapProj_injective D1 (h.trans (hD1_e2.symm.trans (congr_arg _ hB3.symm)))))
  have hQ5_ne4 : Q5 ≠ e111 := fun h ↦ h5'.1 (mapProj_injective B0
    (mapProj_injective D1 (h.trans hD1_Q4.symm)))
  have hQ5_nz := (segre_vertex_e0 hS1 he0_S1 he1_S1 he2_S1).1 Q5
    (Finset.mem_erase.mpr ⟨hQ5_ne2, Finset.mem_erase.mpr ⟨hQ5_ne1,
      Finset.mem_erase.mpr ⟨hQ5_ne0, hQ5_S1⟩⟩⟩)
  set x := Q5.rep 0; set y := Q5.rep 1; set z := Q5.rep 2
  have hyz : y - z ≠ 0 := fun h0 ↦ by
    have hd := hS1 (e0 p) he0_S1 e111 he111_S1 Q5 hQ5_S1
      (fun h ↦ h4'''.1.symm (mapProj_injective B0 (mapProj_injective D1
        ((congr_arg _ hB1).trans (hD1_e0.trans (h.trans hD1_Q4.symm)))))) hQ5_ne0.symm hQ5_ne4.symm
    dsimp only [e111] at hd
    rw [e0, ← Projectivization.mk_rep Q5, det_mk_ne_zero_iff, det_rows_fin3] at hd
    exact hd (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; linear_combination -h0)
  have hzx : z - x ≠ 0 := fun h0 ↦ by
    have hd := hS1 (e1 p) he1_S1 e111 he111_S1 Q5 hQ5_S1
      (fun h ↦ h4''.1.symm (mapProj_injective B0 (mapProj_injective D1
        ((congr_arg _ hB2).trans (hD1_e1.trans (h.trans hD1_Q4.symm)))))) hQ5_ne1.symm hQ5_ne4.symm
    dsimp only [e111] at hd
    rw [e1, ← Projectivization.mk_rep Q5, det_mk_ne_zero_iff, det_rows_fin3] at hd
    exact hd (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; linear_combination -h0)
  have hxy : x - y ≠ 0 := fun h0 ↦ by
    have hd := hS1 (e2 p) he2_S1 e111 he111_S1 Q5 hQ5_S1
      (fun h ↦ h4'.1.symm (mapProj_injective B0 (mapProj_injective D1
        ((congr_arg _ hB3).trans (hD1_e2.trans (h.trans hD1_Q4.symm)))))) hQ5_ne2.symm hQ5_ne4.symm
    dsimp only [e111] at hd
    rw [e2, ← Projectivization.mk_rep Q5, det_mk_ne_zero_iff, det_rows_fin3] at hd
    exact hd (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; linear_combination -h0)
  have ha : (y - z) * x ≠ 0 := mul_ne_zero hyz hQ5_nz.1
  have hb : (z - x) * y ≠ 0 := mul_ne_zero hzx hQ5_nz.2.1
  have hc : (x - y) * z ≠ 0 := mul_ne_zero hxy hQ5_nz.2.2
  let D2 := diagGL (inv_ne_zero ha) (inv_ne_zero hb) (inv_ne_zero hc); let A := D2 * D1 * B0
  have hS_sub : S.image (mapProj A) ⊆ standardConic p := fun R hR ↦ by
    rcases Finset.mem_image.mp hR with ⟨P, hP, rfl⟩
    rw [show mapProj A P = mapProj D2 (mapProj D1 (mapProj B0 P)) by simp [A, mapProj_mul]]
    rw [hSeq] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with h | h | h | h | h
    · rw [h, hB1, hD1_e0, (mapProj_diagGL_e _ _ _).1]; exact (e_mem_standardConic p).1
    · rw [h, hB2, hD1_e1, (mapProj_diagGL_e _ _ _).2.1]; exact (e_mem_standardConic p).2.1
    · rw [h, hB3, hD1_e2, (mapProj_diagGL_e _ _ _).2.2]; exact (e_mem_standardConic p).2.2
    · rw [mem_standardConic_iff, h, show mapProj B0 P₄ = Q4 from rfl, hD1_Q4]
      dsimp only [e111]; rw [mapProj_mk]
      obtain ⟨u, hu⟩ := exists_unit_smul_rep_mk
        (mulVec_ne_zero D2 (v := (![1, 1, 1] : Fin 3 → ZMod p)) (by simp))
      rw [hu, diagGL_mulVec]; simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have hx0 : x ≠ 0 := hQ5_nz.1; have hy0 : y ≠ 0 := hQ5_nz.2.1; have hz0 : z ≠ 0 := hQ5_nz.2.2
      field_simp [ha, hb, hc, hx0, hy0, hz0, hyz, hzx, hxy]; ring
    · rw [mem_standardConic_iff, h]
      change (mapProj D2 Q5).rep 0 * (mapProj D2 Q5).rep 1 +
          (mapProj D2 Q5).rep 1 * (mapProj D2 Q5).rep 2 +
          (mapProj D2 Q5).rep 2 * (mapProj D2 Q5).rep 0 = 0
      obtain ⟨u, hu⟩ := exists_unit_smul_rep_mk (mulVec_ne_zero D2 Q5.rep_ne_zero)
      rw [mapProj, hu, diagGL_mulVec]; simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      change ((u : ZMod p) * (((y - z) * x)⁻¹ * x)) * ((u : ZMod p) * (((z - x) * y)⁻¹ * y)) +
        ((u : ZMod p) * (((z - x) * y)⁻¹ * y)) * ((u : ZMod p) * (((x - y) * z)⁻¹ * z)) +
        ((u : ZMod p) * (((x - y) * z)⁻¹ * z)) * ((u : ZMod p) * (((y - z) * x)⁻¹ * x)) = 0
      have hx0 : x ≠ 0 := hQ5_nz.1; have hy0 : y ≠ 0 := hQ5_nz.2.1; have hz0 : z ≠ 0 := hQ5_nz.2.2
      field_simp [ha, hb, hc, hx0, hy0, hz0, hyz, hzx, hxy]; ring
  have hlt : (S.image (mapProj A)).card < (standardConic p).card := by
    rw [Finset.card_image_of_injective _ (mapProj_injective A), hcard, card_standardConic]; omega
  obtain ⟨R, hRC, hRnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨mapProj A⁻¹ R, fun hmem ↦ hRnot (by
    have := Finset.mem_image_of_mem (mapProj A) hmem; rwa [mapProj_inv_right] at this), ?_⟩
  rw [← isProjectiveArc_image_mapProj A]
  have hsub : (insert (mapProj A⁻¹ R) S).image (mapProj A) ⊆ standardConic p := by
    rw [Finset.image_insert, mapProj_inv_right]; exact Finset.insert_subset hRC hS_sub
  intro P₁ h1' P₂ h2'' P₃ h3''' h12' h13' h23'
  exact isProjectiveArc_standardConic p P₁ (hsub h1') P₂ (hsub h2'') P₃ (hsub h3''') h12' h13' h23'

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Every `5`-arc in `PG(2, 5)` extends to a `6`-arc. -/
theorem exists_extend_isProjectiveArc_five [DecidableEq (ℙ (ZMod 5) (Fin 3 → ZMod 5))]
    {S : Finset (ℙ (ZMod 5) (Fin 3 → ZMod 5))} (hS : IsProjectiveArc S) (hcard : S.card = 5) :
    ∃ Q ∉ S, IsProjectiveArc (insert Q S) :=
  exists_extend_isProjectiveArc_of_card_five (by omega) hS hcard

end SegreTheorem

end Configuration
