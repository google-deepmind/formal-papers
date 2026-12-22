module

public import PaperLib.Geometry.GeneralizedPolygon.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.KantorFamily
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Real.Irrational

/-!
# Feit–Higman Square Conditions, Bose–Mesner Annihilation, and Base Realizations

Bose–Mesner point distance matrices `Configuration.pointDistMatrix` and point-collinearity matrix
`Configuration.pointCollinearityMatrix` for thick generalized `(2 * m)`-gons (`m ∈ {3, 4}`) of
polygon order `(s, t)`, polynomial annihilation identities, Feit–Higman square conditions
`IsSquare (s * t)` (`n = 6`) and `IsSquare (2 * s * t)` (`n = 8`) via idempotent projection trace
integrality, odd-`2`-power restriction `q = 2 ^ (2 * e + 1)` for prime-power octagons of order
`(q, q ^ 2)`, and standard Lean axioms finite base realizations at `n = 3` and `n = 4`.

## Main declarations

- `Configuration.pointDistMatrix`, `Configuration.pointCollinearityMatrix`,
  `Configuration.sum_pointDistMatrix_eq_of`, `Configuration.trace_pointDistMatrix_of_pos`.
- `Configuration.pointCollinearityMatrix_mul_allOnes`,
  `Configuration.allOnes_mul_pointCollinearityMatrix`, `Configuration.sq_pointCollinearityMatrix`,
  `Configuration.pointCollinearityMatrix_mul_pointDistMatrix_two_of_six`,
  `Configuration.boseMesner_annihilation_of_six`,
  `Configuration.pointCollinearityMatrix_mul_pointDistMatrix_two_of_eight`,
  `Configuration.pointCollinearityMatrix_mul_pointDistMatrix_three_of_eight`,
  `Configuration.boseMesner_annihilation_of_eight`.
- `Configuration.IsGeneralizedPolygon.isSquare_mul_of_six`,
  `Configuration.IsGeneralizedPolygon.isSquare_two_mul_of_eight`,
  `Configuration.exists_odd_two_pow_of_isGeneralizedPolygon_eight`,
  `Configuration.not_exists_isGeneralizedPolygon_six_two_three`,
  `Configuration.not_exists_isGeneralizedPolygon_eight_three_nine`,
  `Configuration.not_exists_isGeneralizedPolygon_eight_four_sixteen`.
- `Configuration.exists_isGeneralizedPolygon_three_of_isPrimePow`,
  `Configuration.exists_isGeneralizedPolygon_four_two`,
  `Configuration.exists_isGeneralizedPolygon_four_of_odd_prime`.

## References

* Zixiang Xu, Gennian Ge, *A note on multicolor Ramsey number of small odd cycles versus a large
  clique*, arXiv:2110.09799 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Configuration

/-! ### Section 1: Bose–Mesner Point Distance Matrices and Polynomial Annihilation -/

section PointDistMatrixAPI
/-- Real `P × P` indicator matrix of Levi graph distance `2 * j` between point vertices. -/
noncomputable def pointDistMatrix (P L : Type*) [Membership P L] (j : ℕ) : Matrix P P ℝ :=
  Matrix.of fun x y ↦
    @ite ℝ ((leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 * j : ℕ))
      (Classical.propDecidable _) 1 0

/-- Symmetric point-collinearity adjacency matrix `A = pointDistMatrix P L 1` on `P`. -/
noncomputable def pointCollinearityMatrix (P L : Type*) [Membership P L] : Matrix P P ℝ :=
  pointDistMatrix P L 1
variable {P L : Type*} [Membership P L]
variable (P L) in
/-- Definitional unfolding of `Configuration.pointDistMatrix`. -/
lemma pointDistMatrix_def (j : ℕ) :
    pointDistMatrix P L j = Matrix.of fun x y ↦
      @ite ℝ ((leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 * j : ℕ))
        (Classical.propDecidable _) 1 0 := rfl

variable (P L) in
/-- Definitional unfolding of `Configuration.pointCollinearityMatrix`. -/
lemma pointCollinearityMatrix_def : pointCollinearityMatrix P L = pointDistMatrix P L 1 := rfl

/-- Entrywise `if`-`then`-`else` evaluation of `Configuration.pointDistMatrix`. -/
lemma pointDistMatrix_apply (j : ℕ) (x y : P)
    [Decidable ((leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 * j : ℕ))] :
    pointDistMatrix P L j x y =
      if (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 * j : ℕ) then 1 else 0 := by
  dsimp [pointDistMatrix]; congr

/-- `pointDistMatrix P L j x y = 1` when `Sum.inl x` and `Sum.inl y` have Levi distance `2 * j`. -/
lemma pointDistMatrix_apply_of_edist_eq {j : ℕ} {x y : P}
    (h : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 * j : ℕ)) :
    pointDistMatrix P L j x y = 1 := by
  classical rw [pointDistMatrix_apply]; split_ifs; rfl

/-- `pointDistMatrix P L j x y = 0` when `Sum.inl x` and `Sum.inl y` do not have Levi distance
`2 * j`. -/
lemma pointDistMatrix_apply_of_edist_ne {j : ℕ} {x y : P}
    (h : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) ≠ (2 * j : ℕ)) :
    pointDistMatrix P L j x y = 0 := by
  classical rw [pointDistMatrix_apply]; split_ifs with h' <;> [exact absurd h' h; rfl]

@[simp, grind =] lemma pointDistMatrix_apply_eq_one_iff {j : ℕ} {x y : P} :
    pointDistMatrix P L j x y = 1 ↔
      (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 * j : ℕ) := by
  classical rw [pointDistMatrix_apply]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ absurd h01 zero_ne_one, fun h' ↦ absurd h' h⟩

@[simp, grind =] lemma pointDistMatrix_apply_eq_zero_iff {j : ℕ} {x y : P} :
    pointDistMatrix P L j x y = 0 ↔
      (leviGraph P L).edist (Sum.inl x) (Sum.inl y) ≠ (2 * j : ℕ) := by
  classical rw [pointDistMatrix_apply]; split_ifs with h
  · exact ⟨fun h10 ↦ absurd h10 one_ne_zero, fun h' ↦ absurd h h'⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

variable (P L) in
/-- At distance index `j = 0`, `Configuration.pointDistMatrix P L 0` is the identity matrix `1`. -/
@[simp] theorem pointDistMatrix_zero [DecidableEq P] : pointDistMatrix P L 0 = 1 := by
  classical
  ext x y; rw [pointDistMatrix_apply, Matrix.one_apply]; simp [SimpleGraph.edist_eq_zero_iff]

variable (P L) in
/-- Every point distance matrix `Configuration.pointDistMatrix P L j` equals its transpose. -/
@[simp] theorem transpose_pointDistMatrix (j : ℕ) :
    (pointDistMatrix P L j)ᵀ = pointDistMatrix P L j := by
  classical ext x y
  rw [Matrix.transpose_apply, pointDistMatrix_apply, pointDistMatrix_apply,
    (leviGraph P L).edist_comm]

variable (P L) in
/-- Every point distance matrix `Configuration.pointDistMatrix P L j` is symmetric. -/
@[simp] theorem isSymm_pointDistMatrix (j : ℕ) : (pointDistMatrix P L j).IsSymm :=
  transpose_pointDistMatrix P L j

/-- For `1 ≤ j`, every diagonal entry of `Configuration.pointDistMatrix P L j` is `0`. -/
@[simp] theorem pointDistMatrix_apply_self_of_pos {j : ℕ} (hj : 1 ≤ j) (x : P) :
    pointDistMatrix P L j x x = 0 :=
  pointDistMatrix_apply_of_edist_ne <| by
    rw [SimpleGraph.edist_self]; exact fun h ↦ by have := Nat.cast_injective h; omega

/-- For `1 ≤ j`, `Configuration.pointDistMatrix P L j` has trace `0`. -/
theorem trace_pointDistMatrix_of_pos [Fintype P] {j : ℕ} (hj : 1 ≤ j) :
    Matrix.trace (pointDistMatrix P L j) = 0 := by
  simp [Matrix.trace, Matrix.diag, pointDistMatrix_apply_self_of_pos hj]

/-- Two point vertices in `leviGraph P L` have extended distance `2` iff they are distinct and
collinear. -/
theorem edist_leviGraph_inl_inl_eq_two_iff {x y : P} :
    (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 : ℕ) ↔
      x ≠ y ∧ ∃ l : L, x ∈ l ∧ y ∈ l := by
  refine ⟨fun hed ↦ ?_, fun ⟨hne, l, hxl, hyl⟩ ↦ ?_⟩
  · have hne : x ≠ y := by
      rintro rfl; rw [SimpleGraph.edist_self] at hed; exact absurd hed (by decide)
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hed
    rcases w with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ <;> simp at hw
    rename_i v; rcases v with _ | l; · exact False.elim ha
    exact ⟨hne, l, ha, hb⟩
  · let w : (leviGraph P L).Walk (Sum.inl x) (Sum.inl y) :=
      .cons (leviGraph_adj_inl_inr.mpr hxl) (.cons (leviGraph_adj_inr_inl.mpr hyl) .nil)
    have hle : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) ≤ (2 : ℕ) :=
      w.edist_le.trans (by simp [w])
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top 2)).ne
    have hd_eq : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (d : ℕ) := hd.symm
    have hd_le : d ≤ 2 := Nat.cast_le.mp (hd_eq ▸ hle)
    obtain ⟨r, hr⟩ := even_of_inl_mem_leviSphere hd_eq
    have hd_ne0 : d ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hd_eq; exact hne (Sum.inl.inj hd_eq)
    rwa [show d = 2 by omega] at hd_eq

/-- Entry `(x, y)` of `Configuration.pointCollinearityMatrix P L` equals `1` iff `x ≠ y` and some
line contains both `x` and `y`. -/
@[simp, grind =] theorem pointCollinearityMatrix_apply_eq_one_iff {x y : P} :
    pointCollinearityMatrix P L x y = 1 ↔ x ≠ y ∧ ∃ l : L, x ∈ l ∧ y ∈ l := by
  rw [pointCollinearityMatrix_def, pointDistMatrix_apply_eq_one_iff, Nat.mul_one,
    edist_leviGraph_inl_inl_eq_two_iff]

variable (P L) in
/-- `Configuration.pointCollinearityMatrix P L` equals its transpose. -/
@[simp] theorem transpose_pointCollinearityMatrix :
    (pointCollinearityMatrix P L)ᵀ = pointCollinearityMatrix P L := transpose_pointDistMatrix P L 1

variable (P L) in
/-- `Configuration.pointCollinearityMatrix P L` is symmetric. -/
@[simp] theorem isSymm_pointCollinearityMatrix : (pointCollinearityMatrix P L).IsSymm :=
  isSymm_pointDistMatrix P L 1

/-- Every diagonal entry of `Configuration.pointCollinearityMatrix P L` is `0`. -/
@[simp] theorem pointCollinearityMatrix_apply_self (x : P) : pointCollinearityMatrix P L x x = 0 :=
  pointDistMatrix_apply_self_of_pos le_rfl x

/-- `Configuration.pointCollinearityMatrix P L` has trace `0`. -/
@[simp] theorem trace_pointCollinearityMatrix [Fintype P] :
    Matrix.trace (pointCollinearityMatrix P L) = 0 := trace_pointDistMatrix_of_pos le_rfl

/-- In a thick generalized `(2 * m)`-gon, the point distance matrices `A^{(0)}, ..., A^{(m)}`
sum to the all-ones matrix. -/
theorem sum_pointDistMatrix_eq_of {m : ℕ} [IsGeneralizedPolygon P L (2 * m)] :
    ∑ j ∈ Finset.range (m + 1), pointDistMatrix P L j = Matrix.of (fun _ _ ↦ 1) := by
  ext x y; rw [Matrix.sum_apply, Matrix.of_apply]
  obtain ⟨j₀, hj₀, hmem⟩ := exists_mem_leviSphere_even_of_point (P := P) (L := L) (m := m) x y
  rw [mem_leviSphere_iff] at hmem; rw [Finset.sum_eq_single j₀]
  · exact pointDistMatrix_apply_of_edist_eq hmem
  · exact fun j _ hjne ↦ pointDistMatrix_apply_of_edist_ne fun hj ↦
      hjne (by have := Nat.cast_injective (hj.symm.trans hmem); omega)
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀)))
end PointDistMatrixAPI
section BoseMesnerMultiplication
private lemma ncard_inl_leviSphere_eq {P L : Type*} [Membership P L] (p₀ : P) (j : ℕ) :
    {z : P | Sum.inl z ∈ leviSphere P L p₀ (2 * j)}.ncard =
      (leviSphere P L p₀ (2 * j)).ncard := by
  have himg : leviSphere P L p₀ (2 * j) =
      Sum.inl '' {z : P | Sum.inl z ∈ leviSphere P L p₀ (2 * j)} := by
    ext (z | l); · simp
    simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
    exact fun hl ↦ Nat.not_odd_iff_even.mpr ⟨j, two_mul j⟩ (odd_of_inr_mem_leviSphere hl)
  conv_rhs => rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma mul_pointDistMatrix_apply {P L : Type*} [Membership P L] [Fintype P]
    (j : ℕ) (x y : P) :
    (pointCollinearityMatrix P L * pointDistMatrix P L j) x y =
      ({z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
        Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard : ℝ) := by
  classical
  rw [Matrix.mul_apply, pointCollinearityMatrix_def]
  have hterm : ∀ z : P, pointDistMatrix P L 1 x z * pointDistMatrix P L j z y =
      if Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j) then 1 else 0 := by
    intro z; split_ifs with h
    · rw [pointDistMatrix_apply_of_edist_eq (by simpa using mem_leviSphere_iff.mp h.1),
        pointDistMatrix_apply_of_edist_eq ((leviGraph P L).edist_comm.trans
          (mem_leviSphere_iff.mp h.2)), mul_one]
    · rcases not_and_or.mp h with h1 | h2
      · rw [pointDistMatrix_apply_of_edist_ne (by simpa [mem_leviSphere_iff] using h1), zero_mul]
      · rw [pointDistMatrix_apply_of_edist_ne (fun hed ↦ h2 (mem_leviSphere_iff.mpr
          ((leviGraph P L).edist_comm.trans hed))), mul_zero]
  simp_rw [hterm, Finset.sum_boole]; congr 1
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_ofFinset]; rfl

private lemma trace_mul_pointDistMatrix_of_ne_one {P L : Type*} [Membership P L] [Fintype P]
    {j : ℕ} (hj : j ≠ 1) :
    Matrix.trace (pointCollinearityMatrix P L * pointDistMatrix P L j) = 0 := by
  rw [Matrix.trace, Finset.sum_eq_zero]; intro x _
  rw [Matrix.diag_apply, mul_pointDistMatrix_apply]
  have hempty : {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
      Sum.inl z ∈ leviSphere P L x (2 * j)} = ∅ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨h1, h2⟩ ↦ by
      have := Nat.cast_injective ((mem_leviSphere_iff.mp h1).symm.trans (mem_leviSphere_iff.mp h2))
      omega
  rw [hempty, Set.ncard_empty, Nat.cast_zero]

private lemma ncard_sigma_eq_mul {α β : Type*} [Finite α] [Finite β]
    (P₁ : α → Prop) (R : α → β → Prop) {c : ℕ} (h : ∀ a, P₁ a → {b : β | R a b}.ncard = c) :
    {q : α × β | P₁ q.1 ∧ R q.1 q.2}.ncard = {a : α | P₁ a}.ncard * c := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  let e : ↑{q : α × β | P₁ q.1 ∧ R q.1 q.2} ≃ Σ a : {a : α // P₁ a}, {b : β // R a.val b} :=
    ⟨fun q ↦ ⟨⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩⟩,
     fun ab ↦ ⟨(ab.1.val, ab.2.val), ab.1.property, ab.2.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ a : {a : α // P₁ a}, Fintype.card {b : β // R a.val b} = c := fun a ↦ by
    rw [← Nat.card_eq_fintype_card]; exact (Nat.card_coe_set_eq _).trans (h a.val a.property)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl

private lemma ncard_collinear_inter_eq_pairs {P L : Type*} [Membership P L]
    [PartialLinear P L] (x : P) (Q : P → Prop) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Q z}.ncard =
      {q : L × P | x ∈ q.1 ∧ q.2 ∈ q.1 ∧ q.2 ≠ x ∧ Q q.2}.ncard := by
  classical
  have heq : ∀ z : P, (Sum.inl z ∈ leviSphere P L x 2 ∧ Q z) ↔
      (z ≠ x ∧ (∃ l : L, x ∈ l ∧ z ∈ l) ∧ Q z) := fun z ↦ by
    rw [mem_leviSphere_iff, edist_leviGraph_inl_inl_eq_two_iff, ne_comm, and_assoc]
  let e : ↑{z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Q z} ≃
      ↑{q : L × P | x ∈ q.1 ∧ q.2 ∈ q.1 ∧ q.2 ≠ x ∧ Q q.2} :=
    { toFun := fun ⟨z, hz⟩ ↦
        let hz' := (heq z).mp hz; let hl := Classical.choose_spec hz'.2.1
        ⟨(Classical.choose hz'.2.1, z), hl.1, hl.2, hz'.1, hz'.2.2⟩
      invFun := fun ⟨⟨l, z⟩, hxl, hzl, hzx, hQz⟩ ↦ ⟨z, (heq z).mpr ⟨hzx, ⟨l, hxl, hzl⟩, hQz⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨l, z⟩, hxl, hzl, hzx, hQz⟩ ↦ by
        have hz' : z ≠ x ∧ (∃ l' : L, x ∈ l' ∧ z ∈ l') ∧ Q z := ⟨hzx, ⟨l, hxl, hzl⟩, hQz⟩
        have hl := Classical.choose_spec hz'.2.1
        exact Subtype.ext (Prod.ext (PartialLinear.eq_of_ne_point hzx hl.2 hl.1 hzl hxl) rfl) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr e

section EvenPolygonStep

variable {P L : Type*} [Membership P L]

/-- In a finite thick generalized `(2 * m)`-gon of polygon order `(s, t)`, right-multiplying the
point-collinearity matrix by the all-ones matrix scales it by `s * (t + 1)`. -/
theorem pointCollinearityMatrix_mul_allOnes {m s t : ℕ} [Fintype P]
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    pointCollinearityMatrix P L * Matrix.of (fun _ _ ↦ 1) =
      (s * (t + 1) : ℝ) • Matrix.of (fun _ _ ↦ 1) := by
  classical
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    pointCollinearityMatrix_def]
  have hsum_eq : (∑ z : P, pointDistMatrix P L 1 x z * Matrix.of (fun _ _ ↦ (1 : ℝ)) z y) =
      ∑ z : P, if Sum.inl z ∈ leviSphere P L x 2 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [Matrix.of_apply, mul_one]; split_ifs with h
      · exact pointDistMatrix_apply_of_edist_eq (by simpa using mem_leviSphere_iff.mp h)
      · exact pointDistMatrix_apply_of_edist_ne (by simpa [mem_leviSphere_iff] using h)
  rw [hsum_eq, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun z : P ↦ Sum.inl z ∈ leviSphere P L x 2).card =
      s * (t + 1) := by
    have h1 : (Finset.univ.filter fun z : P ↦ Sum.inl z ∈ leviSphere P L x 2).card =
        {z : P | Sum.inl z ∈ leviSphere P L x (2 * 1)}.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_ofFinset]; rfl
    rw [h1, ncard_inl_leviSphere_eq,
      ncard_leviSphere_even (m := m) (s := s) (t := t) x le_rfl (by omega),
      Nat.sub_self, pow_zero, mul_one]
  rw [hcard]; push_cast; rfl

/-- In a finite thick generalized `(2 * m)`-gon of polygon order `(s, t)`, left-multiplying the
point-collinearity matrix by the all-ones matrix scales it by `s * (t + 1)`. -/
theorem allOnes_mul_pointCollinearityMatrix {m s t : ℕ} [Fintype P]
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    Matrix.of (fun _ _ ↦ 1) * pointCollinearityMatrix P L =
      (s * (t + 1) : ℝ) • Matrix.of (fun _ _ ↦ 1) := by
  have hJ : (Matrix.of (fun _ _ : P ↦ (1 : ℝ)))ᵀ = Matrix.of (fun _ _ ↦ 1) := by ext; rfl
  rw [← transpose_pointCollinearityMatrix P L, ← hJ, ← Matrix.transpose_mul,
    pointCollinearityMatrix_mul_allOnes (m := m) (s := s) (t := t), Matrix.transpose_smul, hJ]

private lemma ncard_collinear_via_lines {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} {j c : ℕ} (P₁ : L → Prop)
    (honly : ∀ l z, x ∈ l → z ∈ l → z ≠ x → Sum.inl z ∈ leviSphere P L y (2 * j) → P₁ l)
    (hfib : ∀ l, x ∈ l → P₁ l →
      {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard = c) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard =
      {l : L | x ∈ l ∧ P₁ l}.ncard * c := by
  have : Finite P := HasPolygonOrder.finite_points (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L := HasPolygonOrder.finite_lines (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have _ : PartialLinear P L := IsGeneralizedPolygon.instPartialLinear (n := 2 * m)
  rw [ncard_collinear_inter_eq_pairs (L := L) x]
  have heq : {q : L × P | x ∈ q.1 ∧ q.2 ∈ q.1 ∧ q.2 ≠ x ∧
      Sum.inl q.2 ∈ leviSphere P L y (2 * j)} =
      {q : L × P | (x ∈ q.1 ∧ P₁ q.1) ∧
        (q.2 ∈ q.1 ∧ q.2 ≠ x ∧ Sum.inl q.2 ∈ leviSphere P L y (2 * j))} := by
    ext ⟨l, z⟩; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxl, hzl, hzx, hzy⟩ ↦ ⟨⟨hxl, honly l z hxl hzl hzx hzy⟩, hzl, hzx, hzy⟩,
      fun ⟨⟨hxl, _⟩, hzl, hzx, hzy⟩ ↦ ⟨hxl, hzl, hzx, hzy⟩⟩
  rw [heq]
  exact ncard_sigma_eq_mul (fun l : L ↦ x ∈ l ∧ P₁ l)
    (fun l z ↦ z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * j)) (fun l hl ↦ hfib l hl.1 hl.2)

private lemma sphere_ne_of_ne_rad {x y z : P} {r j : ℕ} (hrj : r ≠ j)
    (hx : Sum.inl x ∈ leviSphere P L y (2 * r)) (hz : Sum.inl z ∈ leviSphere P L y (2 * j)) :
    z ≠ x := fun hzx ↦ by
  subst hzx
  have := Nat.cast_injective ((mem_leviSphere_iff.mp hx).symm.trans (mem_leviSphere_iff.mp hz))
  omega

private lemma sphere_inter_ncard_of_lt {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} {r j : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r + 1 = j) (hj : j < m)
    (hx : Sum.inl x ∈ leviSphere P L y (2 * r)) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard =
      s * t := by
  rw [ncard_collinear_via_lines (m := m) (s := s) (t := t) (c := s)
    (fun l ↦ Sum.inr l ∈ leviSphere P L y (2 * r + 1)) ?_ ?_,
    ncard_linesThrough_mem_leviSphere_add_one (m := m) (s := s) (t := t) hr₁ (by omega) hx,
    mul_comm]
  · intro l z hxl hzl _ hzy
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hx
        (leviGraph_adj_inl_inr.mpr hxl) with hl | hl
    · rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hl
          (leviGraph_adj_inr_inl.mpr hzl) with hz | hz <;>
      · have := Nat.cast_injective ((mem_leviSphere_iff.mp hz).symm.trans
          (mem_leviSphere_iff.mp hzy)); omega
    · exact hl
  · intro l _ hl
    have heq : {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * j)} =
        {z : P | z ∈ l ∧ Sum.inl z ∈ leviSphere P L y (2 * r + 2)} := by
      ext z; simp only [Set.mem_ofPred_eq, show 2 * j = 2 * r + 2 by omega]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1, sphere_ne_of_ne_rad (j := r + 1) (by omega) hx h2, h2⟩⟩
    rw [heq]; exact ncard_pointsOn_mem_leviSphere_add_two (m := m) (s := s) (t := t) (by omega) hl

private lemma sphere_inter_ncard_of_eq {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m) (hx : Sum.inl x ∈ leviSphere P L y (2 * j)) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard =
      s - 1 := by
  rw [ncard_collinear_via_lines (m := m) (s := s) (t := t) (c := s - 1)
    (fun l ↦ Sum.inr l ∈ leviSphere P L y (2 * j - 1)) ?_ ?_,
    ncard_linesThrough_mem_leviSphere_sub_one (m := m) hj₁ hj₂ hx, one_mul]
  · intro l z hxl hzl hzx hzy
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hx
        (leviGraph_adj_inl_inr.mpr hxl) with hl | hl
    · exact hl
    · obtain ⟨_, -, huniq⟩ := existsUnique_point_mem_leviSphere_even (m := m) hj₂ hl
      exact False.elim (hzx ((huniq z ⟨hzl, hzy⟩).trans (huniq x ⟨hxl, hx⟩).symm))
  · intro l hxl hl
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hl
    have htot := ncard_pointsOn_mem_leviSphere_add_two (m := m) (s := s) (t := t) (by omega) hl
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at htot
    let S : Set P := {z : P | z ∈ l ∧ Sum.inl z ∈ leviSphere P L y (2 * (k + 1))}
    have hrem : {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * (k + 1))} = S \ {x} := by
      ext z; simp [S, and_left_comm, and_comm]
    have hxS : x ∈ S := ⟨hxl, hx⟩
    rw [hrem, Set.ncard_sdiff_singleton_of_mem hxS, htot]

private lemma sphere_inter_ncard_of_succ_lt {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} {j : ℕ} (hj : j + 1 < m) (hx : Sum.inl x ∈ leviSphere P L y (2 * (j + 1))) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard = 1 := by
  rw [ncard_collinear_via_lines (m := m) (s := s) (t := t) (c := 1)
    (fun l ↦ Sum.inr l ∈ leviSphere P L y (2 * (j + 1) - 1)) ?_ ?_,
    ncard_linesThrough_mem_leviSphere_sub_one (m := m) (by omega) hj hx]
  · intro l z hxl hzl _ hzy
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hx
        (leviGraph_adj_inl_inr.mpr hxl) with hl | hl
    · exact hl
    · rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hl
          (leviGraph_adj_inr_inl.mpr hzl) with hz | hz <;>
      · have := Nat.cast_injective ((mem_leviSphere_iff.mp hz).symm.trans
          (mem_leviSphere_iff.mp hzy)); omega
  · intro l _ hl
    have heq : {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * j)} =
        {z : P | z ∈ l ∧ Sum.inl z ∈ leviSphere P L y (2 * j)} := by
      ext z; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, sphere_ne_of_ne_rad (by omega) hx h2, h2⟩⟩
    rw [heq]; exact ncard_pointsOn_mem_leviSphere_even (m := m) (by omega)
      ((show 2 * (j + 1) - 1 = 2 * j + 1 by omega) ▸ hl)

private lemma sphere_inter_ncard_of_antipodal {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} {j : ℕ} (hj : j + 1 = m) (hx : Sum.inl x ∈ leviSphere P L y (2 * m)) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard =
      t + 1 := by
  have := ncard_collinear_via_lines (P := P) (L := L) (m := m) (s := s) (t := t)
    (x := x) (y := y) (j := j) (c := 1) (fun _ : L ↦ True) (fun _ _ _ _ _ _ ↦ trivial)
    fun l hxl _ ↦ by
      have heq : {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * j)} =
          {z : P | z ∈ l ∧ Sum.inl z ∈ leviSphere P L y (2 * j)} := by
        ext z; simp only [Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, sphere_ne_of_ne_rad (by omega) hx h2, h2⟩⟩
      rw [heq]
      have hl := inr_mem_leviSphere_two_mul_sub_one_of_inl_mem_leviSphere_two_mul (m := m) hx hxl
      exact ncard_pointsOn_mem_leviSphere_even (m := m) (by omega)
        ((show 2 * m - 1 = 2 * j + 1 by omega) ▸ hl)
  simpa [HasPolygonOrder.ncard_linesThrough (s := s) (t := t) x] using this

private lemma sphere_inter_ncard_eq_zero_of_far {x y : P} {r j : ℕ}
    (hx : Sum.inl x ∈ leviSphere P L y (2 * r)) (hfar : ¬ (r + 1 = j ∨ r = j ∨ r = j + 1)) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard = 0 := by
  have hempty : {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
      Sum.inl z ∈ leviSphere P L y (2 * j)} = ∅ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hzx, hzy⟩
    have h1 : 2 * r ≤ 2 * j + 2 := Nat.cast_le.mp <|
      (mem_leviSphere_iff.mp hx).symm.trans_le <| (leviGraph P L).edist_triangle.trans_eq <| by
        rw [mem_leviSphere_iff.mp hzy, (leviGraph P L).edist_comm, mem_leviSphere_iff.mp hzx]
        push_cast; rfl
    have h2 : 2 * j ≤ 2 * r + 2 := Nat.cast_le.mp <|
      (mem_leviSphere_iff.mp hzy).symm.trans_le <| (leviGraph P L).edist_triangle.trans_eq <| by
        rw [mem_leviSphere_iff.mp hx, mem_leviSphere_iff.mp hzx]; push_cast; rfl
    omega
  rw [hempty, Set.ncard_empty]

private lemma mul_pointDistMatrix_eq_three_term {m : ℕ} [Fintype P]
    [IsGeneralizedPolygon P L (2 * m)] {j : ℕ} (hj₁ : 1 ≤ j) {c₁ c₂ c₃ : ℝ}
    (hprev : ∀ x y : P, Sum.inl x ∈ leviSphere P L y (2 * (j - 1)) →
      ({z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
        Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard : ℝ) = c₁)
    (heq : ∀ x y : P, Sum.inl x ∈ leviSphere P L y (2 * j) →
      ({z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
        Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard : ℝ) = c₂)
    (hnext : ∀ x y : P, Sum.inl x ∈ leviSphere P L y (2 * (j + 1)) →
      ({z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
        Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard : ℝ) = c₃) :
    pointCollinearityMatrix P L * pointDistMatrix P L j =
      c₁ • pointDistMatrix P L (j - 1) + c₂ • pointDistMatrix P L j +
        c₃ • pointDistMatrix P L (j + 1) := by
  ext x y
  rw [mul_pointDistMatrix_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨r, _, hxy⟩ := exists_mem_leviSphere_even_of_point (P := P) (L := L) (m := m) y x
  have hxy_ed : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 * r : ℕ) := by
    rw [(leviGraph P L).edist_comm]; exact mem_leviSphere_iff.mp hxy
  have hne : ∀ k : ℕ, k ≠ r → pointDistMatrix P L k x y = 0 := fun k hkr ↦
    pointDistMatrix_apply_of_edist_ne fun h ↦ hkr (by
      have := Nat.cast_injective (hxy_ed.symm.trans h); omega)
  by_cases hr_prev : r + 1 = j
  · have hr_eq : r = j - 1 := by omega
    rw [pointDistMatrix_apply_of_edist_eq (hr_eq ▸ hxy_ed), hne j (by omega),
      hne (j + 1) (by omega), hprev x y (hr_eq ▸ hxy)]; ring
  · by_cases hr_eq : r = j
    · subst hr_eq
      rw [hne (r - 1) (by omega), pointDistMatrix_apply_of_edist_eq hxy_ed,
        hne (r + 1) (by omega), heq x y hxy]; ring
    · by_cases hr_succ : r = j + 1
      · subst hr_succ
        rw [hne (j - 1) (by omega), hne j (by omega), pointDistMatrix_apply_of_edist_eq hxy_ed,
          hnext x y hxy]; ring
      · rw [hne (j - 1) (by omega), hne j (by omega), hne (j + 1) (by omega),
          sphere_inter_ncard_eq_zero_of_far hxy (by omega)]; simp

/-- For any finite thick generalized `(2 * m)`-gon (`3 ≤ m`) of polygon order `(s, t)`, the square
of the point-collinearity matrix decomposes as `k I + (s - 1) A + A^{(2)}` with `k = s * (t + 1)`.
-/
theorem sq_pointCollinearityMatrix {m s t : ℕ} [Fintype P] [DecidableEq P]
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] (hm : 3 ≤ m) :
    pointCollinearityMatrix P L ^ 2 =
      (s * (t + 1) : ℝ) • 1 + (s - 1 : ℝ) • pointCollinearityMatrix P L +
        pointDistMatrix P L 2 := by
  have hs : 2 ≤ s := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have h := mul_pointDistMatrix_eq_three_term (P := P) (L := L) (m := m) (j := 1) le_rfl
    (c₁ := (s * (t + 1) : ℝ)) (c₂ := (s - 1 : ℝ)) (c₃ := 1)
    (fun x y hx ↦ by
      rw [Nat.sub_self, Nat.mul_zero, leviSphere_zero, Set.mem_singleton_iff] at hx
      have hxy : x = y := Sum.inl.inj hx; subst hxy
      have hset : {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
          Sum.inl z ∈ leviSphere P L x (2 * 1)} =
          {z : P | Sum.inl z ∈ leviSphere P L x (2 * 1)} := by ext; simp
      rw [hset, ncard_inl_leviSphere_eq,
        ncard_leviSphere_even (m := m) (s := s) (t := t) x le_rfl (by omega)]
      push_cast; ring)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_eq (m := m) (s := s) (t := t) le_rfl (by omega) hx,
        Nat.cast_sub (by omega)]; push_cast; rfl)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_succ_lt (m := m) (s := s) (t := t) (j := 1) (by omega) hx]; simp)
  simpa [sq, pointCollinearityMatrix_def] using h

private lemma mul_pointDistMatrix_interior {m s t : ℕ} [Fintype P]
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {j : ℕ} (hj₁ : 2 ≤ j) (hj₂ : j + 1 < m) :
    pointCollinearityMatrix P L * pointDistMatrix P L j =
      (s * t : ℝ) • pointDistMatrix P L (j - 1) + (s - 1 : ℝ) • pointDistMatrix P L j +
        pointDistMatrix P L (j + 1) := by
  have hs : 2 ≤ s := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  simpa only [one_smul] using mul_pointDistMatrix_eq_three_term (P := P) (L := L) (m := m) (j := j)
    (by omega) (c₁ := (s * t : ℝ)) (c₂ := (s - 1 : ℝ)) (c₃ := 1)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_lt (m := m) (s := s) (t := t) (r := j - 1)
        (by omega) (by omega) (by omega) hx]; push_cast; rfl)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_eq (m := m) (s := s) (t := t) (by omega) (by omega) hx,
        Nat.cast_sub (by omega)]; push_cast; rfl)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_succ_lt (m := m) (s := s) (t := t) hj₂ hx]; simp)

private lemma mul_pointDistMatrix_sub_one {m s t : ℕ} [Fintype P]
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] (hm : 3 ≤ m) :
    pointCollinearityMatrix P L * pointDistMatrix P L (m - 1) =
      (s * t : ℝ) • pointDistMatrix P L (m - 2) + (s - 1 : ℝ) • pointDistMatrix P L (m - 1) +
        (t + 1 : ℝ) • pointDistMatrix P L m := by
  have hs : 2 ≤ s := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hm1 : m - 1 + 1 = m := by omega
  have hm2 : m - 1 - 1 = m - 2 := by omega
  have h := mul_pointDistMatrix_eq_three_term (P := P) (L := L) (m := m) (j := m - 1) (by omega)
    (c₁ := (s * t : ℝ)) (c₂ := (s - 1 : ℝ)) (c₃ := (t + 1 : ℝ))
    (fun x y hx ↦ by
      rw [hm2] at hx
      rw [sphere_inter_ncard_of_lt (m := m) (s := s) (t := t) (r := m - 2)
        (by omega) (by omega) (by omega) hx]; push_cast; rfl)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_eq (m := m) (s := s) (t := t) (by omega) (by omega) hx,
        Nat.cast_sub (by omega)]; push_cast; rfl)
    (fun x y hx ↦ by
      rw [hm1] at hx; rw [sphere_inter_ncard_of_antipodal (m := m) (s := s) (t := t) hm1 hx]
      push_cast; rfl)
  rwa [hm2, hm1] at h

private lemma trace_sq_of_three_le {m s t : ℕ} [Fintype P] [DecidableEq P]
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] (hm : 3 ≤ m) :
    Matrix.trace (pointCollinearityMatrix P L ^ 2) =
      (s * (t + 1) : ℝ) * (Fintype.card P : ℝ) := by
  rw [sq_pointCollinearityMatrix (m := m) (s := s) (t := t) hm, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, trace_pointCollinearityMatrix,
    trace_pointDistMatrix_of_pos (by decide : 1 ≤ 2)]; simp

private lemma trace_cube_of_three_le {m s t : ℕ} [Fintype P] [DecidableEq P]
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] (hm : 3 ≤ m) :
    Matrix.trace (pointCollinearityMatrix P L ^ 3) =
      (s - 1 : ℝ) * (s * (t + 1) : ℝ) * (Fintype.card P : ℝ) := by
  rw [pow_succ' _ 2, sq_pointCollinearityMatrix (m := m) (s := s) (t := t) hm, mul_add, mul_add,
    mul_smul_comm, mul_one, mul_smul_comm, ← sq, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, trace_pointCollinearityMatrix,
    trace_sq_of_three_le (m := m) (s := s) (t := t) hm,
    trace_mul_pointDistMatrix_of_ne_one (by decide : 2 ≠ 1), smul_eq_mul, smul_eq_mul]; ring

private lemma annihilate_of_smul_allOnes_eq {m s t : ℕ} [Fintype P] [DecidableEq P]
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {M : Matrix P P ℝ} (hJ : (t + 1 : ℝ) • Matrix.of (fun _ _ : P ↦ (1 : ℝ)) = M) :
    (pointCollinearityMatrix P L - (s * (t + 1) : ℝ) • 1) * M = 0 := by
  rw [← hJ, mul_smul_comm, sub_mul, smul_mul_assoc, one_mul,
    pointCollinearityMatrix_mul_allOnes (m := m) (s := s) (t := t), sub_self, smul_zero]

private lemma aeval_C_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (c : ℝ) :
    Polynomial.aeval (R := ℝ) A (Polynomial.C c) = c • 1 :=
  (Polynomial.aeval_C A c).trans (Algebra.algebraMap_eq_smul_one c)

end EvenPolygonStep
section HexagonBoseMesner
variable {P L : Type*} [Membership P L] {s t : ℕ}
/-- In a finite thick generalized hexagon (`n = 6`) of polygon order `(s, t)`,
`A * A^{(2)} = (s * t) • A + (s - 1) • A^{(2)} + (t + 1) • A^{(3)}`. -/
theorem pointCollinearityMatrix_mul_pointDistMatrix_two_of_six [Fintype P]
    [IsGeneralizedPolygon P L 6] [HasPolygonOrder P L s t] :
    pointCollinearityMatrix P L * pointDistMatrix P L 2 =
      (s * t : ℝ) • pointCollinearityMatrix P L + (s - 1 : ℝ) • pointDistMatrix P L 2 +
        (t + 1 : ℝ) • pointDistMatrix P L 3 := by
  simpa [pointCollinearityMatrix_def] using
    mul_pointDistMatrix_sub_one (P := P) (L := L) (m := 3) (s := s) (t := t) le_rfl
section DecidableHexagon
variable [Fintype P] [DecidableEq P] [IsGeneralizedPolygon P L 6] [HasPolygonOrder P L s t]

/-- In a finite thick generalized hexagon (`n = 6`) of polygon order `(s, t)`,
`A ^ 2 = s * (t + 1) • 1 + (s - 1) • A + A^{(2)}`. -/
theorem sq_pointCollinearityMatrix_of_six :
    pointCollinearityMatrix P L ^ 2 =
      (s * (t + 1) : ℝ) • 1 + (s - 1 : ℝ) • pointCollinearityMatrix P L +
        pointDistMatrix P L 2 :=
  sq_pointCollinearityMatrix (P := P) (L := L) (m := 3) (s := s) (t := t) le_rfl

/-- In a finite thick generalized hexagon (`n = 6`) of polygon order `(s, t)`,
`tr(A ^ 2) = s * (t + 1) * |P|`. -/
theorem trace_sq_pointCollinearityMatrix_of_six :
    Matrix.trace (pointCollinearityMatrix P L ^ 2) =
      (s * (t + 1) : ℝ) * (Fintype.card P : ℝ) :=
  trace_sq_of_three_le (P := P) (L := L) (m := 3) (s := s) (t := t) le_rfl

/-- In a finite thick generalized hexagon (`n = 6`) of polygon order `(s, t)`,
`tr(A ^ 3) = (s - 1) * (s * (t + 1)) * |P|`. -/
theorem trace_cube_pointCollinearityMatrix_of_six :
    Matrix.trace (pointCollinearityMatrix P L ^ 3) =
      (s - 1 : ℝ) * (s * (t + 1) : ℝ) * (Fintype.card P : ℝ) :=
  trace_cube_of_three_le (P := P) (L := L) (m := 3) (s := s) (t := t) le_rfl

/-- **Bose–Mesner Quartic Annihilation for Generalized Hexagons (`n = 6`)**: the point-collinearity
matrix `A` of a finite thick generalized hexagon of polygon order `(s, t)` satisfies
`(A - k I)(A + (t + 1) I)((A - (s - 1) I)^2 - s t I) = 0` with `k = s * (t + 1)`. -/
theorem boseMesner_annihilation_of_six :
    (pointCollinearityMatrix P L - (s * (t + 1) : ℝ) • 1) *
      (pointCollinearityMatrix P L + (t + 1 : ℝ) • 1) *
      ((pointCollinearityMatrix P L - (s - 1 : ℝ) • 1) ^ 2 - (s * t : ℝ) • 1) = 0 := by
  let A := pointCollinearityMatrix P L
  let φ := Polynomial.aeval (R := ℝ) A
  rw [mul_assoc]
  refine annihilate_of_smul_allOnes_eq (m := 3) (s := s) (t := t) ?_
  have hsum : 1 + A + pointDistMatrix P L 2 + pointDistMatrix P L 3 =
      Matrix.of (fun _ _ : P ↦ (1 : ℝ)) := by
    have h := sum_pointDistMatrix_eq_of (P := P) (L := L) (m := 3)
    rwa [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pointDistMatrix_zero, ← pointCollinearityMatrix_def] at h
  have hA2_eq : pointDistMatrix P L 2 = A ^ 2 - (s - 1 : ℝ) • A - (s * (t + 1) : ℝ) • 1 := by
    dsimp only [A]; rw [sq_pointCollinearityMatrix_of_six (s := s) (t := t)]; abel
  have h3 : (t + 1 : ℝ) • pointDistMatrix P L 3 =
      A * pointDistMatrix P L 2 - (s * t : ℝ) • A - (s - 1 : ℝ) • pointDistMatrix P L 2 := by
    dsimp only [A]
    rw [pointCollinearityMatrix_mul_pointDistMatrix_two_of_six (s := s) (t := t)]; abel
  let p₂ : Polynomial ℝ :=
    Polynomial.X ^ 2 - Polynomial.C (s - 1 : ℝ) * Polynomial.X - Polynomial.C (s * (t + 1) : ℝ)
  have hp₂ : φ p₂ = pointDistMatrix P L 2 := by
    dsimp only [φ, p₂]
    rw [map_sub, map_sub, map_pow, map_mul, Polynomial.aeval_X, aeval_C_smul, aeval_C_smul,
      smul_mul_assoc, one_mul, hA2_eq]
  have hpoly : Polynomial.C (t + 1 : ℝ) * (1 + Polynomial.X + p₂) +
      (Polynomial.X * p₂ - Polynomial.C (s * t : ℝ) * Polynomial.X -
        Polynomial.C (s - 1 : ℝ) * p₂) =
      (Polynomial.X + Polynomial.C (t + 1 : ℝ)) *
        ((Polynomial.X - Polynomial.C (s - 1 : ℝ)) ^ 2 - Polynomial.C (s * t : ℝ)) := by
    dsimp only [p₂]; simp only [map_add, map_sub, map_mul, map_one]; ring
  have haev := congrArg φ hpoly
  simp only [φ, map_add (Polynomial.aeval (R := ℝ) A), map_sub (Polynomial.aeval (R := ℝ) A),
    map_mul (Polynomial.aeval (R := ℝ) A), map_pow (Polynomial.aeval (R := ℝ) A),
    map_one (Polynomial.aeval (R := ℝ) A), Polynomial.aeval_X, aeval_C_smul, hp₂,
    smul_mul_assoc, one_mul] at haev
  rw [← hsum, smul_add, h3, haev]

end DecidableHexagon

end HexagonBoseMesner

section OctagonBoseMesner

variable {P L : Type*} [Membership P L] {s t : ℕ}

/-- In a finite thick generalized octagon (`n = 8`) of polygon order `(s, t)`,
`A * A^{(2)} = (s * t) • A + (s - 1) • A^{(2)} + A^{(3)}`. -/
theorem pointCollinearityMatrix_mul_pointDistMatrix_two_of_eight [Fintype P]
    [IsGeneralizedPolygon P L 8] [HasPolygonOrder P L s t] :
    pointCollinearityMatrix P L * pointDistMatrix P L 2 =
      (s * t : ℝ) • pointCollinearityMatrix P L + (s - 1 : ℝ) • pointDistMatrix P L 2 +
        pointDistMatrix P L 3 := by
  simpa [pointCollinearityMatrix_def] using
    mul_pointDistMatrix_interior (P := P) (L := L) (m := 4) (s := s) (t := t) (j := 2)
      le_rfl (by decide)

/-- In a finite thick generalized octagon (`n = 8`) of polygon order `(s, t)`,
`A * A^{(3)} = (s * t) • A^{(2)} + (s - 1) • A^{(3)} + (t + 1) • A^{(4)}`. -/
theorem pointCollinearityMatrix_mul_pointDistMatrix_three_of_eight [Fintype P]
    [IsGeneralizedPolygon P L 8] [HasPolygonOrder P L s t] :
    pointCollinearityMatrix P L * pointDistMatrix P L 3 =
      (s * t : ℝ) • pointDistMatrix P L 2 + (s - 1 : ℝ) • pointDistMatrix P L 3 +
        (t + 1 : ℝ) • pointDistMatrix P L 4 :=
  mul_pointDistMatrix_sub_one (P := P) (L := L) (m := 4) (s := s) (t := t) (by decide)

section DecidableOctagon

variable [Fintype P] [DecidableEq P] [IsGeneralizedPolygon P L 8] [HasPolygonOrder P L s t]

/-- In a finite thick generalized octagon (`n = 8`) of polygon order `(s, t)`,
`A ^ 2 = s * (t + 1) • 1 + (s - 1) • A + A^{(2)}`. -/
theorem sq_pointCollinearityMatrix_of_eight :
    pointCollinearityMatrix P L ^ 2 =
      (s * (t + 1) : ℝ) • 1 + (s - 1 : ℝ) • pointCollinearityMatrix P L +
        pointDistMatrix P L 2 :=
  sq_pointCollinearityMatrix (P := P) (L := L) (m := 4) (s := s) (t := t) (by decide)

/-- In a finite thick generalized octagon (`n = 8`) of polygon order `(s, t)`,
`tr(A ^ 2) = s * (t + 1) * |P|`. -/
theorem trace_sq_pointCollinearityMatrix_of_eight :
    Matrix.trace (pointCollinearityMatrix P L ^ 2) =
      (s * (t + 1) : ℝ) * (Fintype.card P : ℝ) :=
  trace_sq_of_three_le (P := P) (L := L) (m := 4) (s := s) (t := t) (by decide)

/-- In a finite thick generalized octagon (`n = 8`) of polygon order `(s, t)`,
`tr(A ^ 3) = (s - 1) * (s * (t + 1)) * |P|`. -/
theorem trace_cube_pointCollinearityMatrix_of_eight :
    Matrix.trace (pointCollinearityMatrix P L ^ 3) =
      (s - 1 : ℝ) * (s * (t + 1) : ℝ) * (Fintype.card P : ℝ) :=
  trace_cube_of_three_le (P := P) (L := L) (m := 4) (s := s) (t := t) (by decide)

/-- In a finite thick generalized octagon (`n = 8`) of polygon order `(s, t)`,
`tr(A ^ 4) = ((s - 1)^2 + s * (t + 1) + s * t) * (s * (t + 1)) * |P|`. -/
theorem trace_pow_four_pointCollinearityMatrix_of_eight :
    Matrix.trace (pointCollinearityMatrix P L ^ 4) =
      ((s - 1 : ℝ) ^ 2 + (s * (t + 1) : ℝ) + (s * t : ℝ)) *
        (s * (t + 1) : ℝ) * (Fintype.card P : ℝ) := by
  let A := pointCollinearityMatrix P L
  have hcube : A ^ 3 = (s * (t + 1) : ℝ) • A + (s - 1 : ℝ) • A ^ 2 +
      (s * t : ℝ) • A + (s - 1 : ℝ) • pointDistMatrix P L 2 + pointDistMatrix P L 3 := by
    calc A ^ 3 = A * A ^ 2 := pow_succ' A 2
      _ = (s * (t + 1) : ℝ) • A + (s - 1 : ℝ) • A ^ 2 + A * pointDistMatrix P L 2 := by
          nth_rw 1 [sq_pointCollinearityMatrix_of_eight (s := s) (t := t)]
          rw [mul_add, mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← sq]
      _ = _ := by
          rw [pointCollinearityMatrix_mul_pointDistMatrix_two_of_eight (s := s) (t := t)]; abel
  change Matrix.trace (A ^ 4) = _
  rw [pow_succ' A 3, hcube, mul_add, mul_add, mul_add, mul_add, mul_smul_comm, ← sq, mul_smul_comm,
    ← pow_succ' A 2, mul_smul_comm, ← sq, mul_smul_comm]
  simp only [Matrix.trace_add, Matrix.trace_smul, A,
    trace_sq_pointCollinearityMatrix_of_eight (s := s) (t := t),
    trace_cube_pointCollinearityMatrix_of_eight (s := s) (t := t),
    trace_mul_pointDistMatrix_of_ne_one (by decide : 2 ≠ 1),
    trace_mul_pointDistMatrix_of_ne_one (by decide : 3 ≠ 1), smul_eq_mul]; ring

/-- **Bose–Mesner Quintic Annihilation for Generalized Octagons (`n = 8`)**: the point-collinearity
matrix `A` of a finite thick generalized octagon of polygon order `(s, t)` satisfies
`(A - k I)(A + (t + 1) I)(A - (s - 1) I)((A - (s - 1) I)^2 - 2 s t I) = 0` with `k = s * (t + 1)`.
-/
theorem boseMesner_annihilation_of_eight :
    (pointCollinearityMatrix P L - (s * (t + 1) : ℝ) • 1) *
      (pointCollinearityMatrix P L + (t + 1 : ℝ) • 1) *
      (pointCollinearityMatrix P L - (s - 1 : ℝ) • 1) *
      ((pointCollinearityMatrix P L - (s - 1 : ℝ) • 1) ^ 2 - (2 * s * t : ℝ) • 1) = 0 := by
  let A := pointCollinearityMatrix P L
  let φ := Polynomial.aeval (R := ℝ) A
  have hassoc : (A - (s * (t + 1) : ℝ) • 1) * (A + (t + 1 : ℝ) • 1) *
      (A - (s - 1 : ℝ) • 1) * ((A - (s - 1 : ℝ) • 1) ^ 2 - (2 * s * t : ℝ) • 1) =
      (A - (s * (t + 1) : ℝ) • 1) * ((A + (t + 1 : ℝ) • 1) * (A - (s - 1 : ℝ) • 1) *
        ((A - (s - 1 : ℝ) • 1) ^ 2 - (2 * s * t : ℝ) • 1)) := by simp only [mul_assoc]
  change (A - (s * (t + 1) : ℝ) • 1) * (A + (t + 1 : ℝ) • 1) *
      (A - (s - 1 : ℝ) • 1) * ((A - (s - 1 : ℝ) • 1) ^ 2 - (2 * s * t : ℝ) • 1) = 0
  rw [hassoc]
  refine annihilate_of_smul_allOnes_eq (m := 4) (s := s) (t := t) ?_
  have hsum : 1 + A + pointDistMatrix P L 2 + pointDistMatrix P L 3 + pointDistMatrix P L 4 =
      Matrix.of (fun _ _ : P ↦ (1 : ℝ)) := by
    have h := sum_pointDistMatrix_eq_of (P := P) (L := L) (m := 4)
    rwa [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, pointDistMatrix_zero, ← pointCollinearityMatrix_def] at h
  have hA2_eq : pointDistMatrix P L 2 = A ^ 2 - (s - 1 : ℝ) • A - (s * (t + 1) : ℝ) • 1 := by
    dsimp only [A]; rw [sq_pointCollinearityMatrix_of_eight (s := s) (t := t)]; abel
  have hA3_eq : pointDistMatrix P L 3 =
      A * pointDistMatrix P L 2 - (s * t : ℝ) • A - (s - 1 : ℝ) • pointDistMatrix P L 2 := by
    dsimp only [A]
    rw [pointCollinearityMatrix_mul_pointDistMatrix_two_of_eight (s := s) (t := t)]; abel
  have h4 : (t + 1 : ℝ) • pointDistMatrix P L 4 =
      A * pointDistMatrix P L 3 - (s * t : ℝ) • pointDistMatrix P L 2 -
        (s - 1 : ℝ) • pointDistMatrix P L 3 := by
    dsimp only [A]
    rw [pointCollinearityMatrix_mul_pointDistMatrix_three_of_eight (s := s) (t := t)]; abel
  let p₂ : Polynomial ℝ :=
    Polynomial.X ^ 2 - Polynomial.C (s - 1 : ℝ) * Polynomial.X - Polynomial.C (s * (t + 1) : ℝ)
  let p₃ : Polynomial ℝ :=
    Polynomial.X * p₂ - Polynomial.C (s * t : ℝ) * Polynomial.X - Polynomial.C (s - 1 : ℝ) * p₂
  have hp₂ : Polynomial.aeval (R := ℝ) A p₂ = pointDistMatrix P L 2 := by
    dsimp only [p₂]
    rw [map_sub, map_sub, map_pow, map_mul, Polynomial.aeval_X, aeval_C_smul, aeval_C_smul,
      smul_mul_assoc, one_mul, hA2_eq]
  have hp₃ : Polynomial.aeval (R := ℝ) A p₃ = pointDistMatrix P L 3 := by
    dsimp only [p₃]
    simp only [map_sub (Polynomial.aeval (R := ℝ) A), map_mul (Polynomial.aeval (R := ℝ) A),
      Polynomial.aeval_X, aeval_C_smul, hp₂, smul_mul_assoc, one_mul, hA3_eq]
  have hpoly : Polynomial.C (t + 1 : ℝ) * (1 + Polynomial.X + p₂ + p₃) +
      (Polynomial.X * p₃ - Polynomial.C (s * t : ℝ) * p₂ - Polynomial.C (s - 1 : ℝ) * p₃) =
      (Polynomial.X + Polynomial.C (t + 1 : ℝ)) * (Polynomial.X - Polynomial.C (s - 1 : ℝ)) *
        ((Polynomial.X - Polynomial.C (s - 1 : ℝ)) ^ 2 - Polynomial.C (2 * s * t : ℝ)) := by
    dsimp only [p₂, p₃]; simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring
  have haev := congrArg φ hpoly
  simp only [φ, map_add (Polynomial.aeval (R := ℝ) A), map_sub (Polynomial.aeval (R := ℝ) A),
    map_mul (Polynomial.aeval (R := ℝ) A), map_pow (Polynomial.aeval (R := ℝ) A),
    map_one (Polynomial.aeval (R := ℝ) A), Polynomial.aeval_X, aeval_C_smul, hp₂, hp₃,
    smul_mul_assoc, one_mul] at haev
  rw [← hsum, smul_add, h4, haev]
end DecidableOctagon
end OctagonBoseMesner

end BoseMesnerMultiplication

/-! ### Section 2: Feit–Higman Square Conditions and Prime-Power Octagon Restriction -/

section FeitHigmanSquares

private lemma exists_nat_trace_of_isIdempotentElem {ι : Type*} [Fintype ι]
    {E : Matrix ι ι ℝ} (hE : IsIdempotentElem E) : ∃ m : ℕ, E.trace = (m : ℝ) := by
  have he : IsIdempotentElem E.mulVecLin := by
    rw [isIdempotentElem_iff, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hE.eq]
  exact ⟨Module.finrank ℝ (LinearMap.range E.mulVecLin),
    (Matrix.trace_mulVecLin_eq E).symm.trans
      ((LinearMap.isProj_range_iff_isIdempotentElem E.mulVecLin).mpr he).trace⟩

private lemma isIdempotentElem_aeval_lagrange_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {Q : Polynomial ℝ} {r δ : ℝ}
    (hvanish : Polynomial.aeval (R := ℝ) A ((Polynomial.X - Polynomial.C r) * Q) = 0)
    (hδ_eq : Q.eval r = δ) (hδ_ne : δ ≠ 0) :
    IsIdempotentElem (Polynomial.aeval (R := ℝ) A (Polynomial.C δ⁻¹ * Q)) := by
  let L : Polynomial ℝ := Polynomial.C δ⁻¹ * Q
  have hroot : Polynomial.IsRoot (L - 1) r := by
    simp [L, Polynomial.IsRoot, hδ_eq, inv_mul_cancel₀ hδ_ne]
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hprod : L * (L - 1) = ((Polynomial.X - Polynomial.C r) * Q) * (Polynomial.C δ⁻¹ * R) := by
    dsimp only [L]; rw [hR]; ring
  have haeval : Polynomial.aeval (R := ℝ) A L * (Polynomial.aeval (R := ℝ) A L - 1) = 0 := by
    rw [← map_one (Polynomial.aeval (R := ℝ) A), ← map_sub, ← map_mul, hprod, map_mul, hvanish,
      zero_mul]
  rw [isIdempotentElem_iff]
  rw [mul_sub, mul_one] at haeval
  exact sub_eq_zero.mp haeval

private lemma exists_int_trace_diff_of_quadratic_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (B : Polynomial ℝ) (u : ℝ) {D : ℝ} (hD : 0 ≤ D) {c₀ c₁ : ℝ}
    (hvanish : Polynomial.aeval (R := ℝ) A
      (B * ((Polynomial.X - Polynomial.C u) ^ 2 - Polynomial.C D)) = 0)
    (hδp : B.eval (u + Real.sqrt D) * (2 * Real.sqrt D) = c₀ + c₁ * Real.sqrt D)
    (hδm : B.eval (u - Real.sqrt D) * (-2 * Real.sqrt D) = c₀ - c₁ * Real.sqrt D)
    (hden : c₀ ^ 2 - c₁ ^ 2 * D ≠ 0) :
    ∃ z : ℤ, (c₀ ^ 2 - c₁ ^ 2 * D) * (z : ℝ) * Real.sqrt D =
      2 * (c₀ * (Polynomial.aeval (R := ℝ) A B).trace -
        c₁ * (Polynomial.aeval (R := ℝ) A (B * (Polynomial.X - Polynomial.C u))).trace) * D := by
  set w := Real.sqrt D
  have hw2 : w ^ 2 = D := Real.sq_sqrt hD
  have hCw : Polynomial.C w ^ 2 = Polynomial.C D := by rw [← map_pow, hw2]
  let Qp : Polynomial ℝ := B * (Polynomial.X - Polynomial.C (u - w))
  let Qm : Polynomial ℝ := B * (Polynomial.X - Polynomial.C (u + w))
  have hQp_fac : (Polynomial.X - Polynomial.C (u + w)) * Qp =
      B * ((Polynomial.X - Polynomial.C u) ^ 2 - Polynomial.C D) := by
    dsimp only [Qp]; rw [map_add, map_sub, ← hCw]; ring
  have hQm_fac : (Polynomial.X - Polynomial.C (u - w)) * Qm =
      B * ((Polynomial.X - Polynomial.C u) ^ 2 - Polynomial.C D) := by
    dsimp only [Qm]; rw [map_add, map_sub, ← hCw]; ring
  set δp := c₀ + c₁ * w; set δm := c₀ - c₁ * w
  have hδ_prod : δp * δm = c₀ ^ 2 - c₁ ^ 2 * D := by dsimp only [δp, δm]; rw [← hw2]; ring
  have hδ_ne : δp * δm ≠ 0 := hδ_prod ▸ hden
  have hQp_eval : Qp.eval (u + w) = δp := by
    dsimp only [Qp]; rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, show u + w - (u - w) = 2 * w by ring, hδp]
  have hQm_eval : Qm.eval (u - w) = δm := by
    dsimp only [Qm]; rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, show u - w - (u + w) = -2 * w by ring, hδm]
  obtain ⟨mp, hmp⟩ := exists_nat_trace_of_isIdempotentElem <|
    isIdempotentElem_aeval_lagrange_factor (hQp_fac ▸ hvanish) hQp_eval
      (mul_ne_zero_iff.mp hδ_ne).1
  obtain ⟨mm, hmm⟩ := exists_nat_trace_of_isIdempotentElem <|
    isIdempotentElem_aeval_lagrange_factor (hQm_fac ▸ hvanish) hQm_eval
      (mul_ne_zero_iff.mp hδ_ne).2
  set TB := (Polynomial.aeval (R := ℝ) A B).trace
  set TC := (Polynomial.aeval (R := ℝ) A (B * (Polynomial.X - Polynomial.C u))).trace
  have hTp : (Polynomial.aeval (R := ℝ) A Qp).trace = TC + w * TB := by
    have hQp_eq : Qp = B * (Polynomial.X - Polynomial.C u) + Polynomial.C w * B := by
      dsimp only [Qp]; rw [map_sub]; ring
    rw [hQp_eq, map_add, Matrix.trace_add, map_mul (Polynomial.aeval (R := ℝ) A) (Polynomial.C w),
      aeval_C_smul, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  have hTm : (Polynomial.aeval (R := ℝ) A Qm).trace = TC - w * TB := by
    have hQm_eq : Qm = B * (Polynomial.X - Polynomial.C u) - Polynomial.C w * B := by
      dsimp only [Qm]; rw [map_add]; ring
    rw [hQm_eq, map_sub, Matrix.trace_sub, map_mul (Polynomial.aeval (R := ℝ) A) (Polynomial.C w),
      aeval_C_smul, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  have hmp_mul : δp * (mp : ℝ) = TC + w * TB := by
    rw [← hmp, map_mul, aeval_C_smul, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul,
      mul_inv_cancel_left₀ (mul_ne_zero_iff.mp hδ_ne).1, hTp]
  have hmm_mul : δm * (mm : ℝ) = TC - w * TB := by
    rw [← hmm, map_mul, aeval_C_smul, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul,
      mul_inv_cancel_left₀ (mul_ne_zero_iff.mp hδ_ne).2, hTm]
  refine ⟨(mp : ℤ) - (mm : ℤ), ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← hδ_prod]
  have hlin : (δp * δm) * ((mp : ℝ) - (mm : ℝ)) = δm * (δp * (mp : ℝ)) - δp * (δm * (mm : ℝ)) := by
    ring
  rw [hlin, hmp_mul, hmm_mul]; dsimp only [δp, δm]; rw [← hw2]; ring

private lemma trace_aeval_quartic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c₄ c₃ c₂ c₁ c₀ : ℝ) :
    (Polynomial.aeval (R := ℝ) A (Polynomial.C c₄ * Polynomial.X ^ 4 +
      Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)).trace =
      c₄ * (A ^ 4).trace + c₃ * (A ^ 3).trace + c₂ * (A ^ 2).trace +
        c₁ * A.trace + c₀ * (Fintype.card ι : ℝ) := by
  simp only [map_add (Polynomial.aeval (R := ℝ) A), map_mul (Polynomial.aeval (R := ℝ) A),
    map_pow (Polynomial.aeval (R := ℝ) A), Polynomial.aeval_X, aeval_C_smul, smul_mul_assoc,
    one_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]

private lemma trace_aeval_factor2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (a b : ℝ) :
    (Polynomial.aeval (R := ℝ) A
      ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))).trace =
      (A ^ 2).trace - (a + b) * A.trace + a * b * (Fintype.card ι : ℝ) := by
  have hexp : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
      Polynomial.C 0 * Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 3 +
        Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-(a + b)) * Polynomial.X +
        Polynomial.C (a * b) := by simp only [map_zero, map_one, map_neg, map_add, map_mul]; ring
  rw [hexp, trace_aeval_quartic]; ring

private lemma trace_aeval_factor3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (a b c : ℝ) :
    (Polynomial.aeval (R := ℝ) A ((Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c))).trace =
      (A ^ 3).trace - (a + b + c) * (A ^ 2).trace +
        (a * b + a * c + b * c) * A.trace - a * b * c * (Fintype.card ι : ℝ) := by
  have hexp : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) =
      Polynomial.C 0 * Polynomial.X ^ 4 + Polynomial.C 1 * Polynomial.X ^ 3 +
        Polynomial.C (-(a + b + c)) * Polynomial.X ^ 2 +
        Polynomial.C (a * b + a * c + b * c) * Polynomial.X +
        Polynomial.C (-(a * b * c)) := by
    simp only [map_zero, map_one, map_neg, map_add, map_mul]; ring
  rw [hexp, trace_aeval_quartic]; ring

private lemma trace_aeval_factor4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (a b c d : ℝ) :
    (Polynomial.aeval (R := ℝ) A ((Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c) *
      (Polynomial.X - Polynomial.C d))).trace =
      (A ^ 4).trace - (a + b + c + d) * (A ^ 3).trace +
        (a * b + a * c + a * d + b * c + b * d + c * d) * (A ^ 2).trace -
        (a * b * c + a * b * d + a * c * d + b * c * d) * A.trace +
        a * b * c * d * (Fintype.card ι : ℝ) := by
  have hexp : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C d) =
      Polynomial.C 1 * Polynomial.X ^ 4 + Polynomial.C (-(a + b + c + d)) * Polynomial.X ^ 3 +
        Polynomial.C (a * b + a * c + a * d + b * c + b * d + c * d) * Polynomial.X ^ 2 +
        Polynomial.C (-(a * b * c + a * b * d + a * c * d + b * c * d)) * Polynomial.X +
        Polynomial.C (a * b * c * d) := by
    simp only [map_one, map_neg, map_add, map_mul]; ring
  rw [hexp, trace_aeval_quartic]; ring

private lemma isSquare_of_quadratic_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (B : Polynomial ℝ) (u : ℝ) {D : ℕ} {c₀ c₁ r : ℤ}
    (hvanish : Polynomial.aeval (R := ℝ) A
      (B * ((Polynomial.X - Polynomial.C u) ^ 2 - Polynomial.C (D : ℝ))) = 0)
    (hδp : B.eval (u + Real.sqrt D) * (2 * Real.sqrt D) = (c₀ : ℝ) + (c₁ : ℝ) * Real.sqrt D)
    (hδm : B.eval (u - Real.sqrt D) * (-2 * Real.sqrt D) = (c₀ : ℝ) - (c₁ : ℝ) * Real.sqrt D)
    (hc : (c₀ : ℝ) ^ 2 - (c₁ : ℝ) ^ 2 * (D : ℝ) ≠ 0) (hr : (r : ℝ) ≠ 0)
    (htr : (r : ℝ) = 2 * ((c₀ : ℝ) * (Polynomial.aeval (R := ℝ) A B).trace -
      (c₁ : ℝ) * (Polynomial.aeval (R := ℝ) A (B * (Polynomial.X - Polynomial.C u))).trace) *
      (D : ℝ)) :
    IsSquare D := by
  obtain ⟨z, hz⟩ := exists_int_trace_diff_of_quadratic_split B u (Nat.cast_nonneg D)
    hvanish hδp hδm hc
  let c : ℤ := (c₀ ^ 2 - c₁ ^ 2 * (D : ℤ)) * z
  have heq : (c : ℝ) * Real.sqrt (D : ℝ) = (r : ℝ) := by
    rw [htr, ← hz]; dsimp only [c]; push_cast; ring
  have hc0 : (c : ℝ) ≠ 0 := fun hc0 ↦ hr (by rw [hc0, zero_mul] at heq; exact heq.symm)
  have hnot_irr : ¬ Irrational (Real.sqrt (D : ℝ)) := fun hirr ↦
    hirr ⟨(r : ℚ) / (c : ℚ), by
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, ← heq, mul_div_cancel_left₀ _ hc0]⟩
  exact Classical.not_not.mp (mt irrational_sqrt_natCast_iff.mpr hnot_irr)

section PolygonSquares
variable {P L : Type*} [Membership P L] {s t : ℕ}

/-- **Feit–Higman Square Condition for Generalized Hexagons (`n = 6`)**: in any thick generalized
hexagon `(P, L)` of polygon order `(s, t)`, the product `s * t` is a perfect square in `ℕ`. -/
theorem IsGeneralizedPolygon.isSquare_mul_of_six
    [IsGeneralizedPolygon P L 6] [HasPolygonOrder P L s t] : IsSquare (s * t) := by
  classical
  have : Finite P := HasPolygonOrder.finite_points (P := P) (L := L) (n := 6) (s := s) (t := t)
  cases nonempty_fintype P
  have hs : (2 : ℝ) ≤ s := by
    exact_mod_cast HasPolygonOrder.two_le_left (P := P) (L := L) (n := 6) (s := s) (t := t)
  have ht : (2 : ℝ) ≤ t := by
    exact_mod_cast HasPolygonOrder.two_le_right (P := P) (L := L) (n := 6) (s := s) (t := t)
  have hs_pos : (0 : ℝ) < s := by linarith
  have ht_pos : (0 : ℝ) < t := by linarith
  let A := pointCollinearityMatrix P L
  let k : ℝ := s * (t + 1); let r₀ : ℝ := -(t + 1 : ℝ); let u : ℝ := (s : ℝ) - 1
  let B : Polynomial ℝ := (Polynomial.X - Polynomial.C k) * (Polynomial.X - Polynomial.C r₀)
  have hB_aeval : Polynomial.aeval (R := ℝ) A
      (B * ((Polynomial.X - Polynomial.C u) ^ 2 - Polynomial.C ((s * t : ℕ) : ℝ))) = 0 := by
    have hr₀ : Polynomial.X - Polynomial.C r₀ = Polynomial.X + Polynomial.C (t + 1 : ℝ) := by
      dsimp [r₀]; rw [map_neg, sub_neg_eq_add]
    dsimp only [B]; rw [hr₀, Nat.cast_mul]
    simp only [map_mul (Polynomial.aeval (R := ℝ) A), map_sub (Polynomial.aeval (R := ℝ) A),
      map_add (Polynomial.aeval (R := ℝ) A), map_pow (Polynomial.aeval (R := ℝ) A),
      Polynomial.aeval_X, aeval_C_smul]
    exact boseMesner_annihilation_of_six (P := P) (L := L) (s := s) (t := t)
  let kz : ℤ := s * (t + 1); let r₀z : ℤ := -(t + 1 : ℤ); let uz : ℤ := (s : ℤ) - 1
  let c₀ : ℤ := 2 * ((uz - kz) + (uz - r₀z)) * (s * t)
  let c₁ : ℤ := 2 * ((uz - kz) * (uz - r₀z) + s * t)
  let rint : ℤ := 4 * (s * t : ℤ) ^ 3 * ((s * t : ℤ) ^ 2 + s * t + 1) *
      (s + 1) * (t + 1) * (s - 1) * (t - 1)
  refine isSquare_of_quadratic_split B u (c₀ := c₀) (c₁ := c₁) (r := rint) hB_aeval
    (by set w := Real.sqrt ((s * t : ℕ) : ℝ)
        have hw : w ^ 2 = (s : ℝ) * t :=
          (Real.sq_sqrt (Nat.cast_nonneg _)).trans (Nat.cast_mul s t)
        simp only [B, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [show (u + w - k) * (u + w - r₀) * (2 * w) =
          2 * ((u - k) + (u - r₀)) * w ^ 2 + 2 * ((u - k) * (u - r₀) + w ^ 2) * w by ring, hw]
        dsimp only [c₀, c₁, uz, kz, r₀z, u, k, r₀]; push_cast; ring)
    (by set w := Real.sqrt ((s * t : ℕ) : ℝ)
        have hw : w ^ 2 = (s : ℝ) * t :=
          (Real.sq_sqrt (Nat.cast_nonneg _)).trans (Nat.cast_mul s t)
        simp only [B, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [show (u - w - k) * (u - w - r₀) * (-2 * w) =
          2 * ((u - k) + (u - r₀)) * w ^ 2 - 2 * ((u - k) * (u - r₀) + w ^ 2) * w by ring, hw]
        dsimp only [c₀, c₁, uz, kz, r₀z, u, k, r₀]; push_cast; ring)
    ?_ ?_ ?_
  · have heq : (c₀ : ℝ) ^ 2 - (c₁ : ℝ) ^ 2 * ((s * t : ℕ) : ℝ) =
        -4 * ((s : ℝ) * t) * ((s * t : ℝ) ^ 2 + s * t + 1) * ((s : ℝ) ^ 2 + s * t + (t : ℝ) ^ 2) :=
      by dsimp only [c₀, c₁, uz, kz, r₀z]; push_cast; ring
    have hp : 0 < 4 * ((s : ℝ) * t) * ((s * t : ℝ) ^ 2 + s * t + 1) *
        ((s : ℝ) ^ 2 + s * t + (t : ℝ) ^ 2) := by positivity
    linarith
  · have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
    have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    have hp : (0 : ℝ) < rint := by dsimp only [rint]; push_cast; positivity
    exact hp.ne'
  · dsimp only [B]; rw [trace_aeval_factor2 A k r₀, trace_aeval_factor3 A k r₀ u]; dsimp only [A]
    rw [trace_pointCollinearityMatrix, trace_sq_pointCollinearityMatrix_of_six (s := s) (t := t),
      trace_cube_pointCollinearityMatrix_of_six (s := s) (t := t),
      fintypeCard_points_six (P := P) (L := L) (s := s) (t := t)]
    dsimp only [rint, c₀, c₁, uz, kz, r₀z, u, k, r₀]; push_cast; ring

/-- **Feit–Higman Square Condition for Generalized Octagons (`n = 8`)**: in any thick generalized
octagon `(P, L)` of polygon order `(s, t)`, twice the product `2 * s * t` is a perfect square in
`ℕ`. -/
theorem IsGeneralizedPolygon.isSquare_two_mul_of_eight
    [IsGeneralizedPolygon P L 8] [HasPolygonOrder P L s t] : IsSquare (2 * s * t) := by
  classical
  have : Finite P := HasPolygonOrder.finite_points (P := P) (L := L) (n := 8) (s := s) (t := t)
  cases nonempty_fintype P
  have hs : (2 : ℝ) ≤ s := by
    exact_mod_cast HasPolygonOrder.two_le_left (P := P) (L := L) (n := 8) (s := s) (t := t)
  have ht : (2 : ℝ) ≤ t := by
    exact_mod_cast HasPolygonOrder.two_le_right (P := P) (L := L) (n := 8) (s := s) (t := t)
  have hs_pos : (0 : ℝ) < s := by linarith
  have ht_pos : (0 : ℝ) < t := by linarith
  let A := pointCollinearityMatrix P L
  let k : ℝ := s * (t + 1); let r₀ : ℝ := -(t + 1 : ℝ); let u : ℝ := (s : ℝ) - 1
  let B : Polynomial ℝ :=
    (Polynomial.X - Polynomial.C k) * (Polynomial.X - Polynomial.C r₀) *
      (Polynomial.X - Polynomial.C u)
  have hB_aeval : Polynomial.aeval (R := ℝ) A
      (B * ((Polynomial.X - Polynomial.C u) ^ 2 - Polynomial.C ((2 * s * t : ℕ) : ℝ))) = 0 := by
    have hr₀ : Polynomial.X - Polynomial.C r₀ = Polynomial.X + Polynomial.C (t + 1 : ℝ) := by
      dsimp [r₀]; rw [map_neg, sub_neg_eq_add]
    have hD : ((2 * s * t : ℕ) : ℝ) = (2 * s * t : ℝ) := by push_cast; rfl
    dsimp only [B]; rw [hr₀, hD]
    simp only [map_mul (Polynomial.aeval (R := ℝ) A), map_sub (Polynomial.aeval (R := ℝ) A),
      map_add (Polynomial.aeval (R := ℝ) A), map_pow (Polynomial.aeval (R := ℝ) A),
      Polynomial.aeval_X, aeval_C_smul]
    exact boseMesner_annihilation_of_eight (P := P) (L := L) (s := s) (t := t)
  let kz : ℤ := s * (t + 1); let r₀z : ℤ := -(t + 1 : ℤ); let uz : ℤ := (s : ℤ) - 1
  let c₀ : ℤ := 2 * ((uz - kz) * (uz - r₀z) + 2 * s * t) * (2 * s * t)
  let c₁ : ℤ := 2 * ((uz - kz) + (uz - r₀z)) * (2 * s * t)
  let rint : ℤ := -(16 * (s * t : ℤ) ^ 4 * ((s * t : ℤ) ^ 2 + 1) *
      (s + 1) * (t + 1) * (s - 1) * (t - 1) * (s * t + 1))
  refine isSquare_of_quadratic_split B u (c₀ := c₀) (c₁ := c₁) (r := rint) hB_aeval
    (by set w := Real.sqrt ((2 * s * t : ℕ) : ℝ)
        have hw : w ^ 2 = 2 * (s : ℝ) * t := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
        simp only [B, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [show (u + w - k) * (u + w - r₀) * (u + w - u) * (2 * w) =
          2 * ((u - k) * (u - r₀) + w ^ 2) * w ^ 2 +
            2 * ((u - k) + (u - r₀)) * w ^ 2 * w by ring, hw]
        dsimp only [c₀, c₁, uz, kz, r₀z, u, k, r₀]; push_cast; ring)
    (by set w := Real.sqrt ((2 * s * t : ℕ) : ℝ)
        have hw : w ^ 2 = 2 * (s : ℝ) * t := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
        simp only [B, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [show (u - w - k) * (u - w - r₀) * (u - w - u) * (-2 * w) =
          2 * ((u - k) * (u - r₀) + w ^ 2) * w ^ 2 -
            2 * ((u - k) + (u - r₀)) * w ^ 2 * w by ring, hw]
        dsimp only [c₀, c₁, uz, kz, r₀z, u, k, r₀]; push_cast; ring)
    ?_ ?_ ?_
  · have heq : (c₀ : ℝ) ^ 2 - (c₁ : ℝ) ^ 2 * ((2 * s * t : ℕ) : ℝ) =
        16 * ((s : ℝ) * t) ^ 2 * ((s * t : ℝ) ^ 2 + 1) * ((s : ℝ) ^ 2 + (t : ℝ) ^ 2) := by
      dsimp only [c₀, c₁, uz, kz, r₀z]; push_cast; ring
    rw [heq]; positivity
  · have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
    have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    have hp : 0 < 16 * (s * t : ℝ) ^ 4 * ((s * t : ℝ) ^ 2 + 1) * ((s : ℝ) + 1) * ((t : ℝ) + 1) *
        ((s : ℝ) - 1) * ((t : ℝ) - 1) * (s * t + 1) := by positivity
    have hneg : (rint : ℝ) < 0 := by dsimp only [rint]; push_cast; linarith
    exact hneg.ne
  · dsimp only [B]
    rw [trace_aeval_factor3 A k r₀ u, trace_aeval_factor4 A k r₀ u u]; dsimp only [A]
    rw [trace_pointCollinearityMatrix, trace_sq_pointCollinearityMatrix_of_eight (s := s) (t := t),
      trace_cube_pointCollinearityMatrix_of_eight (s := s) (t := t),
      trace_pow_four_pointCollinearityMatrix_of_eight (s := s) (t := t),
      fintypeCard_points_eight (P := P) (L := L) (s := s) (t := t)]
    dsimp only [rint, c₀, c₁, uz, kz, r₀z, u, k, r₀]; push_cast; ring

/-- **Prime-Power Octagon Exponent Restriction**: if `q` is a prime power and there exists a thick
generalized octagon `(P, L)` of polygon order `(q, q ^ 2)`, then `q = 2 ^ (2 * e + 1)` for some
`e : ℕ`. -/
theorem exists_odd_two_pow_of_isGeneralizedPolygon_eight {q : ℕ} (hq : IsPrimePow q)
    [IsGeneralizedPolygon P L 8] [HasPolygonOrder P L q (q ^ 2)] :
    ∃ e : ℕ, q = 2 ^ (2 * e + 1) := by
  obtain ⟨r, hr⟩ := IsGeneralizedPolygon.isSquare_two_mul_of_eight
    (P := P) (L := L) (s := q) (t := q ^ 2)
  obtain ⟨p, a, hp, _, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have hprod : 2 * p ^ (3 * a) = r ^ 2 :=
    (show 2 * p ^ (3 * a) = 2 * p ^ a * (p ^ a) ^ 2 by ring).trans (hr.trans (sq r).symm)
  have hval := congrArg (fun n : ℕ ↦ n.factorization 2) hprod
  rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hp.pos.ne'), Nat.factorization_pow,
    Nat.factorization_pow, add_apply, smul_apply, smul_apply,
    Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, smul_eq_mul] at hval
  by_cases hp2 : p = 2
  · subst hp2; rw [Nat.Prime.factorization_self Nat.prime_two, mul_one] at hval
    exact ⟨a / 2, congrArg (2 ^ ·) (by omega)⟩
  · have hndvd : ¬ 2 ∣ p := fun hdvd ↦
      hp2 ((hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)).symm
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero] at hval; omega
end PolygonSquares
section NonexistenceCorollaries
universe u v
/-- Hypothesis-sharpness nonexistence witness: no thick generalized hexagon (`n = 6`) has polygon
order `(2, 3)` since `2 * 3 = 6` is not a square. -/
theorem not_exists_isGeneralizedPolygon_six_two_three :
    ¬ ∃ (P : Type u) (L : Type v) (_ : Membership P L),
      IsGeneralizedPolygon P L 6 ∧ HasPolygonOrder P L 2 3 := by
  rintro ⟨P, L, _, hG, hO⟩
  obtain ⟨r, hr⟩ := @IsGeneralizedPolygon.isSquare_mul_of_six P L _ 2 3 hG hO
  by_cases hle : r ≤ 2 <;> nlinarith

/-- Hypothesis-sharpness nonexistence witness: no thick generalized octagon (`n = 8`) has polygon
order `(3, 9)` since `q = 3` is an odd prime rather than an odd power of `2`. -/
theorem not_exists_isGeneralizedPolygon_eight_three_nine :
    ¬ ∃ (P : Type u) (L : Type v) (_ : Membership P L),
      IsGeneralizedPolygon P L 8 ∧ HasPolygonOrder P L 3 9 := by
  rintro ⟨P, L, _, hG, hO⟩
  obtain ⟨e, he⟩ := @exists_odd_two_pow_of_isGeneralizedPolygon_eight
    P L _ 3 Nat.prime_three.isPrimePow hG hO
  have hmod := congrArg (· % 2) he; rw [Nat.pow_succ] at hmod; omega

/-- Hypothesis-sharpness nonexistence witness: no thick generalized octagon (`n = 8`) has polygon
order `(4, 16)` since `q = 4 = 2 ^ 2` has even exponent. -/
theorem not_exists_isGeneralizedPolygon_eight_four_sixteen :
    ¬ ∃ (P : Type u) (L : Type v) (_ : Membership P L),
      IsGeneralizedPolygon P L 8 ∧ HasPolygonOrder P L 4 16 := by
  rintro ⟨P, L, _, hG, hO⟩
  have hq4 : IsPrimePow 4 := (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, by decide⟩
  obtain ⟨e, he⟩ := @exists_odd_two_pow_of_isGeneralizedPolygon_eight P L _ 4 hq4 hG hO
  have := Nat.pow_right_injective le_rfl (by simpa using he : 2 ^ 2 = 2 ^ (2 * e + 1)); omega
end NonexistenceCorollaries
end FeitHigmanSquares
/-! ### Section 3: Standard Lean axioms Classical Base Realizations at `n = 3` and `n = 4` -/
section BaseRealizations

/-- **Classical `n = 3` Base Realization**: for every prime power `q`, the projective plane
`ℙ K (Fin 3 → K)` over the Galois field `K` of cardinality `q` is a finite thick generalized
`3`-gon of polygon order `(q, q)` with `q ^ 2 + q + 1` points and `q ^ 2 + q + 1` lines. -/
theorem exists_isGeneralizedPolygon_three_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 3 ∧ HasPolygonOrder P L q q ∧
      Fintype.card P = q ^ 2 + q + 1 ∧ Fintype.card L = q ^ 2 + q + 1 := by
  classical
  open scoped LinearAlgebra.Projectivization in
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let K : Type := GaloisField p k
  let P : Type := ℙ K (Fin 3 → K)
  let fP : Fintype P := Fintype.ofFinite P
  have hcardP : Fintype.card P = (p ^ k) ^ 2 + p ^ k + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank K (Fin 3 → K) (Module.finrank_fin_fun K),
      GaloisField.card p k hk.ne', Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; ring
  have hord_eq : ProjectivePlane.order P P = p ^ k := by
    have hcp := ProjectivePlane.card_points (P := P) P; rw [hcardP] at hcp
    by_cases hlt : ProjectivePlane.order P P < p ^ k
    · have hsq : ProjectivePlane.order P P ^ 2 ≤ (p ^ k) ^ 2 := by
        simpa [sq] using Nat.mul_le_mul hlt.le hlt.le
      omega
    · by_cases hgt : p ^ k < ProjectivePlane.order P P
      · have hsq : (p ^ k) ^ 2 ≤ ProjectivePlane.order P P ^ 2 := by
          simpa [sq] using Nat.mul_le_mul hgt.le hgt.le
        omega
      · omega
  have hord : HasPolygonOrder P P (p ^ k) (p ^ k) :=
    HasPolygonOrder.of_pointCount_eq_of_lineCount_eq
      (fun l ↦ (ProjectivePlane.pointCount_eq P l).trans (by rw [hord_eq]))
      (fun x ↦ (ProjectivePlane.lineCount_eq P x).trans (by rw [hord_eq]))
  exact ⟨P, P, fP, fP, inferInstance, ProjectivePlane.isGeneralizedPolygon_three, hord,
    hcardP, hcardP⟩

private lemma pointCount_eq_of_disjoint_lines {P L : Type*} [Membership P L]
    [IsGeneralizedQuadrangle P L] {l₁ l₂ : L} (hdisj : ∀ p : P, p ∈ l₁ → p ∉ l₂) :
    pointCount P l₁ = pointCount P l₂ := by
  have hdisj' : ∀ q : P, q ∈ l₂ → q ∉ l₁ := fun q hq₂ hq₁ ↦ hdisj q hq₁ hq₂
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨IsGeneralizedQuadrangle.projPoint (hdisj p.val p.property),
        IsGeneralizedQuadrangle.projPoint_mem (hdisj p.val p.property)⟩
      invFun := fun q ↦ ⟨IsGeneralizedQuadrangle.projPoint (hdisj' q.val q.property),
        IsGeneralizedQuadrangle.projPoint_mem (hdisj' q.val q.property)⟩
      left_inv := fun p ↦ Subtype.ext <|
        (IsGeneralizedQuadrangle.projPoint_unique (hdisj' _
          (IsGeneralizedQuadrangle.projPoint_mem (hdisj p.val p.property))) p.property
          ⟨_, IsGeneralizedQuadrangle.projPoint_mem_projLine (hdisj p.val p.property),
            IsGeneralizedQuadrangle.mem_projLine (hdisj p.val p.property)⟩).symm
      right_inv := fun q ↦ Subtype.ext <|
        (IsGeneralizedQuadrangle.projPoint_unique (hdisj _
          (IsGeneralizedQuadrangle.projPoint_mem (hdisj' q.val q.property))) q.property
          ⟨_, IsGeneralizedQuadrangle.projPoint_mem_projLine (hdisj' q.val q.property),
            IsGeneralizedQuadrangle.mem_projLine (hdisj' q.val q.property)⟩).symm }

private lemma exists_ne_point_on_gq {P L : Type*} [Membership P L]
    [hQ : IsGeneralizedQuadrangle P L] (l : L) (x : P) : ∃ p : P, p ∈ l ∧ p ≠ x := by
  classical
  obtain ⟨p₁, p₂, _, h₁, h₂, _, h₁₂, _⟩ := hQ.three_le_pointsOn l
  exact if h : p₁ = x then ⟨p₂, h₂, fun h' ↦ h₁₂ (h.trans h'.symm)⟩ else ⟨p₁, h₁, h⟩

private lemma exists_ne_two_lines_through_gq {P L : Type*} [Membership P L]
    [hQ : IsGeneralizedQuadrangle P L] (p : P) (l m : L) :
    ∃ k : L, p ∈ k ∧ k ≠ l ∧ k ≠ m := by
  classical
  obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hQ.three_le_linesThrough p
  by_cases hl₁ : l₁ = l
  · exact if hm₂ : l₂ = m then
      ⟨l₃, h₃, fun h ↦ h₁₃ (hl₁.trans h.symm), fun h ↦ h₂₃ (hm₂.trans h.symm)⟩
    else ⟨l₂, h₂, fun h ↦ h₁₂ (hl₁.trans h.symm), hm₂⟩
  · by_cases hm₁ : l₁ = m
    · exact if hl₂ : l₂ = l then
        ⟨l₃, h₃, fun h ↦ h₂₃ (hl₂.trans h.symm), fun h ↦ h₁₃ (hm₁.trans h.symm)⟩
      else ⟨l₂, h₂, hl₂, fun h ↦ h₁₂ (hm₁.trans h.symm)⟩
    · exact ⟨l₁, h₁, hl₁, hm₁⟩

private lemma gq_pointCount_eq_pointCount {P L : Type*} [Membership P L]
    [hQ : IsGeneralizedQuadrangle P L] (l₁ l₂ : L) :
    pointCount P l₁ = pointCount P l₂ := by
  classical
  by_cases hle : l₁ = l₂; · subst hle; rfl
  by_cases hmeet : ∃ x : P, x ∈ l₁ ∧ x ∈ l₂
  · obtain ⟨x, hxl₁, hxl₂⟩ := hmeet
    obtain ⟨p, hpl₁, hpx⟩ := exists_ne_point_on_gq l₁ x
    obtain ⟨m, hpm, hml₁, _⟩ := exists_ne_two_lines_through_gq p l₁ l₁
    obtain ⟨q, hqm, hqp⟩ := exists_ne_point_on_gq m p
    have hql₁ : q ∉ l₁ := fun hql₁ ↦ hml₁ (PartialLinear.eq_of_ne_point hqp hqm hpm hql₁ hpl₁)
    have hql₂ : q ∉ l₂ := fun hql₂ ↦ by
      have hqx : q ≠ x := fun hqx ↦ hql₁ (hqx ▸ hxl₁)
      have hml₂ : m ≠ l₂ := fun hml₂ ↦
        hle (PartialLinear.eq_of_ne_point hpx hpl₁ hxl₁ (hml₂ ▸ hpm) hxl₂)
      exact hQ.hasNoTriangles x p q l₁ m l₂ hpx.symm hqx.symm hqp.symm hml₁.symm hle hml₂
        hxl₁ hpl₁ hpm hqm hql₂ hxl₂
    obtain ⟨l₃, hql₃, hl₃m, hl₃k⟩ :=
      exists_ne_two_lines_through_gq q m (IsGeneralizedQuadrangle.projLine hql₂)
    have hm_eq : m = IsGeneralizedQuadrangle.projLine hql₁ :=
      IsGeneralizedQuadrangle.projLine_unique hql₁ hqm hpm hpl₁
    have hdisj₁ : ∀ y : P, y ∈ l₁ → y ∉ l₃ := fun y hyl₁ hyl₃ ↦
      hl₃m ((IsGeneralizedQuadrangle.projLine_unique hql₁ hql₃ hyl₃ hyl₁).trans hm_eq.symm)
    have hdisj₂ : ∀ y : P, y ∈ l₃ → y ∉ l₂ := fun y hyl₃ hyl₂ ↦
      hl₃k (IsGeneralizedQuadrangle.projLine_unique hql₂ hql₃ hyl₃ hyl₂)
    exact (pointCount_eq_of_disjoint_lines hdisj₁).trans (pointCount_eq_of_disjoint_lines hdisj₂)
  · push Not at hmeet; exact pointCount_eq_of_disjoint_lines hmeet

private lemma gq_lineCount_eq_lineCount {P L : Type*} [Membership P L]
    [IsGeneralizedQuadrangle P L] (p₁ p₂ : P) :
    lineCount L p₁ = lineCount L p₂ :=
  gq_pointCount_eq_pointCount (P := Dual L) (L := Dual P) (Dual.toDual p₁) (Dual.toDual p₂)

/-- **Classical `n = 4` Base Realization (`W(2)`)**: the symplectic generalized quadrangle `W(2)` is
a finite thick generalized `4`-gon of polygon order `(2, 2)` with `15` points and `15` lines. -/
theorem exists_isGeneralizedPolygon_four_two :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 4 ∧ HasPolygonOrder P L 2 2 ∧
      Fintype.card P = 15 ∧ Fintype.card L = 15 := by
  classical
  let eL : SymplecticTwoLine ≃ Fin 15 :=
    ⟨SymplecticTwoLine.idx, SymplecticTwoLine.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  let fL : Fintype SymplecticTwoLine := Fintype.ofEquiv (Fin 15) eL.symm
  let _ : IsGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine 4 :=
    IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  obtain ⟨s, hs_def⟩ : ∃ s, s = pointCount SymplecticTwoPoint (⟨0⟩ : SymplecticTwoLine) - 1 :=
    ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t, t = lineCount SymplecticTwoLine (0 : SymplecticTwoPoint) - 1 :=
    ⟨_, rfl⟩
  have hp0_pos : 1 ≤ pointCount SymplecticTwoPoint (⟨0⟩ : SymplecticTwoLine) := by
    obtain ⟨p, _, _, hp, _⟩ := IsGeneralizedQuadrangle.three_le_pointsOn
      (P := SymplecticTwoPoint) (⟨0⟩ : SymplecticTwoLine)
    rw [pointCount, Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩
  have hl0_pos : 1 ≤ lineCount SymplecticTwoLine (0 : SymplecticTwoPoint) := by
    obtain ⟨l, _, _, hl, _⟩ := IsGeneralizedQuadrangle.three_le_linesThrough
      (L := SymplecticTwoLine) (0 : SymplecticTwoPoint)
    rw [lineCount]
    have : Finite {l : SymplecticTwoLine // (0 : SymplecticTwoPoint) ∈ l} :=
      @Subtype.finite _ fL.finite _
    have : Nonempty {l : SymplecticTwoLine // (0 : SymplecticTwoPoint) ∈ l} := ⟨⟨l, hl⟩⟩
    exact Nat.card_pos
  let _ : HasPolygonOrder SymplecticTwoPoint SymplecticTwoLine s t :=
    HasPolygonOrder.of_pointCount_eq_of_lineCount_eq
      (fun l ↦ (gq_pointCount_eq_pointCount l ⟨0⟩).trans
        (by rw [hs_def, Nat.sub_add_cancel hp0_pos]))
      (fun p ↦ (gq_lineCount_eq_lineCount p 0).trans
        (by rw [ht_def, Nat.sub_add_cancel hl0_pos]))
  have hs2 : 2 ≤ s := HasPolygonOrder.two_le_left
    (P := SymplecticTwoPoint) (L := SymplecticTwoLine) (n := 4) (s := s) (t := t)
  have ht2 : 2 ≤ t := HasPolygonOrder.two_le_right
    (P := SymplecticTwoPoint) (L := SymplecticTwoLine) (n := 4) (s := s) (t := t)
  have hcP := fintypeCard_points_four
    (P := SymplecticTwoPoint) (L := SymplecticTwoLine) (s := s) (t := t)
  rw [Fintype.card_fin 15] at hcP
  have hs_eq : s = 2 := by
    by_contra h
    have hst : 3 * 2 ≤ s * t := Nat.mul_le_mul (by omega) ht2
    have : 4 * 7 ≤ (s + 1) * (1 + s * t) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have ht_eq : t = 2 := by
    by_contra h
    have hst : 2 * 3 ≤ s * t := Nat.mul_le_mul hs2 (by omega)
    have : 3 * 7 ≤ (s + 1) * (1 + s * t) := Nat.mul_le_mul (by omega) (by omega)
    omega
  subst hs_eq; subst ht_eq
  exact ⟨SymplecticTwoPoint, SymplecticTwoLine, inferInstance, fL, inferInstance, inferInstance,
    inferInstance, Fintype.card_fin 15, (Fintype.card_congr eL).trans (Fintype.card_fin 15)⟩

private lemma isGeneralizedQuadrangle_of_isKantorFamily {E J : Type*} [Group E]
    {A AStar : J → Subgroup E} (hK : IsKantorFamily A AStar) :
    IsGeneralizedQuadrangle (KantorPoint A AStar) (KantorLine A AStar) :=
  { toPartialLinear := KantorFamily.partialLinear hK
    nonempty_points := ⟨.infty⟩
    existsUnique_proj := fun hpl ↦ by
      obtain ⟨q, m, hpm, hqm, hql, huniq⟩ := KantorFamily.existsUnique_projection hK hpl
      exact ⟨q, ⟨hql, m, hpm, hqm⟩, fun q' ⟨hq'l, m', hpm', hq'm'⟩ ↦
        (huniq q' m' hpm' hq'm' hq'l).1⟩
    three_le_pointsOn := KantorFamily.exists_three_points_mem hK
    three_le_linesThrough := KantorFamily.exists_three_lines_mem hK }

private lemma kantor_lineCount_infty {E J : Type*} [Group E] (A AStar : J → Subgroup E) :
    lineCount (KantorLine A AStar) (.infty : KantorPoint A AStar) = Nat.card J :=
  Nat.card_congr
    { toFun := fun ⟨l, hl⟩ ↦ match l, hl with
        | .radialLine i, _ => i
        | .secantLine i c, hl => False.elim (KantorFamily.not_infty_mem_secantLine i c hl)
      invFun := fun i ↦ ⟨.radialLine i, KantorFamily.infty_mem_radialLine i⟩
      left_inv := fun ⟨l, hl⟩ ↦ by
        cases l <;> [rfl; exact False.elim (KantorFamily.not_infty_mem_secantLine _ _ hl)]
      right_inv := fun _ ↦ rfl }

private lemma kantor_pointCount_secant_one {E J : Type*} [Group E]
    {A AStar : J → Subgroup E} (hK : IsKantorFamily A AStar) (i : J) :
    pointCount (KantorPoint A AStar) (KantorLine.secantLine i (RightCoset.mk (A i) 1)) =
      Nat.card (Option (A i)) := by
  let l₀ : KantorLine A AStar := .secantLine i (RightCoset.mk (A i) 1)
  have hmem_elem : ∀ g : E, (KantorPoint.elem g : KantorPoint A AStar) ∈ l₀ ↔ g ∈ A i := fun g ↦ by
    rw [KantorFamily.elem_mem_secantLine_iff, RightCoset.mk_eq_mk_iff, one_mul, inv_mem_iff]
  have hmem_coset : ∀ c' : RightCoset (AStar i),
      (KantorPoint.cosetStar i c' : KantorPoint A AStar) ∈ l₀ ↔
        c' = RightCoset.mk (AStar i) 1 := fun c' ↦ by
    rw [KantorFamily.cosetStar_same_mem_secantLine_iff hK.le_star, KantorFamily.mapRightCoset_mk]
  exact Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦ match p, hp with
        | .infty, hp => False.elim (KantorFamily.not_infty_mem_secantLine _ _ hp)
        | .cosetStar _ _, _ => none
        | .elem g, hp => some ⟨g, (hmem_elem g).mp hp⟩
      invFun := fun
        | none => ⟨.cosetStar i (RightCoset.mk (AStar i) 1), (hmem_coset _).mpr rfl⟩
        | some a => ⟨.elem a.val, (hmem_elem a.val).mpr a.property⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        cases p with
        | infty => exact False.elim (KantorFamily.not_infty_mem_secantLine _ _ hp)
        | cosetStar j c' =>
          obtain ⟨hji, _, _, _⟩ := KantorFamily.cosetStar_mem_secantLine_iff.mp hp; subst hji
          have hc1 : c' = RightCoset.mk (AStar j) 1 := (hmem_coset c').mp hp; subst hc1; rfl
        | elem _ => rfl
      right_inv := fun o ↦ by cases o <;> rfl }

/-- **Classical `n = 4` Base Realization (Odd-Prime Heisenberg `W(p)`)**: for every odd prime `p`,
the coset geometry of the Heisenberg Kantor family over `ZMod p` is a finite thick generalized
`4`-gon of polygon order `(p, p)` with `(p + 1) * (1 + p * p)` points and `(p + 1) * (1 + p * p)`
lines. -/
theorem exists_isGeneralizedPolygon_four_of_odd_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 4 ∧ HasPolygonOrder P L p p ∧
      Fintype.card P = (p + 1) * (1 + p * p) ∧ Fintype.card L = (p + 1) * (1 + p * p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := fun h ↦ by subst h; exact (Nat.not_odd_iff_even.mpr even_two) hodd
  let A := heisenbergKantorA p hp2
  let AStar := heisenbergKantorAStar p hp2
  have hK : IsKantorFamily A AStar := (isSTGQKantorFamily_heisenberg p hp2).isKantorFamily
  let P : Type := KantorPoint A AStar; let L : Type := KantorLine A AStar
  let _ : IsGeneralizedQuadrangle P L := isGeneralizedQuadrangle_of_isKantorFamily hK
  let _ : IsGeneralizedPolygon P L 4 := IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  have hcard_star : Nat.card (AStar none) = p * p := by
    let eStar : AStar none ≃ ZMod p × ZMod p :=
      { toFun := fun a ↦ (a.val.y, a.val.z)
        invFun := fun q ↦ ⟨⟨0, q.1, q.2⟩, (mem_heisenbergKantorAStar_iff p (i := none)).mpr rfl⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          have hx := (mem_heisenbergKantorAStar_iff p (i := none)).mp ha; ext <;> simp [hx]
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eStar, Nat.card_prod, Nat.card_zmod]
  have hcard_A : Nat.card (A (some 0)) = p := by
    have hij : (none : Option (ZMod p)) ≠ some 0 := by simp
    let eProd : AStar none × A (some 0) ≃ TauCeti.HeisenbergGroup (ZMod p) :=
      { toFun := fun ua ↦ ua.1.val * ua.2.val
        invFun := fun g ↦
          let h := hK.existsUnique_mul_star_self hij g
          (⟨h.choose, h.choose_spec.choose_spec.1⟩,
           ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.1⟩)
        left_inv := fun ⟨⟨u, hu⟩, ⟨a, ha⟩⟩ ↦ by
          have h := hK.existsUnique_mul_star_self hij (u * a)
          obtain ⟨hu_eq, ha_eq⟩ := h.choose_spec.choose_spec.2.2.2 u a hu ha rfl
          exact Prod.ext (Subtype.ext hu_eq.symm) (Subtype.ext ha_eq.symm)
        right_inv := fun g ↦
          (hK.existsUnique_mul_star_self hij g).choose_spec.choose_spec.2.2.1 }
    have hmul : Nat.card (AStar none) * Nat.card (A (some 0)) = p ^ 3 := by
      rw [← Nat.card_prod, Nat.card_congr eProd, TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
    rw [hcard_star] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) (hmul.trans (by ring))
  have hp_sec :
      pointCount P (KantorLine.secantLine (some 0) (RightCoset.mk (A (some 0)) 1)) = p + 1 := by
    cases nonempty_fintype (A (some 0))
    rw [kantor_pointCount_secant_one hK (some 0), Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card, hcard_A]
  have hl_inf : lineCount L .infty = p + 1 := by
    rw [kantor_lineCount_infty A AStar, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
  let _ : HasPolygonOrder P L p p :=
    HasPolygonOrder.of_pointCount_eq_of_lineCount_eq
      (fun l ↦ (gq_pointCount_eq_pointCount l _).trans hp_sec)
      (fun x ↦ (gq_lineCount_eq_lineCount x .infty).trans hl_inf)
  have : Finite P := HasPolygonOrder.finite_points (P := P) (L := L) (n := 4) (s := p) (t := p)
  have : Finite L := HasPolygonOrder.finite_lines (P := P) (L := L) (n := 4) (s := p) (t := p)
  let fP : Fintype P := Fintype.ofFinite P; let fL : Fintype L := Fintype.ofFinite L
  exact ⟨P, L, fP, fL, inferInstance, inferInstance, inferInstance,
    fintypeCard_points_four (P := P) (L := L) (s := p) (t := p),
    fintypeCard_lines_four (P := P) (L := L) (s := p) (t := p)⟩

end BaseRealizations
end Configuration
end
