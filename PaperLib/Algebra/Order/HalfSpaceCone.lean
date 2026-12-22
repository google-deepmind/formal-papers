module

public import PaperLib.Algebra.Order.DimensionGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import TauCeti.FieldTheory.GaloisGroups.Cubic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Real Half-Space Dimension Cones and Planar Automorphism Rigidity

This module develops real half-space dimension cones `Order.halfSpaceCone` on `ℤⁿ`, their unique
normalized state space, the `GL_n(ℤ)` and planar `GL₂(ℤ)` / `PGL₂(ℤ)` classification of order
isomorphisms between irrational half-space cones (with an explicit `GL₂(ℤ)` vs `SL₂(ℤ)` separation
witness at `√3`), and automorphism rigidity (`Aut = {id}`) over non-quadratic irrational slopes
(witnessed at `∛2`).

## Main declarations
- `Matrix.GeneralLinearGroup.intPiAddEquiv`, `Matrix.GeneralLinearGroup.ofIntPiAddEquiv`,
  `Matrix.GeneralLinearGroup.equivIntPiAddEquiv`
- `Order.halfSpaceEval`, `Order.halfSpaceCone`, `Order.isDimensionGroup_withCone_halfSpaceCone`,
  `Order.halfSpaceState`, `Order.uniqueDimensionStateHalfSpaceCone`,
  `Order.stateSpace_halfSpaceCone_eq_singleton`
- `Order.maps_halfSpaceCone_intPiAddEquiv_iff`,
  `Order.nonempty_orderAddMonoidIso_halfSpaceCone_iff`,
  `Order.nonempty_orderAddMonoidIso_planar_iff_gl2`,
  `Order.nonempty_orderAddMonoidIso_planar_iff_pgl2`, `Order.sqrtThreeOrderAddMonoidIso`,
  `Order.not_exists_sl2_sqrt_three_eq_two_sub_sqrt_three`
- `Order.IsQuadraticReal`, `Order.irrational_cbrt_two`, `Order.not_isQuadraticReal_cbrt_two`,
  `Order.uniqueOrderAddMonoidIsoPlanarOfNotIsQuadraticReal`,
  `Order.planar_preserve_or_reverse_eq_one_or_neg_one`
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup
/-- Canonical additive automorphism of `Fin n → ℤ` induced by `A ∈ GL (Fin n) ℤ`. -/
def intPiAddEquiv {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) : (Fin n → ℤ) ≃+ (Fin n → ℤ) :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin A)).toAddEquiv

/-- Definitional formula for `Matrix.GeneralLinearGroup.intPiAddEquiv`. -/
theorem intPiAddEquiv_def {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    A.intPiAddEquiv = (LinearMap.GeneralLinearGroup.toLinearEquiv
      (Matrix.GeneralLinearGroup.toLin A)).toAddEquiv := rfl

/-- Evaluation of `Matrix.GeneralLinearGroup.intPiAddEquiv` via matrix-vector multiplication. -/
@[simp, grind =] theorem intPiAddEquiv_apply {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : Fin n → ℤ) : A.intPiAddEquiv x = A.val.mulVec x := rfl

/-- Evaluation of the inverse of `Matrix.GeneralLinearGroup.intPiAddEquiv`. -/
@[simp, grind =] theorem intPiAddEquiv_symm_apply {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : Fin n → ℤ) : A.intPiAddEquiv.symm x = (A⁻¹).val.mulVec x := rfl

/-- The identity matrix induces the identity additive equivalence on `Fin n → ℤ`. -/
@[simp] theorem intPiAddEquiv_one (n : ℕ) :
    (1 : Matrix.GeneralLinearGroup (Fin n) ℤ).intPiAddEquiv = AddEquiv.refl (Fin n → ℤ) := by
  ext x i; simp

/-- Multiplicativity of `Matrix.GeneralLinearGroup.intPiAddEquiv`. -/
@[simp] theorem intPiAddEquiv_mul {n : ℕ} (A B : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (A * B).intPiAddEquiv = B.intPiAddEquiv.trans A.intPiAddEquiv := by
  ext x i; simp [Matrix.mulVec_mulVec]

/-- Inverse sending `e : (Fin n → ℤ) ≃+ (Fin n → ℤ)` to its matrix in `GL (Fin n) ℤ`. -/
def ofIntPiAddEquiv {n : ℕ} (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) :
    Matrix.GeneralLinearGroup (Fin n) ℤ :=
  Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toIntLinearEquiv)

/-- Definitional formula for `Matrix.GeneralLinearGroup.ofIntPiAddEquiv`. -/
theorem ofIntPiAddEquiv_def {n : ℕ} (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) :
    ofIntPiAddEquiv e = Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toIntLinearEquiv) := rfl

/-- Round-trip cancellation `(ofIntPiAddEquiv e).intPiAddEquiv = e`. -/
@[simp] theorem intPiAddEquiv_ofIntPiAddEquiv {n : ℕ} (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) :
    (ofIntPiAddEquiv e).intPiAddEquiv = e := by ext x i; simp [intPiAddEquiv, ofIntPiAddEquiv]

/-- Round-trip cancellation `ofIntPiAddEquiv A.intPiAddEquiv = A`. -/
@[simp] theorem ofIntPiAddEquiv_intPiAddEquiv {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    ofIntPiAddEquiv A.intPiAddEquiv = A := by
  have hinj : Function.Injective (@intPiAddEquiv n) := fun B C h ↦ by
    apply Units.ext; ext i j
    have hij := congrFun (DFunLike.congr_fun h (Pi.single j 1)) i
    simpa [intPiAddEquiv_apply] using hij
  exact hinj (intPiAddEquiv_ofIntPiAddEquiv A.intPiAddEquiv)

/-- Canonical bijection between `GL (Fin n) ℤ` and `(Fin n → ℤ) ≃+ (Fin n → ℤ)`. -/
def equivIntPiAddEquiv (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) ℤ ≃ ((Fin n → ℤ) ≃+ (Fin n → ℤ)) :=
  ⟨intPiAddEquiv, ofIntPiAddEquiv, ofIntPiAddEquiv_intPiAddEquiv, intPiAddEquiv_ofIntPiAddEquiv⟩

/-- Evaluation formula for `Matrix.GeneralLinearGroup.equivIntPiAddEquiv`. -/
@[simp] theorem equivIntPiAddEquiv_apply {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    equivIntPiAddEquiv n A = A.intPiAddEquiv := rfl

/-- Evaluation formula for the inverse of `Matrix.GeneralLinearGroup.equivIntPiAddEquiv`. -/
@[simp] theorem equivIntPiAddEquiv_symm_apply {n : ℕ} (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) :
    (equivIntPiAddEquiv n).symm e = ofIntPiAddEquiv e := rfl
end Matrix.GeneralLinearGroup

namespace Order
section HalfSpaceCones
/-- Additive pairing functional `x ↦ ∑ i, (x i : ℝ) * v i` on `Fin n → ℤ`. -/
def halfSpaceEval {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℤ) →+ ℝ :=
  ⟨⟨fun x ↦ ∑ i, (x i : ℝ) * v i, by simp⟩, fun _ _ ↦ by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]⟩

/-- Evaluates `Order.halfSpaceEval v` at `x` as the real pairing `∑ i, (x i : ℝ) * v i`. -/
@[simp, grind =] theorem halfSpaceEval_apply {n : ℕ} (v : Fin n → ℝ) (x : Fin n → ℤ) :
    halfSpaceEval v x = ∑ i, (x i : ℝ) * v i := rfl

/-- Evaluation of `Order.halfSpaceEval v` on a coordinate basis vector `Pi.single i k`. -/
theorem halfSpaceEval_single {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (k : ℤ) :
    halfSpaceEval v (Pi.single i k) = (k : ℝ) * v i := by
  rw [halfSpaceEval_apply, Finset.sum_eq_single i]; · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- The real half-space cone `C⁺(v) = {0} ∪ {x ∈ ℤⁿ | ⟨x, v⟩ > 0}` on `Fin n → ℤ`. -/
def halfSpaceCone {n : ℕ} (v : Fin n → ℝ) : AddSubmonoid (Fin n → ℤ) where
  carrier := {x | x = 0 ∨ 0 < halfSpaceEval v x}; zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ha'; · simpa using hb
    rcases hb with rfl | hb'; · simpa using Or.inr ha'
    exact Or.inr (by rw [map_add]; exact add_pos ha' hb')

/-- Definitional carrier formula for `Order.halfSpaceCone`. -/
theorem halfSpaceCone_def {n : ℕ} (v : Fin n → ℝ) :
    (halfSpaceCone v : Set (Fin n → ℤ)) = {x | x = 0 ∨ 0 < halfSpaceEval v x} := rfl

/-- Membership characterization of `Order.halfSpaceCone`. -/
@[simp, grind =] theorem mem_halfSpaceCone_iff {n : ℕ} {v : Fin n → ℝ} {x : Fin n → ℤ} :
    x ∈ halfSpaceCone v ↔ x = 0 ∨ 0 < halfSpaceEval v x := Iff.rfl

/-- Every real half-space cone `Order.halfSpaceCone v` is pointed. -/
theorem isPointed_halfSpaceCone {n : ℕ} (v : Fin n → ℝ) : (halfSpaceCone v).IsPointed := by
  intro x hx hnx; rcases hx with rfl | hx'; · rfl
  rcases hnx with h0 | hnx'; · exact neg_eq_zero.mp h0
  rw [map_neg] at hnx'; linarith

/-- Registered `Fact` instance for `Order.isPointed_halfSpaceCone`. -/
instance instFactIsPointedHalfSpaceCone {n : ℕ} (v : Fin n → ℝ) :
    Fact (halfSpaceCone v).IsPointed := ⟨isPointed_halfSpaceCone v⟩

/-- Every real half-space cone induces an unperforated partial order on `Fin n → ℤ`. -/
theorem isUnperforated_withCone_halfSpaceCone {n : ℕ} (v : Fin n → ℝ) :
    IsUnperforated (WithCone (halfSpaceCone v)) := by
  rw [WithCone.isUnperforated_iff_nsmulSaturated, AddSubmonoid.nsmulSaturated_iff_nsmul]
  intro m x hmx; rcases eq_or_ne m 0 with rfl | hm; · exact Or.inl rfl
  right; rcases mem_halfSpaceCone_iff.mp hmx with h0 | hpos
  · exact Or.inl (funext fun i ↦ (mul_eq_zero.mp
      (by simpa [nsmul_eq_mul] using congrFun h0 i : (m : ℤ) * x i = 0)).resolve_left (by omega))
  · rw [map_nsmul, nsmul_eq_mul] at hpos
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm); exact Or.inr (by nlinarith)

private lemma exists_ne_zero_halfSpaceEval_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∃ u : Fin n → ℤ, u ≠ 0 ∧ 0 < halfSpaceEval v u := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  refine ⟨if 0 < v i₀ then Pi.single i₀ 1 else Pi.single i₀ (-1), by split_ifs <;> simp, ?_⟩
  split_ifs with hpos
  · rw [halfSpaceEval_single]; simpa using hpos
  · rw [halfSpaceEval_single, Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos]
    exact lt_of_le_of_ne (not_lt.mp hpos) hi₀

/-- When `v ≠ 0`, `WithCone (halfSpaceCone v)` is directed. -/
theorem isDirectedOrder_withCone_halfSpaceCone {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    IsDirectedOrder (WithCone (halfSpaceCone v)) := by
  rw [WithCone.isDirectedOrder_iff]; intro x
  obtain ⟨e, _, he_pos⟩ := exists_ne_zero_halfSpaceEval_pos hv
  obtain ⟨m, hm⟩ := exists_nat_gt ((|halfSpaceEval v x| + 1) / halfSpaceEval v e)
  have hm_pos : 0 < (m : ℝ) := (div_pos (by positivity) he_pos).trans hm
  have hprod := (div_lt_iff₀ he_pos).mp hm; have hx_le := neg_abs_le (halfSpaceEval v x)
  exact ⟨x + m • e, Or.inr (by rw [map_add, map_nsmul, nsmul_eq_mul]; linarith),
    m • e, Or.inr (by rw [map_nsmul, nsmul_eq_mul]; exact mul_pos hm_pos he_pos), by abel⟩

/-- Every `u : Fin n → ℤ` with `0 < halfSpaceEval v u` is an order unit in
`WithCone (halfSpaceCone v)`. -/
theorem isOrderUnit_halfSpaceCone {n : ℕ} {v : Fin n → ℝ} {u : Fin n → ℤ}
    (hu : 0 < halfSpaceEval v u) : IsOrderUnit (WithCone.toCone (halfSpaceCone v) u) := by
  rw [WithCone.isOrderUnit_toCone_iff]; refine ⟨Or.inr hu, fun x ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (|halfSpaceEval v x| / halfSpaceEval v u)
  have h1 := (le_abs_self _).trans_lt ((div_lt_iff₀ hu).mp hm)
  have h2 := (neg_le_abs _).trans_lt ((div_lt_iff₀ hu).mp hm)
  exact ⟨m, Or.inr (by rw [map_sub, map_nsmul, nsmul_eq_mul]; linarith),
    Or.inr (by rw [map_add, map_nsmul, nsmul_eq_mul]; linarith)⟩

private lemma ne_zero_of_denseRange_halfSpaceEval {n : ℕ} {v : Fin n → ℝ}
    (hdense : DenseRange (halfSpaceEval v)) : v ≠ 0 := by
  rintro rfl; obtain ⟨_, ⟨⟨hpos, _⟩, ⟨_, hx⟩⟩⟩ :=
    hdense.inter_open_nonempty (Set.Ioo (0 : ℝ) 2) isOpen_Ioo ⟨1, by norm_num, by norm_num⟩
  simp at hx; linarith

/-- Whenever `halfSpaceEval v` has dense range in `ℝ`, `WithCone (halfSpaceCone v)` satisfies Riesz
interpolation. -/
theorem hasRieszInterpolation_withCone_halfSpaceCone {n : ℕ} {v : Fin n → ℝ}
    (hdense : DenseRange (halfSpaceEval v)) :
    HasRieszInterpolation (WithCone (halfSpaceCone v)) := by
  rw [WithCone.hasRieszInterpolation_iff_cone]; intro x₁ x₂ y₁ y₂ h11 h21 h12 h22
  rcases mem_halfSpaceCone_iff.mp h11 with h | h11_pos
  · obtain rfl := sub_eq_zero.mp h; exact ⟨y₁, Or.inl (sub_self _), h12, Or.inl (sub_self _), h21⟩
  rcases mem_halfSpaceCone_iff.mp h21 with h | h21_pos
  · obtain rfl := sub_eq_zero.mp h
    exact ⟨y₂, Or.inl (sub_self _), h22, Or.inr h11_pos, Or.inl (sub_self _)⟩
  rcases mem_halfSpaceCone_iff.mp h12 with h | h12_pos
  · obtain rfl := sub_eq_zero.mp h
    exact ⟨y₁, Or.inr h11_pos, Or.inl (sub_self _), Or.inl (sub_self _), h22⟩
  rcases mem_halfSpaceCone_iff.mp h22 with h | h22_pos
  · obtain rfl := sub_eq_zero.mp h
    exact ⟨y₂, Or.inr h21_pos, Or.inl (sub_self _), Or.inr h12_pos, Or.inl (sub_self _)⟩
  rw [map_sub, sub_pos] at h11_pos h21_pos h12_pos h22_pos
  let L := max (halfSpaceEval v x₁) (halfSpaceEval v x₂)
  let R := min (halfSpaceEval v y₁) (halfSpaceEval v y₂)
  have hlt : L < R := max_lt (lt_min h11_pos h21_pos) (lt_min h12_pos h22_pos)
  obtain ⟨_, ⟨⟨hr1, hr2⟩, ⟨z, rfl⟩⟩⟩ :=
    hdense.inter_open_nonempty (Set.Ioo L R) isOpen_Ioo ⟨(L + R) / 2, by linarith, by linarith⟩
  have hz1 := (le_max_left _ _).trans_lt hr1; have hz2 := (le_max_right _ _).trans_lt hr1
  have hy1 := hr2.trans_le (min_le_left _ _); have hy2 := hr2.trans_le (min_le_right _ _)
  refine ⟨z, Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_⟩ <;> (rw [map_sub]; linarith)

/-- Whenever `halfSpaceEval v` has dense range in `ℝ`, `WithCone (halfSpaceCone v)` is a dimension
group. -/
theorem isDimensionGroup_withCone_halfSpaceCone {n : ℕ} {v : Fin n → ℝ}
    (hdense : DenseRange (halfSpaceEval v)) : IsDimensionGroup (WithCone (halfSpaceCone v)) :=
  isDimensionGroup_iff.mpr ⟨inferInstance,
    isDirectedOrder_withCone_halfSpaceCone (ne_zero_of_denseRange_halfSpaceEval hdense),
    hasRieszInterpolation_withCone_halfSpaceCone hdense, isUnperforated_withCone_halfSpaceCone v⟩

/-- Canonical normalized state `x ↦ ⟨x, v⟩ / ⟨u, v⟩` on `WithCone (halfSpaceCone v)`. -/
noncomputable def halfSpaceState {n : ℕ} (v : Fin n → ℝ) {u : Fin n → ℤ}
    (hu : 0 < halfSpaceEval v u) : DimensionState (WithCone.toCone (halfSpaceCone v) u) :=
  ⟨⟨⟨⟨fun x ↦ halfSpaceEval v (WithCone.ofCone _ x) / halfSpaceEval v u, by simp⟩,
     fun _ _ ↦ by simp only [map_add, add_div]⟩, fun _ _ hxy ↦ by
       rcases mem_halfSpaceCone_iff.mp (WithCone.le_iff_sub_mem.mp hxy) with h0 | hpos
       · simp [sub_eq_zero.mp h0]
       · rw [map_sub, sub_pos] at hpos; exact div_le_div_of_nonneg_right hpos.le hu.le⟩,
   div_self hu.ne'⟩

/-- Evaluation formula for `Order.halfSpaceState`. -/
@[simp] theorem halfSpaceState_apply {n : ℕ} (v : Fin n → ℝ) {u : Fin n → ℤ}
    (hu : 0 < halfSpaceEval v u) (x : WithCone (halfSpaceCone v)) :
    (halfSpaceState v hu).val x =
      halfSpaceEval v (WithCone.ofCone (halfSpaceCone v) x) / halfSpaceEval v u := rfl

private lemma state_apply_toCone_le_of_eval {n : ℕ} {v : Fin n → ℝ} {u : Fin n → ℤ}
    (hu : 0 < halfSpaceEval v u) (s : DimensionState (WithCone.toCone (halfSpaceCone v) u))
    (y : Fin n → ℤ) :
    s.val (WithCone.toCone (halfSpaceCone v) y) ≤ halfSpaceEval v y / halfSpaceEval v u := by
  by_contra hgt; push Not at hgt; obtain ⟨q, hq_low, hq_high⟩ := exists_rat_btwn hgt
  have hden_pos : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have heval_pos : 0 < halfSpaceEval v (q.num • u - q.den • y) := by
    rw [map_sub, map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul]
    rw [div_lt_iff₀ hu, q.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hden_pos] at hq_low; linarith
  have hs_nn := s.map_nonneg (WithCone.nonneg_iff_mem.mpr (Or.inr heval_pos) :
    0 ≤ WithCone.toCone (halfSpaceCone v) (q.num • u - q.den • y))
  have hmap := map_sub (s.val.toAddMonoidHom.comp (WithCone.toCone
      (halfSpaceCone v)).toAddMonoidHom)
    (q.num • u) (q.den • y)
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, map_zsmul, map_nsmul] at hmap
  change s.val (WithCone.toCone _ (q.num • u - q.den • y)) =
    q.num • s.val (WithCone.toCone _ u) - q.den • s.val (WithCone.toCone _ y) at hmap
  rw [hmap, s.apply_unit, zsmul_eq_mul, mul_one, nsmul_eq_mul] at hs_nn
  rw [q.cast_def, div_lt_iff₀ hden_pos] at hq_high; linarith

/-- For every `v : Fin n → ℝ` and `u : Fin n → ℤ` with `0 < halfSpaceEval v u`,
`halfSpaceState v hu` is the unique normalized state on `WithCone (halfSpaceCone v)`. -/
@[instance_reducible]
noncomputable def uniqueDimensionStateHalfSpaceCone {n : ℕ} (v : Fin n → ℝ) {u : Fin n → ℤ}
    (hu : 0 < halfSpaceEval v u) :
    Unique (DimensionState (WithCone.toCone (halfSpaceCone v) u)) where
  default := halfSpaceState v hu
  uniq s := DimensionState.ext fun x ↦ by
    set y := WithCone.ofCone (halfSpaceCone v) x
    rw [(WithCone.toCone_ofCone _ x).symm, halfSpaceState_apply, WithCone.ofCone_toCone]
    refine le_antisymm (state_apply_toCone_le_of_eval hu s y) ?_
    have hneg := state_apply_toCone_le_of_eval hu s (-y)
    have hm : s.val (WithCone.toCone (halfSpaceCone v) (-y)) =
        -s.val (WithCone.toCone (halfSpaceCone v) y) :=
      map_neg (s.val.toAddMonoidHom.comp (WithCone.toCone (halfSpaceCone v)).toAddMonoidHom) y
    rw [hm, map_neg, neg_div] at hneg; linarith

/-- For every `v : Fin n → ℝ` and `u : Fin n → ℤ` with `0 < halfSpaceEval v u`, `Order.stateSpace`
on `WithCone (halfSpaceCone v)` is the singleton `{⇑(halfSpaceState v hu).1}`. -/
theorem stateSpace_halfSpaceCone_eq_singleton {n : ℕ} (v : Fin n → ℝ) {u : Fin n → ℤ}
    (hu : 0 < halfSpaceEval v u) :
    stateSpace (WithCone.toCone (halfSpaceCone v) u) = {⇑(halfSpaceState v hu).val} := by
  ext f; simp only [mem_stateSpace_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨s, hsu, hsf⟩ ↦ hsf ▸ congrArg (fun t : DimensionState _ ↦ (t.val : _ → ℝ))
    ((uniqueDimensionStateHalfSpaceCone v hu).uniq ⟨s, hsu⟩),
    fun hf ↦ ⟨(halfSpaceState v hu).val, (halfSpaceState v hu).property, hf.symm⟩⟩

private lemma halfSpaceEval_intPiAddEquiv {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (v : Fin n → ℝ) (x : Fin n → ℤ) :
    halfSpaceEval v (A.intPiAddEquiv x) =
      halfSpaceEval ((A.val.transpose.map Int.cast).mulVec v) x := by
  simp only [halfSpaceEval_apply, Matrix.GeneralLinearGroup.intPiAddEquiv_apply, Matrix.mulVec,
    dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum,
    Matrix.transpose_apply, Matrix.map_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma halfSpaceCone_eq_iff_exists_pos_smul {n : ℕ} {v₁ w : Fin n → ℝ} (hv₁ : v₁ ≠ 0) :
    halfSpaceCone w = halfSpaceCone v₁ ↔ ∃ c : ℝ, 0 < c ∧ w = c • v₁ := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc, hcw⟩ ↦ ?_⟩
  · obtain ⟨u, hu_ne, hu₁⟩ := exists_ne_zero_halfSpaceEval_pos hv₁
    have hu_w : 0 < halfSpaceEval w u :=
      (mem_halfSpaceCone_iff.mp (heq ▸ Or.inr hu₁)).resolve_left hu_ne
    let e : WithCone (halfSpaceCone v₁) ≃+o WithCone (halfSpaceCone w) :=
      WithCone.orderAddMonoidIsoMk (AddEquiv.refl _) fun g ↦ by
        change g ∈ halfSpaceCone w ↔ g ∈ halfSpaceCone v₁; rw [heq]
    let f : WithCone (halfSpaceCone v₁) →+o WithCone (halfSpaceCone w) :=
      OrderAddMonoidHom.ofClass e
    have he_to : ∀ z : Fin n → ℤ,
        f (WithCone.toCone (halfSpaceCone v₁) z) = WithCone.toCone (halfSpaceCone w) z :=
      fun z ↦ WithCone.orderAddMonoidIsoMk_toCone (AddEquiv.refl _) _ z
    let s_w := (halfSpaceState w hu_w).comp f (he_to u)
    have hs_eq : s_w = halfSpaceState v₁ hu₁ := (uniqueDimensionStateHalfSpaceCone v₁ hu₁).uniq s_w
    refine ⟨halfSpaceEval w u / halfSpaceEval v₁ u, div_pos hu_w hu₁, funext fun i ↦ ?_⟩
    have hi : s_w.val (WithCone.toCone (halfSpaceCone v₁) (Pi.single i 1)) =
        (halfSpaceState v₁ hu₁).val (WithCone.toCone (halfSpaceCone v₁) (Pi.single i 1)) :=
      congrArg (fun t : DimensionState _ ↦ t.val _) hs_eq
    change (halfSpaceState w hu_w).val (f (WithCone.toCone (halfSpaceCone v₁) (Pi.single i 1))) = _
      at hi
    rw [he_to, halfSpaceState_apply, halfSpaceState_apply, WithCone.ofCone_toCone,
      WithCone.ofCone_toCone, halfSpaceEval_single, halfSpaceEval_single, Int.cast_one,
      one_mul, one_mul] at hi
    rw [Pi.smul_apply, smul_eq_mul]
    have h := (div_eq_div_iff hu_w.ne' hu₁.ne').mp hi
    have hne₁ : halfSpaceEval v₁ u ≠ 0 := hu₁.ne'; field_simp [hne₁]; linarith
  · subst hcw; ext x
    simp only [mem_halfSpaceCone_iff, halfSpaceEval_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (∑ i : Fin n, (x i : ℝ) * (c * v₁ i)) = c * ∑ i, (x i : ℝ) * v₁ i from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, mul_pos_iff_of_pos_left hc]

/-- Sharp `GL_n(ℤ)` criterion (`v₁ ≠ 0`): `A ∈ GL (Fin n) ℤ` maps `C⁺(v₁)` onto `C⁺(v₂)` iff
`Aᵀ v₂ = c • v₁` for some `c > 0`. -/
theorem maps_halfSpaceCone_intPiAddEquiv_iff {n : ℕ} {v₁ v₂ : Fin n → ℝ} (hv₁ : v₁ ≠ 0)
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (∀ x : Fin n → ℤ, A.intPiAddEquiv x ∈ halfSpaceCone v₂ ↔ x ∈ halfSpaceCone v₁) ↔
      ∃ c : ℝ, 0 < c ∧ (A.val.transpose.map Int.cast).mulVec v₂ = c • v₁ := by
  rw [← halfSpaceCone_eq_iff_exists_pos_smul hv₁, AddSubmonoid.ext_iff]
  exact forall_congr' fun x ↦ by simp only [mem_halfSpaceCone_iff, halfSpaceEval_intPiAddEquiv,
    map_eq_zero_iff A.intPiAddEquiv A.intPiAddEquiv.injective]

/-- Full `GL_n(ℤ)` order-isomorphism classification of real half-space cones (`v₁ ≠ 0`). -/
theorem nonempty_orderAddMonoidIso_halfSpaceCone_iff {n : ℕ} {v₁ v₂ : Fin n → ℝ} (hv₁ : v₁ ≠ 0) :
    Nonempty (WithCone (halfSpaceCone v₁) ≃+o WithCone (halfSpaceCone v₂)) ↔
      ∃ (A : Matrix.GeneralLinearGroup (Fin n) ℤ) (c : ℝ),
        0 < c ∧ (A.val.transpose.map Int.cast).mulVec v₂ = c • v₁ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨A, c, hc, hEq⟩ ↦ ⟨WithCone.orderAddMonoidIsoMk A.intPiAddEquiv
    ((maps_halfSpaceCone_intPiAddEquiv_iff hv₁ A).mpr ⟨c, hc, hEq⟩)⟩⟩
  let A := Matrix.GeneralLinearGroup.ofIntPiAddEquiv
    ((WithCone.toCone (halfSpaceCone v₁)).trans
      (e.toAddEquiv.trans (WithCone.ofCone (halfSpaceCone v₂))))
  obtain ⟨c, hc, hEq⟩ := (maps_halfSpaceCone_intPiAddEquiv_iff hv₁ A).mp fun x ↦ by
    rw [Matrix.GeneralLinearGroup.intPiAddEquiv_ofIntPiAddEquiv]
    change WithCone.ofCone (halfSpaceCone v₂) (e (WithCone.toCone (halfSpaceCone v₁) x)) ∈ _ ↔ _
    rw [← WithCone.nonneg_iff_mem, ← map_zero e, map_le_map_iff e, WithCone.nonneg_iff_mem,
      WithCone.ofCone_toCone]
  exact ⟨A, c, hc, hEq⟩

/-- For irrational `θ : ℝ`, the planar pairing `(x₀, x₁) ↦ x₀ + x₁ θ` has dense range in `ℝ`. -/
theorem denseRange_halfSpaceEval_one_irrational {θ : ℝ} (hθ : Irrational θ) :
    DenseRange (halfSpaceEval ![1, θ]) := by
  change Dense ((halfSpaceEval ![1, θ]).range : Set ℝ)
  rw [AddSubgroup.dense_iff_not_isAddCyclic]
  rintro ⟨⟨a, _⟩, hcyc⟩
  have hmem : ∀ r ∈ (halfSpaceEval ![1, θ]).range, ∃ k : ℤ, k • a = r := fun r hr ↦ by
    obtain ⟨k, hk⟩ := hcyc ⟨r, hr⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  obtain ⟨k, hk⟩ := hmem 1 ⟨![1, 0], by simp [halfSpaceEval_apply]⟩
  obtain ⟨m, hm⟩ := hmem θ ⟨![0, 1], by simp [halfSpaceEval_apply]⟩
  rw [zsmul_eq_mul] at hk hm
  exact hθ ⟨(m : ℚ) / (k : ℚ), by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, ← hm, eq_one_div_of_mul_eq_one_right hk]
    ring⟩

private lemma vec_one_ne_zero (θ : ℝ) : (![1, θ] : Fin 2 → ℝ) ≠ 0 :=
  fun h ↦ by have h0 := congrFun h 0; norm_num at h0

private lemma planar_inv_transpose_rel {θ θ' r : ℝ} (hr : 0 < r)
    (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hEq : (A.val.transpose.map Int.cast).mulVec ![1, θ'] = r • ![1, θ]) :
    let B : Matrix (Fin 2) (Fin 2) ℤ := (A⁻¹).val.transpose
    IsUnit (B 0 0 * B 1 1 - B 0 1 * B 1 0) ∧
      (1 : ℝ) = (B 0 0 : ℝ) * r + (B 0 1 : ℝ) * (r * θ) ∧
      θ' = (B 1 0 : ℝ) * r + (B 1 1 : ℝ) * (r * θ) ∧
      0 < (B 0 1 : ℝ) * θ + (B 0 0 : ℝ) := by
  intro B
  have hdet : IsUnit (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
    rw [← Matrix.det_fin_two B, Matrix.det_transpose]
    exact (Matrix.GeneralLinearGroup.det A⁻¹).isUnit
  have hvec : (![1, θ'] : Fin 2 → ℝ) = (B.map (Int.cast : ℤ → ℝ)).mulVec (r • ![1, θ]) := by
    rw [← hEq, Matrix.mulVec_mulVec,
      show B.map (Int.cast : ℤ → ℝ) * A.val.transpose.map Int.cast =
        (B * A.val.transpose).map Int.cast from (Matrix.map_mul (f := Int.castRingHom ℝ)).symm,
      ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec]
  have h0 := congrFun hvec 0; have h1 := congrFun hvec 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h0 h1
  change (1 : ℝ) = (B 0 0 : ℝ) * r + (B 0 1 : ℝ) * (r * θ) at h0
  change θ' = (B 1 0 : ℝ) * r + (B 1 1 : ℝ) * (r * θ) at h1
  have hpos : 0 < (B 0 1 : ℝ) * θ + (B 0 0 : ℝ) := by
    have hprod : r * ((B 0 1 : ℝ) * θ + (B 0 0 : ℝ)) = 1 := by linarith
    nlinarith
  exact ⟨hdet, h0, h1, hpos⟩

private def planarGLMatrix (a b c d ε : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then ε * a else -ε * b) else (if j = 0 then -ε * c else ε * d)

private def planarGLInvMatrix (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then d else b) else (if j = 0 then c else a)

private lemma planarGLMatrix_mul_inv {a b c d ε : ℤ} (hε : ε * (a * d - b * c) = 1) :
    planarGLMatrix a b c d ε * planarGLInvMatrix a b c d = 1 ∧
      planarGLInvMatrix a b c d * planarGLMatrix a b c d ε = 1 := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [planarGLMatrix, planarGLInvMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
      ne_eq, not_false_eq_true, Matrix.one_apply_eq, Matrix.one_apply_ne]
  · linear_combination hε
  · ring
  · ring
  · linear_combination hε
  · linear_combination hε
  · ring
  · ring
  · linear_combination hε

/-- Planar `GL₂(ℤ)` fractional linear criterion for `(ℤ², ≤_{C⁺(1, θ)}) ≃+o (ℤ², ≤_{C⁺(1, θ')})`. -/
theorem nonempty_orderAddMonoidIso_planar_iff_gl2 (θ θ' : ℝ) :
    Nonempty (WithCone (halfSpaceCone ![1, θ]) ≃+o WithCone (halfSpaceCone ![1, θ'])) ↔
      ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
        0 < (c : ℝ) * θ + (d : ℝ) ∧
        θ' = ((a : ℝ) * θ + (b : ℝ)) / ((c : ℝ) * θ + (d : ℝ)) := by
  rw [nonempty_orderAddMonoidIso_halfSpaceCone_iff (vec_one_ne_zero θ)]; refine ⟨?_, ?_⟩
  · rintro ⟨A, r, hr, hEq⟩; obtain ⟨hdet, h0, h1, hpos⟩ := planar_inv_transpose_rel hr A hEq
    set B : Matrix (Fin 2) (Fin 2) ℤ := (A⁻¹).val.transpose
    refine ⟨B 1 1, B 1 0, B 0 1, B 0 0,
      (Int.isUnit_iff.mp hdet).imp (fun h ↦ by linarith) (fun h ↦ by linarith), hpos, ?_⟩
    rw [h1, eq_one_div_of_mul_eq_one_left (by linarith : ((B 0 1 : ℝ) * θ + B 0 0) * r = 1)]
    have hden : (B 0 1 : ℝ) * θ + (B 0 0 : ℝ) ≠ 0 := hpos.ne'; field_simp [hden]; ring
  · rintro ⟨a, b, c, d, hdet_pm, hpos, rfl⟩
    set ε : ℤ := a * d - b * c with hε_def
    have hε_ad : ε * (a * d - b * c) = 1 := by
      rw [← hε_def]; rcases hdet_pm with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hε_real : (ε : ℝ) * ((a : ℝ) * d - (b : ℝ) * c) = 1 := by exact_mod_cast hε_ad
    let A : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
      ⟨planarGLMatrix a b c d ε, planarGLInvMatrix a b c d,
        (planarGLMatrix_mul_inv hε_ad).1, (planarGLMatrix_mul_inv hε_ad).2⟩
    have hden : (c : ℝ) * θ + (d : ℝ) ≠ 0 := hpos.ne'
    refine ⟨A, 1 / ((c : ℝ) * θ + (d : ℝ)), one_div_pos.mpr hpos, ?_⟩
    have h1 := mul_div_cancel₀ ((a : ℝ) * θ + b) hden; have h2 := mul_one_div_cancel hden
    ext i; fin_cases i <;> apply mul_left_cancel₀ hden
    · simp only [A, planarGLMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.transpose_apply, Matrix.of_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
        mul_one, Int.cast_mul, Int.cast_neg]
      linear_combination -(c : ℝ) * (ε : ℝ) * h1 - h2 + hε_real
    · simp only [A, planarGLMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.transpose_apply, Matrix.of_apply, Fin.mk_one, Fin.isValue, ↓reduceIte,
        one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
        smul_eq_mul, mul_one, Int.cast_mul, Int.cast_neg]
      linear_combination (d : ℝ) * (ε : ℝ) * h1 - θ * h2 + θ * hε_real

private lemma lin_irrational_ne_zero {θ : ℝ} (hθ : Irrational θ) {c d : ℤ}
    (hcd : c ≠ 0 ∨ d ≠ 0) : (c : ℝ) * θ + (d : ℝ) ≠ 0 := fun h0 ↦ by
  rcases eq_or_ne c 0 with rfl | hc0
  · exact hcd.elim (fun h ↦ h rfl) (fun h ↦ h (by simpa using h0))
  · have hc_r : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
    exact hθ ⟨(-d : ℚ) / (c : ℚ), by
      rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast]
      field_simp [hc_r]; linarith⟩

/-- Unoriented `PGL₂(ℤ)` fractional linear classification for irrational `θ`. -/
theorem nonempty_orderAddMonoidIso_planar_iff_pgl2 {θ : ℝ} (hθ : Irrational θ) (θ' : ℝ) :
    Nonempty (WithCone (halfSpaceCone ![1, θ]) ≃+o WithCone (halfSpaceCone ![1, θ'])) ↔
      ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
        θ' = ((a : ℝ) * θ + (b : ℝ)) / ((c : ℝ) * θ + (d : ℝ)) := by
  rw [nonempty_orderAddMonoidIso_planar_iff_gl2]
  refine ⟨fun ⟨a, b, c, d, hdet, _, hθ'⟩ ↦ ⟨a, b, c, d, hdet, hθ'⟩,
    fun ⟨a, b, c, d, hdet, hθ'⟩ ↦ ?_⟩
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩; simp at hdet
  rcases lt_or_gt_of_ne (lin_irrational_ne_zero hθ hcd) with hneg | hpos
  · refine ⟨-a, -b, -c, -d, hdet.imp (fun h' ↦ by linear_combination h')
      (fun h' ↦ by linear_combination h'), by push_cast; linarith, ?_⟩
    rw [hθ']; push_cast; rw [show -(a : ℝ) * θ + -b = -((a : ℝ) * θ + b) by ring,
      show -(c : ℝ) * θ + -d = -((c : ℝ) * θ + d) by ring, neg_div_neg_eq]
  · exact ⟨a, b, c, d, hdet, hpos, hθ'⟩

/-- Determinant-`-1` order isomorphism `(ℤ², ≤_{C⁺(1, √3)}) ≃+o (ℤ², ≤_{C⁺(1, 2 - √3)})`. -/
noncomputable def sqrtThreeOrderAddMonoidIso :
    WithCone (halfSpaceCone ![1, Real.sqrt 3]) ≃+o
      WithCone (halfSpaceCone ![1, 2 - Real.sqrt 3]) :=
  WithCone.orderAddMonoidIsoMk
    { toFun := fun x ↦ ![x 0 + 2 * x 1, -x 1], invFun := fun x ↦ ![x 0 + 2 * x 1, -x 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> omega }
    fun x ↦ by
      have hzero : (![x 0 + 2 * x 1, -x 1] : Fin 2 → ℤ) = 0 ↔ x = 0 :=
        ⟨fun h ↦ by
          have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1
          ext i; fin_cases i <;> simp <;> omega, fun h ↦ by simp [h]⟩
      have heval : halfSpaceEval ![1, 2 - Real.sqrt 3] ![x 0 + 2 * x 1, -x 1] =
          halfSpaceEval ![1, Real.sqrt 3] x := by
        simp only [halfSpaceEval_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]; push_cast; ring
      dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [mem_halfSpaceCone_iff, mem_halfSpaceCone_iff, hzero, heval]

/-- Explicit action of `Order.sqrtThreeOrderAddMonoidIso` on coordinates in `Fin 2 → ℤ`. -/
@[simp] theorem ofCone_sqrtThreeOrderAddMonoidIso_toCone (x : Fin 2 → ℤ) :
    WithCone.ofCone (halfSpaceCone ![1, 2 - Real.sqrt 3])
      (sqrtThreeOrderAddMonoidIso (WithCone.toCone (halfSpaceCone ![1, Real.sqrt 3]) x)) =
      ![x 0 + 2 * x 1, -x 1] := rfl

/-- Necessity of determinant `-1` at `θ = √3, θ' = 2 - √3`: no `SL₂(ℤ)` transformation maps `√3`
to `2 - √3`. -/
theorem not_exists_sl2_sqrt_three_eq_two_sub_sqrt_three :
    ¬ ∃ a b c d : ℤ, a * d - b * c = 1 ∧
      ((a : ℝ) * Real.sqrt 3 + (b : ℝ)) / ((c : ℝ) * Real.sqrt 3 + (d : ℝ)) = 2 - Real.sqrt 3 := by
  have hirr : Irrational (Real.sqrt 3) := by simpa using (by decide : Nat.Prime 3).irrational_sqrt
  rintro ⟨a, b, c, d, hdet, hEq⟩
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩; simp at hdet
  have hmul := (div_eq_iff (lin_irrational_ne_zero hirr hcd)).mp hEq
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlin : Real.sqrt 3 * ((a - (2 * c - d) : ℤ) : ℝ) = ((2 * d - 3 * c - b : ℤ) : ℝ) := by
    push_cast; linear_combination hmul - (c : ℝ) * hsq
  have ha_eq : a = 2 * c - d := by
    by_contra hne
    have hsub : ((a - (2 * c - d) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    exact hirr ⟨((2 * d - 3 * c - b : ℤ) : ℚ) / ((a - (2 * c - d) : ℤ) : ℚ), by
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
      exact (eq_div_of_mul_eq hsub hlin).symm⟩
  have hb_eq : b = 2 * d - 3 * c := by
    have h0 : 2 * d - 3 * c - b = 0 := Int.cast_eq_zero.mp (by rw [← hlin, ha_eq]; simp); omega
  have hquad : 3 * (c * c) - d * d = 1 := by linear_combination hdet - d * ha_eq + c * hb_eq
  have hd_mod : (d * d) % 3 = 0 ∨ (d * d) % 3 = 1 := by
    rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with h | h | h <;>
      [left; right; right] <;> (rw [Int.mul_emod, h]; decide)
  omega

/-- Predicate expressing that `θ : ℝ` satisfies a nontrivial quadratic equation over `ℤ`. -/
def IsQuadraticReal (θ : ℝ) : Prop :=
  ∃ A B C : ℤ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ (A : ℝ) * θ ^ 2 + (B : ℝ) * θ + (C : ℝ) = 0

/-- Definitional formula for `Order.IsQuadraticReal`. -/
theorem isQuadraticReal_def (θ : ℝ) :
    IsQuadraticReal θ =
      (∃ A B C : ℤ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ (A : ℝ) * θ ^ 2 + (B : ℝ) * θ + (C : ℝ) = 0) := rfl

/-- Characterization of `Order.IsQuadraticReal`. -/
@[simp, grind =] theorem isQuadraticReal_iff {θ : ℝ} :
    IsQuadraticReal θ ↔
      ∃ A B C : ℤ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ (A : ℝ) * θ ^ 2 + (B : ℝ) * θ + (C : ℝ) = 0 :=
  Iff.rfl

/-- Positive non-vacuity witness: `√3` satisfies `IsQuadraticReal`. -/
theorem isQuadraticReal_sqrt_three : IsQuadraticReal (Real.sqrt 3) :=
  ⟨1, 0, -3, Or.inl one_ne_zero, by
    push_cast; have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); linarith⟩

/-- Negative witness: `2^(1/3)` satisfies no nontrivial quadratic equation over `ℤ`. -/
theorem not_isQuadraticReal_cbrt_two : ¬ IsQuadraticReal ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  rintro ⟨A, B, C, hne, hpoly⟩; set α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hα3 : α ^ 3 = 2 := by
    dsimp [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  let p : Polynomial ℚ := Polynomial.C (A : ℚ) * Polynomial.X ^ 2 +
    Polynomial.C (B : ℚ) * Polynomial.X + Polynomial.C (C : ℚ)
  let q : Polynomial ℚ := Polynomial.X ^ 3 - 2
  have hp_ne : p ≠ 0 := fun hp0 ↦ by
    have h0 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) hp0
    have h1 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 1) hp0
    have h2 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) hp0
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h0 h1 h2
    norm_num at h0 h1 h2; tauto
  have hdvd : ¬ q ∣ p := fun hqp ↦ not_le_of_gt
    (lt_of_le_of_lt (by dsimp [p]; compute_degree! : p.degree ≤ 2)
      (by decide : (2 : WithBot ℕ) < 3))
    ((by dsimp [q]; compute_degree! : q.degree = 3) ▸ Polynomial.degree_le_of_dvd hqp hp_ne)
  obtain ⟨u, v, huv⟩ := TauCeti.irreducible_X_pow_three_sub_two.coprime_iff_not_dvd.mpr hdvd
  have h1 := congrArg (Polynomial.aeval α) huv
  rw [map_add, map_mul, map_mul, show Polynomial.aeval α (Polynomial.X ^ 3 - 2 : Polynomial ℚ) = 0
    by simp [map_ofNat, hα3], show Polynomial.aeval α p = 0 by simpa [p] using hpoly, map_one] at h1
  norm_num at h1

/-- `2^(1/3)` is irrational. -/
theorem irrational_cbrt_two : Irrational ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  rintro ⟨q, hq⟩; apply not_isQuadraticReal_cbrt_two
  refine ⟨0, q.den, -q.num, Or.inr (Or.inl (Int.natCast_ne_zero.mpr q.den_ne_zero)), ?_⟩
  rw [← hq, q.cast_def]; push_cast
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero; field_simp [hden]; ring

/-- Planar automorphism rigidity: when `¬ IsQuadraticReal θ`, the only order automorphism of
`WithCone (halfSpaceCone ![1, θ])` is `OrderAddMonoidIso.refl`. -/
@[instance_reducible]
def uniqueOrderAddMonoidIsoPlanarOfNotIsQuadraticReal {θ : ℝ} (hθ : ¬ IsQuadraticReal θ) :
    Unique (WithCone (halfSpaceCone ![1, θ]) ≃+o WithCone (halfSpaceCone ![1, θ])) where
  default := OrderAddMonoidIso.refl _
  uniq e := by
    let e₀ : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) := (WithCone.toCone (halfSpaceCone ![1, θ])).trans
      (e.toAddEquiv.trans (WithCone.ofCone (halfSpaceCone ![1, θ])))
    let A : Matrix.GeneralLinearGroup (Fin 2) ℤ := Matrix.GeneralLinearGroup.ofIntPiAddEquiv e₀
    obtain ⟨r, hr, hEq⟩ := (maps_halfSpaceCone_intPiAddEquiv_iff (vec_one_ne_zero θ) A).mp
      fun x ↦ by
        rw [Matrix.GeneralLinearGroup.intPiAddEquiv_ofIntPiAddEquiv]
        change WithCone.ofCone _ (e (WithCone.toCone _ x)) ∈ halfSpaceCone ![1, θ] ↔ _
        rw [← WithCone.nonneg_iff_mem, ← map_zero e, map_le_map_iff e, WithCone.nonneg_iff_mem,
          WithCone.ofCone_toCone]
    set B : Matrix (Fin 2) (Fin 2) ℤ := (A⁻¹).val.transpose
    obtain ⟨hdet, h0, h1, hpos⟩ : IsUnit (B 0 0 * B 1 1 - B 0 1 * B 1 0) ∧
        (1 : ℝ) = (B 0 0 : ℝ) * r + (B 0 1 : ℝ) * (r * θ) ∧
        θ = (B 1 0 : ℝ) * r + (B 1 1 : ℝ) * (r * θ) ∧
        0 < (B 0 1 : ℝ) * θ + (B 0 0 : ℝ) := planar_inv_transpose_rel hr A hEq
    have hquad : (B 0 1 : ℝ) * θ ^ 2 + ((B 0 0 - B 1 1 : ℤ) : ℝ) * θ + ((-B 1 0 : ℤ) : ℝ) = 0 := by
      push_cast; exact (mul_eq_zero.mp (by linear_combination -θ * h0 + h1 :
        r * ((B 0 1 : ℝ) * θ ^ 2 + (B 0 0 - B 1 1) * θ - B 1 0) = 0)).resolve_left hr.ne'
    have hall : B 0 1 = 0 ∧ B 0 0 - B 1 1 = 0 ∧ -B 1 0 = 0 := by
      by_contra hnot; exact hθ ⟨B 0 1, B 0 0 - B 1 1, -B 1 0, by omega, hquad⟩
    have hc0 : B 0 1 = 0 := hall.1; have ha : B 1 1 = B 0 0 := by omega
    have hb0 : B 1 0 = 0 := by omega
    rw [hc0, Int.cast_zero, zero_mul, zero_add] at hpos
    have hd_pos : 0 < B 0 0 := Int.cast_pos.mp hpos
    have hdu := Int.isUnit_iff.mp hdet; rw [hc0, zero_mul, sub_zero, ha] at hdu
    have hd1 : B 0 0 = 1 := by rcases hdu with h | h <;> nlinarith
    have hB1 : B = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hd1, hc0, hb0, ha]
    have hA1 : A = 1 := inv_eq_one.mp (Units.ext (by
      rw [← Matrix.transpose_transpose (A⁻¹).val]; change B.transpose = 1; simp [hB1]))
    ext x; apply (WithCone.ofCone (halfSpaceCone ![1, θ])).injective
    have hx : WithCone.ofCone (halfSpaceCone ![1, θ]) (e x) =
        A.intPiAddEquiv (WithCone.ofCone (halfSpaceCone ![1, θ]) x) := by
      rw [Matrix.GeneralLinearGroup.intPiAddEquiv_ofIntPiAddEquiv]; simp [e₀]
    rw [hx, hA1]; simp

/-- When `¬ IsQuadraticReal θ`, any `A ∈ GL (Fin 2) ℤ` preserving or reversing `C⁺(1, θ)` equals
`1` or `-1`. -/
theorem planar_preserve_or_reverse_eq_one_or_neg_one {θ : ℝ} (hθ : ¬ IsQuadraticReal θ)
    (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hA : (∀ x : Fin 2 → ℤ, A.intPiAddEquiv x ∈ halfSpaceCone ![1, θ] ↔
            x ∈ halfSpaceCone ![1, θ]) ∨
          (∀ x : Fin 2 → ℤ, A.intPiAddEquiv x ∈ halfSpaceCone ![1, θ] ↔
            -x ∈ halfSpaceCone ![1, θ])) :
    A = 1 ∨ A = -1 := by
  have hpres : ∀ B : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      (∀ x, B.intPiAddEquiv x ∈ halfSpaceCone ![1, θ] ↔ x ∈ halfSpaceCone ![1, θ]) → B = 1 :=
    fun B hB ↦ by
      let eB := WithCone.orderAddMonoidIsoMk B.intPiAddEquiv hB
      have he : eB = OrderAddMonoidIso.refl _ :=
        (uniqueOrderAddMonoidIsoPlanarOfNotIsQuadraticReal hθ).uniq eB
      apply (Matrix.GeneralLinearGroup.equivIntPiAddEquiv 2).injective; ext x i
      have hx := congrArg (fun f : WithCone _ ≃+o WithCone _ ↦
        WithCone.ofCone (halfSpaceCone ![1, θ]) (f (WithCone.toCone _ x))) he
      simpa [eB] using congrFun hx i
  refine hA.imp (hpres A) fun hneg ↦ neg_eq_iff_eq_neg.mp (hpres (-A) fun x ↦ ?_)
  have heq : (-A).intPiAddEquiv x = A.intPiAddEquiv (-x) := by
    rw [map_neg, Matrix.GeneralLinearGroup.intPiAddEquiv_apply,
      Matrix.GeneralLinearGroup.intPiAddEquiv_apply, Units.val_neg, Matrix.neg_mulVec]
  rw [heq, hneg, neg_neg]
end HalfSpaceCones
end Order
