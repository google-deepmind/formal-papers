module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.RowProjections
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Minor Resolvents, Rank-1 Schur Removal, and Polynomial Moment Bounds

This module develops totalized principal-minor resolvents `bggMinRes A z S a b` for arbitrary
removed index sets `S : Finset (Fin N)`:

1. **Exact minor resolvent algebra**: equivalence invariance of matrix inversion, identifications
   for `S = ∅` and `S = {i}`, entrywise bound `‖G^{(S)}_{ab}‖ ≤ (Im z)⁻¹`, positivity of
   `Im G^{(S)}_{aa}`, and the rank-1 removal identities for `G^{(S)}_{ab} - G^{(S ∪ {c})}_{ab}`
   and `(G^{(S)}_{aa})⁻¹ - (G^{(S ∪ {c})}_{aa})⁻¹`.
2. **Row independence, continuity, and polynomial growth**: `bggMinRes (symMatrixOfUpper x) z S`
   is independent of `rowTouchSet S`, continuous, satisfies `BggPolyGrowth`, and its inverse
   diagonal `(G^{(S)}_{aa})⁻¹` admits the explicit quadratic bound
   `‖(G^{(S)}_{aa})⁻¹‖ ≤ (1 + ‖z‖ + N (Im z)⁻¹) (1 + ∑ e, |x e|^2)` along with a sub-Gaussian
   moment bound on `∫ (1 + ∑ e, |x e|^2)^r`.
3. **Fluctuation identity and inductive minor stability**: identifies
   `wignerQuadFluct (symMatrixOfUpper x) S z i = fluctProjSet ν {i} (fun w ↦ (G_{ii}(w))⁻¹) x`
   and proves uniform bounds `‖G^{(S)}_{ab}‖ ≤ 2 Φ` (`a ≠ b`) and `‖(G^{(S)}_{aa})⁻¹‖ ≤ 2 / c_m`
   for all `|S| ≤ K_max` under `8 (K_max + 1) Φ ≤ c_m`.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex

namespace ProbabilityTheory

@[expose] public section

/-! ### 1. Totalized minor resolvents and rank-1 Schur identities -/

section MinorResolventAlgebra

/-- Totalized principal-minor resolvent `G^{(S)}_{ab} = ((A^{(S)} - z I)⁻¹)_{ab}`, extended by `0`
whenever `a ∈ S` or `b ∈ S`. -/
noncomputable def bggMinRes {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (S : Finset (Fin N)) (a b : Fin N) : ℂ :=
  if ha : a ∉ S then
    if hb : b ∉ S then
      (((A.submatrix (↑) (↑) : Matrix {u : Fin N // u ∉ S} {u : Fin N // u ∉ S} ℂ) -
        z • 1)⁻¹) ⟨a, ha⟩ ⟨b, hb⟩
    else 0
  else 0

/-- Definitional expansion of `ProbabilityTheory.bggMinRes`. -/
theorem bggMinRes_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (S : Finset (Fin N)) (a b : Fin N) :
    bggMinRes A z S a b =
      if ha : a ∉ S then
        if hb : b ∉ S then
          (((A.submatrix (↑) (↑) : Matrix {u : Fin N // u ∉ S} {u : Fin N // u ∉ S} ℂ) -
            z • 1)⁻¹) ⟨a, ha⟩ ⟨b, hb⟩
        else 0
      else 0 := rfl

/-- `bggMinRes A z S a b = 0` when `a ∈ S`. -/
@[simp] theorem minorRes_of_mem_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    {S : Finset (Fin N)} {a : Fin N} (ha : a ∈ S) (b : Fin N) :
    bggMinRes A z S a b = 0 := by
  have hna : ¬a ∉ S := not_not.mpr ha
  simp only [bggMinRes_def, hna, ↓reduceDIte]

/-- `bggMinRes A z S a b = 0` when `b ∈ S`. -/
@[simp] theorem minorRes_of_mem_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    {S : Finset (Fin N)} (a : Fin N) {b : Fin N} (hb : b ∈ S) :
    bggMinRes A z S a b = 0 := by
  by_cases ha : a ∉ S
  · simp [bggMinRes_def, ha, hb]
  · simp [bggMinRes_def, ha]

/-- Evaluation of `bggMinRes A z S a b` when `a ∉ S` and `b ∉ S`. -/
theorem minorRes_of_not_mem {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    {S : Finset (Fin N)} {a b : Fin N} (ha : a ∉ S) (hb : b ∉ S) :
    bggMinRes A z S a b =
      (((A.submatrix (↑) (↑) : Matrix {u : Fin N // u ∉ S} {u : Fin N // u ∉ S} ℂ) -
        z • 1)⁻¹) ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp [bggMinRes_def, ha, hb]

private lemma inv_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℂ) (hu : IsUnit M.det) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [Fintype.sum_equiv e _ (fun b ↦ M (e i) b * M⁻¹ b (e j)) (fun _ ↦ rfl)]
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv M hu) (e i)) (e j)
  simpa only [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h1

/-- For `S = ∅`, `bggMinRes A z ∅ a b` coincides with the full resolvent `(A - z • 1)⁻¹ a b`. -/
theorem bgg_minRes_empty {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (a b : Fin N) :
    bggMinRes A z ∅ a b = (A - z • 1)⁻¹ a b := by
  have ha : a ∉ (∅ : Finset (Fin N)) := Finset.notMem_empty a
  have hb : b ∉ (∅ : Finset (Fin N)) := Finset.notMem_empty b
  rw [minorRes_of_not_mem ha hb]
  let e : {u : Fin N // u ∉ (∅ : Finset (Fin N))} ≃ Fin N :=
    ⟨Subtype.val, fun u ↦ ⟨u, Finset.notMem_empty u⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : (A.submatrix (↑) (↑) :
      Matrix {u : Fin N // u ∉ (∅ : Finset (Fin N))}
        {u : Fin N // u ∉ (∅ : Finset (Fin N))} ℂ) - z • 1 =
      (A - z • 1).submatrix e e := by
    ext u v
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      e, Equiv.coe_fn_mk, Subtype.ext_iff]
  have hu : IsUnit (A - z • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  rw [hsub, inv_submatrix_equiv e (A - z • 1) hu]
  rfl

/-- For `S = {i}`, `bggMinRes A z {i}` coincides with the leave-one-out minor resolvent. -/
theorem minorRes_singleton {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i : Fin N) (a b : {u : Fin N // u ≠ i}) :
    bggMinRes A z {i} a.val b.val =
      (((A.submatrix (↑) (↑) : Matrix {u : Fin N // u ≠ i} {u : Fin N // u ≠ i} ℂ) -
        z • 1)⁻¹) a b := by
  have ha : a.val ∉ ({i} : Finset (Fin N)) := by simpa using a.property
  have hb : b.val ∉ ({i} : Finset (Fin N)) := by simpa using b.property
  rw [minorRes_of_not_mem ha hb]
  let e : {u : Fin N // u ∉ ({i} : Finset (Fin N))} ≃ {u : Fin N // u ≠ i} :=
    ⟨fun u ↦ ⟨u.val, by simpa using u.property⟩, fun u ↦ ⟨u.val, by simpa using u.property⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let M : Matrix {u : Fin N // u ≠ i} {u : Fin N // u ≠ i} ℂ :=
    (A.submatrix (↑) (↑) : Matrix {u : Fin N // u ≠ i} {u : Fin N // u ≠ i} ℂ) - z • 1
  have hsub : (A.submatrix (↑) (↑) :
      Matrix {u : Fin N // u ∉ ({i} : Finset (Fin N))}
        {u : Fin N // u ∉ ({i} : Finset (Fin N))} ℂ) - z • 1 =
      M.submatrix e e := by
    ext u v
    simp only [M, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      e, Equiv.coe_fn_mk, Subtype.ext_iff]
  have hu : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((hA.submatrix ((↑) : {u : Fin N // u ≠ i} → Fin N)).isUnit_sub_smul_one_of_im_ne_zero
        (by simpa using hz))
  rw [hsub, inv_submatrix_equiv e M hu]
  rfl

/-- Strict positivity of `Im (bggMinRes A z S a a)` for Hermitian `A`, `0 < z.im`, and `a ∉ S`. -/
theorem bgg_im_minRes_diag_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (S : Finset (Fin N)) {a : Fin N} (ha : a ∉ S) :
    0 < (bggMinRes A z S a a).im := by
  rw [minorRes_of_not_mem ha ha]
  exact (hA.submatrix ((↑) : {u : Fin N // u ∉ S} → Fin N)).im_inv_sub_smul_one_apply_self_pos
    (by simpa using hz) ⟨a, ha⟩

/-- Nonvanishing of `bggMinRes A z S a a` for Hermitian `A`, `0 < z.im`, and `a ∉ S`. -/
theorem bgg_minRes_diag_ne_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (S : Finset (Fin N)) {a : Fin N} (ha : a ∉ S) :
    bggMinRes A z S a a ≠ 0 := fun h0 ↦ by
  have him := bgg_im_minRes_diag_pos hA hz S ha
  simp [h0] at him

/-- Entrywise bound `‖bggMinRes A z S a b‖ ≤ (z.im)⁻¹` for Hermitian `A` and `0 < z.im`. -/
theorem norm_minorRes_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (S : Finset (Fin N)) (a b : Fin N) :
    ‖bggMinRes A z S a b‖ ≤ z.im⁻¹ := by
  by_cases ha : a ∉ S
  · by_cases hb : b ∉ S
    · rw [minorRes_of_not_mem ha hb]
      exact norm_resolvent_apply_le (hA.submatrix ((↑) : {u : Fin N // u ∉ S} → Fin N))
        hz ⟨a, ha⟩ ⟨b, hb⟩
    · rw [minorRes_of_mem_right A z a (not_not.mp hb), norm_zero]
      exact inv_nonneg.mpr hz.le
  · rw [minorRes_of_mem_left A z (not_not.mp ha) b, norm_zero]
    exact inv_nonneg.mpr hz.le

/-- Symmetry `bggMinRes A z S b a = bggMinRes A z S a b` for real symmetric Hermitian `A`. -/
theorem minorRes_symm_of_realSym {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hR : ∀ i j, (A i j).im = 0) (z : ℂ) (S : Finset (Fin N)) (a b : Fin N) :
    bggMinRes A z S b a = bggMinRes A z S a b := by
  by_cases ha : a ∉ S
  · by_cases hb : b ∉ S
    · rw [minorRes_of_not_mem hb ha, minorRes_of_not_mem ha hb]
      have ht := resolvent_transpose_of_realSym (hA.submatrix ((↑) : {u // u ∉ S} → Fin N))
        (fun u v ↦ hR u.val v.val) z
      have h1 := congrFun (congrFun ht ⟨a, ha⟩) ⟨b, hb⟩
      simpa only [Matrix.transpose_apply] using h1
    · rw [minorRes_of_mem_left A z (not_not.mp hb) a, minorRes_of_mem_right A z a (not_not.mp hb)]
  · rw [minorRes_of_mem_right A z b (not_not.mp ha), minorRes_of_mem_left A z (not_not.mp ha) b]

/-- Exact rank-1 Schur removal identity
`G^{(S)}_{ab} - G^{(S ∪ {c})}_{ab} = G^{(S)}_{ac} G^{(S)}_{cb} (G^{(S)}_{cc})⁻¹`. -/
theorem minorRes_sub_insert {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (S : Finset (Fin N)) {c a b : Fin N}
    (hc : c ∉ S) (ha : a ∉ insert c S) (hb : b ∉ insert c S) :
    bggMinRes A z S a b - bggMinRes A z (insert c S) a b =
      bggMinRes A z S a c * bggMinRes A z S c b * (bggMinRes A z S c c)⁻¹ := by
  have hac : a ≠ c := fun h ↦ ha (by simp [h])
  have hbc : b ≠ c := fun h ↦ hb (by simp [h])
  have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
  have hbS : b ∉ S := fun h ↦ hb (Finset.mem_insert_of_mem h)
  let B : Matrix {u : Fin N // u ∉ S} {u : Fin N // u ∉ S} ℂ := A.submatrix (↑) (↑)
  have hB : B.IsHermitian := hA.submatrix _
  let c' : {u : Fin N // u ∉ S} := ⟨c, hc⟩
  let a' : {u : {v : Fin N // v ∉ S} // u ≠ c'} := ⟨⟨a, haS⟩, by simpa [c'] using hac⟩
  let b' : {u : {v : Fin N // v ∉ S} // u ≠ c'} := ⟨⟨b, hbS⟩, by simpa [c'] using hbc⟩
  have hschur := resolvent_sub_minor_eq_div hB hz c' a' b'
  let e : {u : {v : Fin N // v ∉ S} // u ≠ c'} ≃ {u : Fin N // u ∉ insert c S} :=
    ⟨fun u ↦ ⟨u.val.val, by
        intro hmem
        rcases Finset.mem_insert.mp hmem with huc | hS
        · exact u.property (Subtype.ext huc)
        · exact u.val.property hS⟩,
      fun u ↦ ⟨⟨u.val, fun hS ↦ u.property (Finset.mem_insert_of_mem hS)⟩,
        fun hEq ↦ u.property (by
          have : u.val = c := congrArg Subtype.val hEq
          simp [this])⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let M : Matrix {u : Fin N // u ∉ insert c S} {u : Fin N // u ∉ insert c S} ℂ :=
    (A.submatrix (↑) (↑) :
      Matrix {u : Fin N // u ∉ insert c S} {u : Fin N // u ∉ insert c S} ℂ) - z • 1
  have hsub : (B.submatrix (↑) (↑) :
      Matrix {u : {v : Fin N // v ∉ S} // u ≠ c'} {u : {v : Fin N // v ∉ S} // u ≠ c'} ℂ) -
        z • 1 = M.submatrix e e := by
    ext u v
    simp only [M, B, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      e, Equiv.coe_fn_mk, Subtype.ext_iff]
  have hAins : ((A.submatrix (↑) (↑) :
      Matrix {u : Fin N // u ∉ insert c S} {u : Fin N // u ∉ insert c S} ℂ)).IsHermitian :=
    hA.submatrix _
  have hu : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (hAins.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne'))
  have hmin_eq : (((B.submatrix (↑) (↑) :
      Matrix {u : {v : Fin N // v ∉ S} // u ≠ c'}
        {u : {v : Fin N // v ∉ S} // u ≠ c'} ℂ) - z • 1)⁻¹) a' b' =
      bggMinRes A z (insert c S) a b := by
    rw [hsub, inv_submatrix_equiv e M hu, minorRes_of_not_mem ha hb]
    rfl
  rw [minorRes_of_not_mem haS hbS, minorRes_of_not_mem haS hc, minorRes_of_not_mem hc hbS,
    minorRes_of_not_mem hc hc, ← hmin_eq, ← div_eq_mul_inv]
  exact hschur

/-- Exact rank-1 Schur removal identity for inverse diagonal entries:
`(G^{(S)}_{aa})⁻¹ - (G^{(S ∪ {c})}_{aa})⁻¹ =
  -(G^{(S)}_{ac} G^{(S)}_{ca} (G^{(S)}_{cc})⁻¹ (G^{(S)}_{aa})⁻¹ (G^{(S ∪ {c})}_{aa})⁻¹)`. -/
theorem inv_minorRes_sub_insert {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (S : Finset (Fin N)) {c a : Fin N}
    (hc : c ∉ S) (ha : a ∉ insert c S) :
    (bggMinRes A z S a a)⁻¹ - (bggMinRes A z (insert c S) a a)⁻¹ =
      -(bggMinRes A z S a c * bggMinRes A z S c a * (bggMinRes A z S c c)⁻¹ *
        (bggMinRes A z S a a)⁻¹ * (bggMinRes A z (insert c S) a a)⁻¹) := by
  have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
  have h1 : bggMinRes A z S a a ≠ 0 := bgg_minRes_diag_ne_zero hA hz S haS
  have h2 : bggMinRes A z (insert c S) a a ≠ 0 := bgg_minRes_diag_ne_zero hA hz (insert c S) ha
  have hdiff := minorRes_sub_insert hA hz S hc ha ha
  have halg : (bggMinRes A z S a a)⁻¹ - (bggMinRes A z (insert c S) a a)⁻¹ =
      -(bggMinRes A z S a a - bggMinRes A z (insert c S) a a) *
        (bggMinRes A z S a a)⁻¹ * (bggMinRes A z (insert c S) a a)⁻¹ := by
    field_simp [h1, h2]
    ring
  rw [halg, hdiff]
  ring

end MinorResolventAlgebra

/-! ### 2. Row independence, continuity, polynomial growth, and sub-Gaussian moments -/

section MinorResolventAnalysis

/-- `bggMinRes (symMatrixOfUpper x) z S a b` does not depend on entries touching `S`. -/
theorem minorRes_symMatrixOfUpper_indep {N : ℕ} (z : ℂ) (S : Finset (Fin N)) (a b : Fin N)
    {x₁ x₂ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ}
    (h : ∀ e, e ∉ rowTouchSet S → x₁ e = x₂ e) :
    bggMinRes (symMatrixOfUpper x₁) z S a b = bggMinRes (symMatrixOfUpper x₂) z S a b := by
  by_cases ha : a ∉ S
  · by_cases hb : b ∉ S
    · rw [minorRes_of_not_mem ha hb, minorRes_of_not_mem ha hb]
      have hmat : ((symMatrixOfUpper x₁).submatrix (↑) (↑) :
            Matrix {u : Fin N // u ∉ S} {u : Fin N // u ∉ S} ℂ) =
          ((symMatrixOfUpper x₂).submatrix (↑) (↑) :
            Matrix {u : Fin N // u ∉ S} {u : Fin N // u ∉ S} ℂ) := by
        ext u v
        simp only [Matrix.submatrix_apply, symMatrixOfUpper_apply_eq_upperIdx]
        have hnot : upperIdx u.val v.val ∉ rowTouchSet S := by
          rw [mem_rowTouchSet, upperIdx_def]
          split_ifs
          · exact not_or.mpr ⟨u.property, v.property⟩
          · exact not_or.mpr ⟨v.property, u.property⟩
        rw [h _ hnot]
      rw [hmat]
    · rw [minorRes_of_mem_right _ _ _ (not_not.mp hb),
        minorRes_of_mem_right _ _ _ (not_not.mp hb)]
  · rw [minorRes_of_mem_left _ _ (not_not.mp ha),
      minorRes_of_mem_left _ _ (not_not.mp ha)]

/-- Continuity of `x ↦ bggMinRes (symMatrixOfUpper x) z S a b` for `0 < z.im`. -/
@[fun_prop]
theorem continuous_minorRes_symMatrixOfUpper {N : ℕ} {z : ℂ} (hz : 0 < z.im)
    (S : Finset (Fin N)) (a b : Fin N) :
    Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      bggMinRes (symMatrixOfUpper x) z S a b := by
  by_cases ha : a ∉ S
  · by_cases hb : b ∉ S
    · simp_rw [minorRes_of_not_mem ha hb]
      let f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) →
          Matrix {u : Fin N // u ∉ S} {u : Fin N // u ∉ S} ℂ :=
        fun x ↦ (symMatrixOfUpper x).submatrix (↑) (↑)
      have hf_cont : ∀ p q, Continuous fun x ↦ f x p q := fun p q ↦
        continuous_symMatrixOfUpper_apply p.val q.val
      have hf_herm : ∀ x, (f x).IsHermitian := fun x ↦
        (isHermitian_symMatrixOfUpper x).submatrix _
      rw [continuous_iff_continuousAt]
      intro x
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      set M : ℝ := (Fintype.card {u : Fin N // u ∉ S} : ℝ) + 1
      have hM_pos : 0 < M := by positivity
      set δ_e : ℝ := ε * z.im ^ 2 / M
      have hδe_pos : 0 < δ_e := by positivity
      have hopen : IsOpen {y | ∀ p q, ‖f y p q - f x p q‖ < δ_e} := by
        have hfin : {y | ∀ p q, ‖f y p q - f x p q‖ < δ_e} =
            ⋂ p, ⋂ q, {y | ‖f y p q - f x p q‖ < δ_e} := by ext y; simp
        rw [hfin]
        exact isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦
          isOpen_lt (((hf_cont p q).sub continuous_const).norm) continuous_const
      have hnhds : {y | ∀ p q, ‖f y p q - f x p q‖ < δ_e} ∈ nhds x :=
        hopen.mem_nhds fun _ _ ↦ by simpa using hδe_pos
      filter_upwards [hnhds] with y hentry
      rw [dist_eq_norm]
      have hop : ‖f y - f x‖ ≤ (Fintype.card {u : Fin N // u ∉ S} : ℝ) * δ_e := by
        refine (l2_opNorm_complex_le_sqrt_sum_sq _).trans ?_
        have hsq : ∑ p, ∑ q, ‖(f y - f x) p q‖ ^ 2 ≤
            ((Fintype.card {u : Fin N // u ∉ S} : ℝ) * δ_e) ^ 2 := by
          calc ∑ p, ∑ q, ‖(f y - f x) p q‖ ^ 2
              ≤ ∑ _p : {u : Fin N // u ∉ S}, ∑ _q : {u : Fin N // u ∉ S}, δ_e ^ 2 :=
                Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
                  pow_le_pow_left₀ (norm_nonneg _) (hentry p q).le 2
            _ = ((Fintype.card {u : Fin N // u ∉ S} : ℝ) * δ_e) ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hEntry : ‖(f y - z • 1)⁻¹ ⟨a, ha⟩ ⟨b, hb⟩ - (f x - z • 1)⁻¹ ⟨a, ha⟩ ⟨b, hb⟩‖ ≤
          ‖(f y - z • 1)⁻¹ - (f x - z • 1)⁻¹‖ := by
        simpa [Matrix.sub_apply] using
          Matrix.norm_apply_le_l2_opNorm ((f y - z • 1)⁻¹ - (f x - z • 1)⁻¹) ⟨a, ha⟩ ⟨b, hb⟩
      calc ‖(f y - z • 1)⁻¹ ⟨a, ha⟩ ⟨b, hb⟩ - (f x - z • 1)⁻¹ ⟨a, ha⟩ ⟨b, hb⟩‖
          ≤ ‖f y - f x‖ / z.im ^ 2 :=
            hEntry.trans (norm_resolvent_sub_matrix_le (hf_herm y) (hf_herm x) hz)
        _ ≤ ((Fintype.card {u : Fin N // u ∉ S} : ℝ) * δ_e) / z.im ^ 2 :=
            div_le_div_of_nonneg_right hop (sq_nonneg _)
        _ = ε * ((Fintype.card {u : Fin N // u ∉ S} : ℝ) / M) := by
            dsimp only [δ_e]; field_simp [hz.ne', hM_pos.ne']
        _ < ε * 1 := by
            refine mul_lt_mul_of_pos_left ?_ hε
            rw [div_lt_one hM_pos]; dsimp only [M]; linarith
        _ = ε := mul_one ε
    · simp_rw [minorRes_of_mem_right _ _ _ (not_not.mp hb)]
      exact continuous_const
  · simp_rw [minorRes_of_mem_left _ _ (not_not.mp ha)]
    exact continuous_const

/-- Continuity of `x ↦ (bggMinRes (symMatrixOfUpper x) z S a a)⁻¹` for `0 < z.im` and `a ∉ S`. -/
@[fun_prop]
theorem continuous_inv_minorRes_symMatrixOfUpper {N : ℕ} {z : ℂ} (hz : 0 < z.im)
    (S : Finset (Fin N)) {a : Fin N} (ha : a ∉ S) :
    Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      (bggMinRes (symMatrixOfUpper x) z S a a)⁻¹ :=
  (continuous_minorRes_symMatrixOfUpper hz S a a).inv₀ fun x ↦
    bgg_minRes_diag_ne_zero (isHermitian_symMatrixOfUpper x) hz S ha

/-- Fixing one coordinate makes `b ↦ upperIdx b a` injective. -/
theorem upperIdx_injective_left {N : ℕ} (a : Fin N) :
    Function.Injective fun b : Fin N ↦ upperIdx b a := by
  intro b₁ b₂ h
  simp only [upperIdx_def] at h
  split_ifs at h with h1 h2 h2
  · exact congrArg (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.1) h
  · have h1a : b₁ = a := congrArg (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.1) h
    have h2a : a = b₂ := congrArg (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.2) h
    exact False.elim (h2 h2a.symm.le)
  · have h1a : a = b₂ := congrArg (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.1) h
    have h2a : b₁ = a := congrArg (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.2) h
    exact False.elim (h1 h2a.le)
  · exact congrArg (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ p.val.2) h

/-- Explicit quadratic bound on `‖(bggMinRes (symMatrixOfUpper x) z S a a)⁻¹‖` for `a ∉ S`. -/
theorem norm_inv_minorRes_symMatrixOfUpper_le {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)
    {z : ℂ} (hz : 0 < z.im) (S : Finset (Fin N)) {a : Fin N} (ha : a ∉ S) :
    ‖(bggMinRes (symMatrixOfUpper x) z S a a)⁻¹‖ ≤
      (1 + ‖z‖ + (N : ℝ) * z.im⁻¹) *
        (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2) := by
  rw [minorRes_of_not_mem ha ha]
  let B : Matrix {u : Fin N // u ∉ S} {u : Fin N // u ∉ S} ℂ :=
    (symMatrixOfUpper x).submatrix (↑) (↑)
  have hB : B.IsHermitian := (isHermitian_symMatrixOfUpper x).submatrix _
  have hinv := hB.inv_inv_sub_smul_one_apply_self (by simpa using hz.ne') ⟨a, ha⟩
  rw [Matrix.minorResolvent_def] at hinv
  rw [hinv]
  let col : {v : {u : Fin N // u ∉ S} // v ≠ ⟨a, ha⟩} → ℂ := fun v ↦ B v.val ⟨a, ha⟩
  let R' : Matrix {v : {u : Fin N // u ∉ S} // v ≠ ⟨a, ha⟩}
      {v : {u : Fin N // u ∉ S} // v ≠ ⟨a, ha⟩} ℂ :=
    ((B.submatrix (↑) (↑) :
      Matrix {v : {u : Fin N // u ∉ S} // v ≠ ⟨a, ha⟩}
        {v : {u : Fin N // u ∉ S} // v ≠ ⟨a, ha⟩} ℂ) - z • 1)⁻¹
  let M : ℝ := 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2
  have hsum_nn : 0 ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM_ge : 1 ≤ M := by dsimp only [M]; linarith
  have h1 : ‖B ⟨a, ha⟩ ⟨a, ha⟩‖ ≤ M := by
    have hBa : ‖B ⟨a, ha⟩ ⟨a, ha⟩‖ = |x (upperIdx a a)| := by
      change ‖symMatrixOfUpper x a a‖ = |x (upperIdx a a)|
      rw [symMatrixOfUpper_apply_eq_upperIdx, Complex.norm_real, Real.norm_eq_abs]
    rw [hBa]
    have hsq : |x (upperIdx a a)| ≤ 1 + |x (upperIdx a a)| ^ 2 := by
      nlinarith [sq_nonneg (|x (upperIdx a a)| - 1)]
    have hmem : |x (upperIdx a a)| ^ 2 ≤ ∑ e, |x e| ^ 2 :=
      Finset.single_le_sum (f := fun e ↦ |x e| ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (upperIdx a a))
    dsimp only [M]; linarith
  have h2 : ‖z‖ ≤ ‖z‖ * M := le_mul_of_one_le_right (norm_nonneg z) hM_ge
  have hcol_sq : ∑ u : {v : {w : Fin N // w ∉ S} // v ≠ ⟨a, ha⟩}, ‖col u‖ ^ 2 ≤
      ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2 := by
    let emb : {v : {w : Fin N // w ∉ S} // v ≠ ⟨a, ha⟩} ↪
        {ij : Fin N × Fin N // ij.1 ≤ ij.2} :=
      ⟨fun u ↦ upperIdx u.val.val a, fun u₁ u₂ hEq ↦ by
        exact Subtype.ext (Subtype.ext (upperIdx_injective_left a hEq))⟩
    calc ∑ u : {v : {w : Fin N // w ∉ S} // v ≠ ⟨a, ha⟩}, ‖col u‖ ^ 2
        = ∑ u : {v : {w : Fin N // w ∉ S} // v ≠ ⟨a, ha⟩}, |x (emb u)| ^ 2 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have hcu : col u = (x (emb u) : ℂ) := symMatrixOfUpper_apply_eq_upperIdx x u.val.val a
            rw [hcu, Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ e ∈ Finset.univ.map emb, |x e| ^ 2 :=
            (Finset.sum_map Finset.univ emb (fun e ↦ |x e| ^ 2)).symm
      _ ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hcard_le : (Fintype.card {v : {w : Fin N // w ∉ S} // v ≠ ⟨a, ha⟩} : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Fintype.card_le_of_injective
      (fun u : {v : {w : Fin N // w ∉ S} // v ≠ ⟨a, ha⟩} ↦ u.val.val)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h))).trans_eq (Fintype.card_fin N)
  have h3 : ‖star col ⬝ᵥ (R' *ᵥ col)‖ ≤ (N : ℝ) * z.im⁻¹ * M := by
    have hcs : (∑ u, ‖col u‖) ^ 2 ≤
        (Fintype.card {v : {w : Fin N // w ∉ S} // v ≠ ⟨a, ha⟩} : ℝ) * ∑ u, ‖col u‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : {v : {w : Fin N // w ∉ S} // v ≠ ⟨a, ha⟩} ↦ (1 : ℝ)) (fun u ↦ ‖col u‖)
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    have hnorm : ‖star col ⬝ᵥ (R' *ᵥ col)‖ ≤ z.im⁻¹ * (∑ u, ‖col u‖) ^ 2 := by
      calc ‖star col ⬝ᵥ (R' *ᵥ col)‖
          = ‖∑ u, star (col u) * ∑ v, R' u v * col v‖ := rfl
        _ ≤ ∑ u, ‖star (col u) * ∑ v, R' u v * col v‖ := norm_sum_le _ _
        _ ≤ ∑ u, ‖col u‖ * ∑ v, z.im⁻¹ * ‖col v‖ := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [norm_mul, norm_star]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (norm_resolvent_apply_le (hB.submatrix _) hz u v) (norm_nonneg _)
        _ = z.im⁻¹ * (∑ u, ‖col u‖) ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            ring
    have hsq_nn : 0 ≤ ∑ u, ‖col u‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hinv_nn : 0 ≤ z.im⁻¹ := inv_nonneg.mpr hz.le
    calc ‖star col ⬝ᵥ (R' *ᵥ col)‖
        ≤ z.im⁻¹ * (∑ u, ‖col u‖) ^ 2 := hnorm
      _ ≤ z.im⁻¹ * ((Fintype.card {v : {w : Fin N // w ∉ S} // v ≠ ⟨a, ha⟩} : ℝ) *
            ∑ u, ‖col u‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hinv_nn
      _ ≤ z.im⁻¹ * ((N : ℝ) * ∑ e, |x e| ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hcard_le hcol_sq hsq_nn (Nat.cast_nonneg N)) hinv_nn
      _ ≤ (N : ℝ) * z.im⁻¹ * M := by
            have hle : ∑ e, |x e| ^ 2 ≤ M := by dsimp only [M]; linarith
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hinv_nn]
  calc ‖B ⟨a, ha⟩ ⟨a, ha⟩ - z - star col ⬝ᵥ (R' *ᵥ col)‖
      ≤ ‖B ⟨a, ha⟩ ⟨a, ha⟩ - z‖ + ‖star col ⬝ᵥ (R' *ᵥ col)‖ := norm_sub_le _ _
    _ ≤ ‖B ⟨a, ha⟩ ⟨a, ha⟩‖ + ‖z‖ + ‖star col ⬝ᵥ (R' *ᵥ col)‖ := by
          linarith [norm_sub_le (B ⟨a, ha⟩ ⟨a, ha⟩) z]
    _ ≤ M + ‖z‖ * M + (N : ℝ) * z.im⁻¹ * M := by linarith
    _ = (1 + ‖z‖ + (N : ℝ) * z.im⁻¹) * M := by ring

/-- `x ↦ bggMinRes (symMatrixOfUpper x) z S a b` has `BggPolyGrowth`. -/
theorem hasPolyGrowth_minorRes {N : ℕ} {z : ℂ} (hz : 0 < z.im)
    (S : Finset (Fin N)) (a b : Fin N) :
    BggPolyGrowth (fun x ↦ bggMinRes (symMatrixOfUpper x) z S a b) :=
  hasPolyGrowth_of_continuous_bdd (continuous_minorRes_symMatrixOfUpper hz S a b)
    (inv_nonneg.mpr hz.le) fun x ↦ norm_minorRes_le (isHermitian_symMatrixOfUpper x) hz S a b

/-- `x ↦ (bggMinRes (symMatrixOfUpper x) z S a a)⁻¹` has `BggPolyGrowth` for `a ∉ S`. -/
theorem hasPolyGrowth_inv_minorRes {N : ℕ} {z : ℂ} (hz : 0 < z.im)
    (S : Finset (Fin N)) {a : Fin N} (ha : a ∉ S) :
    BggPolyGrowth (fun x ↦ (bggMinRes (symMatrixOfUpper x) z S a a)⁻¹) :=
  ⟨continuous_inv_minorRes_symMatrixOfUpper hz S ha,
    1 + ‖z‖ + (N : ℝ) * z.im⁻¹, 2, by positivity,
    fun x ↦ norm_inv_minorRes_symMatrixOfUpper_le x hz S ha⟩

/-- Sub-Gaussian moment bound on `(1 + ∑ e, |x e|^2)^r` under `Measure.pi ν`. -/
theorem integral_one_add_sum_sq_pow_le {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e)) (r : ℕ) (hr : 1 ≤ r) :
    ∫ x, (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2) ^ r ∂(Measure.pi ν) ≤
      2 * ((N : ℝ) ^ 2 + 1) ^ r * (2 * (r : ℝ) * Real.exp 1 * ((K : ℝ) + 1)) ^ r := by
  let α := {ij : Fin N × Fin N // ij.1 ≤ ij.2}
  let M : ℕ := Fintype.card α
  have hM_le : M ≤ N ^ 2 := by
    have h := Fintype.card_le_of_injective (Subtype.val : α → Fin N × Fin N) Subtype.val_injective
    simpa [M, Fintype.card_prod, sq] using h
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hpt (x : α → ℝ) : (1 + ∑ e : α, |x e| ^ 2) ^ r ≤
      ((M : ℝ) + 1) ^ (r - 1) * (1 + ∑ e : α, x e ^ (2 * r)) := by
    let g : Option α → ℝ := fun o ↦ match o with | none => 1 | some e => |x e| ^ 2
    have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option α)), (0 : ℝ) ≤ ((M : ℝ) + 1)⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr hM1_pos.le
    have hw_sum : ∑ _o ∈ (Finset.univ : Finset (Option α)), ((M : ℝ) + 1)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, mul_inv_cancel₀ hM1_pos.ne']
    have hg_mem : ∀ o ∈ (Finset.univ : Finset (Option α)), g o ∈ Set.Ici (0 : ℝ) := by
      intro o _; cases o with
      | none => exact zero_le_one
      | some e => exact sq_nonneg _
    have hconv := (convexOn_pow r).map_sum_le hw_nn hw_sum hg_mem
    have hsum_g : ∑ o : Option α, ((M : ℝ) + 1)⁻¹ • g o =
        (1 + ∑ e : α, |x e| ^ 2) / ((M : ℝ) + 1) := by
      rw [Fintype.sum_option]
      simp only [g, smul_eq_mul, inv_mul_eq_div]
      rw [← Finset.sum_div, ← add_div]
    have hsum_gp : ∑ o : Option α, ((M : ℝ) + 1)⁻¹ • (g o) ^ r =
        ((M : ℝ) + 1)⁻¹ * (1 + ∑ e : α, x e ^ (2 * r)) := by
      rw [Fintype.sum_option]
      simp only [g, one_pow, smul_eq_mul, ← Finset.mul_sum, ← mul_add]
      congr 2
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [sq_abs, ← pow_mul]
    rw [hsum_g, hsum_gp, div_pow] at hconv
    have hpow_pos : (0 : ℝ) < ((M : ℝ) + 1) ^ r := pow_pos hM1_pos r
    have hmul := mul_le_mul_of_nonneg_left hconv hpow_pos.le
    have hlhs : ((M : ℝ) + 1) ^ r * ((1 + ∑ e : α, |x e| ^ 2) ^ r / ((M : ℝ) + 1) ^ r) =
        (1 + ∑ e : α, |x e| ^ 2) ^ r := mul_div_cancel₀ _ hpow_pos.ne'
    have hrhs : ((M : ℝ) + 1) ^ r * (((M : ℝ) + 1)⁻¹ * (1 + ∑ e : α, x e ^ (2 * r))) =
        ((M : ℝ) + 1) ^ (r - 1) * (1 + ∑ e : α, x e ^ (2 * r)) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
      rw [Nat.succ_sub_one, pow_succ]
      field_simp [hM1_pos.ne']
    linarith
  have hint_e (e : α) : Integrable (fun x : α → ℝ ↦ x e ^ (2 * r)) (Measure.pi ν) := by
    have h := integrable_abs_pow_of_hasSubgaussianMGF (hasSubgaussianMGF_eval_pi ν e (hν e)) (2 * r)
    refine h.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [pow_mul, sq_abs, ← pow_mul]
  have hint_rhs : Integrable
      (fun x : α → ℝ ↦ ((M : ℝ) + 1) ^ (r - 1) * (1 + ∑ e : α, x e ^ (2 * r)))
      (Measure.pi ν) :=
    ((integrable_const (1 : ℝ)).add
      (integrable_finsetSum Finset.univ fun e _ ↦ hint_e e)).const_mul _
  have hcont_lhs : Continuous fun x : α → ℝ ↦ (1 + ∑ e : α, |x e| ^ 2) ^ r := by
    fun_prop
  have hint_lhs : Integrable (fun x : α → ℝ ↦ (1 + ∑ e : α, |x e| ^ 2) ^ r) (Measure.pi ν) :=
    hint_rhs.mono' hcont_lhs.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (by positivity) r)]
        exact hpt x)
  have hmono : ∫ x, (1 + ∑ e : α, |x e| ^ 2) ^ r ∂(Measure.pi ν) ≤
      ((M : ℝ) + 1) ^ (r - 1) * (1 + ∑ e : α, ∫ x, x e ^ (2 * r) ∂(Measure.pi ν)) := by
    calc ∫ x, (1 + ∑ e : α, |x e| ^ 2) ^ r ∂(Measure.pi ν)
        ≤ ∫ x, ((M : ℝ) + 1) ^ (r - 1) * (1 + ∑ e : α, x e ^ (2 * r)) ∂(Measure.pi ν) :=
          integral_mono hint_lhs hint_rhs hpt
      _ = ((M : ℝ) + 1) ^ (r - 1) * ∫ x, (1 + ∑ e : α, x e ^ (2 * r)) ∂(Measure.pi ν) :=
          integral_const_mul _ _
      _ = ((M : ℝ) + 1) ^ (r - 1) * (1 + ∑ e : α, ∫ x, x e ^ (2 * r) ∂(Measure.pi ν)) := by
          rw [integral_add (integrable_const _)
            (integrable_finsetSum Finset.univ fun e _ ↦ hint_e e),
            integral_const, probReal_univ, smul_eq_mul, mul_one,
            integral_finsetSum Finset.univ fun e _ ↦ hint_e e]
  set B : ℝ := 2 * (r : ℝ) * Real.exp 1 * ((K : ℝ) + 1)
  have hB_ge1 : 1 ≤ B := by
    have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [K.coe_nonneg]
    have hre : 1 ≤ (r : ℝ) * Real.exp 1 := one_le_mul_of_one_le_of_one_le hr1 he1
    dsimp only [B]; nlinarith
  have h1_le : (1 : ℝ) ≤ 2 * B ^ r := by
    have := one_le_pow₀ hB_ge1 (n := r); linarith
  have he_le (e : α) : ∫ x, x e ^ (2 * r) ∂(Measure.pi ν) ≤ 2 * B ^ r := by
    have hsub : HasSubgaussianMGF (fun x : α → ℝ ↦ x e) (K + 1) (Measure.pi ν) :=
      ⟨(hasSubgaussianMGF_eval_pi ν e (hν e)).integrable_exp_mul, fun t ↦
        ((hasSubgaussianMGF_eval_pi ν e (hν e)).mgf_le t).trans
          (Real.exp_le_exp.mpr (by push_cast; nlinarith [sq_nonneg t]))⟩
    have hK1_pos : (0 : ℝ) < ((K + 1 : ℝ≥0) : ℝ) := by push_cast; positivity
    simpa [B] using integral_pow_two_mul_le_of_hasSubgaussianMGF hsub hK1_pos r hr
  have hsum_le : 1 + ∑ e : α, ∫ x, x e ^ (2 * r) ∂(Measure.pi ν) ≤ ((M : ℝ) + 1) * (2 * B ^ r) := by
    calc 1 + ∑ e : α, ∫ x, x e ^ (2 * r) ∂(Measure.pi ν)
        ≤ 2 * B ^ r + ∑ _e : α, (2 * B ^ r) :=
          add_le_add h1_le (Finset.sum_le_sum fun e _ ↦ he_le e)
      _ = ((M : ℝ) + 1) * (2 * B ^ r) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [M]; ring
  have hpow_eq : ((M : ℝ) + 1) ^ (r - 1) * ((M : ℝ) + 1) = ((M : ℝ) + 1) ^ r := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
    rw [Nat.succ_sub_one, pow_succ]
  have hMN : ((M : ℝ) + 1) ^ r ≤ ((N : ℝ) ^ 2 + 1) ^ r := by
    refine pow_le_pow_left₀ hM1_pos.le ?_ r
    have hM_cast : (M : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hM_le
    linarith
  calc ∫ x, (1 + ∑ e : α, |x e| ^ 2) ^ r ∂(Measure.pi ν)
      ≤ ((M : ℝ) + 1) ^ (r - 1) * (((M : ℝ) + 1) * (2 * B ^ r)) :=
        hmono.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = 2 * ((M : ℝ) + 1) ^ r * B ^ r := by rw [← mul_assoc, hpow_eq]; ring
    _ ≤ 2 * ((N : ℝ) ^ 2 + 1) ^ r * B ^ r := by
        have hB_nn : 0 ≤ B ^ r := by positivity
        nlinarith

end MinorResolventAnalysis

/-! ### 3. Fluctuation projection identity and uniform inductive minor bounds -/

section FluctuationAndStability

private lemma hasPolyGrowth_coord {N : ℕ} (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
    BggPolyGrowth (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ (x e : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp (continuous_apply e), 1, 1, zero_le_one, fun x ↦ ?_⟩
  simp only [Complex.norm_real, Real.norm_eq_abs, one_mul, pow_one]
  have hmem : |x e| ≤ ∑ e', |x e'| :=
    Finset.single_le_sum (f := fun e' ↦ |x e'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e)
  linarith

private lemma upperIdx_mem_rowTouchSet_singleton_right {N : ℕ} (a i : Fin N) :
    upperIdx a i ∈ rowTouchSet ({i} : Finset (Fin N)) := by
  rw [mem_rowTouchSet, upperIdx_def]
  split_ifs <;> simp

private lemma condExpRows_coord_eq_zero {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    (T : Finset (Fin N)) {e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}} (he : e ∈ rowTouchSet T)
    (hmean : ∫ r, r ∂(ν e) = 0)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T (fun w ↦ (w e : ℂ)) x = 0 := by
  rw [condExpRows_def]
  simp only [he, ↓reduceDIte]
  rw [integral_complex_ofReal]
  have hmp := measurePreserving_eval (fun u : {u // u ∈ rowTouchSet T} ↦ ν u.val) ⟨e, he⟩
  have heq : ∫ y, y ⟨e, he⟩ ∂(Measure.pi fun u : {u // u ∈ rowTouchSet T} ↦ ν u.val) =
      ∫ r, r ∂(ν e) := by
    rw [← hmp.map_eq]
    exact (integral_map (φ := fun y : {u // u ∈ rowTouchSet T} → ℝ ↦ y ⟨e, he⟩) (f := id)
      (measurable_pi_apply (⟨e, he⟩ : {u // u ∈ rowTouchSet T})).aemeasurable
      continuous_id.aestronglyMeasurable).symm
  rw [heq, hmean, Complex.ofReal_zero]

private lemma condExpRows_coord_sq {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    (T : Finset (Fin N)) {e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}} (he : e ∈ rowTouchSet T)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T (fun w ↦ (w e : ℂ) * (w e : ℂ)) x = ((∫ r, r ^ 2 ∂(ν e) : ℝ) : ℂ) := by
  rw [condExpRows_def]
  simp only [he, ↓reduceDIte]
  have hsq : (fun y : {u // u ∈ rowTouchSet T} → ℝ ↦ (y ⟨e, he⟩ : ℂ) * (y ⟨e, he⟩ : ℂ)) =
      fun y ↦ (((y ⟨e, he⟩) ^ 2 : ℝ) : ℂ) := by
    ext y; push_cast; ring
  rw [hsq, integral_complex_ofReal]
  have hmp := measurePreserving_eval (fun u : {u // u ∈ rowTouchSet T} ↦ ν u.val) ⟨e, he⟩
  have heq : ∫ y, (y ⟨e, he⟩) ^ 2 ∂(Measure.pi fun u : {u // u ∈ rowTouchSet T} ↦ ν u.val) =
      ∫ r, r ^ 2 ∂(ν e) := by
    rw [← hmp.map_eq]
    exact (integral_map (φ := fun y : {u // u ∈ rowTouchSet T} → ℝ ↦ y ⟨e, he⟩)
      (f := fun r : ℝ ↦ r ^ 2)
      (measurable_pi_apply (⟨e, he⟩ : {u // u ∈ rowTouchSet T})).aemeasurable
      (continuous_pow 2).aestronglyMeasurable).symm
  rw [heq]

private lemma condExpRows_coord_mul_eq_zero {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    (T : Finset (Fin N)) {e₁ e₂ : {ij : Fin N × Fin N // ij.1 ≤ ij.2}}
    (h1 : e₁ ∈ rowTouchSet T) (h2 : e₂ ∈ rowTouchSet T) (hne : e₁ ≠ e₂)
    (hmean1 : ∫ r, r ∂(ν e₁) = 0)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T (fun w ↦ (w e₁ : ℂ) * (w e₂ : ℂ)) x = 0 := by
  rw [condExpRows_def]
  simp only [h1, h2, ↓reduceDIte]
  let I := {u : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // u ∈ rowTouchSet T}
  let u₁ : I := ⟨e₁, h1⟩
  let u₂ : I := ⟨e₂, h2⟩
  have hu : u₁ ≠ u₂ := fun h ↦ hne (congrArg Subtype.val h)
  let μI : I → Measure ℝ := fun u ↦ ν u.val
  let p : I → Prop := fun u ↦ u = u₁
  let μ₁ := @Measure.pi (Subtype p) (fun _ ↦ ℝ) (Subtype.fintype p) _ (fun u ↦ μI u.val)
  let μ₂ := Measure.pi fun u : {u : I // ¬p u} ↦ μI u.val
  have hmp := measurePreserving_piEquivPiSubtypeProd μI p
  rw [← hmp.symm.integral_comp' (g := fun y : I → ℝ ↦ (y u₁ : ℂ) * (y u₂ : ℂ))]
  have hfun : (fun q : (Subtype p → ℝ) × ({u : I // ¬p u} → ℝ) ↦
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) p).symm q u₁ : ℂ) *
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) p).symm q u₂ : ℂ)) =
      fun q ↦ (q.1 ⟨u₁, rfl⟩ : ℂ) * (q.2 ⟨u₂, hu.symm⟩ : ℂ) := by
    ext ⟨y₁, y₂⟩
    have hne2 : ¬p u₂ := hu.symm
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, hne2]
  change ∫ q, ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) p).symm q u₁ : ℂ) *
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) p).symm q u₂ : ℂ)
      ∂(μ₁.prod μ₂) = 0
  rw [hfun]
  have hprod : ∫ q : (Subtype p → ℝ) × ({u : I // ¬p u} → ℝ),
      (q.1 ⟨u₁, rfl⟩ : ℂ) * (q.2 ⟨u₂, hu.symm⟩ : ℂ) ∂(μ₁.prod μ₂) =
      (∫ y₁ : Subtype p → ℝ, (y₁ ⟨u₁, rfl⟩ : ℂ) ∂μ₁) *
        (∫ y₂ : {u : I // ¬p u} → ℝ, (y₂ ⟨u₂, hu.symm⟩ : ℂ) ∂μ₂) :=
    integral_prod_mul (μ := μ₁) (ν := μ₂)
      (fun y₁ : Subtype p → ℝ ↦ (y₁ ⟨u₁, rfl⟩ : ℂ))
      (fun y₂ : {u : I // ¬p u} → ℝ ↦ (y₂ ⟨u₂, hu.symm⟩ : ℂ))
  rw [hprod]
  have hzero : ∫ y₁ : Subtype p → ℝ, (y₁ ⟨u₁, rfl⟩ : ℂ) ∂μ₁ = 0 := by
    rw [integral_complex_ofReal]
    have hmp1 := @measurePreserving_eval (Subtype p) (fun _ ↦ ℝ) (Subtype.fintype p) _
      (fun u ↦ μI u.val) _ ⟨u₁, rfl⟩
    have heq : ∫ y₁ : Subtype p → ℝ, y₁ ⟨u₁, rfl⟩ ∂μ₁ = ∫ r, r ∂(ν e₁) := by
      change ∫ y₁ : Subtype p → ℝ, Function.eval (⟨u₁, rfl⟩ : Subtype p) y₁ ∂μ₁ =
        ∫ r, r ∂(μI (⟨u₁, rfl⟩ : Subtype p).val)
      rw [← hmp1.map_eq]
      exact (integral_map (μ := μ₁) (φ := fun y₁ : Subtype p → ℝ ↦ y₁ ⟨u₁, rfl⟩) (f := id)
        (measurable_pi_apply (⟨u₁, rfl⟩ : Subtype p)).aemeasurable
        continuous_id.aestronglyMeasurable).symm
    rw [heq, hmean1, Complex.ofReal_zero]
  rw [hzero, zero_mul]

/-- Exact fluctuation-projection identity:
`wignerQuadFluct (symMatrixOfUpper x) S z i = ℚ_{i} ((G_{ii})⁻¹)(x)`. -/
theorem wignerQuadFluct_eq_fluctProjSet_invDiag {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (hmean : ∀ e, ∫ r, r ∂(ν e) = 0)
    (S : Fin N → Fin N → ℝ)
    (hvar : ∀ i j, i ≠ j → ∫ r, r ^ 2 ∂(ν (upperIdx i j)) = S i j)
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    wignerQuadFluct (symMatrixOfUpper x) S z i =
      fluctProjSet ν {i} (fun w ↦ (bggMinRes (symMatrixOfUpper w) z ∅ i i)⁻¹) x := by
  let R' : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) →
      Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ :=
    fun w ↦ (((symMatrixOfUpper w).submatrix (↑) (↑) :
      Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
  have hR'_eq (w : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (u v : {a : Fin N // a ≠ i}) :
      R' w u v = bggMinRes (symMatrixOfUpper w) z {i} u.val v.val :=
    (minorRes_singleton (isHermitian_symMatrixOfUpper w) hz.ne' i u v).symm
  let Q : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ := fun w ↦
    ∑ u : {a : Fin N // a ≠ i}, ∑ v : {a : Fin N // a ≠ i},
      R' w u v * ((w (upperIdx u.val i) : ℂ) * (w (upperIdx v.val i) : ℂ))
  have hQ_eq (w : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      star (fun a : {a // a ≠ i} ↦ symMatrixOfUpper w a.val i) ⬝ᵥ
        (R' w *ᵥ fun a : {a // a ≠ i} ↦ symMatrixOfUpper w a.val i) = Q w := by
    simp only [Q, dotProduct, Matrix.mulVec, Pi.star_apply, symMatrixOfUpper_apply_eq_upperIdx,
      Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hinv_eq (w : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      (bggMinRes (symMatrixOfUpper w) z ∅ i i)⁻¹ =
        (w (upperIdx i i) : ℂ) - z - Q w := by
    rw [bgg_minRes_empty (isHermitian_symMatrixOfUpper w) hz.ne' i i,
      (isHermitian_symMatrixOfUpper w).inv_inv_sub_smul_one_apply_self (by simpa using hz.ne') i,
      Matrix.minorResolvent_def, symMatrixOfUpper_apply_eq_upperIdx, ← hQ_eq w]
  have hpg_term (u v : {a : Fin N // a ≠ i}) :
      BggPolyGrowth (fun w ↦ R' w u v * ((w (upperIdx u.val i) : ℂ) * (w
          (upperIdx v.val i) : ℂ))) := by
    have hRpg : BggPolyGrowth (fun w ↦ R' w u v) := by
      simp_rw [hR'_eq]
      exact hasPolyGrowth_minorRes hz {i} u.val v.val
    exact hRpg.mul ((hasPolyGrowth_coord _).mul (hasPolyGrowth_coord _))
  have hpg_inner (u : {a : Fin N // a ≠ i}) :
      BggPolyGrowth (fun w ↦ ∑ v : {a : Fin N // a ≠ i},
        R' w u v * ((w (upperIdx u.val i) : ℂ) * (w (upperIdx v.val i) : ℂ))) :=
    hasPolyGrowth_sum Finset.univ _ fun v _ ↦ hpg_term u v
  have hpg_Q : BggPolyGrowth Q := hasPolyGrowth_sum Finset.univ _ fun u _ ↦ hpg_inner u
  have hce_Q : condExpRows ν {i} Q x = ∑ u : {a : Fin N // a ≠ i}, (S i u.val : ℂ) * R' x u u := by
    have h1 := condExpRows_sum ν hν {i} Finset.univ
      (fun (u : {a : Fin N // a ≠ i}) w ↦ ∑ v : {a : Fin N // a ≠ i},
        R' w u v * ((w (upperIdx u.val i) : ℂ) * (w (upperIdx v.val i) : ℂ)))
      (fun u _ ↦ hpg_inner u) x
    change condExpRows ν {i} Q x = _ at h1
    rw [h1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [condExpRows_sum ν hν {i} Finset.univ
      (fun (v : {a : Fin N // a ≠ i}) w ↦
        R' w u v * ((w (upperIdx u.val i) : ℂ) * (w (upperIdx v.val i) : ℂ)))
      (fun v _ ↦ hpg_term u v) x]
    have hterm (v : {a : Fin N // a ≠ i}) :
        condExpRows ν {i}
          (fun w ↦ R' w u v * ((w (upperIdx u.val i) : ℂ) * (w (upperIdx v.val i) : ℂ))) x =
          if v = u then (S i u.val : ℂ) * R' x u u else 0 := by
      rw [condExpRows_mul_of_indep ν {i} (fun w ↦ R' w u v) _ (fun x₁ x₂ h ↦ by
        rw [hR'_eq x₁, hR'_eq x₂]
        exact minorRes_symMatrixOfUpper_indep z {i} u.val v.val h) x]
      by_cases hvu : v = u
      · rcases hvu with rfl
        simp only [↓reduceIte]
        rw [condExpRows_coord_sq ν {i}
          (upperIdx_mem_rowTouchSet_singleton_right v.val i) x, upperIdx_comm v.val i,
          hvar i v.val v.property.symm, mul_comm]
      · simp only [hvu, ↓reduceIte]
        have hne : upperIdx u.val i ≠ upperIdx v.val i := fun hEq ↦
          hvu (Subtype.ext (upperIdx_injective_left i hEq)).symm
        rw [condExpRows_coord_mul_eq_zero ν {i}
          (upperIdx_mem_rowTouchSet_singleton_right u.val i)
          (upperIdx_mem_rowTouchSet_singleton_right v.val i) hne (hmean _) x, mul_zero]
    simp_rw [hterm]
    simp
  have hce_f : condExpRows ν {i} (fun w ↦ (bggMinRes (symMatrixOfUpper w) z ∅ i i)⁻¹) x =
      -z - ∑ u : {a : Fin N // a ≠ i}, (S i u.val : ℂ) * R' x u u := by
    have hfun : (fun w ↦ (bggMinRes (symMatrixOfUpper w) z ∅ i i)⁻¹) =
        fun w ↦ ((w (upperIdx i i) : ℂ) - z) - Q w := funext hinv_eq
    rw [hfun, condExpRows_sub ν hν {i} ((hasPolyGrowth_coord _).sub (bggPolyGrowth_const z))
      hpg_Q x, condExpRows_sub ν hν {i} (hasPolyGrowth_coord _) (bggPolyGrowth_const z) x,
      condExpRows_coord_eq_zero ν {i} (upperIdx_mem_rowTouchSet_singleton_right i i) (hmean _) x,
      condExpRows_eq_self_of_indep ν {i} (fun _ ↦ z) (fun _ _ _ ↦ rfl) x, hce_Q]
    ring
  rw [fluctProjSet_singleton, hinv_eq x, hce_f, wignerQuadFluct_def,
    symMatrixOfUpper_apply_eq_upperIdx, hQ_eq x]
  ring

/-- Tight linear inductive minor stability: under `8 * (K_max + 1) * Φ ≤ c_m`, removing up to
`K_max` rows/columns preserves `‖G^{(S)}_{ab}‖ ≤ (1 + |S|/(K_max+1)) Φ` (`a ≠ b`) and
`‖G^{(S)}_{aa}‖ ≥ (1 - |S|/(2(K_max+1))) c_m` (`a ∉ S`). -/
theorem norm_minorRes_le_of_good {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) {K_max : ℕ} {Φ c_m : ℝ}
    (hΦ : 0 ≤ Φ) (hcm : 0 < c_m) (hsmall : 8 * ((K_max : ℝ) + 1) * Φ ≤ c_m)
    (hoff : ∀ a b : Fin N, a ≠ b → ‖(A - z • 1)⁻¹ a b‖ ≤ Φ)
    (hdiag : ∀ a : Fin N, c_m ≤ ‖(A - z • 1)⁻¹ a a‖)
    (S : Finset (Fin N)) (hS : S.card ≤ K_max) :
    (∀ a b : Fin N, a ≠ b →
      ‖bggMinRes A z S a b‖ ≤ (1 + (S.card : ℝ) / ((K_max : ℝ) + 1)) * Φ) ∧
    (∀ a : Fin N, a ∉ S →
      (1 - (S.card : ℝ) / (2 * ((K_max : ℝ) + 1))) * c_m ≤ ‖bggMinRes A z S a a‖) := by
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨fun a b hab ↦ ?_, fun a _ ↦ ?_⟩
      · simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, one_mul,
          bgg_minRes_empty hA hz.ne' a b]
        exact hoff a b hab
      · simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, one_mul,
          bgg_minRes_empty hA hz.ne' a a]
        exact hdiag a
  | @insert c S hc ih =>
      have hcard_ins : (insert c S).card = S.card + 1 := Finset.card_insert_of_notMem hc
      have hS_le : S.card ≤ K_max := by omega
      obtain ⟨ih_off, ih_diag⟩ := ih hS_le
      have hK_pos : (0 : ℝ) < (K_max : ℝ) + 1 := by positivity
      have hS_lt : (S.card : ℝ) < (K_max : ℝ) + 1 := by
        have h1 : (S.card : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast hS_le
        linarith
      have hoff_two : ∀ u v : Fin N, u ≠ v → ‖bggMinRes A z S u v‖ ≤ 2 * Φ := fun u v huv ↦ by
        refine (ih_off u v huv).trans ?_
        have hdiv : (S.card : ℝ) / ((K_max : ℝ) + 1) ≤ 1 :=
          (div_le_one hK_pos).mpr hS_lt.le
        nlinarith
      have hcc_ge : c_m / 2 ≤ ‖bggMinRes A z S c c‖ := by
        refine le_trans ?_ (ih_diag c hc)
        have hdiv : (S.card : ℝ) / (2 * ((K_max : ℝ) + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          linarith
        nlinarith
      have hdiff (a b : Fin N) (ha : a ∉ insert c S) (hb : b ∉ insert c S) :
          ‖bggMinRes A z (insert c S) a b - bggMinRes A z S a b‖ ≤ 8 * Φ ^ 2 / c_m := by
        have hac : a ≠ c := fun h ↦ ha (by simp [h])
        have hcb : c ≠ b := fun h ↦ hb (by simp [h])
        rw [norm_sub_rev, minorRes_sub_insert hA hz S hc ha hb, norm_mul, norm_mul, norm_inv]
        have hinv_le : ‖bggMinRes A z S c c‖⁻¹ ≤ (c_m / 2)⁻¹ :=
          inv_anti₀ (by positivity) hcc_ge
        calc ‖bggMinRes A z S a c‖ * ‖bggMinRes A z S c b‖ * ‖bggMinRes A z S c c‖⁻¹
            ≤ (2 * Φ) * (2 * Φ) * (c_m / 2)⁻¹ :=
              mul_le_mul (mul_le_mul (hoff_two a c hac) (hoff_two c b hcb)
                (norm_nonneg _) (by positivity)) hinv_le (by positivity) (by positivity)
          _ = 8 * Φ ^ 2 / c_m := by field_simp [hcm.ne']; ring
      have hstep_off : 8 * Φ ^ 2 / c_m ≤ Φ / ((K_max : ℝ) + 1) := by
        rw [div_le_div_iff₀ hcm hK_pos]
        nlinarith
      have hstep_diag : 8 * Φ ^ 2 / c_m ≤ c_m / (2 * ((K_max : ℝ) + 1)) := by
        rw [div_le_div_iff₀ hcm (by positivity)]
        have hsq : (8 * ((K_max : ℝ) + 1) * Φ) ^ 2 ≤ c_m ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsmall 2
        have hK1 : (1 : ℝ) ≤ (K_max : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K_max]
        have h16 : 16 * ((K_max : ℝ) + 1) * Φ ^ 2 ≤ 64 * ((K_max : ℝ) + 1) ^ 2 * Φ ^ 2 := by
          have : 16 * ((K_max : ℝ) + 1) ≤ 64 * ((K_max : ℝ) + 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right this (sq_nonneg Φ)
        nlinarith
      refine ⟨fun a b hab ↦ ?_, fun a ha ↦ ?_⟩
      · by_cases ha : a ∉ insert c S
        · by_cases hb : b ∉ insert c S
          · have htri : ‖bggMinRes A z (insert c S) a b‖ ≤
                ‖bggMinRes A z S a b‖ + ‖bggMinRes A z (insert c S) a b - bggMinRes A z S a b‖ := by
              have h := norm_add_le (bggMinRes A z S a b)
                (bggMinRes A z (insert c S) a b - bggMinRes A z S a b)
              simpa [add_sub_cancel] using h
            calc ‖bggMinRes A z (insert c S) a b‖
                ≤ (1 + (S.card : ℝ) / ((K_max : ℝ) + 1)) * Φ + Φ / ((K_max : ℝ) + 1) :=
                  htri.trans (add_le_add (ih_off a b hab) ((hdiff a b ha hb).trans hstep_off))
              _ = (1 + ((insert c S).card : ℝ) / ((K_max : ℝ) + 1)) * Φ := by
                  rw [hcard_ins, Nat.cast_add, Nat.cast_one]; ring
          · rw [minorRes_of_mem_right A z a (not_not.mp hb), norm_zero]
            positivity
        · rw [minorRes_of_mem_left A z (not_not.mp ha) b, norm_zero]
          positivity
      · have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
        have htri : ‖bggMinRes A z S a a‖ ≤
            ‖bggMinRes A z (insert c S) a a‖ +
              ‖bggMinRes A z (insert c S) a a - bggMinRes A z S a a‖ := by
          have h := norm_add_le (bggMinRes A z (insert c S) a a)
            (bggMinRes A z S a a - bggMinRes A z (insert c S) a a)
          rw [add_sub_cancel, norm_sub_rev] at h
          exact h
        have h1 := ih_diag a haS
        have h2 := (hdiff a a ha ha).trans hstep_diag
        have hcalc : (1 - ((insert c S).card : ℝ) / (2 * ((K_max : ℝ) + 1))) * c_m =
            (1 - (S.card : ℝ) / (2 * ((K_max : ℝ) + 1))) * c_m -
              c_m / (2 * ((K_max : ℝ) + 1)) := by
          rw [hcard_ins, Nat.cast_add, Nat.cast_one]; ring
        linarith

/-- Uniform off-diagonal minor bound `‖G^{(S)}_{ab}‖ ≤ 2 Φ` for all `|S| ≤ K_max`. -/
theorem norm_minorRes_offDiag_le_two_mul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {K_max : ℕ} {Φ c_m : ℝ}
    (hΦ : 0 ≤ Φ) (hcm : 0 < c_m) (hsmall : 8 * ((K_max : ℝ) + 1) * Φ ≤ c_m)
    (hoff : ∀ a b : Fin N, a ≠ b → ‖(A - z • 1)⁻¹ a b‖ ≤ Φ)
    (hdiag : ∀ a : Fin N, c_m ≤ ‖(A - z • 1)⁻¹ a a‖)
    {S : Finset (Fin N)} (hS : S.card ≤ K_max) {a b : Fin N} (hab : a ≠ b) :
    ‖bggMinRes A z S a b‖ ≤ 2 * Φ := by
  have h1 := (norm_minorRes_le_of_good hA hz hΦ hcm hsmall hoff hdiag S hS).1 a b hab
  have hK_pos : (0 : ℝ) < (K_max : ℝ) + 1 := by positivity
  have hdiv : (S.card : ℝ) / ((K_max : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hK_pos]
    have : (S.card : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast hS
    linarith
  nlinarith

/-- Uniform inverse-diagonal minor bound `‖(G^{(S)}_{aa})⁻¹‖ ≤ 2 / c_m` for all `|S| ≤ K_max`. -/
theorem norm_inv_minorRes_diag_le_two_div {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {K_max : ℕ} {Φ c_m : ℝ}
    (hΦ : 0 ≤ Φ) (hcm : 0 < c_m) (hsmall : 8 * ((K_max : ℝ) + 1) * Φ ≤ c_m)
    (hoff : ∀ a b : Fin N, a ≠ b → ‖(A - z • 1)⁻¹ a b‖ ≤ Φ)
    (hdiag : ∀ a : Fin N, c_m ≤ ‖(A - z • 1)⁻¹ a a‖)
    {S : Finset (Fin N)} (hS : S.card ≤ K_max) {a : Fin N} (ha : a ∉ S) :
    ‖(bggMinRes A z S a a)⁻¹‖ ≤ 2 / c_m := by
  have h1 := (norm_minorRes_le_of_good hA hz hΦ hcm hsmall hoff hdiag S hS).2 a ha
  have hK_pos : (0 : ℝ) < (K_max : ℝ) + 1 := by positivity
  have hdiv : (S.card : ℝ) / (2 * ((K_max : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have : (S.card : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast hS
    linarith
  have hge : c_m / 2 ≤ ‖bggMinRes A z S a a‖ := by nlinarith
  rw [norm_inv]
  exact (inv_anti₀ (by positivity) hge).trans_eq (by field_simp [hcm.ne'])

end FluctuationAndStability

end

end ProbabilityTheory
