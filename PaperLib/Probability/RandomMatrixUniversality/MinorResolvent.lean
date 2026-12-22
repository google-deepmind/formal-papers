module

public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Stability

/-!
# General `T`-Minor Resolvent Identities and Inductive Stability

Under standard Lean axioms, deterministic matrix resolvent infrastructure for the local semicircle
law:

* Principal submatrix `minorMatrix A T`, minor resolvent `minorRes A z T`, and totalized
  `T`-minor resolvent entries `minorResEntry A z T a b`, with outside congruence, symmetry under
  complex-symmetric matrices, entrywise bounds, parameter Lipschitz stability, and continuity.
* General `T`-minor Schur removal (`minorResEntry_insert`), reciprocal diagonal minor removal
  (`inv_minorResEntry_self_insert`), off-diagonal row/column/Schur expansions
  (`minorResEntry_offDiag_row`, `minorResEntry_offDiag_col`, `minorResEntry_offDiag_schur`),
  and reciprocal diagonal Schur formula (`inv_minorResEntry_self`).
* Row, column, and Frobenius Ward identities (`sum_norm_minorResEntry_sq_row`,
  `sum_norm_minorResEntry_sq_col`, `sum_sum_norm_minorResEntry_sq`), `T`-minor trace interlacing
  (`norm_sum_minorResEntry_sub_insert_le_sharp`, `norm_sum_minorResEntry_sub_insert_le`,
  `norm_sum_minorResEntry_sub_le`, `sum_norm_diag_minorResEntry_sub_insert_le`,
  `sum_norm_diag_minorResEntry_sub_union_le`), deterministic Schur ratio bound
  (`sum_norm_div_diag_le`), worst-case reciprocal diagonal bounds (`norm_inv_minorResEntry_self_le`,
  `norm_inv_minorResEntry_self_le_of_opNorm`), and inductive `T`-minor bound propagation
  (`minorResEntry_bounds_of_base`).
-/

public section
noncomputable section

open Complex Matrix
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### General `T`-minor resolvent definitions and algebraic identities -/

section MinorMatrix

variable {n : Type*}

/-- Principal submatrix of `A` obtained by deleting all indices in `T : Finset n`. -/
def minorMatrix (A : Matrix n n ℂ) (T : Finset n) :
    Matrix {a : n // a ∉ T} {a : n // a ∉ T} ℂ :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `ProbabilityTheory.minorMatrix`. -/
theorem minorMatrix_def (A : Matrix n n ℂ) (T : Finset n) :
    minorMatrix A T = A.submatrix Subtype.val Subtype.val := (rfl)

@[simp, grind =] theorem minorMatrix_apply (A : Matrix n n ℂ) (T : Finset n)
    (a b : {x : n // x ∉ T}) : minorMatrix A T a b = A a.val b.val := (rfl)

theorem isHermitian_minorMatrix {A : Matrix n n ℂ} (hA : A.IsHermitian) (T : Finset n) :
    (minorMatrix A T).IsHermitian :=
  hA.submatrix Subtype.val

end MinorMatrix

section MinorResolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Resolvent `(A^{(T)} - z • 1)⁻¹` of the principal minor `minorMatrix A T`. -/
def minorRes (A : Matrix n n ℂ) (z : ℂ) (T : Finset n) :
    Matrix {a : n // a ∉ T} {a : n // a ∉ T} ℂ :=
  (minorMatrix A T - z • 1)⁻¹

/-- Definitional expansion of `ProbabilityTheory.minorRes`. -/
theorem minorRes_def (A : Matrix n n ℂ) (z : ℂ) (T : Finset n) :
    minorRes A z T = (minorMatrix A T - z • 1)⁻¹ := (rfl)

/-- Totalized `(a, b)` entry of the `T`-minor resolvent `G^{(T)}_{ab}(z)`, returning `0` whenever
`a ∈ T` or `b ∈ T`. -/
def minorResEntry (A : Matrix n n ℂ) (z : ℂ) (T : Finset n) (a b : n) : ℂ :=
  if h : a ∉ T ∧ b ∉ T then minorRes A z T ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

/-- Definitional expansion of `ProbabilityTheory.minorResEntry`. -/
theorem minorResEntry_def (A : Matrix n n ℂ) (z : ℂ) (T : Finset n) (a b : n) :
    minorResEntry A z T a b =
      if h : a ∉ T ∧ b ∉ T then minorRes A z T ⟨a, h.1⟩ ⟨b, h.2⟩ else 0 := (rfl)

@[simp, grind =] theorem minorResEntry_of_notMem (A : Matrix n n ℂ) (z : ℂ) (T : Finset n)
    {a b : n} (ha : a ∉ T) (hb : b ∉ T) :
    minorResEntry A z T a b = minorRes A z T ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp [minorResEntry_def, ha, hb]

@[simp, grind =] theorem minorResEntry_of_mem_left (A : Matrix n n ℂ) (z : ℂ) {T : Finset n}
    {a : n} (ha : a ∈ T) (b : n) : minorResEntry A z T a b = 0 := by
  simp [minorResEntry_def, ha]

@[simp, grind =] theorem minorResEntry_of_mem_right (A : Matrix n n ℂ) (z : ℂ) {T : Finset n}
    (a : n) {b : n} (hb : b ∈ T) : minorResEntry A z T a b = 0 := by
  simp [minorResEntry_def, hb]

private lemma inv_sub_smul_one_submatrix_equiv {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (B : Matrix m₂ m₂ ℂ) (z : ℂ) (e : m₁ ≃ m₂) :
    (B.submatrix e e - z • 1)⁻¹ = (B - z • 1)⁻¹.submatrix e e := by
  have hsub : B.submatrix e e - z • (1 : Matrix m₁ m₁ ℂ) = (B - z • 1).submatrix e e := by
    ext i j; simp [Matrix.one_apply]
  rw [hsub, Matrix.inv_submatrix_equiv]

@[grind =] theorem minorResEntry_empty (A : Matrix n n ℂ) (z : ℂ) (a b : n) :
    minorResEntry A z ∅ a b = (A - z • 1)⁻¹ a b := by
  have ha : a ∉ (∅ : Finset n) := Finset.notMem_empty a
  have hb : b ∉ (∅ : Finset n) := Finset.notMem_empty b
  rw [minorResEntry_of_notMem A z ∅ ha hb, minorRes_def, minorMatrix_def]
  let e : {x : n // x ∉ (∅ : Finset n)} ≃ n := Equiv.subtypeUnivEquiv Finset.notMem_empty
  have h := inv_sub_smul_one_submatrix_equiv A z e
  exact congrFun (congrFun h ⟨a, ha⟩) ⟨b, hb⟩

theorem minorResEntry_congr_outside {A B : Matrix n n ℂ} (z : ℂ) (T : Finset n)
    (h : ∀ a b, a ∉ T → b ∉ T → A a b = B a b) (a b : n) :
    minorResEntry A z T a b = minorResEntry B z T a b := by
  have hsub : minorMatrix A T = minorMatrix B T := by
    ext x y; exact h x.val y.val x.property y.property
  simp only [minorResEntry_def, minorRes_def, hsub]

theorem minorResEntry_apply_symm {A : Matrix n n ℂ} (hA : Aᵀ = A) (z : ℂ) (T : Finset n)
    (a b : n) : minorResEntry A z T b a = minorResEntry A z T a b := by
  by_cases ha : a ∉ T
  · by_cases hb : b ∉ T
    · rw [minorResEntry_of_notMem A z T hb ha, minorResEntry_of_notMem A z T ha hb, minorRes_def]
      set M : Matrix {x : n // x ∉ T} {x : n // x ∉ T} ℂ := minorMatrix A T - z • 1
      have hMt : Mᵀ = M := by
        ext x y
        have hxy := congrFun (congrFun hA x.val) y.val
        simp only [M, minorMatrix_def, Matrix.transpose_apply, Matrix.sub_apply,
          Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, eq_comm] at hxy ⊢
        rw [hxy]
      have hinvt : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMt]
      exact congrFun (congrFun hinvt ⟨a, ha⟩) ⟨b, hb⟩
    · have hbT : b ∈ T := not_not.mp hb
      rw [minorResEntry_of_mem_left A z hbT a, minorResEntry_of_mem_right A z a hbT]
  · have haT : a ∈ T := not_not.mp ha
    rw [minorResEntry_of_mem_right A z b haT, minorResEntry_of_mem_left A z haT b]

theorem minorResEntry_transpose_of_transpose_eq {A : Matrix n n ℂ} (hA : Aᵀ = A) (z : ℂ)
    (T : Finset n) : (minorResEntry A z T)ᵀ = minorResEntry A z T := by
  ext a b
  exact minorResEntry_apply_symm hA z T a b

theorem minorResEntry_conjTranspose {A : Matrix n n ℂ} (hA : A.IsHermitian) (z : ℂ)
    (T : Finset n) (a b : n) :
    minorResEntry A (conj z) T a b = star (minorResEntry A z T b a) := by
  by_cases h : a ∉ T ∧ b ∉ T
  · rw [minorResEntry_of_notMem A (conj z) T h.1 h.2,
      minorResEntry_of_notMem A z T h.2 h.1, minorRes_def, minorRes_def]
    have hct := (isHermitian_minorMatrix hA T).conjTranspose_inv_sub_smul_one z
    have hpt := congrFun (congrFun hct ⟨a, h.1⟩) ⟨b, h.2⟩
    simpa [Matrix.conjTranspose_apply] using hpt.symm
  · have h' : ¬ (b ∉ T ∧ a ∉ T) := fun hb ↦ h ⟨hb.2, hb.1⟩
    simp [minorResEntry_def, h, h']

theorem im_minorResEntry_self_pos {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) {T : Finset n} {a : n} (ha : a ∉ T) :
    0 < (minorResEntry A z T a a).im := by
  rw [minorResEntry_of_notMem A z T ha ha, minorRes_def]
  exact (isHermitian_minorMatrix hA T).im_inv_sub_smul_one_apply_self_pos
    (by simpa using hz) ⟨a, ha⟩

theorem minorResEntry_self_ne_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) {T : Finset n} {a : n} (ha : a ∉ T) :
    minorResEntry A z T a a ≠ 0 := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hc : 0 < (minorResEntry A (conj z) T a a).im :=
      im_minorResEntry_self_pos hA (by simpa using neg_pos.mpr hneg) ha
    rw [minorResEntry_conjTranspose hA z T a a] at hc
    exact fun h0 ↦ by simp [h0] at hc
  · exact fun h0 ↦ by have hp := im_minorResEntry_self_pos hA hpos ha; simp [h0] at hp

/-- Entrywise norm bound `‖minorResEntry A z T a b‖ ≤ |z.im|⁻¹` for Hermitian `A` and
`z.im ≠ 0`. -/
theorem norm_minorResEntry_le_abs {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (T : Finset n) (a b : n) : ‖minorResEntry A z T a b‖ ≤ |z.im|⁻¹ := by
  by_cases h : a ∉ T ∧ b ∉ T
  · rw [minorResEntry_of_notMem A z T h.1 h.2, minorRes_def]
    have hop := (isHermitian_minorMatrix hA T).l2_opNorm_inv_sub_smul_one_le (z := z)
      (by simpa using hz)
    rw [RCLike.im_eq_complex_im] at hop
    exact (Matrix.norm_apply_le_l2_opNorm _ ⟨a, h.1⟩ ⟨b, h.2⟩).trans hop
  · simp [minorResEntry_def, h, inv_nonneg.mpr (abs_nonneg z.im)]

theorem norm_minorResEntry_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (T : Finset n) (a b : n) : ‖minorResEntry A z T a b‖ ≤ z.im⁻¹ := by
  simpa [abs_of_pos hz] using norm_minorResEntry_le_abs hA hz.ne' T a b

/-- Spectral-parameter Lipschitz bound for `minorResEntry`:
`‖minorResEntry A z T a b - minorResEntry A w T a b‖ ≤ |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹`. -/
theorem norm_minorResEntry_sub_parameter_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (T : Finset n) (a b : n) :
    ‖minorResEntry A z T a b - minorResEntry A w T a b‖ ≤ |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹ := by
  by_cases h : a ∉ T ∧ b ∉ T
  · rw [minorResEntry_of_notMem A z T h.1 h.2, minorResEntry_of_notMem A w T h.1 h.2,
      minorRes_def, minorRes_def]
    have hst :=
      (isHermitian_minorMatrix hA T).norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter
        (z := z) (w := w) (by simpa using hz) (by simpa using hw)
    exact (Matrix.norm_apply_le_l2_opNorm
      ((minorMatrix A T - z • 1)⁻¹ - (minorMatrix A T - w • 1)⁻¹) ⟨a, h.1⟩ ⟨b, h.2⟩).trans
      (by simpa using hst)
  · simp only [minorResEntry_def, h, ↓reduceDIte, sub_self, norm_zero]
    positivity

/-- Continuity of `x ↦ minorResEntry (A x) z T a b` on any topological space `X` when `A x` is
Hermitian with continuous entries and `z.im ≠ 0`. -/
theorem continuous_minorResEntry {X : Type*} [TopologicalSpace X] {A : X → Matrix n n ℂ}
    (hAherm : ∀ x, (A x).IsHermitian) (hAcont : ∀ i j, Continuous (fun x ↦ A x i j))
    {z : ℂ} (hz : z.im ≠ 0) (T : Finset n) (a b : n) :
    Continuous (fun x ↦ minorResEntry (A x) z T a b) := by
  by_cases h : a ∉ T ∧ b ∉ T
  · refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hrow : ∀ u : {u : n // u ∉ T}, ∀ s : Finset {v : n // v ∉ T},
        Continuous (fun y : X ↦ ∑ v ∈ s, ‖A x u.val v.val - A y u.val v.val‖) := fun u s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert v s hv ih =>
        simp_rw [Finset.sum_insert hv]
        exact Continuous.add (continuous_const.sub (hAcont u.val v.val)).norm ih
    have houter : ∀ s : Finset {u : n // u ∉ T},
        Continuous (fun y : X ↦ ∑ u ∈ s, ∑ v : {v : n // v ∉ T},
          ‖A x u.val v.val - A y u.val v.val‖) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert u s hu ih =>
        simp_rw [Finset.sum_insert hu]
        exact Continuous.add (hrow u Finset.univ) ih
    have hdiff_cont : Continuous (fun y : X ↦
        ∑ u : {u : n // u ∉ T}, ∑ v : {v : n // v ∉ T}, ‖A x u.val v.val - A y u.val v.val‖) :=
      houter Finset.univ
    have hdiff0 : (∑ u : {u : n // u ∉ T}, ∑ v : {v : n // v ∉ T},
        ‖A x u.val v.val - A x u.val v.val‖) = 0 := by simp
    have hnear := Metric.tendsto_nhds.mp (hdiff_cont.continuousAt (x := x))
      (ε * |z.im| ^ 2) (by positivity)
    refine hnear.mono fun y hy ↦ ?_
    have hsum_lt : ∑ u : {u : n // u ∉ T}, ∑ v : {v : n // v ∉ T},
        ‖A x u.val v.val - A y u.val v.val‖ < ε * |z.im| ^ 2 := by
      have hnn : 0 ≤ ∑ u : {u : n // u ∉ T}, ∑ v : {v : n // v ∉ T},
          ‖A x u.val v.val - A y u.val v.val‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp only at hy
      rwa [Real.dist_eq, hdiff0, sub_zero, abs_of_nonneg hnn] at hy
    have hop_le : ‖minorMatrix (A x) T - minorMatrix (A y) T‖ ≤
        ∑ u : {u : n // u ∉ T}, ∑ v : {v : n // v ∉ T}, ‖A x u.val v.val - A y u.val v.val‖ := by
      let D : Matrix {u : n // u ∉ T} {u : n // u ∉ T} ℂ :=
        minorMatrix (A x) T - minorMatrix (A y) T
      change ‖D‖ ≤ ∑ u, ∑ v, ‖D u v‖
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
      have hv_eq : Matrix.toEuclideanCLM (n := {u : n // u ∉ T}) (𝕜 := ℂ) D v =
          WithLp.toLp 2 (D *ᵥ v.ofLp) := rfl
      rw [hv_eq]
      calc ‖WithLp.toLp 2 (D *ᵥ v.ofLp)‖
          ≤ ∑ u, ‖(D *ᵥ v.ofLp) u‖ := by
            have hsq : ‖WithLp.toLp 2 (D *ᵥ v.ofLp)‖ ^ 2 ≤
                (∑ u, ‖(D *ᵥ v.ofLp) u‖) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.sum_sq_le_sq_sum_of_nonneg fun u _ ↦ norm_nonneg _
            exact (sq_le_sq₀ (norm_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp hsq
        _ ≤ ∑ u, ∑ w, ‖D u w‖ * ‖v.ofLp w‖ := Finset.sum_le_sum fun u _ ↦ by
            rw [Matrix.mulVec, dotProduct]
            exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
        _ ≤ ∑ u, ∑ w, ‖D u w‖ * ‖v‖ := Finset.sum_le_sum fun u _ ↦
            Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (by
              have hb : ‖v.ofLp w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                exact Finset.single_le_sum (fun c _ ↦ sq_nonneg ‖v.ofLp c‖) (Finset.mem_univ w)
              exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hb) (norm_nonneg _)
        _ = (∑ u, ∑ w, ‖D u w‖) * ‖v‖ := by simp_rw [← Finset.sum_mul]
    have hlip :=
      (isHermitian_minorMatrix (hAherm y) T).norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_matrix
        (isHermitian_minorMatrix (hAherm x) T) (z := z) (by simpa using hz)
    have hpt : ‖minorResEntry (A y) z T a b - minorResEntry (A x) z T a b‖ ≤
        |z.im|⁻¹ * ‖minorMatrix (A x) T - minorMatrix (A y) T‖ * |z.im|⁻¹ := by
      rw [minorResEntry_of_notMem (A y) z T h.1 h.2, minorResEntry_of_notMem (A x) z T h.1 h.2,
        minorRes_def, minorRes_def]
      exact (Matrix.norm_apply_le_l2_opNorm
        ((minorMatrix (A y) T - z • 1)⁻¹ - (minorMatrix (A x) T - z • 1)⁻¹)
        ⟨a, h.1⟩ ⟨b, h.2⟩).trans (by simpa using hlip)
    rw [dist_eq_norm]
    have him_pos : 0 < |z.im| := abs_pos.mpr hz
    have hinv_pos : 0 < |z.im|⁻¹ := inv_pos.mpr him_pos
    calc ‖minorResEntry (A y) z T a b - minorResEntry (A x) z T a b‖
        ≤ |z.im|⁻¹ * ‖minorMatrix (A x) T - minorMatrix (A y) T‖ * |z.im|⁻¹ := hpt
      _ ≤ |z.im|⁻¹ * (∑ u : {u : n // u ∉ T}, ∑ v : {v : n // v ∉ T},
            ‖A x u.val v.val - A y u.val v.val‖) * |z.im|⁻¹ := by gcongr
      _ < |z.im|⁻¹ * (ε * |z.im| ^ 2) * |z.im|⁻¹ :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsum_lt hinv_pos) hinv_pos
      _ = ε := by field_simp [him_pos.ne']
  · simp only [minorResEntry_def, h, ↓reduceDIte]
    exact continuous_const

/-! #### Single-index off-diagonal and Schur minor identities for Hermitian matrices -/

private lemma offDiag_row_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : m)
    (k : {x : m // x ≠ i}) :
    (B - z • 1)⁻¹ i k.val = -((B - z • 1)⁻¹ i i) *
      (star (fun a : {x : m // x ≠ i} ↦ B a.val i) ᵥ*
        ((B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val) - z • 1)⁻¹) k := by
  let R : Matrix m m ℂ := (B - z • 1)⁻¹
  let B' : Matrix {x // x ≠ i} {x // x ≠ i} ℂ := B.submatrix Subtype.val Subtype.val
  let M' : Matrix {x // x ≠ i} {x // x ≠ i} ℂ := B' - z • 1
  let R' : Matrix {x // x ≠ i} {x // x ≠ i} ℂ := M'⁻¹
  let a : {x // x ≠ i} → ℂ := fun x ↦ B x.val i
  let v : {x // x ≠ i} → ℂ := fun l ↦ R i l.val
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hB.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hB' : B'.IsHermitian := hB.submatrix (Subtype.val : {x // x ≠ i} → m)
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp
    (hB'.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hmul_left : R * (B - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu
  have hinv_right : M' * R' = 1 := Matrix.mul_nonsing_inv _ hu'
  have hsys : v ᵥ* M' = -(R i i • star a) := by
    ext j
    have hm := congrFun (congrFun hmul_left i) j.val
    rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hm
    have hsum_eq : ∑ l ∈ Finset.univ.erase i, R i l * (B - z • 1) l j.val =
        ∑ l : {x // x ≠ i}, v l * M' l j := by
      refine Finset.sum_bij (fun l hl ↦ ⟨l, (Finset.mem_erase.mp hl).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun l _ ↦ ⟨l.val, Finset.mem_erase.mpr ⟨l.property, Finset.mem_univ _⟩, rfl⟩)
        (fun l _ ↦ ?_)
      simp [v, M', B', Matrix.one_apply, Subtype.ext_iff]
    rw [hsum_eq, show (1 : Matrix m m ℂ) i j.val = 0 by simp [j.property.symm],
      show (B - z • 1) i j.val = star (a j) by
        simp [a, j.property.symm, ← hB.apply i j.val]] at hm
    change ∑ l : {x // x ≠ i}, v l * M' l j = -(R i i * star (a j))
    linear_combination hm
  have hrow : v = -(R i i • (star a ᵥ* R')) := by
    have h1 : v = v ᵥ* (M' * R') := by rw [hinv_right, Matrix.vecMul_one]
    have h2 : v ᵥ* (M' * R') = (v ᵥ* M') ᵥ* R' := (Matrix.vecMul_vecMul v M' R').symm
    rw [h1, h2, hsys, Matrix.neg_vecMul, Matrix.smul_vecMul]
  simpa [v, R, R', M', B', a, smul_eq_mul, neg_mul] using congrFun hrow k

private lemma offDiag_col_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : m)
    (j : {x : m // x ≠ i}) :
    (B - z • 1)⁻¹ j.val i = -((B - z • 1)⁻¹ i i) *
      (((B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val) - z • 1)⁻¹ *ᵥ
        fun a : {x : m // x ≠ i} ↦ B a.val i) j := by
  have hzc : (conj z).im ≠ 0 := by simpa using hz
  have hrow := offDiag_row_mulVec hB hzc i j
  have hct := hB.conjTranspose_inv_sub_smul_one z
  have hB' : (B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val).IsHermitian :=
    hB.submatrix (Subtype.val : {x // x ≠ i} → m)
  have hct' := hB'.conjTranspose_inv_sub_smul_one z
  have hji : (B - z • 1)⁻¹ j.val i = star ((B - conj z • 1)⁻¹ i j.val) := by
    have hpt := congrFun (congrFun hct i) j.val
    simpa [Matrix.conjTranspose_apply] using congrArg star hpt
  have hii : (B - z • 1)⁻¹ i i = star ((B - conj z • 1)⁻¹ i i) := by
    have hpt := congrFun (congrFun hct i) i
    simpa [Matrix.conjTranspose_apply] using congrArg star hpt
  rw [hji, hrow, star_mul, star_neg, ← hii, mul_comm, neg_mul, neg_mul]
  congr 2
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpt' := congrFun (congrFun hct' l) j
  have hR' : ((B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val - z • 1)⁻¹) j l =
      star ((B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val - conj z • 1)⁻¹ l j) := by
    simpa [Matrix.conjTranspose_apply] using congrArg star hpt'
  rw [hR', mul_comm]

private lemma inv_sub_smul_one_apply_minor_ratio {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : m)
    (j k : {x : m // x ≠ i}) :
    (B - z • 1)⁻¹ j.val k.val =
      ((B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val) - z • 1)⁻¹ j k +
        (B - z • 1)⁻¹ j.val i * (B - z • 1)⁻¹ i k.val / (B - z • 1)⁻¹ i i := by
  have hii_ne : (B - z • 1)⁻¹ i i ≠ 0 := by
    have h := minorResEntry_self_ne_zero hB hz (T := ∅) (a := i) (Finset.notMem_empty i)
    rwa [minorResEntry_empty] at h
  rw [hB.inv_sub_smul_one_apply_minor hz i j k, offDiag_col_mulVec hB hz i j,
    offDiag_row_mulVec hB hz i k]
  congr 1
  field_simp [hii_ne]

/-- **General `T`-minor Schur removal identity**:
`G^{(T)}_{ab} = G^{(T ∪ {k})}_{ab} + G^{(T)}_{ak} G^{(T)}_{kb} / G^{(T)}_{kk}`. -/
theorem minorResEntry_insert {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    {T : Finset n} {k a b : n} (hk : k ∉ T) (ha : a ∉ insert k T) (hb : b ∉ insert k T) :
    minorResEntry A z T a b =
      minorResEntry A z (insert k T) a b +
        minorResEntry A z T a k * minorResEntry A z T k b / minorResEntry A z T k k := by
  have haT : a ∉ T := fun h ↦ ha (Finset.mem_insert_of_mem h)
  have hbT : b ∉ T := fun h ↦ hb (Finset.mem_insert_of_mem h)
  have hak : a ≠ k := fun h ↦ ha (h ▸ Finset.mem_insert_self k T)
  have hbk : b ≠ k := fun h ↦ hb (h ▸ Finset.mem_insert_self k T)
  rw [minorResEntry_of_notMem A z T haT hbT,
    minorResEntry_of_notMem A z (insert k T) ha hb,
    minorResEntry_of_notMem A z T haT hk,
    minorResEntry_of_notMem A z T hk hbT,
    minorResEntry_of_notMem A z T hk hk, minorRes_def, minorRes_def]
  have h := inv_sub_smul_one_apply_minor_ratio (isHermitian_minorMatrix hA T) hz
    ⟨k, hk⟩ ⟨⟨a, haT⟩, fun heq ↦ hak (congrArg Subtype.val heq)⟩
    ⟨⟨b, hbT⟩, fun heq ↦ hbk (congrArg Subtype.val heq)⟩
  rw [h]; congr 1
  let e : {x : {y : n // y ∉ T} // x ≠ ⟨k, hk⟩} ≃ {y : n // y ∉ insert k T} :=
    { toFun := fun x ↦ ⟨x.val.val, by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun hxk ↦ x.property (Subtype.ext hxk), x.val.property⟩⟩
      invFun := fun y ↦ ⟨⟨y.val, fun hyT ↦ y.property (Finset.mem_insert_of_mem hyT)⟩,
        fun heq ↦ y.property ((congrArg Subtype.val heq) ▸ Finset.mem_insert_self k T)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (minorMatrix A T).submatrix Subtype.val Subtype.val =
      (minorMatrix A (insert k T)).submatrix e e := by
    ext x y; rfl
  rw [hsub, inv_sub_smul_one_submatrix_equiv (minorMatrix A (insert k T)) z e]
  rfl

/-- **Reciprocal diagonal minor removal identity**:
`(G^{(T)}_{aa})⁻¹ = (G^{(T ∪ {k})}_{aa})⁻¹ -
  G^{(T)}_{ak} G^{(T)}_{ka} / (G^{(T)}_{aa} G^{(T ∪ {k})}_{aa} G^{(T)}_{kk})`. -/
theorem inv_minorResEntry_self_insert {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) {T : Finset n} {k a : n} (hk : k ∉ T) (ha : a ∉ insert k T) :
    (minorResEntry A z T a a)⁻¹ =
      (minorResEntry A z (insert k T) a a)⁻¹ -
        minorResEntry A z T a k * minorResEntry A z T k a /
          (minorResEntry A z T a a * minorResEntry A z (insert k T) a a *
            minorResEntry A z T k k) := by
  have haT : a ∉ T := fun h ↦ ha (Finset.mem_insert_of_mem h)
  have h1 := minorResEntry_self_ne_zero hA hz haT
  have h2 := minorResEntry_self_ne_zero hA hz ha
  have h3 := minorResEntry_self_ne_zero hA hz hk
  have hins := minorResEntry_insert hA hz hk ha ha
  have hins' : minorResEntry A z T a a * minorResEntry A z T k k =
      minorResEntry A z (insert k T) a a * minorResEntry A z T k k +
        minorResEntry A z T a k * minorResEntry A z T k a := by
    have h := congrArg (· * minorResEntry A z T k k) hins
    simpa only [add_mul, div_mul_cancel₀ _ h3] using h
  field_simp [h1, h2, h3]
  linear_combination -hins'

/-- **Off-diagonal row expansion for general `T`-minor**:
`G^{(T)}_{ab} = - G^{(T)}_{aa} ∑_{k ∉ insert a T} A_{ak} G^{(insert a T)}_{kb}`. -/
theorem minorResEntry_offDiag_row {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    {T : Finset n} {a b : n} (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b) :
    minorResEntry A z T a b = -minorResEntry A z T a a *
      ∑ k ∈ Finset.univ.filter (· ∉ insert a T),
        A a k * minorResEntry A z (insert a T) k b := by
  have hb' : b ∉ insert a T := by simp [Finset.mem_insert, hab.symm, hb]
  rw [minorResEntry_of_notMem A z T ha hb, minorResEntry_of_notMem A z T ha ha, minorRes_def]
  have h := offDiag_row_mulVec (isHermitian_minorMatrix hA T) hz ⟨a, ha⟩
    ⟨⟨b, hb⟩, fun heq ↦ hab (congrArg Subtype.val heq).symm⟩
  rw [h]; congr 1
  let e : {x : {y : n // y ∉ T} // x ≠ ⟨a, ha⟩} ≃ {y : n // y ∉ insert a T} :=
    { toFun := fun x ↦ ⟨x.val.val, by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun hxa ↦ x.property (Subtype.ext hxa), x.val.property⟩⟩
      invFun := fun y ↦ ⟨⟨y.val, fun hyT ↦ y.property (Finset.mem_insert_of_mem hyT)⟩,
        fun heq ↦ y.property ((congrArg Subtype.val heq) ▸ Finset.mem_insert_self a T)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (minorMatrix A T).submatrix Subtype.val Subtype.val =
      (minorMatrix A (insert a T)).submatrix e e := by ext x y; rfl
  simp only [Matrix.vecMul, dotProduct, Pi.star_apply, hsub,
    inv_sub_smul_one_submatrix_equiv (minorMatrix A (insert a T)) z e, Matrix.submatrix_apply]
  refine Finset.sum_bij (fun x _ ↦ x.val.val)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e x).property⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext heq))
    (fun k hk ↦ ⟨e.symm ⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ ?_)
  have hx' : x.val.val ∉ insert a T := (e x).property
  rw [minorMatrix_apply, minorResEntry_of_notMem A z (insert a T) hx' hb', minorRes_def]
  have hstar : star (A x.val.val a) = A a x.val.val := by simpa using hA.apply a x.val.val
  rw [hstar]; rfl

/-- **Off-diagonal column expansion for general `T`-minor**:
`G^{(T)}_{ab} = - G^{(T)}_{bb} ∑_{k ∉ insert b T} G^{(insert b T)}_{ak} A_{kb}`. -/
theorem minorResEntry_offDiag_col {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    {T : Finset n} {a b : n} (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b) :
    minorResEntry A z T a b = -minorResEntry A z T b b *
      ∑ k ∈ Finset.univ.filter (· ∉ insert b T),
        minorResEntry A z (insert b T) a k * A k b := by
  have hzc : (conj z).im ≠ 0 := by simpa using hz
  have hrow := minorResEntry_offDiag_row hA hzc hb ha hab.symm
  calc minorResEntry A z T a b
      = star (minorResEntry A (conj z) T b a) := by
        rw [minorResEntry_conjTranspose hA z T b a, star_star]
    _ = star (-minorResEntry A (conj z) T b b *
          ∑ k ∈ Finset.univ.filter (· ∉ insert b T),
            A b k * minorResEntry A (conj z) (insert b T) k a) := by rw [hrow]
    _ = -minorResEntry A z T b b *
          ∑ k ∈ Finset.univ.filter (· ∉ insert b T),
            minorResEntry A z (insert b T) a k * A k b := by
        simp only [star_mul, star_neg, star_sum]
        have hbb : star (minorResEntry A (conj z) T b b) = minorResEntry A z T b b := by
          rw [minorResEntry_conjTranspose hA z T b b, star_star]
        rw [mul_comm, hbb]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkstar : star (A b k) = A k b := by simpa using hA.apply k b
        rw [hkstar, minorResEntry_conjTranspose hA z (insert b T) k a, star_star]

/-- **Off-diagonal Schur complement for general `T`-minor**:
`G^{(T)}_{ab} = - G^{(T)}_{aa} G^{(insert a T)}_{bb}
  (A_{ab} - ∑_{k, l ∉ insert b (insert a T)} A_{ak} G^{(insert b (insert a T))}_{kl} A_{lb})`. -/
theorem minorResEntry_offDiag_schur {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) {T : Finset n} {a b : n} (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b) :
    minorResEntry A z T a b = -minorResEntry A z T a a * minorResEntry A z (insert a T) b b *
      (A a b -
        ∑ k ∈ Finset.univ.filter (· ∉ insert b (insert a T)),
          ∑ l ∈ Finset.univ.filter (· ∉ insert b (insert a T)),
            A a k * minorResEntry A z (insert b (insert a T)) k l * A l b) := by
  have hb' : b ∉ insert a T := by simp [Finset.mem_insert, hab.symm, hb]
  rw [minorResEntry_offDiag_row hA hz ha hb hab]
  have hmem_b : b ∈ Finset.univ.filter (fun x : n ↦ x ∉ insert a T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩
  rw [← Finset.add_sum_erase _ _ hmem_b]
  have herase : (Finset.univ.filter (fun x : n ↦ x ∉ insert a T)).erase b =
      Finset.univ.filter (fun x : n ↦ x ∉ insert b (insert a T)) := by
    ext x; simp [Finset.mem_insert]
  rw [herase]
  have hsum_eq :
      ∑ k ∈ Finset.univ.filter (· ∉ insert b (insert a T)),
        A a k * minorResEntry A z (insert a T) k b =
      -minorResEntry A z (insert a T) b b *
        ∑ k ∈ Finset.univ.filter (· ∉ insert b (insert a T)),
          ∑ l ∈ Finset.univ.filter (· ∉ insert b (insert a T)),
            A a k * minorResEntry A z (insert b (insert a T)) k l * A l b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ∉ insert a T := by
      have := (Finset.mem_filter.mp hk).2
      exact fun hmem ↦ this (Finset.mem_insert_of_mem hmem)
    have hkb : k ≠ b := fun h ↦
      (Finset.mem_filter.mp hk).2 (by rw [h]; exact Finset.mem_insert_self b _)
    rw [minorResEntry_offDiag_col hA hz hk' hb' hkb, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hsum_eq]; ring

/-- **Schur reciprocal diagonal formula for general `T`-minor**:
`(G^{(T)}_{aa})⁻¹ = A_{aa} - z -
  ∑_{k, l ∉ insert a T} star (A_{ka}) G^{(insert a T)}_{kl} A_{la}`. -/
theorem inv_minorResEntry_self {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    {T : Finset n} {a : n} (ha : a ∉ T) :
    (minorResEntry A z T a a)⁻¹ = A a a - z -
      ∑ k ∈ Finset.univ.filter (· ∉ insert a T),
        ∑ l ∈ Finset.univ.filter (· ∉ insert a T),
          star (A k a) * minorResEntry A z (insert a T) k l * A l a := by
  rw [minorResEntry_of_notMem A z T ha ha, minorRes_def,
    (isHermitian_minorMatrix hA T).inv_inv_sub_smul_one_apply_self (by simpa using hz) ⟨a, ha⟩,
    Matrix.minorResolvent_def, minorMatrix_apply]
  congr 1
  let e : {x : {y : n // y ∉ T} // x ≠ ⟨a, ha⟩} ≃ {y : n // y ∉ insert a T} :=
    { toFun := fun x ↦ ⟨x.val.val, by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun hxa ↦ x.property (Subtype.ext hxa), x.val.property⟩⟩
      invFun := fun y ↦ ⟨⟨y.val, fun hyT ↦ y.property (Finset.mem_insert_of_mem hyT)⟩,
        fun heq ↦ y.property ((congrArg Subtype.val heq) ▸ Finset.mem_insert_self a T)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (minorMatrix A T).submatrix Subtype.val Subtype.val =
      (minorMatrix A (insert a T)).submatrix e e := by ext x y; rfl
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hsub,
    inv_sub_smul_one_submatrix_equiv (minorMatrix A (insert a T)) z e, Matrix.submatrix_apply,
    Finset.mul_sum]
  refine Finset.sum_bij (fun x _ ↦ x.val.val)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e x).property⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext heq))
    (fun k hk ↦ ⟨e.symm ⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ ?_)
  refine Finset.sum_bij (fun y _ ↦ y.val.val)
    (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e y).property⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext heq))
    (fun l hl ↦ ⟨e.symm ⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
    (fun y _ ↦ ?_)
  have hx' : x.val.val ∉ insert a T := (e x).property
  have hy' : y.val.val ∉ insert a T := (e y).property
  rw [minorMatrix_apply, minorMatrix_apply, minorResEntry_of_notMem A z (insert a T) hx' hy',
    minorRes_def]
  change star (A x.val.val a) * ((minorMatrix A (insert a T) -
      z • 1)⁻¹ (e x) (e y) * A y.val.val a) =
    star (A x.val.val a) * (minorMatrix A (insert a T) - z • 1)⁻¹ (e x) (e y) * A y.val.val a
  ring

/-! #### Ward identities, trace interlacing, and deterministic Schur bounds -/

/-- Column Ward identity `∑ k, ‖G^{(T)}_{kb}‖² = Im G^{(T)}_{bb} / z.im`. -/
theorem sum_norm_minorResEntry_sq_col {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (T : Finset n) {b : n} (hb : b ∉ T) :
    ∑ k : n, ‖minorResEntry A z T k b‖ ^ 2 = (minorResEntry A z T b b).im / z.im := by
  have hward := (isHermitian_minorMatrix hA T).im_star_dotProduct_inv_sub_smul_one_mulVec
    hz.ne' (Pi.single ⟨b, hb⟩ (1 : ℂ))
  have hlhs : (star (Pi.single (⟨b, hb⟩ : {x : n // x ∉ T}) (1 : ℂ)) ⬝ᵥ
      ((minorMatrix A T - z • 1)⁻¹ *ᵥ Pi.single ⟨b, hb⟩ (1 : ℂ))) =
      minorResEntry A z T b b := by
    rw [minorResEntry_of_notMem A z T hb hb, minorRes_def]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hcol (k : {x : n // x ∉ T}) :
      ((minorMatrix A T - z • 1)⁻¹ *ᵥ Pi.single ⟨b, hb⟩ (1 : ℂ)) k =
        minorResEntry A z T k.val b := by
    rw [minorResEntry_of_notMem A z T k.property hb, minorRes_def]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs] at hward
  simp_rw [hcol] at hward
  have hsum : ∑ k : n, ‖minorResEntry A z T k b‖ ^ 2 =
      ∑ k : {x : n // x ∉ T}, ‖minorResEntry A z T k.val b‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ T)))]
    · refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun k _ ↦ ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.property⟩, rfl⟩)
            (fun _ _ ↦ rfl)
    · intro k _ hk
      have hkT : k ∈ T := not_not.mp (by simpa using hk)
      simp [minorResEntry_of_mem_left A z hkT b]
  rw [hsum, eq_div_iff hz.ne', mul_comm, ← hward]

/-- Row Ward identity off `T`: for `a ∉ T`,
`∑ b, ‖G^{(T)}_{ab}‖² = Im G^{(T)}_{aa} / z.im`. -/
theorem sum_norm_minorResEntry_sq_row_of_notMem {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) (T : Finset n) {a : n} (ha : a ∉ T) :
    ∑ b : n, ‖minorResEntry A z T a b‖ ^ 2 = (minorResEntry A z T a a).im / z.im := by
  have hward := (isHermitian_minorMatrix hA T).sum_norm_inv_sub_smul_one_apply_sq (z := z)
    (by simpa using hz) ⟨a, ha⟩
  simp only [RCLike.im_eq_complex_im] at hward
  rw [minorResEntry_of_notMem A z T ha ha, minorRes_def, ← hward]
  have hsum : ∑ b : n, ‖minorResEntry A z T a b‖ ^ 2 =
      ∑ b ∈ Finset.univ.filter (· ∉ T), ‖minorResEntry A z T a b‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ ?_
    have hbT : b ∈ T := by simpa using hb
    simp [minorResEntry_of_mem_right A z a hbT]
  rw [hsum]
  refine Finset.sum_bij (fun b hb ↦ ⟨b, (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun b _ ↦ ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩) fun b hb ↦ ?_
  rw [minorResEntry_of_notMem A z T ha (Finset.mem_filter.mp hb).2, minorRes_def]

/-- Row Ward identity `∑ b, ‖G^{(T)}_{ab}‖² = Im G^{(T)}_{aa} / z.im`. -/
theorem sum_norm_minorResEntry_sq_row {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) (T : Finset n) (a : n) :
    ∑ b : n, ‖minorResEntry A z T a b‖ ^ 2 = (minorResEntry A z T a a).im / z.im := by
  by_cases ha : a ∉ T
  · exact sum_norm_minorResEntry_sq_row_of_notMem hA hz T ha
  · have haT : a ∈ T := not_not.mp ha
    rw [minorResEntry_of_mem_left A z haT a, Complex.zero_im, zero_div]
    exact Finset.sum_eq_zero fun b _ ↦ by simp [minorResEntry_of_mem_left A z haT b]

/-- Frobenius Ward identity `∑ a, ∑ b, ‖G^{(T)}_{ab}‖² = (∑ b, Im G^{(T)}_{bb}) / z.im`. -/
theorem sum_sum_norm_minorResEntry_sq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (T : Finset n) :
    ∑ a : n, ∑ b : n, ‖minorResEntry A z T a b‖ ^ 2 =
      (∑ b : n, (minorResEntry A z T b b).im) / z.im := by
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∉ T
  · exact sum_norm_minorResEntry_sq_col hA hz T hb
  · have hbT : b ∈ T := not_not.mp hb
    simp [minorResEntry_of_mem_right A z _ hbT]

private lemma sum_minorResEntry_diag_eq_trace (A : Matrix n n ℂ) (z : ℂ) (T : Finset n) :
    ∑ a : n, minorResEntry A z T a a = (minorRes A z T).trace := by
  rw [Matrix.trace, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ T)))]
  · refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun a _ ↦ ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩, rfl⟩)
      (fun a ha ↦ by simp [minorResEntry_of_notMem, (Finset.mem_filter.mp ha).2])
  · intro a _ ha
    have haT : a ∈ T := not_not.mp (by simpa using ha)
    simp [minorResEntry_of_mem_left A z haT a]

private lemma sum_minorResEntry_insert_diag_eq_trace (A : Matrix n n ℂ) (z : ℂ)
    {T : Finset n} {k : n} (hk : k ∉ T) :
    ∑ a : n, minorResEntry A z (insert k T) a a =
      (((minorMatrix A T).submatrix Subtype.val Subtype.val :
        Matrix {x : {y : n // y ∉ T} // x ≠ ⟨k, hk⟩}
          {x : {y : n // y ∉ T} // x ≠ ⟨k, hk⟩} ℂ) - z • 1)⁻¹.trace := by
  let e : {x : {y : n // y ∉ T} // x ≠ ⟨k, hk⟩} ≃ {y : n // y ∉ insert k T} :=
    { toFun := fun x ↦ ⟨x.val.val, by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun hxk ↦ x.property (Subtype.ext hxk), x.val.property⟩⟩
      invFun := fun y ↦ ⟨⟨y.val, fun hyT ↦ y.property (Finset.mem_insert_of_mem hyT)⟩,
        fun heq ↦ y.property ((congrArg Subtype.val heq) ▸ Finset.mem_insert_self k T)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (minorMatrix A T).submatrix Subtype.val Subtype.val =
      (minorMatrix A (insert k T)).submatrix e e := by ext x y; rfl
  rw [hsub, inv_sub_smul_one_submatrix_equiv (minorMatrix A (insert k T)) z e, Matrix.trace]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ insert k T)))]
  · refine Finset.sum_bij (fun a ha ↦ e.symm ⟨a, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.symm.injective heq))
      (fun x _ ↦ ⟨(e x).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e x).property⟩, by simp⟩)
      (fun a ha ↦ by
        have ha' : a ∉ insert k T := (Finset.mem_filter.mp ha).2
        simp [minorResEntry_of_notMem A z (insert k T) ha' ha', minorRes_def])
  · intro a _ ha
    have haI : a ∈ insert k T := not_not.mp (by simpa using ha)
    simp [minorResEntry_of_mem_left A z haI a]

/-- **Sharp single-index trace interlacing** for `minorResEntry`:
`‖∑ j, G^{(T)}_{jj} - ∑ j, G^{(insert i T)}_{jj}‖ ≤`
`  ‖G^{(T)}_{ii}‖ * (1 + (∑ a, ∑ b, A_{ia} G^{(insert i T)}_{ab} A_{bi}).im / z.im)`. -/
theorem norm_sum_minorResEntry_sub_insert_le_sharp {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (T : Finset n) {i : n} (hi : i ∉ T) :
    ‖(∑ j : n, minorResEntry A z T j j) - ∑ j : n, minorResEntry A z (insert i T) j j‖ ≤
      ‖minorResEntry A z T i i‖ *
        (1 + (∑ a : n, ∑ b : n, A i a * minorResEntry A z (insert i T) a b * A b i).im /
          z.im) := by
  let AT := minorMatrix A T
  have hAT : AT.IsHermitian := isHermitian_minorMatrix hA T
  rw [sum_minorResEntry_diag_eq_trace A z T, sum_minorResEntry_insert_diag_eq_trace A z hi,
    minorRes_def, hAT.trace_inv_sub_smul_one_sub_minor hz.ne' ⟨i, hi⟩, norm_mul,
    ← minorRes_def, ← minorResEntry_of_notMem A z T hi hi]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := hAT.norm_one_add_star_dotProduct_minor_sq_le hz.ne' ⟨i, hi⟩
  have h2 := hAT.im_neg_inv_inv_sub_smul_one_apply_self hz.ne' ⟨i, hi⟩
  have hinv_eq := inv_minorResEntry_self hA hz.ne' hi
  have hsum_filt :
      ∑ a ∈ Finset.univ.filter (· ∉ insert i T), ∑ b ∈ Finset.univ.filter (· ∉ insert i T),
        star (A a i) * minorResEntry A z (insert i T) a b * A b i =
      ∑ a : n, ∑ b : n, A i a * minorResEntry A z (insert i T) a b * A b i := by
    have houter :
        ∑ a ∈ Finset.univ.filter (· ∉ insert i T), ∑ b ∈ Finset.univ.filter (· ∉ insert i T),
          star (A a i) * minorResEntry A z (insert i T) a b * A b i =
        ∑ a ∈ Finset.univ.filter (· ∉ insert i T), ∑ b : n,
          star (A a i) * minorResEntry A z (insert i T) a b * A b i := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ ?_
      have hbT : b ∈ insert i T := not_not.mp (by simpa using hb)
      simp [minorResEntry_of_mem_right A z a hbT]
    rw [houter]
    have hfull :
        ∑ a ∈ Finset.univ.filter (· ∉ insert i T), ∑ b : n,
          star (A a i) * minorResEntry A z (insert i T) a b * A b i =
        ∑ a : n, ∑ b : n, star (A a i) * minorResEntry A z (insert i T) a b * A b i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
      have haT : a ∈ insert i T := not_not.mp (by simpa using ha)
      exact Finset.sum_eq_zero fun b _ ↦ by simp [minorResEntry_of_mem_left A z haT b]
    rw [hfull]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hstar : star (A a i) = A i a := by simpa using hA.apply i a
    rw [hstar]
  have hAii_im : (A i i).im = 0 := by simpa [Complex.conj_eq_iff_im] using hA.apply i i
  have him_eq : (-((AT - z • 1)⁻¹ ⟨i, hi⟩ ⟨i, hi⟩)⁻¹).im =
      z.im + (∑ a : n, ∑ b : n, A i a * minorResEntry A z (insert i T) a b * A b i).im := by
    rw [← minorRes_def, ← minorResEntry_of_notMem A z T hi hi, hinv_eq, hsum_filt]
    simp [hAii_im]; ring
  have hsum_eq : 1 + ∑ j : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩},
      ‖(((AT.submatrix (↑) (↑) - z • 1)⁻¹) *ᵥ
        fun a : {x : {b : n // b ∉ T} // x ≠ ⟨i, hi⟩} ↦ AT a.val ⟨i, hi⟩) j‖ ^ 2 =
      1 + (∑ a : n, ∑ b : n, A i a * minorResEntry A z (insert i T) a b * A b i).im / z.im := by
    rw [him_eq] at h2
    field_simp [hz.ne']
    linarith
  exact h1.trans_eq hsum_eq

/-- Single-index trace interlacing for `minorResEntry`:
`‖(∑ a, G^{(T)}_{aa}) - ∑ a, G^{(insert k T)}_{aa}‖ ≤ z.im⁻¹`. -/
theorem norm_sum_minorResEntry_sub_insert_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (T : Finset n) {k : n} (hk : k ∉ T) :
    ‖(∑ a : n, minorResEntry A z T a a) - ∑ a : n, minorResEntry A z (insert k T) a a‖ ≤
      z.im⁻¹ := by
  rw [sum_minorResEntry_diag_eq_trace A z T, sum_minorResEntry_insert_diag_eq_trace A z hk,
    minorRes_def]
  exact (isHermitian_minorMatrix hA T).norm_trace_inv_sub_smul_one_sub_minor_le hz ⟨k, hk⟩

/-- General `T`-minor trace interlacing: `‖∑ a, G_{aa} - ∑ a, G^{(T)}_{aa}‖ ≤ |T| / z.im`. -/
theorem norm_sum_minorResEntry_sub_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (T : Finset n) :
    ‖(∑ a : n, (A - z • 1)⁻¹ a a) - ∑ a : n, minorResEntry A z T a a‖ ≤ (T.card : ℝ) / z.im := by
  induction T using Finset.induction with
  | empty =>
    simp only [minorResEntry_empty, sub_self, norm_zero, Finset.card_empty, Nat.cast_zero,
      zero_div, le_refl]
  | insert k S hk ih =>
    have hstep := norm_sum_minorResEntry_sub_insert_le hA hz S hk
    have hsplit : (∑ a : n, (A - z • 1)⁻¹ a a) - ∑ a : n, minorResEntry A z (insert k S) a a =
        ((∑ a : n, (A - z • 1)⁻¹ a a) - ∑ a : n, minorResEntry A z S a a) +
          ((∑ a : n, minorResEntry A z S a a) - ∑ a : n, minorResEntry A z (insert k S) a a) := by
      ring
    rw [hsplit, Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one, add_div, one_div]
    exact (norm_add_le _ _).trans (add_le_add ih hstep)

/-- Deterministic Ward-identity `ℓ¹` diagonal trace-minor difference bound:
`∑_{k ∉ insert w V} ‖G^{(V)}_{kk} - G^{(insert w V)}_{kk}‖ ≤ (z.im)⁻¹`. -/
theorem sum_norm_diag_minorResEntry_sub_insert_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) {V : Finset n} {w : n} (hw : w ∉ V) :
    ∑ k ∈ (insert w V)ᶜ, ‖minorResEntry A z V k k - minorResEntry A z (insert w V) k k‖ ≤
      z.im⁻¹ := by
  have hww_im : 0 < (minorResEntry A z V w w).im := im_minorResEntry_self_pos hA hz hw
  have hww_le : (minorResEntry A z V w w).im ≤ ‖minorResEntry A z V w w‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hww_pos : 0 < ‖minorResEntry A z V w w‖ := hww_im.trans_le hww_le
  have hsum_term :
      ∑ k ∈ (insert w V)ᶜ, ‖minorResEntry A z V k k - minorResEntry A z (insert w V) k k‖ =
      ‖minorResEntry A z V w w‖⁻¹ *
        ∑ k ∈ (insert w V)ᶜ, ‖minorResEntry A z V k w‖ * ‖minorResEntry A z V w k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ∉ insert w V := Finset.mem_compl.mp hk
    have hins := minorResEntry_insert hA hz.ne' hw hk' hk'
    have hdiff : minorResEntry A z V k k - minorResEntry A z (insert w V) k k =
        minorResEntry A z V k w * minorResEntry A z V w k / minorResEntry A z V w w := by
      linear_combination hins
    rw [hdiff, norm_div, norm_mul, div_eq_mul_inv]
    ring
  have hcol_le : ∑ k ∈ (insert w V)ᶜ, ‖minorResEntry A z V k w‖ ^ 2 ≤
      (minorResEntry A z V w w).im / z.im :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
      (sum_norm_minorResEntry_sq_col hA hz V hw)
  have hrow_le : ∑ k ∈ (insert w V)ᶜ, ‖minorResEntry A z V w k‖ ^ 2 ≤
      (minorResEntry A z V w w).im / z.im :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
      (sum_norm_minorResEntry_sq_row hA hz.ne' V w)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((insert w V)ᶜ)
    (fun k ↦ ‖minorResEntry A z V k w‖) (fun k ↦ ‖minorResEntry A z V w k‖)
  have hprod_le :
      ∑ k ∈ (insert w V)ᶜ, ‖minorResEntry A z V k w‖ * ‖minorResEntry A z V w k‖ ≤
      (minorResEntry A z V w w).im / z.im := by
    have hsq :
        (∑ k ∈ (insert w V)ᶜ, ‖minorResEntry A z V k w‖ * ‖minorResEntry A z V w k‖) ^ 2 ≤
        ((minorResEntry A z V w w).im / z.im) ^ 2 := by
      rw [sq ((minorResEntry A z V w w).im / z.im)]
      exact hcs.trans (mul_le_mul hcol_le hrow_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (div_nonneg hww_im.le hz.le))
    exact nonneg_le_nonneg_of_sq_le_sq (div_nonneg hww_im.le hz.le) (by simpa only [sq] using hsq)
  rw [hsum_term]
  calc ‖minorResEntry A z V w w‖⁻¹ *
        ∑ k ∈ (insert w V)ᶜ, ‖minorResEntry A z V k w‖ * ‖minorResEntry A z V w k‖
      ≤ ‖minorResEntry A z V w w‖⁻¹ * ((minorResEntry A z V w w).im / z.im) :=
        mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hww_pos.le)
    _ ≤ (minorResEntry A z V w w).im⁻¹ * ((minorResEntry A z V w w).im / z.im) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hww_im hww_le) (div_nonneg hww_im.le hz.le)
    _ = z.im⁻¹ := by field_simp [hww_im.ne', hz.ne']

/-- Multi-vertex `ℓ¹` trace-minor difference bound: removing `U` shifts diagonal entries on
`(U ∪ V)ᶜ` by at most `U.card / z.im`. -/
theorem sum_norm_diag_minorResEntry_sub_union_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (V U : Finset n) :
    ∑ k ∈ (U ∪ V)ᶜ, ‖minorResEntry A z V k k - minorResEntry A z (U ∪ V) k k‖ ≤
      (U.card : ℝ) / z.im := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert w U hwU ih =>
    by_cases hwV : w ∈ V
    · have hunion : insert w U ∪ V = U ∪ V := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (fun hxw ↦ Or.inr (hxw ▸ hwV)) Or.inl) Or.inr,
          fun h ↦ h.elim (fun h' ↦ Or.inl (Or.inr h')) Or.inr⟩
      rw [hunion, Finset.card_insert_of_notMem hwU, Nat.cast_add, Nat.cast_one]
      exact ih.trans (div_le_div_of_nonneg_right (by linarith) hz.le)
    · have hwUV : w ∉ U ∪ V := by simp [hwU, hwV]
      have hunion : insert w U ∪ V = insert w (U ∪ V) := Finset.insert_union w U V
      rw [hunion, Finset.card_insert_of_notMem hwU, Nat.cast_add, Nat.cast_one, add_div]
      have htri :
          ∑ k ∈ (insert w (U ∪ V))ᶜ,
            ‖minorResEntry A z V k k - minorResEntry A z (insert w (U ∪ V)) k k‖ ≤
          ∑ k ∈ (insert w (U ∪ V))ᶜ,
            ‖minorResEntry A z V k k - minorResEntry A z (U ∪ V) k k‖ +
          ∑ k ∈ (insert w (U ∪ V))ᶜ,
            ‖minorResEntry A z (U ∪ V) k k - minorResEntry A z (insert w (U ∪ V)) k k‖ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ by
          simpa only [sub_add_sub_cancel] using norm_add_le
            (minorResEntry A z V k k - minorResEntry A z (U ∪ V) k k)
            (minorResEntry A z (U ∪ V) k k - minorResEntry A z (insert w (U ∪ V)) k k)
      have hsub1 :
          ∑ k ∈ (insert w (U ∪ V))ᶜ,
            ‖minorResEntry A z V k k - minorResEntry A z (U ∪ V) k k‖ ≤ (U.card : ℝ) / z.im :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.compl_subset_compl.mpr (Finset.subset_insert w (U ∪ V)))
          (fun _ _ _ ↦ norm_nonneg _)).trans ih
      have hsub2 := sum_norm_diag_minorResEntry_sub_insert_le hA hz hwUV
      rw [one_div]
      exact htri.trans (add_le_add hsub1 hsub2)

/-- Deterministic Schur off-diagonal ratio bound `∑_{k ≠ i} ‖G_{ki} G_{ik} / G_{ii}‖ ≤ z.im⁻¹`. -/
theorem sum_norm_div_diag_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i : n) :
    ∑ k ∈ Finset.univ.erase i,
      ‖(A - z • 1)⁻¹ k i * (A - z • 1)⁻¹ i k / (A - z • 1)⁻¹ i i‖ ≤ z.im⁻¹ := by
  let R := (A - z • 1)⁻¹
  let A' : Matrix {x : n // x ≠ i} {x : n // x ≠ i} ℂ := A.submatrix Subtype.val Subtype.val
  let R' := (A' - z • 1)⁻¹
  let a : {x : n // x ≠ i} → ℂ := fun x ↦ A x.val i
  have hii_ne : R i i ≠ 0 := by
    have h := minorResEntry_self_ne_zero hA hz.ne' (T := ∅) (a := i) (Finset.notMem_empty i)
    rwa [minorResEntry_empty] at h
  have hterm (k : {x : n // x ≠ i}) :
      ‖R k.val i * R i k.val / R i i‖ =
        ‖R i i‖ * (‖(R' *ᵥ a) k‖ * ‖(R'ᴴ *ᵥ a) k‖) := by
    have h1 := offDiag_col_mulVec hA hz.ne' i k
    have h2 := offDiag_row_mulVec hA hz.ne' i k
    have hstar : ‖(star a ᵥ* R') k‖ = ‖(R'ᴴ *ᵥ a) k‖ := by
      have heq : (star a ᵥ* R') k = star ((R'ᴴ *ᵥ a) k) := by
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul,
          Matrix.conjTranspose_apply, mul_comm]
      rw [heq, norm_star]
    change ‖(A - z • 1)⁻¹ k.val i * (A - z • 1)⁻¹ i k.val / (A - z • 1)⁻¹ i i‖ = _
    rw [h1, h2]
    have hcancel : (-(R i i) * (R' *ᵥ a) k) * (-(R i i) * (star a ᵥ* R') k) / R i i =
        R i i * ((R' *ᵥ a) k * (star a ᵥ* R') k) := by field_simp [hii_ne]
    rw [hcancel, norm_mul, norm_mul, hstar]
  have hsum_eq : ∑ k ∈ Finset.univ.erase i, ‖R k i * R i k / R i i‖ =
      ‖R i i‖ * ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ * ‖(R'ᴴ *ᵥ a) k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun k _ ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩, rfl⟩)
      (fun k hk ↦ hterm ⟨k, (Finset.mem_erase.mp hk).1⟩)
  have hamgm : ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ * ‖(R'ᴴ *ᵥ a) k‖ ≤
      ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ ^ 2 := by
    have hsym := (hA.submatrix Subtype.val).sum_norm_conjTranspose_inv_sub_smul_one_mulVec_sq
      hz.ne' a
    have hle : ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ * ‖(R'ᴴ *ᵥ a) k‖ ≤
        ∑ k : {x : n // x ≠ i}, (‖(R' *ᵥ a) k‖ ^ 2 + ‖(R'ᴴ *ᵥ a) k‖ ^ 2) / 2 :=
      Finset.sum_le_sum fun k _ ↦ by
        nlinarith [sq_nonneg (‖(R' *ᵥ a) k‖ - ‖(R'ᴴ *ᵥ a) k‖)]
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hle
    change _ ≤ (∑ k, ‖(R' *ᵥ a) k‖ ^ 2 + ∑ k, ‖(R'ᴴ *ᵥ a) k‖ ^ 2) / 2 at hle
    have hsym' : ∑ k, ‖(R'ᴴ *ᵥ a) k‖ ^ 2 = ∑ k, ‖(R' *ᵥ a) k‖ ^ 2 := hsym
    linarith
  set S : ℝ := 1 + ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ ^ 2
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlow : z.im * S ≤ ‖(R i i)⁻¹‖ :=
    (hA.im_neg_inv_inv_sub_smul_one_apply_self hz.ne' i).symm.trans_le
      ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq (norm_neg _)))
  have hRii_le : ‖R i i‖ ≤ (z.im * S)⁻¹ := by
    rw [norm_inv] at hlow
    exact (le_inv_comm₀ (mul_pos hz hS_pos) (norm_pos_iff.mpr hii_ne)).mp hlow
  calc ∑ k ∈ Finset.univ.erase i, ‖R k i * R i k / R i i‖
      = ‖R i i‖ * ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ * ‖(R'ᴴ *ᵥ a) k‖ := hsum_eq
    _ ≤ ‖R i i‖ * S :=
        mul_le_mul_of_nonneg_left (hamgm.trans (by linarith)) (norm_nonneg _)
    _ ≤ (z.im * S)⁻¹ * S := mul_le_mul_of_nonneg_right hRii_le hS_pos.le
    _ = z.im⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hS_pos.ne', mul_one]

private lemma norm_quad_inv_sub_smul_one_le {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) (v : m → ℂ) :
    ‖star v ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ v)‖ ≤ z.im⁻¹ * ∑ x : m, ‖v x‖ ^ 2 := by
  let vx : EuclideanSpace ℂ m := WithLp.toLp 2 v
  let vy : EuclideanSpace ℂ m := WithLp.toLp 2 ((B - z • 1)⁻¹ *ᵥ v)
  have hinner : ⟪vx, vy⟫_ℂ = star v ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ v) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hop := hB.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')
  rw [RCLike.im_eq_complex_im, abs_of_pos hz] at hop
  have hvy : ‖vy‖ ≤ z.im⁻¹ * ‖vx‖ :=
    (Matrix.l2_opNorm_mulVec (B - z • 1)⁻¹ vx).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  rw [← hinner]
  calc ‖⟪vx, vy⟫_ℂ‖ ≤ ‖vx‖ * ‖vy‖ := norm_inner_le_norm vx vy
    _ ≤ ‖vx‖ * (z.im⁻¹ * ‖vx‖) := mul_le_mul_of_nonneg_left hvy (norm_nonneg _)
    _ = z.im⁻¹ * ‖vx‖ ^ 2 := by ring
    _ = z.im⁻¹ * ∑ x : m, ‖v x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq vx]

private lemma norm_inv_inv_sub_smul_one_apply_self_le {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) (i : m) :
    ‖((B - z • 1)⁻¹ i i)⁻¹‖ ≤ ‖B i i‖ + ‖z‖ + z.im⁻¹ * ∑ x : {a : m // a ≠ i}, ‖B x.val i‖ ^ 2 := by
  rw [hB.inv_inv_sub_smul_one_apply_self (by simpa using hz.ne') i, Matrix.minorResolvent_def]
  have hB' : (B.submatrix (Subtype.val : {a : m // a ≠ i} → m) Subtype.val).IsHermitian :=
    hB.submatrix Subtype.val
  have hquad := norm_quad_inv_sub_smul_one_le hB' hz (fun x : {a : m // a ≠ i} ↦ B x.val i)
  have h1 : ‖B i i - z - star (fun x : {a : m // a ≠ i} ↦ B x.val i) ⬝ᵥ
      (((B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
        fun x : {a : m // a ≠ i} ↦ B x.val i)‖ ≤
      ‖B i i - z‖ + ‖star (fun x : {a : m // a ≠ i} ↦ B x.val i) ⬝ᵥ
      (((B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
        fun x : {a : m // a ≠ i} ↦ B x.val i)‖ := norm_sub_le _ _
  have h2 : ‖B i i - z‖ ≤ ‖B i i‖ + ‖z‖ := norm_sub_le _ _
  linarith

/-- Worst-case deterministic upper bound on `‖(G^{(T)}_{aa})⁻¹‖` for polynomial `L^q` control. -/
theorem norm_inv_minorResEntry_self_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) {T : Finset n} {a : n} (ha : a ∉ T) :
    ‖(minorResEntry A z T a a)⁻¹‖ ≤ ‖A a a‖ + ‖z‖ + z.im⁻¹ * ∑ k : n, ‖A k a‖ ^ 2 := by
  rw [minorResEntry_of_notMem A z T ha ha, minorRes_def]
  have hbase := norm_inv_inv_sub_smul_one_apply_self_le (isHermitian_minorMatrix hA T) hz ⟨a, ha⟩
  rw [minorMatrix_apply] at hbase
  have hsum_le : ∑ x : {x : {y : n // y ∉ T} // x ≠ ⟨a, ha⟩},
      ‖minorMatrix A T x.val ⟨a, ha⟩‖ ^ 2 ≤ ∑ k : n, ‖A k a‖ ^ 2 := by
    have hinj : Function.Injective
        (fun x : {x : {y : n // y ∉ T} // x ≠ ⟨a, ha⟩} ↦ x.val.val) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hmap := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k : n ↦ ‖A k a‖ ^ 2)
      (Finset.subset_univ
        (Finset.univ.map ⟨fun x : {x : {y : n // y ∉ T} // x ≠ ⟨a, ha⟩} ↦ x.val.val, hinj⟩))
      (fun _ _ _ ↦ sq_nonneg _)
    simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, minorMatrix_apply] using hmap
  exact hbase.trans (by linarith [mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hz.le)])

/-- Worst-case deterministic upper bound on `‖(G^{(T)}_{aa})⁻¹‖` in terms of `‖A‖ ≤ M`. -/
theorem norm_inv_minorResEntry_self_le_of_opNorm {A : Matrix n n ℂ} (hA : A.IsHermitian) {M : ℝ}
    (hM_nn : 0 ≤ M) (hfull : ‖A‖ ≤ M) {z : ℂ} (hz : 0 < z.im) {T : Finset n} {a : n}
    (ha : a ∉ T) :
    ‖(minorResEntry A z T a a)⁻¹‖ ≤ M + ‖z‖ + M ^ 2 / z.im := by
  have hbase := norm_inv_minorResEntry_self_le hA hz ha
  have hdiag : ‖A a a‖ ≤ M := (Matrix.norm_apply_le_l2_opNorm A a a).trans hfull
  have hcol : ∑ k : n, ‖A k a‖ ^ 2 ≤ M ^ 2 := by
    let e : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single a (1 : ℂ))
    have he_norm : ‖e‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ k : n, ‖e.ofLp k‖ ^ 2 = ∑ k : n, if k = a then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = a <;> simp [e, hk]
      rw [h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), one_pow]
    have hclm := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm e
    rw [Matrix.l2_opNorm_toEuclideanCLM, he_norm, mul_one] at hclm
    have hsq : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A e‖ ^ 2 ≤ M ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul (hclm.trans hfull) (hclm.trans hfull) (norm_nonneg _) hM_nn
    rw [EuclideanSpace.norm_sq_eq] at hsq
    refine le_trans ?_ hsq
    refine Finset.sum_le_sum fun k _ ↦ le_of_eq ?_
    congr 2
    simp [e, Matrix.mulVec, dotProduct]
  have him_col : z.im⁻¹ * ∑ k : n, ‖A k a‖ ^ 2 ≤ M ^ 2 / z.im := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hcol (inv_nonneg.mpr hz.le)
  linarith

/-- **Inductive `T`-minor resolvent bound propagation**: if diagonal entries satisfy `‖G_{aa}‖ ≥ c₀`
and off-diagonal entries satisfy `‖G_{ab}‖ ≤ Φ` with `2 ^ |T| * Φ ≤ c₀ / 4`, then all off-diagonal
`T`-minor entries are `≤ 2 ^ |T| * Φ` and diagonal `T`-minor shifts are
`≤ (4^|T| - 1) * 2Φ²/c₀`. -/
theorem minorResEntry_bounds_of_base {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) {c₀ Φ : ℝ} (hc₀ : 0 < c₀) (hΦ : 0 ≤ Φ)
    (hdiag : ∀ a : n, c₀ ≤ ‖(A - z • 1)⁻¹ a a‖)
    (hoff : ∀ a b : n, a ≠ b → ‖(A - z • 1)⁻¹ a b‖ ≤ Φ)
    (T : Finset n) (hsmall : (2 : ℝ) ^ T.card * Φ ≤ c₀ / 4) :
    (∀ a b : n, a ∉ T → b ∉ T → a ≠ b → ‖minorResEntry A z T a b‖ ≤ (2 : ℝ) ^ T.card * Φ) ∧
    (∀ a : n, a ∉ T →
      ‖minorResEntry A z T a a - (A - z • 1)⁻¹ a a‖ ≤
        ((4 : ℝ) ^ T.card - 1) * (2 * Φ ^ 2 / c₀)) ∧
    (∀ a : n, a ∉ T → c₀ / 2 ≤ ‖minorResEntry A z T a a‖) := by
  induction T using Finset.induction with
  | empty =>
    refine ⟨fun a b _ _ hab ↦ by
        rw [minorResEntry_empty, Finset.card_empty, pow_zero, one_mul]; exact hoff a b hab,
      fun a _ ↦ by
        rw [minorResEntry_empty, sub_self, norm_zero, Finset.card_empty, pow_zero, sub_self,
          zero_mul],
      fun a _ ↦ by rw [minorResEntry_empty]; linarith [hdiag a]⟩
  | insert r S hr ih =>
    have hcard : (insert r S).card = S.card + 1 := Finset.card_insert_of_notMem hr
    rw [hcard, pow_succ] at hsmall
    have hsmallS : (2 : ℝ) ^ S.card * Φ ≤ c₀ / 8 := by linarith
    obtain ⟨ih_off, ih_shift, ih_diag⟩ := ih (by linarith)
    have hrr_ge : c₀ / 2 ≤ ‖minorResEntry A z S r r‖ := ih_diag r hr
    have hrr_pos : 0 < ‖minorResEntry A z S r r‖ := lt_of_lt_of_le (by linarith) hrr_ge
    have hoff_step : ∀ a b : n, a ∉ insert r S → b ∉ insert r S → a ≠ b →
        ‖minorResEntry A z (insert r S) a b‖ ≤ (2 : ℝ) ^ (insert r S).card * Φ := by
      intro a b ha hb hab
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
      have hbS : b ∉ S := fun h ↦ hb (Finset.mem_insert_of_mem h)
      have har : a ≠ r := fun h ↦ ha (h ▸ Finset.mem_insert_self r S)
      have hrb : r ≠ b := fun h ↦ hb (h ▸ Finset.mem_insert_self r S)
      have hins := minorResEntry_insert hA hz hr ha hb
      have hsub : minorResEntry A z (insert r S) a b =
          minorResEntry A z S a b -
            minorResEntry A z S a r * minorResEntry A z S r b / minorResEntry A z S r r := by
        linear_combination -hins
      rw [hsub, hcard, pow_succ]
      have hnum : ‖minorResEntry A z S a r * minorResEntry A z S r b‖ ≤
          ((2 : ℝ) ^ S.card * Φ) * ((2 : ℝ) ^ S.card * Φ) := by
        rw [norm_mul]
        exact mul_le_mul (ih_off a r haS hr har) (ih_off r b hr hbS hrb) (norm_nonneg _)
          (by positivity)
      have hdiv : ‖minorResEntry A z S a r * minorResEntry A z S r b / minorResEntry A z S r r‖ ≤
          ((2 : ℝ) ^ S.card * Φ) * ((2 : ℝ) ^ S.card * Φ) / (c₀ / 2) := by
        rw [norm_div]
        exact div_le_div₀ (by positivity) hnum (by linarith) hrr_ge
      have hfrac : ((2 : ℝ) ^ S.card * Φ) * ((2 : ℝ) ^ S.card * Φ) / (c₀ / 2) ≤
          (2 : ℝ) ^ S.card * Φ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ S.card * Φ by positivity]
      exact (norm_sub_le _ _).trans (by linarith [ih_off a b haS hbS hab, hdiv, hfrac])
    have hshift_step : ∀ a : n, a ∉ insert r S →
        ‖minorResEntry A z (insert r S) a a - (A - z • 1)⁻¹ a a‖ ≤
          ((4 : ℝ) ^ (insert r S).card - 1) * (2 * Φ ^ 2 / c₀) := by
      intro a ha
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
      have har : a ≠ r := fun h ↦ ha (h ▸ Finset.mem_insert_self r S)
      have hins := minorResEntry_insert hA hz hr ha ha
      have hsub : minorResEntry A z (insert r S) a a - (A - z • 1)⁻¹ a a =
          (minorResEntry A z S a a - (A - z • 1)⁻¹ a a) -
            minorResEntry A z S a r * minorResEntry A z S r a / minorResEntry A z S r r := by
        linear_combination -hins
      rw [hsub, hcard, pow_succ]
      have hdiv : ‖minorResEntry A z S a r * minorResEntry A z S r a / minorResEntry A z S r r‖ ≤
          (4 : ℝ) ^ S.card * (2 * Φ ^ 2 / c₀) := by
        rw [norm_div, norm_mul]
        have hnum : ‖minorResEntry A z S a r‖ * ‖minorResEntry A z S r a‖ ≤
            ((2 : ℝ) ^ S.card * Φ) ^ 2 := by
          rw [sq]
          exact mul_le_mul (ih_off a r haS hr har) (ih_off r a hr haS har.symm)
            (norm_nonneg _) (by positivity)
        have hle := div_le_div₀ (by positivity) hnum (by linarith) hrr_ge
        have heq : ((2 : ℝ) ^ S.card * Φ) ^ 2 / (c₀ / 2) = (4 : ℝ) ^ S.card * (2 * Φ ^ 2 / c₀) := by
          rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
          ring
        exact hle.trans_eq heq
      have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ S.card := one_le_pow₀ (by norm_num)
      have hcoeff : ((4 : ℝ) ^ S.card - 1) + (4 : ℝ) ^ S.card ≤ (4 : ℝ) ^ S.card * 4 - 1 := by
        linarith
      calc ‖(minorResEntry A z S a a - (A - z • 1)⁻¹ a a) -
              minorResEntry A z S a r * minorResEntry A z S r a / minorResEntry A z S r r‖
          ≤ ‖minorResEntry A z S a a - (A - z • 1)⁻¹ a a‖ +
              ‖minorResEntry A z S a r * minorResEntry A z S r a / minorResEntry A z S r r‖ :=
            norm_sub_le _ _
        _ ≤ ((4 : ℝ) ^ S.card - 1) * (2 * Φ ^ 2 / c₀) + (4 : ℝ) ^ S.card * (2 * Φ ^ 2 / c₀) :=
            add_le_add (ih_shift a haS) hdiv
        _ = (((4 : ℝ) ^ S.card - 1) + (4 : ℝ) ^ S.card) * (2 * Φ ^ 2 / c₀) := by ring
        _ ≤ ((4 : ℝ) ^ S.card * 4 - 1) * (2 * Φ ^ 2 / c₀) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
    refine ⟨hoff_step, hshift_step, fun a ha ↦ ?_⟩
    have hsh := hshift_step a ha
    have h4_le : ((4 : ℝ) ^ (insert r S).card - 1) * (2 * Φ ^ 2 / c₀) ≤ c₀ / 8 := by
      have hpow : (4 : ℝ) ^ (insert r S).card * Φ ^ 2 = ((2 : ℝ) ^ (insert r S).card * Φ) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have h2sm : (2 : ℝ) ^ (insert r S).card * Φ ≤ c₀ / 4 := by rwa [hcard, pow_succ]
      have hsq : ((2 : ℝ) ^ (insert r S).card * Φ) ^ 2 ≤ (c₀ / 4) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2sm 2
      have hsub : ((4 : ℝ) ^ (insert r S).card - 1) * (2 * Φ ^ 2 / c₀) ≤
          (4 : ℝ) ^ (insert r S).card * (2 * Φ ^ 2 / c₀) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hrw : (4 : ℝ) ^ (insert r S).card * (2 * Φ ^ 2 / c₀) =
          2 * ((2 : ℝ) ^ (insert r S).card * Φ) ^ 2 / c₀ := by rw [← hpow]; ring
      rw [hrw] at hsub
      have hfin : 2 * ((2 : ℝ) ^ (insert r S).card * Φ) ^ 2 / c₀ ≤ c₀ / 8 := by
        rw [div_le_iff₀ hc₀]; nlinarith
      exact hsub.trans hfin
    have hrev := norm_sub_norm_le ((A - z • 1)⁻¹ a a) (minorResEntry A z (insert r S) a a)
    rw [norm_sub_rev] at hrev
    linarith [hdiag a]

end MinorResolvent

end ProbabilityTheory
end
