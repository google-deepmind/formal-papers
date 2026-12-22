module

public import PaperLib.Analysis.MetricGraph.KirchhoffSpectrum
public import PaperLib.Analysis.MetricGraph.OrbitScattering
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Bond Scattering Matrix, Propagators, and Operator Norm Bounds

This module develops the bond scattering operator `MetricGraph.scatteringMatrix` on oriented
bounded edges `BEdge × Bool` of a compact rayless metric multigraph `G : MetricGraph V BEdge Empty`,
together with its unitarity for connected graphs, diagonal length and phase propagators, and the
upper half-plane operator norm bound on the one-step evolution operator `U(k) = D(k) * S`.

## Main declarations

- `MetricGraph.scatteringMatrix`, `MetricGraph.scatteringMatrix_apply`,
  `MetricGraph.vertexDegree_pos_of_isConnected`, `MetricGraph.scatteringMatrix_mem_unitaryGroup`,
  `MetricGraph.det_scatteringMatrix_sq`, `MetricGraph.det_scatteringMatrix_ne_zero`
- `MetricGraph.lengthDiag`, `MetricGraph.diagProp`, `MetricGraph.expProp`, `MetricGraph.stepOp`,
  `MetricGraph.expProp_add`, `MetricGraph.expProp_zero`, `MetricGraph.expProp_mem_unitaryGroup`,
  `MetricGraph.l2_opNorm_scatteringMatrix_le`, `MetricGraph.l2_opNorm_stepOp_le`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

open Complex Finset Matrix
open scoped BigOperators Matrix

section ScatteringMatrixAndUnitarity

variable {V BEdge : Type*}

/-- Standard Kirchhoff bond scattering matrix on `BEdge × Bool`: entry `(s₁, s₂)` is
`(G.stepScattering s₁ s₂ : ℂ)` when `G.stepTgt s₁ = G.stepSrc s₂`, and `0` otherwise. -/
noncomputable def scatteringMatrix (G : MetricGraph V BEdge Empty) :
    Matrix (BEdge × Bool) (BEdge × Bool) ℂ := fun s₁ s₂ ↦ by
  classical
  exact if G.stepTgt s₁ = G.stepSrc s₂ then (G.stepScattering s₁ s₂ : ℂ) else 0

lemma scatteringMatrix_eq_of_stepTgt_eq (G : MetricGraph V BEdge Empty) {s₁ s₂ : BEdge × Bool}
    (h : G.stepTgt s₁ = G.stepSrc s₂) :
    G.scatteringMatrix s₁ s₂ = (G.stepScattering s₁ s₂ : ℂ) := by
  unfold scatteringMatrix
  simp [h]

lemma scatteringMatrix_eq_zero_of_stepTgt_ne (G : MetricGraph V BEdge Empty) {s₁ s₂ : BEdge × Bool}
    (h : G.stepTgt s₁ ≠ G.stepSrc s₂) :
    G.scatteringMatrix s₁ s₂ = 0 := by
  unfold scatteringMatrix
  simp [h]

@[simp]
lemma scatteringMatrix_apply [DecidableEq V] (G : MetricGraph V BEdge Empty)
    (s₁ s₂ : BEdge × Bool) :
    G.scatteringMatrix s₁ s₂ =
      if G.stepTgt s₁ = G.stepSrc s₂ then (G.stepScattering s₁ s₂ : ℂ) else 0 := by
  by_cases h : G.stepTgt s₁ = G.stepSrc s₂
  · simp [G.scatteringMatrix_eq_of_stepTgt_eq h, h]
  · simp [G.scatteringMatrix_eq_zero_of_stepTgt_ne h, h]

@[simp]
lemma star_scatteringMatrix_apply (G : MetricGraph V BEdge Empty) (s₁ s₂ : BEdge × Bool) :
    star (G.scatteringMatrix s₁ s₂) = G.scatteringMatrix s₁ s₂ := by
  by_cases h : G.stepTgt s₁ = G.stepSrc s₂
  · rw [G.scatteringMatrix_eq_of_stepTgt_eq h]; simp
  · rw [G.scatteringMatrix_eq_zero_of_stepTgt_ne h]; simp

/-- In a connected compact rayless metric graph with at least one bounded edge, every vertex has
positive degree (`1 ≤ G.vertexDegree v`). -/
theorem vertexDegree_pos_of_isConnected [Finite BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (v : V) :
    0 < G.vertexDegree v := by
  let e₀ : BEdge := Classical.arbitrary BEdge
  have hinc : Nonempty (G.IncidHalfEdge v) := by
    by_cases hsrc : G.src e₀ = v
    · exact ⟨.outEdge e₀ hsrc⟩
    · obtain ⟨w⟩ := hG.2 v (G.src e₀)
      cases w with
      | nil => exact absurd rfl hsrc
      | consFwd e hs _ _ => exact ⟨.outEdge e hs⟩
      | consBwd e ht _ _ => exact ⟨.inEdge e ht⟩
  rw [vertexDegree_def]
  exact Nat.card_pos

private def stepReverse (s : BEdge × Bool) : BEdge × Bool :=
  (s.1, !s.2)

@[simp]
private lemma stepReverse_stepReverse (s : BEdge × Bool) : stepReverse (stepReverse s) = s := by
  cases s with | mk e b => simp [stepReverse]

private lemma stepTgt_stepReverse (G : MetricGraph V BEdge Empty) (s : BEdge × Bool) :
    G.stepTgt (stepReverse s) = G.stepSrc s :=
  G.stepTgt_not s.1 s.2

private def exitHalfEdgeEquiv (G : MetricGraph V BEdge Empty) (v : V) :
    { s : BEdge × Bool // G.stepTgt s = v } ≃ G.IncidHalfEdge v where
  toFun
    | ⟨(e, true), hb⟩ => .outEdge e (by simpa [stepTgt_true] using hb)
    | ⟨(e, false), hb⟩ => .inEdge e (by simpa [stepTgt_false] using hb)
  invFun
    | .outEdge e he => ⟨(e, true), by simpa [stepTgt_true] using he⟩
    | .inEdge e he => ⟨(e, false), by simpa [stepTgt_false] using he⟩
    | .ray r _ => r.elim
  left_inv s := by
    rcases s with ⟨⟨e, b⟩, hb⟩
    cases b <;> rfl
  right_inv h := by
    cases h with
    | outEdge e he => rfl
    | inEdge e he => rfl
    | ray r _ => exact r.elim

private lemma card_stepTgt_eq_vertexDegree [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (v : V) :
    (Finset.univ.filter (fun s : BEdge × Bool ↦ G.stepTgt s = v)).card = G.vertexDegree v := by
  classical
  let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofEquiv _ (G.exitHalfEdgeEquiv v)
  rw [vertexDegree_def, Nat.card_eq_fintype_card, ← Fintype.card_coe,
    ← Fintype.card_congr (G.exitHalfEdgeEquiv v)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun s ↦ by simp)

/-- The bond scattering matrix is unitary
(`G.scatteringMatrix ∈ Matrix.unitaryGroup (BEdge × Bool) ℂ`) on every connected compact rayless
metric multigraph with `[Nonempty BEdge]`. -/
theorem scatteringMatrix_mem_unitaryGroup [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    G.scatteringMatrix ∈ Matrix.unitaryGroup (BEdge × Bool) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext s₁ s₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsc (k s : BEdge × Bool) :
      (G.stepScattering k s : ℂ) =
        (2 : ℂ) / (G.vertexDegree (G.stepSrc s) : ℂ) -
          if stepReverse k = s then 1 else 0 := by
    have ht : (k.1 = s.1 ∧ k.2 = !s.2) ↔ stepReverse k = s := by
      cases k; cases s; simp [stepReverse, Prod.ext_iff]
    by_cases htb : k.1 = s.1 ∧ k.2 = !s.2
    · rw [G.stepScattering_eq_of_turnback htb]
      simp only [ht.mp htb, ↓reduceIte]
      push_cast; ring
    · rw [G.stepScattering_eq_of_not_turnback htb]
      simp only [mt ht.mpr htb, ↓reduceIte]
      push_cast; ring
  have hterm (k : BEdge × Bool) :
      (G.scatteringMatrixᴴ s₁ k) * (G.scatteringMatrix k s₂) =
        if G.stepTgt k = G.stepSrc s₁ ∧ G.stepTgt k = G.stepSrc s₂ then
          let v := G.stepSrc s₁
          let d := (G.vertexDegree v : ℂ)
          ((2 : ℂ) / d - if stepReverse k = s₁ then 1 else 0) *
            ((2 : ℂ) / d - if stepReverse k = s₂ then 1 else 0)
        else 0 := by
    rw [Matrix.conjTranspose_apply, star_scatteringMatrix_apply, scatteringMatrix_apply,
      scatteringMatrix_apply]
    by_cases hk1 : G.stepTgt k = G.stepSrc s₁ <;> by_cases hk2 : G.stepTgt k = G.stepSrc s₂
    · have hsrc : G.stepSrc s₂ = G.stepSrc s₁ := hk2.symm.trans hk1
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk1), ite_eq_left_of_eq_true _ _ (eq_true hk2),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hk1, hk2⟩)]
      dsimp only
      rw [hsc k s₁, hsc k s₂, hsrc]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk1), ite_eq_right_of_eq_false _ _ (eq_false hk2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk2 h.2), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk1), ite_eq_left_of_eq_true _ _ (eq_true hk2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk1 h.1), zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk1),
        ite_eq_right_of_eq_false _ _ (eq_false hk2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk1 h.1), mul_zero]
  simp_rw [hterm]
  by_cases hsrc_eq : G.stepSrc s₁ = G.stepSrc s₂
  · set v := G.stepSrc s₁
    set d : ℂ := (G.vertexDegree v : ℂ)
    have hd_pos : 0 < G.vertexDegree v := vertexDegree_pos_of_isConnected hG v
    have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    let F := Finset.univ.filter (fun k : BEdge × Bool ↦ G.stepTgt k = v)
    have hF_nat : F.card = G.vertexDegree v := by
      convert G.card_stepTgt_eq_vertexDegree v
    have hF_card : (F.card : ℂ) = d := by
      rw [hF_nat]
    have hs1_mem : stepReverse s₁ ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.stepTgt_stepReverse s₁⟩
    have hs2_mem : stepReverse s₂ ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.stepTgt_stepReverse s₂).trans hsrc_eq.symm⟩
    calc ∑ k : BEdge × Bool,
          (if G.stepTgt k = v ∧ G.stepTgt k = G.stepSrc s₂ then
            (2 / d - if stepReverse k = s₁ then (1 : ℂ) else 0) *
              (2 / d - if stepReverse k = s₂ then (1 : ℂ) else 0) else 0)
        = ∑ k ∈ F,
            (2 / d - if stepReverse k = s₁ then (1 : ℂ) else 0) *
              (2 / d - if stepReverse k = s₂ then (1 : ℂ) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : G.stepTgt k = v
          · simp [hk, hsrc_eq]
          · simp [hk]
      _ = ∑ k ∈ F, ((4 : ℂ) / d ^ 2 -
            (2 / d) * (if stepReverse k = s₁ then 1 else 0) -
            (2 / d) * (if stepReverse k = s₂ then 1 else 0) +
            (if stepReverse k = s₁ then (1 : ℂ) else 0) *
              (if stepReverse k = s₂ then 1 else 0)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (F.card : ℂ) * (4 / d ^ 2) - (2 / d) * 1 - (2 / d) * 1 +
            (if s₁ = s₂ then (1 : ℂ) else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum]
          have h1 : (∑ k ∈ F, if stepReverse k = s₁ then (1 : ℂ) else 0) = 1 := by
            have hrev (k : BEdge × Bool) : stepReverse k = s₁ ↔ k = stepReverse s₁ := by
              constructor <;> rintro rfl <;> simp
            simp_rw [hrev]
            simp [hs1_mem]
          have h2 : (∑ k ∈ F, if stepReverse k = s₂ then (1 : ℂ) else 0) = 1 := by
            have hrev (k : BEdge × Bool) : stepReverse k = s₂ ↔ k = stepReverse s₂ := by
              constructor <;> rintro rfl <;> simp
            simp_rw [hrev]
            simp [hs2_mem]
          have h3 : (∑ k ∈ F, (if stepReverse k = s₁ then (1 : ℂ) else 0) *
                (if stepReverse k = s₂ then 1 else 0)) = if s₁ = s₂ then 1 else 0 := by
            by_cases hs : s₁ = s₂
            · subst hs
              have hsq : ∀ k ∈ F, (if stepReverse k = s₁ then (1 : ℂ) else 0) *
                  (if stepReverse k = s₁ then 1 else 0) =
                  if k = stepReverse s₁ then 1 else 0 := fun k _ ↦ by
                have hrev : stepReverse k = s₁ ↔ k = stepReverse s₁ := by
                  constructor <;> rintro rfl <;> simp
                simp only [hrev]
                split_ifs <;> ring
              rw [Finset.sum_congr rfl hsq]
              simp [hs1_mem]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), Finset.sum_eq_zero]
              intro k _
              by_cases h1k : stepReverse k = s₁
              · simp only [h1k, ↓reduceIte]
                rw [ite_eq_right_of_eq_false _ _ (eq_false hs), mul_zero]
              · simp [h1k]
          rw [h1, h2, h3]
      _ = if s₁ = s₂ then 1 else 0 := by
          rw [hF_card]
          field_simp [hd_ne]
          ring
  · have hne : s₁ ≠ s₂ := fun h ↦ hsrc_eq (congrArg G.stepSrc h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), Finset.sum_eq_zero]
    intro k _
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hsrc_eq (h.1.symm.trans h.2))

lemma conjTranspose_scatteringMatrix_mul_self [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    G.scatteringMatrixᴴ * G.scatteringMatrix = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp (scatteringMatrix_mem_unitaryGroup hG))

lemma scatteringMatrix_mul_conjTranspose [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    G.scatteringMatrix * G.scatteringMatrixᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp (scatteringMatrix_mem_unitaryGroup hG))

lemma transpose_scatteringMatrix_mul_self [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    G.scatteringMatrixᵀ * G.scatteringMatrix = 1 := by
  have hconj : G.scatteringMatrixᴴ = G.scatteringMatrixᵀ := by
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_scatteringMatrix_apply]
  rw [← hconj]
  exact conjTranspose_scatteringMatrix_mul_self hG

lemma scatteringMatrix_mul_transpose [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    G.scatteringMatrix * G.scatteringMatrixᵀ = 1 := by
  have hconj : G.scatteringMatrixᴴ = G.scatteringMatrixᵀ := by
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_scatteringMatrix_apply]
  rw [← hconj]
  exact scatteringMatrix_mul_conjTranspose hG

lemma det_scatteringMatrix_sq [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    G.scatteringMatrix.det ^ 2 = 1 := by
  calc G.scatteringMatrix.det ^ 2
      = G.scatteringMatrixᵀ.det * G.scatteringMatrix.det := by
        rw [Matrix.det_transpose, sq]
    _ = (G.scatteringMatrixᵀ * G.scatteringMatrix).det := (Matrix.det_mul _ _).symm
    _ = (1 : Matrix (BEdge × Bool) (BEdge × Bool) ℂ).det := by
        rw [transpose_scatteringMatrix_mul_self hG]
    _ = 1 := Matrix.det_one

lemma det_scatteringMatrix_ne_zero [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    G.scatteringMatrix.det ≠ 0 := by
  intro h0
  have h := det_scatteringMatrix_sq hG
  rw [h0] at h
  norm_num at h

end ScatteringMatrixAndUnitarity

section PropagatorsAndNorms

open scoped Matrix.Norms.L2Operator

variable {V BEdge : Type*} [DecidableEq BEdge]

/-- Diagonal matrix of bounded edge lengths on `BEdge × Bool`. -/
noncomputable def lengthDiag (G : MetricGraph V BEdge Empty) :
    Matrix (BEdge × Bool) (BEdge × Bool) ℂ :=
  Matrix.diagonal (fun s ↦ (G.edgeLen s.1 : ℂ))

lemma lengthDiag_def (G : MetricGraph V BEdge Empty) :
    G.lengthDiag = Matrix.diagonal (fun s ↦ (G.edgeLen s.1 : ℂ)) := by rfl

@[simp]
lemma lengthDiag_apply (G : MetricGraph V BEdge Empty) (s₁ s₂ : BEdge × Bool) :
    G.lengthDiag s₁ s₂ = if s₁ = s₂ then (G.edgeLen s₁.1 : ℂ) else 0 := by
  rw [lengthDiag_def, Matrix.diagonal_apply]

/-- Diagonal bond-phase propagator `diagProp G z` with entry `z s.1` at `(s, s)`. -/
noncomputable def diagProp (_G : MetricGraph V BEdge Empty) (z : BEdge → ℂ) :
    Matrix (BEdge × Bool) (BEdge × Bool) ℂ :=
  Matrix.diagonal (fun s ↦ z s.1)

lemma diagProp_def (G : MetricGraph V BEdge Empty) (z : BEdge → ℂ) :
    G.diagProp z = Matrix.diagonal (fun s ↦ z s.1) := by rfl

@[simp]
lemma diagProp_apply (G : MetricGraph V BEdge Empty) (z : BEdge → ℂ) (s₁ s₂ : BEdge × Bool) :
    G.diagProp z s₁ s₂ = if s₁ = s₂ then z s₁.1 else 0 := by
  rw [diagProp_def, Matrix.diagonal_apply]

/-- Exponential metric-graph propagator `D(k) = diag(exp (i * k * ℓ_e))`. -/
noncomputable def expProp (G : MetricGraph V BEdge Empty) (k : ℂ) :
    Matrix (BEdge × Bool) (BEdge × Bool) ℂ :=
  G.diagProp (fun e ↦ Complex.exp (Complex.I * k * (G.edgeLen e : ℂ)))

lemma expProp_def (G : MetricGraph V BEdge Empty) (k : ℂ) :
    G.expProp k = G.diagProp (fun e ↦ Complex.exp (Complex.I * k * (G.edgeLen e : ℂ))) := by rfl

@[simp]
lemma expProp_apply (G : MetricGraph V BEdge Empty) (k : ℂ) (s₁ s₂ : BEdge × Bool) :
    G.expProp k s₁ s₂ =
      if s₁ = s₂ then Complex.exp (Complex.I * k * (G.edgeLen s₁.1 : ℂ)) else 0 := by
  rw [expProp_def, diagProp_apply]

lemma expProp_zero (G : MetricGraph V BEdge Empty) :
    G.expProp 0 = 1 := by
  ext s₁ s₂
  by_cases h : s₁ = s₂
  · subst h; simp
  · simp [h]

variable [Fintype BEdge]

/-- One-step bond evolution operator `U(k) := D(k) * S` on `BEdge × Bool`. -/
noncomputable def stepOp (G : MetricGraph V BEdge Empty) (k : ℂ) :
    Matrix (BEdge × Bool) (BEdge × Bool) ℂ :=
  G.expProp k * G.scatteringMatrix

lemma stepOp_def (G : MetricGraph V BEdge Empty) (k : ℂ) :
    G.stepOp k = G.expProp k * G.scatteringMatrix := by rfl

lemma expProp_add (G : MetricGraph V BEdge Empty) (k₁ k₂ : ℂ) :
    G.expProp (k₁ + k₂) = G.expProp k₁ * G.expProp k₂ := by
  ext s₁ s₂
  simp only [expProp_def, diagProp_def, Matrix.diagonal_mul_diagonal]
  by_cases h : s₁ = s₂
  · subst h
    simp only [Matrix.diagonal_apply_eq, ← Complex.exp_add]
    congr 1
    ring
  · simp [h]

lemma expProp_neg_mul (G : MetricGraph V BEdge Empty) (k : ℂ) :
    G.expProp (-k) * G.expProp k = 1 := by
  rw [← G.expProp_add, neg_add_cancel, G.expProp_zero]

lemma expProp_mul_neg (G : MetricGraph V BEdge Empty) (k : ℂ) :
    G.expProp k * G.expProp (-k) = 1 := by
  rw [← G.expProp_add, add_neg_cancel, G.expProp_zero]

lemma diagProp_mem_unitaryGroup (G : MetricGraph V BEdge Empty) {z : BEdge → ℂ}
    (hz : ∀ e : BEdge, z e ∈ unitary ℂ) :
    G.diagProp z ∈ Matrix.unitaryGroup (BEdge × Bool) ℂ := by
  rw [diagProp_def, Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  constructor <;> ext s
  · exact (Unitary.mem_iff.mp (hz s.1)).1
  · exact (Unitary.mem_iff.mp (hz s.1)).2

lemma expProp_mem_unitaryGroup (G : MetricGraph V BEdge Empty) (k : ℝ) :
    G.expProp k ∈ Matrix.unitaryGroup (BEdge × Bool) ℂ := by
  refine G.diagProp_mem_unitaryGroup fun e ↦ ?_
  rw [Unitary.mem_iff, Complex.star_def, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (Complex.I * (k : ℂ) * (G.edgeLen e : ℂ)) =
      -(Complex.I * (k : ℂ) * (G.edgeLen e : ℂ)) := by
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  constructor <;> rw [hconj, ← Complex.exp_add] <;> simp

lemma l2_opNorm_scatteringMatrix_le [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    ‖G.scatteringMatrix‖ ≤ 1 := by
  have hmul : ‖G.scatteringMatrix‖ * ‖G.scatteringMatrix‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, conjTranspose_scatteringMatrix_mul_self hG,
      ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ ↦ by simp)
  nlinarith [norm_nonneg G.scatteringMatrix]

lemma l2_opNorm_diagProp_le (G : MetricGraph V BEdge Empty) {z : BEdge → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ e : BEdge, ‖z e‖ ≤ r) :
    ‖G.diagProp z‖ ≤ r := by
  rw [diagProp_def, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hr]
  intro s
  exact hz s.1

lemma l2_opNorm_expProp_le (G : MetricGraph V BEdge Empty) {k : ℂ} {ℓ₀ : ℝ}
    (hk : 0 ≤ k.im) (hle : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) :
    ‖G.expProp k‖ ≤ Real.exp (-k.im * ℓ₀) := by
  refine G.l2_opNorm_diagProp_le (Real.exp_pos _).le fun e ↦ ?_
  rw [Complex.norm_exp]
  have hre : (Complex.I * k * (G.edgeLen e : ℂ)).re = -k.im * G.edgeLen e := by
    simp [Complex.mul_re]
  rw [hre]
  exact Real.exp_le_exp.mpr (by nlinarith [hle e])

/-- Upper half-plane operator norm bound: for `0 ≤ k.im` and `∀ e, ℓ₀ ≤ G.edgeLen e`,
`‖G.stepOp k‖ ≤ Real.exp (-k.im * ℓ₀)`. -/
theorem l2_opNorm_stepOp_le [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    {k : ℂ} {ℓ₀ : ℝ} (hk : 0 ≤ k.im) (hle : ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e) :
    ‖G.stepOp k‖ ≤ Real.exp (-k.im * ℓ₀) := by
  rw [stepOp_def]
  calc ‖G.expProp k * G.scatteringMatrix‖
      ≤ ‖G.expProp k‖ * ‖G.scatteringMatrix‖ := norm_mul_le _ _
    _ ≤ Real.exp (-k.im * ℓ₀) * 1 :=
        mul_le_mul (G.l2_opNorm_expProp_le hk hle) (l2_opNorm_scatteringMatrix_le hG)
          (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-k.im * ℓ₀) := mul_one _

lemma stepOp_mem_unitaryGroup [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    (k : ℝ) :
    G.stepOp k ∈ Matrix.unitaryGroup (BEdge × Bool) ℂ :=
  Submonoid.mul_mem _ (G.expProp_mem_unitaryGroup k) (scatteringMatrix_mem_unitaryGroup hG)

end PropagatorsAndNorms

end MetricGraph
