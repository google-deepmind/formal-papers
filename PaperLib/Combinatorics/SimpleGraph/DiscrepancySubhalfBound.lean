module

public import PaperLib.Combinatorics.SimpleGraph.DiscrepancyMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import PaperLib.Optimization.Conic.CharikarWirthRounding
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Matrix.Order

/-!
# Sub-Half Density Positive Discrepancy Lower Bound

Proves the Räty–Sudakov–Tomon sub-half density bound ($\varepsilon \in (0, 1/2)$, $n$ large enough,
$n^{4/5} \le \bar{d}(G) \le (1/2 - \varepsilon)n \implies \mathrm{disc}^+(G) \ge c_1 d^{1/4} n /
\log n$) under standard Lean axioms.

## Main results

- `PaperLib.SimpleGraph.hadamard_sq_add_subhalf_discrepancyMatrix`: quadratic Hadamard identity.
- `PaperLib.SimpleGraph.positiveDiscrepancy_subhalf_bound`: sub-half $\Omega(d^{1/4} n / \log n)$
  bound.

## References

* E. Räty, B. Sudakov, and I. Tomon, *Positive discrepancy, MaxCut, and eigenvalues of graphs*,
  Trans. Amer. Math. Soc. 379 (2026), 2111–2140, Theorem 1.2.
* M. Charikar and A. Wirth, *Maximizing quadratic programs: extending Grothendieck's inequality*,
  FOCS 2004, pp. 54–60.
* Leyou Xu, Bo Zhou, *Positive discrepancy of graphs far from Turán graphs*, arXiv:2610.02681
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

/-- Quadratic Hadamard identity for `Q = t₀ • 1 - M_U` on a principal submatrix `M_U` of
`discrepancyMatrix G`. -/
theorem hadamard_sq_add_subhalf_discrepancyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (t₀ : ℝ) :
    let M_U := (discrepancyMatrix G).submatrix ((↑) : U → V) ((↑) : U → V)
    let Q : Matrix U U ℝ := t₀ • (1 : Matrix U U ℝ) - M_U
    Q ⊙ Q + (1 - 2 * G.globalEdgeDensity) • Q =
      (t₀ ^ 2 + (1 - 2 * G.globalEdgeDensity) * t₀ -
        G.globalEdgeDensity * (1 - G.globalEdgeDensity)) • (1 : Matrix U U ℝ) +
        (G.globalEdgeDensity * (1 - G.globalEdgeDensity)) • Matrix.of (fun _ _ : U ↦ (1 : ℝ)) := by
  intro M_U Q; ext x y; dsimp only [Q, M_U]
  by_cases hxy : x = y
  · subst hxy; simp [Matrix.one_apply_eq]; ring
  · have hxy' : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
    by_cases hadj : G.Adj x.val y.val <;> simp [discrepancyMatrix_apply, hxy, hxy', hadj] <;> ring

private lemma projAvg_mul_self {U : Type*} [Fintype U] (hm : (Fintype.card U : ℝ) ≠ 0) :
    Matrix.of (fun _ _ : U ↦ (1 / (Fintype.card U : ℝ))) *
      Matrix.of (fun _ _ : U ↦ (1 / (Fintype.card U : ℝ))) =
        Matrix.of (fun _ _ : U ↦ (1 / (Fintype.card U : ℝ))) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; field_simp [hm]

private lemma projOrth_mul_self {U : Type*} [Fintype U] [DecidableEq U]
    (hm : (Fintype.card U : ℝ) ≠ 0) :
    let P_e : Matrix U U ℝ := Matrix.of (fun _ _ : U ↦ (1 / (Fintype.card U : ℝ)))
    (1 - P_e) * (1 - P_e) = 1 - P_e := by
  intro P_e; rw [sub_mul, one_mul, mul_sub, mul_one, projAvg_mul_self hm, sub_self, sub_zero]

private lemma dotProduct_projOrth_le {U : Type*} [Fintype U] [DecidableEq U]
    (hm : (Fintype.card U : ℝ) ≠ 0) (z : U → ℝ) :
    let P_e : Matrix U U ℝ := Matrix.of (fun _ _ : U ↦ (1 / (Fintype.card U : ℝ)))
    ((1 - P_e) *ᵥ z) ⬝ᵥ ((1 - P_e) *ᵥ z) ≤ z ⬝ᵥ z := by
  intro P_e; let P_H : Matrix U U ℝ := 1 - P_e
  have htr : P_Hᵀ = P_H := by rw [Matrix.transpose_sub, Matrix.transpose_one]; rfl
  have hpe : 0 ≤ z ⬝ᵥ (P_e *ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, P_e, Matrix.of_apply, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [mul_left_comm, ← sq]; positivity
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, htr,
    projOrth_mul_self hm]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_comm _ z]
  linarith

private lemma smul_one_sub_proj_Q_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {t₀ ε : ℝ} (ht₀ : 0 ≤ t₀)
    (hε0 : 0 < ε) (hεp : ε ≤ 1 - 2 * G.globalEdgeDensity) (hm : (Fintype.card U : ℝ) ≠ 0)
    (hQ : (t₀ • (1 : Matrix U U ℝ) -
      (discrepancyMatrix G).submatrix ((↑) : U → V) ((↑) : U → V)).PosSemidef) :
    let P_H : Matrix U U ℝ := 1 - Matrix.of (fun _ _ : U ↦ (1 / (Fintype.card U : ℝ)))
    let Q := t₀ • (1 : Matrix U U ℝ) -
      (discrepancyMatrix G).submatrix ((↑) : U → V) ((↑) : U → V)
    (((t₀ ^ 2 + t₀) / ε) • (1 : Matrix U U ℝ) - P_H * Q * P_H).PosSemidef := by
  intro P_H Q
  have hPH_tr : P_Hᵀ = P_H := by rw [Matrix.transpose_sub, Matrix.transpose_one]; rfl
  have hPHP_psd : (P_H * Q * P_H).PosSemidef := by
    have h := hQ.conjTranspose_mul_mul_same P_H
    rwa [show P_Hᴴ = P_H by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPH_tr]] at h
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((Matrix.isHermitian_one.smul
    (isSelfAdjoint_iff.mpr (star_trivial _))).sub hPHP_psd.isHermitian) fun z ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Matrix.one_mulVec, sub_nonneg]
  let x : U → ℝ := P_H *ᵥ z
  have hx_sum : ∑ u : U, x u = 0 := by
    simp only [x, P_H, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Finset.sum_sub_distrib,
      Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; field_simp [hm]; ring
  have hJ_zero : x ⬝ᵥ ((Matrix.of (fun _ _ : U ↦ (1 : ℝ))) *ᵥ x) = 0 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, hx_sum, mul_zero,
      Finset.sum_const_zero]
  have hid := congrArg (fun M : Matrix U U ℝ ↦ x ⬝ᵥ (M *ᵥ x))
    (hadamard_sq_add_subhalf_discrepancyMatrix G U t₀)
  change x ⬝ᵥ ((Q ⊙ Q + (1 - 2 * G.globalEdgeDensity) • Q) *ᵥ x) = _ at hid
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hJ_zero, mul_zero, add_zero] at hid
  have hcoeff : t₀ ^ 2 + (1 - 2 * G.globalEdgeDensity) * t₀ -
      G.globalEdgeDensity * (1 - G.globalEdgeDensity) ≤ t₀ ^ 2 + t₀ := by
    have h0 := mul_nonneg G.globalEdgeDensity_nonneg (sub_nonneg.mpr G.globalEdgeDensity_le_one)
    have hpt := mul_nonneg G.globalEdgeDensity_nonneg ht₀
    linarith only [h0, hpt, show (1 - 2 * G.globalEdgeDensity) * t₀ =
      t₀ - 2 * (G.globalEdgeDensity * t₀) by ring]
  have h1 : ε * (x ⬝ᵥ (Q *ᵥ x)) ≤ (1 - 2 * G.globalEdgeDensity) * (x ⬝ᵥ (Q *ᵥ x)) :=
    mul_le_mul_of_nonneg_right hεp (by simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg x)
  have h2 : 0 ≤ x ⬝ᵥ ((Q ⊙ Q) *ᵥ x) := by
    simpa [star_trivial] using (hQ.hadamard hQ).dotProduct_mulVec_nonneg x
  have hx_nonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have h3 := mul_le_mul_of_nonneg_right hcoeff hx_nonneg
  have h4 : (t₀ ^ 2 + t₀) * (x ⬝ᵥ x) ≤ (t₀ ^ 2 + t₀) * (z ⬝ᵥ z) :=
    mul_le_mul_of_nonneg_left (dotProduct_projOrth_le hm z) (by positivity)
  rw [show z ⬝ᵥ ((P_H * Q * P_H) *ᵥ z) = x ⬝ᵥ (Q *ᵥ x) by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hPH_tr, ← Matrix.mulVec_mulVec],
    div_mul_eq_mul_div, le_div_iff₀ hε0, mul_comm]; linarith only [h1, h2, h3, h4, hid]

private lemma trace_sq_sub_trace_proj_sq_le {U : Type*} [Fintype U] [DecidableEq U]
    (hm : (Fintype.card U : ℝ) ≠ 0) {Q : Matrix U U ℝ} (hQ_symm : Qᵀ = Q) :
    let P_H : Matrix U U ℝ := 1 - Matrix.of (fun _ _ : U ↦ (1 / (Fintype.card U : ℝ)))
    (Q * Q).trace - ((P_H * Q * P_H) * (P_H * Q * P_H)).trace ≤
      (2 / (Fintype.card U : ℝ)) * ∑ u : U, ((Q *ᵥ (fun _ ↦ 1)) u) ^ 2 := by
  intro P_H; let P_e : Matrix U U ℝ := Matrix.of (fun _ _ : U ↦ (1 / (Fintype.card U : ℝ)))
  have hPH_sq : P_H * P_H = P_H := projOrth_mul_self hm
  have hPe_sq : P_e * P_e = P_e := projAvg_mul_self hm
  have htr_proj : ((P_H * Q * P_H) * (P_H * Q * P_H)).trace = (P_H * Q * P_H * Q).trace := by
    rw [show (P_H * Q * P_H) * (P_H * Q * P_H) = (P_H * Q * (P_H * P_H) * Q) * P_H by
      simp only [Matrix.mul_assoc], hPH_sq, Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]; rw [hPH_sq]
  have hPeQPe_tr : 0 ≤ (P_e * Q * P_e * Q).trace := by
    rw [← show ((P_e * Q * P_e)ᴴ * (P_e * Q * P_e)).trace = (P_e * Q * P_e * Q).trace by
      rw [show (P_e * Q * P_e)ᴴ = P_e * Q * P_e by rw [Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, show P_eᵀ = P_e from rfl, hQ_symm,
        Matrix.mul_assoc]]; simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (P_e * Q) P_e P_e, hPe_sq, Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]; rw [hPe_sq]]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have hdiff : (Q * Q).trace - ((P_H * Q * P_H) * (P_H * Q * P_H)).trace ≤
      2 * (P_e * (Q * Q)).trace := by
    rw [htr_proj, show P_H * Q * P_H * Q = Q * Q - P_e * Q * Q - Q * P_e * Q + P_e * Q * P_e * Q by
        dsimp only [P_H]; simp only [sub_mul, one_mul, mul_sub, mul_one]; abel,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      show (Q * P_e * Q).trace = (P_e * Q * Q).trace by
        rw [Matrix.mul_assoc Q P_e Q, Matrix.trace_mul_comm],
      show (P_e * Q * Q).trace = (P_e * (Q * Q)).trace by rw [Matrix.mul_assoc]]; linarith
  have hPeQQ : (P_e * (Q * Q)).trace =
      (1 / (Fintype.card U : ℝ)) * ∑ u : U, ((Q *ᵥ (fun _ ↦ 1)) u) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, P_e, Matrix.of_apply,
      ← Finset.mul_sum]; congr 1
    refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun u _ ↦ ?_)
    have hrow : ∀ j : U, Q j u = Q u j := fun j ↦
      (congrArg (fun M : Matrix U U ℝ ↦ M j u) hQ_symm).symm
    simpa [Matrix.mulVec, dotProduct, mul_one] using show
      ∑ i : U, ∑ j : U, Q j u * Q u i = (∑ i : U, Q u i) ^ 2 by
      simp_rw [hrow, ← Finset.sum_mul, ← Finset.mul_sum, sq]
  exact hdiff.trans_eq (by rw [hPeQQ]; ring)

private lemma sum_neighborFinset_inter_compl_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U_fin : Finset V) :
    ∑ u ∈ U_fin, #(G.neighborFinset u ∩ U_finᶜ) ≤ ∑ w ∈ U_finᶜ, G.degree w := by
  have hswap : ∑ u ∈ U_fin, #(G.neighborFinset u ∩ U_finᶜ) =
      ∑ w ∈ U_finᶜ, #(G.neighborFinset w ∩ U_fin) := by
    simp_rw [show ∀ (a : V) (S : Finset V), #(G.neighborFinset a ∩ S) =
        ∑ b ∈ S, if G.Adj a b then 1 else 0 from fun a S ↦ by
      rw [show G.neighborFinset a ∩ S = S.filter (G.Adj a) by
        ext b; simp [G.mem_neighborFinset, and_comm], Finset.card_filter]]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [G.adj_comm]
  exact hswap.le.trans (Finset.sum_le_sum fun w _ ↦
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (G.card_neighborFinset_eq_degree w))

private lemma two_mul_card_edgeFinset_induce_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (U_fin : Finset V) :
    G.averageDegree * (Fintype.card V : ℝ) - 2 * ∑ w ∈ U_finᶜ, (G.degree w : ℝ) ≤
      2 * (#(G.induce (U_fin : Set V)).edgeFinset : ℝ) := by
  let H := G.induce (U_fin : Set V)
  have hdeg_split : ∀ u : U_fin, G.degree u.val =
      H.degree u + #(G.neighborFinset u.val ∩ U_finᶜ) := fun u ↦ by
    have hdisj : Disjoint (G.neighborFinset u.val ∩ U_fin) (G.neighborFinset u.val ∩ U_finᶜ) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have hunion : (G.neighborFinset u.val ∩ U_fin) ∪ (G.neighborFinset u.val ∩ U_finᶜ) =
        G.neighborFinset u.val := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hind : #(G.neighborFinset u.val ∩ U_fin) = H.degree u := by
      rw [← card_neighborFinset_eq_degree]; exact Finset.card_bij
        (fun w hw ↦ ⟨w, (Finset.mem_inter.mp hw).2⟩) (fun _ hw ↦ (H.mem_neighborFinset u _).mpr
          ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun w hw ↦ ⟨w.val, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset u w).mp hw), w.property⟩,
          Subtype.ext rfl⟩)
    calc G.degree u.val
        = #(G.neighborFinset u.val) := (G.card_neighborFinset_eq_degree u.val).symm
      _ = #((G.neighborFinset u.val ∩ U_fin) ∪ (G.neighborFinset u.val ∩ U_finᶜ)) := by
          rw [hunion]
      _ = #(G.neighborFinset u.val ∩ U_fin) + #(G.neighborFinset u.val ∩ U_finᶜ) :=
          Finset.card_union_of_disjoint hdisj
      _ = H.degree u + #(G.neighborFinset u.val ∩ U_finᶜ) := by rw [hind]
  have hsum_U : ∑ u ∈ U_fin, G.degree u =
      2 * #H.edgeFinset + ∑ u ∈ U_fin, #(G.neighborFinset u ∩ U_finᶜ) := by
    have hH_sum : ∑ u : U_fin, H.degree u = 2 * #H.edgeFinset := by
      convert H.sum_degrees_eq_twice_card_edges
    rw [← Finset.sum_coe_sort U_fin (fun u ↦ G.degree u)]
    simp_rw [hdeg_split, Finset.sum_add_distrib]
    rw [hH_sum, Finset.sum_coe_sort U_fin (fun u ↦ #(G.neighborFinset u ∩ U_finᶜ))]
  have hnat : ∑ v : V, G.degree v ≤ 2 * #H.edgeFinset + 2 * ∑ w ∈ U_finᶜ, G.degree w := by
    have := (Finset.sum_add_sum_compl U_fin (fun v ↦ G.degree v)).symm
    have := sum_neighborFinset_inter_compl_le G U_fin; omega
  have hreal : (∑ v : V, (G.degree v : ℝ)) ≤
      2 * (#(G.induce (U_fin : Set V)).edgeFinset : ℝ) +
        2 * ∑ w ∈ U_finᶜ, (G.degree w : ℝ) := by
    dsimp only [H] at hnat
    exact_mod_cast hnat
  linarith [G.averageDegree_mul_card_eq_sum_degrees, hreal]

private lemma trace_discrepancy_submatrix_sq_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U_fin : Finset V) :
    let M_U := (discrepancyMatrix G).submatrix ((↑) : U_fin → V) ((↑) : U_fin → V)
    (2 * (#(G.induce (U_fin : Set V)).edgeFinset : ℝ)) * (1 - G.globalEdgeDensity) ^ 2 ≤
      (M_U * M_U).trace := by
  intro M_U; let H := G.induce (U_fin : Set V)
  have hsymm (u v : U_fin) : M_U v u = M_U u v := by
    simp only [M_U, Matrix.submatrix_apply]
    exact congrArg (fun M : Matrix V V ℝ ↦ M v.val u.val) (discrepancyMatrix_transpose G).symm
  have htr : (M_U * M_U).trace = ∑ u : U_fin, ∑ v : U_fin, M_U u v ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [hsymm u v, sq]
  have hle : ∑ u : U_fin, ∑ _v ∈ H.neighborFinset u, (1 - G.globalEdgeDensity) ^ 2 ≤
      ∑ u : U_fin, ∑ v : U_fin, M_U u v ^ 2 := by
    refine Finset.sum_le_sum fun u _ ↦ (Finset.sum_le_sum fun v hv ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
    have hadj : G.Adj u.val v.val := (H.mem_neighborFinset u v).mp hv
    simp [M_U, discrepancyMatrix_apply_ne G hadj.ne, hadj]
  rw [htr]; refine le_trans ?_ hle
  simp only [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, ← Finset.sum_mul]
  rw [show (∑ u : U_fin, (H.degree u : ℝ)) = 2 * (#H.edgeFinset : ℝ) by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges]

private lemma mulVec_one_discrepancy_submatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) (U_fin : Finset V)
    (u : U_fin) :
    let M_U := (discrepancyMatrix G).submatrix ((↑) : U_fin → V) ((↑) : U_fin → V)
    (M_U *ᵥ (fun _ ↦ (1 : ℝ))) u = ((G.degree u.val : ℝ) - G.averageDegree) +
      (G.averageDegree - G.globalEdgeDensity * ((Fintype.card U_fin : ℝ) - 1)) -
      (#(G.neighborFinset u.val ∩ U_finᶜ) : ℝ) := by
  intro M_U
  have hfull : ∑ v : V, discrepancyMatrix G u.val v = (G.degree u.val : ℝ) - G.averageDegree := by
    simpa [Matrix.mulVec, dotProduct, mul_one] using discrepancyMatrix_mulVec_one G hV u.val
  have hcomp : ∑ w ∈ U_finᶜ, discrepancyMatrix G u.val w =
      (#(G.neighborFinset u.val ∩ U_finᶜ) : ℝ) - G.globalEdgeDensity * (#U_finᶜ : ℝ) := by
    have hce : ∀ w ∈ U_finᶜ, discrepancyMatrix G u.val w =
        (if G.Adj u.val w then 1 else 0) - G.globalEdgeDensity :=
      fun w hw ↦ discrepancyMatrix_apply_ne G fun h ↦ (Finset.mem_compl.mp hw) (h ▸ u.property)
    rw [Finset.sum_congr rfl hce, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_comm _ G.globalEdgeDensity]
    congr 1; rw [show G.neighborFinset u.val ∩ U_finᶜ = U_finᶜ.filter (G.Adj u.val) by
      ext w; simp [G.mem_neighborFinset, and_comm], Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
  have hsub : (M_U *ᵥ (fun _ ↦ (1 : ℝ))) u = ∑ v ∈ U_fin, discrepancyMatrix G u.val v := by
    simp only [M_U, Matrix.mulVec, dotProduct, mul_one, Matrix.submatrix_apply]
    exact Finset.sum_coe_sort U_fin (fun v ↦ discrepancyMatrix G u.val v)
  have hadd := Finset.sum_add_sum_compl U_fin (fun v : V ↦ discrepancyMatrix G u.val v)
  rw [hsub, eq_sub_of_add_eq hadd, hfull, hcomp, (by simp : (Fintype.card U_fin : ℝ) = #U_fin)]
  linear_combination -G.averageDegree_eq_globalEdgeDensity_mul_sub_one hV +
    G.globalEdgeDensity * (by exact_mod_cast Finset.card_add_card_compl U_fin :
      (#U_fin : ℝ) + (#U_finᶜ : ℝ) = (Fintype.card V : ℝ))

private lemma row_sq_discrepancy_submatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV2 : 2 ≤ Fintype.card V) (U_fin : Finset V)
    (hd_pos : 0 < G.averageDegree) (hd_half : G.averageDegree ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ))
    (hm_ge : (98 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ (Fintype.card U_fin : ℝ))
    (hU_compl : (#U_finᶜ : ℝ) ≤ (Fintype.card V : ℝ) / 50)
    (hdeg_dev : ∑ v : V, |(G.degree v : ℝ) - G.averageDegree| ≤
      (1 / 10000 : ℝ) * G.averageDegree * (Fintype.card V : ℝ))
    (hdeg_del : ∑ w ∈ U_finᶜ, (G.degree w : ℝ) ≤
      (1 / 25 : ℝ) * G.averageDegree * (Fintype.card V : ℝ))
    (hU_deg : ∀ u : U_fin, |(G.degree u.val : ℝ) - G.averageDegree| ≤
      (1 / 100 : ℝ) * G.averageDegree) :
    let M_U := (discrepancyMatrix G).submatrix ((↑) : U_fin → V) ((↑) : U_fin → V)
    (1 / (Fintype.card U_fin : ℝ)) * ∑ u : U_fin, ((M_U *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2 ≤
      (1 / 100 : ℝ) * G.averageDegree * (Fintype.card V : ℝ) := by
  intro M_U; let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (Fintype.card U_fin : ℝ)
  let d : ℝ := G.averageDegree; let p : ℝ := G.globalEdgeDensity
  have hn_pos : 0 < n := by linarith only [hd_pos, hd_half]
  have hm_pos : 0 < m := by linarith only [hm_ge, hn_pos]
  have hm_le_n : m ≤ n := by dsimp [m, n]; rw [Fintype.card_coe]; exact_mod_cast U_fin.card_le_univ
  have hp_eq : d = p * (n - 1) := G.averageDegree_eq_globalEdgeDensity_mul_sub_one hV2
  have hB : |d - p * (m - 1)| ≤ d / 25 := by
    rw [show d - p * (m - 1) = p * (n - m) by rw [hp_eq]; ring,
      abs_of_nonneg (mul_nonneg G.globalEdgeDensity_nonneg (sub_nonneg.mpr hm_le_n))]
    have hpn : p * n ≤ 2 * d := (mul_le_mul_of_nonneg_left
      (by linarith only [(by dsimp [n]; exact_mod_cast hV2 : (2 : ℝ) ≤ n)] : n ≤ 2 * (n - 1))
      G.globalEdgeDensity_nonneg).trans_eq (by rw [hp_eq]; ring)
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [hm_ge] : n - m ≤ n / 50)
      G.globalEdgeDensity_nonneg, hpn, show p * (n / 50) = (p * n) / 50 by ring]
  let b : U_fin → ℝ := fun u ↦ (#(G.neighborFinset u.val ∩ U_finᶜ) : ℝ)
  have hS1 : ∑ u : U_fin, ((G.degree u.val : ℝ) - d) ^ 2 ≤ (1 / 1000000 : ℝ) * d ^ 2 * n := by
    have hsum1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U_fin)
      fun _ _ _ ↦ abs_nonneg _).trans hdeg_dev
    rw [← Finset.sum_coe_sort U_fin (fun v ↦ |(G.degree v : ℝ) - d|)] at hsum1
    have hsum2 : ∑ u : U_fin, ((G.degree u.val : ℝ) - d) ^ 2 ≤
        ∑ u : U_fin, (1 / 100 : ℝ) * d * |(G.degree u.val : ℝ) - d| := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (hU_deg u) (abs_nonneg _)
    exact (hsum2.trans ((Finset.mul_sum ..).symm.trans_le
      (mul_le_mul_of_nonneg_left hsum1 (by positivity)))).trans_eq (by ring)
  have hS2 : ∑ _u : U_fin, (d - p * (m - 1)) ^ 2 ≤ m * (d / 25) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hB 2)
      hm_pos.le
  have hS3 : ∑ u : U_fin, (-b u) ^ 2 ≤ (1 / 1250 : ℝ) * d * n ^ 2 := by
    have hb_sum : ∑ u : U_fin, b u ≤ (1 / 25 : ℝ) * d * n := by
      have hcast : ∑ u : U_fin, b u = ∑ u ∈ U_fin, (#(G.neighborFinset u ∩ U_finᶜ) : ℝ) := by
        dsimp only [b]
        exact Finset.sum_coe_sort U_fin fun u ↦ (#(G.neighborFinset u ∩ U_finᶜ) : ℝ)
      have hle : ∑ u ∈ U_fin, (#(G.neighborFinset u ∩ U_finᶜ) : ℝ) ≤
          ∑ w ∈ U_finᶜ, (G.degree w : ℝ) := by
        exact_mod_cast sum_neighborFinset_inter_compl_le G U_fin
      exact (hcast.trans_le hle).trans hdeg_del
    have hb_term (u : U_fin) : (-b u) ^ 2 ≤ (n / 50) * b u := by
      rw [neg_sq, sq]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hU_compl)
        (Nat.cast_nonneg _)
    exact ((Finset.sum_le_sum fun u _ ↦ hb_term u).trans ((Finset.mul_sum ..).symm.trans_le
      (mul_le_mul_of_nonneg_left hb_sum (by positivity)))).trans_eq (by ring)
  have hpt : ∑ u : U_fin, ((M_U *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2 ≤ 3 * (∑ u : U_fin,
      ((G.degree u.val : ℝ) - d) ^ 2 + ∑ _u : U_fin, (d - p * (m - 1)) ^ 2 +
        ∑ u : U_fin, (-b u) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [mulVec_one_discrepancy_submatrix_eq G hV2 U_fin u, sub_eq_add_neg]
    refine sub_nonneg.mp (le_of_le_of_eq (by positivity :
      0 ≤ ((G.degree u.val : ℝ) - d - (d - p * (m - 1))) ^ 2 +
        (d - p * (m - 1) - (-b u)) ^ 2 + (-b u - ((G.degree u.val : ℝ) - d)) ^ 2) ?_)
    dsimp only [d, p, m, b]; ring
  have hdiv : (1 / m) * ∑ u : U_fin, ((M_U *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2 ≤
      3 * ((1 / 1000000 : ℝ) * (d / m) * (d * n) + (1 / 625 : ℝ) * d ^ 2 +
        (1 / 1250 : ℝ) * (n / m) * (d * n)) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hpt, hS1, hS2, hS3] :
      ∑ u : U_fin, ((M_U *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2 ≤ 3 * ((1 / 1000000 : ℝ) * d ^ 2 * n +
        m * (d / 25) ^ 2 + (1 / 1250 : ℝ) * d * n ^ 2)) (by positivity)).trans_eq
      (by field_simp [hm_pos.ne']; ring)
  have hdn_nn : 0 ≤ d * n := mul_nonneg hd_pos.le hn_pos.le
  linarith only [hdiv, mul_le_mul_of_nonneg_right ((div_le_one hm_pos).mpr
    (by linarith only [hd_half, hm_ge] : d ≤ m)) hdn_nn, mul_le_mul_of_nonneg_left hd_half
    hd_pos.le, mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).mpr
    (by linarith only [hm_ge, hn_pos] : n ≤ 2 * m)) hdn_nn, hdn_nn]

private lemma subhalf_root_and_density_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε)
    (hN : max (40000 ^ 5) (max (Nat.ceil (1 / ε) + 2) ((Nat.ceil (20 / ε) + 1) ^ 5)) ≤
      Fintype.card V) (hd_lower : (Fintype.card V : ℝ) ^ (4 / 5 : ℝ) ≤ G.averageDegree)
    (hd_upper : G.averageDegree ≤ (1 / 2 - ε) * (Fintype.card V : ℝ)) :
    let n : ℝ := (Fintype.card V : ℝ); let x : ℝ := n ^ (1 / 5 : ℝ)
    let r : ℝ := G.averageDegree ^ (1 / 4 : ℝ)
    (40000 : ℝ) ≤ x ∧ x ≤ r ∧ r ^ 4 = G.averageDegree ∧ x ^ 5 = n ∧ 20 / ε < x ∧
      (1 / 2 : ℝ) ≤ Real.log n ∧ ε ≤ 1 - 2 * G.globalEdgeDensity ∧
      1 / 2 ≤ G.positiveDiscrepancy := by
  intro n x r
  have hn_40000 : (40000 : ℝ) ^ 5 ≤ n := by dsimp [n]; exact_mod_cast le_trans (le_max_left _ _) hN
  have hn_pos : 0 < n := by linarith only [hn_40000]
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos _
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log n := by
    have hinv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹); rw [Real.log_inv] at hinv
    exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith only [hn_40000]))
  have hx5 : x ^ 5 = n := by rw [← Real.rpow_natCast x 5, ← Real.rpow_mul hn_pos.le]; norm_num
  have hx_ge : (40000 : ℝ) ≤ x := by
    by_contra h; push Not at h
    linarith only [hx5, hn_40000, pow_lt_pow_left₀ h hx_pos.le (by decide : 5 ≠ 0)]
  have hd_ge_1 : 1 ≤ G.averageDegree := (Real.one_le_rpow
    (by linarith only [hn_40000] : (1 : ℝ) ≤ n) (by norm_num : (0 : ℝ) ≤ 4 / 5)).trans hd_lower
  have hr4 : r ^ 4 = G.averageDegree := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul (by linarith only [hd_ge_1])]; norm_num
  have hx_le_r : x ≤ r := by
    have hx4 : x ^ 4 ≤ r ^ 4 := by
      rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hn_pos.le]; norm_num; rw [hr4]; exact hd_lower
    by_contra h; push Not at h; linarith only [hx4, pow_lt_pow_left₀ h
      (Real.rpow_pos_of_pos (by linarith only [hd_ge_1]) _).le (by decide : 4 ≠ 0)]
  have h20_lt_x : 20 / ε < x := by
    have hle : (20 / ε + 1 : ℝ) ≤ ((Nat.ceil (20 / ε) + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (20 / ε)]
    have hcr : (20 / ε + 1 : ℝ) ^ 5 ≤ n := (pow_le_pow_left₀ (by positivity) hle 5).trans
      (by dsimp [n]; exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have h5 : (20 / ε) ^ 5 < x ^ 5 := hx5 ▸ lt_of_lt_of_le
      (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide : 5 ≠ 0)) hcr
    by_contra hle; push Not at hle; exact absurd h5 (not_lt.mpr (pow_le_pow_left₀ hx_pos.le hle 5))
  have hεp : ε ≤ 1 - 2 * G.globalEdgeDensity := by
    have hc2 : (Nat.ceil (1 / ε) + 2 : ℝ) ≤ n := by
      dsimp only [n]; exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hmul := mul_le_mul_of_nonneg_left (by linarith [Nat.le_ceil (1 / ε)] : 1 / ε + 2 ≤ n)
      hε0.le
    rw [mul_add, mul_one_div_cancel hε0.ne'] at hmul
    have h2d : 2 * G.globalEdgeDensity * (n - 1) ≤ (1 - 2 * ε) * n := by
      linarith only [G.averageDegree_eq_globalEdgeDensity_mul_sub_one
        (le_trans (by norm_num) (le_trans (le_max_left _ _) hN)), hd_upper]
    have hcmp : (1 - 2 * ε) * n ≤ (1 - ε) * (n - 1) := by linarith only [hmul, hε0]
    have hn1_pos : 0 < n - 1 := by linarith only [hn_40000]
    linarith only [le_of_mul_le_mul_right (h2d.trans hcmp) hn1_pos]
  refine ⟨hx_ge, hx_le_r, hr4, hx5, h20_lt_x, hlog_ge, hεp, ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have he_pos : 0 < (#G.edgeFinset : ℝ) := by
    have hmul : 0 < G.averageDegree * (Fintype.card V : ℝ) :=
      mul_pos (by linarith only [hd_ge_1]) (by dsimp only [n] at hn_pos; exact hn_pos)
    linarith only [G.averageDegree_mul_card_eq_two_mul_card_edgeFinset, hmul]
  obtain ⟨e, he⟩ := Finset.card_pos.mp ((Nat.cast_pos (α := ℝ)).mp he_pos)
  have h1p : 1 - G.globalEdgeDensity ≤ G.positiveDiscrepancy := by
    revert he; exact Sym2.ind (fun _ _ he ↦
      G.one_sub_globalEdgeDensity_le_positiveDiscrepancy_of_adj (G.mem_edgeFinset.mp he)) e
  linarith only [hεp, hε0, h1p]

private lemma subhalf_matrix_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV2 : 2 ≤ Fintype.card V)
    {ε r t₀ : ℝ} (hε0 : 0 < ε) (ht₀_ge1 : 1 ≤ t₀) (ht₀_le_r : t₀ ≤ r) (hr_ge : 40000 ≤ r)
    (hr4 : r ^ 4 = G.averageDegree) (h20_lt_r : 20 / ε < r) (hεp : ε ≤ 1 - 2 * G.globalEdgeDensity)
    (hd_upper : G.averageDegree ≤ (1 / 2 - ε) * (Fintype.card V : ℝ))
    (hn80 : (80 : ℝ) ≤ (Fintype.card V : ℝ)) {y : V → ℝ}
    (hy_psd : (Matrix.diagonal y - discrepancyMatrix G).PosSemidef) (U_fin : Finset V)
    (hm_ge : (98 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ (Fintype.card U_fin : ℝ))
    (hU_compl : (#U_finᶜ : ℝ) ≤ (Fintype.card V : ℝ) / 50) (hU_y : ∀ u : U_fin, y u.val ≤ t₀)
    (hU_deg : ∀ u : U_fin, |(G.degree u.val : ℝ) - G.averageDegree| ≤
        (1 / 100 : ℝ) * G.averageDegree)
    (hdeg_dev : ∑ v : V, |(G.degree v : ℝ) - G.averageDegree| ≤
      (1 / 10000 : ℝ) * G.averageDegree * (Fintype.card V : ℝ))
    (hdeg_del : ∑ w ∈ U_finᶜ, (G.degree w : ℝ) ≤
      (1 / 25 : ℝ) * G.averageDegree * (Fintype.card V : ℝ)) : False := by
  let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (Fintype.card U_fin : ℝ)
  let d : ℝ := G.averageDegree; let p : ℝ := G.globalEdgeDensity
  have hn_pos : 0 < n := by linarith only [hn80]
  have hr_pos : 0 < r := by linarith only [hr_ge]
  have hm_pos : 0 < m := by linarith only [(hm_ge : (98 / 100 : ℝ) * n ≤ m), hn_pos]
  have hm_le_n : m ≤ n := by dsimp [m, n]; rw [Fintype.card_coe]; exact_mod_cast U_fin.card_le_univ
  have hd_pos : 0 < d := by dsimp only [d]; rw [← hr4]; exact pow_pos hr_pos 4
  have ht₀_pos : 0 < t₀ := by linarith only [ht₀_ge1]
  let M_U := (discrepancyMatrix G).submatrix ((↑) : U_fin → V) ((↑) : U_fin → V)
  have hMU_sq_tr : (1 / 5 : ℝ) * d * n ≤ (M_U * M_U).trace := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hp : 1 / 2 ≤ 1 - p := by linarith only [hεp, hε0]
    exact ((by ring : (1 / 5 : ℝ) * d * n = ((4 / 5 : ℝ) * d * n) * (1 / 4)).trans_le
      (mul_le_mul (by linarith only [two_mul_card_edgeFinset_induce_ge G U_fin, hdeg_del] :
        (4 / 5 : ℝ) * d * n ≤ 2 * (#(G.induce (U_fin : Set V)).edgeFinset : ℝ))
        (by nlinarith only [hp] : (1 / 4 : ℝ) ≤ (1 - p) ^ 2) (by positivity)
        (by positivity))).trans (trace_discrepancy_submatrix_sq_ge G U_fin)
  have hMU_row_sq := row_sq_discrepancy_submatrix_le G hV2 U_fin hd_pos
    (by linarith only [hd_upper, mul_pos hε0 hn_pos]) hm_ge hU_compl hdeg_dev hdeg_del hU_deg
  let Q : Matrix U_fin U_fin ℝ := t₀ • (1 : Matrix U_fin U_fin ℝ) - M_U
  have hQ_eq : Q = Matrix.diagonal (fun u : U_fin ↦ t₀ - y u.val) +
      (Matrix.diagonal y - discrepancyMatrix G).submatrix
        ((↑) : U_fin → V) ((↑) : U_fin → V) := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [Q, M_U, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.submatrix_apply,
        smul_eq_mul, mul_one]; ring
    · have huv' : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
      simp only [Q, M_U, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, huv, huv', ↓reduceIte,
        smul_eq_mul, mul_zero]; ring
  have hQ_psd : Q.PosSemidef := by
    rw [hQ_eq]
    exact (Matrix.PosSemidef.diagonal fun u : U_fin ↦ sub_nonneg.mpr (hU_y u)).add
      (hy_psd.submatrix _)
  have hQ_symm : Qᵀ = Q := by simp only [Q, M_U, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_submatrix, discrepancyMatrix_transpose]
  let P_e : Matrix U_fin U_fin ℝ := Matrix.of (fun _ _ ↦ (1 / m))
  let P_H : Matrix U_fin U_fin ℝ := 1 - P_e; let A : Matrix U_fin U_fin ℝ := P_H * Q * P_H
  have hPH_H : P_Hᴴ = P_H := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one]
    rfl
  have hA_psd : A.PosSemidef := by
    have h := hQ_psd.conjTranspose_mul_mul_same P_H
    rw [hPH_H] at h
    exact h
  have hA_tr_le : A.trace ≤ m * t₀ := by
    have hAtr : A.trace = Q.trace - (Q * P_e).trace := by
      have hPH_sq : P_H * P_H = P_H := projOrth_mul_self hm_pos.ne'
      rw [show A = P_H * Q * P_H from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPH_sq,
        Matrix.trace_mul_comm]
      dsimp only [P_H]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    have hPe_psd : P_e.PosSemidef := (show P_e = P_eᴴ * P_e by
      rw [show P_eᴴ = P_e by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; rfl]
      exact (projAvg_mul_self hm_pos.ne').symm) ▸ Matrix.posSemidef_conjTranspose_mul_self P_e
    linarith only [hAtr, hQ_psd.trace_mul_nonneg hPe_psd, (by simp only [Q, M_U, Matrix.trace,
      Matrix.diag_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.submatrix_apply, discrepancyMatrix_apply_self, smul_eq_mul, mul_one, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, m] : Q.trace = m * t₀)]
  have hA_sq_upper : (A * A).trace ≤ ((t₀ ^ 2 + t₀) / ε) * n * t₀ := by
    have htr := hA_psd.trace_mul_nonneg (smul_one_sub_proj_Q_posSemidef G U_fin ht₀_pos.le hε0 hεp
      hm_pos.ne' hQ_psd : (((t₀ ^ 2 + t₀) / ε) • (1 : Matrix U_fin U_fin ℝ) - A).PosSemidef)
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg] at htr
    linarith only [htr, mul_le_mul_of_nonneg_left (hA_tr_le.trans
      (mul_le_mul_of_nonneg_right hm_le_n ht₀_pos.le)) (by positivity : 0 ≤ (t₀ ^ 2 + t₀) / ε)]
  have hQ_sq_ge : (M_U * M_U).trace ≤ (Q * Q).trace := by
    have hQQ : Q * Q = t₀ ^ 2 • (1 : Matrix U_fin U_fin ℝ) - (2 * t₀) • M_U + M_U * M_U := by
      dsimp only [Q]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
      rw [← sq t₀, two_mul, add_smul]; abel
    have hMU_tr : M_U.trace = 0 := by
      simp only [M_U, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
        discrepancyMatrix_apply_self, Finset.sum_const_zero]
    rw [hQQ, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hMU_tr,
      smul_zero, sub_zero, Matrix.trace_one, smul_eq_mul, Fintype.card_coe]
    linarith only [show (0 : ℝ) ≤ t₀ ^ 2 * (U_fin.card : ℝ) by positivity]
  have hQ_row_sq : (2 / m) * ∑ u : U_fin, ((Q *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2 ≤
      4 * t₀ ^ 2 + (1 / 25 : ℝ) * d * n := by
    have hpt : ∑ u : U_fin, ((Q *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2 ≤
        2 * (m * t₀ ^ 2 + ∑ u : U_fin, ((M_U *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2) := by
      have hpoint (u : U_fin) : ((Q *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2 ≤
          2 * t₀ ^ 2 + 2 * ((M_U *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2 := by
        rw [show (Q *ᵥ (fun _ ↦ (1 : ℝ))) u = t₀ - (M_U *ᵥ (fun _ ↦ (1 : ℝ))) u by simp only [Q,
          Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, mul_one]]
        exact sub_nonneg.mp
          (le_of_le_of_eq (sq_nonneg (t₀ + (M_U *ᵥ (fun _ ↦ 1)) u)) (by ring))
      calc ∑ u : U_fin, ((Q *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2
        _ ≤ ∑ u : U_fin, (2 * t₀ ^ 2 + 2 * ((M_U *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2) :=
          Finset.sum_le_sum fun u _ ↦ hpoint u
        _ = 2 * (m * t₀ ^ 2 + ∑ u : U_fin, ((M_U *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            nsmul_eq_mul, ← Finset.mul_sum, m]; ring
    linarith only [(mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ 2 / m)).trans_eq
      (by field_simp [hm_pos.ne']; ring : (2 / m) * (2 * (m * t₀ ^ 2 +
        ∑ u : U_fin, ((M_U *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2)) = 4 * t₀ ^ 2 +
          4 * ((1 / m) * ∑ u : U_fin, ((M_U *ᵥ (fun _ ↦ (1 : ℝ))) u) ^ 2)), hMU_row_sq]
  have hA_sq_lower : (1 / 10 : ℝ) * d * n ≤ (A * A).trace := by
    have ht2_d : t₀ ^ 2 ≤ d := (pow_le_pow_left₀ ht₀_pos.le ht₀_le_r 2).trans ((pow_le_pow_right₀
      (by linarith only [hr_ge] : (1 : ℝ) ≤ r) (by decide : 2 ≤ 4)).trans_eq hr4)
    linarith only [trace_sq_sub_trace_proj_sq_le hm_pos.ne' hQ_symm, hQ_row_sq, hQ_sq_ge,
      hMU_sq_tr, ht2_d, mul_le_mul_of_nonneg_left hn80 hd_pos.le, mul_nonneg hd_pos.le hn_pos.le]
  have hr_upper : (1 / 10 : ℝ) * r ^ 4 ≤ (2 / ε) * r ^ 3 := by
    have ht0_sq : t₀ ≤ t₀ ^ 2 := by nlinarith only [ht₀_ge1, ht₀_pos]
    have ht0_cube : 2 * t₀ ^ 3 ≤ 2 * r ^ 3 := by
      linarith only [pow_le_pow_left₀ ht₀_pos.le ht₀_le_r 3]
    have h1 : (t₀ ^ 2 + t₀) * t₀ ≤ 2 * r ^ 3 := by
      calc (t₀ ^ 2 + t₀) * t₀ ≤ (2 * t₀ ^ 2) * t₀ :=
          mul_le_mul_of_nonneg_right (by linarith only [ht0_sq]) ht₀_pos.le
        _ = 2 * t₀ ^ 3 := by ring
        _ ≤ 2 * r ^ 3 := ht0_cube
    have h2 : (1 / 10 : ℝ) * r ^ 4 ≤ ((t₀ ^ 2 + t₀) * t₀) / ε := by
      rw [hr4]; exact (le_of_mul_le_mul_right (by linarith only [hA_sq_lower, hA_sq_upper] :
        ((1 / 10 : ℝ) * d) * n ≤ (((t₀ ^ 2 + t₀) / ε) * t₀) * n) hn_pos).trans_eq (by ring)
    exact h2.trans ((div_le_div_of_nonneg_right h1 hε0.le).trans_eq (by ring))
  have hr_le : r ≤ 20 / ε := by
    have hmul : r * ((1 / 10 : ℝ) * r ^ 3) ≤ (20 / ε) * ((1 / 10 : ℝ) * r ^ 3) := by
      linarith only [hr_upper,
        (by ring : r * ((1 / 10 : ℝ) * r ^ 3) = (1 / 10 : ℝ) * r ^ 4),
        (by ring : (20 / ε) * ((1 / 10 : ℝ) * r ^ 3) = (2 / ε) * r ^ 3)]
    exact le_of_mul_le_mul_right hmul (mul_pos (by norm_num) (pow_pos hr_pos 3))
  linarith only [h20_lt_r, hr_le]

private lemma card_filter_gt_le {V : Type*} [Fintype V] {f : V → ℝ} (hf : ∀ v, 0 ≤ f v)
    {c S : ℝ} (hc : 0 < c) (hS : ∑ v : V, f v ≤ S) :
    (#(Finset.univ.filter fun v ↦ c < f v) : ℝ) ≤ S / c := by
  refine (le_div_iff₀ hc).mpr ?_
  calc (#(Finset.univ.filter fun v ↦ c < f v) : ℝ) * c
    _ = ∑ _v ∈ Finset.univ.filter fun v ↦ c < f v, c := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
    _ ≤ ∑ v ∈ Finset.univ.filter fun v ↦ c < f v, f v :=
      Finset.sum_le_sum fun _ hv ↦ (Finset.mem_filter.mp hv).2.le
    _ ≤ ∑ v : V, f v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hf v
    _ ≤ S := hS

/-- **Räty–Sudakov–Tomon Sub-Half Density Discrepancy Bound**: for every `0 < ε`, there exist
`c₁ > 0` and `N₁ ≥ 2` such that every finite simple graph `G` on `n ≥ N₁` vertices with
`n ^ (4 / 5) ≤ G.averageDegree ≤ (1 / 2 - ε) * n` has positive discrepancy at least
`c₁ * G.averageDegree ^ (1 / 4) * n / Real.log n`. -/
theorem positiveDiscrepancy_subhalf_bound {ε : ℝ} (hε0 : 0 < ε) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N₁ : ℕ, 2 ≤ N₁ ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₁ ≤ Fintype.card V → (Fintype.card V : ℝ) ^ (4 / 5 : ℝ) ≤ G.averageDegree →
        G.averageDegree ≤ (1 / 2 - ε) * (Fintype.card V : ℝ) →
        c₁ * (G.averageDegree ^ (1 / 4 : ℝ) * (Fintype.card V : ℝ)) /
            Real.log (Fintype.card V : ℝ) ≤ G.positiveDiscrepancy := by
  refine ⟨(1 / 100000 : ℝ), by norm_num,
    max (40000 ^ 5) (max (Nat.ceil (1 / ε) + 2) ((Nat.ceil (20 / ε) + 1) ^ 5)),
    le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro V _ G _ hN hd_lower hd_upper; classical
  let c₁ : ℝ := 1 / 100000; let n : ℝ := (Fintype.card V : ℝ)
  let d : ℝ := G.averageDegree; let D : ℝ := G.positiveDiscrepancy
  by_contra hlt; push Not at hlt
  obtain ⟨hx_ge, hx_le_r, hr4, hx5, h20_lt_x, hlog_ge, hεp, hD_half⟩ :=
    subhalf_root_and_density_bounds G hε0 hN hd_lower hd_upper
  let x : ℝ := n ^ (1 / 5 : ℝ); let r : ℝ := d ^ (1 / 4 : ℝ)
  have hr_ge : (40000 : ℝ) ≤ r := hx_ge.trans hx_le_r
  have hV2 : 2 ≤ Fintype.card V := le_trans (by norm_num) (le_trans (le_max_left _ _) hN)
  have hn_pos : 0 < n := by linarith only [(by dsimp [n]; exact_mod_cast hV2 : (2 : ℝ) ≤ n)]
  have hr_pos : 0 < r := by linarith only [hr_ge]
  have hd_pos : 0 < d := by dsimp only [d]; rw [← hr4]; positivity
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_ge]
  have hD_lt : D < c₁ * r * n / Real.log n := by simpa only [c₁, r, n, D, mul_assoc] using hlt
  obtain ⟨y, hy_psd, hy_sum⟩ := PaperLib.Optimization.exists_diag_ge_of_bounded_zeroDiag hV2
    (isHermitian_discrepancyMatrix G) (discrepancyMatrix_apply_self G)
    (abs_discrepancyMatrix_apply_le_one G) (B := 8 * D)
    (fun σ hσ ↦ dotProduct_discrepancyMatrix_mulVec_le_of_abs_le_one G fun i ↦ by
      rcases hσ i with h | h <;> rw [h] <;> norm_num)
  have hy_sum_lt : ∑ v : V, y v < 336 * c₁ * r * n := lt_of_le_of_lt (hy_sum.trans
    ((mul_le_mul_of_nonneg_left (by linarith only [hD_half] : 8 * D + 2 ≤ 12 * D)
      (by positivity)).trans_eq (by ring))) ((mul_lt_mul_of_pos_left hD_lt
        (by positivity : 0 < 336 * Real.log n)).trans_eq (by field_simp [hlog_pos.ne']))
  have hdeg_dev : ∑ v : V, |(G.degree v : ℝ) - d| ≤ (1 / 10000 : ℝ) * d * n := by
    have hD_r6 : D ≤ r ^ 6 := hD_lt.le.trans (by
      rw [show c₁ * r * n / Real.log n = (c₁ / Real.log n) * (r * n) by ring]
      nth_rw 2 [(by dsimp only [x, n]; exact hx5.symm : n = x ^ 5)]
      have hlog_le : c₁ / Real.log n ≤ 1 :=
        (div_le_one hlog_pos).mpr ((by norm_num : c₁ ≤ 1 / 2).trans hlog_ge)
      have hrn_le : r * x ^ 5 ≤ r ^ 6 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx_le_r 5)
          hr_pos.le).trans_eq (by ring)
      exact (mul_le_mul hlog_le hrn_le (by positivity) (by positivity)).trans_eq (one_mul _))
    have hsq : (2 * Real.sqrt (2 * D)) ^ 2 ≤ ((1 / 10000 : ℝ) * d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith only [hD_half])]
      exact (by linarith only [hD_r6] : (2 : ℝ) ^ 2 * (2 * D) ≤ 8 * r ^ 6).trans
        ((mul_le_mul_of_nonneg_right (by linarith only [pow_le_pow_left₀ (by norm_num) hr_ge 2] :
          8 ≤ (1 / 10000 ^ 2 : ℝ) * r ^ 2) (pow_nonneg hr_pos.le 6)).trans_eq
            (by dsimp only [d]; rw [← hr4]; ring))
    exact (sum_abs_degree_sub_averageDegree_le G hV2).trans ((by ring : 2 * n * Real.sqrt (2 * D) =
      (2 * Real.sqrt (2 * D)) * n).trans_le ((mul_le_mul_of_nonneg_right ((sq_le_sq₀ (by positivity)
        (by positivity)).mp hsq) hn_pos.le).trans_eq (by ring)))
  let t₀ : ℝ := (336 / 1000 : ℝ) * r; let W₁ := Finset.univ.filter fun v ↦ t₀ < y v
  let W₂ := Finset.univ.filter fun v ↦ (1 / 100 : ℝ) * d < |(G.degree v : ℝ) - d|
  have hy_nonneg (v : V) : 0 ≤ y v := by
    have hdiag := hy_psd.diag_nonneg (i := v)
    simpa only [Matrix.sub_apply, Matrix.diagonal_apply, ↓reduceIte,
      discrepancyMatrix_apply_self, sub_zero] using hdiag
  have ht0_pos : 0 < t₀ := by dsimp [t₀]; linarith only [hr_ge]
  have hW₁_card : (#W₁ : ℝ) ≤ n / 100 := (card_filter_gt_le hy_nonneg ht0_pos
    hy_sum_lt.le).trans_eq (by dsimp [t₀, c₁]; field_simp [hr_pos.ne']; ring)
  have hW₂_card : (#W₂ : ℝ) ≤ n / 100 := (card_filter_gt_le (fun _ ↦ abs_nonneg _)
    (by positivity) hdeg_dev).trans_eq (by field_simp [hd_pos.ne']; ring)
  let U_fin : Finset V := (W₁ ∪ W₂)ᶜ
  have hU_compl_le : (#U_finᶜ : ℝ) ≤ (#W₁ : ℝ) + (#W₂ : ℝ) := by
    exact_mod_cast (show U_finᶜ = W₁ ∪ W₂ from compl_compl _) ▸ Finset.card_union_le W₁ W₂
  have hU_compl_card : (#U_finᶜ : ℝ) ≤ n / 50 := by
    linarith only [hU_compl_le, hW₁_card, hW₂_card]
  have hdeg_del : ∑ w ∈ U_finᶜ, (G.degree w : ℝ) ≤ (1 / 25 : ℝ) * d * n := by
    have hsplit : ∑ w ∈ U_finᶜ, (G.degree w : ℝ) =
        ∑ w ∈ U_finᶜ, ((G.degree w : ℝ) - d) + (#U_finᶜ : ℝ) * d := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_abs : ∑ w ∈ U_finᶜ, ((G.degree w : ℝ) - d) ≤ ∑ v : V, |(G.degree v : ℝ) - d| :=
      (Finset.sum_le_sum fun w (_ : w ∈ U_finᶜ) ↦ le_abs_self ((G.degree w : ℝ) - d)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _)
    have hUd : (#U_finᶜ : ℝ) * d ≤ (1 / 50 : ℝ) * d * n :=
      (mul_le_mul_of_nonneg_right hU_compl_card hd_pos.le).trans_eq (by ring)
    linarith only [hsplit, hsum_abs, hdeg_dev, hUd, mul_nonneg hd_pos.le hn_pos.le]
  have hm_ge : (98 / 100 : ℝ) * n ≤ (Fintype.card U_fin : ℝ) := by
    have hcard : (#U_fin : ℝ) + (#U_finᶜ : ℝ) = n := by
      dsimp [n]; exact_mod_cast Finset.card_add_card_compl U_fin
    rw [Fintype.card_coe]; linarith only [hcard, hU_compl_card]
  have ht₀_ge1 : 1 ≤ t₀ := by dsimp only [t₀]; linarith only [hr_ge]
  have ht₀_le_r : t₀ ≤ r := by dsimp only [t₀]; linarith only [hr_pos]
  exact subhalf_matrix_contradiction G hV2 hε0 ht₀_ge1 ht₀_le_r hr_ge hr4
    (h20_lt_x.trans_le hx_le_r) hεp hd_upper
    (by linarith only [pow_le_pow_left₀ (by norm_num) hx_ge 5, hx5]) hy_psd U_fin
    hm_ge hU_compl_card (fun u ↦ not_lt.mp fun h1 ↦ (Finset.mem_compl.mp u.property)
      (Finset.mem_union_left W₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)))
    (fun u ↦ not_lt.mp fun h2 ↦ (Finset.mem_compl.mp u.property)
      (Finset.mem_union_right W₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)))
    hdeg_dev hdeg_del

end PaperLib.SimpleGraph
