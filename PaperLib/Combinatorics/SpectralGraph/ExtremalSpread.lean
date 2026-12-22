/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SplitSpread

import PaperLib.Combinatorics.SpectralGraph.SplitSpreadReduction
import PaperLib.Combinatorics.SpectralGraph.SpreadStability

/-!
# Structural Characterization of Maximum-Spread Graphs

Vertex-cloning convexity, three-part equitable reduction, cubic Vieta elimination, and split-graph
optimality proving that every sufficiently large finite simple graph maximizing
`SimpleGraph.graphSpread` is isomorphic to `SimpleGraph.splitCliqueIndepJoin n`
(`K_{⌊2n/3⌋} ∨ K̄_{⌈n/3⌉}`), completing the stability-to-exact proof of Theorem 1.1 of
Breen, Riasanovsky, Tait, and Urschel (2022).

## Main declarations

- `PaperLib.exists_forall_isMax_graphSpread_iso_splitCliqueIndepJoin`: there exists `N₀ ≥ 2` such
  that for every `n ≥ N₀`, every maximizer `G` of `SimpleGraph.graphSpread` on `Fin n` satisfies
  `Nonempty (G ≃g SimpleGraph.splitCliqueIndepJoin n)`.

## References

- J. Breen, A. W. N. Riasanovsky, M. Tait, and J. Urschel, *Maximum spread of graphs and bipartite
  graphs*, Communications of the American Mathematical Society **2** (2022), 417–480.
  DOI: `10.1090/cams/14`.
* Susie Lu, John Urschel, *On the Maximum Spread of Non-Negative Matrices*, arXiv:2508.05760
  (2025) (CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib

/-! ### 1. Ideal Constants and Helper Identities -/

section IdealAlgebra

private lemma sqrt_three_bounds : (19 / 11 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 26 / 15 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private noncomputable def lpId : ℝ := (1 + Real.sqrt 3) / 3
private noncomputable def lmId : ℝ := (Real.sqrt 3 - 1) / 3
private noncomputable def c1Id : ℝ := Real.sqrt ((3 + Real.sqrt 3) / 4)
private noncomputable def c2Id : ℝ := Real.sqrt ((3 - Real.sqrt 3) / 4)
private noncomputable def c3Id : ℝ := Real.sqrt ((3 - Real.sqrt 3) / 2)
private noncomputable def c4Id : ℝ := Real.sqrt ((3 + Real.sqrt 3) / 2)

private lemma c1Id_sq : c1Id ^ 2 = (3 + Real.sqrt 3) / 4 :=
  Real.sq_sqrt (by linarith only [sqrt_three_bounds.left])

private lemma c2Id_sq : c2Id ^ 2 = (3 - Real.sqrt 3) / 4 :=
  Real.sq_sqrt (by linarith only [sqrt_three_bounds.right])

private lemma c3Id_sq : c3Id ^ 2 = (3 - Real.sqrt 3) / 2 :=
  Real.sq_sqrt (by linarith only [sqrt_three_bounds.right])

private lemma c4Id_sq : c4Id ^ 2 = (3 + Real.sqrt 3) / 2 :=
  Real.sq_sqrt (by linarith only [sqrt_three_bounds.left])

private lemma c1Id_pos : 0 < c1Id :=
  Real.sqrt_pos.mpr (by linarith only [sqrt_three_bounds.left])

private lemma c2Id_pos : 0 < c2Id :=
  Real.sqrt_pos.mpr (by linarith only [sqrt_three_bounds.right])

private lemma c3Id_pos : 0 < c3Id :=
  Real.sqrt_pos.mpr (by linarith only [sqrt_three_bounds.right])

private lemma c4Id_pos : 0 < c4Id :=
  Real.sqrt_pos.mpr (by linarith only [sqrt_three_bounds.left])

private lemma c3Id_eq : c3Id = (Real.sqrt 3 - 1) * c1Id := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : c3Id ^ 2 = ((Real.sqrt 3 - 1) * c1Id) ^ 2 := by
    rw [mul_pow, c3Id_sq, c1Id_sq]; linear_combination -(1 + Real.sqrt 3) / 4 * hs3
  have hrhs : 0 < (Real.sqrt 3 - 1) * c1Id :=
    mul_pos (by linarith only [sqrt_three_bounds.left]) c1Id_pos
  nlinarith only [hsq, c3Id_pos, hrhs]

private lemma c4Id_eq : c4Id = (Real.sqrt 3 + 1) * c2Id := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : c4Id ^ 2 = ((Real.sqrt 3 + 1) * c2Id) ^ 2 := by
    rw [mul_pow, c4Id_sq, c2Id_sq]; linear_combination (Real.sqrt 3 - 1) / 4 * hs3
  have hrhs : 0 < (Real.sqrt 3 + 1) * c2Id :=
    mul_pos (by linarith only [sqrt_three_bounds.left]) c2Id_pos
  nlinarith only [hsq, c4Id_pos, hrhs]

private lemma c1_c3_prod : c1Id * c3Id = Real.sqrt 3 / 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [c3Id_eq, show c1Id * ((Real.sqrt 3 - 1) * c1Id) = (Real.sqrt 3 - 1) * c1Id ^ 2 by ring,
    c1Id_sq]
  linear_combination hs3 / 4

private lemma c2_c4_prod : c2Id * c4Id = Real.sqrt 3 / 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [c4Id_eq, show c2Id * ((Real.sqrt 3 + 1) * c2Id) = (Real.sqrt 3 + 1) * c2Id ^ 2 by ring,
    c2Id_sq]
  linear_combination -hs3 / 4

private lemma ideal_consts_bounds :
    (9 / 10 : ℝ) < lpId ∧ lpId < 1 ∧
    (22 / 100 : ℝ) < lmId ∧ lmId < 3 / 10 ∧
    (1 : ℝ) < c1Id ∧ c1Id < 6 / 5 ∧
    (1 / 2 : ℝ) < c2Id ∧ c2Id < 3 / 5 ∧
    (7 / 10 : ℝ) < c3Id ∧ c3Id < 9 / 10 ∧
    (3 / 2 : ℝ) < c4Id ∧ c4Id < 8 / 5 := by
  have ⟨hlo, hhi⟩ := sqrt_three_bounds
  refine ⟨by simp only [lpId]; linarith, by simp only [lpId]; linarith,
    by simp only [lmId]; linarith, by simp only [lmId]; linarith,
    by nlinarith only [c1Id_sq, c1Id_pos, hlo], by nlinarith only [c1Id_sq, c1Id_pos, hhi],
    by nlinarith only [c2Id_sq, c2Id_pos, hhi], by nlinarith only [c2Id_sq, c2Id_pos, hlo],
    by nlinarith only [c3Id_sq, c3Id_pos, hhi], by nlinarith only [c3Id_sq, c3Id_pos, hlo],
    by nlinarith only [c4Id_sq, c4Id_pos, hlo], by nlinarith only [c4Id_sq, c4Id_pos, hhi]⟩

private lemma c4Id_bounds : (3 / 2 : ℝ) < c4Id ∧ c4Id < 8 / 5 :=
  ⟨by nlinarith only [c4Id_sq, c4Id_pos, sqrt_three_bounds.left],
   by nlinarith only [c4Id_sq, c4Id_pos, sqrt_three_bounds.right]⟩

private lemma ideal_quad_id (α β : ℝ) :
    (c1Id * α + c3Id * β) ^ 2 / lpId + (c2Id * α - c4Id * β) ^ 2 / lmId =
      (3 * Real.sqrt 3 / 2) * (α ^ 2 - 2 * α * β + 4 * β ^ 2) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlp : 0 < lpId := by linarith only [ideal_consts_bounds.left]
  have hlm : 0 < lmId := by linarith only [ideal_consts_bounds.right.right.left]
  have hr1 : c1Id ^ 2 / lpId = 3 * Real.sqrt 3 / 4 := by
    rw [c1Id_sq, div_eq_iff hlp.ne']; simp only [lpId]; linear_combination (-1 / 4 : ℝ) * hs3
  have hr2 : c2Id ^ 2 / lmId = 3 * Real.sqrt 3 / 4 := by
    rw [c2Id_sq, div_eq_iff hlm.ne']; simp only [lmId]; linear_combination (-1 / 4 : ℝ) * hs3
  rw [c3Id_eq, c4Id_eq]
  have h1 : (c1Id * α + (Real.sqrt 3 - 1) * c1Id * β) ^ 2 / lpId =
      (c1Id ^ 2 / lpId) * (α + (Real.sqrt 3 - 1) * β) ^ 2 := by ring
  have h2 : (c2Id * α - (Real.sqrt 3 + 1) * c2Id * β) ^ 2 / lmId =
      (c2Id ^ 2 / lmId) * (α - (Real.sqrt 3 + 1) * β) ^ 2 := by ring
  rw [h1, h2, hr1, hr2]
  linear_combination (3 * Real.sqrt 3 / 2 * β ^ 2) * hs3

private lemma ideal_target_eq : lpId * c1Id ^ 2 + lmId * c2Id ^ 2 = 2 / Real.sqrt 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := by linarith only [sqrt_three_bounds.left]
  rw [c1Id_sq, c2Id_sq, eq_div_iff hs3_pos.ne']
  simp only [lpId, lmId]
  linear_combination (2 / 3 : ℝ) * hs3

private lemma ideal_linear_rels :
    (2 / 3 : ℝ) * c1Id + (1 / 3 : ℝ) * c3Id = lpId * c1Id ∧
    (2 / 3 : ℝ) * (-c2Id) + (1 / 3 : ℝ) * c4Id = lmId * c2Id ∧
    (2 / 3 : ℝ) * c1Id / lpId = c3Id ∧
    (2 / 3 : ℝ) * c2Id / lmId = c4Id ∧
    (1 / 3 : ℝ) * c3Id / lpId = (2 - Real.sqrt 3) * c1Id ∧
    (1 / 3 : ℝ) * c4Id / lmId = (2 + Real.sqrt 3) * c2Id := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlp : 0 < lpId := by linarith only [ideal_consts_bounds.left]
  have hlm : 0 < lmId := by linarith only [ideal_consts_bounds.right.right.left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c3Id_eq]; simp only [lpId]; ring
  · rw [c4Id_eq]; simp only [lmId]; ring
  · rw [div_eq_iff hlp.ne', c3Id_eq]; simp only [lpId]; linear_combination -c1Id / 3 * hs3
  · rw [div_eq_iff hlm.ne', c4Id_eq]; simp only [lmId]; linear_combination -c2Id / 3 * hs3
  · rw [div_eq_iff hlp.ne', c3Id_eq]; simp only [lpId]; linear_combination (c1Id / 3) * hs3
  · rw [div_eq_iff hlm.ne', c4Id_eq]; simp only [lmId]; linear_combination (-c2Id / 3) * hs3

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∑ i ∈ s, f i * g i| ≤
      Real.sqrt (∑ i ∈ s, (f i) ^ 2) * Real.sqrt (∑ i ∈ s, (g i) ^ 2) := by
  have h1 : 0 ≤ ∑ i ∈ s, (f i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul h1, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s f g)

private lemma sum_abs_le_sqrt_card_mul_norm {n : ℕ} (f : Fin n → ℝ) (s : Finset (Fin n)) :
    |∑ i ∈ s, f i| ≤ Real.sqrt n * Real.sqrt (∑ i : Fin n, (f i) ^ 2) := by
  have h1 : ∑ i ∈ s, f i = ∑ i ∈ s, (1 : ℝ) * f i := by simp
  rw [h1]
  have hcs := sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ (1 : ℝ)) f
  have hc : (s.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by simpa using Finset.card_le_univ s)
  have hsq1 : ∑ _i ∈ s, (1 : ℝ) ^ 2 ≤ (n : ℝ) := by simpa using hc
  have hsq2 : ∑ i ∈ s, (f i) ^ 2 ≤ ∑ i : Fin n, (f i) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hsq1) (Real.sqrt_le_sqrt hsq2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end IdealAlgebra

/-! ### 2. Vertex-Cloning, Exact Edge Classification, and Split Isomorphism Helpers -/

section StructuralHelpers

private lemma clone_vertex_quad_lower_bound {n : ℕ} (hn10 : 10 ^ 10 ≤ n)
    {ε : ℝ} (hε_eq : ε = (1 : ℝ) / 10 ^ 10)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.graphSpread ≤ G.graphSpread)
    {u v : Fin n → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu1 : dotProduct u u = 1)
    (hv1 : dotProduct v v = 1)
    (hu_eig : G.adjMatrix ℝ *ᵥ u = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue • u)
    (hv_eig : G.adjMatrix ℝ *ᵥ v = (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue • v)
    (hlp_close : |(G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue / (n : ℝ) - lpId| ≤ 2 * ε)
    (hlm_close : |-(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue / (n : ℝ) - lmId| ≤ 2 * ε)
    (hU_le2 : ∀ x, Real.sqrt n * u x ≤ 2)
    (hV_le6 : ∀ x, |Real.sqrt n * v x| ≤ 6)
    (hsum_u_close : |(∑ j : Fin n, u j) / Real.sqrt n - lpId * c1Id| ≤ 28 * ε)
    (hsum_v_close : |(∑ j : Fin n, v j) / Real.sqrt n - lmId * c2Id| ≤ 53 * ε)
    (x : Fin n) :
    2 / Real.sqrt 3 - 1000 * ε ≤
      lpId * (Real.sqrt n * u x) ^ 2 + lmId * (Real.sqrt n * v x) ^ 2 := by
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hε_small : ε ≤ 1 / 1000 := by rw [hε_eq]; norm_num
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hinv_le : 1 / (n : ℝ) ≤ ε := by rw [hε_eq]; gcongr; exact_mod_cast hn10
  have : Nonempty (Fin n) := ⟨x⟩
  set A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  have hA_symm : A.IsSymm := G.isSymm_adjMatrix (α := ℝ)
  set lam1 : ℝ := hA_symm.maxEigenvalue
  set lamn : ℝ := hA_symm.minEigenvalue
  set U : Fin n → ℝ := fun i ↦ Real.sqrt n * u i
  set V : Fin n → ℝ := fun i ↦ Real.sqrt n * v i
  have hU_nn : ∀ y, 0 ≤ U y := fun y ↦ mul_nonneg hsqn_pos.le (hu_nn y)
  have hlp_ge : (4 / 5 : ℝ) ≤ lam1 / (n : ℝ) := by
    linarith only [(abs_le.mp hlp_close).left, ideal_consts_bounds.left, hε_small]
  have hlm_ge : (1 / 5 : ℝ) ≤ -lamn / (n : ℝ) := by
    linarith only [(abs_le.mp hlm_close).left, ideal_consts_bounds.right.right.left, hε_small]
  let H : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ i ≠ j ∧ (i = x ∨ j = x ∨ G.Adj i j)
      symm := ⟨fun i j ⟨hne, h⟩ ↦ ⟨hne.symm, by
        rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h.symm)⟩⟩
      loopless := ⟨fun i ⟨h, _⟩ ↦ h rfl⟩ }
  let hDecH : DecidableRel H.Adj :=
    fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (i = x ∨ j = x ∨ G.Adj i j)))
  let u' : Fin n → ℝ := fun i ↦ if i = x then c1Id / Real.sqrt n else u i
  let v' : Fin n → ℝ := fun i ↦ if i = x then -c2Id / Real.sqrt n else v i
  have hdu : dotProduct u' u' = 1 + (c1Id ^ 2 - (U x) ^ 2) / (n : ℝ) := by
    have hrew : ∀ i : Fin n, u' i * u' i =
        u i * u i + if i = x then (c1Id ^ 2 - (U x) ^ 2) / (n : ℝ) else 0 := fun i ↦ by
      by_cases hix : i = x
      · subst hix; simp only [u', ite_true, U, mul_pow, hsqn_sq]
        rw [← sq, div_pow, hsqn_sq]; field_simp [hn_pos.ne']; ring
      · simp [u', hix]
    simp only [dotProduct, hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [show ∑ i : Fin n, u i * u i = 1 from hu1]
  have hdv : dotProduct v' v' = 1 + (c2Id ^ 2 - (V x) ^ 2) / (n : ℝ) := by
    have hrew : ∀ i : Fin n, v' i * v' i =
        v i * v i + if i = x then (c2Id ^ 2 - (V x) ^ 2) / (n : ℝ) else 0 := fun i ↦ by
      by_cases hix : i = x
      · subst hix; simp only [v', ite_true, V, mul_pow, hsqn_sq]
        rw [← sq, neg_div, neg_sq, div_pow, hsqn_sq]; field_simp [hn_pos.ne']; ring
      · simp [v', hix]
    simp only [dotProduct, hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [show ∑ i : Fin n, v i * v i = 1 from hv1]
  have hquad_H : ∀ (w : Fin n → ℝ) (val lam : ℝ), A *ᵥ w = lam • w → dotProduct w w = 1 →
      let w' : Fin n → ℝ := fun i ↦ if i = x then val else w i
      dotProduct w' ((@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) *ᵥ w') =
        lam * (1 - 2 * (w x) ^ 2) + 2 * val * ((∑ j : Fin n, w j) - w x) := by
    intro w val lam hweig hw1 w'
    have hH_split : ∀ i j : Fin n,
        w' i * ((@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) i j * w' j) =
          w i * (A i j * w j)
          + (if i = x then (if j ≠ x then val * w j else 0) - w x * (A x j * w j) else 0)
          + (if j = x then (if i ≠ x then w i * val else 0) - w i * (A i x * w x) else 0) := by
      intro i j
      by_cases hix : i = x <;> by_cases hjx : j = x
      · subst hix; subst hjx; simp [w', H, A, SimpleGraph.adjMatrix_apply]
      · subst hix; simp [w', H, A, SimpleGraph.adjMatrix_apply, Ne.symm hjx, hjx]
      · subst hjx; simp [w', H, A, SimpleGraph.adjMatrix_apply, hix]
      · by_cases hadj : G.Adj i j
        · simp [w', H, A, SimpleGraph.adjMatrix_apply, hix, hjx, hadj, hadj.ne]
        · simp [w', H, A, SimpleGraph.adjMatrix_apply, hix, hjx, hadj]
    have hbase : ∑ i : Fin n, ∑ j : Fin n, w i * (A i j * w j) = lam := by
      have h1 : dotProduct w (A *ᵥ w) = lam := by
        rw [hweig, dotProduct_smul, hw1, smul_eq_mul, mul_one]
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum] using h1
    have hrow_x : ∑ j : Fin n, w x * (A x j * w j) = lam * (w x) ^ 2 := by
      have h1 := congrFun hweig x
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
      rw [← Finset.mul_sum, h1]; ring
    have hcol_x : ∑ i : Fin n, w i * (A i x * w x) = lam * (w x) ^ 2 := by
      calc ∑ i : Fin n, w i * (A i x * w x)
          = ∑ i : Fin n, w x * (A x i * w i) := Finset.sum_congr rfl fun i _ ↦ by
              rw [hA_symm.apply i x]; ring
        _ = lam * (w x) ^ 2 := hrow_x
    have hval_sum : ∑ j : Fin n, (if j ≠ x then val * w j else 0) =
        val * ((∑ j : Fin n, w j) - w x) := by
      have : ∀ j : Fin n, (if j ≠ x then val * w j else 0) =
          val * w j - if j = x then val * w x else 0 := fun j ↦ by
        by_cases h : j = x <;> simp [h]
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.mul_sum]; ring
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hH_split, Finset.sum_add_distrib]
    have ht1 : ∑ i : Fin n, ∑ j : Fin n,
        (if i = x then (if j ≠ x then val * w j else 0) - w x * (A x j * w j) else 0) =
        val * ((∑ j : Fin n, w j) - w x) - lam * (w x) ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_sub_distrib, hval_sum, hrow_x]
    have ht2 : ∑ i : Fin n, ∑ j : Fin n,
        (if j = x then (if i ≠ x then w i * val else 0) - w i * (A i x * w x) else 0) =
        val * ((∑ j : Fin n, w j) - w x) - lam * (w x) ^ 2 := by
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_sub_distrib, hcol_x]
      congr 1; simpa [mul_comm] using hval_sum
    rw [hbase, ht1, ht2]; ring
  have hHu := hquad_H u (c1Id / Real.sqrt n) lam1 hu_eig hu1
  have hHv := hquad_H v (-c2Id / Real.sqrt n) lamn hv_eig hv1
  have hH_symm := @SimpleGraph.isSymm_adjMatrix ℝ _ H hDecH _ _
  have hdu_ge : (9 / 10 : ℝ) ≤ dotProduct u' u' := by
    have hU2 : (U x) ^ 2 ≤ 4 := by nlinarith only [hU_nn x, hU_le2 x]
    have h1 : -4 ≤ c1Id ^ 2 - (U x) ^ 2 := by nlinarith only [hU2, c1Id_pos]
    have h2 : (-4 : ℝ) / (n : ℝ) ≤ (c1Id ^ 2 - (U x) ^ 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right h1 hn_pos.le
    have h3 : (-4 : ℝ) * ε ≤ (-4 : ℝ) / (n : ℝ) := by
      rw [show (-4 : ℝ) / (n : ℝ) = (-4 : ℝ) * (1 / (n : ℝ)) by ring]; nlinarith only [hinv_le]
    rw [hdu]; linarith only [h2, h3, hε_small]
  have hdv_ge : (9 / 10 : ℝ) ≤ dotProduct v' v' := by
    have hV2 : (V x) ^ 2 ≤ 36 := by
      have := hV_le6 x; nlinarith only [this, sq_abs (V x), abs_nonneg (V x)]
    have h1 : -36 ≤ c2Id ^ 2 - (V x) ^ 2 := by nlinarith only [hV2, c2Id_pos]
    have h2 : (-36 : ℝ) / (n : ℝ) ≤ (c2Id ^ 2 - (V x) ^ 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right h1 hn_pos.le
    have h3 : (-36 : ℝ) * ε ≤ (-36 : ℝ) / (n : ℝ) := by
      rw [show (-36 : ℝ) / (n : ℝ) = (-36 : ℝ) * (1 / (n : ℝ)) by ring]; nlinarith only [hinv_le]
    rw [hdv]; linarith only [h2, h3, hε_small]
  have hdu_pos : 0 < dotProduct u' u' := by linarith only [hdu_ge]
  have hdv_pos : 0 < dotProduct v' v' := by linarith only [hdv_ge]
  have hH_le : @SimpleGraph.graphSpread _ _ _ H hDecH ≤ G.graphSpread := @hmax H hDecH
  rw [SimpleGraph.graphSpread_def, SimpleGraph.graphSpread_def,
    hH_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue,
    hA_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue] at hH_le
  have hray_u := hH_symm.dotProduct_mulVec_le_maxEigenvalue_mul u'
  have hray_v := hH_symm.minEigenvalue_mul_dotProduct_le v'
  have hq_ineq : 0 ≤ (lam1 * dotProduct u' u' -
      dotProduct u' ((@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) *ᵥ u')) / dotProduct u' u' +
    (dotProduct v' ((@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) *ᵥ v') -
      lamn * dotProduct v' v') / dotProduct v' v' := by
    have h1 : dotProduct u' ((@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) *ᵥ u') /
        dotProduct u' u' ≤ hH_symm.maxEigenvalue := (div_le_iff₀ hdu_pos).mpr hray_u
    have h2 : hH_symm.minEigenvalue ≤
        dotProduct v' ((@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) *ᵥ v') / dotProduct v' v' :=
      (le_div_iff₀ hdv_pos).mpr hray_v
    rw [sub_div, sub_div, mul_div_cancel_right₀ _ hdu_pos.ne',
      mul_div_cancel_right₀ _ hdv_pos.ne']
    linarith only [h1, h2, hH_le]
  set T1 : ℝ := (lam1 / (n : ℝ)) * (c1Id ^ 2 + (U x) ^ 2) -
    2 * c1Id * ((∑ j : Fin n, u j) / Real.sqrt n) + 2 * c1Id * U x / (n : ℝ)
  set T2 : ℝ := (-lamn / (n : ℝ)) * (c2Id ^ 2 + (V x) ^ 2) -
    2 * c2Id * ((∑ j : Fin n, v j) / Real.sqrt n) + 2 * c2Id * V x / (n : ℝ)
  have hT1_eq : lam1 * dotProduct u' u' -
      dotProduct u' ((@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) *ᵥ u') = T1 := by
    rw [hdu, hHu]
    have hu2 : (u x) ^ 2 = (U x) ^ 2 / (n : ℝ) := by
      simp only [U, mul_pow, hsqn_sq]; field_simp [hn_pos.ne']
    have hu_eq : u x = U x / Real.sqrt n := by simp only [U]; field_simp [hsqn_pos.ne']
    have hprod : c1Id / Real.sqrt n * (U x / Real.sqrt n) = c1Id * U x / (n : ℝ) := by
      rw [div_mul_div_comm, ← sq, hsqn_sq]
    rw [hu2, hu_eq]; simp only [T1]
    linear_combination 2 * hprod
  have hT2_eq : dotProduct v' ((@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) *ᵥ v') -
      lamn * dotProduct v' v' = T2 := by
    rw [hdv, hHv]
    have hv2 : (v x) ^ 2 = (V x) ^ 2 / (n : ℝ) := by
      simp only [V, mul_pow, hsqn_sq]; field_simp [hn_pos.ne']
    have hv_eq : v x = V x / Real.sqrt n := by simp only [V]; field_simp [hsqn_pos.ne']
    have hprod : c2Id / Real.sqrt n * (V x / Real.sqrt n) = c2Id * V x / (n : ℝ) := by
      rw [div_mul_div_comm, ← sq, hsqn_sq]
    rw [hv2, hv_eq]; simp only [T2]
    linear_combination 2 * hprod
  have hT1_err : T1 ≤ lpId * (U x) ^ 2 - lpId * c1Id ^ 2 + 85 * ε := by
    have hU2 : (U x) ^ 2 ≤ 4 := by nlinarith only [hU_nn x, hU_le2 x]
    have hc1_le : c1Id ≤ 6 / 5 := ideal_consts_bounds.right.right.right.right.right.left.le
    have h1 : (lam1 / (n : ℝ) - lpId) * (c1Id ^ 2 + (U x) ^ 2) ≤ 12 * ε := by
      have hhi := (abs_le.mp hlp_close).right
      have hsum_le : c1Id ^ 2 + (U x) ^ 2 ≤ 6 := by nlinarith only [hc1_le, c1Id_pos, hU2]
      calc (lam1 / (n : ℝ) - lpId) * (c1Id ^ 2 + (U x) ^ 2)
          ≤ (2 * ε) * (c1Id ^ 2 + (U x) ^ 2) :=
            mul_le_mul_of_nonneg_right hhi (by positivity)
        _ ≤ 12 * ε := by nlinarith only [hsum_le, hε_pos]
    have h2 : 2 * c1Id * (lpId * c1Id - (∑ j : Fin n, u j) / Real.sqrt n) ≤ 68 * ε := by
      have hlo := (abs_le.mp hsum_u_close).left
      nlinarith only [hlo, hc1_le, c1Id_pos, hε_pos]
    have h3 : 2 * c1Id * U x / (n : ℝ) ≤ 5 * ε := by
      have hnum : 2 * c1Id * U x ≤ 5 := by nlinarith only [hc1_le, c1Id_pos, hU_nn x, hU_le2 x]
      calc 2 * c1Id * U x / (n : ℝ) ≤ 5 / (n : ℝ) := div_le_div_of_nonneg_right hnum hn_pos.le
        _ = 5 * (1 / (n : ℝ)) := by ring
        _ ≤ 5 * ε := by nlinarith only [hinv_le]
    simp only [T1]; linarith only [h1, h2, h3]
  have hT2_err : T2 ≤ lmId * (V x) ^ 2 - lmId * c2Id ^ 2 + 150 * ε := by
    have hV2 : (V x) ^ 2 ≤ 36 := by
      have := hV_le6 x; nlinarith only [this, sq_abs (V x), abs_nonneg (V x)]
    have hc2_le : c2Id ≤ 3 / 5 :=
      ideal_consts_bounds.right.right.right.right.right.right.right.left.le
    have h1 : (-lamn / (n : ℝ) - lmId) * (c2Id ^ 2 + (V x) ^ 2) ≤ 74 * ε := by
      have hhi := (abs_le.mp hlm_close).right
      have hsum_le : c2Id ^ 2 + (V x) ^ 2 ≤ 37 := by nlinarith only [hc2_le, c2Id_pos, hV2]
      calc (-lamn / (n : ℝ) - lmId) * (c2Id ^ 2 + (V x) ^ 2)
          ≤ (2 * ε) * (c2Id ^ 2 + (V x) ^ 2) :=
            mul_le_mul_of_nonneg_right hhi (by positivity)
        _ ≤ 74 * ε := by nlinarith only [hsum_le, hε_pos]
    have h2 : 2 * c2Id * (lmId * c2Id - (∑ j : Fin n, v j) / Real.sqrt n) ≤ 64 * ε := by
      have hlo := (abs_le.mp hsum_v_close).left
      nlinarith only [hlo, hc2_le, c2Id_pos, hε_pos]
    have h3 : 2 * c2Id * V x / (n : ℝ) ≤ 8 * ε := by
      have hnum : 2 * c2Id * V x ≤ 8 := by
        have := (abs_le.mp (hV_le6 x)).right
        nlinarith only [this, hc2_le, c2Id_pos]
      calc 2 * c2Id * V x / (n : ℝ) ≤ 8 / (n : ℝ) := div_le_div_of_nonneg_right hnum hn_pos.le
        _ = 8 * (1 / (n : ℝ)) := by ring
        _ ≤ 8 * ε := by nlinarith only [hinv_le]
    simp only [T2]; linarith only [h1, h2, h3, hε_pos]
  have hT1_abs : |T1| ≤ 6 := by
    have hU2 : (U x) ^ 2 ≤ 4 := by nlinarith only [hU_nn x, hU_le2 x]
    have hlp_hi : lam1 / (n : ℝ) ≤ 101 / 100 := by
      linarith only [(abs_le.mp hlp_close).right, ideal_consts_bounds.right.left, hε_small]
    have hc1_le : c1Id ≤ 6 / 5 := ideal_consts_bounds.right.right.right.right.right.left.le
    have hsu_hi : (∑ j : Fin n, u j) / Real.sqrt n ≤ 2 := by
      nlinarith only [(abs_le.mp hsum_u_close).right, ideal_consts_bounds.right.left, hc1_le,
        c1Id_pos, hε_small]
    have hsu_lo : 0 ≤ (∑ j : Fin n, u j) / Real.sqrt n :=
      div_nonneg (Finset.sum_nonneg fun j _ ↦ hu_nn j) hsqn_pos.le
    have hux_n : 0 ≤ 2 * c1Id * U x / (n : ℝ) ∧ 2 * c1Id * U x / (n : ℝ) ≤ 1 / 10 := by
      refine ⟨div_nonneg (by nlinarith only [c1Id_pos, hU_nn x]) hn_pos.le, ?_⟩
      have hnum : 2 * c1Id * U x ≤ 5 := by nlinarith only [hc1_le, c1Id_pos, hU_nn x, hU_le2 x]
      calc 2 * c1Id * U x / (n : ℝ) ≤ 5 * (1 / (n : ℝ)) := by
            rw [← mul_div_assoc, mul_one]; exact div_le_div_of_nonneg_right hnum hn_pos.le
        _ ≤ 5 * ε := by nlinarith only [hinv_le]
        _ ≤ 1 / 10 := by rw [hε_eq]; norm_num
    rw [abs_le]; simp only [T1]
    have hsum_le : c1Id ^ 2 + (U x) ^ 2 ≤ 55 / 10 := by nlinarith only [hc1_le, c1Id_pos, hU2]
    exact ⟨by nlinarith only [hlp_ge, hU2, hc1_le, c1Id_pos, hsu_hi, hux_n.left],
      by nlinarith only [hlp_hi, hsum_le, hc1_le, c1Id_pos, hsu_lo, hux_n.right,
        sq_nonneg (U x)]⟩
  have hT2_abs : |T2| ≤ 15 := by
    have hV2 : (V x) ^ 2 ≤ 36 := by
      have := hV_le6 x; nlinarith only [this, sq_abs (V x), abs_nonneg (V x)]
    have hlm_hi : -lamn / (n : ℝ) ≤ 2 / 5 := by
      linarith only [(abs_le.mp hlm_close).right, ideal_consts_bounds.right.right.right.left,
        hε_small]
    have hc2_le : c2Id ≤ 3 / 5 :=
      ideal_consts_bounds.right.right.right.right.right.right.right.left.le
    have hsv_lo : 0 ≤ (∑ j : Fin n, v j) / Real.sqrt n ∧
        (∑ j : Fin n, v j) / Real.sqrt n ≤ 1 := by
      have ⟨ha, hb⟩ := abs_le.mp hsum_v_close
      have hlm_lo := ideal_consts_bounds.right.right.left
      have hlm_u := ideal_consts_bounds.right.right.right.left
      have hc2_lo := ideal_consts_bounds.right.right.right.right.right.right.left
      exact ⟨by nlinarith only [ha, hlm_lo, hc2_lo, hε_small],
        by nlinarith only [hb, hlm_u, hc2_le, c2Id_pos, hε_small]⟩
    have hvx_n : |2 * c2Id * V x / (n : ℝ)| ≤ 1 / 10 := by
      rw [abs_div, abs_of_pos hn_pos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos c2Id_pos]
      have hnum : 2 * c2Id * |V x| ≤ 8 := by nlinarith only [hc2_le, c2Id_pos, hV_le6 x]
      calc 2 * c2Id * |V x| / (n : ℝ) ≤ 8 * (1 / (n : ℝ)) := by
            rw [← mul_div_assoc, mul_one]; exact div_le_div_of_nonneg_right hnum hn_pos.le
        _ ≤ 8 * ε := by nlinarith only [hinv_le]
        _ ≤ 1 / 10 := by rw [hε_eq]; norm_num
    rw [abs_le]; simp only [T2]
    exact ⟨by nlinarith only [hlm_ge, hV2, hc2_le, c2Id_pos, hsv_lo.right, (abs_le.mp hvx_n).left],
      by nlinarith only [hlm_hi, hV2, hc2_le, c2Id_pos, hsv_lo.left, (abs_le.mp hvx_n).right]⟩
  have hdu_diff : |dotProduct u' u' - 1| ≤ 4 * ε := by
    rw [hdu, add_sub_cancel_left, abs_div, abs_of_pos hn_pos]
    have hU2 : (U x) ^ 2 ≤ 4 := by nlinarith only [hU_nn x, hU_le2 x]
    have hnum : |c1Id ^ 2 - (U x) ^ 2| ≤ 4 := by
      rw [abs_le]; constructor
      · nlinarith only [hU2, c1Id_pos]
      · nlinarith only [c1Id_sq, sqrt_three_bounds.right, sq_nonneg (U x)]
    calc |c1Id ^ 2 - (U x) ^ 2| / (n : ℝ) ≤ 4 * (1 / (n : ℝ)) := by
          rw [← mul_div_assoc, mul_one]; exact div_le_div_of_nonneg_right hnum hn_pos.le
      _ ≤ 4 * ε := by nlinarith only [hinv_le]
  have hdv_diff : |dotProduct v' v' - 1| ≤ 36 * ε := by
    rw [hdv, add_sub_cancel_left, abs_div, abs_of_pos hn_pos]
    have hV2 : (V x) ^ 2 ≤ 36 := by
      have := hV_le6 x; nlinarith only [this, sq_abs (V x), abs_nonneg (V x)]
    have hnum : |c2Id ^ 2 - (V x) ^ 2| ≤ 36 := by
      rw [abs_le]; constructor
      · nlinarith only [hV2, c2Id_pos]
      · nlinarith only [c2Id_sq, sqrt_three_bounds.left, sq_nonneg (V x)]
    calc |c2Id ^ 2 - (V x) ^ 2| / (n : ℝ) ≤ 36 * (1 / (n : ℝ)) := by
          rw [← mul_div_assoc, mul_one]; exact div_le_div_of_nonneg_right hnum hn_pos.le
      _ ≤ 36 * ε := by nlinarith only [hinv_le]
  rw [hT1_eq, hT2_eq] at hq_ineq
  have hq1 : T1 / dotProduct u' u' - T1 ≤ 30 * ε := by
    have hid : T1 / dotProduct u' u' - T1 = T1 * (1 - dotProduct u' u') / dotProduct u' u' := by
      field_simp [hdu_pos.ne']
    rw [hid, div_le_iff₀ hdu_pos]
    have hle : T1 * (1 - dotProduct u' u') ≤ |T1| * |dotProduct u' u' - 1| := by
      calc T1 * (1 - dotProduct u' u') ≤ |T1 * (1 - dotProduct u' u')| := le_abs_self _
        _ = |T1| * |dotProduct u' u' - 1| := by rw [abs_mul, abs_sub_comm]
    nlinarith only [hle, hT1_abs, hdu_diff, hdu_ge, abs_nonneg T1, hε_pos]
  have hq2 : T2 / dotProduct v' v' - T2 ≤ 600 * ε := by
    have hid : T2 / dotProduct v' v' - T2 = T2 * (1 - dotProduct v' v') / dotProduct v' v' := by
      field_simp [hdv_pos.ne']
    rw [hid, div_le_iff₀ hdv_pos]
    have hle : T2 * (1 - dotProduct v' v') ≤ |T2| * |dotProduct v' v' - 1| := by
      calc T2 * (1 - dotProduct v' v') ≤ |T2 * (1 - dotProduct v' v')| := le_abs_self _
        _ = |T2| * |dotProduct v' v' - 1| := by rw [abs_mul, abs_sub_comm]
    nlinarith only [hle, hT2_abs, hdv_diff, hdv_ge, abs_nonneg T2, hε_pos]
  linarith only [hq_ineq, hq1, hq2, hT1_err, hT2_err, ideal_target_eq, hε_pos]

private lemma threePart_exact_adj_of_uv_bounds {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.graphSpread ≤ G.graphSpread)
    {u v : Fin n → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu1 : dotProduct u u = 1)
    (hv1 : dotProduct v v = 1)
    (hu_eig : G.adjMatrix ℝ *ᵥ u = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue • u)
    (hv_eig : G.adjMatrix ℝ *ᵥ v = (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue • v)
    (hU_le2 : ∀ x, Real.sqrt n * u x ≤ 2)
    (Aset Bset Cset : Finset (Fin n))
    (hAB : Disjoint Aset Bset) (hAC : Disjoint Aset Cset) (hBC : Disjoint Bset Cset)
    (hcov : ∀ x : Fin n, x ∈ Aset ∨ x ∈ Bset ∨ x ∈ Cset)
    (hUV_A : ∀ x ∈ Aset,
      |Real.sqrt n * u x - c1Id| ≤ 3 / 1000 ∧ |Real.sqrt n * v x - (-c2Id)| ≤ 12 / 1000)
    (hUV_B : ∀ x ∈ Bset,
      |Real.sqrt n * u x - c3Id| ≤ 3 / 1000 ∧ |Real.sqrt n * v x - c4Id| ≤ 12 / 1000)
    (hUV_C : ∀ x ∈ Cset,
      |Real.sqrt n * u x - (2 - Real.sqrt 3) * c1Id| ≤ 3 / 1000 ∧
      |Real.sqrt n * v x - (-(2 + Real.sqrt 3) * c2Id)| ≤ 12 / 1000) :
    ∀ i j : Fin n, G.Adj i j ↔
      i ≠ j ∧ ((i ∈ Aset ∧ j ∈ Aset) ∨ (i ∈ Aset ∧ j ∈ Bset) ∨
        (i ∈ Bset ∧ j ∈ Aset) ∨ (i ∈ Bset ∧ j ∈ Cset) ∨ (i ∈ Cset ∧ j ∈ Bset)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set U : Fin n → ℝ := fun i ↦ Real.sqrt n * u i
  set V : Fin n → ℝ := fun i ↦ Real.sqrt n * v i
  have hU_nn : ∀ x, 0 ≤ U x := fun x ↦ mul_nonneg hsqn_pos.le (hu_nn x)
  have hedge_from_approx : ∀ {p q : Fin n} {u1 v1 u2 v2 : ℝ}, p ≠ q →
      |U p - u1| ≤ 3 / 1000 → |V p - v1| ≤ 12 / 1000 →
      |U q - u2| ≤ 3 / 1000 → |V q - v2| ≤ 12 / 1000 →
      |u1| ≤ 2 → |u2| ≤ 2 → |v1| ≤ 3 → |v2| ≤ 3 →
      (1 / 2 < u1 * u2 - v1 * v2 → G.Adj p q) ∧
      (u1 * u2 - v1 * v2 < -(1 / 2) → ¬ G.Adj p q) := by
    intro p q u1 v1 u2 v2 hpq hup hvp huq hvq hu1b hu2b hv1b hv2b
    have herr : |(U p * U q - V p * V q) - (u1 * u2 - v1 * v2)| ≤ 2 / 10 := by
      have hid : (U p * U q - V p * V q) - (u1 * u2 - v1 * v2) =
          ((U p - u1) * U q + u1 * (U q - u2)) - ((V p - v1) * V q + v1 * (V q - v2)) := by ring
      rw [hid]
      have hUq_abs : |U q| ≤ 2 := by rw [abs_of_nonneg (hU_nn q)]; exact hU_le2 q
      have hVq_abs : |V q| ≤ 4 := by
        have := abs_add_le (V q - v2) v2; rw [sub_add_cancel] at this
        linarith only [this, hvq, hv2b]
      calc _ ≤ |(U p - u1) * U q + u1 * (U q - u2)| +
              |(V p - v1) * V q + v1 * (V q - v2)| := abs_sub _ _
        _ ≤ (|(U p - u1) * U q| + |u1 * (U q - u2)|) +
              (|(V p - v1) * V q| + |v1 * (V q - v2)|) :=
              add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ = (|U p - u1| * |U q| + |u1| * |U q - u2|) +
              (|V p - v1| * |V q| + |v1| * |V q - v2|) := by simp only [abs_mul]
        _ ≤ 2 / 10 := by
              nlinarith only [hup, huq, hvp, hvq, hUq_abs, hu1b, hVq_abs, hv1b,
                abs_nonneg (U p - u1), abs_nonneg (U q - u2), abs_nonneg (V p - v1),
                abs_nonneg (V q - v2)]
    have hflip := maximizer_edge_flip hmax hu1 hv1 hu_eig hv_eig hpq
    constructor
    · intro hpos
      have h1 : V p * V q < U p * U q := by linarith only [(abs_le.mp herr).left, hpos]
      have h2 : v p * v q < u p * u q := by
        have heq : U p * U q - V p * V q = (n : ℝ) * (u p * u q - v p * v q) := by
          simp only [U, V]; linear_combination (u p * u q - v p * v q) * hsqn_sq
        nlinarith only [h1, heq, hn_pos]
      exact hflip.left h2
    · intro hneg
      have h1 : U p * U q < V p * V q := by linarith only [(abs_le.mp herr).right, hneg]
      have h2 : u p * u q < v p * v q := by
        have heq : U p * U q - V p * V q = (n : ℝ) * (u p * u q - v p * v q) := by
          simp only [U, V]; linear_combination (u p * u q - v p * v q) * hsqn_sq
        nlinarith only [h1, heq, hn_pos]
      exact hflip.right h2
  have hbounds_ideal :
      |c1Id| ≤ 2 ∧ |-c2Id| ≤ 3 ∧ |c3Id| ≤ 2 ∧ |c4Id| ≤ 3 ∧
      |(2 - Real.sqrt 3) * c1Id| ≤ 2 ∧ |-(2 + Real.sqrt 3) * c2Id| ≤ 3 := by
    have ⟨hlo, hhi⟩ := sqrt_three_bounds
    have hc1 := ideal_consts_bounds.right.right.right.right.right.left
    have hc2 := ideal_consts_bounds.right.right.right.right.right.right.right.left
    have hc3 := ideal_consts_bounds.right.right.right.right.right.right.right.right.right.left
    have hc4 := c4Id_bounds.right
    refine ⟨by rw [abs_of_pos c1Id_pos]; linarith, by rw [abs_neg, abs_of_pos c2Id_pos]; linarith,
      by rw [abs_of_pos c3Id_pos]; linarith, by rw [abs_of_pos c4Id_pos]; linarith, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by linarith only [hhi] : 0 < 2 - Real.sqrt 3), abs_of_pos c1Id_pos]
      nlinarith only [hlo, hc1, c1Id_pos]
    · rw [show -(2 + Real.sqrt 3) * c2Id = -((2 + Real.sqrt 3) * c2Id) by ring, abs_neg,
        abs_mul, abs_of_pos (by linarith only [hlo] : 0 < 2 + Real.sqrt 3), abs_of_pos c2Id_pos]
      nlinarith only [hhi, hc2, c2Id_pos]
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo := sqrt_three_bounds.left
  have hAA : 1 / 2 < c1Id * c1Id - (-c2Id) * (-c2Id) := by
    have : c1Id * c1Id - (-c2Id) * (-c2Id) = Real.sqrt 3 / 2 := by
      rw [← sq, neg_mul_neg, ← sq, c1Id_sq, c2Id_sq]; ring
    linarith only [this, hlo]
  have hAB_val : 1 / 2 < c1Id * c3Id - (-c2Id) * c4Id := by
    rw [c1_c3_prod, neg_mul, sub_neg_eq_add, c2_c4_prod]; linarith only [hlo]
  have hBB_val : c3Id * c3Id - c4Id * c4Id < -(1 / 2) := by
    have : c3Id * c3Id - c4Id * c4Id = -Real.sqrt 3 := by
      rw [← sq, ← sq, c3Id_sq, c4Id_sq]; ring
    linarith only [this, hlo]
  have hAC_val : c1Id * ((2 - Real.sqrt 3) * c1Id) - (-c2Id) * (-(2 + Real.sqrt 3) * c2Id) <
      -(1 / 2) := by
    have : c1Id * ((2 - Real.sqrt 3) * c1Id) - (-c2Id) * (-(2 + Real.sqrt 3) * c2Id) =
        -Real.sqrt 3 / 2 := by
      rw [show c1Id * ((2 - Real.sqrt 3) * c1Id) - (-c2Id) * (-(2 + Real.sqrt 3) * c2Id) =
        (2 - Real.sqrt 3) * c1Id ^ 2 - (2 + Real.sqrt 3) * c2Id ^ 2 by ring, c1Id_sq, c2Id_sq]
      ring
    linarith only [this, hlo]
  have hBC_val : 1 / 2 < c3Id * ((2 - Real.sqrt 3) * c1Id) -
      c4Id * (-(2 + Real.sqrt 3) * c2Id) := by
    have : c3Id * ((2 - Real.sqrt 3) * c1Id) - c4Id * (-(2 + Real.sqrt 3) * c2Id) =
        2 * Real.sqrt 3 := by
      rw [show c3Id * ((2 - Real.sqrt 3) * c1Id) - c4Id * (-(2 + Real.sqrt 3) * c2Id) =
        (2 - Real.sqrt 3) * (c1Id * c3Id) + (2 + Real.sqrt 3) * (c2Id * c4Id) by ring,
        c1_c3_prod, c2_c4_prod]; ring
    linarith only [this, hlo]
  have hCC_val : ((2 - Real.sqrt 3) * c1Id) * ((2 - Real.sqrt 3) * c1Id) -
      (-(2 + Real.sqrt 3) * c2Id) * (-(2 + Real.sqrt 3) * c2Id) < -(1 / 2) := by
    have : ((2 - Real.sqrt 3) * c1Id) * ((2 - Real.sqrt 3) * c1Id) -
        (-(2 + Real.sqrt 3) * c2Id) * (-(2 + Real.sqrt 3) * c2Id) = -5 * Real.sqrt 3 / 2 := by
      rw [show ((2 - Real.sqrt 3) * c1Id) * ((2 - Real.sqrt 3) * c1Id) -
          (-(2 + Real.sqrt 3) * c2Id) * (-(2 + Real.sqrt 3) * c2Id) =
          (2 - Real.sqrt 3) ^ 2 * c1Id ^ 2 - (2 + Real.sqrt 3) ^ 2 * c2Id ^ 2 by ring,
        c1Id_sq, c2Id_sq]
      linear_combination (Real.sqrt 3 / 2) * hs3
    linarith only [this, hlo]
  rcases hcov i with hiA | hiB | hiC <;> rcases hcov j with hjA | hjB | hjC
  · have hadj := (hedge_from_approx hij (hUV_A i hiA).left (hUV_A i hiA).right
      (hUV_A j hjA).left (hUV_A j hjA).right hbounds_ideal.left hbounds_ideal.left
      hbounds_ideal.right.left hbounds_ideal.right.left).left hAA
    simp [hadj, hij, hiA, hjA]
  · have hadj := (hedge_from_approx hij (hUV_A i hiA).left (hUV_A i hiA).right
      (hUV_B j hjB).left (hUV_B j hjB).right hbounds_ideal.left hbounds_ideal.right.right.left
      hbounds_ideal.right.left hbounds_ideal.right.right.right.left).left hAB_val
    simp [hadj, hij, hiA, hjB]
  · have hna := (hedge_from_approx hij (hUV_A i hiA).left (hUV_A i hiA).right
      (hUV_C j hjC).left (hUV_C j hjC).right hbounds_ideal.left
      hbounds_ideal.right.right.right.right.left hbounds_ideal.right.left
      hbounds_ideal.right.right.right.right.right).right hAC_val
    have hiB : i ∉ Bset := Finset.disjoint_left.mp hAB hiA
    have hiC : i ∉ Cset := Finset.disjoint_left.mp hAC hiA
    have hjA : j ∉ Aset := Finset.disjoint_right.mp hAC hjC
    have hjB : j ∉ Bset := Finset.disjoint_right.mp hBC hjC
    simp [hna, hiB, hiC, hjA, hjB]
  · have hadj := (hedge_from_approx (Ne.symm hij) (hUV_A j hjA).left (hUV_A j hjA).right
      (hUV_B i hiB).left (hUV_B i hiB).right hbounds_ideal.left hbounds_ideal.right.right.left
      hbounds_ideal.right.left hbounds_ideal.right.right.right.left).left hAB_val
    simp [hadj.symm, hij, hiB, hjA]
  · have hna := (hedge_from_approx hij (hUV_B i hiB).left (hUV_B i hiB).right
      (hUV_B j hjB).left (hUV_B j hjB).right hbounds_ideal.right.right.left
      hbounds_ideal.right.right.left hbounds_ideal.right.right.right.left
      hbounds_ideal.right.right.right.left).right hBB_val
    have hiA : i ∉ Aset := Finset.disjoint_right.mp hAB hiB
    have hiC : i ∉ Cset := Finset.disjoint_left.mp hBC hiB
    have hjA : j ∉ Aset := Finset.disjoint_right.mp hAB hjB
    have hjC : j ∉ Cset := Finset.disjoint_left.mp hBC hjB
    simp [hna, hiA, hiC, hjA, hjC]
  · have hadj := (hedge_from_approx hij (hUV_B i hiB).left (hUV_B i hiB).right
      (hUV_C j hjC).left (hUV_C j hjC).right hbounds_ideal.right.right.left
      hbounds_ideal.right.right.right.right.left hbounds_ideal.right.right.right.left
      hbounds_ideal.right.right.right.right.right).left hBC_val
    simp [hadj, hij, hiB, hjC]
  · have hna := (hedge_from_approx (Ne.symm hij) (hUV_A j hjA).left (hUV_A j hjA).right
      (hUV_C i hiC).left (hUV_C i hiC).right hbounds_ideal.left
      hbounds_ideal.right.right.right.right.left hbounds_ideal.right.left
      hbounds_ideal.right.right.right.right.right).right hAC_val
    have hiA : i ∉ Aset := Finset.disjoint_right.mp hAC hiC
    have hiB : i ∉ Bset := Finset.disjoint_right.mp hBC hiC
    have hjB : j ∉ Bset := Finset.disjoint_left.mp hAB hjA
    have hjC : j ∉ Cset := Finset.disjoint_left.mp hAC hjA
    have hna' : ¬ G.Adj i j := fun h ↦ hna h.symm
    simp [hna', hiA, hiB, hjB, hjC]
  · have hadj := (hedge_from_approx (Ne.symm hij) (hUV_B j hjB).left (hUV_B j hjB).right
      (hUV_C i hiC).left (hUV_C i hiC).right hbounds_ideal.right.right.left
      hbounds_ideal.right.right.right.right.left hbounds_ideal.right.right.right.left
      hbounds_ideal.right.right.right.right.right).left hBC_val
    simp [hadj.symm, hij, hiC, hjB]
  · have hna := (hedge_from_approx hij (hUV_C i hiC).left (hUV_C i hiC).right
      (hUV_C j hjC).left (hUV_C j hjC).right hbounds_ideal.right.right.right.right.left
      hbounds_ideal.right.right.right.right.left hbounds_ideal.right.right.right.right.right
      hbounds_ideal.right.right.right.right.right).right hCC_val
    have hiA : i ∉ Aset := Finset.disjoint_right.mp hAC hiC
    have hiB : i ∉ Bset := Finset.disjoint_right.mp hBC hiC
    have hjA : j ∉ Aset := Finset.disjoint_right.mp hAC hjC
    have hjB : j ∉ Bset := Finset.disjoint_right.mp hBC hjC
    simp [hna, hiA, hiB, hjA, hjB]

private lemma split_iso_of_card_eq_two_thirds {n : ℕ} (hn2 : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hS_le_G : (SimpleGraph.splitCliqueIndepJoin n).graphSpread ≤ G.graphSpread)
    (Aset : Finset (Fin n)) (ha1 : 1 ≤ Aset.card) (han : Aset.card < n)
    (hG_split : ∀ i j : Fin n, G.Adj i j ↔ i ≠ j ∧ (i ∈ Aset ∨ j ∈ Aset)) :
    Nonempty (G ≃g SimpleGraph.splitCliqueIndepJoin n) := by
  have hG_le_a := splitPart_graphSpread_le Aset ha1 han hG_split
  rw [SimpleGraph.graphSpread_splitCliqueIndepJoin hn2] at hS_le_G
  have hsq_le : (((2 * n / 3 : ℕ) : ℝ) - 1) ^ 2 +
      4 * ((2 * n / 3 : ℕ) : ℝ) * ((n - 2 * n / 3 : ℕ) : ℝ) ≤
      ((Aset.card : ℝ) - 1) ^ 2 + 4 * (Aset.card : ℝ) * ((n - Aset.card : ℕ) : ℝ) := by
    have h1 := hS_le_G.trans hG_le_a
    have hnn1 : 0 ≤ (((2 * n / 3 : ℕ) : ℝ) - 1) ^ 2 +
        4 * ((2 * n / 3 : ℕ) : ℝ) * ((n - 2 * n / 3 : ℕ) : ℝ) := by positivity
    have hnn2 : 0 ≤ ((Aset.card : ℝ) - 1) ^ 2 +
        4 * (Aset.card : ℝ) * ((n - Aset.card : ℕ) : ℝ) := by positivity
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rwa [Real.mul_self_sqrt hnn1, Real.mul_self_sqrt hnn2] at this
  have ha_eq : Aset.card = 2 * n / 3 := by
    set astar : ℕ := 2 * n / 3
    have hle1 : astar ≤ n := by omega
    have hle2 : Aset.card ≤ n := by omega
    have hZ : ((astar : ℤ) - 1) ^ 2 + 4 * (astar : ℤ) * ((n : ℤ) - (astar : ℤ)) ≤
        ((Aset.card : ℤ) - 1) ^ 2 + 4 * (Aset.card : ℤ) * ((n : ℤ) - (Aset.card : ℤ)) := by
      have hcast :
          (((((astar : ℤ) - 1) ^ 2 + 4 * (astar : ℤ) * ((n : ℤ) - (astar : ℤ))) : ℤ) : ℝ) ≤
          (((((Aset.card : ℤ) - 1) ^ 2 +
            4 * (Aset.card : ℤ) * ((n : ℤ) - (Aset.card : ℤ))) : ℤ) : ℝ) := by
        push_cast
        have h1 : ((n - astar : ℕ) : ℝ) = (n : ℝ) - (astar : ℝ) := Nat.cast_sub hle1
        have h2 : ((n - Aset.card : ℕ) : ℝ) = (n : ℝ) - (Aset.card : ℝ) := Nat.cast_sub hle2
        rw [h1, h2] at hsq_le
        exact hsq_le
      exact_mod_cast hcast
    set k : ℤ := (Aset.card : ℤ) - (astar : ℤ)
    set r : ℤ := 4 * (n : ℤ) - 2 - 6 * (astar : ℤ)
    have hr_lo : -2 ≤ r := by omega
    have hr_hi : r ≤ 2 := by omega
    have hid : 3 * k ^ 2 - r * k =
        (((astar : ℤ) - 1) ^ 2 + 4 * (astar : ℤ) * ((n : ℤ) - (astar : ℤ))) -
        (((Aset.card : ℤ) - 1) ^ 2 + 4 * (Aset.card : ℤ) * ((n : ℤ) - (Aset.card : ℤ))) := by
      simp only [k, r]; ring
    have hk0 : k = 0 := by
      by_contra hkne
      have : 1 ≤ 3 * k ^ 2 - r * k := by
        rcases lt_or_gt_of_ne hkne with h | h <;> nlinarith only [h, hr_lo, hr_hi]
      linarith only [hid, hZ, this]
    omega
  set Sset : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < 2 * n / 3
  have hSset_card : Sset.card = 2 * n / 3 := by
    have hbij : Sset.card = (Finset.univ : Finset (Fin (2 * n / 3))).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).right⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 * n / 3) → ℕ) h))
        (fun j _ ↦ ⟨⟨j.val, lt_trans j.isLt (by omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa using hbij
  have hcard_in :
      Fintype.card {x : Fin n // x ∈ Aset} = Fintype.card {x : Fin n // x ∈ Sset} := by
    simp [Fintype.card_coe, ha_eq, hSset_card]
  have hcard_out :
      Fintype.card {x : Fin n // x ∉ Aset} = Fintype.card {x : Fin n // x ∉ Sset} := by
    have h1 : Fintype.card {x : Fin n // x ∉ Aset} = Asetᶜ.card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_compl.mpr hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_compl.mp hx⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have h2 : Fintype.card {x : Fin n // x ∉ Sset} = Ssetᶜ.card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_compl.mpr hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_compl.mp hx⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, h2, Finset.card_compl, Finset.card_compl, Fintype.card_fin, ha_eq, hSset_card]
  let eIn := Fintype.equivOfCardEq hcard_in
  let eOut := Fintype.equivOfCardEq hcard_out
  let e : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ Aset)).symm.trans
      ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (· ∈ Sset)))
  have he_mem : ∀ x : Fin n, e x ∈ Sset ↔ x ∈ Aset := fun x ↦ by
    by_cases hx : x ∈ Aset
    · have h1 : e x = (eIn ⟨x, hx⟩).val := by simp [e, hx]
      rw [h1]; simp [(eIn ⟨x, hx⟩).property, hx]
    · have h1 : e x = (eOut ⟨x, hx⟩).val := by simp [e, hx]
      rw [h1]; simp [(eOut ⟨x, hx⟩).property, hx]
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {i j} ↦ ?_ }⟩
  rw [SimpleGraph.splitCliqueIndepJoin_adj, hG_split]
  have hi : (e i).val < 2 * n / 3 ↔ i ∈ Aset := by simpa [Sset] using he_mem i
  have hj : (e j).val < 2 * n / 3 ↔ j ∈ Aset := by simpa [Sset] using he_mem j
  rw [hi, hj, e.injective.ne_iff]

end StructuralHelpers

/-! ### 3. Main Extremal Characterization -/

section MainTheorem

private lemma vertex_degree_corner_partition {n : ℕ} (hn10 : 10 ^ 10 ≤ n)
    {ε δ : ℝ} (hε_eq : ε = (1 : ℝ) / 10 ^ 10) (hδ_eq : δ = (1 : ℝ) / 1000)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.graphSpread ≤ G.graphSpread)
    (T : Finset (Fin n)) {u v : Fin n → ℝ}
    (hT_card : |(T.card : ℝ) - (n : ℝ) / 3| ≤ ε * (n : ℝ))
    (hu_nn : ∀ i, 0 ≤ u i) (hu1 : dotProduct u u = 1) (hv1 : dotProduct v v = 1)
    (hu_eig : G.adjMatrix ℝ *ᵥ u = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue • u)
    (hv_eig : G.adjMatrix ℝ *ᵥ v = (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue • v)
    (hlp_close : |(G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue / (n : ℝ) - lpId| ≤ 2 * ε)
    (hlm_close : |-(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue / (n : ℝ) - lmId| ≤ 2 * ε)
    (hu_approx : ∑ i : Fin n, (u i - (if i ∉ T then c1Id else c3Id) / Real.sqrt n) ^ 2 ≤
      (25 * ε) ^ 2)
    (hv_approx : ∑ i : Fin n, (v i - (if i ∉ T then -c2Id else c4Id) / Real.sqrt n) ^ 2 ≤
      (50 * ε) ^ 2) :
    ∃ Aset Bset Cset : Finset (Fin n),
      Disjoint Aset Bset ∧ Disjoint Aset Cset ∧ Disjoint Bset Cset ∧
      (∀ x : Fin n, x ∈ Aset ∨ x ∈ Bset ∨ x ∈ Cset) ∧
      (∀ x : Fin n, Real.sqrt n * u x ≤ 2) ∧
      (∀ x ∈ Aset,
        |Real.sqrt n * u x - c1Id| ≤ 3 / 1000 ∧ |Real.sqrt n * v x - (-c2Id)| ≤ 12 / 1000) ∧
      (∀ x ∈ Bset,
        |Real.sqrt n * u x - c3Id| ≤ 3 / 1000 ∧ |Real.sqrt n * v x - c4Id| ≤ 12 / 1000) ∧
      (∀ x ∈ Cset,
        |Real.sqrt n * u x - (2 - Real.sqrt 3) * c1Id| ≤ 3 / 1000 ∧
        |Real.sqrt n * v x - (-(2 + Real.sqrt 3) * c2Id)| ≤ 12 / 1000) := by
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hε_small : ε ≤ 1 / 1000 := by rw [hε_eq]; norm_num
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hε_le_δ : ε ≤ δ := by rw [hε_eq, hδ_eq]; norm_num
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := by rw [← sq, hsqn_sq]
  have hmul_div : ∀ r : ℝ, r / (n : ℝ) * Real.sqrt n = r / Real.sqrt n := fun r ↦ by
    rw [div_mul_eq_mul_div, div_eq_div_iff hn_pos.ne' hsqn_pos.ne']; linear_combination r * hsq
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  have hA_symm : A.IsSymm := G.isSymm_adjMatrix (α := ℝ)
  set lam1 : ℝ := hA_symm.maxEigenvalue
  set lamn : ℝ := hA_symm.minEigenvalue
  set S₀ : Finset (Fin n) := Tᶜ
  set U : Fin n → ℝ := fun i ↦ Real.sqrt n * u i
  set V : Fin n → ℝ := fun i ↦ Real.sqrt n * v i
  have hlp_ge : (4 / 5 : ℝ) ≤ lam1 / (n : ℝ) := by
    linarith only [(abs_le.mp hlp_close).left, ideal_consts_bounds.left, hε_small]
  have hlm_ge : (1 / 5 : ℝ) ≤ -lamn / (n : ℝ) := by
    linarith only [(abs_le.mp hlm_close).left, ideal_consts_bounds.right.right.left, hε_small]
  have hU_nn : ∀ x, 0 ≤ U x := fun x ↦ mul_nonneg hsqn_pos.le (hu_nn x)
  have hU_le2 : ∀ x, U x ≤ 2 := fun x ↦ by
    have hrow : lam1 * u x = ∑ j : Fin n, A x j * u j := by
      have := congrFun hu_eig x; simpa [A, Matrix.mulVec, dotProduct] using this.symm
    have hsum_u : ∑ j : Fin n, u j ≤ Real.sqrt n := by
      have h := sum_abs_le_sqrt_card_mul_norm u Finset.univ
      have hu_sq : ∑ j : Fin n, (u j) ^ 2 = 1 := by simpa [dotProduct, sq] using hu1
      rw [hu_sq, Real.sqrt_one, mul_one] at h; exact (le_abs_self _).trans h
    have hle_sum : lam1 * u x ≤ Real.sqrt n := by
      rw [hrow]
      calc ∑ j : Fin n, A x j * u j ≤ ∑ j : Fin n, u j := Finset.sum_le_sum fun j _ ↦ by
              simp only [A, SimpleGraph.adjMatrix_apply]; split_ifs <;> linarith only [hu_nn j]
        _ ≤ Real.sqrt n := hsum_u
    have hmul : (lam1 / (n : ℝ)) * U x ≤ 1 := by
      have h1 : (lam1 / (n : ℝ)) * U x = lam1 * u x / Real.sqrt n := by
        simp only [U]
        rw [div_mul_eq_mul_div, div_eq_div_iff hn_pos.ne' hsqn_pos.ne']
        linear_combination lam1 * u x * hsq
      rw [h1, div_le_one hsqn_pos]; exact hle_sum
    nlinarith only [hmul, hlp_ge, hU_nn x]
  have hV_le6 : ∀ x, |V x| ≤ 6 := fun x ↦ by
    have hrow : lamn * v x = ∑ j : Fin n, A x j * v j := by
      have := congrFun hv_eig x; simpa [A, Matrix.mulVec, dotProduct] using this.symm
    have hsum_v : ∑ j : Fin n, |v j| ≤ Real.sqrt n := by
      have h := sum_abs_le_sqrt_card_mul_norm (fun j ↦ |v j|) Finset.univ
      have hv_sq : ∑ j : Fin n, |v j| ^ 2 = 1 := by simpa [dotProduct, sq, sq_abs] using hv1
      rw [hv_sq, Real.sqrt_one, mul_one] at h; exact (le_abs_self _).trans h
    have hle_sum : (-lamn) * |v x| ≤ Real.sqrt n := by
      have hlamn_neg : lamn < 0 := by
        have h1 : 0 < -lamn / (n : ℝ) := by linarith only [hlm_ge]
        have h2 := (div_pos_iff_of_pos_right hn_pos).mp h1
        linarith only [h2]
      have habs : (-lamn) * |v x| = |lamn * v x| := by rw [abs_mul, abs_of_neg hlamn_neg]
      rw [habs, hrow]
      calc |∑ j : Fin n, A x j * v j| ≤ ∑ j : Fin n, |A x j * v j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, |v j| := Finset.sum_le_sum fun j _ ↦ by
              simp only [A, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp [abs_nonneg]
        _ ≤ Real.sqrt n := hsum_v
    have hmul : (-lamn / (n : ℝ)) * |V x| ≤ 1 := by
      have h1 : |V x| = Real.sqrt n * |v x| := by simp only [V, abs_mul, abs_of_pos hsqn_pos]
      have h2 : (-lamn / (n : ℝ)) * (Real.sqrt n * |v x|) = (-lamn) * |v x| / Real.sqrt n := by
        rw [div_mul_eq_mul_div, div_eq_div_iff hn_pos.ne' hsqn_pos.ne']
        linear_combination (-lamn) * |v x| * hsq
      rw [h1, h2, div_le_one hsqn_pos]; exact hle_sum
    nlinarith only [hmul, hlm_ge, abs_nonneg (V x)]
  set uId : Fin n → ℝ := fun i ↦ (if i ∉ T then c1Id else c3Id) / Real.sqrt n
  set vId : Fin n → ℝ := fun i ↦ (if i ∉ T then -c2Id else c4Id) / Real.sqrt n
  have hb0_close : |(T.card : ℝ) / (n : ℝ) - 1 / 3| ≤ ε := by
    rw [show (T.card : ℝ) / (n : ℝ) - 1 / 3 = ((T.card : ℝ) - (n : ℝ) / 3) / (n : ℝ) by
      field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    exact hT_card
  have ha0_close : |(S₀.card : ℝ) / (n : ℝ) - 2 / 3| ≤ ε := by
    have hsum : (S₀.card : ℝ) / (n : ℝ) + (T.card : ℝ) / (n : ℝ) = 1 := by
      have hle : T.card ≤ n := by simpa using Finset.card_le_univ T
      have hnat : S₀.card + T.card = n := by rw [Finset.card_compl, Fintype.card_fin]; omega
      have hreal : (S₀.card : ℝ) + (T.card : ℝ) = (n : ℝ) := by exact_mod_cast hnat
      rw [← add_div, hreal, div_self hn_pos.ne']
    rw [show (S₀.card : ℝ) / (n : ℝ) - 2 / 3 = -((T.card : ℝ) / (n : ℝ) - 1 / 3) by
      linarith only [hsum], abs_neg]
    exact hb0_close
  have hsum_u_close : |(∑ j : Fin n, u j) / Real.sqrt n - lpId * c1Id| ≤ 28 * ε := by
    have hpart : ∑ j : Fin n, uId j =
        ((S₀.card : ℝ) * c1Id + (T.card : ℝ) * c3Id) / Real.sqrt n := by
      rw [← Finset.sum_compl_add_sum T uId]
      have h1 : ∑ j ∈ S₀, uId j = (S₀.card : ℝ) * (c1Id / Real.sqrt n) := by
        calc ∑ j ∈ S₀, uId j = ∑ _j ∈ S₀, (c1Id / Real.sqrt n) :=
              Finset.sum_congr rfl fun j hj ↦ by simp [uId, Finset.mem_compl.mp hj]
          _ = (S₀.card : ℝ) * (c1Id / Real.sqrt n) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ j ∈ T, uId j = (T.card : ℝ) * (c3Id / Real.sqrt n) := by
        calc ∑ j ∈ T, uId j = ∑ _j ∈ T, (c3Id / Real.sqrt n) :=
              Finset.sum_congr rfl fun j hj ↦ by simp [uId, hj]
          _ = (T.card : ℝ) * (c3Id / Real.sqrt n) := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [show Tᶜ = S₀ from rfl, h1, h2]; ring
    have hdiff1 : |(∑ j : Fin n, u j) / Real.sqrt n - (∑ j : Fin n, uId j) / Real.sqrt n| ≤
        25 * ε := by
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hsqn_pos, div_le_iff₀ hsqn_pos]
      have hcs := sum_abs_le_sqrt_card_mul_norm (fun j ↦ u j - uId j) Finset.univ
      have hnorm : Real.sqrt (∑ j : Fin n, (u j - uId j) ^ 2) ≤ 25 * ε := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 25 * ε)]
        exact Real.sqrt_le_sqrt hu_approx
      exact hcs.trans (by nlinarith only [hnorm, hsqn_pos])
    have hdiff2 : |(∑ j : Fin n, uId j) / Real.sqrt n - lpId * c1Id| ≤ 3 * ε := by
      rw [hpart, div_div, ← sq, hsqn_sq, add_div, mul_div_right_comm, mul_div_right_comm,
        ← ideal_linear_rels.left]
      have hid : (S₀.card : ℝ) / (n : ℝ) * c1Id + (T.card : ℝ) / (n : ℝ) * c3Id -
          (2 / 3 * c1Id + 1 / 3 * c3Id) =
          ((S₀.card : ℝ) / (n : ℝ) - 2 / 3) * c1Id +
            ((T.card : ℝ) / (n : ℝ) - 1 / 3) * c3Id := by ring
      rw [hid]
      calc _ ≤ |((S₀.card : ℝ) / (n : ℝ) - 2 / 3) * c1Id| +
              |((T.card : ℝ) / (n : ℝ) - 1 / 3) * c3Id| := abs_add_le _ _
        _ = |(S₀.card : ℝ) / (n : ℝ) - 2 / 3| * c1Id +
              |(T.card : ℝ) / (n : ℝ) - 1 / 3| * c3Id := by
              rw [abs_mul, abs_mul, abs_of_pos c1Id_pos, abs_of_pos c3Id_pos]
        _ ≤ 3 * ε := by
              nlinarith only [ha0_close, hb0_close, hε_pos,
                ideal_consts_bounds.right.right.right.right.right.left,
                ideal_consts_bounds.right.right.right.right.right.right.right.right.right.left,
                c1Id_pos, c3Id_pos]
    have htri := abs_add_le ((∑ j : Fin n, u j) / Real.sqrt n - (∑ j : Fin n, uId j) / Real.sqrt n)
      ((∑ j : Fin n, uId j) / Real.sqrt n - lpId * c1Id)
    rw [sub_add_sub_cancel] at htri; linarith only [htri, hdiff1, hdiff2]
  have hsum_v_close : |(∑ j : Fin n, v j) / Real.sqrt n - lmId * c2Id| ≤ 53 * ε := by
    have hpart : ∑ j : Fin n, vId j =
        ((S₀.card : ℝ) * (-c2Id) + (T.card : ℝ) * c4Id) / Real.sqrt n := by
      rw [← Finset.sum_compl_add_sum T vId]
      have h1 : ∑ j ∈ S₀, vId j = (S₀.card : ℝ) * (-c2Id / Real.sqrt n) := by
        calc ∑ j ∈ S₀, vId j = ∑ _j ∈ S₀, (-c2Id / Real.sqrt n) :=
              Finset.sum_congr rfl fun j hj ↦ by simp [vId, Finset.mem_compl.mp hj]
          _ = (S₀.card : ℝ) * (-c2Id / Real.sqrt n) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ j ∈ T, vId j = (T.card : ℝ) * (c4Id / Real.sqrt n) := by
        calc ∑ j ∈ T, vId j = ∑ _j ∈ T, (c4Id / Real.sqrt n) :=
              Finset.sum_congr rfl fun j hj ↦ by simp [vId, hj]
          _ = (T.card : ℝ) * (c4Id / Real.sqrt n) := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [show Tᶜ = S₀ from rfl, h1, h2]; ring
    have hdiff1 : |(∑ j : Fin n, v j) / Real.sqrt n - (∑ j : Fin n, vId j) / Real.sqrt n| ≤
        50 * ε := by
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hsqn_pos, div_le_iff₀ hsqn_pos]
      have hcs := sum_abs_le_sqrt_card_mul_norm (fun j ↦ v j - vId j) Finset.univ
      have hnorm : Real.sqrt (∑ j : Fin n, (v j - vId j) ^ 2) ≤ 50 * ε := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 50 * ε)]
        exact Real.sqrt_le_sqrt hv_approx
      exact hcs.trans (by nlinarith only [hnorm, hsqn_pos])
    have hdiff2 : |(∑ j : Fin n, vId j) / Real.sqrt n - lmId * c2Id| ≤ 3 * ε := by
      rw [hpart, div_div, ← sq, hsqn_sq, add_div, mul_div_right_comm, mul_div_right_comm,
        ← ideal_linear_rels.right.left]
      have hid : (S₀.card : ℝ) / (n : ℝ) * (-c2Id) + (T.card : ℝ) / (n : ℝ) * c4Id -
          (2 / 3 * (-c2Id) + 1 / 3 * c4Id) =
          ((S₀.card : ℝ) / (n : ℝ) - 2 / 3) * (-c2Id) +
            ((T.card : ℝ) / (n : ℝ) - 1 / 3) * c4Id := by ring
      rw [hid]
      calc _ ≤ |((S₀.card : ℝ) / (n : ℝ) - 2 / 3) * (-c2Id)| +
              |((T.card : ℝ) / (n : ℝ) - 1 / 3) * c4Id| := abs_add_le _ _
        _ = |(S₀.card : ℝ) / (n : ℝ) - 2 / 3| * c2Id +
              |(T.card : ℝ) / (n : ℝ) - 1 / 3| * c4Id := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos c2Id_pos, abs_of_pos c4Id_pos]
        _ ≤ 3 * ε := by
              nlinarith only [ha0_close, hb0_close, hε_pos,
                ideal_consts_bounds.right.right.right.right.right.right.right.left,
                c4Id_bounds.right, c2Id_pos, c4Id_pos]
    have htri := abs_add_le ((∑ j : Fin n, v j) / Real.sqrt n - (∑ j : Fin n, vId j) / Real.sqrt n)
      ((∑ j : Fin n, vId j) / Real.sqrt n - lmId * c2Id)
    rw [sub_add_sub_cancel] at htri; linarith only [htri, hdiff1, hdiff2]
  have hclone : ∀ x : Fin n,
      2 / Real.sqrt 3 - 1000 * ε ≤ lpId * (U x) ^ 2 + lmId * (V x) ^ 2 := fun x ↦
    clone_vertex_quad_lower_bound hn10 hε_eq hmax hu_nn hu1 hv1 hu_eig hv_eig hlp_close hlm_close
      hU_le2 hV_le6 hsum_u_close hsum_v_close x
  set α : Fin n → ℝ := fun x ↦ ((S₀.filter (G.Adj x)).card : ℝ) / (n : ℝ)
  set β : Fin n → ℝ := fun x ↦ ((T.filter (G.Adj x)).card : ℝ) / (n : ℝ)
  have hU_approx : ∀ x : Fin n,
      |U x - (c1Id * α x + c3Id * β x) / lpId| ≤ 35 * ε := fun x ↦ by
    have hrow : lam1 * u x = ∑ j ∈ Finset.univ.filter (G.Adj x), u j := by
      have := congrFun hu_eig x
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply,
        smul_eq_mul, ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at this
      exact this.symm
    have hid_sum : ∑ j ∈ Finset.univ.filter (G.Adj x), uId j =
        (c1Id * α x + c3Id * β x) * Real.sqrt n := by
      have hsplit : Finset.univ.filter (G.Adj x) = S₀.filter (G.Adj x) ∪ T.filter (G.Adj x) := by
        ext j; simp [S₀]; tauto
      have hdisj : Disjoint (S₀.filter (G.Adj x)) (T.filter (G.Adj x)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_compl_left
      rw [hsplit, Finset.sum_union hdisj]
      have h1 : ∑ j ∈ S₀.filter (G.Adj x), uId j =
          ((S₀.filter (G.Adj x)).card : ℝ) * (c1Id / Real.sqrt n) := by
        calc ∑ j ∈ S₀.filter (G.Adj x), uId j
            = ∑ _j ∈ S₀.filter (G.Adj x), (c1Id / Real.sqrt n) := Finset.sum_congr rfl fun j hj ↦
                by simp [uId, Finset.mem_compl.mp (Finset.mem_filter.mp hj).left]
          _ = ((S₀.filter (G.Adj x)).card : ℝ) * (c1Id / Real.sqrt n) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ j ∈ T.filter (G.Adj x), uId j =
          ((T.filter (G.Adj x)).card : ℝ) * (c3Id / Real.sqrt n) := by
        calc ∑ j ∈ T.filter (G.Adj x), uId j
            = ∑ _j ∈ T.filter (G.Adj x), (c3Id / Real.sqrt n) := Finset.sum_congr rfl fun j hj ↦
                by simp [uId, (Finset.mem_filter.mp hj).left]
          _ = ((T.filter (G.Adj x)).card : ℝ) * (c3Id / Real.sqrt n) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2]; simp only [α, β]
      rw [add_mul, mul_assoc, mul_assoc, hmul_div, hmul_div]; ring
    have hdiff1 : |(lam1 / (n : ℝ)) * U x - (c1Id * α x + c3Id * β x)| ≤ 25 * ε := by
      have h1 : (lam1 / (n : ℝ)) * U x - (c1Id * α x + c3Id * β x) =
          (∑ j ∈ Finset.univ.filter (G.Adj x), (u j - uId j)) / Real.sqrt n := by
        rw [Finset.sum_sub_distrib, ← hrow, hid_sum, sub_div, mul_div_cancel_right₀ _ hsqn_pos.ne']
        congr 1; simp only [U]
        rw [div_mul_eq_mul_div, div_eq_div_iff hn_pos.ne' hsqn_pos.ne']
        linear_combination lam1 * u x * hsq
      rw [h1, abs_div, abs_of_pos hsqn_pos, div_le_iff₀ hsqn_pos]
      have hcs :=
        sum_abs_le_sqrt_card_mul_norm (fun j ↦ u j - uId j) (Finset.univ.filter (G.Adj x))
      have hnorm : Real.sqrt (∑ j : Fin n, (u j - uId j) ^ 2) ≤ 25 * ε := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 25 * ε)]
        exact Real.sqrt_le_sqrt hu_approx
      exact hcs.trans (by nlinarith only [hnorm, hsqn_pos])
    have hdiff2 : |lpId * U x - (c1Id * α x + c3Id * β x)| ≤ 29 * ε := by
      have hid : lpId * U x - (c1Id * α x + c3Id * β x) =
          (lpId - lam1 / (n : ℝ)) * U x +
            ((lam1 / (n : ℝ)) * U x - (c1Id * α x + c3Id * β x)) := by ring
      rw [hid]
      calc _ ≤ |(lpId - lam1 / (n : ℝ)) * U x| +
              |(lam1 / (n : ℝ)) * U x - (c1Id * α x + c3Id * β x)| := abs_add_le _ _
        _ = |lam1 / (n : ℝ) - lpId| * U x +
              |(lam1 / (n : ℝ)) * U x - (c1Id * α x + c3Id * β x)| := by
              rw [abs_mul, abs_sub_comm, abs_of_nonneg (hU_nn x)]
        _ ≤ 29 * ε := by nlinarith only [hlp_close, hU_nn x, hU_le2 x, hdiff1, hε_pos]
    have hlp_pos : 0 < lpId := by linarith only [ideal_consts_bounds.left]
    have hrew : |U x - (c1Id * α x + c3Id * β x) / lpId| =
        |lpId * U x - (c1Id * α x + c3Id * β x)| / lpId := by
      rw [show U x - (c1Id * α x + c3Id * β x) / lpId =
          (lpId * U x - (c1Id * α x + c3Id * β x)) / lpId by field_simp [hlp_pos.ne'],
        abs_div, abs_of_pos hlp_pos]
    rw [hrew, div_le_iff₀ hlp_pos]
    nlinarith only [hdiff2, ideal_consts_bounds.left, hε_pos]
  have hV_approx : ∀ x : Fin n,
      |V x - (c2Id * α x - c4Id * β x) / lmId| ≤ 320 * ε := fun x ↦ by
    have hrow : lamn * v x = ∑ j ∈ Finset.univ.filter (G.Adj x), v j := by
      have := congrFun hv_eig x
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply,
        smul_eq_mul, ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at this
      exact this.symm
    have hid_sum : ∑ j ∈ Finset.univ.filter (G.Adj x), vId j =
        (-c2Id * α x + c4Id * β x) * Real.sqrt n := by
      have hsplit : Finset.univ.filter (G.Adj x) = S₀.filter (G.Adj x) ∪ T.filter (G.Adj x) := by
        ext j; simp [S₀]; tauto
      have hdisj : Disjoint (S₀.filter (G.Adj x)) (T.filter (G.Adj x)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_compl_left
      rw [hsplit, Finset.sum_union hdisj]
      have h1 : ∑ j ∈ S₀.filter (G.Adj x), vId j =
          ((S₀.filter (G.Adj x)).card : ℝ) * (-c2Id / Real.sqrt n) := by
        calc ∑ j ∈ S₀.filter (G.Adj x), vId j
            = ∑ _j ∈ S₀.filter (G.Adj x), (-c2Id / Real.sqrt n) := Finset.sum_congr rfl fun j hj ↦
                by simp [vId, Finset.mem_compl.mp (Finset.mem_filter.mp hj).left]
          _ = ((S₀.filter (G.Adj x)).card : ℝ) * (-c2Id / Real.sqrt n) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ j ∈ T.filter (G.Adj x), vId j =
          ((T.filter (G.Adj x)).card : ℝ) * (c4Id / Real.sqrt n) := by
        calc ∑ j ∈ T.filter (G.Adj x), vId j
            = ∑ _j ∈ T.filter (G.Adj x), (c4Id / Real.sqrt n) := Finset.sum_congr rfl fun j hj ↦
                by simp [vId, (Finset.mem_filter.mp hj).left]
          _ = ((T.filter (G.Adj x)).card : ℝ) * (c4Id / Real.sqrt n) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2]; simp only [α, β]
      rw [add_mul, mul_assoc, mul_assoc, hmul_div, hmul_div]; ring
    have hdiff1 : |(-lamn / (n : ℝ)) * V x - (c2Id * α x - c4Id * β x)| ≤ 50 * ε := by
      have h1 : (-lamn / (n : ℝ)) * V x - (c2Id * α x - c4Id * β x) =
          -(∑ j ∈ Finset.univ.filter (G.Adj x), (v j - vId j)) / Real.sqrt n := by
        rw [Finset.sum_sub_distrib, ← hrow, hid_sum, neg_sub, sub_div,
          mul_div_cancel_right₀ _ hsqn_pos.ne']
        have hterm : (-lamn / (n : ℝ)) * V x = -lamn * v x / Real.sqrt n := by
          simp only [V]
          rw [div_mul_eq_mul_div, div_eq_div_iff hn_pos.ne' hsqn_pos.ne']
          linear_combination (-lamn) * v x * hsq
        rw [hterm]; ring
      rw [h1, abs_div, abs_neg, abs_of_pos hsqn_pos, div_le_iff₀ hsqn_pos]
      have hcs :=
        sum_abs_le_sqrt_card_mul_norm (fun j ↦ v j - vId j) (Finset.univ.filter (G.Adj x))
      have hnorm : Real.sqrt (∑ j : Fin n, (v j - vId j) ^ 2) ≤ 50 * ε := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 50 * ε)]
        exact Real.sqrt_le_sqrt hv_approx
      exact hcs.trans (by nlinarith only [hnorm, hsqn_pos])
    have hdiff2 : |lmId * V x - (c2Id * α x - c4Id * β x)| ≤ 62 * ε := by
      have hid : lmId * V x - (c2Id * α x - c4Id * β x) =
          (lmId - (-lamn / (n : ℝ))) * V x +
            ((-lamn / (n : ℝ)) * V x - (c2Id * α x - c4Id * β x)) := by ring
      rw [hid]
      calc _ ≤ |(lmId - (-lamn / (n : ℝ))) * V x| +
              |(-lamn / (n : ℝ)) * V x - (c2Id * α x - c4Id * β x)| := abs_add_le _ _
        _ = |-lamn / (n : ℝ) - lmId| * |V x| +
              |(-lamn / (n : ℝ)) * V x - (c2Id * α x - c4Id * β x)| := by
              rw [abs_mul, abs_sub_comm]
        _ ≤ 62 * ε := by nlinarith only [hlm_close, hV_le6 x, abs_nonneg (V x), hdiff1, hε_pos]
    have hlm_pos : 0 < lmId := by linarith only [ideal_consts_bounds.right.right.left]
    have hrew : |V x - (c2Id * α x - c4Id * β x) / lmId| =
        |lmId * V x - (c2Id * α x - c4Id * β x)| / lmId := by
      rw [show V x - (c2Id * α x - c4Id * β x) / lmId =
          (lmId * V x - (c2Id * α x - c4Id * β x)) / lmId by field_simp [hlm_pos.ne'],
        abs_div, abs_of_pos hlm_pos]
    rw [hrew, div_le_iff₀ hlm_pos]
    nlinarith only [hdiff2, ideal_consts_bounds.right.right.left, hε_pos]
  have hα_bounds : ∀ x : Fin n, 0 ≤ α x ∧ α x ≤ 2 / 3 + ε := fun x ↦ by
    refine ⟨by positivity, ?_⟩
    have hle : ((S₀.filter (G.Adj x)).card : ℝ) ≤ (S₀.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hdiv : α x ≤ (S₀.card : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hle hn_pos.le
    linarith only [hdiv, (abs_le.mp ha0_close).right]
  have hβ_bounds : ∀ x : Fin n, 0 ≤ β x ∧ β x ≤ 1 / 3 + ε := fun x ↦ by
    refine ⟨by positivity, ?_⟩
    have hle : ((T.filter (G.Adj x)).card : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hdiv : β x ≤ (T.card : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hle hn_pos.le
    linarith only [hdiv, (abs_le.mp hb0_close).right]
  have hquad_lo : ∀ x : Fin n, 4 / 9 - 2500 * ε ≤ (α x) ^ 2 - 2 * α x * β x + 4 * (β x) ^ 2 := by
    intro x
    set U0 : ℝ := (c1Id * α x + c3Id * β x) / lpId
    set V0 : ℝ := (c2Id * α x - c4Id * β x) / lmId
    have hlp_pos : 0 < lpId := by linarith only [ideal_consts_bounds.left]
    have hlm_pos : 0 < lmId := by linarith only [ideal_consts_bounds.right.right.left]
    have hU0_bounds : 0 ≤ U0 ∧ U0 ≤ 2 := by
      refine ⟨div_nonneg (by nlinarith only [c1Id_pos, c3Id_pos, (hα_bounds x).left,
        (hβ_bounds x).left]) hlp_pos.le, ?_⟩
      rw [div_le_iff₀ hlp_pos]
      nlinarith only [(hα_bounds x).right, (hβ_bounds x).right, hε_small, c1Id_pos, c3Id_pos,
        ideal_consts_bounds.left, ideal_consts_bounds.right.right.right.right.right.left,
        ideal_consts_bounds.right.right.right.right.right.right.right.right.right.left]
    have hV0_abs : |V0| ≤ 6 := by
      rw [abs_div, abs_of_pos hlm_pos, div_le_iff₀ hlm_pos]
      calc |c2Id * α x - c4Id * β x| ≤ |c2Id * α x| + |c4Id * β x| := abs_sub _ _
        _ = c2Id * α x + c4Id * β x := by
              rw [abs_mul, abs_mul, abs_of_pos c2Id_pos, abs_of_pos c4Id_pos,
                abs_of_nonneg (hα_bounds x).left, abs_of_nonneg (hβ_bounds x).left]
        _ ≤ 6 * lmId := by
              nlinarith only [(hα_bounds x).right, (hβ_bounds x).right, hε_small,
                c2Id_pos, c4Id_pos, ideal_consts_bounds.right.right.left,
                ideal_consts_bounds.right.right.right.right.right.right.right.left,
                c4Id_bounds.right]
    have hdU : lpId * (U x) ^ 2 - lpId * U0 ^ 2 ≤ 150 * ε := by
      have hid : lpId * (U x) ^ 2 - lpId * U0 ^ 2 = lpId * (U x + U0) * (U x - U0) := by ring
      have h1 : lpId * (U x + U0) * (U x - U0) ≤ lpId * (U x + U0) * |U x - U0| :=
        mul_le_mul_of_nonneg_left (le_abs_self _)
          (by nlinarith only [hlp_pos, hU_nn x, hU0_bounds.left])
      have h2 : lpId * (U x + U0) ≤ 4 := by
        nlinarith only [ideal_consts_bounds.right.left, hU_le2 x, hU0_bounds.right,
          hlp_pos, hU_nn x, hU0_bounds.left]
      have h3 : |U x - U0| ≤ 35 * ε := hU_approx x
      rw [hid]
      exact h1.trans ((mul_le_mul h2 h3 (abs_nonneg _) (by positivity)).trans
        (by linarith only [hε_pos]))
    have hdV : lmId * (V x) ^ 2 - lmId * V0 ^ 2 ≤ 1200 * ε := by
      have hid : lmId * (V x) ^ 2 - lmId * V0 ^ 2 = lmId * (V x + V0) * (V x - V0) := by ring
      have h1 : lmId * (V x + V0) * (V x - V0) ≤ lmId * |V x + V0| * |V x - V0| := by
        calc lmId * (V x + V0) * (V x - V0) ≤ |lmId * (V x + V0) * (V x - V0)| := le_abs_self _
          _ = lmId * |V x + V0| * |V x - V0| := by rw [abs_mul, abs_mul, abs_of_pos hlm_pos]
      have hsum : |V x + V0| ≤ 12 :=
        (abs_add_le (V x) V0).trans (by linarith only [hV_le6 x, hV0_abs])
      have h2 : lmId * |V x + V0| ≤ 36 / 10 := by
        nlinarith only [hsum, ideal_consts_bounds.right.right.right.left, hlm_pos,
          abs_nonneg (V x + V0)]
      have h3 : |V x - V0| ≤ 320 * ε := hV_approx x
      rw [hid]
      exact h1.trans ((mul_le_mul h2 h3 (abs_nonneg _) (by positivity)).trans
        (by linarith only [hε_pos]))
    have hQ_eq : lpId * U0 ^ 2 + lmId * V0 ^ 2 =
        (3 * Real.sqrt 3 / 2) * ((α x) ^ 2 - 2 * α x * β x + 4 * (β x) ^ 2) := by
      rw [← ideal_quad_id (α x) (β x)]
      simp only [U0, V0]; field_simp [hlp_pos.ne', hlm_pos.ne']
    have hQ_ge : 2 / Real.sqrt 3 - 2350 * ε ≤
        (3 * Real.sqrt 3 / 2) * ((α x) ^ 2 - 2 * α x * β x + 4 * (β x) ^ 2) := by
      linarith only [hclone x, hdU, hdV, hQ_eq]
    have hs3_pos : 0 < Real.sqrt 3 := by linarith only [sqrt_three_bounds.left]
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hQ_ge (by positivity : 0 ≤ 2 / (3 * Real.sqrt 3))
    have hlhs_eq : 2 / (3 * Real.sqrt 3) * (2 / Real.sqrt 3 - 2350 * ε) =
        4 / 9 - 2 / (3 * Real.sqrt 3) * (2350 * ε) := by
      rw [mul_sub]; congr 1
      rw [div_mul_div_comm, show 3 * Real.sqrt 3 * Real.sqrt 3 = 3 * Real.sqrt 3 ^ 2 by ring,
        hs3_sq]; norm_num
    have hrhs_eq : 2 / (3 * Real.sqrt 3) *
        ((3 * Real.sqrt 3 / 2) * ((α x) ^ 2 - 2 * α x * β x + 4 * (β x) ^ 2)) =
        (α x) ^ 2 - 2 * α x * β x + 4 * (β x) ^ 2 := by field_simp [hs3_pos.ne']
    have hcoeff : 2 / (3 * Real.sqrt 3) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [sqrt_three_bounds.left]
    rw [hlhs_eq, hrhs_eq] at hmul; nlinarith only [hmul, hcoeff, hε_pos]
  have hcorners : ∀ x : Fin n,
      (2 / 3 - α x ≤ δ ∧ 2 / 3 - 2 * β x ≤ δ) ∨
      (2 / 3 - α x ≤ δ ∧ 2 * β x < δ) ∨
      (α x < δ ∧ 2 / 3 - 2 * β x ≤ δ) := fun x ↦ by
    set X := α x; set Y := 2 * β x
    have hX0 : 0 ≤ X := (hα_bounds x).left
    have hX1 : X ≤ 2 / 3 + ε := (hα_bounds x).right
    have hY0 : 0 ≤ Y := by linarith only [(hβ_bounds x).left]
    have hY1 : Y ≤ 2 / 3 + 2 * ε := by linarith only [(hβ_bounds x).right]
    have hid : X * (2 / 3 - X) + Y * (2 / 3 - Y) + (2 / 3 - X) * (2 / 3 - Y) ≤ 2500 * ε := by
      have h1 := hquad_lo x
      have h2 : X ^ 2 - X * Y + Y ^ 2 = (α x) ^ 2 - 2 * α x * β x + 4 * (β x) ^ 2 := by
        simp only [X, Y]; ring
      linarith only [h1, h2]
    have hX_dich : X < δ ∨ 2 / 3 - X ≤ δ := by
      by_contra h; push Not at h
      have hterm1 : δ * δ ≤ X * (2 / 3 - X) := by nlinarith only [h.left, h.right, hδ_pos]
      have hterm2 : -4 * ε ≤ (2 / 3 + Y - X) * (2 / 3 - Y) := by
        by_cases hY : 0 ≤ 2 / 3 - Y
        · have : 0 ≤ 2 / 3 + Y - X := by linarith only [h.right, hY0, hδ_pos]
          nlinarith only [this, hY, hε_pos]
        · push Not at hY
          have : 2 / 3 + Y - X ≤ 2 := by linarith only [hY1, hX0, hε_small]
          nlinarith only [this, hY, hY1]
      have hsum : X * (2 / 3 - X) + (2 / 3 + Y - X) * (2 / 3 - Y) =
          X * (2 / 3 - X) + Y * (2 / 3 - Y) + (2 / 3 - X) * (2 / 3 - Y) := by ring
      have hgap : (2500 : ℝ) * ε + 4 * ε < δ * δ := by rw [hε_eq, hδ_eq]; norm_num
      linarith only [hterm1, hterm2, hsum, hid, hgap]
    have hY_dich : Y < δ ∨ 2 / 3 - Y ≤ δ := by
      by_contra h; push Not at h
      have hterm1 : δ * δ ≤ Y * (2 / 3 - Y) := by nlinarith only [h.left, h.right, hδ_pos]
      have hterm2 : -2 * ε ≤ (2 / 3 + X - Y) * (2 / 3 - X) := by
        by_cases hX : 0 ≤ 2 / 3 - X
        · have : 0 ≤ 2 / 3 + X - Y := by linarith only [h.right, hX0, hδ_pos]
          nlinarith only [this, hX, hε_pos]
        · push Not at hX
          have : 2 / 3 + X - Y ≤ 2 := by linarith only [hX1, hY0, hε_small]
          nlinarith only [this, hX, hX1]
      have hsum : Y * (2 / 3 - Y) + (2 / 3 + X - Y) * (2 / 3 - X) =
          X * (2 / 3 - X) + Y * (2 / 3 - Y) + (2 / 3 - X) * (2 / 3 - Y) := by ring
      have hgap : (2500 : ℝ) * ε + 2 * ε < δ * δ := by rw [hε_eq, hδ_eq]; norm_num
      linarith only [hterm1, hterm2, hsum, hid, hgap]
    rcases hX_dich with hX | hX <;> rcases hY_dich with hY | hY
    · exfalso
      have h1 : X ^ 2 - X * Y + Y ^ 2 ≤ 2 * δ ^ 2 := by nlinarith only [hX0, hY0, hX, hY]
      have h2 : X ^ 2 - X * Y + Y ^ 2 = (α x) ^ 2 - 2 * α x * β x + 4 * (β x) ^ 2 := by
        simp only [X, Y]; ring
      have h3 := hquad_lo x
      have hgap : 2 * δ ^ 2 < 4 / 9 - 2500 * ε := by rw [hε_eq, hδ_eq]; norm_num
      linarith only [h1, h2, h3, hgap]
    · exact Or.inr (Or.inr ⟨hX, hY⟩)
    · exact Or.inr (Or.inl ⟨hX, hY⟩)
    · exact Or.inl ⟨hX, hY⟩
  set Aset : Finset (Fin n) := Finset.univ.filter fun x ↦ 2 / 3 - α x ≤ δ ∧ 2 / 3 - 2 * β x ≤ δ
  set Bset : Finset (Fin n) := Finset.univ.filter fun x ↦ 2 / 3 - α x ≤ δ ∧ 2 * β x < δ
  set Cset : Finset (Fin n) := Finset.univ.filter fun x ↦ α x < δ ∧ 2 / 3 - 2 * β x ≤ δ
  have h2δ : 2 * δ < 2 / 3 := by rw [hδ_eq]; norm_num
  have hAB : Disjoint Aset Bset := Finset.disjoint_left.mpr fun x hA hB ↦ by
    have h1 := (Finset.mem_filter.mp hA).right.right
    have h2 := (Finset.mem_filter.mp hB).right.right
    linarith only [h1, h2, h2δ]
  have hAC : Disjoint Aset Cset := Finset.disjoint_left.mpr fun x hA hC ↦ by
    have h1 := (Finset.mem_filter.mp hA).right.left
    have h2 := (Finset.mem_filter.mp hC).right.left
    linarith only [h1, h2, h2δ]
  have hBC : Disjoint Bset Cset := Finset.disjoint_left.mpr fun x hB hC ↦ by
    have h1 := (Finset.mem_filter.mp hB).right.left
    have h2 := (Finset.mem_filter.mp hC).right.left
    linarith only [h1, h2, h2δ]
  have hcov : ∀ x : Fin n, x ∈ Aset ∨ x ∈ Bset ∨ x ∈ Cset := fun x ↦ by
    rcases hcorners x with h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hUV_part : ∀ (x : Fin n) (uT vT : ℝ) (αT βT : ℝ),
      uT = (c1Id * αT + c3Id * βT) / lpId → vT = (c2Id * αT - c4Id * βT) / lmId →
      |α x - αT| ≤ δ → |β x - βT| ≤ δ →
      |U x - uT| ≤ 3 / 1000 ∧ |V x - vT| ≤ 12 / 1000 := by
    intro x uT vT αT βT huT hvT hαd hβd
    have hlp_pos : 0 < lpId := by linarith only [ideal_consts_bounds.left]
    have hlm_pos : 0 < lmId := by linarith only [ideal_consts_bounds.right.right.left]
    have hc1_le : c1Id ≤ 6 / 5 := ideal_consts_bounds.right.right.right.right.right.left.le
    have hc2_le : c2Id ≤ 3 / 5 :=
      ideal_consts_bounds.right.right.right.right.right.right.right.left.le
    have hc3_le : c3Id ≤ 9 / 10 :=
      ideal_consts_bounds.right.right.right.right.right.right.right.right.right.left.le
    have hc4_le : c4Id ≤ 8 / 5 :=
      ideal_consts_bounds.right.right.right.right.right.right.right.right.right.right.right.le
    constructor
    · have h1 := hU_approx x
      have h2 : |(c1Id * α x + c3Id * β x) / lpId - uT| ≤ 25 / 10000 := by
        rw [huT, ← sub_div, abs_div, abs_of_pos hlp_pos, div_le_iff₀ hlp_pos]
        have hid : (c1Id * α x + c3Id * β x) - (c1Id * αT + c3Id * βT) =
            c1Id * (α x - αT) + c3Id * (β x - βT) := by ring
        rw [hid]
        calc _ ≤ |c1Id * (α x - αT)| + |c3Id * (β x - βT)| := abs_add_le _ _
          _ = c1Id * |α x - αT| + c3Id * |β x - βT| := by
                rw [abs_mul, abs_mul, abs_of_pos c1Id_pos, abs_of_pos c3Id_pos]
          _ ≤ 25 / 10000 * lpId := by
                have h910 := ideal_consts_bounds.left
                nlinarith only [hc1_le, hc3_le, c1Id_pos, c3Id_pos, hαd, hβd, h910, hδ_eq]
      have htri := abs_add_le (U x - (c1Id * α x + c3Id * β x) / lpId)
        ((c1Id * α x + c3Id * β x) / lpId - uT)
      rw [sub_add_sub_cancel] at htri
      have : 35 * ε + 25 / 10000 ≤ 3 / 1000 := by rw [hε_eq]; norm_num
      linarith only [htri, h1, h2, this]
    · have h1 := hV_approx x
      have h2 : |(c2Id * α x - c4Id * β x) / lmId - vT| ≤ 115 / 10000 := by
        rw [hvT, ← sub_div, abs_div, abs_of_pos hlm_pos, div_le_iff₀ hlm_pos]
        have hid : (c2Id * α x - c4Id * β x) - (c2Id * αT - c4Id * βT) =
            c2Id * (α x - αT) - c4Id * (β x - βT) := by ring
        rw [hid]
        calc _ ≤ |c2Id * (α x - αT)| + |c4Id * (β x - βT)| := abs_sub _ _
          _ = c2Id * |α x - αT| + c4Id * |β x - βT| := by
                rw [abs_mul, abs_mul, abs_of_pos c2Id_pos, abs_of_pos c4Id_pos]
          _ ≤ 115 / 10000 * lmId := by
                have h22 := ideal_consts_bounds.right.right.left
                nlinarith only [hc2_le, hc4_le, c2Id_pos, c4Id_pos, hαd, hβd, h22, hδ_eq]
      have htri := abs_add_le (V x - (c2Id * α x - c4Id * β x) / lmId)
        ((c2Id * α x - c4Id * β x) / lmId - vT)
      rw [sub_add_sub_cancel] at htri
      have : 320 * ε + 115 / 10000 ≤ 12 / 1000 := by rw [hε_eq]; norm_num
      linarith only [htri, h1, h2, this]
  refine ⟨Aset, Bset, Cset, hAB, hAC, hBC, hcov, hU_le2, ?_, ?_, ?_⟩
  · intro x hx
    have ⟨hA1, hA2⟩ := (Finset.mem_filter.mp hx).right
    have hlp_pos : 0 < lpId := by linarith only [ideal_consts_bounds.left]
    have hlm_pos : 0 < lmId := by linarith only [ideal_consts_bounds.right.right.left]
    refine hUV_part x c1Id (-c2Id) (2 / 3) (1 / 3) ?_ ?_ ?_ ?_
    · rw [eq_div_iff hlp_pos.ne']; linarith only [ideal_linear_rels.left]
    · rw [eq_div_iff hlm_pos.ne']; linarith only [ideal_linear_rels.right.left]
    · rw [abs_le]; constructor <;> linarith only [hA1, (hα_bounds x).right, hε_le_δ]
    · rw [abs_le]; constructor <;> linarith only [hA2, (hβ_bounds x).right, hε_le_δ]
  · intro x hx
    have ⟨hB1, hB2⟩ := (Finset.mem_filter.mp hx).right
    refine hUV_part x c3Id c4Id (2 / 3) 0 ?_ ?_ ?_ ?_
    · rw [mul_zero, add_zero, show c1Id * (2 / 3) / lpId = (2 / 3) * c1Id / lpId by ring,
        ideal_linear_rels.right.right.left]
    · rw [mul_zero, sub_zero, show c2Id * (2 / 3) / lmId = (2 / 3) * c2Id / lmId by ring,
        ideal_linear_rels.right.right.right.left]
    · rw [abs_le]; constructor <;> linarith only [hB1, (hα_bounds x).right, hε_le_δ]
    · rw [abs_le]; constructor <;> linarith only [hB2, (hβ_bounds x).left, hδ_pos]
  · intro x hx
    have ⟨hC1, hC2⟩ := (Finset.mem_filter.mp hx).right
    refine hUV_part x ((2 - Real.sqrt 3) * c1Id) (-(2 + Real.sqrt 3) * c2Id) 0 (1 / 3) ?_ ?_ ?_ ?_
    · rw [mul_zero, zero_add, show c3Id * (1 / 3) / lpId = (1 / 3) * c3Id / lpId by ring,
        ideal_linear_rels.right.right.right.right.left]
    · rw [mul_zero, zero_sub, neg_div, show c4Id * (1 / 3) / lmId = (1 / 3) * c4Id / lmId by ring,
        ideal_linear_rels.right.right.right.right.right]; ring
    · rw [abs_le]; constructor <;> linarith only [hC1, (hα_bounds x).left, hδ_pos]
    · rw [abs_le]; constructor <;> linarith only [hC2, (hβ_bounds x).right, hε_le_δ]

/-- **Structural characterization of maximum-spread graphs** (Breen, Riasanovsky, Tait, and
Urschel, 2022, Theorem 1.1): there exists an integer threshold `N₀ ≥ 2` such that for every
`n ≥ N₀`, every simple graph `G` on `Fin n` maximizing `SimpleGraph.graphSpread` is isomorphic to
the canonical split graph `SimpleGraph.splitCliqueIndepJoin n` (`K_{⌊2n/3⌋} ∨ K̄_{⌈n/3⌉}`). -/
theorem exists_forall_isMax_graphSpread_iso_splitCliqueIndepJoin :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.graphSpread ≤ G.graphSpread) →
        Nonempty (G ≃g SimpleGraph.splitCliqueIndepJoin n) := by
  obtain ⟨ε, hε_eq⟩ : ∃ ε : ℝ, ε = (1 : ℝ) / 10 ^ 10 := ⟨_, rfl⟩
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = (1 : ℝ) / 1000 := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  obtain ⟨N₁, _, hN₁⟩ := graphSpread_eigenvector_stability ε hε_pos
  refine ⟨max N₁ (10 ^ 10), by omega, fun {n} hn G _ hmax ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn10 : 10 ^ 10 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsp_gt : (2 * (n : ℝ) - 1) / Real.sqrt 3 < G.graphSpread :=
    lt_of_lt_of_le (SimpleGraph.div_sqrt_three_lt_graphSpread_splitCliqueIndepJoin (by omega))
      (hmax (SimpleGraph.splitCliqueIndepJoin n))
  obtain ⟨T, u, v, hT_card, hu_nn, hu1, hv1, hu_eig, hv_eig, hlp_close, hlm_close,
    hu_approx, hv_approx⟩ := hN₁ hn1 G hsp_gt
  change |(G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue / (n : ℝ) - lpId| ≤ 2 * ε at hlp_close
  change |-(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue / (n : ℝ) - lmId| ≤ 2 * ε at hlm_close
  change ∑ i : Fin n, (u i - (if i ∉ T then c1Id else c3Id) / Real.sqrt n) ^ 2 ≤
    (25 * ε) ^ 2 at hu_approx
  change ∑ i : Fin n, (v i - (if i ∉ T then -c2Id else c4Id) / Real.sqrt n) ^ 2 ≤
    (50 * ε) ^ 2 at hv_approx
  obtain ⟨Aset, Bset, Cset, hAB, hAC, hBC, hcov, hU_le2, hUV_A, hUV_B, hUV_C⟩ :=
    vertex_degree_corner_partition hn10 hε_eq hδ_eq hmax T hT_card hu_nn hu1 hv1 hu_eig hv_eig
      hlp_close hlm_close hu_approx hv_approx
  have hG_exact := threePart_exact_adj_of_uv_bounds (by omega) hmax hu_nn hu1 hv1 hu_eig hv_eig
    hU_le2 Aset Bset Cset hAB hAC hBC hcov hUV_A hUV_B hUV_C
  set S₀ : Finset (Fin n) := Tᶜ
  set V : Fin n → ℝ := fun i ↦ Real.sqrt n * v i
  have hV_l2 : ∑ x : Fin n, (V x - (if x ∉ T then -c2Id else c4Id)) ^ 2 ≤
      (50 * ε) ^ 2 * (n : ℝ) := by
    have hrew : ∀ x : Fin n, (V x - (if x ∉ T then -c2Id else c4Id)) ^ 2 =
        (n : ℝ) * (v x - (if x ∉ T then -c2Id else c4Id) / Real.sqrt n) ^ 2 := fun x ↦ by
      simp only [V]
      have : Real.sqrt n * v x - (if x ∉ T then -c2Id else c4Id) =
          Real.sqrt n * (v x - (if x ∉ T then -c2Id else c4Id) / Real.sqrt n) := by
        field_simp [hsqn_pos.ne']
      rw [this, mul_pow, hsqn_sq]
    simp_rw [hrew, ← Finset.mul_sum]
    nlinarith only [hv_approx, hn_pos]
  have hcard_from_gap : ∀ s : Finset (Fin n),
      (∀ x ∈ s, (1 : ℝ) ≤ |V x - (if x ∉ T then -c2Id else c4Id)|) →
      (s.card : ℝ) ≤ (n : ℝ) / 100 := fun s hs ↦ by
    have h1 : (s.card : ℝ) ≤ ∑ x ∈ s, (V x - (if x ∉ T then -c2Id else c4Id)) ^ 2 := by
      calc (s.card : ℝ) = ∑ _x ∈ s, (1 : ℝ) := by simp
        _ ≤ ∑ x ∈ s, (V x - (if x ∉ T then -c2Id else c4Id)) ^ 2 :=
              Finset.sum_le_sum fun x hx ↦ by
                have h := hs x hx
                nlinarith only [h, sq_abs (V x - (if x ∉ T then -c2Id else c4Id))]
    have h2 : ∑ x ∈ s, (V x - (if x ∉ T then -c2Id else c4Id)) ^ 2 ≤
        ∑ x : Fin n, (V x - (if x ∉ T then -c2Id else c4Id)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have h3 : (50 * ε) ^ 2 ≤ 1 / 100 := by rw [hε_eq]; norm_num
    nlinarith only [h1, h2, hV_l2, h3, hn_pos]
  have hc2_lo := ideal_consts_bounds.right.right.right.right.right.right.left
  have hc2_hi := ideal_consts_bounds.right.right.right.right.right.right.right.left
  have hc4_lo := c4Id_bounds.left
  have hc_small : (Cset.card : ℝ) ≤ (n : ℝ) / 100 := by
    refine hcard_from_gap Cset fun x hx ↦ ?_
    have hVx_le : V x ≤ -(18 / 10 : ℝ) := by
      nlinarith only [(abs_le.mp (hUV_C x hx).right).right, sqrt_three_bounds.left, hc2_lo]
    by_cases hxT : x ∈ T
    · simp only [hxT, not_true_eq_false, ite_false]
      rw [abs_of_neg (by linarith only [hVx_le, hc4_lo])]; linarith only [hVx_le, hc4_lo]
    · simp only [hxT, not_false_eq_true, ite_true]
      rw [abs_of_neg (by linarith only [hVx_le, hc2_hi])]; linarith only [hVx_le, hc2_hi]
  have hAT_small : ((Aset ∩ T).card : ℝ) ≤ (n : ℝ) / 100 := by
    refine hcard_from_gap (Aset ∩ T) fun x hx ↦ ?_
    have ⟨hxA, hxT⟩ := Finset.mem_inter.mp hx
    have hVx := (abs_le.mp (hUV_A x hxA).right).right
    simp only [hxT, not_true_eq_false, ite_false]
    rw [abs_of_neg (by linarith only [hVx, hc2_lo, hc4_lo])]; linarith only [hVx, hc2_lo, hc4_lo]
  have hBS_small : ((Bset ∩ S₀).card : ℝ) ≤ (n : ℝ) / 100 := by
    refine hcard_from_gap (Bset ∩ S₀) fun x hx ↦ ?_
    have ⟨hxB, hxS⟩ := Finset.mem_inter.mp hx
    have hxT : x ∉ T := Finset.mem_compl.mp hxS
    have hVx := (abs_le.mp (hUV_B x hxB).right).left
    simp only [hxT, not_false_eq_true, ite_true]
    rw [abs_of_pos (by linarith only [hVx, hc2_lo, hc4_lo])]; linarith only [hVx, hc2_lo, hc4_lo]
  have habc_sum : Aset.card + Bset.card + Cset.card = n := by
    have hunion : (Aset ∪ Bset ∪ Cset) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hcov i with h | h | h <;> tauto
    have h2 : (Aset ∪ Bset ∪ Cset).card = Aset.card + Bset.card + Cset.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        Finset.card_union_of_disjoint hAB]
    rw [← h2, hunion, Finset.card_univ, Fintype.card_fin]
  have hε_small : ε ≤ 1 / 100 := by rw [hε_eq]; norm_num
  have hb_ge_n4 : (n : ℝ) / 4 ≤ (Bset.card : ℝ) := by
    have hsub : T ⊆ (Aset ∩ T) ∪ Bset ∪ Cset := fun x hx ↦ by
      rcases hcov x with hA | hB | hC
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hA, hx⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hB)
      · exact Finset.mem_union_right _ hC
    have hcard : (T.card : ℝ) ≤ ((Aset ∩ T).card : ℝ) + (Bset.card : ℝ) + (Cset.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    nlinarith only [hcard, (abs_le.mp hT_card).left, hAT_small, hc_small, hε_small, hn_pos]
  have hb_le_2n5 : (Bset.card : ℝ) ≤ 2 * (n : ℝ) / 5 := by
    have hsub : Bset ⊆ T ∪ (Bset ∩ S₀) := fun x hx ↦ by
      by_cases hxT : x ∈ T
      · exact Finset.mem_union_left _ hxT
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_compl.mpr hxT⟩)
    have hcard : (Bset.card : ℝ) ≤ (T.card : ℝ) + ((Bset ∩ S₀).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    nlinarith only [hcard, (abs_le.mp hT_card).right, hBS_small, hε_small, hn_pos]
  have ha_ge_n2 : (n : ℝ) / 2 ≤ (Aset.card : ℝ) := by
    have hsum : (Aset.card : ℝ) + (Bset.card : ℝ) + (Cset.card : ℝ) = (n : ℝ) := by
      exact_mod_cast habc_sum
    linarith only [hsum, hb_le_2n5, hc_small]
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1000 ≤ n by omega)
  have ha2 : 2 ≤ Aset.card := by
    exact_mod_cast (show (2 : ℝ) ≤ (Aset.card : ℝ) by linarith only [ha_ge_n2, hn1000])
  have hb1 : 1 ≤ Bset.card := by
    exact_mod_cast (show (1 : ℝ) ≤ (Bset.card : ℝ) by linarith only [hb_ge_n4, hn1000])
  have hc_lt : Cset.card + 1 < Aset.card + Bset.card := by
    exact_mod_cast (show (Cset.card : ℝ) + 1 < (Aset.card : ℝ) + (Bset.card : ℝ) by
      linarith only [hc_small, ha_ge_n2, hb_ge_n4, hn1000])
  have hc0 : Cset.card = 0 :=
    threePart_elim_c_eq_zero hmax Aset Bset Cset hAB hAC hBC hcov ha2 hb1 hc_lt hG_exact
  have hC_empty : Cset = ∅ := Finset.card_eq_zero.mp hc0
  have hG_split : ∀ i j : Fin n, G.Adj i j ↔ i ≠ j ∧ (i ∈ Aset ∨ j ∈ Aset) := fun i j ↦ by
    rw [hG_exact i j]
    have hBC' : ∀ x : Fin n, x ∈ Bset ↔ x ∉ Aset := fun x ↦
      ⟨fun hxB ↦ Finset.disjoint_right.mp hAB hxB, fun hxA ↦ by
        rcases hcov x with h | h | h
        · exact absurd h hxA
        · exact h
        · rw [hC_empty] at h; exact absurd h (Finset.notMem_empty x)⟩
    simp only [hC_empty, Finset.notMem_empty, and_false, false_and, or_false, hBC']; tauto
  exact split_iso_of_card_eq_two_thirds (by omega) (hmax (SimpleGraph.splitCliqueIndepJoin n))
    Aset (by omega) (by omega) hG_split

end MainTheorem

end PaperLib
