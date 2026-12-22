/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SplitSpread

import PaperLib.Combinatorics.SpectralGraph.RankOneSpread

/-!
# Structural Reductions for Maximum-Spread Graphs

Single-edge optimality, exact quadratic spread bounds for split graphs `K_k ∨ K̄_{n - k}`, and
the cubic Vieta elimination step showing that a three-part equitable graph `K_a`–`K̄_b`–`K̄_c`
maximizing `SimpleGraph.graphSpread` must have `c = 0` (Breen, Riasanovsky, Tait, and Urschel,
2022, Section 4).

## Main declarations

- `PaperLib.maximizer_edge_flip`: single-edge addition/deletion optimality criterion for a
  graph maximizing `SimpleGraph.graphSpread`.
- `PaperLib.splitGraph_graphSpread_ge`: lower bound `√((k - 1)² + 4 k (n - k))` on the spread of
  the split graph `K_k ∨ K̄_{n - k}`.
- `PaperLib.splitPart_graphSpread_le`: matching upper bound on the spread of any split graph on
  `Fin n` with clique part `Aset`.
- `PaperLib.threePart_elim_c_eq_zero`: cubic Vieta elimination forcing the third part `Cset` to
  be empty in any three-part equitable maximizer.

## References

- J. Breen, A. W. N. Riasanovsky, M. Tait, and J. Urschel, *Maximum spread of graphs and bipartite
  graphs*, Communications of the American Mathematical Society **2** (2022), 417–480.
  DOI: `10.1090/cams/14`.
* Susie Lu, John Urschel, *On the Maximum Spread of Non-Negative Matrices*, arXiv:2508.05760
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib

/-- **Single-edge optimality criterion for maximum-spread graphs**: if `G` maximizes
`SimpleGraph.graphSpread` on `Fin n` with unit top and bottom eigenvectors `u` and `v`, then
`v p * v q < u p * u q` forces `G.Adj p q` and `u p * u q < v p * v q` forces `¬ G.Adj p q`. -/
theorem maximizer_edge_flip {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.graphSpread ≤ G.graphSpread)
    {u v : Fin n → ℝ} (hu1 : dotProduct u u = 1) (hv1 : dotProduct v v = 1)
    (hu_eig : G.adjMatrix ℝ *ᵥ u = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue • u)
    (hv_eig : G.adjMatrix ℝ *ᵥ v = (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue • v)
    {p q : Fin n} (hpq : p ≠ q) :
    (v p * v q < u p * u q → G.Adj p q) ∧ (u p * u q < v p * v q → ¬ G.Adj p q) := by
  have : Nonempty (Fin n) := ⟨p⟩
  have hG_symm := G.isSymm_adjMatrix (α := ℝ)
  have hGu : dotProduct u (G.adjMatrix ℝ *ᵥ u) = hG_symm.maxEigenvalue := by
    rw [hu_eig, dotProduct_smul, hu1, smul_eq_mul, mul_one]
  have hGv : dotProduct v (G.adjMatrix ℝ *ᵥ v) = hG_symm.minEigenvalue := by
    rw [hv_eig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
  have hGsp : G.graphSpread = hG_symm.maxEigenvalue - hG_symm.minEigenvalue := by
    rw [SimpleGraph.graphSpread_def, hG_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
  constructor
  · intro hlt
    by_contra hna
    let H : SimpleGraph (Fin n) :=
      { Adj := fun i j ↦ G.Adj i j ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p)
        symm := ⟨fun _ _ h ↦ by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
        loopless := ⟨fun i h ↦ by
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact G.loopless.irrefl i h
          · exact hpq h
          · exact hpq h.symm⟩ }
    let hDecH : DecidableRel H.Adj := fun i j ↦
      inferInstanceAs (Decidable (G.Adj i j ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p)))
    have hquad : ∀ x : Fin n → ℝ,
        dotProduct x ((@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) *ᵥ x) =
          dotProduct x (G.adjMatrix ℝ *ᵥ x) + 2 * x p * x q := fun x ↦ by
      have hentry : ∀ i j : Fin n, (@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) i j =
          G.adjMatrix ℝ i j +
            (if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0) := fun i j ↦ by
        simp only [SimpleGraph.adjMatrix_apply]
        change (if G.Adj i j ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (1 : ℝ) else 0) = _
        by_cases h1 : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
        · have hnot : ¬ G.Adj i j := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hna
            · exact fun h ↦ hna h.symm
          simp [h1, hnot]
        · simp [h1]
      simp only [dotProduct, Matrix.mulVec, hentry, add_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      have hterm : ∀ i : Fin n,
          x i * ∑ j : Fin n,
              (if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (1 : ℝ) else 0) * x j =
            (if i = p then x p * x q else 0) + (if i = q then x q * x p else 0) := fun i ↦ by
        by_cases hip : i = p
        · subst hip
          simp only [true_and, hpq, false_and, or_false, ite_true, ite_false, add_zero, one_mul,
            zero_mul, ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
        · by_cases hiq : i = q
          · subst hiq
            simp only [hip, false_and, true_and, false_or, ite_false, ite_true, zero_add, one_mul,
              zero_mul, ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
          · simp [hip, hiq]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']; ring
    have hH_symm := @SimpleGraph.isSymm_adjMatrix ℝ _ H hDecH _ _
    have hHu := hH_symm.dotProduct_mulVec_le_maxEigenvalue_mul u
    have hHv := hH_symm.minEigenvalue_mul_dotProduct_le v
    rw [hu1, mul_one, hquad u, hGu] at hHu
    rw [hv1, mul_one, hquad v, hGv] at hHv
    have hHsp : @SimpleGraph.graphSpread _ _ _ H hDecH =
        hH_symm.maxEigenvalue - hH_symm.minEigenvalue := by
      rw [SimpleGraph.graphSpread_def,
        hH_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
    have hle := @hmax H hDecH
    rw [hHsp, hGsp] at hle
    linarith only [hHu, hHv, hle, hlt]
  · intro hlt ha
    let H : SimpleGraph (Fin n) :=
      { Adj := fun i j ↦ G.Adj i j ∧ ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p))
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦
          ⟨h1.symm, fun h ↦ h2 (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)⟩⟩
        loopless := ⟨fun i ⟨h1, _⟩ ↦ G.loopless.irrefl i h1⟩ }
    let hDecH : DecidableRel H.Adj := fun i j ↦
      inferInstanceAs (Decidable (G.Adj i j ∧ ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p))))
    have hquad : ∀ x : Fin n → ℝ,
        dotProduct x ((@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) *ᵥ x) =
          dotProduct x (G.adjMatrix ℝ *ᵥ x) - 2 * x p * x q := fun x ↦ by
      have hentry : ∀ i j : Fin n, (@SimpleGraph.adjMatrix ℝ _ H hDecH _ _) i j =
          G.adjMatrix ℝ i j -
            (if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0) := fun i j ↦ by
        simp only [SimpleGraph.adjMatrix_apply]
        change (if G.Adj i j ∧ ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) then (1 : ℝ) else 0) = _
        by_cases h1 : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
        · have hyes : G.Adj i j := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ha
            · exact ha.symm
          simp [h1, hyes]
        · simp [h1]
      simp only [dotProduct, Matrix.mulVec, hentry, sub_mul, mul_sub, Finset.sum_sub_distrib]
      congr 1
      have hterm : ∀ i : Fin n,
          x i * ∑ j : Fin n,
              (if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (1 : ℝ) else 0) * x j =
            (if i = p then x p * x q else 0) + (if i = q then x q * x p else 0) := fun i ↦ by
        by_cases hip : i = p
        · subst hip
          simp only [true_and, hpq, false_and, or_false, ite_true, ite_false, add_zero, one_mul,
            zero_mul, ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
        · by_cases hiq : i = q
          · subst hiq
            simp only [hip, false_and, true_and, false_or, ite_false, ite_true, zero_add, one_mul,
              zero_mul, ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
          · simp [hip, hiq]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']; ring
    have hH_symm := @SimpleGraph.isSymm_adjMatrix ℝ _ H hDecH _ _
    have hHu := hH_symm.dotProduct_mulVec_le_maxEigenvalue_mul u
    have hHv := hH_symm.minEigenvalue_mul_dotProduct_le v
    rw [hu1, mul_one, hquad u, hGu] at hHu
    rw [hv1, mul_one, hquad v, hGv] at hHv
    have hHsp : @SimpleGraph.graphSpread _ _ _ H hDecH =
        hH_symm.maxEigenvalue - hH_symm.minEigenvalue := by
      rw [SimpleGraph.graphSpread_def,
        hH_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
    have hle := @hmax H hDecH
    rw [hHsp, hGsp] at hle
    linarith only [hHu, hHv, hle, hlt]

/-- **Split-graph spread lower bound**: for `1 ≤ k < n`, the split graph `K_k ∨ K̄_{n - k}` on
`Fin n` has graph spread at least `√((k - 1)² + 4 k (n - k))`. -/
theorem splitGraph_graphSpread_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ (H : SimpleGraph (Fin n)) (hDec : DecidableRel H.Adj),
      Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * (k : ℝ) * ((n - k : ℕ) : ℝ)) ≤
        @SimpleGraph.graphSpread _ _ _ H hDec := by
  let H : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ i ≠ j ∧ (i.val < k ∨ j.val < k)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  let hDec : DecidableRel H.Adj :=
    fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (i.val < k ∨ j.val < k)))
  refine ⟨H, hDec, ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set b : ℕ := n - k
  have hb1 : 1 ≤ b := by omega
  have hkb : k + b = n := by omega
  set ak : ℝ := (k : ℝ)
  set br : ℝ := (b : ℝ)
  have hak_pos : 0 < ak := by positivity
  have hbr_pos : 0 < br := by positivity
  set Δ : ℝ := Real.sqrt ((ak - 1) ^ 2 + 4 * ak * br)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hΔ_sq : Δ ^ 2 = (ak - 1) ^ 2 + 4 * ak * br := Real.sq_sqrt (by positivity)
  set lamp : ℝ := (ak - 1 + Δ) / 2
  set lamm : ℝ := (ak - 1 - Δ) / 2
  have hH_symm := @SimpleGraph.isSymm_adjMatrix ℝ _ H hDec _ _
  have hcardA : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
    have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).right⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun j _ ↦ ⟨⟨j.val, lt_trans j.isLt hkn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa using hbij
  have hcardB : (Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k)).card = b := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ i.val < k) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
      hcardA] at hsum
    omega
  have heig : ∀ lam : ℝ, lam ^ 2 - (ak - 1) * lam - ak * br = 0 →
      lam ∈ Set.Icc hH_symm.minEigenvalue hH_symm.maxEigenvalue := fun lam hroot ↦ by
    let w : Fin n → ℝ := fun i ↦ if i.val < k then lam else ak
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have := congrFun h0 ⟨k, hkn⟩
      simp only [w, lt_irrefl, ite_false, Pi.zero_apply] at this
      linarith only [hak_pos, this]
    refine hH_symm.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne ?_
    ext i
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, H, Pi.smul_apply,
      smul_eq_mul]
    have hsum_all : ∑ j : Fin n, w j = ak * lam + br * ak := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < k) w]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), w j = ak * lam := by
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), w j
            = ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), lam :=
                Finset.sum_congr rfl fun j hj ↦ by simp [w, (Finset.mem_filter.mp hj).right]
          _ = ak * lam := by rw [Finset.sum_const, hcardA, nsmul_eq_mul]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k), w j = br * ak := by
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k), w j
            = ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k), ak :=
                Finset.sum_congr rfl fun j hj ↦ by simp [w, (Finset.mem_filter.mp hj).right]
          _ = br * ak := by rw [Finset.sum_const, hcardB, nsmul_eq_mul]
      rw [h1, h2]
    by_cases hi : i.val < k
    · have hrow : ∀ j : Fin n,
          (if i ≠ j ∧ (i.val < k ∨ j.val < k) then (1 : ℝ) else 0) * w j =
            w j - if j = i then w i else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [Ne.symm hji, hi, hji]
      simp_rw [hrow]
      rw [Finset.sum_sub_distrib, hsum_all, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, w, hi]
      linarith only [hroot]
    · have hrow : ∀ j : Fin n,
          (if i ≠ j ∧ (i.val < k ∨ j.val < k) then (1 : ℝ) else 0) * w j =
            if j.val < k then lam else 0 := fun j ↦ by
        by_cases hj : j.val < k
        · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
          simp [hij, hj, w]
        · simp [hi, hj]
      simp_rw [hrow]
      rw [← Finset.sum_filter, Finset.sum_const, hcardA, nsmul_eq_mul]
      simp only [w, hi, ite_false]; ring
  have hp := heig lamp (by simp only [lamp]; linear_combination hΔ_sq / 4)
  have hm := heig lamm (by simp only [lamm]; linear_combination hΔ_sq / 4)
  rw [SimpleGraph.graphSpread_def, hH_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
  have hdiff : lamp - lamm = Δ := by simp only [lamp, lamm]; ring
  linarith only [hp.right, hm.left, hdiff]

/-- **Split-graph spread upper bound**: any simple graph on `Fin n` whose adjacency relation is
`i ≠ j ∧ (i ∈ Aset ∨ j ∈ Aset)` with `1 ≤ Aset.card < n` has graph spread at most
`√((a - 1)² + 4 a (n - a))`, where `a = Aset.card`. -/
theorem splitPart_graphSpread_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (Aset : Finset (Fin n)) (ha1 : 1 ≤ Aset.card) (han : Aset.card < n)
    (hG : ∀ i j : Fin n, G.Adj i j ↔ i ≠ j ∧ (i ∈ Aset ∨ j ∈ Aset)) :
    G.graphSpread ≤
      Real.sqrt (((Aset.card : ℝ) - 1) ^ 2 + 4 * (Aset.card : ℝ) * ((n - Aset.card : ℕ) : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set a : ℕ := Aset.card
  set b : ℕ := n - a
  have hb1 : 1 ≤ b := by omega
  have hBcard : Asetᶜ.card = b := by rw [Finset.card_compl, Fintype.card_fin]
  set ar : ℝ := (a : ℝ)
  set br : ℝ := (b : ℝ)
  have har_ge1 : (1 : ℝ) ≤ ar := by simp only [ar]; exact_mod_cast ha1
  have hbr_ge1 : (1 : ℝ) ≤ br := by simp only [br]; exact_mod_cast hb1
  have har_pos : 0 < ar := by linarith only [har_ge1]
  have hbr_pos : 0 < br := by linarith only [hbr_ge1]
  set Δ : ℝ := Real.sqrt ((ar - 1) ^ 2 + 4 * ar * br)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hΔ_sq : Δ ^ 2 = (ar - 1) ^ 2 + 4 * ar * br := Real.sq_sqrt (by positivity)
  set lamp : ℝ := (ar - 1 + Δ) / 2
  set lamm : ℝ := (ar - 1 - Δ) / 2
  have hquad : ∀ x : Fin n → ℝ,
      let S := ∑ i ∈ Aset, x i
      let T := ∑ i ∈ Asetᶜ, x i
      let P := ∑ i ∈ Aset, (x i) ^ 2
      let Q := ∑ i ∈ Asetᶜ, (x i) ^ 2
      dotProduct x x = P + Q ∧ dotProduct x (G.adjMatrix ℝ *ᵥ x) = S ^ 2 + 2 * S * T - P := by
    intro x S T P Q
    have hpart : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = (∑ i ∈ Aset, f i) + ∑ i ∈ Asetᶜ, f i :=
      fun f ↦ (Finset.sum_add_sum_compl Aset f).symm
    refine ⟨by simp only [dotProduct, ← sq, P, Q]; exact hpart _, ?_⟩
    have hrow : ∀ i : Fin n, (G.adjMatrix ℝ *ᵥ x) i = if i ∈ Aset then S + T - x i else S := by
      intro i
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, hG]
      by_cases hi : i ∈ Aset
      · conv_rhs => simp only [hi, ite_true]
        have h1 : ∀ j : Fin n, (if i ≠ j ∧ (i ∈ Aset ∨ j ∈ Aset) then (1 : ℝ) else 0) * x j =
            x j - if j = i then x i else 0 := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp
          · simp [Ne.symm hji, hi, hji]
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, hpart x, Finset.sum_ite_eq']
        simp [S, T]
      · conv_rhs => simp only [hi, ite_false]
        have h1 : ∀ j : Fin n, (if i ≠ j ∧ (i ∈ Aset ∨ j ∈ Aset) then (1 : ℝ) else 0) * x j =
            if j ∈ Aset then x j else 0 := fun j ↦ by
          by_cases hj : j ∈ Aset
          · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
            simp [hij, hj]
          · simp [hi, hj]
        simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
        rfl
    simp only [dotProduct, hrow]
    rw [hpart]
    have h1 : ∑ i ∈ Aset, x i * (if i ∈ Aset then S + T - x i else S) =
        S * (S + T) - P := by
      calc ∑ i ∈ Aset, x i * (if i ∈ Aset then S + T - x i else S)
          = ∑ i ∈ Aset, (x i * (S + T) - (x i) ^ 2) := Finset.sum_congr rfl fun i hi ↦ by
              simp only [hi, ite_true]; ring
        _ = (∑ i ∈ Aset, x i) * (S + T) - P := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = S * (S + T) - P := rfl
    have h2 : ∑ i ∈ Asetᶜ, x i * (if i ∈ Aset then S + T - x i else S) = T * S := by
      calc ∑ i ∈ Asetᶜ, x i * (if i ∈ Aset then S + T - x i else S)
          = ∑ i ∈ Asetᶜ, x i * S := Finset.sum_congr rfl fun i hi ↦ by
              simp only [Finset.mem_compl.mp hi, ite_false]
        _ = T * S := by rw [← Finset.sum_mul]
    rw [h1, h2]; ring
  have hkey : ∀ (lam : ℝ) (x : Fin n → ℝ), lam ^ 2 - (ar - 1) * lam - ar * br = 0 →
      0 ≤ lam + br →
      0 ≤ br * lam * (lam * dotProduct x x - dotProduct x (G.adjMatrix ℝ *ᵥ x)) := by
    intro lam x hroot hlb
    set S := ∑ i ∈ Aset, x i; set T := ∑ i ∈ Asetᶜ, x i
    set P := ∑ i ∈ Aset, (x i) ^ 2; set Q := ∑ i ∈ Asetᶜ, (x i) ^ 2
    obtain ⟨hxx, hxAx⟩ := hquad x
    have hcsA : S ^ 2 ≤ ar * P := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Aset (fun _ ↦ (1 : ℝ)) x
      simpa [S, P, ar, a] using h
    have hcsB : T ^ 2 ≤ br * Q := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Asetᶜ (fun _ ↦ (1 : ℝ)) x
      simpa [T, Q, br, hBcard] using h
    have hid : br * lam * (lam * (P + Q) - (S ^ 2 + 2 * S * T - P)) =
        br * (lam + br) * (ar * P - S ^ 2) + lam ^ 2 * (br * Q - T ^ 2) +
          (br * S - lam * T) ^ 2 := by
      linear_combination (br * P) * hroot
    rw [hxx, hxAx, hid]
    have ht1 : 0 ≤ br * (lam + br) * (ar * P - S ^ 2) :=
      mul_nonneg (mul_nonneg hbr_pos.le hlb) (sub_nonneg.mpr hcsA)
    have ht2 : 0 ≤ lam ^ 2 * (br * Q - T ^ 2) :=
      mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hcsB)
    linarith only [ht1, ht2, sq_nonneg (br * S - lam * T)]
  have hΔ_le : Δ ≤ ar - 1 + 2 * br := by
    have h1 : 0 < ar - 1 + 2 * br := by linarith only [har_ge1, hbr_ge1]
    have h2 : (ar - 1) ^ 2 + 4 * ar * br ≤ (ar - 1 + 2 * br) ^ 2 := by
      nlinarith only [hbr_ge1, hbr_pos]
    nlinarith only [hΔ_sq, hΔ_pos, h1, h2]
  have hG_symm := G.isSymm_adjMatrix (α := ℝ)
  have hmax_le : hG_symm.maxEigenvalue ≤ lamp := by
    obtain ⟨x, hx1, hAx⟩ := hG_symm.exists_unit_eigenvector_maxEigenvalue
    have h0 := hkey lamp x (by simp only [lamp]; linear_combination hΔ_sq / 4)
      (by simp only [lamp]; linarith only [har_ge1, hΔ_pos, hbr_pos])
    rw [hAx, dotProduct_smul, hx1, smul_eq_mul, mul_one, mul_one] at h0
    have hlp_pos : 0 < lamp := by
      simp only [lamp]; linarith only [har_ge1, hΔ_pos]
    have hblp : 0 < br * lamp := mul_pos hbr_pos hlp_pos
    nlinarith only [h0, hblp]
  have hmin_ge : lamm ≤ hG_symm.minEigenvalue := by
    obtain ⟨x, hx1, hAx⟩ := hG_symm.exists_unit_eigenvector_minEigenvalue
    have h0 := hkey lamm x (by simp only [lamm]; linear_combination hΔ_sq / 4)
      (by simp only [lamm]; linarith only [hΔ_le])
    rw [hAx, dotProduct_smul, hx1, smul_eq_mul, mul_one, mul_one] at h0
    have hlm_neg : lamm < 0 := by
      have : ar - 1 < Δ := by nlinarith only [hΔ_sq, hΔ_pos, har_pos, hbr_pos]
      simp only [lamm]; linarith only [this]
    have hblm : br * lamm < 0 := mul_neg_of_pos_of_neg hbr_pos hlm_neg
    nlinarith only [h0, hblm]
  rw [SimpleGraph.graphSpread_def, hG_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
  have hdiff : lamp - lamm = Δ := by simp only [lamp, lamm]; ring
  linarith only [hmax_le, hmin_ge, hdiff]

/-- **Cubic Vieta elimination of the third part**: if a maximum-spread graph `G` on `Fin n` has
three-part equitable quotient structure `K_a` joined to `K̄_b` joined to `K̄_c` with `a ≥ 2`,
`b ≥ 1`, and `c + 1 < a + b`, then necessarily `c = 0`. -/
theorem threePart_elim_c_eq_zero {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.graphSpread ≤ G.graphSpread)
    (Aset Bset Cset : Finset (Fin n))
    (hAB : Disjoint Aset Bset) (hAC : Disjoint Aset Cset) (hBC : Disjoint Bset Cset)
    (hcov : ∀ i : Fin n, i ∈ Aset ∨ i ∈ Bset ∨ i ∈ Cset)
    (ha2 : 2 ≤ Aset.card) (hb1 : 1 ≤ Bset.card) (hc_lt : Cset.card + 1 < Aset.card + Bset.card)
    (hG : ∀ i j : Fin n, G.Adj i j ↔
      i ≠ j ∧ ((i ∈ Aset ∧ j ∈ Aset) ∨ (i ∈ Aset ∧ j ∈ Bset) ∨
        (i ∈ Bset ∧ j ∈ Aset) ∨ (i ∈ Bset ∧ j ∈ Cset) ∨ (i ∈ Cset ∧ j ∈ Bset))) :
    Cset.card = 0 := by
  by_contra hc_ne
  have hc1 : 1 ≤ Cset.card := Nat.one_le_iff_ne_zero.mpr hc_ne
  set a : ℕ := Aset.card; set b : ℕ := Bset.card; set c : ℕ := Cset.card
  have habc : a + b + c = n := by
    have h1 : (Aset ∪ Bset ∪ Cset) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hcov i with h | h | h <;> tauto
    have h2 : (Aset ∪ Bset ∪ Cset).card = a + b + c := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        Finset.card_union_of_disjoint hAB]
    rw [← h2, h1, Finset.card_univ, Fintype.card_fin]
  set ar : ℝ := (a : ℝ); set br : ℝ := (b : ℝ); set cr : ℝ := (c : ℝ)
  have har_ge2 : (2 : ℝ) ≤ ar := by simp only [ar]; exact_mod_cast ha2
  have hbr_ge1 : (1 : ℝ) ≤ br := by simp only [br]; exact_mod_cast hb1
  have hcr_ge1 : (1 : ℝ) ≤ cr := by simp only [cr]; exact_mod_cast hc1
  have hsum_gt : cr + 1 < ar + br := by simp only [ar, br, cr]; exact_mod_cast hc_lt
  have har_pos : 0 < ar := by linarith only [har_ge2]
  have hbr_pos : 0 < br := by linarith only [hbr_ge1]
  have hcr_pos : 0 < cr := by linarith only [hcr_ge1]
  set sab : ℝ := Real.sqrt (ar * br)
  set sbc : ℝ := Real.sqrt (br * cr)
  have hsab_sq : sab ^ 2 = ar * br := Real.sq_sqrt (by positivity)
  have hsbc_sq : sbc ^ 2 = br * cr := Real.sq_sqrt (by positivity)
  let MW : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![ar - 1, sab, 0], ![sab, 0, sbc], ![0, sbc, 0]]
  have hMW_symm : MW.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MW]
  have hMW_nn : ∀ i j : Fin 3, 0 ≤ MW i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [MW] <;>
      first | exact Real.sqrt_nonneg _ | linarith only [har_ge2] | norm_num
  obtain ⟨U, β, hUtU, hdiag, hβ_anti, _⟩ :=
    exists_nonneg_orth_eigenbasis_maxEigenvalue (by omega : 1 ≤ 3) hMW_symm hMW_nn
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  set r3 : ℝ := β 0; set r2 : ℝ := β 1; set r1 : ℝ := β 2
  have hr12 : r1 ≤ r2 := hβ_anti (by decide : (1 : Fin 3) ≤ 2)
  have hr23 : r2 ≤ r3 := hβ_anti (by decide : (0 : Fin 3) ≤ 1)
  have htr1 : r1 + r2 + r3 = ar - 1 := by
    have h1 : (Matrix.diagonal β).trace = MW.trace := by
      rw [← hdiag, Matrix.mul_assoc Uᵀ, Matrix.trace_mul_comm, Matrix.mul_assoc MW, hUUt,
        Matrix.mul_one]
    have hlhs : (Matrix.diagonal β).trace = r3 + r2 + r1 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, r3, r2, r1]
    have hrhs : MW.trace = ar - 1 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, MW]
    linarith only [h1, hlhs, hrhs]
  have htr2 : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = (ar - 1) ^ 2 + 2 * ar * br + 2 * br * cr := by
    have h1 : (Matrix.diagonal β * Matrix.diagonal β).trace = (MW * MW).trace := by
      rw [← hdiag]
      calc (Uᵀ * MW * U * (Uᵀ * MW * U)).trace
          = (Uᵀ * ((MW * MW) * U)).trace := by
              rw [show Uᵀ * MW * U * (Uᵀ * MW * U) = Uᵀ * MW * (U * Uᵀ) * MW * U by
                simp [Matrix.mul_assoc], hUUt]
              simp [Matrix.mul_assoc]
        _ = ((MW * MW) * (U * Uᵀ)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (MW * MW).trace := by rw [hUUt, Matrix.mul_one]
    have hlhs : (Matrix.diagonal β * Matrix.diagonal β).trace = r3 ^ 2 + r2 ^ 2 + r1 ^ 2 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, sq, r3, r2, r1]
    have hrhs : (MW * MW).trace = (ar - 1) ^ 2 + 2 * sab ^ 2 + 2 * sbc ^ 2 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, MW]; ring
    linarith only [h1, hlhs, hrhs, hsab_sq, hsbc_sq]
  have hdet : r1 * r2 * r3 = -((ar - 1) * br * cr) := by
    have hUdet : U.det ^ 2 = 1 := by
      have := congrArg Matrix.det hUtU
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at this
      exact this
    have h1 : (Matrix.diagonal β).det = MW.det := by
      rw [← hdiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      linear_combination MW.det * hUdet
    have hlhs : (Matrix.diagonal β).det = r3 * r2 * r1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
    have hrhs : MW.det = -((ar - 1) * sbc ^ 2) := by
      rw [Matrix.det_fin_three]; simp [MW]; ring
    rw [hsbc_sq] at hrhs
    linarith only [h1, hlhs, hrhs]
  have he2 : r1 * r2 + r2 * r3 + r3 * r1 = -(br * (ar + cr)) := by
    have hsq : (r1 + r2 + r3) ^ 2 = r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + 2 * (r1 * r2 + r2 * r3 + r3 * r1) :=
      by ring
    rw [htr1, htr2] at hsq
    linarith only [hsq]
  have hpoly : ∀ t : ℝ, (t - r1) * (t - r2) * (t - r3) =
      t ^ 3 - (ar - 1) * t ^ 2 - br * (ar + cr) * t + (ar - 1) * br * cr := fun t ↦ by
    have hexp : (t - r1) * (t - r2) * (t - r3) =
        t ^ 3 - (r1 + r2 + r3) * t ^ 2 + (r1 * r2 + r2 * r3 + r3 * r1) * t - r1 * r2 * r3 := by
      ring
    rw [hexp, htr1, he2, hdet]; ring
  have hdet_neg : r1 * r2 * r3 < 0 := by
    have hpos : 0 < (ar - 1) * br * cr :=
      mul_pos (mul_pos (by linarith only [har_ge2]) hbr_pos) hcr_pos
    rw [hdet]; linarith only [hpos]
  have hr1_neg : r1 < 0 := by
    by_contra h
    push Not at h
    have hr2_nn : 0 ≤ r2 := h.trans hr12
    have hr3_nn : 0 ≤ r3 := hr2_nn.trans hr23
    have hprod_nn : 0 ≤ r1 * r2 * r3 := mul_nonneg (mul_nonneg h hr2_nn) hr3_nn
    linarith only [hprod_nn, hdet_neg]
  have hr2_pos : 0 < r2 := by
    by_contra h
    push Not at h
    have hr3_pos : 0 < r3 := by linarith only [htr1, har_ge2, hr1_neg, h]
    have hprod_nn : 0 ≤ r1 * r2 * r3 :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hr1_neg.le h) hr3_pos.le
    linarith only [hprod_nn, hdet_neg]
  have hr3_pos : 0 < r3 := lt_of_lt_of_le hr2_pos hr23
  have hr1_lt_neg1 : r1 < -1 := by
    have hp := hpoly (-1)
    have hpos : 0 < ((-1) - r1) * ((-1) - r2) * ((-1) - r3) := by
      rw [hp]
      have hfac : (-1 : ℝ) ^ 3 - (ar - 1) * (-1) ^ 2 - br * (ar + cr) * -1 + (ar - 1) * br * cr =
          ar * (br - 1) + ar * br * cr := by ring
      rw [hfac]
      have h1 : 0 ≤ ar * (br - 1) := mul_nonneg har_pos.le (by linarith only [hbr_ge1])
      have h2 : 0 < ar * br * cr := mul_pos (mul_pos har_pos hbr_pos) hcr_pos
      linarith only [h1, h2]
    have h23 : 0 < ((-1) - r2) * ((-1) - r3) :=
      mul_pos_of_neg_of_neg (by linarith only [hr2_pos]) (by linarith only [hr3_pos])
    have h1 : 0 < (-1) - r1 := by nlinarith only [hpos, h23]
    linarith only [h1]
  have hr2_lt_c : r2 < cr := by
    have hp := hpoly cr
    have hneg : (cr - r1) * (cr - r2) * (cr - r3) < 0 := by
      rw [hp]
      have hfac : cr ^ 3 - (ar - 1) * cr ^ 2 - br * (ar + cr) * cr + (ar - 1) * br * cr =
          -(cr * ((ar + br - 1 - cr) * cr + br)) := by ring
      rw [hfac]
      have h1 : 0 < (ar + br - 1 - cr) * cr + br := by nlinarith only [hsum_gt, hbr_pos, hcr_pos]
      have h2 : 0 < cr * ((ar + br - 1 - cr) * cr + br) := mul_pos hcr_pos h1
      linarith only [h2]
    have hcr1 : 0 < cr - r1 := by linarith only [hcr_pos, hr1_neg]
    have hprod : (cr - r2) * (cr - r3) < 0 := by nlinarith only [hneg, hcr1]
    by_contra h
    push Not at h
    have : 0 ≤ (cr - r2) * (cr - r3) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith only [h]) (by linarith only [h, hr23])
    linarith only [hprod, this]
  have hMW_ray : ∀ y : Fin 3 → ℝ,
      r1 * dotProduct y y ≤ dotProduct y (MW *ᵥ y) ∧
        dotProduct y (MW *ᵥ y) ≤ r3 * dotProduct y y := fun y ↦ by
    set z := Uᵀ *ᵥ y
    have hzz : dotProduct z z = dotProduct y y := by
      calc dotProduct (Uᵀ *ᵥ y) (Uᵀ *ᵥ y)
          = dotProduct y (U *ᵥ (Uᵀ *ᵥ y)) := by
              conv_rhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct y y := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    have hray : dotProduct y (MW *ᵥ y) = ∑ k : Fin 3, β k * (z k) ^ 2 := by
      have hy_eq : y = U *ᵥ z := by simp only [z, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      have h1 : dotProduct y (MW *ᵥ y) = dotProduct z ((Uᵀ * MW * U) *ᵥ z) := by
        calc dotProduct y (MW *ᵥ y)
            = dotProduct (U *ᵥ z) (MW *ᵥ (U *ᵥ z)) := by rw [hy_eq]
          _ = dotProduct z (Uᵀ *ᵥ (MW *ᵥ (U *ᵥ z))) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                  dotProduct_comm]
          _ = dotProduct z ((Uᵀ * MW * U) *ᵥ z) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hdiag]; simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hlo : ∀ k : Fin 3, r1 ≤ β k := fun k ↦ hβ_anti (Fin.le_last k)
    have hhi : ∀ k : Fin 3, β k ≤ r3 := fun k ↦ hβ_anti (Nat.zero_le _)
    have hsum_z : ∑ k : Fin 3, (z k) ^ 2 = dotProduct y y := by
      simpa [dotProduct, sq] using hzz
    constructor
    · rw [hray, ← hsum_z, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hlo k) (sq_nonneg _)
    · rw [hray, ← hsum_z, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hhi k) (sq_nonneg _)
  have hpart_sum : ∀ f : Fin n → ℝ,
      ∑ i : Fin n, f i = (∑ i ∈ Aset, f i) + (∑ i ∈ Bset, f i) + ∑ i ∈ Cset, f i := fun f ↦ by
    have hunion : (Aset ∪ Bset ∪ Cset) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hcov i with h | h | h <;> tauto
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.sum_union hAB]
  have hG_ray : ∀ x : Fin n → ℝ,
      r1 * dotProduct x x ≤ dotProduct x (G.adjMatrix ℝ *ᵥ x) ∧
        dotProduct x (G.adjMatrix ℝ *ᵥ x) ≤ r3 * dotProduct x x := fun x ↦ by
    set SA : ℝ := ∑ i ∈ Aset, x i
    set SB : ℝ := ∑ i ∈ Bset, x i
    set SC : ℝ := ∑ i ∈ Cset, x i
    set mA : ℝ := SA / ar; set mB : ℝ := SB / br; set mC : ℝ := SC / cr
    let y : Fin 3 → ℝ := ![Real.sqrt ar * mA, Real.sqrt br * mB, Real.sqrt cr * mC]
    let xperp : Fin n → ℝ := fun i ↦
      if i ∈ Aset then x i - mA else if i ∈ Bset then x i - mB else x i - mC
    have hxx_dec : dotProduct x x = dotProduct y y + dotProduct xperp xperp := by
      have hA : ∑ i ∈ Aset, (x i) ^ 2 = ar * mA ^ 2 + ∑ i ∈ Aset, (x i - mA) ^ 2 := by
        have : ∑ i ∈ Aset, (x i - mA) ^ 2 =
            (∑ i ∈ Aset, (x i) ^ 2) - 2 * mA * SA + ar * mA ^ 2 := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          simp only [a, ar, SA]; ring
        have hSA : SA = ar * mA := by simp only [mA]; field_simp [har_pos.ne']
        rw [this, hSA]; ring
      have hB : ∑ i ∈ Bset, (x i) ^ 2 = br * mB ^ 2 + ∑ i ∈ Bset, (x i - mB) ^ 2 := by
        have : ∑ i ∈ Bset, (x i - mB) ^ 2 =
            (∑ i ∈ Bset, (x i) ^ 2) - 2 * mB * SB + br * mB ^ 2 := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          simp only [b, br, SB]; ring
        have hSB : SB = br * mB := by simp only [mB]; field_simp [hbr_pos.ne']
        rw [this, hSB]; ring
      have hC : ∑ i ∈ Cset, (x i) ^ 2 = cr * mC ^ 2 + ∑ i ∈ Cset, (x i - mC) ^ 2 := by
        have : ∑ i ∈ Cset, (x i - mC) ^ 2 =
            (∑ i ∈ Cset, (x i) ^ 2) - 2 * mC * SC + cr * mC ^ 2 := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          simp only [c, cr, SC]; ring
        have hSC : SC = cr * mC := by simp only [mC]; field_simp [hcr_pos.ne']
        rw [this, hSC]; ring
      have hyy : dotProduct y y = ar * mA ^ 2 + br * mB ^ 2 + cr * mC ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_three, y, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, ← sq, mul_pow, Real.sq_sqrt har_pos.le, Real.sq_sqrt hbr_pos.le,
          Real.sq_sqrt hcr_pos.le]
      have hxp : dotProduct xperp xperp =
          (∑ i ∈ Aset, (x i - mA) ^ 2) + (∑ i ∈ Bset, (x i - mB) ^ 2) +
            ∑ i ∈ Cset, (x i - mC) ^ 2 := by
        simp only [dotProduct, ← sq]; rw [hpart_sum]
        have hxpA : ∑ i ∈ Aset, xperp i ^ 2 = ∑ i ∈ Aset, (x i - mA) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by simp [xperp, hi]
        have hxpB : ∑ i ∈ Bset, xperp i ^ 2 = ∑ i ∈ Bset, (x i - mB) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by simp [xperp, hi, Finset.disjoint_right.mp hAB hi]
        have hxpC : ∑ i ∈ Cset, xperp i ^ 2 = ∑ i ∈ Cset, (x i - mC) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [xperp, Finset.disjoint_right.mp hAC hi, Finset.disjoint_right.mp hBC hi]
        rw [hxpA, hxpB, hxpC]
      rw [hyy, hxp]
      simp only [dotProduct, ← sq]
      rw [hpart_sum, hA, hB, hC]; ring
    have hAx_dec : dotProduct x (G.adjMatrix ℝ *ᵥ x) =
        dotProduct y (MW *ᵥ y) - ∑ i ∈ Aset, (x i - mA) ^ 2 := by
      have hrow : ∀ i : Fin n, (G.adjMatrix ℝ *ᵥ x) i =
          if i ∈ Aset then SA + SB - x i else if i ∈ Bset then SA + SC else SB := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, hG]
        by_cases hiA : i ∈ Aset
        · have hiB : i ∉ Bset := Finset.disjoint_left.mp hAB hiA
          have hiC : i ∉ Cset := Finset.disjoint_left.mp hAC hiA
          conv_rhs => simp only [hiA, ite_true]
          have h1 : ∀ j : Fin n, (if i ≠ j ∧ ((i ∈ Aset ∧ j ∈ Aset) ∨ (i ∈ Aset ∧ j ∈ Bset) ∨
              (i ∈ Bset ∧ j ∈ Aset) ∨ (i ∈ Bset ∧ j ∈ Cset) ∨ (i ∈ Cset ∧ j ∈ Bset))
              then (1 : ℝ) else 0) * x j =
              (if j ∈ Aset then x j else 0) + (if j ∈ Bset then x j else 0) -
                if j = i then x i else 0 := fun j ↦ by
            by_cases hji : j = i
            · subst hji; simp [hiA, hiB]
            · by_cases hjA : j ∈ Aset
              · simp [Ne.symm hji, hiA, hjA, Finset.disjoint_left.mp hAB hjA, hji]
              · by_cases hjB : j ∈ Bset
                · simp [Ne.symm hji, hiA, hjA, hjB, hji]
                · simp [hiA, hiB, hiC, hjA, hjB, hji]
          simp_rw [h1]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
            Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.sum_ite_eq']
          simp [SA, SB]
        · by_cases hiB : i ∈ Bset
          · have hiC : i ∉ Cset := Finset.disjoint_left.mp hBC hiB
            conv_rhs => simp only [hiA, hiB, ite_true, ite_false]
            have h1 : ∀ j : Fin n, (if i ≠ j ∧ ((i ∈ Aset ∧ j ∈ Aset) ∨ (i ∈ Aset ∧ j ∈ Bset) ∨
                (i ∈ Bset ∧ j ∈ Aset) ∨ (i ∈ Bset ∧ j ∈ Cset) ∨ (i ∈ Cset ∧ j ∈ Bset))
                then (1 : ℝ) else 0) * x j =
                (if j ∈ Aset then x j else 0) + (if j ∈ Cset then x j else 0) := fun j ↦ by
              by_cases hjA : j ∈ Aset
              · have hij : i ≠ j := fun h ↦ hiA (h ▸ hjA)
                simp [hij, hiB, hjA, Finset.disjoint_left.mp hAC hjA]
              · by_cases hjC : j ∈ Cset
                · have hij : i ≠ j := fun h ↦ hiC (h ▸ hjC)
                  simp [hij, hiB, hjA, hjC]
                · simp [hiA, hiB, hiC, hjA, hjC]
            simp_rw [h1]
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
              Finset.univ_inter, Finset.univ_inter]
          · have hiC : i ∈ Cset := by
              rcases hcov i with h | h | h
              · exact absurd h hiA
              · exact absurd h hiB
              · exact h
            conv_rhs => simp only [hiA, hiB, ite_false]
            have h1 : ∀ j : Fin n, (if i ≠ j ∧ ((i ∈ Aset ∧ j ∈ Aset) ∨ (i ∈ Aset ∧ j ∈ Bset) ∨
                (i ∈ Bset ∧ j ∈ Aset) ∨ (i ∈ Bset ∧ j ∈ Cset) ∨ (i ∈ Cset ∧ j ∈ Bset))
                then (1 : ℝ) else 0) * x j = if j ∈ Bset then x j else 0 := fun j ↦ by
              by_cases hjB : j ∈ Bset
              · have hij : i ≠ j := fun h ↦ hiB (h ▸ hjB)
                simp [hij, hiC, hjB]
              · simp [hiA, hiB, hiC, hjB]
            simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
            rfl
      have hlhs : dotProduct x (G.adjMatrix ℝ *ᵥ x) =
          SA ^ 2 + 2 * SA * SB + 2 * SB * SC - ∑ i ∈ Aset, (x i) ^ 2 := by
        simp only [dotProduct, hrow]
        rw [hpart_sum]
        have h1 : ∑ i ∈ Aset, x i * (if i ∈ Aset then SA + SB - x i
            else if i ∈ Bset then SA + SC else SB) = SA * (SA + SB) - ∑ i ∈ Aset, (x i) ^ 2 := by
          calc ∑ i ∈ Aset, x i * (if i ∈ Aset then SA + SB - x i
                else if i ∈ Bset then SA + SC else SB)
              = ∑ i ∈ Aset, (x i * (SA + SB) - (x i) ^ 2) := Finset.sum_congr rfl fun i hi ↦ by
                  simp only [hi, ite_true]; ring
            _ = SA * (SA + SB) - ∑ i ∈ Aset, (x i) ^ 2 := by
                  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        have h2 : ∑ i ∈ Bset, x i * (if i ∈ Aset then SA + SB - x i
            else if i ∈ Bset then SA + SC else SB) = SB * (SA + SC) := by
          calc ∑ i ∈ Bset, x i * (if i ∈ Aset then SA + SB - x i
                else if i ∈ Bset then SA + SC else SB)
              = ∑ i ∈ Bset, x i * (SA + SC) := Finset.sum_congr rfl fun i hi ↦ by
                  simp only [Finset.disjoint_right.mp hAB hi, hi, ite_true, ite_false]
            _ = SB * (SA + SC) := by rw [← Finset.sum_mul]
        have h3 : ∑ i ∈ Cset, x i * (if i ∈ Aset then SA + SB - x i
            else if i ∈ Bset then SA + SC else SB) = SC * SB := by
          calc ∑ i ∈ Cset, x i * (if i ∈ Aset then SA + SB - x i
                else if i ∈ Bset then SA + SC else SB)
              = ∑ i ∈ Cset, x i * SB := Finset.sum_congr rfl fun i hi ↦ by
                  simp only [Finset.disjoint_right.mp hAC hi, Finset.disjoint_right.mp hBC hi,
                    ite_false]
            _ = SC * SB := by rw [← Finset.sum_mul]
        rw [h1, h2, h3]; ring
      have hrhs : dotProduct y (MW *ᵥ y) = (ar - 1) * ar * mA ^ 2 + 2 * ar * br * mA * mB +
          2 * br * cr * mB * mC := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, y, MW, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 : Real.sqrt ar * Real.sqrt ar = ar := by rw [← sq, Real.sq_sqrt har_pos.le]
        have h2 : Real.sqrt ar * Real.sqrt br = sab := (Real.sqrt_mul har_pos.le br).symm
        have h3 : Real.sqrt br * Real.sqrt cr = sbc := (Real.sqrt_mul hbr_pos.le cr).symm
        have h4 : sab * (Real.sqrt ar * Real.sqrt br) = ar * br := by rw [h2, ← sq, hsab_sq]
        have h5 : sbc * (Real.sqrt br * Real.sqrt cr) = br * cr := by rw [h3, ← sq, hsbc_sq]
        linear_combination ((ar - 1) * mA ^ 2) * h1 + (2 * mA * mB) * h4 + (2 * mB * mC) * h5
      have hA : ∑ i ∈ Aset, (x i) ^ 2 = ar * mA ^ 2 + ∑ i ∈ Aset, (x i - mA) ^ 2 := by
        have : ∑ i ∈ Aset, (x i - mA) ^ 2 =
            (∑ i ∈ Aset, (x i) ^ 2) - 2 * mA * SA + ar * mA ^ 2 := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          simp only [a, ar, SA]; ring
        have hSA : SA = ar * mA := by simp only [mA]; field_simp [har_pos.ne']
        rw [this, hSA]; ring
      have hSA : SA = ar * mA := by simp only [mA]; field_simp [har_pos.ne']
      have hSB : SB = br * mB := by simp only [mB]; field_simp [hbr_pos.ne']
      have hSC : SC = cr * mC := by simp only [mC]; field_simp [hcr_pos.ne']
      rw [hlhs, hrhs, hA, hSA, hSB, hSC]; ring
    have hxpA_nn : 0 ≤ ∑ i ∈ Aset, (x i - mA) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hxpA_le : ∑ i ∈ Aset, (x i - mA) ^ 2 ≤ dotProduct xperp xperp := by
      simp only [dotProduct, ← sq]
      rw [hpart_sum]
      have hA : ∑ i ∈ Aset, (xperp i) ^ 2 = ∑ i ∈ Aset, (x i - mA) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by simp [xperp, hi]
      have hB : 0 ≤ ∑ i ∈ Bset, (xperp i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hC : 0 ≤ ∑ i ∈ Cset, (xperp i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith only [hA, hB, hC]
    have hxp_nn : 0 ≤ dotProduct xperp xperp := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    obtain ⟨hMW_lo, hMW_hi⟩ := hMW_ray y
    rw [hxx_dec, hAx_dec]
    exact ⟨by nlinarith only [hMW_lo, hxpA_le, hr1_lt_neg1, hxp_nn],
      by nlinarith only [hMW_hi, hxpA_nn, hr3_pos, hxp_nn]⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hG_symm := G.isSymm_adjMatrix (α := ℝ)
  have hG_sp_le : G.graphSpread ≤ r3 - r1 := by
    obtain ⟨x1, hx1, hAx1⟩ := hG_symm.exists_unit_eigenvector_maxEigenvalue
    obtain ⟨xn, hxn, hAxn⟩ := hG_symm.exists_unit_eigenvector_minEigenvalue
    have hhi := (hG_ray x1).right
    have hlo := (hG_ray xn).left
    rw [hAx1, dotProduct_smul, hx1, smul_eq_mul, mul_one, mul_one] at hhi
    rw [hAxn, dotProduct_smul, hxn, smul_eq_mul, mul_one, mul_one] at hlo
    rw [SimpleGraph.graphSpread_def, hG_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
    linarith only [hhi, hlo]
  have hvieta : (r3 - r1) ^ 2 =
      (ar - 1) ^ 2 + 2 * (ar - 1) * r2 - 3 * r2 ^ 2 + 4 * br * (ar + cr) := by
    have h1 : (r3 - r1) ^ 2 = (r3 + r1) ^ 2 - 4 * (r3 * r1) := by ring
    have h2 : r3 + r1 = ar - 1 - r2 := by linarith only [htr1]
    have h3 : r3 * r1 = -(br * (ar + cr)) - r2 * (r3 + r1) := by linarith only [he2]
    rw [h1, h3, h2]; ring
  obtain ⟨H, hDecH, hH_ge⟩ := splitGraph_graphSpread_ge (n := n) (k := a + c) (by omega) (by omega)
  have hH_le : @SimpleGraph.graphSpread _ _ _ H hDecH ≤ G.graphSpread := @hmax H hDecH
  have hcast : ((a + c : ℕ) : ℝ) = ar + cr ∧ ((n - (a + c) : ℕ) : ℝ) = br := by
    refine ⟨by simp [ar, cr], ?_⟩
    have : n - (a + c) = b := by omega
    simp [this, br]
  rw [hcast.left, hcast.right] at hH_ge
  have hstrict : (r3 - r1) ^ 2 < (ar + cr - 1) ^ 2 + 4 * (ar + cr) * br := by
    rw [hvieta]
    have hdiff : ((ar + cr - 1) ^ 2 + 4 * (ar + cr) * br) -
        ((ar - 1) ^ 2 + 2 * (ar - 1) * r2 - 3 * r2 ^ 2 + 4 * br * (ar + cr)) =
        cr ^ 2 + 2 * (ar - 1) * (cr - r2) + 3 * r2 ^ 2 := by ring
    nlinarith only [hdiff, har_ge2, hcr_ge1, hr2_lt_c, hr2_pos]
  have hr31_pos : 0 < r3 - r1 := by linarith only [hr3_pos, hr1_neg]
  have hlt_sqrt : r3 - r1 < Real.sqrt ((ar + cr - 1) ^ 2 + 4 * (ar + cr) * br) := by
    rw [Real.lt_sqrt hr31_pos.le]; exact hstrict
  linarith only [hG_sp_le, hlt_sqrt, hH_ge, hH_le]


end PaperLib
