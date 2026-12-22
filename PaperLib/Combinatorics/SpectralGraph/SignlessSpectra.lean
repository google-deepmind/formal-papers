/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.StarCover
public import PaperLib.Combinatorics.SpectralGraph.SignlessInterlacing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Canonical Signless Laplacian Spectra, Interval Counts, and Matching Bounds

Closed-form real signless Laplacian characteristic polynomials, ordered eigenvalue formulas, and
interval multiplicities `SimpleGraph.signlessLapEigenvalueCount` for cycle graphs `cycleGraph n`,
path graphs `pathGraph n`, star graphs `starGraph (0 : Fin (s + 1))`, complete bipartite graphs
`completeBipartiteGraph (Fin 2) (Fin t)`, and single-edge-deleted complete graphs
`(⊤ : SimpleGraph V).deleteEdges {s(u, v)}`, together with the spanning-star-cover bounds
$m_G([0, 1)) \le \gamma(G) \le \nu(G)$ for isolate-free graphs, under standard Lean axioms.

## Main declarations

- **Cycle graphs (`3 ≤ n`)**: `SimpleGraph.signlessLapMatrix_cycleGraph`,
  `SimpleGraph.charpoly_signlessLapMatrix_cycleGraph`,
  `SimpleGraph.roots_charpoly_signlessLapMatrix_cycleGraph`,
  `SimpleGraph.isRoot_charpoly_signlessLapMatrix_cycleGraph_iff`,
  `SimpleGraph.range_signlessLapEigenvalues_cycleGraph`,
  `SimpleGraph.signlessLapEigenvalueCount_cycleGraph_Ico_zero_one`,
  `SimpleGraph.signlessLapEigenvalueCount_cycleGraph_five_Ico_zero_one`,
  `SimpleGraph.signlessLapEigenvalueCount_cycleGraph_Ico_zero_one_add_one_le_maxMatchingSize`.
- **Path graphs**: `SimpleGraph.charpoly_signlessLapMatrix_pathGraph`,
  `SimpleGraph.roots_charpoly_signlessLapMatrix_pathGraph`,
  `SimpleGraph.signlessLapEigenvalues_pathGraph`,
  `SimpleGraph.signlessLapEigenvalues_pathGraph_lt_four`,
  `SimpleGraph.signlessLapSpectralRadius_pathGraph_lt_four`,
  `SimpleGraph.signlessLapEigenvalueCount_pathGraph_Ico_zero_one`,
  `SimpleGraph.signlessLapEigenvalueCount_pathGraph_six_Ico_zero_one`,
  `SimpleGraph.signlessLapEigenvalueCount_pathGraph_Ioi_two`,
  `SimpleGraph.signlessLapEigenvalueCount_pathGraph_Ico_zero_two`.
- **Stars, domination/matching bounds, $K_{2, t}$, and $K_V - e$**:
  `SimpleGraph.roots_charpoly_signlessLapMatrix_starGraph`,
  `SimpleGraph.signlessLapEigenvalueCount_starGraph_Ico_zero_one`,
  `SimpleGraph.HasNoIsolatedVertices.signlessLapEigenvalueCount_Ico_zero_one_le_dominationNumber`,
  `SimpleGraph.HasNoIsolatedVertices.signlessLapEigenvalueCount_Ico_zero_one_le_maxMatchingSize`,
  `SimpleGraph.roots_charpoly_signlessLapMatrix_completeBipartiteGraph_fin_two`,
  `SimpleGraph.signlessLapEigenvalueCount_completeBipartiteGraph_fin_two_Ico_zero_one`,
  `SimpleGraph.signlessLapEigenvalues_top_deleteEdges_singleton_zero`,
  `SimpleGraph.signlessLapEigenvalues_top_deleteEdges_singleton_eq`,
  `SimpleGraph.signlessLapEigenvalues_top_deleteEdges_singleton_last`,
  `SimpleGraph.signlessLapEigenvalues_top_deleteEdges_singleton_last_lt`,
  `SimpleGraph.signlessLapEigenvalueCount_top_deleteEdges_singleton_Ico_zero_card_sub_two`.

## References

* Leyou Xu, Bo Zhou, *Distribution of signless Laplacian eigenvalues and graph invariants*,
  arXiv:2312.04797 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial Finset

namespace SimpleGraph

/-! ### Shared Polynomial, Multiset, Trigonometric, and Two-Block Equitable Helpers -/

private lemma multiset_ofFn_eq_map_univ {m : ℕ} (f : Fin m → ℝ) :
    ((List.ofFn f : List ℝ) : Multiset ℝ) = Multiset.map f Finset.univ.val := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe, Fin.univ_def]

private lemma signlessLapEigenvalues_eq_of_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : Fin (Fintype.card V) → ℝ} (hμ : Antitone μ)
    (hroots : (G.signlessLapMatrix ℝ).charpoly.roots = Multiset.map μ Finset.univ.val) :
    G.signlessLapEigenvalues = μ := by
  have hperm : List.Perm (List.ofFn G.signlessLapEigenvalues) (List.ofFn μ) :=
    Multiset.coe_eq_coe.mp <| by
      rw [multiset_ofFn_eq_map_univ, multiset_ofFn_eq_map_univ,
        ← G.roots_charpoly_signlessLapMatrix, hroots]
  have hpG : List.Pairwise (· ≥ ·) (List.ofFn G.signlessLapEigenvalues) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ G.signlessLapEigenvalues_antitone hij.le
  have hpμ : List.Pairwise (· ≥ ·) (List.ofFn μ) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ hμ hij.le
  exact List.ofFn_injective <|
    hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) hpG hpμ

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma cos_lt_cos_on_Icc_zero_pi {x y : ℝ}
    (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) (hy0 : 0 ≤ y) (hypi : y ≤ Real.pi) :
    Real.cos x < Real.cos y ↔ y < x :=
  Real.strictAntiOn_cos.lt_iff_gt ⟨hx0, hxpi⟩ ⟨hy0, hypi⟩

private lemma angle_nat_div_le_pi {x n : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    (x : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx' : (x : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hx
  exact (div_le_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])

private lemma cos_nat_div_lt_neg_half_iff {x n : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    Real.cos ((x : ℝ) * Real.pi / (n : ℝ)) < -(1 / 2 : ℝ) ↔ 2 * n < 3 * x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← cos_two_pi_div_three, cos_lt_cos_on_Icc_zero_pi (by positivity)
    (angle_nat_div_le_pi hn hx) (by positivity) (by linarith [Real.pi_pos]),
    div_lt_div_iff₀ (by norm_num) hn_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (show 2 * (n : ℝ) < 3 * (x : ℝ) by nlinarith [Real.pi_pos])
  · have h' : 2 * (n : ℝ) < 3 * (x : ℝ) := by exact_mod_cast h
    nlinarith [Real.pi_pos]

private lemma cos_nat_div_lt_zero_iff {x n : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    Real.cos ((x : ℝ) * Real.pi / (n : ℝ)) < 0 ↔ n < 2 * x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Real.cos_pi_div_two, cos_lt_cos_on_Icc_zero_pi (by positivity)
    (angle_nat_div_le_pi hn hx) (by positivity) (by linarith [Real.pi_pos]),
    div_lt_div_iff₀ (by norm_num) hn_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (show (n : ℝ) < 2 * (x : ℝ) by nlinarith [Real.pi_pos])
  · have h' : (n : ℝ) < 2 * (x : ℝ) := by exact_mod_cast h
    nlinarith [Real.pi_pos]

private lemma cos_nat_div_pos_iff {x n : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    0 < Real.cos ((x : ℝ) * Real.pi / (n : ℝ)) ↔ 2 * x < n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Real.cos_pi_div_two, cos_lt_cos_on_Icc_zero_pi (by positivity)
    (by linarith [Real.pi_pos]) (by positivity) (angle_nat_div_le_pi hn hx),
    div_lt_div_iff₀ hn_pos (by norm_num)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (show 2 * (x : ℝ) < (n : ℝ) by nlinarith [Real.pi_pos])
  · have h' : 2 * (x : ℝ) < (n : ℝ) := by exact_mod_cast h
    nlinarith [Real.pi_pos]

private lemma card_fin_filter_Ico {n a b : ℕ} (hb : b ≤ n) :
    #{j : Fin n | a ≤ j.val ∧ j.val < b} = b - a := by
  have hbij : #{j : Fin n | a ≤ j.val ∧ j.val < b} = (Finset.Ico a b).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hj ⊢
      exact hj
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, lt_of_lt_of_le hk.2 hb⟩, by simp [hk.1, hk.2], rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma roots_charpoly_fin_two_of_trace_det (Q : Matrix (Fin 2) (Fin 2) ℝ) {r₁ r₂ : ℝ}
    (htr : r₁ + r₂ = Q 0 0 + Q 1 1) (hdet : r₁ * r₂ = Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) :
    Q.charpoly.roots = {r₁, r₂} := by
  have hchar :
      Q.charpoly = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, ↓reduceIte, h01, h10, zero_sub, neg_mul_neg]
    have h1 :
        Polynomial.C (Q 0 0) + Polynomial.C (Q 1 1) = Polynomial.C r₁ + Polynomial.C r₂ := by
      simp only [← map_add, htr]
    have h2 : Polynomial.C (Q 0 0) * Polynomial.C (Q 1 1) -
        Polynomial.C (Q 0 1) * Polynomial.C (Q 1 0) = Polynomial.C r₁ * Polynomial.C r₂ := by
      simp only [← map_mul, ← map_sub, hdet]
    linear_combination -Polynomial.X * h1 + h2
  rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁)
    (Polynomial.X_sub_C_ne_zero r₂)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private def twoBlockEquitableMatrix (p₀ p₁ : ℕ) (d₀ c₀ d₁ c₁ b₀₁ b₁₀ : ℝ) :
    Matrix (Fin p₀ ⊕ Fin p₁) (Fin p₀ ⊕ Fin p₁) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | .inl i, .inl j => if i = j then d₀ else c₀
    | .inl _, .inr _ => b₀₁
    | .inr _, .inl _ => b₁₀
    | .inr i, .inr j => if i = j then d₁ else c₁

private def twoBlockQuotient (p₀ p₁ : ℕ) (d₀ c₀ d₁ c₁ b₀₁ b₁₀ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![d₀ + ((p₀ - 1 : ℕ) : ℝ) * c₀, (p₁ : ℝ) * b₀₁;
     (p₀ : ℝ) * b₁₀, d₁ + ((p₁ - 1 : ℕ) : ℝ) * c₁]

private def twoBlockBasisFun {p₀ p₁ : ℕ} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) :
    (Fin 2 ⊕ (Fin (p₀ - 1) ⊕ Fin (p₁ - 1))) → ((Fin p₀ ⊕ Fin p₁) → ℝ)
  | .inl 0 => Sum.elim 1 0
  | .inl 1 => Sum.elim 0 1
  | .inr (.inl a) => Pi.single (.inl ⟨0, hp₀⟩) 1 - Pi.single (.inl ⟨a.val + 1, by omega⟩) 1
  | .inr (.inr b) => Pi.single (.inr ⟨0, hp₁⟩) 1 - Pi.single (.inr ⟨b.val + 1, by omega⟩) 1

private lemma block_coord_eq_zero {p : ℕ} (hp : 1 ≤ p) (c₀ : ℝ) (g : Fin (p - 1) → ℝ)
    (hsucc : ∀ a : Fin (p - 1), c₀ - g a = 0)
    (hzero : c₀ + ∑ a : Fin (p - 1), g a = 0) : c₀ = 0 ∧ ∀ a, g a = 0 := by
  have hga : ∀ a, g a = c₀ := fun a ↦ by linarith [hsucc a]
  simp only [hga, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hzero
  have hp_cast : (1 : ℝ) + ((p - 1 : ℕ) : ℝ) = (p : ℝ) := by
    rw [Nat.cast_sub hp, Nat.cast_one]; ring
  have hmul : (p : ℝ) * c₀ = 0 := by linear_combination hzero - c₀ * hp_cast
  have hc0 : c₀ = 0 := (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  exact ⟨hc0, fun a ↦ (hga a).trans hc0⟩

private lemma linearIndependent_twoBlockBasisFun {p₀ p₁ : ℕ} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) :
    LinearIndependent ℝ (twoBlockBasisFun hp₀ hp₁) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have heval := fun u : Fin p₀ ⊕ Fin p₁ ↦ congrFun hg u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two] at heval
  obtain ⟨hg0, hga⟩ : g (.inl 0) = 0 ∧ ∀ a, g (.inr (.inl a)) = 0 := by
    refine block_coord_eq_zero hp₀ (g (.inl 0)) (fun a ↦ g (.inr (.inl a))) (fun a ↦ ?_) ?_
    · have h := heval (.inl ⟨a.val + 1, by omega⟩)
      have hs1 : ∑ a' : Fin (p₀ - 1), g (.inr (.inl a')) *
          twoBlockBasisFun hp₀ hp₁ (.inr (.inl a')) (.inl ⟨a.val + 1, by omega⟩) =
            -g (.inr (.inl a)) := by
        rw [Finset.sum_eq_single a]
        · simp [twoBlockBasisFun, Fin.ext_iff]
        · intro a' _ ha'; simp [twoBlockBasisFun, Fin.ext_iff, Fin.val_ne_of_ne ha'.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hs2 : ∑ b' : Fin (p₁ - 1), g (.inr (.inr b')) *
          twoBlockBasisFun hp₀ hp₁ (.inr (.inr b')) (.inl ⟨a.val + 1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [twoBlockBasisFun]
      rw [hs1, hs2] at h
      simp only [twoBlockBasisFun, Fin.isValue, Sum.elim_inl, Pi.one_apply, mul_one,
        Pi.zero_apply, mul_zero, add_zero] at h
      linarith
    · have h := heval (.inl ⟨0, hp₀⟩)
      have hs1 : ∑ a' : Fin (p₀ - 1), g (.inr (.inl a')) *
          twoBlockBasisFun hp₀ hp₁ (.inr (.inl a')) (.inl ⟨0, hp₀⟩) =
            ∑ a' : Fin (p₀ - 1), g (.inr (.inl a')) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [twoBlockBasisFun, Fin.ext_iff]
      have hs2 : ∑ b' : Fin (p₁ - 1), g (.inr (.inr b')) *
          twoBlockBasisFun hp₀ hp₁ (.inr (.inr b')) (.inl ⟨0, hp₀⟩) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [twoBlockBasisFun]
      rw [hs1, hs2] at h
      simp only [twoBlockBasisFun, Fin.isValue, Sum.elim_inl, Pi.one_apply, mul_one,
        Pi.zero_apply, mul_zero, add_zero] at h
      linarith
  obtain ⟨hg1, hgb⟩ : g (.inl 1) = 0 ∧ ∀ b, g (.inr (.inr b)) = 0 := by
    refine block_coord_eq_zero hp₁ (g (.inl 1)) (fun b ↦ g (.inr (.inr b))) (fun b ↦ ?_) ?_
    · have h := heval (.inr ⟨b.val + 1, by omega⟩)
      have hs1 : ∑ a' : Fin (p₀ - 1), g (.inr (.inl a')) *
          twoBlockBasisFun hp₀ hp₁ (.inr (.inl a')) (.inr ⟨b.val + 1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [twoBlockBasisFun]
      have hs2 : ∑ b' : Fin (p₁ - 1), g (.inr (.inr b')) *
          twoBlockBasisFun hp₀ hp₁ (.inr (.inr b')) (.inr ⟨b.val + 1, by omega⟩) =
            -g (.inr (.inr b)) := by
        rw [Finset.sum_eq_single b]
        · simp [twoBlockBasisFun, Fin.ext_iff]
        · intro b' _ hb'; simp [twoBlockBasisFun, Fin.ext_iff, Fin.val_ne_of_ne hb'.symm]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hs1, hs2] at h
      simp only [twoBlockBasisFun, Fin.isValue, Sum.elim_inr, Pi.one_apply, mul_one,
        Pi.zero_apply, mul_zero, zero_add] at h
      linarith
    · have h := heval (.inr ⟨0, hp₁⟩)
      have hs1 : ∑ a' : Fin (p₀ - 1), g (.inr (.inl a')) *
          twoBlockBasisFun hp₀ hp₁ (.inr (.inl a')) (.inr ⟨0, hp₁⟩) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [twoBlockBasisFun]
      have hs2 : ∑ b' : Fin (p₁ - 1), g (.inr (.inr b')) *
          twoBlockBasisFun hp₀ hp₁ (.inr (.inr b')) (.inr ⟨0, hp₁⟩) =
            ∑ b' : Fin (p₁ - 1), g (.inr (.inr b')) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [twoBlockBasisFun, Fin.ext_iff]
      rw [hs1, hs2] at h
      simp only [twoBlockBasisFun, Fin.isValue, Sum.elim_inr, Pi.one_apply, mul_one,
        Pi.zero_apply, mul_zero, zero_add] at h
      linarith
  rintro (i | (a | b))
  · fin_cases i <;> assumption
  · exact hga a
  · exact hgb b

private lemma mulVec_twoBlockBasisFun {p₀ p₁ : ℕ} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (d₀ c₀ d₁ c₁ b₀₁ b₁₀ : ℝ) :
    (twoBlockEquitableMatrix p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀ *ᵥ twoBlockBasisFun hp₀ hp₁ (.inl 0) =
      twoBlockQuotient p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀ 0 0 • twoBlockBasisFun hp₀ hp₁ (.inl 0) +
        twoBlockQuotient p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀ 1 0 • twoBlockBasisFun hp₀ hp₁ (.inl 1)) ∧
    (twoBlockEquitableMatrix p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀ *ᵥ twoBlockBasisFun hp₀ hp₁ (.inl 1) =
      twoBlockQuotient p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀ 0 1 • twoBlockBasisFun hp₀ hp₁ (.inl 0) +
        twoBlockQuotient p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀ 1 1 • twoBlockBasisFun hp₀ hp₁ (.inl 1)) ∧
    (∀ a : Fin (p₀ - 1),
      twoBlockEquitableMatrix p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀ *ᵥ
        twoBlockBasisFun hp₀ hp₁ (.inr (.inl a)) =
          (d₀ - c₀) • twoBlockBasisFun hp₀ hp₁ (.inr (.inl a))) ∧
    (∀ b : Fin (p₁ - 1),
      twoBlockEquitableMatrix p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀ *ᵥ
        twoBlockBasisFun hp₀ hp₁ (.inr (.inr b)) =
          (d₁ - c₁) • twoBlockBasisFun hp₀ hp₁ (.inr (.inr b))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext (i | j)
    · simp only [twoBlockEquitableMatrix, twoBlockQuotient, twoBlockBasisFun, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.one_apply, Pi.zero_apply, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        Finset.sum_congr rfl fun x hx ↦ show (if i = x then d₀ else c₀) = c₀ by
          simp [(Finset.mem_erase.mp hx).1.symm]]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i), add_comm]
    · simp [twoBlockEquitableMatrix, twoBlockQuotient, twoBlockBasisFun,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · ext (i | j)
    · simp [twoBlockEquitableMatrix, twoBlockQuotient, twoBlockBasisFun,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp only [twoBlockEquitableMatrix, twoBlockQuotient, twoBlockBasisFun, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.one_apply, Pi.zero_apply, mul_one, mul_zero, Finset.sum_const_zero, zero_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        Finset.sum_congr rfl fun x hx ↦ show (if j = x then d₁ else c₁) = c₁ by
          simp [(Finset.mem_erase.mp hx).1.symm]]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j), add_comm]
  · intro a; simp only [twoBlockBasisFun, Matrix.mulVec_sub, Matrix.mulVec_single_one]
    ext (i | j)
    · by_cases hi0 : i = ⟨0, hp₀⟩
      · subst hi0; simp [twoBlockEquitableMatrix, Function.swap, Fin.ext_iff]
      · by_cases hia : i = ⟨a.val + 1, by omega⟩
        · subst hia; simp [twoBlockEquitableMatrix, Function.swap, Fin.ext_iff]
        · simp [twoBlockEquitableMatrix, Function.swap, hi0, hia]
    · simp [twoBlockEquitableMatrix, Function.swap]
  · intro b; simp only [twoBlockBasisFun, Matrix.mulVec_sub, Matrix.mulVec_single_one]
    ext (i | j)
    · simp [twoBlockEquitableMatrix, Function.swap]
    · by_cases hj0 : j = ⟨0, hp₁⟩
      · subst hj0; simp [twoBlockEquitableMatrix, Function.swap, Fin.ext_iff]
      · by_cases hjb : j = ⟨b.val + 1, by omega⟩
        · subst hjb; simp [twoBlockEquitableMatrix, Function.swap, Fin.ext_iff]
        · simp [twoBlockEquitableMatrix, Function.swap, hj0, hjb]

private lemma roots_charpoly_twoBlockEquitable {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {p₀ p₁ : ℕ} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (d₀ c₀ d₁ c₁ b₀₁ b₁₀ : ℝ) (e : V ≃ Fin p₀ ⊕ Fin p₁)
    (hentry : ∀ u v : V,
      A u v = twoBlockEquitableMatrix p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀ (e u) (e v)) :
    A.charpoly.roots =
      (twoBlockQuotient p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀).charpoly.roots +
        Multiset.replicate (p₀ - 1) (d₀ - c₀) + Multiset.replicate (p₁ - 1) (d₁ - c₁) := by
  set M := twoBlockEquitableMatrix p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀
  set Q := twoBlockQuotient p₀ p₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀
  have hre : Matrix.reindex e e A = M := by ext x y; simp [Matrix.reindex_apply, hentry, M]
  have hA_char : A.charpoly = M.charpoly := by rw [← hre, Matrix.charpoly_reindex]
  have hli := linearIndependent_twoBlockBasisFun hp₀ hp₁
  have hcard : Fintype.card (Fin 2 ⊕ (Fin (p₀ - 1) ⊕ Fin (p₁ - 1))) =
      Module.finrank ℝ ((Fin p₀ ⊕ Fin p₁) → ℝ) := by simp; omega
  let B : Module.Basis (Fin 2 ⊕ (Fin (p₀ - 1) ⊕ Fin (p₁ - 1))) ℝ ((Fin p₀ ⊕ Fin p₁) → ℝ) :=
    Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge
  have hB : ∀ k, B k = twoBlockBasisFun hp₀ hp₁ k := fun k ↦ by simp [B]
  obtain ⟨hm0, hm1, hma, hmb⟩ := mulVec_twoBlockBasisFun hp₀ hp₁ d₀ c₀ d₁ c₁ b₀₁ b₁₀
  let D : Matrix (Fin (p₀ - 1) ⊕ Fin (p₁ - 1)) (Fin (p₀ - 1) ⊕ Fin (p₁ - 1)) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ d₀ - c₀) (fun _ ↦ d₁ - c₁))
  have hmat : LinearMap.toMatrix B B M.mulVecLin = Matrix.fromBlocks Q 0 0 D := by
    ext i j; rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hB j]
    rcases j with j₀ | (a | b)
    · rcases Fin.exists_fin_two.mp ⟨j₀, rfl⟩ with rfl | rfl
      · rw [hm0, ← hB (.inl 0), ← hB (.inl 1), map_add, map_smul, map_smul,
          Module.Basis.repr_self, Module.Basis.repr_self]
        rcases i with i₀ | i₁
        · rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl <;> simp [Q]
        · simp
      · rw [hm1, ← hB (.inl 0), ← hB (.inl 1), map_add, map_smul, map_smul,
          Module.Basis.repr_self, Module.Basis.repr_self]
        rcases i with i₀ | i₁
        · rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl <;> simp [Q]
        · simp
    · rw [hma a, ← hB (.inr (.inl a)), map_smul, Module.Basis.repr_self]
      rcases i with i₀ | (a' | b')
      · simp
      · by_cases ha : a = a' <;> simp [D, ha, eq_comm]
      · simp [D]
    · rw [hmb b, ← hB (.inr (.inr b)), map_smul, Module.Basis.repr_self]
      rcases i with i₀ | (a' | b')
      · simp
      · simp [D]
      · by_cases hb : b = b' <;> simp [D, hb, eq_comm]
  have hM_char : M.charpoly = Q.charpoly * D.charpoly := by
    rw [← Matrix.charpoly_mulVecLin M, ← LinearMap.charpoly_toMatrix M.mulVecLin B, hmat,
      Matrix.charpoly_fromBlocks_zero₁₂]
  have hD_char : D.charpoly = (Polynomial.X - Polynomial.C (d₀ - c₀)) ^ (p₀ - 1) *
      (Polynomial.X - Polynomial.C (d₁ - c₁)) ^ (p₁ - 1) := by
    rw [Matrix.charpoly_diagonal, Fintype.prod_sum_type]; simp [Finset.prod_const]
  have hp0 : (Polynomial.X - Polynomial.C (d₀ - c₀)) ^ (p₀ - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hp1 : (Polynomial.X - Polynomial.C (d₁ - c₁)) ^ (p₁ - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [hA_char, hM_char, hD_char,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic Q).ne_zero (mul_ne_zero hp0 hp1)),
    Polynomial.roots_mul (mul_ne_zero hp0 hp1), Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton, add_assoc]

/-! ### 1. Cycle Graphs `cycleGraph n` (`3 ≤ n`) -/

section CycleGraph

/-- For `3 ≤ n`, the real signless Laplacian matrix of `cycleGraph n` is `2 • 1 + adjMatrix`. -/
theorem signlessLapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).signlessLapMatrix ℝ =
      (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (cycleGraph n).adjMatrix ℝ := by
  rw [signlessLapMatrix_def]; congr 1; ext u v
  by_cases huv : u = v
  · subst huv; simp [degMatrix, (isRegularOfDegree_cycleGraph hn u)]
  · simp [degMatrix, Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]

private lemma cos_cycleFourierFreq_eq {n : ℕ} (k : Fin n) :
    Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) =
      Real.cos (2 * (k.val : ℝ) * Real.pi / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  rw [cycleFourierFreq_apply]; split_ifs with hk
  · congr 1; ring
  · rw [Nat.cast_sub k.isLt.le,
      show 2 * Real.pi * ((n : ℝ) - (k.val : ℝ)) / (n : ℝ) =
        2 * Real.pi - 2 * (k.val : ℝ) * Real.pi / (n : ℝ) by field_simp [hn_ne],
      Real.cos_two_pi_sub]

private lemma signlessLapMatrix_cycleGraph_mulVec_fourierBasis {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ((cycleGraph n).signlessLapMatrix ℝ) *ᵥ ⇑(cycleFourierBasis n j) =
      (2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ))) • ⇑(cycleFourierBasis n j) := by
  have hadj : (cycleGraph n).adjMatrix ℝ *ᵥ ⇑(cycleFourierBasis n j) =
      (2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ))) • ⇑(cycleFourierBasis n j) := by
    rw [cycleFourierBasis_apply]
    change (cycleGraph n).adjMatrix ℝ *ᵥ (_ • ⇑(cycleFourierVec n j)) =
      _ • (_ • ⇑(cycleFourierVec n j))
    rw [Matrix.mulVec_smul, adjMatrix_mulVec_cycleFourierVec hn j, cos_cycleFourierFreq_eq,
      smul_comm]
  rw [signlessLapMatrix_cycleGraph hn, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hadj, ← add_smul]

/-- Exact characteristic polynomial of `(cycleGraph n).signlessLapMatrix ℝ` (`3 ≤ n`). -/
theorem charpoly_signlessLapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).signlessLapMatrix ℝ).charpoly =
      ∏ j : Fin n, (Polynomial.X -
        Polynomial.C (2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ)))) := by
  let μ : Fin n → ℝ := fun j ↦ 2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ))
  let B : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    (cycleFourierBasis n).toBasis.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
  have hB : ∀ j : Fin n, B j = ⇑(cycleFourierBasis n j) := fun j ↦ by simp [B]
  let M := (cycleGraph n).signlessLapMatrix ℝ
  have hmat : LinearMap.toMatrix B B M.mulVecLin = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hB j,
      signlessLapMatrix_cycleGraph_mulVec_fourierBasis hn j, ← hB j, map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, μ]
  rw [← Matrix.charpoly_mulVecLin M, ← LinearMap.charpoly_toMatrix M.mulVecLin B, hmat,
    Matrix.charpoly_diagonal]

/-- Exact root multiset of `((cycleGraph n).signlessLapMatrix ℝ).charpoly` (`3 ≤ n`). -/
theorem roots_charpoly_signlessLapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).signlessLapMatrix ℝ).charpoly.roots =
      Multiset.map (fun j : Fin n ↦ 2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ)))
        Finset.univ.val := by
  rw [charpoly_signlessLapMatrix_cycleGraph hn, Polynomial.roots_prod_X_sub_C_map Finset.univ]

/-- Real roots of `((cycleGraph n).signlessLapMatrix ℝ).charpoly` (`3 ≤ n`). -/
theorem isRoot_charpoly_signlessLapMatrix_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) (μ : ℝ) :
    ((cycleGraph n).signlessLapMatrix ℝ).charpoly.IsRoot μ ↔
      ∃ j : Fin n, μ = 2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ)) := by
  rw [← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    roots_charpoly_signlessLapMatrix_cycleGraph hn, Multiset.mem_map]
  simp [eq_comm]

/-- Range of `(cycleGraph n).signlessLapEigenvalues` (`3 ≤ n`). -/
theorem range_signlessLapEigenvalues_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    Set.range (cycleGraph n).signlessLapEigenvalues =
      {μ : ℝ | ∃ j : Fin n, μ = 2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ))} := by
  ext μ
  rw [← (cycleGraph n).isRoot_charpoly_signlessLapMatrix_iff,
    isRoot_charpoly_signlessLapMatrix_cycleGraph_iff hn]
  rfl

private lemma cycle_eigenvalue_mem_Ico_zero_one_iff {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ)) ∈ Set.Ico (0 : ℝ) 1 ↔
      n / 3 + 1 ≤ j.val ∧ j.val < (2 * n + 2) / 3 := by
  have h0 : 0 ≤ 2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ)) := by
    linarith [Real.neg_one_le_cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ))]
  have hlt : 2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ)) < 1 ↔
      Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ)) < -(1 / 2 : ℝ) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [Set.mem_Ico, and_iff_right h0, hlt]
  by_cases hj : 2 * j.val ≤ n
  · rw [show (2 : ℝ) * (j.val : ℝ) = ((2 * j.val : ℕ) : ℝ) by push_cast; ring,
      cos_nat_div_lt_neg_half_iff (by omega) hj]
    omega
  · have hjlt := j.isLt
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← show 2 * Real.pi - 2 * ((n - j.val : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        2 * (j.val : ℝ) * Real.pi / (n : ℝ) by
          rw [Nat.cast_sub hjlt.le]; field_simp [hn_ne]; ring,
      Real.cos_two_pi_sub,
      show (2 : ℝ) * ((n - j.val : ℕ) : ℝ) = ((2 * (n - j.val) : ℕ) : ℝ) by push_cast; ring,
      cos_nat_div_lt_neg_half_iff (by omega) (by omega)]
    omega

/-- Number of signless Laplacian eigenvalues of `cycleGraph n` (`3 ≤ n`) in `[0, 1)`. -/
theorem signlessLapEigenvalueCount_cycleGraph_Ico_zero_one {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).signlessLapEigenvalueCount (Set.Ico 0 1) =
      if n % 3 = 2 then (n + 2) / 3 else (n + 2) / 3 - 1 := by
  classical
  rw [signlessLapEigenvalueCount_eq_countP, roots_charpoly_signlessLapMatrix_cycleGraph hn,
    Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def]
  have hcongr :
      #{j : Fin n | 2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ)) ∈ Set.Ico 0 1} =
        #{j : Fin n | n / 3 + 1 ≤ j.val ∧ j.val < (2 * n + 2) / 3} := by
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      cycle_eigenvalue_mem_Ico_zero_one_iff hn j]
  rw [hcongr, card_fin_filter_Ico (by omega)]
  split_ifs <;> omega

/-- The `5`-cycle `cycleGraph 5` has `2` signless Laplacian eigenvalues in `[0, 1)`. -/
theorem signlessLapEigenvalueCount_cycleGraph_five_Ico_zero_one :
    (cycleGraph 5).signlessLapEigenvalueCount (Set.Ico 0 1) = 2 := by
  rw [signlessLapEigenvalueCount_cycleGraph_Ico_zero_one (by omega)]; decide

/-- For every cycle `cycleGraph n` with `3 ≤ n` and `n ≠ 5`,
$m_{C_n}([0, 1)) + 1 \le \nu(C_n)$. -/
theorem signlessLapEigenvalueCount_cycleGraph_Ico_zero_one_add_one_le_maxMatchingSize {n : ℕ}
    (hn : 3 ≤ n) (hne : n ≠ 5) :
    (cycleGraph n).signlessLapEigenvalueCount (Set.Ico 0 1) + 1 ≤
      (cycleGraph n).maxMatchingSize := by
  rw [signlessLapEigenvalueCount_cycleGraph_Ico_zero_one hn, maxMatchingSize_cycleGraph]
  split_ifs <;> omega

end CycleGraph

/-! ### 2. Path Graphs `pathGraph n` -/

section PathGraph

private noncomputable def pathSignlessVec (n : ℕ) (k j : Fin n) : ℝ :=
  (-1 : ℝ) ^ j.val * Real.cos (((k.val : ℝ) * (2 * (j.val : ℝ) + 1) * Real.pi) / (2 * (n : ℝ)))

private lemma pathSignlessVec_ne_zero {n : ℕ} (k : Fin n) : pathSignlessVec n k ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨0, k.pos⟩
  simp only [pathSignlessVec, pow_zero, Nat.cast_zero, mul_zero, zero_add, mul_one, one_mul,
    Pi.zero_apply] at hval
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr k.pos
  have hk_lt : (k.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
  have hnonneg : 0 ≤ (k.val : ℝ) * Real.pi / (2 * (n : ℝ)) := by positivity
  have hpos : 0 < Real.cos ((k.val : ℝ) * Real.pi / (2 * (n : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [Real.pi_pos])⟩
  linarith

private lemma cos_sub_cos_three_mul (θ : ℝ) :
    Real.cos θ - Real.cos (3 * θ) = (2 - 2 * Real.cos (2 * θ)) * Real.cos θ := by
  have hsum :
      Real.cos (2 * θ - θ) + Real.cos (2 * θ + θ) = 2 * Real.cos (2 * θ) * Real.cos θ := by
    rw [Real.cos_sub, Real.cos_add]; ring
  rw [show 2 * θ - θ = θ by ring, show 2 * θ + θ = 3 * θ by ring] at hsum
  linarith

private lemma cos_nat_mul_pi_sub (k : ℕ) (t : ℝ) :
    Real.cos ((k : ℝ) * Real.pi - t) = (-1 : ℝ) ^ k * Real.cos t := by
  rw [Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]

private lemma neighborFinset_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext u
  simp only [mem_neighborFinset, pathGraph_adj, zero_add, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma neighborFinset_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext u; have := u.isLt
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]; omega

private lemma neighborFinset_pathGraph_interior {n : ℕ} {j : Fin n} (hj0 : 0 < j.val)
    (hjn : j.val + 1 < n) :
    (pathGraph n).neighborFinset j = {⟨j.val - 1, by omega⟩, ⟨j.val + 1, hjn⟩} := by
  ext u
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  omega

private lemma signlessLapMatrix_pathGraph_mulVec {n : ℕ} (k : Fin n) :
    ((pathGraph n).signlessLapMatrix ℝ) *ᵥ pathSignlessVec n k =
      (2 - 2 * Real.cos ((k.val : ℝ) * Real.pi / (n : ℝ))) • pathSignlessVec n k := by
  ext j
  rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hn_pos : 0 < n := k.pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · rw [show j = ⟨0, by omega⟩ from Fin.ext (by omega),
      show k = ⟨0, by omega⟩ from Fin.ext (by omega)]
    simp
  · set θ : ℝ := (k.val : ℝ) * Real.pi / (2 * (n : ℝ))
    have h2θ : 2 * θ = (k.val : ℝ) * Real.pi / (n : ℝ) := by dsimp [θ]; ring
    have harg : ∀ m : ℕ,
        ((k.val : ℝ) * (2 * (m : ℝ) + 1) * Real.pi) / (2 * (n : ℝ)) =
          (2 * (m : ℝ) + 1) * θ := fun m ↦ by dsimp [θ]; ring
    by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, neighborFinset_pathGraph_zero hn2,
        Finset.sum_singleton]
      simp only [pathSignlessVec, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, mul_zero,
        zero_add, one_mul, neg_one_mul]
      rw [show (k.val : ℝ) * 1 * Real.pi / (2 * (n : ℝ)) = θ by dsimp [θ]; ring,
        show (k.val : ℝ) * (2 * 1 + 1) * Real.pi / (2 * (n : ℝ)) = 3 * θ by dsimp [θ]; ring,
        ← h2θ]
      linarith [cos_sub_cos_three_mul θ]
    · by_cases hjn : j.val + 1 = n
      · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega),
          neighborFinset_pathGraph_last hn2, Finset.sum_singleton]
        simp only [pathSignlessVec, harg]
        have hp : (-1 : ℝ) ^ (n - 1) = -((-1 : ℝ) ^ (n - 2)) := by
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
        have ha1 : (2 * ((n - 1 : ℕ) : ℝ) + 1) * θ = (k.val : ℝ) * Real.pi - θ := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; dsimp [θ]; field_simp [hn_ne]; ring
        have ha2 : (2 * ((n - 2 : ℕ) : ℝ) + 1) * θ = (k.val : ℝ) * Real.pi - 3 * θ := by
          rw [Nat.cast_sub hn2, Nat.cast_ofNat]; dsimp [θ]; field_simp [hn_ne]; ring
        rw [ha1, ha2, cos_nat_mul_pi_sub, cos_nat_mul_pi_sub, hp, ← h2θ]
        linear_combination -((-1 : ℝ) ^ (n - 2)) * ((-1 : ℝ) ^ k.val) * cos_sub_cos_three_mul θ
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have hjlt : j.val + 1 < n := by have := j.isLt; omega
        have hne_nb : (⟨j.val - 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, hjlt⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [neighborFinset_pathGraph_interior hjpos hjlt, Finset.sum_pair hne_nb]
        simp only [pathSignlessVec, harg]
        have hp1 : (-1 : ℝ) ^ (j.val + 1) = -((-1 : ℝ) ^ j.val) := by rw [pow_succ]; ring
        have hp2 : (-1 : ℝ) ^ (j.val - 1) = -((-1 : ℝ) ^ j.val) := by
          conv_rhs => rw [show j.val = (j.val - 1) + 1 by omega, pow_succ]
          ring
        set α : ℝ := (2 * (j.val : ℝ) + 1) * θ
        have hm1 : (2 * ((j.val - 1 : ℕ) : ℝ) + 1) * θ = α - 2 * θ := by
          rw [Nat.cast_sub hjpos, Nat.cast_one]; dsimp [α]; ring
        have hm2 : (2 * ((j.val + 1 : ℕ) : ℝ) + 1) * θ = α + 2 * θ := by
          rw [Nat.cast_add, Nat.cast_one]; dsimp [α]; ring
        have htrig : Real.cos (α - 2 * θ) + Real.cos (α + 2 * θ) =
            2 * Real.cos α * Real.cos (2 * θ) := by rw [Real.cos_sub, Real.cos_add]; ring
        rw [hp1, hp2, hm1, hm2, ← h2θ]
        linear_combination -((-1 : ℝ) ^ j.val) * htrig

private lemma isRoot_charpoly_of_mulVec_smul {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0) (heig : M *ᵥ v = μ • v) :
    M.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, heig, sub_eq_zero]
  ext x; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

private lemma strictMono_pathEigenvalueAsc (n : ℕ) :
    StrictMono (fun k : Fin n ↦ 2 - 2 * Real.cos ((k.val : ℝ) * Real.pi / (n : ℝ))) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr i.pos
  have hmem : ∀ k : Fin n, (k.val : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi :=
    fun k ↦ ⟨by positivity, angle_nat_div_le_pi k.pos k.isLt.le⟩
  have hlt : (i.val : ℝ) * Real.pi / (n : ℝ) < (j.val : ℝ) * Real.pi / (n : ℝ) := by
    rw [div_lt_div_iff_of_pos_right hn_pos]
    have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    nlinarith [Real.pi_pos]
  linarith [Real.strictAntiOn_cos (hmem i) (hmem j) hlt]

private lemma path_cos_rev_eq {n : ℕ} (k : Fin n) :
    2 - 2 * Real.cos ((k.rev.val : ℝ) * Real.pi / (n : ℝ)) =
      2 + 2 * Real.cos (((k.val : ℝ) + 1) * Real.pi / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  rw [show (k.rev.val : ℝ) * Real.pi / (n : ℝ) =
      Real.pi - ((k.val : ℝ) + 1) * Real.pi / (n : ℝ) by
    rw [Fin.val_rev, Nat.cast_sub k.isLt]; push_cast; field_simp [hn_ne], Real.cos_pi_sub]
  ring

/-- Exact characteristic polynomial of `(pathGraph n).signlessLapMatrix ℝ`. -/
theorem charpoly_signlessLapMatrix_pathGraph (n : ℕ) :
    ((pathGraph n).signlessLapMatrix ℝ).charpoly =
      ∏ i : Fin n, (Polynomial.X -
        Polynomial.C (2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)))) := by
  let ν : Fin n → ℝ := fun k ↦ 2 - 2 * Real.cos ((k.val : ℝ) * Real.pi / (n : ℝ))
  set M := (pathGraph n).signlessLapMatrix ℝ
  have hdvd : (∏ k : Fin n, (Polynomial.X - Polynomial.C (ν k))) ∣ M.charpoly :=
    Finset.prod_dvd_of_coprime
      ((Polynomial.pairwise_coprime_X_sub_C
        (strictMono_pathEigenvalueAsc n).injective).set_pairwise _)
      fun k _ ↦ Polynomial.dvd_iff_isRoot.mpr
        (isRoot_charpoly_of_mulVec_smul M (pathSignlessVec_ne_zero k)
          (signlessLapMatrix_pathGraph_mulVec k))
  have hmonic : (∏ k : Fin n, (Polynomial.X - Polynomial.C (ν k))).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun k _ ↦ Polynomial.monic_X_sub_C (ν k)
  have hdeg : M.charpoly.natDegree ≤
      (∏ k : Fin n, (Polynomial.X - Polynomial.C (ν k))).natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (ν k)]
    simp
  rw [Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic (Matrix.charpoly_monic M) hdvd hdeg,
    ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change Polynomial.X - Polynomial.C (2 - 2 * Real.cos ((i.rev.val : ℝ) * Real.pi / (n : ℝ))) = _
  rw [path_cos_rev_eq]

/-- Exact root multiset of `((pathGraph n).signlessLapMatrix ℝ).charpoly`. -/
theorem roots_charpoly_signlessLapMatrix_pathGraph (n : ℕ) :
    ((pathGraph n).signlessLapMatrix ℝ).charpoly.roots =
      Multiset.map (fun i : Fin n ↦ 2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)))
        Finset.univ.val := by
  rw [charpoly_signlessLapMatrix_pathGraph n, Polynomial.roots_prod_X_sub_C_map Finset.univ]

/-- Exact ordered signless Laplacian eigenvalues of `pathGraph n`:
$q_i(P_n) = 2 + 2 \cos\bigl(\frac{(i + 1)\pi}{n}\bigr)$. -/
theorem signlessLapEigenvalues_pathGraph (n : ℕ) (i : Fin (Fintype.card (Fin n))) :
    (pathGraph n).signlessLapEigenvalues i =
      2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) := by
  let μ : Fin (Fintype.card (Fin n)) → ℝ :=
    fun j ↦ 2 + 2 * Real.cos (((j.val : ℝ) + 1) * Real.pi / (n : ℝ))
  have hμ_anti : Antitone μ := by
    intro a b hab
    have halt : a.val < n := a.isLt.trans_eq (Fintype.card_fin n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmem : ∀ j : Fin (Fintype.card (Fin n)),
        ((j.val : ℝ) + 1) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := fun j ↦ by
      have hjlt : j.val < n := j.isLt.trans_eq (Fintype.card_fin n)
      rw [show (j.val : ℝ) + 1 = ((j.val + 1 : ℕ) : ℝ) by push_cast; ring]
      exact ⟨by positivity, angle_nat_div_le_pi (by omega) (Nat.succ_le_of_lt hjlt)⟩
    have hle_arg :
        ((a.val : ℝ) + 1) * Real.pi / (n : ℝ) ≤ ((b.val : ℝ) + 1) * Real.pi / (n : ℝ) := by
      rw [div_le_div_iff_of_pos_right hn_pos]
      have hab' : (a.val : ℝ) ≤ (b.val : ℝ) := Nat.cast_le.mpr hab
      nlinarith [Real.pi_pos]
    linarith [Real.strictAntiOn_cos.antitoneOn (hmem a) (hmem b) hle_arg]
  have hroots : ((pathGraph n).signlessLapMatrix ℝ).charpoly.roots =
      Multiset.map μ Finset.univ.val := by
    rw [roots_charpoly_signlessLapMatrix_pathGraph n]
    let e := (finCongr (Fintype.card_fin n)).symm
    have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val =
        (Finset.univ.map e.toEmbedding).val := by congr 1; ext x; simp
    rw [huniv, Finset.map_val, Multiset.map_map]; rfl
  exact congrFun (signlessLapEigenvalues_eq_of_roots (pathGraph n) hμ_anti hroots) i

/-- Every signless Laplacian eigenvalue of `pathGraph n` is strictly less than `4`. -/
theorem signlessLapEigenvalues_pathGraph_lt_four (n : ℕ) (i : Fin (Fintype.card (Fin n))) :
    (pathGraph n).signlessLapEigenvalues i < 4 := by
  rw [signlessLapEigenvalues_pathGraph]
  have hilt : i.val < n := i.isLt.trans_eq (Fintype.card_fin n)
  have hθ_pos : 0 < ((i.val : ℝ) + 1) * Real.pi / (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hθ_le : ((i.val : ℝ) + 1) * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [show (i.val : ℝ) + 1 = ((i.val + 1 : ℕ) : ℝ) by push_cast; ring]
    exact angle_nat_div_le_pi (by omega) (Nat.succ_le_of_lt hilt)
  have hcos : Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le⟩ hθ_pos
  rw [Real.cos_zero] at hcos; linarith

/-- The signless Laplacian spectral radius of `pathGraph n` is strictly less than `4`. -/
theorem signlessLapSpectralRadius_pathGraph_lt_four (n : ℕ) :
    (pathGraph n).signlessLapSpectralRadius < 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [signlessLapSpectralRadius_isEmpty]; norm_num
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [← (pathGraph n).signlessLapEigenvalues_zero_eq_signlessLapSpectralRadius]
    exact signlessLapEigenvalues_pathGraph_lt_four n _

private lemma signlessLapEigenvalueCount_pathGraph_eq_card_fin (n : ℕ) (I : Set ℝ)
    [DecidablePred (· ∈ I)] :
    (pathGraph n).signlessLapEigenvalueCount I =
      #{i : Fin n | 2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) ∈ I} := by
  rw [signlessLapEigenvalueCount_eq_countP, roots_charpoly_signlessLapMatrix_pathGraph,
    Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def]

/-- Number of signless Laplacian eigenvalues of `pathGraph n` in `[0, 1)`:
$m_{P_n}([0, 1)) = \lfloor (n + 2) / 3 \rfloor$. -/
theorem signlessLapEigenvalueCount_pathGraph_Ico_zero_one (n : ℕ) :
    (pathGraph n).signlessLapEigenvalueCount (Set.Ico 0 1) = (n + 2) / 3 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [signlessLapEigenvalueCount_pathGraph_eq_card_fin]; simp
  · rw [signlessLapEigenvalueCount_pathGraph_eq_card_fin]
    have hcongr :
        #{i : Fin n | 2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) ∈ Set.Ico 0 1} =
          #{i : Fin n | 2 * n / 3 ≤ i.val ∧ i.val < n} := by
      congr 1; ext i
      have h0 : 0 ≤ 2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) := by
        linarith [Real.neg_one_le_cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ))]
      have hlt : 2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) < 1 ↔
          2 * n < 3 * (i.val + 1) := by
        rw [show (2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) < 1) ↔
            Real.cos (((i.val + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) < -(1 / 2 : ℝ) by
          push_cast; constructor <;> intro h <;> linarith,
          cos_nat_div_lt_neg_half_iff hn (Nat.succ_le_of_lt i.isLt)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico, and_iff_right h0, hlt]
      have := i.isLt; omega
    rw [hcongr, card_fin_filter_Ico le_rfl]; omega

/-- The `6`-vertex path `pathGraph 6` has `2` signless Laplacian eigenvalues in `[0, 1)`. -/
theorem signlessLapEigenvalueCount_pathGraph_six_Ico_zero_one :
    (pathGraph 6).signlessLapEigenvalueCount (Set.Ico 0 1) = 2 := by
  rw [signlessLapEigenvalueCount_pathGraph_Ico_zero_one]

/-- Number of signless Laplacian eigenvalues of `pathGraph (ℓ + 1)` strictly greater than `2`:
$m_{P_{\ell + 1}}((2, \infty)) = \lfloor \ell / 2 \rfloor$. -/
theorem signlessLapEigenvalueCount_pathGraph_Ioi_two (ℓ : ℕ) :
    (pathGraph (ℓ + 1)).signlessLapEigenvalueCount (Set.Ioi 2) = ℓ / 2 := by
  classical
  rw [signlessLapEigenvalueCount_pathGraph_eq_card_fin]
  have hcongr :
      #{i : Fin (ℓ + 1) |
          2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / ((ℓ + 1 : ℕ) : ℝ)) ∈ Set.Ioi 2} =
        #{i : Fin (ℓ + 1) | 0 ≤ i.val ∧ i.val < ℓ / 2} := by
    congr 1; ext i
    have hgt : 2 < 2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / ((ℓ + 1 : ℕ) : ℝ)) ↔
        2 * (i.val + 1) < ℓ + 1 := by
      rw [show (2 < 2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / ((ℓ + 1 : ℕ) : ℝ))) ↔
          0 < Real.cos (((i.val + 1 : ℕ) : ℝ) * Real.pi / ((ℓ + 1 : ℕ) : ℝ)) by
        push_cast; constructor <;> intro h <;> linarith,
        cos_nat_div_pos_iff (Nat.succ_pos ℓ) (Nat.succ_le_of_lt i.isLt)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioi, hgt]; omega
  rw [hcongr, card_fin_filter_Ico (by omega)]; omega

/-- Number of signless Laplacian eigenvalues of `pathGraph n` in `[0, 2)`:
$m_{P_n}([0, 2)) = n - \lfloor n / 2 \rfloor$. -/
theorem signlessLapEigenvalueCount_pathGraph_Ico_zero_two (n : ℕ) :
    (pathGraph n).signlessLapEigenvalueCount (Set.Ico 0 2) = n - n / 2 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [signlessLapEigenvalueCount_pathGraph_eq_card_fin]; simp
  · rw [signlessLapEigenvalueCount_pathGraph_eq_card_fin]
    have hcongr :
        #{i : Fin n | 2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) ∈ Set.Ico 0 2} =
          #{i : Fin n | n / 2 ≤ i.val ∧ i.val < n} := by
      congr 1; ext i
      have h0 : 0 ≤ 2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) := by
        linarith [Real.neg_one_le_cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ))]
      have hlt : 2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) < 2 ↔
          n < 2 * (i.val + 1) := by
        rw [show (2 + 2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n : ℝ)) < 2) ↔
            Real.cos (((i.val + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) < 0 by
          push_cast; constructor <;> intro h <;> linarith,
          cos_nat_div_lt_zero_iff hn (Nat.succ_le_of_lt i.isLt)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico, and_iff_right h0, hlt]
      have := i.isLt; omega
    rw [hcongr, card_fin_filter_Ico le_rfl]

end PathGraph

/-! ### 3. Stars, Spanning-Star Domination/Matching Bounds, $K_{2, t}$, and $K_V - e$ -/

section EquitableFamilies

private lemma degree_starGraph_zero (s : ℕ) [DecidableRel (starGraph (0 : Fin (s + 1))).Adj] :
    (starGraph (0 : Fin (s + 1))).degree 0 = s := by
  rw [← card_neighborFinset_eq_degree, show (starGraph (0 : Fin (s + 1))).neighborFinset 0 =
    Finset.univ.erase 0 by ext x; simp [mem_neighborFinset, starGraph_adj, eq_comm],
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  omega

private lemma degree_starGraph_succ (s : ℕ) (k : Fin s)
    [DecidableRel (starGraph (0 : Fin (s + 1))).Adj] :
    (starGraph (0 : Fin (s + 1))).degree k.succ = 1 := by
  rw [← card_neighborFinset_eq_degree, show (starGraph (0 : Fin (s + 1))).neighborFinset k.succ =
    {0} by
      ext x; simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left (Fin.succ_ne_zero k),
        fun hx ↦ ⟨hx ▸ Fin.succ_ne_zero k, Or.inr hx⟩⟩, Finset.card_singleton]

/-- Exact root multiset of `((starGraph (0 : Fin (s + 1))).signlessLapMatrix ℝ).charpoly`
(`1 ≤ s`): eigenvalues `s + 1`, `0`, and `1` (with multiplicity `s - 1`). -/
theorem roots_charpoly_signlessLapMatrix_starGraph {s : ℕ} (hs : 1 ≤ s)
    [DecidableRel (starGraph (0 : Fin (s + 1))).Adj] :
    ((starGraph (0 : Fin (s + 1))).signlessLapMatrix ℝ).charpoly.roots =
      {(s : ℝ) + 1, 0} + Multiset.replicate (s - 1) 1 := by
  let e : Fin (s + 1) ≃ Fin 1 ⊕ Fin s :=
    { toFun := fun x ↦ if h : x.val = 0 then .inl ⟨0, by omega⟩ else .inr ⟨x.val - 1, by omega⟩
      invFun := Sum.elim (fun _ ↦ 0) Fin.succ
      left_inv := fun x ↦ by
        by_cases h : x.val = 0
        · exact Fin.ext (by simp [h])
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega)
      right_inv := by
        rintro (a | k)
        · rw [show a = ⟨0, by omega⟩ from Fin.ext (by omega)]; simp
        · simp }
  have hroots := roots_charpoly_twoBlockEquitable
    ((starGraph (0 : Fin (s + 1))).signlessLapMatrix ℝ) le_rfl hs
    (s : ℝ) 0 1 0 1 1 e fun u v ↦ by
      by_cases huv : u = v
      · subst huv; rw [signlessLapMatrix_apply_self]
        by_cases hu0 : u = 0
        · subst hu0; rw [degree_starGraph_zero]; simp [e, twoBlockEquitableMatrix]
        · obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hu0
          rw [degree_starGraph_succ]; simp [e, Fin.val_succ, twoBlockEquitableMatrix]
      · rw [signlessLapMatrix_apply_of_ne _ huv]
        by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
        · exact absurd (hu0.trans hv0.symm) huv
        · subst hu0; obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hv0
          simp [e, Fin.val_succ, starGraph_adj, (Fin.succ_ne_zero k).symm,
            twoBlockEquitableMatrix]
        · subst hv0; obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hu0
          simp [e, Fin.val_succ, starGraph_adj, Fin.succ_ne_zero, twoBlockEquitableMatrix]
        · obtain ⟨k₁, rfl⟩ := Fin.eq_succ_of_ne_zero hu0
          obtain ⟨k₂, rfl⟩ := Fin.eq_succ_of_ne_zero hv0
          simp [e, Fin.val_succ, starGraph_adj, Fin.succ_ne_zero, huv,
            show k₁ ≠ k₂ from fun h ↦ huv (congrArg Fin.succ h), twoBlockEquitableMatrix]
  have hQ : (twoBlockQuotient 1 s (s : ℝ) 0 1 0 1 1).charpoly.roots = {(s : ℝ) + 1, 0} := by
    refine roots_charpoly_fin_two_of_trace_det _ ?_ ?_ <;> simp [twoBlockQuotient]
  rw [hroots, hQ]; simp

private lemma countP_replicate_of_not {α : Type*} (p : α → Prop) [DecidablePred p] (m : ℕ)
    {a : α} (ha : ¬ p a) : Multiset.countP p (Multiset.replicate m a) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => simp [Multiset.replicate_succ, ha, ih]

/-- Every nontrivial star `starGraph (0 : Fin (s + 1))` (`1 ≤ s`) has `1` signless Laplacian
eigenvalue in `[0, 1)`. -/
theorem signlessLapEigenvalueCount_starGraph_Ico_zero_one {s : ℕ} (hs : 1 ≤ s) :
    (starGraph (0 : Fin (s + 1))).signlessLapEigenvalueCount (Set.Ico 0 1) = 1 := by
  classical
  rw [signlessLapEigenvalueCount_eq_countP, roots_charpoly_signlessLapMatrix_starGraph hs]
  have hs_not : (s : ℝ) + 1 ∉ Set.Ico (0 : ℝ) 1 := by
    rw [Set.mem_Ico]; intro ⟨_, hlt⟩
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  rw [Multiset.countP_add, countP_replicate_of_not _ _ (by simp : (1 : ℝ) ∉ Set.Ico (0 : ℝ) 1),
    show ({(s : ℝ) + 1, 0} : Multiset ℝ) = ((s : ℝ) + 1) ::ₘ 0 ::ₘ 0 from rfl,
    Multiset.countP_cons_of_neg _ hs_not,
    Multiset.countP_cons_of_pos _ (by norm_num : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1),
    Multiset.countP_zero]

/-- For every finite simple graph `G` without isolated vertices,
$m_G([0, 1)) \le \gamma(G)$. -/
theorem HasNoIsolatedVertices.signlessLapEigenvalueCount_Ico_zero_one_le_dominationNumber
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.dominationNumber := by
  obtain ⟨m, H, hm, hHG, ⟨e⟩⟩ := hG.exists_spanning_sigmaGraph_starGraph
  calc
    G.signlessLapEigenvalueCount (Set.Ico 0 1)
        ≤ H.signlessLapEigenvalueCount (Set.Ico 0 1) :=
          signlessLapEigenvalueCount_Ico_zero_anti hHG 1
    _ = (sigmaGraph fun i ↦ starGraph (0 : Fin (m i + 1))).signlessLapEigenvalueCount
          (Set.Ico 0 1) := e.signlessLapEigenvalueCount_eq _
    _ = ∑ i : Fin G.dominationNumber,
          (starGraph (0 : Fin (m i + 1))).signlessLapEigenvalueCount (Set.Ico 0 1) :=
          signlessLapEigenvalueCount_sigmaGraph _ _
    _ = ∑ _i : Fin G.dominationNumber, 1 :=
          Finset.sum_congr rfl fun i _ ↦ signlessLapEigenvalueCount_starGraph_Ico_zero_one (hm i)
    _ = G.dominationNumber := by simp

/-- For every finite simple graph `G` without isolated vertices,
$m_G([0, 1)) \le \nu(G)$. -/
theorem HasNoIsolatedVertices.signlessLapEigenvalueCount_Ico_zero_one_le_maxMatchingSize
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize :=
  hG.signlessLapEigenvalueCount_Ico_zero_one_le_dominationNumber.trans
    hG.dominationNumber_le_maxMatchingSize

private lemma degree_completeBipartiteGraph_inl (α β : Type*) [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] (a : α) :
    (completeBipartiteGraph α β).degree (.inl a) = Fintype.card β := by
  classical
  rw [← card_neighborFinset_eq_degree,
    show (completeBipartiteGraph α β).neighborFinset (.inl a) =
      Finset.univ.map Function.Embedding.inr by ext (a' | b') <;> simp,
    Finset.card_map, Finset.card_univ]

private lemma degree_completeBipartiteGraph_inr (α β : Type*) [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] (b : β) :
    (completeBipartiteGraph α β).degree (.inr b) = Fintype.card α := by
  classical
  rw [← card_neighborFinset_eq_degree,
    show (completeBipartiteGraph α β).neighborFinset (.inr b) =
      Finset.univ.map Function.Embedding.inl by ext (a' | b') <;> simp,
    Finset.card_map, Finset.card_univ]

/-- Exact root multiset of
`((completeBipartiteGraph (Fin 2) (Fin t)).signlessLapMatrix ℝ).charpoly` (`1 ≤ t`):
eigenvalues `t + 2`, `0`, `t`, and `2` (with multiplicity `t - 1`). -/
theorem roots_charpoly_signlessLapMatrix_completeBipartiteGraph_fin_two {t : ℕ} (ht : 1 ≤ t)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin t)).Adj] :
    ((completeBipartiteGraph (Fin 2) (Fin t)).signlessLapMatrix ℝ).charpoly.roots =
      {(t : ℝ) + 2, 0} + {(t : ℝ)} + Multiset.replicate (t - 1) 2 := by
  have hroots := roots_charpoly_twoBlockEquitable
    ((completeBipartiteGraph (Fin 2) (Fin t)).signlessLapMatrix ℝ) (by omega) ht
    (t : ℝ) 0 2 0 1 1 (Equiv.refl _) fun u v ↦ by
      rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
      · by_cases ha : a₁ = a₂
        · subst ha; simp [degree_completeBipartiteGraph_inl, twoBlockEquitableMatrix]
        · rw [signlessLapMatrix_apply_of_ne _ (fun h ↦ ha (Sum.inl.inj h))]
          simp [ha, twoBlockEquitableMatrix]
      · rw [signlessLapMatrix_apply_of_ne _ Sum.inl_ne_inr]; simp [twoBlockEquitableMatrix]
      · rw [signlessLapMatrix_apply_of_ne _ Sum.inr_ne_inl]; simp [twoBlockEquitableMatrix]
      · by_cases hb : b₁ = b₂
        · subst hb; simp [degree_completeBipartiteGraph_inr, twoBlockEquitableMatrix]
        · rw [signlessLapMatrix_apply_of_ne _ (fun h ↦ hb (Sum.inr.inj h))]
          simp [hb, twoBlockEquitableMatrix]
  have hQ : (twoBlockQuotient 2 t (t : ℝ) 0 2 0 1 1).charpoly.roots = {(t : ℝ) + 2, 0} := by
    refine roots_charpoly_fin_two_of_trace_det _ ?_ ?_ <;> simp [twoBlockQuotient]
  rw [hroots, hQ]; simp

/-- For every `1 ≤ t`, `completeBipartiteGraph (Fin 2) (Fin t)` has `1` signless Laplacian
eigenvalue in `[0, 1)`. -/
theorem signlessLapEigenvalueCount_completeBipartiteGraph_fin_two_Ico_zero_one {t : ℕ}
    (ht : 1 ≤ t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).signlessLapEigenvalueCount (Set.Ico 0 1) = 1 := by
  classical
  rw [signlessLapEigenvalueCount_eq_countP,
    roots_charpoly_signlessLapMatrix_completeBipartiteGraph_fin_two ht]
  have ht_ge : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht2_not : (t : ℝ) + 2 ∉ Set.Ico (0 : ℝ) 1 := fun ⟨_, h⟩ ↦ by linarith
  have ht_not : (t : ℝ) ∉ Set.Ico (0 : ℝ) 1 := fun ⟨_, h⟩ ↦ by linarith
  rw [Multiset.countP_add, Multiset.countP_add,
    countP_replicate_of_not _ _ (by norm_num : (2 : ℝ) ∉ Set.Ico (0 : ℝ) 1),
    show ({(t : ℝ) + 2, 0} : Multiset ℝ) = ((t : ℝ) + 2) ::ₘ 0 ::ₘ 0 from rfl,
    show ({(t : ℝ)} : Multiset ℝ) = (t : ℝ) ::ₘ 0 from rfl,
    Multiset.countP_cons_of_neg _ ht2_not,
    Multiset.countP_cons_of_pos _ (by norm_num : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1),
    Multiset.countP_cons_of_neg _ ht_not, Multiset.countP_zero]

private lemma adj_top_deleteEdges_singleton_iff {V : Type*} {u v x y : V} :
    ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Adj x y ↔
      x ≠ y ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u) := by
  rw [deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_or]

private lemma card_compl_pair_eq {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v)
    [Fintype ({u, v}ᶜ : Set V)] :
    Fintype.card ({u, v}ᶜ : Set V) = Fintype.card V - 2 := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (· ∈ ({u, v}ᶜ : Set V))
  rw [Finset.card_univ, ← Fintype.card_subtype (· ∈ ({u, v}ᶜ : Set V)),
    show (Finset.univ.filter fun x : V ↦ ¬ x ∈ ({u, v}ᶜ : Set V)) = {u, v} by ext x; simp; tauto,
    Finset.card_pair huv] at hpart
  exact Nat.eq_sub_of_add_eq hpart

private lemma degree_top_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) [DecidableRel ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Adj]
    (x : V) :
    ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).degree x =
      if x = u ∨ x = v then Fintype.card V - 2 else Fintype.card V - 1 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hxu : x = u
  · subst hxu
    rw [show ((⊤ : SimpleGraph V).deleteEdges {s(x, v)}).neighborFinset x =
        (Finset.univ.erase x).erase v by
      ext y; simp only [mem_neighborFinset, adj_top_deleteEdges_singleton_iff, Finset.mem_erase,
        Finset.mem_univ, and_true]; tauto,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    simp; omega
  · by_cases hxv : x = v
    · subst hxv
      rw [show ((⊤ : SimpleGraph V).deleteEdges {s(u, x)}).neighborFinset x =
          (Finset.univ.erase x).erase u by
        ext y; simp only [mem_neighborFinset, adj_top_deleteEdges_singleton_iff, Finset.mem_erase,
          Finset.mem_univ, and_true]; tauto,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      simp [hxu]; omega
    · rw [show ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).neighborFinset x =
          Finset.univ.erase x by
        ext y; simp only [mem_neighborFinset, adj_top_deleteEdges_singleton_iff, Finset.mem_erase,
          Finset.mem_univ, and_true]; tauto,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      simp [hxu, hxv]

private noncomputable def topDeleteEdgeTopEig (n : ℕ) : ℝ :=
  (3 * ((n : ℝ) - 2) + Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) + 6))) / 2

private noncomputable def topDeleteEdgeBotEig (n : ℕ) : ℝ :=
  (3 * ((n : ℝ) - 2) - Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) + 6))) / 2

private lemma topDeleteEdge_bounds {n : ℕ} (hn : 3 ≤ n) :
    topDeleteEdgeBotEig n < (n : ℝ) - 2 ∧ (n : ℝ) - 2 < topDeleteEdgeTopEig n := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub_pos : 0 < (n : ℝ) - 2 := by linarith
  have hsqrt_gt : (n : ℝ) - 2 < Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) + 6)) :=
    (Real.sqrt_sq hsub_pos.le).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith))
  dsimp [topDeleteEdgeBotEig, topDeleteEdgeTopEig]; exact ⟨by linarith, by linarith⟩

private lemma roots_charpoly_top_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (hn : 3 ≤ Fintype.card V)
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Adj] :
    (((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapMatrix ℝ).charpoly.roots =
      {topDeleteEdgeTopEig (Fintype.card V), topDeleteEdgeBotEig (Fintype.card V)} +
        Multiset.replicate (Fintype.card V - 2) ((Fintype.card V : ℝ) - 2) := by
  classical
  set n := Fintype.card V
  let S : Set V := ({u, v}ᶜ : Set V)
  let eS : S ≃ Fin (n - 2) := Fintype.equivFinOfCardEq (card_compl_pair_eq huv)
  let e : V ≃ Fin (n - 2) ⊕ Fin 2 :=
    { toFun := fun x ↦ if hxu : x = u then .inr 0 else if hxv : x = v then .inr 1
        else .inl (eS ⟨x, by simp [S, hxu, hxv]⟩)
      invFun := fun | .inl a => (eS.symm a).val | .inr 0 => u | .inr 1 => v
      left_inv := fun x ↦ by
        by_cases hxu : x = u
        · subst hxu; simp
        · by_cases hxv : x = v
          · subst hxv; simp [hxu]
          · simp [hxu, hxv]
      right_inv := by
        rintro (a | b)
        · have hy := (eS.symm a).property
          simp [show (eS.symm a).val ≠ u from fun h ↦ hy (by simp [h]),
            show (eS.symm a).val ≠ v from fun h ↦ hy (by simp [h])]
        · rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;> simp [huv.symm] }
  let G := (⊤ : SimpleGraph V).deleteEdges {s(u, v)}
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hroots := roots_charpoly_twoBlockEquitable (G.signlessLapMatrix ℝ) (by omega) (by omega)
    ((n : ℝ) - 1) 1 ((n : ℝ) - 2) 0 1 1 e fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy
        rw [signlessLapMatrix_apply_self, degree_top_deleteEdges_singleton huv,
          ← show n = Fintype.card V from rfl]
        by_cases hxu : x = u
        · simp [e, hxu, hsub2, twoBlockEquitableMatrix]
        · by_cases hxv : x = v <;> simp [e, hxu, hxv, huv.symm, hsub2, hsub1,
            twoBlockEquitableMatrix]
      · rw [signlessLapMatrix_apply_of_ne G hxy, adjMatrix_apply,
          if_congr adj_top_deleteEdges_singleton_iff rfl rfl]
        by_cases hxu : x = u
        · by_cases hyv : y = v
          · simp [e, hxu, hyv, huv.symm, twoBlockEquitableMatrix]
          · have hyu : y ≠ u := fun h ↦ hxy (hxu.trans h.symm)
            simp [e, hxu, hyu, hyu.symm, hyv, twoBlockEquitableMatrix]
        · by_cases hxv : x = v
          · by_cases hyu : y = u
            · simp [e, hxv, hyu, huv.symm, twoBlockEquitableMatrix]
            · have hyv : y ≠ v := fun h ↦ hxy (hxv.trans h.symm)
              simp [e, hxv, hyu, hyv, hyv.symm, huv.symm, twoBlockEquitableMatrix]
          · by_cases hyu : y = u
            · simp [e, hxu, hxv, hyu, twoBlockEquitableMatrix]
            · by_cases hyv : y = v
              · simp [e, hxu, hxv, hyv, huv.symm, twoBlockEquitableMatrix]
              · have hs_ne : eS ⟨x, by simp [S, hxu, hxv]⟩ ≠ eS ⟨y, by simp [S, hyu, hyv]⟩ :=
                  fun h ↦ hxy (congrArg Subtype.val (eS.injective h))
                simp [e, hxu, hxv, hyu, hyv, hxy, hs_ne, twoBlockEquitableMatrix]
  have hQ : (twoBlockQuotient (n - 2) 2 ((n : ℝ) - 1) 1 ((n : ℝ) - 2) 0 1 1).charpoly.roots =
      {topDeleteEdgeTopEig n, topDeleteEdgeBotEig n} := by
    have hsub3 : ((n - 2 - 1 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [show n - 2 - 1 = n - 3 by omega, Nat.cast_sub hn]; norm_num
    have hsq := Real.sq_sqrt (show 0 ≤ ((n : ℝ) - 2) * ((n : ℝ) + 6) by nlinarith)
    refine roots_charpoly_fin_two_of_trace_det _ ?_ ?_
    · simp [twoBlockQuotient, hsub3, topDeleteEdgeTopEig, topDeleteEdgeBotEig]; ring
    · simp [twoBlockQuotient, hsub3, hsub2, topDeleteEdgeTopEig, topDeleteEdgeBotEig]
      linear_combination -(1 / 4 : ℝ) * hsq
  rw [hroots, hQ, show ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 by ring, sub_zero, add_assoc,
    ← Multiset.replicate_add, show (n - 2 - 1) + (2 - 1) = n - 2 by omega]

private lemma signlessLapEigenvalues_top_deleteEdges_singleton_formula {V : Type*} [Fintype V]
    [DecidableEq V] {u v : V} (huv : u ≠ v) (hn : 3 ≤ Fintype.card V)
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Adj] (j : Fin (Fintype.card V)) :
    ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapEigenvalues j =
      if j.val = 0 then topDeleteEdgeTopEig (Fintype.card V)
      else if j.val = Fintype.card V - 1 then topDeleteEdgeBotEig (Fintype.card V)
      else (Fintype.card V : ℝ) - 2 := by
  classical
  let n := Fintype.card V
  let μ : Fin n → ℝ := fun k ↦ if k.val = 0 then topDeleteEdgeTopEig n
    else if k.val = n - 1 then topDeleteEdgeBotEig n else (n : ℝ) - 2
  obtain ⟨hbot_lt, htop_gt⟩ := topDeleteEdge_bounds hn
  have hμ_anti : Antitone μ := by
    intro a b hab; have := a.isLt; have := b.isLt; dsimp only [μ]
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · simp [ha0, hb0]
    · simp only [ha0, hb0, ↓reduceIte]; split_ifs <;> linarith
    · omega
    · simp only [ha0, hb0, ↓reduceIte]
      by_cases han : a.val = n - 1
      · simp [han, show b.val = n - 1 by omega]
      · simp only [han, ↓reduceIte]; split_ifs <;> linarith
  have hmap : Multiset.map μ Finset.univ.val =
      {topDeleteEdgeTopEig n, topDeleteEdgeBotEig n} +
        Multiset.replicate (n - 2) ((n : ℝ) - 2) := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨n - 1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]; omega
    let R : Finset (Fin n) := (Finset.univ.erase i₀).erase i₁
    have hval : (Finset.univ : Finset (Fin n)).val = i₀ ::ₘ i₁ ::ₘ R.val := by
      have huniv : (Finset.univ : Finset (Fin n)) = insert i₀ (insert i₁ R) := by
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩),
          Finset.insert_erase (Finset.mem_univ i₀)]
      rw [huniv, Finset.insert_val_of_notMem (by simp [R, hi01]),
        Finset.insert_val_of_notMem (Finset.notMem_erase i₁ _)]
    have hR_card : R.card = n - 2 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hcongr : Multiset.map μ R.val = Multiset.map (fun _ ↦ (n : ℝ) - 2) R.val :=
      Multiset.map_congr rfl fun k hk ↦ by
        have hk' : k ∈ R := hk
        have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk').1
        have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk').2).1
        simp [μ, show k.val ≠ 0 from fun h ↦ hk0 (Fin.ext h),
          show k.val ≠ n - 1 from fun h ↦ hk1 (Fin.ext h)]
    rw [hval, Multiset.map_cons, Multiset.map_cons, show μ i₀ = topDeleteEdgeTopEig n by
      simp [μ, i₀], show μ i₁ = topDeleteEdgeBotEig n by
      simp [μ, i₁, show (n - 1 : ℕ) ≠ 0 by omega], hcongr, Multiset.map_const',
      ← Finset.card_def, hR_card]; rfl
  exact congrFun (signlessLapEigenvalues_eq_of_roots ((⊤ : SimpleGraph V).deleteEdges {s(u, v)})
    hμ_anti ((roots_charpoly_top_deleteEdges_singleton huv hn).trans hmap.symm)) j

/-- Largest signless Laplacian eigenvalue $q_0(K_V - \{u, v\})$ for `u ≠ v` and `3 ≤ |V|`. -/
theorem signlessLapEigenvalues_top_deleteEdges_singleton_zero {V : Type*} [Fintype V]
    [DecidableEq V] {u v : V} (huv : u ≠ v) (hn : 3 ≤ Fintype.card V)
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Adj] :
    ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapEigenvalues ⟨0, by omega⟩ =
      (3 * ((Fintype.card V : ℝ) - 2) +
        Real.sqrt (((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) + 6))) / 2 := by
  rw [signlessLapEigenvalues_top_deleteEdges_singleton_formula huv hn]
  simp [topDeleteEdgeTopEig]

/-- Every interior signless Laplacian eigenvalue $q_j(K_V - \{u, v\})$ (`1 ≤ j`, `j + 1 < |V|`,
`u ≠ v`) equals `|V| - 2`. -/
theorem signlessLapEigenvalues_top_deleteEdges_singleton_eq {V : Type*} [Fintype V]
    [DecidableEq V] {u v : V} (huv : u ≠ v) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < Fintype.card V)
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Adj] :
    ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapEigenvalues ⟨j, by omega⟩ =
      (Fintype.card V : ℝ) - 2 := by
  rw [signlessLapEigenvalues_top_deleteEdges_singleton_formula huv (by omega)]
  simp [show j ≠ 0 by omega, show j ≠ Fintype.card V - 1 by omega]

/-- Smallest signless Laplacian eigenvalue $q_{|V| - 1}(K_V - \{u, v\})$ for `u ≠ v` and
`3 ≤ |V|`. -/
theorem signlessLapEigenvalues_top_deleteEdges_singleton_last {V : Type*} [Fintype V]
    [DecidableEq V] {u v : V} (huv : u ≠ v) (hn : 3 ≤ Fintype.card V)
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Adj] :
    ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapEigenvalues
      ⟨Fintype.card V - 1, by omega⟩ =
        (3 * ((Fintype.card V : ℝ) - 2) -
          Real.sqrt (((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) + 6))) / 2 := by
  rw [signlessLapEigenvalues_top_deleteEdges_singleton_formula huv hn]
  simp [topDeleteEdgeBotEig, show Fintype.card V - 1 ≠ 0 by omega]

/-- For `u ≠ v` and `3 ≤ |V|`, the smallest signless Laplacian eigenvalue of `K_V - {u, v}` is
strictly less than `|V| - 2`. -/
theorem signlessLapEigenvalues_top_deleteEdges_singleton_last_lt {V : Type*} [Fintype V]
    [DecidableEq V] {u v : V} (huv : u ≠ v) (hn : 3 ≤ Fintype.card V)
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Adj] :
    ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapEigenvalues
      ⟨Fintype.card V - 1, by omega⟩ < (Fintype.card V : ℝ) - 2 := by
  rw [signlessLapEigenvalues_top_deleteEdges_singleton_last huv hn]
  exact (topDeleteEdge_bounds hn).1

/-- For `u ≠ v` and `3 ≤ |V|`, `K_V - {u, v}` has `1` signless Laplacian eigenvalue in
`[0, |V| - 2)`. -/
theorem signlessLapEigenvalueCount_top_deleteEdges_singleton_Ico_zero_card_sub_two
    {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) (hn : 3 ≤ Fintype.card V) :
    ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapEigenvalueCount
      (Set.Ico 0 ((Fintype.card V : ℝ) - 2)) = 1 := by
  classical
  let G := (⊤ : SimpleGraph V).deleteEdges {s(u, v)}
  change G.signlessLapEigenvalueCount (Set.Ico 0 ((Fintype.card V : ℝ) - 2)) = 1
  rw [signlessLapEigenvalueCount_def]
  let ilast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  refine Finset.card_eq_one.mpr ⟨ilast, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, G.signlessLapEigenvalues_nonneg ilast,
      signlessLapEigenvalues_top_deleteEdges_singleton_last_lt huv hn⟩
  · intro i hi; rw [Finset.mem_filter] at hi; obtain ⟨-, -, hlt⟩ := hi
    by_contra hne
    have hi_lt : i.val + 1 < Fintype.card V := by
      have := i.isLt
      have : i.val ≠ Fintype.card V - 1 := fun h ↦ hne (Fin.ext h)
      omega
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0,
        signlessLapEigenvalues_top_deleteEdges_singleton_zero huv hn] at hlt
      have hgt := (topDeleteEdge_bounds hn).2
      dsimp [topDeleteEdgeTopEig] at hgt; linarith
    · rw [show i = ⟨i.val, i.isLt⟩ from rfl,
        signlessLapEigenvalues_top_deleteEdges_singleton_eq huv (by omega) hi_lt] at hlt
      linarith

end EquitableFamilies

end SimpleGraph
