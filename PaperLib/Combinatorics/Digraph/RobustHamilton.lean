module

public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import PaperLib.Combinatorics.Digraph.RobustExpander

import PaperLib.Combinatorics.Digraph.OrientedAbsorbDirected
import PaperLib.Combinatorics.Digraph.RobustOrientedConnect
import PaperLib.Combinatorics.Digraph.RobustPathCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamilton Oriented Cycles and Universal Hamilton-Connectivity in Robust Out-Expanders

This module proves Taylor's theorem on Hamilton oriented cycles in robust out-expanders—in both
its standard form and its vertex-pinned strengthening—together with universal Hamilton-connectivity
for arbitrary oriented Hamilton paths between any pair of distinct vertices, in Lean with standard
axioms:

1. **Vertex-pinned Hamilton oriented cycles
   (`Digraph.exists_orientedCycle_copy_at_vertex_of_isRobustOutExpander`,
   `Digraph.exists_isOrientedCycle_copy_at_vertex_of_isRobustOutExpander`)**:
   in the hierarchy `0 < 1 / n₀ ≪ ν ≪ τ ≪ η`, every robust `(ν, τ)`-out-expander `D` on
   `n ≥ n₀` vertices with `δ^0(D) ≥ η * n` contains a copy of any `n`-vertex oriented cycle `C`
   mapping any prescribed vertex `x_C` of `C` to any prescribed vertex `v_G` of `D`.
2. **Taylor's Hamilton oriented cycle theorem
   (`Digraph.exists_orientedCycle_copy_of_isRobustOutExpander`,
   `Digraph.exists_isOrientedCycle_copy_of_isRobustOutExpander`)**:
   every sufficiently large robust `(ν, τ)`-out-expander with `δ^0(D) ≥ η * n` contains every
   orientation of a Hamilton cycle.
3. **Universal Hamilton-connectivity
   (`Digraph.exists_hamilton_orientedPath_between_of_isRobustOutExpander`,
   `Digraph.exists_hamilton_isOrientedPath_copy_between_of_isRobustOutExpander`)**:
   every sufficiently large robust `(ν, τ)`-out-expander with `δ^0(D) ≥ η * n` contains, between
   any two distinct vertices `x ≠ y`, a copy of every `n`-vertex oriented path starting at `x` and
   ending at `y`.
4. **Non-vacuity and sharpness witnesses**:
   active witnesses on `(⊤ : Digraph (Fin 4)).loopless` and negative sharpness counterexamples on
   two disjoint complete digraphs on `Fin 6` and on `(⊥ : Digraph (Fin 4))`.

## Main declarations

* `Digraph.exists_orientedCycle_copy_at_vertex_of_isRobustOutExpander`
* `Digraph.exists_isOrientedCycle_copy_at_vertex_of_isRobustOutExpander`
* `Digraph.exists_orientedCycle_copy_of_isRobustOutExpander`
* `Digraph.exists_isOrientedCycle_copy_of_isRobustOutExpander`
* `Digraph.exists_hamilton_orientedPath_between_of_isRobustOutExpander`
* `Digraph.exists_hamilton_isOrientedPath_copy_between_of_isRobustOutExpander`
* `Digraph.exists_orientedCycle_copy_at_vertex_top_loopless_fin4`
* `Digraph.containsOrientedPathFromTo_top_loopless_fin4`
* `Digraph.not_containsCopy_orientedCycle_disjoint_cliques_fin6`
* `Digraph.not_containsOrientedPathFromTo_disjoint_cliques_fin6`
* `Digraph.not_containsCopy_orientedCycle_bot_fin4`
-/

public section

open Finset

namespace Digraph

/-! ### Section 1: Unified Four-Piece Absorber-Connector-Cover Assembly -/

section AssemblyHelpers

private def dirAdj {V : Type*} (D : Digraph V) (b : Bool) (u v : V) : Prop :=
  if b then D.Adj u v else D.Adj v u

private lemma orientedPath_copy_dirAdj {V : Type*} {D : Digraph V} {L : ℕ}
    {dirs : Fin L → Bool} (f : (orientedPath L dirs).Copy D) (i : Fin L) :
    dirAdj D (dirs i) (f i.castSucc) (f i.succ) := by
  cases hd : dirs i
  · exact f.map_adj (by rw [orientedPath_adj]; exact Or.inr ⟨i.isLt, rfl, hd⟩)
  · exact f.map_adj (by rw [orientedPath_adj]; exact Or.inl ⟨i.isLt, rfl, hd⟩)

private lemma interior_spec {V : Type*} [DecidableEq V] {K : ℕ} (hK : 1 ≤ K)
    {P : Fin (K + 1) → V} (hP_inj : Function.Injective P) {a b : V}
    (hP0 : P 0 = a) (hPK : P (Fin.last K) = b) (hab : a ≠ b) :
    #((univ.image P) \ {a, b}) = K - 1 ∧
      a ∉ (univ.image P) \ {a, b} ∧ b ∉ (univ.image P) \ {a, b} ∧
      (∀ i : Fin (K + 1), 0 < i.val → i.val < K → P i ∈ (univ.image P) \ {a, b}) ∧
      (∀ v ∈ (univ.image P) \ {a, b}, ∃ i : Fin (K + 1), P i = v ∧ v ≠ a ∧ v ≠ b) := by
  have hsub : ({a, b} : Finset V) ⊆ univ.image P := fun v hv ↦ by
    rcases mem_insert.mp hv with rfl | hv'
    · exact mem_image.mpr ⟨0, mem_univ _, hP0⟩
    · rw [mem_singleton.mp hv']; exact mem_image.mpr ⟨Fin.last K, mem_univ _, hPK⟩
  have hcard : #((univ.image P) \ {a, b}) = K - 1 := by
    rw [card_sdiff_of_subset hsub, card_image_of_injective univ hP_inj, card_univ,
      Fintype.card_fin, card_pair hab]; omega
  refine ⟨hcard, by simp, by simp, fun i hi0 hiK ↦ ?_, fun v hv ↦ ?_⟩
  · rw [mem_sdiff]; refine ⟨mem_image_of_mem P (mem_univ i), ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg Fin.val (hP_inj (h.trans hP0.symm)); rw [Fin.val_zero] at this; omega
    · have := congrArg Fin.val (hP_inj (h.trans hPK.symm)); rw [Fin.val_last] at this; omega
  · rcases mem_sdiff.mp hv with ⟨himg, hnot⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp himg
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨i, rfl, hnot.1, hnot.2⟩

private lemma zmod_add_one_val {n : ℕ} [NeZero n] (z : ZMod n) :
    (z + 1).val = (z.val + 1) % n := by
  have h1 : (z + 1).val = (z.val + (1 : ZMod n).val) % n := ZMod.val_add z 1
  by_cases hn1 : n = 1
  · subst hn1; have := ZMod.val_lt (z + 1); omega
  · have : Fact (1 < n) := ⟨by have := NeZero.pos n; omega⟩
    rw [h1, ZMod.val_one]

/-- Shared 4-piece open sequence on `Fin L_tot` (`L_tot = L_I + 2 * K_conn + L_cov`). -/
private lemma fourPieceOpenMap {V : Type*} [DecidableEq V] {D : Digraph V}
    {L_tot L_I K_conn L_cov : ℕ} (hK : 1 ≤ K_conn) (hsum : L_I + 2 * K_conn + L_cov = L_tot)
    (dirsFn : ℕ → Bool) {v₀ v_end w_start w_end v_last : V}
    (P_abs : Fin (L_I + 1) → V) (hPabs_inj : Function.Injective P_abs)
    (hPabs_0 : P_abs 0 = v₀) (hPabs_last : P_abs (Fin.last L_I) = v_end)
    (hPabs_adj : ∀ i : Fin L_I, dirAdj D (dirsFn i.val) (P_abs i.castSucc) (P_abs i.succ))
    (P₁ : Fin (K_conn + 1) → V) (hP1_inj : Function.Injective P₁)
    (hP1_0 : P₁ 0 = v_end) (hP1_last : P₁ (Fin.last K_conn) = w_start)
    (hP1_adj : ∀ i : Fin K_conn, dirAdj D (dirsFn (L_I + i.val)) (P₁ i.castSucc) (P₁ i.succ))
    (P_cov : Fin (L_cov + 1) → V) (hPcov_inj : Function.Injective P_cov)
    (hPcov_0 : P_cov 0 = w_start) (hPcov_last : P_cov (Fin.last L_cov) = w_end)
    (hPcov_adj : ∀ i : Fin L_cov,
      dirAdj D (dirsFn (L_I + K_conn + i.val)) (P_cov i.castSucc) (P_cov i.succ))
    (P₂ : Fin (K_conn + 1) → V) (hP2_inj : Function.Injective P₂)
    (hP2_0 : P₂ 0 = w_end) (hP2_last : P₂ (Fin.last K_conn) = v_last)
    (hP2_adj : ∀ i : Fin K_conn,
      dirAdj D (dirsFn (L_I + K_conn + L_cov + i.val)) (P₂ i.castSucc) (P₂ i.succ))
    (hvw₁ : v_end ≠ w_start) (hwl : w_end ≠ v_last)
    (hdisj_abs_I1 : Disjoint (univ.image P_abs) ((univ.image P₁) \ {v_end, w_start}))
    (hdisj_abs_cov : Disjoint (univ.image P_abs) (univ.image P_cov))
    (hdisj_abs_I2 : Disjoint (univ.image P_abs) ((univ.image P₂) \ {w_end, v_last}))
    (hdisj_I1_cov : Disjoint ((univ.image P₁) \ {v_end, w_start}) (univ.image P_cov))
    (hdisj_I1_I2 : Disjoint ((univ.image P₁) \ {v_end, w_start})
      ((univ.image P₂) \ {w_end, v_last}))
    (hdisj_cov_I2 : Disjoint (univ.image P_cov) ((univ.image P₂) \ {w_end, v_last})) :
    ∃ g : Fin L_tot → V,
      Function.Injective g ∧
      (∀ j : Fin L_tot, g j ∈ univ.image P_abs ∪ ((univ.image P₁) \ {v_end, w_start}) ∪
        univ.image P_cov ∪ ((univ.image P₂) \ {w_end, v_last})) ∧
      g ⟨0, by omega⟩ = v₀ ∧
      (∀ (j : ℕ) (hj : j + 1 < L_tot),
        dirAdj D (dirsFn j) (g ⟨j, by omega⟩) (g ⟨j + 1, hj⟩)) ∧
      dirAdj D (dirsFn (L_tot - 1)) (g ⟨L_tot - 1, by omega⟩) v_last := by
  set I₁ : Finset V := (univ.image P₁) \ {v_end, w_start}
  set I₂ : Finset V := (univ.image P₂) \ {w_end, v_last}
  have hI1 := interior_spec hK hP1_inj hP1_0 hP1_last hvw₁
  have hI2 := interior_spec hK hP2_inj hP2_0 hP2_last hwl
  let g : Fin L_tot → V := fun j ↦
    if h1 : j.val ≤ L_I then P_abs ⟨j.val, by omega⟩
    else if h2 : j.val < L_I + K_conn then P₁ ⟨j.val - L_I, by omega⟩
    else if h3 : j.val ≤ L_I + K_conn + L_cov then P_cov ⟨j.val - (L_I + K_conn), by omega⟩
    else P₂ ⟨j.val - (L_I + K_conn + L_cov), by omega⟩
  have hm1 : ∀ (j : Fin L_tot), j.val ≤ L_I → g j ∈ univ.image P_abs := fun j h1 ↦ by
    simp only [g, h1, ↓reduceDIte]; exact mem_image_of_mem P_abs (mem_univ _)
  have hm2 : ∀ (j : Fin L_tot), ¬ j.val ≤ L_I → j.val < L_I + K_conn → g j ∈ I₁ :=
    fun j h1 h2 ↦ by
      simp only [g, h1, h2, ↓reduceDIte]
      exact hI1.2.2.2.1 ⟨j.val - L_I, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hm3 : ∀ (j : Fin L_tot), ¬ j.val < L_I + K_conn → j.val ≤ L_I + K_conn + L_cov →
      g j ∈ univ.image P_cov := fun j h2 h3 ↦ by
    simp only [g, show ¬ j.val ≤ L_I by omega, h2, h3, ↓reduceDIte]
    exact mem_image_of_mem P_cov (mem_univ _)
  have hm4 : ∀ (j : Fin L_tot), ¬ j.val ≤ L_I + K_conn + L_cov → g j ∈ I₂ := fun j h3 ↦ by
    simp only [g, show ¬ j.val ≤ L_I by omega, show ¬ j.val < L_I + K_conn by omega, h3,
      ↓reduceDIte]
    exact hI2.2.2.2.1 ⟨j.val - (L_I + K_conn + L_cov), by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hlt_ne : ∀ a b : Fin L_tot, a.val < b.val → g a ≠ g b := fun a b hlt hab ↦ by
    by_cases ha1 : a.val ≤ L_I
    · have ha := hm1 a ha1
      by_cases hb1 : b.val ≤ L_I
      · simp only [g, ha1, hb1, ↓reduceDIte] at hab
        have := congrArg Fin.val (hPabs_inj hab); dsimp at this; omega
      · by_cases hb2 : b.val < L_I + K_conn
        · exact disjoint_left.mp hdisj_abs_I1 ha (hab ▸ hm2 b hb1 hb2)
        · by_cases hb3 : b.val ≤ L_I + K_conn + L_cov
          · exact disjoint_left.mp hdisj_abs_cov ha (hab ▸ hm3 b hb2 hb3)
          · exact disjoint_left.mp hdisj_abs_I2 ha (hab ▸ hm4 b hb3)
    · by_cases ha2 : a.val < L_I + K_conn
      · have ha := hm2 a ha1 ha2; have hb1 : ¬ b.val ≤ L_I := by omega
        by_cases hb2 : b.val < L_I + K_conn
        · simp only [g, ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
          have := congrArg Fin.val (hP1_inj hab); dsimp at this; omega
        · by_cases hb3 : b.val ≤ L_I + K_conn + L_cov
          · exact disjoint_left.mp hdisj_I1_cov ha (hab ▸ hm3 b hb2 hb3)
          · exact disjoint_left.mp hdisj_I1_I2 ha (hab ▸ hm4 b hb3)
      · have hb1 : ¬ b.val ≤ L_I := by omega
        have hb2 : ¬ b.val < L_I + K_conn := by omega
        by_cases ha3 : a.val ≤ L_I + K_conn + L_cov
        · by_cases hb3 : b.val ≤ L_I + K_conn + L_cov
          · simp only [g, ha1, hb1, ha2, hb2, ha3, hb3, ↓reduceDIte] at hab
            have := congrArg Fin.val (hPcov_inj hab); dsimp at this; omega
          · exact disjoint_left.mp hdisj_cov_I2 (hm3 a ha2 ha3) (hab ▸ hm4 b hb3)
        · have hb3 : ¬ b.val ≤ L_I + K_conn + L_cov := by omega
          simp only [g, ha1, hb1, ha2, hb2, ha3, hb3, ↓reduceDIte] at hab
          have := congrArg Fin.val (hP2_inj hab); dsimp at this; omega
  have hg_P1 : ∀ (m : ℕ) (hm : m < L_tot) (hlo : L_I ≤ m) (hhi : m ≤ L_I + K_conn),
      g ⟨m, hm⟩ = P₁ ⟨m - L_I, by omega⟩ := fun m hm hlo hhi ↦ by
    dsimp only [g]
    by_cases h1 : m ≤ L_I
    · simp only [h1, ↓reduceDIte]
      rw [show (⟨m, by omega⟩ : Fin (L_I + 1)) = Fin.last L_I from Fin.ext (by dsimp; omega),
        show (⟨m - L_I, by omega⟩ : Fin (K_conn + 1)) = 0 from Fin.ext (by dsimp; omega),
        hPabs_last, hP1_0]
    · by_cases h2 : m < L_I + K_conn
      · simp only [h1, h2, ↓reduceDIte]
      · simp only [h1, h2, show m ≤ L_I + K_conn + L_cov by omega, ↓reduceDIte]
        rw [show (⟨m - (L_I + K_conn), by omega⟩ : Fin (L_cov + 1)) = 0 from
            Fin.ext (by dsimp; omega),
          show (⟨m - L_I, by omega⟩ : Fin (K_conn + 1)) = Fin.last K_conn from
            Fin.ext (by dsimp; omega),
          hPcov_0, hP1_last]
  have hg_P2 : ∀ (m : ℕ) (hm : m < L_tot) (hlo : L_I + K_conn + L_cov ≤ m),
      g ⟨m, hm⟩ = P₂ ⟨m - (L_I + K_conn + L_cov), by omega⟩ := fun m hm hlo ↦ by
    dsimp only [g]
    by_cases h3 : m ≤ L_I + K_conn + L_cov
    · simp only [show ¬ m ≤ L_I by omega, show ¬ m < L_I + K_conn by omega, h3, ↓reduceDIte]
      rw [show (⟨m - (L_I + K_conn), by omega⟩ : Fin (L_cov + 1)) = Fin.last L_cov from
          Fin.ext (by dsimp; omega),
        show (⟨m - (L_I + K_conn + L_cov), by omega⟩ : Fin (K_conn + 1)) = 0 from
          Fin.ext (by dsimp; omega),
        hPcov_last, hP2_0]
    · simp only [show ¬ m ≤ L_I by omega, show ¬ m < L_I + K_conn by omega, h3, ↓reduceDIte]
  refine ⟨g, fun a b hab ↦ ?_, fun j ↦ ?_,
    by simp only [g, Nat.zero_le, ↓reduceDIte]; exact hPabs_0, fun j hj ↦ ?_, ?_⟩
  · rcases lt_trichotomy a.val b.val with h | h | h
    · exact (hlt_ne a b h hab).elim
    · exact Fin.ext h
    · exact (hlt_ne b a h hab.symm).elim
  · by_cases h1 : j.val ≤ L_I
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hm1 j h1)))
    · by_cases h2 : j.val < L_I + K_conn
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hm2 j h1 h2)))
      · by_cases h3 : j.val ≤ L_I + K_conn + L_cov
        · exact mem_union_left _ (mem_union_right _ (hm3 j h2 h3))
        · exact mem_union_right _ (hm4 j h3)
  · by_cases h1 : j < L_I
    · simp only [g, show j ≤ L_I by omega, show j + 1 ≤ L_I by omega, ↓reduceDIte]
      exact hPabs_adj ⟨j, h1⟩
    · by_cases h2 : j < L_I + K_conn
      · rw [hg_P1 j (by omega) (by omega) (by omega), hg_P1 (j + 1) hj (by omega) (by omega)]
        have hi := hP1_adj ⟨j - L_I, by omega⟩
        rw [show L_I + (j - L_I) = j by omega] at hi
        convert hi using 1
        · rfl
        · exact congrArg P₁ (Fin.ext (by dsimp; omega))
      · by_cases h3 : j < L_I + K_conn + L_cov
        · simp only [g, show ¬ j ≤ L_I by omega, show ¬ j + 1 ≤ L_I by omega,
            show ¬ j < L_I + K_conn by omega, show ¬ j + 1 < L_I + K_conn by omega,
            show j ≤ L_I + K_conn + L_cov by omega, show j + 1 ≤ L_I + K_conn + L_cov by omega,
            ↓reduceDIte]
          have hi := hPcov_adj ⟨j - (L_I + K_conn), by omega⟩
          rw [show L_I + K_conn + (j - (L_I + K_conn)) = j by omega] at hi
          convert hi using 1
          · rfl
          · exact congrArg P_cov (Fin.ext (by dsimp; omega))
        · rw [hg_P2 j (by omega) (by omega), hg_P2 (j + 1) hj (by omega)]
          have hi := hP2_adj ⟨j - (L_I + K_conn + L_cov), by omega⟩
          rw [show L_I + K_conn + L_cov + (j - (L_I + K_conn + L_cov)) = j by omega] at hi
          convert hi using 1
          · rfl
          · exact congrArg P₂ (Fin.ext (by dsimp; omega))
  · rw [hg_P2 (L_tot - 1) (by omega) (by omega)]
    have hi := hP2_adj ⟨K_conn - 1, by omega⟩
    rw [show L_I + K_conn + L_cov + (K_conn - 1) = L_tot - 1 by omega,
      show (⟨K_conn - 1, by omega⟩ : Fin K_conn).succ = Fin.last K_conn from
        Fin.ext (by dsimp; omega), hP2_last] at hi
    convert hi using 1
    exact congrArg P₂ (Fin.ext (by dsimp; omega))

/-- Unified absorber-to-open-map completion for both Hamilton cycles (`E_extra = ∅`) and
Hamilton paths (`E_extra = {y}`). -/
private lemma complete_fourPiece_from_absorber {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ν τ η δ : ℝ} {L_I t L_min L_tot : ℕ}
    (hD : D.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1) (hδ0 : 0 < δ) (hδ_q : δ ≤ 1 / 4)
    (hcov_inst : ∀ (F : Finset V),
      (#F : ℝ) ≤ min (ν / 4) (η / 4) * (Fintype.card V : ℝ) →
      ∀ {u v : V}, u ∉ F → v ∉ F → u ≠ v →
      ∀ {L : ℕ}, L_min ≤ L → ((L : ℝ) + 1) ≤ (1 - δ) * (#(univ \ F) : ℝ) →
      ∀ dirs : Fin L → Bool,
        ∃ f : (orientedPath L dirs).Copy D,
          f 0 = u ∧ f (Fin.last L) = v ∧ ∀ i : Fin (L + 1), f i ∉ F)
    (ht_LI : t ≤ L_I) (ht_lb : 2 * δ * (Fintype.card V : ℝ) ≤ (t : ℝ))
    (hK_ub : (Nat.ceil (2 / ν ^ 3) : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 4)
    (hF_nu : (L_I : ℝ) + 2 * (Nat.ceil (2 / ν ^ 3) : ℝ) + 3 ≤ (ν ^ 2 / 8) * (Fintype.card V : ℝ))
    (hF_tau : (L_I : ℝ) + 2 * (Nat.ceil (2 / ν ^ 3) : ℝ) + 6 ≤ (1 - 4 * τ) * (Fintype.card V : ℝ))
    {S_abs E_extra : Finset V} {v₀ v_end v_last : V} (dirsFn : ℕ → Bool)
    (hSabs_card : #S_abs = L_I + 1 - t) (hE_le : #E_extra ≤ 1)
    (hE_disj : Disjoint E_extra S_abs)
    (hLtot_eq : L_tot + #E_extra = Fintype.card V)
    (hL_sum_le : L_I + 2 * Nat.ceil (2 / ν ^ 3) + L_min ≤ L_tot)
    (hLI_space : L_I + #E_extra + 3 ≤ Fintype.card V)
    (hvend_mem : v_end ∈ S_abs) (hvlast_mem : v_last ∈ S_abs ∪ E_extra)
    (habs_act : ∀ U : Finset V, Disjoint U S_abs → Disjoint U E_extra → #U = t →
      ∃ f : Fin (L_I + 1) → V,
        Function.Injective f ∧ f 0 = v₀ ∧ f (Fin.last L_I) = v_end ∧
        univ.image f = S_abs ∪ U ∧
        ∀ i : Fin L_I, dirAdj D (dirsFn i.val) (f i.castSucc) (f i.succ)) :
    ∃ g : Fin L_tot → V,
      Function.Injective g ∧ (∀ j : Fin L_tot, g j ∉ E_extra) ∧
      g ⟨0, by have := Nat.ceil_pos.mpr (by positivity : 0 < 2 / ν ^ 3); omega⟩ = v₀ ∧
      (∀ (j : ℕ) (hj : j + 1 < L_tot),
        dirAdj D (dirsFn j) (g ⟨j, by omega⟩) (g ⟨j + 1, hj⟩)) ∧
      dirAdj D (dirsFn (L_tot - 1))
        (g ⟨L_tot - 1, by have := Nat.ceil_pos.mpr (by positivity : 0 < 2 / ν ^ 3); omega⟩)
        v_last := by
  set n : ℕ := Fintype.card V
  set K_conn : ℕ := Nat.ceil (2 / ν ^ 3)
  have hK1 : 1 ≤ K_conn := Nat.ceil_pos.mpr (by positivity)
  set L_cov : ℕ := L_tot - L_I - 2 * K_conn
  have hsum : L_I + 2 * K_conn + L_cov = L_tot := by omega
  set SE : Finset V := S_abs ∪ E_extra
  have hSE_card : #SE = L_I + 1 - t + #E_extra := by
    rw [card_union_of_disjoint hE_disj.symm, hSabs_card]
  have hvend_SE : v_end ∈ SE := mem_union_left E_extra hvend_mem
  have hcomp_card : 1 < #(univ \ SE) := by
    rw [card_sdiff_of_subset (subset_univ SE), card_univ, hSE_card]; omega
  obtain ⟨w_start, hw_st_mem, w_end, hw_end_mem, hw_ne⟩ := one_lt_card.mp hcomp_card
  have hw_st_not : w_start ∉ SE := (mem_sdiff.mp hw_st_mem).2
  have hw_end_not : w_end ∉ SE := (mem_sdiff.mp hw_end_mem).2
  have hvend_ne_wst : v_end ≠ w_start := fun h ↦ hw_st_not (h ▸ hvend_SE)
  have hwend_ne_vlast : w_end ≠ v_last := fun h ↦ hw_end_not (h ▸ hvlast_mem)
  -- Connector `P₁` from `v_end` to `w_start`.
  let F₁ : Finset V := insert w_end (SE.erase v_end)
  have hF1_card : (#F₁ : ℝ) ≤ (L_I : ℝ) + 2 := by
    have h1 : #F₁ ≤ #SE := by
      have h2 := card_insert_le w_end (SE.erase v_end)
      rw [card_erase_of_mem hvend_SE] at h2
      have : 1 ≤ #SE := card_pos.mpr ⟨v_end, hvend_SE⟩
      change #(insert w_end (SE.erase v_end)) ≤ #SE; omega
    exact_mod_cast (show #F₁ ≤ L_I + 2 by omega)
  let dirs₁ : Fin K_conn → Bool := fun i ↦ dirsFn (L_I + i.val)
  obtain ⟨P₁, hP1_inj, hP1_av, hP1_0, hP1_last, hP1_adj⟩ :=
    exists_orientedPath_between_avoiding_of_isRobustOutExpander hD hdeg hν0 hν4 hντ hτη hντη h4τ
      (F := F₁) (x := v_end) (y := w_start) (by linarith) (by linarith)
      (by simp [F₁, show v_end ≠ w_end from fun h ↦ hw_end_not (h ▸ hvend_SE)])
      (by simp [F₁, hw_ne, hw_st_not]) hvend_ne_wst le_rfl hK_ub dirs₁
  set I₁ : Finset V := (univ.image P₁) \ {v_end, w_start}
  have hI1 := interior_spec hK1 hP1_inj hP1_0 hP1_last hvend_ne_wst
  have hI1_card : #I₁ = K_conn - 1 := hI1.1
  have hwst_not_I1 : w_start ∉ I₁ := hI1.2.2.1
  have hI1_disj_SE : Disjoint I₁ SE := disjoint_left.mpr fun v hv hvSE ↦ by
    obtain ⟨i, rfl, hne1, _⟩ := hI1.2.2.2.2 v hv
    exact hP1_av i (mem_insert_of_mem (mem_erase.mpr ⟨hne1, hvSE⟩))
  have hwend_not_I1 : w_end ∉ I₁ := fun hv ↦ by
    obtain ⟨i, hi, _, _⟩ := hI1.2.2.2.2 w_end hv
    exact hP1_av i (by change P₁ i ∈ insert w_end _; rw [hi]; exact mem_insert_self w_end _)
  -- Connector `P₂` from `w_end` to `v_last`.
  let F₂ : Finset V := insert w_start (SE.erase v_last) ∪ I₁
  have hF2_card : (#F₂ : ℝ) ≤ (L_I : ℝ) + (K_conn : ℝ) + 2 := by
    have h1 : #F₂ ≤ #SE + #I₁ := by
      have h2 := card_union_le (insert w_start (SE.erase v_last)) I₁
      have h3 := card_insert_le w_start (SE.erase v_last)
      rw [card_erase_of_mem hvlast_mem] at h3
      have : 1 ≤ #SE := card_pos.mpr ⟨v_last, hvlast_mem⟩
      change #(insert w_start (SE.erase v_last) ∪ I₁) ≤ #SE + #I₁; omega
    exact_mod_cast (show #F₂ ≤ L_I + K_conn + 2 by omega)
  let dirs₂ : Fin K_conn → Bool := fun i ↦ dirsFn (L_I + K_conn + L_cov + i.val)
  obtain ⟨P₂, hP2_inj, hP2_av, hP2_0, hP2_last, hP2_adj⟩ :=
    exists_orientedPath_between_avoiding_of_isRobustOutExpander hD hdeg hν0 hν4 hντ hτη hντη h4τ
      (F := F₂) (x := w_end) (y := v_last) (by linarith) (by linarith)
      (by simp [F₂, hw_ne.symm, hw_end_not, hwend_not_I1])
      (by simp [F₂, show v_last ≠ w_start from fun h ↦ hw_st_not (h ▸ hvlast_mem),
        disjoint_right.mp hI1_disj_SE hvlast_mem])
      hwend_ne_vlast le_rfl hK_ub dirs₂
  set I₂ : Finset V := (univ.image P₂) \ {w_end, v_last}
  have hI2 := interior_spec hK1 hP2_inj hP2_0 hP2_last hwend_ne_vlast
  have hI2_card : #I₂ = K_conn - 1 := hI2.1
  have hwend_not_I2 : w_end ∉ I₂ := hI2.2.1
  have hI2_disj_SE : Disjoint I₂ SE := disjoint_left.mpr fun v hv hvSE ↦ by
    obtain ⟨i, rfl, _, hne2⟩ := hI2.2.2.2.2 v hv
    exact hP2_av i (mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨hne2, hvSE⟩)))
  have hI2_disj_I1 : Disjoint I₂ I₁ := disjoint_left.mpr fun v hv hv1 ↦ by
    obtain ⟨i, rfl, _, _⟩ := hI2.2.2.2.2 v hv; exact hP2_av i (mem_union_right _ hv1)
  have hwst_not_I2 : w_start ∉ I₂ := fun hv ↦ by
    obtain ⟨i, hi, _, _⟩ := hI2.2.2.2.2 w_start hv
    exact hP2_av i (mem_union_left _ (by rw [hi]; exact mem_insert_self w_start _))
  -- Almost-spanning cover `P_cov` from `w_start` to `w_end` avoiding `F_cov = SE ∪ I₁ ∪ I₂`.
  let F_cov : Finset V := SE ∪ I₁ ∪ I₂
  have hFcov_card : #F_cov = L_I + 2 * K_conn - 1 + #E_extra - t := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hI2_disj_SE.symm, hI2_disj_I1.symm⟩),
      card_union_of_disjoint hI1_disj_SE.symm, hSE_card, hI1_card, hI2_card]; omega
  have hFcov_ub : (#F_cov : ℝ) ≤ min (ν / 4) (η / 4) * (n : ℝ) := by
    rw [min_eq_left (by linarith : ν / 4 ≤ η / 4)]
    have h1 : (#F_cov : ℝ) ≤ (L_I : ℝ) + 2 * (K_conn : ℝ) + 3 := by
      exact_mod_cast (show #F_cov ≤ L_I + 2 * K_conn + 3 by omega)
    have h2 : (ν ^ 2 / 8) * (n : ℝ) ≤ (ν / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hν0, hν4]) (Nat.cast_nonneg n)
    linarith only [h1, hF_nu, h2]
  have hcomp_Fcov : #(univ \ F_cov) = L_cov + 1 + t := by
    rw [card_sdiff_of_subset (subset_univ F_cov), card_univ]; omega
  have hLcov_hi : ((L_cov : ℝ) + 1) ≤ (1 - δ) * (#(univ \ F_cov) : ℝ) := by
    rw [hcomp_Fcov]; push_cast
    have hL1_le : (L_cov : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : L_cov + 1 ≤ n)
    nlinarith only [hδ0, hδ_q, ht_lb, hL1_le]
  let dirs_cov : Fin L_cov → Bool := fun i ↦ dirsFn (L_I + K_conn + i.val)
  obtain ⟨P_cov, hPcov_0, hPcov_last, hPcov_av⟩ :=
    hcov_inst F_cov hFcov_ub
      (by simp [F_cov, hw_st_not, hwst_not_I1, hwst_not_I2])
      (by simp [F_cov, hw_end_not, hwend_not_I1, hwend_not_I2])
      hw_ne (by omega : L_min ≤ L_cov) hLcov_hi dirs_cov
  -- Leftover set `U`, absorber activation, and 4-piece assembly.
  set Img_cov : Finset V := univ.image P_cov
  have hImg_disj_F : Disjoint Img_cov F_cov := disjoint_left.mpr fun v hv ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact hPcov_av i
  have hImg_card : #Img_cov = L_cov + 1 := by
    rw [card_image_of_injective univ P_cov.injective, card_univ, Fintype.card_fin]
  let U : Finset V := univ \ (F_cov ∪ Img_cov)
  have hU_card : #U = t := by
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hImg_disj_F.symm,
      card_univ, hFcov_card, hImg_card]; omega
  have hU_disj_F : Disjoint U F_cov := disjoint_sdiff_self_left.mono_right subset_union_left
  have hU_disj_Img : Disjoint U Img_cov := disjoint_sdiff_self_left.mono_right subset_union_right
  have hU_disj_SE : Disjoint U SE :=
    hU_disj_F.mono_right (subset_union_left.trans subset_union_left)
  have hU_disj_S : Disjoint U S_abs := hU_disj_SE.mono_right subset_union_left
  have hU_disj_E : Disjoint U E_extra := hU_disj_SE.mono_right subset_union_right
  have hU_disj_I1 : Disjoint U I₁ :=
    hU_disj_F.mono_right (subset_union_right.trans subset_union_left)
  have hU_disj_I2 : Disjoint U I₂ := hU_disj_F.mono_right subset_union_right
  have hI1_disj_S : Disjoint I₁ S_abs := hI1_disj_SE.mono_right subset_union_left
  have hI2_disj_S : Disjoint I₂ S_abs := hI2_disj_SE.mono_right subset_union_left
  have hImg_disj_SE : Disjoint Img_cov SE :=
    hImg_disj_F.mono_right (subset_union_left.trans subset_union_left)
  obtain ⟨P_abs, hPabs_inj, hPabs_0, hPabs_last, hPabs_img, hPabs_adj⟩ :=
    habs_act U hU_disj_S hU_disj_E hU_card
  have hd_abs_cov : Disjoint (univ.image P_abs) Img_cov := by
    rw [hPabs_img]
    exact disjoint_union_left.mpr ⟨(hImg_disj_SE.mono_right subset_union_left).symm, hU_disj_Img⟩
  obtain ⟨g, hg_inj, hg_mem, hg0, hg_step, hg_last⟩ :=
    fourPieceOpenMap hK1 hsum dirsFn P_abs hPabs_inj hPabs_0 hPabs_last hPabs_adj
      P₁ hP1_inj hP1_0 hP1_last hP1_adj P_cov P_cov.injective hPcov_0 hPcov_last
      (fun i ↦ orientedPath_copy_dirAdj P_cov i) P₂ hP2_inj hP2_0 hP2_last hP2_adj
      hvend_ne_wst hwend_ne_vlast
      (by rw [hPabs_img]; exact disjoint_union_left.mpr ⟨hI1_disj_S.symm, hU_disj_I1⟩)
      hd_abs_cov
      (by rw [hPabs_img]; exact disjoint_union_left.mpr ⟨hI2_disj_S.symm, hU_disj_I2⟩)
      (hImg_disj_F.mono_right (subset_union_right.trans subset_union_left)).symm
      hI2_disj_I1.symm (hImg_disj_F.mono_right subset_union_right)
  refine ⟨g, hg_inj, fun j hjE ↦ ?_, hg0, hg_step, hg_last⟩
  have hm := hg_mem j; rw [hPabs_img] at hm; simp only [mem_union] at hm
  rcases hm with (((h | h) | h) | h) | h
  · exact disjoint_left.mp hE_disj hjE h
  · exact disjoint_right.mp hU_disj_E hjE h
  · exact disjoint_left.mp hI1_disj_SE h (mem_union_right S_abs hjE)
  · exact disjoint_left.mp hImg_disj_SE h (mem_union_right S_abs hjE)
  · exact disjoint_left.mp hI2_disj_SE h (mem_union_right S_abs hjE)

private lemma orientedCycle_copy_of_openMap {V : Type*} {D : Digraph V} {n : ℕ} (hn3 : 3 ≤ n)
    (dirs : ZMod n → Bool) (x_C : ZMod n) {v_G : V} (g : Fin n → V) (hg_inj : Function.Injective g)
    (hg0 : g ⟨0, by omega⟩ = v_G)
    (hg_step : ∀ (j : ℕ) (hj : j + 1 < n),
      dirAdj D (dirs (x_C + (j : ZMod n))) (g ⟨j, by omega⟩) (g ⟨j + 1, hj⟩))
    (hg_wrap : dirAdj D (dirs (x_C + ((n - 1 : ℕ) : ZMod n))) (g ⟨n - 1, by omega⟩) v_G) :
    ∃ f : (orientedCycle n dirs).Copy D, f x_C = v_G := by
  have : NeZero n := ⟨by omega⟩
  let fFun : ZMod n → V := fun z ↦ g ⟨(z - x_C).val, ZMod.val_lt _⟩
  have hf_inj : Function.Injective fFun := fun z₁ z₂ h ↦
    sub_left_inj.mp (ZMod.val_injective n (congrArg Fin.val (hg_inj h)))
  have hf_step : ∀ z : ZMod n, dirAdj D (dirs z) (fFun z) (fFun (z + 1)) := fun z ↦ by
    set j : ℕ := (z - x_C).val
    have hj_lt : j < n := ZMod.val_lt _
    have hz_eq : x_C + (j : ZMod n) = z := by dsimp [j]; rw [ZMod.natCast_zmod_val]; ring
    have hj1 : (z + 1 - x_C).val = (j + 1) % n := by
      rw [show z + 1 - x_C = (z - x_C) + 1 by ring, zmod_add_one_val]
    have hf1 : fFun (z + 1) = g ⟨(j + 1) % n, Nat.mod_lt _ (by omega)⟩ := congrArg g (Fin.ext hj1)
    rw [show fFun z = g ⟨j, hj_lt⟩ from rfl, hf1, ← hz_eq]
    by_cases hlt : j + 1 < n
    · rw [show (⟨(j + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j + 1, hlt⟩ from
        Fin.ext (Nat.mod_eq_of_lt hlt)]
      exact hg_step j hlt
    · have hj_eq : j = n - 1 := by omega
      have hfin0 : (⟨(j + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [show j + 1 = n by omega, Nat.mod_self])
      rw [hfin0, hg0, show (⟨j, hj_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext hj_eq, hj_eq]
      exact hg_wrap
  refine ⟨⟨⟨fFun, fun {a b} hab ↦ ?_⟩, hf_inj⟩, ?_⟩
  · rw [orientedCycle_adj] at hab
    rcases hab with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · simpa [dirAdj, hd] using hf_step a
    · simpa [dirAdj, hd] using hf_step b
  · change g ⟨(x_C - x_C).val, ZMod.val_lt _⟩ = v_G
    rw [show (⟨(x_C - x_C).val, ZMod.val_lt _⟩ : Fin n) = ⟨0, by omega⟩ from by ext; simp, hg0]

private lemma orientedPath_of_openMap {V : Type*} {D : Digraph V} {L_tot : ℕ} (hL : 1 ≤ L_tot)
    (dirs : Fin L_tot → Bool) {x y : V} (g : Fin L_tot → V) (hg_inj : Function.Injective g)
    (hy_not : ∀ j : Fin L_tot, g j ≠ y) (hg0 : g ⟨0, by omega⟩ = x)
    (hg_step : ∀ (j : ℕ) (hj : j + 1 < L_tot),
      dirAdj D (dirs ⟨j, by omega⟩) (g ⟨j, by omega⟩) (g ⟨j + 1, hj⟩))
    (hg_last : dirAdj D (dirs ⟨L_tot - 1, by omega⟩) (g ⟨L_tot - 1, by omega⟩) y) :
    D.ContainsOrientedPathFromTo dirs x y := by
  let fFun : Fin (L_tot + 1) → V := fun i ↦ if h : i.val < L_tot then g ⟨i.val, h⟩ else y
  have hf_inj : Function.Injective fFun := fun a b hab ↦ by
    dsimp only [fFun] at hab
    by_cases ha : a.val < L_tot <;> by_cases hb : b.val < L_tot
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (hg_inj hab))
    · simp only [ha, hb, ↓reduceDIte] at hab; exact (hy_not _ hab).elim
    · simp only [ha, hb, ↓reduceDIte] at hab; exact (hy_not _ hab.symm).elim
    · exact Fin.ext (by omega)
  have hf_step : ∀ j : Fin L_tot, dirAdj D (dirs j) (fFun j.castSucc) (fFun j.succ) := fun j ↦ by
    rw [show fFun j.castSucc = g j by simp only [fFun, Fin.val_castSucc, j.isLt, ↓reduceDIte]]
    by_cases hlt : j.val + 1 < L_tot
    · rw [show fFun j.succ = g ⟨j.val + 1, hlt⟩ by simp only [fFun, Fin.val_succ, hlt, ↓reduceDIte]]
      exact hg_step j.val hlt
    · have hj_eq : j.val = L_tot - 1 := by omega
      rw [show fFun j.succ = y by simp only [fFun, Fin.val_succ, hlt, ↓reduceDIte],
        show j = ⟨L_tot - 1, by omega⟩ from Fin.ext hj_eq]
      exact hg_last
  refine ⟨⟨⟨fFun, fun {a b} hab ↦ ?_⟩, hf_inj⟩, ?_, ?_⟩
  · rw [orientedPath_adj] at hab
    rcases hab with ⟨ha, hba, hd⟩ | ⟨hb, hab', hd⟩
    · have h := hf_step ⟨a.val, ha⟩
      rw [show (⟨a.val, ha⟩ : Fin L_tot).castSucc = a from Fin.ext rfl,
        show (⟨a.val, ha⟩ : Fin L_tot).succ = b from Fin.ext hba.symm] at h
      simpa [dirAdj, hd] using h
    · have h := hf_step ⟨b.val, hb⟩
      rw [show (⟨b.val, hb⟩ : Fin L_tot).castSucc = b from Fin.ext rfl,
        show (⟨b.val, hb⟩ : Fin L_tot).succ = a from Fin.ext hab'.symm] at h
      simpa [dirAdj, hd] using h
  · change fFun 0 = x
    simp only [fFun, Fin.val_zero, show 0 < L_tot by omega, ↓reduceDIte]; exact hg0
  · change fFun (Fin.last L_tot) = y; simp [fFun]

/-- Shared threshold choice `n₀` for both Hamilton cycle (`sub = 0`) and Hamilton path (`sub = 1`).
-/
private lemma exists_hamilton_n0 {ν τ η c_LI α_abs δ : ℝ} {n_abs n_cov L_min K_conn sub : ℕ}
    (hsub : sub ≤ 1) (hν0 : 0 < ν) (hη0 : 0 < η) (h4τ : 4 * τ < 1) (hc_pos : 0 < c_LI)
    (hc_q : c_LI ≤ 1 / 4) (hc_tau : c_LI ≤ (1 - 4 * τ) / 4) (hc_nu2 : c_LI ≤ ν ^ 2 / 64)
    (hα_abs : 0 < α_abs) (hδ0 : 0 < δ) (hδ_α : 2 * δ ≤ α_abs / 4) (hδ_c : 2 * δ ≤ c_LI / 8) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ n_abs + sub ≤ n₀ ∧ n_cov ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        let L_I : ℕ := Nat.floor (c_LI * ((n - sub : ℕ) : ℝ));
        let t : ℕ := Nat.ceil (2 * δ * (n : ℝ));
        (1 : ℝ) ≤ (ν / 4) * (n : ℝ) ∧
        (1 : ℝ) ≤ (1 / 2) * (n : ℝ) ∧
        (1 : ℝ) ≤ (η / 2) * (n : ℝ) ∧
        (c_LI / 2) * ((n - sub : ℕ) : ℝ) ≤ (L_I : ℝ) ∧
        (L_I : ℝ) ≤ c_LI * ((n - sub : ℕ) : ℝ) ∧
        1 ≤ t ∧ (t : ℝ) ≤ α_abs * ((n - sub : ℕ) : ℝ) ∧ t ≤ L_I ∧
        (K_conn : ℝ) ≤ ν ^ 3 * (n : ℝ) / 4 ∧
        (L_I : ℝ) + 2 * (K_conn : ℝ) + 3 ≤ (ν ^ 2 / 8) * (n : ℝ) ∧
        (L_I : ℝ) + 2 * (K_conn : ℝ) + 6 ≤ (1 - 4 * τ) * (n : ℝ) ∧
        L_I + 2 * K_conn + L_min ≤ n - sub ∧ L_I + sub + 3 ≤ n := by
  have h14τ : 0 < 1 - 4 * τ := sub_pos.mpr h4τ
  let B : ℝ := max (max (4 / ν) (2 / η)) (max (8 / c_LI) (max (4 / α_abs)
    (max (4 * (K_conn : ℝ) / ν ^ 3)
      (max ((2 * (K_conn : ℝ) + 3) / (ν ^ 2 / 16)) ((2 * (K_conn : ℝ) + 6) / ((1 - 4 * τ) / 2))))))
  let n₀ : ℕ :=
    max 10 (max (n_abs + sub) (max n_cov (max (2 * (L_min + 2 * K_conn + 4)) (Nat.ceil B + 1))))
  refine ⟨n₀, by omega, by omega, by omega, fun n hn ↦ ?_⟩
  intro L_I t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_ge : (n : ℝ) / 2 ≤ ((n - sub : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 2 * ((n - sub : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - sub))
    linarith only [this]
  have hn1_le : ((n - sub : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n sub)
  have hBn : B < (n : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil B + 1 ≤ n)
    linarith only [h1, h2]
  simp only [B, max_lt_iff] at hBn
  obtain ⟨⟨hB0a', hB0b'⟩, hB1', hB2', hB3', hB4', hB5'⟩ := hBn
  have hB0a : 4 ≤ (n : ℝ) * ν := (div_le_iff₀ hν0).mp hB0a'.le
  have hB0b : 2 ≤ (n : ℝ) * η := (div_le_iff₀ hη0).mp hB0b'.le
  have hB1 : 8 ≤ c_LI * (n : ℝ) := ((div_le_iff₀ hc_pos).mp hB1'.le).trans_eq (mul_comm _ _)
  have hB2 : 4 ≤ α_abs * (n : ℝ) := ((div_le_iff₀ hα_abs).mp hB2'.le).trans_eq (mul_comm _ _)
  have hB3 : 4 * (K_conn : ℝ) ≤ (n : ℝ) * ν ^ 3 :=
    (div_le_iff₀ (by positivity : 0 < ν ^ 3)).mp hB3'.le
  have hB4 : 2 * (K_conn : ℝ) + 3 ≤ (n : ℝ) * (ν ^ 2 / 16) :=
    (div_le_iff₀ (by positivity : 0 < ν ^ 2 / 16)).mp hB4'.le
  have hB5 : 2 * (K_conn : ℝ) + 6 ≤ (n : ℝ) * ((1 - 4 * τ) / 2) :=
    (div_le_iff₀ (by positivity : 0 < (1 - 4 * τ) / 2)).mp hB5'.le
  have hLI_ub : (L_I : ℝ) ≤ c_LI * ((n - sub : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have hLI_ub_n : (L_I : ℝ) ≤ c_LI * (n : ℝ) :=
    hLI_ub.trans (mul_le_mul_of_nonneg_left hn1_le hc_pos.le)
  have hc_half : (c_LI / 2) * (n : ℝ) ≤ c_LI * ((n - sub : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hn1_ge hc_pos.le; linarith only [this]
  have hLI_lb : (c_LI / 2) * ((n - sub : ℕ) : ℝ) ≤ (L_I : ℝ) := by
    have := Nat.lt_floor_add_one (c_LI * ((n - sub : ℕ) : ℝ)); linarith only [hB1, hc_half, this]
  have ht_lt : (t : ℝ) < 2 * δ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht_α : (t : ℝ) ≤ α_abs * ((n - sub : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hδ_α hn_pos.le
    have h2 := mul_le_mul_of_nonneg_left hn1_ge hα_abs.le
    linarith only [ht_lt, hB2, h1, h2]
  have ht_LI : t ≤ L_I := Nat.cast_le (α := ℝ).mp (by
    have h1 := mul_le_mul_of_nonneg_right hδ_c hn_pos.le
    have h2 := mul_le_mul_of_nonneg_left hn1_ge (half_pos hc_pos).le
    linarith only [ht_lt, hB1, hLI_lb, h1, h2])
  have hLI_nu2 : (L_I : ℝ) ≤ (ν ^ 2 / 64) * (n : ℝ) :=
    hLI_ub_n.trans (mul_le_mul_of_nonneg_right hc_nu2 hn_pos.le)
  have hLI_tau : (L_I : ℝ) ≤ ((1 - 4 * τ) / 4) * (n : ℝ) :=
    hLI_ub_n.trans (mul_le_mul_of_nonneg_right hc_tau hn_pos.le)
  have hLI_q : (L_I : ℝ) ≤ (1 / 4) * (n : ℝ) :=
    hLI_ub_n.trans (mul_le_mul_of_nonneg_right hc_q hn_pos.le)
  have hF_nu : (L_I : ℝ) + 2 * (K_conn : ℝ) + 3 ≤ (ν ^ 2 / 8) * (n : ℝ) := by
    have hnn : 0 ≤ ν ^ 2 * (n : ℝ) := by positivity
    linarith only [hLI_nu2, hB4, hnn]
  have hF_tau : (L_I : ℝ) + 2 * (K_conn : ℝ) + 6 ≤ (1 - 4 * τ) * (n : ℝ) := by
    have hnn : 0 ≤ (1 - 4 * τ) * (n : ℝ) := mul_nonneg h14τ.le hn_pos.le
    linarith only [hLI_tau, hB5, hnn]
  have hL_sum : L_I + 2 * K_conn + L_min ≤ n - sub := by
    have htot : L_I + 2 * K_conn + L_min + sub ≤ n := Nat.cast_le (α := ℝ).mp (by
      have h2 : (2 * (L_min + 2 * K_conn + 4) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 2 * (L_min + 2 * K_conn + 4) ≤ n)
      have hs : (sub : ℝ) ≤ 1 := by exact_mod_cast hsub
      push_cast; linarith only [hLI_q, h2, hs])
    omega
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10 ≤ n)
  have hs1 : (sub : ℝ) ≤ 1 := by exact_mod_cast hsub
  exact ⟨by linarith only [hB0a], by linarith only [hn10], by linarith only [hB0b],
    hLI_lb, hLI_ub, Nat.ceil_pos.mpr (by positivity), ht_α, ht_LI, by linarith only [hB3],
    hF_nu, hF_tau, hL_sum, Nat.cast_le (α := ℝ).mp (by push_cast; linarith only [hLI_q, hn10, hs1])⟩

end AssemblyHelpers

/-! ### Section 2: Vertex-Pinned and Standard Hamilton Oriented Cycles -/

section HamiltonCycle

/-- **Vertex-pinned Hamilton oriented cycle theorem**: for every `η > 0`, there exist
`τ₀ > 0`, `ν₀(τ) > 0`, and `n₀(τ, ν) ≥ 3` such that every robust `(ν, τ)`-out-expander `D` on
`n ≥ n₀` vertices with `δ^0(D) ≥ η * n`, every cycle orientation `dirs : ZMod n → Bool`, and
every pair of vertices `x_C : ZMod n` and `v_G : V`, admits a copy
`f : (orientedCycle n dirs).Copy D` with `f x_C = v_G`. -/
theorem exists_orientedCycle_copy_at_vertex_of_isRobustOutExpander.{u}
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 3 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ (dirs : ZMod (Fintype.card V) → Bool)
              (x_C : ZMod (Fintype.card V)) (v_G : V),
              ∃ f : (orientedCycle (Fintype.card V) dirs).Copy D, f x_C = v_G := by
  obtain ⟨τ_cov, hτ_cov, hcov⟩ :=
    exists_almostSpanning_orientedPath_between_avoiding_of_isRobustOutExpander.{u} hη
  let τ₀ : ℝ := min τ_cov (min (η / 3) (1 / 8))
  refine ⟨τ₀, lt_min hτ_cov (lt_min (by linarith) (by norm_num)), fun {τ} hτ0 hττ₀ ↦ ?_⟩
  have hτ_le_cov : τ ≤ τ_cov := hττ₀.trans (min_le_left _ _)
  have hτ_le_η3 : τ ≤ η / 3 := hττ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_le_8 : τ ≤ 1 / 8 := hττ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτη : 2 * τ < η := by linarith
  have h4τ : 4 * τ < 1 := by linarith
  refine ⟨τ / 2, half_pos hτ0, fun {ν} hν0 hνν₀ ↦ ?_⟩
  have hντ : ν ≤ τ := by linarith
  have hν4 : ν ≤ 1 / 4 := by linarith
  have hντη : ν ^ 2 / 2 < τ * η := by
    have h1 : ν ^ 2 ≤ τ ^ 2 := sq_le_sq' (by linarith) hντ
    have h2 : τ ^ 2 ≤ τ * (η / 3) := by rw [sq]; exact mul_le_mul_of_nonneg_left hτ_le_η3 hτ0.le
    linarith [mul_pos hτ0 hη]
  let c_LI : ℝ := min (ν ^ 3 / 16) ((1 - 4 * τ) / 4)
  have hc_pos : 0 < c_LI := lt_min (by positivity) (div_pos (sub_pos.mpr h4τ) (by norm_num))
  have hc_nu2 : c_LI ≤ ν ^ 2 / 64 := (min_le_left _ _).trans (by
    have h1 : ν ^ 3 ≤ (1 / 4) * ν ^ 2 := by
      calc ν ^ 3 = ν * ν ^ 2 := by ring
        _ ≤ (1 / 4) * ν ^ 2 := mul_le_mul_of_nonneg_right hν4 (sq_nonneg ν)
    linarith only [h1])
  obtain ⟨n_abs, α_abs, hα_abs, habs⟩ :=
    exists_orientedPath_absorber.{u} hν0 hν4 hντ hτη hντη h4τ (half_pos hc_pos)
  let δ : ℝ := min (α_abs / 8) (min (c_LI / 16) (1 / 4))
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hδ_q : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_α : 2 * δ ≤ α_abs / 4 := by
    have := min_le_left (α_abs / 8) (min (c_LI / 16) (1 / 4)); linarith
  have hδ_c : 2 * δ ≤ c_LI / 8 := by
    have := (min_le_right (α_abs / 8) (min (c_LI / 16) (1 / 4))).trans (min_le_left _ _); linarith
  obtain ⟨n_cov, L_min, _, _, hcov_inst⟩ :=
    hcov (ν := ν) (τ := τ) (δ := δ) hν0 hντ hτ_le_cov hδ0 (hδ_q.trans (by norm_num))
  obtain ⟨n₀, hn₀3, hn₀_abs, hn₀_cov, hn₀_spec⟩ :=
    exists_hamilton_n0 (sub := 0) (n_abs := n_abs) (n_cov := n_cov) (L_min := L_min)
      (K_conn := Nat.ceil (2 / ν ^ 3)) (by omega) hν0 hη h4τ hc_pos
      ((min_le_right _ _).trans (by linarith)) (min_le_right _ _) hc_nu2 hα_abs hδ0 hδ_α hδ_c
  refine ⟨n₀, hn₀3, fun {V} _ D hn₀ hD hdeg dirs x_C v_G ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  obtain ⟨_, _, _, hLI_lb, hLI_ub, ht1, ht_α, ht_LI, hK_ub, hF_nu, hF_tau, hL_sum_le, hLI3⟩ :=
    hn₀_spec n hn₀
  simp only [Nat.sub_zero, add_zero] at hLI_lb hLI_ub ht_α hL_sum_le hLI3
  set L_I : ℕ := Nat.floor (c_LI * (n : ℝ))
  set t : ℕ := Nat.ceil (2 * δ * (n : ℝ))
  let dirs_abs : Fin L_I → Bool := fun i ↦ dirs (x_C + (i.val : ZMod n))
  obtain ⟨S_abs, v_end, hSabs_card, hvG_mem, hvend_mem, _, habs_act⟩ :=
    habs D ((by omega : n_abs ≤ n₀).trans hn₀) (Or.inl hD) hdeg v_G L_I hLI_lb hLI_ub dirs_abs t
      ht1 ht_α
  obtain ⟨g, hg_inj, _, hg0, hg_step, hg_wrap⟩ :=
    complete_fourPiece_from_absorber hD hdeg hν0 hν4 hντ hτη hντη h4τ hδ0 hδ_q
      (fun F hF _ _ hu hv huv _ hL_lo hL_hi d ↦
        hcov_inst D F (hn₀_cov.trans hn₀) hD hdeg hF hu hv huv hL_lo hL_hi d)
      ht_LI (Nat.le_ceil _) hK_ub hF_nu hF_tau (S_abs := S_abs) (E_extra := ∅)
      (v₀ := v_G) (v_end := v_end) (v_last := v_G) (fun j ↦ dirs (x_C + (j : ZMod n)))
      hSabs_card (by simp) (disjoint_empty_left S_abs) (by simp [n]) hL_sum_le
      (by simpa using hLI3) hvend_mem (by simp [hvG_mem]) (fun U hUd _ hUc ↦ habs_act U hUd hUc)
  exact orientedCycle_copy_of_openMap (hn₀3.trans hn₀) dirs x_C g hg_inj hg0 hg_step hg_wrap

/-- **Vertex-pinned Hamilton oriented cycle theorem (general `IsOrientedCycle` form)**:
for every `η > 0`, there exist `τ₀ > 0`, `ν₀(τ) > 0`, and `n₀(τ, ν) ≥ 3` such that every
robust `(ν, τ)`-out-expander `D` on `V` with `n₀ ≤ |V|` and `δ^0(D) ≥ η * |V|`, every
oriented cycle `C` on `U` with `|U| = |V|`, and any vertices `x_C : U` and `v_G : V`, admits
a copy `f : C.Copy D` with `f x_C = v_G`. -/
theorem exists_isOrientedCycle_copy_at_vertex_of_isRobustOutExpander.{u, v}
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 3 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ {U : Type v} [Fintype U] (C : Digraph U),
              C.IsOrientedCycle → Fintype.card U = Fintype.card V →
              ∀ (x_C : U) (v_G : V), ∃ f : C.Copy D, f x_C = v_G := by
  obtain ⟨τ₀, hτ₀, h1⟩ := exists_orientedCycle_copy_at_vertex_of_isRobustOutExpander.{u} hη
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 hτ0 hττ₀
  refine ⟨ν₀, hν₀, fun {ν} hν0 hνν₀ ↦ ?_⟩
  obtain ⟨n₀, hn₀3, h3⟩ := h2 hν0 hνν₀
  refine ⟨n₀, hn₀3, fun {V} _ D hn₀ hD hdeg {U} _ C hC hcard x_C v_G ↦ ?_⟩
  classical
  obtain ⟨dirs, ⟨φ⟩⟩ := hC.exists_iso_orientedCycle
  have ⟨dirs', ⟨φ'⟩⟩ : ∃ dirs' : ZMod (Fintype.card V) → Bool,
      Nonempty (C.Iso (orientedCycle (Fintype.card V) dirs')) := by
    generalize hm : Fintype.card U = m at dirs φ hcard
    subst hcard; exact ⟨dirs, ⟨φ⟩⟩
  obtain ⟨f, hf⟩ := h3 D hn₀ hD hdeg dirs' (φ' x_C) v_G
  exact ⟨f.comp (Copy.ofIso φ'), by simpa using hf⟩

/-- **Taylor's Hamilton oriented cycle theorem**: for every `η > 0`, there exist `τ₀ > 0`,
`ν₀(τ) > 0`, and `n₀(τ, ν) ≥ 3` such that every robust `(ν, τ)`-out-expander `D` on `V` with
`n₀ ≤ |V|` and `δ^0(D) ≥ η * |V|` contains a copy of `orientedCycle |V| dirs` for every
orientation `dirs : ZMod |V| → Bool`. -/
theorem exists_orientedCycle_copy_of_isRobustOutExpander.{u}
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 3 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ dirs : ZMod (Fintype.card V) → Bool,
              (orientedCycle (Fintype.card V) dirs).ContainsCopy D := by
  obtain ⟨τ₀, hτ₀, h1⟩ := exists_orientedCycle_copy_at_vertex_of_isRobustOutExpander.{u} hη
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 hτ0 hττ₀
  refine ⟨ν₀, hν₀, fun {ν} hν0 hνν₀ ↦ ?_⟩
  obtain ⟨n₀, hn₀3, h3⟩ := h2 hν0 hνν₀
  refine ⟨n₀, hn₀3, fun {V} _ D hn₀ hD hdeg dirs ↦ ?_⟩
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨f, _⟩ := h3 D hn₀ hD hdeg dirs 0 (Classical.arbitrary V)
  exact ⟨f⟩

/-- **Taylor's Hamilton oriented cycle theorem (general `IsOrientedCycle` form)**:
for every `η > 0`, there exist `τ₀ > 0`, `ν₀(τ) > 0`, and `n₀(τ, ν) ≥ 3` such that every
robust `(ν, τ)`-out-expander `D` on `V` with `n₀ ≤ |V|` and `δ^0(D) ≥ η * |V|` contains a copy
of every oriented cycle `C` on `U` with `|U| = |V|`. -/
theorem exists_isOrientedCycle_copy_of_isRobustOutExpander.{u, v}
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 3 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ {U : Type v} [Fintype U] (C : Digraph U),
              C.IsOrientedCycle → Fintype.card U = Fintype.card V → C.ContainsCopy D := by
  obtain ⟨τ₀, hτ₀, h1⟩ := exists_isOrientedCycle_copy_at_vertex_of_isRobustOutExpander.{u, v} hη
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 hτ0 hττ₀
  refine ⟨ν₀, hν₀, fun {ν} hν0 hνν₀ ↦ ?_⟩
  obtain ⟨n₀, hn₀3, h3⟩ := h2 hν0 hνν₀
  refine ⟨n₀, hn₀3, fun {V} _ D hn₀ hD hdeg {U} _ C hC hcard ↦ ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨f, _⟩ := h3 D hn₀ hD hdeg C hC hcard (Classical.arbitrary U) (Classical.arbitrary V)
  exact ⟨f⟩

end HamiltonCycle

/-! ### Section 3: Universal Hamilton-Connectivity -/

section HamiltonConnected

/-- **Universal Hamilton-connectivity for robust out-expanders**: for every `η > 0`, there exist
`τ₀ > 0`, `ν₀(τ) > 0`, and `n₀(τ, ν) ≥ 2` such that every robust `(ν, τ)`-out-expander `D` on
`n ≥ n₀` vertices with `δ^0(D) ≥ η * n`, every pair of distinct vertices `x ≠ y : V`, and every
orientation `dirs : Fin (n - 1) → Bool`, satisfies `D.ContainsOrientedPathFromTo dirs x y`. -/
theorem exists_hamilton_orientedPath_between_of_isRobustOutExpander.{u}
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 2 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ {x y : V}, x ≠ y → ∀ (dirs : Fin (Fintype.card V - 1) → Bool),
              D.ContainsOrientedPathFromTo dirs x y := by
  obtain ⟨τ_cov, hτ_cov, hcov⟩ :=
    exists_almostSpanning_orientedPath_between_avoiding_of_isRobustOutExpander.{u} hη
  let τ₀ : ℝ := min τ_cov (min (η / 9) (1 / 9))
  refine ⟨τ₀, lt_min hτ_cov (lt_min (by linarith) (by norm_num)), fun {τ} hτ0 hττ₀ ↦ ?_⟩
  have hτ_le_cov : τ ≤ τ_cov := hττ₀.trans (min_le_left _ _)
  have hτ_le_η9 : τ ≤ η / 9 := hττ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_le_9 : τ ≤ 1 / 9 := hττ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτη : 2 * τ < η := by linarith
  have h4τ : 4 * τ < 1 := by linarith
  have hτη' : 2 * (2 * τ) < η / 2 := by linarith
  have h4τ' : 4 * (2 * τ) < 1 := by linarith
  refine ⟨τ / 2, half_pos hτ0, fun {ν} hν0 hνν₀ ↦ ?_⟩
  have hντ : ν ≤ τ := by linarith
  have hν4 : ν ≤ 1 / 4 := by linarith
  have hντη : ν ^ 2 / 2 < τ * η := by
    have h1 : ν ^ 2 ≤ τ ^ 2 := sq_le_sq' (by linarith) hντ
    have h2 : τ ^ 2 ≤ τ * (η / 9) := by rw [sq]; exact mul_le_mul_of_nonneg_left hτ_le_η9 hτ0.le
    linarith [mul_pos hτ0 hη]
  have hν'τη' : (ν / 2) ^ 2 / 2 < (2 * τ) * (η / 2) := by
    have : (ν / 2) ^ 2 / 2 = (ν ^ 2 / 2) / 4 := by ring
    linarith [mul_pos hτ0 hη]
  let c_LI : ℝ := min ((ν / 2) ^ 3 / 16) ((1 - 4 * (2 * τ)) / 4)
  have hc_pos : 0 < c_LI := lt_min (by positivity) (div_pos (sub_pos.mpr h4τ') (by norm_num))
  have hc_nu2 : c_LI ≤ ν ^ 2 / 64 := (min_le_left _ _).trans (by
    have hν2 : 0 ≤ ν ^ 2 := sq_nonneg ν
    have h1 : ν ^ 3 ≤ (1 / 4) * ν ^ 2 := by
      calc ν ^ 3 = ν * ν ^ 2 := by ring
        _ ≤ (1 / 4) * ν ^ 2 := mul_le_mul_of_nonneg_right hν4 hν2
    have h2 : (ν / 2) ^ 3 = ν ^ 3 / 8 := by ring
    linarith only [h1, h2, hν2])
  obtain ⟨n_abs, α_abs, hα_abs, habs⟩ :=
    exists_orientedPath_absorber.{u} (half_pos hν0) (by linarith) (by linarith) hτη' hν'τη' h4τ'
      (half_pos hc_pos)
  let δ : ℝ := min (α_abs / 8) (min (c_LI / 16) (1 / 4))
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hδ_q : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_α : 2 * δ ≤ α_abs / 4 := by
    have := min_le_left (α_abs / 8) (min (c_LI / 16) (1 / 4)); linarith
  have hδ_c : 2 * δ ≤ c_LI / 8 := by
    have := (min_le_right (α_abs / 8) (min (c_LI / 16) (1 / 4))).trans (min_le_left _ _); linarith
  obtain ⟨n_cov, L_min, _, _, hcov_inst⟩ :=
    hcov (ν := ν) (τ := τ) (δ := δ) hν0 hντ hτ_le_cov hδ0 (hδ_q.trans (by norm_num))
  obtain ⟨n₀, hn₀3, hn₀_abs, hn₀_cov, hn₀_spec⟩ :=
    exists_hamilton_n0 (sub := 1) (n_abs := n_abs) (n_cov := n_cov) (L_min := L_min)
      (K_conn := Nat.ceil (2 / ν ^ 3)) le_rfl hν0 hη h4τ hc_pos
      ((min_le_right _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
      hc_nu2 hα_abs hδ0 hδ_α hδ_c
  refine ⟨n₀, by omega, fun {V} _ D hn₀ hD hdeg {x y} hxy dirs ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  obtain ⟨h1_nu, h1_half, h1_eta, hLI_lb, hLI_ub, ht1, ht_α, ht_LI, hK_ub, hF_nu, hF_tau,
    hL_sum_le, hLI4⟩ := hn₀_spec n hn₀
  set L_I : ℕ := Nat.floor (c_LI * ((n - 1 : ℕ) : ℝ))
  set t : ℕ := Nat.ceil (2 * δ * (n : ℝ))
  let V' : Finset V := univ \ {y}
  let D' : Digraph ↑(V' : Set V) := D.induce (V' : Set V)
  have hcard_coe : Fintype.card ↑(V' : Set V) = #V' := Fintype.card_coe V'
  have hcard_V' : Fintype.card ↑(V' : Set V) = n - 1 := by
    rw [hcard_coe, card_sdiff_of_subset (subset_univ ({y} : Finset V)), card_univ, card_singleton]
  have hD' : D'.IsRobustOutExpander (ν / 2) (2 * τ) :=
    isRobustOutExpander_induce_sdiff hD hν0.le hτ0.le
      (by simpa using h1_nu) (by simpa using h1_half)
  have hxV' : x ∈ V' := mem_sdiff.mpr ⟨mem_univ x, by simp [hxy]⟩
  have hdeg' : (η / 2) * (Fintype.card ↑(V' : Set V) : ℝ) ≤ (D'.minSemidegree : ℝ) := by
    rw [hcard_coe]
    exact minSemidegree_induce_sdiff hdeg hη.le ⟨x, hxV'⟩ (by simpa using h1_eta)
  let dirs_abs : Fin L_I → Bool := fun i ↦ dirs ⟨i.val, by omega⟩
  obtain ⟨S_abs', v_end', hSabs'_card, _, hvend_mem', _, habs_act'⟩ :=
    habs D' (by rw [hcard_V']; omega) (Or.inl hD') hdeg' ⟨x, hxV'⟩ L_I
      (by rw [hcard_V']; exact hLI_lb) (by rw [hcard_V']; exact hLI_ub) dirs_abs t ht1
      (by rw [hcard_V']; exact ht_α)
  let S_abs : Finset V := S_abs'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hy_not_S : y ∉ S_abs := fun hy ↦ by
    obtain ⟨z, _, hz⟩ := mem_map.mp hy; exact (mem_singleton.not.mp (mem_sdiff.mp z.property).2) hz
  let dirsFn : ℕ → Bool := fun j ↦ if h : j < n - 1 then dirs ⟨j, h⟩ else true
  have hdirsFn : ∀ (j : ℕ) (hj : j < n - 1), dirsFn j = dirs ⟨j, hj⟩ := fun j hj ↦ by
    simp [dirsFn, hj]
  obtain ⟨g, hg_inj, hg_av, hg0, hg_step, hg_last⟩ :=
    complete_fourPiece_from_absorber hD hdeg hν0 hν4 hντ hτη hντη h4τ hδ0 hδ_q
      (fun F hF _ _ hu hv huv _ hL_lo hL_hi d ↦
        hcov_inst D F (hn₀_cov.trans hn₀) hD hdeg hF hu hv huv hL_lo hL_hi d)
      ht_LI (Nat.le_ceil _) hK_ub hF_nu hF_tau (S_abs := S_abs) (E_extra := {y})
      (v₀ := x) (v_end := v_end'.val) (v_last := y) dirsFn
      (by rw [card_map, hSabs'_card]) (by simp) (disjoint_singleton_left.mpr hy_not_S)
      (by rw [card_singleton]; omega) hL_sum_le (by rw [card_singleton]; omega)
      (mem_map.mpr ⟨v_end', hvend_mem', rfl⟩) (mem_union_right S_abs (mem_singleton_self y))
      (fun U hUd hUE hUc ↦ by
        have hy_not_U : y ∉ U := disjoint_right.mp hUE (mem_singleton_self y)
        let U' : Finset ↑(V' : Set V) := univ.filter fun z : ↑(V' : Set V) ↦ z.val ∈ U
        have hU'_map : U'.map ⟨Subtype.val, Subtype.val_injective⟩ = U := by
          ext v; simp only [U', mem_map, mem_filter, mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          refine ⟨fun ⟨z, hz, hzv⟩ ↦ hzv ▸ hz, fun hv ↦ ?_⟩
          have hvy : v ≠ y := fun h ↦ hy_not_U (h ▸ hv)
          exact ⟨⟨v, mem_sdiff.mpr ⟨mem_univ v, by simp [hvy]⟩⟩, hv, rfl⟩
        have hU'_card : #U' = t := by
          rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hU'_map, hUc]
        have hU'_disj : Disjoint U' S_abs' := disjoint_left.mpr fun z hzU hzS ↦
          disjoint_left.mp hUd (mem_filter.mp hzU).2 (mem_map.mpr ⟨z, hzS, rfl⟩)
        obtain ⟨P_abs', h1, h2, h3, h4, h5⟩ := habs_act' U' hU'_disj hU'_card
        refine ⟨fun i ↦ (P_abs' i).val, Subtype.val_injective.comp h1, congrArg Subtype.val h2,
          congrArg Subtype.val h3, ?_, fun i ↦ ?_⟩
        · have himg : univ.image (fun i ↦ (P_abs' i).val) =
              (univ.image P_abs').map ⟨Subtype.val, Subtype.val_injective⟩ := by ext v; simp
          rw [himg, h4, map_union, hU'_map]
        · rw [hdirsFn i.val (by omega)]
          have hi := h5 i
          cases hd : dirs_abs i <;> simpa [dirAdj, hd, dirs_abs, D'] using hi)
  exact orientedPath_of_openMap (by omega : 1 ≤ n - 1) dirs g hg_inj
    (fun j hgy ↦ hg_av j (hgy ▸ mem_singleton_self y)) hg0
    (fun j hj ↦ by have := hg_step j hj; rwa [hdirsFn j (by omega)] at this)
    (by have := hg_last; rwa [hdirsFn (n - 1 - 1) (by omega)] at this)

private lemma pathGraph_mapEquiv_finCongr {m n : ℕ} (h : m = n) {D : Digraph (Fin m)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph m)) :
    (D.mapEquiv (finCongr h)).IsOrientationOf (SimpleGraph.pathGraph n) := by
  subst h; refine ⟨fun _ _ huv hvu ↦ hD.1 huv hvu, ?_⟩
  rw [toSimpleGraphInclusive_mapEquiv, ← hD.2]; ext i j; simp

/-- **Universal Hamilton-connectivity (general `IsOrientedPath` form)**: for every `η > 0`,
there exist `τ₀ > 0`, `ν₀(τ) > 0`, and `n₀(τ, ν) ≥ 2` such that every robust
`(ν, τ)`-out-expander `D` on `V` with `n₀ ≤ |V|` and `δ^0(D) ≥ η * |V|`, any distinct
`x ≠ y : V`, and any oriented path `P` on `U` with `|U| = |V|` witnessed by an equivalence
`e : U ≃ Fin |U|` orienting `SimpleGraph.pathGraph |U|`, admits a copy `f : P.Copy D`
mapping `e.symm ⟨0, _⟩` to `x` and `e.symm ⟨|U| - 1, _⟩` to `y`. -/
theorem exists_hamilton_isOrientedPath_copy_between_of_isRobustOutExpander.{u, v}
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 2 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ {x y : V}, x ≠ y →
            ∀ {U : Type v} [Fintype U] (P : Digraph U),
              Fintype.card U = Fintype.card V →
              ∀ (e : U ≃ Fin (Fintype.card U)),
                (P.mapEquiv e).IsOrientationOf (SimpleGraph.pathGraph (Fintype.card U)) →
                ∃ (f : P.Copy D) (hU : 0 < Fintype.card U),
                  f (e.symm ⟨0, hU⟩) = x ∧
                  f (e.symm ⟨Fintype.card U - 1, Nat.sub_lt hU one_pos⟩) = y := by
  obtain ⟨τ₀, hτ₀, h1⟩ := exists_hamilton_orientedPath_between_of_isRobustOutExpander.{u} hη
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 hτ0 hττ₀
  refine ⟨ν₀, hν₀, fun {ν} hν0 hνν₀ ↦ ?_⟩
  obtain ⟨n₀, hn₀2, h3⟩ := h2 hν0 hνν₀
  refine ⟨n₀, hn₀2, fun {V} _ D hn₀ hD hdeg {x y} hxy {U} _ P hcard e he ↦ ?_⟩
  classical
  have hU : 0 < Fintype.card U := by omega
  have hcast : Fintype.card U = Fintype.card V - 1 + 1 := by omega
  let e' : U ≃ Fin (Fintype.card V - 1 + 1) := e.trans (finCongr hcast)
  have he' : (P.mapEquiv e').IsOrientationOf
      (SimpleGraph.pathGraph (Fintype.card V - 1 + 1)) := by
    rw [show P.mapEquiv e' = (P.mapEquiv e).mapEquiv (finCongr hcast) by ext i j; simp [e']]
    exact pathGraph_mapEquiv_finCongr hcast he
  obtain ⟨dirs, hdirs⟩ := exists_eq_orientedPath_of_isOrientationOf he'
  obtain ⟨f, hf0, hflast⟩ := h3 D hn₀ hD hdeg hxy dirs
  let φ : P.Iso (orientedPath (Fintype.card V - 1) dirs) :=
    { toEquiv := e'
      map_rel_iff' := fun {a b} ↦ by
        rw [← hdirs, mapEquiv_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
  refine ⟨f.comp (Copy.ofIso φ), hU, ?_, ?_⟩
  · simp only [Copy.comp_apply, Copy.ofIso_apply, φ, RelIso.coe_fn_mk]
    rw [show e' (e.symm ⟨0, hU⟩) = 0 from by ext; simp [e']]
    exact hf0
  · simp only [Copy.comp_apply, Copy.ofIso_apply, φ, RelIso.coe_fn_mk]
    rw [show e' (e.symm ⟨Fintype.card U - 1, Nat.sub_lt hU one_pos⟩) =
      Fin.last (Fintype.card V - 1) from by ext; simp [e', hcard]]
    exact hflast

end HamiltonConnected

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active positive witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` (a robust
`(1 / 4, 1 / 2)`-out-expander with minimum semidegree `3`) admits a copy of
`orientedCycle 4 dirs` mapping any `x_C : ZMod 4` to any `v_G : Fin 4`. -/
theorem exists_orientedCycle_copy_at_vertex_top_loopless_fin4 (dirs : ZMod 4 → Bool)
    (x_C : ZMod 4) (v_G : Fin 4) :
    ∃ f : (orientedCycle 4 dirs).Copy (⊤ : Digraph (Fin 4)).loopless, f x_C = v_G := by
  let e : ZMod 4 ≃ Fin 4 := (ZMod.finEquiv 4).symm.toEquiv
  let fFun : ZMod 4 → Fin 4 := fun z ↦ e (z - x_C + e.symm v_G)
  have hf_inj : Function.Injective fFun :=
    e.injective.comp ((add_left_injective (e.symm v_G)).comp (sub_left_injective))
  refine ⟨⟨⟨fFun, fun {i j} hij ↦ ?_⟩, hf_inj⟩, by simp [fFun]⟩
  exact ⟨trivial, hf_inj.ne fun (h : i = j) ↦ orientedCycle_isLoopless (by decide) dirs i (h ▸ hij)⟩

/-- Active positive witness on `Fin 4`: for any distinct `x ≠ y : Fin 4` and any orientation
`dirs : Fin 3 → Bool`, `(⊤ : Digraph (Fin 4)).loopless` contains an oriented Hamilton path from
`x` to `y` matching `dirs`. -/
theorem containsOrientedPathFromTo_top_loopless_fin4 {x y : Fin 4} (hxy : x ≠ y)
    (dirs : Fin 3 → Bool) :
    (⊤ : Digraph (Fin 4)).loopless.ContainsOrientedPathFromTo dirs x y := by
  let e₁ : Fin 4 ≃ Fin 4 := Equiv.swap 0 x
  let e₂ : Fin 4 ≃ Fin 4 := Equiv.swap (Fin.last 3) (e₁.symm y)
  let fFun : Fin 4 → Fin 4 := fun i ↦ e₁ (e₂ i)
  have hf_inj : Function.Injective fFun := e₁.injective.comp e₂.injective
  have h0_ne_y' : (0 : Fin 4) ≠ e₁.symm y := fun h ↦ hxy (by simpa [e₁] using congrArg e₁ h)
  refine ⟨⟨⟨fFun, fun {i j} hij ↦ ?_⟩, hf_inj⟩, ?_, ?_⟩
  · exact ⟨trivial, hf_inj.ne fun (h : i = j) ↦ orientedPath_isLoopless 3 dirs i (h ▸ hij)⟩
  · change e₁ (e₂ 0) = x
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ Fin.last 3) h0_ne_y']
    simp [e₁]
  · change e₁ (e₂ (Fin.last 3)) = y; simp [e₂]

/-- Negative sharpness witness (failure of expansion): the disjoint union of two complete loopless
digraphs on `Fin 6` (which has minimum semidegree `2 = (1 / 3) * 6`) contains no copy of
`orientedCycle 6 dirs` for any `dirs : ZMod 6 → Bool`. -/
theorem not_containsCopy_orientedCycle_disjoint_cliques_fin6 (dirs : ZMod 6 → Bool) :
    let D : Digraph (Fin 6) := { Adj := fun a b ↦ a ≠ b ∧ (a.val < 3 ↔ b.val < 3) };
    ¬ (orientedCycle 6 dirs).ContainsCopy D := by
  intro D ⟨f⟩
  have hstep : ∀ z : ZMod 6, ((f z).val < 3 ↔ (f (z + 1)).val < 3) := fun z ↦ by
    cases hd : dirs z
    · exact (f.map_adj (by rw [orientedCycle_adj]; exact Or.inr ⟨rfl, hd⟩)).2.symm
    · exact (f.map_adj (by rw [orientedCycle_adj]; exact Or.inl ⟨rfl, hd⟩)).2
  have hall : ∀ k : ℕ, ((f (k : ZMod 6)).val < 3 ↔ (f 0).val < 3) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← hstep (k : ZMod 6), ih]
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩ |>.2
  obtain ⟨z₀, hz₀⟩ := hsurj 0
  obtain ⟨z₃, hz₃⟩ := hsurj 3
  have h0 := hall z₀.val; rw [ZMod.natCast_zmod_val, hz₀] at h0
  have h3 := hall z₃.val; rw [ZMod.natCast_zmod_val, hz₃] at h3
  exact (by decide : ¬ (3 : Fin 6).val < 3) (h3.mpr (h0.mp (by decide : (0 : Fin 6).val < 3)))

/-- Negative sharpness witness (failure of expansion): the disjoint union of two complete loopless
digraphs on `Fin 6` contains no oriented Hamilton path from `0` to `3` for any
`dirs : Fin 5 → Bool`. -/
theorem not_containsOrientedPathFromTo_disjoint_cliques_fin6 (dirs : Fin 5 → Bool) :
    let D : Digraph (Fin 6) := { Adj := fun a b ↦ a ≠ b ∧ (a.val < 3 ↔ b.val < 3) };
    ¬ D.ContainsOrientedPathFromTo dirs 0 3 := by
  intro D ⟨f, hf0, hf5⟩
  have hinv : ∀ (k : ℕ) (hk : k ≤ 5), (f ⟨k, Nat.lt_succ_of_le hk⟩).val < 3 := fun k ↦ by
    induction k with
    | zero => intro _; rw [show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, hf0]; decide
    | succ k ih =>
      intro hk
      have hstep : (f ⟨k, by omega⟩).val < 3 ↔ (f ⟨k + 1, by omega⟩).val < 3 := by
        cases hd : dirs ⟨k, by omega⟩
        · exact (f.map_adj
            (by rw [orientedPath_adj]; exact Or.inr ⟨by dsimp; omega, rfl, hd⟩)).2.symm
        · exact (f.map_adj
            (by rw [orientedPath_adj]; exact Or.inl ⟨by dsimp; omega, rfl, hd⟩)).2
      exact hstep.mp (ih (by omega))
  have h5 := hinv 5 le_rfl
  rw [show (⟨5, by omega⟩ : Fin 6) = Fin.last 5 from rfl, hf5] at h5
  exact absurd h5 (by decide)

/-- Negative sharpness witness (failure of minimum semidegree): `(⊥ : Digraph (Fin 4))` contains
no copy of `orientedCycle 4 dirs` for any `dirs : ZMod 4 → Bool`. -/
theorem not_containsCopy_orientedCycle_bot_fin4 (dirs : ZMod 4 → Bool) :
    ¬ (orientedCycle 4 dirs).ContainsCopy (⊥ : Digraph (Fin 4)) := by
  rintro ⟨f⟩
  cases hd : dirs 0
  · exact f.map_adj (u := (1 : ZMod 4)) (v := 0)
      (by rw [orientedCycle_adj]; exact Or.inr ⟨by simp, hd⟩)
  · exact f.map_adj (u := 0) (v := (1 : ZMod 4))
      (by rw [orientedCycle_adj]; exact Or.inl ⟨by simp, hd⟩)

end Witnesses

end Digraph
