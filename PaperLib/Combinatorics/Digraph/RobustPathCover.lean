module

public import PaperLib.Combinatorics.Digraph.DirectedRegularity
public import PaperLib.Combinatorics.Digraph.OrientedPathCycle

import PaperLib.Combinatorics.Digraph.OrientedPathBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deletion Stability and Almost-Spanning Oriented Path Cover in Robust Out-Expanders

This module proves vertex-deletion stability (`sdiff` form) and an almost-spanning oriented path
embedding theorem (standard Lean axioms, without the Blow-Up Lemma) for robust out-expanders:

1. **Deletion stability (`Digraph.isRobustOutExpander_induce_sdiff`,
   `Digraph.minSemidegree_induce_sdiff`)**: removing `S : Finset V` of size at most
   `min (ν / 4) (1 / 2) * |V|` (respectively `(η / 2) * |V|`) from a robust
   `(ν, τ)`-out-expander with `δ^0(D) ≥ η * |V|` yields a robust
   `(ν / 2, 2 * τ)`-out-expander on `univ \ S` with minimum semidegree at least
   `(η / 2) * #(univ \ S)`.
2. **Almost-spanning oriented path embedding
   (`Digraph.exists_almostSpanning_orientedPath_between_of_isRobustOutExpander`,
   `Digraph.exists_almostSpanning_orientedPath_between_avoiding_of_isRobustOutExpander`)**:
   in the hierarchy `0 < 1 / n₀ ≪ ν ≤ τ ≤ τ₀(η)` and `0 < δ ≤ 1 / 2`, every robust
   `(ν, τ)`-out-expander on `n ≥ n₀` vertices with `δ^0(D) ≥ η * n` contains a copy of
   every oriented path of length `L ∈ [L_min, (1 - δ) * n - 1]` between any distinct vertices
   `u ≠ v` (and avoiding any forbidden set `F` of size at most `min (ν / 4) (η / 4) * n` when
   `L + 1 ≤ (1 - δ) * #(univ \ F)`).
3. **Non-vacuity and sharpness witnesses**: concrete `Fin 16` / `Fin 8` deletion-stability witnesses
   and a disjoint-cliques sharpness theorem showing necessity of `τ ≤ τ₀(η)`.

## Main declarations

* `Digraph.isRobustOutExpander_induce_sdiff`, `Digraph.minSemidegree_induce_sdiff`
* `Digraph.exists_almostSpanning_orientedPath_between_of_isRobustOutExpander`
* `Digraph.exists_almostSpanning_orientedPath_between_avoiding_of_isRobustOutExpander`
* `Digraph.isRobustOutExpander_induce_sdiff_fin16`, `Digraph.minSemidegree_induce_sdiff_fin8`,
  `Digraph.not_almostSpanning_orientedPath_of_tau_gt_eta`
-/

public section

open Finset

namespace Digraph

/-! ### Section 1: Deletion Stability of Robust Out-Expanders (`sdiff`) -/

section SdiffDeletion

private def induceSdiffIso {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V) :
    (D.induce ((univ \ S : Finset V) : Set V)).Iso (D.induce (S : Set V)ᶜ) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.val, (mem_sdiff.mp (mem_coe.mp x.property)).2⟩
      invFun := fun x ↦ ⟨x.val, mem_coe.mpr (mem_sdiff.mpr ⟨mem_univ _, x.property⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by simp

/-- **Deletion stability of robust out-expansion (`sdiff` form)**: if `D` is a robust
`(ν, τ)`-out-expander on `V` (`0 ≤ ν`, `0 ≤ τ`) and `S : Finset V` satisfies
`(#S : ℝ) ≤ (ν / 4) * |V|` and `(#S : ℝ) ≤ (1 / 2) * |V|`, then
`D.induce ((univ \ S : Finset V) : Set V)` is a robust `(ν / 2, 2 * τ)`-out-expander. -/
theorem isRobustOutExpander_induce_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ν τ : ℝ} (hD : D.IsRobustOutExpander ν τ)
    (hν : 0 ≤ ν) (hτ : 0 ≤ τ) {S : Finset V}
    (hSν : (#S : ℝ) ≤ (ν / 4) * (Fintype.card V : ℝ))
    (hShalf : (#S : ℝ) ≤ (1 / 2) * (Fintype.card V : ℝ)) :
    (D.induce ((univ \ S : Finset V) : Set V)).IsRobustOutExpander (ν / 2) (2 * τ) := by
  classical
  rw [(induceSdiffIso D S).isRobustOutExpander_iff]
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) with hn0 | hn_pos
  · have hV0 : Fintype.card V = 0 := Nat.cast_eq_zero.mp hn0.symm
    have hV0' : Fintype.card ↑((S : Set V)ᶜ) = 0 := by
      rw [← Nat.le_zero, ← hV0]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [isRobustOutExpander_iff]
    intro T _ _
    have hT0 : #T = 0 := Nat.eq_zero_of_le_zero ((card_le_univ T).trans_eq (by simp [hV0']))
    simp [hV0', hT0]
  · set ε : ℝ := (#S : ℝ) / (Fintype.card V : ℝ)
    have hε0 : 0 ≤ ε := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hε_half : ε ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hε_ν4 : ε ≤ ν / 4 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hS_eq : (#S : ℝ) = ε * (Fintype.card V : ℝ) := by dsimp [ε]; field_simp [hn_pos.ne']
    have hparam := (isRobustOutExpander_iff_isRobustParamOutExpander.mp hD).induce_compl
      hS_eq.le hε0 (by linarith) (by linarith) hν hτ
    have hτ_le : τ / (1 - ε) ≤ 2 * τ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    exact isRobustOutExpander_iff_isRobustParamOutExpander.mpr
      (hparam.mono le_rfl (μ₂ := ν / 2) (ν₂ := ν / 2) (by linarith) (by linarith) hτ_le)

/-- **Deletion stability of minimum semidegree (`sdiff` form)**: if `η * |V| ≤ D.minSemidegree`
(`0 ≤ η`), `univ \ S` is nonempty, and `(#S : ℝ) ≤ (η / 2) * |V|`, then
`(η / 2) * #(univ \ S) ≤ (D.induce ((univ \ S : Finset V) : Set V)).minSemidegree`. -/
theorem minSemidegree_induce_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {η : ℝ} (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hη : 0 ≤ η) {S : Finset V} (hne : (univ \ S).Nonempty)
    (hS : (#S : ℝ) ≤ (η / 2) * (Fintype.card V : ℝ)) :
    (η / 2) * (#(univ \ S) : ℝ) ≤
      ((D.induce ((univ \ S : Finset V) : Set V)).minSemidegree : ℝ) := by
  classical
  have hcompl_ne : ((S : Set V)ᶜ).Nonempty :=
    let ⟨x, hx⟩ := hne; ⟨x, (mem_sdiff.mp hx).2⟩
  have hsub := sub_mul_card_compl_le_minSemidegree_induce_compl hcompl_ne hdeg hS (by linarith)
  have hne_sub : Nonempty ↑((univ \ S : Finset V) : Set V) :=
    let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩
  have hne_c : Nonempty ↑((S : Set V)ᶜ) := hcompl_ne.to_subtype
  have hcard_eq :
      Fintype.card ↑((univ \ S : Finset V) : Set V) = Fintype.card ↑((S : Set V)ᶜ) :=
    Fintype.card_congr (induceSdiffIso D S).toEquiv
  have hcard_sdiff : Fintype.card ↑((univ \ S : Finset V) : Set V) = #(univ \ S) :=
    Fintype.card_coe (univ \ S)
  rw [real_le_minSemidegree_iff] at hsub ⊢
  intro v
  have hv := hsub ((induceSdiffIso D S) v)
  rw [(induceSdiffIso D S).outDegree_eq v, (induceSdiffIso D S).inDegree_eq v,
    ← hcard_eq, hcard_sdiff] at hv
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

end SdiffDeletion

/-! ### Section 2: Block Decomposition, `L²`-Balanced Shifts, and Almost-Spanning Embedding -/

section MainPathCover

private lemma sum_sq_le_sq_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i : ℝ) ^ 2 ≤ (∑ i ∈ s, (f i : ℝ)) ^ 2 := by
  have h1 : ∀ i ∈ s, (f i : ℝ) ^ 2 ≤ (f i : ℝ) * ∑ j ∈ s, (f j : ℝ) :=
    fun i hi ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hi) (Nat.cast_nonneg _)
  calc ∑ i ∈ s, (f i : ℝ) ^ 2
      ≤ ∑ i ∈ s, (f i : ℝ) * ∑ j ∈ s, (f j : ℝ) := sum_le_sum h1
    _ = (∑ i ∈ s, (f i : ℝ)) * (∑ j ∈ s, (f j : ℝ)) := by rw [← sum_mul]
    _ = (∑ i ∈ s, (f i : ℝ)) ^ 2 := (sq _).symm

private lemma exists_shift_l2_le {k : ℕ} [NeZero k] (u p₀ : ZMod k → ℕ) :
    ∃ r : ZMod k,
      ∑ j : ZMod k, ((u j + p₀ (j - r) : ℝ) -
          ((∑ x, u x + ∑ x, p₀ x : ℕ) : ℝ) / (k : ℝ)) ^ 2 ≤
        ∑ j : ZMod k, ((u j : ℝ) - ((∑ x, u x : ℕ) : ℝ) / (k : ℝ)) ^ 2 +
          ((∑ x, p₀ x : ℕ) : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  set U : ℝ := ((∑ x, u x : ℕ) : ℝ)
  set P : ℝ := ((∑ x, p₀ x : ℕ) : ℝ)
  set μu : ℝ := U / (k : ℝ)
  set μp : ℝ := P / (k : ℝ)
  set Φ : ZMod k → ℝ := fun r ↦
    ∑ j : ZMod k, ((u j + p₀ (j - r) : ℝ) - (U + P) / (k : ℝ)) ^ 2
  set Φ₀ : ℝ := ∑ j : ZMod k, ((u j : ℝ) - μu) ^ 2
  have hshift : ∀ (j : ZMod k) (g : ZMod k → ℝ),
      ∑ r : ZMod k, g (j - r) = ∑ x : ZMod k, g x := fun j g ↦ by
    simpa using Equiv.sum_comp (Equiv.subLeft j) g
  have hΦ_exp : ∀ r : ZMod k, Φ r =
      Φ₀ + 2 * ∑ j : ZMod k, ((u j : ℝ) - μu) * ((p₀ (j - r) : ℝ) - μp) +
        ∑ j : ZMod k, ((p₀ (j - r) : ℝ) - μp) ^ 2 := fun r ↦ by
    have hid : ∀ j : ZMod k, ((u j + p₀ (j - r) : ℝ) - (U + P) / (k : ℝ)) ^ 2 =
        ((u j : ℝ) - μu) ^ 2 + 2 * (((u j : ℝ) - μu) * ((p₀ (j - r) : ℝ) - μp)) +
          ((p₀ (j - r) : ℝ) - μp) ^ 2 := fun j ↦ by dsimp only [μu, μp]; ring
    dsimp only [Φ, Φ₀]; simp_rw [hid, sum_add_distrib, ← mul_sum]
  have hcross : ∑ r : ZMod k, ∑ j : ZMod k,
      ((u j : ℝ) - μu) * ((p₀ (j - r) : ℝ) - μp) = 0 := by
    rw [sum_comm]; refine sum_eq_zero fun j _ ↦ ?_
    rw [← mul_sum, hshift j (fun x ↦ (p₀ x : ℝ) - μp), sum_sub_distrib, sum_const,
      card_univ, ZMod.card, nsmul_eq_mul, ← Nat.cast_sum]
    have hsub : P - (k : ℝ) * μp = 0 := by dsimp [μp]; field_simp [hk_pos.ne']; ring
    rw [hsub, mul_zero]
  have hp_var : ∀ r : ZMod k,
      ∑ j : ZMod k, ((p₀ (j - r) : ℝ) - μp) ^ 2 ≤ P ^ 2 := fun r ↦ by
    have hr_shift : ∑ j : ZMod k, ((p₀ (j - r) : ℝ) - μp) ^ 2 =
        ∑ x : ZMod k, ((p₀ x : ℝ) - μp) ^ 2 := by
      simpa using Equiv.sum_comp (Equiv.subRight r) (fun x ↦ ((p₀ x : ℝ) - μp) ^ 2)
    have hexp : ∑ x : ZMod k, ((p₀ x : ℝ) - μp) ^ 2 =
        ∑ x : ZMod k, (p₀ x : ℝ) ^ 2 - 2 * μp * ∑ x : ZMod k, (p₀ x : ℝ) +
          (k : ℝ) * μp ^ 2 := by
      have ht : ∀ x : ZMod k, ((p₀ x : ℝ) - μp) ^ 2 =
          (p₀ x : ℝ) ^ 2 - 2 * μp * (p₀ x : ℝ) + μp ^ 2 := fun x ↦ by ring
      simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul]
    have hsumP : ∑ x : ZMod k, (p₀ x : ℝ) = P := by rw [← Nat.cast_sum]
    have hcancel : -2 * μp * P + (k : ℝ) * μp ^ 2 ≤ 0 := by
      have : -2 * μp * P + (k : ℝ) * μp ^ 2 = -(P ^ 2 / (k : ℝ)) := by
        dsimp [μp]; field_simp [hk_pos.ne']; ring
      rw [this]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg P) hk_pos.le)
    have hsq := sum_sq_le_sq_sum_nat (univ : Finset (ZMod k)) p₀
    rw [hr_shift, hexp, hsumP]; rw [hsumP] at hsq; linarith
  have hsum_Φ : ∑ r : ZMod k, Φ r ≤ (k : ℝ) * (Φ₀ + P ^ 2) := by
    calc ∑ r : ZMod k, Φ r
        = ∑ r : ZMod k, Φ₀ +
            2 * ∑ r : ZMod k, ∑ j : ZMod k, ((u j : ℝ) - μu) * ((p₀ (j - r) : ℝ) - μp) +
            ∑ r : ZMod k, ∑ j : ZMod k, ((p₀ (j - r) : ℝ) - μp) ^ 2 := by
          simp_rw [hΦ_exp, sum_add_distrib, ← mul_sum]
      _ ≤ (k : ℝ) * Φ₀ + 2 * 0 + ∑ _r : ZMod k, P ^ 2 := by
          rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, hcross]
          gcongr with r _; exact hp_var r
      _ = (k : ℝ) * (Φ₀ + P ^ 2) := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
  obtain ⟨r, _, hr⟩ := exists_le_of_sum_le (univ_nonempty : (univ : Finset (ZMod k)).Nonempty)
    (show ∑ r ∈ univ, Φ r ≤ ∑ _r ∈ univ, (Φ₀ + P ^ 2) by
      simpa [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_add] using hsum_Φ)
  exact ⟨r, by simpa [Φ, Φ₀, U, P, Nat.cast_add] using hr⟩

private lemma exists_shifts_l2_bound {k : ℕ} [NeZero k] :
    ∀ (s : ℕ) (p₀ : Fin s → ZMod k → ℕ), ∃ r : Fin s → ZMod k,
      ∑ j : ZMod k, (((∑ b : Fin s, p₀ b (j - r b) : ℕ) : ℝ) -
          ((∑ b : Fin s, ∑ x, p₀ b x : ℕ) : ℝ) / (k : ℝ)) ^ 2 ≤
        ∑ b : Fin s, ((∑ x, p₀ b x : ℕ) : ℝ) ^ 2
  | 0, _ => ⟨Fin.elim0, by simp⟩
  | s + 1, p₀ => by
    obtain ⟨r_init, hr_init⟩ := exists_shifts_l2_bound s (fun b ↦ p₀ b.castSucc)
    have hsum_u : ∑ x : ZMod k, (∑ b : Fin s, p₀ b.castSucc (x - r_init b)) =
        ∑ b : Fin s, ∑ x : ZMod k, p₀ b.castSucc x := by
      rw [sum_comm]; refine sum_congr rfl fun b _ ↦ ?_
      simpa using Equiv.sum_comp (Equiv.subRight (r_init b)) (fun x ↦ p₀ b.castSucc x)
    obtain ⟨r_last, hr_last⟩ := exists_shift_l2_le
      (fun j ↦ ∑ b : Fin s, p₀ b.castSucc (j - r_init b)) (p₀ (Fin.last s))
    let r : Fin (s + 1) → ZMod k := Fin.snoc (α := fun _ ↦ ZMod k) r_init r_last
    refine ⟨r, ?_⟩
    have hsum_r : ∀ j : ZMod k, (∑ b : Fin (s + 1), p₀ b (j - r b)) =
        (∑ b : Fin s, p₀ b.castSucc (j - r_init b)) +
          p₀ (Fin.last s) (j - r_last) := fun j ↦ by
      rw [Fin.sum_univ_castSucc]; simp [r]
    have hsum_tot : (∑ b : Fin (s + 1), ∑ x, p₀ b x) =
        (∑ x, ∑ b : Fin s, p₀ b.castSucc (x - r_init b)) + ∑ x, p₀ (Fin.last s) x := by
      rw [Fin.sum_univ_castSucc, hsum_u]
    have hsum_sq : (∑ b : Fin (s + 1), ((∑ x, p₀ b x : ℕ) : ℝ) ^ 2) =
        (∑ b : Fin s, ((∑ x, p₀ b.castSucc x : ℕ) : ℝ) ^ 2) +
          ((∑ x, p₀ (Fin.last s) x : ℕ) : ℝ) ^ 2 := Fin.sum_univ_castSucc _
    have hsum_u_r : ∑ x : ZMod k, ∑ b : Fin s, (p₀ b.castSucc (x - r_init b) : ℝ) =
        ∑ b : Fin s, ∑ x : ZMod k, (p₀ b.castSucc x : ℝ) := by
      exact_mod_cast hsum_u
    simp_rw [hsum_r, hsum_tot, hsum_sq]
    simp_rw [Nat.cast_add, Nat.cast_sum] at hr_init hr_last ⊢
    rw [hsum_u_r] at hr_last ⊢
    linarith

private lemma exists_orientedPath_block_decomp (L L_conn B : ℕ) (hB : 2 * L_conn + 6 ≤ B)
    (hL : 2 * L_conn + 3 ≤ L) :
    ∃ (s : ℕ) (lens : Fin s → ℕ), 1 ≤ s ∧ (∀ b, 3 ≤ lens b ∧ lens b ≤ B) ∧
      L = L_conn + ∑ b : Fin s, (lens b + L_conn) ∧
      (s : ℝ) ≤ (L : ℝ) / (B : ℝ) + 1 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hstep_pos : 0 < B + L_conn := by omega
  set L_rem : ℕ := L - L_conn
  set q : ℕ := L_rem / (B + L_conn)
  set rem : ℕ := L_rem % (B + L_conn)
  have hdiv : q * (B + L_conn) + rem = L_rem := by
    rw [mul_comm]; exact Nat.div_add_mod L_rem (B + L_conn)
  have hrem_lt : rem < B + L_conn := Nat.mod_lt L_rem hstep_pos
  have hqB_le : (q : ℝ) ≤ (L : ℝ) / (B : ℝ) := by
    rw [le_div_iff₀ hB_pos]
    exact_mod_cast (show q * B ≤ L by
      have : q * B ≤ q * (B + L_conn) := Nat.mul_le_mul_left q (by omega)
      omega)
  by_cases hq0 : q = 0
  · have hL_rem : L_rem = rem := by rw [hq0, zero_mul, zero_add] at hdiv; exact hdiv.symm
    have hL_rem_lt : L_rem < B + L_conn := hL_rem ▸ hrem_lt
    have h3 : 3 ≤ L_rem - L_conn := by omega
    have hB' : L_rem - L_conn ≤ B := by omega
    refine ⟨1, fun _ ↦ L_rem - L_conn, le_rfl, fun _ ↦ ⟨h3, hB'⟩, ?_, ?_⟩
    · simp only [Finset.univ_unique, Fin.default_eq_zero, sum_singleton]; omega
    · have : (0 : ℝ) ≤ (L : ℝ) / (B : ℝ) := by positivity
      simp; linarith
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    by_cases hrem : 3 + L_conn ≤ rem
    · refine ⟨q + 1, fun b ↦ if b.val < q then B else rem - L_conn, by omega,
        fun b ↦ by dsimp only; split_ifs <;> omega, ?_, ?_⟩
      · have hsum : ∑ b : Fin (q + 1), ((if b.val < q then B else rem - L_conn) + L_conn) =
            ∑ b : Fin (q + 1), if b.val < q then B + L_conn else rem :=
          sum_congr rfl fun b _ ↦ by split_ifs <;> omega
        rw [hsum, Fin.sum_univ_castSucc]
        have hinit : ∑ i : Fin q, (if i.castSucc.val < q then B + L_conn else rem) =
            q * (B + L_conn) := by simp
        have hlast : (if (Fin.last q).val < q then B + L_conn else rem) = rem := by simp
        rw [hinit, hlast, hdiv]; omega
      · push_cast; linarith
    · let rem2 : ℕ := B + rem - L_conn
      let a : ℕ := rem2 / 2
      let c : ℕ := rem2 - a
      let f : ℕ → ℕ := fun i ↦ if i < q - 1 then B else if i = q - 1 then a else c
      refine ⟨q + 1, fun b ↦ f b.val, by omega,
        fun b ↦ by dsimp [f]; split_ifs <;> omega, ?_, ?_⟩
      · rw [Fin.sum_univ_eq_sum_range (fun i ↦ f i + L_conn) (q + 1)]
        rw [show q + 1 = (q - 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ]
        have hinit : ∑ x ∈ range (q - 1), (f x + L_conn) = (q - 1) * (B + L_conn) := by
          have hf : ∀ x ∈ range (q - 1), f x + L_conn = B + L_conn := fun x hx ↦ by
            simp only [f, mem_range.mp hx, ↓reduceIte]
          rw [sum_congr rfl hf, sum_const, card_range, smul_eq_mul]
        have h1 : f (q - 1) + L_conn = a + L_conn := by simp [f]
        have h2 : f (q - 1 + 1) + L_conn = c + L_conn := by simp only [f]; split_ifs <;> omega
        rw [hinit, h1, h2]
        have hq_eq : (q - 1) * (B + L_conn) + (B + L_conn) = q * (B + L_conn) := by
          calc (q - 1) * (B + L_conn) + (B + L_conn)
              = ((q - 1) + 1) * (B + L_conn) := by ring
            _ = q * (B + L_conn) := by rw [Nat.sub_add_cancel hq1]
        omega
      · push_cast; linarith

private lemma exists_balanced_walk_shifts {k m L L_conn B s S_max : ℕ} [NeZero k]
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hk0 : 0 < k) (hB_pos : 0 < B)
    (hsqrt_δ : Real.sqrt ε ≤ δ / 16)
    (hm_r_Smax : 8 * (S_max : ℝ) / δ ≤ (m : ℝ))
    (hB_ub : (B : ℝ) ≤ δ ^ 2 * (m : ℝ) / (256 * (k : ℝ)))
    {n : ℕ}
    (hmiss : (n : ℝ) - (k : ℝ) * (m : ℝ) ≤ 4 * Real.sqrt ε * (n : ℝ))
    (hL_ub : (L : ℝ) + 1 ≤ (1 - δ) * (n : ℝ))
    (lens : Fin s → ℕ) (lens_nat : ℕ → ℕ)
    (hlens_nat : ∀ b : Fin s, lens_nat b.val = lens b)
    (hlens : ∀ b : Fin s, 3 ≤ lens b ∧ lens b ≤ B)
    (hL_sum : L_conn + ∑ b : Fin s, (lens b + L_conn) = L)
    (hs_le_Smax : s ≤ S_max) (walk : Fin s → ℕ → ZMod k) :
    ∃ r : Fin s → ZMod k, ∀ j : ZMod k,
      ((∑ b : Fin s, usageVec (walk b) (lens_nat b.val) (r b) j : ℕ) : ℝ) ≤
        (1 - δ / 2) * (m : ℝ) := by
  classical
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  let p₀ : Fin s → ZMod k → ℕ := fun b j ↦ usageVec (walk b) (lens_nat b.val) 0 j
  obtain ⟨r, hr_l2⟩ := exists_shifts_l2_bound s p₀
  refine ⟨r, fun j ↦ ?_⟩
  let u_fn : ZMod k → ℕ := fun x ↦ ∑ b : Fin s, p₀ b (x - r b)
  have hsum_p₀ : ∀ b : Fin s, ∑ x : ZMod k, p₀ b x = lens_nat b.val + 1 :=
    fun b ↦ sum_usageVec (walk b) (lens_nat b.val) 0
  have htot_le : ∑ b : Fin s, ∑ x : ZMod k, p₀ b x ≤ L + s := by
    simp_rw [hsum_p₀]
    have h1 : ∑ b : Fin s, (lens_nat b.val + 1) = (∑ b : Fin s, lens_nat b.val) + s := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have h2 : ∑ b : Fin s, lens_nat b.val ≤ L := by
      calc ∑ b : Fin s, lens_nat b.val
          ≤ ∑ b : Fin s, (lens b + L_conn) :=
            sum_le_sum fun b _ ↦ by rw [hlens_nat b]; exact Nat.le_add_right _ _
        _ ≤ L_conn + ∑ b : Fin s, (lens b + L_conn) := Nat.le_add_left _ _
        _ = L := hL_sum
    omega
  have h4sq : 4 * Real.sqrt ε ≤ δ / 4 := by linarith only [hsqrt_δ]
  have hkm_lb : (1 - δ / 4) * (n : ℝ) ≤ (k : ℝ) * (m : ℝ) := by
    nlinarith only [hmiss, h4sq, hn_nn]
  have hs_m : (s : ℝ) ≤ (δ / 8) * (m : ℝ) := by
    have h1 : (s : ℝ) ≤ (S_max : ℝ) := Nat.cast_le.mpr hs_le_Smax
    have h2 : (S_max : ℝ) ≤ (δ / 8) * (m : ℝ) := by
      have := (div_le_iff₀ hδ0).mp hm_r_Smax; linarith only [this]
    exact h1.trans h2
  have hsq_sum : ∑ b : Fin s, ((∑ x : ZMod k, p₀ b x : ℕ) : ℝ) ^ 2 ≤
      (δ ^ 2 / 64) * (m : ℝ) ^ 2 := by
    have hB1 : ∀ b : Fin s,
        ((∑ x : ZMod k, p₀ b x : ℕ) : ℝ) ≤ 2 * (B : ℝ) := fun b ↦ by
      rw [hsum_p₀ b, hlens_nat b]; push_cast
      have hlenB : (lens b : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (hlens b).2
      have hB1' : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
      linarith only [hlenB, hB1']
    have hLs : (L : ℝ) + (s : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hL_le_km : (L : ℝ) ≤ (k : ℝ) * (m : ℝ) := by
        have h1 : (1 - δ) * (n : ℝ) ≤ (1 - δ / 4) * (n : ℝ) := by
          nlinarith only [hδ0, hn_nn]
        linarith only [hL_ub, h1, hkm_lb]
      have hsm_le : (s : ℝ) ≤ (k : ℝ) * (m : ℝ) := by
        have hδ_ub : δ / 8 ≤ 1 / 4 := by linarith only [hδ2]
        nlinarith only [hs_m, hk1, hm_nn, hδ_ub]
      linarith only [hL_le_km, hsm_le]
    calc ∑ b : Fin s, ((∑ x : ZMod k, p₀ b x : ℕ) : ℝ) ^ 2
        ≤ ∑ b : Fin s, (2 * (B : ℝ)) * ((∑ x : ZMod k, p₀ b x : ℕ) : ℝ) := by
          refine sum_le_sum fun b _ ↦ ?_
          rw [sq]; exact mul_le_mul_of_nonneg_right (hB1 b) (Nat.cast_nonneg _)
      _ = 2 * (B : ℝ) * ((∑ b : Fin s, ∑ x : ZMod k, p₀ b x : ℕ) : ℝ) := by
          rw [← mul_sum, Nat.cast_sum]
      _ ≤ 2 * (δ ^ 2 * (m : ℝ) / (256 * (k : ℝ))) * (2 * (k : ℝ) * (m : ℝ)) := by
          have htot_r :
              ((∑ b : Fin s, ∑ x : ZMod k, p₀ b x : ℕ) : ℝ) ≤ (L : ℝ) + (s : ℝ) :=
            by exact_mod_cast htot_le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hB_ub (by norm_num))
            (htot_r.trans hLs) (Nat.cast_nonneg _) (by positivity)
      _ = (δ ^ 2 / 64) * (m : ℝ) ^ 2 := by field_simp [hk_pos_r.ne']; ring
  rw [show (∑ b : Fin s, usageVec (walk b) (lens_nat b.val) (r b) j) = u_fn j from
    sum_congr rfl fun b _ ↦ usageVec_eq_zero (walk b) (lens_nat b.val) (r b) j]
  have hterm_sq :
      ((u_fn j : ℝ) - ((∑ b : Fin s, ∑ x, p₀ b x : ℕ) : ℝ) / (k : ℝ)) ^ 2 ≤
        (δ ^ 2 / 64) * (m : ℝ) ^ 2 :=
    (single_le_sum
      (fun x _ ↦
        sq_nonneg ((u_fn x : ℝ) - ((∑ b : Fin s, ∑ y, p₀ b y : ℕ) : ℝ) / (k : ℝ)))
      (mem_univ j)).trans (hr_l2.trans hsq_sum)
  have hdiff_le : (u_fn j : ℝ) - ((∑ b : Fin s, ∑ x, p₀ b x : ℕ) : ℝ) / (k : ℝ) ≤
      (δ / 8) * (m : ℝ) := by
    have hsq' :
        ((u_fn j : ℝ) - ((∑ b : Fin s, ∑ x, p₀ b x : ℕ) : ℝ) / (k : ℝ)) ^ 2 ≤
          ((δ / 8) * (m : ℝ)) ^ 2 := by
      have hsq_id : ((δ / 8) * (m : ℝ)) ^ 2 = (δ ^ 2 / 64) * (m : ℝ) ^ 2 := by ring
      linarith only [hterm_sq, hsq_id]
    have h_nonneg : 0 ≤ (δ / 8) * (m : ℝ) := by positivity
    nlinarith only [hsq', h_nonneg]
  have htot_r : ((∑ b : Fin s, ∑ x, p₀ b x : ℕ) : ℝ) ≤ (L : ℝ) + (s : ℝ) := by
    exact_mod_cast htot_le
  have hL_km : (L : ℝ) ≤ (1 - 3 * δ / 4) * ((k : ℝ) * (m : ℝ)) := by
    have h1 : (1 - δ) * (n : ℝ) ≤ (1 - 3 * δ / 4) * ((1 - δ / 4) * (n : ℝ)) := by
      have h_id : (1 - 3 * δ / 4) * (1 - δ / 4) - (1 - δ) = 3 * δ ^ 2 / 16 := by ring
      have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
      nlinarith only [h_id, hsq, hn_nn]
    have h2 := mul_le_mul_of_nonneg_left hkm_lb (by linarith only [hδ2] : 0 ≤ 1 - 3 * δ / 4)
    linarith only [hL_ub, h1, h2]
  have hs_km : (s : ℝ) ≤ (δ / 8) * ((k : ℝ) * (m : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    nlinarith only [hs_m, hk1, hδ0]
  have havg_le : ((∑ b : Fin s, ∑ x, p₀ b x : ℕ) : ℝ) / (k : ℝ) ≤
      (1 - 5 * δ / 8) * (m : ℝ) := by
    rw [div_le_iff₀ hk_pos_r]
    have h_id : (1 - 5 * δ / 8) * (m : ℝ) * (k : ℝ) =
        (1 - 3 * δ / 4) * ((k : ℝ) * (m : ℝ)) + (δ / 8) * ((k : ℝ) * (m : ℝ)) := by ring
    linarith only [htot_r, hL_km, hs_km, h_id]
  linarith only [hdiff_le, havg_le]

private lemma exists_almostSpanning_embed
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {η ν τ δ ε d : ℝ}
    (hD : D.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hε0 : 0 < ε) (hd_one : d ≤ 1 / 16) (hsqrt_δ : Real.sqrt ε ≤ δ / 16)
    (hε_dδ : ε ≤ d * δ / 64) (hε_d : ε ≤ d / 4) (hε_δ : ε ≤ δ / 16)
    {k m n L L_conn B s S_max C_res : ℕ} [NeZero k]
    (hk3 : 3 ≤ k) (hk0 : 0 < k) (hm_pos : 0 < m)
    (hn_eq : Fintype.card V = n)
    (hmiss : (n : ℝ) - (k : ℝ) * (m : ℝ) ≤ 4 * Real.sqrt ε * (n : ℝ))
    (hL_ub : (L : ℝ) + 1 ≤ (1 - δ) * (n : ℝ))
    (hL_conn_ge : 2 / ν ^ 3 ≤ (L_conn : ℝ))
    (hC_nu : (C_res : ℝ) / (ν ^ 2 / 8) ≤ (n : ℝ))
    (hC_14τ : ((C_res : ℝ) + 3) / (1 - 4 * τ) ≤ (n : ℝ))
    (hLc_ub : 4 * (L_conn : ℝ) / ν ^ 3 ≤ (n : ℝ))
    (hm_r_Cres : 4 * (C_res : ℝ) / (d * (δ / 16)) ≤ (m : ℝ))
    (hm_r_two : 8 / (d ^ 2 * (δ / 16)) ≤ (m : ℝ))
    (hm_r_good : (4 / 3 : ℝ) * (2 * (S_max : ℝ) + 3) ≤ (m : ℝ))
    (hm_r_Smax : 8 * (S_max : ℝ) / δ ≤ (m : ℝ))
    (hC_eq : C_res = (S_max + 1) * (L_conn + 3))
    (W W_res W_main W_good : ZMod k → Finset V)
    (hWcard : ∀ i, #(W i) = m)
    (hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hWres_sub : ∀ i, W_res i ⊆ W i)
    (hWres_card : ∀ i, #(W_res i) = Nat.floor ((δ / 8) * (m : ℝ)))
    (hWmain_eq : ∀ i, W_main i = W i \ W_res i)
    (hWreg : ∀ i, D.IsDirUniform ε (W i) (W (i + 1)) ∧
      d ≤ D.dirPairDensity (W i) (W (i + 1)))
    (hWgood_card : ∀ i, (1 - δ / 8 - 2 * ε) * (m : ℝ) ≤ (#(W_good i) : ℝ))
    (hWgood_deg : ∀ i z, z ∈ W_good i →
      (d - ε) * (#(W_res (i + 1)) : ℝ) ≤
        (#((W_res (i + 1)).filter fun w ↦ D.Adj z w) : ℝ) ∧
      (d - ε) * (#(W_res (i - 1)) : ℝ) ≤
        (#((W_res (i - 1)).filter fun w ↦ D.Adj w z) : ℝ))
    (hr_ub : (Nat.floor ((δ / 8) * (m : ℝ)) : ℝ) ≤ (δ / 8) * (m : ℝ))
    (hr_lb : (δ / 16) * (m : ℝ) ≤ (Nat.floor ((δ / 8) * (m : ℝ)) : ℝ))
    (hB_pos : 0 < B) (hB_ub : (B : ℝ) ≤ δ ^ 2 * (m : ℝ) / (256 * (k : ℝ)))
    (lens : Fin s → ℕ) (hlens : ∀ b : Fin s, 3 ≤ lens b ∧ lens b ≤ B)
    (hL_sum : L_conn + ∑ b : Fin s, (lens b + L_conn) = L)
    (hs_le_Smax : s ≤ S_max)
    {u v : V} (huv : u ≠ v) (dirs : Fin L → Bool) :
    D.ContainsOrientedPathFromTo dirs u v := by
  let r_sz : ℕ := Nat.floor ((δ / 8) * (m : ℝ))
  let lens_nat : ℕ → ℕ := fun b ↦ if h : b < s then lens ⟨b, h⟩ else 0
  let off : ℕ → ℕ := Nat.rec L_conn (fun b acc ↦ acc + lens_nat b + L_conn)
  have hoff_step : ∀ b, off (b + 1) = off b + lens_nat b + L_conn := fun _ ↦ rfl
  have hoff_sum : ∀ t : ℕ,
      off t = L_conn + ∑ b : Fin t, (lens_nat b.val + L_conn) := fun t ↦ by
    induction t with
    | zero => simp [off]
    | succ t ih => rw [hoff_step, ih, Fin.sum_univ_castSucc]; simp [add_assoc]
  have hoff_s : off s = L := by
    rw [hoff_sum s, show (∑ b : Fin s, (lens_nat b.val + L_conn)) =
      ∑ b : Fin s, (lens b + L_conn) from sum_congr rfl fun b _ ↦ by simp [lens_nat, b.isLt],
      hL_sum]
  have hoff_mono : ∀ a b : ℕ, a ≤ b → off a ≤ off b := fun a b hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step m' _ ih => exact ih.trans (by rw [hoff_step]; omega)
  have hoff_le : ∀ t : ℕ,
      t ≤ s → off t ≤ L := fun t ht ↦ (hoff_mono t s ht).trans hoff_s.le
  let connStart : ℕ → ℕ := fun i ↦ if i = 0 then 0 else off (i - 1) + lens_nat (i - 1)
  have hconn_le : ∀ i : Fin (s + 1), connStart i.val + L_conn ≤ L := fun i ↦ by
    by_cases hi0 : i.val = 0
    · simp only [connStart, hi0, ↓reduceIte, zero_add]; exact hoff_le 0 (Nat.zero_le s)
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
      simp only [connStart, hi0, ↓reduceIte]
      rw [show off (i.val - 1) + lens_nat (i.val - 1) + L_conn = off i.val by
        rw [← hoff_step (i.val - 1), Nat.sub_add_cancel hi1]]
      exact hoff_le i.val (by omega)
  have hblk_le : ∀ b : Fin s, off b.val + lens_nat b.val ≤ L := fun b ↦
    (show off b.val + lens_nat b.val ≤ off (b.val + 1) by rw [hoff_step]; omega).trans
      (hoff_le (b.val + 1) b.isLt)
  let blockDirs_nat : (q : ℕ) → Fin (lens_nat q) → Bool := fun q i ↦
    if hq : q < s then subDirs dirs (off q) (lens_nat q) (hblk_le ⟨q, hq⟩) i else true
  let connDirs : Fin (s + 1) → Fin L_conn → Bool :=
    fun i ↦ subDirs dirs (connStart i.val) L_conn (hconn_le i)
  let walk : Fin s → ℕ → ZMod k := fun b ↦
    walkAux (fun t ↦ if h : t < lens_nat b.val then blockDirs_nat b.val ⟨t, h⟩ else true)
  obtain ⟨r, hu_bound⟩ := exists_balanced_walk_shifts hδ0 hδ2 hk0 hB_pos hsqrt_δ
    hm_r_Smax hB_ub hmiss hL_ub lens lens_nat (fun b ↦ by simp [lens_nat, b.isLt])
    hlens hL_sum hs_le_Smax walk
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hgood_sz : ∀ j : ZMod k, 2 * s + 3 ≤ #(W_good j) := fun j ↦ by
    have h1 := hWgood_card j
    have h2 : (3 / 4 : ℝ) * (m : ℝ) ≤ (1 - δ / 8 - 2 * ε) * (m : ℝ) := by
      have hcoef : 3 / 4 ≤ 1 - δ / 8 - 2 * ε := by linarith only [hδ2, hε_δ]
      exact mul_le_mul_of_nonneg_right hcoef hm_nn
    have h3 : (2 * (s : ℝ) + 3 : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) := by
      have hs_r : (s : ℝ) ≤ (S_max : ℝ) := Nat.cast_le.mpr hs_le_Smax
      linarith only [hs_r, hm_r_good]
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith only [h1, h2, h3])
  let target : ℕ → ZMod k := fun i ↦
    if h : i / 2 < s then
      if i % 2 = 0 then r ⟨i / 2, h⟩ + walk ⟨i / 2, h⟩ 0
      else r ⟨i / 2, h⟩ + walk ⟨i / 2, h⟩ (lens_nat (i / 2))
    else 0
  obtain ⟨p, hp_inj, hp_0, hp_last, hp_good⟩ :=
    exists_good_endpoints W_good huv s target hgood_sz
  have hC_le : ((s + 1) * (L_conn + 1) + (2 * s + 2) : ℝ) ≤ (C_res : ℝ) := by
    have : (s + 1) * (L_conn + 1) + (2 * s + 2) ≤ C_res := by
      rw [hC_eq]; nlinarith only [hs_le_Smax]
    exact_mod_cast this
  have hC_conn_nu :
      ((s + 1) * (L_conn + 1) + (2 * s + 2) : ℝ) ≤ (ν ^ 2 / 8) * (Fintype.card V : ℝ) := by
    rw [hn_eq]; linarith only [(div_le_iff₀ (by positivity : 0 < ν ^ 2 / 8)).mp hC_nu, hC_le]
  have hC_conn_14τ :
      ((s + 1) * (L_conn + 1) + (2 * s + 2) : ℝ) + 3 ≤
        (1 - 4 * τ) * (Fintype.card V : ℝ) := by
    rw [hn_eq]; linarith only [(div_le_iff₀ (sub_pos.mpr h4τ)).mp hC_14τ, hC_le]
  have hL_conn_ub : (L_conn : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 4 := by
    rw [hn_eq]; linarith only [(div_le_iff₀ (by positivity : 0 < ν ^ 3)).mp hLc_ub]
  obtain ⟨conns, hconns_end, hconns_disj, hconns_ep⟩ := exists_all_connectors hD hdeg hν0
    hν4 hντ hτη hντη h4τ (Nat.ceil_le.mpr hL_conn_ge) hL_conn_ub hC_conn_nu hC_conn_14τ
    p hp_inj connDirs
  let UsedConn : Finset V := univ.biUnion fun i : Fin (s + 1) ↦ univ.image (conns i)
  have hUsedConn_card : #UsedConn ≤ (s + 1) * (L_conn + 1) := by
    calc #UsedConn ≤ ∑ _i : Fin (s + 1), (L_conn + 1) :=
          card_biUnion_le.trans (sum_le_sum fun _ _ ↦ (card_image_le).trans (by simp))
      _ = (s + 1) * (L_conn + 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hp_in_conns :
      ∀ j : Fin (2 * s + 2), ∃ i : Fin (s + 1), ∃ c, p j = conns i c := fun j ↦ by
    refine ⟨⟨j.val / 2, by omega⟩, ?_⟩
    by_cases hj : j.val % 2 = 0
    · exact ⟨0, (hconns_end ⟨j.val / 2, by omega⟩).1.symm ▸
        congrArg p (Fin.ext (by dsimp; omega))⟩
    · exact ⟨Fin.last L_conn,
        (hconns_end ⟨j.val / 2, by omega⟩).2.symm ▸ congrArg p (Fin.ext (by dsimp; omega))⟩
  have hp_in_UsedConn : ∀ j : Fin (2 * s + 2), p j ∈ UsedConn := fun j ↦ by
    obtain ⟨i, c, hpc⟩ := hp_in_conns j
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨c, mem_univ _, hpc.symm⟩⟩
  have hCres_bound : ((s + 1) * (L_conn + 1) + 2 * s : ℝ) ≤ (d / 4) * (r_sz : ℝ) := by
    have hd_pos : 0 < d := by linarith only [hε0, hε_d]
    have h1 : ((s + 1) * (L_conn + 1) + 2 * s : ℝ) ≤ (C_res : ℝ) := by
      have : (s + 1) * (L_conn + 1) + 2 * s ≤ C_res := by rw [hC_eq]; nlinarith only [hs_le_Smax]
      exact_mod_cast this
    have h2 : (C_res : ℝ) ≤ (d / 4) * ((δ / 16) * (m : ℝ)) := by
      have := (div_le_iff₀ (by positivity : 0 < d * (δ / 16))).mp hm_r_Cres; linarith only [this]
    have hd4_nn : 0 ≤ d / 4 := by linarith only [hd_pos]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hr_lb hd4_nn))
  have hRes_d : ∀ j : ZMod k, (d / 2) * (#(W_res j) : ℝ) ≤
      (d - ε) * (#(W_res j) : ℝ) - (d / 4) * (#(W_res j) : ℝ) := fun j ↦ by
    have hw_nn : (0 : ℝ) ≤ (#(W_res j) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hε_d, hw_nn]
  have hRes_eps : ∀ j : ZMod k, (m : ℝ) * ε < (d / 2) * (#(W_res j) : ℝ) := fun j ↦ by
    rw [hWres_card j]
    have h1 :
        (m : ℝ) * ε ≤ (m : ℝ) * (d * δ / 64) := mul_le_mul_of_nonneg_left hε_dδ hm_nn
    have hd_pos : 0 < d := by linarith only [hε0, hε_d]
    have h2 : (d / 2) * ((δ / 16) * (m : ℝ)) ≤ (d / 2) * (r_sz : ℝ) :=
      mul_le_mul_of_nonneg_left hr_lb (by linarith only [hd_pos])
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have h3 : (m : ℝ) * (d * δ / 64) < (d / 2) * ((δ / 16) * (m : ℝ)) := by
      have h_pos : 0 < d * δ * (m : ℝ) := by positivity
      linarith only [h_pos]
    linarith only [h1, h2, h3]
  have hRes_two : ∀ j : ZMod k, 2 ≤ (d - ε) * ((d / 2) * (#(W_res j) : ℝ)) := fun j ↦ by
    rw [hWres_card j]
    have hd_pos : 0 < d := by linarith only [hε0, hε_d]
    have h1 : (2 : ℝ) ≤ (d / 4) * (d * ((δ / 16) * (m : ℝ))) := by
      have := (div_le_iff₀ (by positivity : 0 < d ^ 2 * (δ / 16))).mp hm_r_two
      nlinarith only [this]
    have h2 : (d / 4) * (d * ((δ / 16) * (m : ℝ))) ≤ (d - ε) * ((d / 2) * (r_sz : ℝ)) := by
      have hr' : (d / 2) * ((δ / 16) * (m : ℝ)) ≤ (d / 2) * (r_sz : ℝ) :=
        mul_le_mul_of_nonneg_left hr_lb (by linarith only [hd_pos])
      have h_id : (d / 4) * (d * ((δ / 16) * (m : ℝ))) =
          (d / 2) * ((d / 2) * ((δ / 16) * (m : ℝ))) := by ring
      have hnn : 0 ≤ (d / 2) * ((δ / 16) * (m : ℝ)) := by positivity
      nlinarith only [h_id, hε_d, hd_pos, hr', hnn]
    exact h1.trans h2
  have hEps_main : (m : ℝ) * ε ≤ (δ / 4) * (m : ℝ) := by
    have hε_4 : ε ≤ δ / 4 := by linarith only [hε_δ, hδ0]
    have h1 := mul_le_mul_of_nonneg_left hε_4 hm_nn
    linarith only [h1]
  have hStep_main : (m : ℝ) * ε < (d - ε) * ((δ / 4) * (m : ℝ)) := by
    have hd_pos : 0 < d := by linarith only [hε0, hε_d]
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hδm : 0 < (δ / 4) * (m : ℝ) := by positivity
    have h1 : (3 * d / 4) * ((δ / 4) * (m : ℝ)) ≤ (d - ε) * ((δ / 4) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε_d]) hδm.le
    have h2 :
        (m : ℝ) * ε ≤ (m : ℝ) * (d * δ / 64) := mul_le_mul_of_nonneg_left hε_dδ hm_nn
    have hpos : 0 < (d * δ / 64) * (m : ℝ) := by positivity
    linarith only [h1, h2, hpos]
  obtain ⟨blks, hblks_end, hblks_nconn, hblks_disj⟩ := exists_all_blocks D hk3 hε0 hm_pos
    W W_res W_main W_good hWcard hWdisj hWres_sub hWres_card hWmain_eq hWreg hWgood_deg
    lens_nat blockDirs_nat (fun b hb ↦ by simp [lens_nat, hb, (hlens ⟨b, hb⟩).1]) r walk
    (fun _ ↦ rfl) (fun b t' ht' ↦ by dsimp only [walk]; rw [walkAux_succ]; simp [ht'])
    hu_bound p hp_inj hp_good UsedConn hUsedConn_card hp_in_UsedConn hr_ub hCres_bound
    hRes_d hRes_eps hRes_two hEps_main hStep_main (hd_one.trans (by norm_num))
  let blks' : ∀ q : Fin s,
      (orientedPath (lens_nat q.val)
        (subDirs dirs (off q.val) (lens_nat q.val) (hblk_le q))).Copy D :=
    fun q ↦ recastCopy rfl (fun i ↦ by dsimp [blockDirs_nat]; rw [dite_eq_left q.isLt]) (blks q)
  have hblks'_eq : ∀ q x, blks' q x = blks q x := fun q x ↦ recastCopy_apply rfl _ (blks q) x
  refine concat_blocks_and_connectors lens_nat off rfl hoff_step hoff_s hoff_le hblk_le connStart
    (fun _ ↦ rfl) rfl hconn_le p hp_inj hp_0 hp_last conns hconns_end hconns_disj hconns_ep
    hp_in_conns blks'
    (fun q ↦ by simp only [hblks'_eq]; exact hblks_end q)
    (fun q a ha0 hal i c h ↦ by
      rw [hblks'_eq] at h
      exact hblks_nconn q (a.cast rfl)
        (fun h0 ↦ ha0 (Fin.ext (by simpa using congrArg Fin.val h0)))
        (fun hl ↦ hal (Fin.ext (by simpa using congrArg Fin.val hl)))
        (h ▸ mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ (mem_univ c)⟩))
    (fun q₁ q₂ hne a b ha0 hal hb0 hbl h ↦ by
      rw [hblks'_eq, hblks'_eq] at h
      exact hblks_disj q₁ q₂ hne _ _
        (fun h0 ↦ ha0 (Fin.ext (by simpa using congrArg Fin.val h0)))
        (fun hl ↦ hal (Fin.ext (by simpa using congrArg Fin.val hl)))
        (fun h0 ↦ hb0 (Fin.ext (by simpa using congrArg Fin.val h0)))
        (fun hl ↦ hbl (Fin.ext (by simpa using congrArg Fin.val hl))) h)

private lemma exists_almostSpanning_thresholds.{u}
    {η ν τ δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hν0 : 0 < ν) (hντ : ν ≤ τ)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (N₁ : ℕ) :
    ∃ (d ε : ℝ) (N₀_reg T_max L_conn S_max C_res M_min n₀ L_min : ℕ),
      0 < d ∧ d ≤ 1 / 16 ∧ 0 < ε ∧ Real.sqrt ε ≤ min (ν / 16) (η / 48) ∧
      d + ε + 2 * Real.sqrt ε ≤ min (η / 8) (ν ^ 2 / 8) ∧
      Real.sqrt ε ≤ δ / 16 ∧ ε ≤ d * δ / 64 ∧ ε ≤ d / 4 ∧
      ε ≤ δ / 16 ∧ ε ≤ 1 / 16 ∧ 0 < T_max ∧
      (∀ {V : Type u} [Fintype V] (D : Digraph V),
        N₀_reg ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
        η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
        ∃ (k m : ℕ) (U : Fin k → Finset V) (R : Digraph (Fin k)),
          max N₁ 4 ≤ k ∧ 0 < k ∧ k ≤ T_max ∧ 4 ≤ m ∧
          (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧ (∀ i, #(U i) = m) ∧
          (Fintype.card V : ℝ) - (k : ℝ) * (m : ℝ) ≤
            4 * Real.sqrt ε * (Fintype.card V : ℝ) ∧
          R.IsLoopless ∧
          (∀ i j, R.Adj i j →
            D.IsDirUniform ε (U i) (U j) ∧ d ≤ D.dirPairDensity (U i) (U j)) ∧
          R.IsRobustOutExpander (ν / 2) (2 * τ) ∧
          ∀ i, (η / 2) * (k : ℝ) ≤ (R.outDegree i : ℝ) ∧
            (η / 2) * (k : ℝ) ≤ (R.inDegree i : ℝ)) ∧
      2 / ν ^ 3 ≤ (L_conn : ℝ) ∧ L_min = 2 * L_conn + 3 ∧
      (S_max : ℝ) = (Nat.ceil (1024 * (T_max : ℝ) ^ 2 / δ ^ 2) : ℝ) + 1 ∧
      C_res = (S_max + 1) * (L_conn + 3) ∧
      16 / δ ≤ (M_min : ℝ) ∧ 4 * (C_res : ℝ) / (d * (δ / 16)) ≤ (M_min : ℝ) ∧
      8 / (d ^ 2 * (δ / 16)) ≤ (M_min : ℝ) ∧
      (4 / 3 : ℝ) * (2 * (S_max : ℝ) + 3) ≤ (M_min : ℝ) ∧
      8 * (S_max : ℝ) / δ ≤ (M_min : ℝ) ∧
      (2 * (L_conn : ℝ) + 6) * 256 * (T_max : ℝ) / δ ^ 2 ≤ (M_min : ℝ) ∧
      1 ≤ n₀ ∧ 1 ≤ L_min ∧ N₀_reg ≤ n₀ ∧ 2 * T_max * M_min ≤ n₀ ∧
      (C_res : ℝ) / (ν ^ 2 / 8) ≤ (n₀ : ℝ) ∧
      ((C_res : ℝ) + 3) / (1 - 4 * τ) ≤ (n₀ : ℝ) ∧
      4 * (L_conn : ℝ) / ν ^ 3 ≤ (n₀ : ℝ) := by
  let d : ℝ := min (η / 16) (ν ^ 2 / 16)
  have hd0 : 0 < d := lt_min (by linarith) (by positivity)
  have hd_η : d ≤ η / 16 := min_le_left _ _
  have hd_one : d ≤ 1 / 16 := hd_η.trans (by linarith)
  let s_eps : ℝ := min (min (ν / 16) (η / 48)) (min (ν ^ 2 / 48) (min (δ / 16) (d * δ / 64)))
  have hs_eps_pos : 0 < s_eps := by
    dsimp [s_eps]; refine lt_min (lt_min ?_ ?_) (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
  have hs_eps_le1 : s_eps ≤ 1 := by
    have : s_eps ≤ d * δ / 64 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith only [this, hd_one, hd0, hδ2, hδ0]
  let ε : ℝ := s_eps ^ 2
  have hε0 : 0 < ε := sq_pos_of_pos hs_eps_pos
  have hsqrt_eq : Real.sqrt ε = s_eps := Real.sqrt_sq hs_eps_pos.le
  have hε_le_sq : ε ≤ s_eps := by dsimp [ε]; nlinarith only [hs_eps_pos, hs_eps_le1]
  have hsqrt : Real.sqrt ε ≤ min (ν / 16) (η / 48) := hsqrt_eq.symm ▸ min_le_left _ _
  have hd_ub : d + ε + 2 * Real.sqrt ε ≤ min (η / 8) (ν ^ 2 / 8) := by
    have hs_η : s_eps ≤ η / 48 := (min_le_left _ _).trans (min_le_right _ _)
    have hs_ν : s_eps ≤ ν ^ 2 / 48 := (min_le_right _ _).trans (min_le_left _ _)
    have hd_ν : d ≤ ν ^ 2 / 16 := min_le_right _ _
    rw [hsqrt_eq]
    exact le_min (by linarith only [hd_η, hε_le_sq, hs_η])
      (by linarith only [hd_ν, hε_le_sq, hs_ν])
  have hsqrt_δ : Real.sqrt ε ≤ δ / 16 :=
    hsqrt_eq.symm ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_dδ : ε ≤ d * δ / 64 :=
    hε_le_sq.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε_d : ε ≤ d / 4 := by nlinarith only [hε_dδ, hδ2, hd0]
  have hε_δ : ε ≤ δ / 16 := by nlinarith only [hε_dδ, hd_one, hδ0]
  have hε_16 : ε ≤ 1 / 16 := by linarith only [hε_δ, hδ2]
  obtain ⟨N₀_reg, T_max, hT_pos, hreg⟩ :=
    exists_regular_reduced_robustOutExpander.{u}
      (max N₁ 4) hε0 hd0 hν0 hντ hη hη1 hsqrt hd_ub
  let L_conn : ℕ := Nat.ceil (2 / ν ^ 3)
  let L_min : ℕ := 2 * L_conn + 3
  let S_max : ℕ := Nat.ceil (1024 * (T_max : ℝ) ^ 2 / δ ^ 2) + 1
  let C_res : ℕ := (S_max + 1) * (L_conn + 3)
  let M_min : ℕ := max (Nat.ceil (16 / δ))
    (max (Nat.ceil (4 * (C_res : ℝ) / (d * (δ / 16))))
      (max (Nat.ceil (8 / (d ^ 2 * (δ / 16))))
        (max (Nat.ceil ((4 / 3 : ℝ) * (2 * (S_max : ℝ) + 3)))
          (max (Nat.ceil (8 * (S_max : ℝ) / δ))
            (Nat.ceil ((2 * (L_conn : ℝ) + 6) * 256 * (T_max : ℝ) / δ ^ 2))))))
  let n₀ : ℕ := max 1 (max N₀_reg (max (2 * T_max * M_min)
    (max (Nat.ceil ((C_res : ℝ) / (ν ^ 2 / 8)))
      (max (Nat.ceil (((C_res : ℝ) + 3) / (1 - 4 * τ)))
        (Nat.ceil (4 * (L_conn : ℝ) / ν ^ 3))))))
  refine ⟨d, ε, N₀_reg, T_max, L_conn, S_max, C_res, M_min, n₀, L_min,
    hd0, hd_one, hε0, hsqrt, hd_ub, hsqrt_δ, hε_dδ, hε_d, hε_δ, hε_16, hT_pos,
    fun D hn hDe hde ↦ hreg D hn hDe hde, Nat.le_ceil _, rfl, by simp [S_max], rfl,
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _)),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))),
    le_max_left _ _, by dsimp [L_min]; omega,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))))⟩

private lemma exists_almostSpanning_with_params.{u}
    {η ν τ δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hν0 : 0 < ν) (hντ : ν ≤ τ)
    (hν4 : ν ≤ 1 / 4) (hτη : 2 * τ < η) (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (τ_ham : ℝ) (h2τ_ham : 2 * τ ≤ τ_ham)
    (N₁ : ℕ) (hN₁ : 3 ≤ N₁)
    (hkot : ∀ {W : Type} [Fintype W] (R : Digraph W),
      R.IsLoopless → N₁ ≤ Fintype.card W → R.IsRobustOutExpander (ν / 2) τ_ham →
      (∀ v : W, (η / 2) * (Fintype.card W : ℝ) ≤ (R.outDegree v : ℝ) ∧
        (η / 2) * (Fintype.card W : ℝ) ≤ (R.inDegree v : ℝ)) →
      R.HasDirectedHamiltonCycle) :
    ∃ n₀ L_min : ℕ, 1 ≤ n₀ ∧ 1 ≤ L_min ∧
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
        η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
        ∀ {u v : V}, u ≠ v →
        ∀ {L : ℕ}, L_min ≤ L → (L + 1 : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ) →
        ∀ dirs : Fin L → Bool, D.ContainsOrientedPathFromTo dirs u v := by
  obtain ⟨d, ε, N₀_reg, T_max, L_conn, S_max, C_res, M_min, n₀, L_min,
    hd0, hd_one, hε0, _, _, hsqrt_δ, hε_dδ, hε_d, hε_δ, _, hT_pos, hreg,
    hL_conn_ge, hL_min_eq, hS_max_eq, hC_eq, hM_16δ, hM_Cres, hM_two, hM_good, hM_Smax, hM_B,
    hn₀_1, hL_min_1, hn₀_reg, hn₀_Mmin, hn₀_nu, hn₀_14τ, hn₀_Lc⟩ :=
    exists_almostSpanning_thresholds.{u} hη hη1 hν0 hντ hδ0 hδ2 N₁
  refine ⟨n₀, L_min, hn₀_1, hL_min_1, fun {V} _ D hn₀ hD hdeg {u v} huv {L} hL_min
      hL_ub dirs ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨k, m, U, R, hkt₀, hk0, hkT, hm4, hUdisj, hUcard, hmiss, hRloop, hRpairs, hRexp,
    hRdeg⟩ := hreg D (hn₀_reg.trans hn₀) hD hdeg
  have hk_3 : 3 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have hRham := hkot (W := Fin k) R hRloop (by simpa using (by omega : N₁ ≤ k))
    (hRexp.mono le_rfl le_rfl h2τ_ham) (by simpa using hRdeg)
  rw [hasDirectedHamiltonCycle_def, Fintype.card_fin] at hRham
  obtain ⟨ψ, hψ⟩ := hRham
  have hm_ge_Mmin : M_min ≤ m := by
    have h4sq : 4 * Real.sqrt ε ≤ 1 / 2 := by linarith only [hsqrt_δ, hδ2]
    have hkm_ge : (n : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hmiss, h4sq, hn_pos, hk_nn, hm_nn]
    have h2T_r : (2 : ℝ) * (T_max : ℝ) * (M_min : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn₀_Mmin.trans hn₀
    have hT_pos_r : (0 : ℝ) < (T_max : ℝ) := Nat.cast_pos.mpr hT_pos
    have hk_le_T : (k : ℝ) ≤ (T_max : ℝ) := Nat.cast_le.mpr hkT
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hle : (2 : ℝ) * (T_max : ℝ) * (M_min : ℝ) ≤ 2 * (T_max : ℝ) * (m : ℝ) := by
      nlinarith only [h2T_r, hkm_ge, hk_le_T, hm_nn]
    exact_mod_cast le_of_mul_le_mul_left hle (by positivity)
  have hm_r_M : (M_min : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge_Mmin
  have hm_r_16δ : 16 / δ ≤ (m : ℝ) := hM_16δ.trans hm_r_M
  have hm_pos : 0 < m := by omega
  let W : ZMod k → Finset V := fun i ↦ U (ψ i)
  have hWcard : ∀ i, #(W i) = m := fun i ↦ hUcard (ψ i)
  have hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j) := fun i j hij ↦
    hUdisj (ψ i) (ψ j) (ψ.injective.ne hij)
  have hWreg : ∀ i, D.IsDirUniform ε (W i) (W (i + 1)) ∧
      d ≤ D.dirPairDensity (W i) (W (i + 1)) := fun i ↦ hRpairs (ψ i) (ψ (i + 1)) (hψ i)
  let r_sz : ℕ := Nat.floor ((δ / 8) * (m : ℝ))
  have hr_ub : (r_sz : ℝ) ≤ (δ / 8) * (m : ℝ) := Nat.floor_le (by positivity)
  have hr_lb : (δ / 16) * (m : ℝ) ≤ (r_sz : ℝ) := by
    have h1 : 1 ≤ (δ / 16) * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm_r_16δ (by positivity : 0 ≤ δ / 16)
      rwa [show δ / 16 * (16 / δ) = 1 by field_simp] at this
    have h2 : (δ / 8) * (m : ℝ) < (r_sz : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h1, h2]
  have hr_pos : 0 < r_sz := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hr_lb)
  have hεr : (m : ℝ) * ε ≤ (r_sz : ℝ) := by
    have h1 : (m : ℝ) * ε ≤ (m : ℝ) * (δ / 16) :=
      mul_le_mul_of_nonneg_left hε_δ (Nat.cast_nonneg m)
    linarith only [h1, hr_lb]
  obtain ⟨W_res, W_main, W_good, hWres_sub, hWres_card, hWmain_eq, _, hWgood_card,
    hWgood_deg⟩ :=
    exists_reservoir_and_good_of_dirUniform_cycle D hε0 hm_pos hδ0 hδ2 hεr hr_pos W hWcard hWreg
  let B : ℕ := Nat.floor (δ ^ 2 * (m : ℝ) / (256 * (k : ℝ)))
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hB_ge_2L6 : 2 * L_conn + 6 ≤ B := by
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
    have hm_r_B := hM_B.trans hm_r_M
    have h1 : (2 * (L_conn : ℝ) + 6) * (256 * (T_max : ℝ)) ≤ δ ^ 2 * (m : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < δ ^ 2)).mp hm_r_B; linarith only [this]
    have hkT_r : (k : ℝ) ≤ (T_max : ℝ) := Nat.cast_le.mpr hkT
    have hLc_nn : (0 : ℝ) ≤ (L_conn : ℝ) := Nat.cast_nonneg _
    push_cast; nlinarith only [h1, hkT_r, hLc_nn]
  obtain ⟨s, lens, hs1, hlens, hL_sum, hs_ub⟩ :=
    exists_orientedPath_block_decomp L L_conn B hB_ge_2L6 (hL_min_eq ▸ hL_min)
  have hs_le_Smax : s ≤ S_max := by
    have hB_lb : δ ^ 2 * (m : ℝ) / (512 * (k : ℝ)) ≤ (B : ℝ) := by
      have hB_ge6 : (6 : ℝ) ≤ δ ^ 2 * (m : ℝ) / (256 * (k : ℝ)) := by
        have h1 : (6 : ℝ) ≤ (2 * (L_conn : ℝ) + 6) := by
          linarith only [Nat.cast_nonneg (α := ℝ) L_conn]
        have h2 : (2 * (L_conn : ℝ) + 6) ≤ (B : ℝ) := by exact_mod_cast hB_ge_2L6
        exact h1.trans (h2.trans (Nat.floor_le (by positivity)))
      have hflt : δ ^ 2 * (m : ℝ) / (256 * (k : ℝ)) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith only [hB_ge6, hflt, show δ ^ 2 * (m : ℝ) / (256 * (k : ℝ)) =
        2 * (δ ^ 2 * (m : ℝ) / (512 * (k : ℝ))) by ring]
    have hB_pos_r : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have h4sq : 4 * Real.sqrt ε ≤ 1 / 2 := by linarith only [hsqrt_δ, hδ2]
    have hL_le_2km : (L : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hL_ub, hmiss, h4sq, hδ0, hn_pos, hk_nn, hm_nn]
    have hLB_le : (L : ℝ) / (B : ℝ) ≤ 1024 * (T_max : ℝ) ^ 2 / δ ^ 2 := by
      rw [div_le_iff₀ hB_pos_r]
      have hprod : (1024 * (T_max : ℝ) ^ 2 / δ ^ 2) * (δ ^ 2 * (m : ℝ) / (512 * (k : ℝ))) =
          2 * ((T_max : ℝ) ^ 2 / (k : ℝ)) * (m : ℝ) := by
        field_simp [hk_pos_r.ne', hδ0.ne']; ring
      have hTk : (k : ℝ) ≤ (T_max : ℝ) ^ 2 / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos_r, ← sq]
        exact pow_le_pow_left₀ hk_pos_r.le (Nat.cast_le.mpr hkT) 2
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : 2 * (k : ℝ) * (m : ℝ) ≤
          (1024 * (T_max : ℝ) ^ 2 / δ ^ 2) * (δ ^ 2 * (m : ℝ) / (512 * (k : ℝ))) := by
        rw [hprod]; nlinarith only [hTk, hm_nn]
      have h2 := mul_le_mul_of_nonneg_left hB_lb
        (by positivity : 0 ≤ 1024 * (T_max : ℝ) ^ 2 / δ ^ 2)
      linarith only [hL_le_2km, h1, h2]
    have hceil := Nat.le_ceil (1024 * (T_max : ℝ) ^ 2 / δ ^ 2)
    exact (Nat.cast_le (α := ℝ)).mp (by linarith only [hs_ub, hLB_le, hceil, hS_max_eq])
  have hn₀_r : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn₀
  exact exists_almostSpanning_embed D hD hdeg hν0 hν4 hντ hτη hντη h4τ hδ0 hδ2 hε0
    hd_one hsqrt_δ hε_dδ hε_d hε_δ hk_3 hk0 hm_pos rfl hmiss hL_ub hL_conn_ge
    (hn₀_nu.trans hn₀_r) (hn₀_14τ.trans hn₀_r) (hn₀_Lc.trans hn₀_r)
    (hM_Cres.trans hm_r_M) (hM_two.trans hm_r_M) (hM_good.trans hm_r_M) (hM_Smax.trans hm_r_M)
    hC_eq W W_res W_main W_good hWcard hWdisj hWres_sub hWres_card hWmain_eq hWreg
    (fun i ↦ (hWgood_card i).le) hWgood_deg hr_ub hr_lb (by omega) (Nat.floor_le (by positivity))
    lens hlens hL_sum.symm hs_le_Smax huv dirs

/-- **Almost-spanning oriented path embedding in robust out-expanders**: for every `η > 0`,
there exists `τ₀ > 0` such that for all `0 < ν ≤ τ ≤ τ₀` and `0 < δ ≤ 1 / 2`, there
exist `n₀, L_min ≥ 1` such that every robust `(ν, τ)`-out-expander `D` on a finite type `V`
with `n₀ ≤ |V|` and `η * |V| ≤ D.minSemidegree`, every distinct `u ≠ v : V`, every length
`L` with `L_min ≤ L` and `(L + 1 : ℝ) ≤ (1 - δ) * |V|`, and every orientation tuple
`dirs : Fin L → Bool`, satisfies `D.ContainsOrientedPathFromTo dirs u v`. -/
theorem exists_almostSpanning_orientedPath_between_of_isRobustOutExpander.{u}
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ {ν τ δ : ℝ}, 0 < ν → ν ≤ τ → τ ≤ τ₀ → 0 < δ → δ ≤ 1 / 2 →
        ∃ n₀ L_min : ℕ, 1 ≤ n₀ ∧ 1 ≤ L_min ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            ∀ {u v : V}, u ≠ v →
            ∀ {L : ℕ}, L_min ≤ L → (L + 1 : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ) →
            ∀ dirs : Fin L → Bool, D.ContainsOrientedPathFromTo dirs u v := by
  obtain ⟨τ_ham, hτ_ham, hkot⟩ := robust_out_expander_hamilton_cycle.{0} (half_pos hη)
  let τ₀ : ℝ := min (τ_ham / 2) (min (η / 3) (1 / 8))
  have hτ₀ : 0 < τ₀ := lt_min (half_pos hτ_ham) (lt_min (by linarith) (by norm_num))
  refine ⟨τ₀, hτ₀, fun {ν τ δ} hν0 hντ hττ₀ hδ0 hδ2 ↦ ?_⟩
  by_cases hη1 : η ≤ 1
  · have h2τ_ham : 2 * τ ≤ τ_ham := by
      have : τ ≤ τ_ham / 2 := hττ₀.trans (min_le_left _ _); linarith
    have hν2_ham : ν / 2 ≤ τ_ham := by linarith
    have hτ_η3 : τ ≤ η / 3 := hττ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hτ_8 : τ ≤ 1 / 8 := hττ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hν4 : ν ≤ 1 / 4 := by linarith
    have hτη : 2 * τ < η := by linarith
    have h4τ : 4 * τ < 1 := by linarith
    have hντη : ν ^ 2 / 2 < τ * η := by
      have h1 : ν ^ 2 ≤ τ ^ 2 := sq_le_sq' (by linarith) hντ
      have h2 : τ ^ 2 ≤ τ * (η / 3) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hτ_η3 (hν0.le.trans hντ)
      have hτη_pos : 0 < τ * η := mul_pos (hν0.trans_le hντ) hη
      linarith
    obtain ⟨N₁, hN₁, hkot_inst⟩ := hkot (half_pos hν0) hν2_ham
    exact exists_almostSpanning_with_params.{u} hη hη1 hν0 hντ hν4 hτη hντη h4τ
      hδ0 hδ2 τ_ham h2τ_ham N₁ hN₁ hkot_inst
  · refine ⟨1, 1, le_rfl, le_rfl, fun {V} _ D hn1 _ hdeg {u} _ _ _ _ _ _ ↦ ?_⟩
    exfalso; classical
    have hout_le : D.outDegree u ≤ Fintype.card V := by
      rw [outDegree_eq_card_filter]; exact (card_filter_le _ _).trans_eq card_univ
    have hle : (D.minSemidegree : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr ((D.minSemidegree_le_outDegree u).trans hout_le)
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn1
    nlinarith [lt_of_not_ge hη1]

/-- **Avoiding corollary of almost-spanning oriented path embedding**: under the same parameter
hierarchy, given any forbidden vertex set `F : Finset V` with
`(#F : ℝ) ≤ min (ν / 4) (η / 4) * |V|`, distinct `u, v ∉ F`, and
`L ∈ [L_min, (1 - δ) * #(univ \ F) - 1]`, `D` contains an injective oriented path
`f : (orientedPath L dirs).Copy D` avoiding `F` from `u` to `v`. -/
theorem exists_almostSpanning_orientedPath_between_avoiding_of_isRobustOutExpander.{u}
    {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ {ν τ δ : ℝ}, 0 < ν → ν ≤ τ → τ ≤ τ₀ → 0 < δ → δ ≤ 1 / 2 →
        ∃ n₀ L_min : ℕ, 1 ≤ n₀ ∧ 1 ≤ L_min ∧
          ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) (F : Finset V),
            n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
            (#F : ℝ) ≤ min (ν / 4) (η / 4) * (Fintype.card V : ℝ) →
            ∀ {u v : V}, u ∉ F → v ∉ F → u ≠ v →
            ∀ {L : ℕ}, L_min ≤ L → (L + 1 : ℝ) ≤ (1 - δ) * (#(univ \ F) : ℝ) →
            ∀ dirs : Fin L → Bool,
              ∃ f : (orientedPath L dirs).Copy D,
                f 0 = u ∧ f (Fin.last L) = v ∧ ∀ i : Fin (L + 1), f i ∉ F := by
  obtain ⟨τ₀_inner, hτ₀_inner, hcov⟩ :=
    exists_almostSpanning_orientedPath_between_of_isRobustOutExpander.{u} (half_pos hη)
  refine ⟨τ₀_inner / 2, half_pos hτ₀_inner,
    fun {ν τ δ} hν0 hντ hττ₀ hδ0 hδ2 ↦ ?_⟩
  obtain ⟨n₀_in, L_min, hn₀_in, hL_min, hmain⟩ :=
    hcov (ν := ν / 2) (τ := 2 * τ) (δ := δ)
      (half_pos hν0) (by linarith) (by linarith) hδ0 hδ2
  refine ⟨2 * n₀_in, L_min, by omega, hL_min, fun {V} _ _ D F hn₀ hD hdeg hF {u v} hu hv huv
      {L} hL_lo hL_hi dirs ↦ ?_⟩
  classical
  have hn_pos : 0 < Fintype.card V := by omega
  have hη1 : η ≤ 1 := by
    have hout_le : D.outDegree u ≤ Fintype.card V := by
      rw [outDegree_eq_card_filter]; exact (card_filter_le _ _).trans_eq card_univ
    have hle : (D.minSemidegree : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr ((D.minSemidegree_le_outDegree u).trans hout_le)
    have hn_r : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
    nlinarith
  have hF_ν : (#F : ℝ) ≤ (ν / 4) * (Fintype.card V : ℝ) :=
    hF.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hF_η : (#F : ℝ) ≤ (η / 4) * (Fintype.card V : ℝ) :=
    hF.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hF_half : (#F : ℝ) ≤ (1 / 2) * (Fintype.card V : ℝ) := by
    have : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _; nlinarith
  have hne : (univ \ F).Nonempty := ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩
  have hcard_sdiff : Fintype.card ↑((univ \ F : Finset V) : Set V) = #(univ \ F) :=
    Fintype.card_coe (univ \ F)
  have hn'_ge : n₀_in ≤ Fintype.card ↑((univ \ F : Finset V) : Set V) := by
    rw [hcard_sdiff]
    have h1 : #F + #(univ \ F) = Fintype.card V := by
      have := card_sdiff_add_card_inter (univ : Finset V) F
      rwa [univ_inter, card_univ, add_comm] at this
    have h2 : (#F : ℝ) + (#(univ \ F) : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h1
    have h3 : (2 : ℝ) * (n₀_in : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn₀
    exact_mod_cast (by linarith : (n₀_in : ℝ) ≤ (#(univ \ F) : ℝ))
  have hD' := isRobustOutExpander_induce_sdiff hD hν0.le (hν0.le.trans hντ) hF_ν hF_half
  have hdeg' := minSemidegree_induce_sdiff hdeg hη.le hne
    (hF_η.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  rw [← hcard_sdiff] at hdeg' hL_hi
  obtain ⟨f', hf'0, hf'last⟩ := hmain (D.induce ((univ \ F : Finset V) : Set V)) hn'_ge hD'
    hdeg' (u := ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩)
    (v := ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩)
    (fun h ↦ huv (congrArg Subtype.val h)) hL_lo hL_hi dirs
  refine ⟨(Copy.induce D ((univ \ F : Finset V) : Set V)).comp f', ?_, ?_, ?_⟩
  · change (f' 0).val = u; rw [hf'0]
  · change (f' (Fin.last L)).val = v; rw [hf'last]
  · intro i; exact (mem_sdiff.mp (f' i).property).2

end MainPathCover

/-! ### Section 3: Non-Vacuity Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Active non-vacuity witness for `Digraph.isRobustOutExpander_induce_sdiff`: deleting `{0}`
from `(⊤ : Digraph (Fin 16)).loopless` yields a robust `(1 / 8, 3 / 4)`-out-expander on
`univ \ {0}`. -/
theorem isRobustOutExpander_induce_sdiff_fin16 :
    ((⊤ : Digraph (Fin 16)).loopless.induce
      ((univ \ ({0} : Finset (Fin 16)) : Finset (Fin 16)) : Set (Fin 16))).IsRobustOutExpander
        (1 / 8) (3 / 4) := by
  have hD : (⊤ : Digraph (Fin 16)).loopless.IsRobustOutExpander (1 / 4) (3 / 8) :=
    isRobustOutExpander_top_loopless (by simp; norm_num)
  have h := isRobustOutExpander_induce_sdiff hD (by norm_num) (by norm_num)
    (S := ({0} : Finset (Fin 16))) (by simp; norm_num) (by simp; norm_num)
  rwa [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, show 2 * (3 / 8 : ℝ) = 3 / 4 by norm_num] at h

/-- Active non-vacuity witness for `Digraph.minSemidegree_induce_sdiff`: deleting `{0}` from
`(⊤ : Digraph (Fin 8)).loopless` preserves minimum semidegree at least `(1 / 4) * 7`. -/
theorem minSemidegree_induce_sdiff_fin8 :
    (1 / 4 : ℝ) * (#(univ \ ({0} : Finset (Fin 8))) : ℝ) ≤
      (((⊤ : Digraph (Fin 8)).loopless.induce
        ((univ \ ({0} : Finset (Fin 8)) : Finset (Fin 8)) : Set (Fin 8))).minSemidegree : ℝ) := by
  have hdeg : (1 / 2 : ℝ) * (Fintype.card (Fin 8) : ℝ) ≤
      ((⊤ : Digraph (Fin 8)).loopless.minSemidegree : ℝ) := by
    rw [real_le_minSemidegree_iff]
    intro v
    have hout : (⊤ : Digraph (Fin 8)).loopless.outDegree v = 7 := by
      classical
      rw [outDegree_eq_card_filter]
      have hf : (univ.filter fun w : Fin 8 ↦ (⊤ : Digraph (Fin 8)).loopless.Adj v w) =
          univ.erase v := by ext w; simp [ne_comm]
      rw [hf, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    have hin : (⊤ : Digraph (Fin 8)).loopless.inDegree v = 7 := by
      rw [← outDegree_reverse, reverse_loopless, reverse_top, hout]
    rw [hout, hin, Fintype.card_fin]; norm_num
  have h := minSemidegree_induce_sdiff hdeg (by norm_num) (S := ({0} : Finset (Fin 8)))
    ⟨1, by decide⟩ (by simp; norm_num)
  rwa [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at h

private lemma card_filter_val_lt (n m : ℕ) (hm : m ≤ n) :
    #(univ.filter fun x : Fin n ↦ x.val < m) = m := by
  have hbij : #(univ.filter fun x : Fin n ↦ x.val < m) = #(univ : Finset (Fin m)) :=
    card_bij (fun x hx ↦ ⟨x.val, (mem_filter.mp hx).2⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun y _ ↦ ⟨⟨y.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, y.isLt⟩, rfl⟩)
  rw [hbij, card_univ, Fintype.card_fin]

/-- **Sharpness of the `τ ≤ τ₀(η)` threshold**: for every `0 < η < 1 / 2`, every `τ` and
`0 < ν < τ - η`, and any `n₀, L_min : ℕ`, there exist `n ≥ n₀`, `L ≥ L_min` with
`L + 1 ≤ (1 - 1 / 2) * n`, a robust `(ν, τ)`-out-expander `D` on `Fin n` with
`η * n ≤ D.minSemidegree`, and distinct `u ≠ v : Fin n` with
`¬ D.ContainsOrientedPathFromTo dirs u v` (for `dirs := fun _ ↦ true`). -/
theorem not_almostSpanning_orientedPath_of_tau_gt_eta {η τ ν : ℝ} (hη0 : 0 < η)
    (hηhalf : η < 1 / 2) (hν : ν < τ - η) (n₀ L_min : ℕ) :
    ∃ (n : ℕ) (D : Digraph (Fin n)) (u v : Fin n) (L : ℕ),
      n₀ ≤ n ∧ L_min ≤ L ∧ (L + 1 : ℝ) ≤ (1 - 1 / 2) * (n : ℝ) ∧
      D.IsRobustOutExpander ν τ ∧ η * (n : ℝ) ≤ (D.minSemidegree : ℝ) ∧ u ≠ v ∧
      ¬ D.ContainsOrientedPathFromTo (fun _ : Fin L ↦ true) u v := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max (3 / (τ - η - ν)) (3 / (1 - 2 * η)))
  let n : ℕ := max m₀ (max n₀ (max (2 * (L_min + 2)) 4))
  have hn4 : 4 ≤ n := by omega
  have hnn₀ : n₀ ≤ n := by omega
  have hnL : 2 * (L_min + 2) ≤ n := by omega
  have hm₀n : m₀ ≤ n := by omega
  have h3_gap : 3 ≤ (n : ℝ) * (τ - η - ν) := ((div_lt_iff₀ (by linarith)).mp
    (((le_max_left _ _).trans_lt hm₀).trans_le (Nat.cast_le.mpr hm₀n))).le
  have h3_half : 3 ≤ (n : ℝ) * (1 - 2 * η) := ((div_lt_iff₀ (by linarith)).mp
    (((le_max_right _ _).trans_lt hm₀).trans_le (Nat.cast_le.mpr hm₀n))).le
  let m : ℕ := Nat.ceil (η * (n : ℝ)) + 1
  have hm_ge : η * (n : ℝ) + 1 ≤ (m : ℝ) := by
    simp only [m]; push_cast; linarith [Nat.le_ceil (η * (n : ℝ))]
  have hm_lt : (m : ℝ) < η * (n : ℝ) + 2 := by
    simp only [m]; push_cast
    linarith [Nat.ceil_lt_add_one (mul_nonneg hη0.le (Nat.cast_nonneg (α := ℝ) n))]
  have hm_lt_n : m < n := by exact_mod_cast (show (m : ℝ) < (n : ℝ) by nlinarith)
  have hm_pos : 0 < m := by omega
  let D : Digraph (Fin n) := { Adj := fun a b ↦ a ≠ b ∧ (a.val < m ↔ b.val < m) }
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨m, hm_lt_n⟩
  let L : ℕ := max L_min 1
  refine ⟨n, D, u, v, L, hnn₀, le_max_left _ _, ?_, ?_, ?_, fun h ↦ by
      have := congrArg Fin.val h; dsimp [u, v] at this; omega, ?_⟩
  · have : 2 * (L + 1) ≤ n := by dsimp [L]; omega
    have h2 : ((2 * (L + 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
    push_cast at h2; linarith
  · rw [isRobustOutExpander_iff]; intro S hlow hhigh
    rw [Fintype.card_fin] at hlow hhigh ⊢
    let V₁ : Finset (Fin n) := univ.filter fun x : Fin n ↦ x.val < m
    let V₂ : Finset (Fin n) := univ \ V₁
    have hcardV₁ : #V₁ = m := card_filter_val_lt n m hm_lt_n.le
    have hcardV₂ : #V₂ = n - m := by
      rw [card_sdiff_of_subset (subset_univ V₁), card_univ, Fintype.card_fin, hcardV₁]
    have hSV₂_r : τ * (n : ℝ) - (m : ℝ) ≤ (#(S \ V₁) : ℝ) := by
      have h1 : (#(S \ V₁) : ℝ) + (#(S ∩ V₁) : ℝ) = (#S : ℝ) := by
        exact_mod_cast card_sdiff_add_card_inter S V₁
      have h2 : (#(S ∩ V₁) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (card_le_card inter_subset_right).trans_eq hcardV₁
      linarith
    have hV₂_sub : V₂ ⊆ D.robustOutNeighborhood ν S := fun w hw ↦ by
      have hw_not : ¬ w.val < m :=
        fun hlt ↦ (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ w, hlt⟩)
      rw [mem_robustOutNeighborhood_iff, Fintype.card_fin]
      have hset :
          ((S \ V₁).erase w : Set (Fin n)) ⊆ D.inNeighborSet w ∩ (S : Set (Fin n)) := by
        intro x hx; rcases mem_erase.mp (mem_coe.mp hx) with ⟨hxw, hxSV⟩
        rcases mem_sdiff.mp hxSV with ⟨hxS, hxV₁⟩
        exact ⟨⟨hxw,
          iff_of_false (fun hlt ↦ hxV₁ (mem_filter.mpr ⟨mem_univ x, hlt⟩)) hw_not⟩, hxS⟩
      have hnc : (#((S \ V₁).erase w) : ℝ) ≤
          ((D.inNeighborSet w ∩ (S : Set (Fin n))).ncard : ℝ) := by
        exact_mod_cast
          (Set.ncard_coe_finset _).symm.trans_le (Set.ncard_le_ncard hset (Set.toFinite _))
      have h_er : (#(S \ V₁) : ℝ) ≤ (#((S \ V₁).erase w) : ℝ) + 1 := by
        by_cases hm' : w ∈ S \ V₁
        · have : #((S \ V₁).erase w) + 1 = #(S \ V₁) := by
            rw [card_erase_of_mem hm', Nat.sub_add_cancel (Finset.card_pos.mpr ⟨w, hm'⟩)]
          exact_mod_cast this.symm.le
        · rw [erase_eq_of_notMem hm']; linarith
      linarith
    have hRN_ge : ((n - m : ℕ) : ℝ) ≤ (#(D.robustOutNeighborhood ν S) : ℝ) :=
      Nat.cast_le.mpr (hcardV₂ ▸ card_le_card hV₂_sub)
    rw [Nat.cast_sub hm_lt_n.le] at hRN_ge
    nlinarith [h3_gap, hhigh, hm_lt]
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [real_le_minSemidegree_iff]
    intro w
    have hout : D.outDegree w = if w.val < m then m - 1 else n - m - 1 := by
      classical
      rw [outDegree_eq_card_filter]; split_ifs with hw
      · have hfilt : (univ.filter fun x : Fin n ↦ D.Adj w x) =
            (univ.filter fun x : Fin n ↦ x.val < m).erase w := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_erase, D]
          exact ⟨fun ⟨h, hiff⟩ ↦ ⟨h.symm, hiff.mp hw⟩,
            fun ⟨h, hx⟩ ↦ ⟨h.symm, iff_of_true hw hx⟩⟩
        rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨mem_univ w, hw⟩),
          card_filter_val_lt n m hm_lt_n.le]
      · have hfilt : (univ.filter fun x : Fin n ↦ D.Adj w x) =
            (univ \ (univ.filter fun x : Fin n ↦ x.val < m)).erase w := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_erase, mem_sdiff, D]
          exact ⟨fun ⟨h, hiff⟩ ↦ ⟨h.symm, fun hx ↦ hw (hiff.mpr hx)⟩,
            fun ⟨h, hx⟩ ↦ ⟨h.symm, iff_of_false hw hx⟩⟩
        rw [hfilt, card_erase_of_mem (by simp [hw]), card_sdiff_of_subset (subset_univ _),
          card_univ, Fintype.card_fin, card_filter_val_lt n m hm_lt_n.le]
    have hin : D.inDegree w = D.outDegree w := by
      have hrev : D.reverse = D := by ext a b; simp [reverse_adj, D, ne_comm, iff_comm]
      rw [← outDegree_reverse, hrev]
    rw [hin, hout]
    suffices h :
        η * (n : ℝ) ≤ ((if w.val < m then m - 1 else n - m - 1 : ℕ) : ℝ) from ⟨h, h⟩
    split_ifs
    · rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    · rw [Nat.cast_sub (by omega), Nat.cast_sub hm_lt_n.le, Nat.cast_one]; linarith
  · rintro ⟨f, hf0, hflast⟩
    have hinv : ∀ (i : ℕ) (hi : i ≤ L), (f ⟨i, Nat.lt_succ_of_le hi⟩).val < m := by
      intro i; induction i with
      | zero => intro _; rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le L)⟩ : Fin (L + 1)) = 0
          from rfl, hf0]; exact hm_pos
      | succ i ih =>
        intro hi
        have hadj : (orientedPath L (fun _ : Fin L ↦ true)).Adj
            ⟨i, Nat.lt_succ_of_lt (Nat.lt_of_succ_le hi)⟩
            ⟨i + 1, Nat.lt_succ_of_le hi⟩ := by
          rw [orientedPath_adj]; exact Or.inl ⟨Nat.lt_of_succ_le hi, rfl, rfl⟩
        exact (f.map_adj hadj).2.mp (ih (Nat.le_of_succ_le hi))
    have hlast := hinv L le_rfl
    rw [show (⟨L, Nat.lt_succ_of_le le_rfl⟩ : Fin (L + 1)) = Fin.last L from Fin.ext rfl,
      hflast] at hlast
    dsimp only [v] at hlast; exact absurd hlast (lt_irrefl m)

end Witnesses

end Digraph

