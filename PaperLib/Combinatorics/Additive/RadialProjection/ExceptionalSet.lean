module

public import PaperLib.Combinatorics.Additive.RadialProjection.Basic

import PaperLib.Combinatorics.Additive.RadialProjection.SubspaceSampling
import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality

/-!
# Exceptional Set Bounds and the Finite-Field Radial Projection Theorem

This module establishes the core exceptional-set upper bounds and tightness witnesses for discrete
radial projections $\pi^y(E) = \{\mathrm{aff}_F(\{y, x\}) : x \in E \setminus \{y\}\}$ in a
finite-dimensional vector space $V$ over a finite field $F$ ($q = |F|$):
- **Weak radial projection bound**: for $1 < C < |E|$, collinear-pair double counting and
  Cauchy–Schwarz yield $|\{y \in V : |\pi^y(E)| < C^{-1} |E|\}| < (C - 1)^{-1} q |E|$
  (`PaperLib.AffineSubspace.ncard_radialProj_lt_inv_mul_lt`).
- **Large-set bounds**: Steiner line variance gives $|\{y : |\pi^y(E)| \le M\}| < 12 q^{d-1} M
  |E|^{-1}$ for $|E| \ge 6 q^{d-1}$, $0 < M \le 4^{-1} q^{d-1}$
  (`PaperLib.AffineSubspace.ncard_radialProj_le_lt_twelve`), and Grassmannian subspace sampling
  lifts this to $< 300 q^k M |E|^{-1}$ for $k < \dim_F V$, $30 q^k \le |E| \le q^{k+1}$,
  $0 < M \le 4^{-1} q^k$ (`PaperLib.AffineSubspace.ncard_radialProj_le_nat_lt_three_hundred`,
  `PaperLib.AffineSubspace.ncard_radialProj_le_lt_three_hundred`).
- **Finite-field radial projection conjecture**: $8$-rich line discrepancy in dimension $k + 1$
  (`PaperLib.AffineSubspace.ncard_radialProj_lt_fortySix_inv_le`) and parametric subspace sampling
  prove $|\{y : |\pi^y(E)| < 50^{-1} |E|\}| \le 10 q^k$ for $1 \le k \le \dim_F V - 1$,
  $q^{k-1} < |E| \le q^k$ (`PaperLib.AffineSubspace.ncard_radialProj_lt_fifty_inv_le`,
  `PaperLib.AffineSubspace.ncard_radialProj_lt_fifty_inv_le_of_finrank_eq_succ`), with $k$-plane
  tightness and line-union exactness
  (`PaperLib.AffineSubspace.pow_le_ncard_radialProj_lt_fifty_inv_of_affineSubspace`,
  `PaperLib.AffineSubspace.radialProj_biUnion_isAffineLine_through`).

## Main declarations

- `PaperLib.AffineSubspace.ncard_radialProj_lt_inv_mul_lt`: weak exceptional-set bound
  $|\{y \in V : |\pi^y(E)| < C^{-1} |E|\}| < (C - 1)^{-1} q |E|$.
- `PaperLib.AffineSubspace.ncard_radialProj_le_lt_twelve`,
  `PaperLib.AffineSubspace.ncard_radialProj_le_nat_lt_three_hundred`,
  `PaperLib.AffineSubspace.ncard_radialProj_le_lt_three_hundred`: codimension-$1$ and general-$k$
  large-set radial projection bounds.
- `PaperLib.AffineSubspace.ncard_radialProj_lt_fortySix_inv_le`,
  `PaperLib.AffineSubspace.ncard_radialProj_lt_fifty_inv_le`,
  `PaperLib.AffineSubspace.ncard_radialProj_lt_fifty_inv_le_of_finrank_eq_succ`: codimension-$1$
  $8$-rich line estimate and resolution of the finite-field radial projection conjecture.
- `PaperLib.AffineSubspace.pow_le_ncard_radialProj_lt_fifty_inv_of_affineSubspace`,
  `PaperLib.AffineSubspace.radialProj_biUnion_isAffineLine_through`: affine-subspace tightness and
  union-of-lines degree-bound equality.

## References

* Paige Bright, Ben Lund, Thang Pham, *On a radial projection conjecture and pinned directions
  in finite spaces*, arXiv:2311.05127 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.AffineSubspace

open _root_.AffineSubspace PaperLib

section WeakBound

section WeakBoundHelpers

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma ncard_collinearPairs_eq_sum_radialProj (y : V) (E : Set V)
    [Fintype (radialProj F y E)] :
    {p : V × V |
        p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ y ∈ affineSpan F ({p.1, p.2} : Set V)}.ncard =
      ∑ ℓ : radialProj F y E, (E ∩ (ℓ.val : Set V)).ncard * ((E ∩ (ℓ.val : Set V)).ncard - 1) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V; classical
  let S := E.toFinset
  let L : Finset (AffineSubspace F V) :=
    (Finset.univ : Finset (radialProj F y E)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hQ_eq : {p : V × V |
      p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ y ∈ affineSpan F ({p.1, p.2} : Set V)}.ncard =
        (S.offDiag.filter (fun p : V × V ↦ y ∈ affineSpan F ({p.1, p.2} : Set V))).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext ⟨x₁, x₂⟩
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_offDiag, S]
    tauto
  have hbiU : S.offDiag.filter (fun p : V × V ↦ y ∈ affineSpan F ({p.1, p.2} : Set V)) =
      L.biUnion (fun ℓ ↦ (S.filter (· ∈ ℓ)).offDiag) := by
    ext ⟨x₁, x₂⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_map,
      Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, Subtype.exists, S, L]
    refine ⟨fun ⟨⟨hx₁, hx₂, hne⟩, hy⟩ ↦ ?_, ?_⟩
    · rw [Set.mem_toFinset] at hx₁ hx₂
      have hrad : affineSpan F ({x₁, x₂} : Set V) ∈ radialProj F y E := by
        by_cases hx₁y : x₁ = y
        · subst hx₁y; exact mem_radialProj_iff.mpr ⟨x₂, hx₂, hne.symm, rfl⟩
        · exact mem_radialProj_iff.mpr ⟨x₁, hx₁, hx₁y,
            (eq_affineSpan_pair_of_isAffineLine (isAffineLine_affineSpan_pair F hne) hy
              (left_mem_affineSpan_pair F x₁ x₂) (Ne.symm hx₁y)).symm⟩
      exact ⟨_, ⟨_, hrad, rfl⟩, ⟨Set.mem_toFinset.mpr hx₁, left_mem_affineSpan_pair F x₁ x₂⟩,
        ⟨Set.mem_toFinset.mpr hx₂, right_mem_affineSpan_pair F x₁ x₂⟩, hne⟩
    · rintro ⟨ℓ, ⟨_, hℓ, rfl⟩, ⟨hx₁, hx₁ℓ⟩, ⟨hx₂, hx₂ℓ⟩, hne⟩
      exact ⟨⟨hx₁, hx₂, hne⟩, (eq_affineSpan_pair_of_isAffineLine
        (isAffineLine_of_mem_radialProj hℓ) hx₁ℓ hx₂ℓ hne) ▸ mem_of_mem_radialProj hℓ⟩
  have hdisj : (↑L : Set (AffineSubspace F V)).PairwiseDisjoint
      (fun ℓ ↦ (S.filter (· ∈ ℓ)).offDiag) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rcases Finset.mem_map.mp hℓ₁ with ⟨⟨_, hℓ₁'⟩, -, rfl⟩
    rcases Finset.mem_map.mp hℓ₂ with ⟨⟨_, hℓ₂'⟩, -, rfl⟩
    refine Finset.disjoint_left.mpr fun ⟨x₁, x₂⟩ hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_offDiag, Finset.mem_filter] at hp₁ hp₂
    exact hne ((eq_affineSpan_pair_of_isAffineLine (isAffineLine_of_mem_radialProj hℓ₁')
      hp₁.1.2 hp₁.2.1.2 hp₁.2.2).trans
      (eq_affineSpan_pair_of_isAffineLine (isAffineLine_of_mem_radialProj hℓ₂')
        hp₂.1.2 hp₂.2.1.2 hp₂.2.2).symm)
  rw [hQ_eq, hbiU, Finset.card_biUnion hdisj, Finset.sum_map]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; dsimp only [Function.Embedding.coeFn_mk]
  have hc : (E ∩ (ℓ.val : Set V)).ncard = (S.filter (· ∈ ℓ.val)).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [S]
  rw [hc, Finset.offDiag_card, Nat.mul_sub_one]

private lemma mul_lt_collinearPairs_of_ncard_radialProj_lt {y : V} {E : Set V} {C : ℝ}
    (hC1 : 1 < C) (hCE : C < (E.ncard : ℝ))
    (hy : ((radialProj F y E).ncard : ℝ) < C⁻¹ * (E.ncard : ℝ)) :
    (C - 1) * (E.ncard : ℝ) <
      ({p : V × V |
        p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ y ∈ affineSpan F ({p.1, p.2} : Set V)}.ncard : ℝ) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have hE1_nat : 1 < E.ncard := by exact_mod_cast (hC1.trans hCE)
  have hE2 : 2 ≤ E.ncard := by omega
  let m : ℕ := (radialProj F y E).ncard
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (one_le_ncard_radialProj_of_two_le_ncard F y hE2)
  let Sy : ℕ := ∑ ℓ : radialProj F y E, (E ∩ (ℓ.val : Set V)).ncard
  have hE_le_Sy : (E.ncard : ℝ) ≤ (Sy : ℝ) := Nat.cast_le.mpr (le_sum_ncard_inter_radialProj hE2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (radialProj F y E))
    (fun ℓ : radialProj F y E ↦ ((E ∩ (ℓ.val : Set V)).ncard : ℝ)) (fun _ ↦ (1 : ℝ))
  have hm_card : (∑ _ℓ : radialProj F y E, (1 : ℝ) ^ 2) = (m : ℝ) := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Set.fintypeCard_eq_ncard (radialProj F y E)
  have hSy_eq : (∑ ℓ : radialProj F y E, ((E ∩ (ℓ.val : Set V)).ncard : ℝ) * 1) = (Sy : ℝ) := by
    simp only [mul_one, Sy, Nat.cast_sum]
  rw [hm_card, hSy_eq] at hcs
  let qy : ℕ :=
    {p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ y ∈ affineSpan F ({p.1, p.2} : Set V)}.ncard
  have hsq_split : ∀ n : ℕ, (n : ℝ) ^ 2 = ((n * (n - 1) : ℕ) : ℝ) + (n : ℝ) := by
    rintro (_ | n) <;> push_cast <;> ring
  have hsum_sq :
      (∑ ℓ : radialProj F y E, ((E ∩ (ℓ.val : Set V)).ncard : ℝ) ^ 2) = (qy : ℝ) + (Sy : ℝ) := by
    simp_rw [hsq_split]; rw [Finset.sum_add_distrib]; congr 1
    · exact_mod_cast (ncard_collinearPairs_eq_sum_radialProj (F := F) y E).symm
    · exact (Nat.cast_sum _ _).symm
  rw [hsum_sq] at hcs
  have hC_pos : (0 : ℝ) < C := by linarith
  have hE_pos : (0 : ℝ) < (E.ncard : ℝ) := by linarith
  have hCm_lt : C * (m : ℝ) < (E.ncard : ℝ) :=
    (mul_lt_mul_of_pos_left hy hC_pos).trans_eq (mul_inv_cancel_left₀ hC_pos.ne' _)
  have hprod : (m : ℝ) * ((C - 1) * (E.ncard : ℝ)) < (m : ℝ) * (qy : ℝ) := by
    have hlt1 : (C - 1) * (m : ℝ) < (Sy : ℝ) - (m : ℝ) := by linarith
    have hnonneg : (0 : ℝ) ≤ (Sy : ℝ) - (m : ℝ) := by nlinarith
    have hstep := (mul_lt_mul_of_pos_left hlt1 hE_pos).trans_le
      (mul_le_mul_of_nonneg_right hE_le_Sy hnonneg)
    have hstep2 : (Sy : ℝ) * ((Sy : ℝ) - (m : ℝ)) ≤ (m : ℝ) * (qy : ℝ) := by linarith
    linarith [hstep2]
  exact lt_of_mul_lt_mul_left hprod hm_pos.le

end WeakBoundHelpers

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Weak Radial Projection Exceptional Set Bound**: in a finite-dimensional vector space $V$ over
a finite field $F$ of cardinality $q = |F|$, for any subset $E \subseteq V$ and real parameter
$1 < C < |E|$,
`({y : V | ((radialProj F y E).ncard : ℝ) < C⁻¹ * (E.ncard : ℝ)}.ncard : ℝ) <
(C - 1)⁻¹ * (Fintype.card F : ℝ) * (E.ncard : ℝ)`. -/
theorem ncard_radialProj_lt_inv_mul_lt (E : Set V) {C : ℝ}
    (hC1 : 1 < C) (hCE : C < (E.ncard : ℝ)) :
    ({y : V | ((radialProj F y E).ncard : ℝ) < C⁻¹ * (E.ncard : ℝ)}.ncard : ℝ) <
      (C - 1)⁻¹ * (Fintype.card F : ℝ) * (E.ncard : ℝ) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let T : Set V := {y : V | ((radialProj F y E).ncard : ℝ) < C⁻¹ * (E.ncard : ℝ)}
  have hC_sub_pos : (0 : ℝ) < C - 1 := by linarith
  have hE_pos : (0 : ℝ) < (E.ncard : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_ne T.ncard 0 with hT0 | hT_ne
  · change (T.ncard : ℝ) < _
    rw [hT0, Nat.cast_zero]; positivity
  · have hT_fin_ne : T.toFinset.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦
      hT_ne (by rw [Set.ncard_eq_toFinset_card' T, hemp, Finset.card_empty])
    let qy : V → ℕ := fun y ↦
      {p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ y ∈ affineSpan F ({p.1, p.2} : Set V)}.ncard
    have hlow : (T.ncard : ℝ) * ((C - 1) * (E.ncard : ℝ)) < ∑ y ∈ T.toFinset, (qy y : ℝ) := by
      have hcardT : (T.ncard : ℝ) = (T.toFinset.card : ℝ) := by
        exact_mod_cast Set.ncard_eq_toFinset_card' T
      rw [hcardT, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hT_fin_ne fun y hy ↦
        mul_lt_collinearPairs_of_ncard_radialProj_lt hC1 hCE (Set.mem_toFinset.mp hy)
    have hupp_nat : (∑ y ∈ T.toFinset, qy y) ≤ E.ncard * (E.ncard - 1) * Fintype.card F := by
      have hqy_card : ∀ y : V, qy y =
          (E.toFinset.offDiag.filter
            (fun p : V × V ↦ y ∈ affineSpan F ({p.1, p.2} : Set V))).card := by
        intro y; dsimp only [qy]; rw [Set.ncard_eq_toFinset_card']
        congr 1; ext ⟨x₁, x₂⟩
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_offDiag]
        tauto
      simp_rw [hqy_card, Finset.card_filter]; rw [Finset.sum_comm]
      have hline_le : ∀ p ∈ E.toFinset.offDiag,
          (∑ y ∈ T.toFinset, if y ∈ affineSpan F ({p.1, p.2} : Set V) then 1 else 0) ≤
            Fintype.card F := by
        intro p hp; rw [← Finset.card_filter]
        have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
        have hsub : T.toFinset.filter (fun y : V ↦ y ∈ affineSpan F ({p.1, p.2} : Set V)) ⊆
            (affineSpan F ({p.1, p.2} : Set V) : Set V).toFinset := fun y hy ↦
          Set.mem_toFinset.mpr (Finset.mem_filter.mp hy).2
        exact (Finset.card_le_card hsub).trans_eq
          ((Set.ncard_eq_toFinset_card' _).symm.trans
            (ncard_of_isAffineLine (isAffineLine_affineSpan_pair F hne)))
      calc (∑ p ∈ E.toFinset.offDiag,
              ∑ y ∈ T.toFinset, if y ∈ affineSpan F ({p.1, p.2} : Set V) then 1 else 0)
          ≤ ∑ _p ∈ E.toFinset.offDiag, Fintype.card F := Finset.sum_le_sum hline_le
        _ = E.ncard * (E.ncard - 1) * Fintype.card F := by
            rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
              ← Set.ncard_eq_toFinset_card' E, Nat.mul_sub_one]
    have hupp_real :
        (∑ y ∈ T.toFinset, (qy y : ℝ)) ≤
          (Fintype.card F : ℝ) * (E.ncard : ℝ) * (E.ncard : ℝ) := by
      have hsq := Nat.mul_le_mul_right (Fintype.card F)
        (Nat.mul_le_mul_left E.ncard (Nat.sub_le E.ncard 1))
      have hcast := Nat.cast_le (α := ℝ).mpr (hupp_nat.trans hsq)
      push_cast at hcast; linarith
    have hcomb : (T.ncard : ℝ) * (C - 1) < (Fintype.card F : ℝ) * (E.ncard : ℝ) := by
      have hmul : ((T.ncard : ℝ) * (C - 1)) * (E.ncard : ℝ) <
          ((Fintype.card F : ℝ) * (E.ncard : ℝ)) * (E.ncard : ℝ) := by linarith
      exact lt_of_mul_lt_mul_right hmul hE_pos.le
    calc (T.ncard : ℝ)
        = (C - 1)⁻¹ * ((T.ncard : ℝ) * (C - 1)) := by
          rw [mul_comm (T.ncard : ℝ), inv_mul_cancel_left₀ hC_sub_pos.ne']
      _ < (C - 1)⁻¹ * ((Fintype.card F : ℝ) * (E.ncard : ℝ)) :=
          mul_lt_mul_of_pos_left hcomb (inv_pos.mpr hC_sub_pos)
      _ = (C - 1)⁻¹ * (Fintype.card F : ℝ) * (E.ncard : ℝ) := by ring

end WeakBound

section LargeCodimOne

section LargeCodimOneHelper

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma radialProj_center_weight_bounds (E T : Set V) (M : ℕ)
    [Fintype {ℓ : AffineSubspace F V // IsAffineLine F ℓ}]
    (hE2 : 2 ≤ E.ncard) (hT_le : ∀ y ∈ T, (radialProj F y E).ncard ≤ M) :
    let w : {ℓ : AffineSubspace F V // IsAffineLine F ℓ} → ℕ :=
      fun ℓ ↦ {y : V | y ∈ T ∧ ℓ.val ∈ radialProj F y E}.ncard
    T.ncard * E.ncard ≤
        (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
          (E ∩ (ℓ.val : Set V)).ncard * w ℓ) ∧
      (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ}, w ℓ) ≤ T.ncard * M ∧
      (∑ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ}, w ℓ ^ 2) ≤
        T.ncard * (T.ncard - 1) + T.ncard * M := by
  intro w
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V; classical
  let LAll := {ℓ : AffineSubspace F V // IsAffineLine F ℓ}
  have hcardT : T.ncard = T.toFinset.card := Set.ncard_eq_toFinset_card' T
  have hw_eq : ∀ ℓ : LAll, w ℓ = ∑ y ∈ T.toFinset, if ℓ.val ∈ radialProj F y E then 1 else 0 := by
    intro ℓ; rw [← Finset.card_filter]; change {y : V | y ∈ T ∧ ℓ.val ∈ radialProj F y E}.ncard = _
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext y; simp
  have hline_bij : ∀ (y : V) (g : AffineSubspace F V → ℕ),
      (∑ ℓ : LAll, if ℓ.val ∈ radialProj F y E then g ℓ.val else 0) =
        ∑ ℓ ∈ (radialProj F y E).toFinset, g ℓ := by
    intro y g
    let emb : {ℓ : AffineSubspace F V // ℓ ∈ (radialProj F y E).toFinset} ↪ LAll :=
      ⟨fun ℓ ↦ ⟨ℓ.val, isAffineLine_of_mem_radialProj (Set.mem_toFinset.mp ℓ.property)⟩,
        fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
    have hsupp : ∀ ℓ ∈ (Finset.univ : Finset LAll),
        ℓ ∉ Finset.univ.map emb → (if ℓ.val ∈ radialProj F y E then g ℓ.val else 0) = 0 := by
      intro ℓ _ hnot; split_ifs with hmem
      · exfalso; apply hnot; rw [Finset.mem_map]
        exact ⟨⟨ℓ.val, Set.mem_toFinset.mpr hmem⟩, Finset.mem_univ _, rfl⟩
      · rfl
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) hsupp, Finset.sum_map,
      ← Finset.sum_coe_sort (radialProj F y E).toFinset]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; dsimp only [emb, Function.Embedding.coeFn_mk]
    split_ifs with h
    · rfl
    · exact absurd (Set.mem_toFinset.mp ℓ.property) h
  have hsum_w : (∑ ℓ : LAll, w ℓ) ≤ T.ncard * M := by
    have hswap : (∑ ℓ : LAll, w ℓ) = ∑ y ∈ T.toFinset, (radialProj F y E).ncard := by
      simp_rw [hw_eq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hline_bij y (fun _ ↦ 1), Finset.sum_const, smul_eq_mul, mul_one,
        Set.ncard_eq_toFinset_card']
    rw [hswap, hcardT]
    exact (Finset.sum_le_sum fun y hy ↦ hT_le y (Set.mem_toFinset.mp hy)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hsum_aw : T.ncard * E.ncard ≤ ∑ ℓ : LAll, (E ∩ (ℓ.val : Set V)).ncard * w ℓ := by
    have hswap : (∑ ℓ : LAll, (E ∩ (ℓ.val : Set V)).ncard * w ℓ) =
        ∑ y ∈ T.toFinset, ∑ ℓ ∈ (radialProj F y E).toFinset, (E ∩ (ℓ : Set V)).ncard := by
      simp_rw [hw_eq, Finset.mul_sum, mul_ite, mul_one, mul_zero]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ hline_bij y (fun ℓ ↦ (E ∩ (ℓ : Set V)).ncard)
    rw [hswap, hcardT, (by rw [Finset.sum_const, smul_eq_mul] :
      T.toFinset.card * E.ncard = ∑ _y ∈ T.toFinset, E.ncard)]
    exact Finset.sum_le_sum fun y _ ↦
      le_sum_finset_ncard_inter_of_radialProj_subset hE2 fun _ hℓ ↦ Set.mem_toFinset.mpr hℓ
  have hsum_sq : (∑ ℓ : LAll, w ℓ ^ 2) ≤ T.ncard * (T.ncard - 1) + T.ncard * M := by
    have hsq_split : ∀ n : ℕ, n ^ 2 = n * (n - 1) + n := by
      rintro (_ | n) <;> simp [sq, Nat.add_one_mul, Nat.mul_add_one]
    have hw_le : ∀ ℓ : LAll, w ℓ ≤ (T ∩ (ℓ.val : Set V)).ncard := fun ℓ ↦
      Set.ncard_le_ncard fun _ hy ↦ ⟨hy.1, mem_of_mem_radialProj hy.2⟩
    have hoff_le : (∑ ℓ : LAll, w ℓ * (w ℓ - 1)) ≤ T.ncard * (T.ncard - 1) := by
      rw [← sum_ncard_inter_mul_sub_one_isAffineLine (F := F) (V := V) T]
      exact Finset.sum_le_sum fun ℓ _ ↦
        Nat.mul_le_mul (hw_le ℓ) (Nat.sub_le_sub_right (hw_le ℓ) 1)
    simp_rw [hsq_split]; rw [Finset.sum_add_distrib]; exact Nat.add_le_add hoff_le hsum_w
  exact ⟨hsum_aw, hsum_w, hsum_sq⟩

end LargeCodimOneHelper

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Large-Set Codimension-$1$ Radial Projection Bound**: in a finite-dimensional vector space $V$
of dimension $d = \dim_F V$ over a finite field $F$ of cardinality $q = |F|$, if
$|E| \ge 6 q^{d-1}$ and $0 < M \le 4^{-1} q^{d-1}$, then
`({y : V | (radialProj F y E).ncard ≤ M}.ncard : ℝ) <
12 * (Fintype.card F : ℝ) ^ (Module.finrank F V - 1) * (M : ℝ) * (E.ncard : ℝ)⁻¹`. -/
theorem ncard_radialProj_le_lt_twelve (E : Set V) {M : ℕ} (hM_pos : 0 < M)
    (hE : 6 * Fintype.card F ^ (Module.finrank F V - 1) ≤ E.ncard)
    (hM : (M : ℝ) ≤ 4⁻¹ * (Fintype.card F : ℝ) ^ (Module.finrank F V - 1)) :
    ({y : V | (radialProj F y E).ncard ≤ M}.ncard : ℝ) <
      12 * (Fintype.card F : ℝ) ^ (Module.finrank F V - 1) * (M : ℝ) * (E.ncard : ℝ)⁻¹ := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let LAll := {ℓ : AffineSubspace F V // IsAffineLine F ℓ}
  set q := Fintype.card F
  set d := Module.finrank F V
  set P : ℝ := (q : ℝ) ^ (d - 1) with hP_def
  have hM1_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hP_ge4 : (4 : ℝ) ≤ P := by linarith
  have hd1 : 1 ≤ d := by
    by_contra! hd0
    have hP1 : P = 1 := by simp [hP_def, (by omega : d - 1 = 0)]
    linarith
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hP_nat_ge4 : 4 ≤ q ^ (d - 1) :=
    Nat.cast_le (α := ℝ).mp (by simpa [hP_def] using hP_ge4)
  have hE2 : 2 ≤ E.ncard := by omega
  have hE_ne : E.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hE_pos : (0 : ℝ) < (E.ncard : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < P := by linarith
  let T : Set V := {y : V | (radialProj F y E).ncard ≤ M}
  rcases eq_or_ne T.ncard 0 with hT0 | hT_ne
  · change (T.ncard : ℝ) < _
    rw [hT0, Nat.cast_zero]; positivity
  · have hT1_nat : 1 ≤ T.ncard := Nat.one_le_iff_ne_zero.mpr hT_ne
    set s : ℝ := (T.ncard : ℝ) with hs_def
    set e : ℝ := (E.ncard : ℝ) with he_def
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hT1_nat
    obtain ⟨haw_nat, hw_nat, hwsq_nat⟩ :=
      radialProj_center_weight_bounds (F := F) E T M hE2 (fun _ hy ↦ hy)
    let w : LAll → ℕ := fun ℓ ↦ {y : V | y ∈ T ∧ ℓ.val ∈ radialProj F y E}.ncard
    have haw : s * e ≤ ∑ ℓ : LAll, ((E ∩ (ℓ.val : Set V)).ncard : ℝ) * (w ℓ : ℝ) := by
      simpa only [hs_def, he_def, Nat.cast_sum, Nat.cast_mul] using Nat.cast_le (α := ℝ).mpr haw_nat
    have hw : (∑ ℓ : LAll, (w ℓ : ℝ)) ≤ s * (M : ℝ) := by
      simpa only [hs_def, Nat.cast_sum, Nat.cast_mul] using Nat.cast_le (α := ℝ).mpr hw_nat
    have hwsq : (∑ ℓ : LAll, (w ℓ : ℝ) ^ 2) < s * (s + (M : ℝ)) := by
      have hlt_nat : T.ncard * (T.ncard - 1) + T.ncard * M < T.ncard * (T.ncard + M) :=
        (Nat.add_lt_add_right
          (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hT1_nat Nat.one_pos) hT1_nat) _).trans_eq
          (Nat.mul_add _ _ _).symm
      simpa only [hs_def, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_add] using
        Nat.cast_lt (α := ℝ).mpr (hwsq_nat.trans_lt hlt_nat)
    set μ : ℝ := e / P with hμ_def
    have hsplit : (∑ ℓ : LAll, ((E ∩ (ℓ.val : Set V)).ncard : ℝ) * (w ℓ : ℝ)) =
        μ * (∑ ℓ : LAll, (w ℓ : ℝ)) +
          ∑ ℓ : LAll, (((E ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) * (w ℓ : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmean_le : μ * (∑ ℓ : LAll, (w ℓ : ℝ)) ≤ 4⁻¹ * s * e := by
      have hμ_nonneg : (0 : ℝ) ≤ μ := div_nonneg hE_pos.le hP_pos.le
      calc μ * (∑ ℓ : LAll, (w ℓ : ℝ))
          ≤ μ * (s * (M : ℝ)) := mul_le_mul_of_nonneg_left hw hμ_nonneg
        _ ≤ μ * (s * (4⁻¹ * P)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hs_pos.le) hμ_nonneg
        _ = 4⁻¹ * s * e := by rw [hμ_def]; field_simp [hP_pos.ne']
    have hdev_low :
        (3 / 4 : ℝ) * s * e ≤ ∑ ℓ : LAll, (((E ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) * (w ℓ : ℝ) := by
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset LAll)
      (fun ℓ ↦ ((E ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) (fun ℓ ↦ (w ℓ : ℝ))
    have hvar_lt := sum_sq_ncard_inter_sub_div_lt (F := F) (V := V) hd1 hE_ne
    have hq_rat : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by
      have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      rw [div_le_iff₀ (by linarith)]; linarith
    have hvar_le : (∑ ℓ : LAll, (((E ∩ (ℓ.val : Set V)).ncard : ℝ) - μ) ^ 2) ≤ 2 * P * e :=
      hvar_lt.le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_rat hP_pos.le) hE_pos.le)
    have hsq_nonneg : (0 : ℝ) ≤ ∑ ℓ : LAll, (w ℓ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hprod_lt : ((3 / 4 : ℝ) * s * e) ^ 2 < (2 * P * e) * (s * (s + (M : ℝ))) :=
      ((pow_le_pow_left₀ (by positivity) hdev_low 2).trans hcs).trans_lt
        ((mul_le_mul_of_nonneg_right hvar_le hsq_nonneg).trans_lt
          (mul_lt_mul_of_pos_left hwsq (by positivity)))
    have hE_ge6P : 6 * P ≤ e := by
      simpa [hP_def] using (Nat.cast_le (α := ℝ).mpr hE)
    have hlin : (9 / 16 : ℝ) * s * e < 2 * P * (s + (M : ℝ)) := by
      have hse_pos : (0 : ℝ) < s * e := mul_pos hs_pos hE_pos
      have hmul : ((9 / 16 : ℝ) * s * e) * (s * e) < (2 * P * (s + (M : ℝ))) * (s * e) := by
        linarith
      exact lt_of_mul_lt_mul_right hmul hse_pos.le
    have hs_e_lt : s * e < 12 * P * (M : ℝ) := by
      have hPM_pos : (0 : ℝ) < P * (M : ℝ) := mul_pos hP_pos (by linarith)
      nlinarith [hPM_pos]
    calc s
        = (s * e) * e⁻¹ := by rw [mul_inv_cancel_right₀ hE_pos.ne']
      _ < (12 * P * (M : ℝ)) * e⁻¹ := mul_lt_mul_of_pos_right hs_e_lt (inv_pos.mpr hE_pos)

end LargeCodimOne

section LargeGeneral

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma ncard_radialProj_le_le_pow_succ {k : ℕ} (E : Set V)
    (hE_low : 30 * Fintype.card F ^ k ≤ E.ncard) {M : ℕ} (hM_pos : 0 < M)
    (hM : (M : ℝ) ≤ 4⁻¹ * (Fintype.card F : ℝ) ^ k) :
    {y : V | (radialProj F y E).ncard ≤ M}.ncard ≤ Fintype.card F ^ (k + 1) := by
  have : Finite V := Module.finite_of_finite F
  set q := Fintype.card F
  set Qk : ℝ := (q : ℝ) ^ k with hQk_def
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQk_pos : (0 : ℝ) < Qk := pow_pos hq_pos k
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hQk_ge4 : (4 : ℝ) ≤ Qk := by linarith
  have hE_low_real : 30 * Qk ≤ (E.ncard : ℝ) := by
    simpa [hQk_def] using (Nat.cast_le (α := ℝ).mpr hE_low)
  have hE_pos : (0 : ℝ) < (E.ncard : ℝ) := by linarith
  set c : ℝ := (E.ncard : ℝ) / Qk with hc_def
  have hc_ge30 : 30 ≤ c := by rw [hc_def, le_div_iff₀ hQk_pos]; linarith
  set C : ℝ := (7 / 2 : ℝ) * c with hC_def
  have hCE : C < (E.ncard : ℝ) := by
    rw [(by rw [hC_def, hc_def, mul_div_assoc] : C = (7 / 2 : ℝ) * (E.ncard : ℝ) / Qk),
      div_lt_iff₀ hQk_pos]
    nlinarith [hQk_ge4]
  have hCinv_E : C⁻¹ * (E.ncard : ℝ) = (2 / 7 : ℝ) * Qk := by
    rw [inv_mul_eq_iff_eq_mul₀ (by linarith : C ≠ 0), hC_def, hc_def]; field_simp [hQk_pos.ne']
  have hsub : {y : V | (radialProj F y E).ncard ≤ M} ⊆
      {y : V | ((radialProj F y E).ncard : ℝ) < C⁻¹ * (E.ncard : ℝ)} := fun y hy ↦ by
    have := Nat.cast_le (α := ℝ).mpr hy; rw [Set.mem_ofPred_eq, hCinv_E]; linarith
  have hle_weak := (Nat.cast_le (α := ℝ).mpr (Set.ncard_le_ncard hsub)).trans_lt
    (ncard_radialProj_lt_inv_mul_lt E (by linarith) hCE)
  have hinv_le : (C - 1)⁻¹ ≤ c⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hrhs_le : (C - 1)⁻¹ * (q : ℝ) * (E.ncard : ℝ) ≤ ((q ^ (k + 1) : ℕ) : ℝ) := by
    calc (C - 1)⁻¹ * (q : ℝ) * (E.ncard : ℝ)
        ≤ c⁻¹ * (q : ℝ) * (E.ncard : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le hq_pos.le) hE_pos.le
      _ = (q : ℝ) * Qk := by rw [hc_def]; field_simp [hE_pos.ne', hQk_pos.ne']
      _ = ((q ^ (k + 1) : ℕ) : ℝ) := by rw [hQk_def, Nat.cast_pow, pow_succ']
  exact Nat.cast_le.mp (hle_weak.le.trans hrhs_le)

/-- **Strengthened General-$k$ Large-Set Radial Projection Bound (Integer Threshold)**: in a
finite-dimensional vector space $V$ over a finite field $F$ of cardinality $q = |F|$, for
$k < \dim_F V$, $30 q^k \le |E| \le q^{k+1}$, and $M \in \mathbb{N}$ satisfying
$0 < M \le 4^{-1} q^k$,
`({y : V | (radialProj F y E).ncard ≤ M}.ncard : ℝ) <
300 * (Fintype.card F : ℝ) ^ k * (M : ℝ) * (E.ncard : ℝ)⁻¹`. -/
theorem ncard_radialProj_le_nat_lt_three_hundred {k : ℕ} (hk : k < Module.finrank F V) (E : Set V)
    (hE_low : 30 * Fintype.card F ^ k ≤ E.ncard) (hE_high : E.ncard ≤ Fintype.card F ^ (k + 1))
    {M : ℕ} (hM_pos : 0 < M) (hM : (M : ℝ) ≤ 4⁻¹ * (Fintype.card F : ℝ) ^ k) :
    ({y : V | (radialProj F y E).ncard ≤ M}.ncard : ℝ) <
      300 * (Fintype.card F : ℝ) ^ k * (M : ℝ) * (E.ncard : ℝ)⁻¹ := by
  have : Finite V := Module.finite_of_finite F
  let T : Set V := {y : V | (radialProj F y E).ncard ≤ M}
  obtain ⟨Γ, hΓ_dim, hE_im, hT_im⟩ := Submodule.exists_finrank_eq_and_ncard_mkQ_image_ge hk
    hE_high (ncard_radialProj_le_le_pow_succ E hE_low hM_pos hM)
  have hW_sub : Module.finrank F (V ⧸ Γ) - 1 = k := by
    have := Submodule.finrank_quotient_add_finrank Γ; omega
  let E₁ : Set (V ⧸ Γ) := Submodule.mkQ Γ '' E
  let T₁ : Set (V ⧸ Γ) := Submodule.mkQ Γ '' T
  have hE_low_real := Nat.cast_le (α := ℝ).mpr hE_low
  have hE₁_low : 6 * Fintype.card F ^ (Module.finrank F (V ⧸ Γ) - 1) ≤ E₁.ncard := by
    rw [hW_sub]; apply Nat.cast_le (α := ℝ).mp; push_cast at hE_low_real ⊢; linarith
  have : Finite (V ⧸ Γ) := Module.finite_of_finite F
  have hT₁_sub : T₁ ⊆ {w : V ⧸ Γ | (radialProj F w E₁).ncard ≤ M} := by
    rintro _ ⟨y, hyT, rfl⟩; exact (ncard_radialProj_mkQ_image_le Γ y E).trans hyT
  have hcodim1 :=
    ncard_radialProj_le_lt_twelve (F := F) (V := V ⧸ Γ) E₁ hM_pos hE₁_low (hW_sub.symm ▸ hM)
  rw [hW_sub] at hcodim1
  have hT₁_lt := (Nat.cast_le (α := ℝ).mpr (Set.ncard_le_ncard hT₁_sub)).trans_lt hcodim1
  have hqk_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k
  have hE_pos : (0 : ℝ) < (E.ncard : ℝ) := by push_cast at hE_low_real; linarith
  have hinv_E₁ : (E₁.ncard : ℝ)⁻¹ ≤ 5 * (E.ncard : ℝ)⁻¹ := by
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < 5⁻¹ * (E.ncard : ℝ)) hE_im
    rwa [mul_inv, inv_inv] at h1
  have hT₁_lt60 := (hT₁_lt.trans_le
    (mul_le_mul_of_nonneg_left hinv_E₁ (by positivity))).trans_eq
    (by ring : 12 * (Fintype.card F : ℝ) ^ k * (M : ℝ) * (5 * (E.ncard : ℝ)⁻¹) =
      60 * (Fintype.card F : ℝ) ^ k * (M : ℝ) * (E.ncard : ℝ)⁻¹)
  change (T.ncard : ℝ) < _; linarith

/-- **Strengthened General-$k$ Large-Set Radial Projection Bound**: in a finite-dimensional vector
space $V$ over a finite field $F$ of cardinality $q = |F|$, for $k < \dim_F V$,
$30 q^k \le |E| \le q^{k+1}$, and any real threshold $0 < M \le 4^{-1} q^k$,
`({y : V | ((radialProj F y E).ncard : ℝ) ≤ M}.ncard : ℝ) <
300 * (Fintype.card F : ℝ) ^ k * M * (E.ncard : ℝ)⁻¹`. -/
theorem ncard_radialProj_le_lt_three_hundred {k : ℕ} (hk : k < Module.finrank F V) (E : Set V)
    (hE_low : 30 * Fintype.card F ^ k ≤ E.ncard) (hE_high : E.ncard ≤ Fintype.card F ^ (k + 1))
    {M : ℝ} (hM_pos : 0 < M) (hM : M ≤ 4⁻¹ * (Fintype.card F : ℝ) ^ k) :
    ({y : V | ((radialProj F y E).ncard : ℝ) ≤ M}.ncard : ℝ) <
      300 * (Fintype.card F : ℝ) ^ k * M * (E.ncard : ℝ)⁻¹ := by
  have hqk_pos : 1 ≤ Fintype.card F ^ k := Nat.one_le_pow k _ Fintype.card_pos
  have hE2 : 2 ≤ E.ncard := by omega
  have hE_pos : (0 : ℝ) < (E.ncard : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqk_real_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k
  rcases lt_or_ge M 1 with hM_lt1 | hM_ge1
  · have hemp : {y : V | ((radialProj F y E).ncard : ℝ) ≤ M} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have := Nat.one_le_cast (α := ℝ).mpr (one_le_ncard_radialProj_of_two_le_ncard F y hE2)
      linarith
    rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
  · let M₀ : ℕ := ⌊M⌋₊
    have hM₀_le : (M₀ : ℝ) ≤ M := Nat.floor_le hM_pos.le
    have hset_eq : {y : V | ((radialProj F y E).ncard : ℝ) ≤ M} =
        {y : V | (radialProj F y E).ncard ≤ M₀} := by
      ext y; simp only [Set.mem_ofPred_eq, M₀, Nat.le_floor_iff hM_pos.le]
    rw [hset_eq]
    exact (ncard_radialProj_le_nat_lt_three_hundred hk E hE_low hE_high (Nat.floor_pos.mpr hM_ge1)
      (hM₀_le.trans hM)).trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM₀_le (by positivity)) (inv_nonneg.mpr hE_pos.le))

end LargeGeneral

section SmallSetConjecture

section EightRichHelpers

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma eightRich_moment_bounds (A : Set V)
    (L8 : Finset {ℓ : AffineSubspace F V // IsAffineLine F ℓ})
    (hL8 : ∀ ℓ ∈ L8, 8 ≤ (A ∩ (ℓ.val : Set V)).ncard) :
    7 * (∑ ℓ ∈ L8, (A ∩ (ℓ.val : Set V)).ncard) ≤ A.ncard * (A.ncard - 1) ∧
      7 * (∑ ℓ ∈ L8, (A ∩ (ℓ.val : Set V)).ncard ^ 2) ≤ 8 * (A.ncard * (A.ncard - 1)) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have h1 : 7 * (∑ ℓ ∈ L8, (A ∩ (ℓ.val : Set V)).ncard) ≤ A.ncard * (A.ncard - 1) := by
    rw [Finset.mul_sum, ← sum_ncard_inter_mul_sub_one_isAffineLine (F := F) (V := V) A]
    refine (Finset.sum_le_sum fun ℓ hℓ ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    have h8 := hL8 ℓ hℓ; rw [mul_comm 7]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : 7 * (∑ ℓ ∈ L8, (A ∩ (ℓ.val : Set V)).ncard ^ 2) ≤ 8 * (A.ncard * (A.ncard - 1)) := by
    rw [Finset.mul_sum, ← sum_ncard_inter_mul_sub_one_isAffineLine (F := F) (V := V) A,
      Finset.mul_sum]
    refine (Finset.sum_le_sum fun ℓ hℓ ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hL8 ℓ hℓ)
    rw [hm, (by omega : 8 + m - 1 = 7 + m)]; nlinarith
  exact ⟨h1, h2⟩

private lemma eightRich_weighted_lower (A U : Set V)
    (L8 : Finset {ℓ : AffineSubspace F V // IsAffineLine F ℓ})
    (hL8 : ∀ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
      8 ≤ (A ∩ (ℓ.val : Set V)).ncard → ℓ ∈ L8)
    (hA2 : 2 ≤ A.ncard)
    (hU : ∀ w ∈ U, ((radialProj F w A).ncard : ℝ) < 46⁻¹ * (A.ncard : ℝ)) :
    (39 / 46 : ℝ) * (U.ncard : ℝ) * (A.ncard : ℝ) ≤
      ∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ) * ((U ∩ (ℓ.val : Set V)).ncard : ℝ) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have hpt : ∀ w ∈ U.toFinset, (39 / 46 : ℝ) * (A.ncard : ℝ) ≤
      ∑ ℓ ∈ L8, if w ∈ ℓ.val then ((A ∩ (ℓ.val : Set V)).ncard : ℝ) else 0 := by
    intro w hw
    let Lw : Finset (AffineSubspace F V) := (radialProj F w A).toFinset
    have hA_le_sum : A.ncard ≤ ∑ ℓ ∈ Lw, (A ∩ (ℓ : Set V)).ncard :=
      le_sum_finset_ncard_inter_of_radialProj_subset hA2 (fun _ hℓ ↦ Set.mem_toFinset.mpr hℓ)
    let Lw_poor := Lw.filter (fun ℓ : AffineSubspace F V ↦ (A ∩ (ℓ : Set V)).ncard < 8)
    let Lw_rich := Lw.filter (fun ℓ : AffineSubspace F V ↦ 8 ≤ (A ∩ (ℓ : Set V)).ncard)
    have hpart : (∑ ℓ ∈ Lw, (A ∩ (ℓ : Set V)).ncard) =
        (∑ ℓ ∈ Lw_poor, (A ∩ (ℓ : Set V)).ncard) + ∑ ℓ ∈ Lw_rich, (A ∩ (ℓ : Set V)).ncard := by
      rw [← Finset.sum_filter_add_sum_filter_not Lw
        (fun ℓ : AffineSubspace F V ↦ (A ∩ (ℓ : Set V)).ncard < 8)]
      congr 2; ext ℓ; simp [Lw_rich]
    have hpoor_nat : (∑ ℓ ∈ Lw_poor, (A ∩ (ℓ : Set V)).ncard) ≤ 7 * (radialProj F w A).ncard := by
      have hcard_le : Lw_poor.card ≤ (radialProj F w A).ncard := by
        rw [Set.ncard_eq_toFinset_card' (radialProj F w A)]; exact Finset.card_filter_le Lw _
      exact (Finset.sum_le_sum (g := fun _ ↦ 7) fun ℓ hℓ ↦ by
        have := (Finset.mem_filter.mp hℓ).2; omega).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left 7 hcard_le)
    have hrich_le : (∑ ℓ ∈ Lw_rich, ((A ∩ (ℓ : Set V)).ncard : ℝ)) ≤
        ∑ ℓ ∈ L8, if w ∈ ℓ.val then ((A ∩ (ℓ.val : Set V)).ncard : ℝ) else 0 := by
      let emb : {ℓ : AffineSubspace F V // ℓ ∈ Lw_rich} ↪
          {ℓ : AffineSubspace F V // IsAffineLine F ℓ} :=
        ⟨fun ℓ ↦ ⟨ℓ.val, isAffineLine_of_mem_radialProj
            (Set.mem_toFinset.mp (Finset.mem_filter.mp ℓ.property).1)⟩,
          fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
      have himg_sub : Finset.univ.map emb ⊆ L8 := by
        intro ℓ hℓ; rcases Finset.mem_map.mp hℓ with ⟨ℓ₀, -, rfl⟩
        exact hL8 (emb ℓ₀) (Finset.mem_filter.mp ℓ₀.property).2
      rw [← Finset.sum_coe_sort Lw_rich]
      have heq_map : (∑ ℓ : {ℓ // ℓ ∈ Lw_rich}, ((A ∩ (ℓ.val : Set V)).ncard : ℝ)) =
          ∑ ℓ ∈ Finset.univ.map emb, if w ∈ ℓ.val then ((A ∩
              (ℓ.val : Set V)).ncard : ℝ) else 0 := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        dsimp only [emb, Function.Embedding.coeFn_mk]
        split_ifs with h
        · rfl
        · exact absurd
            (mem_of_mem_radialProj (Set.mem_toFinset.mp (Finset.mem_filter.mp ℓ.property).1)) h
      rw [heq_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
    have hA_real : (A.ncard : ℝ) ≤
        7 * ((radialProj F w A).ncard : ℝ) + ∑ ℓ ∈ Lw_rich, ((A ∩ (ℓ : Set V)).ncard : ℝ) := by
      exact_mod_cast (by omega :
        A.ncard ≤ 7 * (radialProj F w A).ncard + ∑ ℓ ∈ Lw_rich, (A ∩ (ℓ : Set V)).ncard)
    have hw_lt := hU w (Set.mem_toFinset.mp hw)
    linarith
  have hsum_U : (39 / 46 : ℝ) * (U.ncard : ℝ) * (A.ncard : ℝ) ≤
      ∑ w ∈ U.toFinset, ∑ ℓ ∈ L8, if w ∈ ℓ.val then ((A ∩ (ℓ.val : Set V)).ncard : ℝ) else 0 := by
    have hcardU : (U.ncard : ℝ) = (U.toFinset.card : ℝ) := by
      exact_mod_cast Set.ncard_eq_toFinset_card' U
    calc (39 / 46 : ℝ) * (U.ncard : ℝ) * (A.ncard : ℝ)
        = ∑ _w ∈ U.toFinset, (39 / 46 : ℝ) * (A.ncard : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hcardU]; ring
      _ ≤ ∑ w ∈ U.toFinset, ∑ ℓ ∈ L8, if w ∈ ℓ.val then ((A ∩ (ℓ.val : Set V)).ncard : ℝ) else 0 :=
          Finset.sum_le_sum hpt
  refine hsum_U.trans (le_of_eq ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hite : ∀ w : V, (if w ∈ ℓ.val then ((A ∩ (ℓ.val : Set V)).ncard : ℝ) else 0) =
      ((A ∩ (ℓ.val : Set V)).ncard : ℝ) * (if w ∈ ℓ.val then (1 : ℝ) else 0) := fun w ↦ by
    by_cases hw : w ∈ ℓ.val <;> simp [hw]
  simp_rw [hite, ← Finset.mul_sum]; congr 1
  have hnat : (U ∩ (ℓ.val : Set V)).ncard = (U.toFinset.filter (· ∈ ℓ.val)).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp
  rw [hnat, Finset.card_filter]; push_cast; rfl

end EightRichHelpers

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Codimension-$1$ $8$-Rich Line Radial Projection Bound**: in a $(k + 1)$-dimensional vector
space $V$ ($k \ge 1$) over a finite field $F$ of cardinality $q = |F| \ge 51$, for any subset
$A \subseteq V$ satisfying $48 \le |A| \le q^k$,
`{w : V | ((radialProj F w A).ncard : ℝ) < 46⁻¹ * (A.ncard : ℝ)}.ncard ≤ 3 * Fintype.card F ^ k`. -/
theorem ncard_radialProj_lt_fortySix_inv_le {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank F V = k + 1) (hq : 51 ≤ Fintype.card F) (A : Set V)
    (hA_low : 48 ≤ A.ncard) (hA_high : A.ncard ≤ Fintype.card F ^ k) :
    {w : V | ((radialProj F w A).ncard : ℝ) < 46⁻¹ * (A.ncard : ℝ)}.ncard ≤
      3 * Fintype.card F ^ k := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let U : Set V := {w : V | ((radialProj F w A).ncard : ℝ) < 46⁻¹ * (A.ncard : ℝ)}
  rcases eq_or_ne U.ncard 0 with hU0 | hU_ne
  · change U.ncard ≤ _; rw [hU0]; exact Nat.zero_le _
  · have hU_nonempty : U.Nonempty := Set.nonempty_of_ncard_ne_zero hU_ne
    have hU_pos : (0 : ℝ) < (U.ncard : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU_ne)
    have hA2 : 2 ≤ A.ncard := by omega
    have hA_pos : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd2 : 2 ≤ Module.finrank F V := by omega
    have hd1 : 1 ≤ Module.finrank F V := Nat.one_le_of_lt hd2
    have hsub_dim : Module.finrank F V - 1 = k := by omega
    set q := Fintype.card F
    set Qk : ℝ := (q : ℝ) ^ k with hQk_def
    have hQk_pos : (0 : ℝ) < Qk := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k
    have hA_high_real : (A.ncard : ℝ) ≤ Qk := by
      simpa [hQk_def] using (Nat.cast_le (α := ℝ).mpr hA_high)
    let LAll := {ℓ : AffineSubspace F V // IsAffineLine F ℓ}
    let L8 := (Finset.univ : Finset LAll).filter (fun ℓ ↦ 8 ≤ (A ∩ (ℓ.val : Set V)).ncard)
    have hlow := eightRich_weighted_lower A U L8
      (fun ℓ h8 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h8⟩) hA2 (fun _ hw ↦ hw)
    obtain ⟨hm1_nat, hm2_nat⟩ :=
      eightRich_moment_bounds A L8 (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2)
    have hpair_le : A.ncard * (A.ncard - 1) ≤ A.ncard ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hm1_real :
        (∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ)) ≤ (1 / 7 : ℝ) * (A.ncard : ℝ) ^ 2 := by
      have : 7 * (∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ)) ≤ (A.ncard : ℝ) ^ 2 := by
        exact_mod_cast hm1_nat.trans hpair_le
      linarith
    have hm2_real :
        (∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ) ^ 2) ≤ (8 / 7 : ℝ) * (A.ncard : ℝ) ^ 2 := by
      have : 7 * (∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ) ^ 2) ≤ 8 * (A.ncard : ℝ) ^ 2 := by
        exact_mod_cast hm2_nat.trans (Nat.mul_le_mul_left 8 hpair_le)
      linarith
    set μU : ℝ := (U.ncard : ℝ) / Qk with hμU_def
    have hsplit : (∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ) * ((U ∩
        (ℓ.val : Set V)).ncard : ℝ)) =
        μU * (∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ)) +
          ∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ) * (((U ∩ (ℓ.val : Set V)).ncard : ℝ) -
              μU) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmean_le : μU * (∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ)) ≤
        (1 / 7 : ℝ) * (U.ncard : ℝ) * (A.ncard : ℝ) := by
      have hμU_pos : (0 : ℝ) ≤ μU := div_nonneg hU_pos.le hQk_pos.le
      have hA_sq : (A.ncard : ℝ) ^ 2 ≤ Qk * (A.ncard : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hA_high_real hA_pos.le
      calc μU * (∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ))
          ≤ μU * ((1 / 7 : ℝ) * (Qk * (A.ncard : ℝ))) := mul_le_mul_of_nonneg_left
              (hm1_real.trans (mul_le_mul_of_nonneg_left hA_sq (by norm_num))) hμU_pos
        _ = (1 / 7 : ℝ) * (U.ncard : ℝ) * (A.ncard : ℝ) := by rw [hμU_def]; field_simp [hQk_pos.ne']
    have hdev_low : (2 / 3 : ℝ) * (U.ncard : ℝ) * (A.ncard : ℝ) ≤
        ∑ ℓ ∈ L8, ((A ∩ (ℓ.val : Set V)).ncard : ℝ) * (((U ∩ (ℓ.val : Set V)).ncard : ℝ) - μU) := by
      have := mul_pos hU_pos hA_pos; linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq L8
      (fun ℓ ↦ ((A ∩ (ℓ.val : Set V)).ncard : ℝ)) (fun ℓ ↦ ((U ∩ (ℓ.val : Set V)).ncard : ℝ) - μU)
    have hvar_all := sum_sq_ncard_inter_sub_div_lt (F := F) (V := V) (A := U) hd1 hU_nonempty
    rw [hsub_dim] at hvar_all
    have hq_rat : (q : ℝ) / ((q : ℝ) - 1) ≤ (51 / 50 : ℝ) := by
      have hq_real : (51 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      rw [div_le_iff₀ (by linarith)]; linarith
    have hvar_L8 : (∑ ℓ ∈ L8, (((U ∩ (ℓ.val : Set V)).ncard : ℝ) - μU) ^ 2) ≤
        (51 / 50 : ℝ) * Qk * (U.ncard : ℝ) :=
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans hvar_all.le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_rat hQk_pos.le) hU_pos.le)
    have hsq_comb := ((pow_le_pow_left₀ (by positivity) hdev_low 2).trans hcs).trans
      (mul_le_mul hm2_real hvar_L8 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    have hU_le_real : (U.ncard : ℝ) ≤ ((3 * q ^ k : ℕ) : ℝ) := by
      have hmul : ((4 / 9 : ℝ) * (U.ncard : ℝ)) * ((U.ncard : ℝ) * (A.ncard : ℝ) ^ 2) ≤
          ((204 / 175 : ℝ) * Qk) * ((U.ncard : ℝ) * (A.ncard : ℝ) ^ 2) := by linarith
      have := le_of_mul_le_mul_right hmul (by positivity : (0 : ℝ) < (U.ncard : ℝ) * A.ncard ^ 2)
      simpa [hQk_def] using (by linarith : (U.ncard : ℝ) ≤ 3 * Qk)
    exact Nat.cast_le.mp hU_le_real

/-- **Finite-Field Radial Projection Theorem**: in a finite-dimensional vector space $V$ over a
finite field $F$ of cardinality $q = |F|$, for any integer $1 \le k \le \dim_F V - 1$ and any
subset $E \subseteq V$ satisfying $q^{k-1} < |E| \le q^k$,
`{y : V | ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)}.ncard ≤
10 * Fintype.card F ^ k`. -/
theorem ncard_radialProj_lt_fifty_inv_le {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ Module.finrank F V - 1) (E : Set V)
    (hE_gt : Fintype.card F ^ (k - 1) < E.ncard)
    (hE_le : E.ncard ≤ Fintype.card F ^ k) :
    {y : V | ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)}.ncard ≤
      10 * Fintype.card F ^ k := by
  have : Finite V := Module.finite_of_finite F
  have hk_lt : k < Module.finrank F V := by omega
  have hqk1 : 1 ≤ Fintype.card F ^ (k - 1) := Nat.one_le_pow (k - 1) _ Fintype.card_pos
  have hE2 : 2 ≤ E.ncard := by omega
  let T : Set V := {y : V | ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)}
  rcases le_or_gt E.ncard 50 with hE50 | hE51
  · have hemp : T = ∅ := by
      ext y; simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h1 : (1 : ℝ) ≤ ((radialProj F y E).ncard : ℝ) :=
        Nat.one_le_cast.mpr (one_le_ncard_radialProj_of_two_le_ncard F y hE2)
      have hE50_real : (E.ncard : ℝ) ≤ 50 := by exact_mod_cast hE50
      linarith
    change T.ncard ≤ _; rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  · rcases le_or_gt (Fintype.card F) 50 with hq50 | hq51
    · have hemp : T = ∅ := by
        ext y; simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hdeg := ncard_diff_singleton_le_mul_ncard_radialProj F y E
        have hdiff_add : E.ncard ≤ (E \ {y}).ncard + 1 := by
          by_cases hyE : y ∈ E
          · exact (Set.ncard_sdiff_singleton_add_one hyE (Set.toFinite E)).ge
          · rw [Set.sdiff_singleton_eq_self hyE]; omega
        have h1 : 1 ≤ (radialProj F y E).ncard := one_le_ncard_radialProj_of_two_le_ncard F y hE2
        have hq49 :
            (Fintype.card F - 1) * (radialProj F y E).ncard ≤ 49 * (radialProj F y E).ncard :=
          Nat.mul_le_mul_right _ (by omega)
        have h50_real : (E.ncard : ℝ) ≤ 50 * ((radialProj F y E).ncard : ℝ) := by
          exact_mod_cast (by omega : E.ncard ≤ 50 * (radialProj F y E).ncard)
        linarith
      change T.ncard ≤ _; rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
    · set q := Fintype.card F with hq_def
      have hE_gt50 : (50 : ℝ) < (E.ncard : ℝ) := by exact_mod_cast hE51
      have hweak := ncard_radialProj_lt_inv_mul_lt (F := F) E (C := 50) (by norm_num) hE_gt50
      have hE_le_real : (E.ncard : ℝ) ≤ (q : ℝ) ^ k := by exact_mod_cast hE_le
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hT_bound : (T.ncard : ℝ) ≤ 49⁻¹ * (q : ℝ) ^ (k + 1) := by
        change (T.ncard : ℝ) < _ at hweak
        rw [(by norm_num : (50 - 1 : ℝ)⁻¹ = 49⁻¹), ← hq_def] at hweak
        refine hweak.le.trans ?_
        calc 49⁻¹ * (q : ℝ) * (E.ncard : ℝ)
            ≤ 49⁻¹ * (q : ℝ) * (q : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hE_le_real (by positivity)
          _ = 49⁻¹ * (q : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
      have hE_bound : (E.ncard : ℝ) ≤ 51⁻¹ * (q : ℝ) ^ (k + 1) := by
        have hq51_real : (51 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq51
        calc (E.ncard : ℝ)
            ≤ 51⁻¹ * (51 * (q : ℝ) ^ k) := by linarith
          _ ≤ 51⁻¹ * ((q : ℝ) * (q : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hq51_real (pow_nonneg hq_pos.le k)) (by norm_num)
          _ = 51⁻¹ * (q : ℝ) ^ (k + 1) := by rw [pow_succ']
      obtain ⟨Γ, hΓ_dim, hE_im, hT_im⟩ :=
        Submodule.exists_finrank_eq_and_ncard_mkQ_image_ge_of_bound
          hk_lt (by norm_num : (0 : ℝ) ≤ 51⁻¹) (by norm_num : (0 : ℝ) ≤ 49⁻¹) hE_bound hT_bound
      have hW_dim : Module.finrank F (V ⧸ Γ) = k + 1 := by
        have hadd := Submodule.finrank_quotient_add_finrank Γ; omega
      let E₁ : Set (V ⧸ Γ) := Submodule.mkQ Γ '' E
      let T₁ : Set (V ⧸ Γ) := Submodule.mkQ Γ '' T
      rw [(by norm_num : (1 + 4 * (51⁻¹ : ℝ))⁻¹ = (51 / 55 : ℝ))] at hE_im
      rw [(by norm_num : (1 + 4 * (49⁻¹ : ℝ))⁻¹ = (49 / 53 : ℝ))] at hT_im
      have hE₁_low : 48 ≤ E₁.ncard := by
        have hE51_real : (51 : ℝ) ≤ (E.ncard : ℝ) := by exact_mod_cast hE51
        have hgt47 : ((47 : ℕ) : ℝ) < (E₁.ncard : ℝ) := by push_cast; linarith
        have := Nat.cast_lt.mp hgt47; omega
      have hE₁_high : E₁.ncard ≤ q ^ k := (Set.ncard_image_le (Set.toFinite E)).trans hE_le
      have : Finite (V ⧸ Γ) := Module.finite_of_finite F
      have hT₁_sub :
          T₁ ⊆ {w : V ⧸ Γ | ((radialProj F w E₁).ncard : ℝ) < 46⁻¹ * (E₁.ncard : ℝ)} := by
        rintro _ ⟨y, hyT, rfl⟩; rw [Set.mem_ofPred_eq]
        have hmono : ((radialProj F (Submodule.mkQ Γ y) E₁).ncard : ℝ) ≤
            ((radialProj F y E).ncard : ℝ) :=
          Nat.cast_le.mpr (ncard_radialProj_mkQ_image_le Γ y E)
        have hy_lt : ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ) := hyT
        linarith
      have hT₁_real : (T₁.ncard : ℝ) ≤ 3 * (q : ℝ) ^ k := by
        exact_mod_cast (Set.ncard_le_ncard hT₁_sub).trans
          (ncard_radialProj_lt_fortySix_inv_le hk1 hW_dim hq51 E₁ hE₁_low hE₁_high)
      have hT_le10_real : (T.ncard : ℝ) ≤ ((10 * q ^ k : ℕ) : ℝ) := by
        have := pow_nonneg hq_pos.le k; push_cast; linarith
      exact Nat.cast_le.mp hT_le10_real

/-- Codimension-$1$ specialization of the finite-field radial projection theorem: when
$\dim_F V = k + 1$ ($k \ge 1$) and $q^{k-1} < |E| \le q^k$,
`{y : V | ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)}.ncard ≤
10 * Fintype.card F ^ k`. -/
theorem ncard_radialProj_lt_fifty_inv_le_of_finrank_eq_succ {k : ℕ}
    (hk1 : 1 ≤ k) (hdim : Module.finrank F V = k + 1) (E : Set V)
    (hE_gt : Fintype.card F ^ (k - 1) < E.ncard)
    (hE_le : E.ncard ≤ Fintype.card F ^ k) :
    {y : V | ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)}.ncard ≤
      10 * Fintype.card F ^ k :=
  ncard_radialProj_lt_fifty_inv_le hk1 (by omega) E hE_gt hE_le

end SmallSetConjecture

section TightnessAndWitnesses

section AffineSubspaceAndLineUnion

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Affine-Subspace Tightness for Small-Set Radial Projections**: over a finite field $F$ of
cardinality $q = |F| \ge 51$, for any nonempty affine subspace $\Lambda \subseteq V$ whose
direction submodule has dimension $\dim_F \mathrm{dir}(\Lambda) = k \ge 1$, the underlying set
$E = \Lambda$ has cardinality $|E| = q^k$ and satisfies
`Fintype.card F ^ k ≤ {y : V | ((radialProj F y (Λ : Set V)).ncard : ℝ) <
50⁻¹ * ((Λ : Set V).ncard : ℝ)}.ncard`. -/
theorem pow_le_ncard_radialProj_lt_fifty_inv_of_affineSubspace
    (hq : 51 ≤ Fintype.card F) {k : ℕ} (hk : 1 ≤ k)
    {Λ : AffineSubspace F V} (hΛ : (Λ : Set V).Nonempty)
    (hdim : Module.finrank F Λ.direction = k) :
    (Λ : Set V).ncard = Fintype.card F ^ k ∧
      Fintype.card F ^ k ≤
        {y : V |
          ((radialProj F y (Λ : Set V)).ncard : ℝ) <
            50⁻¹ * ((Λ : Set V).ncard : ℝ)}.ncard := by
  have : Finite V := Module.finite_of_finite F
  have hcardΛ : (Λ : Set V).ncard = Fintype.card F ^ k := by
    change Nat.card Λ = Fintype.card F ^ k; rw [card_eq_pow_finrank_direction hΛ, hdim]
  refine ⟨hcardΛ, hcardΛ ▸ Set.ncard_le_ncard fun y hy ↦ ?_⟩
  rw [Set.mem_ofPred_eq, hcardΛ]
  have hle_qB := ncard_radialProj_le_qBinom_of_subset_affineSubspace Set.Subset.rfl hy hdim
  have hqk_ge51 : 51 ≤ Fintype.card F ^ k := by
    calc 51 ≤ Fintype.card F := hq
      _ = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ k := Nat.pow_le_pow_right Fintype.card_pos hk
  have htel_add : qBinom (Fintype.card F) k 1 * (Fintype.card F - 1) + 1 = Fintype.card F ^ k :=
    (congrArg (· + 1) (qBinom_one_right_mul_sub_one (Fintype.card F) k)).trans
      (Nat.sub_add_cancel (by linarith))
  have h50_le :
      50 * qBinom (Fintype.card F) k 1 ≤ qBinom (Fintype.card F) k 1 * (Fintype.card F - 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hmul_real :
      50 * ((qBinom (Fintype.card F) k 1 : ℕ) : ℝ) < ((Fintype.card F ^ k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 50 * qBinom (Fintype.card F) k 1 < Fintype.card F ^ k)
  have hle_real := Nat.cast_le (α := ℝ).mpr hle_qB
  linarith

/-- **Union-of-Lines Exact Degree-Bound Witness**: for a basepoint $y_0 \in V$ and a nonempty set
$L_0$ of affine lines in $V$ passing through $y_0$, the union $E = \bigcup_{\ell \in L_0} \ell$
satisfies $\pi^{y_0}(E) = L_0$, $|E \setminus \{y_0\}| = (q - 1) |L_0|$ (attaining equality in
`PaperLib.AffineSubspace.ncard_diff_singleton_le_mul_ncard_radialProj`), and
$|E| = 1 + |L_0| (q - 1)$. -/
theorem radialProj_biUnion_isAffineLine_through {y₀ : V}
    {L₀ : Set (AffineSubspace F V)} (hL₀_ne : L₀.Nonempty)
    (hL₀ : ∀ ℓ ∈ L₀, IsAffineLine F ℓ ∧ y₀ ∈ ℓ) :
    radialProj F y₀ (⋃ ℓ ∈ L₀, (ℓ : Set V)) = L₀ ∧
      ((⋃ ℓ ∈ L₀, (ℓ : Set V)) \ {y₀}).ncard = (Fintype.card F - 1) * L₀.ncard ∧
      (⋃ ℓ ∈ L₀, (ℓ : Set V)).ncard = 1 + L₀.ncard * (Fintype.card F - 1) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let E : Set V := ⋃ ℓ ∈ L₀, (ℓ : Set V)
  have hrad : radialProj F y₀ E = L₀ := by
    ext ℓ; rw [mem_radialProj_iff]; refine ⟨?_, fun hℓL ↦ ?_⟩
    · rintro ⟨x, hxE, hxy, rfl⟩
      rcases Set.mem_iUnion₂.mp hxE with ⟨ℓ', hℓ'L, hxℓ'⟩
      exact (eq_affineSpan_pair_of_isAffineLine (hL₀ ℓ' hℓ'L).1 (hL₀ ℓ' hℓ'L).2 hxℓ' hxy.symm) ▸
        hℓ'L
    · obtain ⟨hℓ_line, hy₀ℓ⟩ := hL₀ ℓ hℓL
      have hcardℓ := ncard_of_isAffineLine hℓ_line
      have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      obtain ⟨x, hxℓ, hxy⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
        (s := {y₀}) (t := (ℓ : Set V)) (by simp [hcardℓ]; omega)
      rw [Set.mem_singleton_iff] at hxy
      exact ⟨x, Set.mem_iUnion₂.mpr ⟨ℓ, hℓL, hxℓ⟩, hxy,
        (eq_affineSpan_pair_of_isAffineLine hℓ_line hy₀ℓ hxℓ (Ne.symm hxy)).symm⟩
  have hdiff_eq :
      (E \ {y₀}).toFinset = L₀.toFinset.biUnion (fun ℓ ↦ ((ℓ : Set V) \ {y₀}).toFinset) := by
    ext x
    simp only [E, Set.mem_toFinset, Set.mem_sdiff, Set.mem_iUnion, Set.mem_singleton_iff,
      Finset.mem_biUnion, SetLike.mem_coe]
    exact ⟨fun ⟨⟨ℓ, hℓ, hxℓ⟩, hne⟩ ↦ ⟨ℓ, hℓ, hxℓ, hne⟩,
      fun ⟨ℓ, hℓ, hxℓ, hne⟩ ↦ ⟨⟨ℓ, hℓ, hxℓ⟩, hne⟩⟩
  have hdisj : (↑L₀.toFinset : Set (AffineSubspace F V)).PairwiseDisjoint
      (fun ℓ ↦ ((ℓ : Set V) \ {y₀}).toFinset) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne; rw [Finset.mem_coe, Set.mem_toFinset] at hℓ₁ hℓ₂
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [Set.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff] at hx₁ hx₂
    exact hne ((eq_affineSpan_pair_of_isAffineLine (hL₀ ℓ₁ hℓ₁).1 (hL₀ ℓ₁ hℓ₁).2 hx₁.1
      (Ne.symm hx₁.2)).trans
      (eq_affineSpan_pair_of_isAffineLine (hL₀ ℓ₂ hℓ₂).1 (hL₀ ℓ₂ hℓ₂).2 hx₂.1
        (Ne.symm hx₂.2)).symm)
  have hpunct : (E \ {y₀}).ncard = (Fintype.card F - 1) * L₀.ncard := by
    rw [Set.ncard_eq_toFinset_card' (E \ {y₀}), hdiff_eq, Finset.card_biUnion hdisj]
    have hterm : ∀ ℓ ∈ L₀.toFinset, ((ℓ : Set V) \ {y₀}).toFinset.card = Fintype.card F - 1 := by
      intro ℓ hℓ; obtain ⟨hℓ_line, hy₀ℓ⟩ := hL₀ ℓ (Set.mem_toFinset.mp hℓ)
      rw [← Set.ncard_eq_toFinset_card', Set.ncard_sdiff_singleton_of_mem hy₀ℓ,
        ncard_of_isAffineLine hℓ_line]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_eq_toFinset_card' L₀]
  obtain ⟨ℓ₀, hℓ₀⟩ := hL₀_ne
  have hy₀E : y₀ ∈ E := Set.mem_iUnion₂.mpr ⟨ℓ₀, hℓ₀, (hL₀ ℓ₀ hℓ₀).2⟩
  refine ⟨hrad, hpunct, ?_⟩
  rw [← Set.ncard_sdiff_singleton_add_one hy₀E (Set.toFinite E), hpunct]; ring

end AffineSubspaceAndLineUnion

section ZMod53Witness

/- **Concrete Intended-Domain Non-Vacuity and Two-Sided Tightness Witness on $\mathbb{F}_{53}^3$**:
at $F = \mathbb{Z} / 53\mathbb{Z}$ ($q = 53 \ge 51$), $V = \mathbb{F}_{53}^3$, and $k = 2$, the
coordinate plane $E = \{v \in \mathbb{F}_{53}^3 \mid v_2 = 0\}$ satisfies all hypotheses of
`PaperLib.AffineSubspace.ncard_radialProj_lt_fifty_inv_le` simultaneously
($1 \le 2 \le \dim_F V - 1$ and $53^1 < |E| = 53^2 \le 53^2$) and yields the two-sided sandwich
$53^2 \le |\{y \in \mathbb{F}_{53}^3 : |\pi^y(E)| < 50^{-1} |E|\}| \le 10 \cdot 53^2$. -/
example :
    ({v : Fin 3 → ZMod 53 | v 2 = 0} : Set (Fin 3 → ZMod 53)).ncard = 53 ^ 2 ∧
      53 ^ 2 ≤
        {y : Fin 3 → ZMod 53 |
          ((radialProj (ZMod 53) y {v | v 2 = 0}).ncard : ℝ) <
            50⁻¹ * (({v : Fin 3 → ZMod 53 | v 2 = 0} : Set (Fin 3 → ZMod 53)).ncard : ℝ)}.ncard ∧
      {y : Fin 3 → ZMod 53 |
        ((radialProj (ZMod 53) y {v | v 2 = 0}).ncard : ℝ) <
          50⁻¹ * (({v : Fin 3 → ZMod 53 | v 2 = 0} : Set (Fin 3 → ZMod 53)).ncard : ℝ)}.ncard ≤
        10 * 53 ^ 2 := by
  have : Fact (Nat.Prime 53) := ⟨by decide⟩
  let K : Submodule (ZMod 53) (Fin 3 → ZMod 53) := LinearMap.ker (LinearMap.proj (2 : Fin 3))
  let Λ : AffineSubspace (ZMod 53) (Fin 3 → ZMod 53) := K.toAffineSubspace
  have hΛ_coe : (Λ : Set (Fin 3 → ZMod 53)) = {v : Fin 3 → ZMod 53 | v 2 = 0} := rfl
  have hK_dim : Module.finrank (ZMod 53) K = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (2 : Fin 3) : (Fin 3 → ZMod 53) →ₗ[ZMod 53] ZMod 53)
    rw [LinearMap.range_eq_top.mpr (Function.surjective_eval (2 : Fin 3)), finrank_top,
      Module.finrank_self, Module.finrank_fin_fun] at hrn
    change 1 + Module.finrank (ZMod 53) K = 3 at hrn; omega
  have hΛ_dir : Module.finrank (ZMod 53) Λ.direction = 2 := by
    rw [Submodule.toAffineSubspace_direction]; exact hK_dim
  obtain ⟨hcard, hlow⟩ := pow_le_ncard_radialProj_lt_fifty_inv_of_affineSubspace
    (by rw [ZMod.card]; omega) (by omega : 1 ≤ 2) ⟨0, rfl⟩ hΛ_dir
  rw [hΛ_coe, ZMod.card] at hcard hlow
  have hkd : 2 ≤ Module.finrank (ZMod 53) (Fin 3 → ZMod 53) - 1 := by rw [Module.finrank_fin_fun]
  have hE_gt : Fintype.card (ZMod 53) ^ (2 - 1) <
      ({v : Fin 3 → ZMod 53 | v 2 = 0} : Set (Fin 3 → ZMod 53)).ncard := by
    rw [ZMod.card, hcard]; norm_num
  have hE_le : ({v : Fin 3 → ZMod 53 | v 2 = 0} : Set (Fin 3 → ZMod 53)).ncard ≤
      Fintype.card (ZMod 53) ^ 2 := by rw [ZMod.card, hcard]
  have hupp := ncard_radialProj_lt_fifty_inv_le (F := ZMod 53) (V := Fin 3 → ZMod 53)
    (by omega : 1 ≤ 2) hkd {v | v 2 = 0} hE_gt hE_le
  rw [ZMod.card] at hupp
  exact ⟨hcard, hlow, hupp⟩

end ZMod53Witness

end TightnessAndWitnesses

end PaperLib.AffineSubspace
