/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.PadicFormExistence
public import Mathlib.Data.ZMod.Basic

import Mathlib.Topology.Separation.Hausdorff

/-!
# Serre's Invariant and Classification of Compact $p$-Adic Analytic Manifolds

Let $K$ be a nonarchimedean local field with valuation ring $\mathcal{O}_K$ and finite residue
field $\kappa_K$ of cardinality $q = \lvert \kappa_K \rvert$. Building on the polydisc
decomposition and existence of nowhere vanishing analytic top-forms and volume measures in
`PaperLib.NumberTheory.LocalField.PadicFormExistence`, this module establishes the
ball-partition congruence, defines the canonical Serre invariant, and completes Serre's 1965
classification theorem under standard Lean axioms:

1. **Ball-partition congruence (`PaperLib.LocalField.card_modEq_one_of_coordBall_partition`)**:
   Any finite pairwise disjoint partition of a coordinate ball $B_m(a) \subseteq K^n$ into
   coordinate subballs has cardinality congruent to $1 \pmod{q - 1}$.
2. **Modular reduction of $q$-adic rationals (`PaperLib.LocalField.qAdicMod`)**:
   Well-definedness (`PaperLib.LocalField.qAdicMod_eq_of_eq`), evaluation at $0$ and $q^z$
   (`PaperLib.LocalField.qAdicMod_zero`, `PaperLib.LocalField.qAdicMod_zpow`), and finite
   additivity (`PaperLib.LocalField.qAdicMod_finset_sum`).
3. **Canonical Serre invariant and classification (`PaperLib.LocalField.serreInvariant`)**:
   The invariant $i(X) \in \mathbb{Z}/(q - 1)\mathbb{Z}$ satisfies $\mu_\omega(X) = a / q^b$ with
   $a \equiv i(X) \pmod{q - 1}$ for every nowhere vanishing analytic $n$-form $\omega$ and every
   volume measure $\mu_\omega$ (`PaperLib.LocalField.qAdicMod_volumeMeasure_eq_serreInvariant`,
   `PaperLib.LocalField.exists_univ_eq_div_pow_and_modEq_serreInvariant`), evaluates to
   $r \bmod (q - 1)$ on `DisjointPolydisc K r n`
   (`PaperLib.LocalField.serreInvariant_disjointPolydisc`), is invariant under analytic isomorphisms
   (`PaperLib.LocalField.serreInvariant_eq_of_analyticIso`), and completes the classification
   $r \cdot \mathcal{O}_K^n \cong r' \cdot \mathcal{O}_K^n \iff r \equiv r' \pmod{q - 1}$ for
   $r, r' \ge 1$ and $n \ge 1$ (`PaperLib.LocalField.modEq_of_disjointPolydisc_analyticIso`,
   `PaperLib.LocalField.disjointPolydisc_analyticIso_iff`).

## Main definitions

* `PaperLib.LocalField.qAdicMod`: modular reduction of $q$-adic rationals modulo `q - 1`.
* `PaperLib.LocalField.serreInvariant`: canonical Serre invariant
  $i(X) \in \mathbb{Z}/(q - 1)\mathbb{Z}$.

## Main results

* `PaperLib.LocalField.card_modEq_one_of_coordBall_partition`: every finite coordinate-ball
  partition of a coordinate ball has size congruent to `1` modulo `q - 1`.
* `PaperLib.LocalField.qAdicMod_eq_of_eq`, `PaperLib.LocalField.qAdicMod_zero`,
  `PaperLib.LocalField.qAdicMod_zpow`, `PaperLib.LocalField.qAdicMod_finset_sum`: evaluation and
  additivity properties of `qAdicMod`.
* `PaperLib.LocalField.qAdicMod_volumeMeasure_eq_serreInvariant`,
  `PaperLib.LocalField.exists_univ_eq_div_pow_and_modEq_serreInvariant`: form-independence of
  total volume modulo `q - 1`.
* `PaperLib.LocalField.serreInvariant_disjointPolydisc`,
  `PaperLib.LocalField.serreInvariant_eq_of_analyticIso`,
  `PaperLib.LocalField.modEq_of_disjointPolydisc_analyticIso`,
  `PaperLib.LocalField.disjointPolydisc_analyticIso_iff`: classification of compact $p$-adic
  analytic manifolds modulo `q - 1`.

## References

* [S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis: A Systematic Approach to Rigid
  Analytic Geometry*][bosch-guntzer-remmert] (1984), Grundlehren der mathematischen Wissenschaften
  261, Ch. 5, ISBN 3-540-12546-9.
* [J. W. S. Cassels, *Local Fields*][cassels1986local] (1986), London Mathematical Society Student
  Texts, Ch. 2–3, doi:10.1017/cbo9781139171885.
* Patrick Erik Bradley, Ángel Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic
  analytic manifold*, arXiv:2511.20631 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped ENNReal Manifold NNReal Pointwise WithZero

namespace PaperLib.LocalField

open UnitaryDoubling

universe u v w

/-! ### 1. Ball-Partition Congruence, $q$-Adic Reduction, and the Serre Invariant -/

section SerreInvariantTheory

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem natCard_residueField_cast_zmod :
    ((Nat.card 𝓀[K] : ℕ) : ZMod (Nat.card 𝓀[K] - 1)) = 1 := by
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hsub : Nat.card 𝓀[K] = (Nat.card 𝓀[K] - 1) + 1 := (Nat.sub_add_cancel hq.le).symm
  rw [hsub, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]

/-- **Coordinate-ball partition congruence:** Every finite pairwise disjoint partition `S` of a
coordinate ball `coordBall K n a m` into coordinate subballs satisfies
`S.card ≡ 1 [MOD Nat.card 𝓀[K] - 1]`. -/
theorem card_modEq_one_of_coordBall_partition (n : ℕ)
    (S : Finset ((Fin n → K) × ℤ)) (a : Fin n → K) (m : ℤ)
    (hdisj : (S : Set ((Fin n → K) × ℤ)).PairwiseDisjoint (fun p ↦ coordBall K n p.1 p.2))
    (hunion : (⋃ p ∈ S, coordBall K n p.1 p.2) = coordBall K n a m) :
    ((S.card : ℕ) : ZMod (Nat.card 𝓀[K] - 1)) = 1 := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hSne : S.Nonempty := by
      have ha : a ∈ ⋃ p ∈ S, coordBall K 0 p.1 p.2 :=
        hunion ▸ (mem_coordBall_iff K).mpr fun i ↦ i.elim0
      obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp ha
      exact ⟨p, hp⟩
    obtain ⟨p₀, hp₀⟩ := hSne
    have huniq : S = {p₀} := by
      ext q
      refine ⟨fun hq ↦ ?_, fun hq ↦ (Finset.mem_singleton.mp hq) ▸ hp₀⟩
      rw [Finset.mem_singleton]
      by_contra hne
      have h0 := hdisj (Finset.mem_coe.mpr hq) (Finset.mem_coe.mpr hp₀) hne
      exact h0.notMem_of_mem_left ((mem_coordBall_iff K (x := 0)).mpr fun i ↦ i.elim0)
        ((mem_coordBall_iff K (x := 0)).mpr fun i ↦ i.elim0)
    rw [huniq, Finset.card_singleton, Nat.cast_one]
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
    induction hk : S.card using Nat.strong_induction_on generalizing S with
    | _ k ih =>
      have hSne : S.Nonempty := by
        have ha : a ∈ ⋃ p ∈ S, coordBall K n p.1 p.2 :=
          hunion ▸ (mem_coordBall_iff K).mpr fun _ ↦ by simp
        obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp ha
        exact ⟨p, hp⟩
      obtain ⟨p₀, hp₀S, hp₀max⟩ := S.exists_max_image Prod.snd hSne
      set D : ℤ := p₀.2
      by_cases hDm : D ≤ m
      · have huniq : S = {p₀} := by
          ext q
          refine ⟨fun hq ↦ ?_, fun hq ↦ (Finset.mem_singleton.mp hq) ▸ hp₀S⟩
          rw [Finset.mem_singleton]
          by_contra hne
          have hqm : q.2 ≤ m := (hp₀max q hq).trans hDm
          have hq_in : q.1 ∈ coordBall K n a m := by
            rw [← hunion]
            exact mem_biUnion hq ((mem_coordBall_iff K).mpr fun _ ↦ by simp)
          have hsub_q : coordBall K n a m ⊆ coordBall K n q.1 q.2 := by
            intro x hx
            rw [coordBall_eq_of_mem K hq_in, mem_coordBall_iff] at hx
            rw [mem_coordBall_iff]
            intro i
            exact valBall_antitone hqm (hx i)
          have hp_in : p₀.1 ∈ coordBall K n a m := by
            rw [← hunion]
            exact mem_biUnion hp₀S ((mem_coordBall_iff K).mpr fun _ ↦ by simp)
          exact (hdisj (Finset.mem_coe.mpr hq) (Finset.mem_coe.mpr hp₀S) hne).notMem_of_mem_left
            (hsub_q hp_in) ((mem_coordBall_iff K).mpr fun _ ↦ by simp)
        rw [← hk, huniq, Finset.card_singleton, Nat.cast_one]
      · have hm_lt : m ≤ D - 1 := by omega
        let P : Set (Fin n → K) := coordBall K n p₀.1 (D - 1)
        have hp₀_in_am : p₀.1 ∈ coordBall K n a m := by
          rw [← hunion]
          exact mem_biUnion hp₀S ((mem_coordBall_iff K).mpr fun _ ↦ by simp)
        have hP_sub : P ⊆ coordBall K n a m := by
          intro x hx
          rw [coordBall_eq_of_mem K hp₀_in_am]
          intro i
          exact valBall_antitone hm_lt (hx i)
        let S₀ : Finset ((Fin n → K) × ℤ) := S.filter (fun q ↦ ¬ Disjoint (coordBall K n q.1 q.2) P)
        have hS₀_spec : ∀ q ∈ S₀, q.2 = D ∧ coordBall K n q.1 q.2 ⊆ P := fun q hq ↦ by
          obtain ⟨hqS, hnot⟩ := Finset.mem_filter.mp hq
          rcases coordBall_trichotomy K q.1 p₀.1 q.2 (D - 1) with
            ⟨hq_le, hP_sub_q⟩ | ⟨_, hq_sub_P⟩ | hdisj_P
          · exfalso
            have hp₀_q : p₀.1 ∈ coordBall K n q.1 q.2 :=
              hP_sub_q ((mem_coordBall_iff K).mpr fun _ ↦ by simp)
            have hne : q ≠ p₀ := fun heq ↦ by
              have hqD : q.2 = D := congrArg Prod.snd heq
              omega
            exact (hdisj (Finset.mem_coe.mpr hqS) (Finset.mem_coe.mpr hp₀S) hne).notMem_of_mem_left
              hp₀_q ((mem_coordBall_iff K).mpr fun _ ↦ by simp)
          · have hle : q.2 ≤ D := hp₀max q hqS
            have hqD : q.2 = D := by
              by_contra hne_D
              have hq_eq : q.2 = D - 1 := by omega
              have hqP : coordBall K n q.1 q.2 = P := by
                have hq1_P : q.1 ∈ P :=
                  hq_sub_P ((mem_coordBall_iff K).mpr fun _ ↦ by simp)
                rw [hq_eq]
                exact (coordBall_eq_of_mem K hq1_P).symm
              have hne : q ≠ p₀ := fun heq ↦ by
                have hqD' : q.2 = D := congrArg Prod.snd heq
                omega
              have hp₀_q : p₀.1 ∈ coordBall K n q.1 q.2 := by
                rw [hqP]
                exact (mem_coordBall_iff K).mpr fun _ ↦ by simp
              exact (hdisj (Finset.mem_coe.mpr hqS)
                  (Finset.mem_coe.mpr hp₀S) hne).notMem_of_mem_left
                hp₀_q ((mem_coordBall_iff K).mpr fun _ ↦ by simp)
            exact ⟨hqD, hq_sub_P⟩
          · exact False.elim (hnot hdisj_P)
        have hP_union : (⋃ q ∈ S₀, coordBall K n q.1 q.2) = P := by
          refine Subset.antisymm (iUnion₂_subset fun q hq ↦ (hS₀_spec q hq).2) fun x hx ↦ ?_
          have hx_am : x ∈ coordBall K n a m := hP_sub hx
          rw [← hunion] at hx_am
          obtain ⟨q, hqS, hxq⟩ := mem_iUnion₂.mp hx_am
          refine mem_biUnion (Finset.mem_filter.mpr ⟨hqS, ?_⟩) hxq
          rw [Set.not_disjoint_iff]
          exact ⟨x, hxq, hx⟩
        have hS₀_card : S₀.card = Nat.card 𝓀[K] ^ n := by
          let _ : MeasurableSpace K := borel K
          have _ : BorelSpace K := ⟨rfl⟩
          have hmeas_S₀ : haarProd K n P = ∑ q ∈ S₀, haarProd K n (coordBall K n q.1 q.2) := by
            rw [← hP_union]
            exact measure_biUnion_finset
              (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
              fun q _ ↦ (isClopen_coordBall K n q.1 q.2).isOpen.measurableSet
          have hsum_eq : (∑ q ∈ S₀, haarProd K n (coordBall K n q.1 q.2)) =
              (S₀.card : ℝ≥0∞) * ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-D : ℤ)) ^ n := by
            have hterm : ∀ q ∈ S₀,
                haarProd K n (coordBall K n q.1 q.2) =
                  ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-D : ℤ)) ^ n := fun q hq ↦ by
              rw [haarProd_coordBall, (hS₀_spec q hq).1]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          have hP_meas : haarProd K n P =
              ((Nat.card 𝓀[K] ^ n : ℕ) : ℝ≥0∞) * ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-D : ℤ)) ^ n := by
            dsimp only [P]
            rw [haarProd_coordBall]
            have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
            have hqtop : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
            have hsplit : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(D - 1) : ℤ) =
                (Nat.card 𝓀[K] : ℝ≥0∞) * (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-D : ℤ) := by
              rw [show -(D - 1) = (1 : ℤ) + -D by ring, ENNReal.zpow_add hq0 hqtop, zpow_one]
            rw [hsplit, mul_pow, ← Nat.cast_pow]
          have hfac0 : ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-D : ℤ)) ^ n ≠ 0 := by
            refine pow_ne_zero _ (ENNReal.zpow_pos ?_ ?_ _).ne'
            · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
            · exact ENNReal.natCast_ne_top _
          have hfactop : ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-D : ℤ)) ^ n ≠ ∞ :=
            ENNReal.pow_ne_top (ENNReal.zpow_ne_top
              (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _)
          have hcard_eq : (S₀.card : ℝ≥0∞) = ((Nat.card 𝓀[K] ^ n : ℕ) : ℝ≥0∞) := by
            have heq := (hmeas_S₀.symm.trans hP_meas).symm.trans hsum_eq
            push_cast at heq ⊢
            exact (ENNReal.mul_left_inj hfac0 hfactop).mp heq.symm
          exact Nat.cast_injective (R := ℝ≥0∞) hcard_eq
        let S' := insert (p₀.1, D - 1) (S \ S₀)
        have hnot_mem : (p₀.1, D - 1) ∉ S \ S₀ := fun hmem ↦ by
          have hnot := (Finset.mem_sdiff.mp hmem).2
          dsimp only [S₀] at hnot
          have hp₀_mem : p₀.1 ∈ P := (mem_coordBall_iff K).mpr fun _ ↦ by simp
          exact (not_and.mp (Finset.mem_filter.not.mp hnot) (Finset.mem_sdiff.mp hmem).1)
            (Set.not_disjoint_iff.mpr ⟨p₀.1, hp₀_mem, hp₀_mem⟩)
        have hS'_card : S'.card = (S \ S₀).card + 1 := Finset.card_insert_of_notMem hnot_mem
        have hS_split : S.card = (S \ S₀).card + S₀.card := by
          have hS₀_sub : S₀ ⊆ S := Finset.filter_subset _ S
          have h := Finset.card_sdiff_add_card_eq_card hS₀_sub
          omega
        have hq_ge : 2 ≤ Nat.card 𝓀[K] ^ n := by
          have hq1 : 2 ≤ Nat.card 𝓀[K] := Finite.one_lt_card
          calc 2 ≤ Nat.card 𝓀[K] := hq1
            _ = Nat.card 𝓀[K] ^ 1 := (pow_one _).symm
            _ ≤ Nat.card 𝓀[K] ^ n := Nat.pow_le_pow_right Nat.card_pos hn_pos
        have hlt_k : S'.card < k := by
          rw [← hk]
          omega
        have hS'_disj :
            (S' : Set ((Fin n → K) × ℤ)).PairwiseDisjoint (fun p ↦ coordBall K n p.1 p.2) := by
          rw [Finset.coe_insert]
          refine (hdisj.subset (Finset.coe_subset.mpr Finset.sdiff_subset)).insert
            fun q hq _ ↦ ?_
          have hq' := Finset.mem_sdiff.mp (Finset.mem_coe.mp hq)
          by_contra hnot_disj
          exact hq'.2 (Finset.mem_filter.mpr ⟨hq'.1, fun hd ↦ hnot_disj hd.symm⟩)
        have hS'_union : (⋃ p ∈ S', coordBall K n p.1 p.2) = coordBall K n a m := by
          rw [Finset.set_biUnion_insert, show coordBall K n p₀.1 (D - 1) = P from rfl, ← hP_union]
          ext x
          simp only [mem_union, mem_iUnion, exists_prop, Finset.mem_sdiff]
          refine ⟨?_, ?_⟩
          · rintro (⟨q, hq, hxq⟩ | ⟨q, ⟨hqS, _⟩, hxq⟩)
            · rw [← hunion]
              exact mem_biUnion (Finset.filter_subset _ S hq) hxq
            · rw [← hunion]
              exact mem_biUnion hqS hxq
          · intro hx
            rw [← hunion] at hx
            obtain ⟨q, hqS, hxq⟩ := mem_iUnion₂.mp hx
            by_cases hq₀ : q ∈ S₀
            · exact Or.inl ⟨q, hq₀, hxq⟩
            · exact Or.inr ⟨q, ⟨hqS, hq₀⟩, hxq⟩
        have ih_res := ih S'.card hlt_k S' hS'_disj hS'_union rfl
        have hcast_eq : (S.card : ZMod (Nat.card 𝓀[K] - 1)) =
            (S'.card : ZMod (Nat.card 𝓀[K] - 1)) := by
          rw [hS_split, hS'_card, hS₀_card, Nat.cast_add, Nat.cast_add, Nat.cast_pow,
            natCard_residueField_cast_zmod, one_pow, Nat.cast_one]
        rw [← hk]
        exact hcast_eq.trans ih_res

/-- Reduction modulo `q - 1` (`q = Nat.card 𝓀[K]`) of a real number `x = a / q ^ b`
(`a : ℤ`, `b : ℕ`). -/
noncomputable def qAdicMod {x : ℝ}
    (hx : ∃ (a : ℤ) (b : ℕ), x = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) :
    ZMod (Nat.card 𝓀[K] - 1) :=
  ((Classical.choose hx : ℤ) : ZMod (Nat.card 𝓀[K] - 1))

private theorem qAdicRat_modEq_of_eq {a₁ a₂ : ℤ} {b₁ b₂ : ℕ}
    (heq : (a₁ : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b₁ = (a₂ : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b₂) :
    (a₁ : ZMod (Nat.card 𝓀[K] - 1)) = (a₂ : ZMod (Nat.card 𝓀[K] - 1)) := by
  have hq : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul : (a₁ : ℝ) * (Nat.card 𝓀[K] : ℝ) ^ b₂ = (a₂ : ℝ) * (Nat.card 𝓀[K] : ℝ) ^ b₁ := by
    rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)] at heq
    exact heq
  have hint : a₁ * (Nat.card 𝓀[K] : ℤ) ^ b₂ = a₂ * (Nat.card 𝓀[K] : ℤ) ^ b₁ := by
    exact_mod_cast hmul
  have hmod := congrArg (Int.cast : ℤ → ZMod (Nat.card 𝓀[K] - 1)) hint
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, natCard_residueField_cast_zmod,
    one_pow, mul_one] using hmod

/-- Well-definedness of `qAdicMod`: if `x = a / q ^ b`, then
`qAdicMod K hx = (a : ZMod (q - 1))`. -/
theorem qAdicMod_eq_of_eq {x : ℝ}
    (hx : ∃ (a : ℤ) (b : ℕ), x = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b)
    (a : ℤ) (b : ℕ) (heq : x = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) :
    qAdicMod K hx = (a : ZMod (Nat.card 𝓀[K] - 1)) := by
  have hspec := Classical.choose_spec (Classical.choose_spec hx)
  exact qAdicRat_modEq_of_eq K (hspec.symm.trans heq)

private theorem qAdicMod_congr_eq {x y : ℝ} (hxy : x = y)
    (hx : ∃ (a : ℤ) (b : ℕ), x = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b)
    (hy : ∃ (a : ℤ) (b : ℕ), y = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) :
    qAdicMod K hx = qAdicMod K hy := by
  have ⟨a, b, hab⟩ := hx
  rw [qAdicMod_eq_of_eq K hx a b hab, qAdicMod_eq_of_eq K hy a b (hxy.symm.trans hab)]

/-- `qAdicMod` vanishes at `0`. -/
@[simp]
theorem qAdicMod_zero (hx : ∃ (a : ℤ) (b : ℕ), (0 : ℝ) = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) :
    qAdicMod K hx = 0 := by
  rw [qAdicMod_eq_of_eq K hx 0 0 (by simp), Int.cast_zero]

/-- `qAdicMod` evaluates to `1` on any integer power `q ^ z`. -/
@[simp]
theorem qAdicMod_zpow (z : ℤ)
    (hx : ∃ (a : ℤ) (b : ℕ), (Nat.card 𝓀[K] : ℝ) ^ z = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) :
    qAdicMod K hx = 1 := by
  rcases le_or_gt 0 z with hz | hz
  · lift z to ℕ using hz
    rw [qAdicMod_eq_of_eq K hx ((Nat.card 𝓀[K] : ℤ) ^ z) 0 (by simp), Int.cast_pow,
      Int.cast_natCast, natCard_residueField_cast_zmod, one_pow]
  · lift (-z) to ℕ using (by omega) with b hb
    have hzb : z = -(b : ℤ) := by omega
    rw [qAdicMod_eq_of_eq K hx 1 b
      (by rw [hzb, zpow_neg, zpow_natCast, Int.cast_one, one_div]), Int.cast_one]

/-- `qAdicMod` is additive on finite sums of $q$-adic rationals. -/
theorem qAdicMod_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, ∃ (a : ℤ) (b : ℕ), f i = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b)
    (hsum : ∃ (a : ℤ) (b : ℕ), (∑ i ∈ s, f i) = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) :
    qAdicMod K hsum = ∑ i ∈ s.attach, qAdicMod K (hf i.val i.property) := by
  classical
  have hq : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  choose a b hab using fun i : s ↦ hf i.val i.property
  let B : ℕ := s.attach.sup (fun i ↦ b i)
  have hB : ∀ i : s, b i ≤ B := fun i ↦ Finset.le_sup (Finset.mem_attach s i)
  let num : ℤ := ∑ i ∈ s.attach, a i * (Nat.card 𝓀[K] : ℤ) ^ (B - b i)
  have hsum_eq : (∑ i ∈ s, f i) = (num : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ B := by
    rw [← Finset.sum_attach s f, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hab i]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq), mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hB i)]
  rw [qAdicMod_eq_of_eq K hsum num B hsum_eq]
  dsimp only [num]
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, natCard_residueField_cast_zmod, one_pow,
    mul_one, qAdicMod_eq_of_eq K (hf i.val i.property) (a i) (b i) (hab i)]

/-- The canonical **Serre invariant** $i(X) \in \mathbb{Z}/(q - 1)\mathbb{Z}$ of a compact
Hausdorff charted $n$-manifold `X` over `K`, defined via the number of pieces in a finite
chart-ball partition of `X` (for a $p$-adic analytic $n$-manifold, this agrees with the $q$-adic
modular reduction of any analytic volume measure). -/
noncomputable def serreInvariant (n : ℕ) (X : Type v) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (Fin n → K) X] :
    ZMod (Nat.card 𝓀[K] - 1) :=
  ((Classical.choose (exists_chartBall_partition_of_compact K n X) : ℕ) :
    ZMod (Nat.card 𝓀[K] - 1))

private theorem qAdicMod_disjointPolydisc_eq [MeasurableSpace K] [BorelSpace K]
    (r n : ℕ) [MeasurableSpace (DisjointPolydisc K r n)] [BorelSpace (DisjointPolydisc K r n)]
    {ω : NowhereVanishingAnalyticForm K n (DisjointPolydisc K r n)}
    (μω : AnalyticVolumeMeasure K ω)
    (hx : ∃ (a : ℤ) (b : ℕ), μω.measure.real Set.univ = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) :
    qAdicMod K hx = (r : ZMod (Nat.card 𝓀[K] - 1)) := by
  classical
  have _ : IsFiniteMeasure μω.measure := μω.isFiniteMeasure
  let src : Fin r → Set (DisjointPolydisc K r n) := fun i ↦ (disjointPolydiscChart K r n i).source
  have hsrc_meas : ∀ i : Fin r, MeasurableSet (src i) := fun i ↦
    (disjointPolydiscChart K r n i).open_source.measurableSet
  have hsrc_disj : Pairwise (Function.onFun Disjoint src) := fun i j hij ↦ by
    rw [Function.onFun, disjoint_left]
    intro p hpi hpj
    dsimp only [src] at hpi hpj
    rw [disjointPolydiscChart_source] at hpi hpj
    exact hij (hpi.symm.trans hpj)
  have hsrc_union : (⋃ i : Fin r, src i) = Set.univ := by
    ext p
    simp [src]
  have hi_rat : ∀ i : Fin r,
      (∃ (a : ℤ) (b : ℕ), μω.measure.real (src i) = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) ∧
      (∀ hx_i : ∃ (a : ℤ) (b : ℕ),
        μω.measure.real (src i) = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b,
        qAdicMod K hx_i = 1) := by
    intro i
    obtain ⟨S, hS_disj, hS_union, hS_const⟩ :=
      exists_partition_abs_const_on_disjointPolydisc K r n ω i
    let piece : ((Fin n → K) × ℤ) → Set (DisjointPolydisc K r n) := fun p ↦
      (disjointPolydiscChart K r n i).symm '' coordBall K n p.1 p.2
    have hpiece_sub_ball : ∀ p ∈ S, coordBall K n p.1 p.2 ⊆ coordBall K n 0 0 := fun p hp ↦ by
      rw [← hS_union]
      exact subset_biUnion_of_mem (u := fun q : (Fin n → K) × ℤ ↦ coordBall K n q.1 q.2)
        (Finset.mem_coe.mpr hp)
    have hpiece_sub_src : ∀ p ∈ S, piece p ⊆ src i := fun p _ _ ⟨_, _, hy⟩ ↦ by
      rw [← hy]
      dsimp only [src]
      rw [disjointPolydiscChart_source]
      exact disjointPolydiscChart_symm_fst K r n i _
    have hpiece_meas : ∀ p ∈ S, MeasurableSet (piece p) := fun p hp ↦ by
      have heq : piece p = src i ∩ (disjointPolydiscChart K r n i) ⁻¹' coordBall K n p.1 p.2 := by
        ext q
        refine ⟨?_, ?_⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨by
            dsimp only [src]
            rw [disjointPolydiscChart_source]
            exact disjointPolydiscChart_symm_fst K r n i _,
            by rwa [mem_preimage,
              (disjointPolydiscChart K r n i).right_inv
                ((disjointPolydiscChart_target K r n i).symm ▸ hpiece_sub_ball p hp hz)]⟩
        · rintro ⟨hq1, hq2⟩
          exact ⟨disjointPolydiscChart K r n i q, hq2,
            (disjointPolydiscChart K r n i).left_inv hq1⟩
      rw [heq]
      have hcont : Continuous (src i |>.domRestrict (disjointPolydiscChart K r n i)) :=
        continuousOn_iff_continuous_domRestrict.mp
          (disjointPolydiscChart K r n i).continuousOn_toFun
      have himg : (Subtype.val : src i → DisjointPolydisc K r n) ''
          ((src i |>.domRestrict (disjointPolydiscChart K r n i)) ⁻¹'
            coordBall K n p.1 p.2) =
          src i ∩ (disjointPolydiscChart K r n i) ⁻¹' coordBall K n p.1 p.2 := by
        ext q
        refine ⟨?_, fun ⟨hq1, hq2⟩ ↦ ⟨⟨q, hq1⟩, hq2, rfl⟩⟩
        rintro ⟨⟨w, hw⟩, hmem, h⟩
        dsimp only at hmem h
        subst h
        exact ⟨hw, hmem⟩
      rw [← himg]
      exact (MeasurableEmbedding.subtypeVal (hsrc_meas i)).measurableSet_image.mpr
        (hcont.measurable (isClopen_coordBall K n p.1 p.2).isOpen.measurableSet)
    have hpiece_disj : (S : Set ((Fin n → K) × ℤ)).PairwiseDisjoint piece := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, disjoint_left]
      rintro q ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heqz⟩
      have hz_eq : z₁ = z₂ := by
        have hz₁_tgt : z₁ ∈ (disjointPolydiscChart K r n i).target := by
          rw [disjointPolydiscChart_target]
          exact hpiece_sub_ball p₁ hp₁ hz₁
        have hz₂_tgt : z₂ ∈ (disjointPolydiscChart K r n i).target := by
          rw [disjointPolydiscChart_target]
          exact hpiece_sub_ball p₂ hp₂ hz₂
        have := congrArg (disjointPolydiscChart K r n i) heqz
        rw [(disjointPolydiscChart K r n i).right_inv hz₂_tgt,
          (disjointPolydiscChart K r n i).right_inv hz₁_tgt] at this
        exact this.symm
      subst hz_eq
      exact (hS_disj hp₁ hp₂ hne).notMem_of_mem_left hz₁ hz₂
    have hpiece_union : (⋃ p ∈ S, piece p) = src i := by
      refine Subset.antisymm (iUnion₂_subset hpiece_sub_src) fun q hq ↦ ?_
      have hqz : disjointPolydiscChart K r n i q ∈ coordBall K n 0 0 :=
        (disjointPolydiscChart_target K r n i) ▸ (disjointPolydiscChart K r n i).map_source hq
      rw [← hS_union] at hqz
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hqz
      exact mem_biUnion hp ⟨_, hzp, (disjointPolydiscChart K r n i).left_inv hq⟩
    have hmeas_piece : ∀ p ∈ S,
        ∃ c : ℤ, μω.measure.real (piece p) = (Nat.card 𝓀[K] : ℝ) ^ (-(c + (n : ℤ) * p.2)) := by
      intro p hp
      obtain ⟨c, hc⟩ := hS_const p hp
      refine ⟨c, ?_⟩
      have himg : disjointPolydiscChart K r n i '' piece p = coordBall K n p.1 p.2 := by
        ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          rwa [(disjointPolydiscChart K r n i).right_inv
            ((disjointPolydiscChart_target K r n i).symm ▸ hpiece_sub_ball p hp hw)]
        · intro hz
          exact ⟨_, ⟨z, hz, rfl⟩,
            (disjointPolydiscChart K r n i).right_inv
              ((disjointPolydiscChart_target K r n i).symm ▸ hpiece_sub_ball p hp hz)⟩
      have hmeas_eq := μω.measure_eq_chart_integral (disjointPolydiscChart K r n i) ⟨i, rfl⟩
        (piece p) (hpiece_meas p hp) (hpiece_sub_src p hp)
      rw [himg] at hmeas_eq
      have heq : EqOn
          (fun z ↦ ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
            (ω.coeff (disjointPolydiscChart K r n i) z)))
          (fun _ ↦ (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-c)) (coordBall K n p.1 p.2) := by
        intro z hz
        dsimp only
        rw [hc z hz, ennreal_ofReal_nnrat_zpow_residueCard]
      rw [setLIntegral_congr_fun (isClopen_coordBall K n p.1 p.2).isOpen.measurableSet heq,
        setLIntegral_const, haarProd_coordBall] at hmeas_eq
      have hq0_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hpow_nn : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-c) *
          ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-p.2)) ^ n =
          (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(c + (n : ℤ) * p.2)) := by
        rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq0_nn, ← ENNReal.coe_zpow hq0_nn,
          ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_zpow hq0_nn]
        congr 1
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq0_nn]
        congr 1
        ring
      rw [Measure.real, hmeas_eq, hpow_nn, ← ennreal_ofReal_nnrat_zpow_residueCard,
        ENNReal.toReal_ofReal (by positivity)]
      push_cast
      rfl
    choose cp hcp using hmeas_piece
    have hsrc_sum : μω.measure.real (src i) = ∑ p ∈ S, μω.measure.real (piece p) := by
      rw [← hpiece_union]
      exact measureReal_biUnion_finset hpiece_disj (fun p hp ↦ hpiece_meas p hp)
        (fun p _ ↦ measure_ne_top μω.measure _)
    have hterm_rat : ∀ p ∈ S,
        ∃ (a : ℤ) (b : ℕ), μω.measure.real (piece p) = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b := by
      intro p hp
      rw [hcp p hp]
      set exp : ℤ := -(cp p hp + (n : ℤ) * p.2)
      rcases le_or_gt 0 exp with hexp | hexp
      · lift exp to ℕ using hexp with e
        exact ⟨(Nat.card 𝓀[K] : ℤ) ^ e, 0, by rw [zpow_natCast]; simp⟩
      · lift (-exp) to ℕ using (by omega) with b hb
        exact ⟨1, b, by
          rw [show exp = -(b : ℤ) by omega, zpow_neg, zpow_natCast, Int.cast_one, one_div]⟩
    choose ap bp hap using fun p : S ↦ hterm_rat p.val p.property
    let B : ℕ := S.attach.sup (fun p ↦ bp p)
    have hB_ge : ∀ p : S, bp p ≤ B := fun p ↦ Finset.le_sup (Finset.mem_attach S p)
    have hq : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hpart_rat : ∃ (a : ℤ) (b : ℕ),
        μω.measure.real (src i) = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b := by
      refine ⟨∑ p ∈ S.attach, ap p * (Nat.card 𝓀[K] : ℤ) ^ (B - bp p), B, ?_⟩
      rw [hsrc_sum, ← Finset.sum_attach S (fun p ↦ μω.measure.real (piece p)),
        Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hap p]
      push_cast
      rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq), mul_assoc, ← pow_add,
        Nat.sub_add_cancel (hB_ge p)]
    refine ⟨hpart_rat, fun hx_i ↦ ?_⟩
    rw [qAdicMod_congr_eq K hsrc_sum hx_i (hsrc_sum ▸ hx_i),
      qAdicMod_finset_sum K S (fun p ↦ μω.measure.real (piece p))
        (fun p hp ↦ hterm_rat p hp) (hsrc_sum ▸ hx_i)]
    have hpiece_one : ∀ (p) (hp : p ∈ S), qAdicMod K (hterm_rat p hp) = 1 := fun p hp ↦ by
      have hc := hcp p hp
      have hex' : ∃ (a : ℤ) (b : ℕ),
          (Nat.card 𝓀[K] : ℝ) ^ (-(cp p hp + (n : ℤ) * p.2)) =
            (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b := by
        simpa only [← hc] using hterm_rat p hp
      have heq_mod : qAdicMod K (hterm_rat p hp) = qAdicMod K hex' := by
        obtain ⟨a, b, hab⟩ := hterm_rat p hp
        rw [qAdicMod_eq_of_eq K (hterm_rat p hp) a b hab,
          qAdicMod_eq_of_eq K hex' a b (hc ▸ hab)]
      rw [heq_mod, qAdicMod_zpow]
    rw [Finset.sum_congr rfl fun p _ ↦ hpiece_one p.val p.property, Finset.sum_const,
      Finset.card_attach, nsmul_eq_mul, mul_one]
    exact card_modEq_one_of_coordBall_partition K n S 0 0 hS_disj hS_union
  have hpart_i : ∀ i : Fin r,
      ∃ (a : ℤ) (b : ℕ), μω.measure.real (src i) = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b :=
    fun i ↦ (hi_rat i).1
  have huniv_sum : μω.measure.real Set.univ = ∑ i : Fin r, μω.measure.real (src i) := by
    rw [← hsrc_union, Measure.real, measure_iUnion hsrc_disj hsrc_meas, tsum_fintype,
      ENNReal.toReal_sum fun i _ ↦ measure_ne_top μω.measure _]
    rfl
  have hx_sum : ∃ (a : ℤ) (b : ℕ),
      (∑ i ∈ Finset.univ, μω.measure.real (src i)) = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b := by
    simpa only [← huniv_sum] using hx
  rw [qAdicMod_congr_eq K huniv_sum hx hx_sum,
    qAdicMod_finset_sum K Finset.univ (fun i ↦ μω.measure.real (src i))
      (fun i _ ↦ hpart_i i) hx_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ (hi_rat i.val).2 (hpart_i i.val), Finset.sum_const,
    Finset.card_attach, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Serre's 1965 theorem (form independence of total volume mod $q - 1$):** For any compact
Hausdorff $p$-adic analytic $n$-manifold `X` over `K`, any nowhere vanishing analytic $n$-form
`ω`, and any `μω : AnalyticVolumeMeasure K ω`, the $q$-adic modular reduction of
`μω.measure.real Set.univ` equals `serreInvariant K n X`. -/
theorem qAdicMod_volumeMeasure_eq_serreInvariant [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X : Type v} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω)
    (hx : ∃ (a : ℤ) (b : ℕ), μω.measure.real Set.univ = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) :
    qAdicMod K hx = serreInvariant K n X := by
  let N := Classical.choose (exists_chartBall_partition_of_compact K n X)
  have hspec := Classical.choose_spec (exists_chartBall_partition_of_compact K n X)
  let e := Classical.choose hspec
  have hspec₁ := Classical.choose_spec hspec
  let a := Classical.choose hspec₁
  have hspec₂ := Classical.choose_spec hspec₁
  let m := Classical.choose hspec₂
  obtain ⟨he_atlas, hk_tgt, hk_disj, hk_union⟩ := Classical.choose_spec hspec₂
  let f : AnalyticManifoldIso K n X (DisjointPolydisc K N n) :=
    isoDisjointPolydiscOfPartition K e a m he_atlas hk_tgt hk_disj hk_union
  let _ : MeasurableSpace (DisjointPolydisc K N n) := borel (DisjointPolydisc K N n)
  have _ : BorelSpace (DisjointPolydisc K N n) := ⟨rfl⟩
  let μY := μω.pullback K f.symm
  have huniv_eq : μY.measure.real Set.univ = μω.measure.real Set.univ :=
    μω.pullback_measure_real_univ K f.symm
  have hxY : ∃ (a : ℤ) (b : ℕ), μY.measure.real Set.univ = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b :=
    huniv_eq ▸ hx
  have hmod_eq : qAdicMod K hx = qAdicMod K hxY := by
    have ⟨a₀, b₀, hab⟩ := hx
    rw [qAdicMod_eq_of_eq K hx a₀ b₀ hab, qAdicMod_eq_of_eq K hxY a₀ b₀ (huniv_eq.trans hab)]
  rw [hmod_eq, qAdicMod_disjointPolydisc_eq K N n μY hxY]
  rfl

/-- **Serre's 1965 theorem ($q$-adic rationality and Serre invariant congruence):** For any compact
Hausdorff $p$-adic analytic $n$-manifold `X` over `K`, any nowhere vanishing analytic $n$-form
`ω`, and any `μω : AnalyticVolumeMeasure K ω`, there exist `a b : ℕ` with
`μω.measure.real Set.univ = a / q ^ b` and `(a : ZMod (q - 1)) = serreInvariant K n X`. -/
theorem exists_univ_eq_div_pow_and_modEq_serreInvariant [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X : Type v} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω) :
    ∃ (a b : ℕ), μω.measure.real Set.univ = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b ∧
      (a : ZMod (Nat.card 𝓀[K] - 1)) = serreInvariant K n X := by
  obtain ⟨a₀, b, hab⟩ := μω.exists_univ_eq_div_pow K
  have hnonneg : 0 ≤ (a₀ : ℝ) := by
    have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) ^ b := pow_pos (Nat.cast_pos.mpr Nat.card_pos) b
    have hmul : 0 ≤ μω.measure.real Set.univ * (Nat.card 𝓀[K] : ℝ) ^ b :=
      mul_nonneg ENNReal.toReal_nonneg hq_pos.le
    rw [hab, div_mul_cancel₀ _ hq_pos.ne'] at hmul
    exact hmul
  have ha₀_nonneg : 0 ≤ a₀ := Int.cast_nonneg_iff.mp hnonneg
  lift a₀ to ℕ using ha₀_nonneg with a
  have hmod := qAdicMod_volumeMeasure_eq_serreInvariant K μω ⟨(a : ℤ), b, hab⟩
  rw [qAdicMod_eq_of_eq K ⟨(a : ℤ), b, hab⟩ (a : ℤ) b hab, Int.cast_natCast] at hmod
  exact ⟨a, b, by simpa using hab, hmod⟩

private theorem borelSpace_disjointPolydisc [MeasurableSpace K] [BorelSpace K] (r n : ℕ) :
    BorelSpace (DisjointPolydisc K r n) := by
  have _ : BorelSpace 𝒪[K] := Subtype.borelSpace _
  have _ : SecondCountableTopology 𝒪[K] := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : BorelSpace (Fin n → 𝒪[K]) := inferInstance
  have _ : SecondCountableTopology (Fin n → 𝒪[K]) := inferInstance
  exact inferInstance

/-- The canonical Serre invariant of `DisjointPolydisc K r n` equals `(r : ZMod (q - 1))`. -/
@[simp]
theorem serreInvariant_disjointPolydisc (r n : ℕ) :
    serreInvariant K n (DisjointPolydisc K r n) = (r : ZMod (Nat.card 𝓀[K] - 1)) := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have _ : BorelSpace (DisjointPolydisc K r n) := borelSpace_disjointPolydisc K r n
  have hx : ∃ (a : ℤ) (b : ℕ),
      (disjointPolydiscVolumeMeasure K r n).measure.real Set.univ =
        (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b :=
    ⟨(r : ℤ), 0, by simp⟩
  have h := qAdicMod_volumeMeasure_eq_serreInvariant K (disjointPolydiscVolumeMeasure K r n) hx
  rw [qAdicMod_eq_of_eq K hx (r : ℤ) 0 (by simp), Int.cast_natCast] at h
  exact h.symm

/-- Any $p$-adic analytic isomorphism between compact Hausdorff $p$-adic analytic $n$-manifolds
preserves `serreInvariant`. -/
theorem serreInvariant_eq_of_analyticIso {n : ℕ} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
    [HasGroupoid X (analyticGroupoid K n)] [HasGroupoid Y (analyticGroupoid K n)]
    (f : AnalyticManifoldIso K n X Y) :
    serreInvariant K n X = serreInvariant K n Y := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ωY⟩ := exists_nowhereVanishingAnalyticForm K n Y
  obtain ⟨μY⟩ := exists_analyticVolumeMeasure K ωY
  let μX := μY.pullback K f
  obtain ⟨a, b, hab, hmodY⟩ := exists_univ_eq_div_pow_and_modEq_serreInvariant K μY
  have habX : μX.measure.real Set.univ = ((a : ℤ) : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b := by
    rw [μY.pullback_measure_real_univ K f, hab, Int.cast_natCast]
  have hmodX := qAdicMod_volumeMeasure_eq_serreInvariant K μX ⟨(a : ℤ), b, habX⟩
  rw [qAdicMod_eq_of_eq K ⟨(a : ℤ), b, habX⟩ (a : ℤ) b habX, Int.cast_natCast] at hmodX
  exact hmodX.symm.trans hmodY

/-- **Serre's 1965 classification (necessity direction):** If `DisjointPolydisc K r n` and
`DisjointPolydisc K r' n` are $p$-adic analytically isomorphic, then
`r ≡ r' [MOD Nat.card 𝓀[K] - 1]`. -/
theorem modEq_of_disjointPolydisc_analyticIso {r r' n : ℕ}
    (f : AnalyticManifoldIso K n (DisjointPolydisc K r n) (DisjointPolydisc K r' n)) :
    r ≡ r' [MOD Nat.card 𝓀[K] - 1] := by
  have heq := serreInvariant_eq_of_analyticIso K f
  rw [serreInvariant_disjointPolydisc, serreInvariant_disjointPolydisc,
    ZMod.natCast_eq_natCast_iff] at heq
  exact heq

/-- **Serre's 1965 classification (both directions):** For $r, r' \ge 1$ and $n \ge 1$,
`DisjointPolydisc K r n` and `DisjointPolydisc K r' n` are $p$-adic analytically isomorphic if and
only if $r \equiv r' \pmod{q - 1}$. -/
theorem disjointPolydisc_analyticIso_iff {r r' n : ℕ}
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (hn : 1 ≤ n) :
    Nonempty (AnalyticManifoldIso K n (DisjointPolydisc K r n) (DisjointPolydisc K r' n)) ↔
      r ≡ r' [MOD Nat.card 𝓀[K] - 1] :=
  ⟨fun ⟨f⟩ ↦ modEq_of_disjointPolydisc_analyticIso K f,
    disjointPolydisc_analyticIso_of_modEq K hr hr' hn⟩

end SerreInvariantTheory

end PaperLib.LocalField
