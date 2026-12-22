module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicRegularity
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ramsey Extraction, Linear Complex Compatibility, and Dense Hypergraph Counting

Reusable regularity-to-counting bridge under standard Lean axioms for the Conlon–Janzer–Lee Turán
theorem (`SubdivisionAsymptotics`):
1. Two-color hypergraph Ramsey size lower bound (`SimpleGraph.le_hypergraphRamsey₂`).
2. Equal-sized part selection from an equitable polyadic partition family, avoidance of
   high-irregularity `r`-tuples, and two-color hypergraph Ramsey extraction of a dense `v`-part
   family (`SimpleGraph.exists_good_parts_of_regular`).
3. Construction of a compatible `v`-partite `r`-complex `J` from self-regular `(r - 1)`-polyads
   along a linear `r`-uniform pattern `F`, reduction of partite polyadic regularity, and dense
   counting lower bound (`SimpleGraph.extract_polyad_and_count`).

## Main declarations

* `SimpleGraph.le_hypergraphRamsey₂`
* `SimpleGraph.exists_good_parts_of_regular`
* `SimpleGraph.extract_polyad_and_count`

## References

* Dheer Noal Desai, *Spectral Turán problems for intersecting even cycles*, arXiv:2303.15635
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset TauCeti

namespace SimpleGraph

/-! ### Ramsey Extraction, Linear Complex Compatibility, and Dense Counting -/

section RamseyAndCounting

/-- Lower bound `M ≤ R^{(r)}(v, M)` whenever `r ≤ v`. -/
lemma le_hypergraphRamsey₂ {r v M : ℕ} (hrv : r ≤ v) :
    M ≤ Finset.hypergraphRamsey₂ r v M := by
  rcases Finset.isHypergraphRamsey₂_iff.mp
      (Finset.isHypergraphRamsey₂_hypergraphRamsey₂ r v M) (fun _ ↦ (1 : Fin 2)) with
    ⟨S, hSc, hSmono⟩ | ⟨T, hTc, _⟩
  · exfalso; obtain ⟨e, heS, hec⟩ := Finset.exists_subset_card_eq (hrv.trans_eq hSc.symm)
    rw [Finset.isUniformMono_iff] at hSmono
    exact absurd (hSmono e hec heS) (by decide)
  · calc M = #T := hTc.symm
      _ ≤ Fintype.card (Fin (Finset.hypergraphRamsey₂ r v M)) := Finset.card_le_univ T
      _ = Finset.hypergraphRamsey₂ r v M := Fintype.card_fin _

private lemma filter_image_eq_of_subset_image {α β : Type*} [DecidableEq β]
    (P : α → Finset β) (S : Finset α) {T : Finset (Finset β)} (hTS : T ⊆ S.image P) :
    (S.filter fun i ↦ P i ∈ T).image P = T := by
  ext A; simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, fun hAT ↦ ?_⟩
  · rintro ⟨_, ⟨_, hPi⟩, rfl⟩; exact hPi
  · rcases Finset.mem_image.mp (hTS hAT) with ⟨i, hiS, hiA⟩
    exact ⟨i, ⟨hiS, hiA ▸ hAT⟩, hiA⟩

/-- From an equitable polyadic partition family on `H_light`, extract `v` equal-sized parts `P`
of common size `s₀ ≥ |V'| / a 1` such that every `r`-tuple of parts has `< (η / 32) s₀^r`
irregular `r`-cliques and `≥ (η / 2) s₀^r` edges of `H_light`. -/
theorem exists_good_parts_of_regular {V' : Type*} [Fintype V'] [DecidableEq V'] {r : ℕ}
    (H_light : UniformHypergraph r V') {a : ℕ → ℕ}
    {P₁ : Finpartition (Finset.univ : Finset V')}
    {cell : ℕ → Finset (Finset V') → ℕ → Finset (Finset V')}
    (hFam : IsPolyadicPartitionFamily r a P₁ cell) {M T₁ v : ℕ}
    (ht₀ : 2 * T₁ ≤ a 1) (hn₀Ge : 1 ≤ Fintype.card V' / a 1)
    {δk η : ℝ} {r_reg : ℕ} (hδk : 0 ≤ δk)
    (hirreg : (#(irregularPolyadCliques P₁ cell a r δk r_reg H_light.edges) : ℝ) ≤
      δk * ((Fintype.card V').choose r : ℝ))
    (hδk_cap : δk ≤ η / (1000 * (8 : ℝ) ^ r * (r.factorial : ℝ) * (T₁ : ℝ) ^ r))
    (hT₁ : T₁ = Finset.hypergraphRamsey₂ r v M)
    (hM_gt : 4 * (r : ℝ) ^ 2 / η < (M : ℝ)) (hr : 2 ≤ r) (hrv : r ≤ v)
    (hη : 0 < η) (hη1 : η ≤ 1)
    {C₃' : ℝ} (hC₃' : C₃' ≤ (M : ℝ) * ((Fintype.card V' / a 1 : ℕ) : ℝ))
    (hdense : ∀ Z : Finset V', C₃' ≤ (#Z : ℝ) →
      η * (#Z : ℝ) ^ r ≤ (#(H_light.edges.filter fun e ↦ e ⊆ Z) : ℝ)) :
    ∃ (s₀ : ℕ) (P : Fin v → Finset V'),
      Fintype.card V' / a 1 ≤ s₀ ∧
      (∀ i, P i ∈ P₁.parts) ∧ Function.Injective P ∧
      Pairwise (fun i i' ↦ Disjoint (P i) (P i')) ∧ (∀ i, #(P i) = s₀) ∧
      (∀ I ∈ ((Finset.univ : Finset (Fin v)).image P).powersetCard r,
        (#(irregularPolyadCliques P₁ cell a r δk r_reg H_light.edges ∩ partCrossEdges I r) : ℝ) <
          (η / 32) * (s₀ : ℝ) ^ r) ∧
      (∀ I ∈ ((Finset.univ : Finset (Fin v)).image P).powersetCard r,
        (η / 2) * (s₀ : ℝ) ^ r ≤ (#(H_light.edges ∩ partCrossEdges I r) : ℝ)) := by
  classical
  let m := Fintype.card V'; let t := a 1; let n₀' := m / t
  have ht_parts : #P₁.parts = t := hFam.2.2.2.1
  have ht_pos : 0 < t := hFam.2.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  let S₀ := P₁.parts.filter fun A ↦ #A = n₀'; let S₁ := P₁.parts.filter fun A ↦ #A = n₀' + 1
  have hS_union : P₁.parts = S₀ ∪ S₁ := by
    ext A; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hA ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases hFam.2.2.1.card_parts_eq_average hA with h0 | h1
    · exact Or.inl ⟨hA, by simpa [m, t, ht_parts] using h0⟩
    · exact Or.inr ⟨hA, by simpa [m, t, ht_parts] using h1⟩
  have hS_le : t ≤ #S₀ + #S₁ := by rw [← ht_parts, hS_union]; exact Finset.card_union_le S₀ S₁
  obtain ⟨S_same, s₀, hS_sub, hS_card, hS_size, hs₀_ge⟩ :
      ∃ (S_same : Finset (Finset V')) (s₀ : ℕ), S_same ⊆ P₁.parts ∧ t ≤ 2 * #S_same ∧
        (∀ A ∈ S_same, #A = s₀) ∧ n₀' ≤ s₀ := by
    by_cases h0 : #S₁ ≤ #S₀
    · exact ⟨S₀, n₀', Finset.filter_subset _ _, by omega,
        fun A hA ↦ (Finset.mem_filter.mp hA).2, le_rfl⟩
    · exact ⟨S₁, n₀' + 1, Finset.filter_subset _ _, by omega,
        fun A hA ↦ (Finset.mem_filter.mp hA).2, Nat.le_succ n₀'⟩
  have hs₀_pos : 1 ≤ s₀ := hn₀Ge.trans hs₀_ge
  have hs₀_posR : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs₀_pos
  have hM_ge_2r : 2 * r ≤ M := by
    have h4 : 4 * (r : ℝ) ^ 2 ≤ 4 * (r : ℝ) ^ 2 / η :=
      le_div_self (by positivity) hη hη1
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact_mod_cast (show (2 * r : ℝ) ≤ (M : ℝ) by nlinarith)
  have hM_le_T₁ : M ≤ T₁ := hT₁ ▸ le_hypergraphRamsey₂ hrv
  have hT₁_le_S : T₁ ≤ #S_same := by omega
  have h2r_le_S : 2 * r ≤ #S_same := hM_ge_2r.trans (hM_le_T₁.trans hT₁_le_S)
  let irreg := irregularPolyadCliques P₁ cell a r δk r_reg H_light.edges
  let BAD_I := (S_same.powersetCard r).filter fun I ↦
    (η / 32) * (s₀ : ℝ) ^ r ≤ (#(irreg ∩ partCrossEdges I r) : ℝ)
  have hirreg_sum : (#BAD_I : ℝ) * ((η / 32) * (s₀ : ℝ) ^ r) ≤ (#irreg : ℝ) := by
    have hsum1 : (#BAD_I : ℝ) * ((η / 32) * (s₀ : ℝ) ^ r) ≤
        ∑ I ∈ BAD_I, (#(irreg ∩ partCrossEdges I r) : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun I hI ↦ (Finset.mem_filter.mp hI).2
    have hdisj_I : (BAD_I : Set (Finset (Finset V'))).PairwiseDisjoint
        fun I ↦ irreg ∩ partCrossEdges I r := fun I₁ h₁ I₂ h₂ hne ↦
      (partCrossEdges_disjoint
        ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₁).1).1.trans hS_sub)
        ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₂).1).1.trans hS_sub) hne r).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hcard_u : ∑ I ∈ BAD_I, #(irreg ∩ partCrossEdges I r) ≤ #irreg := by
      rw [← Finset.card_biUnion hdisj_I]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
    exact hsum1.trans (by exact_mod_cast hcard_u)
  have hm_le : (m : ℝ) ≤ 2 * (s₀ : ℝ) * (t : ℝ) := by
    have hm_nat : m ≤ (n₀' + 1) * t := by
      have hdiv := Nat.div_add_mod m t
      have hmod := Nat.mod_lt m ht_pos
      change t * n₀' + m % t = m at hdiv; nlinarith
    have hmR : (m : ℝ) ≤ ((n₀' : ℝ) + 1) * (t : ℝ) := by exact_mod_cast hm_nat
    have hn₀R : (n₀' : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀_ge
    have hs₀1 : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀_pos
    nlinarith
  have hm_choose_le : (r.factorial : ℝ) * (m.choose r : ℝ) ≤ (2 * (s₀ : ℝ) * (t : ℝ)) ^ r := by
    have h1 : (r.factorial : ℝ) * (m.choose r : ℝ) ≤ (m : ℝ) ^ r := by
      exact_mod_cast (show r.factorial * m.choose r ≤ m ^ r by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow m r)
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le r)
  have hBAD_bound :
      (#BAD_I : ℝ) ≤ (32 * (2 : ℝ) ^ r * (t : ℝ) ^ r / (η * (r.factorial : ℝ))) * δk := by
    have hrfact : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have hmul : (#BAD_I : ℝ) * ((η / 32) * (s₀ : ℝ) ^ r) ≤
        δk * ((2 * (s₀ : ℝ) * (t : ℝ)) ^ r / (r.factorial : ℝ)) := calc
      (#BAD_I : ℝ) * ((η / 32) * (s₀ : ℝ) ^ r) ≤ (#irreg : ℝ) := hirreg_sum
      _ ≤ δk * (m.choose r : ℝ) := hirreg
      _ ≤ δk * ((2 * (s₀ : ℝ) * (t : ℝ)) ^ r / (r.factorial : ℝ)) := by
          gcongr; exact (le_div_iff₀ hrfact).mpr (by rw [mul_comm]; exact hm_choose_le)
    rw [show (2 * (s₀ : ℝ) * (t : ℝ)) ^ r =
        (2 : ℝ) ^ r * (t : ℝ) ^ r * (s₀ : ℝ) ^ r by ring] at hmul
    have hs₀r_pos : (0 : ℝ) < (s₀ : ℝ) ^ r := pow_pos hs₀_posR r
    refine ((le_div_iff₀ (by positivity : (0 : ℝ) < (η / 32) * (s₀ : ℝ) ^ r)).mpr hmul).trans_eq ?_
    field_simp [hη.ne', hrfact.ne', hs₀r_pos.ne']
  have hU_exists : ∃ U ∈ S_same.powersetCard T₁,
      ∀ I ∈ U.powersetCard r, (#(irreg ∩ partCrossEdges I r) : ℝ) < (η / 32) * (s₀ : ℝ) ^ r := by
    by_contra! hfail
    have hsum_ge :
        (#S_same).choose T₁ ≤ ∑ U ∈ S_same.powersetCard T₁, #(BAD_I.filter fun I ↦ I ⊆ U) := by
      rw [← Finset.card_powersetCard, Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun U hU ↦ Finset.card_pos.mpr ?_
      obtain ⟨I, hIU, hIbad⟩ := hfail U hU
      exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_powersetCard.mp hIU).1.trans (Finset.mem_powersetCard.mp hU).1,
          (Finset.mem_powersetCard.mp hIU).2⟩, hIbad⟩, (Finset.mem_powersetCard.mp hIU).1⟩⟩
    have hswap : ∑ U ∈ S_same.powersetCard T₁, #(BAD_I.filter fun I ↦ I ⊆ U) =
        #BAD_I * (#S_same - r).choose (T₁ - r) := by
      have hfib : ∀ I ∈ BAD_I, #((S_same.powersetCard T₁).filter fun U ↦ I ⊆ U) =
          (#S_same - r).choose (T₁ - r) := fun I hI ↦ by
        rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1 with ⟨hIS, hIr⟩
        have hSdiff : #(S_same \ I) = #S_same - r := by
          rw [Finset.card_sdiff_of_subset hIS, hIr]
        rw [← hSdiff, ← Finset.card_powersetCard]
        refine Finset.card_bij (fun U _ ↦ U \ I) (fun U hU ↦ ?_) (fun U₁ h₁ U₂ h₂ hEq ↦ ?_)
          (fun W hW ↦ ?_)
        · rcases Finset.mem_filter.mp hU with ⟨hUS, hIU⟩
          rcases Finset.mem_powersetCard.mp hUS with ⟨hUS', hUT⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hUS' Subset.rfl, by
            rw [Finset.card_sdiff_of_subset hIU, hUT, hIr]⟩
        · rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2,
            ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2, hEq]
        · rcases Finset.mem_powersetCard.mp hW with ⟨hWS, hWT⟩
          have hdisj : Disjoint W I :=
            Finset.disjoint_left.mpr fun A hA ↦ (Finset.mem_sdiff.mp (hWS hA)).2
          refine ⟨W ∪ I, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.union_subset (hWS.trans Finset.sdiff_subset) hIS,
              by rw [Finset.card_union_of_disjoint hdisj, hWT, hIr]; omega⟩,
            Finset.subset_union_right⟩, ?_⟩
          ext A; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hA, hne⟩ ↦ hA.resolve_right hne,
            fun hA ↦ ⟨Or.inl hA, fun hAI ↦ Finset.disjoint_left.mp hdisj hA hAI⟩⟩
      rw [Finset.sum_congr rfl fun U _ ↦ Finset.card_filter _ _, Finset.sum_comm]
      calc ∑ I ∈ BAD_I, ∑ U ∈ S_same.powersetCard T₁, (if I ⊆ U then 1 else 0)
          = ∑ I ∈ BAD_I, #((S_same.powersetCard T₁).filter fun U ↦ I ⊆ U) :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
        _ = #BAD_I * (#S_same - r).choose (T₁ - r) := by
            rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    rw [hswap] at hsum_ge
    have hmul_ch := Nat.choose_mul (n := #S_same) (k := T₁) (s := r) (by omega)
    have hch_pos : (0 : ℝ) < ((#S_same).choose r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hS_ch_ge : ((t : ℝ) / 4) ^ r / (r.factorial : ℝ) ≤ ((#S_same).choose r : ℝ) := by
      have h2 : (t : ℝ) / 4 ≤ (#S_same : ℝ) / 2 := by
        have htS : (t : ℝ) ≤ 2 * (#S_same : ℝ) := by exact_mod_cast hS_card
        linarith
      exact (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) h2 r) (by positivity)).trans
        (choose_ge_pow_div_factorial (n := #S_same) (j := r) h2r_le_S)
    have hT₁_ch_le : (r.factorial : ℝ) * (T₁.choose r : ℝ) ≤ (T₁ : ℝ) ^ r := by
      exact_mod_cast (show r.factorial * T₁.choose r ≤ T₁ ^ r by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow T₁ r)
    have hrfact : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have hratio : ((#S_same - r).choose (T₁ - r) : ℝ) ≤
        ((4 : ℝ) ^ r * (T₁ : ℝ) ^ r / (t : ℝ) ^ r) * ((#S_same).choose T₁ : ℝ) := by
      have hmulR : ((#S_same).choose T₁ : ℝ) * (T₁.choose r : ℝ) =
          ((#S_same).choose r : ℝ) * ((#S_same - r).choose (T₁ - r) : ℝ) := by
        exact_mod_cast hmul_ch
      calc ((#S_same - r).choose (T₁ - r) : ℝ)
          = ((#S_same).choose T₁ : ℝ) * (T₁.choose r : ℝ) / ((#S_same).choose r : ℝ) := by
              rw [hmulR, mul_div_cancel_left₀ _ hch_pos.ne']
        _ ≤ ((#S_same).choose T₁ : ℝ) * ((T₁ : ℝ) ^ r / (r.factorial : ℝ)) /
              (((t : ℝ) / 4) ^ r / (r.factorial : ℝ)) := by
              gcongr
              exact (le_div_iff₀ hrfact).mpr (by linarith [hT₁_ch_le])
        _ = ((4 : ℝ) ^ r * (T₁ : ℝ) ^ r / (t : ℝ) ^ r) * ((#S_same).choose T₁ : ℝ) := by
              rw [div_pow]; field_simp [hrfact.ne', ht_posR.ne']
    have hST₁_pos : (0 : ℝ) < ((#S_same).choose T₁ : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hT₁_le_S)
    have hcontr : 1 * ((#S_same).choose T₁ : ℝ) ≤
        (32 * (8 : ℝ) ^ r * (T₁ : ℝ) ^ r / (η * (r.factorial : ℝ))) * δk *
          ((#S_same).choose T₁ : ℝ) := by
      calc 1 * ((#S_same).choose T₁ : ℝ) = ((#S_same).choose T₁ : ℝ) := one_mul _
        _ ≤ (#BAD_I : ℝ) * ((#S_same - r).choose (T₁ - r) : ℝ) := by exact_mod_cast hsum_ge
        _ ≤ ((32 * (2 : ℝ) ^ r * (t : ℝ) ^ r / (η * (r.factorial : ℝ))) * δk) *
              (((4 : ℝ) ^ r * (T₁ : ℝ) ^ r / (t : ℝ) ^ r) * ((#S_same).choose T₁ : ℝ)) := by
            refine mul_le_mul hBAD_bound hratio (Nat.cast_nonneg _) (by positivity)
        _ = _ := by
            have h8 : (2 : ℝ) ^ r * (4 : ℝ) ^ r = (8 : ℝ) ^ r := by rw [← mul_pow]; norm_num
            field_simp [ht_posR.ne', hη.ne', hrfact.ne']; rw [← h8]; ring
    have hcoef_le :
        (32 * (8 : ℝ) ^ r * (T₁ : ℝ) ^ r / (η * (r.factorial : ℝ))) * δk ≤ 32 / 1000 := by
      have hT₁_posR : (0 : ℝ) < (T₁ : ℝ) := by exact_mod_cast (by omega : 0 < M).trans_le hM_le_T₁
      have hfact_sq : (1 : ℝ) ≤ (r.factorial : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        nlinarith
      calc (32 * (8 : ℝ) ^ r * (T₁ : ℝ) ^ r / (η * (r.factorial : ℝ))) * δk
          ≤ (32 * (8 : ℝ) ^ r * (T₁ : ℝ) ^ r / (η * (r.factorial : ℝ))) *
              (η / (1000 * (8 : ℝ) ^ r * (r.factorial : ℝ) * (T₁ : ℝ) ^ r)) := by
              gcongr
        _ = 32 / (1000 * (r.factorial : ℝ) ^ 2) := by
              field_simp [hη.ne', hrfact.ne', hT₁_posR.ne']
        _ ≤ 32 / 1000 := by
              gcongr; linarith
    linarith [le_of_mul_le_mul_right hcontr hST₁_pos]
  obtain ⟨U, hU_mem, hU_irreg⟩ := hU_exists
  rcases Finset.mem_powersetCard.mp hU_mem with ⟨hUS, hUT₁⟩
  let eU : Fin T₁ ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUT₁])).symm
  let col : {e : Finset (Fin T₁) // e.card = r} → Fin 2 := fun e ↦
    if (η / 2) * (s₀ : ℝ) ^ r ≤
        (#(H_light.edges ∩ partCrossEdges (e.val.image fun i ↦ (eU i).val) r) : ℝ) then 0 else 1
  rcases Finset.isHypergraphRamsey₂_iff.mp
      (hT₁ ▸ Finset.isHypergraphRamsey₂_hypergraphRamsey₂ r v M) col with
    ⟨V₀, hV₀c, hV₀mono⟩ | ⟨W₀, hW₀c, hW₀mono⟩
  · let eV₀ : Fin v ≃ V₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hV₀c])).symm
    let P : Fin v → Finset V' := fun i ↦ (eU (eV₀ i).val).val
    have hP_inj : Function.Injective P := fun i₁ i₂ hEq ↦
      eV₀.injective (Subtype.ext (eU.injective (Subtype.ext hEq)))
    have hP_parts : ∀ i, P i ∈ P₁.parts := fun i ↦ hS_sub (hUS (eU (eV₀ i).val).property)
    have hP_U : ∀ i, P i ∈ U := fun i ↦ (eU (eV₀ i).val).property
    refine ⟨s₀, P, hs₀_ge, hP_parts, hP_inj,
      fun i₁ i₂ hne ↦ P₁.disjoint (hP_parts i₁) (hP_parts i₂) (fun h ↦ hne (hP_inj h)),
      fun i ↦ hS_size (P i) (hUS (hP_U i)),
      fun I hI ↦ hU_irreg I (Finset.powersetCard_mono
        (Finset.image_subset_iff.mpr fun i _ ↦ hP_U i) hI), ?_⟩
    intro I hI; rcases Finset.mem_powersetCard.mp hI with ⟨hIP, hIr⟩
    let E₀ := V₀.filter fun x ↦ (eU x).val ∈ I
    have hE₀_img : E₀.image (fun x ↦ (eU x).val) = I := by
      ext A; simp only [E₀, Finset.mem_image, Finset.mem_filter]
      refine ⟨?_, fun hAI ↦ ?_⟩
      · rintro ⟨_, ⟨_, hA⟩, rfl⟩; exact hA
      · rcases Finset.mem_image.mp (hIP hAI) with ⟨i, _, hi⟩
        have hi' : (eU (eV₀ i).val).val = A := hi
        exact ⟨(eV₀ i).val, ⟨(eV₀ i).property, hi' ▸ hAI⟩, hi'⟩
    have hE₀_card : #E₀ = r := by
      rw [← Finset.card_image_of_injOn (fun x₁ _ x₂ _ h ↦ eU.injective (Subtype.ext h)),
        hE₀_img, hIr]
    have hc0 := hV₀mono
    rw [Finset.isUniformMono_iff] at hc0
    have hc0' := hc0 E₀ hE₀_card (Finset.filter_subset _ V₀)
    dsimp only [col] at hc0'; rw [hE₀_img] at hc0'
    by_contra! hlt; simp only [hlt.not_ge, ↓reduceIte] at hc0'; exact absurd hc0' (by decide)
  · exfalso
    let W := W₀.image fun i ↦ (eU i).val
    have hW_inj : Function.Injective (fun i ↦ (eU i).val) :=
      fun i₁ i₂ h ↦ eU.injective (Subtype.ext h)
    have hW_card : #W = M := by rw [Finset.card_image_of_injective _ hW_inj, hW₀c]
    have hW_U : W ⊆ U := Finset.image_subset_iff.mpr fun i _ ↦ (eU i).property
    have hW_disj : (W : Set (Finset V')).PairwiseDisjoint id := fun A hA B hB hne ↦
      P₁.disjoint (hS_sub (hUS (hW_U hA))) (hS_sub (hUS (hW_U hB))) hne
    let Z : Finset V' := W.biUnion id
    have hZ_card : #Z = M * s₀ := by
      rw [Finset.card_biUnion hW_disj]; simp only [id_eq]
      rw [Finset.sum_congr rfl fun A hA ↦ hS_size A (hUS (hW_U hA)),
        Finset.sum_const, hW_card, smul_eq_mul]
    have hZ_dense : η * (#Z : ℝ) ^ r ≤ (#(H_light.edges.filter fun e ↦ e ⊆ Z) : ℝ) := hdense Z <| by
      rw [hZ_card, Nat.cast_mul]
      exact hC₃'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs₀_ge) (Nat.cast_nonneg _))
    let crossZ := (W.powersetCard r).biUnion fun I ↦ partCrossEdges I r
    let nonCrossZ := Z.powersetCard r \ crossZ
    have hsub_tot : (H_light.edges.filter fun e ↦ e ⊆ Z) ⊆
        (W.powersetCard r).biUnion (fun I ↦ H_light.edges ∩ partCrossEdges I r) ∪ nonCrossZ := by
      intro e he; rcases Finset.mem_filter.mp he with ⟨heH, heZ⟩
      have heP : e ∈ Z.powersetCard r := Finset.mem_powersetCard.mpr ⟨heZ, H_light.edge_card e heH⟩
      by_cases hcr : e ∈ crossZ
      · rcases Finset.mem_biUnion.mp hcr with ⟨I, hIW, heI⟩
        exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨I, hIW, Finset.mem_inter.mpr ⟨heH, heI⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨heP, hcr⟩)
    have hnonCross_sub : nonCrossZ ⊆
        (W.biUnion fun A ↦
          (A.offDiag ×ˢ Z.powersetCard (r - 2)).image fun p ↦ {p.1.1, p.1.2} ∪ p.2) := by
      intro e he; rcases Finset.mem_sdiff.mp he with ⟨heP, henotC⟩
      rcases Finset.mem_powersetCard.mp heP with ⟨heZ, her⟩
      have hex_A : ∃ A ∈ W, 1 < #(e ∩ A) := by
        by_contra! hall; apply henotC
        let I := W.filter fun A ↦ (e ∩ A).Nonempty
        have h1 : ∀ A ∈ I, #(e ∩ A) = 1 := fun A hA ↦ le_antisymm
          (hall A (Finset.mem_filter.mp hA).1) (Finset.card_pos.mpr (Finset.mem_filter.mp hA).2)
        have hbi : I.biUnion (fun A ↦ e ∩ A) = e := by
          ext v; simp only [I, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
          refine ⟨fun ⟨_, _, hv, _⟩ ↦ hv, fun hv ↦ ?_⟩
          rcases Finset.mem_biUnion.mp (heZ hv) with ⟨A, hAW, hvA⟩
          exact ⟨A, ⟨hAW, ⟨v, Finset.mem_inter.mpr ⟨hv, hvA⟩⟩⟩, hv, hvA⟩
        have hcardI : #I = r := by
          have hdj : (I : Set (Finset V')).PairwiseDisjoint fun A ↦ e ∩ A := fun A hA B hB hne ↦
            (hW_disj (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne).mono
              Finset.inter_subset_right Finset.inter_subset_right
          have hs := Finset.card_biUnion hdj
          rw [hbi, her, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at hs
          exact hs.symm
        have heI : e ⊆ I.biUnion id := fun v hv ↦ by
          rcases Finset.mem_biUnion.mp (heZ hv) with ⟨A, hAW, hvA⟩
          exact Finset.mem_biUnion.mpr
            ⟨A, Finset.mem_filter.mpr ⟨hAW, ⟨v, Finset.mem_inter.mpr ⟨hv, hvA⟩⟩⟩, hvA⟩
        exact Finset.mem_biUnion.mpr
          ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ W, hcardI⟩,
          mem_partCrossEdges.mpr ⟨Finset.mem_powersetCard.mpr ⟨heI, her⟩, h1⟩⟩
      obtain ⟨A, hAW, hgt⟩ := hex_A; obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
      have huv_sub : ({u, v} : Finset V') ⊆ e := Finset.insert_subset
        (Finset.mem_inter.mp hu).1 (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1)
      exact Finset.mem_biUnion.mpr ⟨A, hAW, Finset.mem_image.mpr ⟨((u, v), e \ {u, v}),
        Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp hu).2,
          (Finset.mem_inter.mp hv).2, huv⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans heZ,
            by rw [Finset.card_sdiff_of_subset huv_sub, her, Finset.card_pair huv]⟩⟩,
        Finset.union_sdiff_of_subset huv_sub⟩⟩
    have hnonCross_le : (#nonCrossZ : ℝ) ≤ (M : ℝ) ^ (r - 1) * (s₀ : ℝ) ^ r := by
      have hnat : #nonCrossZ ≤ M * (s₀ * (s₀ - 1)) * (M * s₀) ^ (r - 2) := by
        refine (Finset.card_le_card hnonCross_sub).trans (Finset.card_biUnion_le.trans ?_)
        calc ∑ A ∈ W, #((A.offDiag ×ˢ Z.powersetCard (r - 2)).image fun p ↦ {p.1.1, p.1.2} ∪ p.2)
            ≤ ∑ A ∈ W, (#A * (#A - 1)) * (#Z).choose (r - 2) := Finset.sum_le_sum fun A _ ↦
                Finset.card_image_le.trans (by
                  rw [Finset.card_product, Finset.offDiag_card, Finset.card_powersetCard,
                    Nat.mul_sub_left_distrib, mul_one])
          _ ≤ ∑ _A ∈ W, (s₀ * (s₀ - 1)) * (M * s₀) ^ (r - 2) := Finset.sum_le_sum fun A hA ↦ by
                rw [hS_size A (hUS (hW_U hA)), hZ_card]
                exact Nat.mul_le_mul_left _ (nat_choose_le_pow _ _)
          _ = M * (s₀ * (s₀ - 1)) * (M * s₀) ^ (r - 2) := by
                rw [Finset.sum_const, hW_card, smul_eq_mul]; ring
      calc (#nonCrossZ : ℝ) ≤ (M : ℝ) * ((s₀ : ℝ) * (s₀ : ℝ)) * ((M : ℝ) * (s₀ : ℝ)) ^ (r - 2) := by
            have hnatR : (#nonCrossZ : ℝ) ≤ (M : ℝ) * ((s₀ : ℝ) * ((s₀ - 1 : ℕ) : ℝ)) *
                ((M : ℝ) * (s₀ : ℝ)) ^ (r - 2) := by exact_mod_cast hnat
            refine hnatR.trans ?_; gcongr; exact_mod_cast Nat.sub_le s₀ 1
        _ = (M : ℝ) ^ (r - 1) * (s₀ : ℝ) ^ r := by
            rw [mul_pow, show (M : ℝ) * ((s₀ : ℝ) * (s₀ : ℝ)) * ((M : ℝ) ^ (r - 2) *
                (s₀ : ℝ) ^ (r - 2)) = ((M : ℝ) * (M : ℝ) ^ (r - 2)) *
                ((s₀ : ℝ) ^ 2 * (s₀ : ℝ) ^ (r - 2)) by ring,
              ← pow_succ', ← pow_add, show (r - 2) + 1 = r - 1 by omega,
              show 2 + (r - 2) = r by omega]
    have hcross_lt : (∑ I ∈ W.powersetCard r, (#(H_light.edges ∩ partCrossEdges I r) : ℝ)) <
        (η / 4) * (M : ℝ) ^ r * (s₀ : ℝ) ^ r := by
      have hterm : ∀ I ∈ W.powersetCard r, (#(H_light.edges ∩ partCrossEdges I r) : ℝ) <
          (η / 2) * (s₀ : ℝ) ^ r := fun I hI ↦ by
        rcases Finset.mem_powersetCard.mp hI with ⟨hIW, hIr⟩
        let E₀ := W₀.filter fun i ↦ (eU i).val ∈ I
        have hE₀_img : E₀.image (fun i ↦ (eU i).val) = I :=
          filter_image_eq_of_subset_image (fun i ↦ (eU i).val) W₀ hIW
        have hE₀_c : #E₀ = r := by
          rw [← Finset.card_image_of_injOn (fun x _ y _ h ↦ hW_inj h), hE₀_img, hIr]
        have hc1 := hW₀mono
        rw [Finset.isUniformMono_iff] at hc1
        have hc1' := hc1 E₀ hE₀_c (Finset.filter_subset _ W₀)
        dsimp only [col] at hc1'; rw [hE₀_img] at hc1'
        by_contra! hge; simp only [hge, ↓reduceIte] at hc1'; exact absurd hc1' (by decide)
      have hne_W : (W.powersetCard r).Nonempty := by
        rw [← Finset.card_pos, Finset.card_powersetCard, hW_card]; exact Nat.choose_pos (by omega)
      have hM_ch : (M.choose r : ℝ) ≤ (M : ℝ) ^ r / 2 := by
        have h1 : 2 * M.choose r ≤ r.factorial * M.choose r := Nat.mul_le_mul_right _ (by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
          clear * -; induction k with
          | zero => simp
          | succ k ih => rw [Nat.add_succ, Nat.factorial_succ]; nlinarith)
        have h2 : r.factorial * M.choose r ≤ M ^ r := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow M r
        have h2r : (2 : ℝ) * (M.choose r : ℝ) ≤ (M : ℝ) ^ r := by exact_mod_cast h1.trans h2
        linarith
      calc (∑ I ∈ W.powersetCard r, (#(H_light.edges ∩ partCrossEdges I r) : ℝ))
          < ∑ _I ∈ W.powersetCard r, ((η / 2) * (s₀ : ℝ) ^ r) :=
            Finset.sum_lt_sum_of_nonempty hne_W hterm
        _ = (M.choose r : ℝ) * ((η / 2) * (s₀ : ℝ) ^ r) := by
            rw [Finset.sum_const, Finset.card_powersetCard, hW_card, nsmul_eq_mul]
        _ ≤ ((M : ℝ) ^ r / 2) * ((η / 2) * (s₀ : ℝ) ^ r) := by gcongr
        _ = (η / 4) * (M : ℝ) ^ r * (s₀ : ℝ) ^ r := by ring
    have hnonCross_lt :
        (M : ℝ) ^ (r - 1) * (s₀ : ℝ) ^ r < (η / 4) * (M : ℝ) ^ r * (s₀ : ℝ) ^ r := by
      have h4M : 4 / η < (M : ℝ) := by
        have hr2 : 1 ≤ (r : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ r ^ 2)
        linarith [show 4 / η ≤ 4 * (r : ℝ) ^ 2 / η from
          div_le_div_of_nonneg_right (by linarith) hη.le]
      have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM_gt
      have hmul := mul_lt_mul_of_pos_left h4M (by positivity : (0 : ℝ) < η / 4)
      rw [show (η / 4) * (4 / η) = 1 by field_simp [hη.ne']] at hmul
      have h1 : (M : ℝ) ^ (r - 1) < (η / 4) * (M : ℝ) ^ r := calc
        (M : ℝ) ^ (r - 1) = 1 * (M : ℝ) ^ (r - 1) := (one_mul _).symm
        _ < ((η / 4) * (M : ℝ)) * (M : ℝ) ^ (r - 1) :=
            mul_lt_mul_of_pos_right hmul (pow_pos hM_pos _)
        _ = (η / 4) * (M : ℝ) ^ r := by
            rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      exact mul_lt_mul_of_pos_right h1 (pow_pos hs₀_posR r)
    have htot_le : (#(H_light.edges.filter fun e ↦ e ⊆ Z) : ℝ) ≤
        (∑ I ∈ W.powersetCard r, (#(H_light.edges ∩ partCrossEdges I r) : ℝ)) +
          (#nonCrossZ : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_tot).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _))
    rw [hZ_card, Nat.cast_mul, mul_pow] at hZ_dense; linarith

private lemma partsOfEdge_eq_of_mem_supported_biUnion {V' : Type*} [Fintype V'] [DecidableEq V']
    {P₁ : Finpartition (Finset.univ : Finset V')} {m : ℕ} (hm : 2 ≤ m)
    {I : Finset (Finset V')} (hI_sub : I ⊆ P₁.parts) (hI_card : #I = m)
    {C : Finset (Finset V') → Finset (Finset V')}
    (hC_sub : ∀ T ∈ I.powersetCard (m - 1), C T ⊆ partCrossEdges T (m - 1))
    {f : Finset V'}
    (hf : f ∈ polyadSupportedCliques P₁ m ((I.powersetCard (m - 1)).biUnion C)) :
    f ∈ partCrossEdges I m := by
  have hfcard : #f = m := (Finset.mem_powersetCard.mp
    (mem_supportedCliques.mp (mem_polyadSupportedCliques.mp hf).1).1).2
  have hfsub : f ⊆ I.biUnion id := fun v hv ↦ by
    obtain ⟨w, hw⟩ : (f.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv, hfcard]; omega
    have hg : f.erase w ∈ f.powersetCard (m - 1) := Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem (Finset.mem_erase.mp hw).2, hfcard]⟩
    rcases Finset.mem_biUnion.mp
        ((mem_supportedCliques.mp (mem_polyadSupportedCliques.mp hf).1).2 hg) with ⟨T, hT, hCT⟩
    rcases Finset.mem_biUnion.mp
        ((Finset.mem_powersetCard.mp (mem_partCrossEdges.mp (hC_sub T hT hCT)).1).1
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1.symm, hv⟩)) with ⟨A, hAT, hvA⟩
    exact Finset.mem_biUnion.mpr ⟨A, (Finset.mem_powersetCard.mp hT).1 hAT, hvA⟩
  have hpe := mem_partCrossEdges_partsOfEdge (mem_polyadSupportedCliques.mp hf).2
  have hsub0 : partsOfEdge P₁ f ⊆ I := fun A hA ↦ by
    rcases mem_partsOfEdge.mp hA with ⟨hAP, ⟨v, hv⟩⟩
    rcases Finset.mem_biUnion.mp (hfsub (Finset.mem_inter.mp hv).1) with ⟨B, hBI, hvB⟩
    rwa [P₁.eq_of_mem_parts hAP (hI_sub hBI) (Finset.mem_inter.mp hv).2 hvB]
  have hpeq : partsOfEdge P₁ f = I := Finset.eq_of_subset_of_card_le hsub0
    (by rw [(Finset.mem_powersetCard.mp hpe.1).2, hI_card])
  have hpce := hpe.2
  rw [hpeq] at hpce
  exact hpce

/-- Assemble a `v`-partite `r`-complex `J` on `P` from self-regular `(r - 1)`-polyads over a
linear `r`-uniform pattern `F`, transfer polyadic regularity to `J`, and apply the dense hypergraph
counting lemma `hcount` to obtain a lower bound on canonical partite copies of `F` in `H_light`. -/
theorem extract_polyad_and_count {V' : Type*} [Fintype V'] [DecidableEq V']
    {r v : ℕ} (hr : 2 ≤ r) (F : UniformHypergraph r (Fin v))
    (hF_lin : ∀ e₁ ∈ F.edges, ∀ e₂ ∈ F.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1)
    (H_light : UniformHypergraph r V') {a : ℕ → ℕ}
    {P₁ : Finpartition (Finset.univ : Finset V')}
    {cell : ℕ → Finset (Finset V') → ℕ → Finset (Finset V')}
    (hFam : IsPolyadicPartitionFamily r a P₁ cell) {δF_v δk : ℝ} {r_reg : ℕ}
    (hreg_low : ∀ j ∈ Finset.Icc 2 (r - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
      IsPolyadRegular P₁ j δF_v (1 / (a j : ℝ)) 1 (cell j Phat c) Phat)
    {s₀ : ℕ} (P : Fin v → Finset V') (hP_parts : ∀ i, P i ∈ P₁.parts)
    (hP_inj : Function.Injective P) (hP_disj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    (hP_card : ∀ i, #(P i) = s₀) {η : ℝ} (hη : 0 < η)
    (hI_irreg : ∀ I ∈ ((Finset.univ : Finset (Fin v)).image P).powersetCard r,
      (#(irregularPolyadCliques P₁ cell a r δk r_reg H_light.edges ∩ partCrossEdges I r) : ℝ) <
        (η / 32) * (s₀ : ℝ) ^ r)
    (hI_dense : ∀ I ∈ ((Finset.univ : Finset (Fin v)).image P).powersetCard r,
      (η / 2) * (s₀ : ℝ) ^ r ≤ (#(H_light.edges ∩ partCrossEdges I r) : ℝ))
    {δkCnt δCnt : ℝ} {rCnt n₀Cnt : ℕ} (hδk_le : δk ≤ δkCnt) (hδF_le : δF_v ≤ δCnt)
    (hr_reg_eq : r_reg = rCnt) (hn₀Le : n₀Cnt ≤ s₀)
    (hcount : ∀ (J : HypergraphComplex r V') (dke : Finset (Fin v) → ℝ),
      n₀Cnt ≤ s₀ → (∀ i, #(P i) = s₀) → J.IsPartiteComplex P →
      (∀ j (hj : j ∈ Finset.Icc 2 (r - 1)) (S : Finset (Fin v)) (hSj : #S = j),
        (∃ e ∈ F.edges, S ⊆ e) →
        J.IsPartitePolyadicRegular P S
          (hSj.le.trans ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le r 1)))
          δCnt (1 / (a j : ℝ)) 1) →
      (∀ e (he : e ∈ F.edges), η / 8 ≤ dke e ∧ dke e ≤ 1 ∧
        J.IsPartitePolyadicRegular P e (F.edge_card e he).le δkCnt (dke e) rCnt) →
      |(#(J.canonicalPartiteCopies P F) : ℝ) -
          HypergraphComplex.expectedPartiteCopies F s₀ (fun j ↦ 1 / (a j : ℝ)) dke| ≤
        (1 / 2) * HypergraphComplex.expectedPartiteCopies F s₀ (fun j ↦ 1 / (a j : ℝ)) dke) :
    ∃ J : HypergraphComplex r V',
      (∀ e ∈ J.faces r le_rfl, e ∈ H_light.edges) ∧
      (1 / 2 : ℝ) * ((s₀ : ℝ) ^ v *
        (∏ j ∈ Finset.Icc 2 (r - 1), (1 / (a j : ℝ)) ^
          #(((Finset.univ : Finset (Fin v)).powersetCard j).filter fun S ↦ ∃ e ∈ F.edges, S ⊆ e)) *
        (η / 8) ^ #F.edges) ≤ (#(J.canonicalPartiteCopies P F) : ℝ) := by
  classical
  have hstruct := isPolyadicPartitionFamily_structure hFam r hr le_rfl
  have hex_poly : ∀ e ∈ F.edges, ∃ Phat ∈ polyads P₁ cell a (r - 1),
      polyadSupportedCliques P₁ r Phat ⊆ partCrossEdges (e.image P) r ∧
      (polyadSupportedCliques P₁ r Phat).Nonempty ∧
      IsPolyadSelfRegular P₁ r δk r_reg H_light.edges Phat ∧
      η / 8 ≤ (#(H_light.edges ∩ polyadSupportedCliques P₁ r Phat) : ℝ) /
        (#(polyadSupportedCliques P₁ r Phat) : ℝ) := by
    intro e he; let Ie := e.image P
    have hIe_sub : Ie ⊆ P₁.parts := Finset.image_subset_iff.mpr fun i _ ↦ hP_parts i
    have hIe_card : #Ie = r := by rw [Finset.card_image_of_injective e hP_inj, F.edge_card e he]
    have hIe_mem : Ie ∈ ((Finset.univ : Finset (Fin v)).image P).powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image (Finset.subset_univ e), hIe_card⟩
    let Poly := (polyads P₁ cell a (r - 1)).filter fun Phat ↦
      polyadSupportedCliques P₁ r Phat ⊆ partCrossEdges Ie r ∧
        (polyadSupportedCliques P₁ r Phat).Nonempty
    have hpart_cov : partCrossEdges Ie r = Poly.biUnion (polyadSupportedCliques P₁ r) := by
      ext M; simp only [Poly, Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun hM ↦ ?_, fun ⟨_, ⟨_, hsub, _⟩, hM⟩ ↦ hsub hM⟩
      have hM_cross : M ∈ crossEdges P₁ r := partCrossEdges_subset_crossEdges hIe_sub r hM
      rw [← hstruct.1.2] at hM_cross
      rcases Finset.mem_biUnion.mp hM_cross with ⟨Phat, hPhat, hMK⟩
      obtain ⟨J, hJ, hsubJ⟩ := polyadSupportedCliques_subset_partCrossEdges hr hPhat
      have hJI : J = Ie :=
        (partsOfEdge_eq_of_mem_partCrossEdges
          (Finset.mem_powersetCard.mp hJ).1 (hsubJ hMK)).symm.trans
          (partsOfEdge_eq_of_mem_partCrossEdges hIe_sub hM)
      exact ⟨Phat, ⟨hPhat, hJI ▸ hsubJ, ⟨M, hMK⟩⟩, hMK⟩
    by_contra! hall
    have hsum_le : (#(H_light.edges ∩ partCrossEdges Ie r) : ℝ) ≤
        (η / 8) * (#(partCrossEdges Ie r) : ℝ) +
          (#(irregularPolyadCliques P₁ cell a r δk r_reg H_light.edges ∩
            partCrossEdges Ie r) : ℝ) := by
      have hsplit : H_light.edges ∩ partCrossEdges Ie r =
          Poly.biUnion fun Phat ↦ H_light.edges ∩ polyadSupportedCliques P₁ r Phat := by
        rw [hpart_cov]; ext M; simp only [Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨hM, Phat, hP, hMK⟩ ↦ ⟨Phat, hP, hM, hMK⟩,
          fun ⟨Phat, hP, hM, hMK⟩ ↦ ⟨hM, Phat, hP, hMK⟩⟩
      have hcard_part :
          ∑ Phat ∈ Poly, #(polyadSupportedCliques P₁ r Phat) = #(partCrossEdges Ie r) := by
        rw [hpart_cov, Finset.card_biUnion fun P₁h h₁ P₂h h₂ hne ↦
          hstruct.1.1 P₁h (Finset.mem_filter.mp h₁).1 P₂h (Finset.mem_filter.mp h₂).1 hne]
      have hterm : ∀ Phat ∈ Poly, (#(H_light.edges ∩ polyadSupportedCliques P₁ r Phat) : ℝ) ≤
          (η / 8) * (#(polyadSupportedCliques P₁ r Phat) : ℝ) +
            if IsPolyadSelfRegular P₁ r δk r_reg H_light.edges Phat then 0
            else (#(polyadSupportedCliques P₁ r Phat) : ℝ) := fun Phat hPhat ↦ by
        rcases Finset.mem_filter.mp hPhat with ⟨hPm, hsub, hne⟩
        by_cases hreg : IsPolyadSelfRegular P₁ r δk r_reg H_light.edges Phat
        · simp only [hreg, ↓reduceIte, add_zero]
          have hpos : (0 : ℝ) < (#(polyadSupportedCliques P₁ r Phat) : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
          exact (div_lt_iff₀ hpos).mp (hall Phat hPm hsub hne hreg) |>.le
        · simp only [hreg, ↓reduceIte]
          have hle : (#(H_light.edges ∩ polyadSupportedCliques P₁ r Phat) : ℝ) ≤
              (#(polyadSupportedCliques P₁ r Phat) : ℝ) := by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
          have hnn : 0 ≤ (η / 8) * (#(polyadSupportedCliques P₁ r Phat) : ℝ) :=
            mul_nonneg (by positivity) (Nat.cast_nonneg _)
          linarith
      have hirreg_poly :
          ∑ Phat ∈ Poly.filter (fun Phat ↦ ¬ IsPolyadSelfRegular P₁ r δk r_reg H_light.edges Phat),
          #(polyadSupportedCliques P₁ r Phat) ≤
          #(irregularPolyadCliques P₁ cell a r δk r_reg H_light.edges ∩ partCrossEdges Ie r) := by
        rw [← Finset.card_biUnion fun P₁h h₁ P₂h h₂ hne ↦
          hstruct.1.1 P₁h (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
            P₂h (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1 hne]
        refine Finset.card_le_card (Finset.biUnion_subset.mpr fun Phat hPhat M hMK ↦ ?_)
        rcases Finset.mem_filter.mp hPhat with ⟨hPm, hnr⟩
        rcases Finset.mem_filter.mp hPm with ⟨hPm', hsub, _⟩
        exact Finset.mem_inter.mpr ⟨mem_irregularPolyadCliques.mpr ⟨Phat, hPm', hnr, hMK⟩, hsub hMK⟩
      have hite_eq : ∑ Phat ∈ Poly,
            (if IsPolyadSelfRegular P₁ r δk r_reg H_light.edges Phat then (0 : ℝ)
              else (#(polyadSupportedCliques P₁ r Phat) : ℝ)) =
          ∑ Phat ∈ Poly.filter (fun Phat ↦ ¬ IsPolyadSelfRegular P₁ r δk r_reg H_light.edges Phat),
            (#(polyadSupportedCliques P₁ r Phat) : ℝ) := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun Phat _ ↦ ?_
        by_cases h : IsPolyadSelfRegular P₁ r δk r_reg H_light.edges Phat <;>
          simp only [h, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      calc (#(H_light.edges ∩ partCrossEdges Ie r) : ℝ)
          ≤ ∑ Phat ∈ Poly, (#(H_light.edges ∩ polyadSupportedCliques P₁ r Phat) : ℝ) := by
              rw [hsplit]; exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ Phat ∈ Poly, ((η / 8) * (#(polyadSupportedCliques P₁ r Phat) : ℝ) +
              if IsPolyadSelfRegular P₁ r δk r_reg H_light.edges Phat then 0
              else (#(polyadSupportedCliques P₁ r Phat) : ℝ)) := Finset.sum_le_sum hterm
        _ = (η / 8) * (#(partCrossEdges Ie r) : ℝ) +
              (∑ Phat ∈ Poly.filter
                (fun Phat ↦ ¬ IsPolyadSelfRegular P₁ r δk r_reg H_light.edges Phat),
                (#(polyadSupportedCliques P₁ r Phat) : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hcard_part, hite_eq]
        _ ≤ (η / 8) * (#(partCrossEdges Ie r) : ℝ) +
              (#(irregularPolyadCliques P₁ cell a r δk r_reg H_light.edges ∩
                partCrossEdges Ie r) : ℝ) := by
            gcongr; simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hirreg_poly
    have hcard_pce : (#(partCrossEdges Ie r) : ℝ) = (s₀ : ℝ) ^ r := by
      rw [card_partCrossEdges hIe_sub hIe_card]
      have hprod : ∏ A ∈ Ie, #A = ∏ _A ∈ Ie, s₀ := Finset.prod_congr rfl fun A hA ↦ by
        rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩; exact hP_card i
      rw [hprod, Finset.prod_const, hIe_card, Nat.cast_pow]
    rw [hcard_pce] at hsum_le; linarith [hI_dense Ie hIe_mem, hI_irreg Ie hIe_mem]
  let PhatFn : Finset (Fin v) → Finset (Finset V') := fun e ↦
    if he : e ∈ F.edges then (hex_poly e he).choose else ∅
  have hPhat_spec : ∀ e (he : e ∈ F.edges), PhatFn e ∈ polyads P₁ cell a (r - 1) ∧
      polyadSupportedCliques P₁ r (PhatFn e) ⊆ partCrossEdges (e.image P) r ∧
      (polyadSupportedCliques P₁ r (PhatFn e)).Nonempty ∧
      IsPolyadSelfRegular P₁ r δk r_reg H_light.edges (PhatFn e) ∧
      η / 8 ≤ (#(H_light.edges ∩ polyadSupportedCliques P₁ r (PhatFn e)) : ℝ) /
        (#(polyadSupportedCliques P₁ r (PhatFn e)) : ℝ) := fun e he ↦ by
    simpa only [PhatFn, he, ↓reduceDIte] using (hex_poly e he).choose_spec
  have hex_comp : ∀ e (he : e ∈ F.edges),
      ∃ C : Finset (Finset V') → Finset (Finset V'),
        (∀ S ⊆ e.image P, 2 ≤ #S → #S ≤ r - 1 →
          let PhatS : Finset (Finset V') :=
            if #S = 2 then (S.biUnion id).powersetCard 1 else (S.powersetCard (#S - 1)).biUnion C
          PhatS ∈ polyads P₁ cell a (#S - 1) ∧ (∃ c < a #S, C S = cell #S PhatS c) ∧
            C S ⊆ partCrossEdges S #S) ∧
        PhatFn e = (if r = 2 then ((e.image P).biUnion id).powersetCard 1
          else ((e.image P).powersetCard (r - 1)).biUnion C) ∧
        (∀ S ⊆ e.image P, 2 ≤ #S → #S ≤ r →
          let PhatS : Finset (Finset V') :=
            if #S = 2 then (S.biUnion id).powersetCard 1 else (S.powersetCard (#S - 1)).biUnion C
          ∀ f ∈ partCrossEdges S #S, f ∈ polyadSupportedCliques P₁ #S PhatS ↔
            ∀ T ⊆ S, 2 ≤ #T → #T ≤ #S - 1 → f ∩ T.biUnion id ∈ C T) := by
    intro e he; obtain ⟨hPm, hsub, hne, _, _⟩ := hPhat_spec e he
    obtain ⟨I', hI', C, hC_cell, hPhat_eq, hmem_iff⟩ :=
      exists_complex_of_nonempty_polyadSupportedCliques hFam hr le_rfl hPm hne
    obtain ⟨f₀, hf₀⟩ := hne
    have hI'eq : I' = e.image P := by
      have hf₀_I : f₀ ∈ partCrossEdges (e.image P) r := hsub hf₀
      have hI_sub : e.image P ⊆ P₁.parts := Finset.image_subset_iff.mpr fun i _ ↦ hP_parts i
      have hI'_sub : I' ⊆ P₁.parts := (Finset.mem_powersetCard.mp hI').1
      have hI'_card : #I' = r := (Finset.mem_powersetCard.mp hI').2
      have hf₀_pce : f₀ ∈ partCrossEdges I' r := by
        by_cases hr2 : r = 2
        · subst hr2
          simpa only [hPhat_eq, ite_true, polyadSupportedCliques_two_eq_partCrossEdges hI']
            using hf₀
        · simp only [hPhat_eq, hr2, ↓reduceIte] at hf₀
          refine partsOfEdge_eq_of_mem_supported_biUnion hr hI'_sub hI'_card (fun T hT ↦ ?_) hf₀
          have hTsub := (hC_cell T (Finset.mem_powersetCard.mp hT).1
            (by rw [(Finset.mem_powersetCard.mp hT).2]; omega)
            (le_of_eq (Finset.mem_powersetCard.mp hT).2)).2.2
          rwa [(Finset.mem_powersetCard.mp hT).2] at hTsub
      exact (partsOfEdge_eq_of_mem_partCrossEdges hI'_sub hf₀_pce).symm.trans
        (partsOfEdge_eq_of_mem_partCrossEdges hI_sub hf₀_I)
    subst hI'eq; exact ⟨C, hC_cell, hPhat_eq, hmem_iff⟩
  let CFn : Finset (Fin v) → Finset (Finset V') → Finset (Finset V') := fun e ↦
    if he : e ∈ F.edges then (hex_comp e he).choose else fun _ ↦ ∅
  have hC_spec : ∀ e (he : e ∈ F.edges),
      (∀ S ⊆ e.image P, 2 ≤ #S → #S ≤ r - 1 →
        let PhatS := if #S = 2 then (S.biUnion id).powersetCard 1
          else (S.powersetCard (#S - 1)).biUnion (CFn e)
        PhatS ∈ polyads P₁ cell a (#S - 1) ∧ (∃ c < a #S, CFn e S = cell #S PhatS c) ∧
          CFn e S ⊆ partCrossEdges S #S) ∧
      PhatFn e = (if r = 2 then ((e.image P).biUnion id).powersetCard 1
        else ((e.image P).powersetCard (r - 1)).biUnion (CFn e)) ∧
      (∀ S ⊆ e.image P, 2 ≤ #S → #S ≤ r →
        let PhatS := if #S = 2 then (S.biUnion id).powersetCard 1
          else (S.powersetCard (#S - 1)).biUnion (CFn e)
        ∀ f ∈ partCrossEdges S #S, f ∈ polyadSupportedCliques P₁ #S PhatS ↔
          ∀ T ⊆ S, 2 ≤ #T → #T ≤ #S - 1 → f ∩ T.biUnion id ∈ CFn e T) := fun e he ↦ by
    simpa only [CFn, he, ↓reduceDIte] using (hex_comp e he).choose_spec
  let edgeOf : Finset (Fin v) → Finset (Fin v) := fun S ↦
    if h : ∃ e ∈ F.edges, S ⊆ e then h.choose else ∅
  have hedgeOf_eq : ∀ {S e}, e ∈ F.edges → 2 ≤ #S → S ⊆ e → edgeOf S = e := by
    intro S e he hS2 hSe
    have hex : ∃ e' ∈ F.edges, S ⊆ e' := ⟨e, he, hSe⟩
    have hspec := hex.choose_spec
    rw [show edgeOf S = hex.choose by simp only [edgeOf, hex, ↓reduceDIte]]
    by_contra hne
    have h2 : 2 ≤ #(hex.choose ∩ e) :=
      hS2.trans (Finset.card_le_card (Finset.subset_inter hspec.2 hSe))
    have h1 := hF_lin _ hspec.1 _ he hne
    omega
  let Jfaces : ℕ → Finset (Finset V') := fun j ↦
    if j = 0 then {∅}
    else if j = 1 then ((Finset.univ : Finset (Fin v)).biUnion P).powersetCard 1
    else if j < r then
      (((Finset.univ : Finset (Fin v)).powersetCard j).filter fun S ↦ ∃ e ∈ F.edges, S ⊆ e).biUnion
        fun S ↦ CFn (edgeOf S) (S.image P)
    else F.edges.biUnion fun e ↦ H_light.edges ∩ polyadSupportedCliques P₁ r (PhatFn e)
  have hpart_cross_sub : ∀ {S f}, f ∈ partCrossEdges (S.image P) #S →
      f ⊆ (Finset.univ : Finset (Fin v)).biUnion P ∧ ∀ i : Fin v, #(f ∩ P i) ≤ 1 := by
    intro S f hf
    rcases mem_partCrossEdges.mp hf with ⟨hfU, htrans⟩
    refine ⟨(Finset.mem_powersetCard.mp hfU).1.trans (Finset.biUnion_subset.mpr fun A hA ↦ ?_),
      fun i ↦ ?_⟩
    · rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      exact Finset.subset_biUnion_of_mem P (Finset.mem_univ i)
    · by_cases hiS : i ∈ S
      · exact (htrans (P i) (Finset.mem_image_of_mem P hiS)).le
      · have hdj : Disjoint (P i) ((S.image P).biUnion id) := by
          rw [Finset.disjoint_biUnion_right]
          intro A hA; rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩
          exact hP_disj (fun h ↦ hiS (h ▸ hk))
        rw [Finset.disjoint_iff_inter_eq_empty.mp
          (hdj.symm.mono_left (Finset.mem_powersetCard.mp hfU).1), Finset.card_empty]
        exact Nat.zero_le _
  have hJfaces_sub_P : ∀ j, ∀ f ∈ Jfaces j, f ⊆ (Finset.univ : Finset (Fin v)).biUnion P ∧
      ∀ i : Fin v, #(f ∩ P i) ≤ 1 := by
    intro j f hf; dsimp only [Jfaces] at hf
    split_ifs at hf with h0 h1 hjr
    · rw [Finset.mem_singleton.mp hf]; exact ⟨Finset.empty_subset _, fun _ ↦ by simp⟩
    · rcases Finset.mem_powersetCard.mp hf with ⟨hsub, hc1⟩
      exact ⟨hsub, fun _ ↦ (Finset.card_le_card Finset.inter_subset_left).trans hc1.le⟩
    · rcases Finset.mem_biUnion.mp hf with ⟨S, hS, hfC⟩
      obtain ⟨e, he, hSe⟩ := (Finset.mem_filter.mp hS).2
      have hSc : #S = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      rw [hedgeOf_eq he (by omega : 2 ≤ #S) hSe] at hfC
      have hsub := (hC_spec e he).1 (S.image P) (Finset.image_subset_image hSe)
        (by rw [Finset.card_image_of_injective S hP_inj, hSc]; omega)
        (by rw [Finset.card_image_of_injective S hP_inj, hSc]; omega) |>.2.2 hfC
      rw [Finset.card_image_of_injective S hP_inj] at hsub
      exact hpart_cross_sub hsub
    · rcases Finset.mem_biUnion.mp hf with ⟨e, he, hfI⟩
      have hsub := (hPhat_spec e he).2.1 (Finset.mem_inter.mp hfI).2
      rw [← F.edge_card e he] at hsub
      exact hpart_cross_sub hsub
  have hJfaces_card : ∀ j ≤ r, ∀ f ∈ Jfaces j, #f = j := by
    intro j hj f hf; dsimp only [Jfaces] at hf
    split_ifs at hf with h0 h1 hjr
    · simp [h0, Finset.mem_singleton.mp hf]
    · rw [h1]; exact (Finset.mem_powersetCard.mp hf).2
    · rcases Finset.mem_biUnion.mp hf with ⟨S, hS, hfC⟩
      obtain ⟨e, he, hSe⟩ := (Finset.mem_filter.mp hS).2
      have hSc : #S = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      rw [hedgeOf_eq he (by omega : 2 ≤ #S) hSe] at hfC
      have hsub := (hC_spec e he).1 (S.image P) (Finset.image_subset_image hSe)
        (by rw [Finset.card_image_of_injective S hP_inj, hSc]; omega)
        (by rw [Finset.card_image_of_injective S hP_inj, hSc]; omega) |>.2.2 hfC
      rw [Finset.card_image_of_injective S hP_inj, hSc] at hsub
      exact (Finset.mem_powersetCard.mp (mem_partCrossEdges.mp hsub).1).2
    · have hjr' : j = r := by omega
      subst hjr'
      rcases Finset.mem_biUnion.mp hf with ⟨_, _, hfI⟩
      exact H_light.edge_card f (Finset.mem_inter.mp hfI).1
  let J : HypergraphComplex r V' :=
    { faces := fun j _ ↦ Jfaces j
      face_card := hJfaces_card
      down_closed := fun j hj f hf t htf _ ↦ by
        have hfc : #f = j := hJfaces_card j hj f hf
        have htc : #t ≤ j := hfc ▸ Finset.card_le_card htf
        by_cases ht0 : #t = 0
        · simp [Jfaces, Finset.card_eq_zero.mp ht0]
        by_cases ht1 : #t = 1
        · simp only [Jfaces, ht1, (by decide : 1 ≠ 0), ↓reduceIte]
          exact Finset.mem_powersetCard.mpr ⟨htf.trans (hJfaces_sub_P j f hf).1, ht1⟩
        by_cases htj : #t = j
        · rw [Finset.eq_of_subset_of_card_le htf (by omega), hfc]; exact hf
        have h2t : 2 ≤ #t := by omega
        simp only [Jfaces, show #t ≠ 0 by omega, show #t ≠ 1 by omega,
          show #t < r by omega, ↓reduceIte]
        have handle_e : ∀ (e : Finset (Fin v)) (he : e ∈ F.edges) (S : Finset (Fin v))
            (hSe : S ⊆ e) (hfP : f ∈ partCrossEdges (S.image P) #S)
            (hfK : ∀ T ⊆ S.image P, 2 ≤ #T → #T ≤ #S - 1 → f ∩ T.biUnion id ∈ CFn e T),
            t ∈ (((Finset.univ : Finset (Fin v)).powersetCard #t).filter
              fun S' ↦ ∃ e' ∈ F.edges, S' ⊆ e').biUnion
                fun S' ↦ CFn (edgeOf S') (S'.image P) := fun e he S hSe hfP hfK ↦ by
          obtain ⟨T, hT, ht_eq⟩ := exists_subset_parts_of_mem_powersetCard
            ((Finset.image_subset_image hSe).trans
              (Finset.image_subset_iff.mpr fun i _ ↦ hP_parts i)) hfP
            (Finset.mem_powersetCard.mpr ⟨htf, rfl⟩)
          rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTt⟩
          let S' := S.filter fun i ↦ P i ∈ T
          have hS'img : S'.image P = T := filter_image_eq_of_subset_image P S hTS
          have hS'c : #S' = #t := by rw [← Finset.card_image_of_injective S' hP_inj, hS'img, hTt]
          have hSc : #S = j := by
            have hpc := (Finset.mem_powersetCard.mp (mem_partCrossEdges.mp hfP).1).2
            omega
          refine Finset.mem_biUnion.mpr ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, hS'c⟩, e, he, (Finset.filter_subset _ S).trans hSe⟩, ?_⟩
          rw [hedgeOf_eq he (hS'c ▸ h2t) ((Finset.filter_subset _ S).trans hSe), hS'img, ht_eq]
          exact hfK T hTS (hTt ▸ h2t) (by rw [hTt, hSc]; omega)
        dsimp only [Jfaces] at hf
        split_ifs at hf with h0' h1' hjr'
        · omega
        · omega
        · rcases Finset.mem_biUnion.mp hf with ⟨S, hS, hfC⟩
          obtain ⟨e, he, hSe⟩ := (Finset.mem_filter.mp hS).2
          have hSc : #S = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
          have h2S : 2 ≤ #(S.image P) := by rw [Finset.card_image_of_injective S hP_inj, hSc]; omega
          have hrS : #(S.image P) ≤ r - 1 := by
            rw [Finset.card_image_of_injective S hP_inj, hSc]; omega
          rw [hedgeOf_eq he (by omega : 2 ≤ #S) hSe] at hfC
          have hC_sp := (hC_spec e he).1 (S.image P) (Finset.image_subset_image hSe) h2S hrS
          rcases hC_sp.2.1 with ⟨c, hc, hCeq⟩
          have hfam_sub : CFn e (S.image P) ⊆ polyadSupportedCliques P₁ #(S.image P)
              (if #(S.image P) = 2 then ((S.image P).biUnion id).powersetCard 1
              else ((S.image P).powersetCard (#(S.image P) - 1)).biUnion (CFn e)) := by
            have hfamS := hFam.2.2.2.2 #(S.image P) (Finset.mem_Icc.mpr ⟨h2S, hrS⟩) _ hC_sp.1
            rw [hCeq, ← hfamS.1]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr hc)
          have hfP : f ∈ partCrossEdges (S.image P) #S := by
            rw [← Finset.card_image_of_injective S hP_inj]; exact hC_sp.2.2 hfC
          have hfK := ((hC_spec e he).2.2 (S.image P) (Finset.image_subset_image hSe) h2S
            (by omega) f (by rw [Finset.card_image_of_injective S hP_inj]; exact hfP)).mp
              (hfam_sub hfC)
          exact handle_e e he S hSe hfP (fun T hTS hT2 hTle ↦
            hfK T hTS hT2 (by rw [Finset.card_image_of_injective S hP_inj]; exact hTle))
        · have hjr' : j = r := by omega
          subst j
          rcases Finset.mem_biUnion.mp hf with ⟨e, he, hfI⟩
          have hfK_r := (Finset.mem_inter.mp hfI).2
          have hfP : f ∈ partCrossEdges (e.image P) #e := by
            rw [F.edge_card e he]; exact (hPhat_spec e he).2.1 hfK_r
          have he_c : #(e.image P) = r := by
            rw [Finset.card_image_of_injective e hP_inj, F.edge_card e he]
          have hfK := ((hC_spec e he).2.2 (e.image P) Subset.rfl (he_c ▸ hr) he_c.le f
            (by rw [he_c, ← F.edge_card e he]; exact hfP)).mp
            (by rw [he_c, (hC_spec e he).2.1.symm]; exact hfK_r)
          exact handle_e e he e Subset.rfl hfP (fun T hTS hT2 hTle ↦
            hfK T hTS hT2 (by rw [he_c, ← F.edge_card e he]; exact hTle))
      empty_mem := by simp [Jfaces] }
  have hJpart : J.IsPartiteComplex P := HypergraphComplex.isPartiteComplex_iff.mpr
    ⟨hP_disj, fun j _ f hf ↦ hJfaces_sub_P j f hf, fun _ ↦ by simp [J, Jfaces]⟩
  have hPhatS_subJ : ∀ (S : Finset (Fin v)) {e : Finset (Fin v)} (he : e ∈ F.edges)
      (hSe : S ⊆ e) (h2S : 2 ≤ #S),
      (if #(S.image P) = 2 then ((S.image P).biUnion id).powersetCard 1
        else ((S.image P).powersetCard (#(S.image P) - 1)).biUnion (CFn e)) ⊆
      J.faces (#S - 1) ((Nat.sub_le #S 1).trans (by
        have hle := Finset.card_le_card hSe; rwa [F.edge_card e he] at hle)) := by
    intro S e he hSe h2S f hf
    have hScard : #(S.image P) = #S := Finset.card_image_of_injective S hP_inj
    split_ifs at hf with h2
    · have h1 : #S - 1 = 1 := by omega
      simp only [J, Jfaces, h1, (by decide : 1 ≠ 0), ↓reduceIte]
      exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hf).1.trans (by
        intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨A, hA, hvA⟩
        rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvA⟩),
        (Finset.mem_powersetCard.mp hf).2⟩
    · have hne01 : #S - 1 ≠ 0 ∧ #S - 1 ≠ 1 := by omega
      have hlt : #S - 1 < r := by
        have hle := Finset.card_le_card hSe; rw [F.edge_card e he] at hle; omega
      simp only [J, Jfaces, hne01.1, hne01.2, hlt, ↓reduceIte]
      rcases Finset.mem_biUnion.mp hf with ⟨T, hT, hfT⟩
      rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTc⟩
      let S' := S.filter fun i ↦ P i ∈ T
      have hS'img : S'.image P = T := filter_image_eq_of_subset_image P S hTS
      have hS'c : #S' = #S - 1 := by
        rw [← Finset.card_image_of_injective S' hP_inj, hS'img, hTc, hScard]
      refine Finset.mem_biUnion.mpr ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hS'c⟩, e, he, (Finset.filter_subset _ S).trans hSe⟩, ?_⟩
      rw [hedgeOf_eq he (by omega : 2 ≤ #S') ((Finset.filter_subset _ S).trans hSe), hS'img]
      exact hfT
  have hPhatS_cross : ∀ (S : Finset (Fin v)) {e : Finset (Fin v)} (he : e ∈ F.edges)
      (hSe : S ⊆ e) (h2S : 2 ≤ #S),
      polyadSupportedCliques P₁ #S
        (if #(S.image P) = 2 then ((S.image P).biUnion id).powersetCard 1
          else ((S.image P).powersetCard (#(S.image P) - 1)).biUnion (CFn e)) ⊆
      partCrossEdges (S.image P) #S := by
    intro S e he hSe h2S f hf
    have hScard : #(S.image P) = #S := Finset.card_image_of_injective S hP_inj
    have hS_parts : S.image P ⊆ P₁.parts := Finset.image_subset_iff.mpr fun i _ ↦ hP_parts i
    split_ifs at hf with h2
    · rw [show #S = 2 by omega] at hf ⊢
      rw [polyadSupportedCliques_two_eq_partCrossEdges
        (Finset.mem_powersetCard.mpr ⟨hS_parts, h2⟩)] at hf
      exact hf
    · have hS_le_r : #S ≤ r := by
        have hle := Finset.card_le_card hSe; rwa [F.edge_card e he] at hle
      have hres := partsOfEdge_eq_of_mem_supported_biUnion (by omega : 2 ≤ #(S.image P))
        hS_parts rfl (fun T hT ↦ ?_) (by simpa only [hScard] using hf)
      · rwa [hScard] at hres
      · have hTc : #T = #(S.image P) - 1 := (Finset.mem_powersetCard.mp hT).2
        have hTsub := (hC_spec e he).1 T
          ((Finset.mem_powersetCard.mp hT).1.trans (Finset.image_subset_image hSe))
          (by omega) (by omega) |>.2.2
        rwa [hTc] at hTsub
  have hQ_eq_gen : ∀ (S : Finset (Fin v)) {e : Finset (Fin v)} (he : e ∈ F.edges)
      (hSe : S ⊆ e) (h2S : 2 ≤ #S) (Q : Finset (Finset V'))
      (hQ : Q ⊆ J.faces (#S - 1) ((Nat.sub_le #S 1).trans (by
        have hle := Finset.card_le_card hSe; rwa [F.edge_card e he] at hle))),
      HypergraphComplex.partiteCliques P S Q =
        polyadSupportedCliques P₁ #S (Q ∩
          if #(S.image P) = 2 then ((S.image P).biUnion id).powersetCard 1
          else ((S.image P).powersetCard (#(S.image P) - 1)).biUnion (CFn e)) := by
    intro S e he hSe h2S Q hQ
    let PhatS := if #(S.image P) = 2 then ((S.image P).biUnion id).powersetCard 1
      else ((S.image P).powersetCard (#(S.image P) - 1)).biUnion (CFn e)
    ext M; constructor
    · intro hM; rcases HypergraphComplex.mem_partiteCliques.mp hM with ⟨hMp, htr, hsubQ⟩
      have hM_pce : M ∈ partCrossEdges (S.image P) #S := mem_partCrossEdges.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hMp).1.trans (by
            intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hiS, hvi⟩
            exact Finset.mem_biUnion.mpr ⟨P i, Finset.mem_image_of_mem P hiS, hvi⟩),
          (Finset.mem_powersetCard.mp hMp).2⟩,
         fun A hA ↦ let ⟨i, hiS, hAi⟩ := Finset.mem_image.mp hA; hAi ▸ htr i hiS⟩
      have hM_PhatS : M.powersetCard (#S - 1) ⊆ PhatS := fun f hf ↦ by
        have hfJ := hQ (hsubQ hf)
        have hScard : #(S.image P) = #S := Finset.card_image_of_injective S hP_inj
        dsimp only [PhatS]; split_ifs with hS2
        · have hf_sub : f ⊆ S.biUnion P :=
            (Finset.mem_powersetCard.mp hf).1.trans (Finset.mem_powersetCard.mp hMp).1
          refine Finset.mem_powersetCard.mpr
            ⟨fun v hv ↦ ?_, (Finset.mem_powersetCard.mp hf).2.trans (by omega)⟩
          rcases Finset.mem_biUnion.mp (hf_sub hv) with ⟨i, hiS, hvi⟩
          exact Finset.mem_biUnion.mpr ⟨P i, Finset.mem_image_of_mem P hiS, hvi⟩
        · have hS3 : 3 ≤ #S := by rw [hScard] at hS2; omega
          have hsub1 : #S - 1 < r := by
            have hle := Finset.card_le_card hSe; rw [F.edge_card e he] at hle; omega
          have hne01 : #S - 1 ≠ 0 ∧ #S - 1 ≠ 1 := by omega
          simp only [J, Jfaces, hne01.1, hne01.2, hsub1, ↓reduceIte] at hfJ
          rcases Finset.mem_biUnion.mp hfJ with ⟨S', hS', hfC⟩
          obtain ⟨e', he', hS'e'⟩ := (Finset.mem_filter.mp hS').2
          have hS'c : #S' = #S - 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS').1).2
          rw [hedgeOf_eq he' (by omega : 2 ≤ #S') hS'e'] at hfC
          have hC_sp := (hC_spec e' he').1 (S'.image P) (Finset.image_subset_image hS'e')
            (by rw [Finset.card_image_of_injective S' hP_inj, hS'c]; omega)
            (by rw [Finset.card_image_of_injective S' hP_inj, hS'c]; omega)
          have hf_pce := hC_sp.2.2 hfC
          have hS'S : S' ⊆ S := fun i hiS' ↦ by
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
              rw [(mem_partCrossEdges.mp hf_pce).2 (P i) (Finset.mem_image_of_mem P hiS')]; omega)
            have hvM : v ∈ S.biUnion P := (Finset.mem_powersetCard.mp hMp).1
              ((Finset.mem_powersetCard.mp hf).1 (Finset.mem_inter.mp hv).1)
            rcases Finset.mem_biUnion.mp hvM with ⟨k, hkS, hvk⟩
            by_contra hnot
            exact Finset.disjoint_left.mp
              (hP_disj (by rintro rfl; exact hnot hkS)) (Finset.mem_inter.mp hv).2 hvk
          have he'eq : e' = e := by
            by_contra hne
            have h2 : 2 ≤ #(e' ∩ e) := (by omega : 2 ≤ #S').trans
              (Finset.card_le_card (Finset.subset_inter hS'e' (hS'S.trans hSe)))
            have hlin := hF_lin _ he' _ he hne
            omega
          subst he'eq
          rw [hScard]
          exact Finset.mem_biUnion.mpr ⟨S'.image P, Finset.mem_powersetCard.mpr
            ⟨Finset.image_subset_image hS'S,
              by rw [Finset.card_image_of_injective S' hP_inj, hS'c]⟩, hfC⟩
      exact mem_polyadSupportedCliques.mpr ⟨mem_supportedCliques.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hMp).2⟩,
         Finset.subset_inter hsubQ hM_PhatS⟩,
        partCrossEdges_subset_crossEdges
          (Finset.image_subset_iff.mpr fun i _ ↦ hP_parts i) _ hM_pce⟩
    · intro hM
      have hM_pce :=
        hPhatS_cross S he hSe h2S (polyadSupportedCliques_mono Finset.inter_subset_right hM)
      rcases mem_partCrossEdges.mp hM_pce with ⟨hMp, htr⟩
      exact HypergraphComplex.mem_partiteCliques.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_powersetCard.mp hMp).1.trans (by
            intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨A, hA, hvA⟩
            rcases Finset.mem_image.mp hA with ⟨i, hiS, rfl⟩
            exact Finset.mem_biUnion.mpr ⟨i, hiS, hvA⟩),
         (Finset.mem_powersetCard.mp hMp).2⟩,
        fun i hiS ↦ htr (P i) (Finset.mem_image_of_mem P hiS),
        (mem_supportedCliques.mp (mem_polyadSupportedCliques.mp hM).1).2.trans
          Finset.inter_subset_left⟩
  have hreg_bridge : ∀ (S e : Finset (Fin v)) (he : e ∈ F.edges) (hSe : S ⊆ e) (h2S : 2 ≤ #S)
      (H_S : Finset (Finset V')) (δ_t d_t : ℝ) (r_t : ℕ)
      (hJ_eq : J.faces #S (by have hle := Finset.card_le_card hSe; rwa [F.edge_card e he] at hle) ∩
          polyadSupportedCliques P₁ #S
            (if #(S.image P) = 2 then ((S.image P).biUnion id).powersetCard 1
              else ((S.image P).powersetCard (#(S.image P) - 1)).biUnion (CFn e)) =
        H_S ∩ polyadSupportedCliques P₁ #S
            (if #(S.image P) = 2 then ((S.image P).biUnion id).powersetCard 1
              else ((S.image P).powersetCard (#(S.image P) - 1)).biUnion (CFn e)))
      (hreg : IsPolyadRegular P₁ #S δ_t d_t r_t H_S
        (if #(S.image P) = 2 then ((S.image P).biUnion id).powersetCard 1
          else ((S.image P).powersetCard (#(S.image P) - 1)).biUnion (CFn e))),
      J.IsPartitePolyadicRegular P S (by
        have hle := Finset.card_le_card hSe; rwa [F.edge_card e he] at hle) δ_t d_t r_t := by
    intro S e he hSe h2S H_S δ_t d_t r_t hJ_eq hreg
    rw [HypergraphComplex.isPartitePolyadicRegular_iff]
    intro Q hQ hpos hge
    let PhatS := if #(S.image P) = 2 then ((S.image P).biUnion id).powersetCard 1
      else ((S.image P).powersetCard (#(S.image P) - 1)).biUnion (CFn e)
    have hS_le : #S ≤ r := by have hle := Finset.card_le_card hSe; rwa [F.edge_card e he] at hle
    have hK_eq : J.partiteSupportedCliques P S hS_le = polyadSupportedCliques P₁ #S PhatS := by
      have h_eq : J.partiteSupportedCliques P S hS_le =
          HypergraphComplex.partiteCliques P S
            (J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS_le)) := by
        ext M
        simp only [HypergraphComplex.mem_partiteSupportedCliques,
          HypergraphComplex.mem_partiteCliques]
      rw [h_eq, hQ_eq_gen S he hSe h2S _ Subset.rfl,
        Finset.inter_eq_right.mpr (hPhatS_subJ S he hSe h2S)]
    have hU_eq : (Finset.univ.biUnion fun s ↦ HypergraphComplex.partiteCliques P S (Q s)) =
        (Finset.univ.biUnion fun s ↦ polyadSupportedCliques P₁ #S (Q s ∩ PhatS)) :=
      Finset.biUnion_congr rfl fun s _ ↦ hQ_eq_gen S he hSe h2S (Q s) (hQ s)
    have hU_sub : (Finset.univ.biUnion fun s ↦ polyadSupportedCliques P₁ #S (Q s ∩ PhatS)) ⊆
        polyadSupportedCliques P₁ #S PhatS :=
      Finset.biUnion_subset.mpr fun _ _ ↦ polyadSupportedCliques_mono Finset.inter_subset_right
    have hI_eq : J.faces #S hS_le ∩
          (Finset.univ.biUnion fun s ↦ HypergraphComplex.partiteCliques P S (Q s)) =
        H_S ∩ (Finset.univ.biUnion fun s ↦ polyadSupportedCliques P₁ #S (Q s ∩ PhatS)) := by
      rw [hU_eq, ← Finset.inter_eq_right.mpr hU_sub, ← Finset.inter_assoc, hJ_eq,
        Finset.inter_assoc, Finset.inter_eq_right.mpr hU_sub]
    rw [hU_eq] at hpos hge; rw [hK_eq] at hge; rw [hI_eq, hU_eq]
    exact hreg (fun s ↦ Q s ∩ PhatS) (fun _ ↦ Finset.inter_subset_right) hpos hge
  have hlow_reg : ∀ j (hj : j ∈ Finset.Icc 2 (r - 1)) (S : Finset (Fin v)) (hSj : #S = j),
      (∃ e ∈ F.edges, S ⊆ e) →
      J.IsPartitePolyadicRegular P S
        (hSj.le.trans ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le r 1)))
        δCnt (1 / (a j : ℝ)) 1 := by
    rintro j hj S rfl ⟨e, he, hSe⟩
    have hj_Icc := Finset.mem_Icc.mp hj
    have hScard : #(S.image P) = #S := Finset.card_image_of_injective S hP_inj
    have hC_sp := (hC_spec e he).1 (S.image P) (Finset.image_subset_image hSe)
      (hScard ▸ hj_Icc.1) (hScard ▸ hj_Icc.2)
    rcases hC_sp.2.1 with ⟨c, hc, hCeq⟩
    refine hreg_bridge S e he hSe hj_Icc.1 (CFn e (S.image P)) δCnt (1 / (a #S : ℝ)) 1 ?_ ?_
    · ext f; simp only [Finset.mem_inter]; constructor
      · rintro ⟨hfJ, hfK⟩
        have hlt : #S < r := by omega
        have hne01 : #S ≠ 0 ∧ #S ≠ 1 := by omega
        simp only [J, Jfaces, hne01.1, hne01.2, hlt, ↓reduceIte, Finset.mem_biUnion] at hfJ
        rcases hfJ with ⟨S', hS', hfC⟩
        obtain ⟨e', he', hS'e'⟩ := (Finset.mem_filter.mp hS').2
        have hS'c : #S' = #S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS').1).2
        rw [hedgeOf_eq he' (hS'c ▸ hj_Icc.1) hS'e'] at hfC
        have hf_pce' := (hC_spec e' he').1 (S'.image P) (Finset.image_subset_image hS'e')
          (by rw [Finset.card_image_of_injective S' hP_inj, hS'c]; exact hj_Icc.1)
          (by rw [Finset.card_image_of_injective S' hP_inj, hS'c]; exact hj_Icc.2) |>.2.2 hfC
        have hf_pce := hPhatS_cross S he hSe hj_Icc.1 hfK
        have hS'eq : S'.image P = S.image P :=
          (partsOfEdge_eq_of_mem_partCrossEdges
            (Finset.image_subset_iff.mpr fun _ _ ↦ hP_parts _) hf_pce').symm.trans
            (partsOfEdge_eq_of_mem_partCrossEdges
              (Finset.image_subset_iff.mpr fun _ _ ↦ hP_parts _) hf_pce)
        have hS'S : S' = S := Finset.image_injective hP_inj hS'eq
        subst hS'S
        have he'eq : e' = e := by
          by_contra hne
          have h2 : 2 ≤ #(e' ∩ e) :=
            hj_Icc.1.trans (Finset.card_le_card (Finset.subset_inter hS'e' hSe))
          have hlin := hF_lin _ he' _ he hne
          omega
        subst he'eq; exact ⟨hfC, hfK⟩
      · rintro ⟨hfC, hfK⟩
        have hlt : #S < r := by omega
        have hne01 : #S ≠ 0 ∧ #S ≠ 1 := by omega
        refine ⟨?_, hfK⟩
        simp only [J, Jfaces, hne01.1, hne01.2, hlt, ↓reduceIte, Finset.mem_biUnion]
        exact ⟨S, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, e, he, hSe⟩,
          by rw [hedgeOf_eq he hj_Icc.1 hSe]; exact hfC⟩
    · let PhatS := if #S = 2 then ((S.image P).biUnion id).powersetCard 1
        else ((S.image P).powersetCard (#S - 1)).biUnion (CFn e)
      have hC_sp1 : PhatS ∈ polyads P₁ cell a (#S - 1) := by simpa only [hScard] using hC_sp.1
      have hreg_c := hreg_low #S hj PhatS hC_sp1 c (hScard ▸ hc)
      have hCeq' : CFn e (S.image P) = cell #S PhatS c := by simpa only [hScard] using hCeq
      have hPhatS_eq : (if #(S.image P) = 2 then ((S.image P).biUnion id).powersetCard 1
          else ((S.image P).powersetCard (#(S.image P) - 1)).biUnion (CFn e)) = PhatS := by
        simp only [hScard]; rfl
      rw [← hCeq', ← hPhatS_eq] at hreg_c
      exact hreg_c.mono_delta hδF_le
  let dke : Finset (Fin v) → ℝ := fun e ↦
    (#(H_light.edges ∩ polyadSupportedCliques P₁ r (PhatFn e)) : ℝ) /
      (#(polyadSupportedCliques P₁ r (PhatFn e)) : ℝ)
  have htop_reg : ∀ e (he : e ∈ F.edges), η / 8 ≤ dke e ∧ dke e ≤ 1 ∧
      J.IsPartitePolyadicRegular P e (F.edge_card e he).le δkCnt (dke e) rCnt := by
    intro e he
    obtain ⟨_, _, _, hself, hdens⟩ := hPhat_spec e he
    have hdke1 : dke e ≤ 1 := div_le_one_of_le₀
      (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) (Nat.cast_nonneg _)
    refine ⟨hdens, hdke1, ?_⟩
    have he_c : #e = r := F.edge_card e he
    have heP_c : #(e.image P) = r := by rw [Finset.card_image_of_injective e hP_inj, he_c]
    have hPhat_eq : (if #(e.image P) = 2 then ((e.image P).biUnion id).powersetCard 1
        else ((e.image P).powersetCard (#(e.image P) - 1)).biUnion (CFn e)) = PhatFn e := by
      rw [heP_c]; exact (hC_spec e he).2.1.symm
    refine hreg_bridge e e he Subset.rfl (he_c.symm ▸ hr) H_light.edges δkCnt (dke e) rCnt ?_ ?_
    · rw [HypergraphComplex.PolyadicCounting.faces_eq_of_eq J (hb := le_rfl) he_c, he_c, hPhat_eq]
      ext f; simp only [Finset.mem_inter, J, Jfaces, show r ≠ 0 by omega,
        show r ≠ 1 by omega, lt_irrefl, ↓reduceIte, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨_, _, hfe⟩, hfP⟩ ↦ ⟨hfe.1, hfP⟩,
        fun ⟨hfH, hfP⟩ ↦ ⟨⟨e, he, hfH, hfP⟩, hfP⟩⟩
    · rw [he_c, hPhat_eq, ← hr_reg_eq]
      exact hself.mono_delta hδk_le
  have hcnt := hcount J dke hn₀Le hP_card hJpart hlow_reg htop_reg
  refine ⟨J, fun f hf ↦ ?_, ?_⟩
  · simp only [J, Jfaces, show r ≠ 0 by omega, show r ≠ 1 by omega, lt_irrefl,
      ↓reduceIte, Finset.mem_biUnion] at hf
    rcases hf with ⟨e, _, hfe⟩; exact (Finset.mem_inter.mp hfe).1
  · have hexp_ge :
        (s₀ : ℝ) ^ v * (∏ j ∈ Finset.Icc 2 (r - 1), (1 / (a j : ℝ)) ^
          #(((Finset.univ : Finset (Fin v)).powersetCard j).filter fun S ↦ ∃ e ∈ F.edges, S ⊆ e)) *
          (η / 8) ^ #F.edges ≤
        HypergraphComplex.expectedPartiteCopies F s₀ (fun j ↦ 1 / (a j : ℝ)) dke := by
      rw [HypergraphComplex.expectedPartiteCopies_def]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _))
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun e he ↦ (htop_reg e he).1
    have hlow_cnt := (abs_le.mp hcnt).1
    linarith [mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ 1 / 2)]

end RamseyAndCounting

end SimpleGraph
