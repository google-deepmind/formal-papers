module

public import PaperLib.Combinatorics.HypergraphRegularity.FriezeKannan
public import Mathlib.Order.Partition.Equipartition

import PaperLib.Combinatorics.HypergraphRegularity.BoxEnergy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import TauCeti.Order.Partition.Finpartition

/-!
# Equitable Weak Hypergraph Regularity

Szemerédi-style equitable weak regularity (`exists_equitable_weak_regular_partition`) for
`r`-uniform hypergraphs via box-regularity, atomisation, and equitabilisation.
-/

public section

open Finset Finpartition

namespace TauCeti.UniformHypergraph

/-- `ε`-box-regularity of an `r`-box `A` in `H`. -/
def IsBoxRegular {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (ε : ℝ) (A : Fin r → Finset V) : Prop :=
  ∀ B : Fin r → Finset V,
    (∀ i, B i ⊆ A i ∧ ε * (#(A i) : ℝ) ≤ (#(B i) : ℝ)) →
    |(H.boxDensity B : ℝ) - (H.boxDensity A : ℝ)| ≤ ε

/-- Characterization of `IsBoxRegular`. -/
@[simp] theorem isBoxRegular_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {ε : ℝ} {A : Fin r → Finset V} :
    H.IsBoxRegular ε A ↔
      ∀ B : Fin r → Finset V,
        (∀ i, B i ⊆ A i ∧ ε * (#(A i) : ℝ) ≤ (#(B i) : ℝ)) →
        |(H.boxDensity B : ℝ) - (H.boxDensity A : ℝ)| ≤ ε :=
  Iff.rfl

/-- Coordinate-permutation invariance of `IsBoxRegular`. -/
theorem IsBoxRegular.comp_perm {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {ε : ℝ} {A : Fin r → Finset V}
    (hreg : H.IsBoxRegular ε A) (σ : Equiv.Perm (Fin r)) :
    H.IsBoxRegular ε (A ∘ σ) := fun B hB ↦ by
  simpa [H.boxDensity_comp_perm B σ.symm, ← H.boxDensity_comp_perm A σ] using
    hreg (B ∘ σ.symm) fun i ↦ by simpa using hB (σ.symm i)

/-- Non-`ε`-box-regular ordered `r`-tuples of parts of `P`. -/
noncomputable def irregularBoxes {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (ε : ℝ) (P : Finpartition (univ : Finset V)) :
    Finset (Fin r → P.parts) :=
  (Set.toFinite {C : Fin r → P.parts | ¬ H.IsBoxRegular ε (fun i ↦ (C i : Finset V))}).toFinset

/-- Membership characterization for `irregularBoxes`. -/
@[simp] theorem mem_irregularBoxes_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {ε : ℝ} {P : Finpartition (univ : Finset V)}
    {C : Fin r → P.parts} :
    C ∈ H.irregularBoxes ε P ↔ ¬ H.IsBoxRegular ε (fun i ↦ (C i : Finset V)) :=
  Set.Finite.mem_toFinset _

/-- Equitable weak regularity lemma for `r`-uniform hypergraphs (`r ≥ 1`). -/
theorem exists_equitable_weak_regular_partition.{u} {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (t₀ : ℕ) (ht₀ : 1 ≤ t₀) :
    ∃ T : ℕ, t₀ ≤ T ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        T ≤ Fintype.card V →
        ∃ P : Finpartition (univ : Finset V),
          P.IsEquipartition ∧ t₀ ≤ #P.parts ∧ #P.parts ≤ T ∧
          (#(H.irregularBoxes ε P) : ℝ) ≤ ε * (#P.parts : ℝ) ^ r := by
  let η : ℝ := ε ^ (r + 3) / (2 : ℝ) ^ r
  have hη : 0 < η := by positivity
  let M t := t * 2 ^ (r * t ^ r)
  let step t := max t (Nat.ceil (4 * (r : ℝ) * (M t : ℝ) / η))
  have hts (j : ℕ) : step^[j] t₀ ≤ step^[j + 1] t₀ := by
    rw [Function.iterate_succ_apply']; exact le_max_left _ _
  have htm : Monotone (step^[·] t₀) := monotone_nat_of_le_succ hts
  let K := Nat.ceil (4 / (3 * η)) + 1
  have htT : t₀ ≤ step^[K] t₀ := htm (Nat.zero_le K)
  refine ⟨step^[K] t₀, htT, fun {V} _ _ H hVn ↦ ?_⟩
  let n := Fintype.card V
  let N : ℝ := n
  have hN : 0 < N := Nat.cast_pos.2 (lt_of_lt_of_le (ht₀.trans htT) hVn)
  have hind : ∀ j ≤ K, ∃ P : Finpartition (univ : Finset V),
      P.IsEquipartition ∧ t₀ ≤ #P.parts ∧ #P.parts ≤ step^[j] t₀ ∧
      ((#(H.irregularBoxes ε P) : ℝ) ≤ ε * (#P.parts : ℝ) ^ r ∨
        (j : ℝ) * ((3 / 4 : ℝ) * η) ≤ H.weightedEnergy P) := by
    intro j hj
    induction j with
    | zero =>
      obtain ⟨P₀, h1, h2⟩ := Finpartition.exists_equipartition_card_eq (univ : Finset V)
        (n := t₀) (by omega) (by rw [card_univ]; exact htT.trans hVn)
      exact ⟨P₀, h1, h2.ge, h2.le, Or.inr (by simpa using H.weightedEnergy_nonneg P₀)⟩
    | succ j ih =>
      obtain ⟨P, hP, hlo, hhi, hp⟩ := ih (by omega)
      by_cases hr1 : (#(H.irregularBoxes ε P) : ℝ) ≤ ε * (#P.parts : ℝ) ^ r
      · exact ⟨P, hP, hlo, hhi.trans (hts j), Or.inl hr1⟩
      have hEj := hp.resolve_left hr1
      let t := #P.parts
      have ht : 0 < t := by omega
      have htn : t ≤ n := by
        simpa [P.sum_card_parts, t, n] using
          sum_le_sum (s := P.parts) fun _ h ↦
            Nat.succ_le_of_lt (card_pos.2 (P.nonempty_of_mem_parts h))
      let I := H.irregularBoxes ε P
      classical
      have hw (C : Fin r → P.parts) (h : C ∈ I) : ∃ B,
          (∀ i, B i ⊆ (C i : Finset V) ∧ ε * (#(C i : Finset V) : ℝ) ≤ #(B i)) ∧
          ε < |(H.boxDensity B : ℝ) - H.boxDensity (Subtype.val ∘ C)| := by
        have h := mem_irregularBoxes_iff.1 h; rw [isBoxRegular_iff] at h; push Not at h; exact h
      let W C := if h : C ∈ I then (hw C h).choose else Subtype.val ∘ C
      have hW {C} (h : C ∈ I) :=
        (show W C = (hw C h).choose by simp [W, h]).symm ▸ (hw C h).choose_spec
      let S := I.biUnion fun C ↦ univ.image (W C)
      let P₁ := P ⊓ atomise univ S
      have hS : #S ≤ r * t ^ r := card_biUnion_le.trans <|
        (sum_le_sum fun C _ ↦ by simpa using card_image_le (f := W C) (s := univ)).trans <| by
          rw [sum_const, smul_eq_mul, mul_comm]
          exact Nat.mul_le_mul_left r (by simpa [Fintype.card_fun] using card_le_univ I)
      have hP₁ : #P₁.parts ≤ M t := (P.card_parts_inf_atomise_le S).trans (by dsimp [M]; gcongr)
      let f (x : Fin r → V) : ℝ :=
        (H.boxDensity (P₁.part ∘ x) : ℝ) - H.boxDensity (P.part ∘ x)
      let c := (ε ^ (r + 2) / (2 * (t : ℝ)) ^ r) * N ^ r
      have hcell : ∀ C ∈ I, c ≤ ∑ x ∈ Fintype.piFinset (W C), f x ^ 2 := fun C hC ↦ by
        let B := W C; let F := Fintype.piFinset B
        let dC : ℝ := (H.boxDensity B : ℝ) - H.boxDensity (Subtype.val ∘ C)
        have hB : (ε * (N / (2 * t))) ^ r ≤ #F := by
          have h1 : ∏ _ : Fin r, (ε * (N / (2 * (t : ℝ)))) ≤ #F := by
            rw [Fintype.card_piFinset, Nat.cast_prod]
            refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ le_trans ?_ ((hW hC).1 i).2
            gcongr; rw [div_le_iff₀ (by positivity)]
            have : n / t ≤ #(C i : Finset V) := by
              simpa [n, t] using hP.average_le_card_part (C i).property
            dsimp [N]; exact_mod_cast (by
              have := Nat.div_add_mod n t; have := Nat.mod_lt n ht
              have := Nat.div_pos htn ht; nlinarith : n ≤ #(C i : Finset V) * (2 * t))
          simpa using h1
        have hFp : (0 : ℝ) < #F := lt_of_lt_of_le (by positivity) hB
        have h1 : (H.boxDensity B : ℝ) * #F = ∑ x ∈ F, (H.boxDensity (P₁.part ∘ x) : ℝ) := by
          rw [← H.steppedBoxCount_eq_sum_part P₁ B, H.steppedBoxCount_eq_card_boxEdges P₁
            fun i _ hU ↦ subset_or_disjoint_of_mem_inf_atomise hU
              (mem_biUnion.2 ⟨C, hC, mem_image_of_mem B (mem_univ i)⟩),
            boxDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Fintype.card_piFinset]
          exact div_mul_cancel₀ _ (by rw [← Fintype.card_piFinset]; exact hFp.ne')
        have h2 : ∑ x ∈ F, f x = dC * #F := by
          rw [sum_sub_distrib, ← h1, sum_congr rfl fun x hx ↦ by
            rw [show P.part ∘ x = Subtype.val ∘ C from funext fun i ↦
              P.part_eq_of_mem (C i).property (((hW hC).1 i).1 (Fintype.mem_piFinset.1 hx i))],
            sum_const, nsmul_eq_mul]; dsimp [dC]; ring
        have h3 : (dC * #F) ^ 2 ≤ #F * ∑ x ∈ F, f x ^ 2 := h2 ▸ sq_sum_le_card_mul_sum_sq
        have h4 : ε ^ 2 ≤ dC ^ 2 := (pow_le_pow_left₀ hε.le (hW hC).2.le 2).trans_eq (sq_abs _)
        calc c = (ε * (N / (2 * t))) ^ r * ε ^ 2 := by
              dsimp [c]; simp only [pow_add, mul_pow, div_pow]; ring
          _ ≤ #F * dC ^ 2 := mul_le_mul hB h4 (sq_nonneg _) hFp.le
          _ ≤ ∑ x ∈ F, f x ^ 2 := le_of_mul_le_mul_left (by nlinarith) hFp
      have hdj : (I : Set (Fin r → P.parts)).PairwiseDisjoint
          fun C ↦ Fintype.piFinset (W C) := fun C hC D hD h ↦ by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 h
        exact Fintype.piFinset_disjoint_of_disjoint _ _
          ((P.disjoint (C i).property (D i).property (Subtype.coe_ne_coe.2 hi)).mono
            ((hW hC).1 i).1 ((hW hD).1 i).1)
      have hE₁ : H.weightedEnergy P + η < H.weightedEnergy P₁ := by
        have h1 : ε * (t : ℝ) ^ r * c = η * N ^ r := by
          dsimp [η, c]; rw [mul_pow, show r + 3 = r + 2 + 1 by omega]
          have h0 : ((t : ℝ) ^ r) ≠ 0 := by positivity
          calc ε * (t : ℝ) ^ r * (ε ^ (r + 2) / ((2 : ℝ) ^ r * (t : ℝ) ^ r) * N ^ r)
              = (ε ^ (r + 2) * ε / (2 : ℝ) ^ r) * ((t : ℝ) ^ r / (t : ℝ) ^ r) * N ^ r := by ring
            _ = _ := by rw [div_self h0, mul_one, ← pow_succ]
        have h2 : η * N ^ r < ∑ x : Fin r → V, f x ^ 2 :=
          (h1 ▸ mul_lt_mul_of_pos_right (not_le.1 hr1) (by positivity)).trans_le <|
            (by rw [sum_const, nsmul_eq_mul] : (#I : ℝ) * c = ∑ _ ∈ I, c).trans_le <|
              (sum_le_sum hcell).trans <| (sum_biUnion hdj).symm.trans_le <|
                sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < N ^ r)).2 h2
        rw [H.weightedDensityDeviation_sq (inf_le_left : P₁ ≤ P)] at h3; linarith
      let s := step t
      have hs1 : 1 ≤ s := ht.trans_le (le_max_left _ _)
      have hsT : s ≤ step^[j + 1] t₀ := by
        rw [Function.iterate_succ_apply']
        exact max_le (hhi.trans (le_max_left _ _))
          ((Nat.ceil_mono <| by dsimp [M]; gcongr).trans (le_max_right _ _))
      have hsn : s ≤ n := (hsT.trans (htm hj)).trans hVn
      let m := n / s
      have heq : (s - n % s) * m + n % s * (m + 1) = #(univ : Finset V) := by
        rw [card_univ, Nat.sub_mul, mul_add, mul_one]
        have := Nat.mod_lt n hs1; have := Nat.div_add_mod n s
        have := Nat.mul_le_mul_right m (Nat.mod_lt n hs1).le; dsimp [m] at this ⊢; omega
      let Q := P₁.equitabilise heq
      have hQc : #Q.parts = s := by
        rw [P₁.card_parts_equitabilise heq (Nat.div_pos hsn hs1).ne',
          Nat.sub_add_cancel (Nat.mod_lt n hs1).le]
      let cov u := {w ∈ Q.parts | w ⊆ u}.biUnion id
      let R := P₁.parts.biUnion fun u ↦ u \ cov u
      have hRc : #R ≤ #P₁.parts * m := card_biUnion_le.trans <|
        (sum_le_sum fun _ h ↦ P₁.card_parts_equitabilise_subset_le heq h).trans_eq
          (by simp)
      let Q' := P₁ ⊓ Q
      let Bad : Finset (Fin r → V) := univ.filter fun x ↦ ∃ i, x i ∈ R
      let U := (univ : Finset (Fin r)) ×ˢ R
      have hBad : #Bad ≤ r * #R * n ^ (r - 1) := by
        refine (card_le_card (t := U.biUnion fun p ↦ univ.filter fun x : Fin r → V ↦ x p.1 = p.2)
          fun x h ↦ ?_).trans (card_biUnion_le.trans <|
            (sum_le_sum (g := fun _ ↦ n ^ (r - 1)) fun p _ ↦ ?_).trans_eq
              (by simp [U]))
        · rcases (mem_filter.1 h).2 with ⟨i, hi⟩
          exact mem_biUnion.2
            ⟨(i, x i), mem_product.2 ⟨mem_univ _, hi⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
        · simpa [n, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq] using
            card_le_card_of_injOn (f := fun (x : Fin r → V) (k : {k : Fin r // k ≠ p.1}) ↦ x k.val)
              (s := univ.filter fun x ↦ x p.1 = p.2) (t := univ) (fun _ _ ↦ mem_univ _)
              fun x h1 y h2 h ↦ funext fun k ↦ if hk : k = p.1 then by
                subst hk; rw [(mem_filter.1 h1).2, (mem_filter.1 h2).2]
              else congrFun h ⟨k, hk⟩
      have hdiff : H.weightedEnergy Q' - H.weightedEnergy Q ≤ (#Bad : ℝ) / N ^ r := by
        rw [H.weightedEnergy_eq_sum_part Q', H.weightedEnergy_eq_sum_part Q, ← sub_div]
        gcongr; rw [← sum_sub_distrib]
        refine (sum_le_sum (g := fun x ↦ if x ∈ Bad then (1 : ℝ) else 0)
          fun x _ ↦ ?_).trans_eq (by simp)
        split_ifs with hx
        · have : (H.boxDensity (Q'.part ∘ x) : ℝ) ^ 2 ≤ 1 :=
            pow_le_one₀ (mod_cast H.boxDensity_nonneg _) (mod_cast H.boxDensity_le_one _)
          nlinarith
        · rw [show Q'.part ∘ x = Q.part ∘ x from funext fun i ↦ by
            have h1 : x i ∈ cov (P₁.part (x i)) := by
              by_contra h; exact hx <| mem_filter.2 ⟨mem_univ _, i, mem_biUnion.2
                ⟨P₁.part (x i), P₁.part_mem.2 (mem_univ _),
                  mem_sdiff.2 ⟨P₁.mem_part (mem_univ _), h⟩⟩⟩
            rcases mem_biUnion.1 h1 with ⟨w, hw, h2⟩; rcases mem_filter.1 hw with ⟨h3, h4⟩
            dsimp [Q']; rwa [Finpartition.part_inf, inter_eq_right, Q.part_eq_of_mem h3 h2],
            sub_self]
      have hloss : (#Bad : ℝ) / N ^ r ≤ η / 4 := by
        have h1 : #Bad * s ≤ r * #P₁.parts * n ^ r := calc
          #Bad * s ≤ r * (#P₁.parts * m) * n ^ (r - 1) * s := by
            gcongr; exact hBad.trans (by gcongr)
          _ = r * #P₁.parts * n ^ (r - 1) * (m * s) := by ring
          _ ≤ r * #P₁.parts * n ^ (r - 1) * n := by gcongr; exact Nat.div_mul_le_self n s
          _ = r * #P₁.parts * n ^ r := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
        have h2 : (#Bad : ℝ) * s ≤ (r : ℝ) * #P₁.parts * N ^ r := by dsimp [N]; exact_mod_cast h1
        have h3 : 4 * (r : ℝ) * (M t : ℝ) ≤ (s : ℝ) * η :=
          (div_le_iff₀ hη).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
        have h4 : 4 * (r : ℝ) * #P₁.parts ≤ (s : ℝ) * η :=
          (by gcongr : 4 * (r : ℝ) * #P₁.parts ≤ 4 * r * (M t : ℝ)).trans h3
        have := mul_le_mul_of_nonneg_right h4 (pow_nonneg hN.le r)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [show (0 : ℝ) < s by positivity]
      exact ⟨Q, P₁.equitabilise_isEquipartition, hlo.trans ((le_max_left _ _).trans_eq hQc.symm),
        hQc.le.trans hsT, Or.inr (by
          have := H.weightedEnergy_mono_of_refines (inf_le_left : Q' ≤ P₁); push_cast; linarith)⟩
  obtain ⟨P, h1, h2, h3, h4⟩ := hind K le_rfl
  refine ⟨P, h1, h2, h3, h4.resolve_right fun hE ↦ ?_⟩
  have h5 : 1 + (3 / 4 : ℝ) * η ≤ (K : ℝ) * ((3 / 4 : ℝ) * η) := by
    have h6 : 4 / (3 * η) + 1 ≤ (K : ℝ) := by
      dsimp [K]; push_cast; linarith [Nat.le_ceil (4 / (3 * η))]
    have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ 3 / 4 * η)
    rw [add_mul, one_mul, div_mul_eq_mul_div, show 4 * ((3 / 4 : ℝ) * η) = 3 * η by ring,
      div_self (by positivity)] at h7; exact h7
  linarith [H.weightedEnergy_le_one P]

end TauCeti.UniformHypergraph
