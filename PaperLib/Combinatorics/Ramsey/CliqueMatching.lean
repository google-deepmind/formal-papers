module

public import PaperLib.Combinatorics.Ramsey.RegularMatching

import PaperLib.Combinatorics.Ramsey.StahlMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching vs. Disjoint Clique-Union Ramsey Numbers and Extraction Bounds

This module evaluates the exact two-color Ramsey number of an `m`-edge matching versus `s`
disjoint `r`-cliques for all `1 ≤ m`, `1 ≤ s`, and `2 ≤ r`, and develops the corresponding
matching-extraction bound `SimpleGraph.matchingCliqueBound` ($f^{(r)}_k(u)$):

1. **Independence number and exact Ramsey formula**:
   computes `SimpleGraph.indepNum_cliqueUnion_const` ($\alpha(s K_r) = s$ for $1 \le r$) and proves
   `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const`,
   $$R(m K_2, s K_r) = \max\bigl((r - 1)s + 2m - 1,\; rs + m - 1\bigr),$$
   via Tutte–Berge odd-component barrier decompositions and a greedy transversal packing lemma.
2. **Piecewise and $K_4$-union specializations**:
   `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_lt`,
   `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_le`,
   `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_ge`, and
   `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_four_succ`.
3. **Matching-extraction bound $f^{(r)}_k(u)$**:
   `SimpleGraph.matchingCliqueBound`, definitional / boundary / monotonicity / shift lemmas, and
   the containment extraction lemmas
   `SimpleGraph.cliqueUnion_two_isContained_of_not_cliqueUnion_compl` and
   `SimpleGraph.cliqueUnion_two_isContained_induce_of_not_cliqueUnion_compl`.
4. **Concrete `[Nontrivial]` separation witnesses**:
   `SimpleGraph.exists_nontrivial_cliqueMatching_witness` evaluates $R(2 K_2, 2 K_4) = 9$,
   $R(3 K_2, 2 K_4) = 11$ (strict large-matching branch with positive/negative `IsEdgeRamsey₂`
   separation on `Fin 11` and `Fin 10`), $R(2 K_2, 3 K_4) = 13$ (strict small-matching branch),
   and `matchingCliqueBound 4 1 11 = 3`, `matchingCliqueBound 4 2 13 = 2`.

## Main declarations

- `SimpleGraph.indepNum_cliqueUnion_const`
- `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const`,
  `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_lt`,
  `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_le`,
  `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_ge`,
  `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_four_succ`
- `SimpleGraph.matchingCliqueBound`, `SimpleGraph.matchingCliqueBound_def`,
  `SimpleGraph.matchingCliqueBound_zero`, `SimpleGraph.matchingCliqueBound_mul_succ`,
  `SimpleGraph.matchingCliqueBound_of_lt`, `SimpleGraph.matchingCliqueBound_of_le`,
  `SimpleGraph.matchingCliqueBound_of_ge`, `SimpleGraph.matchingCliqueBound_mono`,
  `SimpleGraph.matchingCliqueBound_sub_shift`, `SimpleGraph.matchingCliqueBound_sub_le_sub`,
  `SimpleGraph.matchingCliqueBound_sub_le_succ`, `SimpleGraph.matchingCliqueBound_succ_le_sub`,
  `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_le_of_le_matchingCliqueBound`,
  `SimpleGraph.cliqueUnion_two_isContained_of_not_cliqueUnion_compl`,
  `SimpleGraph.cliqueUnion_two_isContained_induce_of_not_cliqueUnion_compl`
- `SimpleGraph.exists_nontrivial_cliqueMatching_witness`

## References

* Krit Kanopthamakun, Panupong Vichitkunakorn, *Ramsey numbers of connected 4-clique matchings*,
  arXiv:2306.08412 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Exact Formula for `R(m K_2, s K_r)` and Matching-Extraction Bound `f^{(r)}_k(u)` -/

section MatchingCliqueUnion

/-- The independence number of `s` disjoint copies of `K_r` (`1 ≤ r`) equals `s`. -/
theorem indepNum_cliqueUnion_const {s r : ℕ} (hr : 1 ≤ r) :
    (cliqueUnion (fun _ : Fin s ↦ r)).indepNum = s := by
  classical
  let G := cliqueUnion (fun _ : Fin s ↦ r)
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    let φ : I → Fin s := fun x ↦ x.val.1
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      by_contra hne
      have hx_ne : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
      exact hI.isIndepSet x.property y.property hx_ne (cliqueUnion_adj.mpr ⟨hx_ne, hxy⟩)
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe, Fintype.card_fin] at hcard; rw [← hI.card_eq]; exact hcard
  · let f : Fin s → Σ _ : Fin s, Fin r := fun i ↦ ⟨i, ⟨0, hr⟩⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ congrArg Sigma.fst h
    let I : Finset (Σ _ : Fin s, Fin r) := Finset.univ.image f
    have hI_ind : G.IsIndepSet (I : Set (Σ _ : Fin s, Fin r)) := fun _ hx _ hy _ hadj ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, -, rfl⟩
      have hij := (cliqueUnion_adj.mp hadj).2; dsimp only [f] at hij; subst hij
      exact (cliqueUnion_adj.mp hadj).1 rfl
    have hI_card : I.card = s := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    exact (le_of_eq hI_card.symm).trans hI_ind.card_le_indepNum

private lemma exists_contiguous_bin_map :
    ∀ (k s : ℕ) (c : Fin k → ℕ), (∀ i : Fin k, c i ≤ s) →
      ∃ ψ : Fin (∑ i : Fin k, c i) → Σ i : Fin k, Fin (c i),
        Function.Injective ψ ∧
        ∀ t₁ t₂ : Fin (∑ i : Fin k, c i), t₁ ≠ t₂ → t₁.val % s = t₂.val % s →
          (ψ t₁).1 ≠ (ψ t₂).1
  | 0, _, _, _ =>
    ⟨fun t ↦ Fin.elim0 (t.cast (by simp)), fun t ↦ Fin.elim0 (t.cast (by simp)),
      fun t ↦ Fin.elim0 (t.cast (by simp))⟩
  | k + 1, s, c, hc => by
    let c' : Fin k → ℕ := fun i ↦ c i.castSucc
    obtain ⟨ψ', hψ'_inj, hψ'_mod⟩ := exists_contiguous_bin_map k s c' (fun i ↦ hc i.castSucc)
    have hsum : ∑ i : Fin (k + 1), c i = (∑ i : Fin k, c' i) + c (Fin.last k) :=
      Fin.sum_univ_castSucc c
    let ψ : Fin (∑ i : Fin (k + 1), c i) → Σ i : Fin (k + 1), Fin (c i) := fun t ↦
      if ht : t.val < ∑ i : Fin k, c' i then let res := ψ' ⟨t.val, ht⟩; ⟨res.1.castSucc, res.2⟩
      else ⟨Fin.last k, ⟨t.val - ∑ i : Fin k, c' i, by have ht_lt := t.isLt; omega⟩⟩
    refine ⟨ψ, ?_, ?_⟩
    · intro t₁ t₂ hEq
      by_cases h1 : t₁.val < ∑ i : Fin k, c' i <;> by_cases h2 : t₂.val < ∑ i : Fin k, c' i
      · simp only [ψ, h1, h2, ↓reduceDIte] at hEq
        rcases hq1 : ψ' ⟨t₁.val, h1⟩ with ⟨i₁, x₁⟩
        rcases hq2 : ψ' ⟨t₂.val, h2⟩ with ⟨i₂, x₂⟩
        rw [hq1, hq2] at hEq
        have hi : i₁ = i₂ := Fin.castSucc_injective k (congrArg Sigma.fst hEq); subst hi
        have hx : x₁ = x₂ := Fin.ext (by
          rcases Sigma.mk.inj_iff.mp hEq with ⟨_, hsnd⟩; exact congrArg Fin.val (eq_of_heq hsnd))
        subst hx
        have hfin : (⟨t₁.val, h1⟩ : Fin (∑ i : Fin k, c' i)) = ⟨t₂.val, h2⟩ :=
          hψ'_inj (hq1.trans hq2.symm)
        exact Fin.ext (congrArg (Fin.val : Fin (∑ i : Fin k, c' i) → ℕ) hfin)
      · simp only [ψ, h1, h2, ↓reduceDIte] at hEq
        exact False.elim (Fin.castSucc_ne_last _ (congrArg Sigma.fst hEq))
      · simp only [ψ, h1, h2, ↓reduceDIte] at hEq
        exact False.elim ((Fin.castSucc_ne_last _).symm (congrArg Sigma.fst hEq))
      · simp only [ψ, h1, h2, ↓reduceDIte] at hEq
        have h2nd : t₁.val - ∑ i : Fin k, c' i = t₂.val - ∑ i : Fin k, c' i := by
          rcases Sigma.mk.inj_iff.mp hEq with ⟨_, hsnd⟩; exact congrArg Fin.val (eq_of_heq hsnd)
        exact Fin.ext (by omega)
    · intro t₁ t₂ hne hmod
      by_cases h1 : t₁.val < ∑ i : Fin k, c' i <;> by_cases h2 : t₂.val < ∑ i : Fin k, c' i
      · simp only [ψ, h1, h2, ↓reduceDIte]
        have hne' : (⟨t₁.val, h1⟩ : Fin (∑ i : Fin k, c' i)) ≠ ⟨t₂.val, h2⟩ :=
          fun (h : (⟨t₁.val, h1⟩ : Fin (∑ i : Fin k, c' i)) = ⟨t₂.val, h2⟩) ↦
            hne (Fin.ext (congrArg (Fin.val : Fin (∑ i : Fin k, c' i) → ℕ) h))
        exact fun hEq ↦ hψ'_mod ⟨t₁.val, h1⟩ ⟨t₂.val, h2⟩ hne' hmod (Fin.castSucc_injective k hEq)
      · simp only [ψ, h1, h2, ↓reduceDIte]; exact Fin.castSucc_ne_last _
      · simp only [ψ, h1, h2, ↓reduceDIte]; exact (Fin.castSucc_ne_last _).symm
      · exfalso
        have hlt1 : t₁.val < (∑ i : Fin k, c' i) + s := by
          have := t₁.isLt; have := hc (Fin.last k); omega
        have hlt2 : t₂.val < (∑ i : Fin k, c' i) + s := by
          have := t₂.isLt; have := hc (Fin.last k); omega
        have hnot_eq : t₁.val ≠ t₂.val := fun h ↦ hne (Fin.ext h)
        wlog hlt12 : t₁.val < t₂.val generalizing t₁ t₂
        · exact this t₂ t₁ hne.symm hmod.symm h2 h1 hlt2 hlt1 hnot_eq.symm (by omega)
        have hdiv1 := Nat.div_add_mod t₁.val s; have hdiv2 := Nat.div_add_mod t₂.val s
        have hdiv_lt : t₁.val / s < t₂.val / s := by
          by_contra! hle; have := Nat.mul_le_mul_left s hle; omega
        have hmul := Nat.mul_le_mul_left s (by omega : t₁.val / s + 1 ≤ t₂.val / s)
        rw [Nat.mul_add, Nat.mul_one] at hmul; omega

private lemma exists_transversal_packing {ι : Type*} [Fintype ι] {r s : ℕ} {n : ι → ℕ}
    (hs : 1 ≤ s) (hsum : r * s ≤ ∑ i : ι, min (n i) s) :
    ∃ φ : Fin s × Fin r → Σ i : ι, Fin (n i),
      Function.Injective φ ∧ ∀ j : Fin s, ∀ a b : Fin r, a ≠ b → (φ (j, a)).1 ≠ (φ (j, b)).1 := by
  let k := Fintype.card ι; let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let c : Fin k → ℕ := fun i ↦ min (n (e i)) s
  have hsum' : r * s ≤ ∑ i : Fin k, c i := by rwa [Equiv.sum_comp e (fun x ↦ min (n x) s)]
  obtain ⟨ψ, hψ_inj, hψ_mod⟩ := exists_contiguous_bin_map k s c (fun i ↦ min_le_right _ _)
  let idx : Fin s × Fin r → Fin (∑ i : Fin k, c i) := fun ⟨j, a⟩ ↦
    ⟨a.val * s + j.val, by
      have hmul : (a.val + 1) * s ≤ r * s := Nat.mul_le_mul_right s a.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul; have hj := j.isLt; omega⟩
  have hidx_inj : Function.Injective idx := by
    rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ hEq
    have hv := congrArg Fin.val hEq; dsimp only [idx] at hv
    have hdiv : ∀ (j : Fin s) (a : Fin r),
        (a.val * s + j.val) / s = a.val ∧ (a.val * s + j.val) % s = j.val := fun j a ↦
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt j.isLt, zero_add],
       by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]⟩
    exact Prod.ext (Fin.ext (by rw [← (hdiv j₁ a₁).2, ← (hdiv j₂ a₂).2, hv]))
      (Fin.ext (by rw [← (hdiv j₁ a₁).1, ← (hdiv j₂ a₂).1, hv]))
  let φ : Fin s × Fin r → Σ i : ι, Fin (n i) := fun p ↦
    let q := ψ (idx p); ⟨e q.1, ⟨q.2.val, lt_of_lt_of_le q.2.isLt (min_le_left _ _)⟩⟩
  refine ⟨φ, ?_, ?_⟩
  · intro p₁ p₂ hEq
    rcases hq1 : ψ (idx p₁) with ⟨i₁, x₁⟩; rcases hq2 : ψ (idx p₂) with ⟨i₂, x₂⟩
    dsimp only [φ] at hEq; rw [hq1, hq2] at hEq
    have hi : i₁ = i₂ := e.injective (congrArg Sigma.fst hEq); subst hi
    have hx : x₁ = x₂ := Fin.ext (by
      rcases Sigma.mk.inj_iff.mp hEq with ⟨_, hsnd⟩
      simpa using congrArg Fin.val (eq_of_heq hsnd))
    subst hx; exact hidx_inj (hψ_inj (hq1.trans hq2.symm))
  · intro j a b hab
    have hne : idx (j, a) ≠ idx (j, b) := fun (h : idx (j, a) = idx (j, b)) ↦ by
      have hp : (j, a) = (j, b) := hidx_inj h; exact hab (congrArg Prod.snd hp)
    have hmod : (idx (j, a)).val % s = (idx (j, b)).val % s := by
      dsimp only [idx]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt,
        Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    exact fun hEq ↦ hψ_mod (idx (j, a)) (idx (j, b)) hne hmod (e.injective hEq)

/-- Exact Ramsey number of an `m`-edge matching versus `s` disjoint `r`-cliques (`1 ≤ m`,
`1 ≤ s`, `2 ≤ r`):
$$R(m K_2, s K_r) = \max\bigl((r - 1)s + 2m - 1,\; rs + m - 1\bigr).$$ -/
theorem edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const {m s r : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hr : 2 ≤ r) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2)) (cliqueUnion (fun _ : Fin s ↦ r)) =
      max ((r - 1) * s + 2 * m - 1) (r * s + m - 1) := by
  classical
  let G := cliqueUnion (fun _ : Fin s ↦ r)
  have : Nonempty (Σ _ : Fin s, Fin r) := ⟨⟨⟨0, hs⟩, ⟨0, by omega⟩⟩⟩
  have hdeg : ∀ v : Σ _ : Fin s, Fin r, ∃ w : Σ _ : Fin s, Fin r, G.Adj v w := fun ⟨j, a⟩ ↦ by
    let b : Fin r := ⟨if a.val = 0 then 1 else 0, by split_ifs <;> omega⟩
    exact ⟨⟨j, b⟩, cliqueUnion_adj_mk_self.mpr fun h ↦ by
      have := congrArg Fin.val h; dsimp only [b] at this; split_ifs at this <;> omega⟩
  have hcardV : Fintype.card (Σ _ : Fin s, Fin r) = r * s := by
    rw [card_cliqueUnion_verts, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm]
  have hindep : G.indepNum = s := indepNum_cliqueUnion_const (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty (Σ _ : Fin s, Fin r)›; obtain ⟨w₀, hvw₀⟩ := hdeg v₀
  have hlb1 : (r - 1) * s + 2 * m - 1 ≤
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2)) G := by
    have h := le_edgeRamseyNumber₂_cliqueUnion_two_sub_indepNum (G := G) hm ⟨v₀, w₀, hvw₀⟩
    rw [hcardV, hindep] at h
    have hsub : r * s - s = (r - 1) * s := by
      cases r with | zero => omega | succ r' => simp [Nat.add_mul]
    have hs_le : s ≤ r * s := Nat.le_mul_of_pos_left s (by omega); omega
  have hlb2 : r * s + m - 1 ≤ edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2)) G := by
    have h := le_edgeRamseyNumber₂_cliqueUnion_two_add_sub_one (G := G) hm hdeg; rwa [hcardV] at h
  refine le_antisymm ?_ (max_le hlb1 hlb2)
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  set N := max ((r - 1) * s + 2 * m - 1) (r * s + m - 1)
  intro F; by_cases hF : cliqueUnion (fun _ : Fin m ↦ 2) ⊑ F
  · exact Or.inl hF
  · refine Or.inr ?_
    obtain ⟨S, hodd, hTB1, hTB2⟩ := exists_tutteBerge_oddComponents F hm hF
    let H := F.induce (Sᶜ : Set (Fin N))
    let k := Fintype.card H.ConnectedComponent; let σ := S.card
    let n : H.ConnectedComponent → ℕ := fun C ↦ C.supp.ncard
    change σ + ∑ C : H.ConnectedComponent, (n C - 1) / 2 ≤ m - 1 at hTB1
    simp only [Fintype.card_fin] at hTB2; change N + σ ≤ 2 * m - 2 + k at hTB2
    have hsum_n : ∑ C : H.ConnectedComponent, n C = N - σ := by
      rw [H.sum_connectedComponent_ncard_supp, Nat.card_coe_set_eq, ← Finset.coe_compl,
        Set.ncard_coe_finset, Finset.card_compl, Fintype.card_fin]
    let B_big : Finset H.ConnectedComponent := Finset.univ.filter fun C ↦ s ≤ n C
    let B_small : Finset H.ConnectedComponent := Finset.univ.filter fun C ↦ n C < s
    have hnot_big : Finset.univ.filter (fun C : H.ConnectedComponent ↦ ¬ s ≤ n C) = B_small := by
      ext C; simp [B_small]
    have hsum_min :
        ∑ C : H.ConnectedComponent, min (n C) s = B_big.card * s + ∑ C ∈ B_small, n C := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun C : H.ConnectedComponent ↦ s ≤ n C) (f := fun C ↦ min (n C) s)).symm
      have hB_big : ∑ C ∈ B_big, min (n C) s = B_big.card * s := by
        calc ∑ C ∈ B_big, min (n C) s = ∑ _ ∈ B_big, s :=
              Finset.sum_congr rfl fun C hC ↦ min_eq_right (Finset.mem_filter.mp hC).2
          _ = B_big.card * s := by rw [Finset.sum_const, smul_eq_mul]
      have hB_small : ∑ C ∈ B_small, min (n C) s = ∑ C ∈ B_small, n C :=
        Finset.sum_congr rfl fun C hC ↦ min_eq_left (Finset.mem_filter.mp hC).2.le
      rw [hsplit, hnot_big, hB_big, hB_small]
    have hk_split : B_big.card + B_small.card = k := by
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun C : H.ConnectedComponent ↦ s ≤ n C)
      rwa [hnot_big, Finset.card_univ] at hpart
    have hpack_sum : r * s ≤ ∑ C : H.ConnectedComponent, min (n C) s := by
      rw [hsum_min]; by_cases hks : B_big.card = 0
      · have hB_small_univ : B_small = Finset.univ := by
          ext C; simp only [B_small, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_contra! hle
          have hmem : C ∈ B_big := Finset.mem_filter.mpr ⟨Finset.mem_univ C, hle⟩
          have hpos := Finset.card_pos.mpr ⟨C, hmem⟩; omega
        rw [hks, zero_mul, zero_add, hB_small_univ, hsum_n]
        have hN_ge2 : r * s + m - 1 ≤ N := le_max_right _ _
        have hσ_le_N : σ ≤ N := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
        omega
      · have hk_pos : 1 ≤ B_big.card := Nat.one_le_iff_ne_zero.mpr hks
        have hN_ge1 : (r - 1) * s + 2 * m - 1 ≤ N := le_max_left _ _
        have hsmall_le : B_small.card ≤ ∑ C ∈ B_small, n C := by
          calc B_small.card = ∑ _ ∈ B_small, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ C ∈ B_small, n C := Finset.sum_le_sum fun C _ ↦ (hodd C).pos
        have hmul : B_big.card + s ≤ B_big.card * s + 1 := by
          have : (0 : ℤ) ≤ ((B_big.card : ℤ) - 1) * ((s : ℤ) - 1) :=
            mul_nonneg (by omega) (by omega)
          exact_mod_cast (by linarith : (B_big.card : ℤ) + s ≤ B_big.card * s + 1)
        have hr_eq : (r - 1) * s + s = r * s := by
          cases r with | zero => omega | succ r' => simp [Nat.add_mul]
        omega
    obtain ⟨φ, hφ_inj, hφ_diff⟩ := exists_transversal_packing hs hpack_sum
    let ψ : ∀ C : H.ConnectedComponent, Fin (n C) ≃ C.supp := fun C ↦
      (Equiv.cast (congrArg Fin (by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]))).trans
        (Fintype.equivFin C.supp).symm
    let fH : (Σ _ : Fin s, Fin r) → (Sᶜ : Set (Fin N)) := fun u ↦
      (ψ (φ (u.1, u.2)).1 (φ (u.1, u.2)).2).val
    let f : (Σ _ : Fin s, Fin r) → Fin N := fun u ↦ (fH u).val
    have hf_inj : Function.Injective f := fun ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ hEq ↦ by
      have hsub0 : (ψ (φ (j₁, a₁)).1 (φ (j₁, a₁)).2).val =
          (ψ (φ (j₂, a₂)).1 (φ (j₂, a₂)).2).val := Subtype.ext hEq
      have h1 := (ψ (φ (j₁, a₁)).1 (φ (j₁, a₁)).2).property
      have h2 := (ψ (φ (j₂, a₂)).1 (φ (j₂, a₂)).2).property
      have hcomp : (φ (j₁, a₁)).1 = (φ (j₂, a₂)).1 :=
        ConnectedComponent.eq_of_common_vertex h1 (hsub0 ▸ h2)
      rcases hq1 : φ (j₁, a₁) with ⟨C₁, x₁⟩; rcases hq2 : φ (j₂, a₂) with ⟨C₂, x₂⟩
      have hC : C₁ = C₂ := by simpa only [hq1, hq2] using hcomp
      subst hC
      have hsub' : (ψ C₁ x₁).val = (ψ C₁ x₂).val := Subtype.ext (by
        change f ⟨j₁, a₁⟩ = f ⟨j₂, a₂⟩ at hEq
        dsimp only [f, fH] at hEq; rw [hq1, hq2] at hEq; exact hEq)
      have hx : x₁ = x₂ := (ψ C₁).injective (Subtype.ext hsub')
      subst hx; rcases Prod.ext_iff.mp (hφ_inj (hq1.trans hq2.symm)) with ⟨rfl, rfl⟩; rfl
    refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩⟩
    rcases u with ⟨j₁, a₁⟩; rcases v with ⟨j₂, a₂⟩; rcases cliqueUnion_adj.mp huv with ⟨hne, rfl⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg (Sigma.mk j₁) h)
    refine (F.compl_adj (f ⟨j₁, a₁⟩) (f ⟨j₁, a₂⟩)).mpr ⟨hf_inj.ne hne, fun hadjF ↦ ?_⟩
    have hadjH : H.Adj (fH ⟨j₁, a₁⟩) (fH ⟨j₁, a₂⟩) := hadjF
    have hmk1 : H.connectedComponentMk (fH ⟨j₁, a₁⟩) = (φ (j₁, a₁)).1 :=
      (ConnectedComponent.mem_supp_iff _ _).mp (ψ (φ (j₁, a₁)).1 (φ (j₁, a₁)).2).property
    have hmk2 : H.connectedComponentMk (fH ⟨j₁, a₂⟩) = (φ (j₁, a₂)).1 :=
      (ConnectedComponent.mem_supp_iff _ _).mp (ψ (φ (j₁, a₂)).1 (φ (j₁, a₂)).2).property
    exact hφ_diff j₁ a₁ a₂ ha_ne (hmk1.symm.trans ((ConnectedComponent.sound hadjH.reachable).trans
      hmk2))

/-- Piecewise specialization of `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const`
in the strict small-matching regime `m < s` (`1 ≤ m`, `2 ≤ r`). -/
theorem edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_lt {m s r : ℕ}
    (hm : 1 ≤ m) (hr : 2 ≤ r) (hms : m < s) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2)) (cliqueUnion (fun _ : Fin s ↦ r)) =
      r * s + m - 1 := by
  rw [edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const hm (by omega) hr]
  have hle : (r - 1) * s + 2 * m - 1 ≤ r * s + m - 1 := by
    cases r with | zero => omega | succ r' => simp [Nat.add_mul]; omega
  exact max_eq_right hle

/-- Piecewise specialization of `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const`
in the small-matching regime `m ≤ s` (`1 ≤ m`, `1 ≤ s`, `2 ≤ r`). -/
theorem edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_le {m s r : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hr : 2 ≤ r) (hms : m ≤ s) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2)) (cliqueUnion (fun _ : Fin s ↦ r)) =
      r * s + m - 1 := by
  rw [edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const hm hs hr]
  have hle : (r - 1) * s + 2 * m - 1 ≤ r * s + m - 1 := by
    cases r with | zero => omega | succ r' => simp [Nat.add_mul]; omega
  exact max_eq_right hle

/-- Piecewise specialization of `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const`
in the large-matching regime `s ≤ m` (`1 ≤ m`, `1 ≤ s`, `2 ≤ r`). -/
theorem edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_ge {m s r : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hr : 2 ≤ r) (hsm : s ≤ m) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2)) (cliqueUnion (fun _ : Fin s ↦ r)) =
      (r - 1) * s + 2 * m - 1 := by
  rw [edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const hm hs hr]
  have hle : r * s + m - 1 ≤ (r - 1) * s + 2 * m - 1 := by
    cases r with | zero => omega | succ r' => simp [Nat.add_mul]; omega
  exact max_eq_left hle

/-- Exact evaluation of `R(m K_2, (k + 1) K_4)` for all `1 ≤ m` and `k : ℕ`:
`max (3 * k + 2 * m + 2) (4 * k + m + 3)`. -/
theorem edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_four_succ {m k : ℕ} (hm : 1 ≤ m) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2))
      (cliqueUnion (fun _ : Fin (k + 1) ↦ 4)) =
      max (3 * k + 2 * m + 2) (4 * k + m + 3) := by
  rw [edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const hm (Nat.succ_pos k) (by decide)]
  congr 1 <;> omega

/-- Matching-extraction bound $f^{(r)}_k(u)$: the largest matching size `m` forced on `u` vertices
when the complement graph avoids `(k + 1) K_r` (`2 ≤ r`), equal to `0` for `u < r * (k + 1)`,
`u - r * (k + 1) + 1` for `r * (k + 1) ≤ u ≤ r * (k + 1) + k`, and
`(u - (r - 1) * (k + 1) + 1) / 2` for `r * (k + 1) + k < u`. -/
def matchingCliqueBound (r k u : ℕ) : ℕ :=
  if u < r * (k + 1) then 0
  else if u ≤ r * (k + 1) + k then u - r * (k + 1) + 1
  else (u - (r - 1) * (k + 1) + 1) / 2

/-- Definitional unfolding of `SimpleGraph.matchingCliqueBound`. -/
theorem matchingCliqueBound_def (r k u : ℕ) :
    matchingCliqueBound r k u =
      if u < r * (k + 1) then 0
      else if u ≤ r * (k + 1) + k then u - r * (k + 1) + 1
      else (u - (r - 1) * (k + 1) + 1) / 2 := by
  unfold matchingCliqueBound
  rfl

@[simp]
theorem matchingCliqueBound_zero {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    matchingCliqueBound r k 0 = 0 := by
  have hpos : 0 < r * (k + 1) := Nat.mul_pos hr (Nat.succ_pos k)
  simp [matchingCliqueBound_def, hpos]

@[simp]
theorem matchingCliqueBound_mul_succ (r k : ℕ) :
    matchingCliqueBound r k (r * (k + 1)) = 1 := by
  simp [matchingCliqueBound_def]

/-- Below the threshold `r * (k + 1)`, `SimpleGraph.matchingCliqueBound r k u` vanishes. -/
theorem matchingCliqueBound_of_lt {r k u : ℕ} (h : u < r * (k + 1)) :
    matchingCliqueBound r k u = 0 := by
  simp [matchingCliqueBound_def, h]

/-- In the linear transition band `r * (k + 1) ≤ u ≤ r * (k + 1) + k`,
`SimpleGraph.matchingCliqueBound r k u = u - r * (k + 1) + 1`. -/
theorem matchingCliqueBound_of_le {r k u : ℕ} (h1 : r * (k + 1) ≤ u) (h2 : u ≤ r * (k + 1) + k) :
    matchingCliqueBound r k u = u - r * (k + 1) + 1 := by
  rw [matchingCliqueBound_def]; split_ifs <;> omega

/-- Above the linear transition band (`1 ≤ r`, `r * (k + 1) + k ≤ u`),
`SimpleGraph.matchingCliqueBound r k u = (u - (r - 1) * (k + 1) + 1) / 2`. -/
theorem matchingCliqueBound_of_ge {r k u : ℕ} (hr : 1 ≤ r) (h : r * (k + 1) + k ≤ u) :
    matchingCliqueBound r k u = (u - (r - 1) * (k + 1) + 1) / 2 := by
  have hmul : r * (k + 1) = (r - 1) * (k + 1) + (k + 1) := by
    cases r with | zero => omega | succ r' => simp [Nat.add_mul]
  rw [matchingCliqueBound_def]; split_ifs <;> omega

/-- Monotonicity of `SimpleGraph.matchingCliqueBound r k` in `u` whenever `1 ≤ r`. -/
theorem matchingCliqueBound_mono {r k u₁ u₂ : ℕ} (hr : 1 ≤ r) (h : u₁ ≤ u₂) :
    matchingCliqueBound r k u₁ ≤ matchingCliqueBound r k u₂ := by
  have hmul : r * (k + 1) = (r - 1) * (k + 1) + (k + 1) := by
    cases r with | zero => omega | succ r' => simp [Nat.add_mul]
  rw [matchingCliqueBound_def, matchingCliqueBound_def]; split_ifs <;> omega

/-- Exact downward shift law for `SimpleGraph.matchingCliqueBound` in the quadratic/halving
regime: whenever `1 ≤ r` and `r * (k + 1) + k + 2 * c ≤ u`, subtracting `2 * c` from `u` shifts
`matchingCliqueBound r k u` down by `c`. -/
theorem matchingCliqueBound_sub_shift {r k u c : ℕ} (hr : 1 ≤ r)
    (hu : r * (k + 1) + k + 2 * c ≤ u) :
    matchingCliqueBound r k (u - 2 * c) = matchingCliqueBound r k u - c := by
  have hmul : r * (k + 1) = (r - 1) * (k + 1) + (k + 1) := by
    cases r with | zero => omega | succ r' => simp [Nat.add_mul]
  rw [matchingCliqueBound_of_ge hr (by omega), matchingCliqueBound_of_ge hr (by omega)]; omega

/-- Global `1`-Lipschitz lower shift inequality for `SimpleGraph.matchingCliqueBound`:
`matchingCliqueBound r k u - c ≤ matchingCliqueBound r k (u - c)` for `1 ≤ r`. -/
theorem matchingCliqueBound_sub_le_sub {r k u c : ℕ} (hr : 1 ≤ r) :
    matchingCliqueBound r k u - c ≤ matchingCliqueBound r k (u - c) := by
  have hmul : r * (k + 1) = (r - 1) * (k + 1) + (k + 1) := by
    cases r with | zero => omega | succ r' => simp [Nat.add_mul]
  rw [matchingCliqueBound_def, matchingCliqueBound_def]; split_ifs <;> omega

/-- Shifting `k` upward by `1` while adding `r` to the vertex count never decreases
`SimpleGraph.matchingCliqueBound`. -/
theorem matchingCliqueBound_sub_le_succ {r k u : ℕ} :
    matchingCliqueBound r k (u - r) ≤ matchingCliqueBound r (k + 1) u := by
  rw [matchingCliqueBound_def, matchingCliqueBound_def]
  cases r with
  | zero => simp only [zero_mul, Nat.sub_zero, zero_add]; split_ifs <;> omega
  | succ r' =>
    have hmul_rk : (r' + 1) * (k + 1 + 1) = (r' + 1) * (k + 1) + (r' + 1) := by ring
    have hmul : (r' + 1) * (k + 1 + 1) = r' * (k + 1 + 1) + (k + 1 + 1) := by ring
    have hmul' : r' * (k + 1 + 1) = r' * (k + 1) + r' := by ring
    simp only [Nat.succ_sub_one] at *; split_ifs <;> omega

/-- Decreasing `k + 1` to `k` while subtracting `r - 1` from `u` bounds
`SimpleGraph.matchingCliqueBound r (k + 1) u` from above (`1 ≤ r`). -/
theorem matchingCliqueBound_succ_le_sub {r k u : ℕ} (hr : 1 ≤ r) :
    matchingCliqueBound r (k + 1) u ≤ matchingCliqueBound r k (u - (r - 1)) := by
  have hmul_rk : r * (k + 1 + 1) = r * (k + 1) + r := by ring
  have hmul1 : r * (k + 1) = (r - 1) * (k + 1) + (k + 1) := by
    cases r with | zero => omega | succ r' => simp [Nat.add_mul]
  have hmul2 : (r - 1) * (k + 1 + 1) = (r - 1) * (k + 1) + (r - 1) := by ring
  have hmul3 : r * (k + 1 + 1) = (r - 1) * (k + 1 + 1) + (k + 1 + 1) := by
    cases r with | zero => omega | succ r' => simp [Nat.add_mul]
  rw [matchingCliqueBound_def, matchingCliqueBound_def]; split_ifs <;> omega

/-- Any `1 ≤ m ≤ matchingCliqueBound r k u` (`2 ≤ r`) ensures `R(m K_2, (k + 1) K_r) ≤ u`. -/
theorem edgeRamseyNumber₂_cliqueUnion_two_le_of_le_matchingCliqueBound {r k m u : ℕ}
    (hr : 2 ≤ r) (hm : 1 ≤ m) (h : m ≤ matchingCliqueBound r k u) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 2))
      (cliqueUnion (fun _ : Fin (k + 1) ↦ r)) ≤ u := by
  rw [edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const hm (Nat.succ_pos k) hr,
    Nat.succ_eq_add_one]
  have hmul : r * (k + 1) = (r - 1) * (k + 1) + (k + 1) := by
    cases r with | zero => omega | succ r' => simp [Nat.add_mul]
  rw [matchingCliqueBound_def] at h
  split_ifs at h <;> [omega; exact max_le (by omega) (by omega); exact max_le (by omega) (by omega)]

/-- Extraction lemma from `R(m K_2, (k + 1) K_r)`: if `Gᶜ` avoids `(k + 1) K_r` (`2 ≤ r`), then
`G` contains a matching of size `matchingCliqueBound r k (Fintype.card V)`. -/
theorem cliqueUnion_two_isContained_of_not_cliqueUnion_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k r : ℕ} (hr : 2 ≤ r)
    (hG : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ r) ⊑ Gᶜ) :
    cliqueUnion (fun _ : Fin (matchingCliqueBound r k (Fintype.card V)) ↦ 2) ⊑ G := by
  by_cases hm : matchingCliqueBound r k (Fintype.card V) = 0
  · rw [hm]; exact cliqueUnion_two_isContained_zero G
  · have hm1 : 1 ≤ matchingCliqueBound r k (Fintype.card V) := Nat.one_le_iff_ne_zero.mpr hm
    have hle : edgeRamseyNumber₂
        (cliqueUnion (fun _ : Fin (matchingCliqueBound r k (Fintype.card V)) ↦ 2))
        (cliqueUnion (fun _ : Fin (k + 1) ↦ r)) ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card]
      exact edgeRamseyNumber₂_cliqueUnion_two_le_of_le_matchingCliqueBound hr hm1 le_rfl
    exact (isContained_or_compl_of_edgeRamseyNumber₂_le hle).resolve_right hG

/-- Induced-subgraph form of `SimpleGraph.cliqueUnion_two_isContained_of_not_cliqueUnion_compl`:
if `Gᶜ` avoids `(k + 1) K_r` (`2 ≤ r`), then for any finset `S : Finset V`, `G.induce (S : Set V)`
contains a matching of size `matchingCliqueBound r k S.card`. -/
theorem cliqueUnion_two_isContained_induce_of_not_cliqueUnion_compl {V : Type*}
    {G : SimpleGraph V} {k r : ℕ} {S : Finset V} (hr : 2 ≤ r)
    (hG : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ r) ⊑ Gᶜ) :
    cliqueUnion (fun _ : Fin (matchingCliqueBound r k S.card) ↦ 2) ⊑ G.induce (S : Set V) := by
  have hGc : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ r) ⊑ (G.induce (S : Set V))ᶜ := by
    intro h
    have hcompl : (G.induce (S : Set V))ᶜ = Gᶜ.induce (S : Set V) := by
      ext ⟨x, hx⟩ ⟨y, hy⟩; simp [compl_adj]
    rw [hcompl] at h; exact hG (h.trans (Copy.induce Gᶜ (S : Set V)).isContained)
  have hcard : Fintype.card (S : Set V) = S.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [← hcard]; exact cliqueUnion_two_isContained_of_not_cliqueUnion_compl hr hGc

end MatchingCliqueUnion

/-! ### 2. Concrete `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for matching vs. clique-union Ramsey numbers: evaluates
`R(2 K_2, 2 K_4) = 9`, `R(3 K_2, 2 K_4) = 11` (strict large-matching branch with positive and
negative `IsEdgeRamsey₂` threshold separation on `Fin 11` and `Fin 10`), `R(2 K_2, 3 K_4) = 13`
(strict small-matching branch), and matching-extraction evaluations
`matchingCliqueBound 4 1 11 = 3` and `matchingCliqueBound 4 2 13 = 2`. -/
theorem exists_nontrivial_cliqueMatching_witness :
    Nontrivial (Σ _ : Fin 2, Fin 4) ∧
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 2))
        (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 9 ∧
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 3 ↦ 2))
        (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 11 ∧
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 2))
        (cliqueUnion (fun _ : Fin 3 ↦ 4)) = 13 ∧
      (⊤ : SimpleGraph (Fin 11)).IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin 3 ↦ 2))
        (cliqueUnion (fun _ : Fin 2 ↦ 4)) ∧
      ¬ (⊤ : SimpleGraph (Fin 10)).IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin 3 ↦ 2))
        (cliqueUnion (fun _ : Fin 2 ↦ 4)) ∧
      matchingCliqueBound 4 1 11 = 3 ∧
      matchingCliqueBound 4 2 13 = 2 := by
  have h11 : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 3 ↦ 2))
      (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 11 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using
      edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_ge (m := 3) (s := 2) (r := 4)
        (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩, ?_, h11, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, max_self] using
      edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_four_succ (m := 2) (k := 1) (by decide)
  · simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using
      edgeRamseyNumber₂_cliqueUnion_two_cliqueUnion_const_of_lt (m := 2) (s := 3) (r := 4)
        (by decide) (by decide) (by decide)
  · rw [← edgeRamseyNumber₂_le_iff, h11]
  · intro h10; have hle := edgeRamseyNumber₂_le_iff.mpr h10; rw [h11] at hle; omega
  · simp [matchingCliqueBound_def]
  · simp [matchingCliqueBound_def]

end Witnesses

end SimpleGraph
