module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.RingTheory.SortableIdeal.CliqueWeight

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Chordal Edge Bounds and Pure Maximal Clique Bases for Sortable Graphs

Establishes the extremal edge bound for finite chordal simple graphs and proves that in the sorted
graph of any `d`-sortable finite exponent set `B` (`1 ≤ d`), every inclusion-maximal clique spans
the rational linear hull of `B` and has uniform cardinality `(sortedExpGraph B).cliqueNum`.

## Main declarations

- `SimpleGraph.exists_maximal_isClique_superset`
- `SimpleGraph.IsChordal.card_edgeFinset_add_choose_cliqueNum_le`
- `Finsupp.pos_of_isSortableExpFinset_nonempty`
- `Finsupp.IsSortableExpFinset.span_coe_rat_eq_of_maximal_isClique`
- `Finsupp.IsSortableExpFinset.card_eq_finrank_of_maximal_isClique`
- `Finsupp.IsSortableExpFinset.cliqueNum_sortedExpGraph_eq_finrank`
- `Finsupp.IsSortableExpFinset.card_eq_cliqueNum_of_maximal_isClique`

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 2. Pure maximal cliques and graded analytic spread of sortable ideals -/

namespace SimpleGraph

/-- Every clique in a finite simple graph extends to an inclusion-maximal clique. -/
lemma exists_maximal_isClique_superset {V : Type*} [Finite V] (G : SimpleGraph V)
    {S : Finset V} (hS : G.IsClique (S : Set V)) :
    ∃ C : Finset V, S ⊆ C ∧ Maximal G.IsClique (C : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let ℱ : Finset (Finset V) := Finset.univ.filter fun T ↦ S ⊆ T ∧ G.IsClique (T : Set V)
  obtain ⟨C, hC_mem, hC_max⟩ := ℱ.exists_max_image Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.Subset.rfl, hS⟩⟩
  obtain ⟨_, hSC, hC_cl⟩ := Finset.mem_filter.mp hC_mem
  refine ⟨C, hSC, hC_cl, fun T hT_cl hCT ↦ ?_⟩
  have hT_fin : T.Finite := Set.toFinite T
  let Tf : Finset V := hT_fin.toFinset
  have hTf_coe : (Tf : Set V) = T := hT_fin.coe_toFinset
  have hTf_mem : Tf ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun x hx ↦ hT_fin.mem_toFinset.mpr (hCT (hSC hx)), hTf_coe ▸ hT_cl⟩
  have heq : C = Tf := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ hT_fin.mem_toFinset.mpr (hCT hx)) (hC_max Tf hTf_mem)
  intro x hxT; rw [heq, hTf_coe]; exact hxT

private lemma card_edgeFinset_le_choose_two {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : H.edgeFinset.card ≤ (Fintype.card W).choose 2 := by
  classical
  rw [← Finset.card_univ, ← Finset.card_powersetCard 2 Finset.univ]
  let toFin : Sym2 W → Finset W := fun e ↦ Finset.univ.filter (· ∈ e)
  refine Finset.card_le_card_of_injOn toFin (fun e he ↦ ?_) (fun e₁ _ e₂ _ heq ↦ ?_)
  · rw [Finset.mem_coe, mem_edgeFinset] at he; induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at he
    rw [show toFin s(a, b) = {a, b} from by ext x; simp [toFin], Finset.mem_coe,
      Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair he.ne⟩
  · induction e₁ using Sym2.ind with | _ a₁ b₁ => induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    rw [Sym2.ext_iff]; intro x; have hx := Finset.ext_iff.mp heq x; simpa [toFin] using hx

private lemma card_edgeFinset_erase_simplicial {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
    H.edgeFinset.card =
      (H.neighborFinset v).card + (H.induce ({v}ᶜ : Set W)).edgeFinset.card := by
  classical
  let H' := H.induce ({v}ᶜ : Set W)
  rw [← Finset.card_filter_add_card_filter_not (fun e : Sym2 W ↦ v ∈ e)]
  congr 1
  · have heq : H.edgeFinset.filter (fun e ↦ v ∈ e) =
        (H.neighborFinset v).image (fun u ↦ s(v, u)) := by
      ext e; simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_image, mem_neighborFinset]
      induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, Sym2.mem_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, rfl | rfl⟩
        · exact ⟨b, hab, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨a, hab.symm, .inr ⟨rfl, rfl⟩⟩
      · rintro ⟨u, hvu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨hvu, .inl rfl⟩
        · exact ⟨hvu.symm, .inr rfl⟩
    rw [heq]; refine Finset.card_image_of_injective _ fun u₁ u₂ h ↦ ?_
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩; exacts [h2, h2.trans h1]
  · have heq : H.edgeFinset.filter (fun e ↦ v ∉ e) =
        H'.edgeFinset.image (Sym2.map Subtype.val) := by
      ext e; simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_image]
      induction e using Sym2.ind with | _ a b =>
      constructor
      · rintro ⟨hab, hnot⟩; rw [Sym2.mem_iff, not_or] at hnot
        exact ⟨s(⟨a, fun h ↦ hnot.1 (Set.mem_singleton_iff.mp h).symm⟩,
          ⟨b, fun h ↦ hnot.2 (Set.mem_singleton_iff.mp h).symm⟩), hab, rfl⟩
      · rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with | _ a' b' =>
        rw [mem_edgeSet] at he'
        have hs : s(a'.val, b'.val) = s(a, b) := heq
        rw [← hs]
        refine ⟨he', fun hmem ↦ ?_⟩
        rcases Sym2.mem_iff.mp hmem with h | h
        · exact a'.property (Set.mem_singleton_iff.mpr h.symm)
        · exact b'.property (Set.mem_singleton_iff.mpr h.symm)
    rw [heq]; exact Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

private lemma cliqueNum_induce_compl_eq_of_notMem {W : Type*} [Finite W] (H : SimpleGraph W)
    {C₀ : Finset W} (hC₀ : H.IsNClique H.cliqueNum C₀) {v : W} (hv : v ∉ C₀) :
    (H.induce ({v}ᶜ : Set W)).cliqueNum = H.cliqueNum := by
  let U : Set W := {v}ᶜ
  refine le_antisymm (H.cliqueNum_induce_le U) ?_
  let emb : ↥C₀ ↪ ↥U := ⟨fun x ↦ ⟨x.val, fun hx ↦ hv (Set.mem_singleton_iff.mp hx ▸ x.property)⟩,
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let C₀' : Finset ↥U := Finset.univ.map emb
  have hcl' : (H.induce U).IsClique (C₀' : Set ↥U) := by
    rintro a ha b hb hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact hC₀.isClique x.property y.property fun hxy ↦ hne (Subtype.ext hxy)
  have hcard' : C₀'.card = H.cliqueNum := by simp [C₀', hC₀.card_eq]
  exact hcard' ▸ hcl'.card_le_cliqueNum

private lemma card_edgeFinset_add_choose_cliqueNum_le_aux :
    ∀ (N : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = N → H.IsChordal →
      H.edgeFinset.card + H.cliqueNum.choose 2 ≤ (H.cliqueNum - 1) * N
  | 0, W, _, H, _, hN, _ => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hN
    obtain ⟨S, hS⟩ := H.exists_isNClique_cliqueNum
    have hω0 : H.cliqueNum = 0 := by
      rw [← hS.card_eq, Finset.eq_empty_of_isEmpty S, Finset.card_empty]
    rw [hω0, Finset.eq_empty_of_isEmpty H.edgeFinset]; simp
  | m + 1, W, _, H, _, hN, hH => by
    classical
    set ω := H.cliqueNum; have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨C₀, hC₀⟩ := H.exists_isNClique_cliqueNum
    have hω_pos : 1 ≤ ω := by
      obtain ⟨w₀⟩ := ‹Nonempty W›
      have hcl : H.IsClique (({w₀} : Finset W) : Set W) := by simp
      simpa [ω] using hcl.card_le_cliqueNum
    have hω_le : ω ≤ m + 1 := by
      change H.cliqueNum ≤ m + 1; rw [← hC₀.card_eq, ← hN]; exact Finset.card_le_univ C₀
    by_cases htop : H = ⊤
    · have hω_eq : ω = m + 1 := le_antisymm hω_le <| by
        rw [← hN, ← Finset.card_univ]
        exact (by rw [htop]; exact IsClique.top _ :
          H.IsClique (Finset.univ : Finset W)).card_le_cliqueNum
      have hedge_le := hN ▸ H.card_edgeFinset_le_choose_two
      set ch := (m + 1).choose 2
      have h2ch : 2 * ch = m * (m + 1) := by
        dsimp [ch]; rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm m (m + 1)]
        have hev : 2 ∣ (m + 1) * m := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp
          (by simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (m + 1)))
        exact Nat.mul_div_cancel' hev
      have hmul : m * (m + 1) = ch + ch := by omega
      rw [hω_eq, Nat.add_sub_cancel, hmul]; exact Nat.add_le_add_right hedge_le ch
    · obtain ⟨s₁, s₂, hs_ne, hs_nadj, hs₁, hs₂⟩ := hH.exists_two_not_adj_isSimplicial_of_ne_top htop
      obtain ⟨v, hv_simp, hv_notC₀⟩ : ∃ v : W, H.IsSimplicial v ∧ v ∉ C₀ := by
        by_cases h₁ : s₁ ∈ C₀
        · exact ⟨s₂, hs₂, fun h₂ ↦ hs_nadj (hC₀.isClique h₁ h₂ hs_ne)⟩
        · exact ⟨s₁, hs₁, h₁⟩
      let U : Set W := {v}ᶜ; let H' := H.induce U
      have hcardU : Fintype.card U = m := by
        have h1 : Fintype.card U = Fintype.card W - 1 := by
          simpa [U] using Fintype.card_compl_set ({v} : Set W)
        omega
      have hω' : H'.cliqueNum = ω := cliqueNum_induce_compl_eq_of_notMem H hC₀ hv_notC₀
      have hdeg_v : (H.neighborFinset v).card + 1 ≤ ω := by
        have hcl_v : H.IsClique (insert v (H.neighborFinset v) : Finset W) := by
          rw [Finset.coe_insert, coe_neighborFinset, isClique_insert]
          exact ⟨hv_simp, fun _ hw _ ↦ hw⟩
        have hc := Finset.card_insert_of_notMem (H.notMem_neighborFinset_self v) ▸
          hcl_v.card_le_cliqueNum
        omega
      have hedge_split : H.edgeFinset.card = (H.neighborFinset v).card + H'.edgeFinset.card :=
        H.card_edgeFinset_erase_simplicial v
      have hih := card_edgeFinset_add_choose_cliqueNum_le_aux m H' hcardU (hH.induce U)
      rw [hω'] at hih
      have hmul : (ω - 1) * (m + 1) = (ω - 1) * m + (ω - 1) := by ring
      omega

/-- **Extremal edge bound for finite chordal graphs.** Every finite chordal simple graph `G`
satisfies `G.edgeFinset.card + G.cliqueNum.choose 2 ≤ (G.cliqueNum - 1) * Fintype.card V`. -/
theorem IsChordal.card_edgeFinset_add_choose_cliqueNum_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsChordal) :
    G.edgeFinset.card + G.cliqueNum.choose 2 ≤ (G.cliqueNum - 1) * Fintype.card V :=
  card_edgeFinset_add_choose_cliqueNum_le_aux (Fintype.card V) G rfl hG

end SimpleGraph

namespace Finsupp

section MaximalCliqueBasis
variable {n d : ℕ}

/-- Any nonempty `d`-sortable exponent set (`1 ≤ d`) on `Fin n` forces `0 < n`. -/
lemma pos_of_isSortableExpFinset_nonempty (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) : 0 < n := by
  obtain ⟨α, hα⟩ := hBne; have hdeg := hB.degree_eq hα
  by_contra hn0
  have h0 : n = 0 := by omega
  subst h0
  have hα0 : α = 0 := by ext i; exact Fin.elim0 i
  rw [hα0, map_zero] at hdeg; omega

private lemma exists_clique_enumeration {B : Finset (Fin n →₀ ℕ)} :
    ∀ (K : ℕ) (x : ↥B →₀ ℕ), x.degree = K →
      (sortedExpGraph B).IsClique (x.support : Set ↥B) →
      ∃ v : Fin K → ↥B, (∑ p : Fin K, Finsupp.single (v p) 1) = x ∧
        (∀ p : Fin K, v p ∈ x.support) ∧ ∀ (p : Fin K) (r : Fin n),
          prefixExpSum (v p).val r =
            (prefixExpSum (∑ b ∈ x.support, x b • b.val) r + (K - 1 - p.val)) / K
  | 0, x, hx, _ =>
    ⟨Fin.elim0, by simp [(Finsupp.degree_eq_zero_iff x).mp hx], fun p ↦ Fin.elim0 p,
      fun p ↦ Fin.elim0 p⟩
  | K' + 1, x, hx, hc => by
    classical
    have hne : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hx0 ↦ by
      rw [hx0, map_zero] at hx; omega
    obtain ⟨u, hu_mem, hu_max⟩ := x.support.exists_max_image
      (fun b : ↥B ↦ ∑ r : Fin n, prefixExpSum b.val r) hne
    have hpair (w) (hw : w ∈ x.support) (r : Fin n) :
        prefixExpSum w.val r ≤ prefixExpSum u.val r ∧
            prefixExpSum u.val r ≤ prefixExpSum w.val r + 1 :=
      prefixExpSum_le_of_isSortedExpPair_of_sum_le
        (if huw : u = w then huw ▸ isSortedExpPair_self u.val
          else (sortedExpGraph_adj.mp (hc hu_mem hw huw)).2) (hu_max w hw) r
    obtain ⟨x', hx_eq⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu_mem)))
    have hx'_sub : (x'.support : Set ↥B) ⊆ (x.support : Set ↥B) := fun w hw ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hw ⊢
      have := add_apply (Finsupp.single u 1) x' w; rw [← hx_eq] at this; omega
    have hx'_deg : x'.degree = K' := by
      have h1 := congrArg Finsupp.degree hx_eq; rw [map_add, Finsupp.degree_single] at h1; omega
    obtain ⟨v', hv'_sum, hv'_mem, hv'_eq⟩ :=
      exists_clique_enumeration K' x' hx'_deg (hc.subset hx'_sub)
    refine ⟨Fin.cases u v', ?_, Fin.cases hu_mem (fun p' ↦ hx'_sub (hv'_mem p')), fun p r ↦ ?_⟩
    · rw [Fin.sum_univ_succ]; dsimp only; rw [Fin.cases_zero]
      simp only [Fin.cases_succ, hv'_sum, hx_eq]
    · set M := prefixExpSum u.val r; set PΓ' := prefixExpSum (∑ b ∈ x'.support, x' b • b.val) r
      have hPΓ : prefixExpSum (∑ b ∈ x.support, x b • b.val) r = M + PΓ' := by
        rw [hx_eq, sum_support_smul_add, sum_support_smul_single, prefixExpSum_add]
      have hPΓ'_sum : PΓ' = ∑ b ∈ x'.support, x' b * prefixExpSum b.val r := by
        simp [PΓ', prefixExpSum_sum]
      have hK'_sum : ∑ b ∈ x'.support, x' b = K' := hx'_deg ▸ Finsupp.degree_apply x'
      have hPΓ'_upper : PΓ' ≤ K' * M := by
        rw [hPΓ'_sum, ← hK'_sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun w hw ↦ Nat.mul_le_mul_left (x' w) (hpair w (hx'_sub hw) r).1
      cases p using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, hPΓ]
        have hlower : K' * M ≤ PΓ' + K' := by
          have hrest : ∑ w ∈ x'.support, x' w * M ≤ PΓ' + K' := by
            rw [hPΓ'_sum, ← hK'_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun w hw ↦ ?_
            calc x' w * M ≤ x' w * (prefixExpSum w.val r + 1) :=
                  Nat.mul_le_mul_left _ (hpair w (hx'_sub hw) r).2
              _ = x' w * prefixExpSum w.val r + x' w := by ring
          rwa [← Finset.sum_mul, hK'_sum] at hrest
        symm; exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      | succ p' =>
        simp only [Fin.cases_succ, Fin.val_succ]
        rw [show K' + 1 - 1 - (p'.val + 1) = K' - 1 - p'.val by omega, hPΓ]
        have hK'_pos : 0 < K' := Nat.zero_lt_of_lt p'.isLt
        set m' := prefixExpSum (v' p').val r
        have hm'_div : m' = (PΓ' + (K' - 1 - p'.val)) / K' := hv'_eq p' r
        have hm'_lo : K' * m' ≤ PΓ' + (K' - 1 - p'.val) := by
          have := Nat.div_mul_le_self (PΓ' + (K' - 1 - p'.val)) K'
          rw [← hm'_div, mul_comm] at this; exact this
        have hm'_hi : PΓ' + (K' - 1 - p'.val) < K' * (m' + 1) := by
          have := Nat.lt_div_mul_add (a := PΓ' + (K' - 1 - p'.val)) hK'_pos
          rw [← hm'_div] at this; nlinarith
        have hm'_pair := hpair (v' p') (hx'_sub (hv'_mem p')) r
        have hsub_K' : K' - 1 - p'.val + p'.val + 1 = K' := by omega
        rcases (by omega : M = m' ∨ M = m' + 1) with hM_eq | hM_eq
        · have hPΓ'_le : PΓ' ≤ K' * m' := hM_eq ▸ hPΓ'_upper
          symm; refine Nat.div_eq_of_lt_le ?_ ?_ <;> (rw [hM_eq]; nlinarith)
        · have hPΓ'_ge : K' * m' ≤ PΓ' := by
            rw [hPΓ'_sum, ← hK'_sum, Finset.sum_mul]
            refine Finset.sum_le_sum fun w hw ↦ Nat.mul_le_mul_left (x' w) ?_
            have := (hpair w (hx'_sub hw) r).2; omega
          symm; refine Nat.div_eq_of_lt_le ?_ ?_ <;> (rw [hM_eq]; nlinarith)

private lemma div_perturbed_eq_div {q d Bcard L j Sr Rr : ℕ} (hq : 0 < q) (hj : j < q)
    (hL : L ≤ Bcard + 1) (hSr : Sr ≤ q * d) (hRr : Rr ≤ L * d) :
    let E := (Bcard + 2) * (d + 2)
    let M := 2 * E + 2
    let K := M * q + L
    (M * Sr + Rr + (K - 1 - (M * j + E))) / K = (Sr + (q - 1 - j)) / q := by
  intro E M K; set m := Sr / q; set s := Sr % q
  have hSr_div : Sr = q * m + s := (Nat.div_add_mod Sr q).symm
  have hs_lt : s < q := Nat.mod_lt Sr hq; have hm_le : m ≤ d := by nlinarith
  have hRr_lt_E : Rr < E := lt_of_le_of_lt hRr (by dsimp [E]; nlinarith)
  have hLm_lt_E : L * m < E := lt_of_le_of_lt (Nat.mul_le_mul hL hm_le) (by dsimp [E]; nlinarith)
  have hpj_lt : M * j + E < K := by have hj1 : j + 1 ≤ q := hj; dsimp [K, M]; nlinarith
  have hM_def : M = 2 * E + 2 := rfl
  rcases lt_or_ge j s with hjs | hsj
  · have hrhs : (Sr + (q - 1 - j)) / q = m + 1 := by
      have h1 : j + 1 ≤ s := hjs
      have h2 : q * (m + 1) = q * m + q := by ring
      have h3 : q * (m + 1) ≤ Sr + (q - 1 - j) := by rw [hSr_div]; omega
      have h4 : Sr + (q - 1 - j) < q * (m + 2) := by
        have : q * (m + 2) = q * m + 2 * q := by ring
        rw [hSr_div]; omega
      exact Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h3) (by rw [mul_comm]; exact h4)
    have hmul_S : M * Sr = (M * q) * m + M * s := by rw [hSr_div]; ring
    have hmul_j : M * (j + 1) ≤ M * s := Nat.mul_le_mul_left M hjs
    have hmul_s : M * s ≤ M * (q - 1) := Nat.mul_le_mul_left M (by omega)
    have hmul_q : M * q = M * (q - 1) + M := by
      calc M * q = M * ((q - 1) + 1) := by congr 1; omega
        _ = M * (q - 1) + M := by ring
    have hM1 : M * (j + 1) = M * j + M := by ring
    have hK_lo : (m + 1) * K ≤ M * Sr + Rr + (K - 1 - (M * j + E)) := by
      have h1 : (m + 1) * K = (M * q) * m + L * m + M * q + L := by dsimp [K]; ring
      dsimp [K] at *; omega
    have hK_hi : M * Sr + Rr + (K - 1 - (M * j + E)) < (m + 2) * K := by
      have h1 : (m + 2) * K = (M * q) * m + L * m + 2 * (M * q) + 2 * L := by dsimp [K]; ring
      dsimp [K] at *; omega
    rw [hrhs]; exact Nat.div_eq_of_lt_le hK_lo hK_hi
  · have hrhs : (Sr + (q - 1 - j)) / q = m := by
      have h1 : q * m ≤ Sr + (q - 1 - j) := by rw [hSr_div]; omega
      have h2 : Sr + (q - 1 - j) < q * (m + 1) := by
        have : q * (m + 1) = q * m + q := by ring
        rw [hSr_div]; omega
      exact Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h1) (by rw [mul_comm]; exact h2)
    have hmul_S : M * Sr = (M * q) * m + M * s := by rw [hSr_div]; ring
    have hmul_sj : M * s ≤ M * j := Nat.mul_le_mul_left M hsj
    have hmul_jq : M * (j + 1) ≤ M * q := Nat.mul_le_mul_left M hj
    have hM1 : M * (j + 1) = M * j + M := by ring
    have hK_lo : m * K ≤ M * Sr + Rr + (K - 1 - (M * j + E)) := by
      have h1 : m * K = (M * q) * m + L * m := by dsimp [K]; ring
      dsimp [K] at *; omega
    have hK_hi : M * Sr + Rr + (K - 1 - (M * j + E)) < (m + 1) * K := by
      have h1 : (m + 1) * K = (M * q) * m + L * m + M * q + L := by dsimp [K]; ring
      dsimp [K] at *; omega
    rw [hrhs]; exact Nat.div_eq_of_lt_le hK_lo hK_hi

private lemma support_cliqueSort_eq_of_maximal_isClique (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B)
    {C : Finset ↥B} (hC : Maximal (sortedExpGraph B).IsClique (C : Set ↥B)) (hCne : C.Nonempty)
    (rest : ↥B →₀ ℕ) (hrest : rest.degree ≤ B.card + 1) :
    (cliqueSort d ((∑ u ∈ C, Finsupp.single u (2 * ((B.card + 2) * (d + 2)) + 2)) +
      rest)).support = C := by
  classical
  set E := (B.card + 2) * (d + 2); set M := 2 * E + 2
  set a := (∑ u ∈ C, Finsupp.single u M) + rest; set q := C.card
  have hq_pos : 0 < q := Finset.card_pos.mpr hCne
  let xC : ↥B →₀ ℕ := ∑ u ∈ C, Finsupp.single u 1
  have hxC_deg : xC.degree = q := by simp [xC, q]
  have hxC_supp : xC.support = C := by
    ext b; simp only [xC, Finsupp.mem_support_iff, sum_apply, Finsupp.single_apply,
      Finset.sum_boole, Nat.cast_id]
    refine ⟨fun hne ↦ ?_, fun hbC ↦ Nat.ne_of_gt
      (Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbC, rfl⟩⟩)⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    exact (Finset.mem_filter.mp hu).2 ▸ (Finset.mem_filter.mp hu).1
  obtain ⟨uC, huC_sum, _, huC_eq⟩ := exists_clique_enumeration q xC hxC_deg (hxC_supp.symm ▸ hC.1)
  set c := cliqueSort d a; have hc_cl := hB.isClique_support_cliqueSort a
  have hc_sum := sum_smul_cliqueSort d a
  have hdeg_eval (y : ↥B →₀ ℕ) : (∑ b ∈ y.support, y b • b.val).degree = y.degree * d := by
    rw [map_sum, Finsupp.degree_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [map_nsmul, smul_eq_mul, hB.degree_eq b.property]
  set L := rest.degree; set K := M * q + L
  have ha_deg : a.degree = K := by
    simp only [a, map_add, map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul, K, L, q]
    ring
  have hc_deg : c.degree = K :=
    Nat.eq_of_mul_eq_mul_right hd ((hdeg_eval c).symm.trans (hc_sum ▸ (hdeg_eval a).trans
      (congrArg (· * d) ha_deg)))
  obtain ⟨v, _, hv_mem, hv_eq⟩ := exists_clique_enumeration K c hc_deg hc_cl
  have hxC_smul : (∑ b ∈ xC.support, xC b • b.val) = ∑ u ∈ C, u.val := by
    rw [hxC_supp]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hval : xC u = 1 := by
      simp [xC, sum_apply, Finsupp.single_apply, hu]
    rw [hval, one_smul]
  have ha_smul : (∑ b ∈ a.support, a b • b.val) =
      M • (∑ u ∈ C, u.val) + ∑ b ∈ rest.support, rest b • b.val := by
    dsimp only [a]; rw [sum_support_smul_add]; congr 1
    have hM_ne : M ≠ 0 := by dsimp [M, E]; omega
    have hsupp_M : (∑ u ∈ C, Finsupp.single u M).support = C := by
      ext z; simp [sum_apply, Finsupp.single_apply, hM_ne]
    rw [hsupp_M, Finset.smul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hval : (∑ y ∈ C, Finsupp.single y M) u = M := by
      simp [sum_apply, Finsupp.single_apply, hu]
    rw [hval]
  have hC_sub : C ⊆ c.support := by
    intro w hwC
    have hw_ne : (∑ j : Fin q, Finsupp.single (uC j) 1) w ≠ 0 := by
      rw [huC_sum, ← Finsupp.mem_support_iff, hxC_supp]; exact hwC
    rw [sum_apply] at hw_ne
    obtain ⟨j, -, hjw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw_ne
    obtain rfl : uC j = w := by by_contra hne; exact hjw (Finsupp.single_eq_of_ne (Ne.symm hne))
    have hpj_lt : M * j.val + E < K := by
      have hj1 : j.val + 1 ≤ q := j.isLt; dsimp [K, M]; nlinarith
    let pj : Fin K := ⟨M * j.val + E, hpj_lt⟩
    have hv_eq_uC : v pj = uC j := Subtype.ext <| prefixExpSum_eq_iff.mp fun r ↦ by
      rw [hv_eq pj r, huC_eq j r, hc_sum, hxC_smul, ha_smul, prefixExpSum_add, prefixExpSum_nsmul]
      set Sr := prefixExpSum (∑ u ∈ C, u.val) r
      set Rr := prefixExpSum (∑ b ∈ rest.support, rest b • b.val) r
      have hSr_le : Sr ≤ q * d := by
        dsimp only [Sr]; rw [prefixExpSum_sum]
        exact (Finset.sum_le_sum fun u _ ↦ hB.degree_eq u.property ▸ prefixExpSum_le_degree u.val
            r).trans
          (by simp [q])
      have hRr_le : Rr ≤ L * d := by
        dsimp only [Rr]; rw [prefixExpSum_sum]
        have h1 : ∑ b ∈ rest.support, prefixExpSum (rest b • b.val) r ≤
            ∑ b ∈ rest.support, rest b * d := Finset.sum_le_sum fun b _ ↦ by
          rw [prefixExpSum_nsmul]
          exact Nat.mul_le_mul_left _ (hB.degree_eq b.property ▸ prefixExpSum_le_degree b.val r)
        rwa [← Finset.sum_mul, ← Finsupp.degree_apply] at h1
      exact div_perturbed_eq_div hq_pos j.isLt hrest hSr_le hRr_le
    exact hv_eq_uC ▸ hv_mem pj
  exact Finset.Subset.antisymm (hC.2 hc_cl hC_sub) hC_sub

/-- **Maximal Clique Spanning Theorem.** For any `d`-sortable finite exponent set `B` (`1 ≤ d`),
every inclusion-maximal clique `C` of `sortedExpGraph B` spans the exact same `ℚ`-subspace of
`Fin n → ℚ` as `B`. -/
theorem IsSortableExpFinset.span_coe_rat_eq_of_maximal_isClique (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B) {C : Finset ↥B}
    (hC : Maximal (sortedExpGraph B).IsClique (C : Set ↥B)) :
    Submodule.span ℚ ((fun u : ↥B ↦ (fun i : Fin n ↦ (u.val i : ℚ))) '' (C : Set ↥B)) =
      Submodule.span ℚ ((fun α : Fin n →₀ ℕ ↦ (fun i : Fin n ↦ (α i : ℚ))) ''
        (B : Set (Fin n →₀ ℕ))) := by
  classical
  refine le_antisymm (Submodule.span_mono fun _ ⟨u, _, hu⟩ ↦ ⟨u.val, u.property, hu⟩)
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨α₀, hα₀, rfl⟩; let b₀ : ↥B := ⟨α₀, hα₀⟩
  have hCne : C.Nonempty := by
    by_contra hCemp; have hC0 : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCemp
    have hcl0 : (sortedExpGraph B).IsClique (({b₀} : Finset ↥B) : Set ↥B) := by simp
    have hb₀_mem : b₀ ∈ (C : Set ↥B) := hC.2 hcl0 (by simp [hC0]) (by simp)
    simp [hC0] at hb₀_mem
  let M := 2 * ((B.card + 2) * (d + 2)) + 2
  let r₀ : ↥B →₀ ℕ := ∑ b : ↥B, Finsupp.single b 1
  let r₁ : ↥B →₀ ℕ := r₀ + Finsupp.single b₀ 1
  have hr₀_deg : r₀.degree ≤ B.card + 1 := by simp [r₀]
  have hr₁_deg : r₁.degree ≤ B.card + 1 := by simp [r₁, r₀]
  let a₀ := (∑ u ∈ C, Finsupp.single u M) + r₀; let a₁ := (∑ u ∈ C, Finsupp.single u M) + r₁
  have hc₀_supp := support_cliqueSort_eq_of_maximal_isClique hd hB hC hCne r₀ hr₀_deg
  have hc₁_supp := support_cliqueSort_eq_of_maximal_isClique hd hB hC hCne r₁ hr₁_deg
  have hsum₀ := sum_smul_cliqueSort d a₀; have hsum₁ := sum_smul_cliqueSort d a₁
  rw [hc₀_supp] at hsum₀; rw [hc₁_supp] at hsum₁
  have hrhs : (∑ b ∈ a₁.support, a₁ b • b.val) =
      (∑ b ∈ C, (cliqueSort d a₀) b • b.val) + b₀.val := by
    rw [show a₁ = a₀ + Finsupp.single b₀ 1 from by simp [a₁, a₀, r₁, add_assoc],
      sum_support_smul_add, sum_support_smul_single, ← hsum₀]
  rw [hrhs] at hsum₁
  have hb₀_eq : (fun i : Fin n ↦ (α₀ i : ℚ)) =
      (∑ u ∈ C, ((cliqueSort d a₁) u : ℚ) • (fun i : Fin n ↦ (u.val i : ℚ))) -
      (∑ u ∈ C, ((cliqueSort d a₀) u : ℚ) • (fun i : Fin n ↦ (u.val i : ℚ))) := by
    ext i
    have hrat := congrArg (fun γ : Fin n →₀ ℕ ↦ (γ i : ℚ)) hsum₁
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hrat
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  change (fun i : Fin n ↦ (α₀ i : ℚ)) ∈ _; rw [hb₀_eq]
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨u, hu, rfl⟩)) (Submodule.sum_mem _ fun u hu ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩))

/-- **Maximal Clique Basis Cardinality.** In any `d`-sortable finite exponent set `B` (`1 ≤ d`),
every inclusion-maximal clique `C` of `sortedExpGraph B` has cardinality equal to the `ℚ`-rank of
`B`. -/
theorem IsSortableExpFinset.card_eq_finrank_of_maximal_isClique (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B) {C : Finset ↥B}
    (hC : Maximal (sortedExpGraph B).IsClique (C : Set ↥B)) :
    C.card = Module.finrank ℚ (Submodule.span ℚ
      ((fun α : Fin n →₀ ℕ ↦ (fun i : Fin n ↦ (α i : ℚ))) '' (B : Set (Fin n →₀ ℕ)))) := by
  classical
  by_cases hBne : B.Nonempty
  · have hn : 0 < n := pos_of_isSortableExpFinset_nonempty hd hB hBne
    have hli := linearIndependent_coe_rat_of_isClique hn hd hB.1 hC.1
    rw [← hB.span_coe_rat_eq_of_maximal_isClique hd hC]
    have himg : ((fun u : ↥B ↦ (fun i : Fin n ↦ (u.val i : ℚ))) '' (C : Set ↥B)) =
        Set.range (fun x : ↥C ↦ (fun i : Fin n ↦ (x.val.val i : ℚ))) := by ext v; simp
    rw [himg, finrank_span_eq_card hli, Fintype.card_coe]
  · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne; subst hB0
    have hC0 : C = ∅ := Finset.eq_empty_of_isEmpty C
    have hli0 : LinearIndependent ℚ (Fin.elim0 : Fin 0 → Fin n → ℚ) :=
      Fintype.linearIndependent_iff.mpr fun _ _ x ↦ Fin.elim0 x
    have himg0 : ((fun α : Fin n →₀ ℕ ↦ (fun i : Fin n ↦ (α i : ℚ))) ''
        ((∅ : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) =
        Set.range (Fin.elim0 : Fin 0 → Fin n → ℚ) := by ext v; simp
    rw [hC0, Finset.card_empty, himg0, finrank_span_eq_card hli0, Fintype.card_fin]

/-- **Clique Number Equals `ℚ`-Rank.** For any `d`-sortable finite exponent set `B` (`1 ≤ d`), the
clique number of `sortedExpGraph B` equals the `ℚ`-linear rank of `B`. -/
theorem IsSortableExpFinset.cliqueNum_sortedExpGraph_eq_finrank (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B) :
    (sortedExpGraph B).cliqueNum = Module.finrank ℚ (Submodule.span ℚ
      ((fun α : Fin n →₀ ℕ ↦ (fun i : Fin n ↦ (α i : ℚ))) '' (B : Set (Fin n →₀ ℕ)))) := by
  classical
  obtain ⟨C₀, _, hC₀⟩ := (sortedExpGraph B).exists_maximal_isClique_superset
    (S := (∅ : Finset ↥B)) (by simp)
  obtain ⟨S, hS⟩ := (sortedExpGraph B).exists_isNClique_cliqueNum
  obtain ⟨C₁, hSC₁, hC₁⟩ := (sortedExpGraph B).exists_maximal_isClique_superset hS.isClique
  exact le_antisymm
    (by rw [← hS.card_eq, ← hB.card_eq_finrank_of_maximal_isClique hd hC₁]
        exact Finset.card_le_card hSC₁)
    (by rw [← hB.card_eq_finrank_of_maximal_isClique hd hC₀]; exact hC₀.1.card_le_cliqueNum)

/-- Every inclusion-maximal clique of `sortedExpGraph B` (`IsSortableExpFinset d B`, `1 ≤ d`) has
cardinality `(sortedExpGraph B).cliqueNum`. -/
theorem IsSortableExpFinset.card_eq_cliqueNum_of_maximal_isClique (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B) {C : Finset ↥B}
    (hC : Maximal (sortedExpGraph B).IsClique (C : Set ↥B)) :
    C.card = (sortedExpGraph B).cliqueNum := by
  rw [hB.card_eq_finrank_of_maximal_isClique hd hC, hB.cliqueNum_sortedExpGraph_eq_finrank hd]

end MaximalCliqueBasis

end Finsupp
