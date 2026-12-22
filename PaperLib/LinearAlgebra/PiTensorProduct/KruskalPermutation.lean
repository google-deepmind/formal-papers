module

public import PaperLib.LinearAlgebra.Matrix.SylvesterRank
public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalRank
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Kruskal's Permutation Lemma, Binary Tensor Rank, and Derksen's Vandermonde Circuits

This module proves Kruskal's permutation lemma over arbitrary fields, the operator-rank and
Sylvester rank-inequality characterizations of binary tensor rank, and Derksen's Vandermonde
sharpness circuits in general and symmetric tensor products.

## Main declarations

- `Module.exists_equiv_mem_span_of_support_le`: Kruskal's permutation lemma over arbitrary fields.
- `TensorProduct.HasTmulRankAtMost`, `TensorProduct.tmulRank`, `TensorProduct.dualEvalLeft`,
  `TensorProduct.finTwoFamily`, `TensorProduct.tmulRank_eq_tensorRank_finTwoEquiv_symm`,
  `TensorProduct.tmulRank_eq_finrank_range_dualEvalLeft`,
  `TensorProduct.finrank_span_add_finrank_span_le_card_add_tmulRank`.
- `PiTensorProduct.exists_vandermonde_circuit`, `TensorPower.exists_symmetric_vandermonde_circuit`.
- `Module.exists_nontrivial_kruskal_permutation_rat`,
  `TensorProduct.exists_nontrivial_sylvester_tmulRank_eq_rat`,
  `TensorProduct.exists_hasTmulRankAtMost_rat_witnesses`,
  `PiTensorProduct.exists_nontrivial_vandermonde_circuit_rat`.

## References

* Benjamin Lovitz, Fedor Petrov, *A generalization of Kruskal's theorem on tensor
  decomposition*, arXiv:2103.15633 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace Module
section KruskalPermutation

private lemma exists_dual_eq_zero_on_and_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {U : Submodule K V} {x : V} (hx : x ∉ U) :
    ∃ f : Module.Dual K V, (∀ u ∈ U, f u = 0) ∧ f x ≠ 0 := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K
    ((Submodule.Quotient.mk_eq_zero U).not.mpr hx)
  exact ⟨g.comp U.mkQ, fun u hu ↦ by simp [(Submodule.Quotient.mk_eq_zero U).mpr hu], by simp [hg]⟩

private lemma exists_dual_ker_inf_eq_of_lt_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {W B : Submodule K V} [FiniteDimensional K B]
    (hWB : W ≤ B) (hdim : Module.finrank K W + 1 = Module.finrank K B) :
    ∃ f : Module.Dual K V, W = LinearMap.ker f ⊓ B := by
  obtain ⟨x, hxB, hxW⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hWB fun h ↦ by subst h; omega)
  obtain ⟨f, hfW, hfx⟩ := exists_dual_eq_zero_on_and_ne_zero hxW
  have hle : W ≤ LinearMap.ker f ⊓ B := fun w hw ↦ ⟨LinearMap.mem_ker.mpr (hfW w hw), hWB hw⟩
  have hnot_le : ¬ B ≤ LinearMap.ker f := fun h ↦ hfx (LinearMap.mem_ker.mp (h hxB))
  have hker_dim := Module.Dual.finrank_ker_inf_add_one hnot_le
  have : FiniteDimensional K ↥(LinearMap.ker f ⊓ B) :=
    FiniteDimensional.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  exact ⟨f, Submodule.eq_of_le_of_finrank_eq hle (by omega)⟩

private lemma finrank_sup_span_singleton_of_notMem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {W : Submodule K V} [FiniteDimensional K W] {x : V} (hxW : x ∉ W) :
    Module.finrank K ↥(W ⊔ Submodule.span K {x}) = Module.finrank K W + 1 := by
  have hx0 : x ≠ 0 := fun h ↦ hxW (h ▸ W.zero_mem)
  have hinf : W ⊓ Submodule.span K {x} = ⊥ := eq_bot_iff.mpr fun y ⟨hyW, hyx⟩ ↦ by
    rcases Submodule.mem_span_singleton.mp hyx with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hxW ((W.smul_mem_iff hc).mp hyW))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K {x})
  rwa [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hsup

private lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : {x : α | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

private lemma kruskal_flat_out_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n r : ℕ} (hr : r ≤ n) {a : Fin n → V} {b : Fin r → V}
    (hAB : Submodule.span K (Set.range a) ≤ Submodule.span K (Set.range b))
    (hsupp : ∀ f : Module.Dual K V,
      {j : Fin r | f (b j) ≠ 0}.ncard ≤
        n - Module.finrank K (Submodule.span K (Set.range a)) + 1 →
      {i : Fin n | f (a i) ≠ 0}.ncard ≤ {j : Fin r | f (b j) ≠ 0}.ncard) :
    ∀ (k : ℕ) (W : Submodule K V), (∃ S : Finset (Fin r), W = Submodule.span K (b '' ↑S)) →
      Module.finrank K (Submodule.span K (Set.range b)) - Module.finrank K W = k →
      {i : Fin n | a i ∉ W}.ncard ≤ {j : Fin r | b j ∉ W}.ncard := by
  classical
  set A_span := Submodule.span K (Set.range a); set B_span := Submodule.span K (Set.range b)
  set d := Module.finrank K A_span; set dB := Module.finrank K B_span
  have : FiniteDimensional K A_span := FiniteDimensional.span_of_finite K (Set.finite_range a)
  have : FiniteDimensional K B_span := FiniteDimensional.span_of_finite K (Set.finite_range b)
  have hd_le_dB : d ≤ dB := Submodule.finrank_mono hAB
  let aOut (W : Submodule K V) : ℕ := (Finset.univ.filter fun i : Fin n ↦ a i ∉ W).card
  let bOut (W : Submodule K V) : ℕ := (Finset.univ.filter fun j : Fin r ↦ b j ∉ W).card
  simp_rw [ncard_setOf_eq_card_filter]
  let IsBSpan (W : Submodule K V) : Prop := ∃ S : Finset (Fin r), W = Submodule.span K (b '' ↑S)
  have hBSpan_le : ∀ {W : Submodule K V}, IsBSpan W → W ≤ B_span := by
    rintro W ⟨S, rfl⟩; exact Submodule.span_mono (Set.image_subset_range b _)
  have hsupp_fin : ∀ f : Module.Dual K V,
      (Finset.univ.filter fun j : Fin r ↦ f (b j) ≠ 0).card ≤ n - d + 1 →
      (Finset.univ.filter fun i : Fin n ↦ f (a i) ≠ 0).card ≤
        (Finset.univ.filter fun j : Fin r ↦ f (b j) ≠ 0).card := fun f hf ↦ by
    simpa [ncard_setOf_eq_card_filter] using hsupp f ((ncard_setOf_eq_card_filter _).trans_le hf)
  intro k; induction k with
  | zero =>
    intro W hW hk; have hWB := hBSpan_le hW
    have heqW : W = B_span :=
      Submodule.eq_of_le_of_finrank_eq hWB (by have := Submodule.finrank_mono hWB; omega)
    have ha0 : aOut W = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦
      not_not.mpr (heqW ▸ hAB (Submodule.subset_span ⟨i, rfl⟩)))
    change aOut W ≤ bOut W; omega
  | succ k ih =>
    intro W hW hk; have hWB := hBSpan_le hW
    have : FiniteDimensional K W :=
      FiniteDimensional.of_injective (Submodule.inclusion hWB) (Submodule.inclusion_injective hWB)
    have hdimW_lt : Module.finrank K W < dB := by have := Submodule.finrank_mono hWB; omega
    change aOut W ≤ bOut W; by_cases hk0 : k = 0
    · subst hk0; obtain ⟨f, hfW⟩ := exists_dual_ker_inf_eq_of_lt_finrank hWB (by omega)
      have haOut_eq : aOut W = (Finset.univ.filter fun i : Fin n ↦ f (a i) ≠ 0).card :=
        congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
          have hai : a i ∈ B_span := hAB (Submodule.subset_span ⟨i, rfl⟩); simp [hfW, hai])
      have hbOut_eq : bOut W = (Finset.univ.filter fun j : Fin r ↦ f (b j) ≠ 0).card :=
        congrArg Finset.card (Finset.filter_congr fun j _ ↦ by
          have hbj : b j ∈ B_span := Submodule.subset_span ⟨j, rfl⟩; simp [hfW, hbj])
      rcases hW with ⟨S, hWS⟩
      have hdim_le_in : Module.finrank K W ≤ (Finset.univ.filter fun j : Fin r ↦ b j ∈ W).card :=
        ((by rw [hWS, ← Finset.coe_image]
             exact (finrank_span_finset_le_card _).trans Finset.card_image_le :
          Module.finrank K W ≤ S.card)).trans (Finset.card_le_card fun j hj ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hWS ▸ Submodule.subset_span ⟨j, hj, rfl⟩⟩)
      have hb_part : (Finset.univ.filter fun j : Fin r ↦ b j ∈ W).card + bOut W = r := by
        simpa [bOut] using
          Finset.card_filter_add_card_filter_not (fun j : Fin r ↦ b j ∈ W) (s := Finset.univ)
      rw [haOut_eq, hbOut_eq]; exact hsupp_fin f (by rw [← hbOut_eq]; omega)
    · let J_out : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ b j ∉ W
      let U_of (j : Fin r) : Submodule K V := W ⊔ Submodule.span K {b j}
      let U_set : Finset (Submodule K V) := J_out.image U_of
      have hU_bspan : ∀ U ∈ U_set, IsBSpan U ∧ Module.finrank K U = Module.finrank K W + 1 ∧
          W ≤ U := by
        intro U hU; rcases Finset.mem_image.mp hU with ⟨j, hj, rfl⟩; rcases hW with ⟨S, hWS⟩
        refine ⟨⟨insert j S, ?_⟩, finrank_sup_span_singleton_of_notMem
          (Finset.mem_filter.mp hj).2, le_sup_left⟩
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ← hWS, sup_comm]
      have hcard_U : 2 ≤ U_set.card := by
        have hex1 : ∃ j₁, j₁ ∈ J_out := by
          by_contra! hall
          have hBW : B_span ≤ W := Submodule.span_le.mpr (by
            rintro _ ⟨j, rfl⟩; by_contra hbj
            exact hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩))
          have := Submodule.finrank_mono hBW; omega
        obtain ⟨j₁, hj₁⟩ := hex1
        have hex2 : ∃ j₂ ∈ J_out, b j₂ ∉ U_of j₁ := by
          by_contra! hall
          have hBU1 : B_span ≤ U_of j₁ := Submodule.span_le.mpr (by
            rintro _ ⟨j, rfl⟩; by_cases hjW : b j ∈ W
            · exact (le_sup_left : W ≤ U_of j₁) hjW
            · exact hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjW⟩))
          have h1 := hU_bspan (U_of j₁) (Finset.mem_image_of_mem U_of hj₁)
          have : FiniteDimensional K (U_of j₁) :=
            FiniteDimensional.of_injective (Submodule.inclusion (hBSpan_le h1.1))
              (Submodule.inclusion_injective _)
          have hle1 := Submodule.finrank_mono hBU1; rw [h1.2.1] at hle1; omega
        obtain ⟨j₂, hj₂, hbj₂⟩ := hex2
        have hne : U_of j₁ ≠ U_of j₂ := fun h ↦
          hbj₂ (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self (b j₂)))
        exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun U hU ↦ by
          rcases Finset.mem_insert.mp hU with rfl | hU2
          · exact Finset.mem_image_of_mem U_of hj₁
          · rw [Finset.mem_singleton.mp hU2]; exact Finset.mem_image_of_mem U_of hj₂)
      have huniq_U : ∀ {x : V}, x ∉ W → (U_set.filter fun U ↦ x ∈ U).card ≤ 1 := by
        intro x hxW; rw [Finset.card_le_one_iff]; intro U₁ U₂ hU₁ hU₂
        have h1 := hU_bspan U₁ (Finset.mem_filter.mp hU₁).1
        have h2 := hU_bspan U₂ (Finset.mem_filter.mp hU₂).1
        have hWx_dim := finrank_sup_span_singleton_of_notMem hxW
        have : FiniteDimensional K U₁ :=
          FiniteDimensional.of_injective (Submodule.inclusion (hBSpan_le h1.1))
            (Submodule.inclusion_injective _)
        have : FiniteDimensional K U₂ :=
          FiniteDimensional.of_injective (Submodule.inclusion (hBSpan_le h2.1))
            (Submodule.inclusion_injective _)
        have heq1 : W ⊔ Submodule.span K {x} = U₁ := Submodule.eq_of_le_of_finrank_eq
          (sup_le h1.2.2 (Submodule.span_le.mpr
            (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hU₁).2)))
          (hWx_dim.trans h1.2.1.symm)
        have heq2 : W ⊔ Submodule.span K {x} = U₂ := Submodule.eq_of_le_of_finrank_eq
          (sup_le h2.2.2 (Submodule.span_le.mpr
            (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hU₂).2)))
          (hWx_dim.trans h2.2.1.symm)
        exact heq1.symm.trans heq2
      have hsum_aOut : (U_set.card - 1) * aOut W ≤ ∑ U ∈ U_set, aOut U := by
        let A_out : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ∉ W
        have hswap : ∑ U ∈ U_set, aOut U = ∑ i : Fin n, (U_set.filter fun U ↦ a i ∉ U).card := by
          simp only [aOut, Finset.card_filter]; exact Finset.sum_comm
        rw [hswap]; refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ A_out))
        change (U_set.card - 1) * A_out.card ≤ _
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun i hi ↦ ?_
        have hpart := Finset.card_filter_add_card_filter_not (fun U ↦ a i ∈ U) (s := U_set)
        have := huniq_U (Finset.mem_filter.mp hi).2; omega
      have hsum_bOut : ∑ U ∈ U_set, bOut U = (U_set.card - 1) * bOut W := by
        have hswap : ∑ U ∈ U_set, bOut U = ∑ j : Fin r, (U_set.filter fun U ↦ b j ∉ U).card := by
          simp only [bOut, Finset.card_filter]; exact Finset.sum_comm
        have hsplit : ∑ j : Fin r, (U_set.filter fun U ↦ b j ∉ U).card =
            ∑ j ∈ J_out, (U_set.filter fun U ↦ b j ∉ U).card := by
          refine (Finset.sum_subset (Finset.subset_univ J_out) fun j _ hj ↦ ?_).symm
          have hbjW : b j ∈ W := by
            by_contra hnot; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
          exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun U hU ↦
            not_not.mpr ((hU_bspan U hU).2.2 hbjW))
        have hconst : ∀ j ∈ J_out, (U_set.filter fun U ↦ b j ∉ U).card = U_set.card - 1 := by
          intro j hj
          have hge1 : 1 ≤ (U_set.filter fun U ↦ b j ∈ U).card :=
            Finset.card_pos.mpr ⟨U_of j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem U_of hj,
              Submodule.mem_sup_right (Submodule.mem_span_singleton_self (b j))⟩⟩
          have hle1 := huniq_U (Finset.mem_filter.mp hj).2
          have hpart := Finset.card_filter_add_card_filter_not (fun U ↦ b j ∈ U) (s := U_set)
          omega
        rw [hswap, hsplit, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      have hsum_ih : ∑ U ∈ U_set, aOut U ≤ ∑ U ∈ U_set, bOut U :=
        Finset.sum_le_sum fun U hU ↦ ih U (hU_bspan U hU).1
          (by have := (hU_bspan U hU).2.1; omega)
      exact Nat.le_of_mul_le_mul_left (hsum_aOut.trans (hsum_ih.trans_eq hsum_bOut)) (by omega)

/-- **Kruskal's Permutation Lemma.** Over any field `K`, let `a : Fin n → V` and `b : Fin r → V`
(`r ≤ n`) be families of nonzero vectors in a `K`-vector space `V`, and let
`d = Module.finrank K (Submodule.span K (Set.range a))`. Suppose that every linear functional
`f : Module.Dual K V` whose support `{j | f (b j) ≠ 0}` has cardinality at most `n - d + 1`
satisfies `{i | f (a i) ≠ 0}.ncard ≤ {j | f (b j) ≠ 0}.ncard`. Then `r = n` and there exists a
permutation `σ : Fin n ≃ Fin r` such that `a i ∈ K ∙ b (σ i)` for every `i : Fin n`. -/
theorem exists_equiv_mem_span_of_support_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n r : ℕ} (hr : r ≤ n) {a : Fin n → V} {b : Fin r → V}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hsupp : ∀ f : Module.Dual K V,
      {j : Fin r | f (b j) ≠ 0}.ncard ≤
        n - Module.finrank K (Submodule.span K (Set.range a)) + 1 →
      {i : Fin n | f (a i) ≠ 0}.ncard ≤ {j : Fin r | f (b j) ≠ 0}.ncard) :
    r = n ∧ ∃ σ : Fin n ≃ Fin r, ∀ i, a i ∈ Submodule.span K {b (σ i)} := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; obtain rfl := Nat.eq_zero_of_le_zero hr
    exact ⟨rfl, Equiv.refl (Fin 0), fun i ↦ Fin.elim0 i⟩
  have hAB : Submodule.span K (Set.range a) ≤ Submodule.span K (Set.range b) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; by_contra hiB
    obtain ⟨f, hfB, hfi⟩ := exists_dual_eq_zero_on_and_ne_zero hiB
    have hfb : {j : Fin r | f (b j) ≠ 0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      hj (hfB (b j) (Submodule.subset_span ⟨j, rfl⟩))
    have hcard_a := hsupp f (by rw [hfb, Set.ncard_empty]; exact Nat.zero_le _)
    rw [hfb, Set.ncard_empty, Nat.le_zero, Set.ncard_eq_zero] at hcard_a
    exact Set.eq_empty_iff_forall_notMem.mp hcard_a i hfi
  have hOut_le : ∀ (k : ℕ) (W : Submodule K V),
      (∃ S : Finset (Fin r), W = Submodule.span K (b '' ↑S)) →
      Module.finrank K (Submodule.span K (Set.range b)) - Module.finrank K W = k →
      (Finset.univ.filter fun i : Fin n ↦ a i ∉ W).card ≤
        (Finset.univ.filter fun j : Fin r ↦ b j ∉ W).card := fun k W hW hk ↦ by
    simpa [ncard_setOf_eq_card_filter] using kruskal_flat_out_le hr hAB hsupp k W hW hk
  have hbot_ineq := hOut_le _ ⊥ ⟨∅, by simp⟩ rfl
  have haOut_bot : (Finset.univ.filter fun i : Fin n ↦ a i ∉ (⊥ : Submodule K V)).card = n := by
    rw [Finset.filter_eq_self.mpr fun i _ ↦ by rw [Submodule.mem_bot]; exact ha i,
      Finset.card_univ, Fintype.card_fin]
  have hbOut_bot : (Finset.univ.filter fun j : Fin r ↦ b j ∉ (⊥ : Submodule K V)).card = r := by
    rw [Finset.filter_eq_self.mpr fun j _ ↦ by rw [Submodule.mem_bot]; exact hb j,
      Finset.card_univ, Fintype.card_fin]
  have hrn : r = n := by omega
  subst hrn; refine ⟨rfl, ?_⟩
  let L_set : Finset (Submodule K V) := Finset.univ.image fun j : Fin r ↦ Submodule.span K {b j}
  let aIn (L : Submodule K V) : ℕ := (Finset.univ.filter fun i : Fin r ↦ a i ∈ L).card
  let bIn (L : Submodule K V) : ℕ := (Finset.univ.filter fun j : Fin r ↦ b j ∈ L).card
  have hL_dim : ∀ L ∈ L_set, Module.finrank K L = 1 := by
    intro L hL; rcases Finset.mem_image.mp hL with ⟨j, _, rfl⟩; exact finrank_span_singleton (hb j)
  have hbIn_le_aIn : ∀ L ∈ L_set, bIn L ≤ aIn L := by
    intro L hL; rcases Finset.mem_image.mp hL with ⟨j, _, rfl⟩
    have hout := hOut_le _ (Submodule.span K {b j}) ⟨{j}, by simp⟩ rfl
    have ha_part := Finset.card_filter_add_card_filter_not
      (fun i : Fin r ↦ a i ∈ Submodule.span K {b j}) (s := Finset.univ)
    have hb_part := Finset.card_filter_add_card_filter_not
      (fun j' : Fin r ↦ b j' ∈ Submodule.span K {b j}) (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at ha_part hb_part
    change bIn (Submodule.span K {b j}) ≤ aIn (Submodule.span K {b j}); dsimp only [aIn, bIn]; omega
  have hspan_eq_of_mem : ∀ {x : V} {L : Submodule K V}, x ≠ 0 → L ∈ L_set → x ∈ L →
      Submodule.span K {x} = L := fun {x L} hx0 hL hxL ↦ by
    have hdim := hL_dim L hL
    have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
      ((finrank_span_singleton hx0).trans hdim.symm)
  have huniq_L : ∀ {x : V}, x ≠ 0 → (L_set.filter fun L ↦ x ∈ L).card ≤ 1 := by
    intro x hx0; rw [Finset.card_le_one_iff]; intro L₁ L₂ hL₁ hL₂
    exact (hspan_eq_of_mem hx0 (Finset.mem_filter.mp hL₁).1
      (Finset.mem_filter.mp hL₁).2).symm.trans
      (hspan_eq_of_mem hx0 (Finset.mem_filter.mp hL₂).1 (Finset.mem_filter.mp hL₂).2)
  have hsum_bIn : ∑ L ∈ L_set, bIn L = r := by
    have hswap : ∑ L ∈ L_set, bIn L = ∑ j : Fin r, (L_set.filter fun L ↦ b j ∈ L).card := by
      simp only [bIn, Finset.card_filter]; exact Finset.sum_comm
    have h1 : ∀ j : Fin r, (L_set.filter fun L ↦ b j ∈ L).card = 1 := fun j ↦
      le_antisymm (huniq_L (hb j)) (Finset.card_pos.mpr ⟨Submodule.span K {b j},
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
          Submodule.mem_span_singleton_self (b j)⟩⟩)
    simp [hswap, h1]
  have hsum_aIn_le : ∑ L ∈ L_set, aIn L ≤ r := by
    have hswap : ∑ L ∈ L_set, aIn L = ∑ i : Fin r, (L_set.filter fun L ↦ a i ∈ L).card := by
      simp only [aIn, Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]; exact (Finset.sum_le_sum fun i _ ↦ huniq_L (ha i)).trans (by simp)
  have hsum_eq : ∑ L ∈ L_set, bIn L = ∑ L ∈ L_set, aIn L :=
    le_antisymm (Finset.sum_le_sum hbIn_le_aIn) (hsum_aIn_le.trans_eq hsum_bIn.symm)
  have ha_in_Lset : ∀ i : Fin r, Submodule.span K {a i} ∈ L_set := fun i ↦ by
    have hswap : ∑ i' : Fin r, (L_set.filter fun L ↦ a i' ∈ L).card = r := by
      calc ∑ i' : Fin r, (L_set.filter fun L ↦ a i' ∈ L).card
          = ∑ L ∈ L_set, aIn L := by simp only [aIn, Finset.card_filter]; exact Finset.sum_comm
        _ = r := hsum_eq.symm.trans hsum_bIn
    have hle : ∀ i' ∈ (Finset.univ : Finset (Fin r)),
        (L_set.filter fun L ↦ a i' ∈ L).card ≤ 1 := fun i' _ ↦ huniq_L (ha i')
    have hc1 := (Finset.sum_eq_sum_iff_of_le hle).mp (by simpa using hswap) i (Finset.mem_univ i)
    obtain ⟨L, hL⟩ := Finset.card_eq_one.mp hc1
    rcases Finset.mem_filter.mp (hL ▸ Finset.mem_singleton_self L) with ⟨hL_in, hai_in⟩
    rwa [hspan_eq_of_mem (ha i) hL_in hai_in]
  have hcard_fiber : ∀ L : Submodule K V,
      Fintype.card {i : Fin r // Submodule.span K {a i} = L} =
        Fintype.card {j : Fin r // Submodule.span K {b j} = L} := fun L ↦ by
    by_cases hL : L ∈ L_set
    · have ha_iff : ∀ i : Fin r, Submodule.span K {a i} = L ↔ a i ∈ L := fun i ↦
        ⟨fun h ↦ h ▸ Submodule.mem_span_singleton_self _, hspan_eq_of_mem (ha i) hL⟩
      have hb_iff : ∀ j : Fin r, Submodule.span K {b j} = L ↔ b j ∈ L := fun j ↦
        ⟨fun h ↦ h ▸ Submodule.mem_span_singleton_self _, hspan_eq_of_mem (hb j) hL⟩
      have h_eq := ((Finset.sum_eq_sum_iff_of_le hbIn_le_aIn).mp hsum_eq L hL).symm
      simpa only [aIn, bIn, Fintype.card_subtype, ha_iff, hb_iff] using h_eq
    · have : IsEmpty {i : Fin r // Submodule.span K {a i} = L} :=
        ⟨fun ⟨i, hi⟩ ↦ hL (hi ▸ ha_in_Lset i)⟩
      have : IsEmpty {j : Fin r // Submodule.span K {b j} = L} :=
        ⟨fun ⟨j, hj⟩ ↦ hL (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      simp
  let ef (L : Submodule K V) := Fintype.equivOfCardEq (hcard_fiber L)
  exact ⟨Equiv.ofFiberEquiv ef, fun i ↦
    (Equiv.ofFiberEquiv_map ef i).symm ▸ Submodule.mem_span_singleton_self (a i)⟩

end KruskalPermutation
end Module

namespace TensorProduct

/-- Predicate asserting that `T : V₁ ⊗[R] V₂` is a sum of `r` elementary tensors. -/
def HasTmulRankAtMost (R V₁ V₂ : Type*) [CommSemiring R] [AddCommMonoid V₁] [Module R V₁]
    [AddCommMonoid V₂] [Module R V₂] (r : ℕ) (T : V₁ ⊗[R] V₂) : Prop :=
  ∃ (x : Fin r → V₁) (y : Fin r → V₂), ∑ a : Fin r, x a ⊗ₜ[R] y a = T

/-- The binary tensor rank of `T : V₁ ⊗[R] V₂`, defined as the minimum `r : ℕ` such that
`HasTmulRankAtMost R V₁ V₂ r T`. -/
noncomputable def tmulRank (R V₁ V₂ : Type*) [CommSemiring R] [AddCommMonoid V₁] [Module R V₁]
    [AddCommMonoid V₂] [Module R V₂] (T : V₁ ⊗[R] V₂) : ℕ :=
  sInf {r : ℕ | HasTmulRankAtMost R V₁ V₂ r T}

/-- Canonical `R`-linear operator `Module.Dual R V₁ →ₗ[R] V₂` associated to `T : V₁ ⊗[R] V₂`,
sending `φ` to `TensorProduct.lid R V₂ (TensorProduct.map φ LinearMap.id T)`. -/
def dualEvalLeft (R V₁ V₂ : Type*) [CommSemiring R] [AddCommMonoid V₁] [Module R V₁]
    [AddCommMonoid V₂] [Module R V₂] (T : V₁ ⊗[R] V₂) : Module.Dual R V₁ →ₗ[R] V₂ where
  toFun φ := TensorProduct.lid R V₂ (TensorProduct.map φ LinearMap.id T)
  map_add' _ _ := by simp [TensorProduct.map_add_left]
  map_smul' _ _ := by simp [TensorProduct.map_smul_left]

section BinaryTensorRank

variable {R V₁ V₂ : Type*} [CommSemiring R] [AddCommMonoid V₁] [Module R V₁]
  [AddCommMonoid V₂] [Module R V₂]

@[simp, grind =]
theorem hasTmulRankAtMost_iff {r : ℕ} {T : V₁ ⊗[R] V₂} :
    HasTmulRankAtMost R V₁ V₂ r T ↔
      ∃ (x : Fin r → V₁) (y : Fin r → V₂), ∑ a : Fin r, x a ⊗ₜ[R] y a = T := Iff.rfl

theorem hasTmulRankAtMost_def (r : ℕ) (T : V₁ ⊗[R] V₂) :
    HasTmulRankAtMost R V₁ V₂ r T =
      (∃ (x : Fin r → V₁) (y : Fin r → V₂), ∑ a : Fin r, x a ⊗ₜ[R] y a = T) := rfl

theorem tmulRank_def (T : V₁ ⊗[R] V₂) :
    tmulRank R V₁ V₂ T = sInf {r : ℕ | HasTmulRankAtMost R V₁ V₂ r T} := rfl

/-- Existence of a finite elementary-tensor decomposition for every `T : V₁ ⊗[R] V₂`. -/
theorem exists_hasTmulRankAtMost (T : V₁ ⊗[R] V₂) : ∃ r : ℕ, HasTmulRankAtMost R V₁ V₂ r T :=
  TensorProduct.inductionOn T (fun x y ↦ ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩)
    fun _ _ ⟨r₁, x₁, y₁, h₁⟩ ⟨r₂, x₂, y₂, h₂⟩ ↦
      ⟨r₁ + r₂, Fin.addCases x₁ x₂, Fin.addCases y₁ y₂, by rw [Fin.sum_univ_add, ← h₁, ← h₂]; simp⟩

/-- Monotonicity of `TensorProduct.HasTmulRankAtMost` in `r`. -/
theorem HasTmulRankAtMost.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {T : V₁ ⊗[R] V₂}
    (hT : HasTmulRankAtMost R V₁ V₂ r₁ T) : HasTmulRankAtMost R V₁ V₂ r₂ T := by
  rcases hT with ⟨x, y, rfl⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  exact ⟨Fin.addCases x (fun _ ↦ 0), Fin.addCases y (fun _ ↦ 0), by rw [Fin.sum_univ_add]; simp⟩

/-- Galois characterization of `tmulRank R V₁ V₂ T ≤ r`. -/
theorem tmulRank_le_iff {T : V₁ ⊗[R] V₂} {r : ℕ} :
    tmulRank R V₁ V₂ T ≤ r ↔ HasTmulRankAtMost R V₁ V₂ r T :=
  ⟨fun h ↦ HasTmulRankAtMost.mono h
    (Nat.sInf_mem (s := {k : ℕ | HasTmulRankAtMost R V₁ V₂ k T}) (exists_hasTmulRankAtMost T)),
   fun h ↦ Nat.sInf_le h⟩

@[simp]
theorem tmulRank_eq_zero_iff {T : V₁ ⊗[R] V₂} : tmulRank R V₁ V₂ T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, tmulRank_le_iff, hasTmulRankAtMost_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ by simpa using h.symm, fun h ↦ h ▸ ⟨Fin.elim0, Fin.elim0, by simp⟩⟩

theorem dualEvalLeft_def (T : V₁ ⊗[R] V₂) (φ : Module.Dual R V₁) :
    dualEvalLeft R V₁ V₂ T φ = TensorProduct.lid R V₂ (TensorProduct.map φ LinearMap.id T) := rfl

@[simp, grind =]
theorem dualEvalLeft_tmul (x : V₁) (y : V₂) (φ : Module.Dual R V₁) :
    dualEvalLeft R V₁ V₂ (x ⊗ₜ[R] y) φ = φ x • y := by simp [dualEvalLeft_def]

@[simp]
theorem dualEvalLeft_add (T₁ T₂ : V₁ ⊗[R] V₂) :
    dualEvalLeft R V₁ V₂ (T₁ + T₂) =
      dualEvalLeft R V₁ V₂ T₁ + dualEvalLeft R V₁ V₂ T₂ := by ext φ; simp [dualEvalLeft_def]

@[simp]
theorem dualEvalLeft_smul (c : R) (T : V₁ ⊗[R] V₂) :
    dualEvalLeft R V₁ V₂ (c • T) = c • dualEvalLeft R V₁ V₂ T := by ext φ; simp [dualEvalLeft_def]

end BinaryTensorRank

section SameUniverseBridge

universe u v

/-- Two-slot module family `Fin 2 → Type v` pairing `V₁` at slot `0` and `V₂` at slot `1`. -/
abbrev finTwoFamily (V₁ V₂ : Type v) : Fin 2 → Type v | 0 => V₁ | 1 => V₂

/-- `AddCommMonoid` instance on `TensorProduct.finTwoFamily`. -/
instance instAddCommMonoidFinTwoFamily (V₁ V₂ : Type v) [AddCommMonoid V₁] [AddCommMonoid V₂] :
    ∀ i : Fin 2, AddCommMonoid (finTwoFamily V₁ V₂ i)
  | 0 => inferInstanceAs (AddCommMonoid V₁) | 1 => inferInstanceAs (AddCommMonoid V₂)

/-- `Module` instance on `TensorProduct.finTwoFamily`. -/
instance instModuleFinTwoFamily (R : Type u) [CommSemiring R] (V₁ V₂ : Type v)
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂] :
    ∀ i : Fin 2, Module R (finTwoFamily V₁ V₂ i)
  | 0 => inferInstanceAs (Module R V₁) | 1 => inferInstanceAs (Module R V₂)

/-- `TensorProduct.tmulRank` coincides with `PiTensorProduct.tensorRank` along
`(PiTensorProduct.finTwoEquiv R _).symm`. -/
theorem tmulRank_eq_tensorRank_finTwoEquiv_symm (R : Type u) [CommSemiring R]
    (V₁ V₂ : Type v) [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    (T : V₁ ⊗[R] V₂) :
    tmulRank R V₁ V₂ T = PiTensorProduct.tensorRank R (finTwoFamily V₁ V₂)
      ((PiTensorProduct.finTwoEquiv R (finTwoFamily V₁ V₂)).symm T) := by
  have hiff : ∀ r, HasTmulRankAtMost R V₁ V₂ r T ↔
      PiTensorProduct.HasTensorRankAtMost R (finTwoFamily V₁ V₂) r
        ((PiTensorProduct.finTwoEquiv R (finTwoFamily V₁ V₂)).symm T) := fun r ↦ by
    rw [hasTmulRankAtMost_iff, PiTensorProduct.hasTensorRankAtMost_iff]
    refine ⟨fun ⟨x, y, hxy⟩ ↦ ⟨fun a ↦ Fin.cases (x a) (Fin.cases (y a) finZeroElim), ?_⟩,
      fun ⟨f, hf⟩ ↦ ⟨fun a ↦ f a 0, fun a ↦ f a 1, ?_⟩⟩
    · rw [← hxy, map_sum]; exact Finset.sum_congr rfl fun a _ ↦
        (PiTensorProduct.finTwoEquiv_symm_tmul (R := R) (M := finTwoFamily V₁ V₂) (x a) (y a)).symm
    · simpa [map_sum, PiTensorProduct.finTwoEquiv_tprod] using
        congrArg (PiTensorProduct.finTwoEquiv R (finTwoFamily V₁ V₂)) hf
  rw [tmulRank_def, PiTensorProduct.tensorRank_def]; simp only [hiff]

end SameUniverseBridge

section BinaryTensorRankField

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

private lemma dualEvalLeft_eq_zero_iff {T : V₁ ⊗[K] V₂} :
    dualEvalLeft K V₁ V₂ T = 0 ↔ T = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; ext φ; simp [dualEvalLeft_def]⟩
  by_contra hT
  obtain ⟨U₁, U₂, _, _, hT_mem⟩ := TensorProduct.exists_finite_submodule_of_setFinite
    ({T} : Set (V₁ ⊗[K] V₂)) (Set.finite_singleton T)
  obtain ⟨T₀, hT₀⟩ := hT_mem (Set.mem_singleton T)
  have hT₀_ne : T₀ ≠ 0 := fun hz ↦ hT (by rw [← hT₀, hz, map_zero])
  let b₁ := Module.finBasis K U₁; let b₂ := Module.finBasis K U₂; let b₁₂ := b₁.tensorProduct b₂
  have hex : ∃ p : Fin (Module.finrank K U₁) × Fin (Module.finrank K U₂), b₁₂.repr T₀ p ≠ 0 := by
    by_contra! hall; exact hT₀_ne (b₁₂.repr.injective (by ext p; simp [hall p]))
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hex
  obtain ⟨φ₁, hφ₁⟩ := (b₁.linearIndependent.map' U₁.subtype
    (Submodule.ker_subtype _)).exists_dual_forall_apply_eq_ite
  obtain ⟨φ₂, hφ₂⟩ := (b₂.linearIndependent.map' U₂.subtype
    (Submodule.ker_subtype _)).exists_dual_forall_apply_eq_ite
  have hφ₁' : ∀ i j, φ₁ i (b₁ j : V₁) = if i = j then 1 else 0 := hφ₁
  have hφ₂' : ∀ i j, φ₂ i (b₂ j : V₂) = if i = j then 1 else 0 := hφ₂
  have hexpand : T = ∑ p : Fin (Module.finrank K U₁) × Fin (Module.finrank K U₂),
      b₁₂.repr T₀ p • ((b₁ p.1 : V₁) ⊗ₜ[K] (b₂ p.2 : V₂)) := by
    have hsum := congrArg (TensorProduct.mapIncl U₁ U₂) (b₁₂.sum_repr T₀)
    rw [hT₀, map_sum] at hsum; refine hsum.symm.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    have hb12 : b₁₂ p = b₁ p.1 ⊗ₜ[K] b₂ p.2 := Module.Basis.tensorProduct_apply b₁ b₂ p.1 p.2
    rw [map_smul, hb12, TensorProduct.mapIncl, TensorProduct.map_tmul]; rfl
  have heval : φ₂ j₀ (dualEvalLeft K V₁ V₂ T (φ₁ i₀)) = b₁₂.repr T₀ (i₀, j₀) := by
    rw [hexpand, dualEvalLeft_def, map_sum, map_sum, map_sum]
    have hterm : ∀ p : Fin (Module.finrank K U₁) × Fin (Module.finrank K U₂),
        φ₂ j₀ (TensorProduct.lid K V₂ (TensorProduct.map (φ₁ i₀) LinearMap.id
          (b₁₂.repr T₀ p • ((b₁ p.1 : V₁) ⊗ₜ[K] (b₂ p.2 : V₂))))) =
          if p = (i₀, j₀) then b₁₂.repr T₀ p else 0 := fun ⟨i, j⟩ ↦ by
      simp only [map_smul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
        TensorProduct.lid_tmul, smul_eq_mul, hφ₁', hφ₂', Prod.mk.injEq]
      by_cases hi : i₀ = i <;> by_cases hj : j₀ = j <;> simp [hi, hj, eq_comm]
    simp_rw [hterm]; simp
  exact hij₀ (heval.symm.trans (by rw [h0]; simp))

/-- For every `T : V₁ ⊗[K] V₂`, `LinearMap.range (dualEvalLeft K V₁ V₂ T)` is finite-dimensional. -/
theorem finiteDimensional_range_dualEvalLeft (T : V₁ ⊗[K] V₂) :
    FiniteDimensional K (LinearMap.range (dualEvalLeft K V₁ V₂ T)) := by
  obtain ⟨r, x, y, rfl⟩ := exists_hasTmulRankAtMost T
  have hle : LinearMap.range (dualEvalLeft K V₁ V₂ (∑ a : Fin r, x a ⊗ₜ[K] y a)) ≤
      Submodule.span K (Set.range y) := by
    rintro _ ⟨φ, rfl⟩; rw [dualEvalLeft_def, map_sum, map_sum]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have : FiniteDimensional K (Submodule.span K (Set.range y)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range y)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Over any field `K`, `tmulRank K V₁ V₂ T` equals
`Module.finrank K (LinearMap.range (dualEvalLeft K V₁ V₂ T))`. -/
theorem tmulRank_eq_finrank_range_dualEvalLeft (T : V₁ ⊗[K] V₂) :
    tmulRank K V₁ V₂ T = Module.finrank K (LinearMap.range (dualEvalLeft K V₁ V₂ T)) := by
  classical
  have : FiniteDimensional K (LinearMap.range (dualEvalLeft K V₁ V₂ T)) :=
    finiteDimensional_range_dualEvalLeft T
  apply le_antisymm
  · rw [tmulRank_le_iff]
    let W₂ : Submodule K V₂ := LinearMap.range (dualEvalLeft K V₁ V₂ T)
    set r := Module.finrank K W₂; let bW : Module.Basis (Fin r) K W₂ := Module.finBasis K W₂
    obtain ⟨ψ, hψ⟩ := (bW.linearIndependent.map' W₂.subtype
      (Submodule.ker_subtype _)).exists_dual_forall_apply_eq_ite
    have hψ' : ∀ i j, ψ i (bW j : V₂) = if i = j then 1 else 0 := hψ
    let x_vec : Fin r → V₁ := fun i ↦
      TensorProduct.rid K V₁ (TensorProduct.map LinearMap.id (ψ i) T)
    have hx_eval : ∀ (Z : V₁ ⊗[K] V₂) (φ : Module.Dual K V₁) (i : Fin r),
        φ (TensorProduct.rid K V₁ (TensorProduct.map LinearMap.id (ψ i) Z)) =
          ψ i (dualEvalLeft K V₁ V₂ Z φ) := fun Z φ i ↦
      TensorProduct.inductionOn Z (fun v₁ v₂ ↦ by simp [dualEvalLeft_def, mul_comm])
        (fun z₁ z₂ hz₁ hz₂ ↦ by rw [map_add, map_add, map_add, hz₁, hz₂, dualEvalLeft_add]; simp)
    refine ⟨x_vec, fun i ↦ (bW i : V₂), ?_⟩
    rw [← sub_eq_zero, ← dualEvalLeft_eq_zero_iff (K := K)]; ext φ
    let w : W₂ := ⟨dualEvalLeft K V₁ V₂ T φ, ⟨φ, rfl⟩⟩
    have hw : (w : V₂) = ∑ a : Fin r, bW.repr w a • (bW a : V₂) := by
      have h1 := congrArg W₂.subtype (bW.sum_repr w); rw [map_sum] at h1; exact h1.symm
    have hcoeff : ∀ i : Fin r, ψ i (w : V₂) = bW.repr w i := fun i ↦ by
      rw [hw, map_sum]
      have hterm : ∀ a : Fin r, ψ i (bW.repr w a • (bW a : V₂)) =
          if i = a then bW.repr w a else 0 := fun a ↦ by
        rw [map_smul, smul_eq_mul, hψ']; by_cases hia : i = a <;> simp [hia]
      simp_rw [hterm]; simp
    have hrepr : dualEvalLeft K V₁ V₂ T φ = ∑ a : Fin r, φ (x_vec a) • (bW a : V₂) := by
      change (w : V₂) = _; rw [hw]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hx_eval T φ a, ← hcoeff a]
    simp [dualEvalLeft_def, map_sub, map_sum, ← hrepr]
  · obtain ⟨r, hr_eq⟩ : ∃ r, tmulRank K V₁ V₂ T = r := ⟨_, rfl⟩
    rw [hr_eq]; obtain ⟨x, y, rfl⟩ := tmulRank_le_iff.mp hr_eq.le
    have hle : LinearMap.range (dualEvalLeft K V₁ V₂ (∑ a : Fin r, x a ⊗ₜ[K] y a)) ≤
        Submodule.span K (Set.range y) := by
      rintro _ ⟨φ, rfl⟩; rw [dualEvalLeft_def, map_sum, map_sum]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have : FiniteDimensional K (Submodule.span K (Set.range y)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range y)
    have hset : Set.range y = ↑(Finset.univ.image y) := by ext; simp
    exact (Submodule.finrank_mono hle).trans
      (hset ▸ (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp)))

/-- **Sylvester's matrix rank inequality for sums of rank-one tensors.** Over any field `K`, for
`x : Fin n → V₁`, `y : Fin n → V₂`, and `α : Fin n → K` with support `S = {a | α a ≠ 0}`,
`finrank K (span K (x '' S)) + finrank K (span K (y '' S)) ≤
  S.ncard + tmulRank K V₁ V₂ (∑ a, α a • (x a ⊗ₜ[K] y a))`. -/
theorem finrank_span_add_finrank_span_le_card_add_tmulRank {n : ℕ}
    (x : Fin n → V₁) (y : Fin n → V₂) (α : Fin n → K) :
    let S : Set (Fin n) := {a : Fin n | α a ≠ 0}
    Module.finrank K (Submodule.span K (x '' S)) + Module.finrank K (Submodule.span K (y '' S)) ≤
      S.ncard + tmulRank K V₁ V₂ (∑ a : Fin n, α a • (x a ⊗ₜ[K] y a)) := by
  classical
  intro S_set; let S : Finset (Fin n) := Finset.univ.filter fun a ↦ α a ≠ 0
  have hS_coe : (S : Set (Fin n)) = S_set := by ext a; simp [S, S_set]
  rw [← hS_coe, Set.ncard_coe_finset]
  let g : Module.Dual K V₁ →ₗ[K] (S → K) :=
    { toFun φ a := α a.val * φ (x a.val)
      map_add' φ ψ := by ext a; simp [mul_add]
      map_smul' c φ := by ext a; simp [mul_left_comm] }
  let f : (S → K) →ₗ[K] V₂ :=
    { toFun c := ∑ a : S, c a • y a.val
      map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [Finset.smul_sum, smul_smul] }
  have hcomp : f.comp g = dualEvalLeft K V₁ V₂ (∑ a : Fin n, α a • (x a ⊗ₜ[K] y a)) := by
    ext φ; change (∑ a : S, (α a.val * φ (x a.val)) • y a.val) =
      TensorProduct.lid K V₂
        (TensorProduct.map φ LinearMap.id (∑ a : Fin n, α a • (x a ⊗ₜ[K] y a)))
    rw [map_sum, map_sum, Finset.univ_eq_attach,
      Finset.sum_attach S (fun i ↦ (α i * φ (x i)) • y i)]
    have hsplit : ∑ i ∈ S, (α i * φ (x i)) • y i = ∑ i : Fin n, α i • (φ (x i) • y i) := by
      simp_rw [mul_smul]; refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
      have hα0 : α i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hα0]
    exact hsplit.trans (Finset.sum_congr rfl fun i _ ↦ by simp)
  have hf_range : LinearMap.range f = Submodule.span K (y '' (S : Set (Fin n))) :=
    le_antisymm
      (by rintro _ ⟨c, rfl⟩; change (∑ a : S, c a • y a.val) ∈ _
          exact Submodule.sum_mem _ fun (a : S) _ ↦ Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr a.property))))
      (Submodule.span_le.mpr (by rintro _ ⟨a, ha, rfl⟩; exact
        ⟨Pi.single (⟨a, Finset.mem_coe.mp ha⟩ : S) 1, by simp [f, Pi.single_apply]⟩))
  let X_S : Submodule K V₁ := Submodule.span K (x '' (S : Set (Fin n)))
  have : FiniteDimensional K X_S :=
    FiniteDimensional.span_of_finite K ((Finset.finite_toSet S).image x)
  let h_eval : Module.Dual K X_S →ₗ[K] (S → K) :=
    { toFun ψ a := α a.val * ψ ⟨x a.val, Submodule.subset_span (Set.mem_image_of_mem x a.property)⟩
      map_add' _ _ := by ext a; simp [mul_add]
      map_smul' _ _ := by ext a; simp [mul_left_comm] }
  have hh_inj : Function.Injective h_eval := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro ψ hψ; ext ⟨v, hv⟩
    simp only [LinearMap.zero_apply]
    refine Submodule.span_induction (fun _ ⟨a, ha, hax⟩ ↦ ?_) (map_zero ψ)
      (fun u₁ u₂ hu₁ hu₂ ih₁ ih₂ ↦
        (map_add ψ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩).trans (by rw [ih₁, ih₂, add_zero]))
      (fun c u hu ih ↦ (map_smul ψ c ⟨u, hu⟩).trans (by rw [ih, smul_zero])) hv
    subst hax; have haS : a ∈ S := Finset.mem_coe.mp ha
    exact (mul_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hψ) ⟨a, haS⟩)).resolve_left
      (Finset.mem_filter.mp haS).2
  have hh_le_g : LinearMap.range h_eval ≤ LinearMap.range g := by
    rintro _ ⟨ψ, rfl⟩; obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (p := X_S) ψ
    refine ⟨φ, funext fun a ↦ ?_⟩
    have hφ_sub : φ (x a.val) =
        ψ ⟨x a.val, Submodule.subset_span (Set.mem_image_of_mem x a.property)⟩ := by
      simpa using LinearMap.congr_fun hφ
        ⟨x a.val, Submodule.subset_span (Set.mem_image_of_mem x a.property)⟩
    simp only [g, h_eval, LinearMap.coe_mk, AddHom.coe_mk, hφ_sub]
  have : FiniteDimensional K (LinearMap.range g) :=
    Submodule.finiteDimensional_of_le (le_top : LinearMap.range g ≤ ⊤)
  have hdim_g : Module.finrank K X_S ≤ Module.finrank K (LinearMap.range g) :=
    (Subspace.dual_finrank_eq).symm.trans_le
      (((LinearEquiv.ofInjective h_eval hh_inj).finrank_eq).trans_le
        (Submodule.finrank_mono hh_le_g))
  have hsylv := LinearMap.finrank_range_add_finrank_range_le f g
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hf_range, hcomp,
    ← tmulRank_eq_finrank_range_dualEvalLeft] at hsylv
  have hdim_X : Module.finrank K (Submodule.span K (x '' (S : Set (Fin n)))) ≤
      Module.finrank K (LinearMap.range g) := hdim_g
  omega

end BinaryTensorRankField
end TensorProduct

section VandermondeCircuits

private lemma sum_nodalWeight_mul_pow_eq_zero {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {t : Fin n → K} (ht : Function.Injective t) {r : ℕ} (hr : r + 1 < n) :
    ∑ a : Fin n, Lagrange.nodalWeight Finset.univ t a * t a ^ r = 0 := by
  classical
  have hvs : Set.InjOn t (Finset.univ : Finset (Fin n)) := ht.injOn
  let P : Polynomial K := Polynomial.X ^ r
  have hdeg : P.degree < ↑(Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (by omega)
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) hvs hdeg
  have hcoeff_P : P.coeff (n - 1) = 0 := by
    rw [show P = Polynomial.X ^ r from rfl, Polynomial.coeff_X_pow, ite_eq_right_iff]; omega
  have hcoeff_basis : ∀ a : Fin n,
      (Lagrange.basis Finset.univ t a).coeff (n - 1) = Lagrange.nodalWeight Finset.univ t a := by
    intro a
    have hnat : (Lagrange.basis Finset.univ t a).natDegree = n - 1 := by
      simpa using Lagrange.natDegree_basis hvs (Finset.mem_univ a)
    rw [← hnat, ← Polynomial.leadingCoeff, Lagrange.leadingCoeff_basis hvs (Finset.mem_univ a),
      Lagrange.nodalWeight, Finset.prod_inv_distrib]
  have hcoeff_rhs : (Lagrange.interpolate Finset.univ t (fun a ↦ P.eval (t a))).coeff (n - 1) =
      ∑ a : Fin n, Lagrange.nodalWeight Finset.univ t a * t a ^ r := by
    rw [Lagrange.interpolate_apply, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hcoeff_basis a, Polynomial.eval_pow,
      Polynomial.eval_X, mul_comm]
  exact (hcoeff_rhs.symm.trans
    (congrArg (fun q : Polynomial K ↦ q.coeff (n - 1)) hinterp.symm)).trans hcoeff_P

private lemma exists_fin_tuple_sum_eq {m : ℕ} (hm : 1 ≤ m) (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j)
    {r : ℕ} (hr : r ≤ ∑ j : Fin m, (d j - 1)) :
    ∃ p : ∀ j : Fin m, Fin (d j), ∑ j : Fin m, (p j : ℕ) = r := by
  classical
  suffices h : ∀ (S : Finset (Fin m)), S.Nonempty → ∀ k ≤ ∑ j ∈ S, (d j - 1),
      ∃ p : ∀ j : Fin m, Fin (d j), ∑ j ∈ S, (p j : ℕ) = k from
    h Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ r hr
  intro S; induction S using Finset.induction_on with
  | empty => intro hne; exact False.elim (Finset.not_nonempty_empty hne)
  | insert j₀ s hj₀ ih =>
    intro _ k hk; rw [Finset.sum_insert hj₀] at hk
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp only [Finset.sum_empty, add_zero] at hk
      have hkj : k < d j₀ := by have := hd j₀; omega
      exact ⟨fun j ↦ if hj : j = j₀ then ⟨k, hj ▸ hkj⟩ else ⟨0, hd j⟩, by simp⟩
    · let cur := min k (d j₀ - 1); have hcur : cur < d j₀ := by have := hd j₀; omega
      obtain ⟨p_rest, hp_rest⟩ := ih hs_ne (k - cur) (by omega)
      refine ⟨fun j ↦ if hj : j = j₀ then ⟨cur, hj ▸ hcur⟩ else p_rest j, ?_⟩
      rw [Finset.sum_insert hj₀]; simp only [↓reduceDIte]
      have hrest : ∑ x ∈ s, ((if hj : x = j₀
          then (⟨cur, hj ▸ hcur⟩ : Fin (d x)) else p_rest x : Fin (d x)) : ℕ) =
          ∑ x ∈ s, (p_rest x : ℕ) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [show x ≠ j₀ from fun h ↦ hj₀ (h ▸ hx)]
      rw [hrest, hp_rest]; omega

private lemma vandermondeCircuitCore {K : Type*} [Field K] [Infinite K] {m : ℕ} (hm : 1 ≤ m)
    (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j) :
    let n := (∑ j : Fin m, (d j - 1)) + 2
    let t : Fin n → K := fun a ↦ Infinite.natEmbedding K a.val
    let v : Fin n → ∀ j : Fin m, Fin (d j) → K := fun a j ↦ TauCeti.vandermondeVec (d j) (t a)
    let c : Fin n → K := fun a ↦ Lagrange.nodalWeight Finset.univ t a
    (∀ a, c a ≠ 0) ∧ (∀ a, v a ∈ PiTensorProduct.NonzeroFactors (fun j : Fin m ↦ Fin (d j) → K)) ∧
    (∑ a : Fin n, c a • (⨂ₜ[K] j, v a j)) = 0 ∧
    (∀ S : Set (Fin n), S ≠ Set.univ →
      LinearIndepOn K (fun a : Fin n ↦ c a • (⨂ₜ[K] j, v a j)) S) ∧
    (∀ S : Set (Fin n), S ≠ Set.univ → LinearIndepOn K (fun a : Fin n ↦ ⨂ₜ[K] j, v a j) S) ∧
    Module.finrank K (Submodule.span K (Set.range (fun a : Fin n ↦ ⨂ₜ[K] j, v a j))) = n - 1 ∧
    ∀ j : Fin m, Module.kruskalRank K (fun a ↦ v a j) = d j ∧
      Module.finrank K (Submodule.span K (Set.range (fun a ↦ v a j))) = d j := by
  classical
  intro n t v c
  have hn_def : n = (∑ j : Fin m, (d j - 1)) + 2 := rfl
  have hn2 : 2 ≤ n := by omega
  have ht : Function.Injective t := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  have hc_nz : ∀ a, c a ≠ 0 := fun a ↦ Lagrange.nodalWeight_ne_zero ht.injOn (Finset.mem_univ a)
  have hv_nz : ∀ a, v a ∈ PiTensorProduct.NonzeroFactors (fun j : Fin m ↦ Fin (d j) → K) :=
    fun a j hj ↦ by have h0 := congrFun hj ⟨0, hd j⟩; simp [v, TauCeti.vandermondeVec_apply] at h0
  have hdeg_le : ∀ p : (∀ j : Fin m, Fin (d j)), (∑ j : Fin m, (p j : ℕ)) ≤ n - 2 := fun p ↦ by
    have hsum : (∑ j : Fin m, (p j : ℕ)) ≤ ∑ j : Fin m, (d j - 1) :=
      Finset.sum_le_sum fun j _ ↦ by have := (p j).isLt; omega
    omega
  have hsum_zero : (∑ a : Fin n, c a • (⨂ₜ[K] j, v a j)) = 0 := by
    apply (PiTensorProduct.piFunEquiv (R := K) (fun j : Fin m ↦ Fin (d j))).injective
    rw [map_zero, map_sum]; ext p
    simp only [map_smul, PiTensorProduct.piFunEquiv_tprod_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, v, TauCeti.vandermondeVec_apply, Finset.prod_pow_eq_pow_sum]
    exact sum_nodalWeight_mul_pow_eq_zero hn2 ht (by have := hdeg_le p; omega)
  have hcircuit_compl : ∀ a₀ : Fin n,
      LinearIndepOn K (fun a : Fin n ↦ ⨂ₜ[K] j, v a j) ({a₀}ᶜ : Set (Fin n)) := by
    intro a₀; rw [LinearIndepOn, Fintype.linearIndependent_iff]; intro g hg
    let g' : Fin n → K := fun a ↦ if ha : a ∈ ({a₀}ᶜ : Set (Fin n)) then g ⟨a, ha⟩ else 0
    have hg_sum : ∑ a : Fin n, g' a • (⨂ₜ[K] j, v a j) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      have herase : ∑ a ∈ Finset.univ.erase a₀, g' a • (⨂ₜ[K] j, v a j) =
          ∑ x : ({a₀}ᶜ : Set (Fin n)), g x • (⨂ₜ[K] j, v x.val j) :=
        Finset.sum_bij (fun a ha ↦ ⟨a, Finset.ne_of_mem_erase ha⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun b _ ↦ ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩, rfl⟩)
          (fun a ha ↦ by simp [g', Finset.ne_of_mem_erase ha])
      rw [herase, hg, add_zero]; simp [g']
    have hpow_sum : ∀ r : Fin (n - 1), ∑ a ∈ Finset.univ.erase a₀, g' a * t a ^ (r : ℕ) = 0 := by
      intro ⟨r, hr⟩; obtain ⟨p, hp⟩ := exists_fin_tuple_sum_eq hm d hd (r := r) (by omega)
      have heval := congrFun (congrArg
        (PiTensorProduct.piFunEquiv (R := K) (fun j : Fin m ↦ Fin (d j))) hg_sum) p
      simp only [map_sum, map_smul, map_zero, PiTensorProduct.piFunEquiv_tprod_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        TauCeti.vandermondeVec_apply, Finset.prod_pow_eq_pow_sum, hp] at heval
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at heval
      have hg0_a₀ : g' a₀ * t a₀ ^ r = 0 := by simp [g']
      rwa [hg0_a₀, zero_add] at heval
    let es : Fin (n - 1) ≃ ↥(Finset.univ.erase a₀) := (Fintype.equivFinOfCardEq (by simp)).symm
    have hmat : ∀ r : Fin (n - 1), ∑ i : Fin (n - 1), g' (es i).val * t (es i).val ^ (r : ℕ) = 0 :=
      fun r ↦ by
        rw [es.sum_comp (fun x : ↥(Finset.univ.erase a₀) ↦ g' x.val * t x.val ^ (r : ℕ)),
          Finset.univ_eq_attach,
          Finset.sum_attach (Finset.univ.erase a₀) (fun a ↦ g' a * t a ^ (r : ℕ))]
        exact hpow_sum r
    have hg0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (ht.comp (Subtype.val_injective.comp es.injective)) hmat
    intro x
    have hx_eq := congrFun hg0
        (es.symm ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩)
    rw [Equiv.apply_symm_apply] at hx_eq
    simp only [g', x.property, ↓reduceDIte, Pi.zero_apply] at hx_eq; exact hx_eq
  have hcircuit_pure : ∀ S : Set (Fin n), S ≠ Set.univ →
      LinearIndepOn K (fun a : Fin n ↦ ⨂ₜ[K] j, v a j) S := fun S hS ↦ by
    obtain ⟨a₀, ha₀⟩ := Set.nonempty_compl.mpr hS
    exact (hcircuit_compl a₀).mono fun x hx hxa ↦ ha₀ (hxa ▸ hx)
  have hcircuit_smul : ∀ S : Set (Fin n), S ≠ Set.univ →
      LinearIndepOn K (fun a : Fin n ↦ c a • (⨂ₜ[K] j, v a j)) S := fun S hS ↦
    (hcircuit_pure S hS).units_smul fun x ↦ Units.mk0 (c x.val) (hc_nz x.val)
  have hspan_dim : Module.finrank K
      (Submodule.span K (Set.range (fun a : Fin n ↦ ⨂ₜ[K] j, v a j))) = n - 1 := by
    let a₀ : Fin n := ⟨0, by omega⟩
    let F : Fin n → ⨂[K] j : Fin m, (Fin (d j) → K) := fun a ↦ ⨂ₜ[K] j, v a j
    have ha₀_mem : F a₀ ∈ Submodule.span K (F '' ({a₀}ᶜ : Set (Fin n))) := by
      have h0 : c a₀ • F a₀ + ∑ a ∈ Finset.univ.erase a₀, c a • F a = 0 := by
        simpa [F] using (Finset.add_sum_erase Finset.univ (fun a ↦ c a • F a)
          (Finset.mem_univ a₀)).trans hsum_zero
      have hsol : F a₀ = -((c a₀)⁻¹ • ∑ a ∈ Finset.univ.erase a₀, c a • F a) := by
        have h2 := congrArg ((c a₀)⁻¹ • ·) (eq_neg_of_add_eq_zero_left h0)
        rwa [inv_smul_smul₀ (hc_nz a₀), smul_neg] at h2
      rw [hsol]
      refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a ha ↦ ?_))
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Finset.ne_of_mem_erase ha, rfl⟩)
    have hspan_eq : Submodule.span K (Set.range F) =
        Submodule.span K (F '' ({a₀}ᶜ : Set (Fin n))) :=
      le_antisymm (Submodule.span_le.mpr (by
        rintro _ ⟨a, rfl⟩; by_cases ha : a = a₀
        · subst ha; exact ha₀_mem
        · exact Submodule.subset_span ⟨a, ha, rfl⟩))
        (Submodule.span_mono (Set.image_subset_range _ _))
    have hrng : F '' ({a₀}ᶜ : Set (Fin n)) = Set.range (fun x : ↥({a₀}ᶜ : Set (Fin n)) ↦ F x.val) :=
      by ext; simp
    have h1 : Fintype.card ↥({a₀} : Set (Fin n)) = 1 := Fintype.card_ofSubsingleton ⟨a₀, rfl⟩
    rw [hspan_eq, hrng, finrank_span_eq_card (hcircuit_compl a₀), Fintype.card_compl_set,
      Fintype.card_fin, h1]
  have hmode : ∀ j : Fin m, Module.kruskalRank K (fun a ↦ v a j) = d j ∧
      Module.finrank K (Submodule.span K (Set.range (fun a ↦ v a j))) = d j := fun j ↦ by
    have hle : d j ≤ n := by
      have hj := Finset.single_le_sum (f := fun i : Fin m ↦ d i - 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have := hd j; omega
    have hkr : Module.kruskalRank K (fun a ↦ v a j) = d j := by
      simpa [v, min_eq_left hle] using Module.kruskalRank_vandermondeVec (K := K) (d := d j) ht
    have hdim_le : Module.finrank K (Submodule.span K (Set.range (fun a ↦ v a j))) ≤ d j :=
      (Submodule.finrank_le _).trans (Module.finrank_fin_fun K).le
    have hkr_le := Module.kruskalRank_le_finrank_span (K := K) (fun a ↦ v a j)
    exact ⟨hkr, by omega⟩
  exact ⟨hc_nz, hv_nz, hsum_zero, hcircuit_smul, hcircuit_pure, hspan_dim, hmode⟩

namespace PiTensorProduct

/-- **Derksen's Vandermonde sharpness circuit.** Over any infinite field `K`, for `1 ≤ m`,
dimensions `d : Fin m → ℕ` with `∀ j, 1 ≤ d j`, and `n = (∑ j, (d j - 1)) + 2`, there exist
Vandermonde vectors `v : Fin n → ∀ j : Fin m, Fin (d j) → K` and nonzero scalars `c : Fin n → K`
such that `∑ a, c a • (⨂ₜ[K] j, v a j) = 0`, every proper subset `S ≠ Set.univ` of `Fin n` is
`K`-linearly independent for `a ↦ c a • (⨂ₜ[K] j, v a j)` and `a ↦ ⨂ₜ[K] j, v a j` (forming a
circuit of span dimension `n - 1`), and in every mode `j` both `Module.kruskalRank` and `finrank`
of the span equal `d j`. -/
theorem exists_vandermonde_circuit {K : Type*} [Field K] [Infinite K] {m : ℕ} (hm : 1 ≤ m)
    (d : Fin m → ℕ) (hd : ∀ j, 1 ≤ d j) :
    let n := (∑ j : Fin m, (d j - 1)) + 2
    ∃ (v : Fin n → ∀ j : Fin m, Fin (d j) → K) (c : Fin n → K),
      (∀ a, c a ≠ 0) ∧ (∀ a, v a ∈ NonzeroFactors (fun j : Fin m ↦ Fin (d j) → K)) ∧
      (∑ a : Fin n, c a • (⨂ₜ[K] j, v a j)) = 0 ∧
      (∀ S : Set (Fin n), S ≠ Set.univ →
        LinearIndepOn K (fun a : Fin n ↦ c a • (⨂ₜ[K] j, v a j)) S) ∧
      (∀ S : Set (Fin n), S ≠ Set.univ → LinearIndepOn K (fun a : Fin n ↦ ⨂ₜ[K] j, v a j) S) ∧
      Module.finrank K (Submodule.span K (Set.range (fun a : Fin n ↦ ⨂ₜ[K] j, v a j))) = n - 1 ∧
      ∀ j : Fin m, Module.kruskalRank K (fun a ↦ v a j) = d j ∧
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ v a j))) = d j :=
  ⟨_, _, vandermondeCircuitCore (K := K) hm d hd⟩

end PiTensorProduct

namespace TensorPower

/-- **Derksen's symmetric Vandermonde sharpness circuit.** Over any infinite field `K`, for `1 ≤ m`,
`1 ≤ d₀`, and `n = m * (d₀ - 1) + 2`, there exist Vandermonde vectors `w : Fin n → Fin d₀ → K` and
nonzero scalars `c : Fin n → K` such that `∑ a, c a • tprodPow K m (w a) = 0`, every proper subset
`S ≠ Set.univ` of `Fin n` is `K`-linearly independent for `a ↦ c a • tprodPow K m (w a)` and
`a ↦ tprodPow K m (w a)`, the span has dimension `n - 1`, and both `Module.kruskalRank K w = d₀`
and `Module.finrank K (Submodule.span K (Set.range w)) = d₀`. -/
theorem exists_symmetric_vandermonde_circuit {K : Type*} [Field K] [Infinite K] {m : ℕ}
    (hm : 1 ≤ m) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
    let n := m * (d₀ - 1) + 2
    ∃ (w : Fin n → Fin d₀ → K) (c : Fin n → K),
      (∀ a, c a ≠ 0) ∧ (∀ a, w a ≠ 0) ∧ (∑ a : Fin n, c a • tprodPow K m (w a)) = 0 ∧
      (∀ S : Set (Fin n), S ≠ Set.univ →
        LinearIndepOn K (fun a : Fin n ↦ c a • tprodPow K m (w a)) S) ∧
      (∀ S : Set (Fin n), S ≠ Set.univ → LinearIndepOn K (fun a : Fin n ↦ tprodPow K m (w a)) S) ∧
      Module.finrank K (Submodule.span K (Set.range (fun a : Fin n ↦ tprodPow K m (w a)))) =
        n - 1 ∧
      Module.kruskalRank K w = d₀ ∧ Module.finrank K (Submodule.span K (Set.range w)) = d₀ := by
  classical
  have hcore := vandermondeCircuitCore (K := K) hm (fun _ : Fin m ↦ d₀) (fun _ ↦ hd₀)
  have hsum_eq : (∑ _ : Fin m, (d₀ - 1)) + 2 = m * (d₀ - 1) + 2 := by simp
  let e : Fin (m * (d₀ - 1) + 2) ≃ Fin ((∑ _ : Fin m, (d₀ - 1)) + 2) := finCongr hsum_eq.symm
  let t0 : Fin ((∑ _ : Fin m, (d₀ - 1)) + 2) → K := fun a ↦ Infinite.natEmbedding K a.val
  let w0 : Fin ((∑ _ : Fin m, (d₀ - 1)) + 2) → Fin d₀ → K :=
    fun a ↦ TauCeti.vandermondeVec d₀ (t0 a)
  let c0 : Fin ((∑ _ : Fin m, (d₀ - 1)) + 2) → K := fun a ↦ Lagrange.nodalWeight Finset.univ t0 a
  rcases hcore with ⟨hc0, hw0, hsum0, _, hcirc_pure0, hdim0, hmode0⟩
  let j₀ : Fin m := ⟨0, hm⟩
  have hpure : ∀ S : Set (Fin (m * (d₀ - 1) + 2)), S ≠ Set.univ →
      LinearIndepOn K (fun a ↦ tprodPow K m ((w0 ∘ e) a)) S := fun S hS ↦ by
    have hSe : e '' S ≠ Set.univ := fun heq ↦ hS <| Set.eq_univ_of_forall fun a ↦ by
      have : e a ∈ e '' S := heq.symm ▸ Set.mem_univ _
      rcases this with ⟨b, hb, hba⟩; exact e.injective hba ▸ hb
    exact (hcirc_pure0 (e '' S) hSe).comp (fun x : S ↦ ⟨e x.val, ⟨x.val, x.property, rfl⟩⟩)
      (fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)))
  refine ⟨w0 ∘ e, c0 ∘ e, fun a ↦ hc0 (e a), fun a ↦ hw0 (e a) j₀, ?_, ?_, hpure, ?_, ?_, ?_⟩
  · simpa [Function.comp_def, tprodPow_def] using
      (Equiv.sum_comp e fun a ↦ c0 a • tprodPow K m (w0 a)).trans hsum0
  · exact fun S hS ↦ (hpure S hS).units_smul fun x ↦ Units.mk0 (c0 (e x.val)) (hc0 (e x.val))
  · change Module.finrank K
      (Submodule.span K (Set.range ((fun b ↦ tprodPow K m (w0 b)) ∘ e))) = _
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    exact hdim0.trans (congrArg (· - 1) hsum_eq)
  · rw [Module.kruskalRank_comp_equiv]; exact (hmode0 j₀).1
  · rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]; exact (hmode0 j₀).2

end TensorPower
end VandermondeCircuits

section Witnesses

/-- Non-vacuity witness for Kruskal's permutation lemma on `Fin 2 → ℚ` with `n = r = 2` swapped
basis vectors. -/
theorem Module.exists_nontrivial_kruskal_permutation_rat :
    ∃ a b : Fin 2 → Fin 2 → ℚ, (∀ i, a i ≠ 0) ∧ (∀ j, b j ≠ 0) ∧ a ≠ b ∧
      ∃ σ : Fin 2 ≃ Fin 2, ∀ i, a i ∈ Submodule.span ℚ {b (σ i)} := by
  let a : Fin 2 → Fin 2 → ℚ := fun i ↦ Pi.single i (1 : ℚ)
  let b : Fin 2 → Fin 2 → ℚ := fun j ↦ Pi.single (Equiv.swap (0 : Fin 2) 1 j) (1 : ℚ)
  have ha : ∀ i, a i ≠ 0 := fun i h ↦ by have hi := congrFun h i; simp [a] at hi
  have hb : ∀ j, b j ≠ 0 := fun j h ↦ by
    have hj := congrFun h (Equiv.swap (0 : Fin 2) 1 j); simp [b] at hj
  have hab : a ≠ b := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [a, b] at h00
  have hsupp : ∀ f : Module.Dual ℚ (Fin 2 → ℚ),
      {j : Fin 2 | f (b j) ≠ 0}.ncard ≤
        2 - Module.finrank ℚ (Submodule.span ℚ (Set.range a)) + 1 →
      {i : Fin 2 | f (a i) ≠ 0}.ncard ≤ {j : Fin 2 | f (b j) ≠ 0}.ncard := fun f _ ↦ by
    have himg : (Equiv.swap (0 : Fin 2) 1) '' {i : Fin 2 | f (a i) ≠ 0} =
        {j : Fin 2 | f (b j) ≠ 0} := by
      ext j; simp only [Set.mem_image, Set.mem_ofPred_eq, a, b]
      exact ⟨fun ⟨i, hi, hij⟩ ↦ by subst hij; simpa using hi,
        fun hj ↦ ⟨Equiv.swap (0 : Fin 2) 1 j, by simpa using hj, Equiv.swap_apply_self _ _ _⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ (Equiv.injective _)]
  obtain ⟨_, σ, hσ⟩ := Module.exists_equiv_mem_span_of_support_le le_rfl ha hb hsupp
  exact ⟨a, b, ha, hb, hab, σ, hσ⟩

/-- Non-vacuity equality witness for Sylvester's binary tensor-rank inequality on `(Fin 2 → ℚ) ⊗
(Fin 2 → ℚ)`: `e₀ ⊗ e₀ + e₁ ⊗ (-e₀)` has support size `2`, spans of dimensions `2` and `1`, and
`tmulRank = 1` (`2 + 1 = 2 + 1`). -/
theorem TensorProduct.exists_nontrivial_sylvester_tmulRank_eq_rat :
    ∃ (x y : Fin 2 → Fin 2 → ℚ) (α : Fin 2 → ℚ), (∀ a, α a ≠ 0) ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range x)) +
        Module.finrank ℚ (Submodule.span ℚ (Set.range y)) =
        2 + TensorProduct.tmulRank ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)
          (∑ a : Fin 2, α a • (x a ⊗ₜ[ℚ] y a)) := by
  let x : Fin 2 → Fin 2 → ℚ := fun i ↦ Pi.single i (1 : ℚ)
  let y : Fin 2 → Fin 2 → ℚ := fun _ ↦ Pi.single 0 (1 : ℚ)
  let α : Fin 2 → ℚ := ![1, -1]
  have hα : ∀ a, α a ≠ 0 := fun a ↦ by fin_cases a <;> simp [α]
  have hx_dim : Module.finrank ℚ (Submodule.span ℚ (Set.range x)) = 2 := by
    have h1 := (Pi.basisFun ℚ (Fin 2)).span_eq
    have hx_eq : ⇑(Pi.basisFun ℚ (Fin 2)) = x := funext fun i ↦ Pi.basisFun_apply ℚ (Fin 2) i
    rw [hx_eq] at h1; rw [h1, finrank_top, Module.finrank_fin_fun]
  have hy_dim : Module.finrank ℚ (Submodule.span ℚ (Set.range y)) = 1 := by
    have hset : Set.range y = {Pi.single 0 (1 : ℚ)} := by ext v; simp [y]
    have hnz : (Pi.single 0 (1 : ℚ) : Fin 2 → ℚ) ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    rw [hset, finrank_span_singleton hnz]
  let T : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) := ∑ a : Fin 2, α a • (x a ⊗ₜ[ℚ] y a)
  have hT_eq : T = (x 0 - x 1) ⊗ₜ[ℚ] Pi.single 0 (1 : ℚ) := by
    dsimp only [T]; rw [Fin.sum_univ_two, sub_eq_add_neg, add_tmul, TensorProduct.neg_tmul]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, y, one_smul,
      neg_one_smul]
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have heval : TensorProduct.dualEvalLeft ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) T
        (LinearMap.proj (0 : Fin 2)) = 0 := by rw [h0]; simp [TensorProduct.dualEvalLeft_def]
    rw [hT_eq, TensorProduct.dualEvalLeft_tmul] at heval
    have h00 := congrFun heval 0; simp [x] at h00
  have hrank : TensorProduct.tmulRank ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) T = 1 :=
    le_antisymm (TensorProduct.tmulRank_le_iff.mpr ⟨fun _ ↦ x 0 - x 1, fun _ ↦ Pi.single 0 1,
      by simp [hT_eq]⟩) (Nat.pos_of_ne_zero (by rwa [Ne, TensorProduct.tmulRank_eq_zero_iff]))
  exact ⟨x, y, α, hα, by rw [hx_dim, hy_dim, hrank]⟩

/-- Positive and negative witnesses for `TensorProduct.HasTmulRankAtMost` at rank `1` over `ℚ`:
`e₀ ⊗ e₀` has binary tensor rank at most `1`, whereas `e₀ ⊗ e₀ + e₁ ⊗ e₁` has rank `2`. -/
theorem TensorProduct.exists_hasTmulRankAtMost_rat_witnesses :
    ∃ T₁ T₂ : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ),
      TensorProduct.HasTmulRankAtMost ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) 1 T₁ ∧
      ¬ TensorProduct.HasTmulRankAtMost ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) 1 T₂ := by
  let e : Fin 2 → Fin 2 → ℚ := fun i ↦ Pi.single i (1 : ℚ)
  let T₂ : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) := e 0 ⊗ₜ[ℚ] e 0 + e 1 ⊗ₜ[ℚ] e 1
  refine ⟨e 0 ⊗ₜ[ℚ] e 0, T₂, ⟨fun _ ↦ e 0, fun _ ↦ e 0, by simp⟩, fun h1 ↦ ?_⟩
  have htop : LinearMap.range (TensorProduct.dualEvalLeft ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) T₂) = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ ⟨v 0 • LinearMap.proj (0 : Fin 2) + v 1 • LinearMap.proj (1 : Fin 2),
      by ext j; fin_cases j <;> simp [T₂, e]⟩
  have hdim : Module.finrank ℚ
      (LinearMap.range (TensorProduct.dualEvalLeft ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) T₂)) = 2 := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hle := TensorProduct.tmulRank_le_iff.mpr h1
  rw [TensorProduct.tmulRank_eq_finrank_range_dualEvalLeft, hdim] at hle; omega

/-- Non-vacuity witness for Derksen's circuit over `ℚ` with `m = 2`, `d = ![2, 2]`, `n = 4`. -/
theorem PiTensorProduct.exists_nontrivial_vandermonde_circuit_rat :
    ∃ (v : Fin 4 → ∀ _ : Fin 2, Fin 2 → ℚ) (c : Fin 4 → ℚ),
      (∀ a, c a ≠ 0) ∧ (∑ a : Fin 4, c a • (⨂ₜ[ℚ] j, v a j)) = 0 ∧
      (∀ S : Set (Fin 4), S ≠ Set.univ →
        LinearIndepOn ℚ (fun a : Fin 4 ↦ c a • (⨂ₜ[ℚ] j, v a j)) S) ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range (fun a : Fin 4 ↦ ⨂ₜ[ℚ] j, v a j))) = 3 ∧
      ∀ j : Fin 2, Module.kruskalRank ℚ (fun a ↦ v a j) = 2 := by
  obtain ⟨v, c, hc, _, hsum, hcirc, _, hdim, hmode⟩ :=
    PiTensorProduct.exists_vandermonde_circuit (K := ℚ) (m := 2) (by omega)
      (fun _ ↦ 2) (fun _ ↦ by omega)
  exact ⟨v, c, hc, hsum, hcirc, hdim, fun j ↦ (hmode j).1⟩

end Witnesses
