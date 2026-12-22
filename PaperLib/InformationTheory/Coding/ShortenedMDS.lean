/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy

/-!
# Shortened Subcodes and Full-Support Subcodes of MDS Linear Codes

This module establishes dimension, cardinality, and full-support existence theorems for
Maximum Distance Separable (`IsMDS`) linear codes over finite fields:

1. **Shortened MDS subcodes**: exact dimension `T.ncard - (Fintype.card ι - Module.finrank F C)`
   and cardinality `Fintype.card F ^ (T.ncard - (Fintype.card ι - Module.finrank F C))` of
   `shorten C T` whenever `Fintype.card ι - Module.finrank F C ≤ T.ncard`.
2. **Full-weight codewords and full-support subcodes**: every `[m, k, m - k + 1]_q` MDS code over
   a finite field of cardinality `q` with `m ≤ q` contains a codeword of full Hamming weight `m`
   and an `r`-dimensional full-support subcode for every `1 ≤ r ≤ k`.
3. **Concrete examples and sharpness**: verifies full-support `2`-dimensional subcodes in the
   `[5, 3, 3]_5` Reed–Solomon MDS code over `ZMod 5` and shows via the `[3, 2, 2]_2`
   single-parity-check MDS code over `ZMod 2` that `m ≤ q` is sharp.

## Main results

* `InformationTheory.finrank_shorten_of_isMDS`,
  `InformationTheory.natCard_shorten_of_isMDS`:
  exact dimension and cardinality of shortened MDS subcodes.
* `InformationTheory.exists_hammingNorm_eq_card_of_isMDS`,
  `InformationTheory.exists_subcode_subcodeSupport_eq_univ_of_isMDS`,
  `InformationTheory.exists_subcode_ncard_subcodeSupport_eq_card_of_isMDS`:
  existence of full-weight codewords and full-support `r`-dimensional subcodes when `m ≤ q`.
* `InformationTheory.exists_subcode_ncard_subcodeSupport_eq_card_reedSolomonCode_zmod_five`,
  `InformationTheory.not_exists_hammingNorm_eq_card_singleParityCheckCode_zmod_two_fin_three`:
  concrete Reed–Solomon example and sharpness counterexample for `m ≤ q`.

## References

* V. K. Wei, *Generalized Hamming weights for linear codes* (1991), IEEE Transactions on
  Information Theory 37(5), 1412–1418, doi:10.1109/18.133259.
* M. F. Ezerman, M. Grassl, and P. Solé, *The weights in MDS codes* (2010), IEEE Transactions on
  Information Theory 57(1), 392–396, doi:10.1109/tit.2010.2090246.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes* (1977),
  North-Holland, Amsterdam, doi:10.1016/s0924-6509(08)x7030-8, ISBN 0444851933.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes* (2003), Cambridge
  University Press, ISBN 9780521782807.
* R. M. Roth, *Introduction to Coding Theory* (2006), Cambridge University Press,
  doi:10.1017/cbo9780511808968, ISBN 0-521-84504-1.
* Xu Pan, Hao Chen, Hongwei Liu, Shengwei Liu, *Optimal Few-GHW Linear Codes and Their Subcode
  Support Weight Distributions*, arXiv:2408.10005 (2024) (source licensed under CC0 1.0).

## Tags

coding theory, MDS code, shortened code, generalized Hamming weight, full-weight codeword
-/

public section

namespace InformationTheory

open TauCeti

section ShortenedAndFullSupportMDS

private lemma finrank_le_card_of_linearCode {F ι : Type*} [Field F] [Fintype ι]
    (C : LinearCode F ι) : Module.finrank F C ≤ Fintype.card ι := by
  simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C

private lemma pos_finrank_of_ne_bot {F ι : Type*} [Field F] [Finite ι] {C : LinearCode F ι}
    (hC : C ≠ ⊥) : 1 ≤ Module.finrank F C := by
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  exact Module.finrank_pos

/-- Dimension of the shortened subcode `shorten C T` of an MDS code `C` whenever
`Fintype.card ι - Module.finrank F C ≤ T.ncard`. -/
theorem finrank_shorten_of_isMDS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hMDS : IsMDS C) {T : Set ι}
    (hT : Fintype.card ι - Module.finrank F C ≤ T.ncard) :
    Module.finrank F (shorten C T) = T.ncard - (Fintype.card ι - Module.finrank F C) := by
  classical
  -- Step 1: Extend `Tᶜ` to a `k`-element information set `I` of the MDS code `C`.
  have hk_le : Module.finrank F C ≤ Fintype.card ι := finrank_le_card_of_linearCode C
  have hcompl : T.ncard + Tᶜ.ncard = Fintype.card ι := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl T
  have hTc_le : Tᶜ.toFinset.card ≤ Module.finrank F C := by
    rw [← Set.ncard_eq_toFinset_card']
    omega
  obtain ⟨I_fin, hTc_sub, hI_card⟩ :=
    Finset.exists_superset_card_eq hTc_le hk_le
  let I : Set ι := (I_fin : Set ι)
  have hI_ncard : I.ncard = Module.finrank F C := by
    simpa [I] using hI_card
  have hI_info : IsInformationSet C I :=
    (isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS I hI_ncard
  -- Step 2: Restrict surjectivity of `puncture C I` to `puncture C Tᶜ = ⊤`.
  have hpunc_I : puncture C I = ⊤ := hI_info.puncture_eq_top
  have hpunc_Tc : puncture C Tᶜ = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    let z : I → F := fun i ↦ if hi : i.val ∈ Tᶜ then y ⟨i.val, hi⟩ else 0
    have hz : z ∈ puncture C I := hpunc_I ▸ Submodule.mem_top
    obtain ⟨x, hxC, hxz⟩ := mem_puncture.mp hz
    refine mem_puncture.mpr ⟨x, hxC, fun j ↦ ?_⟩
    have hjI : j.val ∈ I := Finset.mem_coe.mpr (hTc_sub (Set.mem_toFinset.mpr j.property))
    have h1 := hxz ⟨j.val, hjI⟩
    dsimp only [z] at h1
    rw [dite_eq_left j.property] at h1
    exact h1
  -- Step 3: Conclude via shortening-puncturing rank-nullity duality.
  have hrn := finrank_shorten_add_finrank_puncture_compl C T
  rw [hpunc_Tc, finrank_top, Module.finrank_fintype_fun_eq_card,
    Set.fintypeCard_eq_ncard] at hrn
  omega

/-- Exact cardinality `Fintype.card F ^ (T.ncard - (Fintype.card ι - Module.finrank F C))` of the
shortened subcode `shorten C T` of an MDS code `C` when
`Fintype.card ι - Module.finrank F C ≤ T.ncard`. -/
theorem natCard_shorten_of_isMDS {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} (hMDS : IsMDS C) {T : Set ι}
    (hT : Fintype.card ι - Module.finrank F C ≤ T.ncard) :
    Nat.card (shorten C T) =
      Fintype.card F ^ (T.ncard - (Fintype.card ι - Module.finrank F C)) := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    finrank_shorten_of_isMDS hMDS hT]

private def supportFinset {F ι : Type*} [Fintype ι] [Zero F] [DecidableEq F] (c : ι → F) :
    Finset ι :=
  Finset.univ.filter fun i ↦ c i ≠ 0

private lemma mem_supportFinset {F ι : Type*} [Fintype ι] [Zero F] [DecidableEq F] (c : ι → F)
    (i : ι) : i ∈ supportFinset c ↔ c i ≠ 0 := by
  simp [supportFinset]

private lemma card_supportFinset {F ι : Type*} [Fintype ι] [Zero F] [DecidableEq F] (c : ι → F) :
    (supportFinset c).card = hammingNorm c :=
  rfl

private lemma natCard_shorten_eq_card_filter_add_one {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) [DecidablePred (· ∈ C)]
    (T : Finset ι) :
    Nat.card (shorten C (T : Set ι)) =
      ((Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ c ≠ 0).filter
        fun c ↦ supportFinset c ⊆ T).card + 1 := by
  classical
  let P : Finset (ι → F) := Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ supportFinset c ⊆ T
  let C_nz : Finset (ι → F) := Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ c ≠ 0
  have hsub_iff (c : ι → F) : supportFinset c ⊆ T ↔ ∀ i ∉ T, c i = 0 := by
    simp only [Finset.subset_iff, mem_supportFinset]
    exact ⟨fun h i hi ↦ by_contra fun hci ↦ hi (h hci),
      fun h i hci ↦ by_contra fun hi ↦ hci (h i hi)⟩
  let e : ↥(shorten C (T : Set ι)) ≃ ↥P :=
    { toFun := fun y ↦ ⟨fun i ↦ if hi : i ∈ T then y.val ⟨i, hi⟩ else 0, by
        obtain ⟨x, hxC, hx0, hxy⟩ := mem_shorten.mp y.property
        have heq : (fun i ↦ if hi : i ∈ T then y.val ⟨i, hi⟩ else 0) = x := by
          funext i
          by_cases hi : i ∈ T
          · exact (dite_eq_left hi).trans (hxy ⟨i, hi⟩).symm
          · exact (dite_eq_right hi).trans (hx0 i hi).symm
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, heq ▸ hxC, (hsub_iff _).mpr fun i hi ↦ dite_eq_right hi⟩⟩
      invFun := fun x ↦ ⟨fun j ↦ x.val j.val, by
        have hx := (Finset.mem_filter.mp (Finset.mem_coe.mp x.property)).2
        exact mem_shorten.mpr ⟨x.val, hx.1, (hsub_iff x.val).mp hx.2, fun _ ↦ rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext (funext fun j ↦ dite_eq_left j.property)
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        have hx := (Finset.mem_filter.mp (Finset.mem_coe.mp x.property)).2
        by_cases hi : i ∈ T
        · exact dite_eq_left hi
        · exact (dite_eq_right hi).trans ((hsub_iff x.val).mp hx.2 i hi).symm) }
  have hP_eq : P = insert 0 (C_nz.filter fun c ↦ supportFinset c ⊆ T) := by
    ext c
    simp only [P, C_nz, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hcC, hsupp⟩
      rcases eq_or_ne c 0 with rfl | hc0
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hcC, hc0⟩, hsupp⟩
    · rintro (rfl | ⟨⟨hcC, _⟩, hsupp⟩)
      · refine ⟨C.zero_mem, ?_⟩
        simp [supportFinset]
      · exact ⟨hcC, hsupp⟩
  have h0_not : (0 : ι → F) ∉ C_nz.filter fun c ↦ supportFinset c ⊆ T := by
    simp [C_nz]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hP_eq,
    Finset.card_insert_of_notMem h0_not]

/-- Every `[m, k, m - k + 1]_q` MDS code over a finite field `F` of cardinality `q` with `m ≤ q`
contains a full-weight codeword (`hammingNorm c = Fintype.card ι`). -/
theorem exists_hammingNorm_eq_card_of_isMDS {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} (hMDS : IsMDS C)
    (hm : Fintype.card ι ≤ Fintype.card F) :
    ∃ c ∈ C, hammingNorm c = Fintype.card ι := by
  classical
  -- Step 1: Count nonzero codewords `C_nz`.
  have hk_pos : 1 ≤ Module.finrank F C := pos_finrank_of_ne_bot hMDS.ne_bot
  have hk_le : Module.finrank F C ≤ Fintype.card ι := finrank_le_card_of_linearCode C
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  let C_fin : Finset (ι → F) := Finset.univ.filter fun c : ι → F ↦ c ∈ C
  let C_nz : Finset (ι → F) := Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ c ≠ 0
  have hC_fin_eq : C_fin = insert 0 C_nz := by
    ext c
    simp only [C_fin, C_nz, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp [C.zero_mem]
    · simp [hc0]
  have h0_not : (0 : ι → F) ∉ C_nz := by simp [C_nz]
  let eC : ↥C ≃ ↥C_fin :=
    { toFun := fun x ↦
        ⟨x.val, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)⟩
      invFun := fun x ↦ ⟨x.val, (Finset.mem_filter.mp (Finset.mem_coe.mp x.property)).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hC_card : C_fin.card = Fintype.card F ^ Module.finrank F C := by
    have h1 : Nat.card ↥C = Nat.card (C_fin : Set (ι → F)) := Nat.card_congr eC
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
    exact h1.symm
  have hC_nz_card : C_nz.card = Fintype.card F ^ Module.finrank F C - 1 := by
    rw [hC_fin_eq, Finset.card_insert_of_notMem h0_not] at hC_card
    omega
  -- Step 2: Count nonzero codewords `B i` vanishing at coordinate `i` via shortened MDS codes.
  let B : ι → Finset (ι → F) := fun i ↦ C_nz.filter fun c ↦ c i = 0
  have hB_card : ∀ i : ι, (B i).card = Fintype.card F ^ (Module.finrank F C - 1) - 1 := by
    intro i
    have hsub_iff (c : ι → F) : supportFinset c ⊆ Finset.univ.erase i ↔ c i = 0 := by
      simp only [Finset.subset_iff, mem_supportFinset, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact ⟨fun h ↦ by_contra fun hci ↦ h hci rfl, fun hci x hcx hxi ↦ hcx (hxi ▸ hci)⟩
    have hB_eq : B i = C_nz.filter fun c ↦ supportFinset c ⊆ Finset.univ.erase i :=
      Finset.filter_congr fun c _ ↦ (hsub_iff c).symm
    have hcard := natCard_shorten_eq_card_filter_add_one C (Finset.univ.erase i)
    have hT_ncard : ((Finset.univ.erase i : Finset ι) : Set ι).ncard = Fintype.card ι - 1 := by
      rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have hT_le : Fintype.card ι - Module.finrank F C ≤
        ((Finset.univ.erase i : Finset ι) : Set ι).ncard := by
      omega
    rw [natCard_shorten_of_isMDS hMDS hT_le, hT_ncard] at hcard
    have hexp : Fintype.card ι - 1 - (Fintype.card ι - Module.finrank F C) =
        Module.finrank F C - 1 := by omega
    rw [hexp, ← hB_eq] at hcard
    omega
  -- Step 3: Union bound over `i : ι` using `m ≤ q` yields a full-weight codeword.
  let U : Finset (ι → F) := Finset.univ.biUnion B
  have hU_le : U.card ≤ Fintype.card ι * (Fintype.card F ^ (Module.finrank F C - 1) - 1) := by
    calc U.card
        ≤ ∑ i : ι, (B i).card := Finset.card_biUnion_le
      _ = Fintype.card ι * (Fintype.card F ^ (Module.finrank F C - 1) - 1) := by
          simp [hB_card]
  have hU_lt : U.card < C_nz.card := by
    have hmul_le : Fintype.card ι * (Fintype.card F ^ (Module.finrank F C - 1) - 1) ≤
        Fintype.card F * (Fintype.card F ^ (Module.finrank F C - 1) - 1) :=
      Nat.mul_le_mul_right _ hm
    have hpow_eq : Fintype.card F * (Fintype.card F ^ (Module.finrank F C - 1) - 1) =
        Fintype.card F ^ Module.finrank F C - Fintype.card F := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', Nat.sub_add_cancel hk_pos]
    have hq_le_pow : Fintype.card F ≤ Fintype.card F ^ Module.finrank F C :=
      Nat.le_self_pow (by omega) _
    omega
  obtain ⟨c, hcC_nz, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
  have hcC : c ∈ C := (Finset.mem_filter.mp hcC_nz).2.1
  refine ⟨c, hcC, ?_⟩
  rw [← card_supportFinset]
  have hsupp_univ : supportFinset c = Finset.univ := by
    ext i
    simp only [mem_supportFinset, Finset.mem_univ, iff_true]
    intro hci
    exact hc_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨hcC_nz, hci⟩⟩)
  rw [hsupp_univ, Finset.card_univ]

/-- Every `[m, k, m - k + 1]_q` MDS code over a finite field `F` of cardinality `q` with `m ≤ q`
admits a full-support `r`-dimensional subcode `U ≤ C` (`subcodeSupport U = Set.univ`) for every
`1 ≤ r ≤ k`. -/
theorem exists_subcode_subcodeSupport_eq_univ_of_isMDS {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : LinearCode F ι} (hMDS : IsMDS C)
    (hm : Fintype.card ι ≤ Fintype.card F) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ Module.finrank F C) :
    ∃ U : LinearCode F ι,
      U ≤ C ∧ Module.finrank F U = r ∧ subcodeSupport U = Set.univ := by
  -- Step 1: Pick a full-weight codeword `c ∈ C` and form its `1`-dimensional span `L ≤ C`.
  obtain ⟨c, hcC, hcw⟩ := exists_hammingNorm_eq_card_of_isMDS hMDS hm
  have hc0 : c ≠ 0 := hammingNorm_pos_iff.mp (by
    have hk_pos : 1 ≤ Module.finrank F C := hr1.trans hr
    have hk_le : Module.finrank F C ≤ Fintype.card ι := finrank_le_card_of_linearCode C
    omega)
  let L : LinearCode F ι := Submodule.span F ({c} : Set (ι → F))
  have hLC : L ≤ C := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hcC)
  have hL_dim : Module.finrank F L = 1 := finrank_span_singleton hc0
  -- Step 2: Take a complement `W` of `L` in `C` and pick an `(r - 1)`-dimensional subcode `W₀ ≤ W`.
  let L' : Submodule F C := L.comap C.subtype
  have hL'_map : L'.map C.subtype = L := Submodule.map_comap_eq_self (by simpa using hLC)
  have hL'_dim : Module.finrank F L' = 1 := by
    rw [← hL'_map, Submodule.finrank_map_subtype_eq] at hL_dim
    exact hL_dim
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl L'
  have hW'_dim : Module.finrank F W' = Module.finrank F C - 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    omega
  let W : LinearCode F ι := W'.map C.subtype
  have hWC : W ≤ C := Submodule.map_subtype_le C W'
  have hW_dim : Module.finrank F W = Module.finrank F C - 1 := by
    rw [Submodule.finrank_map_subtype_eq, hW'_dim]
  obtain ⟨W₀, hW₀W, hW₀_dim⟩ := exists_subcode_finrank_eq W (by omega : r - 1 ≤ Module.finrank F W)
  -- Step 3: Set `U = L ⊔ W₀`; it has dimension `r` and inherits full support from `c`.
  let U : LinearCode F ι := L ⊔ W₀
  have hUC : U ≤ C := sup_le hLC (hW₀W.trans hWC)
  have hLW_inf : L ⊓ W = ⊥ := by
    rw [← hL'_map]
    have hmap_inf := Submodule.map_inf (p := L') (q := W') C.subtype C.subtype_injective
    rw [hcompl.inf_eq_bot, Submodule.map_bot] at hmap_inf
    exact hmap_inf.symm
  have hLW₀_inf : L ⊓ W₀ = ⊥ :=
    le_bot_iff.mp ((le_inf inf_le_left (inf_le_right.trans hW₀W)).trans hLW_inf.le)
  have hU_dim : Module.finrank F U = r := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L W₀
    rw [hLW₀_inf, hL_dim, hW₀_dim] at hadd
    simp only [finrank_bot, add_zero] at hadd
    dsimp only [U]
    omega
  have hsupp_c : Function.support c = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
    rw [← hammingNorm_eq_ncard_support, hcw]
    simp
  have hsupp_U : subcodeSupport U = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [← hsupp_c, ← subcodeSupport_span_singleton c]
    exact subcodeSupport_mono le_sup_left
  exact ⟨U, hUC, hU_dim, hsupp_U⟩

/-- Every `[m, k, m - k + 1]_q` MDS code over a finite field `F` of cardinality `q` with `m ≤ q`
admits a full-support `r`-dimensional subcode `U ≤ C` (`(subcodeSupport U).ncard = Fintype.card ι`)
for every `1 ≤ r ≤ k`. -/
theorem exists_subcode_ncard_subcodeSupport_eq_card_of_isMDS {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : LinearCode F ι} (hMDS : IsMDS C)
    (hm : Fintype.card ι ≤ Fintype.card F) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ Module.finrank F C) :
    ∃ U : LinearCode F ι,
      U ≤ C ∧ Module.finrank F U = r ∧ (subcodeSupport U).ncard = Fintype.card ι := by
  obtain ⟨U, hUC, hU_dim, hsupp_U⟩ :=
    exists_subcode_subcodeSupport_eq_univ_of_isMDS hMDS hm hr1 hr
  exact ⟨U, hUC, hU_dim, by simp [hsupp_U]⟩

end ShortenedAndFullSupportMDS

section ConcreteWitnesses

local instance instFactPrimeFiveShortenedMDS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete example for `exists_subcode_ncard_subcodeSupport_eq_card_of_isMDS`:
the `[5, 3, 3]_5` Reed–Solomon code admits a full-support `2`-dimensional subcode of support
cardinality `5`. -/
theorem exists_subcode_ncard_subcodeSupport_eq_card_reedSolomonCode_zmod_five :
    ∃ U : LinearCode (ZMod 5) (ZMod 5),
      U ≤ reedSolomonCode (id : ZMod 5 → ZMod 5) 3 ∧
        Module.finrank (ZMod 5) U = 2 ∧
        (subcodeSupport U).ncard = 5 := by
  let C := reedSolomonCode (id : ZMod 5 → ZMod 5) 3
  have hMDS : IsMDS C := isMDS_reedSolomonCode_zmod_five
  have hdim : Module.finrank (ZMod 5) C = 3 := finrank_reedSolomonCode_zmod_five
  obtain ⟨U, hUC, hUdim, hUsupp⟩ :=
    exists_subcode_ncard_subcodeSupport_eq_card_of_isMDS hMDS le_rfl (r := 2)
      (by decide) (by rw [hdim]; decide)
  rw [ZMod.card] at hUsupp
  exact ⟨U, hUC, hUdim, hUsupp⟩

/-- Sharpness witness for `exists_hammingNorm_eq_card_of_isMDS`: the `[3, 2, 2]_2`
single-parity-check code over `ZMod 2` is MDS with `Fintype.card (Fin 3) = 3 > 2`, and every
codeword has even weight so no codeword attains full weight `3`. -/
theorem not_exists_hammingNorm_eq_card_singleParityCheckCode_zmod_two_fin_three :
    IsMDS (singleParityCheckCode (ZMod 2) (Fin 3)) ∧
      ¬ ∃ c ∈ singleParityCheckCode (ZMod 2) (Fin 3),
        hammingNorm c = Fintype.card (Fin 3) := by
  refine ⟨isMDS_singleParityCheckCode (by decide), ?_⟩
  rintro ⟨c, hc, hcw⟩
  rw [Fintype.card_fin] at hcw
  have hAll : ∀ i : Fin 3, c i ≠ 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hsub : (Finset.univ.filter fun j : Fin 3 ↦ c j ≠ 0) ⊆ Finset.univ.erase i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      exact Finset.mem_erase.mpr ⟨fun hji ↦ hj.2 (hji ▸ hi), Finset.mem_univ j⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
    change hammingNorm c ≤ 2 at hle
    omega
  have h1 : ∀ i : Fin 3, c i = 1 := fun i ↦ by
    have hlt := ZMod.val_lt (c i)
    have hne : (c i).val ≠ 0 := fun hv ↦
      hAll i (by rw [← ZMod.natCast_zmod_val (c i), hv, Nat.cast_zero])
    have hv1 : (c i).val = 1 := by omega
    rw [← ZMod.natCast_zmod_val (c i), hv1, Nat.cast_one]
  rw [mem_singleParityCheckCode] at hc
  have hsum : (∑ i : Fin 3, c i) = 1 := by
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    decide
  exact one_ne_zero (hsum.symm.trans hc)

end ConcreteWitnesses

end InformationTheory
