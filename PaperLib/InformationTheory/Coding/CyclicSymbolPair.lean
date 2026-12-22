module

public import PaperLib.InformationTheory.Coding.BSymbolSingleton
public import PaperLib.InformationTheory.Coding.RepeatedRootCyclic

/-!
# Symbol-Pair Distance Bounds for Repeated-Root Cyclic Codes

This module establishes the Chen–Lin–Liu symbol-pair minimum distance lower bound
`d_p(C) ≥ d_H(C) + 3` for repeated-root cyclic codes of length `l * p^e` with prime minimum
Hamming distance `d_H(C) > 2`, together with concrete finite-field witnesses over `ZMod 3` and
`ZMod 5`.

## Main declarations

* `InformationTheory.repeatedRootCyclicCode_bSymbolMinDist_two_ge_add_three`: for `1 < l`,
  `Nat.Coprime l p`, `g ∣ X ^ (l * p ^ e) - 1`, prime `2 < d_H(C) < l * p ^ e - finrank F C`, and
  `l < d_H(C) ∨ X ^ l - 1 ∣ g`, the cyclic code `C = cyclicCodeOfGenPoly (l * p ^ e) g` satisfies
  `d_H(C) + 3 ≤ TauCeti.bSymbolMinDist 2 C`.
* `InformationTheory.repeatedRootCyclicCode_witness_len_six_zmod_three`,
  `InformationTheory.repeatedRootCyclicCode_witness_len_ten_zmod_five`: concrete witnesses verifying
  both parameters and the exact symbol-pair minimum distance `d_p = d_H + 3 = 6`.

## References

* Junru Ma, Jinquan Luo, *MDS Symbol-Pair Codes from Repeated-Root Cyclic Codes*,
  arXiv:2012.05050 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace InformationTheory

section SymbolPairLowerBound

private lemma monic_X_pow_sub_one {F : Type*} [Field F] {l : ℕ} (hl : 0 < l) :
    (X ^ l - 1 : F[X]).Monic := by
  have : NeZero l := ⟨Nat.ne_of_gt hl⟩
  simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne l)

private lemma exists_X_pow_sub_one_pow_factorization {F : Type*} [Field F] {l : ℕ} (hl : 0 < l)
    {f : F[X]} (hf0 : f ≠ 0) : ∃ t v, f = (X ^ l - 1) ^ t * v ∧ ¬ (X ^ l - 1 ∣ v) := by
  generalize hn : f.natDegree = n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hdvd : X ^ l - 1 ∣ f
    · obtain ⟨f₁, hf₁⟩ := hdvd
      have hf₁0 : f₁ ≠ 0 := fun h ↦ hf0 (by simp [hf₁, h])
      have hXl0 : (X ^ l - 1 : F[X]) ≠ 0 := (monic_X_pow_sub_one hl).ne_zero
      have hdeg_Xl : (X ^ l - 1 : F[X]).natDegree = l := by
        simpa only [C_1] using natDegree_X_pow_sub_C (n := l) (a := (1 : F))
      have hlt : f₁.natDegree < n := by
        rw [← hn, hf₁, natDegree_mul hXl0 hf₁0, hdeg_Xl]; omega
      obtain ⟨t, v, htv, hndvd⟩ := ih f₁.natDegree hlt hf₁0 rfl
      exact ⟨t + 1, v, by rw [hf₁, htv, pow_succ', mul_assoc], hndvd⟩
    · exact ⟨0, f, by simp, hdvd⟩

private lemma hammingNorm_sub_eq_hammingDist {R ι : Type*} [Ring R] [DecidableEq R] [Fintype ι]
    (x y : ι → R) : hammingNorm (x - y) = hammingDist x y := by
  simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]

private lemma two_mul_hammingNorm_le_bSymbolWeight_two_of_mod_eq {F : Type*} [Field F]
    [DecidableEq F] {l N j₀ : ℕ} (hl : 1 < l) (hN : 0 < N) {c : Fin (l * N) → F}
    (hmod : ∀ i : Fin (l * N), c i ≠ 0 → i.val % l = j₀) :
    2 * hammingNorm c ≤ TauCeti.bSymbolWeight 2 c := by
  have hl_pos : 0 < l := zero_lt_one.trans hl
  have : NeZero (l * N) := ⟨Nat.ne_of_gt (Nat.mul_pos hl_pos hN)⟩
  let σ := TauCeti.cyclicShiftPerm (l * N)
  let S : Finset (Fin (l * N)) := Finset.univ.filter fun i ↦ c i ≠ 0
  let S' : Finset (Fin (l * N)) := S.image σ.symm
  have hS_card : S.card = hammingNorm c := rfl
  have hS'_card : S'.card = hammingNorm c := by
    rw [Finset.card_image_of_injective _ σ.symm.injective, hS_card]
  have hdisj : Disjoint S S' := by
    rw [Finset.disjoint_left]
    intro k hkS hkS'
    rcases Finset.mem_image.mp hkS' with ⟨i, hiS, hki⟩
    have hik : σ k = i := by rw [← hki, σ.apply_symm_apply]
    have hk_mod : k.val % l = j₀ := hmod k (Finset.mem_filter.mp hkS).2
    have hi_mod : (σ k).val % l = j₀ := hik.symm ▸ hmod i (Finset.mem_filter.mp hiS).2
    have hσk_mod : (σ k).val % l = (k.val + 1) % l := by
      rw [TauCeti.cyclicShiftPerm_apply_val]
      exact if hlt : k.val + 1 < l * N then by rw [Nat.mod_eq_of_lt hlt]
      else by
        have heq : k.val + 1 = l * N := by have := k.isLt; omega
        rw [heq, Nat.mod_self, Nat.mul_mod_right l N, Nat.zero_mod]
    have hmod_eq : (k.val + 1) % l = k.val % l := by rw [← hσk_mod, hi_mod, hk_mod]
    have hdiv := (Nat.div_add_mod k.val l).symm
    have hlt_mod : k.val % l < l := Nat.mod_lt k.val hl_pos
    exact if hwrap : k.val % l + 1 < l then by
      have : k.val + 1 = (k.val % l + 1) + (k.val / l) * l := by
        rw [show (k.val % l + 1) + (k.val / l) * l = l * (k.val / l) + k.val % l + 1 by ring]; omega
      have h1 : (k.val + 1) % l = k.val % l + 1 := by
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
      omega
    else by
      have : k.val + 1 = (k.val / l + 1) * l := by
        rw [show (k.val / l + 1) * l = l * (k.val / l) + l by ring]; omega
      have h1 : (k.val + 1) % l = 0 := by rw [this, Nat.mul_mod_left]
      omega
  have hsub : S ∪ S' ⊆ Finset.univ.filter fun i ↦ TauCeti.bSymbolRead 2 (l * N) c i ≠ 0 := by
    intro k hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ k, (Finset.mem_union.mp hk).elim
      (fun hkS h0 ↦ by
        have hc0 := congrFun h0 ⟨0, by decide⟩
        simp only [TauCeti.bSymbolRead_apply, pow_zero, Equiv.Perm.one_apply, Pi.zero_apply]
          at hc0
        exact (Finset.mem_filter.mp hkS).2 hc0)
      (fun hkS' h0 ↦ by
        rcases Finset.mem_image.mp hkS' with ⟨i, hiS, rfl⟩
        have hc1 := congrFun h0 ⟨1, by decide⟩
        simp only [TauCeti.bSymbolRead_apply, pow_one, Pi.zero_apply] at hc1
        change c (σ (σ.symm i)) = 0 at hc1
        rw [σ.apply_symm_apply] at hc1
        exact (Finset.mem_filter.mp hiS).2 hc1)⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hS_card, hS'_card, ← hammingNorm,
    ← TauCeti.bSymbolWeight_def] at hcard_le
  omega

private lemma bSymbolWeight_comp_cyclicShiftPerm_pow (b n : ℕ) {α : Type*} [Zero α]
    [DecidableEq α] (y : Fin n → α) (m : ℕ) :
    TauCeti.bSymbolWeight b (y ∘ ⇑((TauCeti.cyclicShiftPerm n) ^ m)) =
      TauCeti.bSymbolWeight b y := by
  have hread : TauCeti.bSymbolRead b n (y ∘ ⇑((TauCeti.cyclicShiftPerm n) ^ m)) =
      (TauCeti.bSymbolRead b n y) ∘ ⇑((TauCeti.cyclicShiftPerm n) ^ m) := by
    ext i j
    simp only [TauCeti.bSymbolRead_apply, Function.comp_apply]
    congr 1
    change (((TauCeti.cyclicShiftPerm n) ^ m) * ((TauCeti.cyclicShiftPerm n) ^ j.val)) i =
      (((TauCeti.cyclicShiftPerm n) ^ j.val) * ((TauCeti.cyclicShiftPerm n) ^ m)) i
    rw [← pow_add, ← pow_add, add_comm]
  rw [TauCeti.bSymbolWeight_def, TauCeti.bSymbolWeight_def, hread, Equiv.hammingNorm_comp]

private lemma comp_cyclicShiftPerm_pow_mem {F : Type*} [Field F] {n : ℕ} (hn : 0 < n)
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C) {v : Fin n → F}
    (hv : v ∈ C) (k : ℕ) : v ∘ ⇑((TauCeti.cyclicShiftPerm n) ^ k) ∈ C := by
  have hpow : ∀ m (u : Fin n → F), u ∈ C →
      u ∘ ⇑(((TauCeti.cyclicShiftPerm n)⁻¹) ^ m) ∈ C := by
    intro m
    induction m with
    | zero => intro u hu; exact hu
    | succ m ih =>
      intro u hu
      have h1 : u ∘ ⇑(((TauCeti.cyclicShiftPerm n)⁻¹) ^ (m + 1)) =
          TauCeti.cyclicShift F n (u ∘ ⇑(((TauCeti.cyclicShiftPerm n)⁻¹) ^ m)) := by
        ext i; simp [pow_succ, Equiv.Perm.inv_def]
      rw [h1]; exact hC _ (ih u hu)
  have h1 : TauCeti.cyclicShiftPerm n = ((TauCeti.cyclicShiftPerm n)⁻¹) ^ (n - 1) := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left
      (by rw [← pow_succ', Nat.sub_add_cancel hn, TauCeti.cyclicShiftPerm_pow_self])
  have hcomp : v ∘ ⇑((TauCeti.cyclicShiftPerm n) ^ k) =
      v ∘ ⇑(((TauCeti.cyclicShiftPerm n)⁻¹) ^ ((n - 1) * k)) := by
    rw [pow_mul, ← h1]
  rw [hcomp]; exact hpow ((n - 1) * k) v hv

private lemma cyclicShiftPerm_pow_apply_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma hammingNorm_add_two_le_bSymbolWeight_two_of_mem_cyclicCodeOfGenPoly {F : Type*}
    [Field F] [DecidableEq F] {n : ℕ} (hn : 0 < n) {g : F[X]} (hg : g ∣ X ^ n - 1)
    {c : Fin n → F} (hc_mem : c ∈ TauCeti.cyclicCodeOfGenPoly n g) (hc_ne : c ≠ 0)
    (hc_le : hammingNorm c ≤ n - Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g)) :
    hammingNorm c + 2 ≤ TauCeti.bSymbolWeight 2 c := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  set C := TauCeti.cyclicCodeOfGenPoly n g
  have hC_cyc : TauCeti.IsCyclicCode C := TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg
  have hgn : g.natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hg
  have hfin : Module.finrank F C = n - g.natDegree := TauCeti.finrank_cyclicCodeOfGenPoly hg
  have hw_le_g : hammingNorm c ≤ g.natDegree := by omega
  have hw_pos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc_ne
  have hfin_pos : 0 < Module.finrank F C :=
    Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr fun h ↦
      hc_ne ((Submodule.mem_bot F).mp (h ▸ hc_mem)))
  have hw_lt_n : hammingNorm c < n := by omega
  have hlt_univ : (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0).card <
      (Finset.univ : Finset (Fin n)).card := by
    simpa only [hammingNorm, Finset.card_univ, Fintype.card_fin] using hw_lt_n
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  have hi₀_zero : c i₀ = 0 := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi₀
  let y : Fin n → F := c ∘ ⇑((TauCeti.cyclicShiftPerm n) ^ i₀.val)
  have hy_mem : y ∈ C := comp_cyclicShiftPerm_pow_mem hn hC_cyc hc_mem i₀.val
  have hy_wt : hammingNorm y = hammingNorm c :=
    Equiv.hammingNorm_comp ((TauCeti.cyclicShiftPerm n) ^ i₀.val) c
  have hy_bwt : TauCeti.bSymbolWeight 2 y = TauCeti.bSymbolWeight 2 c :=
    bSymbolWeight_comp_cyclicShiftPerm_pow 2 n c i₀.val
  have hy0 : y ⟨0, hn⟩ = 0 := by
    change c (((TauCeti.cyclicShiftPerm n) ^ i₀.val) ⟨0, hn⟩) = 0
    have hidx : ((TauCeti.cyclicShiftPerm n) ^ i₀.val) ⟨0, hn⟩ = i₀ :=
      Fin.ext (by rw [cyclicShiftPerm_pow_apply_val, zero_add, Nat.mod_eq_of_lt i₀.isLt])
    rw [hidx, hi₀_zero]
  let Sy : Finset (Fin n) := Finset.univ.filter fun k ↦ y k ≠ 0
  have hSy_ne : Sy.Nonempty := Finset.card_pos.mp (by change 0 < hammingNorm y; omega)
  let k₀ : Fin n := Sy.min' hSy_ne
  have hk₀_mem : k₀ ∈ Sy := Finset.min'_mem Sy hSy_ne
  have hk₀_ne : y k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_pos : 1 ≤ k₀.val := by
    by_contra hlt
    have hk0 : k₀ = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    exact hk₀_ne (hk0 ▸ hy0)
  let c₂ : Fin n → F := y ∘ ⇑((TauCeti.cyclicShiftPerm n) ^ k₀.val)
  have hc₂_mem : c₂ ∈ C := comp_cyclicShiftPerm_pow_mem hn hC_cyc hy_mem k₀.val
  have hc₂_wt : hammingNorm c₂ = hammingNorm c :=
    (Equiv.hammingNorm_comp ((TauCeti.cyclicShiftPerm n) ^ k₀.val) y).trans hy_wt
  have hc₂_bwt : TauCeti.bSymbolWeight 2 c₂ = TauCeti.bSymbolWeight 2 c :=
    (bSymbolWeight_comp_cyclicShiftPerm_pow 2 n y k₀.val).trans hy_bwt
  have hc₂_zero : c₂ ⟨0, hn⟩ ≠ 0 := by
    change y (((TauCeti.cyclicShiftPerm n) ^ k₀.val) ⟨0, hn⟩) ≠ 0
    have hidx : ((TauCeti.cyclicShiftPerm n) ^ k₀.val) ⟨0, hn⟩ = k₀ :=
      Fin.ext (by rw [cyclicShiftPerm_pow_apply_val, zero_add, Nat.mod_eq_of_lt k₀.isLt])
    rw [hidx]; exact hk₀_ne
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hc₂_last : c₂ lastIdx = 0 := by
    dsimp [c₂, lastIdx]
    have hidx : ((TauCeti.cyclicShiftPerm n) ^ k₀.val) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
        ⟨k₀.val - 1, by have := k₀.isLt; omega⟩ := Fin.ext (by
      rw [cyclicShiftPerm_pow_apply_val]
      dsimp only
      have : n - 1 + k₀.val = (k₀.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := k₀.isLt; omega)])
    rw [hidx]
    by_contra hne
    have hmem : (⟨k₀.val - 1, by have := k₀.isLt; omega⟩ : Fin n) ∈ Sy :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : k₀ ≤ ⟨k₀.val - 1, by have := k₀.isLt; omega⟩ := Finset.min'_le Sy _ hmem
    have hval : k₀.val ≤ k₀.val - 1 := hle
    omega
  have hex_ge : ∃ i₁ : Fin n, hammingNorm c ≤ i₁.val ∧ c₂ i₁ ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hpoly_ne : TauCeti.codewordToPoly c₂ ≠ 0 := fun h0 ↦
      hc₂_zero (congrFun (TauCeti.codewordToPoly_injective (h0.trans (map_zero _).symm)) ⟨0, hn⟩)
    have hdeg_lt : (TauCeti.codewordToPoly c₂).natDegree < hammingNorm c :=
      (Polynomial.natDegree_lt_iff_degree_lt hpoly_ne).mpr (by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        exact if hmn : m < n then by
          have := hnot ⟨m, hmn⟩ hm; rwa [TauCeti.coeff_codewordToPoly c₂ ⟨m, hmn⟩]
        else TauCeti.coeff_codewordToPoly_of_ge c₂ (Nat.not_lt.mp hmn))
    have hdvd_c₂ : g ∣ TauCeti.codewordToPoly c₂ := TauCeti.mem_cyclicCodeOfGenPoly.mp hc₂_mem
    have hle_deg := Polynomial.natDegree_le_of_dvd hdvd_c₂ hpoly_ne
    omega
  obtain ⟨i₁, hi₁_ge, hi₁_ne⟩ := hex_ge
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ c₂ i ≠ 0
  have hS₂_card : S₂.card = hammingNorm c := hc₂_wt
  have hex_zero_lt : ∃ j₀ : Fin n, j₀.val < hammingNorm c ∧ c₂ j₀ = 0 := by
    by_contra hnot
    push Not at hnot
    let Init : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < hammingNorm c
    have hInit_card : Init.card = hammingNorm c := by
      rw [← Finset.card_range (hammingNorm c)]
      refine Finset.card_bij (fun (j : Fin n) _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans hw_lt_n⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    have hssub : Init ⊂ S₂ :=
      (Finset.ssubset_iff_of_subset (fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot j (Finset.mem_filter.mp hj).2⟩)).mpr
        ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁_ne⟩, by simp [hi₁_ge]⟩
    have hlt_card := Finset.card_lt_card hssub
    omega
  obtain ⟨j₀, hj₀_lt, hj₀_zero⟩ := hex_zero_lt
  let Z₂ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < i₁.val ∧ c₂ j = 0
  have hZ₂_ne : Z₂.Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hj₀_lt hi₁_ge, hj₀_zero⟩⟩
  let z₂ : Fin n := Z₂.max' hZ₂_ne
  have hz₂_mem : z₂ ∈ Z₂ := Finset.max'_mem Z₂ hZ₂_ne
  obtain ⟨hz₂_lt, hz₂_zero⟩ := (Finset.mem_filter.mp hz₂_mem).2
  have hi₁_lt_last : i₁.val < n - 1 := by
    have := i₁.isLt
    have hne : i₁ ≠ lastIdx := fun h ↦ hi₁_ne (h ▸ hc₂_last)
    have hval_ne : i₁.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
    omega
  have hz₂_lt_last : z₂.val + 1 < n := by have := i₁.isLt; omega
  have hz₂_succ_ne : c₂ ⟨z₂.val + 1, hz₂_lt_last⟩ ≠ 0 := by
    exact if heq : z₂.val + 1 = i₁.val then by
      have hfin : (⟨z₂.val + 1, hz₂_lt_last⟩ : Fin n) = i₁ := Fin.ext heq
      rw [hfin]; exact hi₁_ne
    else fun h0 ↦ by
      have hmem : (⟨z₂.val + 1, hz₂_lt_last⟩ : Fin n) ∈ Z₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, h0⟩⟩
      have hle : (⟨z₂.val + 1, hz₂_lt_last⟩ : Fin n) ≤ z₂ := Finset.le_max' Z₂ _ hmem
      have hval : z₂.val + 1 ≤ z₂.val := hle
      omega
  have hz₂_notMem : z₂ ∉ insert lastIdx S₂ := by
    simp only [Finset.mem_insert, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h ↦ h.elim
      (fun h1 ↦ by have hv : z₂.val = n - 1 := congrArg Fin.val h1; omega)
      (fun h2 ↦ h2 hz₂_zero)
  have hlast_notMem : lastIdx ∉ S₂ := by simp [S₂, hc₂_last]
  have hsub : insert z₂ (insert lastIdx S₂) ⊆
      Finset.univ.filter fun i : Fin n ↦ TauCeti.bSymbolRead 2 n c₂ i ≠ 0 :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ((Finset.mem_insert.mp hi).elim
      (fun h h0 ↦ by
        subst h
        have hc1 := congrFun h0 ⟨1, by decide⟩
        rw [TauCeti.bSymbolRead_apply_val] at hc1
        have hidx : (⟨(z₂.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨z₂.val + 1, hz₂_lt_last⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hz₂_lt_last)
        rw [hidx] at hc1
        exact hz₂_succ_ne hc1)
      (fun h ↦ (Finset.mem_insert.mp h).elim
        (fun h1 h0 ↦ by
          subst h1
          have hc1 := congrFun h0 ⟨1, by decide⟩
          rw [TauCeti.bSymbolRead_apply_val] at hc1
          have hidx : (⟨(lastIdx.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ :=
            Fin.ext (by dsimp [lastIdx]; rw [Nat.sub_add_cancel hn, Nat.mod_self])
          rw [hidx] at hc1
          exact hc₂_zero hc1)
        (fun hiS h0 ↦ by
          have hc0 := congrFun h0 ⟨0, by decide⟩
          simp only [TauCeti.bSymbolRead_apply, pow_zero, Equiv.Perm.one_apply, Pi.zero_apply]
            at hc0
          exact (Finset.mem_filter.mp hiS).2 hc0)))⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hz₂_notMem, Finset.card_insert_of_notMem hlast_notMem,
    hS₂_card, ← hammingNorm, ← TauCeti.bSymbolWeight_def, hc₂_bwt] at hcard_le
  omega

/-- **Symbol-pair distance lower bound `d_p(C) ≥ d_H(C) + 3`**: if `d_H(C)` is prime,
`2 < d_H(C) < n - k`, and `l < d_H(C) ∨ X^l - 1 ∣ g`, then
`d_H(C) + 3 ≤ TauCeti.bSymbolMinDist 2 C`. -/
theorem repeatedRootCyclicCode_bSymbolMinDist_two_ge_add_three {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [CharP F p] [hp : Fact p.Prime] {l e : ℕ} (hl : 1 < l) (hcop : Nat.Coprime l p)
    {g : F[X]} (hg : g ∣ X ^ (l * p ^ e) - 1)
    (hd_prime :
      ((TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
        Set (Fin (l * p ^ e) → F)).hammingMinDist).Prime)
    (hd :
      2 < (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
        Set (Fin (l * p ^ e) → F)).hammingMinDist)
    (hk :
      (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
        Set (Fin (l * p ^ e) → F)).hammingMinDist <
        l * p ^ e - Module.finrank F (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g))
    (hcond :
      l < (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
        Set (Fin (l * p ^ e) → F)).hammingMinDist ∨ X ^ l - 1 ∣ g) :
    (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
        Set (Fin (l * p ^ e) → F)).hammingMinDist + 3 ≤
      TauCeti.bSymbolMinDist 2 (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
        Set (Fin (l * p ^ e) → F)) := by
  set C := TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g
  have hl_pos : 0 < l := zero_lt_one.trans hl
  have hN_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hn_pos : 0 < l * p ^ e := Nat.mul_pos hl_pos hN_pos
  have : NeZero (l * p ^ e) := ⟨Nat.ne_of_gt hn_pos⟩
  have hC_nontriv : (C : Set (Fin (l * p ^ e) → F)).Nontrivial := by
    by_contra hnot
    have h0 := Set.hammingMinDist_eq_zero_of_subsingleton (Set.not_nontrivial_iff.mp hnot)
    omega
  have hmin_add_three : ∀ c ∈ C,
      hammingNorm c = (C : Set (Fin (l * p ^ e) → F)).hammingMinDist →
      (C : Set (Fin (l * p ^ e) → F)).hammingMinDist + 3 ≤ TauCeti.bSymbolWeight 2 c := by
    intro c hc_mem hc_wt
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, hammingNorm_zero] at hc_wt; omega
    have hpoly_ne : TauCeti.codewordToPoly c ≠ 0 :=
      fun h0 ↦ hc_ne (TauCeti.codewordToPoly_injective (by simp [h0]))
    obtain ⟨t, v, hfac, hndvd⟩ := exists_X_pow_sub_one_pow_factorization hl_pos hpoly_ne
    have ht_lt : t < p ^ e := by
      have hv0 : v ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
      have hXl0 : (X ^ l - 1 : F[X]) ^ t ≠ 0 := ((monic_X_pow_sub_one hl_pos).pow t).ne_zero
      have hdeg_Xl : ((X ^ l - 1 : F[X]) ^ t).natDegree = t * l := by
        rw [(monic_X_pow_sub_one hl_pos).natDegree_pow]
        have : (X ^ l - 1 : F[X]).natDegree = l := by
          simpa only [C_1] using natDegree_X_pow_sub_C (n := l) (a := (1 : F))
        rw [this]
      have hdeg_c := TauCeti.natDegree_codewordToPoly_lt c
      rw [hfac, Polynomial.natDegree_mul hXl0 hv0, hdeg_Xl] at hdeg_c
      have htl : t * l < p ^ e * l := by rw [mul_comm (p ^ e) l]; omega
      exact Nat.lt_of_mul_lt_mul_right htl
    obtain ⟨hprod, hmod_imp⟩ := repeatedRootCyclicCode_minWeight_factorization p hl_pos hcop hg
      hc_mem hc_wt ht_lt hfac hndvd
    set Nv := hammingNorm (TauCeti.polyToCodeword l (v %ₘ (X ^ l - 1)))
    have hdvd_Nv : Nv ∣ (C : Set (Fin (l * p ^ e) → F)).hammingMinDist :=
      ⟨radixWeightFactor p t, by rw [← hc_wt, hprod, mul_comm]⟩
    have hu1 : Nv = 1 := (hd_prime.eq_one_or_self_of_dvd Nv hdvd_Nv).elim id fun hself ↦
      False.elim (hcond.elim
        (fun hlt_l ↦ by
          have hle_l : Nv ≤ l := by
            simpa only [Fintype.card_fin] using
              hammingNorm_le_card_fintype (x := TauCeti.polyToCodeword l (v %ₘ (X ^ l - 1)))
          omega)
        (fun hdvd_g ↦ by
          have ht_pos : 0 < t := (Nat.eq_zero_or_pos t).elim
            (fun ht0 ↦ False.elim (by
              rw [ht0, pow_zero, one_mul] at hfac
              exact hndvd (hdvd_g.trans (hfac ▸ TauCeti.mem_cyclicCodeOfGenPoly.mp hc_mem))))
            id
          have h2_le := two_le_radixWeightFactor_of_pos hp.out.two_le ht_pos
          have : 1 * Nv < radixWeightFactor p t * Nv :=
            Nat.mul_lt_mul_of_pos_right h2_le (by rw [hself]; omega)
          omega))
    obtain ⟨j₀, _, hj₀_mod⟩ := hmod_imp hu1
    have h2mul := two_mul_hammingNorm_le_bSymbolWeight_two_of_mod_eq hl hN_pos hj₀_mod
    omega
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hdist₀⟩ := Set.exists_hammingDist_eq_hammingMinDist hC_nontriv
  have hc₀_wt : hammingNorm (x₀ - y₀) = (C : Set (Fin (l * p ^ e) → F)).hammingMinDist := by
    rw [hammingNorm_sub_eq_hammingDist, hdist₀]
  have hd_add_three_le_n : (C : Set (Fin (l * p ^ e) → F)).hammingMinDist + 3 ≤ l * p ^ e :=
    (hmin_add_three (x₀ - y₀) (sub_mem hx₀ hy₀) hc₀_wt).trans (TauCeti.bSymbolWeight_le 2 _)
  obtain ⟨x, hx, y, hy, hxy, hdist_b⟩ :=
    TauCeti.exists_bSymbolDist_eq_bSymbolMinDist (b := 2) hC_nontriv
  let c : Fin (l * p ^ e) → F := x - y
  have hc_mem : c ∈ C := sub_mem hx hy
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hxy
  have hc_bwt : TauCeti.bSymbolWeight 2 c =
      TauCeti.bSymbolMinDist 2 (C : Set (Fin (l * p ^ e) → F)) := by
    rw [← hdist_b, TauCeti.bSymbolDist_eq_bSymbolWeight_sub]
  have hd_le_c : (C : Set (Fin (l * p ^ e) → F)).hammingMinDist ≤ hammingNorm c := by
    rw [← hammingDist_zero_right c]
    exact Set.hammingMinDist_le hc_mem (zero_mem C) hc_ne
  rw [← hc_bwt]
  rcases eq_or_lt_of_le hd_le_c with heq | hlt
  · exact hmin_add_three c hc_mem heq.symm
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq1 | hlt2
    · have hle_k : hammingNorm c ≤ l * p ^ e - Module.finrank F C := by omega
      have h2 := hammingNorm_add_two_le_bSymbolWeight_two_of_mem_cyclicCodeOfGenPoly hn_pos hg
        hc_mem hc_ne hle_k
      omega
    · by_cases hlt_n : hammingNorm c < l * p ^ e
      · have h1 := TauCeti.hammingNorm_add_sub_one_le_bSymbolWeight (b := 2) (n := l * p ^ e)
          (y := c) (by decide) (by omega) (hammingNorm_pos_iff.mpr hc_ne) (by omega)
        omega
      · have hfull : ∀ i : Fin (l * p ^ e), c i ≠ 0 := by
          intro i; by_contra hi0
          have hsub : (Finset.univ.filter fun j : Fin (l * p ^ e) ↦ c j ≠ 0) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
            exact ⟨i, Finset.mem_univ i, by simp [hi0]⟩
          have := Finset.card_lt_card hsub
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact hlt_n this
        have hb_full : TauCeti.bSymbolWeight 2 c = l * p ^ e := by
          rw [TauCeti.bSymbolWeight_def, hammingNorm, Finset.filter_true_of_mem (fun i _ h0 ↦ by
            have hc0 := congrFun h0 ⟨0, by decide⟩
            simp only [TauCeti.bSymbolRead_apply, pow_zero, Equiv.Perm.one_apply, Pi.zero_apply]
              at hc0
            exact hfull i hc0)]
          simp
        omega

end SymbolPairLowerBound

section Witnesses

/-- Concrete non-vacuity witness over `ZMod 3` of length `6 = 2 * 3^1`: the repeated-root cyclic
code generated by `g = (X ^ 2 - 1)^2` has dimension `2`, minimum Hamming distance `3`, and
minimum symbol-pair distance `6 = d_H + 3` via
`repeatedRootCyclicCode_bSymbolMinDist_two_ge_add_three`. -/
theorem repeatedRootCyclicCode_witness_len_six_zmod_three :
    let g : (ZMod 3)[X] := (X ^ 2 - 1) ^ 2
    let C := TauCeti.cyclicCodeOfGenPoly (2 * 3 ^ 1) g
    IsRepeatedRootConstacyclicCode 3 (1 : (ZMod 3)ˣ) C ∧
      Module.finrank (ZMod 3) C = 2 ∧
      (C : Set (Fin (2 * 3 ^ 1) → ZMod 3)).hammingMinDist = 3 ∧
      TauCeti.bSymbolMinDist 2 (C : Set (Fin (2 * 3 ^ 1) → ZMod 3)) = 6 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro g codeC
  have hg : g ∣ X ^ (2 * 3 ^ 1) - 1 := by
    refine ⟨X ^ 2 - 1, ?_⟩
    have hpow : (X ^ 2 - 1 : (ZMod 3)[X]) ^ 3 = X ^ (2 * 3 ^ 1) - 1 := by
      rw [pow_one, sub_pow_char, one_pow, ← pow_mul]
    rw [← hpow]; dsimp [g]; ring
  have hcyc : TauCeti.IsCyclicCode codeC := TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg
  have hrep : IsRepeatedRootConstacyclicCode 3 (1 : (ZMod 3)ˣ) codeC := by
    rw [isRepeatedRootConstacyclicCode_iff, TauCeti.isConstacyclicCode_one_iff_isCyclicCode]
    exact ⟨hcyc, by decide⟩
  have hdeg : g.natDegree = 4 := by
    have hm : (X ^ 2 - 1 : (ZMod 3)[X]).Monic := monic_X_pow_sub_one (by decide : 0 < 2)
    have hd : (X ^ 2 - 1 : (ZMod 3)[X]).natDegree = 2 := by
      simpa only [C_1] using natDegree_X_pow_sub_C (n := 2) (a := (1 : ZMod 3))
    dsimp [g]; rw [hm.natDegree_pow, hd]
  have hfin : Module.finrank (ZMod 3) codeC = 2 := by
    rw [TauCeti.finrank_cyclicCodeOfGenPoly hg, hdeg]; decide
  have hne : codeC ≠ ⊥ := fun hbot ↦ by
    have h0 := Submodule.finrank_eq_zero.mpr hbot; omega
  have hdist_eq := repeatedRootCyclicCode_hammingMinDist (F := ZMod 3) 3 (l := 2) (e := 1)
    (by decide) (by decide) hg hne
  have hr0 : reducedCodeDist 2 g 0 = ⊤ := by
    rw [reducedCodeDist_def, reducedGenPoly_X_pow_sub_one_pow (by decide) 2 0]; simp
  have hr1 : reducedCodeDist 2 g 1 = ⊤ := by
    rw [reducedCodeDist_def, reducedGenPoly_X_pow_sub_one_pow (by decide) 2 1]; simp
  have hr2 : reducedCodeDist 2 g 2 = 1 := by
    refine reducedCodeDist_eq_one_of_reducedGenPoly_eq_one (by decide) ?_
    rw [reducedGenPoly_X_pow_sub_one_pow (by decide) 2 2]; simp
  have hp2 : radixWeightFactor 3 2 = 3 :=
    radixWeightFactor_of_lt (by decide : 2 ≤ 3) (by decide : 2 < 3)
  have hinf : (Finset.range (3 ^ 1)).inf'
      (Finset.nonempty_range_iff.mpr (pow_ne_zero 1 (by decide)))
      (fun t ↦ (radixWeightFactor 3 t : WithTop ℕ) * reducedCodeDist 2 g t) =
      ((3 : ℕ) : WithTop ℕ) := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun t ht ↦ ?_)
    · refine (Finset.inf'_le _ (Finset.mem_range.mpr (by decide : 2 < 3 ^ 1))).trans ?_
      rw [hp2, hr2]; rfl
    · have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by
        have := Finset.mem_range.mp ht; omega
      rcases ht3 with rfl | rfl | rfl
      · rw [hr0, WithTop.mul_top (Nat.cast_ne_zero.mpr (radixWeightFactor_pos 3 0).ne')]
        exact le_top
      · rw [hr1, WithTop.mul_top (Nat.cast_ne_zero.mpr (radixWeightFactor_pos 3 1).ne')]
        exact le_top
      · simp [hp2, hr2]
  rw [hinf, Nat.cast_inj] at hdist_eq
  have hb_ge := repeatedRootCyclicCode_bSymbolMinDist_two_ge_add_three (F := ZMod 3) 3
    (l := 2) (e := 1) (by decide) (by decide) hg
    (by rw [hdist_eq]; exact Nat.prime_three)
    (by rw [hdist_eq]; decide)
    (by rw [hdist_eq, hfin]; decide)
    (Or.inr (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have hb_le : TauCeti.bSymbolMinDist 2 (codeC : Set (Fin (2 * 3 ^ 1) → ZMod 3)) ≤ 6 :=
    TauCeti.bSymbolMinDist_le_card 2 (codeC : Set (Fin (2 * 3 ^ 1) → ZMod 3))
  have hb_eq : TauCeti.bSymbolMinDist 2 (codeC : Set (Fin (2 * 3 ^ 1) → ZMod 3)) = 6 := by
    dsimp only [codeC] at hb_le ⊢
    rw [hdist_eq] at hb_ge
    omega
  exact ⟨hrep, hfin, hdist_eq, hb_eq⟩

/-- Concrete non-vacuity witness over `ZMod 5` of length `10 = 2 * 5^1`: the repeated-root cyclic
code generated by `g = (X ^ 2 - 1)^2` has dimension `6`, minimum Hamming distance `3`, and
minimum symbol-pair distance `6 = d_H + 3` via
`repeatedRootCyclicCode_bSymbolMinDist_two_ge_add_three`. -/
theorem repeatedRootCyclicCode_witness_len_ten_zmod_five :
    let g : (ZMod 5)[X] := (X ^ 2 - 1) ^ 2
    let C := TauCeti.cyclicCodeOfGenPoly (2 * 5 ^ 1) g
    IsRepeatedRootConstacyclicCode 5 (1 : (ZMod 5)ˣ) C ∧
      Module.finrank (ZMod 5) C = 6 ∧
      (C : Set (Fin (2 * 5 ^ 1) → ZMod 5)).hammingMinDist = 3 ∧
      TauCeti.bSymbolMinDist 2 (C : Set (Fin (2 * 5 ^ 1) → ZMod 5)) = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro g codeC
  have hg : g ∣ X ^ (2 * 5 ^ 1) - 1 := by
    refine ⟨(X ^ 2 - 1) ^ 3, ?_⟩
    have hpow : (X ^ 2 - 1 : (ZMod 5)[X]) ^ 5 = X ^ (2 * 5 ^ 1) - 1 := by
      rw [pow_one, sub_pow_char, one_pow, ← pow_mul]
    rw [← hpow]; dsimp [g]; ring
  have hcyc : TauCeti.IsCyclicCode codeC := TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg
  have hrep : IsRepeatedRootConstacyclicCode 5 (1 : (ZMod 5)ˣ) codeC := by
    rw [isRepeatedRootConstacyclicCode_iff, TauCeti.isConstacyclicCode_one_iff_isCyclicCode]
    exact ⟨hcyc, by decide⟩
  have hdeg : g.natDegree = 4 := by
    have hm : (X ^ 2 - 1 : (ZMod 5)[X]).Monic := monic_X_pow_sub_one (by decide : 0 < 2)
    have hd : (X ^ 2 - 1 : (ZMod 5)[X]).natDegree = 2 := by
      simpa only [C_1] using natDegree_X_pow_sub_C (n := 2) (a := (1 : ZMod 5))
    dsimp [g]; rw [hm.natDegree_pow, hd]
  have hfin : Module.finrank (ZMod 5) codeC = 6 := by
    rw [TauCeti.finrank_cyclicCodeOfGenPoly hg, hdeg]; decide
  have hne : codeC ≠ ⊥ := fun hbot ↦ by
    have h0 := Submodule.finrank_eq_zero.mpr hbot; omega
  have hdist_eq := repeatedRootCyclicCode_hammingMinDist (F := ZMod 5) 5 (l := 2) (e := 1)
    (by decide) (by decide) hg hne
  have hr0 : reducedCodeDist 2 g 0 = ⊤ := by
    rw [reducedCodeDist_def, reducedGenPoly_X_pow_sub_one_pow (by decide) 2 0]; simp
  have hr1 : reducedCodeDist 2 g 1 = ⊤ := by
    rw [reducedCodeDist_def, reducedGenPoly_X_pow_sub_one_pow (by decide) 2 1]; simp
  have hr2 : reducedCodeDist 2 g 2 = 1 := by
    refine reducedCodeDist_eq_one_of_reducedGenPoly_eq_one (by decide) ?_
    rw [reducedGenPoly_X_pow_sub_one_pow (by decide) 2 2]; simp
  have hr3 : reducedCodeDist 2 g 3 = 1 := by
    refine reducedCodeDist_eq_one_of_reducedGenPoly_eq_one (by decide) ?_
    rw [reducedGenPoly_X_pow_sub_one_pow (by decide) 2 3]; simp
  have hr4 : reducedCodeDist 2 g 4 = 1 := by
    refine reducedCodeDist_eq_one_of_reducedGenPoly_eq_one (by decide) ?_
    rw [reducedGenPoly_X_pow_sub_one_pow (by decide) 2 4]; simp
  have hp2 : radixWeightFactor 5 2 = 3 :=
    radixWeightFactor_of_lt (by decide : 2 ≤ 5) (by decide : 2 < 5)
  have hp3 : radixWeightFactor 5 3 = 4 :=
    radixWeightFactor_of_lt (by decide : 2 ≤ 5) (by decide : 3 < 5)
  have hp4 : radixWeightFactor 5 4 = 5 :=
    radixWeightFactor_of_lt (by decide : 2 ≤ 5) (by decide : 4 < 5)
  have hinf : (Finset.range (5 ^ 1)).inf'
      (Finset.nonempty_range_iff.mpr (pow_ne_zero 1 (by decide)))
      (fun t ↦ (radixWeightFactor 5 t : WithTop ℕ) * reducedCodeDist 2 g t) =
      ((3 : ℕ) : WithTop ℕ) := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun t ht ↦ ?_)
    · refine (Finset.inf'_le _ (Finset.mem_range.mpr (by decide : 2 < 5 ^ 1))).trans ?_
      rw [hp2, hr2]; rfl
    · have ht5 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by
        have := Finset.mem_range.mp ht; omega
      rcases ht5 with rfl | rfl | rfl | rfl | rfl
      · rw [hr0, WithTop.mul_top (Nat.cast_ne_zero.mpr (radixWeightFactor_pos 5 0).ne')]
        exact le_top
      · rw [hr1, WithTop.mul_top (Nat.cast_ne_zero.mpr (radixWeightFactor_pos 5 1).ne')]
        exact le_top
      · rw [hp2, hr2]; decide
      · rw [hp3, hr3]; decide
      · rw [hp4, hr4]; decide
  rw [hinf, Nat.cast_inj] at hdist_eq
  have hb_ge := repeatedRootCyclicCode_bSymbolMinDist_two_ge_add_three (F := ZMod 5) 5
    (l := 2) (e := 1) (by decide) (by decide) hg
    (by rw [hdist_eq]; exact Nat.prime_three)
    (by rw [hdist_eq]; decide)
    (by rw [hdist_eq, hfin]; decide)
    (Or.inr (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have hc0 : TauCeti.polyToCodeword (2 * 5 ^ 1) g ∈ codeC :=
    TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt (by
      have hm : (X ^ 2 - 1 : (ZMod 5)[X]).Monic := monic_X_pow_sub_one (by decide : 0 < 2)
      rw [Polynomial.degree_eq_natDegree (hm.pow 2).ne_zero, hdeg]
      exact_mod_cast (by decide : 4 < 2 * 5 ^ 1)) dvd_rfl
  have hc0_ne : TauCeti.polyToCodeword (2 * 5 ^ 1) g ≠ 0 := by
    intro h0
    have hpoly : TauCeti.codewordToPoly (TauCeti.polyToCodeword (2 * 5 ^ 1) g) = g :=
      TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (by
        have hm : (X ^ 2 - 1 : (ZMod 5)[X]).Monic := monic_X_pow_sub_one (by decide : 0 < 2)
        rw [Polynomial.degree_eq_natDegree (hm.pow 2).ne_zero, hdeg]
        exact_mod_cast (by decide : 4 < 2 * 5 ^ 1))
    rw [h0, map_zero] at hpoly
    exact ((monic_X_pow_sub_one (by decide : 0 < 2) : (X ^ 2 - 1 : (ZMod 5)[X]).Monic).pow
      2).ne_zero hpoly.symm
  have hb_le : TauCeti.bSymbolMinDist 2 (codeC : Set (Fin (2 * 5 ^ 1) → ZMod 5)) ≤ 6 := by
    have hmin_le : TauCeti.bSymbolMinDist 2 (codeC : Set (Fin (2 * 5 ^ 1) → ZMod 5)) ≤
        TauCeti.bSymbolWeight 2 (TauCeti.polyToCodeword (2 * 5 ^ 1) g) :=
      bSymbolMinDist_le_bSymbolWeight (zero_mem codeC) hc0 hc0_ne
    have hw_le : TauCeti.bSymbolWeight 2 (TauCeti.polyToCodeword (2 * 5 ^ 1) g) ≤ 6 := by
      have h2 := TauCeti.bSymbolWeight_le_mul_hammingNorm 2 (TauCeti.polyToCodeword (2 * 5 ^ 1) g)
      have hn : hammingNorm (TauCeti.polyToCodeword (2 * 5 ^ 1) g) = 3 := by
        have hdeg_g : g.degree < ((2 * 5 ^ 1 : ℕ) : WithBot ℕ) := by
          have hm : (X ^ 2 - 1 : (ZMod 5)[X]).Monic := monic_X_pow_sub_one (by decide : 0 < 2)
          rw [Polynomial.degree_eq_natDegree (hm.pow 2).ne_zero, hdeg]
          exact_mod_cast (by decide : 4 < 2 * 5 ^ 1)
        rw [hammingNorm_polyToCodeword_eq_card_support hdeg_g]
        have h3 : (3 : ZMod 5) ≠ 0 := by
          have h3eq : ((3 : ℕ) : ZMod 5) = (3 : ZMod 5) := Nat.cast_ofNat
          rw [← h3eq, ne_eq, CharP.cast_eq_zero_iff (ZMod 5) 5 3]; decide
        have h5 : (5 : (ZMod 5)[X]) = 0 := by
          have h5eq : ((5 : ℕ) : (ZMod 5)[X]) = (5 : (ZMod 5)[X]) := Nat.cast_ofNat
          rw [← h5eq]; exact CharP.cast_eq_zero (ZMod 5)[X] 5
        have hg_exp : g = X ^ 4 + Polynomial.C (3 : ZMod 5) * X ^ 2 + 1 := by
          have h3eq : ((3 : ℕ) : ZMod 5) = (3 : ZMod 5) := Nat.cast_ofNat
          have hC3 : Polynomial.C (3 : ZMod 5) = (3 : (ZMod 5)[X]) := by
            rw [← h3eq, Polynomial.C_eq_natCast]; exact Nat.cast_ofNat
          rw [hC3]
          calc
            g = X ^ 4 - 2 * X ^ 2 + 1 := by dsimp [g]; ring
            _ = X ^ 4 + 3 * X ^ 2 + 1 - 5 * X ^ 2 := by ring
            _ = X ^ 4 + 3 * X ^ 2 + 1 := by rw [h5, zero_mul, sub_zero]
        have hsupp : g.support = {0, 2, 4} := by
          ext k
          rw [mem_support_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
            hg_exp, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_one]
          rcases (by omega : k = 0 ∨ k = 2 ∨ k = 4 ∨ (k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 4)) with
            rfl | rfl | rfl | hk
          · simp
          · simp [h3]
          · simp
          · simp [hk.1, hk.2.1, hk.2.2]
        rw [hsupp]; decide
      omega
    omega
  have hb_eq : TauCeti.bSymbolMinDist 2 (codeC : Set (Fin (2 * 5 ^ 1) → ZMod 5)) = 6 := by
    dsimp only [codeC] at hb_le ⊢
    rw [hdist_eq] at hb_ge
    omega
  exact ⟨hrep, hfin, hdist_eq, hb_eq⟩

end Witnesses

end InformationTheory
