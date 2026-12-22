/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Regular.QuasiRegular.Basic

import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Matsumura's Quasi-Regularity Theorem for Weakly Regular Sequences

For a finite sequence $r = (r_1, \dots, r_n)$ in a commutative ring $R$ and an $R$-module $M$, this
module develops multi-index extension and restriction helpers on appended sequences `rs' ++ [b]`
and proves Matsumura's theorems that every weakly $M$-regular (resp. $M$-regular) sequence is
unconditionally weakly $M$-quasi-regular (resp. $M$-quasi-regular), together with Matsumura's
power-regularity theorem for $b^j$ on $M / (r')^k M$ and concrete `[Nontrivial]` witnesses over
$\mathbb{Z}$.

## Main declarations

- `RingTheory.Sequence.finCastAppend`, `RingTheory.Sequence.finLastAppend`,
  `RingTheory.Sequence.extendSnoc`, `RingTheory.Sequence.restrictInit`,
  `RingTheory.Sequence.sum_degree_append_le`
- `RingTheory.Sequence.IsWeaklyRegular.isWeaklyQuasiRegular`,
  `RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotient_ofList_pow`,
  `RingTheory.Sequence.IsRegular.isQuasiRegular`
- `RingTheory.Sequence.isQuasiRegular_two_int`,
  `RingTheory.Sequence.not_isQuasiRegular_zero_int`
-/

public section

universe u v

namespace RingTheory.Sequence

/-! ### Matsumura's quasi-regularity theorem for weakly regular sequences -/

section FinAppendHelpers

/-- Canonical embedding `Fin rs'.length ↪ Fin (rs' ++ [b]).length` identifying the initial
indices of `rs' ++ [b]` with those of `rs'`. -/
def finCastAppend {α : Type u} (rs' : List α) (b : α) :
    Fin rs'.length ↪ Fin (rs' ++ [b]).length :=
  ⟨fun i ↦ ⟨i.val, by simp⟩, fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)⟩

lemma finCastAppend_def {α : Type u} (rs' : List α) (b : α) :
    finCastAppend rs' b = ⟨fun i ↦ ⟨i.val, by simp⟩, fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)⟩ := by
  rfl

@[simp] lemma finCastAppend_val {α : Type u} (rs' : List α) (b : α) (i : Fin rs'.length) :
    (finCastAppend rs' b i).val = i.val := by rfl

/-- The final index of `rs' ++ [b]` corresponding to the appended element `b`. -/
def finLastAppend {α : Type u} (rs' : List α) (b : α) : Fin (rs' ++ [b]).length :=
  ⟨rs'.length, by simp⟩

lemma finLastAppend_def {α : Type u} (rs' : List α) (b : α) :
    finLastAppend rs' b = ⟨rs'.length, by simp⟩ := by rfl

@[simp] lemma finLastAppend_val {α : Type u} (rs' : List α) (b : α) :
    (finLastAppend rs' b).val = rs'.length := by rfl

/-- Accessing `rs' ++ [b]` at `finCastAppend rs' b i` returns `rs'[i]`. -/
lemma getElem_finCastAppend {α : Type u} (rs' : List α) (b : α) (i : Fin rs'.length) :
    (rs' ++ [b])[finCastAppend rs' b i] = rs'[i] := List.getElem_append_left i.isLt

/-- Accessing `rs' ++ [b]` at `finLastAppend rs' b` returns `b`. -/
lemma getElem_finLastAppend {α : Type u} (rs' : List α) (b : α) :
    (rs' ++ [b])[finLastAppend rs' b] = b := by change (rs' ++ [b])[rs'.length] = b; simp

/-- Extend a multi-index `β : Fin rs'.length →₀ ℕ` to `Fin (rs' ++ [b]).length →₀ ℕ` by assigning
exponent `j` to the appended entry `finLastAppend rs' b`. -/
noncomputable def extendSnoc {α : Type u} (rs' : List α) (b : α)
    (β : Fin rs'.length →₀ ℕ) (j : ℕ) : Fin (rs' ++ [b]).length →₀ ℕ :=
  β.embDomain (finCastAppend rs' b) + Finsupp.single (finLastAppend rs' b) j

lemma extendSnoc_def {α : Type u} (rs' : List α) (b : α)
    (β : Fin rs'.length →₀ ℕ) (j : ℕ) :
    extendSnoc rs' b β j =
      β.embDomain (finCastAppend rs' b) + Finsupp.single (finLastAppend rs' b) j := by rfl

/-- Evaluating `extendSnoc rs' b β j` at an initial index `finCastAppend rs' b i` returns
`β i`. -/
@[simp] lemma extendSnoc_cast {α : Type u} (rs' : List α) (b : α)
    (β : Fin rs'.length →₀ ℕ) (j : ℕ) (i : Fin rs'.length) :
    extendSnoc rs' b β j (finCastAppend rs' b i) = β i := by
  classical
  have hne : finLastAppend rs' b ≠ finCastAppend rs' b i := fun h ↦ ne_of_gt i.isLt (Fin.mk.inj h)
  rw [extendSnoc_def, add_apply, Finsupp.embDomain_apply_self,
    Finsupp.single_eq_of_ne hne.symm, add_zero]

/-- Evaluating `extendSnoc rs' b β j` at the final index `finLastAppend rs' b` returns `j`. -/
@[simp] lemma extendSnoc_last {α : Type u} (rs' : List α) (b : α)
    (β : Fin rs'.length →₀ ℕ) (j : ℕ) :
    extendSnoc rs' b β j (finLastAppend rs' b) = j := by
  have hnot : finLastAppend rs' b ∉ Set.range (finCastAppend rs' b) :=
    fun ⟨i, hi⟩ ↦ ne_of_gt i.isLt (Fin.mk.inj hi).symm
  simp [extendSnoc_def, Finsupp.embDomain_of_notMem_range _ _ _ hnot]

/-- Restrict a multi-index `γ : Fin (rs' ++ [b]).length →₀ ℕ` to the initial indices
`Fin rs'.length →₀ ℕ`. -/
noncomputable def restrictInit {α : Type u} (rs' : List α) (b : α)
    (γ : Fin (rs' ++ [b]).length →₀ ℕ) : Fin rs'.length →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ γ (finCastAppend rs' b i)

lemma restrictInit_def {α : Type u} (rs' : List α) (b : α)
    (γ : Fin (rs' ++ [b]).length →₀ ℕ) :
    restrictInit rs' b γ = Finsupp.equivFunOnFinite.symm fun i ↦ γ (finCastAppend rs' b i) := by
  rfl

@[simp] lemma restrictInit_apply {α : Type u} (rs' : List α) (b : α)
    (γ : Fin (rs' ++ [b]).length →₀ ℕ) (i : Fin rs'.length) :
    restrictInit rs' b γ i = γ (finCastAppend rs' b i) := by
  simp [restrictInit_def]

/-- Restricting `extendSnoc rs' b β j` to the initial indices recovers `β`. -/
@[simp] lemma restrictInit_extendSnoc {α : Type u} (rs' : List α) (b : α)
    (β : Fin rs'.length →₀ ℕ) (j : ℕ) :
    restrictInit rs' b (extendSnoc rs' b β j) = β := by ext i; simp

/-- Recombining `restrictInit rs' b γ` with `γ (finLastAppend rs' b)` via `extendSnoc` recovers
`γ`. -/
@[simp] lemma extendSnoc_restrictInit {α : Type u} (rs' : List α) (b : α)
    (γ : Fin (rs' ++ [b]).length →₀ ℕ) :
    extendSnoc rs' b (restrictInit rs' b γ) (γ (finLastAppend rs' b)) = γ := by
  ext k
  by_cases hk : k.val < rs'.length
  · exact extendSnoc_cast rs' b _ _ ⟨k.val, hk⟩
  · have hklen : k.val = rs'.length := by have := k.isLt; simp at this; omega
    rw [show k = finLastAppend rs' b from Fin.ext hklen, extendSnoc_last]

/-- The total degree of `extendSnoc rs' b β j` equals `β.degree + j`. -/
@[simp] lemma degree_extendSnoc {α : Type u} (rs' : List α) (b : α)
    (β : Fin rs'.length →₀ ℕ) (j : ℕ) :
    (extendSnoc rs' b β j).degree = β.degree + j := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  let e : Fin (rs'.length + 1) ≃ Fin (rs' ++ [b]).length := finCongr (by simp)
  rw [← Equiv.sum_comp e fun k ↦ extendSnoc rs' b β j k, Fin.sum_univ_castSucc]
  change (∑ i, extendSnoc rs' b β j (finCastAppend rs' b i)) +
    extendSnoc rs' b β j (finLastAppend rs' b) = _
  rw [extendSnoc_last]
  exact congrArg (· + j) (Finset.sum_congr rfl fun i _ ↦ extendSnoc_cast rs' b β j i)

/-- Reindex a sum over degree-`d` multi-indices on `rs' ++ [b]` whose support has last exponent at
most `s` by splitting off the last exponent `j ≤ s` and the initial multi-index of degree
`d - j`. -/
lemma sum_degree_append_le {α : Type u} {M : Type v} [AddCommMonoid M]
    (rs' : List α) (b : α) {d s : ℕ} (hs : s ≤ d)
    (m : {γ : Fin (rs' ++ [b]).length →₀ ℕ // γ.degree = d} → M)
    (hsupp : ∀ γ, s < γ.val (finLastAppend rs' b) → m γ = 0) :
    ∑ γ, m γ = ∑ p : Σ j : Fin (s + 1), {β : Fin rs'.length →₀ ℕ // β.degree = d - j.val},
      m ⟨extendSnoc rs' b p.2.val p.1.val, by
        have := Nat.le_trans (Nat.le_of_lt_succ p.1.isLt) hs
        rw [degree_extendSnoc, p.2.property]; omega⟩ := by
  classical symm
  let g : (Σ j : Fin (s + 1), {β : Fin rs'.length →₀ ℕ // β.degree = d - j.val}) →
      {γ : Fin (rs' ++ [b]).length →₀ ℕ // γ.degree = d} :=
    fun p ↦ ⟨extendSnoc rs' b p.2.val p.1.val, by
      have := Nat.le_trans
          (Nat.le_of_lt_succ p.1.isLt) hs; rw [degree_extendSnoc, p.2.property]; omega⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨j₁, β₁⟩ ⟨j₂, β₂⟩ h12
    have hval : extendSnoc rs' b β₁.val j₁.val = extendSnoc rs' b β₂.val j₂.val :=
        congrArg Subtype.val h12
    obtain rfl : j₁ = j₂ := Fin.ext (by
      simpa only [extendSnoc_last] using DFunLike.congr_fun hval (finLastAppend rs' b))
    exact congrArg (Sigma.mk j₁) (Subtype.ext (by
      simpa only [restrictInit_extendSnoc] using congrArg (restrictInit rs' b) hval))
  rw [← Finset.sum_image (f := m) fun _ _ _ _ hxy ↦ hg_inj hxy]
  refine Finset.sum_subset (Finset.subset_univ _) fun γ _ hnot ↦ ?_
  by_cases hle : γ.val (finLastAppend rs' b) ≤ s
  · exfalso; apply hnot; rw [Finset.mem_image]
    have hdeg_eq := degree_extendSnoc rs' b (restrictInit rs' b γ.val) (γ.val (finLastAppend rs' b))
    rw [extendSnoc_restrictInit, γ.property] at hdeg_eq
    have hdeg_sub : (restrictInit rs' b γ.val).degree = d - γ.val (finLastAppend rs' b) := by omega
    exact ⟨⟨⟨γ.val (finLastAppend rs' b), Nat.lt_succ_of_le hle⟩,
      ⟨restrictInit rs' b γ.val, hdeg_sub⟩⟩, Finset.mem_univ _,
      Subtype.ext (extendSnoc_restrictInit rs' b γ.val)⟩
  · exact hsupp γ (not_le.mp hle)

end FinAppendHelpers

section MatsumuraQuasiRegularity

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private lemma isSMulRegular_quotient_ofList_pow_of_isWeaklyQuasiRegular
    {rs' : List R} {b : R} (hq : IsWeaklyQuasiRegular M rs')
    (hb : IsSMulRegular (M ⧸ (Ideal.ofList rs' • ⊤ : Submodule R M)) b) (k j : ℕ) :
    IsSMulRegular (M ⧸ ((Ideal.ofList rs' ^ k) • ⊤ : Submodule R M)) (b ^ j) := by
  suffices hb1 : IsSMulRegular (M ⧸ ((Ideal.ofList rs' ^ k) • ⊤ : Submodule R M)) b from hb1.pow j
  induction k with
  | zero =>
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact fun _ _ ↦ Submodule.mem_top
  | succ k ih =>
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]; intro x hbx
    have hxk := (isSMulRegular_quotient_iff_mem_of_smul_mem _ b).mp ih x
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ k)) hbx)
    obtain ⟨y, -, rfl⟩ := (mem_ofList_pow_smul_iff_exists_sum rs' k ⊤ x).mp hxk
    have hb_sum : ∑ β, evalMonomial rs' β.val • (b • y β) ∈
        (Ideal.ofList rs' ^ (k + 1)) • (⊤ : Submodule R M) := by
      rwa [show ∑ β : {β : Fin rs'.length →₀ ℕ // β.degree =
          k}, evalMonomial rs' β.val • (b • y β) =
        b • ∑ β, evalMonomial rs' β.val • y β from
        (Finset.smul_sum.trans (Finset.sum_congr rfl fun β _ ↦ smul_comm _ _ _)).symm]
    have hby := isWeaklyQuasiRegular_iff.mp hq k (fun β ↦ b • y β) hb_sum
    have hy : ∀ β, y β ∈ Ideal.ofList rs' • (⊤ : Submodule R M) := fun β ↦
      (isSMulRegular_quotient_iff_mem_of_smul_mem _ b).mp hb (y β) (hby β)
    have hmem := (mem_ofList_pow_smul_iff_exists_sum rs' k _ _).mpr ⟨y, hy, rfl⟩
    rwa [← mul_smul, ← pow_succ] at hmem

private lemma evalMonomial_extendSnoc (rs' : List R) (b : R)
    (β : Fin rs'.length →₀ ℕ) (j : ℕ) :
    evalMonomial (rs' ++ [b]) (extendSnoc rs' b β j) = evalMonomial rs' β * b ^ j := by
  rw [evalMonomial_eq_prod, evalMonomial_eq_prod]
  let e : Fin (rs'.length + 1) ≃ Fin (rs' ++ [b]).length := finCongr (by simp)
  rw [← Equiv.prod_comp e fun k ↦ (rs' ++ [b])[k] ^ extendSnoc rs' b β j k, Fin.prod_univ_castSucc]
  change (∏ i, (rs' ++ [b])[finCastAppend rs' b i] ^ extendSnoc rs' b β j (finCastAppend rs' b i)) *
    (rs' ++ [b])[finLastAppend rs' b] ^ extendSnoc rs' b β j (finLastAppend rs' b) = _
  rw [getElem_finLastAppend, extendSnoc_last]
  exact congrArg (· * b ^ j) (Finset.prod_congr rfl fun i _ ↦ by
    rw [getElem_finCastAppend, extendSnoc_cast])

private lemma isWeaklyQuasiRegular_append_singleton_succ {rs' : List R} {b : R} {d s : ℕ}
    (hq : IsWeaklyQuasiRegular M rs')
    (hb : IsSMulRegular (M ⧸ (Ideal.ofList rs' • ⊤ : Submodule R M)) b)
    (hsd : s + 1 ≤ d)
    (ih : ∀ m : {α : Fin (rs' ++ [b]).length →₀ ℕ // α.degree = d} → M,
      (∀ α, s < α.val (finLastAppend rs' b) → m α = 0) →
      ∑ α, evalMonomial (rs' ++ [b]) α.val • m α = 0 →
      ∀ α, m α ∈ Ideal.ofList (rs' ++ [b]) • (⊤ : Submodule R M))
    (m : {α : Fin (rs' ++ [b]).length →₀ ℕ // α.degree = d} → M)
    (hsupp : ∀ α, s + 1 < α.val (finLastAppend rs' b) → m α = 0)
    (hm : ∑ α, evalMonomial (rs' ++ [b]) α.val • m α = 0) :
    ∀ α, m α ∈ Ideal.ofList (rs' ++ [b]) • (⊤ : Submodule R M) := by
  classical
  have hle_I : Ideal.ofList rs' ≤ Ideal.ofList (rs' ++ [b]) := by
    rw [Ideal.ofList_append]; exact le_sup_left
  have hb_mem_I : b ∈ Ideal.ofList (rs' ++ [b]) := Ideal.subset_span (by simp)
  have hsum_split := sum_degree_append_le rs' b hsd
    (fun β ↦ evalMonomial (rs' ++ [b]) β.val • m β) (fun β hgt ↦ by rw [hsupp β hgt, smul_zero])
  rw [hm, Fintype.sum_sigma, Fin.sum_univ_castSucc] at hsum_split
  set topSlice : {β : Fin rs'.length →₀ ℕ // β.degree = d - (s + 1)} → M :=
    fun β ↦ m ⟨extendSnoc rs' b β.val (s + 1), by rw [degree_extendSnoc, β.property]; omega⟩
  have htop_eq : ∑ β, evalMonomial (rs' ++ [b]) (extendSnoc rs' b β.val (s + 1)) • topSlice β =
      b ^ (s + 1) • ∑ β, evalMonomial rs' β.val • topSlice β := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [evalMonomial_extendSnoc, mul_comm, mul_smul]
  have hlow_mem : ∑ j : Fin (s + 1),
      ∑ β : {β : Fin rs'.length →₀ ℕ // β.degree = d - j.castSucc.val},
        evalMonomial (rs' ++ [b]) (extendSnoc rs' b β.val j.castSucc.val) •
          m ⟨extendSnoc rs' b β.val j.castSucc.val, by
            have := Nat.le_trans (Nat.le_of_lt j.castSucc_lt_last) hsd
            rw [degree_extendSnoc, β.property]; omega⟩ ∈
      (Ideal.ofList rs' ^ (d - (s + 1) + 1)) • (⊤ : Submodule R M) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun β _ ↦ by
      rw [evalMonomial_extendSnoc, mul_smul]
      have hpow : d - (s + 1) + 1 ≤ β.val.degree := by
        have hjlt : j.castSucc.val < s + 1 := j.isLt; rw [β.property]; omega
      exact Submodule.smul_mem_smul
        (Ideal.pow_le_pow_right hpow (evalMonomial_mem_pow rs' β.val)) Submodule.mem_top
  have hbs_mem : b ^ (s + 1) • ∑ β, evalMonomial rs' β.val • topSlice β ∈
      (Ideal.ofList rs' ^ (d - (s + 1) + 1)) • (⊤ : Submodule R M) := by
    have heq_neg : b ^ (s + 1) • ∑ β, evalMonomial rs' β.val • topSlice β =
        -(∑ j : Fin (s + 1),
          ∑ β : {β : Fin rs'.length →₀ ℕ // β.degree = d - j.castSucc.val},
            evalMonomial (rs' ++ [b]) (extendSnoc rs' b β.val j.castSucc.val) •
              m ⟨extendSnoc rs' b β.val j.castSucc.val, by
                have := Nat.le_trans (Nat.le_of_lt j.castSucc_lt_last) hsd
                rw [degree_extendSnoc, β.property]; omega⟩) := by
      rw [← htop_eq]; exact eq_neg_of_add_eq_zero_right hsum_split.symm
    rw [heq_neg]; exact neg_mem hlow_mem
  have hslice_mem := (isSMulRegular_quotient_iff_mem_of_smul_mem _ (b ^ (s + 1))).mp
    (isSMulRegular_quotient_ofList_pow_of_isWeaklyQuasiRegular hq hb (d - (s + 1) + 1) (s + 1))
    _ hbs_mem
  have htop_mem_I' := isWeaklyQuasiRegular_iff.mp hq (d - (s + 1)) topSlice hslice_mem
  choose c hc using fun β : {β : Fin rs'.length →₀ ℕ // β.degree = d - (s + 1)} ↦
    Submodule.mem_span_range_smul_top_iff_exists_fun.mp
      (Ideal.ofList_eq_span_range_getElem rs' ▸ htop_mem_I' β)
  let absorb : {α : Fin (rs' ++ [b]).length →₀ ℕ // α.degree = d} → M := fun α ↦
    ∑ β, ∑ i : Fin rs'.length,
      if extendSnoc rs' b (β.val + Finsupp.single i 1) s = α.val then b • c β i else 0
  have habsorb_supp : ∀ α, s < α.val (finLastAppend rs' b) → absorb α = 0 := fun α hgt ↦
    Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun i _ ↦ by
      simp [show extendSnoc rs' b (β.val + Finsupp.single i 1) s ≠ α.val from fun heq ↦ by
        have hlast := DFunLike.congr_fun heq (finLastAppend rs' b)
        rw [extendSnoc_last] at hlast; omega]
  have habsorb_sum : ∑ α, evalMonomial (rs' ++ [b]) α.val • absorb α =
      b ^ (s + 1) • ∑ β, evalMonomial rs' β.val • topSlice β := by
    simp only [absorb, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm, ← hc β, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let γ : {α : Fin (rs' ++ [b]).length →₀ ℕ // α.degree = d} :=
      ⟨extendSnoc rs' b (β.val + Finsupp.single i 1) s, by
        rw [degree_extendSnoc, map_add, β.property, Finsupp.degree_single]; omega⟩
    rw [Finset.sum_eq_single γ
      (fun α _ hαγ ↦ by simp [show extendSnoc rs' b (β.val + Finsupp.single i 1) s ≠ α.val from
        fun hval ↦ hαγ (Subtype.ext hval.symm)])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ γ)))]
    simp only [γ, ↓reduceIte, evalMonomial_extendSnoc, evalMonomial_add, evalMonomial_single,
      pow_one]
    change (evalMonomial rs' β.val * rs'[i] * b ^ s) • (b • c β i) =
      b ^ (s + 1) • (evalMonomial rs' β.val • (rs'[i] • c β i))
    rw [← mul_smul, ← mul_smul, ← mul_smul]; congr 1; ring
  let m' : {α : Fin (rs' ++ [b]).length →₀ ℕ // α.degree = d} → M := fun α ↦
    if α.val (finLastAppend rs' b) ≤ s then m α + absorb α else 0
  have hm'_supp : ∀ α, s < α.val (finLastAppend rs' b) → m' α = 0 := fun α hgt ↦
    by simp [m', not_le.mpr hgt]
  have hm'_sum : ∑ α, evalMonomial (rs' ++ [b]) α.val • m' α = 0 := by
    have hsplit_m' := sum_degree_append_le rs' b (Nat.le_of_succ_le hsd)
      (fun α ↦ evalMonomial (rs' ++ [b]) α.val • m' α)
      (fun α hgt ↦ by rw [hm'_supp α hgt, smul_zero])
    have hsplit_abs := sum_degree_append_le rs' b (Nat.le_of_succ_le hsd)
      (fun α ↦ evalMonomial (rs' ++ [b]) α.val • absorb α)
      (fun α hgt ↦ by rw [habsorb_supp α hgt, smul_zero])
    rw [hsplit_m', Fintype.sum_sigma]
    have h_eq_sum :
        (∑ j : Fin (s + 1), ∑ β : {β : Fin rs'.length →₀ ℕ // β.degree = d - j.val},
          evalMonomial (rs' ++ [b]) (extendSnoc rs' b β.val j.val) •
            m' ⟨extendSnoc rs' b β.val j.val, by
              have := Nat.le_trans (Nat.le_of_lt_succ j.isLt) (Nat.le_of_succ_le hsd)
              rw [degree_extendSnoc, β.property]; omega⟩) =
        (∑ j : Fin (s + 1), ∑ β : {β : Fin rs'.length →₀ ℕ // β.degree = d - j.castSucc.val},
          evalMonomial (rs' ++ [b]) (extendSnoc rs' b β.val j.castSucc.val) •
            m ⟨extendSnoc rs' b β.val j.castSucc.val, by
              have := Nat.le_trans (Nat.le_of_lt j.castSucc_lt_last) hsd
              rw [degree_extendSnoc, β.property]; omega⟩) +
        ∑ α, evalMonomial (rs' ++ [b]) α.val • absorb α := by
      rw [hsplit_abs, Fintype.sum_sigma, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ∑ β : {β : Fin rs'.length →₀ ℕ // β.degree = d - j.val},
          evalMonomial (rs' ++ [b]) (extendSnoc rs' b β.val j.val) •
            m' ⟨extendSnoc rs' b β.val j.val, _⟩ =
        (∑ β : {β : Fin rs'.length →₀ ℕ // β.degree = d - j.val},
          evalMonomial (rs' ++ [b]) (extendSnoc rs' b β.val j.val) •
            m ⟨extendSnoc rs' b β.val j.val, _⟩) +
        (∑ β : {β : Fin rs'.length →₀ ℕ // β.degree = d - j.val},
          evalMonomial (rs' ++ [b]) (extendSnoc rs' b β.val j.val) •
            absorb ⟨extendSnoc rs' b β.val j.val, _⟩)
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hj_le : (extendSnoc rs' b β.val j.val) (finLastAppend rs' b) ≤ s := by
        rw [extendSnoc_last]; exact Nat.le_of_lt_succ j.isLt
      simp only [m', hj_le, ↓reduceIte, smul_add]
    rw [h_eq_sum, habsorb_sum, ← htop_eq]; exact hsum_split.symm
  have hm'_mem := ih m' hm'_supp hm'_sum
  have habsorb_mem : ∀ α, absorb α ∈ Ideal.ofList (rs' ++ [b]) • (⊤ : Submodule R M) := fun α ↦
    Submodule.sum_mem _ fun β _ ↦ Submodule.sum_mem _ fun i _ ↦ by
      by_cases hcond : extendSnoc rs' b (β.val + Finsupp.single i 1) s = α.val
      · simp only [hcond, ↓reduceIte]; exact Submodule.smul_mem_smul hb_mem_I Submodule.mem_top
      · simp [hcond]
  intro α
  by_cases hle : α.val (finLastAppend rs' b) ≤ s
  · have h1 := hm'_mem α; simp only [m', hle, ↓reduceIte] at h1
    simpa only [add_sub_cancel_right] using sub_mem h1 (habsorb_mem α)
  · by_cases heq : α.val (finLastAppend rs' b) = s + 1
    · have hdeg_init : (restrictInit rs' b α.val).degree = d - (s + 1) := by
        have hd := degree_extendSnoc rs' b (restrictInit rs' b α.val) (α.val (finLastAppend rs' b))
        rw [extendSnoc_restrictInit, α.property, heq] at hd; omega
      have hα_eq : α = ⟨extendSnoc rs' b (restrictInit rs' b α.val) (s + 1),
          by rw [degree_extendSnoc, hdeg_init]; omega⟩ :=
        Subtype.ext (by simpa only [heq] using (extendSnoc_restrictInit rs' b α.val).symm)
      exact hα_eq ▸ Submodule.smul_mono_left hle_I
        (htop_mem_I' ⟨restrictInit rs' b α.val, hdeg_init⟩)
    · rw [hsupp α (by omega)]; exact Submodule.zero_mem _

private lemma isWeaklyQuasiRegular_append_singleton {rs' : List R} {b : R}
    (hq : IsWeaklyQuasiRegular M rs')
    (hb : IsSMulRegular (M ⧸ (Ideal.ofList rs' • ⊤ : Submodule R M)) b) :
    IsWeaklyQuasiRegular M (rs' ++ [b]) := by
  classical
  rw [isWeaklyQuasiRegular_iff_eq_zero]; intro d
  suffices hstep : ∀ s ≤ d,
      ∀ m : {α : Fin (rs' ++ [b]).length →₀ ℕ // α.degree = d} → M,
        (∀ α, s < α.val (finLastAppend rs' b) → m α = 0) →
        ∑ α, evalMonomial (rs' ++ [b]) α.val • m α = 0 →
        ∀ α, m α ∈ Ideal.ofList (rs' ++ [b]) • (⊤ : Submodule R M) from
    fun m hm α ↦ hstep d le_rfl m
      (fun β hgt ↦ False.elim (not_le.mpr hgt
          ((Finsupp.le_degree _ β.val).trans_eq β.property))) hm α
  intro s; induction s with
  | zero =>
    intro h0d m hsupp hm α
    have hsum0 := sum_degree_append_le rs' b h0d
      (fun β ↦ evalMonomial (rs' ++ [b]) β.val • m β) (fun β hgt ↦ by rw [hsupp β hgt, smul_zero])
    rw [hm, Fintype.sum_sigma, Fin.sum_univ_one] at hsum0
    have hsum_eq : ∑ β : {β : Fin rs'.length →₀ ℕ // β.degree = d},
        evalMonomial rs' β.val •
          m ⟨extendSnoc rs' b β.val 0, by rw [degree_extendSnoc, β.property, add_zero]⟩ = 0 := by
      refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans hsum0.symm
      change _ = evalMonomial (rs' ++ [b]) (extendSnoc rs' b β.val 0) • _
      rw [evalMonomial_extendSnoc, pow_zero, mul_one]; rfl
    have hrel := isWeaklyQuasiRegular_iff_eq_zero.mp hq d _ hsum_eq
    have hle_I : Ideal.ofList rs' ≤ Ideal.ofList (rs' ++ [b]) := by
      rw [Ideal.ofList_append]; exact le_sup_left
    by_cases hα0 : α.val (finLastAppend rs' b) = 0
    · have hdeg_init : (restrictInit rs' b α.val).degree = d := by
        have hd := degree_extendSnoc rs' b (restrictInit rs' b α.val) (α.val (finLastAppend rs' b))
        rw [extendSnoc_restrictInit, α.property, hα0, add_zero] at hd; exact hd.symm
      have hα_eq : α = ⟨extendSnoc rs' b (restrictInit rs' b α.val) 0,
          by rw [degree_extendSnoc, hdeg_init, add_zero]⟩ :=
        Subtype.ext (by simpa only [hα0] using (extendSnoc_restrictInit rs' b α.val).symm)
      exact hα_eq ▸ Submodule.smul_mono_left hle_I (hrel ⟨restrictInit rs' b α.val, hdeg_init⟩)
    · rw [hsupp α (Nat.pos_of_ne_zero hα0)]; exact Submodule.zero_mem _
  | succ s ih =>
    exact fun hsd m hsupp hm ↦
      isWeaklyQuasiRegular_append_singleton_succ hq hb hsd (ih (Nat.le_of_succ_le hsd))
        m hsupp hm

/-- **Matsumura's quasi-regularity theorem (weakly regular sequences)**: every weakly $M$-regular
sequence $r$ is unconditionally weakly $M$-quasi-regular. -/
theorem IsWeaklyRegular.isWeaklyQuasiRegular {rs : List R} (h : IsWeaklyRegular M rs) :
    IsWeaklyQuasiRegular M rs := by
  induction rs using List.reverseRecOn with
  | nil => exact IsWeaklyQuasiRegular.nil R M
  | append_singleton rs' b ih =>
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
    exact isWeaklyQuasiRegular_append_singleton (ih h.1) h.2

/-- **Matsumura's power-regularity theorem**: if $r' \mathbin{+\!\!+} [b]$ is weakly $M$-regular,
then $b^j$ is regular on $M / (r')^k M$ for all $k, j \in \mathbb{N}$. -/
theorem IsWeaklyRegular.isSMulRegular_quotient_ofList_pow {rs' : List R} {b : R}
    (h : IsWeaklyRegular M (rs' ++ [b])) (k j : ℕ) :
    IsSMulRegular (M ⧸ ((Ideal.ofList rs' ^ k) • ⊤ : Submodule R M)) (b ^ j) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
  exact isSMulRegular_quotient_ofList_pow_of_isWeaklyQuasiRegular h.1.isWeaklyQuasiRegular h.2 k j

/-- **Matsumura's quasi-regularity theorem (regular sequences)**: every $M$-regular sequence $r$ is
unconditionally $M$-quasi-regular. -/
theorem IsRegular.isQuasiRegular {rs : List R} (h : IsRegular M rs) :
    IsQuasiRegular M rs :=
  isQuasiRegular_iff.mpr ⟨h.toIsWeaklyRegular.isWeaklyQuasiRegular, h.top_ne_smul⟩

end MatsumuraQuasiRegularity

section QuasiRegularWitnesses

/-- Positive `[Nontrivial]` witness: `[2]` is $\mathbb{Z}$-quasi-regular. -/
theorem isQuasiRegular_two_int : IsQuasiRegular ℤ [(2 : ℤ)] := by
  refine IsRegular.isQuasiRegular ⟨(isWeaklyRegular_singleton_iff ℤ (2 : ℤ)).mpr
    fun _ _ hxy ↦ mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hxy, fun htop ↦ ?_⟩
  have h1 : (1 : ℤ) ∈ Ideal.ofList [(2 : ℤ)] • (⊤ : Submodule ℤ ℤ) := htop ▸ Submodule.mem_top
  rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1; omega

/-- Negative `[Nontrivial]` witness: `[0]` is not $\mathbb{Z}$-quasi-regular. -/
theorem not_isQuasiRegular_zero_int : ¬ IsQuasiRegular ℤ [(0 : ℤ)] := fun h ↦ by
  let mf : (Fin ([(0 : ℤ)]).length →₀ ℕ) →₀ ℤ := Finsupp.single (Finsupp.single 0 1) 1
  have hsupp : ∀ α ∈ mf.support, α.degree = 1 := fun α hα ↦ by
    have hα_eq : α = Finsupp.single 0 1 := by
      by_contra hne; exact Finsupp.mem_support_iff.mp hα (Finsupp.single_eq_of_ne hne)
    rw [hα_eq, Finsupp.degree_single]
  have hsum0 : mf.sum (fun α x ↦ evalMonomial [(0 : ℤ)] α • x) = 0 := by
    dsimp only [mf]
    rw [Finsupp.sum_single_index (h := fun α x ↦ evalMonomial [(0 : ℤ)] α • x) (smul_zero _),
      evalMonomial_single]; rfl
  have hm := isWeaklyQuasiRegular_def.mp h.toIsWeaklyQuasiRegular 1 mf hsupp
    (hsum0.symm ▸ Submodule.zero_mem _) (Finsupp.single 0 1) (Finsupp.degree_single 0 1)
  simp only [mf, Finsupp.single_eq_same, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top,
    Ideal.span_singleton_zero, Submodule.mem_bot] at hm
  exact one_ne_zero hm

end QuasiRegularWitnesses

end RingTheory.Sequence
