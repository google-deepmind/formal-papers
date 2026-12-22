module

public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex

import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Pommaret Bases, Quasi-Stable Monomial Ideals, and Ascending DegRevLex

This module develops the ascending graded reverse lexicographic monomial order on `Fin n`
(`X 0 < X 1 < ⋯ < X (n - 1)`), Pommaret division and Pommaret bases of monomial and polynomial
ideals, quasi-stable and strongly stable monomial ideals (Seiler's criterion), existence of
homogeneous Pommaret bases, Krull dimension via Pommaret bases, and evaluation at `X 0 = 0`.

## Main declarations

- Ascending degrevlex order: `MonomialOrder.ascDegRevLex`,
  `MonomialOrder.ascDegRevLex_lt_iff`, `MonomialOrder.ascDegRevLex_lt_iff_exists`,
  `MonomialOrder.ascDegRevLex_single_lt_iff`, `MonomialOrder.isDegreeCompatible_ascDegRevLex`,
  `MonomialOrder.ascDegRevLex_exists_degree_weight`,
  `MonomialOrder.X_dvd_of_ascDegRevLex_degree_pos`,
  `MonomialOrder.X_zero_dvd_of_ascDegRevLex_degree_pos`.
- Minimum class and Pommaret division: `Finsupp.minClass`, `Finsupp.PommaretDvd`,
  `Finsupp.pommaretDvd_iff_exists_add`, `MvPolynomial.IsMonomialPommaretBasis`,
  `MvPolynomial.IsMonomialPommaretBasis.unique`, `MonomialOrder.IsPommaretBasis`,
  `MonomialOrder.IsPommaretBasis.isGroebnerBasis`.
- Quasi-stable and strongly stable ideals: `MvPolynomial.IsQuasiStable`,
  `MvPolynomial.IsStronglyStable`, `MvPolynomial.IsStronglyStable.isQuasiStable`,
  `MvPolynomial.IsMonomialPommaretBasis.mem_iff_sub_notMem`,
  `MvPolynomial.isQuasiStable_iff_exists_isMonomialPommaretBasis`,
  `MonomialOrder.isMonomialIdeal_initialIdeal`,
  `MonomialOrder.IsQuasiStable.exists_homogeneous_isPommaretBasis`.
- Class interval, Krull dimension, and `X 0 = 0` evaluation:
  `MvPolynomial.IsMonomialPommaretBasis.exists_minClass_eq_of_lt`,
  `MvPolynomial.ringKrullDim_quotient_of_isMonomialPommaretBasis`,
  `MvPolynomial.evalZeroAlgHom`, `MvPolynomial.ker_evalZeroAlgHom`,
  `MvPolynomial.isHomogeneous_evalZeroAlgHom`.
-/

@[expose] public section

open MvPolynomial
open scoped MonomialOrder

/-! ### 1. Ascending degrevlex monomial order on `Fin n` -/

namespace MonomialOrder

section AscDegRevLex

/-- The ascending graded reverse lexicographic monomial order on `Fin n`, ordering variables by
`X 0 < X 1 < ⋯ < X (n - 1)` and breaking equal-degree ties by choosing the monomial with the
smaller exponent at the smallest differing index. -/
noncomputable def ascDegRevLex (n : ℕ) : MonomialOrder (Fin n) where
  syn := (TauCeti.MonomialOrder.degRevLex (σ := (Fin n)ᵒᵈ)).syn
  toSyn := (Finsupp.domCongr (OrderDual.toDual : Fin n ≃ (Fin n)ᵒᵈ)).trans
    (TauCeti.MonomialOrder.degRevLex (σ := (Fin n)ᵒᵈ)).toSyn
  toSyn_monotone _ _ hab :=
    (TauCeti.MonomialOrder.degRevLex (σ := (Fin n)ᵒᵈ)).toSyn_monotone
      (a := Finsupp.domCongr (OrderDual.toDual : Fin n ≃ (Fin n)ᵒᵈ) _)
      (b := Finsupp.domCongr (OrderDual.toDual : Fin n ≃ (Fin n)ᵒᵈ) _)
      fun j ↦ hab (OrderDual.ofDual j)

lemma ascDegRevLex_lt_iff {n : ℕ} {α β : Fin n →₀ ℕ} :
    (ascDegRevLex n).toSyn α < (ascDegRevLex n).toSyn β ↔
      TauCeti.toDegRevLex (Finsupp.domCongr (OrderDual.toDual : Fin n ≃ (Fin n)ᵒᵈ) α) <
        TauCeti.toDegRevLex (Finsupp.domCongr (OrderDual.toDual : Fin n ≃ (Fin n)ᵒᵈ) β) :=
  TauCeti.MonomialOrder.degRevLex_lt_iff
    (a := Finsupp.domCongr (OrderDual.toDual : Fin n ≃ (Fin n)ᵒᵈ) α)
    (b := Finsupp.domCongr (OrderDual.toDual : Fin n ≃ (Fin n)ᵒᵈ) β)

private lemma degree_domCongr_toDual {n : ℕ} (α : Fin n →₀ ℕ) :
    (Finsupp.domCongr (OrderDual.toDual : Fin n ≃ (Fin n)ᵒᵈ) α).degree = α.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  exact Fintype.sum_equiv OrderDual.ofDual _ _ fun _ ↦ rfl

/-- Textbook comparison for `ascDegRevLex n`: monomials are compared first by total degree, and
equal-degree monomials are compared at the smallest index `i : Fin n` where they differ, with the
larger monomial having the smaller exponent at `i`. -/
theorem ascDegRevLex_lt_iff_exists {n : ℕ} {α β : Fin n →₀ ℕ} :
    (ascDegRevLex n).toSyn α < (ascDegRevLex n).toSyn β ↔
      α.degree < β.degree ∨
        α.degree = β.degree ∧
          ∃ i : Fin n, (∀ j : Fin n, j < i → α j = β j) ∧ β i < α i := by
  rw [ascDegRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
  simp only [TauCeti.ofDegRevLex_toDegRevLex, degree_domCongr_toDual]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · rintro ⟨i, hi, hlt⟩
    exact ⟨OrderDual.ofDual i, fun j hj ↦ by
      simpa using hi (OrderDual.toDual j) (OrderDual.ofDual_lt_ofDual.mp hj), by simpa using hlt⟩
  · rintro ⟨i, hi, hlt⟩
    exact ⟨OrderDual.toDual i, fun j hj ↦ by
      simpa using hi (OrderDual.ofDual j) (OrderDual.toDual_lt_toDual.mp hj), by simpa using hlt⟩

/-- `ascDegRevLex n` orders single variables strictly ascendingly: `X i < X j ↔ i < j`. -/
@[simp]
theorem ascDegRevLex_single_lt_iff {n : ℕ} {i j : Fin n} :
    (ascDegRevLex n).toSyn (Finsupp.single i 1) <
      (ascDegRevLex n).toSyn (Finsupp.single j 1) ↔ i < j := by
  rw [ascDegRevLex_lt_iff]
  have hs : ∀ k : Fin n,
      Finsupp.domCongr (OrderDual.toDual : Fin n ≃ (Fin n)ᵒᵈ) (Finsupp.single k 1) =
        Finsupp.single (OrderDual.toDual k) 1 := fun k ↦ by ext x; simp [Finsupp.single_apply]
  rw [hs i, hs j, TauCeti.DegRevLex.single_lt_iff]; rfl

/-- `ascDegRevLex n` is degree-compatible. -/
theorem isDegreeCompatible_ascDegRevLex (n : ℕ) : (ascDegRevLex n).IsDegreeCompatible :=
  fun _ _ h ↦ ascDegRevLex_lt_iff_exists.mpr (Or.inl h)

/-- On monomials of a fixed total degree `q`, `ascDegRevLex n` is realized by the linear weight
`w k = (q + 1) ^ n - (q + 1) ^ (n - 1 - k)`. -/
theorem ascDegRevLex_exists_degree_weight (n q : ℕ) :
    ∃ w : Fin n → ℕ, ∀ α β : Fin n →₀ ℕ, α.degree = q → β.degree = q →
      (ascDegRevLex n).toSyn α < (ascDegRevLex n).toSyn β →
      ∑ k : Fin n, w k * α k < ∑ k : Fin n, w k * β k := by
  let B : ℕ := q + 1
  refine ⟨fun k ↦ B ^ n - B ^ (n - 1 - k.val), fun α β hα hβ hlt ↦ ?_⟩
  have hB : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le q)
  have hsum : ∀ γ : Fin n →₀ ℕ, γ.degree = q →
      ∑ k : Fin n, (B ^ n - B ^ (n - 1 - k.val)) * γ k +
        ∑ k : Fin n, B ^ (n - 1 - k.val) * γ k = B ^ n * q := fun γ hγ ↦ by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ k : Fin n,
        (B ^ n - B ^ (n - 1 - k.val)) * γ k + B ^ (n - 1 - k.val) * γ k = B ^ n * γ k :=
      fun k ↦ by rw [← add_mul, Nat.sub_add_cancel (Nat.pow_le_pow_right hB (by omega))]
    simp_rw [h1, ← Finset.mul_sum, ← Finsupp.degree_eq_sum, hγ]
  suffices hrev : ∑ k : Fin n, B ^ (n - 1 - k.val) * β k <
      ∑ k : Fin n, B ^ (n - 1 - k.val) * α k by
    have hα' := hsum α hα; have hβ' := hsum β hβ; dsimp only; omega
  rcases ascDegRevLex_lt_iff_exists.mp hlt with hdeg | ⟨_, i, hagree, hbi⟩
  · omega
  let ltS := Finset.univ.filter (fun k : Fin n ↦ k < i)
  let gtS := Finset.univ.filter (fun k : Fin n ↦ i < k)
  have hsplit : ∀ γ : Fin n →₀ ℕ, ∑ k : Fin n, B ^ (n - 1 - k.val) * γ k =
      (∑ k ∈ ltS, B ^ (n - 1 - k.val) * γ k) + B ^ (n - 1 - i.val) * γ i +
        (∑ k ∈ gtS, B ^ (n - 1 - k.val) * γ k) := fun γ ↦ by
    have hp : (Finset.univ : Finset (Fin n)) = (ltS ∪ {i}) ∪ gtS := by
      ext k; simp only [ltS, gtS, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton, true_and, true_iff]
      rcases lt_trichotomy k i with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hd1 : Disjoint ltS ({i} : Finset (Fin n)) :=
      Finset.disjoint_singleton_right.mpr (by simp [ltS])
    have hd2 : Disjoint (ltS ∪ {i}) gtS := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [ltS, gtS, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        Finset.mem_univ, true_and] at h1 h2
      rcases h1 with hlt | rfl
      · exact absurd (lt_trans hlt h2) (lt_irrefl _)
      · exact lt_irrefl _ h2
    conv_lhs => rw [hp]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hhead :
      ∑ k ∈ ltS, B ^ (n - 1 - k.val) * β k = ∑ k ∈ ltS, B ^ (n - 1 - k.val) * α k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hagree k (Finset.mem_filter.mp hk).2]
  have htail : ∑ k ∈ gtS, B ^ (n - 1 - k.val) * β k < B ^ (n - 1 - i.val) := by
    by_cases hlast : i.val + 1 = n
    · have hemp : gtS = ∅ := by
        ext k; simp only [gtS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; exact Fin.le_def.mpr (by omega)
      rw [hemp, Finset.sum_empty]; exact pow_pos (by omega) _
    · have hle1 : ∑ k ∈ gtS, B ^ (n - 1 - k.val) * β k ≤
          B ^ (n - 1 - (i.val + 1)) * ∑ k ∈ gtS, β k := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right hB (by have := (Finset.mem_filter.mp hk).2; exact by omega))
      have hsumβ : ∑ k ∈ gtS, β k ≤ q := by
        rw [← hβ, Finsupp.degree_eq_sum]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      calc ∑ k ∈ gtS, B ^ (n - 1 - k.val) * β k
          ≤ B ^ (n - 1 - (i.val + 1)) * q := hle1.trans (Nat.mul_le_mul_left _ hsumβ)
        _ < B ^ (n - 1 - (i.val + 1)) * B :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self q) (pow_pos (by omega) _)
        _ = B ^ (n - 1 - i.val) := by rw [← pow_succ]; congr 1; omega
  rw [hsplit β, hsplit α, hhead]
  have hstep :
      B ^ (n - 1 - i.val) * β i + B ^ (n - 1 - i.val) ≤ B ^ (n - 1 - i.val) * α i := by
    rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hbi
  omega

/-- Key ascending degrevlex divisibility lemma: if `f ≠ 0` is homogeneous of degree `d`, every
monomial in `f` vanishes at variables `< k`, and the leading exponent has positive `k`-th entry,
then every monomial in `f` has positive `k`-th entry, hence `X k ∣ f`. -/
theorem X_dvd_of_ascDegRevLex_degree_pos {n d : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin n) R} (hf_hom : f.IsHomogeneous d) (hf0 : f ≠ 0) (k : Fin n)
    (hvan : ∀ α ∈ f.support, ∀ i : Fin n, i < k → α i = 0)
    (hpos : 0 < (ascDegRevLex n).degree f k) :
    (∀ α ∈ f.support, 0 < α k) ∧ X k ∣ f := by
  have hall : ∀ α ∈ f.support, 0 < α k := fun α hα ↦ by
    by_contra h0
    have hαk : α k = 0 := Nat.eq_zero_of_not_pos h0
    have hdm := (ascDegRevLex n).degree_mem_support hf0
    have hαd : α.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hf_hom (mem_support_iff.mp hα)
    have hld : ((ascDegRevLex n).degree f).degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hf_hom (mem_support_iff.mp hdm)
    have hgt :
        (ascDegRevLex n).toSyn ((ascDegRevLex n).degree f) < (ascDegRevLex n).toSyn α :=
      ascDegRevLex_lt_iff_exists.mpr (Or.inr ⟨hld.trans hαd.symm, k,
        fun j hj ↦ by rw [hvan _ hdm j hj, hvan _ hα j hj], by omega⟩)
    exact not_lt_of_ge ((ascDegRevLex n).le_degree hα) hgt
  classical
  refine ⟨hall, ∑ α ∈ f.support, monomial (α - Finsupp.single k 1) (f.coeff α), ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [X, monomial_mul_monomial, one_mul, add_comm (Finsupp.single k 1),
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hall α hα))]

/-- Special case `k = 0`: if `f ≠ 0` is homogeneous and `(ascDegRevLex n).degree f 0 > 0`, then
every monomial in `f` has positive `0`-th coordinate and `X 0 ∣ f`. -/
theorem X_zero_dvd_of_ascDegRevLex_degree_pos {n d : ℕ} {R : Type*} [CommSemiring R] [NeZero n]
    {f : MvPolynomial (Fin n) R} (hf_hom : f.IsHomogeneous d) (hf0 : f ≠ 0)
    (hpos : 0 < (ascDegRevLex n).degree f 0) :
    (∀ α ∈ f.support, 0 < α 0) ∧ X (0 : Fin n) ∣ f :=
  X_dvd_of_ascDegRevLex_degree_pos hf_hom hf0 0 (fun _ _ i hi ↦ absurd hi (Fin.not_lt_zero i)) hpos

end AscDegRevLex

end MonomialOrder

/-! ### 2. Class of an exponent, Pommaret division, and Pommaret bases -/

namespace Finsupp

section MinClass

variable {n : ℕ}

/-- The Pommaret class (minimum variable index in the support) of a nonzero exponent
`α : Fin n →₀ ℕ`. -/
def minClass (α : Fin n →₀ ℕ) (hα : α ≠ 0) : Fin n :=
  α.support.min' (Finsupp.support_nonempty_iff.mpr hα)

lemma minClass_def (α : Fin n →₀ ℕ) (hα : α ≠ 0) :
    minClass α hα = α.support.min' (Finsupp.support_nonempty_iff.mpr hα) := rfl

lemma minClass_mem_support (α : Fin n →₀ ℕ) (hα : α ≠ 0) :
    minClass α hα ∈ α.support := Finset.min'_mem _ _

lemma minClass_le {α : Fin n →₀ ℕ} (hα : α ≠ 0) {i : Fin n} (hi : i ∈ α.support) :
    minClass α hα ≤ i := Finset.min'_le _ _ hi

@[simp]
lemma apply_minClass_ne_zero (α : Fin n →₀ ℕ) (hα : α ≠ 0) :
    α (minClass α hα) ≠ 0 := Finsupp.mem_support_iff.mp (minClass_mem_support α hα)

lemma apply_minClass_pos (α : Fin n →₀ ℕ) (hα : α ≠ 0) :
    0 < α (minClass α hα) := Nat.pos_of_ne_zero (apply_minClass_ne_zero α hα)

lemma apply_eq_zero_of_lt_minClass {α : Fin n →₀ ℕ} (hα : α ≠ 0) {i : Fin n}
    (hi : i < minClass α hα) : α i = 0 :=
  by_contra fun hne ↦ not_lt_of_ge (minClass_le hα (Finsupp.mem_support_iff.mpr hne)) hi

@[simp]
lemma minClass_single {i : Fin n} {k : ℕ} (hk : Finsupp.single i k ≠ 0) :
    minClass (Finsupp.single i k) hk = i := by
  have hk0 : k ≠ 0 := fun h ↦ hk (by simp [h])
  simpa [Finsupp.support_single i hk0] using minClass_mem_support (Finsupp.single i k) hk

lemma minClass_eq_iff {α : Fin n →₀ ℕ} (hα : α ≠ 0) {k : Fin n} :
    minClass α hα = k ↔ α k ≠ 0 ∧ ∀ i : Fin n, i < k → α i = 0 :=
  ⟨fun h ↦ h ▸ ⟨apply_minClass_ne_zero α hα, fun _ hi ↦ apply_eq_zero_of_lt_minClass hα hi⟩,
    fun ⟨hk, hlt⟩ ↦ le_antisymm (minClass_le hα (Finsupp.mem_support_iff.mpr hk))
      (by_contra fun h ↦ apply_minClass_ne_zero α hα (hlt _ (lt_of_not_ge h)))⟩

lemma minClass_le_of_le {α β : Fin n →₀ ℕ} (hαβ : α ≤ β) (hα : α ≠ 0) (hβ : β ≠ 0) :
    minClass β hβ ≤ minClass α hα :=
  minClass_le hβ (Finsupp.support_mono hαβ (minClass_mem_support α hα))

end MinClass

section PommaretDvd

variable {n : ℕ}

/-- Pommaret divisibility on `Fin n →₀ ℕ`: `α` Pommaret-divides `β` if `α ≤ β` and, when `α ≠ 0`,
`β` agrees with `α` on all non-multiplicative variables `i > minClass α`. -/
def PommaretDvd (α β : Fin n →₀ ℕ) : Prop :=
  α ≤ β ∧ ∀ hα : α ≠ 0, ∀ i : Fin n, minClass α hα < i → β i = α i

lemma pommaretDvd_iff {α β : Fin n →₀ ℕ} :
    α.PommaretDvd β ↔ α ≤ β ∧ ∀ hα : α ≠ 0, ∀ i : Fin n, minClass α hα < i → β i = α i :=
  Iff.rfl

lemma PommaretDvd.le {α β : Fin n →₀ ℕ} (h : α.PommaretDvd β) : α ≤ β := h.1

lemma PommaretDvd.refl (α : Fin n →₀ ℕ) : α.PommaretDvd α := ⟨le_rfl, fun _ _ _ ↦ rfl⟩

lemma PommaretDvd.minClass_le {α β : Fin n →₀ ℕ} (h : α.PommaretDvd β)
    (hα : α ≠ 0) (hβ : β ≠ 0) : minClass β hβ ≤ minClass α hα :=
  minClass_le_of_le h.1 hα hβ

lemma PommaretDvd.trans {α β γ : Fin n →₀ ℕ} (h₁ : α.PommaretDvd β) (h₂ : β.PommaretDvd γ) :
    α.PommaretDvd γ := by
  refine ⟨h₁.1.trans h₂.1, fun hα i hi ↦ ?_⟩
  have hβ : β ≠ 0 := fun h ↦ hα (le_antisymm (h ▸ h₁.1) bot_le)
  rw [h₂.2 hβ i (lt_of_le_of_lt (h₁.minClass_le hα hβ) hi), h₁.2 hα i hi]

lemma PommaretDvd.antisymm {α β : Fin n →₀ ℕ} (h₁ : α.PommaretDvd β) (h₂ : β.PommaretDvd α) :
    α = β := le_antisymm h₁.1 h₂.1

@[simp]
lemma PommaretDvd.zero_left (β : Fin n →₀ ℕ) : (0 : Fin n →₀ ℕ).PommaretDvd β :=
  ⟨bot_le, fun h ↦ absurd rfl h⟩

/-- Additive characterization of Pommaret divisibility: `α` Pommaret-divides `β` iff `β = α + γ`
with `γ` supported on the multiplicative variables `{i | i ≤ minClass α}` of `α`. -/
theorem pommaretDvd_iff_exists_add {α β : Fin n →₀ ℕ} :
    α.PommaretDvd β ↔
      ∃ γ : Fin n →₀ ℕ, β = α + γ ∧
        ∀ (hα : α ≠ 0) (i : Fin n), i ∈ γ.support → i ≤ minClass α hα := by
  refine ⟨fun h ↦ ⟨β - α, (add_tsub_cancel_of_le h.1).symm, fun hα i hi ↦ by_contra fun hlt ↦
    Finsupp.mem_support_iff.mp hi (by rw [Finsupp.tsub_apply, h.2 hα i (lt_of_not_ge hlt),
      Nat.sub_self])⟩, ?_⟩
  rintro ⟨γ, rfl, hγ⟩
  refine ⟨le_self_add, fun hα i hi ↦ ?_⟩
  have h0 : γ i = 0 := by_contra fun hne ↦
    not_lt_of_ge (hγ hα i (Finsupp.mem_support_iff.mpr hne)) hi
  simp [h0]

end PommaretDvd

end Finsupp

namespace MvPolynomial

section MonomialPommaretBasis

variable {n : ℕ}

/-- A finite set `H` of exponents is a *monomial Pommaret basis* of `U : Set (Fin n →₀ ℕ)` if
`H ⊆ U` and every `β ∈ U` has a unique Pommaret divisor in `H`. -/
def IsMonomialPommaretBasis (H : Finset (Fin n →₀ ℕ)) (U : Set (Fin n →₀ ℕ)) : Prop :=
  (∀ α ∈ H, α ∈ U) ∧ ∀ β ∈ U, ∃! α ∈ H, α.PommaretDvd β

lemma isMonomialPommaretBasis_iff {H : Finset (Fin n →₀ ℕ)} {U : Set (Fin n →₀ ℕ)} :
    IsMonomialPommaretBasis H U ↔ (∀ α ∈ H, α ∈ U) ∧ ∀ β ∈ U, ∃! α ∈ H, α.PommaretDvd β :=
  Iff.rfl

/-- **Uniqueness of monomial Pommaret bases.** Any two monomial Pommaret bases of `U` are equal. -/
theorem IsMonomialPommaretBasis.unique {H₁ H₂ : Finset (Fin n →₀ ℕ)} {U : Set (Fin n →₀ ℕ)}
    (h₁ : IsMonomialPommaretBasis H₁ U) (h₂ : IsMonomialPommaretBasis H₂ U) : H₁ = H₂ := by
  have hsub : ∀ {A B : Finset (Fin n →₀ ℕ)},
      IsMonomialPommaretBasis A U → IsMonomialPommaretBasis B U → A ⊆ B := by
    intro A B hA hB α hαA
    obtain ⟨β, ⟨hβB, hβα⟩, _⟩ := hB.2 α (hA.1 α hαA)
    obtain ⟨α', ⟨hα'A, hα'β⟩, _⟩ := hA.2 β (hB.1 β hβB)
    have hα'_eq : α' = α :=
      (hA.2 α (hA.1 α hαA)).unique ⟨hα'A, hα'β.trans hβα⟩ ⟨hαA, .refl α⟩
    exact (hβα.antisymm (hα'_eq ▸ hα'β)) ▸ hβB
  exact Finset.Subset.antisymm (hsub h₁ h₂) (hsub h₂ h₁)

end MonomialPommaretBasis

end MvPolynomial

namespace MonomialOrder

section PolyPommaretBasis

variable {n : ℕ} {K : Type*} [Field K]

/-- A finite set `H` of polynomials is a *Pommaret basis* of an ideal `I` with respect to `m` if
every `h ∈ H` is nonzero in `I`, `m.degree` is injective on `H`, and `H.image m.degree` is a
monomial Pommaret basis of `monomialUpperSet (m.initialIdeal I)`. -/
def IsPommaretBasis (m : MonomialOrder (Fin n)) (H : Finset (MvPolynomial (Fin n) K))
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∀ h ∈ H, h ∈ I ∧ h ≠ 0) ∧
    Set.InjOn m.degree (H : Set (MvPolynomial (Fin n) K)) ∧
    IsMonomialPommaretBasis (H.image m.degree) (monomialUpperSet (m.initialIdeal I) : Set _)

lemma isPommaretBasis_iff {m : MonomialOrder (Fin n)} {H : Finset (MvPolynomial (Fin n) K)}
    {I : Ideal (MvPolynomial (Fin n) K)} :
    m.IsPommaretBasis H I ↔
      (∀ h ∈ H, h ∈ I ∧ h ≠ 0) ∧
        Set.InjOn m.degree (H : Set (MvPolynomial (Fin n) K)) ∧
        IsMonomialPommaretBasis (H.image m.degree)
          (monomialUpperSet (m.initialIdeal I) : Set _) :=
  Iff.rfl

/-- Every Pommaret basis of an ideal `I` over a field is a Gröbner basis of `I`. -/
theorem IsPommaretBasis.isGroebnerBasis {m : MonomialOrder (Fin n)}
    {H : Finset (MvPolynomial (Fin n) K)} {I : Ideal (MvPolynomial (Fin n) K)}
    (hH : m.IsPommaretBasis H I) :
    m.IsGroebnerBasis (H : Set (MvPolynomial (Fin n) K)) I := by
  refine (isGroebnerBasis_iff_forall_exists_degree_le_degree
    (fun g _ hg0 ↦ m.isUnit_leadingCoeff.mpr hg0)).mpr ⟨fun h hh ↦ (hH.1 h hh).1, ?_⟩
  intro p hp hp0
  obtain ⟨α, ⟨hα, hαp⟩, _⟩ := hH.2.2.2 _ (monomial_degree_mem_initialIdeal hp hp0)
  obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hα
  exact ⟨h, hhH, (hH.1 h hhH).2, hαp.le⟩

end PolyPommaretBasis

end MonomialOrder

/-! ### 3. Quasi-stable and strongly stable monomial ideals & Seiler's criterion -/

namespace MvPolynomial

section QuasiStable

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- A monomial ideal `I` of `MvPolynomial (Fin n) R` is *quasi-stable* if for every nonzero
`monomial α 1 ∈ I` and every `i > minClass α`, there exists `s : ℕ` with
`monomial (α - single (minClass α) 1 + single i s) 1 ∈ I`. -/
def IsQuasiStable (I : Ideal (MvPolynomial (Fin n) R)) : Prop :=
  IsMonomialIdeal I ∧
    ∀ (α : Fin n →₀ ℕ) (hα : α ≠ 0), monomial α (1 : R) ∈ I →
      ∀ i : Fin n, Finsupp.minClass α hα < i →
        ∃ s : ℕ, monomial (α - Finsupp.single (Finsupp.minClass α hα) 1 + Finsupp.single i s)
          (1 : R) ∈ I

lemma isQuasiStable_iff {I : Ideal (MvPolynomial (Fin n) R)} :
    IsQuasiStable I ↔
      IsMonomialIdeal I ∧
        ∀ (α : Fin n →₀ ℕ) (hα : α ≠ 0), monomial α (1 : R) ∈ I →
          ∀ i : Fin n, Finsupp.minClass α hα < i →
            ∃ s : ℕ,
              monomial (α - Finsupp.single (Finsupp.minClass α hα) 1 + Finsupp.single i s)
                (1 : R) ∈ I := Iff.rfl

/-- A monomial ideal `I` of `MvPolynomial (Fin n) R` is *strongly stable* if for every
`monomial α 1 ∈ I` and `i < j` with `0 < α i`, `monomial (α - single i 1 + single j 1) 1 ∈ I`. -/
def IsStronglyStable (I : Ideal (MvPolynomial (Fin n) R)) : Prop :=
  IsMonomialIdeal I ∧
    ∀ (α : Fin n →₀ ℕ) (i j : Fin n), i < j → 0 < α i → monomial α (1 : R) ∈ I →
      monomial (α - Finsupp.single i 1 + Finsupp.single j 1) (1 : R) ∈ I

lemma isStronglyStable_iff {I : Ideal (MvPolynomial (Fin n) R)} :
    IsStronglyStable I ↔
      IsMonomialIdeal I ∧
        ∀ (α : Fin n →₀ ℕ) (i j : Fin n), i < j → 0 < α i → monomial α (1 : R) ∈ I →
          monomial (α - Finsupp.single i 1 + Finsupp.single j 1) (1 : R) ∈ I := Iff.rfl

/-- Every strongly stable monomial ideal is quasi-stable. -/
theorem IsStronglyStable.isQuasiStable {I : Ideal (MvPolynomial (Fin n) R)}
    (hI : IsStronglyStable I) : IsQuasiStable I :=
  ⟨hI.1, fun α hα hmem i hi ↦ ⟨1, hI.2 α _ i hi (Finsupp.apply_minClass_pos α hα) hmem⟩⟩

/-- For any proper ideal `I ≠ ⊤`, the zero exponent does not lie in `monomialUpperSet I`. -/
lemma zero_notMem_monomialUpperSet_of_ne_top {I : Ideal (MvPolynomial (Fin n) R)} (hne : I ≠ ⊤) :
    (0 : Fin n →₀ ℕ) ∉ monomialUpperSet I := fun h0 ↦ by
  rw [mem_monomialUpperSet_iff, ← one_def] at h0
  exact hne ((Ideal.eq_top_iff_one I).mpr h0)

private lemma pommaretDvd_of_dvd_sub_minClass {α β : Fin n →₀ ℕ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : β.PommaretDvd (α - Finsupp.single (Finsupp.minClass α hα) 1)) : β.PommaretDvd α := by
  set k := Finsupp.minClass α hα
  obtain ⟨γ, hγeq, hγsupp⟩ := Finsupp.pommaretDvd_iff_exists_add.mp h
  have hk_le : k ≤ Finsupp.minClass β hβ :=
    Finsupp.minClass_le hα (Finsupp.support_mono (h.le.trans tsub_le_self)
      (Finsupp.minClass_mem_support β hβ))
  refine Finsupp.pommaretDvd_iff_exists_add.mpr ⟨γ + Finsupp.single k 1, ?_, ?_⟩
  · rw [← add_assoc, ← hγeq,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Finsupp.apply_minClass_pos α hα))]
  · intro hβ' i hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with hiγ | hik
    · exact hγsupp hβ' i hiγ
    · rw [Finsupp.support_single k one_ne_zero, Finset.mem_singleton] at hik
      exact hik ▸ hk_le

/-- If `β ∈ monomialUpperSet I` Pommaret-divides `α` and `α - e_{minClass α} ∉ monomialUpperSet I`,
then `β = α`. -/
lemma eq_of_pommaretDvd_of_sub_notMem {I : Ideal (MvPolynomial (Fin n) R)}
    {α β : Fin n →₀ ℕ} (hα : α ≠ 0) (hβ : β ≠ 0) (hβU : β ∈ monomialUpperSet I)
    (hsub : α - Finsupp.single (Finsupp.minClass α hα) 1 ∉ monomialUpperSet I)
    (hdvd : β.PommaretDvd α) : β = α := by
  set k := Finsupp.minClass α hα
  obtain ⟨γ, hγeq, hγsupp⟩ := Finsupp.pommaretDvd_iff_exists_add.mp hdvd
  by_cases hγ0 : γ = 0
  · rw [hγ0, add_zero] at hγeq; exact hγeq.symm
  · exfalso
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hγ0
    have hk_le : k ≤ j := Finsupp.minClass_le hα (Finsupp.mem_support_iff.mpr (by
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      rw [hγeq, add_apply]; omega))
    have hγk_pos : 0 < γ k := by
      by_contra h0; have hγk : γ k = 0 := Nat.eq_zero_of_not_pos h0
      have hβk : β k ≠ 0 := by
        have hαk : α k ≠ 0 := Finsupp.apply_minClass_ne_zero α hα
        rw [hγeq, add_apply, hγk, add_zero] at hαk; exact hαk
      have hjk : j = k := le_antisymm
        ((hγsupp hβ j hj).trans (Finsupp.minClass_le hβ (Finsupp.mem_support_iff.mpr hβk))) hk_le
      exact Finsupp.mem_support_iff.mp hj (hjk ▸ hγk)
    have hβle : β ≤ α - Finsupp.single k 1 := fun i ↦ by
      rw [Finsupp.tsub_apply, hγeq, add_apply]
      by_cases hik : i = k
      · subst hik; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hik]; omega
    exact hsub ((monomialUpperSet I).upper hβle hβU)

/-- Characterization of the monomial Pommaret basis of a proper ideal `I ≠ ⊤`: `α ∈ H` iff
`α ∈ monomialUpperSet I`, `α ≠ 0`, and `α - single (minClass α) 1 ∉ monomialUpperSet I`. -/
theorem IsMonomialPommaretBasis.mem_iff_sub_notMem {I : Ideal (MvPolynomial (Fin n) R)}
    (hne : I ≠ ⊤) {H : Finset (Fin n →₀ ℕ)}
    (hH : IsMonomialPommaretBasis H (monomialUpperSet I : Set (Fin n →₀ ℕ)))
    {α : Fin n →₀ ℕ} :
    α ∈ H ↔ α ∈ monomialUpperSet I ∧
      ∃ hα : α ≠ 0, α - Finsupp.single (Finsupp.minClass α hα) 1 ∉ monomialUpperSet I := by
  have h0not := zero_notMem_monomialUpperSet_of_ne_top hne
  constructor
  · intro hαH
    have hαU : α ∈ monomialUpperSet I := hH.1 α hαH
    have hα : α ≠ 0 := fun h ↦ h0not (h ▸ hαU)
    refine ⟨hαU, hα, fun hsub ↦ ?_⟩
    set k := Finsupp.minClass α hα
    obtain ⟨β, ⟨hβH, hβdvd⟩, _⟩ := hH.2 _ hsub
    have hβ : β ≠ 0 := fun h ↦ h0not (h ▸ hH.1 β hβH)
    have hβeq : β = α := (hH.2 α hαU).unique
      ⟨hβH, pommaretDvd_of_dvd_sub_minClass hα hβ hβdvd⟩ ⟨hαH, .refl α⟩
    have hle : α k ≤ (α - Finsupp.single k 1 : Fin n →₀ ℕ) k := by simpa [hβeq] using hβdvd.le k
    have hpos : 0 < α k := Finsupp.apply_minClass_pos α hα
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at hle; omega
  · rintro ⟨hαU, hα, hsub⟩
    obtain ⟨β, ⟨hβH, hβdvd⟩, _⟩ := hH.2 α hαU
    have hβU := hH.1 β hβH
    exact eq_of_pommaretDvd_of_sub_notMem hα (fun h ↦ h0not (h ▸ hβU)) hβU hsub hβdvd ▸ hβH

/-- **Seiler's criterion.** Over any commutative semiring `R`, a monomial ideal `I` of
`MvPolynomial (Fin n) R` is quasi-stable if and only if `monomialUpperSet I` admits a finite
monomial Pommaret basis. -/
theorem isQuasiStable_iff_exists_isMonomialPommaretBasis
    {I : Ideal (MvPolynomial (Fin n) R)} (hI : IsMonomialIdeal I) :
    IsQuasiStable I ↔ ∃ H : Finset (Fin n →₀ ℕ),
      IsMonomialPommaretBasis H (monomialUpperSet I : Set (Fin n →₀ ℕ)) := by
  classical
  by_cases htop : I = ⊤
  · subst htop
    refine ⟨fun _ ↦ ⟨{0}, fun _ _ ↦ mem_monomialUpperSet_iff.mpr Submodule.mem_top, fun β _ ↦
      ⟨0, ⟨Finset.mem_singleton_self 0, .zero_left β⟩, fun _ h ↦ Finset.mem_singleton.mp h.1⟩⟩,
      fun _ ↦ ⟨isMonomialIdeal_top, fun _ _ _ _ _ ↦ ⟨0, Submodule.mem_top⟩⟩⟩
  have h0not := zero_notMem_monomialUpperSet_of_ne_top htop
  constructor
  · intro hqs
    let Hset : Set (Fin n →₀ ℕ) :=
      {α : Fin n →₀ ℕ | α ∈ monomialUpperSet I ∧
        ∃ hα : α ≠ 0, α - Finsupp.single (Finsupp.minClass α hα) 1 ∉ monomialUpperSet I}
    let G := minimalMonomialFinset I
    have h0G : (0 : Fin n →₀ ℕ) ∉ G := fun h0 ↦
      h0not (mem_minimalMonomialFinset_iff.mp h0).prop
    have hex_s : ∀ g : Fin n →₀ ℕ, ∃ f : Fin n → ℕ, ∀ (hg : g ∈ G) (i : Fin n),
        Finsupp.minClass g (fun h ↦ h0G (h ▸ hg)) < i →
        g - Finsupp.single (Finsupp.minClass g (fun h ↦ h0G (h ▸ hg))) 1 +
          Finsupp.single i (f i) ∈ monomialUpperSet I := fun g ↦ by
      by_cases hg : g ∈ G
      · have hg0 : g ≠ 0 := fun h ↦ h0G (h ▸ hg)
        have hstep : ∀ i : Fin n, ∃ s : ℕ, Finsupp.minClass g hg0 < i →
            g - Finsupp.single (Finsupp.minClass g hg0) 1 + Finsupp.single i s ∈
              monomialUpperSet I := fun i ↦ by
          by_cases hlt : Finsupp.minClass g hg0 < i
          · obtain ⟨s, hs⟩ := hqs.2 g hg0 (mem_minimalMonomialFinset_iff.mp hg).prop i hlt
            exact ⟨s, fun _ ↦ hs⟩
          · exact ⟨0, fun h ↦ absurd h hlt⟩
        choose f hf using hstep; exact ⟨f, fun _ i hi ↦ hf i hi⟩
      · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hg⟩
    choose s hs using hex_s
    let M : ℕ := G.sup fun g ↦ Finset.univ.sup fun i : Fin n ↦ g i + s g i
    have hbdd : ∀ α ∈ Hset, ∀ i : Fin n, α i ≤ M := by
      rintro α ⟨hαU, hα0, hsub⟩ i
      set k := Finsupp.minClass α hα0
      obtain ⟨g, hgmin, hgα⟩ := exists_minimalMonomialExponents_le hαU
      have hgG : g ∈ G := mem_minimalMonomialFinset_iff.mpr hgmin
      have hg0 : g ≠ 0 := fun h ↦ h0G (h ▸ hgG)
      have hgk : g k = α k := by_contra fun hne ↦ hsub <| (monomialUpperSet I).upper
        (fun j ↦ by
          rw [Finsupp.tsub_apply]; by_cases hjk : j = k
          · subst hjk; rw [Finsupp.single_eq_same]; have := hgα k; omega
          · rw [Finsupp.single_eq_of_ne hjk, Nat.sub_zero]; exact hgα j) hgmin.prop
      have hmin_g : Finsupp.minClass g hg0 = k :=
        (Finsupp.minClass_eq_iff hg0).mpr ⟨hgk.symm ▸ Finsupp.apply_minClass_ne_zero α hα0,
          fun j hj ↦ Nat.eq_zero_of_le_zero ((hgα j).trans_eq
            (Finsupp.apply_eq_zero_of_lt_minClass hα0 hj))⟩
      have hgi_le : g i + s g i ≤ M :=
        (Finset.le_sup (f := fun j : Fin n ↦ g j + s g j) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun g ↦ Finset.univ.sup fun j : Fin n ↦ g j + s g j) hgG)
      rcases lt_trichotomy i k with hlt | rfl | hgt
      · rw [Finsupp.apply_eq_zero_of_lt_minClass hα0 hlt]; exact Nat.zero_le _
      · omega
      · have hmem := hs g hgG i (hmin_g.symm ▸ hgt); rw [hmin_g] at hmem
        refine by_contra fun hnot ↦ hsub <| (monomialUpperSet I).upper (fun j ↦ ?_) hmem
        simp only [add_apply, Finsupp.tsub_apply]
        by_cases hjk : j = k
        · subst hjk; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (ne_of_lt hgt),
            hgk, add_zero]
        · by_cases hji : j = i
          · subst hji; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (ne_of_gt hgt),
              Nat.sub_zero]; omega
          · rw [Finsupp.single_eq_of_ne hjk, Finsupp.single_eq_of_ne hji, Nat.sub_zero, add_zero]
            exact hgα j
    have hfin : Hset.Finite := (Set.finite_univ.image fun f : Fin n → Fin (M + 1) ↦
      Finsupp.equivFunOnFinite.symm fun i ↦ (f i).val).subset fun α hα ↦
        ⟨fun i ↦ ⟨α i, Nat.lt_succ_of_le (hbdd α hα i)⟩, Set.mem_univ _, by ext i; simp⟩
    refine ⟨hfin.toFinset, fun α hα ↦ (hfin.mem_toFinset.mp hα).1, fun β hβU ↦ ?_⟩
    have hex : ∀ d : ℕ, ∀ γ : Fin n →₀ ℕ, γ.degree = d → γ ∈ monomialUpperSet I →
        ∃ α ∈ Hset, α.PommaretDvd γ := fun d ↦ by
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro γ hγdeg hγU
        have hγ0 : γ ≠ 0 := fun h ↦ h0not (h ▸ hγU)
        set k := Finsupp.minClass γ hγ0
        by_cases hsub : γ - Finsupp.single k 1 ∈ monomialUpperSet I
        · have hlt : (γ - Finsupp.single k 1).degree < d := by
            have hle : Finsupp.single k 1 ≤ γ :=
              Finsupp.single_le_iff.mpr (Finsupp.apply_minClass_pos γ hγ0)
            have h1 := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
            rw [map_add, Finsupp.degree_single, hγdeg] at h1; omega
          obtain ⟨α, hαH, hαdvd⟩ := ih _ hlt _ rfl hsub
          exact ⟨α, hαH,
            pommaretDvd_of_dvd_sub_minClass hγ0 (fun h ↦ h0not (h ▸ hαH.1)) hαdvd⟩
        · exact ⟨γ, ⟨hγU, hγ0, hsub⟩, .refl γ⟩
    have huniq : ∀ α₁ ∈ Hset, ∀ α₂ ∈ Hset,
        α₁.PommaretDvd β → α₂.PommaretDvd β → α₁ = α₂ := by
      have hsym : ∀ α₁ ∈ Hset, ∀ α₂ ∈ Hset, α₁.PommaretDvd β → α₂.PommaretDvd β →
          ∀ (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0),
          Finsupp.minClass α₁ h₁ ≤ Finsupp.minClass α₂ h₂ → α₁ = α₂ := by
        intro α₁ hα₁ α₂ hα₂ hdvd₁ hdvd₂ h₁ h₂ hle
        by_contra hne
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hα₁.2.2 <| (monomialUpperSet I).upper (fun j ↦ by
            rw [Finsupp.tsub_apply]
            by_cases hjk : j = Finsupp.minClass α₁ h₁
            · subst hjk; rw [Finsupp.apply_eq_zero_of_lt_minClass h₂ hlt]; exact Nat.zero_le _
            · rw [Finsupp.single_eq_of_ne hjk, Nat.sub_zero]
              rcases lt_or_ge (Finsupp.minClass α₁ h₁) j with hj | hj
              · rw [← hdvd₁.2 h₁ j hj]; exact hdvd₂.1 j
              · rw [Finsupp.apply_eq_zero_of_lt_minClass h₂ (lt_of_le_of_lt hj hlt)]
                exact Nat.zero_le _) hα₂.1
        · set k := Finsupp.minClass α₁ h₁
          have hne_k : α₁ k ≠ α₂ k := fun hk_eq ↦ hne <| Finsupp.ext fun j ↦ by
            rcases lt_trichotomy j k with hj | rfl | hj
            · rw [Finsupp.apply_eq_zero_of_lt_minClass h₁ hj,
                Finsupp.apply_eq_zero_of_lt_minClass h₂ (heq ▸ hj)]
            · exact hk_eq
            · rw [← hdvd₁.2 h₁ j hj, ← hdvd₂.2 h₂ j (heq ▸ hj)]
          rcases lt_or_gt_of_ne hne_k with hlt | hgt
          · exact hα₂.2.2 <| heq ▸ (monomialUpperSet I).upper (fun j ↦ by
              rw [Finsupp.tsub_apply]; rcases lt_trichotomy j k with hj | rfl | hj
              · rw [Finsupp.apply_eq_zero_of_lt_minClass h₁ hj]; exact Nat.zero_le _
              · rw [Finsupp.single_eq_same]; omega
              · rw [Finsupp.single_eq_of_ne (ne_of_gt hj), Nat.sub_zero,
                  ← hdvd₁.2 h₁ j hj, ← hdvd₂.2 h₂ j (heq ▸ hj)]) hα₁.1
          · exact hα₁.2.2 <| (monomialUpperSet I).upper (fun j ↦ by
              rw [Finsupp.tsub_apply]; rcases lt_trichotomy j k with hj | rfl | hj
              · rw [Finsupp.apply_eq_zero_of_lt_minClass h₂ (heq ▸ hj)]; exact Nat.zero_le _
              · rw [Finsupp.single_eq_same]; omega
              · rw [Finsupp.single_eq_of_ne (ne_of_gt hj), Nat.sub_zero,
                  ← hdvd₁.2 h₁ j hj, ← hdvd₂.2 h₂ j (heq ▸ hj)]) hα₂.1
      intro α₁ hα₁ α₂ hα₂ hdvd₁ hdvd₂
      rcases le_total (Finsupp.minClass α₁ hα₁.2.1) (Finsupp.minClass α₂ hα₂.2.1) with hle | hle
      · exact hsym α₁ hα₁ α₂ hα₂ hdvd₁ hdvd₂ hα₁.2.1 hα₂.2.1 hle
      · exact (hsym α₂ hα₂ α₁ hα₁ hdvd₂ hdvd₁ hα₂.2.1 hα₁.2.1 hle).symm
    obtain ⟨α, hαH, hαdvd⟩ := hex β.degree β rfl hβU
    exact ⟨α, ⟨hfin.mem_toFinset.mpr hαH, hαdvd⟩,
      fun α' ⟨hα'H, hα'dvd⟩ ↦ huniq α' (hfin.mem_toFinset.mp hα'H) α hαH hα'dvd hαdvd⟩
  · rintro ⟨H, hH⟩
    refine ⟨hI, fun α hα hαmem i hi ↦ ?_⟩
    set k := Finsupp.minClass α hα
    have hex_div : ∀ t : ℕ, ∃ β : H, β.val.PommaretDvd (α + Finsupp.single i t) := fun t ↦ by
      obtain ⟨β, ⟨hβH, hβdvd⟩, _⟩ := hH.2 _ ((monomialUpperSet I).upper le_self_add hαmem)
      exact ⟨⟨β, hβH⟩, hβdvd⟩
    choose φ hφ using hex_div
    have hnot_inj : ¬ Function.Injective φ := fun hinj ↦
      (Set.infinite_univ (α := ℕ)).not_finite
        (Set.Finite.of_finite_image (Set.toFinite _) hinj.injOn)
    obtain ⟨t₁, t₂, hφeq, hne⟩ := Function.not_injective_iff.mp hnot_inj
    set β := (φ t₁).val
    have hβU := hH.1 β (φ t₁).property
    have hβ0 : β ≠ 0 := fun h ↦ h0not (h ▸ hβU)
    have hdvd₁ : β.PommaretDvd (α + Finsupp.single i t₁) := hφ t₁
    have hdvd₂ : β.PommaretDvd (α + Finsupp.single i t₂) := by
      have hval : (φ t₂).val = β := congr_arg Subtype.val hφeq.symm
      rw [← hval]; exact hφ t₂
    have hi_le : i ≤ Finsupp.minClass β hβ0 := by_contra fun hlt ↦ by
      have h1 := hdvd₁.2 hβ0 i (lt_of_not_ge hlt)
      have h2 := hdvd₂.2 hβ0 i (lt_of_not_ge hlt)
      simp only [add_apply, Finsupp.single_eq_same] at h1 h2; omega
    have hβk : β k = 0 := Finsupp.apply_eq_zero_of_lt_minClass hβ0 (lt_of_lt_of_le hi hi_le)
    refine ⟨t₁, (monomialUpperSet I).upper (fun j ↦ ?_) hβU⟩
    simp only [add_apply, Finsupp.tsub_apply]
    by_cases hjk : j = k
    · subst hjk; rw [hβk]; exact Nat.zero_le _
    · rw [Finsupp.single_eq_of_ne hjk, Nat.sub_zero]; exact hdvd₁.1 j

end QuasiStable

end MvPolynomial

namespace MonomialOrder

section HomogeneousPommaretBasis

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {n : ℕ} {K : Type*} [Field K]

/-- Over a field `K`, `m.initialIdeal I` is always a monomial ideal. -/
theorem isMonomialIdeal_initialIdeal (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) : IsMonomialIdeal (m.initialIdeal I) :=
  isMonomialIdeal_iff.mpr fun _ hp α hα ↦ (mem_initialIdeal_iff_forall_monomial.mp hp) α hα

/-- If `I` is a homogeneous ideal of `MvPolynomial (Fin n) K` and `m.initialIdeal I` is
quasi-stable, then `I` admits a homogeneous Pommaret basis `H` with respect to `m`. -/
theorem IsQuasiStable.exists_homogeneous_isPommaretBasis {m : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI_hom : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    (hqs : IsQuasiStable (m.initialIdeal I)) :
    ∃ H : Finset (MvPolynomial (Fin n) K),
      m.IsPommaretBasis H I ∧ ∀ h ∈ H, h.IsHomogeneous (m.degree h).degree := by
  classical
  obtain ⟨E, hE⟩ :=
    (isQuasiStable_iff_exists_isMonomialPommaretBasis (isMonomialIdeal_initialIdeal m I)).mp hqs
  have hI_wh : I.IsHomogeneous (weightedHomogeneousSubmodule K (1 : Fin n → ℕ)) := hI_hom
  have hlift : ∀ α : E, ∃ h : MvPolynomial (Fin n) K,
      h ∈ I ∧ h ≠ 0 ∧ m.degree h = α.val ∧ h.IsHomogeneous α.val.degree := fun α ↦ by
    obtain ⟨f, hfI, hf0, hfα⟩ := monomial_mem_initialIdeal_iff.mp (hE.1 α.val α.property)
    let f' : MvPolynomial (Fin n) K :=
      weightedHomogeneousComponent (1 : Fin n → ℕ)
        (Finsupp.weight (1 : Fin n → ℕ) (m.degree f)) f
    have hf'I : f' ∈ I :=
      weightedHomogeneousComponent_mem_of_mem K (1 : Fin n → ℕ) hI_wh hfI _
    have hf'lt : m.leadingTerm f' = m.leadingTerm f :=
      m.leadingTerm_weightedHomogeneousComponent_weight_degree (1 : Fin n → ℕ) f
    have hf'0 : f' ≠ 0 := fun h0 ↦
      (m.leadingTerm_eq_zero_iff f).not.mpr hf0 (by rw [← hf'lt, h0, leadingTerm_zero])
    have hf'deg : m.degree f' = m.degree f := by simpa using congr_arg m.degree hf'lt
    have hf'hom : f'.IsHomogeneous (m.degree f).degree := by
      rw [IsHomogeneous, Finsupp.degree_eq_weight_one, ← hf'deg]
      exact m.isWeightedHomogeneous_weightedHomogeneousComponent_weight_degree (1 : Fin n → ℕ) f
    let h := monomial (α.val - m.degree f) (1 : K) * f'
    have hmon0 : monomial (α.val - m.degree f) (1 : K) ≠ 0 := by simp
    refine ⟨h, I.mul_mem_left _ hf'I, mul_ne_zero hmon0 hf'0, ?_, ?_⟩
    · rw [m.degree_mul hmon0 hf'0, m.degree_monomial, ite_eq_right one_ne_zero, hf'deg,
        tsub_add_cancel_of_le hfα]
    · have hdeg_eq : (α.val - m.degree f).degree + (m.degree f).degree = α.val.degree := by
        rw [← map_add, tsub_add_cancel_of_le hfα]
      rw [← hdeg_eq]; exact (isHomogeneous_monomial 1 rfl).mul hf'hom
  choose lift hliftI hlift0 hliftDeg hliftHom using hlift
  let H : Finset (MvPolynomial (Fin n) K) := E.attach.image lift
  have hH_img : H.image m.degree = E := by
    ext α; simp only [H, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨by rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩; rwa [hliftDeg ⟨β, hβ⟩],
      fun hα ↦ ⟨lift ⟨α, hα⟩, ⟨α, hα, rfl⟩, hliftDeg ⟨α, hα⟩⟩⟩
  refine ⟨H, ⟨fun h hh ↦ ?_, fun h₁ hh₁ h₂ hh₂ hdeg ↦ ?_, hH_img ▸ hE⟩, fun h hh ↦ ?_⟩
  · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hh; exact ⟨hliftI α, hlift0 α⟩
  · obtain ⟨α₁, _, rfl⟩ := Finset.mem_image.mp hh₁
    obtain ⟨α₂, _, rfl⟩ := Finset.mem_image.mp hh₂
    rw [show α₁ = α₂ from Subtype.ext (by rw [← hliftDeg α₁, ← hliftDeg α₂, hdeg])]
  · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hh; rw [hliftDeg α]; exact hliftHom α

end HomogeneousPommaretBasis

end MonomialOrder

/-! ### 4. Class interval, Krull dimension, and evaluation at `X 0 = 0` -/

namespace MvPolynomial

section ClassAndDim

variable {n : ℕ} {K : Type*} [Field K]

/-- Repeatedly shift all coordinates `< j` of `γ ∈ monomialUpperSet I` into `j` using
quasi-stability. -/
private lemma shift_below_to_target {I : Ideal (MvPolynomial (Fin n) K)} (hne : I ≠ ⊤)
    (hqs : IsQuasiStable I) (j : Fin n) {γ : Fin n →₀ ℕ} (hγU : γ ∈ monomialUpperSet I) :
    ∃ S : ℕ, γ.filter (fun i : Fin n ↦ j ≤ i) + Finsupp.single j S ∈ monomialUpperSet I := by
  classical
  have h0not := zero_notMem_monomialUpperSet_of_ne_top hne
  suffices h : ∀ m : ℕ, ∀ δ : Fin n →₀ ℕ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), δ i) = m →
      δ ∈ monomialUpperSet I →
      ∃ S : ℕ, δ.filter (fun i : Fin n ↦ j ≤ i) + Finsupp.single j S ∈ monomialUpperSet I from
    h _ γ rfl hγU
  intro m; induction m with
  | zero =>
    intro δ hsum hδU
    refine ⟨0, ?_⟩
    have heq : δ.filter (fun i : Fin n ↦ j ≤ i) + Finsupp.single j 0 = δ := by
      ext i; simp only [Finsupp.filter_apply, Finsupp.single_zero, add_zero]
      split_ifs with hij
      · rfl
      · exact (Finset.sum_eq_zero_iff.mp hsum i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hij⟩)).symm
    rwa [heq]
  | succ m ih =>
    intro δ hsum hδU
    have hδ0 : δ ≠ 0 := fun h ↦ h0not (h ▸ hδU)
    by_cases hle : j ≤ Finsupp.minClass δ hδ0
    · have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), δ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finsupp.apply_eq_zero_of_lt_minClass hδ0
          (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hle)
      omega
    · set k := Finsupp.minClass δ hδ0
      have hkj : k < j := lt_of_not_ge hle
      obtain ⟨s, hs⟩ := hqs.2 δ hδ0 hδU j hkj
      set δ₁ := δ - Finsupp.single k 1 + Finsupp.single j s
      have hsum₁ : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), δ₁ i) = m := by
        have hkmem : k ∈ Finset.univ.filter (fun i : Fin n ↦ i < j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩
        have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), δ₁ i) + 1 =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j), δ i := by
          rw [← Finset.add_sum_erase _ _ hkmem, ← Finset.add_sum_erase _ _ hkmem, add_right_comm]
          congr 1
          · simp only [δ₁, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (ne_of_lt hkj), add_zero]
            exact Nat.sub_add_cancel (Finsupp.apply_minClass_pos δ hδ0)
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne_ik : i ≠ k := (Finset.mem_erase.mp hi).1
            have hlt_ij : i < j := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
            simp [δ₁, Finsupp.single_eq_of_ne hne_ik, Finsupp.single_eq_of_ne (ne_of_lt hlt_ij)]
        omega
      obtain ⟨S, hS⟩ := ih δ₁ hsum₁ hs
      refine ⟨s + S, ?_⟩
      have heq : δ₁.filter (fun i : Fin n ↦ j ≤ i) + Finsupp.single j S =
          δ.filter (fun i : Fin n ↦ j ≤ i) + Finsupp.single j (s + S) := by
        ext i; simp only [δ₁, add_apply, Finsupp.filter_apply, Finsupp.tsub_apply]
        by_cases hij : j ≤ i
        · rw [ite_eq_left hij, ite_eq_left hij,
            Finsupp.single_eq_of_ne (ne_of_gt (lt_of_lt_of_le hkj hij)), Nat.sub_zero]
          by_cases hji : i = j
          · subst hji; simp [add_assoc]
          · simp [Finsupp.single_eq_of_ne hji]
        · rw [ite_eq_right hij, ite_eq_right hij]
          simp [Finsupp.single_eq_of_ne (ne_of_lt (lt_of_not_ge hij))]
      rwa [← heq]

/-- If `γ ∈ monomialUpperSet I` for a proper quasi-stable ideal `I` with Pommaret basis `H` and
no pure power of any variable `< D` lies in `H`, then `γ` has some support coordinate `≥ D`. -/
lemma IsMonomialPommaretBasis.exists_support_ge_of_no_pure_lt
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤)
    {H : Finset (Fin n →₀ ℕ)}
    (hH : IsMonomialPommaretBasis H (monomialUpperSet I : Set (Fin n →₀ ℕ)))
    {D : ℕ} (hlt : ∀ i : Fin n, i.val < D → ∀ a : ℕ, 0 < a → Finsupp.single i a ∉ H)
    {γ : Fin n →₀ ℕ} (hγU : γ ∈ monomialUpperSet I) :
    ∃ j ∈ γ.support, D ≤ j.val := by
  classical
  have h0not := zero_notMem_monomialUpperSet_of_ne_top hne
  have hqs := (isQuasiStable_iff_exists_isMonomialPommaretBasis hI).mpr ⟨H, hH⟩
  have hγ0 : γ ≠ 0 := fun h ↦ h0not (h ▸ hγU)
  set jmax := γ.support.max' (Finsupp.support_nonempty_iff.mpr hγ0)
  by_contra hno; push Not at hno
  have hjmax_lt : jmax.val < D := hno jmax (Finset.max'_mem _ _)
  obtain ⟨S, hS⟩ := shift_below_to_target hne hqs jmax hγU
  have heq : γ.filter (fun i : Fin n ↦ jmax ≤ i) + Finsupp.single jmax S =
      Finsupp.single jmax (γ jmax + S) := by
    ext i; simp only [add_apply, Finsupp.filter_apply]
    by_cases hij : i = jmax
    · subst hij; simp
    · rw [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij, add_zero]
      split_ifs with hge
      · exact Finsupp.notMem_support_iff.mp fun hi ↦
          hij (le_antisymm (Finset.le_max' _ _ hi) hge)
      · rfl
  rw [heq] at hS
  have hex : ∃ t : ℕ, Finsupp.single jmax t ∈ monomialUpperSet I := ⟨γ jmax + S, hS⟩
  let t₀ := Nat.find hex
  have ht₀_mem : Finsupp.single jmax t₀ ∈ monomialUpperSet I := Nat.find_spec hex
  have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero fun h0 ↦ h0not (by simpa [h0] using ht₀_mem)
  have hne0 : Finsupp.single jmax t₀ ≠ 0 := fun h ↦ by
    have := congr_arg (fun f : Fin n →₀ ℕ ↦ f jmax) h; simp at this; omega
  have hsub : Finsupp.single jmax t₀ - Finsupp.single (Finsupp.minClass _ hne0) 1 ∉
      monomialUpperSet I := by
    rw [Finsupp.minClass_single]
    have hts : Finsupp.single jmax t₀ - Finsupp.single jmax 1 = Finsupp.single jmax (t₀ - 1) := by
      ext i; simp only [Finsupp.tsub_apply]
      by_cases hij : i = jmax
      · subst hij; simp
      · simp [Finsupp.single_eq_of_ne hij]
    rw [hts]; exact Nat.find_min hex (Nat.sub_lt ht₀_pos Nat.one_pos)
  exact hlt jmax hjmax_lt t₀ ht₀_pos ((hH.mem_iff_sub_notMem hne).mpr ⟨ht₀_mem, hne0, hsub⟩)

/-- **Upward class existence.** For a proper monomial ideal `I ≠ ⊤` with monomial Pommaret basis
`H`, if `α ∈ H` (`hα : α ≠ 0`) and `minClass α < j`, then there exists `β ∈ H` with
`minClass β = j`. -/
theorem IsMonomialPommaretBasis.exists_minClass_eq_of_lt
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤)
    {H : Finset (Fin n →₀ ℕ)}
    (hH : IsMonomialPommaretBasis H (monomialUpperSet I : Set (Fin n →₀ ℕ)))
    {α : Fin n →₀ ℕ} (hαH : α ∈ H) (hα : α ≠ 0) {j : Fin n} (hj : Finsupp.minClass α hα < j) :
    ∃ β ∈ H, ∃ hβ : β ≠ 0, Finsupp.minClass β hβ = j := by
  classical
  have h0not := zero_notMem_monomialUpperSet_of_ne_top hne
  have hqs := (isQuasiStable_iff_exists_isMonomialPommaretBasis hI).mpr ⟨H, hH⟩
  set α' := α - Finsupp.single (Finsupp.minClass α hα) 1
  have hα'not : α' ∉ monomialUpperSet I := ((hH.mem_iff_sub_notMem hne).mp hαH).2.2
  obtain ⟨s₀, hs₀⟩ := hqs.2 α hα (hH.1 α hαH) j hj
  obtain ⟨S, hS⟩ := shift_below_to_target hne hqs j hs₀
  set δ := α'.filter (fun i : Fin n ↦ j ≤ i)
  have hδnot : δ ∉ monomialUpperSet I := fun h ↦ hα'not <| (monomialUpperSet I).upper
    (fun i ↦ by
      simp only [δ, Finsupp.filter_apply]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]) h
  have hmem_ex : ∃ t : ℕ, δ + Finsupp.single j t ∈ monomialUpperSet I := by
    refine ⟨s₀ + S, ?_⟩
    have heq : (α' + Finsupp.single j s₀).filter (fun i : Fin n ↦ j ≤ i) + Finsupp.single j S =
        δ + Finsupp.single j (s₀ + S) := by
      ext i; simp only [δ, add_apply, Finsupp.filter_apply]
      by_cases hij : j ≤ i
      · rw [ite_eq_left hij, ite_eq_left hij]
        by_cases hji : i = j
        · subst hji; simp [add_assoc]
        · simp [Finsupp.single_eq_of_ne hji]
      · rw [ite_eq_right hij, ite_eq_right hij]
        simp [Finsupp.single_eq_of_ne (ne_of_lt (lt_of_not_ge hij))]
    rwa [← heq]
  let t₀ := Nat.find hmem_ex
  have ht₀_mem : δ + Finsupp.single j t₀ ∈ monomialUpperSet I := Nat.find_spec hmem_ex
  have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero fun h0 ↦ hδnot (by simpa [h0] using ht₀_mem)
  set β := δ + Finsupp.single j t₀
  have hβ0 : β ≠ 0 := fun h ↦ h0not (h ▸ ht₀_mem)
  have hminβ : Finsupp.minClass β hβ0 = j := (Finsupp.minClass_eq_iff hβ0).mpr
    ⟨by simp only [β, add_apply, Finsupp.single_eq_same]; omega,
      fun i hi ↦ by simp [β, δ, not_le.mpr hi, Finsupp.single_eq_of_ne (ne_of_lt hi)]⟩
  have hβsub : β - Finsupp.single j 1 ∉ monomialUpperSet I := by
    have heq : β - Finsupp.single j 1 = δ + Finsupp.single j (t₀ - 1) := by
      ext i; simp only [β, Finsupp.tsub_apply, add_apply]
      by_cases hij : i = j
      · subst hij; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hij]
    rw [heq]; exact Nat.find_min hmem_ex (Nat.sub_lt ht₀_pos Nat.one_pos)
  exact ⟨β, (hH.mem_iff_sub_notMem hne).mpr ⟨ht₀_mem, hβ0, hminβ.symm ▸ hβsub⟩, hβ0, hminβ⟩

/-- **Krull dimension via Pommaret basis.** For a proper monomial ideal `I` with monomial
Pommaret basis `H`, if `D ≤ n` is the least index above which every variable occurs as a pure
power in `H`, then `ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = D`. -/
theorem ringKrullDim_quotient_of_isMonomialPommaretBasis
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤)
    {H : Finset (Fin n →₀ ℕ)}
    (hH : IsMonomialPommaretBasis H (monomialUpperSet I : Set (Fin n →₀ ℕ)))
    {D : ℕ} (hDn : D ≤ n)
    (hge : ∀ j : Fin n, D ≤ j.val → ∃ a : ℕ, 0 < a ∧ Finsupp.single j a ∈ H)
    (hlt : ∀ i : Fin n, i.val < D → ∀ a : ℕ, 0 < a → Finsupp.single i a ∉ H) :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = (D : WithBot ℕ∞) := by
  classical
  rw [ringKrullDim_quotient_eq_iSup_of_monomial fun _ hp α hα ↦ hI.mem_iff.mp hp α hα]
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < D)
  have hS₀_card : S₀.card = D := by
    have heq : S₀ = (Finset.univ : Finset (Fin D)).map
        ⟨fun i : Fin D ↦ ⟨i.val, lt_of_lt_of_le i.isLt hDn⟩,
          fun a b h ↦ Fin.ext (by simpa using congr_arg Fin.val h)⟩ := by
      ext x; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hS₀_avoid : ∀ α : Fin n →₀ ℕ, (α.support : Set (Fin n)) ⊆ S₀ → monomial α (1 : K) ∉ I := by
    intro α hα hmem
    obtain ⟨j, hj, hjD⟩ := hH.exists_support_ge_of_no_pure_lt hI hne hlt hmem
    have := (Finset.mem_filter.mp (hα hj)).2; omega
  refine le_antisymm (iSup₂_le fun S hS ↦ ?_) (le_iSup₂_of_le S₀ hS₀_avoid (by rw [hS₀_card]))
  have hsub : S ⊆ S₀ := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by_contra fun hge' ↦ by
    obtain ⟨a, _, haH⟩ := hge j (le_of_not_gt hge')
    refine hS (Finsupp.single j a) (fun i hi ↦ ?_) (hH.1 _ haH)
    have hij : i = j := by_contra fun hne' ↦
      Finsupp.mem_support_iff.mp hi (Finsupp.single_eq_of_ne hne')
    exact hij ▸ hj⟩
  exact_mod_cast (Finset.card_le_card hsub).trans_eq hS₀_card

end ClassAndDim

section EvalZero

/-- The `K`-algebra homomorphism `K[Fin (m + 1)] →ₐ[K] K[Fin m]` sending `X 0 ↦ 0` and
`X (i.succ) ↦ X i`. -/
noncomputable def evalZeroAlgHom (K : Type*) [CommSemiring K] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin m) K :=
  killCompl (Fin.succ_injective m)

lemma evalZeroAlgHom_def (K : Type*) [CommSemiring K] (m : ℕ) :
    evalZeroAlgHom K m = killCompl (Fin.succ_injective m) := rfl

@[simp]
lemma evalZeroAlgHom_X_zero (K : Type*) [CommSemiring K] (m : ℕ) :
    evalZeroAlgHom K m (X 0) = 0 := by
  simp only [evalZeroAlgHom, killCompl, aeval_X]
  rw [dite_eq_right]; rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi

@[simp]
lemma evalZeroAlgHom_X_succ (K : Type*) [CommSemiring K] (m : ℕ) (i : Fin m) :
    evalZeroAlgHom K m (X i.succ) = X i := by
  simpa [evalZeroAlgHom] using
    killCompl_rename_app (Fin.succ_injective m) (X i : MvPolynomial (Fin m) K)

lemma evalZeroAlgHom_C (K : Type*) [CommSemiring K] (m : ℕ) (c : K) :
    evalZeroAlgHom K m (C c) = C c := by
  simp [evalZeroAlgHom]

@[simp]
lemma coeff_evalZeroAlgHom {K : Type*} [CommSemiring K] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) K) (β : Fin m →₀ ℕ) :
    (evalZeroAlgHom K m f).coeff β = f.coeff (β.mapDomain Fin.succ) := by
  rw [evalZeroAlgHom, coeff_killCompl]

lemma evalZeroAlgHom_rename_succ (K : Type*) [CommSemiring K] (m : ℕ)
    (p : MvPolynomial (Fin m) K) : evalZeroAlgHom K m (rename Fin.succ p) = p :=
  killCompl_rename_app (Fin.succ_injective m) p

lemma evalZeroAlgHom_surjective (K : Type*) [CommSemiring K] (m : ℕ) :
    Function.Surjective (evalZeroAlgHom K m) :=
  fun p ↦ ⟨rename Fin.succ p, evalZeroAlgHom_rename_succ K m p⟩

lemma ker_evalZeroAlgHom (K : Type*) [CommRing K] (m : ℕ) :
    RingHom.ker (evalZeroAlgHom K m).toRingHom =
      Ideal.span ({X (0 : Fin (m + 1))} : Set _) := by
  classical
  ext f; rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change evalZeroAlgHom K m f = 0 ↔ X (0 : Fin (m + 1)) ∣ f
  refine ⟨fun hf ↦ ?_, by rintro ⟨q, rfl⟩; simp [map_mul, evalZeroAlgHom_X_zero]⟩
  have hcoeff : ∀ α ∈ f.support, 0 < α 0 := fun α hα ↦ by
    by_contra h0; have hα0 : α 0 = 0 := Nat.eq_zero_of_not_pos h0
    have hsub : (α.support : Set (Fin (m + 1))) ⊆ Set.range Fin.succ := fun i hi ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact absurd hα0 (Finsupp.mem_support_iff.mp hi)
      · exact ⟨j, rfl⟩
    have hc := congr_arg (fun p ↦ p.coeff (α.comapDomain Fin.succ (Fin.succ_injective m).injOn)) hf
    rw [coeff_evalZeroAlgHom,
      α.mapDomain_comapDomain Fin.succ (Fin.succ_injective m) hsub] at hc
    exact (mem_support_iff.mp hα) (by simpa using hc)
  refine ⟨∑ α ∈ f.support, monomial (α - Finsupp.single 0 1) (f.coeff α), ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hle : Finsupp.single (0 : Fin (m + 1)) 1 ≤ α := Finsupp.single_le_iff.mpr (hcoeff α hα)
  rw [X, monomial_mul_monomial, one_mul, add_comm (Finsupp.single (0 : Fin (m + 1)) 1),
    tsub_add_cancel_of_le hle]

lemma isHomogeneous_evalZeroAlgHom {K : Type*} [CommSemiring K] {m d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) K} (hf : f.IsHomogeneous d) :
    (evalZeroAlgHom K m f).IsHomogeneous d := by
  intro β hβ
  rw [coeff_evalZeroAlgHom] at hβ
  have hd := hf hβ
  have hdeg : (β.mapDomain Fin.succ).degree = β.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ,
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi),
      zero_add]
    exact Finset.sum_congr rfl fun i _ ↦
      Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m) β i
  have h1 : Finsupp.weight (1 : Fin (m + 1) → ℕ) (β.mapDomain Fin.succ) =
      (β.mapDomain Fin.succ).degree :=
    (DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Fin (m + 1))) _).symm
  have h2 : Finsupp.weight (1 : Fin m → ℕ) β = β.degree :=
    (DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Fin m)) _).symm
  rw [h2, ← hdeg, ← h1]; exact hd

end EvalZero

end MvPolynomial
