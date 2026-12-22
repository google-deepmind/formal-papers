module

public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import PaperLib.InformationTheory.Coding.MinimalCode
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.InformationTheory.Coding.CharacterSum
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import PaperLib.InformationTheory.Cryptography.SecretSharing.MasseyScheme
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Evaluation Codes, Ternary Walsh Transform, and Minimal Code Criterion

This module develops the covering-weight characterization of minimal codewords over finite fields,
generic linear evaluation codes $\mathscr{C}_f$ attached to nonlinear functions
$f : \mathbb{F}_q^n \to \mathbb{F}_q$ with $f(0) = 0$, the ternary Walsh transform with respect to
a primitive cube root of unity $\zeta \in \mathbb{C}$, the Heng--Ding--Zhou weight distribution,
and the ternary Walsh-sum criterion for $1$-minimality:

1. **Covering-weight characterization and $1$-minimality**: over any finite field $K$ of order $q$,
   a word $w_2$ covers $w_1$ ($\mathrm{supp}(w_1) \subseteq \mathrm{supp}(w_2)$) if and only if
   $\sum_{c \in K^\times} \mathrm{wt}(w_2 + c w_1) + \mathrm{wt}(w_1) = (q - 1)\,\mathrm{wt}(w_2)$
   (equivalently in $\mathbb{N}$-subtraction or $\mathbb{Z}$-cast form), and a linear code
   $\mathcal{C}$ is $1$-minimal if and only if whenever $w, y \in \mathcal{C} \setminus \{0\}$
   satisfy $\mathrm{supp}(y) \subseteq \mathrm{supp}(w)$, $y$ is a unit scalar multiple of $w$.
2. **Generic linear evaluation code $\mathscr{C}_f$**: for a commutative ring $F$ and $n$,
   and $f : F^n \to F$, `TauCeti.genericEvalMap F n f` maps $(\alpha, w) \in F \times F^n$ to
   $x \mapsto \alpha f(x) + w \cdot x$ on $F^n \setminus \{0\}$; over a field $F$, its range
   `TauCeti.genericEvalCode F n f` has length $\lvert F\rvert^n - 1$ and, whenever $f(0) = 0$ and
   $f$ is not linear, dimension $n + 1$ (which also forces $1 \le n$).
3. **Ternary Walsh transform and primitive cube roots**: for any primitive cube root of unity
   $\zeta \in \mathbb{C}$ (`IsPrimitiveRoot ζ 3`, including `ZMod.stdAddChar (N := 3) 1`), we
   show $1 + \zeta + \zeta^2 = 0$, $\mathrm{Re}(\zeta) = \mathrm{Re}(\zeta^2) = -1/2$, character
   orthogonality on $\mathbb{F}_3^n$, and the exact Hamming weights of
   `TauCeti.genericEvalMap (ZMod 3) n f (α, w)` for $\alpha = 0$ and $\alpha = \pm 1$ in terms of
   `TauCeti.ternaryWalsh ζ f (±w)`.
4. **Weight distribution and $1$-minimality criterion**: when $f : \mathbb{F}_3^n \to \mathbb{F}_3$
   satisfies $f(0) = 0$ and is not linear, we determine the exact weight multiset and weight
   distribution of $\mathscr{C}_f$ and prove that $\mathscr{C}_f$ is $1$-minimal if and only if for
   all pairwise distinct $w_1, w_2, w_3 \in \mathbb{F}_3^n$ with $w_1 + w_2 + w_3 = 0$, neither
   $\mathrm{Re}(\hat{f}(w_1)) + \mathrm{Re}(\hat{f}(w_2)) + \mathrm{Re}(\hat{f}(w_3))$ nor
   $\mathrm{Re}(\hat{f}(w_1)) + \mathrm{Re}(\hat{f}(w_2)) - 2\,\mathrm{Re}(\hat{f}(w_3))$ equals
   $3^n$, illustrated by non-minimal and $1$-minimal witnesses over $\mathbb{F}_3^2$ and
   $\mathbb{F}_3^3$.

## Main declarations

* `TauCeti.coversWord_iff_sum_units_hammingNorm_add_eq`,
  `TauCeti.coversWord_iff_sum_units_hammingNorm_eq_sub`,
  `TauCeti.coversWord_iff_sum_units_hammingNorm_eq_sub_int`,
  `TauCeti.LinearCode.isMinimalCode_one_iff_forall_coversWord`.
* `TauCeti.genericEvalMap`, `TauCeti.genericEvalMap_def`, `TauCeti.genericEvalMap_apply`,
  `TauCeti.genericEvalCode`, `TauCeti.genericEvalCode_def`, `TauCeti.mem_genericEvalCode_iff`,
  `TauCeti.card_nonzeroFinVec`, `TauCeti.genericEvalMap_injective_of_not_linear`,
  `TauCeti.genericEvalEncodingEquiv`, `TauCeti.finrank_genericEvalCode_of_not_linear`,
  `TauCeti.one_le_of_not_linear`.
* `TauCeti.ternaryWalsh`, `TauCeti.ternaryWalsh_def`,
  `TauCeti.isPrimitiveRoot_stdAddChar_one_three`, `TauCeti.stdAddChar_three_eq_pow`,
  `TauCeti.one_add_add_sq_eq_zero`, `TauCeti.re_eq_neg_half`, `TauCeti.re_sq_eq_neg_half`,
  `TauCeti.one_add_two_mul_re_pow_val`, `TauCeti.sum_pow_val_dotProduct`,
  `TauCeti.hammingNorm_genericEvalMap_zero_left`,
  `TauCeti.three_mul_hammingNorm_genericEvalMap_neg_one`,
  `TauCeti.three_mul_hammingNorm_genericEvalMap_one`,
  `TauCeti.hammingNorm_genericEvalMap_neg_one_of_pos`,
  `TauCeti.hammingNorm_genericEvalMap_one_of_pos`.
* `TauCeti.genericEvalWeight`, `TauCeti.weightMultiset_genericEvalCode`,
  `TauCeti.weightDistribution_genericEvalCode`,
  `TauCeti.weightDistribution_genericEvalCode_eq_add`,
  `TauCeti.isMinimalCode_one_genericEvalCode_iff`,
  `TauCeti.not_isMinimalCode_one_genericEvalCode_sqZeroTwo`,
  `TauCeti.isMinimalCode_one_genericEvalCode_sumSqThree`.

## References

* Wajid M. Shaikh, Rupali S. Jain, B. Surendranath Reddy, Bhagyashri S. Patil, Sahar M. A.
  Maqbol, *A new approach to construct minimal linear codes over $\mathbb{F}_{3}$*,
  arXiv:2404.06768 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

open Finset
open PaperLib.InformationTheory.Coding

/-! ### 1. Covering-Weight Characterization and Minimal-Code Equivalence -/

section CoveringAndMinimality

private lemma coord_sum_units_add_ne_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (a b : K) :
    (Fintype.card K - 1) * (if b ≠ 0 then 1 else 0) ≤
      (∑ c : Kˣ, if b + (c : K) * a ≠ 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) ∧
    ((∑ c : Kˣ, if b + (c : K) * a ≠ 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) =
      (Fintype.card K - 1) * (if b ≠ 0 then 1 else 0) ↔ (a ≠ 0 → b ≠ 0)) := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp [ha, hb]
    · simp [ha, hb, Fintype.card_units]
  · by_cases hb : b = 0
    · subst hb
      have hne : ∀ c : Kˣ, (0 : K) + (c : K) * a ≠ 0 := fun c ↦ by
        rw [zero_add]
        exact mul_ne_zero c.isUnit.ne_zero ha
      have hsum : (∑ c : Kˣ, if (0 : K) + (c : K) * a ≠ 0 then 1 else 0) =
          Fintype.card K - 1 := by
        have hite : ∀ c : Kˣ, (if (0 : K) + (c : K) * a ≠ 0 then 1 else 0) = 1 := fun c ↦ by
          split_ifs with h
          · rfl
          · exact absurd (hne c) h
        simp_rw [hite]
        simp [Fintype.card_units]
      rw [hsum]
      simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, not_true_eq_false, mul_zero,
        imp_false]
      exact ⟨Nat.zero_le _, ⟨Nat.succ_ne_zero _, False.elim⟩⟩
    · simp only [ha, hb, ne_eq, not_false_eq_true, ↓reduceIte, mul_one, imp_self, iff_true]
      let c₀ : Kˣ := Units.mk0 (-b * a⁻¹) (mul_ne_zero (neg_ne_zero.mpr hb) (inv_ne_zero ha))
      have huniq : ∀ c : Kˣ, b + (c : K) * a = 0 ↔ c = c₀ := by
        intro c
        constructor
        · intro h0
          apply Units.ext
          dsimp [c₀]
          apply mul_right_cancel₀ ha
          rw [inv_mul_cancel_right₀ ha]
          exact eq_neg_of_add_eq_zero_right h0
        · rintro rfl
          dsimp [c₀]
          rw [inv_mul_cancel_right₀ ha, add_neg_cancel]
      have hcnt : (∑ c : Kˣ, if b + (c : K) * a ≠ 0 then 1 else 0) =
          ((univ : Finset Kˣ).erase c₀).card := by
        rw [← card_filter]
        congr 1
        ext c
        simp [huniq, and_comm]
      rw [hcnt, card_erase_of_mem (mem_univ c₀), card_univ, Fintype.card_units]
      omega

private lemma sum_eq_sum_iff_of_ge {α : Type*} (s : Finset α) {f g : α → ℕ}
    (hle : ∀ i ∈ s, g i ≤ f i) :
    ∑ i ∈ s, f i = ∑ i ∈ s, g i ↔ ∀ i ∈ s, f i = g i := by
  refine ⟨fun heq i hi ↦ ?_, fun heq ↦ Finset.sum_congr rfl heq⟩
  by_contra hne
  have hlt : g i < f i := lt_of_le_of_ne (hle i hi) (Ne.symm hne)
  exact (Finset.sum_lt_sum hle ⟨i, hi, hlt⟩).ne' heq

/-- Coordinatewise covering-weight inequality: for any two words `w₁, w₂ : ι → K` over a finite
field `K`, `(q - 1) * wt(w₂) ≤ ∑_{c ∈ Kˣ} wt(w₂ + c • w₁) + wt(w₁)`. -/
theorem mul_hammingNorm_le_sum_units_hammingNorm_add {ι K : Type*} [Fintype ι] [Field K]
    [Fintype K] [DecidableEq K] (w₁ w₂ : ι → K) :
    (Fintype.card K - 1) * hammingNorm w₂ ≤
      (∑ c : Kˣ, hammingNorm (w₂ + (c : K) • w₁)) + hammingNorm w₁ := by
  let _ := Classical.decEq ι
  have hterm : ∀ c : Kˣ, hammingNorm (w₂ + (c : K) • w₁) =
      ∑ i : ι, if w₂ i + (c : K) * w₁ i ≠ 0 then 1 else 0 := fun c ↦ by
    rw [← card_wordSupport, ← univ_inter (wordSupport _), ← filter_mem_eq_inter, card_filter]
    simp_rw [mem_wordSupport]; rfl
  simp_rw [hterm]
  rw [sum_comm]
  have hsum_w₁ : hammingNorm w₁ = ∑ i : ι, if w₁ i ≠ 0 then 1 else 0 := by
    rw [← card_wordSupport, ← univ_inter (wordSupport _), ← filter_mem_eq_inter, card_filter]
    simp_rw [mem_wordSupport]
  have hsum_w₂ : (Fintype.card K - 1) * hammingNorm w₂ =
      ∑ i : ι, (Fintype.card K - 1) * (if w₂ i ≠ 0 then 1 else 0) := by
    rw [← card_wordSupport, ← univ_inter (wordSupport _), ← filter_mem_eq_inter, card_filter,
      mul_sum]
    simp_rw [mem_wordSupport]
  rw [hsum_w₁, hsum_w₂, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ (coord_sum_units_add_ne_zero (w₁ i) (w₂ i)).1

/-- Covering-weight identity: `w₂` covers `w₁` (`supp(w₁) ⊆ supp(w₂)`) if and only if
`∑_{c ∈ Kˣ} wt(w₂ + c • w₁) + wt(w₁) = (q - 1) * wt(w₂)`. -/
theorem coversWord_iff_sum_units_hammingNorm_add_eq {ι K : Type*} [Fintype ι] [Field K]
    [Fintype K] [DecidableEq K] (w₁ w₂ : ι → K) :
    CoversWord w₂ w₁ ↔
      (∑ c : Kˣ, hammingNorm (w₂ + (c : K) • w₁)) + hammingNorm w₁ =
        (Fintype.card K - 1) * hammingNorm w₂ := by
  let _ := Classical.decEq ι
  have hterm : ∀ c : Kˣ, hammingNorm (w₂ + (c : K) • w₁) =
      ∑ i : ι, if w₂ i + (c : K) * w₁ i ≠ 0 then 1 else 0 := fun c ↦ by
    rw [← card_wordSupport, ← univ_inter (wordSupport _), ← filter_mem_eq_inter, card_filter]
    simp_rw [mem_wordSupport]; rfl
  simp_rw [hterm]
  rw [sum_comm]
  have hsum_w₁ : hammingNorm w₁ = ∑ i : ι, if w₁ i ≠ 0 then 1 else 0 := by
    rw [← card_wordSupport, ← univ_inter (wordSupport _), ← filter_mem_eq_inter, card_filter]
    simp_rw [mem_wordSupport]
  have hsum_w₂ : (Fintype.card K - 1) * hammingNorm w₂ =
      ∑ i : ι, (Fintype.card K - 1) * (if w₂ i ≠ 0 then 1 else 0) := by
    rw [← card_wordSupport, ← univ_inter (wordSupport _), ← filter_mem_eq_inter, card_filter,
      mul_sum]
    simp_rw [mem_wordSupport]
  rw [hsum_w₁, hsum_w₂, ← sum_add_distrib,
    sum_eq_sum_iff_of_ge univ fun i _ ↦ (coord_sum_units_add_ne_zero (w₁ i) (w₂ i)).1]
  simp_rw [mem_univ, true_implies, (coord_sum_units_add_ne_zero (w₁ _) (w₂ _)).2]
  rw [coversWord_iff, Finset.subset_iff]
  simp only [mem_wordSupport]

/-- Exact `ℕ`-subtraction form of the covering-weight identity: `w₂` covers `w₁` if and only if
`∑_{c ∈ Kˣ} wt(w₂ + c • w₁) = (q - 1) * wt(w₂) - wt(w₁)`. -/
theorem coversWord_iff_sum_units_hammingNorm_eq_sub {ι K : Type*} [Fintype ι] [Field K]
    [Fintype K] [DecidableEq K] (w₁ w₂ : ι → K) :
    CoversWord w₂ w₁ ↔
      ∑ c : Kˣ, hammingNorm (w₂ + (c : K) • w₁) =
        (Fintype.card K - 1) * hammingNorm w₂ - hammingNorm w₁ := by
  rw [coversWord_iff_sum_units_hammingNorm_add_eq]
  constructor
  · intro h
    omega
  · intro h
    by_cases hle : hammingNorm w₁ ≤ (Fintype.card K - 1) * hammingNorm w₂
    · omega
    · push Not at hle
      have hsub0 : (Fintype.card K - 1) * hammingNorm w₂ - hammingNorm w₁ = 0 :=
        Nat.sub_eq_zero_of_le hle.le
      rw [hsub0] at h
      have h1 : hammingNorm (w₂ + (1 : Kˣ) • w₁) = 0 :=
        Finset.sum_eq_zero_iff.mp h (1 : Kˣ) (mem_univ _)
      have hw : w₂ + w₁ = 0 := by
        simpa [one_smul] using hammingNorm_eq_zero.mp h1
      have hw_eq : w₂ = -w₁ := eq_neg_of_add_eq_zero_left hw
      have hnorm : hammingNorm w₂ = hammingNorm w₁ := by
        rw [hw_eq, hammingNorm_neg]
      have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
      have h1le : 1 * hammingNorm w₁ ≤ (Fintype.card K - 1) * hammingNorm w₂ := by
        rw [hnorm]
        exact Nat.mul_le_mul_right _ (by omega)
      omega

/-- Integer-cast subtraction form of the covering-weight identity. -/
theorem coversWord_iff_sum_units_hammingNorm_eq_sub_int {ι K : Type*} [Fintype ι] [Field K]
    [Fintype K] [DecidableEq K] (w₁ w₂ : ι → K) :
    CoversWord w₂ w₁ ↔
      (∑ c : Kˣ, (hammingNorm (w₂ + (c : K) • w₁) : ℤ)) =
        ((Fintype.card K : ℤ) - 1) * (hammingNorm w₂ : ℤ) - (hammingNorm w₁ : ℤ) := by
  rw [coversWord_iff_sum_units_hammingNorm_add_eq]
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  rw [← hinj.eq_iff]
  push_cast
  rw [Nat.cast_sub hq, Nat.cast_one, eq_sub_iff_add_eq]

open PaperLib.InformationTheory.Cryptography (StrictlyCoversWord strictlyCoversWord_iff
  isMinimalCodeword_iff) in
open PaperLib.InformationTheory.Cryptography.LinearCode
  (isMinimalCode_one_iff_forall_isMinimalCodeword) in
/-- Covering characterization of $1$-minimal linear codes: a linear code `C : LinearCode K ι` is
$1$-minimal if and only if whenever nonzero codewords `w, y ∈ C` satisfy `CoversWord w y`, `y` is
a unit scalar multiple of `w`. -/
theorem LinearCode.isMinimalCode_one_iff_forall_coversWord {ι K : Type*} [Fintype ι] [Field K]
    [DecidableEq K] (C : LinearCode K ι) :
    C.IsMinimalCode 1 ↔
      ∀ w ∈ C, w ≠ 0 → ∀ y ∈ C, y ≠ 0 → CoversWord w y → ∃ a : Kˣ, y = (a : K) • w := by
  rw [isMinimalCode_one_iff_forall_isMinimalCodeword]
  constructor
  · intro hall w hw hw0 y hy hy0 hcov
    have hnot : ¬ StrictlyCoversWord w y := (hall w hw hw0).not_strictlyCoversWord hy hy0
    have hsupp_eq : wordSupport y = wordSupport w :=
      le_antisymm hcov fun i hi ↦ by
        by_contra hni
        exact hnot (strictlyCoversWord_iff.mpr
          (ssubset_iff_subset_not_subset.mpr ⟨hcov, fun hsub ↦ hni (hsub hi)⟩))
    have hne_empty : wordSupport y ≠ ∅ := by
      intro hemp
      apply hy0
      rw [← hammingNorm_eq_zero, ← card_wordSupport, hemp, card_empty]
    obtain ⟨i₀, hi₀⟩ := ne_empty_iff_nonempty.mp hne_empty
    have hyi₀ : y i₀ ≠ 0 := mem_wordSupport.mp hi₀
    have hwi₀ : w i₀ ≠ 0 := mem_wordSupport.mp (hsupp_eq ▸ hi₀)
    let a : Kˣ := Units.mk0 (y i₀ * (w i₀)⁻¹) (mul_ne_zero hyi₀ (inv_ne_zero hwi₀))
    refine ⟨a, ?_⟩
    by_contra hne
    have hz0 : y - (a : K) • w ≠ 0 := sub_ne_zero.mpr hne
    have hstrict : StrictlyCoversWord w (y - (a : K) • w) := by
      rw [strictlyCoversWord_iff, ssubset_iff_subset_not_subset]
      refine ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
      · have hjne : y j - (a : K) * w j ≠ 0 := by simpa [smul_eq_mul] using mem_wordSupport.mp hj
        by_contra hnw
        have hwj : w j = 0 := not_not.mp (mt mem_wordSupport.mpr hnw)
        have hyj : y j = 0 := not_not.mp (mt mem_wordSupport.mpr (hsupp_eq.symm ▸ hnw))
        simp [hwj, hyj] at hjne
      · have hi₀_z := mem_wordSupport.mp (hsub (hsupp_eq ▸ hi₀))
        simp [a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_right₀ hwi₀] at hi₀_z
    exact (hall w hw hw0).not_strictlyCoversWord (C.sub_mem hy (C.smul_mem _ hw)) hz0 hstrict
  · intro hall w hw hw0
    refine isMinimalCodeword_iff.mpr ⟨hw, hw0, fun y hy hy0 hstrict ↦ ?_⟩
    rw [strictlyCoversWord_iff] at hstrict
    obtain ⟨a, rfl⟩ := hall w hw hw0 y hy hy0 hstrict.1
    have hsupp : wordSupport ((a : K) • w) = wordSupport w := by
      ext i
      simp [mem_wordSupport, a.isUnit.ne_zero]
    exact hstrict.ne hsupp

end CoveringAndMinimality

/-! ### 2. Generic Linear Evaluation Code $\mathscr{C}_f$ -/

section GenericEvalCode

/-- The linear evaluation map $(\alpha, w) \mapsto (x \mapsto \alpha f(x) + w \cdot x)$ from
$F \times F^n$ to functions on $F^n \setminus \{0\}$. -/
def genericEvalMap (F : Type*) [CommRing F] (n : ℕ) (f : (Fin n → F) → F) :
    (F × (Fin n → F)) →ₗ[F] ({x : Fin n → F // x ≠ 0} → F) where
  toFun p x := p.1 * f x.val + p.2 ⬝ᵥ x.val
  map_add' p q := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, add_dotProduct]
    ring
  map_smul' c p := by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_dotProduct, RingHom.id_apply,
      Pi.smul_apply]
    ring

/-- Definitional expansion of `genericEvalMap`. -/
theorem genericEvalMap_def (F : Type*) [CommRing F] (n : ℕ) (f : (Fin n → F) → F) :
    genericEvalMap F n f =
      { toFun := fun p x ↦ p.1 * f x.val + p.2 ⬝ᵥ x.val
        map_add' := fun p q ↦ by
          ext x
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, add_dotProduct]
          ring
        map_smul' := fun c p ↦ by
          ext x
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_dotProduct,
            RingHom.id_apply, Pi.smul_apply]
          ring } := rfl

/-- Evaluation formula for `genericEvalMap`. -/
@[simp, grind =]
theorem genericEvalMap_apply {F : Type*} [CommRing F] {n : ℕ} {f : (Fin n → F) → F}
    (p : F × (Fin n → F)) (x : {x : Fin n → F // x ≠ 0}) :
    genericEvalMap F n f p x = p.1 * f x.val + p.2 ⬝ᵥ x.val := rfl

/-- The generic linear evaluation code $\mathscr{C}_f$ over a field $F$, defined as the range of
`genericEvalMap F n f` in $F^{F^n \setminus \{0\}}$. -/
def genericEvalCode (F : Type*) [Field F] (n : ℕ) (f : (Fin n → F) → F) :
    LinearCode F {x : Fin n → F // x ≠ 0} :=
  LinearMap.range (genericEvalMap F n f)

/-- Definitional expansion of `genericEvalCode`. -/
theorem genericEvalCode_def (F : Type*) [Field F] (n : ℕ) (f : (Fin n → F) → F) :
    genericEvalCode F n f = LinearMap.range (genericEvalMap F n f) := rfl

/-- Membership characterization for `genericEvalCode`. -/
@[simp, grind =]
theorem mem_genericEvalCode_iff {F : Type*} [Field F] {n : ℕ} {f : (Fin n → F) → F}
    {c : {x : Fin n → F // x ≠ 0} → F} :
    c ∈ genericEvalCode F n f ↔ ∃ (α : F) (w : Fin n → F), genericEvalMap F n f (α, w) = c := by
  rw [genericEvalCode_def, LinearMap.mem_range]
  exact ⟨fun ⟨⟨α, w⟩, h⟩ ↦ ⟨α, w, h⟩, fun ⟨α, w, h⟩ ↦ ⟨(α, w), h⟩⟩

noncomputable instance instFintypeGenericEvalCode (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n : ℕ) (f : (Fin n → F) → F) :
    Fintype (genericEvalCode F n f) :=
  let _ : DecidablePred (· ∈ genericEvalCode F n f) := Classical.decPred _
  Subtype.fintype _

/-- Length of `genericEvalCode F n f`: there are $\lvert F\rvert^n - 1$ nonzero vectors in $F^n$. -/
theorem card_nonzeroFinVec (F : Type*) [Zero F] [Fintype F] [DecidableEq F]
    (n : ℕ) :
    Fintype.card {x : Fin n → F // x ≠ 0} = Fintype.card F ^ n - 1 := by
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun x : Fin n → F ↦ x ≠ 0) =
      (Finset.univ : Finset (Fin n → F)).erase 0 := by
    ext x
    simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

/-- Any function $f : F^n \to F$ with $f(0) = 0$ that is not of the form $x \mapsto w \cdot x$
requires $1 \le n$. -/
theorem one_le_of_not_linear {F : Type*} [CommRing F] {n : ℕ} {f : (Fin n → F) → F}
    (hf0 : f 0 = 0) (hf_nlin : ∀ w : Fin n → F, f ≠ fun x ↦ w ⬝ᵥ x) : 1 ≤ n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  apply hf_nlin 0
  ext x
  rw [Subsingleton.elim x 0, hf0]
  simp

/-- Injectivity of `genericEvalMap F n f` when $f(0) = 0$ and $f$ is not linear. -/
theorem genericEvalMap_injective_of_not_linear {F : Type*} [Field F] {n : ℕ}
    {f : (Fin n → F) → F} (hf0 : f 0 = 0)
    (hf_nlin : ∀ w : Fin n → F, f ≠ fun x ↦ w ⬝ᵥ x) :
    Function.Injective (genericEvalMap F n f) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨α, w⟩ hp
  rw [LinearMap.mem_ker] at hp
  have hall : ∀ x : Fin n → F, α * f x + w ⬝ᵥ x = 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp [hf0]
    · exact congrFun hp ⟨x, hx⟩
  by_cases hα : α = 0
  · subst hα
    ext1
    · rfl
    · ext i
      have hi := hall (Pi.single i 1)
      simpa [single_dotProduct] using hi
  · exfalso
    apply hf_nlin (-α⁻¹ • w)
    ext x
    have hx := hall x
    have hmul : α⁻¹ * (α * f x + w ⬝ᵥ x) = 0 := by rw [hx, mul_zero]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα, one_mul] at hmul
    rw [neg_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    exact eq_neg_of_add_eq_zero_left hmul

/-- Linear encoding isomorphism $F \times F^n \simeq_F \mathscr{C}_f$ when $f(0) = 0$ and $f$ is
not linear. -/
noncomputable def genericEvalEncodingEquiv (F : Type*) [Field F] (n : ℕ)
    (f : (Fin n → F) → F) (hf0 : f 0 = 0)
    (hf_nlin : ∀ w : Fin n → F, f ≠ fun x ↦ w ⬝ᵥ x) :
    (F × (Fin n → F)) ≃ₗ[F] genericEvalCode F n f :=
  LinearEquiv.ofInjective (genericEvalMap F n f)
    (genericEvalMap_injective_of_not_linear hf0 hf_nlin)

/-- Coercion of `genericEvalEncodingEquiv` agrees with `genericEvalMap`. -/
@[simp]
theorem coe_genericEvalEncodingEquiv_apply {F : Type*} [Field F] {n : ℕ}
    {f : (Fin n → F) → F} (hf0 : f 0 = 0)
    (hf_nlin : ∀ w : Fin n → F, f ≠ fun x ↦ w ⬝ᵥ x) (p : F × (Fin n → F)) :
    ((genericEvalEncodingEquiv F n f hf0 hf_nlin p : {x : Fin n → F // x ≠ 0} → F)) =
      genericEvalMap F n f p := rfl

/-- Dimension formula $\dim_F(\mathscr{C}_f) = n + 1$ when $f(0) = 0$ and $f$ is not linear. -/
theorem finrank_genericEvalCode_of_not_linear {F : Type*} [Field F] {n : ℕ}
    {f : (Fin n → F) → F} (hf0 : f 0 = 0)
    (hf_nlin : ∀ w : Fin n → F, f ≠ fun x ↦ w ⬝ᵥ x) :
    Module.finrank F (genericEvalCode F n f) = n + 1 := by
  rw [← (genericEvalEncodingEquiv F n f hf0 hf_nlin).finrank_eq, Module.finrank_prod,
    Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

end GenericEvalCode

/-! ### 3. Ternary Walsh Transform and Primitive Cube Roots -/

section TernaryWalsh

private lemma zmod_three_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have h : a.val < 3 := ZMod.val_lt a
  have ha : (a.val : ZMod 3) = a := ZMod.natCast_zmod_val a
  interval_cases hval : a.val
  · exact Or.inl (by simpa [hval] using ha.symm)
  · exact Or.inr (Or.inl (by simpa [hval] using ha.symm))
  · exact Or.inr (Or.inr (by simpa [hval] using ha.symm))

/-- The ternary Walsh transform $\hat{f}(w) = \sum_{x \in \mathbb{F}_3^n} \zeta^{f(x) - w \cdot x}$
of a function $f : \mathbb{F}_3^n \to \mathbb{F}_3$ with respect to $\zeta \in \mathbb{C}$. -/
def ternaryWalsh (ζ : ℂ) {n : ℕ} (f : (Fin n → ZMod 3) → ZMod 3) (w : Fin n → ZMod 3) : ℂ :=
  ∑ x : Fin n → ZMod 3, ζ ^ (f x - w ⬝ᵥ x).val

/-- Definitional expansion of `ternaryWalsh`. -/
theorem ternaryWalsh_def (ζ : ℂ) {n : ℕ} (f : (Fin n → ZMod 3) → ZMod 3)
    (w : Fin n → ZMod 3) :
    ternaryWalsh ζ f w = ∑ x : Fin n → ZMod 3, ζ ^ (f x - w ⬝ᵥ x).val := rfl

/-- The value `ZMod.stdAddChar (N := 3) 1` of the standard additive character on `ZMod 3` is a
primitive cube root of unity in `ℂ`. -/
theorem isPrimitiveRoot_stdAddChar_one_three :
    IsPrimitiveRoot (ZMod.stdAddChar (N := 3) 1) 3 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by omega) ?_ fun l hl0 hl3 ↦ ?_
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
    change ZMod.stdAddChar ((3 : ℕ) • (1 : ZMod 3)) = 1
    rw [nsmul_eq_mul, mul_one]
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
    rw [h3, AddChar.map_zero_eq_one]
  · interval_cases l
    · rw [pow_one]
      intro h1
      have h0 : (1 : ZMod 3) = 0 :=
        ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
      exact absurd h0 (by decide)
    · intro h1
      have h2 : (ZMod.stdAddChar (N := 3) 1) ^ 2 = ZMod.stdAddChar (2 : ZMod 3) := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
        rfl
      rw [h2] at h1
      have h0 : (2 : ZMod 3) = 0 :=
        ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
      exact absurd h0 (by decide)

/-- Expressing `ZMod.stdAddChar a` for `a : ZMod 3` as the `a.val`-th power of
`ZMod.stdAddChar (N := 3) 1`. -/
theorem stdAddChar_three_eq_pow (a : ZMod 3) :
    (ZMod.stdAddChar (N := 3) 1) ^ a.val = ZMod.stdAddChar a := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- Every primitive cube root of unity $\zeta \in \mathbb{C}$ satisfies
$1 + \zeta + \zeta^2 = 0$. -/
theorem one_add_add_sq_eq_zero {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    1 + ζ + ζ ^ 2 = 0 := by
  have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by omega))
  have hmul : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
    calc
      (ζ - 1) * (1 + ζ + ζ ^ 2) = ζ ^ 3 - 1 := by ring
      _ = 1 - 1 := by rw [hζ.pow_eq_one]
      _ = 0 := sub_self 1
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Every primitive cube root of unity $\zeta \in \mathbb{C}$ has real part $-1/2$. -/
theorem re_eq_neg_half {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ζ.re = -1 / 2 := by
  have hnorm : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hζ.norm'_eq_one (by omega), one_pow]
  have hcyc := one_add_add_sq_eq_zero hζ
  have hnorm' : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using hnorm
  have hre : 1 + ζ.re + (ζ.re ^ 2 - ζ.im ^ 2) = 0 := by
    have := congrArg Complex.re hcyc
    simpa [sq, Complex.mul_re] using this
  have him : ζ.im * (1 + 2 * ζ.re) = 0 := by
    have := congrArg Complex.im hcyc
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, zero_add, sq,
      Complex.mul_im] at this
    linarith
  rcases mul_eq_zero.mp him with hy0 | hlin
  · rw [hy0] at hnorm' hre
    exfalso
    nlinarith
  · linarith

/-- The square of every primitive cube root of unity $\zeta \in \mathbb{C}$ has real part
$-1/2$. -/
theorem re_sq_eq_neg_half {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    (ζ ^ 2).re = -1 / 2 := by
  have hsq : ζ ^ 2 = -1 - ζ := by
    linear_combination one_add_add_sq_eq_zero hζ
  rw [hsq]
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, re_eq_neg_half hζ]
  ring

/-- Indicator identity $1 + 2\,\mathrm{Re}(\zeta^{a.\mathrm{val}}) = \mathbf{1}_{a = 0} \cdot 3$
for $a \in \mathbb{F}_3$. -/
theorem one_add_two_mul_re_pow_val {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (a : ZMod 3) :
    1 + 2 * (ζ ^ a.val).re = if a = 0 then 3 else 0 := by
  rcases zmod_three_cases a with rfl | rfl | rfl
  · simp
    ring
  · rw [ZMod.val_one, pow_one, re_eq_neg_half hζ]
    norm_num
  · have h2 : (2 : ZMod 3).val = 2 := rfl
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    simp only [h2, h20, ↓reduceIte, re_sq_eq_neg_half hζ]
    norm_num

/-- Character orthogonality $\sum_{x \in \mathbb{F}_3^n} \zeta^{(w \cdot x).\mathrm{val}} = 3^n$
if $w = 0$ and $0$ otherwise. -/
theorem sum_pow_val_dotProduct {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {n : ℕ}
    (w : Fin n → ZMod 3) :
    ∑ x : Fin n → ZMod 3, ζ ^ (w ⬝ᵥ x).val = if w = 0 then (3 ^ n : ℂ) else 0 := by
  let ψ : AddChar (ZMod 3) ℂ := AddChar.zmodChar 3 hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root 3 hζ
  have horth := AddChar.sum_apply_dotProduct (ι := Fin n) hψ w
  simpa [ψ, AddChar.zmodChar_apply, ZMod.card] using horth

private lemma re_pow_val_neg {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (a : ZMod 3) :
    (ζ ^ (-a).val).re = (ζ ^ a.val).re := by
  rcases zmod_three_cases a with rfl | rfl | rfl
  · simp
  · have hm1 : (-(1 : ZMod 3)).val = 2 := rfl
    rw [hm1, ZMod.val_one, pow_one, re_sq_eq_neg_half hζ, re_eq_neg_half hζ]
  · have hm2 : (-(2 : ZMod 3)).val = 1 := rfl
    have h2 : (2 : ZMod 3).val = 2 := rfl
    rw [hm2, h2, pow_one, re_eq_neg_half hζ, re_sq_eq_neg_half hζ]

private lemma three_mul_hammingNorm_genericEvalMap_eq {n : ℕ}
    {f : (Fin n → ZMod 3) → ZMod 3} (hf0 : f 0 = 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (α : ZMod 3) (w : Fin n → ZMod 3) :
    3 * (hammingNorm (genericEvalMap (ZMod 3) n f (α, w)) : ℝ) =
      2 * ((3 ^ n : ℝ) - (∑ x : Fin n → ZMod 3, ζ ^ (α * f x + w ⬝ᵥ x).val).re) := by
  classical
  have hwt : hammingNorm (genericEvalMap (ZMod 3) n f (α, w)) =
      ∑ x : Fin n → ZMod 3, if α * f x + w ⬝ᵥ x ≠ 0 then 1 else 0 := by
    rw [← card_wordSupport, ← univ_inter (wordSupport _), ← filter_mem_eq_inter, card_filter]
    simp_rw [mem_wordSupport, genericEvalMap_apply]
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 3))]
    have h0 : (if α * f 0 + w ⬝ᵥ (0 : Fin n → ZMod 3) ≠ 0 then 1 else 0) = 0 := by
      simp [hf0]
    rw [h0, zero_add]
    refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y _ ↦ ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcoord : ∀ a : ZMod 3,
      (3 : ℝ) * (if a ≠ 0 then (1 : ℝ) else 0) = 2 - 2 * (ζ ^ a.val).re := by
    intro a
    have hid := one_add_two_mul_re_pow_val hζ a
    by_cases ha : a = 0 <;> simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte,
      not_false_eq_true] at hid ⊢ <;> linarith
  have hcast : 3 * (hammingNorm (genericEvalMap (ZMod 3) n f (α, w)) : ℝ) =
      ∑ x : Fin n → ZMod 3, (2 - 2 * (ζ ^ (α * f x + w ⬝ᵥ x).val).re) := by
    rw [hwt]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simpa using hcoord (α * f x + w ⬝ᵥ x)
  rw [hcast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, Complex.re_sum]
  push_cast
  ring

/-- Constant weight $3^n - 3^{n-1}$ of codewords with $\alpha = 0$ and $w \neq 0$
(for $1 \le n$). -/
theorem hammingNorm_genericEvalMap_zero_left {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ZMod 3) → ZMod 3) {w : Fin n → ZMod 3} (hw : w ≠ 0) :
    hammingNorm (genericEvalMap (ZMod 3) n f (0, w)) = 3 ^ n - 3 ^ (n - 1) := by
  let g : (Fin n → ZMod 3) → ZMod 3 := fun _ ↦ 0
  have hg0 : g 0 = 0 := rfl
  have heq : genericEvalMap (ZMod 3) n f (0, w) = genericEvalMap (ZMod 3) n g (0, w) := by
    ext x
    simp [g]
  rw [heq]
  have hreal :=
    three_mul_hammingNorm_genericEvalMap_eq hg0 isPrimitiveRoot_stdAddChar_one_three 0 w
  simp only [zero_mul, zero_add, sum_pow_val_dotProduct isPrimitiveRoot_stdAddChar_one_three w,
    hw, ↓reduceIte, Complex.zero_re, sub_zero] at hreal
  have hpow : 3 ^ n = 3 * 3 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  have hreal' : (hammingNorm (genericEvalMap (ZMod 3) n g (0, w)) : ℝ) =
      ((3 ^ n - 3 ^ (n - 1) : ℕ) : ℝ) := by
    have hle : 3 ^ (n - 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.cast_sub hle]
    have hpowR : (3 ^ n : ℝ) = 3 * (3 ^ (n - 1) : ℝ) := by exact_mod_cast hpow
    push_cast at hpowR ⊢
    linarith
  exact Nat.cast_injective hreal'

/-- Exact weight formula $3\,\mathrm{wt}(c(-1, w)) = 2(3^n - \mathrm{Re}(\hat{f}(w)))$. -/
theorem three_mul_hammingNorm_genericEvalMap_neg_one {n : ℕ}
    {f : (Fin n → ZMod 3) → ZMod 3} (hf0 : f 0 = 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3) :
    3 * (hammingNorm (genericEvalMap (ZMod 3) n f (-1, w)) : ℝ) =
      2 * ((3 ^ n : ℝ) - (ternaryWalsh ζ f w).re) := by
  rw [three_mul_hammingNorm_genericEvalMap_eq hf0 hζ (-1) w, ternaryWalsh_def, Complex.re_sum,
    Complex.re_sum]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hneg : (-1 : ZMod 3) * f x + w ⬝ᵥ x = -(f x - w ⬝ᵥ x) := by ring
  rw [hneg, re_pow_val_neg hζ]

/-- Exact weight formula $3\,\mathrm{wt}(c(1, w)) = 2(3^n - \mathrm{Re}(\hat{f}(-w)))$. -/
theorem three_mul_hammingNorm_genericEvalMap_one {n : ℕ}
    {f : (Fin n → ZMod 3) → ZMod 3} (hf0 : f 0 = 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3) :
    3 * (hammingNorm (genericEvalMap (ZMod 3) n f (1, w)) : ℝ) =
      2 * ((3 ^ n : ℝ) - (ternaryWalsh ζ f (-w)).re) := by
  rw [three_mul_hammingNorm_genericEvalMap_eq hf0 hζ 1 w, ternaryWalsh_def]
  congr 3
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsub : (1 : ZMod 3) * f x + w ⬝ᵥ x = f x - (-w) ⬝ᵥ x := by
    rw [one_mul, neg_dotProduct, sub_neg_eq_add]
  rw [hsub]

/-- Real-valued weight formula $\mathrm{wt}(c(-1, w)) = 2(3^{n-1} - \mathrm{Re}(\hat{f}(w))/3)$
for $1 \le n$. -/
theorem hammingNorm_genericEvalMap_neg_one_of_pos {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 3) → ZMod 3} (hf0 : f 0 = 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3) :
    (hammingNorm (genericEvalMap (ZMod 3) n f (-1, w)) : ℝ) =
      2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f w).re / 3) := by
  have h := three_mul_hammingNorm_genericEvalMap_neg_one hf0 hζ w
  have hpow : (3 ^ n : ℝ) = 3 * (3 ^ (n - 1) : ℝ) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  linarith

/-- Real-valued weight formula $\mathrm{wt}(c(1, w)) = 2(3^{n-1} - \mathrm{Re}(\hat{f}(-w))/3)$
for $1 \le n$. -/
theorem hammingNorm_genericEvalMap_one_of_pos {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 3) → ZMod 3} (hf0 : f 0 = 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3) :
    (hammingNorm (genericEvalMap (ZMod 3) n f (1, w)) : ℝ) =
      2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f (-w)).re / 3) := by
  have h := three_mul_hammingNorm_genericEvalMap_one hf0 hζ w
  have hpow : (3 ^ n : ℝ) = 3 * (3 ^ (n - 1) : ℝ) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  linarith

end TernaryWalsh

/-! ### 4. Heng--Ding--Zhou Weight Distribution and Minimality Criterion -/

section WeightDistributionAndMinimality

/-- Real-valued weight formula for `genericEvalMap (ZMod 3) n f p` in terms of the ternary Walsh
transform with respect to $\zeta$. -/
noncomputable def genericEvalWeight (ζ : ℂ) {n : ℕ} (f : (Fin n → ZMod 3) → ZMod 3)
    (p : ZMod 3 × (Fin n → ZMod 3)) : ℝ :=
  if p.1 = 0 then
    if p.2 = 0 then 0 else ((3 ^ n - 3 ^ (n - 1) : ℕ) : ℝ)
  else if p.1 = -1 then
    2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f p.2).re / 3)
  else
    2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f (-p.2)).re / 3)

/-- Definitional expansion of `genericEvalWeight`. -/
theorem genericEvalWeight_def (ζ : ℂ) {n : ℕ} (f : (Fin n → ZMod 3) → ZMod 3)
    (p : ZMod 3 × (Fin n → ZMod 3)) :
    genericEvalWeight ζ f p =
      if p.1 = 0 then
        if p.2 = 0 then 0 else ((3 ^ n - 3 ^ (n - 1) : ℕ) : ℝ)
      else if p.1 = -1 then
        2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f p.2).re / 3)
      else
        2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f (-p.2)).re / 3) := rfl

private lemma zmod_three_zero_neg_one_one (α : ZMod 3) : α = 0 ∨ α = -1 ∨ α = 1 := by
  rcases zmod_three_cases α with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by decide))

/-- Agreement of `hammingNorm (genericEvalMap (ZMod 3) n f p)` with `genericEvalWeight ζ f p` when
$f(0) = 0$ and $f$ is not linear. -/
theorem hammingNorm_genericEvalMap_eq_genericEvalWeight {n : ℕ}
    {f : (Fin n → ZMod 3) → ZMod 3} (hf0 : f 0 = 0)
    (hf_nlin : ∀ w : Fin n → ZMod 3, f ≠ fun x ↦ w ⬝ᵥ x)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (p : ZMod 3 × (Fin n → ZMod 3)) :
    (hammingNorm (genericEvalMap (ZMod 3) n f p) : ℝ) = genericEvalWeight ζ f p := by
  classical
  have hn : 1 ≤ n := one_le_of_not_linear hf0 hf_nlin
  rcases p with ⟨α, w⟩
  rw [genericEvalWeight_def]
  rcases zmod_three_zero_neg_one_one α with rfl | rfl | rfl
  · by_cases hw : w = 0
    · subst hw
      have h0 : genericEvalMap (ZMod 3) n f (0, 0) = 0 := map_zero _
      simp [h0]
    · simp only [↓reduceIte, hw]
      exact congrArg Nat.cast (hammingNorm_genericEvalMap_zero_left hn f hw)
  · have hne : (-1 : ZMod 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    exact hammingNorm_genericEvalMap_neg_one_of_pos hn hf0 hζ w
  · have hne0 : (1 : ZMod 3) ≠ 0 := by decide
    have hnem1 : (1 : ZMod 3) ≠ -1 := by decide
    simp only [hne0, hnem1, ↓reduceIte]
    exact hammingNorm_genericEvalMap_one_of_pos hn hf0 hζ w

/-- Exact weight multiset of `genericEvalCode (ZMod 3) n f` over $\mathbb{R}$, decomposed into
`w = 0`, `w ≠ 0` ($\alpha = 0$), $\alpha = -1$, and $\alpha = 1$. -/
theorem weightMultiset_genericEvalCode {n : ℕ} {f : (Fin n → ZMod 3) → ZMod 3}
    (hf0 : f 0 = 0) (hf_nlin : ∀ w : Fin n → ZMod 3, f ≠ fun x ↦ w ⬝ᵥ x)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ((Finset.univ : Finset (genericEvalCode (ZMod 3) n f)).val.map fun c ↦
        (hammingNorm c.val : ℝ)) =
      ({0} : Multiset ℝ) +
        Multiset.replicate (3 ^ n - 1) ((3 ^ n - 3 ^ (n - 1) : ℕ) : ℝ) +
        ((Finset.univ : Finset (Fin n → ZMod 3)).val.map fun w ↦
          2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f w).re / 3)) +
        ((Finset.univ : Finset (Fin n → ZMod 3)).val.map fun w ↦
          2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f (-w)).re / 3)) := by
  classical
  have hn : 1 ≤ n := one_le_of_not_linear hf0 hf_nlin
  let e := genericEvalEncodingEquiv (ZMod 3) n f hf0 hf_nlin
  have huniv : (Finset.univ : Finset (genericEvalCode (ZMod 3) n f)).val =
      (Finset.univ : Finset (ZMod 3 × (Fin n → ZMod 3))).val.map e := by
    have hmap : (Finset.univ : Finset (ZMod 3 × (Fin n → ZMod 3))).map e.toEquiv.toEmbedding =
        Finset.univ := Finset.map_univ_equiv e.toEquiv
    rw [← hmap, Finset.map_val]
    rfl
  rw [huniv, Multiset.map_map]
  have hcoord : ∀ p : ZMod 3 × (Fin n → ZMod 3),
      (hammingNorm ((e p).val) : ℝ) = (hammingNorm (genericEvalMap (ZMod 3) n f p) : ℝ) :=
    fun _ ↦ rfl
  simp_rw [Function.comp_def, hcoord]
  have hprod : (Finset.univ : Finset (ZMod 3 × (Fin n → ZMod 3))).val =
      (Finset.univ : Finset (ZMod 3)).val ×ˢ (Finset.univ : Finset (Fin n → ZMod 3)).val := by
    rw [← Finset.univ_product_univ, Finset.product_val]
  have hz3 : (Finset.univ : Finset (ZMod 3)) = {0, -1, 1} := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact zmod_three_zero_neg_one_one α
  have hm0 : (0 : ZMod 3) ∉ ({-1, 1} : Finset (ZMod 3)) := by decide
  have hmm1 : (-1 : ZMod 3) ∉ ({1} : Finset (ZMod 3)) := by decide
  rw [hprod, hz3, Finset.insert_val_of_notMem hm0, Finset.insert_val_of_notMem hmm1,
    Finset.singleton_val, show ({1} : Multiset (ZMod 3)) = 1 ::ₘ 0 from rfl,
    Multiset.cons_product, Multiset.cons_product, Multiset.cons_product, Multiset.zero_product,
    add_zero, Multiset.map_add, Multiset.map_add, Multiset.map_map, Multiset.map_map,
    Multiset.map_map]
  have hα0 : ((Finset.univ : Finset (Fin n → ZMod 3)).val.map
      ((fun p ↦ (hammingNorm (genericEvalMap (ZMod 3) n f p) : ℝ)) ∘ Prod.mk 0)) =
      ({0} : Multiset ℝ) + Multiset.replicate (3 ^ n - 1) ((3 ^ n - 3 ^ (n - 1) : ℕ) : ℝ) := by
    have herase : (Finset.univ : Finset (Fin n → ZMod 3)) =
        insert 0 ((Finset.univ : Finset (Fin n → ZMod 3)).erase 0) :=
      (Finset.insert_erase (Finset.mem_univ 0)).symm
    have hnot : (0 : Fin n → ZMod 3) ∉ (Finset.univ : Finset (Fin n → ZMod 3)).erase 0 :=
      Finset.notMem_erase 0 _
    rw [herase, Finset.insert_val_of_notMem hnot, Multiset.map_cons]
    have h0 : (hammingNorm (genericEvalMap (ZMod 3) n f (0, 0)) : ℝ) = 0 := by
      have hm : genericEvalMap (ZMod 3) n f (0, 0) = 0 := map_zero _
      simp [hm]
    have hrest : (((Finset.univ : Finset (Fin n → ZMod 3)).erase 0).val.map
        ((fun p ↦ (hammingNorm (genericEvalMap (ZMod 3) n f p) : ℝ)) ∘ Prod.mk 0)) =
        Multiset.replicate (3 ^ n - 1) ((3 ^ n - 3 ^ (n - 1) : ℕ) : ℝ) := by
      have hconst : ∀ w ∈ ((Finset.univ : Finset (Fin n → ZMod 3)).erase 0).val,
          ((fun p ↦ (hammingNorm (genericEvalMap (ZMod 3) n f p) : ℝ)) ∘ Prod.mk 0) w =
            ((3 ^ n - 3 ^ (n - 1) : ℕ) : ℝ) := fun w hw ↦
        congrArg Nat.cast (hammingNorm_genericEvalMap_zero_left hn f (Finset.mem_erase.mp hw).1)
      rw [Multiset.map_congr rfl hconst, Multiset.map_const', Finset.card_val,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
    change (hammingNorm (genericEvalMap (ZMod 3) n f (0, 0)) : ℝ) ::ₘ _ = _
    rw [h0, hrest]
    rfl
  have hαm1 : ((Finset.univ : Finset (Fin n → ZMod 3)).val.map
      ((fun p ↦ (hammingNorm (genericEvalMap (ZMod 3) n f p) : ℝ)) ∘ Prod.mk (-1))) =
      ((Finset.univ : Finset (Fin n → ZMod 3)).val.map fun w ↦
        2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f w).re / 3)) :=
    Multiset.map_congr rfl fun w _ ↦ hammingNorm_genericEvalMap_neg_one_of_pos hn hf0 hζ w
  have hα1 : ((Finset.univ : Finset (Fin n → ZMod 3)).val.map
      ((fun p ↦ (hammingNorm (genericEvalMap (ZMod 3) n f p) : ℝ)) ∘ Prod.mk 1)) =
      ((Finset.univ : Finset (Fin n → ZMod 3)).val.map fun w ↦
        2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f (-w)).re / 3)) :=
    Multiset.map_congr rfl fun w _ ↦ hammingNorm_genericEvalMap_one_of_pos hn hf0 hζ w
  rw [hα0, hαm1, hα1, ← add_assoc]

/-- Exact weight distribution of `genericEvalCode (ZMod 3) n f` as a sum over the filtered parameter
space `ZMod 3 × (Fin n → ZMod 3)`. -/
theorem weightDistribution_genericEvalCode {n : ℕ} {f : (Fin n → ZMod 3) → ZMod 3}
    (hf0 : f 0 = 0) (hf_nlin : ∀ w : Fin n → ZMod 3, f ≠ fun x ↦ w ⬝ᵥ x)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (k : ℕ) :
    Set.weightDistribution
        (genericEvalCode (ZMod 3) n f : Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) k =
      ∑ _p ∈ (Finset.univ : Finset (ZMod 3 × (Fin n → ZMod 3))).filter
        (fun p ↦ genericEvalWeight ζ f p = (k : ℝ)), 1 := by
  let e := genericEvalEncodingEquiv (ZMod 3) n f hf0 hf_nlin
  simp only [Set.weightDistribution_def, SetLike.mem_coe]
  have heq : {c : {x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3 //
      c ∈ genericEvalCode (ZMod 3) n f ∧ hammingNorm c = k} ≃
      {p : ZMod 3 × (Fin n → ZMod 3) // genericEvalWeight ζ f p = (k : ℝ)} :=
    { toFun := fun c ↦ ⟨e.symm ⟨c.val, c.property.1⟩, by
        rw [← hammingNorm_genericEvalMap_eq_genericEvalWeight hf0 hf_nlin hζ,
          ← coe_genericEvalEncodingEquiv_apply hf0 hf_nlin, e.apply_symm_apply]
        exact congrArg Nat.cast c.property.2⟩
      invFun := fun p ↦ ⟨(e p.val).val, (e p.val).property, by
        apply Nat.cast_injective (R := ℝ)
        rw [coe_genericEvalEncodingEquiv_apply]
        exact (hammingNorm_genericEvalMap_eq_genericEvalWeight hf0 hf_nlin hζ p.val).trans
            p.property⟩
      left_inv := fun c ↦ Subtype.ext (by simp [e])
      right_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.val) }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_const,
    smul_eq_mul, mul_one]

/-- Closed-form split formula for `Set.weightDistribution` of `genericEvalCode (ZMod 3) n f`
in terms of the ternary Walsh transform. -/
theorem weightDistribution_genericEvalCode_eq_add {n : ℕ} {f : (Fin n → ZMod 3) → ZMod 3}
    (hf0 : f 0 = 0) (hf_nlin : ∀ w : Fin n → ZMod 3, f ≠ fun x ↦ w ⬝ᵥ x)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (k : ℕ) :
    Set.weightDistribution
        (genericEvalCode (ZMod 3) n f : Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) k =
      (if k = 0 then 1 else 0) +
      (if k = 3 ^ n - 3 ^ (n - 1) then 3 ^ n - 1 else 0) +
      2 * ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦
        2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f w).re / 3) = (k : ℝ)).card := by
  classical
  rw [weightDistribution_genericEvalCode hf0 hf_nlin hζ k, Finset.sum_const, smul_eq_mul, mul_one]
  let P : ZMod 3 × (Fin n → ZMod 3) → Prop := fun p ↦ genericEvalWeight ζ f p = (k : ℝ)
  have hpart : ((Finset.univ : Finset (ZMod 3 × (Fin n → ZMod 3))).filter P).card =
      ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦ P (0, w)).card +
      ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦ P (-1, w)).card +
      ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦ P (1, w)).card := by
    simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    have hz3 : (Finset.univ : Finset (ZMod 3)) = {0, -1, 1} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact zmod_three_zero_neg_one_one α
    rw [hz3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      add_assoc]
  have ht0 : ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦ P (0, w)).card =
      (if k = 0 then 1 else 0) + (if k = 3 ^ n - 3 ^ (n - 1) then 3 ^ n - 1 else 0) := by
    rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 3))]
    have h0 : (if P (0, 0) then 1 else 0) = if k = 0 then 1 else 0 := by
      have hp0 : P (0, 0) ↔ k = 0 := by
        simp only [P, genericEvalWeight_def, ↓reduceIte]
        exact ⟨fun h ↦ Nat.cast_injective (h.symm.trans Nat.cast_zero.symm),
          fun h ↦ by simp [h]⟩
      by_cases hk : k = 0 <;> simp [hp0, hk]
    have hrest : (∑ w ∈ (Finset.univ : Finset (Fin n → ZMod 3)).erase 0,
        if P (0, w) then 1 else 0) = if k = 3 ^ n - 3 ^ (n - 1) then 3 ^ n - 1 else 0 := by
      have hconst : ∀ w ∈ (Finset.univ : Finset (Fin n → ZMod 3)).erase 0,
          (if P (0, w) then 1 else 0) = if k = 3 ^ n - 3 ^ (n - 1) then 1 else 0 := by
        intro w hw
        have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
        have hpw : P (0, w) ↔ k = 3 ^ n - 3 ^ (n - 1) := by
          simp only [P, genericEvalWeight_def, ↓reduceIte, hw0]
          exact ⟨fun h ↦ Nat.cast_injective h.symm, fun h ↦ by simp [h]⟩
        by_cases hk : k = 3 ^ n - 3 ^ (n - 1) <;> simp [hpw, hk]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card, nsmul_eq_mul]
      by_cases hk : k = 3 ^ n - 3 ^ (n - 1) <;> simp [hk]
    rw [h0, hrest]
  have htm1 : ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦ P (-1, w)).card =
      ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦
        2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f w).re / 3) = (k : ℝ)).card := by
    refine congrArg Finset.card (Finset.filter_congr fun w _ ↦ ?_)
    have hne : (-1 : ZMod 3) ≠ 0 := by decide
    simp [P, genericEvalWeight_def, hne]
  have ht1 : ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦ P (1, w)).card =
      ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦
        2 * ((3 ^ (n - 1) : ℝ) - (ternaryWalsh ζ f w).re / 3) = (k : ℝ)).card := by
    have hne0 : (1 : ZMod 3) ≠ 0 := by decide
    have hnem1 : (1 : ZMod 3) ≠ -1 := by decide
    refine Finset.card_bij (fun w _ ↦ -w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ neg_injective h)
      (fun w hw ↦ ⟨-w, ?_, neg_neg w⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, genericEvalWeight_def,
        hne0, hnem1, ↓reduceIte] at hw ⊢
      exact hw
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, genericEvalWeight_def,
        hne0, hnem1, ↓reduceIte, neg_neg] at hw ⊢
      exact hw
  rw [hpart, ht0, htm1, ht1]
  omega

private lemma sum_units_zmod_three {M : Type*} [AddCommMonoid M] (g : (ZMod 3)ˣ → M) :
    ∑ u : (ZMod 3)ˣ, g u = g 1 + g (-1) := by
  have huniv : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases zmod_three_zero_neg_one_one (u : ZMod 3) with h0 | hm1 | h1
    · exact absurd h0 u.isUnit.ne_zero
    · exact Or.inr (Units.ext hm1)
    · exact Or.inl (Units.ext h1)
  have hne : (1 : (ZMod 3)ˣ) ≠ -1 := fun h ↦ absurd (congrArg Units.val h) (by decide)
  rw [huniv, Finset.sum_pair hne]

private lemma coversWord_zmod_three_iff_real {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 3) :
    CoversWord c₂ c₁ ↔
      3 * (hammingNorm (c₂ + c₁) : ℝ) + 3 * (hammingNorm (c₂ - c₁) : ℝ) +
        3 * (hammingNorm c₁ : ℝ) = 2 * (3 * (hammingNorm c₂ : ℝ)) := by
  rw [coversWord_iff_sum_units_hammingNorm_add_eq, sum_units_zmod_three, ZMod.card]
  simp only [Units.val_one, one_smul, Units.val_neg, neg_smul, ← sub_eq_add_neg,
    Nat.reduceSubDiff]
  have hinj : Function.Injective (Nat.cast : ℕ → ℝ) := Nat.cast_injective
  rw [← hinj.eq_iff]
  push_cast
  constructor <;> intro h <;> linarith

private lemma three_mul_hammingNorm_zero_left {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ZMod 3) → ZMod 3) {w : Fin n → ZMod 3} (hw : w ≠ 0) :
    3 * (hammingNorm (genericEvalMap (ZMod 3) n f (0, w)) : ℝ) = 2 * (3 ^ n : ℝ) := by
  rw [hammingNorm_genericEvalMap_zero_left hn f hw]
  have hle : 3 ^ (n - 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : 3 ^ n = 3 * 3 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  rw [Nat.cast_sub hle]
  have hpowR : (3 ^ n : ℝ) = 3 * (3 ^ (n - 1) : ℝ) := by exact_mod_cast hpow
  push_cast at hpowR ⊢
  linarith

private lemma coversWord_genericEvalMap_zero_one_iff {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 3) → ZMod 3} (hf0 : f 0 = 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {w₁ : Fin n → ZMod 3} (hw₁ : w₁ ≠ 0)
    (w₂ : Fin n → ZMod 3) :
    CoversWord (genericEvalMap (ZMod 3) n f (1, w₂))
      (genericEvalMap (ZMod 3) n f (0, w₁)) ↔
      (ternaryWalsh ζ f (-w₂ - w₁)).re + (ternaryWalsh ζ f (-w₂ + w₁)).re -
        2 * (ternaryWalsh ζ f (-w₂)).re = (3 ^ n : ℝ) := by
  rw [coversWord_zmod_three_iff_real]
  have hadd : genericEvalMap (ZMod 3) n f (1, w₂) + genericEvalMap (ZMod 3) n f (0, w₁) =
      genericEvalMap (ZMod 3) n f (1, w₂ + w₁) := by
    rw [← map_add]; exact congrArg _ (Prod.ext (add_zero 1) rfl)
  have hsub : genericEvalMap (ZMod 3) n f (1, w₂) - genericEvalMap (ZMod 3) n f (0, w₁) =
      genericEvalMap (ZMod 3) n f (1, w₂ - w₁) := by
    rw [← map_sub]; exact congrArg _ (Prod.ext (sub_zero 1) rfl)
  rw [hadd, hsub, three_mul_hammingNorm_genericEvalMap_one hf0 hζ (w₂ + w₁),
    three_mul_hammingNorm_genericEvalMap_one hf0 hζ (w₂ - w₁),
    three_mul_hammingNorm_zero_left hn f hw₁,
    three_mul_hammingNorm_genericEvalMap_one hf0 hζ w₂,
    show -(w₂ + w₁) = -w₂ - w₁ by abel, show -(w₂ - w₁) = -w₂ + w₁ by abel]
  constructor <;> intro h <;> linarith

private lemma coversWord_genericEvalMap_one_zero_iff {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 3) → ZMod 3} (hf0 : f 0 = 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w₁ : Fin n → ZMod 3)
    {w₂ : Fin n → ZMod 3} (hw₂ : w₂ ≠ 0) :
    CoversWord (genericEvalMap (ZMod 3) n f (0, w₂))
      (genericEvalMap (ZMod 3) n f (1, w₁)) ↔
      (ternaryWalsh ζ f (-w₂ - w₁)).re + (ternaryWalsh ζ f (w₂ - w₁)).re +
        (ternaryWalsh ζ f (-w₁)).re = (3 ^ n : ℝ) := by
  rw [coversWord_zmod_three_iff_real]
  have hadd : genericEvalMap (ZMod 3) n f (0, w₂) + genericEvalMap (ZMod 3) n f (1, w₁) =
      genericEvalMap (ZMod 3) n f (1, w₂ + w₁) := by
    rw [← map_add]; exact congrArg _ (Prod.ext (zero_add 1) rfl)
  have hsub : genericEvalMap (ZMod 3) n f (0, w₂) - genericEvalMap (ZMod 3) n f (1, w₁) =
      genericEvalMap (ZMod 3) n f (-1, w₂ - w₁) := by
    rw [← map_sub]; exact congrArg _ (Prod.ext (zero_sub 1) rfl)
  rw [hadd, hsub, three_mul_hammingNorm_genericEvalMap_one hf0 hζ (w₂ + w₁),
    three_mul_hammingNorm_genericEvalMap_neg_one hf0 hζ (w₂ - w₁),
    three_mul_hammingNorm_genericEvalMap_one hf0 hζ w₁,
    three_mul_hammingNorm_zero_left hn f hw₂, show -(w₂ + w₁) = -w₂ - w₁ by abel]
  constructor <;> intro h <;> linarith

private lemma coversWord_genericEvalMap_one_one_iff {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 3) → ZMod 3} (hf0 : f 0 = 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {w₁ w₂ : Fin n → ZMod 3} (hne : w₁ ≠ w₂) :
    CoversWord (genericEvalMap (ZMod 3) n f (1, w₂))
      (genericEvalMap (ZMod 3) n f (1, w₁)) ↔
      (ternaryWalsh ζ f (w₁ + w₂)).re + (ternaryWalsh ζ f (-w₁)).re -
        2 * (ternaryWalsh ζ f (-w₂)).re = (3 ^ n : ℝ) := by
  rw [coversWord_zmod_three_iff_real]
  have hadd : genericEvalMap (ZMod 3) n f (1, w₂) + genericEvalMap (ZMod 3) n f (1, w₁) =
      genericEvalMap (ZMod 3) n f (-1, w₁ + w₂) := by
    rw [← map_add]
    exact congrArg _ (Prod.ext (show (1 : ZMod 3) + 1 = -1 by decide) (add_comm w₂ w₁))
  have hsub : genericEvalMap (ZMod 3) n f (1, w₂) - genericEvalMap (ZMod 3) n f (1, w₁) =
      genericEvalMap (ZMod 3) n f (0, w₂ - w₁) := by
    rw [← map_sub]; exact congrArg _ (Prod.ext (sub_self 1) rfl)
  rw [hadd, hsub, three_mul_hammingNorm_genericEvalMap_neg_one hf0 hζ (w₁ + w₂),
    three_mul_hammingNorm_zero_left hn f (sub_ne_zero.mpr hne.symm),
    three_mul_hammingNorm_genericEvalMap_one hf0 hζ w₁,
    three_mul_hammingNorm_genericEvalMap_one hf0 hζ w₂]
  constructor <;> intro h <;> linarith

private lemma not_coversWord_genericEvalMap_zero_zero {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ZMod 3) → ZMod 3) {w₁ w₂ : Fin n → ZMod 3}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hnot : ∀ a : (ZMod 3)ˣ, w₁ ≠ (a : ZMod 3) • w₂) :
    ¬ CoversWord (genericEvalMap (ZMod 3) n f (0, w₂))
      (genericEvalMap (ZMod 3) n f (0, w₁)) := by
  rw [coversWord_zmod_three_iff_real]
  have hadd : genericEvalMap (ZMod 3) n f (0, w₂) + genericEvalMap (ZMod 3) n f (0, w₁) =
      genericEvalMap (ZMod 3) n f (0, w₂ + w₁) := by
    rw [← map_add]; exact congrArg _ (Prod.ext (add_zero 0) rfl)
  have hsub : genericEvalMap (ZMod 3) n f (0, w₂) - genericEvalMap (ZMod 3) n f (0, w₁) =
      genericEvalMap (ZMod 3) n f (0, w₂ - w₁) := by
    rw [← map_sub]; exact congrArg _ (Prod.ext (sub_zero 0) rfl)
  have hw_add : w₂ + w₁ ≠ 0 := fun h0 ↦ hnot (-1 : (ZMod 3)ˣ) (by
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact eq_neg_of_add_eq_zero_right h0)
  have hw_sub : w₂ - w₁ ≠ 0 := fun h0 ↦ hnot (1 : (ZMod 3)ˣ) (by
    simp only [Units.val_one, one_smul]; exact (sub_eq_zero.mp h0).symm)
  rw [hadd, hsub, three_mul_hammingNorm_zero_left hn f hw_add,
    three_mul_hammingNorm_zero_left hn f hw_sub,
    three_mul_hammingNorm_zero_left hn f hw₁,
    three_mul_hammingNorm_zero_left hn f hw₂]
  have hpos : (0 : ℝ) < (3 ^ n : ℝ) := by positivity
  linarith

private lemma coversWord_units_smul_iff {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
    (u₁ u₂ : Kˣ) (c₁ c₂ : ι → K) :
    CoversWord ((u₂ : K) • c₂) ((u₁ : K) • c₁) ↔ CoversWord c₂ c₁ := by
  have hsupp : ∀ (u : Kˣ) (c : ι → K), wordSupport ((u : K) • c) = wordSupport c := by
    intro u c; ext i; simp [mem_wordSupport, u.isUnit.ne_zero]
  rw [coversWord_iff, coversWord_iff, hsupp, hsupp]

private lemma two_smul_zmod_three {n : ℕ} (w : Fin n → ZMod 3) : (2 : ZMod 3) • w = -w := by
  ext i; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  have h : (2 : ZMod 3) = -1 := by decide
  rw [h, neg_one_mul]

private lemma three_smul_zmod_three {n : ℕ} (w : Fin n → ZMod 3) : (3 : ZMod 3) • w = 0 := by
  ext i; change (3 : ZMod 3) * w i = 0; have h3 : (3 : ZMod 3) = 0 := rfl; rw [h3, zero_mul]

private lemma zmod_three_sum_triple {n : ℕ} {w₁ w₂ w₃ : Fin n → ZMod 3}
    (h23 : w₂ ≠ w₃) (hsum : w₁ + w₂ + w₃ = 0) :
    (w₂ - w₃ ≠ 0 ∧ -(-w₃) - (w₂ - w₃) = w₁ ∧ -(-w₃) + (w₂ - w₃) = w₂ ∧ -(-w₃) = w₃) ∧
    (w₂ - w₃ ≠ 0 ∧ -(w₂ - w₃) - (-w₃) = w₁ ∧ (w₂ - w₃) - (-w₃) = w₂ ∧ -(-w₃) = w₃) := by
  have hw23 : w₂ - w₃ ≠ 0 := sub_ne_zero.mpr h23
  have h1 : w₁ = -w₂ - w₃ := by
    calc w₁ = (w₁ + w₂ + w₃) - w₂ - w₃ := by abel
      _ = -w₂ - w₃ := by rw [hsum]; abel
  have h_id1 : -(-w₃) - (w₂ - w₃) = w₁ := by
    calc -(-w₃) - (w₂ - w₃) = -w₂ + (2 : ZMod 3) • w₃ := by rw [two_smul]; abel
      _ = w₁ := by rw [two_smul_zmod_three, h1]; abel
  have h_id4 : -(w₂ - w₃) - (-w₃) = w₁ := by
    calc -(w₂ - w₃) - (-w₃) = -(-w₃) - (w₂ - w₃) := by abel
      _ = w₁ := h_id1
  exact ⟨⟨hw23, h_id1, by abel, neg_neg w₃⟩, ⟨hw23, h_id4, by abel, neg_neg w₃⟩⟩

/-- **Heng--Ding--Zhou ternary Walsh-sum criterion for $1$-minimality**: assuming $f(0) = 0$ and
$f$ is not linear, $\mathscr{C}_f$ over $\mathbb{F}_3$ is $1$-minimal if and only if for all
pairwise distinct $w_1, w_2, w_3 \in \mathbb{F}_3^n$ with $w_1 + w_2 + w_3 = 0$, neither
$\mathrm{Re}(\hat{f}(w_1)) + \mathrm{Re}(\hat{f}(w_2)) + \mathrm{Re}(\hat{f}(w_3))$ nor
$\mathrm{Re}(\hat{f}(w_1)) + \mathrm{Re}(\hat{f}(w_2)) - 2\,\mathrm{Re}(\hat{f}(w_3))$ equals
$3^n$. -/
theorem isMinimalCode_one_genericEvalCode_iff {n : ℕ} {f : (Fin n → ZMod 3) → ZMod 3}
    (hf0 : f 0 = 0) (hf_nlin : ∀ w : Fin n → ZMod 3, f ≠ fun x ↦ w ⬝ᵥ x)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    (genericEvalCode (ZMod 3) n f).IsMinimalCode 1 ↔
      ∀ w₁ w₂ w₃ : Fin n → ZMod 3,
        w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ → w₁ + w₂ + w₃ = 0 →
          (ternaryWalsh ζ f w₁).re + (ternaryWalsh ζ f w₂).re + (ternaryWalsh ζ f w₃).re ≠
            (3 ^ n : ℝ) ∧
          (ternaryWalsh ζ f w₁).re + (ternaryWalsh ζ f w₂).re -
            2 * (ternaryWalsh ζ f w₃).re ≠ (3 ^ n : ℝ) := by
  have hn : 1 ≤ n := one_le_of_not_linear hf0 hf_nlin
  have hinj := genericEvalMap_injective_of_not_linear hf0 hf_nlin
  rw [LinearCode.isMinimalCode_one_iff_forall_coversWord]
  constructor
  · intro hmin w₁ w₂ w₃ _ _ h23 hsum
    obtain ⟨⟨hw23, h_a1, h_a2, h_a3⟩, ⟨_, h_b1, h_b2, h_b3⟩⟩ := zmod_three_sum_triple h23 hsum
    have hmem1 : genericEvalMap (ZMod 3) n f (1, -w₃) ∈ genericEvalCode (ZMod 3) n f :=
      LinearMap.mem_range_self _ _
    have hmem0 : genericEvalMap (ZMod 3) n f (0, w₂ - w₃) ∈ genericEvalCode (ZMod 3) n f :=
      LinearMap.mem_range_self _ _
    have hne1 : genericEvalMap (ZMod 3) n f (1, -w₃) ≠ 0 := by
      intro h0
      have hp : ((1 : ZMod 3), -w₃) = (0, 0) := hinj (h0.trans (map_zero _).symm)
      have h10 : (1 : ZMod 3) = 0 := congrArg (fun p : ZMod 3 × (Fin n → ZMod 3) ↦ p.1) hp
      exact absurd h10 (by decide)
    have hne0 : genericEvalMap (ZMod 3) n f (0, w₂ - w₃) ≠ 0 := by
      intro h0
      have hp : ((0 : ZMod 3), w₂ - w₃) = (0, 0) := hinj (h0.trans (map_zero _).symm)
      exact hw23 (congrArg (fun p : ZMod 3 × (Fin n → ZMod 3) ↦ p.2) hp)
    refine ⟨fun heq1 ↦ ?_, fun heq2 ↦ ?_⟩
    · have hcov := (coversWord_genericEvalMap_one_zero_iff hn hf0 hζ (-w₃) hw23).mpr
        (by rwa [h_b1, h_b2, h_b3])
      obtain ⟨a, ha⟩ := hmin _ hmem0 hne0 _ hmem1 hne1 hcov
      have hmap : genericEvalMap (ZMod 3) n f (1, -w₃) =
          genericEvalMap (ZMod 3) n f (0, (a : ZMod 3) • (w₂ - w₃)) := by
        rw [ha, ← map_smul]; exact congrArg _ (Prod.ext (by simp) rfl)
      have hp := hinj hmap
      have h10 : (1 : ZMod 3) = 0 := congrArg (fun p : ZMod 3 × (Fin n → ZMod 3) ↦ p.1) hp
      exact absurd h10 (by decide)
    · have hcov := (coversWord_genericEvalMap_zero_one_iff hn hf0 hζ hw23 (-w₃)).mpr
        (by rwa [h_a1, h_a2, h_a3])
      obtain ⟨a, ha⟩ := hmin _ hmem1 hne1 _ hmem0 hne0 hcov
      have hmap : genericEvalMap (ZMod 3) n f (0, w₂ - w₃) =
          genericEvalMap (ZMod 3) n f ((a : ZMod 3), (a : ZMod 3) • (-w₃)) := by
        rw [ha, ← map_smul]; exact congrArg _ (Prod.ext (by simp) rfl)
      have hp := hinj hmap
      have ha0 : (0 : ZMod 3) = (a : ZMod 3) :=
        congrArg (fun p : ZMod 3 × (Fin n → ZMod 3) ↦ p.1) hp
      exact a.isUnit.ne_zero ha0.symm
  · intro hwalsh c₂ hc₂ hc₂_ne c₁ hc₁ hc₁_ne hcov
    rcases mem_genericEvalCode_iff.mp hc₁ with ⟨α₁, u₁, rfl⟩
    rcases mem_genericEvalCode_iff.mp hc₂ with ⟨α₂, u₂, rfl⟩
    by_contra hnot_prop
    push Not at hnot_prop
    have hnorm : ∀ (α : ZMod 3) (u : Fin n → ZMod 3),
        genericEvalMap (ZMod 3) n f (α, u) ≠ 0 →
        ∃ (s : (ZMod 3)ˣ) (β : ZMod 3) (w : Fin n → ZMod 3),
          (β = 0 ∧ w ≠ 0 ∨ β = 1) ∧
          (s : ZMod 3) • genericEvalMap (ZMod 3) n f (α, u) =
            genericEvalMap (ZMod 3) n f (β, w) := by
      intro α u hne
      by_cases hα : α = 0
      · subst hα
        exact ⟨1, 0, u, Or.inl ⟨rfl, fun hu0 ↦ hne (by subst hu0; exact map_zero _)⟩, by simp⟩
      · let s : (ZMod 3)ˣ := (Units.mk0 α hα)⁻¹
        refine ⟨s, 1, (s : ZMod 3) • u, Or.inr rfl, ?_⟩
        rw [← map_smul]; exact congrArg _ (Prod.ext (inv_mul_cancel₀ hα) rfl)
    obtain ⟨s₁, β₁, w₁, hβ₁, hs₁⟩ := hnorm α₁ u₁ hc₁_ne
    obtain ⟨s₂, β₂, w₂, hβ₂, hs₂⟩ := hnorm α₂ u₂ hc₂_ne
    have hcov' : CoversWord (genericEvalMap (ZMod 3) n f (β₂, w₂))
        (genericEvalMap (ZMod 3) n f (β₁, w₁)) := by
      rw [← hs₁, ← hs₂]; exact (coversWord_units_smul_iff s₁ s₂ _ _).mpr hcov
    have hnot_prop' : ∀ a : (ZMod 3)ˣ,
        genericEvalMap (ZMod 3) n f (β₁, w₁) ≠
          (a : ZMod 3) • genericEvalMap (ZMod 3) n f (β₂, w₂) := by
      intro a heq
      apply hnot_prop (s₁⁻¹ * a * s₂)
      have h1 : (s₁ : ZMod 3) • genericEvalMap (ZMod 3) n f (α₁, u₁) =
          (a : ZMod 3) • ((s₂ : ZMod 3) • genericEvalMap (ZMod 3) n f (α₂, u₂)) := by
        rwa [hs₁, hs₂]
      have h2 := congrArg (fun x ↦ ((s₁⁻¹ : (ZMod 3)ˣ) : ZMod 3) • x) h1
      dsimp at h2
      rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h2
      rw [h2, ← mul_smul, ← mul_smul, ← Units.val_mul, ← Units.val_mul, mul_assoc]
    rcases hβ₁ with ⟨rfl, hw₁⟩ | rfl <;> rcases hβ₂ with ⟨rfl, hw₂⟩ | rfl
    · refine not_coversWord_genericEvalMap_zero_zero hn f hw₁ hw₂ (fun a heq ↦ ?_) hcov'
      apply hnot_prop' a
      rw [← map_smul]; exact congrArg _ (Prod.ext (by simp) heq)
    · have heq := (coversWord_genericEvalMap_zero_one_iff hn hf0 hζ hw₁ w₂).mp hcov'
      have h12 : -w₂ - w₁ ≠ -w₂ + w₁ := by
        intro h
        have hsub : (2 : ZMod 3) • w₁ = 0 := by
          calc (2 : ZMod 3) • w₁ = (-w₂ + w₁) - (-w₂ - w₁) := by rw [two_smul]; abel
            _ = 0 := by rw [h, sub_self]
        rw [two_smul_zmod_three, neg_eq_zero] at hsub; exact hw₁ hsub
      have h13 : -w₂ - w₁ ≠ -w₂ := fun h ↦ hw₁ (neg_eq_zero.mp (by linear_combination h))
      have h23 : -w₂ + w₁ ≠ -w₂ := fun h ↦ hw₁ (by linear_combination h)
      have hsum : (-w₂ - w₁) + (-w₂ + w₁) + (-w₂) = 0 := by
        calc (-w₂ - w₁) + (-w₂ + w₁) + (-w₂) = -((3 : ZMod 3) • w₂) := by
              rw [show (3 : ZMod 3) • w₂ = w₂ + w₂ + w₂ by
                rw [show (3 : ZMod 3) = 2 + 1 from rfl, add_smul, two_smul, one_smul]]; abel
          _ = 0 := by rw [three_smul_zmod_three, neg_zero]
      exact (hwalsh (-w₂ - w₁) (-w₂ + w₁) (-w₂) h12 h13 h23 hsum).2 heq
    · have heq := (coversWord_genericEvalMap_one_zero_iff hn hf0 hζ w₁ hw₂).mp hcov'
      have h12 : -w₂ - w₁ ≠ w₂ - w₁ := by
        intro h
        have hsub : (2 : ZMod 3) • w₂ = 0 := by
          calc (2 : ZMod 3) • w₂ = (w₂ - w₁) - (-w₂ - w₁) := by rw [two_smul]; abel
            _ = 0 := by rw [h, sub_self]
        rw [two_smul_zmod_three, neg_eq_zero] at hsub; exact hw₂ hsub
      have h13 : -w₂ - w₁ ≠ -w₁ := fun h ↦ hw₂ (neg_eq_zero.mp (by linear_combination h))
      have h23 : w₂ - w₁ ≠ -w₁ := fun h ↦ hw₂ (by linear_combination h)
      have hsum : (-w₂ - w₁) + (w₂ - w₁) + (-w₁) = 0 := by
        calc (-w₂ - w₁) + (w₂ - w₁) + (-w₁) = -((3 : ZMod 3) • w₁) := by
              rw [show (3 : ZMod 3) • w₁ = w₁ + w₁ + w₁ by
                rw [show (3 : ZMod 3) = 2 + 1 from rfl, add_smul, two_smul, one_smul]]; abel
          _ = 0 := by rw [three_smul_zmod_three, neg_zero]
      exact (hwalsh (-w₂ - w₁) (w₂ - w₁) (-w₁) h12 h13 h23 hsum).1 heq
    · have hw12 : w₁ ≠ w₂ := fun h ↦ hnot_prop' 1 (by simp [h])
      have heq := (coversWord_genericEvalMap_one_one_iff hn hf0 hζ hw12).mp hcov'
      have h12 : w₁ + w₂ ≠ -w₁ := by
        intro h; apply hw12
        calc w₁ = -((2 : ZMod 3) • w₁) := by rw [two_smul_zmod_three, neg_neg]
          _ = -(w₁ + w₁) := by rw [two_smul]
          _ = w₂ := by
            have h' : w₂ = -(w₁ + w₁) := by
              calc w₂ = (w₁ + w₂) - w₁ := by abel
                _ = -(w₁ + w₁) := by rw [h]; abel
            exact h'.symm
      have h13 : w₁ + w₂ ≠ -w₂ := by
        intro h; apply hw12
        calc w₁ = (w₁ + w₂) - w₂ := by abel
          _ = -((2 : ZMod 3) • w₂) := by rw [h, two_smul]; abel
          _ = w₂ := by rw [two_smul_zmod_three, neg_neg]
      have h23 : -w₁ ≠ -w₂ := fun h ↦ hw12 (neg_injective h)
      have hsum : (w₁ + w₂) + (-w₁) + (-w₂) = 0 := by abel
      exact (hwalsh (w₁ + w₂) (-w₁) (-w₂) h12 h13 h23 hsum).2 heq

/-! ### 5. Non-Vacuity and Sharpness Witnesses over $\mathbb{F}_3$ -/

/-- Quadratic coordinate function $x \mapsto x_0^2$ on $\mathbb{F}_3^2$. -/
def sqZeroTwo (x : Fin 2 → ZMod 3) : ZMod 3 := (x 0) ^ 2

/-- `sqZeroTwo` vanishes at the origin. -/
theorem sqZeroTwo_zero : sqZeroTwo 0 = 0 := by simp [sqZeroTwo]

/-- `sqZeroTwo` is not a linear functional on $\mathbb{F}_3^2$. -/
theorem sqZeroTwo_not_linear : ∀ w : Fin 2 → ZMod 3, sqZeroTwo ≠ fun x ↦ w ⬝ᵥ x := by
  intro w h
  have h1 := congrFun h ![1, 0]
  have h2 := congrFun h ![2, 0]
  simp only [sqZeroTwo, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h1 h2
  have hw0 : w 0 = 1 := h1.symm
  rw [hw0] at h2
  exact absurd h2 (by decide)

/-- The generic evaluation code of `sqZeroTwo` over $\mathbb{F}_3^2$ has dimension $3$. -/
theorem finrank_genericEvalCode_sqZeroTwo :
    Module.finrank (ZMod 3) (genericEvalCode (ZMod 3) 2 sqZeroTwo) = 3 :=
  finrank_genericEvalCode_of_not_linear sqZeroTwo_zero sqZeroTwo_not_linear

private lemma sum_zmod_three_univ {M : Type*} [AddCommMonoid M] (g : ZMod 3 → M) :
    ∑ t : ZMod 3, g t = g 0 + g 1 + g 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact zmod_three_cases x
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private lemma ternaryWalsh_sqZeroTwo_re {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (a : ZMod 3) :
    (ternaryWalsh ζ sqZeroTwo ![a, 0]).re =
      if a = 0 then 0 else (9 : ℝ) / 2 := by
  let e : (Fin 2 → ZMod 3) ≃ ZMod 3 × ZMod 3 :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hwalsh : ternaryWalsh ζ sqZeroTwo ![a, 0] =
      (∑ t₀ : ZMod 3, ζ ^ (t₀ ^ 2 - a * t₀).val) * 3 := by
    rw [ternaryWalsh_def, ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hterm : ∀ t₀ t₁ : ZMod 3,
        ζ ^ (sqZeroTwo (e.symm (t₀, t₁)) - ![a, 0] ⬝ᵥ e.symm (t₀, t₁)).val =
          ζ ^ (t₀ ^ 2 - a * t₀).val := by
      intro t₀ t₁
      congr 2
      change sqZeroTwo ![t₀, t₁] - ![a, 0] ⬝ᵥ ![t₀, t₁] = t₀ ^ 2 - a * t₀
      simp [sqZeroTwo, dotProduct, Fin.sum_univ_two]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    simp_rw [mul_comm (3 : ℂ), ← Finset.sum_mul]
  rw [hwalsh]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero,
    sum_zmod_three_univ]
  have h0 : ((0 : ZMod 3) ^ 2).val = 0 := rfl
  rcases zmod_three_cases a with rfl | rfl | rfl
  · simp only [zero_mul, sub_zero, ↓reduceIte]
    have h1 : ((1 : ZMod 3) ^ 2).val = 1 := rfl
    have h2 : ((2 : ZMod 3) ^ 2).val = 1 := rfl
    rw [h0, h1, h2, pow_zero, pow_one]
    simp only [Complex.add_re, Complex.one_re, re_eq_neg_half hζ]
    ring
  · have hne : (1 : ZMod 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, one_mul]
    have h1 : ((1 : ZMod 3) ^ 2 - 1).val = 0 := rfl
    have h2 : ((2 : ZMod 3) ^ 2 - 2).val = 2 := rfl
    rw [h0, h1, h2, pow_zero]
    simp only [Complex.add_re, Complex.one_re, re_sq_eq_neg_half hζ]
    ring
  · have hne : (2 : ZMod 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    have h1 : ((1 : ZMod 3) ^ 2 - 2 * 1).val = 2 := rfl
    have h2 : ((2 : ZMod 3) ^ 2 - 2 * 2).val = 0 := rfl
    rw [h0, h1, h2, pow_zero]
    simp only [Complex.add_re, Complex.one_re, re_sq_eq_neg_half hζ]
    ring

/-- Negative witness: `genericEvalCode (ZMod 3) 2 sqZeroTwo` is not $1$-minimal, since the
triple $w_1 = (1, 0)$, $w_2 = (2, 0)$, $w_3 = (0, 0)$ satisfies $w_1 + w_2 + w_3 = 0$ and
$\mathrm{Re}(\hat{f}(w_1)) + \mathrm{Re}(\hat{f}(w_2)) + \mathrm{Re}(\hat{f}(w_3)) = 9 = 3^2$. -/
theorem not_isMinimalCode_one_genericEvalCode_sqZeroTwo :
    ¬ (genericEvalCode (ZMod 3) 2 sqZeroTwo).IsMinimalCode 1 := by
  rw [isMinimalCode_one_genericEvalCode_iff sqZeroTwo_zero sqZeroTwo_not_linear
    isPrimitiveRoot_stdAddChar_one_three]
  intro h
  have h12 : (![1, 0] : Fin 2 → ZMod 3) ≠ ![2, 0] := by decide
  have h13 : (![1, 0] : Fin 2 → ZMod 3) ≠ ![0, 0] := by decide
  have h23 : (![2, 0] : Fin 2 → ZMod 3) ≠ ![0, 0] := by decide
  have hsum : (![1, 0] : Fin 2 → ZMod 3) + ![2, 0] + ![0, 0] = 0 := by decide
  have hcontra := (h ![1, 0] ![2, 0] ![0, 0] h12 h13 h23 hsum).1
  rw [ternaryWalsh_sqZeroTwo_re isPrimitiveRoot_stdAddChar_one_three 1,
    ternaryWalsh_sqZeroTwo_re isPrimitiveRoot_stdAddChar_one_three 2,
    ternaryWalsh_sqZeroTwo_re isPrimitiveRoot_stdAddChar_one_three 0] at hcontra
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  simp only [h10, h20, ↓reduceIte] at hcontra
  norm_num at hcontra

/-- Nondegenerate ternary quadratic form $x \mapsto x_0^2 + x_1^2 + x_2^2$ on $\mathbb{F}_3^3$. -/
def sumSqThree (x : Fin 3 → ZMod 3) : ZMod 3 :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

/-- `sumSqThree` vanishes at the origin. -/
theorem sumSqThree_zero : sumSqThree 0 = 0 := by simp [sumSqThree]

/-- `sumSqThree` is not a linear functional on $\mathbb{F}_3^3$. -/
theorem sumSqThree_not_linear : ∀ w : Fin 3 → ZMod 3, sumSqThree ≠ fun x ↦ w ⬝ᵥ x := by
  intro w h
  have h1 := congrFun h ![1, 0, 0]
  have h2 := congrFun h ![2, 0, 0]
  simp only [sumSqThree, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, mul_one,
    mul_zero, add_zero] at h1 h2
  have hw0 : w 0 = 1 := by
    calc w 0 = (1 : ZMod 3) ^ 2 + (0 : ZMod 3) ^ 2 + (0 : ZMod 3) ^ 2 := h1.symm
      _ = 1 := by decide
  rw [hw0] at h2
  exact absurd h2 (by decide)

/-- The generic evaluation code of `sumSqThree` over $\mathbb{F}_3^3$ has dimension $4$. -/
theorem finrank_genericEvalCode_sumSqThree :
    Module.finrank (ZMod 3) (genericEvalCode (ZMod 3) 3 sumSqThree) = 4 :=
  finrank_genericEvalCode_of_not_linear sumSqThree_zero sumSqThree_not_linear

private def oneDimQuadSum (ζ : ℂ) (a : ZMod 3) : ℂ :=
  ∑ t : ZMod 3, ζ ^ (t ^ 2 - a * t).val

private lemma oneDimQuadSum_eq {ζ : ℂ} (a : ZMod 3) :
    oneDimQuadSum ζ a = 1 + 2 * ζ ∨ oneDimQuadSum ζ a = 2 + ζ ^ 2 := by
  rw [oneDimQuadSum, sum_zmod_three_univ]
  rcases zmod_three_cases a with rfl | rfl | rfl
  · left; simp only [zero_mul, sub_zero]
    have h0 : ((0 : ZMod 3) ^ 2).val = 0 := rfl
    have h1 : ((1 : ZMod 3) ^ 2).val = 1 := rfl
    have h2 : ((2 : ZMod 3) ^ 2).val = 1 := rfl
    rw [h0, h1, h2, pow_zero, pow_one]; ring
  · right; simp only [one_mul]
    have h0 : ((0 : ZMod 3) ^ 2 - 0).val = 0 := rfl
    have h1 : ((1 : ZMod 3) ^ 2 - 1).val = 0 := rfl
    have h2 : ((2 : ZMod 3) ^ 2 - 2).val = 2 := rfl
    rw [h0, h1, h2, pow_zero]; ring
  · right
    have h0 : ((0 : ZMod 3) ^ 2 - 2 * 0).val = 0 := rfl
    have h1 : ((1 : ZMod 3) ^ 2 - 2 * 1).val = 2 := rfl
    have h2 : ((2 : ZMod 3) ^ 2 - 2 * 2).val = 0 := rfl
    rw [h0, h1, h2, pow_zero]; ring

private lemma abs_re_linear_zeta_le {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (c d : ℝ)
    (h : |c - d / 2| ≤ (9 : ℝ) / 2) :
    |((c : ℂ) + (d : ℂ) * ζ).re| ≤ (9 : ℝ) / 2 := by
  have hre : ((c : ℂ) + (d : ℂ) * ζ).re = c - d / 2 := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, re_eq_neg_half hζ]
    ring
  rwa [hre]

private lemma abs_re_ternaryWalsh_sumSqThree_le {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (w : Fin 3 → ZMod 3) :
    |(ternaryWalsh ζ sumSqThree w).re| ≤ (9 : ℝ) / 2 := by
  let ψ : AddChar (ZMod 3) ℂ := AddChar.zmodChar 3 hζ.pow_eq_one
  let e : (Fin 3 → ZMod 3) ≃ ZMod 3 × ZMod 3 × ZMod 3 :=
    { toFun := fun x ↦ (x 0, x 1, x 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hprod : ternaryWalsh ζ sumSqThree w =
      oneDimQuadSum ζ (w 0) * oneDimQuadSum ζ (w 1) * oneDimQuadSum ζ (w 2) := by
    rw [ternaryWalsh_def, ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hterm : ∀ t₀ t₁ t₂ : ZMod 3,
        ζ ^ (sumSqThree (e.symm (t₀, t₁, t₂)) - w ⬝ᵥ e.symm (t₀, t₁, t₂)).val =
          ζ ^ (t₀ ^ 2 - w 0 * t₀).val * ζ ^ (t₁ ^ 2 - w 1 * t₁).val *
            ζ ^ (t₂ ^ 2 - w 2 * t₂).val := by
      intro t₀ t₁ t₂
      have hψ_eq : ∀ u : ZMod 3, ζ ^ u.val = ψ u := fun u ↦
        (AddChar.zmodChar_apply hζ.pow_eq_one u).symm
      rw [hψ_eq, hψ_eq, hψ_eq, hψ_eq, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      change sumSqThree ![t₀, t₁, t₂] - w ⬝ᵥ ![t₀, t₁, t₂] =
        (t₀ ^ 2 - w 0 * t₀) + (t₁ ^ 2 - w 1 * t₁) + (t₂ ^ 2 - w 2 * t₂)
      simp only [sumSqThree, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons]
      ring
    simp_rw [hterm]
    rw [oneDimQuadSum, oneDimQuadSum, oneDimQuadSum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t₀ _
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t₁ _
    rw [← mul_assoc, Finset.mul_sum]
  rw [hprod]
  have hcyc : 1 + ζ + ζ ^ 2 = 0 := one_add_add_sq_eq_zero hζ
  have h_aaa : (1 + 2 * ζ) * (1 + 2 * ζ) * (1 + 2 * ζ) = (-3 : ℝ) + (-6 : ℝ) * ζ := by
    push_cast; linear_combination (8 * ζ + 4) * hcyc
  have h21 : 2 + ζ ^ 2 = 1 - ζ := by linear_combination hcyc
  have h_aab : (1 + 2 * ζ) * (1 + 2 * ζ) * (2 + ζ ^ 2) = (-3 : ℝ) + (3 : ℝ) * ζ := by
    rw [h21]; push_cast; linear_combination (-4 * ζ + 4) * hcyc
  have h_abb' : (1 + 2 * ζ) * (2 + ζ ^ 2) * (2 + ζ ^ 2) = (6 : ℝ) + (3 : ℝ) * ζ := by
    rw [h21]; push_cast; linear_combination (2 * ζ - 5) * hcyc
  have h_bbb' : (2 + ζ ^ 2) * (2 + ζ ^ 2) * (2 + ζ ^ 2) = (-3 : ℝ) + (-6 : ℝ) * ζ := by
    rw [h21]; push_cast; linear_combination (-ζ + 4) * hcyc
  rcases oneDimQuadSum_eq (ζ := ζ) (w 0) with h0 | h0 <;>
    rcases oneDimQuadSum_eq (ζ := ζ) (w 1) with h1 | h1 <;>
    rcases oneDimQuadSum_eq (ζ := ζ) (w 2) with h2 | h2 <;>
    rw [h0, h1, h2]
  · rw [h_aaa]; exact abs_re_linear_zeta_le hζ (-3) (-6) (by norm_num)
  · rw [h_aab]; exact abs_re_linear_zeta_le hζ (-3) 3 (by norm_num)
  · rw [show (1 + 2 * ζ) * (2 + ζ ^ 2) * (1 + 2 * ζ) =
        (1 + 2 * ζ) * (1 + 2 * ζ) * (2 + ζ ^ 2) by ring, h_aab]
    exact abs_re_linear_zeta_le hζ (-3) 3 (by norm_num)
  · rw [h_abb']; exact abs_re_linear_zeta_le hζ 6 3 (by norm_num)
  · rw [show (2 + ζ ^ 2) * (1 + 2 * ζ) * (1 + 2 * ζ) =
        (1 + 2 * ζ) * (1 + 2 * ζ) * (2 + ζ ^ 2) by ring, h_aab]
    exact abs_re_linear_zeta_le hζ (-3) 3 (by norm_num)
  · rw [show (2 + ζ ^ 2) * (1 + 2 * ζ) * (2 + ζ ^ 2) =
        (1 + 2 * ζ) * (2 + ζ ^ 2) * (2 + ζ ^ 2) by ring, h_abb']
    exact abs_re_linear_zeta_le hζ 6 3 (by norm_num)
  · rw [show (2 + ζ ^ 2) * (2 + ζ ^ 2) * (1 + 2 * ζ) =
        (1 + 2 * ζ) * (2 + ζ ^ 2) * (2 + ζ ^ 2) by ring, h_abb']
    exact abs_re_linear_zeta_le hζ 6 3 (by norm_num)
  · rw [h_bbb']; exact abs_re_linear_zeta_le hζ (-3) (-6) (by norm_num)

/-- Positive witness: `genericEvalCode (ZMod 3) 3 sumSqThree` is a $1$-minimal $[26, 4]_3$
linear code, since $\lvert\mathrm{Re}(\hat{f}(w))\rvert \le 9/2$ for all $w \in \mathbb{F}_3^3$. -/
theorem isMinimalCode_one_genericEvalCode_sumSqThree :
    (genericEvalCode (ZMod 3) 3 sumSqThree).IsMinimalCode 1 := by
  rw [isMinimalCode_one_genericEvalCode_iff sumSqThree_zero sumSqThree_not_linear
    isPrimitiveRoot_stdAddChar_one_three]
  intro w₁ w₂ w₃ _ _ _ _
  have b1 := abs_le.mp (abs_re_ternaryWalsh_sumSqThree_le isPrimitiveRoot_stdAddChar_one_three w₁)
  have b2 := abs_le.mp (abs_re_ternaryWalsh_sumSqThree_le isPrimitiveRoot_stdAddChar_one_three w₂)
  have b3 := abs_le.mp (abs_re_ternaryWalsh_sumSqThree_le isPrimitiveRoot_stdAddChar_one_three w₃)
  norm_num at b1 b2 b3 ⊢
  constructor <;> linarith

end WeightDistributionAndMinimality

end TauCeti
