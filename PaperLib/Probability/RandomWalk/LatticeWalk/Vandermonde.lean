/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.LatticeWalk.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Analysis.SpecificLimits.CentralBinomial

/-!
# Balanced-Sign Fiber Decomposition and Planar Vandermonde Identity

Building on the `d`-dimensional simple symmetric lattice walk `latticeWalk d` in
`PaperLib.Probability.RandomWalk.LatticeWalk.Basic`, we define the coordinate-multiplicity
profile `coordProfile` and its normalized weight `coordProfileProb`, prove the balanced-sign
coordinate-profile fiber decomposition of even-time return probabilities together with the
multinomial fiber-counting formula, and deduce the planar Vandermonde return identity and sharp
two-sided `1 / (4 * n)` and `1 / (n + 1)` bounds at `d = 2`.

## Main definitions

- `PaperLib.ProbabilityTheory.coordProfile`: coordinate-multiplicity profile `Fin d → ℕ` of a word
  `Fin n → Fin d`.
- `PaperLib.ProbabilityTheory.coordProfileProb`: normalized `d ^ (-n)` multinomial weight of a
  coordinate-multiplicity profile.

## Main results

- `PaperLib.ProbabilityTheory.sum_coordProfile`,
  `PaperLib.ProbabilityTheory.tsum_coordProfileProb`: profile coordinate-sum identity and
  normalization `∑' k, coordProfileProb d n k = 1`.
- `PaperLib.ProbabilityTheory.latticeWalk_pow_two_mul_real_self_eq`: balanced-sign fiber identity
  expressing `((latticeWalk d ^ (2 * n)) x).real {x}` as
  `(n.centralBinom / 4 ^ n) * ∑' k, coordProfileProb d n k ^ 2`.
- `PaperLib.ProbabilityTheory.latticeWalk_pow_two_mul_real_self_le_centralBinom`: dimension-uniform
  central-binomial upper bound on even-time return probabilities.
- `PaperLib.ProbabilityTheory.card_coordProfile_snoc`,
  `PaperLib.ProbabilityTheory.card_coordProfile_eq_multinomial`: recursive `Fin.snoc` and
  multinomial counting formulas for `coordProfile` fibers.
- `PaperLib.ProbabilityTheory.latticeWalk_two_pow_two_mul_real_self`,
  `PaperLib.ProbabilityTheory.latticeWalk_two_pow_two_mul_apply_self`: planar Vandermonde identity
  `((latticeWalk 2 ^ (2 * n)) x).real {x} = ((n.centralBinom : ℝ) / 4 ^ n) ^ 2` and its `ℝ≥0∞`
  form.
- `PaperLib.ProbabilityTheory.one_div_four_mul_le_latticeWalk_two_pow_two_mul_real_self`,
  `PaperLib.ProbabilityTheory.latticeWalk_two_pow_two_mul_real_self_le_one_div_add_one`: sharp
  two-sided `1 / (4 * n)` and `1 / (n + 1)` bounds for planar even-time return probabilities.

## Implementation notes

## References

- G. Pólya, *Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die Irrfahrt im
  Straßennetz*, Math. Ann. **84** (1921), 149–160, `DOI: 10.1007/bf01458701`.
- W. H. McCrea and F. J. W. Whipple, *XXII. Random Paths in Two and Three Dimensions*,
  Proc. Roy. Soc. Edinburgh **60** (1940), 281–298, `DOI: 10.1017/s0370164600020265`.
- E. W. Montroll and G. H. Weiss, *Random Walks on Lattices. II*, J. Math. Phys. **6** (1965),
  167–181, `DOI: 10.1063/1.1704269`.
- F. Spitzer, *Principles of Random Walk*, Springer, 1964, `DOI: 10.1007/978-1-4684-6257-9`.
- M. Mitzenmacher and E. Upfal, *Probability and Computing*, Cambridge University Press, 2005,
  `DOI: 10.1017/cbo9780511813603`.

## Tags

random walk, integer lattice, Vandermonde identity, multinomial distribution, central binomial
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Finset

namespace PaperLib.ProbabilityTheory

/-! ### Balanced-Sign Fiber Decomposition and Planar Vandermonde Identity
-/

section FiberVandermonde

/-- Coordinate-multiplicity profile of `f : Fin n → Fin d`, recording at `i : Fin d` the number of
indices `t : Fin n` with `f t = i`. -/
def coordProfile {d n : ℕ} (f : Fin n → Fin d) : Fin d → ℕ :=
  fun i ↦ #{t : Fin n | f t = i}

/-- Definitional expansion of `coordProfile`. -/
theorem coordProfile_def {d n : ℕ} (f : Fin n → Fin d) :
    coordProfile f = fun i ↦ #{t : Fin n | f t = i} := (rfl)

/-- Pointwise evaluation of `coordProfile f` at coordinate `i : Fin d`. -/
@[grind =]
theorem coordProfile_apply {d n : ℕ} (f : Fin n → Fin d) (i : Fin d) :
    coordProfile f i = #{t : Fin n | f t = i} := (rfl)

/-- The coordinate multiplicities of any `f : Fin n → Fin d` sum to `n`. -/
@[simp]
theorem sum_coordProfile {d n : ℕ} (f : Fin n → Fin d) :
    ∑ i : Fin d, coordProfile f i = n := by
  simp only [coordProfile_apply]
  have hb := Finset.card_biUnion (s := Finset.univ) (t := fun i : Fin d ↦ {t : Fin n | f t = i})
    (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun t h1 h2 ↦
      hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have huniv : Finset.univ.biUnion (fun i : Fin d ↦ {t : Fin n | f t = i}) = Finset.univ := by
    ext t; simp
  rw [← hb, huniv, Finset.card_univ, Fintype.card_fin]

private lemma coordProfile_comp_orderEmbOfFin {α : Type*} {d m k : ℕ} (w : Fin m → α)
    (proj : α → Fin d) (S : Finset (Fin m)) (hS : #S = k) (c : Fin d) :
    coordProfile (fun r : Fin k ↦ proj (w (S.orderEmbOfFin hS r))) c =
      #{t ∈ S | proj (w t) = c} := by
  rw [coordProfile_apply]
  apply Finset.card_bij (fun (r : Fin k) _ ↦ S.orderEmbOfFin hS r)
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S hS r, (Finset.mem_filter.mp hr).2⟩
  · intro r₁ _ r₂ _ h; exact (S.orderEmbOfFin hS).injective h
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htS, htc⟩
    obtain ⟨r, hr⟩ : ∃ r, S.orderIsoOfFin hS r = ⟨t, htS⟩ :=
      ⟨(S.orderIsoOfFin hS).symm ⟨t, htS⟩, (S.orderIsoOfFin hS).apply_symm_apply _⟩
    have hrt : S.orderEmbOfFin hS r = t := congrArg Subtype.val hr
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt.symm ▸ htc⟩, hrt⟩

/-- Normalized multinomial profile weight
`coordProfileProb d n k = #{f : Fin n → Fin d | coordProfile f = k} / d ^ n`. -/
def coordProfileProb (d n : ℕ) (k : Fin d → ℕ) : ℝ :=
  (#{f : Fin n → Fin d | coordProfile f = k} : ℝ) / (d : ℝ) ^ n

/-- Definitional expansion of `coordProfileProb`. -/
theorem coordProfileProb_def (d n : ℕ) (k : Fin d → ℕ) :
    coordProfileProb d n k =
      (#{f : Fin n → Fin d | coordProfile f = k} : ℝ) / (d : ℝ) ^ n := (rfl)

/-- Nonnegativity of `coordProfileProb d n k`. -/
theorem coordProfileProb_nonneg (d n : ℕ) (k : Fin d → ℕ) :
    0 ≤ coordProfileProb d n k := by
  rw [coordProfileProb_def]; positivity

/-- Upper bound `coordProfileProb d n k ≤ 1` for `d ≥ 1`. -/
theorem coordProfileProb_le_one (d n : ℕ) [NeZero d] (k : Fin d → ℕ) :
    coordProfileProb d n k ≤ 1 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [coordProfileProb_def, div_le_one (pow_pos hd n)]
  have hle : #{f : Fin n → Fin d | coordProfile f = k} ≤
      #(Finset.univ : Finset (Fin n → Fin d)) :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at hle
  exact_mod_cast hle

/-- `coordProfileProb d n k` vanishes whenever `k` lies outside the image of `coordProfile`. -/
theorem coordProfileProb_eq_zero_of_notMem_image {d n : ℕ} {k : Fin d → ℕ}
    (hk : k ∉ (Finset.univ : Finset (Fin n → Fin d)).image coordProfile) :
    coordProfileProb d n k = 0 := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
  have hempty : ({f : Fin n → Fin d | coordProfile f = k} : Finset _) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun f _ hf ↦ hk f hf
  simp [coordProfileProb_def, hempty]

/-- `coordProfileProb d n k` vanishes whenever `∑ i, k i ≠ n`. -/
theorem coordProfileProb_eq_zero_of_sum_ne {d n : ℕ} {k : Fin d → ℕ}
    (h : ∑ i : Fin d, k i ≠ n) :
    coordProfileProb d n k = 0 :=
  coordProfileProb_eq_zero_of_notMem_image fun hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨f, -, rfl⟩
    exact h (sum_coordProfile f)

/-- Summability of `coordProfileProb d n` over `Fin d → ℕ`. -/
theorem summable_coordProfileProb (d n : ℕ) : Summable (coordProfileProb d n) := by
  classical
  exact summable_of_ne_finset_zero (fun _ hk ↦ coordProfileProb_eq_zero_of_notMem_image hk)

/-- Summability of `coordProfileProb d n k ^ 2` over `Fin d → ℕ`. -/
theorem summable_coordProfileProb_sq (d n : ℕ) :
    Summable (fun k : Fin d → ℕ ↦ coordProfileProb d n k ^ 2) := by
  classical
  exact summable_of_ne_finset_zero
    (s := (Finset.univ : Finset (Fin n → Fin d)).image coordProfile) fun _ hk ↦ by
      rw [coordProfileProb_eq_zero_of_notMem_image hk, zero_pow two_ne_zero]

/-- The profile weights `coordProfileProb d n k` sum to `1` over `k : Fin d → ℕ`. -/
@[simp]
theorem tsum_coordProfileProb (d n : ℕ) [NeZero d] :
    ∑' k : Fin d → ℕ, coordProfileProb d n k = 1 := by
  classical
  let S : Finset (Fin d → ℕ) := (Finset.univ : Finset (Fin n → Fin d)).image coordProfile
  rw [tsum_eq_sum (s := S) fun _ hk ↦ coordProfileProb_eq_zero_of_notMem_image hk]
  simp only [coordProfileProb_def, ← Finset.sum_div]
  have hcard : ∑ k ∈ S,
      (#{f : Fin n → Fin d | coordProfile f = k} : ℝ) = (d : ℝ) ^ n := by
    norm_cast
    have h := Finset.card_eq_sum_card_image coordProfile (Finset.univ : Finset (Fin n → Fin d))
    simpa [S, Fintype.card_pi, Fintype.card_fin] using h.symm
  rw [hcard, div_self (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne d)))]

private def buildBalancedWord {d n : ℕ} (P : Finset (Fin (2 * n))) (hP : #P = n)
    (f g : Fin n → Fin d) : Fin (2 * n) → Fin d × Bool :=
  have hPc : #(Pᶜ) = n := by
    have h := Finset.card_add_card_compl P; rw [Fintype.card_fin] at h; omega
  fun t ↦
    if ht : t ∈ P then (f ((P.orderIsoOfFin hP).symm ⟨t, ht⟩), true)
    else (g ((Pᶜ.orderIsoOfFin hPc).symm ⟨t, Finset.mem_compl.mpr ht⟩), false)

private lemma buildBalancedWord_snd_eq_true_iff {d n : ℕ} (P : Finset (Fin (2 * n))) (hP : #P = n)
    (f g : Fin n → Fin d) (t : Fin (2 * n)) :
    (buildBalancedWord P hP f g t).2 = true ↔ t ∈ P := by
  by_cases ht : t ∈ P <;> simp [buildBalancedWord, ht]

private lemma buildBalancedWord_pos_apply {d n : ℕ} (P : Finset (Fin (2 * n))) (hP : #P = n)
    (f g : Fin n → Fin d) (r : Fin n) :
    (buildBalancedWord P hP f g (P.orderEmbOfFin hP r)).1 = f r := by
  have hmem : P.orderEmbOfFin hP r ∈ P := Finset.orderEmbOfFin_mem P hP r
  simp only [buildBalancedWord, dite_eq_left hmem]; congr 1
  have heq : (⟨P.orderEmbOfFin hP r, hmem⟩ : ↥P) = P.orderIsoOfFin hP r := by ext; rfl
  rw [heq, OrderIso.symm_apply_apply]

private lemma buildBalancedWord_neg_apply {d n : ℕ} (P : Finset (Fin (2 * n))) (hP : #P = n)
    (hPc : #(Pᶜ) = n) (f g : Fin n → Fin d) (r : Fin n) :
    (buildBalancedWord P hP f g (Pᶜ.orderEmbOfFin hPc r)).1 = g r := by
  have hnmem : Pᶜ.orderEmbOfFin hPc r ∉ P :=
    Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Pᶜ hPc r)
  simp only [buildBalancedWord, dite_eq_right hnmem]; congr 1
  have heq : (⟨Pᶜ.orderEmbOfFin hPc r, Finset.mem_compl.mpr hnmem⟩ : ↥(Pᶜ)) =
      Pᶜ.orderIsoOfFin hPc r := by ext; rfl
  rw [heq, OrderIso.symm_apply_apply]

private lemma word_coord_sum_eq_diff {d m : ℕ} (w : Fin m → Fin d × Bool) (c : Fin d) :
    (∑ t : Fin m, latticeSignedBasis d (w t)) c =
      (#{t ∈ ({s : Fin m | (w s).2 = true} : Finset _) | (w t).1 = c} : ℤ) -
        (#{t ∈ ({s : Fin m | (w s).2 = true} : Finset _)ᶜ | (w t).1 = c} : ℤ) := by
  let P : Finset (Fin m) := {s : Fin m | (w s).2 = true}
  change (∑ t : Fin m, latticeSignedBasis d (w t)) c =
    (#{t ∈ P | (w t).1 = c} : ℤ) - (#{t ∈ Pᶜ | (w t).1 = c} : ℤ)
  rw [Finset.sum_apply, ← Finset.sum_add_sum_compl P]
  have h1 : ∑ t ∈ P, latticeSignedBasis d (w t) c = (#{t ∈ P | (w t).1 = c} : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hb : (w t).2 = true := by simpa [P] using ht
    simp [latticeSignedBasis_apply, hb, eq_comm]
  have h2 : ∑ t ∈ Pᶜ, latticeSignedBasis d (w t) c =
      -(#{t ∈ Pᶜ | (w t).1 = c} : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hb : (w t).2 ≠ true := by simpa [P] using ht
    by_cases hc : c = (w t).1 <;> simp [latticeSignedBasis_apply, hb, hc, eq_comm]
  rw [h1, h2, sub_eq_add_neg]

private lemma card_zero_displacement_words (d n : ℕ) :
    #{w : Fin (2 * n) → Fin d × Bool | ∑ t : Fin (2 * n), latticeSignedBasis d (w t) = 0} =
      n.centralBinom *
        ∑ k ∈ (Finset.univ : Finset (Fin n → Fin d)).image coordProfile,
          #{f : Fin n → Fin d | coordProfile f = k} ^ 2 := by
  classical
  let A : Finset (Finset (Fin (2 * n))) := Finset.univ.powersetCard n
  let S := (Finset.univ : Finset (Fin n → Fin d)).image coordProfile
  let E : Finset ((Fin n → Fin d) × (Fin n → Fin d)) :=
    {fg : (Fin n → Fin d) × (Fin n → Fin d) | coordProfile fg.1 = coordProfile fg.2}
  have hcard_E : #E = ∑ k ∈ S, #{f : Fin n → Fin d | coordProfile f = k} ^ 2 := by
    have hbij : E = S.biUnion (fun k ↦
        ({f : Fin n → Fin d | coordProfile f = k} : Finset _) ×ˢ
          ({g : Fin n → Fin d | coordProfile g = k} : Finset _)) := by
      ext ⟨f, g⟩
      simp only [E, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_product]
      refine ⟨fun hfg ↦ ⟨coordProfile f, ⟨f, rfl⟩, rfl, hfg.symm⟩, ?_⟩
      rintro ⟨_, -, rfl, hg⟩
      exact hg.symm
    rw [hbij, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.card_product, sq]
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun ⟨f, _⟩ h1 h2 ↦ hne ?_
      exact (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
  have hcard_A : #A = n.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [← hcard_A, ← hcard_E, ← Finset.card_product]
  symm
  apply Finset.card_bij
    (fun (p : Finset (Fin (2 * n)) × ((Fin n → Fin d) × (Fin n → Fin d))) hp ↦
      buildBalancedWord p.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
        p.2.1 p.2.2)
  · rintro ⟨P, f, g⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hPA, hfgE⟩
    have hP : #P = n := (Finset.mem_powersetCard.mp hPA).2
    have hPc : #(Pᶜ) = n := by
      have h := Finset.card_add_card_compl P; rw [Fintype.card_fin] at h; omega
    have hfg : coordProfile f = coordProfile g := (Finset.mem_filter.mp hfgE).2
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, funext fun c ↦ ?_⟩
    rw [Pi.zero_apply, word_coord_sum_eq_diff]
    let w := buildBalancedWord P hP f g
    have hPset : ({s : Fin (2 * n) | (w s).2 = true} : Finset _) = P := by
      ext t; simp [w, buildBalancedWord_snd_eq_true_iff]
    rw [hPset, ← coordProfile_comp_orderEmbOfFin w Prod.fst P hP c,
      ← coordProfile_comp_orderEmbOfFin w Prod.fst Pᶜ hPc c]
    have hf_eq : (fun r : Fin n ↦ (w (P.orderEmbOfFin hP r)).1) = f :=
      funext (buildBalancedWord_pos_apply P hP f g)
    have hg_eq : (fun r : Fin n ↦ (w (Pᶜ.orderEmbOfFin hPc r)).1) = g :=
      funext (buildBalancedWord_neg_apply P hP hPc f g)
    rw [hf_eq, hg_eq, hfg, sub_self]
  · rintro ⟨P₁, f₁, g₁⟩ hp₁ ⟨P₂, f₂, g₂⟩ hp₂ heq
    have hP₁ : #P₁ = n := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
    have hP₂ : #P₂ = n := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2
    have hP_eq : P₁ = P₂ := by
      ext t
      rw [← buildBalancedWord_snd_eq_true_iff P₁ hP₁ f₁ g₁ t,
        ← buildBalancedWord_snd_eq_true_iff P₂ hP₂ f₂ g₂ t, heq]
    subst hP_eq
    have hPc : #(P₁ᶜ) = n := by
      have h := Finset.card_add_card_compl P₁; rw [Fintype.card_fin] at h; omega
    refine Prod.ext rfl (Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_))
    · simpa [buildBalancedWord_pos_apply] using
        congrArg Prod.fst (congrFun heq (P₁.orderEmbOfFin hP₁ r))
    · simpa [buildBalancedWord_neg_apply P₁ hP₁ hPc] using
        congrArg Prod.fst (congrFun heq (P₁ᶜ.orderEmbOfFin hPc r))
  · intro w hw
    have hw0 : ∑ t : Fin (2 * n), latticeSignedBasis d (w t) = 0 := (Finset.mem_filter.mp hw).2
    let P : Finset (Fin (2 * n)) := {t | (w t).2 = true}
    have hce (c : Fin d) : #{t ∈ P | (w t).1 = c} = #{t ∈ Pᶜ | (w t).1 = c} := by
      have hc := congrFun hw0 c; rw [Pi.zero_apply, word_coord_sum_eq_diff] at hc
      change (#{t ∈ P | (w t).1 = c} : ℤ) - (#{t ∈ Pᶜ | (w t).1 = c} : ℤ) = 0 at hc; omega
    have hP_eq_Pc : #P = #(Pᶜ) := by
      have hpart (U : Finset (Fin (2 * n))) : #U = ∑ c : Fin d, #{t ∈ U | (w t).1 = c} := by
        rw [← Finset.card_biUnion (fun c _ c' _ hne ↦ Finset.disjoint_left.mpr fun t h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        congr 1; ext t; simp
      rw [hpart P, hpart Pᶜ]; exact Finset.sum_congr rfl fun c _ ↦ hce c
    have hP : #P = n := by
      have htot := Finset.card_add_card_compl P; rw [Fintype.card_fin] at htot; omega
    have hPc : #(Pᶜ) = n := by omega
    let f : Fin n → Fin d := fun r ↦ (w (P.orderEmbOfFin hP r)).1
    let g : Fin n → Fin d := fun r ↦ (w (Pᶜ.orderEmbOfFin hPc r)).1
    have hfg : coordProfile f = coordProfile g := by
      ext c
      rw [coordProfile_comp_orderEmbOfFin w Prod.fst P hP c,
        coordProfile_comp_orderEmbOfFin w Prod.fst Pᶜ hPc c, hce c]
    refine ⟨(P, f, g), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hP⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfg⟩⟩, funext fun t ↦ ?_⟩
    by_cases ht : t ∈ P
    · have hrt : P.orderEmbOfFin hP ((P.orderIsoOfFin hP).symm ⟨t, ht⟩) = t :=
        congrArg Subtype.val ((P.orderIsoOfFin hP).apply_symm_apply ⟨t, ht⟩)
      have hb : (w t).2 = true := by simpa [P] using ht
      exact Prod.ext (by rw [← hrt, buildBalancedWord_pos_apply])
        (by rw [(buildBalancedWord_snd_eq_true_iff P hP f g t).mpr ht, hb])
    · have htPc : t ∈ Pᶜ := Finset.mem_compl.mpr ht
      have hrt : Pᶜ.orderEmbOfFin hPc ((Pᶜ.orderIsoOfFin hPc).symm ⟨t, htPc⟩) = t :=
        congrArg Subtype.val ((Pᶜ.orderIsoOfFin hPc).apply_symm_apply ⟨t, htPc⟩)
      have hb : (w t).2 = false := by
        cases hwb : (w t).2
        · rfl
        · exact False.elim (ht (by simp [P, hwb]))
      have hb' : (buildBalancedWord P hP f g t).2 = false := by
        cases hbb : (buildBalancedWord P hP f g t).2
        · rfl
        · exact False.elim (ht ((buildBalancedWord_snd_eq_true_iff P hP f g t).mp hbb))
      exact Prod.ext (by rw [← hrt, buildBalancedWord_neg_apply P hP hPc]) (hb'.trans hb.symm)

/-- Balanced-sign fiber decomposition of even-time return probabilities of `latticeWalk d`. -/
theorem latticeWalk_pow_two_mul_real_self_eq (d : ℕ) [NeZero d] (n : ℕ) (x : Fin d → ℤ) :
    ((latticeWalk d ^ (2 * n)) x).real {x} =
      ((n.centralBinom : ℝ) / 4 ^ n) * ∑' k : Fin d → ℕ, coordProfileProb d n k ^ 2 := by
  classical
  have hx0 : ((latticeWalk d ^ (2 * n)) x).real {x} = ((latticeWalk d ^ (2 * n)) 0).real {0} := by
    rw [measureReal_def, measureReal_def, latticeWalk_pow_self_eq_zero]
  rw [hx0, latticeWalk_pow_real_singleton]
  have hflt : ({w : Fin (2 * n) → Fin d × Bool |
      0 + ∑ t : Fin (2 * n), latticeSignedBasis d (w t) = 0} : Finset _) =
      ({w : Fin (2 * n) → Fin d × Bool |
        ∑ t : Fin (2 * n), latticeSignedBasis d (w t) = 0} : Finset _) := by
    ext w; simp
  rw [hflt, card_zero_displacement_words]
  let S : Finset (Fin d → ℕ) := (Finset.univ : Finset (Fin n → Fin d)).image coordProfile
  have htsum : (∑' k : Fin d → ℕ, coordProfileProb d n k ^ 2) =
      (∑ k ∈ S, (#{f : Fin n → Fin d | coordProfile f = k} : ℝ) ^ 2) /
        ((d : ℝ) ^ n) ^ 2 := by
    rw [tsum_eq_sum (s := S) fun _ hk ↦ by
      rw [coordProfileProb_eq_zero_of_notMem_image hk, zero_pow two_ne_zero]]
    simp only [coordProfileProb_def, div_pow, ← Finset.sum_div]
  rw [htsum]; push_cast
  have hpow : (2 * (d : ℝ)) ^ (2 * n) = 4 ^ n * ((d : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, pow_mul, pow_mul]; norm_num; ring
  rw [hpow]; ring

/-- Dimension-uniform central-binomial upper bound on even-time return probabilities. -/
theorem latticeWalk_pow_two_mul_real_self_le_centralBinom (d : ℕ) [NeZero d] (n : ℕ)
    (x : Fin d → ℤ) :
    ((latticeWalk d ^ (2 * n)) x).real {x} ≤ (n.centralBinom : ℝ) / 4 ^ n := by
  rw [latticeWalk_pow_two_mul_real_self_eq]
  have hsq_le : ∑' k : Fin d → ℕ, coordProfileProb d n k ^ 2 ≤ 1 := by
    calc ∑' k : Fin d → ℕ, coordProfileProb d n k ^ 2
        ≤ ∑' k : Fin d → ℕ, coordProfileProb d n k := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_coordProfileProb_sq d n)
            (summable_coordProfileProb d n)
          nlinarith [coordProfileProb_nonneg d n k, coordProfileProb_le_one d n k]
      _ = 1 := tsum_coordProfileProb d n
  exact mul_le_of_le_one_right (by positivity) hsq_le

private def combineProfileSucc {d n m : ℕ} (S : Finset (Fin n)) (hS : #S = m)
    (g : Fin m → Fin d) : Fin n → Fin (d + 1) :=
  fun t ↦
    if ht : t ∈ S then Fin.castSucc (g ((S.orderIsoOfFin hS).symm ⟨t, ht⟩))
    else Fin.last d

private lemma combineProfileSucc_eq_last_iff {d n m : ℕ} (S : Finset (Fin n)) (hS : #S = m)
    (g : Fin m → Fin d) (t : Fin n) :
    combineProfileSucc S hS g t = Fin.last d ↔ t ∉ S := by
  by_cases ht : t ∈ S
  · simp [combineProfileSucc, ht, (Fin.castSucc_lt_last _).ne]
  · simp [combineProfileSucc, ht]

private lemma combineProfileSucc_orderEmbOfFin {d n m : ℕ} (S : Finset (Fin n)) (hS : #S = m)
    (g : Fin m → Fin d) (u : Fin m) :
    combineProfileSucc S hS g (S.orderEmbOfFin hS u) = Fin.castSucc (g u) := by
  have hmem : S.orderEmbOfFin hS u ∈ S := Finset.orderEmbOfFin_mem S hS u
  simp only [combineProfileSucc, dite_eq_left hmem]; congr 2
  have heq : (⟨S.orderEmbOfFin hS u, hmem⟩ : ↥S) = S.orderIsoOfFin hS u := by ext; rfl
  rw [heq, OrderIso.symm_apply_apply]

private lemma coordProfile_combineProfileSucc {d n m : ℕ} (S : Finset (Fin n)) (hS : #S = m)
    (g : Fin m → Fin d) :
    coordProfile (combineProfileSucc S hS g) = Fin.snoc (coordProfile g) (n - m) := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, coordProfile_apply]
    have hflt : ({t : Fin n | combineProfileSucc S hS g t = Fin.last d} : Finset _) = Sᶜ := by
      ext t; simp [combineProfileSucc_eq_last_iff]
    rw [hflt, Finset.card_compl, Fintype.card_fin, hS]
  | cast c =>
    rw [Fin.snoc_castSucc, coordProfile_apply, coordProfile_apply]
    symm
    apply Finset.card_bij (fun (u : Fin m) _ ↦ S.orderEmbOfFin hS u)
    · intro u hu; simp [combineProfileSucc_orderEmbOfFin, (Finset.mem_filter.mp hu).2]
    · intro u₁ _ u₂ _ h; exact (S.orderEmbOfFin hS).injective h
    · intro t ht
      have ht' : combineProfileSucc S hS g t = c.castSucc := (Finset.mem_filter.mp ht).2
      have htS : t ∈ S := by
        by_contra hnot
        exact (Fin.castSucc_lt_last c).ne
          (ht'.symm.trans ((combineProfileSucc_eq_last_iff S hS g t).mpr hnot))
      have hut : S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨t, htS⟩) = t :=
        congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨t, htS⟩)
      refine ⟨(S.orderIsoOfFin hS).symm ⟨t, htS⟩, ?_, hut⟩
      rw [← hut, combineProfileSucc_orderEmbOfFin, Fin.castSucc_inj] at ht'
      simp [ht']

/-- Recursive counting formula for `coordProfile` fibers under `Fin.snoc`. -/
theorem card_coordProfile_snoc {d n : ℕ} (k : Fin d → ℕ) (r : ℕ) :
    #{f : Fin n → Fin (d + 1) | coordProfile f = Fin.snoc k r} =
      if ∑ i : Fin d, k i + r = n then
        n.choose (∑ i : Fin d, k i) *
          #{g : Fin (∑ i : Fin d, k i) → Fin d | coordProfile g = k}
      else 0 := by
  classical
  set m := ∑ i : Fin d, k i
  by_cases hmr : m + r = n
  · rw [ite_eq_left hmr]
    let A : Finset (Finset (Fin n)) := Finset.univ.powersetCard m
    let B : Finset (Fin m → Fin d) := {g : Fin m → Fin d | coordProfile g = k}
    have hcard : n.choose m * #B = #(A ×ˢ B) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]; symm
    apply Finset.card_bij (fun (p : Finset (Fin n) × (Fin m → Fin d)) hp ↦
      combineProfileSucc p.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2 p.2)
    · rintro ⟨S, g⟩ hp
      have hg' : coordProfile g = k := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      have hsub : n - m = r := by omega
      simp [coordProfile_combineProfileSucc, hg', hsub]
    · rintro ⟨S₁, g₁⟩ hp₁ ⟨S₂, g₂⟩ hp₂ heq
      have hS₁ : #S₁ = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
      have hS₂ : #S₂ = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2
      have hS_eq : S₁ = S₂ := by
        ext t
        rw [← not_iff_not, ← combineProfileSucc_eq_last_iff S₁ hS₁ g₁ t,
          ← combineProfileSucc_eq_last_iff S₂ hS₂ g₂ t, heq]
      subst hS_eq
      refine Prod.ext rfl (funext fun u ↦ ?_)
      simpa [combineProfileSucc_orderEmbOfFin] using congrFun heq (S₁.orderEmbOfFin hS₁ u)
    · intro f hf
      have hf' : coordProfile f = Fin.snoc k r := (Finset.mem_filter.mp hf).2
      let S : Finset (Fin n) := {t : Fin n | f t ≠ Fin.last d}
      have hSc : Sᶜ = ({t : Fin n | f t = Fin.last d} : Finset _) := by ext t; simp [S]
      have hcard_Sc : #(Sᶜ) = r := by
        rw [hSc]; simpa [coordProfile_apply] using congrFun hf' (Fin.last d)
      have hSm : #S = m := by
        have htot := Finset.card_add_card_compl S
        rw [Fintype.card_fin, hcard_Sc] at htot; omega
      let g : Fin m → Fin d := fun u ↦
        (f (S.orderEmbOfFin hSm u)).castPred
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hSm u)).2
      have hcomb : combineProfileSucc S hSm g = f := funext fun t ↦ by
        by_cases ht : t ∈ S
        · have hut : S.orderEmbOfFin hSm ((S.orderIsoOfFin hSm).symm ⟨t, ht⟩) = t :=
            congrArg Subtype.val ((S.orderIsoOfFin hSm).apply_symm_apply ⟨t, ht⟩)
          rw [← hut, combineProfileSucc_orderEmbOfFin]; exact Fin.castSucc_castPred _ _
        · rw [(combineProfileSucc_eq_last_iff S hSm g t).mpr ht]
          have ht' : ¬ f t ≠ Fin.last d := by simpa [S] using ht
          exact (not_not.mp ht').symm
      have hg_prof : coordProfile g = k := funext fun c ↦ by
        have hc := congrFun hf' c.castSucc
        rwa [← hcomb, coordProfile_combineProfileSucc, Fin.snoc_castSucc, Fin.snoc_castSucc] at hc
      exact ⟨(S, g), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hSm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_prof⟩⟩, hcomb⟩
  · rw [ite_eq_right hmr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hf
    have hsum := sum_coordProfile f
    rw [hf, Fin.sum_univ_castSucc, Fin.snoc_last] at hsum
    simp only [Fin.snoc_castSucc] at hsum; exact hmr hsum

/-- Multinomial formula for the cardinality of a coordinate-profile fiber. -/
theorem card_coordProfile_eq_multinomial {d n : ℕ} (k : Fin d → ℕ) :
    #{f : Fin n → Fin d | coordProfile f = k} =
      if ∑ i : Fin d, k i = n then Nat.multinomial Finset.univ k else 0 := by
  classical
  induction d generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, ite_true, Nat.multinomial_empty]
      refine Finset.card_eq_one.mpr
        ⟨Fin.elim0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subsingleton.elim _ _⟩
      · intro g _; exact Subsingleton.elim _ _
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, Ne.symm hn, ite_false,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _; exact Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hn⟩)
  | succ d ih =>
    have hsnoc : k = Fin.snoc (Fin.init k) (k (Fin.last d)) := (Fin.snoc_init_self k).symm
    conv_lhs => rw [hsnoc]
    rw [card_coordProfile_snoc, ih (Fin.init k)]
    simp only [ite_true]
    by_cases hsum : ∑ i : Fin (d + 1), k i = n
    · have hsum' : ∑ i : Fin d, Fin.init k i + k (Fin.last d) = n := by
        simpa [Fin.sum_univ_castSucc, Fin.init] using hsum
      rw [ite_eq_left hsum', ite_eq_left hsum]
      have huniv : (Finset.univ : Finset (Fin (d + 1))) =
          insert (Fin.last d) (Finset.univ.map Fin.castSuccEmb) := by
        ext i; induction i using Fin.lastCases <;> simp
      have hnmem : Fin.last d ∉ (Finset.univ : Finset (Fin d)).map Fin.castSuccEmb := by
        simp [(Fin.castSucc_lt_last _).ne]
      rw [huniv, Nat.multinomial_insert hnmem]
      simp only [Finset.sum_map, Fin.castSuccEmb_apply]
      have hmul : Nat.multinomial (Finset.univ.map Fin.castSuccEmb) k =
          Nat.multinomial Finset.univ (Fin.init k) := by
        simp [Nat.multinomial, Finset.sum_map, Finset.prod_map, Fin.init]
      have hchoose : (k (Fin.last d) + ∑ x : Fin d, k x.castSucc).choose (k (Fin.last d)) =
          n.choose (∑ i : Fin d, Fin.init k i) := by
        have hs : ∑ x : Fin d, k x.castSucc = ∑ i : Fin d, Fin.init k i := rfl
        rw [hs, add_comm, hsum', ← Nat.choose_symm (by omega : ∑ i : Fin d, Fin.init k i ≤ n)]
        congr 1; omega
      rw [hmul, hchoose]
    · have hsum' : ¬ (∑ i : Fin d, Fin.init k i + k (Fin.last d) = n) := by
        simpa [Fin.sum_univ_castSucc, Fin.init] using hsum
      rw [ite_eq_right hsum', ite_eq_right hsum]

private lemma tsum_coordProfileProb_two_sq (n : ℕ) :
    ∑' k : Fin 2 → ℕ, coordProfileProb 2 n k ^ 2 = (n.centralBinom : ℝ) / 4 ^ n := by
  classical
  let φ : ℕ → (Fin 2 → ℕ) := fun m ↦ ![m, n - m]
  have hφ_inj : Set.InjOn φ (Finset.range (n + 1)) := fun m₁ _ m₂ _ h ↦ congrFun h 0
  rw [tsum_eq_sum (s := (Finset.range (n + 1)).image φ)]
  · rw [Finset.sum_image hφ_inj]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        coordProfileProb 2 n (φ m) ^ 2 = ((n.choose m : ℝ) ^ 2) / 4 ^ n := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [coordProfileProb_def, card_coordProfile_eq_multinomial]
      have hsum : ∑ i : Fin 2, φ m i = n := by rw [Fin.sum_univ_two]; dsimp [φ]; omega
      rw [ite_eq_left hsum]
      have hmul : Nat.multinomial Finset.univ (φ m) = n.choose m := by
        have hpair : (Finset.univ : Finset (Fin 2)) = {0, 1} := by ext i; fin_cases i <;> simp
        rw [hpair, Nat.binomial_eq_choose (by decide : (0 : Fin 2) ≠ 1)]
        dsimp [φ]; rw [Nat.add_sub_of_le hmn]
      rw [hmul, Nat.cast_ofNat, div_pow, ← pow_mul,
        show (2 : ℝ) ^ (n * 2) = 4 ^ n by rw [mul_comm, pow_mul]; norm_num]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Nat.centralBinom_eq_two_mul_choose]
    congr 1; norm_cast; exact Nat.sum_range_choose_sq n
  · intro k hk
    by_cases hsum : ∑ i : Fin 2, k i = n
    · exfalso; apply hk; rw [Finset.mem_image]
      refine ⟨k 0, Finset.mem_range.mpr ?_, ?_⟩
      · rw [Fin.sum_univ_two] at hsum; omega
      · ext i; rw [Fin.sum_univ_two] at hsum
        fin_cases i
        · rfl
        · dsimp [φ]; omega
    · rw [coordProfileProb_eq_zero_of_sum_ne hsum, zero_pow two_ne_zero]

/-- Planar Vandermonde return identity: on `Fin 2 → ℤ`, the `2n`-step return probability equals
the square of the 1D central binomial probability `((n.centralBinom : ℝ) / 4 ^ n) ^ 2`. -/
theorem latticeWalk_two_pow_two_mul_real_self (n : ℕ) (x : Fin 2 → ℤ) :
    ((latticeWalk 2 ^ (2 * n)) x).real {x} = ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 := by
  rw [latticeWalk_pow_two_mul_real_self_eq, tsum_coordProfileProb_two_sq, sq]

/-- `ℝ≥0∞` form of the planar Vandermonde return identity for `latticeWalk 2`. -/
theorem latticeWalk_two_pow_two_mul_apply_self (n : ℕ) (x : Fin 2 → ℤ) :
    (latticeWalk 2 ^ (2 * n)) x {x} =
      ENNReal.ofReal (((n.centralBinom : ℝ) / 4 ^ n) ^ 2) := by
  rw [← latticeWalk_two_pow_two_mul_real_self n x, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Lower bound `1 / (4 * n) ≤ ((latticeWalk 2 ^ (2 * n)) x).real {x}` for `1 ≤ n`. -/
theorem one_div_four_mul_le_latticeWalk_two_pow_two_mul_real_self {n : ℕ} (hn : 1 ≤ n)
    (x : Fin 2 → ℤ) :
    1 / (4 * (n : ℝ)) ≤ ((latticeWalk 2 ^ (2 * n)) x).real {x} := by
  rw [latticeWalk_two_pow_two_mul_real_self]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hind : ∀ k : ℕ,
      1 ≤ 4 * ((k + 1 : ℕ) : ℝ) * (((k + 1).centralBinom : ℝ) / 4 ^ (k + 1)) ^ 2 := by
    intro k
    induction k with
    | zero => norm_num [Nat.centralBinom]
    | succ k ih =>
      have hr : ((k + 2).centralBinom : ℝ) / 4 ^ (k + 2) =
          (2 * (k + 1 : ℝ) + 1) / (2 * ((k + 1 : ℝ) + 1)) *
            (((k + 1).centralBinom : ℝ) / 4 ^ (k + 1)) := by
        have h := congrArg (fun m : ℕ ↦ (m : ℝ)) (Nat.succ_mul_centralBinom_succ (k + 1))
        push_cast at h; rw [pow_succ (4 : ℝ) (k + 1)]; field_simp; nlinarith
      rw [hr]; push_cast
      have hfac : (k + 1 : ℝ) ≤
          (k + 1 + 1 : ℝ) * ((2 * (k + 1 : ℝ) + 1) / (2 * ((k + 1 : ℝ) + 1))) ^ 2 := by
        field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq := sq_nonneg (((k + 1).centralBinom : ℝ) / 4 ^ (k + 1))
      have hmul := mul_le_mul_of_nonneg_right hfac hsq
      have ih' : 1 ≤ 4 * ((k : ℝ) + 1) * (((k + 1).centralBinom : ℝ) / 4 ^ (k + 1)) ^ 2 := by
        push_cast at ih; exact ih
      nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith [hind k]

/-- Upper bound `((latticeWalk 2 ^ (2 * n)) x).real {x} ≤ 1 / (n + 1)`. -/
theorem latticeWalk_two_pow_two_mul_real_self_le_one_div_add_one (n : ℕ) (x : Fin 2 → ℤ) :
    ((latticeWalk 2 ^ (2 * n)) x).real {x} ≤ 1 / ((n : ℝ) + 1) := by
  rw [latticeWalk_two_pow_two_mul_real_self]
  exact TauCeti.centralBinom_div_four_pow_sq_le n

end FiberVandermonde

end PaperLib.ProbabilityTheory
