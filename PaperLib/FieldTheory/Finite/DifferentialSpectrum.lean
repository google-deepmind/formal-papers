/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional Derivatives, Differential Uniformity, and Second-Moment Identities

This module develops the foundational combinatorics and moment identities of directional discrete
derivatives and differential spectra over finite additive groups, rings with identity, and finite
fields:

1. **Directional discrete derivatives and difference multiplicities**: for a map $F : G \to G$ on
   an additive group $G$, the directional discrete derivative
   $\mathbb{D}_a F(x) = F(x + a) - F(x)$ (`FiniteField.discreteDeriv`) and its fiber cardinality
   $\delta_F(a, b) = |\{x \in G : \mathbb{D}_a F(x) = b\}|$ (`FiniteField.diffEntry`), together
   with trivial-shift evaluations at $a = 0$, the fiber-partition sum
   $\sum_{b \in G} \delta_F(a, b) = |G|$, and even/odd shift symmetries over commutative additive
   groups.
2. **Nyberg differential uniformity and unit-shift differential spectra**: the differential
   uniformity $\delta(F) = \sup\{\delta_F(a, b) : a \neq 0, b \in G\}$
   (`FiniteField.diffUniformity`), the $\delta$-uniformity predicate `FiniteField.IsDiffUniform`,
   sharp upper and lower bounds over finite groups, the full multiset differential spectrum
   `FiniteField.fullDiffSpectrum` of cardinality $(|G| - 1)|G|$, the unit-shift differential
   frequencies $\omega_i(F) = |\{b \in R : \delta_F(1, b) = i\}|$
   (`FiniteField.diffSpectrumFreq`), the ordered spectrum list `FiniteField.diffSpectrumList`, and
   the zeroth- and first-moment identities $\sum_{i=0}^m \omega_i(F) = |R|$ and
   $\sum_{i=0}^m i\,\omega_i(F) = |R|$.
3. **Multiplicatively homogeneous functions, power mappings, and the Helleseth–Rong–Sandberg
   second-moment identity**: the multiplicative homogeneity predicate
   `FiniteField.IsMulHomogeneous` over fields (satisfied by both natural-power maps $x \mapsto x^d$
   and integer-power maps $x \mapsto x^k$ under $0^{-1} = 0$), scaling reduction
   $\delta_F(a, b) = \delta_F(1, b / c)$ to the unit shift $a = 1$, the four-variable alternating
   difference solution set $\mathcal{M}(F)$ (`FiniteField.alternatingDiffSet`) of cardinality
   $M(F)$ (`FiniteField.alternatingDiffCount`), and the Helleseth–Rong–Sandberg identity
   $(|K| - 1) \sum_{i=0}^{\delta(F)} i^2 \omega_i(F) = M(F) - |K|^2$.
4. **Concrete examples over $\mathbb{Z}/5\mathbb{Z}$**: planar ($1$-uniform) evaluations for
   $x \mapsto x^2$ and $x \mapsto x^{-2}$ with spectrum $[0, 5]$.

## Main definitions

* `FiniteField.discreteDeriv`: directional discrete derivative `x ↦ F (x + a) - F x`.
* `FiniteField.diffEntry`: difference multiplicity counting solutions to `discreteDeriv F a x = b`.
* `FiniteField.diffUniformity`, `FiniteField.IsDiffUniform`: Nyberg differential uniformity
  $\delta(F)$ and the predicate `diffUniformity F = δ`.
* `FiniteField.fullDiffSpectrum`, `FiniteField.diffSpectrumFreq`, `FiniteField.diffSpectrumList`:
  full multiset differential spectrum and unit-shift differential frequencies and ordered list.
* `FiniteField.IsMulHomogeneous`: multiplicative homogeneity over a field.
* `FiniteField.alternatingDiffSet`, `FiniteField.alternatingDiffCount`: four-variable alternating
  difference solution set $\mathcal{M}(F)$ and its cardinality $M(F)$.

## Main results

* `FiniteField.finsum_diffEntry`, `FiniteField.diffEntry_neg_of_even`,
  `FiniteField.diffEntry_neg_left_of_even`, `FiniteField.diffEntry_neg_neg_of_odd`: fiber-sum
  identity and parity symmetries of difference multiplicities.
* `FiniteField.diffUniformity_le_iff`, `FiniteField.one_le_diffUniformity`,
  `FiniteField.exists_diffEntry_eq_diffUniformity`: extremal bounds on differential uniformity.
* `FiniteField.card_fullDiffSpectrum`, `FiniteField.count_fullDiffSpectrum`,
  `FiniteField.sum_range_diffSpectrumFreq`, `FiniteField.sum_range_mul_diffSpectrumFreq`,
  `FiniteField.sum_diffSpectrumFreq_eq_natCard`,
  `FiniteField.sum_mul_diffSpectrumFreq_eq_natCard`: full-spectrum cardinality and zeroth/first
  unit-shift moment identities.
* `FiniteField.isMulHomogeneous_pow`, `FiniteField.isMulHomogeneous_zpow`,
  `FiniteField.diffEntry_eq_diffEntry_one_div`, `FiniteField.diffUniformity_eq_sSup_one`,
  `FiniteField.count_fullDiffSpectrum_eq`: power-map homogeneity and unit-direction reduction.
* `FiniteField.natCard_sq_le_alternatingDiffCount`,
  `FiniteField.alternatingDiffCount_eq_add_mul_sum_sq`,
  `FiniteField.mul_sum_sq_mul_diffSpectrumFreq`,
  `FiniteField.sum_sq_mul_diffSpectrumFreq_rat`: Helleseth–Rong–Sandberg second-moment identity.
* `FiniteField.diffUniformity_sq_zmod_five`, `FiniteField.diffSpectrumList_sq_zmod_five`,
  `FiniteField.diffUniformity_zpow_neg_two_zmod_five`,
  `FiniteField.alternatingDiffCount_sq_zmod_five`: concrete examples over `ZMod 5`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Encyclopedia of Mathematics and its Applications
  20, 2nd ed., Cambridge University Press, 1997, doi:10.1017/cbo9780511525926.
* [S. Lang, *Algebra*][serge_lang_algebra], 3rd ed., Springer New York, NY, 2002,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* K. Nyberg, *Differentially uniform mappings for cryptography*, Lecture Notes in Computer Science,
  Springer Berlin Heidelberg, 1994, 55–64, doi:10.1007/3-540-48285-7_6.
* C. Blondeau, A. Canteaut, and P. Charpin, *Differential properties of power functions*,
  Int. J. Inf. Coding Theory 1(2) (2010), 149–183, doi:10.1504/ijicot.2010.032132.
* S.-T. Choi, S. Hong, J.-S. No, and H. Chung, *Differential spectrum of some power functions in
  odd prime characteristic*, Finite Fields Appl. 21 (2013), 11–29,
  doi:10.1016/j.ffa.2013.01.002.
* T. Helleseth, C. Rong, and D. Sandberg, *New families of almost perfect nonlinear power
  mappings*, IEEE Trans. Inf. Theory 45(2) (1999), 475–485, doi:10.1109/18.748997.
* Haode Yan, Yongbo Xia, Chunlei Li, Tor Helleseth, Maosheng Xiong, et al., *The Differential
  Spectrum of the Power Mapping x^{p^n-3}*, arXiv:2108.03088 (2022) (source licensed under CC0
  1.0).

## Tags

differential uniformity, differential spectrum, discrete derivative, power function,
Helleseth-Rong-Sandberg identity, finite field
-/

public section

namespace FiniteField

/-! ### 1. Directional discrete derivatives and difference multiplicities -/

section AddGroup

variable {G : Type*} [AddGroup G]

/-- The directional discrete derivative $\mathbb{D}_a F(x) = F(x + a) - F(x)$ of a map
$F : G \to G$ on an additive group $G$ along a shift $a \in G$. -/
@[expose] def discreteDeriv (F : G → G) (a x : G) : G := F (x + a) - F x

/-- Definitional unfolding of `FiniteField.discreteDeriv`. -/
theorem discreteDeriv_def (F : G → G) (a x : G) : discreteDeriv F a x = F (x + a) - F x := rfl

/-- Evaluation of `FiniteField.discreteDeriv` at `(a, x)`. -/
@[simp, grind =]
theorem discreteDeriv_apply (F : G → G) (a x : G) : discreteDeriv F a x = F (x + a) - F x := rfl

/-- Along the zero shift $a = 0$, the directional discrete derivative vanishes identically. -/
@[grind =]
theorem discreteDeriv_zero_left (F : G → G) (x : G) : discreteDeriv F 0 x = 0 := by simp

/-- The difference multiplicity $\delta_F(a, b) = |\{x \in G : \mathbb{D}_a F(x) = b\}|$ counting
solutions $x \in G$ to $F(x + a) - F(x) = b$. -/
@[expose] noncomputable def diffEntry (F : G → G) (a b : G) : ℕ :=
  Nat.card {x : G // discreteDeriv F a x = b}

/-- Definitional unfolding of `FiniteField.diffEntry`. -/
theorem diffEntry_def (F : G → G) (a b : G) :
    diffEntry F a b = Nat.card {x : G // discreteDeriv F a x = b} := rfl

/-- At $(a, b) = (0, 0)$, every element of $G$ satisfies $\mathbb{D}_0 F(x) = 0$, so
$\delta_F(0, 0) = |G|$. -/
@[simp, grind =]
theorem diffEntry_zero_zero (F : G → G) : diffEntry F 0 0 = Nat.card G := by
  rw [diffEntry_def]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ discreteDeriv_zero_left F x)

/-- At $a = 0$ and $b \neq 0$, the equation $\mathbb{D}_0 F(x) = b$ has no solutions in $G$. -/
theorem diffEntry_zero_of_ne_zero (F : G → G) {b : G} (hb : b ≠ 0) :
    diffEntry F 0 b = 0 := by
  rw [diffEntry_def]
  have hEmpty : IsEmpty {x : G // discreteDeriv F 0 x = b} :=
    ⟨fun ⟨x, hx⟩ ↦ hb (hx.symm.trans (discreteDeriv_zero_left F x))⟩
  exact @Nat.card_of_isEmpty _ hEmpty

end AddGroup

section FiniteAddGroup

variable {G : Type*} [AddGroup G] [Finite G]

/-- Every difference multiplicity $\delta_F(a, b)$ on a finite additive group $G$ is at most
$|G|$. -/
theorem diffEntry_le_natCard (F : G → G) (a b : G) :
    diffEntry F a b ≤ Nat.card G := by
  rw [diffEntry_def]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- For any fixed shift $a \in G$ on a finite additive group $G$, the difference multiplicities
$\delta_F(a, b)$ partition $G$: $\sum_{b \in G} \delta_F(a, b) = |G|$. -/
theorem finsum_diffEntry (F : G → G) (a : G) :
    ∑ᶠ b : G, diffEntry F a b = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype]
  have hcard : ∀ b : G, diffEntry F a b =
      (Finset.univ.filter fun x : G ↦ discreteDeriv F a x = b).card := fun b ↦ by
    rw [diffEntry_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hcard]
  rw [← Finset.card_eq_sum_card_fiberwise
    (f := discreteDeriv F a) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  simp [Nat.card_eq_fintype_card]

end FiniteAddGroup

section AddCommGroupParity

variable {G : Type*} [AddCommGroup G]

/-- If $F : G \to G$ is even ($F(-x) = F(x)$) on a commutative additive group $G$, then
$\mathbb{D}_a F(-x - a) = -\mathbb{D}_a F(x)$. -/
theorem discreteDeriv_neg_sub_of_even {F : G → G} (hF : ∀ x, F (-x) = F x) (a x : G) :
    discreteDeriv F a (-x - a) = -discreteDeriv F a x := by
  have hsub : -x - a = -(x + a) := by abel
  calc
    discreteDeriv F a (-x - a) = F (-x - a + a) - F (-x - a) := rfl
    _ = F (-x) - F (-(x + a)) := by rw [sub_add_cancel, hsub]
    _ = F x - F (x + a) := by rw [hF x, hF (x + a)]
    _ = -discreteDeriv F a x := (neg_sub (F (x + a)) (F x)).symm

/-- If $F : G \to G$ is even ($F(-x) = F(x)$) on a commutative additive group $G$, then
$\delta_F(a, -b) = \delta_F(a, b)$ for all $a, b \in G$. -/
theorem diffEntry_neg_of_even {F : G → G} (hF : ∀ x, F (-x) = F x) (a b : G) :
    diffEntry F a (-b) = diffEntry F a b := by
  rw [diffEntry_def, diffEntry_def]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨-x.val - a, ?_⟩
      invFun := fun x ↦ ⟨-x.val - a, ?_⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only; rw [neg_sub, sub_neg_eq_add, add_sub_cancel_left])
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only; rw [neg_sub, sub_neg_eq_add, add_sub_cancel_left]) }
  · rw [discreteDeriv_neg_sub_of_even hF, x.property, neg_neg]
  · rw [discreteDeriv_neg_sub_of_even hF, x.property]

/-- If $F : G \to G$ is even ($F(-x) = F(x)$) on a commutative additive group $G$, then
$\mathbb{D}_{-a} F(-x) = \mathbb{D}_a F(x)$. -/
theorem discreteDeriv_neg_left_of_even {F : G → G} (hF : ∀ x, F (-x) = F x) (a x : G) :
    discreteDeriv F (-a) (-x) = discreteDeriv F a x := by
  calc
    discreteDeriv F (-a) (-x) = F (-x + -a) - F (-x) := rfl
    _ = F (-(x + a)) - F (-x) := by rw [← neg_add]
    _ = F (x + a) - F x := by rw [hF (x + a), hF x]

/-- If $F : G \to G$ is even ($F(-x) = F(x)$) on a commutative additive group $G$, then
$\delta_F(-a, b) = \delta_F(a, b)$ for all $a, b \in G$. -/
theorem diffEntry_neg_left_of_even {F : G → G} (hF : ∀ x, F (-x) = F x) (a b : G) :
    diffEntry F (-a) b = diffEntry F a b := by
  rw [diffEntry_def, diffEntry_def]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨-x.val, ?_⟩
      invFun := fun x ↦ ⟨-x.val, ?_⟩
      left_inv := fun x ↦ Subtype.ext (neg_neg x.val)
      right_inv := fun x ↦ Subtype.ext (neg_neg x.val) }
  · have h := discreteDeriv_neg_left_of_even hF (-a) x.val
    rw [neg_neg] at h
    exact h.trans x.property
  · rw [discreteDeriv_neg_left_of_even hF, x.property]

/-- If $F : G \to G$ is odd ($F(-x) = -F(x)$) on a commutative additive group $G$, then
$\mathbb{D}_a F(-x - a) = \mathbb{D}_a F(x)$. -/
theorem discreteDeriv_neg_sub_of_odd {F : G → G} (hF : ∀ x, F (-x) = -F x) (a x : G) :
    discreteDeriv F a (-x - a) = discreteDeriv F a x := by
  have hsub : -x - a = -(x + a) := by abel
  calc
    discreteDeriv F a (-x - a) = F (-x - a + a) - F (-x - a) := rfl
    _ = F (-x) - F (-(x + a)) := by rw [sub_add_cancel, hsub]
    _ = -F x - -F (x + a) := by rw [hF x, hF (x + a)]
    _ = discreteDeriv F a x := by rw [discreteDeriv_def]; abel

/-- If $F : G \to G$ is odd ($F(-x) = -F(x)$) on a commutative additive group $G$, then
$\mathbb{D}_{-a} F(-x) = -\mathbb{D}_a F(x)$. -/
theorem discreteDeriv_neg_of_odd {F : G → G} (hF : ∀ x, F (-x) = -F x) (a x : G) :
    discreteDeriv F (-a) (-x) = -discreteDeriv F a x := by
  calc
    discreteDeriv F (-a) (-x) = F (-x + -a) - F (-x) := rfl
    _ = F (-(x + a)) - F (-x) := by rw [← neg_add]
    _ = -F (x + a) - -F x := by rw [hF (x + a), hF x]
    _ = -discreteDeriv F a x := by rw [discreteDeriv_def]; abel

/-- If $F : G \to G$ is odd ($F(-x) = -F(x)$) on a commutative additive group $G$, then
$\delta_F(-a, -b) = \delta_F(a, b)$ for all $a, b \in G$. -/
theorem diffEntry_neg_neg_of_odd {F : G → G} (hF : ∀ x, F (-x) = -F x) (a b : G) :
    diffEntry F (-a) (-b) = diffEntry F a b := by
  rw [diffEntry_def, diffEntry_def]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨-x.val, ?_⟩
      invFun := fun x ↦ ⟨-x.val, ?_⟩
      left_inv := fun x ↦ Subtype.ext (neg_neg x.val)
      right_inv := fun x ↦ Subtype.ext (neg_neg x.val) }
  · have h := discreteDeriv_neg_of_odd hF (-a) x.val
    rw [neg_neg] at h
    rw [h, x.property, neg_neg]
  · rw [discreteDeriv_neg_of_odd hF, x.property]

end AddCommGroupParity

/-! ### 2. Differential uniformity and differential spectra -/

section DiffUniformityDefs

variable {G : Type*} [AddGroup G]

/-- Nyberg's differential uniformity $\delta(F) = \sup\{\delta_F(a, b) : a \neq 0, b \in G\}$ of a
map $F : G \to G$ on an additive group $G$ (taking value $0$ when $G$ is trivial). -/
@[expose] noncomputable def diffUniformity (F : G → G) : ℕ :=
  sSup {n : ℕ | ∃ a : G, a ≠ 0 ∧ ∃ b : G, diffEntry F a b = n}

/-- Definitional unfolding of `FiniteField.diffUniformity`. -/
theorem diffUniformity_def (F : G → G) :
    diffUniformity F = sSup {n : ℕ | ∃ a : G, a ≠ 0 ∧ ∃ b : G, diffEntry F a b = n} := rfl

/-- On a trivial additive group $G$, no nonzero shift exists, so $\delta(F) = 0$. -/
@[simp]
theorem diffUniformity_of_subsingleton [Subsingleton G] (F : G → G) : diffUniformity F = 0 := by
  rw [diffUniformity_def]
  have hEmpty : {n : ℕ | ∃ a : G, a ≠ 0 ∧ ∃ b : G, diffEntry F a b = n} = ∅ := by
    ext n; simp [Subsingleton.elim _ (0 : G)]
  rw [hEmpty, sSup_empty]; rfl

/-- Predicate asserting that $F : G \to G$ is differentially $\delta$-uniform, i.e.,
$\delta(F) = \delta$. -/
@[expose] def IsDiffUniform (F : G → G) (δ : ℕ) : Prop := diffUniformity F = δ

/-- Definitional unfolding of `FiniteField.IsDiffUniform`. -/
theorem isDiffUniform_def (F : G → G) (δ : ℕ) : IsDiffUniform F δ = (diffUniformity F = δ) := rfl

/-- Equivalence characterization of `FiniteField.IsDiffUniform`. -/
@[simp, grind =]
theorem isDiffUniform_iff {F : G → G} {δ : ℕ} : IsDiffUniform F δ ↔ diffUniformity F = δ := Iff.rfl

end DiffUniformityDefs

section DiffUniformityBounds

variable {G : Type*} [AddGroup G] [Finite G]

private lemma bddAbove_diffEntry_set (F : G → G) :
    BddAbove {n : ℕ | ∃ a : G, a ≠ 0 ∧ ∃ b : G, diffEntry F a b = n} :=
  ⟨Nat.card G, fun _ ⟨a, _, b, h⟩ ↦ h ▸ diffEntry_le_natCard F a b⟩

/-- Every nonzero-shift difference multiplicity $\delta_F(a, b)$ ($a \neq 0$) on a finite additive
group $G$ is bounded above by the differential uniformity $\delta(F)$. -/
theorem diffEntry_le_diffUniformity (F : G → G) {a : G} (ha : a ≠ 0) (b : G) :
    diffEntry F a b ≤ diffUniformity F :=
  le_csSup (bddAbove_diffEntry_set F) ⟨a, ha, b, rfl⟩

/-- Characterization of upper bounds on the differential uniformity $\delta(F)$ over a finite
additive group $G$: $\delta(F) \le m$ if and only if $\delta_F(a, b) \le m$ for all $a \neq 0$ and
$b \in G$. -/
theorem diffUniformity_le_iff {F : G → G} {m : ℕ} :
    diffUniformity F ≤ m ↔ ∀ a ≠ 0, ∀ b, diffEntry F a b ≤ m :=
  ⟨fun hm _ ha b ↦ (diffEntry_le_diffUniformity F ha b).trans hm, fun hm ↦ by
    rw [diffUniformity_def]; exact csSup_le' fun _ ⟨a, ha, b, h⟩ ↦ h ▸ hm a ha b⟩

/-- The differential uniformity $\delta(F)$ on a finite additive group $G$ is at most $|G|$. -/
theorem diffUniformity_le_natCard (F : G → G) : diffUniformity F ≤ Nat.card G :=
  diffUniformity_le_iff.mpr fun a _ b ↦ diffEntry_le_natCard F a b

/-- The full differential spectrum multiset
$\mathcal{D}(F) = \{\!\{\delta_F(a, b) : a \in G \setminus \{0\}, b \in G\}\!\}$ of a map
$F : G \to G$ on a finite additive group $G$. -/
@[expose] noncomputable def fullDiffSpectrum (F : G → G) : Multiset ℕ := by
  classical
  let _ := Fintype.ofFinite G
  exact ((Finset.univ.filter (· ≠ (0 : G))) ×ˢ (Finset.univ : Finset G)).val.map
    (fun p ↦ diffEntry F p.1 p.2)

/-- The full differential spectrum multiset $\mathcal{D}(F)$ has total cardinality
$(|G| - 1)|G|$. -/
@[simp]
theorem card_fullDiffSpectrum (F : G → G) :
    (fullDiffSpectrum F).card = (Nat.card G - 1) * Nat.card G := by
  classical
  unfold fullDiffSpectrum
  let _ := Fintype.ofFinite G
  rw [Multiset.card_map, ← Finset.card_def, Finset.card_product]
  have hfilter : (Finset.univ.filter (· ≠ (0 : G))).card = Fintype.card G - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hfilter, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The multiplicity of $i \in \mathbb{N}$ in $\mathcal{D}(F)$ equals the number of pairs
$(a, b) \in (G \setminus \{0\}) \times G$ with $\delta_F(a, b) = i$. -/
theorem count_fullDiffSpectrum (F : G → G) (i : ℕ) :
    Multiset.count i (fullDiffSpectrum F) =
      Nat.card {p : G × G // p.1 ≠ 0 ∧ diffEntry F p.1 p.2 = i} := by
  classical
  unfold fullDiffSpectrum
  let _ := Fintype.ofFinite G
  rw [Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (((Finset.univ.filter (· ≠ (0 : G))) ×ˢ (Finset.univ : Finset G)).filter
    fun p ↦ i = diffEntry F p.1 p.2).card = _
  congr 1
  ext ⟨a, b⟩
  simp [eq_comm]

end DiffUniformityBounds

section NontrivialFiniteAddGroup

variable {G : Type*} [AddGroup G] [Nontrivial G] [Finite G]

/-- On a nontrivial finite additive group $G$, the differential uniformity satisfies
$1 \le \delta(F)$. -/
theorem one_le_diffUniformity (F : G → G) : 1 ≤ diffUniformity F := by
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  have hne : Nonempty {x : G // discreteDeriv F a x = discreteDeriv F a 0} := ⟨⟨0, rfl⟩⟩
  have hpos : 0 < diffEntry F a (discreteDeriv F a 0) := by
    rw [diffEntry_def]; exact @Nat.card_pos _ hne _
  exact Nat.succ_le_of_lt (hpos.trans_le (diffEntry_le_diffUniformity F ha _))

/-- On a nontrivial finite additive group $G$, there exist $a \neq 0$ and $b \in G$ attaining
$\delta_F(a, b) = \delta(F)$. -/
theorem exists_diffEntry_eq_diffUniformity (F : G → G) :
    ∃ a ≠ 0, ∃ b, diffEntry F a b = diffUniformity F := by
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  exact Nat.sSup_mem (s := {n : ℕ | ∃ a : G, a ≠ 0 ∧ ∃ b : G, diffEntry F a b = n})
    ⟨diffEntry F a 0, a, ha, 0, rfl⟩ (bddAbove_diffEntry_set F)

end NontrivialFiniteAddGroup

section UnitShiftSpectrum

variable {R : Type*} [AddGroupWithOne R]

/-- The $i$-th unit-shift differential frequency
$\omega_i(F) = |\{b \in R : \delta_F(1, b) = i\}|$ of a map $F : R \to R$. -/
@[expose] noncomputable def diffSpectrumFreq (F : R → R) (i : ℕ) : ℕ :=
  Nat.card {b : R // diffEntry F 1 b = i}

/-- Definitional unfolding of `FiniteField.diffSpectrumFreq`. -/
theorem diffSpectrumFreq_def (F : R → R) (i : ℕ) :
    diffSpectrumFreq F i = Nat.card {b : R // diffEntry F 1 b = i} := rfl

/-- The ordered unit-shift differential spectrum
$\mathbb{S}(F) = [\omega_0(F), \omega_1(F), \dots, \omega_{\delta(F)}(F)]$ of length
$\delta(F) + 1$. -/
@[expose] noncomputable def diffSpectrumList (F : R → R) : List ℕ :=
  (List.range (diffUniformity F + 1)).map (diffSpectrumFreq F)

/-- Definitional unfolding of `FiniteField.diffSpectrumList`. -/
theorem diffSpectrumList_def (F : R → R) :
    diffSpectrumList F = (List.range (diffUniformity F + 1)).map (diffSpectrumFreq F) := rfl

/-- The ordered unit-shift differential spectrum list has length $\delta(F) + 1$. -/
@[simp, grind =]
theorem length_diffSpectrumList (F : R → R) :
    (diffSpectrumList F).length = diffUniformity F + 1 := by simp [diffSpectrumList_def]

/-- If $\delta_F(1, b) \le m$ for every $b \in R$, then $\omega_i(F) = 0$ for all $i > m$. -/
theorem diffSpectrumFreq_eq_zero_of_lt {F : R → R} {m : ℕ}
    (hm : ∀ b : R, diffEntry F 1 b ≤ m) {i : ℕ} (hi : m < i) :
    diffSpectrumFreq F i = 0 := by
  rw [diffSpectrumFreq_def]
  have hEmpty : IsEmpty {b : R // diffEntry F 1 b = i} :=
    ⟨fun ⟨b, hb⟩ ↦ (hi.not_ge (hb ▸ hm b)).elim⟩
  exact @Nat.card_of_isEmpty _ hEmpty

private lemma diffSpectrumFreq_eq_card_filter [Fintype R] (F : R → R) (i : ℕ) :
    diffSpectrumFreq F i = (Finset.univ.filter fun b : R ↦ diffEntry F 1 b = i).card := by
  rw [diffSpectrumFreq_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma sum_range_mul_diffSpectrumFreq_eq_sum [Fintype R] (F : R → R) (f : ℕ → ℕ) {m : ℕ}
    (hm : ∀ b : R, diffEntry F 1 b ≤ m) :
    ∑ i ∈ Finset.range (m + 1), f i * diffSpectrumFreq F i =
      ∑ b : R, f (diffEntry F 1 b) := by
  have hterm : ∀ i ∈ Finset.range (m + 1),
      f i * diffSpectrumFreq F i =
        ∑ b ∈ Finset.univ.filter (fun b : R ↦ diffEntry F 1 b = i), f (diffEntry F 1 b) := by
    intro i _
    rw [diffSpectrumFreq_eq_card_filter, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_fiberwise_of_maps_to
    (fun b _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hm b))) _

end UnitShiftSpectrum

section FiniteUnitShiftMoments

variable {R : Type*} [AddGroupWithOne R] [Finite R]

/-- Zeroth-moment identity: if $\delta_F(1, b) \le m$ for all $b \in R$, then
$\sum_{i=0}^m \omega_i(F) = |R|$. -/
theorem sum_range_diffSpectrumFreq {F : R → R} {m : ℕ}
    (hm : ∀ b : R, diffEntry F 1 b ≤ m) :
    ∑ i ∈ Finset.range (m + 1), diffSpectrumFreq F i = Nat.card R := by
  classical
  let _ := Fintype.ofFinite R
  simp_rw [diffSpectrumFreq_eq_card_filter]
  rw [← Finset.card_eq_sum_card_fiberwise (f := diffEntry F 1) (s := Finset.univ)
    (t := Finset.range (m + 1)) (fun b _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hm b)))]
  simp [Nat.card_eq_fintype_card]

/-- First-moment identity: if $\delta_F(1, b) \le m$ for all $b \in R$, then
$\sum_{i=0}^m i\,\omega_i(F) = |R|$. -/
theorem sum_range_mul_diffSpectrumFreq {F : R → R} {m : ℕ}
    (hm : ∀ b : R, diffEntry F 1 b ≤ m) :
    ∑ i ∈ Finset.range (m + 1), i * diffSpectrumFreq F i = Nat.card R := by
  classical
  let _ := Fintype.ofFinite R
  rw [sum_range_mul_diffSpectrumFreq_eq_sum F (fun i ↦ i) hm, ← finsum_eq_sum_of_fintype]
  exact finsum_diffEntry F 1

end FiniteUnitShiftMoments

section NontrivialFiniteRingMoments

variable {R : Type*} [Ring R] [Nontrivial R] [Finite R]

/-- Over a nontrivial finite ring $R$, $\omega_i(F) = 0$ for every $i > \delta(F)$. -/
theorem diffSpectrumFreq_eq_zero_of_gt_diffUniformity {F : R → R} {i : ℕ}
    (hi : diffUniformity F < i) :
    diffSpectrumFreq F i = 0 :=
  diffSpectrumFreq_eq_zero_of_lt (fun b ↦ diffEntry_le_diffUniformity F one_ne_zero b) hi

/-- Over a nontrivial finite ring $R$, $\sum_{i=0}^{\delta(F)} \omega_i(F) = |R|$. -/
theorem sum_diffSpectrumFreq_eq_natCard (F : R → R) :
    ∑ i ∈ Finset.range (diffUniformity F + 1), diffSpectrumFreq F i = Nat.card R :=
  sum_range_diffSpectrumFreq fun b ↦ diffEntry_le_diffUniformity F one_ne_zero b

/-- Over a nontrivial finite ring $R$, $\sum_{i=0}^{\delta(F)} i\,\omega_i(F) = |R|$. -/
theorem sum_mul_diffSpectrumFreq_eq_natCard (F : R → R) :
    ∑ i ∈ Finset.range (diffUniformity F + 1), i * diffSpectrumFreq F i = Nat.card R :=
  sum_range_mul_diffSpectrumFreq fun b ↦ diffEntry_le_diffUniformity F one_ne_zero b

/-- Over a nontrivial finite ring $R$, extending any weighted frequency sum
$\sum_{i=0}^m f(i)\,\omega_i(F)$ beyond $\delta(F)$ leaves its value unchanged whenever
$\delta(F) \le m$. -/
theorem sum_range_f_diffSpectrumFreq_of_ge {F : R → R} (f : ℕ → ℕ) {m : ℕ}
    (hm : diffUniformity F ≤ m) :
    ∑ i ∈ Finset.range (m + 1), f i * diffSpectrumFreq F i =
      ∑ i ∈ Finset.range (diffUniformity F + 1), f i * diffSpectrumFreq F i := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun i _ hi ↦ ?_
  have hgt : diffUniformity F < i := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hi))
  rw [diffSpectrumFreq_eq_zero_of_gt_diffUniformity hgt, mul_zero]

end NontrivialFiniteRingMoments

/-! ### 3. Multiplicatively homogeneous maps, power maps, and the HRS second-moment identity -/

section MulHomogeneousField

variable {K : Type*} [Field K]

/-- A map $F : K \to K$ over a field $K$ is *multiplicatively homogeneous* if for every
$a \in K^\times$ there exists $c \in K^\times$ such that $F(a x) = c F(x)$ for all $x \in K$. -/
@[expose] def IsMulHomogeneous (F : K → K) : Prop :=
  ∀ a : K, a ≠ 0 → ∃ c : K, c ≠ 0 ∧ ∀ x : K, F (a * x) = c * F x

/-- Definitional unfolding of `FiniteField.IsMulHomogeneous`. -/
theorem isMulHomogeneous_def (F : K → K) :
    IsMulHomogeneous F = (∀ a : K, a ≠ 0 → ∃ c : K, c ≠ 0 ∧ ∀ x : K, F (a * x) = c * F x) := rfl

/-- Equivalence characterization of `FiniteField.IsMulHomogeneous`. -/
theorem isMulHomogeneous_iff {F : K → K} :
    IsMulHomogeneous F ↔ ∀ a : K, a ≠ 0 → ∃ c : K, c ≠ 0 ∧ ∀ x : K, F (a * x) = c * F x := Iff.rfl

/-- Every natural-number power map $x \mapsto x^d$ ($d \in \mathbb{N}$) over a field $K$ is
multiplicatively homogeneous with multiplier $c = a^d$. -/
theorem isMulHomogeneous_pow (d : ℕ) : IsMulHomogeneous (fun x : K ↦ x ^ d) := fun a ha ↦
  ⟨a ^ d, pow_ne_zero d ha, fun x ↦ mul_pow a x d⟩

/-- Every integer-exponent power map $x \mapsto x^k$ ($k \in \mathbb{Z}$, under $0^{-1} = 0$) over
a field $K$ is multiplicatively homogeneous with multiplier $c = a^k$. -/
theorem isMulHomogeneous_zpow (k : ℤ) : IsMulHomogeneous (fun x : K ↦ x ^ k) := fun a ha ↦
  ⟨a ^ k, zpow_ne_zero k ha, fun x ↦ mul_zpow a x k⟩

/-- Scaling reduction to the unit direction: if $a, c \in K^\times$ satisfy $F(a x) = c F(x)$ for
all $x \in K$, then $\delta_F(a, b) = \delta_F(1, b / c)$ for every $b \in K$. -/
theorem diffEntry_eq_diffEntry_one_div {F : K → K} {a c : K} (ha : a ≠ 0) (hc : c ≠ 0)
    (hF : ∀ x, F (a * x) = c * F x) (b : K) :
    diffEntry F a b = diffEntry F 1 (b / c) := by
  have hderiv : ∀ u : K, discreteDeriv F a (a * u) = c * discreteDeriv F 1 u := fun u ↦ by
    calc
      discreteDeriv F a (a * u) = F (a * u + a) - F (a * u) := rfl
      _ = F (a * (u + 1)) - F (a * u) := by rw [mul_add, mul_one]
      _ = c * F (u + 1) - c * F u := by rw [hF (u + 1), hF u]
      _ = c * discreteDeriv F 1 u := (mul_sub c (F (u + 1)) (F u)).symm
  rw [diffEntry_def, diffEntry_def]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨a⁻¹ * x.val, ?_⟩
      invFun := fun u ↦ ⟨a * u.val, ?_⟩
      left_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left₀ ha x.val)
      right_inv := fun u ↦ Subtype.ext (inv_mul_cancel_left₀ ha u.val) }
  · have hx : discreteDeriv F a (a * (a⁻¹ * x.val)) = b := by
      rw [mul_inv_cancel_left₀ ha]
      exact x.property
    rw [hderiv] at hx
    exact eq_div_iff hc |>.mpr (mul_comm c _ ▸ hx)
  · rw [hderiv, u.property, mul_div_cancel₀ b hc]

/-- Scaling reduction for natural-number power maps:
$\delta_{x \mapsto x^d}(a, b) = \delta_{x \mapsto x^d}(1, b / a^d)$ for $a \in K^\times$. -/
theorem diffEntry_pow_eq_one {d : ℕ} {a : K} (ha : a ≠ 0) (b : K) :
    diffEntry (fun x : K ↦ x ^ d) a b = diffEntry (fun x : K ↦ x ^ d) 1 (b / a ^ d) :=
  diffEntry_eq_diffEntry_one_div ha (pow_ne_zero d ha) (fun x ↦ mul_pow a x d) b

/-- Scaling reduction for integer-exponent power maps:
$\delta_{x \mapsto x^k}(a, b) = \delta_{x \mapsto x^k}(1, b / a^k)$ for $a \in K^\times$. -/
theorem diffEntry_zpow_eq_one {k : ℤ} {a : K} (ha : a ≠ 0) (b : K) :
    diffEntry (fun x : K ↦ x ^ k) a b = diffEntry (fun x : K ↦ x ^ k) 1 (b / a ^ k) :=
  diffEntry_eq_diffEntry_one_div ha (zpow_ne_zero k ha) (fun x ↦ mul_zpow a x k) b

/-- For a multiplicatively homogeneous map $F : K \to K$ over a field $K$, the differential
uniformity coincides with the supremum along the unit direction $a = 1$. -/
theorem diffUniformity_eq_sSup_one {F : K → K} (hF : IsMulHomogeneous F) :
    diffUniformity F = sSup (Set.range (diffEntry F 1)) := by
  rw [diffUniformity_def]; congr 1; ext n; constructor
  · rintro ⟨a, ha, b, rfl⟩
    obtain ⟨c, hc, hFc⟩ := hF a ha
    exact ⟨b / c, (diffEntry_eq_diffEntry_one_div ha hc hFc b).symm⟩
  · rintro ⟨b, rfl⟩; exact ⟨1, one_ne_zero, b, rfl⟩

end MulHomogeneousField

section MulHomogeneousFiniteField

variable {K : Type*} [Field K] [Finite K]

/-- For a multiplicatively homogeneous map $F : K \to K$ on a finite field $K$,
$\delta(F) \le m$ if and only if $\delta_F(1, b) \le m$ for every $b \in K$. -/
theorem diffUniformity_le_iff_one {F : K → K} (hF : IsMulHomogeneous F) {m : ℕ} :
    diffUniformity F ≤ m ↔ ∀ b : K, diffEntry F 1 b ≤ m :=
  ⟨fun hm b ↦ (diffEntry_le_diffUniformity F one_ne_zero b).trans hm, fun hm ↦ by
    rw [diffUniformity_eq_sSup_one hF]; exact csSup_le' fun _ ⟨b, hb⟩ ↦ hb ▸ hm b⟩

/-- For a multiplicatively homogeneous map $F : K \to K$ on a finite field $K$, there exists
$b \in K$ attaining $\delta_F(1, b) = \delta(F)$. -/
theorem exists_diffEntry_one_eq_diffUniformity {F : K → K} (hF : IsMulHomogeneous F) :
    ∃ b : K, diffEntry F 1 b = diffUniformity F := by
  obtain ⟨a, ha, b, hab⟩ := exists_diffEntry_eq_diffUniformity F
  obtain ⟨c, hc, hFc⟩ := hF a ha
  exact ⟨b / c, (diffEntry_eq_diffEntry_one_div ha hc hFc b).symm.trans hab⟩

/-- For a multiplicatively homogeneous map $F : K \to K$ on a finite field $K$, the top frequency
satisfies $1 \le \omega_{\delta(F)}(F)$. -/
theorem one_le_diffSpectrumFreq_diffUniformity {F : K → K} (hF : IsMulHomogeneous F) :
    1 ≤ diffSpectrumFreq F (diffUniformity F) := by
  obtain ⟨b, hb⟩ := exists_diffEntry_one_eq_diffUniformity hF
  have hne : Nonempty {b' : K // diffEntry F 1 b' = diffUniformity F} := ⟨⟨b, hb⟩⟩
  rw [diffSpectrumFreq_def]
  exact Nat.succ_le_of_lt (@Nat.card_pos _ hne _)

/-- Characterization of $\delta(F) = \delta$ for a multiplicatively homogeneous map $F : K \to K$
on a finite field $K$ in terms of the unit-shift frequencies $\omega_i(F)$. -/
theorem diffUniformity_eq_iff_of_isMulHomogeneous {F : K → K} (hF : IsMulHomogeneous F) {δ : ℕ} :
    diffUniformity F = δ ↔ diffSpectrumFreq F δ ≠ 0 ∧ ∀ i > δ, diffSpectrumFreq F i = 0 := by
  constructor
  · rintro rfl
    exact ⟨Nat.pos_iff_ne_zero.mp (one_le_diffSpectrumFreq_diffUniformity hF),
      fun i hi ↦ diffSpectrumFreq_eq_zero_of_gt_diffUniformity hi⟩
  · rintro ⟨hne, hzero⟩
    apply le_antisymm
    · by_contra! hlt
      exact absurd (hzero (diffUniformity F) hlt)
        (Nat.pos_iff_ne_zero.mp (one_le_diffSpectrumFreq_diffUniformity hF))
    · rw [diffSpectrumFreq_def] at hne
      have hnonempty : Nonempty {b : K // diffEntry F 1 b = δ} :=
        not_isEmpty_iff.mp fun hE ↦ hne (@Nat.card_of_isEmpty _ hE)
      obtain ⟨⟨b, rfl⟩⟩ := hnonempty
      exact diffEntry_le_diffUniformity F one_ne_zero b

/-- For a multiplicatively homogeneous map $F : K \to K$ on a finite field $K$, the multiplicity
of $i \in \mathbb{N}$ in the full differential spectrum $\mathcal{D}(F)$ equals
$(|K| - 1)\,\omega_i(F)$. -/
theorem count_fullDiffSpectrum_eq {F : K → K} (hF : IsMulHomogeneous F) (i : ℕ) :
    Multiset.count i (fullDiffSpectrum F) = (Nat.card K - 1) * diffSpectrumFreq F i := by
  rw [count_fullDiffSpectrum, diffSpectrumFreq_def]
  have hcard_nz : Nat.card {a : K // a ≠ 0} = Nat.card K - 1 := by
    classical
    let _ := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← hcard_nz, ← Nat.card_prod]
  let cOf : {a : K // a ≠ 0} → K := fun a ↦ (hF a.val a.property).choose
  have hcOf_ne : ∀ a : {a : K // a ≠ 0}, cOf a ≠ 0 := fun a ↦ (hF a.val a.property).choose_spec.1
  have hcOf_eq : ∀ (a : {a : K // a ≠ 0}) (x : K), F (a.val * x) = cOf a * F x :=
    fun a ↦ (hF a.val a.property).choose_spec.2
  refine Nat.card_congr
    { toFun := fun p ↦
        let a : {a : K // a ≠ 0} := ⟨p.val.1, p.property.1⟩
        (a, ⟨p.val.2 / cOf a, ?_⟩)
      invFun := fun q ↦ ⟨(q.1.val, q.2.val * cOf q.1), q.1.property, ?_⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (div_mul_cancel₀ p.val.2 (hcOf_ne _)))
      right_inv := fun q ↦ Prod.ext (Subtype.ext rfl)
        (Subtype.ext (mul_div_cancel_right₀ q.2.val (hcOf_ne q.1))) }
  · let a : {a : K // a ≠ 0} := ⟨p.val.1, p.property.1⟩
    rw [← diffEntry_eq_diffEntry_one_div a.property (hcOf_ne a) (hcOf_eq a) p.val.2]
    exact p.property.2
  · rw [diffEntry_eq_diffEntry_one_div q.1.property (hcOf_ne q.1) (hcOf_eq q.1),
      mul_div_cancel_right₀ q.2.val (hcOf_ne q.1)]
    exact q.2.property

end MulHomogeneousFiniteField

/-! ### 4. Alternating difference system and the Helleseth–Rong–Sandberg identity -/

section AlternatingDiffAddGroup

variable {R : Type*} [AddGroup R]

/-- The four-variable alternating difference solution set
$\mathcal{M}(F) = \{x \in R^4 : x_0 - x_1 + x_2 - x_3 = 0 \text{ and }
F(x_0) - F(x_1) + F(x_2) - F(x_3) = 0\}$. -/
@[expose] def alternatingDiffSet (F : R → R) : Set (Fin 4 → R) :=
  {x | x 0 - x 1 + x 2 - x 3 = 0 ∧ F (x 0) - F (x 1) + F (x 2) - F (x 3) = 0}

/-- Definitional unfolding of `FiniteField.alternatingDiffSet`. -/
theorem alternatingDiffSet_def (F : R → R) :
    alternatingDiffSet F =
      {x | x 0 - x 1 + x 2 - x 3 = 0 ∧ F (x 0) - F (x 1) + F (x 2) - F (x 3) = 0} := rfl

/-- Membership characterization for `FiniteField.alternatingDiffSet`. -/
@[simp, grind =]
theorem mem_alternatingDiffSet {F : R → R} {x : Fin 4 → R} :
    x ∈ alternatingDiffSet F ↔
      x 0 - x 1 + x 2 - x 3 = 0 ∧ F (x 0) - F (x 1) + F (x 2) - F (x 3) = 0 := Iff.rfl

/-- The cardinality $M(F) = |\mathcal{M}(F)|$ of the four-variable alternating difference solution
set of $F : R \to R$. -/
@[expose] noncomputable def alternatingDiffCount (F : R → R) : ℕ := Nat.card (alternatingDiffSet F)

/-- Definitional unfolding of `FiniteField.alternatingDiffCount`. -/
theorem alternatingDiffCount_def (F : R → R) :
    alternatingDiffCount F = Nat.card (alternatingDiffSet F) := rfl

/-- Identification of `FiniteField.alternatingDiffCount` with the cardinality of the corresponding
four-tuple subtype in $R \times R \times R \times R$. -/
theorem alternatingDiffCount_eq_natCard_prod (F : R → R) :
    alternatingDiffCount F =
      Nat.card {x : R × R × R × R //
        x.1 - x.2.1 + x.2.2.1 - x.2.2.2 = 0 ∧
          F x.1 - F x.2.1 + F x.2.2.1 - F x.2.2.2 = 0} := by
  rw [alternatingDiffCount_def]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨(x.val 0, x.val 1, x.val 2, x.val 3), x.property⟩
      invFun := fun y ↦
        ⟨fun i ↦ match i with
          | ⟨0, _⟩ => y.val.1
          | ⟨1, _⟩ => y.val.2.1
          | ⟨2, _⟩ => y.val.2.2.1
          | ⟨3, _⟩ => y.val.2.2.2, y.property⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun y ↦ Subtype.ext rfl }

end AlternatingDiffAddGroup

section AlternatingDiffAddCommGroup

variable {G : Type*} [AddCommGroup G]

private def alternatingDiffEquivTriples (F : G → G) :
    alternatingDiffSet F ≃
      {t : G × G × G // discreteDeriv F t.1 t.2.1 = discreteDeriv F t.1 t.2.2} where
  toFun x := ⟨(x.val 1 - x.val 0, x.val 0, x.val 3), by
    have hx1 : x.val 0 - x.val 1 + x.val 2 - x.val 3 = 0 := x.property.1
    have hx2 : F (x.val 0) - F (x.val 1) + F (x.val 2) - F (x.val 3) = 0 := x.property.2
    have h01 : x.val 0 + (x.val 1 - x.val 0) = x.val 1 := by abel
    have h32 : x.val 3 + (x.val 1 - x.val 0) = x.val 2 := by
      calc
        x.val 3 + (x.val 1 - x.val 0) = x.val 2 - (x.val 0 - x.val 1 + x.val 2 - x.val 3) := by abel
        _ = x.val 2 := by rw [hx1, sub_zero]
    rw [discreteDeriv_def, discreteDeriv_def, h01, h32]
    calc
      F (x.val 1) - F (x.val 0)
        = (F (x.val 2) - F (x.val 3)) - (F (x.val 0) - F (x.val 1) + F (x.val 2) - F (x.val 3)) :=
          by
          abel
      _ = F (x.val 2) - F (x.val 3) := by rw [hx2, sub_zero]⟩
  invFun t :=
    ⟨fun i ↦ match i with
      | ⟨0, _⟩ => t.val.2.1
      | ⟨1, _⟩ => t.val.2.1 + t.val.1
      | ⟨2, _⟩ => t.val.2.2 + t.val.1
      | ⟨3, _⟩ => t.val.2.2,
      by
        refine ⟨by dsimp; abel, ?_⟩
        dsimp
        have ht : F (t.val.2.1 + t.val.1) - F t.val.2.1 = F (t.val.2.2 + t.val.1) - F t.val.2.2 :=
          t.property
        calc
          F t.val.2.1 - F (t.val.2.1 + t.val.1) + F (t.val.2.2 + t.val.1) - F t.val.2.2
            = (F (t.val.2.2 + t.val.1) - F t.val.2.2) - (F (t.val.2.1 + t.val.1) - F t.val.2.1) :=
              by
              abel
          _ = 0 := sub_eq_zero.mpr ht.symm⟩
  left_inv x := Subtype.ext <| funext fun i ↦ by
    have hx1 : x.val 0 - x.val 1 + x.val 2 - x.val 3 = 0 := x.property.1
    fin_cases i
    · rfl
    · dsimp; abel
    · dsimp
      calc
        x.val 3 + (x.val 1 - x.val 0) = x.val 2 - (x.val 0 - x.val 1 + x.val 2 - x.val 3) := by abel
        _ = x.val 2 := by rw [hx1, sub_zero]
    · rfl
  right_inv t := Subtype.ext <| Prod.ext (by dsimp; abel) (Prod.ext rfl rfl)

private def triplesEquivSigmaFibers (F : G → G) :
    {t : G × G × G // discreteDeriv F t.1 t.2.1 = discreteDeriv F t.1 t.2.2} ≃
      Σ (a : G) (b : G), {u : G // discreteDeriv F a u = b} ×
        {v : G // discreteDeriv F a v = b} where
  toFun t := ⟨t.val.1, discreteDeriv F t.val.1 t.val.2.1, (⟨t.val.2.1, rfl⟩, ⟨t.val.2.2,
    t.property.symm⟩)⟩
  invFun s := ⟨(s.1, s.2.2.1.val, s.2.2.2.val), s.2.2.1.property.trans s.2.2.2.property.symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨a, b, (⟨u, hu⟩, ⟨v, hv⟩)⟩ ↦ by subst hu; rfl

private lemma alternatingDiffCount_eq_sum_sq [Fintype G] (F : G → G) :
    alternatingDiffCount F = ∑ a : G, ∑ b : G, diffEntry F a b ^ 2 := by
  classical
  rw [alternatingDiffCount_def,
    Nat.card_congr ((alternatingDiffEquivTriples F).trans (triplesEquivSigmaFibers F)),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← diffEntry_def, sq]

end AlternatingDiffAddCommGroup

section AlternatingDiffFiniteAddCommGroup

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- On any finite commutative additive group $G$, the trivial shift $a = 0$ contributes $|G|^2$
alternating difference solutions, so $|G|^2 \le M(F)$. -/
theorem natCard_sq_le_alternatingDiffCount (F : G → G) :
    Nat.card G ^ 2 ≤ alternatingDiffCount F := by
  classical
  let _ := Fintype.ofFinite G
  rw [alternatingDiffCount_eq_sum_sq F]
  calc
    Nat.card G ^ 2 = diffEntry F 0 0 ^ 2 := by rw [diffEntry_zero_zero]
    _ ≤ ∑ b : G, diffEntry F 0 b ^ 2 :=
      Finset.single_le_sum (f := fun b : G ↦ diffEntry F 0 b ^ 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    _ ≤ ∑ a : G, ∑ b : G, diffEntry F a b ^ 2 :=
      Finset.single_le_sum (f := fun a : G ↦ ∑ b : G, diffEntry F a b ^ 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)

end AlternatingDiffFiniteAddCommGroup

section HRSSecondMoment

variable {K : Type*} [Field K] [Finite K]

/-- **Helleseth–Rong–Sandberg Second-Moment Identity** (additive form): for a multiplicatively
homogeneous map $F : K \to K$ on a finite field $K$ of cardinality $q = |K|$,
$M(F) = q^2 + (q - 1) \sum_{i=0}^{\delta(F)} i^2\,\omega_i(F)$. -/
theorem alternatingDiffCount_eq_add_mul_sum_sq {F : K → K} (hF : IsMulHomogeneous F) :
    alternatingDiffCount F =
      Nat.card K ^ 2 +
        (Nat.card K - 1) *
          ∑ i ∈ Finset.range (diffUniformity F + 1), i ^ 2 * diffSpectrumFreq F i := by
  classical
  let _ := Fintype.ofFinite K
  rw [alternatingDiffCount_eq_sum_sq F, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  -- Step 1: Evaluate the trivial-shift (`a = 0`) contribution.
  have hzero : ∑ b : K, diffEntry F 0 b ^ 2 = Nat.card K ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), diffEntry_zero_zero]
    have herase : ∑ b ∈ Finset.univ.erase (0 : K), diffEntry F 0 b ^ 2 = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rw [diffEntry_zero_of_ne_zero F (Finset.ne_of_mem_erase hb), zero_pow (by decide)]
    rw [herase, add_zero]
  -- Step 2: Group the unit-shift (`a = 1`) square sum by frequency level sets.
  have hunit : ∑ b : K, diffEntry F 1 b ^ 2 =
      ∑ i ∈ Finset.range (diffUniformity F + 1), i ^ 2 * diffSpectrumFreq F i :=
    (sum_range_mul_diffSpectrumFreq_eq_sum F (· ^ 2)
      fun b ↦ diffEntry_le_diffUniformity F one_ne_zero b).symm
  -- Step 3: Permute each nonzero-shift (`a ≠ 0`) row onto the unit shift by homogeneity.
  have hrow : ∀ a ∈ Finset.univ.erase (0 : K),
      ∑ b : K, diffEntry F a b ^ 2 =
        ∑ i ∈ Finset.range (diffUniformity F + 1), i ^ 2 * diffSpectrumFreq F i := by
    intro a ha
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    obtain ⟨c, hc, hFc⟩ := hF a ha0
    rw [← hunit]
    simp_rw [diffEntry_eq_diffEntry_one_div ha0 hc hFc]
    exact Equiv.sum_comp (Equiv.divRight₀ c hc) fun b ↦ diffEntry F 1 b ^ 2
  rw [hzero, Finset.sum_congr rfl hrow, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul]

/-- **Helleseth–Rong–Sandberg Second-Moment Identity** (subtractive form): for a multiplicatively
homogeneous map $F : K \to K$ on a finite field $K$ of cardinality $q = |K|$,
$(q - 1) \sum_{i=0}^{\delta(F)} i^2\,\omega_i(F) = M(F) - q^2$. -/
theorem mul_sum_sq_mul_diffSpectrumFreq {F : K → K} (hF : IsMulHomogeneous F) :
    (Nat.card K - 1) * ∑ i ∈ Finset.range (diffUniformity F + 1), i ^ 2 * diffSpectrumFreq F i =
      alternatingDiffCount F - Nat.card K ^ 2 := by
  rw [alternatingDiffCount_eq_add_mul_sum_sq hF, Nat.add_sub_cancel_left]

/-- **Helleseth–Rong–Sandberg Second-Moment Identity** ($\mathbb{Q}$-division form): for a
multiplicatively homogeneous map $F : K \to K$ on a finite field $K$ of cardinality $q = |K|$,
$\sum_{i=0}^{\delta(F)} i^2\,\omega_i(F) = (M(F) - q^2) / (q - 1)$ in $\mathbb{Q}$. -/
theorem sum_sq_mul_diffSpectrumFreq_rat {F : K → K} (hF : IsMulHomogeneous F) :
    ((∑ i ∈ Finset.range (diffUniformity F + 1), i ^ 2 * diffSpectrumFreq F i : ℕ) : ℚ) =
      ((alternatingDiffCount F : ℚ) - (Nat.card K : ℚ) ^ 2) / ((Nat.card K : ℚ) - 1) := by
  have hcard : 2 ≤ Nat.card K := Finite.one_lt_card
  have hq1 : ((Nat.card K : ℚ) - 1) ≠ 0 := by
    have hq2 : (2 : ℚ) ≤ (Nat.card K : ℚ) := by exact_mod_cast hcard
    linarith
  rw [eq_div_iff hq1, mul_comm]
  have hnat := mul_sum_sq_mul_diffSpectrumFreq hF
  have hcast := congrArg (Nat.cast : ℕ → ℚ) hnat
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Nat.card K), Nat.cast_one,
    Nat.cast_sub (natCard_sq_le_alternatingDiffCount F), Nat.cast_pow] at hcast
  exact hcast

end HRSSecondMoment

/-! ### 5. Concrete examples over `ZMod 5` -/

section Examples

/-- Primality instance equipping `ZMod 5` with its finite-field structure. -/
local instance instFactPrimeFiveDefs : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma diffEntry_sq_zmod_five_one (b : ZMod 5) :
    diffEntry (fun x : ZMod 5 ↦ x ^ 2) 1 b = 1 := by
  rw [diffEntry_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfin : (Finset.univ.filter fun x : ZMod 5 ↦
      discreteDeriv (fun x : ZMod 5 ↦ x ^ 2) 1 x = b) = {3 * (b - 1)} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, discreteDeriv_apply]
    have h6 : (6 : ZMod 5) = 1 := by decide
    constructor
    · intro h
      have h2x : 2 * x = b - 1 := by
        calc
          2 * x = ((x + 1) ^ 2 - x ^ 2) - 1 := by ring
          _ = b - 1 := by rw [h]
      calc
        x = (6 : ZMod 5) * x := by rw [h6, one_mul]
        _ = 3 * (2 * x) := by ring
        _ = 3 * (b - 1) := by rw [h2x]
    · rintro rfl
      calc
        (3 * (b - 1) + 1) ^ 2 - (3 * (b - 1)) ^ 2
          = (6 : ZMod 5) * (b - 1) + 1 := by ring
        _ = b := by rw [h6]; ring
  rw [hfin, Finset.card_singleton]

/-- On `ZMod 5`, the squaring map $x \mapsto x^2$ is planar ($1$-uniform):
$\delta(x \mapsto x^2) = 1$. -/
theorem diffUniformity_sq_zmod_five : diffUniformity (fun x : ZMod 5 ↦ x ^ 2) = 1 :=
  le_antisymm
    ((diffUniformity_le_iff_one (isMulHomogeneous_pow 2)).mpr
      fun b ↦ (diffEntry_sq_zmod_five_one b).le)
    (one_le_diffUniformity _)

/-- On `ZMod 5`, the ordered unit-shift differential spectrum of $x \mapsto x^2$ is $[0, 5]$. -/
theorem diffSpectrumList_sq_zmod_five : diffSpectrumList (fun x : ZMod 5 ↦ x ^ 2) = [0, 5] := by
  have h0 : diffSpectrumFreq (fun x : ZMod 5 ↦ x ^ 2) 0 = 0 := by
    rw [diffSpectrumFreq_def]
    have hEmpty : IsEmpty {b : ZMod 5 // diffEntry (fun x : ZMod 5 ↦ x ^ 2) 1 b = 0} :=
      ⟨fun ⟨b, hb⟩ ↦ by rw [diffEntry_sq_zmod_five_one] at hb; exact Nat.one_ne_zero hb⟩
    exact @Nat.card_of_isEmpty _ hEmpty
  have h1 : diffSpectrumFreq (fun x : ZMod 5 ↦ x ^ 2) 1 = 5 := by
    rw [diffSpectrumFreq_def,
      Nat.card_congr (Equiv.subtypeUnivEquiv diffEntry_sq_zmod_five_one), Nat.card_zmod]
  rw [diffSpectrumList_def, diffUniformity_sq_zmod_five]
  simp [List.range_succ, h0, h1]

/-- On `ZMod 5`, the integer-power map $x \mapsto x^{-2}$ (under $0^{-1} = 0$) is planar:
$\delta(x \mapsto x^{-2}) = 1$. -/
theorem diffUniformity_zpow_neg_two_zmod_five :
    diffUniformity (fun x : ZMod 5 ↦ x ^ (-2 : ℤ)) = 1 := by
  have h4 : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have hfun : (fun x : ZMod 5 ↦ x ^ (-2 : ℤ)) = (fun x : ZMod 5 ↦ x ^ 2) := by
    funext x
    rw [zpow_neg, zpow_ofNat]
    fin_cases x
    · change (0 ^ 2 : ZMod 5)⁻¹ = 0 ^ 2; rw [zero_pow (by decide), inv_zero]
    · change (1 ^ 2 : ZMod 5)⁻¹ = 1 ^ 2; rw [one_pow, inv_one]
    · change (2 ^ 2 : ZMod 5)⁻¹ = 2 ^ 2; rw [show (2 ^ 2 : ZMod 5) = 4 by decide, h4]
    · change (3 ^ 2 : ZMod 5)⁻¹ = 3 ^ 2; rw [show (3 ^ 2 : ZMod 5) = 4 by decide, h4]
    · change (4 ^ 2 : ZMod 5)⁻¹ = 4 ^ 2; rw [show (4 ^ 2 : ZMod 5) = 1 by decide, inv_one]
  rw [hfun]
  exact diffUniformity_sq_zmod_five

/-- On `ZMod 5`, for $F(x) = x^2$, the alternating difference system has
$M(F) = 5^2 + (5 - 1)(0^2 \cdot 0 + 1^2 \cdot 5) = 45$ solutions. -/
theorem alternatingDiffCount_sq_zmod_five :
    alternatingDiffCount (fun x : ZMod 5 ↦ x ^ 2) = 45 := by
  have h1 : diffSpectrumFreq (fun x : ZMod 5 ↦ x ^ 2) 1 = 5 := by
    rw [diffSpectrumFreq_def,
      Nat.card_congr (Equiv.subtypeUnivEquiv diffEntry_sq_zmod_five_one), Nat.card_zmod]
  rw [alternatingDiffCount_eq_add_mul_sum_sq (isMulHomogeneous_pow 2), diffUniformity_sq_zmod_five,
    Nat.card_zmod]
  simp [Finset.sum_range_succ, h1]

end Examples

end FiniteField
