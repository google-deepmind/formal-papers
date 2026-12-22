module

public import PaperLib.Combinatorics.Additive.RuzsaDistance
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.GroupTheory.QuotientGroup.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.SourceCoding
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Entropic Ruzsa Distance, Entropic Doubling, and Energy–Entropy–Doubling Bounds
This module develops finite-support discrete Shannon entropy, discrete Kullback–Leibler divergence,
entropic Ruzsa distance, maximal entropic Ruzsa distance, and entropic doubling for finitely
supported probability mass functions on arbitrary (not necessarily finite) abelian groups, following
Ruzsa, Tao, and Green–Manners–Tao.

## Main declarations

- `PMF.uniformFinset`, `PMF.addConv`, `PMF.subConv`, `PMF.addConv_assoc`,
  `PMF.addConv_eq_subConv_of_add_self_eq_zero`: uniform probability mass functions on nonempty
  finsets and independent additive/difference convolutions on arbitrary groups.
- `InformationTheory.pmfEntropy`, `InformationTheory.pmfEntropy_eq_sum_finset`,
  `InformationTheory.pmfEntropy_le_log_card`, `InformationTheory.exists_exp_neg_pmfEntropy_le`,
  `InformationTheory.pmfEntropy_uniformFinset`, `InformationTheory.pmfEntropy_map_equiv`,
  `InformationTheory.pmfEntropy_map_of_injOn`, `InformationTheory.pmfEntropy_grouping`,
  `InformationTheory.pmfEntropy_map_le`, `InformationTheory.pmfEntropy_prod`,
  `InformationTheory.pmfEntropy_submodularity`, `InformationTheory.pmfEntropy_submodularity_of_eq`,
  `InformationTheory.pmfEntropy_le_add_map_fst_snd`.
- `InformationTheory.pmfKLDiv`, `InformationTheory.pmfKLDiv_eq_sum_finset`,
  `InformationTheory.pmfKLDiv_uniformFinset`,
  `InformationTheory.sum_abs_sub_le_sqrt_two_mul_pmfKLDiv`,
  `InformationTheory.sum_mul_pmfKLDiv_sub_eq`,
  `InformationTheory.pmfEntropy_subConv_sub_le_sum_mul_pmfKLDiv`,
  `InformationTheory.pmfEntropy_subConv_sub_eq_sum_mul_pmfKLDiv`.
- `InformationTheory.entropicRuzsaDist`, `InformationTheory.entropicDoubling`,
  `InformationTheory.entropicDoublingFinset`, `InformationTheory.maxEntropicRuzsaDist`,
  `InformationTheory.entropicDoubling_eq_exp_entropicRuzsaDist_neg`,
  `InformationTheory.entropicRuzsaDist_comm`, `InformationTheory.entropicRuzsaDist_map_add_right`,
  `InformationTheory.entropicRuzsaDist_map_neg`, `InformationTheory.entropicRuzsaDist_map_addEquiv`,
  `InformationTheory.abs_pmfEntropy_sub_le_two_mul_entropicRuzsaDist`,
  `InformationTheory.entropicRuzsaDist_nonneg`, `InformationTheory.maxEntropicRuzsaDist_le_add`,
  `InformationTheory.entropicRuzsaDist_triangle`,
  `InformationTheory.maxEntropicRuzsaDist_le_three_mul`,
  `InformationTheory.entropicRuzsaDist_addConv_sub_le`.
- `InformationTheory.subConv_uniformFinset_subgroup`,
  `InformationTheory.addConv_uniformFinset_subgroup`,
  `InformationTheory.pmfEntropy_addConv_uniformOfSubgroup`,
  `InformationTheory.entropicRuzsaDist_uniformOfSubgroup`,
  `InformationTheory.pmfEntropy_quotient_le_two_mul_entropicRuzsaDist_subgroup`,
  `InformationTheory.entropicRuzsaDist_uniformOfSubgroup_self`,
  `InformationTheory.maxEntropicRuzsaDist_uniformOfSubgroup`.
- `InformationTheory.card_cube_div_addEnergy_le_entropicDoublingFinset`,
  `InformationTheory.entropicDoublingFinset_le_addConst`,
  `InformationTheory.entropicRuzsaDist_uniformFinset_le_addRuzsaDist`,
  `InformationTheory.entropicDoublingFinset_singleton_zero_int`,
  `InformationTheory.entropicRuzsaDist_pair_int_pos`.

## References

* Ben Green, Freddie Manners, Terence Tao, *Sumsets and entropy revisited*, arXiv:2306.13403
  (2023) (source licensed under CC BY 4.0). -/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset MeasureTheory Set

namespace PMF

section UniformAndProd

variable {α β γ δ : Type*}

/-- Uniform probability mass function on a nonempty finset `s : Finset α`, assigning mass `(#s)⁻¹`
to every element of `s` and `0` outside `s`. -/
@[expose] def uniformFinset (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset ((s : Set α).indicator fun _ ↦ (#s : ℝ≥0∞)⁻¹) s
    (by
      rw [Finset.sum_congr rfl fun a ha ↦ Set.indicator_of_mem (Finset.mem_coe.mpr ha) _,
        Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _)])
    (fun a ha ↦ Set.indicator_of_notMem (by simpa using ha) _)

/-- Definitional unfolding of `PMF.uniformFinset`. -/
lemma uniformFinset_def (s : Finset α) (hs : s.Nonempty) :
    (uniformFinset s hs : α → ℝ≥0∞) = (s : Set α).indicator fun _ ↦ (#s : ℝ≥0∞)⁻¹ := rfl

/-- Pointwise evaluation of `PMF.uniformFinset`. -/
@[simp, grind =] lemma uniformFinset_apply (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformFinset s hs a = (s : Set α).indicator (fun _ ↦ (#s : ℝ≥0∞)⁻¹) a := rfl

/-- On elements `a ∈ s`, `PMF.uniformFinset s hs` assigns mass `(#s)⁻¹`. -/
lemma uniformFinset_apply_of_mem {s : Finset α} (hs : s.Nonempty) {a : α} (ha : a ∈ s) :
    uniformFinset s hs a = (#s : ℝ≥0∞)⁻¹ := by simp [ha]

/-- Outside `s`, `PMF.uniformFinset s hs` vanishes. -/
lemma uniformFinset_apply_of_notMem {s : Finset α} (hs : s.Nonempty) {a : α} (ha : a ∉ s) :
    uniformFinset s hs a = 0 := by simp [ha]

/-- The support of `PMF.uniformFinset s hs` is `(s : Set α)`. -/
@[simp] lemma support_uniformFinset (s : Finset α) (hs : s.Nonempty) :
    (uniformFinset s hs).support = (s : Set α) := by
  ext a; simp only [PMF.mem_support_iff, uniformFinset_apply, Finset.mem_coe]
  by_cases ha : a ∈ s <;> simp [ha, ENNReal.natCast_ne_top]

/-- The uniform probability mass function on a finset has finite support. -/
lemma finite_support_uniformFinset (s : Finset α) (hs : s.Nonempty) :
    (uniformFinset s hs).support.Finite := by rw [support_uniformFinset]; exact s.finite_toSet

/-- The uniform probability mass function on a singleton `{a}` is `PMF.pure a`. -/
@[simp] lemma uniformFinset_singleton (a : α) :
    uniformFinset ({a} : Finset α) (Finset.singleton_nonempty a) = PMF.pure a := by
  ext x; by_cases hxa : x = a
  · subst hxa; simp
  · simp [PMF.pure_apply, hxa]

/-- Independent products commute with componentwise pushforwards. -/
lemma prod_map (p : PMF α) (q : PMF β) (f : α → γ) (g : β → δ) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  classical
  ext ⟨c, d⟩
  rw [PMF.map_apply, PMF.prod_apply, PMF.map_apply, PMF.map_apply, _root_.tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a ↦ ?_; rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  by_cases hfc : c = f a <;> by_cases hgd : d = g b <;> simp [hfc, hgd]

/-- First marginal of an independent product `p.prod q` is `p`. -/
lemma prod_map_fst (p : PMF α) (q : PMF β) : (p.prod q).map Prod.fst = p := by
  ext x; rw [PMF.map_fst_apply]; simp [ENNReal.tsum_mul_left, q.tsum_coe]

/-- Second marginal of an independent product `p.prod q` is `q`. -/
lemma prod_map_snd (p : PMF α) (q : PMF β) : (p.prod q).map Prod.snd = q := by
  ext y; rw [PMF.map_snd_apply]; simp [ENNReal.tsum_mul_right, p.tsum_coe]

/-- Swapping coordinates of an independent product swaps the factors. -/
lemma prod_comm (p : PMF α) (q : PMF β) : (p.prod q).map Prod.swap = q.prod p := by
  classical
  ext ⟨y, x⟩
  rw [PMF.map_apply, PMF.prod_apply, tsum_eq_single (x, y) fun z hz ↦ by
      simp [show (y, x) ≠ z.swap from fun h ↦ hz (by cases z; cases h; rfl)]]
  simp [mul_comm]

private lemma prod_assoc (p : PMF α) (q : PMF β) (r : PMF γ) :
    ((p.prod q).prod r).map (Equiv.prodAssoc α β γ) = p.prod (q.prod r) := by
  classical
  ext ⟨x, y, z⟩
  rw [PMF.map_apply, tsum_eq_single ((x, y), z) fun w hw ↦ by
    rw [ite_eq_right]; intro h; exact hw (by rcases w with ⟨⟨a, b⟩, c⟩; cases h; rfl)]
  simp [PMF.prod_apply, mul_assoc]

/-- Any coupling of two finitely supported `PMF`s has finite support. -/
lemma finite_support_of_map_fst_snd {π : PMF (α × β)}
    (h₁ : (π.map Prod.fst).support.Finite) (h₂ : (π.map Prod.snd).support.Finite) :
    π.support.Finite :=
  (h₁.prod h₂).subset fun ⟨x, y⟩ hxy ↦
    ⟨(PMF.mem_support_map_iff Prod.fst π x).2 ⟨(x, y), hxy, rfl⟩,
      (PMF.mem_support_map_iff Prod.snd π y).2 ⟨(x, y), hxy, rfl⟩⟩

end UniformAndProd

section Convolution

variable {G H : Type*}

/-- Independent additive convolution `X + Y` of two `PMF`s on an additive magma `G`. -/
@[expose] def addConv [Add G] (p q : PMF G) : PMF G := (p.prod q).map fun xy ↦ xy.1 + xy.2

/-- Definitional unfolding of `PMF.addConv`. -/
lemma addConv_def [Add G] (p q : PMF G) :
    p.addConv q = (p.prod q).map fun xy ↦ xy.1 + xy.2 := rfl

/-- The support of `p.addConv q` is the pointwise sumset `p.support + q.support`. -/
@[simp] lemma support_addConv [Add G] (p q : PMF G) :
    (p.addConv q).support = p.support + q.support := by
  ext z; simp only [addConv_def, PMF.support_map, PMF.support_prod, Set.mem_image, Set.mem_prod,
    Prod.exists, Set.mem_add]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Additive convolution preserves finiteness of support. -/
lemma finite_support_addConv [Add G] {p q : PMF G} (hp : p.support.Finite) (hq : q.support.Finite) :
    (p.addConv q).support.Finite := by rw [support_addConv]; exact hp.add hq

/-- Pushforward of `addConv` under an additive map distributes over the factors. -/
lemma map_addConv_hom [Add G] [Add H] {f : G → H} (hf : ∀ x y, f (x + y) = f x + f y)
    (p q : PMF G) : (p.addConv q).map f = (p.map f).addConv (q.map f) := by
  rw [addConv_def, addConv_def, ← prod_map, PMF.map_comp, PMF.map_comp]
  congr 1; funext ⟨x, y⟩; exact hf x y

/-- Independent difference convolution `X - Y` of two `PMF`s on a type with subtraction `G`. -/
@[expose] def subConv [Sub G] (p q : PMF G) : PMF G := (p.prod q).map fun xy ↦ xy.1 - xy.2

/-- Definitional unfolding of `PMF.subConv`. -/
lemma subConv_def [Sub G] (p q : PMF G) :
    p.subConv q = (p.prod q).map fun xy ↦ xy.1 - xy.2 := rfl

/-- The support of `p.subConv q` is the pointwise difference set `p.support - q.support`. -/
@[simp] lemma support_subConv [Sub G] (p q : PMF G) :
    (p.subConv q).support = p.support - q.support := by
  ext z; simp only [subConv_def, PMF.support_map, PMF.support_prod, Set.mem_image, Set.mem_prod,
    Prod.exists, Set.mem_sub]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Difference convolution preserves finiteness of support. -/
lemma finite_support_subConv [Sub G] {p q : PMF G} (hp : p.support.Finite) (hq : q.support.Finite) :
    (p.subConv q).support.Finite := by rw [support_subConv]; exact hp.sub hq

/-- Pushforward of `subConv` under a subtraction-preserving map distributes over the factors. -/
lemma map_subConv_hom [Sub G] [Sub H] {f : G → H} (hf : ∀ x y, f (x - y) = f x - f y)
    (p q : PMF G) : (p.subConv q).map f = (p.map f).subConv (q.map f) := by
  rw [subConv_def, subConv_def, ← prod_map, PMF.map_comp, PMF.map_comp]
  congr 1; funext ⟨x, y⟩; exact hf x y

/-- Additive convolution is commutative on an additive commutative magma. -/
lemma addConv_comm [AddCommMagma G] (p q : PMF G) : p.addConv q = q.addConv p := by
  rw [addConv_def, addConv_def, ← prod_comm p q, PMF.map_comp]
  congr 1; funext ⟨x, y⟩; exact add_comm x y

/-- Additive convolution is associative on an additive semigroup. -/
lemma addConv_assoc [AddSemigroup G] (p q r : PMF G) :
    (p.addConv q).addConv r = p.addConv (q.addConv r) := by
  rw [addConv_def (p.addConv q), addConv_def p (q.addConv r),
    show (p.addConv q).prod r = ((p.prod q).prod r).map (Prod.map (fun xy ↦ xy.1 + xy.2) id) by
      rw [prod_map, addConv_def, PMF.map_id],
    show p.prod (q.addConv r) = (p.prod (q.prod r)).map (Prod.map id fun xy ↦ xy.1 + xy.2) by
      rw [prod_map, addConv_def, PMF.map_id],
    ← prod_assoc p q r, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  congr 1; funext ⟨⟨x, y⟩, z⟩; exact add_assoc x y z

/-- Convolving on the right with `PMF.pure a` translates by `+ a`. -/
lemma addConv_pure_right [Add G] (p : PMF G) (a : G) :
    p.addConv (PMF.pure a) = p.map (· + a) := by
  classical
  ext z; rw [addConv_def, PMF.map_apply, _root_.tsum_prod', PMF.map_apply]
  refine tsum_congr fun x ↦ ?_
  rw [tsum_eq_single a fun y hy ↦ by simp [PMF.pure_apply, hy]]; simp [PMF.pure_apply]

/-- Difference convolution `p.subConv q` equals `p.addConv (q.map Neg.neg)`. -/
lemma subConv_eq_addConv_neg [SubNegMonoid G] (p q : PMF G) :
    p.subConv q = p.addConv (q.map Neg.neg) := by
  rw [subConv_def, addConv_def, show p = p.map id from (PMF.map_id p).symm, ← prod_map,
    PMF.map_comp, PMF.map_id]
  congr 1; funext ⟨x, y⟩; exact sub_eq_add_neg x y

/-- In an elementary abelian 2-group, additive and difference convolutions coincide. -/
lemma addConv_eq_subConv_of_add_self_eq_zero [AddCommGroup G] (h2 : ∀ x : G, x + x = 0)
    (p q : PMF G) : p.addConv q = p.subConv q := by
  rw [addConv_def, subConv_def]
  congr 1; funext xy; rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (h2 xy.2)]

/-- Right difference convolution with a point mass translates by `- a`. -/
lemma subConv_pure_right [Sub G] (p : PMF G) (a : G) :
    p.subConv (PMF.pure a) = p.map (· - a) := by
  classical
  ext z; rw [subConv_def, PMF.map_apply, _root_.tsum_prod', PMF.map_apply]
  refine tsum_congr fun x ↦ ?_
  rw [tsum_eq_single a fun y hy ↦ by simp [PMF.pure_apply, hy]]; simp [PMF.pure_apply]

/-- Left difference convolution with a point mass maps by `a - ·`. -/
lemma subConv_pure_left [Sub G] (a : G) (q : PMF G) :
    (PMF.pure a).subConv q = q.map (a - ·) := by
  classical
  ext z; rw [subConv_def, PMF.map_apply, _root_.tsum_prod', PMF.map_apply,
    tsum_eq_single a fun x hx ↦ by simp [PMF.pure_apply, hx]]; simp [PMF.pure_apply]

/-- Pointwise formula for additive convolution on an additive commutative group. -/
lemma addConv_apply [AddCommGroup G] (p q : PMF G) (z : G) :
    p.addConv q z = ∑' x, p x * q (z - x) := by
  classical
  rw [addConv_def, PMF.map_apply, _root_.tsum_prod']
  refine tsum_congr fun x ↦ ?_
  rw [tsum_eq_single (z - x) fun y hy ↦ by
    simp [show z ≠ x + y from fun h ↦ hy (by rw [h, add_sub_cancel_left])]]; simp

/-- Pointwise formula for difference convolution on an additive commutative group. -/
lemma subConv_apply [AddCommGroup G] (p q : PMF G) (z : G) :
    p.subConv q z = ∑' x, p x * q (x - z) := by
  classical
  rw [subConv_def, PMF.map_apply, _root_.tsum_prod']
  refine tsum_congr fun x ↦ ?_
  rw [tsum_eq_single (x - z) fun y hy ↦ by
    simp [show z ≠ x - y from fun h ↦ hy (by rw [h, sub_sub_cancel])]]; simp

/-- Reversing the arguments of `subConv` negates the distribution. -/
lemma subConv_comm_map_neg [AddCommGroup G] (p q : PMF G) :
    p.subConv q = (q.subConv p).map Neg.neg := by
  rw [subConv_def, subConv_def, PMF.map_comp, ← prod_comm p q, PMF.map_comp]
  congr 1; funext ⟨x, y⟩; simp

/-- Translating both factors of `subConv` translates the difference convolution by `a - b`. -/
lemma subConv_map_add_right [AddCommGroup G] (p q : PMF G) (a b : G) :
    (p.map (· + a)).subConv (q.map (· + b)) = (p.subConv q).map (· + (a - b)) := by
  rw [subConv_def, subConv_def, ← prod_map, PMF.map_comp, PMF.map_comp]
  congr 1; funext ⟨x, y⟩; dsimp; abel

/-- Negating both factors of `subConv` negates the difference convolution. -/
lemma subConv_map_neg [AddCommGroup G] (p q : PMF G) :
    (p.map Neg.neg).subConv (q.map Neg.neg) = (p.subConv q).map Neg.neg :=
  (map_subConv_hom (f := Neg.neg) (fun x y ↦ by abel) p q).symm

end Convolution

end PMF

namespace InformationTheory

section PMFEntropy

variable {α β γ : Type*}

/-- Real-valued discrete Shannon entropy $H(p) = (H_1(p))_{\mathbb{R}} \in [0, \infty)$ of a
probability mass function $p$ on an arbitrary type $\alpha$. -/
@[expose] def pmfEntropy (p : PMF α) : ℝ := (pmfShannonEntropy p).toReal

/-- Definitional unfolding of `pmfEntropy`. -/
lemma pmfEntropy_def (p : PMF α) : pmfEntropy p = (pmfShannonEntropy p).toReal := rfl

/-- Real-valued Shannon entropy of any `PMF` is nonnegative. -/
theorem pmfEntropy_nonneg (p : PMF α) : 0 ≤ pmfEntropy p := ENNReal.toReal_nonneg

/-- Shannon entropy of a point mass `PMF.pure a` vanishes. -/
@[simp, grind =] theorem pmfEntropy_pure (a : α) : pmfEntropy (PMF.pure a) = 0 := by
  simp [pmfEntropy_def]

/-- On a finite type, `pmfEntropy` agrees with `pmfShannonEntropyReal`. -/
theorem pmfEntropy_eq_pmfShannonEntropyReal [Fintype α] (p : PMF α) :
    pmfEntropy p = pmfShannonEntropyReal p := toReal_pmfShannonEntropy p

private lemma sum_toReal_eq_one_of_support_subset {p : PMF α} {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) : ∑ x ∈ s, (p x).toReal = 1 := by
  have h1 : ∑ x ∈ s, p x = 1 := by
    rw [← p.tsum_coe]
    exact (tsum_eq_sum fun x hx ↦ (p.apply_eq_zero_iff x).2 fun h ↦ hx (hs h)).symm
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, h1, ENNReal.toReal_one]

private lemma pmfShannonEntropy_eq_ofReal_sum_finset {p : PMF α} {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) :
    pmfShannonEntropy p = ENNReal.ofReal (∑ x ∈ s, Real.negMulLog (p x).toReal) := by
  rw [pmfShannonEntropy_def, tsum_eq_sum (s := s) fun x hx ↦ by
      simp [(p.apply_eq_zero_iff x).2 fun h ↦ hx (hs h)],
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      Real.negMulLog_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog]

/-- Extended discrete Shannon entropy is finite for any finitely supported `PMF`. -/
theorem pmfShannonEntropy_ne_top_of_finite {p : PMF α} (hp : p.support.Finite) :
    pmfShannonEntropy p ≠ ∞ := by
  rw [pmfShannonEntropy_eq_ofReal_sum_finset (s := hp.toFinset) (by simp)]
  exact ENNReal.ofReal_ne_top

private lemma pmfEntropy_restrictSupport (p : PMF α) :
    pmfEntropy p.restrictSupport = pmfEntropy p := by
  rw [pmfEntropy_def, pmfEntropy_def]; congr 1
  rw [pmfShannonEntropy_def, pmfShannonEntropy_def]; simp only [PMF.restrictSupport_apply]
  exact tsum_subtype_eq_of_support_subset
    (f := fun x : α ↦ ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal)) fun x hx ↦ by
      rw [Function.mem_support] at hx
      exact (p.mem_support_iff x).2 fun h0 ↦ hx (by simp [h0])

/-- Finite-sum formula for `pmfEntropy` over any finset containing `p.support`. -/
theorem pmfEntropy_eq_sum_finset {p : PMF α} {s : Finset α} (hs : p.support ⊆ (s : Set α)) :
    pmfEntropy p = ∑ x ∈ s, Real.negMulLog (p x).toReal := by
  rw [pmfEntropy_def, pmfShannonEntropy_eq_ofReal_sum_finset hs,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦
      Real.negMulLog_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)))]

/-- Uniform upper bound $H(p) \le \log |s|$ whenever $\mathrm{supp}(p) \subseteq s$. -/
theorem pmfEntropy_le_log_card {p : PMF α} {s : Finset α} (hs : p.support ⊆ (s : Set α)) :
    pmfEntropy p ≤ Real.log #s := by
  have hp : p.support.Finite := s.finite_toSet.subset hs
  let _ : Fintype p.support := hp.fintype
  have hcard : Fintype.card p.support ≤ #s := by
    rw [← Set.Finite.card_toFinset hp]
    exact Finset.card_le_card fun x hx ↦ hs (hp.mem_toFinset.1 hx)
  have hpos : (0 : ℝ) < Fintype.card p.support := by
    have : Nonempty p.support := p.support_nonempty.to_subtype
    exact Nat.cast_pos.mpr Fintype.card_pos
  calc pmfEntropy p = pmfShannonEntropyReal p.restrictSupport := by
        rw [← pmfEntropy_restrictSupport, pmfEntropy_eq_pmfShannonEntropyReal]
    _ ≤ Real.log (Fintype.card p.support) := pmfShannonEntropyReal_le_log_card _
    _ ≤ Real.log #s := Real.log_le_log hpos (Nat.cast_le.mpr hcard)

/-- For any finitely supported `p : PMF α`, some atom in `p.support` has mass at least
$\exp(-H(p))$. -/
theorem exists_exp_neg_pmfEntropy_le {p : PMF α} (hp : p.support.Finite) :
    ∃ x ∈ p.support, Real.exp (-pmfEntropy p) ≤ (p x).toReal := by
  have hs_ne : hp.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := p.support_nonempty; exact ⟨x, hp.mem_toFinset.2 hx⟩
  obtain ⟨x₀, hx₀s, hx₀max⟩ := Finset.exists_max_image hp.toFinset (fun x ↦ (p x).toReal) hs_ne
  have hx₀ : x₀ ∈ p.support := hp.mem_toFinset.1 hx₀s
  have hx₀_pos : 0 < (p x₀).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff x₀).1 hx₀) (p.apply_ne_top x₀)
  refine ⟨x₀, hx₀, ?_⟩
  have hle : -Real.log (p x₀).toReal ≤ pmfEntropy p := by
    rw [pmfEntropy_eq_sum_finset (s := hp.toFinset) (by simp)]
    calc -Real.log (p x₀).toReal
        = (∑ x ∈ hp.toFinset, (p x).toReal) * (-Real.log (p x₀).toReal) := by
          rw [sum_toReal_eq_one_of_support_subset (by simp), one_mul]
      _ = ∑ x ∈ hp.toFinset, (p x).toReal * (-Real.log (p x₀).toReal) := Finset.sum_mul ..
      _ ≤ ∑ x ∈ hp.toFinset, Real.negMulLog (p x).toReal := Finset.sum_le_sum fun x hx ↦ by
          have hx_pos : 0 < (p x).toReal :=
            ENNReal.toReal_pos ((p.mem_support_iff x).1 (hp.mem_toFinset.1 hx)) (p.apply_ne_top x)
          rw [Real.negMulLog, show -(p x).toReal * Real.log (p x).toReal =
            (p x).toReal * (-Real.log (p x).toReal) by ring]
          exact mul_le_mul_of_nonneg_left
            (neg_le_neg (Real.log_le_log hx_pos (hx₀max x hx))) hx_pos.le
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hx₀_pos)

/-- Shannon entropy of the uniform distribution on a nonempty finset `s` equals `Real.log #s`. -/
@[simp] theorem pmfEntropy_uniformFinset (s : Finset α) (hs : s.Nonempty) :
    pmfEntropy (PMF.uniformFinset s hs) = Real.log #s := by
  rw [pmfEntropy_eq_sum_finset (s := s) (by simp)]
  have hne : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  calc ∑ x ∈ s, Real.negMulLog (PMF.uniformFinset s hs x).toReal
      = ∑ _x ∈ s, (#s : ℝ)⁻¹ * Real.log #s := Finset.sum_congr rfl fun x hx ↦ by
        rw [PMF.uniformFinset_apply_of_mem hs hx, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Real.negMulLog, Real.log_inv]; ring
    _ = #s * ((#s : ℝ)⁻¹ * Real.log #s) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = Real.log #s := by rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Real-valued Shannon entropy is invariant under pushforward along an equivalence. -/
theorem pmfEntropy_map_equiv (e : α ≃ β) (p : PMF α) : pmfEntropy (p.map e) = pmfEntropy p := by
  rw [pmfEntropy_def, pmfEntropy_def, ← pmfRenyiEntropy_one, ← pmfRenyiEntropy_one,
    pmfRenyiEntropy_map_equiv]

/-- Pushforward along a map injective on `p.support` preserves `pmfEntropy`. -/
theorem pmfEntropy_map_of_injOn {p : PMF α} {f : α → β} (hf : Set.InjOn f p.support) :
    pmfEntropy (p.map f) = pmfEntropy p := by
  classical
  let e : p.support ≃ (p.map f).support :=
    Equiv.ofBijective
      (fun x ↦ ⟨f x.val, (PMF.mem_support_map_iff f p (f x.val)).2 ⟨x.val, x.property, rfl⟩⟩)
      ⟨fun x y h ↦ Subtype.ext (hf x.property y.property (congrArg Subtype.val h)),
       fun ⟨y, hy⟩ ↦ by
         obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff f p y).1 hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  have hmap : p.restrictSupport.map e = (p.map f).restrictSupport := by
    ext ⟨y, hy⟩; obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff f p y).1 hy
    rw [PMF.restrictSupport_apply, PMF.map_apply, PMF.map_apply,
      tsum_eq_single (⟨x, hx⟩ : p.support) fun z hz ↦ by
        simp only [ite_eq_right_iff]; intro heq; exact (hz (e.injective (heq.symm.trans rfl))).elim,
      tsum_eq_single x fun a ha ↦ by
        simp only [ite_eq_right_iff]; intro hfa
        by_cases hap : a ∈ p.support
        · exact (ha (hf hap hx hfa.symm)).elim
        · exact (p.apply_eq_zero_iff a).2 hap]
    have hex : (⟨f x, hy⟩ : (p.map f).support) = e ⟨x, hx⟩ := rfl
    simp [hex]
  rw [← pmfEntropy_restrictSupport (p.map f), ← hmap, pmfEntropy_map_equiv,
    pmfEntropy_restrictSupport]

/-- **Chain rule / grouping identity** for a finitely supported `p : PMF α` and any map
`f : α → β` with `(p.map f).support ⊆ s`. -/
theorem pmfEntropy_grouping {p : PMF α} (hp : p.support.Finite) (f : α → β)
    {s : Finset β} (hs : (p.map f).support ⊆ (s : Set β)) :
    pmfEntropy p = pmfEntropy (p.map f) +
      ∑ y ∈ s, if hy : p.map f y ≠ 0 then
        (p.map f y).toReal * pmfEntropy (p.fiberCond f y hy)
      else 0 := by
  classical
  let _ : Fintype p.support := hp.fintype
  let f' : p.support → s :=
    fun x ↦ ⟨f x.val, hs ((PMF.mem_support_map_iff f p (f x.val)).2 ⟨x.val, x.property, rfl⟩)⟩
  have hmap_apply : ∀ y : s, (p.restrictSupport.map f') y = p.map f y.val := fun y ↦ by
    rw [PMF.map_apply, PMF.map_apply]
    rw [← tsum_subtype_eq_of_support_subset (s := p.support)
      (f := fun a : α ↦ if y.val = f a then p a else 0) fun a ha ↦ by
        rw [Function.mem_support] at ha
        exact (p.mem_support_iff a).2 fun h0 ↦ ha (by simp [h0])]
    exact tsum_congr fun x ↦ by simp only [PMF.restrictSupport_apply, f', Subtype.ext_iff]
  have hmap_eq : (p.restrictSupport.map f').map Subtype.val = p.map f := by
    ext b; by_cases hbs : b ∈ s
    · rw [PMF.map_apply, tsum_eq_single (⟨b, hbs⟩ : s) fun z hz ↦ by
        simp [show b ≠ z.val from fun h ↦ hz (Subtype.ext h.symm)]]; simpa using hmap_apply ⟨b, hbs⟩
    · rw [(PMF.apply_eq_zero_iff (p.map f) b).2 fun h ↦ hbs (hs h), PMF.map_apply]
      exact (tsum_congr fun z ↦ by simp [show b ≠ z.val from fun h ↦ hbs
          (h ▸ z.property)]).trans tsum_zero
  have hgroup := pmfShannonEntropyReal_grouping p.restrictSupport f'
  rw [← pmfEntropy_eq_pmfShannonEntropyReal, pmfEntropy_restrictSupport,
    ← pmfEntropy_eq_pmfShannonEntropyReal,
    ← pmfEntropy_map_of_injOn (f := Subtype.val) Subtype.val_injective.injOn, hmap_eq] at hgroup
  rw [hgroup]; congr 1; rw [← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff : p.restrictSupport.map f' y ≠ 0 ↔ p.map f y.val ≠ 0 := by rw [hmap_apply]
  by_cases hy : p.map f y.val ≠ 0
  · have hy' : p.restrictSupport.map f' y ≠ 0 := hiff.2 hy
    rw [dite_eq_left hy', dite_eq_left hy, hmap_apply y, ← pmfEntropy_eq_pmfShannonEntropyReal]
    have hfib : (p.restrictSupport.fiberCond f' y hy').map Subtype.val =
        p.fiberCond f y.val hy := by
      ext a; by_cases ha : a ∈ p.support
      · rw [PMF.map_apply, tsum_eq_single (⟨a, ha⟩ : p.support) fun z hz ↦ by
            simp [show a ≠ z.val from fun h ↦ hz (Subtype.ext h.symm)]]
        simp only [ite_true, PMF.fiberCond_apply, hmap_apply y]
        by_cases hfa : f a = y.val
        · have hf' : f' ⟨a, ha⟩ = y := Subtype.ext hfa
          simp [Set.mem_preimage, Set.mem_singleton_iff, hfa, hf']
        · have hf' : f' ⟨a, ha⟩ ≠ y := fun h ↦ hfa (congrArg Subtype.val h)
          simp [Set.mem_preimage, Set.mem_singleton_iff, hfa, hf']
      · rw [PMF.map_apply, PMF.fiberCond_apply,
          (tsum_congr fun z ↦ by simp [show a ≠ z.val from fun h ↦ ha
              (h ▸ z.property)]).trans tsum_zero]
        by_cases hfa : f a = y.val <;>
          simp [Set.mem_preimage, Set.mem_singleton_iff, hfa, (p.apply_eq_zero_iff a).2 ha]
    rw [← pmfEntropy_map_of_injOn (f := Subtype.val) Subtype.val_injective.injOn, hfib]
  · rw [dite_eq_right (mt hiff.1 hy), dite_eq_right hy]

/-- Deterministic pushforward cannot increase Shannon entropy of a finitely supported `PMF`. -/
theorem pmfEntropy_map_le {p : PMF α} (hp : p.support.Finite) (f : α → β) :
    pmfEntropy (p.map f) ≤ pmfEntropy p := by
  rw [pmfEntropy_grouping hp f (s := (hp.image f).toFinset) (by simp [PMF.support_map])]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun y _ ↦ ?_)
  split_ifs with hy
  · exact mul_nonneg ENNReal.toReal_nonneg (pmfEntropy_nonneg _)
  · exact le_rfl

/-- Additivity of real-valued Shannon entropy on independent products of finitely supported
`PMF`s. -/
theorem pmfEntropy_prod {p : PMF α} {q : PMF β}
    (hp : p.support.Finite) (hq : q.support.Finite) :
    pmfEntropy (p.prod q) = pmfEntropy p + pmfEntropy q := by
  rw [pmfEntropy_def, pmfEntropy_def, pmfEntropy_def, ← pmfRenyiEntropy_one (p.prod q),
    pmfRenyiEntropy_prod, pmfRenyiEntropy_one, pmfRenyiEntropy_one,
    ENNReal.toReal_add (pmfShannonEntropy_ne_top_of_finite hp)
      (pmfShannonEntropy_ne_top_of_finite hq)]

private lemma shannonEntropyRVReal_eq_pmfEntropy_map {α δ ε : Type*} {π : PMF α}
    [MeasurableSpace π.support] [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (g : π.support → δ) (hg : Measurable g) (ι : δ → ε) (hι : Function.Injective ι)
    (h : α → ε) (hcomp : ∀ ω : π.support, ι (g ω) = h ω.val) :
    shannonEntropyRVReal g π.restrictSupport.toMeasure = pmfEntropy (π.map h) := by
  rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hg, shannonEntropyReal_toMeasure,
    ← pmfEntropy_eq_pmfShannonEntropyReal, ← pmfEntropy_map_of_injOn hι.injOn, PMF.map_comp]
  have hmap : π.restrictSupport.map (ι ∘ g) = π.map h := by
    classical
    ext e; rw [PMF.map_apply, PMF.map_apply,
      ← tsum_subtype_eq_of_support_subset (s := π.support)
        (f := fun z ↦ if e = h z then π z else 0) fun z hz ↦ by
          rw [Function.mem_support] at hz
          exact (π.mem_support_iff z).2 fun h0 ↦ hz (by simp [h0])]
    exact tsum_congr fun ω ↦ by simp [hcomp ω]
  rw [hmap]

/-- **Strong subadditivity (submodularity)** of discrete Shannon entropy for finitely supported
joint distributions on arbitrary triple products $\alpha \times \beta \times \gamma$:
$H(A, B, C) + H(C) \le H(A, C) + H(B, C)$. -/
theorem pmfEntropy_submodularity {π : PMF (α × β × γ)} (hπ : π.support.Finite) :
    pmfEntropy π + pmfEntropy (π.map fun x ↦ x.2.2) ≤
      pmfEntropy (π.map fun x ↦ (x.1, x.2.2)) + pmfEntropy (π.map fun x ↦ (x.2.1, x.2.2)) := by
  let _ : Fintype π.support := hπ.fintype
  let _ : Fintype (π.map fun x ↦ x.1).support :=
    (show (π.map fun x ↦ x.1).support.Finite by rw [PMF.support_map]; exact hπ.image _).fintype
  let _ : Fintype (π.map fun x ↦ x.2.1).support :=
    (show (π.map fun x ↦ x.2.1).support.Finite by rw [PMF.support_map]; exact hπ.image _).fintype
  let _ : Fintype (π.map fun x ↦ x.2.2).support :=
    (show (π.map fun x ↦ x.2.2).support.Finite by rw [PMF.support_map]; exact hπ.image _).fintype
  let _ : MeasurableSpace π.support := ⊤
  let _ : MeasurableSpace (π.map fun x ↦ x.1).support := ⊤
  let _ : MeasurableSpace (π.map fun x ↦ x.2.1).support := ⊤
  let _ : MeasurableSpace (π.map fun x ↦ x.2.2).support := ⊤
  have _ : MeasurableSingletonClass π.support := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (π.map fun x ↦ x.1).support := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (π.map fun x ↦ x.2.1).support := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (π.map fun x ↦ x.2.2).support := ⟨fun _ ↦ trivial⟩
  let P : Measure π.support := π.restrictSupport.toMeasure
  let U : π.support → (π.map fun x ↦ x.1).support :=
    fun ω ↦ ⟨ω.val.1, (PMF.mem_support_map_iff _ π _).2 ⟨ω.val, ω.property, rfl⟩⟩
  let V : π.support → (π.map fun x ↦ x.2.1).support :=
    fun ω ↦ ⟨ω.val.2.1, (PMF.mem_support_map_iff _ π _).2 ⟨ω.val, ω.property, rfl⟩⟩
  let W : π.support → (π.map fun x ↦ x.2.2).support :=
    fun ω ↦ ⟨ω.val.2.2, (PMF.mem_support_map_iff _ π _).2 ⟨ω.val, ω.property, rfl⟩⟩
  have hU : AEMeasurable U P := (show Measurable U from fun _ _ ↦ trivial).aemeasurable
  have hV : AEMeasurable V P := (show Measurable V from fun _ _ ↦ trivial).aemeasurable
  have hW : AEMeasurable W P := (show Measurable W from fun _ _ ↦ trivial).aemeasurable
  have hnn := condMutualInfoRVReal_nonneg hU hV hW
  rw [condMutualInfoRVReal_eq_joint hU hV hW] at hnn
  have hUW := shannonEntropyRVReal_eq_pmfEntropy_map (fun ω ↦ (U ω, W ω)) (fun _ _ ↦ trivial)
    (fun z ↦ (z.1.val, z.2.val)) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h ↦ by cases h; rfl)
    (fun x ↦ (x.1, x.2.2)) (fun _ ↦ rfl)
  have hVW := shannonEntropyRVReal_eq_pmfEntropy_map (fun ω ↦ (V ω, W ω)) (fun _ _ ↦ trivial)
    (fun z ↦ (z.1.val, z.2.val)) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h ↦ by cases h; rfl)
    (fun x ↦ (x.2.1, x.2.2)) (fun _ ↦ rfl)
  have hUVW := shannonEntropyRVReal_eq_pmfEntropy_map (fun ω ↦ ((U ω, V ω), W ω))
    (fun _ _ ↦ trivial) (fun z ↦ (z.1.1.val, z.1.2.val, z.2.val))
    (fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ h ↦ by cases h; rfl)
    id (fun _ ↦ rfl)
  have hW_eq := shannonEntropyRVReal_eq_pmfEntropy_map W (fun _ _ ↦ trivial)
    Subtype.val Subtype.val_injective (fun x ↦ x.2.2) (fun _ ↦ rfl)
  rw [PMF.map_id] at hUVW; linarith

/-- **Subadditivity of Shannon entropy**: for any finitely supported `π : PMF (α × β)`,
$H(\pi) \le H(\pi_1) + H(\pi_2)$. -/
theorem pmfEntropy_le_add_map_fst_snd {π : PMF (α × β)} (hπ : π.support.Finite) :
    pmfEntropy π ≤ pmfEntropy (π.map Prod.fst) + pmfEntropy (π.map Prod.snd) := by
  let e : α × β ≃ α × β × Unit :=
    ⟨fun xy ↦ (xy.1, xy.2, ()), fun t ↦ (t.1, t.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₁ : α ≃ α × Unit := ⟨fun a ↦ (a, ()), Prod.fst, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : β ≃ β × Unit := ⟨fun b ↦ (b, ()), Prod.fst, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub := pmfEntropy_submodularity (π := π.map e) (by rw [PMF.support_map]; exact hπ.image e)
  rw [pmfEntropy_map_equiv e π, PMF.map_comp, PMF.map_comp, PMF.map_comp] at hsub
  have hunit : (fun x : α × β × Unit ↦ x.2.2) ∘ e = Function.const (α × β) () := rfl
  have hfst : (fun x : α × β × Unit ↦ (x.1, x.2.2)) ∘ e = e₁ ∘ Prod.fst := rfl
  have hsnd : (fun x : α × β × Unit ↦ (x.2.1, x.2.2)) ∘ e = e₂ ∘ Prod.snd := rfl
  rw [hunit, hfst, hsnd, PMF.map_const, pmfEntropy_pure, add_zero, ← PMF.map_comp,
    ← PMF.map_comp, pmfEntropy_map_equiv e₁, pmfEntropy_map_equiv e₂] at hsub
  exact hsub

/-- **Common-function submodularity**: if `h₁ (f₁ ω) = h₂ (f₂ ω)` on `p.support` and `p.map f₁`,
`p.map f₂` have finite support, then $H(f_1, f_2) + H(h_1 \circ f_1) \le H(f_1) + H(f_2)$. -/
theorem pmfEntropy_submodularity_of_eq {δ : Type*} (p : PMF α) (f₁ : α → β) (f₂ : α → γ)
    (h₁ : β → δ) (h₂ : γ → δ) (h1 : (p.map f₁).support.Finite) (h2 : (p.map f₂).support.Finite)
    (heq : ∀ ω ∈ p.support, h₁ (f₁ ω) = h₂ (f₂ ω)) :
    pmfEntropy (p.map fun ω ↦ (f₁ ω, f₂ ω)) + pmfEntropy (p.map (h₁ ∘ f₁)) ≤
      pmfEntropy (p.map f₁) + pmfEntropy (p.map f₂) := by
  let ρ : PMF (β × γ × δ) := p.map fun ω ↦ (f₁ ω, f₂ ω, h₁ (f₁ ω))
  have hsub := pmfEntropy_submodularity (π := ρ) <|
    (h1.prod (h2.prod (h1.image h₁))).subset fun t ht ↦ by
      obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff _ p t).1 ht
      exact ⟨(PMF.mem_support_map_iff f₁ p _).2 ⟨ω, hω, rfl⟩,
        (PMF.mem_support_map_iff f₂ p _).2 ⟨ω, hω, rfl⟩,
        ⟨f₁ ω, (PMF.mem_support_map_iff f₁ p _).2 ⟨ω, hω, rfl⟩, rfl⟩⟩
  have hρ : pmfEntropy ρ = pmfEntropy (p.map fun ω ↦ (f₁ ω, f₂ ω)) :=
    (show ρ = (p.map fun ω ↦ (f₁ ω, f₂ ω)).map fun q ↦ (q.1, q.2, h₁ q.1) by
      rw [PMF.map_comp]; rfl) ▸ pmfEntropy_map_of_injOn fun _ _ _ _ h ↦
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
  have hf1 : pmfEntropy (ρ.map fun x ↦ (x.1, x.2.2)) = pmfEntropy (p.map f₁) :=
    (show ρ.map (fun x ↦ (x.1, x.2.2)) = (p.map f₁).map fun b ↦ (b, h₁ b) by
      rw [PMF.map_comp, PMF.map_comp]; rfl) ▸
      pmfEntropy_map_of_injOn fun _ _ _ _ h ↦ (Prod.mk.inj h).1
  have hf2 : pmfEntropy (ρ.map fun x ↦ (x.2.1, x.2.2)) = pmfEntropy (p.map f₂) :=
    (show ρ.map (fun x ↦ (x.2.1, x.2.2)) = (p.map f₂).map fun c ↦ (c, h₂ c) by
      classical
      rw [PMF.map_comp, PMF.map_comp]; ext y; rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω : p ω = 0 <;> [simp [hω]; simp [heq ω ((p.mem_support_iff ω).2 hω)]]) ▸
      pmfEntropy_map_of_injOn fun _ _ _ _ h ↦ (Prod.mk.inj h).1
  rwa [hρ, show ρ.map (fun x ↦ x.2.2) = p.map (h₁ ∘ f₁) by rw [PMF.map_comp]; rfl, hf1, hf2] at hsub

end PMFEntropy

section PMFKLDiv

variable {α : Type*}

/-- Real-valued Kullback–Leibler divergence $D_{\mathrm{KL}}(p \Vert q) \in [0, \infty)$ between
two probability mass functions on an arbitrary type $\alpha$, defined via Mathlib's
`InformationTheory.klDiv` with the discrete measurable space `⊤`. -/
@[expose] def pmfKLDiv (p q : PMF α) : ℝ :=
  (@klDiv α ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q)).toReal

/-- Definitional unfolding of `pmfKLDiv`. -/
lemma pmfKLDiv_def (p q : PMF α) :
    pmfKLDiv p q = (@klDiv α ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q)).toReal := rfl

/-- Kullback–Leibler divergence `pmfKLDiv` is nonnegative. -/
theorem pmfKLDiv_nonneg (p q : PMF α) : 0 ≤ pmfKLDiv p q := ENNReal.toReal_nonneg

/-- Kullback–Leibler divergence of a distribution from itself vanishes. -/
@[simp, grind =] theorem pmfKLDiv_self (p : PMF α) : pmfKLDiv p p = 0 := by
  let _ : MeasurableSpace α := ⊤; simp [pmfKLDiv_def]

private lemma pmfCrossEntropy_eq_ofReal_sum_finset {p q : PMF α} {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) (hsub : p.support ⊆ q.support) :
    pmfCrossEntropy p q =
      ENNReal.ofReal (∑ x ∈ s, -(p x).toReal * Real.log (q x).toReal) := by
  rw [pmfCrossEntropy_def, tsum_eq_sum (s := s) fun x hx ↦ by
      simp [(p.apply_eq_zero_iff x).2 fun h ↦ hx (hs h)]]
  have hnn : ∀ x ∈ s, 0 ≤ -(p x).toReal * Real.log (q x).toReal := fun x _ ↦ by
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
      nlinarith [ENNReal.toReal_nonneg (a := p x),
        Real.log_nonpos (ENNReal.toReal_pos hqx (q.apply_ne_top x)).le
          (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x))]
  rw [ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
    rw [ENNReal.log_pos_real hqx (q.apply_ne_top x), ← EReal.coe_neg, EReal.real_coe_toENNReal,
      show -(p x).toReal * Real.log (q x).toReal = (p x).toReal * (-Real.log (q x).toReal) by ring,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x)]

private lemma klDiv_top_ne_top_of_support_subset {p q : PMF α} {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) (hsub : p.support ⊆ q.support) :
    @klDiv α ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q) ≠ ∞ := by
  have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top p q
  rw [pmfCrossEntropy_eq_ofReal_sum_finset hs hsub] at hce
  intro htop; rw [htop, add_top] at hce; exact ENNReal.ofReal_ne_top hce

/-- Finite-sum formula for `pmfKLDiv` when `p.support ⊆ s` and `p.support ⊆ q.support`. -/
theorem pmfKLDiv_eq_sum_finset {p q : PMF α} {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) (hsub : p.support ⊆ q.support) :
    pmfKLDiv p q = ∑ x ∈ s, (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
  have hp_fin : p.support.Finite := s.finite_toSet.subset hs
  have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top p q
  have hnn : 0 ≤ ∑ x ∈ s, -(p x).toReal * Real.log (q x).toReal :=
    Finset.sum_nonneg fun x _ ↦ by
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
        nlinarith [ENNReal.toReal_nonneg (a := p x),
          Real.log_nonpos (ENNReal.toReal_pos hqx (q.apply_ne_top x)).le
            (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x))]
  have htoReal := congrArg ENNReal.toReal hce
  rw [pmfCrossEntropy_eq_ofReal_sum_finset hs hsub, ENNReal.toReal_ofReal hnn,
    ENNReal.toReal_add (pmfShannonEntropy_ne_top_of_finite hp_fin)
      (klDiv_top_ne_top_of_support_subset hs hsub),
    ← pmfEntropy_def, ← pmfKLDiv_def, pmfEntropy_eq_sum_finset hs] at htoReal
  have hkl : pmfKLDiv p q =
      ∑ x ∈ s, (-(p x).toReal * Real.log (q x).toReal - Real.negMulLog (p x).toReal) := by
    rw [Finset.sum_sub_distrib]; linarith
  rw [hkl]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
    rw [Real.log_div (ENNReal.toReal_pos hpx (p.apply_ne_top x)).ne'
      (ENNReal.toReal_pos hqx (q.apply_ne_top x)).ne', Real.negMulLog]; ring

/-- Relative entropy to the uniform distribution on a finset `s` containing `p.support` equals
$\log |s| - H(p)$. -/
theorem pmfKLDiv_uniformFinset {p : PMF α} {s : Finset α} (hs : s.Nonempty)
    (hsub : p.support ⊆ (s : Set α)) :
    pmfKLDiv p (PMF.uniformFinset s hs) = Real.log #s - pmfEntropy p := by
  rw [pmfKLDiv_eq_sum_finset hsub (by simpa using hsub), pmfEntropy_eq_sum_finset hsub]
  have hcard_pos : (0 : ℝ) < #s := Nat.cast_pos.mpr hs.card_pos
  have hsum : ∑ x ∈ s, (p x).toReal * Real.log ((p x).toReal / (PMF.uniformFinset s hs x).toReal) =
      ∑ x ∈ s, ((p x).toReal * Real.log #s - Real.negMulLog (p x).toReal) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [PMF.uniformFinset_apply_of_mem hs hx, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      by_cases hpx : p x = 0
      · simp [hpx]
      · rw [div_inv_eq_mul, Real.log_mul (ENNReal.toReal_pos hpx (p.apply_ne_top x)).ne'
          hcard_pos.ne', Real.negMulLog]; ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal_eq_one_of_support_subset hsub,
    one_mul]

/-- **Pinsker's inequality** for finitely supported `PMF`s on an arbitrary type $\alpha$:
$\sum_{x \in s} |p(x) - q(x)| \le \sqrt{2 D_{\mathrm{KL}}(p \Vert q)}$. -/
theorem sum_abs_sub_le_sqrt_two_mul_pmfKLDiv {p q : PMF α} {s : Finset α}
    (hp : p.support ⊆ (s : Set α)) (hq : q.support ⊆ (s : Set α))
    (hsub : p.support ⊆ q.support) :
    ∑ x ∈ s, |(p x).toReal - (q x).toReal| ≤ Real.sqrt (2 * pmfKLDiv p q) := by
  let _ : MeasurableSpace s := ⊤
  have _ : MeasurableSingletonClass s := ⟨fun _ ↦ trivial⟩
  let p' : PMF s := PMF.ofFintype (fun x : s ↦ p x.val) (by
    rw [← p.tsum_coe, tsum_eq_sum (s := s) fun x hx ↦ (p.apply_eq_zero_iff x).2 fun h ↦ hx (hp h),
      ← Finset.sum_attach s]; rfl)
  let q' : PMF s := PMF.ofFintype (fun x : s ↦ q x.val) (by
    rw [← q.tsum_coe, tsum_eq_sum (s := s) fun x hx ↦ (q.apply_eq_zero_iff x).2 fun h ↦ hx (hq h),
      ← Finset.sum_attach s]; rfl)
  have hp'_sub : p'.support ⊆ q'.support := fun x hx ↦ by
    simpa [p', q', PMF.mem_support_iff] using
      hsub ((p.mem_support_iff x.val).2 (by simpa [p'] using hx))
  have hp'_univ : p'.support ⊆ ((Finset.univ : Finset s) : Set s) := by simp
  have hkl_eq : pmfKLDiv p' q' = pmfKLDiv p q := by
    rw [pmfKLDiv_eq_sum_finset hp'_univ hp'_sub, pmfKLDiv_eq_sum_finset hp hsub,
      ← Finset.sum_attach s]; rfl
  have hsq : (tvDist p'.toMeasure q'.toMeasure) ^ 2 ≤ 2 * pmfKLDiv p' q' := by
    have hkl_fin : klDiv p'.toMeasure q'.toMeasure ≠ ∞ :=
      klDiv_top_ne_top_of_support_subset hp'_univ hp'_sub
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hkl_fin)
      (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := p'.toMeasure) (ν := q'.toMeasure))
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hto; exact hto
  have htv : tvDist p'.toMeasure q'.toMeasure = ∑ x ∈ s, |(p x).toReal - (q x).toReal| := by
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, ← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Measure.real, Measure.real, p'.toMeasure_apply_singleton x (measurableSet_singleton x),
        q'.toMeasure_apply_singleton x (measurableSet_singleton x)]; rfl
  rw [← hkl_eq, ← htv]; exact Real.le_sqrt_of_sq_le hsq

/-- Exact Gibbs–KL decomposition for an independent difference convolution `p.subConv q` relative
to a dominating distribution `r` on an additive commutative group. -/
theorem sum_mul_pmfKLDiv_sub_eq {G : Type*} [AddCommGroup G] {p q r : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) (hsub : (p.subConv q).support ⊆ r.support) :
    ∑ z ∈ hp.toFinset, (p z).toReal * pmfKLDiv (q.map (z - ·)) r =
      pmfEntropy (p.subConv q) - pmfEntropy q + pmfKLDiv (p.subConv q) r := by
  classical
  have hpq_fin : (p.subConv q).support.Finite := PMF.finite_support_subConv hp hq
  let t : Finset G := hpq_fin.toFinset
  have hts : (p.subConv q).support ⊆ (t : Set G) := by simp [t]
  have hmap_apply : ∀ (z x : G), q.map (z - ·) x = q (z - x) := fun z x ↦ by
    rw [PMF.map_apply, tsum_eq_single (z - x) fun y hy ↦ by
      simp [show x ≠ z - y from fun h ↦ hy (by rw [h, sub_sub_cancel])]]; simp
  have hkl_z : ∀ z ∈ hp.toFinset,
      pmfKLDiv (q.map (z - ·)) r =
        -pmfEntropy q + ∑ x ∈ t, -(q (z - x)).toReal * Real.log (r x).toReal := fun z hz ↦ by
    have hsub_t : (q.map (z - ·)).support ⊆ (t : Set G) := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ q x).1 hx
      exact hts (by rw [PMF.support_subConv]; exact ⟨z, hp.mem_toFinset.1 hz, y, hy, rfl⟩)
    have hsub_r : (q.map (z - ·)).support ⊆ r.support :=
      fun x hx ↦ hsub (hpq_fin.mem_toFinset.1 (hsub_t hx))
    rw [pmfKLDiv_eq_sum_finset hsub_t hsub_r,
      ← pmfEntropy_map_of_injOn (f := (z - ·)) (sub_right_injective (b := z)).injOn,
      pmfEntropy_eq_sum_finset hsub_t, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hmap_apply z x]
    by_cases hqzx : q (z - x) = 0
    · simp [hqzx]
    · have hrx : r x ≠ 0 :=
        hsub_r ((PMF.mem_support_iff (q.map (z - ·)) x).2 (by rwa [hmap_apply z x]))
      rw [Real.log_div (ENNReal.toReal_pos hqzx (q.apply_ne_top _)).ne'
        (ENNReal.toReal_pos hrx (r.apply_ne_top _)).ne', Real.negMulLog]; ring
  have hconv_toReal : ∀ x : G,
      ∑ z ∈ hp.toFinset, (p z).toReal * (q (z - x)).toReal = (p.subConv q x).toReal := fun x ↦ by
    rw [PMF.subConv_apply, tsum_eq_sum (s := hp.toFinset) fun z hz ↦ by
        simp [(p.apply_eq_zero_iff z).2 fun h ↦ hz (hp.mem_toFinset.2 h)],
      ENNReal.toReal_sum fun z _ ↦ ENNReal.mul_ne_top (p.apply_ne_top z) (q.apply_ne_top _)]
    exact Finset.sum_congr rfl fun z _ ↦ (ENNReal.toReal_mul).symm
  have hr_sum :
      pmfEntropy (p.subConv q) + pmfKLDiv (p.subConv q) r =
        ∑ x ∈ t, -(p.subConv q x).toReal * Real.log (r x).toReal := by
    rw [pmfEntropy_eq_sum_finset hts, pmfKLDiv_eq_sum_finset hts hsub, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpqx : p.subConv q x = 0
    · simp [hpqx]
    · have hrx : r x ≠ 0 := hsub ((PMF.mem_support_iff (p.subConv q) x).2 hpqx)
      rw [Real.log_div (ENNReal.toReal_pos hpqx ((p.subConv q).apply_ne_top x)).ne'
        (ENNReal.toReal_pos hrx (r.apply_ne_top x)).ne', Real.negMulLog]; ring
  calc ∑ z ∈ hp.toFinset, (p z).toReal * pmfKLDiv (q.map (z - ·)) r
      = ∑ z ∈ hp.toFinset, ((p z).toReal * (-pmfEntropy q) +
          ∑ x ∈ t, (p z).toReal * (-(q (z - x)).toReal * Real.log (r x).toReal)) :=
        Finset.sum_congr rfl fun z hz ↦ by rw [hkl_z z hz, mul_add, Finset.mul_sum]
    _ = (∑ z ∈ hp.toFinset, (p z).toReal) * (-pmfEntropy q) +
          ∑ x ∈ t, (-(∑ z ∈ hp.toFinset, (p z).toReal * (q (z - x)).toReal) *
            Real.log (r x).toReal) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
    _ = -pmfEntropy q + (pmfEntropy (p.subConv q) + pmfKLDiv (p.subConv q) r) := by
        simp_rw [hconv_toReal]; rw [sum_toReal_eq_one_of_support_subset (by simp), one_mul, hr_sum]
    _ = pmfEntropy (p.subConv q) - pmfEntropy q + pmfKLDiv (p.subConv q) r := by ring

/-- **Independent Gibbs–KL inequality**: for finitely supported `p, q : PMF G` and any `r : PMF G`
dominating `p.subConv q`,
$H(p - q) - H(q) \le \sum_{z \in \mathrm{supp}(p)} p(z)\, D_{\mathrm{KL}}(z - q \Vert r)$. -/
theorem pmfEntropy_subConv_sub_le_sum_mul_pmfKLDiv {G : Type*} [AddCommGroup G] {p q r : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) (hsub : (p.subConv q).support ⊆ r.support) :
    pmfEntropy (p.subConv q) - pmfEntropy q ≤
      ∑ z ∈ hp.toFinset, (p z).toReal * pmfKLDiv (q.map (z - ·)) r := by
  rw [sum_mul_pmfKLDiv_sub_eq hp hq hsub]; linarith [pmfKLDiv_nonneg (p.subConv q) r]

/-- **Equality case of the independent Gibbs–KL inequality**: at `r = p.subConv q`,
$H(p - q) - H(q) = \sum_{z \in \mathrm{supp}(p)} p(z)\, D_{\mathrm{KL}}(z - q \Vert p - q)$. -/
theorem pmfEntropy_subConv_sub_eq_sum_mul_pmfKLDiv {G : Type*} [AddCommGroup G] {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) :
    pmfEntropy (p.subConv q) - pmfEntropy q =
      ∑ z ∈ hp.toFinset, (p z).toReal * pmfKLDiv (q.map (z - ·)) (p.subConv q) := by
  rw [sum_mul_pmfKLDiv_sub_eq hp hq Subset.rfl, pmfKLDiv_self, add_zero]

end PMFKLDiv

section EntropicRuzsaDefs

variable {G : Type*}

/-- **Entropic Ruzsa distance** $d_{\mathrm{ent}}(p, q) = H(X - Y) - \frac{1}{2}(H(X) + H(Y))$
for independent $X \sim p$ and $Y \sim q$. -/
@[expose] def entropicRuzsaDist [Sub G] (p q : PMF G) : ℝ :=
  pmfEntropy (p.subConv q) - (pmfEntropy p + pmfEntropy q) / 2

/-- Definitional unfolding of `entropicRuzsaDist`. -/
lemma entropicRuzsaDist_def [Sub G] (p q : PMF G) :
    entropicRuzsaDist p q = pmfEntropy (p.subConv q) - (pmfEntropy p + pmfEntropy q) / 2 := rfl

/-- **Entropic doubling constant** $\sigma_{\mathrm{ent}}[p] = \exp(H(X_1 + X_2) - H(X))$ for
independent copies $X_1, X_2 \sim p$. -/
@[expose] def entropicDoubling [Add G] (p : PMF G) : ℝ :=
  Real.exp (pmfEntropy (p.addConv p) - pmfEntropy p)

/-- Definitional unfolding of `entropicDoubling`. -/
lemma entropicDoubling_def [Add G] (p : PMF G) :
    entropicDoubling p = Real.exp (pmfEntropy (p.addConv p) - pmfEntropy p) := rfl

/-- **Entropic doubling constant of a nonempty finset**
$\sigma_{\mathrm{ent}}[A] = \sigma_{\mathrm{ent}}[U_A]$. -/
@[expose] def entropicDoublingFinset [Add G] (A : Finset G) (hA : A.Nonempty) : ℝ :=
  entropicDoubling (PMF.uniformFinset A hA)

/-- Definitional unfolding of `entropicDoublingFinset`. -/
lemma entropicDoublingFinset_def [Add G] (A : Finset G) (hA : A.Nonempty) :
    entropicDoublingFinset A hA = entropicDoubling (PMF.uniformFinset A hA) := rfl

/-- **Maximal entropic Ruzsa distance** $d^*_{\mathrm{ent}}(p, q)$, taking the supremum of
$H(X' - Y') - \frac{1}{2}(H(X') + H(Y'))$ over all couplings $(X', Y')$ with marginals $p, q$. -/
@[expose] def maxEntropicRuzsaDist [Sub G] (p q : PMF G) : ℝ :=
  sSup {r : ℝ | ∃ π : PMF (G × G), π.map Prod.fst = p ∧ π.map Prod.snd = q ∧
    r = pmfEntropy (π.map fun xy ↦ xy.1 - xy.2) - (pmfEntropy p + pmfEntropy q) / 2}

/-- Definitional unfolding of `maxEntropicRuzsaDist`. -/
lemma maxEntropicRuzsaDist_def [Sub G] (p q : PMF G) :
    maxEntropicRuzsaDist p q =
      sSup {r : ℝ | ∃ π : PMF (G × G), π.map Prod.fst = p ∧ π.map Prod.snd = q ∧
        r = pmfEntropy (π.map fun xy ↦ xy.1 - xy.2) - (pmfEntropy p + pmfEntropy q) / 2} := rfl

/-- The set of coupling values defining `maxEntropicRuzsaDist p q` is always nonempty (witnessed by
the independent product `p.prod q`). -/
theorem entropicRuzsaDist_couplings_nonempty [Sub G] (p q : PMF G) :
    {r : ℝ | ∃ π : PMF (G × G), π.map Prod.fst = p ∧ π.map Prod.snd = q ∧
      r = pmfEntropy (π.map fun xy ↦ xy.1 - xy.2) - (pmfEntropy p + pmfEntropy q) / 2}.Nonempty :=
  ⟨entropicRuzsaDist p q, p.prod q, PMF.prod_map_fst p q, PMF.prod_map_snd p q, rfl⟩

/-- For finitely supported `p, q : PMF G`, the set of coupling values defining
`maxEntropicRuzsaDist p q` is bounded above by `(pmfEntropy p + pmfEntropy q) / 2`. -/
theorem entropicRuzsaDist_couplings_bddAbove [Sub G] {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) :
    BddAbove {r : ℝ | ∃ π : PMF (G × G), π.map Prod.fst = p ∧ π.map Prod.snd = q ∧
      r = pmfEntropy (π.map fun xy ↦ xy.1 - xy.2) - (pmfEntropy p + pmfEntropy q) / 2} := by
  refine ⟨(pmfEntropy p + pmfEntropy q) / 2, ?_⟩
  rintro r ⟨π, h1, h2, rfl⟩
  have hπ : π.support.Finite := PMF.finite_support_of_map_fst_snd (h1 ▸ hp) (h2 ▸ hq)
  have hle : pmfEntropy (π.map fun xy ↦ xy.1 - xy.2) ≤ pmfEntropy p + pmfEntropy q :=
    (pmfEntropy_map_le hπ _).trans <| by simpa [h1, h2] using pmfEntropy_le_add_map_fst_snd hπ
  linarith

/-- Any coupling `(X', Y')` of finitely supported `(p, q)` satisfies
$H(X' - Y') - \frac{1}{2}(H(p) + H(q)) \le d^*_{\mathrm{ent}}(p, q)$. -/
theorem coupling_sub_le_maxEntropicRuzsaDist [Sub G] {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) {π : PMF (G × G)}
    (h1 : π.map Prod.fst = p) (h2 : π.map Prod.snd = q) :
    pmfEntropy (π.map fun xy ↦ xy.1 - xy.2) - (pmfEntropy p + pmfEntropy q) / 2 ≤
      maxEntropicRuzsaDist p q :=
  le_csSup (entropicRuzsaDist_couplings_bddAbove hp hq) ⟨π, h1, h2, rfl⟩

/-- Independent entropic Ruzsa distance is bounded above by maximal entropic Ruzsa distance. -/
theorem entropicRuzsaDist_le_maxEntropicRuzsaDist [Sub G] {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) :
    entropicRuzsaDist p q ≤ maxEntropicRuzsaDist p q :=
  coupling_sub_le_maxEntropicRuzsaDist hp hq (PMF.prod_map_fst p q) (PMF.prod_map_snd p q)

/-- Upper-bound characterization of `maxEntropicRuzsaDist p q` for finitely supported `p, q`. -/
theorem maxEntropicRuzsaDist_le_iff [Sub G] {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) {c : ℝ} :
    maxEntropicRuzsaDist p q ≤ c ↔
      ∀ π : PMF (G × G), π.map Prod.fst = p → π.map Prod.snd = q →
        pmfEntropy (π.map fun xy ↦ xy.1 - xy.2) - (pmfEntropy p + pmfEntropy q) / 2 ≤ c := by
  rw [maxEntropicRuzsaDist_def, csSup_le_iff (entropicRuzsaDist_couplings_bddAbove hp hq)
      (entropicRuzsaDist_couplings_nonempty p q)]
  exact ⟨fun h π h1 h2 ↦ h _ ⟨π, h1, h2, rfl⟩, fun h _ ⟨π, h1, h2, hr⟩ ↦ hr ▸ h π h1 h2⟩

end EntropicRuzsaDefs

section EntropicRuzsaProperties

variable {G : Type*} [AddCommGroup G]

/-- Entropic doubling equals $\exp(d_{\mathrm{ent}}(p, -p))$. -/
theorem entropicDoubling_eq_exp_entropicRuzsaDist_neg (p : PMF G) :
    entropicDoubling p = Real.exp (entropicRuzsaDist p (p.map Neg.neg)) := by
  rw [entropicDoubling_def, entropicRuzsaDist_def, PMF.subConv_eq_addConv_neg, PMF.map_comp,
    show Neg.neg ∘ Neg.neg = (id : G → G) by funext x; simp, PMF.map_id,
    pmfEntropy_map_of_injOn neg_injective.injOn]; congr 1; ring

/-- Symmetry of entropic Ruzsa distance: $d_{\mathrm{ent}}(p, q) = d_{\mathrm{ent}}(q, p)$. -/
theorem entropicRuzsaDist_comm (p q : PMF G) :
    entropicRuzsaDist p q = entropicRuzsaDist q p := by
  rw [entropicRuzsaDist_def, entropicRuzsaDist_def, PMF.subConv_comm_map_neg p q,
    pmfEntropy_map_of_injOn neg_injective.injOn]; ring

/-- Translation invariance of entropic Ruzsa distance under shifting either argument. -/
theorem entropicRuzsaDist_map_add_right (p q : PMF G) (a b : G) :
    entropicRuzsaDist (p.map (· + a)) (q.map (· + b)) = entropicRuzsaDist p q := by
  rw [entropicRuzsaDist_def, entropicRuzsaDist_def, PMF.subConv_map_add_right,
    pmfEntropy_map_of_injOn (add_left_injective (a - b)).injOn,
    pmfEntropy_map_of_injOn (add_left_injective a).injOn,
    pmfEntropy_map_of_injOn (add_left_injective b).injOn]

/-- Simultaneous negation invariance of entropic Ruzsa distance. -/
theorem entropicRuzsaDist_map_neg (p q : PMF G) :
    entropicRuzsaDist (p.map Neg.neg) (q.map Neg.neg) = entropicRuzsaDist p q := by
  rw [entropicRuzsaDist_def, entropicRuzsaDist_def, PMF.subConv_map_neg,
    pmfEntropy_map_of_injOn neg_injective.injOn, pmfEntropy_map_of_injOn neg_injective.injOn,
    pmfEntropy_map_of_injOn neg_injective.injOn]

/-- Subtracting an independent finitely supported variable cannot decrease entropy:
$H(p) \le H(p - q)$. -/
theorem pmfEntropy_le_pmfEntropy_subConv_left {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) :
    pmfEntropy p ≤ pmfEntropy (p.subConv q) := by
  let e : G × G ≃ G × G :=
    ⟨fun xy ↦ (xy.1 - xy.2, xy.2), fun dy ↦ (dy.1 + dy.2, dy.2),
      fun ⟨x, y⟩ ↦ by simp, fun ⟨d, y⟩ ↦ by simp⟩
  have hsub := pmfEntropy_le_add_map_fst_snd (π := (p.prod q).map e)
    (by rw [PMF.support_map, PMF.support_prod]; exact (hp.prod hq).image e)
  rw [pmfEntropy_map_equiv e, pmfEntropy_prod hp hq, PMF.map_comp, PMF.map_comp] at hsub
  have h1 : ((p.prod q).map (Prod.fst ∘ e)) = p.subConv q := rfl
  have h2 : ((p.prod q).map (Prod.snd ∘ e)) = q := PMF.prod_map_snd p q
  rw [h1, h2] at hsub; linarith

/-- Symmetric lower bound for independent difference convolution: $H(q) \le H(p - q)$. -/
theorem pmfEntropy_le_pmfEntropy_subConv_right {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) :
    pmfEntropy q ≤ pmfEntropy (p.subConv q) := by
  rw [PMF.subConv_comm_map_neg p q, pmfEntropy_map_of_injOn neg_injective.injOn]
  exact pmfEntropy_le_pmfEntropy_subConv_left hq hp

/-- Entropy difference control: $|H(p) - H(q)| \le 2\, d_{\mathrm{ent}}(p, q)$. -/
theorem abs_pmfEntropy_sub_le_two_mul_entropicRuzsaDist {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) :
    |pmfEntropy p - pmfEntropy q| ≤ 2 * entropicRuzsaDist p q := by
  rw [entropicRuzsaDist_def, abs_le]
  have h1 := pmfEntropy_le_pmfEntropy_subConv_left hp hq
  have h2 := pmfEntropy_le_pmfEntropy_subConv_right hp hq
  constructor <;> linarith

/-- Nonnegativity of entropic Ruzsa distance for finitely supported `p, q : PMF G`. -/
theorem entropicRuzsaDist_nonneg {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) : 0 ≤ entropicRuzsaDist p q := by
  linarith [abs_nonneg (pmfEntropy p - pmfEntropy q),
    abs_pmfEntropy_sub_le_two_mul_entropicRuzsaDist hp hq]

/-- Entropic Ruzsa distance to a right point mass equals half the entropy of `p`. -/
@[simp] theorem entropicRuzsaDist_pure_right (p : PMF G) (a : G) :
    entropicRuzsaDist p (PMF.pure a) = pmfEntropy p / 2 := by
  rw [entropicRuzsaDist_def, PMF.subConv_pure_right,
    pmfEntropy_map_of_injOn (sub_left_injective (b := a)).injOn, pmfEntropy_pure]; ring

/-- Entropic Ruzsa distance from a left point mass equals half the entropy of `q`. -/
@[simp] theorem entropicRuzsaDist_pure_left (a : G) (q : PMF G) :
    entropicRuzsaDist (PMF.pure a) q = pmfEntropy q / 2 := by
  rw [entropicRuzsaDist_comm, entropicRuzsaDist_pure_right]

/-- **Improved entropic Ruzsa triangle inequality**: for finitely supported `p, q, r : PMF G`,
$d^*_{\mathrm{ent}}(p, r) \le d_{\mathrm{ent}}(p, q) + d_{\mathrm{ent}}(q, r)$. -/
theorem maxEntropicRuzsaDist_le_add {p q r : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) (hr : r.support.Finite) :
    maxEntropicRuzsaDist p r ≤ entropicRuzsaDist p q + entropicRuzsaDist q r := by
  rw [maxEntropicRuzsaDist_le_iff hp hr]; intro π h1 h2
  have hπ : π.support.Finite := PMF.finite_support_of_map_fst_snd (h1 ▸ hp) (h2 ▸ hr)
  let ρ : PMF ((G × G) × G) := π.prod q
  have hρ : ρ.support.Finite := by rw [PMF.support_prod]; exact hπ.prod hq
  let f : (G × G) × G ≃ G × G × G :=
    ⟨fun xzy ↦ (xzy.1.1 - xzy.2, xzy.1.2, xzy.1.1 - xzy.1.2),
     fun abc ↦ ((abc.2.2 + abc.2.1, abc.2.1), abc.2.2 + abc.2.1 - abc.1),
     fun ⟨⟨x, z⟩, y⟩ ↦ by ext <;> dsimp <;> abel,
     fun ⟨a, b, c⟩ ↦ by ext <;> dsimp <;> abel⟩
  have hsub := pmfEntropy_submodularity (π := ρ.map f)
    (by rw [PMF.support_map]; exact hρ.image f)
  rw [pmfEntropy_map_equiv f ρ, pmfEntropy_prod hπ hq, PMF.map_comp, PMF.map_comp,
    PMF.map_comp] at hsub
  have hC : ρ.map ((fun t : G × G × G ↦ t.2.2) ∘ f) = π.map fun xz ↦ xz.1 - xz.2 := by
    have hcomp : ((fun t : G × G × G ↦ t.2.2) ∘ f) = (fun xz : G × G ↦ xz.1 - xz.2) ∘ Prod.fst :=
      rfl
    rw [hcomp, ← PMF.map_comp, PMF.prod_map_fst]
  have hBC_ent : pmfEntropy (ρ.map ((fun t : G × G × G ↦ (t.2.1, t.2.2)) ∘ f)) = pmfEntropy π := by
    let eBC : G × G ≃ G × G :=
      ⟨fun xz ↦ (xz.2, xz.1 - xz.2), fun bc ↦ (bc.2 + bc.1, bc.1),
        fun ⟨x, z⟩ ↦ by ext <;> dsimp; abel, fun ⟨b, c⟩ ↦ by ext <;> dsimp; abel⟩
    have hcomp : ((fun t : G × G × G ↦ (t.2.1, t.2.2)) ∘ f) = eBC ∘ Prod.fst := rfl
    rw [hcomp, ← PMF.map_comp, PMF.prod_map_fst, pmfEntropy_map_equiv eBC]
  have hAC_le : pmfEntropy (ρ.map ((fun t : G × G × G ↦ (t.1, t.2.2)) ∘ f)) ≤
      pmfEntropy (p.subConv q) + pmfEntropy (q.subConv r) := by
    let eAC : G × G ≃ G × G :=
      ⟨fun uv ↦ (uv.1, uv.2 - uv.1), fun uw ↦ (uw.1, uw.1 + uw.2),
        fun ⟨u, v⟩ ↦ by ext <;> dsimp; abel, fun ⟨u, w⟩ ↦ by ext <;> dsimp; abel⟩
    have hAC_fin : (ρ.map (eAC ∘ (fun t : G × G × G ↦ (t.1, t.2.2)) ∘ f)).support.Finite := by
      rw [PMF.support_map]; exact hρ.image _
    calc pmfEntropy (ρ.map ((fun t : G × G × G ↦ (t.1, t.2.2)) ∘ f))
        = pmfEntropy ((ρ.map ((fun t : G × G × G ↦ (t.1, t.2.2)) ∘ f)).map eAC) :=
          (pmfEntropy_map_equiv eAC _).symm
      _ = pmfEntropy (ρ.map (eAC ∘ (fun t : G × G × G ↦ (t.1, t.2.2)) ∘ f)) := by rw [PMF.map_comp]
      _ ≤ pmfEntropy ((ρ.map (eAC ∘ (fun t : G × G × G ↦ (t.1, t.2.2)) ∘ f)).map Prod.fst) +
          pmfEntropy ((ρ.map (eAC ∘ (fun t : G × G × G ↦ (t.1, t.2.2)) ∘ f)).map Prod.snd) :=
          pmfEntropy_le_add_map_fst_snd hAC_fin
      _ = pmfEntropy (p.subConv q) + pmfEntropy (q.subConv r) := by
          rw [PMF.map_comp, PMF.map_comp]
          have hfst : ρ.map (Prod.fst ∘ eAC ∘ (fun t : G × G × G ↦ (t.1, t.2.2)) ∘ f) =
              p.subConv q := by
            rw [PMF.subConv_def, ← h1, ← PMF.map_id q, ← PMF.prod_map, PMF.map_comp]; rfl
          have hsnd : ρ.map (Prod.snd ∘ eAC ∘ (fun t : G × G × G ↦ (t.1, t.2.2)) ∘ f) =
              q.subConv r := by
            rw [PMF.subConv_def, ← h2, ← PMF.map_id q, ← PMF.prod_map, PMF.map_comp,
              ← PMF.prod_comm π q, PMF.map_comp]
            congr 1; funext ⟨⟨x, z⟩, y⟩; dsimp [eAC, f]; abel
          rw [hfst, hsnd]
  rw [hC, hBC_ent] at hsub; rw [entropicRuzsaDist_def, entropicRuzsaDist_def]; linarith

/-- **Entropic Ruzsa triangle inequality**: for finitely supported `p, q, r : PMF G`,
$d_{\mathrm{ent}}(p, r) \le d_{\mathrm{ent}}(p, q) + d_{\mathrm{ent}}(q, r)$. -/
theorem entropicRuzsaDist_triangle {p q r : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) (hr : r.support.Finite) :
    entropicRuzsaDist p r ≤ entropicRuzsaDist p q + entropicRuzsaDist q r :=
  (entropicRuzsaDist_le_maxEntropicRuzsaDist hp hr).trans (maxEntropicRuzsaDist_le_add hp hq hr)

/-- Maximal entropic Ruzsa distance is controlled by three times the independent distance:
$d^*_{\mathrm{ent}}(p, q) \le 3\, d_{\mathrm{ent}}(p, q)$. -/
theorem maxEntropicRuzsaDist_le_three_mul {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) :
    maxEntropicRuzsaDist p q ≤ 3 * entropicRuzsaDist p q := by
  have h1 := maxEntropicRuzsaDist_le_add hp hq hq
  have h2 := entropicRuzsaDist_triangle hq hp hq
  rw [entropicRuzsaDist_comm q p] at h2; linarith

/-- Entropic Ruzsa distance is invariant under additive group isomorphisms. -/
theorem entropicRuzsaDist_map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H) (p q : PMF G) :
    entropicRuzsaDist (p.map e) (q.map e) = entropicRuzsaDist p q := by
  rw [entropicRuzsaDist_def, entropicRuzsaDist_def, ← PMF.map_subConv_hom (map_sub e),
    pmfEntropy_map_of_injOn e.injective.injOn, pmfEntropy_map_of_injOn e.injective.injOn,
    pmfEntropy_map_of_injOn e.injective.injOn]

/-- **Kaimanovich–Vershik sum perturbation bound**: for finitely supported `p, q, r : PMF G`,
$d_{\mathrm{ent}}(p, q + r) - d_{\mathrm{ent}}(p, q) \le \frac{1}{2}(H(q + r) - H(q))$. -/
theorem entropicRuzsaDist_addConv_sub_le {p q r : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) (hr : r.support.Finite) :
    entropicRuzsaDist p (q.addConv r) - entropicRuzsaDist p q ≤
      (pmfEntropy (q.addConv r) - pmfEntropy q) / 2 := by
  let P : PMF ((G × G) × G) := (p.prod q).prod r
  have h1 : P.map (fun t ↦ (t.1.1 - t.1.2, t.2)) = (p.subConv q).prod r := by
    change P.map (Prod.map (fun u : G × G ↦ u.1 - u.2) id) = _; rw [PMF.prod_map, PMF.map_id]; rfl
  have h2 : P.map (fun t ↦ (t.1.1, t.1.2 + t.2)) = p.prod (q.addConv r) := by
    rw [PMF.addConv_def, ← PMF.map_id p, ← PMF.prod_map, ← PMF.prod_assoc p q r, PMF.map_comp]; rfl
  have hsub := pmfEntropy_submodularity_of_eq P
    (fun t ↦ (t.1.1 - t.1.2, t.2)) (fun t ↦ (t.1.1, t.1.2 + t.2))
    (fun u ↦ u.1 - u.2) (fun v ↦ v.1 - v.2)
    (by rw [h1, PMF.support_prod]; exact (PMF.finite_support_subConv hp hq).prod hr)
    (by rw [h2, PMF.support_prod]; exact hp.prod (PMF.finite_support_addConv hq hr))
    (fun t _ ↦ by dsimp; abel)
  have hinj : Function.Injective fun t : (G × G) × G ↦
      ((t.1.1 - t.1.2, t.2), (t.1.1, t.1.2 + t.2)) := by
    rintro ⟨⟨x₁, y₁⟩, z₁⟩ ⟨⟨x₂, y₂⟩, z₂⟩ h
    obtain ⟨⟨hxy, rfl⟩, ⟨rfl, _⟩⟩ := by simpa [Prod.ext_iff] using h
    exact Prod.ext (Prod.ext rfl (sub_right_inj.1 hxy)) rfl
  have hcom : P.map ((fun u : G × G ↦ u.1 - u.2) ∘ fun t ↦ (t.1.1 - t.1.2, t.2)) =
      p.subConv (q.addConv r) := by
    rw [PMF.subConv_def, ← h2, PMF.map_comp]; congr 1; funext t; dsimp; abel
  have hpq : (p.prod q).support.Finite := by rw [PMF.support_prod]; exact hp.prod hq
  rw [pmfEntropy_map_of_injOn hinj.injOn, pmfEntropy_prod hpq hr, pmfEntropy_prod hp hq,
    h1, h2, hcom, pmfEntropy_prod (PMF.finite_support_subConv hp hq) hr,
    pmfEntropy_prod hp (PMF.finite_support_addConv hq hr)] at hsub
  rw [entropicRuzsaDist_def, entropicRuzsaDist_def]; linarith

end EntropicRuzsaProperties

section SubgroupFormulas

variable {G : Type*} [AddCommGroup G]

private lemma uniformFinset_subgroup_map_neg (H : AddSubgroup G) (H_fin : Finset G)
    (hH : (H : Set G) = (H_fin : Set G)) (hHne : H_fin.Nonempty) :
    (PMF.uniformFinset H_fin hHne).map Neg.neg = PMF.uniformFinset H_fin hHne := by
  classical
  ext g; rw [PMF.map_apply, tsum_eq_single (-g) fun x hx ↦ by
    simp [show g ≠ -x from fun h ↦ hx (by rw [h, neg_neg])]]
  have hmem : -g ∈ H_fin ↔ g ∈ H_fin := by
    simp_rw [← Finset.mem_coe, ← hH, SetLike.mem_coe]; exact H.neg_mem_iff
  by_cases hg : g ∈ H_fin <;> simp [hg, hmem]

/-- Difference convolution of uniform laws on finite subgroups `H₁, H₂ ≤ G` is uniform on
`H₁ ⊔ H₂`. -/
theorem subConv_uniformFinset_subgroup (H₁ H₂ : AddSubgroup G) (H₁_fin H₂_fin Hsup_fin : Finset G)
    (h1 : (H₁ : Set G) = H₁_fin) (h2 : (H₂ : Set G) = H₂_fin)
    (hsup : ((H₁ ⊔ H₂ : AddSubgroup G) : Set G) = Hsup_fin)
    (h1ne : H₁_fin.Nonempty) (h2ne : H₂_fin.Nonempty) (hsupne : Hsup_fin.Nonempty) :
    (PMF.uniformFinset H₁_fin h1ne).subConv (PMF.uniformFinset H₂_fin h2ne) =
      PMF.uniformFinset Hsup_fin hsupne := by
  classical
  set p := (PMF.uniformFinset H₁_fin h1ne).subConv (PMF.uniformFinset H₂_fin h2ne)
  have hzero : ∀ x ∉ Hsup_fin, p x = 0 := fun x hx ↦ (p.apply_eq_zero_iff x).2 fun hm ↦ hx <| by
    rw [PMF.support_subConv, PMF.support_uniformFinset, PMF.support_uniformFinset] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.1 hm
    rw [← Finset.mem_coe, ← hsup, SetLike.mem_coe]
    exact sub_mem ((le_sup_left : H₁ ≤ H₁ ⊔ H₂) (by rwa [← SetLike.mem_coe, h1]))
      ((le_sup_right : H₂ ≤ H₁ ⊔ H₂) (by rwa [← SetLike.mem_coe, h2]))
  have hconst : ∀ x ∈ Hsup_fin, p x = p 0 := fun x hx ↦ by
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := AddSubgroup.mem_sup.1 (by rwa [← SetLike.mem_coe, hsup])
    rw [PMF.subConv_apply, PMF.subConv_apply, ← (Equiv.addRight a₁).tsum_eq]
    refine tsum_congr fun y ↦ ?_
    have h1i : y + a₁ ∈ H₁_fin ↔ y ∈ H₁_fin := by
      simp_rw [← Finset.mem_coe, ← h1, SetLike.mem_coe]; exact H₁.add_mem_cancel_right ha₁
    have h2i : y + a₁ - (a₁ + a₂) ∈ H₂_fin ↔ y ∈ H₂_fin := by
      rw [show y + a₁ - (a₁ + a₂) = y - a₂ by abel, sub_eq_add_neg]
      simp_rw [← Finset.mem_coe, ← h2, SetLike.mem_coe]
      exact H₂.add_mem_cancel_right (H₂.neg_mem ha₂)
    rw [sub_zero]; by_cases hy1 : y ∈ H₁_fin <;> by_cases hy2 : y ∈ H₂_fin <;>
      simp [hy1, hy2, h1i, h2i, PMF.uniformFinset_apply]
  have hp0 : p 0 = (#Hsup_fin : ℝ≥0∞)⁻¹ := by
    have hsum : (#Hsup_fin : ℝ≥0∞) * p 0 = 1 := by
      rw [← p.tsum_coe, tsum_eq_sum (s := Hsup_fin) hzero, Finset.sum_congr rfl hconst,
        Finset.sum_const, nsmul_eq_mul]
    have hne : (#Hsup_fin : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hsupne.card_pos.ne'
    exact (ENNReal.mul_right_inj hne (ENNReal.natCast_ne_top _)).1
      (hsum.trans (ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _)).symm)
  ext x; by_cases hx : x ∈ Hsup_fin
  · rw [hconst x hx, hp0, PMF.uniformFinset_apply_of_mem hsupne hx]
  · rw [hzero x hx, PMF.uniformFinset_apply_of_notMem hsupne hx]

/-- Additive convolution of uniform laws on finite subgroups `H₁, H₂ ≤ G` is uniform on
`H₁ ⊔ H₂`. -/
theorem addConv_uniformFinset_subgroup (H₁ H₂ : AddSubgroup G) (H₁_fin H₂_fin Hsup_fin : Finset G)
    (h1 : (H₁ : Set G) = H₁_fin) (h2 : (H₂ : Set G) = H₂_fin)
    (hsup : ((H₁ ⊔ H₂ : AddSubgroup G) : Set G) = Hsup_fin)
    (h1ne : H₁_fin.Nonempty) (h2ne : H₂_fin.Nonempty) (hsupne : Hsup_fin.Nonempty) :
    (PMF.uniformFinset H₁_fin h1ne).addConv (PMF.uniformFinset H₂_fin h2ne) =
      PMF.uniformFinset Hsup_fin hsupne := by
  rw [← uniformFinset_subgroup_map_neg H₂ H₂_fin h2 h2ne, ← PMF.subConv_eq_addConv_neg,
    subConv_uniformFinset_subgroup H₁ H₂ H₁_fin H₂_fin Hsup_fin h1 h2 hsup h1ne h2ne hsupne]

private lemma uniformFinset_subgroup_map_mk (H : AddSubgroup G) (H_fin : Finset G)
    (hH : (H : Set G) = (H_fin : Set G)) (hHne : H_fin.Nonempty) :
    (PMF.uniformFinset H_fin hHne).map (QuotientAddGroup.mk' H) = PMF.pure 0 := by
  classical
  rw [← PMF.map_const (PMF.uniformFinset H_fin hHne) (0 : G ⧸ H)]; ext y
  simp only [PMF.map_apply]; refine tsum_congr fun g ↦ ?_
  by_cases hg : g ∈ H_fin
  · have h0 : QuotientAddGroup.mk' H g = 0 :=
      (QuotientAddGroup.eq_zero_iff g).2 (by rwa [← SetLike.mem_coe, hH])
    rw [h0]; rfl
  · simp [PMF.uniformFinset_apply_of_notMem hHne hg]

/-- Adding an independent uniform random variable on a finite subgroup `H` gives
$H(p + U_H) = H(\pi(p)) + \log |H|$, where $\pi : G \to G / H$ is the quotient homomorphism. -/
theorem pmfEntropy_addConv_uniformOfSubgroup {p : PMF G} (hp : p.support.Finite)
    (H : AddSubgroup G) (H_fin : Finset G) (hH : (H : Set G) = (H_fin : Set G))
    (hHne : H_fin.Nonempty) :
    pmfEntropy (p.addConv (PMF.uniformFinset H_fin hHne)) =
      pmfEntropy (p.map (QuotientAddGroup.mk' H)) + Real.log #H_fin := by
  classical
  let uH := PMF.uniformFinset H_fin hHne
  let π := QuotientAddGroup.mk' H
  have hconv_fin : (p.addConv uH).support.Finite :=
    PMF.finite_support_addConv hp (PMF.finite_support_uniformFinset H_fin hHne)
  have hconv_apply : ∀ g : G, p.addConv uH g = p.map π (π g) * (#H_fin : ℝ≥0∞)⁻¹ := fun g ↦ by
    rw [PMF.addConv_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    have hiff : g - x ∈ H_fin ↔ π g = π x := by
      rw [← Finset.mem_coe, ← hH, SetLike.mem_coe, show π g = π x ↔ -g + x ∈ H from
        QuotientAddGroup.eq, show -g + x = -(g - x) by abel, H.neg_mem_iff]
    by_cases hgx : g - x ∈ H_fin
    · simp [uH, hgx, hiff.1 hgx]
    · simp [uH, hgx, mt hiff.2 hgx]
  have hconv_map : (p.addConv uH).map π = p.map π := by
    rw [PMF.map_addConv_hom (fun x y ↦ map_add π x y),
      uniformFinset_subgroup_map_mk H H_fin hH hHne, PMF.addConv_pure_right,
      show (fun x : G ⧸ H ↦ x + 0) = id from funext add_zero, PMF.map_id]
  have hπ_fin : (p.map π).support.Finite := by rw [PMF.support_map]; exact hp.image π
  have hgroup := pmfEntropy_grouping hconv_fin π (s := hπ_fin.toFinset) (by rw [hconv_map]; simp)
  have hfib_ent : ∀ y ∈ hπ_fin.toFinset,
      (if hy : (p.addConv uH).map π y ≠ 0 then
        ((p.addConv uH).map π y).toReal * pmfEntropy ((p.addConv uH).fiberCond π y hy) else 0) =
      (p.map π y).toReal * Real.log #H_fin := fun y hy ↦ by
    have hy0 : p.map π y ≠ 0 := ((p.map π).mem_support_iff y).1 (hπ_fin.mem_toFinset.1 hy)
    have hy' : (p.addConv uH).map π y ≠ 0 := by rwa [hconv_map]
    rw [dite_eq_left hy', hconv_map]
    obtain ⟨g₀, hg₀⟩ := QuotientAddGroup.mk_surjective y
    have hπg₀ : π g₀ = y := hg₀
    let C : Finset G := H_fin.image (g₀ + ·)
    have hCne : C.Nonempty := hHne.image _
    have hfib_eq : (p.addConv uH).fiberCond π y hy' = PMF.uniformFinset C hCne := by
      ext g; rw [PMF.fiberCond_apply, hconv_map, PMF.uniformFinset_apply]
      have hcardC : #C = #H_fin := Finset.card_image_of_injective H_fin (add_right_injective g₀)
      have hmemC : g ∈ C ↔ π g = y := by
        rw [← hπg₀]; simp only [C, Finset.mem_image]; constructor
        · rintro ⟨h, hh, rfl⟩
          have hhH : h ∈ H := by rw [← SetLike.mem_coe, hH]; exact hh
          simp [π, map_add, (QuotientAddGroup.eq_zero_iff h).2 hhH]
        · intro hπg
          have hsub : g - g₀ ∈ H := by
            have heq : -g₀ + g ∈ H := QuotientAddGroup.eq.1 hπg.symm
            rwa [show -g₀ + g = g - g₀ by abel] at heq
          refine ⟨g - g₀, ?_, by abel⟩; rw [← Finset.mem_coe, ← hH]; exact hsub
      by_cases hπg : π g = y
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, hπg, Set.indicator_of_mem,
          hmemC.2 hπg, Finset.mem_coe, hcardC]
        rw [hconv_apply g, hπg, mul_right_comm,
          ENNReal.mul_inv_cancel hy0 ((p.map π).apply_ne_top _), one_mul]
      · simp [Set.mem_preimage, Set.mem_singleton_iff, hπg, mt hmemC.1 hπg]
    rw [hfib_eq, pmfEntropy_uniformFinset C hCne,
      Finset.card_image_of_injective H_fin (add_right_injective g₀)]
  rw [hgroup]
  have hsum_eq : ∑ y ∈ hπ_fin.toFinset,
      (if hy : (p.addConv uH).map π y ≠ 0 then
        ((p.addConv uH).map π y).toReal * pmfEntropy ((p.addConv uH).fiberCond π y hy) else 0) =
      Real.log #H_fin := by
    calc ∑ y ∈ hπ_fin.toFinset,
            (if hy : (p.addConv uH).map π y ≠ 0 then
              ((p.addConv uH).map π y).toReal * pmfEntropy ((p.addConv uH).fiberCond π y hy) else 0)
        = ∑ y ∈ hπ_fin.toFinset, (p.map π y).toReal * Real.log #H_fin :=
          Finset.sum_congr rfl hfib_ent
      _ = (∑ y ∈ hπ_fin.toFinset, (p.map π y).toReal) * Real.log #H_fin := (Finset.sum_mul ..).symm
      _ = Real.log #H_fin := by rw [sum_toReal_eq_one_of_support_subset (by simp), one_mul]
  rw [hsum_eq, hconv_map]

/-- Exact formula for the entropic Ruzsa distance to the uniform distribution on a finite subgroup:
$d_{\mathrm{ent}}(p, U_H) = H(\pi(p)) + \frac{1}{2}(\log |H| - H(p))$. -/
theorem entropicRuzsaDist_uniformOfSubgroup {p : PMF G} (hp : p.support.Finite)
    (H : AddSubgroup G) (H_fin : Finset G) (hH : (H : Set G) = (H_fin : Set G))
    (hHne : H_fin.Nonempty) :
    entropicRuzsaDist p (PMF.uniformFinset H_fin hHne) =
      pmfEntropy (p.map (QuotientAddGroup.mk' H)) + (Real.log #H_fin - pmfEntropy p) / 2 := by
  rw [entropicRuzsaDist_def, PMF.subConv_eq_addConv_neg,
    uniformFinset_subgroup_map_neg H H_fin hH hHne,
    pmfEntropy_addConv_uniformOfSubgroup hp H H_fin hH hHne,
    pmfEntropy_uniformFinset H_fin hHne]; ring

/-- Quotient entropy is controlled by twice the entropic Ruzsa distance to `U_H`:
$H(\pi(p)) \le 2\, d_{\mathrm{ent}}(p, U_H)$. -/
theorem pmfEntropy_quotient_le_two_mul_entropicRuzsaDist_subgroup {p : PMF G}
    (hp : p.support.Finite) (H : AddSubgroup G) (H_fin : Finset G)
    (hH : (H : Set G) = (H_fin : Set G)) (hHne : H_fin.Nonempty) :
    pmfEntropy (p.map (QuotientAddGroup.mk' H)) ≤
      2 * entropicRuzsaDist p (PMF.uniformFinset H_fin hHne) := by
  have heq := entropicRuzsaDist_uniformOfSubgroup hp H H_fin hH hHne
  have habs := abs_pmfEntropy_sub_le_two_mul_entropicRuzsaDist hp
    (PMF.finite_support_uniformFinset H_fin hHne)
  rw [pmfEntropy_uniformFinset H_fin hHne, abs_le] at habs; linarith

/-- The entropic Ruzsa self-distance of the uniform distribution on a finite subgroup vanishes. -/
theorem entropicRuzsaDist_uniformOfSubgroup_self (H : AddSubgroup G) (H_fin : Finset G)
    (hH : (H : Set G) = (H_fin : Set G)) (hHne : H_fin.Nonempty) :
    entropicRuzsaDist (PMF.uniformFinset H_fin hHne) (PMF.uniformFinset H_fin hHne) = 0 := by
  rw [entropicRuzsaDist_uniformOfSubgroup (PMF.finite_support_uniformFinset H_fin hHne) H H_fin
      hH hHne, uniformFinset_subgroup_map_mk H H_fin hH hHne, pmfEntropy_pure,
    pmfEntropy_uniformFinset H_fin hHne]; ring

/-- For any finitely supported `p` and finite subgroup `H`, maximal and independent entropic Ruzsa
distances to `U_H` coincide: $d^*_{\mathrm{ent}}(p, U_H) = d_{\mathrm{ent}}(p, U_H)$. -/
theorem maxEntropicRuzsaDist_uniformOfSubgroup {p : PMF G} (hp : p.support.Finite)
    (H : AddSubgroup G) (H_fin : Finset G) (hH : (H : Set G) = (H_fin : Set G))
    (hHne : H_fin.Nonempty) :
    maxEntropicRuzsaDist p (PMF.uniformFinset H_fin hHne) =
      entropicRuzsaDist p (PMF.uniformFinset H_fin hHne) := by
  have huH := PMF.finite_support_uniformFinset H_fin hHne
  refine le_antisymm ?_ (entropicRuzsaDist_le_maxEntropicRuzsaDist hp huH)
  calc maxEntropicRuzsaDist p (PMF.uniformFinset H_fin hHne)
      ≤ entropicRuzsaDist p (PMF.uniformFinset H_fin hHne) +
        entropicRuzsaDist (PMF.uniformFinset H_fin hHne) (PMF.uniformFinset H_fin hHne) :=
        maxEntropicRuzsaDist_le_add hp huH huH
    _ = entropicRuzsaDist p (PMF.uniformFinset H_fin hHne) := by
        rw [entropicRuzsaDist_uniformOfSubgroup_self H H_fin hH hHne, add_zero]

end SubgroupFormulas

section EnergyDoubling

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Energy lower bound on entropic doubling**: for every nonempty finite subset $A$ of an
additive commutative group, $|A|^3 / \mathrm{E}[A] \le \sigma_{\mathrm{ent}}[A]$. -/
theorem card_cube_div_addEnergy_le_entropicDoublingFinset {A : Finset G} (hA : A.Nonempty) :
    (#A : ℝ) ^ 3 / (E[A] : ℝ) ≤ entropicDoublingFinset A hA := by
  let u := PMF.uniformFinset A hA; let p := u.addConv u
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hEpos : (0 : ℝ) < (E[A] : ℝ) := Nat.cast_pos.mpr (Finset.addEnergy_self_pos hA)
  have hp_supp : p.support ⊆ ((A + A : Finset G) : Set G) := by simp [p, u, Finset.coe_add]
  have hp_apply : ∀ x : G, (p x).toReal =
      (#{xy ∈ A ×ˢ A | xy.1 + xy.2 = x} : ℝ) / (#A : ℝ) ^ 2 := fun x ↦ by
    have htsum : p x =
        ∑ xy ∈ A ×ˢ A, if x = xy.1 + xy.2 then (#A : ℝ≥0∞)⁻¹ * (#A : ℝ≥0∞)⁻¹ else 0 := by
      dsimp only [p]; rw [PMF.addConv_def, PMF.map_apply, tsum_eq_sum (s := A ×ˢ A) fun xy hxy ↦ by
        simp only [PMF.prod_apply, u, PMF.uniformFinset_apply, Finset.mem_product,
          not_and_or] at hxy ⊢
        rcases hxy with h1 | h2
        · simp [h1]
        · simp [h2]]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      rcases Finset.mem_product.1 hxy with ⟨h1, h2⟩; simp [u, h1, h2]
    have hcard_eq :
        ∑ xy ∈ A ×ˢ A, (if x = xy.1 + xy.2 then (#A : ℝ≥0∞)⁻¹ * (#A : ℝ≥0∞)⁻¹ else 0) =
        (#{xy ∈ A ×ˢ A | xy.1 + xy.2 = x} : ℝ≥0∞) * ((#A : ℝ≥0∞)⁻¹ * (#A : ℝ≥0∞)⁻¹) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfil : (A ×ˢ A).filter (fun xy ↦ x = xy.1 + xy.2) =
          (A ×ˢ A).filter (fun xy ↦ xy.1 + xy.2 = x) := by ext xy; simp [eq_comm]
      rw [hfil]
    rw [htsum, hcard_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, sq, mul_inv]
  let S : ℝ := (E[A] : ℝ) / (#A : ℝ) ^ 4
  have hSpos : 0 < S := div_pos hEpos (pow_pos hApos 4)
  have hsum_sq : ∑ x ∈ A + A, (p x).toReal ^ 2 = S := by
    simp_rw [hp_apply, div_pow, ← Finset.sum_div]
    rw [show (∑ x ∈ A + A, (#{xy ∈ A ×ˢ A | xy.1 + xy.2 = x} : ℝ) ^ 2) = (E[A] : ℝ) by
      rw [Finset.addEnergy_eq_sum_sq']; push_cast; rfl]; dsimp [S]; ring
  have hjensen : -Real.log S ≤ pmfEntropy p := by
    have hle : ∑ x ∈ A + A, (p x).toReal * Real.log ((p x).toReal / S) ≤ 0 := by
      calc ∑ x ∈ A + A, (p x).toReal * Real.log ((p x).toReal / S)
          ≤ ∑ x ∈ A + A, (p x).toReal * ((p x).toReal / S - 1) := Finset.sum_le_sum fun x _ ↦ by
            by_cases hpx : p x = 0
            · simp [hpx]
            · have hpos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
              exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpos hSpos))
                hpos.le
        _ = (∑ x ∈ A + A, (p x).toReal ^ 2) / S - ∑ x ∈ A + A, (p x).toReal := by
            rw [Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = 0 := by
            rw [hsum_sq, div_self hSpos.ne', sum_toReal_eq_one_of_support_subset hp_supp, sub_self]
    have hlhs : ∑ x ∈ A + A, (p x).toReal * Real.log ((p x).toReal / S) =
        -pmfEntropy p - Real.log S := by
      rw [pmfEntropy_eq_sum_finset hp_supp, ← Finset.sum_neg_distrib,
        show Real.log S = ∑ x ∈ A + A, (p x).toReal * Real.log S by
          rw [← Finset.sum_mul, sum_toReal_eq_one_of_support_subset hp_supp, one_mul],
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hpx : p x = 0
      · simp [hpx]
      · rw [Real.log_div (ENNReal.toReal_pos hpx (p.apply_ne_top x)).ne' hSpos.ne',
          Real.negMulLog]; ring
    linarith
  have hlog : Real.log ((#A : ℝ) ^ 3 / (E[A] : ℝ)) ≤ pmfEntropy p - pmfEntropy u := by
    rw [pmfEntropy_uniformFinset A hA]
    have hS_eq : -Real.log S - Real.log #A = Real.log ((#A : ℝ) ^ 3 / (E[A] : ℝ)) := by
      dsimp [S]; rw [Real.log_div hEpos.ne' (pow_pos hApos 4).ne', Real.log_pow,
        Real.log_div (pow_pos hApos 3).ne' hEpos.ne', Real.log_pow]; push_cast; ring
    linarith
  rw [entropicDoublingFinset_def, entropicDoubling_def]
  exact (Real.exp_log (div_pos (pow_pos hApos 3) hEpos)).symm.trans_le (Real.exp_le_exp.mpr hlog)

/-- **Combinatorial doubling upper bound on entropic doubling**: for every nonempty finite subset
$A$ of an additive commutative group, $\sigma_{\mathrm{ent}}[A] \le \sigma[A]$. -/
theorem entropicDoublingFinset_le_addConst {A : Finset G} (hA : A.Nonempty) :
    entropicDoublingFinset A hA ≤ (σ[A] : ℝ) := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hAApos : (0 : ℝ) < #(A + A) := Nat.cast_pos.mpr (hA.add hA).card_pos
  have hsupp : ((PMF.uniformFinset A hA).addConv (PMF.uniformFinset A hA)).support ⊆
      ((A + A : Finset G) : Set G) := by simp [Finset.coe_add]
  have hle : pmfEntropy ((PMF.uniformFinset A hA).addConv (PMF.uniformFinset A hA)) -
      pmfEntropy (PMF.uniformFinset A hA) ≤ Real.log (σ[A] : ℝ) := by
    have hσ : (σ[A] : ℝ) = (#(A + A) : ℝ) / (#A : ℝ) := by simp [Finset.addConst]
    rw [pmfEntropy_uniformFinset A hA, hσ, Real.log_div hAApos.ne' hApos.ne']
    linarith [pmfEntropy_le_log_card hsupp]
  rw [entropicDoublingFinset_def, entropicDoubling_def]
  have hσ_pos : (0 : ℝ) < (σ[A] : ℝ) := by simpa [Finset.addConst] using div_pos hAApos hApos
  exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hσ_pos)

/-- **Bipartite entropic-to-combinatorial Ruzsa distance bound**: for nonempty finite subsets
$A, B$ of an additive commutative group, $d_{\mathrm{ent}}(U_A, U_B) \le d(A, B)$. -/
theorem entropicRuzsaDist_uniformFinset_le_addRuzsaDist {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset B hB) ≤
      Finset.addRuzsaDist A B := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hBpos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hABpos : (0 : ℝ) < #(A - B) := Nat.cast_pos.mpr (hA.sub hB).card_pos
  have hsupp : ((PMF.uniformFinset A hA).subConv (PMF.uniformFinset B hB)).support ⊆
      ((A - B : Finset G) : Set G) := by simp [Finset.coe_sub]
  rw [entropicRuzsaDist_def, Finset.addRuzsaDist_def, pmfEntropy_uniformFinset A hA,
    pmfEntropy_uniformFinset B hB,
    Real.log_div hABpos.ne' (Real.sqrt_pos.mpr (mul_pos hApos hBpos)).ne',
    Real.log_sqrt (mul_nonneg hApos.le hBpos.le), Real.log_mul hApos.ne' hBpos.ne']
  linarith [pmfEntropy_le_log_card hsupp]

end EnergyDoubling

section Witnesses

/-- Concrete witness on `ℤ`: the singleton `{0}` has entropic doubling `1`. -/
theorem entropicDoublingFinset_singleton_zero_int :
    entropicDoublingFinset ({0} : Finset ℤ) (Finset.singleton_nonempty 0) = 1 := by
  rw [entropicDoublingFinset_def, entropicDoubling_def, PMF.uniformFinset_singleton,
    PMF.addConv_pure_right, PMF.pure_map, pmfEntropy_pure, pmfEntropy_pure, sub_self, Real.exp_zero]

/-- Concrete witness on `ℤ`: the two-element set `{0, 1}` has strictly positive entropic Ruzsa
self-distance. -/
theorem entropicRuzsaDist_pair_int_pos :
    0 < entropicRuzsaDist (PMF.uniformFinset ({0, 1} : Finset ℤ) (by simp))
      (PMF.uniformFinset ({0, 1} : Finset ℤ) (by simp)) := by
  let A : Finset ℤ := {0, 1}; have hA : A.Nonempty := by simp [A]
  let u : PMF ℤ := PMF.uniformFinset A hA; have hAcard : #A = 2 := by decide
  have hsupp : (u.subConv u).support ⊆ ({-1, 0, 1} : Finset ℤ) := by
    intro z hz; rw [PMF.support_subConv, PMF.support_uniformFinset] at hz
    rcases Set.mem_sub.1 hz with ⟨a, ha, b, hb, rfl⟩
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  have hval : ∀ z : ℤ, (u.subConv u z).toReal =
      (u 0).toReal * (u (-z)).toReal + (u 1).toReal * (u (1 - z)).toReal := fun z ↦ by
    rw [PMF.subConv_apply, tsum_eq_sum (s := A) fun x hx ↦ by
        simp [(u.apply_eq_zero_iff x).2 (by simpa [u] using hx)],
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), zero_sub,
      ENNReal.toReal_add (ENNReal.mul_ne_top (u.apply_ne_top _) (u.apply_ne_top _))
        (ENNReal.mul_ne_top (u.apply_ne_top _) (u.apply_ne_top _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hu : ∀ t : ℤ, (u t).toReal = if t = 0 ∨ t = 1 then (2 : ℝ)⁻¹ else 0 := fun t ↦ by
    by_cases ht : t ∈ A
    · rw [PMF.uniformFinset_apply_of_mem hA ht, hAcard, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ite_eq_left (by simpa [A] using ht)]; norm_num
    · rw [PMF.uniformFinset_apply_of_notMem hA ht, ENNReal.toReal_zero,
        ite_eq_right (by simpa [A] using ht)]
  have hHsub : pmfEntropy (u.subConv u) = (3 / 2 : ℝ) * Real.log 2 := by
    rw [pmfEntropy_eq_sum_finset hsupp,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hval (-1), hval 0, hval 1]
    simp only [hu, Real.negMulLog]; norm_num
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, h4]; ring
  rw [entropicRuzsaDist_def, hHsub, pmfEntropy_uniformFinset A hA, hAcard]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  push_cast; linarith
end Witnesses
end InformationTheory
end
