/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.EntropicPFR

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Directional Entropic Polynomial Freiman–Ruzsa Conjecture and Quotient Entropy Identity

Formalizes the quotient/orthogonal-complement entropy identity for sums with a uniform subgroup
distribution over elementary abelian $2$-groups, the unconditional $c_1 \ge 11$ regime from
entropic PFR, and the open directional entropic Polynomial Freiman–Ruzsa conjecture
(`Additive.EntropicDirectionalPFRConjecture`) formulated by Abbe, Sandon, Shashkov, and Viazovska
(2024) in connection with strong Shannon capacity of Reed–Muller codes. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Additive.orthComplementZModTwo`: orthogonal complement $G^\perp \le \mathbb{F}_2^\iota$ of a
  linear subspace $G \le \mathbb{F}_2^\iota$ with respect to the standard dot product.
* `Additive.quotientEquivOrthComplement`: canonical $\mathbb{F}_2$-linear isomorphism
  $\mathbb{F}_2^\iota / G \xrightarrow{\sim} G^\perp$.
* `Additive.orthProjZModTwo`: canonical linear projection $\mathbb{F}_2^\iota \to G^\perp$
  factoring through $\mathbb{F}_2^\iota / G$.
* `Additive.EntropicDirectionalPFRConjecture`: canonical `Prop` statement of the open directional
  entropic PFR conjecture for all $c_1 > 0$.

## Main results

* `Additive.pmfEntropyBase_two_convAdd_uniformSubgroup`: for any finite commutative group `G`,
  subgroup `H ≤ G`, and `μ : PMF G`, $H_2(U_H + X) - H_2(U_H) = H_2(X \bmod H)$.
* `Additive.pmfEntropyBase_two_convAdd_uniformSubmodule_orthComplement`: for any subspace
  $G \le \mathbb{F}_2^\iota$, $H_2(U_G + X) - H_2(U_G) = H_2(\mathrm{Proj}_{G^\perp}(X))$.
* `Additive.entropic_directional_pfr_of_ge_eleven`: unconditional proof of the directional
  entropic PFR bound for all $c_1 \ge 11$ with subspace dimension at most $13\, H_2(X)$ via
  `Additive.entropic_pfr_zmod_two`.

## References

* Te Sun Han, *Information-Spectrum Methods in Information Theory*, Springer, 2003,
  doi:10.1007/978-3-662-12066-8.
* Terence Tao, *Sumset and inverse sumset theory for Shannon entropy*, Combin. Probab. Comput.
  19(4) (2010), 603–639, doi:10.1017/s0963548309990642.
* Emmanuel Abbe and Colin Sandon, *A proof that Reed-Muller codes achieve Shannon capacity on
  symmetric channels*, 2023 IEEE 64th Annual Symposium on Foundations of Computer Science (FOCS),
  177–193, doi:10.1109/focs57990.2023.00020.
* Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, Maryna Viazovska, *Polynomial Freiman-Ruzsa,
  Reed-Muller codes and Shannon capacity*, arXiv:2411.13493 (2026) (source licensed under CC BY
  4.0).

## Tags

entropic PFR, directional PFR, Reed-Muller codes, Shannon entropy, additive combinatorics
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory

namespace Additive

/-! ### 1. Coset-quotient entropy identity for convolution with `uniformSubgroupPMF` -/

section QuotientEntropy

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma pmfConvAdd_uniformSubgroupPMF_apply (H : AddSubgroup G) [Fintype H]
    (μ : PMF G) (x : G) :
    pmfConvAdd (uniformSubgroupPMF H) μ x =
      (Nat.card H : ℝ≥0∞)⁻¹ * ∑ a : H, μ (x - a.val) := by
  classical
  rw [pmfConvAdd_def, PMF.bind_apply, tsum_fintype,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Subtype.val : H → G)))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [uniformSubgroupPMF_apply_of_mem H a.property, PMF.map_apply, tsum_eq_single (x - a.val)]
    · simp [add_sub_cancel]
    · intro y hy; rw [ite_eq_right (fun h ↦ hy (eq_sub_of_add_eq' h.symm))]
  · intro a _ ha
    have haH : a ∉ H := fun h ↦ ha (Finset.mem_image.mpr ⟨⟨a, h⟩, Finset.mem_univ _, rfl⟩)
    simp [uniformSubgroupPMF_apply_of_notMem H haH]

private lemma map_quotient_mk_apply {G' : Type*} [AddCommGroup G'] (H : AddSubgroup G')
    [Finite G'] [Fintype H] (μ : PMF G') (x : G') :
    (μ.map (QuotientAddGroup.mk' H)) (QuotientAddGroup.mk' H x) =
      ∑ a : H, μ (x - a.val) := by
  classical
  have : Fintype G' := Fintype.ofFinite G'
  rw [PMF.map_apply, tsum_fintype,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun a : H ↦ x - a.val)))]
  · rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ Subtype.ext (sub_right_injective h))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hq : QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H (x - a.val) := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
        sub_eq_add_neg, neg_add_cancel_left]
      exact H.neg_mem a.property
    simp [hq]
  · intro y _ hy
    rw [ite_eq_right]
    intro hq; apply hy
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq
    have hmem : x - y ∈ H := by simpa [sub_eq_add_neg, add_comm] using H.neg_mem hq
    exact Finset.mem_image.mpr ⟨⟨x - y, hmem⟩, Finset.mem_univ _, sub_sub_cancel x y⟩

private lemma pmfConvAdd_uniformSubgroupPMF_eq_quotient_div_card
    (H : AddSubgroup G) (μ : PMF G) (x : G) :
    pmfConvAdd (uniformSubgroupPMF H) μ x =
      (μ.map (QuotientAddGroup.mk' H)) (QuotientAddGroup.mk' H x) / (Nat.card H : ℝ≥0∞) := by
  have : Fintype H := Fintype.ofFinite H
  rw [pmfConvAdd_uniformSubgroupPMF_apply, map_quotient_mk_apply, div_eq_mul_inv, mul_comm]

private lemma quotient_mk_out_sub_mem {G' : Type*} [AddCommGroup G'] {H : AddSubgroup G'} (x : G') :
    Quotient.out (QuotientAddGroup.mk' H x) - x ∈ H := by
  have hq : QuotientAddGroup.mk' H (Quotient.out (QuotientAddGroup.mk' H x)) =
      QuotientAddGroup.mk' H x := Quotient.out_eq (QuotientAddGroup.mk' H x)
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq
  simpa [sub_eq_add_neg, add_comm] using H.neg_mem hq

private lemma quotient_mk_out_sub_eq {G' : Type*} [AddCommGroup G'] {H : AddSubgroup G'}
    (q : G' ⧸ H) {a : G'} (ha : a ∈ H) :
    QuotientAddGroup.mk' H (Quotient.out q - a) = q := by
  rw [map_sub, show QuotientAddGroup.mk' H (Quotient.out q) = q from Quotient.out_eq q,
    QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff a).mpr ha, sub_zero]

/-- **Coset-quotient entropy identity**:
for any finite commutative group `G`, subgroup `H ≤ G`, and `μ : PMF G`,
$$H_2(U_H + X) - H_2(U_H) = H_2(X \bmod H).$$ -/
theorem pmfEntropyBase_two_convAdd_uniformSubgroup (H : AddSubgroup G) (μ : PMF G)
    [Fintype (G ⧸ H)] :
    pmfEntropyBase 2 (pmfConvAdd (uniformSubgroupPMF H) μ) -
      pmfEntropyBase 2 (uniformSubgroupPMF H) =
      pmfEntropyBase 2 (μ.map (QuotientAddGroup.mk' H)) := by
  classical
  have instH : Fintype H := Fintype.ofFinite H
  let e : (G ⧸ H) × H ≃ G :=
    { toFun := fun p ↦ Quotient.out p.1 - p.2.val
      invFun := fun x ↦ (QuotientAddGroup.mk' H x, ⟨_, quotient_mk_out_sub_mem x⟩)
      left_inv := fun ⟨q, ⟨a, ha⟩⟩ ↦ by
        have hq := quotient_mk_out_sub_eq q ha
        refine Prod.ext hq (Subtype.ext ?_)
        dsimp only; rw [hq]; simp
      right_inv := fun x ↦ sub_sub_cancel _ x }
  have hcard_pos : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  rw [pmfEntropyBase_two_uniformSubgroupPMF, pmfEntropyBase_two_eq_div_log,
    pmfEntropyBase_two_eq_div_log, Real.logb, ← sub_div]
  congr 1
  simp only [pmfShannonEntropyReal_def]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hfiber : ∀ q : G ⧸ H,
      (∑ a : H,
        Real.negMulLog (pmfConvAdd (uniformSubgroupPMF H) μ (Quotient.out q - a.val)).toReal) =
      Real.negMulLog ((μ.map (QuotientAddGroup.mk' H)) q).toReal +
        ((μ.map (QuotientAddGroup.mk' H)) q).toReal * Real.log (Nat.card H) := fun q ↦ by
    have hconst : ∀ a : H,
        (pmfConvAdd (uniformSubgroupPMF H) μ (Quotient.out q - a.val)).toReal =
          ((μ.map (QuotientAddGroup.mk' H)) q).toReal / (Nat.card H : ℝ) := fun a ↦ by
      rw [pmfConvAdd_uniformSubgroupPMF_eq_quotient_div_card, quotient_mk_out_sub_eq q a.property,
        ENNReal.toReal_div, ENNReal.toReal_natCast]
    have hsum : (∑ a : H,
        Real.negMulLog (pmfConvAdd (uniformSubgroupPMF H) μ (Quotient.out q - a.val)).toReal) =
        (Nat.card H : ℝ) *
          Real.negMulLog (((μ.map (QuotientAddGroup.mk' H)) q).toReal / (Nat.card H : ℝ)) := by
      rw [Finset.sum_congr rfl fun a _ ↦ by rw [hconst a], Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
    rw [hsum]
    set p : ℝ := ((μ.map (QuotientAddGroup.mk' H)) q).toReal
    set c : ℝ := (Nat.card H : ℝ)
    by_cases hp : p = 0
    · simp [hp]
    · have hc : c ≠ 0 := hcard_pos.ne'
      simp only [Real.negMulLog_def, Real.log_div hp hc]
      field_simp
      ring
  dsimp only [e, Equiv.coe_fn_mk]
  rw [Finset.sum_congr rfl fun q _ ↦ hfiber q, Finset.sum_add_distrib, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one (μ.map (QuotientAddGroup.mk' H)), one_mul]
  ring

end QuotientEntropy

/-! ### 2. Orthogonal complement projection on $\mathbb{F}_2^\iota$ -/

section OrthComplement

variable {ι : Type*} [Fintype ι]

/-- Orthogonal complement $G^\perp = \{w \in \mathbb{F}_2^\iota : \forall g \in G,\,
\sum_i g_i w_i = 0\}$ with respect to the standard dot product on $\mathbb{F}_2^\iota$. -/
@[expose]
def orthComplementZModTwo (G : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {w | ∀ g ∈ G, ∑ i : ι, g i * w i = 0}
  zero_mem' g _ := by simp
  add_mem' {w₁ w₂} h1 h2 g hg := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h1 g hg, h2 g hg, add_zero]
  smul_mem' c {w} hw g hg := by
    simp only [Pi.smul_apply, smul_eq_mul]
    have hmul : ∀ i : ι, g i * (c * w i) = c * (g i * w i) := fun i ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum, hw g hg, mul_zero]

/-- Membership criterion for `Additive.orthComplementZModTwo`. -/
@[simp] lemma orthComplementZModTwo_mem_iff (G : Submodule (ZMod 2) (ι → ZMod 2))
    (w : ι → ZMod 2) :
    w ∈ orthComplementZModTwo G ↔ ∀ g ∈ G, ∑ i : ι, g i * w i = 0 := Iff.rfl

private def dotDualMap [DecidableEq ι] (G : Submodule (ZMod 2) (ι → ZMod 2)) :
    (ι → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) G :=
  G.subtype.dualMap.comp (dotProductEquiv (ZMod 2) ι).toLinearMap

private lemma ker_dotDualMap [DecidableEq ι] (G : Submodule (ZMod 2) (ι → ZMod 2)) :
    LinearMap.ker (dotDualMap G) = orthComplementZModTwo G := by
  ext w
  simp only [LinearMap.mem_ker, dotDualMap, LinearMap.ext_iff, LinearMap.zero_apply,
    Subtype.forall, orthComplementZModTwo_mem_iff]
  refine forall₂_congr fun g _ ↦ ?_
  change (w ⬝ᵥ g = 0) ↔ ∑ i : ι, g i * w i = 0
  rw [dotProduct_comm, dotProduct]

private lemma dotDualMap_surjective [DecidableEq ι] (G : Submodule (ZMod 2) (ι → ZMod 2)) :
    Function.Surjective (dotDualMap G) := by
  intro α
  obtain ⟨β, hβ⟩ := α.exists_extend
  refine ⟨(dotProductEquiv (ZMod 2) ι).symm β, ?_⟩
  ext g
  simp only [dotDualMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.dualMap_apply, Submodule.coe_subtype, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun hβ g

private lemma finrank_orthComplementZModTwo (G : Submodule (ZMod 2) (ι → ZMod 2)) :
    Module.finrank (ZMod 2) (orthComplementZModTwo G) =
      Module.finrank (ZMod 2) ((ι → ZMod 2) ⧸ G) := by
  classical
  have hrk := LinearMap.finrank_range_add_finrank_ker (dotDualMap G)
  rw [LinearMap.range_eq_top.mpr (dotDualMap_surjective G), finrank_top,
    Subspace.dual_finrank_eq, ker_dotDualMap] at hrk
  have hquot := Submodule.finrank_quotient_add_finrank G
  omega

/-- Canonical $\mathbb{F}_2$-linear isomorphism $\mathbb{F}_2^\iota / G \xrightarrow{\sim}
G^\perp$ induced by the standard dot product and a basis of $G^\perp$. -/
def quotientEquivOrthComplement (G : Submodule (ZMod 2) (ι → ZMod 2)) :
    ((ι → ZMod 2) ⧸ G) ≃ₗ[ZMod 2] orthComplementZModTwo G := by
  classical
  let qMap : ((ι → ZMod 2) ⧸ G) →ₗ[ZMod 2]
      Module.Dual (ZMod 2) (orthComplementZModTwo G) :=
    Submodule.liftQ G (dotDualMap (orthComplementZModTwo G)) fun x hx ↦ by
      ext ⟨w, hw⟩
      simpa [dotDualMap, dotProduct, mul_comm] using hw x hx
  have hsurj : Function.Surjective qMap := by
    intro α
    obtain ⟨x, hx⟩ := dotDualMap_surjective (orthComplementZModTwo G) α
    exact ⟨Submodule.mkQ G x, hx⟩
  have hfin : Module.finrank (ZMod 2) ((ι → ZMod 2) ⧸ G) =
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (orthComplementZModTwo G)) := by
    rw [Subspace.dual_finrank_eq, finrank_orthComplementZModTwo]
  have hbij : Function.Bijective qMap :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
  exact (LinearEquiv.ofBijective qMap hbij).trans
    (Module.Free.chooseBasis (ZMod 2) (orthComplementZModTwo G)).toDualEquiv.symm

/-- Canonical linear projection $\mathrm{Proj}_{G^\perp} : \mathbb{F}_2^\iota \to G^\perp$
identifying $\mathbb{F}_2^\iota / G$ with $G^\perp$. -/
@[expose]
def orthProjZModTwo (G : Submodule (ZMod 2) (ι → ZMod 2)) :
    (ι → ZMod 2) →ₗ[ZMod 2] orthComplementZModTwo G :=
  (quotientEquivOrthComplement G).toLinearMap.comp (Submodule.mkQ G)

/-- **Orthogonal-complement entropy identity**:
for any subspace $G \le \mathbb{F}_2^\iota$ and any `μ : PMF (ι → ZMod 2)`,
$$H_2(U_G + X) - H_2(U_G) = H_2(\mathrm{Proj}_{G^\perp}(X)).$$ -/
theorem pmfEntropyBase_two_convAdd_uniformSubmodule_orthComplement [DecidableEq ι]
    (G : Submodule (ZMod 2) (ι → ZMod 2)) (μ : PMF (ι → ZMod 2))
    [Fintype (orthComplementZModTwo G)] :
    pmfEntropyBase 2 (pmfConvAdd (uniformSubgroupPMF G.toAddSubgroup) μ) -
      pmfEntropyBase 2 (uniformSubgroupPMF G.toAddSubgroup) =
      pmfEntropyBase 2 (μ.map (orthProjZModTwo G)) := by
  classical
  have instQ : Fintype ((ι → ZMod 2) ⧸ G.toAddSubgroup) := Fintype.ofFinite _
  have instQS : Fintype ((ι → ZMod 2) ⧸ G) := Fintype.ofFinite _
  rw [pmfEntropyBase_two_convAdd_uniformSubgroup]
  have hcomp : μ.map (orthProjZModTwo G) =
      (μ.map (Submodule.mkQ G)).map (quotientEquivOrthComplement G) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, pmfEntropyBase_two_map_of_injective _ (quotientEquivOrthComplement G).injective,
    pmfEntropyBase_two_eq_div_log, pmfEntropyBase_two_eq_div_log]
  congr 1
  simp only [pmfShannonEntropyReal_def]
  let eQ : ((ι → ZMod 2) ⧸ G.toAddSubgroup) ≃ ((ι → ZMod 2) ⧸ G) :=
    { toFun := Quotient.map' id fun _ _ h ↦ h
      invFun := Quotient.map' id fun _ _ h ↦ h
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  exact Fintype.sum_equiv eQ _ _ fun q ↦ Quotient.inductionOn q fun x ↦ by
    simp only [eQ, Equiv.coe_fn_mk, PMF.map_apply]; rfl

end OrthComplement

/-! ### 3. Unconditional $c_1 \ge 11$ regime and the open directional PFR conjecture -/

section DirectionalPFR

private lemma finrank_zmod_two_eq_pmfEntropyBase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Submodule (ZMod 2) (ι → ZMod 2)) :
    (Module.finrank (ZMod 2) G : ℝ) =
      pmfEntropyBase 2 (uniformSubgroupPMF G.toAddSubgroup) := by
  classical
  have instFG : Fintype G := Fintype.ofFinite G
  let b := Module.Free.chooseBasis (ZMod 2) G
  have hcard : Nat.card G.toAddSubgroup = 2 ^ Module.finrank (ZMod 2) G := by
    have h1 : Nat.card G.toAddSubgroup = Fintype.card G :=
      (Nat.card_congr (Equiv.refl _)).trans (@Nat.card_eq_fintype_card G instFG)
    rw [h1, Module.card_fintype b, ZMod.card, Module.finrank_eq_card_basis b]
  rw [pmfEntropyBase_two_uniformSubgroupPMF, hcard, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

private lemma pmfConvSub_eq_pmfConvAdd_zmod_two {ι : Type*}
    (μ ν : PMF (ι → ZMod 2)) :
    pmfConvSub μ ν = pmfConvAdd μ ν :=
  (pmfConvAdd_eq_pmfConvSub_of_add_self_eq_zero (fun x ↦ by ext i; exact CharTwo.add_self_eq_zero _)
    μ ν).symm

private lemma pmfEntropyBase_two_convAdd_le_two_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (ι → ZMod 2)) :
    pmfEntropyBase 2 (pmfConvAdd μ μ) ≤ 2 * pmfEntropyBase 2 μ := by
  rw [pmfConvAdd_eq_map_prod]
  exact (pmfEntropyBase_two_map_le _ _).trans_eq (by rw [pmfEntropyBase_two_prod]; ring)

private lemma pmfEntropyBase_two_convAdd_ge_right {G : Type*} [AddCommGroup G] [Fintype G]
    (ν μ : PMF G) :
    pmfEntropyBase 2 μ ≤ pmfEntropyBase 2 (pmfConvAdd ν μ) := by
  let ρ := (ν.prod μ).map fun p ↦ (p.1 + p.2, p.1)
  have h1 : pmfEntropyBase 2 (ν.prod μ) = pmfEntropyBase 2 ρ := by
    symm; refine pmfEntropyBase_two_map_of_injective _ fun p q h ↦ ?_
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1))
  have h2 : pmfCondEnt ρ = pmfEntropyBase 2 μ := by
    have hsnd : ρ.map Prod.snd = ν := by
      ext x
      rw [PMF.map_comp, show Prod.snd ∘ (fun p : G × G ↦ (p.1 + p.2, p.1)) = Prod.fst from rfl,
        PMF.map_fst_apply]
      simp [PMF.prod_apply, ← Finset.mul_sum, show ∑ j : G, μ j = 1 by simpa using μ.tsum_coe]
    rw [pmfCondEnt_def, ← h1, pmfEntropyBase_two_prod, hsnd]
    ring
  have hle : pmfCondEnt ρ ≤ pmfEntropyBase 2 (ρ.map Prod.fst) := by
    linarith [pmfMutualInfo_nonneg ρ, pmfMutualInfo_eq_sub_condEnt ρ]
  rw [h2, show ρ.map Prod.fst = pmfConvAdd ν μ by
    rw [PMF.map_comp, pmfConvAdd_eq_map_prod]; rfl] at hle
  exact hle

/-- **Unconditional directional entropic PFR for $c_1 \ge 11$**:
for every $c_1 \ge 11$, every finite index set `ι`, and every `μ : PMF (ι → ZMod 2)`, there exists
a subspace $G \le \mathbb{F}_2^\iota$ with $\dim_{\mathbb{F}_2}(G) \le 13\, H_2(X)$ such that
$$H_2(U_G + X) - H_2(U_G) \le (1 + c_1)(H_2(X + X') - H_2(X')).$$ -/
theorem entropic_directional_pfr_of_ge_eleven {c₁ : ℝ} (hc₁ : 11 ≤ c₁)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF (ι → ZMod 2)) :
    ∃ G : Submodule (ZMod 2) (ι → ZMod 2),
      (Module.finrank (ZMod 2) G : ℝ) ≤ 13 * pmfEntropyBase 2 μ ∧
      pmfEntropyBase 2 (pmfConvAdd (uniformSubgroupPMF G.toAddSubgroup) μ) -
        pmfEntropyBase 2 (uniformSubgroupPMF G.toAddSubgroup) ≤
        (1 + c₁) * (pmfEntropyBase 2 (pmfConvAdd μ μ) - pmfEntropyBase 2 μ) := by
  obtain ⟨G, hG⟩ := entropic_pfr_zmod_two μ μ
  have hruz_self : ruzsaDist μ μ = pmfEntropyBase 2 (pmfConvAdd μ μ) - pmfEntropyBase 2 μ := by
    rw [ruzsaDist_def, pmfConvSub_eq_pmfConvAdd_zmod_two]; ring
  have hruz_G : ruzsaDist μ (uniformSubgroupPMF G.toAddSubgroup) =
      pmfEntropyBase 2 (pmfConvAdd (uniformSubgroupPMF G.toAddSubgroup) μ) -
        (1 / 2 : ℝ) * pmfEntropyBase 2 (uniformSubgroupPMF G.toAddSubgroup) -
        (1 / 2 : ℝ) * pmfEntropyBase 2 μ := by
    rw [ruzsaDist_comm, ruzsaDist_def, pmfConvSub_eq_pmfConvAdd_zmod_two]; ring
  have hge_UG := pmfEntropyBase_two_convAdd_ge_right μ (uniformSubgroupPMF G.toAddSubgroup)
  rw [pmfConvAdd_comm] at hge_UG
  have hge_X := pmfEntropyBase_two_convAdd_ge_right (uniformSubgroupPMF G.toAddSubgroup) μ
  have hd_nonneg : 0 ≤ pmfEntropyBase 2 (pmfConvAdd μ μ) - pmfEntropyBase 2 μ := by
    rw [← hruz_self]; exact ruzsaDist_nonneg μ μ
  refine ⟨G, ?_, ?_⟩
  · rw [finrank_zmod_two_eq_pmfEntropyBase]
    have h2m := pmfEntropyBase_two_convAdd_le_two_mul μ
    linarith
  · have h12 : pmfEntropyBase 2 (pmfConvAdd (uniformSubgroupPMF G.toAddSubgroup) μ) -
        pmfEntropyBase 2 (uniformSubgroupPMF G.toAddSubgroup) ≤
        12 * (pmfEntropyBase 2 (pmfConvAdd μ μ) - pmfEntropyBase 2 μ) := by linarith
    exact h12.trans (mul_le_mul_of_nonneg_right (by linarith) hd_nonneg)

/-- **Directional Entropic Polynomial Freiman–Ruzsa Conjecture**:
there exists an absolute constant $A > 0$ such that for every $c_1 > 0$, every $m \ge 1$, and
every random variable $X$ on $\mathbb{F}_2^m$, there exists a linear subspace
$\mathcal{G} \le \mathbb{F}_2^m$ of dimension at most $\exp(A / c_1)\, H_2(X)$ such that
$$H_2(U_{\mathcal{G}} + X) - H_2(U_{\mathcal{G}}) \le (1 + c_1)(H_2(X + X') - H_2(X')).$$ -/
@[expose]
def EntropicDirectionalPFRConjecture : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (c₁ : ℝ), 0 < c₁ → ∀ (m : ℕ), 1 ≤ m → ∀ (μ : PMF (Fin m → ZMod 2)),
      ∃ G : Submodule (ZMod 2) (Fin m → ZMod 2),
        (Module.finrank (ZMod 2) G : ℝ) ≤ Real.exp (A / c₁) * pmfEntropyBase 2 μ ∧
        pmfEntropyBase 2 (pmfConvAdd (uniformSubgroupPMF G.toAddSubgroup) μ) -
          pmfEntropyBase 2 (uniformSubgroupPMF G.toAddSubgroup) ≤
          (1 + c₁) * (pmfEntropyBase 2 (pmfConvAdd μ μ) - pmfEntropyBase 2 μ)

/-- Definitional unfolding of `Additive.EntropicDirectionalPFRConjecture`. -/
@[simp] lemma EntropicDirectionalPFRConjecture_def :
    EntropicDirectionalPFRConjecture ↔
      ∃ A : ℝ, 0 < A ∧
        ∀ (c₁ : ℝ), 0 < c₁ → ∀ (m : ℕ), 1 ≤ m → ∀ (μ : PMF (Fin m → ZMod 2)),
          ∃ G : Submodule (ZMod 2) (Fin m → ZMod 2),
            (Module.finrank (ZMod 2) G : ℝ) ≤ Real.exp (A / c₁) * pmfEntropyBase 2 μ ∧
            pmfEntropyBase 2 (pmfConvAdd (uniformSubgroupPMF G.toAddSubgroup) μ) -
              pmfEntropyBase 2 (uniformSubgroupPMF G.toAddSubgroup) ≤
              (1 + c₁) * (pmfEntropyBase 2 (pmfConvAdd μ μ) - pmfEntropyBase 2 μ) := Iff.rfl

end DirectionalPFR

end Additive

end
