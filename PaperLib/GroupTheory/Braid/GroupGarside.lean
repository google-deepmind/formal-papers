/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Braid.GarsideNormalForm
public import PaperLib.GroupTheory.Braid.GarsideTwist
public import PaperLib.GroupTheory.Perm.BruhatTableau.Basic

import Mathlib.GroupTheory.OreLocalization.Basic
import TauCeti.GroupTheory.Coxeter.Geometric.Basic

/-!
# Michel's Local Descent Criterion, Monoid Embedding, and Group Garside Normal Forms

This module bridges monoid-level and group-level Garside theory for `TauCeti.ArtinMonoid M`,
`TauCeti.ArtinGroup M`, and `TauCeti.BraidGroup n`:
1. Michel's local Coxeter-descent criterion for `maxSimpleLeftDiv` and `IsLeftGarsideNormalForm`;
2. longest-element Garside braids, centrality of `simpleLift cs w₀ ^ 2`, the Ore-localization proof
   of `toArtinGroup` injectivity, descent absorption of `w₀`, and leading-`Δ` extraction;
3. group Garside normal forms (`simpleLift`, `IsGarsideNormalForm`, `garsideNormalForm`,
   `garsideDeg`, `garsideFactors`, `garsideLength`, `garsidePrefix`, `IsGarsideSuffix`)
   specialized to `BraidGroup n` and `BraidGroup 3`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `TauCeti.ArtinGroup.simpleLift`: group-level Matsumoto lift `W → ArtinGroup M`.
* `TauCeti.ArtinGroup.IsGarsideNormalForm`: group-level Garside normal form predicate on
  `ArtinGroup M`.
* `TauCeti.ArtinGroup.garsideNormalForm`, `TauCeti.ArtinGroup.garsideDeg`,
  `TauCeti.ArtinGroup.garsideFactors`, `TauCeti.ArtinGroup.garsideLength`: normalized Garside
  normal form, Garside degree (infimum), factor sequence, and canonical length on `ArtinGroup M`.
* `TauCeti.ArtinGroup.garsidePrefix`, `TauCeti.ArtinGroup.IsGarsideSuffix`: prefix truncations and
  admissible Garside suffixes on `ArtinGroup M`.
* `TauCeti.BraidGroup.positiveLift`, `TauCeti.BraidGroup.IsGarsideNormalForm`,
  `TauCeti.BraidGroup.garsideNormalForm`, `TauCeti.BraidGroup.garsideDeg`,
  `TauCeti.BraidGroup.garsideFactors`, `TauCeti.BraidGroup.garsideLength`,
  `TauCeti.BraidGroup.garsidePrefix`, `TauCeti.BraidGroup.IsGarsideSuffix`: specializations to the
  classical Artin braid group `BraidGroup n`.

## Main results

* `TauCeti.ArtinMonoid.maxSimpleLeftDiv_mul_eq_left_iff`,
  `TauCeti.ArtinMonoid.maxSimpleLeftDiv_mul_eq_left_iff_descent`,
  `TauCeti.ArtinMonoid.isLeftGarsideNormalForm_map_simpleLift_iff`: Michel's local divisibility and
  Coxeter-descent criteria for greedy left Garside normal forms.
* `TauCeti.ArtinMonoid.simpleLift_isLongest_mul_simpleLift`,
  `TauCeti.ArtinMonoid.commute_simpleLift_sq_of_isLongest`,
  `TauCeti.ArtinMonoid.toArtinGroup_injective_of_isLongest`,
  `TauCeti.ArtinMonoid.leftGarsideNormalForm_simpleLift_pow_mul`: Garside conjugation, centrality of
  the square of the fundamental element, monoid-to-group injectivity via Ore localization, and
  leading-`Δ` extraction.
* `TauCeti.ArtinGroup.existsUnique_isGarsideNormalForm`,
  `TauCeti.ArtinGroup.garsideLength_eq_zero_iff`,
  `TauCeti.ArtinGroup.garsideLength_mul_simpleLift_zpow`: existence, uniqueness, zero-length
  criterion, and shift invariance of group Garside normal forms.
* `TauCeti.BraidGroup.toBraidGroup_injective`, `TauCeti.BraidGroup.positiveLift_revPerm`,
  `TauCeti.BraidGroup.existsUnique_isGarsideNormalForm`,
  `TauCeti.BraidGroup.garsideNormalForm_sigma_zero_inv_three`: positive braid embedding,
  identification of `positiveLift Fin.revPerm` with `halfTwist n`, unique normal forms for `n ≥ 2`,
  and concrete witnesses in `BraidGroup 3`.

## References

* F. A. Garside, *The braid group and other groups*, Quart. J. Math. Oxford Ser. (2) **20** (1969),
  235–254, doi:10.1093/qmath/20.1.235.
* E. Brieskorn and K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. **17** (1972),
  245–271, doi:10.1007/BF01406235.
* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. **17** (1972),
  273–302, doi:10.1007/BF01406236.
* R. Charney, *Artin groups of finite type are biautomatic*, Math. Ann. **292** (1992), 671–683.
* J. Michel, *A note on words in braid monoids*, J. Algebra **215** (1999), 366–377.
* C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics **247**, Springer (2008),
  Chapter 6, doi:10.1007/978-0-387-68548-9.
* P. Dehornoy, F. Digne, E. Godelle, D. Krammer, and J. Michel, *Foundations of Garside Theory*,
  EMS Tracts in Mathematics **22**, European Mathematical Society (2015), doi:10.4171/139.
* Joel Gibson, Geordie Williamson, Oded Yacobi, *4-Strand Burau is Unfaithful Modulo 5*,
  arXiv:2310.02403 (2023) (source licensed under CC BY 4.0).

## Tags

Artin group, Artin monoid, braid group, Garside normal form, Coxeter group, Ore localization
-/

public section

open List

namespace TauCeti.ArtinMonoid

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w₀ : W}

/-- Michel's local divisibility criterion for `maxSimpleLeftDiv cs (u * q) = u`. -/
theorem maxSimpleLeftDiv_mul_eq_left_iff {u : ArtinMonoid M} (hu : u ∈ SimpleElements cs)
    (q : ArtinMonoid M) : maxSimpleLeftDiv cs (u * q) = u ↔
      ∀ i : B, Monoid.LeftDvd (gen M i) q → Monoid.RightDvd u (gen M i) := by
  refine ⟨fun hmax i ⟨q', hq'⟩ ↦ Classical.byContradiction fun hnr ↦ ?_, fun hcond ↦ ?_⟩
  · have hus : u * gen M i ∈ SimpleElements cs := simpleLift_toCoxeterGroup_of_mem hu ▸
      (simpleLift_mul_gen_mem_simpleElements_iff cs (toCoxeterGroup cs u) i).mpr
        (mt (gen_rightDvd_iff_isRightDescent hu i).mpr hnr)
    have hdvd := (leftDvd_maxSimpleLeftDiv_iff hus).mpr ⟨q', hq' ▸ (mul_assoc u (gen M i) q').symm⟩
    rw [hmax] at hdvd; rcases hdvd with ⟨r, hr⟩
    exact gen_ne_one M i ((hasNoNontrivialUnit M).eq_one_left
      (mul_left_cancel (a := u) (by rw [← mul_assoc, ← hr, mul_one])))
  · rcases (leftDvd_maxSimpleLeftDiv_iff hu).mpr ⟨q, rfl⟩ with ⟨z, hv⟩
    suffices hz : z = 1 by rw [hv, hz, mul_one]
    by_contra hz; obtain ⟨i, z', rfl⟩ := exists_gen_leftDvd_of_ne_one hz
    have hui_mem : u * gen M i ∈ SimpleElements cs := mem_simpleElements_left_of_mul_mem (y := z')
      (by rw [mul_assoc, ← hv]; exact maxSimpleLeftDiv_mem_simpleElements cs (u * q))
    rcases maxSimpleLeftDiv_leftDvd cs (u * q) with ⟨r, hr⟩; rw [hv] at hr
    rcases hcond i ⟨z' * r, mul_left_cancel (a := u) (by rw [hr, mul_assoc, mul_assoc])⟩ with
      ⟨u', hu'⟩
    exact gen_sq_notMem_simpleElements cs i
      (mem_simpleElements_right_of_mul_mem (x := u') (by rwa [sq, ← mul_assoc, ← hu']))

/-- Coxeter-descent form of Michel's local criterion for `maxSimpleLeftDiv cs (u * q) = u`. -/
theorem maxSimpleLeftDiv_mul_eq_left_iff_descent {u : ArtinMonoid M} (hu : u ∈ SimpleElements cs)
    (q : ArtinMonoid M) : maxSimpleLeftDiv cs (u * q) = u ↔
      ∀ i : B, cs.IsLeftDescent (toCoxeterGroup cs (maxSimpleLeftDiv cs q)) i →
        cs.IsRightDescent (toCoxeterGroup cs u) i :=
  (maxSimpleLeftDiv_mul_eq_left_iff hu q).trans <| forall_congr' fun i ↦ imp_congr
    (gen_leftDvd_iff_isLeftDescent_maxSimpleLeftDiv cs q i) (gen_rightDvd_iff_isRightDescent hu i)

private theorem maxSimpleLeftDiv_prod_map_simpleLift_of_isChain (cs : CoxeterSystem M W) :
    ∀ (w : W) (t : List W), (w :: t).IsChain (fun a b ↦ ∀ i : B, cs.IsLeftDescent b i →
      cs.IsRightDescent a i) → maxSimpleLeftDiv cs ((w :: t).map (simpleLift cs)).prod =
        simpleLift cs w
  | _, [], _ => by simp
  | w, v :: t', hc => by
    rcases isChain_cons_cons.mp hc with ⟨hwv, hvt⟩
    rw [map_cons, prod_cons, maxSimpleLeftDiv_mul_eq_left_iff_descent
      (simpleLift_mem_simpleElements cs w),
      maxSimpleLeftDiv_prod_map_simpleLift_of_isChain cs v t' hvt, toCoxeterGroup_simpleLift,
      toCoxeterGroup_simpleLift]; exact hwv

/-- Backward non-identity propagation along left-to-right Coxeter descent chains. -/
theorem ne_one_of_mem_of_isChain_descent (cs : CoxeterSystem M W) : ∀ {l : List W},
    l.IsChain (fun a b ↦ ∀ i : B, cs.IsLeftDescent b i → cs.IsRightDescent a i) →
    (∀ hl : l ≠ [], l.getLast hl ≠ 1) → ∀ w ∈ l, w ≠ 1
  | [], _, _, _, hw => by simp at hw
  | [a], _, hlast, _, hw => mem_singleton.mp hw ▸ hlast (cons_ne_nil a [])
  | a :: b :: t, hc, hlast, w, hw => by
    rcases isChain_cons_cons.mp hc with ⟨hab, hbt⟩
    have iht := ne_one_of_mem_of_isChain_descent cs hbt fun _ ↦ by
      simpa only [getLast_cons_cons] using hlast (cons_ne_nil a (b :: t))
    have ha1 : a ≠ 1 := fun ha ↦
      let ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one (iht b (mem_cons_self ..))
      cs.not_isRightDescent_one i (ha ▸ hab i hi)
    rcases mem_cons.mp hw with rfl | hwt; exacts [ha1, iht w hwt]

/-- Michel's local Coxeter-descent characterization of left Garside normal forms. -/
theorem isLeftGarsideNormalForm_map_simpleLift_iff (cs : CoxeterSystem M W) (l : List W) :
    IsLeftGarsideNormalForm cs (l.map (simpleLift cs)).prod (l.map (simpleLift cs)) ↔
      (∀ w ∈ l, w ≠ 1) ∧
        l.IsChain (fun a b ↦ ∀ i : B, cs.IsLeftDescent b i → cs.IsRightDescent a i) := by
  refine ⟨fun hnf ↦ ⟨fun w hw h1 ↦ ?_, isChain_iff_getElem.mpr fun r hr ↦ ?_⟩,
    fun ⟨hne, hc⟩ ↦ ⟨rfl, fun u hu ↦ ?_, fun r hr ↦ ?_⟩⟩
  · exact (hnf.2.1 1 (by rw [← simpleLift_one cs, ← h1]; exact mem_map_of_mem hw)).2 rfl
  · have h0 := hnf.2.2 r (by simp; omega); have h1 := hnf.2.2 (r + 1) (by simpa using hr)
    have hd : (l.map (simpleLift cs)).drop r =
        simpleLift cs l[r] :: (l.drop (r + 1)).map (simpleLift cs) := by
      rw [← map_drop, ← cons_getElem_drop_succ (h := by omega), map_cons]
    rw [getElem_map, hd, prod_cons] at h0; rw [getElem_map, ← map_drop] at h1
    have hstep := (maxSimpleLeftDiv_mul_eq_left_iff_descent
      (simpleLift_mem_simpleElements cs l[r]) _).mp h0.symm
    rwa [← h1, toCoxeterGroup_simpleLift, toCoxeterGroup_simpleLift] at hstep
  · rcases mem_map.mp hu with ⟨w, hw, rfl⟩
    exact ⟨simpleLift_mem_simpleElements cs w,
      fun h1 ↦ hne w hw ((simpleLift_inj (cs := cs)).mp (h1.trans (simpleLift_one cs).symm))⟩
  · have hr' : r < l.length := by simpa using hr
    have hdrop : l.drop r = l[r] :: l.drop (r + 1) := (cons_getElem_drop_succ (h := hr')).symm
    rw [getElem_map, ← map_drop, hdrop]
    exact (maxSimpleLeftDiv_prod_map_simpleLift_of_isChain cs l[r] _ (hdrop ▸ hc.drop r)).symm

private lemma conj_isLongest_involutive (hw₀ : cs.IsLongest w₀) (x : W) :
    w₀ * (w₀ * x * w₀) * w₀ = x := by
  rw [← mul_assoc w₀, hw₀.mul_mul_cancel_left, hw₀.mul_mul_cancel_right]

private lemma length_conj_of_isLongest (hw₀ : cs.IsLongest w₀) (w : W) :
    cs.length (w₀ * w * w₀) = cs.length w := by
  have h1 := hw₀.length_mul_add_length (w₀ * w)
  have h2 := hw₀.length_mul_left_add_length w
  omega

private lemma simpleLift_mul_inv_mul_of_isLongest (hw₀ : cs.IsLongest w₀) (w : W) :
    simpleLift cs w * simpleLift cs (w⁻¹ * w₀) = simpleLift cs w₀ := by
  simpa only [mul_inv_cancel_left] using (simpleLift_mul_of_length_add (u := w) (v := w⁻¹ * w₀)
    (by rw [mul_inv_cancel_left, ← hw₀.length_mul_add_length w⁻¹, cs.length_inv, add_comm])).symm

private lemma simpleLift_inv_mul_mul_of_isLongest (hw₀ : cs.IsLongest w₀) (w : W) :
    simpleLift cs (w₀ * w⁻¹) * simpleLift cs w = simpleLift cs w₀ := by
  simpa only [inv_mul_cancel_right] using (simpleLift_mul_of_length_add (u := w₀ * w⁻¹) (v := w)
    (by rw [inv_mul_cancel_right, ← hw₀.length_mul_left_add_length w⁻¹, cs.length_inv])).symm

/-- Every simple element `u ∈ SimpleElements cs` left-divides `simpleLift cs w₀`. -/
theorem leftDvd_simpleLift_of_isLongest (hw₀ : cs.IsLongest w₀) {u : ArtinMonoid M}
    (hu : u ∈ SimpleElements cs) : Monoid.LeftDvd u (simpleLift cs w₀) :=
  let ⟨w, hw⟩ := hu
  hw ▸ ⟨simpleLift cs (w⁻¹ * w₀), (simpleLift_mul_inv_mul_of_isLongest hw₀ w).symm⟩

/-- Every simple element `u ∈ SimpleElements cs` right-divides `simpleLift cs w₀`. -/
theorem rightDvd_simpleLift_of_isLongest (hw₀ : cs.IsLongest w₀) {u : ArtinMonoid M}
    (hu : u ∈ SimpleElements cs) : Monoid.RightDvd (simpleLift cs w₀) u :=
  let ⟨w, hw⟩ := hu
  hw ▸ ⟨simpleLift cs (w₀ * w⁻¹), (simpleLift_inv_mul_mul_of_isLongest hw₀ w).symm⟩

/-- Conjugating `cs.simple i` by `w₀` yields a unique simple reflection `cs.simple j`. -/
theorem existsUnique_simple_conj_of_isLongest (hw₀ : cs.IsLongest w₀) (i : B) :
    ∃! j : B, w₀ * cs.simple i * w₀ = cs.simple j :=
  let ⟨j, hj⟩ := cs.length_eq_one_iff.mp
    ((length_conj_of_isLongest hw₀ _).trans (cs.length_simple i))
  ⟨j, hj, fun _ hk ↦ cs.simple_injective (hk.symm.trans hj)⟩

/-- Garside generator intertwining in `ArtinMonoid M`. -/
theorem simpleLift_mul_gen_of_isLongest (hw₀ : cs.IsLongest w₀) {i j : B}
    (hj : w₀ * cs.simple i * w₀ = cs.simple j) :
    simpleLift cs w₀ * gen M j = gen M i * simpleLift cs w₀ := by
  have h1 : gen M i * simpleLift cs (cs.simple i * w₀) = simpleLift cs w₀ := by
    simpa only [simpleLift_simple, cs.inv_simple] using
      simpleLift_mul_inv_mul_of_isLongest hw₀ (cs.simple i)
  have h2 : simpleLift cs (w₀ * cs.simple j) * gen M j = simpleLift cs w₀ := by
    simpa only [simpleLift_simple, cs.inv_simple] using
      simpleLift_inv_mul_mul_of_isLongest hw₀ (cs.simple j)
  calc simpleLift cs w₀ * gen M j
      = (gen M i * simpleLift cs (cs.simple i * w₀)) * gen M j := by rw [h1]
    _ = gen M i * (simpleLift cs (w₀ * cs.simple j) * gen M j) := by
          rw [mul_assoc, ← hj, ← mul_assoc w₀, hw₀.mul_mul_cancel_left]
    _ = gen M i * simpleLift cs w₀ := by rw [h2]

/-- Garside intertwining `simpleLift cs w₀ * simpleLift cs w =
simpleLift cs (w₀ * w * w₀) * simpleLift cs w₀`. -/
theorem simpleLift_isLongest_mul_simpleLift (hw₀ : cs.IsLongest w₀) (w : W) :
    simpleLift cs w₀ * simpleLift cs w = simpleLift cs (w₀ * w * w₀) * simpleLift cs w₀ := by
  let τ : B → B := fun i ↦ (existsUnique_simple_conj_of_isLongest hw₀ i).choose
  have hτ : ∀ i : B, w₀ * cs.simple i * w₀ = cs.simple (τ i) :=
    fun i ↦ (existsUnique_simple_conj_of_isLongest hw₀ i).choose_spec.1
  have hgen : ∀ i : B, simpleLift cs w₀ * gen M i = gen M (τ i) * simpleLift cs w₀ := fun i ↦ by
    have hinv : τ (τ i) = i := cs.simple_injective
      (by rw [← hτ (τ i), ← hτ i, conj_isLongest_involutive hw₀])
    simpa only [hinv] using simpleLift_mul_gen_of_isLongest hw₀ (hτ (τ i))
  have hboth : ∀ ω : List B, simpleLift cs w₀ * ofWord M ω =
      ofWord M (ω.map τ) * simpleLift cs w₀ ∧ cs.wordProd (ω.map τ) = w₀ * cs.wordProd ω * w₀ :=
    fun ω ↦ by
      induction ω with
      | nil => exact ⟨by simp, by simp [hw₀.mul_self]⟩
      | cons i ω ih =>
        refine ⟨by rw [ofWord_cons, ← mul_assoc, hgen i, mul_assoc, ih.1, ← mul_assoc, map_cons,
          ← ofWord_cons], ?_⟩
        rw [map_cons, cs.wordProd_cons, cs.wordProd_cons, ih.2, ← hτ i]
        simp only [mul_assoc, hw₀.mul_mul_cancel_left]
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hred : cs.IsReduced (ω.map τ) := by
    change cs.length (cs.wordProd (ω.map τ)) = (ω.map τ).length
    rw [(hboth ω).2, length_conj_of_isLongest hw₀, length_map, hω.eq]
  rw [simpleLift_wordProd_of_isReduced hω, (hboth ω).1, ← simpleLift_wordProd_of_isReduced hred,
    (hboth ω).2]

/-- Centrality of the positive Garside square `simpleLift cs w₀ ^ 2` in `ArtinMonoid M`. -/
theorem commute_simpleLift_sq_of_isLongest (hw₀ : cs.IsLongest w₀) (x : ArtinMonoid M) :
    Commute (simpleLift cs w₀ ^ 2) x := by
  induction x using gen_induction_on with
  | one => exact Commute.one_right _
  | mul _ _ hx hy => exact hx.mul_right hy
  | gen i => rw [commute_iff_eq, sq, ← simpleLift_simple cs i, mul_assoc,
      simpleLift_isLongest_mul_simpleLift hw₀, ← mul_assoc,
      simpleLift_isLongest_mul_simpleLift hw₀, conj_isLongest_involutive hw₀, mul_assoc]

@[instance_reducible]
private def oreSetPowersSimpleLiftSq (hw₀ : cs.IsLongest w₀) :
    OreLocalization.OreSet (Submonoid.powers (simpleLift cs w₀ ^ 2)) where
  ore_right_cancel _ _ _ h := ⟨1, by simp [mul_right_cancel h]⟩
  oreNum r _ := r
  oreDenom _ s := s
  ore_eq r s := by
    rcases s.property with ⟨n, hn⟩; change (s : ArtinMonoid M) * r = r * (s : ArtinMonoid M)
    rw [← hn]; exact ((commute_simpleLift_sq_of_isLongest hw₀ r).pow_left n).eq

/-- **Garside–Deligne–Brieskorn–Saito monoid embedding**: `ArtinMonoid.toArtinGroup M` is injective
whenever `M` admits a Coxeter system `cs` with a longest element `w₀`. -/
theorem toArtinGroup_injective_of_isLongest (hw₀ : cs.IsLongest w₀) :
    Function.Injective (ArtinMonoid.toArtinGroup M) := by
  let c : ArtinMonoid M := simpleLift cs w₀ ^ 2
  let S : Submonoid (ArtinMonoid M) := Submonoid.powers c
  let instOre : OreLocalization.OreSet S := oreSetPowersSimpleLiftSq hw₀
  let ν : ArtinMonoid M →* OreLocalization S (ArtinMonoid M) := OreLocalization.numeratorHom
  have hν_inj : Function.Injective ν := fun x y hxy ↦ by
    rcases OreLocalization.oreDiv_eq_iff.mp hxy with ⟨u, v, huv, hu1⟩
    simp only [Submonoid.smul_def, smul_eq_mul, OneMemClass.coe_one, mul_one] at huv hu1
    exact (mul_left_cancel (hu1 ▸ huv)).symm
  let sc : S := ⟨c, Submonoid.mem_powers c⟩
  have hunit : ∀ i : B, IsUnit (ν (gen M i)) := fun i ↦ by
    rcases leftDvd_simpleLift_of_isLongest hw₀ (gen_mem_simpleElements cs i) with ⟨q, hq⟩
    rcases rightDvd_simpleLift_of_isLongest hw₀ (gen_mem_simpleElements cs i) with ⟨p, hp⟩
    let b := ν (q * simpleLift cs w₀) * OreLocalization.oreDiv (1 : ArtinMonoid M) sc
    let d := OreLocalization.oreDiv (1 : ArtinMonoid M) sc * ν (simpleLift cs w₀ * p)
    have hab : ν (gen M i) * b = 1 := by
      rw [← mul_assoc, ← map_mul, show gen M i * (q * simpleLift cs w₀) = c by
        dsimp only [c]; rw [sq, ← mul_assoc, ← hq], OreLocalization.numeratorHom_apply]
      exact OreLocalization.mul_inv sc 1
    have hda : d * ν (gen M i) = 1 := by
      rw [mul_assoc, ← map_mul, show (simpleLift cs w₀ * p) * gen M i = c by
        dsimp only [c]; rw [sq, mul_assoc, ← hp], OreLocalization.numeratorHom_apply]
      exact OreLocalization.mul_inv 1 sc
    exact ⟨⟨ν (gen M i), b, hab,
      (by rw [← mul_one d, ← hab, ← mul_assoc, hda, one_mul] : d = b) ▸ hda⟩, rfl⟩
  let f : B → (OreLocalization S (ArtinMonoid M))ˣ := fun i ↦ (hunit i).unit
  have hbraid : ArtinGroup.IsLiftable M f := (ArtinGroup.isLiftable_iff M f).mpr fun i j ↦
    Units.ext <| by
      have hmap : ∀ w : List B, (((w.map f).prod : (OreLocalization S (ArtinMonoid M))ˣ) :
          OreLocalization S (ArtinMonoid M)) = ν ((w.map (gen M)).prod) := fun w ↦ by
        rw [← Units.coeHom_apply, map_list_prod, map_map, map_list_prod, map_map]
        exact congrArg prod (map_congr_left fun k _ ↦ (hunit k).unit_spec)
      rw [hmap, hmap, prod_map_gen_braidWord]
  let ψ := (Units.coeHom _).comp (ArtinGroup.lift M ⟨f, hbraid⟩)
  have hcomp : ψ.comp (toArtinGroup M) = ν := hom_ext fun i ↦ by
    simp only [ψ, MonoidHom.coe_comp, Function.comp_apply, toArtinGroup_gen, Units.coeHom_apply,
      ArtinGroup.lift_apply_gen]; exact (hunit i).unit_spec
  exact Function.Injective.of_comp (f := ψ) (by rwa [← MonoidHom.coe_comp, hcomp])

/-- Descent absorption: if every left descent of `w₀` is a right descent of `a`, then `a = w₀`. -/
theorem eq_of_isLongest_of_forall_isLeftDescent_imp_isRightDescent {a : W}
    (hw₀ : cs.IsLongest w₀) (h : ∀ i : B, cs.IsLeftDescent w₀ i → cs.IsRightDescent a i) :
    a = w₀ := by
  suffices hinv : a⁻¹ * w₀ = 1 from (mul_left_cancel (hinv.trans (inv_mul_cancel a).symm)).symm
  by_contra hne; obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
  have hlt := cs.isLeftDescent_iff.mp hi
  have h1 := hw₀.length_mul_add_length a⁻¹; rw [cs.length_inv] at h1
  have h2 := hw₀.length_mul_add_length (cs.simple i * a⁻¹)
  rw [mul_assoc, ← cs.length_inv (cs.simple i * a⁻¹), mul_inv_rev, inv_inv, cs.inv_simple] at h2
  have hrd := cs.isRightDescent_iff.mp (h i (hw₀.isLeftDescent i)); omega

private theorem ne_isLongest_of_mem_of_isChain_descent (hw₀ : cs.IsLongest w₀) : ∀ {l : List W},
    l.IsChain (fun a b ↦ ∀ i : B, cs.IsLeftDescent b i → cs.IsRightDescent a i) →
    l.head? ≠ some w₀ → ∀ w ∈ l, w ≠ w₀
  | [], _, _, _, hw => by simp at hw
  | [a], _, hhead, _, hw => mem_singleton.mp hw ▸ fun h ↦ hhead (by simp [h])
  | a :: b :: t, hc, hhead, w, hw => by
    have ha : a ≠ w₀ := fun h ↦ hhead (by simp [h])
    rcases isChain_cons_cons.mp hc with ⟨hab, hbt⟩
    have hb : b ≠ w₀ := fun h ↦
      ha (eq_of_isLongest_of_forall_isLeftDescent_imp_isRightDescent hw₀ (h ▸ hab))
    have iht := ne_isLongest_of_mem_of_isChain_descent hw₀ hbt (by simp [hb])
    rcases mem_cons.mp hw with rfl | hwt; exacts [ha, iht w hwt]

/-- Leading-`Δ` extraction: when `w₀ ≠ 1`, left multiplication by `simpleLift cs w₀ ^ m` prepends
`m` copies of `simpleLift cs w₀` to `leftGarsideNormalForm cs x`. -/
theorem leftGarsideNormalForm_simpleLift_pow_mul (hw₀ : cs.IsLongest w₀) (hw₀_ne : w₀ ≠ 1)
    (m : ℕ) (x : ArtinMonoid M) : leftGarsideNormalForm cs (simpleLift cs w₀ ^ m * x) =
      replicate m (simpleLift cs w₀) ++ leftGarsideNormalForm cs x := by
  have hdiv : ∀ y : ArtinMonoid M, maxSimpleLeftDiv cs (simpleLift cs w₀ * y) = simpleLift cs w₀ :=
    fun y ↦ (maxSimpleLeftDiv_mul_eq_left_iff_descent (simpleLift_mem_simpleElements cs w₀) y).mpr
      fun i _ ↦ (toCoxeterGroup_simpleLift cs w₀).symm ▸ hw₀.isRightDescent i
  induction m with
  | zero => simp
  | succ m ih =>
    have hΔ_ne : simpleLift cs w₀ ≠ 1 := fun h ↦
      hw₀_ne ((simpleLift_inj (cs := cs)).mp (h.trans (simpleLift_one cs).symm))
    have hmul_ne : simpleLift cs w₀ * (simpleLift cs w₀ ^ m * x) ≠ 1 :=
      fun h ↦ hΔ_ne ((hasNoNontrivialUnit M).eq_one_left h)
    have hquot := ((mul_eq_iff_eq_maxSimpleLeftQuot cs _ (simpleLift cs w₀ ^ m * x)).mp
      (by rw [hdiv])).symm
    rw [pow_succ', mul_assoc, leftGarsideNormalForm_of_ne_one cs hmul_ne, hdiv, hquot, ih,
      replicate_succ, cons_append]

end TauCeti.ArtinMonoid

namespace TauCeti.ArtinGroup

private lemma exists_replicate_append_head?_ne {α : Type*} (w₀ : α) : ∀ l₀ : List α,
    ∃ (k : ℕ) (l : List α), l₀ = replicate k w₀ ++ l ∧ l.head? ≠ some w₀
  | [] => ⟨0, [], rfl, by simp⟩
  | a :: t => by
    classical
    by_cases ha : a = w₀
    · subst ha; rcases exists_replicate_append_head?_ne a t with ⟨k, l, rfl, hl⟩
      exact ⟨k + 1, l, by rw [replicate_succ, cons_append], hl⟩
    · exact ⟨0, a :: t, rfl, by simp [ha]⟩

private lemma replicate_append_eq_of_head?_ne {α : Type*} {a : α} :
    ∀ {k₁ k₂ : ℕ} {l₁ l₂ : List α}, l₁.head? ≠ some a → l₂.head? ≠ some a →
      replicate k₁ a ++ l₁ = replicate k₂ a ++ l₂ → k₁ = k₂ ∧ l₁ = l₂
  | 0, 0, _, _, _, _, h => ⟨rfl, h⟩
  | 0, _ + 1, _, _, h₁, _, h => by
    rw [replicate_zero, nil_append, replicate_succ, cons_append] at h
    exact (h₁ (by rw [h]; rfl)).elim
  | _ + 1, 0, _, _, _, h₂, h => by
    rw [replicate_zero, nil_append, replicate_succ, cons_append] at h
    exact (h₂ (by rw [← h]; rfl)).elim
  | _ + 1, _ + 1, _, _, h₁, h₂, h =>
    let ⟨hk, hl⟩ := replicate_append_eq_of_head?_ne h₁ h₂ (List.cons.inj h).2; ⟨hk ▸ rfl, hl⟩

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w₀ : W}

/-- Group-level Matsumoto lift `W → ArtinGroup M`. -/
noncomputable def simpleLift (w : W) : ArtinGroup M :=
  ArtinMonoid.toArtinGroup M (ArtinMonoid.simpleLift cs w)

/-- Definitional expansion of `ArtinGroup.simpleLift`. -/
theorem simpleLift_def (w : W) :
    simpleLift cs w = ArtinMonoid.toArtinGroup M (ArtinMonoid.simpleLift cs w) := (rfl)

/-- `ArtinGroup.simpleLift cs` maps `1` to `1`. -/
@[simp, grind =] theorem simpleLift_one : simpleLift cs 1 = 1 := by
  rw [simpleLift_def, ArtinMonoid.simpleLift_one, map_one]

/-- `ArtinGroup.simpleLift cs` sends the simple reflection `cs.simple i` to `gen M i`. -/
@[simp, grind =] theorem simpleLift_simple (i : B) : simpleLift cs (cs.simple i) = gen M i := by
  rw [simpleLift_def, ArtinMonoid.simpleLift_simple, ArtinMonoid.toArtinGroup_gen]

/-- `toCoxeterGroup cs` is a left inverse to `ArtinGroup.simpleLift cs`. -/
@[simp, grind =] theorem toCoxeterGroup_simpleLift (w : W) :
    toCoxeterGroup cs (simpleLift cs w) = w := by
  rw [simpleLift_def, ArtinMonoid.toCoxeterGroup_toArtinGroup,
    ArtinMonoid.toCoxeterGroup_simpleLift]

/-- `ArtinGroup.simpleLift cs : W → ArtinGroup M` is injective. -/
theorem simpleLift_injective : Function.Injective (simpleLift cs) :=
  Function.LeftInverse.injective (toCoxeterGroup_simpleLift cs)

/-- Injectivity iff characterization for `ArtinGroup.simpleLift cs`. -/
@[simp, grind =] theorem simpleLift_inj {cs : CoxeterSystem M W} {u v : W} :
    simpleLift cs u = simpleLift cs v ↔ u = v := (simpleLift_injective cs).eq_iff

private lemma toArtinGroup_prod_map_simpleLift (l : List W) :
    ArtinMonoid.toArtinGroup M (l.map (ArtinMonoid.simpleLift cs)).prod =
      (l.map (simpleLift cs)).prod := by rw [map_list_prod, map_map]; rfl

/-- Centrality of `simpleLift cs w₀ ^ 2` in `ArtinGroup M`. -/
theorem commute_simpleLift_sq_of_isLongest {cs : CoxeterSystem M W} (hw₀ : cs.IsLongest w₀)
    (g : ArtinGroup M) : Commute (simpleLift cs w₀ ^ 2) g := by
  induction g using gen_induction_on with
  | one => exact Commute.one_right _
  | mul _ _ hx hy => exact hx.mul_right hy
  | inv _ hx => exact hx.inv_right
  | gen i => rw [commute_iff_eq, ← ArtinMonoid.toArtinGroup_gen M i, simpleLift_def, ← map_pow,
      ← map_mul, ← map_mul, (ArtinMonoid.commute_simpleLift_sq_of_isLongest hw₀ _).eq]

private noncomputable def longestOf (hw₀ : cs.IsLongest w₀) : W :=
  (⟨w₀, hw₀⟩ : ∃ w : W, cs.IsLongest w).choose

private lemma longestOf_eq (hw₀ : cs.IsLongest w₀) : longestOf cs hw₀ = w₀ :=
  ((⟨w₀, hw₀⟩ : ∃ w : W, cs.IsLongest w).choose_spec).unique hw₀

/-- Group-level Garside normal form predicate on `ArtinGroup M`. -/
def IsGarsideNormalForm (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) (d : ℤ) (l : List W) : Prop :=
  g = simpleLift cs (longestOf cs hw₀) ^ d * (l.map (simpleLift cs)).prod ∧
    l.head? ≠ some (longestOf cs hw₀) ∧ (∀ hl : l ≠ [], l.getLast hl ≠ 1) ∧
    l.IsChain (fun a b ↦ ∀ i : B, cs.IsLeftDescent b i → cs.IsRightDescent a i)

/-- Explicit characterization of `IsGarsideNormalForm cs hw₀ g d l` in terms of `w₀`. -/
@[simp, grind =] theorem isGarsideNormalForm_iff (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M)
    (d : ℤ) (l : List W) : IsGarsideNormalForm cs hw₀ g d l ↔
      g = simpleLift cs w₀ ^ d * (l.map (simpleLift cs)).prod ∧ l.head? ≠ some w₀ ∧
        (∀ hl : l ≠ [], l.getLast hl ≠ 1) ∧
        l.IsChain (fun a b ↦ ∀ i : B, cs.IsLeftDescent b i → cs.IsRightDescent a i) := by
  simp only [IsGarsideNormalForm, longestOf_eq]

/-- Equivalent all-factor characterization (`∀ w ∈ l, w ≠ 1 ∧ w ≠ w₀`) of `IsGarsideNormalForm`. -/
theorem isGarsideNormalForm_iff_forall (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) (d : ℤ)
    (l : List W) : IsGarsideNormalForm cs hw₀ g d l ↔
      g = simpleLift cs w₀ ^ d * (l.map (simpleLift cs)).prod ∧ (∀ w ∈ l, w ≠ 1 ∧ w ≠ w₀) ∧
        l.IsChain (fun a b ↦ ∀ i : B, cs.IsLeftDescent b i → cs.IsRightDescent a i) := by
  rw [isGarsideNormalForm_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hhead, hlast, hc⟩ ↦ ⟨fun w hw ↦
      ⟨ArtinMonoid.ne_one_of_mem_of_isChain_descent cs hc hlast w hw,
       ArtinMonoid.ne_isLongest_of_mem_of_isChain_descent hw₀ hc hhead w hw⟩, hc⟩,
    fun ⟨hall, hc⟩ ↦ ⟨fun hh ↦ (hall w₀ (mem_of_mem_head? hh)).2 rfl,
      fun hl ↦ (hall _ (getLast_mem hl)).1, hc⟩⟩

private theorem isGarsideNormalForm_simpleLift_zpow_nil (hw₀ : cs.IsLongest w₀) (d : ℤ) :
    IsGarsideNormalForm cs hw₀ (simpleLift cs w₀ ^ d) d [] :=
  (isGarsideNormalForm_iff cs hw₀ _ d []).mpr ⟨by simp, by simp, fun h ↦ (h rfl).elim, .nil⟩

private theorem exists_simpleLift_sq_pow_mul_eq_toArtinGroup {cs : CoxeterSystem M W}
    (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) : ∃ (m : ℕ) (x : ArtinMonoid M),
      (simpleLift cs w₀ ^ 2) ^ m * g = ArtinMonoid.toArtinGroup M x := by
  let P (h : ArtinGroup M) : Prop := ∃ (m : ℕ) (x : ArtinMonoid M),
    (simpleLift cs w₀ ^ 2) ^ m * h = ArtinMonoid.toArtinGroup M x
  have hmul : ∀ {a b : ArtinGroup M}, P a → P b → P (a * b) :=
    fun {a b} ⟨m₁, x₁, hx₁⟩ ⟨m₂, x₂, hx₂⟩ ↦ ⟨m₁ + m₂, x₁ * x₂, by
      rw [pow_add, mul_assoc _ _ (a * b), ← mul_assoc _ a,
        ((commute_simpleLift_sq_of_isLongest hw₀ a).pow_left m₂).eq, mul_assoc a, ← mul_assoc, hx₁,
        hx₂, map_mul]⟩
  suffices H : P g ∧ P g⁻¹ from H.1
  induction g using gen_induction_on with
  | one => exact ⟨⟨0, 1, by simp⟩, ⟨0, 1, by simp⟩⟩
  | mul g₁ g₂ ha hb => exact ⟨hmul ha.1 hb.1, mul_inv_rev g₁ g₂ ▸ hmul hb.2 ha.2⟩
  | inv g₁ ha => exact ⟨ha.2, (inv_inv g₁).symm ▸ ha.1⟩
  | gen i =>
    rcases ArtinMonoid.leftDvd_simpleLift_of_isLongest hw₀
      (ArtinMonoid.gen_mem_simpleElements cs i) with ⟨q, hq⟩
    refine ⟨⟨0, ArtinMonoid.gen M i, by simp⟩, ⟨1, q * ArtinMonoid.simpleLift cs w₀, ?_⟩⟩
    have hc : simpleLift cs w₀ ^ 2 =
        gen M i * ArtinMonoid.toArtinGroup M (q * ArtinMonoid.simpleLift cs w₀) := by
      rw [sq, simpleLift_def]; nth_rw 1 [hq]
      rw [map_mul, map_mul, ArtinMonoid.toArtinGroup_gen, mul_assoc]
    rw [pow_one, (commute_simpleLift_sq_of_isLongest hw₀ (gen M i)⁻¹).eq, hc, inv_mul_cancel_left]

/-- Every element `g : ArtinGroup M` admits a group Garside normal form `(d, l)`. -/
theorem exists_isGarsideNormalForm (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) :
    ∃ (d : ℤ) (l : List W), IsGarsideNormalForm cs hw₀ g d l := by
  obtain ⟨m, x, hx⟩ := exists_simpleLift_sq_pow_mul_eq_toArtinGroup hw₀ g
  have hs_nf := ArtinMonoid.isLeftGarsideNormalForm_leftGarsideNormalForm cs x
  let l₀ : List W := (ArtinMonoid.leftGarsideNormalForm cs x).map (ArtinMonoid.toCoxeterGroup cs)
  have hs_map : l₀.map (ArtinMonoid.simpleLift cs) = ArtinMonoid.leftGarsideNormalForm cs x := by
    rw [map_map, show map (ArtinMonoid.simpleLift cs ∘ ArtinMonoid.toCoxeterGroup cs) _ =
      (ArtinMonoid.leftGarsideNormalForm cs x).map id from map_congr_left fun u hu ↦
        ArtinMonoid.simpleLift_toCoxeterGroup_of_mem (hs_nf.2.1 u hu).1, map_id]
  obtain ⟨hne, hc⟩ := (ArtinMonoid.isLeftGarsideNormalForm_map_simpleLift_iff cs l₀).mp
    (by rwa [hs_map, hs_nf.1])
  obtain ⟨k, l, hl₀, hhead⟩ := exists_replicate_append_head?_ne w₀ l₀
  refine ⟨-(2 * m : ℤ) + (k : ℤ), l, (isGarsideNormalForm_iff cs hw₀ _ _ _).mpr
    ⟨?_, hhead, fun hl ↦ hne _ (hl₀ ▸ mem_append_right _ (getLast_mem hl)),
      hc.suffix ⟨replicate k w₀, hl₀.symm⟩⟩⟩
  have hprod_x : ArtinMonoid.toArtinGroup M x =
      simpleLift cs w₀ ^ (k : ℤ) * (l.map (simpleLift cs)).prod := by
    rw [← hs_nf.1, ← hs_map, toArtinGroup_prod_map_simpleLift, hl₀, map_append, prod_append,
      map_replicate, prod_replicate, zpow_natCast]
  have hpow2 : (simpleLift cs w₀ ^ 2) ^ m = simpleLift cs w₀ ^ (2 * m : ℤ) := by
    rw [← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [show g = simpleLift cs w₀ ^ (-(2 * m : ℤ)) * ArtinMonoid.toArtinGroup M x by
    rw [← hx, hpow2, zpow_neg, inv_mul_cancel_left], hprod_x, ← mul_assoc, ← zpow_add]

/-- When `w₀ ≠ 1`, both `d` and `l` are uniquely determined by `IsGarsideNormalForm`. -/
theorem IsGarsideNormalForm.unique_of_ne_one {cs : CoxeterSystem M W} {hw₀ : cs.IsLongest w₀}
    (hw₀_ne : w₀ ≠ 1) {g : ArtinGroup M} {d₁ d₂ : ℤ} {l₁ l₂ : List W}
    (h₁ : IsGarsideNormalForm cs hw₀ g d₁ l₁) (h₂ : IsGarsideNormalForm cs hw₀ g d₂ l₂) :
    d₁ = d₂ ∧ l₁ = l₂ := by
  rcases (isGarsideNormalForm_iff cs hw₀ g d₁ l₁).mp h₁ with ⟨hg₁, hhead₁, hlast₁, hc₁⟩
  rcases (isGarsideNormalForm_iff cs hw₀ g d₂ l₂).mp h₂ with ⟨hg₂, hhead₂, hlast₂, hc₂⟩
  let N : ℕ := (max (-d₁) (-d₂)).toNat
  let k₁ : ℕ := (d₁ + (N : ℤ)).toNat; let k₂ : ℕ := (d₂ + (N : ℤ)).toNat
  have hk₁ : (k₁ : ℤ) = d₁ + (N : ℤ) := Int.toNat_of_nonneg (by omega)
  have hk₂ : (k₂ : ℤ) = d₂ + (N : ℤ) := Int.toNat_of_nonneg (by omega)
  have hgrp : simpleLift cs w₀ ^ (k₁ : ℤ) * (l₁.map (simpleLift cs)).prod =
      simpleLift cs w₀ ^ (k₂ : ℤ) * (l₂.map (simpleLift cs)).prod := by
    rw [hk₁, hk₂, add_comm d₁, add_comm d₂, zpow_add, zpow_add, mul_assoc, mul_assoc, ← hg₁, ← hg₂]
  have hmon := ArtinMonoid.toArtinGroup_injective_of_isLongest hw₀ (show
      ArtinMonoid.toArtinGroup M
          (ArtinMonoid.simpleLift cs w₀ ^ k₁ * (l₁.map (ArtinMonoid.simpleLift cs)).prod) =
        ArtinMonoid.toArtinGroup M
          (ArtinMonoid.simpleLift cs w₀ ^ k₂ * (l₂.map (ArtinMonoid.simpleLift cs)).prod) by
    simpa only [map_mul, map_pow, toArtinGroup_prod_map_simpleLift, ← simpleLift_def,
      ← zpow_natCast] using hgrp)
  have hnf₁ := ((ArtinMonoid.isLeftGarsideNormalForm_map_simpleLift_iff cs l₁).mpr
    ⟨ArtinMonoid.ne_one_of_mem_of_isChain_descent cs hc₁ hlast₁, hc₁⟩).eq_leftGarsideNormalForm.symm
  have hnf₂ := ((ArtinMonoid.isLeftGarsideNormalForm_map_simpleLift_iff cs l₂).mpr
    ⟨ArtinMonoid.ne_one_of_mem_of_isChain_descent cs hc₂ hlast₂, hc₂⟩).eq_leftGarsideNormalForm.symm
  have hl_eq := congrArg (ArtinMonoid.leftGarsideNormalForm cs) hmon
  rw [ArtinMonoid.leftGarsideNormalForm_simpleLift_pow_mul hw₀ hw₀_ne,
    ArtinMonoid.leftGarsideNormalForm_simpleLift_pow_mul hw₀ hw₀_ne, hnf₁, hnf₂,
    ← map_replicate, ← map_replicate, ← map_append, ← map_append] at hl_eq
  rcases replicate_append_eq_of_head?_ne hhead₁ hhead₂
    (map_injective_iff.mpr (ArtinMonoid.simpleLift_injective cs) hl_eq) with ⟨_, rfl⟩
  exact ⟨by omega, rfl⟩

/-- Unconditional uniqueness of the Garside factor sequence `l` for all `hw₀ : cs.IsLongest w₀`. -/
theorem IsGarsideNormalForm.factors_unique {cs : CoxeterSystem M W} {hw₀ : cs.IsLongest w₀}
    {g : ArtinGroup M} {d₁ d₂ : ℤ} {l₁ l₂ : List W}
    (h₁ : IsGarsideNormalForm cs hw₀ g d₁ l₁) (h₂ : IsGarsideNormalForm cs hw₀ g d₂ l₂) :
    l₁ = l₂ := by
  by_cases hw₀_ne : w₀ = 1
  · have hall1 : ∀ w : W, w = 1 := fun w ↦ cs.length_eq_zero_iff.mp
      (Nat.le_zero.mp (by simpa [hw₀_ne] using hw₀.length_le w))
    rw [Classical.byContradiction fun hne ↦
        ((isGarsideNormalForm_iff cs hw₀ g d₁ l₁).mp h₁).2.2.1 hne (hall1 _),
      Classical.byContradiction fun hne ↦
        ((isGarsideNormalForm_iff cs hw₀ g d₂ l₂).mp h₂).2.2.1 hne (hall1 _)]
  · exact (h₁.unique_of_ne_one hw₀_ne h₂).2

/-- Existence and uniqueness of the group Garside normal form `(d, l)` whenever `w₀ ≠ 1`. -/
theorem existsUnique_isGarsideNormalForm (hw₀ : cs.IsLongest w₀) (hw₀_ne : w₀ ≠ 1)
    (g : ArtinGroup M) : ∃! p : ℤ × List W, IsGarsideNormalForm cs hw₀ g p.1 p.2 :=
  let ⟨d, l, hdl⟩ := exists_isGarsideNormalForm cs hw₀ g
  ⟨(d, l), hdl, fun ⟨_, _⟩ h' ↦ Prod.ext (h'.unique_of_ne_one hw₀_ne hdl).1
    (h'.unique_of_ne_one hw₀_ne hdl).2⟩

/-- Normalized group Garside normal form `(d, l) : ℤ × List W` of `g : ArtinGroup M`. -/
noncomputable def garsideNormalForm (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) : ℤ × List W := by
  classical
  exact if hw₀_ne : w₀ = 1 then (0, [])
    else (existsUnique_isGarsideNormalForm cs hw₀ hw₀_ne g).choose

/-- The Garside degree (infimum) `d : ℤ` of `g : ArtinGroup M`. -/
noncomputable def garsideDeg (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) : ℤ :=
  (garsideNormalForm cs hw₀ g).1

/-- Definitional expansion of `garsideDeg`. -/
theorem garsideDeg_def (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) :
    garsideDeg cs hw₀ g = (garsideNormalForm cs hw₀ g).1 := (rfl)

/-- The Garside factor list `l : List W` of `g : ArtinGroup M`. -/
noncomputable def garsideFactors (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) : List W :=
  (garsideNormalForm cs hw₀ g).2

/-- Definitional expansion of `garsideFactors`. -/
theorem garsideFactors_def (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) :
    garsideFactors cs hw₀ g = (garsideNormalForm cs hw₀ g).2 := (rfl)

/-- The Garside length `(garsideFactors cs hw₀ g).length` of `g : ArtinGroup M`. -/
noncomputable def garsideLength (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) : ℕ :=
  (garsideFactors cs hw₀ g).length

/-- Definitional expansion of `garsideLength`. -/
theorem garsideLength_def (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) :
    garsideLength cs hw₀ g = (garsideFactors cs hw₀ g).length := (rfl)

/-- `(garsideDeg cs hw₀ g, garsideFactors cs hw₀ g)` is a Garside normal form of `g`. -/
theorem isGarsideNormalForm_garsideNormalForm (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) :
    IsGarsideNormalForm cs hw₀ g (garsideDeg cs hw₀ g) (garsideFactors cs hw₀ g) := by
  by_cases hw₀_eq : w₀ = 1
  · rw [garsideDeg_def, garsideFactors_def, show garsideNormalForm cs hw₀ g = (0, []) by
      simp [garsideNormalForm, hw₀_eq]]
    have hg1 : g = 1 := gen_induction_on (p := fun x ↦ x = 1) M g
      (fun i ↦ False.elim <| Nat.not_le_of_gt (by simp [hw₀_eq] : cs.length w₀ <
        cs.length (cs.simple i)) (hw₀.length_le _))
      rfl (fun _ _ ha hb ↦ by rw [ha, hb, one_mul]) (fun _ ha ↦ by rw [ha, inv_one])
    rw [hg1]; simpa only [zpow_zero] using isGarsideNormalForm_simpleLift_zpow_nil cs hw₀ 0
  · rw [garsideDeg_def, garsideFactors_def, show garsideNormalForm cs hw₀ g =
      (existsUnique_isGarsideNormalForm cs hw₀ hw₀_eq g).choose by simp [garsideNormalForm, hw₀_eq]]
    exact (existsUnique_isGarsideNormalForm cs hw₀ hw₀_eq g).choose_spec.1

/-- Any Garside normal form factor sequence of `g` equals `garsideFactors cs hw₀ g`. -/
theorem IsGarsideNormalForm.eq_garsideFactors {cs : CoxeterSystem M W} {hw₀ : cs.IsLongest w₀}
    {g : ArtinGroup M} {d : ℤ} {l : List W} (h : IsGarsideNormalForm cs hw₀ g d l) :
    l = garsideFactors cs hw₀ g := h.factors_unique (isGarsideNormalForm_garsideNormalForm cs hw₀ g)

/-- When `w₀ ≠ 1`, any Garside normal form `(d, l)` of `g` equals `garsideNormalForm cs hw₀ g`. -/
theorem IsGarsideNormalForm.eq_garsideNormalForm {cs : CoxeterSystem M W} {hw₀ : cs.IsLongest w₀}
    (hw₀_ne : w₀ ≠ 1) {g : ArtinGroup M} {d : ℤ} {l : List W}
    (h : IsGarsideNormalForm cs hw₀ g d l) : (d, l) = garsideNormalForm cs hw₀ g :=
  Prod.ext (h.unique_of_ne_one hw₀_ne (isGarsideNormalForm_garsideNormalForm cs hw₀ g)).1
    h.eq_garsideFactors

/-- The normalized Garside normal form of `1` is `(0, [])`. -/
@[simp, grind =] theorem garsideNormalForm_one (hw₀ : cs.IsLongest w₀) :
    garsideNormalForm cs hw₀ 1 = (0, []) := by
  by_cases hw₀_eq : w₀ = 1; · simp [garsideNormalForm, hw₀_eq]
  exact ((zpow_zero (simpleLift cs w₀) ▸
    isGarsideNormalForm_simpleLift_zpow_nil cs hw₀ 0).eq_garsideNormalForm hw₀_eq).symm

/-- The Garside degree of `1` is `0`. -/
@[simp, grind =] theorem garsideDeg_one (hw₀ : cs.IsLongest w₀) : garsideDeg cs hw₀ 1 = 0 := by
  rw [garsideDeg_def, garsideNormalForm_one]

/-- The Garside factor list of `1` is empty. -/
@[simp, grind =] theorem garsideFactors_one (hw₀ : cs.IsLongest w₀) :
    garsideFactors cs hw₀ 1 = [] := by rw [garsideFactors_def, garsideNormalForm_one]

/-- The Garside length of `1` is `0`. -/
@[simp, grind =] theorem garsideLength_one (hw₀ : cs.IsLongest w₀) :
    garsideLength cs hw₀ 1 = 0 := by rw [garsideLength_def, garsideFactors_one, length_nil]

/-- `garsideLength cs hw₀ g = 0` iff `g` is an integer power of `simpleLift cs w₀`. -/
theorem garsideLength_eq_zero_iff (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) :
    garsideLength cs hw₀ g = 0 ↔ ∃ d : ℤ, g = simpleLift cs w₀ ^ d := by
  refine ⟨fun hlen ↦ ⟨garsideDeg cs hw₀ g, ?_⟩, fun ⟨d, h⟩ ↦ h ▸ congrArg length
    (isGarsideNormalForm_simpleLift_zpow_nil cs hw₀ d).eq_garsideFactors.symm⟩
  simpa only [eq_nil_of_length_eq_zero hlen, map_nil, prod_nil, mul_one] using
    ((isGarsideNormalForm_iff cs hw₀ g _ _).mp (isGarsideNormalForm_garsideNormalForm cs hw₀ g)).1

private theorem isGarsideNormalForm_zpow_mul {cs : CoxeterSystem M W} (hw₀ : cs.IsLongest w₀)
    (k : ℤ) (g : ArtinGroup M) : IsGarsideNormalForm cs hw₀ (simpleLift cs w₀ ^ k * g)
      (k + garsideDeg cs hw₀ g) (garsideFactors cs hw₀ g) := by
  rcases (isGarsideNormalForm_iff cs hw₀ g _ _).mp
    (isGarsideNormalForm_garsideNormalForm cs hw₀ g) with ⟨hg, hhead, hlast, hc⟩
  exact (isGarsideNormalForm_iff cs hw₀ _ _ _).mpr ⟨by nth_rw 1 [hg]; rw [← mul_assoc, ← zpow_add],
    hhead, hlast, hc⟩

/-- Left multiplication by `simpleLift cs w₀ ^ k` leaves `garsideFactors` invariant. -/
@[simp, grind =] theorem garsideFactors_simpleLift_zpow_mul (hw₀ : cs.IsLongest w₀) (k : ℤ)
    (g : ArtinGroup M) :
    garsideFactors cs hw₀ (simpleLift cs w₀ ^ k * g) = garsideFactors cs hw₀ g :=
  (isGarsideNormalForm_zpow_mul hw₀ k g).eq_garsideFactors.symm

/-- Left multiplication by `simpleLift cs w₀ ^ k` leaves `garsideLength` invariant. -/
@[simp, grind =] theorem garsideLength_simpleLift_zpow_mul (hw₀ : cs.IsLongest w₀) (k : ℤ)
    (g : ArtinGroup M) :
    garsideLength cs hw₀ (simpleLift cs w₀ ^ k * g) = garsideLength cs hw₀ g := by
  rw [garsideLength_def, garsideFactors_simpleLift_zpow_mul, ← garsideLength_def]

/-- When `w₀ ≠ 1`, left multiplication by `simpleLift cs w₀ ^ k` shifts `garsideDeg` by `k`. -/
theorem garsideDeg_simpleLift_zpow_mul (hw₀ : cs.IsLongest w₀) (hw₀_ne : w₀ ≠ 1) (k : ℤ)
    (g : ArtinGroup M) : garsideDeg cs hw₀ (simpleLift cs w₀ ^ k * g) = k + garsideDeg cs hw₀ g :=
  (congrArg Prod.fst ((isGarsideNormalForm_zpow_mul hw₀ k g).eq_garsideNormalForm hw₀_ne)).symm

private theorem isGarsideNormalForm_mul_isLongest {cs : CoxeterSystem M W} {hw₀ : cs.IsLongest w₀}
    {g : ArtinGroup M} {d : ℤ} {l : List W} (h : IsGarsideNormalForm cs hw₀ g d l) :
    IsGarsideNormalForm cs hw₀ (g * simpleLift cs w₀) (d + 1) (l.map fun w ↦ w₀ * w * w₀) := by
  have hprod : ∀ t : List W, (t.map (simpleLift cs)).prod * simpleLift cs w₀ =
      simpleLift cs w₀ * ((t.map fun w ↦ w₀ * w * w₀).map (simpleLift cs)).prod := fun t ↦ by
    induction t with
    | nil => simp
    | cons w t ih =>
      have hcomm : simpleLift cs w₀ * simpleLift cs (w₀ * w * w₀) =
          simpleLift cs w * simpleLift cs w₀ := by
        simpa only [simpleLift_def, ← map_mul, ArtinMonoid.conj_isLongest_involutive hw₀] using
          congrArg (ArtinMonoid.toArtinGroup M)
            (ArtinMonoid.simpleLift_isLongest_mul_simpleLift hw₀ (w₀ * w * w₀))
      rw [map_cons, prod_cons, mul_assoc, ih, ← mul_assoc, hcomm.symm, mul_assoc, map_cons,
        map_cons, prod_cons]
  rcases (isGarsideNormalForm_iff_forall cs hw₀ g d l).mp h with ⟨hg, hall, hc⟩
  refine (isGarsideNormalForm_iff_forall cs hw₀ _ _ _).mpr
    ⟨by rw [hg, mul_assoc, hprod, ← mul_assoc, ← zpow_add_one], ?_, ?_⟩
  · intro u hu; rcases mem_map.mp hu with ⟨w, hw, rfl⟩
    exact ⟨fun h1 ↦ (hall w hw).1 (by
        rw [← ArtinMonoid.conj_isLongest_involutive hw₀ w, h1, mul_one, hw₀.mul_self]),
      fun hw0 ↦ (hall w hw).2 (by
        rw [← ArtinMonoid.conj_isLongest_involutive hw₀ w, hw0, hw₀.mul_self, one_mul])⟩
  · refine isChain_map_of_isChain (fun w ↦ w₀ * w * w₀) (fun a b hab j hj ↦ ?_) hc
    obtain ⟨i, hi, -⟩ := ArtinMonoid.existsUnique_simple_conj_of_isLongest hw₀ j
    have hji : w₀ * cs.simple i * w₀ = cs.simple j := by
      rw [← hi, ArtinMonoid.conj_isLongest_involutive hw₀]
    have hLj : cs.IsLeftDescent b i := by
      rw [cs.isLeftDescent_iff] at hj ⊢
      rwa [show cs.simple j * (w₀ * b * w₀) = w₀ * (cs.simple i * b) * w₀ by
        rw [← hji]; simp only [mul_assoc, hw₀.mul_mul_cancel_left],
        ArtinMonoid.length_conj_of_isLongest hw₀, ArtinMonoid.length_conj_of_isLongest hw₀] at hj
    have hRi := cs.isRightDescent_iff.mp (hab i hLj)
    rw [cs.isRightDescent_iff, show w₀ * a * w₀ * cs.simple j = w₀ * (a * cs.simple i) * w₀ by
      rw [← hji]; simp only [mul_assoc, hw₀.mul_mul_cancel_left],
      ArtinMonoid.length_conj_of_isLongest hw₀, ArtinMonoid.length_conj_of_isLongest hw₀]; exact hRi

/-- Right multiplication by `simpleLift cs w₀ ^ k` leaves `garsideLength` invariant. -/
@[simp, grind =] theorem garsideLength_mul_simpleLift_zpow (hw₀ : cs.IsLongest w₀)
    (g : ArtinGroup M) (k : ℤ) :
    garsideLength cs hw₀ (g * simpleLift cs w₀ ^ k) = garsideLength cs hw₀ g := by
  have hnat : ∀ (x : ArtinGroup M) (n : ℕ),
      garsideLength cs hw₀ (x * simpleLift cs w₀ ^ n) = garsideLength cs hw₀ x := fun x n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnf := isGarsideNormalForm_mul_isLongest
        (isGarsideNormalForm_garsideNormalForm cs hw₀ (x * simpleLift cs w₀ ^ n))
      have h := (congrArg length hnf.eq_garsideFactors).symm
      rw [length_map, ← garsideLength_def, ← garsideLength_def] at h
      rw [pow_succ, ← mul_assoc, h, ih]
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat g n
  | negSucc n =>
    have h := hnat (g * simpleLift cs w₀ ^ Int.negSucc n) (n + 1)
    rw [mul_assoc, ← zpow_natCast, ← zpow_add,
      show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero, mul_one] at h; exact h.symm

/-- The `k`-th Garside prefix of `g : ArtinGroup M`. -/
noncomputable def garsidePrefix (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) (k : ℕ) : ArtinGroup M :=
  simpleLift cs w₀ ^ garsideDeg cs hw₀ g *
    (((garsideFactors cs hw₀ g).take k).map (simpleLift cs)).prod

/-- Definitional expansion of `garsidePrefix`. -/
theorem garsidePrefix_def (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) (k : ℕ) :
    garsidePrefix cs hw₀ g k = simpleLift cs w₀ ^ garsideDeg cs hw₀ g *
      (((garsideFactors cs hw₀ g).take k).map (simpleLift cs)).prod := (rfl)

/-- The `0`-th Garside prefix of `g` is `simpleLift cs w₀ ^ garsideDeg cs hw₀ g`. -/
@[simp, grind =] theorem garsidePrefix_zero (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) :
    garsidePrefix cs hw₀ g 0 = simpleLift cs w₀ ^ garsideDeg cs hw₀ g := by simp [garsidePrefix_def]

/-- The full Garside prefix of `g` at `garsideLength cs hw₀ g` recovers `g`. -/
@[simp, grind =] theorem garsidePrefix_garsideLength (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) :
    garsidePrefix cs hw₀ g (garsideLength cs hw₀ g) = g := by
  rw [garsidePrefix_def, garsideLength_def, take_length]
  exact ((isGarsideNormalForm_iff cs hw₀ g _ _).mp
    (isGarsideNormalForm_garsideNormalForm cs hw₀ g)).1.symm

/-- The Garside factors of `garsidePrefix cs hw₀ g k` are `(garsideFactors cs hw₀ g).take k`. -/
@[simp, grind =] theorem garsideFactors_garsidePrefix (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M)
    (k : ℕ) : garsideFactors cs hw₀ (garsidePrefix cs hw₀ g k) =
      (garsideFactors cs hw₀ g).take k := by
  rcases (isGarsideNormalForm_iff_forall cs hw₀ g _ _).mp
    (isGarsideNormalForm_garsideNormalForm cs hw₀ g) with ⟨_, hall, hc⟩
  exact ((isGarsideNormalForm_iff_forall cs hw₀ _ _ _).mpr ⟨garsidePrefix_def cs hw₀ g k,
    fun w hw ↦ hall w (mem_of_mem_take hw), hc.take k⟩).eq_garsideFactors.symm

/-- For `k ≤ garsideLength cs hw₀ g`, `garsidePrefix cs hw₀ g k` has Garside length `k`. -/
theorem garsideLength_garsidePrefix (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) {k : ℕ}
    (hk : k ≤ garsideLength cs hw₀ g) : garsideLength cs hw₀ (garsidePrefix cs hw₀ g k) = k := by
  rw [garsideLength_def, garsideFactors_garsidePrefix, length_take, ← garsideLength_def,
    Nat.min_eq_left hk]

/-- Predicate characterizing when `u : W` is an admissible Garside suffix for `g`. -/
def IsGarsideSuffix (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) (u : W) : Prop :=
  u ≠ 1 ∧ ((garsideFactors cs hw₀ g = [] ∧ u ≠ longestOf cs hw₀) ∨
    ∃ hl : garsideFactors cs hw₀ g ≠ [],
      ∀ i : B, cs.IsLeftDescent u i → cs.IsRightDescent ((garsideFactors cs hw₀ g).getLast hl) i)

/-- Explicit characterization of `IsGarsideSuffix cs hw₀ g u` in terms of `w₀`. -/
@[simp, grind =] theorem isGarsideSuffix_iff (hw₀ : cs.IsLongest w₀) (g : ArtinGroup M) (u : W) :
    IsGarsideSuffix cs hw₀ g u ↔ u ≠ 1 ∧ ((garsideFactors cs hw₀ g = [] ∧ u ≠ w₀) ∨
      ∃ hl : garsideFactors cs hw₀ g ≠ [], ∀ i : B, cs.IsLeftDescent u i →
        cs.IsRightDescent ((garsideFactors cs hw₀ g).getLast hl) i) := by
  simp only [IsGarsideSuffix, longestOf_eq]

/-- Garside suffix concatenation onto a Garside normal form `(d, l)`. -/
theorem isGarsideNormalForm_mul_simpleLift {cs : CoxeterSystem M W} {hw₀ : cs.IsLongest w₀}
    {g : ArtinGroup M} {d : ℤ} {l : List W} {u : W} (hg : IsGarsideNormalForm cs hw₀ g d l)
    (hu1 : u ≠ 1) (hsuf : (l = [] ∧ u ≠ w₀) ∨
      ∃ hl : l ≠ [], ∀ i : B, cs.IsLeftDescent u i → cs.IsRightDescent (l.getLast hl) i) :
    IsGarsideNormalForm cs hw₀ (g * simpleLift cs u) d (l ++ [u]) := by
  rcases (isGarsideNormalForm_iff cs hw₀ g d l).mp hg with ⟨hprod, hhead, _, hc⟩
  refine (isGarsideNormalForm_iff cs hw₀ _ _ _).mpr ⟨?_, ?_, fun _ ↦ by simpa using hu1, ?_⟩
  · rw [hprod, map_append, prod_append, map_singleton, prod_singleton, mul_assoc]
  · cases l with
    | nil => rcases hsuf with ⟨_, huw⟩ | ⟨hl, _⟩; exacts [by simp [huw], (hl rfl).elim]
    | cons a t => simpa using hhead
  · refine hc.append (isChain_singleton u) fun x hx y hy ↦ ?_
    simp only [head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
    rcases hsuf with ⟨rfl, _⟩ | ⟨hl, hdesc⟩; · simp at hx
    rw [getLast?_eq_some_getLast hl, Option.mem_def, Option.some.injEq] at hx; exact hx ▸ hdesc

/-- Appending an admissible Garside suffix `u` appends `u` to `garsideFactors`. -/
theorem IsGarsideSuffix.garsideFactors_mul_simpleLift {cs : CoxeterSystem M W}
    {hw₀ : cs.IsLongest w₀} {g : ArtinGroup M} {u : W} (h : IsGarsideSuffix cs hw₀ g u) :
    garsideFactors cs hw₀ (g * simpleLift cs u) = garsideFactors cs hw₀ g ++ [u] :=
  let ⟨hu1, hsuf⟩ := (isGarsideSuffix_iff cs hw₀ g u).mp h
  (isGarsideNormalForm_mul_simpleLift (isGarsideNormalForm_garsideNormalForm cs hw₀ g)
    hu1 hsuf).eq_garsideFactors.symm

/-- Appending an admissible Garside suffix `u` increases `garsideLength` by `1`. -/
theorem IsGarsideSuffix.garsideLength_mul_simpleLift {cs : CoxeterSystem M W}
    {hw₀ : cs.IsLongest w₀} {g : ArtinGroup M} {u : W} (h : IsGarsideSuffix cs hw₀ g u) :
    garsideLength cs hw₀ (g * simpleLift cs u) = garsideLength cs hw₀ g + 1 := by
  rw [garsideLength_def, h.garsideFactors_mul_simpleLift, length_append, length_singleton,
    ← garsideLength_def]

end TauCeti.ArtinGroup

namespace TauCeti.BraidGroup

open Equiv.Perm (isLongest_permCoxeterSystem_revPerm permCoxeterSystem_length_revPerm)

/-- `ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))` is injective for every `n : ℕ`. -/
theorem toBraidGroup_injective (n : ℕ) :
    Function.Injective (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))) :=
  ArtinMonoid.toArtinGroup_injective_of_isLongest (isLongest_permCoxeterSystem_revPerm n)

/-- Positive permutation lift `Equiv.Perm (Fin n) → BraidGroup n`. -/
noncomputable def positiveLift {n : ℕ} (w : Equiv.Perm (Fin n)) : BraidGroup n :=
  ArtinGroup.simpleLift (permCoxeterSystem n) w

/-- Definitional expansion of `positiveLift`. -/
theorem positiveLift_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    positiveLift w = ArtinGroup.simpleLift (permCoxeterSystem n) w := (rfl)

/-- `positiveLift` sends the identity permutation to `1`. -/
@[simp, grind =] theorem positiveLift_one (n : ℕ) : positiveLift (1 : Equiv.Perm (Fin n)) = 1 :=
  ArtinGroup.simpleLift_one (permCoxeterSystem n)

/-- `positiveLift` sends the adjacent transposition `transposition i` to `sigma i`. -/
@[simp, grind =] theorem positiveLift_transposition {n : ℕ} (i : Fin (n - 1)) :
    positiveLift (transposition i) = sigma i := by
  rw [positiveLift_def, ← permCoxeterSystem_simple i, ArtinGroup.simpleLift_simple, sigma_eq_gen]

/-- `positiveLift` is injective on `Equiv.Perm (Fin n)`. -/
theorem positiveLift_injective (n : ℕ) : Function.Injective (positiveLift (n := n)) :=
  ArtinGroup.simpleLift_injective (permCoxeterSystem n)

/-- Injectivity iff characterization for `positiveLift`. -/
@[simp, grind =] theorem positiveLift_inj {n : ℕ} {u v : Equiv.Perm (Fin n)} :
    positiveLift u = positiveLift v ↔ u = v := (positiveLift_injective n).eq_iff

/-- `permHom n` is a left inverse to `positiveLift`. -/
@[simp, grind =] theorem permHom_positiveLift {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permHom n (positiveLift w) = w := by
  rw [permHom_eq_toCoxeterGroup, positiveLift_def, ArtinGroup.toCoxeterGroup_simpleLift]

/-- The positive lift of `Fin.revPerm` equals Garside's positive half-twist `halfTwist n`. -/
@[simp, grind =] theorem positiveLift_revPerm (n : ℕ) :
    positiveLift (Fin.revPerm : Equiv.Perm (Fin n)) = halfTwist n := by
  have hsig : ∀ m : ℕ, ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      ArtinMonoid.toArtinGroup _ a = sigmaNat n m := fun m ↦ by
    rw [sigmaNat_def]; split_ifs with hm
    · let j : Fin (n - 1) := ⟨m, hm⟩
      exact ⟨ArtinMonoid.gen _ j, (ArtinMonoid.toArtinGroup_gen _ j).trans (sigma_eq_gen j).symm⟩
    · exact ⟨1, map_one _⟩
  have hdesc : ∀ i len : ℕ, ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      ArtinMonoid.toArtinGroup _ a = descSweep n i len := fun i len ↦ by
    induction len with
    | zero => exact ⟨1, (map_one _).trans (descSweep_zero n i).symm⟩
    | succ l ih =>
      rcases hsig (i + l) with ⟨a, ha⟩; rcases ih with ⟨b, hb⟩
      exact ⟨a * b, by rw [map_mul, ha, hb, descSweep_succ]⟩
  have hpart : ∀ k : ℕ, ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      ArtinMonoid.toArtinGroup _ a = partialHalfTwist n k := fun k ↦ by
    induction k with
    | zero => exact ⟨1, (map_one _).trans (partialHalfTwist_zero n).symm⟩
    | succ k ih =>
      rcases ih with ⟨a, ha⟩; rcases hdesc 0 k with ⟨b, hb⟩
      exact ⟨a * b, by rw [map_mul, ha, hb, partialHalfTwist_succ]⟩
  obtain ⟨Δ, hΔ⟩ := hpart n; rw [← halfTwist_def] at hΔ
  have hperm : ArtinMonoid.toCoxeterGroup (permCoxeterSystem n) Δ = Fin.revPerm := by
    rw [← ArtinMonoid.toCoxeterGroup_toArtinGroup, hΔ, ← permHom_eq_toCoxeterGroup]
    exact Equiv.ext fun i ↦ permHom_halfTwist n i
  have hval := congrArg Multiplicative.toAdd
    ((ArtinMonoid.exponentSum_toArtinGroup (CoxeterMatrix.A (n - 1)) Δ).symm.trans
      (hΔ ▸ exponentSum_halfTwist n))
  simp only [toAdd_ofAdd] at hval
  have hmem : Δ ∈ ArtinMonoid.SimpleElements (permCoxeterSystem n) := by
    rw [ArtinMonoid.mem_simpleElements_iff_wordLen_eq, hperm,
      permCoxeterSystem_length_revPerm]; omega
  rw [positiveLift_def, ArtinGroup.simpleLift_def, ← hperm,
    ArtinMonoid.simpleLift_toCoxeterGroup_of_mem hmem, hΔ]

variable {n : ℕ}

/-- Classical Garside normal form predicate on `BraidGroup n`. -/
def IsGarsideNormalForm (σ : BraidGroup n) (d : ℤ) (l : List (Equiv.Perm (Fin n))) : Prop :=
  σ = halfTwist n ^ d * (l.map positiveLift).prod ∧
    l.head? ≠ some Fin.revPerm ∧ (∀ hl : l ≠ [], l.getLast hl ≠ 1) ∧
    l.IsChain (fun a b ↦ ∀ i : Fin (n - 1),
      (permCoxeterSystem n).IsLeftDescent b i → (permCoxeterSystem n).IsRightDescent a i)

/-- Explicit expansion of `BraidGroup.IsGarsideNormalForm`. -/
@[simp, grind =] theorem isGarsideNormalForm_iff (σ : BraidGroup n) (d : ℤ)
    (l : List (Equiv.Perm (Fin n))) : IsGarsideNormalForm σ d l ↔
      σ = halfTwist n ^ d * (l.map positiveLift).prod ∧ l.head? ≠ some Fin.revPerm ∧
        (∀ hl : l ≠ [], l.getLast hl ≠ 1) ∧ l.IsChain (fun a b ↦ ∀ i : Fin (n - 1),
          (permCoxeterSystem n).IsLeftDescent b i →
            (permCoxeterSystem n).IsRightDescent a i) := Iff.rfl

/-- Bridge between `BraidGroup.IsGarsideNormalForm` and `ArtinGroup.IsGarsideNormalForm`. -/
theorem isGarsideNormalForm_iff_artinGroup (σ : BraidGroup n) (d : ℤ)
    (l : List (Equiv.Perm (Fin n))) : IsGarsideNormalForm σ d l ↔
      ArtinGroup.IsGarsideNormalForm (permCoxeterSystem n)
        (isLongest_permCoxeterSystem_revPerm n) σ d l := by
  rw [isGarsideNormalForm_iff, ArtinGroup.isGarsideNormalForm_iff, ← positiveLift_revPerm]; rfl

/-- Equivalent all-factor characterization (`∀ w ∈ l, w ≠ 1 ∧ w ≠ Fin.revPerm`) of
`BraidGroup.IsGarsideNormalForm`. -/
theorem isGarsideNormalForm_iff_forall (σ : BraidGroup n) (d : ℤ)
    (l : List (Equiv.Perm (Fin n))) : IsGarsideNormalForm σ d l ↔
      σ = halfTwist n ^ d * (l.map positiveLift).prod ∧
        (∀ w ∈ l, w ≠ 1 ∧ w ≠ Fin.revPerm) ∧ l.IsChain (fun a b ↦ ∀ i : Fin (n - 1),
          (permCoxeterSystem n).IsLeftDescent b i → (permCoxeterSystem n).IsRightDescent a i) := by
  rw [isGarsideNormalForm_iff_artinGroup, ArtinGroup.isGarsideNormalForm_iff_forall,
    ← positiveLift_revPerm]; rfl

private lemma revPerm_ne_one_of_two_le (hn : 2 ≤ n) : (Fin.revPerm : Equiv.Perm (Fin n)) ≠ 1 :=
  fun h ↦ by
    have h0 := congrArg (fun p : Equiv.Perm (Fin n) ↦ (p ⟨0, by omega⟩ : ℕ)) h
    simp only [Fin.revPerm_apply, Fin.val_rev, Equiv.Perm.one_apply] at h0; omega

/-- Every braid `σ : BraidGroup n` admits a Garside normal form `(d, l)`. -/
theorem exists_isGarsideNormalForm (σ : BraidGroup n) :
    ∃ (d : ℤ) (l : List (Equiv.Perm (Fin n))), IsGarsideNormalForm σ d l :=
  let ⟨d, l, h⟩ := ArtinGroup.exists_isGarsideNormalForm (permCoxeterSystem n)
    (isLongest_permCoxeterSystem_revPerm n) σ
  ⟨d, l, (isGarsideNormalForm_iff_artinGroup σ d l).mpr h⟩

/-- Unconditional uniqueness of the Garside factor sequence `l` on `BraidGroup n`. -/
theorem IsGarsideNormalForm.factors_unique {σ : BraidGroup n} {d₁ d₂ : ℤ}
    {l₁ l₂ : List (Equiv.Perm (Fin n))} (h₁ : IsGarsideNormalForm σ d₁ l₁)
    (h₂ : IsGarsideNormalForm σ d₂ l₂) : l₁ = l₂ :=
  ((isGarsideNormalForm_iff_artinGroup σ d₁ l₁).mp h₁).factors_unique
    ((isGarsideNormalForm_iff_artinGroup σ d₂ l₂).mp h₂)

/-- For `2 ≤ n`, every braid `σ : BraidGroup n` admits a unique Garside normal form `(d, l)`. -/
theorem existsUnique_isGarsideNormalForm (hn : 2 ≤ n) (σ : BraidGroup n) :
    ∃! p : ℤ × List (Equiv.Perm (Fin n)), IsGarsideNormalForm σ p.1 p.2 :=
  let ⟨p, hp, huniq⟩ := ArtinGroup.existsUnique_isGarsideNormalForm (permCoxeterSystem n)
    (isLongest_permCoxeterSystem_revPerm n) (revPerm_ne_one_of_two_le hn) σ
  ⟨p, (isGarsideNormalForm_iff_artinGroup σ p.1 p.2).mpr hp,
    fun q hq ↦ huniq q ((isGarsideNormalForm_iff_artinGroup σ q.1 q.2).mp hq)⟩

/-- Normalized Garside normal form `(d, l)` of `σ : BraidGroup n`. -/
noncomputable def garsideNormalForm (σ : BraidGroup n) : ℤ × List (Equiv.Perm (Fin n)) :=
  ArtinGroup.garsideNormalForm (permCoxeterSystem n) (isLongest_permCoxeterSystem_revPerm n) σ

/-- Definitional expansion of `BraidGroup.garsideNormalForm`. -/
theorem garsideNormalForm_def (σ : BraidGroup n) : garsideNormalForm σ =
    ArtinGroup.garsideNormalForm (permCoxeterSystem n) (isLongest_permCoxeterSystem_revPerm n) σ :=
  (rfl)

/-- The Garside degree `d : ℤ` of `σ : BraidGroup n`. -/
noncomputable def garsideDeg (σ : BraidGroup n) : ℤ := (garsideNormalForm σ).1

/-- Definitional expansion of `BraidGroup.garsideDeg`. -/
theorem garsideDeg_def (σ : BraidGroup n) : garsideDeg σ = (garsideNormalForm σ).1 := (rfl)

/-- The Garside factor sequence `l : List (Equiv.Perm (Fin n))` of `σ : BraidGroup n`. -/
noncomputable def garsideFactors (σ : BraidGroup n) : List (Equiv.Perm (Fin n)) :=
  (garsideNormalForm σ).2

/-- Definitional expansion of `BraidGroup.garsideFactors`. -/
theorem garsideFactors_def (σ : BraidGroup n) : garsideFactors σ = (garsideNormalForm σ).2 := (rfl)

/-- The Garside length `(garsideFactors σ).length` of `σ : BraidGroup n`. -/
noncomputable def garsideLength (σ : BraidGroup n) : ℕ := (garsideFactors σ).length

/-- Definitional expansion of `BraidGroup.garsideLength`. -/
theorem garsideLength_def (σ : BraidGroup n) : garsideLength σ = (garsideFactors σ).length := (rfl)

/-- `(garsideDeg σ, garsideFactors σ)` is a Garside normal form of `σ`. -/
theorem isGarsideNormalForm_garsideNormalForm (σ : BraidGroup n) :
    IsGarsideNormalForm σ (garsideDeg σ) (garsideFactors σ) :=
  (isGarsideNormalForm_iff_artinGroup σ _ _).mpr
    (ArtinGroup.isGarsideNormalForm_garsideNormalForm _ _ σ)

/-- For `2 ≤ n`, any Garside normal form `(d, l)` of `σ` equals `garsideNormalForm σ`. -/
theorem IsGarsideNormalForm.eq_garsideNormalForm (hn : 2 ≤ n) {σ : BraidGroup n} {d : ℤ}
    {l : List (Equiv.Perm (Fin n))} (h : IsGarsideNormalForm σ d l) :
    (d, l) = garsideNormalForm σ :=
  ((isGarsideNormalForm_iff_artinGroup σ d l).mp h).eq_garsideNormalForm
    (revPerm_ne_one_of_two_le hn)

/-- The normalized Garside normal form of `1 : BraidGroup n` is `(0, [])`. -/
@[simp, grind =] theorem garsideNormalForm_one (n : ℕ) :
    garsideNormalForm (1 : BraidGroup n) = (0, []) := ArtinGroup.garsideNormalForm_one _ _

/-- The Garside degree of `1 : BraidGroup n` is `0`. -/
@[simp, grind =] theorem garsideDeg_one (n : ℕ) : garsideDeg (1 : BraidGroup n) = 0 := by
  rw [garsideDeg_def, garsideNormalForm_one]

/-- The Garside factor sequence of `1 : BraidGroup n` is empty. -/
@[simp, grind =] theorem garsideFactors_one (n : ℕ) : garsideFactors (1 : BraidGroup n) = [] := by
  rw [garsideFactors_def, garsideNormalForm_one]

/-- The Garside length of `1 : BraidGroup n` is `0`. -/
@[simp, grind =] theorem garsideLength_one (n : ℕ) : garsideLength (1 : BraidGroup n) = 0 := by
  rw [garsideLength_def, garsideFactors_one, length_nil]

/-- `garsideLength σ = 0` iff `σ` is an integer power of `halfTwist n`. -/
theorem garsideLength_eq_zero_iff (σ : BraidGroup n) :
    garsideLength σ = 0 ↔ ∃ d : ℤ, σ = halfTwist n ^ d := by
  rw [← positiveLift_revPerm]; exact ArtinGroup.garsideLength_eq_zero_iff _ _ σ

/-- Left multiplication by `halfTwist n ^ k` leaves `garsideFactors` invariant. -/
@[simp, grind =] theorem garsideFactors_halfTwist_zpow_mul (k : ℤ) (σ : BraidGroup n) :
    garsideFactors (halfTwist n ^ k * σ) = garsideFactors σ := by
  rw [← positiveLift_revPerm]; exact ArtinGroup.garsideFactors_simpleLift_zpow_mul _ _ k σ

/-- Left multiplication by `halfTwist n ^ k` leaves `garsideLength` invariant. -/
@[simp, grind =] theorem garsideLength_halfTwist_zpow_mul (k : ℤ) (σ : BraidGroup n) :
    garsideLength (halfTwist n ^ k * σ) = garsideLength σ := by
  rw [garsideLength_def, garsideFactors_halfTwist_zpow_mul, ← garsideLength_def]

/-- For `2 ≤ n`, left multiplication by `halfTwist n ^ k` shifts `garsideDeg` by `k`. -/
theorem garsideDeg_halfTwist_zpow_mul (hn : 2 ≤ n) (k : ℤ) (σ : BraidGroup n) :
    garsideDeg (halfTwist n ^ k * σ) = k + garsideDeg σ := by
  rw [← positiveLift_revPerm]
  exact ArtinGroup.garsideDeg_simpleLift_zpow_mul _ _ (revPerm_ne_one_of_two_le hn) k σ

/-- Right multiplication by `halfTwist n ^ k` leaves `garsideLength` invariant. -/
@[simp, grind =] theorem garsideLength_mul_halfTwist_zpow (σ : BraidGroup n) (k : ℤ) :
    garsideLength (σ * halfTwist n ^ k) = garsideLength σ := by
  rw [← positiveLift_revPerm]; exact ArtinGroup.garsideLength_mul_simpleLift_zpow _ _ σ k

/-- The `k`-th Garside prefix of `σ : BraidGroup n`. -/
noncomputable def garsidePrefix (σ : BraidGroup n) (k : ℕ) : BraidGroup n :=
  halfTwist n ^ garsideDeg σ * (((garsideFactors σ).take k).map positiveLift).prod

/-- Definitional expansion of `BraidGroup.garsidePrefix`. -/
theorem garsidePrefix_def (σ : BraidGroup n) (k : ℕ) : garsidePrefix σ k =
    halfTwist n ^ garsideDeg σ * (((garsideFactors σ).take k).map positiveLift).prod := (rfl)

/-- The `0`-th Garside prefix of `σ` is `halfTwist n ^ garsideDeg σ`. -/
@[simp, grind =] theorem garsidePrefix_zero (σ : BraidGroup n) :
    garsidePrefix σ 0 = halfTwist n ^ garsideDeg σ := by simp [garsidePrefix_def]

/-- The full Garside prefix of `σ` at `garsideLength σ` recovers `σ`. -/
@[simp, grind =] theorem garsidePrefix_garsideLength (σ : BraidGroup n) :
    garsidePrefix σ (garsideLength σ) = σ := by
  rw [garsidePrefix_def, garsideLength_def, take_length]
  exact (isGarsideNormalForm_garsideNormalForm σ).1.symm

/-- The Garside factors of `garsidePrefix σ k` are `(garsideFactors σ).take k`. -/
@[simp, grind =] theorem garsideFactors_garsidePrefix (σ : BraidGroup n) (k : ℕ) :
    garsideFactors (garsidePrefix σ k) = (garsideFactors σ).take k := by
  have heq : garsidePrefix σ k = ArtinGroup.garsidePrefix (permCoxeterSystem n)
      (isLongest_permCoxeterSystem_revPerm n) σ k := by
    rw [garsidePrefix_def, ArtinGroup.garsidePrefix_def, ← positiveLift_revPerm]; rfl
  rw [heq]; exact ArtinGroup.garsideFactors_garsidePrefix _ _ σ k

/-- For `k ≤ garsideLength σ`, `garsidePrefix σ k` has Garside length `k`. -/
theorem garsideLength_garsidePrefix (σ : BraidGroup n) {k : ℕ} (hk : k ≤ garsideLength σ) :
    garsideLength (garsidePrefix σ k) = k := by
  rw [garsideLength_def, garsideFactors_garsidePrefix, length_take, ← garsideLength_def,
    Nat.min_eq_left hk]

/-- Admissible Garside suffix predicate on `BraidGroup n`. -/
def IsGarsideSuffix (σ : BraidGroup n) (u : Equiv.Perm (Fin n)) : Prop :=
  u ≠ 1 ∧ ((garsideFactors σ = [] ∧ u ≠ Fin.revPerm) ∨ ∃ hl : garsideFactors σ ≠ [],
    ∀ i : Fin (n - 1), (permCoxeterSystem n).IsLeftDescent u i →
      (permCoxeterSystem n).IsRightDescent ((garsideFactors σ).getLast hl) i)

/-- Explicit expansion of `BraidGroup.IsGarsideSuffix`. -/
@[simp, grind =] theorem isGarsideSuffix_iff (σ : BraidGroup n) (u : Equiv.Perm (Fin n)) :
    IsGarsideSuffix σ u ↔ u ≠ 1 ∧ ((garsideFactors σ = [] ∧ u ≠ Fin.revPerm) ∨
      ∃ hl : garsideFactors σ ≠ [], ∀ i : Fin (n - 1), (permCoxeterSystem n).IsLeftDescent u i →
        (permCoxeterSystem n).IsRightDescent ((garsideFactors σ).getLast hl) i) := Iff.rfl

/-- Appending an admissible Garside suffix `u` appends `u` to `garsideFactors`. -/
theorem IsGarsideSuffix.garsideFactors_mul_positiveLift {σ : BraidGroup n} {u : Equiv.Perm (Fin n)}
    (h : IsGarsideSuffix σ u) : garsideFactors (σ * positiveLift u) = garsideFactors σ ++ [u] :=
  ((ArtinGroup.isGarsideSuffix_iff (permCoxeterSystem n)
    (isLongest_permCoxeterSystem_revPerm n) σ u).mpr h).garsideFactors_mul_simpleLift

/-- Appending an admissible Garside suffix `u` increases `garsideLength` by `1`. -/
theorem IsGarsideSuffix.garsideLength_mul_positiveLift {σ : BraidGroup n} {u : Equiv.Perm (Fin n)}
    (h : IsGarsideSuffix σ u) : garsideLength (σ * positiveLift u) = garsideLength σ + 1 := by
  rw [garsideLength_def, h.garsideFactors_mul_positiveLift, length_append, length_singleton,
    ← garsideLength_def]

private lemma transposition_zero_three_eq : transposition (n := 3) 0 = Equiv.swap 0 1 :=
  transposition_eq_swap_castSucc_succ (m := 2) 0

private lemma transposition_one_three_eq : transposition (n := 3) 1 = Equiv.swap 1 2 :=
  transposition_eq_swap_castSucc_succ (m := 2) 1

private lemma transposition_zero_three_bounds :
    transposition (n := 3) 0 ≠ 1 ∧ transposition (n := 3) 0 ≠ Fin.revPerm := by
  rw [transposition_zero_three_eq]; decide

/-- Positive witness in `BraidGroup 3`: `sigma 0` has normal form `(0, [transposition 0])`. -/
theorem garsideNormalForm_sigma_zero_three :
    garsideNormalForm (sigma (0 : Fin 2) : BraidGroup 3) = (0, [transposition 0]) := by
  refine (IsGarsideNormalForm.eq_garsideNormalForm (by decide) ?_).symm
  rw [isGarsideNormalForm_iff_forall]; refine ⟨by simp, fun w hw ↦ ?_, isChain_singleton _⟩
  rcases mem_singleton.mp hw with rfl; exact transposition_zero_three_bounds

/-- Negative-degree witness in `BraidGroup 3`: `(sigma 0)⁻¹` has normal form
`(-1, [transposition 0 * transposition 1])`. -/
theorem garsideNormalForm_sigma_zero_inv_three :
    garsideNormalForm ((sigma (0 : Fin 2) : BraidGroup 3)⁻¹) =
      (-1, [transposition 0 * transposition 1]) := by
  refine (IsGarsideNormalForm.eq_garsideNormalForm (by decide) ?_).symm
  have hu_eq : Fin.revPerm * (transposition (n := 3) 0)⁻¹ = transposition 0 * transposition 1 := by
    rw [inv_eq_of_mul_eq_one_right (transposition_mul_self (n := 3) 0),
      transposition_zero_three_eq, transposition_one_three_eq]; decide
  have hmul : positiveLift (transposition (n := 3) 0 * transposition 1) * sigma 0 = halfTwist 3 :=
    by simpa only [map_mul, ← ArtinGroup.simpleLift_def, ← positiveLift_def, hu_eq,
      positiveLift_transposition, positiveLift_revPerm] using congrArg (ArtinMonoid.toArtinGroup _)
        (ArtinMonoid.simpleLift_inv_mul_mul_of_isLongest
          (isLongest_permCoxeterSystem_revPerm 3) (transposition 0))
  have hinv : (sigma (0 : Fin 2) : BraidGroup 3)⁻¹ =
      (halfTwist 3)⁻¹ * positiveLift (transposition 0 * transposition 1) :=
    mul_right_cancel (b := sigma (0 : Fin 2))
      (by rw [inv_mul_cancel, mul_assoc, hmul, inv_mul_cancel])
  rw [isGarsideNormalForm_iff_forall]
  refine ⟨by simpa only [zpow_neg_one, map_singleton, prod_singleton] using hinv,
    fun w hw ↦ ?_, isChain_singleton _⟩
  rcases mem_singleton.mp hw with rfl
  rw [transposition_zero_three_eq, transposition_one_three_eq]; decide

/-- Length-two witness in `BraidGroup 3`: `sigma 0 ^ 2` has normal form
`(0, [transposition 0, transposition 0])`. -/
theorem garsideNormalForm_sigma_zero_sq_three :
    garsideNormalForm (sigma (0 : Fin 2) ^ 2 : BraidGroup 3) =
      (0, [transposition 0, transposition 0]) := by
  refine (IsGarsideNormalForm.eq_garsideNormalForm (by decide) ?_).symm
  rw [isGarsideNormalForm_iff_forall]
  refine ⟨by simp [sq], fun w hw ↦ ?_, isChain_pair.mpr fun i hi ↦ ?_⟩
  · simp only [mem_cons, not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact transposition_zero_three_bounds
  · rwa [isLeftDescent_permCoxeterSystem_iff,
      inv_eq_of_mul_eq_one_right (transposition_mul_self (n := 3) 0),
      ← isRightDescent_permCoxeterSystem_iff] at hi

/-- Negative witness in `BraidGroup 3`: `(0, [transposition 0, transposition 1])` violates the
local Coxeter-descent condition at crossing `1`. -/
theorem not_isGarsideNormalForm_sigma_zero_mul_one_pair_three :
    ¬ IsGarsideNormalForm (sigma (0 : Fin 2) * sigma 1 : BraidGroup 3) 0
        [transposition 0, transposition 1] := by
  rw [isGarsideNormalForm_iff]; rintro ⟨_, _, _, hc⟩
  have h1 : strand (n := 3) 1 = 1 := Fin.ext (by simp)
  have h2 : strandSucc (n := 3) 1 = 2 := Fin.ext (by simp)
  have hL : (permCoxeterSystem 3).IsLeftDescent (transposition 1) 1 := by
    rw [isLeftDescent_permCoxeterSystem_iff,
      inv_eq_of_mul_eq_one_right (transposition_mul_self (n := 3) 1), h1, h2,
      transposition_one_three_eq]; decide
  have hR := isRightDescent_permCoxeterSystem_iff.mp (isChain_pair.mp hc 1 hL)
  rw [h1, h2, transposition_zero_three_eq] at hR; revert hR; decide

/-- Negative witness in `BraidGroup 3`: `(0, [Fin.revPerm])` violates leading `Δ_3`-absorption. -/
theorem not_isGarsideNormalForm_halfTwist_revPerm_three :
    ¬ IsGarsideNormalForm (halfTwist 3) 0 [Fin.revPerm] := by
  rw [isGarsideNormalForm_iff]; rintro ⟨_, hhead, _, _⟩; exact hhead rfl

end TauCeti.BraidGroup
