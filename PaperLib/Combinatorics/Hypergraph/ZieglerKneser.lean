/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.StableKneser

import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic

/-!
# Ziegler's Stable Kneser Hypergraph Conjecture, Lovász–Schrijver Bridges, and Boundary Regimes

This module states Ziegler's (2002) `r`-stable Kneser hypergraph conjecture on the canonical
hypergraph carriers `Hypergraph.completeUniform`, `Hypergraph.sStableSub`,
`Hypergraph.almostSStableSub`, `Hypergraph.kneserHypergraph`, `Hypergraph.chromaticNumber`, and
`Hypergraph.chromaticNum`, and establishes unconditional upper bounds, `r = 2` Lovász–Schrijver
hypergraph evaluations, `k = 1` and `n = r * k` evaluations, and boundary-sharpness disproofs
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Hypergraph.ZieglerStableKneserConjectureAt`: Ziegler's `r`-stable Kneser hypergraph conjecture
  at fixed parameters `(n, r, k)`.
* `Hypergraph.ZieglerStableKneserConjecture`: universal quantification of Ziegler's conjecture over
  all `2 ≤ r`, `1 ≤ k`, and `r * k ≤ n`.

## Main results

* `Set.isAlmostSStable_pair_iff`, `Set.isSStable_pair_iff`: characterizations of almost
  `s`-stability and `s`-stability for two-element subsets `{a, b}` of `Fin n`.
* `Hypergraph.chromaticNumber_kneserHypergraph_almostSStableSub_completeUniform_le`,
  `Hypergraph.chromaticNumber_kneserHypergraph_sStableSub_completeUniform_le`: unconditional
  Alon–Frankl–Lovász chromatic upper bounds.
* `Hypergraph.lovasz_chromaticNumber_completeUniform`,
  `Hypergraph.schrijver_chromaticNumber_sStableSub_completeUniform`,
  `Hypergraph.chromaticNumber_almostSStableSub_completeUniform_two`: `r = 2` hypergraph forms of
  Lovász's Kneser theorem, Schrijver's theorem, and Meunier's almost-`2`-stable evaluation.
* `Hypergraph.zieglerStableKneserConjectureAt_iff_natSub`,
  `Hypergraph.zieglerStableKneserConjectureAt_iff_chromaticNum`,
  `Hypergraph.zieglerStableKneserConjectureAt_iff_le`,
  `Hypergraph.ZieglerStableKneserConjecture.chromaticNum_eq`: reformulations and conditional
  `ℕ`-valued chromatic evaluation.
* `Hypergraph.mem_sStableSub_completeUniform_mul_iff`,
  `Hypergraph.chromaticNumber_sStableSub_completeUniform_one`,
  `Hypergraph.chromaticNumber_sStableSub_completeUniform_mul`,
  `Hypergraph.chromaticNumber_sStableSub_completeUniform_zero`,
  `Hypergraph.not_zieglerStableKneserConjectureAt_zero`,
  `Hypergraph.not_zieglerStableKneserConjectureAt_of_lt_mul`: unconditional `k = 1` and
  `n = r * k` evaluations together with boundary sharpness at `k = 0` and `r * (k - 1) < n < r * k`.

## References

* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math.
  **147** (2002), 671–691, `doi:10.1007/s002220100188`.
* N. Alon, P. Frankl, and L. Lovász, *The chromatic number of Kneser hypergraphs*, Trans. Amer.
  Math. Soc. **298** (1986), 359–370, `doi:10.1090/s0002-9947-1986-0857448-8`.
* F. Meunier, *The chromatic number of almost stable Kneser hypergraphs*, J. Combin. Theory Ser. A
  **118** (2011), 1820–1828, `doi:10.1016/j.jcta.2011.02.010`.
* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A
  **25** (1978), 319–324, `doi:10.1016/0097-3165(78)90022-5`.
* A. Schrijver, *Vertex-critical subgraphs of Kneser graphs*, Nieuw Arch. Wisk. (3) **26** (1978),
  454–461.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Springer, 2008, `doi:10.1007/978-3-540-76649-0`.
* Hamid Reza Daneshpajouh, *A counterexample to a conjecture on the chromatic number of r-stable
  Kneser hypergraphs*, arXiv:2203.03019 (2022) (source licensed under CC BY 4.0).

## Tags

Kneser hypergraph, stable Kneser hypergraph, Ziegler conjecture, Schrijver graph, chromatic number
-/

public section

open scoped Finset Hypergraph

/-! ### 1. Pair Stability Characterizations on `Fin n` -/

namespace Set

/-- For distinct `a ≠ b` in `Fin n`, the `2`-element subset `{a, b}` is almost `s`-stable if and
only if `(s : ℤ) ≤ |(a.val : ℤ) - (b.val : ℤ)|`. -/
theorem isAlmostSStable_pair_iff {n s : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ({a, b} : Set (Fin n)).IsAlmostSStable s ↔ (s : ℤ) ≤ |(a.val : ℤ) - (b.val : ℤ)| := by
  refine ⟨fun h ↦ h a (mem_insert a {b}) b (mem_insert_of_mem a (mem_singleton b)) hab,
    fun h x hx y hy hxy ↦ ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [(hxy rfl).elim, h, by rwa [abs_sub_comm], (hxy rfl).elim]

/-- For distinct `a ≠ b` in `Fin n`, the `2`-element subset `{a, b}` is `s`-stable if and only if
`(s : ℤ) ≤ |(a.val : ℤ) - (b.val : ℤ)|` and `|(a.val : ℤ) - (b.val : ℤ)| ≤ (n : ℤ) - (s : ℤ)`. -/
theorem isSStable_pair_iff {n s : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ({a, b} : Set (Fin n)).IsSStable s ↔
      (s : ℤ) ≤ |(a.val : ℤ) - (b.val : ℤ)| ∧
        |(a.val : ℤ) - (b.val : ℤ)| ≤ (n : ℤ) - (s : ℤ) := by
  refine ⟨fun h ↦ h a (mem_insert a {b}) b (mem_insert_of_mem a (mem_singleton b)) hab,
    fun h x hx y hy hxy ↦ ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [(hxy rfl).elim, h, by rwa [abs_sub_comm], (hxy rfl).elim]

end Set

/-! ### 2. Upper Bounds and `r = 2` Lovász–Schrijver Hypergraph Evaluations -/

namespace Hypergraph

section LovaszSchrijverAndUpperBounds

private lemma ceil_div_sub_one_le_iff_mul {d r m : ℕ} (hr : 2 ≤ r) :
    ⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ ≤ m ↔ d ≤ m * (r - 1) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := by exact_mod_cast (show 0 < (r : ℤ) - 1 by omega)
  rw [Nat.ceil_le, div_le_iff₀ hr_pos]
  have hcast : ((m * (r - 1) : ℕ) : ℚ) = (m : ℚ) * ((r : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hcast, Nat.cast_le]

/-- **Unconditional upper bound for almost-`s`-stable complete uniform Kneser hypergraphs.** For
`2 ≤ r`, `1 ≤ k`, and `r * (k - 1) + 1 ≤ n`, the `r`-uniform Kneser chromatic number of
`(completeUniform (Fin n) k).almostSStableSub s` is at most
`⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊`. -/
theorem chromaticNumber_kneserHypergraph_almostSStableSub_completeUniform_le {n r s k : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) + 1 ≤ n) :
    (((completeUniform (Fin n) k).almostSStableSub s).kneserHypergraph r).chromaticNumber ≤
      (⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
  calc
    (((completeUniform (Fin n) k).almostSStableSub s).kneserHypergraph r).chromaticNumber
      ≤ ((completeUniform (Fin n) k).kneserHypergraph r).chromaticNumber :=
        chromaticNumber_kneserHypergraph_mono
          (isSubhypergraph_almostSStableSub (completeUniform (Fin n) k) s).2
    _ = (⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
        simpa [Fintype.card_fin] using
          chromaticNumber_kneserHypergraph_completeUniform (V := Fin n) hr hk
            (by simpa [Fintype.card_fin] using hn)

/-- **Unconditional upper bound for `s`-stable complete uniform Kneser hypergraphs.** For `2 ≤ r`,
`1 ≤ k`, and `r * (k - 1) + 1 ≤ n`, the `r`-uniform Kneser chromatic number of
`(completeUniform (Fin n) k).sStableSub s` is at most
`⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊`. -/
theorem chromaticNumber_kneserHypergraph_sStableSub_completeUniform_le {n r s k : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) + 1 ≤ n) :
    (((completeUniform (Fin n) k).sStableSub s).kneserHypergraph r).chromaticNumber ≤
      (⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) :=
  (chromaticNumber_kneserHypergraph_mono
    (sStableSub_isSubhypergraph_almostSStableSub (completeUniform (Fin n) k) s).2).trans
    (chromaticNumber_kneserHypergraph_almostSStableSub_completeUniform_le hr hk hn)

/-- **Lovász's Kneser theorem in hypergraph form (1978).** For `1 ≤ k` and `2 * k ≤ n`,
`((completeUniform (Fin n) k).kneserHypergraph 2).chromaticNumber = (n - 2 * (k - 1) : ℕ)`. -/
theorem lovasz_chromaticNumber_completeUniform {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ((completeUniform (Fin n) k).kneserHypergraph 2).chromaticNumber =
      ((n - 2 * (k - 1) : ℕ) : ℕ∞) := by
  have hn' : 2 * (k - 1) + 1 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; omega
  rw [chromaticNumber_kneserHypergraph_completeUniform (by decide : 2 ≤ 2) hk hn',
    Fintype.card_fin]
  congr 1
  have hq : ((n - 2 * (k - 1) : ℕ) : ℚ) / (((2 : ℕ) : ℚ) - 1) =
      ((n - 2 * (k - 1) : ℕ) : ℚ) := by push_cast; ring
  rw [hq, Nat.ceil_natCast]

private noncomputable def cyclicallyStableVertexEquiv (n k : ℕ) :
    Finset.cyclicallyStableFinsets n k ≃
      V(((completeUniform (Fin n) k).sStableSub 2).kneserHypergraph 2) where
  toFun A := ⟨(A.val : Set (Fin n)), mem_sStableSub_edgeSet_iff.mpr
    ⟨⟨A.val.finite_toSet, by
        rw [Set.ncard_coe_finset]
        exact (Finset.mem_cyclicallyStableFinsets.mp A.property).1⟩,
      Finset.coe_isSStable.mpr
        ((Finset.isSStable_two_iff_isCyclicallyStable A.val).mpr
          (Finset.mem_cyclicallyStableFinsets.mp A.property).2)⟩⟩
  invFun e :=
    let he := mem_sStableSub_edgeSet_iff.mp e.property
    ⟨he.1.1.toFinset, Finset.mem_cyclicallyStableFinsets.mpr
      ⟨by rw [← Set.ncard_eq_toFinset_card e.val he.1.1, he.1.2],
        (Finset.isSStable_two_iff_isCyclicallyStable _).mp
          (Finset.coe_isSStable.mp (by simpa using he.2))⟩⟩
  left_inv A := Subtype.ext (Finset.coe_injective (by simp))
  right_inv e := Subtype.ext (by simp)

private lemma colorable_sStableSub_two_iff_schrijverGraph (n k m : ℕ) :
    (((completeUniform (Fin n) k).sStableSub 2).kneserHypergraph 2).Colorable m ↔
      (SimpleGraph.schrijverGraph n k).Colorable m := by
  let eqv := cyclicallyStableVertexEquiv n k
  constructor
  · -- Step 1: Restrict a proper `m`-coloring along `eqv : cyclicallyStableFinsets n k ≃ V(...)`.
    rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun A ↦ c (eqv A)) fun {A B} hadj ↦ ?_⟩
    obtain ⟨hneAB, hdisjAB⟩ := (SimpleGraph.schrijverGraph_adj n k A B).mp hadj
    have hne_set : ((eqv A : Set (Fin n)) ≠ (eqv B : Set (Fin n))) :=
      fun hEq ↦ hneAB (eqv.injective (Subtype.ext hEq))
    have hdisj_set : Disjoint (eqv A : Set (Fin n)) (eqv B : Set (Fin n)) :=
      Finset.disjoint_coe.mpr hdisjAB
    let F : Set (Set (Fin n)) := {(eqv A : Set (Fin n)), (eqv B : Set (Fin n))}
    have hFE : F ∈ E(((completeUniform (Fin n) k).sStableSub 2).kneserHypergraph 2) := by
      refine mem_kneserHypergraph_edgeSet_iff.mpr ⟨?_, Set.toFinite F, Set.ncard_pair hne_set, ?_⟩
      · rintro _ (rfl | rfl)
        exacts [(eqv A).property, (eqv B).property]
      · rintro _ (rfl | rfl) _ (rfl | rfl) hne
        exacts [(hne rfl).elim, hdisj_set, hdisj_set.symm, (hne rfl).elim]
    obtain ⟨u, huF, v, hvF, hne_col⟩ := hc F hFE
    intro hEq_col
    rcases huF with huA | huB <;> rcases hvF with hvA | hvB
    · exact hne_col (congrArg c (Subtype.ext (huA.trans hvA.symm)))
    · have hu' : u = eqv A := Subtype.ext huA
      have hv' : v = eqv B := Subtype.ext (Set.mem_singleton_iff.mp hvB)
      exact hne_col (hu' ▸ hv' ▸ hEq_col)
    · have hu' : u = eqv B := Subtype.ext (Set.mem_singleton_iff.mp huB)
      have hv' : v = eqv A := Subtype.ext hvA
      exact hne_col (hu' ▸ hv' ▸ hEq_col.symm)
    · exact hne_col (congrArg c (Subtype.ext
        ((Set.mem_singleton_iff.mp huB).trans (Set.mem_singleton_iff.mp hvB).symm)))
  · -- Step 2: Lift a Schrijver `m`-coloring along `eqv.symm`.
    rintro ⟨col⟩
    refine ⟨fun u ↦ col (eqv.symm u), fun F hF ↦ ?_⟩
    obtain ⟨hFsub, _, hFcard, hFdisj⟩ := mem_kneserHypergraph_edgeSet_iff.mp hF
    obtain ⟨e₁, e₂, hne12, rfl⟩ := Set.ncard_eq_two.mp hFcard
    let u₁ : V(((completeUniform (Fin n) k).sStableSub 2).kneserHypergraph 2) :=
      ⟨e₁, hFsub (Set.mem_insert e₁ {e₂})⟩
    let u₂ : V(((completeUniform (Fin n) k).sStableSub 2).kneserHypergraph 2) :=
      ⟨e₂, hFsub (Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂))⟩
    have hdisj12 : Disjoint e₁ e₂ :=
      hFdisj (Set.mem_insert e₁ {e₂}) (Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂)) hne12
    have hadj : (SimpleGraph.schrijverGraph n k).Adj (eqv.symm u₁) (eqv.symm u₂) := by
      refine (SimpleGraph.schrijverGraph_adj n k _ _).mpr ⟨?_, ?_⟩
      · exact fun hEq ↦ hne12 (congrArg Subtype.val (eqv.symm.injective hEq))
      · refine Finset.disjoint_coe.mp ?_
        have h1 : (((eqv.symm u₁).val : Finset (Fin n)) : Set (Fin n)) = e₁ :=
          congrArg Subtype.val (eqv.apply_symm_apply u₁)
        have h2 : (((eqv.symm u₂).val : Finset (Fin n)) : Set (Fin n)) = e₂ :=
          congrArg Subtype.val (eqv.apply_symm_apply u₂)
        rw [h1, h2]
        exact hdisj12
    exact ⟨u₁, Set.mem_insert e₁ {e₂}, u₂,
      Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂), col.valid hadj⟩

/-- **Schrijver's theorem in hypergraph form (1978).** For `1 ≤ k` and `2 * k ≤ n`,
`(((completeUniform (Fin n) k).sStableSub 2).kneserHypergraph 2).chromaticNumber =
  (n - 2 * (k - 1) : ℕ)`. -/
theorem schrijver_chromaticNumber_sStableSub_completeUniform {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n) :
    (((completeUniform (Fin n) k).sStableSub 2).kneserHypergraph 2).chromaticNumber =
      ((n - 2 * (k - 1) : ℕ) : ℕ∞) := by
  have hchr :
      (((completeUniform (Fin n) k).sStableSub 2).kneserHypergraph 2).chromaticNumber =
        (SimpleGraph.schrijverGraph n k).chromaticNumber := by
    simp_rw [chromaticNumber_def, SimpleGraph.chromaticNumber_eq_biInf, Set.mem_ofPred_eq,
      colorable_sStableSub_two_iff_schrijverGraph]
  rw [hchr, SimpleGraph.chromaticNumber_schrijverGraph hk hn]
  congr 1
  omega

/-- **Almost-`2`-stable Kneser chromatic evaluation.** For `1 ≤ k` and `2 * k ≤ n`,
`(((completeUniform (Fin n) k).almostSStableSub 2).kneserHypergraph 2).chromaticNumber =
  (n - 2 * (k - 1) : ℕ)`. -/
theorem chromaticNumber_almostSStableSub_completeUniform_two {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n) :
    (((completeUniform (Fin n) k).almostSStableSub 2).kneserHypergraph 2).chromaticNumber =
      ((n - 2 * (k - 1) : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · exact (chromaticNumber_kneserHypergraph_mono
      (isSubhypergraph_almostSStableSub (completeUniform (Fin n) k) 2).2).trans_eq
      (lovasz_chromaticNumber_completeUniform hk hn)
  · exact (schrijver_chromaticNumber_sStableSub_completeUniform hk hn).symm.trans_le
      (chromaticNumber_kneserHypergraph_mono
        (sStableSub_isSubhypergraph_almostSStableSub (completeUniform (Fin n) k) 2).2)

end LovaszSchrijverAndUpperBounds

/-! ### 3. Ziegler's `r`-Stable Kneser Hypergraph Conjecture (2002) -/

section ZieglerConjecture

/-- **Ziegler's `r`-stable Kneser hypergraph conjecture at `(n, r, k)` (2002).** Asserts that the
extended chromatic number of `((completeUniform (Fin n) k).sStableSub r).kneserHypergraph r` equals
`⌈((n : ℚ) - (r : ℚ) * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊`.

**Reference:** Günter M. Ziegler, *"Generalized Kneser coloring theorems with combinatorial
proofs"*, Inventiones Mathematicae **147**(3), 671–691 (2002). -/
@[expose] def ZieglerStableKneserConjectureAt (n r k : ℕ) : Prop :=
  (((completeUniform (Fin n) k).sStableSub r).kneserHypergraph r).chromaticNumber =
    (⌈((n : ℚ) - (r : ℚ) * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊ : ℕ∞)

theorem zieglerStableKneserConjectureAt_def (n r k : ℕ) :
    ZieglerStableKneserConjectureAt n r k =
      ((((completeUniform (Fin n) k).sStableSub r).kneserHypergraph r).chromaticNumber =
        (⌈((n : ℚ) - (r : ℚ) * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊ : ℕ∞)) := rfl

@[grind =] theorem zieglerStableKneserConjectureAt_iff {n r k : ℕ} :
    ZieglerStableKneserConjectureAt n r k ↔
      (((completeUniform (Fin n) k).sStableSub r).kneserHypergraph r).chromaticNumber =
        (⌈((n : ℚ) - (r : ℚ) * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := Iff.rfl

/-- When `1 ≤ k` and `r * (k - 1) ≤ n`, the rational numerator `(n : ℚ) - (r : ℚ) * ((k : ℚ) - 1)`
in `ZieglerStableKneserConjectureAt` coincides with `((n - r * (k - 1) : ℕ) : ℚ)`. -/
theorem zieglerStableKneserConjectureAt_iff_natSub {n r k : ℕ} (hk : 1 ≤ k)
    (hn : r * (k - 1) ≤ n) :
    ZieglerStableKneserConjectureAt n r k ↔
      (((completeUniform (Fin n) k).sStableSub r).kneserHypergraph r).chromaticNumber =
        (⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
  rw [zieglerStableKneserConjectureAt_iff]
  have hq : ((n : ℚ) - (r : ℚ) * ((k : ℚ) - 1)) = ((n - r * (k - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_sub hn, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
  rw [hq]

/-- Equivalent `ℕ`-valued `chromaticNum` characterization of `ZieglerStableKneserConjectureAt`
when `2 ≤ r`. -/
theorem zieglerStableKneserConjectureAt_iff_chromaticNum {n r k : ℕ} (hr : 2 ≤ r) :
    ZieglerStableKneserConjectureAt n r k ↔
      (((completeUniform (Fin n) k).sStableSub r).kneserHypergraph r).chromaticNum =
        ⌈((n : ℚ) - (r : ℚ) * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊ := by
  rw [zieglerStableKneserConjectureAt_iff,
    ← cast_chromaticNum_kneserHypergraph hr (Set.toFinite _), Nat.cast_inj]

/-- Because the upper bound holds unconditionally, `ZieglerStableKneserConjectureAt n r k` for
`2 ≤ r`, `1 ≤ k`, and `r * k ≤ n` is equivalent to the lower bound alone. -/
theorem zieglerStableKneserConjectureAt_iff_le {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : r * k ≤ n) :
    ZieglerStableKneserConjectureAt n r k ↔
      (⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        (((completeUniform (Fin n) k).sStableSub r).kneserHypergraph r).chromaticNumber := by
  have hsub : r * (k - 1) ≤ n := (Nat.mul_le_mul_left r (Nat.sub_le k 1)).trans hn
  have h1 : r * (k - 1) + 1 ≤ n := by
    have : r * (k - 1) + r = r * k := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hk]
    omega
  rw [zieglerStableKneserConjectureAt_iff_natSub hk hsub]
  exact ⟨fun h ↦ h.symm.le, fun hge ↦ le_antisymm
    (chromaticNumber_kneserHypergraph_sStableSub_completeUniform_le hr hk h1) hge⟩

/-- **Ziegler's `r`-stable Kneser hypergraph conjecture (2002).** Asserts that
`ZieglerStableKneserConjectureAt n r k` holds for all `n, r, k : ℕ` with `2 ≤ r`, `1 ≤ k`, and
`r * k ≤ n`.

**Reference:** Günter M. Ziegler, *"Generalized Kneser coloring theorems with combinatorial
proofs"*, Inventiones Mathematicae **147**(3), 671–691 (2002). -/
@[expose] def ZieglerStableKneserConjecture : Prop :=
  ∀ n r k : ℕ, 2 ≤ r → 1 ≤ k → r * k ≤ n → ZieglerStableKneserConjectureAt n r k

theorem zieglerStableKneserConjecture_def :
    ZieglerStableKneserConjecture =
      (∀ n r k : ℕ, 2 ≤ r → 1 ≤ k → r * k ≤ n → ZieglerStableKneserConjectureAt n r k) := rfl

@[grind =] theorem zieglerStableKneserConjecture_iff :
    ZieglerStableKneserConjecture ↔
      ∀ n r k : ℕ, 2 ≤ r → 1 ≤ k → r * k ≤ n → ZieglerStableKneserConjectureAt n r k := Iff.rfl

/-- Conditional `ℕ`-valued chromatic formula under `ZieglerStableKneserConjecture`. -/
theorem ZieglerStableKneserConjecture.chromaticNum_eq (h : ZieglerStableKneserConjecture)
    {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    (((completeUniform (Fin n) k).sStableSub r).kneserHypergraph r).chromaticNum =
      ⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  have hsub : r * (k - 1) ≤ n := (Nat.mul_le_mul_left r (Nat.sub_le k 1)).trans hn
  have hat := (zieglerStableKneserConjectureAt_iff_natSub hk hsub).mp (h n r k hr hk hn)
  rw [← cast_chromaticNum_kneserHypergraph hr (Set.toFinite _)] at hat
  exact Nat.cast_inj.mp hat

end ZieglerConjecture

/-! ### 4. Unconditional `k = 1` & `n = r * k` Evaluations and Boundary Sharpness -/

section SpecialCasesAndSharpness

/-- **Unconditional `k = 1` evaluation.** For `2 ≤ r` and `1 ≤ n`, every singleton in `Fin n` is
`r`-stable, and `(((completeUniform (Fin n) 1).sStableSub r).kneserHypergraph r).chromaticNumber`
equals `⌈(n : ℚ) / ((r : ℚ) - 1)⌉₊`. -/
theorem chromaticNumber_sStableSub_completeUniform_one {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (((completeUniform (Fin n) 1).sStableSub r).kneserHypergraph r).chromaticNumber =
      (⌈(n : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
  have hEq : (completeUniform (Fin n) 1).sStableSub r = completeUniform (Fin n) 1 := by
    ext x
    · simp
    · simp only [mem_sStableSub_edgeSet_iff, mem_completeUniform_edgeSet_iff, and_iff_left_iff_imp]
      exact fun ⟨_, hcard⟩ ↦ Set.isSStable_of_ncard_le_one hcard.le
  rw [hEq, chromaticNumber_kneserHypergraph_completeUniform hr le_rfl
    (by simpa [Fintype.card_fin] using hn), Fintype.card_fin]
  simp

private lemma orderEmb_add_mul_le {m n s : ℕ} (f : Fin m ↪o Fin n)
    (hstep : ∀ t : ℕ, (ht : t + 1 < m) → (f ⟨t, by omega⟩).val + s ≤ (f ⟨t + 1, ht⟩).val) :
    ∀ d a : ℕ, (had : a + d < m) → (f ⟨a, by omega⟩).val + s * d ≤ (f ⟨a + d, had⟩).val := by
  intro d
  induction d with
  | zero => intro a _; simp
  | succ d ih =>
    intro a had
    have h1 := ih a (by omega)
    have h2 := hstep (a + d) (by omega)
    have hfin : (⟨a + (d + 1), had⟩ : Fin m) = ⟨a + d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin, Nat.mul_add_one]; omega

private lemma ncard_modResidueClass {r k : ℕ} (hr : 1 ≤ r) (a : Fin r) :
    {x : Fin (r * k) | x.val % r = a.val}.ncard = k := by
  let φ : Fin k → Fin (r * k) := fun q ↦ ⟨a.val + r * q.val, by nlinarith [a.isLt, q.isLt]⟩
  have hφ_inj : Function.Injective φ := fun q₁ q₂ hEq ↦ by
    have hval : a.val + r * q₁.val = a.val + r * q₂.val := congrArg Fin.val hEq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel hval))
  have hrange : Set.range φ = {x : Fin (r * k) | x.val % r = a.val} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, fun hmod ↦ ⟨⟨x.val / r, Nat.div_lt_of_lt_mul x.isLt⟩, Fin.ext ?_⟩⟩
    · rintro ⟨q, rfl⟩
      change (a.val + r * q.val) % r = a.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
    · change a.val + r * (x.val / r) = x.val
      rw [← hmod, Nat.mod_add_div]
  rw [← hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_fin]

private lemma isSStable_modResidueClass {r k : ℕ} (a : Fin r) :
    ({x : Fin (r * k) | x.val % r = a.val} : Set (Fin (r * k))).IsSStable r := by
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  suffices aux : ∀ {u v : Fin (r * k)}, u.val < v.val → u.val % r = a.val → v.val % r = a.val →
      (r : ℤ) ≤ (v.val : ℤ) - (u.val : ℤ) ∧
        (v.val : ℤ) - (u.val : ℤ) ≤ ((r * k : ℕ) : ℤ) - (r : ℤ) by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
    · obtain ⟨hlo, hhi⟩ := aux hlt hx hy
      rw [abs_sub_comm, abs_of_nonneg (by omega)]
      exact ⟨hlo, hhi⟩
    · obtain ⟨hlo, hhi⟩ := aux hgt hy hx
      rw [abs_of_nonneg (by omega)]
      exact ⟨hlo, hhi⟩
  intro u v huv hu hv
  set qu := u.val / r
  set qv := v.val / r
  have h1 : a.val + r * qu = u.val := hu ▸ Nat.mod_add_div u.val r
  have h2 : a.val + r * qv = v.val := hv ▸ Nat.mod_add_div v.val r
  have hqv_lt : qv < k := Nat.div_lt_of_lt_mul v.isLt
  have hq_lt : qu < qv := by
    by_contra hge
    have := Nat.mul_le_mul_left r (by omega : qv ≤ qu)
    omega
  have hdiff : v.val - u.val = r * (qv - qu) := by
    have := Nat.mul_sub r qv qu
    omega
  have hd1 : r ≤ r * (qv - qu) := Nat.le_mul_of_pos_right r (by omega)
  have hd2 : r * (qv - qu) + r ≤ r * k := by
    rw [← Nat.mul_add_one]
    exact Nat.mul_le_mul_left r ((Nat.add_le_add_right (Nat.sub_le qv qu) 1).trans hqv_lt)
  omega

/-- **Classification of `r`-stable `k`-subsets of `Fin (r * k)`.** For `1 ≤ r` and `1 ≤ k`, the
hyperedges of `(completeUniform (Fin (r * k)) k).sStableSub r` are precisely the `r` modulo-`r`
residue classes `{x : Fin (r * k) | x.val % r = a.val}` (`a : Fin r`). -/
theorem mem_sStableSub_completeUniform_mul_iff {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {e : Set (Fin (r * k))} :
    e ∈ E((completeUniform (Fin (r * k)) k).sStableSub r) ↔
      ∃ a : Fin r, e = {x : Fin (r * k) | x.val % r = a.val} := by
  simp only [mem_sStableSub_edgeSet_iff, mem_completeUniform_edgeSet_iff]
  refine ⟨fun ⟨⟨hefin, hcard⟩, hstab⟩ ↦ ?_, fun ⟨a, hEq⟩ ↦
    hEq ▸ ⟨⟨Set.toFinite _, ncard_modResidueClass hr a⟩, isSStable_modResidueClass a⟩⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · -- Step 1: When `k = 1`, `e = {x₀}` reduces to the residue class `x₀.val` modulo `r`.
    obtain ⟨x₀, rfl⟩ := Set.ncard_eq_one.mp hcard
    have hx₀ : x₀.val < r := by simpa using x₀.isLt
    refine ⟨⟨x₀.val, hx₀⟩, ?_⟩
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff]
    rw [Nat.mod_eq_of_lt (by simpa using x.isLt)]
  · -- Step 2: For `2 ≤ k`, consecutive `r`-gaps and endpoint wraparound force step size `r`.
    set A := hefin.toFinset
    have hA_card : A.card = k := by rw [← Set.ncard_eq_toFinset_card e hefin, hcard]
    let f : Fin k ↪o Fin (r * k) := A.orderEmbOfFin hA_card
    have hf_mem : ∀ i : Fin k, f i ∈ e :=
      fun i ↦ hefin.mem_toFinset.mp (A.orderEmbOfFin_mem hA_card i)
    have hstep : ∀ t : ℕ, (ht : t + 1 < k) → (f ⟨t, by omega⟩).val + r ≤ (f ⟨t + 1, ht⟩).val := by
      intro t ht
      have hlt : f ⟨t, by omega⟩ < f ⟨t + 1, ht⟩ :=
        f.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))
      have hlo := le_abs.mp (hstab _ (hf_mem _) _ (hf_mem _) hlt.ne).1
      have : (f ⟨t, by omega⟩).val < (f ⟨t + 1, ht⟩).val := hlt
      omega
    have hlt0 : f ⟨0, by omega⟩ < f ⟨k - 1, by omega⟩ :=
      f.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
    have hhi := abs_le.mp (hstab _ (hf_mem _) _ (hf_mem _) hlt0.ne).2
    have hmul_tot : r * (k - 1) + r = r * k := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    have hspan : (f ⟨k - 1, by omega⟩).val ≤ (f ⟨0, by omega⟩).val + r * (k - 1) := by
      have : (f ⟨0, by omega⟩).val < (f ⟨k - 1, by omega⟩).val := hlt0
      omega
    have hval_eq : ∀ i : Fin k, (f i).val = (f ⟨0, by omega⟩).val + r * i.val := fun i ↦ by
      have h1 := orderEmb_add_mul_le f hstep i.val 0 (by simp)
      have h2 := orderEmb_add_mul_le f hstep (k - 1 - i.val) i.val (by omega)
      have hfin1 : (⟨0 + i.val, by simp⟩ : Fin k) = i := Fin.ext (Nat.zero_add i.val)
      have hfin2 : (⟨i.val + (k - 1 - i.val), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hfin0 : (⟨i.val, by omega⟩ : Fin k) = i := Fin.ext rfl
      rw [hfin1] at h1
      rw [hfin2, hfin0] at h2
      have hsum : r * i.val + r * (k - 1 - i.val) = r * (k - 1) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      exact Nat.le_antisymm (Nat.le_of_add_le_add_right (by linarith)) h1
    -- Step 3: Conclude `e` equals the residue class of `(f 0).val < r`.
    have hf0_lt : (f ⟨0, by omega⟩).val < r := by
      have hk_last : (f ⟨k - 1, by omega⟩).val = (f ⟨0, by omega⟩).val + r * (k - 1) := by
        simpa using hval_eq ⟨k - 1, by omega⟩
      have : (f ⟨k - 1, by omega⟩).val < r * k := (f ⟨k - 1, by omega⟩).isLt
      omega
    let a : Fin r := ⟨(f ⟨0, by omega⟩).val, hf0_lt⟩
    refine ⟨a, Set.eq_of_subset_of_ncard_le (fun x hx ↦ ?_) ?_ (Set.toFinite _)⟩
    · have hxA : x ∈ (A : Set (Fin (r * k))) := Finset.mem_coe.mpr (hefin.mem_toFinset.mpr hx)
      rw [← Finset.range_orderEmbOfFin A hA_card] at hxA
      obtain ⟨i, rfl⟩ := hxA
      change (f i).val % r = a.val
      rw [hval_eq i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0_lt]
    · rw [ncard_modResidueClass hr a, hcard]

/-- **Exact chromatic number at the threshold `n = r * k`.** For `2 ≤ r` and `1 ≤ k`,
`(((completeUniform (Fin (r * k)) k).sStableSub r).kneserHypergraph r).chromaticNumber = 2`,
matching the Ziegler ceiling `⌈(r * k - r * (k - 1)) / (r - 1)⌉₊ = 2`. -/
theorem chromaticNumber_sStableSub_completeUniform_mul {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (((completeUniform (Fin (r * k)) k).sStableSub r).kneserHypergraph r).chromaticNumber = 2 := by
  let R : Fin r → Set (Fin (r * k)) := fun a ↦ {x : Fin (r * k) | x.val % r = a.val}
  have hR_inj : Function.Injective R := fun a b hEq ↦ by
    have ha_mem : (⟨a.val, by nlinarith [a.isLt]⟩ : Fin (r * k)) ∈ R a := Nat.mod_eq_of_lt a.isLt
    have hb_mem : (⟨a.val, by nlinarith [a.isLt]⟩ : Fin (r * k)) ∈ R b := hEq ▸ ha_mem
    change a.val % r = b.val at hb_mem
    exact Fin.ext ((Nat.mod_eq_of_lt a.isLt).symm.trans hb_mem)
  -- Step 1: Identify `E(H)` with the `r` pairwise disjoint residue classes `R a`.
  set H := (completeUniform (Fin (r * k)) k).sStableSub r
  have hrange : Set.range R = E(H) := by
    ext e
    rw [Set.mem_range, mem_sStableSub_completeUniform_mul_iff (by omega) hk]
    exact ⟨fun ⟨a, hEq⟩ ↦ ⟨a, hEq.symm⟩, fun ⟨a, hEq⟩ ↦ ⟨a, hEq.symm⟩⟩
  have hE_card : E(H).ncard = r := by
    rw [← hrange, Set.ncard_range_of_injective hR_inj, Nat.card_fin]
  have hE_disj : E(H).Pairwise Disjoint := fun X hX Y hY hXY ↦ by
    obtain ⟨a, rfl⟩ := hrange ▸ hX
    obtain ⟨b, rfl⟩ := hrange ▸ hY
    refine Set.disjoint_left.mpr fun x hxa hxb ↦ hXY ?_
    change x.val % r = a.val at hxa
    change x.val % r = b.val at hxb
    exact congrArg R (Fin.ext (hxa.symm.trans hxb))
  -- Step 2: `E(H)` is the unique hyperedge of `H.kneserHypergraph r`, forcing `χ = 2`.
  have hE_edge : E(H) ∈ E(H.kneserHypergraph r) :=
    mem_kneserHypergraph_edgeSet_iff.mpr ⟨Set.Subset.rfl, Set.toFinite E(H), hE_card, hE_disj⟩
  have hnot1 : ¬ (H.kneserHypergraph r).Colorable 1 :=
    fun h1 ↦ (colorable_one_iff.mp h1 ▸ hE_edge).elim
  have hcol2 : (H.kneserHypergraph r).Colorable 2 := by
    classical
    refine ⟨fun u ↦ if u.val = R ⟨0, by omega⟩ then 0 else 1, fun F hF ↦ ?_⟩
    obtain ⟨hF_sub, _, hF_card, _⟩ := mem_kneserHypergraph_edgeSet_iff.mp hF
    have hF_eq : F = E(H) := Set.eq_of_subset_of_ncard_le hF_sub (by omega) (Set.toFinite E(H))
    subst hF_eq
    have h0_mem : R ⟨0, by omega⟩ ∈ E(H) := hrange ▸ ⟨⟨0, by omega⟩, rfl⟩
    have h1_mem : R ⟨1, by omega⟩ ∈ E(H) := hrange ▸ ⟨⟨1, by omega⟩, rfl⟩
    have hne10 : R ⟨1, by omega⟩ ≠ R ⟨0, by omega⟩ := hR_inj.ne (by simp [Fin.ext_iff])
    exact ⟨⟨R ⟨0, by omega⟩, h0_mem⟩, h0_mem, ⟨R ⟨1, by omega⟩, h1_mem⟩, h1_mem, by simp [hne10]⟩
  refine le_antisymm hcol2.chromaticNumber_le ?_
  rw [le_chromaticNumber_iff_colorable]
  intro m hm
  rcases m with _ | _ | m
  · have hbot := colorable_zero_iff.mp hm
    have hE0 : E(H.kneserHypergraph r) = ∅ := by simp [hbot]
    exact False.elim (by rw [hE0] at hE_edge; exact hE_edge)
  · exact False.elim (hnot1 hm)
  · exact_mod_cast Nat.le_add_left 2 m

/-- **Boundary evaluation at `k = 0`.** For `2 ≤ r` and any `n : ℕ`,
`(((completeUniform (Fin n) 0).sStableSub r).kneserHypergraph r).chromaticNumber = 1`. -/
theorem chromaticNumber_sStableSub_completeUniform_zero {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    (((completeUniform (Fin n) 0).sStableSub r).kneserHypergraph r).chromaticNumber = 1 := by
  have hE : E((completeUniform (Fin n) 0).sStableSub r) = ({∅} : Set (Set (Fin n))) := by
    ext e
    simp only [mem_sStableSub_edgeSet_iff, mem_completeUniform_edgeSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hefin, h0⟩, _⟩ ↦ (Set.ncard_eq_zero hefin).mp h0,
      fun hEq ↦ hEq ▸ ⟨⟨Set.finite_empty, Set.ncard_empty _⟩, Set.isSStable_empty r⟩⟩
  refine chromaticNumber_kneserHypergraph_eq_one_iff.mpr ⟨hE ▸ Set.singleton_nonempty _, ?_⟩
  intro F hF _ hFcard _
  rw [hE] at hF
  have hle1 := Set.ncard_le_ncard hF (Set.finite_singleton _)
  rw [hFcard, Set.ncard_singleton] at hle1
  omega

/-- **Boundary sharpness at `k = 0`.** For every `2 ≤ r` and `n : ℕ`,
`¬ ZieglerStableKneserConjectureAt n r 0` (`1 ≠ ⌈(n + r) / (r - 1)⌉₊ ≥ 2`), showing that `1 ≤ k`
is indispensable in `ZieglerStableKneserConjecture`. -/
theorem not_zieglerStableKneserConjectureAt_zero {n r : ℕ} (hr : 2 ≤ r) :
    ¬ ZieglerStableKneserConjectureAt n r 0 := by
  rw [zieglerStableKneserConjectureAt_iff, chromaticNumber_sStableSub_completeUniform_zero hr n]
  have hnum : ((n : ℚ) - (r : ℚ) * (((0 : ℕ) : ℚ) - 1)) / ((r : ℚ) - 1) =
      (((n + r : ℕ) : ℚ)) / ((r : ℚ) - 1) := by push_cast; ring
  rw [hnum]
  intro hEq
  have hEq' : ⌈(((n + r : ℕ) : ℚ)) / ((r : ℚ) - 1)⌉₊ = 1 := Nat.cast_eq_one.mp hEq.symm
  have hle := (ceil_div_sub_one_le_iff_mul hr).mp hEq'.le
  omega

/-- **Boundary sharpness below `r * k`.** Whenever `2 ≤ r`, `2 ≤ k`, `r * (k - 1) < n`, and
`n < r * k`, `¬ ZieglerStableKneserConjectureAt n r k` (`0 ≠ ⌈(n - r * (k - 1)) / (r - 1)⌉₊ ≥ 1`),
showing that `r * k ≤ n` is indispensable in `ZieglerStableKneserConjecture`. -/
theorem not_zieglerStableKneserConjectureAt_of_lt_mul {n r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hgt : r * (k - 1) < n) (hlt : n < r * k) :
    ¬ ZieglerStableKneserConjectureAt n r k := by
  rw [zieglerStableKneserConjectureAt_iff_natSub (by omega) hgt.le,
    (chromaticNumber_kneserHypergraph_eq_zero_iff (by omega)).mpr
      (sStableSub_completeUniform_edgeSet_eq_empty_of_lt_mul hk (by rwa [mul_comm]))]
  intro hEq
  have hEq' : ⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ = 0 := Nat.cast_eq_zero.mp hEq.symm
  have hle := (ceil_div_sub_one_le_iff_mul hr).mp hEq'.le
  omega

end SpecialCasesAndSharpness

end Hypergraph
