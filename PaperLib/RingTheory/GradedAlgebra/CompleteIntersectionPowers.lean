/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.GradedAlgebra.Quotient

import PaperLib.RingTheory.Regular.QuasiRegular.Matsumura
import PaperLib.RingTheory.Regular.Transformation
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Hilbert Functions and Dimensions of Powers of Homogeneous Complete Intersections

For a commutative $\mathbb{N}$-graded $k$-algebra $A = \bigoplus_{i \in \mathbb{N}} \mathcal{A}_i$
with finite-dimensional graded components over a field $k$ and a homogeneous weakly $A$-regular
sequence $f = (f_1, \dots, f_r)$ generating $Q = (f_1, \dots, f_r)$, this module establishes the
Guardo--van Tuyl formula expressing $\dim_k (A / Q^s)_i$ in terms of shifted graded pieces of
$A / Q$ summed over bounded multi-index simplices, deduces the Fillmore--Nagata total-dimension
formula for powers of Artinian homogeneous complete intersections in $k[X_1, \dots, X_n]$, and
derives the explicit binomial Hilbert-function formulas and socle degree threshold $2 s + n - 2$ for
powers of quadratic complete intersections.

## Main declarations

* `GradedAlgebra.boundedSimplex`, `GradedAlgebra.simplexSlice`,
  `GradedAlgebra.boundedSimplex_eq_biUnion_simplexSlice`,
  `GradedAlgebra.card_simplexSlice`, `GradedAlgebra.card_simplexSlice_eq_choose`,
  `GradedAlgebra.card_boundedSimplex_eq_choose`
* `GradedAlgebra.finrank_quotientPiece_ofList_pow_of_lt`,
  `GradedAlgebra.finrank_quotientPiece_ofList_pow_succ`,
  `GradedAlgebra.finrank_quotientPiece_ofList_pow_eq_sum`
* `MvPolynomial.pos_deg_of_isRegular_fin`,
  `MvPolynomial.quotientPiece_ofList_eq_bot_of_isRegular`,
  `MvPolynomial.sum_finrank_quotientPiece_of_isRegular`,
  `MvPolynomial.quotientPiece_ofList_pow_eq_bot_of_isRegular`,
  `MvPolynomial.sum_finrank_quotientPiece_pow_of_isRegular`,
  `MvPolynomial.sum_finrank_quotientPiece_pow_eq_prod_mul_choose`
* `MvPolynomial.finrank_quotientPiece_quadratic_isRegular`,
  `MvPolynomial.finrank_quotientPiece_quadratic_pow_of_lt`,
  `MvPolynomial.finrank_quotientPiece_quadratic_pow_of_ge`,
  `MvPolynomial.finrank_quotientPiece_quadratic_pow_top`,
  `MvPolynomial.finrank_quotientPiece_quadratic_pow_top_ne_zero`,
  `MvPolynomial.finrank_quotientPiece_quadratic_pow_eq_zero_of_gt`,
  `MvPolynomial.quotientPiece_quadratic_pow_eq_bot_of_gt`
* `MvPolynomial.isRegular_ofFn_X_pow`, `MvPolynomial.isRegular_rat_X_sq_fin_two`,
  `MvPolynomial.finrank_quotientPiece_rat_X_sq_pow_two`

## References

* Ralf Froberg, *Hilbert coefficients of quadratic algebras*, arXiv:2311.02860 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace GradedAlgebra

open Finset RingTheory.Sequence TauCeti.GradedAlgebra

/-! ### 1. Bounded multi-index simplices and homogeneous slices -/

section BoundedSimplex

/-- The finite set $\Delta_r(< s)$ of multi-indices $a : \mathrm{Fin}\,r \to \mathbb{N}$ of total
degree $\sum_j a_j < s$. -/
def boundedSimplex (r s : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.range s).filter fun a ↦ ∑ j, a j < s

lemma boundedSimplex_def (r s : ℕ) :
    boundedSimplex r s =
      (Fintype.piFinset fun _ : Fin r ↦ Finset.range s).filter fun a ↦ ∑ j, a j < s := rfl

@[simp, grind =] lemma mem_boundedSimplex_iff {r s : ℕ} {a : Fin r → ℕ} :
    a ∈ boundedSimplex r s ↔ ∑ j, a j < s := by
  simp only [boundedSimplex_def, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  exact fun h j ↦ (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans_lt h

@[simp] lemma boundedSimplex_zero (r : ℕ) : boundedSimplex r 0 = ∅ := by ext a; simp

/-- The finite slice $\Delta_r(m)$ of multi-indices $a : \mathrm{Fin}\,r \to \mathbb{N}$ of exact
total degree $\sum_j a_j = m$. -/
def simplexSlice (r m : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.range (m + 1)).filter fun a ↦ ∑ j, a j = m

lemma simplexSlice_def (r m : ℕ) :
    simplexSlice r m =
      (Fintype.piFinset fun _ : Fin r ↦ Finset.range (m + 1)).filter fun a ↦ ∑ j, a j = m := rfl

@[simp, grind =] lemma mem_simplexSlice_iff {r m : ℕ} {a : Fin r → ℕ} :
    a ∈ simplexSlice r m ↔ ∑ j, a j = m := by
  simp only [simplexSlice_def, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  exact fun h j ↦ ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans_eq h).trans_lt
    (Nat.lt_succ_self m)

/-- Distinct total-degree slices $\Delta_r(m_1)$ and $\Delta_r(m_2)$ are disjoint. -/
theorem disjoint_simplexSlice {r m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (simplexSlice r m₁) (simplexSlice r m₂) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_simplexSlice_iff.mp h₁).symm.trans (mem_simplexSlice_iff.mp h₂))

/-- Partition of $\Delta_r(< s)$ into the homogeneous slices $\Delta_r(m)$ for $0 \le m < s$. -/
theorem boundedSimplex_eq_biUnion_simplexSlice (r s : ℕ) :
    boundedSimplex r s = (Finset.range s).biUnion (simplexSlice r) := by
  ext a; simp only [mem_boundedSimplex_iff, mem_biUnion, mem_range, mem_simplexSlice_iff]
  exact ⟨fun h ↦ ⟨∑ j, a j, h, rfl⟩, fun ⟨_, hm, heq⟩ ↦ heq.trans_lt hm⟩

/-- The bounded simplex $\Delta_r(< s)$ is disjoint from the boundary slice $\Delta_r(s)$. -/
theorem disjoint_boundedSimplex_simplexSlice (r s : ℕ) :
    Disjoint (boundedSimplex r s) (simplexSlice r s) :=
  disjoint_left.mpr fun _ hlt heq ↦ (mem_boundedSimplex_iff.mp hlt).ne (mem_simplexSlice_iff.mp heq)

/-- Stepwise decomposition $\Delta_r(< s + 1) = \Delta_r(< s) \cup \Delta_r(s)$. -/
theorem boundedSimplex_succ (r s : ℕ) :
    boundedSimplex r (s + 1) = boundedSimplex r s ∪ simplexSlice r s := by
  rw [boundedSimplex_eq_biUnion_simplexSlice, Finset.range_add_one, Finset.biUnion_insert,
    ← boundedSimplex_eq_biUnion_simplexSlice, union_comm]

/-- The cardinality of $\Delta_r(m)$ equals the multichoose number $r.\mathrm{multichoose}\,m$. -/
theorem card_simplexSlice (r m : ℕ) : (simplexSlice r m).card = r.multichoose m := by
  classical
  have hbij : ((Finset.univ : Finset (Fin r)).finsuppAntidiag m).card =
      (simplexSlice r m).card := by
    refine Finset.card_bij (fun α _ ↦ Finsupp.equivFunOnFinite α)
      (fun α hα ↦ mem_simplexSlice_iff.mpr (mem_finsuppAntidiag.mp hα).1)
      (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.injective h) fun a ha ↦
        ⟨Finsupp.equivFunOnFinite.symm a,
          mem_finsuppAntidiag.mpr ⟨mem_simplexSlice_iff.mp ha, subset_univ _⟩,
          Finsupp.equivFunOnFinite.apply_symm_apply a⟩
  rw [← hbij, Finset.card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_fin]

/-- For $r \ge 1$, the slice $\Delta_r(m)$ has cardinality $\binom{r + m - 1}{r - 1}$. -/
theorem card_simplexSlice_eq_choose {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (simplexSlice r m).card = Nat.choose (r + m - 1) (r - 1) := by
  rw [card_simplexSlice, Nat.multichoose_eq]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- For $s \ge 1$ and arbitrary $r \in \mathbb{N}$ (including $r = 0$), the bounded simplex
$\Delta_r(< s)$ has cardinality $\binom{s + r - 1}{r}$. -/
theorem card_boundedSimplex_eq_choose {r s : ℕ} (hs : 1 ≤ s) :
    (boundedSimplex r s).card = Nat.choose (s + r - 1) r := by
  rw [boundedSimplex_eq_biUnion_simplexSlice,
    Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_simplexSlice hne]
  simp_rw [card_simplexSlice]
  rw [show s = (s - 1) + 1 by omega, Nat.sum_range_multichoose]
  congr 1; omega

end BoundedSimplex

/-! ### 2. Guardo--van Tuyl graded piece formula for powers of weakly regular sequences -/

section GuardoVanTuylHelpers

private lemma finrank_quotient_eq_add_of_le {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] {N₁ N₂ : Submodule k V} (hle : N₁ ≤ N₂) :
    Module.finrank k (V ⧸ N₁) =
      Module.finrank k (V ⧸ N₂) + Module.finrank k (N₂ ⧸ N₁.comap N₂.subtype) := by
  have h1 := N₁.finrank_quotient_add_finrank
  have h2 := N₂.finrank_quotient_add_finrank
  have h3 := (N₁.comap N₂.subtype).finrank_quotient_add_finrank
  have hmap : (N₁.comap N₂.subtype).map N₂.subtype = N₁ := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
  have heq : Module.finrank k (N₁.comap N₂.subtype) = Module.finrank k N₁ := by
    have := (Submodule.equivMapOfInjective N₂.subtype N₂.injective_subtype
      (N₁.comap N₂.subtype)).finrank_eq
    rwa [hmap] at this
  omega

private noncomputable def degreeEqEquivSimplexSlice {A : Type*} {r : ℕ} (f : Fin r → A) (m : ℕ) :
    {α : Fin (List.ofFn f).length →₀ ℕ // α.degree = m} ≃ simplexSlice r m where
  toFun α := ⟨fun j ↦ α.val (Fin.cast List.length_ofFn.symm j), by
    rw [mem_simplexSlice_iff]
    exact (Equiv.sum_comp (finCongr List.length_ofFn.symm) α.val).trans
      ((Finsupp.degree_eq_sum α.val).symm.trans α.property)⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm fun l ↦ a.val (Fin.cast List.length_ofFn l), by
    rw [Finsupp.degree_eq_sum]
    refine (Finset.sum_congr rfl (g := fun l ↦ a.val (finCongr List.length_ofFn l))
      fun l _ ↦ by simp).trans ?_
    exact (Equiv.sum_comp (finCongr List.length_ofFn) fun j ↦ a.val j).trans
      (mem_simplexSlice_iff.mp a.property)⟩
  left_inv α := by ext l; simp
  right_inv a := by ext j; simp

private lemma evalMonomial_ofFn_eq_prod {A : Type*} [CommRing A] {r : ℕ} (f : Fin r → A) (m : ℕ)
    (α : {α : Fin (List.ofFn f).length →₀ ℕ // α.degree = m}) :
    evalMonomial (List.ofFn f) α.val =
      ∏ j : Fin r, f j ^ (degreeEqEquivSimplexSlice f m α).val j := by
  rw [evalMonomial_eq_prod, ← Equiv.prod_comp (finCongr List.length_ofFn.symm)
    fun l ↦ (List.ofFn f)[l] ^ α.val l]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change (List.ofFn f)[j.val] ^ _ = f j ^ _
  rw [List.getElem_ofFn]
  simp [degreeEqEquivSimplexSlice]

private lemma prod_pow_mem_ofList_pow {A : Type*} [CommRing A] {r : ℕ} (f : Fin r → A) {m : ℕ}
    (a : simplexSlice r m) :
    ∏ j : Fin r, f j ^ a.val j ∈ Ideal.ofList (List.ofFn f) ^ m := by
  let α := (degreeEqEquivSimplexSlice f m).symm a
  have heval := evalMonomial_ofFn_eq_prod f m α
  rw [Equiv.apply_symm_apply] at heval
  rw [← heval]
  exact evalMonomial_mem_pow_of_degree_eq (List.ofFn f) α.property

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A)

private abbrev pieceInter (J : Ideal A) (i : ℕ) : Submodule k (𝒜 i) :=
  (J.restrictScalars k).comap (𝒜 i).subtype

private noncomputable def quotientPieceSurj (J : Ideal A) (i : ℕ) :
    𝒜 i →ₗ[k] quotientPiece 𝒜 J i where
  toFun x := ⟨Ideal.Quotient.mk J x.val, mk_mem_quotientPiece 𝒜 J x.property⟩
  map_add' x y := Subtype.ext (map_add (Ideal.Quotient.mk J) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (Ideal.Quotient.mkₐ k J) c x.val)

private lemma quotientPieceSurj_surjective (J : Ideal A) (i : ℕ) :
    Function.Surjective (quotientPieceSurj 𝒜 J i) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := (mem_quotientPiece_iff 𝒜 J).mp hy
  exact ⟨⟨x, hx⟩, rfl⟩

private lemma ker_quotientPieceSurj (J : Ideal A) (i : ℕ) :
    LinearMap.ker (quotientPieceSurj 𝒜 J i) = pieceInter 𝒜 J i := by
  ext x; simp [quotientPieceSurj, pieceInter, Subtype.ext_iff, Ideal.Quotient.eq_zero_iff_mem]

private noncomputable def quotientPieceEquiv (J : Ideal A) (i : ℕ) :
    (𝒜 i ⧸ pieceInter 𝒜 J i) ≃ₗ[k] quotientPiece 𝒜 J i :=
  (Submodule.quotEquivOfEq _ _ (ker_quotientPieceSurj 𝒜 J i).symm).trans
    ((quotientPieceSurj 𝒜 J i).quotKerEquivOfSurjective (quotientPieceSurj_surjective 𝒜 J i))

variable [GradedAlgebra 𝒜]

private lemma prod_pow_mem_graded_of_homog {r : ℕ} {f : Fin r → A} {d : Fin r → ℕ}
    (hf : ∀ j, f j ∈ 𝒜 (d j)) (a : Fin r → ℕ) :
    ∏ j : Fin r, f j ^ a j ∈ 𝒜 (∑ j : Fin r, a j * d j) := by
  simpa only [smul_eq_mul] using
    SetLike.prod_pow_mem_graded 𝒜 d f a (F := Finset.univ) fun j _ ↦ hf j

/-- **Low-degree preservation for powers of homogeneous ideals**: if every generator $f_j \in
\mathcal{A}_{d_j}$ has degree $d_j \ge b$, then for every $i < s b$ (without assuming weak
regularity of $f$), quotienting by $(f)^s$ leaves the $k$-dimension of degree $i$ unchanged. -/
theorem finrank_quotientPiece_ofList_pow_of_lt {r : ℕ} {f : Fin r → A} {d : Fin r → ℕ}
    (hf : ∀ j, f j ∈ 𝒜 (d j)) {b : ℕ} (hd : ∀ j, b ≤ d j) {s i : ℕ} (hi : i < s * b) :
    Module.finrank k (quotientPiece 𝒜 (Ideal.ofList (List.ofFn f) ^ s) i) =
      Module.finrank k (𝒜 i) := by
  rw [← (quotientPieceEquiv 𝒜 (Ideal.ofList (List.ofFn f) ^ s) i).finrank_eq]
  have hbot : pieceInter 𝒜 (Ideal.ofList (List.ofFn f) ^ s) i = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨z, hz_deg⟩ hz_mem
    simp only [Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
    have hz_pow : z ∈ Ideal.ofList (List.ofFn f) ^ s := hz_mem
    have htop : z ∈ (Ideal.ofList (List.ofFn f) ^ s) • (⊤ : Submodule A A) := by
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hz_pow
    obtain ⟨c, -, hc_eq⟩ := (mem_ofList_pow_smul_iff_exists_sum (List.ofFn f) s ⊤ z).mp htop
    have hproj : GradedAlgebra.proj 𝒜 i z = 0 := by
      rw [← hc_eq, map_sum]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [GradedAlgebra.proj_apply, smul_eq_mul, evalMonomial_ofFn_eq_prod f s α]
      set a := degreeEqEquivSimplexSlice f s α
      have hw : i < ∑ j : Fin r, a.val j * d j := hi.trans_le <| by
        calc s * b = (∑ j : Fin r, a.val j) * b := by rw [mem_simplexSlice_iff.mp a.property]
          _ = ∑ j : Fin r, a.val j * b := Finset.sum_mul _ _ _
          _ ≤ ∑ j : Fin r, a.val j * d j :=
            Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hd j)
      exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜
        (prod_pow_mem_graded_of_homog 𝒜 hf a.val) (not_le.mpr hw)
    have hz_eq : GradedAlgebra.proj 𝒜 i z = z := by
      rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hz_deg]
    exact hz_eq.symm.trans hproj
  rw [hbot]
  exact (Submodule.quotEquivOfEqBot _ rfl).finrank_eq

section StepwiseAndSum

variable [∀ i, Module.Finite k (𝒜 i)]

/-- **Stepwise graded dimension recurrence**: for a homogeneous weakly $A$-regular sequence
$f = (f_1, \dots, f_r)$ of degrees $d = (d_1, \dots, d_r)$ generating $Q = (f_1, \dots, f_r)$,
passing from $Q^m$ to $Q^{m + 1}$ in degree $i$ adds the shifted dimensions of $(A / Q)_{i - w(a)}$
over the slice $a \in \Delta_r(m)$ with $w(a) = \sum_j a_j d_j \le i$. -/
theorem finrank_quotientPiece_ofList_pow_succ {r : ℕ} {f : Fin r → A} {d : Fin r → ℕ}
    (hf : ∀ j, f j ∈ 𝒜 (d j)) (hreg : IsWeaklyRegular A (List.ofFn f)) (m i : ℕ) :
    Module.finrank k (quotientPiece 𝒜 (Ideal.ofList (List.ofFn f) ^ (m + 1)) i) =
      Module.finrank k (quotientPiece 𝒜 (Ideal.ofList (List.ofFn f) ^ m) i) +
        ∑ a ∈ simplexSlice r m,
          if ∑ j, a j * d j ≤ i then
            Module.finrank k
              (quotientPiece 𝒜 (Ideal.ofList (List.ofFn f)) (i - ∑ j, a j * d j))
          else 0 := by
  classical
  let Q := Ideal.ofList (List.ofFn f)
  let N₁ := pieceInter 𝒜 (Q ^ (m + 1)) i
  let N₂ := pieceInter 𝒜 (Q ^ m) i
  have hN_le : N₁ ≤ N₂ := fun _ hx ↦ Ideal.pow_le_pow_right (Nat.le_succ m) hx
  rw [← (quotientPieceEquiv 𝒜 (Q ^ (m + 1)) i).finrank_eq,
    ← (quotientPieceEquiv 𝒜 (Q ^ m) i).finrank_eq,
    finrank_quotient_eq_add_of_le hN_le]
  congr 1
  let S : Finset (Fin r → ℕ) := (simplexSlice r m).filter fun a ↦ ∑ j, a j * d j ≤ i
  have hsum_filter :
      (∑ a ∈ simplexSlice r m,
        if ∑ j, a j * d j ≤ i then
          Module.finrank k (quotientPiece 𝒜 Q (i - ∑ j, a j * d j))
        else 0) =
      ∑ a : S, Module.finrank k (quotientPiece 𝒜 Q (i - ∑ j, a.val j * d j)) := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_coe_sort S
      fun a ↦ Module.finrank k (quotientPiece 𝒜 Q (i - ∑ j, a j * d j))).symm
  rw [hsum_filter, ← Module.finrank_pi_fintype k]
  let wt : (Fin r → ℕ) → ℕ := fun a ↦ ∑ j, a j * d j
  have hterm_deg (a : S) (u : 𝒜 (i - wt a.val)) :
      (∏ j : Fin r, f j ^ a.val j) * u.val ∈ 𝒜 i := by
    have hmul := SetLike.mul_mem_graded (prod_pow_mem_graded_of_homog 𝒜 hf a.val) u.property
    rwa [Nat.add_sub_of_le (mem_filter.mp a.property).2] at hmul
  have hterm_ideal (a : S) (u : 𝒜 (i - wt a.val)) :
      (∏ j : Fin r, f j ^ a.val j) * u.val ∈ Q ^ m :=
    (Q ^ m).mul_mem_right u.val (prod_pow_mem_ofList_pow f ⟨a.val, (mem_filter.mp a.property).1⟩)
  let Φ₀ : (∀ a : S, 𝒜 (i - wt a.val)) →ₗ[k] N₂ :=
    { toFun := fun x ↦ ∑ a : S, ⟨⟨(∏ j, f j ^ a.val j) * (x a).val, hterm_deg a (x a)⟩,
        hterm_ideal a (x a)⟩
      map_add' := fun x y ↦ by
        ext
        simp only [Submodule.coe_sum, Pi.add_apply, Submodule.coe_add, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext
        simp only [Submodule.coe_sum, Pi.smul_apply, SetLike.val_smul, RingHom.id_apply,
          mul_smul_comm, Finset.smul_sum] }
  have hΦ₀_val (x : ∀ a : S, 𝒜 (i - wt a.val)) :
      ((Φ₀ x : N₂) : A) = ∑ a : S, (∏ j, f j ^ a.val j) * (x a).val := by
    simp only [Φ₀, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum]
  let Φ : (∀ a : S, 𝒜 (i - wt a.val)) →ₗ[k] N₂ ⧸ N₁.comap N₂.subtype :=
    (N₁.comap N₂.subtype).mkQ.comp Φ₀
  have hΦ₀_surj : Function.Surjective Φ₀ := by
    rintro ⟨⟨z, hz_deg⟩, hz_mem⟩
    have hz_pow : z ∈ Q ^ m := hz_mem
    have htop : z ∈ (Q ^ m) • (⊤ : Submodule A A) := by
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hz_pow
    obtain ⟨b, -, hb_eq⟩ := (mem_ofList_pow_smul_iff_exists_sum (List.ofFn f) m ⊤ z).mp htop
    let c : simplexSlice r m → A := fun a ↦ b ((degreeEqEquivSimplexSlice f m).symm a)
    refine ⟨fun a ↦ DirectSum.decompose 𝒜 (c ⟨a.val, (mem_filter.mp a.property).1⟩) (i -
        wt a.val), ?_⟩
    ext
    rw [hΦ₀_val]
    change _ = z
    have hz_proj : z = GradedAlgebra.proj 𝒜 i z := by
      rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hz_deg]
    have hsum_slice : z = ∑ a : simplexSlice r m, (∏ j, f j ^ a.val j) * c a := by
      rw [← hb_eq]
      refine (Finset.sum_congr rfl fun α _ ↦ by simp [c, evalMonomial_ofFn_eq_prod]).trans
        (Equiv.sum_comp (degreeEqEquivSimplexSlice f m)
          fun a : simplexSlice r m ↦ (∏ j, f j ^ a.val j) * c a)
    rw [hz_proj, hsum_slice, map_sum]
    have hproj_each (a : simplexSlice r m) :
        GradedAlgebra.proj 𝒜 i ((∏ j, f j ^ a.val j) * c a) =
          if wt a.val ≤ i then
            (∏ j, f j ^ a.val j) * (DirectSum.decompose 𝒜 (c a) (i - wt a.val) : A)
          else 0 := by
      rw [GradedAlgebra.proj_apply]
      exact DirectSum.coe_decompose_mul_of_left_mem 𝒜 i (prod_pow_mem_graded_of_homog 𝒜 hf a.val)
    simp_rw [hproj_each]
    let emb : S → simplexSlice r m := fun a ↦ ⟨a.val, (mem_filter.mp a.property).1⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    let g : simplexSlice r m → A := fun u ↦
      if wt u.val ≤ i then
        (∏ j, f j ^ u.val j) * (DirectSum.decompose 𝒜 (c u) (i - wt u.val) : A)
      else 0
    have hlhs : ∑ a : S, (∏ j, f j ^ a.val j) *
        (DirectSum.decompose 𝒜 (c (emb a)) (i - wt a.val) : A) = ∑ a : S, g (emb a) :=
      Finset.sum_congr rfl fun a _ ↦ by
        dsimp only [g, emb]
        split_ifs with hle
        · rfl
        · exact False.elim (hle (mem_filter.mp a.property).2)
    rw [hlhs, ← Finset.sum_image (f := g) fun _ _ _ _ h ↦ hemb_inj h]
    exact Finset.sum_subset (Finset.subset_univ _) fun u _ hnot ↦ by
      dsimp only [g]
      split_ifs with hle
      · exact False.elim (hnot (Finset.mem_image.mpr
          ⟨⟨u.val, mem_filter.mpr ⟨u.property, hle⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩))
      · rfl
  have hΦ_surj : Function.Surjective Φ := (Submodule.mkQ_surjective _).comp hΦ₀_surj
  let Ψ : (∀ a : S, 𝒜 (i - wt a.val)) →ₗ[k] ∀ a : S, quotientPiece 𝒜 Q (i - wt a.val) :=
    { toFun := fun x a ↦ quotientPieceSurj 𝒜 Q (i - wt a.val) (x a)
      map_add' := fun x y ↦ funext fun a ↦ map_add _ (x a) (y a)
      map_smul' := fun c x ↦ funext fun a ↦ map_smul _ c (x a) }
  have hΨ_surj : Function.Surjective Ψ := fun y ↦ by
    choose x hx using fun a : S ↦ quotientPieceSurj_surjective 𝒜 Q (i - wt a.val) (y a)
    exact ⟨x, funext hx⟩
  have hker_eq : LinearMap.ker Φ = LinearMap.ker Ψ := by
    ext x
    simp only [LinearMap.mem_ker, Φ, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, N₁, pieceInter,
      Submodule.restrictScalars_mem, Ψ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply]
    have hker_coord (a : S) : quotientPieceSurj 𝒜 Q (i - wt a.val) (x a) = 0 ↔ (x a).val ∈ Q := by
      rw [← LinearMap.mem_ker, ker_quotientPieceSurj]; rfl
    rw [hΦ₀_val]; simp_rw [hker_coord]
    constructor
    · intro hmem a
      let y : {α : Fin (List.ofFn f).length →₀ ℕ // α.degree = m} → A := fun α ↦
        if hS : (degreeEqEquivSimplexSlice f m α).val ∈ S then
          (x ⟨(degreeEqEquivSimplexSlice f m α).val, hS⟩).val
        else 0
      have hy_sum : ∑ α, evalMonomial (List.ofFn f) α.val • y α =
          ∑ b : S, (∏ j, f j ^ b.val j) * (x b).val := by
        refine (Finset.sum_congr rfl fun α _ ↦ by simp [y, evalMonomial_ofFn_eq_prod]).trans
          ((Equiv.sum_comp (degreeEqEquivSimplexSlice f m) fun u : simplexSlice r m ↦
            (∏ j, f j ^ u.val j) *
              (if hS : u.val ∈ S then (x ⟨u.val, hS⟩).val else 0)).trans ?_)
        let emb : S → simplexSlice r m := fun b ↦ ⟨b.val, (mem_filter.mp b.property).1⟩
        have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        let g : simplexSlice r m → A := fun u ↦
          (∏ j, f j ^ u.val j) * (if hS : u.val ∈ S then (x ⟨u.val, hS⟩).val else 0)
        symm
        have hrhs : ∑ b : S, (∏ j, f j ^ b.val j) * (x b).val = ∑ b : S, g (emb b) :=
          Finset.sum_congr rfl fun b _ ↦ by
            dsimp only [g, emb]
            split_ifs with hS
            · rfl
            · exact False.elim (hS b.property)
        rw [hrhs, ← Finset.sum_image (f := g) fun _ _ _ _ h ↦ hemb_inj h]
        exact Finset.sum_subset (Finset.subset_univ _) fun u _ hnot ↦ by
          dsimp only [g]
          split_ifs with hS
          · exact False.elim (hnot (Finset.mem_image.mpr
              ⟨⟨u.val, hS⟩, Finset.mem_univ _, Subtype.ext rfl⟩))
          · exact mul_zero _
      let α₀ := (degreeEqEquivSimplexSlice f m).symm ⟨a.val, (mem_filter.mp a.property).1⟩
      have hqr := isWeaklyQuasiRegular_iff.mp hreg.isWeaklyQuasiRegular m y (by
        rw [hy_sum, Ideal.smul_eq_mul, Ideal.mul_top]; exact hmem) α₀
      rw [Ideal.smul_eq_mul, Ideal.mul_top] at hqr
      have heq_val : (degreeEqEquivSimplexSlice f m α₀).val = a.val :=
        congrArg Subtype.val ((degreeEqEquivSimplexSlice f m).apply_symm_apply _)
      have hy_eq : y α₀ = (x a).val := by
        dsimp only [y]
        split_ifs with hS
        · exact congrArg (fun b : S ↦ (x b).val) (Subtype.ext heq_val)
        · exact False.elim (hS (heq_val.symm ▸ a.property))
      rwa [hy_eq] at hqr
    · intro hall
      rw [pow_succ]
      exact Submodule.sum_mem _ fun a _ ↦
        Ideal.mul_mem_mul (prod_pow_mem_ofList_pow f ⟨a.val, (mem_filter.mp a.property).1⟩) (hall a)
  exact ((Φ.quotKerEquivOfSurjective hΦ_surj).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker_eq).trans
      (Ψ.quotKerEquivOfSurjective hΨ_surj))).finrank_eq

/-- **Guardo--van Tuyl's Theorem**: for a homogeneous weakly $A$-regular sequence
$f = (f_1, \dots, f_r)$ of degrees $d = (d_1, \dots, d_r)$ generating $Q = (f_1, \dots, f_r)$,
the degree-$i$ piece of $A / Q^s$ has $k$-dimension equal to the sum over $a \in \Delta_r(< s)$
with $\sum_j a_j d_j \le i$ of $\dim_k (A / Q)_{i - \sum_j a_j d_j}$. -/
theorem finrank_quotientPiece_ofList_pow_eq_sum {r : ℕ} {f : Fin r → A} {d : Fin r → ℕ}
    (hf : ∀ j, f j ∈ 𝒜 (d j)) (hreg : IsWeaklyRegular A (List.ofFn f)) (s i : ℕ) :
    Module.finrank k (quotientPiece 𝒜 (Ideal.ofList (List.ofFn f) ^ s) i) =
      ∑ a ∈ boundedSimplex r s,
        if ∑ j, a j * d j ≤ i then
          Module.finrank k
            (quotientPiece 𝒜 (Ideal.ofList (List.ofFn f)) (i - ∑ j, a j * d j))
        else 0 := by
  induction s with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, boundedSimplex_zero, Finset.sum_empty]
    have hbot : quotientPiece 𝒜 (⊤ : Ideal A) i = ⊥ :=
      (quotientPiece_eq_bot_iff 𝒜 ⊤).mpr fun _ _ ↦ Submodule.mem_top
    rw [hbot, finrank_bot]
  | succ s ih =>
    rw [finrank_quotientPiece_ofList_pow_succ 𝒜 hf hreg s i, ih, boundedSimplex_succ,
      Finset.sum_union (disjoint_boundedSimplex_simplexSlice r s)]

end StepwiseAndSum

end GuardoVanTuylHelpers

end GradedAlgebra

/-! ### 3. Fillmore--Nagata dimension formula and quadratic complete intersections -/

namespace MvPolynomial

open Finset GradedAlgebra RingTheory.Sequence TauCeti.GradedAlgebra

attribute [local instance] MvPolynomial.gradedAlgebra

section CompleteIntersectionFin

variable {k : Type*} [Field k] {n : ℕ}

private lemma mem_idealOfVars_of_isHomogeneous_pos_fin {d : ℕ}
    {p : MvPolynomial (Fin n) k} (hp : p.IsHomogeneous d) (hd : 1 ≤ d) :
    p ∈ idealOfVars (Fin n) k := by
  simpa only [pow_one] using (mem_pow_idealOfVars_iff 1 p).mpr fun s hs ↦ by
    rw [Finsupp.degree_eq_weight_one]
    change 1 ≤ (Finsupp.weight (1 : Fin n → ℕ)) s
    rw [hp (mem_support_iff.mp hs)]; exact hd

private lemma hilbertSeries_mvPolynomial_fin :
    PowerSeries.mk (fun m ↦
      (Module.finrank k (homogeneousSubmodule (Fin n) k m) : ℤ)) *
        (1 - PowerSeries.X) ^ n = 1 := by
  let fs : List (MvPolynomial (Fin n) k × ℕ) := (List.finRange n).map fun j ↦ (X j, 1)
  have hhom : ∀ p ∈ fs, p.1 ∈ homogeneousSubmodule (Fin n) k p.2 := by
    intro p hp; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp; exact isHomogeneous_X k j
  have hmap_fst : fs.map Prod.fst = (List.finRange n).map (X (R := k)) := by
    simp [fs, List.map_map, Function.comp_def]
  have hreg : IsWeaklyRegular (MvPolynomial (Fin n) k) (fs.map Prod.fst) :=
    hmap_fst ▸ isWeaklyRegular_map_X (List.finRange n) (List.nodup_finRange n)
  have hser := mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ)
    (homogeneousSubmodule (Fin n) k) fs hhom hreg
  have hprod : (fs.map (fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ))).prod =
      (1 - PowerSeries.X) ^ n := by simp [fs, List.map_map, Function.comp_def, List.prod_replicate]
  have hI : Ideal.ofList (fs.map Prod.fst) = idealOfVars (Fin n) k := by
    rw [hmap_fst, Ideal.ofList, idealOfVars]; congr 1; ext p; simp [List.mem_finRange]
  have hlhs : PowerSeries.mk (fun m ↦ (Module.finrank k (quotientPiece
      (homogeneousSubmodule (Fin n) k) (Ideal.ofList (fs.map Prod.fst)) m) : ℤ)) = 1 := by
    rw [hI]; ext m; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases m with
    | zero =>
      simp only [↓reduceIte, Nat.cast_eq_one]
      have hle : Module.finrank k (quotientPiece (homogeneousSubmodule (Fin n) k)
          (idealOfVars (Fin n) k) 0) ≤ 1 := by
        rw [quotientPiece_def]
        exact (LinearMap.finrank_le_finrank_of_surjective
          (LinearMap.submoduleMap_surjective _ _)).trans_eq
          (by simp [TauCeti.finrank_homogeneousSubmodule_eq_multichoose])
      have hnt : Nontrivial (quotientPiece (homogeneousSubmodule (Fin n) k)
          (idealOfVars (Fin n) k) 0) := by
        refine ⟨⟨Ideal.Quotient.mk (idealOfVars (Fin n) k) 1,
          mk_mem_quotientPiece _ _ (isHomogeneous_one (Fin n) k)⟩, 0, fun h0 ↦ ?_⟩
        have h1mem : (1 : MvPolynomial (Fin n) k) ∈ idealOfVars (Fin n) k :=
          Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0)
        have hle_ker : idealOfVars (Fin n) k ≤ RingHom.ker constantCoeff := by
          rw [idealOfVars, Ideal.span_le]; rintro _ ⟨j, rfl⟩; simp
        have h01 : constantCoeff (1 : MvPolynomial (Fin n) k) = 0 := hle_ker h1mem
        simp at h01
      have hpos : 0 < Module.finrank k (quotientPiece (homogeneousSubmodule (Fin n) k)
          (idealOfVars (Fin n) k) 0) := Module.finrank_pos
      omega
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_eq_zero]
      have hbot : quotientPiece (homogeneousSubmodule (Fin n) k)
          (idealOfVars (Fin n) k) (m + 1) = ⊥ :=
        (quotientPiece_eq_bot_iff _ _).mpr fun _ hp ↦
          mem_idealOfVars_of_isHomogeneous_pos_fin hp (Nat.succ_pos m)
      rw [hbot, finrank_bot]
  rw [hlhs, hprod] at hser; exact hser.symm

private noncomputable def geomProdPolyFin (d : Fin n → ℕ) : Polynomial ℤ :=
  ∏ j : Fin n, ∑ m ∈ range (d j), (Polynomial.X : Polynomial ℤ) ^ m

private lemma natDegree_geomProdPolyFin_le (d : Fin n → ℕ) :
    (geomProdPolyFin d).natDegree ≤ ∑ j : Fin n, (d j - 1) := by
  refine (Polynomial.natDegree_prod_le univ _).trans (sum_le_sum fun j _ ↦ ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [Finset.mem_range] at hm; exact (Polynomial.natDegree_X_pow_le m).trans (by omega)

private lemma eval_one_geomProdPolyFin (d : Fin n → ℕ) :
    (geomProdPolyFin d).eval 1 = ∏ j : Fin n, (d j : ℤ) := by
  change Polynomial.evalRingHom 1 (geomProdPolyFin d) = _
  simp [geomProdPolyFin, map_prod, map_sum, map_pow]

private lemma hilbertSeries_quotientPiece_of_isWeaklyRegular_fin
    {f : Fin n → MvPolynomial (Fin n) k} {d : Fin n → ℕ}
    (hreg : IsWeaklyRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    PowerSeries.mk (fun i ↦
      (Module.finrank k
        (quotientPiece (homogeneousSubmodule (Fin n) k) (Ideal.ofList (List.ofFn f)) i) : ℤ)) =
      (geomProdPolyFin d : PowerSeries ℤ) := by
  let fs : List (MvPolynomial (Fin n) k × ℕ) := List.ofFn fun j ↦ (f j, d j)
  have hhom_fs : ∀ p ∈ fs, p.1 ∈ homogeneousSubmodule (Fin n) k p.2 := by
    intro p hp; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact hf j
  have hmap_fst : fs.map Prod.fst = List.ofFn f := by simp [fs, List.map_ofFn, Function.comp_def]
  have hser := mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ)
    (homogeneousSubmodule (Fin n) k) fs hhom_fs (hmap_fst ▸ hreg)
  rw [hmap_fst] at hser
  have hprod : (fs.map (fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ))).prod =
      ∏ j : Fin n, (1 - PowerSeries.X ^ d j) := by
    simp [fs, List.map_ofFn, Function.comp_def, List.prod_ofFn]
  have hunit : IsUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ n) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).pow n
  apply hunit.mul_right_cancel
  rw [hser, hprod, mul_right_comm, hilbertSeries_mvPolynomial_fin, one_mul]
  have hcoe : (geomProdPolyFin d : PowerSeries ℤ) =
      ∏ j : Fin n, ∑ m ∈ range (d j), (PowerSeries.X : PowerSeries ℤ) ^ m := by
    change Polynomial.coeToPowerSeries.ringHom (geomProdPolyFin d) = _
    simp [geomProdPolyFin, map_prod, map_sum, map_pow]
  rw [hcoe]
  calc
    ∏ j : Fin n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ d j)
      = ∏ j : Fin n, ((∑ m ∈ range (d j), (PowerSeries.X : PowerSeries ℤ) ^ m) *
          (1 - PowerSeries.X)) :=
        prod_congr rfl fun j _ ↦ (geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) (d j)).symm
    _ = (∏ j : Fin n, ∑ m ∈ range (d j), (PowerSeries.X : PowerSeries ℤ) ^ m) *
          (1 - PowerSeries.X) ^ n := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- Every entry of a homogeneous regular sequence `f : Fin n → MvPolynomial (Fin n) k` (for any
`n : ℕ`, including `n = 0`) is nonzero and has strictly positive degree. -/
theorem pos_deg_of_isRegular_fin {f : Fin n → MvPolynomial (Fin n) k} {d : Fin n → ℕ}
    (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    ∀ j : Fin n, f j ≠ 0 ∧ 1 ≤ d j := by
  intro j
  have htop : Ideal.ofList (List.ofFn f) ≠ ⊤ := fun h ↦
    hreg.top_ne_smul (by rw [h, Ideal.smul_eq_mul, Ideal.mul_top])
  have htake_ne_top : Ideal.ofList ((List.ofFn f).take j.val) ≠ ⊤ :=
    ne_top_of_le_ne_top htop (Ideal.span_mono fun _ hx ↦ List.mem_of_mem_take hx)
  have hsmul : IsSMulRegular
      (MvPolynomial (Fin n) k ⧸ Ideal.ofList ((List.ofFn f).take j.val)) (f j) := by
    have h0 := hreg.toIsWeaklyRegular.regular_mod_prev j.val (by simp)
    rwa [List.getElem_ofFn, Ideal.smul_eq_mul, Ideal.mul_top] at h0
  have hf_ne : f j ≠ 0 := fun hf0 ↦ by
    have hnt : Nontrivial
        (MvPolynomial (Fin n) k ⧸ Ideal.ofList ((List.ofFn f).take j.val)) :=
      Ideal.Quotient.nontrivial_iff.mpr htake_ne_top
    exact one_ne_zero (hsmul (by simp [hf0]) :
      (1 : MvPolynomial (Fin n) k ⧸ Ideal.ofList ((List.ofFn f).take j.val)) = 0)
  refine ⟨hf_ne, ?_⟩
  by_contra hlt
  have htot : (f j).totalDegree = 0 := (show d j = 0 by omega) ▸ (hf j).totalDegree hf_ne
  have hC : f j = C ((f j).coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htot
  have hc_ne : (f j).coeff 0 ≠ 0 := fun hc0 ↦ hf_ne (by rw [hC, hc0, map_zero])
  have hu : IsUnit (f j) := hC ▸ (IsUnit.mk0 _ hc_ne).map C
  exact htop (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)) hu)

/-- **Artinian vanishing in `k[X_1, ..., X_n]`**: for a homogeneous regular sequence
`f : Fin n → MvPolynomial (Fin n) k` of degrees `d : Fin n → ℕ`, the degree-`i` piece of the
quotient vanishes for all `i > ∑ j, (d j - 1)`. -/
theorem quotientPiece_ofList_eq_bot_of_isRegular {f : Fin n → MvPolynomial (Fin n) k}
    {d : Fin n → ℕ} (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous (d j)) {i : ℕ} (hi : ∑ j : Fin n, (d j - 1) < i) :
    quotientPiece (homogeneousSubmodule (Fin n) k) (Ideal.ofList (List.ofFn f)) i = ⊥ := by
  have hcoeff : (Module.finrank k (quotientPiece (homogeneousSubmodule (Fin n) k)
      (Ideal.ofList (List.ofFn f)) i) : ℤ) = (geomProdPolyFin d).coeff i := by
    simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff i)
      (hilbertSeries_quotientPiece_of_isWeaklyRegular_fin hreg.toIsWeaklyRegular hf)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_geomProdPolyFin_le d).trans_lt hi)]
    at hcoeff
  exact Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp hcoeff)

/-- **Bézout total dimension in `k[X_1, ..., X_n]`**: for a homogeneous regular sequence
`f : Fin n → MvPolynomial (Fin n) k` of degrees `d : Fin n → ℕ`, summing the graded piece
dimensions over `Finset.range M` for any `M > ∑ j, (d j - 1)` yields `∏ j, d j`. -/
theorem sum_finrank_quotientPiece_of_isRegular {f : Fin n → MvPolynomial (Fin n) k}
    {d : Fin n → ℕ} (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous (d j)) {M : ℕ} (hM : ∑ j : Fin n, (d j - 1) < M) :
    ∑ i ∈ Finset.range M,
        Module.finrank k
          (quotientPiece (homogeneousSubmodule (Fin n) k) (Ideal.ofList (List.ofFn f)) i) =
      ∏ j : Fin n, d j := by
  have hser := hilbertSeries_quotientPiece_of_isWeaklyRegular_fin hreg.toIsWeaklyRegular hf
  have hdeg : (geomProdPolyFin d).natDegree < M := (natDegree_geomProdPolyFin_le d).trans_lt hM
  have hint : ((∑ i ∈ Finset.range M, Module.finrank k (quotientPiece
      (homogeneousSubmodule (Fin n) k) (Ideal.ofList (List.ofFn f)) i) : ℕ) : ℤ) =
      ((∏ j : Fin n, d j : ℕ) : ℤ) := by
    push_cast
    calc
      ∑ i ∈ Finset.range M, (Module.finrank k (quotientPiece
          (homogeneousSubmodule (Fin n) k) (Ideal.ofList (List.ofFn f)) i) : ℤ)
        = ∑ i ∈ Finset.range M, (geomProdPolyFin d).coeff i := sum_congr rfl fun i _ ↦ by
            simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff i) hser
      _ = (geomProdPolyFin d).eval 1 := by rw [Polynomial.eval_eq_sum_range' hdeg]; simp
      _ = ∏ j : Fin n, (d j : ℤ) := eval_one_geomProdPolyFin d
  exact_mod_cast hint

private lemma sum_mul_le_of_mem_boundedSimplex {s : ℕ} (hs : 1 ≤ s) (d : Fin n → ℕ)
    {a : Fin n → ℕ} (ha : a ∈ boundedSimplex n s) :
    ∑ j : Fin n, a j * d j ≤ (s - 1) * ∑ j : Fin n, d j := by
  have hsum : ∑ l : Fin n, a l ≤ s - 1 := by have := mem_boundedSimplex_iff.mp ha; omega
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right (d j)
    ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans hsum)

/-- **Artinian vanishing for powers of complete intersections**: for `1 ≤ s` and every degree
`i > (s - 1) * ∑ j, d j + ∑ j, (d j - 1)`, the degree-`i` piece of `k[X_1, ..., X_n] ⧸ Q ^ s`
vanishes. -/
theorem quotientPiece_ofList_pow_eq_bot_of_isRegular {f : Fin n → MvPolynomial (Fin n) k}
    {d : Fin n → ℕ} (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous (d j)) {s i : ℕ} (hs : 1 ≤ s)
    (hi : (s - 1) * (∑ j : Fin n, d j) + ∑ j : Fin n, (d j - 1) < i) :
    quotientPiece (homogeneousSubmodule (Fin n) k) (Ideal.ofList (List.ofFn f) ^ s) i = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  rw [finrank_quotientPiece_ofList_pow_eq_sum (homogeneousSubmodule (Fin n) k) hf
    hreg.toIsWeaklyRegular s i]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  split_ifs with hle
  · have hw := sum_mul_le_of_mem_boundedSimplex hs d ha
    rw [quotientPiece_ofList_eq_bot_of_isRegular hreg hf
      (i := i - ∑ j : Fin n, a j * d j) (by omega), finrank_bot]
  · rfl

/-- **Fillmore--Nagata dimension formula (product form)**: for a homogeneous regular sequence
`f : Fin n → MvPolynomial (Fin n) k` of degrees `d : Fin n → ℕ`, `1 ≤ s`, and `M > s * ∑ j, d j`,
the total dimension of `k[X_1, ..., X_n] ⧸ Q ^ s` equals `(∏ j, d j) * Nat.choose (s + n - 1) n`. -/
theorem sum_finrank_quotientPiece_pow_eq_prod_mul_choose {f : Fin n → MvPolynomial (Fin n) k}
    {d : Fin n → ℕ} (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous (d j)) {s M : ℕ} (hs : 1 ≤ s)
    (hM : s * ∑ j : Fin n, d j < M) :
    ∑ i ∈ Finset.range M,
        Module.finrank k
          (quotientPiece (homogeneousSubmodule (Fin n) k)
            (Ideal.ofList (List.ofFn f) ^ s) i) =
      (∏ j : Fin n, d j) * Nat.choose (s + n - 1) n := by
  simp_rw [finrank_quotientPiece_ofList_pow_eq_sum (homogeneousSubmodule (Fin n) k) hf
    hreg.toIsWeaklyRegular s]
  rw [Finset.sum_comm]
  have hsum_sub_le : ∑ j : Fin n, (d j - 1) ≤ ∑ j : Fin n, d j :=
    Finset.sum_le_sum fun j _ ↦ Nat.sub_le (d j) 1
  have hmul_bound : (s - 1) * (∑ j : Fin n, d j) + ∑ j : Fin n, (d j - 1) < M := by
    have hsplit : ((s - 1) + 1) * ∑ j : Fin n, d j =
        (s - 1) * ∑ j : Fin n, d j + ∑ j : Fin n, d j := by rw [Nat.add_mul, one_mul]
    rw [Nat.sub_add_cancel hs] at hsplit
    omega
  have hinner : ∀ a ∈ boundedSimplex n s,
      (∑ i ∈ Finset.range M,
        if ∑ j, a j * d j ≤ i then
          Module.finrank k
            (quotientPiece (homogeneousSubmodule (Fin n) k)
              (Ideal.ofList (List.ofFn f)) (i - ∑ j, a j * d j))
        else 0) = ∏ j : Fin n, d j := by
    intro a ha
    set w := ∑ j : Fin n, a j * d j
    have hw_le : w ≤ (s - 1) * ∑ j : Fin n, d j := sum_mul_le_of_mem_boundedSimplex hs d ha
    rw [show M = w + (M - w) by omega, Finset.sum_range_add]
    have hzero : ∑ i ∈ Finset.range w,
        (if w ≤ i then
          Module.finrank k
            (quotientPiece (homogeneousSubmodule (Fin n) k) (Ideal.ofList (List.ofFn f)) (i - w))
        else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [not_le.mpr (Finset.mem_range.mp hi)]
    have htail : ∑ q ∈ Finset.range (M - w),
        (if w ≤ w + q then
          Module.finrank k
            (quotientPiece (homogeneousSubmodule (Fin n) k)
              (Ideal.ofList (List.ofFn f)) (w + q - w))
        else 0) =
        ∑ q ∈ Finset.range (M - w),
          Module.finrank k
            (quotientPiece (homogeneousSubmodule (Fin n) k) (Ideal.ofList (List.ofFn f)) q) :=
      Finset.sum_congr rfl fun q _ ↦ by
        simp only [Nat.le_add_right, ↓reduceIte]
        rw [Nat.add_sub_cancel_left]
    rw [hzero, zero_add, htail]
    exact sum_finrank_quotientPiece_of_isRegular hreg hf (by omega)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
    card_boundedSimplex_eq_choose hs, mul_comm]

/-- **Fillmore--Nagata dimension formula**: for a homogeneous regular sequence
`f : Fin n → MvPolynomial (Fin n) k` of degrees `d : Fin n → ℕ`, `1 ≤ s`, and `M > s * ∑ j, d j`,
the total dimension of `k[X_1, ..., X_n] ⧸ Q ^ s` equals the total dimension of
`k[X_1, ..., X_n] ⧸ Q` multiplied by `Nat.choose (s + n - 1) n`. -/
theorem sum_finrank_quotientPiece_pow_of_isRegular {f : Fin n → MvPolynomial (Fin n) k}
    {d : Fin n → ℕ} (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous (d j)) {s M : ℕ} (hs : 1 ≤ s)
    (hM : s * ∑ j : Fin n, d j < M) :
    ∑ i ∈ Finset.range M,
        Module.finrank k
          (quotientPiece (homogeneousSubmodule (Fin n) k)
            (Ideal.ofList (List.ofFn f) ^ s) i) =
      (∑ i ∈ Finset.range (1 + ∑ j : Fin n, (d j - 1)),
        Module.finrank k
          (quotientPiece (homogeneousSubmodule (Fin n) k)
            (Ideal.ofList (List.ofFn f)) i)) * Nat.choose (s + n - 1) n := by
  rw [sum_finrank_quotientPiece_pow_eq_prod_mul_choose hreg hf hs hM,
    sum_finrank_quotientPiece_of_isRegular hreg hf (by omega)]

end CompleteIntersectionFin

/-! ### 4. Quadratic complete intersection specialization -/

section QuadraticCompleteIntersection

variable {k : Type*} [Field k] {n : ℕ}

/-- For a quadratic homogeneous regular sequence `f : Fin n → MvPolynomial (Fin n) k` (`∀ j,
(f j).IsHomogeneous 2`), the degree-`i` piece of `k[X_1, ..., X_n] ⧸ Q` has dimension `n.choose i`.
-/
theorem finrank_quotientPiece_quadratic_isRegular {f : Fin n → MvPolynomial (Fin n) k}
    (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous 2) (i : ℕ) :
    Module.finrank k
        (quotientPiece (homogeneousSubmodule (Fin n) k) (Ideal.ofList (List.ofFn f)) i) =
      Nat.choose n i := by
  have hcoeff : (Module.finrank k (quotientPiece (homogeneousSubmodule (Fin n) k)
      (Ideal.ofList (List.ofFn f)) i) : ℤ) = (geomProdPolyFin (fun _ : Fin n ↦ 2)).coeff i := by
    simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff i)
      (hilbertSeries_quotientPiece_of_isWeaklyRegular_fin
        (d := fun _ : Fin n ↦ 2) hreg.toIsWeaklyRegular hf)
  have hpoly : geomProdPolyFin (fun _ : Fin n ↦ 2) = (1 + Polynomial.X : Polynomial ℤ) ^ n := by
    simp [geomProdPolyFin, Finset.sum_range_succ]
  rw [hpoly, Polynomial.coeff_one_add_X_pow] at hcoeff
  exact_mod_cast hcoeff

/-- **Low-degree quadratic complete-intersection power formula**: for `1 ≤ n` and `i < 2 * s`,
the degree-`i` piece of `k[X_1, ..., X_n] ⧸ Q ^ s` has dimension `Nat.choose (i + n - 1) (n - 1)`.
-/
theorem finrank_quotientPiece_quadratic_pow_of_lt {f : Fin n → MvPolynomial (Fin n) k}
    (hf : ∀ j, (f j).IsHomogeneous 2) (hn : 1 ≤ n) {s i : ℕ} (hi : i < 2 * s) :
    Module.finrank k
        (quotientPiece (homogeneousSubmodule (Fin n) k)
          (Ideal.ofList (List.ofFn f) ^ s) i) =
      Nat.choose (i + n - 1) (n - 1) := by
  rw [finrank_quotientPiece_ofList_pow_of_lt (homogeneousSubmodule (Fin n) k) hf
    (b := 2) (fun _ ↦ le_rfl) (by omega),
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  exact (congrArg (fun m ↦ Nat.choose m i) (by omega : n + i - 1 = i + n - 1)).trans
    (Nat.choose_symm_of_eq_add (by omega))

/-- **High-degree quadratic complete-intersection power formula**: for a quadratic regular sequence
`f : Fin n → MvPolynomial (Fin n) k` with `1 ≤ n` and `2 * s ≤ i`, the degree-`i` piece of
`k[X_1, ..., X_n] ⧸ Q ^ s` has dimension
`∑ j ∈ Finset.range s, Nat.choose (n + j - 1) (n - 1) * Nat.choose n (i - 2 * j)`. -/
theorem finrank_quotientPiece_quadratic_pow_of_ge {f : Fin n → MvPolynomial (Fin n) k}
    (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous 2) (hn : 1 ≤ n) {s i : ℕ} (hi : 2 * s ≤ i) :
    Module.finrank k
        (quotientPiece (homogeneousSubmodule (Fin n) k)
          (Ideal.ofList (List.ofFn f) ^ s) i) =
      ∑ j ∈ Finset.range s, Nat.choose (n + j - 1) (n - 1) * Nat.choose n (i - 2 * j) := by
  rw [finrank_quotientPiece_ofList_pow_eq_sum (homogeneousSubmodule (Fin n) k)
    (d := fun _ : Fin n ↦ 2) hf hreg.toIsWeaklyRegular s i,
    boundedSimplex_eq_biUnion_simplexSlice,
    Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_simplexSlice hne]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < s := Finset.mem_range.mp hj
  have hterm : ∀ a ∈ simplexSlice n j,
      (if ∑ l : Fin n, a l * 2 ≤ i then
        Module.finrank k
          (quotientPiece (homogeneousSubmodule (Fin n) k)
            (Ideal.ofList (List.ofFn f)) (i - ∑ l : Fin n, a l * 2))
      else 0) = Nat.choose n (i - 2 * j) := by
    intro a ha
    have hwt : ∑ l : Fin n, a l * 2 = 2 * j := by
      rw [← Finset.sum_mul, mem_simplexSlice_iff.mp ha, mul_comm]
    have hle : 2 * j ≤ i := by omega
    rw [hwt]
    simp only [hle, ↓reduceIte, finrank_quotientPiece_quadratic_isRegular hreg hf]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_simplexSlice_eq_choose hn j]

/-- **Top-degree dimension of a quadratic complete-intersection power**: for `1 ≤ n` and `1 ≤ s`,
at the top degree `i = 2 * s + n - 2`, the graded piece of `k[X_1, ..., X_n] ⧸ Q ^ s` has dimension
`Nat.choose (n + s - 2) (n - 1)`. -/
theorem finrank_quotientPiece_quadratic_pow_top {f : Fin n → MvPolynomial (Fin n) k}
    (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous 2) (hn : 1 ≤ n) {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
        (quotientPiece (homogeneousSubmodule (Fin n) k)
          (Ideal.ofList (List.ofFn f) ^ s) (2 * s + n - 2)) =
      Nat.choose (n + s - 2) (n - 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [finrank_quotientPiece_quadratic_pow_of_lt hf le_rfl (by omega)]; simp
  · rw [finrank_quotientPiece_quadratic_pow_of_ge hreg hf hn (by omega),
      Finset.sum_eq_single (s - 1)]
    · rw [show 2 * s + n - 2 - 2 * (s - 1) = n by omega,
        show n + (s - 1) - 1 = n + s - 2 by omega, Nat.choose_self, mul_one]
    · intro j hj hne
      have := Finset.mem_range.mp hj
      rw [Nat.choose_eq_zero_of_lt (by omega : n < 2 * s + n - 2 - 2 * j), mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- **Nonvanishing at the socle degree `2 * s + n - 2`**: for `1 ≤ n` and `1 ≤ s`, the degree
`2 * s + n - 2` piece of `k[X_1, ..., X_n] ⧸ Q ^ s` has nonzero `k`-dimension. -/
theorem finrank_quotientPiece_quadratic_pow_top_ne_zero {f : Fin n → MvPolynomial (Fin n) k}
    (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous 2) (hn : 1 ≤ n) {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
        (quotientPiece (homogeneousSubmodule (Fin n) k)
          (Ideal.ofList (List.ofFn f) ^ s) (2 * s + n - 2)) ≠ 0 := by
  rw [finrank_quotientPiece_quadratic_pow_top hreg hf hn hs]
  exact (Nat.choose_pos (by omega)).ne'

/-- **Sharp vanishing above `2 * s + n - 2` (dimension form)**: for `1 ≤ n` and `i > 2 * s + n - 2`,
the degree-`i` piece of `k[X_1, ..., X_n] ⧸ Q ^ s` has `k`-dimension `0`. -/
theorem finrank_quotientPiece_quadratic_pow_eq_zero_of_gt {f : Fin n → MvPolynomial (Fin n) k}
    (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous 2) (hn : 1 ≤ n) {s i : ℕ} (hi : 2 * s + n - 2 < i) :
    Module.finrank k
        (quotientPiece (homogeneousSubmodule (Fin n) k)
          (Ideal.ofList (List.ofFn f) ^ s) i) = 0 := by
  rw [finrank_quotientPiece_quadratic_pow_of_ge hreg hf hn (by omega)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have := Finset.mem_range.mp hj
  rw [Nat.choose_eq_zero_of_lt (by omega : n < i - 2 * j), mul_zero]

/-- **Sharp vanishing above `2 * s + n - 2` (submodule form)**: for `1 ≤ n` and `i > 2 * s + n - 2`,
the degree-`i` piece of `k[X_1, ..., X_n] ⧸ Q ^ s` equals `⊥`. -/
theorem quotientPiece_quadratic_pow_eq_bot_of_gt {f : Fin n → MvPolynomial (Fin n) k}
    (hreg : IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hf : ∀ j, (f j).IsHomogeneous 2) (hn : 1 ≤ n) {s i : ℕ} (hi : 2 * s + n - 2 < i) :
    quotientPiece (homogeneousSubmodule (Fin n) k) (Ideal.ofList (List.ofFn f) ^ s) i = ⊥ :=
  Submodule.finrank_eq_zero.mp (finrank_quotientPiece_quadratic_pow_eq_zero_of_gt hreg hf hn hi)

end QuadraticCompleteIntersection

/-! ### 5. Monomial-power regular sequences and concrete `ℚ` benchmark witnesses -/

section ConcreteWitnesses

/-- Over any nontrivial commutative ring `R`, the sequence of pure variable powers
`(X_0^m, ..., X_{n - 1}^m)` (`m ≠ 0`) is `R[X_0, ..., X_{n - 1}]`-regular. -/
theorem isRegular_ofFn_X_pow {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) {m : ℕ}
    (hm : m ≠ 0) :
    IsRegular (MvPolynomial (Fin n) R)
      (List.ofFn fun j : Fin n ↦ (X j : MvPolynomial (Fin n) R) ^ m) := by
  have hX : IsRegular (MvPolynomial (Fin n) R) ((List.finRange n).map (X (R := R))) :=
    isRegular_map_X (List.finRange n) (List.nodup_finRange n)
  have hpow := (isRegular_map_pow_iff (MvPolynomial (Fin n) R)
    ((List.finRange n).map (X (R := R))) hm).mpr hX
  have hlist : ((List.finRange n).map (X (R := R))).map (· ^ m) =
      List.ofFn fun j : Fin n ↦ (X j : MvPolynomial (Fin n) R) ^ m := by
    rw [List.map_map, List.ofFn_eq_map]; rfl
  rwa [hlist] at hpow

/-- **Positive `[Nontrivial]` quadratic complete-intersection witness over `ℚ`**:
`![X 0 ^ 2, X 1 ^ 2]` is a regular sequence in `ℚ[X_0, X_1]`. -/
theorem isRegular_rat_X_sq_fin_two :
    IsRegular (MvPolynomial (Fin 2) ℚ)
      (List.ofFn ![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 2]) := by
  have h := isRegular_ofFn_X_pow (R := ℚ) 2 (m := 2) (by decide)
  have hfn : (fun j : Fin 2 ↦ (X j : MvPolynomial (Fin 2) ℚ) ^ 2) =
      ![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 2] := by funext j; fin_cases j <;> rfl
  rwa [hfn] at h

/-- **Complete Hilbert-function profile of `ℚ[X_0, X_1] ⧸ (X_0^2, X_1^2)^2`**: the graded pieces
have dimensions `(1, 2, 3, 4, 2)` in degrees `0, 1, 2, 3, 4`, vanish in all degrees `i ≥ 5`, and
have Fillmore--Nagata total dimension `12`. -/
theorem finrank_quotientPiece_rat_X_sq_pow_two :
    let Q := Ideal.ofList (List.ofFn ![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 2])
    (∀ i < 4, Module.finrank ℚ
        (quotientPiece (homogeneousSubmodule (Fin 2) ℚ) (Q ^ 2) i) = i + 1) ∧
      Module.finrank ℚ (quotientPiece (homogeneousSubmodule (Fin 2) ℚ) (Q ^ 2) 4) = 2 ∧
      (∀ i ≥ 5, Module.finrank ℚ
        (quotientPiece (homogeneousSubmodule (Fin 2) ℚ) (Q ^ 2) i) = 0) ∧
      ∑ i ∈ Finset.range 9,
        Module.finrank ℚ (quotientPiece (homogeneousSubmodule (Fin 2) ℚ) (Q ^ 2) i) = 12 := by
  have hf : ∀ j : Fin 2,
      ((![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 2]) j).IsHomogeneous 2 := by
    intro j; fin_cases j <;> simpa using (isHomogeneous_X ℚ _).pow 2
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩
  · rw [finrank_quotientPiece_quadratic_pow_of_lt hf (by decide) (by omega),
      show i + 2 - 1 = i + 1 by omega, show 2 - 1 = 1 by decide, Nat.choose_one_right]
  · simpa using finrank_quotientPiece_quadratic_pow_top
      isRegular_rat_X_sq_fin_two hf (by decide) (s := 2) (by decide)
  · exact finrank_quotientPiece_quadratic_pow_eq_zero_of_gt
      isRegular_rat_X_sq_fin_two hf (by decide) (by omega)
  · simpa using sum_finrank_quotientPiece_pow_eq_prod_mul_choose
      (d := fun _ : Fin 2 ↦ 2) isRegular_rat_X_sq_fin_two hf (s := 2) (M := 9)
      (by decide) (by decide)

end ConcreteWitnesses

end MvPolynomial
