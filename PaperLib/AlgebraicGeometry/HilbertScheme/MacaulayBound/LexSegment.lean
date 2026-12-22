/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayCascade
public import Mathlib.Data.Finsupp.Lex

/-!
# Lexicographic Exponent Segments and Downward-Shadow Extensions

This module develops the exponent-tuple and lexicographic-segment infrastructure underlying
Macaulay's bound on Hilbert functions of homogeneous ideals in $K[X_0, \dots, X_n]$:

1. **Exponent-tuple manipulation**: appending and dropping the last coordinate of an exponent
   vector (`MvPolynomial.finsuppSnoc`, `MvPolynomial.finsuppInit`) together with degree and
   lexicographic-order compatibilities.
2. **Fixed-degree monomial exponent sets and downward-shadow extensions**:
   `MvPolynomial.monomialExpFinset n m` (all exponent tuples of total degree $m$ in $n + 1$
   variables, of cardinality $\binom{n + m}{m}$) and `MvPolynomial.expDownExt n d U` (degree
   $d + 1$ exponent tuples whose coordinate decrements all lie in $U$).
3. **Lexicographic initial segments and Macaulay growth**:
   recursive construction `MvPolynomial.lexSeg n d c` of the initial lexicographic segment of
   size $c$ in degree $d$, its downward-closure and intersection properties, and the exact
   Macaulay growth identity `MvPolynomial.expDownExt_lexSeg`.

## Main declarations

* `MvPolynomial.finsuppSnoc`, `MvPolynomial.finsuppInit`, `MvPolynomial.finsuppSnoc_injective`,
  `MvPolynomial.degree_snoc`, `MvPolynomial.toLex_cons_lt_iff`, `MvPolynomial.toLex_snoc_lt_iff`
* `MvPolynomial.monomialExpFinset`, `MvPolynomial.mem_monomialExpFinset`,
  `MvPolynomial.card_monomialExpFinset`
* `MvPolynomial.expDownExt`, `MvPolynomial.expDownExt_def`, `MvPolynomial.mem_expDownExt`,
  `MvPolynomial.expDownExt_subset`
* `MvPolynomial.lexSeg`, `MvPolynomial.lexSeg_zero_right`, `MvPolynomial.lexSeg_props`,
  `MvPolynomial.lexSeg_eq_monomialExpFinset`, `MvPolynomial.lexSeg_inter_lexSeg`,
  `MvPolynomial.expDownExt_lexSeg`
-/

public section

namespace MvPolynomial

open Finset

private lemma degree_eq_sum_univ {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]
  exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

private lemma degree_cons {N k : ℕ} (u : Fin N →₀ ℕ) :
    (Finsupp.cons k u).degree = k + u.degree := by
  simp [degree_eq_sum_univ, Fin.sum_univ_succ]

private lemma tsub_add_single_of_le {N : ℕ} {e : Fin N →₀ ℕ} {j : Fin N} (hj : 1 ≤ e j) :
    e - Finsupp.single j 1 + Finsupp.single j 1 = e := by
  ext i; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h <;> subst_vars <;> omega

/-- Append a trailing coordinate `k` to an exponent vector `u : Fin N →₀ ℕ`. -/
noncomputable def finsuppSnoc {N : ℕ} (u : Fin N →₀ ℕ) (k : ℕ) : Fin (N + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ ↦ ℕ) u k)

/-- Drop the last coordinate of an exponent vector `e : Fin (N + 1) →₀ ℕ`. -/
noncomputable def finsuppInit {N : ℕ} (e : Fin (N + 1) →₀ ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.init e)

/-- Evaluating `finsuppSnoc u k` at an embedded index `i.castSucc` recovers `u i`. -/
@[simp]
theorem finsuppSnoc_castSucc {N : ℕ} (u : Fin N →₀ ℕ) (k : ℕ) (i : Fin N) :
    finsuppSnoc u k i.castSucc = u i := by simp [finsuppSnoc]

/-- Evaluating `finsuppSnoc u k` at `Fin.last N` yields `k`. -/
@[simp]
theorem finsuppSnoc_last {N : ℕ} (u : Fin N →₀ ℕ) (k : ℕ) :
    finsuppSnoc u k (Fin.last N) = k := by simp [finsuppSnoc]

/-- Evaluating `finsuppInit e` at `i` recovers `e i.castSucc`. -/
@[simp]
theorem finsuppInit_apply {N : ℕ} (e : Fin (N + 1) →₀ ℕ) (i : Fin N) :
    finsuppInit e i = e i.castSucc := by simp [finsuppInit, Fin.init]

/-- Dropping the last coordinate after `finsuppSnoc` recovers the original vector. -/
@[simp]
theorem finsuppInit_snoc {N : ℕ} (u : Fin N →₀ ℕ) (k : ℕ) :
    finsuppInit (finsuppSnoc u k) = u := by ext i; simp

/-- Reassembling `finsuppInit e` and `e (Fin.last N)` via `finsuppSnoc` recovers `e`. -/
@[simp]
theorem finsuppSnoc_init_last {N : ℕ} (e : Fin (N + 1) →₀ ℕ) :
    finsuppSnoc (finsuppInit e) (e (Fin.last N)) = e := by
  ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp

/-- For fixed trailing entry `k`, `finsuppSnoc · k` is injective. -/
theorem finsuppSnoc_injective {N : ℕ} (k : ℕ) :
    Function.Injective (fun u : Fin N →₀ ℕ ↦ finsuppSnoc u k) :=
  fun _ _ h ↦ by simpa using congrArg finsuppInit h

/-- The total degree of `finsuppSnoc u k` equals `k + u.degree`. -/
theorem degree_snoc {N k : ℕ} (u : Fin N →₀ ℕ) :
    (finsuppSnoc u k).degree = k + u.degree := by
  simp [degree_eq_sum_univ, Fin.sum_univ_castSucc, add_comm]

/-- Prepending a common leading coordinate preserves and reflects the lexicographic order. -/
theorem toLex_cons_lt_iff {N k : ℕ} {u v : Fin N →₀ ℕ} :
    toLex (Finsupp.cons k u) < toLex (Finsupp.cons k v) ↔ toLex u < toLex v := by
  rw [Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨fun ⟨i, hlt_eq, hlt⟩ ↦ ?_, fun ⟨i, hlt_eq, hlt⟩ ↦ ?_⟩
  · revert hlt_eq hlt
    refine Fin.cases (by simp) (fun i' hlt_eq hlt ↦ ⟨i', fun j hj ↦ ?_, by simpa using hlt⟩) i
    simpa using hlt_eq j.succ (Fin.succ_lt_succ_iff.mpr hj)
  · refine ⟨i.succ, fun j ↦ ?_, by simpa using hlt⟩
    refine Fin.cases (fun _ ↦ by simp) (fun j' hj ↦ ?_) j
    simpa using hlt_eq j' (Fin.succ_lt_succ_iff.mp hj)

/-- Appending a common trailing coordinate preserves and reflects the lexicographic order. -/
theorem toLex_snoc_lt_iff {N k : ℕ} {u v : Fin N →₀ ℕ} :
    toLex (finsuppSnoc u k) < toLex (finsuppSnoc v k) ↔ toLex u < toLex v := by
  rw [Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨fun ⟨i, hlt_eq, hlt⟩ ↦ ?_, fun ⟨i, hlt_eq, hlt⟩ ↦ ?_⟩
  · revert hlt_eq hlt
    refine Fin.lastCases (by simp) (fun i' hlt_eq hlt ↦ ⟨i', fun j hj ↦ ?_, by simpa using hlt⟩) i
    simpa using hlt_eq j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
  · refine ⟨i.castSucc, fun j ↦ ?_, by simpa using hlt⟩
    refine Fin.lastCases
      (fun hj ↦ False.elim ((Fin.le_last i.castSucc).not_gt hj)) (fun j' hj ↦ ?_) j
    simpa using hlt_eq j' (Fin.castSucc_lt_castSucc_iff.mp hj)

/-- The finite set of all exponent tuples `e : Fin (n + 1) →₀ ℕ` of total degree `m`. -/
noncomputable def monomialExpFinset (n m : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  match n with
  | 0 => {Finsupp.single 0 m}
  | n' + 1 =>
    (range (m + 1)).biUnion fun k ↦
      (monomialExpFinset n' (m - k)).map ⟨Finsupp.cons k, Finsupp.cons_right_injective k⟩

/-- An exponent tuple belongs to `monomialExpFinset n m` iff its total degree is `m`. -/
theorem mem_monomialExpFinset {n m : ℕ} {e : Fin (n + 1) →₀ ℕ} :
    e ∈ monomialExpFinset n m ↔ e.degree = m := by
  induction n generalizing m with
  | zero =>
    simp only [monomialExpFinset, mem_singleton]
    exact ⟨fun h ↦ by subst h; simp, fun h ↦ by
      ext i; rw [Fin.eq_zero i]; simpa [degree_eq_sum_univ] using h⟩
  | succ n' ih =>
    simp only [monomialExpFinset, mem_biUnion, mem_range, mem_map]
    refine ⟨fun ⟨k, hk, u, hu, he⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [ih] at hu; rw [← he]; change (Finsupp.cons k u).degree = m; rw [degree_cons]; omega
    · have hdeg : e.degree = e 0 + e.tail.degree := by
        conv_lhs => rw [← Finsupp.cons_tail e]; exact degree_cons e.tail
      exact ⟨e 0, by omega, e.tail, ih.mpr (by omega), Finsupp.cons_tail e⟩

/-- The number of degree-`m` monomials in `n + 1` variables is `(n + m).choose m`. -/
theorem card_monomialExpFinset (n m : ℕ) :
    #(monomialExpFinset n m) = (n + m).choose m := by
  induction n generalizing m with
  | zero => simp [monomialExpFinset]
  | succ n' ih =>
    rw [monomialExpFinset, card_biUnion]
    · simp only [card_map, ih]
      have hflip : ∑ k ∈ range (m + 1), (n' + (m - k)).choose (m - k) =
          ∑ j ∈ range (m + 1), (n' + j).choose j := by
        conv_rhs => rw [← sum_range_reflect]
        exact sum_congr rfl fun k hk ↦ by
          rw [mem_range] at hk; rw [show m + 1 - 1 - k = m - k by omega]
      rw [hflip]
      have hsymm : ∀ j ∈ range (m + 1), (n' + j).choose j = (j + n').choose n' :=
        fun j _ ↦ by rw [add_comm n' j]; exact Nat.choose_symm_of_eq_add (by omega)
      rw [sum_congr rfl hsymm, Nat.sum_range_add_choose m n',
        show m + n' + 1 = (n' + 1) + m by omega]
      exact (Nat.choose_symm_of_eq_add (by omega)).symm
    · intro k₁ _ k₂ _ hne _ hs₁ hs₂ x hx
      obtain ⟨u₁, _, heq₁⟩ := mem_map.mp (hs₁ hx)
      obtain ⟨u₂, _, heq₂⟩ := mem_map.mp (hs₂ hx)
      have hk : k₁ = k₂ := by
        have h := congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f 0) (heq₁.trans heq₂.symm)
        simpa using h
      exact absurd hk hne

/-- The degree-`(d + 1)` downward-shadow extension of a set `U` of degree-`d` exponent tuples:
all `e` of degree `d + 1` such that `e - Finsupp.single j 1 ∈ U` whenever `1 ≤ e j`. -/
noncomputable def expDownExt (n d : ℕ) (U : Finset (Fin (n + 1) →₀ ℕ)) :
    Finset (Fin (n + 1) →₀ ℕ) :=
  {e ∈ monomialExpFinset n (d + 1) | ∀ j : Fin (n + 1), 1 ≤ e j → e - Finsupp.single j 1 ∈ U}

/-- Definitional expansion of `expDownExt`. -/
theorem expDownExt_def (n d : ℕ) (U : Finset (Fin (n + 1) →₀ ℕ)) :
    expDownExt n d U =
      {e ∈ monomialExpFinset n (d + 1) |
        ∀ j : Fin (n + 1), 1 ≤ e j → e - Finsupp.single j 1 ∈ U} := by
  rw [expDownExt]

/-- Membership characterization for `expDownExt`. -/
theorem mem_expDownExt {n d : ℕ} {U : Finset (Fin (n + 1) →₀ ℕ)} {e : Fin (n + 1) →₀ ℕ} :
    e ∈ expDownExt n d U ↔
      e ∈ monomialExpFinset n (d + 1) ∧
        ∀ j : Fin (n + 1), 1 ≤ e j → e - Finsupp.single j 1 ∈ U := by
  rw [expDownExt_def, mem_filter]

/-- Every exponent in `expDownExt n d U` has total degree `d + 1`. -/
theorem expDownExt_subset (n d : ℕ) (U : Finset (Fin (n + 1) →₀ ℕ)) :
    expDownExt n d U ⊆ monomialExpFinset n (d + 1) := by
  rw [expDownExt_def]
  exact filter_subset _ _

/-- The initial lexicographic segment of cardinality `c` inside `monomialExpFinset n d`. -/
noncomputable def lexSeg : (n d c : ℕ) → Finset (Fin (n + 1) →₀ ℕ)
  | _, _, 0 => ∅
  | _, 0, _ + 1 => {0}
  | 0, d' + 1, _ + 1 => {Finsupp.single 0 (d' + 1)}
  | n' + 1, d' + 1, c + 1 =>
    let M := (n' + (d' + 1)).choose (d' + 1)
    if c + 1 ≤ M then
      (lexSeg n' (d' + 1) (c + 1)).map ⟨Finsupp.cons 0, Finsupp.cons_right_injective 0⟩
    else
      (monomialExpFinset n' (d' + 1)).map ⟨Finsupp.cons 0, Finsupp.cons_right_injective 0⟩ ∪
        (lexSeg (n' + 1) d' (c + 1 - M)).map ⟨fun w ↦ w + Finsupp.single 0 1, add_left_injective _⟩

/-- The lexicographic segment of size `0` is empty. -/
@[simp]
theorem lexSeg_zero_right (n d : ℕ) : lexSeg n d 0 = ∅ := by
  simp [lexSeg]

/-- Structural properties of `lexSeg n d c` for `c ≤ (n + d).choose d`: it is a subset of
`monomialExpFinset n d` of cardinality `c` that is downward closed in the lexicographic order. -/
theorem lexSeg_props (n d c : ℕ) (hc : c ≤ (n + d).choose d) :
    lexSeg n d c ⊆ monomialExpFinset n d ∧ #(lexSeg n d c) = c ∧
      (∀ x ∈ monomialExpFinset n d, ∀ y ∈ lexSeg n d c, toLex x ≤ toLex y → x ∈ lexSeg n d c) := by
  induction hnd : n + d generalizing n d c with
  | zero =>
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ d = 0 := by omega
    rcases c with _ | c'
    · simp
    · obtain rfl : c' = 0 := by simp at hc; omega
      refine ⟨fun x hx ↦ by simp [lexSeg] at hx; simp [hx, mem_monomialExpFinset],
        by simp [lexSeg], fun x hx _ _ _ ↦ ?_⟩
      have hx0 : x = 0 := by
        ext i; rw [Fin.eq_zero i]; simpa [degree_eq_sum_univ] using mem_monomialExpFinset.mp hx
      simp [lexSeg, hx0]
  | succ S ih =>
    rcases c with _ | c'
    · simp
    rcases d with _ | d'
    · obtain rfl : c' = 0 := by simp at hc; omega
      refine ⟨fun x hx ↦ by simp [lexSeg] at hx; simp [hx, mem_monomialExpFinset],
        by simp [lexSeg], fun x hx _ _ _ ↦ ?_⟩
      have hx0 : x = 0 := by
        ext i; have hle := single_le_sum (f := fun j ↦ x j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        rw [← degree_eq_sum_univ, mem_monomialExpFinset.mp hx] at hle; simp; omega
      simp [lexSeg, hx0]
    rcases n with _ | n'
    · obtain rfl : c' = 0 := by simp at hc; omega
      refine ⟨fun x hx ↦ by simp [lexSeg] at hx; simp [hx, mem_monomialExpFinset],
        by simp [lexSeg], fun x hx _ _ _ ↦ ?_⟩
      have hx_eq : x = Finsupp.single 0 (d' + 1) := by
        ext i; rw [Fin.eq_zero i]; simpa [degree_eq_sum_univ] using mem_monomialExpFinset.mp hx
      simp [lexSeg, hx_eq]
    · let M := (n' + (d' + 1)).choose (d' + 1)
      have hpas : (n' + 1 + (d' + 1)).choose (d' + 1) = M + (n' + 1 + d').choose d' := by
        rw [show n' + 1 + (d' + 1) = (n' + 1 + d') + 1 by omega, Nat.choose_succ_succ',
          show (n' + 1 + d').choose (d' + 1) = M by congr 1; omega, add_comm]
      by_cases hcM : c' + 1 ≤ M
      · obtain ⟨hsub, hcard, hdown⟩ := ih n' (d' + 1) (c' + 1) hcM (by omega)
        have hdef : lexSeg (n' + 1) (d' + 1) (c' + 1) =
            (lexSeg n' (d' + 1) (c' + 1)).map ⟨Finsupp.cons 0, Finsupp.cons_right_injective 0⟩ := by
          simp [lexSeg, M, hcM]
        rw [hdef]
        refine ⟨fun x hx ↦ ?_, by rw [card_map, hcard], fun x hx y hy hxy ↦ ?_⟩
        · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
          rw [mem_monomialExpFinset]; change (Finsupp.cons 0 u).degree = d' + 1
          rw [degree_cons, zero_add, mem_monomialExpFinset.mp (hsub hu)]
        · obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
          have hx0 : x 0 = 0 := by
            rcases eq_or_lt_of_le hxy with heq | hlt
            · simpa using congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f 0) (ofLex.injective heq)
            · rcases Finsupp.Lex.lt_iff.mp hlt with ⟨i, hlt_eq, hlt_i⟩
              rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
              · simp at hlt_i
              · have h0 : x 0 = (Finsupp.cons 0 v) 0 := hlt_eq 0 (Fin.succ_pos j)
                simpa using h0
          have hxt : x.tail ∈ monomialExpFinset n' (d' + 1) := by
            rw [mem_monomialExpFinset] at hx ⊢
            have hd0 : x.degree = x 0 + x.tail.degree := by
              conv_lhs => rw [← Finsupp.cons_tail x]; exact degree_cons x.tail
            omega
          have hx_eq : x = Finsupp.cons 0 x.tail := by rw [← hx0, Finsupp.cons_tail]
          have hxt_le : toLex x.tail ≤ toLex v := by
            rw [hx_eq] at hxy
            rcases eq_or_lt_of_le hxy with heq | hlt
            · exact le_of_eq (by rw [Finsupp.cons_right_injective 0 (ofLex.injective heq)])
            · exact le_of_lt (toLex_cons_lt_iff.mp hlt)
          exact mem_map.mpr ⟨x.tail, hdown x.tail hxt v hv hxt_le, hx_eq.symm⟩
      · push Not at hcM
        have hr_le : c' + 1 - M ≤ (n' + 1 + d').choose d' := by omega
        obtain ⟨hsub, hcard, hdown⟩ := ih (n' + 1) d' (c' + 1 - M) hr_le (by omega)
        have hdef : lexSeg (n' + 1) (d' + 1) (c' + 1) =
            (monomialExpFinset n' (d' + 1)).map ⟨Finsupp.cons 0, Finsupp.cons_right_injective 0⟩ ∪
              (lexSeg (n' + 1) d' (c' + 1 - M)).map
                ⟨fun w ↦ w + Finsupp.single 0 1, add_left_injective _⟩ := by
          have : ¬ c' + 1 ≤ M := by omega
          simp [lexSeg, M, this]
        rw [hdef]
        have hdisj : Disjoint
            ((monomialExpFinset n' (d' + 1)).map ⟨Finsupp.cons 0, Finsupp.cons_right_injective 0⟩)
            ((lexSeg (n' + 1) d' (c' + 1 - M)).map
              ⟨fun w ↦ w + Finsupp.single 0 1, add_left_injective _⟩) :=
          disjoint_left.mpr fun z hz0 hz1 ↦ by
            obtain ⟨u, _, rfl⟩ := mem_map.mp hz0
            obtain ⟨w, _, heq⟩ := mem_map.mp hz1
            have h0 := congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f 0) heq
            simp at h0
        refine ⟨fun x hx ↦ ?_, ?_, fun x hx y hy hxy ↦ ?_⟩
        · rcases mem_union.mp hx with hx0 | hx1
          · obtain ⟨u, hu, rfl⟩ := mem_map.mp hx0
            rw [mem_monomialExpFinset]; change (Finsupp.cons 0 u).degree = d' + 1
            rw [degree_cons, zero_add, mem_monomialExpFinset.mp hu]
          · obtain ⟨w, hw, rfl⟩ := mem_map.mp hx1
            rw [mem_monomialExpFinset]; change (w + Finsupp.single 0 1).degree = d' + 1
            rw [map_add, mem_monomialExpFinset.mp (hsub hw), Finsupp.degree_single]
        · rw [card_union_of_disjoint hdisj, card_map, card_monomialExpFinset, card_map, hcard]
          change M + (c' + 1 - M) = c' + 1; omega
        · rcases Nat.eq_zero_or_pos (x 0) with hx0 | hx0_pos
          · refine mem_union_left _ (mem_map.mpr ⟨x.tail, ?_, ?_⟩)
            · rw [mem_monomialExpFinset] at hx ⊢
              have hd0 : x.degree = x 0 + x.tail.degree := by
                conv_lhs => rw [← Finsupp.cons_tail x]; exact degree_cons x.tail
              omega
            · change Finsupp.cons 0 x.tail = x; rw [← hx0, Finsupp.cons_tail]
          · refine mem_union_right _ ?_
            have hy1 := (mem_union.mp hy).resolve_left fun hy0 ↦ by
              obtain ⟨v, _, rfl⟩ := mem_map.mp hy0
              rcases eq_or_lt_of_le hxy with heq | hlt
              · have := congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f 0) (ofLex.injective heq)
                simp at this; omega
              · rcases Finsupp.Lex.lt_iff.mp hlt with ⟨i, hlt_eq, hlt_i⟩
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                · simp at hlt_i
                · have h0 : x 0 = (Finsupp.cons 0 v) 0 := hlt_eq 0 (Fin.succ_pos j)
                  simp at h0; omega
            obtain ⟨w, hw, rfl⟩ := mem_map.mp hy1
            let x' := x - Finsupp.single 0 1
            have hx_eq : x' + Finsupp.single 0 1 = x := tsub_add_single_of_le hx0_pos
            have hx'M : x' ∈ monomialExpFinset (n' + 1) d' := by
              have hd0 := congrArg Finsupp.degree hx_eq
              rw [map_add, Finsupp.degree_single, mem_monomialExpFinset.mp hx] at hd0
              rw [mem_monomialExpFinset]; omega
            have hx'_le : toLex x' ≤ toLex w := by
              rw [← hx_eq] at hxy
              exact (add_le_add_iff_right (toLex (Finsupp.single 0 1))).mp hxy
            exact mem_map.mpr ⟨x', hdown x' hx'M w hw hx'_le, hx_eq⟩

/-- The full-size lexicographic segment equals `monomialExpFinset n d`. -/
theorem lexSeg_eq_monomialExpFinset (n d : ℕ) :
    lexSeg n d ((n + d).choose d) = monomialExpFinset n d := by
  obtain ⟨hsub, hcard, _⟩ := lexSeg_props n d ((n + d).choose d) le_rfl
  exact eq_of_subset_of_card_le hsub (by rw [hcard, card_monomialExpFinset])

/-- The intersection of two lexicographic initial segments is the smaller segment. -/
theorem lexSeg_inter_lexSeg (n d c₁ c₂ : ℕ) (hc₁ : c₁ ≤ (n + d).choose d)
    (hc₂ : c₂ ≤ (n + d).choose d) :
    lexSeg n d c₁ ∩ lexSeg n d c₂ = lexSeg n d (min c₁ c₂) := by
  have hmono : ∀ a b, a ≤ b → b ≤ (n + d).choose d → lexSeg n d a ⊆ lexSeg n d b := by
    intro a b hab hb; by_contra hnot; obtain ⟨x, hxa, hxb⟩ := not_subset.mp hnot
    obtain ⟨haM, hac, ha_down⟩ := lexSeg_props n d a (hab.trans hb)
    obtain ⟨hbM, hbc, hb_down⟩ := lexSeg_props n d b hb
    have hsub : lexSeg n d b ⊆ lexSeg n d a := fun y hy ↦ (le_total (toLex y) (toLex x)).elim
      (ha_down y (hbM hy) x hxa) fun hxy ↦ (hxb (hb_down x (haM hxa) y hy hxy)).elim
    have := card_le_card hsub; rw [hac, hbc] at this
    rcases eq_or_lt_of_le hab with rfl | _
    · exact hxb hxa
    · omega
  rcases le_total c₁ c₂ with h | h
  · rw [min_eq_left h, inter_eq_left.mpr (hmono c₁ c₂ h hc₂)]
  · rw [min_eq_right h, inter_eq_right.mpr (hmono c₂ c₁ h hc₁)]

private lemma expDownExt_lexSeg_gt {n' d'' c' : ℕ}
    (hc_lt : c' + 1 < (n' + 1 + (d'' + 2)).choose (d'' + 2))
    (hcM : (n' + (d'' + 2)).choose (d'' + 2) < c' + 1)
    (ih : ∀ n d c, 1 ≤ d → c ≤ (n + d).choose d → n + d = n' + 1 + (d'' + 1) →
      Nat.macaulayUpper d c ≤ (n + (d + 1)).choose (d + 1) ∧
        expDownExt n d (lexSeg n d c) = lexSeg n (d + 1) (Nat.macaulayUpper d c)) :
    Nat.macaulayUpper (d'' + 2) (c' + 1) ≤ (n' + 1 + (d'' + 3)).choose (d'' + 3) ∧
      expDownExt (n' + 1) (d'' + 2) (lexSeg (n' + 1) (d'' + 2) (c' + 1)) =
        lexSeg (n' + 1) (d'' + 3) (Nat.macaulayUpper (d'' + 2) (c' + 1)) := by
  let M := (n' + (d'' + 2)).choose (d'' + 2)
  let M_up := (n' + (d'' + 3)).choose (d'' + 3)
  have hpas : (n' + 1 + (d'' + 2)).choose (d'' + 2) =
      M + (n' + 1 + (d'' + 1)).choose (d'' + 1) := by
    rw [show n' + 1 + (d'' + 2) = (n' + 1 + (d'' + 1)) + 1 by omega, Nat.choose_succ_succ',
      show (n' + 1 + (d'' + 1)).choose (d'' + 2) = M by congr 1; omega, add_comm]
  have hpas_up : (n' + 1 + (d'' + 3)).choose (d'' + 3) =
      M_up + (n' + 1 + (d'' + 2)).choose (d'' + 2) := by
    rw [show n' + 1 + (d'' + 3) = (n' + 1 + (d'' + 2)) + 1 by omega, Nat.choose_succ_succ',
      show (n' + 1 + (d'' + 2)).choose (d'' + 3) = M_up by congr 1; omega, add_comm]
  set r := c' + 1 - M
  have hr_pos : 1 ≤ r := by change M < c' + 1 at hcM; omega
  have hr_lt : r < (n' + 1 + (d'' + 1)).choose (d'' + 1) := by change M < c' + 1 at hcM; omega
  have hr_lt' : r < (n' + d'' + 2).choose (d'' + 1) := by
    rwa [show n' + d'' + 2 = n' + 1 + (d'' + 1) by omega]
  have hup_decomp : Nat.macaulayUpper (d'' + 2) (c' + 1) =
      M_up + Nat.macaulayUpper (d'' + 1) r := by
    rw [show c' + 1 = M + r by change M < c' + 1 at hcM; omega,
      show M = (n' + d'' + 2).choose (d'' + 2) from rfl,
      Nat.macaulayUpper_choose_add (by omega) (by omega) hr_lt']; rfl
  obtain ⟨hub_r, h_eq_r⟩ := ih (n' + 1) (d'' + 1) r (by omega) hr_lt.le rfl
  have hub_pos : 1 ≤ Nat.macaulayUpper (d'' + 1) r :=
    hr_pos.trans (Nat.self_le_macaulayUpper (by omega) r)
  rw [hup_decomp]
  refine ⟨by rw [hpas_up]; exact Nat.add_le_add_left hub_r M_up, ?_⟩
  have hdef_d : lexSeg (n' + 1) (d'' + 2) (c' + 1) =
      (monomialExpFinset n' (d'' + 2)).map ⟨Finsupp.cons 0, Finsupp.cons_right_injective 0⟩ ∪
        (lexSeg (n' + 1) (d'' + 1) r).map
          ⟨fun w ↦ w + Finsupp.single 0 1, add_left_injective _⟩ := by
    have : ¬ c' + 1 ≤ M := by change M < c' + 1 at hcM; omega
    simp [lexSeg, M, r, this]
  have hdef_up : lexSeg (n' + 1) (d'' + 3) (M_up + Nat.macaulayUpper (d'' + 1) r) =
      (monomialExpFinset n' (d'' + 3)).map ⟨Finsupp.cons 0, Finsupp.cons_right_injective 0⟩ ∪
        (lexSeg (n' + 1) (d'' + 2) (Nat.macaulayUpper (d'' + 1) r)).map
          ⟨fun w ↦ w + Finsupp.single 0 1, add_left_injective _⟩ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show M_up + Nat.macaulayUpper (d'' + 1) r ≠ 0 by omega)
    rw [hk]
    simp [lexSeg, M_up, show ¬ (k + 1 ≤ M_up) by omega,
      show k + 1 - M_up = Nat.macaulayUpper (d'' + 1) r by omega]
  rw [hdef_d, hdef_up, ← h_eq_r]
  ext e; simp only [expDownExt, mem_filter, mem_union, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨heM, hall⟩
    rcases Nat.eq_zero_or_pos (e 0) with he0 | he0_pos
    · left
      have hetM : e.tail ∈ monomialExpFinset n' (d'' + 3) := by
        rw [mem_monomialExpFinset]
        have hd0 : e.degree = e 0 + e.tail.degree := by
          conv_lhs => rw [← Finsupp.cons_tail e]; exact degree_cons e.tail
        have := mem_monomialExpFinset.mp heM; omega
      exact ⟨e.tail, hetM, by rw [← he0, Finsupp.cons_tail]⟩
    · right
      let w := e - Finsupp.single 0 1
      have hw_eq : w + Finsupp.single 0 1 = e := tsub_add_single_of_le he0_pos
      have hwM : w ∈ monomialExpFinset (n' + 1) (d'' + 2) := by
        have hd0 := congrArg Finsupp.degree hw_eq
        rw [map_add, Finsupp.degree_single, mem_monomialExpFinset.mp heM] at hd0
        rw [mem_monomialExpFinset]; omega
      refine ⟨w, ⟨hwM, fun j hj ↦ ?_⟩, hw_eq⟩
      have hej : 1 ≤ e j := by
        have happ := congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f j) hw_eq.symm
        simp only [add_apply] at happ; omega
      have hshift : (w - Finsupp.single j 1) + Finsupp.single 0 1 = e - Finsupp.single j 1 := by
        ext i
        have hi_eq := congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f i) hw_eq.symm
        simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hi_eq ⊢
        by_cases hi0 : i = 0 <;> by_cases hij : i = j <;> subst_vars
        · simp only [↓reduceIte] at hi_eq ⊢; omega
        · simp only [↓reduceIte, hij] at hi_eq ⊢; omega
        · simp only [hi0, ↓reduceIte] at hi_eq ⊢; omega
        · simp only [hi0, hij, ↓reduceIte] at hi_eq ⊢; omega
      rcases hall j hej with ⟨_, _, hu_eq⟩ | ⟨z, hz, hz_eq⟩
      · have h0 := congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f 0) (hshift.trans hu_eq.symm)
        simp at h0
      · exact (add_left_injective _ (hz_eq.trans hshift.symm)) ▸ hz
  · rintro (⟨u, huM, rfl⟩ | ⟨w, ⟨hwM, hall⟩, rfl⟩)
    · refine ⟨?_, fun j hj ↦ Fin.cases (fun h0 ↦ by simp at h0) (fun j' hj' ↦ ?_) j hj⟩
      · rw [mem_monomialExpFinset, degree_cons, zero_add, mem_monomialExpFinset.mp huM]
      · refine Or.inl ⟨u - Finsupp.single j' 1, ?_, ?_⟩
        · rw [mem_monomialExpFinset]
          have hd0 := congrArg Finsupp.degree (tsub_add_single_of_le (show 1 ≤ u j' from hj'))
          rw [map_add, Finsupp.degree_single, mem_monomialExpFinset.mp huM] at hd0; omega
        · ext k; refine Fin.cases (by simp) (fun k' ↦ ?_) k; simp [Finsupp.single_apply]
    · refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [mem_monomialExpFinset, map_add, mem_monomialExpFinset.mp hwM, Finsupp.degree_single]
      · by_cases hj0 : j = 0
        · subst hj0
          have hsub0 : w + Finsupp.single 0 1 - Finsupp.single 0 1 = w := by ext; simp
          rw [hsub0]
          rcases Nat.eq_zero_or_pos (w 0) with hw0 | hw0_pos
          · have hwtM : w.tail ∈ monomialExpFinset n' (d'' + 2) := by
              rw [mem_monomialExpFinset]
              have hd0 : w.degree = w 0 + w.tail.degree := by
                conv_lhs => rw [← Finsupp.cons_tail w]; exact degree_cons w.tail
              have := mem_monomialExpFinset.mp hwM; omega
            exact Or.inl ⟨w.tail, hwtM, by rw [← hw0, Finsupp.cons_tail]⟩
          · exact Or.inr ⟨w - Finsupp.single 0 1, hall 0 hw0_pos, tsub_add_single_of_le hw0_pos⟩
        · have hwj : 1 ≤ w j := by
            change 1 ≤ w j + (Finsupp.single 0 1 : Fin (n' + 2) →₀ ℕ) j at hj
            rwa [Finsupp.single_eq_of_ne hj0, add_zero] at hj
          refine Or.inr ⟨w - Finsupp.single j 1, hall j hwj, ?_⟩
          ext i; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hi0 : i = 0 <;> by_cases hij : i = j <;> subst_vars
          · exact False.elim (hj0 rfl)
          · simp [hij]
          · simp only [hi0, ↓reduceIte]; omega
          · simp [hi0, hij]

/-- Exact Macaulay growth on lexicographic segments: for `1 ≤ d` and `c ≤ (n + d).choose d`,
`Nat.macaulayUpper d c ≤ (n + (d + 1)).choose (d + 1)` and the downward-shadow extension of
`lexSeg n d c` equals `lexSeg n (d + 1) (Nat.macaulayUpper d c)`. -/
theorem expDownExt_lexSeg (n d c : ℕ) (hd : 1 ≤ d) (hc : c ≤ (n + d).choose d) :
    Nat.macaulayUpper d c ≤ (n + (d + 1)).choose (d + 1) ∧
      expDownExt n d (lexSeg n d c) = lexSeg n (d + 1) (Nat.macaulayUpper d c) := by
  induction hnd : n + d generalizing n d c with
  | zero => omega
  | succ S ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · rw [Nat.macaulayUpper_zero_right]
      refine ⟨Nat.zero_le _, ?_⟩; simp only [lexSeg]
      ext e; simp only [expDownExt, mem_filter, notMem_empty, iff_false, not_and, not_forall]
      intro he; rw [mem_monomialExpFinset] at he
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr (fun h ↦ by simp [h] at he : e ≠ 0)
      exact ⟨j, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj), id⟩
    rcases eq_or_lt_of_le hc with rfl | hc_lt
    · rw [Nat.macaulayUpper_choose hd (by omega), show n + d + 1 = n + (d + 1) by omega]
      refine ⟨le_rfl, ?_⟩; rw [lexSeg_eq_monomialExpFinset, lexSeg_eq_monomialExpFinset]
      ext e; simp only [expDownExt, mem_filter, mem_monomialExpFinset, and_iff_left_iff_imp]
      intro he j hj
      have hdeg := congrArg Finsupp.degree (tsub_add_single_of_le hj)
      rw [map_add, Finsupp.degree_single, he] at hdeg; omega
    rcases n with _ | n'
    · simp at hc_lt; omega
    rcases d with _ | d'
    · omega
    rcases c with _ | c'
    · omega
    let M := (n' + (d' + 1)).choose (d' + 1)
    let M_up := (n' + (d' + 2)).choose (d' + 2)
    have hpas : (n' + 1 + (d' + 1)).choose (d' + 1) = M + (n' + 1 + d').choose d' := by
      rw [show n' + 1 + (d' + 1) = (n' + 1 + d') + 1 by omega, Nat.choose_succ_succ',
        show (n' + 1 + d').choose (d' + 1) = M by congr 1; omega, add_comm]
    have hpas_up : (n' + 1 + (d' + 2)).choose (d' + 2) =
        M_up + (n' + 1 + (d' + 1)).choose (d' + 1) := by
      rw [show n' + 1 + (d' + 2) = (n' + 1 + (d' + 1)) + 1 by omega, Nat.choose_succ_succ',
        show (n' + 1 + (d' + 1)).choose (d' + 2) = M_up by congr 1; omega, add_comm]
    by_cases hcM : c' + 1 ≤ M
    · obtain ⟨hub_le, h_eq⟩ := ih n' (d' + 1) (c' + 1) (by omega) hcM (by omega)
      change Nat.macaulayUpper (d' + 1) (c' + 1) ≤ M_up at hub_le
      refine ⟨hub_le.trans
        (by rw [show d' + 1 + 1 = d' + 2 from rfl, hpas_up]; exact Nat.le_add_right _ _), ?_⟩
      have hdef_d : lexSeg (n' + 1) (d' + 1) (c' + 1) =
          (lexSeg n' (d' + 1) (c' + 1)).map ⟨Finsupp.cons 0, Finsupp.cons_right_injective 0⟩ := by
        simp [lexSeg, M, hcM]
      have hdef_up : lexSeg (n' + 1) (d' + 2) (Nat.macaulayUpper (d' + 1) (c' + 1)) =
          (lexSeg n' (d' + 2) (Nat.macaulayUpper (d' + 1) (c' + 1))).map
            ⟨Finsupp.cons 0, Finsupp.cons_right_injective 0⟩ := by
        rcases Nat.eq_zero_or_pos (Nat.macaulayUpper (d' + 1) (c' + 1)) with hu0 | hupos
        · rw [hu0]; simp
        · obtain ⟨u', hu'⟩ := Nat.exists_eq_succ_of_ne_zero hupos.ne'
          rw [hu']; simp [lexSeg, M_up, hu' ▸ hub_le]
      rw [hdef_d, hdef_up, ← h_eq]
      ext e; simp only [expDownExt, mem_filter, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨heM, hall⟩
        have he0 : e 0 = 0 := by
          by_contra hne0
          have he_deg : e 0 + e.tail.degree = d' + 2 := by
            rw [← degree_cons, Finsupp.cons_tail, mem_monomialExpFinset.mp heM]
          by_cases he02 : 2 ≤ e 0
          · obtain ⟨_, _, hu⟩ := hall 0 (by omega)
            have h0 := congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f 0) hu; simp at h0; omega
          · have he01 : e 0 = 1 := by omega
            obtain ⟨j', hj'⟩ := Finsupp.support_nonempty_iff.mpr
              (fun h0 ↦ by simp [h0] at he_deg; omega : e.tail ≠ 0)
            have hej' : 1 ≤ e j'.succ := by
              change 1 ≤ e.tail j'; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj')
            obtain ⟨_, _, hu⟩ := hall j'.succ hej'
            have h0 := congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f 0) hu; simp [he01] at h0
        have hetM : e.tail ∈ monomialExpFinset n' (d' + 2) := by
          rw [mem_monomialExpFinset]
          have hd0 : e.degree = e 0 + e.tail.degree := by
            conv_lhs => rw [← Finsupp.cons_tail e]; exact degree_cons e.tail
          have := mem_monomialExpFinset.mp heM; omega
        refine ⟨e.tail, ⟨hetM, fun j' hj' ↦ ?_⟩, by rw [← he0, Finsupp.cons_tail]⟩
        obtain ⟨u, hu, hu_eq⟩ := hall j'.succ hj'
        have htail_eq : e.tail - Finsupp.single j' 1 = u := by
          ext k; have hk := congrArg (fun f : Fin (n' + 2) →₀ ℕ ↦ f k.succ) hu_eq.symm
          simpa [Finsupp.tail_apply, Finsupp.single_apply] using hk
        exact htail_eq.symm ▸ hu
      · rintro ⟨u, ⟨huM, hall⟩, rfl⟩
        refine ⟨?_, fun j hj ↦ Fin.cases (fun h0 ↦ by simp at h0) (fun j' hj' ↦ ?_) j hj⟩
        · rw [mem_monomialExpFinset, degree_cons, zero_add, mem_monomialExpFinset.mp huM]
        · refine ⟨u - Finsupp.single j' 1, hall j' hj', ?_⟩
          ext k; refine Fin.cases (by simp) (fun k' ↦ ?_) k; simp [Finsupp.single_apply]
    · push Not at hcM
      rcases d' with _ | d''
      · have hr_lt : c' + 1 - M < (n' + 1 + 0).choose 0 := by omega
        simp at hr_lt; omega
      · exact expDownExt_lexSeg_gt hc_lt hcM fun n₁ d₁ c₁ hd₁ hc₁ _ ↦
          ih n₁ d₁ c₁ hd₁ hc₁ (by omega)

end MvPolynomial
