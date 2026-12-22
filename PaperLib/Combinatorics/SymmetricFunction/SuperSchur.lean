module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy

import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Basic

/-!
# Supersymmetric Schur Specialization and the Berele–Regev Hook Kernel Theorem

Given integers $k, l \in \mathbb{N}$ and a commutative ring $R$, the **supersymmetric
specialization**
\[
  \Phi_{k,l} : \Lambda_R \longrightarrow R[x_0, \dots, x_{k-1}, y_0, \dots, y_{l-1}]
\]
(`TauCeti.SymmetricFunction.superSpec R k l`) is the plethystic difference of the finite-alphabet
specializations to $x_0, \dots, x_{k-1}$ and $y_0, \dots, y_{l-1}$, uniquely characterized on power
sums by $\Phi_{k,l}(p_n) = \sum_{i=0}^{k-1} x_i^n - \sum_{j=0}^{l-1} y_j^n$ for $n \ge 1$. On
Schur functions it evaluates to the **hook Schur polynomials** (Berele–Regev 1987)
\[
  \Phi_{k,l}(s_\lambda)
  = \sum_{\mu \subseteq \lambda} (-1)^{|\lambda| - |\mu|} \,
      s_\mu(x_0, \dots, x_{k-1}) \, s_{\lambda'/\mu'}(y_0, \dots, y_{l-1}).
\]
A Young diagram $\mu$ satisfies the **$(k, l)$-hook condition** (`YoungDiagram.InHook k l μ`) if
$(k, l) \notin \mu$, equivalently $\mu_k \le l$, $\mu'_l \le k$, or $((l+1)^{k+1}) \not\subseteq
\mu$. This module proves the full Berele–Regev hook vanishing, triangularity, linear independence,
and kernel characterization theorems over every commutative ring $R$:

1. **Hook diagrams, rectangular partitions, and leading super-weights**: `YoungDiagram.InHook`,
   its row-length, column-length, rectangular-containment, and transpose characterizations,
   `YoungDiagram.rectanglePartition`, and `YoungDiagram.superWeight`, which is injective on
   $(k, l)$-hook diagrams and preserves total degree.
2. **Supersymmetric specialization**: `TauCeti.SymmetricFunction.superSpec`, power-sum,
   homogeneous, elementary, and hook-Schur expansion formulas, and degree preservation.
3. **Berele–Regev vanishing**: $\Phi_{k,l}(s_\lambda) = 0$ whenever $\lambda$ violates the
   $(k, l)$-hook condition.
4. **Leading monomials, triangularity, linear independence, and kernel characterization**: for
   every $(k, l)$-hook partition $\lambda \vdash n$, the monomial
   $x^{\mathrm{superWeight}(\lambda)}$ is the unique highest monomial in $\Phi_{k,l}(s_\lambda)$
   under a total monomial order with unit coefficient $(-1)^{n - \sum_{i < k} \lambda_i}$.
   Consequently, the hook Schur polynomials $\{\Phi_{k,l}(s_\lambda) \mid (k, l) \notin \lambda\}$
   are $R$-linearly independent in each degree and across all degrees, and $\ker(\Phi_{k,l})$ is
   spanned over $R$ by $\{s_\lambda \mid ((l+1)^{k+1}) \subseteq \lambda\}$.

## Main declarations

- `YoungDiagram.InHook`, `YoungDiagram.inHook_def`, `YoungDiagram.inHook_iff`,
  `YoungDiagram.instDecidableInHook`, `YoungDiagram.inHook_iff_rowLen_le`,
  `YoungDiagram.inHook_iff_colLen_le`, `YoungDiagram.rectangle_succ_le_iff`,
  `YoungDiagram.inHook_iff_not_rectangle_le`, `YoungDiagram.inHook_transpose`,
  `YoungDiagram.inHook_of_le`, `YoungDiagram.inHook_bot`
- `YoungDiagram.rectanglePartition`, `YoungDiagram.rectanglePartition_def`,
  `YoungDiagram.ofPartition_rectanglePartition`, `YoungDiagram.rectanglePartition_parts`,
  `YoungDiagram.rectanglePartition_parts_zero_right`
- `YoungDiagram.superWeight`, `YoungDiagram.superWeight_def`, `YoungDiagram.superWeight_inl`,
  `YoungDiagram.superWeight_inr`, `YoungDiagram.degree_superWeight_of_inHook`,
  `YoungDiagram.eq_of_superWeight_eq`, `YoungDiagram.injOn_superWeight`
- `TauCeti.SymmetricFunction.superSpec`, `TauCeti.SymmetricFunction.superSpec_def`,
  `TauCeti.SymmetricFunction.superSpec_of_stablePsum`,
  `TauCeti.SymmetricFunction.superSpec_of_stablePsum_eq_sum`,
  `TauCeti.SymmetricFunction.superSpec_of_stableHsymm`,
  `TauCeti.SymmetricFunction.superSpec_of_stableEsymm`,
  `TauCeti.SymmetricFunction.superSpec_of_stableSchur`,
  `TauCeti.SymmetricFunction.superSpec_of_stableSchur_hom`,
  `TauCeti.SymmetricFunction.superSpec_of_hom`
- `TauCeti.SymmetricFunction.superSpec_of_stableSchur_eq_zero_of_not_inHook`,
  `TauCeti.SymmetricFunction.coeff_superSpec_of_stableSchur_superWeight`,
  `TauCeti.SymmetricFunction.superSpec_of_stableSchur_ne_zero_of_inHook`,
  `TauCeti.SymmetricFunction.superSpec_of_stableSchur_eq_zero_iff`
- `TauCeti.SymmetricFunction.linearIndependent_superSpec_stableSchur_inHook`,
  `TauCeti.SymmetricFunction.linearIndependent_superSpec_stableSchur_inHook_graded`,
  `TauCeti.SymmetricFunction.mem_ker_superSpec_iff`,
  `TauCeti.SymmetricFunction.ker_superSpec_eq_span_stableSchur`
- `TauCeti.SymmetricFunction.superSpec_int_one_one_rectanglePartition_two_two`,
  `TauCeti.SymmetricFunction.superSpec_int_two_one_rectanglePartition_two_three_ne_zero`,
  `TauCeti.SymmetricFunction.superSpec_int_two_one_rectanglePartition_three_two`

## References

- A. Berele and A. Regev, *Hook Young diagrams with applications to combinatorics and to
  representations of Lie superalgebras*, Adv. Math. 64 (1987), 118–175.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press (1995),
  Chapter I, §3, Ex. 23.
* Allan Berele, *Integrality and Specialized Symmetric Functions*, arXiv:2508.08018 (2025)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. The $(k, l)$-hook condition, rectangular partitions, and super-weights -/

namespace YoungDiagram

/-- **The $(k, l)$-hook condition** on a Young diagram $\mu$: the cell $(k, l)$ does not lie in
$\mu$ (so $\mu$ is contained in the $(k, l)$-hook region $H(k, l)$). -/
def InHook (k l : ℕ) (μ : YoungDiagram) : Prop := (k, l) ∉ μ

/-- Definitional expansion of `YoungDiagram.InHook`. -/
theorem inHook_def (k l : ℕ) (μ : YoungDiagram) : μ.InHook k l ↔ (k, l) ∉ μ := Iff.rfl

/-- Characterization of `YoungDiagram.InHook`: a diagram lies in the $(k, l)$-hook iff
$(k, l) \notin \mu$. -/
@[simp, grind =]
theorem inHook_iff {k l : ℕ} {μ : YoungDiagram} : μ.InHook k l ↔ (k, l) ∉ μ := Iff.rfl

/-- Decidability of the $(k, l)$-hook condition `YoungDiagram.InHook`. -/
instance instDecidableInHook (k l : ℕ) (μ : YoungDiagram) : Decidable (μ.InHook k l) :=
  inferInstanceAs (Decidable ((k, l) ∉ μ))

/-- A Young diagram lies in the $(k, l)$-hook if and only if its $k$-th row has length at most
$l$. -/
theorem inHook_iff_rowLen_le {k l : ℕ} {μ : YoungDiagram} : μ.InHook k l ↔ μ.rowLen k ≤ l := by
  rw [inHook_iff, mem_iff_lt_rowLen, not_lt]

/-- A Young diagram lies in the $(k, l)$-hook if and only if its $l$-th column has height at most
$k$. -/
theorem inHook_iff_colLen_le {k l : ℕ} {μ : YoungDiagram} : μ.InHook k l ↔ μ.colLen l ≤ k := by
  rw [inHook_iff, mem_iff_lt_colLen, not_lt]

/-- A Young diagram contains the $(k + 1) \times (l + 1)$ rectangle if and only if it contains the
corner cell $(k, l)$. -/
theorem rectangle_succ_le_iff {k l : ℕ} {μ : YoungDiagram} :
    rect (k + 1) (l + 1) ≤ μ ↔ (k, l) ∈ μ := by
  refine ⟨fun h ↦ h (mem_rect.mpr ⟨Nat.lt_succ_self k, Nat.lt_succ_self l⟩),
    fun h ⟨i, j⟩ hc ↦ ?_⟩
  obtain ⟨hi, hj⟩ := mem_rect.mp hc
  exact μ.up_left_mem (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) h

/-- A Young diagram lies in the $(k, l)$-hook if and only if it does not contain the
$(k + 1) \times (l + 1)$ rectangle. -/
theorem inHook_iff_not_rectangle_le {k l : ℕ} {μ : YoungDiagram} :
    μ.InHook k l ↔ ¬ rect (k + 1) (l + 1) ≤ μ := by
  rw [inHook_iff, rectangle_succ_le_iff]

/-- Transposition swaps the parameters $(k, l)$ of the hook condition. -/
theorem inHook_transpose {k l : ℕ} {μ : YoungDiagram} : μ.transpose.InHook l k ↔ μ.InHook k l := by
  rw [inHook_iff, inHook_iff, mem_transpose]; rfl

/-- The $(k, l)$-hook condition is downward closed under diagram inclusion. -/
theorem inHook_of_le {k l : ℕ} {μ ν : YoungDiagram} (h : μ ≤ ν) (hν : ν.InHook k l) :
    μ.InHook k l :=
  fun hmem ↦ hν (h hmem)

/-- The empty Young diagram lies in every $(k, l)$-hook. -/
theorem inHook_bot (k l : ℕ) : (⊥ : YoungDiagram).InHook k l := by simp

/-- **The rectangular partition** $(d^r) \vdash r d$ whose Young diagram is
`YoungDiagram.rect r d`. -/
def rectanglePartition (r d : ℕ) : (r * d).Partition :=
  (rect r d).toPartition (card_rect r d)

/-- Definitional expansion of `YoungDiagram.rectanglePartition`. -/
theorem rectanglePartition_def (r d : ℕ) :
    rectanglePartition r d = (rect r d).toPartition (card_rect r d) := (rfl)

/-- The Young diagram of the rectangular partition $(d^r)$ is `YoungDiagram.rect r d`. -/
@[simp, grind =]
theorem ofPartition_rectanglePartition (r d : ℕ) :
    ofPartition (rectanglePartition r d) = rect r d :=
  ofPartition_toPartition (card_rect r d)

/-- For positive width $d > 0$, the parts of the rectangular partition $(d^r)$ are $r$ copies of
$d$. -/
theorem rectanglePartition_parts {r d : ℕ} (hd : 0 < d) :
    (rectanglePartition r d).parts = Multiset.replicate r d := by
  rw [rectanglePartition_def, toPartition_parts, coe_rowLens, colLen_rect, ite_eq_left hd]
  have hmap : (Finset.range r).val.map (rect r d).rowLen =
      (Finset.range r).val.map (fun _ ↦ d) :=
    Multiset.map_congr rfl fun i hi ↦ by
      rw [rowLen_rect, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h]
  rw [hmap, Multiset.map_const', ← Finset.card_def, Finset.card_range]

/-- At width $d = 0$, `YoungDiagram.rectanglePartition r 0` has empty multiset of parts. -/
theorem rectanglePartition_parts_zero_right (r : ℕ) :
    (rectanglePartition r 0).parts = 0 := by
  have h0 : r * 0 = 0 := Nat.mul_zero r
  have hp : (rectanglePartition r 0).parts.sum = 0 :=
    (rectanglePartition r 0).parts_sum.trans h0
  rw [Multiset.sum_eq_zero_iff] at hp
  exact Multiset.eq_zero_of_forall_notMem fun x hx ↦
    (Nat.ne_of_gt ((rectanglePartition r 0).parts_pos hx)) (hp x hx)

/-- **The leading super-weight** of a Young diagram $\mu$ relative to a $(k, l)$-alphabet: on
the $x$-variables it records the first $k$ row lengths $\mu_i$ ($i < k$), and on the $y$-variables
it records the truncated column excesses $\max(\mu'_j - k, 0)$ ($j < l$). -/
noncomputable def superWeight (k l : ℕ) (μ : YoungDiagram) : (Fin k ⊕ Fin l) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun i : Fin k ↦ μ.rowLen i) (fun j : Fin l ↦ μ.colLen j - k))

/-- Definitional expansion of `YoungDiagram.superWeight`. -/
theorem superWeight_def (k l : ℕ) (μ : YoungDiagram) :
    μ.superWeight k l =
      Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun i : Fin k ↦ μ.rowLen i) (fun j : Fin l ↦ μ.colLen j - k)) := (rfl)

/-- On $x$-variables, `YoungDiagram.superWeight k l μ` evaluates to the row length $\mu_i$. -/
@[simp, grind =]
theorem superWeight_inl (k l : ℕ) (μ : YoungDiagram) (i : Fin k) :
    μ.superWeight k l (Sum.inl i) = μ.rowLen i := (rfl)

/-- On $y$-variables, `YoungDiagram.superWeight k l μ` evaluates to the column excess
$\max(\mu'_j - k, 0)$. -/
@[simp, grind =]
theorem superWeight_inr (k l : ℕ) (μ : YoungDiagram) (j : Fin l) :
    μ.superWeight k l (Sum.inr j) = μ.colLen j - k := (rfl)

/-- For a diagram in the $(k, l)$-hook, the total degree of `YoungDiagram.superWeight k l μ` equals
the number of cells of $\mu$. -/
theorem degree_superWeight_of_inHook {k l : ℕ} {μ : YoungDiagram} (h : μ.InHook k l) :
    (μ.superWeight k l).degree = μ.card := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp only [superWeight_inl, superWeight_inr,
    Fin.sum_univ_eq_sum_range (fun i ↦ μ.rowLen i),
    Fin.sum_univ_eq_sum_range (fun j ↦ μ.colLen j - k),
    sum_range_rowLen_eq_card_filter_fst]
  have htail : ∑ j ∈ Finset.range l, (μ.colLen j - k) =
      (μ.cells.filter fun c ↦ ¬ c.1 < k).card := by
    have hmap : ∀ c ∈ μ.cells.filter (fun c ↦ ¬ c.1 < k), c.2 ∈ Finset.range l := by
      intro c hc
      rw [Finset.mem_filter, mem_cells, not_lt] at hc
      rw [Finset.mem_range]
      by_contra hge
      exact h (μ.up_left_mem hc.2 (not_lt.mp hge) hc.1)
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Nat.card_Ico k (μ.colLen j)]
    refine Finset.card_bij (fun i _ ↦ (i, j)) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      simp only [Finset.mem_filter, mem_cells, not_lt]
      exact ⟨⟨μ.mem_iff_lt_colLen.mpr hi.2, hi.1⟩, trivial⟩
    · intro i₁ _ i₂ _ heq
      exact congrArg Prod.fst heq
    · intro c hc
      rcases c with ⟨i, j'⟩
      simp only [Finset.mem_filter, mem_cells, not_lt] at hc
      rcases hc with ⟨⟨hmem, hki⟩, rfl⟩
      exact ⟨i, Finset.mem_Ico.mpr ⟨hki, μ.mem_iff_lt_colLen.mp hmem⟩, rfl⟩
  rw [htail, Finset.card_filter_add_card_filter_not]

/-- **Injectivity of `YoungDiagram.superWeight` on $(k, l)$-hook diagrams**: two diagrams in
$H(k, l)$ with equal super-weights are equal. -/
theorem eq_of_superWeight_eq {k l : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.InHook k l) (hν : ν.InHook k l) (h : μ.superWeight k l = ν.superWeight k l) :
    μ = ν := by
  ext ⟨i, j⟩
  simp only [mem_cells]
  by_cases hi : i < k
  · have hrow : μ.rowLen i = ν.rowLen i := by
      have := DFunLike.congr_fun h (Sum.inl ⟨i, hi⟩)
      simpa only [superWeight_inl] using this
    rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, hrow]
  · have hki : k ≤ i := not_lt.mp hi
    by_cases hj : j < l
    · have hcol : μ.colLen j - k = ν.colLen j - k := by
        have := DFunLike.congr_fun h (Sum.inr ⟨j, hj⟩)
        simpa only [superWeight_inr] using this
      rw [mem_iff_lt_colLen, mem_iff_lt_colLen]
      omega
    · have hlj : l ≤ j := not_lt.mp hj
      exact iff_of_false (fun hm ↦ hμ (μ.up_left_mem hki hlj hm))
        (fun hm ↦ hν (ν.up_left_mem hki hlj hm))

/-- `YoungDiagram.superWeight k l` is injective on the set of $(k, l)$-hook Young diagrams. -/
theorem injOn_superWeight (k l : ℕ) :
    Set.InjOn (superWeight k l) {μ : YoungDiagram | μ.InHook k l} :=
  fun _ hμ _ hν h ↦ eq_of_superWeight_eq hμ hν h

end YoungDiagram

/-! ### 2. Supersymmetric specialization and hook Schur polynomials -/

namespace TauCeti.SymmetricFunction

open Finset MvPolynomial
open YoungDiagram (ofPartition card_ofPartition)

section SuperSpecDef

/-- **Supersymmetric specialization**
$\Phi_{k,l} : \Lambda_R \to R[x_0, \dots, x_{k-1}, y_0, \dots, y_{l-1}]$, defined as the
plethystic difference of the finite-alphabet specializations to `Fin k` and `Fin l`. -/
noncomputable def superSpec (R : Type*) [CommRing R] (k l : ℕ) :
    SymmetricFunction R →ₐ[R] MvPolynomial (Fin k ⊕ Fin l) R :=
  plethysmSub
    ((MvPolynomial.rename Sum.inl).comp (specialization R k))
    ((MvPolynomial.rename Sum.inr).comp (specialization R l))

/-- Definitional expansion of `TauCeti.SymmetricFunction.superSpec`. -/
theorem superSpec_def (R : Type*) [CommRing R] (k l : ℕ) :
    superSpec R k l =
      plethysmSub
        ((MvPolynomial.rename Sum.inl).comp (specialization R k))
        ((MvPolynomial.rename Sum.inr).comp (specialization R l)) := (rfl)

/-- On power sums $p_n$ ($n \ne 0$), `superSpec R k l` evaluates to the supersymmetric power sum
$p_n(x) - p_n(y)$. -/
@[simp, grind =]
theorem superSpec_of_stablePsum (R : Type*) [CommRing R] (k l : ℕ) {n : ℕ} (hn : n ≠ 0) :
    superSpec R k l (DirectSum.of _ n (stablePsum R hn)) =
      MvPolynomial.rename Sum.inl (MvPolynomial.psum (Fin k) R n) -
        MvPolynomial.rename Sum.inr (MvPolynomial.psum (Fin l) R n) := by
  rw [superSpec_def, plethysmSub_of_stablePsum, AlgHom.comp_apply, AlgHom.comp_apply,
    specialization_of, specialization_of, coe_stableSymmetricProj_stablePsum,
    coe_stableSymmetricProj_stablePsum]

/-- Explicit variable-sum formula for `superSpec R k l` on power sums $p_n$ ($n \ne 0$):
$\Phi_{k,l}(p_n) = \sum_{i < k} x_i^n - \sum_{j < l} y_j^n$. -/
theorem superSpec_of_stablePsum_eq_sum (R : Type*) [CommRing R] (k l : ℕ) {n : ℕ} (hn : n ≠ 0) :
    superSpec R k l (DirectSum.of _ n (stablePsum R hn)) =
      (∑ i : Fin k, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin k ⊕ Fin l) R) ^ n) -
        ∑ j : Fin l, (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin k ⊕ Fin l) R) ^ n := by
  rw [superSpec_of_stablePsum, MvPolynomial.psum, MvPolynomial.psum, map_sum, map_sum]
  simp only [map_pow, MvPolynomial.rename_X]

/-- Action of `superSpec R k l` on complete homogeneous symmetric functions $h_n$:
$\Phi_{k,l}(h_n) = \sum_{a + b = n} (-1)^b h_a(x) e_b(y)$. -/
theorem superSpec_of_stableHsymm (R : Type*) [CommRing R] (k l n : ℕ) :
    superSpec R k l (DirectSum.of _ n (stableHsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        (-1 : R) ^ p.2 •
          (MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin k) R p.1) *
            MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin l) R p.2)) := by
  rw [superSpec_def, plethysmSub_of_stableHsymm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, specialization_of, specialization_of,
    coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stableEsymm]

/-- Action of `superSpec R k l` on elementary symmetric functions $e_n$:
$\Phi_{k,l}(e_n) = \sum_{a + b = n} (-1)^b e_a(x) h_b(y)$. -/
theorem superSpec_of_stableEsymm (R : Type*) [CommRing R] (k l n : ℕ) :
    superSpec R k l (DirectSum.of _ n (stableEsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        (-1 : R) ^ p.2 •
          (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) R p.1) *
            MvPolynomial.rename Sum.inr (MvPolynomial.hsymm (Fin l) R p.2)) := by
  rw [superSpec_def, plethysmSub_of_stableEsymm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, specialization_of, specialization_of,
    coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableHsymm]

/-- **Hook Schur expansion of `superSpec R k l` on $s_\lambda$**:
$\Phi_{k,l}(s_\lambda) = \sum_{\mu \subseteq \lambda} (-1)^{|\lambda| - |\mu|} s_\mu(x)
s_{\lambda'/\mu'}(y)$. -/
theorem superSpec_of_stableSchur (R : Type*) [CommRing R] (k l : ℕ) {n : ℕ} (lam : n.Partition) :
    superSpec R k l (DirectSum.of _ n (stableSchur R lam)) =
      ∑ mu ∈ (YoungDiagram.ofPartition lam).subdiagrams,
        ((-1 : R) ^ ((YoungDiagram.ofPartition lam).card - mu.card)) •
          (MvPolynomial.rename Sum.inl (diagramSchurPoly k R mu) *
            MvPolynomial.rename Sum.inr
              (skewSchurPoly l R mu.transpose (YoungDiagram.ofPartition lam).transpose)) := by
  rw [superSpec_def, plethysmSub_def, plethysmAdd_of_stableSchur]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, HopfAlgebra.antipodeAlgHom_apply,
    antipode_of_stableSkewSchur, map_smul, map_smul,
    mul_smul_comm, specialization_of, coe_stableSymmetricProj_stableSchur,
    schurPoly_fin_shapePartition, specialization_of_stableSkewSchur]

/-- For every partition $\lambda \vdash n$, the hook Schur polynomial $\Phi_{k,l}(s_\lambda)$ is
homogeneous of degree $n$. -/
theorem superSpec_of_stableSchur_hom (R : Type*) [CommRing R] (k l : ℕ) {n : ℕ}
    (lam : n.Partition) :
    (superSpec R k l (DirectSum.of _ n (stableSchur R lam))).IsHomogeneous n := by
  rw [superSpec_of_stableSchur]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun mu hmu ↦ ?_
  have hle : mu.card ≤ n := by
    have hsub : mu.card ≤ (ofPartition lam).card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hmu))
    rwa [card_ofPartition] at hsub
  have hmul : (MvPolynomial.rename Sum.inl (diagramSchurPoly k R mu) *
      MvPolynomial.rename Sum.inr
        (skewSchurPoly l R mu.transpose (ofPartition lam).transpose)).IsHomogeneous
      (mu.card + ((ofPartition lam).transpose.card - mu.transpose.card)) :=
    (isHomogeneous_diagramSchurPoly.rename_isHomogeneous).mul
      (isHomogeneous_skewSchurPoly.rename_isHomogeneous)
  rw [YoungDiagram.card_transpose, YoungDiagram.card_transpose, card_ofPartition,
    Nat.add_sub_of_le hle] at hmul
  exact (MvPolynomial.mem_homogeneousSubmodule n _).mp
    (Submodule.smul_mem _ _ ((MvPolynomial.mem_homogeneousSubmodule n _).mpr hmul))

/-- Every degree-$n$ homogeneous symmetric function maps under `superSpec R k l` to a homogeneous
polynomial of degree $n$. -/
theorem superSpec_of_hom (R : Type*) [CommRing R] (k l : ℕ) {n : ℕ}
    (f : stableSymmetricSubmodule R n) :
    (superSpec R k l (DirectSum.of _ n f)).IsHomogeneous n := by
  have hrepr : f = ∑ lam : n.Partition, (stableSchurBasis R n).repr f lam • stableSchur R lam := by
    conv_lhs => rw [← (stableSchurBasis R n).sum_repr f]
    exact Finset.sum_congr rfl fun lam _ ↦ by rw [stableSchurBasis_apply]
  rw [hrepr, map_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun lam _ ↦ ?_
  rw [DirectSum.of_smul, map_smul]
  exact (MvPolynomial.mem_homogeneousSubmodule n _).mp
    (Submodule.smul_mem _ _
      ((MvPolynomial.mem_homogeneousSubmodule n _).mpr (superSpec_of_stableSchur_hom R k l lam)))

end SuperSpecDef

/-! ### 3. Berele–Regev vanishing theorem -/

section Vanishing

/-- **Berele–Regev vanishing theorem**: if the Young diagram of $\lambda \vdash n$ fails the
$(k, l)$-hook condition (i.e., $(k, l) \in \lambda$), then $\Phi_{k,l}(s_\lambda) = 0$. -/
theorem superSpec_of_stableSchur_eq_zero_of_not_inHook (R : Type*) [CommRing R] {k l n : ℕ}
    {lam : n.Partition} (h : ¬ (YoungDiagram.ofPartition lam).InHook k l) :
    superSpec R k l (DirectSum.of _ n (stableSchur R lam)) = 0 := by
  have hkl : (k, l) ∈ ofPartition lam := not_not.mp h
  rw [superSpec_of_stableSchur]
  refine Finset.sum_eq_zero fun mu _ ↦ ?_
  by_cases h0 : (k, 0) ∈ mu
  · have hlt : k < mu.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h0
    rw [diagramSchurPoly_eq_zero_of_lt_colLen hlt, map_zero, zero_mul, smul_zero]
  · have hemp : IsEmpty (BoundedSkewSSYT l mu.transpose (ofPartition lam).transpose) := by
      refine ⟨fun T ↦ ?_⟩
      have hge : ∀ r ≤ l, r ≤ T.val r k := by
        intro r hr
        induction r with
        | zero => exact Nat.zero_le _
        | succ m ih =>
          have hm_not : (m, k) ∉ mu.transpose := by
            rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk]
            exact fun hmem ↦ h0 (mu.up_left_mem le_rfl (Nat.zero_le m) hmem)
          have hsucc_mem : (m + 1, k) ∈ (ofPartition lam).transpose := by
            rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk]
            exact (ofPartition lam).up_left_mem le_rfl hr hkl
          exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hr)).trans_lt
            (T.val.col_strict (Nat.lt_succ_self m) hm_not hsucc_mem))
      have hmem_sdiff :
          (l, k) ∈ (ofPartition lam).transpose.cells \ mu.transpose.cells := by
        rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
          YoungDiagram.mem_transpose, YoungDiagram.mem_transpose, Prod.swap_prod_mk]
        exact ⟨hkl, fun hm ↦ h0 (mu.up_left_mem le_rfl (Nat.zero_le l) hm)⟩
      have hlt := T.entry_lt hmem_sdiff
      have hle := hge l le_rfl
      omega
    have hzero : skewSchurPoly l R mu.transpose (ofPartition lam).transpose = 0 := by
      rw [skewSchurPoly_eq_sum]
      exact Finset.sum_eq_zero fun T _ ↦ hemp.elim T
    rw [hzero, map_zero, mul_zero, smul_zero]

end Vanishing

/-! ### 4. Row truncation, skew-tableau triangularity, leading term, and kernel -/

section TriangularityAndKernel

/-- Truncation of a Young diagram $\mu$ to its first $k$ rows (`c.1 < k`). -/
private def truncRows (k : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.filter fun c ↦ c.1 < k
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hle hmem
    simp only [Finset.mem_coe, Finset.mem_filter] at hmem ⊢
    exact ⟨μ.isLowerSet hle hmem.1, lt_of_le_of_lt hle.1 hmem.2⟩

private theorem mem_truncRows {k : ℕ} {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ truncRows k μ ↔ (i, j) ∈ μ ∧ i < k := by
  simp only [← YoungDiagram.mem_cells, truncRows, Finset.mem_filter]

private theorem truncRows_le (k : ℕ) (μ : YoungDiagram) : truncRows k μ ≤ μ :=
  fun ⟨_, _⟩ hc ↦ (mem_truncRows.mp hc).1

private theorem colLen_zero_truncRows_le (k : ℕ) (μ : YoungDiagram) :
    (truncRows k μ).colLen 0 ≤ k := by
  by_contra hlt
  have hmem : (k, 0) ∈ truncRows k μ := YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt)
  exact lt_irrefl k (mem_truncRows.mp hmem).2

private theorem rowLen_truncRows (k : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (truncRows k μ).rowLen i = if i < k then μ.rowLen i else 0 := by
  split_ifs with hi
  · refine le_antisymm (YoungDiagram.rowLen_le_of_le (truncRows_le k μ) i)
      (YoungDiagram.le_rowLen_iff_forall_mem.mpr fun j hj ↦
        mem_truncRows.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj, hi⟩)
  · exact Nat.eq_zero_of_not_pos fun hpos ↦
      hi (mem_truncRows.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)).2

private theorem card_truncRows (k : ℕ) (μ : YoungDiagram) :
    (truncRows k μ).card = ∑ i : Fin k, μ.rowLen i := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ μ.rowLen i),
    YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
  rfl

private theorem le_truncRows_of_le_of_colLen_le {k : ℕ} {μ ν : YoungDiagram}
    (hle : ν ≤ μ) (hcol : ν.colLen 0 ≤ k) : ν ≤ truncRows k μ :=
  fun ⟨_, _⟩ hc ↦ mem_truncRows.mpr ⟨hle hc, (YoungDiagram.lt_colLen_zero_of_mem hc).trans_le hcol⟩

private theorem mem_sdiff_transpose_truncRows {k : ℕ} {μ : YoungDiagram} {r c : ℕ} :
    (r, c) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells ↔
      (r, c) ∈ μ.transpose ∧ k ≤ c := by
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    Prod.swap_prod_mk, mem_truncRows]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, not_lt.mp fun hlt ↦ h2 ⟨h1, hlt⟩⟩,
    fun ⟨h1, hkc⟩ ↦ ⟨h1, fun ⟨_, hlt⟩ ↦ not_le_of_gt hlt hkc⟩⟩

private theorem fst_lt_of_mem_sdiff_transpose_truncRows {k l : ℕ} {μ : YoungDiagram}
    (hμ : μ.InHook k l) {r c : ℕ}
    (hc : (r, c) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells) : r < l := by
  obtain ⟨hmem, hkc⟩ := mem_sdiff_transpose_truncRows.mp hc
  rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk] at hmem
  by_contra hge
  exact hμ (μ.up_left_mem hkc (not_lt.mp hge) hmem)

private theorem card_filter_fst_sdiff_transpose_truncRows (k : ℕ) (μ : YoungDiagram) (j : ℕ) :
    ((μ.transpose.cells \ (truncRows k μ).transpose.cells).filter fun p ↦ p.1 = j).card =
      μ.colLen j - k := by
  symm
  rw [← Nat.card_Ico k (μ.colLen j)]
  refine Finset.card_bij (fun c _ ↦ (j, c)) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_Ico] at hc
    rw [Finset.mem_filter, mem_sdiff_transpose_truncRows, YoungDiagram.mem_transpose,
      Prod.swap_prod_mk, YoungDiagram.mem_iff_lt_colLen]
    exact ⟨⟨hc.2, hc.1⟩, rfl⟩
  · intro c₁ _ c₂ _ heq
    exact congrArg Prod.snd heq
  · rintro ⟨r, c⟩ hc
    rw [Finset.mem_filter, mem_sdiff_transpose_truncRows, YoungDiagram.mem_transpose,
      Prod.swap_prod_mk, YoungDiagram.mem_iff_lt_colLen] at hc
    obtain ⟨⟨hlt, hkc⟩, rfl⟩ := hc
    exact ⟨c, Finset.mem_Ico.mpr ⟨hkc, hlt⟩, rfl⟩

/-- The column-excess exponent vector `j ↦ μ.colLen j - k` on `Fin l`. -/
private noncomputable def colTailWeight (k l : ℕ) (μ : YoungDiagram) : Fin l →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin l ↦ μ.colLen j - k

private theorem colTailWeight_apply (k l : ℕ) (μ : YoungDiagram) (j : Fin l) :
    colTailWeight k l μ j = μ.colLen j - k := (rfl)

/-- Every entry in row `r` of a bounded skew tableau of shape `μ' / (truncRows k μ)'` is at least
`r`. -/
private theorem le_entry_skew_truncRows {k l : ℕ} {μ : YoungDiagram}
    (T : BoundedSkewSSYT l (truncRows k μ).transpose μ.transpose) {r c : ℕ}
    (hc : (r, c) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells) : r ≤ T.val r c := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨hmem, hkc⟩ := mem_sdiff_transpose_truncRows.mp hc
    have hprev_mem : (m, c) ∈ μ.transpose := μ.transpose.up_left_mem (Nat.le_succ m) le_rfl hmem
    have hprev_sdiff : (m, c) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells :=
      mem_sdiff_transpose_truncRows.mpr ⟨hprev_mem, hkc⟩
    have hprev_not : (m, c) ∉ (truncRows k μ).transpose := by
      rw [← YoungDiagram.mem_cells]; exact (Finset.mem_sdiff.mp hprev_sdiff).2
    exact Nat.succ_le_of_lt ((ih hprev_sdiff).trans_lt
      (T.val.col_strict (Nat.lt_succ_self m) hprev_not hmem))

/-- Prefix-sum dominance bound for any bounded skew tableau of shape `μ' / (truncRows k μ)'`. -/
private theorem sum_range_content_skew_truncRows_le {k l : ℕ} {μ : YoungDiagram}
    (T : BoundedSkewSSYT l (truncRows k μ).transpose μ.transpose) (m : ℕ) :
    ∑ j ∈ Finset.range m, T.val.content j ≤ ∑ j ∈ Finset.range m, (μ.colLen j - k) := by
  let S := μ.transpose.cells \ (truncRows k μ).transpose.cells
  have hlhs : ∑ j ∈ Finset.range m, T.val.content j =
      (S.filter fun p ↦ T.val p.1 p.2 < m).card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ ↦ T.val p.1 p.2) (t := Finset.range m)
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [SkewSemistandardYoungTableau.content_apply, Finset.filter_filter]
    exact congrArg Finset.card <| Finset.filter_congr fun p _ ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨by dsimp only; rw [h]; exact Finset.mem_range.mp hj, h⟩⟩
  have hrhs : ∑ j ∈ Finset.range m, (μ.colLen j - k) = (S.filter fun p ↦ p.1 < m).card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range m)
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← card_filter_fst_sdiff_transpose_truncRows k μ j, Finset.filter_filter]
    exact congrArg Finset.card <| Finset.filter_congr fun p _ ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact Finset.mem_range.mp hj, h⟩⟩
  rw [hlhs, hrhs]
  refine Finset.card_le_card fun p hp ↦ ?_
  obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpS, (le_entry_skew_truncRows T hpS).trans_lt hlt⟩

/-- The canonical highest-weight bounded skew tableau of shape `μ' / (truncRows k μ)'`, filling
each skew cell `(r, c)` with its row index `r`. -/
private def canonSkewTableau {k l : ℕ} {μ : YoungDiagram} (hμ : μ.InHook k l) :
    BoundedSkewSSYT l (truncRows k μ).transpose μ.transpose :=
  ⟨{ entry := fun r c ↦
       if (r, c) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells then r else 0
     le := YoungDiagram.transpose_mono (truncRows_le k μ)
     row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
       have h₁' : (i, j₁) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells := by
         rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
         exact ⟨μ.transpose.up_left_mem le_rfl hj.le h₂, h₁⟩
       have h₂' : (i, j₂) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells := by
         rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
         exact ⟨h₂, fun hmem ↦ h₁ ((truncRows k μ).transpose.up_left_mem le_rfl hj.le hmem)⟩
       simp only [h₁', h₂', ↓reduceIte, le_rfl]
     col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
       have h₁' : (i₁, j) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells := by
         rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
         exact ⟨μ.transpose.up_left_mem hi.le le_rfl h₂, h₁⟩
       have h₂' : (i₂, j) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells := by
         rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
         exact ⟨h₂, fun hmem ↦ h₁ ((truncRows k μ).transpose.up_left_mem hi.le le_rfl hmem)⟩
       simp only [h₁', h₂', ↓reduceIte, hi]
     zeros_inner' := fun {i j} hin ↦ by
       have hnot : (i, j) ∉ μ.transpose.cells \ (truncRows k μ).transpose.cells := by
         simp [hin]
       simp only [hnot, ↓reduceIte]
     zeros' := fun {i j} hout ↦ by
       have hnot : (i, j) ∉ μ.transpose.cells \ (truncRows k μ).transpose.cells := by
         simp [hout]
       simp only [hnot, ↓reduceIte] },
   fun r c hc ↦ by
     change (if (r, c) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells then r else 0) < l
     simp only [hc, ↓reduceIte]
     exact fst_lt_of_mem_sdiff_transpose_truncRows hμ hc⟩

private theorem weight_canonSkewTableau {k l : ℕ} {μ : YoungDiagram} (hμ : μ.InHook k l) :
    (canonSkewTableau hμ).weight = colTailWeight k l μ := by
  ext j
  rw [BoundedSkewSSYT.weight_apply, SkewSemistandardYoungTableau.content_apply, colTailWeight_apply,
    ← card_filter_fst_sdiff_transpose_truncRows k μ j]
  refine congrArg Finset.card (Finset.filter_congr fun p hp ↦ ?_)
  change (if (p.1, p.2) ∈ μ.transpose.cells \ (truncRows k μ).transpose.cells then p.1 else 0) =
    j.val ↔ p.1 = j.val
  simp only [hp, ↓reduceIte]

private theorem eq_canonSkewTableau_of_weight_eq {k l : ℕ} {μ : YoungDiagram} (hμ : μ.InHook k l)
    (T : BoundedSkewSSYT l (truncRows k μ).transpose μ.transpose)
    (hw : T.weight = colTailWeight k l μ) : T = canonSkewTableau hμ := by
  let S := μ.transpose.cells \ (truncRows k μ).transpose.cells
  have hsum_entry : ∑ p ∈ S, T.val p.1 p.2 = ∑ j : Fin l, (j : ℕ) * (μ.colLen j - k) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range l)
      (g := fun p : ℕ × ℕ ↦ T.val p.1 p.2) (f := fun p : ℕ × ℕ ↦ T.val p.1 p.2)
      (fun p hp ↦ Finset.mem_range.mpr (T.entry_lt hp))
    rw [← hfib, Fin.sum_univ_eq_sum_range (fun j ↦ j * (μ.colLen j - k))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hconst : ∑ p ∈ S.filter (fun p ↦ T.val p.1 p.2 = j), T.val p.1 p.2 =
        ∑ _p ∈ S.filter (fun p ↦ T.val p.1 p.2 = j), j :=
      Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm,
      ← SkewSemistandardYoungTableau.content_apply]
    have hjt : T.val.content j = μ.colLen j - k := by
      have := DFunLike.congr_fun hw ⟨j, Finset.mem_range.mp hj⟩
      simpa only [BoundedSkewSSYT.weight_apply, colTailWeight_apply] using this
    rw [hjt]
  have hsum_fst : ∑ p ∈ S, p.1 = ∑ j : Fin l, (j : ℕ) * (μ.colLen j - k) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range l)
      (g := Prod.fst) (f := Prod.fst)
      (fun p hp ↦ Finset.mem_range.mpr (fst_lt_of_mem_sdiff_transpose_truncRows hμ hp))
    rw [← hfib, Fin.sum_univ_eq_sum_range (fun j ↦ j * (μ.colLen j - k))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∑ p ∈ S.filter (fun p ↦ p.1 = j), p.1 =
        ∑ _p ∈ S.filter (fun p ↦ p.1 = j), j :=
      Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm,
      card_filter_fst_sdiff_transpose_truncRows]
  have heq_all : ∀ p ∈ S, p.1 = T.val p.1 p.2 :=
    (Finset.sum_eq_sum_iff_of_le (fun p hp ↦ le_entry_skew_truncRows T hp)).mp
      (hsum_fst.trans hsum_entry.symm)
  refine BoundedSkewSSYT.ext fun r c hc ↦ ?_
  have hr : T.val r c = r := (heq_all (r, c) hc).symm
  change T.val r c = if (r, c) ∈ S then r else 0
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hc hnot, hr]

/-- The skew Schur polynomial of `μ' / (truncRows k μ)'` has coefficient `1` at
`colTailWeight k l μ` whenever `μ.InHook k l`. -/
private theorem coeff_skewSchurPoly_truncRows_colTailWeight (R : Type*) [CommSemiring R]
    {k l : ℕ} {μ : YoungDiagram} (hμ : μ.InHook k l) :
    (skewSchurPoly l R (truncRows k μ).transpose μ.transpose).coeff (colTailWeight k l μ) = 1 := by
  rw [coeff_skewSchurPoly]
  have huniq : Unique
      {T : BoundedSkewSSYT l (truncRows k μ).transpose μ.transpose //
        T.weight = colTailWeight k l μ} :=
    { default := ⟨canonSkewTableau hμ, weight_canonSkewTableau hμ⟩
      uniq := fun ⟨T, hw⟩ ↦ Subtype.ext (eq_canonSkewTableau_of_weight_eq hμ T hw) }
  rw [Nat.card_unique, Nat.cast_one]

/-- Left restriction of a bi-alphabet exponent vector `w : (Fin k ⊕ Fin l) →₀ ℕ` to `Fin k`. -/
private noncomputable def leftPart {k l : ℕ} (w : (Fin k ⊕ Fin l) →₀ ℕ) : Fin k →₀ ℕ :=
  Finsupp.comapDomain Sum.inl w Sum.inl_injective.injOn

/-- Right restriction of a bi-alphabet exponent vector `w : (Fin k ⊕ Fin l) →₀ ℕ` to `Fin l`. -/
private noncomputable def rightPart {k l : ℕ} (w : (Fin k ⊕ Fin l) →₀ ℕ) : Fin l →₀ ℕ :=
  Finsupp.comapDomain Sum.inr w Sum.inr_injective.injOn

private theorem leftPart_apply {k l : ℕ} (w : (Fin k ⊕ Fin l) →₀ ℕ) (i : Fin k) :
    leftPart w i = w (Sum.inl i) :=
  Finsupp.comapDomain_apply _ _ _ _

private theorem rightPart_apply {k l : ℕ} (w : (Fin k ⊕ Fin l) →₀ ℕ) (j : Fin l) :
    rightPart w j = w (Sum.inr j) :=
  Finsupp.comapDomain_apply _ _ _ _

private theorem mapDomain_leftPart_add_rightPart {k l : ℕ} (w : (Fin k ⊕ Fin l) →₀ ℕ) :
    Finsupp.mapDomain Sum.inl (leftPart w) + Finsupp.mapDomain Sum.inr (rightPart w) = w := by
  ext (i | j)
  · rw [add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero, leftPart_apply]
  · rw [add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, rightPart_apply]

/-- Coefficient of a product of disjoint-alphabet polynomials factors as the product of their
respective coefficients. -/
private theorem coeff_rename_inl_mul_rename_inr {R : Type*} [CommSemiring R] {k l : ℕ}
    (p : MvPolynomial (Fin k) R) (q : MvPolynomial (Fin l) R) (w : (Fin k ⊕ Fin l) →₀ ℕ) :
    (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q).coeff w =
      p.coeff (leftPart w) * q.coeff (rightPart w) := by
  classical
  rw [MvPolynomial.coeff_mul]
  let a₀ : (Fin k ⊕ Fin l) →₀ ℕ := Finsupp.mapDomain Sum.inl (leftPart w)
  let b₀ : (Fin k ⊕ Fin l) →₀ ℕ := Finsupp.mapDomain Sum.inr (rightPart w)
  have hmem : (a₀, b₀) ∈ Finset.antidiagonal w :=
    Finset.mem_antidiagonal.mpr (mapDomain_leftPart_add_rightPart w)
  rw [Finset.sum_eq_single_of_mem (a₀, b₀) hmem]
  · rw [MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective,
      MvPolynomial.coeff_rename_mapDomain Sum.inr Sum.inr_injective]
  · rintro ⟨a, b⟩ hab hne
    by_contra hnz
    have ha_nz : (MvPolynomial.rename Sum.inl p).coeff a ≠ 0 := left_ne_zero_of_mul hnz
    have hb_nz : (MvPolynomial.rename Sum.inr q).coeff b ≠ 0 := right_ne_zero_of_mul hnz
    obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero Sum.inl p a ha_nz
    obtain ⟨v, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero Sum.inr q b hb_nz
    have hsum : u.mapDomain Sum.inl + v.mapDomain Sum.inr = w := Finset.mem_antidiagonal.mp hab
    have hu : u = leftPart w := by
      ext i
      have hi := DFunLike.congr_fun hsum (Sum.inl i)
      rw [add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero] at hi
      exact hi.trans (leftPart_apply w i).symm
    have hv : v = rightPart w := by
      ext j
      have hj := DFunLike.congr_fun hsum (Sum.inr j)
      rw [add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hj
      exact hj.trans (rightPart_apply w j).symm
    exact hne (Prod.ext (congrArg (Finsupp.mapDomain Sum.inl) hu)
      (congrArg (Finsupp.mapDomain Sum.inr) hv))

private theorem leftPart_superWeight (k l : ℕ) (μ : YoungDiagram) :
    leftPart (μ.superWeight k l) = rowLenWeight k (truncRows k μ) := by
  ext i
  rw [leftPart_apply, YoungDiagram.superWeight_inl, rowLenWeight_apply, rowLen_truncRows,
    ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]

private theorem rightPart_superWeight (k l : ℕ) (μ : YoungDiagram) :
    rightPart (μ.superWeight k l) = colTailWeight k l μ := by
  ext j
  rw [rightPart_apply, YoungDiagram.superWeight_inr, colTailWeight_apply]

private theorem degree_leftPart_superWeight (k l : ℕ) (μ : YoungDiagram) :
    (leftPart (μ.superWeight k l)).degree = (truncRows k μ).card := by
  rw [Finsupp.degree_eq_sum, card_truncRows]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [leftPart_apply, YoungDiagram.superWeight_inl]

/-- **Exact leading coefficient of a hook Schur polynomial**: for every $(k, l)$-hook partition
$\lambda \vdash n$, the coefficient of $x^{\mathrm{superWeight}(\lambda)}$ in
$\Phi_{k,l}(s_\lambda)$ is the unit $(-1)^{n - \sum_{i < k} \lambda_i}$. -/
theorem coeff_superSpec_of_stableSchur_superWeight (R : Type*) [CommRing R] {k l n : ℕ}
    {lam : n.Partition} (h : (YoungDiagram.ofPartition lam).InHook k l) :
    (superSpec R k l (DirectSum.of _ n (stableSchur R lam))).coeff
        ((YoungDiagram.ofPartition lam).superWeight k l) =
      (-1 : R) ^ (n - ∑ i : Fin k, (YoungDiagram.ofPartition lam).rowLen i) := by
  let μ₀ := truncRows k (ofPartition lam)
  rw [superSpec_of_stableSchur, MvPolynomial.coeff_sum]
  have hmem₀ : μ₀ ∈ (ofPartition lam).subdiagrams :=
    YoungDiagram.mem_subdiagrams.mpr (truncRows_le k (ofPartition lam))
  rw [Finset.sum_eq_single_of_mem μ₀ hmem₀]
  · rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_rename_inl_mul_rename_inr,
      leftPart_superWeight, rightPart_superWeight,
      coeff_diagramSchurPoly_rowLenWeight (colLen_zero_truncRows_le k (ofPartition lam)),
      coeff_skewSchurPoly_truncRows_colTailWeight R h, mul_one, smul_eq_mul, mul_one,
      card_ofPartition, card_truncRows]
  · intro mu hmu hne
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_rename_inl_mul_rename_inr]
    have hcoeff : (diagramSchurPoly k R mu).coeff
        (leftPart ((ofPartition lam).superWeight k l)) = 0 := by
      by_cases hcol : k < mu.colLen 0
      · rw [diagramSchurPoly_eq_zero_of_lt_colLen hcol]
        rfl
      · have hle₀ : mu ≤ μ₀ :=
          le_truncRows_of_le_of_colLen_le (YoungDiagram.mem_subdiagrams.mp hmu) (not_lt.mp hcol)
        have hlt_card : mu.card < μ₀.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨YoungDiagram.cells_subset_iff.mpr hle₀, fun hcells ↦ hne ?_⟩)
          exact YoungDiagram.ext_iff.mpr hcells
        refine isHomogeneous_diagramSchurPoly.coeff_eq_zero ?_
        rw [degree_leftPart_superWeight]
        exact hlt_card.ne'
    rw [hcoeff, zero_mul, smul_zero]

/-- Over any nontrivial commutative ring $R$, $\Phi_{k,l}(s_\lambda) \ne 0$ whenever $\lambda$
satisfies the $(k, l)$-hook condition. -/
theorem superSpec_of_stableSchur_ne_zero_of_inHook (R : Type*) [CommRing R] [Nontrivial R]
    {k l n : ℕ} {lam : n.Partition} (h : (YoungDiagram.ofPartition lam).InHook k l) :
    superSpec R k l (DirectSum.of _ n (stableSchur R lam)) ≠ 0 := by
  intro hz
  have hc := congrArg
    (fun p : MvPolynomial (Fin k ⊕ Fin l) R ↦ p.coeff ((ofPartition lam).superWeight k l)) hz
  rw [coeff_superSpec_of_stableSchur_superWeight R h,
    show (0 : MvPolynomial (Fin k ⊕ Fin l) R).coeff _ = 0 from rfl] at hc
  have hunit : IsUnit ((-1 : R) ^ (n - ∑ i : Fin k, (ofPartition lam).rowLen i)) :=
    (isUnit_one.neg).pow _
  exact hunit.ne_zero hc

/-- **Exact vanishing criterion for hook Schur polynomials**: over any nontrivial commutative ring
$R$, $\Phi_{k,l}(s_\lambda) = 0$ if and only if $(k, l) \in \lambda$. -/
theorem superSpec_of_stableSchur_eq_zero_iff (R : Type*) [CommRing R] [Nontrivial R]
    {k l n : ℕ} {lam : n.Partition} :
    superSpec R k l (DirectSum.of _ n (stableSchur R lam)) = 0 ↔
      ¬ (YoungDiagram.ofPartition lam).InHook k l :=
  ⟨fun hz h ↦ superSpec_of_stableSchur_ne_zero_of_inHook R h hz,
    superSpec_of_stableSchur_eq_zero_of_not_inHook R⟩

/-- Prefix-sum dominance implies lexicographic inequality on `Lex (Fin m → ℕ)`. -/
private theorem toLex_le_of_sum_range_le {m : ℕ} {a b : Fin m → ℕ}
    (h : ∀ r ≤ m, (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ i.val < r, a i) ≤
      ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ i.val < r, b i) :
    toLex a ≤ toLex b := by
  refine not_lt.mp fun hlt ↦ ?_
  obtain ⟨i, heq, hbi⟩ := hlt
  have hbi' : b i < a i := hbi
  have hle := h (i.val + 1) (Nat.succ_le_of_lt i.isLt)
  have hsplit (f : Fin m → ℕ) :
      (∑ j ∈ Finset.univ.filter fun j : Fin m ↦ j.val < i.val + 1, f j) =
        (∑ j ∈ Finset.univ.filter fun j : Fin m ↦ j.val < i.val, f j) + f i := by
    have hset : (Finset.univ.filter fun j : Fin m ↦ j.val < i.val + 1) =
        insert i (Finset.univ.filter fun j : Fin m ↦ j.val < i.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert (by simp), add_comm]
  rw [hsplit a, hsplit b] at hle
  have hprefix : (∑ j ∈ Finset.univ.filter fun j : Fin m ↦ j.val < i.val, a j) =
      ∑ j ∈ Finset.univ.filter fun j : Fin m ↦ j.val < i.val, b j :=
    Finset.sum_congr rfl fun j hj ↦ (heq j (Finset.mem_filter.mp hj).2).symm
  omega

/-- Total monomial key `(x-degree, x-exponents, y-exponents)` ordering bi-alphabet exponent vectors
lexicographically. -/
private abbrev SuperKey (k l : ℕ) := ℕ ×ₗ (Lex (Fin k → ℕ) ×ₗ Lex (Fin l → ℕ))

private noncomputable def superKey {k l : ℕ} (w : (Fin k ⊕ Fin l) →₀ ℕ) : SuperKey k l :=
  toLex ((leftPart w).degree,
    toLex (toLex (fun i : Fin k ↦ w (Sum.inl i)), toLex (fun j : Fin l ↦ w (Sum.inr j))))

private theorem superKey_injective {k l : ℕ} :
    Function.Injective (superKey (k := k) (l := l)) := by
  intro w₁ w₂ h
  have h1 : ofLex (superKey w₁) = ofLex (superKey w₂) := congrArg ofLex h
  have h2 := congrArg Prod.snd h1
  have h3 : ofLex (ofLex (superKey w₁)).2 = ofLex (ofLex (superKey w₂)).2 := congrArg ofLex h2
  have hl : (fun i : Fin k ↦ w₁ (Sum.inl i)) = (fun i : Fin k ↦ w₂ (Sum.inl i)) :=
    congrArg ofLex (congrArg Prod.fst h3)
  have hr : (fun j : Fin l ↦ w₁ (Sum.inr j)) = (fun j : Fin l ↦ w₂ (Sum.inr j)) :=
    congrArg ofLex (congrArg Prod.snd h3)
  ext (i | j)
  · exact congrFun hl i
  · exact congrFun hr j

/-- **Strict upper-triangularity of hook Schur polynomials**: every monomial occurring with nonzero
coefficient in $\Phi_{k,l}(s_\lambda)$ is at most `superWeight k l (ofPartition lam)` in
`superKey` order. -/
private theorem superKey_le_superWeight_of_coeff_ne_zero {R : Type*} [CommRing R] {k l n : ℕ}
    {lam : n.Partition} {w : (Fin k ⊕ Fin l) →₀ ℕ}
    (hw : (superSpec R k l (DirectSum.of _ n (stableSchur R lam))).coeff w ≠ 0) :
    superKey w ≤ superKey ((ofPartition lam).superWeight k l) := by
  rw [superSpec_of_stableSchur, MvPolynomial.coeff_sum] at hw
  obtain ⟨mu, hmu, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_rename_inl_mul_rename_inr] at hterm
  have hmul_nz : (diagramSchurPoly k R mu).coeff (leftPart w) *
      (skewSchurPoly l R mu.transpose (ofPartition lam).transpose).coeff (rightPart w) ≠ 0 :=
    fun hz ↦ hterm (by rw [hz, smul_zero])
  have hleft_nz : (diagramSchurPoly k R mu).coeff (leftPart w) ≠ 0 := left_ne_zero_of_mul hmul_nz
  have hright_nz :
      (skewSchurPoly l R mu.transpose (ofPartition lam).transpose).coeff (rightPart w) ≠ 0 :=
    right_ne_zero_of_mul hmul_nz
  have hcol : mu.colLen 0 ≤ k := not_lt.mp fun hlt ↦
    hleft_nz (by rw [diagramSchurPoly_eq_zero_of_lt_colLen hlt]; rfl)
  have hdeg : (leftPart w).degree = mu.card := by
    by_contra hne
    exact hleft_nz (isHomogeneous_diagramSchurPoly.coeff_eq_zero hne)
  let μ₀ := truncRows k (ofPartition lam)
  have hle₀ : mu ≤ μ₀ := le_truncRows_of_le_of_colLen_le (YoungDiagram.mem_subdiagrams.mp hmu) hcol
  have hdeg_le : (leftPart w).degree ≤ (leftPart ((ofPartition lam).superWeight k l)).degree := by
    rw [hdeg, degree_leftPart_superWeight]
    exact Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle₀)
  rw [superKey, superKey, Prod.Lex.toLex_le_toLex']
  refine ⟨hdeg_le, fun hdeg_eq ↦ ?_⟩
  dsimp only at hdeg_eq
  have hmu_eq : mu = μ₀ := by
    have hcard_eq : mu.card = μ₀.card := by
      rw [← hdeg, hdeg_eq, degree_leftPart_superWeight]
    have hcells := Finset.eq_of_subset_of_card_le
      (YoungDiagram.cells_subset_iff.mpr hle₀) hcard_eq.ge
    exact YoungDiagram.ext_iff.mpr hcells
  subst hmu_eq
  rw [Prod.Lex.toLex_le_toLex']
  constructor
  · refine toLex_le_of_sum_range_le fun r hr ↦ ?_
    have hsum_le : ∑ i ∈ Finset.range r, Finsupp.mapDomain Fin.val (leftPart w) i ≤
        (μ₀.rowLens.take r).sum :=
      not_lt.mp fun hlt ↦ hleft_nz (coeff_diagramSchurPoly_eq_zero_of_sum_lt hlt)
    rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
      ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst] at hsum_le
    have hlhs : (∑ i ∈ Finset.univ.filter fun i : Fin k ↦ i.val < r, w (Sum.inl i)) =
        ∑ i ∈ Finset.range r, Finsupp.mapDomain Fin.val (leftPart w) i := by
      refine Finset.sum_bij (fun i _ ↦ i.val)
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
        (fun i _ ↦ ?_)
      rw [Finsupp.mapDomain_apply_of_injective Fin.val_injective, leftPart_apply]
    have hrhs : (∑ i ∈ Finset.univ.filter fun i : Fin k ↦ i.val < r,
          (ofPartition lam).superWeight k l (Sum.inl i)) =
        ∑ i ∈ Finset.range r, μ₀.rowLen i := by
      refine Finset.sum_bij (fun i _ ↦ i.val)
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
        (fun i _ ↦ ?_)
      rw [YoungDiagram.superWeight_inl, rowLen_truncRows,
        ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]
    rw [hlhs, hrhs]
    exact hsum_le
  · intro _
    rw [coeff_skewSchurPoly] at hright_nz
    have hcard_pos : 0 < Nat.card
        {T : BoundedSkewSSYT l μ₀.transpose (ofPartition lam).transpose //
          T.weight = rightPart w} := by
      by_contra h0
      have hz : Nat.card {T : BoundedSkewSSYT l μ₀.transpose (ofPartition lam).transpose //
          T.weight = rightPart w} = 0 := Nat.eq_zero_of_not_pos h0
      exact hright_nz (by rw [hz, Nat.cast_zero])
    obtain ⟨⟨T, hTw⟩⟩ := Nat.card_pos_iff.mp hcard_pos |>.1
    refine toLex_le_of_sum_range_le fun r hr ↦ ?_
    have hsum_le := sum_range_content_skew_truncRows_le T r
    have hlhs : (∑ j ∈ Finset.univ.filter fun j : Fin l ↦ j.val < r, w (Sum.inr j)) =
        ∑ j ∈ Finset.range r, T.val.content j := by
      refine Finset.sum_bij (fun j _ ↦ j.val)
        (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
        (fun j _ ↦ ?_)
      have hjw := DFunLike.congr_fun hTw j
      rw [BoundedSkewSSYT.weight_apply, rightPart_apply] at hjw
      exact hjw.symm
    have hrhs : (∑ j ∈ Finset.univ.filter fun j : Fin l ↦ j.val < r,
          (ofPartition lam).superWeight k l (Sum.inr j)) =
        ∑ j ∈ Finset.range r, ((ofPartition lam).colLen j - k) := by
      refine Finset.sum_bij (fun j _ ↦ j.val)
        (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
        (fun j _ ↦ YoungDiagram.superWeight_inr k l (ofPartition lam) j)
    rw [hlhs, hrhs]
    exact hsum_le

/-- **Berele–Regev homogeneous linear independence**: for any commutative ring $R$ and integers
$k, l, n \in \mathbb{N}$, the hook Schur polynomials $\{\Phi_{k,l}(s_\lambda) \mid \lambda \vdash
n,\; (k, l) \notin \lambda\}$ are $R$-linearly independent in
$R[x_0, \dots, x_{k-1}, y_0, \dots, y_{l-1}]$. -/
theorem linearIndependent_superSpec_stableSchur_inHook (R : Type*) [CommRing R] (k l n : ℕ) :
    LinearIndependent R
      (fun lam : {lam : n.Partition // (YoungDiagram.ofPartition lam).InHook k l} ↦
        superSpec R k l (DirectSum.of _ n (stableSchur R lam.val))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  have hsupp : (Finset.univ.filter fun lam :
      {lam : n.Partition // (ofPartition lam).InHook k l} ↦ c lam ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    intro lam
    by_contra hnz
    have hmem : lam ∈ Finset.univ.filter (fun p ↦ c p ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  let key : {lam : n.Partition // (ofPartition lam).InHook k l} → SuperKey k l :=
    fun lam ↦ superKey ((ofPartition lam.val).superWeight k l)
  have hkey_inj : Function.Injective key := fun p q hpq ↦
    Subtype.ext (YoungDiagram.ofPartition_injective
      (YoungDiagram.eq_of_superWeight_eq p.property q.property (superKey_injective hpq)))
  obtain ⟨lam₀, hlam₀_mem, hlam₀_max⟩ := Finset.exists_max_image _ key hsupp
  have hc₀ : c lam₀ ≠ 0 := (Finset.mem_filter.mp hlam₀_mem).2
  let w₀ := (ofPartition lam₀.val).superWeight k l
  have hcoeff := congrArg (fun p : MvPolynomial (Fin k ⊕ Fin l) R ↦ p.coeff w₀) hc
  rw [show (0 : MvPolynomial (Fin k ⊕ Fin l) R).coeff w₀ = 0 from rfl,
    MvPolynomial.coeff_sum] at hcoeff
  have hsingle :
      (∑ lam : {lam : n.Partition // (ofPartition lam).InHook k l},
          (c lam • superSpec R k l (DirectSum.of _ n (stableSchur R lam.val))).coeff w₀) =
        c lam₀ * (superSpec R k l (DirectSum.of _ n (stableSchur R lam₀.val))).coeff w₀ := by
    rw [Finset.sum_eq_single_of_mem lam₀ (Finset.mem_univ _)]
    · rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
    · intro lam _ hne_lam
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
      by_cases hclam : c lam = 0
      · rw [hclam, zero_mul]
      · have hle : key lam ≤ key lam₀ :=
          hlam₀_max lam (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclam⟩)
        have hlt : key lam < key lam₀ := lt_of_le_of_ne hle fun heq ↦ hne_lam (hkey_inj heq)
        have hcz : (superSpec R k l (DirectSum.of _ n (stableSchur R lam.val))).coeff w₀ = 0 := by
          by_contra hnz
          exact (not_le_of_gt hlt) (superKey_le_superWeight_of_coeff_ne_zero hnz)
        rw [hcz, mul_zero]
  rw [hsingle, coeff_superSpec_of_stableSchur_superWeight R lam₀.property] at hcoeff
  have hmul := congrArg (· * (-1 : R) ^ (n - ∑ i : Fin k, (ofPartition lam₀.val).rowLen i)) hcoeff
  simp only [zero_mul, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    mul_one] at hmul
  exact hc₀ hmul

/-- **Berele–Regev graded linear independence**: across all degrees $n \in \mathbb{N}$
simultaneously, the hook Schur polynomials $\{\Phi_{k,l}(s_\lambda) \mid (k, l) \notin \lambda\}$
are $R$-linearly independent in $R[x_0, \dots, x_{k-1}, y_0, \dots, y_{l-1}]$. -/
theorem linearIndependent_superSpec_stableSchur_inHook_graded (R : Type*) [CommRing R]
    (k l : ℕ) :
    LinearIndependent R
      (fun p : Σ n : ℕ, {lam : n.Partition // (YoungDiagram.ofPartition lam).InHook k l} ↦
        superSpec R k l (DirectSum.of _ p.1 (stableSchur R p.2.val))) := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  ext ⟨n, lam⟩
  have hhom := congrArg (MvPolynomial.homogeneousComponent n) hc
  rw [map_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hhom
  have hterm (p : Σ m : ℕ, {μ : m.Partition // (ofPartition μ).InHook k l}) :
      MvPolynomial.homogeneousComponent n
          (c p • superSpec R k l (DirectSum.of _ p.1 (stableSchur R p.2.val))) =
        if p.1 = n then c p • superSpec R k l (DirectSum.of _ p.1 (stableSchur R p.2.val))
        else 0 := by
    rw [LinearMap.map_smul,
      MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (superSpec_of_stableSchur_hom R k l p.2.val))]
    by_cases hpn : p.1 = n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpn.symm h,
        ite_eq_left_iff.mpr fun h ↦ absurd hpn h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpn,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpn, smul_zero]
  simp_rw [hterm] at hhom
  have hfin : ∑ μ : {μ : n.Partition // (ofPartition μ).InHook k l},
      c ⟨n, μ⟩ • superSpec R k l (DirectSum.of _ n (stableSchur R μ.val)) = 0 := by
    rw [← hhom, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij_ne_zero
      (fun p hp _ ↦ (Finset.mem_filter.mp hp).2 ▸ p.2) ?_ ?_ ?_ ?_
    · intro p _ _
      exact Finset.mem_univ _
    · rintro ⟨m₁, μ₁⟩ hp₁ _ ⟨m₂, μ₂⟩ hp₂ _ heq
      have hm₁ : m₁ = n := (Finset.mem_filter.mp hp₁).2
      have hm₂ : m₂ = n := (Finset.mem_filter.mp hp₂).2
      subst hm₁; subst hm₂
      exact Sigma.ext rfl (heq_of_eq heq)
    · intro μ _ hnz
      refine ⟨⟨n, μ⟩, Finset.mem_filter.mpr ⟨?_, rfl⟩, hnz, rfl⟩
      rw [Finsupp.mem_support_iff]
      intro hz
      exact hnz (by rw [hz, zero_smul])
    · rintro ⟨m, μ⟩ hp _
      have hm : m = n := (Finset.mem_filter.mp hp).2
      subst hm
      rfl
  exact Fintype.linearIndependent_iff.mp
    (linearIndependent_superSpec_stableSchur_inHook R k l n) _ hfin lam

/-- **Coordinate characterization of $\ker(\Phi_{k,l})$**: a symmetric function $f \in \Lambda_R$
lies in the kernel of `superSpec R k l` if and only if every Schur coordinate of $f$ at a
$(k, l)$-hook partition vanishes. -/
theorem mem_ker_superSpec_iff (R : Type*) [CommRing R] (k l : ℕ) (f : SymmetricFunction R) :
    f ∈ RingHom.ker (superSpec R k l).toRingHom ↔
      ∀ (n : ℕ) (lam : n.Partition), (YoungDiagram.ofPartition lam).InHook k l →
        (stableSchurBasis R n).repr (f n) lam = 0 := by
  classical
  have hf_expand :
      f = ∑ p ∈ ((schurBasis R).repr f).support,
        (schurBasis R).repr f p •
          (DirectSum.of _ p.1 (stableSchur R p.2) : SymmetricFunction R) := by
    conv_lhs => rw [← (schurBasis R).linearCombination_repr f]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [schurBasis_apply]
  have hsuper_f :
      superSpec R k l f =
        ∑ p ∈ (((schurBasis R).repr f).support.filter fun p ↦ (ofPartition p.2).InHook k l),
          (schurBasis R).repr f p • superSpec R k l (DirectSum.of _ p.1 (stableSchur R p.2)) := by
    conv_lhs => rw [hf_expand]
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul]
    split_ifs with hp
    · rfl
    · rw [superSpec_of_stableSchur_eq_zero_of_not_inHook R hp, smul_zero]
  constructor
  · intro hker n lam hlam
    have hzero : superSpec R k l f = 0 := hker
    let emb : (Σ m : ℕ, {μ : m.Partition // (ofPartition μ).InHook k l}) →
        (Σ m : ℕ, m.Partition) := fun q ↦ ⟨q.1, q.2.val⟩
    have hemb : Function.Injective emb := by
      rintro ⟨m₁, ⟨μ₁, _⟩⟩ ⟨m₂, ⟨μ₂, _⟩⟩ h
      cases h
      rfl
    let c : (Σ m : ℕ, {μ : m.Partition // (ofPartition μ).InHook k l}) →₀ R :=
      Finsupp.comapDomain emb ((schurBasis R).repr f) hemb.injOn
    have hc_comb : Finsupp.linearCombination R
        (fun q : Σ m : ℕ, {μ : m.Partition // (ofPartition μ).InHook k l} ↦
          superSpec R k l (DirectSum.of _ q.1 (stableSchur R q.2.val))) c = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, ← hzero, hsuper_f]
      refine Finset.sum_bij (fun q _ ↦ emb q) ?_ (fun _ _ _ _ h ↦ hemb h) ?_ ?_
      · intro q hq
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hq
        exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hq, q.2.property⟩
      · intro p hp
        obtain ⟨hps, hhook⟩ := Finset.mem_filter.mp hp
        refine ⟨⟨p.1, ⟨p.2, hhook⟩⟩, ?_, rfl⟩
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
        exact Finsupp.mem_support_iff.mp hps
      · intro q _
        rw [Finsupp.comapDomain_apply]
    have hc0 : c = 0 :=
      linearIndependent_iff.mp (linearIndependent_superSpec_stableSchur_inHook_graded R k l) c
        hc_comb
    have hval := DFunLike.congr_fun hc0 ⟨n, ⟨lam, hlam⟩⟩
    simpa only [c, Finsupp.comapDomain_apply, emb, schurBasis_repr_apply,
      zero_apply] using hval
  · intro hcoord
    change superSpec R k l f = 0
    rw [hsuper_f]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hhook : (ofPartition p.2).InHook k l := (Finset.mem_filter.mp hp).2
    rw [schurBasis_repr_apply, hcoord p.1 p.2 hhook, zero_smul]

/-- **Exact kernel theorem for supersymmetric specialization**: over any commutative ring $R$, the
kernel of $\Phi_{k,l} : \Lambda_R \to R[x_0, \dots, x_{k-1}, y_0, \dots, y_{l-1}]$ is spanned as
an $R$-module by the Schur functions $s_\lambda$ whose Young diagram contains the
$(k + 1) \times (l + 1)$ rectangle. -/
theorem ker_superSpec_eq_span_stableSchur (R : Type*) [CommRing R] (k l : ℕ) :
    (RingHom.ker (superSpec R k l).toRingHom).restrictScalars R =
      Submodule.span R
        {(DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) n (stableSchur R lam) :
            SymmetricFunction R) |
          (n : ℕ) (lam : n.Partition)
          (_ : YoungDiagram.rect (k + 1) (l + 1) ≤ YoungDiagram.ofPartition lam)} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    have hcoord := (mem_ker_superSpec_iff R k l f).mp hf
    have hf_expand :
        f = ∑ p ∈ ((schurBasis R).repr f).support,
          (schurBasis R).repr f p •
            (DirectSum.of _ p.1 (stableSchur R p.2) : SymmetricFunction R) := by
      conv_lhs => rw [← (schurBasis R).linearCombination_repr f]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [schurBasis_apply]
    rw [hf_expand]
    refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hnot : ¬ (ofPartition p.2).InHook k l := fun hhook ↦
      (Finsupp.mem_support_iff.mp hp) (by rw [schurBasis_repr_apply]; exact hcoord p.1 p.2 hhook)
    exact ⟨p.1, p.2, not_not.mp (YoungDiagram.inHook_iff_not_rectangle_le.not.mp hnot), rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, lam, hrect, rfl⟩
    have hnot : ¬ (ofPartition lam).InHook k l :=
      fun hhook ↦ YoungDiagram.inHook_iff_not_rectangle_le.mp hhook hrect
    exact superSpec_of_stableSchur_eq_zero_of_not_inHook R hnot

end TriangularityAndKernel

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete vanishing witness over $\mathbb{Z}$: $(2, 2)$ contains $(1, 1)$, so
$\Phi_{1,1}(s_{(2,2)}) = 0$. -/
theorem superSpec_int_one_one_rectanglePartition_two_two :
    superSpec ℤ 1 1
      (DirectSum.of _ (2 * 2) (stableSchur ℤ (YoungDiagram.rectanglePartition 2 2))) = 0 := by
  refine superSpec_of_stableSchur_eq_zero_of_not_inHook ℤ ?_
  rw [YoungDiagram.ofPartition_rectanglePartition, YoungDiagram.inHook_iff,
    YoungDiagram.mem_rect]
  decide

/-- Concrete non-vanishing witness over $\mathbb{Z}$: $(3, 3)$ lies in the $(2, 1)$-hook
($(2, 1) \notin (3, 3)$), so $\Phi_{2,1}(s_{(3,3)}) \ne 0$. -/
theorem superSpec_int_two_one_rectanglePartition_two_three_ne_zero :
    superSpec ℤ 2 1
      (DirectSum.of _ (2 * 3) (stableSchur ℤ (YoungDiagram.rectanglePartition 2 3))) ≠ 0 := by
  refine superSpec_of_stableSchur_ne_zero_of_inHook ℤ ?_
  rw [YoungDiagram.ofPartition_rectanglePartition, YoungDiagram.inHook_iff,
    YoungDiagram.mem_rect]
  decide

/-- Concrete vanishing witness over $\mathbb{Z}$: $(2, 2, 2)$ contains the $(3 \times 2)$ rectangle,
so $\Phi_{2,1}(s_{(2,2,2)}) = 0$. -/
theorem superSpec_int_two_one_rectanglePartition_three_two :
    superSpec ℤ 2 1
      (DirectSum.of _ (3 * 2) (stableSchur ℤ (YoungDiagram.rectanglePartition 3 2))) = 0 := by
  refine superSpec_of_stableSchur_eq_zero_of_not_inHook ℤ ?_
  rw [YoungDiagram.ofPartition_rectanglePartition, YoungDiagram.inHook_iff,
    YoungDiagram.mem_rect]
  decide

end Witnesses

end TauCeti.SymmetricFunction
