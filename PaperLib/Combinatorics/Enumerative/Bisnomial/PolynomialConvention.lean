module

public import PaperLib.Combinatorics.Enumerative.Bisnomial.Basic
public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.Combinatorics.Enumerative.ExponentialBell

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Exponential Bell Polynomials, Backward Differences, and Polynomial-Convention Transforms

Two algebraic counterparts to `PaperLib.Combinatorics.Enumerative.Bisnomial.Basic`:
1. **Exponential partial Bell polynomial bridge (`expBellPoly`)**: evaluates exponential partial
   Bell polynomials at truncated factorials $t_\ell = \ell!\,\mathbf{1}_{1 \le \ell \le s + 1}$ in
   terms of homogeneous bisnomial coefficients $\binom{n}{\nu - n}_s$, and at untruncated
   factorials $t_\ell = \ell!$ in terms of $\frac{\nu!}{n!}\binom{\nu - 1}{\nu - n}$.
2. **Backward difference annihilation and polynomial-convention transforms**: develops commuting
   backward differences `backwardDiff`, exact degree drop for nonzero steps, iterated polynomial
   annihilation, the discrete box spline identity, full polynomial-convention vanishing for
   `Ring.choose`, tail-sum inversion, simplex reciprocity, and the inhomogeneous and homogeneous
   proper-subset reciprocity transforms.

## Main declarations

- `PaperLib.Combinatorics.expBellPoly`, `expBellPoly_def`, `expBellPoly_zero_zero`,
  `expBellPoly_succ_zero`, `expBellPoly_zero_succ`, `expBellPoly_eq_zero_of_lt`,
  `expBellPoly_self`, `expBellPoly_congr`, `expBellPoly_truncated_factorial`,
  `expBellPoly_factorial`, `Combinatorics.sum_expBellPoly_eq_completeBellPoly`.
- `PaperLib.Combinatorics.backwardDiff`, `backwardDiff_def`, `backwardDiff_apply`,
  `backwardDiff_comm`, `backwardDiff_zero_step`, `backwardDiff_const`, `backwardDiff_add`,
  `backwardDiff_sub`, `backwardDiff_zsmul`, `PaperLib.Combinatorics.finsetBackwardDiff`,
  `finsetBackwardDiff_def`, `finsetBackwardDiff_empty`, `finsetBackwardDiff_insert`,
  `PaperLib.Combinatorics.iteratedBackwardDiff`, `iteratedBackwardDiff_def`,
  `polyBackwardDiff_eq_zero_of_natDegree_eq_zero`, `polyBackwardDiff_natDegree_lt`,
  `polyBackwardDiff_natDegree_eq_sub_one`, `iteratedBackwardDiff_poly_eval_eq_zero`.
- `PaperLib.Combinatorics.boxSplineBase`, `boxSplineBase_def`,
  `iteratedBackwardDiff_boxSplineBase_eq_boundedCompCount`, `sum_powerset_ringChoose_eq_zero`,
  `sum_powerset_tail_ringChoose`, `simplex_reciprocity`, `sum_proper_powerset_ringChoose`,
  `sum_proper_powerset_ringChoose_eq_boundedCompCount_iff`, `sum_range_ringChoose`,
  `exists_polynomialConvention_disagreement`.

## References

- C. de Boor, K. Höllig, and S. Riemenschneider, *Box Splines*, Springer, 1993,
  doi:10.1007/978-1-4757-2244-4.
- L. Comtet, *Advanced Combinatorics*, D. Reidel, Dordrecht, 1974, doi:10.1007/978-94-010-2196-8.
- J. E. Freund, *Restricted Occupancy Theory—A Generalization of Pascal's Triangle*, Amer. Math.
  Monthly **63** (1956), no. 1, 20–27, doi:10.1080/00029890.1956.11988751.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge Univ. Press, 1997,
  doi:10.1017/cbo9780511805967.
- M. Aigner, *Combinatorial Theory*, Springer, 1997, doi:10.1007/978-3-642-59101-3.
-/

public section

open scoped Finset Polynomial
open Combinatorics

namespace PaperLib.Combinatorics

/-! ### 1. Exponential Partial Bell Polynomial Bridge -/

section ExpBellPoly

/-- The exponential partial Bell polynomial
$B_{\nu, n}(t_1, t_2, \dots) = \frac{\nu!}{n!}\,\widehat{B}_{\nu, n}(t_1 / 1!, t_2 / 2!, \dots)$
over $\mathbb{Q}$. -/
@[expose] noncomputable def expBellPoly (ν n : ℕ) (t : ℕ → ℚ) : ℚ :=
  _root_.Combinatorics.incompleteBellPoly ν n t

/-- Definitional equation for `PaperLib.Combinatorics.expBellPoly`. -/
theorem expBellPoly_def (ν n : ℕ) (t : ℕ → ℚ) :
    expBellPoly ν n t =
      (ν.factorial : ℚ) / (n.factorial : ℚ) *
        ordBellPoly ν n (fun l ↦ t l / (l.factorial : ℚ)) := by
  rw [expBellPoly, _root_.Combinatorics.incompleteBellPoly_def]
  simp [div_eq_inv_mul]

/-- Base value of the exponential partial Bell polynomial at `ν = 0, n = 0`: $B_{0, 0}(t) = 1$. -/
theorem expBellPoly_zero_zero (t : ℕ → ℚ) : expBellPoly 0 0 t = 1 :=
  _root_.Combinatorics.incompleteBellPoly_zero_zero t

@[simp, grind =]
theorem expBellPoly_succ_zero (ν : ℕ) (t : ℕ → ℚ) : expBellPoly (ν + 1) 0 t = 0 :=
  _root_.Combinatorics.incompleteBellPoly_succ_zero ν t

@[simp, grind =]
theorem expBellPoly_zero_succ (n : ℕ) (t : ℕ → ℚ) : expBellPoly 0 (n + 1) t = 0 :=
  _root_.Combinatorics.incompleteBellPoly_zero_succ n t

/-- Vanishing above the diagonal: $B_{\nu, n}(t) = 0$ whenever $\nu < n$. -/
theorem expBellPoly_eq_zero_of_lt {ν n : ℕ} (h : ν < n) (t : ℕ → ℚ) : expBellPoly ν n t = 0 :=
  _root_.Combinatorics.incompleteBellPoly_eq_zero_of_lt h t

@[simp, grind =]
theorem expBellPoly_self (n : ℕ) (t : ℕ → ℚ) : expBellPoly n n t = t 1 ^ n :=
  _root_.Combinatorics.incompleteBellPoly_self n t

/-- Support congruence: $B_{\nu, n}(t)$ depends only on $t_1, \dots, t_\nu$. -/
theorem expBellPoly_congr {ν n : ℕ} {t₁ t₂ : ℕ → ℚ} (h : ∀ l, 1 ≤ l → l ≤ ν → t₁ l = t₂ l) :
    expBellPoly ν n t₁ = expBellPoly ν n t₂ :=
  _root_.Combinatorics.incompleteBellPoly_congr h

/-- Exponential partial Bell polynomial evaluated on truncated factorials
$t_\ell = \ell!\,\mathbf{1}_{1 \le \ell \le s + 1}$: for `n ≤ ν`,
$B_{\nu, n}(t) = \frac{\nu!}{n!} \binom{n}{\nu - n}_s$. -/
theorem expBellPoly_truncated_factorial {ν n : ℕ} (h : n ≤ ν) (s : ℕ) :
    expBellPoly ν n (fun l ↦ if 1 ≤ l ∧ l ≤ s + 1 then (l.factorial : ℚ) else 0) =
      (ν.factorial : ℚ) / (n.factorial : ℚ) * (bisnomial n (ν - n) s : ℚ) := by
  rw [expBellPoly_def]; congr 1
  have hord :
      ordBellPoly ν n
          (fun l ↦ (if 1 ≤ l ∧ l ≤ s + 1 then (l.factorial : ℚ) else 0) / (l.factorial : ℚ)) =
        ordBellPoly ν n (fun l ↦ if l ≤ s + 1 then (1 : ℚ) else 0) := by
    refine ordBellPoly_congr fun l hl1 _ ↦ ?_
    by_cases hls : l ≤ s + 1
    · have hfac : (l.factorial : ℚ) ≠ 0 := by positivity
      simp [hl1, hls, div_self hfac]
    · simp [hl1, hls]
  rw [hord, ← Polynomial.coeff_pow_sum_Icc (x := fun _ ↦ (1 : ℚ)) (s + 1) n ν]
  have hsum : ∑ m ∈ Finset.Icc 1 (s + 1), Polynomial.C (1 : ℚ) * Polynomial.X ^ m =
      Polynomial.X * ∑ j ∈ Finset.range (s + 1), (Polynomial.X : Polynomial ℚ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
      (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm; rw [map_one, one_mul, ← pow_succ', Nat.sub_add_cancel hm.1])
  rw [hsum, mul_pow, Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  have hmap :
      ((∑ j ∈ Finset.range (s + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ n).map
          (Nat.castRingHom ℚ) =
        (∑ j ∈ Finset.range (s + 1), (Polynomial.X : Polynomial ℚ) ^ j) ^ n := by
    simp only [Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_X]
  rw [← hmap, Polynomial.coeff_map, Nat.coe_castRingHom, ← bisnomial_eq_coeff]

/-- Exponential partial Bell polynomial evaluated on the full factorial sequence $t_\ell = \ell!$:
for `1 ≤ n` and `n ≤ ν`, $B_{\nu, n}(1!, 2!, \dots) = \frac{\nu!}{n!} \binom{\nu - 1}{\nu - n}$. -/
theorem expBellPoly_factorial {ν n : ℕ} (hn : 1 ≤ n) (h : n ≤ ν) :
    expBellPoly ν n (fun l ↦ (l.factorial : ℚ)) =
      (ν.factorial : ℚ) / (n.factorial : ℚ) * ((ν - 1).choose (ν - n) : ℚ) := by
  rw [expBellPoly_def]; congr 1
  have hord : ordBellPoly ν n (fun l ↦ (l.factorial : ℚ) / (l.factorial : ℚ)) =
      ordBellPoly ν n (fun _ ↦ (1 : ℚ)) :=
    ordBellPoly_congr fun l _ _ ↦ div_self (by positivity)
  rw [hord, ordBellPoly_const_one (by omega) hn]
  congr 1
  rw [← Nat.choose_symm (by omega : n - 1 ≤ ν - 1), show ν - 1 - (n - 1) = ν - n by omega]

end ExpBellPoly

/-! ### 2. Backward Differences and Polynomial Annihilation -/

section BackwardDifferences

/-- The backward difference operator $(\nabla_h f)(x) = f(x) - f(x - h)$ on $\mathbb{Z} \to M$. -/
def backwardDiff {M : Type*} [AddCommGroup M] (h : ℤ) (f : ℤ → M) (x : ℤ) : M :=
  f x - f (x - h)

/-- Definitional equation for `PaperLib.Combinatorics.backwardDiff`. -/
theorem backwardDiff_def {M : Type*} [AddCommGroup M] (h : ℤ) (f : ℤ → M) (x : ℤ) :
    backwardDiff h f x = f x - f (x - h) := by rfl

/-- Pointwise evaluation of `PaperLib.Combinatorics.backwardDiff`. -/
@[simp, grind =]
theorem backwardDiff_apply {M : Type*} [AddCommGroup M] (h : ℤ) (f : ℤ → M) (x : ℤ) :
    backwardDiff h f x = f x - f (x - h) := by rfl

/-- Commutativity of backward difference operators:
$\nabla_{h_1} \nabla_{h_2} = \nabla_{h_2} \nabla_{h_1}$. -/
theorem backwardDiff_comm {M : Type*} [AddCommGroup M] (h₁ h₂ : ℤ) (f : ℤ → M) :
    backwardDiff h₁ (backwardDiff h₂ f) = backwardDiff h₂ (backwardDiff h₁ f) := by
  funext x; simp only [backwardDiff_apply]; rw [sub_right_comm x h₁ h₂]; abel

/-- Vanishing of the zero-step backward difference: $\nabla_0 f = 0$. -/
theorem backwardDiff_zero_step {M : Type*} [AddCommGroup M] (f : ℤ → M) (x : ℤ) :
    backwardDiff 0 f x = 0 := by simp [backwardDiff_apply]

/-- Vanishing of the backward difference on constant functions. -/
theorem backwardDiff_const {M : Type*} [AddCommGroup M] (h : ℤ) (c : M) (x : ℤ) :
    backwardDiff h (fun _ ↦ c) x = 0 := by simp [backwardDiff_apply]

/-- Additivity of `backwardDiff`. -/
theorem backwardDiff_add {M : Type*} [AddCommGroup M] (h : ℤ) (f g : ℤ → M) (x : ℤ) :
    backwardDiff h (fun z ↦ f z + g z) x = backwardDiff h f x + backwardDiff h g x := by
  simp only [backwardDiff_apply]; abel

/-- Subtractivity of `backwardDiff`. -/
theorem backwardDiff_sub {M : Type*} [AddCommGroup M] (h : ℤ) (f g : ℤ → M) (x : ℤ) :
    backwardDiff h (fun z ↦ f z - g z) x = backwardDiff h f x - backwardDiff h g x := by
  simp only [backwardDiff_apply]; abel

/-- Compatibility of `backwardDiff` with integer scalar multiplication. -/
theorem backwardDiff_zsmul {M : Type*} [AddCommGroup M] (h c : ℤ) (f : ℤ → M) (x : ℤ) :
    backwardDiff h (fun z ↦ c • f z) x = c • backwardDiff h f x := by
  simp only [backwardDiff_apply, smul_sub]

/-- Iterated backward difference over a finite set of step indices `t : Finset ι`:
$(\nabla_t f)(x) = \sum_{I \subseteq t} (-1)^{|I|} f\!\left(x - \sum_{i \in I} h_i\right)$. -/
def finsetBackwardDiff {ι : Type*} {M : Type*} [AddCommGroup M] (t : Finset ι) (h : ι → ℤ)
    (f : ℤ → M) (x : ℤ) : M :=
  ∑ I ∈ t.powerset, (-1 : ℤ) ^ #I • f (x - ∑ i ∈ I, h i)

/-- Definitional equation for `PaperLib.Combinatorics.finsetBackwardDiff`. -/
theorem finsetBackwardDiff_def {ι : Type*} {M : Type*} [AddCommGroup M] (t : Finset ι)
    (h : ι → ℤ) (f : ℤ → M) (x : ℤ) :
    finsetBackwardDiff t h f x = ∑ I ∈ t.powerset, (-1 : ℤ) ^ #I • f (x - ∑ i ∈ I, h i) := by rfl

@[simp, grind =]
theorem finsetBackwardDiff_empty {ι : Type*} {M : Type*} [AddCommGroup M] (h : ι → ℤ)
    (f : ℤ → M) (x : ℤ) : finsetBackwardDiff (∅ : Finset ι) h f x = f x := by
  simp [finsetBackwardDiff_def]

/-- Insertion recurrence for `finsetBackwardDiff`: inserting `a ∉ t` applies
`backwardDiff (h a)`. -/
theorem finsetBackwardDiff_insert {ι : Type*} [DecidableEq ι] {M : Type*} [AddCommGroup M]
    {a : ι} {t : Finset ι} (ha : a ∉ t) (h : ι → ℤ) (f : ℤ → M) (x : ℤ) :
    finsetBackwardDiff (insert a t) h f x = finsetBackwardDiff t h (backwardDiff (h a) f) x := by
  rw [finsetBackwardDiff_def, finsetBackwardDiff_def, Finset.powerset_insert]
  have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]; intro I hI hI'
    rcases Finset.mem_image.mp hI' with ⟨J, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hI (Finset.mem_insert_self a J))
  rw [Finset.sum_union hdisj]
  have himg : ∑ I ∈ t.powerset.image (insert a), (-1 : ℤ) ^ #I • f (x - ∑ i ∈ I, h i) =
      ∑ J ∈ t.powerset, -((-1 : ℤ) ^ #J • f (x - ∑ i ∈ J, h i - h a)) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have haJ : a ∉ J := fun hmem ↦ ha (Finset.mem_powerset.mp hJ hmem)
      rw [Finset.card_insert_of_notMem haJ, Finset.sum_insert haJ, pow_succ, mul_neg_one, neg_smul]
      congr 2; rw [sub_add_eq_sub_sub, sub_right_comm]
    · intro J₁ hJ₁ J₂ hJ₂ heq
      have ha₁ : a ∉ J₁ := fun hmem ↦ ha (Finset.mem_powerset.mp hJ₁ hmem)
      have ha₂ : a ∉ J₂ := fun hmem ↦ ha (Finset.mem_powerset.mp hJ₂ hmem)
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
        congrArg (fun S : Finset ι ↦ S.erase a) heq
  rw [himg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ ↦ by rw [backwardDiff_apply, smul_sub, ← sub_eq_add_neg]

/-- Iterated backward difference over all elements of a finite type `ι`. -/
def iteratedBackwardDiff {ι : Type*} [Fintype ι] {M : Type*} [AddCommGroup M] (h : ι → ℤ)
    (f : ℤ → M) (x : ℤ) : M :=
  finsetBackwardDiff Finset.univ h f x

/-- Definitional equation for `PaperLib.Combinatorics.iteratedBackwardDiff`. -/
theorem iteratedBackwardDiff_def {ι : Type*} [Fintype ι] {M : Type*} [AddCommGroup M]
    (h : ι → ℤ) (f : ℤ → M) (x : ℤ) :
    iteratedBackwardDiff h f x = ∑ I : Finset ι, (-1 : ℤ) ^ #I • f (x - ∑ i ∈ I, h i) := by
  rw [iteratedBackwardDiff, finsetBackwardDiff_def, Finset.powerset_univ]

private lemma coeff_X_sub_C_pow {R : Type*} [CommRing R] (c : R) (m k : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ m).coeff k =
      if k ≤ m then (m.choose k : R) * (-c) ^ (m - k) else 0 := by
  have hsub : Polynomial.X - Polynomial.C c = Polynomial.X + Polynomial.C (-c) := by
    rw [map_neg, sub_eq_add_neg]
  rw [hsub, add_pow, ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (Polynomial.lcoeff R k)
        (Polynomial.X ^ j * Polynomial.C (-c) ^ (m - j) * (m.choose j : Polynomial R)) =
        if j = k then (m.choose k : R) * (-c) ^ (m - k) else 0 := by
    intro j _
    rw [Polynomial.lcoeff_apply, ← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul,
      mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp [mul_comm]
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hkm
  · rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
  · rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k,
      ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at h; omega]

private lemma coeff_polyBackwardDiff_eq_zero_of_le {R : Type*} [CommRing R] (p : Polynomial R)
    (c : R) {k : ℕ} (hk : p.natDegree ≤ k) :
    (p - p.comp (Polynomial.X - Polynomial.C c)).coeff k = 0 := by
  rw [Polynomial.coeff_sub]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply,
    map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [Polynomial.lcoeff_apply, Polynomial.lcoeff_apply, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul, coeff_X_sub_C_pow]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hlt : ¬ k ≤ m := by omega
    simp [Ne.symm hmk, hlt]

/-- Constant polynomials are annihilated by `p ↦ p - p.comp (X - C c)`. -/
theorem polyBackwardDiff_eq_zero_of_natDegree_eq_zero {R : Type*} [CommRing R] {p : Polynomial R}
    (hp : p.natDegree = 0) (c : R) : p - p.comp (Polynomial.X - Polynomial.C c) = 0 := by
  ext k; rw [Polynomial.coeff_zero]; exact coeff_polyBackwardDiff_eq_zero_of_le p c (by omega)

/-- Degree drop under polynomial backward difference: if `1 ≤ p.natDegree`, then
`(p - p.comp (X - C c)).natDegree < p.natDegree`. -/
theorem polyBackwardDiff_natDegree_lt {R : Type*} [CommRing R] {p : Polynomial R}
    (hp : 1 ≤ p.natDegree) (c : R) :
    (p - p.comp (Polynomial.X - Polynomial.C c)).natDegree < p.natDegree := by
  by_cases h0 : p - p.comp (Polynomial.X - Polynomial.C c) = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · by_contra hge
    push Not at hge
    exact Polynomial.leadingCoeff_ne_zero.mpr h0 (coeff_polyBackwardDiff_eq_zero_of_le p c hge)

/-- Exact degree drop by `1` over `ℚ` for any nonzero integer step `h ≠ 0`:
if `1 ≤ p.natDegree` and `h ≠ 0`, then
`(p - p.comp (X - C (h : ℚ))).natDegree = p.natDegree - 1`. -/
theorem polyBackwardDiff_natDegree_eq_sub_one {p : Polynomial ℚ} (hp : 1 ≤ p.natDegree)
    {h : ℤ} (hh : h ≠ 0) :
    (p - p.comp (Polynomial.X - Polynomial.C (h : ℚ))).natDegree = p.natDegree - 1 := by
  set d : ℕ := p.natDegree
  have hle : (p - p.comp (Polynomial.X - Polynomial.C (h : ℚ))).natDegree ≤ d - 1 :=
    Nat.le_pred_of_lt (polyBackwardDiff_natDegree_lt hp (h : ℚ))
  have hcoeff : (p - p.comp (Polynomial.X - Polynomial.C (h : ℚ))).coeff (d - 1) =
      p.coeff d * (d : ℚ) * (h : ℚ) := by
    rw [Polynomial.coeff_sub]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply,
      map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single d]
    · rw [Polynomial.lcoeff_apply, Polynomial.lcoeff_apply, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul, coeff_X_sub_C_pow,
        ite_eq_right_iff.mpr (by omega : d - 1 = d → _),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : d - 1 ≤ d) hn),
        show d - (d - 1) = 1 by omega, pow_one,
        Nat.choose_symm_of_eq_add (show d = d - 1 + 1 by omega), Nat.choose_one_right]
      ring
    · intro m hm hmd
      rw [Finset.mem_range] at hm
      rw [Polynomial.lcoeff_apply, Polynomial.lcoeff_apply, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul, coeff_X_sub_C_pow]
      by_cases hm1 : m = d - 1
      · subst hm1; simp
      · have hlt : ¬ d - 1 ≤ m := by omega
        simp [Ne.symm hm1, hlt]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  have hne : (p - p.comp (Polynomial.X - Polynomial.C (h : ℚ))).coeff (d - 1) ≠ 0 := by
    rw [hcoeff]
    have hp0 : p ≠ 0 := fun hz ↦ by
      have : d = 0 := by simp [d, hz]
      omega
    exact mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      (Nat.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr hh)
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

/-- Iterated backward difference annihilation of polynomials: for any `p : Polynomial ℚ` with
`p.natDegree < Fintype.card ι` and any step vector `h : ι → ℤ`,
`iteratedBackwardDiff h (fun z ↦ p.eval (z : ℚ)) x = 0`. -/
theorem iteratedBackwardDiff_poly_eval_eq_zero {ι : Type*} [Fintype ι] (h : ι → ℤ)
    {p : Polynomial ℚ} (hp : p.natDegree < Fintype.card ι) (x : ℤ) :
    iteratedBackwardDiff h (fun z : ℤ ↦ p.eval (z : ℚ)) x = 0 := by
  classical
  have hmain : ∀ (t : Finset ι) (q : Polynomial ℚ),
      q.natDegree < #t → ∀ y : ℤ, finsetBackwardDiff t h (fun z : ℤ ↦ q.eval (z : ℚ)) y = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro q hq; simp at hq
    | insert a s ha ih =>
      intro q hq y
      rw [finsetBackwardDiff_insert ha]
      have heval : backwardDiff (h a) (fun z : ℤ ↦ q.eval (z : ℚ)) =
          fun z : ℤ ↦ (q - q.comp (Polynomial.X - Polynomial.C (h a : ℚ))).eval (z : ℚ) := by
        funext z; simp [backwardDiff_apply, Polynomial.eval_sub, Polynomial.eval_comp]
      rw [heval]
      by_cases hdeg0 : q.natDegree = 0
      · rw [polyBackwardDiff_eq_zero_of_natDegree_eq_zero hdeg0]; simp [finsetBackwardDiff_def]
      · have hdrop := polyBackwardDiff_natDegree_lt (by omega : 1 ≤ q.natDegree) (h a : ℚ)
        rw [Finset.card_insert_of_notMem ha] at hq
        exact ih _ (by omega) y
  exact hmain Finset.univ p (by simpa using hp) x

end BackwardDifferences

/-! ### 3. Discrete Box Spline Identity and Polynomial-Convention Transforms -/

section PolynomialConvention

/-- Discrete box spline base function $B_n(x) = \binom{x + n - 1}{n - 1}_{\mathrm{elem}}$. -/
def boxSplineBase (n : ℕ) (x : ℤ) : ℤ :=
  elemChoose (x + ((n - 1 : ℕ) : ℤ)) (n - 1)

/-- Definitional equation for `PaperLib.Combinatorics.boxSplineBase`. -/
theorem boxSplineBase_def (n : ℕ) (x : ℤ) :
    boxSplineBase n x = elemChoose (x + ((n - 1 : ℕ) : ℤ)) (n - 1) := by rfl

/-- Discrete box spline identity: the iterated backward difference of `boxSplineBase n` along step
lengths $s_i + 1$ recovers the capacity-bounded weak composition count $R_{\bm{s}}(k)$. -/
theorem iteratedBackwardDiff_boxSplineBase_eq_boundedCompCount {ι : Type*} [Fintype ι] [Nonempty ι]
    (s : ι → ℕ) (k : ℕ) :
    iteratedBackwardDiff (fun i ↦ (s i : ℤ) + 1) (boxSplineBase (Fintype.card ι)) (k : ℤ) =
      (boundedCompCount s k : ℤ) := by
  rw [iteratedBackwardDiff_def, boundedCompCount_eq_sum_powerset]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [smul_eq_mul, boxSplineBase_def]

/-- Full polynomial-convention vanishing: for every nonempty finite type `ι` (`n = Fintype.card ι`),
capacity profile `s : ι → ℕ`, and integer `k : ℤ`,
$$\sum_{I \subseteq \iota} (-1)^{|I|}
  \binom{k - \sum_{i \in I} (s_i + 1) + n - 1}{n - 1}_{\mathrm{poly}} = 0.$$ -/
theorem sum_powerset_ringChoose_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (s : ι → ℕ) (k : ℤ) :
    ∑ I : Finset ι,
        (-1 : ℤ) ^ #I *
          Ring.choose (k - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
            (Fintype.card ι - 1) = 0 := by
  set n : ℕ := Fintype.card ι
  have hn : 1 ≤ n := Fintype.card_pos
  set p : Polynomial ℚ :=
    Polynomial.C (((n - 1).factorial : ℚ)⁻¹) *
      (descPochhammer ℚ (n - 1)).comp (Polynomial.X + Polynomial.C ((n - 1 : ℕ) : ℚ))
  have hp_deg : p.natDegree < n := by
    have hcomp_deg :
        ((descPochhammer ℚ (n - 1)).comp (Polynomial.X + Polynomial.C ((n - 1 : ℕ) : ℚ))).natDegree
          ≤ n - 1 := by
      calc
        _ ≤ (descPochhammer ℚ (n - 1)).natDegree *
              (Polynomial.X + Polynomial.C ((n - 1 : ℕ) : ℚ)).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ (n - 1) * 1 := by
            rw [descPochhammer_natDegree]
            exact Nat.mul_le_mul_left _ ((Polynomial.natDegree_add_le _ _).trans (by simp))
        _ = n - 1 := Nat.mul_one _
    exact lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans hcomp_deg) (by omega)
  have heval : ∀ z : ℤ,
      p.eval (z : ℚ) = (Ring.choose (z + ((n - 1 : ℕ) : ℤ)) (n - 1) : ℚ) := by
    intro z
    have hmap : (Ring.choose (z + ((n - 1 : ℕ) : ℤ)) (n - 1) : ℚ) =
        Ring.choose ((z : ℚ) + ((n - 1 : ℕ) : ℚ)) (n - 1) := by
      simp
    rw [hmap, Ring.choose_eq_smul, smul_eq_mul]
    simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X]
    congr 1
    have hpoch : ∀ (m : ℕ) (r : ℚ),
        (descPochhammer ℚ m).eval r = (descPochhammer ℤ m).smeval r := by
      intro m r
      induction m with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
          Polynomial.smeval_mul, ih]
        simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    exact hpoch (n - 1) ((z : ℚ) + ((n - 1 : ℕ) : ℚ))
  have hann := iteratedBackwardDiff_poly_eval_eq_zero (fun i : ι ↦ (s i : ℤ) + 1) hp_deg k
  rw [iteratedBackwardDiff_def] at hann
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, ← hann, Int.cast_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [zsmul_eq_mul, heval, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  simpa only [Int.coe_castRingHom, map_add, map_sub, map_sum, map_one, map_natCast,
    Int.cast_sub, Int.cast_sum, Int.cast_add, Int.cast_natCast, Int.cast_one] using
    Ring.map_choose (Int.castRingHom ℚ)
      (k - ∑ i ∈ I, ((s i : ℤ) + 1) + ((n - 1 : ℕ) : ℤ)) (n - 1)

/-- Polynomial-convention tail-sum inversion: the sum of polynomial-convention terms over subsets
`I` exceeding `k` (where `elemChoose` vanishes) equals `-(boundedCompCount s k : ℤ)`. -/
theorem sum_powerset_tail_ringChoose {ι : Type*} [Fintype ι] [Nonempty ι]
    (s : ι → ℕ) (k : ℕ) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset ι ↦ (k : ℤ) < ∑ i ∈ I, ((s i : ℤ) + 1)),
        (-1 : ℤ) ^ #I *
          Ring.choose ((k : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
            (Fintype.card ι - 1) =
      -(boundedCompCount s k : ℤ) := by
  have hvanish := sum_powerset_ringChoose_eq_zero s (k : ℤ)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun I : Finset ι ↦ (k : ℤ) < ∑ i ∈ I, ((s i : ℤ) + 1))] at hvanish
  have hhead :
      ∑ I ∈ Finset.univ.filter (fun I : Finset ι ↦ ¬ (k : ℤ) < ∑ i ∈ I, ((s i : ℤ) + 1)),
          (-1 : ℤ) ^ #I *
            Ring.choose ((k : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
              (Fintype.card ι - 1) =
        (boundedCompCount s k : ℤ) := by
    rw [boundedCompCount_eq_sum_powerset]
    calc
      _ = ∑ I ∈ Finset.univ.filter (fun I : Finset ι ↦ ¬ (k : ℤ) < ∑ i ∈ I, ((s i : ℤ) + 1)),
            (-1 : ℤ) ^ #I *
              elemChoose ((k : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
                (Fintype.card ι - 1) :=
          Finset.sum_congr rfl fun I hI ↦ by
            rw [Finset.mem_filter] at hI; rw [elemChoose_eq_ring_choose_of_nonneg (by omega)]
      _ = ∑ I : Finset ι,
            (-1 : ℤ) ^ #I *
              elemChoose ((k : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
                (Fintype.card ι - 1) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun I _ hInot ↦ ?_
          rw [Finset.mem_filter] at hInot; push Not at hInot
          have hlt : (k : ℤ) < ∑ i ∈ I, ((s i : ℤ) + 1) := hInot (Finset.mem_univ I)
          rw [(elemChoose_eq_zero_iff _ _).mpr (by omega), mul_zero]
  linarith

/-- Simplex reciprocity for `Ring.choose`: for `1 ≤ n` and `1 ≤ k`,
$(-1)^{n - 1} \binom{-k + n - 1}{n - 1}_{\mathrm{poly}} = \binom{k - 1}{n - 1}$. -/
theorem simplex_reciprocity {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (-1 : ℤ) ^ (n - 1) * Ring.choose (-(k : ℤ) + ((n - 1 : ℕ) : ℤ)) (n - 1) =
      ((k - 1).choose (n - 1) : ℤ) := by
  have hneg : Ring.choose (-(k : ℤ) + ((n - 1 : ℕ) : ℤ)) (n - 1) =
      Ring.choose (-((k : ℤ) - ((n - 1 : ℕ) : ℤ))) (n - 1) := by congr 1; ring
  rw [hneg, Ring.choose_neg, show (k : ℤ) - ((n - 1 : ℕ) : ℤ) + ((n - 1 : ℕ) : ℤ) - 1 =
      ((k - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast]
  rcases Nat.even_or_odd (n - 1) with he | ho
  · rw [he.neg_one_pow, Int.negOnePow_even _ (by simpa using he), one_smul, one_mul]
  · rw [ho.neg_one_pow, Int.negOnePow_odd _ (by simpa using ho), Units.neg_smul, one_smul,
      mul_neg, neg_one_mul, neg_neg]

/-- Inhomogeneous proper-subset polynomial-convention transform: for nonempty `ι`
(`n = Fintype.card ι`) and `k ≤ ∑ i, s i`,
$$\sum_{I \subsetneq \iota} (-1)^{|I|}
  \binom{k - \sum_{i \in I} (s_i + 1) + n - 1}{n - 1}_{\mathrm{poly}}
  = \binom{\sum_i s_i - k + n - 1}{n - 1}.$$ -/
theorem sum_proper_powerset_ringChoose {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s : ι → ℕ} {k : ℕ} (hk : k ≤ ∑ i, s i) :
    ∑ I ∈ (Finset.univ : Finset (Finset ι)).erase Finset.univ,
        (-1 : ℤ) ^ #I *
          Ring.choose ((k : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
            (Fintype.card ι - 1) =
      (((∑ i, s i) - k + Fintype.card ι - 1).choose (Fintype.card ι - 1) : ℤ) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hvanish := sum_powerset_ringChoose_eq_zero s (k : ℤ)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ), Finset.card_univ] at hvanish
  have hsub :
      ∑ I ∈ (Finset.univ : Finset (Finset ι)).erase Finset.univ,
          (-1 : ℤ) ^ #I *
            Ring.choose ((k : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
              (Fintype.card ι - 1) =
        -((-1 : ℤ) ^ Fintype.card ι *
          Ring.choose ((k : ℤ) - ∑ i : ι, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
            (Fintype.card ι - 1)) := by linarith
  rw [hsub, ← neg_mul, show -((-1 : ℤ) ^ Fintype.card ι) = (-1 : ℤ) ^ (Fintype.card ι - 1) by
    conv_lhs => rw [show Fintype.card ι = (Fintype.card ι - 1) + 1 by omega, pow_succ]
    ring]
  have harg : (k : ℤ) - ∑ i : ι, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ) =
      -(((∑ i, s i) - k + Fintype.card ι : ℕ) : ℤ) + ((Fintype.card ι - 1 : ℕ) : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_sub hk]; push_cast; ring
  rw [harg]
  exact simplex_reciprocity hcard (by omega)

/-- Exact characterization of when the polynomial-convention proper-subset sum agrees with
`boundedCompCount s k`: for nonempty `ι` and `k ≤ ∑ i, s i`, agreement holds iff
`∀ i, (∑ j, s j) - k ≤ s i`. -/
theorem sum_proper_powerset_ringChoose_eq_boundedCompCount_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {s : ι → ℕ} {k : ℕ} (hk : k ≤ ∑ i, s i) :
    (∑ I ∈ (Finset.univ : Finset (Finset ι)).erase Finset.univ,
        (-1 : ℤ) ^ #I *
          Ring.choose ((k : ℤ) - ∑ i ∈ I, ((s i : ℤ) + 1) + ((Fintype.card ι - 1 : ℕ) : ℤ))
            (Fintype.card ι - 1)) = (boundedCompCount s k : ℤ) ↔
      ∀ i, (∑ j, s j) - k ≤ s i := by
  rw [sum_proper_powerset_ringChoose hk, eq_comm, Nat.cast_inj]
  exact boundedCompCount_eq_choose_sub_iff hk

/-- Homogeneous proper-subset polynomial-convention transform: for `1 ≤ n` and `k ≤ n * s`,
$$\sum_{j = 0}^{n - 1} (-1)^j \binom{n}{j}
  \binom{k - j(s + 1) + n - 1}{n - 1}_{\mathrm{poly}}
  = \binom{n s - k + n - 1}{n - 1}.$$ -/
theorem sum_range_ringChoose {n : ℕ} (hn : 1 ≤ n) {k s : ℕ} (hk : k ≤ n * s) :
    ∑ j ∈ Finset.range n,
        (-1 : ℤ) ^ j * (n.choose j : ℤ) *
          Ring.choose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ)) (n - 1) =
      ((n * s - k + n - 1).choose (n - 1) : ℤ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hprop := sum_proper_powerset_ringChoose (s := fun _ : Fin n ↦ s) (k := k) (by simpa using hk)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    nsmul_eq_mul] at hprop
  rw [← hprop]; symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : Finset (Fin n) ↦ #I) (t := Finset.range n)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hfilt :
        ((Finset.univ : Finset (Finset (Fin n))).erase Finset.univ).filter (fun I ↦ #I = j) =
          (Finset.univ : Finset (Fin n)).powersetCard j := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hcard ↦ ⟨fun hu ↦ by
        rw [hu, Finset.card_univ, Fintype.card_fin] at hcard; omega, hcard⟩⟩
    rw [hfilt, Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro I hI
    rw [Finset.mem_erase] at hI; rw [Finset.mem_range]
    have hle : #I ≤ n := by simpa using Finset.card_le_univ I
    have hne : #I ≠ n := fun heq ↦ hI.1 (Finset.eq_univ_of_card I (by simpa using heq))
    omega

/-- Nontrivial interior witness showing that the polynomial-convention proper-subset sum strictly
disagrees with `bisnomial` when the boundary condition fails: at `n = 3, s = 1, k = 1`,
`bisnomial 3 1 1 = 3` whereas the polynomial-convention proper-subset sum equals `6`. -/
theorem exists_polynomialConvention_disagreement :
    ∃ n k s : ℕ, 1 ≤ n ∧ k ≤ n * s ∧
      (∑ j ∈ Finset.range n,
          (-1 : ℤ) ^ j * (n.choose j : ℤ) *
            Ring.choose ((k : ℤ) - (j : ℤ) * ((s : ℤ) + 1) + ((n - 1 : ℕ) : ℤ)) (n - 1)) ≠
        (bisnomial n k s : ℤ) := by
  refine ⟨3, 1, 1, by decide, by decide, ?_⟩
  rw [sum_range_ringChoose (by decide) (by decide), bisnomial_one_right]; decide

end PolynomialConvention

end PaperLib.Combinatorics

namespace Combinatorics

/-- Sum of exponential partial Bell polynomials over $\mathbb{Q}$ recovers the complete exponential
Bell polynomial: $\sum_{k=0}^{n} B_{n, k}(b) = B_n(b)$. -/
theorem sum_expBellPoly_eq_completeBellPoly (n : ℕ) (b : ℕ → ℚ) :
    ∑ k ∈ Finset.range (n + 1), PaperLib.Combinatorics.expBellPoly n k b =
      completeBellPoly n b := by
  simp_rw [PaperLib.Combinatorics.expBellPoly, ← completeBellPoly_def]

end Combinatorics
