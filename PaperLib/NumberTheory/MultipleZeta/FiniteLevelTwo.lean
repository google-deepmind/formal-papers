module

public import PaperLib.NumberTheory.MultipleZeta.FiniteDoubleShuffle

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.FieldTheory.Finite.Basic

/-!
# Level-Two Finite Multiple Zeta Identities and Lehmer's Congruence

This module develops foundational algebraic and congruential identities for level-two finite
multiple zeta values $\zeta_{\mathcal{A}}^{(2)}(k_1, \dots, k_r) \in \mathcal{A}$ (represented at
each prime $p$ by the half-range truncated multiple harmonic sum
$H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(k_1, \dots, k_r)$):

1. **List-indexed level-two values and harmonic stuffle product**: the list-indexed interface
   `MultipleZeta.finiteMultipleZetaLevelTwoList`, its primewise representation, low-depth
   evaluations, the index-level harmonic stuffle product
   `MultipleZeta.finiteMultipleZetaLevelTwoList_mul`, depth-one specializations, and the
   Hoffman-algebra stuffle homomorphism
   `MultipleZeta.hoffmanEval_finiteMultipleZetaLevelTwo_stuffle` on $\mathfrak{H}^1$.
2. **Even-weight vanishing**: pairing $n$ with $p - n$ in $\{1, \dots, p - 1\}$ yields
   $H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(2m) = 0$ for every prime $p > 2m + 1$ with $m \ge 1$,
   and hence $\zeta_{\mathcal{A}}^{(2)}(2m) = 0$ in $\mathcal{A}$ (Kaneko--Murakami--Yoshihara).
3. **Odd-weight alternating half-range harmonic identity**: splitting $\{1, \dots, p - 1\}$ into
   even and odd parts yields
   $\sum_{a=1}^{(p-1)/2} (-1)^a a^{-r} = 2^{-r} H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(r)$ in
   $\mathbb{Z}/p\mathbb{Z}$ for every prime $p$ and every odd $r \in \mathbb{N}$.
4. **Lehmer's congruence and Bernoulli evaluation**: combining Fermat's little theorem, Faulhaber's
   power-sum formula, $p$-integrality of Bernoulli numbers $B_j$ for $j < p - 1$, and the
   Bernoulli-polynomial duplication identity at $1/2$ establishes
   $H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(k) = \frac{2 - 2^k}{k} B_{p-k}$ in
   $\mathbb{Z}/p\mathbb{Z}$ for all $k \ge 2$ with $k + 1 < p$, and therefore
   $\zeta_{\mathcal{A}}^{(2)}(k) = (2 - 2^k) Z_{\mathcal{A}}(k)$ in $\mathcal{A}$ for every
   $k \ge 2$, together with concrete evaluation and sharpness witnesses at $p = 5$.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `MultipleZeta.finiteMultipleZetaLevelTwoList`: list-indexed level-two finite multiple zeta value
  $\zeta_{\mathcal{A}}^{(2)}(k_1, \dots, k_r) \in \mathcal{A}$.
- `MultipleZeta.finiteMultipleZetaLevelTwoList_mul`,
  `MultipleZeta.hoffmanEval_finiteMultipleZetaLevelTwo_stuffle`: harmonic stuffle product for
  level-two finite multiple zeta values at index level and on $\mathfrak{H}^1$.
- `MultipleZeta.truncatedMultipleHarmonicSum_half_zmod_even_eq_zero`,
  `MultipleZeta.finiteMultipleZetaLevelTwo_two_mul`,
  `MultipleZeta.finiteMultipleZetaLevelTwo_of_even_pos`: even-weight vanishing modulo primes and
  in $\mathcal{A}$.
- `MultipleZeta.sum_neg_one_pow_inv_pow_half_zmod`: odd-weight alternating half-range harmonic sum
  identity in $\mathbb{Z}/p\mathbb{Z}$.
- `MultipleZeta.truncatedMultipleHarmonicSum_half_zmod_eq_bernoulli`,
  `MultipleZeta.finiteMultipleZetaLevelTwo_eq_bernoulli`,
  `MultipleZeta.finiteMultipleZetaLevelTwo_two_mul_add_one`: Lehmer's congruence for half-range
  harmonic sums and the Bernoulli evaluation of $\zeta_{\mathcal{A}}^{(2)}(k)$ in $\mathcal{A}$.

## References

* Zhenlu Wang, *Refined sum formulas for finite multiple zeta values of level two*,
  arXiv:2609.23562 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

/-! ### Section 1: List-Indexed Level-Two FMZVs and Harmonic Stuffle Product -/

section LevelTwoListStuffle

/-- List-indexed level-two finite multiple zeta value
$\zeta_{\mathcal{A}}^{(2)}(k_1, \dots, k_r) \in \mathcal{A}$, defined as
`finiteMultipleZetaLevelTwo k.get`. -/
def finiteMultipleZetaLevelTwoList (k : List ℕ) : KanekoZagierRing :=
  finiteMultipleZetaLevelTwo k.get

/-- Definitional expansion of `finiteMultipleZetaLevelTwoList k` as
`finiteMultipleZetaLevelTwo k.get`. -/
lemma finiteMultipleZetaLevelTwoList_def (k : List ℕ) :
    finiteMultipleZetaLevelTwoList k = finiteMultipleZetaLevelTwo k.get := by
  rw [finiteMultipleZetaLevelTwoList]

/-- Primewise representation of `finiteMultipleZetaLevelTwoList k` via
`truncatedMultipleHarmonicList` at upper bound $(p - 1) / 2$. -/
theorem finiteMultipleZetaLevelTwoList_eq_mkKanekoZagier (k : List ℕ) :
    finiteMultipleZetaLevelTwoList k =
      mkKanekoZagier fun p ↦
        let : Fact p.val.Prime := ⟨p.property⟩
        truncatedMultipleHarmonicList (ZMod p.val) ((p.val - 1) / 2) k := by
  rw [finiteMultipleZetaLevelTwoList_def, finiteMultipleZetaLevelTwo_def]
  refine congr_arg mkKanekoZagier ?_
  ext p
  let : Fact p.val.Prime := ⟨p.property⟩
  exact (truncatedMultipleHarmonicList_def (ZMod p.val) ((p.val - 1) / 2) k).symm

/-- At the empty list `[]`, `finiteMultipleZetaLevelTwoList []` equals $1$. -/
@[simp, grind =]
theorem finiteMultipleZetaLevelTwoList_nil : finiteMultipleZetaLevelTwoList [] = 1 := by
  rw [finiteMultipleZetaLevelTwoList_def]
  exact finiteMultipleZetaLevelTwo_depth_zero [].get

/-- At a singleton list `[a]`, `finiteMultipleZetaLevelTwoList [a]` coincides with
`finiteMultipleZetaLevelTwo ![a]`. -/
@[simp, grind =]
theorem finiteMultipleZetaLevelTwoList_singleton (a : ℕ) :
    finiteMultipleZetaLevelTwoList [a] = finiteMultipleZetaLevelTwo ![a] := by
  rw [finiteMultipleZetaLevelTwoList_def]
  congr 1
  ext i
  fin_cases i
  rfl

/-- At a two-element list `[a, b]`, `finiteMultipleZetaLevelTwoList [a, b]` coincides with
`finiteMultipleZetaLevelTwo ![a, b]`. -/
@[simp, grind =]
theorem finiteMultipleZetaLevelTwoList_pair (a b : ℕ) :
    finiteMultipleZetaLevelTwoList [a, b] = finiteMultipleZetaLevelTwo ![a, b] := by
  rw [finiteMultipleZetaLevelTwoList_def]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- **Harmonic stuffle relation for level-two finite multiple zeta values**: for all positive
integer tuples $u, v \in \mathrm{List}\,\mathbb{N}_+$,
$$\zeta_{\mathcal{A}}^{(2)}(u)\,\zeta_{\mathcal{A}}^{(2)}(v) =
  \sum_{w \in u * v} \zeta_{\mathcal{A}}^{(2)}(w).$$ -/
theorem finiteMultipleZetaLevelTwoList_mul (u v : List ℕ+) :
    finiteMultipleZetaLevelTwoList (u.map PNat.val) *
        finiteMultipleZetaLevelTwoList (v.map PNat.val) =
      ((indexStuffle u v).map fun w ↦
        finiteMultipleZetaLevelTwoList (w.map PNat.val)).sum := by
  have hsum_mk (L : List (List ℕ+)) :
      (L.map fun w ↦ finiteMultipleZetaLevelTwoList (w.map PNat.val)).sum =
        mkKanekoZagier fun p ↦
          let : Fact p.val.Prime := ⟨p.property⟩
          (L.map fun w ↦
            truncatedMultipleHarmonicList (ZMod p.val) ((p.val - 1) / 2) (w.map PNat.val)).sum := by
    induction L with
    | nil => exact mkKanekoZagier.map_zero.symm
    | cons w rest ih =>
      rw [List.map_cons, List.sum_cons, ih, finiteMultipleZetaLevelTwoList_eq_mkKanekoZagier,
        ← map_add]
      rfl
  rw [finiteMultipleZetaLevelTwoList_eq_mkKanekoZagier,
    finiteMultipleZetaLevelTwoList_eq_mkKanekoZagier, ← map_mul, hsum_mk]
  refine congr_arg mkKanekoZagier ?_
  ext p
  let : Fact p.val.Prime := ⟨p.property⟩
  exact truncatedMultipleHarmonicSum_mul (ZMod p.val) ((p.val - 1) / 2) u v

/-- Depth-one specialization of the level-two harmonic stuffle product against an arbitrary
positive index list $v \in \mathrm{List}\,\mathbb{N}_+$. -/
theorem finiteMultipleZetaLevelTwo_singleton_mul_list (a : ℕ+) (v : List ℕ+) :
    finiteMultipleZetaLevelTwo ![a.val] *
        finiteMultipleZetaLevelTwoList (v.map PNat.val) =
      ((indexStuffle [a] v).map fun w ↦
        finiteMultipleZetaLevelTwoList (w.map PNat.val)).sum := by
  simpa only [List.map_singleton, finiteMultipleZetaLevelTwoList_singleton] using
    finiteMultipleZetaLevelTwoList_mul [a] v

/-- Depth-two harmonic stuffle identity for depth-one level-two finite multiple zeta values:
for all integers $a, b \ge 1$,
$$\zeta_{\mathcal{A}}^{(2)}(a)\,\zeta_{\mathcal{A}}^{(2)}(b) =
  \zeta_{\mathcal{A}}^{(2)}(a, b) + \zeta_{\mathcal{A}}^{(2)}(b, a) +
  \zeta_{\mathcal{A}}^{(2)}(a + b).$$ -/
theorem finiteMultipleZetaLevelTwo_mul_depth_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    finiteMultipleZetaLevelTwo ![a] * finiteMultipleZetaLevelTwo ![b] =
      finiteMultipleZetaLevelTwo ![a, b] + finiteMultipleZetaLevelTwo ![b, a] +
        finiteMultipleZetaLevelTwo ![a + b] := by
  let a' : ℕ+ := ⟨a, ha⟩
  let b' : ℕ+ := ⟨b, hb⟩
  have h := finiteMultipleZetaLevelTwoList_mul [a'] [b']
  simp only [indexStuffle_cons_cons, indexStuffle_nil_left, indexStuffle_nil_right,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
    add_zero, PNat.add_coe, finiteMultipleZetaLevelTwoList_singleton,
    finiteMultipleZetaLevelTwoList_pair] at h
  simpa only [a', b', PNat.mk_coe, add_assoc] using h

/-- **Harmonic stuffle relation on Hoffman's algebra $\mathfrak{H}^1$ for level-two finite multiple
zeta values**: for all $f, g \in \mathfrak{H}^1$,
$$\zeta_{\mathcal{A}}^{(2)}(f * g) =
  \zeta_{\mathcal{A}}^{(2)}(f)\,\zeta_{\mathcal{A}}^{(2)}(g).$$ -/
theorem hoffmanEval_finiteMultipleZetaLevelTwo_stuffle {f g : HoffmanAlgebra}
    (hf : f ∈ HoffmanOne) (hg : g ∈ HoffmanOne) :
    hoffmanEval finiteMultipleZetaLevelTwoList (hoffmanStuffle f g) =
      hoffmanEval finiteMultipleZetaLevelTwoList f *
        hoffmanEval finiteMultipleZetaLevelTwoList g := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hu1 := mem_hoffmanOne_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have hv1 := mem_hoffmanOne_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  let ku := hoffmanPosIndexEquiv.symm ⟨u, hu1⟩
  let kv := hoffmanPosIndexEquiv.symm ⟨v, hv1⟩
  rw [hoffmanStuffle_single, hoffmanEval_single, hoffmanEval_single,
    dite_eq_left hu1, dite_eq_left hv1, map_smul, smul_mul_smul_comm]
  congr 1
  rw [wordStuffle_of_isHoffmanOneWord hu1 hv1]
  simp only [List.map_map, Function.comp_def]
  have hmap_sum :
      hoffmanEval finiteMultipleZetaLevelTwoList
        (((indexStuffle ku kv).map fun ms ↦
          MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum) =
      ((indexStuffle ku kv).map fun ms ↦ finiteMultipleZetaLevelTwoList (ms.map PNat.val)).sum := by
    induction indexStuffle ku kv with
    | nil => simp
    | cons ms rest ih =>
      simp only [List.map_cons, List.sum_cons, map_add, ih]
      congr 1
      rw [hoffmanPosIndexEquiv_apply]
      exact hoffmanEval_wordOfIndex _ fun c hc ↦ by
        rcases List.mem_map.mp hc with ⟨q, _, rfl⟩
        exact q.pos
  rw [hmap_sum]
  exact (finiteMultipleZetaLevelTwoList_mul ku kv).symm

end LevelTwoListStuffle

/-! ### Section 2: Even-Weight Vanishing of Level-Two FMZVs -/

section EvenWeightVanishing

private lemma natCast_zmod_ne_zero_of_pos_of_lt {p m : ℕ} [Fact p.Prime] (hm0 : 0 < m)
    (hmp : m < p) : (m : ZMod p) ≠ 0 :=
  fun h ↦ absurd (Nat.le_of_dvd hm0 ((ZMod.natCast_eq_zero_iff _ _).mp h)) (not_le_of_gt hmp)

/-- For every prime $p$ and integer $m \ge 1$ with $2m + 1 < p$, the half-range harmonic sum
$H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(2m)$ vanishes in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicSum_half_zmod_even_eq_zero {p m : ℕ} [hp_fact : Fact p.Prime]
    (hm : 1 ≤ m) (hmp : 2 * m + 1 < p) :
    truncatedMultipleHarmonicSum (ZMod p) ((p - 1) / 2) ![2 * m] = 0 := by
  have hp : p.Prime := hp_fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set N : ℕ := (p - 1) / 2
  have h2N : 2 * N = p - 1 := by omega
  have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (p - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (p - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have := (Finset.mem_Icc.mp hx₁).2
    have := (Finset.mem_Icc.mp hx₂).1
    omega
  have hupper :
      (∑ n ∈ Finset.Icc (N + 1) (p - 1), ((n : ZMod p) ^ (2 * m))⁻¹) =
        ∑ n ∈ Finset.Icc 1 N, ((n : ZMod p) ^ (2 * m))⁻¹ := by
    symm
    refine Finset.sum_bij (fun n _ ↦ p - n) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro y hy
      rw [Finset.mem_Icc] at hy
      exact ⟨p - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      have hn_le : n ≤ p := by
        have := (Finset.mem_Icc.mp hn).2
        omega
      have hcast : ((p - n : ℕ) : ZMod p) = -(n : ZMod p) := by
        rw [Nat.cast_sub hn_le, CharP.cast_eq_zero, zero_sub]
      rw [hcast, (even_two_mul m).neg_pow]
  have hfull : truncatedMultipleHarmonicSum (ZMod p) (p - 1) ![2 * m] = 0 :=
    truncatedMultipleHarmonicSum_zmod_depth_one_eq_zero ![2 * m]
      (by simp only [Matrix.cons_val_zero]; omega)
      (by simp only [Matrix.cons_val_zero]; exact hmp)
  rw [truncatedMultipleHarmonicSum_depth_one] at hfull ⊢
  simp only [Matrix.cons_val_zero] at hfull ⊢
  rw [hsplit, Finset.sum_union hdisj, hupper, ← two_mul] at hfull
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      natCast_zmod_ne_zero_of_pos_of_lt (p := p) (m := 2) (by decide) (by omega)
  exact (mul_eq_zero.mp hfull).resolve_left htwo_ne

/-- Even-weight vanishing of level-two finite multiple zeta values: for every integer $m \ge 1$,
$\zeta_{\mathcal{A}}^{(2)}(2m) = 0$ in $\mathcal{A}$. -/
@[simp, grind =]
theorem finiteMultipleZetaLevelTwo_two_mul {m : ℕ} (hm : 1 ≤ m) :
    finiteMultipleZetaLevelTwo ![2 * m] = 0 := by
  rw [finiteMultipleZetaLevelTwo_def]
  refine mkKanekoZagier_eq_zero_of_forall_gt (2 * m + 1) fun p hp ↦ ?_
  let : Fact p.val.Prime := ⟨p.property⟩
  exact truncatedMultipleHarmonicSum_half_zmod_even_eq_zero hm hp

/-- Even-weight vanishing of level-two finite multiple zeta values in parity-predicate form:
for every positive even integer $k$, $\zeta_{\mathcal{A}}^{(2)}(k) = 0$ in $\mathcal{A}$. -/
theorem finiteMultipleZetaLevelTwo_of_even_pos {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) :
    finiteMultipleZetaLevelTwo ![k] = 0 := by
  rcases hk_even with ⟨m, rfl⟩
  rw [← two_mul]
  exact finiteMultipleZetaLevelTwo_two_mul (by omega)

end EvenWeightVanishing

/-! ### Section 3: Odd-Weight Alternating Half-Range Harmonic Sum Identity -/

section AlternatingHalfSum

private lemma sum_Icc_pred_prime_zmod_odd_eq_zero {p r : ℕ} [hp_fact : Fact p.Prime]
    (hp2 : p ≠ 2) (hr : Odd r) :
    ∑ x ∈ Finset.Icc 1 (p - 1), ((x : ZMod p) ^ r)⁻¹ = 0 := by
  have hp : p.Prime := hp_fact.out
  set S : ZMod p := ∑ x ∈ Finset.Icc 1 (p - 1), ((x : ZMod p) ^ r)⁻¹
  have hneg : S = -S := by
    dsimp [S]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ ↦ p - x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_Icc] at hx₁ hx₂
      omega
    · intro y hy
      rw [Finset.mem_Icc] at hy
      exact ⟨p - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro x hx
      have hx_le : x ≤ p := by
        have := (Finset.mem_Icc.mp hx).2
        omega
      have hcast : ((p - x : ℕ) : ZMod p) = -(x : ZMod p) := by
        rw [Nat.cast_sub hx_le, CharP.cast_eq_zero, zero_sub]
      rw [hcast, hr.neg_pow, inv_neg, neg_neg]
  have htwo_S : (2 : ZMod p) * S = 0 := by
    rw [two_mul]
    conv_rhs => rw [← add_neg_cancel S]
    congr 1
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
    simpa only [Nat.cast_ofNat] using
      natCast_zmod_ne_zero_of_pos_of_lt (p := p) (m := 2) (by decide) hp_gt2
  exact (mul_eq_zero.mp htwo_S).resolve_left htwo_ne

/-- **Odd-weight alternating half-range harmonic sum identity**: for every prime $p$ and every
odd $r \in \mathbb{N}$,
$$\sum_{a=1}^{(p-1)/2} (-1)^a ((a : \mathbb{Z}/p\mathbb{Z})^r)^{-1} =
  ((2 : \mathbb{Z}/p\mathbb{Z})^r)^{-1} H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(r).$$ -/
theorem sum_neg_one_pow_inv_pow_half_zmod {p r : ℕ} [hp_fact : Fact p.Prime] (hr : Odd r) :
    ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (-1 : ZMod p) ^ a * ((a : ZMod p) ^ r)⁻¹ =
      ((2 : ZMod p) ^ r)⁻¹ * truncatedMultipleHarmonicSum (ZMod p) ((p - 1) / 2) ![r] := by
  have hp : p.Prime := hp_fact.out
  by_cases hp2 : p = 2
  · subst hp2
    simp [truncatedMultipleHarmonicSum_depth_one]
  · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    set N : ℕ := (p - 1) / 2
    have h2N : 2 * N = p - 1 := by omega
    have hfull := sum_Icc_pred_prime_zmod_odd_eq_zero (p := p) hp2 hr
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p - 1)) (fun x ↦ x % 2 = 0)] at hfull
    have heven_part :
        (∑ x ∈ (Finset.Icc 1 (p - 1)).filter (fun x ↦ x % 2 = 0), ((x : ZMod p) ^ r)⁻¹) =
          ((2 : ZMod p) ^ r)⁻¹ * truncatedMultipleHarmonicSum (ZMod p) N ![r] := by
      rw [truncatedMultipleHarmonicSum_depth_one, Finset.mul_sum]
      simp only [Matrix.cons_val_zero]
      symm
      refine Finset.sum_bij (fun a _ ↦ 2 * a) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_Icc] at ha
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro a₁ _ a₂ _ heq
        omega
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_Icc] at hx
        exact ⟨x / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a _
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv]
    have hodd_part :
        (∑ x ∈ (Finset.Icc 1 (p - 1)).filter (fun x ↦ ¬ x % 2 = 0), ((x : ZMod p) ^ r)⁻¹) =
          -∑ a ∈ Finset.Icc 1 N, (-1 : ZMod p) ^ a * ((a : ZMod p) ^ r)⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun a _ ↦ if a % 2 = 0 then p - a else a) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_Icc] at ha
        rw [Finset.mem_filter, Finset.mem_Icc]
        split_ifs with hpar
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, hpar⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        rw [Finset.mem_Icc] at ha₁ ha₂
        split_ifs at heq <;> omega
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_Icc] at hx
        by_cases hxle : x ≤ N
        · refine ⟨x, Finset.mem_Icc.mpr ⟨hx.1.1, hxle⟩, ?_⟩
          rw [ite_eq_right hx.2]
        · refine ⟨p - x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          rw [ite_eq_left (by omega)]
          omega
      · intro a ha
        rw [Finset.mem_Icc] at ha
        split_ifs with hpar
        · have ha_even : Even a := Nat.even_iff.mpr hpar
          have hcast : ((p - a : ℕ) : ZMod p) = -(a : ZMod p) := by
            rw [Nat.cast_sub (by omega), CharP.cast_eq_zero, zero_sub]
          rw [ha_even.neg_one_pow, one_mul, hcast, hr.neg_pow, inv_neg]
        · have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
          rw [ha_odd.neg_one_pow, neg_one_mul, neg_neg]
    rw [heven_part, hodd_part, ← sub_eq_add_neg, sub_eq_zero] at hfull
    exact hfull.symm

end AlternatingHalfSum

/-! ### Section 4: Lehmer Congruence and Bernoulli Evaluation -/

section LehmerCongruence

private lemma two_pow_mul_bernoulli_eval_half (n : ℕ) :
    (2 : ℚ) ^ n * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) =
      (2 - (2 : ℚ) ^ n) * bernoulli n := by
  have hdup := bernoulliFun_duplication n 0
  have h0 : bernoulliFun n 0 = (bernoulli n : ℝ) := by
    rw [bernoulliFun_eq_aeval, ← map_zero (algebraMap ℚ ℝ),
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Polynomial.bernoulli_eval_zero,
      eq_ratCast]
  have hhalf : bernoulliFun n (algebraMap ℚ ℝ (1 / 2 : ℚ)) =
      (((Polynomial.bernoulli n).eval (1 / 2 : ℚ) : ℚ) : ℝ) := by
    rw [bernoulliFun_eq_aeval, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, eq_ratCast]
  have harg0 : (0 : ℝ) / 2 = 0 := zero_div 2
  have harg1 : ((0 : ℝ) + 1) / 2 = algebraMap ℚ ℝ (1 / 2 : ℚ) := by simp
  rw [harg0, harg1, h0, hhalf] at hdup
  apply Rat.cast_injective (α := ℝ)
  push_cast
  linarith

private lemma intCast_mul_num_rat {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((Nat.cast (R := ℤ) (D / q.den) * q.num : ℤ) : ℚ) = (D : ℚ) * q := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hD : (D : ℚ) = (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [Int.cast_mul, Int.cast_natCast]
  conv_rhs => arg 2; rw [← Rat.num_div_den q]
  rw [hD]
  field_simp [hden_ne]

private lemma intCast_mul_num_zmod {p D : ℕ} [Fact p.Prime] {q : ℚ} (hdvd : q.den ∣ D)
    (hndvd : ¬ p ∣ q.den) :
    ((Nat.cast (R := ℤ) (D / q.den) * q.num : ℤ) : ZMod p) = (D : ZMod p) * (q : ZMod p) := by
  have hqden_ne : (q.den : ZMod p) ≠ 0 := fun h ↦ hndvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hD : (D : ZMod p) = (q.den : ZMod p) * ((D / q.den : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [Int.cast_mul, Int.cast_natCast, hD, Rat.cast_def]
  field_simp [hqden_ne]

private lemma not_dvd_prod_bernoulli_den {p n : ℕ} [hp_fact : Fact p.Prime] (hn : n < p - 1) :
    ¬ p ∣ ∏ j ∈ Finset.range (n + 1), (bernoulli j).den := by
  have hp : p.Prime := hp_fact.out
  have hprod : ∀ s : Finset ℕ, (∀ j ∈ s, j < p - 1) → ¬ p ∣ ∏ j ∈ s, (bernoulli j).den := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.prod_empty] using hp.not_dvd_one
    | insert a s ha ih =>
      intro hlt hdiv
      rw [Finset.prod_insert ha] at hdiv
      rcases hp.dvd_mul.mp hdiv with ha_dvd | hs_dvd
      · exact not_dvd_den_bernoulli_of_lt (hlt a (Finset.mem_insert_self a s)) ha_dvd
      · exact ih (fun j hj ↦ hlt j (Finset.mem_insert_of_mem hj)) hs_dvd
  exact hprod (Finset.range (n + 1)) fun j hj ↦ by
    have := Finset.mem_range.mp hj
    omega

private lemma two_pow_mul_bernoulli_eval_sub_half (n N : ℕ) :
    (2 : ℚ) ^ n * (Polynomial.bernoulli n).eval ((N + 1 : ℕ) : ℚ) -
        (2 : ℚ) ^ n * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) =
      ∑ i ∈ Finset.range (n + 1),
        bernoulli (n - i) * (n.choose i : ℚ) * (2 : ℚ) ^ (n - i) *
          (((2 * (N + 1) : ℕ) : ℚ) ^ i - 1) := by
  rw [Polynomial.bernoulli_def n, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow2 : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - i) * (2 : ℚ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  simp only [Polynomial.eval_monomial]
  rw [hpow2]
  have h1 : (2 : ℚ) ^ i * ((N + 1 : ℕ) : ℚ) ^ i = ((2 * (N + 1) : ℕ) : ℚ) ^ i := by
    rw [← mul_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (2 : ℚ) ^ i * (1 / 2 : ℚ) ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (2 : ℚ) ^ (n - i) * (2 : ℚ) ^ i *
        (bernoulli (n - i) * (n.choose i : ℚ) * ((N + 1 : ℕ) : ℚ) ^ i) -
      (2 : ℚ) ^ (n - i) * (2 : ℚ) ^ i *
        (bernoulli (n - i) * (n.choose i : ℚ) * (1 / 2 : ℚ) ^ i)
      = bernoulli (n - i) * (n.choose i : ℚ) * (2 : ℚ) ^ (n - i) *
          ((2 : ℚ) ^ i * ((N + 1 : ℕ) : ℚ) ^ i - (2 : ℚ) ^ i * (1 / 2 : ℚ) ^ i) := by ring
    _ = bernoulli (n - i) * (n.choose i : ℚ) * (2 : ℚ) ^ (n - i) *
          (((2 * (N + 1) : ℕ) : ℚ) ^ i - 1) := by rw [h1, h2]

private lemma harmonic_zmod_eq_sum_range_pow {p k N : ℕ} [Fact p.Prime] (hkp : k + 1 < p)
    (hNp : N < p) :
    truncatedMultipleHarmonicSum (ZMod p) N ![k] =
      ((∑ m ∈ Finset.range (N + 1), m ^ (p - 1 - k) : ℕ) : ZMod p) := by
  rw [truncatedMultipleHarmonicSum_depth_one]
  simp only [Matrix.cons_val_zero]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), zero_pow (by omega), zero_add, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [Nat.cast_pow]
  have hm_ne : (m : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt hm.1 (by omega)
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, show k + (p - 1 - k) = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hm_ne

/-- **Lehmer's congruence for half-range harmonic sums**: for every prime $p$ and integer $k \ge 2$
satisfying $k + 1 < p$,
$$H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(k) =
  \frac{2 - 2^k}{k} (B_{p - k} : \mathbb{Z}/p\mathbb{Z})$$
in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicSum_half_zmod_eq_bernoulli {p k : ℕ} [hp_fact : Fact p.Prime]
    (hk : 2 ≤ k) (hkp : k + 1 < p) :
    truncatedMultipleHarmonicSum (ZMod p) ((p - 1) / 2) ![k] =
      ((2 - (2 : ZMod p) ^ k) / (k : ZMod p)) * (bernoulli (p - k) : ZMod p) := by
  have hp : p.Prime := hp_fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set N : ℕ := (p - 1) / 2
  set d : ℕ := p - 1 - k
  set n : ℕ := d + 1
  have hn_eq : n = p - k := by omega
  have hn_lt : n < p - 1 := by omega
  have h2N1 : 2 * (N + 1) = p + 1 := by omega
  set S : ℕ := ∑ m ∈ Finset.range (N + 1), m ^ d
  have hH_eq_S : truncatedMultipleHarmonicSum (ZMod p) N ![k] = (S : ZMod p) :=
    harmonic_zmod_eq_sum_range_pow hkp (by omega)
  set D : ℕ := ∏ j ∈ Finset.range (n + 1), (bernoulli j).den
  have hD_ne : (D : ZMod p) ≠ 0 :=
    fun h ↦ not_dvd_prod_bernoulli_den hn_lt ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hden_dvd : ∀ j ∈ Finset.range (n + 1), (bernoulli j).den ∣ D :=
    fun j hj ↦ Finset.dvd_prod_of_mem _ hj
  have hfaul : ((n : ℚ) * (S : ℚ)) =
      (Polynomial.bernoulli n).eval ((N + 1 : ℕ) : ℚ) - bernoulli n := by
    have h := Polynomial.sum_range_pow_eq_bernoulli_sub (N + 1) d
    have hcast_S : (S : ℚ) = ∑ m ∈ Finset.range (N + 1), (m : ℚ) ^ d := by
      simp only [S, Nat.cast_sum, Nat.cast_pow]
    simpa only [n, Nat.cast_add, Nat.cast_one, hcast_S] using h
  have hQ_eq :
      (D : ℚ) * ((2 : ℚ) ^ n * ((n : ℚ) * (S : ℚ))) -
          (2 - (2 : ℚ) ^ (n + 1)) * ((D : ℚ) * bernoulli n) =
        ∑ i ∈ Finset.range (n + 1),
          ((D : ℚ) * bernoulli (n - i)) * (n.choose i : ℚ) * (2 : ℚ) ^ (n - i) *
            (((2 * (N + 1) : ℕ) : ℚ) ^ i - 1) := by
    have h1 :
        (2 : ℚ) ^ n * ((n : ℚ) * (S : ℚ)) - (2 - (2 : ℚ) ^ (n + 1)) * bernoulli n =
          (2 : ℚ) ^ n * (Polynomial.bernoulli n).eval ((N + 1 : ℕ) : ℚ) -
            (2 : ℚ) ^ n * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) := by
      rw [hfaul, two_pow_mul_bernoulli_eval_half n, pow_succ]
      ring
    calc
      (D : ℚ) * ((2 : ℚ) ^ n * ((n : ℚ) * (S : ℚ))) -
          (2 - (2 : ℚ) ^ (n + 1)) * ((D : ℚ) * bernoulli n)
        = (D : ℚ) * ((2 : ℚ) ^ n * ((n : ℚ) * (S : ℚ)) -
            (2 - (2 : ℚ) ^ (n + 1)) * bernoulli n) := by ring
      _ = (D : ℚ) * ∑ i ∈ Finset.range (n + 1),
            bernoulli (n - i) * (n.choose i : ℚ) * (2 : ℚ) ^ (n - i) *
              (((2 * (N + 1) : ℕ) : ℚ) ^ i - 1) := by
          rw [h1, two_pow_mul_bernoulli_eval_sub_half n N]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  let c : ℕ → ℤ := fun j ↦ (Nat.cast (R := ℤ) (D / (bernoulli j).den)) * (bernoulli j).num
  have hZ_eq :
      (D : ℤ) * ((2 : ℤ) ^ n * ((n : ℤ) * (S : ℤ))) - (2 - (2 : ℤ) ^ (n + 1)) * c n =
        ∑ i ∈ Finset.range (n + 1),
          c (n - i) * (n.choose i : ℤ) * (2 : ℤ) ^ (n - i) *
            (((2 * (N + 1) : ℕ) : ℤ) ^ i - 1) := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_sum, Int.cast_one]
    rw [intCast_mul_num_rat (hden_dvd n (Finset.mem_range.mpr (Nat.lt_succ_self n))), hQ_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [intCast_mul_num_rat (hden_dvd (n - i) (Finset.mem_range.mpr (by omega)))]
  have hmod := congr_arg (Int.cast : ℤ → ZMod p) hZ_eq
  have hsum_zero :
      ((∑ i ∈ Finset.range (n + 1),
          c (n - i) * (n.choose i : ℤ) * (2 : ℤ) ^ (n - i) *
            (((2 * (N + 1) : ℕ) : ℤ) ^ i - 1) : ℤ) : ZMod p) = 0 := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h2N1_mod : ((2 * (N + 1) : ℕ) : ZMod p) = 1 := by
      rw [h2N1, Nat.cast_add, CharP.cast_eq_zero, Nat.cast_one, zero_add]
    rw [h2N1_mod, one_pow, sub_self, mul_zero]
  rw [hsum_zero] at hmod
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] at hmod
  rw [intCast_mul_num_zmod (hden_dvd n (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    (not_dvd_den_bernoulli_of_lt hn_lt)] at hmod
  have hcancelD :
      (2 : ZMod p) ^ n * ((n : ZMod p) * (S : ZMod p)) =
        (2 - (2 : ZMod p) ^ (n + 1)) * (bernoulli n : ZMod p) := by
    have hfact : (D : ZMod p) *
        ((2 : ZMod p) ^ n * ((n : ZMod p) * (S : ZMod p)) -
          (2 - (2 : ZMod p) ^ (n + 1)) * (bernoulli n : ZMod p)) = 0 := by
      linear_combination hmod
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hD_ne)
  have h2kn : (2 : ZMod p) ^ k * (2 : ZMod p) ^ n = 2 := by
    rw [← pow_add, show k + n = p by omega, ZMod.pow_card]
  have hn_cast : (n : ZMod p) = -(k : ZMod p) := by
    rw [hn_eq, Nat.cast_sub (by omega), CharP.cast_eq_zero, zero_sub]
  have hmul2k :
      (2 : ZMod p) * (-(k : ZMod p) * (S : ZMod p)) =
        (2 : ZMod p) * (((2 : ZMod p) ^ k - 2) * (bernoulli n : ZMod p)) := by
    have h := congr_arg ((2 : ZMod p) ^ k * ·) hcancelD
    rw [← mul_assoc, h2kn, hn_cast] at h
    refine h.trans ?_
    rw [pow_succ']
    calc
      (2 : ZMod p) ^ k * ((2 - 2 * (2 : ZMod p) ^ n) * (bernoulli n : ZMod p))
        = (2 * (2 : ZMod p) ^ k - 2 * ((2 : ZMod p) ^ k * (2 : ZMod p) ^ n)) *
            (bernoulli n : ZMod p) := by ring
      _ = (2 * (2 : ZMod p) ^ k - 2 * 2) * (bernoulli n : ZMod p) := by rw [h2kn]
      _ = (2 : ZMod p) * (((2 : ZMod p) ^ k - 2) * (bernoulli n : ZMod p)) := by ring
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      natCast_zmod_ne_zero_of_pos_of_lt (p := p) (m := 2) (by decide) (by omega)
  have hk_mul : (k : ZMod p) * (S : ZMod p) =
      (2 - (2 : ZMod p) ^ k) * (bernoulli n : ZMod p) := by
    linear_combination -(mul_left_cancel₀ htwo_ne hmul2k)
  have hk_ne : (k : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
  rw [hH_eq_S, ← hn_eq]
  apply mul_left_cancel₀ hk_ne
  rw [hk_mul, ← mul_assoc, mul_div_cancel₀ _ hk_ne]

/-- **Bernoulli evaluation of depth-one level-two finite multiple zeta values**: for every integer
$k \ge 2$,
$$\zeta_{\mathcal{A}}^{(2)}(k) = (2 - 2^k)\,Z_{\mathcal{A}}(k)$$
in $\mathcal{A}$. -/
theorem finiteMultipleZetaLevelTwo_eq_bernoulli {k : ℕ} (hk : 2 ≤ k) :
    finiteMultipleZetaLevelTwo ![k] =
      (2 - (2 : KanekoZagierRing) ^ k) * bernoulliKanekoZagier k := by
  rw [finiteMultipleZetaLevelTwo_def, bernoulliKanekoZagier_def, ofNat_kanekoZagierRing 2,
    ← map_pow, ← map_sub, ← map_mul]
  refine mkKanekoZagier_eq_of_forall_gt (k + 1) fun p hp ↦ ?_
  let : Fact p.val.Prime := ⟨p.property⟩
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  rw [truncatedMultipleHarmonicSum_half_zmod_eq_bernoulli hk hp]
  ring

/-- Odd-weight Bernoulli evaluation of depth-one level-two finite multiple zeta values: for every
integer $m \ge 1$,
$$\zeta_{\mathcal{A}}^{(2)}(2m + 1) = (2 - 2^{2m+1})\,Z_{\mathcal{A}}(2m + 1)$$
in $\mathcal{A}$. -/
theorem finiteMultipleZetaLevelTwo_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    finiteMultipleZetaLevelTwo ![2 * m + 1] =
      (2 - (2 : KanekoZagierRing) ^ (2 * m + 1)) * bernoulliKanekoZagier (2 * m + 1) :=
  finiteMultipleZetaLevelTwo_eq_bernoulli (by omega)

/-- Concrete even-weight vanishing check at $p = 5$ and $k = 2$:
$H_2^{(\mathbb{Z}/5\mathbb{Z})}(2) = 0$ in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicSum_half_zmod_five_two :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    truncatedMultipleHarmonicSum (ZMod 5) 2 ![2] = 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact truncatedMultipleHarmonicSum_half_zmod_even_eq_zero (p := 5) (m := 1)
    (by decide) (by decide)

/-- Concrete non-vacuity witness at $p = 5$ and $k = 3$:
$H_2^{(\mathbb{Z}/5\mathbb{Z})}(3) = 3 \ne 0$ in $\mathbb{Z}/5\mathbb{Z}$, matching Lehmer's
congruence $\frac{2 - 2^3}{3} B_2 = 3 \cdot 1 = 3 \pmod 5$. -/
theorem truncatedMultipleHarmonicSum_half_zmod_five_three :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    truncatedMultipleHarmonicSum (ZMod 5) 2 ![3] = 3 ∧
      truncatedMultipleHarmonicSum (ZMod 5) 2 ![3] ≠ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hinv : ((2 : ZMod 5) ^ 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  have heq : truncatedMultipleHarmonicSum (ZMod 5) 2 ![3] = 3 := by
    rw [truncatedMultipleHarmonicSum_depth_one, hIcc, Finset.sum_pair (by decide)]
    simp only [Matrix.cons_val_zero, Nat.cast_one, one_pow, inv_one, Nat.cast_ofNat, hinv]
    decide
  exact ⟨heq, by rw [heq]; decide⟩

/-- Sharpness witness for the hypothesis $2 \le k$ in Lehmer's congruence at $p = 5$ and $k = 1$:
$H_2^{(\mathbb{Z}/5\mathbb{Z})}(1) = 4 \ne \frac{2 - 2^1}{1} B_4 = 0$ in
$\mathbb{Z}/5\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicSum_half_zmod_five_one :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    truncatedMultipleHarmonicSum (ZMod 5) 2 ![1] = 4 ∧
      truncatedMultipleHarmonicSum (ZMod 5) 2 ![1] ≠
        ((2 - (2 : ZMod 5) ^ 1) / (1 : ZMod 5)) * (bernoulli (5 - 1) : ZMod 5) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hinv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  have heq : truncatedMultipleHarmonicSum (ZMod 5) 2 ![1] = 4 := by
    rw [truncatedMultipleHarmonicSum_depth_one, hIcc, Finset.sum_pair (by decide)]
    simp only [Matrix.cons_val_zero, pow_one, Nat.cast_one, inv_one, Nat.cast_ofNat, hinv]
    decide
  refine ⟨heq, ?_⟩
  rw [heq, pow_one, sub_self, zero_div, zero_mul]
  decide

end LehmerCongruence

end MultipleZeta
