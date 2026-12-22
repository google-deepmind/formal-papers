module

public import PaperLib.Combinatorics.MatroidHodge.LorentzianSupport
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# M-Convex Symmetric Exchange, Lorentzian Truncations, and Block Lorentzian Rank Bounds

This module establishes three foundational results for $\mathrm{M}$-convex sets, Lorentzian
polynomials, and symmetric matrices with Lorentzian signature:

1. **Murota's symmetric exchange theorem and basis-exchange connectivity** (`namespace IsMConvex`):
   equivalence of $\mathrm{M}$-convexity with forward exchange and simultaneous symmetric exchange
   (Murota, *Discrete Convex Analysis*, SIAM, 2003, Theorem 4.2), connectivity of the elementary
   exchange graph (`IsMConvex.reflTransGen_elemStep`), and $\mathrm{M}$-convexity of coordinatewise
   upper and lower truncations.
2. **Coordinatewise truncations and formal variable integration of Lorentzian polynomials**
   (`namespace MvPolynomial`): upper truncation (`MvPolynomial.upperTrunc`,
   `MvPolynomial.IsLorentzian.upperTrunc`, following Ross, Süß & Wannerer, *Dually Lorentzian
   Polynomials*, Monatsh. Math. 208 (2025), 495–524, Proposition 3.3), formal variable and iterated
   integration (`MvPolynomial.integVar`, `MvPolynomial.iterInteg`,
   `MvPolynomial.IsLorentzian.integVar`), and lower truncation (`MvPolynomial.lowerTrunc`,
   `MvPolynomial.lowerTrunc_eq_iterInteg_iterPDeriv`, `MvPolynomial.IsLorentzian.lowerTrunc`) under
   standard Lean axioms.
3. **Quadratic-form monotonicity, spectral signature bridge, and off-diagonal block rank bound**
   (`namespace Matrix`): monotonicity of positive inertia
   (`Matrix.sigPos_toQuadraticForm'_le_of_le`, `Matrix.HasLorentzianSignature.of_quadraticForm_le`),
   the off-diagonal rank-one bound for Lorentzian $2 \times 2$ block matrices with zero
   $(2, 2)$-block (`Matrix.HasLorentzianSignature.rank_offDiag_le_one`, following Zhang, *The Schur
   Complement and Its Applications*, Springer, 2005, Theorem 1.11), and the real symmetric
   eigenvalue bridge (`Matrix.IsHermitian.sigPos_toQuadraticForm'_eq_card_pos_eigenvalues`,
   `Matrix.IsHermitian.card_pos_eigenvalues_iff_hasLorentzianSignature`).

## Main declarations

- `IsMConvex.forward_exchange`, `IsMConvex.iff_forward_exchange`,
  `IsMConvex.symmetric_exchange`, `IsMConvex.iff_symmetric_exchange`.
- `IsMConvex.ElemStep`, `IsMConvex.reflTransGen_elemStep`,
  `IsMConvex.upperTrunc`, `IsMConvex.lowerTrunc`, `IsMConvex.add_single`.
- `MvPolynomial.upperTrunc`, `MvPolynomial.coeff_upperTrunc`, `MvPolynomial.pderiv_upperTrunc`,
  `MvPolynomial.IsLorentzian.upperTrunc`.
- `MvPolynomial.integVar`, `MvPolynomial.coeff_integVar`, `MvPolynomial.pderiv_integVar_same`,
  `MvPolynomial.pderiv_integVar_of_ne`, `MvPolynomial.IsLorentzian.integVar`,
  `MvPolynomial.iterInteg`, `MvPolynomial.IsLorentzian.iterInteg`.
- `MvPolynomial.lowerTrunc`, `MvPolynomial.coeff_lowerTrunc`,
  `MvPolynomial.lowerTrunc_eq_iterInteg_iterPDeriv`, `MvPolynomial.IsLorentzian.lowerTrunc`.
- `Matrix.sigPos_toQuadraticForm'_le_of_le`,
  `Matrix.HasLorentzianSignature.of_quadraticForm_le`,
  `Matrix.HasLorentzianSignature.rank_offDiag_le_one`,
  `Matrix.IsHermitian.sigPos_toQuadraticForm'_eq_card_pos_eigenvalues`,
  `Matrix.IsHermitian.card_pos_eigenvalues_iff_hasLorentzianSignature`,
  `Matrix.IsHermitian.rank_offDiag_le_one`.

## References

* Ari Pomeranz, *Caged Retractions of Polymatroids*, arXiv:2608.17130 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Finset MvPolynomial QuadraticMap

/-! ### 1. M-Convex Symmetric Exchange and Basis-Exchange Connectivity -/

namespace IsMConvex

section SymmetricExchange

variable {I : Type*}

private lemma degree_tsub_eq_of_degree_eq {a b : I →₀ ℕ} (hdeg : a.degree = b.degree) :
    (b - a).degree = (a - b).degree := by
  classical
  let T : Finset I := a.support ∪ b.support
  have hsum : ∀ c : I →₀ ℕ, c.support ⊆ T → c.degree = ∑ k ∈ T, c k := fun c hc ↦
    (Finsupp.degree_apply c).trans <|
      Finset.sum_subset hc fun _ _ hk ↦ Finsupp.notMem_support_iff.mp hk
  have ha := hsum a Finset.subset_union_left
  have hb := hsum b Finset.subset_union_right
  have hba := hsum (b - a) (Finsupp.support_tsub.trans Finset.subset_union_right)
  have hab := hsum (a - b) (Finsupp.support_tsub.trans Finset.subset_union_left)
  simp_rw [Finsupp.tsub_apply] at hba hab
  have hpt : ∑ k ∈ T, (a k + (b k - a k)) = ∑ k ∈ T, (b k + (a k - b k)) :=
    Finset.sum_congr rfl fun k _ ↦ by omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← ha, ← hb, ← hba, ← hab, hdeg] at hpt
  omega

private lemma exists_lt_of_degree_eq {a b : I →₀ ℕ} (hdeg : a.degree = b.degree) {i : I}
    (hi : a i < b i) : ∃ q : I, b q < a q := by
  have hpos : 0 < (b - a).degree := by
    have hle : Finsupp.single i 1 ≤ b - a := by
      rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
    have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single] at h; omega
  rw [degree_tsub_eq_of_degree_eq hdeg] at hpos
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr
    (show a - b ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hpos; omega)
  rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hq
  exact ⟨q, by omega⟩

private lemma eq_single_of_degree_eq_one {γ : I →₀ ℕ} (h1 : γ.degree = 1) {i : I}
    (hi : 1 ≤ γ i) : γ = Finsupp.single i 1 := by
  have hle : Finsupp.single i 1 ≤ γ := Finsupp.single_le_iff.mpr hi
  have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single, h1] at h
  have h0 : γ - Finsupp.single i 1 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  simpa [h0] using (tsub_add_cancel_of_le hle).symm

private lemma add_single_tsub_single_comm (a : I →₀ ℕ) {i j : I} (hij : i ≠ j) (hj : 1 ≤ a j) :
    a + Finsupp.single i 1 - Finsupp.single j 1 =
      a - Finsupp.single j 1 + Finsupp.single i 1 := by
  classical
  ext v
  rw [Finsupp.tsub_apply, add_apply, add_apply, Finsupp.tsub_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

private lemma degree_add_single_tsub_single (a : I →₀ ℕ) {i j : I} (hij : i ≠ j)
    (hj : 1 ≤ a j) : (a + Finsupp.single i 1 - Finsupp.single j 1).degree = a.degree := by
  have hle : Finsupp.single j 1 ≤ a + Finsupp.single i 1 := by
    rw [Finsupp.single_le_iff, add_apply]; omega
  have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single] at h
  have _ := hij; omega

private lemma degree_tsub_step_add_one {x y : I →₀ ℕ} {p q : I} (hp : x p < y p)
    (hq : y q < x q) :
    (y - (x + Finsupp.single p 1 - Finsupp.single q 1)).degree + 1 = (y - x).degree := by
  classical
  have hsub : y - (x + Finsupp.single p 1 - Finsupp.single q 1) = (y - x) - Finsupp.single p 1 :=
    by
      ext v
      rw [Finsupp.tsub_apply, Finsupp.tsub_apply, add_apply, Finsupp.tsub_apply,
        Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
      have hp' := hp; have hq' := hq
      split_ifs <;> subst_vars <;> omega
  rw [hsub]
  have hle : Finsupp.single p 1 ≤ y - x := by
    rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
  have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single] at h; omega

/-- Forward basis-exchange property for an $\mathrm{M}$-convex set: if $a, b \in S$ and
$a_i < b_i$, there exists $j \in I$ with $b_j < a_j$ and $a + e_i - e_j \in S$. -/
theorem forward_exchange {S : Set (I →₀ ℕ)} (hS : IsMConvex S) {a b : I →₀ ℕ}
    (ha : a ∈ S) (hb : b ∈ S) {i : I} (hi : a i < b i) :
    ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S := by
  classical
  suffices h : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, (y - x).degree = n → ∀ k : I, x k < y k →
      ∃ j : I, y j < x j ∧ x + Finsupp.single k 1 - Finsupp.single j 1 ∈ S from
    h (b - a).degree a ha b hb rfl i hi
  intro n; refine Nat.strongRecOn n fun n ih x hx y hy hdeg k hxk ↦ ?_
  obtain ⟨q, hyq⟩ := exists_lt_of_degree_eq (hS.degree_eq hx hy) hxk
  obtain ⟨p, hxp, hz0⟩ := hS x hx y hy q hyq
  have hpq : p ≠ q := by rintro rfl; omega
  have hz : x + Finsupp.single p 1 - Finsupp.single q 1 ∈ S := by
    rwa [add_single_tsub_single_comm x hpq (by omega)]
  by_cases hpk : p = k
  · exact ⟨q, hyq, hpk ▸ hz⟩
  · let z : I →₀ ℕ := x + Finsupp.single p 1 - Finsupp.single q 1
    have hzk : z k < y k := by
      have hz_eq : z k = (x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) k := rfl
      rw [hz_eq, Finsupp.tsub_apply, add_apply, Finsupp.single_eq_of_ne (Ne.symm hpk),
        Finsupp.single_apply]
      split_ifs <;> omega
    have hdeg_step := degree_tsub_step_add_one hxp hyq
    have hdeg_lt : (y - z).degree < n := by change (y - z).degree + 1 = _ at hdeg_step; omega
    obtain ⟨r, hyr, hw⟩ := ih (y - z).degree hdeg_lt z hz y hy rfl k hzk
    have hyr_exp : y r < x r + (if r = p then 1 else 0) - (if r = q then 1 else 0) := by
      simpa [z, Finsupp.tsub_apply, add_apply, Finsupp.single_apply] using hyr
    have hrp : r ≠ p := by
      rintro rfl; split_ifs at hyr_exp <;> subst_vars <;> first | contradiction | omega
    have hyr' : y r < x r - (if r = q then 1 else 0) := by simpa [hrp] using hyr_exp
    have hyr_x : y r < x r := by split_ifs at hyr' <;> omega
    let w : I →₀ ℕ := z + Finsupp.single k 1 - Finsupp.single r 1
    have hxp_w : x p < w p := by
      have hw_eq : w p = ((x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) +
        Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ)) p := rfl
      rw [hw_eq, Finsupp.tsub_apply, add_apply, Finsupp.tsub_apply, add_apply]
      simp only [Finsupp.single_apply]
      split_ifs <;> subst_vars <;> first | contradiction | omega
    obtain ⟨s, hws, hmem⟩ := hS w hw x hx p hxp_w
    have hsq_or_r : s = q ∨ s = r := by
      by_contra hnot; push Not at hnot
      change ((x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) +
        Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ)) s < x s at hws
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hws
      rw [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hws
      omega
    by_cases hsr : s = r
    · subst hsr
      refine ⟨q, hyq, ?_⟩
      convert hmem using 1; ext v
      change (x + Finsupp.single k (1 : ℕ) - Finsupp.single q (1 : ℕ)) v =
        (((x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) +
          Finsupp.single k (1 : ℕ) - Finsupp.single s (1 : ℕ)) -
          Finsupp.single p (1 : ℕ) + Finsupp.single s (1 : ℕ)) v
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs at hyr' ⊢ <;> subst_vars <;> first | contradiction | omega
    · have hsq : s = q := hsq_or_r.resolve_right hsr
      subst hsq
      refine ⟨r, hyr_x, ?_⟩
      convert hmem using 1; ext v
      change (x + Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ)) v =
        (((x + Finsupp.single p (1 : ℕ) - Finsupp.single s (1 : ℕ)) +
          Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ)) -
          Finsupp.single p (1 : ℕ) + Finsupp.single s (1 : ℕ)) v
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs at hyr' ⊢ <;> subst_vars <;> first | contradiction | omega

private lemma degree_eq_of_forward {S : Set (I →₀ ℕ)}
    (hF : ∀ a ∈ S, ∀ b ∈ S, ∀ i : I, a i < b i →
      ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S)
    {a b : I →₀ ℕ} (ha : a ∈ S) (hb : b ∈ S) : a.degree = b.degree := by
  classical
  have hle : ∀ {x y : I →₀ ℕ}, x ∈ S → y ∈ S → y.degree ≤ x.degree := fun {x y} hx hy ↦ by
    suffices h : ∀ n : ℕ, ∀ z ∈ S, (y - z).degree = n → y.degree ≤ z.degree from
      h (y - x).degree x hx rfl
    intro n; induction n with
    | zero =>
      intro z _ hz0
      have hyz : y ≤ z := tsub_eq_zero_iff_le.mp ((Finsupp.degree_eq_zero_iff (y - z)).mp hz0)
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      exact (Finset.sum_le_sum fun v _ ↦ hyz v).trans (Finset.sum_le_sum_of_subset fun v hv ↦ by
        rw [Finsupp.mem_support_iff] at hv ⊢; have := hyz v; omega)
    | succ n ih =>
      intro z hz hdeg
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
        (show y - z ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hdeg; omega)
      have hzi : z i < y i := by rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hi; omega
      obtain ⟨j, hyj, hz'⟩ := hF z hz y hy i hzi
      have hij : i ≠ j := by rintro rfl; omega
      have hstep := degree_tsub_step_add_one hzi hyj
      rw [← degree_add_single_tsub_single z hij (by omega)]
      exact ih _ hz' (by omega)
  exact le_antisymm (hle hb ha) (hle ha hb)

/-- Equivalence of $\mathrm{M}$-convexity with the forward exchange axiom. -/
theorem iff_forward_exchange {S : Set (I →₀ ℕ)} :
    IsMConvex S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ i : I, a i < b i →
      ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S := by
  classical
  refine ⟨fun hS _ ha _ hb _ hi ↦ hS.forward_exchange ha hb hi, fun hF a ha b hb i hbi ↦ ?_⟩
  suffices h : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, (x - y).degree = n → ∀ k : I, y k < x k →
      ∃ j : I, x j < y j ∧ x - Finsupp.single k 1 + Finsupp.single j 1 ∈ S from
    h (a - b).degree a ha b hb rfl i hbi
  intro n; refine Nat.strongRecOn n fun n ih x hx y hy hdeg k hyk ↦ ?_
  obtain ⟨q, hxq⟩ := exists_lt_of_degree_eq (degree_eq_of_forward hF hy hx) hyk
  obtain ⟨p, hyp, hz⟩ := hF x hx y hy q hxq
  have hqp : q ≠ p := by rintro rfl; omega
  by_cases hpk : p = k
  · subst hpk
    refine ⟨q, hxq, ?_⟩
    rwa [← add_single_tsub_single_comm x hqp (by omega)]
  · let z : I →₀ ℕ := x + Finsupp.single q 1 - Finsupp.single p 1
    have hyk_z : y k < z k := by
      have hz_eq : z k = (x + Finsupp.single q (1 : ℕ) - Finsupp.single p (1 : ℕ)) k := rfl
      rw [hz_eq, Finsupp.tsub_apply, add_apply, Finsupp.single_apply,
        Finsupp.single_eq_of_ne (Ne.symm hpk)]
      split_ifs <;> omega
    have hzy_lt : (z - y).degree < n := by
      have hsub : z - y = (x - y) - Finsupp.single p 1 := by
        ext v
        change (x + Finsupp.single q (1 : ℕ) - Finsupp.single p (1 : ℕ)) v - y v =
          (x v - y v) - Finsupp.single p (1 : ℕ) v
        simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs <;> subst_vars <;> first | contradiction | omega
      rw [hsub, ← hdeg]
      have hle : Finsupp.single p 1 ≤ x - y := by
        rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
      have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single] at h; omega
    obtain ⟨r, hzr, hw⟩ := ih (z - y).degree hzy_lt z hz y hy rfl k hyk_z
    have hzr_exp : x r + (if r = q then 1 else 0) - (if r = p then 1 else 0) < y r := by
      simpa [z, Finsupp.tsub_apply, add_apply, Finsupp.single_apply] using hzr
    have hrp : r ≠ p := by
      rintro rfl; split_ifs at hzr_exp <;> subst_vars <;> first | contradiction | omega
    have hzr' : x r + (if r = q then 1 else 0) < y r := by simpa [hrp] using hzr_exp
    have hxr : x r < y r := by split_ifs at hzr' <;> omega
    let w : I →₀ ℕ := z - Finsupp.single k 1 + Finsupp.single r 1
    have hwp : w p < x p := by
      change ((x + Finsupp.single q (1 : ℕ) - Finsupp.single p (1 : ℕ)) -
        Finsupp.single k (1 : ℕ) + Finsupp.single r (1 : ℕ)) p < x p
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs <;> subst_vars <;> first | contradiction | omega
    obtain ⟨s, hxs, hmem⟩ := hF w hw x hx p hwp
    have hsq_or_r : s = q ∨ s = r := by
      by_contra hnot; push Not at hnot
      change x s < ((x + Finsupp.single q (1 : ℕ) - Finsupp.single p (1 : ℕ)) -
        Finsupp.single k (1 : ℕ) + Finsupp.single r (1 : ℕ)) s at hxs
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hxs
      rw [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hxs
      omega
    by_cases hsr : s = r
    · subst hsr
      refine ⟨q, hxq, ?_⟩
      convert hmem using 1; ext v
      change (x - Finsupp.single k (1 : ℕ) + Finsupp.single q (1 : ℕ)) v =
        (((x + Finsupp.single q (1 : ℕ) - Finsupp.single p (1 : ℕ)) -
          Finsupp.single k (1 : ℕ) + Finsupp.single s (1 : ℕ)) +
          Finsupp.single p (1 : ℕ) - Finsupp.single s (1 : ℕ)) v
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs at hzr' ⊢ <;> subst_vars <;> (try contradiction) <;> omega
    · have hsq : s = q := hsq_or_r.resolve_right hsr
      subst hsq
      refine ⟨r, hxr, ?_⟩
      convert hmem using 1; ext v
      change (x - Finsupp.single k (1 : ℕ) + Finsupp.single r (1 : ℕ)) v =
        (((x + Finsupp.single s (1 : ℕ) - Finsupp.single p (1 : ℕ)) -
          Finsupp.single k (1 : ℕ) + Finsupp.single r (1 : ℕ)) +
          Finsupp.single p (1 : ℕ) - Finsupp.single s (1 : ℕ)) v
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs at hzr' ⊢ <;> subst_vars <;> (try contradiction) <;> omega

private lemma symmetric_exchange_of_degree_le_two {S : Set (I →₀ ℕ)} (hS : IsMConvex S)
    {a b : I →₀ ℕ} (ha : a ∈ S) (hb : b ∈ S) (hdeg2 : (b - a).degree ≤ 2) {i : I}
    (hi : a i < b i) :
    ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S ∧
      b - Finsupp.single i 1 + Finsupp.single j 1 ∈ S := by
  classical
  have hab_eq : (a - b).degree = (b - a).degree :=
    degree_tsub_eq_of_degree_eq (hS.degree_eq hb ha)
  have hle_ba : Finsupp.single i 1 ≤ b - a := by
    rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
  have hdeg_pos : 1 ≤ (b - a).degree := by
    have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle_ba)
    rw [map_add, Finsupp.degree_single] at h; omega
  rcases eq_or_lt_of_le hdeg_pos with hdeg1 | hdeg_gt1
  · obtain ⟨j, hbj⟩ := exists_lt_of_degree_eq (hS.degree_eq ha hb) hi
    have hba1 : b - a = Finsupp.single i 1 :=
      eq_single_of_degree_eq_one hdeg1.symm (by rw [Finsupp.tsub_apply]; omega)
    have hab1 : a - b = Finsupp.single j 1 :=
      eq_single_of_degree_eq_one (hab_eq.trans hdeg1.symm) (by rw [Finsupp.tsub_apply]; omega)
    refine ⟨j, hbj, ?_, ?_⟩
    · convert hb using 1; ext v
      have h1 := Finsupp.ext_iff.mp hba1 v; have h2 := Finsupp.ext_iff.mp hab1 v
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> subst_vars <;> omega
    · convert ha using 1; ext v
      have h1 := Finsupp.ext_iff.mp hba1 v; have h2 := Finsupp.ext_iff.mp hab1 v
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> subst_vars <;> omega
  · have hba_deg : (b - a).degree = 2 := by omega
    obtain ⟨j₁, hj₁_lt, hx₁⟩ := hS.forward_exchange ha hb hi
    obtain ⟨j₂, hj₂_lt, hy₂⟩ := hS b hb a ha i hi
    by_cases hj12 : j₁ = j₂
    · exact ⟨j₁, hj₁_lt, hx₁, hj12 ▸ hy₂⟩
    · have hab_le : Finsupp.single j₁ 1 + Finsupp.single j₂ 1 ≤ a - b := fun v ↦ by
        rw [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hv1 : v = j₁ <;> by_cases hv2 : v = j₂
        · exact absurd (hv1.symm.trans hv2) hj12
        · subst hv1; simp [hv2]; omega
        · subst hv2; simp [hv1]; omega
        · simp [hv1, hv2]
      have hab_eq_two : a - b = Finsupp.single j₁ 1 + Finsupp.single j₂ 1 := by
        have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hab_le)
        rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, hab_eq, hba_deg] at h
        have h0 : (a - b) - (Finsupp.single j₁ 1 + Finsupp.single j₂ 1) = 0 :=
          (Finsupp.degree_eq_zero_iff _).mp (by omega)
        simpa [h0] using (tsub_add_cancel_of_le hab_le).symm
      have hrem_deg : ((b - a) - Finsupp.single i 1).degree = 1 := by
        have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle_ba)
        rw [map_add, Finsupp.degree_single, hba_deg] at h; omega
      obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr (show (b - a) - Finsupp.single i 1 ≠ 0
        from fun h0 ↦ by rw [h0, map_zero] at hrem_deg; omega)
      have hba_eq_two : b - a = Finsupp.single i 1 + Finsupp.single p 1 := by
        have hp1 := eq_single_of_degree_eq_one hrem_deg
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
        rw [← hp1, add_comm, tsub_add_cancel_of_le hle_ba]
      obtain ⟨r, har, hz⟩ := hS a ha b hb j₂ hj₂_lt
      have hr_ip : r = i ∨ r = p := by
        by_contra hnot; push Not at hnot
        have hpos : 0 < (b - a) r := by rw [Finsupp.tsub_apply]; omega
        rw [hba_eq_two, add_apply, Finsupp.single_eq_of_ne hnot.1,
          Finsupp.single_eq_of_ne hnot.2] at hpos
        omega
      by_cases hri : r = i
      · subst hri
        have hij2 : r ≠ j₂ := by rintro rfl; omega
        refine ⟨j₂, hj₂_lt, ?_, hy₂⟩
        rwa [add_single_tsub_single_comm a hij2 (by omega)]
      · have hrp : r = p := hr_ip.resolve_left hri
        subst hrp
        refine ⟨j₁, hj₁_lt, hx₁, ?_⟩
        convert hz using 1; ext v
        have h1 := Finsupp.ext_iff.mp hba_eq_two v; have h2 := Finsupp.ext_iff.mp hab_eq_two v
        simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> subst_vars <;> omega

private lemma step_two_exchange {S : Set (I →₀ ℕ)} (hS : IsMConvex S) {x : I →₀ ℕ} (hx : x ∈ S)
    {p k u₁ u₂ : I} (hku₁ : k ≠ u₁) (hku₂ : k ≠ u₂)
    (hw : (x + Finsupp.single p 1 - Finsupp.single u₁ 1) +
        Finsupp.single k 1 - Finsupp.single u₂ 1 ∈ S) :
    ∃ r : I, (r = u₁ ∨ r = u₂) ∧ x + Finsupp.single k 1 - Finsupp.single r 1 ∈ S ∧
      ((x + Finsupp.single p 1 - Finsupp.single u₁ 1) +
        Finsupp.single k 1 - Finsupp.single u₂ 1) -
        Finsupp.single k 1 + Finsupp.single r 1 ∈ S := by
  classical
  let w : I →₀ ℕ := (x + Finsupp.single p 1 - Finsupp.single u₁ 1) +
    Finsupp.single k 1 - Finsupp.single u₂ 1
  have hxk_w : x k < w k := by
    change x k < ((x + Finsupp.single p (1 : ℕ) - Finsupp.single u₁ (1 : ℕ)) +
      Finsupp.single k (1 : ℕ) - Finsupp.single u₂ (1 : ℕ)) k
    simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    rw [Finsupp.single_eq_of_ne hku₁, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hku₂]
    omega
  have hw_le : w - x ≤ Finsupp.single p 1 + Finsupp.single k 1 := fun v ↦ by
    change ((x + Finsupp.single p (1 : ℕ) - Finsupp.single u₁ (1 : ℕ)) +
      Finsupp.single k (1 : ℕ) - Finsupp.single u₂ (1 : ℕ)) v - x v ≤
      (Finsupp.single p (1 : ℕ) + Finsupp.single k (1 : ℕ)) v
    simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hw_deg : (w - x).degree ≤ 2 := by
    have hle_sum : (w - x).degree ≤ (Finsupp.single p 1 + Finsupp.single k 1).degree := by
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      exact (Finset.sum_le_sum fun v _ ↦ hw_le v).trans (Finset.sum_le_sum_of_subset fun v hv ↦ by
        rw [Finsupp.mem_support_iff] at hv ⊢; have := hw_le v; omega)
    simpa [map_add, Finsupp.degree_single] using hle_sum
  obtain ⟨r, hxr_w, hxr_mem, hw_r⟩ := symmetric_exchange_of_degree_le_two hS hx hw hw_deg hxk_w
  refine ⟨r, ?_, hxr_mem, hw_r⟩
  by_contra hnot; push Not at hnot
  change ((x + Finsupp.single p (1 : ℕ) - Finsupp.single u₁ (1 : ℕ)) +
    Finsupp.single k (1 : ℕ) - Finsupp.single u₂ (1 : ℕ)) r < x r at hxr_w
  simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hxr_w
  rw [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hxr_w
  omega

/-- **Murota's Symmetric Exchange Theorem**: in an $\mathrm{M}$-convex set $S \subseteq
(I \to_0 \mathbb{N})$, for every $a, b \in S$ and $i \in I$ with $a_i < b_i$, there exists
$j \in I$ with $b_j < a_j$ such that both $a + e_i - e_j \in S$ and $b - e_i + e_j \in S$. -/
theorem symmetric_exchange {S : Set (I →₀ ℕ)} (hS : IsMConvex S) {a b : I →₀ ℕ}
    (ha : a ∈ S) (hb : b ∈ S) {i : I} (hi : a i < b i) :
    ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S ∧
      b - Finsupp.single i 1 + Finsupp.single j 1 ∈ S := by
  classical
  suffices h : ∀ m : ℕ, ∀ x ∈ S, ∀ y ∈ S, (y - x).degree = m → ∀ k : I, x k < y k →
      ∃ j : I, y j < x j ∧ x + Finsupp.single k 1 - Finsupp.single j 1 ∈ S ∧
        y - Finsupp.single k 1 + Finsupp.single j 1 ∈ S from
    h (b - a).degree a ha b hb rfl i hi
  intro m; refine Nat.strongRecOn m fun m ih x hx y hy hdeg k hxk ↦ ?_
  by_cases hle2 : m ≤ 2
  · exact symmetric_exchange_of_degree_le_two hS hx hy (hdeg ▸ hle2) hxk
  · have hex_p : ∃ p : I, x p < y p ∧ (p = k → x k + 1 < y k) := by
      by_cases h2 : x k + 1 < y k
      · exact ⟨k, hxk, fun _ ↦ h2⟩
      · have hle_yx : Finsupp.single k 1 ≤ y - x := by
          rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega
        have hrem_pos : 0 < ((y - x) - Finsupp.single k 1).degree := by
          have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle_yx)
          rw [map_add, Finsupp.degree_single, hdeg] at h; omega
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr
          (show (y - x) - Finsupp.single k 1 ≠ 0 from fun h0 ↦ by
            rw [h0, map_zero] at hrem_pos; omega)
        rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.tsub_apply,
          Finsupp.single_apply] at hp
        split_ifs at hp with hpk
        · subst hpk; omega
        · exact ⟨p, by omega, fun h ↦ absurd h hpk⟩
    obtain ⟨p, hxp, hpk_cond⟩ := hex_p
    have z_lt_y : ∀ {q : I}, y q < x q →
        (x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) k < y k := fun {q} hyq ↦ by
      rw [Finsupp.tsub_apply, add_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h1 h2
      · omega
      · subst h1; have := hpk_cond rfl; omega
      · omega
      · omega
    have j_lt_x : ∀ {q j : I}, y q < x q →
        y j < (x + Finsupp.single p (1 : ℕ) - Finsupp.single q (1 : ℕ)) j → y j < x j ∧ j ≠ p :=
      fun {q j} hyq hjz ↦ by
        rw [Finsupp.tsub_apply, add_apply, Finsupp.single_apply,
          Finsupp.single_apply] at hjz
        split_ifs at hjz with h1 h2
        · subst h1 h2; omega
        · subst h1; omega
        · exact ⟨by omega, h1⟩
        · exact ⟨by omega, h1⟩
    obtain ⟨q₁, hyq₁, hz₁⟩ := hS.forward_exchange hx hy hxp
    have hstep1 := degree_tsub_step_add_one hxp hyq₁
    obtain ⟨j₁, hyj₁_z₁, hw₁, hy_j₁⟩ := ih _ (by omega) _ hz₁ y hy rfl k (z_lt_y hyq₁)
    obtain ⟨hyj₁, _⟩ := j_lt_x hyq₁ hyj₁_z₁
    by_cases hxj₁ : x + Finsupp.single k 1 - Finsupp.single j₁ 1 ∈ S
    · exact ⟨j₁, hyj₁, hxj₁, hy_j₁⟩
    · have hkq₁ : k ≠ q₁ := by rintro rfl; omega
      have hkj₁ : k ≠ j₁ := by rintro rfl; omega
      obtain ⟨r₁, hr₁_cases, hxr₁_mem, hw₁_r₁⟩ := step_two_exchange hS hx hkq₁ hkj₁ hw₁
      have hr₁_ne_j₁ : r₁ ≠ j₁ := fun h ↦ hxj₁ (h ▸ hxr₁_mem)
      have hr₁_eq_q₁ : r₁ = q₁ := hr₁_cases.resolve_right hr₁_ne_j₁
      have hq₁_ne_j₁ : q₁ ≠ j₁ := hr₁_eq_q₁ ▸ hr₁_ne_j₁
      have hz₂_eq : x + Finsupp.single p 1 - Finsupp.single j₁ 1 =
          ((x + Finsupp.single p 1 - Finsupp.single q₁ 1) +
            Finsupp.single k 1 - Finsupp.single j₁ 1) -
            Finsupp.single k 1 + Finsupp.single r₁ 1 := by
        subst hr₁_eq_q₁; ext v
        simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        have _ := hxp; have _ := hyq₁; have _ := hyj₁; have _ := hq₁_ne_j₁
        split_ifs <;> subst_vars <;> (try contradiction) <;> omega
      have hz₂ : x + Finsupp.single p 1 - Finsupp.single j₁ 1 ∈ S := hz₂_eq ▸ hw₁_r₁
      have hstep2 := degree_tsub_step_add_one hxp hyj₁
      obtain ⟨j₂, hyj₂_z₂, hw₂, hy_j₂⟩ := ih _ (by omega) _ hz₂ y hy rfl k (z_lt_y hyj₁)
      obtain ⟨hyj₂, _⟩ := j_lt_x hyj₁ hyj₂_z₂
      have hkj₂ : k ≠ j₂ := by rintro rfl; omega
      obtain ⟨r₂, hr₂_cases, hxr₂_mem, _⟩ := step_two_exchange hS hx hkj₁ hkj₂ hw₂
      rcases hr₂_cases with rfl | rfl
      · exact ⟨r₂, hyj₁, hxr₂_mem, hy_j₁⟩
      · exact ⟨r₂, hyj₂, hxr₂_mem, hy_j₂⟩

/-- Equivalence of $\mathrm{M}$-convexity with Murota's simultaneous symmetric exchange axiom. -/
theorem iff_symmetric_exchange {S : Set (I →₀ ℕ)} :
    IsMConvex S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ i : I, a i < b i →
      ∃ j : I, b j < a j ∧ a + Finsupp.single i 1 - Finsupp.single j 1 ∈ S ∧
        b - Finsupp.single i 1 + Finsupp.single j 1 ∈ S :=
  ⟨fun hS _ ha _ hb _ hi ↦ hS.symmetric_exchange ha hb hi,
    fun hSA ↦ iff_forward_exchange.mpr fun a ha b hb i hi ↦
      let ⟨j, hj, ha', _⟩ := hSA a ha b hb i hi; ⟨j, hj, ha'⟩⟩

/-- An elementary exchange step in $S \subseteq (I \to_0 \mathbb{N})$ moves from $a \in S$ to
$b = a + e_i - e_j \in S$ along distinct coordinates $i \ne j$ with $a_j \ge 1$. -/
def ElemStep (S : Set (I →₀ ℕ)) (a b : I →₀ ℕ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∃ i j : I, i ≠ j ∧ 1 ≤ a j ∧ b = a + Finsupp.single i 1 - Finsupp.single j 1

lemma elemStep_def (S : Set (I →₀ ℕ)) (a b : I →₀ ℕ) :
    ElemStep S a b =
      (a ∈ S ∧ b ∈ S ∧
        ∃ i j : I, i ≠ j ∧ 1 ≤ a j ∧ b = a + Finsupp.single i 1 - Finsupp.single j 1) := by
  unfold ElemStep; rfl

@[simp, grind =]
lemma elemStep_iff {S : Set (I →₀ ℕ)} {a b : I →₀ ℕ} :
    ElemStep S a b ↔
      a ∈ S ∧ b ∈ S ∧
        ∃ i j : I, i ≠ j ∧ 1 ≤ a j ∧ b = a + Finsupp.single i 1 - Finsupp.single j 1 := by
  rw [elemStep_def]

/-- Connectivity of the elementary basis-exchange graph on any $\mathrm{M}$-convex set: any two
points $a, b \in S$ are joined by a finite sequence of elementary exchanges inside $S$. -/
theorem reflTransGen_elemStep {S : Set (I →₀ ℕ)} (hS : IsMConvex S) {a b : I →₀ ℕ}
    (ha : a ∈ S) (hb : b ∈ S) : Relation.ReflTransGen (ElemStep S) a b := by
  classical
  suffices h : ∀ n : ℕ, ∀ x ∈ S, (b - x).degree = n → Relation.ReflTransGen (ElemStep S) x b from
    h (b - a).degree a ha rfl
  intro n; induction n with
  | zero =>
    intro x hx h0
    have hbx : b - x = 0 := (Finsupp.degree_eq_zero_iff _).mp h0
    have hxb : x - b = 0 := (Finsupp.degree_eq_zero_iff _).mp
      ((degree_tsub_eq_of_degree_eq (hS.degree_eq hb hx)).trans h0)
    have hEq : x = b := le_antisymm (tsub_eq_zero_iff_le.mp hxb) (tsub_eq_zero_iff_le.mp hbx)
    exact hEq ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    intro x hx hdeg
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
      (show b - x ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hdeg; omega)
    have hxi : x i < b i := by rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hi; omega
    obtain ⟨j, hbj, hx'⟩ := hS.forward_exchange hx hb hxi
    have hij : i ≠ j := by rintro rfl; omega
    have hstep : ElemStep S x (x + Finsupp.single i 1 - Finsupp.single j 1) :=
      elemStep_iff.mpr ⟨hx, hx', i, j, hij, by omega, rfl⟩
    have hlt := degree_tsub_step_add_one hxi hbj
    exact Relation.ReflTransGen.head hstep (ih _ hx' (by omega))

/-- Intersecting an $\mathrm{M}$-convex set with a coordinatewise upper box $\{a \mid \forall i,
a_i \le u_i\}$ preserves $\mathrm{M}$-convexity. -/
theorem upperTrunc {S : Set (I →₀ ℕ)} (hS : IsMConvex S) (u : I → ℕ) :
    IsMConvex {a ∈ S | ∀ i : I, a i ≤ u i} := by
  classical
  rintro a ⟨ha, hau⟩ b ⟨hb, hbu⟩ i hbi
  obtain ⟨j, haj, hmem⟩ := hS a ha b hb i hbi
  refine ⟨j, haj, hmem, fun k ↦ ?_⟩
  simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
  have _ := hau i; have _ := hau k; have _ := hbu j
  split_ifs <;> subst_vars <;> omega

/-- Intersecting an $\mathrm{M}$-convex set with a coordinatewise lower cone $\{a \mid \ell \le a\}$
preserves $\mathrm{M}$-convexity. -/
theorem lowerTrunc {S : Set (I →₀ ℕ)} (hS : IsMConvex S) (ℓ : I →₀ ℕ) :
    IsMConvex {a ∈ S | ℓ ≤ a} := by
  classical
  rintro a ⟨ha, haℓ⟩ b ⟨hb, hbℓ⟩ i hbi
  obtain ⟨j, haj, hmem⟩ := hS a ha b hb i hbi
  refine ⟨j, haj, hmem, fun k ↦ ?_⟩
  simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
  have _ := haℓ j; have _ := haℓ k; have _ := hbℓ i
  split_ifs <;> subst_vars <;> omega

/-- Translating an $\mathrm{M}$-convex set by a unit coordinate vector $e_k$ preserves
$\mathrm{M}$-convexity. -/
theorem add_single {S : Set (I →₀ ℕ)} (hS : IsMConvex S) (k : I) :
    IsMConvex ((· + Finsupp.single k 1) '' S) := by
  classical
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ i hbi
  rw [add_apply, add_apply] at hbi
  obtain ⟨j, haj, hmem⟩ := hS a ha b hb i (by omega)
  refine ⟨j, by rw [add_apply, add_apply]; omega,
    a - Finsupp.single i 1 + Finsupp.single j 1, hmem, ?_⟩
  ext v
  simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

end SymmetricExchange

end IsMConvex

/-! ### 2. Lorentzian Truncations and Formal Variable Integration -/

namespace MvPolynomial

section UpperTrunc

variable {I R : Type*} [CommSemiring R]

/-- Coordinatewise upper truncation $\mathrm{trunc}_{\le u}(f) = \sum_{m \le u} f_m x^m$, retaining
monomials $x^m$ satisfying $m_i \le u_i$ for all $i \in I$. -/
noncomputable def upperTrunc (u : I → ℕ) (f : MvPolynomial I R) : MvPolynomial I R :=
  have := Classical.decPred fun m : I →₀ ℕ ↦ ∀ i : I, m i ≤ u i
  ∑ m ∈ f.support.filter (fun m ↦ ∀ i : I, m i ≤ u i), monomial m (f.coeff m)

lemma upperTrunc_def (u : I → ℕ) [DecidablePred fun m : I →₀ ℕ ↦ ∀ i : I, m i ≤ u i]
    (f : MvPolynomial I R) :
    upperTrunc u f = ∑ m ∈ f.support.filter (fun m ↦ ∀ i : I, m i ≤ u i), monomial m (f.coeff m) :=
  by
    unfold upperTrunc
    exact Finset.sum_congr (by congr 1) fun _ _ ↦ rfl

@[simp, grind =]
theorem coeff_upperTrunc (u : I → ℕ) (f : MvPolynomial I R) (m : I →₀ ℕ)
    [Decidable (∀ i : I, m i ≤ u i)] :
    (upperTrunc u f).coeff m = if ∀ i : I, m i ≤ u i then f.coeff m else 0 := by
  classical
  rw [upperTrunc_def, coeff_sum]; simp_rw [coeff_monomial]
  split_ifs with hle
  · by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m (fun _ _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb)
        (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨hm, hle⟩) hnot),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun (h : m = b) ↦
        False.elim (hm (h.symm ▸ (Finset.mem_filter.mp hb).1)), notMem_support_iff.mp hm]
  · exact Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun (h : m = b) ↦
      False.elim (hle (h.symm ▸ (Finset.mem_filter.mp hb).2))

@[simp]
theorem upperTrunc_zero (u : I → ℕ) : upperTrunc u (0 : MvPolynomial I R) = 0 := by
  classical ext m; simp

@[simp]
theorem upperTrunc_add (u : I → ℕ) (f g : MvPolynomial I R) :
    upperTrunc u (f + g) = upperTrunc u f + upperTrunc u g := by
  classical
  ext m; by_cases h : ∀ i : I, m i ≤ u i <;> simp [coeff_upperTrunc, h]

@[simp]
theorem upperTrunc_smul (u : I → ℕ) (c : R) (f : MvPolynomial I R) :
    upperTrunc u (c • f) = c • upperTrunc u f := by
  classical
  ext m; by_cases h : ∀ i : I, m i ≤ u i <;> simp [coeff_upperTrunc, h]

@[simp]
theorem upperTrunc_monomial (u : I → ℕ) (m : I →₀ ℕ) (a : R) [Decidable (∀ i : I, m i ≤ u i)] :
    upperTrunc u (monomial m a) = if ∀ i : I, m i ≤ u i then monomial m a else 0 := by
  classical
  ext n; by_cases hm : ∀ i : I, m i ≤ u i <;> by_cases hn : ∀ i : I, n i ≤ u i <;>
    by_cases hmn : n = m
  · subst hmn; simp [coeff_upperTrunc, hm]
  · simp [coeff_upperTrunc, hm, hn]
  · subst hmn; exact absurd hm hn
  · simp [coeff_upperTrunc, hm, hn, coeff_monomial, hmn]
  · subst hmn; exact absurd hn hm
  · simp [coeff_upperTrunc, hm, hn, coeff_monomial, hmn]
  · subst hmn; simp [coeff_upperTrunc, hm]
  · simp [coeff_upperTrunc, hm, hn]

/-- Support of `MvPolynomial.upperTrunc` as a filtered `Finset`. -/
theorem support_upperTrunc (u : I → ℕ) [DecidablePred fun m : I →₀ ℕ ↦ ∀ i : I, m i ≤ u i]
    (f : MvPolynomial I R) :
    (upperTrunc u f).support = f.support.filter (fun m ↦ ∀ i : I, m i ≤ u i) := by
  ext m; rw [mem_support_iff, Finset.mem_filter, mem_support_iff, coeff_upperTrunc]
  split_ifs with h <;> simp [h]

/-- Support of `MvPolynomial.upperTrunc` as a subset of $I \to_0 \mathbb{N}$. -/
theorem coe_support_upperTrunc (u : I → ℕ) (f : MvPolynomial I R) :
    ((upperTrunc u f).support : Set (I →₀ ℕ)) =
      {m : I →₀ ℕ | m ∈ (f.support : Set (I →₀ ℕ)) ∧ ∀ i : I, m i ≤ u i} := by
  classical
  ext m; simp [mem_support_iff, coeff_upperTrunc]
  by_cases h : ∀ i : I, m i ≤ u i <;> simp [h]

/-- Coordinatewise upper truncation preserves homogeneity of degree $d$. -/
theorem IsHomogeneous.upperTrunc {d : ℕ} {f : MvPolynomial I R} (hf : f.IsHomogeneous d)
    (u : I → ℕ) : (MvPolynomial.upperTrunc u f).IsHomogeneous d := by
  classical
  intro m hm; rw [coeff_upperTrunc] at hm
  split_ifs at hm with h <;> [exact hf hm; exact absurd rfl hm]

/-- Partial differentiation of an upper truncation lowers the $i$-th cap by $1$ (and vanishes when
$u_i = 0$). -/
theorem pderiv_upperTrunc [DecidableEq I] (u : I → ℕ) (i : I) (f : MvPolynomial I R) :
    pderiv i (upperTrunc u f) =
      if u i = 0 then 0 else upperTrunc (Function.update u i (u i - 1)) (pderiv i f) := by
  classical
  ext m; split_ifs with hui
  · rw [coeff_pderiv, coeff_upperTrunc, ite_eq_right_iff.mpr fun hle ↦ by
      have h := hle i; simp [hui] at h, zero_mul]
    simp
  · rw [coeff_pderiv, coeff_upperTrunc, coeff_upperTrunc, coeff_pderiv]
    have hiff : (∀ k : I, (m + Finsupp.single i (1 : ℕ)) k ≤ u k) ↔
        (∀ k : I, m k ≤ Function.update u i (u i - 1) k) := by
      refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · have hk := h k; rw [add_apply] at hk
        by_cases hki : k = i
        · rw [hki, Finsupp.single_eq_same] at hk; rw [hki, Function.update_self]; omega
        · rw [Finsupp.single_eq_of_ne hki] at hk; rw [Function.update_of_ne hki]; omega
      · have hk := h k; rw [add_apply]
        by_cases hki : k = i
        · rw [hki, Function.update_self] at hk; rw [hki, Finsupp.single_eq_same]; omega
        · rw [Function.update_of_ne hki] at hk; rw [Finsupp.single_eq_of_ne hki]; omega
    by_cases h2 : ∀ k : I, m k ≤ Function.update u i (u i - 1) k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr h2) h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul]

end UpperTrunc

section UpperTruncLorentzian

/-- **Ross–Süß–Wannerer Upper-Truncation Theorem**: for every degree-$d$ Lorentzian polynomial $f$
over a linearly ordered field $K$ and every upper bound $u : I \to \mathbb{N}$, the coordinatewise
upper truncation $\mathrm{trunc}_{\le u}(f)$ is Lorentzian of degree $d$. -/
theorem IsLorentzian.upperTrunc {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d) (u : I → ℕ) :
    (MvPolynomial.upperTrunc u f).IsLorentzian d := by
  classical
  induction d generalizing f u with
  | zero =>
    refine isLorentzian_zero_iff.mpr ⟨hf.isHomogeneous.upperTrunc u, fun m ↦ ?_⟩
    rw [coeff_upperTrunc]; split_ifs <;> [exact hf.coeff_nonneg m; exact le_rfl]
  | succ d ih =>
    rcases d with _ | _ | d
    · refine isLorentzian_one_iff.mpr ⟨hf.isHomogeneous.upperTrunc u, fun m ↦ ?_⟩
      rw [coeff_upperTrunc]; split_ifs <;> [exact hf.coeff_nonneg m; exact le_rfl]
    · refine isLorentzian_two_iff.mpr ⟨hf.isHomogeneous.upperTrunc u, fun m ↦ ?_, ?_, ?_⟩
      · rw [coeff_upperTrunc]; split_ifs <;> [exact hf.coeff_nonneg m; exact le_rfl]
      · let π : (I → K) →ₗ[K] (I → K) :=
          { toFun := fun x k ↦ if u k = 0 then 0 else x k
            map_add' := fun x y ↦ funext fun k ↦ by dsimp; split_ifs <;> simp
            map_smul' := fun c x ↦ funext fun k ↦ by dsimp; split_ifs <;> simp }
        have heval_le : ∀ x : I → K, eval x (MvPolynomial.upperTrunc u f) ≤ eval (π x) f :=
          fun x ↦ by
            rw [eval_eq, eval_eq]
            have hsub : (MvPolynomial.upperTrunc u f).support ⊆ f.support := by
              rw [support_upperTrunc]; exact Finset.filter_subset _ _
            rw [Finset.sum_subset hsub fun m _ hm ↦ by rw [notMem_support_iff.mp hm, zero_mul]]
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [coeff_upperTrunc]; split_ifs with hle
            · refine le_of_eq (congrArg (f.coeff m * ·) (Finset.prod_congr rfl fun k hk ↦ ?_))
              have hmk : 1 ≤ m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
              have huk : u k ≠ 0 := by have := hle k; omega
              simp [π, huk]
            · rw [zero_mul]
              by_cases hex0 : ∃ k ∈ m.support, u k = 0
              · obtain ⟨k, hk, huk0⟩ := hex0
                have hmk : m k ≠ 0 := Finsupp.mem_support_iff.mp hk
                rw [Finset.prod_eq_zero hk (by simp [π, huk0, zero_pow hmk]), mul_zero]
              · push Not at hex0 hle
                obtain ⟨i, hi_gt⟩ := hle
                have hi_supp : i ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
                have hui_pos : 1 ≤ u i := Nat.pos_of_ne_zero (hex0 i hi_supp)
                have hm_deg : m.degree = 2 := by
                  rw [Finsupp.degree_apply]
                  exact (hf.isHomogeneous.degree_eq_sum_deg_support hm).symm
                have hge : Finsupp.single i (2 : ℕ) ≤ m := Finsupp.single_le_iff.mpr (by omega)
                have hm_eq : m = Finsupp.single i (2 : ℕ) := by
                  have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hge)
                  rw [map_add, Finsupp.degree_single, hm_deg] at h
                  have h0 := (Finsupp.degree_eq_zero_iff (m - Finsupp.single i 2)).mp (by omega)
                  simpa [h0] using (tsub_add_cancel_of_le hge).symm
                refine mul_nonneg (hf.coeff_nonneg _) (Finset.prod_nonneg fun j _ ↦ ?_)
                rw [hm_eq, Finsupp.single_apply]
                split_ifs
                · exact _root_.sq_nonneg _
                · rw [pow_zero]; exact zero_le_one
        have hH := (isLorentzian_two_iff.mp hf).2.2.1
        rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
          QuadraticForm.hasLorentzianBound_iff_exists_ker] at hH ⊢
        obtain ⟨φ, hφ⟩ := hH
        refine ⟨φ.comp π, fun x hx ↦ ?_⟩
        rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval (hf.isHomogeneous.upperTrunc u) x]
        exact (mul_le_mul_of_nonneg_left (heval_le x) (by norm_num)).trans
          ((scalarHessian_toQuadraticForm'_eq_two_mul_eval hf.isHomogeneous (π x)).symm.trans_le
            (hφ (π x) hx))
      · rw [coe_support_upperTrunc]; exact hf.isMConvex_support.upperTrunc u
    · refine isLorentzian_succ_succ_succ_iff.mpr
        ⟨hf.isHomogeneous.upperTrunc u, ?_, fun i ↦ ?_⟩
      · rw [coe_support_upperTrunc]; exact hf.isMConvex_support.upperTrunc u
      · rw [pderiv_upperTrunc]
        split_ifs with hui
        · exact isLorentzian_zero (d + 2)
        · exact ih (hf.pderiv i) (Function.update u i (u i - 1))

end UpperTruncLorentzian

section IntegAndLowerTrunc

/-- Formal single-variable integration $\int_0^{x_i} f \, dt_i =
\sum_{m \in \mathrm{supp}(f)} \frac{f_m}{m_i + 1} x^{m + e_i}$ over a field $K$. -/
noncomputable def integVar {I K : Type*} [Field K] (i : I) (f : MvPolynomial I K) :
    MvPolynomial I K :=
  ∑ m ∈ f.support, monomial (m + Finsupp.single i 1) (f.coeff m / ((m i : K) + 1))

lemma integVar_def {I K : Type*} [Field K] (i : I) (f : MvPolynomial I K) :
    integVar i f =
      ∑ m ∈ f.support, monomial (m + Finsupp.single i 1) (f.coeff m / ((m i : K) + 1)) := by
  unfold integVar; rfl

@[simp, grind =]
theorem coeff_integVar {I K : Type*} [Field K] (i : I) (f : MvPolynomial I K) (m : I →₀ ℕ) :
    (integVar i f).coeff m =
      if m i = 0 then 0 else f.coeff (m - Finsupp.single i 1) / (m i : K) := by
  classical
  rw [integVar_def, coeff_sum]; simp_rw [coeff_monomial]
  split_ifs with hmi
  · refine Finset.sum_eq_zero fun n _ ↦ ite_eq_right_iff.mpr fun (h : m = n + _) ↦ ?_
    have hi := Finsupp.ext_iff.mp h i; simp [hmi] at hi
  · have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hmi)
    have hcast : (((m - Finsupp.single i (1 : ℕ)) i : K) + 1) = (m i : K) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_one (R := K), ← Nat.cast_add,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hmi)]
    by_cases hm : m - Finsupp.single i 1 ∈ f.support
    · rw [Finset.sum_eq_single (m - Finsupp.single i 1)
        (fun _ _ hne ↦ ite_eq_right_iff.mpr fun (h : m = _) ↦
          False.elim (hne (by rw [h, add_tsub_cancel_right])))
        (fun hnot ↦ absurd hm hnot),
        tsub_add_cancel_of_le hle, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hcast]
    · rw [Finset.sum_eq_zero fun n _ ↦ ite_eq_right_iff.mpr fun (h : m = _) ↦
        False.elim (hm (by rwa [h, add_tsub_cancel_right])), notMem_support_iff.mp hm, zero_div]

@[simp]
theorem integVar_zero {I K : Type*} [Field K] (i : I) :
    integVar i (0 : MvPolynomial I K) = 0 := by ext m; simp

@[simp]
theorem integVar_add {I K : Type*} [Field K] (i : I) (f g : MvPolynomial I K) :
    integVar i (f + g) = integVar i f + integVar i g := by
  ext m; by_cases h : m i = 0 <;> simp [coeff_integVar, h, add_div]

@[simp]
theorem integVar_smul {I K : Type*} [Field K] (i : I) (c : K) (f : MvPolynomial I K) :
    integVar i (c • f) = c • integVar i f := by
  ext m; by_cases h : m i = 0 <;> simp [coeff_integVar, h, mul_div_assoc]

@[simp]
theorem integVar_monomial {I K : Type*} [Field K] (i : I) (m : I →₀ ℕ) (a : K) :
    integVar i (monomial m a) = monomial (m + Finsupp.single i 1) (a / ((m i : K) + 1)) := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  · rw [integVar_def, support_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
      Finset.sum_singleton, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Formal integrations in any two variables commute. -/
theorem integVar_comm {I K : Type*} [Field K] (i j : I) (f : MvPolynomial I K) :
    integVar i (integVar j f) = integVar j (integVar i f) := by
  classical
  by_cases hij : i = j
  · subst hij; rfl
  · ext m; simp only [coeff_integVar]
    have h1 : (m - Finsupp.single i (1 : ℕ)) j = m j := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij), Nat.sub_zero]
    have h2 : (m - Finsupp.single j (1 : ℕ)) i = m i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, Nat.sub_zero]
    rw [h1, h2]
    by_cases hmi : m i = 0 <;> by_cases hmj : m j = 0 <;>
      simp [hmi, hmj, tsub_tsub, add_comm (Finsupp.single i 1), div_div, mul_comm (m j : K)]

/-- Support of `MvPolynomial.integVar` in characteristic zero as a mapped `Finset`. -/
theorem support_integVar {I K : Type*} [Field K] [CharZero K] (i : I) (f : MvPolynomial I K) :
    (integVar i f).support =
      f.support.map ⟨(· + Finsupp.single i 1), add_left_injective (Finsupp.single i 1)⟩ := by
  ext m
  simp only [mem_support_iff, coeff_integVar, Finset.mem_map, Function.Embedding.coeFn_mk]
  split_ifs with hmi
  · simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro n _ hEq
    have hi := Finsupp.ext_iff.mp hEq i
    rw [add_apply, Finsupp.single_eq_same, hmi] at hi; omega
  · rw [div_ne_zero_iff, and_iff_left (Nat.cast_ne_zero.mpr hmi)]
    have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hmi)
    exact ⟨fun h ↦ ⟨m - Finsupp.single i 1, h, tsub_add_cancel_of_le hle⟩,
      fun ⟨n, hn, hEq⟩ ↦ hEq ▸ (add_tsub_cancel_right n _).symm ▸ hn⟩

/-- Support of `MvPolynomial.integVar` in characteristic zero as a translated subset. -/
theorem coe_support_integVar {I K : Type*} [Field K] [CharZero K] (i : I)
    (f : MvPolynomial I K) :
    ((integVar i f).support : Set (I →₀ ℕ)) =
      (· + Finsupp.single i 1) '' (f.support : Set (I →₀ ℕ)) := by
  rw [support_integVar, Finset.coe_map]; rfl

/-- Formal variable integration raises homogeneous degree by $1$. -/
theorem IsHomogeneous.integVar {I K : Type*} [Field K] {d : ℕ} {f : MvPolynomial I K}
    (hf : f.IsHomogeneous d) (i : I) : (MvPolynomial.integVar i f).IsHomogeneous (d + 1) := by
  rw [integVar_def, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun m hm ↦ (mem_homogeneousSubmodule (d + 1) _).mpr ?_
  refine isHomogeneous_monomial _ ?_
  rw [map_add, Finsupp.degree_single, Finsupp.degree_apply,
    ← hf.degree_eq_sum_deg_support hm]

/-- Differentiating `integVar i f` with respect to the same variable $x_i$ recovers $f$. -/
@[simp]
theorem pderiv_integVar_same {I K : Type*} [Field K] [CharZero K] (i : I)
    (f : MvPolynomial I K) : pderiv i (integVar i f) = f := by
  ext m; rw [coeff_pderiv, coeff_integVar]
  have hne : (m + Finsupp.single i (1 : ℕ)) i ≠ 0 := by
    rw [add_apply, Finsupp.single_eq_same]; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, add_tsub_cancel_right,
    show (m + Finsupp.single i (1 : ℕ)) i = m i + 1 by
      rw [add_apply, Finsupp.single_eq_same],
    Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero (m i))]

/-- Partial differentiation in $x_j$ ($j \ne i$) commutes with formal integration in $x_i$. -/
theorem pderiv_integVar_of_ne {I K : Type*} [Field K] {i j : I} (hij : j ≠ i)
    (f : MvPolynomial I K) : pderiv j (integVar i f) = integVar i (pderiv j f) := by
  classical
  ext m; rw [coeff_pderiv, coeff_integVar, coeff_integVar]
  have hmi : (m + Finsupp.single j (1 : ℕ)) i = m i := by
    rw [add_apply, Finsupp.single_eq_of_ne hij.symm, add_zero]
  rw [hmi]; split_ifs with h0
  · exact zero_mul _
  · rw [coeff_pderiv]
    have hsub : m + Finsupp.single j 1 - Finsupp.single i 1 =
        (m - Finsupp.single i 1) + Finsupp.single j 1 := by
      ext k
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    have hmj : (m - Finsupp.single i (1 : ℕ)) j = m j := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, Nat.sub_zero]
    rw [hsub, hmj, div_mul_eq_mul_div]

/-- Formal integration in any coordinate variable preserves Lorentzianity, raising degree by $1$. -/
theorem IsLorentzian.integVar {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d) (i : I) :
    (MvPolynomial.integVar i f).IsLorentzian (d + 1) := by
  classical
  induction d generalizing f with
  | zero =>
    refine isLorentzian_one_iff.mpr ⟨hf.isHomogeneous.integVar i, fun m ↦ ?_⟩
    rw [coeff_integVar]
    split_ifs <;> [exact le_rfl; exact div_nonneg (hf.coeff_nonneg _) (Nat.cast_nonneg _)]
  | succ d ih =>
    rcases d with _ | d
    · refine isLorentzian_two_iff.mpr ⟨hf.isHomogeneous.integVar i, fun m ↦ ?_, ?_, ?_⟩
      · rw [coeff_integVar]
        split_ifs <;> [exact le_rfl; exact div_nonneg (hf.coeff_nonneg _) (Nat.cast_nonneg _)]
      · rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
          QuadraticForm.hasLorentzianBound_iff_exists_ker]
        refine ⟨LinearMap.proj i, fun x hx ↦ ?_⟩
        have hxi : x i = 0 := hx
        rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval (hf.isHomogeneous.integVar i) x,
          eval_eq, Finset.sum_eq_zero fun m hm ↦ ?_, mul_zero]
        have hmi : m i ≠ 0 := fun h0 ↦ mem_support_iff.mp hm (by simp [coeff_integVar, h0])
        rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmi) (by rw [hxi, zero_pow hmi]),
          mul_zero]
      · rw [coe_support_integVar]; exact hf.isMConvex_support.add_single i
    · refine isLorentzian_succ_succ_succ_iff.mpr
        ⟨hf.isHomogeneous.integVar i, ?_, fun j ↦ ?_⟩
      · rw [coe_support_integVar]; exact hf.isMConvex_support.add_single i
      · by_cases hji : j = i
        · subst hji; rwa [pderiv_integVar_same]
        · rw [pderiv_integVar_of_ne hji]; exact ih (hf.pderiv j)

private noncomputable def integVarLin {I K : Type*} [Field K] (i : I) :
    MvPolynomial I K →ₗ[K] MvPolynomial I K where
  toFun := integVar i
  map_add' := integVar_add i
  map_smul' := integVar_smul i

private noncomputable def integSubmonoid (I K : Type*) [Field K] :
    Submonoid (Module.End K (MvPolynomial I K)) :=
  Submonoid.closure (Set.range fun i : I ↦ integVarLin (K := K) i)

private lemma integSubmonoid_mul_comm {I K : Type*} [Field K]
    {a b : Module.End K (MvPolynomial I K)}
    (ha : a ∈ integSubmonoid I K) (hb : b ∈ integSubmonoid I K) : a * b = b * a :=
  Submonoid.closure_induction₂
    (fun _ _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ hi ▸ hj ▸ LinearMap.ext fun f ↦ integVar_comm i j f)
    (fun _ _ ↦ by rw [one_mul, mul_one]) (fun _ _ ↦ by rw [mul_one, one_mul])
    (fun _ _ _ _ _ _ hxz hyz ↦ by rw [mul_assoc, hyz, ← mul_assoc, hxz, mul_assoc])
    (fun _ _ _ _ _ _ hzx hzy ↦ by rw [← mul_assoc, hzx, mul_assoc, hzy, ← mul_assoc]) ha hb

private noncomputable local instance instCommMonoidIntegSubmonoid (I K : Type*) [Field K] :
    CommMonoid (integSubmonoid I K) where
  mul_comm a b := Subtype.ext (integSubmonoid_mul_comm a.property b.property)

private lemma integVarLin_mem_integSubmonoid {I K : Type*} [Field K] (i : I) :
    integVarLin (K := K) i ∈ integSubmonoid I K := Submonoid.subset_closure ⟨i, rfl⟩

/-- Iterated formal integration operator $I^\ell : K[x_i : i \in I] \to_K K[x_i : i \in I]$
applying `MvPolynomial.integVar i` with multiplicity $\ell_i$ across $\mathrm{supp}(\ell)$. -/
noncomputable def iterInteg {I K : Type*} [Field K] (ℓ : I →₀ ℕ) :
    MvPolynomial I K →ₗ[K] MvPolynomial I K :=
  ((ℓ.prod fun i k ↦ (⟨integVarLin i, integVarLin_mem_integSubmonoid i⟩ :
    integSubmonoid I K) ^ k) : integSubmonoid I K).val

@[simp, grind =]
theorem iterInteg_zero {I K : Type*} [Field K] :
    iterInteg (0 : I →₀ ℕ) = LinearMap.id (R := K) := by
  unfold iterInteg; rw [Finsupp.prod_zero_index]; rfl

theorem iterInteg_single_one {I K : Type*} [Field K] (i : I) (f : MvPolynomial I K) :
    iterInteg (Finsupp.single i 1) f = integVar i f := by
  unfold iterInteg
  have h1 : ((Finsupp.single i 1).prod fun j n ↦
      (⟨integVarLin j, integVarLin_mem_integSubmonoid j⟩ : integSubmonoid I K) ^ n) =
      (⟨integVarLin i, integVarLin_mem_integSubmonoid i⟩ : integSubmonoid I K) ^ 1 :=
    Finsupp.prod_single_index (pow_zero _)
  rw [h1, pow_one]; rfl

theorem iterInteg_add {I K : Type*} [Field K] (α β : I →₀ ℕ) :
    iterInteg (α + β) = (iterInteg (K := K) α) * (iterInteg (K := K) β) := by
  unfold iterInteg
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), Submonoid.coe_mul]

private lemma finsupp_unit_ind {α : Type*} {P : (α →₀ ℕ) → Prop} (h0 : P 0)
    (hstep : ∀ (m : α →₀ ℕ) (a : α), P m → P (m + Finsupp.single a 1)) (m : α →₀ ℕ) : P m := by
  suffices h : ∀ γ m : α →₀ ℕ, P m → P (m + γ) by simpa using h m 0 h0
  intro γ; induction γ using Finsupp.induction_linear with
  | zero => intro _ hm; simpa using hm
  | add _ _ ih₁ ih₂ => intro m hm; rw [← add_assoc]; exact ih₂ _ (ih₁ m hm)
  | single a n =>
    induction n with
    | zero => intro _ hm; simpa using hm
    | succ _ ihn => intro m hm; rw [Finsupp.single_add, ← add_assoc]; exact hstep _ a (ihn m hm)

/-- Iterated formal integration preserves Lorentzianity, increasing the degree by $\deg(\ell)$. -/
theorem IsLorentzian.iterInteg {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d) (ℓ : I →₀ ℕ) :
    (MvPolynomial.iterInteg ℓ f).IsLorentzian (d + ℓ.degree) := by
  induction ℓ using finsupp_unit_ind with
  | h0 => simpa using hf
  | hstep α i ih =>
    rw [add_comm α, iterInteg_add, mul_apply_eq_comp, iterInteg_single_one, map_add,
      Finsupp.degree_single, add_comm 1 α.degree, ← add_assoc]
    exact ih.integVar i

/-- Coordinatewise lower truncation $\mathrm{trunc}_{\ge \ell}(f) = \sum_{m \ge \ell} f_m x^m$,
retaining monomials $x^m$ satisfying $\ell \le m$. -/
noncomputable def lowerTrunc {I R : Type*} [CommSemiring R] (ℓ : I →₀ ℕ)
    (f : MvPolynomial I R) : MvPolynomial I R :=
  have := Classical.decPred fun m : I →₀ ℕ ↦ ℓ ≤ m
  ∑ m ∈ f.support.filter (fun m ↦ ℓ ≤ m), monomial m (f.coeff m)

lemma lowerTrunc_def {I R : Type*} [CommSemiring R] (ℓ : I →₀ ℕ)
    [DecidablePred fun m : I →₀ ℕ ↦ ℓ ≤ m] (f : MvPolynomial I R) :
    lowerTrunc ℓ f = ∑ m ∈ f.support.filter (fun m ↦ ℓ ≤ m), monomial m (f.coeff m) := by
  unfold lowerTrunc
  exact Finset.sum_congr (by congr 1) fun _ _ ↦ rfl

@[simp, grind =]
theorem coeff_lowerTrunc {I R : Type*} [CommSemiring R] (ℓ : I →₀ ℕ) (f : MvPolynomial I R)
    (m : I →₀ ℕ) [Decidable (ℓ ≤ m)] :
    (lowerTrunc ℓ f).coeff m = if ℓ ≤ m then f.coeff m else 0 := by
  classical
  rw [lowerTrunc_def, coeff_sum]; simp_rw [coeff_monomial]
  split_ifs with hle
  · by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m (fun _ _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb)
        (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨hm, hle⟩) hnot),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun (h : m = b) ↦
        False.elim (hm (h.symm ▸ (Finset.mem_filter.mp hb).1)), notMem_support_iff.mp hm]
  · exact Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun (h : m = b) ↦
      False.elim (hle (h.symm ▸ (Finset.mem_filter.mp hb).2))

@[simp]
theorem lowerTrunc_zero_left {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    lowerTrunc (0 : I →₀ ℕ) f = f := by classical ext m; simp [coeff_lowerTrunc]

@[simp]
theorem lowerTrunc_zero {I R : Type*} [CommSemiring R] (ℓ : I →₀ ℕ) :
    lowerTrunc ℓ (0 : MvPolynomial I R) = 0 := by classical ext m; simp [coeff_lowerTrunc]

@[simp]
theorem lowerTrunc_add {I R : Type*} [CommSemiring R] (ℓ : I →₀ ℕ) (f g : MvPolynomial I R) :
    lowerTrunc ℓ (f + g) = lowerTrunc ℓ f + lowerTrunc ℓ g := by
  classical ext m; by_cases h : ℓ ≤ m <;> simp [coeff_lowerTrunc, h]

@[simp]
theorem lowerTrunc_smul {I R : Type*} [CommSemiring R] (ℓ : I →₀ ℕ) (c : R)
    (f : MvPolynomial I R) : lowerTrunc ℓ (c • f) = c • lowerTrunc ℓ f := by
  classical ext m; by_cases h : ℓ ≤ m <;> simp [coeff_lowerTrunc, h]

/-- Support of `MvPolynomial.lowerTrunc` as a filtered `Finset`. -/
theorem support_lowerTrunc {I R : Type*} [CommSemiring R] (ℓ : I →₀ ℕ)
    [DecidablePred fun m : I →₀ ℕ ↦ ℓ ≤ m] (f : MvPolynomial I R) :
    (lowerTrunc ℓ f).support = f.support.filter (fun m ↦ ℓ ≤ m) := by
  ext m; rw [mem_support_iff, Finset.mem_filter, mem_support_iff, coeff_lowerTrunc]
  split_ifs with h <;> simp [h]

/-- Support of `MvPolynomial.lowerTrunc` as a subset of $I \to_0 \mathbb{N}$. -/
theorem coe_support_lowerTrunc {I R : Type*} [CommSemiring R] (ℓ : I →₀ ℕ)
    (f : MvPolynomial I R) :
    ((lowerTrunc ℓ f).support : Set (I →₀ ℕ)) =
      {m : I →₀ ℕ | m ∈ (f.support : Set (I →₀ ℕ)) ∧ ℓ ≤ m} := by
  classical
  ext m; simp [mem_support_iff, coeff_lowerTrunc]
  by_cases h : ℓ ≤ m <;> simp [h]

/-- Coordinatewise lower truncation preserves homogeneity of degree $d$. -/
theorem IsHomogeneous.lowerTrunc {I R : Type*} [CommSemiring R] {d : ℕ} {f : MvPolynomial I R}
    (hf : f.IsHomogeneous d) (ℓ : I →₀ ℕ) : (MvPolynomial.lowerTrunc ℓ f).IsHomogeneous d := by
  classical
  intro m hm; rw [coeff_lowerTrunc] at hm
  split_ifs at hm with h <;> [exact hf hm; exact absurd rfl hm]

/-- Differential-integral identity $\mathrm{trunc}_{\ge \ell}(f) = I^\ell(\partial^\ell f)$ in
characteristic zero. -/
theorem lowerTrunc_eq_iterInteg_iterPDeriv {I K : Type*} [Field K] [CharZero K] (ℓ : I →₀ ℕ)
    (f : MvPolynomial I K) : lowerTrunc ℓ f = iterInteg ℓ (iterPDeriv ℓ f) := by
  classical
  induction ℓ using finsupp_unit_ind generalizing f with
  | h0 => simp
  | hstep α i ih =>
    have hpd : iterPDeriv (α + Finsupp.single i 1) f = iterPDeriv α (pderiv i f) := by
      rw [iterPDeriv_add, mul_apply_eq_comp, iterPDeriv_single, pow_one]; rfl
    have hit : iterInteg (α + Finsupp.single i 1) (iterPDeriv (α + Finsupp.single i 1) f) =
        integVar i (iterInteg α (iterPDeriv α (pderiv i f))) := by
      rw [hpd, add_comm α, iterInteg_add, mul_apply_eq_comp, iterInteg_single_one]
    rw [hit, ← ih (pderiv i f)]
    ext m; rw [coeff_lowerTrunc, coeff_integVar]
    split_ifs with h1 hmi
    · exfalso; have h := h1 i; simp [hmi] at h
    · rw [coeff_lowerTrunc]
      have hle : α ≤ m - Finsupp.single i 1 := fun k ↦ by
        have hk := h1 k
        simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply] at hk ⊢
        split_ifs at hk ⊢ <;> omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, coeff_pderiv,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hmi)),
        show (m - Finsupp.single i (1 : ℕ)) i = m i - 1 by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]]
      have hcast : ((m i - 1 : ℕ) : K) + 1 = (m i : K) := by
        rw [← Nat.cast_one (R := K), ← Nat.cast_add, Nat.sub_add_cancel (Nat.pos_of_ne_zero hmi)]
      rw [hcast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hmi)]
    · rfl
    · rw [coeff_lowerTrunc]
      have hnle : ¬ (α ≤ m - Finsupp.single i 1) := fun hle ↦ h1 fun k ↦ by
        have hk := hle k
        simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply] at hk ⊢
        split_ifs at hk ⊢ <;> subst_vars <;> omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle, zero_div]

/-- Coordinatewise lower truncation $\mathrm{trunc}_{\ge \ell}(f)$ of a degree-$d$ Lorentzian
polynomial is Lorentzian of degree $d$. -/
theorem IsLorentzian.lowerTrunc {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d) (ℓ : I →₀ ℕ) :
    (MvPolynomial.lowerTrunc ℓ f).IsLorentzian d := by
  classical
  by_cases hle : ℓ.degree ≤ d
  · rw [lowerTrunc_eq_iterInteg_iterPDeriv]
    have hpd := hf.iterPDeriv ℓ
    have hdeg_eq : (ℓ.sum fun _ k ↦ k) = ℓ.degree := rfl
    rw [hdeg_eq] at hpd
    simpa [Nat.sub_add_cancel hle] using hpd.iterInteg ℓ
  · have hzero : MvPolynomial.lowerTrunc ℓ f = 0 := by
      ext m; rw [coeff_lowerTrunc]
      split_ifs with hm
      · by_cases hms : m ∈ f.support
        · have hm_deg : m.degree = d := by
            rw [Finsupp.degree_apply]
            exact (hf.isHomogeneous.degree_eq_sum_deg_support hms).symm
          have hℓ_le : ℓ.degree ≤ m.degree := by
            rw [Finsupp.degree_apply, Finsupp.degree_apply]
            exact (Finset.sum_le_sum fun v _ ↦ hm v).trans (Finset.sum_le_sum_of_subset fun v hv ↦
              by rw [Finsupp.mem_support_iff] at hv ⊢; have := hm v; omega)
          omega
        · simpa using notMem_support_iff.mp hms
      · simp
    rw [hzero]; exact isLorentzian_zero d

end IntegAndLowerTrunc

end MvPolynomial

/-! ### 3. Quadratic Monotonicity, Spectral Signature Bridge, and Off-Diagonal Block Rank Bound -/

namespace Matrix

section MonotonicityAndBlockRank

/-- Pointwise domination of matrix quadratic forms implies monotonicity of positive inertia. -/
theorem sigPos_toQuadraticForm'_le_of_le {K I : Type*} [Field K] [LinearOrder K] [Fintype I]
    [DecidableEq I] {H₁ H₂ : Matrix I I K}
    (hle : ∀ x : I → K, H₁.toQuadraticForm' x ≤ H₂.toQuadraticForm' x) :
    _root_.sigPos H₁.toQuadraticForm' ≤ _root_.sigPos H₂.toQuadraticForm' := by
  obtain ⟨V, hdim, hpos⟩ :=
    QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef H₁.toQuadraticForm'
  rw [← hdim]
  exact le_sigPos_of_posDef H₂.toQuadraticForm' fun ⟨x, hx⟩ hx0 ↦
    lt_of_lt_of_le (hpos ⟨x, hx⟩ hx0) (hle x)

/-- Pointwise domination of quadratic forms transfers `Matrix.HasLorentzianSignature` downward. -/
theorem HasLorentzianSignature.of_quadraticForm_le {K I : Type*} [Field K] [LinearOrder K]
    [Fintype I] [DecidableEq I] {H₁ H₂ : Matrix I I K} (h₂ : H₂.HasLorentzianSignature)
    (hle : ∀ x : I → K, H₁.toQuadraticForm' x ≤ H₂.toQuadraticForm' x) :
    H₁.HasLorentzianSignature :=
  hasLorentzianSignature_iff.mpr <|
    (sigPos_toQuadraticForm'_le_of_le hle).trans (hasLorentzianSignature_iff.mp h₂)

private lemma fromBlocks_zero_bot_toQuadraticForm' {K m n : Type*} [CommRing K] [Fintype m]
    [Fintype n] [DecidableEq (m ⊕ n)] (A : Matrix m m K) (C : Matrix m n K)
    (x : m → K) (y : n → K) :
    (Matrix.fromBlocks A C Cᵀ 0).toQuadraticForm' (Sum.elim x y) =
      x ⬝ᵥ (A *ᵥ x) + 2 * (y ⬝ᵥ (Cᵀ *ᵥ x)) := by
  rw [Matrix.toQuadraticForm'_apply, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero]
  have hd : Sum.elim x y ⬝ᵥ Sum.elim (A *ᵥ x + C *ᵥ y) (Cᵀ *ᵥ x) =
      x ⬝ᵥ (A *ᵥ x + C *ᵥ y) + y ⬝ᵥ (Cᵀ *ᵥ x) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hxy : x ⬝ᵥ (C *ᵥ y) = y ⬝ᵥ (Cᵀ *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [hd, dotProduct_add, hxy]; ring

/-- **Zhang's Off-Diagonal Rank Bound for Lorentzian Block Matrices**: if a block matrix
$\begin{pmatrix} A & C \\ C^{\mathsf{T}} & 0 \end{pmatrix}$ over a linearly ordered field $K$ has
Lorentzian signature, then $\mathrm{rank}(C) \le 1$. -/
theorem HasLorentzianSignature.rank_offDiag_le_one {K m n : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype n] {A : Matrix m m K} {C : Matrix m n K}
    (hM : (Matrix.fromBlocks A C Cᵀ 0).HasLorentzianSignature) :
    C.rank ≤ 1 := by
  classical
  rw [← C.rank_transpose, ← Matrix.finrank_range_mulVecLin]
  by_contra hgt
  have hW_dim : 2 ≤ Module.finrank K (LinearMap.range Cᵀ.mulVecLin) := by omega
  rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker] at hM
  obtain ⟨φ, hφ⟩ := hM
  let inlLin : (m → K) →ₗ[K] (m ⊕ n → K) :=
    { toFun := fun x ↦ Sum.elim x 0
      map_add' := fun x₁ x₂ ↦ funext fun s ↦ by cases s <;> simp
      map_smul' := fun c x ↦ funext fun s ↦ by cases s <;> simp }
  let inrLin : (n → K) →ₗ[K] (m ⊕ n → K) :=
    { toFun := fun y ↦ Sum.elim 0 y
      map_add' := fun y₁ y₂ ↦ funext fun s ↦ by cases s <;> simp
      map_smul' := fun c y ↦ funext fun s ↦ by cases s <;> simp }
  let φ₁ : (m → K) →ₗ[K] K := φ.comp inlLin
  let φ₂ : (n → K) →ₗ[K] K := φ.comp inrLin
  have hφ_elim : ∀ (x : m → K) (y : n → K), φ (Sum.elim x y) = φ₁ x + φ₂ y := fun x y ↦ by
    have hsum : Sum.elim x y = inlLin x + inrLin y :=
      funext fun s ↦ by cases s <;> simp [inlLin, inrLin]
    rw [hsum, map_add]; rfl
  have dot_pos : ∀ {w : n → K}, w ≠ 0 → 0 < w ⬝ᵥ w := fun {w} hw ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    exact lt_of_lt_of_le (mul_self_pos.mpr hj)
      (Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (w k)) (Finset.mem_univ j))
  by_cases hφ₂ : ∃ u : n → K, φ₂ u ≠ 0
  · obtain ⟨u, hu⟩ := hφ₂
    let ψ := φ₂.domRestrict (LinearMap.range Cᵀ.mulVecLin)
    have hψ_dim := LinearMap.finrank_range_add_finrank_ker ψ
    have hψ_range : Module.finrank K (LinearMap.range ψ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range ψ)
    have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker ψ) := by omega
    have hker_ne : LinearMap.ker ψ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let y₀ : n → K := v.val
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
    have hφ₂_y₀ : φ₂ y₀ = 0 := hv_mem
    obtain ⟨x, hx⟩ := v.property
    have hCx : Cᵀ *ᵥ x = y₀ := hx
    have hy₀_pos : 0 < y₀ ⬝ᵥ y₀ := dot_pos hy₀_ne
    let y₁ : n → K := (-(φ₁ x / φ₂ u)) • u
    let c₀ : K := x ⬝ᵥ (A *ᵥ x) + 2 * (y₁ ⬝ᵥ y₀)
    let t : K := (1 - c₀) / (2 * (y₀ ⬝ᵥ y₀))
    have hker_t : Sum.elim x (y₁ + t • y₀) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, hφ_elim, map_add, map_smul φ₂ t y₀, hφ₂_y₀, smul_zero, add_zero]
      dsimp [y₁]
      rw [map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hu, add_neg_cancel]
    have hle := hφ _ hker_t
    have h2ne : 2 * (y₀ ⬝ᵥ y₀) ≠ 0 := mul_ne_zero two_ne_zero hy₀_pos.ne'
    have hval : x ⬝ᵥ (A *ᵥ x) + 2 * (y₁ ⬝ᵥ y₀ + t * (y₀ ⬝ᵥ y₀)) = 1 := by
      calc x ⬝ᵥ (A *ᵥ x) + 2 * (y₁ ⬝ᵥ y₀ + t * (y₀ ⬝ᵥ y₀))
          = c₀ + t * (2 * (y₀ ⬝ᵥ y₀)) := by dsimp [c₀]; ring
        _ = c₀ + (1 - c₀) := by dsimp [t]; rw [div_mul_cancel₀ _ h2ne]
        _ = 1 := by ring
    rw [fromBlocks_zero_bot_toQuadraticForm', hCx, add_dotProduct, smul_dotProduct t y₀ y₀,
      smul_eq_mul, hval] at hle
    exact not_lt_of_ge hle zero_lt_one
  · push Not at hφ₂
    have hnot_sub : ¬ ((LinearMap.ker φ₁ : Set (m → K)) ⊆ LinearMap.ker Cᵀ.mulVecLin) :=
      fun hsub ↦ by
        have hle_ker : Module.finrank K (LinearMap.ker φ₁) ≤
            Module.finrank K (LinearMap.ker Cᵀ.mulVecLin) := Submodule.finrank_mono hsub
        have hd1 := LinearMap.finrank_range_add_finrank_ker φ₁
        have hr1 : Module.finrank K (LinearMap.range φ₁) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range φ₁)
        have hd2 := LinearMap.finrank_range_add_finrank_ker Cᵀ.mulVecLin
        omega
    obtain ⟨x, hx_ker, hx_not⟩ := Set.not_subset.mp hnot_sub
    let w : n → K := Cᵀ *ᵥ x
    have hw_pos : 0 < w ⬝ᵥ w := dot_pos hx_not
    let c₀ : K := x ⬝ᵥ (A *ᵥ x)
    let t : K := (1 - c₀) / (2 * (w ⬝ᵥ w))
    have hker_t : Sum.elim x (t • w) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, hφ_elim, show φ₁ x = 0 from hx_ker, hφ₂ (t • w), add_zero]
    have hle := hφ _ hker_t
    have h2ne : 2 * (w ⬝ᵥ w) ≠ 0 := mul_ne_zero two_ne_zero hw_pos.ne'
    have hval : x ⬝ᵥ (A *ᵥ x) + 2 * (t * (w ⬝ᵥ w)) = 1 := by
      calc x ⬝ᵥ (A *ᵥ x) + 2 * (t * (w ⬝ᵥ w))
          = c₀ + t * (2 * (w ⬝ᵥ w)) := by dsimp [c₀]; ring
        _ = c₀ + (1 - c₀) := by dsimp [t]; rw [div_mul_cancel₀ _ h2ne]
        _ = 1 := by ring
    rw [fromBlocks_zero_bot_toQuadraticForm', show Cᵀ *ᵥ x = w from rfl, smul_dotProduct t w w,
      smul_eq_mul, hval] at hle
    exact not_lt_of_ge hle zero_lt_one

/-- Sharpness witness for `Matrix.HasLorentzianSignature.rank_offDiag_le_one`: the $4 \times 4$
hyperbolic sum $\begin{pmatrix} 0 & I_2 \\ I_2 & 0 \end{pmatrix}$ over $\mathbb{Q}$ has off-diagonal
rank $2$ and therefore fails `Matrix.HasLorentzianSignature`. -/
theorem not_hasLorentzianSignature_fromBlocks_one_fin2 :
    ¬ (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ)
        (1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0).HasLorentzianSignature := fun h ↦ by
  have hr := h.rank_offDiag_le_one
  rw [Matrix.rank_one, Fintype.card_fin] at hr; omega

end MonotonicityAndBlockRank

section RealSpectralBridge

private lemma spectralEquiv {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) :
    QuadraticMap.Equivalent H.toQuadraticForm'
      (weightedSumSquares ℝ hH.eigenvalues : _root_.QuadraticForm ℝ (I → ℝ)) := by
  let U : Matrix I I ℝ := hH.eigenvectorUnitary
  have hU_mem := hH.eigenvectorUnitary.property
  have hU_right : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU_left : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hH_spec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  let e : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
    LinearEquiv.ofLinearMap Uᵀ.mulVecLin U.mulVecLin
      (LinearMap.ext fun y ↦ by
        rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec]; rfl)
      (LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]; rfl)
  refine ⟨{ toLinearEquiv := e, map_app' := fun x ↦ ?_ }⟩
  rw [weightedSumSquares_apply, Matrix.toQuadraticForm'_apply]
  have hspec_x : x ⬝ᵥ (H *ᵥ x) =
      (Uᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ *ᵥ x)) := by
    conv_lhs => rw [hH_spec]
    rw [mul_assoc U, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hspec_x]
  change ∑ i : I, hH.eigenvalues i • ((Uᵀ *ᵥ x) i * (Uᵀ *ᵥ x) i) = _
  simp only [dotProduct, Matrix.mulVec_diagonal, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For a real symmetric (`IsHermitian`) matrix $H \in M_I(\mathbb{R})$, the positive inertia index
of its quadratic form equals the number of strictly positive eigenvalues counted with multiplicity.
-/
theorem IsHermitian.sigPos_toQuadraticForm'_eq_card_pos_eigenvalues {I : Type*} [Fintype I]
    [DecidableEq I] {H : Matrix I I ℝ} (hH : H.IsHermitian) :
    _root_.sigPos H.toQuadraticForm' = Fintype.card {i : I // 0 < hH.eigenvalues i} := by
  rw [QuadraticMap.Equivalent.sigPos_eq (spectralEquiv hH),
    _root_.QuadraticForm.sigPos_weightedSumSquares, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]
  congr 1

/-- For a real symmetric (`IsHermitian`) matrix $H \in M_I(\mathbb{R})$, the negative inertia index
of its quadratic form equals the number of strictly negative eigenvalues counted with multiplicity.
-/
theorem IsHermitian.sigNeg_toQuadraticForm'_eq_card_neg_eigenvalues {I : Type*} [Fintype I]
    [DecidableEq I] {H : Matrix I I ℝ} (hH : H.IsHermitian) :
    _root_.sigNeg H.toQuadraticForm' = Fintype.card {i : I // hH.eigenvalues i < 0} := by
  rw [QuadraticMap.Equivalent.sigNeg_eq (spectralEquiv hH),
    _root_.QuadraticForm.sigNeg_weightedSumSquares, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]
  congr 1

/-- **Real Symmetric Eigenvalue Criterion for Lorentzian Signature**: a real symmetric matrix
$H \in M_I(\mathbb{R})$ has Lorentzian signature if and only if it has at most one strictly positive
eigenvalue counted with multiplicity. -/
theorem IsHermitian.card_pos_eigenvalues_iff_hasLorentzianSignature {I : Type*} [Fintype I]
    [DecidableEq I] {H : Matrix I I ℝ} (hH : H.IsHermitian) :
    Fintype.card {i : I // 0 < hH.eigenvalues i} ≤ 1 ↔ H.HasLorentzianSignature := by
  rw [Matrix.hasLorentzianSignature_iff, hH.sigPos_toQuadraticForm'_eq_card_pos_eigenvalues]

/-- **Weyl Positive-Eigenvalue Count Monotonicity**: if two real symmetric matrices satisfy
$x^{\mathsf{T}} H_1 x \le x^{\mathsf{T}} H_2 x$ for all $x \in \mathbb{R}^I$, then $H_1$ has no more
strictly positive eigenvalues than $H_2$. -/
theorem IsHermitian.card_pos_eigenvalues_le_of_quadraticForm_le {I : Type*} [Fintype I]
    [DecidableEq I] {H₁ H₂ : Matrix I I ℝ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hle : ∀ x : I → ℝ, H₁.toQuadraticForm' x ≤ H₂.toQuadraticForm' x) :
    Fintype.card {i : I // 0 < hH₁.eigenvalues i} ≤
      Fintype.card {i : I // 0 < hH₂.eigenvalues i} := by
  rw [← hH₁.sigPos_toQuadraticForm'_eq_card_pos_eigenvalues,
    ← hH₂.sigPos_toQuadraticForm'_eq_card_pos_eigenvalues]
  exact sigPos_toQuadraticForm'_le_of_le hle

/-- Off-diagonal rank bound in eigenvalue form for real symmetric $2 \times 2$ block matrices with
zero $(2, 2)$-block. -/
theorem IsHermitian.rank_offDiag_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq (m ⊕ n)] {A : Matrix m m ℝ} {C : Matrix m n ℝ}
    (hH : (Matrix.fromBlocks A C Cᵀ 0).IsHermitian)
    (heig : Fintype.card {k : m ⊕ n // 0 < hH.eigenvalues k} ≤ 1) :
    C.rank ≤ 1 :=
  (hH.card_pos_eigenvalues_iff_hasLorentzianSignature.mp heig).rank_offDiag_le_one

end RealSpectralBridge

end Matrix
