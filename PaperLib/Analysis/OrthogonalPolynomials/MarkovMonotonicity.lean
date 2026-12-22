module

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

import TauCeti.Analysis.Polynomial.RealRoots.Ordered

/-!
# Discrete Orthogonal Polynomials, Root Interlacing, and Markov's Monotonicity Theorem

This module develops the general theory of real orthogonal polynomials under standard Lean axioms
with respect to discrete positive-weight linear functionals `p ↦ ∑' k : ι, w k * p.eval (x k)` on
an arbitrary infinite index type `ι`:

1. **Discrete positive-weight linear functionals and Hankel positivity**: moment summability
   (`Polynomial.HasDiscreteMoments`), the linear functional `Polynomial.discretePolyFunctional`,
   strict positive-definiteness (`Polynomial.discretePolyFunctional_sq_pos`), and strict positivity
   of leading principal Hankel determinants (`Polynomial.hankelMatrix_det_pos`).
2. **Real simple roots and support localization**: complete real splitting with simple roots
   (`Polynomial.splits_and_nodup_of_discrete_orthogonal`), strict localization in bounded and
   half-infinite support hulls (`Polynomial.roots_mem_Ioo_of_discrete_orthogonal`,
   `Polynomial.roots_mem_Ioi_of_discrete_orthogonal`,
   `Polynomial.exists_node_lt_and_gt_of_mem_roots_discrete_orthogonal`).
3. **Standard orthogonal polynomial root interlacing**: strict interlacing of consecutive degrees
   `P_{n+1}` and `P_n` (`Polynomial.discrete_orthogonal_roots_interlace`) derived from the
   three-term recurrence (`Polynomial.exists_threeTermRecurrence_of_orthogonal`).
4. **Markov's Monotonicity Theorem**: strict monotonicity
   (`Polynomial.discrete_markov_root_strictMono`) and strict antitonicity
   (`Polynomial.discrete_markov_root_strictAnti`) of every ordered zero under strictly monotone
   weight ratios `w₂ k / w₁ k`, proved via the affine moment homotopy
   `I_t = (1 - t) • I₁ + t • I₂`, Hankel matrix inversion, Gaussian quadrature, and ordered
   continuity of real roots.
5. **Non-vacuity witnesses**: explicit geometric-weight examples on `ℕ` verifying joint hypotheses,
   strict root shift, and failure of monotonicity when the ratio hypothesis is reversed.

## Main declarations

* `Polynomial.HasDiscreteMoments`, `Polynomial.HasDiscreteMoments.summable_eval`,
  `Polynomial.discretePolyFunctional`, `Polynomial.discretePolyFunctional_apply`,
  `Polynomial.discretePolyFunctional_sq_pos`, `Polynomial.hankelMatrix_det_pos`.
* `Polynomial.splits_and_nodup_of_discrete_orthogonal`,
  `Polynomial.roots_mem_Ioo_of_discrete_orthogonal`,
  `Polynomial.roots_mem_Ioi_of_discrete_orthogonal`,
  `Polynomial.exists_node_lt_and_gt_of_mem_roots_discrete_orthogonal`.
* `Polynomial.discrete_orthogonal_roots_interlace`.
* `Polynomial.discrete_markov_root_strictMono`, `Polynomial.discrete_markov_root_strictAnti`.
* `Polynomial.hasDiscreteMoments_geom_witness`,
  `Polynomial.discrete_markov_geom_witness_strictAnti`,
  `Polynomial.not_discrete_markov_geom_witness_lt`.

## References

* Andrei Martinez-Finkelshtein, Rafael Morales, Daniel Perales, *Zeros of orthogonal little
  q-Jacobi polynomials: interlacing and monotonicity*, arXiv:2506.05492 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

open Finset Filter Topology
open scoped Matrix

namespace Polynomial

/-! ### Section 1: Discrete Positive-Weight Linear Functionals and Hankel Positivity -/

section DiscreteFunctional

variable {ι : Type*}

/-- Moment summability for a strictly positive discrete weight `w : ι → ℝ` at nodes `x : ι → ℝ`:
every weight `w k` is strictly positive and every absolute moment `∑' k, w k * |x k| ^ m`
converges. -/
def HasDiscreteMoments (x w : ι → ℝ) : Prop :=
  (∀ k, 0 < w k) ∧ ∀ m : ℕ, Summable (fun k ↦ w k * |x k| ^ m)

theorem hasDiscreteMoments_def (x w : ι → ℝ) :
    HasDiscreteMoments x w =
      ((∀ k, 0 < w k) ∧ ∀ m : ℕ, Summable (fun k ↦ w k * |x k| ^ m)) := rfl

@[simp, grind =] theorem hasDiscreteMoments_iff {x w : ι → ℝ} :
    HasDiscreteMoments x w ↔
      (∀ k, 0 < w k) ∧ ∀ m : ℕ, Summable (fun k ↦ w k * |x k| ^ m) := Iff.rfl

/-- Every real polynomial `p` is summable against a discrete weight satisfying
`HasDiscreteMoments`. -/
theorem HasDiscreteMoments.summable_eval {x w : ι → ℝ} (h : HasDiscreteMoments x w) (p : ℝ[X]) :
    Summable (fun k ↦ w k * p.eval (x k)) := by
  have hterm : ∀ m : ℕ, Summable (fun k ↦ w k * (p.coeff m * (x k) ^ m)) := fun m ↦ by
    refine Summable.of_norm_bounded (g := fun k ↦ |p.coeff m| * (w k * |x k| ^ m))
      ((h.2 m).mul_left |p.coeff m|) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (h.1 k)]
    linarith [mul_nonneg (abs_nonneg (p.coeff m))
      (mul_nonneg (h.1 k).le (pow_nonneg (abs_nonneg (x k)) m))]
  exact (summable_sum fun m (_ : m ∈ range (p.natDegree + 1)) ↦ hterm m).congr
    fun k ↦ by rw [← mul_sum, ← eval_eq_sum_range]

/-- The discrete positive-weight linear functional `p ↦ ∑' k : ι, w k * p.eval (x k)` on `ℝ[X]`. -/
def discretePolyFunctional (x w : ι → ℝ) (h : HasDiscreteMoments x w) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∑' k : ι, w k * p.eval (x k)
  map_add' p q := by
    simp_rw [eval_add, mul_add]
    exact (h.summable_eval p).tsum_add (h.summable_eval q)
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    rw [show (fun k ↦ w k * (c * p.eval (x k))) = fun k ↦ c * (w k * p.eval (x k)) by ext; ring,
      tsum_mul_left]

theorem discretePolyFunctional_def (x w : ι → ℝ) (h : HasDiscreteMoments x w) (p : ℝ[X]) :
    discretePolyFunctional x w h p = ∑' k : ι, w k * p.eval (x k) := rfl

@[simp, grind =] theorem discretePolyFunctional_apply (x w : ι → ℝ) (h : HasDiscreteMoments x w)
    (p : ℝ[X]) : discretePolyFunctional x w h p = ∑' k : ι, w k * p.eval (x k) := rfl

private lemma exists_eval_ne_zero_of_infinite [Infinite ι] {x : ι → ℝ} (hx : Function.Injective x)
    {p : ℝ[X]} (hp : p ≠ 0) : ∃ k : ι, p.eval (x k) ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ := ((p.roots.toFinset.finite_toSet).preimage hx.injOn).exists_notMem
  exact ⟨k, fun h0 ↦ hk <| by
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact h0⟩

/-- **Strict positive-definiteness** of `discretePolyFunctional` on an infinite injective node set:
`discretePolyFunctional x w h (p ^ 2) > 0` for every nonzero real polynomial `p`. -/
theorem discretePolyFunctional_sq_pos [Infinite ι] {x w : ι → ℝ} (hx : Function.Injective x)
    (h : HasDiscreteMoments x w) (p : ℝ[X]) (hp : p ≠ 0) :
    0 < discretePolyFunctional x w h (p ^ 2) := by
  rw [discretePolyFunctional_apply]
  obtain ⟨k₀, hk₀⟩ := exists_eval_ne_zero_of_infinite hx hp
  exact (h.summable_eval (p ^ 2)).tsum_pos
    (fun k ↦ by rw [eval_pow]; exact mul_nonneg (h.1 k).le (sq_nonneg _)) k₀
    (by rw [eval_pow]; exact mul_pos (h.1 k₀) (sq_pos_of_ne_zero hk₀))

/-- Every leading principal Hankel matrix of a strictly positive-definite real linear functional on
`ℝ[X]` has strictly positive determinant. -/
theorem hankelMatrix_det_pos {I : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < I (p ^ 2)) (n : ℕ) :
    0 < (hankelMatrix I n).det := by
  have hpd : (hankelMatrix I n).PosDef := by
    refine ⟨by simpa [Matrix.isHermitian_iff_isSymm] using isSymm_hankelMatrix I n, fun v hv ↦ ?_⟩
    let p : ℝ[X] := ∑ i : Fin n, C (v i) * X ^ (i : ℕ)
    have hp : p ≠ 0 := fun hp0 ↦ hv <| by
      ext i
      have hc := congrArg (fun q : ℝ[X] ↦ q.coeff (i : ℕ)) hp0
      rw [finsetSum_coeff, coeff_zero] at hc
      have hc' : ∑ j : Fin n, (C (v j) * X ^ (j : ℕ)).coeff (i : ℕ) = v i := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
            rw [coeff_C_mul_X_pow, ite_eq_right (Fin.val_ne_of_ne hji.symm)])
          (fun hi ↦ absurd (Finset.mem_univ i) hi), coeff_C_mul_X_pow, ite_eq_left rfl]
      simpa using hc'.symm.trans hc
    have hquad : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * hankelMatrix I n i j * vj) =
        I (p ^ 2) := by
      rw [sq, show p * p = ∑ i : Fin n, ∑ j : Fin n, (v i * v j) • (X ^ ((i : ℕ) + (j : ℕ))) by
            simp only [p, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_eq_C_mul, C_mul, pow_add]; ring, map_sum]
      simp_rw [map_sum, map_smul, smul_eq_mul, star_trivial, hankelMatrix_apply]
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (by simp)]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hquad ▸ hpos p hp
  exact hpd.det_pos

end DiscreteFunctional

/-! ### Section 2: Real Simple Roots and Support Localization -/

section RealSimpleRoots

variable {ι : Type*}

private lemma eval_sign_of_factor_odd_roots {P : ℝ[X]} (hP : P ≠ 0) :
    let S : Finset ℝ := P.roots.toFinset.filter (fun r ↦ Odd (P.rootMultiplicity r))
    let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
    (∀ x : ℝ, 0 ≤ P.eval x * Q.eval x) ∨ (∀ x : ℝ, P.eval x * Q.eval x ≤ 0) := by
  classical
  intro S Q
  have hQne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ X_sub_C_ne_zero r
  have hQ_mult : ∀ r : ℝ, Q.rootMultiplicity r = if r ∈ S then 1 else 0 := fun r ↦ by
    by_cases hr : r ∈ S
    · have hprod : Q = (X - C r) * ∏ s ∈ S.erase r, (X - C s) :=
        (Finset.mul_prod_erase S (fun s ↦ X - C s) hr).symm
      have hrest : (∏ s ∈ S.erase r, (X - C s)).eval r ≠ 0 := by
        rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun s hs ↦ by
          rw [eval_sub, eval_X, eval_C]; exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
      rw [ite_eq_left hr, hprod, rootMultiplicity_mul
          (mul_ne_zero (X_sub_C_ne_zero r) (fun h0 ↦ hrest (by simp [h0]))),
        rootMultiplicity_X_sub_C_self,
        rootMultiplicity_eq_zero_iff.mpr (fun hroot ↦ absurd hroot hrest), add_zero]
    · rw [ite_eq_right hr, rootMultiplicity_eq_zero_iff]
      intro hroot
      have hne : Q.eval r ≠ 0 := by
        rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun s hs ↦ by
          rw [eval_sub, eval_X, eval_C]; exact sub_ne_zero.mpr fun hEq ↦ hr (hEq ▸ hs)
      exact absurd hroot hne
  have heven : ∀ r : ℝ, Even ((P * Q).rootMultiplicity r) := fun r ↦ by
    rw [rootMultiplicity_mul (mul_ne_zero hP hQne), hQ_mult r]
    split_ifs with hr
    · exact (Finset.mem_filter.mp hr).2.add_one
    · by_cases hmem : r ∈ P.roots.toFinset
      · simpa using Nat.not_odd_iff_even.mp (fun ho ↦ hr (Finset.mem_filter.mpr ⟨hmem, ho⟩))
      · have h0 : P.rootMultiplicity r = 0 := rootMultiplicity_eq_zero_iff.mpr fun hroot ↦
          absurd (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hroot)) hmem
        simp [h0]
  let F : ℝ[X] := P * Q
  have hFne : F ≠ 0 := mul_ne_zero hP hQne
  let R : ℝ[X] := ∏ r ∈ F.roots.toFinset, (X - C r) ^ (F.rootMultiplicity r)
  obtain ⟨G, hFG⟩ : R ∣ F := Finset.prod_dvd_of_coprime
    (fun r _ s _ hrs ↦ (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hrs).isUnit).pow)
    fun r _ ↦ pow_rootMultiplicity_dvd F r
  have hGne : G ≠ 0 := right_ne_zero_of_mul (hFG ▸ hFne)
  have hG_noroots : ∀ x : ℝ, G.eval x ≠ 0 := fun x hx ↦ by
    have hxF : x ∈ F.roots.toFinset := Multiset.mem_toFinset.mpr
      ((mem_roots hFne).mpr (by rw [IsRoot.def, hFG, eval_mul, hx, mul_zero]))
    have hRm : F.rootMultiplicity x ≤ R.rootMultiplicity x :=
      (le_rootMultiplicity_iff (left_ne_zero_of_mul (hFG ▸ hFne))).mpr
        (Finset.dvd_prod_of_mem (fun r ↦ (X - C r) ^ F.rootMultiplicity r) hxF)
    have hGm : 1 ≤ G.rootMultiplicity x :=
      Nat.one_le_iff_ne_zero.mpr ((rootMultiplicity_pos hGne).mpr hx).ne'
    have hadd : F.rootMultiplicity x = R.rootMultiplicity x + G.rootMultiplicity x := by
      rw [hFG, rootMultiplicity_mul (hFG ▸ hFne)]
    omega
  have hR_nonneg : ∀ x : ℝ, 0 ≤ R.eval x := fun x ↦ by
    rw [eval_prod]
    refine Finset.prod_nonneg fun r _ ↦ ?_
    rcases heven r with ⟨k, hk⟩
    rw [eval_pow, hk, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hG_sign : (∀ x : ℝ, 0 < G.eval x) ∨ (∀ x : ℝ, G.eval x < 0) := by
    rcases lt_or_gt_of_ne (hG_noroots 0) with hneg | hpos
    · right; intro x; by_contra hge; push Not at hge
      have hgt : 0 < G.eval x := lt_of_le_of_ne hge (hG_noroots x).symm
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0x G.continuous.continuousOn ⟨hneg.le, hgt.le⟩
        exact hG_noroots c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hx0 G.continuous.continuousOn ⟨hneg.le, hgt.le⟩
        exact hG_noroots c hc
    · left; intro x; by_contra hle; push Not at hle
      have hlt : G.eval x < 0 := lt_of_le_of_ne hle (hG_noroots x)
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0x G.continuous.continuousOn ⟨hlt.le, hpos.le⟩
        exact hG_noroots c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hx0 G.continuous.continuousOn ⟨hlt.le, hpos.le⟩
        exact hG_noroots c hc
  rcases hG_sign with hGpos | hGneg
  · left; intro x
    rw [← eval_mul, show P * Q = F from rfl, hFG, eval_mul]
    exact mul_nonneg (hR_nonneg x) (hGpos x).le
  · right; intro x
    rw [← eval_mul, show P * Q = F from rfl, hFG, eval_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hR_nonneg x) (hGneg x).le

private lemma discrete_pos_of_nonneg_eval [Infinite ι] {x w : ι → ℝ} (hx : Function.Injective x)
    (h : HasDiscreteMoments x w) {f : ℝ[X]} (hf : f ≠ 0) (hnonneg : ∀ t : ℝ, 0 ≤ f.eval t) :
    0 < discretePolyFunctional x w h f := by
  rw [discretePolyFunctional_apply]
  obtain ⟨k₀, hk₀⟩ := exists_eval_ne_zero_of_infinite hx hf
  exact (h.summable_eval f).tsum_pos (fun k ↦ mul_nonneg (h.1 k).le (hnonneg (x k))) k₀
    (mul_pos (h.1 k₀) (lt_of_le_of_ne (hnonneg (x k₀)) hk₀.symm))

/-- **Real splitting and simple roots** for an orthogonal polynomial with respect to a discrete
positive-weight linear functional on an infinite injective node set: if `P.natDegree = n` and
`P` is orthogonal to every polynomial of degree `< n`, then `P` splits completely over `ℝ` and
all of its roots are simple (`P.roots.Nodup`). -/
theorem splits_and_nodup_of_discrete_orthogonal [Infinite ι] {x w : ι → ℝ}
    (hx : Function.Injective x) (h : HasDiscreteMoments x w) {n : ℕ} {P : ℝ[X]}
    (hdeg : P.natDegree = n)
    (horth : ∀ Q : ℝ[X], Q.degree < n → discretePolyFunctional x w h (P * Q) = 0) :
    P.Splits ∧ P.roots.Nodup := by
  classical
  by_cases hP0 : P = 0
  · subst hP0; exact ⟨Splits.zero, by simp⟩
  let S : Finset ℝ := P.roots.toFinset.filter (fun r ↦ Odd (P.rootMultiplicity r))
  let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hQne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ X_sub_C_ne_zero r
  have hQdeg : Q.natDegree = S.card := by
    rw [natDegree_prod _ _ (fun r _ ↦ X_sub_C_ne_zero r)]; simp
  have hS_le : S.card ≤ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Multiset.toFinset_card_le _).trans (hdeg ▸ card_roots' P))
  have hS_eq : S.card = n := by
    by_contra hne
    have hlt : Q.degree < n := by
      rw [degree_eq_natDegree hQne, hQdeg]; exact_mod_cast lt_of_le_of_ne hS_le hne
    have hzero : discretePolyFunctional x w h (P * Q) = 0 := horth Q hlt
    rcases eval_sign_of_factor_odd_roots hP0 with hpos | hneg
    · exact hzero.not_gt (discrete_pos_of_nonneg_eval hx h (mul_ne_zero hP0 hQne)
        fun t ↦ by rw [eval_mul]; exact hpos t)
    · have hpos := discrete_pos_of_nonneg_eval hx h (neg_ne_zero.mpr (mul_ne_zero hP0 hQne))
        fun t ↦ by rw [eval_neg, eval_mul]; linarith [hneg t]
      rw [map_neg, hzero, neg_zero] at hpos; exact lt_irrefl 0 hpos
  have hcard_fin : P.roots.toFinset.card = n :=
    le_antisymm ((Multiset.toFinset_card_le _).trans (hdeg ▸ card_roots' P))
      (hS_eq ▸ Finset.card_le_card (Finset.filter_subset _ _))
  have hcard_roots : P.roots.card = n :=
    le_antisymm (hdeg ▸ card_roots' P) (hcard_fin ▸ Multiset.toFinset_card_le _)
  exact ⟨splits_iff_card_roots.mpr (hcard_roots.trans hdeg.symm),
    Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard_fin.trans hcard_roots.symm)⟩

/-- Every root of an orthogonal polynomial with respect to a discrete positive-weight functional
strictly separates the support nodes: there exist nodes strictly less than `r` and strictly
greater than `r`. -/
theorem exists_node_lt_and_gt_of_mem_roots_discrete_orthogonal [Infinite ι] {x w : ι → ℝ}
    (hx : Function.Injective x) (h : HasDiscreteMoments x w) {n : ℕ} {P : ℝ[X]}
    (hdeg : P.natDegree = n)
    (horth : ∀ Q : ℝ[X], Q.degree < n → discretePolyFunctional x w h (P * Q) = 0)
    {r : ℝ} (hr : r ∈ P.roots) :
    (∃ k : ι, x k < r) ∧ (∃ k : ι, r < x k) := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_roots hr
  obtain ⟨Q, hPQ⟩ : (X - C r) ∣ P := dvd_iff_isRoot.mpr ((mem_roots hP0).mp hr)
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP0)
  have hQdeg : Q.degree < n := by
    have hnat : P.natDegree = (X - C r).natDegree + Q.natDegree := by
      rw [hPQ, natDegree_mul (X_sub_C_ne_zero r) hQ0]
    rw [natDegree_X_sub_C, hdeg] at hnat
    rw [degree_eq_natDegree hQ0]; exact_mod_cast (by omega : Q.natDegree < n)
  have horthQ : discretePolyFunctional x w h (P * Q) = 0 := horth Q hQdeg
  have hPQ_eq : P * Q = (X - C r) * Q ^ 2 := by rw [hPQ]; ring
  have hne_prod : (X - C r) * Q ^ 2 ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r) (pow_ne_zero 2 hQ0)
  constructor
  · by_contra hno; push Not at hno
    obtain ⟨k₀, hk₀⟩ := exists_eval_ne_zero_of_infinite hx hne_prod
    have hpos : 0 < discretePolyFunctional x w h ((X - C r) * Q ^ 2) := by
      rw [discretePolyFunctional_apply]
      refine (h.summable_eval _).tsum_pos (fun k ↦ ?_) k₀ ?_
      · rw [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
        exact mul_nonneg (h.1 k).le (mul_nonneg (sub_nonneg.mpr (hno k)) (sq_nonneg _))
      · rw [eval_mul, eval_sub, eval_X, eval_C, eval_pow] at hk₀ ⊢
        exact mul_pos (h.1 k₀) (mul_pos
          (lt_of_le_of_ne (sub_nonneg.mpr (hno k₀)) (left_ne_zero_of_mul hk₀).symm)
          (sq_pos_of_ne_zero fun hq ↦ hk₀ (by simp [hq])))
    rw [← hPQ_eq, horthQ] at hpos; exact lt_irrefl 0 hpos
  · by_contra hno; push Not at hno
    obtain ⟨k₀, hk₀⟩ := exists_eval_ne_zero_of_infinite hx hne_prod
    have hpos : 0 < discretePolyFunctional x w h (-(P * Q)) := by
      rw [hPQ_eq, discretePolyFunctional_apply]
      refine (h.summable_eval _).tsum_pos (fun k ↦ ?_) k₀ ?_
      · rw [eval_neg, eval_mul, eval_sub, eval_X, eval_C, eval_pow]
        exact mul_nonneg (h.1 k).le
          (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hno k)) (sq_nonneg _)))
      · rw [eval_mul, eval_sub, eval_X, eval_C, eval_pow] at hk₀
        rw [eval_neg, eval_mul, eval_sub, eval_X, eval_C, eval_pow]
        exact mul_pos (h.1 k₀) (neg_pos.mpr (mul_neg_of_neg_of_pos
          (lt_of_le_of_ne (sub_nonpos.mpr (hno k₀)) (left_ne_zero_of_mul hk₀))
          (sq_pos_of_ne_zero fun hq ↦ hk₀ (by simp [hq]))))
    rw [map_neg, horthQ, neg_zero] at hpos; exact lt_irrefl 0 hpos

/-- **Bounded support localization**: if all nodes lie in `[a, b]`, then every root of an
orthogonal polynomial lies strictly inside `(a, b)`. -/
theorem roots_mem_Ioo_of_discrete_orthogonal [Infinite ι] {x w : ι → ℝ}
    (hx : Function.Injective x) (h : HasDiscreteMoments x w) {a b : ℝ}
    (hsupp : ∀ k : ι, x k ∈ Set.Icc a b) {n : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = n)
    (horth : ∀ Q : ℝ[X], Q.degree < n → discretePolyFunctional x w h (P * Q) = 0)
    {r : ℝ} (hr : r ∈ P.roots) : r ∈ Set.Ioo a b := by
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ :=
    exists_node_lt_and_gt_of_mem_roots_discrete_orthogonal hx h hdeg horth hr
  exact ⟨lt_of_le_of_lt (hsupp k₁).1 hk₁, lt_of_lt_of_le hk₂ (hsupp k₂).2⟩

/-- **Half-line support localization**: if all nodes satisfy `a ≤ x k`, then every root of an
orthogonal polynomial satisfies `a < r`. -/
theorem roots_mem_Ioi_of_discrete_orthogonal [Infinite ι] {x w : ι → ℝ}
    (hx : Function.Injective x) (h : HasDiscreteMoments x w) {a : ℝ}
    (hsupp : ∀ k : ι, a ≤ x k) {n : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = n)
    (horth : ∀ Q : ℝ[X], Q.degree < n → discretePolyFunctional x w h (P * Q) = 0)
    {r : ℝ} (hr : r ∈ P.roots) : a < r := by
  obtain ⟨⟨k₁, hk₁⟩, _⟩ :=
    exists_node_lt_and_gt_of_mem_roots_discrete_orthogonal hx h hdeg horth hr
  exact lt_of_le_of_lt (hsupp k₁) hk₁

end RealSimpleRoots

/-! ### Section 3: Standard Orthogonal Polynomial Root Interlacing -/

section Interlacing

variable {ι : Type*}

private lemma nodup_sort_strictMono {s : Multiset ℝ} (hnd : s.Nodup) :
    ∀ {i j : ℕ} (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length),
      i < j → (s.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[j] := fun hi hj hij ↦
  lt_of_le_of_ne (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort s (· ≤ ·)) _ _ hi hj hij)
    fun heq ↦ by
      have hndL : (s.sort (· ≤ ·)).Nodup := by rwa [← Multiset.coe_nodup, Multiset.sort_eq]
      exact hij.ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndL)
        (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hj⟩) heq))

private lemma eq_C_leadingCoeff_mul_nodal_sort {P : ℝ[X]} (hsplits : P.Splits) :
    let l := P.roots.sort (· ≤ ·)
    P = C P.leadingCoeff * Lagrange.nodal Finset.univ (fun j : Fin l.length ↦ l[j.val]'j.isLt) := by
  intro l
  have hP_eq : P = C P.leadingCoeff * (l.map (fun r ↦ X - C r)).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq P.roots (· ≤ ·)]
    exact hsplits.eq_prod_roots
  have hprod : (l.map (fun r ↦ X - C r)).prod = ∏ j : Fin l.length, (X - C (l[j.val]'j.isLt)) := by
    rw [← Fin.prod_univ_getElem (l.map (fun r ↦ X - C r))]
    refine Finset.prod_equiv (finCongr (List.length_map _)) (fun _ ↦ by simp) fun j _ ↦ by simp
  conv_lhs => rw [hP_eq, hprod]
  rfl

private lemma eval_derivative_sort_mul_succ_neg {P : ℝ[X]} (hP : P ≠ 0) (hsplits : P.Splits)
    (hnd : P.roots.Nodup) (i : ℕ) (hi : i + 1 < (P.roots.sort (· ≤ ·)).length) :
    P.derivative.eval ((P.roots.sort (· ≤ ·))[i]'(by omega)) *
      P.derivative.eval ((P.roots.sort (· ≤ ·))[i + 1]'hi) < 0 := by
  classical
  set l := P.roots.sort (· ≤ ·)
  let f : Fin l.length → ℝ := fun j ↦ l[j.val]'j.isLt
  have hP_eq : P = C P.leadingCoeff * Lagrange.nodal Finset.univ f :=
    eq_C_leadingCoeff_mul_nodal_sort hsplits
  have hderiv_at : ∀ (k : ℕ) (hk : k < l.length),
      P.derivative.eval (l[k]'hk) =
        P.leadingCoeff * ∏ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin l.length),
          (l[k]'hk - l[j.val]'j.isLt) := fun k hk ↦ by
    have hnod := Lagrange.eval_nodal_derivative_eval_node_eq (v := f)
      (Finset.mem_univ (⟨k, hk⟩ : Fin l.length))
    rw [Lagrange.eval_nodal] at hnod
    conv_lhs => rw [hP_eq]
    rw [derivative_C_mul, eval_mul, eval_C]; exact congrArg (P.leadingCoeff * ·) hnod
  rw [hderiv_at i (by omega), hderiv_at (i + 1) hi]
  let fi : Fin l.length := ⟨i, by omega⟩; let fi1 : Fin l.length := ⟨i + 1, hi⟩
  have hpair :
      (P.leadingCoeff * ∏ j ∈ Finset.univ.erase fi, (l[i]'(by omega) - l[j.val]'j.isLt)) *
      (P.leadingCoeff * ∏ j ∈ Finset.univ.erase fi1, (l[i + 1]'hi - l[j.val]'j.isLt)) =
      P.leadingCoeff ^ 2 *
        ((l[i]'(by omega) - l[i + 1]'hi) * (l[i + 1]'hi - l[i]'(by omega)) *
          ∏ j ∈ (Finset.univ.erase fi).erase fi1,
            ((l[i]'(by omega) - l[j.val]'j.isLt) * (l[i + 1]'hi - l[j.val]'j.isLt))) := by
    have hmem1 : fi1 ∈ Finset.univ.erase fi :=
      Finset.mem_erase.mpr ⟨by simp [fi, fi1], Finset.mem_univ _⟩
    have hmem2 : fi ∈ Finset.univ.erase fi1 :=
      Finset.mem_erase.mpr ⟨by simp [fi, fi1], Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem1, ← Finset.mul_prod_erase _ _ hmem2,
      ← Finset.erase_right_comm (s := Finset.univ) (a := fi) (b := fi1), Finset.prod_mul_distrib]
    simp only [fi, fi1]; ring
  rw [hpair]
  refine mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hP))
    (mul_neg_of_neg_of_pos
      (by nlinarith [nodup_sort_strictMono hnd (by omega) hi (Nat.lt_succ_self i)])
      (Finset.prod_pos fun j hj ↦ ?_))
  have hval1 : j.val ≠ i + 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hval0 : j.val ≠ i := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
  by_cases hlt : j.val < i
  · nlinarith [nodup_sort_strictMono hnd j.isLt (by omega) hlt,
      nodup_sort_strictMono hnd j.isLt hi (Nat.lt_succ_of_lt hlt)]
  · nlinarith [nodup_sort_strictMono hnd (by omega) j.isLt (by omega : i < j.val),
      nodup_sort_strictMono hnd hi j.isLt (by omega : i + 1 < j.val)]

private lemma monic_threeTerm_recurrence_pos {I : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < I (p ^ 2)) {Q : ℕ → ℝ[X]}
    (hmonic : ∀ m, (Q m).Monic) (hdeg : ∀ m, (Q m).natDegree = m)
    (horth : ∀ m k, m ≠ k → I (Q m * Q k) = 0) :
    ∃ α β : ℕ → ℝ, (∀ m, 0 < β m) ∧ Q 1 = (X - C (α 0)) * Q 0 ∧
      ∀ m, Q (m + 2) = (X - C (α (m + 1))) * Q (m + 1) - C (β m) * Q m := by
  have hdeg' : ∀ m, (Q m).degree = m := fun m ↦ by
    rw [degree_eq_natDegree (hmonic m).ne_zero, hdeg m]
  obtain ⟨a, b, c, _, h0, hrec⟩ := exists_threeTermRecurrence_of_orthogonal hdeg' horth
    (fun m ↦ by rw [← sq]; exact (hpos (Q m) (hmonic m).ne_zero).ne')
  have ha_one : ∀ m, a m = 1 := fun m ↦ by
    cases m with
    | zero =>
      have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
      have hQ0 : Q 0 = 1 := eq_one_of_monic_natDegree_zero (hmonic 0) (hdeg 0)
      have hQ1 : (Q 1).coeff 1 = 1 := by simpa [hdeg 1] using (hmonic 1).coeff_natDegree
      simp only [hQ0, mul_one, coeff_X_one, coeff_add, coeff_C_mul, hQ1] at h1
      rw [coeff_C, ite_eq_right one_ne_zero, add_zero] at h1; exact h1.symm
    | succ k =>
      have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff (k + 2)) (hrec k)
      have hLHS : (X * Q (k + 1)).coeff (k + 2) = 1 := by
        rw [coeff_X_mul]; simpa [hdeg (k + 1)] using (hmonic (k + 1)).coeff_natDegree
      have hQ2 : (Q (k + 2)).coeff (k + 2) = 1 := by
        simpa [hdeg (k + 2)] using (hmonic (k + 2)).coeff_natDegree
      rw [hLHS, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, hQ2,
        coeff_eq_zero_of_natDegree_lt (by rw [hdeg (k + 1)]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; omega),
        mul_one, mul_zero, mul_zero, add_zero, add_zero] at h1
      exact h1.symm
  have hc_pos : ∀ m, 0 < c (m + 1) := fun m ↦ by
    have hmul := congrArg (fun p ↦ I (p * Q m)) (hrec m)
    rw [add_mul, add_mul, map_add, map_add,
      show C (a (m + 1)) * Q (m + 2) * Q m = a (m + 1) • (Q (m + 2) * Q m) by
        rw [smul_eq_C_mul]; ring,
      show C (b (m + 1)) * Q (m + 1) * Q m = b (m + 1) • (Q (m + 1) * Q m) by
        rw [smul_eq_C_mul]; ring,
      show C (c (m + 1)) * Q m * Q m = c (m + 1) • (Q m ^ 2) by rw [smul_eq_C_mul, sq]; ring,
      map_smul, map_smul, map_smul, horth (m + 2) m (by omega), horth (m + 1) m (by omega),
      smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul,
      show X * Q (m + 1) * Q m = Q (m + 1) * (X * Q m) by ring] at hmul
    have hsub : (X * Q m - Q (m + 1)).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      by_cases h0' : X * Q m - Q (m + 1) = 0
      · rw [h0', degree_zero]; exact WithBot.bot_lt_coe (m + 1)
      · rw [degree_eq_natDegree h0']
        have hle : (X * Q m - Q (m + 1)).natDegree ≤ m + 1 :=
          (natDegree_sub_le _ _).trans (max_le
            (by rw [mul_comm, natDegree_mul_X (hmonic m).ne_zero, hdeg m]) (hdeg (m + 1)).le)
        have hne : (X * Q m - Q (m + 1)).natDegree ≠ m + 1 := fun heq ↦ leadingCoeff_ne_zero.mpr h0'
          (by rw [leadingCoeff, heq, coeff_sub, coeff_X_mul,
                show (Q m).coeff m = 1 by simpa [hdeg m] using (hmonic m).coeff_natDegree,
                show (Q (m + 1)).coeff (m + 1) = 1 by
                  simpa [hdeg (m + 1)] using (hmonic (m + 1)).coeff_natDegree, sub_self])
        exact_mod_cast lt_of_le_of_ne hle hne
    have hP : IsOrthogonalFamily I Q :=
      ⟨fun k ↦ ⟨hdeg k, (hmonic k).ne_zero⟩, horth, fun k ↦ (hpos (Q k) (hmonic k).ne_zero).ne'⟩
    have horth_sub := hP.apply_mul_eq_zero_of_degree_lt hsub
    rw [mul_sub, map_sub, sub_eq_zero, ← sq] at horth_sub
    rw [horth_sub] at hmul
    nlinarith [hpos (Q (m + 1)) (hmonic (m + 1)).ne_zero, hpos (Q m) (hmonic m).ne_zero]
  refine ⟨b, fun m ↦ c (m + 1), hc_pos, ?_, fun m ↦ ?_⟩
  · rw [ha_one 0, map_one, one_mul] at h0; linear_combination -h0
  · have hm := hrec m; rw [ha_one (m + 1), map_one, one_mul] at hm; linear_combination -hm

private lemma christoffel_darboux_confluent_pos {I : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < I (p ^ 2)) {Q : ℕ → ℝ[X]}
    (hmonic : ∀ m, (Q m).Monic) (hdeg : ∀ m, (Q m).natDegree = m)
    (horth : ∀ m k, m ≠ k → I (Q m * Q k) = 0) (n : ℕ) (x : ℝ) :
    0 < (Q (n + 1)).derivative.eval x * (Q n).eval x -
        (Q (n + 1)).eval x * (Q n).derivative.eval x := by
  obtain ⟨α, β, hβ, h0, hrec⟩ := monic_threeTerm_recurrence_pos hpos hmonic hdeg horth
  induction n with
  | zero =>
    have hQ0 : Q 0 = 1 := eq_one_of_monic_natDegree_zero (hmonic 0) (hdeg 0)
    have hQ1 : Q 1 = X - C (α 0) := by simpa [hQ0] using h0
    simp [hQ0, hQ1]
  | succ k ih =>
    have hval := congrArg (eval x) (hrec k)
    have hder := congrArg (fun p : ℝ[X] ↦ p.derivative.eval x) (hrec k)
    simp only [eval_sub, eval_mul, eval_X, eval_C] at hval
    rw [derivative_sub, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, derivative_C_mul] at hder
    simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C] at hder
    have hid :
        (Q (k + 2)).derivative.eval x * (Q (k + 1)).eval x -
          (Q (k + 2)).eval x * (Q (k + 1)).derivative.eval x =
        ((Q (k + 1)).eval x) ^ 2 + β k * ((Q (k + 1)).derivative.eval x * (Q k).eval x -
          (Q (k + 1)).eval x * (Q k).derivative.eval x) := by rw [hval, hder]; ring
    rw [hid]
    linarith [sq_nonneg ((Q (k + 1)).eval x), mul_pos (hβ k) ih]

/-- **Standard orthogonal polynomial root interlacing**: for any orthogonal sequence `P : ℕ → ℝ[X]`
with respect to a discrete positive-weight functional on an infinite injective node set, if
`P 0 ≠ 0`, `∀ n, (P n).natDegree = n`, and `P` is pairwise orthogonal, then for every `n : ℕ` the
roots of `P (n + 1)` and `P n` strictly interlace. -/
theorem discrete_orthogonal_roots_interlace [Infinite ι] {x w : ι → ℝ}
    (hx : Function.Injective x) (h : HasDiscreteMoments x w)
    (P : ℕ → ℝ[X]) (hP0 : P 0 ≠ 0) (hdeg : ∀ n, (P n).natDegree = n)
    (horth : ∀ m n, m ≠ n → discretePolyFunctional x w h (P m * P n) = 0) (n : ℕ) :
    let a := (P (n + 1)).roots.sort (· ≤ ·)
    let b := (P n).roots.sort (· ≤ ·)
    ∃ (ha : a.length = n + 1) (hb : b.length = n),
      ∀ (i : ℕ) (hi : i < n),
        a[i]'(by omega) < b[i]'(by omega) ∧ b[i]'(by omega) < a[i + 1]'(by omega) := by
  classical
  let I := discretePolyFunctional x w h
  have hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < I (p ^ 2) := discretePolyFunctional_sq_pos hx h
  have hPne : ∀ m, P m ≠ 0 := fun m ↦ by
    cases m with | zero => exact hP0 | succ k => intro h0; have := hdeg (k + 1); simp [h0] at this
  have hlc_ne : ∀ m, (P m).leadingCoeff ≠ 0 := fun m ↦ leadingCoeff_ne_zero.mpr (hPne m)
  let Q : ℕ → ℝ[X] := fun m ↦ C (P m).leadingCoeff⁻¹ * P m
  have hQmonic : ∀ m, (Q m).Monic := fun m ↦ by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (hlc_ne m)]
  have hQdeg : ∀ m, (Q m).natDegree = m := fun m ↦ by
    rw [natDegree_C_mul (inv_ne_zero (hlc_ne m)), hdeg m]
  have hQroots : ∀ m, (Q m).roots = (P m).roots := fun m ↦
    roots_C_mul (P m) (inv_ne_zero (hlc_ne m))
  have hQorth : ∀ m k, m ≠ k → I (Q m * Q k) = 0 := fun m k hmk ↦ by
    rw [show Q m * Q k = ((P m).leadingCoeff⁻¹ * (P k).leadingCoeff⁻¹) • (P m * P k) by
        dsimp only [Q]; rw [smul_eq_C_mul, C_mul]; ring, map_smul, horth m k hmk, smul_zero]
  have hQfam : IsOrthogonalFamily I Q :=
    ⟨fun m ↦ ⟨hQdeg m, (hQmonic m).ne_zero⟩, hQorth, fun m ↦ (hpos (Q m) (hQmonic m).ne_zero).ne'⟩
  have hsplit : ∀ m, (Q m).Splits ∧ (Q m).roots.Nodup := fun m ↦
    splits_and_nodup_of_discrete_orthogonal hx h (hQdeg m)
      (fun R hR ↦ hQfam.apply_mul_eq_zero_of_degree_lt hR)
  set a := (P (n + 1)).roots.sort (· ≤ ·) with ha_def
  set b := (P n).roots.sort (· ≤ ·) with hb_def
  have ha_eq : a = (Q (n + 1)).roots.sort (· ≤ ·) := by rw [ha_def, hQroots]
  have hb_eq : b = (Q n).roots.sort (· ≤ ·) := by rw [hb_def, hQroots]
  have ha_len : a.length = n + 1 := by
    rw [ha_eq, Multiset.length_sort, (hsplit (n + 1)).1.natDegree_eq_card_roots.symm, hQdeg (n + 1)]
  have hb_len : b.length = n := by
    rw [hb_eq, Multiset.length_sort, (hsplit n).1.natDegree_eq_card_roots.symm, hQdeg n]
  refine ⟨ha_len, hb_len, fun i hi ↦ ?_⟩
  have hcd_root : ∀ (k : ℕ) (hk : k < n),
      ∃ c ∈ Set.Ioo (a[k]'(by omega)) (a[k + 1]'(by omega)), (Q n).eval c = 0 := fun k hk ↦ by
    have ha_root : ∀ (j : ℕ) (hj : j < a.length), (Q (n + 1)).eval (a[j]'hj) = 0 := fun j hj ↦
      (mem_roots (hQmonic (n + 1)).ne_zero).mp <| by
        rw [← Multiset.mem_sort (· ≤ ·), ← ha_eq]; exact List.getElem_mem _
    have hcd1 := christoffel_darboux_confluent_pos hpos hQmonic hQdeg hQorth n (a[k]'(by omega))
    have hcd2 := christoffel_darboux_confluent_pos hpos hQmonic hQdeg hQorth n (a[k + 1]'(by omega))
    rw [ha_root k (by omega), zero_mul, sub_zero] at hcd1
    rw [ha_root (k + 1) (by omega), zero_mul, sub_zero] at hcd2
    have hder_neg : (Q (n + 1)).derivative.eval (a[k]'(by omega)) *
        (Q (n + 1)).derivative.eval (a[k + 1]'(by omega)) < 0 := by
      simpa [← ha_eq] using eval_derivative_sort_mul_succ_neg (hQmonic (n + 1)).ne_zero
        (hsplit (n + 1)).1 (hsplit (n + 1)).2 k (by rw [← ha_eq]; omega)
    have hQn_neg : (Q n).eval (a[k]'(by omega)) * (Q n).eval (a[k + 1]'(by omega)) < 0 := by
      nlinarith [mul_pos hcd1 hcd2]
    have hlt_a : a[k]'(by omega) < a[k + 1]'(by omega) := by
      have h := nodup_sort_strictMono (hsplit (n + 1)).2
        (show k < ((Q (n + 1)).roots.sort (· ≤ ·)).length by rw [← ha_eq]; omega)
        (show k + 1 < ((Q (n + 1)).roots.sort (· ≤ ·)).length by rw [← ha_eq]; omega)
        (Nat.lt_succ_self k)
      simpa [ha_eq] using h
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hQn_neg.ne) with hneg | hpos_v
    · exact intermediate_value_Ioo hlt_a.le (Q n).continuous.continuousOn ⟨hneg, by nlinarith⟩
    · exact intermediate_value_Ioo' hlt_a.le (Q n).continuous.continuousOn ⟨by nlinarith, hpos_v⟩
  choose c hcIoo hc_root using fun k : Fin n ↦ hcd_root k.val k.isLt
  have hc_mono : StrictMono c := fun j k hjk ↦ by
    have h2 : a[j.val + 1]'(by omega) ≤ a[k.val]'(by omega) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with heq | hlt
      · exact le_of_eq (by congr 1)
      · have h := nodup_sort_strictMono (hsplit (n + 1)).2
          (show j.val + 1 < ((Q (n + 1)).roots.sort (· ≤ ·)).length by rw [← ha_eq]; omega)
          (show k.val < ((Q (n + 1)).roots.sort (· ≤ ·)).length by rw [← ha_eq]; omega) hlt
        exact (by simpa [ha_eq] using h : a[j.val + 1]'(by omega) < a[k.val]'(by omega)).le
    exact lt_trans (lt_of_lt_of_le (hcIoo j).2 h2) (hcIoo k).1
  have hb_mono : StrictMono (fun k : Fin n ↦ b[k.val]'(by omega)) := fun j k hjk ↦ by
    have h := nodup_sort_strictMono (hsplit n).2
      (show j.val < ((Q n).roots.sort (· ≤ ·)).length by rw [← hb_eq]; omega)
      (show k.val < ((Q n).roots.sort (· ≤ ·)).length by rw [← hb_eq]; omega) hjk
    simpa [hb_eq] using h
  have hrange_b :
      Set.range (fun k : Fin n ↦ b[k.val]'(by omega)) = ((Q n).roots.toFinset : Set ℝ) := by
    ext r
    simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset, ← Multiset.mem_sort (· ≤ ·),
      ← hb_eq]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ List.getElem_mem _, fun hr ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr; exact ⟨⟨k, by omega⟩, rfl⟩⟩
  have hrange_c : Set.range c = ((Q n).roots.toFinset : Set ℝ) := by
    have hsub : Finset.univ.image c ⊆ (Q n).roots.toFinset := fun r hr ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
      exact Multiset.mem_toFinset.mpr ((mem_roots (hQmonic n).ne_zero).mpr (hc_root k))
    have hcard : (Finset.univ.image c).card = (Q n).roots.toFinset.card := by
      rw [Finset.card_image_of_injective _ hc_mono.injective, Finset.card_fin,
        Multiset.toFinset_card_of_nodup (hsplit n).2, ← Multiset.length_sort (· ≤ ·), ← hb_eq,
        hb_len]
    rw [← Finset.eq_of_subset_of_card_le hsub hcard.ge, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
  have hc_eq_b : c = fun k : Fin n ↦ b[k.val]'(by omega) :=
    (hc_mono.range_inj_of_wellFoundedLT hb_mono).mp (hrange_c.trans hrange_b.symm)
  simpa [congrFun hc_eq_b ⟨i, hi⟩] using hcIoo ⟨i, hi⟩

end Interlacing

/-! ### Section 4: Markov's Monotonicity Theorem -/

section MarkovMonotonicity

variable {ι : Type*}

private lemma hasDiscreteMoments_convex {x w₁ w₂ : ι → ℝ}
    (h₁ : HasDiscreteMoments x w₁) (h₂ : HasDiscreteMoments x w₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDiscreteMoments x (fun k ↦ (1 - t) * w₁ k + t * w₂ k) := by
  refine ⟨fun k ↦ ?_, fun m ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith [h₁.1 k]
    · nlinarith [h₁.1 k, h₂.1 k, ht.2]
  · exact (((h₁.2 m).mul_left (1 - t)).add ((h₂.2 m).mul_left t)).congr fun k ↦ by ring

private lemma discretePolyFunctional_convex_eq {x w₁ w₂ : ι → ℝ}
    (h₁ : HasDiscreteMoments x w₁) (h₂ : HasDiscreteMoments x w₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : ℝ[X]) :
    discretePolyFunctional x (fun k ↦ (1 - t) * w₁ k + t * w₂ k)
      (hasDiscreteMoments_convex h₁ h₂ ht) p =
      (1 - t) * discretePolyFunctional x w₁ h₁ p + t * discretePolyFunctional x w₂ h₂ p := by
  simp only [discretePolyFunctional_apply]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((h₁.summable_eval p).mul_left (1 - t)).tsum_add ((h₂.summable_eval p).mul_left t)]
  exact tsum_congr fun k ↦ by ring

private lemma differentiableAt_det_of_entries {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hA : ∀ i j : Fin n, DifferentiableAt ℝ (fun t ↦ A t i j) t₀) :
    DifferentiableAt ℝ (fun t ↦ (A t).det) t₀ := by
  rw [show (fun t ↦ (A t).det) = fun t ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A t (σ i) i by
      ext t; rw [Matrix.det_apply']]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd fun i _ ↦ hA (σ i) i)

private lemma hasDerivAt_root_of_family_eval_zero {n : ℕ}
    {c c' : Fin n → ℝ → ℝ} {r : ℝ → ℝ} {t₀ : ℝ}
    (hc : ∀ j : Fin n, HasDerivAt (c j) (c' j t₀) t₀)
    (hr_cont : ContinuousAt r t₀)
    (heval : ∀ᶠ t in 𝓝 t₀, (X ^ n + ∑ j : Fin n, C (c j t) * X ^ (j : ℕ)).eval (r t) = 0)
    (hder_ne : (X ^ n + ∑ j : Fin n, C (c j t₀) * X ^ (j : ℕ)).derivative.eval (r t₀) ≠ 0) :
    HasDerivAt r
      (-((∑ j : Fin n, C (c' j t₀) * X ^ (j : ℕ)).eval (r t₀)) /
        (X ^ n + ∑ j : Fin n, C (c j t₀) * X ^ (j : ℕ)).derivative.eval (r t₀)) t₀ := by
  set P : ℝ → ℝ[X] := fun t ↦ X ^ n + ∑ j : Fin n, C (c j t) * X ^ (j : ℕ)
  set Pdot : ℝ[X] := ∑ j : Fin n, C (c' j t₀) * X ^ (j : ℕ)
  set r₀ : ℝ := r t₀
  have hP0 : (P t₀).eval r₀ = 0 := heval.self_of_nhds
  let D : ℝ → ℝ := fun t ↦ (∑ m ∈ range n, (r t) ^ m * r₀ ^ (n - 1 - m)) +
    ∑ j : Fin n, c j t * ∑ m ∈ range (j : ℕ), (r t) ^ m * r₀ ^ ((j : ℕ) - 1 - m)
  have hfactor : ∀ t : ℝ, (P t).eval (r t) - (P t).eval r₀ = (r t - r₀) * D t := fun t ↦ by
    simp only [P, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, D]
    have hpow : ∀ k : ℕ, (r t) ^ k - r₀ ^ k =
        (r t - r₀) * ∑ m ∈ range k, (r t) ^ m * r₀ ^ (k - 1 - m) := fun k ↦ by
      rw [mul_comm]; exact (geom_sum₂_mul (r t) r₀ k).symm
    have hsub : (r t ^ n + ∑ j : Fin n, c j t * r t ^ (j : ℕ)) -
        (r₀ ^ n + ∑ j : Fin n, c j t * r₀ ^ (j : ℕ)) =
        (r t ^ n - r₀ ^ n) + ∑ j : Fin n, c j t * (r t ^ (j : ℕ) - r₀ ^ (j : ℕ)) := by
      have hsum_sub : (∑ j : Fin n, c j t * r t ^ (j : ℕ)) -
          (∑ j : Fin n, c j t * r₀ ^ (j : ℕ)) =
          ∑ j : Fin n, c j t * (r t ^ (j : ℕ) - r₀ ^ (j : ℕ)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rw [hsub]; simp_rw [hpow]; rw [mul_add]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hD_lim : Tendsto D (𝓝 t₀) (𝓝 ((P t₀).derivative.eval r₀)) := by
    have hsum_lim : ∀ k : ℕ, Tendsto (fun t ↦ ∑ m ∈ range k, (r t) ^ m * r₀ ^ (k - 1 - m)) (𝓝 t₀)
        (𝓝 ((k : ℝ) * r₀ ^ (k - 1))) := fun k ↦ by
      have hs := tendsto_finsetSum (range k) fun m hm ↦ by
        have hm' : m ≤ k - 1 := by have := Finset.mem_range.mp hm; omega
        have h1 : Tendsto (fun t ↦ (r t) ^ m * r₀ ^ (k - 1 - m)) (𝓝 t₀)
            (𝓝 (r₀ ^ m * r₀ ^ (k - 1 - m))) := (hr_cont.pow m).mul tendsto_const_nhds
        rwa [← pow_add, Nat.add_sub_of_le hm'] at h1
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hs
    have hD_t : Tendsto D (𝓝 t₀)
        (𝓝 ((n : ℝ) * r₀ ^ (n - 1) + ∑ j : Fin n, c j t₀ * ((j : ℝ) * r₀ ^ ((j : ℕ) - 1)))) :=
      (hsum_lim n).add (tendsto_finsetSum Finset.univ fun j _ ↦
        (hc j).continuousAt.tendsto.mul (hsum_lim j.val))
    have hder_eq : (P t₀).derivative.eval r₀ =
        (n : ℝ) * r₀ ^ (n - 1) + ∑ j : Fin n, c j t₀ * ((j : ℝ) * r₀ ^ ((j : ℕ) - 1)) := by
      simp only [P, derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul,
        eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
    rwa [hder_eq]
  have hP_r0_deriv : HasDerivAt (fun t ↦ (P t).eval r₀) (Pdot.eval r₀) t₀ := by
    rw [show (fun t ↦ (P t).eval r₀) = fun t ↦ r₀ ^ n + ∑ j : Fin n, c j t * r₀ ^ (j : ℕ) by
      ext t; simp [P, eval_finsetSum]]
    simpa [Pdot, eval_finsetSum] using (hasDerivAt_const t₀ (r₀ ^ n)).fun_add
      (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hc j).mul_const (r₀ ^ (j : ℕ)))
  have hslope_P : Tendsto (fun t ↦ (t - t₀)⁻¹ * ((P t).eval r₀ - (P t₀).eval r₀))
      (𝓝[≠] t₀) (𝓝 (Pdot.eval r₀)) :=
    hP_r0_deriv.tendsto_slope.congr fun t ↦ by rw [slope_def_field, div_eq_inv_mul]
  have hD_lim_ne : Tendsto D (𝓝[≠] t₀) (𝓝 ((P t₀).derivative.eval r₀)) :=
    hD_lim.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  have hquot : Tendsto (fun t ↦ -((t - t₀)⁻¹ * ((P t).eval r₀ - (P t₀).eval r₀)) / D t)
      (𝓝[≠] t₀) (𝓝 (-Pdot.eval r₀ / (P t₀).derivative.eval r₀)) :=
    hslope_P.neg.div hD_lim_ne hder_ne
  refine hquot.congr' ?_
  filter_upwards [nhdsWithin_le_nhds heval,
    hD_lim_ne.eventually (isOpen_ne.mem_nhds hder_ne)] with t ht_ev hDt
  have hfac := hfactor t
  rw [ht_ev, zero_sub] at hfac
  rw [slope_def_field, hP0, sub_zero, div_eq_inv_mul, div_eq_inv_mul]
  have heq : (t - t₀)⁻¹ * (r t - r₀) = -((t - t₀)⁻¹ * (P t).eval r₀) / D t :=
    eq_div_of_mul_eq hDt (by linear_combination (t - t₀)⁻¹ * hfac.symm)
  rw [div_eq_inv_mul] at heq; exact heq.symm

private lemma exists_unique_monic_orthogonal_via_hankel {I : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < I (p ^ 2)) (n : ℕ) :
    let H := hankelMatrix I n
    let v : Fin n → ℝ := fun i ↦ -I (X ^ ((i : ℕ) + n))
    let c : Fin n → ℝ := H⁻¹ *ᵥ v
    let P : ℝ[X] := X ^ n + ∑ j : Fin n, C (c j) * X ^ (j : ℕ)
    P.Monic ∧ P.natDegree = n ∧ (∀ Q : ℝ[X], Q.degree < n → I (P * Q) = 0) ∧
      ∀ P' : ℝ[X], P'.Monic → P'.natDegree = n → (∀ Q : ℝ[X], Q.degree < n → I (P' * Q) = 0) →
        P' = P := by
  intro H v c P
  have hunit : IsUnit H.det := isUnit_iff_ne_zero.mpr (hankelMatrix_det_pos hpos n).ne'
  have hHc : H *ᵥ c = v := by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hunit, Matrix.one_mulVec]
  have hsum_deg : (∑ j : Fin n, C (c j) * X ^ (j : ℕ)).degree < (n : WithBot ℕ) :=
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦
      (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le (degree_X_pow_le _)).trans_lt
        (by rw [zero_add]; exact WithBot.coe_lt_coe.mpr j.isLt)))
  have hPmonic : P.Monic := monic_X_pow_add hsum_deg
  have hPdeg : P.natDegree = n := natDegree_eq_of_degree_eq_some <| by
    dsimp only [P]
    rw [degree_add_eq_left_of_degree_lt (by simpa [degree_X_pow] using hsum_deg), degree_X_pow]
  have horth_pow : ∀ i : Fin n, I (X ^ (i : ℕ) * P) = 0 := fun i ↦ by
    rw [show X ^ (i : ℕ) * P = X ^ ((i : ℕ) + n) + ∑ j : Fin n, c j • X ^ ((i : ℕ) + (j : ℕ)) by
          dsimp only [P]; rw [mul_add, Finset.mul_sum, pow_add]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_C_mul, pow_add]; ring,
      map_add, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    have hi := congrFun hHc i
    simp only [Matrix.mulVec, dotProduct, H, hankelMatrix_apply, v] at hi
    linarith [show ∑ j : Fin n, c j * I (X ^ ((i : ℕ) + (j : ℕ))) = -I (X ^ ((i : ℕ) + n)) by
      simpa [mul_comm] using hi]
  have horth : ∀ Q : ℝ[X], Q.degree < n → I (P * Q) = 0 := fun Q hQ ↦
    apply_mul_eq_zero_of_forall_lt_X_pow (fun j hj ↦ horth_pow ⟨j, hj⟩) hQ
  refine ⟨hPmonic, hPdeg, horth, fun P' hP'm hP'd hP'o ↦ ?_⟩
  by_contra hne
  have hsub_ne : P' - P ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (P' - P).degree < n := by
    rw [degree_eq_natDegree hsub_ne]
    have hle : (P' - P).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hP'd.le hPdeg.le)
    have hne_deg : (P' - P).natDegree ≠ n := fun heq ↦ leadingCoeff_ne_zero.mpr hsub_ne
      (by rw [leadingCoeff, heq, coeff_sub,
            show P'.coeff n = 1 by simpa [hP'd] using hP'm.coeff_natDegree,
            show P.coeff n = 1 by simpa [hPdeg] using hPmonic.coeff_natDegree, sub_self])
    exact_mod_cast lt_of_le_of_ne hle hne_deg
  exact (hpos (P' - P) hsub_ne).ne' (by
    rw [sq, sub_mul, map_sub, hP'o (P' - P) hsub_deg, horth (P' - P) hsub_deg, sub_self])

private lemma discrete_markov_diff_functional_pos [Infinite ι] {x w₁ w₂ : ι → ℝ}
    (hx : Function.Injective x) (h₁ : HasDiscreteMoments x w₁) (h₂ : HasDiscreteMoments x w₂)
    (hratio : ∀ j k : ι, x j < x k → w₂ j / w₁ j < w₂ k / w₁ k)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} {P : ℝ[X]}
    (hdeg : P.natDegree = n)
    (horth : ∀ Q : ℝ[X], Q.degree < n →
      discretePolyFunctional x (fun k ↦ (1 - t₀) * w₁ k + t₀ * w₂ k)
        (hasDiscreteMoments_convex h₁ h₂ ht₀) (P * Q) = 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ P.roots) :
    let Q : ℝ[X] := P / (X - C r₀)
    0 < discretePolyFunctional x w₂ h₂ (P * Q) - discretePolyFunctional x w₁ h₁ (P * Q) := by
  classical
  intro Q
  set wt : ι → ℝ := fun k ↦ (1 - t₀) * w₁ k + t₀ * w₂ k
  have hwt : HasDiscreteMoments x wt := hasDiscreteMoments_convex h₁ h₂ ht₀
  have hPne : P ≠ 0 := ne_zero_of_mem_roots hr₀
  have hPQ_fac : (X - C r₀) * Q = P := mul_div_eq_iff_isRoot.mpr ((mem_roots hPne).mp hr₀)
  have hQne : Q ≠ 0 := right_ne_zero_of_mul (hPQ_fac.symm ▸ hPne)
  have hQdeg : Q.degree < n := by
    have hnat : P.natDegree = (X - C r₀).natDegree + Q.natDegree := by
      rw [← hPQ_fac, natDegree_mul (X_sub_C_ne_zero r₀) hQne]
    rw [natDegree_X_sub_C, hdeg] at hnat
    rw [degree_eq_natDegree hQne]; exact_mod_cast (by omega : Q.natDegree < n)
  have hPQ_eq : P * Q = (X - C r₀) * Q ^ 2 := by rw [← hPQ_fac]; ring
  have hIt0 : discretePolyFunctional x wt hwt (P * Q) = 0 := horth Q hQdeg
  let ψ : ι → ℝ := fun k ↦ (w₂ k - w₁ k) / wt k
  have hψ_strict : ∀ j k : ι, x j < x k → ψ j < ψ k := fun j k hjk ↦ by
    have hcross : w₂ j * w₁ k < w₂ k * w₁ j := by
      have := (div_lt_div_iff₀ (h₁.1 j) (h₁.1 k)).mp (hratio j k hjk); linarith
    have hdiff : ψ k - ψ j = (w₂ k * w₁ j - w₂ j * w₁ k) / (wt k * wt j) := by
      dsimp only [ψ]
      rw [div_sub_div _ _ (hwt.1 k).ne' (hwt.1 j).ne']
      congr 1; dsimp only [wt]; ring
    linarith [hdiff ▸ div_pos (by linarith) (mul_pos (hwt.1 k) (hwt.1 j))]
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ :=
    exists_node_lt_and_gt_of_mem_roots_discrete_orthogonal hx hwt hdeg horth hr₀
  let S : Set ℝ := {y : ℝ | ∃ k : ι, x k ≤ r₀ ∧ ψ k = y}
  have hS_ne : S.Nonempty := ⟨ψ k₁, k₁, hk₁.le, rfl⟩
  have hS_bdd : BddAbove S :=
    ⟨ψ k₂, by rintro y ⟨k, hk, rfl⟩; exact (hψ_strict k k₂ (lt_of_le_of_lt hk hk₂)).le⟩
  let α : ℝ := sSup S
  have hα_left : ∀ k : ι, x k ≤ r₀ → ψ k ≤ α := fun k hk ↦ le_csSup hS_bdd ⟨k, hk, rfl⟩
  have hα_right : ∀ k : ι, r₀ < x k → α ≤ ψ k := fun k hk ↦
    csSup_le hS_ne fun y ⟨j, hj, hy⟩ ↦ hy ▸ (hψ_strict j k (lt_of_le_of_lt hj hk)).le
  have hterm_eq : ∀ k : ι,
      (w₂ k * (P * Q).eval (x k) - w₁ k * (P * Q).eval (x k)) - α * (wt k * (P * Q).eval (x k)) =
        (ψ k - α) * wt k * (x k - r₀) * (Q.eval (x k)) ^ 2 := fun k ↦ by
    have hev : (P * Q).eval (x k) = (x k - r₀) * (Q.eval (x k)) ^ 2 := by
      rw [hPQ_eq, eval_mul, eval_sub, eval_X, eval_C, eval_pow]
    rw [hev]; dsimp only [ψ]; field_simp [(hwt.1 k).ne']
  have hdiff_eq :
      discretePolyFunctional x w₂ h₂ (P * Q) - discretePolyFunctional x w₁ h₁ (P * Q) =
        ∑' k : ι, (ψ k - α) * wt k * (x k - r₀) * (Q.eval (x k)) ^ 2 := by
    rw [show discretePolyFunctional x w₂ h₂ (P * Q) - discretePolyFunctional x w₁ h₁ (P * Q) =
          discretePolyFunctional x w₂ h₂ (P * Q) - discretePolyFunctional x w₁ h₁ (P * Q) -
            α * discretePolyFunctional x wt hwt (P * Q) by rw [hIt0, mul_zero, sub_zero],
      discretePolyFunctional_apply, discretePolyFunctional_apply, discretePolyFunctional_apply,
      ← tsum_mul_left, ← (h₂.summable_eval (P * Q)).tsum_sub (h₁.summable_eval (P * Q)),
      ← ((h₂.summable_eval (P * Q)).sub (h₁.summable_eval (P * Q))).tsum_sub
          ((hwt.summable_eval (P * Q)).mul_left α)]
    exact tsum_congr hterm_eq
  rw [hdiff_eq]
  have hsumm : Summable (fun k : ι ↦ (ψ k - α) * wt k * (x k - r₀) * (Q.eval (x k)) ^ 2) :=
    (((h₂.summable_eval (P * Q)).sub (h₁.summable_eval (P * Q))).sub
      ((hwt.summable_eval (P * Q)).mul_left α)).congr hterm_eq
  have hnonneg : ∀ k : ι, 0 ≤ (ψ k - α) * wt k * (x k - r₀) * (Q.eval (x k)) ^ 2 := fun k ↦ by
    rw [show (ψ k - α) * wt k * (x k - r₀) * (Q.eval (x k)) ^ 2 =
        ((ψ k - α) * (x k - r₀)) * (wt k * (Q.eval (x k)) ^ 2) by ring]
    have h2 : 0 ≤ wt k * (Q.eval (x k)) ^ 2 := mul_nonneg (hwt.1 k).le (sq_nonneg _)
    rcases le_or_gt (x k) r₀ with hle | hgt
    · exact mul_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hα_left k hle)) (sub_nonpos.mpr hle)) h2
    · exact mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (hα_right k hgt)) (sub_nonneg.mpr hgt.le)) h2
  have hψ_inj : Function.Injective ψ := fun j k hjk ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (hx.ne hne) with hlt | hgt
    · exact (hψ_strict j k hlt).ne hjk
    · exact (hψ_strict k j hgt).ne hjk.symm
  obtain ⟨k₀, hk₀⟩ := (((P.roots.toFinset.finite_toSet).preimage hx.injOn).union
    ((Set.finite_singleton α).preimage hψ_inj.injOn)).exists_notMem
  have hk₀P : P.eval (x k₀) ≠ 0 := fun h0 ↦ hk₀ (Or.inl <| by
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
    exact h0)
  refine hsumm.tsum_pos hnonneg k₀ (lt_of_le_of_ne (hnonneg k₀) ?_)
  have hxr : x k₀ - r₀ ≠ 0 := fun h0 ↦ hk₀P (by
    rw [← hPQ_fac, eval_mul, eval_sub, eval_X, eval_C, h0, zero_mul])
  have hQk₀ : Q.eval (x k₀) ≠ 0 := fun h0 ↦ hk₀P (by rw [← hPQ_fac, eval_mul, h0, mul_zero])
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr fun h0 ↦ hk₀ (Or.inr h0)) (hwt.1 k₀).ne') hxr) (pow_ne_zero 2 hQk₀)).symm

private lemma hasDerivAt_affine_functional (I₁ I₂ : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((1 - t) • I₁ + t • I₂) p) (I₂ p - I₁ p) t₀ := by
  rw [show (fun t : ℝ ↦ ((1 - t) • I₁ + t • I₂) p) = fun t ↦ (1 - t) * I₁ p + t * I₂ p by
    ext t; rfl]
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * I₁ p) (-I₁ p) t₀ := by
    simpa using ((hasDerivAt_const t₀ (1 : ℝ)).fun_sub (hasDerivAt_id t₀)).mul_const (I₁ p)
  have h2 : HasDerivAt (fun t : ℝ ↦ t * I₂ p) (I₂ p) t₀ := by
    simpa using (hasDerivAt_id t₀).mul_const (I₂ p)
  exact (h1.fun_add h2).congr_deriv (by ring)

private lemma differentiableAt_homotopy_coeff {I₁ I₂ : ℝ[X] →ₗ[ℝ] ℝ} {n : ℕ}
    (hIt_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ[X], p ≠ 0 →
      0 < ((1 - t) • I₁ + t • I₂) (p ^ 2))
    (j : Fin n) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    let It : ℝ → ℝ[X] →ₗ[ℝ] ℝ := fun t ↦ (1 - t) • I₁ + t • I₂
    DifferentiableAt ℝ
      (fun t ↦ ((hankelMatrix (It t) n)⁻¹ *ᵥ (fun k : Fin n ↦ -(It t) (X ^ ((k : ℕ) + n)))) j)
      t₀ := by
  intro It
  let H : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ hankelMatrix (It t) n
  let v : ℝ → Fin n → ℝ := fun t k ↦ -(It t) (X ^ ((k : ℕ) + n))
  have hdet_ne : (H t₀).det ≠ 0 := (hankelMatrix_det_pos (hIt_pos t₀ ht₀) n).ne'
  have hA_diff : ∀ a b : Fin n, DifferentiableAt ℝ (fun t ↦ H t a b) t₀ := fun a b ↦
    (hasDerivAt_affine_functional I₁ I₂ (X ^ ((a : ℕ) + (b : ℕ))) t₀).differentiableAt
  have hv_diff : ∀ a : Fin n, DifferentiableAt ℝ (fun t ↦ v t a) t₀ := fun a ↦
    (hasDerivAt_affine_functional I₁ I₂ (X ^ ((a : ℕ) + n)) t₀).neg.differentiableAt
  have hdet_diff : DifferentiableAt ℝ (fun t ↦ (H t).det) t₀ :=
    differentiableAt_det_of_entries hA_diff
  have hnum_diff : DifferentiableAt ℝ (fun t ↦ ((H t).updateCol j (v t)).det) t₀ :=
    differentiableAt_det_of_entries fun a b ↦ by
      by_cases hbj : b = j
      · subst hbj; simpa [Matrix.updateCol_self] using hv_diff a
      · simpa [Matrix.updateCol_ne hbj] using hA_diff a b
  refine (hnum_diff.div hdet_diff hdet_ne).congr_of_eventuallyEq ?_
  filter_upwards [hdet_diff.continuousAt.eventually (isOpen_ne.mem_nhds hdet_ne)] with t hdt
  have hunit : IsUnit (H t).det := isUnit_iff_ne_zero.mpr hdt
  have hcram : Matrix.cramer (H t) (v t) = (H t).det • ((H t)⁻¹ *ᵥ v t) := by
    calc Matrix.cramer (H t) (v t)
        = ((H t)⁻¹ * H t) *ᵥ Matrix.cramer (H t) (v t) := by
            rw [Matrix.nonsing_inv_mul (H t) hunit, Matrix.one_mulVec]
      _ = (H t)⁻¹ *ᵥ ((H t) *ᵥ Matrix.cramer (H t) (v t)) := by rw [Matrix.mulVec_mulVec]
      _ = (H t)⁻¹ *ᵥ ((H t).det • v t) := by rw [Matrix.mulVec_cramer]
      _ = (H t).det • ((H t)⁻¹ *ᵥ v t) := by rw [Matrix.mulVec_smul]
  have hj := congrFun hcram j
  simp only [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hj
  exact eq_div_of_mul_eq hdt (by linarith)

private lemma exists_ordered_homotopy_roots [Infinite ι] {x w₁ w₂ : ι → ℝ}
    (hx : Function.Injective x) (h₁ : HasDiscreteMoments x w₁) (h₂ : HasDiscreteMoments x w₂)
    (n : ℕ) :
    let It : ℝ → ℝ[X] →ₗ[ℝ] ℝ :=
      fun t ↦ (1 - t) • discretePolyFunctional x w₁ h₁ + t • discretePolyFunctional x w₂ h₂
    let c : ℝ → Fin n → ℝ :=
      fun t ↦ (hankelMatrix (It t) n)⁻¹ *ᵥ (fun k : Fin n ↦ -(It t) (X ^ ((k : ℕ) + n)))
    let P : ℝ → ℝ[X] := fun t ↦ X ^ n + ∑ j : Fin n, C (c t j) * X ^ (j : ℕ)
    ∃ rB : Set.Icc (0 : ℝ) 1 → Fin n → ℝ,
      (∀ k : Fin n, Continuous (fun t ↦ rB t k)) ∧
      (∀ t, StrictMono (rB t)) ∧
      (∀ t z, (P t.val).IsRoot z ↔ ∃ k : Fin n, rB t k = z) ∧
      (∀ (t : Set.Icc (0 : ℝ) 1) (k : Fin n),
        ∃ hk : k.val < ((P t.val).roots.sort (· ≤ ·)).length,
          rB t k = ((P t.val).roots.sort (· ≤ ·))[k.val]'hk) := by
  classical
  intro It c P
  have hIt_eq : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : ℝ[X]),
      It t p = discretePolyFunctional x (fun k ↦ (1 - t) * w₁ k + t * w₂ k)
        (hasDiscreteMoments_convex h₁ h₂ ht) p := fun t ht p ↦ by
    rw [discretePolyFunctional_convex_eq h₁ h₂ ht p]; rfl
  have hIt_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ[X], p ≠ 0 → 0 < It t (p ^ 2) :=
    fun t ht p hp ↦ by
      rw [hIt_eq t ht]
      exact discretePolyFunctional_sq_pos hx (hasDiscreteMoments_convex h₁ h₂ ht) p hp
  have hc_diff : ∀ j : Fin n, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun t ↦ c t j) t₀ :=
    fun j t₀ ht₀ ↦ differentiableAt_homotopy_coeff hIt_pos j ht₀
  have hP_prop : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (P t).Monic ∧ (P t).natDegree = n ∧ (P t).Splits ∧ (P t).roots.Nodup := fun t ht ↦ by
    obtain ⟨hm, hd, ho, _⟩ := exists_unique_monic_orthogonal_via_hankel (hIt_pos t ht) n
    obtain ⟨hs, hnd⟩ := splits_and_nodup_of_discrete_orthogonal hx
      (hasDiscreteMoments_convex h₁ h₂ ht) hd (fun Q hQ ↦ by rw [← hIt_eq t ht]; exact ho Q hQ)
    exact ⟨hm, hd, hs, hnd⟩
  let B : Set ℝ := Set.Icc (0 : ℝ) 1
  have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have : Nonempty B := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  let F : B → ℝ[X] := fun t ↦ P t.val
  have hF_cont : ∀ k ≤ n, Continuous (fun t : B ↦ (F t).coeff k) := fun k _ ↦
    continuous_iff_continuousAt.mpr fun t₀ ↦ by
      rw [show (fun t : B ↦ (F t).coeff k) = fun t : B ↦ (if k = n then (1 : ℝ) else 0) +
            ∑ j : Fin n, (if k = (j : ℕ) then c t.val j else 0) by
          ext t; simp only [F, P, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]]
      refine continuousAt_const.add (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
      by_cases hkj : k = (j : ℕ)
      · simp only [hkj, ↓reduceIte]
        exact (hc_diff j t₀.val t₀.property).continuousAt.comp continuous_subtypeVal.continuousAt
      · simp only [hkj, ↓reduceIte]; exact tendsto_const_nhds
  have hF_deg : ∀ t : B, (F t).degree = n := fun t ↦ by
    have ⟨hm, hd, _, _⟩ := hP_prop t.val t.property; rw [degree_eq_natDegree hm.ne_zero, hd]
  have hF_card : ∀ t₀ : B, ∀ᶠ t in 𝓝 t₀,
      ((F t).aroots ℂ).toFinset.card ≤ ((F t₀).aroots ℂ).toFinset.card := fun t₀ ↦
    Filter.Eventually.of_forall fun t ↦ by
      have hle : ((F t).aroots ℂ).toFinset.card ≤ n := (Multiset.toFinset_card_le _).trans <| by
        have h := card_roots' ((F t).map (algebraMap ℝ ℂ))
        rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          (hP_prop t.val t.property).2.1] at h
        exact h
      have heq : ((F t₀).aroots ℂ).toFinset.card = n := by
        have ⟨_, hd, hs, hnd⟩ := hP_prop t₀.val t₀.property
        have hmap : (F t₀).aroots ℂ = (F t₀).roots.map (algebraMap ℝ ℂ) :=
          hs.roots_map (algebraMap ℝ ℂ)
        rw [Multiset.toFinset_card_of_nodup (hmap ▸ hnd.map (algebraMap ℝ ℂ).injective), hmap,
          Multiset.card_map, hs.natDegree_eq_card_roots.symm, hd]
      omega
  obtain ⟨m, rB', hrB'_cont, hrB'_mono, hrB'_root, _⟩ :=
    exists_continuous_ordered_roots_of_preconnectedSpace hF_cont hF_deg hF_card
  have hm_eq : m = n := by
    let t0 : B := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    have ⟨hm0, hd0, hs0, hnd0⟩ := hP_prop 0 t0.property
    have hrange : Set.range (rB' t0) = ((P 0).roots.toFinset : Set ℝ) := by
      ext z; simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset]
      rw [mem_roots hm0.ne_zero]; exact (hrB'_root t0 z).symm
    have hcard : (Finset.univ.image (rB' t0)).card = (P 0).roots.toFinset.card :=
      congrArg Finset.card (Finset.coe_injective (by simpa [Finset.coe_image] using hrange))
    rw [Finset.card_image_of_injective _ (hrB'_mono t0).injective, Finset.card_fin,
      Multiset.toFinset_card_of_nodup hnd0, hs0.natDegree_eq_card_roots.symm, hd0] at hcard
    exact hcard
  let rB : B → Fin n → ℝ := fun t k ↦ rB' t (Fin.cast hm_eq.symm k)
  have hrB_mono : ∀ t : B, StrictMono (rB t) := fun t a b hab ↦
    hrB'_mono t (Fin.lt_def.mpr (by simpa using hab))
  have hrB_root : ∀ (t : B) (z : ℝ), (P t.val).IsRoot z ↔ ∃ k : Fin n, rB t k = z := fun t z ↦ by
    change (F t).IsRoot z ↔ _; rw [hrB'_root t z]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.cast hm_eq k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨Fin.cast hm_eq.symm k, hk⟩⟩
    dsimp only [rB]; rw [Fin.cast_cast, Fin.cast_refl]; exact hk
  refine ⟨rB, fun k ↦ hrB'_cont (Fin.cast hm_eq.symm k), hrB_mono, hrB_root, fun t k ↦ ?_⟩
  have ⟨hm, hd, hs, hnd⟩ := hP_prop t.val t.property
  have hlen : ((P t.val).roots.sort (· ≤ ·)).length = n := by
    rw [Multiset.length_sort, hs.natDegree_eq_card_roots.symm, hd]
  refine ⟨hlen.symm ▸ k.isLt, ?_⟩
  let s : Fin n → ℝ := fun j ↦ ((P t.val).roots.sort (· ≤ ·))[j.val]'(by omega)
  have hs_mono : StrictMono s := fun a b hab ↦ nodup_sort_strictMono hnd (by omega) (by omega) hab
  have hrange_r : Set.range (rB t) = ((P t.val).roots.toFinset : Set ℝ) := by
    ext z; simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset]
    rw [mem_roots hm.ne_zero]; exact (hrB_root t z).symm
  have hrange_s : Set.range s = ((P t.val).roots.toFinset : Set ℝ) := by
    ext z
    simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset, ← Multiset.mem_sort (· ≤ ·)]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ List.getElem_mem _, fun hz ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz; exact ⟨⟨j, by omega⟩, rfl⟩⟩
  exact congrFun (((hrB_mono t).range_inj_of_wellFoundedLT hs_mono).mp
    (hrange_r.trans hrange_s.symm)) k

private lemma hasDerivAt_homotopy_root_pos [Infinite ι] {x w₁ w₂ : ι → ℝ}
    (hx : Function.Injective x) (h₁ : HasDiscreteMoments x w₁) (h₂ : HasDiscreteMoments x w₂)
    (hratio : ∀ j k : ι, x j < x k → w₂ j / w₁ j < w₂ k / w₁ k)
    {n : ℕ} {rB : Set.Icc (0 : ℝ) 1 → Fin n → ℝ}
    (hrB_cont : ∀ k : Fin n, Continuous (fun t ↦ rB t k))
    (hrB_mono : ∀ t, StrictMono (rB t))
    (hrB_root : ∀ t z,
      (X ^ n + ∑ j : Fin n, C (((hankelMatrix ((1 - t.val) • discretePolyFunctional x w₁ h₁ +
          t.val • discretePolyFunctional x w₂ h₂) n)⁻¹ *ᵥ
        (fun k : Fin n ↦ -(((1 - t.val) • discretePolyFunctional x w₁ h₁ +
          t.val • discretePolyFunctional x w₂ h₂) (X ^ ((k : ℕ) + n))))) j) *
            X ^ (j : ℕ)).IsRoot z ↔
        ∃ k : Fin n, rB t k = z)
    (hrB_eq_sort : ∀ (t : Set.Icc (0 : ℝ) 1) (k : Fin n),
      ∃ hk : k.val < ((X ^ n + ∑ j : Fin n,
          C (((hankelMatrix ((1 - t.val) • discretePolyFunctional x w₁ h₁ +
            t.val • discretePolyFunctional x w₂ h₂) n)⁻¹ *ᵥ
          (fun m : Fin n ↦ -(((1 - t.val) • discretePolyFunctional x w₁ h₁ +
            t.val • discretePolyFunctional x w₂ h₂) (X ^ ((m : ℕ) + n))))) j) *
            X ^ (j : ℕ)).roots.sort (· ≤ ·)).length,
        rB t k = ((X ^ n + ∑ j : Fin n,
          C (((hankelMatrix ((1 - t.val) • discretePolyFunctional x w₁ h₁ +
            t.val • discretePolyFunctional x w₂ h₂) n)⁻¹ *ᵥ
          (fun m : Fin n ↦ -(((1 - t.val) • discretePolyFunctional x w₁ h₁ +
            t.val • discretePolyFunctional x w₂ h₂) (X ^ ((m : ℕ) + n))))) j) *
            X ^ (j : ℕ)).roots.sort (· ≤ ·))[k.val]'hk)
    (idx : Fin n) {t₀ : ℝ} (ht₀_int : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv (fun t : ℝ ↦ rB ⟨max 0 (min 1 t), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩ idx) t₀ := by
  classical
  let I₁ := discretePolyFunctional x w₁ h₁
  let I₂ := discretePolyFunctional x w₂ h₂
  let It : ℝ → ℝ[X] →ₗ[ℝ] ℝ := fun t ↦ (1 - t) • I₁ + t • I₂
  let c : ℝ → Fin n → ℝ :=
    fun t ↦ (hankelMatrix (It t) n)⁻¹ *ᵥ (fun k : Fin n ↦ -(It t) (X ^ ((k : ℕ) + n)))
  let P : ℝ → ℝ[X] := fun t ↦ X ^ n + ∑ j : Fin n, C (c t j) * X ^ (j : ℕ)
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let f : ℝ → ℝ := fun t ↦ rB (clamp t) idx
  have hf_eq : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), f t = rB ⟨t, ht⟩ idx := fun t ht ↦ by
    dsimp only [f, clamp]; congr 1; ext; simp [min_eq_right ht.2, max_eq_right ht.1]
  have hIt_eq : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : ℝ[X]),
      It t p = discretePolyFunctional x (fun k ↦ (1 - t) * w₁ k + t * w₂ k)
        (hasDiscreteMoments_convex h₁ h₂ ht) p := fun t ht p ↦ by
    rw [discretePolyFunctional_convex_eq h₁ h₂ ht p]; rfl
  have hIt_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ[X], p ≠ 0 → 0 < It t (p ^ 2) :=
    fun t ht p hp ↦ by
      rw [hIt_eq t ht]
      exact discretePolyFunctional_sq_pos hx (hasDiscreteMoments_convex h₁ h₂ ht) p hp
  have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht₀_int
  have hP0_all : (P t₀).Monic ∧ (P t₀).natDegree = n ∧ (P t₀).Splits ∧ (P t₀).roots.Nodup ∧
      (∀ Q : ℝ[X], Q.degree < n → It t₀ (P t₀ * Q) = 0) := by
    obtain ⟨hm, hd, ho, _⟩ := exists_unique_monic_orthogonal_via_hankel (hIt_pos t₀ ht₀) n
    obtain ⟨hs, hnd⟩ := splits_and_nodup_of_discrete_orthogonal hx
      (hasDiscreteMoments_convex h₁ h₂ ht₀) hd (fun Q hQ ↦ by rw [← hIt_eq t₀ ht₀]; exact ho Q hQ)
    exact ⟨hm, hd, hs, hnd, ho⟩
  obtain ⟨hm₀, hd₀, hs₀, hnd₀, ho₀⟩ := hP0_all
  set r₀ : ℝ := f t₀
  have hr₀_eq : r₀ = rB ⟨t₀, ht₀⟩ idx := hf_eq t₀ ht₀
  have hr₀_root : (P t₀).IsRoot r₀ := (hrB_root ⟨t₀, ht₀⟩ r₀).mpr ⟨idx, hr₀_eq.symm⟩
  have hder₀_ne : (P t₀).derivative.eval r₀ ≠ 0 := by
    have haev := ((nodup_roots_iff_of_splits hm₀.ne_zero hs₀).mp hnd₀).aeval_derivative_ne_zero
      (x := r₀) (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hr₀_root)
    rwa [aeval_def, Algebra.algebraMap_self, eval₂_id] at haev
  let c' : Fin n → ℝ := fun j ↦ deriv (fun t ↦ c t j) t₀
  have hc_has : ∀ j : Fin n, HasDerivAt (fun t ↦ c t j) (c' j) t₀ :=
    fun j ↦ (differentiableAt_homotopy_coeff hIt_pos j ht₀).hasDerivAt
  let Pdot : ℝ[X] := ∑ j : Fin n, C (c' j) * X ^ (j : ℕ)
  have hf_cont : Continuous f :=
    (hrB_cont idx).comp (Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _)
  have hf_has : HasDerivAt f (-Pdot.eval r₀ / (P t₀).derivative.eval r₀) t₀ :=
    hasDerivAt_root_of_family_eval_zero (c := fun j t ↦ c t j) (c' := fun j _ ↦ c' j) hc_has
      hf_cont.continuousAt (by
        filter_upwards [Ioo_mem_nhds ht₀_int.1 ht₀_int.2] with t ht
        have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
        rw [hf_eq t htI]; exact (hrB_root ⟨t, htI⟩ (rB ⟨t, htI⟩ idx)).mpr ⟨idx, rfl⟩) hder₀_ne
  let Q : ℝ[X] := P t₀ / (X - C r₀)
  have hPQ_fac : (X - C r₀) * Q = P t₀ := mul_div_eq_iff_isRoot.mpr hr₀_root
  have hP0_ne : P t₀ ≠ 0 := hm₀.ne_zero
  have hQne : Q ≠ 0 := right_ne_zero_of_mul (hPQ_fac.symm ▸ hP0_ne)
  have hQdeg : Q.degree < n := by
    have hnat : (P t₀).natDegree = (X - C r₀).natDegree + Q.natDegree := by
      rw [← hPQ_fac, natDegree_mul (X_sub_C_ne_zero r₀) hQne]
    rw [natDegree_X_sub_C, hd₀] at hnat
    rw [degree_eq_natDegree hQne]; exact_mod_cast (by omega : Q.natDegree < n)
  have hIt_PQ_deriv : HasDerivAt (fun t ↦ It t (P t * Q))
      (It t₀ (Pdot * Q) + (I₂ (P t₀ * Q) - I₁ (P t₀ * Q))) t₀ := by
    rw [show (fun t ↦ It t (P t * Q)) = fun t ↦
          It t (X ^ n * Q) + ∑ j : Fin n, c t j * It t (X ^ (j : ℕ) * Q) by
        ext t; dsimp only [P]; rw [add_mul, Finset.sum_mul, map_add, map_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show C (c t j) * X ^ (j : ℕ) * Q = c t j • (X ^ (j : ℕ) * Q) by
          rw [smul_eq_C_mul]; ring, map_smul, smul_eq_mul]]
    refine ((hasDerivAt_affine_functional I₁ I₂ (X ^ n * Q) t₀).fun_add
      (HasDerivAt.fun_sum fun j _ ↦
        (hc_has j).mul (hasDerivAt_affine_functional I₁ I₂ (X ^ (j : ℕ) * Q) t₀))).congr_deriv ?_
    have hPdotQ : It t₀ (Pdot * Q) = ∑ j : Fin n, c' j * It t₀ (X ^ (j : ℕ) * Q) := by
      dsimp only [Pdot]; rw [Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show C (c' j) * X ^ (j : ℕ) * Q = c' j • (X ^ (j : ℕ) * Q) by
          rw [smul_eq_C_mul]; ring, map_smul, smul_eq_mul]
    have hI21 : I₂ (P t₀ * Q) - I₁ (P t₀ * Q) = (I₂ (X ^ n * Q) - I₁ (X ^ n * Q)) +
        ∑ j : Fin n, c t₀ j * (I₂ (X ^ (j : ℕ) * Q) - I₁ (X ^ (j : ℕ) * Q)) := by
      dsimp only [P]; rw [add_mul, Finset.sum_mul, map_add, map_add, map_sum, map_sum]
      have hsub : (∑ j : Fin n, I₂ (C (c t₀ j) * X ^ (j : ℕ) * Q)) -
          (∑ j : Fin n, I₁ (C (c t₀ j) * X ^ (j : ℕ) * Q)) =
          ∑ j : Fin n, c t₀ j * (I₂ (X ^ (j : ℕ) * Q) - I₁ (X ^ (j : ℕ) * Q)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show C (c t₀ j) * X ^ (j : ℕ) * Q = c t₀ j • (X ^ (j : ℕ) * Q) by
          rw [smul_eq_C_mul]; ring, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      linarith
    rw [hPdotQ, hI21, Finset.sum_add_distrib]; ring
  have hsum_zero : It t₀ (Pdot * Q) + (I₂ (P t₀ * Q) - I₁ (P t₀ * Q)) = 0 :=
    hIt_PQ_deriv.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds ht₀_int.1 ht₀_int.2] with t ht
      exact (exists_unique_monic_orthogonal_via_hankel
        (hIt_pos t (Set.Ioo_subset_Icc_self ht)) n).2.2.1 Q hQdeg)
  let η : Fin n → ℝ := rB ⟨t₀, ht₀⟩
  have hη_inj : Function.Injective η := (hrB_mono ⟨t₀, ht₀⟩).injective
  have hP0_nodal : P t₀ = C (1 : ℝ) * Lagrange.nodal Finset.univ η := by
    have h1 := eq_C_leadingCoeff_mul_nodal_sort hs₀
    rw [hm₀.leadingCoeff] at h1
    have hlen : ((P t₀).roots.sort (· ≤ ·)).length = n := by
      rw [Multiset.length_sort, hs₀.natDegree_eq_card_roots.symm, hd₀]
    conv_lhs => rw [h1]
    rw [Lagrange.nodal, Lagrange.nodal]; congr 1
    refine Finset.prod_equiv (finCongr hlen) (fun _ ↦ by simp) fun j _ ↦ ?_
    obtain ⟨_, hj⟩ := hrB_eq_sort ⟨t₀, ht₀⟩ (finCongr hlen j)
    change X - C (((P t₀).roots.sort (· ≤ ·))[j.val]'j.isLt) =
      X - C (rB ⟨t₀, ht₀⟩ (finCongr hlen j))
    rw [hj]; rfl
  have hPdot_deg : Pdot.degree < (n : WithBot ℕ) :=
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦
      (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le (degree_X_pow_le _)).trans_lt
        (by rw [zero_add]; exact WithBot.coe_lt_coe.mpr j.isLt)))
  have hPQ_deg : (Pdot * Q).degree < 2 * n := by
    by_cases h0 : Pdot * Q = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe (2 * n)
    · have ⟨hp0, hq0⟩ := mul_ne_zero_iff.mp h0
      rw [degree_eq_natDegree hp0] at hPdot_deg; rw [degree_eq_natDegree hq0] at hQdeg
      rw [degree_mul, degree_eq_natDegree hp0, degree_eq_natDegree hq0, ← Nat.cast_add, two_mul,
        ← Nat.cast_add]
      exact_mod_cast Nat.add_lt_add (WithBot.coe_lt_coe.mp hPdot_deg) (WithBot.coe_lt_coe.mp hQdeg)
  have hQ_eval : ∀ j : Fin n, Q.eval (η j) = if j = idx then (P t₀).derivative.eval r₀ else 0 := by
    intro j
    have hQ_eq : Q = C ((P t₀).derivative.eval r₀) * christoffelBasisPoly η idx := by
      rw [christoffelBasisPoly_eq_C_inv_mul_div one_ne_zero hP0_nodal idx, ← mul_assoc, ← C_mul,
        show η idx = r₀ from hr₀_eq.symm, mul_inv_cancel₀ hder₀_ne, C_1, one_mul]
    rw [hQ_eq, eval_mul, eval_C]
    by_cases hj : j = idx
    · subst hj; rw [ite_eq_left rfl, eval_christoffelBasisPoly_self hη_inj j, mul_one]
    · rw [ite_eq_right hj, eval_christoffelBasisPoly_of_ne η hj, mul_zero]
  have hIt_quad : It t₀ (Pdot * Q) =
      christoffelNumber (It t₀) η idx * (Pdot.eval r₀ * (P t₀).derivative.eval r₀) := by
    rw [quadrature_exact_of_degree_lt_two_mul one_ne_zero hη_inj hP0_nodal ho₀ hPQ_deg,
      Finset.sum_eq_single idx]
    · rw [eval_mul, hQ_eval idx, ite_eq_left rfl, show η idx = r₀ from hr₀_eq.symm]
    · intro j _ hj; rw [eval_mul, hQ_eval j, ite_eq_right hj, mul_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ idx) hnot
  have hlam_pos : 0 < christoffelNumber (It t₀) η idx :=
    christoffelNumber_pos one_ne_zero hη_inj hP0_nodal ho₀ (hIt_pos t₀ ht₀) idx
  have hdiff_pos : 0 < I₂ (P t₀ * Q) - I₁ (P t₀ * Q) :=
    discrete_markov_diff_functional_pos hx h₁ h₂ hratio ht₀ hd₀
      (fun R hR ↦ by rw [← hIt_eq t₀ ht₀]; exact ho₀ R hR) ((mem_roots hm₀.ne_zero).mpr hr₀_root)
  change 0 < deriv f t₀
  rw [hf_has.deriv, show -Pdot.eval r₀ / (P t₀).derivative.eval r₀ =
      -(Pdot.eval r₀ * (P t₀).derivative.eval r₀) / ((P t₀).derivative.eval r₀) ^ 2 by
    field_simp [hder₀_ne]]
  exact div_pos (by nlinarith) (sq_pos_of_ne_zero hder₀_ne)

/-- **Markov's Monotonicity Theorem (increasing ratio)**: if `w₁, w₂` are strictly positive discrete
weights on an infinite injective node set `x : ι → ℝ` with all moments finite, and `w₂ / w₁` is
strictly increasing along `x`, then every ordered root of the degree-`n` orthogonal polynomial for
`w₁` is strictly less than the corresponding ordered root for `w₂`. -/
theorem discrete_markov_root_strictMono [Infinite ι] {x w₁ w₂ : ι → ℝ}
    (hx : Function.Injective x) (h₁ : HasDiscreteMoments x w₁) (h₂ : HasDiscreteMoments x w₂)
    (hratio : ∀ j k : ι, x j < x k → w₂ j / w₁ j < w₂ k / w₁ k)
    {n : ℕ} {P₁ P₂ : ℝ[X]} (hdeg₁ : P₁.natDegree = n) (hdeg₂ : P₂.natDegree = n)
    (horth₁ : ∀ Q : ℝ[X], Q.degree < n → discretePolyFunctional x w₁ h₁ (P₁ * Q) = 0)
    (horth₂ : ∀ Q : ℝ[X], Q.degree < n → discretePolyFunctional x w₂ h₂ (P₂ * Q) = 0)
    {i : ℕ} (hi₁ : i < (P₁.roots.sort (· ≤ ·)).length)
    (hi₂ : i < (P₂.roots.sort (· ≤ ·)).length) :
    (P₁.roots.sort (· ≤ ·))[i]'hi₁ < (P₂.roots.sort (· ≤ ·))[i]'hi₂ := by
  classical
  let I₁ := discretePolyFunctional x w₁ h₁
  let I₂ := discretePolyFunctional x w₂ h₂
  let It : ℝ → ℝ[X] →ₗ[ℝ] ℝ := fun t ↦ (1 - t) • I₁ + t • I₂
  let c : ℝ → Fin n → ℝ :=
    fun t ↦ (hankelMatrix (It t) n)⁻¹ *ᵥ (fun k : Fin n ↦ -(It t) (X ^ ((k : ℕ) + n)))
  let P : ℝ → ℝ[X] := fun t ↦ X ^ n + ∑ j : Fin n, C (c t j) * X ^ (j : ℕ)
  obtain ⟨rB, hrB_cont, hrB_mono, hrB_root, hrB_eq_sort⟩ :=
    exists_ordered_homotopy_roots hx h₁ h₂ n
  have hP0_roots : (P 0).roots = P₁.roots := by
    have hP1_ne : P₁ ≠ 0 := fun h0 ↦ by subst h0; simp at hi₁
    have hIt0 : It 0 = I₁ := by ext p; simp [It]
    have hpos0 : ∀ p : ℝ[X], p ≠ 0 → 0 < It 0 (p ^ 2) := fun p hp ↦ by
      rw [hIt0]; exact discretePolyFunctional_sq_pos hx h₁ p hp
    have huniq := (exists_unique_monic_orthogonal_via_hankel hpos0 n).2.2.2
    let Q₁ := C P₁.leadingCoeff⁻¹ * P₁
    have hQ1_eq : Q₁ = P 0 := huniq Q₁
      (by rw [Monic, leadingCoeff_mul, leadingCoeff_C,
        inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hP1_ne)])
      (by rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hP1_ne)), hdeg₁])
      (fun Q hQ ↦ by
        rw [hIt0, show Q₁ * Q = P₁.leadingCoeff⁻¹ • (P₁ * Q) by
          dsimp only [Q₁]; rw [smul_eq_C_mul]; ring, map_smul, horth₁ Q hQ, smul_zero])
    rw [← hQ1_eq]; exact roots_C_mul P₁ (inv_ne_zero (leadingCoeff_ne_zero.mpr hP1_ne))
  have hP1_roots : (P 1).roots = P₂.roots := by
    have hP2_ne : P₂ ≠ 0 := fun h0 ↦ by subst h0; simp at hi₂
    have hIt1 : It 1 = I₂ := by ext p; simp [It]
    have hpos1 : ∀ p : ℝ[X], p ≠ 0 → 0 < It 1 (p ^ 2) := fun p hp ↦ by
      rw [hIt1]; exact discretePolyFunctional_sq_pos hx h₂ p hp
    have huniq := (exists_unique_monic_orthogonal_via_hankel hpos1 n).2.2.2
    let Q₂ := C P₂.leadingCoeff⁻¹ * P₂
    have hQ2_eq : Q₂ = P 1 := huniq Q₂
      (by rw [Monic, leadingCoeff_mul, leadingCoeff_C,
        inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hP2_ne)])
      (by rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hP2_ne)), hdeg₂])
      (fun Q hQ ↦ by
        rw [hIt1, show Q₂ * Q = P₂.leadingCoeff⁻¹ • (P₂ * Q) by
          dsimp only [Q₂]; rw [smul_eq_C_mul]; ring, map_smul, horth₂ Q hQ, smul_zero])
    rw [← hQ2_eq]; exact roots_C_mul P₂ (inv_ne_zero (leadingCoeff_ne_zero.mpr hP2_ne))
  have hi_lt_n : i < n := by
    have h1 := splits_and_nodup_of_discrete_orthogonal hx h₁ hdeg₁ horth₁
    rw [Multiset.length_sort, h1.1.natDegree_eq_card_roots.symm, hdeg₁] at hi₁; exact hi₁
  let idx : Fin n := ⟨i, hi_lt_n⟩
  let f : ℝ → ℝ := fun t ↦ rB ⟨max 0 (min 1 t), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩ idx
  have hf_eq : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), f t = rB ⟨t, ht⟩ idx := fun t ht ↦ by
    dsimp only [f]; congr 1; ext; simp [min_eq_right ht.2, max_eq_right ht.1]
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    ((hrB_cont idx).comp (Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _)).continuousOn
  have hlt : f 0 < f 1 := strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf_cont
    (fun t₀ ht₀ ↦ hasDerivAt_homotopy_root_pos hx h₁ h₂ hratio hrB_cont hrB_mono hrB_root
      hrB_eq_sort idx (by rwa [interior_Icc] at ht₀))
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  obtain ⟨hk0, h0_eq⟩ := hrB_eq_sort ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ idx
  obtain ⟨hk1, h1_eq⟩ := hrB_eq_sort ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ idx
  rw [hf_eq 0 (Set.left_mem_Icc.mpr zero_le_one), hf_eq 1 (Set.right_mem_Icc.mpr zero_le_one),
    h0_eq, h1_eq] at hlt
  have hlt0 : ((P 0).roots.sort (· ≤ ·))[i]'hk0 = (P₁.roots.sort (· ≤ ·))[i]'hi₁ := by
    congr 1; exact congrArg (fun s ↦ s.sort (· ≤ ·)) hP0_roots
  have hlt1 : ((P 1).roots.sort (· ≤ ·))[i]'hk1 = (P₂.roots.sort (· ≤ ·))[i]'hi₂ := by
    congr 1; exact congrArg (fun s ↦ s.sort (· ≤ ·)) hP1_roots
  exact hlt0 ▸ hlt1 ▸ hlt

/-- **Markov's Monotonicity Theorem (decreasing ratio)**: if `w₁, w₂` are strictly positive discrete
weights on an infinite injective node set `x : ι → ℝ` with all moments finite, and `w₂ / w₁` is
strictly decreasing along `x`, then every ordered root of the degree-`n` orthogonal polynomial for
`w₂` is strictly less than the corresponding ordered root for `w₁`. -/
theorem discrete_markov_root_strictAnti [Infinite ι] {x w₁ w₂ : ι → ℝ}
    (hx : Function.Injective x) (h₁ : HasDiscreteMoments x w₁) (h₂ : HasDiscreteMoments x w₂)
    (hratio : ∀ j k : ι, x j < x k → w₂ k / w₁ k < w₂ j / w₁ j)
    {n : ℕ} {P₁ P₂ : ℝ[X]} (hdeg₁ : P₁.natDegree = n) (hdeg₂ : P₂.natDegree = n)
    (horth₁ : ∀ Q : ℝ[X], Q.degree < n → discretePolyFunctional x w₁ h₁ (P₁ * Q) = 0)
    (horth₂ : ∀ Q : ℝ[X], Q.degree < n → discretePolyFunctional x w₂ h₂ (P₂ * Q) = 0)
    {i : ℕ} (hi₁ : i < (P₁.roots.sort (· ≤ ·)).length)
    (hi₂ : i < (P₂.roots.sort (· ≤ ·)).length) :
    (P₂.roots.sort (· ≤ ·))[i]'hi₂ < (P₁.roots.sort (· ≤ ·))[i]'hi₁ := by
  refine discrete_markov_root_strictMono hx h₂ h₁ (fun j k hjk ↦ ?_) hdeg₂ hdeg₁ horth₂ horth₁
    hi₂ hi₁
  have h := (div_lt_div_iff₀ (h₁.1 k) (h₁.1 j)).mp (hratio j k hjk)
  rw [div_lt_div_iff₀ (h₂.1 j) (h₂.1 k)]; linarith

end MarkovMonotonicity

/-! ### Section 5: Concrete Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

private lemma geom_witness_node_injective : Function.Injective (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
  (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).injective

/-- Positive non-vacuity witness for `HasDiscreteMoments` on `ℕ`: for any `r ∈ (0, 1)`, the
geometric weight `w k = r ^ k` at nodes `x k = (1 / 2) ^ k` has all discrete moments finite. -/
theorem hasDiscreteMoments_geom_witness {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDiscreteMoments (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (fun k : ℕ ↦ r ^ k) := by
  refine ⟨fun k ↦ pow_pos hr0 k, fun m ↦ ?_⟩
  rw [show (fun k : ℕ ↦ r ^ k * |(1 / 2 : ℝ) ^ k| ^ m) = fun k : ℕ ↦ (r * (1 / 2 : ℝ) ^ m) ^ k by
    ext k; rw [abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k), ← pow_mul, mul_comm k m,
      pow_mul, mul_pow]]
  refine summable_geometric_of_abs_lt_one ?_
  rw [abs_of_pos (mul_pos hr0 (pow_pos (by norm_num) m))]
  nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := m)]

/-- Positive joint non-vacuity witness for `discrete_markov_root_strictAnti` on `ℕ` with
`x k = (1/2)^k`, `w₁ k = (1/4)^k`, `w₂ k = (1/2)^k`: `w₂ k / w₁ k = 2^k` strictly decreases as
`x k = 2^{-k}` increases, and the unique degree-1 orthogonal roots satisfy `2/3 < 6/7`. -/
theorem discrete_markov_geom_witness_strictAnti :
    let P₁ : ℝ[X] := X - C (6 / 7 : ℝ)
    let P₂ : ℝ[X] := X - C (2 / 3 : ℝ)
    (P₂.roots.sort (· ≤ ·))[0]'(by simp [P₂]) < (P₁.roots.sort (· ≤ ·))[0]'(by simp [P₁]) := by
  intro P₁ P₂
  let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let w₁ : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ k
  let w₂ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have h₁ : HasDiscreteMoments x w₁ := hasDiscreteMoments_geom_witness (by norm_num) (by norm_num)
  have h₂ : HasDiscreteMoments x w₂ := hasDiscreteMoments_geom_witness (by norm_num) (by norm_num)
  have hratio : ∀ j k : ℕ, x j < x k → w₂ k / w₁ k < w₂ j / w₁ j := fun j k hjk ↦ by
    have hkj : k < j :=
      (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).lt_iff_gt.mp hjk
    have hval : ∀ m : ℕ, w₂ m / w₁ m = (2 : ℝ) ^ m := fun m ↦ by
      dsimp only [w₁, w₂]; rw [← div_pow, show (1 / 2 : ℝ) / (1 / 4 : ℝ) = 2 by norm_num]
    rw [hval k, hval j]; exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hkj
  have horth_deg1 : ∀ (w : ℕ → ℝ) (hw : HasDiscreteMoments x w) (r : ℝ),
      discretePolyFunctional x w hw (X - C r) = 0 →
      ∀ Q : ℝ[X], Q.degree < 1 → discretePolyFunctional x w hw ((X - C r) * Q) = 0 := by
    intro w hw r h0 Q hQ
    have hQeq : Q = C (Q.coeff 0) := eq_C_of_degree_le_zero (by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · rw [degree_eq_natDegree hQ0] at hQ ⊢
        exact_mod_cast (Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hQ)).le)
    rw [hQeq, show (X - C r) * C (Q.coeff 0) = Q.coeff 0 • (X - C r) by rw [smul_eq_C_mul]; ring,
      map_smul, h0, smul_zero]
  have h1_val : discretePolyFunctional x w₁ h₁ P₁ = 0 := by
    rw [discretePolyFunctional_apply,
      show (fun k : ℕ ↦ w₁ k * P₁.eval (x k)) =
          fun k : ℕ ↦ (1 / 8 : ℝ) ^ k - (6 / 7 : ℝ) * (1 / 4 : ℝ) ^ k by
        ext k; dsimp only [x, w₁, P₁]; simp only [eval_sub, eval_X, eval_C]
        rw [mul_sub, ← mul_pow, show (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 by norm_num]; ring,
      (summable_geometric_of_abs_lt_one (by norm_num)).tsum_sub
        ((summable_geometric_of_abs_lt_one (by norm_num)).mul_left _),
      tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num),
      tsum_geometric_of_abs_lt_one (by norm_num)]
    norm_num
  have h2_val : discretePolyFunctional x w₂ h₂ P₂ = 0 := by
    rw [discretePolyFunctional_apply,
      show (fun k : ℕ ↦ w₂ k * P₂.eval (x k)) =
          fun k : ℕ ↦ (1 / 4 : ℝ) ^ k - (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ k by
        ext k; dsimp only [x, w₂, P₂]; simp only [eval_sub, eval_X, eval_C]
        rw [mul_sub, ← mul_pow, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]; ring,
      (summable_geometric_of_abs_lt_one (by norm_num)).tsum_sub
        ((summable_geometric_of_abs_lt_one (by norm_num)).mul_left _),
      tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num),
      tsum_geometric_of_abs_lt_one (by norm_num)]
    norm_num
  exact discrete_markov_root_strictAnti geom_witness_node_injective h₁ h₂ hratio
    (natDegree_X_sub_C _) (natDegree_X_sub_C _)
    (horth_deg1 w₁ h₁ (6 / 7) h1_val) (horth_deg1 w₂ h₂ (2 / 3) h2_val) (by simp) (by simp)

/-- Negative non-vacuity witness showing the necessity of the monotonicity direction in
`discrete_markov_root_strictMono`: for the same geometric pair `(w₁, w₂)` with strictly decreasing
ratio `w₂ / w₁`, the forward inequality `(P₁.roots.sort (· ≤ ·))[0] < (P₂.roots.sort (· ≤ ·))[0]`
fails. -/
theorem not_discrete_markov_geom_witness_lt :
    let P₁ : ℝ[X] := X - C (6 / 7 : ℝ)
    let P₂ : ℝ[X] := X - C (2 / 3 : ℝ)
    ¬ ((P₁.roots.sort (· ≤ ·))[0]'(by simp [P₁]) < (P₂.roots.sort (· ≤ ·))[0]'(by simp [P₂])) := by
  intro P₁ P₂ hlt
  exact lt_asymm hlt discrete_markov_geom_witness_strictAnti

end Witnesses

end Polynomial
