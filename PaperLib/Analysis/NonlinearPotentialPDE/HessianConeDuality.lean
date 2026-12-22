/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.HessianGardingCone

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Newton–Maclaurin Inequalities, Positivity of $T_{k-1}$, Trudinger's Bound, and Conic Duality

Under standard Lean axioms, spectral, differential, and conic-duality properties of the
$k$-Hessian invariants
$S_k(A)$ and Newton transformations $T_m(A)$ on the Gårding cones $\Gamma_k$ and
$\overline{\Gamma}_k$:

* Rolle's theorem for real-rooted polynomials, **Newton's inequalities**, **Maclaurin's
  inequalities**, and characterization $\Gamma_k = \{A \in \overline{\Gamma}_k : S_k(A) > 0\}$.
* Spectral formula for $T_m(A)$, the **deletion lemma**, strict positive definiteness of
  $T_{k-1}(A)$ on $\Gamma_k$ and positive semidefiniteness on $\overline{\Gamma}_k$.
* **Linearized Gårding inequality**
  $\mathrm{tr}(T_{k-1}(A) B) \ge k S_k(A)^{(k-1)/k} S_k(B)^{1/k}$ on
  $\Gamma_k \times \overline{\Gamma}_k$.
* **Trudinger's diagonal bound**: for $A \in \overline{\Gamma}_k$ and any unit vector $v$ with
  $v^\top A v \le 0$, $v^\top T_{k-1}(A) v \ge \frac{1}{N-k+1} \mathrm{tr}(T_{k-1}(A))$.
* **Conic duality of $\overline{\Gamma}_k$** via Hahn–Banach separation:
  $A \in \overline{\Gamma}_k \iff \forall B \in \Gamma_k^* \cap \mathrm{SPD}_N,\
  \mathrm{tr}(B A) \ge 0$.
-/

public section

noncomputable section

open Filter Finset Matrix Metric Polynomial Set Topology
open scoped Matrix RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Rolle's Theorem, Newton–Maclaurin Inequalities, and Cone Characterization -/

section NewtonMaclaurin

private lemma coeff_finset_sum_poly_d {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma isHermitian_iff_transpose_eq_d {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} :
    A.IsHermitian ↔ Aᵀ = A := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma continuous_finset_sum_d {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_eval_poly_real (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) := by
  have hfun : (fun x : ℝ ↦ p.eval x) =
      fun x ↦ ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * x ^ j := by
    funext x; rw [Polynomial.eval_eq_sum_range]
  rw [hfun]
  exact continuous_finset_sum_d _ _ fun j _ ↦ continuous_const.mul (continuous_pow j)

/-- If a nonzero real polynomial splits over $\mathbb{R}$, its derivative also splits over
$\mathbb{R}$. -/
private lemma splits_derivative_real {p : ℝ[X]} (hdeg : 1 ≤ p.natDegree)
    (hsplit : p.roots.card = p.natDegree) :
    p.derivative.roots.card = p.derivative.natDegree := by
  have hpne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hderiv_deg : p.derivative.natDegree = p.natDegree - 1 := by
    have hle := Polynomial.natDegree_derivative_le p
    have hne : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpne)
        (by exact_mod_cast Nat.succ_ne_zero (p.natDegree - 1))
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)
  have hdne : p.derivative ≠ 0 := by
    intro h0
    have hcoeff : p.derivative.coeff (p.natDegree - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg] at hcoeff
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpne)
      (by exact_mod_cast Nat.succ_ne_zero (p.natDegree - 1)) hcoeff
  refine le_antisymm (Polynomial.card_roots' p.derivative) ?_
  let S : Finset ℝ := p.roots.toFinset
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  have hL_len : L.length = S.card := S.length_sort (· ≤ ·)
  have hS_ne : S.Nonempty := by
    have hcard_pos : 0 < p.roots.card := by omega
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
    exact ⟨r, Multiset.mem_toFinset.mpr hr⟩
  have hL_pos : 1 ≤ L.length := by rw [hL_len]; exact Finset.one_le_card.mpr hS_ne
  have hrolle : ∀ i : Fin (L.length - 1),
      ∃ c : ℝ, L[i.val] < c ∧ c < L[i.val + 1] ∧ p.derivative.eval c = 0 := by
    intro i
    have hi1 : i.val < L.length := by omega
    have hi2 : i.val + 1 < L.length := by omega
    have hlt : L[i.val] < L[i.val + 1] :=
      List.pairwise_iff_getElem.mp hL_lt i.val (i.val + 1) hi1 hi2 (by omega)
    have hm1 : L[i.val] ∈ p.roots :=
      Multiset.mem_toFinset.mp ((S.mem_sort (· ≤ ·)).mp (List.getElem_mem hi1))
    have hm2 : L[i.val + 1] ∈ p.roots :=
      Multiset.mem_toFinset.mp ((S.mem_sort (· ≤ ·)).mp (List.getElem_mem hi2))
    have he1 : p.eval L[i.val] = 0 := (Polynomial.mem_roots hpne).mp hm1
    have he2 : p.eval L[i.val + 1] = 0 := (Polynomial.mem_roots hpne).mp hm2
    obtain ⟨c, ⟨hc1, hc2⟩, hcd⟩ :=
      exists_deriv_eq_zero hlt (continuous_eval_poly_real p).continuousOn (he1.trans he2.symm)
    exact ⟨c, hc1, hc2, (Polynomial.hasDerivAt p c).deriv.symm.trans hcd⟩
  choose c hc_lo hc_hi hc_root using hrolle
  let Cset : Finset ℝ := Finset.univ.image c
  have hL_mono : ∀ a b (ha : a < L.length) (hb : b < L.length), a ≤ b → L[a] ≤ L[b] :=
    fun a b ha hb hab ↦ (eq_or_lt_of_le hab).elim (fun h ↦ by subst h; exact le_rfl)
      fun hlt ↦ (List.pairwise_iff_getElem.mp hL_lt a b ha hb hlt).le
  have hc_inj : Function.Injective c := by
    intro i j hij; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hL_mono (i.val + 1) j.val (by omega) (by omega) hlt; linarith [hc_hi i, hc_lo j, hij]
    · have := hL_mono (j.val + 1) i.val (by omega) (by omega) hgt; linarith [hc_hi j, hc_lo i, hij]
  have hC_card : Cset.card = L.length - 1 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint S Cset := by
    rw [Finset.disjoint_left]; intro x hxS hxC
    rcases Finset.mem_image.mp hxC with ⟨i, _, rfl⟩
    rcases List.getElem_of_mem ((S.mem_sort (· ≤ ·)).mpr hxS) with ⟨j, hj, hjeq⟩
    by_cases hji : j ≤ i.val
    · have := hL_mono j i.val hj (by omega) hji; linarith [hc_lo i, hjeq]
    · have := hL_mono (i.val + 1) j (by omega) hj (by omega); linarith [hc_hi i, hjeq]
  have hmult_S : ∀ r ∈ S, p.roots.count r - 1 ≤ p.derivative.roots.count r := fun r _ ↦ by
    rw [Polynomial.count_roots, Polynomial.count_roots]
    exact Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity p r
  have hmult_C : ∀ x ∈ Cset, 1 ≤ p.derivative.roots.count x := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Polynomial.count_roots]; exact (Polynomial.rootMultiplicity_pos hdne).mpr (hc_root i)
  have hsum_le : ∑ x ∈ S ∪ Cset, p.derivative.roots.count x ≤ p.derivative.roots.card := by
    calc ∑ x ∈ S ∪ Cset, p.derivative.roots.count x
        ≤ ∑ x ∈ p.derivative.roots.toFinset ∪ (S ∪ Cset), p.derivative.roots.count x :=
          Finset.sum_le_sum_of_subset Finset.subset_union_right
      _ = ∑ x ∈ p.derivative.roots.toFinset, p.derivative.roots.count x :=
          (Finset.sum_subset Finset.subset_union_left fun x _ hx ↦
            Multiset.count_eq_zero.mpr fun h ↦ hx (Multiset.mem_toFinset.mpr h)).symm
      _ = p.derivative.roots.card := Multiset.toFinset_sum_count_eq p.derivative.roots
  have hsum_S : ∑ r ∈ S, (p.roots.count r - 1) = p.roots.card - S.card := by
    have h1 : ∀ r ∈ S, 1 ≤ p.roots.count r := fun r hr ↦
      Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hr)
    have hadd : (∑ r ∈ S, (p.roots.count r - 1)) + S.card = p.roots.card := by
      rw [show S.card = ∑ _r ∈ S, 1 by simp, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel (h1 r hr)).trans
        (Multiset.toFinset_sum_count_eq p.roots)
    omega
  rw [Finset.sum_union hdisj] at hsum_le
  have hge1 : p.roots.card - S.card ≤ ∑ r ∈ S, p.derivative.roots.count r :=
    hsum_S ▸ Finset.sum_le_sum hmult_S
  have hge2 : Cset.card ≤ ∑ x ∈ Cset, p.derivative.roots.count x := by
    simpa using Finset.sum_le_sum hmult_C
  have hScard_le : S.card ≤ p.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq p.roots]
    simpa using Finset.sum_le_sum fun r (hr : r ∈ S) ↦
      Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hr)
  omega

/-- Newton's inequality for coefficients of any real-rooted polynomial of degree $d \ge 2$. -/
private lemma newton_ineq_poly : ∀ (m : ℕ), 1 ≤ m → ∀ (d : ℕ), m < d →
    ∀ (p : ℝ[X]), p.natDegree = d → p.roots.card = d →
      (p.coeff (m - 1) / (Nat.choose d (m - 1) : ℝ)) *
        (p.coeff (m + 1) / (Nat.choose d (m + 1) : ℝ)) ≤
        (p.coeff m / (Nat.choose d m : ℝ)) ^ 2 := by
  intro m hm1
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · intro d hd p hdeg hcard
      have hpne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
      by_cases h0 : (0 : ℝ) ∈ p.roots
      · have hp0 : p.coeff 0 = 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]; exact (Polynomial.mem_roots hpne).mp h0
        simp only [Nat.sub_self, hp0, zero_div, zero_mul]; exact sq_nonneg _
      · let L : List ℝ := p.roots.toList
        have hLlen : L.length = d := by simp [L, hcard]
        let r : Fin d → ℝ := fun i ↦ L.get (i.cast hLlen.symm)
        have hr_ne : ∀ i : Fin d, r i ≠ 0 := fun i hi ↦
          h0 (hi ▸ Multiset.mem_toList.mp (List.get_mem _ _))
        let y : Fin d → ℝ := fun i ↦ (r i)⁻¹
        have hsplit : p = C p.leadingCoeff * ∏ i : Fin d, (X - C (r i)) := by
          have hs : p = C p.leadingCoeff * (p.roots.map fun a ↦ X - C a).prod :=
            (Polynomial.splits_iff_card_roots.mpr (by rw [hcard, hdeg])).eq_prod_roots
          conv_lhs => rw [hs]
          congr 1
          have h1 : p.roots = (L : Multiset ℝ) := (Multiset.coe_toList p.roots).symm
          rw [h1, Multiset.map_coe, Multiset.prod_coe]
          have hlist : L.map (fun a ↦ X - C a) = List.ofFn (fun i : Fin d ↦ X - C (r i)) :=
            List.ext_get (by simp [hLlen]) fun i _ _ ↦ by simp [r, List.get_eq_getElem]
          rw [hlist, List.prod_ofFn]
        let P : ℝ := ∏ i : Fin d, (-r i)
        have hfact : ∏ i : Fin d, (X - C (r i)) =
            C P * ∏ i : Fin d, (C (1 : ℝ) - C (y i) * X) := by
          rw [show C P = ∏ i : Fin d, C (-r i) from map_prod C _ _, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have h1 : (-r i) * y i = -1 := by simp [y, hr_ne i]
          calc X - C (r i) = C (-r i) * (1 - C (y i) * X) := by
                rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, h1, map_neg, map_neg, map_one]; ring
            _ = C (-r i) * (C 1 - C (y i) * X) := by simp
        have hexp : ∏ i : Fin d, (C (1 : ℝ) - C (y i) * X) =
            ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
              C ((-1 : ℝ) ^ S.card * S.prod y) * X ^ S.card := by
          simp_rw [show ∀ i : Fin d, (C (1 : ℝ) - C (y i) * X) = C (-y i) * X + 1 from
            fun i ↦ by simp only [map_neg, map_one]; ring]
          rw [Finset.prod_add]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          simp only [Finset.prod_const_one, mul_one]
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod C, Finset.prod_neg]
        have hQ_coeff : ∀ j : ℕ, (∏ i : Fin d, (C (1 : ℝ) - C (y i) * X)).coeff j =
            (-1 : ℝ) ^ j * (Finset.univ.powersetCard j).sum (fun S ↦ S.prod y) := fun j ↦ by
          rw [hexp, coeff_finset_sum_poly_d]
          have hsub : (Finset.univ : Finset (Fin d)).powersetCard j ⊆ Finset.univ.powerset :=
            fun S _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ S)
          rw [← Finset.sum_subset hsub]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              (Finset.mem_powersetCard.mp hS).2, ↓reduceIte, mul_one]
          · intro S _ hnot
            have hne : S.card ≠ j := fun hc ↦
              hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hc⟩)
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            split_ifs with h
            · omega
            · simp
        have hp_coeff : ∀ j : ℕ, p.coeff j =
            p.leadingCoeff * P * ((-1 : ℝ) ^ j *
              (Finset.univ.powersetCard j).sum (fun S ↦ S.prod y)) := fun j ↦ by
          conv_lhs => rw [hsplit, hfact]
          rw [← mul_assoc, ← C_mul, Polynomial.coeff_C_mul, hQ_coeff j]
        have hc0 : (Finset.univ.powersetCard 0).sum (fun S : Finset (Fin d) ↦ S.prod y) = 1 := by
          simp
        have hc1 : (Finset.univ.powersetCard 1).sum (fun S : Finset (Fin d) ↦ S.prod y) =
            ∑ i : Fin d, y i := by
          rw [Finset.powersetCard_one, Finset.sum_map]; simp
        have hc2 : 2 * (Finset.univ.powersetCard 2).sum (fun S : Finset (Fin d) ↦ S.prod y) =
            (∑ i : Fin d, y i) ^ 2 - ∑ i : Fin d, (y i) ^ 2 := by
          have hsq : (∑ i : Fin d, y i) ^ 2 = (∑ i : Fin d, (y i) ^ 2) +
              ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, y i * y j := by
            rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
          have hpair : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, y i * y j =
              2 * (Finset.univ.powersetCard 2).sum (fun S : Finset (Fin d) ↦ S.prod y) := by
            have hord : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, y i * y j =
                2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), y i * y j := by
              have hsplit_i : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, y i * y j =
                  (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), y i * y j) +
                  (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), y i * y j) := fun i ↦ by
                rw [← Finset.sum_union
                  (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ lt_asymm h1 h2)]
                refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                  Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt.trans or_comm
              simp_rw [hsplit_i, Finset.sum_add_distrib]
              have hswap :
                  ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), y i * y j =
                  ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), y i * y j := by
                simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                split_ifs <;> ring
              rw [hswap, two_mul]
            rw [hord]; congr 1
            have hbi : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d ↦
                p.1 < p.2), y p.1 * y p.2 =
                (Finset.univ.powersetCard 2).sum (fun S : Finset (Fin d) ↦ S.prod y) := by
              refine Finset.sum_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin d))) ?_ ?_ ?_ ?_
              · intro p hp
                exact Finset.mem_powersetCard.mpr
                  ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
                have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
                have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := heq ▸ by simp
                have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := heq ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
                ext <;> rcases hm1 with h | h <;> rcases hm2 with h' | h' <;> omega
              · intro S hS
                obtain ⟨a, b, hab, rfl⟩ :=
                  Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
                rcases lt_or_gt_of_ne hab with hlt | hgt
                · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
                · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
                    Finset.pair_comm b a⟩
              · intro p hp
                rw [Finset.prod_pair (Finset.mem_filter.mp hp).2.ne]
            rw [← hbi, Finset.sum_filter, Finset.sum_product]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
          linarith
        have hcs : (∑ i : Fin d, y i) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (y i) ^ 2 := by
          have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (y i - y j) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hexp_cs : ∑ i : Fin d, ∑ j : Fin d, (y i - y j) ^ 2 =
              2 * (d : ℝ) * (∑ i : Fin d, (y i) ^ 2) - 2 * (∑ i : Fin d, y i) ^ 2 := by
            have h1 : ∀ i j : Fin d,
                (y i - y j) ^ 2 = (y i) ^ 2 - 2 * (y i * y j) + (y j) ^ 2 := fun i j ↦ by ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
              ← Finset.sum_mul]
            ring
          linarith
        have hch2 : (Nat.choose d 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right]
          have hd1 : 1 ≤ d := by omega
          have heven : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
          rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_one]
          norm_num
        rw [Nat.sub_self, hp_coeff 0, hp_coeff 1, hp_coeff 2, hc0, hc1]
        simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, div_one, pow_zero, mul_one,
          Nat.choose_one_right, pow_one, neg_one_mul, neg_one_sq, one_mul, hch2]
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
          linarith
        set C0 : ℝ := p.leadingCoeff * P
        set S1 : ℝ := ∑ i : Fin d, y i
        set S2 : ℝ := (Finset.univ.powersetCard 2).sum (fun S ↦ S.prod y)
        have hS2_le : 2 * S2 ≤ ((d : ℝ) - 1) / (d : ℝ) * S1 ^ 2 := by
          have h1 : (1 / (d : ℝ)) * S1 ^ 2 ≤ ∑ i : Fin d, (y i) ^ 2 := by
            rw [one_div, inv_mul_le_iff₀ hd_pos]; exact hcs
          have h3 : S1 ^ 2 - (1 / (d : ℝ)) * S1 ^ 2 = ((d : ℝ) - 1) / (d : ℝ) * S1 ^ 2 := by
            field_simp [hd_pos.ne']
          linarith [hc2]
        have hgoal :
            C0 ^ 2 * (S2 / ((d : ℝ) * ((d : ℝ) - 1) / 2)) ≤ C0 ^ 2 * (S1 / d) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C0)
          rw [div_div_eq_mul_div, mul_comm S2 2, div_le_iff₀ (mul_pos hd_pos hd1_pos)]
          calc 2 * S2 ≤ ((d : ℝ) - 1) / (d : ℝ) * S1 ^ 2 := hS2_le
            _ = (S1 / d) ^ 2 * (d * (d - 1)) := by field_simp [hd_pos.ne']
        have hL : C0 * (C0 * S2 / (d * (d - 1) / 2)) =
            C0 ^ 2 * (S2 / (d * (d - 1) / 2)) := by ring
        have hR : (C0 * -S1 / d) ^ 2 = C0 ^ 2 * (S1 / d) ^ 2 := by ring
        linarith
    · intro d hd p hdeg hcard
      have hd1 : 1 ≤ d := by omega
      have hderiv_deg : p.derivative.natDegree = d - 1 := by
        have hle := Polynomial.natDegree_derivative_le p
        have hpne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
        have hne : p.derivative.coeff (d - 1) ≠ 0 := by
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd1, ← hdeg]
          exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpne)
            (by exact_mod_cast Nat.succ_ne_zero (d - 1))
        rw [hdeg] at hle
        exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)
      have hderiv_card : p.derivative.roots.card = d - 1 := by
        rw [splits_derivative_real (by omega) (by rw [hcard, hdeg]), hderiv_deg]
      have hstep := ih hm_pos (d - 1) (by omega) p.derivative hderiv_deg hderiv_card
      have hscale : ∀ k : ℕ, 1 ≤ k → k ≤ d →
          p.derivative.coeff (k - 1) / (Nat.choose (d - 1) (k - 1) : ℝ) =
            (d : ℝ) * (p.coeff k / (Nat.choose d k : ℝ)) := by
        intro k hk1 hkd
        have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hk1
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hk1, hk_cast]
        have hch : k * Nat.choose d k = d * Nat.choose (d - 1) (k - 1) := by
          have h := Nat.add_one_mul_choose_eq (d - 1) (k - 1)
          rw [Nat.sub_add_cancel hd1, Nat.sub_add_cancel hk1] at h
          linarith
        have hchR : (k : ℝ) * (Nat.choose d k : ℝ) =
            (d : ℝ) * (Nat.choose (d - 1) (k - 1) : ℝ) := by
          exact_mod_cast hch
        have hch1 : (Nat.choose (d - 1) (k - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hch2 : (Nat.choose d k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
        rw [div_eq_iff hch1]
        have h1 : (d : ℝ) * (p.coeff k / (Nat.choose d k : ℝ)) *
            (Nat.choose (d - 1) (k - 1) : ℝ) =
            p.coeff k * ((d : ℝ) * (Nat.choose (d - 1) (k - 1) : ℝ)) /
              (Nat.choose d k : ℝ) := by
          ring
        rw [h1, ← hchR]
        field_simp [hch2]
      have hs0 := hscale m hm_pos (by omega)
      have hs1 := hscale (m + 1) (by omega) (by omega)
      have hs2 := hscale (m + 2) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hs1
      rw [show m + 2 - 1 = m + 1 by omega] at hs2
      rw [hs0, hs1, hs2] at hstep
      have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hd1)
      have hrewrite : ((d : ℝ) * (p.coeff m / (Nat.choose d m : ℝ))) *
          ((d : ℝ) * (p.coeff (m + 2) / (Nat.choose d (m + 2) : ℝ))) =
          (d : ℝ) ^ 2 * ((p.coeff m / (Nat.choose d m : ℝ)) *
            (p.coeff (m + 2) / (Nat.choose d (m + 2) : ℝ))) := by ring
      have hrewrite2 : ((d : ℝ) * (p.coeff (m + 1) / (Nat.choose d (m + 1) : ℝ))) ^ 2 =
          (d : ℝ) ^ 2 * (p.coeff (m + 1) / (Nat.choose d (m + 1) : ℝ)) ^ 2 := by ring
      rw [hrewrite, hrewrite2] at hstep
      simp only [Nat.add_sub_cancel]
      exact le_of_mul_le_mul_left hstep hd_pos

/-- **Newton's inequality** for elementary symmetric functions of any real tuple
$\lambda : \mathrm{Fin}\ N \to \mathbb{R}$ and $1 \le j < N$. -/
theorem newton_ineq_esymm {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) (lam : Fin N → ℝ) :
    (((Finset.univ.powersetCard (j - 1)).sum fun t ↦ t.prod lam) / (Nat.choose N (j - 1) : ℝ)) *
      (((Finset.univ.powersetCard (j + 1)).sum fun t ↦ t.prod lam) /
        (Nat.choose N (j + 1) : ℝ)) ≤
      (((Finset.univ.powersetCard j).sum fun t ↦ t.prod lam) / (Nat.choose N j : ℝ)) ^ 2 := by
  let p : ℝ[X] := ∏ i : Fin N, (X + C (lam i))
  have hdeg : p.natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_add_C _)]
    simp
  have hcard : p.roots.card = N := by
    have hs : p = ((Finset.univ.val.map fun i ↦ (-lam i)).map fun r ↦ X - C r).prod := by
      simp [p, Finset.prod_eq_multiset_prod, Function.comp_def, sub_neg_eq_add]
    have hroots : p.roots = Finset.univ.val.map fun i ↦ -lam i := by
      rw [hs, Polynomial.roots_multiset_prod_X_sub_C]
    simp [hroots]
  have hcoeff : ∀ r ≤ N, p.coeff (N - r) =
      (Finset.univ.powersetCard r).sum fun t ↦ t.prod lam := fun r hrN ↦ by
    have hms : p = ((Finset.univ.val.map fun i ↦ -lam i).map fun a ↦ X - C a).prod := by
      simp [p, Finset.prod_eq_multiset_prod, Function.comp_def, sub_neg_eq_add]
    rw [hms, Multiset.prod_X_sub_C_coeff _ (by simp)]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Nat.sub_sub_self hrN]
    rw [Finset.esymm_map_val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hcard_t : t.card = r := (Finset.mem_powersetCard.mp ht).2
    rw [Finset.prod_neg, hcard_t, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hnewt := newton_ineq_poly (N - j) (by omega) N (by omega) p hdeg hcard
  have h1 : N - j - 1 = N - (j + 1) := by omega
  have h2 : N - j + 1 = N - (j - 1) := by omega
  rw [h1, h2, hcoeff (j + 1) (by omega), hcoeff (j - 1) (by omega), hcoeff j (by omega)] at hnewt
  rw [Nat.choose_symm (by omega : j + 1 ≤ N), Nat.choose_symm (by omega : j - 1 ≤ N),
    Nat.choose_symm (by omega : j ≤ N)] at hnewt
  linarith

/-- **Newton's inequality** for real symmetric matrices $A$: for $1 \le j < N$,
$(S_{j-1}(A)/\binom{N}{j-1})(S_{j+1}(A)/\binom{N}{j+1}) \le (S_j(A)/\binom{N}{j})^2$. -/
theorem newton_ineq_elemSymmMatrix {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (elemSymmMatrix (j - 1) A / (Nat.choose N (j - 1) : ℝ)) *
      (elemSymmMatrix (j + 1) A / (Nat.choose N (j + 1) : ℝ)) ≤
      (elemSymmMatrix j A / (Nat.choose N j : ℝ)) ^ 2 := by
  simp only [elemSymmMatrix_eq_esymm_eigenvalues_pub hA]
  exact newton_ineq_esymm hj1 hjN hA.eigenvalues

/-- **Maclaurin's inequality** on the open Gårding cone $\Gamma_k$:
$(S_k(A) / \binom{N}{k})^{1/k} \le (S_j(A) / \binom{N}{j})^{1/j}$ for $1 \le j \le k \le N$. -/
theorem maclaurin_ineq_strict {N k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmPV k A) :
    (elemSymmMatrix k A / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k) ≤
      (elemSymmMatrix j A / (Nat.choose N j : ℝ)) ^ ((1 : ℝ) / j) := by
  let p : ℕ → ℝ := fun r ↦ elemSymmMatrix r A / (Nat.choose N r : ℝ)
  have hp0 : p 0 = 1 := by simp [p]
  have hp_pos : ∀ r ≤ k, 0 < p r := fun r hrk ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · rw [hp0]; exact zero_lt_one
    · exact div_pos (hA.2 r hr1 hrk) (Nat.cast_pos.mpr (Nat.choose_pos (hrk.trans hkN)))
  have hratio_anti : ∀ r : ℕ, 1 ≤ r → r < k → p (r + 1) / p r ≤ p r / p (r - 1) := by
    intro r hr1 hrk
    rw [div_le_div_iff₀ (hp_pos r hrk.le) (hp_pos (r - 1) (by omega))]
    have hnewt := newton_ineq_elemSymmMatrix hr1 (hrk.trans_le hkN) hA.1
    change p (r - 1) * p (r + 1) ≤ (p r) ^ 2 at hnewt
    linarith [sq (p r)]
  have hratio_le : ∀ s r : ℕ, 1 ≤ s → s ≤ r → r < k →
      p (r + 1) / p r ≤ p s / p (s - 1) := by
    intro s r hs hsr hrk
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hsr with rfl | hlt
      · exact hratio_anti (r + 1) (by omega) hrk
      · exact (hratio_anti (r + 1) (by omega) hrk).trans (ih (by omega) (by omega))
  have hstep : ∀ r : ℕ, 1 ≤ r → r < k →
      (p (r + 1)) ^ ((1 : ℝ) / (r + 1 : ℕ)) ≤ (p r) ^ ((1 : ℝ) / r) := by
    intro r hr1 hrk
    have hpow_le : (p (r + 1) / p r) ^ r ≤ p r := by
      have htele : ∀ m : ℕ, 1 ≤ m → m ≤ r → (p (r + 1) / p r) ^ m ≤ p m := by
        intro m hm1 hmr
        induction m with
        | zero => omega
        | succ m' ihm =>
          rcases Nat.eq_zero_or_pos m' with rfl | hm'1
          · simpa [hp0] using hratio_le 1 r le_rfl (by omega) hrk
          · rw [pow_succ]
            have h1 := ihm hm'1 (by omega)
            have h2 := hratio_le (m' + 1) r (by omega) hmr hrk
            have h3 := mul_le_mul h1 h2
              (div_nonneg (hp_pos (r + 1) (by omega)).le (hp_pos r hrk.le).le)
              (hp_pos m' (by omega)).le
            simpa [Nat.add_sub_cancel, mul_div_cancel₀ _ (hp_pos m' (by omega)).ne'] using h3
      exact htele r hr1 le_rfl
    have hpr_pos : 0 < p r := hp_pos r hrk.le
    have hpr1_pos : 0 < p (r + 1) := hp_pos (r + 1) (by omega)
    rw [div_pow, div_le_iff₀ (pow_pos hpr_pos r), ← pow_succ'] at hpow_le
    have hexp_pos : (0 : ℝ) < 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by positivity
    have hrpow := Real.rpow_le_rpow (pow_nonneg hpr1_pos.le r) hpow_le hexp_pos.le
    rw [← Real.rpow_natCast (p (r + 1)) r, ← Real.rpow_mul hpr1_pos.le,
      ← Real.rpow_natCast (p r) (r + 1), ← Real.rpow_mul hpr_pos.le] at hrpow
    have h1 :
        (r : ℝ) * (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) = (1 : ℝ) / (r + 1 : ℕ) := by
      have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hrne]
    have h2 :
        ((r + 1 : ℕ) : ℝ) * (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) = (1 : ℝ) / r := by
      have hr1ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hr1ne]
    rw [h1, h2] at hrpow
    exact hrpow
  -- Descend from k to j by induction on k - j.
  suffices hdesc : ∀ m : ℕ, j + m ≤ k →
      (p (j + m)) ^ ((1 : ℝ) / (j + m : ℕ)) ≤ (p j) ^ ((1 : ℝ) / j) by
    have h := hdesc (k - j) (by omega)
    rwa [Nat.add_sub_of_le hjk] at h
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ihm =>
    intro hm
    exact (hstep (j + m) (by omega) (by omega)).trans (ihm (by omega))

/-- **Maclaurin's inequality** on the closed Gårding cone $\overline{\Gamma}_k$:
$(S_k(A) / \binom{N}{k})^{1/k} \le (S_j(A) / \binom{N}{j})^{1/j}$ for $1 \le j \le k \le N$. -/
theorem maclaurin_ineq {N k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) :
    (elemSymmMatrix k A / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k) ≤
      (elemSymmMatrix j A / (Nat.choose N j : ℝ)) ^ ((1 : ℝ) / j) := by
  have hlim : ∀ r : ℕ, 1 ≤ r →
      Tendsto (fun t : ℝ ↦
        (elemSymmMatrix r (A + t • 1) / (Nat.choose N r : ℝ)) ^ ((1 : ℝ) / r))
        (𝓝[>] 0) (𝓝 ((elemSymmMatrix r A / (Nat.choose N r : ℝ)) ^ ((1 : ℝ) / r))) := by
    intro r hr1
    have hcont_mat : Continuous (fun t : ℝ ↦ A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcont_all : Continuous (fun t : ℝ ↦
        (elemSymmMatrix r (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) /
          (Nat.choose N r : ℝ)) ^ ((1 : ℝ) / r)) :=
      (Real.continuous_rpow_const (by positivity)).comp
        (((cont_pvElemSymm r).comp hcont_mat).div_const _)
    simpa using (hcont_all.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (elemSymmMatrix k (A + t • 1) / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k) ≤
        (elemSymmMatrix j (A + t • 1) / (Nat.choose N j : ℝ)) ^ ((1 : ℝ) / j) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact maclaurin_ineq_strict hj1 hjk hkN (hA.add_smul_one hkN ht)
  exact le_of_tendsto_of_tendsto (hlim k (hj1.trans hjk)) (hlim j hj1) hle

/-- Characterization of the open Gårding cone: if $A \in \overline{\Gamma}_k$ and $S_k(A) > 0$,
then $A \in \Gamma_k$. -/
theorem isStrictKAdmissibleMatrix_of_pos {N k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A)
    (hpos : 0 < elemSymmMatrix k A) : IsStrictKAdmPV k A := by
  have hA' := (isKAdmissibleMatrix_iff k A).mp hA
  refine ⟨hA'.1, fun j hj1 hjk ↦ ?_⟩
  have hmac := maclaurin_ineq hj1 hjk hkN hA
  have hL : 0 < (elemSymmMatrix k A / (Nat.choose N k : ℝ)) ^ ((1 : ℝ) / k) :=
    Real.rpow_pos_of_pos (div_pos hpos (Nat.cast_pos.mpr (Nat.choose_pos hkN))) _
  have hR : 0 < (elemSymmMatrix j A / (Nat.choose N j : ℝ)) ^ ((1 : ℝ) / j) := hL.trans_le hmac
  refine lt_of_le_of_ne (hA'.2 j hj1 hjk) fun h0 ↦ ?_
  rw [← h0, zero_div, Real.zero_rpow (by positivity)] at hR
  exact lt_irrefl 0 hR

end NewtonMaclaurin

/-! ### 2. Spectral Formula for $T_m$, Deletion Lemma, Positivity of $T_{k-1}$, and Trudinger -/

section NewtonTensorPositivity

variable {N : ℕ}

private lemma continuous_finset_prod_d {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma elemSymmMatrix_diagonal {n : ℕ} (m : ℕ) (lam : Fin n → ℝ) :
    elemSymmMatrix m (Matrix.diagonal lam) =
      (Finset.univ.powersetCard m).sum fun t ↦ t.prod lam := by
  by_cases hm : m ≤ n
  · rw [elemSymmMatrix_of_le hm]
    have hcp : (Matrix.diagonal lam).charpoly =
        ((Finset.univ.val.map lam).map fun a ↦ X - C a).prod := by
      rw [Matrix.charpoly_diagonal]
      simp [Finset.prod_eq_multiset_prod, Function.comp_def]
    rw [hcp, Multiset.prod_X_sub_C_coeff _ (by simp)]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Nat.sub_sub_self hm, Finset.esymm_map_val, ← mul_assoc, ← mul_pow]
    simp
  · rw [elemSymmMatrix_of_gt (Nat.lt_of_not_ge hm)]
    have hemp : (Finset.univ : Finset (Fin n)).powersetCard m = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge hm)
    simp [hemp]

/-- Elementary symmetric sum of degree $m$ in $\lambda$ with coordinate $i$ deleted. -/
@[expose] def esymmErase (m : ℕ) (lam : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((Finset.univ.erase i).powersetCard m).sum fun t ↦ t.prod lam

private lemma esymmErase_zero (lam : Fin N → ℝ) (i : Fin N) : esymmErase 0 lam i = 1 := by
  simp [esymmErase]

private lemma esymm_succ_eq_mul_add_erase (m : ℕ) (lam : Fin N → ℝ) (i : Fin N) :
    ((Finset.univ.powersetCard (m + 1)).sum fun t ↦ t.prod lam) =
      lam i * esymmErase m lam i + esymmErase (m + 1) lam i := by
  have hpart : (Finset.univ : Finset (Fin N)).powersetCard (m + 1) =
      ((Finset.univ.powersetCard (m + 1)).filter fun t ↦ i ∈ t) ∪
        ((Finset.univ.powersetCard (m + 1)).filter fun t ↦ i ∉ t) :=
    (Finset.filter_union_filter_not_eq _ _).symm
  rw [hpart, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
  congr 1
  · rw [esymmErase, Finset.mul_sum]
    refine (Finset.sum_bij (fun s _ ↦ insert i s) ?_ ?_ ?_ ?_).symm
    · intro s hs
      rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
      have hi : i ∉ s := fun h ↦ (Finset.notMem_erase i Finset.univ) (hsub h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi, hcard]⟩,
        Finset.mem_insert_self i s⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have hi₁ : i ∉ s₁ :=
        fun h ↦ (Finset.notMem_erase i Finset.univ) ((Finset.mem_powersetCard.mp hs₁).1 h)
      have hi₂ : i ∉ s₂ :=
        fun h ↦ (Finset.notMem_erase i Finset.univ) ((Finset.mem_powersetCard.mp hs₂).1 h)
      simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using
        congrArg (fun t : Finset (Fin N) ↦ t.erase i) heq
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htp, hit⟩
      rcases Finset.mem_powersetCard.mp htp with ⟨_, hcard⟩
      exact ⟨t.erase i, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase i (Finset.subset_univ t),
          by rw [Finset.card_erase_of_mem hit, hcard]; simp⟩, Finset.insert_erase hit⟩
    · intro s hs
      rw [Finset.prod_insert fun h ↦
        (Finset.notMem_erase i Finset.univ) ((Finset.mem_powersetCard.mp hs).1 h)]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨hcard, hi⟩ ↦
        ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hi (h ▸ hx), Finset.mem_univ x⟩,
          hcard⟩,
      fun ⟨hsub, hcard⟩ ↦
        ⟨hcard, fun hi ↦ (Finset.notMem_erase i Finset.univ) (hsub hi)⟩⟩

/-- Spectral diagonal formula for Newton transformations:
$T_m(\mathrm{diag}(\lambda)) = \mathrm{diag}(S_m(\lambda_{\ne i}))$. -/
theorem newtonTensor_diagonal (m : ℕ) (lam : Fin N → ℝ) :
    newtonTensor m (Matrix.diagonal lam) = Matrix.diagonal (fun i ↦ esymmErase m lam i) := by
  induction m with
  | zero => ext i j; by_cases h : i = j <;> simp [h, esymmErase_zero]
  | succ m ih =>
    rw [newtonTensor_succ, ih, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.diagonal_apply_eq]
      rw [elemSymmMatrix_diagonal, esymm_succ_eq_mul_add_erase m lam i]; ring
    · simp [h]

/-- Orthogonal conjugation equivariance of `newtonTensor`. -/
theorem newtonTensor_conj_orth (m : ℕ) {U A : Matrix (Fin N) (Fin N) ℝ} (hU : U * Uᵀ = 1) :
    newtonTensor m (U * A * Uᵀ) = U * newtonTensor m A * Uᵀ := by
  have hU' : Uᵀ * U = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hU
  induction m with
  | zero => simp [hU]
  | succ m ih =>
    have hS_conj : elemSymmMatrix (m + 1) (U * A * Uᵀ) = elemSymmMatrix (m + 1) A := by
      simpa using elemSymmMatrix_conj_orth (m + 1) (O := Uᵀ) (by simpa using hU)
    rw [newtonTensor_succ, newtonTensor_succ, hS_conj, ih]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU]
    congr 1
    calc U * newtonTensor m A * Uᵀ * (U * A * Uᵀ)
        = U * newtonTensor m A * (Uᵀ * U) * A * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (newtonTensor m A * A) * Uᵀ := by
          rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Nonnegativity of deleted elementary symmetric sums for diagonal matrices in $\Gamma_k$. -/
private lemma esymmErase_nonneg_of_strict {k : ℕ} (hkN : k ≤ N) {lam : Fin N → ℝ}
    (hlam : IsStrictKAdmPV k (Matrix.diagonal lam)) (i : Fin N) :
    ∀ j, 1 ≤ j → j ≤ k → 0 ≤ esymmErase (j - 1) lam i := by
  intro j hj1 hjk
  set E : Matrix (Fin N) (Fin N) ℝ := Matrix.single i i 1
  have hE_psd : E.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_iff_transpose_eq_d.mpr (by ext r c; simp [E, Matrix.single, and_comm]),
        fun x ↦ ?_⟩
    have hmul : (E.mulVec x) = fun r ↦ if r = i then x i else 0 := by
      ext r
      simp only [E, Matrix.mulVec, dotProduct, Matrix.single_apply]
      by_cases h : r = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hmul]
    simp only [star_trivial, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact mul_self_nonneg (x i)
  have hderiv := hasDerivAt_elemSymmMatrix hj1 (hjk.trans hkN) (Matrix.diagonal lam) E
  have htr : (newtonTensor (j - 1) (Matrix.diagonal lam) * E).trace = esymmErase (j - 1) lam i := by
    rw [newtonTensor_diagonal]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E, Matrix.single_apply,
      Matrix.diagonal_apply]
    trans ∑ r : Fin N, if r = i then esymmErase (j - 1) lam i else 0
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r = i
      · subst hr; simp
      · simp [hr, Ne.symm hr]
    · simp
  rw [htr] at hderiv
  have hge : ∀ t : ℝ, 0 ≤ t →
      elemSymmMatrix j (Matrix.diagonal lam) ≤
        elemSymmMatrix j (Matrix.diagonal lam + t • E) := fun t ht ↦ by
    have hA_adm : IsKAdmissibleMatrix j (Matrix.diagonal lam) :=
      (isKAdmissibleMatrix_iff j _).mpr
        ⟨hlam.1, fun m hm1 hmj ↦ (hlam.2 m hm1 (hmj.trans hjk)).le⟩
    have hE_adm : IsKAdmissibleMatrix j (t • E) :=
      Matrix.PosSemidef.isKAdmissibleMatrix (hE_psd.smul ht)
    have hadd := elemSymmMatrix_add_ge_of_isKAdmissible hj1 (hjk.trans hkN) hA_adm hE_adm
    have hS0 : 0 ≤ elemSymmMatrix j (t • E) :=
      ((isKAdmissibleMatrix_iff j _).mp hE_adm).2 j hj1 le_rfl
    linarith
  have hlim : Tendsto (fun t : ℝ ↦ (elemSymmMatrix j (Matrix.diagonal lam + t • E) -
      elemSymmMatrix j (Matrix.diagonal lam)) / t)
      (𝓝[>] 0) (𝓝 (esymmErase (j - 1) lam i)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
    have h2 := h1.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [slope_def_field, zero_smul, add_zero]
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ (elemSymmMatrix j (Matrix.diagonal lam + t • E) -
        elemSymmMatrix j (Matrix.diagonal lam)) / t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg (sub_nonneg.mpr (hge t ht.le)) ht.le
  exact ge_of_tendsto hlim hnonneg

/-- Helper: reindexing `Finset.univ.erase i` in `Fin (n + 1)` by `i.succAbove` to `Fin n`. -/
private lemma esymmErase_eq_elemSymmMatrix_succAbove {n : ℕ} (m : ℕ) (lam : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    esymmErase m lam i = elemSymmMatrix m (Matrix.diagonal (lam ∘ i.succAbove)) := by
  rw [elemSymmMatrix_diagonal, esymmErase]
  refine (Finset.sum_bij
    (fun s _ ↦ s.map ⟨i.succAbove, i.succAbove_right_injective⟩) ?_ ?_ ?_ ?_).symm
  · intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨_, hcard⟩
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by rw [Finset.card_map, hcard]⟩
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨i.succAbove_ne a, Finset.mem_univ _⟩
  · intro s₁ _ s₂ _ heq
    exact Finset.map_injective ⟨i.succAbove, i.succAbove_right_injective⟩ heq
  · intro t ht
    rcases Finset.mem_powersetCard.mp ht with ⟨hsub, hcard⟩
    let s : Finset (Fin n) := Finset.univ.filter fun a ↦ i.succAbove a ∈ t
    have hmap : s.map ⟨i.succAbove, i.succAbove_right_injective⟩ = t := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, s]
      refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hxt ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp (hsub hxt)).1
      exact ⟨a, hxt, rfl⟩
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, ?_⟩, hmap⟩
    have := congrArg Finset.card hmap
    rw [Finset.card_map] at this
    exact this.trans hcard
  · intro s _; rw [Finset.prod_map]; rfl

/-- **Deletion lemma**: if $\mathrm{diag}(\lambda) \in \Gamma_k$ with $1 \le k \le N$, then for
every coordinate $i \in \mathrm{Fin}\ N$ and $1 \le j \le k$, $S_{j-1}(\lambda_{\ne i}) > 0$. -/
theorem esymmErase_pos_of_strict {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {lam : Fin N → ℝ}
    (hlam : IsStrictKAdmPV k (Matrix.diagonal lam)) (i : Fin N) :
    ∀ j, 1 ≤ j → j ≤ k → 0 < esymmErase (j - 1) lam i := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    set D' : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (lam ∘ i.succAbove)
    have hD'_adm : IsKAdmissibleMatrix (k - 1) D' := by
      refine (isKAdmissibleMatrix_iff (k - 1) D').mpr
        ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ rfl, fun m hm1 hmk ↦ ?_⟩
      rw [← esymmErase_eq_elemSymmMatrix_succAbove m lam i]
      simpa using esymmErase_nonneg_of_strict hkN hlam i (m + 1) (by omega) (by omega)
    have htop_pos : 0 < esymmErase (k - 1) lam i := by
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp [esymmErase_zero]
      · rcases eq_or_lt_of_le hkN with rfl | hkn
        · have hS_eq : elemSymmMatrix (n + 1) (Matrix.diagonal lam) =
              lam i * esymmErase n lam i := by
            have hemp : esymmErase (n + 1) lam i = 0 := by
              unfold esymmErase
              have hcard : (Finset.univ.erase i).card = n := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                  Fintype.card_fin]; simp
              rw [Finset.powersetCard_eq_empty.mpr (by omega : (Finset.univ.erase i).card < n + 1)]
              simp
            rw [elemSymmMatrix_diagonal, esymm_succ_eq_mul_add_erase n lam i, hemp, add_zero]
          have hpos := hlam.2 (n + 1) (by omega) le_rfl
          rw [hS_eq] at hpos
          have hge := esymmErase_nonneg_of_strict hkN hlam i (n + 1) (by omega) le_rfl
          simp only [Nat.add_sub_cancel] at hge ⊢
          refine lt_of_le_of_ne hge fun h0 ↦ ?_
          rw [← h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
        · have hge := esymmErase_nonneg_of_strict hkN hlam i k hk1 le_rfl
          refine lt_of_le_of_ne hge fun h0 ↦ ?_
          have hSk_eq : elemSymmMatrix k (Matrix.diagonal lam) =
              lam i * esymmErase (k - 1) lam i + esymmErase k lam i := by
            have h := esymm_succ_eq_mul_add_erase (k - 1) lam i
            rw [Nat.sub_add_cancel hk1] at h; rw [elemSymmMatrix_diagonal, h]
          have hDk_pos : 0 < elemSymmMatrix k D' := by
            rw [← esymmErase_eq_elemSymmMatrix_succAbove k lam i]
            have hpos := hlam.2 k hk1 le_rfl
            rw [hSk_eq, ← h0, mul_zero, zero_add] at hpos; exact hpos
          have hD'_admk : IsKAdmissibleMatrix k D' := by
            refine (isKAdmissibleMatrix_iff k D').mpr
              ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ rfl, fun m hm1 hmk ↦ ?_⟩
            rcases eq_or_lt_of_le hmk with rfl | hlt
            · exact hDk_pos.le
            · exact ((isKAdmissibleMatrix_iff (k - 1) D').mp hD'_adm).2 m hm1 (by omega)
          have hstrict := isStrictKAdmissibleMatrix_of_pos (by omega : k ≤ n) hD'_admk hDk_pos
          have hpos_prev := hstrict.2 (k - 1) (by omega) (by omega)
          rw [← esymmErase_eq_elemSymmMatrix_succAbove (k - 1) lam i] at hpos_prev; linarith
    intro j hj1 hjk
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · simp [esymmErase_zero]
    · have hstrict_prev : IsStrictKAdmPV (k - 1) D' :=
        isStrictKAdmissibleMatrix_of_pos (by omega : k - 1 ≤ n) hD'_adm
          (by rw [← esymmErase_eq_elemSymmMatrix_succAbove (k - 1) lam i]; exact htop_pos)
      rw [esymmErase_eq_elemSymmMatrix_succAbove (j - 1) lam i]
      exact hstrict_prev.2 (j - 1) (by omega) (by omega)

private lemma spectral_decomp_orth {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin N) (Fin N) ℝ := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
  have hU_mul : (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  refine ⟨hU_mul, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hU_mul, ?_⟩
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.comp_def]
    using hA.spectral_theorem

private lemma continuous_newtonTensor_add_smul_one (A : Matrix (Fin N) (Fin N) ℝ) :
    ∀ m : ℕ, ∀ r c : Fin N,
      Continuous (fun t : ℝ ↦
        newtonTensor m (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) r c) := by
  intro m
  induction m with
  | zero => intro r c; simp only [newtonTensor_zero]; exact continuous_const
  | succ m ih =>
    intro r c
    have hfun : (fun t : ℝ ↦
        newtonTensor (m + 1) (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) r c) =
        fun t ↦ elemSymmMatrix (m + 1) (A + t • 1) * (1 : Matrix (Fin N) (Fin N) ℝ) r c -
          ∑ l : Fin N, newtonTensor m (A + t • 1) r l *
            (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) l c := by
      funext t; simp [newtonTensor_succ, Matrix.mul_apply]
    rw [hfun]
    have hmat : Continuous (fun t : ℝ ↦ A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine (((cont_pvElemSymm (m + 1)).comp hmat).mul continuous_const).sub ?_
    refine continuous_finset_sum_d _ _ fun l _ ↦ (ih r l).mul ?_
    have hentry : (fun t : ℝ ↦ (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) l c) =
        fun t ↦ A l c + t * (1 : Matrix (Fin N) (Fin N) ℝ) l c := by funext t; simp
    rw [hentry]; exact continuous_const.add (continuous_id.mul continuous_const)

/-- Strict positive definiteness of $T_{k-1}(A)$ on the open Gårding cone $\Gamma_k$. -/
theorem newtonTensor_posDef {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmPV k A) :
    (newtonTensor (k - 1) A).PosDef := by
  obtain ⟨hU_mul, hU_mul', hspec⟩ := spectral_decomp_orth hA.1
  set U : Matrix (Fin N) (Fin N) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hD_strict : IsStrictKAdmPV k (Matrix.diagonal hA.1.eigenvalues) := by
    refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ rfl, fun j hj1 hjk ↦ ?_⟩
    have hD_eq : Matrix.diagonal hA.1.eigenvalues = Uᵀ * A * U := by
      conv_rhs => rw [hspec]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul,
        Matrix.mul_assoc, hU_mul', Matrix.mul_one]
    rw [hD_eq, elemSymmMatrix_conj_orth j hU_mul']
    exact hA.2 j hj1 hjk
  have hT_eq : newtonTensor (k - 1) A =
      U * Matrix.diagonal (fun i ↦ esymmErase (k - 1) hA.1.eigenvalues i) * Uᵀ := by
    conv_lhs => rw [hspec]
    rw [newtonTensor_conj_orth (k - 1) hU_mul, newtonTensor_diagonal]
  have hD_pd : (Matrix.diagonal (fun i ↦ esymmErase (k - 1) hA.1.eigenvalues i)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    exact fun i ↦ esymmErase_pos_of_strict hk1 hkN hD_strict i k hk1 le_rfl
  rw [hT_eq]
  have hU_inj : Function.Injective U.vecMul := fun v₁ v₂ hv ↦ by
    simpa [Matrix.vecMul_vecMul, hU_mul] using congrArg (· ᵥ* Uᵀ) hv
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD_pd.mul_mul_conjTranspose_same hU_inj

/-- Positive semidefiniteness of $T_{k-1}(A)$ on the closed Gårding cone $\overline{\Gamma}_k$. -/
theorem newtonTensor_posSemidef {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) :
    (newtonTensor (k - 1) A).PosSemidef := by
  have hA' := (isKAdmissibleMatrix_iff k A).mp hA
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨newtonTensor_isHermitian (k - 1) hA'.1, fun x ↦ ?_⟩
  have hquad_cont : Continuous (fun t : ℝ ↦
      dotProduct x ((newtonTensor (k - 1) (A + t • 1)).mulVec x)) := by
    have hfun : (fun t : ℝ ↦ dotProduct x ((newtonTensor (k - 1) (A + t • 1)).mulVec x)) =
        fun t ↦ ∑ r : Fin N, x r *
          ∑ c : Fin N, newtonTensor (k - 1) (A + t • 1) r c * x c := by
      funext t; simp [dotProduct, Matrix.mulVec]
    rw [hfun]
    exact continuous_finset_sum_d _ _ fun r _ ↦ continuous_const.mul
      (continuous_finset_sum_d _ _ fun c _ ↦
        (continuous_newtonTensor_add_smul_one A (k - 1) r c).mul continuous_const)
  have hlim : Tendsto (fun t : ℝ ↦ dotProduct x ((newtonTensor (k - 1) (A + t • 1)).mulVec x))
      (𝓝[>] 0) (𝓝 (dotProduct x ((newtonTensor (k - 1) A).mulVec x))) := by
    simpa using (hquad_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ dotProduct x ((newtonTensor (k - 1) (A + t • 1)).mulVec x) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hpd := newtonTensor_posDef hk1 hkN (hA.add_smul_one hkN ht)
    simpa using hpd.posSemidef.dotProduct_mulVec_nonneg x
  simpa using ge_of_tendsto hlim hnonneg

/-- **Linearized Gårding (mixed discriminant) inequality**: for $1 \le k \le N$,
$A \in \Gamma_k$, and $B \in \overline{\Gamma}_k$,
$k S_k(A)^{(k-1)/k} S_k(B)^{1/k} \le \mathrm{tr}(T_{k-1}(A) B)$. -/
theorem trace_newtonTensor_mul_ge_rpow {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStrictKAdmPV k A) (hB : IsKAdmissibleMatrix k B) :
    (k : ℝ) * (elemSymmMatrix k A) ^ (((k : ℝ) - 1) / k) *
        (elemSymmMatrix k B) ^ ((1 : ℝ) / k) ≤
      (newtonTensor (k - 1) A * B).trace := by
  have hSA_pos : 0 < elemSymmMatrix k A := hA.2 k hk1 le_rfl
  have hSB_ge : 0 ≤ elemSymmMatrix k B := ((isKAdmissibleMatrix_iff k B).mp hB).2 k hk1 le_rfl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hd_S := hasDerivAt_elemSymmMatrix hk1 hkN A B
  have hd_rpow : HasDerivAt (fun t : ℝ ↦ (elemSymmMatrix k (A + t • B)) ^ ((1 : ℝ) / k))
      (((1 : ℝ) / k) * (elemSymmMatrix k A) ^ ((1 : ℝ) / k - 1) *
        (newtonTensor (k - 1) A * B).trace) 0 := by
    have houter : HasDerivAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / k))
        (((1 : ℝ) / k) * (elemSymmMatrix k A) ^ ((1 : ℝ) / k - 1))
        (elemSymmMatrix k (A + (0 : ℝ) • B)) := by
      simpa [zero_smul, add_zero] using
        Real.hasDerivAt_rpow_const (p := (1 : ℝ) / k) (Or.inl hSA_pos.ne')
    exact houter.comp (0 : ℝ) hd_S
  have hge_t : ∀ t : ℝ, 0 ≤ t →
      (elemSymmMatrix k A) ^ ((1 : ℝ) / k) + t * (elemSymmMatrix k B) ^ ((1 : ℝ) / k) ≤
        (elemSymmMatrix k (A + t • B)) ^ ((1 : ℝ) / k) := fun t ht ↦ by
    have hle := elemSymmMatrix_rpow_add_ge_of_isKAdmissible hk1 hkN hA.isKAdmissible (hB.smulPV ht)
    have hscale : (elemSymmMatrix k (t • B)) ^ ((1 : ℝ) / k) =
        t * (elemSymmMatrix k B) ^ ((1 : ℝ) / k) := by
      rw [pvElemSymm_smul, Real.mul_rpow (pow_nonneg ht k) hSB_ge, ← Real.rpow_natCast,
        ← Real.rpow_mul ht, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    rwa [hscale] at hle
  have hlim : Tendsto (fun t : ℝ ↦
      ((elemSymmMatrix k (A + t • B)) ^ ((1 : ℝ) / k) -
        (elemSymmMatrix k A) ^ ((1 : ℝ) / k)) / t)
      (𝓝[>] 0)
      (𝓝 (((1 : ℝ) / k) * (elemSymmMatrix k A) ^ ((1 : ℝ) / k - 1) *
        (newtonTensor (k - 1) A * B).trace)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd_rpow
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
    have h2 := h1.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [slope_def_field, zero_smul, add_zero]
  have hge_slope : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (elemSymmMatrix k B) ^ ((1 : ℝ) / k) ≤
        ((elemSymmMatrix k (A + t • B)) ^ ((1 : ℝ) / k) -
          (elemSymmMatrix k A) ^ ((1 : ℝ) / k)) / t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [le_div_iff₀ ht]; linarith [hge_t t ht.le]
  have hderiv_ge := ge_of_tendsto hlim hge_slope
  have hmul := mul_le_mul_of_nonneg_left hderiv_ge
    (mul_nonneg hk_pos.le (Real.rpow_nonneg hSA_pos.le (((k : ℝ) - 1) / k)))
  have hcancel : (k : ℝ) * (elemSymmMatrix k A) ^ (((k : ℝ) - 1) / k) *
      (((1 : ℝ) / k) * (elemSymmMatrix k A) ^ ((1 : ℝ) / k - 1) *
        (newtonTensor (k - 1) A * B).trace) =
      (newtonTensor (k - 1) A * B).trace := by
    have hexp : ((k : ℝ) - 1) / k + ((1 : ℝ) / k - 1) = 0 := by field_simp [hk_pos.ne']; ring
    calc (k : ℝ) * (elemSymmMatrix k A) ^ (((k : ℝ) - 1) / k) *
            (((1 : ℝ) / k) * (elemSymmMatrix k A) ^ ((1 : ℝ) / k - 1) *
              (newtonTensor (k - 1) A * B).trace)
        = ((k : ℝ) * ((1 : ℝ) / k)) *
            ((elemSymmMatrix k A) ^ (((k : ℝ) - 1) / k) *
              (elemSymmMatrix k A) ^ ((1 : ℝ) / k - 1)) *
            (newtonTensor (k - 1) A * B).trace := by ring
      _ = 1 * (elemSymmMatrix k A) ^ (((k : ℝ) - 1) / k + ((1 : ℝ) / k - 1)) *
            (newtonTensor (k - 1) A * B).trace := by
          rw [mul_one_div_cancel hk_pos.ne', ← Real.rpow_add hSA_pos]
      _ = (newtonTensor (k - 1) A * B).trace := by rw [hexp, Real.rpow_zero, one_mul, one_mul]
  rwa [hcancel] at hmul

/-- Nonnegativity of $\mathrm{tr}(T_{k-1}(A) B)$ for all $A, B \in \overline{\Gamma}_k$. -/
theorem trace_newtonTensor_mul_nonneg {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) (hB : IsKAdmissibleMatrix k B) :
    0 ≤ (newtonTensor (k - 1) A * B).trace := by
  have htr_cont : Continuous (fun t : ℝ ↦ (newtonTensor (k - 1) (A + t • 1) * B).trace) := by
    have hfun : (fun t : ℝ ↦ (newtonTensor (k - 1) (A + t • 1) * B).trace) =
        fun t ↦ ∑ r : Fin N, ∑ c : Fin N, newtonTensor (k - 1) (A + t • 1) r c * B c r := by
      funext t; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hfun]
    exact continuous_finset_sum_d _ _ fun r _ ↦
      continuous_finset_sum_d _ _ fun c _ ↦
        (continuous_newtonTensor_add_smul_one A (k - 1) r c).mul continuous_const
  have hlim : Tendsto (fun t : ℝ ↦ (newtonTensor (k - 1) (A + t • 1) * B).trace)
      (𝓝[>] 0) (𝓝 ((newtonTensor (k - 1) A * B).trace)) := by
    simpa using (htr_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ (newtonTensor (k - 1) (A + t • 1) * B).trace := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hAt := hA.add_smul_one hkN ht
    have hge := trace_newtonTensor_mul_ge_rpow hk1 hkN hAt hB
    have hSB := ((isKAdmissibleMatrix_iff k B).mp hB).2 k hk1 le_rfl
    have hSA := (hAt.2 k hk1 le_rfl).le
    exact le_trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg hSA _))
      (Real.rpow_nonneg hSB _)) hge
  exact ge_of_tendsto hlim hnonneg

/-- Elementary symmetric sum of degree $m$ with two coordinates $i, j$ deleted. -/
private def esymmErase2 (m : ℕ) (lam : Fin N → ℝ) (i j : Fin N) : ℝ :=
  (((Finset.univ.erase i).erase j).powersetCard m).sum fun t ↦ t.prod lam

private lemma esymmErase_sub_eq_mul_erase2 {m : ℕ} (hm1 : 1 ≤ m) (lam : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    esymmErase m lam i - esymmErase m lam j = (lam j - lam i) * esymmErase2 (m - 1) lam i j := by
  have hsplit : ∀ (a b : Fin N), a ≠ b →
      esymmErase m lam a = lam b * esymmErase2 (m - 1) lam a b + esymmErase2 m lam a b := by
    intro a b hab
    have hpart : ((Finset.univ.erase a).powersetCard m) =
        (((Finset.univ.erase a).powersetCard m).filter fun t ↦ b ∈ t) ∪
          (((Finset.univ.erase a).powersetCard m).filter fun t ↦ b ∉ t) :=
      (Finset.filter_union_filter_not_eq _ _).symm
    unfold esymmErase esymmErase2
    rw [hpart, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
    congr 1
    · rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun s _ ↦ insert b s) ?_ ?_ ?_ ?_).symm
      · intro s hs
        rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
        have hb : b ∉ s := fun h ↦ (Finset.notMem_erase b _) (hsub h)
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
            by rw [Finset.card_insert_of_notMem hb, hcard, Nat.sub_add_cancel hm1]⟩,
            Finset.mem_insert_self b s⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
        · exact Finset.erase_subset b _ (hsub hxs)
      · intro s₁ hs₁ s₂ hs₂ heq
        have hb₁ : b ∉ s₁ :=
          fun h ↦ (Finset.notMem_erase b _) ((Finset.mem_powersetCard.mp hs₁).1 h)
        have hb₂ : b ∉ s₂ :=
          fun h ↦ (Finset.notMem_erase b _) ((Finset.mem_powersetCard.mp hs₂).1 h)
        simpa [Finset.erase_insert hb₁, Finset.erase_insert hb₂] using
          congrArg (fun t : Finset (Fin N) ↦ t.erase b) heq
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htp, hbt⟩
        rcases Finset.mem_powersetCard.mp htp with ⟨hsub, hcard⟩
        exact ⟨t.erase b, Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase b hsub, by rw [Finset.card_erase_of_mem hbt, hcard]⟩,
          Finset.insert_erase hbt⟩
      · intro s hs
        rw [Finset.prod_insert fun h ↦
          (Finset.notMem_erase b _) ((Finset.mem_powersetCard.mp hs).1 h)]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext t; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨hsub, hcard⟩, hb⟩ ↦
          ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hb (h ▸ hx), hsub hx⟩, hcard⟩,
        fun ⟨hsub, hcard⟩ ↦ ⟨⟨hsub.trans (Finset.erase_subset b _), hcard⟩,
          fun hb ↦ (Finset.notMem_erase b _) (hsub hb)⟩⟩
  have hsymm : ∀ r : ℕ, esymmErase2 r lam j i = esymmErase2 r lam i j := fun r ↦ by
    unfold esymmErase2; rw [Finset.erase_right_comm]
  rw [hsplit i j hij, hsplit j i hij.symm, hsymm (m - 1), hsymm m]; ring

private lemma esymmErase_nonneg_of_adm {k : ℕ} (hkN : k ≤ N) {lam : Fin N → ℝ}
    (hlam : IsKAdmissibleMatrix k (Matrix.diagonal lam)) (i : Fin N) :
    ∀ m, m + 1 ≤ k → 0 ≤ esymmErase m lam i := by
  intro m hmk
  have hcont : Continuous (fun t : ℝ ↦ esymmErase m (fun r ↦ lam r + t) i) := by
    unfold esymmErase
    exact continuous_finset_sum_d _ _ fun s _ ↦
      continuous_finset_prod_d _ _ fun r _ ↦ continuous_const.add continuous_id
  have hlim : Tendsto (fun t : ℝ ↦ esymmErase m (fun r ↦ lam r + t) i)
      (𝓝[>] 0) (𝓝 (esymmErase m lam i)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hge : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ esymmErase m (fun r ↦ lam r + t) i := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hdt : Matrix.diagonal (fun r ↦ lam r + t) =
        Matrix.diagonal lam + t • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext r c; by_cases h : r = c <;> simp [h]
    have hstrict : IsStrictKAdmPV k (Matrix.diagonal (fun r ↦ lam r + t)) := by
      rw [hdt]; exact hlam.add_smul_one hkN ht
    simpa using esymmErase_nonneg_of_strict hkN hstrict i (m + 1) (Nat.succ_pos m) hmk
  exact ge_of_tendsto hlim hge

private lemma esymmErase2_nonneg_of_adm {k : ℕ} (hkN : k ≤ N) {lam : Fin N → ℝ}
    (hlam : IsKAdmissibleMatrix k (Matrix.diagonal lam)) {i j : Fin N} (hij : i ≠ j) :
    ∀ m, m + 2 ≤ k → 0 ≤ esymmErase2 m lam i j := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    intro m hmk
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have hD'_adm : IsKAdmissibleMatrix (k - 1) (Matrix.diagonal (lam ∘ i.succAbove)) := by
      refine (isKAdmissibleMatrix_iff (k - 1) _).mpr
        ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ rfl, fun r hr1 hrk ↦ ?_⟩
      rw [← esymmErase_eq_elemSymmMatrix_succAbove r lam i]
      exact esymmErase_nonneg_of_adm hkN hlam i r (by omega)
    have h2 : 0 ≤ esymmErase m (lam ∘ i.succAbove) j' :=
      esymmErase_nonneg_of_adm (by omega : k - 1 ≤ n) hD'_adm j' m (by omega)
    have heq : esymmErase2 m lam i (i.succAbove j') = esymmErase m (lam ∘ i.succAbove) j' := by
      unfold esymmErase2 esymmErase
      refine (Finset.sum_bij
        (fun s _ ↦ s.map ⟨i.succAbove, i.succAbove_right_injective⟩) ?_ ?_ ?_ ?_).symm
      · intro s hs
        rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
        refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by rw [Finset.card_map, hcard]⟩
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp (hsub ha)).1 (i.succAbove_right_injective h),
            Finset.mem_erase.mpr ⟨i.succAbove_ne a, Finset.mem_univ _⟩⟩
      · intro s₁ _ s₂ _ h
        exact Finset.map_injective ⟨i.succAbove, i.succAbove_right_injective⟩ h
      · intro t ht
        rcases Finset.mem_powersetCard.mp ht with ⟨hsub, hcard⟩
        let s : Finset (Fin n) := Finset.univ.filter fun a ↦ i.succAbove a ∈ t
        have hmap : s.map ⟨i.succAbove, i.succAbove_right_injective⟩ = t := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, s]
          refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hxt ↦ ?_⟩
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hsub hxt))).1
          exact ⟨a, hxt, rfl⟩
        refine ⟨s, Finset.mem_powersetCard.mpr ⟨fun a ha ↦ ?_, ?_⟩, hmap⟩
        · have hne_j := (Finset.mem_erase.mp (hsub (Finset.mem_filter.mp ha).2)).1
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ hne_j (congrArg i.succAbove h), Finset.mem_univ _⟩
        · have := congrArg Finset.card hmap; rw [Finset.card_map] at this; exact this.trans hcard
      · intro s _; rw [Finset.prod_map]; rfl
    rw [heq]; exact h2

/-- **Trudinger's diagonal bound**: for $1 \le k \le N$, $A \in \overline{\Gamma}_k$, and any
unit vector $v \in \mathbb{R}^N$ ($\|v\|^2 = 1$) with $v^\top A v \le 0$,
$\frac{1}{N - k + 1} \mathrm{tr}(T_{k-1}(A)) \le v^\top T_{k-1}(A) v$. -/
theorem quadForm_newtonTensor_ge_of_nonpos {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A)
    {v : Fin N → ℝ} (hv_unit : dotProduct v v = 1)
    (hv_nonpos : dotProduct v (A.mulVec v) ≤ 0) :
    (1 / ((N - k + 1 : ℕ) : ℝ)) * (newtonTensor (k - 1) A).trace ≤
      dotProduct v ((newtonTensor (k - 1) A).mulVec v) := by
  have hA' := (isKAdmissibleMatrix_iff k A).mp hA
  obtain ⟨hU_mul, hU_mul', hspec⟩ := spectral_decomp_orth hA'.1
  set U : Matrix (Fin N) (Fin N) ℝ := (hA'.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  set lam : Fin N → ℝ := hA'.1.eigenvalues
  let w : Fin N → ℝ := Uᵀ.mulVec v
  have hvU : v ᵥ* U = w := by
    ext j; simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hD_adm : IsKAdmissibleMatrix k (Matrix.diagonal lam) := by
    refine (isKAdmissibleMatrix_iff k _).mpr ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ rfl,
      fun j hj1 hjk ↦ ?_⟩
    have hD_eq : Matrix.diagonal lam = Uᵀ * A * U := by
      conv_rhs => rw [hspec]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul,
        Matrix.mul_assoc, hU_mul', Matrix.mul_one]
    rw [hD_eq, elemSymmMatrix_conj_orth j hU_mul']
    exact hA'.2 j hj1 hjk
  have hw_unit : ∑ i : Fin N, (w i) ^ 2 = 1 := by
    have h1 : dotProduct w w = dotProduct v v := by
      calc dotProduct w w = dotProduct (v ᵥ* U) (Uᵀ.mulVec v) := by rw [hvU]
        _ = dotProduct v (U.mulVec (Uᵀ.mulVec v)) := (Matrix.dotProduct_mulVec v U _).symm
        _ = dotProduct v ((U * Uᵀ).mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct v v := by rw [hU_mul, Matrix.one_mulVec]
    simpa only [dotProduct, sq] using h1.trans hv_unit
  have hquad_orth : ∀ d : Fin N → ℝ,
      dotProduct v ((U * Matrix.diagonal d * Uᵀ).mulVec v) =
        ∑ i : Fin N, (w i) ^ 2 * d i := fun d ↦ by
    calc dotProduct v ((U * Matrix.diagonal d * Uᵀ).mulVec v)
        = dotProduct v (U.mulVec ((Matrix.diagonal d).mulVec (Uᵀ.mulVec v))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct (v ᵥ* U) ((Matrix.diagonal d).mulVec w) := Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct w ((Matrix.diagonal d).mulVec w) := by rw [hvU]
      _ = ∑ i : Fin N, (w i) ^ 2 * d i := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hw_nonpos : ∑ i : Fin N, (w i) ^ 2 * lam i ≤ 0 := by
    rw [← hquad_orth lam, ← hspec]; exact hv_nonpos
  have hT_quad : dotProduct v ((newtonTensor (k - 1) A).mulVec v) =
      ∑ i : Fin N, (w i) ^ 2 * esymmErase (k - 1) lam i := by
    have hT_spec : newtonTensor (k - 1) A =
        U * Matrix.diagonal (fun i ↦ esymmErase (k - 1) lam i) * Uᵀ := by
      conv_lhs => rw [hspec]
      rw [newtonTensor_conj_orth (k - 1) hU_mul, newtonTensor_diagonal]
    rw [hT_spec, hquad_orth]
  have hL_eq : (1 / ((N - k + 1 : ℕ) : ℝ)) * (newtonTensor (k - 1) A).trace =
      elemSymmMatrix (k - 1) A := by
    rw [trace_newtonTensor hk1 hkN]
    have hpos : ((N - k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpos]
  rw [hL_eq, hT_quad, elemSymmMatrix_eq_esymm_eigenvalues_pub hA'.1 (k - 1)]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp [esymmErase_zero, hw_unit]
  · have hS_eq : ∀ i : Fin N,
        ((Finset.univ.powersetCard (k - 1)).sum fun t ↦ t.prod lam) =
          lam i * esymmErase (k - 2) lam i + esymmErase (k - 1) lam i := fun i ↦ by
      have h := esymm_succ_eq_mul_add_erase (k - 2) lam i
      have hsub : k - 2 + 1 = k - 1 := by omega
      rwa [hsub] at h
    have hdiff : (∑ i : Fin N, (w i) ^ 2 * esymmErase (k - 1) lam i) -
        ((Finset.univ.powersetCard (k - 1)).sum fun t ↦ t.prod lam) =
        -(∑ i : Fin N, (w i) ^ 2 * lam i * esymmErase (k - 2) lam i) := by
      have h1 : ((Finset.univ.powersetCard (k - 1)).sum fun t ↦ t.prod lam) =
          ∑ i : Fin N, (w i) ^ 2 *
            ((Finset.univ.powersetCard (k - 1)).sum fun t ↦ t.prod lam) := by
        rw [← Finset.sum_mul, hw_unit, one_mul]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hS_eq i]; ring
    have hcheb : ∑ i : Fin N, ∑ j : Fin N,
        (w i) ^ 2 * (w j) ^ 2 * (lam i - lam j) *
          (esymmErase (k - 2) lam i - esymmErase (k - 2) lam j) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
        · simp [esymmErase_zero]
        · rw [esymmErase_sub_eq_mul_erase2 (by omega : 1 ≤ k - 2) lam hij]
          have h2ge := esymmErase2_nonneg_of_adm hkN hD_adm hij (k - 2 - 1) (by omega)
          have hprod_eq : (w i) ^ 2 * (w j) ^ 2 * (lam i - lam j) *
              ((lam j - lam i) * esymmErase2 (k - 2 - 1) lam i j) =
              -((w i) ^ 2 * (w j) ^ 2 * (lam i - lam j) ^ 2 * esymmErase2 (k - 2 - 1) lam i j) := by
            ring
          rw [hprod_eq]
          exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (sq_nonneg _)) h2ge)
    have hcheb_id : ∑ i : Fin N, ∑ j : Fin N,
        (w i) ^ 2 * (w j) ^ 2 * (lam i - lam j) *
          (esymmErase (k - 2) lam i - esymmErase (k - 2) lam j) =
        2 * (∑ i : Fin N, (w i) ^ 2) *
            (∑ i : Fin N, (w i) ^ 2 * lam i * esymmErase (k - 2) lam i) -
          2 * (∑ i : Fin N, (w i) ^ 2 * lam i) *
            (∑ i : Fin N, (w i) ^ 2 * esymmErase (k - 2) lam i) := by
      have hexp : ∀ i j : Fin N,
          (w i) ^ 2 * (w j) ^ 2 * (lam i - lam j) *
            (esymmErase (k - 2) lam i - esymmErase (k - 2) lam j) =
          ((w i) ^ 2 * lam i * esymmErase (k - 2) lam i) * (w j) ^ 2 +
            (w i) ^ 2 * ((w j) ^ 2 * lam j * esymmErase (k - 2) lam j) -
            ((w i) ^ 2 * lam i) * ((w j) ^ 2 * esymmErase (k - 2) lam j) -
            ((w i) ^ 2 * esymmErase (k - 2) lam i) * ((w j) ^ 2 * lam j) := fun i j ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    rw [hcheb_id, hw_unit] at hcheb
    have hB_nonneg : 0 ≤ ∑ i : Fin N, (w i) ^ 2 * esymmErase (k - 2) lam i :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (sq_nonneg _) (esymmErase_nonneg_of_adm hkN hD_adm i (k - 2) (by omega))
    have hprod_nonpos := mul_nonpos_of_nonpos_of_nonneg hw_nonpos hB_nonneg
    linarith

end NewtonTensorPositivity

/-! ### 3. Conic Duality of $\overline{\Gamma}_k$ -/

section ConicDuality

variable {N : ℕ}

/-- Dual cone $\Gamma_k^*$: symmetric matrices $B$ such that $\mathrm{tr}(B A) \ge 0$ for every
$A \in \overline{\Gamma}_k$. -/
@[expose] def IsDualKAdmissibleMatrix (k : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  B.IsHermitian ∧ ∀ A : Matrix (Fin N) (Fin N) ℝ,
    IsKAdmissibleMatrix k A → 0 ≤ (B * A).trace

theorem isDualKAdmissibleMatrix_iff (k : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) :
    IsDualKAdmissibleMatrix k B ↔
      B.IsHermitian ∧ ∀ A : Matrix (Fin N) (Fin N) ℝ,
        IsKAdmissibleMatrix k A → 0 ≤ (B * A).trace := Iff.rfl

/-- The identity matrix lies in $\Gamma_k^*$ for all $1 \le k$. -/
theorem isDualKAdmissibleMatrix_one {k : ℕ} (hk1 : 1 ≤ k) :
    IsDualKAdmissibleMatrix k (1 : Matrix (Fin N) (Fin N) ℝ) := by
  refine ⟨Matrix.isHermitian_one, fun A hA ↦ ?_⟩
  rw [Matrix.one_mul]
  have htr : A.trace = elemSymmMatrix 1 A := by
    have hA' := (isKAdmissibleMatrix_iff k A).mp hA
    rw [elemSymmMatrix_eq_esymm_eigenvalues_pub hA'.1 1, Finset.powersetCard_one, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
    exact hA'.1.trace_eq_sum_eigenvalues
  rw [htr]
  exact ((isKAdmissibleMatrix_iff k A).mp hA).2 1 le_rfl hk1

/-- For $A \in \overline{\Gamma}_k$, the Newton tensor $T_{k-1}(A)$ lies in $\Gamma_k^*$. -/
theorem isDualKAdmissibleMatrix_newtonTensor {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) :
    IsDualKAdmissibleMatrix k (newtonTensor (k - 1) A) :=
  ⟨newtonTensor_isHermitian (k - 1) ((isKAdmissibleMatrix_iff k A).mp hA).1,
    fun _ hB ↦ trace_newtonTensor_mul_nonneg hk1 hkN hA hB⟩

/-- Every matrix $B \in \Gamma_k^*$ is positive semidefinite. -/
theorem IsDualKAdmissibleMatrix.posSemidef {k : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : IsDualKAdmissibleMatrix k B) : B.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hB.1, fun x ↦ ?_⟩
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ x i * x j
  have hP_psd : P.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_iff_transpose_eq_d.mpr (by ext i j; simp [P, mul_comm]), fun y ↦ ?_⟩
    have hval : dotProduct (star y) (P.mulVec y) = (∑ i : Fin N, x i * y i) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, P, Matrix.of_apply, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hval]; exact sq_nonneg _
  have htr_nonneg : 0 ≤ (B * P).trace := hB.2 P (Matrix.PosSemidef.isKAdmissibleMatrix hP_psd)
  have htr_eq : (B * P).trace = dotProduct (star x) (B.mulVec x) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.of_apply, star_trivial,
      dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [← htr_eq]

/-- Perturbing $B \in \Gamma_k^*$ by $\varepsilon I$ ($\varepsilon > 0$) yields a strictly
positive definite matrix in $\Gamma_k^*$. -/
theorem IsDualKAdmissibleMatrix.add_smul_one {k : ℕ} (hk1 : 1 ≤ k)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : IsDualKAdmissibleMatrix k B)
    {ε : ℝ} (hε : 0 < ε) :
    IsDualKAdmissibleMatrix k (B + ε • (1 : Matrix (Fin N) (Fin N) ℝ)) ∧
      (B + ε • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  have hsym : (B + ε • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian :=
    isHermitian_iff_transpose_eq_d.mpr (by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
        isHermitian_iff_transpose_eq_d.mp hB.1])
  have hdual : IsDualKAdmissibleMatrix k (B + ε • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    refine ⟨hsym, fun A hA ↦ ?_⟩
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact add_nonneg (hB.2 A hA) (mul_nonneg hε.le ((isDualKAdmissibleMatrix_one hk1).2 A hA))
  have hpd : (B + ε • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx ↦ ?_⟩
    have hB_ge : 0 ≤ dotProduct (star x) (B.mulVec x) := hB.posSemidef.dotProduct_mulVec_nonneg x
    have hsplit : dotProduct (star x) ((B + ε • (1 : Matrix (Fin N) (Fin N) ℝ)).mulVec x) =
        dotProduct (star x) (B.mulVec x) + ε * dotProduct x x := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, star_trivial]
    have hxx : 0 < dotProduct x x := by
      have hex : ∃ i : Fin N, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hle : x i₀ * x i₀ ≤ ∑ i : Fin N, x i * x i :=
        Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀)
      simpa [dotProduct] using lt_of_lt_of_le (mul_self_pos.mpr hi₀) hle
    rw [hsplit]; linarith [mul_pos hε hxx]
  exact ⟨hdual, hpd⟩

/-- **Conic duality (bipolar theorem) for $\overline{\Gamma}_k$**: for $1 \le k \le N$ and real
symmetric $A$, $A \in \overline{\Gamma}_k$ if and only if $\mathrm{tr}(B A) \ge 0$ for every
strictly positive definite matrix $B \in \Gamma_k^*$. -/
theorem isKAdmissibleMatrix_iff_forall_dual {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    IsKAdmissibleMatrix k A ↔
      ∀ B : Matrix (Fin N) (Fin N) ℝ,
        IsDualKAdmissibleMatrix k B → B.PosDef → 0 ≤ (B * A).trace := by
  constructor
  · intro hAdm B hB _; exact hB.2 A hAdm
  · intro hforall
    by_contra hnot
    let toE : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin N) :=
      { toFun := fun M ↦ WithLp.toLp 2 (fun p : Fin N × Fin N ↦ M p.1 p.2)
        map_add' := fun _ _ ↦ by ext p; rfl
        map_smul' := fun _ _ ↦ by ext p; rfl }
    let ofE : EuclideanSpace ℝ (Fin N × Fin N) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
      { toFun := fun v i j ↦ v (i, j)
        map_add' := fun _ _ ↦ by ext i j; rfl
        map_smul' := fun _ _ ↦ by ext i j; rfl }
    have hof_to : ∀ M, ofE (toE M) = M := fun M ↦ by ext i j; rfl
    have hof_cont : Continuous ofE :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (EuclideanSpace.proj (i, j)).continuous
    let K : Set (EuclideanSpace ℝ (Fin N × Fin N)) := {v | IsKAdmissibleMatrix k (ofE v)}
    have hK_conv : Convex ℝ K := by
      intro v₁ hv₁ v₂ hv₂ a b ha hb hab
      change IsKAdmissibleMatrix k (ofE (a • v₁ + b • v₂))
      rw [map_add, map_smul, map_smul]
      exact convex_isKAdmissibleMatrix hkN hv₁ hv₂ ha hb hab
    have hK_closed : IsClosed K := (isClosed_isKAdmissibleMatrix k).preimage hof_cont
    have hA_notK : toE A ∉ K := by
      intro hmem
      change IsKAdmissibleMatrix k (ofE (toE A)) at hmem
      rw [hof_to] at hmem; exact hnot hmem
    obtain ⟨f, u, hltA, hgtK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hA_notK
    have hu_neg : u < 0 := by
      have h0K : (0 : EuclideanSpace ℝ (Fin N × Fin N)) ∈ K := by
        change IsKAdmissibleMatrix k (ofE 0); rw [map_zero]; exact isKAdmissibleMatrix_zero k
      simpa using hgtK 0 h0K
    have hfA_neg : f (toE A) < 0 := hltA.trans hu_neg
    have hf_cone : ∀ M : Matrix (Fin N) (Fin N) ℝ,
        IsKAdmissibleMatrix k M → 0 ≤ f (toE M) := by
      intro M hM
      by_contra hneg; push Not at hneg
      set t : ℝ := (|u| + 1) / (-f (toE M))
      have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
      have htM : toE (t • M) ∈ K := by
        change IsKAdmissibleMatrix k (ofE (toE (t • M))); rw [hof_to]; exact hM.smulPV ht_pos.le
      have hgt := hgtK (toE (t • M)) htM
      rw [map_smul, map_smul, smul_eq_mul] at hgt
      have hprod : t * f (toE M) = -(|u| + 1) := by
        have hne : -f (toE M) ≠ 0 := by linarith
        simp only [t]
        have : (|u| + 1) / (-f (toE M)) * f (toE M) =
            -((|u| + 1) / (-f (toE M)) * (-f (toE M))) := by ring
        rw [this, div_mul_cancel₀ _ hne]
      rw [hprod] at hgt; linarith [neg_abs_le u]
    let B_raw : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ f (toE (Matrix.single j i 1))
    have hrep_raw : ∀ M : Matrix (Fin N) (Fin N) ℝ,
        (B_raw * M).trace = f (toE M) := fun M ↦ by
      have hdecomp : M = ∑ i : Fin N, ∑ j : Fin N, M j i • Matrix.single j i (1 : ℝ) := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul]
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro j _ hj; simp [hj]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      conv_rhs => rw [hdecomp]
      simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        B_raw, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    let B₀ : Matrix (Fin N) (Fin N) ℝ := ((1 : ℝ) / 2) • (B_raw + B_rawᵀ)
    have hB₀_sym : B₀.IsHermitian := isHermitian_iff_transpose_eq_d.mpr (by
      simp only [B₀, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
        add_comm])
    have hB₀_tr : ∀ M : Matrix (Fin N) (Fin N) ℝ, M.IsHermitian →
        (B₀ * M).trace = f (toE M) := fun M hM ↦ by
      have hMtr : Mᵀ = M := isHermitian_iff_transpose_eq_d.mp hM
      have htr_swap : (B_rawᵀ * M).trace = (B_raw * M).trace := by
        calc (B_rawᵀ * M).trace = ((B_rawᵀ * M)ᵀ).trace := (Matrix.trace_transpose _).symm
          _ = (Mᵀ * B_raw).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = (M * B_raw).trace := by rw [hMtr]
          _ = (B_raw * M).trace := Matrix.trace_mul_comm M B_raw
      simp only [B₀, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
        smul_eq_mul, htr_swap, hrep_raw]; ring
    have hB₀_dual : IsDualKAdmissibleMatrix k B₀ :=
      ⟨hB₀_sym, fun M hM ↦ by
        rw [hB₀_tr M ((isKAdmissibleMatrix_iff k M).mp hM).1]; exact hf_cone M hM⟩
    have hB₀A_neg : (B₀ * A).trace < 0 := by rw [hB₀_tr A hA]; exact hfA_neg
    set ε : ℝ := -(B₀ * A).trace / (2 * (|A.trace| + 1))
    have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
    obtain ⟨hBε_dual, hBε_pd⟩ := hB₀_dual.add_smul_one hk1 hε_pos
    have hge := hforall (B₀ + ε • 1) hBε_dual hBε_pd
    rw [Matrix.add_mul, Matrix.trace_add,
      show (ε • (1 : Matrix (Fin N) (Fin N) ℝ)) * A = ε • A by simp,
      Matrix.trace_smul, smul_eq_mul] at hge
    have hε_bound : ε * A.trace ≤ -(B₀ * A).trace / 2 := by
      have h1 : ε * A.trace ≤ ε * (|A.trace| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self A.trace]) hε_pos.le
      have h2 : ε * (|A.trace| + 1) = -(B₀ * A).trace / 2 := by
        have hne : |A.trace| + 1 ≠ 0 := by positivity
        simp only [ε]; field_simp [hne]
      linarith
    linarith

end ConicDuality

end TauCeti.PDE
