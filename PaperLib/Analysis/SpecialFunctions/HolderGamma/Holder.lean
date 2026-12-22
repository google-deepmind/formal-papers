module

public import PaperLib.Analysis.SpecialFunctions.HolderGamma.Transfer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Hölder's Theorem for the Digamma and Euler Gamma Functions

Building on `PaperLib.Analysis.SpecialFunctions.HolderGamma.Transfer`, this module proves
Hölder's theorem (1887): `Complex.digamma`, `Complex.Gamma`, and `z ↦ (Complex.Gamma z)⁻¹` are
differentially transcendental over `ℂ(z)` on `{z : ℂ | 0 < z.re}` (and hence on `Set.univ`).

## Main declarations

* `Complex.isDiffTransOn_digamma_re_pos`, `Complex.not_isDiffAlgOn_digamma_re_pos`.
* `Complex.isDiffTransOn_Gamma_re_pos`, `Complex.not_isDiffAlgOn_Gamma_re_pos`,
  `Complex.isDiffTransOn_Gamma_univ`.
* `Complex.isDiffTransOn_inv_Gamma_re_pos`, `Complex.isDiffTransOn_inv_Gamma`.

## References

* Sebastian Eterović, Adele Padgett, *Some equations involving the gamma function*,
  arXiv:2310.01658 (2023) (source licensed under CC BY 4.0).
-/
public section
open Filter Set Topology
namespace Complex

private theorem ratFunc_algebraMap_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p ≠ 0 := by
  rw [← map_zero (algebraMap (Polynomial ℂ) (RatFunc ℂ))]
  exact (RatFunc.algebraMap_injective ℂ).ne hp

private theorem finite_roots_poly {p : Polynomial ℂ} (hp : p ≠ 0) :
    {z : ℂ | p.eval z = 0}.Finite :=
  (p.roots.toFinset.finite_toSet).subset fun _ hz ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hz)

private theorem poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := map_sum (Polynomial.lcoeff ℂ k) f s

private theorem iteratedDeriv_inv_eq (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv k (fun w : ℂ ↦ w⁻¹) z = (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun w : ℂ ↦ w⁻¹) =ᶠ[𝓝 z]
        fun w ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) / w ^ (k + 1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨{0}ᶜ, isOpen_compl_singleton.mem_nhds hz,
        fun _ hw ↦ ih hw⟩
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * z ^ k) z := by
      simpa using hasDerivAt_pow (k + 1) z
    have hdiv : HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) / w ^ (k + 1))
        ((0 * z ^ (k + 1) - ((-1 : ℂ) ^ k * (k.factorial : ℂ)) * (((k + 1 : ℕ) : ℂ) * z ^ k)) /
          (z ^ (k + 1)) ^ 2) z := (hasDerivAt_const z _).div hpow (pow_ne_zero (k + 1) hz)
    rw [iteratedDeriv_succ, hev.deriv_eq, hdiv.deriv]
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hz]; ring

private theorem ne_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z ≠ -(n : ℂ) := fun hn ↦ by
  have hre := congrArg Complex.re hn; simp only [neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem analyticAt_digamma_of_re_pos {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ digamma z := by
  have ha := analyticAt_Gamma (ne_neg_nat_of_re_pos hz)
  simpa [digamma_def, logDeriv] using ha.deriv.div ha (Gamma_ne_zero_of_re_pos hz)

private theorem iteratedDeriv_digamma_add_one (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv k digamma (z + 1) =
      iteratedDeriv k digamma z + (-1 : ℂ) ^ k * (k.factorial : ℂ) / z ^ (k + 1) := by
  have hev : (fun w ↦ digamma (w + 1)) =ᶠ[𝓝 z] digamma + (fun w ↦ w⁻¹) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{w : ℂ | 0 < w.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz,
      fun w hw ↦ digamma_apply_add_one w (ne_neg_nat_of_re_pos hw)⟩
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have h1 := (hev.iteratedDeriv k).eq_of_nhds
  rw [congrFun (iteratedDeriv_comp_add_const k digamma 1) z] at h1
  have hinv_an : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) z := analyticAt_id.inv hz0
  rw [h1, iteratedDeriv_add ((analyticAt_digamma_of_re_pos hz).contDiffAt.of_le le_top)
    (hinv_an.contDiffAt.of_le le_top), iteratedDeriv_inv_eq k hz0]

private noncomputable def polyShift : Polynomial ℂ ≃+* Polynomial ℂ where
  toFun p := p.comp (Polynomial.X + 1); invFun p := p.comp (Polynomial.X - 1)
  left_inv p := by simp [Polynomial.comp_assoc]
  right_inv p := by simp [Polynomial.comp_assoc]
  map_mul' p q := Polynomial.mul_comp p q _; map_add' _ _ := Polynomial.add_comp

private theorem polyShift_eval (p : Polynomial ℂ) (z : ℂ) :
    (polyShift p).eval z = p.eval (z + 1) := by simp [polyShift, Polynomial.eval_comp]

private noncomputable def ratShiftHom : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.mapRingHom polyShift.toRingHom fun _ hp ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
    nonZeroDivisors.ne_zero hp (polyShift.injective (by simpa using h0))

private theorem ratShiftHom_algebraMap (p : Polynomial ℂ) :
    ratShiftHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyShift p) := by
  simpa [ratShiftHom, RatFunc.coe_mapRingHom_eq_coe_map] using RatFunc.map_apply_div
    polyShift.toRingHom (fun _ hp ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hp (polyShift.injective (by simpa using h0))) p 1

private theorem ratShiftHom_C (c : ℂ) : ratShiftHom (RatFunc.C c) = RatFunc.C c := by
  have h := ratShiftHom_algebraMap (Polynomial.C c)
  rw [show polyShift (Polynomial.C c) = Polynomial.C c by simp [polyShift]] at h
  simpa only [← RatFunc.algebraMap_C] using h

private theorem exists_eq_C_of_ratShift_eq {a : RatFunc ℂ} (ha : ratShiftHom a = a) :
    ∃ c : ℂ, a = RatFunc.C c := by
  have hnum_denom : polyShift a.num * a.denom = a.num * polyShift a.denom := by
    have h1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyShift a.num) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyShift a.denom) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) a.num /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) a.denom := by
      rw [← ratShiftHom_algebraMap, ← ratShiftHom_algebraMap, ← map_div₀, RatFunc.num_div_denom, ha]
    have hps_ne : polyShift a.denom ≠ 0 := by
      rw [← map_zero polyShift]; exact polyShift.injective.ne (RatFunc.denom_ne_zero a)
    rw [div_eq_div_iff (ratFunc_algebraMap_ne_zero hps_ne)
      (ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero a)), ← map_mul, ← map_mul] at h1
    exact RatFunc.algebraMap_injective ℂ h1
  obtain ⟨N, hN⟩ := ((finite_roots_poly (RatFunc.denom_ne_zero a)).preimage
    Nat.cast_injective.injOn).bddAbove.imp fun N hN n (hn : N + 1 ≤ n) h0 ↦
      (Nat.lt_succ_self N).not_ge (hn.trans (hN h0))
  let c : ℂ := a.num.eval ((N + 1 : ℕ) : ℂ) / a.denom.eval ((N + 1 : ℕ) : ℂ)
  have hstep (k : ℕ) :
      a.num.eval ((N + 1 + k : ℕ) : ℂ) = c * a.denom.eval ((N + 1 + k : ℕ) : ℂ) := by
    induction k with
    | zero => exact (div_mul_cancel₀ _ (hN (N + 1) le_rfl)).symm
    | succ k ih =>
      have hev := congrArg (Polynomial.eval ((N + 1 + k : ℕ) : ℂ)) hnum_denom
      simp only [Polynomial.eval_mul, polyShift_eval] at hev
      rw [show ((N + 1 + k : ℕ) : ℂ) + 1 = ((N + 1 + (k + 1) : ℕ) : ℂ) by push_cast; ring,
        ih] at hev
      exact mul_right_cancel₀ (hN (N + 1 + k) (Nat.le_add_right _ _)) (by linear_combination hev)
  have hpoly0 : a.num - Polynomial.C c * a.denom = 0 := by
    by_contra hne
    exact (Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((N + 1 + k : ℕ) : ℂ))
      (fun j k hjk ↦ by have := Nat.cast_injective hjk; omega) fun k ↦ by
        change (a.num - Polynomial.C c * a.denom).eval ((N + 1 + k : ℕ) : ℂ) = 0
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hstep k, sub_self])
      (finite_roots_poly hne)
  exact ⟨c, by rw [← RatFunc.num_div_denom a, sub_eq_zero.mp hpoly0, map_mul,
    mul_div_cancel_right₀ _ (ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero a)),
    RatFunc.algebraMap_C]⟩

private theorem not_ratShift_sub_eq_sum_inv_pow {m : ℕ} (a : RatFunc ℂ) (b : Fin (m + 1) → ℂ)
    (hb : ∃ j : Fin (m + 1), b j ≠ 0)
    (heq : ratShiftHom a - a = ∑ j : Fin (m + 1), RatFunc.C (b j) / RatFunc.X ^ (j.val + 1)) :
    False := by
  let R : Polynomial ℂ := ∑ j : Fin (m + 1), Polynomial.C (b j) * Polynomial.X ^ (m - j.val)
  have hR_ne : R ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hb; intro h0
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (m - j₀.val)) h0
    rw [poly_coeff_finset_sum, Polynomial.coeff_zero, Finset.sum_eq_single j₀] at hc
    · simp [hj₀] at hc
    · intro j _ hjj₀; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (fun h ↦ hjj₀ (Fin.ext (by omega))), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ j₀))
  have hR_deg : R.natDegree ≤ m := (Polynomial.natDegree_sum_le _ _).trans
    (Finset.sup_le fun _ _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans (by simp))
  have hrhs : (∑ j : Fin (m + 1), RatFunc.C (b j) / RatFunc.X ^ (j.val + 1)) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) R /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ (m + 1)) := by
    rw [eq_div_iff (ratFunc_algebraMap_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)),
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      show (RatFunc.X : RatFunc ℂ) ^ (m + 1) = RatFunc.X ^ (j.val + 1) * RatFunc.X ^ (m - j.val) by
        rw [← pow_add, show (j.val + 1) + (m - j.val) = m + 1 by omega]]
    field_simp [pow_ne_zero (j.val + 1) (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℂ) ≠ 0)]
  rw [hrhs] at heq
  let u := a.num; let v := a.denom; have hv_ne : v ≠ 0 := RatFunc.denom_ne_zero a
  have hps_ne : polyShift v ≠ 0 := by rw [← map_zero polyShift]; exact polyShift.injective.ne hv_ne
  have hstar : (polyShift u * v - u * polyShift v) * Polynomial.X ^ (m + 1) =
      R * (polyShift v * v) := by
    have hlhs : ratShiftHom a - a =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyShift u * v - u * polyShift v) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyShift v * v) := by
      rw [show ratShiftHom a = algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyShift u) /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyShift v) by
          rw [← ratShiftHom_algebraMap, ← ratShiftHom_algebraMap, ← map_div₀,
            RatFunc.num_div_denom],
        show a = algebraMap (Polynomial ℂ) (RatFunc ℂ) u /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) v from (RatFunc.num_div_denom a).symm,
        div_sub_div _ _ (ratFunc_algebraMap_ne_zero hps_ne) (ratFunc_algebraMap_ne_zero hv_ne),
        map_sub, map_mul, map_mul, map_mul]; ring
    rw [hlhs, div_eq_div_iff (ratFunc_algebraMap_ne_zero (mul_ne_zero hps_ne hv_ne))
      (ratFunc_algebraMap_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)),
      ← map_mul, ← map_mul] at heq
    exact RatFunc.algebraMap_injective ℂ heq
  by_cases hroots : v.roots = 0
  · have hv_deg : v.natDegree = 0 := by
      by_contra hpos
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root v (by
        rw [Polynomial.degree_eq_natDegree hv_ne]; exact_mod_cast hpos)
      have hmem : r ∈ v.roots := (Polynomial.mem_roots hv_ne).mpr hr; simp [hroots] at hmem
    rw [show polyShift v = v by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg]; simp [polyShift]] at hstar
    have hfac : (polyShift u - u) * Polynomial.X ^ (m + 1) = R * v :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hstar :
        ((polyShift u - u) * Polynomial.X ^ (m + 1) - R * v) * v = 0)).resolve_right hv_ne)
    have hdiff_ne : polyShift u - u ≠ 0 := fun h0 ↦
      (mul_eq_zero.mp (by rw [← hfac, h0, zero_mul] : R * v = 0)).elim hR_ne hv_ne
    have hdeg_lhs := Polynomial.natDegree_mul hdiff_ne (pow_ne_zero (m + 1) Polynomial.X_ne_zero)
    rw [Polynomial.natDegree_X_pow, hfac, Polynomial.natDegree_mul hR_ne hv_ne, hv_deg] at hdeg_lhs
    omega
  · obtain ⟨p, hpS, hp_max⟩ := v.roots.toFinset.exists_max_image Complex.re
      (Finset.ne_empty_iff_nonempty.mp fun h0 ↦ hroots (Multiset.toFinset_eq_empty.mp h0))
    obtain ⟨q, hqS, hq_min⟩ := v.roots.toFinset.exists_min_image Complex.re ⟨p, hpS⟩
    have hcop_eval (z : ℂ) (hz : v.eval z = 0) : u.eval z ≠ 0 := fun hu0 ↦ by
      obtain ⟨s, t, hst⟩ := RatFunc.isCoprime_num_denom a
      have h1 := congrArg (Polynomial.eval z) hst; simp [u, v, hz, hu0] at h1
    have hp_root : v.eval p = 0 := (Polynomial.mem_roots hv_ne).mp (Multiset.mem_toFinset.mp hpS)
    have hq_root : v.eval q = 0 := (Polynomial.mem_roots hv_ne).mp (Multiset.mem_toFinset.mp hqS)
    have hp_shift : (polyShift v).eval p ≠ 0 := fun h0 ↦ by
      rw [polyShift_eval] at h0
      have hle := hp_max (p + 1) (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hv_ne).mpr h0))
      simp at hle; linarith
    have hp0 : p = 0 := by
      have hev := congrArg (Polynomial.eval p) hstar
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        hp_root, mul_zero, zero_sub, neg_mul] at hev
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (by linear_combination -hev :
        u.eval p * (polyShift v).eval p * p ^ (m + 1) = 0)).resolve_left
        (mul_ne_zero (hcop_eval p hp_root) hp_shift))
    have hq_shift : v.eval (q - 1) ≠ 0 := fun h0 ↦ by
      have hle := hq_min (q - 1) (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hv_ne).mpr h0))
      simp at hle; linarith
    have hq1 : q = 1 := by
      have hev := congrArg (Polynomial.eval (q - 1)) hstar
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        polyShift_eval, sub_add_cancel, hq_root, mul_zero, zero_mul, sub_zero] at hev
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev).resolve_left
        (mul_ne_zero (hcop_eval q hq_root) hq_shift)))
    have hle : q.re ≤ p.re := hp_max q hqS; rw [hp0, hq1] at hle; simp at hle; linarith

private noncomputable def shiftTerm {m : ℕ} (k : Fin (m + 1)) : RatFunc ℂ :=
  RatFunc.C ((-1 : ℂ) ^ k.val * (k.val.factorial : ℂ)) / RatFunc.X ^ (k.val + 1)

private noncomputable def shiftMvPoly (m : ℕ) :
    MvPolynomial (Fin (m + 1)) (RatFunc ℂ) →+* MvPolynomial (Fin (m + 1)) (RatFunc ℂ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp ratShiftHom)
    fun k : Fin (m + 1) ↦ MvPolynomial.X k + MvPolynomial.C (shiftTerm k)

private theorem coeff_shiftMvPoly_monomial {m : ℕ} (M N : Fin (m + 1) →₀ ℕ) (a : RatFunc ℂ) :
    (shiftMvPoly m (MvPolynomial.monomial M a)).coeff N =
      if N ≤ M then ratShiftHom a * ∏ j : Fin (m + 1),
        (((M j).choose (N j) : ℕ) : RatFunc ℂ) * shiftTerm j ^ (M j - N j)
      else 0 := by
  classical
  have hprod : shiftMvPoly m (MvPolynomial.monomial M a) = MvPolynomial.C (ratShiftHom a) *
      ∏ j : Fin (m + 1), (MvPolynomial.X j + MvPolynomial.C (shiftTerm j)) ^ (M j) := by
    simp only [shiftMvPoly, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
    congr 1; rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hexpand (j : Fin (m + 1)) : (MvPolynomial.X j + MvPolynomial.C (shiftTerm j)) ^ (M j) =
      ∑ r ∈ Finset.range (M j + 1),
        MvPolynomial.C ((((M j).choose r : ℕ) : RatFunc ℂ) * shiftTerm j ^ (M j - r)) *
          MvPolynomial.X j ^ r := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul, map_pow, map_natCast]; ring
  have hterm (f : Fin (m + 1) → ℕ) :
      (∏ j : Fin (m + 1), MvPolynomial.C ((((M j).choose (f j) : ℕ) : RatFunc ℂ) *
        shiftTerm j ^ (M j - f j)) * MvPolynomial.X j ^ (f j)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f)
          (∏ j : Fin (m + 1),
            (((M j).choose (f j) : ℕ) : RatFunc ℂ) * shiftTerm j ^ (M j - f j)) := by
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
  rw [hprod, MvPolynomial.coeff_C_mul]; simp_rw [hexpand]
  rw [Finset.prod_univ_sum (t := fun j : Fin (m + 1) ↦ Finset.range (M j + 1)),
    MvPolynomial.coeff_sum]; simp_rw [hterm, MvPolynomial.coeff_monomial]
  by_cases hNM : N ≤ M
  · rw [ite_eq_left hNM, Finset.sum_eq_single (fun j : Fin (m + 1) ↦ N j)]
    · rw [ite_eq_left (by ext j; rfl)]
    · intro f _ hf; refine ite_eq_right fun hEq ↦ hf ?_
      funext j; simpa using (congrArg (fun d : Fin (m + 1) →₀ ℕ ↦ d j) hEq).symm
    · intro h; exact False.elim (h (Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hNM j))))
  · rw [ite_eq_right hNM, Finset.sum_eq_zero fun f hf ↦ ite_eq_right fun hEq ↦ hNM fun j ↦ ?_,
      mul_zero]
    have hj : N j = f j := by simpa using congrArg (fun d : Fin (m + 1) →₀ ℕ ↦ d j) hEq
    have hlt := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf j); omega

private theorem coeff_shiftMvPoly_monomial_top {m : ℕ} {M N : Fin (m + 1) →₀ ℕ} {a : RatFunc ℂ}
    (hdeg : M.sum (fun _ k ↦ k) ≤ N.sum (fun _ k ↦ k)) :
    (shiftMvPoly m (MvPolynomial.monomial M a)).coeff N = if N = M then ratShiftHom a else 0 := by
  rw [coeff_shiftMvPoly_monomial]
  by_cases hEq : N = M; · subst hEq; simp
  rw [ite_eq_right hEq]; split_ifs with hle
  · exfalso; apply hEq; ext j
    have hsum_eq : ∑ i : Fin (m + 1), N i = ∑ i : Fin (m + 1), M i :=
      le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i) (by simpa [Finsupp.sum_fintype] using hdeg)
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum_eq j (Finset.mem_univ j)
  · rfl

private theorem coeff_shiftMvPoly_monomial_subtop {m : ℕ} {M N : Fin (m + 1) →₀ ℕ} {a : RatFunc ℂ}
    (hdeg : N.sum (fun _ k ↦ k) + 1 = M.sum (fun _ k ↦ k)) :
    (shiftMvPoly m (MvPolynomial.monomial M a)).coeff N =
      ∑ j : Fin (m + 1), if M = N + Finsupp.single j 1 then
        ratShiftHom a * ((M j : ℕ) : RatFunc ℂ) * shiftTerm j else 0 := by
  classical
  rw [coeff_shiftMvPoly_monomial]
  by_cases hle : N ≤ M
  · rw [ite_eq_left hle]
    have hsum_sub : ∑ i : Fin (m + 1), (M i - N i) = 1 := by
      have h1 : ∑ i : Fin (m + 1), N i + ∑ i : Fin (m + 1), (M i - N i) =
          ∑ i : Fin (m + 1), M i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (hle i)
      have h2 : ∑ i : Fin (m + 1), N i + 1 = ∑ i : Fin (m + 1), M i := by
        simpa [Finsupp.sum_fintype] using hdeg
      omega
    obtain ⟨r, -, hr_pos⟩ : ∃ r ∈ (Finset.univ : Finset (Fin (m + 1))), 0 < M r - N r := by
      by_contra h; push Not at h
      have := Finset.sum_eq_zero (s := Finset.univ) fun i hi ↦ Nat.eq_zero_of_le_zero (h i hi)
      omega
    have hr_one : M r - N r = 1 := by
      have := Finset.single_le_sum (f := fun k ↦ M k - N k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ r); omega
    have hother (i : Fin (m + 1)) (hi : i ≠ r) : M i - N i = 0 := by
      have := Finset.sum_le_sum_of_subset (Finset.subset_univ ({r, i} : Finset (Fin (m + 1))))
        (f := fun k ↦ M k - N k)
      rw [Finset.sum_pair hi.symm] at this; omega
    have hM_eq : M = N + Finsupp.single r 1 := by
      ext i; by_cases hi : i = r
      · subst hi; have := hle i; simp [Finsupp.single_eq_same]; omega
      · have := hother i hi; have := hle i; simp [Finsupp.single_eq_of_ne hi]; omega
    rw [Finset.sum_eq_single r]
    · rw [ite_eq_left hM_eq, Finset.prod_eq_single r]
      · have hMr : M r = N r + 1 := by simpa using congrArg (fun d : Fin (m + 1) →₀ ℕ ↦ d r) hM_eq
        rw [hr_one, pow_one, hMr, Nat.choose_succ_self_right, mul_assoc]
      · intro j _ hjr
        simp [show M j = N j by have := hother j hjr; have := hle j; omega]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    · intro j _ hjr; refine ite_eq_right fun hMj ↦ ?_
      have h1 := congrArg (fun d : Fin (m + 1) →₀ ℕ ↦ d j) (hM_eq.symm.trans hMj)
      simp [Finsupp.single_eq_of_ne hjr] at h1
    · intro h; exact False.elim (h (Finset.mem_univ r))
  · rw [ite_eq_right hle]; symm
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hM ↦ hle fun i ↦ by rw [hM]; simp

private theorem ratFunc_denom_eval_ne_zero_and_eval_eq {z : ℂ} {r : RatFunc ℂ}
    {p q : Polynomial ℂ} (hq : q.eval z ≠ 0)
    (hr : r = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q) :
    r.denom.eval z ≠ 0 ∧ RatFunc.eval (RingHom.id ℂ) z r = p.eval z / q.eval z := by
  have hq_ne : q ≠ 0 := fun h0 ↦ hq (by rw [h0, Polynomial.eval_zero])
  have hdiv : algebraMap (Polynomial ℂ) (RatFunc ℂ) r.num /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) r.denom =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
    rw [RatFunc.num_div_denom, hr]
  rw [div_eq_div_iff (ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero r))
    (ratFunc_algebraMap_ne_zero hq_ne), ← map_mul, ← map_mul] at hdiv
  have hev := congrArg (Polynomial.eval z) (RatFunc.algebraMap_injective ℂ hdiv)
  simp only [Polynomial.eval_mul] at hev
  have hden : r.denom.eval z ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hev
    have hnum0 : r.num.eval z = 0 := (mul_eq_zero.mp hev).resolve_right hq
    obtain ⟨s, t, hst⟩ := RatFunc.isCoprime_num_denom r
    have h1 := congrArg (Polynomial.eval z) hst; simp [h0, hnum0] at h1
  exact ⟨hden, by change r.num.eval z / r.denom.eval z = _; rw [div_eq_div_iff hden hq]; exact hev⟩

private theorem ratFunc_add_eq (a b : RatFunc ℂ) :
    a + b = algebraMap (Polynomial ℂ) (RatFunc ℂ) (a.num * b.denom + a.denom * b.num) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (a.denom * b.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom a, ← RatFunc.num_div_denom b]
  rw [div_add_div _ _ (ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero a))
    (ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero b)), map_add, map_mul, map_mul, map_mul]

private theorem ratFunc_mul_eq (a b : RatFunc ℂ) :
    a * b = algebraMap (Polynomial ℂ) (RatFunc ℂ) (a.num * b.num) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (a.denom * b.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom a, ← RatFunc.num_div_denom b]
  rw [div_mul_div_comm, map_mul, map_mul]

private def regularAt (z : ℂ) : Subring (RatFunc ℂ) where
  carrier := {r : RatFunc ℂ | r.denom.eval z ≠ 0}
  zero_mem' := (ratFunc_denom_eval_ne_zero_and_eval_eq (p := 0) (q := 1) (by simp) (by simp)).1
  one_mem' := (ratFunc_denom_eval_ne_zero_and_eval_eq (p := 1) (q := 1) (by simp) (by simp)).1
  add_mem' {a b} ha hb := (ratFunc_denom_eval_ne_zero_and_eval_eq
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero ha hb) (ratFunc_add_eq a b)).1
  neg_mem' {a} ha := (ratFunc_denom_eval_ne_zero_and_eval_eq ha (by
    conv_lhs => rw [← RatFunc.num_div_denom a]
    rw [map_neg, neg_div])).1
  mul_mem' {a b} ha hb := (ratFunc_denom_eval_ne_zero_and_eval_eq
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero ha hb) (ratFunc_mul_eq a b)).1

private noncomputable def evalRegularAt (z : ℂ) : regularAt z →+* ℂ where
  toFun r := RatFunc.eval (RingHom.id ℂ) z r.val
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by
    have ha : a.val.denom.eval z ≠ 0 := a.property
    have hb : b.val.denom.eval z ≠ 0 := b.property
    have h := (ratFunc_denom_eval_ne_zero_and_eval_eq
      (by rw [Polynomial.eval_mul]; exact mul_ne_zero ha hb) (ratFunc_add_eq a.val b.val)).2
    change RatFunc.eval (RingHom.id ℂ) z (a.val + b.val) =
      a.val.num.eval z / a.val.denom.eval z + b.val.num.eval z / b.val.denom.eval z
    rw [h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul]
    field_simp [ha, hb]
  map_mul' a b := by
    have h := (ratFunc_denom_eval_ne_zero_and_eval_eq
      (by rw [Polynomial.eval_mul]; exact mul_ne_zero a.property b.property)
      (ratFunc_mul_eq a.val b.val)).2
    change RatFunc.eval (RingHom.id ℂ) z (a.val * b.val) =
      (a.val.num.eval z / a.val.denom.eval z) * (b.val.num.eval z / b.val.denom.eval z)
    rw [h, Polynomial.eval_mul, Polynomial.eval_mul, div_mul_div_comm]

private theorem ratShiftHom_regularAt {z : ℂ} (r : regularAt (z + 1)) :
    ratShiftHom r.val ∈ regularAt z ∧
      RatFunc.eval (RingHom.id ℂ) z (ratShiftHom r.val) = evalRegularAt (z + 1) r := by
  have hq : (polyShift r.val.denom).eval z ≠ 0 := by rw [polyShift_eval]; exact r.property
  have heq : ratShiftHom r.val = algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyShift r.val.num) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyShift r.val.denom) := by
    rw [← ratShiftHom_algebraMap, ← ratShiftHom_algebraMap, ← map_div₀, RatFunc.num_div_denom]
  obtain ⟨hden, hev⟩ := ratFunc_denom_eval_ne_zero_and_eval_eq hq heq
  exact ⟨hden, by rw [hev, polyShift_eval, polyShift_eval]; rfl⟩

private noncomputable def ratShiftReg (z : ℂ) : regularAt (z + 1) →+* regularAt z where
  toFun r := ⟨ratShiftHom r.val, (ratShiftHom_regularAt r).1⟩
  map_one' := Subtype.ext (map_one ratShiftHom); map_zero' := Subtype.ext (map_zero ratShiftHom)
  map_mul' a b := Subtype.ext (map_mul ratShiftHom a.val b.val)
  map_add' a b := Subtype.ext (map_add ratShiftHom a.val b.val)

private theorem shiftTerm_regularAt {m : ℕ} {z : ℂ} (hz : z ≠ 0) (k : Fin (m + 1)) :
    shiftTerm k ∈ regularAt z ∧ RatFunc.eval (RingHom.id ℂ) z (shiftTerm k) =
      (-1 : ℂ) ^ k.val * (k.val.factorial : ℂ) / z ^ (k.val + 1) := by
  have hq : (Polynomial.X ^ (k.val + 1) : Polynomial ℂ).eval z ≠ 0 := by
    rw [Polynomial.eval_pow, Polynomial.eval_X]; exact pow_ne_zero _ hz
  have heq : shiftTerm k =
      algebraMap (Polynomial ℂ) (RatFunc ℂ)
          (Polynomial.C ((-1 : ℂ) ^ k.val * (k.val.factorial : ℂ))) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ (k.val + 1)) := by
    rw [shiftTerm, RatFunc.algebraMap_C, map_pow, RatFunc.algebraMap_X]
  obtain ⟨hden, hev⟩ := ratFunc_denom_eval_ne_zero_and_eval_eq hq heq
  exact ⟨hden, by rw [hev, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]⟩

private noncomputable def evalDigammaAt {m : ℕ} (z : ℂ)
    (P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ)) : ℂ :=
  ∑ d ∈ P.support, RatFunc.eval (RingHom.id ℂ) z (P.coeff d) *
    d.prod (fun k e ↦ iteratedDeriv k.val digamma z ^ e)

private theorem evalDigammaAt_map_subtype {m : ℕ} (z : ℂ)
    (Q : MvPolynomial (Fin (m + 1)) (regularAt z)) :
    evalDigammaAt z (MvPolynomial.map (regularAt z).subtype Q) =
      MvPolynomial.eval₂ (evalRegularAt z)
        (fun k : Fin (m + 1) ↦ iteratedDeriv k.val digamma z) Q := by
  rw [evalDigammaAt, MvPolynomial.eval₂_eq']
  have hsupp : (MvPolynomial.map (regularAt z).subtype Q).support = Q.support := by
    ext d; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq]
    rw [← map_zero (regularAt z).subtype, (Subring.subtype_injective _).eq_iff]
  rw [hsupp]; exact Finset.sum_congr rfl fun d _ ↦ by
    rw [MvPolynomial.coeff_map, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl

private theorem exists_liftRegular {m : ℕ} {z : ℂ} (P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ))
    (hP : ∀ d ∈ P.support, P.coeff d ∈ regularAt z) :
    ∃ Q : MvPolynomial (Fin (m + 1)) (regularAt z),
      MvPolynomial.map (regularAt z).subtype Q = P := by
  classical
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d
    (if hd : d ∈ P.support then ⟨P.coeff d, hP d hd⟩ else 0), ?_⟩
  ext d; rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_eq_single d (fun _ _ h ↦ ite_eq_right h.symm) (fun h ↦ False.elim (h hd)),
      ite_eq_left rfl, dite_eq_left hd]; rfl
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h : d = b ↦ hd (h.symm ▸ hb), map_zero,
      MvPolynomial.notMem_support_iff.mp hd]

private def VanishesOnDigamma {m : ℕ} (P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ)) : Prop :=
  ∃ S : Set ℂ, S.Finite ∧ ∀ z : ℂ, 0 < z.re → z ∉ S →
    (∀ d ∈ P.support, P.coeff d ∈ regularAt z) → evalDigammaAt z P = 0

private theorem poles_finite {m : ℕ} (P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ)) :
    (⋃ d ∈ P.support, {z : ℂ | (P.coeff d).denom.eval z = 0}).Finite :=
  P.support.finite_toSet.biUnion fun d _ ↦ finite_roots_poly (RatFunc.denom_ne_zero (P.coeff d))

private theorem VanishesOnDigamma.C_mul {m : ℕ} {P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ)}
    (hP : VanishesOnDigamma P) (a : RatFunc ℂ) : VanishesOnDigamma (MvPolynomial.C a * P) := by
  obtain ⟨S, hS_fin, hS⟩ := hP
  refine ⟨S ∪ {z : ℂ | a.denom.eval z = 0} ∪
      ⋃ d ∈ P.support, {z : ℂ | (P.coeff d).denom.eval z = 0},
    (hS_fin.union (finite_roots_poly (RatFunc.denom_ne_zero a))).union (poles_finite P),
    fun z hz hzn _ ↦ ?_⟩
  have hPreg : ∀ d ∈ P.support, P.coeff d ∈ regularAt z := fun d hd h ↦
    hzn (Or.inr (Set.mem_iUnion₂.mpr ⟨d, hd, h⟩))
  obtain ⟨Q, rfl⟩ := exists_liftRegular P hPreg
  rw [show MvPolynomial.C a * MvPolynomial.map (regularAt z).subtype Q =
      MvPolynomial.map (regularAt z).subtype
        (MvPolynomial.C ⟨a, fun h ↦ hzn (Or.inl (Or.inr h))⟩ * Q) by
    rw [map_mul, MvPolynomial.map_C]; rfl,
    evalDigammaAt_map_subtype, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    ← evalDigammaAt_map_subtype, hS z hz (fun h ↦ hzn (Or.inl (Or.inl h))) hPreg, mul_zero]

private theorem VanishesOnDigamma.sub {m : ℕ} {P₁ P₂ : MvPolynomial (Fin (m + 1)) (RatFunc ℂ)}
    (hP₁ : VanishesOnDigamma P₁) (hP₂ : VanishesOnDigamma P₂) : VanishesOnDigamma (P₁ - P₂) := by
  obtain ⟨S₁, hS₁_fin, hS₁⟩ := hP₁; obtain ⟨S₂, hS₂_fin, hS₂⟩ := hP₂
  refine ⟨(S₁ ∪ S₂) ∪ ((⋃ d ∈ P₁.support, {z : ℂ | (P₁.coeff d).denom.eval z = 0}) ∪
      (⋃ d ∈ P₂.support, {z : ℂ | (P₂.coeff d).denom.eval z = 0})),
    (hS₁_fin.union hS₂_fin).union ((poles_finite P₁).union (poles_finite P₂)),
    fun z hz hzn _ ↦ ?_⟩
  have hP₁reg : ∀ d ∈ P₁.support, P₁.coeff d ∈ regularAt z := fun d hd h ↦
    hzn (Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨d, hd, h⟩)))
  have hP₂reg : ∀ d ∈ P₂.support, P₂.coeff d ∈ regularAt z := fun d hd h ↦
    hzn (Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨d, hd, h⟩)))
  obtain ⟨Q₁, rfl⟩ := exists_liftRegular P₁ hP₁reg; obtain ⟨Q₂, rfl⟩ := exists_liftRegular P₂ hP₂reg
  rw [← map_sub, evalDigammaAt_map_subtype, MvPolynomial.eval₂_sub,
    ← evalDigammaAt_map_subtype, ← evalDigammaAt_map_subtype,
    hS₁ z hz (fun h ↦ hzn (Or.inl (Or.inl h))) hP₁reg,
    hS₂ z hz (fun h ↦ hzn (Or.inl (Or.inr h))) hP₂reg, sub_self]

private theorem VanishesOnDigamma.shift {m : ℕ} {P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ)}
    (hP : VanishesOnDigamma P) : VanishesOnDigamma (shiftMvPoly m P) := by
  obtain ⟨S, hS_fin, hS⟩ := hP
  refine ⟨(fun z : ℂ ↦ z + 1) ⁻¹' (S ∪ ⋃ d ∈ P.support, {z : ℂ | (P.coeff d).denom.eval z = 0}),
    (hS_fin.union (poles_finite P)).preimage (add_left_injective (1 : ℂ)).injOn,
    fun z hz hzn _ ↦ ?_⟩
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hPreg : ∀ d ∈ P.support, P.coeff d ∈ regularAt (z + 1) := fun d hd h ↦
    hzn (Or.inr (Set.mem_iUnion₂.mpr ⟨d, hd, h⟩))
  obtain ⟨Q, rfl⟩ := exists_liftRegular P hPreg
  let shiftReg : MvPolynomial (Fin (m + 1)) (regularAt (z + 1)) →+*
      MvPolynomial (Fin (m + 1)) (regularAt z) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ratShiftReg z)) fun k : Fin (m + 1) ↦
      MvPolynomial.X k + MvPolynomial.C ⟨shiftTerm k, (shiftTerm_regularAt hz0 k).1⟩
  have hmap (R : MvPolynomial (Fin (m + 1)) (regularAt (z + 1))) :
      MvPolynomial.map (regularAt z).subtype (shiftReg R) =
        shiftMvPoly m (MvPolynomial.map (regularAt (z + 1)).subtype R) := by
    induction R using MvPolynomial.induction_on with
    | C _ =>
      simp only [shiftReg, shiftMvPoly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        MvPolynomial.map_C]; rfl
    | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X _ _ ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
      simp only [shiftReg, shiftMvPoly, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', map_add,
        MvPolynomial.map_C]; rfl
  have hev (R : MvPolynomial (Fin (m + 1)) (regularAt (z + 1))) :
      MvPolynomial.eval₂ (evalRegularAt z)
          (fun k : Fin (m + 1) ↦ iteratedDeriv k.val digamma z) (shiftReg R) =
        MvPolynomial.eval₂ (evalRegularAt (z + 1))
          (fun k : Fin (m + 1) ↦ iteratedDeriv k.val digamma (z + 1)) R := by
    induction R using MvPolynomial.induction_on with
    | C a =>
      simp only [shiftReg, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂_C]
      exact (ratShiftHom_regularAt a).2
    | add _ _ ha hb => rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ha, hb]
    | mul_X _ k ha =>
      rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ha]
      congr 1; simp only [shiftReg, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_C]
      change iteratedDeriv k.val digamma z + RatFunc.eval (RingHom.id ℂ) z (shiftTerm k) = _
      rw [(shiftTerm_regularAt hz0 k).2, iteratedDeriv_digamma_add_one k.val hz]
  rw [← hmap Q, evalDigammaAt_map_subtype, hev Q, ← evalDigammaAt_map_subtype]
  exact hS (z + 1) (by simp; linarith) (fun h ↦ hzn (Or.inl h)) hPreg

private theorem VanishesOnDigamma.eq_zero_of_C {m : ℕ} {a : RatFunc ℂ}
    (hC : VanishesOnDigamma (m := m) (MvPolynomial.C a)) : a = 0 := by
  by_contra ha
  have hnum_ne : a.num ≠ 0 := fun h0 ↦
    ha (by rw [← RatFunc.num_div_denom a, h0, map_zero, zero_div])
  obtain ⟨S, hS_fin, hS⟩ := hC
  have hT_fin : (S ∪ {z : ℂ | a.num.eval z = 0} ∪ {z : ℂ | a.denom.eval z = 0}).Finite :=
    (hS_fin.union (finite_roots_poly hnum_ne)).union (finite_roots_poly (RatFunc.denom_ne_zero a))
  have hpos_inf : (Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)).Infinite :=
    Set.infinite_range_of_injective fun i j h ↦ by have := Nat.cast_injective h; omega
  obtain ⟨z, ⟨n, rfl⟩, hzT⟩ := (hpos_inf.sdiff hT_fin).nonempty
  have hnumz : a.num.eval ((n + 1 : ℕ) : ℂ) ≠ 0 := fun h ↦ hzT (Or.inl (Or.inr h))
  have hdenz : a.denom.eval ((n + 1 : ℕ) : ℂ) ≠ 0 := fun h ↦ hzT (Or.inr h)
  have h0 := hS ((n + 1 : ℕ) : ℂ) (by rw [natCast_re]; positivity) (fun h ↦ hzT (Or.inl (Or.inl h)))
    fun d _ ↦ by
      by_cases hd0 : d = 0
      · subst hd0; rw [MvPolynomial.coeff_C, ite_eq_left rfl]; exact hdenz
      · rw [MvPolynomial.coeff_C, ite_eq_right hd0]; exact (regularAt _).zero_mem
  rw [show (MvPolynomial.C a : MvPolynomial (Fin (m + 1)) (RatFunc ℂ)) =
      MvPolynomial.map (regularAt ((n + 1 : ℕ) : ℂ)).subtype (MvPolynomial.C ⟨a, hdenz⟩) by
    rw [MvPolynomial.map_C]; rfl, evalDigammaAt_map_subtype, MvPolynomial.eval₂_C] at h0
  exact div_ne_zero hnumz hdenz h0

private noncomputable def topSupport {m : ℕ} (P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ)) :
    Finset (Fin (m + 1) →₀ ℕ) := P.support.filter fun M ↦ M.sum (fun _ k ↦ k) = P.totalDegree

private lemma coeff_shiftMvPoly_of_totalDegree_le {m d : ℕ}
    {P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ)} (hP_deg : P.totalDegree ≤ d)
    (N : Fin (m + 1) →₀ ℕ) (hN : d ≤ N.sum (fun _ k ↦ k)) :
    (shiftMvPoly m P).coeff N = ratShiftHom (P.coeff N) := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl fun M hM ↦ coeff_shiftMvPoly_monomial_top
    (((Finset.le_sup (f := fun M : Fin (m + 1) →₀ ℕ ↦ M.sum fun _ k ↦ k) hM).trans hP_deg).trans
      hN)]
  by_cases hNs : N ∈ P.support
  · rw [Finset.sum_eq_single N (fun _ _ hMN ↦ ite_eq_right (Ne.symm hMN))
      (fun h ↦ False.elim (h hNs)), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun M hM ↦ ite_eq_right fun hEq : N = M ↦ hNs (hEq ▸ hM)),
      MvPolynomial.notMem_support_iff.mp hNs, map_zero]

private lemma coeff_shiftMvPoly_subtop {m d : ℕ}
    {P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ)} (hP_deg : P.totalDegree ≤ d)
    (N : Fin (m + 1) →₀ ℕ) (hN_deg : N.sum (fun _ k ↦ k) + 1 = d) (cj : Fin (m + 1) → ℂ)
    (hcj : ∀ j : Fin (m + 1), P.coeff (N + Finsupp.single j 1) = RatFunc.C (cj j)) :
    (shiftMvPoly m P).coeff N = ratShiftHom (P.coeff N) +
      ∑ j : Fin (m + 1), RatFunc.C (cj j * ((N j + 1 : ℕ) : ℂ) *
        (-1 : ℂ) ^ j.val * (j.val.factorial : ℂ)) / RatFunc.X ^ (j.val + 1) := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  rw [← Finset.sum_filter_add_sum_filter_not P.support (fun M ↦ M.sum (fun _ k ↦ k) = d), add_comm]
  congr 1
  · rw [Finset.sum_congr rfl fun M hM ↦ by
      have hM_le : M.sum (fun _ k ↦ k) ≤ d :=
        (Finset.le_sup (f := fun M : Fin (m + 1) →₀ ℕ ↦ M.sum fun _ k ↦ k)
          (Finset.mem_filter.mp hM).1).trans hP_deg
      have hM_ne := (Finset.mem_filter.mp hM).2
      exact coeff_shiftMvPoly_monomial_top (by omega)]
    by_cases hNs : N ∈ P.support
    · rw [Finset.sum_eq_single N (fun _ _ hMN ↦ ite_eq_right (Ne.symm hMN))
        (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨hNs, by omega⟩))), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun M hM ↦
        ite_eq_right fun hEq : N = M ↦ hNs (hEq ▸ (Finset.mem_filter.mp hM).1)),
        MvPolynomial.notMem_support_iff.mp hNs, map_zero]
  · rw [Finset.sum_congr rfl (fun M hM ↦
      coeff_shiftMvPoly_monomial_subtop (by rw [(Finset.mem_filter.mp hM).2, hN_deg])),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hmem : N + Finsupp.single j 1 ∈ P.support
    · rw [Finset.sum_eq_single (N + Finsupp.single j 1) (fun _ _ hMne ↦ ite_eq_right hMne)
        (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨hmem, by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, hN_deg]⟩))), ite_eq_left rfl, hcj j, ratShiftHom_C]
      simp only [add_apply, Finsupp.single_eq_same, shiftTerm, map_mul, map_natCast,
        mul_div_assoc', mul_assoc]
    · rw [Finset.sum_eq_zero fun M hM ↦ ite_eq_right fun hEq : M = N + Finsupp.single j 1 ↦
        hmem (hEq ▸ (Finset.mem_filter.mp hM).1)]
      simp [show cj j = 0 from RatFunc.C_injective (by
        rw [← hcj j, MvPolynomial.notMem_support_iff.mp hmem, map_zero])]
/-! ### Hölder's theorem for `Complex.digamma`, `Complex.Gamma`, and `1 / Γ` -/

/-- **Hölder's theorem for the digamma function.** `Complex.digamma` is differentially
transcendental over `ℂ(z)` on the right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem isDiffTransOn_digamma_re_pos : IsDiffTransOn {z : ℂ | 0 < z.re} digamma := by
  classical
  rw [isDiffTransOn_iff_not_isDiffAlgOn, isDiffAlgOn_iff_exists_mvPolynomial_ratFunc]
  rintro ⟨m, P₀, hP₀_ne, hP₀_van⟩
  have hP₀_ker : VanishesOnDigamma P₀ := ⟨∅, Set.finite_empty, fun z hz _ hreg ↦ hP₀_van z hz hreg⟩
  have hex_deg : ∃ d : ℕ, ∃ P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ),
      P ≠ 0 ∧ VanishesOnDigamma P ∧ P.totalDegree = d := ⟨_, P₀, hP₀_ne, hP₀_ker, rfl⟩
  let d : ℕ := Nat.find hex_deg
  have hex_card : ∃ c : ℕ, ∃ P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ),
      P ≠ 0 ∧ VanishesOnDigamma P ∧ P.totalDegree = d ∧ (topSupport P).card = c :=
    let ⟨P, h1, h2, h3⟩ := Nat.find_spec hex_deg; ⟨(topSupport P).card, P, h1, h2, h3, rfl⟩
  let c : ℕ := Nat.find hex_card
  obtain ⟨P₁, hP₁_ne, hP₁_van, hP₁_deg, hP₁_card⟩ := Nat.find_spec hex_card
  obtain ⟨M₀, hM₀_supp, hM₀_max⟩ := P₁.support.exists_max_image (fun N ↦ N.sum fun _ k ↦ k)
    (MvPolynomial.support_nonempty.mpr hP₁_ne)
  have hM₀_deg : M₀.sum (fun _ k ↦ k) = d := by
    rw [← hP₁_deg]
    exact le_antisymm (Finset.le_sup (f := fun N : Fin (m + 1) →₀ ℕ ↦ N.sum fun _ k ↦ k) hM₀_supp)
      (Finset.sup_le hM₀_max)
  have ha₀_ne : P₁.coeff M₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hM₀_supp
  let P : MvPolynomial (Fin (m + 1)) (RatFunc ℂ) := MvPolynomial.C (P₁.coeff M₀)⁻¹ * P₁
  have hP_supp : P.support = P₁.support := by
    ext M; simp [P, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, inv_ne_zero ha₀_ne]
  have hP_ne : P ≠ 0 :=
    MvPolynomial.support_nonempty.mp (hP_supp ▸ MvPolynomial.support_nonempty.mpr hP₁_ne)
  have hP_van : VanishesOnDigamma P := hP₁_van.C_mul _
  have hP_deg : P.totalDegree = d := by simp only [MvPolynomial.totalDegree, hP_supp]; exact hP₁_deg
  have hP_card : (topSupport P).card = c := by
    simp only [topSupport, hP_supp, hP_deg, ← hP₁_deg]; exact hP₁_card
  have hP_M₀ : P.coeff M₀ = 1 := by simp [P, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ ha₀_ne]
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show P.totalDegree = 0 by omega)
    have hC_van : VanishesOnDigamma (MvPolynomial.C (P.coeff 0)) := hC ▸ hP_van
    exact hP_ne (by rw [hC, hC_van.eq_zero_of_C, map_zero])
  have hcoeff_shift_top := coeff_shiftMvPoly_of_totalDegree_le hP_deg.le
  have hshift_eq : shiftMvPoly m P = P := by
    by_contra hne
    let Q := shiftMvPoly m P - P
    have hQ_ne : Q ≠ 0 := sub_ne_zero.mpr hne
    have hQ_van : VanishesOnDigamma Q := hP_van.shift.sub hP_van
    have hQ_deg_le : Q.totalDegree ≤ d := Finset.sup_le fun N hN ↦ by
      by_contra hgt; push Not at hgt
      have hP0 : P.coeff N = 0 := MvPolynomial.notMem_support_iff.mp fun hmem ↦ by
        have h1 : N.sum (fun _ k ↦ k) ≤ d :=
          hP_deg ▸ Finset.le_sup (f := fun M : Fin (m + 1) →₀ ℕ ↦ M.sum fun _ k ↦ k) hmem
        omega
      exact MvPolynomial.mem_support_iff.mp hN (by simp [Q, hcoeff_shift_top N hgt.le, hP0])
    rcases hQ_deg_le.lt_or_eq with hlt | heq_deg
    · exact Nat.find_min hex_deg hlt ⟨Q, hQ_ne, hQ_van, rfl⟩
    · have hsub : topSupport Q ⊆ (topSupport P).erase M₀ := fun N hN ↦ by
        have hN_supp : N ∈ Q.support := (Finset.mem_filter.mp hN).1
        have hN_deg : N.sum (fun _ k ↦ k) = d := by rw [(Finset.mem_filter.mp hN).2, heq_deg]
        have hQ_coeff : Q.coeff N = ratShiftHom (P.coeff N) - P.coeff N := by
          simp [Q, hcoeff_shift_top N hN_deg.ge]
        have hN_ne_M₀ : N ≠ M₀ := fun hEq ↦ by
          subst hEq
          exact MvPolynomial.mem_support_iff.mp hN_supp (by rw [hQ_coeff, hP_M₀, map_one, sub_self])
        have hN_in_P : N ∈ P.support := by
          by_contra hnot
          exact MvPolynomial.mem_support_iff.mp hN_supp
            (by rw [hQ_coeff, MvPolynomial.notMem_support_iff.mp hnot, map_zero, sub_self])
        exact Finset.mem_erase.mpr
          ⟨hN_ne_M₀, Finset.mem_filter.mpr ⟨hN_in_P, by rw [hN_deg, hP_deg]⟩⟩
      have hcard_lt : (topSupport Q).card < c := by
        rw [← hP_card]
        exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem
          (Finset.mem_filter.mpr ⟨hP_supp ▸ hM₀_supp, by rw [hM₀_deg, hP_deg]⟩))
      exact Nat.find_min hex_card hcard_lt ⟨Q, hQ_ne, hQ_van, heq_deg, rfl⟩
  have htop_const : ∀ M : Fin (m + 1) →₀ ℕ, M.sum (fun _ k ↦ k) = d →
      ∃ cM : ℂ, P.coeff M = RatFunc.C cM := fun M hM ↦
    exists_eq_C_of_ratShift_eq (by rw [← hcoeff_shift_top M hM.ge, hshift_eq])
  obtain ⟨r, hr_pos⟩ : ∃ r : Fin (m + 1), 0 < M₀ r := by
    by_contra h; push Not at h
    have h0 : M₀.sum (fun _ k ↦ k) = 0 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
    omega
  let N : Fin (m + 1) →₀ ℕ := M₀ - Finsupp.single r 1
  have hN_add : N + Finsupp.single r 1 = M₀ := by
    ext j; by_cases hj : j = r
    · subst hj; simp [N, Finsupp.single_eq_same]; omega
    · simp [N, Finsupp.single_eq_of_ne hj]
  have hN_deg : N.sum (fun _ k ↦ k) + 1 = d := by
    have h1 := congrArg (fun M : Fin (m + 1) →₀ ℕ ↦ M.sum fun _ k ↦ k) hN_add
    rwa [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      hM₀_deg] at h1
  choose cj hcj using fun j : Fin (m + 1) ↦ htop_const (N + Finsupp.single j 1) (by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      hN_deg])
  have hcoeff_N : P.coeff N = ratShiftHom (P.coeff N) +
      ∑ j : Fin (m + 1), RatFunc.C (cj j * ((N j + 1 : ℕ) : ℂ) *
        (-1 : ℂ) ^ j.val * (j.val.factorial : ℂ)) / RatFunc.X ^ (j.val + 1) := by
    rw [← coeff_shiftMvPoly_subtop hP_deg.le N hN_deg cj hcj, hshift_eq]
  refine not_ratShift_sub_eq_sum_inv_pow (-P.coeff N)
    (fun j ↦ cj j * ((N j + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ j.val * (j.val.factorial : ℂ))
    ⟨r, ?_⟩ (by rw [map_neg]; linear_combination hcoeff_N)
  have hcr : cj r = 1 := RatFunc.C_injective (by rw [← hcj r, hN_add, hP_M₀, map_one])
  rw [hcr, one_mul]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    (pow_ne_zero _ (by norm_num))) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- `Complex.digamma` satisfies no nonzero algebraic differential equation over `ℂ(z)` on
`{z : ℂ | 0 < z.re}`. -/
theorem not_isDiffAlgOn_digamma_re_pos : ¬ IsDiffAlgOn {z : ℂ | 0 < z.re} digamma :=
  isDiffTransOn_iff_not_isDiffAlgOn.mp isDiffTransOn_digamma_re_pos

private theorem differentiableOn_Gamma_re_pos :
    DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := fun _ hz ↦
  (analyticAt_Gamma (ne_neg_nat_of_re_pos hz)).differentiableAt.differentiableWithinAt

/-- **Hölder's theorem for the Euler Gamma function.** `Complex.Gamma` is differentially
transcendental over `ℂ(z)` on the right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem isDiffTransOn_Gamma_re_pos : IsDiffTransOn {z : ℂ | 0 < z.re} Gamma :=
  (isDiffTransOn_logDeriv_iff (isOpen_lt continuous_const Complex.continuous_re)
    ⟨⟨1, by simp⟩, (convex_halfSpace_re_gt 0).isPreconnected⟩ differentiableOn_Gamma_re_pos
    fun _ hz ↦ Gamma_ne_zero_of_re_pos hz).mp
      (by simpa [digamma_def] using isDiffTransOn_digamma_re_pos)

/-- `Complex.Gamma` satisfies no nonzero algebraic differential equation over `ℂ(z)` on
`{z : ℂ | 0 < z.re}` (negative witness for `Complex.IsDiffAlgOn`). -/
theorem not_isDiffAlgOn_Gamma_re_pos : ¬ IsDiffAlgOn {z : ℂ | 0 < z.re} Gamma :=
  isDiffTransOn_iff_not_isDiffAlgOn.mp isDiffTransOn_Gamma_re_pos

/-- `Complex.Gamma` is differentially transcendental over `ℂ(z)` on `Set.univ`. -/
theorem isDiffTransOn_Gamma_univ : IsDiffTransOn Set.univ Gamma :=
  isDiffTransOn_Gamma_re_pos.mono (Set.subset_univ _)

/-- The reciprocal Gamma function `z ↦ (Complex.Gamma z)⁻¹` is differentially transcendental over
`ℂ(z)` on `{z : ℂ | 0 < z.re}`. -/
theorem isDiffTransOn_inv_Gamma_re_pos :
    IsDiffTransOn {z : ℂ | 0 < z.re} fun z ↦ (Gamma z)⁻¹ :=
  isDiffTransOn_Gamma_re_pos.inv (isOpen_lt continuous_const Complex.continuous_re)
    ⟨⟨1, by simp⟩, (convex_halfSpace_re_gt 0).isPreconnected⟩ differentiableOn_Gamma_re_pos
    fun _ hz ↦ Gamma_ne_zero_of_re_pos hz

/-- The entire reciprocal Gamma function `z ↦ (Complex.Gamma z)⁻¹` is differentially transcendental
over `ℂ(z)` on `Set.univ`. -/
theorem isDiffTransOn_inv_Gamma : IsDiffTransOn Set.univ fun z ↦ (Gamma z)⁻¹ :=
  isDiffTransOn_inv_Gamma_re_pos.mono (Set.subset_univ _)

end Complex
