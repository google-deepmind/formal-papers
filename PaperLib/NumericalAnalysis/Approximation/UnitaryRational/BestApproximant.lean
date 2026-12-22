module

public import PaperLib.NumericalAnalysis.Approximation.UnitaryRational.CayleyPerturbation

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Characterization, Uniqueness, and Symmetry of the Unitary Best Approximant

This module establishes the full Chebyshev characterization, uniqueness, non-degeneracy, symmetry,
and convergence of the unitary best rational approximant to `x ↦ exp (i ω x)` on `[-1, 1]` for
`0 ≤ ω < (n + 1) * π`:

* `RatFunc.exists_unitaryPhaseEquioscillating_of_unitaryBestApproximant`: any sub-maximal unitary
  best approximant for `0 < ω` has an equioscillating phase error at `2n + 2` ordered points.
* `RatFunc.existsUnique_unitaryBestApproximant`: existence and uniqueness of the unitary best
  approximant in `RatFunc.unitaryRatSet n` for `0 ≤ ω < (n + 1) * π`.
* `RatFunc.unitaryBestApproximant`: canonical best approximant selector with non-degeneracy
  (`unitaryBestApproximant_not_isDegenerateOfDeg`), symmetry
  (`unitaryBestApproximant_isImagSymmetric`), mirrored equioscillation points
  (`isUnitaryPhaseEquioscillating_sym_mirrored`), mirrored interpolation nodes
  (`exists_symmetric_interp_nodes`), and minimizing-sequence convergence
  (`tendsto_imagUniformDist_unitaryBestApproximant`).

## References

* Tobias Jawecki, *Computing the unitary best approximant to the exponential function*,
  arXiv:2504.10062 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Real

namespace RatFunc

/-! ### Phase Equioscillation Necessity and Uniqueness -/

private lemma phase_deriv_poly_spec {ω : ℝ} (hω : ω ≠ 0) {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) :
    ∃ P : ℝ[X],
      P ≠ 0 ∧
      P.natDegree ≤ 2 * r.num.natDegree ∧
      ∃ A B : ℝ[X],
        (∀ x : ℝ, 0 < A.eval x ^ 2 + B.eval x ^ 2) ∧
        ∀ x : ℝ, deriv (fun t ↦ phaseFun r t - ω * t) x =
          P.eval x / (A.eval x ^ 2 + B.eval x ^ 2) := by
  obtain ⟨θ, A, B, hAd, hBd, _, _, hpos, hrep⟩ := hr.exists_realPoly_pair
  set P : ℝ[X] :=
    2 * (A * B.derivative - A.derivative * B) - Polynomial.C ω * (A ^ 2 + B ^ 2)
  have hderiv_eq : ∀ x : ℝ,
      deriv (fun t ↦ phaseFun r t - ω * t) x = P.eval x / (A.eval x ^ 2 + B.eval x ^ 2) := by
    intro x
    have hsub : HasDerivAt (fun t ↦ phaseFun r t - ω * t) (deriv (phaseFun r) x - ω) x := by
      have hg := hr.hasDerivAt_phaseFun x
      rw [← hg.deriv] at hg
      exact hg.fun_sub (by simpa using (hasDerivAt_id x).const_mul ω)
    rw [hsub.deriv, hr.deriv_phaseFun_eq_of_realPoly_pair hpos hrep x]
    have hDx : A.eval x ^ 2 + B.eval x ^ 2 ≠ 0 := (hpos x).ne'
    dsimp [P]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_pow]
    field_simp [hDx]
  have hP_ne : P ≠ 0 := by
    intro hP0
    have he_deriv0 : ∀ x : ℝ, deriv (fun t ↦ phaseFun r t - ω * t) x = 0 := fun x ↦ by
      rw [hderiv_eq x, hP0, Polynomial.eval_zero, zero_div]
    have he_const : ∀ x : ℝ, phaseFun r x - ω * x = phaseFun r 0 - ω * 0 := fun x ↦
      is_const_of_deriv_eq_zero
        (fun y ↦ ((hr.hasDerivAt_phaseFun y).fun_sub
          (by simpa using (hasDerivAt_id y).const_mul ω)).differentiableAt)
        he_deriv0 x 0
    set c : ℂ := Complex.exp (-(Complex.I * (phaseFun r 0 : ℂ)))
    refine not_ratFunc_eval_imag_eq_exp hω (RatFunc.C c * r) fun x _ ↦ ?_
    have hcr' : (RatFunc.C c * r).eval (RingHom.id ℂ) (Complex.I * x) =
        c * r.eval (RingHom.id ℂ) (Complex.I * x) := by
      have h1 : (RatFunc.C c).IsImagUnitary := isImagUnitary_C_of_norm_eq_one (by
        have harg : -(Complex.I * (phaseFun r 0 : ℂ)) = ((-phaseFun r 0 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [show c = Complex.exp (-(Complex.I * (phaseFun r 0 : ℂ))) from rfl, harg,
          Complex.norm_exp_ofReal_mul_I])
      rw [h1.eval_mul_imag hr x]
      simp [RatFunc.eval]
    rw [hcr', ← hr.exp_I_mul_phaseFun x]
    have hgx : phaseFun r x = ω * x + phaseFun r 0 := by
      have := he_const x
      linarith
    rw [hgx, show c = Complex.exp (-(Complex.I * (phaseFun r 0 : ℂ))) from rfl, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hP_deg : P.natDegree ≤ 2 * r.num.natDegree := by
    have hAd' : A.derivative.natDegree ≤ r.num.natDegree := by
      by_cases hAz : A.natDegree = 0
      · rw [Polynomial.derivative_of_natDegree_zero hAz, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · exact (Polynomial.natDegree_derivative_lt hAz).le.trans hAd
    have hBd' : B.derivative.natDegree ≤ r.num.natDegree := by
      by_cases hBz : B.natDegree = 0
      · rw [Polynomial.derivative_of_natDegree_zero hBz, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · exact (Polynomial.natDegree_derivative_lt hBz).le.trans hBd
    have hN1 : (A * B.derivative).natDegree ≤ 2 * r.num.natDegree :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    have hN2 : (A.derivative * B).natDegree ≤ 2 * r.num.natDegree :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    have hN : (2 * (A * B.derivative - A.derivative * B)).natDegree ≤ 2 * r.num.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [show (2 : ℝ[X]) = Polynomial.C 2 from rfl, Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le hN1 hN2)
    have hD : (Polynomial.C ω * (A ^ 2 + B ^ 2)).natDegree ≤ 2 * r.num.natDegree := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans ?_)
      exact max_le ((Polynomial.natDegree_pow_le).trans (by omega))
        ((Polynomial.natDegree_pow_le).trans (by omega))
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hN hD)
  exact ⟨P, hP_ne, hP_deg, A, B, hpos, hderiv_eq⟩

private lemma sign_alternating_of_forall_mul_neg {m : ℕ} {f : Fin m → ℝ}
    (hpos_abs : ∀ j : Fin m, f j ≠ 0)
    (hstep : ∀ i : Fin (m - 1), f ⟨i.val, by omega⟩ * f ⟨i.val + 1, by omega⟩ < 0)
    (hm : 0 < m) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ j : Fin m, f j = s * (-1 : ℝ) ^ (j : ℕ) * |f j| := by
  let s : ℝ := if 0 < f ⟨0, hm⟩ then 1 else -1
  have hs : s = 1 ∨ s = -1 := by
    by_cases h0 : 0 < f ⟨0, hm⟩ <;> simp [s, h0]
  refine ⟨s, hs, ?_⟩
  have hind : ∀ k : ℕ, (hk : k < m) → f ⟨k, hk⟩ = s * (-1 : ℝ) ^ k * |f ⟨k, hk⟩| := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp only [pow_zero, mul_one]
        by_cases h0 : 0 < f ⟨0, hm⟩
        · have h0' : 0 < f ⟨0, hk⟩ := h0
          simp [s, h0, abs_of_pos h0']
        · have h0_neg : f ⟨0, hk⟩ < 0 := lt_of_le_of_ne (not_lt.mp h0) (hpos_abs ⟨0, hk⟩)
          simp [s, h0, abs_of_neg h0_neg]
    | succ k ih =>
        intro hk
        have hk0 : k < m := Nat.lt_of_succ_lt hk
        have ihk := ih hk0
        have hmul := hstep ⟨k, by omega⟩
        rcases lt_or_gt_of_ne (hpos_abs ⟨k, hk0⟩) with hkn | hkp <;>
          rcases lt_or_gt_of_ne (hpos_abs ⟨k + 1, hk⟩) with hk1n | hk1p
        · exfalso; exact not_lt.mpr (mul_pos_of_neg_of_neg hkn hk1n).le hmul
        · have hsgn : s * (-1 : ℝ) ^ k = -1 := by
            have h1 : f ⟨k, hk0⟩ = s * (-1 : ℝ) ^ k * (-f ⟨k, hk0⟩) := by
              simpa [abs_of_neg hkn] using ihk
            have hkn_ne : f ⟨k, hk0⟩ ≠ 0 := hkn.ne
            nlinarith
          rw [abs_of_pos hk1p, pow_succ, ← mul_assoc, hsgn]
          ring
        · have hsgn : s * (-1 : ℝ) ^ k = 1 := by
            have h1 : f ⟨k, hk0⟩ = s * (-1 : ℝ) ^ k * f ⟨k, hk0⟩ := by
              simpa [abs_of_pos hkp] using ihk
            nlinarith
          rw [abs_of_neg hk1n, pow_succ, ← mul_assoc, hsgn]
          ring
        · exfalso; exact not_lt.mpr (mul_pos hkp hk1p).le hmul
  intro j
  exact hind j.val j.isLt

private lemma sign_constant_of_forall_mul_pos {m : ℕ} {f : Fin m → ℝ}
    (hstep : ∀ i : Fin (m - 1), 0 < f ⟨i.val, by omega⟩ * f ⟨i.val + 1, by omega⟩)
    (hm : 0 < m) (h0 : f ⟨0, hm⟩ < 0) :
    ∀ j : Fin m, f j < 0 := by
  have hind : ∀ k : ℕ, (hk : k < m) → f ⟨k, hk⟩ < 0 := by
    intro k
    induction k with
    | zero => intro hk; exact h0
    | succ k ih =>
        intro hk
        have hk0 : k < m := Nat.lt_of_succ_lt hk
        have hprev := ih hk0
        have hmul := hstep ⟨k, by omega⟩
        by_contra! hge
        have hle : f ⟨k, hk0⟩ * f ⟨k + 1, hk⟩ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hprev.le hge
        exact not_lt.mpr hle hmul
  intro j
  exact hind j.val j.isLt

/-- **Equioscillation necessity**: for `0 < ω`, any sub-maximal minimizer `r ∈ unitaryRatSet n`
of `imagUniformError ω` has equioscillating phase error at `2n + 2` ordered points in `[-1, 1]`.
-/
theorem exists_unitaryPhaseEquioscillating_of_unitaryBestApproximant {n : ℕ} {ω : ℝ}
    (hω : 0 < ω) {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n)
    (hlt : imagUniformError ω r < 2) (hmin : imagUniformError ω r = unitaryBestError n ω) :
    ∃ η : Fin (2 * n + 2) → ℝ, IsUnitaryPhaseEquioscillating n ω r η := by
  classical
  have hu := (mem_unitaryRatSet_iff.mp hr).2.2
  have hd_le : r.num.natDegree ≤ n := (mem_unitaryRatSet_iff.mp hr).1
  set d : ℕ := r.num.natDegree
  set e : ℝ → ℝ := fun x ↦ phaseFun r x - ω * x
  set M : ℝ := maxPhaseError ω r
  have hM_pos : 0 < M := hu.maxPhaseError_pos hω.ne'
  obtain ⟨P, hP_ne, hP_deg, A, B, hAB_pos, he_deriv⟩ := phase_deriv_poly_spec hω.ne' hu
  let E_ext : Finset ℝ :=
    ({-1, 1} ∪ P.roots.toFinset).filter (fun x ↦ x ∈ Set.Icc (-1 : ℝ) 1 ∧ |e x| = M)
  have hE_all : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |e x| = M → x ∈ E_ext := by
    intro x hx hx_eq
    rw [Finset.mem_filter]
    refine ⟨?_, hx, hx_eq⟩
    rw [Finset.mem_union]
    rcases eq_or_lt_of_le hx.1 with rfl | hx_lo
    · left; simp
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_hi
      · left; simp
      · right
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        have hnb : Set.Icc (-1 : ℝ) 1 ∈ nhds x :=
          Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hx_lo, hx_hi⟩) Set.Ioo_subset_Icc_self
        have hderiv0 : deriv e x = 0 := by
          rcases le_total 0 (e x) with h0 | h0
          · have he_x : e x = M := by rwa [abs_of_nonneg h0] at hx_eq
            refine IsLocalMax.deriv_eq_zero ?_
            filter_upwards [hnb] with y hy
            have := (abs_le.mp (hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) hy)).2
            linarith
          · have he_x : e x = -M := by rw [abs_of_nonpos h0] at hx_eq; linarith
            refine IsLocalMin.deriv_eq_zero ?_
            filter_upwards [hnb] with y hy
            have := (abs_le.mp (hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) hy)).1
            linarith
        rw [he_deriv x, div_eq_zero_iff] at hderiv0
        exact hderiv0.resolve_right (hAB_pos x).ne'
  have hE_ne : E_ext.Nonempty := by
    obtain ⟨x, hx, hx_eq⟩ := hu.exists_abs_phaseFun_sub_eq_maxPhaseError ω
    exact ⟨x, hE_all x hx hx_eq⟩
  set m : ℕ := E_ext.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hE_ne
  have hm_le : m ≤ 2 * d + 2 := by
    have h1 : E_ext.card ≤ ({-1, 1} ∪ P.roots.toFinset).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : ({-1, 1} ∪ P.roots.toFinset).card ≤ ({-1, 1} : Finset ℝ).card +
        P.roots.toFinset.card := Finset.card_union_le _ _
    have h3 : ({-1, 1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    have h4 : P.roots.toFinset.card ≤ 2 * d :=
      (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hP_deg)
    omega
  set u : Fin m ↪o ℝ := E_ext.orderEmbOfFin rfl
  have hu_mem : ∀ i : Fin m, u i ∈ Set.Icc (-1 : ℝ) 1 ∧ |e (u i)| = M := fun i ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem E_ext rfl i)).2
  let J : Finset (Fin (m - 1)) := Finset.univ.filter
    (fun i : Fin (m - 1) ↦ e (u ⟨i.val, by omega⟩) * e (u ⟨i.val + 1, by omega⟩) < 0)
  by_cases hJ_eq : J.card = 2 * n + 1
  · have hm_eq : m = 2 * n + 2 := by
      have h1 : J.card ≤ Fintype.card (Fin (m - 1)) := Finset.card_le_univ J
      rw [Fintype.card_fin] at h1
      omega
    let u' : Fin (2 * n + 2) → ℝ := fun j ↦ u ⟨j.val, by omega⟩
    have hu'_mono : StrictMono u' := fun a b hab ↦
      u.strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hab))
    have hu'_mem : ∀ j : Fin (2 * n + 2), u' j ∈ Set.Icc (-1 : ℝ) 1 ∧ |e (u' j)| = M := fun j ↦
      hu_mem ⟨j.val, by omega⟩
    have hJ_univ : J = Finset.univ := Finset.eq_univ_of_card J (by simp [hJ_eq, hm_eq])
    have hstep_neg : ∀ i : Fin (2 * n + 2 - 1),
        e (u' ⟨i.val, by omega⟩) * e (u' ⟨i.val + 1, by omega⟩) < 0 := fun i ↦ by
      have hmem := hJ_univ ▸ Finset.mem_univ (⟨i.val, by omega⟩ : Fin (m - 1))
      exact (Finset.mem_filter.mp hmem).2
    have hpos_abs : ∀ j : Fin (2 * n + 2), e (u' j) ≠ 0 := fun j ↦ by
      have heq := (hu'_mem j).2
      intro h0
      rw [h0, abs_zero] at heq
      linarith
    obtain ⟨s, hs, halt_eq⟩ :=
      sign_alternating_of_forall_mul_neg hpos_abs hstep_neg (by omega)
    have halt_eq' : ∀ j : Fin (2 * n + 2),
        phaseFun r (u' j) - ω * u' j = s * (-1 : ℝ) ^ (j : ℕ) * maxPhaseError ω r := fun j ↦ by
      have h1 := halt_eq j
      rwa [(hu'_mem j).2] at h1
    have heq_res := isUnitaryPhaseEquioscillating_of_alternating_maxPhaseError hω hr hu'_mono
      (fun j ↦ (hu'_mem j).1) ⟨s, hs, halt_eq'⟩
    exact ⟨u', heq_res.1⟩
  · have hJ_le_m : J.card ≤ m - 1 := by
      have h1 : J.card ≤ Fintype.card (Fin (m - 1)) := Finset.card_le_univ J
      rwa [Fintype.card_fin] at h1
    have hJ_le_nd : J.card ≤ n + d := by omega
    let z : Fin (m - 1) → ℝ := fun i ↦ (u ⟨i.val, by omega⟩ + u ⟨i.val + 1, by omega⟩) / 2
    have hz_in : ∀ i : Fin (m - 1),
        u ⟨i.val, by omega⟩ < z i ∧ z i < u ⟨i.val + 1, by omega⟩ := fun i ↦ by
      have hlt_u : u ⟨i.val, by omega⟩ < u ⟨i.val + 1, by omega⟩ :=
        u.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
      dsimp [z]
      exact ⟨by linarith, by linarith⟩
    let Q₀ : ℝ[X] := ∏ i ∈ J, (Polynomial.X - Polynomial.C (z i))
    have hQ₀_deg : Q₀.natDegree ≤ n + d := by
      have h1 : Q₀.natDegree ≤ ∑ i ∈ J, (Polynomial.X - Polynomial.C (z i)).natDegree :=
        Polynomial.natDegree_prod_le J _
      have h2 : ∀ i ∈ J, (Polynomial.X - Polynomial.C (z i)).natDegree = 1 := fun i _ ↦
        Polynomial.natDegree_X_sub_C (z i)
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one] at h1
      exact h1.trans hJ_le_nd
    have hQ₀_ne : ∀ k : Fin m, Q₀.eval (u k) ≠ 0 := fun k ↦ by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rcases le_or_gt k.val i.val with hki | hik
      · have hle : u k ≤ u ⟨i.val, by omega⟩ := u.monotone (Fin.le_def.mpr hki)
        linarith [(hz_in i).1]
      · have hle : u ⟨i.val + 1, by omega⟩ ≤ u k := u.monotone (Fin.le_def.mpr hik)
        linarith [(hz_in i).2]
    have hQ₀_step : ∀ k : Fin (m - 1),
        0 < (Q₀.eval (u ⟨k.val, by omega⟩) * e (u ⟨k.val, by omega⟩)) *
          (Q₀.eval (u ⟨k.val + 1, by omega⟩) * e (u ⟨k.val + 1, by omega⟩)) := fun k ↦ by
      have hprod_eq :
          Q₀.eval (u ⟨k.val, by omega⟩) * Q₀.eval (u ⟨k.val + 1, by omega⟩) =
            ∏ i ∈ J, ((u ⟨k.val, by omega⟩ - z i) * (u ⟨k.val + 1, by omega⟩ - z i)) := by
        simp only [Q₀, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Finset.prod_mul_distrib]
      have hfactor_pos : ∀ i : Fin (m - 1), i ≠ k →
          0 < (u ⟨k.val, by omega⟩ - z i) * (u ⟨k.val + 1, by omega⟩ - z i) := fun i hik ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hilt | higt
        · have h1 : u ⟨i.val + 1, by omega⟩ ≤ u ⟨k.val, by omega⟩ :=
            u.monotone (Fin.le_def.mpr hilt)
          have h2 : u ⟨i.val + 1, by omega⟩ ≤ u ⟨k.val + 1, by omega⟩ :=
            u.monotone (Fin.le_def.mpr (show i.val + 1 ≤ k.val + 1 from Nat.le_succ_of_le hilt))
          exact mul_pos (by linarith [(hz_in i).2]) (by linarith [(hz_in i).2])
        · have h1 : u ⟨k.val, by omega⟩ ≤ u ⟨i.val, by omega⟩ :=
            u.monotone (Fin.le_def.mpr higt.le)
          have h2 : u ⟨k.val + 1, by omega⟩ ≤ u ⟨i.val, by omega⟩ :=
            u.monotone (Fin.le_def.mpr higt)
          exact mul_pos_of_neg_of_neg (by linarith [(hz_in i).1]) (by linarith [(hz_in i).1])
      have hprod_rw : (Q₀.eval (u ⟨k.val, by omega⟩) * e (u ⟨k.val, by omega⟩)) *
            (Q₀.eval (u ⟨k.val + 1, by omega⟩) * e (u ⟨k.val + 1, by omega⟩)) =
          (Q₀.eval (u ⟨k.val, by omega⟩) * Q₀.eval (u ⟨k.val + 1, by omega⟩)) *
            (e (u ⟨k.val, by omega⟩) * e (u ⟨k.val + 1, by omega⟩)) := by ring
      rw [hprod_rw, hprod_eq]
      by_cases hkJ : k ∈ J
      · have hsplit : ∏ i ∈ J, ((u ⟨k.val, by omega⟩ - z i) * (u ⟨k.val + 1, by omega⟩ - z i)) =
            ((u ⟨k.val, by omega⟩ - z k) * (u ⟨k.val + 1, by omega⟩ - z k)) *
              ∏ i ∈ J.erase k, ((u ⟨k.val, by omega⟩ - z i) * (u ⟨k.val + 1, by omega⟩ - z i)) :=
          (Finset.mul_prod_erase J _ hkJ).symm
        have hk_neg : (u ⟨k.val, by omega⟩ - z k) * (u ⟨k.val + 1, by omega⟩ - z k) < 0 :=
          mul_neg_of_neg_of_pos (by linarith [(hz_in k).1]) (by linarith [(hz_in k).2])
        have hrest_pos : 0 < ∏ i ∈ J.erase k,
            ((u ⟨k.val, by omega⟩ - z i) * (u ⟨k.val + 1, by omega⟩ - z i)) :=
          Finset.prod_pos fun i hi ↦ hfactor_pos i (Finset.mem_erase.mp hi).1
        have hQ_neg : Q₀.eval (u ⟨k.val, by omega⟩) * Q₀.eval (u ⟨k.val + 1, by omega⟩) < 0 := by
          rw [hprod_eq, hsplit]
          exact mul_neg_of_neg_of_pos hk_neg hrest_pos
        have he_neg : e (u ⟨k.val, by omega⟩) * e (u ⟨k.val + 1, by omega⟩) < 0 :=
          (Finset.mem_filter.mp hkJ).2
        rw [← hprod_eq]
        exact mul_pos_of_neg_of_neg hQ_neg he_neg
      · have hQ_pos : 0 < Q₀.eval (u ⟨k.val, by omega⟩) * Q₀.eval (u ⟨k.val + 1, by omega⟩) := by
          rw [hprod_eq]
          exact Finset.prod_pos fun i hi ↦ hfactor_pos i fun h0 ↦ hkJ (h0 ▸ hi)
        have he_ne : e (u ⟨k.val, by omega⟩) * e (u ⟨k.val + 1, by omega⟩) ≠ 0 := by
          refine mul_ne_zero (fun h0 ↦ ?_) (fun h0 ↦ ?_)
          · have h1 := (hu_mem ⟨k.val, by omega⟩).2; rw [h0, abs_zero] at h1; linarith
          · have h1 := (hu_mem ⟨k.val + 1, by omega⟩).2; rw [h0, abs_zero] at h1; linarith
        have he_nlt : ¬ e (u ⟨k.val, by omega⟩) * e (u ⟨k.val + 1, by omega⟩) < 0 := fun hlt' ↦
          hkJ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt'⟩)
        have he_pos : 0 < e (u ⟨k.val, by omega⟩) * e (u ⟨k.val + 1, by omega⟩) :=
          lt_of_le_of_ne (not_lt.mp he_nlt) he_ne.symm
        rw [← hprod_eq]
        exact mul_pos hQ_pos he_pos
    have h0_ne : Q₀.eval (u ⟨0, hm_pos⟩) * e (u ⟨0, hm_pos⟩) ≠ 0 := by
      refine mul_ne_zero (hQ₀_ne ⟨0, hm_pos⟩) fun h0 ↦ ?_
      have h1 := (hu_mem ⟨0, hm_pos⟩).2; rw [h0, abs_zero] at h1; linarith
    let s₀ : ℝ := if Q₀.eval (u ⟨0, hm_pos⟩) * e (u ⟨0, hm_pos⟩) < 0 then 1 else -1
    let Q : ℝ[X] := Polynomial.C s₀ * Q₀
    have hQ_deg : Q.natDegree ≤ n + r.num.natDegree :=
      (Polynomial.natDegree_C_mul_le _ _).trans hQ₀_deg
    have hQ_step : ∀ k : Fin (m - 1),
        0 < (Q.eval (u ⟨k.val, by omega⟩) * e (u ⟨k.val, by omega⟩)) *
          (Q.eval (u ⟨k.val + 1, by omega⟩) * e (u ⟨k.val + 1, by omega⟩)) := fun k ↦ by
      have hs_sq : s₀ * s₀ = 1 := by
        by_cases h : Q₀.eval (u ⟨0, hm_pos⟩) * e (u ⟨0, hm_pos⟩) < 0 <;> simp [s₀, h]
      calc 0 < (Q₀.eval (u ⟨k.val, by omega⟩) * e (u ⟨k.val, by omega⟩)) *
              (Q₀.eval (u ⟨k.val + 1, by omega⟩) * e (u ⟨k.val + 1, by omega⟩)) := hQ₀_step k
        _ = (s₀ * s₀) * ((Q₀.eval (u ⟨k.val, by omega⟩) * e (u ⟨k.val, by omega⟩)) *
              (Q₀.eval (u ⟨k.val + 1, by omega⟩) * e (u ⟨k.val + 1, by omega⟩))) := by
            rw [hs_sq, one_mul]
        _ = (Q.eval (u ⟨k.val, by omega⟩) * e (u ⟨k.val, by omega⟩)) *
              (Q.eval (u ⟨k.val + 1, by omega⟩) * e (u ⟨k.val + 1, by omega⟩)) := by
            simp only [Q, Polynomial.eval_mul, Polynomial.eval_C]; ring
    have hQ0_neg : Q.eval (u ⟨0, hm_pos⟩) * e (u ⟨0, hm_pos⟩) < 0 := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C]
      by_cases hneg : Q₀.eval (u ⟨0, hm_pos⟩) * e (u ⟨0, hm_pos⟩) < 0
      · simp [s₀, hneg]
      · have hpos' : 0 < Q₀.eval (u ⟨0, hm_pos⟩) * e (u ⟨0, hm_pos⟩) :=
          lt_of_le_of_ne (not_lt.mp hneg) h0_ne.symm
        simp [s₀, hneg, hpos']
    have hQ_all_neg : ∀ j : Fin m, Q.eval (u j) * e (u j) < 0 :=
      sign_constant_of_forall_mul_pos hQ_step hm_pos hQ0_neg
    have hsep : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |e x| = M → Q.eval x * e x < 0 := fun x hx hxe ↦ by
      have hmem_range : x ∈ Set.range u := by
        rw [Finset.range_orderEmbOfFin]
        exact hE_all x hx hxe
      obtain ⟨j, hj⟩ := hmem_range
      rw [← hj]
      exact hQ_all_neg j
    obtain ⟨r', hr', herr_lt⟩ := exists_unitaryRatSet_imagUniformError_lt_of_separating
      hω.ne' hr hlt hQ_deg hsep
    exfalso
    linarith [unitaryBestError_le_imagUniformError hr' (ω := ω), hmin]

/-- **Existence and uniqueness of the unitary best approximant**: for any degree `n : ℕ` and
frequency `0 ≤ ω < (n + 1) * π`, there is a unique rational function `r ∈ unitaryRatSet n`
attaining `imagUniformError ω r = unitaryBestError n ω`. -/
theorem existsUnique_unitaryBestApproximant (n : ℕ) {ω : ℝ}
    (hω0 : 0 ≤ ω) (hω_lt : ω < (n + 1 : ℝ) * Real.pi) :
    ∃! r ∈ unitaryRatSet n, imagUniformError ω r = unitaryBestError n ω := by
  rcases eq_or_lt_of_le hω0 with rfl | hω_pos
  · refine ⟨(1 : RatFunc ℂ), ⟨one_mem_unitaryRatSet n, ?_⟩, ?_⟩
    · rw [unitaryBestError_zero]
      refine le_antisymm ?_ (imagUniformError_nonneg 0 1)
      rw [isImagUnitary_one.imagUniformError_le_iff]
      intro x _
      simp
    · rintro r ⟨hr, herr⟩
      rw [unitaryBestError_zero] at herr
      have hu := (mem_unitaryRatSet_iff.mp hr).2.2
      have hmem := mem_unitaryRatSet_iff.mp hr
      let t : Fin (2 * n + 1) → ℝ := fun j ↦ (j : ℝ) / (2 * n + 1 : ℝ)
      have ht_inj : Function.Injective t := fun i j hij ↦ by
        have hn1 : (0 : ℝ) < 2 * n + 1 := by positivity
        dsimp [t] at hij
        exact Fin.ext (by exact_mod_cast (div_left_inj₀ hn1.ne').mp hij)
      have ht_Icc : ∀ j, t j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
        have hn1 : (0 : ℝ) < 2 * n + 1 := by positivity
        refine ⟨le_trans (by norm_num) (div_nonneg (Nat.cast_nonneg _) hn1.le), ?_⟩
        rw [div_le_one hn1]
        exact_mod_cast j.isLt.le
      refine eq_of_eval_imag_eq hmem.1 hmem.2.1 (by simp) (by simp) ht_inj
        (fun j ↦ hu.denom_eval_imag_ne_zero _) (fun j ↦ isImagUnitary_one.denom_eval_imag_ne_zero _)
        fun j ↦ ?_
      have hnorm := hu.norm_sub_exp_le_imagUniformError (ω := 0) (ht_Icc j)
      rw [herr] at hnorm
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] at hnorm
      have hzero : r.eval (RingHom.id ℂ) (Complex.I * t j) - 1 = 0 :=
        norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
      simpa [RatFunc.eval] using sub_eq_zero.mp hzero
  · obtain ⟨rBest, hrBest, hErr⟩ := exists_unitaryBestApproximant n ω
    have hlt : imagUniformError ω rBest < 2 := hErr ▸ unitaryBestError_lt_two hω0 hω_lt
    obtain ⟨η, heq⟩ :=
      exists_unitaryPhaseEquioscillating_of_unitaryBestApproximant hω_pos hrBest hlt hErr
    refine ⟨rBest, ⟨hrBest, hErr⟩, fun r ⟨hr, herr⟩ ↦ ?_⟩
    exact heq.eq_of_imagUniformError_le hrBest hr hlt (by linarith)

/-! ### Canonical Unitary Best Approximant Selector, Symmetry, and Convergence -/

/-- Canonical unitary best approximant `r̃ ∈ unitaryRatSet n` to `x ↦ exp (i ω x)` on `[-1, 1]`. -/
noncomputable def unitaryBestApproximant (n : ℕ) (ω : ℝ) : RatFunc ℂ :=
  Classical.choose (exists_unitaryBestApproximant n ω)

/-- Definitional unfolding of `RatFunc.unitaryBestApproximant`. -/
theorem unitaryBestApproximant_def (n : ℕ) (ω : ℝ) :
    unitaryBestApproximant n ω = Classical.choose (exists_unitaryBestApproximant n ω) := by rfl

/-- Membership of `RatFunc.unitaryBestApproximant n ω` in `RatFunc.unitaryRatSet n`. -/
theorem unitaryBestApproximant_mem_unitaryRatSet (n : ℕ) (ω : ℝ) :
    unitaryBestApproximant n ω ∈ unitaryRatSet n :=
  (Classical.choose_spec (exists_unitaryBestApproximant n ω)).1

/-- Unitarity of `RatFunc.unitaryBestApproximant n ω` along `iℝ`. -/
theorem unitaryBestApproximant_isImagUnitary (n : ℕ) (ω : ℝ) :
    (unitaryBestApproximant n ω).IsImagUnitary :=
  (mem_unitaryRatSet_iff.mp (unitaryBestApproximant_mem_unitaryRatSet n ω)).2.2

/-- Optimal error identity for `RatFunc.unitaryBestApproximant`. -/
@[simp]
theorem imagUniformError_unitaryBestApproximant (n : ℕ) (ω : ℝ) :
    imagUniformError ω (unitaryBestApproximant n ω) = unitaryBestError n ω :=
  (Classical.choose_spec (exists_unitaryBestApproximant n ω)).2

/-- Uniqueness equality: for `0 ≤ ω < (n + 1) * π`, any minimizer in `unitaryRatSet n` equals
`unitaryBestApproximant n ω`. -/
theorem unitaryBestApproximant_eq_of_minimizer {n : ℕ} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n)
    (herr : imagUniformError ω r = unitaryBestError n ω) :
    r = unitaryBestApproximant n ω := by
  obtain ⟨r₀, _, hr₀_uniq⟩ := existsUnique_unitaryBestApproximant n hω0 hω_lt
  exact (hr₀_uniq r ⟨hr, herr⟩).trans
    (hr₀_uniq (unitaryBestApproximant n ω)
      ⟨unitaryBestApproximant_mem_unitaryRatSet n ω,
       imagUniformError_unitaryBestApproximant n ω⟩).symm

/-- Normalization `unitaryBestApproximant n 0 = 1`. -/
@[simp]
theorem unitaryBestApproximant_zero (n : ℕ) : unitaryBestApproximant n 0 = 1 :=
  (unitaryBestApproximant_eq_of_minimizer le_rfl (by positivity) (one_mem_unitaryRatSet n) (by
    rw [unitaryBestError_zero]
    refine le_antisymm ?_ (imagUniformError_nonneg 0 1)
    rw [isImagUnitary_one.imagUniformError_le_iff]
    intro x _
    simp)).symm

/-- Equioscillation of `RatFunc.unitaryBestApproximant n ω` for `0 < ω < (n + 1) * π`. -/
theorem unitaryBestApproximant_equioscillating (n : ℕ) {ω : ℝ} (hω0 : 0 < ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) :
    ∃ η : Fin (2 * n + 2) → ℝ,
      IsUnitaryPhaseEquioscillating n ω (unitaryBestApproximant n ω) η :=
  exists_unitaryPhaseEquioscillating_of_unitaryBestApproximant hω0
    (unitaryBestApproximant_mem_unitaryRatSet n ω)
    (by rw [imagUniformError_unitaryBestApproximant]; exact unitaryBestError_lt_two hω0.le hω_lt)
    (imagUniformError_unitaryBestApproximant n ω)

/-- Non-degeneracy of `RatFunc.unitaryBestApproximant n ω` for `0 < ω < (n + 1) * π`. -/
theorem unitaryBestApproximant_not_isDegenerateOfDeg (n : ℕ) {ω : ℝ} (hω0 : 0 < ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) :
    ¬ IsDegenerateOfDeg n (unitaryBestApproximant n ω) := by
  obtain ⟨η, heq⟩ := unitaryBestApproximant_equioscillating n hω0 hω_lt
  exact heq.not_isDegenerateOfDeg hω0 (unitaryBestApproximant_mem_unitaryRatSet n ω)

/-- Symmetry `r(-z)⁻¹ = r(z)` of `RatFunc.unitaryBestApproximant n ω` for
`0 ≤ ω < (n + 1) * π`. -/
theorem unitaryBestApproximant_isImagSymmetric (n : ℕ) {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) :
    (unitaryBestApproximant n ω).IsImagSymmetric := by
  set r : RatFunc ℂ := unitaryBestApproximant n ω
  have hr : r ∈ unitaryRatSet n := unitaryBestApproximant_mem_unitaryRatSet n ω
  have hu : r.IsImagUnitary := (mem_unitaryRatSet_iff.mp hr).2.2
  set s : RatFunc ℂ := scaleReal (-1) r
  have hs : s ∈ unitaryRatSet n := scaleReal_mem_unitaryRatSet (-1) hr
  have hsu : s.IsImagUnitary := (mem_unitaryRatSet_iff.mp hs).2.2
  set rRev : RatFunc ℂ := s⁻¹
  have hrRev : rRev ∈ unitaryRatSet n := IsImagUnitary.inv_mem_unitaryRatSet hs
  have hrRev_u : rRev.IsImagUnitary := (mem_unitaryRatSet_iff.mp hrRev).2.2
  have herr_pt : ∀ x : ℝ,
      ‖rRev.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ =
        ‖r.eval (RingHom.id ℂ) (Complex.I * ((-x : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ω * ((-x : ℝ) : ℂ))‖ := fun x ↦ by
    have h1 : s.eval (RingHom.id ℂ) (Complex.I * x) =
        r.eval (RingHom.id ℂ) (Complex.I * ((-x : ℝ) : ℂ)) := by
      simpa [s] using scaleReal_eval_imag (c := -1) hu x
    have hinv_s : (s.eval (RingHom.id ℂ) (Complex.I * x))⁻¹ =
        star (s.eval (RingHom.id ℂ) (Complex.I * x)) := by
      have hm : s.eval (RingHom.id ℂ) (Complex.I * x) *
          star (s.eval (RingHom.id ℂ) (Complex.I * x)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hsu.norm_eval_imag x]; norm_num
      exact inv_eq_of_mul_eq_one_right hm
    have hinv_e : Complex.exp (Complex.I * ω * x) =
        star (Complex.exp (Complex.I * ω * ((-x : ℝ) : ℂ))) := by
      have harg : Complex.I * (ω : ℂ) * ((-x : ℝ) : ℂ) = ((- (ω * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    calc ‖rRev.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖
        = ‖(s.eval (RingHom.id ℂ) (Complex.I * x))⁻¹ - Complex.exp (Complex.I * ω * x)‖ := by
          rw [show rRev = s⁻¹ from rfl, hsu.eval_inv_imag x]
      _ = ‖star (r.eval (RingHom.id ℂ) (Complex.I * ((-x : ℝ) : ℂ))) -
            star (Complex.exp (Complex.I * ω * ((-x : ℝ) : ℂ)))‖ := by
          rw [hinv_s, h1, hinv_e]
      _ = ‖star (r.eval (RingHom.id ℂ) (Complex.I * ((-x : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ω * ((-x : ℝ) : ℂ)))‖ := by rw [star_sub]
      _ = ‖r.eval (RingHom.id ℂ) (Complex.I * ((-x : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ω * ((-x : ℝ) : ℂ))‖ := norm_star _
  have herr_eq : imagUniformError ω rRev = unitaryBestError n ω := by
    refine le_antisymm ?_ (unitaryBestError_le_imagUniformError hrRev)
    rw [hrRev_u.imagUniformError_le_iff]
    intro x hx
    rw [herr_pt x, ← imagUniformError_unitaryBestApproximant n ω]
    exact hu.norm_sub_exp_le_imagUniformError ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hEq : rRev = r := unitaryBestApproximant_eq_of_minimizer hω0 hω_lt hrRev herr_eq
  rw [isImagSymmetric_def]
  have hs_div : s =
      algebraMap ℂ[X] ℂ⟮X⟯ (r.num.comp (-Polynomial.X)) /
        algebraMap ℂ[X] ℂ⟮X⟯ (r.denom.comp (-Polynomial.X)) := by
    simp [s, scaleReal_def]
  have hrRev_div : rRev =
      algebraMap ℂ[X] ℂ⟮X⟯ (r.denom.comp (-Polynomial.X)) /
        algebraMap ℂ[X] ℂ⟮X⟯ (r.num.comp (-Polynomial.X)) := by
    change s⁻¹ = _
    rw [hs_div, inv_div]
  have hnum_neg0 : r.num.comp (-Polynomial.X) ≠ 0 := fun h0 ↦ hu.num_eval_imag_ne_zero 0 (by
    have h1 := congrArg (fun p : ℂ[X] ↦ p.eval 0) h0
    simpa using h1)
  have hdiv : algebraMap ℂ[X] ℂ⟮X⟯ (r.denom.comp (-Polynomial.X)) /
        algebraMap ℂ[X] ℂ⟮X⟯ (r.num.comp (-Polynomial.X)) =
      algebraMap ℂ[X] ℂ⟮X⟯ r.num / algebraMap ℂ[X] ℂ⟮X⟯ r.denom := by
    rw [← hrRev_div, hEq, RatFunc.num_div_denom]
  have hcross := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hnum_neg0)
    (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).mp hdiv
  rw [← map_mul, ← map_mul] at hcross
  have hinj := (FaithfulSMul.algebraMap_injective ℂ[X] ℂ⟮X⟯)
  have hpoly := hinj hcross
  linear_combination -hpoly

/-- **Mirrored equioscillation nodes**: whenever a symmetric unitary approximant
`r ∈ unitaryRatSet n` with `0 < ω` and `imagUniformError ω r < 2` equioscillates at
`η : Fin (2 * n + 2) → ℝ`, the nodes satisfy `η (Fin.rev j) = -η j` for all
`j : Fin (2 * n + 2)`. -/
theorem isUnitaryPhaseEquioscillating_sym_mirrored {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n) (hsym : r.IsImagSymmetric)
    (hlt : imagUniformError ω r < 2) {η : Fin (2 * n + 2) → ℝ}
    (heq : IsUnitaryPhaseEquioscillating n ω r η) (j : Fin (2 * n + 2)) :
    η (Fin.rev j) = -η j := by
  have heq' := heq
  rw [isUnitaryPhaseEquioscillating_def] at heq'
  rcases heq' with ⟨heq_mono, heq_mem, heq_val⟩
  have hu := (mem_unitaryRatSet_iff.mp hr).2.2
  have hr0_ne : r.eval (RingHom.id ℂ) 0 ≠ -1 := fun h0 ↦ by
    have hnorm := hu.norm_sub_exp_le_imagUniformError (ω := ω) (x := 0) (by norm_num)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, h0] at hnorm
    norm_num at hnorm
    linarith
  have hodd : ∀ x : ℝ, phaseFun r (-x) = -phaseFun r x := hsym.phaseFun_neg hu hr0_ne
  let g_neg : Fin (2 * n + 2) → ℝ := fun k ↦ -η (Fin.rev k)
  have hg_mono : StrictMono g_neg := fun a b hab ↦
    neg_lt_neg (heq_mono (Fin.rev_lt_rev.mpr hab))
  have hg_mem : ∀ k, g_neg k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    have h1 := heq_mem (Fin.rev k)
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have hg_ext : ∀ k : Fin (2 * n + 2), g_neg k ∈ Set.range η := fun k ↦ by
    rw [← heq.abs_phaseError_eq_iff_mem_range hω hr (hg_mem k)]
    have h1 := heq_val (Fin.rev k)
    dsimp [g_neg]
    rw [hodd (η (Fin.rev k)),
      show -phaseFun r (η (Fin.rev k)) - ω * (-η (Fin.rev k)) =
        -(phaseFun r (η (Fin.rev k)) - ω * η (Fin.rev k)) by ring,
      abs_neg, h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (maxPhaseError_nonneg ω r)]
  have hbij : ∀ k : Fin (2 * n + 2), ∃ i : Fin (2 * n + 2), η i = g_neg k := hg_ext
  choose φ hφ using hbij
  have hφ_mono : StrictMono φ := fun a b hab ↦
    heq_mono.lt_iff_lt.mp (by rw [hφ a, hφ b]; exact hg_mono hab)
  have hφ_id : ∀ k : Fin (2 * n + 2), φ k = k := by
    have hle : ∀ k : Fin (2 * n + 2), k.val ≤ (φ k).val := fun k ↦ by
      induction k using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ k ih =>
          have hlt' : (φ k.castSucc).val < (φ k.succ).val := hφ_mono Fin.castSucc_lt_succ
          change (k : ℕ) ≤ (φ k.castSucc).val at ih
          rw [Fin.val_succ]
          omega
    have hge : ∀ k : Fin (2 * n + 2), (φ k).val ≤ k.val := fun k ↦ by
      induction k using Fin.reverseInduction with
      | last => exact Nat.le_of_lt_succ (φ (Fin.last _)).isLt
      | cast k ih =>
          have hlt' : (φ k.castSucc).val < (φ k.succ).val := hφ_mono Fin.castSucc_lt_succ
          change (φ k.succ).val ≤ (k.succ : ℕ) at ih
          rw [Fin.val_succ] at ih
          change (φ k.castSucc).val ≤ (k : ℕ)
          omega
    exact fun k ↦ Fin.ext (Nat.le_antisymm (hge k) (hle k))
  have hEq : η j = -η (Fin.rev j) := by
    have := hφ j
    rwa [hφ_id j] at this
  linarith [hEq]

/-- **Symmetric interpolation nodes**: for a symmetric equioscillating approximant
`r ∈ unitaryRatSet n` with `0 < ω` and `imagUniformError ω r < 2`, there exist mirrored
interpolation nodes `x : Fin (2 * n + 1) → ℝ` (`x (Fin.rev j) = -x j` and `x ⟨n, _⟩ = 0`)
interlaced with `η` and interpolating `x ↦ exp (i ω x)`. -/
theorem exists_symmetric_interp_nodes {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n) (hsym : r.IsImagSymmetric)
    (hlt : imagUniformError ω r < 2) {η : Fin (2 * n + 2) → ℝ}
    (heq : IsUnitaryPhaseEquioscillating n ω r η) :
    ∃ x : Fin (2 * n + 1) → ℝ,
      (∀ j : Fin (2 * n + 1), η j.castSucc < x j ∧ x j < η j.succ) ∧
      (∀ j : Fin (2 * n + 1),
        r.eval (RingHom.id ℂ) (Complex.I * x j) = Complex.exp (Complex.I * ω * x j)) ∧
      (∀ j : Fin (2 * n + 1), x (Fin.rev j) = -x j) := by
  have heq_mono : StrictMono η := by
    have h := heq
    rw [isUnitaryPhaseEquioscillating_def] at h
    exact h.1
  have hu := (mem_unitaryRatSet_iff.mp hr).2.2
  obtain ⟨x₀, hx₀_inter, hx₀_int⟩ := heq.exists_interp_nodes hω hu
  have hmir := isUnitaryPhaseEquioscillating_sym_mirrored hω hr hsym hlt heq
  have hr0_ne : r.eval (RingHom.id ℂ) 0 ≠ -1 := fun h0 ↦ by
    have hnorm := hu.norm_sub_exp_le_imagUniformError (ω := ω) (x := 0) (by norm_num)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, h0] at hnorm
    norm_num at hnorm
    linarith
  have hr0_one : r.eval (RingHom.id ℂ) 0 = 1 := by
    have hconj : star (r.eval (RingHom.id ℂ) 0) = r.eval (RingHom.id ℂ) 0 := by
      simpa using hsym.star_eval_neg_imag hu 0
    have him : (r.eval (RingHom.id ℂ) 0).im = 0 := by
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hsq : (r.eval (RingHom.id ℂ) 0).re ^ 2 = 1 := by
      have h1 := Complex.normSq_eq_norm_sq (r.eval (RingHom.id ℂ) 0)
      rw [show ‖r.eval (RingHom.id ℂ) 0‖ = 1 by simpa using hu.norm_eval_imag 0,
        Complex.normSq_apply, him, mul_zero, add_zero, one_pow, ← sq] at h1
      exact h1
    rcases sq_eq_one_iff.mp hsq with hre | hre
    · exact Complex.ext hre him
    · exact absurd (Complex.ext hre (by simpa using him)) hr0_ne
  let x : Fin (2 * n + 1) → ℝ := fun j ↦
    if j.val < n then x₀ j else if j.val = n then 0 else -x₀ (Fin.rev j)
  refine ⟨x, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · dsimp [x]
    split_ifs with hj_lt hj_eq
    · exact hx₀_inter j
    · have hrev_n : Fin.rev (⟨n, by omega⟩ : Fin (2 * n + 2)) = ⟨n + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      have hmid : η ⟨n, by omega⟩ < η ⟨n + 1, by omega⟩ :=
        heq_mono (Fin.lt_def.mpr (by simp))
      have hneg := hmir ⟨n, by omega⟩
      rw [hrev_n] at hneg
      have hlo : η j.castSucc < 0 := by
        have : j.castSucc = ⟨n, by omega⟩ := Fin.ext (by simp [hj_eq])
        rw [this]
        linarith
      have hhi : 0 < η j.succ := by
        have : j.succ = ⟨n + 1, by omega⟩ := Fin.ext (by simp [hj_eq])
        rw [this]
        linarith
      exact ⟨hlo, hhi⟩
    · have hj_gt : n < j.val := by omega
      have h1 := hx₀_inter (Fin.rev j)
      have h2 := hmir (Fin.rev j).succ
      have h3 := hmir (Fin.rev j).castSucc
      have heq1 : Fin.rev (Fin.rev j).succ = j.castSucc := by
        ext; simp; omega
      have heq2 : Fin.rev (Fin.rev j).castSucc = j.succ := by
        ext; simp; omega
      rw [heq1] at h2
      rw [heq2] at h3
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · dsimp [x]
    split_ifs with hj_lt hj_eq
    · exact hx₀_int j
    · simpa using hr0_one
    · rw [show Complex.I * ((-x₀ (Fin.rev j) : ℝ) : ℂ) =
          Complex.I * ((- (x₀ (Fin.rev j)) : ℝ) : ℂ) from rfl,
        ← Complex.conj_conj (r.eval (RingHom.id ℂ) _)]
      have hstar := hsym.star_eval_neg_imag hu (x₀ (Fin.rev j))
      rw [Complex.star_def] at hstar
      rw [hstar, hx₀_int (Fin.rev j)]
      rw [show (starRingEnd ℂ) (Complex.exp (Complex.I * (ω : ℂ) * (x₀ (Fin.rev j) : ℂ))) =
          Complex.exp ((starRingEnd ℂ) (Complex.I * (ω : ℂ) * (x₀ (Fin.rev j) : ℂ))) from
            (Complex.exp_conj _).symm]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
  · dsimp [x]
    have hj_lt_len : j.val < 2 * n + 1 := j.isLt
    split_ifs <;> try omega
    · rw [neg_neg]
    · simp
    · rw [Fin.rev_rev]

/-- **Convergence to the unitary best approximant**: for `0 ≤ ω < (n + 1) * π`, if a sequence
`r : ℕ → RatFunc ℂ` in `unitaryRatSet n` satisfies
`imagUniformError ω (r j) → unitaryBestError n ω`, then
`imagUniformDist (r j) (unitaryBestApproximant n ω) → 0`. -/
theorem tendsto_imagUniformDist_unitaryBestApproximant {n : ℕ} {ω : ℝ}
    (hω0 : 0 ≤ ω) (hω_lt : ω < (n + 1 : ℝ) * Real.pi)
    {r : ℕ → RatFunc ℂ} (hr_mem : ∀ j, r j ∈ unitaryRatSet n)
    (htend : Filter.Tendsto (fun j ↦ imagUniformError ω (r j)) Filter.atTop
      (nhds (unitaryBestError n ω))) :
    Filter.Tendsto (fun j ↦ imagUniformDist (r j) (unitaryBestApproximant n ω))
      Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hω0 with rfl | hω_pos
  · rw [unitaryBestApproximant_zero]
    rw [unitaryBestError_zero] at htend
    have hdist_eq : ∀ j, imagUniformDist (r j) 1 = imagUniformError 0 (r j) := fun j ↦ by
      simp [imagUniformDist_def, imagUniformError_def]
    simpa [hdist_eq] using htend
  · exact tendsto_imagUniformDist_of_unique_nondeg_minimizer
      (unitaryBestApproximant_mem_unitaryRatSet n ω)
      (unitaryBestApproximant_not_isDegenerateOfDeg n hω_pos hω_lt)
      (fun r' hr' herr ↦ unitaryBestApproximant_eq_of_minimizer hω0 hω_lt hr' herr)
      hr_mem htend

end RatFunc
