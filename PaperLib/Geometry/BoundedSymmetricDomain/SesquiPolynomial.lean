module

public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Normalized Sesqui-Polynomials, Potential Rigidity, and Chan–Mok Integrality

Normalized sesqui-polynomial kernels `Complex.IsSesquiPolynomial` on complex normed spaces, closure
laws and classical Bergman denominators, global Kähler potential and real-power product rigidity on
open balanced domains, local bivariate disk power identities, and Chan–Mok exponent integrality.

## Main declarations

* `Complex.IsSesquiPolynomial`, `Complex.IsSesquiPolynomial.contDiff_diag`,
  `Complex.IsSesquiPolynomial.comp_clm`, `Complex.IsSesquiPolynomial.mul`: sesqui-polynomial API.
* `Complex.isSesquiPolynomial_one_sub_inner`, `Complex.isSesquiPolynomial_det_one_sub_matrixTwo`:
  classical Bergman denominators.
* `Complex.eq_and_prod_rpow_eq_of_leviForm_sum_neg_log_eq`,
  `Complex.sesquiPolynomial_disk_re_and_bivariate_eq_of_leviForm_eq`: potential and disk rigidity.
* `Complex.exists_nat_eq_of_sesquiPolynomial_disk_power`,
  `Complex.exists_nat_eq_of_leviForm_neg_log_sesquiPolynomial`: Chan–Mok exponent integrality.
-/

public section

open Filter Function Metric Set
open scoped Topology ENNReal NNReal ContDiff

namespace Complex

section ScalarAnalyticity

private lemma clm_iteratedFDeriv_comp_right_of_isOpen {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    (L : V₁ →L[ℂ] V₂) {f : V₂ → ℂ} {s : Set V₂} (hs : IsOpen s) (hf : ContDiffOn ℂ ⊤ f s)
    {x : V₁} (hx : L x ∈ s) (n : ℕ) : iteratedFDeriv ℂ n (f ∘ L) x =
      (iteratedFDeriv ℂ n f (L x)).compContinuousLinearMap (fun _ ↦ L) := by
  have hs' : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen n hs' hx, ← iteratedFDerivWithin_of_isOpen n hs hx]
  exact L.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hs'.uniqueDiffOn hx (by simp)

private lemma rademacher_polarization {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}
    (Φ : (Fin n → E) →ₘₗ[ℂ] ℂ) (hsym : ∀ (σ : Equiv.Perm (Fin n)) (u : Fin n → E), Φ (u ∘ σ) = Φ u)
    (u : Fin n → E) : ∑ ε : Fin n → Bool, (∏ i, (if ε i then (1 : ℂ) else -1)) *
      Φ (fun _ ↦ ∑ j, (if ε j then (1 : ℂ) else -1) • u j) =
        (2 : ℂ) ^ n * (n.factorial : ℂ) * Φ u := by
  let sgn (b : Bool) : ℂ := if b then 1 else -1
  have hsgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
  have hexp (ε : Fin n → Bool) : (∏ i, sgn (ε i)) * Φ (fun _ ↦ ∑ j, sgn (ε j) • u j) =
      ∑ f : Fin n → Fin n, ((∏ i, sgn (ε i)) * ∏ k, sgn (ε (f k))) * Φ (u ∘ f) := by
    rw [Φ.map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Φ.map_smul_univ]; simp [Function.comp_def, smul_eq_mul, mul_assoc]
  change ∑ ε : Fin n → Bool, (∏ i, sgn (ε i)) * Φ (fun _ ↦ ∑ j, sgn (ε j) • u j) = _
  simp_rw [hexp]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
  have hS (f : Fin n → Fin n) : (∑ ε : Fin n → Bool, (∏ i, sgn (ε i)) * ∏ k, sgn (ε (f k))) =
      if Function.Surjective f then (2 : ℂ) ^ n else 0 := by
    split_ifs with hf
    · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf)
      have hpr (ε : Fin n → Bool) : (∏ i, sgn (ε i)) * ∏ k, sgn (ε (f k)) = 1 := by
        change (∏ i, sgn (ε i)) * ∏ k, sgn (ε (σ k)) = 1
        rw [Equiv.prod_comp σ (fun i ↦ sgn (ε i)), ← Finset.prod_mul_distrib]; simp [hsgn_sq]
      simp [hpr]
    · rw [Function.Surjective] at hf; push Not at hf; obtain ⟨i₀, hi₀⟩ := hf
      let flp : Equiv.Perm (Fin n → Bool) := ⟨fun ε ↦ update ε i₀ (!ε i₀),
        fun ε ↦ update ε i₀ (!ε i₀), fun ε ↦ by ext i; by_cases h : i = i₀ <;> simp [h],
        fun ε ↦ by ext i; by_cases h : i = i₀ <;> simp [h]⟩
      let term (ε : Fin n → Bool) : ℂ := (∏ i, sgn (ε i)) * ∏ k, sgn (ε (f k))
      have hneg (ε : Fin n → Bool) : term (flp ε) = -term ε := by
        have hfk : (∏ k, sgn (flp ε (f k))) = ∏ k, sgn (ε (f k)) :=
          Finset.prod_congr rfl fun k _ ↦ by simp [flp, hi₀ k]
        have hfi : (∏ i, sgn (flp ε i)) = -∏ i, sgn (ε i) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase _ (fun i ↦ sgn (ε i)) (Finset.mem_univ i₀)]
          have her : ∏ x ∈ Finset.univ.erase i₀, sgn (flp ε x) =
              ∏ x ∈ Finset.univ.erase i₀, sgn (ε x) :=
            Finset.prod_congr rfl fun x hx ↦ by simp [flp, Finset.ne_of_mem_erase hx]
          have hi0 : sgn (flp ε i₀) = -sgn (ε i₀) := by simp [flp]; cases ε i₀ <;> simp [sgn]
          rw [her, hi0, neg_mul]
        dsimp only [term]; rw [hfi, hfk, neg_mul]
      have hsum_eq : ∑ ε, term ε = -∑ ε, term ε :=
        (Equiv.sum_comp flp term).symm.trans (by simp [hneg])
      have h2 : (2 : ℂ) * ∑ ε, term ε = 0 := by linear_combination hsum_eq
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  simp_rw [hS, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [← Finset.sum_bij (s := Finset.univ) (f := fun _ ↦ (2 : ℂ) ^ n * Φ u)
    (fun (σ : Equiv.Perm (Fin n)) _ ↦ (σ : Fin n → Fin n))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩)
    (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
    (fun f hf ↦ ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp
      (Finset.mem_filter.mp hf).2), Finset.mem_univ _, rfl⟩) fun σ _ ↦ by rw [hsym σ u]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma sym_multilinear_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) {n : ℕ} (Φ : (Fin n → E) →ₘₗ[ℂ] ℂ)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (u : Fin n → E), Φ (u ∘ σ) = Φ u)
    (hdiag : ∀ w : E, ‖w‖ ≤ r₀ → ‖Φ (fun _ ↦ w)‖ ≤ M) (v : Fin n → E) :
    ‖Φ v‖ ≤ M * (Real.exp 1 / r₀) ^ n * ∏ i, ‖v i‖ := by
  by_cases hzero : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hzero; rw [Φ.map_coord_zero i hi, norm_zero]
    exact mul_nonneg (mul_nonneg hM.le (pow_nonneg (by positivity) n))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  push Not at hzero; rcases n with _ | n
  · rw [show v = fun _ ↦ 0 from Subsingleton.elim _ _]; simpa using hdiag 0 (by simpa using hr₀.le)
  · let m := n + 1; have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    let R : Fin m → ℝ := fun i ↦ r₀ / ((m : ℝ) * ‖v i‖)
    have hR_pos (i : Fin m) : 0 < R i :=
      div_pos hr₀ (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (norm_pos_iff.mpr (hzero i)))
    let u : Fin m → E := fun i ↦ (R i : ℂ) • v i
    have hpol := congrArg Norm.norm (rademacher_polarization Φ hsym u)
    have hlhs : ‖∑ ε : Fin m → Bool, (∏ i, (if ε i then (1 : ℂ) else -1)) *
        Φ (fun _ ↦ ∑ j, (if ε j then (1 : ℂ) else -1) • u j)‖ ≤ (2 : ℝ) ^ m * M := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ M) fun ε _ ↦ ?_).trans_eq (by simp))
      have hpr1 : ‖∏ i : Fin m, (if ε i then (1 : ℂ) else -1)‖ = 1 := by
        rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ by cases ε i <;> simp
      rw [norm_mul, hpr1, one_mul]; refine hdiag _ ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ r₀ / (m : ℝ)) fun j _ ↦ ?_).trans_eq
          (by simp [Finset.sum_const, mul_div_cancel₀ r₀ hm_ne])))
      have hs1 : ‖(if ε j then (1 : ℂ) else -1)‖ = 1 := by cases ε j <;> simp
      have hvj : 0 < ‖v j‖ := norm_pos_iff.mpr (hzero j)
      rw [norm_smul, hs1, one_mul, show u j = (R j : ℂ) • v j from rfl, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (hR_pos j).le]
      exact le_of_eq (by dsimp only [R]; field_simp [hvj.ne', hm_ne])
    rw [hpol, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast] at hlhs
    have hu_le : ‖Φ u‖ ≤ (m.factorial : ℝ)⁻¹ * M := by
      have hm_le : (m.factorial : ℝ) * ‖Φ u‖ ≤ M :=
        le_of_mul_le_mul_left (by linarith) (by positivity : 0 < (2 : ℝ) ^ m)
      rwa [inv_mul_eq_div, le_div_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos m))]
    have hprod_pos : 0 < ∏ i : Fin m, R i := Finset.prod_pos fun i _ ↦ hR_pos i
    rw [show Φ u = (∏ i : Fin m, (R i : ℂ)) * Φ v by
        simpa [u, smul_eq_mul] using Φ.map_smul_univ (fun i ↦ (R i : ℂ)) v,
      norm_mul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_of_nonneg hprod_pos.le] at hu_le
    have hv_le : ‖Φ v‖ ≤ (m.factorial : ℝ)⁻¹ * (M / ∏ i : Fin m, R i) := by
      rw [mul_div_assoc', le_div_iff₀' hprod_pos]; exact hu_le
    have hdiv_R : M / ∏ i : Fin m, R i = M * ((m : ℝ) / r₀) ^ m * ∏ i : Fin m, ‖v i‖ := by
      have hR_eq (i : Fin m) : R i = (r₀ / (m : ℝ)) / ‖v i‖ := div_mul_eq_div_div _ _ _
      simp_rw [hR_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [div_div_eq_mul_div, div_eq_mul_inv, inv_div, ← div_pow]; ring
    have hexp : (m : ℝ) ^ m / m.factorial ≤ Real.exp 1 ^ m := by
      simpa [Real.exp_natCast_mul, mul_one] using
        (Finset.single_le_sum (f := fun k : ℕ ↦ (m : ℝ) ^ k / k.factorial) (fun _ _ ↦ by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
          (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
    calc ‖Φ v‖ ≤ (m.factorial : ℝ)⁻¹ * (M * ((m : ℝ) / r₀) ^ m * ∏ i, ‖v i‖) := hdiv_R ▸ hv_le
      _ = M * ((1 / r₀) ^ m * ((m : ℝ) ^ m / m.factorial)) * ∏ i, ‖v i‖ := by
          rw [show (m : ℝ) / r₀ = (1 / r₀) * (m : ℝ) by ring, mul_pow]; ring
      _ ≤ M * ((1 / r₀) ^ m * Real.exp 1 ^ m) * ∏ i, ‖v i‖ := by gcongr
      _ = M * (Real.exp 1 / r₀) ^ m * ∏ i, ‖v i‖ := by
          rw [← mul_pow, show (1 / r₀) * Real.exp 1 = Real.exp 1 / r₀ by ring]

private lemma raw_update_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f : E → ℂ} {z₀ : E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hz₀ : z₀ ∈ U)
    {n : ℕ} (v : Fin n → E) (j : Fin n) (a b : ℂ) (w₁ w₂ : E) :
    iteratedFDeriv ℂ n (fun t : Fin n → ℂ ↦ f (z₀ + ∑ i, t i • update v j (a • w₁ + b • w₂) i)) 0
        (fun i ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) i 1) =
      a * iteratedFDeriv ℂ n (fun t : Fin n → ℂ ↦ f (z₀ + ∑ i, t i • update v j w₁ i)) 0
          (fun i ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) i 1) +
        b * iteratedFDeriv ℂ n (fun t : Fin n → ℂ ↦ f (z₀ + ∑ i, t i • update v j w₂ i)) 0
          (fun i ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) i 1) := by
  let H : ((Fin n → ℂ) × ℂ) → ℂ := fun p ↦
    f (z₀ + ∑ i ∈ Finset.univ.erase j, p.1 i • v i + p.1 j • w₁ + p.2 • w₂)
  let WH : Set ((Fin n → ℂ) × ℂ) :=
    {p | z₀ + ∑ i ∈ Finset.univ.erase j, p.1 i • v i + p.1 j • w₁ + p.2 • w₂ ∈ U}
  have hWH_open : IsOpen WH := hU.preimage (by fun_prop)
  have h0WH : (0 : (Fin n → ℂ) × ℂ) ∈ WH := by simpa [WH] using hz₀
  have haff : Differentiable ℂ (fun p : (Fin n → ℂ) × ℂ ↦
      z₀ + ∑ i ∈ Finset.univ.erase j, p.1 i • v i + p.1 j • w₁ + p.2 • w₂) := by fun_prop
  have hH_smooth : ContDiffOn ℂ ⊤ H WH :=
    (hf.comp haff.differentiableOn fun _ hp ↦ hp).contDiffOn_of_finiteDimensional hWH_open
  let prF (i : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let A (c₁ c₂ : ℂ) : (Fin n → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ) := ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i ↦ if i = j then c₁ • prF j else prF i) (c₂ • prF j)
  have hcomp (c₁ c₂ : ℂ) : (fun t : Fin n → ℂ ↦
      f (z₀ + ∑ i, t i • update v j (c₁ • w₁ + c₂ • w₂) i)) = H ∘ A c₁ c₂ := by
    ext t; dsimp only [Function.comp_apply, H, A]; congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), update_self,
      show ∑ i ∈ Finset.univ.erase j, t i • update v j (c₁ • w₁ + c₂ • w₂) i =
        ∑ i ∈ Finset.univ.erase j, (if i = j then c₁ • prF j else prF i) t • v i from
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi, prF]]
    simp only [prF, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ↓reduceIte, smul_add, smul_smul, mul_comm]; abel
  let u (i : Fin n) : (Fin n → ℂ) × ℂ :=
    (if i = j then 0 else Pi.single (M := fun _ : Fin n ↦ ℂ) i 1, 0)
  let e₁ : (Fin n → ℂ) × ℂ := (Pi.single (M := fun _ : Fin n ↦ ℂ) j 1, 0)
  let e₂ : (Fin n → ℂ) × ℂ := (0, 1)
  have hA_single (c₁ c₂ : ℂ) : (fun i ↦ A c₁ c₂ (Pi.single (M := fun _ : Fin n ↦ ℂ) i 1)) =
      update u j (c₁ • e₁ + c₂ • e₂) := by
    funext i; rw [Prod.ext_iff]; refine ⟨funext fun k ↦ ?_, ?_⟩
    · by_cases hij : i = j <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [A, prF, u, e₁, e₂, *]
    · by_cases hij : i = j <;> simp [A, prF, u, e₁, e₂, *]
  have heval (c₁ c₂ : ℂ) : iteratedFDeriv ℂ n
      (fun t : Fin n → ℂ ↦ f (z₀ + ∑ i, t i • update v j (c₁ • w₁ + c₂ • w₂) i)) 0
        (fun i ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) i 1) =
      c₁ * (iteratedFDeriv ℂ n H 0) (update u j e₁) +
        c₂ * (iteratedFDeriv ℂ n H 0) (update u j e₂) := by
    rw [hcomp c₁ c₂, clm_iteratedFDeriv_comp_right_of_isOpen (A c₁ c₂) hWH_open hH_smooth
      (by rw [map_zero]; exact h0WH) n]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, hA_single]
    rw [(iteratedFDeriv ℂ n H 0).map_update_add, (iteratedFDeriv ℂ n H 0).map_update_smul,
      (iteratedFDeriv ℂ n H 0).map_update_smul, smul_eq_mul, smul_eq_mul]
  have hw1 := heval 1 0; have hw2 := heval 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add, one_mul, zero_mul] at hw1 hw2
  rw [heval a b, hw1, hw2]

private lemma analyticAt_of_differentiableOn_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {f : E → ℂ} {z₀ : E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hz₀ : z₀ ∈ U) : AnalyticAt ℂ f z₀ := by
  have hf_cont : ContinuousAt f z₀ := (hf z₀ hz₀).differentiableAt (hU.mem_nhds hz₀) |>.continuousAt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hz₀) (hf_cont.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)))
  let r₀ : ℝ := δ / 2; have hr₀ : 0 < r₀ := half_pos hδ_pos
  have h2r₀ : 2 * r₀ = δ := by dsimp only [r₀]; ring
  have hball_U : ball z₀ (2 * r₀) ⊆ U := fun z hz ↦ (hδ_sub (h2r₀ ▸ hz)).1; let M : ℝ := ‖f z₀‖ + 1
  have hball_M (z : E) (hz : z ∈ ball z₀ (2 * r₀)) : ‖f z‖ ≤ M := by
    have hfz : dist (f z) (f z₀) < 1 := (hδ_sub (h2r₀ ▸ hz)).2
    rw [dist_eq_norm] at hfz; linarith [norm_sub_norm_le (f z) (f z₀)]
  let raw (n : ℕ) (v : Fin n → E) : ℂ :=
    (n.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ n (fun t : Fin n → ℂ ↦ f (z₀ + ∑ i, t i • v i)) 0
      (fun i ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) i 1)
  let mMap (n : ℕ) : (Fin n → E) →ₘₗ[ℂ] ℂ :=
    { toFun := raw n, map_update_add' := fun {dec} v j w₁ w₂ ↦ by
        cases Subsingleton.elim dec (instDecidableEqFin n)
        dsimp only [raw]; rw [← mul_add]; congr 1
        simpa only [one_smul, one_mul] using raw_update_linear hU hf hz₀ v j 1 1 w₁ w₂
      map_update_smul' := fun {dec} v j c w ↦ by
        cases Subsingleton.elim dec (instDecidableEqFin n)
        dsimp only [raw, RingHom.id_apply, smul_eq_mul]
        rw [← mul_left_comm (n.factorial : ℂ)⁻¹ c]; congr 1
        simpa only [zero_smul, add_zero, zero_mul] using raw_update_linear hU hf hz₀ v j c 0 w 0 }
  let symMap (n : ℕ) : (Fin n → E) →ₘₗ[ℂ] ℂ :=
    (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), (mMap n).domDomCongr σ
  have hsym (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : Fin n → E) : symMap n (u ∘ τ) = symMap n u := by
    simp only [symMap, smul_apply, sum_apply, MultilinearMap.domDomCongr_apply, Function.comp_apply]
    congr 1; exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ mMap n fun i ↦ u (σ i))
  have hdiag_eq (n : ℕ) (w : E) : symMap n (fun _ ↦ w) =
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun ζ : ℂ ↦ f (z₀ + ζ • w)) 0 := by
    have h1 : symMap n (fun _ ↦ w) = raw n (fun _ ↦ w) := by
      simp only [symMap, smul_apply, sum_apply, MultilinearMap.domDomCongr_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _
    let Ssum : (Fin n → ℂ) →L[ℂ] ℂ := ∑ i : Fin n, ContinuousLinearMap.proj i
    let Ugw : Set ℂ := {ζ | z₀ + ζ • w ∈ U}; have hUgw : IsOpen Ugw := hU.preimage (by fun_prop)
    have hgw_U : ContDiffOn ℂ ⊤ (fun ζ : ℂ ↦ f (z₀ + ζ • w)) Ugw :=
      (hf.comp ((differentiable_const z₀).add
        (differentiable_id.smul_const w)).differentiableOn fun _ hζ ↦ hζ).contDiffOn hUgw
    rw [h1, iteratedDeriv_eq_iteratedFDeriv]; dsimp only [raw]; congr 1
    rw [show (fun t : Fin n → ℂ ↦ f (z₀ + ∑ i, t i • w)) =
        (fun ζ : ℂ ↦ f (z₀ + ζ • w)) ∘ Ssum by ext t; simp [Ssum, Finset.sum_smul],
      clm_iteratedFDeriv_comp_right_of_isOpen Ssum hUgw hgw_U (by simpa [Ugw] using hz₀) n]
    simp [Ssum]
  have hgw_d {R : ℝ} {w : E} (hRw : R * ‖w‖ < 2 * r₀) :
      DifferentiableOn ℂ (fun ζ : ℂ ↦ f (z₀ + ζ • w)) (closedBall 0 R) :=
    (hf.mono hball_U).comp ((differentiable_const z₀).add
      (differentiable_id.smul_const w)).differentiableOn fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff] at hζ; rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
      nlinarith [norm_nonneg ζ, norm_nonneg w]
  have hm_bound (n : ℕ) := sym_multilinear_norm_le (M := M) hr₀ (by positivity) (symMap n) (hsym n)
    fun w hw ↦ by
      rw [hdiag_eq, norm_mul, norm_inv, Complex.norm_natCast]
      have hcau := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n zero_lt_one
        ((hgw_d (R := 1) (by linarith)).mono closure_ball_subset_closedBall).diffContOnCl
        fun ζ hζ ↦ hball_M _ <| by
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.mp hζ]
          linarith
      exact (mul_le_mul_of_nonneg_left (by simpa using hcau) (by positivity)).trans_eq
        (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) M)
  let p : FormalMultilinearSeries ℂ E ℂ := fun n ↦
    (symMap n).mkContinuous (M * (Real.exp 1 / r₀) ^ n) (hm_bound n)
  let ρ : ℝ≥0 := ⟨r₀ / Real.exp 1, by positivity⟩
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound M fun n ↦ by
    have hop := (symMap n).mkContinuous_norm_le (by positivity) (hm_bound n)
    have h1 : (Real.exp 1 / r₀) * (r₀ / Real.exp 1) = 1 := by
      field_simp [hr₀.ne', (Real.exp_pos 1).ne']
    exact (mul_le_mul_of_nonneg_right hop (pow_nonneg ρ.val_nonneg n)).trans_eq
      (by rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one])
  refine HasFPowerSeriesOnBall.analyticAt (p := p) (r := ρ)
    ⟨hrad, ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (div_pos hr₀ (Real.exp_pos 1))), fun {w} hw ↦ ?_⟩
  have hw_lt : ‖w‖ < r₀ := (by simpa [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] using hw :
    ‖w‖ < (ρ : ℝ)).trans (div_lt_self hr₀ (Real.one_lt_exp_iff.mpr zero_lt_one))
  have h1_mem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (3 / 2 : ℝ≥0) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, nnNorm_one, ENNReal.coe_lt_coe]
    norm_num
  have hsum1 := ((hgw_d (R := (3 / 2 : ℝ≥0)) (by change (3 / 2 : ℝ) * ‖w‖ < _; linarith)
    ).hasFPowerSeriesOnBall (by norm_num)).hasSum_iteratedFDeriv h1_mem
  simp only [zero_add, one_smul, smul_eq_mul] at hsum1
  exact hsum1.congr_fun fun n ↦ (hdiag_eq n w).trans rfl

private lemma contDiffOn_of_differentiableOn_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {f : E → ℂ} {n : ℕ∞ω} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ n f U :=
  (AnalyticOnNhd.contDiffOn_of_completeSpace
    fun _ hz ↦ analyticAt_of_differentiableOn_complex hU hf hz).of_le le_top

end ScalarAnalyticity

/-- A kernel `H : E → E → ℂ` on a complex normed space `E` is a **normalized sesqui-polynomial** if
`H z 0 = 1`, `H 0 ξ = 1`, `H` is Hermitian (`H ξ z = conj (H z ξ)`), and `H` admits a finite
real-weighted sesqui-holomorphic decomposition `H z ξ = ∑ β, ε β * P β z * conj (P β ξ)` with
entire components `P β : E → ℂ`. -/
def IsSesquiPolynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : E → E → ℂ) : Prop :=
  (∀ z : E, H z 0 = 1) ∧ (∀ ξ : E, H 0 ξ = 1) ∧
    (∀ z ξ : E, H ξ z = starRingEnd ℂ (H z ξ)) ∧
    ∃ (M : ℕ) (ε : Fin M → ℝ) (P : Fin M → E → ℂ),
      (∀ β, Differentiable ℂ (P β)) ∧
      ∀ z ξ : E, H z ξ = ∑ β, (ε β : ℂ) * P β z * starRingEnd ℂ (P β ξ)

section SesquiPolynomialBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Definitional unfolding of `Complex.IsSesquiPolynomial`. -/
theorem isSesquiPolynomial_def (H : E → E → ℂ) :
    IsSesquiPolynomial H = ((∀ z : E, H z 0 = 1) ∧ (∀ ξ : E, H 0 ξ = 1) ∧
      (∀ z ξ : E, H ξ z = starRingEnd ℂ (H z ξ)) ∧
      ∃ (M : ℕ) (ε : Fin M → ℝ) (P : Fin M → E → ℂ), (∀ β, Differentiable ℂ (P β)) ∧
        ∀ z ξ : E, H z ξ = ∑ β, (ε β : ℂ) * P β z * starRingEnd ℂ (P β ξ)) := by rfl

/-- Logical equivalence characterizing `Complex.IsSesquiPolynomial`. -/
@[simp, grind =]
theorem isSesquiPolynomial_iff {H : E → E → ℂ} :
    IsSesquiPolynomial H ↔ (∀ z : E, H z 0 = 1) ∧ (∀ ξ : E, H 0 ξ = 1) ∧
      (∀ z ξ : E, H ξ z = starRingEnd ℂ (H z ξ)) ∧
      ∃ (M : ℕ) (ε : Fin M → ℝ) (P : Fin M → E → ℂ), (∀ β, Differentiable ℂ (P β)) ∧
        ∀ z ξ : E, H z ξ = ∑ β, (ε β : ℂ) * P β z * starRingEnd ℂ (P β ξ) := by rfl

/-- Right normalization `H z 0 = 1` of a normalized sesqui-polynomial. -/
theorem IsSesquiPolynomial.apply_zero_right {H : E → E → ℂ} (h : IsSesquiPolynomial H) (z : E) :
    H z 0 = 1 := h.1 z

/-- Left normalization `H 0 ξ = 1` of a normalized sesqui-polynomial. -/
theorem IsSesquiPolynomial.apply_zero_left {H : E → E → ℂ} (h : IsSesquiPolynomial H) (ξ : E) :
    H 0 ξ = 1 := h.2.1 ξ

/-- Origin normalization `H 0 0 = 1` of a normalized sesqui-polynomial. -/
theorem IsSesquiPolynomial.apply_zero_zero {H : E → E → ℂ} (h : IsSesquiPolynomial H) : H 0 0 = 1 :=
  h.apply_zero_right 0

/-- Hermitian symmetry `H ξ z = conj (H z ξ)` of a normalized sesqui-polynomial. -/
theorem IsSesquiPolynomial.conj_symm {H : E → E → ℂ} (h : IsSesquiPolynomial H) (z ξ : E) :
    H ξ z = starRingEnd ℂ (H z ξ) := h.2.2.1 z ξ

/-- The diagonal values `H z z` of a normalized sesqui-polynomial have zero imaginary part. -/
theorem IsSesquiPolynomial.im_diag_eq_zero {H : E → E → ℂ} (h : IsSesquiPolynomial H) (z : E) :
    (H z z).im = 0 := by
  have hi := congrArg Complex.im (h.conj_symm z z); simp only [conj_im] at hi; linarith

/-- On the diagonal, `((H z z).re : ℂ) = H z z`. -/
theorem IsSesquiPolynomial.ofReal_re_diag {H : E → E → ℂ} (h : IsSesquiPolynomial H) (z : E) :
    ((H z z).re : ℂ) = H z z := by apply Complex.ext <;> simp [h.im_diag_eq_zero z]

/-- The real diagonal `z ↦ (H z z).re` of a normalized sesqui-polynomial is real-analytic. -/
theorem IsSesquiPolynomial.contDiff_diag {H : E → E → ℂ} (hH : IsSesquiPolynomial H) :
    ContDiff ℝ ⊤ (fun z ↦ (H z z).re) := by
  obtain ⟨M, ε, P, hP, hsum⟩ := hH.2.2.2
  rw [show (fun z ↦ (H z z).re) = Complex.reCLM ∘ fun z ↦
      ∑ β : Fin M, (ε β : ℂ) * P β z * Complex.conjCLE (P β z) by ext z; simp [hsum z z]]
  refine Complex.reCLM.contDiff.comp (ContDiff.sum fun β _ ↦ ?_)
  have hPβ : ContDiff ℝ ⊤ (P β) := (contDiffOn_univ.mp
    (contDiffOn_of_differentiableOn_complex isOpen_univ (hP β).differentiableOn)).restrict_scalars ℝ
  exact (contDiff_const.mul hPβ).mul (Complex.conjCLE.contDiff.comp hPβ)

/-- The constant kernel `(z, ξ) ↦ 1` is a normalized sesqui-polynomial. -/
theorem isSesquiPolynomial_const_one : IsSesquiPolynomial (fun _ _ : E ↦ (1 : ℂ)) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ by simp, 1, fun _ ↦ 1, fun _ _ ↦ 1,
    fun _ ↦ differentiable_const 1, fun _ _ ↦ by simp⟩

/-- Pointwise product of two normalized sesqui-polynomials on the same complex normed space. -/
theorem IsSesquiPolynomial.mul {H₁ H₂ : E → E → ℂ} (hH₁ : IsSesquiPolynomial H₁)
    (hH₂ : IsSesquiPolynomial H₂) : IsSesquiPolynomial (fun z ξ ↦ H₁ z ξ * H₂ z ξ) := by
  obtain ⟨M₁, ε₁, P₁, hP₁, hsum₁⟩ := hH₁.2.2.2; obtain ⟨M₂, ε₂, P₂, hP₂, hsum₂⟩ := hH₂.2.2.2
  let e : Fin M₁ × Fin M₂ ≃ Fin (M₁ * M₂) := finProdFinEquiv
  refine ⟨fun z ↦ by simp [hH₁.apply_zero_right, hH₂.apply_zero_right],
    fun ξ ↦ by simp [hH₁.apply_zero_left, hH₂.apply_zero_left],
    fun z ξ ↦ by dsimp only; rw [hH₁.conj_symm z ξ, hH₂.conj_symm z ξ, map_mul],
    M₁ * M₂, fun γ ↦ ε₁ (e.symm γ).1 * ε₂ (e.symm γ).2,
    fun γ z ↦ P₁ (e.symm γ).1 z * P₂ (e.symm γ).2 z, fun γ ↦ (hP₁ _).mul (hP₂ _), fun z ξ ↦ ?_⟩
  dsimp only; rw [hsum₁ z ξ, hsum₂ z ξ, ← e.sum_comp]
  simp only [Equiv.symm_apply_apply, ofReal_mul, map_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end SesquiPolynomialBasic

/-- Pullback of a normalized sesqui-polynomial along a continuous `ℂ`-linear map. -/
theorem IsSesquiPolynomial.comp_clm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {H : E₂ → E₂ → ℂ} (hH : IsSesquiPolynomial H)
    (L : E₁ →L[ℂ] E₂) : IsSesquiPolynomial (fun z ξ ↦ H (L z) (L ξ)) := by
  obtain ⟨M, ε, P, hP, hsum⟩ := hH.2.2.2
  exact ⟨fun z ↦ by simp [hH.apply_zero_right], fun ξ ↦ by simp [hH.apply_zero_left],
    fun z ξ ↦ hH.conj_symm (L z) (L ξ), M, ε, fun β z ↦ P β (L z),
    fun β ↦ (hP β).comp L.differentiable, fun z ξ ↦ hsum (L z) (L ξ)⟩

/-- On any finite-dimensional complex inner product space, `1 - ⟪ξ, z⟫_ℂ` is sesqui-polynomial. -/
theorem isSesquiPolynomial_one_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    IsSesquiPolynomial (fun z ξ : E ↦ 1 - inner ℂ ξ z) := by
  let b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E := stdOrthonormalBasis ℂ E
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp [inner_conj_symm],
    Module.finrank ℂ E + 1, Fin.cases 1 (fun _ ↦ -1),
    Fin.cases (fun _ ↦ (1 : ℂ)) (fun i z ↦ inner ℂ (b i) z),
    fun β ↦ Fin.cases (differentiable_const 1) (fun i ↦ (innerSL ℂ (b i)).differentiable) β,
    fun z ξ ↦ ?_⟩; dsimp only; rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, ofReal_one, one_mul, map_one, mul_one, Fin.cases_succ, ofReal_neg,
    neg_mul, Finset.sum_neg_distrib, inner_conj_symm]
  rw [sub_eq_add_neg, ← b.sum_inner_mul_inner ξ z]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Classical Type $\mathrm{I}_{2,2}$ Bergman denominator `1 - ⟪W, Z⟫_ℂ + det Z * conj (det W)`. -/
theorem isSesquiPolynomial_det_one_sub_matrixTwo :
    IsSesquiPolynomial (fun Z W : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦
      1 - inner ℂ W Z + (Z (0, 0) * Z (1, 1) - Z (0, 1) * Z (1, 0)) *
        star (W (0, 0) * W (1, 1) - W (0, 1) * W (1, 0))) := by
  let pr (p : Fin 2 × Fin 2) : EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj p
  let det₂ : EuclideanSpace ℂ (Fin 2 × Fin 2) → ℂ := fun Z ↦
    pr (0, 0) Z * pr (1, 1) Z - pr (0, 1) Z * pr (1, 0) Z
  have hdet : Differentiable ℂ det₂ := ((pr (0, 0)).differentiable.mul
    (pr (1, 1)).differentiable).sub ((pr (0, 1)).differentiable.mul (pr (1, 0)).differentiable)
  let ε : Fin 6 → ℝ := ![1, -1, -1, -1, -1, 1]
  let P : Fin 6 → EuclideanSpace ℂ (Fin 2 × Fin 2) → ℂ :=
    ![fun _ ↦ 1, pr (0, 0), pr (0, 1), pr (1, 0), pr (1, 1), det₂]
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp only [map_add, map_sub, map_mul, map_one, inner_conj_symm, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; ring, 6, ε, P,
    fun β ↦ by fin_cases β; exacts [differentiable_const 1, (pr (0, 0)).differentiable,
      (pr (0, 1)).differentiable, (pr (1, 0)).differentiable, (pr (1, 1)).differentiable, hdet],
    fun Z W ↦ ?_⟩
  dsimp only; simp_rw [Fin.sum_univ_six, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [ε, P, det₂, pr, EuclideanSpace.coe_proj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, Complex.star_def, ofReal_one, ofReal_neg, map_one,
    map_sub, map_mul]; ring

/-- Every nontrivial complex normed space admits a nonconstant normalized sesqui-polynomial. -/
theorem exists_isSesquiPolynomial_witness (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] : ∃ H : E → E → ℂ, IsSesquiPolynomial H ∧ ∃ z : E, H z z ≠ 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, -, hℓv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
  refine ⟨fun z ξ ↦ 1 + ℓ z * starRingEnd ℂ (ℓ ξ),
    ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp [mul_comm], 2, ![1, 1], ![fun _ ↦ 1, ℓ],
      fun β ↦ by fin_cases β; exacts [differentiable_const 1, ℓ.differentiable],
      fun _ _ ↦ by dsimp only; rw [Fin.sum_univ_two]; simp⟩, v, fun h ↦ ?_⟩
  have hre := congrArg Complex.re h; dsimp only at hre; rw [hℓv] at hre
  simp only [add_re, one_re, mul_re, conj_re, conj_im, RCLike.ofReal_eq_complex_ofReal,
    ofReal_re, ofReal_im] at hre; nlinarith [norm_pos_iff.mpr hv]

/-- Every nontrivial complex normed space admits a normalized non-sesqui-polynomial kernel. -/
theorem exists_not_isSesquiPolynomial_witness (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] : ∃ H : E → E → ℂ, H 0 0 = 1 ∧ ¬IsSesquiPolynomial H := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, -, hℓv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
  refine ⟨fun z _ ↦ 1 + ℓ z, by simp, fun hH ↦ ?_⟩
  have hre := congrArg Complex.re (hH.apply_zero_right v); rw [hℓv] at hre
  simp only [add_re, one_re, RCLike.ofReal_eq_complex_ofReal, ofReal_re] at hre
  linarith [norm_pos_iff.mpr hv]

section PotentialAndBivariateIdentity

private lemma contDiffAt_sum_mul_neg_log {E ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {E' : ι → Type*} [∀ j, NormedAddCommGroup (E' j)]
    [∀ j, NormedSpace ℂ (E' j)] {H : ∀ j, E' j → E' j → ℂ} (hH : ∀ j, IsSesquiPolynomial (H j))
    {U : Set E} (hU : IsOpen U) {G : ∀ j, E → E' j} (hG : ∀ j, DifferentiableOn ℂ (G j) U)
    (hpos : ∀ j, ∀ z ∈ U, 0 < (H j (G j z) (G j z)).re) (μ : ι → ℝ) {z : E} (hz : z ∈ U) :
    ContDiffAt ℝ 2 (fun w ↦ ∑ j, μ j * (-Real.log (H j (G j w) (G j w)).re)) z := by
  refine ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul ?_
  obtain ⟨M, ε, P, hP, hsum⟩ := (hH j).2.2.2
  have hcd : ContDiffOn ℝ ⊤ (fun w ↦ (H j (G j w) (G j w)).re) U := by
    rw [show (fun w ↦ (H j (G j w) (G j w)).re) = Complex.reCLM ∘ fun w ↦
      ∑ β : Fin M, (ε β : ℂ) * P β (G j w) * Complex.conjCLE (P β (G j w)) by
        ext w; simp [hsum (G j w) (G j w)]]
    refine Complex.reCLM.contDiff.comp_contDiffOn (ContDiffOn.sum fun β _ ↦ ?_)
    have hPG : ContDiffOn ℝ ⊤ (fun w ↦ P β (G j w)) U := (contDiffOn_of_differentiableOn_complex hU
      ((hP β).comp_differentiableOn (hG j))).restrict_scalars ℝ
    exact (contDiffOn_const.mul hPG).mul (Complex.conjCLE.contDiff.comp_contDiffOn hPG)
  exact (((hcd.contDiffAt (hU.mem_nhds hz)).log (hpos j z hz).ne').neg).of_le le_top

private lemma IsSesquiPolynomial.analyticOnNhd_bivariate_disk {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {H : E' → E' → ℂ} (hH : IsSesquiPolynomial H)
    {R : ℝ} {g : ℂ → E'} (hg : DifferentiableOn ℂ g (ball 0 R)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ H (g p.1) (g (starRingEnd ℂ p.2))) (ball 0 R ×ˢ ball 0 R) := by
  obtain ⟨M, ε, P, hP, hsum⟩ := hH.2.2.2
  have hq (β : Fin M) := ((hP β).comp_differentiableOn hg).analyticOnNhd isOpen_ball; intro p hp
  rw [show (fun q : ℂ × ℂ ↦ H (g q.1) (g (starRingEnd ℂ q.2))) = fun q ↦
      ∑ β : Fin M, (ε β : ℂ) * P β (g q.1) * starRingEnd ℂ (P β (g (starRingEnd ℂ q.2))) from
    funext fun q ↦ hsum (g q.1) (g (starRingEnd ℂ q.2))]
  refine Finset.analyticAt_fun_sum Finset.univ fun β _ ↦ ?_
  have hp2 : starRingEnd ℂ p.2 ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball_zero_iff, norm_conj] using mem_ball_zero_iff.mp hp.2
  exact (analyticAt_const.mul ((hq β p.1 hp.1).comp analyticAt_fst)).mul
    ((TauCeti.analyticAt_conj_conj_iff.mpr (hq β _ hp2)).comp analyticAt_snd)

private lemma eqOn_zero_ball_of_real_zero {f : ℂ → ℂ} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hreal : ∀ t : ℝ, |t| < δ → f (t : ℂ) = 0) :
    EqOn f 0 (ball 0 R) := by
  refine hf.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 R).isPreconnected
    (mem_ball_self hR) (Filter.frequently_iff.mpr fun {V} hV ↦ ?_)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let t : ℝ := min (δ / 2) (ε / 2); have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hε)
  refine ⟨(t : ℂ), hsub ⟨?_, by simp [ht_pos.ne']⟩,
    hreal t (by rw [abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  exact (min_le_right _ _).trans_lt (half_lt_self hε)

private lemma eqOn_zero_prod_ball_of_diag_conj {K : ℂ × ℂ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hK : AnalyticOnNhd ℂ K (ball 0 r₀ ×ˢ ball 0 r₀))
    (hdiag : ∀ ζ ∈ ball (0 : ℂ) r₀, K (ζ, starRingEnd ℂ ζ) = 0) :
    ∀ ζ ∈ ball (0 : ℂ) (r₀ / 3), ∀ η ∈ ball (0 : ℂ) (r₀ / 3), K (ζ, η) = 0 := by
  let r : ℝ := r₀ / 3; have hr : 0 < r := div_pos hr₀ (by norm_num)
  have h2r : 0 < 2 * r := mul_pos two_pos hr
  have hmem_pair {a b : ℂ} (hab : ‖a‖ + ‖b‖ < r₀) :
      (a + I * b, a - I * b) ∈ ball (0 : ℂ) r₀ ×ˢ ball (0 : ℂ) r₀ :=
    ⟨mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by simpa using hab)),
      mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (by simpa using hab))⟩
  have hstep1 (u : ℝ) (hu : |u| < r) :
      EqOn (fun w : ℂ ↦ K ((u : ℂ) + I * w, (u : ℂ) - I * w)) 0 (ball 0 (2 * r)) := by
    have hmem {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 * r)) := hmem_pair (a := (u : ℂ)) (b := w) <| by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hwn := mem_ball_zero_iff.mp hw; dsimp only [r] at hu hwn; linarith
    refine eqOn_zero_ball_of_real_zero h2r h2r (DifferentiableOn.analyticOnNhd
      (fun w hw ↦ ((hK _ (hmem hw)).differentiableAt.comp w (by fun_prop)).differentiableWithinAt)
      isOpen_ball) fun t ht ↦ ?_
    have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) (2 * r) := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (show starRingEnd ℂ ((u : ℂ) + I * (t : ℂ)) = (u : ℂ) - I * (t : ℂ) by
      simp [sub_eq_add_neg]) ▸ hdiag _ (hmem ht_mem).1
  have hstep2 (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :
      EqOn (fun z : ℂ ↦ K (z + I * w, z - I * w)) 0 (ball 0 (2 * r)) := by
    have hmem {z : ℂ} (hz : z ∈ ball (0 : ℂ) (2 * r)) := hmem_pair (a := z) (b := w) <| by
      have hzn := mem_ball_zero_iff.mp hz; have hwn := mem_ball_zero_iff.mp hw
      dsimp only [r] at hzn hwn; linarith
    exact eqOn_zero_ball_of_real_zero h2r hr (DifferentiableOn.analyticOnNhd
      (fun z hz ↦ ((hK _ (hmem hz)).differentiableAt.comp z (by fun_prop)).differentiableWithinAt)
      isOpen_ball) fun t ht ↦ hstep1 t ht (ball_subset_ball (by linarith : r ≤ 2 * r) hw)
  intro ζ hζ η hη; let z : ℂ := (ζ + η) / 2; let w : ℂ := -I * (ζ - η) / 2
  have hζn : ‖ζ‖ < r := mem_ball_zero_iff.mp hζ; have hηn : ‖η‖ < r := mem_ball_zero_iff.mp hη
  have hz_mem : z ∈ ball (0 : ℂ) (2 * r) := mem_ball_zero_iff.mpr <| by
    rw [norm_div, Complex.norm_ofNat]; linarith [norm_add_le ζ η]
  have hw_mem : w ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr <| by
    rw [norm_div, norm_mul, norm_neg, norm_I, one_mul, norm_ofNat]; linarith [norm_sub_le ζ η]
  have hIw : I * w = (ζ - η) / 2 := by
    dsimp only [w]; rw [show I * (-I * (ζ - η) / 2) = -(I * I) * (ζ - η) / 2 by ring, I_mul_I]; ring
  rw [← show z + I * w = ζ by rw [hIw]; dsimp only [z]; ring,
    ← show z - I * w = η by rw [hIw]; dsimp only [z]; ring]; exact hstep2 w hw_mem hz_mem

private lemma exists_analyticOnNhd_zero_re_eq_of_leviForm_eq_zero {R : ℝ} (hR : 0 < R)
    {ψ : ℂ → ℝ} (hψ0 : ψ 0 = 0) (hψ_cd : ∀ ζ ∈ ball (0 : ℂ) R, ContDiffAt ℝ 2 ψ ζ)
    (hlevi0 : ∀ ζ ∈ ball (0 : ℂ) R, TauCeti.leviForm ψ ζ = 0) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 R) ∧ F 0 = 0 ∧ ∀ w ∈ ball 0 R, (F w).re = ψ w := by
  have hψ_harm : InnerProductSpace.HarmonicOnNhd ψ (ball 0 R) := fun ζ hζ ↦ by
    refine ⟨hψ_cd ζ hζ, ?_⟩; filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
    have hre0 : (TauCeti.leviForm ψ w 1 1).re = 0 := by rw [hlevi0 w hw]; simp
    rw [TauCeti.re_leviForm_apply, smul_eq_mul, mul_one] at hre0
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, Pi.zero_apply]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  obtain ⟨F₀, hF₀_ana, hF₀_re⟩ := hψ_harm.exists_analyticOnNhd_ball_re_eq
  refine ⟨fun w ↦ F₀ w - I * ((F₀ 0).im : ℂ), hF₀_ana.sub analyticOnNhd_const, ?_,
    fun w hw ↦ by simp [hF₀_re hw]⟩
  have h0re : (F₀ 0).re = 0 := (hF₀_re (mem_ball_self hR)).trans hψ0
  apply Complex.ext <;> simp [h0re]

private lemma leviForm_disk_family_eq_and_bivariate {R : ℝ} (hR : 0 < R) {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {E₁ : ι₁ → Type*} [∀ j, NormedAddCommGroup (E₁ j)]
    [∀ j, NormedSpace ℂ (E₁ j)] {E₂ : ι₂ → Type*} [∀ l, NormedAddCommGroup (E₂ l)]
    [∀ l, NormedSpace ℂ (E₂ l)] {H₁ : ∀ j, E₁ j → E₁ j → ℂ} (hH₁ : ∀ j, IsSesquiPolynomial (H₁ j))
    {H₂ : ∀ l, E₂ l → E₂ l → ℂ} (hH₂ : ∀ l, IsSesquiPolynomial (H₂ l))
    {g₁ : ∀ j, ℂ → E₁ j} (hg₁ : ∀ j, DifferentiableOn ℂ (g₁ j) (ball 0 R)) (hg₁0 : ∀ j, g₁ j 0 = 0)
    {g₂ : ∀ l, ℂ → E₂ l} (hg₂ : ∀ l, DifferentiableOn ℂ (g₂ l) (ball 0 R)) (hg₂0 : ∀ l, g₂ l 0 = 0)
    (hpos₁ : ∀ j, ∀ ζ ∈ ball (0 : ℂ) R, 0 < (H₁ j (g₁ j ζ) (g₁ j ζ)).re)
    (hpos₂ : ∀ l, ∀ ζ ∈ ball (0 : ℂ) R, 0 < (H₂ l (g₂ l ζ) (g₂ l ζ)).re) (μ₁ : ι₁ → ℝ) (μ₂ : ι₂ → ℝ)
    (hlevi : ∀ ζ ∈ ball (0 : ℂ) R,
      TauCeti.leviForm (fun w ↦ ∑ l, μ₂ l * (-Real.log (H₂ l (g₂ l w) (g₂ l w)).re)) ζ =
        TauCeti.leviForm (fun w ↦ ∑ j, μ₁ j * (-Real.log (H₁ j (g₁ j w) (g₁ j w)).re)) ζ) :
    (∀ ζ ∈ ball (0 : ℂ) R, ∑ l, μ₂ l * (-Real.log (H₂ l (g₂ l ζ) (g₂ l ζ)).re) =
      ∑ j, μ₁ j * (-Real.log (H₁ j (g₁ j ζ) (g₁ j ζ)).re)) ∧
    ∃ r > 0, ∀ ζ ∈ ball (0 : ℂ) r, ∀ η ∈ ball (0 : ℂ) r,
      (∀ j, H₁ j (g₁ j ζ) (g₁ j (starRingEnd ℂ η)) ∈ slitPlane) ∧
      (∀ l, H₂ l (g₂ l ζ) (g₂ l (starRingEnd ℂ η)) ∈ slitPlane) ∧
      ∑ l, (μ₂ l : ℂ) * (-Complex.log (H₂ l (g₂ l ζ) (g₂ l (starRingEnd ℂ η)))) =
        ∑ j, (μ₁ j : ℂ) * (-Complex.log (H₁ j (g₁ j ζ) (g₁ j (starRingEnd ℂ η)))) := by
  let φ₁ : ℂ → ℝ := fun w ↦ ∑ j, μ₁ j * (-Real.log (H₁ j (g₁ j w) (g₁ j w)).re)
  let φ₂ : ℂ → ℝ := fun w ↦ ∑ l, μ₂ l * (-Real.log (H₂ l (g₂ l w) (g₂ l w)).re)
  let ψ : ℂ → ℝ := fun w ↦ φ₂ w - φ₁ w
  have hφ₁ {ζ : ℂ} (h : ζ ∈ ball 0 R) := contDiffAt_sum_mul_neg_log hH₁ isOpen_ball hg₁ hpos₁ μ₁ h
  have hφ₂ {ζ : ℂ} (h : ζ ∈ ball 0 R) := contDiffAt_sum_mul_neg_log hH₂ isOpen_ball hg₂ hpos₂ μ₂ h
  have hψ0 : ψ 0 = 0 := by
    simp [ψ, φ₁, φ₂, hg₁0, hg₂0, fun j ↦ (hH₁ j).apply_zero_zero, fun l ↦ (hH₂ l).apply_zero_zero]
  obtain ⟨F, hF_ana, hF0, hF_re⟩ := exists_analyticOnNhd_zero_re_eq_of_leviForm_eq_zero hR hψ0
    (fun _ hζ ↦ (hφ₂ hζ).sub (hφ₁ hζ)) fun w hw ↦ by
      have hadd := TauCeti.leviForm_add ((hφ₂ hw).sub (hφ₁ hw)) (hφ₁ hw)
      rw [show ψ + φ₁ = φ₂ from funext fun x ↦ sub_add_cancel (φ₂ x) (φ₁ x), hlevi w hw] at hadd
      exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
  have hA₁_ana (j : ι₁) := (hH₁ j).analyticOnNhd_bivariate_disk (hg₁ j)
  have hA₂_ana (l : ι₂) := (hH₂ l).analyticOnNhd_bivariate_disk (hg₂ l)
  have h0b : ((0 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R :=
    ⟨mem_ball_self hR, mem_ball_self hR⟩
  have hslit_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      (∀ j, H₁ j (g₁ j p.1) (g₁ j (starRingEnd ℂ p.2)) ∈ slitPlane) ∧
      (∀ l, H₂ l (g₂ l p.1) (g₂ l (starRingEnd ℂ p.2)) ∈ slitPlane) :=
    (Filter.eventually_all.mpr fun j ↦ (hA₁_ana j _ h0b).continuousAt.eventually
      (isOpen_slitPlane.mem_nhds
        (by simp [hg₁0 j, (hH₁ j).apply_zero_zero, one_mem_slitPlane]))).and
    (Filter.eventually_all.mpr fun l ↦ (hA₂_ana l _ h0b).continuousAt.eventually
      (isOpen_slitPlane.mem_nhds (by simp [hg₂0 l, (hH₂ l).apply_zero_zero, one_mem_slitPlane])))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hslit_ev
  let r₀ : ℝ := min r₁ R; have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hR
  have hr₀_le_R : r₀ ≤ R := min_le_right r₁ R
  have hr₀_slit {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) r₀ ×ˢ ball (0 : ℂ) r₀) := hr₁_sub p <| by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left r₁ R) hp.1, ball_subset_ball (min_le_left r₁ R) hp.2⟩
  let L : ℂ × ℂ → ℂ := fun p ↦
    (∑ l, (μ₂ l : ℂ) * (-Complex.log (H₂ l (g₂ l p.1) (g₂ l (starRingEnd ℂ p.2))))) -
      ∑ j, (μ₁ j : ℂ) * (-Complex.log (H₁ j (g₁ j p.1) (g₁ j (starRingEnd ℂ p.2))))
  have hpr_sub : ball (0 : ℂ) r₀ ×ˢ ball (0 : ℂ) r₀ ⊆ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R :=
    prod_mono (ball_subset_ball hr₀_le_R) (ball_subset_ball hr₀_le_R)
  have hL_ana : AnalyticOnNhd ℂ L (ball 0 r₀ ×ˢ ball 0 r₀) := fun p hp ↦
    (Finset.analyticAt_fun_sum Finset.univ fun l _ ↦
      analyticAt_const.mul (((hA₂_ana l p (hpr_sub hp)).clog ((hr₀_slit hp).2 l)).neg)).sub
    (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
      analyticAt_const.mul (((hA₁_ana j p (hpr_sub hp)).clog ((hr₀_slit hp).1 j)).neg))
  have hL_zero_right {ζ : ℂ} : L (ζ, 0) = 0 := by
    simp [L, hg₁0, hg₂0, fun j ↦ (hH₁ j).apply_zero_right (g₁ j ζ),
      fun l ↦ (hH₂ l).apply_zero_right (g₂ l ζ)]
  have hL_diag {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r₀) : L (ζ, starRingEnd ℂ ζ) = (ψ ζ : ℂ) := by
    have hζR : ζ ∈ ball (0 : ℂ) R := ball_subset_ball hr₀_le_R hζ
    dsimp only [L, ψ, φ₁, φ₂]; rw [RingHomCompTriple.comp_apply, RingHom.id_apply]; push_cast
    exact congrArg₂ _ (Finset.sum_congr rfl fun l _ ↦ by
        rw [← (hH₂ l).ofReal_re_diag (g₂ l ζ), ← Complex.ofReal_log (hpos₂ l ζ hζR).le, ofReal_re])
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [← (hH₁ j).ofReal_re_diag (g₁ j ζ), ← Complex.ofReal_log (hpos₁ j ζ hζR).le, ofReal_re])
  let K : ℂ × ℂ → ℂ := fun p ↦ L p - (F p.1 + starRingEnd ℂ (F (starRingEnd ℂ p.2))) / 2
  have hK_ana : AnalyticOnNhd ℂ K (ball 0 r₀ ×ˢ ball 0 r₀) := fun p hp ↦ by
    have hp2R : starRingEnd ℂ p.2 ∈ ball (0 : ℂ) R := by
      simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp (ball_subset_ball hr₀_le_R hp.2)
    exact (hL_ana p hp).sub ((((hF_ana p.1 (ball_subset_ball hr₀_le_R hp.1)).comp
      analyticAt_fst).add ((TauCeti.analyticAt_conj_conj_iff.mpr (hF_ana _ hp2R)).comp
        analyticAt_snd)).mul (analyticAt_const (v := (2 : ℂ)⁻¹)))
  have hK_zero := eqOn_zero_prod_ball_of_diag_conj hr₀_pos hK_ana fun ζ hζ ↦ by
    dsimp only [K]; rw [hL_diag hζ, RingHomCompTriple.comp_apply, RingHom.id_apply, add_conj,
      ← hF_re ζ (ball_subset_ball hr₀_le_R hζ)]; push_cast; ring
  have hr3_pos : 0 < r₀ / 3 := by positivity
  have hF_eq_zero : EqOn F 0 (ball 0 R) := hF_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball 0 R).isPreconnected (mem_ball_self hR) <| by
      filter_upwards [ball_mem_nhds (0 : ℂ) hr3_pos] with ζ hζ
      have hk0 := hK_zero ζ hζ 0 (mem_ball_self hr3_pos); dsimp only [K, Pi.zero_apply] at hk0 ⊢
      rw [hL_zero_right, map_zero, hF0, map_zero, add_zero, zero_sub, neg_eq_zero,
        div_eq_zero_iff] at hk0; exact hk0.resolve_right two_ne_zero
  refine ⟨fun ζ hζ ↦ ?_, r₀ / 3, hr3_pos, fun ζ hζ η hη ↦ ?_⟩
  · have hψζ : ψ ζ = 0 := by rw [← hF_re ζ hζ, hF_eq_zero hζ, Pi.zero_apply, zero_re]
    exact sub_eq_zero.mp hψζ
  have hsub3 := ball_subset_ball (x := (0 : ℂ)) (div_le_self hr₀_pos.le (by norm_num : (1 : ℝ) ≤ 3))
  have hsl := hr₀_slit (p := (ζ, η)) ⟨hsub3 hζ, hsub3 hη⟩; have hk := hK_zero ζ hζ η hη
  refine ⟨hsl.1, hsl.2, sub_eq_zero.mp ?_⟩
  have hζ0 : F ζ = 0 := hF_eq_zero (ball_subset_ball hr₀_le_R (hsub3 hζ))
  have hη0 : F (starRingEnd ℂ η) = 0 := hF_eq_zero <| by
    simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp (ball_subset_ball hr₀_le_R (hsub3 hη))
  dsimp only [K] at hk; rwa [hζ0, hη0, map_zero, add_zero, zero_div, sub_zero] at hk

/-- **Global Potential and Real-Power Product Identity on Open Balanced Domains.**
On an open balanced set `U ⊆ E`, equality of the Levi forms of two real-weighted sums of negative
logarithms of positive normalized sesqui-polynomial pullbacks (`0 ↦ 0`) forces global equality of
both the potentials and the corresponding real-power products on `U`. -/
theorem eq_and_prod_rpow_eq_of_leviForm_sum_neg_log_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hU_open : IsOpen U)
    (hU_bal : ∀ z ∈ U, ∀ c : ℂ, ‖c‖ ≤ 1 → c • z ∈ U) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {E₁ : ι₁ → Type*} [∀ j, NormedAddCommGroup (E₁ j)] [∀ j, NormedSpace ℂ (E₁ j)]
    {E₂ : ι₂ → Type*} [∀ l, NormedAddCommGroup (E₂ l)] [∀ l, NormedSpace ℂ (E₂ l)]
    {H₁ : ∀ j, E₁ j → E₁ j → ℂ} (hH₁ : ∀ j, IsSesquiPolynomial (H₁ j))
    {H₂ : ∀ l, E₂ l → E₂ l → ℂ} (hH₂ : ∀ l, IsSesquiPolynomial (H₂ l))
    {G₁ : ∀ j, E → E₁ j} (hG₁ : ∀ j, DifferentiableOn ℂ (G₁ j) U) (hG₁0 : ∀ j, G₁ j 0 = 0)
    {G₂ : ∀ l, E → E₂ l} (hG₂ : ∀ l, DifferentiableOn ℂ (G₂ l) U) (hG₂0 : ∀ l, G₂ l 0 = 0)
    (hpos₁ : ∀ j, ∀ z ∈ U, 0 < (H₁ j (G₁ j z) (G₁ j z)).re)
    (hpos₂ : ∀ l, ∀ z ∈ U, 0 < (H₂ l (G₂ l z) (G₂ l z)).re) (μ₁ : ι₁ → ℝ) (μ₂ : ι₂ → ℝ)
    (hlevi : ∀ z ∈ U,
      TauCeti.leviForm (fun w ↦ ∑ l, μ₂ l * (-Real.log (H₂ l (G₂ l w) (G₂ l w)).re)) z =
        TauCeti.leviForm (fun w ↦ ∑ j, μ₁ j * (-Real.log (H₁ j (G₁ j w) (G₁ j w)).re)) z) :
    (∀ z ∈ U, ∑ l, μ₂ l * (-Real.log (H₂ l (G₂ l z) (G₂ l z)).re) =
      ∑ j, μ₁ j * (-Real.log (H₁ j (G₁ j z) (G₁ j z)).re)) ∧
    (∀ z ∈ U, ∏ l, ((H₂ l (G₂ l z) (G₂ l z)).re) ^ (μ₂ l) =
      ∏ j, ((H₁ j (G₁ j z) (G₁ j z)).re) ^ (μ₁ j)) := by
  let Φ₁ : E → ℝ := fun w ↦ ∑ j, μ₁ j * (-Real.log (H₁ j (G₁ j w) (G₁ j w)).re)
  let Φ₂ : E → ℝ := fun w ↦ ∑ l, μ₂ l * (-Real.log (H₂ l (G₂ l w) (G₂ l w)).re)
  have hΦ_eq (z₀ : E) (hz₀ : z₀ ∈ U) : Φ₂ z₀ = Φ₁ z₀ := by
    obtain ⟨ε, hε_pos, hthick⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
      (hU_open.preimage (continuous_id.smul continuous_const))
      fun ζ hζ ↦ hU_bal z₀ hz₀ ζ (mem_closedBall_zero_iff.mp hζ)
    let R : ℝ := 1 + ε; have hR_gt : 1 < R := by dsimp only [R]; linarith
    have hR_pos : 0 < R := zero_lt_one.trans hR_gt
    have hball_Vz : ball (0 : ℂ) R ⊆ {ζ | ζ • z₀ ∈ U} :=
      fun ζ hζ ↦ hthick <| mem_thickening_iff.mpr <| by
        by_cases hle : ‖ζ‖ ≤ 1
        · exact ⟨ζ, mem_closedBall_zero_iff.mpr hle, by simpa using hε_pos⟩
        · push Not at hle; have hpos : 0 < ‖ζ‖ := zero_lt_one.trans hle
          refine ⟨(‖ζ‖ : ℂ)⁻¹ * ζ, ?_, ?_⟩
          · rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
          · have hsub : ζ - (‖ζ‖ : ℂ)⁻¹ * ζ = ((1 - ‖ζ‖⁻¹ : ℝ) : ℂ) * ζ := by push_cast; ring
            have h1 : 0 ≤ 1 - ‖ζ‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hle.le)
            have hlt : ‖ζ‖ < 1 + ε := mem_ball_zero_iff.mp hζ
            rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, sub_mul,
              one_mul, inv_mul_cancel₀ hpos.ne']; linarith
    let sm : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight z₀
    have hg₁ (j : ι₁) : DifferentiableOn ℂ (fun ζ : ℂ ↦ G₁ j (ζ • z₀)) (ball 0 R) :=
      (hG₁ j).comp sm.differentiableOn fun _ hζ ↦ hball_Vz hζ
    have hg₂ (l : ι₂) : DifferentiableOn ℂ (fun ζ : ℂ ↦ G₂ l (ζ • z₀)) (ball 0 R) :=
      (hG₂ l).comp sm.differentiableOn fun _ hζ ↦ hball_Vz hζ
    have hlevi_disk (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) R) :
        TauCeti.leviForm (Φ₂ ∘ sm) ζ = TauCeti.leviForm (Φ₁ ∘ sm) ζ := by
      have hz : sm ζ ∈ U := hball_Vz hζ; refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
      rw [TauCeti.leviForm_comp_apply (contDiffAt_sum_mul_neg_log hH₂ hU_open hG₂ hpos₂ μ₂ hz)
          (sm.contDiff.contDiffAt.of_le le_top),
        TauCeti.leviForm_comp_apply (contDiffAt_sum_mul_neg_log hH₁ hU_open hG₁ hpos₁ μ₁ hz)
          (sm.contDiff.contDiffAt.of_le le_top), hlevi (sm ζ) hz]
    have hdisk := (leviForm_disk_family_eq_and_bivariate hR_pos hH₁ hH₂ hg₁
      (fun j ↦ by simp [hG₁0 j]) hg₂ (fun l ↦ by simp [hG₂0 l])
      (fun j ζ hζ ↦ hpos₁ j (ζ • z₀) (hball_Vz hζ))
      (fun l ζ hζ ↦ hpos₂ l (ζ • z₀) (hball_Vz hζ)) μ₁ μ₂
      fun ζ hζ ↦ by simpa only [Function.comp_def, sm, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply] using hlevi_disk ζ hζ).1
    simpa only [one_smul] using hdisk 1 (by rwa [mem_ball_zero_iff, norm_one])
  refine ⟨hΦ_eq, fun z hz ↦ ?_⟩
  have hneg := congrArg Neg.neg (hΦ_eq z hz); dsimp only [Φ₁, Φ₂] at hneg
  simp only [← Finset.sum_neg_distrib, mul_neg, neg_neg] at hneg
  have hexp := congrArg Real.exp hneg; rw [Real.exp_sum, Real.exp_sum] at hexp
  exact (Finset.prod_congr rfl fun l _ ↦ by
      rw [Real.rpow_def_of_pos (hpos₂ l z hz), mul_comm]).trans
    (hexp.trans (Finset.prod_congr rfl fun j _ ↦ by
      rw [Real.rpow_def_of_pos (hpos₁ j z hz), mul_comm]))

/-- **Unit-Disk Diagonal and Local Bivariate Holomorphic Power Identity.**
If `g : ℂ → E'` is holomorphic on `ball 0 1` (`g 0 = 0`) and `-Real.log (H (g w) (g w)).re` has
Levi form `α` times that of `-Real.log (1 - ‖w‖ ^ 2)` on `ball 0 1`, then `(H (g ζ) (g ζ)).re =
(1 - ‖ζ‖ ^ 2) ^ α` on `ball 0 1` and `H (g ζ) (g (conj η)) = exp (α * log (1 - ζ * η))` locally. -/
theorem sesquiPolynomial_disk_re_and_bivariate_eq_of_leviForm_eq
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {H : E' → E' → ℂ}
    (hH : IsSesquiPolynomial H) {g : ℂ → E'} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hpos : ∀ ζ ∈ ball (0 : ℂ) 1, 0 < (H (g ζ) (g ζ)).re) (α : ℝ)
    (hlevi : ∀ ζ ∈ ball (0 : ℂ) 1, TauCeti.leviForm (fun w ↦ -Real.log (H (g w) (g w)).re) ζ =
      α • TauCeti.leviForm (fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2)) ζ) :
    (∀ ζ ∈ ball (0 : ℂ) 1, (H (g ζ) (g ζ)).re = (1 - ‖ζ‖ ^ 2) ^ α) ∧
    (∃ r > 0, ∀ ζ ∈ ball (0 : ℂ) r, ∀ η ∈ ball (0 : ℂ) r,
      H (g ζ) (g (starRingEnd ℂ η)) = Complex.exp ((α : ℂ) * Complex.log (1 - ζ * η))) := by
  let H₀ : ℂ → ℂ → ℂ := fun z ξ ↦ 1 - inner ℂ ξ z
  have hH₀ : IsSesquiPolynomial H₀ := isSesquiPolynomial_one_sub_inner
  have hH₀_diag (w : ℂ) : (H₀ w w).re = 1 - ‖w‖ ^ 2 := by
    simp [H₀, RCLike.inner_apply, mul_conj, normSq_eq_norm_sq, -ofReal_pow]
  have hpos₀ (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : 0 < (H₀ ζ ζ).re := by
    rw [hH₀_diag]; have hlt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ; nlinarith [norm_nonneg ζ]
  have hlevi_fam (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
      TauCeti.leviForm (fun w ↦ ∑ _ : Unit, (1 : ℝ) * (-Real.log (H (g w) (g w)).re)) ζ =
        TauCeti.leviForm (fun w ↦ ∑ _ : Unit, α * (-Real.log (H₀ w w).re)) ζ := by
    rw [show (fun w ↦ ∑ _ : Unit, (1 : ℝ) * (-Real.log (H (g w) (g w)).re)) =
          fun w ↦ -Real.log (H (g w) (g w)).re from funext fun _ ↦ by simp,
      show (fun w ↦ ∑ _ : Unit, α * (-Real.log (H₀ w w).re)) =
          α • fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2) from funext fun _ ↦ by simp [hH₀_diag],
      TauCeti.leviForm_smul, hlevi ζ hζ]
    exact LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by simp [Complex.real_smul]
  obtain ⟨hdisk, r, hr, hbiv⟩ := leviForm_disk_family_eq_and_bivariate zero_lt_one (ι₁ := Unit)
    (ι₂ := Unit) (E₁ := fun _ ↦ ℂ) (E₂ := fun _ ↦ E') (H₁ := fun _ ↦ H₀) (fun _ ↦ hH₀)
    (H₂ := fun _ ↦ H) (fun _ ↦ hH) (g₁ := fun _ ↦ id) (fun _ ↦ differentiableOn_id) (fun _ ↦ rfl)
    (g₂ := fun _ ↦ g) (fun _ ↦ hg) (fun _ ↦ hg0) (fun _ ↦ hpos₀) (fun _ ↦ hpos) (fun _ ↦ α)
    (fun _ ↦ 1) hlevi_fam
  refine ⟨fun ζ hζ ↦ ?_, r, hr, fun ζ hζ η hη ↦ ?_⟩
  · have h1 := hdisk ζ hζ; simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, id_eq,
      hH₀_diag, mul_neg, neg_inj] at h1
    have hexp := congrArg Real.exp h1; rwa [Real.exp_log (hpos ζ hζ), mul_comm,
      ← Real.rpow_def_of_pos (by rw [← hH₀_diag]; exact hpos₀ ζ hζ)] at hexp
  · obtain ⟨_, hsl₂, hlog_eq⟩ := hbiv ζ hζ η hη
    simp only [Finset.univ_unique, Finset.sum_singleton, ofReal_one, one_mul, id_eq, mul_neg,
      neg_inj, H₀, RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply] at hlog_eq
    have hexp := congrArg exp hlog_eq; rwa [exp_log (slitPlane_ne_zero (hsl₂ ()))] at hexp

end PotentialAndBivariateIdentity

section ChanMokIntegrality

private lemma iteratedDeriv_conj_comp_conj_zero :
    ∀ (n : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      iteratedDeriv n (fun η ↦ starRingEnd ℂ (f (starRingEnd ℂ η))) 0 =
        starRingEnd ℂ (iteratedDeriv n f 0)
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    have hev : deriv (fun η ↦ starRingEnd ℂ (f (starRingEnd ℂ η))) =ᶠ[𝓝 (0 : ℂ)]
        fun η ↦ starRingEnd ℂ (deriv f (starRingEnd ℂ η)) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with η hη
      have hηc : starRingEnd ℂ η ∈ ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hη
      simpa only [Function.comp_def, RingHomCompTriple.comp_apply, RingHom.id_apply] using
        (hf.differentiableAt (isOpen_ball.mem_nhds hηc)).hasDerivAt.conj_conj.deriv
    rw [iteratedDeriv_succ', EventuallyEq.iteratedDeriv_eq n hev,
      iteratedDeriv_conj_comp_conj_zero n (hf.deriv isOpen_ball), ← iteratedDeriv_succ']

private lemma iteratedDeriv_exp_mul_log_one_sub_zero :
    ∀ (m : ℕ) (γ : ℂ), iteratedDeriv m (fun w ↦ Complex.exp (γ * Complex.log (1 - w))) 0 =
      ∏ i ∈ Finset.range m, ((i : ℂ) - γ)
  | 0, _ => by simp
  | m + 1, γ => by
    have hev : deriv (fun w ↦ Complex.exp (γ * Complex.log (1 - w))) =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ (-γ) * Complex.exp ((γ - 1) * Complex.log (1 - w)) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
      have hw_slit : 1 - w ∈ slitPlane := Or.inl <| by
        have hwn := mem_ball_zero_iff.mp hw; have hre := re_le_norm w
        simp only [sub_re, one_re]; linarith
      have hd1 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - z) (0 - 1) w :=
        (hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)
      rw [(((hd1.clog hw_slit).const_mul γ).cexp).deriv, zero_sub]
      have hinv : (1 - w)⁻¹ = Complex.exp (-Complex.log (1 - w)) := by
        rw [Complex.exp_neg, Complex.exp_log (slitPlane_ne_zero hw_slit)]
      calc Complex.exp (γ * Complex.log (1 - w)) * (γ * (-1 / (1 - w)))
          = (-γ) * (Complex.exp (γ * Complex.log (1 - w)) * (1 - w)⁻¹) := by ring
        _ = (-γ) * Complex.exp ((γ - 1) * Complex.log (1 - w)) := by
            rw [hinv, ← Complex.exp_add]; congr 2; ring
    rw [iteratedDeriv_succ', EventuallyEq.iteratedDeriv_eq m hev, iteratedDeriv_const_mul_field,
      iteratedDeriv_exp_mul_log_one_sub_zero m (γ - 1), Finset.prod_range_succ']
    simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- **Chan–Mok Exponent Integrality Theorem.**
If a normalized sesqui-polynomial `H` pulled back along a holomorphic disk map `g : ℂ → E` (`g 0 =
0`) satisfies `H (g ζ) (g (conj η)) = Complex.exp (α * Complex.log (1 - ζ * η))` on `ball 0 r ×ˢ
ball 0 r` (`r > 0`) for `α > 0`, then `α` is a positive integer `d ≥ 1`. -/
theorem exists_nat_eq_of_sesquiPolynomial_disk_power
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : E → E → ℂ} (hH : IsSesquiPolynomial H)
    {g : ℂ → E} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 < r)
    (hid : ∀ ζ ∈ Metric.ball (0 : ℂ) r, ∀ η ∈ Metric.ball (0 : ℂ) r,
      H (g ζ) (g (starRingEnd ℂ η)) = Complex.exp ((α : ℂ) * Complex.log (1 - ζ * η))) :
    ∃ d : ℕ, 1 ≤ d ∧ α = (d : ℝ) := by
  obtain ⟨M, ε, P, hP, hsum⟩ := hH.2.2.2; let q (β : Fin M) : ℂ → ℂ := fun ζ ↦ P β (g ζ)
  have hq_diff (β : Fin M) : DifferentiableOn ℂ (q β) (ball 0 1) := (hP β).comp_differentiableOn hg
  have hq_cd (β : Fin M) (k : ℕ) : ContDiffAt ℂ k (q β) 0 :=
    (((hq_diff β).contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 zero_lt_one)).of_le le_top
  let c (k : ℕ) : Fin M → ℂ := fun β ↦ iteratedDeriv k (q β) 0
  let r₀ : ℝ := min r (1 / 2); have hr₀ : 0 < r₀ := lt_min hr (by norm_num)
  let ψ : ℂ → ℂ := fun w ↦ Complex.exp ((α : ℂ) * Complex.log (1 - w))
  have hψ_cd : ContDiffOn ℂ ⊤ ψ (ball (0 : ℂ) (1 / 2)) := DifferentiableOn.contDiffOn (fun w hw ↦ by
    have hw_slit : 1 - w ∈ slitPlane := Or.inl <| by
      have hwn := mem_ball_zero_iff.mp hw; have hre := re_le_norm w
      simp only [sub_re, one_re]; linarith
    exact (((by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - z) w).clog hw_slit).const_mul
      (α : ℂ)).cexp.differentiableWithinAt) isOpen_ball
  have hlhs_ζ (m : ℕ) (w : ℂ) :
      iteratedDeriv m (fun ζ ↦ ∑ β : Fin M, (ε β : ℂ) * q β ζ * starRingEnd ℂ (q β w)) 0 =
        ∑ β : Fin M, (ε β : ℂ) * c m β * starRingEnd ℂ (q β w) := by
    rw [iteratedDeriv_fun_sum fun β _ ↦ (contDiffAt_const.mul (hq_cd β m)).mul contDiffAt_const]
    exact Finset.sum_congr rfl fun β _ ↦ by
      simp [c, iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field]
  have hortho (m n : ℕ) : ∑ β : Fin M, (ε β : ℂ) * c m β * starRingEnd ℂ (c n β) =
      (∏ i ∈ Finset.range m, ((i : ℂ) - (α : ℂ))) * (if n = m then (m.factorial : ℂ) else 0) := by
    rcases n with _ | n
    · rw [show c 0 = fun β ↦ q β 0 from rfl, ← hlhs_ζ m 0,
        ← show (fun ζ ↦ H (g ζ) (g 0)) = fun ζ ↦ ∑ β : Fin M, (ε β : ℂ) * q β ζ *
          starRingEnd ℂ (q β 0) from funext fun ζ ↦ hsum (g ζ) (g 0),
        show (fun ζ : ℂ ↦ H (g ζ) (g 0)) = fun _ ↦ (1 : ℂ) from
          funext fun ζ ↦ by rw [hg0, hH.apply_zero_right]]
      rcases m with _ | m <;> simp [iteratedDeriv_const]
    · have hinner_eq : (fun η ↦ ∑ β : Fin M, (ε β : ℂ) * c m β *
          starRingEnd ℂ (q β (starRingEnd ℂ η))) =ᶠ[𝓝 (0 : ℂ)]
          fun η ↦ (∏ i ∈ Finset.range m, ((i : ℂ) - (α : ℂ))) * η ^ m := by
        filter_upwards [ball_mem_nhds (0 : ℂ) hr₀] with η hη
        have hη_r : η ∈ ball (0 : ℂ) r := ball_subset_ball (min_le_left r (1 / 2)) hη
        have hη_norm := mem_ball_zero_iff.mp (ball_subset_ball (min_le_right r (1 / 2)) hη)
        have hζ_eq : (fun ζ ↦ ∑ β : Fin M, (ε β : ℂ) * q β ζ *
            starRingEnd ℂ (q β (starRingEnd ℂ η))) =ᶠ[𝓝 (0 : ℂ)] fun ζ ↦ ψ (η * ζ) := by
          filter_upwards [ball_mem_nhds (0 : ℂ) hr₀] with ζ hζ
          simpa only [hsum (g ζ) (g (starRingEnd ℂ η)), q, ψ, mul_comm ζ η] using
            hid ζ (ball_subset_ball (min_le_left r (1 / 2)) hζ) η hη_r
        have hmaps : MapsTo (η * ·) (ball (0 : ℂ) (1 / 2)) (ball (0 : ℂ) (1 / 2)) := fun ζ hζ ↦ by
          rw [mem_ball_zero_iff, norm_mul]
          nlinarith [mem_ball_zero_iff.mp hζ, norm_nonneg ζ, norm_nonneg η]
        have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
        rw [← hlhs_ζ m (starRingEnd ℂ η), EventuallyEq.iteratedDeriv_eq m hζ_eq,
          ← iteratedDerivWithin_of_isOpen isOpen_ball hb0, iteratedDerivWithin_comp_const_smul hb0
            isOpen_ball.uniqueDiffOn (hψ_cd.of_le le_top) η hmaps, mul_zero,
          iteratedDerivWithin_of_isOpen isOpen_ball hb0, smul_eq_mul]
        dsimp only [ψ]; rw [iteratedDeriv_exp_mul_log_one_sub_zero m (α : ℂ), mul_comm]
      have hconj_cd (β : Fin M) :
          ContDiffAt ℂ (n + 1) (fun η ↦ starRingEnd ℂ (q β (starRingEnd ℂ η))) 0 := by
        have ha : AnalyticAt ℂ (q β) (starRingEnd ℂ 0) := by
          rw [map_zero]; exact (hq_diff β).analyticAt (ball_mem_nhds 0 zero_lt_one)
        exact ((TauCeti.analyticAt_conj_conj_iff.mpr ha).contDiffAt).of_le le_top
      have hlhs_η : iteratedDeriv (n + 1)
          (fun η ↦ ∑ β : Fin M, (ε β : ℂ) * c m β * starRingEnd ℂ (q β (starRingEnd ℂ η))) 0 =
          ∑ β : Fin M, (ε β : ℂ) * c m β * starRingEnd ℂ (c (n + 1) β) := by
        rw [iteratedDeriv_fun_sum fun β _ ↦ contDiffAt_const.mul (hconj_cd β)]
        exact Finset.sum_congr rfl fun β _ ↦ by
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_conj_comp_conj_zero (n + 1) (hq_diff β)]
      rw [← hlhs_η, EventuallyEq.iteratedDeriv_eq (n + 1) hinner_eq,
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]; split_ifs <;> simp
  have hnot_li : ¬LinearIndependent ℂ (fun k : Fin (M + 1) ↦ c k.val) := fun hli ↦ by
    have h := hli.fintype_card_le_finrank; rw [Fintype.card_fin, Module.finrank_fin_fun] at h; omega
  obtain ⟨a, ha_sum, k₀, hk₀_ne⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  have hcoord (β : Fin M) : ∑ k : Fin (M + 1), a k * c k.val β = 0 := by
    simpa [Finset.sum_apply] using congrFun ha_sum β
  have hpair : ∑ k : Fin (M + 1),
      a k * (∑ β : Fin M, (ε β : ℂ) * c k.val β * starRingEnd ℂ (c k₀.val β)) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [show (fun x : Fin (M + 1) ↦ a x * ((ε β : ℂ) * c x.val β * starRingEnd ℂ (c k₀.val β))) =
        fun x ↦ (ε β : ℂ) * starRingEnd ℂ (c k₀.val β) * (a x * c x.val β) by ext x; ring,
      ← Finset.mul_sum, hcoord β, mul_zero]
  simp_rw [hortho _ k₀.val] at hpair
  have hsingle : ∑ k : Fin (M + 1), a k * ((∏ i ∈ Finset.range k.val, ((i : ℂ) - (α : ℂ))) *
        (if k₀.val = k.val then (k.val.factorial : ℂ) else 0)) =
      a k₀ * ((∏ i ∈ Finset.range k₀.val, ((i : ℂ) - (α : ℂ))) * (k₀.val.factorial : ℂ)) :=
    (Finset.sum_eq_single k₀
      (fun k _ hne ↦ by have hval : k₀.val ≠ k.val := fun hv ↦ hne (Fin.ext hv.symm); simp [hval])
      fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀).trans (by simp)
  rw [hsingle] at hpair
  obtain ⟨d, _, hd_eq⟩ := Finset.prod_eq_zero_iff.mp <| (mul_eq_zero.mp
    ((mul_eq_zero.mp hpair).resolve_left hk₀_ne)).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hα_eq : α = (d : ℝ) := by simpa using (congrArg Complex.re (sub_eq_zero.mp hd_eq)).symm
  refine ⟨d, ?_, hα_eq⟩; by_contra hd0; rw [show d = 0 by omega, Nat.cast_zero] at hα_eq; linarith

/-- **Chan–Mok Integrality from Equality of Levi Forms on the Unit Disk.**
If a holomorphic disk map `g : ℂ → E` (`g 0 = 0`) pulls back `-Real.log (H (g w) (g w)).re` to a
positive multiple `α > 0` of `-Real.log (1 - ‖w‖ ^ 2)` in Levi form on `ball 0 1`, then `α` is a
positive integer `d ≥ 1`. -/
theorem exists_nat_eq_of_leviForm_neg_log_sesquiPolynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : E → E → ℂ} (hH : IsSesquiPolynomial H)
    {g : ℂ → E} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hpos : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (H (g ζ) (g ζ)).re) {α : ℝ} (hα : 0 < α)
    (hlevi : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.leviForm (fun w ↦ -Real.log (H (g w) (g w)).re) ζ =
        α • TauCeti.leviForm (fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2)) ζ) :
    ∃ d : ℕ, 1 ≤ d ∧ α = (d : ℝ) := by
  obtain ⟨-, r, hr, hid⟩ :=
    sesquiPolynomial_disk_re_and_bivariate_eq_of_leviForm_eq hH hg hg0 hpos α hlevi
  exact exists_nat_eq_of_sesquiPolynomial_disk_power hH hg hg0 hα hr hid

end ChanMokIntegrality

end Complex

end
