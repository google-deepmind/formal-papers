module

public import PaperLib.Analysis.OperatorIdeal.SummingPolynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Holomorphicity Implies Analyticity on Complex Banach Spaces

This module proves that complex differentiability on an open subset of an arbitrary complex normed
space `E` (with NO `[FiniteDimensional]` and NO `[CompleteSpace E]` assumption on the domain)
into a complex Banach space `F` implies analyticity and `C^ω` smoothness. It also provides the
global open-unit-ball Taylor expansion, slice-to-Fréchet iterated derivative bridges, Taylor
homogeneous polynomial API via `PaperLib.ContinuousHomogeneousPoly`, vanishing-order predicate
`Complex.HasZeroOrderAt`, and unit-ball boundary-modulus rigidity.

## Main declarations

- `DifferentiableOn.analyticAt_of_completeSpace`,
  `DifferentiableOn.analyticOnNhd_of_completeSpace`,
  `DifferentiableOn.contDiffOn_of_completeSpace`: Banach-space holomorphicity implies analyticity
  and `C^n` (`n : WithTop ℕ∞`) regularity without finite-dimensionality or domain completeness.
- `DifferentiableOn.iteratedDeriv_comp_smul_eq_iteratedFDeriv`,
  `DifferentiableOn.iteratedDeriv_smul_eq_iteratedFDeriv`,
  `DifferentiableOn.hasSum_iteratedFDeriv_ball`: slice-to-Fréchet iterated derivative formulas
  and global Taylor convergence on `Metric.ball (0 : E) 1`.
- `Complex.taylorHomogPoly`, `Complex.taylorHomogPoly_def`, `Complex.taylorHomogPoly_apply`,
  `Complex.taylorHomogPoly_smul`: the `k`-th Taylor homogeneous polynomial of `f` at `0` bundled
  as a `PaperLib.ContinuousHomogeneousPoly ℂ k E F`.
- `Complex.HasZeroOrderAt`, `Complex.hasZeroOrderAt_def`, `Complex.hasZeroOrderAt_iff`,
  `Complex.hasZeroOrderAt_id_one`, `Complex.not_hasZeroOrderAt_zero`,
  `Complex.exists_hasZeroOrderAt_of_nontrivial`: vanishing order `k` at `0` and witnesses.
- `Complex.eq_const_of_norm_eq_one_on_ball`, `Complex.iteratedFDeriv_eq_zero_of_norm_zero_eq_one`,
  `Complex.taylorHomogPoly_eq_zero_of_norm_zero_eq_one`: maximum-modulus constancy and vanishing of
  higher Taylor terms on `Metric.ball (0 : E) 1` when `‖f 0‖ = 1`.

## References

* Nabadwip Sarkar, Pradip Das, *Improved Bohr inequalities involving Fréchet derivatives
  associated with Holomorphic mappings in Banach spaces*, arXiv:2607.25269 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Finset Metric Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

/-! ### Part 1: Slice-composition helper and Banach-space holomorphicity implies analyticity -/

section BanachHolomorphic

private lemma iteratedFDeriv_comp_clm_of_contDiffOn
    {G E' F' : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {U : Set E'} (hU : IsOpen U) {g : E' → F'} (hg : ContDiffOn ℂ ω g U)
    (L : G →L[ℂ] E') {x : G} (hx : L x ∈ U) (k : ℕ) :
    iteratedFDeriv ℂ k (g ∘ L) x =
      (iteratedFDeriv ℂ k g (L x)).compContinuousLinearMap fun _ ↦ L := by
  have hV : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hwithin := L.iteratedFDerivWithin_comp_right hg hU.uniqueDiffOn hV.uniqueDiffOn hx
    (le_top : (k : WithTop ℕ∞) ≤ ω)
  rw [iteratedFDerivWithin_of_isOpen k hV hx, iteratedFDerivWithin_of_isOpen k hU hx] at hwithin
  exact hwithin

private lemma pow_self_le_three_pow_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
      have hexp : ((k + 1 : ℝ) / k) ^ k ≤ 3 := by
        have h1 : (k + 1 : ℝ) / k = (k : ℝ)⁻¹ + 1 := by
          rw [add_div, div_self hk_pos.ne', one_div, add_comm]
        have hnn : 0 ≤ (k : ℝ)⁻¹ + 1 := by positivity
        have h2 : ((k : ℝ)⁻¹ + 1) ^ k ≤ Real.exp (k * (k : ℝ)⁻¹) := by
          calc ((k : ℝ)⁻¹ + 1) ^ k ≤ (Real.exp ((k : ℝ)⁻¹)) ^ k :=
                pow_le_pow_left₀ hnn (Real.add_one_le_exp _) k
            _ = Real.exp (k * (k : ℝ)⁻¹) := by rw [← Real.exp_natCast_mul]
        rw [mul_inv_cancel₀ hk_pos.ne'] at h2
        exact h1 ▸ h2.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      have hpow : (k + 1 : ℝ) ^ (k + 1) = (k + 1 : ℝ) * ((k : ℝ) ^ k * ((k + 1 : ℝ) / k) ^ k) := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero k hk_pos.ne'), pow_succ']
      calc ((k + 1 : ℕ) : ℝ) ^ (k + 1) = (k + 1 : ℝ) ^ (k + 1) := by norm_cast
        _ = (k + 1 : ℝ) * ((k : ℝ) ^ k * ((k + 1 : ℝ) / k) ^ k) := hpow
        _ ≤ (k + 1 : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ) * 3) := by gcongr
        _ = (3 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℕ) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast; ring

private lemma update_eq_cons_swap {E : Type*} {m : ℕ} [DecidableEq (Fin (m + 1))]
    (v : Fin (m + 1) → E) (i : Fin (m + 1)) (u : E) :
    Function.update v i u =
      (Fin.cons u (Fin.tail (v ∘ Equiv.swap 0 i))) ∘ Equiv.swap 0 i := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · have hσj0 : Equiv.swap (0 : Fin (m + 1)) i j ≠ 0 := by
      intro h0
      apply hj
      have hinv := congrArg (Equiv.swap (0 : Fin (m + 1)) i) h0
      conv_lhs at hinv => arg 2; rw [← Equiv.symm_swap (0 : Fin (m + 1)) i]
      rw [Equiv.apply_symm_apply, Equiv.swap_apply_left] at hinv
      exact hinv
    obtain ⟨a, ha⟩ := Fin.eq_succ_of_ne_zero hσj0
    rw [Function.update_of_ne hj, Function.comp_apply, ha]
    change v j = v (Equiv.swap (0 : Fin (m + 1)) i a.succ)
    rw [← ha]
    simp

section Helpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private noncomputable def taylorTerm (f : E → F) (z₀ : E) (k : ℕ) (h : E) : F :=
  (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun ζ : ℂ ↦ f (z₀ + ζ • h)) 0

private noncomputable def polarTerm (f : E → F) (z₀ : E) (k : ℕ) (v : Fin k → E) : F :=
  (k.factorial : ℂ)⁻¹ •
    ∑ S : Finset (Fin k), (-1 : ℂ) ^ (k - #S) • taylorTerm f z₀ k (∑ i ∈ S, v i)

private lemma polarTerm_comp_perm (f : E → F) (z₀ : E) (k : ℕ) (v : Fin k → E)
    (σ : Equiv.Perm (Fin k)) :
    polarTerm f z₀ k (v ∘ σ) = polarTerm f z₀ k v := by
  classical
  simp only [polarTerm]
  congr 1
  conv_rhs => rw [← (Equiv.finsetCongr σ).sum_comp]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp [Equiv.finsetCongr_apply, Finset.sum_map]

private noncomputable def dirLinearMap {k : ℕ} (v : Fin k → E) : (Fin k → ℂ) →L[ℂ] E :=
  ∑ i : Fin k, (ContinuousLinearMap.proj i).smulRight (v i)

private lemma dirLinearMap_apply {k : ℕ} (v : Fin k → E) (t : Fin k → ℂ) :
    dirLinearMap v t = ∑ i : Fin k, t i • v i := by
  simp [dirLinearMap]

private noncomputable def splitConsEquiv (m : ℕ) :
    ((Fin m → ℂ) × ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ) where
  toFun p := Fin.cons p.2 p.1
  invFun t := (Fin.tail t, t 0)
  left_inv p := by ext <;> simp
  right_inv t := by simp
  map_add' p q := by ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  map_smul' c p := by ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  continuous_toFun := continuous_pi fun i ↦ Fin.cases continuous_snd
    (fun j ↦ (continuous_apply j).comp continuous_fst) i
  continuous_invFun := (continuous_pi fun j ↦ continuous_apply j.succ).prodMk (continuous_apply 0)

private noncomputable def derivSlot0 (f : E → F) (z₀ : E) {m : ℕ}
    (v' : Fin m → E) (u : E) (t' : Fin m → ℂ) : F :=
  fderiv ℂ
    (fun p : (Fin m → ℂ) × ℂ ↦ f (z₀ + dirLinearMap (Fin.cons u v') (splitConsEquiv m p)))
    (t', 0) (0, 1)

private lemma derivSlot0_eventuallyEq_fderiv {f : E → F} {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w)
    (m : ℕ) (v' : Fin m → E) (u : E) :
    ∀ᶠ t' in 𝓝 (0 : Fin m → ℂ),
      derivSlot0 f z₀ v' u t' = fderiv ℂ f (z₀ + dirLinearMap v' t') u := by
  let V : Set (Fin m → ℂ) := (fun t' : Fin m → ℂ ↦ z₀ + dirLinearMap v' t') ⁻¹' Metric.ball z₀ r
  have hV_nhds : V ∈ 𝓝 (0 : Fin m → ℂ) :=
    (Metric.isOpen_ball.preimage (continuous_const.add (dirLinearMap v').continuous)).mem_nhds
      (by simpa [V] using hr)
  filter_upwards [hV_nhds] with t' ht'
  let e' := splitConsEquiv m
  let x' : E := z₀ + dirLinearMap v' t'
  have hx' : x' ∈ Metric.ball z₀ r := ht'
  have hdir (t₀ : ℂ) :
      z₀ + dirLinearMap (Fin.cons u v') (e' (t', t₀)) = x' + t₀ • u := by
    simp only [e', splitConsEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, dirLinearMap_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, x']
    abel
  let ι₂ : ℂ →L[ℂ] (Fin m → ℂ) × ℂ := ContinuousLinearMap.inr ℂ (Fin m → ℂ) ℂ
  have hΨ_diff : DifferentiableAt ℂ
      (fun p : (Fin m → ℂ) × ℂ ↦ f (z₀ + dirLinearMap (Fin.cons u v') (e' p))) (t', 0) := by
    have hf_at : DifferentiableAt ℂ f (z₀ + dirLinearMap (Fin.cons u v') (e' (t', 0))) :=
      hdiff _ (by simpa [hdir 0] using hx')
    exact hf_at.comp (t', 0) ((differentiableAt_const z₀).add
      ((dirLinearMap _).differentiableAt.comp (t', 0) e'.differentiableAt))
  have hd1 : HasFDerivAt
      (fun t₀ : ℂ ↦ f (z₀ + dirLinearMap (Fin.cons u v') (e' (t', t₀))))
      ((fderiv ℂ (fun p ↦ f (z₀ + dirLinearMap (Fin.cons u v') (e' p))) (t', 0)).comp ι₂) 0 := by
    have harg : HasFDerivAt (fun t₀ : ℂ ↦ (t', (0 : ℂ)) + ι₂ t₀) ι₂ 0 :=
      ι₂.hasFDerivAt.const_add (t', (0 : ℂ))
    have hΨ' : HasFDerivAt
        (fun p : (Fin m → ℂ) × ℂ ↦ f (z₀ + dirLinearMap (Fin.cons u v') (e' p)))
        (fderiv ℂ (fun p ↦ f (z₀ + dirLinearMap (Fin.cons u v') (e' p))) (t', 0))
        ((t', (0 : ℂ)) + ι₂ 0) := by
      simpa [ι₂] using hΨ_diff.hasFDerivAt
    simpa [ι₂, Function.comp_def] using
      HasFDerivAt.comp (g := fun p : (Fin m → ℂ) × ℂ ↦
        f (z₀ + dirLinearMap (Fin.cons u v') (e' p)))
        (f := fun t₀ : ℂ ↦ (t', (0 : ℂ)) + ι₂ t₀) 0 hΨ' harg
  have hd2 : HasFDerivAt (fun t₀ : ℂ ↦ f (x' + t₀ • u))
      ((fderiv ℂ f x').comp ((ContinuousLinearMap.id ℂ ℂ).smulRight u)) 0 := by
    have harg : HasFDerivAt (fun t₀ : ℂ ↦ x' + ((ContinuousLinearMap.id ℂ ℂ).smulRight u) t₀)
        ((ContinuousLinearMap.id ℂ ℂ).smulRight u) 0 :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight u).hasFDerivAt.const_add x'
    have hf' : HasFDerivAt f (fderiv ℂ f x')
        (x' + ((ContinuousLinearMap.id ℂ ℂ).smulRight u) 0) := by
      simpa using (hdiff x' hx').hasFDerivAt
    simpa [Function.comp_def] using hf'.comp 0 harg
  have hfun : (fun t₀ : ℂ ↦ f (z₀ + dirLinearMap (Fin.cons u v') (e' (t', t₀)))) =
      fun t₀ : ℂ ↦ f (x' + t₀ • u) := funext fun t₀ ↦ congrArg f (hdir t₀)
  rw [hfun] at hd1
  have heq := DFunLike.congr_fun (hd1.unique hd2) 1
  simpa [derivSlot0, e', ι₂] using heq

section CompleteHelpers

variable [CompleteSpace F]

private lemma dirMap_contDiffOn {f : E → F} {z₀ : E} {r : ℝ}
    (hdiff : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w) (k : ℕ) (v : Fin k → E) :
    ContDiffOn ℂ ω (fun t : Fin k → ℂ ↦ f (z₀ + dirLinearMap v t))
      ((fun t : Fin k → ℂ ↦ z₀ + dirLinearMap v t) ⁻¹' Metric.ball z₀ r) := by
  refine DifferentiableOn.contDiffOn_of_finiteDimensional (fun t ht ↦ ?_)
    (Metric.isOpen_ball.preimage (continuous_const.add (dirLinearMap v).continuous))
  have hf_at : DifferentiableAt ℂ f (z₀ + dirLinearMap v t) := hdiff _ ht
  have hl_at : DifferentiableAt ℂ (fun t : Fin k → ℂ ↦ z₀ + dirLinearMap v t) t :=
    (differentiableAt_const z₀).add (dirLinearMap v).differentiableAt
  exact (hf_at.comp t hl_at).differentiableWithinAt

private lemma taylorTerm_eq_inv_factorial_smul_iteratedFDeriv
    {f : E → F} {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w)
    (k : ℕ) (v : Fin k → E) (c : Fin k → ℂ) :
    taylorTerm f z₀ k (∑ i : Fin k, c i • v i) =
      (k.factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ k (fun t : Fin k → ℂ ↦ f (z₀ + dirLinearMap v t)) 0 (fun _ ↦ c) := by
  let Φ : (Fin k → ℂ) → F := fun t ↦ f (z₀ + dirLinearMap v t)
  let U : Set (Fin k → ℂ) := (fun t : Fin k → ℂ ↦ z₀ + dirLinearMap v t) ⁻¹' Metric.ball z₀ r
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.preimage (continuous_const.add (dirLinearMap v).continuous)
  have h0U : (0 : Fin k → ℂ) ∈ U := by simpa [U] using hr
  have hΦ_cd : ContDiffOn ℂ ω Φ U := dirMap_contDiffOn hdiff k v
  let φ : ℂ →L[ℂ] (Fin k → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight c
  have hcomp_eq : (fun ζ : ℂ ↦ f (z₀ + ζ • ∑ i : Fin k, c i • v i)) = Φ ∘ φ := by
    ext ζ
    simp only [Φ, φ, Function.comp_apply, dirLinearMap_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  have hφ0 : φ 0 ∈ U := by simpa [φ] using h0U
  have hderiv := iteratedFDeriv_comp_clm_of_contDiffOn hU_open hΦ_cd φ hφ0 k
  rw [map_zero] at hderiv
  rw [taylorTerm, hcomp_eq, iteratedDeriv_eq_iteratedFDeriv, hderiv]
  simp [φ, Φ]

private lemma polarTerm_eq_inv_factorial_smul_iteratedFDeriv
    {f : E → F} {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w)
    (k : ℕ) (v : Fin k → E) :
    polarTerm f z₀ k v =
      (k.factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ k (fun t : Fin k → ℂ ↦ f (z₀ + dirLinearMap v t)) 0
          (fun i ↦ Pi.single i (1 : ℂ)) := by
  classical
  let Φ : (Fin k → ℂ) → F := fun t ↦ f (z₀ + dirLinearMap v t)
  let U : Set (Fin k → ℂ) := (fun t : Fin k → ℂ ↦ z₀ + dirLinearMap v t) ⁻¹' Metric.ball z₀ r
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.preimage (continuous_const.add (dirLinearMap v).continuous)
  have h0U : (0 : Fin k → ℂ) ∈ U := by simpa [U] using hr
  have hΦ_at : ContDiffAt ℂ ω Φ 0 := (dirMap_contDiffOn hdiff k v).contDiffAt (hU_open.mem_nhds h0U)
  let M : (Fin k → ℂ) [×k]→L[ℂ] F := iteratedFDeriv ℂ k Φ 0
  let m : Fin k → (Fin k → ℂ) := fun i ↦ Pi.single i (1 : ℂ)
  have hpol := MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl M.toMultilinearMap m
  have hsym : (∑ σ : Equiv.Perm (Fin k), M.toMultilinearMap fun i ↦ m (σ i)) =
      (k.factorial : ℂ) • M m := by
    have hperm (σ : Equiv.Perm (Fin k)) : M.toMultilinearMap (fun i ↦ m (σ i)) = M m := by
      simpa [M, Function.comp_def] using hΦ_at.iteratedFDeriv_comp_perm m σ
    rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  let e : Finset (Fin k) ≃ Finset (Fin k) := ⟨fun S ↦ Sᶜ, fun S ↦ Sᶜ, compl_compl, compl_compl⟩
  have hreidx : (∑ S : Finset (Fin k),
        (-1 : ℂ) ^ #S • M.toMultilinearMap (fun _ ↦ ∑ i ∈ Sᶜ, m i)) =
      ∑ T : Finset (Fin k), (-1 : ℂ) ^ (k - #T) • M (fun _ ↦ ∑ i ∈ T, m i) := by
    refine (Equiv.sum_comp e (fun S : Finset (Fin k) ↦
      (-1 : ℂ) ^ #S • M.toMultilinearMap (fun _ ↦ ∑ i ∈ Sᶜ, m i))).symm.trans
      (Finset.sum_congr rfl fun T _ ↦ ?_)
    simp [e, Finset.card_compl, Fintype.card_fin]
  have hterm (T : Finset (Fin k)) :
      taylorTerm f z₀ k (∑ i ∈ T, v i) =
        (k.factorial : ℂ)⁻¹ • M (fun _ ↦ ∑ i ∈ T, m i) := by
    have hvec : ∑ i ∈ T, v i = ∑ i : Fin k, (∑ j ∈ T, m j) i • v i := by
      have hcoord (i : Fin k) : (∑ j ∈ T, m j) i = if i ∈ T then (1 : ℂ) else 0 := by
        simp [m, Finset.sum_apply, Pi.single_apply]
      simp_rw [hcoord, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hvec]
    exact taylorTerm_eq_inv_factorial_smul_iteratedFDeriv hr hdiff k v (∑ j ∈ T, m j)
  have hsum : (∑ T : Finset (Fin k), (-1 : ℂ) ^ (k - #T) • taylorTerm f z₀ k (∑ i ∈ T, v i)) =
      M m := by
    have hfact : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    calc (∑ T : Finset (Fin k), (-1 : ℂ) ^ (k - #T) • taylorTerm f z₀ k (∑ i ∈ T, v i))
        = ∑ T : Finset (Fin k),
            (-1 : ℂ) ^ (k - #T) • ((k.factorial : ℂ)⁻¹ • M (fun _ ↦ ∑ i ∈ T, m i)) :=
          Finset.sum_congr rfl fun T _ ↦ by rw [hterm T]
      _ = (k.factorial : ℂ)⁻¹ •
            ∑ T : Finset (Fin k), (-1 : ℂ) ^ (k - #T) • M (fun _ ↦ ∑ i ∈ T, m i) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun T _ ↦ smul_comm _ _ _
      _ = (k.factorial : ℂ)⁻¹ • ((k.factorial : ℂ) • M m) := by
          rw [← hreidx, hpol, hsym]
      _ = M m := by rw [smul_smul, inv_mul_cancel₀ hfact, one_smul]
  rw [polarTerm, hsum]

private lemma polarTerm_diag {f : E → F} {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w) (k : ℕ) (w : E) :
    polarTerm f z₀ k (fun _ ↦ w) = taylorTerm f z₀ k w := by
  rw [polarTerm_eq_inv_factorial_smul_iteratedFDeriv hr hdiff k (fun _ ↦ w), taylorTerm]
  congr 1
  let g : ℂ → F := fun ζ ↦ f (z₀ + ζ • w)
  let V : Set ℂ := (fun ζ : ℂ ↦ z₀ + ζ • w) ⁻¹' Metric.ball z₀ r
  have hV_open : IsOpen V :=
    Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0V : (0 : ℂ) ∈ V := by simpa [V] using hr
  have hg_cd : ContDiffOn ℂ ω g V := by
    refine DifferentiableOn.contDiffOn (fun ζ hζ ↦ ?_) hV_open
    have hf_at : DifferentiableAt ℂ f (z₀ + ζ • w) := hdiff _ hζ
    have hl_at : DifferentiableAt ℂ (fun ζ : ℂ ↦ z₀ + ζ • w) ζ :=
      (differentiableAt_const z₀).add (differentiableAt_id.smul_const w)
    exact (hf_at.comp ζ hl_at).differentiableWithinAt
  let sumL : (Fin k → ℂ) →L[ℂ] ℂ := ∑ i : Fin k, ContinuousLinearMap.proj i
  have hcomp : (fun t : Fin k → ℂ ↦ f (z₀ + dirLinearMap (fun _ ↦ w) t)) = g ∘ sumL := by
    ext t
    simp only [g, sumL, Function.comp_apply, dirLinearMap_apply, sum_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_smul]
  have hsum0 : sumL 0 ∈ V := by simpa [sumL] using h0V
  have hderiv := iteratedFDeriv_comp_clm_of_contDiffOn hV_open hg_cd sumL hsum0 k
  rw [map_zero] at hderiv
  have hsingle (i : Fin k) : sumL (Pi.single i (1 : ℂ)) = 1 := by
    classical
    simp [sumL, Pi.single_apply]
  rw [hcomp, hderiv, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedDeriv_eq_iteratedFDeriv]
  dsimp only [g]
  congr 1
  exact funext hsingle

private lemma polarTerm_cons_eq_iteratedFDeriv {f : E → F} {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w)
    (m : ℕ) (v' : Fin m → E) (u : E) :
    polarTerm f z₀ (m + 1) (Fin.cons u v') =
      (((m + 1).factorial : ℂ)⁻¹) •
        iteratedFDeriv ℂ m (derivSlot0 f z₀ v' u) 0 (fun j ↦ Pi.single j (1 : ℂ)) := by
  classical
  let e' := splitConsEquiv m
  let w : Fin (m + 1) → (Fin m → ℂ) × ℂ :=
    Fin.snoc (fun j : Fin m ↦ (Pi.single j (1 : ℂ), (0 : ℂ))) ((0 : Fin m → ℂ), (1 : ℂ))
  let σ : Equiv.Perm (Fin (m + 1)) :=
    { toFun := Fin.lastCases 0 (fun j ↦ j.succ)
      invFun := Fin.cases (Fin.last m) Fin.castSucc
      left_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
      right_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i }
  have hsingle (i : Fin (m + 1)) :
      e' (w i) = (Pi.single (σ i) (1 : ℂ) : Fin (m + 1) → ℂ) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · ext a; refine Fin.cases (by simp [e', w, σ, splitConsEquiv])
        (fun b ↦ by simp [e', w, σ, splitConsEquiv]) a
    · ext a; refine Fin.cases (by simp [e', w, σ, splitConsEquiv])
        (fun b ↦ by simp [e', w, σ, splitConsEquiv, Pi.single_apply]) a
  let Φ : (Fin (m + 1) → ℂ) → F := fun t ↦ f (z₀ + dirLinearMap (Fin.cons u v') t)
  let U : Set (Fin (m + 1) → ℂ) :=
    (fun t : Fin (m + 1) → ℂ ↦ z₀ + dirLinearMap (Fin.cons u v') t) ⁻¹' Metric.ball z₀ r
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.preimage (continuous_const.add (dirLinearMap _).continuous)
  have h0U : (0 : Fin (m + 1) → ℂ) ∈ U := by simpa [U] using hr
  have hΦ_cd : ContDiffOn ℂ ω Φ U := dirMap_contDiffOn hdiff (m + 1) (Fin.cons u v')
  have hΦ_at : ContDiffAt ℂ ω Φ 0 := hΦ_cd.contDiffAt (hU_open.mem_nhds h0U)
  let Ψ : (Fin m → ℂ) × ℂ → F := Φ ∘ e'
  let W : Set ((Fin m → ℂ) × ℂ) := e' ⁻¹' U
  have hW_open : IsOpen W := hU_open.preimage e'.continuous
  have h0W : (0 : (Fin m → ℂ) × ℂ) ∈ W := by
    change e' 0 ∈ U
    rw [map_zero]
    exact h0U
  have hΨ_cd : ContDiffOn ℂ ω Ψ W := hΦ_cd.comp e'.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hperm := hΦ_at.iteratedFDeriv_comp_perm (fun i ↦ Pi.single i (1 : ℂ)) σ
  have h_e'w : (fun i ↦ Pi.single i (1 : ℂ)) ∘ σ = fun i ↦ e'.toContinuousLinearMap (w i) :=
    funext fun i ↦ (hsingle i).symm
  have he'0 : (e'.toContinuousLinearMap 0) ∈ U := by rw [map_zero]; exact h0U
  have hcomp_e' := iteratedFDeriv_comp_clm_of_contDiffOn hU_open hΦ_cd e'.toContinuousLinearMap
    he'0 (m + 1)
  rw [map_zero] at hcomp_e'
  have hsucc := iteratedFDeriv_succ_apply_right (𝕜 := ℂ) (f := Ψ) (x := (0 : (Fin m → ℂ) × ℂ)) w
  let ev : (((Fin m → ℂ) × ℂ) →L[ℂ] F) →L[ℂ] F :=
    ContinuousLinearMap.apply ℂ F ((0 : Fin m → ℂ), (1 : ℂ))
  have hfderiv_cd : ContDiffOn ℂ ω (fderiv ℂ Ψ) W := hΨ_cd.fderiv_of_isOpen hW_open le_top
  have hfderiv_at : ContDiffAt ℂ m (fderiv ℂ Ψ) 0 :=
    (hfderiv_cd.contDiffAt (hW_open.mem_nhds h0W)).of_le le_top
  have hev_comp := ev.iteratedFDeriv_comp_left hfderiv_at (le_rfl : (m : WithTop ℕ∞) ≤ m)
  have hev_eval := DFunLike.congr_fun hev_comp (Fin.init w)
  let ι₁ : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) × ℂ := ContinuousLinearMap.inl ℂ (Fin m → ℂ) ℂ
  have hinl : Fin.init w = ι₁ ∘ (fun j : Fin m ↦ Pi.single j (1 : ℂ)) := by
    ext j <;> simp [w, ι₁, Fin.init_snoc]
  have hlast : w (Fin.last m) = ((0 : Fin m → ℂ), (1 : ℂ)) := by simp [w]
  have hev_cd : ContDiffOn ℂ ω (ev ∘ fderiv ℂ Ψ) W := ev.contDiff.comp_contDiffOn hfderiv_cd
  have hι0 : ι₁ 0 ∈ W := by rw [map_zero]; exact h0W
  have hinl_comp := iteratedFDeriv_comp_clm_of_contDiffOn hW_open hev_cd ι₁ hι0 m
  rw [map_zero] at hinl_comp
  rw [polarTerm_eq_inv_factorial_smul_iteratedFDeriv hr hdiff (m + 1) (Fin.cons u v')]
  congr 1
  rw [← hperm, h_e'w, ← ContinuousMultilinearMap.compContinuousLinearMap_apply, ← hcomp_e']
  change iteratedFDeriv ℂ (m + 1) Ψ 0 w = _
  have hinl_eval := DFunLike.congr_fun hinl_comp (fun j : Fin m ↦ Pi.single j (1 : ℂ))
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hinl_eval
  rw [hsucc, hlast]
  change (ev.compContinuousMultilinearMap (iteratedFDeriv ℂ m (fderiv ℂ Ψ) 0)) (Fin.init w) = _
  rw [← hev_eval, hinl]
  change (iteratedFDeriv ℂ m (⇑ev ∘ fderiv ℂ Ψ) 0) (fun i ↦ ι₁ (Pi.single i 1)) = _
  rw [← hinl_eval]
  rfl

private lemma contDiffAt_derivSlot0 {f : E → F} {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w)
    (m : ℕ) (v' : Fin m → E) (u : E) :
    ContDiffAt ℂ m (derivSlot0 f z₀ v' u) 0 := by
  let e' := splitConsEquiv m
  let Ψ : (Fin m → ℂ) × ℂ → F := fun p ↦ f (z₀ + dirLinearMap (Fin.cons u v') (e' p))
  let W : Set ((Fin m → ℂ) × ℂ) :=
    e' ⁻¹' ((fun t : Fin (m + 1) → ℂ ↦ z₀ + dirLinearMap (Fin.cons u v') t) ⁻¹' Metric.ball z₀ r)
  have hW_open : IsOpen W :=
    (Metric.isOpen_ball.preimage (continuous_const.add (dirLinearMap _).continuous)).preimage
      e'.continuous
  have h0W : (0 : (Fin m → ℂ) × ℂ) ∈ W := by
    change z₀ + dirLinearMap (Fin.cons u v') (e' 0) ∈ Metric.ball z₀ r
    rw [map_zero, map_zero, add_zero, Metric.mem_ball, dist_self]
    exact hr
  have hΨ_cd : ContDiffOn ℂ ω Ψ W :=
    (dirMap_contDiffOn hdiff (m + 1) (Fin.cons u v')).comp e'.contDiff.contDiffOn
      (mapsTo_preimage _ _)
  let ev : (((Fin m → ℂ) × ℂ) →L[ℂ] F) →L[ℂ] F :=
    ContinuousLinearMap.apply ℂ F ((0 : Fin m → ℂ), (1 : ℂ))
  let ι₁ : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) × ℂ := ContinuousLinearMap.inl ℂ (Fin m → ℂ) ℂ
  have h1 : ContDiffAt ℂ ω (ev ∘ fderiv ℂ Ψ) (ι₁ 0) := by
    rw [map_zero]
    exact (ev.contDiff.comp_contDiffOn (hΨ_cd.fderiv_of_isOpen hW_open le_top)).contDiffAt
      (hW_open.mem_nhds h0W)
  exact (h1.comp 0 ι₁.contDiff.contDiffAt).of_le le_top

private lemma polarTerm_cons_add {f : E → F} {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w)
    (m : ℕ) (v' : Fin m → E) (x y : E) :
    polarTerm f z₀ (m + 1) (Fin.cons (x + y) v') =
      polarTerm f z₀ (m + 1) (Fin.cons x v') + polarTerm f z₀ (m + 1) (Fin.cons y v') := by
  have hev : derivSlot0 f z₀ v' (x + y) =ᶠ[𝓝 0]
      derivSlot0 f z₀ v' x + derivSlot0 f z₀ v' y := by
    filter_upwards [derivSlot0_eventuallyEq_fderiv hr hdiff m v' (x + y),
      derivSlot0_eventuallyEq_fderiv hr hdiff m v' x,
      derivSlot0_eventuallyEq_fderiv hr hdiff m v' y] with t' hxy hx hy
    simp only [Pi.add_apply, hxy, hx, hy, map_add]
  rw [polarTerm_cons_eq_iteratedFDeriv hr hdiff m v' (x + y),
    polarTerm_cons_eq_iteratedFDeriv hr hdiff m v' x,
    polarTerm_cons_eq_iteratedFDeriv hr hdiff m v' y, ← smul_add,
    (hev.iteratedFDeriv ℂ m).eq_of_nhds,
    iteratedFDeriv_add_apply (contDiffAt_derivSlot0 hr hdiff m v' x)
      (contDiffAt_derivSlot0 hr hdiff m v' y),
    _root_.add_apply]

private lemma polarTerm_cons_smul {f : E → F} {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w)
    (m : ℕ) (v' : Fin m → E) (c : ℂ) (x : E) :
    polarTerm f z₀ (m + 1) (Fin.cons (c • x) v') =
      c • polarTerm f z₀ (m + 1) (Fin.cons x v') := by
  have hev : derivSlot0 f z₀ v' (c • x) =ᶠ[𝓝 0] c • derivSlot0 f z₀ v' x := by
    filter_upwards [derivSlot0_eventuallyEq_fderiv hr hdiff m v' (c • x),
      derivSlot0_eventuallyEq_fderiv hr hdiff m v' x] with t' hcx hx
    simp only [Pi.smul_apply, hcx, hx, map_smul]
  rw [polarTerm_cons_eq_iteratedFDeriv hr hdiff m v' (c • x),
    polarTerm_cons_eq_iteratedFDeriv hr hdiff m v' x, smul_comm,
    (hev.iteratedFDeriv ℂ m).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (contDiffAt_derivSlot0 hr hdiff m v' x),
    _root_.smul_apply]

private noncomputable def polarMultilinear
    {f : E → F} {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ f w) (k : ℕ) :
    (Fin k → E) →ₘₗ[ℂ] F where
  toFun := polarTerm f z₀ k
  map_update_add' v i x y := by
    classical
    cases k with
    | zero => exact Fin.elim0 i
    | succ m =>
      rw [update_eq_cons_swap v i (x + y), update_eq_cons_swap v i x, update_eq_cons_swap v i y,
        polarTerm_comp_perm, polarTerm_comp_perm, polarTerm_comp_perm]
      exact polarTerm_cons_add hr hdiff m (Fin.tail (v ∘ Equiv.swap 0 i)) x y
  map_update_smul' v i c x := by
    classical
    cases k with
    | zero => exact Fin.elim0 i
    | succ m =>
      rw [update_eq_cons_swap v i (c • x), update_eq_cons_swap v i x,
        polarTerm_comp_perm, polarTerm_comp_perm]
      exact polarTerm_cons_smul hr hdiff m (Fin.tail (v ∘ Equiv.swap 0 i)) c x

private lemma norm_taylorTerm_le {f : E → F} {z₀ : E} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ f (Metric.closedBall z₀ (2 * R)))
    (hbound : ∀ w ∈ Metric.closedBall z₀ (2 * R), ‖f w‖ ≤ M) (k : ℕ) (h : E) :
    ‖taylorTerm f z₀ k h‖ ≤ M * (‖h‖ / R) ^ k := by
  by_cases hh : h = 0
  · subst hh
    cases k with
    | zero =>
      simpa [taylorTerm] using hbound z₀ (Metric.mem_closedBall_self (by positivity))
    | succ k =>
      have hconst : (fun ζ : ℂ ↦ f (z₀ + ζ • (0 : E))) = fun _ ↦ f z₀ := by ext; simp
      rw [taylorTerm, hconst, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero k), smul_zero,
        norm_zero]
      positivity
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.2 hh
    let ρ : ℝ≥0 := ⟨R / ‖h‖, div_nonneg hR.le hh_pos.le⟩
    have hρ_pos : 0 < ρ := NNReal.coe_pos.1 (div_pos hR hh_pos)
    let g : ℂ → F := fun ζ ↦ f (z₀ + ζ • h)
    have hmem (ζ : ℂ) (hζ : ζ ∈ Metric.closedBall (0 : ℂ) ρ) :
        z₀ + ζ • h ∈ Metric.closedBall z₀ (2 * R) := by
      rw [mem_closedBall_zero_iff] at hζ
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖ζ‖ * ‖h‖ ≤ (R / ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hζ hh_pos.le
        _ = R := div_mul_cancel₀ R hh_pos.ne'
        _ ≤ 2 * R := by linarith
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 ρ) := fun ζ hζ ↦
      ((hdiff _ (hmem ζ hζ)).comp ζ ((differentiableWithinAt_const z₀).add
        (differentiableWithinAt_id.smul_const h)) (fun _ h ↦ hmem _ h))
    have hfps := hg_diff.hasFPowerSeriesOnBall hρ_pos
    have hfac := hfps.factorial_smul 1 k
    have hterm_eq : taylorTerm f z₀ k h = cauchyPowerSeries g 0 ρ k (fun _ ↦ 1) := by
      change (k.factorial : ℂ)⁻¹ • iteratedDeriv k g 0 = cauchyPowerSeries g 0 ρ k (fun _ ↦ 1)
      rw [iteratedDeriv_eq_iteratedFDeriv, ← hfac, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_smul]
    rw [hterm_eq]
    have hcauchy := norm_cauchyPowerSeries_le g 0 ρ k
    have hint : (∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 ρ θ)‖) ≤
        ∫ _ : ℝ in 0..2 * Real.pi, M :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hg_diff.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun θ ↦
          Metric.sphere_subset_closedBall
              (circleMap_mem_sphere 0 ρ.val_nonneg θ)).norm.intervalIntegrable
          _ _) intervalIntegrable_const fun θ _ ↦
        hbound _ (hmem _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 ρ.val_nonneg θ)))
    have hconst_int :
        (2 * Real.pi)⁻¹ * ∫ _ : ℝ in 0..2 * Real.pi, M = M := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        inv_mul_cancel_left₀ Real.two_pi_pos.ne']
    have hconst_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ _ : ℝ in 0..2 * Real.pi, M := by
      rw [hconst_int]; exact hM
    have hρ_val : (ρ : ℝ) = R / ‖h‖ := rfl
    calc ‖cauchyPowerSeries g 0 ρ k (fun _ ↦ 1)‖
        ≤ ‖cauchyPowerSeries g 0 ρ k‖ * ∏ _ : Fin k, ‖(1 : ℂ)‖ :=
          (cauchyPowerSeries g 0 ρ k).le_opNorm _
      _ = ‖cauchyPowerSeries g 0 ρ k‖ := by simp
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 ρ θ)‖) *
            |(ρ : ℝ)|⁻¹ ^ k := hcauchy
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ _ : ℝ in 0..2 * Real.pi, M) * (R / ‖h‖)⁻¹ ^ k := by
          rw [abs_of_pos (NNReal.coe_pos.2 hρ_pos), ← hρ_val]
          gcongr
      _ = M * (‖h‖ / R) ^ k := by rw [hconst_int, inv_div]

private lemma norm_polarTerm_le {f : E → F} {z₀ : E} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hdiff_ball : ∀ w ∈ Metric.ball z₀ (2 * R), DifferentiableAt ℂ f w)
    (hdiff_cl : DifferentiableOn ℂ f (Metric.closedBall z₀ (2 * R)))
    (hbound : ∀ w ∈ Metric.closedBall z₀ (2 * R), ‖f w‖ ≤ M) (k : ℕ) (v : Fin k → E) :
    ‖polarTerm f z₀ k v‖ ≤ M * (6 / R) ^ k * ∏ i : Fin k, ‖v i‖ := by
  let P := polarMultilinear (by positivity : (0 : ℝ) < 2 * R) hdiff_ball k
  by_cases h0 : ∃ i : Fin k, v i = 0
  · obtain ⟨i, hi⟩ := h0
    have hz : polarTerm f z₀ k v = 0 := P.map_coord_zero i hi
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg hM (pow_nonneg (by positivity) k))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  · push Not at h0
    have hnorm_pos (i : Fin k) : 0 < ‖v i‖ := norm_pos_iff.2 (h0 i)
    let u : Fin k → E := fun i ↦ ((‖v i‖⁻¹ : ℝ) : ℂ) • v i
    have hu_norm (i : Fin k) : ‖u i‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (hnorm_pos i).ne']
    have hv_eq : v = fun i ↦ ((‖v i‖ : ℝ) : ℂ) • u i := funext fun i ↦ by
      simp only [u, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hnorm_pos i).ne', Complex.ofReal_one, one_smul]
    have hscale : P v = (∏ i : Fin k, ((‖v i‖ : ℝ) : ℂ)) • P u := by
      conv_lhs => rw [hv_eq]
      exact P.map_smul_univ (fun i : Fin k ↦ ((‖v i‖ : ℝ) : ℂ)) u
    have hPu : ‖polarTerm f z₀ k u‖ ≤ M * (6 / R) ^ k := by
      have hterm (S : Finset (Fin k)) :
          ‖(-1 : ℂ) ^ (k - #S) • taylorTerm f z₀ k (∑ i ∈ S, u i)‖ ≤
            M * ((k : ℝ) / R) ^ k := by
        have hsum_u : ‖∑ i ∈ S, u i‖ ≤ (k : ℝ) := by
          calc ‖∑ i ∈ S, u i‖ ≤ ∑ i ∈ S, ‖u i‖ := norm_sum_le _ _
            _ = (#S : ℝ) := by
              rw [Finset.sum_congr rfl fun i _ ↦ hu_norm i, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ (k : ℝ) := by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
        rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact (norm_taylorTerm_le hR hM hdiff_cl hbound k _).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hsum_u hR.le) k) hM)
      have hsum_le :
          ‖∑ S : Finset (Fin k), (-1 : ℂ) ^ (k - #S) • taylorTerm f z₀ k (∑ i ∈ S, u i)‖ ≤
            (2 : ℝ) ^ k * (M * ((k : ℝ) / R) ^ k) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun S _ ↦ hterm S).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]))
      have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
      calc ‖polarTerm f z₀ k u‖
          = (k.factorial : ℝ)⁻¹ *
              ‖∑ S : Finset (Fin k), (-1 : ℂ) ^ (k - #S) • taylorTerm f z₀ k (∑ i ∈ S, u i)‖ := by
            simp [polarTerm, norm_smul]
        _ ≤ (k.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ k * (M * ((k : ℝ) / R) ^ k)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = M * ((2 : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) / R ^ k) := by
            rw [div_pow]; ring
        _ ≤ M * ((2 : ℝ) ^ k * (3 : ℝ) ^ k / R ^ k) := by
            have hk3 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (3 : ℝ) ^ k :=
              (div_le_iff₀ hfact_pos).2 (pow_self_le_three_pow_mul_factorial k)
            gcongr
        _ = M * (6 / R) ^ k := by
            rw [← mul_pow, ← div_pow]; norm_num
    change ‖P v‖ ≤ _
    rw [hscale, norm_smul, norm_prod]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hPu (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq
      (mul_comm _ _)

end CompleteHelpers

end Helpers

end BanachHolomorphic

/-! ### Part 2: Banach-space analyticity, regularity, and slice-derivative bridges -/

namespace DifferentiableOn

section Analyticity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : E → F} {s : Set E} {z₀ : E}

/-- **Holomorphicity implies analyticity on complex normed spaces**: if `f : E → F` is complex
differentiable on a neighborhood `s ∈ 𝓝 z₀` and `F` is complete, then `f` is analytic at `z₀`
(with no `[FiniteDimensional]` or `[CompleteSpace E]` assumptions on the domain `E`). -/
theorem analyticAt_of_completeSpace (hf : DifferentiableOn ℂ f s) (hs : s ∈ 𝓝 z₀) :
    AnalyticAt ℂ f z₀ := by
  have hcont : ContinuousAt f z₀ := hf.continuousOn.continuousAt hs
  have hbdd_nhds : {w : E | ‖f w‖ ≤ ‖f z₀‖ + 1} ∈ 𝓝 z₀ :=
    (hcont.norm.eventually (gt_mem_nhds (by linarith : ‖f z₀‖ < ‖f z₀‖ + 1))).mono
      fun _ hw ↦ hw.le
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hs hbdd_nhds)
  let R : ℝ := r / 2
  have hR_pos : 0 < R := half_pos hr_pos
  have h2R : 2 * R = r := by ring
  have hball_sub : Metric.closedBall z₀ (2 * R) ⊆ s := h2R ▸ hr_sub.trans Set.inter_subset_left
  have hbound : ∀ w ∈ Metric.closedBall z₀ (2 * R), ‖f w‖ ≤ ‖f z₀‖ + 1 := fun w hw ↦
    (hr_sub (h2R ▸ hw)).2
  let M : ℝ := ‖f z₀‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  have hdiff_cl : DifferentiableOn ℂ f (Metric.closedBall z₀ (2 * R)) := hf.mono hball_sub
  have hdiff_ball : ∀ w ∈ Metric.ball z₀ (2 * R), DifferentiableAt ℂ f w := fun w hw ↦
    (hdiff_cl.differentiableAt (Metric.closedBall_mem_nhds_of_mem hw))
  let A : FormalMultilinearSeries ℂ E F := fun k ↦
    MultilinearMap.mkContinuous (polarMultilinear (by positivity : (0 : ℝ) < 2 * R) hdiff_ball k)
      (M * (6 / R) ^ k)
      (norm_polarTerm_le hR_pos hM_nn hdiff_ball hdiff_cl hbound k)
  let r₆ : ℝ≥0 := ⟨R / 6, by positivity⟩
  have hr₆_real : 0 < (r₆ : ℝ) := div_pos hR_pos (by norm_num)
  have hr₆_pos : 0 < (r₆ : ℝ≥0∞) := ENNReal.coe_pos.2 (NNReal.coe_pos.1 hr₆_real)
  have hr₆_le : (r₆ : ℝ≥0∞) ≤ A.radius := by
    refine A.le_radius_of_bound M fun k ↦ ?_
    have hnormA : ‖A k‖ ≤ M * (6 / R) ^ k :=
      MultilinearMap.mkContinuous_norm_le _ (mul_nonneg hM_nn (pow_nonneg (by positivity) k)) _
    refine (mul_le_mul_of_nonneg_right hnormA (pow_nonneg r₆.val_nonneg k)).trans_eq ?_
    change M * (6 / R) ^ k * (R / 6) ^ k = M
    have h6R : (6 / R) * (R / 6) = 1 := by field_simp [hR_pos.ne']
    rw [mul_assoc, ← mul_pow, h6R, one_pow, mul_one]
  refine ⟨A, (r₆ : ℝ≥0∞), hr₆_le, hr₆_pos, fun {w} hw ↦ ?_⟩
  rw [mem_eball_zero_iff, eNorm_lt_coe] at hw
  have hw_lt : ‖w‖ < R / 6 := NNReal.coe_lt_coe.2 hw
  let g : ℂ → F := fun ζ ↦ f (z₀ + ζ • w)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 2) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ
    have hmem : z₀ + ζ • w ∈ Metric.ball z₀ (2 * R) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      nlinarith [norm_nonneg w]
    exact ((hdiff_ball _ hmem).comp ζ ((differentiableAt_const z₀).add
      (differentiableAt_id.smul_const w))).differentiableWithinAt
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simp
  have hsum_1d := Complex.hasSum_taylorSeries_on_ball hg_diff h1_ball
  simp only [sub_zero, one_pow, one_smul] at hsum_1d
  dsimp only [g] at hsum_1d
  rw [one_smul] at hsum_1d
  refine hsum_1d.congr_fun fun k ↦ ?_
  change polarTerm f z₀ k (fun _ ↦ w) =
    (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun ζ : ℂ ↦ f (z₀ + ζ • w)) 0
  exact polarTerm_diag (by positivity : (0 : ℝ) < 2 * R) hdiff_ball k w

/-- **Holomorphicity implies analyticity on open sets** in arbitrary complex normed spaces when
the codomain is complete. -/
theorem analyticOnNhd_of_completeSpace (hf : DifferentiableOn ℂ f s) (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s :=
  fun _ hz ↦ hf.analyticAt_of_completeSpace (hs.mem_nhds hz)

/-- A function on an open subset of a complex normed space that is complex differentiable with
values in a complex Banach space is `C^n` for every `n : WithTop ℕ∞` (including `n = ω`). -/
theorem contDiffOn_of_completeSpace {n : WithTop ℕ∞} (hf : DifferentiableOn ℂ f s)
    (hs : IsOpen s) : ContDiffOn ℂ n f s :=
  (hf.analyticOnNhd_of_completeSpace hs).contDiffOn_of_completeSpace

end Analyticity

section SliceAndBall

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Slice-to-Fréchet iterated derivative bridge at a point**: if `f` is complex differentiable on
an open set `s`, `z ∈ s`, and `w : E`, then the `k`-th 1D slice derivative along `ζ ↦ f (z + ζ • w)`
at `ζ = 0` equals `iteratedFDeriv ℂ k f z (fun _ ↦ w)`. -/
theorem iteratedDeriv_comp_smul_eq_iteratedFDeriv {f : E → F} {s : Set E} {z : E}
    (hf : DifferentiableOn ℂ f s) (hs : IsOpen s) (hz : z ∈ s) (w : E) (k : ℕ) :
    iteratedDeriv k (fun ζ : ℂ ↦ f (z + ζ • w)) 0 = iteratedFDeriv ℂ k f z (fun _ ↦ w) := by
  let U : Set E := (fun u : E ↦ z + u) ⁻¹' s
  have hU : IsOpen U := hs.preimage (continuous_const.add continuous_id)
  have h0U : (0 : E) ∈ U := by simpa [U] using hz
  have hf_cd : ContDiffOn ℂ ω f s := hf.contDiffOn_of_completeSpace hs
  have hg_cd : ContDiffOn ℂ ω (fun u : E ↦ f (z + u)) U :=
    hf_cd.comp (contDiffOn_const.add contDiffOn_id) (mapsTo_preimage _ _)
  let φ : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight w
  have hφ0 : φ 0 ∈ U := by simpa [φ] using h0U
  have hderiv := iteratedFDeriv_comp_clm_of_contDiffOn hU hg_cd φ hφ0 k
  have hcomp_eq : (fun ζ : ℂ ↦ f (z + ζ • w)) = (fun u : E ↦ f (z + u)) ∘ φ := by
    ext ζ; simp [φ]
  rw [hcomp_eq, iteratedDeriv_eq_iteratedFDeriv, hderiv,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [φ, iteratedFDeriv_comp_add_left]

/-- **Slice-to-Fréchet iterated derivative bridge on the open unit ball**: if `f` is complex
differentiable on `Metric.ball (0 : E) 1`, `w : E`, and `‖ζ‖ * ‖w‖ < 1`, then
`iteratedDeriv k (fun t : ℂ ↦ f (t • w)) ζ = iteratedFDeriv ℂ k f (ζ • w) (fun _ ↦ w)`. -/
theorem iteratedDeriv_smul_eq_iteratedFDeriv {f : E → F}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) 1)) (w : E) {ζ : ℂ}
    (hζ : ‖ζ‖ * ‖w‖ < 1) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ f (t • w)) ζ =
      iteratedFDeriv ℂ k f (ζ • w) (fun _ ↦ w) := by
  let φ : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight w
  have hf_cd : ContDiffOn ℂ ω f (Metric.ball (0 : E) 1) :=
    hf.contDiffOn_of_completeSpace Metric.isOpen_ball
  have hφζ : φ ζ ∈ Metric.ball (0 : E) 1 := by
    simpa [φ, mem_ball_zero_iff, norm_smul] using hζ
  have hderiv := iteratedFDeriv_comp_clm_of_contDiffOn Metric.isOpen_ball hf_cd φ hφζ k
  have hcomp_eq : (fun t : ℂ ↦ f (t • w)) = f ∘ φ := by ext t; simp [φ]
  rw [hcomp_eq, iteratedDeriv_eq_iteratedFDeriv, hderiv,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [φ]

/-- **Global open-unit-ball Taylor expansion** on arbitrary complex normed spaces: if `f : E → F` is
complex differentiable on `Metric.ball (0 : E) 1` and `F` is complete, then for every
`z ∈ Metric.ball (0 : E) 1`,
`HasSum (fun k ↦ (k! : ℂ)⁻¹ • iteratedFDeriv ℂ k f 0 (fun _ ↦ z)) (f z)`. -/
theorem hasSum_iteratedFDeriv_ball {f : E → F}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) 1)) {z : E}
    (hz : z ∈ Metric.ball (0 : E) 1) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k f 0 (fun _ ↦ z)) (f z) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [show f (0 : E) =
        (Nat.factorial 0 : ℂ)⁻¹ • iteratedFDeriv ℂ 0 f 0 (fun _ ↦ (0 : E)) by simp]
    refine hasSum_single 0 fun k hk ↦ ?_
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    rw [(iteratedFDeriv ℂ k f 0).map_coord_zero ⟨0, hk_pos⟩ rfl, smul_zero]
  · rw [mem_ball_zero_iff] at hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    let g : ℂ → F := fun ζ ↦ f (ζ • z)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) ‖z‖⁻¹) := fun ζ hζ ↦ by
      rw [mem_ball_zero_iff, inv_eq_one_div, lt_div_iff₀ hz_pos] at hζ
      have hmem : ζ • z ∈ Metric.ball (0 : E) 1 := by
        simpa [mem_ball_zero_iff, norm_smul] using hζ
      exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).comp ζ
        (differentiableAt_id.smul_const z)).differentiableWithinAt
    have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ‖z‖⁻¹ := by
      rw [mem_ball_zero_iff, norm_one, inv_eq_one_div, lt_div_iff₀ hz_pos, one_mul]
      exact hz
    have hsum_1d := Complex.hasSum_taylorSeries_on_ball hg_diff h1_ball
    simp only [sub_zero, one_pow, one_smul] at hsum_1d
    simpa only [g, one_smul] using hsum_1d.congr_fun fun k ↦ by
      rw [hf.iteratedDeriv_smul_eq_iteratedFDeriv z (by simp) k, zero_smul]

end SliceAndBall

end DifferentiableOn

/-! ### Part 3: Taylor homogeneous polynomials, vanishing order, and unit-ball rigidity -/

namespace Complex

section TaylorHomogPoly

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The `k`-th Taylor homogeneous polynomial `z ↦ (k!)⁻¹ • D^k f(0)(z, …, z)` of `f : E → F` at
`0`, bundled as a `PaperLib.ContinuousHomogeneousPoly ℂ k E F`. -/
def taylorHomogPoly (f : E → F) (k : ℕ) : PaperLib.ContinuousHomogeneousPoly ℂ k E F :=
  PaperLib.ContinuousHomogeneousPoly.ofMultilinear ((k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k f 0)

/-- Definitional formula for `Complex.taylorHomogPoly`. -/
theorem taylorHomogPoly_def (f : E → F) (k : ℕ) :
    taylorHomogPoly f k =
      PaperLib.ContinuousHomogeneousPoly.ofMultilinear
        ((k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k f 0) := by rfl

@[simp, grind =]
theorem taylorHomogPoly_apply (f : E → F) (k : ℕ) (z : E) :
    taylorHomogPoly f k z = (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k f 0 (fun _ ↦ z) := by
  simp [taylorHomogPoly]

/-- Homogeneity of degree `k` for `Complex.taylorHomogPoly`:
`taylorHomogPoly f k (c • z) = c ^ k • taylorHomogPoly f k z`. -/
theorem taylorHomogPoly_smul (f : E → F) (k : ℕ) (c : ℂ) (z : E) :
    taylorHomogPoly f k (c • z) = c ^ k • taylorHomogPoly f k z :=
  (taylorHomogPoly f k).map_smul c z

end TaylorHomogPoly

section ZeroOrder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- `Complex.HasZeroOrderAt f k` states that `f : E → F` has a zero of exact order `k` at `0`:
`D^j f(0) = 0` for all `j < k` and `D^k f(0) ≠ 0`. -/
def HasZeroOrderAt (f : E → F) (k : ℕ) : Prop :=
  (∀ j < k, iteratedFDeriv ℂ j f 0 = 0) ∧ iteratedFDeriv ℂ k f 0 ≠ 0

/-- Definitional characterization of `Complex.HasZeroOrderAt`. -/
theorem hasZeroOrderAt_def (f : E → F) (k : ℕ) :
    HasZeroOrderAt f k ↔
      (∀ j < k, iteratedFDeriv ℂ j f 0 = 0) ∧ iteratedFDeriv ℂ k f 0 ≠ 0 := by rfl

@[simp, grind =]
theorem hasZeroOrderAt_iff (f : E → F) (k : ℕ) :
    HasZeroOrderAt f k ↔
      (∀ j < k, iteratedFDeriv ℂ j f 0 = 0) ∧ iteratedFDeriv ℂ k f 0 ≠ 0 := by rfl

/-- Positive witness: on any nontrivial complex normed space `E`, `id : E → E` has a zero of order
`1` at `0`. -/
theorem hasZeroOrderAt_id_one [Nontrivial E] : HasZeroOrderAt (id : E → E) 1 := by
  refine ⟨fun j hj ↦ ?_, fun h1 ↦ ?_⟩
  · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    ext v
    simp
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have happ := DFunLike.congr_fun h1 (fun _ : Fin 1 ↦ x)
    rw [iteratedFDeriv_one_apply, fderiv_id, ContinuousLinearMap.coe_id', id_eq] at happ
    exact hx happ

/-- Negative witness: the zero map `0 : E → F` does not have finite zero order `k` at `0` for any
`k : ℕ`. -/
theorem not_hasZeroOrderAt_zero (k : ℕ) : ¬ HasZeroOrderAt (0 : E → F) k := by
  intro h
  exact h.2 (by simp)

/-- Witness of arbitrary vanishing order: for any nontrivial complex normed spaces `E` and `F` and
any `k : ℕ`, there exists an entire function `f : E → F` with `HasZeroOrderAt f k`. -/
theorem exists_hasZeroOrderAt_of_nontrivial [Nontrivial E] [Nontrivial F] (k : ℕ) :
    ∃ f : E → F, Differentiable ℂ f ∧ HasZeroOrderAt f k := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  obtain ⟨φ, -, hφx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.2 hx)
  let x' : E := (‖x‖ : ℂ)⁻¹ • x
  have hφx' : φ x' = 1 := by
    have hnx : (‖x‖ : ℂ) ≠ 0 := by simp [hx]
    rw [map_smul, hφx, smul_eq_mul]
    exact inv_mul_cancel₀ hnx
  let g : ℂ → F := fun ζ ↦ (ζ ^ k) • y
  have hg_cd : ContDiff ℂ ω g := ((contDiff_id.pow k).smul contDiff_const)
  let f : E → F := g ∘ φ
  refine ⟨f, ((differentiable_id.pow k).comp φ.differentiable).smul_const y, fun j hj ↦ ?_,
    fun hk ↦ ?_⟩
  · have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right (φ : E →L[ℂ] ℂ) hg_cd (0 : E)
      (le_top : (j : WithTop ℕ∞) ≤ ω)
    have hgj : iteratedFDeriv ℂ j g 0 = 0 := by
      apply ContinuousMultilinearMap.ext
      intro m
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
        show iteratedDeriv j g 0 = iteratedDeriv j (fun ζ : ℂ ↦ ζ ^ k) 0 • y from
          iteratedDeriv_smul_const (by fun_prop) y,
        iteratedDeriv_fun_pow_zero, ite_eq_right hj.ne, Nat.cast_zero, zero_smul, smul_zero,
        _root_.zero_apply]
    apply ContinuousMultilinearMap.ext
    intro v
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, hgj,
      _root_.zero_apply, _root_.zero_apply]
  · have happ := DFunLike.congr_fun hk (fun _ : Fin k ↦ x')
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right (φ : E →L[ℂ] ℂ) hg_cd (0 : E)
      (le_top : (k : WithTop ℕ∞) ≤ ω)
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply] at happ
    simp only [map_zero, hφx'] at happ
    rw [← iteratedDeriv_eq_iteratedFDeriv,
      show iteratedDeriv k g 0 = iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ k) 0 • y from
        iteratedDeriv_smul_const (by fun_prop) y,
      iteratedDeriv_fun_pow_zero] at happ
    simp only [↓reduceIte] at happ
    exact hy ((smul_eq_zero.1 happ).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)))

end ZeroOrder

section BallConstancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Maximum-modulus constancy on the open unit ball**: if `f : E → ℂ` is complex differentiable on
`Metric.ball (0 : E) 1` with `‖f z‖ ≤ 1` there and `‖f 0‖ = 1`, then `f z = f 0` for all
`z ∈ Metric.ball (0 : E) 1`. -/
theorem eq_const_of_norm_eq_one_on_ball {f : E → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) 1))
    (hbound : ∀ z ∈ Metric.ball (0 : E) 1, ‖f z‖ ≤ 1) (h0 : ‖f 0‖ = 1) :
    Set.EqOn f (Function.const E (f 0)) (Metric.ball (0 : E) 1) := by
  refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : E) 1).isPreconnected
    Metric.isOpen_ball hf (Metric.mem_ball_self zero_lt_one) fun z hz ↦ ?_
  exact (hbound z hz).trans_eq h0.symm

/-- If `f : E → ℂ` is complex differentiable on `Metric.ball (0 : E) 1` with `‖f z‖ ≤ 1` there and
`‖f 0‖ = 1`, then every higher iterated Fréchet derivative of `f` at `0` (`k ≠ 0`) vanishes. -/
theorem iteratedFDeriv_eq_zero_of_norm_zero_eq_one {f : E → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) 1))
    (hbound : ∀ z ∈ Metric.ball (0 : E) 1, ‖f z‖ ≤ 1) (h0 : ‖f 0‖ = 1)
    {k : ℕ} (hk : k ≠ 0) :
    iteratedFDeriv ℂ k f 0 = 0 := by
  have heq : f =ᶠ[𝓝 0] Function.const E (f 0) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one)
      (eq_const_of_norm_eq_one_on_ball hf hbound h0)
  rw [(heq.iteratedFDeriv ℂ k).eq_of_nhds]
  exact congrFun (iteratedFDeriv_const_of_ne hk (f 0)) 0

/-- Under the hypotheses of `Complex.iteratedFDeriv_eq_zero_of_norm_zero_eq_one`, every higher
Taylor homogeneous polynomial `Complex.taylorHomogPoly f k` (`k ≠ 0`) vanishes identically. -/
theorem taylorHomogPoly_eq_zero_of_norm_zero_eq_one {f : E → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) 1))
    (hbound : ∀ z ∈ Metric.ball (0 : E) 1, ‖f z‖ ≤ 1) (h0 : ‖f 0‖ = 1)
    {k : ℕ} (hk : k ≠ 0) :
    taylorHomogPoly f k = 0 := by
  ext z
  simp [iteratedFDeriv_eq_zero_of_norm_zero_eq_one hf hbound h0 hk]

end BallConstancy

end Complex

end

end
