module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

import PaperLib.Analysis.Calculus.EvenSmoothFactorization
import PaperLib.Analysis.Calculus.WhitneyEven.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.Hadamard.Convex
import TauCeti.Analysis.Calculus.Hadamard.HalfSpace
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat

/-!
# Smooth Root Factorizations, Signed Cube Roots, and Cubic Semigroup Remainders

This module develops one-dimensional real $C^\infty$ division, parity, root-diffeomorphism,
flat pullback, and formal-to-smooth Borel reduction tools under standard Lean axioms:

1. **Taylor vanishing factorization** (`ContDiff.divPowZero`,
   `ContDiff.divPowZero_contDiffAt`, `ContDiff.exists_contDiffAt_eq_pow_mul_zero`,
   `ContDiff.iteratedDeriv_eq_zero_of_eq_pow_mul`): dividing a smooth germ $f$ at $t_0$ whose
   first $k$ Taylor derivatives vanish by $(t - t_0)^k$ yields a smooth germ $g$ at $t_0$ with
   $g(t_0) = f^{(k)}(t_0) / k!$, and conversely such a factorization forces the first $k$
   derivatives to vanish and pins down $f^{(k)}(t_0) = k!\, g(t_0)$.
2. **One-dimensional Whitney even-odd decomposition and odd-order Taylor parity**
   (`ContDiff.exists_contDiffAt_even_odd_1d`, `ContDiff.iteratedDeriv_pow_mul_comp_pow_zero`,
   `ContDiff.even_odd_decomp_iteratedDeriv_odd`, `ContDiff.even_odd_decomp_deriv_one_three_five`,
   `ContDiff.even_odd_decomp_odd_derivs_zero_iff`, `ContDiff.even_odd_decomp_vanish_odd_order`):
   every smooth germ $g$ at $0$ decomposes locally as $\alpha(t^2) + t \beta(t^2)$ with smooth
   germs $\alpha, \beta$ at $0$, and $g^{(2m+1)}(0) = \frac{(2m+1)!}{m!}\,\beta^{(m)}(0)$
   (in particular $g'(0) = \beta(0)$, $g^{(3)}(0) = 6\beta'(0)$, $g^{(5)}(0) = 60\beta''(0)$).
3. **Local smooth square-root and cube-root diffeomorphisms**
   (`ContDiff.exists_localDiffeo_sq_factor`, `ContDiff.exists_localDiffeo_cube_factor`):
   any smooth germ at $t_0$ with nondegenerate Morse order~$2$ (respectively order~$3$) zero
   admits a local $C^\infty$ diffeomorphism $\varphi$ with $\varphi(t_0) = 0$ and
   $\varphi'(t_0) \neq 0$ such that $f = \sigma \varphi^2$ with $\sigma \in \{-1, 1\}$
   (respectively $f = \varphi^3$) near $t_0$.
4. **Signed cube root and flat $C^\infty$ pullback**
   (`ContDiff.signedCubeRoot`, `ContDiff.contDiffAt_comp_signedCubeRoot_of_flat`,
   `ContDiff.contDiffOn_comp_signedCubeRoot_of_flat`): the global homeomorphism
   $x \mapsto \mathrm{sgn}(x)\,|x|^{1/3}$ inverse to $u \mapsto u^3$, its $C^\infty$ regularity
   away from $0$, and $C^\infty$ smoothness (with flatness at $0$) of $x \mapsto v(x^{1/3})$
   whenever $v$ is smooth and flat at $0$.
5. **Borel cubic semigroup flat remainder reduction**
   (`ContDiff.exists_cubic_semigroup_flat_remainder`): for any $j \ge 4$ with $3 \nmid j$ and any
   smooth germ $Y$ at $0$ matching $w^j$ to order $2j - 2$ (the conductor of the numerical
   semigroup $\langle 3, j \rangle$), there exist global $C^\infty$ functions $A_0, A_1, A_2$
   with $A_0(0) = A_0'(0) = A_1(0) = 0$ such that
   $Y(w) - w^j - A_0(w^3) - Y(w) A_1(w^3) - Y(w)^2 A_2(w^3)$ is flat at $0$.
6. **Concrete evaluation and sharpness witnesses**
   (`ContDiff.divPowZero_two_mul_cos_zero`, `ContDiff.signedCubeRoot_eight`,
   `ContDiff.signedCubeRoot_neg_eight`, `ContDiff.not_differentiableAt_signedCubeRoot_zero`,
   `ContDiff.not_contDiffAt_one_signedCubeRoot_zero`): explicit evaluations and failure of $C^1$
   regularity of `signedCubeRoot` at $0$, demonstrating sharpness of the flatness hypothesis in
   `contDiffAt_comp_signedCubeRoot_of_flat`.

## References

* Nozomi Nakatsuyama, Masatomo Takahashi, *Bertrand Legendre curves in the unit tangent bundle
  over Euclidean plane*, arXiv:2604.07905 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace ContDiff

private lemma coe_nat_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

private lemma coe_nat_le_coe_enat {a b : ℕ} (h : a ≤ b) : (a : ℕ∞ω) ≤ (b : ℕ∞) :=
  mod_cast h

/-! ### 1. One-Dimensional Taylor Vanishing Factorization -/

/-- Quotient of `f : ℝ → ℝ` by `t ^ k` at the origin, extended across `t = 0` by the `k`-th
Taylor coefficient `iteratedDeriv k f 0 / k!`. -/
noncomputable def divPowZero (k : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then iteratedDeriv k f 0 / (k.factorial : ℝ) else f t / t ^ k

/-- Unapplied defining equation for `ContDiff.divPowZero`. -/
theorem divPowZero_def (k : ℕ) (f : ℝ → ℝ) :
    divPowZero k f =
      fun t ↦ if t = 0 then iteratedDeriv k f 0 / (k.factorial : ℝ) else f t / t ^ k := by
  ext t
  rw [divPowZero]

/-- At `t = 0`, `divPowZero k f` evaluates to `iteratedDeriv k f 0 / k!`. -/
@[simp, grind =]
theorem divPowZero_apply_zero (k : ℕ) (f : ℝ → ℝ) :
    divPowZero k f 0 = iteratedDeriv k f 0 / (k.factorial : ℝ) := by
  simp [divPowZero]

/-- Away from `t = 0`, `divPowZero k f t` is `f t / t ^ k`. -/
@[simp, grind =]
theorem divPowZero_apply_ne (k : ℕ) (f : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) :
    divPowZero k f t = f t / t ^ k := by
  simp [divPowZero, ht]

/-- Multiplying `divPowZero k f t` by `t ^ k` recovers `f t` everywhere when `k = 0` or
`f 0 = 0`. -/
theorem mul_divPowZero_eq {k : ℕ} {f : ℝ → ℝ} (h0 : k = 0 ∨ f 0 = 0) (t : ℝ) :
    t ^ k * divPowZero k f t = f t := by
  by_cases ht : t = 0
  · subst ht
    rcases h0 with rfl | hf0
    · simp
    · cases k <;> simp [hf0]
  · rw [divPowZero_apply_ne k f ht, mul_div_cancel₀ _ (pow_ne_zero k ht)]

/-- If `iteratedDeriv j f 0 = 0` for every `j < k`, then `t ^ k * divPowZero k f t = f t`
for all `t : ℝ`. -/
theorem mul_divPowZero_eq_of_iteratedDeriv_zero {k : ℕ} {f : ℝ → ℝ}
    (hz : ∀ j < k, iteratedDeriv j f 0 = 0) (t : ℝ) :
    t ^ k * divPowZero k f t = f t := by
  refine mul_divPowZero_eq ?_ t
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl rfl
  · exact Or.inr (by simpa using hz 0 hk)

private lemma taylor_factor_apply_zero {n : ℕ} {F : ℝ → ℝ} (t : ℝ) :
    TauCeti.taylorRemainderFactor n F 0 t (fun _ : Fin (n + 1) ↦ t - 0) =
      t ^ (n + 1) * TauCeti.taylorRemainderFactor n F 0 t (fun _ ↦ 1) := by
  have hfun : (fun _ : Fin (n + 1) ↦ t - (0 : ℝ)) = fun _ : Fin (n + 1) ↦ t • (1 : ℝ) := by
    ext; simp
  rw [hfun, ContinuousMultilinearMap.map_smul_univ]
  simp [smul_eq_mul]

/-- If `f : ℝ → ℝ` is `C^∞` at `0` and its derivatives of order `< k` vanish at `0`, then
`divPowZero k f` is `C^∞` at `0`. -/
theorem divPowZero_contDiffAt {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hz : ∀ j < k, iteratedDeriv j f 0 = 0) :
    ContDiffAt ℝ ∞ (divPowZero k f) 0 := by
  cases k with
  | zero =>
    have heq : divPowZero 0 f = f := by ext t; by_cases ht : t = 0 <;> simp [ht]
    rwa [heq]
  | succ n =>
    rw [contDiffAt_infty]
    intro m
    have hfm : ContDiffAt ℝ (m + (n + 1) : ℕ) f 0 := hf.of_le (coe_nat_le_infty _)
    obtain ⟨F, hF, _, hFeq⟩ :=
      hfm.exists_contDiff_eventuallyEq_of_finiteDimensional (m + (n + 1))
    have hF_deriv (j : ℕ) : iteratedDeriv j F 0 = iteratedDeriv j f 0 := hFeq.iteratedDeriv_eq j
    have hF_fd_zero {j : ℕ} (hj : j < n + 1) : iteratedFDeriv ℝ j F 0 = 0 := by
      rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hF_deriv j, hz j hj,
        norm_zero]
    let g : ℝ → ℝ := fun t ↦ TauCeti.taylorRemainderFactor n F 0 t (fun _ ↦ 1)
    have hg_cd : ContDiff ℝ (m : ℕ∞) g :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) ℝ (fun _ ↦ 1)).contDiff.comp
        (ContDiff.contDiff_taylorRemainderFactor (k := (m : ℕ∞)) (n := n)
          (by simpa [Nat.cast_add] using hF) 0)
    have hF_eq_pow (t : ℝ) : F t = t ^ (n + 1) * g t := by
      have hF_n1 : ContDiff ℝ (n + 1) F :=
        hF.of_le (by exact_mod_cast Nat.le_add_left (n + 1) m)
      have hsum := ContDiff.eq_sum_add_taylorRemainderFactor_apply (n := n) hF_n1 0 t
      have hvan : (∑ j ∈ Finset.range (n + 1),
          (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j F 0 (fun _ ↦ t - 0)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hF_fd_zero (Finset.mem_range.mp hj)]
      rw [hsum, hvan, zero_add, taylor_factor_apply_zero]
    have hg0 : g 0 = iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℝ) := by
      simp only [g, TauCeti.taylorRemainderFactor_self, smul_apply,
        ← iteratedDeriv_eq_iteratedFDeriv, hF_deriv (n + 1), smul_eq_mul, div_eq_inv_mul]
    have hev : divPowZero (n + 1) f =ᶠ[𝓝 0] g := by
      filter_upwards [hFeq] with t ht
      by_cases ht0 : t = 0
      · subst ht0; simp [hg0]
      · rw [divPowZero_apply_ne (n + 1) f ht0, ← ht, hF_eq_pow t,
          mul_div_cancel_left₀ _ (pow_ne_zero (n + 1) ht0)]
    exact hg_cd.contDiffAt.congr_of_eventuallyEq hev

/-- **One-dimensional Taylor vanishing factorization.** If `f : ℝ → ℝ` is `C^∞` at `t₀` and
`iteratedDeriv j f t₀ = 0` for all `j < k`, then there exists `g : ℝ → ℝ` smooth at `t₀` with
`g t₀ = iteratedDeriv k f t₀ / k!` and `f t = (t - t₀) ^ k * g t` for all `t : ℝ`. -/
theorem exists_contDiffAt_eq_pow_mul_zero {k : ℕ} {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (hz : ∀ j < k, iteratedDeriv j f t₀ = 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g t₀ ∧ g t₀ = iteratedDeriv k f t₀ / (k.factorial : ℝ) ∧
      ∀ t : ℝ, f t = (t - t₀) ^ k * g t := by
  let f₀ : ℝ → ℝ := fun s ↦ f (s + t₀)
  have hf₀ : ContDiffAt ℝ ∞ f₀ 0 :=
    ContDiffAt.comp (g := f) (f := fun s ↦ s + t₀) 0 (by simpa using hf)
      (contDiff_id.add contDiff_const).contDiffAt
  have hderiv₀ (j : ℕ) : iteratedDeriv j f₀ 0 = iteratedDeriv j f t₀ := by
    simpa [f₀] using congrFun (iteratedDeriv_comp_add_const j f t₀) 0
  have hz₀ : ∀ j < k, iteratedDeriv j f₀ 0 = 0 := fun j hj ↦ by rw [hderiv₀ j, hz j hj]
  let g : ℝ → ℝ := fun t ↦ divPowZero k f₀ (t - t₀)
  have hg_cd : ContDiffAt ℝ ∞ g t₀ :=
    ContDiffAt.comp (g := divPowZero k f₀) (f := fun t ↦ t - t₀) t₀
      (by simpa using divPowZero_contDiffAt hf₀ hz₀) (contDiff_id.sub contDiff_const).contDiffAt
  refine ⟨g, hg_cd, by simp [g, hderiv₀ k], fun t ↦ ?_⟩
  simpa [g, f₀] using (mul_divPowZero_eq_of_iteratedDeriv_zero hz₀ (t - t₀)).symm

/-- **Converse Taylor vanishing characterization.** If `f` agrees near `t₀` with
`(t - t₀) ^ k * g t` for a germ `g` smooth at `t₀`, then `iteratedDeriv j f t₀ = 0` for all
`j < k` and `iteratedDeriv k f t₀ = k! * g t₀`. -/
theorem iteratedDeriv_eq_zero_of_eq_pow_mul {k : ℕ} {f g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContDiffAt ℝ ∞ g t₀) (hfg : ∀ᶠ t in 𝓝 t₀, f t = (t - t₀) ^ k * g t) :
    (∀ j < k, iteratedDeriv j f t₀ = 0) ∧ iteratedDeriv k f t₀ = (k.factorial : ℝ) * g t₀ := by
  have hev : f =ᶠ[𝓝 t₀] fun t ↦ (t - t₀) ^ k * g t := hfg
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [hev.iteratedDeriv_eq j]
    let h : ℝ → ℝ := fun t ↦ (t - t₀) ^ (k - j) * g t
    have hh : ContDiffAt ℝ j h t₀ :=
      (((contDiff_id.sub contDiff_const).pow (k - j)).contDiffAt.of_le (coe_nat_le_infty j)).mul
        (hg.of_le (coe_nat_le_infty j))
    have hfun : (fun t ↦ (t - t₀) ^ k * g t) = fun t ↦ (t - t₀) ^ j • h t := by
      ext t; simp only [h, smul_eq_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le]
    rw [hfun, TauCeti.iteratedDeriv_pow_sub_smul_self hh]
    have hkj : k - j ≠ 0 := by omega
    simp [h, zero_pow hkj]
  · rw [hev.iteratedDeriv_eq k]
    simpa [smul_eq_mul, Nat.cast_smul_eq_nsmul] using
      TauCeti.iteratedDeriv_pow_sub_smul_self (n := k) (a := t₀) (hg.of_le (coe_nat_le_infty k))

/-! ### 2. One-Dimensional Whitney Even-Odd Decomposition and Parity of Derivatives -/

/-- **One-dimensional Whitney even-odd smooth decomposition.** Every smooth germ `g : ℝ → ℝ` at
`0` admits smooth germs `α, β : ℝ → ℝ` at `0` such that `g t = α (t ^ 2) + t * β (t ^ 2)` in a
neighborhood of `0`. -/
theorem exists_contDiffAt_even_odd_1d {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0) :
    ∃ α β : ℝ → ℝ, ContDiffAt ℝ ∞ α 0 ∧ ContDiffAt ℝ ∞ β 0 ∧
      ∀ᶠ t in 𝓝 0, g t = α (t ^ 2) + t * β (t ^ 2) := by
  have hG : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ g p.1) (0, 0) :=
    hg.comp (0, 0) contDiff_fst.contDiffAt
  obtain ⟨α₂, β₂, hα₂, hβ₂, heq⟩ := exists_contDiffAt_even_odd_decomp hG
  have hinj : ContDiff ℝ ∞ (fun s : ℝ ↦ (s, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
  refine ⟨fun s ↦ α₂ (s, 0), fun s ↦ β₂ (s, 0),
    ContDiffAt.comp (g := α₂) (f := fun s : ℝ ↦ (s, (0 : ℝ))) 0 hα₂ hinj.contDiffAt,
    ContDiffAt.comp (g := β₂) (f := fun s : ℝ ↦ (s, (0 : ℝ))) 0 hβ₂ hinj.contDiffAt, ?_⟩
  filter_upwards [(hinj.continuous.tendsto 0).eventually heq] with t ht
  simpa using ht

private lemma iteratedDeriv_linear_comb_zero {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → ℝ → ℝ) (n : ℕ) (hg : ∀ i ∈ s, ContDiffAt ℝ n (g i) 0) :
    iteratedDeriv n (fun t ↦ ∑ i ∈ s, c i * g i t) 0 =
      ∑ i ∈ s, c i * iteratedDeriv n (g i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_cd : ContDiffAt ℝ n (fun t ↦ c a * g a t) 0 :=
      contDiffAt_const.mul (hg a (Finset.mem_insert_self a s))
    have hs_cd : ContDiffAt ℝ n (fun t ↦ ∑ i ∈ s, c i * g i t) 0 :=
      ContDiffAt.sum fun i hi ↦ contDiffAt_const.mul (hg i (Finset.mem_insert_of_mem hi))
    have hfun : (fun t ↦ ∑ i ∈ insert a s, c i * g i t) =
        fun t ↦ c a * g a t + ∑ i ∈ s, c i * g i t := by ext t; exact Finset.sum_insert ha
    rw [hfun, iteratedDeriv_fun_add ha_cd hs_cd, iteratedDeriv_const_mul_field,
      Finset.sum_insert ha, ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-- **Iterated derivative of `t ↦ t ^ m * h (t ^ q)` at `0`.** For any `q ≥ 1` and smooth germ `h`
at `0`, the `n`-th derivative at `0` vanishes unless `m ≤ n` and `q ∣ (n - m)`, in which case it
equals `(n! / ((n - m) / q)!) * iteratedDeriv ((n - m) / q) h 0`. -/
theorem iteratedDeriv_pow_mul_comp_pow_zero {q : ℕ} (hq : 1 ≤ q) (n m : ℕ) {h : ℝ → ℝ}
    (hh : ContDiffAt ℝ ∞ h 0) :
    iteratedDeriv n (fun t ↦ t ^ m * h (t ^ q)) 0 =
      if m ≤ n ∧ q ∣ n - m then
        ((n.factorial : ℝ) / (((n - m) / q).factorial : ℝ)) * iteratedDeriv ((n - m) / q) h 0
      else 0 := by
  obtain ⟨H, hH, _, hHeq⟩ :=
    (hh.of_le (coe_nat_le_infty (n + (n + 1)))).exists_contDiff_eventuallyEq_of_finiteDimensional
      (n + (n + 1))
  have hH_deriv (k : ℕ) : iteratedDeriv k H 0 = iteratedDeriv k h 0 := hHeq.iteratedDeriv_eq k
  let R : ℝ → ℝ := fun s ↦ TauCeti.taylorRemainderFactor n H 0 s (fun _ ↦ 1)
  have hR_cd : ContDiff ℝ (n : ℕ∞) R :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) ℝ (fun _ ↦ 1)).contDiff.comp
      (ContDiff.contDiff_taylorRemainderFactor (k := (n : ℕ∞)) (n := n)
        (by simpa [Nat.cast_add] using hH) 0)
  have hH_exp (s : ℝ) :
      H s = (∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * iteratedDeriv k h 0) * s ^ k) +
        s ^ (n + 1) * R s := by
    have hH_n1 : ContDiff ℝ (n + 1) H :=
      hH.of_le (by exact_mod_cast Nat.le_add_left (n + 1) n)
    rw [ContDiff.eq_sum_add_taylorRemainderFactor_apply (n := n) hH_n1 0 s,
      taylor_factor_apply_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsk : (fun _ : Fin k ↦ s - (0 : ℝ)) = fun _ : Fin k ↦ s • (1 : ℝ) := by ext; simp
    rw [hsk, ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv,
      hH_deriv k]
    simp [smul_eq_mul, mul_comm, mul_left_comm]
  have htend : Tendsto (fun t : ℝ ↦ t ^ q) (𝓝 0) (𝓝 0) := by
    have hq0 : q ≠ 0 := by omega
    simpa [zero_pow hq0] using (continuous_pow q).tendsto (0 : ℝ)
  let poly : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (n + 1),
    ((k.factorial : ℝ)⁻¹ * iteratedDeriv k h 0) * t ^ (m + q * k)
  let rem : ℝ → ℝ := fun t ↦ t ^ (m + q * (n + 1)) * R (t ^ q)
  have hev : (fun t ↦ t ^ m * h (t ^ q)) =ᶠ[𝓝 0] fun t ↦ poly t + rem t := by
    filter_upwards [htend.eventually hHeq] with t ht
    have hht : h (t ^ q) = H (t ^ q) := ht.symm
    rw [hht, hH_exp (t ^ q), mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, mul_left_comm (t ^ m), ← pow_add]
    · simp only [rem, ← pow_mul, ← mul_assoc, ← pow_add]
  have hpoly_cd : ContDiffAt ℝ n poly 0 :=
    ContDiffAt.sum fun k _ ↦
      contDiffAt_const.mul ((contDiffAt_id.pow (m + q * k)))
  have hR_comp : ContDiffAt ℝ n (fun t ↦ R (t ^ q)) 0 :=
    (hR_cd.comp (contDiff_id.pow q)).contDiffAt
  have hrem_cd : ContDiffAt ℝ n rem 0 := (contDiffAt_id.pow _).mul hR_comp
  have hrem_zero : iteratedDeriv n rem 0 = 0 := by
    have hexp : n < m + q * (n + 1) := by nlinarith
    let U : ℝ → ℝ := fun t ↦ t ^ (m + q * (n + 1) - n) * R (t ^ q)
    have hU : ContDiffAt ℝ n U 0 := (contDiffAt_id.pow _).mul hR_comp
    have hrem_eq : rem = fun t ↦ (t - 0) ^ n • U t := by
      ext t; simp only [rem, U, sub_zero, smul_eq_mul, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le hexp.le]
    rw [hrem_eq, TauCeti.iteratedDeriv_pow_sub_smul_self hU]
    have hpos : m + q * (n + 1) - n ≠ 0 := by omega
    simp [U, zero_pow hpos]
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_fun_add hpoly_cd hrem_cd, hrem_zero, add_zero,
    iteratedDeriv_linear_comb_zero (Finset.range (n + 1))
      (fun k ↦ (k.factorial : ℝ)⁻¹ * iteratedDeriv k h 0) (fun k t ↦ t ^ (m + q * k)) n
      (fun k _ ↦ contDiffAt_id.pow _)]
  by_cases hcond : m ≤ n ∧ q ∣ n - m
  · rcases hcond with ⟨hmn, k₀, hk₀⟩
    have hdeg : m + q * k₀ = n := by omega
    have hk₀_eq : (n - m) / q = k₀ := by rw [hk₀, Nat.mul_div_cancel_left _ hq]
    have hk₀_mem : k₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by nlinarith)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmn, k₀, hk₀⟩ h, hk₀_eq, Finset.sum_eq_single k₀]
    · rw [hdeg, iteratedDeriv_fun_pow_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      ring
    · intro k _ hne
      have hdeg' : n ≠ m + q * k := fun heq ↦ hne (by nlinarith)
      rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hdeg']
      simp
    · exact fun habs ↦ absurd hk₀_mem habs
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hdeg : n ≠ m + q * k := fun heq ↦ hcond ⟨by omega, k, by omega⟩
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
    simp

/-- All odd-order derivatives at `0` of an even pullback `t ↦ h (t ^ 2)` vanish. -/
theorem iteratedDeriv_odd_comp_sq_zero {h : ℝ → ℝ} (hh : ContDiffAt ℝ ∞ h 0) (m : ℕ) :
    iteratedDeriv (2 * m + 1) (fun t ↦ h (t ^ 2)) 0 = 0 := by
  simpa using (iteratedDeriv_pow_mul_comp_pow_zero (by decide : 1 ≤ 2) (2 * m + 1) 0 hh).trans
    (ite_eq_right_iff.mpr fun ⟨_, _, hr⟩ ↦ by omega)

/-- All even-order derivatives at `0` of an odd pullback `t ↦ t * h (t ^ 2)` vanish. -/
theorem iteratedDeriv_even_mul_comp_sq_zero {h : ℝ → ℝ} (hh : ContDiffAt ℝ ∞ h 0) (m : ℕ) :
    iteratedDeriv (2 * m) (fun t ↦ t * h (t ^ 2)) 0 = 0 := by
  simpa using (iteratedDeriv_pow_mul_comp_pow_zero (by decide : 1 ≤ 2) (2 * m) 1 hh).trans
    (ite_eq_right_iff.mpr fun ⟨_, _, hr⟩ ↦ by omega)

/-- Exact odd-order derivative at `0` of `t ↦ t * h (t ^ 2)`:
`iteratedDeriv (2 * m + 1) (fun t ↦ t * h (t ^ 2)) 0 = ((2 * m + 1)! / m!) * h^(m)(0)`. -/
theorem iteratedDeriv_odd_mul_comp_sq_zero {h : ℝ → ℝ} (hh : ContDiffAt ℝ ∞ h 0) (m : ℕ) :
    iteratedDeriv (2 * m + 1) (fun t ↦ t * h (t ^ 2)) 0 =
      (((2 * m + 1).factorial : ℝ) / (m.factorial : ℝ)) * iteratedDeriv m h 0 := by
  have h := iteratedDeriv_pow_mul_comp_pow_zero (by decide : 1 ≤ 2) (2 * m + 1) 1 hh
  have hcond : 1 ≤ 2 * m + 1 ∧ 2 ∣ (2 * m + 1) - 1 := ⟨by omega, m, by omega⟩
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  simpa [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn, hdiv] using h

/-- In a one-dimensional Whitney decomposition `g t = α (t ^ 2) + t * β (t ^ 2)` near `0`,
the `(2 * m + 1)`-st derivative of `g` at `0` equals `((2 * m + 1)! / m!) * β^(m)(0)`. -/
theorem even_odd_decomp_iteratedDeriv_odd {g α β : ℝ → ℝ}
    (hα : ContDiffAt ℝ ∞ α 0) (hβ : ContDiffAt ℝ ∞ β 0)
    (hdecomp : ∀ᶠ t in 𝓝 0, g t = α (t ^ 2) + t * β (t ^ 2)) (m : ℕ) :
    iteratedDeriv (2 * m + 1) g 0 =
      (((2 * m + 1).factorial : ℝ) / (m.factorial : ℝ)) * iteratedDeriv m β 0 := by
  have hev : g =ᶠ[𝓝 0] fun t ↦ α (t ^ 2) + t * β (t ^ 2) := hdecomp
  have hα_sq : ContDiffAt ℝ ∞ (fun t ↦ α (t ^ 2)) 0 :=
    ContDiffAt.comp (g := α) (f := fun t : ℝ ↦ t ^ 2) 0 (by simpa using hα)
      (contDiff_id.pow 2).contDiffAt
  have hβ_sq : ContDiffAt ℝ ∞ (fun t ↦ t * β (t ^ 2)) 0 :=
    contDiffAt_id.mul (ContDiffAt.comp (g := β) (f := fun t : ℝ ↦ t ^ 2) 0 (by simpa using hβ)
      (contDiff_id.pow 2).contDiffAt)
  rw [hev.iteratedDeriv_eq (2 * m + 1),
    iteratedDeriv_fun_add (hα_sq.of_le (coe_nat_le_infty _)) (hβ_sq.of_le (coe_nat_le_infty _)),
    iteratedDeriv_odd_comp_sq_zero hα m, zero_add, iteratedDeriv_odd_mul_comp_sq_zero hβ m]

/-- Explicit low-order odd derivative formulas (`1`, `3`, `5`) for a one-dimensional Whitney
even-odd decomposition `g t = α (t ^ 2) + t * β (t ^ 2)` near `0`:
`g'(0) = β 0`, `g'''(0) = 6 * β'(0)`, and `g^(5)(0) = 60 * β''(0)`. -/
theorem even_odd_decomp_deriv_one_three_five {g α β : ℝ → ℝ}
    (hα : ContDiffAt ℝ ∞ α 0) (hβ : ContDiffAt ℝ ∞ β 0)
    (hdecomp : ∀ᶠ t in 𝓝 0, g t = α (t ^ 2) + t * β (t ^ 2)) :
    iteratedDeriv 1 g 0 = β 0 ∧
      iteratedDeriv 3 g 0 = 6 * deriv β 0 ∧
      iteratedDeriv 5 g 0 = 60 * deriv (deriv β) 0 := by
  refine ⟨by simpa using even_odd_decomp_iteratedDeriv_odd hα hβ hdecomp 0, ?_, ?_⟩
  · have h3 := even_odd_decomp_iteratedDeriv_odd hα hβ hdecomp 1
    norm_num [Nat.factorial, iteratedDeriv_one] at h3 ⊢
    exact h3
  · have h5 := even_odd_decomp_iteratedDeriv_odd hα hβ hdecomp 2
    have hd2 : iteratedDeriv 2 β 0 = deriv (deriv β) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    norm_num [Nat.factorial, hd2] at h5 ⊢
    exact h5

/-- In a Whitney decomposition `g t = α (t ^ 2) + t * β (t ^ 2)` near `0`, the `(2 * m + 1)`-st
derivative of `g` at `0` vanishes if and only if the `m`-th derivative of `β` at `0` vanishes. -/
theorem even_odd_decomp_odd_derivs_zero_iff {g α β : ℝ → ℝ}
    (hα : ContDiffAt ℝ ∞ α 0) (hβ : ContDiffAt ℝ ∞ β 0)
    (hdecomp : ∀ᶠ t in 𝓝 0, g t = α (t ^ 2) + t * β (t ^ 2)) (m : ℕ) :
    iteratedDeriv (2 * m + 1) g 0 = 0 ↔ iteratedDeriv m β 0 = 0 := by
  rw [even_odd_decomp_iteratedDeriv_odd hα hβ hdecomp m, mul_eq_zero]
  have hfac : (((2 * m + 1).factorial : ℝ) / (m.factorial : ℝ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  simp [hfac]

/-- Order-by-order correspondence between vanishing (and first nonvanishing) odd derivatives of
`g` at `0` and Taylor derivatives of `β` at `0` in `g t = α (t ^ 2) + t * β (t ^ 2)`. -/
theorem even_odd_decomp_vanish_odd_order {g α β : ℝ → ℝ}
    (hα : ContDiffAt ℝ ∞ α 0) (hβ : ContDiffAt ℝ ∞ β 0)
    (hdecomp : ∀ᶠ t in 𝓝 0, g t = α (t ^ 2) + t * β (t ^ 2)) (m : ℕ) :
    ((∀ j < m, iteratedDeriv (2 * j + 1) g 0 = 0) ↔ (∀ j < m, iteratedDeriv j β 0 = 0)) ∧
      (iteratedDeriv (2 * m + 1) g 0 ≠ 0 ↔ iteratedDeriv m β 0 ≠ 0) :=
  ⟨⟨fun h j hj ↦ (even_odd_decomp_odd_derivs_zero_iff hα hβ hdecomp j).mp (h j hj),
    fun h j hj ↦ (even_odd_decomp_odd_derivs_zero_iff hα hβ hdecomp j).mpr (h j hj)⟩,
   not_congr (even_odd_decomp_odd_derivs_zero_iff hα hβ hdecomp m)⟩

/-! ### 3. Local One-Dimensional Smooth Root Diffeomorphisms -/

private lemma exists_openPartialHomeomorph_of_contDiffAt_zero {ψ : ℝ → ℝ} {t₀ c : ℝ}
    (hψ : ContDiffAt ℝ ∞ ψ t₀) (hψ0 : ψ t₀ = 0) (hderiv : HasDerivAt ψ c t₀) (hc : c ≠ 0) :
    ∃ φ : OpenPartialHomeomorph ℝ ℝ,
      (φ : ℝ → ℝ) = ψ ∧ t₀ ∈ φ.source ∧ φ t₀ = 0 ∧
      ContDiffAt ℝ ∞ φ t₀ ∧ ContDiffAt ℝ ∞ φ.symm 0 ∧ deriv φ t₀ ≠ 0 ∧
      (∀ᶠ u in 𝓝 0, φ (φ.symm u) = u) ∧ ContinuousAt φ.symm 0 ∧ φ.symm 0 = t₀ := by
  let e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofContinuousLinearMap
      (c • ContinuousLinearMap.id ℝ ℝ) (c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.ext fun x ↦ by
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        field_simp [hc])
      (ContinuousLinearMap.ext fun x ↦ by
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        field_simp [hc])
  have hfderiv : HasFDerivAt ψ (e : ℝ →L[ℝ] ℝ) t₀ :=
    hderiv.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp [e, mul_comm])
  have hstrict : HasStrictFDerivAt ψ (e : ℝ →L[ℝ] ℝ) t₀ :=
    hψ.hasStrictFDerivAt hfderiv (by simp)
  let φ : OpenPartialHomeomorph ℝ ℝ := hstrict.toOpenPartialHomeomorph ψ
  have hcoe : (φ : ℝ → ℝ) = ψ := rfl
  have hmem : t₀ ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hφ0 : φ t₀ = 0 := by rw [hcoe, hψ0]
  have h0_tgt : (0 : ℝ) ∈ φ.target := hφ0 ▸ φ.map_source hmem
  have hsymm0 : φ.symm 0 = t₀ := by simpa [hφ0] using φ.left_inv hmem
  have hsymm_cd : ContDiffAt ℝ ∞ φ.symm 0 :=
    hstrict.contDiffAt_toOpenPartialHomeomorph_symm h0_tgt (by rw [hsymm0]; exact hψ)
  refine ⟨φ, hcoe, hmem, hφ0, hcoe ▸ hψ, hsymm_cd, ?_, ?_, φ.continuousAt_symm h0_tgt, hsymm0⟩
  · rw [hcoe, hderiv.deriv]; exact hc
  · filter_upwards [φ.open_target.mem_nhds h0_tgt] with u hu
    exact φ.right_inv hu

/-- **Local smooth square-root diffeomorphism (1D Morse lemma).** If `f : ℝ → ℝ` is `C^∞` at
`t₀` with `f t₀ = 0`, `f'(t₀) = 0`, and `f''(t₀) ≠ 0`, then there exist a local homeomorphism
`φ : OpenPartialHomeomorph ℝ ℝ` smooth with smooth inverse around `t₀ ↦ 0` and a sign
`σ ∈ {-1, 1}` such that `f t = σ * (φ t) ^ 2` near `t₀` and `f (φ.symm u) = σ * u ^ 2` near
`0`. -/
theorem exists_localDiffeo_sq_factor {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (h0 : f t₀ = 0)
    (h1 : iteratedDeriv 1 f t₀ = 0) (h2 : iteratedDeriv 2 f t₀ ≠ 0) :
    ∃ (φ : OpenPartialHomeomorph ℝ ℝ) (σ : ℝ),
      t₀ ∈ φ.source ∧ φ t₀ = 0 ∧ ContDiffAt ℝ ∞ φ t₀ ∧ ContDiffAt ℝ ∞ φ.symm 0 ∧
      deriv φ t₀ ≠ 0 ∧ σ ∈ ({-1, 1} : Set ℝ) ∧
      (∀ᶠ t in 𝓝 t₀, f t = σ * (φ t) ^ 2) ∧
      (∀ᶠ u in 𝓝 0, f (φ.symm u) = σ * u ^ 2) := by
  have hz : ∀ j < 2, iteratedDeriv j f t₀ = 0 := fun j hj ↦ by
    interval_cases j
    · simpa using h0
    · exact h1
  obtain ⟨g, hg_cd, hg0, hfg⟩ := exists_contDiffAt_eq_pow_mul_zero hf hz
  have hg_ne : g t₀ ≠ 0 := by rw [hg0]; exact div_ne_zero h2 (by norm_num)
  let σ : ℝ := if 0 < g t₀ then 1 else -1
  have hσ_mem : σ ∈ ({-1, 1} : Set ℝ) := by by_cases hpos : 0 < g t₀ <;> simp [σ, hpos]
  have hσ_sq : σ * σ = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσg_pos : 0 < σ * g t₀ := by
    dsimp only [σ]
    split_ifs with hpos
    · linarith
    · have hlt : g t₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hg_ne
      linarith
  let r : ℝ → ℝ := fun t ↦ (σ * g t) ^ (1 / 2 : ℝ)
  have hr_cd : ContDiffAt ℝ ∞ r t₀ :=
    ContDiffAt.comp (g := fun y : ℝ ↦ y ^ (1 / 2 : ℝ)) (f := fun t ↦ σ * g t) t₀
      (Real.contDiffAt_rpow_const_of_ne hσg_pos.ne') (contDiffAt_const.mul hg_cd)
  let ψ : ℝ → ℝ := fun t ↦ (t - t₀) * r t
  have hψ_cd : ContDiffAt ℝ ∞ ψ t₀ := (contDiffAt_id.sub contDiffAt_const).mul hr_cd
  have hr0_pos : 0 < r t₀ := Real.rpow_pos_of_pos hσg_pos (1 / 2 : ℝ)
  have hψ_deriv : HasDerivAt ψ (r t₀) t₀ := by
    simpa [ψ, Pi.mul_def] using ((hasDerivAt_id' t₀).sub_const t₀).mul
      ((hr_cd.differentiableAt (by simp)).hasDerivAt)
  obtain ⟨φ, hcoe, hmem, hφ0, hφ_cd, hsymm_cd, hφ_d, hrinv, hsymm_cont, hsymm0⟩ :=
    exists_openPartialHomeomorph_of_contDiffAt_zero hψ_cd (by simp [ψ]) hψ_deriv hr0_pos.ne'
  have hev_sq : ∀ᶠ t in 𝓝 t₀, f t = σ * (φ t) ^ 2 := by
    filter_upwards [(continuousAt_const.mul hg_cd.continuousAt).eventually
      (lt_mem_nhds hσg_pos)] with t ht
    have ht' : 0 ≤ σ * g t := le_of_lt ht
    have hr_sq : r t ^ 2 = σ * g t := by
      simp only [r, ← Real.sqrt_eq_rpow]; exact Real.sq_sqrt ht'
    have hgt : g t = σ * (σ * g t) := by rw [← mul_assoc, hσ_sq, one_mul]
    rw [hcoe]
    calc f t = (t - t₀) ^ 2 * g t := hfg t
      _ = (t - t₀) ^ 2 * (σ * r t ^ 2) := by rw [hr_sq, ← hgt]
      _ = σ * (ψ t) ^ 2 := by simp only [ψ, mul_pow]; ring
  refine ⟨φ, σ, hmem, hφ0, hφ_cd, hsymm_cd, hφ_d, hσ_mem, hev_sq, ?_⟩
  have htend : Tendsto φ.symm (𝓝 0) (𝓝 t₀) := hsymm0 ▸ hsymm_cont.tendsto
  filter_upwards [htend.eventually hev_sq, hrinv] with u hu1 hu2
  rwa [hu2] at hu1

/-- **Local smooth cube-root diffeomorphism.** If `f : ℝ → ℝ` is `C^∞` at `t₀` with
`f t₀ = f'(t₀) = f''(t₀) = 0` and `f'''(t₀) ≠ 0`, then there exists a local homeomorphism
`φ : OpenPartialHomeomorph ℝ ℝ` smooth with smooth inverse around `t₀ ↦ 0` such that
`f t = (φ t) ^ 3` near `t₀` and `f (φ.symm u) = u ^ 3` near `0`. -/
theorem exists_localDiffeo_cube_factor {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (h0 : f t₀ = 0)
    (h1 : iteratedDeriv 1 f t₀ = 0) (h2 : iteratedDeriv 2 f t₀ = 0)
    (h3 : iteratedDeriv 3 f t₀ ≠ 0) :
    ∃ φ : OpenPartialHomeomorph ℝ ℝ,
      t₀ ∈ φ.source ∧ φ t₀ = 0 ∧ ContDiffAt ℝ ∞ φ t₀ ∧ ContDiffAt ℝ ∞ φ.symm 0 ∧
      deriv φ t₀ ≠ 0 ∧
      (∀ᶠ t in 𝓝 t₀, f t = (φ t) ^ 3) ∧
      (∀ᶠ u in 𝓝 0, f (φ.symm u) = u ^ 3) := by
  have hz : ∀ j < 3, iteratedDeriv j f t₀ = 0 := fun j hj ↦ by
    interval_cases j
    · simpa using h0
    · exact h1
    · exact h2
  obtain ⟨g, hg_cd, hg0, hfg⟩ := exists_contDiffAt_eq_pow_mul_zero hf hz
  have hg_ne : g t₀ ≠ 0 := by rw [hg0]; exact div_ne_zero h3 (by norm_num [Nat.factorial])
  let σ : ℝ := if 0 < g t₀ then 1 else -1
  have hσ_cube : σ ^ 3 = σ := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_sq : σ * σ = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσg_pos : 0 < σ * g t₀ := by
    dsimp only [σ]
    split_ifs with hpos
    · linarith
    · have hlt : g t₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hg_ne
      linarith
  let r : ℝ → ℝ := fun t ↦ σ * (σ * g t) ^ (1 / 3 : ℝ)
  have hr_cd : ContDiffAt ℝ ∞ r t₀ :=
    contDiffAt_const.mul (ContDiffAt.comp (g := fun y : ℝ ↦ y ^ (1 / 3 : ℝ))
      (f := fun t ↦ σ * g t) t₀ (Real.contDiffAt_rpow_const_of_ne hσg_pos.ne')
      (contDiffAt_const.mul hg_cd))
  let ψ : ℝ → ℝ := fun t ↦ (t - t₀) * r t
  have hψ_cd : ContDiffAt ℝ ∞ ψ t₀ := (contDiffAt_id.sub contDiffAt_const).mul hr_cd
  have hr0_ne : r t₀ ≠ 0 := by
    have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
    exact mul_ne_zero hσ_ne (Real.rpow_pos_of_pos hσg_pos (1 / 3 : ℝ)).ne'
  have hψ_deriv : HasDerivAt ψ (r t₀) t₀ := by
    simpa [ψ, Pi.mul_def] using ((hasDerivAt_id' t₀).sub_const t₀).mul
      ((hr_cd.differentiableAt (by simp)).hasDerivAt)
  obtain ⟨φ, hcoe, hmem, hφ0, hφ_cd, hsymm_cd, hφ_d, hrinv, hsymm_cont, hsymm0⟩ :=
    exists_openPartialHomeomorph_of_contDiffAt_zero hψ_cd (by simp [ψ]) hψ_deriv hr0_ne
  have hev_cube : ∀ᶠ t in 𝓝 t₀, f t = (φ t) ^ 3 := by
    filter_upwards [(continuousAt_const.mul hg_cd.continuousAt).eventually
      (lt_mem_nhds hσg_pos)] with t ht
    have ht' : 0 ≤ σ * g t := le_of_lt ht
    have hr_cube : r t ^ 3 = g t := by
      have hp3 : ((σ * g t) ^ (1 / 3 : ℝ)) ^ 3 = σ * g t := by
        rw [← Real.rpow_natCast ((σ * g t) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul ht']; norm_num
      calc r t ^ 3 = σ ^ 3 * ((σ * g t) ^ (1 / 3 : ℝ)) ^ 3 := by simp [r, mul_pow]
        _ = σ * (σ * g t) := by rw [hσ_cube, hp3]
        _ = g t := by rw [← mul_assoc, hσ_sq, one_mul]
    rw [hcoe]
    calc f t = (t - t₀) ^ 3 * g t := hfg t
      _ = (t - t₀) ^ 3 * r t ^ 3 := by rw [hr_cube]
      _ = (ψ t) ^ 3 := by simp [ψ, mul_pow]
  refine ⟨φ, hmem, hφ0, hφ_cd, hsymm_cd, hφ_d, hev_cube, ?_⟩
  have htend : Tendsto φ.symm (𝓝 0) (𝓝 t₀) := hsymm0 ▸ hsymm_cont.tendsto
  filter_upwards [htend.eventually hev_cube, hrinv] with u hu1 hu2
  rwa [hu2] at hu1

/-! ### 4. Signed Cube Root and Flat $C^\infty$ Pullback -/

/-- The real signed cube root `x ↦ sgn(x) * |x| ^ (1 / 3)`, inverse to `u ↦ u ^ 3` on `ℝ`. -/
noncomputable def signedCubeRoot (x : ℝ) : ℝ :=
  Real.sign x * |x| ^ (1 / 3 : ℝ)

/-- Unapplied defining equation for `ContDiff.signedCubeRoot`. -/
theorem signedCubeRoot_def : signedCubeRoot = fun x ↦ Real.sign x * |x| ^ (1 / 3 : ℝ) := by
  ext x
  rw [signedCubeRoot]

/-- At `0`, `signedCubeRoot` evaluates to `0`. -/
@[simp, grind =]
theorem signedCubeRoot_zero : signedCubeRoot 0 = 0 := by
  simp [signedCubeRoot]

/-- For `0 < x`, `signedCubeRoot x = x ^ (1 / 3 : ℝ)`. -/
theorem signedCubeRoot_of_pos {x : ℝ} (hx : 0 < x) :
    signedCubeRoot x = x ^ (1 / 3 : ℝ) := by
  rw [signedCubeRoot, Real.sign_of_pos hx, abs_of_pos hx, one_mul]

/-- For `x < 0`, `signedCubeRoot x = -((-x) ^ (1 / 3 : ℝ))`. -/
theorem signedCubeRoot_of_neg {x : ℝ} (hx : x < 0) :
    signedCubeRoot x = -((-x) ^ (1 / 3 : ℝ)) := by
  rw [signedCubeRoot, Real.sign_of_neg hx, abs_of_neg hx, neg_one_mul]

/-- `signedCubeRoot x` is strictly positive for `0 < x`. -/
theorem signedCubeRoot_pos {x : ℝ} (hx : 0 < x) : 0 < signedCubeRoot x := by
  rw [signedCubeRoot_of_pos hx]
  exact Real.rpow_pos_of_pos hx (1 / 3 : ℝ)

/-- `signedCubeRoot x` is strictly negative for `x < 0`. -/
theorem signedCubeRoot_neg {x : ℝ} (hx : x < 0) : signedCubeRoot x < 0 := by
  rw [signedCubeRoot_of_neg hx]
  exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hx) (1 / 3 : ℝ))

/-- `signedCubeRoot` is an odd function on `ℝ`. -/
@[simp, grind =]
theorem signedCubeRoot_map_neg (x : ℝ) : signedCubeRoot (-x) = -signedCubeRoot x := by
  simp [signedCubeRoot, Real.sign_neg]

/-- The absolute value of `signedCubeRoot x` is `|x| ^ (1 / 3 : ℝ)`. -/
theorem abs_signedCubeRoot (x : ℝ) : |signedCubeRoot x| = |x| ^ (1 / 3 : ℝ) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedCubeRoot_of_neg hx, abs_neg, abs_of_neg hx,
      abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) _)]
  · simp
  · rw [signedCubeRoot_of_pos hx, abs_of_pos hx, abs_of_pos (Real.rpow_pos_of_pos hx _)]

/-- Cubing `signedCubeRoot x` recovers `x` for every `x : ℝ`. -/
@[simp, grind =]
theorem signedCubeRoot_pow_three (x : ℝ) : (signedCubeRoot x) ^ 3 = x := by
  have hp (y : ℝ) (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
    rw [← Real.rpow_natCast (y ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hy]; norm_num
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedCubeRoot_of_neg hx]
    linarith [hp (-x) (neg_nonneg.mpr hx.le),
      show (-((-x) ^ (1 / 3 : ℝ))) ^ 3 = -(((-x) ^ (1 / 3 : ℝ)) ^ 3) by ring]
  · simp
  · rw [signedCubeRoot_of_pos hx, hp x hx.le]

/-- `signedCubeRoot` is the left inverse to `u ↦ u ^ 3` on `ℝ`. -/
@[simp, grind =]
theorem signedCubeRoot_cube (u : ℝ) : signedCubeRoot (u ^ 3) = u :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective (signedCubeRoot_pow_three (u ^ 3))

/-- `signedCubeRoot` is continuous everywhere on `ℝ`. -/
theorem continuous_signedCubeRoot : Continuous signedCubeRoot := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcneg : ContinuousAt (fun y : ℝ ↦ -((-y) ^ (1 / 3 : ℝ))) x :=
      ((continuous_neg.continuousAt (x := x)).rpow continuousAt_const
        (Or.inl (neg_pos.mpr hx).ne')).neg
    refine hcneg.congr ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    exact (signedCubeRoot_of_neg hy).symm
  · rw [ContinuousAt, signedCubeRoot_zero]
    have hcont : Continuous fun y : ℝ ↦ |y| ^ (1 / 3 : ℝ) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
    refine squeeze_zero_norm (fun y ↦ by rw [Real.norm_eq_abs, abs_signedCubeRoot]) ?_
    simpa using hcont.tendsto 0
  · have hcpos : ContinuousAt (fun y : ℝ ↦ y ^ (1 / 3 : ℝ)) x :=
      (continuous_id.continuousAt (x := x)).rpow continuousAt_const (Or.inl hx.ne')
    refine hcpos.congr ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (signedCubeRoot_of_pos hy).symm

/-- `signedCubeRoot` is `C^∞` at every nonzero real number. -/
theorem contDiffAt_signedCubeRoot {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ signedCubeRoot x := by
  rcases hx.lt_or_gt with hneg | hpos
  · refine ((ContDiffAt.comp (g := fun z : ℝ ↦ z ^ (1 / 3 : ℝ)) (f := fun y : ℝ ↦ -y) x
      (Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hneg).ne')
      contDiffAt_id.neg).neg).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hneg] with y hy
    exact signedCubeRoot_of_neg hy
  · refine (Real.contDiffAt_rpow_const_of_ne (p := (1 / 3 : ℝ)) hpos.ne').congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with y hy
    exact signedCubeRoot_of_pos hy

/-- `signedCubeRoot` is `C^∞` on `{0}ᶜ`. -/
theorem contDiffOn_signedCubeRoot_ne_zero : ContDiffOn ℝ ∞ signedCubeRoot {0}ᶜ :=
  fun _ hx ↦ (contDiffAt_signedCubeRoot hx).contDiffWithinAt

private lemma signedCubeRoot_ne_zero {x : ℝ} (hx : x ≠ 0) : signedCubeRoot x ≠ 0 := fun h0 ↦
  hx (by rw [← signedCubeRoot_pow_three x, h0, zero_pow (by decide)])

private lemma signedCubeRoot_mem_Ioo {x R : ℝ} (_ : 0 < R) (hx : x ∈ Ioo (-(R ^ 3)) (R ^ 3)) :
    signedCubeRoot x ∈ Ioo (-R) R := by
  have hstrict : StrictMono fun z : ℝ ↦ z ^ 3 := Odd.strictMono_pow (by decide : Odd 3)
  refine ⟨?_, ?_⟩
  · rw [← hstrict.lt_iff_lt, signedCubeRoot_pow_three]
    linarith [hx.1, show (-R) ^ 3 = -(R ^ 3) by ring]
  · rw [← hstrict.lt_iff_lt, signedCubeRoot_pow_three]
    exact hx.2

private lemma hasDerivAt_signedCubeRoot {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt signedCubeRoot ((1 / 3 : ℝ) * (signedCubeRoot x)⁻¹ ^ 2) x := by
  have hc_ne : signedCubeRoot x ≠ 0 := signedCubeRoot_ne_zero hx
  have hd : DifferentiableAt ℝ signedCubeRoot x :=
    (contDiffAt_signedCubeRoot hx).differentiableAt (by simp)
  have hpow3 :
      HasDerivAt (fun z : ℝ ↦ z ^ 3) (3 * (signedCubeRoot x) ^ 2) (signedCubeRoot x) := by
    simpa [pow_two] using hasDerivAt_pow 3 (signedCubeRoot x)
  have hcomp : HasDerivAt (fun y : ℝ ↦ y)
      (3 * (signedCubeRoot x) ^ 2 * deriv signedCubeRoot x) x :=
    (hpow3.comp x hd.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (signedCubeRoot_pow_three y).symm)
  have heq : 3 * (signedCubeRoot x) ^ 2 * deriv signedCubeRoot x = 1 :=
    hcomp.unique (hasDerivAt_id' x)
  have hval : deriv signedCubeRoot x = (1 / 3 : ℝ) * (signedCubeRoot x)⁻¹ ^ 2 := by
    field_simp [hc_ne] at heq ⊢; linarith
  exact hval ▸ hd.hasDerivAt

private noncomputable def cubePullbackAux (V : ℝ → ℝ) (j m : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (signedCubeRoot x)⁻¹ ^ m * iteratedDeriv j V (signedCubeRoot x)

private lemma contDiffAt_iteratedDeriv_of_contDiffOn_nat {V : ℝ → ℝ} {R : ℝ} {K : ℕ}
    (hV : ContDiffOn ℝ (K : ℕ∞) V (Ioo (-R) R)) {j : ℕ} (hj : j ≤ K)
    {z : ℝ} (hz : z ∈ Ioo (-R) R) :
    ContDiffAt ℝ ((K - j : ℕ) : ℕ∞) (iteratedDeriv j V) z := by
  have hle : (((K - j : ℕ) : ℕ∞) + j : ℕ∞ω) ≤ (K : ℕ∞) := by
    exact_mod_cast (Nat.sub_add_cancel hj).le
  have hfd := (hV.contDiffAt (isOpen_Ioo.mem_nhds hz)).iteratedFDeriv_right
    (m := ((K - j : ℕ) : ℕ∞)) (i := j) hle
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ) ℝ
    (fun _ ↦ 1)).contDiff.contDiffAt).comp z hfd).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ iteratedDeriv_eq_iteratedFDeriv.symm)

private lemma iteratedDeriv_iteratedDeriv_apply (V : ℝ → ℝ) (i j : ℕ) :
    iteratedDeriv i (iteratedDeriv j V) = iteratedDeriv (i + j) V := by
  induction i with
  | zero => simp
  | succ i ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma tendsto_cubePullbackAux_zero {V : ℝ → ℝ} {R : ℝ} (hR : 0 < R) {K : ℕ}
    (hV : ContDiffOn ℝ (K : ℕ∞) V (Ioo (-R) R)) (hflat : ∀ k < K, iteratedDeriv k V 0 = 0)
    {j m : ℕ} (hjm : j + m + 1 ≤ K) :
    Tendsto (cubePullbackAux V j m) (𝓝 0) (𝓝 0) := by
  let a : ℝ := R / 2
  have ha0 : 0 < a := half_pos hR
  have hsub : Icc (-a) a ⊆ Ioo (-R) R := fun t ht ↦ by
    dsimp only [a] at ht
    exact ⟨by linarith [ht.1, half_lt_self hR], by linarith [ht.2, half_lt_self hR]⟩
  have hcd_z : ∀ z ∈ Icc (-a) a, ContDiffAt ℝ (m + 1 : ℕ) (iteratedDeriv j V) z := fun z hz ↦
    (contDiffAt_iteratedDeriv_of_contDiffOn_nat hV (by omega) (hsub hz)).of_le
      (coe_nat_le_coe_enat (by omega))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn fun z hz ↦
    (((hcd_z z hz).iteratedFDeriv_right (m := (0 : ℕ∞)) (i := m + 1)
      (by simp)).continuousAt.norm).continuousWithinAt
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hzero : ∀ i, 1 ≤ i → i ≤ m → iteratedFDeriv ℝ i (iteratedDeriv j V) 0 = 0 :=
    fun i _ _ ↦ by
      rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero,
        iteratedDeriv_iteratedDeriv_apply]
      exact hflat (i + j) (by omega)
  have hv_le : ∀ u ∈ Icc (-a) a, ‖iteratedDeriv j V u‖ ≤ M * |u| ^ (m + 1) := fun u hu ↦ by
    have h0j : iteratedDeriv j V 0 = 0 := hflat j (by omega)
    simpa [h0j, sub_zero, Real.norm_eq_abs] using
      TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero (M := M) hcd_z (convex_Icc (-a) a)
        ⟨by linarith, ha0.le⟩ hu
        (fun z hz ↦ (show ‖iteratedFDeriv ℝ (m + 1) (iteratedDeriv j V) z‖ ≤ M₀ by
          simpa [Real.norm_eq_abs, abs_norm] using hM₀ z hz).trans (le_max_left M₀ 0)) hzero
  have ha3 : 0 < a ^ 3 := pow_pos ha0 3
  have hbound : ∀ᶠ x in 𝓝 (0 : ℝ), ‖cubePullbackAux V j m x‖ ≤ M * |signedCubeRoot x| := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha3) ha3] with x hx
    by_cases hx0 : x = 0
    · simp only [cubePullbackAux, hx0, ↓reduceIte, norm_zero]
      exact mul_nonneg hM0 (abs_nonneg _)
    · have h1 := signedCubeRoot_mem_Ioo ha0 hx
      have hc_ne : |signedCubeRoot x| ≠ 0 := abs_ne_zero.mpr (signedCubeRoot_ne_zero hx0)
      have hv := hv_le (signedCubeRoot x) ⟨h1.1.le, h1.2.le⟩
      simp only [cubePullbackAux, hx0, ↓reduceIte, norm_mul, norm_pow, norm_inv,
        Real.norm_eq_abs] at hv ⊢
      calc |signedCubeRoot x|⁻¹ ^ m * |iteratedDeriv j V (signedCubeRoot x)|
          ≤ |signedCubeRoot x|⁻¹ ^ m * (M * |signedCubeRoot x| ^ (m + 1)) := by gcongr
        _ = M * ((|signedCubeRoot x|⁻¹ ^ m * |signedCubeRoot x| ^ m) * |signedCubeRoot x|) := by
            rw [pow_succ]; ring
        _ = M * |signedCubeRoot x| := by
            rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hc_ne), one_mul]
  have hcont : Continuous fun x : ℝ ↦ M * |signedCubeRoot x| :=
    continuous_const.mul (continuous_abs.comp continuous_signedCubeRoot)
  exact squeeze_zero_norm' hbound (by simpa using hcont.tendsto 0)

private lemma hasDerivAt_cubePullbackAux {V : ℝ → ℝ} {R : ℝ} (hR : 0 < R) {K : ℕ}
    (hV : ContDiffOn ℝ (K : ℕ∞) V (Ioo (-R) R)) (hflat : ∀ k < K, iteratedDeriv k V 0 = 0)
    {j m : ℕ} (hjm : j + m + 4 ≤ K) {x : ℝ} (hx : x ∈ Ioo (-(R ^ 3)) (R ^ 3)) :
    HasDerivAt (cubePullbackAux V j m)
      ((-(m : ℝ) / 3) * cubePullbackAux V j (m + 3) x +
        (1 / 3 : ℝ) * cubePullbackAux V (j + 1) (m + 2) x) x := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [cubePullbackAux, ↓reduceIte, mul_zero, add_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_cubePullbackAux_zero hR hV hflat (j := j) (m := m + 3)
      (by omega)).mono_left inf_le_left).congr'
      (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
    have hy0 : y ≠ 0 := hy
    have hy_inv : y⁻¹ = (signedCubeRoot y)⁻¹ ^ 3 := by
      rw [inv_pow, signedCubeRoot_pow_three]
    rw [slope_def_field]
    simp only [cubePullbackAux, sub_zero, hy0, ↓reduceIte, div_eq_mul_inv, hy_inv, pow_add]
    ring
  · have hc_mem : signedCubeRoot x ∈ Ioo (-R) R := signedCubeRoot_mem_Ioo hR hx
    have hc_ne : signedCubeRoot x ≠ 0 := signedCubeRoot_ne_zero hx0
    have hc_d : HasDerivAt signedCubeRoot ((1 / 3 : ℝ) * (signedCubeRoot x)⁻¹ ^ 2) x :=
      hasDerivAt_signedCubeRoot hx0
    have hv_d : HasDerivAt (iteratedDeriv j V) (iteratedDeriv (j + 1) V (signedCubeRoot x))
        (signedCubeRoot x) := by
      rw [iteratedDeriv_succ]
      exact ((contDiffAt_iteratedDeriv_of_contDiffOn_nat hV (by omega) hc_mem).of_le
        (coe_nat_le_coe_enat (by omega : 1 ≤ K - j))).differentiableAt (by simp) |>.hasDerivAt
    have hinv_d : HasDerivAt (fun y ↦ (signedCubeRoot y)⁻¹ ^ m)
        ((m : ℝ) * (signedCubeRoot x)⁻¹ ^ (m - 1) *
          (-((1 / 3 : ℝ) * (signedCubeRoot x)⁻¹ ^ 2) / (signedCubeRoot x) ^ 2)) x := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow m (signedCubeRoot x)⁻¹).comp x (hc_d.inv hc_ne)
    have hev : (fun y ↦ (signedCubeRoot y)⁻¹ ^ m * iteratedDeriv j V (signedCubeRoot y)) =ᶠ[𝓝 x]
        cubePullbackAux V j m := by
      filter_upwards [eventually_ne_nhds hx0] with y hy
      simp [cubePullbackAux, hy]
    refine ((hinv_d.mul (hv_d.comp x hc_d)).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    simp only [cubePullbackAux, hx0, ↓reduceIte, Function.comp_apply]
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add]
      field_simp [hc_ne]; ring
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hc_ne]

private lemma contDiffOn_cubePullbackAux {V : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (N : ℕ)
    (hV : ContDiffOn ℝ ((3 * N + 1 : ℕ) : ℕ∞) V (Ioo (-R) R))
    (hflat : ∀ k ≤ 3 * N, iteratedDeriv k V 0 = 0) :
    ∀ n ≤ N, ∀ j m : ℕ, j + m ≤ 3 * (N - n) →
      ContDiffOn ℝ (n : ℕ∞) (cubePullbackAux V j m) (Ioo (-(R ^ 3)) (R ^ 3)) ∧
        ∀ k ≤ n, iteratedDeriv k (cubePullbackAux V j m) 0 = 0 := by
  have hflat' : ∀ k < 3 * N + 1, iteratedDeriv k V 0 = 0 := fun k hk ↦ hflat k (by omega)
  have h0_mem : (0 : ℝ) ∈ Ioo (-(R ^ 3)) (R ^ 3) := ⟨neg_lt_zero.mpr (pow_pos hR 3), pow_pos hR 3⟩
  intro n
  induction n with
  | zero =>
    intro _ j m hjm
    refine ⟨contDiffOn_zero.mpr fun x hx ↦ ?_, fun k hk ↦ ?_⟩
    · by_cases hx0 : x = 0
      · subst hx0
        have ht := tendsto_cubePullbackAux_zero hR hV hflat' (j := j) (m := m) (by omega)
        have hc : ContinuousAt (cubePullbackAux V j m) 0 := by
          simpa [ContinuousAt, cubePullbackAux] using ht
        exact hc.continuousWithinAt
      · have hc_mem : signedCubeRoot x ∈ Ioo (-R) R := signedCubeRoot_mem_Ioo hR hx
        have hc_ne : signedCubeRoot x ≠ 0 := signedCubeRoot_ne_zero hx0
        have hv_c : ContinuousAt (iteratedDeriv j V) (signedCubeRoot x) :=
          (contDiffAt_iteratedDeriv_of_contDiffOn_nat hV (by omega) hc_mem).continuousAt
        have hcomp_c : ContinuousAt
            (fun y ↦ (signedCubeRoot y)⁻¹ ^ m * iteratedDeriv j V (signedCubeRoot y)) x :=
          (((continuous_signedCubeRoot.continuousAt.inv₀ hc_ne).pow m).mul
            (hv_c.comp continuous_signedCubeRoot.continuousAt))
        have hev : cubePullbackAux V j m =ᶠ[𝓝 x]
            fun y ↦ (signedCubeRoot y)⁻¹ ^ m * iteratedDeriv j V (signedCubeRoot y) := by
          filter_upwards [eventually_ne_nhds hx0] with y hy
          simp [cubePullbackAux, hy]
        exact (hcomp_c.congr hev.symm).continuousWithinAt
    · have hk0 : k = 0 := by omega
      subst hk0; simp [cubePullbackAux]
  | succ n ih =>
    intro hnN j m hjm
    obtain ⟨hcd1, hz1⟩ := ih (by omega) j (m + 3) (by omega)
    obtain ⟨hcd2, hz2⟩ := ih (by omega) (j + 1) (m + 2) (by omega)
    have hhd : ∀ x ∈ Ioo (-(R ^ 3)) (R ^ 3),
        HasDerivAt (cubePullbackAux V j m)
          ((-(m : ℝ) / 3) * cubePullbackAux V j (m + 3) x +
            (1 / 3 : ℝ) * cubePullbackAux V (j + 1) (m + 2) x) x :=
      fun x hx ↦ hasDerivAt_cubePullbackAux hR hV hflat' (by omega) hx
    have hcd_succ : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (cubePullbackAux V j m)
        (Ioo (-(R ^ 3)) (R ^ 3)) := by
      rw [show (((n + 1 : ℕ) : ℕ∞) : ℕ∞ω) = ((n : ℕ∞) : ℕ∞ω) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun x hx ↦ (hhd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact ((contDiffOn_const.mul hcd1).add (contDiffOn_const.mul hcd2)).congr
        fun x hx ↦ (hhd x hx).deriv
    refine ⟨hcd_succ, fun k hk ↦ ?_⟩
    cases k with
    | zero => simp [cubePullbackAux]
    | succ k =>
      have hkn : k ≤ n := by omega
      have hderiv_ev : deriv (cubePullbackAux V j m) =ᶠ[𝓝 0]
          fun x ↦ (-(m : ℝ) / 3) * cubePullbackAux V j (m + 3) x +
            (1 / 3 : ℝ) * cubePullbackAux V (j + 1) (m + 2) x := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with x hx
        exact (hhd x hx).deriv
      have hc1 : ContDiffAt ℝ k (fun x ↦ (-(m : ℝ) / 3) * cubePullbackAux V j (m + 3) x) 0 :=
        contDiffAt_const.mul ((hcd1.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).of_le
          (coe_nat_le_coe_enat hkn))
      have hc2 : ContDiffAt ℝ k (fun x ↦ (1 / 3 : ℝ) * cubePullbackAux V (j + 1) (m + 2) x) 0 :=
        contDiffAt_const.mul ((hcd2.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).of_le
          (coe_nat_le_coe_enat hkn))
      rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k, iteratedDeriv_fun_add hc1 hc2,
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hz1 k hkn, hz2 k hkn]
      simp

private lemma cubePullbackAux_zero_zero_eq {V : ℝ → ℝ} (hV0 : V 0 = 0) :
    cubePullbackAux V 0 0 = fun x ↦ V (signedCubeRoot x) := by
  ext x; by_cases hx : x = 0 <;> simp [cubePullbackAux, hx, hV0]

/-- **Smooth pullback of a flat function along `signedCubeRoot` on `(-R ^ 3, R ^ 3)`.**
If `v : ℝ → ℝ` is `C^∞` on `(-R, R)` (`R > 0`) and flat at `0`, then
`x ↦ v (signedCubeRoot x)` is `C^∞` on `(-R ^ 3, R ^ 3)`. -/
theorem contDiffOn_comp_signedCubeRoot_of_flat {v : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : ContDiffOn ℝ ∞ v (Ioo (-R) R)) (hflat : ∀ k : ℕ, iteratedDeriv k v 0 = 0) :
    ContDiffOn ℝ ∞ (fun x ↦ v (signedCubeRoot x)) (Ioo (-(R ^ 3)) (R ^ 3)) := by
  rw [contDiffOn_iff_forall_nat_le]
  intro N _
  have hv0 : v 0 = 0 := by simpa using hflat 0
  rw [← cubePullbackAux_zero_zero_eq hv0]
  exact (contDiffOn_cubePullbackAux hR N
    (hv.of_le (coe_nat_le_infty (3 * N + 1))) (fun k _ ↦ hflat k)
    N le_rfl 0 0 (by simp)).1

/-- **Local smooth pullback of a flat germ along `signedCubeRoot`.**
If `v : ℝ → ℝ` is `C^∞` at `0` and flat at `0`, then `x ↦ v (signedCubeRoot x)` is `C^∞` at
`0` and flat at `0`. -/
theorem contDiffAt_comp_signedCubeRoot_of_flat {v : ℝ → ℝ}
    (hv : ContDiffAt ℝ ∞ v 0) (hflat : ∀ k : ℕ, iteratedDeriv k v 0 = 0) :
    ContDiffAt ℝ ∞ (fun x ↦ v (signedCubeRoot x)) 0 ∧
      ∀ k : ℕ, iteratedDeriv k (fun x ↦ v (signedCubeRoot x)) 0 = 0 := by
  have hall : ∀ N : ℕ, ContDiffAt ℝ (N : ℕ∞) (fun x ↦ v (signedCubeRoot x)) 0 ∧
      iteratedDeriv N (fun x ↦ v (signedCubeRoot x)) 0 = 0 := by
    intro N
    obtain ⟨V, hV, _, hVeq⟩ :=
      (hv.of_le (coe_nat_le_infty (3 * N + 1))).exists_contDiff_eventuallyEq_of_finiteDimensional
        (3 * N + 1)
    have hVflat : ∀ k ≤ 3 * N, iteratedDeriv k V 0 = 0 := fun k _ ↦ by
      rw [hVeq.iteratedDeriv_eq k, hflat k]
    have hV0 : V 0 = 0 := by simpa using hVflat 0 (Nat.zero_le _)
    obtain ⟨hcd, hz⟩ := contDiffOn_cubePullbackAux zero_lt_one N
      (by simpa using hV.contDiffOn) hVflat N le_rfl 0 0 (by simp)
    rw [cubePullbackAux_zero_zero_eq hV0] at hcd hz
    have htend : Tendsto signedCubeRoot (𝓝 0) (𝓝 0) := by
      simpa using continuous_signedCubeRoot.tendsto 0
    have hev : (fun x ↦ V (signedCubeRoot x)) =ᶠ[𝓝 0] fun x ↦ v (signedCubeRoot x) :=
      htend.eventually hVeq
    have h0_mem : (0 : ℝ) ∈ Ioo (-(1 ^ 3 : ℝ)) (1 ^ 3) := by norm_num
    exact ⟨(hcd.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).congr_of_eventuallyEq hev.symm,
      (hev.symm.iteratedDeriv_eq N).trans (hz N le_rfl)⟩
  exact ⟨contDiffAt_infty.mpr fun N ↦ (hall N).1, fun k ↦ (hall k).2⟩

/-! ### 5. Borel Cubic Semigroup Flat Remainder Reduction -/

section CubicSemigroup

private def cubicSemigroupBasis (j : ℕ) (Y : ℝ → ℝ) (d : ℕ) (w : ℝ) : ℝ :=
  if d % 3 = 0 then w ^ d
  else if d % 3 = j % 3 then
    if j ≤ d then Y w * w ^ (d - j) else 0
  else
    if 2 * j ≤ d then Y w ^ 2 * w ^ (d - 2 * j) else 0

private lemma cubicSemigroupBasis_deriv_lt {j : ℕ} {Y U : ℝ → ℝ}
    (hU : ContDiffAt ℝ ∞ U 0) (hYU : ∀ w : ℝ, Y w = w ^ j * U w)
    (d n : ℕ) (hn : n < d) :
    iteratedDeriv n (cubicSemigroupBasis j Y d) 0 = 0 := by
  unfold cubicSemigroupBasis
  split_ifs with h0 hj1 hjle h2jle
  · rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr fun h ↦ by omega]; simp
  · have hpow : (fun w ↦ Y w * w ^ (d - j)) = fun w ↦ (w - 0) ^ d * U w := by
      ext w; rw [hYU w, sub_zero]
      calc w ^ j * U w * w ^ (d - j) = w ^ j * w ^ (d - j) * U w := by ring
        _ = w ^ d * U w := by rw [← pow_add, Nat.add_sub_of_le hjle]
    exact (iteratedDeriv_eq_zero_of_eq_pow_mul hU (Eventually.of_forall (congrFun hpow))).1 n hn
  · simp
  · have hpow : (fun w ↦ Y w ^ 2 * w ^ (d - 2 * j)) = fun w ↦ (w - 0) ^ d * U w ^ 2 := by
      ext w; rw [hYU w, sub_zero]
      calc (w ^ j * U w) ^ 2 * w ^ (d - 2 * j)
          = w ^ (2 * j) * w ^ (d - 2 * j) * U w ^ 2 := by ring
        _ = w ^ d * U w ^ 2 := by rw [← pow_add, Nat.add_sub_of_le h2jle]
    exact (iteratedDeriv_eq_zero_of_eq_pow_mul (hU.pow 2)
      (Eventually.of_forall (congrFun hpow))).1 n hn
  · simp

private lemma cubicSemigroupBasis_deriv_self {j : ℕ} (hj4 : 4 ≤ j) (hj3 : j % 3 ≠ 0)
    {Y U : ℝ → ℝ} (hU : ContDiffAt ℝ ∞ U 0) (hU0 : U 0 = 1) (hYU : ∀ w : ℝ, Y w = w ^ j * U w)
    {d : ℕ} (hd : 2 * j - 2 ≤ d) :
    iteratedDeriv d (cubicSemigroupBasis j Y d) 0 = (d.factorial : ℝ) := by
  have hj_cases : j % 3 = 1 ∨ j % 3 = 2 := by omega
  unfold cubicSemigroupBasis
  split_ifs with h0 hj1 hjle h2jle
  · simp [Nat.descFactorial_self]
  · have hpow : (fun w ↦ Y w * w ^ (d - j)) = fun w ↦ (w - 0) ^ d * U w := by
      ext w; rw [hYU w, sub_zero]
      calc w ^ j * U w * w ^ (d - j) = w ^ j * w ^ (d - j) * U w := by ring
        _ = w ^ d * U w := by rw [← pow_add, Nat.add_sub_of_le hjle]
    simpa [hU0] using
      (iteratedDeriv_eq_zero_of_eq_pow_mul hU (Eventually.of_forall (congrFun hpow))).2
  · omega
  · have hpow : (fun w ↦ Y w ^ 2 * w ^ (d - 2 * j)) = fun w ↦ (w - 0) ^ d * U w ^ 2 := by
      ext w; rw [hYU w, sub_zero]
      calc (w ^ j * U w) ^ 2 * w ^ (d - 2 * j)
          = w ^ (2 * j) * w ^ (d - 2 * j) * U w ^ 2 := by ring
        _ = w ^ d * U w ^ 2 := by rw [← pow_add, Nat.add_sub_of_le h2jle]
    simpa [hU0] using
      (iteratedDeriv_eq_zero_of_eq_pow_mul (hU.pow 2) (Eventually.of_forall (congrFun hpow))).2
  · rcases hj_cases with hm | hm <;> omega

private noncomputable def cubicSemigroupCoeff (j : ℕ) (Y F : ℝ → ℝ) : ℕ → ℝ
  | d =>
    if d < 2 * j - 2 then 0
    else
      (iteratedDeriv d F 0 -
        ∑ i ∈ Finset.attach (Finset.range d),
          cubicSemigroupCoeff j Y F i.val * iteratedDeriv d (cubicSemigroupBasis j Y i.val) 0) /
        (d.factorial : ℝ)
termination_by d => d
decreasing_by exact Finset.mem_range.mp i.property

private lemma cubicSemigroupCoeff_of_lt {j : ℕ} {Y F : ℝ → ℝ} {d : ℕ} (hd : d < 2 * j - 2) :
    cubicSemigroupCoeff j Y F d = 0 := by
  rw [cubicSemigroupCoeff, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

private lemma cubicSemigroupCoeff_of_ge {j : ℕ} {Y F : ℝ → ℝ} {d : ℕ} (hd : 2 * j - 2 ≤ d) :
    cubicSemigroupCoeff j Y F d =
      (iteratedDeriv d F 0 -
        ∑ i ∈ Finset.range d,
          cubicSemigroupCoeff j Y F i * iteratedDeriv d (cubicSemigroupBasis j Y i) 0) /
        (d.factorial : ℝ) := by
  conv_lhs => rw [cubicSemigroupCoeff]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hd)]
  congr 2
  exact Finset.sum_attach (Finset.range d) fun i ↦
    cubicSemigroupCoeff j Y F i * iteratedDeriv d (cubicSemigroupBasis j Y i) 0

private lemma sum_cubic_shift {k s : ℕ} (b : ℕ → ℝ) (D : ℕ → ℝ) (P : ℕ → Prop)
    [DecidablePred P] (hzero_gt : ∀ m, k < s + 3 * m → D (s + 3 * m) = 0)
    (hP_of : ∀ m, P (s + 3 * m))
    (hof_P : ∀ i ≤ k, P i → s ≤ i ∧ (i - s) % 3 = 0 ∨ b i = 0) :
    (∑ m ∈ Finset.range (k + 1), b (s + 3 * m) * D (s + 3 * m)) =
      ∑ i ∈ (Finset.range (k + 1)).filter P, b i * D i := by
  have htrunc : (∑ m ∈ Finset.range (k + 1), b (s + 3 * m) * D (s + 3 * m)) =
      ∑ m ∈ (Finset.range (k + 1)).filter (fun m ↦ s + 3 * m ≤ k),
        b (s + 3 * m) * D (s + 3 * m) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hle
    · rfl
    · rw [hzero_gt m (not_le.mp hle), mul_zero]
  have hrhs : (∑ i ∈ (Finset.range (k + 1)).filter P, b i * D i) =
      ∑ i ∈ ((Finset.range (k + 1)).filter P).filter (fun i ↦ s ≤ i ∧ (i - s) % 3 = 0),
        b i * D i := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    split_ifs with hsi
    · rfl
    · rcases hof_P i (by omega) hi.2 with h1 | hb0
      · exact absurd h1 hsi
      · simp [hb0]
  rw [htrunc, hrhs]
  refine Finset.sum_bij (fun m _ ↦ s + 3 * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    exact ⟨⟨by omega, hP_of m⟩, by omega, by omega⟩
  · intro m₁ _ m₂ _ h; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨⟨hik, _⟩, hsi, hmod⟩
    exact ⟨(i - s) / 3, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
  · intro _ _; rfl

/-- **Borel cubic semigroup flat remainder reduction.**
Let `j ≥ 4` with `j % 3 ≠ 0`, and let `Y : ℝ → ℝ` be `C^∞` at `0` such that `Y w - w ^ j` has
vanishing Taylor derivatives at `0` strictly below the numerical-semigroup conductor `2 * j - 2`
(for example `6` when `j = 4` and `8` when `j = 5`). Then there exist global `C^∞` functions
`A₀, A₁, A₂ : ℝ → ℝ` with `A₀ 0 = 0`, `deriv A₀ 0 = 0`, and `A₁ 0 = 0` such that
`w ↦ Y w - w ^ j - A₀ (w ^ 3) - Y w * A₁ (w ^ 3) - Y w ^ 2 * A₂ (w ^ 3)` is flat at `0`. -/
theorem exists_cubic_semigroup_flat_remainder {Y : ℝ → ℝ} {j : ℕ}
    (hj4 : 4 ≤ j) (hj3 : j % 3 ≠ 0) (hY : ContDiffAt ℝ ∞ Y 0)
    (hlead : ∀ k < 2 * j - 2, iteratedDeriv k (fun w ↦ Y w - w ^ j) 0 = 0) :
    ∃ A₀ A₁ A₂ : ℝ → ℝ,
      ContDiff ℝ ∞ A₀ ∧ ContDiff ℝ ∞ A₁ ∧ ContDiff ℝ ∞ A₂ ∧
      A₀ 0 = 0 ∧ deriv A₀ 0 = 0 ∧ A₁ 0 = 0 ∧
      ∀ k : ℕ, iteratedDeriv k
        (fun w ↦ Y w - w ^ j - A₀ (w ^ 3) - Y w * A₁ (w ^ 3) - Y w ^ 2 * A₂ (w ^ 3)) 0 = 0 := by
  let F : ℝ → ℝ := fun w ↦ Y w - w ^ j
  have hF_cd : ContDiffAt ℝ ∞ F 0 := hY.sub (contDiff_id.pow j).contDiffAt
  have hY_deriv_eq (k : ℕ) (hk : k < 2 * j - 2) :
      iteratedDeriv k Y 0 = iteratedDeriv k (fun w : ℝ ↦ w ^ j) 0 := by
    have hsub := iteratedDeriv_fun_sub (n := k) (x := 0) (hY.of_le (coe_nat_le_infty k))
      (contDiffAt_id.pow j)
    dsimp only [id] at hsub
    have h0 : iteratedDeriv k (fun w ↦ Y w - w ^ j) 0 = 0 := hlead k hk
    rw [hsub] at h0
    linarith
  have hY_lt_j : ∀ k < j, iteratedDeriv k Y 0 = 0 := fun k hk ↦ by
    rw [hY_deriv_eq k (by omega), iteratedDeriv_fun_pow_zero,
      ite_eq_right_iff.mpr fun h ↦ by omega]; simp
  have hY_eq_j : iteratedDeriv j Y 0 = (j.factorial : ℝ) := by
    rw [hY_deriv_eq j (by omega)]; simp [Nat.descFactorial_self]
  obtain ⟨U, hU_cd, hU0, hYU⟩ := exists_contDiffAt_eq_pow_mul_zero hY hY_lt_j
  have hU0_one : U 0 = 1 := by
    rw [hU0, hY_eq_j, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  have hYU' : ∀ w : ℝ, Y w = w ^ j * U w := fun w ↦ by simpa using hYU w
  let b : ℕ → ℝ := cubicSemigroupCoeff j Y F
  let c₀ : ℕ → ℝ := fun m ↦ b (3 * m)
  let c₁ : ℕ → ℝ := fun m ↦ b (j + 3 * m)
  let c₂ : ℕ → ℝ := fun m ↦ b (2 * j + 3 * m)
  obtain ⟨A₀, hA₀, hA₀_d⟩ :=
    exists_contDiff_iteratedDeriv_zero fun m ↦ (m.factorial : ℝ) * c₀ m
  obtain ⟨A₁, hA₁, hA₁_d⟩ :=
    exists_contDiff_iteratedDeriv_zero fun m ↦ (m.factorial : ℝ) * c₁ m
  obtain ⟨A₂, hA₂, hA₂_d⟩ :=
    exists_contDiff_iteratedDeriv_zero fun m ↦ (m.factorial : ℝ) * c₂ m
  have hb0 : b 0 = 0 := cubicSemigroupCoeff_of_lt (by omega)
  have hb3 : b 3 = 0 := cubicSemigroupCoeff_of_lt (by omega)
  have hbj : b j = 0 := cubicSemigroupCoeff_of_lt (by omega)
  have hA₀_0 : A₀ 0 = 0 := by simpa [c₀, hb0] using hA₀_d 0
  have hA₀_1 : deriv A₀ 0 = 0 := by simpa [iteratedDeriv_one, c₀, hb3] using hA₀_d 1
  have hA₁_0 : A₁ 0 = 0 := by simpa [c₁, hbj] using hA₁_d 0
  refine ⟨A₀, A₁, A₂, hA₀, hA₁, hA₂, hA₀_0, hA₀_1, hA₁_0, fun k ↦ ?_⟩
  let D : ℕ → ℝ := fun i ↦ iteratedDeriv k (cubicSemigroupBasis j Y i) 0
  have hmatch : (∑ i ∈ Finset.range (k + 1), b i * D i) = iteratedDeriv k F 0 := by
    rw [Finset.sum_range_succ]
    by_cases hk : k < 2 * j - 2
    · have hb_zero : ∀ i ≤ k, b i = 0 := fun i _ ↦ cubicSemigroupCoeff_of_lt (by omega)
      rw [Finset.sum_eq_zero fun i hi ↦ by simp [hb_zero i (Finset.mem_range.mp hi).le],
        hb_zero k le_rfl, zero_mul, add_zero, hlead k hk]
    · have hk_ge : 2 * j - 2 ≤ k := not_lt.mp hk
      have hdiag : D k = (k.factorial : ℝ) :=
        cubicSemigroupBasis_deriv_self hj4 hj3 hU_cd hU0_one hYU' hk_ge
      have hbk : b k = (iteratedDeriv k F 0 - ∑ i ∈ Finset.range k, b i * D i) /
          (k.factorial : ℝ) := cubicSemigroupCoeff_of_ge hk_ge
      rw [hdiag, hbk, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      ring
  -- Smooth cubic Taylor expansion with weighted factor `W` (`1`, `Y`, `Y ^ 2`):
  have hexp_weighted (W A : ℝ → ℝ) (c : ℕ → ℝ) (hW : ContDiffAt ℝ ∞ W 0) (hA : ContDiff ℝ ∞ A)
      (hAd : ∀ m, iteratedDeriv m A 0 = (m.factorial : ℝ) * c m) :
      iteratedDeriv k (fun w ↦ W w * A (w ^ 3)) 0 =
        ∑ m ∈ Finset.range (k + 1), c m * iteratedDeriv k (fun w ↦ W w * w ^ (3 * m)) 0 := by
    let R₀ : ℝ → ℝ := fun s ↦ TauCeti.taylorRemainderFactor k A 0 s (fun _ ↦ 1)
    have hR₀ : ContDiff ℝ ∞ R₀ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) ↦ ℝ) ℝ (fun _ ↦ 1)).contDiff.comp
        (ContDiff.contDiff_taylorRemainderFactor (k := (⊤ : ℕ∞)) (n := k) (by simpa using hA) 0)
    have hA_exp (w : ℝ) : A (w ^ 3) = (∑ m ∈ Finset.range (k + 1), c m * w ^ (3 * m)) +
        w ^ (3 * (k + 1)) * R₀ (w ^ 3) := by
      rw [ContDiff.eq_sum_add_taylorRemainderFactor_apply (n := k)
        (hA.of_le (coe_nat_le_infty (k + 1))) 0 (w ^ 3), taylor_factor_apply_zero, ← pow_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsm : (fun _ : Fin m ↦ w ^ 3 - (0 : ℝ)) = fun _ : Fin m ↦ (w ^ 3) • (1 : ℝ) := by
        ext; simp
      rw [hsm, ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv, hAd m]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← pow_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
    have hfun : (fun w ↦ W w * A (w ^ 3)) = fun w ↦
        (∑ m ∈ Finset.range (k + 1), c m * (W w * w ^ (3 * m))) +
          w ^ (3 * (k + 1)) * (W w * R₀ (w ^ 3)) := by
      ext w; rw [hA_exp w, mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
    have hp_cd : ContDiffAt ℝ k
        (fun w ↦ ∑ m ∈ Finset.range (k + 1), c m * (W w * w ^ (3 * m))) 0 :=
      ContDiffAt.sum fun m _ ↦
        contDiffAt_const.mul ((hW.of_le (coe_nat_le_infty k)).mul (contDiffAt_id.pow _))
    have hWR_cd : ContDiffAt ℝ ∞ (fun w ↦ W w * R₀ (w ^ 3)) 0 :=
      hW.mul (hR₀.comp (contDiff_id.pow 3)).contDiffAt
    have hr_cd : ContDiffAt ℝ k (fun w ↦ w ^ (3 * (k + 1)) * (W w * R₀ (w ^ 3))) 0 :=
      (contDiffAt_id.pow _).mul (hWR_cd.of_le (coe_nat_le_infty k))
    have hrem0 : iteratedDeriv k (fun w ↦ w ^ (3 * (k + 1)) * (W w * R₀ (w ^ 3))) 0 = 0 := by
      have hpow : (fun w ↦ w ^ (3 * (k + 1)) * (W w * R₀ (w ^ 3))) =
          fun w ↦ (w - 0) ^ (3 * (k + 1)) * (W w * R₀ (w ^ 3)) := by ext w; simp
      exact (iteratedDeriv_eq_zero_of_eq_pow_mul hWR_cd
        (Eventually.of_forall (congrFun hpow))).1 k (by omega)
    rw [hfun, iteratedDeriv_fun_add hp_cd hr_cd, hrem0, add_zero,
      iteratedDeriv_linear_comb_zero (Finset.range (k + 1)) c (fun m w ↦ W w * w ^ (3 * m)) k
        (fun m _ ↦ (hW.of_le (coe_nat_le_infty k)).mul (contDiffAt_id.pow _))]
  have hbasis_0 (m : ℕ) : cubicSemigroupBasis j Y (3 * m) = fun w ↦ w ^ (3 * m) := by
    ext w; simp [cubicSemigroupBasis]
  have hbasis_1 (m : ℕ) : cubicSemigroupBasis j Y (j + 3 * m) = fun w ↦ Y w * w ^ (3 * m) := by
    ext w; simp [cubicSemigroupBasis, hj3]
  have hbasis_2 (m : ℕ) :
      cubicSemigroupBasis j Y (2 * j + 3 * m) = fun w ↦ Y w ^ 2 * w ^ (3 * m) := by
    ext w
    have h2j0 : 2 * j % 3 ≠ 0 := by omega
    have h2jj : 2 * j % 3 ≠ j % 3 := by omega
    have hle : 2 * j ≤ 2 * j + 3 * m := by omega
    simp [cubicSemigroupBasis, h2j0, h2jj, hle]
  have hd_A₀ : iteratedDeriv k (fun w ↦ A₀ (w ^ 3)) 0 =
      ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ i % 3 = 0), b i * D i := by
    have h1 := hexp_weighted (fun _ ↦ 1) A₀ c₀ contDiffAt_const hA₀ hA₀_d
    simp only [one_mul] at h1
    rw [h1]
    have hconv : (∑ m ∈ Finset.range (k + 1),
        c₀ m * iteratedDeriv k (fun w : ℝ ↦ w ^ (3 * m)) 0) =
        ∑ m ∈ Finset.range (k + 1), b (0 + 3 * m) * D (0 + 3 * m) :=
      Finset.sum_congr rfl fun m _ ↦ by simp [c₀, D, hbasis_0 m]
    rw [hconv]
    exact sum_cubic_shift b D (fun i ↦ i % 3 = 0)
      (fun m hm ↦ cubicSemigroupBasis_deriv_lt hU_cd hYU' _ k hm)
      (fun m ↦ by omega) (fun i _ hi ↦ Or.inl ⟨by omega, by omega⟩)
  have hd_A₁ : iteratedDeriv k (fun w ↦ Y w * A₁ (w ^ 3)) 0 =
      ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ i % 3 = j % 3), b i * D i := by
    rw [hexp_weighted Y A₁ c₁ hY hA₁ hA₁_d]
    have hconv : (∑ m ∈ Finset.range (k + 1),
        c₁ m * iteratedDeriv k (fun w ↦ Y w * w ^ (3 * m)) 0) =
        ∑ m ∈ Finset.range (k + 1), b (j + 3 * m) * D (j + 3 * m) :=
      Finset.sum_congr rfl fun m _ ↦ by simp [c₁, D, hbasis_1 m]
    rw [hconv]
    exact sum_cubic_shift b D (fun i ↦ i % 3 = j % 3)
      (fun m hm ↦ cubicSemigroupBasis_deriv_lt hU_cd hYU' _ k hm)
      (fun m ↦ by omega) (fun i _ hi ↦ by
        by_cases hji : j ≤ i
        · exact Or.inl ⟨hji, by omega⟩
        · exact Or.inr (cubicSemigroupCoeff_of_lt (by omega)))
  have hd_A₂ : iteratedDeriv k (fun w ↦ Y w ^ 2 * A₂ (w ^ 3)) 0 =
      ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ i % 3 ≠ 0 ∧ i % 3 ≠ j % 3), b i * D i := by
    rw [hexp_weighted (fun w ↦ Y w ^ 2) A₂ c₂ (hY.pow 2) hA₂ hA₂_d]
    have hconv : (∑ m ∈ Finset.range (k + 1),
        c₂ m * iteratedDeriv k (fun w ↦ Y w ^ 2 * w ^ (3 * m)) 0) =
        ∑ m ∈ Finset.range (k + 1), b (2 * j + 3 * m) * D (2 * j + 3 * m) :=
      Finset.sum_congr rfl fun m _ ↦ by simp [c₂, D, hbasis_2 m]
    rw [hconv]
    have hj_cases : j % 3 = 1 ∨ j % 3 = 2 := by omega
    exact sum_cubic_shift b D (fun i ↦ i % 3 ≠ 0 ∧ i % 3 ≠ j % 3)
      (fun m hm ↦ cubicSemigroupBasis_deriv_lt hU_cd hYU' _ k hm)
      (fun m ↦ ⟨by omega, by omega⟩) (fun i _ hi ↦ by
        by_cases h2ji : 2 * j ≤ i
        · exact Or.inl ⟨h2ji, by rcases hj_cases with hm | hm <;> omega⟩
        · exact Or.inr (cubicSemigroupCoeff_of_lt (by rcases hj_cases with hm | hm <;> omega)))
  have hpart :
      (∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ i % 3 = 0), b i * D i) +
        (∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ i % 3 = j % 3), b i * D i) +
        (∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ i % 3 ≠ 0 ∧ i % 3 ≠ j % 3), b i * D i) =
      ∑ i ∈ Finset.range (k + 1), b i * D i := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> first | omega | ring1
  have hS_cd0 : ContDiffAt ℝ k (fun w ↦ A₀ (w ^ 3)) 0 :=
    (hA₀.comp (contDiff_id.pow 3)).contDiffAt.of_le (coe_nat_le_infty k)
  have hS_cd1 : ContDiffAt ℝ k (fun w ↦ Y w * A₁ (w ^ 3)) 0 :=
    (hY.mul (hA₁.comp (contDiff_id.pow 3)).contDiffAt).of_le (coe_nat_le_infty k)
  have hS_cd2 : ContDiffAt ℝ k (fun w ↦ Y w ^ 2 * A₂ (w ^ 3)) 0 :=
    ((hY.pow 2).mul (hA₂.comp (contDiff_id.pow 3)).contDiffAt).of_le (coe_nat_le_infty k)
  have hgoal_eq :
      (fun w ↦ Y w - w ^ j - A₀ (w ^ 3) - Y w * A₁ (w ^ 3) - Y w ^ 2 * A₂ (w ^ 3)) =
        fun w ↦ F w - (A₀ (w ^ 3) + Y w * A₁ (w ^ 3) + Y w ^ 2 * A₂ (w ^ 3)) := by
    ext w; simp only [F]; ring
  rw [hgoal_eq,
    iteratedDeriv_fun_sub (hF_cd.of_le (coe_nat_le_infty k)) ((hS_cd0.add hS_cd1).add hS_cd2),
    iteratedDeriv_fun_add (hS_cd0.add hS_cd1) hS_cd2, iteratedDeriv_fun_add hS_cd0 hS_cd1,
    hd_A₀, hd_A₁, hd_A₂, hpart, hmatch, sub_self]

end CubicSemigroup

/-! ### 6. Non-Triviality and Sharpness Witnesses -/

/-- Concrete evaluation witness: dividing `t ↦ t ^ 2 * cos t` by `t ^ 2` at `t = 0` yields `1`. -/
theorem divPowZero_two_mul_cos_zero :
    divPowZero 2 (fun t ↦ t ^ 2 * Real.cos t) 0 = 1 := by
  rw [divPowZero_apply_zero]
  have h := (iteratedDeriv_eq_zero_of_eq_pow_mul (k := 2) (f := fun t ↦ t ^ 2 * Real.cos t)
    (g := Real.cos) (t₀ := 0) Real.contDiff_cos.contDiffAt
    (Eventually.of_forall fun t ↦ by simp)).2
  rw [h]
  norm_num [Nat.factorial]

/-- Concrete evaluation witness: `signedCubeRoot 8 = 2`. -/
theorem signedCubeRoot_eight : signedCubeRoot 8 = 2 := by
  calc signedCubeRoot 8 = signedCubeRoot ((2 : ℝ) ^ 3) := by norm_num
    _ = 2 := signedCubeRoot_cube 2

/-- Concrete evaluation witness: `signedCubeRoot (-8) = -2`. -/
theorem signedCubeRoot_neg_eight : signedCubeRoot (-8) = -2 := by
  calc signedCubeRoot (-8) = signedCubeRoot ((-2 : ℝ) ^ 3) := by norm_num
    _ = -2 := signedCubeRoot_cube (-2)

/-- `signedCubeRoot` is not differentiable at `0`: differentiating the identity
`signedCubeRoot (u ^ 3) = u` at `u = 0` would contradict `1 ≠ 0`. -/
theorem not_differentiableAt_signedCubeRoot_zero :
    ¬ DifferentiableAt ℝ signedCubeRoot 0 := by
  intro hd
  let cube : ℝ → ℝ := fun u ↦ u ^ 3
  have hcube : HasDerivAt cube 0 0 := by
    simpa [cube] using hasDerivAt_pow 3 (0 : ℝ)
  have h0 : HasDerivAt signedCubeRoot (deriv signedCubeRoot 0) (cube 0) := by
    simpa [cube] using hd.hasDerivAt
  have hcomp : HasDerivAt (fun u : ℝ ↦ u) (deriv signedCubeRoot 0 * 0) 0 :=
    (h0.comp (0 : ℝ) hcube).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (signedCubeRoot_cube u).symm)
  have heq := (hasDerivAt_id' (0 : ℝ)).unique hcomp
  norm_num at heq

/-- **Sharpness of flatness in `contDiffAt_comp_signedCubeRoot_of_flat`.**
The map `signedCubeRoot` (the pullback along `signedCubeRoot` of the non-flat linear function
`v u = u`) is not `C^1` at `0`. -/
theorem not_contDiffAt_one_signedCubeRoot_zero :
    ¬ ContDiffAt ℝ 1 signedCubeRoot 0 :=
  fun h ↦ not_differentiableAt_signedCubeRoot_zero (h.differentiableAt (by simp))

end ContDiff
