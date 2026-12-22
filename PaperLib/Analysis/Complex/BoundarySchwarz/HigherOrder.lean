module

public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import PaperLib.Analysis.Complex.BoundarySchwarz.Boundary
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Higher-Order Interior and Boundary Schwarz Inequalities

For a holomorphic self-map $f$ of `Metric.ball (0 : ℂ) 1` whose Taylor coefficients vanish up to
order $k - 1$, this module establishes the iterated `dslope` factorization $f(z) = z^k g_k(z)$,
monomial rigidity $|a_k| = 1 \iff f(z) = e^{i \alpha} z^k$, the sharpened higher-order interior
Schwarz bound, and the sharpened higher-order boundary Schwarz inequality
$\|f'(b)\| \ge k + \frac{1 - \|a_k\|}{1 + \|a_k\|}$.

## Main declarations

- `Complex.taylorCoeffZero`, `PaperLib.Complex.originQuotient`,
  `PaperLib.Complex.eq_pow_mul_originQuotient_and_eval_zero`.
- `PaperLib.Complex.norm_taylorCoeffZero_le_one`,
  `PaperLib.Complex.norm_taylorCoeffZero_eq_one_iff`,
  `PaperLib.Complex.monomial_or_norm_lt_pow`.
- `PaperLib.Complex.norm_le_pow_mul_ossermanFactor`,
  `PaperLib.Complex.higher_order_boundary_schwarz_le`,
  `PaperLib.Complex.norm_boundary_deriv_eq_natCast_iff`,
  `PaperLib.Complex.two_le_norm_of_deriv_zero_eq_zero`,
  `PaperLib.Complex.norm_boundary_deriv_eq_two_iff_sq`.

## References

- D. M. Burns and S. G. Krantz, *Rigidity of Holomorphic Mappings and a New Schwarz Lemma at the
  Boundary*, J. Amer. Math. Soc. (1994), DOI `10.1090/s0894-0347-1994-1242454-2`.
- P. R. Mercer, *Sharpened Versions of the Schwarz Lemma*, J. Math. Anal. Appl. (1997),
  DOI `10.1006/jmaa.1997.5217`.
- D. Chelst, *A generalized Schwarz lemma at the boundary*, Proc. Amer. Math. Soc. (2001),
  DOI `10.1090/s0002-9939-01-06144-5`.
- Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992,
  DOI `10.1007/978-3-662-02770-7`.
- J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., Springer, 1978,
  DOI `10.1007/978-1-4612-6313-5`.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate ContDiff Nat Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Origin Taylor coefficients and iterated `dslope` factorization -/

/-- The $k$-fold iterated origin difference quotient
$g_k = (\mathrm{dslope}\;\cdot\;0)^{[k]}(f)$. -/
noncomputable def originQuotient (k : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (Function.swap dslope (0 : ℂ))^[k] f

/-- Definitional unfolding of `originQuotient`. -/
theorem originQuotient_def (k : ℕ) (f : ℂ → ℂ) :
    originQuotient k f = (Function.swap dslope (0 : ℂ))^[k] f := by
  rfl

/-- Zeroth iterated origin quotient $g_0 = f$. -/
@[simp]
theorem originQuotient_zero (f : ℂ → ℂ) : originQuotient 0 f = f := by
  rfl

/-- Successor step $g_{k + 1} = \mathrm{dslope}\;g_k\;0$ for `originQuotient`. -/
theorem originQuotient_succ (k : ℕ) (f : ℂ → ℂ) :
    originQuotient (k + 1) f = dslope (originQuotient k f) 0 := by
  rw [originQuotient_def, originQuotient_def, Function.iterate_succ_apply']

/-- Iterated `dslope` preserves holomorphicity on $B(0, 1)$. -/
theorem differentiableOn_originQuotient (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (originQuotient k f) (ball (0 : ℂ) 1) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [originQuotient_succ]
    exact (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).mpr ih

private lemma iteratedDeriv_succ_mul_id_zero (n : ℕ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    iteratedDeriv (n + 1) (fun z ↦ z * g z) 0 = ((n + 1 : ℕ) : ℂ) * iteratedDeriv n g 0 := by
  induction n generalizing g with
  | zero =>
    rw [iteratedDeriv_one, iteratedDeriv_zero]
    have hg0 : HasDerivAt g (deriv g 0) 0 :=
      (hg.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
    have hprod : HasDerivAt (fun z ↦ z * g z) (1 * g 0 + (0 : ℂ) * deriv g 0) 0 :=
      (hasDerivAt_id' 0).mul hg0
    rw [hprod.deriv]
    simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv_eq : EqOn (deriv (fun w ↦ w * g w)) (fun z ↦ g z + z * deriv g z)
        (ball (0 : ℂ) 1) := by
      intro z hz
      have hgz : HasDerivAt g (deriv g z) z :=
        (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hprod : HasDerivAt (fun w ↦ w * g w) (1 * g z + z * deriv g z) z :=
        (hasDerivAt_id' z).mul hgz
      rw [hprod.deriv, one_mul]
    rw [hderiv_eq.iteratedDeriv_of_isOpen isOpen_ball (n + 1) (mem_ball_self one_pos)]
    have hdg : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) := hg.deriv isOpen_ball
    have hc1 : ContDiffAt ℂ (n + 1 : ℕ) g 0 :=
      ((hg.contDiffOn (n := ∞) isOpen_ball).contDiffAt (ball_mem_nhds 0 one_pos)).of_le (by simp)
    have hc2 : ContDiffAt ℂ (n + 1 : ℕ) (fun z ↦ z * deriv g z) 0 :=
      (((differentiableOn_id.mul hdg).contDiffOn (n := ∞) isOpen_ball).contDiffAt
        (ball_mem_nhds 0 one_pos)).of_le (by simp)
    change iteratedDeriv (n + 1) (g + fun z ↦ z * deriv g z) 0 = _
    rw [iteratedDeriv_add hc1 hc2, ih hdg, ← iteratedDeriv_succ']
    push_cast
    ring

private lemma iteratedDeriv_pow_mul_zero (m : ℕ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    iteratedDeriv m (fun z ↦ z ^ m * g z) 0 = (m ! : ℂ) * g 0 := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have hfun : (fun z ↦ z ^ (m + 1) * g z) = fun z ↦ z * (z ^ m * g z) := by
      ext z
      ring
    have hgm : DifferentiableOn ℂ (fun z ↦ z ^ m * g z) (ball (0 : ℂ) 1) :=
      (differentiableOn_id.pow m).mul hg
    rw [hfun, iteratedDeriv_succ_mul_id_zero m hgm, ih hg, Nat.factorial_succ]
    push_cast
    ring

/-- If the Taylor coefficients $a_0, \dots, a_{k - 1}$ of $f$ vanish, then $f(z) = z^k g_k(z)$ for
every $z \in \mathbb{C}$ and $g_k(0) = a_k$. -/
theorem eq_pow_mul_originQuotient_and_eval_zero (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hvan : ∀ j < k, taylorCoeffZero f j = 0) :
    (∀ z : ℂ, f z = z ^ k * originQuotient k f z) ∧
      originQuotient k f 0 = taylorCoeffZero f k := by
  induction k with
  | zero =>
    refine ⟨fun z ↦ by simp, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨hfac_k, heval_k⟩ := ih fun j hj ↦ hvan j (Nat.lt_succ_of_lt hj)
    have hgk_zero : originQuotient k f 0 = 0 := by
      rw [heval_k]
      exact hvan k (Nat.lt_succ_self k)
    have hfac_succ : ∀ z : ℂ, f z = z ^ (k + 1) * originQuotient (k + 1) f z := by
      intro z
      rw [hfac_k z, originQuotient_succ]
      have hstep := sub_smul_dslope_of_zero hgk_zero z
      rw [sub_zero, smul_eq_mul] at hstep
      rw [← hstep]
      ring
    refine ⟨hfac_succ, ?_⟩
    have hf_eq : f = fun z ↦ z ^ (k + 1) * originQuotient (k + 1) f z := funext hfac_succ
    have hg_diff := differentiableOn_originQuotient (k + 1) hf
    have hiter := iteratedDeriv_pow_mul_zero (k + 1) hg_diff
    rw [← hf_eq] at hiter
    have hfact_ne : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [taylorCoeffZero_def, hiter, mul_div_cancel_left₀ _ hfact_ne]

/-! ### Higher-order Schwarz dichotomy and sharpened interior Schwarz bound -/

/-- Maximum-modulus unit-disk bound for `originQuotient k f` when $f$ maps $B(0, 1)$ into
$B(0, 1)$ and $a_0 = \dots = a_{k - 1} = 0$. -/
theorem mapsTo_originQuotient_closedBall (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hvan : ∀ j < k, taylorCoeffZero f j = 0) :
    MapsTo (originQuotient k f) (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  obtain ⟨hfac, _⟩ := eq_pow_mul_originQuotient_and_eval_zero k hf hvan
  have hg_diff := differentiableOn_originQuotient k hf
  intro z hz
  rw [mem_closedBall_zero_iff]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hioo : Ioo (max ‖z‖ (1 / 2)) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi (max ‖z‖ (1 / 2)), isOpen_Ioi.mem_nhds (max_lt hz_lt (by norm_num)),
        fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  have hlim : Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (r ^ k)⁻¹) 1 :=
      (continuousAt_id.pow k).inv₀ (by simp)
    have h1 : ((1 : ℝ) ^ k)⁻¹ = 1 := by simp
    have hlim' := (hc.continuousWithinAt (s := Iio 1)).tendsto
    rwa [h1] at hlim'
  refine ge_of_tendsto hlim ?_
  filter_upwards [hioo] with r hr
  have hr_gt_z : ‖z‖ < r := lt_of_le_of_lt (le_max_left _ _) hr.1
  have hr_pos : 0 < r := lt_trans (by norm_num) (lt_of_le_of_lt (le_max_right _ _) hr.1)
  have hcl_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr.2
  have hdcc : DiffContOnCl ℂ (originQuotient k f) (ball (0 : ℂ) r) :=
    ⟨hg_diff.mono (ball_subset_closedBall.trans hcl_sub),
      hg_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hcl_sub)⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdcc ?_
    (subset_closure (mem_ball_zero_iff.mpr hr_gt_z))
  intro w hw
  have hw_sp : w ∈ sphere (0 : ℂ) r := frontier_ball_subset_sphere hw
  have hw_norm : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw_sp
  have hw_ball : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hw_norm]
    exact hr.2
  have hfw_le : ‖f w‖ ≤ 1 := (mem_ball_zero_iff.mp (hmaps hw_ball)).le
  rw [hfac w, norm_mul, norm_pow, hw_norm] at hfw_le
  have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
  rw [← mul_one (r ^ k)⁻¹, le_inv_mul_iff₀ hrk_pos]
  exact hfw_le

/-- Classical higher-order Schwarz coefficient bound: if $f$ maps $B(0, 1)$ into $B(0, 1)$ and
$a_0 = \dots = a_{k - 1} = 0$, then $\|a_k\| \le 1$. -/
theorem norm_taylorCoeffZero_le_one (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hvan : ∀ j < k, taylorCoeffZero f j = 0) :
    ‖taylorCoeffZero f k‖ ≤ 1 := by
  obtain ⟨_, heval⟩ := eq_pow_mul_originQuotient_and_eval_zero k hf hvan
  rw [← heval]
  exact mem_closedBall_zero_iff.mp
    (mapsTo_originQuotient_closedBall k hf hmaps hvan (mem_ball_self one_pos))

/-- Exact monomial rigidity in the higher-order Schwarz lemma ($k \ge 1$): if
$a_0 = \dots = a_{k - 1} = 0$, then $\|a_k\| = 1$ if and only if $f(z) = e^{i \alpha} z^k$ on
$B(0, 1)$ for some real angle $\alpha$. -/
theorem norm_taylorCoeffZero_eq_one_iff (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hvan : ∀ j < k, taylorCoeffZero f j = 0) :
    ‖taylorCoeffZero f k‖ = 1 ↔
      ∃ α : ℝ, EqOn f (fun z ↦ Complex.exp ((α : ℂ) * Complex.I) * z ^ k) (ball (0 : ℂ) 1) := by
  obtain ⟨hfac, heval⟩ := eq_pow_mul_originQuotient_and_eval_zero k hf hvan
  have hg_diff := differentiableOn_originQuotient k hf
  have hg_maps := mapsTo_originQuotient_closedBall k hf hmaps hvan
  constructor
  · intro heq1
    have hg0_norm : ‖originQuotient k f 0‖ = 1 := by rwa [heval]
    have hmax : IsMaxOn (norm ∘ originQuotient k f) (ball (0 : ℂ) 1) 0 := fun w hw ↦ by
      simp only [Function.comp_apply, hg0_norm]
      exact mem_closedBall_zero_iff.mp (hg_maps hw)
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_diff (mem_ball_self one_pos) hmax
    set u : ℂ := originQuotient k f 0
    refine ⟨u.arg, fun z hz ↦ ?_⟩
    have hexp : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rwa [hg0_norm, Complex.ofReal_one, one_mul] at h
    rw [hfac z, hconst hz, Function.const_apply, hexp, mul_comm]
  · rintro ⟨α, heq_on⟩
    let c : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I α
    have hiter_eq : iteratedDeriv k f 0 = iteratedDeriv k (fun z ↦ z ^ k * c) 0 := by
      have heq_on' : EqOn f (fun z ↦ z ^ k * c) (ball (0 : ℂ) 1) :=
        heq_on.trans fun z _ ↦ mul_comm c (z ^ k)
      exact heq_on'.iteratedDeriv_of_isOpen isOpen_ball k (mem_ball_self one_pos)
    have hpow_c := iteratedDeriv_pow_mul_zero k (differentiableOn_const c)
    rw [taylorCoeffZero_def, hiter_eq, hpow_c]
    have hfact_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_div_cancel_left₀ _ hfact_ne]
    exact hc_norm

/-- Higher-order Schwarz dichotomy ($k \ge 1$): under $a_0 = \dots = a_{k - 1} = 0$, either
$f(z) = e^{i \alpha} z^k$ on $B(0, 1)$, or else $\|f(z)\| < \|z\|^k$ for every nonzero
$z \in B(0, 1)$. -/
theorem monomial_or_norm_lt_pow (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hvan : ∀ j < k, taylorCoeffZero f j = 0) :
    (∃ α : ℝ, EqOn f (fun z ↦ Complex.exp ((α : ℂ) * Complex.I) * z ^ k) (ball (0 : ℂ) 1)) ∨
      ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖f z‖ < ‖z‖ ^ k := by
  by_cases hmono : ∃ α : ℝ,
      EqOn f (fun z ↦ Complex.exp ((α : ℂ) * Complex.I) * z ^ k) (ball (0 : ℂ) 1)
  · exact Or.inl hmono
  · refine Or.inr fun z hz hz0 ↦ ?_
    obtain ⟨hfac, heval⟩ := eq_pow_mul_originQuotient_and_eval_zero k hf hvan
    have hg_diff := differentiableOn_originQuotient k hf
    have hg_maps := mapsTo_originQuotient_closedBall k hf hmaps hvan
    have hgz_le : ‖originQuotient k f z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hg_maps hz)
    have hgz_lt : ‖originQuotient k f z‖ < 1 := by
      refine lt_of_le_of_ne hgz_le fun hgz_eq ↦ hmono ?_
      have hmax : IsMaxOn (norm ∘ originQuotient k f) (ball (0 : ℂ) 1) z := fun w hw ↦ by
        simp only [Function.comp_apply, hgz_eq]
        exact mem_closedBall_zero_iff.mp (hg_maps hw)
      have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_diff hz hmax (mem_ball_self one_pos)
      simp only [Function.comp_apply, Function.const_apply, hgz_eq, heval] at hconst
      exact (norm_taylorCoeffZero_eq_one_iff k hf hmaps hvan).mp hconst
    rw [hfac z, norm_mul, norm_pow]
    have hzk_pos : 0 < ‖z‖ ^ k := pow_pos (norm_pos_iff.mpr hz0) k
    calc
      ‖z‖ ^ k * ‖originQuotient k f z‖ < ‖z‖ ^ k * 1 := mul_lt_mul_of_pos_left hgz_lt hzk_pos
      _ = ‖z‖ ^ k := mul_one _

/-- **Sharpened higher-order interior Schwarz inequality**: if $f : B(0, 1) \to B(0, 1)$ is
holomorphic and $a_0 = \dots = a_{k - 1} = 0$, then for every $z \in B(0, 1)$,
$$\|f(z)\| \le \|z\|^k \frac{\|z\| + \|a_k\|}{1 + \|a_k\| \|z\|}.$$ -/
theorem norm_le_pow_mul_ossermanFactor (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hvan : ∀ j < k, taylorCoeffZero f j = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤
      ‖z‖ ^ k * ((‖z‖ + ‖taylorCoeffZero f k‖) / (1 + ‖taylorCoeffZero f k‖ * ‖z‖)) := by
  obtain ⟨hfac, heval⟩ := eq_pow_mul_originQuotient_and_eval_zero k hf hvan
  have hg_diff := differentiableOn_originQuotient k hf
  have hg_maps := mapsTo_originQuotient_closedBall k hf hmaps hvan
  have hg_bound := norm_le_add_div_one_add_mul hg_diff hg_maps hz
  rw [heval] at hg_bound
  rw [hfac z, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left hg_bound (pow_nonneg (norm_nonneg z) k)

/-! ### Sharpened higher-order boundary Schwarz inequality and $k = 2$ specialization -/

/-- **Sharpened higher-order boundary Schwarz inequality**: if $f : B(0, 1) \to B(0, 1)$ is
holomorphic with $a_0 = \dots = a_{k - 1} = 0$, and at some unimodular boundary point $b$
($\|b\| = 1$) has $\|f(b)\| = 1$ and complex derivative $f'$ along $B(0, 1)$, then
$$\|f'\| \ge k + \frac{1 - \|a_k\|}{1 + \|a_k\|}.$$ -/
theorem higher_order_boundary_schwarz_le (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hvan : ∀ j < k, taylorCoeffZero f j = 0)
    {b f' : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    (k : ℝ) + (1 - ‖taylorCoeffZero f k‖) / (1 + ‖taylorCoeffZero f k‖) ≤ ‖f'‖ := by
  let a : ℝ := ‖taylorCoeffZero f k‖
  have ha_nonneg : 0 ≤ a := norm_nonneg _
  have h1a_pos : 0 < 1 + a := by positivity
  let ψ : ℝ → ℝ := fun t ↦ t ^ k * ((t + a) / (1 + a * t))
  have hψ1 : ψ 1 = 1 := by
    dsimp only [ψ]
    rw [one_pow, one_mul, mul_one, div_self h1a_pos.ne']
  have hψ_deriv : HasDerivAt ψ ((k : ℝ) + (1 - a) / (1 + a)) 1 := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * (1 : ℝ) ^ (k - 1)) 1 :=
      hasDerivAt_pow k 1
    have hnum : HasDerivAt (fun t : ℝ ↦ t + a) 1 1 := (hasDerivAt_id' (1 : ℝ)).add_const a
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a 1 := by
      simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul a).const_add 1
    have hden_ne : 1 + a * (1 : ℝ) ≠ 0 := by linarith
    have hquot := hnum.div hden hden_ne
    have hprod : HasDerivAt ψ
        (((k : ℝ) * (1 : ℝ) ^ (k - 1)) * (((1 : ℝ) + a) / (1 + a * 1)) +
          (1 : ℝ) ^ k * ((1 * (1 + a * 1) - (1 + a) * a) / (1 + a * 1) ^ 2)) 1 :=
      hpow.mul hquot
    refine hprod.congr_deriv ?_
    simp only [one_pow, mul_one, one_mul]
    rw [div_self h1a_pos.ne', mul_one]
    congr 1
    have hfac : 1 + a - (1 + a) * a = (1 - a) * (1 + a) := by ring
    rw [hfac, sq, mul_div_mul_right _ _ h1a_pos.ne']
  have hψ_slope : Tendsto (fun t : ℝ ↦ (1 - ψ t) / (1 - t)) (𝓝[<] 1)
      (𝓝 ((k : ℝ) + (1 - a) / (1 + a))) := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hψ_deriv).mono_left
      (nhdsWithin_mono 1 fun t (ht : t ∈ Iio 1) ↦ ht.ne)
    refine hsl.congr fun t ↦ ?_
    rw [slope_def_field, hψ1]
    have : (ψ t - 1) / (t - 1) = (1 - ψ t) / (1 - t) := by
      by_cases ht1 : t = 1
      · subst ht1; simp
      · have h1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
        have h2 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
        rw [div_eq_div_iff h1 h2]
        ring
    exact this
  have hrad := (tendsto_radial_slope_of_hasDerivWithinAt_ball hb hdf).norm
  have hioo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  refine le_of_tendsto_of_tendsto hψ_slope hrad ?_
  filter_upwards [hioo] with t ht
  have htb_norm : ‖(t : ℂ) * b‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, hb, mul_one]
  have htb_ball : (t : ℂ) * b ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, htb_norm]
    exact ht.2
  have hint := norm_le_pow_mul_ossermanFactor k hf hmaps hvan htb_ball
  rw [htb_norm] at hint
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hden_tb : ‖((t : ℂ) - 1) * b‖ = 1 - t := by
    rw [norm_mul, hb, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm, abs_of_pos h1t_pos]
  rw [norm_div, hden_tb]
  refine div_le_div_of_nonneg_right ?_ h1t_pos.le
  have htri : ‖f b‖ - ‖f ((t : ℂ) * b)‖ ≤ ‖f b - f ((t : ℂ) * b)‖ :=
    norm_sub_norm_le (f b) (f ((t : ℂ) * b))
  rw [hfb, norm_sub_rev] at htri
  dsimp only [ψ, a]
  linarith

/-- Higher-order boundary magnification bound ($k \ge 1$): under $a_0 = \dots = a_{k - 1} = 0$,
$\|f'(b)\| \ge k$. -/
theorem natCast_le_norm_boundary_deriv {k : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hvan : ∀ j < k, taylorCoeffZero f j = 0)
    {b f' : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    (k : ℝ) ≤ ‖f'‖ := by
  have hak_le : ‖taylorCoeffZero f k‖ ≤ 1 := norm_taylorCoeffZero_le_one k hf hmaps hvan
  have hnonneg : 0 ≤ (1 - ‖taylorCoeffZero f k‖) / (1 + ‖taylorCoeffZero f k‖) :=
    div_nonneg (sub_nonneg.mpr hak_le) (by positivity)
  linarith [higher_order_boundary_schwarz_le k hf hmaps hvan hb hfb hdf]

/-- Exact monomial equality characterization for $\|f'(b)\| = k$: under
$a_0 = \dots = a_{k - 1} = 0$, $\|f'\| = k$ if and only if $f(z) = e^{i \alpha} z^k$
on $B(0, 1)$. -/
theorem norm_boundary_deriv_eq_natCast_iff (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hvan : ∀ j < k, taylorCoeffZero f j = 0)
    {b f' : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    ‖f'‖ = (k : ℝ) ↔
      ∃ α : ℝ, EqOn f (fun z ↦ Complex.exp ((α : ℂ) * Complex.I) * z ^ k) (ball (0 : ℂ) 1) := by
  constructor
  · intro heq
    have hbound := higher_order_boundary_schwarz_le k hf hmaps hvan hb hfb hdf
    have hak_le : ‖taylorCoeffZero f k‖ ≤ 1 := norm_taylorCoeffZero_le_one k hf hmaps hvan
    have hpos : 0 < 1 + ‖taylorCoeffZero f k‖ := by positivity
    have hfrac_le : (1 - ‖taylorCoeffZero f k‖) / (1 + ‖taylorCoeffZero f k‖) ≤ 0 := by linarith
    have hfrac_ge : 0 ≤ (1 - ‖taylorCoeffZero f k‖) / (1 + ‖taylorCoeffZero f k‖) :=
      div_nonneg (sub_nonneg.mpr hak_le) hpos.le
    have hfrac_eq : (1 - ‖taylorCoeffZero f k‖) / (1 + ‖taylorCoeffZero f k‖) = 0 :=
      le_antisymm hfrac_le hfrac_ge
    have hnum_eq : 1 - ‖taylorCoeffZero f k‖ = 0 := (div_eq_zero_iff.mp hfrac_eq).resolve_right
      hpos.ne'
    exact (norm_taylorCoeffZero_eq_one_iff k hf hmaps hvan).mp (by linarith)
  · rintro ⟨α, heq_on⟩
    let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
    -- Radial limit determines `f b = u * b ^ k`.
    have hioo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
    have hrad_ball : Tendsto (fun t : ℝ ↦ (t : ℂ) * b) (𝓝[<] 1) (𝓝[ball (0 : ℂ) 1] b) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc1 : Continuous fun t : ℝ ↦ (t : ℂ) * b :=
          Complex.continuous_ofReal.mul continuous_const
        simpa using (hc1.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
      · filter_upwards [hioo] with t ht
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
          hb, mul_one]
        exact ht.2
    have hlim1 := hdf.continuousWithinAt.tendsto.comp hrad_ball
    have hlim2 : Tendsto (fun t : ℝ ↦ f ((t : ℂ) * b)) (𝓝[<] 1) (𝓝 (u * b ^ k)) := by
      have hc2 : Continuous fun t : ℝ ↦ u * ((t : ℂ) * b) ^ k :=
        continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).pow k)
      have hlim : Tendsto (fun t : ℝ ↦ u * ((t : ℂ) * b) ^ k) (𝓝[<] 1) (𝓝 (u * b ^ k)) := by
        simpa using (hc2.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
      refine hlim.congr' ?_
      filter_upwards [hioo] with t ht
      have hmem : (t : ℂ) * b ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
          hb, mul_one]
        exact ht.2
      exact (heq_on hmem).symm
    have hfb_eq : f b = u * b ^ k := tendsto_nhds_unique hlim1 hlim2
    have hd_mono : HasDerivWithinAt f (u * ((k : ℂ) * b ^ (k - 1))) (ball (0 : ℂ) 1) b := by
      have hp : HasDerivAt (fun z : ℂ ↦ u * z ^ k) (u * ((k : ℂ) * b ^ (k - 1))) b := by
        simpa using ((hasDerivAt_id' b).pow k).const_mul u
      exact hp.hasDerivWithinAt.congr heq_on hfb_eq
    rw [hasDerivWithinAt_ball_unique hb hdf hd_mono, norm_mul, norm_mul, hu, norm_pow, hb,
      one_pow, mul_one, one_mul, Complex.norm_natCast]

/-- Critical-point boundary Schwarz bound: if $f$ is a Schwarz map with $f'(0) = 0$, then at any
boundary point $b$ ($\|b\| = 1$) with $\|f(b)\| = 1$ and boundary derivative $f'$,
$\|f'\| \ge 2$. -/
theorem two_le_norm_of_deriv_zero_eq_zero {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    (hf'0 : deriv f 0 = 0) {b f' : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    2 ≤ ‖f'‖ := by
  have h := two_div_le_norm_of_hasDerivWithinAt_ball hf hb hfb hdf
  rwa [hf'0, norm_zero, add_zero, div_one] at h

/-- Exact quadratic monomial characterization of $\|f'(b)\| = 2$ when $f(0) = f'(0) = 0$. -/
theorem norm_boundary_deriv_eq_two_iff_sq {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    (hf'0 : deriv f 0 = 0) {b f' : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    ‖f'‖ = 2 ↔
      ∃ α : ℝ, EqOn f (fun z ↦ Complex.exp ((α : ℂ) * Complex.I) * z ^ 2) (ball (0 : ℂ) 1) := by
  have hvan : ∀ j < 2, taylorCoeffZero f j = 0 := by
    intro j hj
    interval_cases j
    · simpa using hf.map_zero
    · simpa using hf'0
  simpa using norm_boundary_deriv_eq_natCast_iff 2 hf.differentiableOn
    hf.mapsTo hvan hb hfb hdf

/-- Strict inequality $\|f'(b)\| > 2$ when $f(0) = f'(0) = 0$ unless $f(z) = e^{i \alpha} z^2$. -/
theorem two_lt_norm_of_deriv_zero_eq_zero_of_not_sq {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    (hf'0 : deriv f 0 = 0)
    (hnot_sq : ¬ ∃ α : ℝ,
      EqOn f (fun z ↦ Complex.exp ((α : ℂ) * Complex.I) * z ^ 2) (ball (0 : ℂ) 1))
    {b f' : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    2 < ‖f'‖ := by
  refine lt_of_le_of_ne (two_le_norm_of_deriv_zero_eq_zero hf hf'0 hb hfb hdf) fun heq ↦ hnot_sq ?_
  exact (norm_boundary_deriv_eq_two_iff_sq hf hf'0 hb hfb hdf).mp heq.symm

end PaperLib.Complex
