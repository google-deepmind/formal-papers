module

public import PaperLib.Dynamics.Complex.ClassKClassification.RationalJulia

import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Perfect
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Infinitude, Iterate Invariance, Blowing-Up, and Perfection of Class $\mathbb{K}$ Julia Sets

This module completes the infinitude, iterate-invariance, blowing-up, perfection, and local
uncountability theory of $\mathcal{J}(E, f)$ for non-Möbius maps $f$ of class $\mathbb{K}$:

1. **Exclusion of two-point Julia sets and unconditional infinitude**:
   `Dynamics.IsClassK.nonempty_sphereJuliaSet_core` and `Dynamics.IsClassK.infinite_sphereJuliaSet`
   by lifting punctured-plane Fatou domains $\mathbb{C} \setminus \{0\}$ via `Complex.exp` to
   transcendental entire functions, establishing infinitely many second-iterate fixed points in
   $\mathbb{C} \setminus \{0\}$, and contradicting meromorphic Great Picard at $\infty$.
2. **Fatou and Julia iterate invariance**:
   `Dynamics.IsClassK.sphereFatouSet_iterate_eq_core` and
   `Dynamics.IsClassK.sphereJuliaSet_iterate_eq_core`.
3. **Blowing-up property, perfection, and local uncountability**:
   `Dynamics.IsClassK.exists_iterate_mem_of_three`,
   `Dynamics.IsClassK.ncard_compl_biUnion_image_iterate_le_two`,
   `Dynamics.IsClassK.perfect_sphereJuliaSet_core`, and
   `Dynamics.IsClassK.not_countable_inter_sphereJuliaSet`.

## Main declarations

* `Dynamics.IsClassK.nonempty_sphereJuliaSet_core`, `Dynamics.IsClassK.infinite_sphereJuliaSet`
* `Dynamics.IsClassK.sphereFatouSet_iterate_eq_core`,
  `Dynamics.IsClassK.sphereJuliaSet_iterate_eq_core`
* `Dynamics.IsClassK.exists_iterate_mem_of_three`,
  `Dynamics.IsClassK.ncard_compl_biUnion_image_iterate_le_two`,
  `Dynamics.IsClassK.perfect_sphereJuliaSet_core`,
  `Dynamics.IsClassK.not_countable_inter_sphereJuliaSet`
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped ContDiff Manifold OnePoint

section JuliaInfinite

private lemma not_ncard_sphereJuliaSet_eq_two {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hE : E.Nonempty) (hfin : (sphereJuliaSet E f).Finite) :
    (sphereJuliaSet E f).ncard ≠ 2 := by
  classical
  intro hcard2
  obtain ⟨z₀, hz₀E⟩ := hE
  have hz₀J : z₀ ∈ sphereJuliaSet E f := singularitySet_subset_sphereJuliaSet E f hz₀E
  have hex_p₁ : ∃ p₁ ∈ sphereJuliaSet E f, p₁ ≠ z₀ := by
    by_contra hall
    push Not at hall
    have hsub : sphereJuliaSet E f = {z₀} :=
      Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (hall x hx))
        (singleton_subset_iff.mpr hz₀J)
    rw [hsub, ncard_singleton] at hcard2
    omega
  obtain ⟨p₁, hp₁J, hp₁_ne⟩ := hex_p₁
  obtain ⟨m, -, hm0, hminf⟩ := OnePoint.exists_smul_zero_infty_eq hp₁_ne
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m⁻¹
  let E' : Set (OnePoint ℂ) := hm '' E
  let f' : OnePoint ℂ → OnePoint ℂ := hm ∘ f ∘ hm.symm
  have hf' : IsClassK E' f' := hf.conj_smul m⁻¹
  have hinf_E' : (∞ : OnePoint ℂ) ∈ E' := ⟨z₀, hz₀E, by simp [hm, ← hminf]⟩
  have hJ'_eq : sphereJuliaSet E' f' = {((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} := by
    have h0_J' : ((0 : ℂ) : OnePoint ℂ) ∈ sphereJuliaSet E' f' := by
      rw [sphereJuliaSet_conj_smul]
      exact ⟨p₁, hp₁J, by simp [← hm0]⟩
    have hinf_J' : (∞ : OnePoint ℂ) ∈ sphereJuliaSet E' f' :=
      singularitySet_subset_sphereJuliaSet E' f' hinf_E'
    have hpair_sub : ({((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} : Set (OnePoint ℂ)) ⊆
        sphereJuliaSet E' f' := by
      rintro x (rfl | rfl)
      · exact h0_J'
      · exact hinf_J'
    have hJ'_fin : (sphereJuliaSet E' f').Finite := by
      rw [sphereJuliaSet_conj_smul]
      exact hfin.image hm
    have hJ'_card : (sphereJuliaSet E' f').ncard = 2 := by
      rw [sphereJuliaSet_conj_smul, Set.ncard_image_of_injective _ hm.injective, hcard2]
    exact (Set.eq_of_subset_of_ncard_le hpair_sub
      (by rw [hJ'_card, ncard_pair (OnePoint.coe_ne_infty 0)]) hJ'_fin).symm
  let U_c : Set ℂ := {z : ℂ | z ≠ 0}
  have hUc_open : IsOpen U_c := isOpen_ne
  have hUc_conn : IsPreconnected U_c := by
    have hsp_conn : IsPreconnected ({((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)}ᶜ :
        Set (OnePoint ℂ)) :=
      isPreconnected_compl_of_countable_onePoint ((finite_singleton _).insert _).countable
    have him : OnePoint.affineChart '' ({((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)}ᶜ :
        Set (OnePoint ℂ)) = U_c := by
      ext z
      simp only [mem_image, mem_compl_iff, mem_insert_iff, mem_singleton_iff, U_c, Set.mem_ofPred]
      refine ⟨?_, fun hz ↦ ⟨(z : OnePoint ℂ),
        not_or.mpr ⟨OnePoint.coe_injective.ne hz, OnePoint.coe_ne_infty z⟩,
        OnePoint.affineChart_coe z⟩⟩
      rintro ⟨x, hx, rfl⟩
      obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (not_or.mp hx).2
      rw [OnePoint.affineChart_coe]
      exact fun hw0 ↦ (not_or.mp hx).1 (congrArg _ hw0)
    rw [← him]
    exact hsp_conn.image _ (OnePoint.affineChart.continuousOn_toFun.mono fun _ hx ↦ by
      rw [OnePoint.affineChart_source, mem_compl_singleton_iff]
      exact fun h ↦ hx (Or.inr h))
  have hF'_eq : sphereFatouSet E' f' = OnePoint.some '' U_c := by
    rw [← compl_sphereJuliaSet E' f', hJ'_eq]
    ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe z =>
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe,
        OnePoint.coe_ne_infty, or_false, mem_image, U_c, Set.mem_ofPred]
      refine ⟨fun hz ↦ ⟨z, hz, rfl⟩, ?_⟩
      rintro ⟨w, hw, rfl⟩
      exact hw
  let f₀ : ℂ → ℂ := fun z ↦ OnePoint.affineChart (f' (z : OnePoint ℂ))
  have hf₀_spec : ∀ z ∈ U_c, f₀ z ∈ U_c ∧ f' (z : OnePoint ℂ) = (f₀ z : OnePoint ℂ) := by
    intro z hz
    have hfz : f' (z : OnePoint ℂ) ∈ OnePoint.some '' U_c :=
      hF'_eq ▸ hf'.mapsTo_sphereFatouSet (hF'_eq ▸ ⟨z, hz, rfl⟩)
    obtain ⟨w, hw, hw_eq⟩ := hfz
    refine ⟨?_, ?_⟩
    · simpa [f₀, ← hw_eq] using hw
    · simp [f₀, ← hw_eq]
  have hf₀_diff : DifferentiableOn ℂ f₀ U_c := fun z hz ↦ by
    have hzEc : (z : OnePoint ℂ) ∈ E'ᶜ :=
      sphereFatouSet_subset_compl E' f' (hF'_eq ▸ ⟨z, hz, rfl⟩)
    have hmd_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ f' (w : OnePoint ℂ)) z :=
      (hf'.mdifferentiableAt hzEc).comp z
        (OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id)
    have hev : (fun w : ℂ ↦ f' (w : OnePoint ℂ)) =ᶠ[𝓝 z] fun w ↦ (f₀ w : OnePoint ℂ) := by
      filter_upwards [hUc_open.mem_nhds hz] with w hw
      exact (hf₀_spec w hw).2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (OnePoint.mdifferentiableAt_coe_comp_iff.mp (hmd_at.congr_of_eventuallyEq hev.symm))
      ).differentiableWithinAt
  -- Lift `w ↦ f₀ (Complex.exp w)` to an entire function `F : ℂ → ℂ`.
  have hsc_univ : IsSimplyConnected (Set.univ : Set ℂ) := by
    have : ContractibleSpace (Set.univ : Set ℂ) :=
      Convex.contractibleSpace convex_univ univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  have hg_exp_diff : DifferentiableOn ℂ (fun w : ℂ ↦ f₀ (Complex.exp w)) Set.univ :=
    hf₀_diff.comp Complex.differentiable_exp.differentiableOn fun w _ ↦ Complex.exp_ne_zero w
  have hg_exp_nz : (0 : ℂ) ∉ (fun w : ℂ ↦ f₀ (Complex.exp w)) '' Set.univ := by
    rintro ⟨w, -, hw0⟩
    exact (hf₀_spec (Complex.exp w) (Complex.exp_ne_zero w)).1 hw0
  obtain ⟨F, hF_diff_on, hF_eq_on⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc_univ isOpen_univ hg_exp_diff hg_exp_nz
  have hF_diff : Differentiable ℂ F := differentiableOn_univ.mp hF_diff_on
  have hF_exp : ∀ w : ℂ, Complex.exp (F w) = f₀ (Complex.exp w) :=
    fun w ↦ hF_eq_on (mem_univ w)
  let τ : ℂ := 2 * Real.pi * Complex.I
  have hτ_nz : τ ≠ 0 := by simp [τ, Real.pi_ne_zero, Complex.I_ne_zero]
  -- Periodicity `F (w + τ) = F w + k * τ` for a single `k : ℤ`.
  have hex_k : ∃ k : ℤ, ∀ w : ℂ, F (w + τ) = F w + (k : ℂ) * τ := by
    have h0_exp : Complex.exp (F (0 + τ)) = Complex.exp (F 0) := by
      rw [hF_exp, hF_exp, zero_add, Complex.exp_two_pi_mul_I, Complex.exp_zero]
    obtain ⟨k, hk0⟩ := Complex.exp_eq_exp_iff_exists_int.mp h0_exp
    refine ⟨k, fun w ↦ ?_⟩
    -- Continuous function `q(w) := (F (w + τ) - F w) / τ` takes values in `ℤ`!
    let q_per (u : ℂ) : ℂ := (F (u + τ) - F u) / τ
    have hq_cont : Continuous q_per :=
      ((hF_diff.continuous.comp (continuous_id.add continuous_const)).sub
        hF_diff.continuous).div_const τ
    have hq_int : ∀ u : ℂ, ∃ m : ℤ, q_per u = (m : ℂ) := fun u ↦ by
      have hu_exp : Complex.exp (F (u + τ)) = Complex.exp (F u) := by
        rw [hF_exp, hF_exp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hu_exp
      refine ⟨m, ?_⟩
      rw [div_eq_iff hτ_nz]
      linear_combination hm
    -- Any two integer values have distance `≥ 1`, so `q_per` is locally constant on connected `ℂ`!
    have hq_lconst : IsLocallyConstant q_per := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro u
      filter_upwards [Metric.tendsto_nhds.mp hq_cont.continuousAt.tendsto (1 / 2)
        (by norm_num)] with v hv
      obtain ⟨m_u, hmu⟩ := hq_int u
      obtain ⟨m_v, hmv⟩ := hq_int v
      rw [hmv, hmu] at hv ⊢
      have hd : ‖((m_v : ℂ) - (m_u : ℂ))‖ < 1 / 2 := by simpa [dist_eq_norm] using hv
      rw [← Int.cast_sub, Complex.norm_intCast] at hd
      have hsub0 : m_v - m_u = 0 := by
        by_contra hne0
        have hge1 : (1 : ℝ) ≤ |((m_v - m_u : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs hne0
        linarith
      rw [sub_eq_zero.mp hsub0]
    have hq_eq0 : q_per w = q_per 0 := by
      have hclop : IsClopen (q_per ⁻¹' {q_per 0}) :=
        ⟨isClosed_singleton.preimage hq_cont, hq_lconst {q_per 0}⟩
      have huniv : q_per ⁻¹' {q_per 0} = Set.univ := hclop.eq_univ ⟨0, rfl⟩
      have hw_mem : w ∈ q_per ⁻¹' {q_per 0} := by
        rw [huniv]
        exact mem_univ w
      exact mem_singleton_iff.mp hw_mem
    have hq0 : q_per 0 = (k : ℂ) := by
      dsimp only [q_per]
      rw [div_eq_iff hτ_nz]
      linear_combination hk0
    have hqw : (F (w + τ) - F w) / τ = (k : ℂ) := hq_eq0.trans hq0
    linear_combination (div_eq_iff hτ_nz).mp hqw
  obtain ⟨k_per, hk_per⟩ := hex_k
  -- `F` is transcendental entire (otherwise `F w = k_per * w + β`, making `f₀ z = c * z ^ k_per`
  -- omit `3` values near `∞ ∈ E'`, contradicting `exists_mem_inter_compl_eq_of_three`!).
  have hF_tr : Complex.IsTranscendentalEntire F := by
    rw [Complex.isTranscendentalEntire_iff]
    refine ⟨hF_diff, ?_⟩
    intro P hP
    -- `deriv F` is a polynomial `P.derivative.eval` satisfying `deriv F (w + τ) = deriv F w`!
    have hderiv_per : ∀ n : ℕ, P.derivative.eval ((n : ℂ) * τ) = P.derivative.eval 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : ∀ w : ℂ, deriv F (w + τ) = deriv F w := fun w ↦ by
          have h1 : deriv (fun u ↦ F (u + τ)) w = deriv F (w + τ) :=
            deriv_comp_add_const F τ w
          have h2 : (fun u ↦ F (u + τ)) = fun u ↦ F u + (k_per : ℂ) * τ := funext hk_per
          rw [h2, deriv_add_const] at h1
          exact h1.symm
        have hder_P : ∀ u : ℂ, P.derivative.eval u = deriv F u := fun u ↦ by
          rw [hP, P.deriv]
        rw [Nat.cast_succ, add_one_mul, hder_P, hstep, ← hder_P, ih]
    -- A polynomial taking the same value at infinitely many points `(n : ℂ) * τ` is constant!
    have hP'_const : P.derivative = Polynomial.C (P.derivative.eval 0) := by
      by_contra hne_C
      have hsub_nz : P.derivative - Polynomial.C (P.derivative.eval 0) ≠ 0 :=
        sub_ne_zero.mpr hne_C
      have hfin_roots : {w : ℂ |
          (P.derivative - Polynomial.C (P.derivative.eval 0)).eval w = 0}.Finite :=
        (P.derivative - Polynomial.C (P.derivative.eval 0)).roots.toFinset.finite_toSet.subset
          fun w hw ↦ by
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_nz]
            exact hw
      have hinf_pts : (Set.range fun n : ℕ ↦ (n : ℂ) * τ).Infinite :=
        Set.infinite_range_of_injective fun i j hij ↦
          Nat.cast_injective (mul_right_cancel₀ hτ_nz hij)
      refine hfin_roots.not_infinite (hinf_pts.mono ?_)
      rintro w ⟨n, rfl⟩
      simp [hderiv_per n]
    -- Hence `F w = α * w + F 0` with `α = k_per`.
    let α : ℂ := P.derivative.eval 0
    have hF_aff : ∀ w : ℂ, F w = α * w + F 0 := fun w ↦ by
      have hd0 : ∀ u : ℂ, deriv (fun v ↦ F v - (α * v + F 0)) u = 0 := fun u ↦ by
        have hdF : deriv F u = α := by
          rw [hP, P.deriv, hP'_const, Polynomial.eval_C]
        have hd_lin : HasDerivAt (fun v : ℂ ↦ α * v + F 0) α u := by
          simpa using (((hasDerivAt_id u).const_mul α).add_const (F 0))
        have hd_diff := (hdF ▸ (hF_diff u).hasDerivAt).sub hd_lin
        change deriv (F - fun v ↦ α * v + F 0) u = 0
        rw [hd_diff.deriv, sub_self]
      have hc := is_const_of_deriv_eq_zero
        (hF_diff.sub ((differentiable_id.const_mul α).add (differentiable_const (F 0)))) hd0 w 0
      change F w - (α * w + F 0) = F 0 - (α * 0 + F 0) at hc
      rw [mul_zero, zero_add, sub_self] at hc
      exact sub_eq_zero.mp hc
    have hα_eq : α = (k_per : ℂ) := by
      have h0τ := hk_per 0
      rw [zero_add, hF_aff τ, add_comm (α * τ) (F 0)] at h0τ
      exact mul_right_cancel₀ hτ_nz (add_left_cancel h0τ)
    let c₀ : ℂ := Complex.exp (F 0)
    have hc₀_nz : c₀ ≠ 0 := Complex.exp_ne_zero (F 0)
    have hexp_zpow : ∀ (m_i : ℤ) (u : ℂ), Complex.exp ((m_i : ℂ) * u) = (Complex.exp u) ^ m_i := by
      intro m_i u
      induction m_i using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [Int.cast_add, Int.cast_one, right_distrib, one_mul, Complex.exp_add, ih,
          zpow_add_one₀ (Complex.exp_ne_zero u)]
      | pred n ih =>
        have hexp_sub : (-(n : ℤ) - 1 : ℤ) = (-(n : ℤ)) - 1 := rfl
        rw [hexp_sub, Int.cast_sub, Int.cast_one, sub_mul, one_mul, Complex.exp_sub, ih,
          zpow_sub_one₀ (Complex.exp_ne_zero u), div_eq_mul_inv]
    have hf₀_pow : ∀ z ∈ U_c, f₀ z = c₀ * z ^ k_per := fun z hz ↦ by
      have hexp_log : Complex.exp (Complex.log z) = z := Complex.exp_log hz
      rw [← hexp_log, ← hF_exp (Complex.log z), hF_aff, hα_eq, add_comm, Complex.exp_add,
        hexp_zpow, hexp_log]
    -- Exclude `k_per < 0`, `k_per = 0`, and `k_per > 0` via Great Picard.
    rcases lt_trichotomy k_per 0 with hk_neg | rfl | hk_pos
    · -- `k_per < 0`: for `‖z‖ > ‖c₀‖ + 1`, `‖f₀ z‖ < 1`, omitting `1, 2, 3`!
      let R : ℝ := ‖c₀‖ + 1
      let V : Set (OnePoint ℂ) := (OnePoint.some '' Metric.closedBall (0 : ℂ) R)ᶜ
      have hV_open : IsOpen V :=
        ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hinf_V : (∞ : OnePoint ℂ) ∈ V := fun ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw
      obtain ⟨w, ⟨hwV, hwEc⟩, h1 | h2 | h3⟩ :=
        hf'.exists_mem_inter_compl_eq_of_three hinf_E' hV_open hinf_V
          (a := ((1 : ℂ) : OnePoint ℂ)) (b := ((2 : ℂ) : OnePoint ℂ))
          (c := ((3 : ℂ) : OnePoint ℂ))
          (OnePoint.coe_injective.ne (by norm_num))
          (OnePoint.coe_injective.ne (by norm_num))
          (OnePoint.coe_injective.ne (by norm_num))
      all_goals
        have hw_ninf : w ≠ (∞ : OnePoint ℂ) := fun h ↦ hwEc (h ▸ hinf_E')
        obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hw_ninf
        have hzR : R < ‖z‖ := not_le.mp fun hle ↦ hwV ⟨z, mem_closedBall_zero_iff.mpr hle, rfl⟩
        have hz1 : 1 < ‖z‖ := by
          dsimp only [R] at hzR
          linarith [norm_nonneg c₀]
        have hz_nz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
        have hpow_le : ‖z ^ k_per‖ ≤ ‖z‖⁻¹ := by
          lift -k_per to ℕ using (by omega) with d hd
          have hk_eq : k_per = -(d : ℤ) := by omega
          have hd_pos : 1 ≤ d := by omega
          rw [hk_eq, zpow_neg, zpow_natCast, norm_inv, norm_pow]
          exact inv_anti₀ (by linarith) (le_self_pow₀ hz1.le (by omega))
        have hnorm_lt1 : ‖f₀ z‖ < 1 := by
          rw [hf₀_pow z hz_nz, norm_mul]
          calc ‖c₀‖ * ‖z ^ k_per‖ ≤ ‖c₀‖ * ‖z‖⁻¹ :=
                mul_le_mul_of_nonneg_left hpow_le (norm_nonneg c₀)
            _ < (‖c₀‖ + 1) * (‖c₀‖ + 1)⁻¹ := by
                have hpos1 : 0 < ‖c₀‖ + 1 := by positivity
                calc ‖c₀‖ * ‖z‖⁻¹ ≤ ‖c₀‖ * (‖c₀‖ + 1)⁻¹ :=
                      mul_le_mul_of_nonneg_left
                        (inv_anti₀ hpos1 hzR.le) (norm_nonneg c₀)
                  _ < (‖c₀‖ + 1) * (‖c₀‖ + 1)⁻¹ :=
                      mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hpos1)
            _ = 1 := mul_inv_cancel₀ (by positivity)
        have hf'_eq := (hf₀_spec z hz_nz).2
      · rw [OnePoint.coe_injective (hf'_eq.symm.trans h1), norm_one] at hnorm_lt1
        linarith
      · have hfz2 := OnePoint.coe_injective (hf'_eq.symm.trans h2)
        rw [hfz2] at hnorm_lt1
        norm_num at hnorm_lt1
      · have hfz3 := OnePoint.coe_injective (hf'_eq.symm.trans h3)
        rw [hfz3] at hnorm_lt1
        norm_num at hnorm_lt1
    · -- `k_per = 0`: `f'` is constant `c₀` near `(1 : ℂ) ∈ E'ᶜ`, contradiction!
      have h1_Ec : ((1 : ℂ) : OnePoint ℂ) ∈ E'ᶜ :=
        sphereFatouSet_subset_compl E' f' (hF'_eq ▸ ⟨1, one_ne_zero, rfl⟩)
      exact hf'.not_eventuallyConst h1_Ec (eventuallyConst_iff_exists_eventuallyEq.mpr
        ⟨(c₀ : OnePoint ℂ), by
          filter_upwards [(isOpen_sphereFatouSet E' f').mem_nhds
            (hF'_eq ▸ ⟨1, one_ne_zero, rfl⟩)] with y hy
          obtain ⟨z, hz, rfl⟩ := hF'_eq ▸ hy
          rw [(hf₀_spec z hz).2, hf₀_pow z hz, zpow_zero, mul_one]⟩)
    · -- `k_per > 0`: for `‖z‖ > 4 / ‖c₀‖ + 1`, `‖f₀ z‖ > 4`, omitting `1, 2, 3`!
      let R : ℝ := 4 / ‖c₀‖ + 1
      let V : Set (OnePoint ℂ) := (OnePoint.some '' Metric.closedBall (0 : ℂ) R)ᶜ
      have hV_open : IsOpen V :=
        ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hinf_V : (∞ : OnePoint ℂ) ∈ V := fun ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw
      obtain ⟨w, ⟨hwV, hwEc⟩, h1 | h2 | h3⟩ :=
        hf'.exists_mem_inter_compl_eq_of_three hinf_E' hV_open hinf_V
          (a := ((1 : ℂ) : OnePoint ℂ)) (b := ((2 : ℂ) : OnePoint ℂ))
          (c := ((3 : ℂ) : OnePoint ℂ))
          (OnePoint.coe_injective.ne (by norm_num))
          (OnePoint.coe_injective.ne (by norm_num))
          (OnePoint.coe_injective.ne (by norm_num))
      all_goals
        have hw_ninf : w ≠ (∞ : OnePoint ℂ) := fun h ↦ hwEc (h ▸ hinf_E')
        obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hw_ninf
        have hzR : R < ‖z‖ := not_le.mp fun hle ↦ hwV ⟨z, mem_closedBall_zero_iff.mpr hle, rfl⟩
        have hz1 : 1 < ‖z‖ := by
          dsimp only [R] at hzR
          linarith [div_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (norm_nonneg c₀)]
        have hz_nz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
        have hpow_ge : ‖z‖ ≤ ‖z ^ k_per‖ := by
          lift k_per to ℕ using hk_pos.le with d hd
          rw [zpow_natCast, norm_pow]
          exact le_self_pow₀ hz1.le (by omega)
        have hnorm_gt4 : 4 < ‖f₀ z‖ := by
          have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_nz
          rw [hf₀_pow z hz_nz, norm_mul]
          calc (4 : ℝ) = ‖c₀‖ * (4 / ‖c₀‖) := by field_simp [hc₀_pos.ne']
            _ < ‖c₀‖ * R := mul_lt_mul_of_pos_left (by
                dsimp [R]
                linarith) hc₀_pos
            _ < ‖c₀‖ * ‖z‖ := mul_lt_mul_of_pos_left hzR hc₀_pos
            _ ≤ ‖c₀‖ * ‖z ^ k_per‖ := mul_le_mul_of_nonneg_left hpow_ge hc₀_pos.le
        have hf'_eq := (hf₀_spec z hz_nz).2
      · rw [OnePoint.coe_injective (hf'_eq.symm.trans h1), norm_one] at hnorm_gt4
        linarith
      · have hfz2 := OnePoint.coe_injective (hf'_eq.symm.trans h2)
        rw [hfz2] at hnorm_gt4
        norm_num at hnorm_gt4
      · have hfz3 := OnePoint.coe_injective (hf'_eq.symm.trans h3)
        rw [hfz3] at hnorm_gt4
        norm_num at hnorm_gt4
  -- Now `F` is transcendental entire! Produce infinitely many (hence `≥ 2`) fixed points of
  -- `f₂ := f₀ ∘ f₀` in `U_c = ℂ \ {0}`!
  let f₂ : ℂ → ℂ := f₀ ∘ f₀
  let F₂ : ℂ → ℂ := F ∘ F
  have hF₂_tr : Complex.IsTranscendentalEntire F₂ := hF_tr.comp hF_tr
  have hF_add_int : ∀ (m_z : ℤ) (w : ℂ),
      F (w + (m_z : ℂ) * τ) = F w + (m_z : ℂ) * (k_per : ℂ) * τ := by
    intro m_z
    induction m_z using Int.induction_on with
    | zero =>
      intro w
      simp
    | succ n ih =>
      intro w
      rw [Int.cast_add, Int.cast_one, add_one_mul, ← add_assoc, hk_per, ih w]
      ring
    | pred n ih =>
      intro w
      have ih' := ih w
      have hstep := hk_per (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ)
      have heq_arg : w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ + τ = w + ((-(n : ℤ) : ℤ) : ℂ) * τ := by
        push_cast
        ring
      rw [heq_arg, ih'] at hstep
      push_cast at hstep ⊢
      linear_combination -hstep
  have hF₂_add_int : ∀ (m_z : ℤ) (w : ℂ),
      F₂ (w + (m_z : ℂ) * τ) = F₂ w + (m_z : ℂ) * ((k_per ^ 2 : ℤ) : ℂ) * τ := fun m_z w ↦ by
    dsimp only [F₂, Function.comp_apply]
    have hmul_int : (m_z : ℂ) * (k_per : ℂ) * τ = ((m_z * k_per : ℤ) : ℂ) * τ := by
      push_cast
      ring
    rw [hF_add_int m_z w, hmul_int, hF_add_int (m_z * k_per) (F w)]
    push_cast
    ring
  have hf₂_exp : ∀ w : ℂ, f₂ (Complex.exp w) = Complex.exp (F₂ w) := fun w ↦ by
    dsimp only [f₂, F₂, Function.comp_apply]
    rw [← hF_exp w, ← hF_exp (F w)]
  have hfix_f₂_inf : {z : ℂ | z ∈ U_c ∧ f₂ z = z}.Infinite := by
    by_cases hk_sq : k_per ^ 2 = 1
    · -- `k_per ^ 2 = 1`: `H(w) := F₂ w - w` is `τ`-periodic and transcendental entire!
      let H_per : ℂ → ℂ := fun w ↦ F₂ w - w
      have hH_diff : Differentiable ℂ H_per :=
        ((Complex.isTranscendentalEntire_def F₂).mp hF₂_tr).1.sub differentiable_id
      have hH_nc : ∃ u v : ℂ, H_per u ≠ H_per v := by
        by_contra hall
        push Not at hall
        exact ((Complex.isTranscendentalEntire_def F₂).mp hF₂_tr).2
          (Polynomial.X + Polynomial.C (H_per 0))
          (funext fun w ↦ by
            have hw := hall w 0
            dsimp only [H_per] at hw
            simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
            linear_combination hw)
      have hH_per_int : ∀ (m_z : ℤ) (w : ℂ), H_per (w + (m_z : ℂ) * τ) = H_per w := fun m_z w ↦ by
        dsimp only [H_per]
        rw [hF₂_add_int m_z w, hk_sq]
        simp only [Int.cast_one, mul_one]
        ring
      have hpic := Complex.subsingleton_compl_range_of_differentiable hH_diff hH_nc
      -- At most one `(n : ℂ) * τ` (`n : ℕ`) is omitted by `H_per`!
      let T_vals : Set ℂ := Set.range fun n : ℕ ↦ (n : ℂ) * τ
      have hT_inf : T_vals.Infinite := Set.infinite_range_of_injective fun i j hij ↦
        Nat.cast_injective (mul_right_cancel₀ hτ_nz hij)
      have hhit_inf : (T_vals ∩ Set.range H_per).Infinite := by
        have hdiff_sub : (T_vals \ Set.range H_per).Subsingleton :=
          hpic.anti fun _ hx ↦ hx.2
        have hunion : T_vals = (T_vals ∩ Set.range H_per) ∪ (T_vals \ Set.range H_per) :=
          (inter_union_sdiff _ _).symm
        intro hfin_inter
        exact hT_inf (hunion ▸ hfin_inter.union hdiff_sub.finite)
      -- Choose a section `v ↦ preimage u` and map via `Complex.exp`; `τ`-periodicity of `H_per`
      -- makes `v ↦ Complex.exp (u v)` INJECTIVE on `T_vals ∩ range H_per`!
      let pick_u (v : ℂ) : ℂ := if hv : v ∈ Set.range H_per then hv.choose else 0
      have hpick_spec : ∀ v ∈ T_vals ∩ Set.range H_per, H_per (pick_u v) = v := fun v hv ↦ by
        simp only [pick_u, hv.2, ↓reduceDIte]
        exact hv.2.choose_spec
      have hinj_exp : InjOn (fun v ↦ Complex.exp (pick_u v)) (T_vals ∩ Set.range H_per) := by
        intro v₁ hv₁ v₂ hv₂ hexp_eq
        obtain ⟨m_z, hm_z⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
        have heq_u : pick_u v₁ = pick_u v₂ + (m_z : ℂ) * τ := by linear_combination hm_z
        rw [← hpick_spec v₁ hv₁, ← hpick_spec v₂ hv₂, heq_u, hH_per_int]
      refine (hhit_inf.image hinj_exp).mono ?_
      rintro _ ⟨v, ⟨⟨n, rfl⟩, hv_r⟩, rfl⟩
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [hf₂_exp]
      have hFv : F₂ (pick_u ((n : ℂ) * τ)) = pick_u ((n : ℂ) * τ) + (n : ℂ) * τ := by
        have h1 := hpick_spec _ ⟨⟨n, rfl⟩, hv_r⟩
        dsimp only [H_per] at h1
        linear_combination h1
      rw [hFv, Complex.exp_add,
        show (n : ℂ) * τ = (n : ℂ) * (2 * Real.pi * Complex.I) from rfl,
        Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    · -- `k_per ^ 2 ≠ 1`: `Complex.exp` is injective on `{w : ℂ | F₂ w = w}`!
      have hinj_on : InjOn Complex.exp {w : ℂ | F₂ w = w} := by
        intro w₁ hw₁ w₂ hw₂ hexp_eq
        obtain ⟨m_z, hm_z⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
        have hw₁_eq : w₁ = w₂ + (m_z : ℂ) * τ := by linear_combination hm_z
        have hfix₁ : F₂ w₁ = w₁ := hw₁
        have hfix₂ : F₂ w₂ = w₂ := hw₂
        rw [hw₁_eq, hF₂_add_int m_z w₂, hfix₂] at hfix₁
        have hzero : (m_z : ℂ) * (((k_per ^ 2 : ℤ) : ℂ) - 1) * τ = 0 := by
          linear_combination hfix₁
        have h1 : (m_z : ℂ) * (((k_per ^ 2 : ℤ) : ℂ) - 1) = 0 :=
          (mul_eq_zero.mp hzero).resolve_right hτ_nz
        have hksq_ne : ((k_per ^ 2 : ℤ) : ℂ) - 1 ≠ 0 :=
          sub_ne_zero.mpr (Int.cast_ne_one.mpr hk_sq)
        have hmz0 : m_z = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hksq_ne)
        rw [hw₁_eq, hmz0, Int.cast_zero, zero_mul, add_zero]
      refine (hF_tr.infinite_fixedPts_iterate_two.image hinj_on).mono ?_
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨Complex.exp_ne_zero w, ?_⟩
      rw [hf₂_exp, hw]
  obtain ⟨a, ha_uc, ha_fix⟩ := hfix_f₂_inf.nonempty
  obtain ⟨b, ⟨hb_uc, hb_fix⟩, hab_ne'⟩ := (hfix_f₂_inf.sdiff (finite_singleton a)).nonempty
  have hf₂_maps : MapsTo f₂ U_c U_c := fun z hz ↦ (hf₀_spec _ (hf₀_spec z hz).1).1
  have hf₂_diff : DifferentiableOn ℂ f₂ U_c := hf₀_diff.comp hf₀_diff fun z hz ↦ (hf₀_spec z hz).1
  have hf'_iter2 : ∀ n : ℕ, ∀ z ∈ U_c,
      (f'^[2 * n]) (z : OnePoint ℂ) = ((f₂^[n] z : ℂ) : OnePoint ℂ) := by
    have h1 : ∀ m : ℕ, ∀ z ∈ U_c, f₀^[m] z ∈ U_c ∧
        f'^[m] (z : OnePoint ℂ) = ((f₀^[m] z : ℂ) : OnePoint ℂ) := by
      intro m
      induction m with
      | zero => exact fun _ hz ↦ ⟨hz, rfl⟩
      | succ m ih =>
        intro z hz
        obtain ⟨hm_mem, hm_eq⟩ := ih z hz
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hm_eq,
          (hf₀_spec _ hm_mem).2]
        exact ⟨(hf₀_spec _ hm_mem).1, rfl⟩
    have h2 : ∀ n : ℕ, f₀^[2 * n] = f₂^[n] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.mul_succ, Function.iterate_add, ih, Function.iterate_succ']
        rfl
    intro n z hz
    rw [(h1 (2 * n) z hz).2, h2]
  have hN_f' : IsNormalIterateOn E' f' (OnePoint.some '' U_c) :=
    hF'_eq ▸ isNormalIterateOn_sphereFatouSet E' f'
  obtain ⟨ψ₀, hψ₀_diff, hψ₀_maps, hrinv⟩ := exists_rightInverse_of_two_fixedPts_normal
    hUc_open hUc_conn hf₂_diff hf₂_maps ha_uc hb_uc (Ne.symm hab_ne') ha_fix hb_fix fun ψ ↦ by
      obtain ⟨φ, L, hφ, hL_diff, hLa, hL_conv⟩ :=
        exists_planar_limit_of_isNormalIterateOn hUc_open hUc_conn hf₂_diff hf₂_maps
          hf'_iter2 hN_f' ha_uc ha_fix ψ
      have hf₂_iter_diff : ∀ n : ℕ, DifferentiableOn ℂ (f₂^[n]) U_c := by
        intro n
        induction n with
        | zero => exact differentiableOn_id
        | succ n ih =>
          intro z hz
          rw [Function.iterate_succ']
          exact (hf₂_diff _ (hf₂_maps.iterate n hz)).comp z (ih z hz) (hf₂_maps.iterate n)
      have hL_nz : MapsTo L U_c U_c := fun z hz ↦
        TauCeti.hurwitz_forall_ne hUc_open hUc_conn
          (Eventually.of_forall fun k ↦ hf₂_iter_diff (ψ (φ k))) hL_conv
          (Eventually.of_forall fun k w hw ↦ hf₂_maps.iterate (ψ (φ k)) hw).frequently
          (fun hall0 ↦ ha_uc (hLa ▸ hall0 a ha_uc)) z hz
      exact ⟨φ, L, hφ, hL_diff, hL_nz, hLa, hL_conv⟩
  -- Extend `ψ₀` across `0` and `∞` to prove `SurjOn ψ₀ U_c U_c`, hence `InjOn f₂ U_c`.
  have hψ₀_inj : InjOn ψ₀ U_c := fun u hu v hv huv ↦ by
    rw [← hrinv u hu, ← hrinv v hv, huv]
  have h1_uc : (1 : ℂ) ∈ U_c := one_ne_zero
  have h2_uc : (2 : ℂ) ∈ U_c := by norm_num [U_c]
  have h3_uc : (3 : ℂ) ∈ U_c := by norm_num [U_c]
  have hψ12 : ((ψ₀ 1 : ℂ) : OnePoint ℂ) ≠ ((ψ₀ 2 : ℂ) : OnePoint ℂ) :=
    OnePoint.coe_injective.ne (hψ₀_inj.ne h1_uc h2_uc (by norm_num))
  have hψ13 : ((ψ₀ 1 : ℂ) : OnePoint ℂ) ≠ ((ψ₀ 3 : ℂ) : OnePoint ℂ) :=
    OnePoint.coe_injective.ne (hψ₀_inj.ne h1_uc h3_uc (by norm_num))
  have hψ23 : ((ψ₀ 2 : ℂ) : OnePoint ℂ) ≠ ((ψ₀ 3 : ℂ) : OnePoint ℂ) :=
    OnePoint.coe_injective.ne (hψ₀_inj.ne h2_uc h3_uc (by norm_num))
  have hψ_coe_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ (ψ₀ w : OnePoint ℂ)) U_c :=
    fun z hz ↦ (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
      (mdifferentiableAt_iff_differentiableAt.mpr
        ((hψ₀_diff z hz).differentiableAt (hUc_open.mem_nhds hz)))).mdifferentiableWithinAt
  obtain ⟨G_zero, hG_zero_md, hG_zero_eq⟩ := exists_mdifferentiableOn_extension_of_omits_three
    (z₀ := 0) (r₀ := 1 / 2) (by norm_num) (hψ_coe_md.mono fun _ hw ↦ hw.2) hψ12 hψ13 hψ23
    fun w ⟨hw_b, hw_nz⟩ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw_b
      refine ⟨OnePoint.coe_injective.ne (hψ₀_inj.ne hw_nz h1_uc fun h ↦ ?_),
        OnePoint.coe_injective.ne (hψ₀_inj.ne hw_nz h2_uc fun h ↦ ?_),
        OnePoint.coe_injective.ne (hψ₀_inj.ne hw_nz h3_uc fun h ↦ ?_)⟩
      · rw [h, norm_one] at hw_b
        linarith
      · rw [h] at hw_b
        norm_num at hw_b
      · rw [h] at hw_b
        norm_num at hw_b
  have hψ_inv_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun u : ℂ ↦ (ψ₀ u⁻¹ : OnePoint ℂ))
      (Metric.ball 0 (1 / 4) \ {0}) := fun u ⟨_, hu_nz⟩ ↦ by
    have hinv_at : DifferentiableAt ℂ Inv.inv u := differentiableAt_inv hu_nz
    have hψ_at : DifferentiableAt ℂ ψ₀ u⁻¹ :=
      (hψ₀_diff u⁻¹ (inv_ne_zero hu_nz)).differentiableAt (hUc_open.mem_nhds (inv_ne_zero hu_nz))
    exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
      (mdifferentiableAt_iff_differentiableAt.mpr (hψ_at.comp u hinv_at))).mdifferentiableWithinAt
  obtain ⟨G_inf, hG_inf_md, hG_inf_eq⟩ := exists_mdifferentiableOn_extension_of_omits_three
    (z₀ := 0) (r₀ := 1 / 4) (by norm_num) hψ_inv_md hψ12 hψ13 hψ23
    fun u ⟨hu_b, hu_nz⟩ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hu_b
      have hgt4 : 4 < ‖u⁻¹‖ := by
        rw [norm_inv]
        have hpos_u : 0 < ‖u‖ := norm_pos_iff.mpr hu_nz
        have h1 : 4 * ‖u‖ < 1 := by linarith
        exact ((lt_div_iff₀ hpos_u).mpr h1).trans_eq (one_div ‖u‖)
      refine ⟨OnePoint.coe_injective.ne (hψ₀_inj.ne (inv_ne_zero hu_nz) h1_uc fun h ↦ ?_),
        OnePoint.coe_injective.ne (hψ₀_inj.ne (inv_ne_zero hu_nz) h2_uc fun h ↦ ?_),
        OnePoint.coe_injective.ne (hψ₀_inj.ne (inv_ne_zero hu_nz) h3_uc fun h ↦ ?_)⟩
      · rw [h, norm_one] at hgt4
        linarith
      · rw [h] at hgt4
        norm_num at hgt4
      · rw [h] at hgt4
        norm_num at hgt4
  let Ψ : OnePoint ℂ → OnePoint ℂ := fun x ↦
    x.elim (G_inf 0) fun z ↦ if z = 0 then G_zero 0 else (ψ₀ z : OnePoint ℂ)
  have hΨ_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Ψ := by
    intro x
    induction x using OnePoint.rec with
    | infty =>
      have h0_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G_inf (OnePoint.invChart (∞ : OnePoint ℂ)) := by
        rw [OnePoint.invChart_infty]
        exact (hG_inf_md 0 (Metric.mem_ball_self (by norm_num))).mdifferentiableAt
          (Metric.ball_mem_nhds 0 (by norm_num))
      have hinv_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.invChart (∞ : OnePoint ℂ) := by
        rw [← OnePoint.chartAt_infty (𝕜 := ℂ)]
        exact mdifferentiableAt_atlas (chart_mem_atlas ℂ (∞ : OnePoint ℂ))
          (mem_chart_source ℂ (∞ : OnePoint ℂ))
      have hev : Ψ =ᶠ[𝓝 (∞ : OnePoint ℂ)] fun y ↦ G_inf (OnePoint.invChart y) := by
        have hopen_inf : IsOpen ((OnePoint.some '' Metric.closedBall (0 : ℂ) 4)ᶜ :
            Set (OnePoint ℂ)) :=
          ((isCompact_closedBall (0 : ℂ) 4).image OnePoint.continuous_coe).isClosed.isOpen_compl
        filter_upwards [hopen_inf.mem_nhds fun ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw] with y hy
        induction y using OnePoint.rec with
        | infty => simp [Ψ]
        | coe z =>
          have hz4 : 4 < ‖z‖ := not_le.mp fun hle ↦ hy ⟨z, mem_closedBall_zero_iff.mpr hle, rfl⟩
          have hz_nz : z ≠ 0 := norm_pos_iff.mp (by linarith)
          have hu_p : z⁻¹ ∈ Metric.ball (0 : ℂ) (1 / 4) \ {0} :=
            ⟨by rw [Metric.mem_ball, dist_zero_right, norm_inv]
                exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using hz4),
              inv_ne_zero hz_nz⟩
          have heq_inf := hG_inf_eq hu_p
          simp only [inv_inv] at heq_inf
          simp [Ψ, hz_nz, OnePoint.invChart_coe, heq_inf]
      exact (h0_at.comp (∞ : OnePoint ℂ) hinv_at).congr_of_eventuallyEq hev
    | coe z =>
      by_cases hz0 : z = 0
      · subst hz0
        have h0_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G_zero
            (OnePoint.affineChart ((0 : ℂ) : OnePoint ℂ)) := by
          rw [OnePoint.affineChart_coe]
          exact (hG_zero_md 0 (Metric.mem_ball_self (by norm_num))).mdifferentiableAt
            (Metric.ball_mem_nhds 0 (by norm_num))
        have haff_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart ((0 : ℂ) : OnePoint ℂ) :=
          mdifferentiableAt_atlas (chart_mem_atlas ℂ ((0 : ℂ) : OnePoint ℂ))
            (mem_chart_source ℂ ((0 : ℂ) : OnePoint ℂ))
        have hev : Ψ =ᶠ[𝓝 ((0 : ℂ) : OnePoint ℂ)] fun y ↦ G_zero (OnePoint.affineChart y) := by
          filter_upwards [(OnePoint.isOpenEmbedding_coe.isOpenMap _
            (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1 / 2))).mem_nhds
            ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩] with y hy
          obtain ⟨w, hwb, rfl⟩ := hy
          by_cases hw0 : w = 0
          · subst hw0
            simp [Ψ]
          · simp [Ψ, hw0, hG_zero_eq ⟨hwb, hw0⟩]
        exact (h0_at.comp ((0 : ℂ) : OnePoint ℂ) haff_at).congr_of_eventuallyEq hev
      · have h_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
            (fun y ↦ (ψ₀ (OnePoint.affineChart y) : OnePoint ℂ)) (z : OnePoint ℂ) := by
          have hc_at : DifferentiableAt ℂ ψ₀ (OnePoint.affineChart (z : OnePoint ℂ)) := by
            simpa using (hψ₀_diff z hz0).differentiableAt (hUc_open.mem_nhds hz0)
          exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
            (mdifferentiableAt_iff_differentiableAt.mpr hc_at)).comp (z : OnePoint ℂ)
            (mdifferentiableAt_atlas (chart_mem_atlas ℂ (z : OnePoint ℂ))
              (mem_chart_source ℂ (z : OnePoint ℂ)))
        have hev : Ψ =ᶠ[𝓝 (z : OnePoint ℂ)] fun y ↦ (ψ₀ (OnePoint.affineChart y) : OnePoint ℂ) := by
          filter_upwards [(OnePoint.isOpenEmbedding_coe.isOpenMap _ hUc_open).mem_nhds
            ⟨z, hz0, rfl⟩] with y hy
          obtain ⟨w, hw0, rfl⟩ := hy
          simp [Ψ, show w ≠ 0 from hw0]
        exact h_at.congr_of_eventuallyEq hev
  let F_Ψ := TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable hΨ_md
    ⟨((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ), by simpa [Ψ] using hψ12⟩
  have hΨ_coe : (F_Ψ : OnePoint ℂ → OnePoint ℂ) = Ψ :=
    TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  have hΨ_surj : Function.Surjective Ψ := hΨ_coe ▸ F_Ψ.surjective
  -- Since `Ψ` maps `OnePoint.some '' U_c` into `OnePoint.some '' U_c`, `{0, ∞} ⊆ Ψ '' {0, ∞}`,
  -- forcing `Ψ '' {0, ∞} = {0, ∞}` (`ncard ≤ 2`), hence `SurjOn ψ₀ U_c U_c`!
  have hpair_sub_im : ({((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} : Set (OnePoint ℂ)) ⊆
      Ψ '' {((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} := by
    rintro y hy
    obtain ⟨x, hxy⟩ := hΨ_surj y
    by_cases hx_pair : x ∈ ({((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} : Set (OnePoint ℂ))
    · exact hxy ▸ mem_image_of_mem Ψ hx_pair
    · have hx_uc : ∃ z ∈ U_c, x = (z : OnePoint ℂ) := by
        induction x using OnePoint.rec with
        | infty => exact False.elim (hx_pair (Or.inr rfl))
        | coe z =>
          exact ⟨z, fun hz0 ↦ hx_pair (Or.inl (congrArg OnePoint.some hz0)), rfl⟩
      obtain ⟨z, hz, rfl⟩ := hx_uc
      have hΨz : Ψ (z : OnePoint ℂ) = (ψ₀ z : OnePoint ℂ) := by simp [Ψ, show z ≠ 0 from hz]
      rw [← hxy, hΨz] at hy
      rcases hy with h0 | hinf
      · exact False.elim (hψ₀_maps hz (OnePoint.coe_injective h0))
      · exact False.elim (OnePoint.coe_ne_infty (ψ₀ z) hinf)
  have hpair_im_eq : Ψ '' {((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} =
      {((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} := by
    refine (Set.eq_of_subset_of_ncard_le hpair_sub_im ?_
      (((finite_singleton _).insert _).image Ψ)).symm
    rw [ncard_pair (OnePoint.coe_ne_infty 0)]
    exact (Set.ncard_image_le ((finite_singleton _).insert _)).trans
      (ncard_pair (OnePoint.coe_ne_infty 0)).le
  have hψ₀_surj : SurjOn ψ₀ U_c U_c := by
    intro w hw
    obtain ⟨x, hx⟩ := hΨ_surj (w : OnePoint ℂ)
    by_cases hx_pair : x ∈ ({((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} : Set (OnePoint ℂ))
    · have hw_pair : (w : OnePoint ℂ) ∈
          ({((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} : Set (OnePoint ℂ)) :=
        hpair_im_eq ▸ hx ▸ mem_image_of_mem Ψ hx_pair
      rcases hw_pair with hw0 | hwinf
      · exact False.elim (hw (OnePoint.coe_injective hw0))
      · exact False.elim (OnePoint.coe_ne_infty w hwinf)
    · induction x using OnePoint.rec with
      | infty => exact False.elim (hx_pair (Or.inr rfl))
      | coe z =>
        have hz : z ∈ U_c := fun hz0 ↦ hx_pair (Or.inl (congrArg OnePoint.some hz0))
        have hΨz : Ψ (z : OnePoint ℂ) = (ψ₀ z : OnePoint ℂ) := by simp [Ψ, show z ≠ 0 from hz]
        exact ⟨z, hz, OnePoint.coe_injective (hΨz.symm.trans hx)⟩
  have hf₂_inj : InjOn f₂ U_c := fun u hu v hv huv ↦ by
    obtain ⟨w₁, hw₁, rfl⟩ := hψ₀_surj hu
    obtain ⟨w₂, hw₂, rfl⟩ := hψ₀_surj hv
    have hw_eq : w₁ = w₂ := by rw [← hrinv w₁ hw₁, ← hrinv w₂ hw₂, huv]
    rw [hw_eq]
  -- Contradict `exists_mem_inter_compl_eq_of_three` for `(hf'.iterate 2)` at `∞`!
  have hf'2 : IsClassK (iterateDom E' f' 2)ᶜ (f'^[2]) := hf'.iterate 2
  have hinf_E'2 : (∞ : OnePoint ℂ) ∈ (iterateDom E' f' 2)ᶜ := fun hdom ↦
    hdom 0 (by omega) hinf_E'
  let V : Set (OnePoint ℂ) := (OnePoint.some '' Metric.closedBall (0 : ℂ) 4)ᶜ
  have hV_open : IsOpen V :=
    ((isCompact_closedBall (0 : ℂ) 4).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hinf_V : (∞ : OnePoint ℂ) ∈ V := fun ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw
  have hf₂_12 : ((f₂ 1 : ℂ) : OnePoint ℂ) ≠ ((f₂ 2 : ℂ) : OnePoint ℂ) :=
    OnePoint.coe_injective.ne (hf₂_inj.ne h1_uc h2_uc (by norm_num))
  have hf₂_13 : ((f₂ 1 : ℂ) : OnePoint ℂ) ≠ ((f₂ 3 : ℂ) : OnePoint ℂ) :=
    OnePoint.coe_injective.ne (hf₂_inj.ne h1_uc h3_uc (by norm_num))
  have hf₂_23 : ((f₂ 2 : ℂ) : OnePoint ℂ) ≠ ((f₂ 3 : ℂ) : OnePoint ℂ) :=
    OnePoint.coe_injective.ne (hf₂_inj.ne h2_uc h3_uc (by norm_num))
  obtain ⟨x, ⟨hxV, hxdom⟩, hx1 | hx2 | hx3⟩ :=
    hf'2.exists_mem_inter_compl_eq_of_three hinf_E'2 hV_open hinf_V hf₂_12 hf₂_13 hf₂_23
  all_goals
    rw [compl_compl] at hxdom
    have hx_ninf : x ≠ (∞ : OnePoint ℂ) := fun h ↦ hxdom 0 (by omega) (h ▸ hinf_E')
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx_ninf
    have hz4 : 4 < ‖z‖ := not_le.mp fun hle ↦ hxV ⟨z, mem_closedBall_zero_iff.mpr hle, rfl⟩
    have hz_uc : z ∈ U_c := norm_pos_iff.mp (by linarith)
    have hf'2_eq : (f'^[2]) (z : OnePoint ℂ) = (f₂ z : OnePoint ℂ) := by
      simpa using hf'_iter2 1 z hz_uc
  · have hzeq := hf₂_inj hz_uc h1_uc (OnePoint.coe_injective (hf'2_eq.symm.trans hx1))
    rw [hzeq, norm_one] at hz4
    linarith
  · have hzeq := hf₂_inj hz_uc h2_uc (OnePoint.coe_injective (hf'2_eq.symm.trans hx2))
    rw [hzeq] at hz4
    norm_num at hz4
  · have hzeq := hf₂_inj hz_uc h3_uc (OnePoint.coe_injective (hf'2_eq.symm.trans hx3))
    rw [hzeq] at hz4
    norm_num at hz4

/-- The spherical Julia set of every non-Möbius class-$\mathbb{K}$ map is nonempty. -/
theorem IsClassK.nonempty_sphereJuliaSet_core {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) :
    (sphereJuliaSet E f).Nonempty := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact hf.nonempty_sphereJuliaSet_of_empty hnm
  · exact hE.mono (singularitySet_subset_sphereJuliaSet E f)

/-- The spherical Julia set of every non-Möbius class-$\mathbb{K}$ map is infinite. -/
theorem IsClassK.infinite_sphereJuliaSet {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) :
    (sphereJuliaSet E f).Infinite := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact hf.infinite_sphereJuliaSet_of_empty hnm
  · intro hfin
    have ⟨z₀, hz₀E⟩ := hE
    have hz₀J : z₀ ∈ sphereJuliaSet E f := singularitySet_subset_sphereJuliaSet E f hz₀E
    -- Isolate `z₀` in `sphereJuliaSet E f` so `f '' (V ∩ Eᶜ) ⊆ sphereFatouSet E f = Jᶜ`!
    let V : Set (OnePoint ℂ) := (sphereJuliaSet E f \ {z₀})ᶜ
    have hV_open : IsOpen V := (hfin.subset sdiff_subset).isClosed.isOpen_compl
    have hz₀V : z₀ ∈ V := fun h ↦ h.2 rfl
    have hJ_sub : sphereJuliaSet E f ⊆ (f '' (V ∩ Eᶜ))ᶜ := by
      rintro y hy ⟨w, ⟨hwV, hwEc⟩, rfl⟩
      have hw_ne : w ≠ z₀ := fun h ↦ hwEc (h ▸ hz₀E)
      have hwF : w ∈ sphereFatouSet E f := by
        rw [← compl_sphereJuliaSet, mem_compl_iff]
        exact fun hwJ ↦ hwV ⟨hwJ, hw_ne⟩
      exact hy (hf.mapsTo_sphereFatouSet hwF)
    have hle2 : (sphereJuliaSet E f).ncard ≤ 2 :=
      (Set.ncard_le_ncard hJ_sub (hf.ncard_compl_image_inter_le_two hz₀E hV_open hz₀V).1).trans
        (hf.ncard_compl_image_inter_le_two hz₀E hV_open hz₀V).2
    have hpos : 0 < (sphereJuliaSet E f).ncard := (Set.ncard_pos hfin).mpr ⟨z₀, hz₀J⟩
    have h12 : (sphereJuliaSet E f).ncard = 1 ∨ (sphereJuliaSet E f).ncard = 2 := by omega
    rcases h12 with h1 | h2
    · exact hf.not_ncard_sphereJuliaSet_eq_one hE h1
    · exact not_ncard_sphereJuliaSet_eq_two hf hE hfin h2

end JuliaInfinite

/-! ### Section 3: Fatou and Julia Iterate Invariance -/

section IterateInvariance

/-- **Fatou-Set Iterate Invariance**: for every $f \in \mathbb{K}$ and $k \ge 1$,
$\mathcal{F}(\Omega_k(E, f)^c, f^{[k]}) = \mathcal{F}(E, f)$. -/
theorem IsClassK.sphereFatouSet_iterate_eq_core {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) {k : ℕ} (hk : 1 ≤ k) :
    sphereFatouSet (iterateDom E f k)ᶜ (f^[k]) = sphereFatouSet E f := by
  by_cases hmob : IsMobiusSphere f
  · have hE : E = ∅ := (hf.isMobiusSphere_iff_empty_and_injective.mp hmob).1
    subst hE
    have hdom : (iterateDom (∅ : Set (OnePoint ℂ)) f k)ᶜ = ∅ := by
      ext z
      simp [iterateDom_def]
    rw [hdom]
    exact hf.sphereFatouSet_iterate_eq_of_empty hk
  · refine Subset.antisymm ?_ (sphereFatouSet_subset_sphereFatouSet_iterate E f k)
    let E_k := (iterateDom E f k)ᶜ
    let F_k := sphereFatouSet E_k (f^[k])
    let J_k := sphereJuliaSet E_k (f^[k])
    have hfk : IsClassK E_k (f^[k]) := hf.iterate k
    have hnm_k : ¬ IsMobiusSphere (f^[k]) := hf.not_isMobiusSphere_iterate hmob hk
    have hJk_inf : J_k.Infinite := hfk.infinite_sphereJuliaSet hnm_k
    have hN_k := isNormalIterateOn_sphereFatouSet E_k (f^[k])
    -- Every `x ∈ F_k` stays in `Eᶜ` under ALL iterates `f^[n]`!
    have hFk_all_Ec : ∀ n : ℕ, MapsTo (f^[n]) F_k Eᶜ := fun n x hx ↦ by
      have hdiv : n = n % k + k * (n / k) := by rw [add_comm, Nat.div_add_mod]
      have hq : (f^[k])^[n / k] x ∈ iterateDom E f k := by
        simpa [E_k] using hN_k.mapsTo_iterate (n / k) hx
      rw [hdiv, Function.iterate_add_apply, Function.iterate_mul]
      exact hq (n % k) (Nat.mod_lt n (by omega))
    -- Preimage `(f^[k - 1]) ⁻¹' J_k` is infinite because `f^[k - 1]` omits at most `2` values!
    have hpre_inf : ((f^[k - 1]) ⁻¹' J_k).Infinite := by
      by_cases hk1 : k = 1
      · subst hk1
        simpa using hJk_inf
      · have hk1_ge : 1 ≤ k - 1 := by omega
        have hfk1 := hf.iterate (k - 1)
        rcases ((iterateDom E f (k - 1))ᶜ).eq_empty_or_nonempty with hemp_d | ⟨c₀, hc₀⟩
        · have hmd_fk1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f^[k - 1]) := fun _ ↦
            (hemp_d ▸ hfk1).mdifferentiableAt (by simp)
          have hsurj : Function.Surjective (f^[k - 1]) :=
            TauCeti.RiemannSurface.surjective_of_forall_not_eventuallyConst hmd_fk1
              fun _ ↦ (hemp_d ▸ hfk1).not_eventuallyConst (by simp)
          intro hfin_pre
          exact hJk_inf ((hfin_pre.image (f^[k - 1])).subset fun y hy ↦ by
            obtain ⟨x, rfl⟩ := hsurj y
            exact ⟨x, hy, rfl⟩)
        · obtain ⟨hfin_om, _⟩ := hfk1.ncard_compl_image_inter_le_two hc₀ isOpen_univ (mem_univ c₀)
          have him_inf :
              ((f^[k - 1] '' (Set.univ ∩ ((iterateDom E f (k - 1))ᶜ)ᶜ)) ∩ J_k).Infinite := by
            intro hfin_in
            have hcov : J_k ⊆ ((f^[k - 1] '' (Set.univ ∩ ((iterateDom E f (k - 1))ᶜ)ᶜ)) ∩ J_k) ∪
                (f^[k - 1] '' (Set.univ ∩ ((iterateDom E f (k - 1))ᶜ)ᶜ))ᶜ :=
              fun y hy ↦ by_cases (fun h ↦ Or.inl ⟨h, hy⟩) Or.inr
            exact hJk_inf ((hfin_in.union hfin_om).subset hcov)
          intro hfin_pre
          refine him_inf ((hfin_pre.image (f^[k - 1])).subset ?_)
          rintro y ⟨⟨x, _, rfl⟩, hyJk⟩
          exact ⟨x, hyJk, rfl⟩
    obtain ⟨a, ha⟩ := hpre_inf.nonempty
    obtain ⟨b, ⟨hb, hab⟩⟩ := (hpre_inf.sdiff (finite_singleton a)).nonempty
    obtain ⟨c, ⟨⟨hc, hac⟩, hbc⟩⟩ :=
      ((hpre_inf.sdiff (finite_singleton a)).sdiff (finite_singleton b)).nonempty
    -- First show `MapsTo f F_k F_k` via `isNormalIterateOn_of_omits_three` on `W := f '' F_k`.
    have hFk_maps_f : MapsTo f F_k F_k := by
      intro x₀ hx₀
      let W : Set (OnePoint ℂ) := f '' F_k
      have hW_open : IsOpen W := hf.isOpen_image (isOpen_sphereFatouSet E_k (f^[k]))
        (hFk_all_Ec 0)
      have hW_sub : W ⊆ E_kᶜ := by
        rintro _ ⟨x, hx, rfl⟩
        rw [compl_compl]
        intro j _
        rw [← Function.iterate_succ_apply]
        exact hFk_all_Ec (j + 1) hx
      have hW_maps : ∀ m : ℕ, MapsTo ((f^[k])^[m]) W E_kᶜ := by
        rintro m _ ⟨x, hx, rfl⟩
        rw [compl_compl]
        intro j _
        rw [← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_succ_apply]
        exact hFk_all_Ec (j + k * m + 1) hx
      have hW_omit : ∀ m ≥ 0, ∀ y ∈ W,
          (f^[k])^[m] y ≠ a ∧ (f^[k])^[m] y ≠ b ∧ (f^[k])^[m] y ≠ c := by
        rintro m _ _ ⟨x, hx, rfl⟩
        have hstep : f^[k - 1] ((f^[k])^[m] (f x)) ∈ F_k := by
          have heq_it : f^[k - 1] ((f^[k])^[m] (f x)) = (f^[k])^[m + 1] x := by
            rw [← Function.iterate_mul, ← Function.iterate_add_apply,
              ← Function.iterate_succ_apply, ← Function.iterate_mul]
            congr 1
            calc k - 1 + k * m + 1 = k * m + (k - 1 + 1) := by omega
              _ = k * m + k := by rw [Nat.sub_add_cancel hk]
              _ = k * (m + 1) := (Nat.mul_succ k m).symm
          rw [heq_it]
          have hiter_Fk : ∀ q : ℕ, MapsTo ((f^[k])^[q]) F_k F_k := by
            intro q
            induction q with
            | zero => exact fun _ h ↦ h
            | succ q ih =>
              intro u h
              rw [Function.iterate_succ_apply']
              exact hfk.mapsTo_sphereFatouSet (ih h)
          exact hiter_Fk (m + 1) hx
        exact ⟨fun h ↦ ha (h ▸ hstep), fun h ↦ hb (h ▸ hstep), fun h ↦ hc (h ▸ hstep)⟩
      exact subset_sphereFatouSet_of_isNormalIterateOn hW_open
        (isNormalIterateOn_of_omits_three
          (by
            rw [compl_compl]
            exact hf.isOpen_iterateDom k)
          (by
            rw [compl_compl]
            exact hf.mdifferentiableOn_iterate_iterateDom k)
          hW_open hW_sub hW_maps (Ne.symm hab) (Ne.symm hac) (Ne.symm hbc) hW_omit)
        ⟨x₀, hx₀, rfl⟩
    -- Hence `f^[n]` maps `F_k` into `F_k` for ALL `n : ℕ`, omitting `3` points of `J_k`!
    have hFk_maps_all : ∀ n : ℕ, MapsTo (f^[n]) F_k F_k := by
      intro n
      induction n with
      | zero => exact fun _ hx ↦ hx
      | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply']
        exact hFk_maps_f (ih hx)
    obtain ⟨u₁, hu₁⟩ := hJk_inf.nonempty
    obtain ⟨u₂, ⟨hu₂, hu12⟩⟩ := (hJk_inf.sdiff (finite_singleton u₁)).nonempty
    obtain ⟨u₃, ⟨⟨hu₃, hu13⟩, hu23⟩⟩ :=
      ((hJk_inf.sdiff (finite_singleton u₁)).sdiff (finite_singleton u₂)).nonempty
    exact subset_sphereFatouSet_of_isNormalIterateOn (isOpen_sphereFatouSet E_k (f^[k]))
      (isNormalIterateOn_of_omits_three hf.isOpen_compl hf.mdifferentiableOn
        (isOpen_sphereFatouSet E_k (f^[k])) (hFk_all_Ec 0) hFk_all_Ec
        (Ne.symm hu12) (Ne.symm hu13) (Ne.symm hu23) (N₀ := 0) fun n _ x hx ↦
          ⟨fun h ↦ hu₁ (h ▸ hFk_maps_all n hx),
           fun h ↦ hu₂ (h ▸ hFk_maps_all n hx),
           fun h ↦ hu₃ (h ▸ hFk_maps_all n hx)⟩)

/-- **Julia-Set Iterate Invariance**: for every $f \in \mathbb{K}$ and $k \ge 1$,
$\mathcal{J}(\Omega_k(E, f)^c, f^{[k]}) = \mathcal{J}(E, f)$. -/
theorem IsClassK.sphereJuliaSet_iterate_eq_core {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) {k : ℕ} (hk : 1 ≤ k) :
    sphereJuliaSet (iterateDom E f k)ᶜ (f^[k]) = sphereJuliaSet E f := by
  simp only [sphereJuliaSet_def, hf.sphereFatouSet_iterate_eq_core hk]

end IterateInvariance

/-! ### Section 4: Blowing-Up, Perfection of $\mathcal{J}(E, f)$, and Local Uncountability -/

section BlowingUpAndPerfection

/-- **Blowing-Up Property (three-value form)**: for any $f \in \mathbb{K}$, open $U$ meeting
$\mathcal{J}(E, f)$, and pairwise distinct $a, b, c \in \widehat{\mathbb{C}}$, some positive
iterate $f^{[n]}$ ($n \ge 1$) takes at least one of $a, b, c$ on $U \cap \Omega_n(E, f)$. -/
theorem IsClassK.exists_iterate_mem_of_three {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hUJ : (U ∩ sphereJuliaSet E f).Nonempty)
    {a b c : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ n ≥ 1, ∃ w ∈ U ∩ iterateDom E f n, f^[n] w = a ∨ f^[n] w = b ∨ f^[n] w = c := by
  classical
  by_cases hex_sing : ∃ m : ℕ, ∃ x ∈ U, f^[m] x ∈ E
  · let m : ℕ := Nat.find hex_sing
    obtain ⟨x₀, hx₀U, hfm_E⟩ := Nat.find_spec hex_sing
    have hx₀_dom : x₀ ∈ iterateDom E f m := fun j hj ↦ by
      by_contra hjE
      exact (Nat.find_min hex_sing hj) ⟨x₀, hx₀U, not_not.mp hjE⟩
    let V_m : Set (OnePoint ℂ) := f^[m] '' (U ∩ iterateDom E f m)
    have hVm_open : IsOpen V_m :=
      hf.isOpen_image_iterateDom (hU.inter (hf.isOpen_iterateDom m)) inter_subset_right
    have hfm_Vm : f^[m] x₀ ∈ V_m := ⟨x₀, ⟨hx₀U, hx₀_dom⟩, rfl⟩
    obtain ⟨y, ⟨⟨w, ⟨hwU, hwdom⟩, rfl⟩, hyEc⟩, hfy⟩ :=
      hf.exists_mem_inter_compl_eq_of_three hfm_E hVm_open hfm_Vm hab hac hbc
    refine ⟨m + 1, by omega, w, ⟨hwU, fun j hj ↦ ?_⟩, ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact hwdom j hlt
      · exact hyEc
    · rwa [Function.iterate_succ_apply']
  · push Not at hex_sing
    have hmaps : ∀ n : ℕ, MapsTo (f^[n]) U Eᶜ := fun n x hx ↦ hex_sing n x hx
    have hUEc : U ⊆ Eᶜ := hmaps 0
    by_contra hnone
    push Not at hnone
    have hN : IsNormalIterateOn E f U :=
      isNormalIterateOn_of_omits_three hf.isOpen_compl hf.mdifferentiableOn hU hUEc hmaps
        hab hac hbc (N₀ := 1) fun n hn w hw ↦
          hnone n hn w ⟨hw, fun j _ ↦ hmaps j hw⟩
    obtain ⟨z, hzU, hzJ⟩ := hUJ
    exact hzJ (subset_sphereFatouSet_of_isNormalIterateOn hU hN hzU)

/-- **Blowing-Up Property (`ncard` form)**: for any $f \in \mathbb{K}$ and open $U$ meeting
$\mathcal{J}(E, f)$, the union $\bigcup_{n \ge 1} f^{[n]}(U \cap \Omega_n(E, f))$ omits at most
two points of $\widehat{\mathbb{C}}$. -/
theorem IsClassK.ncard_compl_biUnion_image_iterate_le_two {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hUJ : (U ∩ sphereJuliaSet E f).Nonempty) :
    (⋃ n ≥ 1, f^[n] '' (U ∩ iterateDom E f n))ᶜ.Finite ∧
      (⋃ n ≥ 1, f^[n] '' (U ∩ iterateDom E f n))ᶜ.ncard ≤ 2 := by
  set S : Set (OnePoint ℂ) := (⋃ n ≥ 1, f^[n] '' (U ∩ iterateDom E f n))ᶜ
  have hno3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a = b ∨ a = c ∨ b = c := by
    intro a ha b hb c hc
    by_contra hdist
    push Not at hdist
    obtain ⟨n, hn, w, hw, hfa | hfb | hfc⟩ :=
      hf.exists_iterate_mem_of_three hU hUJ hdist.1 hdist.2.1 hdist.2.2
    · exact ha (mem_iUnion₂.mpr ⟨n, hn, w, hw, hfa⟩)
    · exact hb (mem_iUnion₂.mpr ⟨n, hn, w, hw, hfb⟩)
    · exact hc (mem_iUnion₂.mpr ⟨n, hn, w, hw, hfc⟩)
  rcases S.eq_empty_or_nonempty with hemp | ⟨a, ha⟩
  · rw [hemp]
    exact ⟨finite_empty, by simp⟩
  · by_cases hex_b : ∃ b ∈ S, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hex_b
      have hsub : S ⊆ ({a, b} : Set (OnePoint ℂ)) := fun c hc ↦ by
        rcases hno3 a ha b hb c hc with hab | hac | hbc
        · exact absurd hab hba.symm
        · exact Or.inl hac.symm
        · exact Or.inr (mem_singleton_iff.mpr hbc.symm)
      have hfin_ab : ({a, b} : Set (OnePoint ℂ)).Finite := (finite_singleton b).insert a
      exact ⟨hfin_ab.subset hsub, (ncard_le_ncard hsub hfin_ab).trans (ncard_pair hba.symm).le⟩
    · push Not at hex_b
      have hsub : S ⊆ ({a} : Set (OnePoint ℂ)) := fun c hc ↦ mem_singleton_iff.mpr (hex_b c hc)
      exact ⟨(finite_singleton a).subset hsub,
        (ncard_le_ncard hsub (finite_singleton a)).trans (by simp)⟩

private lemma isolated_apply_of_isolated_sphereJuliaSet {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) {z₀ : OnePoint ℂ}
    (hz₀Ec : z₀ ∈ Eᶜ) {V : Set (OnePoint ℂ)} (hV : IsOpen V)
    (hiso : V ∩ sphereJuliaSet E f = {z₀}) :
    ∃ V₁ : Set (OnePoint ℂ), IsOpen V₁ ∧ V₁ ∩ sphereJuliaSet E f = {f z₀} := by
  have hz₀V : z₀ ∈ V := (hiso.symm ▸ mem_singleton z₀).1
  have hz₀J : z₀ ∈ sphereJuliaSet E f := (hiso.symm ▸ mem_singleton z₀).2
  -- Shrink `V` inside `Eᶜ` so `z₀` is the unique preimage of `f z₀` in `W`.
  let e := chartAt ℂ z₀
  let e' := chartAt ℂ (f z₀)
  have hz₀e : z₀ ∈ e.source := mem_chart_source ℂ z₀
  have hfz₀e' : f z₀ ∈ e'.source := mem_chart_source ℂ (f z₀)
  have hmd_nhds : ∀ᶠ y in 𝓝 z₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y :=
    Filter.mem_of_superset (hf.isOpen_compl.mem_nhds hz₀Ec) fun _ hy ↦ hf.mdifferentiableAt hy
  have han := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hmd_nhds
  have hnc_chart : ¬ EventuallyConst ((e' ∘ f) ∘ e.symm) (𝓝 (e z₀)) :=
    TauCeti.RiemannSurface.not_eventuallyConst_chartAt_comp_comp_chartAt_symm hmd_nhds
      (hf.not_eventuallyConst hz₀Ec)
  have hpunct : ∀ᶠ w in 𝓝[≠] (e z₀), (e' ∘ f) (e.symm w) ≠ e' (f z₀) :=
    (han.eventually_eq_or_eventually_ne analyticAt_const).resolve_left fun heq ↦
      hnc_chart (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨e' (f z₀), heq⟩)
  have hball_ev : ∀ᶠ w in 𝓝 (e z₀),
      w ∈ e.target ∧ e.symm w ∈ V ∩ Eᶜ ∩ e.source ∧ f (e.symm w) ∈ e'.source ∧
      (w ≠ e z₀ → (e' ∘ f) (e.symm w) ≠ e' (f z₀)) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hz₀e))
      (inter_mem ((e.tendsto_symm hz₀e).eventually
        (((hV.inter hf.isOpen_compl).inter e.open_source).mem_nhds ⟨⟨hz₀V, hz₀Ec⟩, hz₀e⟩))
        (inter_mem (((hf.continuousAt hz₀Ec).tendsto.comp (e.tendsto_symm hz₀e)).eventually
          (e'.open_source.mem_nhds hfz₀e'))
          (eventually_nhdsWithin_iff.mp hpunct)))
  obtain ⟨r, hr, hr_spec⟩ := Metric.nhds_basis_ball.mem_iff.mp hball_ev
  let W : Set (OnePoint ℂ) := e.symm '' Metric.ball (e z₀) r
  have hW_open : IsOpen W := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    fun w hw ↦ (hr_spec hw).1
  have hW_Ec : W ⊆ Eᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hr_spec hw).2.1.1.2
  refine ⟨f '' W, hf.isOpen_image hW_open hW_Ec, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨u, ⟨w, hw, rfl⟩, rfl⟩, hfu_J⟩
    rw [mem_singleton_iff]
    by_cases hwe : w = e z₀
    · rw [hwe, e.left_inv hz₀e]
    · have hne_fu : f (e.symm w) ≠ f z₀ := fun h_eq ↦
        (hr_spec hw).2.2.2 hwe (congrArg e' h_eq)
      have he_ne : e.symm w ≠ z₀ := fun h_eq ↦ hne_fu (congrArg f h_eq)
      have hw_V : e.symm w ∈ V := (hr_spec hw).2.1.1.1
      have hw_F : e.symm w ∈ sphereFatouSet E f := by
        rw [← compl_sphereJuliaSet, mem_compl_iff]
        intro hwJ
        exact he_ne (mem_singleton_iff.mp (hiso ▸ ⟨hw_V, hwJ⟩))
      exact False.elim (hfu_J (hf.mapsTo_sphereFatouSet hw_F))
  · rw [singleton_subset_iff]
    exact ⟨⟨z₀, ⟨e z₀, Metric.mem_ball_self hr, e.left_inv hz₀e⟩, rfl⟩,
      hf.mapsTo_sphereJuliaSet_inter_compl ⟨hz₀J, hz₀Ec⟩⟩

/-- **Perfection of the Spherical Julia Set**: for every non-Möbius map $f \in \mathbb{K}$,
$\mathcal{J}(E, f)$ is perfect (`IsClosed` and `Preperfect`). -/
theorem IsClassK.perfect_sphereJuliaSet_core {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) :
    Perfect (sphereJuliaSet E f) := by
  refine ⟨isClosed_sphereJuliaSet E f, preperfect_iff_nhds.mpr fun z₀ hz₀J U hU_nhds ↦ ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨V, hVU, hV_open, hz₀V⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hiso : V ∩ sphereJuliaSet E f = {z₀} :=
    Subset.antisymm (fun y ⟨hyV, hyJ⟩ ↦ mem_singleton_iff.mpr (hno y ⟨hVU hyV, hyJ⟩))
      (singleton_subset_iff.mpr ⟨hz₀V, hz₀J⟩)
  -- Helper: any open `W` with `W ∩ J = {x₀}` satisfies `O₊(W) ∩ J ⊆ {f^[n] x₀ | n ≥ 1, x₀ ∈ Ω_n}`!
  have hO_inter_sub : ∀ {x₀ : OnePoint ℂ} {W : Set (OnePoint ℂ)},
      W ∩ sphereJuliaSet E f = {x₀} →
      (⋃ n ≥ 1, f^[n] '' (W ∩ iterateDom E f n)) ∩ sphereJuliaSet E f ⊆
        {y : OnePoint ℂ | ∃ n ≥ 1, x₀ ∈ iterateDom E f n ∧ f^[n] x₀ = y} := by
    intro x₀ W hW_iso y ⟨hyO, hyJ⟩
    obtain ⟨n, hn, w, ⟨hwW, hwdom⟩, rfl⟩ := mem_iUnion₂.mp hyO
    by_cases hwx : w = x₀
    · subst hwx
      exact ⟨n, hn, hwdom, rfl⟩
    · have hwF : w ∈ sphereFatouSet E f := by
        rw [← compl_sphereJuliaSet, mem_compl_iff]
        intro hwJ
        exact hwx (mem_singleton_iff.mp (hW_iso ▸ ⟨hwW, hwJ⟩))
      have hfn_F : f^[n] w ∈ sphereFatouSet E f := by
        have hiter_F : ∀ k : ℕ, MapsTo (f^[k]) (sphereFatouSet E f) (sphereFatouSet E f) := by
          intro k
          induction k with
          | zero => exact fun _ h ↦ h
          | succ k ih =>
            intro u h
            rw [Function.iterate_succ_apply']
            exact hf.mapsTo_sphereFatouSet (ih h)
        exact hiter_F n hwF
      exact False.elim (hyJ hfn_F)
  let Orb_pos : Set (OnePoint ℂ) := {y | ∃ n ≥ 1, z₀ ∈ iterateDom E f n ∧ f^[n] z₀ = y}
  have hJ_inf := hf.infinite_sphereJuliaSet hnm
  by_cases hOrb_fin : Orb_pos.Finite
  · obtain ⟨hO_fin, _⟩ := hf.ncard_compl_biUnion_image_iterate_le_two hV_open ⟨z₀, hz₀V, hz₀J⟩
    refine hJ_inf ((hOrb_fin.union hO_fin).subset fun y hyJ ↦ ?_)
    by_cases hyO : y ∈ ⋃ n ≥ 1, f^[n] '' (V ∩ iterateDom E f n)
    · exact Or.inl (hO_inter_sub hiso ⟨hyO, hyJ⟩)
    · exact Or.inr hyO
  · -- `Orb_pos` is infinite! Hence `∀ n, z₀ ∈ iterateDom E f n` and `n ↦ f^[n] z₀` is injective!
    have hall_dom : ∀ n : ℕ, z₀ ∈ iterateDom E f n := by
      by_contra hnot_all
      push Not at hnot_all
      obtain ⟨N, hN_ndom⟩ := hnot_all
      have hsub_fin : Orb_pos ⊆ (fun n ↦ f^[n] z₀) '' Set.Icc 1 N := by
        rintro _ ⟨n, hn1, hndom, rfl⟩
        refine ⟨n, ⟨hn1, ?_⟩, rfl⟩
        by_contra hgt
        exact hN_ndom fun j hj ↦ hndom j (hj.trans (not_le.mp hgt))
      exact hOrb_fin (((Set.finite_Icc 1 N).image _).subset hsub_fin)
    have hinj_orb : Function.Injective (fun n : ℕ ↦ f^[n] z₀) := by
      intro i j hij
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      let p : ℕ := j - i
      have hp_pos : 0 < p := Nat.sub_pos_of_lt hlt
      have hper_m : ∀ k : ℕ, f^[i + k] z₀ = f^[i + k % p] z₀ := by
        intro k
        have hstep : ∀ q : ℕ, f^[i + (q + p)] z₀ = f^[i + q] z₀ := fun q ↦ by
          dsimp only at hij
          calc f^[i + (q + p)] z₀ = f^[q] (f^[j] z₀) := by
                rw [← Function.iterate_add_apply]
                congr 1
                omega
            _ = f^[q] (f^[i] z₀) := by rw [← hij]
            _ = f^[i + q] z₀ := by rw [← Function.iterate_add_apply, add_comm]
        have hdiv : k = k % p + p * (k / p) := by rw [add_comm, Nat.div_add_mod]
        rw [hdiv]
        generalize k / p = m_q
        induction m_q with
        | zero => simp
        | succ m_q ih =>
          rw [Nat.mul_succ,
            show i + (k % p + (p * m_q + p)) = i + ((k % p + p * m_q) + p) by ring,
            hstep, ih]
          congr 1
          rw [← add_assoc, Nat.add_mod_right]
      have hsub_fin : Orb_pos ⊆ (fun n ↦ f^[n] z₀) '' Set.Iic (i + p) := by
        rintro _ ⟨n, _, _, rfl⟩
        by_cases hle : n ≤ i
        · exact ⟨n, mem_Iic.mpr (by omega), rfl⟩
        · refine ⟨i + (n - i) % p, ?_, ?_⟩
          · have hmod := Nat.mod_lt (n - i) hp_pos
            simp only [mem_Iic]
            omega
          · have hn_eq : n = i + (n - i) := by omega
            conv_rhs => rw [hn_eq]
            exact (hper_m (n - i)).symm
      exact hOrb_fin (((Set.finite_Iic (i + p)).image _).subset hsub_fin)
    -- Push isolation forward 3 steps to `z₃ := f^[3] z₀`!
    have hz₀_Ec : z₀ ∈ Eᶜ := hall_dom 1 0 zero_lt_one
    have hz₁_Ec : f z₀ ∈ Eᶜ := hall_dom 2 1 one_lt_two
    have hz₂_Ec : f (f z₀) ∈ Eᶜ := hall_dom 3 2 (by omega)
    obtain ⟨V₁, hV₁_open, hiso₁⟩ :=
      isolated_apply_of_isolated_sphereJuliaSet hf hz₀_Ec hV_open hiso
    obtain ⟨V₂, hV₂_open, hiso₂⟩ :=
      isolated_apply_of_isolated_sphereJuliaSet hf hz₁_Ec hV₁_open hiso₁
    obtain ⟨V₃, hV₃_open, hiso₃⟩ :=
      isolated_apply_of_isolated_sphereJuliaSet hf hz₂_Ec hV₂_open hiso₂
    let z₃ : OnePoint ℂ := f (f (f z₀))
    have hz₃_eq : z₃ = f^[3] z₀ := rfl
    have hz₃V₃ : z₃ ∈ V₃ ∩ sphereJuliaSet E f := hiso₃.symm ▸ mem_singleton z₃
    -- `z₀, f z₀, f^[2] z₀` are 3 distinct points of `J` omitted by `O₊(V₃)`!
    have hd01 : f^[0] z₀ ≠ f^[1] z₀ := hinj_orb.ne (by omega)
    have hd02 : f^[0] z₀ ≠ f^[2] z₀ := hinj_orb.ne (by omega)
    have hd12 : f^[1] z₀ ≠ f^[2] z₀ := hinj_orb.ne (by omega)
    obtain ⟨n, hn1, w, hw, hhit⟩ :=
      hf.exists_iterate_mem_of_three hV₃_open ⟨z₃, hz₃V₃⟩ hd01 hd02 hd12
    have hz₁J : f^[1] z₀ ∈ sphereJuliaSet E f :=
      hf.mapsTo_sphereJuliaSet_inter_compl ⟨hz₀J, hz₀_Ec⟩
    have hz₂J : f^[2] z₀ ∈ sphereJuliaSet E f := by
      rw [Function.iterate_succ_apply']
      exact hf.mapsTo_sphereJuliaSet_inter_compl ⟨hz₁J, hz₁_Ec⟩
    rcases hhit with h0 | h1 | h2
    · obtain ⟨k, hk1, _, hkeq⟩ := hO_inter_sub hiso₃
        ⟨mem_iUnion₂.mpr ⟨n, hn1, w, hw, h0⟩, hz₀J⟩
      change f^[k] z₃ = f^[0] z₀ at hkeq
      rw [hz₃_eq, ← Function.iterate_add_apply] at hkeq
      have hk0 := hinj_orb hkeq
      omega
    · obtain ⟨k, hk1, _, hkeq⟩ := hO_inter_sub hiso₃
        ⟨mem_iUnion₂.mpr ⟨n, hn1, w, hw, h1⟩, hz₁J⟩
      change f^[k] z₃ = f^[1] z₀ at hkeq
      rw [hz₃_eq, ← Function.iterate_add_apply] at hkeq
      have hk1' := hinj_orb hkeq
      omega
    · obtain ⟨k, hk1, _, hkeq⟩ := hO_inter_sub hiso₃
        ⟨mem_iUnion₂.mpr ⟨n, hn1, w, hw, h2⟩, hz₂J⟩
      change f^[k] z₃ = f^[2] z₀ at hkeq
      rw [hz₃_eq, ← Function.iterate_add_apply] at hkeq
      have hk2 := hinj_orb hkeq
      omega

/-- Every open neighborhood $U$ meeting $\mathcal{J}(E, f)$ intersects $\mathcal{J}(E, f)$ in an
uncountable set. -/
theorem IsClassK.not_countable_inter_sphereJuliaSet {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f)
    {U : Set (OnePoint ℂ)} (hU : IsOpen U) (hUJ : (U ∩ sphereJuliaSet E f).Nonempty) :
    ¬ (U ∩ sphereJuliaSet E f).Countable := by
  obtain ⟨z₀, hz₀U, hz₀J⟩ := hUJ
  have hperf := hf.perfect_sphereJuliaSet_core hnm
  let M_sp := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : CompactSpace M_sp := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨r_U, hr_U, hball_U⟩ := Metric.isOpen_iff.mp (riemannSphereEquiv.isOpenMap U hU)
    (riemannSphereEquiv z₀) ⟨z₀, hz₀U, rfl⟩
  let W : Set (OnePoint ℂ) :=
    riemannSphereEquiv.symm '' Metric.ball (riemannSphereEquiv z₀) (r_U / 2)
  have hW_open : IsOpen W := riemannSphereEquiv.symm.isOpenMap _ Metric.isOpen_ball
  have hz₀W : z₀ ∈ W := ⟨riemannSphereEquiv z₀, Metric.mem_ball_self (half_pos hr_U),
    riemannSphereEquiv.symm_apply_apply z₀⟩
  have hW_cl_sub : closure W ⊆ U := by
    have hcl_W : closure W ⊆
        riemannSphereEquiv.symm '' Metric.closedBall (riemannSphereEquiv z₀) (r_U / 2) :=
      closure_minimal (image_mono Metric.ball_subset_closedBall)
        (riemannSphereEquiv.symm.isClosedMap _ Metric.isClosed_closedBall)
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hcl_W hx
    obtain ⟨u, huU, hup⟩ := hball_U (Metric.closedBall_subset_ball (half_lt_self hr_U) hp)
    rwa [← hup, riemannSphereEquiv.symm_apply_apply]
  obtain ⟨hD_perf, hD_ne⟩ := hperf.closure_nhds_inter z₀ hz₀J hz₀W hW_open
  let D : Set (OnePoint ℂ) := closure (W ∩ sphereJuliaSet E f)
  have hD_sub : D ⊆ U ∩ sphereJuliaSet E f := fun x hx ↦
    ⟨hW_cl_sub (closure_mono inter_subset_left hx),
      hperf.isClosed.closure_subset_iff.mpr inter_subset_right hx⟩
  have hDM_perf : Perfect (riemannSphereEquiv '' D) := by
    refine ⟨riemannSphereEquiv.isClosedMap _ hD_perf.isClosed, preperfect_iff_nhds.mpr ?_⟩
    rintro _ ⟨x, hxD, rfl⟩ V_M hVM
    obtain ⟨y, ⟨hypre, hyD⟩, hy_ne⟩ := preperfect_iff_nhds.mp hD_perf.preperfect x hxD
      (riemannSphereEquiv ⁻¹' V_M)
      (riemannSphereEquiv.continuous.continuousAt.preimage_mem_nhds hVM)
    exact ⟨riemannSphereEquiv y, ⟨hypre, ⟨y, hyD, rfl⟩⟩, riemannSphereEquiv.injective.ne hy_ne⟩
  obtain ⟨g, hg_range, _, hg_inj⟩ := hDM_perf.exists_nat_bool_injection (hD_ne.image _)
  intro hcnt
  have hcantor_cnt : (Set.univ : Set (ℕ → Bool)).Countable := by
    have hinj_sub : Function.Injective (fun s : ℕ → Bool ↦ riemannSphereEquiv.symm (g s)) :=
      riemannSphereEquiv.symm.injective.comp hg_inj
    have hmaps_sub : MapsTo (fun s : ℕ → Bool ↦ riemannSphereEquiv.symm (g s)) Set.univ
        (U ∩ sphereJuliaSet E f) := fun s _ ↦ by
      obtain ⟨x, hxD, hgx⟩ := hg_range (mem_range_self s)
      dsimp only
      rw [← hgx, riemannSphereEquiv.symm_apply_apply]
      exact hD_sub hxD
    exact (hcnt.preimage hinj_sub).mono hmaps_sub
  have _ : Countable (ℕ → Bool) := countable_univ_iff.mp hcantor_cnt
  obtain ⟨f_surj, hf_surj⟩ := countable_iff_exists_surjective.mp ‹Countable (ℕ → Bool)›
  obtain ⟨n, hn⟩ := hf_surj fun k ↦ !(f_surj k k)
  have hdiag : f_surj n n = !(f_surj n n) := congrFun hn n
  cases hb : f_surj n n
  · rw [hb] at hdiag
    exact Bool.noConfusion hdiag
  · rw [hb] at hdiag
    exact Bool.noConfusion hdiag

end BlowingUpAndPerfection

end Dynamics
