module

public import PaperLib.Analysis.PDE.JauslinKreissMoser.SchrodingerEvolution

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Gradient
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Interior Parabolic Smoothing and Feynman–Kac Positivity Bounds

Interior $C^\infty$ regularity, classical parabolic PDE satisfaction, and uniform two-sided
positivity bounds (under standard Lean axioms) for `PDE.periodicSchrodingerEvolution V g` when
$V \in C^\infty(\mathbb{R}^2)$ is spatially $1$-periodic and $g \in C_{\mathrm{per}}(\mathbb{R})$:

1. **Spatial $C^\infty$ bootstrap**: `PDE.contDiff_spatial_periodicSchrodingerEvolution`, proving
   $u(\tau, \cdot) \in C^\infty(\mathbb{R})$ for all $\tau > 0$ and joint continuity of all spatial
   derivatives on $(0, \infty) \times \mathbb{R}$.
2. **Classical time-evolution of spatial derivatives**:
   `PDE.hasDerivAt_iteratedDeriv_periodicSchrodingerEvolution` and
   `PDE.hasDerivAt_periodicSchrodingerEvolution`.
3. **Joint interior space-time $C^\infty$ regularity**:
   `PDE.contDiffOn_periodicSchrodingerEvolution` on $(0, \infty) \times \mathbb{R}$.
4. **Two-sided Feynman–Kac positivity bounds**: `PDE.periodicSchrodingerEvolution_pos_bounds`,
   proved via parabolic comparison on $[0, T] \times \mathbb{R}$ combined with
   `PDE.heatCauchyPotential_periodic_bounds`.

## Main declarations

* `PDE.contDiff_spatial_periodicSchrodingerEvolution`.
* `PDE.hasDerivAt_iteratedDeriv_periodicSchrodingerEvolution`,
  `PDE.hasDerivAt_periodicSchrodingerEvolution`.
* `PDE.contDiffOn_periodicSchrodingerEvolution`.
* `PDE.periodicSchrodingerEvolution_pos_bounds`.

## References

* Quansen Jiu, Yuhan Cao, *Periodic Solutions to the Steady Viscous Burgers Equation: A
  Constructive Example*, arXiv:2608.05677 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian MeasureTheory Set Topology
open scoped ContDiff Convolution Interval NNReal

section InteriorSmoothing

private lemma periodic_fract_eq {g : ℝ → ℝ} (hg : Function.Periodic g 1) (y : ℝ) :
    g (Int.fract y) = g y := by
  have h1 := hg.int_mul ⌊y⌋ (Int.fract y)
  rw [mul_one, Int.fract_add_floor] at h1
  exact h1.symm

private lemma periodic_exists_bound {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g 1) :
    ∃ M ≥ 0, ∀ y : ℝ, |g y| ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun y ↦ ?_⟩
  have hmem : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  rw [← periodic_fract_eq hg_per y, ← Real.norm_eq_abs]
  exact (hB (Int.fract y) hmem).trans (le_max_left B 0)

private lemma periodic_slab_exists_bound {V : ℝ → ℝ → ℝ} (hV_cont : Continuous (Function.uncurry V))
    (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1) (a b : ℝ) :
    ∃ B ≥ 0, ∀ τ ∈ Icc a b, ∀ y : ℝ, |V τ y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).exists_bound_of_continuousOn hV_cont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun τ hτ y ↦ ?_⟩
  have hy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  rw [← periodic_fract_eq (hV_per τ) y, ← Real.norm_eq_abs]
  exact (hB (τ, Int.fract y) ⟨hτ, hy⟩).trans (le_max_left B 0)

private lemma periodic_deriv {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    Function.Periodic (deriv g) 1 := fun y ↦ by
  have hshift : (fun z ↦ g (z + 1)) = g := funext hg
  simpa [hshift] using (deriv_comp_add_const g 1 y).symm

private lemma periodic_iteratedDeriv {g : ℝ → ℝ} (hg : Function.Periodic g 1) (m : ℕ) :
    Function.Periodic (iteratedDeriv m g) 1 := by
  induction m generalizing g with
  | zero => simpa using hg
  | succ m ih =>
    rw [iteratedDeriv_succ']
    exact ih (periodic_deriv hg)

private lemma iteratedDeriv_two_iteratedDeriv (m : ℕ) (h : ℝ → ℝ) :
    iteratedDeriv 2 (iteratedDeriv m h) = iteratedDeriv (m + 2) h := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    add_comm 2 m, ← iteratedDeriv_eq_iterate]

private lemma contDiff_iteratedDeriv_snd_of_contDiff_uncurry {W : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) (m : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry fun t z ↦ iteratedDeriv m (W t) z) := by
  induction m generalizing W with
  | zero =>
    have heq : (Function.uncurry fun t z ↦ iteratedDeriv 0 (W t) z) = Function.uncurry W := by
      ext ⟨t, z⟩
      simp
    rwa [heq]
  | succ m ih =>
    let W' : ℝ → ℝ → ℝ := fun t z ↦ deriv (W t) z
    have hW'_eq : Function.uncurry W' =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry W) p (0, 1) := by
      ext ⟨t, z⟩
      have hd_emb : HasDerivAt (fun z' : ℝ ↦ (t, z')) (0, 1) z :=
        (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
      have hd_comp : HasDerivAt (W t) (fderiv ℝ (Function.uncurry W) (t, z) (0, 1)) z :=
        (hW.differentiable (by simp) (t, z)).hasFDerivAt.comp_hasDerivAt z hd_emb
      exact hd_comp.deriv
    have hfderiv_cd : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry W)) :=
      contDiffOn_univ.mp ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hW.contDiffOn).2
    have hW'_cd : ContDiff ℝ ∞ (Function.uncurry W') := by
      rw [hW'_eq]
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfderiv_cd
    have hres := ih hW'_cd
    have hsucc : (Function.uncurry fun t z ↦ iteratedDeriv (m + 1) (W t) z) =
        Function.uncurry fun t z ↦ iteratedDeriv m (W' t) z := by
      ext ⟨t, z⟩
      simp only [Function.uncurry, W', iteratedDeriv_succ']
    rwa [hsucc]

private lemma contDiff_slice_snd {W : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) (t : ℝ) :
    ContDiff ℝ ∞ (W t) :=
  hW.comp (contDiff_const.prodMk contDiff_id)

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma clamped_global_bound {H : ℝ → ℝ → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_per : ∀ s : ℝ, Function.Periodic (H s) 1)
    {T : ℝ} (hT : 0 ≤ T)
    (hH_clamp : ∀ s z : ℝ, H (projIcc 0 T hT s : ℝ) z = H s z) :
    ∃ M ≥ 0, ∀ s z : ℝ, |H s z| ≤ M := by
  obtain ⟨M, hM_nn, hM⟩ := periodic_slab_exists_bound hH_cont hH_per 0 T
  refine ⟨M, hM_nn, fun s z ↦ ?_⟩
  rw [← hH_clamp s z]
  exact hM (projIcc 0 T hT s : ℝ) (projIcc 0 T hT s).property z

/-- **Instantaneous spatial $C^\infty$ smoothing and joint continuity of spatial derivatives** for
`PDE.periodicSchrodingerEvolution V g`: for every $\tau > 0$, `u τ` is $C^\infty$ on $\mathbb{R}$,
and for every $m \in \mathbb{N}$, $(\tau, y) \mapsto \partial_y^m u(\tau, y)$ is jointly continuous
on $(0, \infty) \times \mathbb{R}$. -/
theorem contDiff_spatial_periodicSchrodingerEvolution {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_smooth : ContDiff ℝ ∞ (Function.uncurry V))
    (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    (∀ τ : ℝ, 0 < τ → ContDiff ℝ ∞ (periodicSchrodingerEvolution V g τ)) ∧
      ∀ m : ℕ, ContinuousOn
        (fun p : ℝ × ℝ ↦ iteratedDeriv m (periodicSchrodingerEvolution V g p.1) p.2)
        (Ioi (0 : ℝ) ×ˢ univ) := by
  set u := periodicSchrodingerEvolution V g
  have hV_cont : Continuous (Function.uncurry V) := hV_smooth.continuous
  have hu_cont : Continuous (Function.uncurry u) :=
    continuous_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per
  have hu_per : ∀ τ : ℝ, Function.Periodic (u τ) 1 :=
    periodic_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per
  have hboot : ∀ m : ℕ,
      (∀ τ : ℝ, 0 < τ → ContDiff ℝ m (u τ)) ∧
        ∀ k ≤ m, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (u p.1) p.2)
          (Ioi (0 : ℝ) ×ˢ univ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun τ _ ↦ contDiff_zero.mpr
        ((hu_cont.comp (continuous_const.prodMk continuous_id)).congr fun _ ↦ rfl),
        fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      exact hu_cont.continuousOn.congr fun p _ ↦ by simp [Function.uncurry]
    | succ m ih =>
      rcases ih with ⟨hu_cd_m, hu_cont_m⟩
      have hstep : ∀ τ₀ : ℝ, 0 < τ₀ →
          ContDiff ℝ (m + 1 : ℕ) (u τ₀) ∧
            ∀ y₀ : ℝ, ContinuousAt
              (fun p : ℝ × ℝ ↦ iteratedDeriv (m + 1) (u p.1) p.2) (τ₀, y₀) := by
        intro τ₀ hτ₀
        set δ : ℝ := τ₀ / 2
        have hδ_pos : 0 < δ := half_pos hτ₀
        set T_cl : ℝ := 2 * δ
        have hTcl_pos : 0 < T_cl := by positivity
        let cl : ℝ → Icc (0 : ℝ) T_cl := projIcc 0 T_cl hTcl_pos.le
        let ts : ℝ → ℝ := fun s ↦ δ + (cl s : ℝ)
        have hts_pos : ∀ s : ℝ, 0 < ts s := fun s ↦ by
          dsimp [ts]
          linarith [(cl s).property.1]
        have hts_cont : Continuous ts :=
          continuous_const.add (continuous_subtypeVal.comp continuous_projIcc)
        let F_cl : ℝ → ℝ → ℝ := fun s z ↦ V (ts s) z * u (ts s) z
        have hF_cd : ∀ s : ℝ, ContDiff ℝ m (F_cl s) := fun s ↦
          ((contDiff_slice_snd hV_smooth (ts s)).of_le (by simp)).mul
            (hu_cd_m (ts s) (hts_pos s))
        have hF_per : ∀ s : ℝ, Function.Periodic (F_cl s) 1 := fun s z ↦ by
          simp [F_cl, hV_per (ts s) z, hu_per (ts s) z]
        have hF_cont_k : ∀ k ≤ m,
            Continuous (Function.uncurry fun s z ↦ iteratedDeriv k (F_cl s) z) := by
          intro k hk
          have hleib : (Function.uncurry fun s z ↦ iteratedDeriv k (F_cl s) z) =
              fun p : ℝ × ℝ ↦ ∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * iteratedDeriv i (V (ts p.1)) p.2 *
                  iteratedDeriv (k - i) (u (ts p.1)) p.2 := by
            ext ⟨s, z⟩
            have hVs : ContDiff ℝ k (V (ts s)) :=
              (contDiff_slice_snd hV_smooth (ts s)).of_le (by simp)
            have hus : ContDiff ℝ k (u (ts s)) :=
              (hu_cd_m (ts s) (hts_pos s)).of_le (by exact_mod_cast hk)
            exact iteratedDeriv_fun_mul hVs.contDiffAt hus.contDiffAt
          rw [hleib]
          refine continuous_sum_finset _ fun i _ ↦ ?_
          have hi_le : k - i ≤ m := (Nat.sub_le k i).trans hk
          have hc_V : Continuous fun p : ℝ × ℝ ↦ iteratedDeriv i (V (ts p.1)) p.2 :=
            ((contDiff_iteratedDeriv_snd_of_contDiff_uncurry hV_smooth i).continuous.comp
              ((hts_cont.comp continuous_fst).prodMk continuous_snd)).congr fun _ ↦ rfl
          have hc_u : Continuous fun p : ℝ × ℝ ↦ iteratedDeriv (k - i) (u (ts p.1)) p.2 :=
            ((hu_cont_m (k - i) hi_le).comp_continuous
              ((hts_cont.comp continuous_fst).prodMk continuous_snd)
              fun p ↦ ⟨hts_pos p.1, trivial⟩).congr fun _ ↦ rfl
          exact (continuous_const.mul hc_V).mul hc_u
        let G_m : ℝ → ℝ → ℝ := fun s z ↦ iteratedDeriv m (F_cl s) z
        have hGm_cont : Continuous (Function.uncurry G_m) := hF_cont_k m le_rfl
        have hGm_per : ∀ s : ℝ, Function.Periodic (G_m s) 1 :=
          fun s ↦ periodic_iteratedDeriv (hF_per s) m
        have hGm_clamp : ∀ s z : ℝ, G_m (cl s : ℝ) z = G_m s z := fun s z ↦ by
          have hcl_idem : cl (cl s : ℝ) = cl s := projIcc_of_mem hTcl_pos.le (cl s).property
          have hts_idem : ts (cl s : ℝ) = ts s := by simp [ts, hcl_idem]
          have hF_idem : F_cl (cl s : ℝ) = F_cl s := funext fun w ↦ by simp [F_cl, hts_idem]
          simp [G_m, hF_idem]
        obtain ⟨MG, _, hMG⟩ := clamped_global_bound hGm_cont hGm_per hTcl_pos.le hGm_clamp
        have hMG_norm : ∀ s z : ℝ, ‖G_m s z‖ ≤ MG := fun s z ↦ by
          rw [Real.norm_eq_abs]; exact hMG s z
        have hrestart_cl : ∀ σ ∈ Ioc (0 : ℝ) T_cl,
            u (δ + σ) = TauCeti.heatCauchyPotential (u δ) σ -
              TauCeti.heatDuhamelPotential F_cl σ := by
          intro σ hσ
          ext y
          dsimp only [u]
          rw [Pi.sub_apply, periodicSchrodingerEvolution_restart hV_cont hV_per hg_cont hg_per
            hδ_pos.le hσ.1.le y]
          congr 1
          rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ.1.le,
            TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ.1.le]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hσ.1.le] at hs
          have hs_mem : s ∈ Icc (0 : ℝ) T_cl := ⟨hs.1, hs.2.trans hσ.2⟩
          have hFs : (fun z ↦ V (δ + s) z * u (δ + s) z) = F_cl s :=
            funext fun z ↦ by simp [F_cl, ts, cl, projIcc_of_mem hTcl_pos.le hs_mem, u]
          rw [hFs]
        have huδ_cont : Continuous (u δ) := (hu_cd_m δ hδ_pos).continuous
        have hduh_cd_succ : ∀ σ : ℝ, 0 < σ →
            ContDiff ℝ (m + 1 : ℕ) (TauCeti.heatDuhamelPotential F_cl σ) ∧
              iteratedDeriv (m + 1) (TauCeti.heatDuhamelPotential F_cl σ) =
                fun y ↦ fderiv ℝ (TauCeti.heatDuhamelPotential G_m σ) y 1 := by
          intro σ hσ
          obtain ⟨hcd_m, hit_m⟩ :=
            iteratedDeriv_heatDuhamelPotential_periodic hF_cd hF_per hF_cont_k hσ.le
          have hcd_1 : ContDiff ℝ 1 (TauCeti.heatDuhamelPotential G_m σ) :=
            TauCeti.contDiff_heatDuhamelPotential hGm_cont.stronglyMeasurable
              (ae_of_all _ fun s ↦ ae_of_all _ fun z ↦ hMG_norm s z) hσ
          have hcd_m1 : ContDiff ℝ (m + 1 : ℕ) (TauCeti.heatDuhamelPotential F_cl σ) :=
            contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mpr ⟨hcd_m, hit_m ▸ hcd_1⟩
          refine ⟨hcd_m1, ?_⟩
          ext y
          rw [iteratedDeriv_succ, hit_m]
          rfl
        have hcp_smooth := continuousOn_iteratedDeriv_heatCauchyPotential huδ_cont (hu_per δ)
          (m + 1)
        have hδ_mem : δ ∈ Ioc (0 : ℝ) T_cl := ⟨hδ_pos, by dsimp [T_cl]; linarith⟩
        have hτ₀_eq : δ + δ = τ₀ := add_halves τ₀
        have hu_τ₀_cd : ContDiff ℝ (m + 1 : ℕ) (u τ₀) := by
          rw [← hτ₀_eq, hrestart_cl δ hδ_mem]
          exact ((hcp_smooth.1 δ hδ_pos).of_le (by simp)).sub
            (hduh_cd_succ δ hδ_pos).1
        refine ⟨hu_τ₀_cd, fun y₀ ↦ ?_⟩
        have hgrad_cont : ContinuousOn
            (fun q : ℝ × ℝ ↦ fderiv ℝ (TauCeti.heatDuhamelPotential G_m q.1) q.2 1)
            (Ioi (0 : ℝ) ×ˢ univ) :=
          (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
            ((TauCeti.continuousOn_fderiv_heatDuhamelPotential hGm_cont hMG_norm).mono
              (prod_mono Ioi_subset_Ici_self Subset.rfl))
        let rhs_fn : ℝ × ℝ → ℝ := fun q ↦
          iteratedDeriv (m + 1) (TauCeti.heatCauchyPotential (u δ) q.1) q.2 -
            fderiv ℝ (TauCeti.heatDuhamelPotential G_m q.1) q.2 1
        let shift_fn : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 - δ, p.2)
        have hrhs_cont : ContinuousOn rhs_fn (Ioi (0 : ℝ) ×ˢ univ) :=
          hcp_smooth.2.sub hgrad_cont
        have hshift_cont : Continuous shift_fn :=
          (continuous_fst.sub continuous_const).prodMk continuous_snd
        have hcomp_at : ContinuousAt (rhs_fn ∘ shift_fn) (τ₀, y₀) := by
          have hpos_sub : 0 < τ₀ - δ := by dsimp only [δ]; linarith
          have hmem_nhds : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (shift_fn (τ₀, y₀)) :=
            (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hpos_sub, trivial⟩
          exact ContinuousAt.comp (g := rhs_fn) (f := shift_fn)
            (hrhs_cont.continuousAt hmem_nhds) hshift_cont.continuousAt
        refine hcomp_at.congr_of_eventuallyEq ?_
        have hopen_win : Ioo δ (δ + T_cl) ×ˢ (univ : Set ℝ) ∈ 𝓝 (τ₀, y₀) := by
          refine (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨?_, ?_⟩, trivial⟩
          · dsimp only [δ]; linarith
          · dsimp only [δ, T_cl]; linarith
        filter_upwards [hopen_win] with p hp
        rcases p with ⟨τ, y⟩
        rcases hp with ⟨hτ_win, -⟩
        set σ := τ - δ
        have hσ_pos : 0 < σ := sub_pos.mpr hτ_win.1
        have hσ_le : σ ≤ T_cl := by dsimp only [σ]; linarith [hτ_win.2]
        have hτ_split : τ = δ + σ := by dsimp only [σ]; ring
        have hcp_cd : ContDiff ℝ (m + 1 : ℕ) (TauCeti.heatCauchyPotential (u δ) σ) :=
          (hcp_smooth.1 σ hσ_pos).of_le (by simp)
        obtain ⟨hduh_cd, hduh_it⟩ := hduh_cd_succ σ hσ_pos
        change iteratedDeriv (m + 1) (u τ) y =
          iteratedDeriv (m + 1) (TauCeti.heatCauchyPotential (u δ) σ) y -
            fderiv ℝ (TauCeti.heatDuhamelPotential G_m σ) y 1
        rw [hτ_split, hrestart_cl σ ⟨hσ_pos, hσ_le⟩]
        change iteratedDeriv (m + 1)
            (fun z ↦ TauCeti.heatCauchyPotential (u δ) σ z -
              TauCeti.heatDuhamelPotential F_cl σ z) y = _
        rw [iteratedDeriv_fun_sub hcp_cd.contDiffAt hduh_cd.contDiffAt, hduh_it]
      refine ⟨fun τ hτ ↦ (hstep τ hτ).1, fun k hk ↦ ?_⟩
      rcases Nat.of_le_succ hk with hk_le | rfl
      · exact hu_cont_m k hk_le
      · intro p hp
        exact ((hstep p.1 hp.1).2 p.2).continuousWithinAt
  exact ⟨fun τ hτ ↦ contDiff_infty.mpr fun m ↦ (hboot m).1 τ hτ,
    fun m ↦ (hboot m).2 m le_rfl⟩

/-- **Time derivative of spatial derivatives:** for every $m \in \mathbb{N}$, $\tau > 0$, and
$y \in \mathbb{R}$, $s \mapsto \partial_y^m u(s, y)$ is differentiable at $\tau$ with derivative
$\partial_y^{m + 2} u(\tau, y) - \partial_y^m (V(\tau, \cdot)\,u(\tau, \cdot))(y)$. -/
theorem hasDerivAt_iteratedDeriv_periodicSchrodingerEvolution {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_smooth : ContDiff ℝ ∞ (Function.uncurry V))
    (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1)
    (m : ℕ) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv m (periodicSchrodingerEvolution V g s) y)
      (iteratedDeriv (m + 2) (periodicSchrodingerEvolution V g τ) y -
        iteratedDeriv m (fun z ↦ V τ z * periodicSchrodingerEvolution V g τ z) y) τ := by
  set u := periodicSchrodingerEvolution V g
  have hV_cont : Continuous (Function.uncurry V) := hV_smooth.continuous
  have hu_per : ∀ s : ℝ, Function.Periodic (u s) 1 :=
    periodic_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per
  obtain ⟨hu_smooth, hu_it_cont⟩ :=
    contDiff_spatial_periodicSchrodingerEvolution hV_smooth hV_per hg_cont hg_per
  set δ : ℝ := τ / 2
  have hδ_pos : 0 < δ := half_pos hτ
  set T_cl : ℝ := 2 * δ
  have hTcl_pos : 0 < T_cl := by positivity
  let cl : ℝ → Icc (0 : ℝ) T_cl := projIcc 0 T_cl hTcl_pos.le
  let ts : ℝ → ℝ := fun s ↦ δ + (cl s : ℝ)
  have hts_pos : ∀ s : ℝ, 0 < ts s := fun s ↦ by dsimp [ts]; linarith [(cl s).property.1]
  have hts_cont : Continuous ts :=
    continuous_const.add (continuous_subtypeVal.comp continuous_projIcc)
  let F_cl : ℝ → ℝ → ℝ := fun s z ↦ V (ts s) z * u (ts s) z
  have hF_smooth : ∀ s : ℝ, ContDiff ℝ ∞ (F_cl s) := fun s ↦
    (contDiff_slice_snd hV_smooth (ts s)).mul (hu_smooth (ts s) (hts_pos s))
  have hF_per : ∀ s : ℝ, Function.Periodic (F_cl s) 1 := fun s z ↦ by
    simp [F_cl, hV_per (ts s) z, hu_per (ts s) z]
  have hF_cont_all : ∀ k : ℕ,
      Continuous (Function.uncurry fun s z ↦ iteratedDeriv k (F_cl s) z) := by
    intro k
    have hleib : (Function.uncurry fun s z ↦ iteratedDeriv k (F_cl s) z) =
        fun p : ℝ × ℝ ↦ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i (V (ts p.1)) p.2 *
            iteratedDeriv (k - i) (u (ts p.1)) p.2 := by
      ext ⟨s, z⟩
      have hVs : ContDiff ℝ k (V (ts s)) :=
        (contDiff_slice_snd hV_smooth (ts s)).of_le (by simp)
      have hus : ContDiff ℝ k (u (ts s)) :=
        (hu_smooth (ts s) (hts_pos s)).of_le (by simp)
      exact iteratedDeriv_fun_mul hVs.contDiffAt hus.contDiffAt
    rw [hleib]
    refine continuous_sum_finset _ fun i _ ↦ ?_
    have hc_V : Continuous fun p : ℝ × ℝ ↦ iteratedDeriv i (V (ts p.1)) p.2 :=
      ((contDiff_iteratedDeriv_snd_of_contDiff_uncurry hV_smooth i).continuous.comp
        ((hts_cont.comp continuous_fst).prodMk continuous_snd)).congr fun _ ↦ rfl
    have hc_u : Continuous fun p : ℝ × ℝ ↦ iteratedDeriv (k - i) (u (ts p.1)) p.2 :=
      ((hu_it_cont (k - i)).comp_continuous
        ((hts_cont.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨hts_pos p.1, trivial⟩).congr fun _ ↦ rfl
    exact (continuous_const.mul hc_V).mul hc_u
  let G_m : ℝ → ℝ → ℝ := fun s z ↦ iteratedDeriv m (F_cl s) z
  let G_m1 : ℝ → ℝ → ℝ := fun s z ↦ iteratedDeriv (m + 1) (F_cl s) z
  have hGm_cont : Continuous (Function.uncurry G_m) := hF_cont_all m
  have hGm1_cont : Continuous (Function.uncurry G_m1) := hF_cont_all (m + 1)
  have hGm_per : ∀ s : ℝ, Function.Periodic (G_m s) 1 :=
    fun s ↦ periodic_iteratedDeriv (hF_per s) m
  have hGm1_per : ∀ s : ℝ, Function.Periodic (G_m1 s) 1 :=
    fun s ↦ periodic_iteratedDeriv (hF_per s) (m + 1)
  have hF_clamp : ∀ s : ℝ, F_cl (projIcc 0 T_cl hTcl_pos.le s : ℝ) = F_cl s := fun s ↦ by
    have hcl_idem : cl (cl s : ℝ) = cl s := projIcc_of_mem hTcl_pos.le (cl s).property
    ext w
    simp [F_cl, ts, cl, hcl_idem]
  obtain ⟨MG, _, hMG⟩ := clamped_global_bound hGm_cont hGm_per hTcl_pos.le
    (fun s z ↦ by dsimp only [G_m]; rw [hF_clamp s])
  obtain ⟨LG, hLG_nn, hLG⟩ := clamped_global_bound hGm1_cont hGm1_per hTcl_pos.le
    (fun s z ↦ by dsimp only [G_m1]; rw [hF_clamp s])
  let C_LG : ℝ≥0 := ⟨LG, hLG_nn⟩
  have hGm_holder : ∀ s : ℝ, HolderWith C_LG 1 (G_m s) := fun s ↦ by
    have hcd : ContDiff ℝ 1 (G_m s) := by
      have h1 : ContDiff ℝ (m + 1 : ℕ) (F_cl s) :=
        (hF_smooth s).of_le (by simp)
      exact (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp h1).2
    have hlip : LipschitzWith C_LG (G_m s) := by
      apply lipschitzWith_of_nnNorm_deriv_le (hcd.differentiable one_ne_zero)
      intro z
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      have hd_eq : deriv (G_m s) z = G_m1 s z := by
        simp only [G_m, G_m1, iteratedDeriv_succ]
      rw [hd_eq]
      exact hLG s z
    exact hlip.holderWith
  have hδ_in : δ ∈ Ioo (0 : ℝ) T_cl := ⟨hδ_pos, by dsimp [T_cl]; linarith⟩
  have hd_duh : HasDerivAt (fun σ ↦ TauCeti.heatDuhamelPotential G_m σ y)
      (iteratedDeriv (m + 2) (TauCeti.heatDuhamelPotential F_cl δ) y + G_m δ y) δ := by
    have hslice_y : Continuous (fun s : ℝ ↦ G_m s y) :=
      hGm_cont.comp (continuous_id.prodMk (continuous_const (y := y)))
    have hd1 := TauCeti.hasDerivAt_heatDuhamelPotential (T := T_cl) (M := MG)
      (H := C_LG) (α := 1) (x := y) hGm_cont.stronglyMeasurable
      (ae_of_all _ fun s ↦ ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hMG s z)
      (ae_of_all _ fun s ↦ hGm_holder s)
      one_pos one_lt_two hδ_in hslice_y.continuousAt
    simp only [laplacian_eq_iteratedDeriv_real] at hd1
    have hit_m := (iteratedDeriv_heatDuhamelPotential_periodic (m := m)
      (fun s ↦ (hF_smooth s).of_le (by simp)) hF_per
      (fun k _ ↦ hF_cont_all k) hδ_pos.le).2
    rw [← hit_m, iteratedDeriv_two_iteratedDeriv] at hd1
    exact hd1
  let h_m : ℝ → ℝ := iteratedDeriv m (u δ)
  have hhm_cont : Continuous h_m :=
    ((hu_it_cont m).comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hδ_pos, trivial⟩).congr fun _ ↦ rfl
  have hhm_per : Function.Periodic h_m 1 := periodic_iteratedDeriv (hu_per δ) m
  obtain ⟨Mhm, _, hMhm⟩ := periodic_exists_bound hhm_cont hhm_per
  have hMhm_norm : ∀ z : ℝ, ‖h_m z‖ ≤ Mhm := fun z ↦ by rw [Real.norm_eq_abs]; exact hMhm z
  have hd_cp : HasDerivAt (fun σ ↦ TauCeti.heatCauchyPotential h_m σ y)
      (iteratedDeriv (m + 2) (TauCeti.heatCauchyPotential (u δ) δ) y) δ := by
    have h1 := TauCeti.hasDerivAt_heatKernel_convolution hδ_pos (ae_of_all _ hMhm_norm) y
    simp only [laplacian_eq_iteratedDeriv_real] at h1
    have hconv_δ : TauCeti.heatKernel δ ⋆ h_m =
        iteratedDeriv m (TauCeti.heatCauchyPotential (u δ) δ) := by
      rw [← TauCeti.heatCauchyPotential_eq_convolution_fun h_m hδ_pos]
      exact (iteratedDeriv_heatCauchyPotential_periodic (m := m)
        ((hu_smooth δ hδ_pos).of_le (by simp)) (hu_per δ) δ).2.symm
    rw [hconv_δ, iteratedDeriv_two_iteratedDeriv] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hδ_pos] with σ hσ
    exact TauCeti.heatCauchyPotential_eq_convolution h_m hσ y
  have hd_shift : HasDerivAt (fun s : ℝ ↦ s - δ) 1 τ := (hasDerivAt_id τ).sub_const δ
  have hτ_sub_δ : τ - δ = δ := by dsimp [δ]; ring
  have hd_diff : HasDerivAt
      (fun s ↦ TauCeti.heatCauchyPotential h_m (s - δ) y -
        TauCeti.heatDuhamelPotential G_m (s - δ) y)
      (iteratedDeriv (m + 2) (TauCeti.heatCauchyPotential (u δ) δ) y -
        (iteratedDeriv (m + 2) (TauCeti.heatDuhamelPotential F_cl δ) y + G_m δ y)) τ := by
    have hbase : HasDerivAt
        (fun σ ↦ TauCeti.heatCauchyPotential h_m σ y -
          TauCeti.heatDuhamelPotential G_m σ y)
        (iteratedDeriv (m + 2) (TauCeti.heatCauchyPotential (u δ) δ) y -
          (iteratedDeriv (m + 2) (TauCeti.heatDuhamelPotential F_cl δ) y + G_m δ y))
        (τ - δ) := by
      rw [hτ_sub_δ]
      exact hd_cp.sub hd_duh
    exact (hbase.comp τ hd_shift).congr_deriv (mul_one _)
  have hrestart_cl : ∀ σ ∈ Ioc (0 : ℝ) T_cl,
      u (δ + σ) = TauCeti.heatCauchyPotential (u δ) σ -
        TauCeti.heatDuhamelPotential F_cl σ := by
    intro σ hσ
    ext z
    dsimp only [u]
    rw [Pi.sub_apply, periodicSchrodingerEvolution_restart hV_cont hV_per hg_cont hg_per
      hδ_pos.le hσ.1.le z]
    congr 1
    rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ.1.le,
      TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hσ.1.le]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hσ.1.le] at hs
    have hs_mem : s ∈ Icc (0 : ℝ) T_cl := ⟨hs.1, hs.2.trans hσ.2⟩
    have hFs : (fun w ↦ V (δ + s) w * u (δ + s) w) = F_cl s :=
      funext fun w ↦ by simp [F_cl, ts, cl, projIcc_of_mem hTcl_pos.le hs_mem, u]
    rw [hFs]
  have hδ_mem : δ ∈ Ioc (0 : ℝ) T_cl := ⟨hδ_pos, hδ_in.2.le⟩
  have hτ_eq : δ + δ = τ := add_halves τ
  have hderiv_val :
      iteratedDeriv (m + 2) (TauCeti.heatCauchyPotential (u δ) δ) y -
        (iteratedDeriv (m + 2) (TauCeti.heatDuhamelPotential F_cl δ) y + G_m δ y) =
      iteratedDeriv (m + 2) (u τ) y - iteratedDeriv m (fun z ↦ V τ z * u τ z) y := by
    have hcp_cd2 := (iteratedDeriv_heatCauchyPotential_periodic (m := m + 2)
      ((hu_smooth δ hδ_pos).of_le (by simp)) (hu_per δ) δ).1
    have hduh_cd2 := (iteratedDeriv_heatDuhamelPotential_periodic (m := m + 2)
      (fun s ↦ (hF_smooth s).of_le (by simp)) hF_per
      (fun k _ ↦ hF_cont_all k) hδ_pos.le).1
    have hu_τ_m2 : iteratedDeriv (m + 2) (u τ) y =
        iteratedDeriv (m + 2) (TauCeti.heatCauchyPotential (u δ) δ) y -
          iteratedDeriv (m + 2) (TauCeti.heatDuhamelPotential F_cl δ) y := by
      rw [← hτ_eq, hrestart_cl δ hδ_mem]
      exact iteratedDeriv_fun_sub hcp_cd2.contDiffAt hduh_cd2.contDiffAt
    have hGm_δ : G_m δ y = iteratedDeriv m (fun z ↦ V τ z * u τ z) y := by
      have hFδ : F_cl δ = fun z ↦ V τ z * u τ z := by
        ext z
        simp [F_cl, ts, cl, projIcc_of_mem hTcl_pos.le ⟨hδ_pos.le, hδ_in.2.le⟩, hτ_eq]
      simp [G_m, hFδ]
    rw [hu_τ_m2, hGm_δ]
    ring
  rw [hderiv_val] at hd_diff
  refine hd_diff.congr_of_eventuallyEq ?_
  have hwin : Ioo δ (δ + T_cl) ∈ 𝓝 τ :=
    isOpen_Ioo.mem_nhds ⟨by dsimp [δ]; linarith, by dsimp [δ, T_cl]; linarith⟩
  filter_upwards [hwin] with s hs
  set σ := s - δ
  have hσ_mem : σ ∈ Ioc (0 : ℝ) T_cl := ⟨sub_pos.mpr hs.1, by dsimp [σ]; linarith [hs.2]⟩
  have hs_split : s = δ + σ := by dsimp [σ]; ring
  have hcp_m := iteratedDeriv_heatCauchyPotential_periodic (m := m)
    ((hu_smooth δ hδ_pos).of_le (by simp)) (hu_per δ) σ
  have hduh_m := iteratedDeriv_heatDuhamelPotential_periodic (m := m)
    (fun r ↦ (hF_smooth r).of_le (by simp)) hF_per
    (fun k _ ↦ hF_cont_all k) hσ_mem.1.le
  rw [hs_split, hrestart_cl σ hσ_mem]
  change iteratedDeriv m
      (fun z ↦ TauCeti.heatCauchyPotential (u δ) σ z -
        TauCeti.heatDuhamelPotential F_cl σ z) y = _
  rw [iteratedDeriv_fun_sub hcp_m.1.contDiffAt hduh_m.1.contDiffAt, hcp_m.2, hduh_m.2]

/-- **Classical Schrödinger-heat PDE for `PDE.periodicSchrodingerEvolution`:** for every $\tau > 0$
and $y \in \mathbb{R}$,
$\partial_\tau u(\tau, y) = \partial_{yy} u(\tau, y) - V(\tau, y) u(\tau, y)$. -/
theorem hasDerivAt_periodicSchrodingerEvolution {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_smooth : ContDiff ℝ ∞ (Function.uncurry V))
    (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1)
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    HasDerivAt (fun s ↦ periodicSchrodingerEvolution V g s y)
      (deriv (deriv (periodicSchrodingerEvolution V g τ)) y -
        V τ y * periodicSchrodingerEvolution V g τ y) τ := by
  have h0 := hasDerivAt_iteratedDeriv_periodicSchrodingerEvolution hV_smooth hV_per hg_cont hg_per
    0 hτ y
  have hit2 : iteratedDeriv 2 (periodicSchrodingerEvolution V g τ) y =
      deriv (deriv (periodicSchrodingerEvolution V g τ)) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  simpa only [zero_add, iteratedDeriv_zero, hit2] using h0

private lemma hasFDerivAt_of_partial_derivs {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {G g₁ g₂ : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ω)
    (hd₁ : ∀ p ∈ Ω, HasDerivAt (fun s ↦ G (s, p.2)) (g₁ p) p.1)
    (hg₁_cont : ContinuousAt g₁ p₀)
    (hd₂ : HasDerivAt (fun z ↦ G (p₀.1, z)) (g₂ p₀) p₀.2) :
    HasFDerivAt G
      (g₁ p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  set L : ℝ × ℝ →L[ℝ] ℝ :=
    g₁ p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨δ_open, hδ_open_pos, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
  obtain ⟨δ_c, hδ_c_pos, hball_c⟩ :=
    Metric.mem_nhds_iff.mp (hg₁_cont (Metric.ball_mem_nhds (g₁ p₀) hc2))
  set δ₁ : ℝ := min δ_open δ_c
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_open_pos hδ_c_pos
  have h2_little := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd₂)
  rw [Asymptotics.isLittleO_iff] at h2_little
  obtain ⟨δ₂, hδ₂_pos, hball_2⟩ := Metric.mem_nhds_iff.mp (h2_little hc2)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ₁_pos hδ₂_pos)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt1 : ‖h‖ < δ₁ := hh.trans_le (min_le_left _ _)
  have hh_lt2 : ‖h‖ < δ₂ := hh.trans_le (min_le_right _ _)
  have hh1_le : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have hh2_le : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  let φ : ℝ → ℝ := fun s ↦ G (s, p₀.2 + h.2) - g₁ p₀ * (s - p₀.1)
  have hseg_in : ∀ s ∈ uIcc p₀.1 (p₀.1 + h.1),
      (s, p₀.2 + h.2) ∈ Metric.ball p₀ δ₁ := by
    intro s hs
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have hs_le : |s - p₀.1| ≤ |h.1| := by
        rcases le_total p₀.1 (p₀.1 + h.1) with hle | hge
        · rw [uIcc_of_le hle] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (by linarith)]
          linarith [hs.2]
        · rw [uIcc_of_ge hge] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (by linarith)]
          linarith [hs.1]
      have hh1_abs : |h.1| < δ₁ := by simpa [Real.norm_eq_abs] using hh1_le.trans_lt hh_lt1
      rw [Real.dist_eq]
      exact hs_le.trans_lt hh1_abs
    · simpa [Real.dist_eq, Real.norm_eq_abs] using hh2_le.trans_lt hh_lt1
  have hφ_deriv : ∀ s ∈ uIcc p₀.1 (p₀.1 + h.1),
      HasDerivWithinAt φ (g₁ (s, p₀.2 + h.2) - g₁ p₀) (uIcc p₀.1 (p₀.1 + h.1)) s := by
    intro s hs
    have hmemΩ : (s, p₀.2 + h.2) ∈ Ω :=
      hball_Ω (Metric.ball_subset_ball (min_le_left _ _) (hseg_in s hs))
    have hdG := hd₁ (s, p₀.2 + h.2) hmemΩ
    have hd_lin : HasDerivAt (fun r ↦ g₁ p₀ * (r - p₀.1)) (g₁ p₀) s :=
      (((hasDerivAt_id' s).sub_const p₀.1).const_mul (g₁ p₀)).congr_deriv (mul_one _)
    exact (hdG.sub hd_lin).hasDerivWithinAt
  have hφ_bd : ∀ s ∈ uIcc p₀.1 (p₀.1 + h.1),
      ‖g₁ (s, p₀.2 + h.2) - g₁ p₀‖ ≤ c / 2 := by
    intro s hs
    have hmem_c : g₁ (s, p₀.2 + h.2) ∈ Metric.ball (g₁ p₀) (c / 2) :=
      hball_c (Metric.ball_subset_ball (min_le_right _ _) (hseg_in s hs))
    rw [Metric.mem_ball, dist_eq_norm] at hmem_c
    exact hmem_c.le
  have hA_le : ‖φ (p₀.1 + h.1) - φ p₀.1‖ ≤ (c / 2) * ‖h‖ := by
    have hmvt := (convex_uIcc p₀.1 (p₀.1 + h.1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_bd left_mem_uIcc right_mem_uIcc
    rw [add_sub_cancel_left] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hh1_le hc2.le)
  have hB_le : ‖G (p₀.1, p₀.2 + h.2) - G (p₀.1, p₀.2) - h.2 • g₂ p₀‖ ≤ (c / 2) * ‖h‖ := by
    have hh2_ball : h.2 ∈ Metric.ball (0 : ℝ) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hh2_le.trans_lt hh_lt2
    exact (hball_2 hh2_ball).trans (mul_le_mul_of_nonneg_left hh2_le hc2.le)
  have hsplit : G (p₀ + h) - G p₀ - L h =
      (φ (p₀.1 + h.1) - φ p₀.1) +
        (G (p₀.1, p₀.2 + h.2) - G (p₀.1, p₀.2) - h.2 • g₂ p₀) := by
    have hp₀_add : p₀ + h = (p₀.1 + h.1, p₀.2 + h.2) := rfl
    rw [hp₀_add]
    simp only [φ, L, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [hsplit]
  calc ‖(φ (p₀.1 + h.1) - φ p₀.1) +
        (G (p₀.1, p₀.2 + h.2) - G (p₀.1, p₀.2) - h.2 • g₂ p₀)‖
      ≤ ‖φ (p₀.1 + h.1) - φ p₀.1‖ +
          ‖G (p₀.1, p₀.2 + h.2) - G (p₀.1, p₀.2) - h.2 • g₂ p₀‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add hA_le hB_le
    _ = c * ‖h‖ := by ring

/-- **Joint interior space-time $C^\infty$ regularity:** `PDE.periodicSchrodingerEvolution V g` is
jointly $C^\infty$ on the open half-space $(0, \infty) \times \mathbb{R}$. -/
theorem contDiffOn_periodicSchrodingerEvolution {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_smooth : ContDiff ℝ ∞ (Function.uncurry V))
    (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    ContDiffOn ℝ ∞ (Function.uncurry (periodicSchrodingerEvolution V g))
      (Ioi (0 : ℝ) ×ˢ univ) := by
  set u := periodicSchrodingerEvolution V g
  set Ω : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hΩ_open : IsOpen Ω := isOpen_Ioi.prod isOpen_univ
  obtain ⟨hu_smooth, hu_it_cont⟩ :=
    contDiff_spatial_periodicSchrodingerEvolution hV_smooth hV_per hg_cont hg_per
  have hind : ∀ n : ℕ, ∀ m : ℕ,
      ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ iteratedDeriv m (u p.1) p.2) Ω := by
    intro n
    induction n with
    | zero =>
      intro m
      exact contDiffOn_zero.mpr (hu_it_cont m)
    | succ n ih =>
      intro m
      let g₁ : ℝ × ℝ → ℝ := fun p ↦
        iteratedDeriv (m + 2) (u p.1) p.2 -
          ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * iteratedDeriv i (V p.1) p.2 *
              iteratedDeriv (m - i) (u p.1) p.2
      let g₂ : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv (m + 1) (u p.1) p.2
      have hg₁_cd : ContDiffOn ℝ n g₁ Ω := by
        refine (ih (m + 2)).sub (ContDiffOn.sum fun i _ ↦ ?_)
        have hVi : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ iteratedDeriv i (V p.1) p.2) Ω :=
          ((contDiff_iteratedDeriv_snd_of_contDiff_uncurry hV_smooth i).of_le
            (by exact_mod_cast le_top)).contDiffOn
        exact (contDiffOn_const.mul hVi).mul (ih (m - i))
      have hg₂_cd : ContDiffOn ℝ n g₂ Ω := ih (m + 1)
      let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
        g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ
      have hf'_cd : ContDiffOn ℝ n f' Ω :=
        (hg₁_cd.smul contDiffOn_const).add (hg₂_cd.smul contDiffOn_const)
      have hsucc : ContDiffOn ℝ ((n : ℕ∞ω) + 1)
          (fun p : ℝ × ℝ ↦ iteratedDeriv m (u p.1) p.2) Ω := by
        rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hΩ_open.uniqueDiffOn]
        refine ⟨by simp, f', hf'_cd, fun p₀ hp₀ ↦ ?_⟩
        refine (hasFDerivAt_of_partial_derivs (G := fun p ↦ iteratedDeriv m (u p.1) p.2)
          hΩ_open hp₀ (fun p hp ↦ ?_)
          (hg₁_cd.continuousOn.continuousAt (hΩ_open.mem_nhds hp₀)) ?_).hasFDerivWithinAt
        · have hd := hasDerivAt_iteratedDeriv_periodicSchrodingerEvolution hV_smooth hV_per
            hg_cont hg_per m hp.1 p.2
          have hVs : ContDiff ℝ m (V p.1) :=
            (contDiff_slice_snd hV_smooth p.1).of_le (by simp)
          have hus : ContDiff ℝ m (u p.1) :=
            (hu_smooth p.1 hp.1).of_le (by simp)
          have hleib := iteratedDeriv_fun_mul (x := p.2) hVs.contDiffAt hus.contDiffAt
          dsimp only [g₁, u]
          rwa [← hleib]
        · have hu_m1 : ContDiff ℝ (m + 1 : ℕ) (u p₀.1) :=
            (hu_smooth p₀.1 hp₀.1).of_le (by simp)
          have hd_m : Differentiable ℝ (iteratedDeriv m (u p₀.1)) :=
            ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hu_m1).2).differentiable
              one_ne_zero
          have hd_at := (hd_m p₀.2).hasDerivAt
          dsimp only [g₂]
          rwa [iteratedDeriv_succ]
      exact_mod_cast hsucc
  refine contDiffOn_infty.mpr fun n ↦ ?_
  exact (hind n 0).congr fun p _ ↦ by simp [Function.uncurry]

end InteriorSmoothing

/-! ### Two-sided Feynman–Kac positivity bounds via parabolic comparison -/

section FeynmanKacBounds

/-- **Two-sided Feynman–Kac positivity bounds:** if $|V(\tau, y)| \le B$ on
$[0, T] \times \mathbb{R}$ ($T > 0$, $B \ge 0$) and $g \in C_{\mathrm{per}}(\mathbb{R})$ is
nonnegative, then `PDE.periodicSchrodingerEvolution V g T` satisfies explicit strictly positive
two-sided bounds proportional to $\int_0^1 g(z)\,dz$ uniformly in $y \in \mathbb{R}$. -/
theorem periodicSchrodingerEvolution_pos_bounds {V : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hV_smooth : ContDiff ℝ ∞ (Function.uncurry V))
    (hV_per : ∀ τ : ℝ, Function.Periodic (V τ) 1)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) (hg_nn : ∀ y : ℝ, 0 ≤ g y)
    {T B : ℝ} (hT : 0 < T) (hB_nn : 0 ≤ B)
    (hV_bd : ∀ τ ∈ Icc (0 : ℝ) T, ∀ y : ℝ, |V τ y| ≤ B) :
    ∀ y : ℝ,
      Real.exp (-B * T) * (Real.sqrt (4 * Real.pi * T))⁻¹ * Real.exp (-1 / (4 * T)) *
          (∫ z in (0 : ℝ)..1, g z) ≤ periodicSchrodingerEvolution V g T y ∧
        periodicSchrodingerEvolution V g T y ≤
          Real.exp (B * T) * Real.sqrt 2 * Real.exp (1 / (4 * T)) *
            (∫ z in (0 : ℝ)..1, g z) := by
  set u := periodicSchrodingerEvolution V g
  have hV_cont : Continuous (Function.uncurry V) := hV_smooth.continuous
  have hu_cont : Continuous (Function.uncurry u) :=
    continuous_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per
  have hu_per : ∀ τ : ℝ, Function.Periodic (u τ) 1 :=
    periodic_periodicSchrodingerEvolution hV_cont hV_per hg_cont hg_per
  obtain ⟨hu_smooth, -⟩ :=
    contDiff_spatial_periodicSchrodingerEvolution hV_smooth hV_per hg_cont hg_per
  obtain ⟨Mg, hMg_nn, hMg⟩ := periodic_exists_bound hg_cont hg_per
  have hMg_norm : ∀ z : ℝ, ‖g z‖ ≤ Mg := fun z ↦ by rw [Real.norm_eq_abs]; exact hMg z
  obtain ⟨Mu, hMu_nn, hMu⟩ := periodic_slab_exists_bound hu_cont hu_per 0 T
  let w₀ : ℝ → ℝ → ℝ := fun τ z ↦ TauCeti.heatCauchyPotential g τ z
  have hw₀_nn : ∀ τ z : ℝ, 0 ≤ w₀ τ z := fun τ z ↦ by
    dsimp [w₀]
    rw [TauCeti.heatCauchyPotential_def]
    refine integral_nonneg fun w ↦ ?_
    simp only [smul_eq_mul]
    exact mul_nonneg (TauCeti.heatKernel_pos one_pos w).le (hg_nn _)
  have hw₀_bd : ∀ τ z : ℝ, |w₀ τ z| ≤ Mg := fun τ z ↦ by
    rw [← Real.norm_eq_abs]
    exact TauCeti.norm_heatCauchyPotential_le hMg_norm τ z
  have hw₀_cont : Continuous (Function.uncurry w₀) :=
    TauCeti.continuous_heatCauchyPotential hg_cont hMg_norm
  have hw₀_cd : ∀ τ > 0, ContDiff ℝ ∞ (w₀ τ) :=
    (continuousOn_iteratedDeriv_heatCauchyPotential hg_cont hg_per 0).1
  have hw₀_dt : ∀ τ > 0, ∀ z : ℝ,
      HasDerivAt (fun s ↦ w₀ s z) (deriv (deriv (w₀ τ)) z) τ := by
    intro τ hτ z
    have h1 := TauCeti.hasDerivAt_heatKernel_convolution hτ (ae_of_all _ hMg_norm) z
    simp only [laplacian_eq_iteratedDeriv_real] at h1
    have hconv_τ : TauCeti.heatKernel τ ⋆ g = w₀ τ :=
      (TauCeti.heatCauchyPotential_eq_convolution_fun g hτ).symm
    rw [hconv_τ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    exact TauCeti.heatCauchyPotential_eq_convolution g hs z
  let w_lo : ℝ → ℝ → ℝ := fun τ z ↦ Real.exp (-B * τ) * w₀ τ z
  let w_hi : ℝ → ℝ → ℝ := fun τ z ↦ Real.exp (B * τ) * w₀ τ z
  have hw_lo_cont : Continuous (Function.uncurry w_lo) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul hw₀_cont
  have hw_hi_cont : Continuous (Function.uncurry w_hi) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul hw₀_cont
  have hlo_cmp : ∀ τ ∈ Icc (0 : ℝ) T, ∀ z : ℝ, w_lo τ z ≤ u τ z := by
    refine TauCeti.PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
      (a := fun _ _ ↦ 1) (b := fun _ _ ↦ 0) (c := fun τ z ↦ -V τ z)
      (Lam := 1) (β := 0) (γ := B) (u := w_lo) (v := u)
      (fun _ _ _ ↦ zero_le_one)
      (fun _ _ z ↦ by nlinarith [sq_nonneg z])
      (fun _ _ z ↦ by simp)
      (fun τ hτ z ↦ by linarith [(abs_le.mp (hV_bd τ (Ioo_subset_Icc_self hτ) z)).1])
      hw_lo_cont.continuousOn hu_cont.continuousOn
      ⟨Mg + Mu, ?_⟩
      (fun τ hτ z ↦ ((contDiff_const.mul (hw₀_cd τ hτ.1)).of_le (by simp)).contDiffAt)
      (fun τ hτ z ↦ ((hu_smooth τ hτ.1).of_le (by simp)).contDiffAt)
      (fun τ hτ z ↦ (((hasDerivAt_id' τ).const_mul (-B)).exp.mul
        (hw₀_dt τ hτ.1 z)).differentiableAt)
      (fun τ hτ z ↦ (hasDerivAt_periodicSchrodingerEvolution hV_smooth hV_per hg_cont hg_per
        hτ.1 z).differentiableAt)
      (fun τ hτ z ↦ ?_)
      (fun z ↦ ?_)
    · rintro _ ⟨⟨τ, z⟩, ⟨hτ, -⟩, rfl⟩
      simp only [Function.uncurry, Pi.sub_apply, w_lo]
      have hexp1 : Real.exp (-B * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hB_nn, hτ.1])
      have h1 : Real.exp (-B * τ) * w₀ τ z ≤ Mg :=
        (mul_le_mul hexp1 (le_abs_self (w₀ τ z) |>.trans (hw₀_bd τ z)) (hw₀_nn τ z)
          zero_le_one).trans_eq (one_mul _)
      have h2 : -Mu ≤ u τ z := (abs_le.mp (hMu τ hτ z)).1
      linarith
    · have hd_lo : HasDerivAt (fun s ↦ w_lo s z)
          (-B * Real.exp (-B * τ) * w₀ τ z +
            Real.exp (-B * τ) * deriv (deriv (w₀ τ)) z) τ := by
        have hexp : HasDerivAt (fun s ↦ Real.exp (-B * s)) (-B * Real.exp (-B * τ)) τ :=
          (((hasDerivAt_id' τ).const_mul (-B)).exp).congr_deriv (by ring)
        exact hexp.mul (hw₀_dt τ hτ.1 z)
      have hd_u := hasDerivAt_periodicSchrodingerEvolution hV_smooth hV_per hg_cont hg_per hτ.1 z
      have hdd_lo : deriv (deriv (w_lo τ)) z = Real.exp (-B * τ) * deriv (deriv (w₀ τ)) z := by
        change deriv (deriv (fun y ↦ Real.exp (-B * τ) * w₀ τ y)) z = _
        rw [show deriv (fun y ↦ Real.exp (-B * τ) * w₀ τ y) =
            fun y ↦ Real.exp (-B * τ) * deriv (w₀ τ) y from
            funext fun _ ↦ deriv_const_mul_field _,
          deriv_const_mul_field]
      rw [hd_lo.deriv, hd_u.deriv, hdd_lo]
      have hVB : V τ z ≤ B := (le_abs_self _).trans (hV_bd τ (Ioo_subset_Icc_self hτ) z)
      have hw_lo_nn : 0 ≤ w_lo τ z := mul_nonneg (Real.exp_pos _).le (hw₀_nn τ z)
      dsimp only [w_lo] at hw_lo_nn ⊢
      nlinarith
    · simp [w_lo, w₀, u,
        periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg_cont hg_per le_rfl z]
  have hhi_cmp : ∀ τ ∈ Icc (0 : ℝ) T, ∀ z : ℝ, u τ z ≤ w_hi τ z := by
    refine TauCeti.PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
      (a := fun _ _ ↦ 1) (b := fun _ _ ↦ 0) (c := fun τ z ↦ -V τ z)
      (Lam := 1) (β := 0) (γ := B) (u := u) (v := w_hi)
      (fun _ _ _ ↦ zero_le_one)
      (fun _ _ z ↦ by nlinarith [sq_nonneg z])
      (fun _ _ z ↦ by simp)
      (fun τ hτ z ↦ by linarith [(abs_le.mp (hV_bd τ (Ioo_subset_Icc_self hτ) z)).1])
      hu_cont.continuousOn hw_hi_cont.continuousOn
      ⟨Mu + Real.exp (B * T) * Mg, ?_⟩
      (fun τ hτ z ↦ ((hu_smooth τ hτ.1).of_le (by simp)).contDiffAt)
      (fun τ hτ z ↦ ((contDiff_const.mul (hw₀_cd τ hτ.1)).of_le (by simp)).contDiffAt)
      (fun τ hτ z ↦ (hasDerivAt_periodicSchrodingerEvolution hV_smooth hV_per hg_cont hg_per
        hτ.1 z).differentiableAt)
      (fun τ hτ z ↦ (((hasDerivAt_id' τ).const_mul B).exp.mul (hw₀_dt τ hτ.1 z)).differentiableAt)
      (fun τ hτ z ↦ ?_)
      (fun z ↦ ?_)
    · rintro _ ⟨⟨τ, z⟩, ⟨hτ, -⟩, rfl⟩
      simp only [Function.uncurry, Pi.sub_apply, w_hi]
      have h1 : u τ z ≤ Mu := (le_abs_self _).trans (hMu τ hτ z)
      have h2 : 0 ≤ Real.exp (B * τ) * w₀ τ z :=
        mul_nonneg (Real.exp_pos _).le (hw₀_nn τ z)
      have h3 : 0 ≤ Real.exp (B * T) * Mg := mul_nonneg (Real.exp_pos _).le hMg_nn
      linarith
    · have hd_hi : HasDerivAt (fun s ↦ w_hi s z)
          (B * Real.exp (B * τ) * w₀ τ z +
            Real.exp (B * τ) * deriv (deriv (w₀ τ)) z) τ := by
        have hexp : HasDerivAt (fun s ↦ Real.exp (B * s)) (B * Real.exp (B * τ)) τ :=
          (((hasDerivAt_id' τ).const_mul B).exp).congr_deriv (by ring)
        exact hexp.mul (hw₀_dt τ hτ.1 z)
      have hd_u := hasDerivAt_periodicSchrodingerEvolution hV_smooth hV_per hg_cont hg_per hτ.1 z
      have hdd_hi : deriv (deriv (w_hi τ)) z = Real.exp (B * τ) * deriv (deriv (w₀ τ)) z := by
        change deriv (deriv (fun y ↦ Real.exp (B * τ) * w₀ τ y)) z = _
        rw [show deriv (fun y ↦ Real.exp (B * τ) * w₀ τ y) =
            fun y ↦ Real.exp (B * τ) * deriv (w₀ τ) y from
            funext fun _ ↦ deriv_const_mul_field _,
          deriv_const_mul_field]
      rw [hd_hi.deriv, hd_u.deriv, hdd_hi]
      have hVB : -B ≤ V τ z := (abs_le.mp (hV_bd τ (Ioo_subset_Icc_self hτ) z)).1
      have hw_hi_nn : 0 ≤ w_hi τ z := mul_nonneg (Real.exp_pos _).le (hw₀_nn τ z)
      dsimp only [w_hi] at hw_hi_nn ⊢
      nlinarith
    · simp [w_hi, w₀, u,
        periodicSchrodingerEvolution_of_nonpos hV_cont hV_per hg_cont hg_per le_rfl z]
  intro y
  have hT_mem : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  obtain ⟨hcp_lo, hcp_hi⟩ := heatCauchyPotential_periodic_bounds hT hg_cont hg_per hg_nn y
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hcp_lo (Real.exp_pos (-B * T)).le
    have h2 := hlo_cmp T hT_mem y
    dsimp only [w_lo, w₀, u] at h2
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hcp_hi (Real.exp_pos (B * T)).le
    have h2 := hhi_cmp T hT_mem y
    dsimp only [w_hi, w₀, u] at h2
    linarith

end FeynmanKacBounds

end PDE
