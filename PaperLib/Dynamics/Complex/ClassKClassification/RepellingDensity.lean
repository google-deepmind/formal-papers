module

public import PaperLib.Dynamics.Complex.ClassKClassification.FiveValueZalcman
public import PaperLib.Dynamics.Complex.ClassKClassification.JuliaInfinite

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Density of Repelling Periodic Points and BDH Theorem A for Class $\mathbb{K}$

Proof that repelling periodic points are dense in the spherical Julia set $\mathcal{J}(E, f)$ of
every non-Möbius map $f \in \mathbb{K}$, completing the constructive proof of the
Baker–Domínguez–Herring Fatou–Julia Structure Theorem (Theorem A):

1. **Chart multipliers and Möbius transport**: affine-chart formula for `mfderiv` at finite-valued
   points and transport of repelling periodic points under `Homeomorph.smul m`.
2. **Planar normality bridge and six-ball setup**: sequential planar normality of `f^[n] ∘ (↑)`
   implies membership in `sphereFatouSet E f`, and six disjoint finite Julia discs exist.
3. **Rouché periodic-point engines**: Case I (Zalcman rescaling when all iterates are defined on
   $U_2$) and Case II (exponential rescaling near an isolated singularity conjugated to $\infty$
   via $\gamma_k'(u) = \rho_k (\gamma_k(u) - a_e)$ and local vanishing order $d \ge 1$).
4. **Main theorems**: `Dynamics.IsClassK.sphereJuliaSet_eq_closure_repellingPeriodicPts_core` and
   `Dynamics.bakerDominguezHerring_fatou_julia_core`.

## Main declarations

* `Dynamics.IsClassK.sphereJuliaSet_eq_closure_repellingPeriodicPts_core`
* `Dynamics.bakerDominguezHerring_fatou_julia_core`
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped ContDiff Manifold OnePoint

/-! ### Section 1: Repelling Set, Möbius Transport, and Affine-Chart Multipliers -/

section ChartMultipliersAndTransport

private abbrev repellingSet (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    Set (OnePoint ℂ) :=
  {z : OnePoint ℂ | ∃ p : ℕ, 0 < p ∧ z ∈ iterateDom E f p ∧
    IsPeriodicPt f p z ∧
    1 < @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[p]) z (1 : ℂ))}

private lemma mem_repellingSet_of_conj_smul {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (m : GL (Fin 2) ℂ) {y : OnePoint ℂ}
    (hy : y ∈ repellingSet (Homeomorph.smul m '' E)
      (Homeomorph.smul m ∘ f ∘ (Homeomorph.smul m).symm)) :
    (Homeomorph.smul m).symm y ∈ repellingSet E f := by
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  let f' : OnePoint ℂ → OnePoint ℂ := hm ∘ f ∘ hm.symm
  obtain ⟨p, hp, hy_dom, hy_per, hy_rep⟩ := hy
  let z : OnePoint ℂ := hm.symm y
  have hmz : hm z = y := hm.apply_symm_apply y
  have hz_dom : z ∈ iterateDom E f p := by
    rw [iterateDom_conj_smul E f m p] at hy_dom
    obtain ⟨x, hx, hxy⟩ := hy_dom
    exact hm.injective (hxy.trans hmz.symm) ▸ hx
  have hz_per : IsPeriodicPt f p z := by
    change f^[p] z = z
    have h1 : f'^[p] (hm z) = hm z := by simpa [hmz] using hy_per.eq
    have h2 : f'^[p] (hm z) = hm (f^[p] z) := by
      change (hm ∘ f ∘ hm.symm)^[p] (hm z) = hm (f^[p] z)
      rw [iterate_conj_smul f m p]
      simp [hm]
    exact hm.injective (h2.symm.trans h1)
  have hfp_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[p]) z :=
    (hf.mdifferentiableOn_iterate_iterateDom p z hz_dom).mdifferentiableAt
      ((hf.isOpen_iterateDom p).mem_nhds hz_dom)
  have hmul_eq : (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f'^[p]) y (1 : ℂ) : ℂ) =
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[p]) z (1 : ℂ) : ℂ) := by
    rw [← hmz]
    change (mfderiv 𝓘(ℂ) 𝓘(ℂ) ((hm ∘ f ∘ hm.symm)^[p]) (hm z) (1 : ℂ) : ℂ) = _
    rw [iterate_conj_smul f m p]
    exact mfderiv_conj_smul_of_fixedPt hfp_md hz_per.eq m
  exact ⟨p, hp, hz_dom, hz_per, hmul_eq ▸ hy_rep⟩

private lemma exists_gl_smul_eq_infty (c₀ : OnePoint ℂ) :
    ∃ m : GL (Fin 2) ℂ, Homeomorph.smul m c₀ = (∞ : OnePoint ℂ) := by
  induction c₀ using OnePoint.rec with
  | infty =>
    exact ⟨1, by simp⟩
  | coe c =>
    have h12 : ((c + 1 : ℂ) : OnePoint ℂ) ≠ ((c + 2 : ℂ) : OnePoint ℂ) :=
      OnePoint.coe_injective.ne fun h ↦ (by norm_num : (1 : ℂ) ≠ 2) (add_left_cancel h)
    have h1c : ((c + 1 : ℂ) : OnePoint ℂ) ≠ (c : OnePoint ℂ) :=
      OnePoint.coe_injective.ne fun h ↦ one_ne_zero (add_left_cancel (h.trans (add_zero c).symm))
    have h2c : ((c + 2 : ℂ) : OnePoint ℂ) ≠ (c : OnePoint ℂ) :=
      OnePoint.coe_injective.ne fun h ↦ two_ne_zero (add_left_cancel (h.trans (add_zero c).symm))
    obtain ⟨g₀, -, -, hginf⟩ := OnePoint.exists_smul_zero_one_infty_eq h12 h1c h2c
    refine ⟨g₀⁻¹, ?_⟩
    change g₀⁻¹ • (c : OnePoint ℂ) = (∞ : OnePoint ℂ)
    rw [← hginf, inv_smul_smul]

private lemma mfderiv_apply_coe_eq_deriv {g : OnePoint ℂ → OnePoint ℂ} {x y : ℂ}
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (x : OnePoint ℂ))
    (hxy : g (x : OnePoint ℂ) = (y : OnePoint ℂ)) :
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) g (x : OnePoint ℂ) (1 : ℂ) : ℂ) =
      deriv (fun z : ℂ ↦ OnePoint.affineChart (g (z : OnePoint ℂ))) x := by
  rw [hg.mfderiv, OnePoint.writtenInExtChartAt_coe_of_ne_infty (hxy ▸ OnePoint.coe_ne_infty y)]
  simp only [fderivWithin_univ, mfld_simps, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
  exact fderiv_apply_one_eq_deriv (𝕜 := ℂ) (F := ℂ)

end ChartMultipliersAndTransport

/-! ### Section 2: Planar Normality Bridge and Six-Ball Blowing-Up Setup -/

section PlanarNormalityAndSixBalls

private lemma mem_sphereFatouSet_of_isNormalMeromorphicSeqAt {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) {D_a : Set ℂ} {a₀ : ℂ}
    (hdom : ∀ n : ℕ, ∀ z ∈ D_a, (z : OnePoint ℂ) ∈ iterateDom E f n)
    (hnorm : Complex.IsNormalMeromorphicSeqAt
      (fun n (z : ℂ) ↦ f^[n] (z : OnePoint ℂ)) D_a a₀) :
    (a₀ : OnePoint ℂ) ∈ sphereFatouSet E f := by
  obtain ⟨r, hr, hball_D, hnorm_ball⟩ := Complex.isNormalMeromorphicSeqAt_iff.mp hnorm
  let D : Set ℂ := ball a₀ r
  let B : Set (OnePoint ℂ) := OnePoint.some '' D
  have hB_open : IsOpen B := OnePoint.isOpen_image_coe.mpr isOpen_ball
  have ha₀B : (a₀ : OnePoint ℂ) ∈ B := ⟨a₀, mem_ball_self hr, rfl⟩
  have hB_dom : ∀ n : ℕ, B ⊆ iterateDom E f n := by
    rintro n _ ⟨z, hzD, rfl⟩
    exact hdom n z (hball_D hzD)
  have hB_Ec : B ⊆ Eᶜ := fun x hx ↦ hB_dom 1 hx 0 zero_lt_one
  have hB_maps : ∀ n : ℕ, MapsTo (f^[n]) B Eᶜ :=
    fun n x hx ↦ hB_dom (n + 1) hx n (Nat.lt_succ_self n)
  have hB_cont : ∀ n : ℕ, ContinuousOn (f^[n]) B :=
    fun n ↦ (hf.mdifferentiableOn_iterate_iterateDom n).continuousOn.mono (hB_dom n)
  have hNB : IsNormalIterateOn E f B := by
    refine isNormalIterateOn_of_subseq_tendstoLocallyUniformlyOn hB_Ec hB_maps hB_cont fun ψ hψ ↦ ?_
    obtain ⟨φ, L, hφ, hL_md, hL_chord⟩ := Complex.isNormalMeromorphicSeqOn_iff.mp hnorm_ball ψ hψ
    let h_lim : OnePoint ℂ → OnePoint ℂ := fun x ↦ L (OnePoint.affineChart x)
    have hBe : ∀ x ∈ B, x ∈ OnePoint.affineChart.source ∧ OnePoint.affineChart x ∈ D ∧
        ((OnePoint.affineChart x : ℂ) : OnePoint ℂ) = x := by
      rintro _ ⟨z, hzD, rfl⟩
      exact ⟨by simp, by simpa using hzD, by simp⟩
    have hh_cont : ContinuousOn h_lim B :=
      hL_md.continuousOn.comp
        (OnePoint.affineChart.continuousOn.mono fun x hx ↦ (hBe x hx).1)
        fun x hx ↦ (hBe x hx).2.1
    refine ⟨φ, h_lim, hφ, hh_cont, ?_⟩
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hB_open]
    intro K hKB hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let M_sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    have : CompactSpace M_sph := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let Ξ : M_sph → M_sph := riemannSphereEquiv ∘ OnePoint.homeomorphSphere.symm
    have hΞ_cont : Continuous Ξ :=
      riemannSphereEquiv.continuous.comp OnePoint.homeomorphSphere.symm.continuous
    obtain ⟨δ, hδ, hΞ_uc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hΞ_cont) ε hε
    have heK_cpt : IsCompact (OnePoint.affineChart '' K) :=
      hK.image_of_continuousOn
        (OnePoint.affineChart.continuousOn.mono fun x hx ↦ (hBe x (hKB hx)).1)
    have heK_D : OnePoint.affineChart '' K ⊆ D := by
      rintro _ ⟨x, hxK, rfl⟩
      exact (hBe x (hKB hxK)).2.1
    filter_upwards
      [hL_chord.eventually_sphericalChordalDist_lt_of_isCompact heK_D heK_cpt hδ] with i hi x hxK
    have hdist_sph :
        dist (OnePoint.homeomorphSphere (L (OnePoint.affineChart x)))
          (OnePoint.homeomorphSphere (f^[ψ (φ i)] ((OnePoint.affineChart x : ℂ) : OnePoint ℂ))) <
            δ := by
      rw [dist_comm, ← Complex.sphericalChordalDist_apply]
      exact hi (OnePoint.affineChart x) ⟨x, hxK, rfl⟩
    rw [(hBe x (hKB hxK)).2.2] at hdist_sph
    have hΞ_lt := hΞ_uc hdist_sph
    simpa [Ξ, h_lim] using hΞ_lt
  exact subset_sphereFatouSet_of_isNormalIterateOn hB_open hNB ha₀B

private lemma exists_six_disjoint_julia_balls {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) :
    ∃ (q : Fin 6 → ℂ) (r_q : ℝ), 0 < r_q ∧
      Pairwise (fun i j ↦ Disjoint (ball (q i) r_q) (ball (q j) r_q)) ∧
      ∀ i : Fin 6, (q i : OnePoint ℂ) ∈ sphereJuliaSet E f := by
  let J_fin : Set ℂ := {z : ℂ | (z : OnePoint ℂ) ∈ sphereJuliaSet E f}
  have hJ_fin_inf : J_fin.Infinite := by
    have hdiff_inf : (sphereJuliaSet E f \ {(∞ : OnePoint ℂ)}).Infinite :=
      (hf.infinite_sphereJuliaSet hnm).sdiff (finite_singleton _)
    intro hfin
    refine hdiff_inf ((hfin.image OnePoint.some).subset ?_)
    rintro x ⟨hxJ, hx_ne⟩
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx_ne
    | coe z => exact ⟨z, hxJ, rfl⟩
  let emb := hJ_fin_inf.natEmbedding J_fin
  let q : Fin 6 → ℂ := fun i ↦ (emb i.val).val
  have hq_mem : ∀ i : Fin 6, (q i : OnePoint ℂ) ∈ sphereJuliaSet E f := fun i ↦ (emb i.val).property
  have hq_inj : Injective q := fun i j hij ↦ Fin.ext (emb.injective (Subtype.ext hij))
  let pairs : Finset (Fin 6 × Fin 6) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := ⟨(0, 1), by decide⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    Finset.exists_min_image pairs (fun p ↦ dist (q p.1) (q p.2)) hpairs_ne
  have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀_mem).2
  let r_q : ℝ := dist (q p₀.1) (q p₀.2) / 2
  have hr_q : 0 < r_q := half_pos (dist_pos.mpr (hq_inj.ne hp₀_ne))
  refine ⟨q, r_q, hr_q, fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_, hq_mem⟩
  rw [mem_ball] at hzi hzj
  have hmem_ij : (i, j) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
  have hge : 2 * r_q ≤ dist (q i) (q j) := by
    have hle := hp₀_min (i, j) hmem_ij
    dsimp only [r_q]
    linarith
  have htri : dist (q i) (q j) ≤ dist z (q i) + dist z (q j) := by
    rw [dist_comm z (q i)]
    exact dist_triangle (q i) z (q j)
  linarith

end PlanarNormalityAndSixBalls

/-! ### Section 3: Rouché Periodic-Point Engines -/

section RoucheEngines

private lemma iterateDom_add_of_mem {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {x : OnePoint ℂ} {k m : ℕ} (hx : x ∈ iterateDom E f k)
    (hfk : f^[k] x ∈ iterateDom E f m) :
    x ∈ iterateDom E f (m + k) := by
  intro j hj
  by_cases hjk : j < k
  · exact hx j hjk
  · have hjm : j - k < m := by omega
    have hj_eq : j - k + k = j := by omega
    have hstep := hfk (j - k) hjm
    rwa [← Function.iterate_add_apply, hj_eq] at hstep

/-- **Case I Rouché Periodic-Point Engine (Regular Zalcman Rescaling)**: when all iterates of $f$
are defined on $U_2$, Zalcman rescaling near $a_0 \in U_2$ around an unramified root $u_0$ of
$g(u) = w_0$ ($f^{[m]}(w_0) = a_0$, $Df^{[m]}(w_0) \ne 0$) yields a repelling periodic point in
$U_2$. -/
private lemma exists_repelling_of_zalcman_rescaling {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) {U₂ : Set (OnePoint ℂ)}
    {a₀ : ℂ} {r_D : ℝ} (hr_D : 0 < r_D) (hD_U₂ : ∀ z ∈ ball a₀ r_D, (z : OnePoint ℂ) ∈ U₂)
    (hU₂_dom : ∀ n : ℕ, U₂ ⊆ iterateDom E f n)
    {φ : ℕ → ℕ} {z_seq : ℕ → ℂ} {ρ_seq : ℕ → ℝ}
    (hz_lim : Tendsto z_seq atTop (𝓝 a₀)) (hρ_pos : ∀ k, 0 < ρ_seq k)
    (hρ_lim : Tendsto ρ_seq atTop (𝓝 0))
    {g : ℂ → OnePoint ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    {u₀ w₀ : ℂ} (hgu₀ : g u₀ = (w₀ : OnePoint ℂ))
    (hgu₀_unram : deriv (fun u ↦ OnePoint.affineChart (g u)) u₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hw₀_dom : (w₀ : OnePoint ℂ) ∈ iterateDom E f m)
    (hw₀_eq : f^[m] (w₀ : OnePoint ℂ) = (a₀ : OnePoint ℂ))
    (hw₀_ncrit : (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[m]) (w₀ : OnePoint ℂ) (1 : ℂ) : ℂ) ≠ 0)
    (hconv : Complex.TendstoChordallyOn
      (fun k u ↦ f^[φ k] ((z_seq k + (ρ_seq k : ℂ) * u : ℂ) : OnePoint ℂ)) g atTop univ) :
    (U₂ ∩ repellingSet E f).Nonempty := by
  let H_m : ℂ → ℂ := fun y ↦ OnePoint.affineChart (f^[m] (y : OnePoint ℂ))
  let g_aff : ℂ → ℂ := fun u ↦ OnePoint.affineChart (g u)
  -- Local neighborhood `ball w₀ δ_w` where `f^[m] ↑y` is defined, finite, and `H_m` has bounded
  -- derivative and derivative norm bounded below away from zero.
  have hfm_w₀_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[m]) (w₀ : OnePoint ℂ) :=
    (hf.mdifferentiableOn_iterate_iterateDom m _ hw₀_dom).mdifferentiableAt
      ((hf.isOpen_iterateDom m).mem_nhds hw₀_dom)
  have hdHm_w₀ : deriv H_m w₀ ≠ 0 := by
    have heq := mfderiv_apply_coe_eq_deriv hfm_w₀_md hw₀_eq
    exact heq ▸ hw₀_ncrit
  have hcomp_fm_md : ∀ᶠ (y : ℂ) in 𝓝 w₀, (y : OnePoint ℂ) ∈ iterateDom E f m ∧
      f^[m] (y : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := by
    have hdom_ev : ∀ᶠ (y : ℂ) in 𝓝 w₀, (y : OnePoint ℂ) ∈ iterateDom E f m :=
      OnePoint.continuous_coe.continuousAt.tendsto.eventually
        ((hf.isOpen_iterateDom m).mem_nhds hw₀_dom)
    have hfin_w₀ : (f^[m] ∘ OnePoint.some) w₀ ≠ (∞ : OnePoint ℂ) := by
      dsimp only [Function.comp_apply]
      rw [hw₀_eq]
      exact OnePoint.coe_ne_infty a₀
    have hfin_ev : ∀ᶠ (y : ℂ) in 𝓝 w₀, f^[m] (y : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) :=
      (hfm_w₀_md.continuousAt.comp OnePoint.continuous_coe.continuousAt).tendsto.eventually
        (isOpen_ne.mem_nhds hfin_w₀)
    exact hdom_ev.and hfin_ev
  obtain ⟨δ_w₀, hδ_w₀, hball_w₀⟩ := Metric.nhds_basis_ball.mem_iff.mp hcomp_fm_md
  have hHm_diff₀ : DifferentiableOn ℂ H_m (ball w₀ δ_w₀) :=
    Complex.differentiableOn_affineChart_comp isOpen_ball
      (fun y hy ↦ (((hf.mdifferentiableOn_iterate_iterateDom m _ (hball_w₀ hy).1).mdifferentiableAt
        ((hf.isOpen_iterateDom m).mem_nhds (hball_w₀ hy).1)).comp y
          (OnePoint.contMDiff_coe.mdifferentiableAt (by simp))).mdifferentiableWithinAt)
      fun y hy ↦ (hball_w₀ hy).2
  have hHm_an₀ : AnalyticOnNhd ℂ H_m (ball w₀ δ_w₀) := hHm_diff₀.analyticOnNhd isOpen_ball
  have hdHm_pos : 0 < ‖deriv H_m w₀‖ := norm_pos_iff.mpr hdHm_w₀
  have hdHm_cont : ContinuousAt (fun y ↦ ‖deriv H_m y‖) w₀ :=
    (hHm_an₀ w₀ (mem_ball_self hδ_w₀)).deriv.continuousAt.norm
  obtain ⟨δ_w₁, hδ_w₁, hball_dHm⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hdHm_cont.eventually (lt_mem_nhds (half_lt_self hdHm_pos)))
  let δ_w : ℝ := min (δ_w₀ / 2) δ_w₁
  have hδ_w : 0 < δ_w := lt_min (half_pos hδ_w₀) hδ_w₁
  have hcb_w_sub : closedBall w₀ δ_w ⊆ ball w₀ δ_w₀ :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans
      (closedBall_subset_ball (half_lt_self hδ_w₀))
  obtain ⟨M_H, hM_H⟩ := (isCompact_closedBall w₀ δ_w).exists_bound_of_continuousOn
    ((hHm_an₀.deriv).continuousOn.mono hcb_w_sub)
  let L_H : ℝ := max M_H 0
  have hHm_lip : ∀ y₁ ∈ ball w₀ δ_w, ∀ y₂ ∈ ball w₀ δ_w,
      ‖H_m y₁ - H_m y₂‖ ≤ L_H * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦
    (convex_ball w₀ δ_w).norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ (hHm_an₀ y (hcb_w_sub (ball_subset_closedBall hy))).differentiableAt)
      (fun y hy ↦ (hM_H y (ball_subset_closedBall hy)).trans (le_max_left M_H 0)) hy₂ hy₁
  -- Local neighborhood `ball u₀ δ_u` where `g u ≠ ∞`, `g_aff u ∈ ball w₀ (δ_w / 2)`, and
  -- `‖deriv g_aff u‖ ≥ ‖deriv g_aff u₀‖ / 2`.
  have hgu₀_fin : g u₀ ≠ (∞ : OnePoint ℂ) := hgu₀ ▸ OnePoint.coe_ne_infty w₀
  have hg_aff_u₀ : g_aff u₀ = w₀ := by simp [g_aff, hgu₀]
  have hdga_pos : 0 < ‖deriv g_aff u₀‖ := norm_pos_iff.mpr hgu₀_unram
  obtain ⟨δ_g₀, hδ_g₀, hcb_g₀⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hg u₀).continuousAt.eventually (isOpen_ne.mem_nhds hgu₀_fin))
  have hg_aff_diff₀ : DifferentiableOn ℂ g_aff (ball u₀ δ_g₀) :=
    Complex.differentiableOn_affineChart_comp isOpen_ball
      (fun u _ ↦ (hg u).mdifferentiableWithinAt)
      fun u hu ↦ hcb_g₀ (ball_subset_closedBall hu)
  have hg_aff_an₀ : AnalyticOnNhd ℂ g_aff (ball u₀ δ_g₀) :=
    hg_aff_diff₀.analyticOnNhd isOpen_ball
  have hg_aff_at : ContinuousAt g_aff u₀ :=
    (hg_aff_an₀ u₀ (mem_ball_self hδ_g₀)).continuousAt
  have hdga_at : ContinuousAt (fun u ↦ ‖deriv g_aff u‖) u₀ :=
    (hg_aff_an₀ u₀ (mem_ball_self hδ_g₀)).deriv.continuousAt.norm
  have hga_an_u₀ : AnalyticAt ℂ (fun u ↦ g_aff u - w₀) u₀ :=
    (hg_aff_an₀ u₀ (mem_ball_self hδ_g₀)).sub analyticAt_const
  have hga_not_zero : ¬ (fun u ↦ g_aff u - w₀) =ᶠ[𝓝 u₀] 0 := fun hz ↦ by
    have hd0 : deriv (fun u ↦ g_aff u - w₀) u₀ = 0 :=
      hz.deriv_eq.trans (deriv_const u₀ (0 : ℂ))
    rw [deriv_sub_const] at hd0
    exact hgu₀_unram hd0
  have hga_punct : ∀ᶠ u in 𝓝[≠] u₀, g_aff u - w₀ ≠ 0 :=
    (hga_an_u₀.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hga_not_zero
  have hHm_ga : AnalyticAt ℂ H_m (g_aff u₀) := by
    rw [hg_aff_u₀]
    exact hHm_an₀ w₀ (mem_ball_self hδ_w₀)
  have hΨ₀_an_u₀ : AnalyticAt ℂ (fun u ↦ H_m (g_aff u) - a₀) u₀ :=
    (hHm_ga.comp (hg_aff_an₀ u₀ (mem_ball_self hδ_g₀))).sub analyticAt_const
  have hΨ₀_not_zero : ¬ (fun u ↦ H_m (g_aff u) - a₀) =ᶠ[𝓝 u₀] 0 := fun hz ↦ by
    have hd0 : deriv (fun u ↦ H_m (g_aff u) - a₀) u₀ = 0 :=
      hz.deriv_eq.trans (deriv_const u₀ (0 : ℂ))
    rw [deriv_sub_const] at hd0
    have hcomp_d : deriv (H_m ∘ g_aff) u₀ = deriv H_m (g_aff u₀) * deriv g_aff u₀ :=
      deriv_comp u₀ hHm_ga.differentiableAt
        (hg_aff_an₀ u₀ (mem_ball_self hδ_g₀)).differentiableAt
    rw [Function.comp_def, hg_aff_u₀] at hcomp_d
    exact mul_ne_zero hdHm_w₀ hgu₀_unram (hcomp_d.symm.trans hd0)
  have hΨ₀_punct : ∀ᶠ u in 𝓝[≠] u₀, H_m (g_aff u) - a₀ ≠ 0 :=
    (hΨ₀_an_u₀.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hΨ₀_not_zero
  have hnhds_w : ball w₀ (δ_w / 2) ∈ 𝓝 (g_aff u₀) := by
    rw [hg_aff_u₀]
    exact ball_mem_nhds w₀ (half_pos hδ_w)
  obtain ⟨δ_u, hδ_u, hball_u⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (ball_mem_nhds u₀ hδ_g₀)
      (inter_mem (hg_aff_at.eventually hnhds_w)
        (inter_mem (hdga_at.eventually (lt_mem_nhds (half_lt_self hdga_pos)))
          (inter_mem (eventually_nhdsWithin_iff.mp hga_punct)
            (eventually_nhdsWithin_iff.mp hΨ₀_punct)))))
  let r_u : ℝ := δ_u / 2
  have hr_u : 0 < r_u := half_pos hδ_u
  have hcb_u_sub : closedBall u₀ r_u ⊆ ball u₀ δ_u := closedBall_subset_ball (half_lt_self hδ_u)
  let Φ_lim : ℂ → ℂ := fun u ↦ H_m (g_aff u) - a₀
  have hΦ_lim_an : AnalyticOnNhd ℂ Φ_lim (ball u₀ δ_u) := fun u hu ↦ by
    have hgu_w : g_aff u ∈ ball w₀ δ_w₀ :=
      hcb_w_sub (ball_subset_closedBall (ball_subset_ball (half_lt_self hδ_w).le (hball_u hu).2.1))
    exact ((hHm_an₀ (g_aff u) hgu_w).comp (hg_aff_an₀ u (hball_u hu).1)).sub analyticAt_const
  have hΦ_lim_u₀ : Φ_lim u₀ = 0 := by
    dsimp only [Φ_lim]
    rw [hg_aff_u₀]
    dsimp only [H_m]
    rw [hw₀_eq, OnePoint.affineChart_coe, sub_self]
  -- Positive lower bound `m_sph > 0` for `‖Φ_lim‖` on `sphere u₀ r_u`.
  have hsph_pt : u₀ + (r_u : ℂ) ∈ sphere u₀ r_u := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr_u.le]
  obtain ⟨u_min, hu_min_sph, hu_min⟩ := (isCompact_sphere u₀ r_u).exists_isMinOn
    ⟨u₀ + (r_u : ℂ), hsph_pt⟩ ((hΦ_lim_an.continuousOn.mono
      (sphere_subset_closedBall.trans hcb_u_sub)).norm)
  let m_sph : ℝ := ‖Φ_lim u_min‖
  have hm_sph_pos : 0 < m_sph := by
    refine norm_pos_iff.mpr ((hball_u (hcb_u_sub (sphere_subset_closedBall hu_min_sph))).2.2.2.2 ?_)
    intro heq
    have hd0 := mem_sphere.mp hu_min_sph
    rw [heq, dist_self] at hd0
    linarith
  -- Uniform convergence of `G_aff k` and `deriv (G_aff k)` on `closedBall u₀ r_u`.
  let G_k : ℕ → ℂ → OnePoint ℂ :=
    fun k u ↦ f^[φ k] ((z_seq k + (ρ_seq k : ℂ) * u : ℂ) : OnePoint ℂ)
  let G_aff : ℕ → ℂ → ℂ := fun k u ↦ OnePoint.affineChart (G_k k u)
  let r_mid : ℝ := 3 * δ_u / 4
  have hr_mid_gt : r_u < r_mid := by
    dsimp only [r_u, r_mid]
    linarith
  have hr_mid_lt : r_mid < δ_u := by
    dsimp only [r_mid]
    linarith
  have hcb_mid_g : ∀ u ∈ closedBall u₀ r_mid, g u ≠ (∞ : OnePoint ℂ) := fun u hu ↦
    hcb_g₀ (ball_subset_closedBall ((hball_u (closedBall_subset_ball hr_mid_lt hu)).1))
  have hev_in_Da : ∀ᶠ k in atTop, ∀ u ∈ ball u₀ δ_u, z_seq k + (ρ_seq k : ℂ) * u ∈ ball a₀ r_D := by
    have hrad : Tendsto (fun k ↦ dist (z_seq k) a₀ + ρ_seq k * (‖u₀‖ + δ_u)) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hz_lim).add (hρ_lim.mul_const (‖u₀‖ + δ_u))
    filter_upwards [hrad.eventually (gt_mem_nhds hr_D)] with k hk u hu
    have hu_norm : ‖u‖ ≤ ‖u₀‖ + δ_u := by
      have hd : ‖u - u₀‖ < δ_u := by simpa [dist_eq_norm] using mem_ball.mp hu
      linarith [norm_le_norm_sub_add u u₀]
    have hd_aff : dist (z_seq k + (ρ_seq k : ℂ) * u) (z_seq k) = ρ_seq k * ‖u‖ := by
      simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg (hρ_pos k).le]
    refine mem_ball.mpr ((dist_triangle _ (z_seq k) a₀).trans_lt ?_)
    rw [hd_aff]
    linarith [mul_le_mul_of_nonneg_left hu_norm (hρ_pos k).le]
  have hev_Gk_fin : ∀ᶠ k in atTop, ∀ u ∈ closedBall u₀ r_mid, G_k k u ≠ (∞ : OnePoint ℂ) :=
    (hconv.mono (subset_univ (closedBall u₀ r_mid))).eventually_ne_infty_of_isCompact
      (hg.continuous.continuousOn.mono (subset_univ _)) hcb_mid_g Subset.rfl
      (isCompact_closedBall u₀ r_mid)
  have hev_Gaff_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (G_aff k) (ball u₀ r_mid) := by
    filter_upwards [hev_in_Da, hev_Gk_fin] with k hk_Da hk_fin
    refine Complex.differentiableOn_affineChart_comp isOpen_ball (fun u hu ↦ ?_)
      (fun u hu ↦ hk_fin u (ball_subset_closedBall hu))
    have hy_dom : ((z_seq k + (ρ_seq k : ℂ) * u : ℂ) : OnePoint ℂ) ∈ iterateDom E f (φ k) :=
      hU₂_dom (φ k) (hD_U₂ _ (hk_Da u (ball_subset_ball hr_mid_lt.le hu)))
    have hfk_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[φ k])
        ((z_seq k + (ρ_seq k : ℂ) * u : ℂ) : OnePoint ℂ) :=
      (hf.mdifferentiableOn_iterate_iterateDom (φ k) _ hy_dom).mdifferentiableAt
        ((hf.isOpen_iterateDom (φ k)).mem_nhds hy_dom)
    have hy_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun ζ : ℂ ↦ z_seq k + (ρ_seq k : ℂ) * ζ) u :=
      mdifferentiableAt_iff_differentiableAt.mpr
        ((differentiableAt_id.const_mul _).const_add _)
    exact (MDifferentiableAt.comp (I' := 𝓘(ℂ)) u hfk_at
      (OnePoint.mdifferentiableAt_coe_comp_iff.mpr hy_at)).mdifferentiableWithinAt
  have hconv_aff : TendstoLocallyUniformlyOn G_aff g_aff atTop (ball u₀ r_mid) :=
    (hconv.mono (subset_univ (ball u₀ r_mid))).tendstoLocallyUniformlyOn_affineChart
      (hg.continuous.continuousOn.mono (subset_univ _))
      fun u hu ↦ hcb_mid_g u (ball_subset_closedBall hu)
  have hconv_der : TendstoLocallyUniformlyOn (deriv ∘ G_aff) (deriv g_aff) atTop (ball u₀ r_mid) :=
    hconv_aff.deriv hev_Gaff_diff isOpen_ball
  have hunif_aff : TendstoUniformlyOn G_aff g_aff atTop (closedBall u₀ r_u) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall u₀ r_u)).mp (hconv_aff.mono (closedBall_subset_ball hr_mid_gt))
  have hunif_der : TendstoUniformlyOn (deriv ∘ G_aff) (deriv g_aff) atTop (closedBall u₀ r_u) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall u₀ r_u)).mp (hconv_der.mono (closedBall_subset_ball hr_mid_gt))
  -- Choose a large index `k` where Rouché's hypothesis and the multiplier bound both hold.
  let c_mult : ℝ := (‖deriv H_m w₀‖ / 2) * (‖deriv g_aff u₀‖ / 4)
  have hc_mult_pos : 0 < c_mult := by positivity
  let ε_aff : ℝ := min (δ_w / 2) ((m_sph / 2) / (L_H + 1))
  have hε_aff_pos : 0 < ε_aff := lt_min (half_pos hδ_w) (by positivity)
  have hshift_small : ∀ᶠ k in atTop,
      dist (z_seq k) a₀ + ρ_seq k * (‖u₀‖ + r_u) < m_sph / 2 := by
    have hlim0 : Tendsto (fun k ↦ dist (z_seq k) a₀ + ρ_seq k * (‖u₀‖ + r_u)) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hz_lim).add (hρ_lim.mul_const (‖u₀‖ + r_u))
    exact hlim0.eventually (gt_mem_nhds (half_pos hm_sph_pos))
  obtain ⟨k, hk_Da, hk_fin, hk_diff, hk_aff, hk_der, hk_shift, hk_ρ⟩ :=
    (hev_in_Da.and (hev_Gk_fin.and (hev_Gaff_diff.and
      ((Metric.tendstoUniformlyOn_iff.mp hunif_aff ε_aff hε_aff_pos).and
        ((Metric.tendstoUniformlyOn_iff.mp hunif_der (‖deriv g_aff u₀‖ / 4) (by positivity)).and
          (hshift_small.and (hρ_lim.eventually (gt_mem_nhds hc_mult_pos)))))))).exists
  -- Check that `G_aff k` maps `ball u₀ r_mid` near `closedBall u₀ r_u` into `ball w₀ δ_w`.
  have hGaff_in_w : ∀ u ∈ closedBall u₀ r_u, G_aff k u ∈ ball w₀ δ_w := fun u hu ↦ by
    have hd1 : dist (g_aff u) (G_aff k u) < δ_w / 2 :=
      (hk_aff u hu).trans_le (min_le_left _ _)
    have hd2 : dist (g_aff u) w₀ < δ_w / 2 := (hball_u (hcb_u_sub hu)).2.1
    rw [mem_ball]
    calc
      dist (G_aff k u) w₀ ≤ dist (G_aff k u) (g_aff u) + dist (g_aff u) w₀ :=
        dist_triangle _ _ _
      _ < δ_w / 2 + δ_w / 2 := by
        rw [dist_comm (G_aff k u)]
        exact add_lt_add hd1 hd2
      _ = δ_w := add_halves δ_w
  -- Analyticity of `Φ_k u := H_m (G_aff k u) - (z_seq k + ρ_seq k * u)` on `closedBall u₀ r_u`.
  let Ψ_k : ℂ → ℂ := fun u ↦ H_m (G_aff k u)
  let Φ_k : ℂ → ℂ := fun u ↦ Ψ_k u - (z_seq k + (ρ_seq k : ℂ) * u)
  have hGaff_an : AnalyticOnNhd ℂ (G_aff k) (ball u₀ r_mid) :=
    hk_diff.analyticOnNhd isOpen_ball
  have hΦ_k_an : AnalyticOnNhd ℂ Φ_k (closedBall u₀ r_u) := fun u hu ↦ by
    have hu_mid : u ∈ ball u₀ r_mid := closedBall_subset_ball hr_mid_gt hu
    have hGu_w : G_aff k u ∈ ball w₀ δ_w₀ := hcb_w_sub (ball_subset_closedBall (hGaff_in_w u hu))
    exact ((hHm_an₀ (G_aff k u) hGu_w).comp (hGaff_an u hu_mid)).sub
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have hrouche_sph : ∀ u ∈ sphere u₀ r_u, ‖Φ_lim u - Φ_k u‖ < ‖Φ_lim u‖ := fun u hu ↦ by
    have hu_cb : u ∈ closedBall u₀ r_u := sphere_subset_closedBall hu
    have hgu_w : g_aff u ∈ ball w₀ δ_w :=
      ball_subset_ball (half_lt_self hδ_w).le (hball_u (hcb_u_sub hu_cb)).2.1
    have hGu_w : G_aff k u ∈ ball w₀ δ_w := hGaff_in_w u hu_cb
    have hlip := hHm_lip (g_aff u) hgu_w (G_aff k u) hGu_w
    have hd_aff : ‖g_aff u - G_aff k u‖ < (m_sph / 2) / (L_H + 1) := by
      rw [← dist_eq_norm]
      exact (hk_aff u hu_cb).trans_le (min_le_right _ _)
    have hLH_nn : 0 ≤ L_H := le_max_right M_H 0
    have hΨ_diff : ‖H_m (g_aff u) - Ψ_k u‖ < m_sph / 2 := by
      calc
        ‖H_m (g_aff u) - Ψ_k u‖ ≤ L_H * ‖g_aff u - G_aff k u‖ := hlip
        _ ≤ L_H * ((m_sph / 2) / (L_H + 1)) := mul_le_mul_of_nonneg_left hd_aff.le hLH_nn
        _ < (L_H + 1) * ((m_sph / 2) / (L_H + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L_H) (by positivity)
        _ = m_sph / 2 := mul_div_cancel₀ _ (by positivity)
    have hu_norm : ‖u‖ ≤ ‖u₀‖ + r_u := by
      have hd : ‖u - u₀‖ = r_u := by simpa [dist_eq_norm] using mem_sphere.mp hu
      linarith [norm_le_norm_sub_add u u₀]
    have haff_shift : ‖(z_seq k + (ρ_seq k : ℂ) * u) - a₀‖ < m_sph / 2 := by
      have heq_s : (z_seq k + (ρ_seq k : ℂ) * u) - a₀ = (z_seq k - a₀) + (ρ_seq k : ℂ) * u := by
        ring
      rw [heq_s]
      have htri := norm_add_le (z_seq k - a₀) ((ρ_seq k : ℂ) * u)
      rw [← dist_eq_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos k).le] at htri
      linarith [mul_le_mul_of_nonneg_left hu_norm (hρ_pos k).le]
    have hsplit : Φ_lim u - Φ_k u =
        (H_m (g_aff u) - Ψ_k u) + ((z_seq k + (ρ_seq k : ℂ) * u) - a₀) := by
      dsimp only [Φ_lim, Φ_k]
      ring
    have hmin_le : m_sph ≤ ‖Φ_lim u‖ := isMinOn_iff.mp hu_min u hu
    rw [hsplit]
    linarith [norm_add_le (H_m (g_aff u) - Ψ_k u) ((z_seq k + (ρ_seq k : ℂ) * u) - a₀)]
  obtain ⟨u_k, hu_k_ball, hΦ_uk⟩ := (TauCeti.rouche_exists_eq_zero_iff
    (fun u hu ↦ hΦ_lim_an u (hcb_u_sub hu)) hΦ_k_an hrouche_sph).mp
      ⟨u₀, mem_ball_self hr_u, hΦ_lim_u₀⟩
  have hu_k_cb : u_k ∈ closedBall u₀ r_u := ball_subset_closedBall hu_k_ball
  let γ_k : ℂ → ℂ := fun u ↦ z_seq k + (ρ_seq k : ℂ) * u
  let z_star : ℂ := γ_k u_k
  let P : ℕ := m + φ k
  have hP_pos : 0 < P := by omega
  have hz_star_U₂ : (z_star : OnePoint ℂ) ∈ U₂ :=
    hD_U₂ z_star (hk_Da u_k (hcb_u_sub hu_k_cb))
  -- Identify `f^[P] (γ_k u : OnePoint ℂ) = (Ψ_k u : OnePoint ℂ)` for all `u ∈ ball u₀ r_u`.
  have hiter_eq : ∀ u ∈ ball u₀ r_u,
      f^[P] ((γ_k u : ℂ) : OnePoint ℂ) = (Ψ_k u : OnePoint ℂ) := fun u hu ↦ by
    have hu_cb : u ∈ closedBall u₀ r_u := ball_subset_closedBall hu
    have hGu_fin : G_k k u ≠ (∞ : OnePoint ℂ) :=
      hk_fin u (closedBall_subset_closedBall hr_mid_gt.le hu_cb)
    have hGu_coe : (G_aff k u : OnePoint ℂ) = G_k k u :=
      OnePoint.coe_affineChart_of_ne_infty hGu_fin
    have hGu_w₀ : G_aff k u ∈ ball w₀ δ_w₀ :=
      hcb_w_sub (ball_subset_closedBall (hGaff_in_w u hu_cb))
    have hfm_fin : f^[m] ((G_aff k u : ℂ) : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) :=
      (hball_w₀ hGu_w₀).2
    dsimp only [P, Ψ_k, H_m]
    rw [Function.iterate_add_apply]
    change f^[m] (G_k k u) = _
    rw [← hGu_coe]
    exact (OnePoint.coe_affineChart_of_ne_infty hfm_fin).symm
  have hz_star_fix : f^[P] (z_star : OnePoint ℂ) = (z_star : OnePoint ℂ) := by
    have hΨ_eq : Ψ_k u_k = z_star := sub_eq_zero.mp hΦ_uk
    rw [hiter_eq u_k hu_k_ball, hΨ_eq]
  have hz_star_dom : (z_star : OnePoint ℂ) ∈ iterateDom E f P := hU₂_dom P hz_star_U₂
  -- Compute multiplier via chain rule: `deriv Ψ_k u_k = μ * ρ_seq k`.
  let μ : ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[P]) (z_star : OnePoint ℂ) (1 : ℂ)
  have hfP_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[P]) (z_star : OnePoint ℂ) :=
    (hf.mdifferentiableOn_iterate_iterateDom P _ hz_star_dom).mdifferentiableAt
      ((hf.isOpen_iterateDom P).mem_nhds hz_star_dom)
  have hμ_deriv : μ = deriv (fun z : ℂ ↦ OnePoint.affineChart (f^[P] (z : OnePoint ℂ))) z_star :=
    mfderiv_apply_coe_eq_deriv hfP_md hz_star_fix
  have hΨ_ev : Ψ_k =ᶠ[𝓝 u_k]
      ((fun z : ℂ ↦ OnePoint.affineChart (f^[P] (z : OnePoint ℂ))) ∘ γ_k) := by
    filter_upwards [isOpen_ball.mem_nhds hu_k_ball] with u hu
    dsimp only [Function.comp_apply]
    rw [hiter_eq u hu, OnePoint.affineChart_coe]
  have hfP_chart_diff : DifferentiableAt ℂ
      (fun z : ℂ ↦ OnePoint.affineChart (f^[P] (z : OnePoint ℂ))) z_star := by
    have hfin : f^[P] (z_star : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := by
      rw [hz_star_fix]
      exact OnePoint.coe_ne_infty z_star
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((OnePoint.mdifferentiableAt_iff_of_ne_infty hfin).mp hfP_md).2.comp z_star
        (OnePoint.contMDiff_coe.mdifferentiableAt (by simp)))
  have hγ_deriv : HasDerivAt γ_k (ρ_seq k : ℂ) u_k := by
    simpa [γ_k] using ((hasDerivAt_id u_k).const_mul (ρ_seq k : ℂ)).const_add (z_seq k)
  have hΨ_chain1 : deriv Ψ_k u_k = μ * (ρ_seq k : ℂ) := by
    rw [hΨ_ev.deriv_eq, (hfP_chart_diff.hasDerivAt.comp u_k hγ_deriv).deriv, ← hμ_deriv]
  have hΨ_chain2 : deriv Ψ_k u_k = deriv H_m (G_aff k u_k) * deriv (G_aff k) u_k := by
    have hGu_w₀ : G_aff k u_k ∈ ball w₀ δ_w₀ :=
      hcb_w_sub (ball_subset_closedBall (hGaff_in_w u_k hu_k_cb))
    exact deriv_comp u_k (hHm_an₀ (G_aff k u_k) hGu_w₀).differentiableAt
      (hGaff_an u_k (closedBall_subset_ball hr_mid_gt hu_k_cb)).differentiableAt
  have hdHm_ge : ‖deriv H_m w₀‖ / 2 ≤ ‖deriv H_m (G_aff k u_k)‖ :=
    (hball_dHm (ball_subset_ball (min_le_right _ _) (hGaff_in_w u_k hu_k_cb))).le
  have hdGaff_ge : ‖deriv g_aff u₀‖ / 4 ≤ ‖deriv (G_aff k) u_k‖ := by
    have h1 : ‖deriv g_aff u₀‖ / 2 < ‖deriv g_aff u_k‖ := (hball_u (hcb_u_sub hu_k_cb)).2.2.1
    have h2 : dist (deriv g_aff u_k) (deriv (G_aff k) u_k) < ‖deriv g_aff u₀‖ / 4 :=
      hk_der u_k hu_k_cb
    rw [dist_eq_norm] at h2
    linarith [norm_le_norm_sub_add (deriv g_aff u_k) (deriv (G_aff k) u_k)]
  have hnorm_Ψ_ge : c_mult ≤ ‖deriv Ψ_k u_k‖ := by
    rw [hΨ_chain2, norm_mul]
    exact mul_le_mul hdHm_ge hdGaff_ge (by positivity) (by positivity)
  have hnorm_eq : ‖deriv Ψ_k u_k‖ = ‖μ‖ * ρ_seq k := by
    rw [hΨ_chain1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos k).le]
  have hμ_gt_one : 1 < ‖μ‖ := by
    rw [hnorm_eq] at hnorm_Ψ_ge
    nlinarith [hρ_pos k]
  exact ⟨(z_star : OnePoint ℂ), hz_star_U₂, P, hP_pos, hz_star_dom, hz_star_fix, hμ_gt_one⟩

/-- **Case II Rouché Periodic-Point Engine (Exponential Rescaling near an Essential Preimage)**:
for $H(z) = f^{[m_0 + 1]}(z)$ on $B(a_e, r_e) \setminus \{a_e\}$, exponential rescaling
$\gamma_k(u) = a_e + (r_e / 2) \exp(w_k + \rho_k u)$ ($\mathrm{Re}\, w_k < -k$,
$0 < \rho_k \le 1$) near an unramified root $u_0$ of $g(u) = w_0$ ($f^{[m]}(w_0) = a_e$) yields a
repelling periodic point in $U_2$ regardless of the finite vanishing order $d \ge 1$ of
$y \mapsto f^{[m]}(y) - a_e$ at $w_0$. -/
private lemma exists_repelling_of_exponential_rescaling {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) {U₂ : Set (OnePoint ℂ)}
    {aₑ : ℂ} {rₑ : ℝ} (hrₑ : 0 < rₑ) (hD_U₂ : ∀ z ∈ ball aₑ rₑ, (z : OnePoint ℂ) ∈ U₂)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hpunc_dom : ∀ z ∈ ball aₑ rₑ \ {aₑ}, (z : OnePoint ℂ) ∈ iterateDom E f (m₀ + 1))
    {w_seq : ℕ → ℂ} {ρ_seq : ℕ → ℝ}
    (hw_re : ∀ k : ℕ, (w_seq k).re < -(k : ℝ))
    (hρ_bounds : ∀ k : ℕ, 0 < ρ_seq k ∧ ρ_seq k ≤ 1)
    {g : ℂ → OnePoint ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    {u₀ w₀ : ℂ} (hgu₀ : g u₀ = (w₀ : OnePoint ℂ))
    (hgu₀_unram : deriv (fun u ↦ OnePoint.affineChart (g u)) u₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hw₀_dom : (w₀ : OnePoint ℂ) ∈ iterateDom E f m)
    (hw₀_eq : f^[m] (w₀ : OnePoint ℂ) = (aₑ : OnePoint ℂ))
    (hconv : Complex.TendstoChordallyOn
      (fun k u ↦ f^[m₀ + 1]
        ((aₑ + ((rₑ / 2 : ℝ) : ℂ) * Complex.exp (w_seq k + (ρ_seq k : ℂ) * u) : ℂ) : OnePoint ℂ))
      g atTop univ) :
    (U₂ ∩ repellingSet E f).Nonempty := by
  let H_m : ℂ → ℂ := fun y ↦ OnePoint.affineChart (f^[m] (y : OnePoint ℂ))
  let g_aff : ℂ → ℂ := fun u ↦ OnePoint.affineChart (g u)
  -- Local factorization `H_m y - aₑ = (y - w₀) ^ d * φ_m y` (`d ≥ 1`, `φ_m w₀ ≠ 0`) near `w₀`.
  have hfm_w₀_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[m]) (w₀ : OnePoint ℂ) :=
    (hf.mdifferentiableOn_iterate_iterateDom m _ hw₀_dom).mdifferentiableAt
      ((hf.isOpen_iterateDom m).mem_nhds hw₀_dom)
  have hfin_w₀ : (f^[m] ∘ OnePoint.some) w₀ ≠ (∞ : OnePoint ℂ) := by
    dsimp only [Function.comp_apply]
    rw [hw₀_eq]
    exact OnePoint.coe_ne_infty aₑ
  have hcomp_fm_md : ∀ᶠ (y : ℂ) in 𝓝 w₀, (y : OnePoint ℂ) ∈ iterateDom E f m ∧
      f^[m] (y : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) :=
    (OnePoint.continuous_coe.continuousAt.tendsto.eventually
      ((hf.isOpen_iterateDom m).mem_nhds hw₀_dom)).and
      ((hfm_w₀_md.continuousAt.comp OnePoint.continuous_coe.continuousAt).tendsto.eventually
        (isOpen_ne.mem_nhds hfin_w₀))
  obtain ⟨δ_w₀, hδ_w₀, hball_w₀⟩ := Metric.nhds_basis_ball.mem_iff.mp hcomp_fm_md
  have hHm_diff₀ : DifferentiableOn ℂ H_m (ball w₀ δ_w₀) :=
    Complex.differentiableOn_affineChart_comp isOpen_ball
      (fun y hy ↦ (((hf.mdifferentiableOn_iterate_iterateDom m _ (hball_w₀ hy).1).mdifferentiableAt
        ((hf.isOpen_iterateDom m).mem_nhds (hball_w₀ hy).1)).comp y
          (OnePoint.contMDiff_coe.mdifferentiableAt (by simp))).mdifferentiableWithinAt)
      fun y hy ↦ (hball_w₀ hy).2
  have hHm_an₀ : AnalyticOnNhd ℂ H_m (ball w₀ δ_w₀) := hHm_diff₀.analyticOnNhd isOpen_ball
  let F_m : ℂ → ℂ := fun y ↦ H_m y - aₑ
  have hFm_an : AnalyticAt ℂ F_m w₀ := (hHm_an₀ w₀ (mem_ball_self hδ_w₀)).sub analyticAt_const
  have hFm_w₀ : F_m w₀ = 0 := by
    dsimp only [F_m, H_m]
    rw [hw₀_eq, OnePoint.affineChart_coe, sub_self]
  have hFm_not_top : analyticOrderAt F_m w₀ ≠ ⊤ := by
    intro htop
    have hev0 := analyticOrderAt_eq_top.mp htop
    obtain ⟨r_c, hr_c, hrc_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hev0.and (ball_mem_nhds w₀ hδ_w₀))
    refine hf.not_eventuallyConst_iterateDom m hw₀_dom
      (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨(aₑ : OnePoint ℂ), ?_⟩)
    have hopen_img : IsOpen (OnePoint.some '' ball w₀ r_c) :=
      OnePoint.isOpen_image_coe.mpr isOpen_ball
    filter_upwards [hopen_img.mem_nhds ⟨w₀, mem_ball_self hr_c, rfl⟩] with x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy_fin : f^[m] (y : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := (hball_w₀ (hrc_sub hy).2).2
    have hHy : H_m y = aₑ := sub_eq_zero.mp (hrc_sub hy).1
    rw [← OnePoint.coe_affineChart_of_ne_infty hy_fin]
    exact congrArg OnePoint.some hHy
  let d : ℕ := analyticOrderNatAt F_m w₀
  have hd_pos : 1 ≤ d := by
    have hne0 : analyticOrderAt F_m w₀ ≠ 0 := hFm_an.analyticOrderAt_ne_zero.mpr hFm_w₀
    have hd_ne0 : d ≠ 0 := fun h0 ↦ hne0 (by
      rw [← Nat.cast_analyticOrderNatAt hFm_not_top]
      exact congrArg Nat.cast h0)
    omega
  obtain ⟨φ_m, hφ_m_an, hφ_m_nz, hFm_eq_ev⟩ := hFm_an.analyticOrderAt_ne_top.mp hFm_not_top
  simp only [smul_eq_mul] at hFm_eq_ev
  let Q_m : ℂ → ℂ := fun y ↦ (d : ℂ) * φ_m y + (y - w₀) * deriv φ_m y
  have hQm_w₀_nz : Q_m w₀ ≠ 0 := by
    dsimp only [Q_m]
    rw [sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hφ_m_nz
  have hφ_pos : 0 < ‖φ_m w₀‖ := norm_pos_iff.mpr hφ_m_nz
  have hQm_pos : 0 < ‖Q_m w₀‖ := norm_pos_iff.mpr hQm_w₀_nz
  have hQm_an : AnalyticAt ℂ Q_m w₀ :=
    (analyticAt_const.mul hφ_m_an).add ((analyticAt_id.sub analyticAt_const).mul hφ_m_an.deriv)
  obtain ⟨δ_w₁, hδ_w₁, hball_φQ⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (ball_mem_nhds w₀ hδ_w₀)
      (inter_mem hFm_eq_ev
        (inter_mem hφ_m_an.eventually_analyticAt
          (inter_mem (hφ_m_an.continuousAt.norm.eventually
              ((lt_mem_nhds (half_lt_self hφ_pos)).and
                (gt_mem_nhds (lt_two_mul_self hφ_pos))))
            (hQm_an.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self hQm_pos)))))))
  let δ_w : ℝ := δ_w₁ / 2
  have hδ_w : 0 < δ_w := half_pos hδ_w₁
  have hcb_w_sub₁ : closedBall w₀ δ_w ⊆ ball w₀ δ_w₁ := closedBall_subset_ball (half_lt_self hδ_w₁)
  have hcb_w_sub₀ : closedBall w₀ δ_w ⊆ ball w₀ δ_w₀ :=
    hcb_w_sub₁.trans fun _ hy ↦ (hball_φQ hy).1
  obtain ⟨M_H, hM_H⟩ := (isCompact_closedBall w₀ δ_w).exists_bound_of_continuousOn
    ((hHm_an₀.deriv).continuousOn.mono hcb_w_sub₀)
  let L_H : ℝ := max M_H 0
  have hHm_lip : ∀ y₁ ∈ ball w₀ δ_w, ∀ y₂ ∈ ball w₀ δ_w,
      ‖H_m y₁ - H_m y₂‖ ≤ L_H * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦
    (convex_ball w₀ δ_w).norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ (hHm_an₀ y (hcb_w_sub₀ (ball_subset_closedBall hy))).differentiableAt)
      (fun y hy ↦ (hM_H y (ball_subset_closedBall hy)).trans (le_max_left M_H 0)) hy₂ hy₁
  have hdHm_formula : ∀ y ∈ ball w₀ δ_w₁, deriv H_m y = (y - w₀) ^ (d - 1) * Q_m y := by
    intro y hy
    have hev_y : H_m =ᶠ[𝓝 y] fun z ↦ aₑ + (z - w₀) ^ d * φ_m z := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      have h1 : H_m z - aₑ = (z - w₀) ^ d * φ_m z := (hball_φQ hz).2.1
      linear_combination h1
    have hφ_d : HasDerivAt φ_m (deriv φ_m y) y := (hball_φQ hy).2.2.1.differentiableAt.hasDerivAt
    have hraw := ((((hasDerivAt_id y).sub_const w₀).pow d).mul hφ_d).const_add aₑ
    have hHm_hd := hraw.congr_of_eventuallyEq
      (hev_y.trans (Eventually.of_forall fun z ↦ by simp))
    rw [hHm_hd.deriv]
    simp only [Pi.pow_apply, id_eq]
    have hd_eq : (y - w₀) ^ d = (y - w₀) ^ (d - 1) * (y - w₀) := by
      conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ]
    rw [hd_eq]
    dsimp only [Q_m]
    ring
  -- Local neighborhood `ball u₀ δ_u` around the unramified root `g u₀ = ↑w₀`.
  have hgu₀_fin : g u₀ ≠ (∞ : OnePoint ℂ) := hgu₀ ▸ OnePoint.coe_ne_infty w₀
  have hg_aff_u₀ : g_aff u₀ = w₀ := by simp [g_aff, hgu₀]
  have hdga_pos : 0 < ‖deriv g_aff u₀‖ := norm_pos_iff.mpr hgu₀_unram
  obtain ⟨δ_g₀, hδ_g₀, hcb_g₀⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hg u₀).continuousAt.eventually (isOpen_ne.mem_nhds hgu₀_fin))
  have hg_aff_an₀ : AnalyticOnNhd ℂ g_aff (ball u₀ δ_g₀) :=
    (Complex.differentiableOn_affineChart_comp isOpen_ball
      (fun u _ ↦ (hg u).mdifferentiableWithinAt)
      fun u hu ↦ hcb_g₀ (ball_subset_closedBall hu)).analyticOnNhd isOpen_ball
  have hg_aff_at : ContinuousAt g_aff u₀ :=
    (hg_aff_an₀ u₀ (mem_ball_self hδ_g₀)).continuousAt
  have hga_an_u₀ : AnalyticAt ℂ (fun u ↦ g_aff u - w₀) u₀ :=
    (hg_aff_an₀ u₀ (mem_ball_self hδ_g₀)).sub analyticAt_const
  have hga_not_zero : ¬ (fun u ↦ g_aff u - w₀) =ᶠ[𝓝 u₀] 0 := fun hz ↦ by
    have hd0 : deriv (fun u ↦ g_aff u - w₀) u₀ = 0 :=
      hz.deriv_eq.trans (deriv_const u₀ (0 : ℂ))
    rw [deriv_sub_const] at hd0
    exact hgu₀_unram hd0
  have hga_punct : ∀ᶠ u in 𝓝[≠] u₀, g_aff u - w₀ ≠ 0 :=
    (hga_an_u₀.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hga_not_zero
  have hnhds_w : ball w₀ (δ_w / 2) ∈ 𝓝 (g_aff u₀) := by
    rw [hg_aff_u₀]
    exact ball_mem_nhds w₀ (half_pos hδ_w)
  obtain ⟨δ_u, hδ_u, hball_u⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (ball_mem_nhds u₀ hδ_g₀)
      (inter_mem (hg_aff_at.eventually hnhds_w)
        (inter_mem ((hg_aff_an₀ u₀ (mem_ball_self hδ_g₀)).deriv.continuousAt.norm.eventually
            (lt_mem_nhds (half_lt_self hdga_pos)))
          (eventually_nhdsWithin_iff.mp hga_punct))))
  let r_u : ℝ := δ_u / 2
  have hr_u : 0 < r_u := half_pos hδ_u
  have hcb_u_sub : closedBall u₀ r_u ⊆ ball u₀ δ_u := closedBall_subset_ball (half_lt_self hδ_u)
  let Φ_lim : ℂ → ℂ := fun u ↦ H_m (g_aff u) - aₑ
  have hΦ_lim_an : AnalyticOnNhd ℂ Φ_lim (ball u₀ δ_u) := fun u hu ↦ by
    have hgu_w : g_aff u ∈ ball w₀ δ_w₀ :=
      hcb_w_sub₀ (ball_subset_closedBall (ball_subset_ball (half_lt_self hδ_w).le (hball_u hu).2.1))
    exact ((hHm_an₀ (g_aff u) hgu_w).comp (hg_aff_an₀ u (hball_u hu).1)).sub analyticAt_const
  have hΦ_lim_u₀ : Φ_lim u₀ = 0 := by
    dsimp only [Φ_lim]
    rw [hg_aff_u₀]
    exact hFm_w₀
  -- Positive lower bound `m_sph > 0` for `‖Φ_lim‖` on `sphere u₀ r_u`.
  have hsph_pt : u₀ + (r_u : ℂ) ∈ sphere u₀ r_u := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr_u.le]
  obtain ⟨u_min, hu_min_sph, hu_min⟩ := (isCompact_sphere u₀ r_u).exists_isMinOn
    ⟨u₀ + (r_u : ℂ), hsph_pt⟩ ((hΦ_lim_an.continuousOn.mono
      (sphere_subset_closedBall.trans hcb_u_sub)).norm)
  let m_sph : ℝ := ‖Φ_lim u_min‖
  have hm_sph_pos : 0 < m_sph := by
    refine norm_pos_iff.mpr ?_
    have hu_cb : u_min ∈ closedBall u₀ r_u := sphere_subset_closedBall hu_min_sph
    have hgu_w₁ : g_aff u_min ∈ ball w₀ δ_w₁ :=
      hcb_w_sub₁ (ball_subset_closedBall
        (ball_subset_ball (half_lt_self hδ_w).le (hball_u (hcb_u_sub hu_cb)).2.1))
    have hfac : Φ_lim u_min = (g_aff u_min - w₀) ^ d * φ_m (g_aff u_min) :=
      (hball_φQ hgu_w₁).2.1
    rw [hfac]
    have hu_ne : u_min ≠ u₀ := fun heq ↦ by
      have hd0 := mem_sphere.mp hu_min_sph
      rw [heq, dist_self] at hd0
      linarith
    have hφ_ne : φ_m (g_aff u_min) ≠ 0 := by
      intro h0
      have hgt := (hball_φQ hgu_w₁).2.2.2.1.1
      rw [h0, norm_zero] at hgt
      linarith
    exact mul_ne_zero (pow_ne_zero d ((hball_u (hcb_u_sub hu_cb)).2.2.2 hu_ne)) hφ_ne
  -- Exponential parametrizations `γ_k u := aₑ + (rₑ / 2) * exp (w_seq k + ρ_seq k * u)`.
  let γ_k : ℕ → ℂ → ℂ :=
    fun k u ↦ aₑ + ((rₑ / 2 : ℝ) : ℂ) * Complex.exp (w_seq k + (ρ_seq k : ℂ) * u)
  let G_k : ℕ → ℂ → OnePoint ℂ := fun k u ↦ f^[m₀ + 1] ((γ_k k u : ℂ) : OnePoint ℂ)
  let G_aff : ℕ → ℂ → ℂ := fun k u ↦ OnePoint.affineChart (G_k k u)
  let r_mid : ℝ := 3 * δ_u / 4
  have hr_mid_gt : r_u < r_mid := by
    dsimp only [r_u, r_mid]
    linarith
  have hr_mid_lt : r_mid < δ_u := by
    dsimp only [r_mid]
    linarith
  have hcb_mid_g : ∀ u ∈ closedBall u₀ r_mid, g u ≠ (∞ : OnePoint ℂ) := fun u hu ↦
    hcb_g₀ (ball_subset_closedBall ((hball_u (closedBall_subset_ball hr_mid_lt hu)).1))
  -- Uniform bound `‖γ_k k u - aₑ‖ ≤ (rₑ / 2) * exp (‖u₀‖ + δ_u - k)` on `ball u₀ δ_u`.
  have hγ_sub_ne : ∀ k : ℕ, ∀ u : ℂ, γ_k k u - aₑ ≠ 0 := fun k u ↦ by
    dsimp only [γ_k]
    rw [add_sub_cancel_left]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hrₑ).ne') (Complex.exp_ne_zero _)
  have hγ_norm_le : ∀ k : ℕ, ∀ u ∈ ball u₀ δ_u,
      ‖γ_k k u - aₑ‖ ≤ (rₑ / 2) * Real.exp (‖u₀‖ + δ_u - (k : ℝ)) := by
    intro k u hu
    have hu_norm : ‖u‖ ≤ ‖u₀‖ + δ_u := by
      have hd : ‖u - u₀‖ < δ_u := by simpa [dist_eq_norm] using mem_ball.mp hu
      linarith [norm_le_norm_sub_add u u₀]
    have hre_le : (w_seq k + (ρ_seq k : ℂ) * u).re ≤ ‖u₀‖ + δ_u - (k : ℝ) := by
      have hρu : ((ρ_seq k : ℂ) * u).re ≤ ‖u‖ := by
        calc
          ((ρ_seq k : ℂ) * u).re ≤ ‖(ρ_seq k : ℂ) * u‖ := Complex.re_le_norm _
          _ = ρ_seq k * ‖u‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_bounds k).1.le]
          _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (hρ_bounds k).2 (norm_nonneg u)
          _ = ‖u‖ := one_mul ‖u‖
      rw [Complex.add_re]
      linarith [hw_re k]
    dsimp only [γ_k]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hrₑ).le,
      Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_le) (half_pos hrₑ).le
  have hγ_bound_zero :
      Tendsto (fun k : ℕ ↦ (rₑ / 2) * Real.exp (‖u₀‖ + δ_u - (k : ℝ))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hmul0 := hexp0.const_mul ((rₑ / 2) * Real.exp (‖u₀‖ + δ_u))
    rw [mul_zero] at hmul0
    refine hmul0.congr fun k ↦ ?_
    rw [sub_eq_add_neg, Real.exp_add (‖u₀‖ + δ_u) (-(k : ℝ))]
    ring
  have hev_γ_punc : ∀ᶠ k in atTop, ∀ u ∈ ball u₀ δ_u, γ_k k u ∈ ball aₑ rₑ \ {aₑ} := by
    filter_upwards [hγ_bound_zero.eventually (gt_mem_nhds hrₑ)] with k hk u hu
    refine ⟨mem_ball.mpr ?_, fun heq ↦ hγ_sub_ne k u (sub_eq_zero.mpr heq)⟩
    rw [dist_eq_norm]
    exact (hγ_norm_le k u hu).trans_lt hk
  have hev_Gk_fin : ∀ᶠ k in atTop, ∀ u ∈ closedBall u₀ r_mid, G_k k u ≠ (∞ : OnePoint ℂ) :=
    (hconv.mono (subset_univ (closedBall u₀ r_mid))).eventually_ne_infty_of_isCompact
      (hg.continuous.continuousOn.mono (subset_univ _)) hcb_mid_g Subset.rfl
      (isCompact_closedBall u₀ r_mid)
  have hev_Gaff_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (G_aff k) (ball u₀ r_mid) := by
    filter_upwards [hev_γ_punc, hev_Gk_fin] with k hk_punc hk_fin
    refine Complex.differentiableOn_affineChart_comp isOpen_ball (fun u hu ↦ ?_)
      (fun u hu ↦ hk_fin u (ball_subset_closedBall hu))
    have hy_dom : (γ_k k u : OnePoint ℂ) ∈ iterateDom E f (m₀ + 1) :=
      hpunc_dom (γ_k k u) (hk_punc u (ball_subset_ball hr_mid_lt.le hu))
    have hfm_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[m₀ + 1]) (γ_k k u : OnePoint ℂ) :=
      (hf.mdifferentiableOn_iterate_iterateDom (m₀ + 1) _ hy_dom).mdifferentiableAt
        ((hf.isOpen_iterateDom (m₀ + 1)).mem_nhds hy_dom)
    have hγ_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (γ_k k) u :=
      mdifferentiableAt_iff_differentiableAt.mpr
        (((Complex.differentiableAt_exp.comp u
          ((differentiableAt_id.const_mul _).const_add _)).const_mul _).const_add _)
    exact (hfm_at.comp u
      ((OnePoint.contMDiff_coe.mdifferentiableAt (by simp)).comp u hγ_at)).mdifferentiableWithinAt
  have hconv_aff : TendstoLocallyUniformlyOn G_aff g_aff atTop (ball u₀ r_mid) :=
    (hconv.mono (subset_univ (ball u₀ r_mid))).tendstoLocallyUniformlyOn_affineChart
      (hg.continuous.continuousOn.mono (subset_univ _))
      fun u hu ↦ hcb_mid_g u (ball_subset_closedBall hu)
  have hconv_der : TendstoLocallyUniformlyOn (deriv ∘ G_aff) (deriv g_aff) atTop (ball u₀ r_mid) :=
    hconv_aff.deriv hev_Gaff_diff isOpen_ball
  have hunif_aff : TendstoUniformlyOn G_aff g_aff atTop (closedBall u₀ r_u) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall u₀ r_u)).mp (hconv_aff.mono (closedBall_subset_ball hr_mid_gt))
  have hunif_der : TendstoUniformlyOn (deriv ∘ G_aff) (deriv g_aff) atTop (closedBall u₀ r_u) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall u₀ r_u)).mp (hconv_der.mono (closedBall_subset_ball hr_mid_gt))
  -- Choose `ε_Δ > 0` so `‖Δ_k‖ < ε_Δ` forces `2 ≤ ‖μ‖`, and pick `k` large enough for both
  -- Rouché and `‖γ_k k u - aₑ‖ < min (m_sph / 2) (ε_Δ ^ d * (‖φ_m w₀‖ / 2))`.
  let c_num : ℝ := (‖Q_m w₀‖ / 2) * (‖deriv g_aff u₀‖ / 4)
  have hc_num_pos : 0 < c_num := by positivity
  let ε_Δ : ℝ := c_num / (4 * ‖φ_m w₀‖)
  have hε_Δ_pos : 0 < ε_Δ := by positivity
  let ε_γ : ℝ := min (m_sph / 2) (ε_Δ ^ d * (‖φ_m w₀‖ / 2))
  have hε_γ_pos : 0 < ε_γ := lt_min (half_pos hm_sph_pos) (by positivity)
  let ε_aff : ℝ := min (δ_w / 2) ((m_sph / 2) / (L_H + 1))
  have hε_aff_pos : 0 < ε_aff := lt_min (half_pos hδ_w) (by positivity)
  obtain ⟨k, hk_punc, hk_fin, hk_diff, hk_aff, hk_der, hk_γ⟩ :=
    (hev_γ_punc.and (hev_Gk_fin.and (hev_Gaff_diff.and
      ((Metric.tendstoUniformlyOn_iff.mp hunif_aff ε_aff hε_aff_pos).and
        ((Metric.tendstoUniformlyOn_iff.mp hunif_der (‖deriv g_aff u₀‖ / 4) (by positivity)).and
          (hγ_bound_zero.eventually (gt_mem_nhds hε_γ_pos))))))).exists
  have hGaff_in_w : ∀ u ∈ closedBall u₀ r_u, G_aff k u ∈ ball w₀ δ_w := fun u hu ↦ by
    have hd1 : dist (g_aff u) (G_aff k u) < δ_w / 2 :=
      (hk_aff u hu).trans_le (min_le_left _ _)
    have hd2 : dist (g_aff u) w₀ < δ_w / 2 := (hball_u (hcb_u_sub hu)).2.1
    rw [mem_ball]
    calc
      dist (G_aff k u) w₀ ≤ dist (G_aff k u) (g_aff u) + dist (g_aff u) w₀ :=
        dist_triangle _ _ _
      _ < δ_w / 2 + δ_w / 2 := by
        rw [dist_comm (G_aff k u)]
        exact add_lt_add hd1 hd2
      _ = δ_w := add_halves δ_w
  let Ψ_k : ℂ → ℂ := fun u ↦ H_m (G_aff k u)
  let Φ_k : ℂ → ℂ := fun u ↦ Ψ_k u - γ_k k u
  have hGaff_an : AnalyticOnNhd ℂ (G_aff k) (ball u₀ r_mid) :=
    hk_diff.analyticOnNhd isOpen_ball
  have hγ_diff : DifferentiableOn ℂ (γ_k k) univ := fun u _ ↦ by
    have h1 : DifferentiableAt ℂ (γ_k k) u := ((Complex.differentiableAt_exp.comp u
      ((differentiableAt_id.const_mul _).const_add _)).const_mul _).const_add _
    exact h1.differentiableWithinAt
  have hγ_an : AnalyticOnNhd ℂ (γ_k k) univ := hγ_diff.analyticOnNhd isOpen_univ
  have hΦ_k_an : AnalyticOnNhd ℂ Φ_k (closedBall u₀ r_u) := fun u hu ↦ by
    have hu_mid : u ∈ ball u₀ r_mid := closedBall_subset_ball hr_mid_gt hu
    have hGu_w : G_aff k u ∈ ball w₀ δ_w₀ :=
      hcb_w_sub₀ (ball_subset_closedBall (hGaff_in_w u hu))
    exact ((hHm_an₀ (G_aff k u) hGu_w).comp (hGaff_an u hu_mid)).sub (hγ_an u (mem_univ u))
  have hrouche_sph : ∀ u ∈ sphere u₀ r_u, ‖Φ_lim u - Φ_k u‖ < ‖Φ_lim u‖ := fun u hu ↦ by
    have hu_cb : u ∈ closedBall u₀ r_u := sphere_subset_closedBall hu
    have hgu_w : g_aff u ∈ ball w₀ δ_w :=
      ball_subset_ball (half_lt_self hδ_w).le (hball_u (hcb_u_sub hu_cb)).2.1
    have hGu_w : G_aff k u ∈ ball w₀ δ_w := hGaff_in_w u hu_cb
    have hlip := hHm_lip (g_aff u) hgu_w (G_aff k u) hGu_w
    have hd_aff : ‖g_aff u - G_aff k u‖ < (m_sph / 2) / (L_H + 1) := by
      rw [← dist_eq_norm]
      exact (hk_aff u hu_cb).trans_le (min_le_right _ _)
    have hLH_nn : 0 ≤ L_H := le_max_right M_H 0
    have hΨ_diff : ‖H_m (g_aff u) - Ψ_k u‖ < m_sph / 2 := by
      calc
        ‖H_m (g_aff u) - Ψ_k u‖ ≤ L_H * ‖g_aff u - G_aff k u‖ := hlip
        _ ≤ L_H * ((m_sph / 2) / (L_H + 1)) := mul_le_mul_of_nonneg_left hd_aff.le hLH_nn
        _ < (L_H + 1) * ((m_sph / 2) / (L_H + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L_H) (by positivity)
        _ = m_sph / 2 := mul_div_cancel₀ _ (by positivity)
    have hγ_lt : ‖γ_k k u - aₑ‖ < m_sph / 2 :=
      (hγ_norm_le k u (hcb_u_sub hu_cb)).trans_lt (hk_γ.trans_le (min_le_left _ _))
    have hsplit : Φ_lim u - Φ_k u = (H_m (g_aff u) - Ψ_k u) + (γ_k k u - aₑ) := by
      dsimp only [Φ_lim, Φ_k]
      ring
    have hmin_le : m_sph ≤ ‖Φ_lim u‖ := isMinOn_iff.mp hu_min u hu
    rw [hsplit]
    linarith [norm_add_le (H_m (g_aff u) - Ψ_k u) (γ_k k u - aₑ)]
  obtain ⟨u_k, hu_k_ball, hΦ_uk⟩ := (TauCeti.rouche_exists_eq_zero_iff
    (fun u hu ↦ hΦ_lim_an u (hcb_u_sub hu)) hΦ_k_an hrouche_sph).mp
      ⟨u₀, mem_ball_self hr_u, hΦ_lim_u₀⟩
  have hu_k_cb : u_k ∈ closedBall u₀ r_u := ball_subset_closedBall hu_k_ball
  let z_star : ℂ := γ_k k u_k
  let P : ℕ := m + (m₀ + 1)
  have hP_pos : 0 < P := by omega
  have hz_star_punc : z_star ∈ ball aₑ rₑ \ {aₑ} := hk_punc u_k (hcb_u_sub hu_k_cb)
  have hz_star_U₂ : (z_star : OnePoint ℂ) ∈ U₂ := hD_U₂ z_star hz_star_punc.1
  -- Identify `f^[P] ↑(γ_k k u) = ↑(Ψ_k u)` and `(γ_k k u : OnePoint ℂ) ∈ iterateDom E f P`
  -- on `ball u₀ r_u`.
  have hiter_eq : ∀ u ∈ ball u₀ r_u,
      ((γ_k k u : ℂ) : OnePoint ℂ) ∈ iterateDom E f P ∧
        f^[P] ((γ_k k u : ℂ) : OnePoint ℂ) = (Ψ_k u : OnePoint ℂ) := fun u hu ↦ by
    have hu_cb : u ∈ closedBall u₀ r_u := ball_subset_closedBall hu
    have hGu_fin : G_k k u ≠ (∞ : OnePoint ℂ) :=
      hk_fin u (closedBall_subset_closedBall hr_mid_gt.le hu_cb)
    have hGu_coe : (G_aff k u : OnePoint ℂ) = G_k k u :=
      OnePoint.coe_affineChart_of_ne_infty hGu_fin
    have hGu_w₀ : G_aff k u ∈ ball w₀ δ_w₀ :=
      hcb_w_sub₀ (ball_subset_closedBall (hGaff_in_w u hu_cb))
    have hdom1 : ((γ_k k u : ℂ) : OnePoint ℂ) ∈ iterateDom E f (m₀ + 1) :=
      hpunc_dom (γ_k k u) (hk_punc u (hcb_u_sub hu_cb))
    have hdom2 : f^[m₀ + 1] ((γ_k k u : ℂ) : OnePoint ℂ) ∈ iterateDom E f m := by
      change G_k k u ∈ iterateDom E f m
      rw [← hGu_coe]
      exact (hball_w₀ hGu_w₀).1
    refine ⟨iterateDom_add_of_mem hdom1 hdom2, ?_⟩
    dsimp only [P, Ψ_k, H_m]
    rw [Function.iterate_add_apply]
    change f^[m] (G_k k u) = _
    rw [← hGu_coe]
    exact (OnePoint.coe_affineChart_of_ne_infty (hball_w₀ hGu_w₀).2).symm
  have hz_star_dom : (z_star : OnePoint ℂ) ∈ iterateDom E f P := (hiter_eq u_k hu_k_ball).1
  have hz_star_fix : f^[P] (z_star : OnePoint ℂ) = (z_star : OnePoint ℂ) := by
    rw [(hiter_eq u_k hu_k_ball).2, sub_eq_zero.mp hΦ_uk]
  -- Chain rule + exponential ODE `deriv (γ_k k) u_k = ρ_seq k * (z_star - aₑ)`.
  let μ : ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[P]) (z_star : OnePoint ℂ) (1 : ℂ)
  have hfP_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[P]) (z_star : OnePoint ℂ) :=
    (hf.mdifferentiableOn_iterate_iterateDom P _ hz_star_dom).mdifferentiableAt
      ((hf.isOpen_iterateDom P).mem_nhds hz_star_dom)
  have hμ_deriv : μ = deriv (fun z : ℂ ↦ OnePoint.affineChart (f^[P] (z : OnePoint ℂ))) z_star :=
    mfderiv_apply_coe_eq_deriv hfP_md hz_star_fix
  have hΨ_ev : Ψ_k =ᶠ[𝓝 u_k]
      ((fun z : ℂ ↦ OnePoint.affineChart (f^[P] (z : OnePoint ℂ))) ∘ γ_k k) := by
    filter_upwards [isOpen_ball.mem_nhds hu_k_ball] with u hu
    dsimp only [Function.comp_apply]
    rw [(hiter_eq u hu).2, OnePoint.affineChart_coe]
  have hfP_chart_diff : DifferentiableAt ℂ
      (fun z : ℂ ↦ OnePoint.affineChart (f^[P] (z : OnePoint ℂ))) z_star := by
    have hfin : f^[P] (z_star : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := by
      rw [hz_star_fix]
      exact OnePoint.coe_ne_infty z_star
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((OnePoint.mdifferentiableAt_iff_of_ne_infty hfin).mp hfP_md).2.comp z_star
        (OnePoint.contMDiff_coe.mdifferentiableAt (by simp)))
  have hγ_deriv : HasDerivAt (γ_k k) ((ρ_seq k : ℂ) * (z_star - aₑ)) u_k := by
    have hlin : HasDerivAt (fun u : ℂ ↦ w_seq k + (ρ_seq k : ℂ) * u) (ρ_seq k : ℂ) u_k := by
      simpa using ((hasDerivAt_id u_k).const_mul (ρ_seq k : ℂ)).const_add (w_seq k)
    have hexp := (Complex.hasDerivAt_exp _).comp u_k hlin
    have hmul : HasDerivAt (γ_k k)
        (((rₑ / 2 : ℝ) : ℂ) * (Complex.exp (w_seq k + (ρ_seq k : ℂ) * u_k) * (ρ_seq k : ℂ))) u_k :=
      (hexp.const_mul ((rₑ / 2 : ℝ) : ℂ)).const_add aₑ
    refine hmul.congr_deriv ?_
    dsimp only [z_star, γ_k]
    ring
  have hΨ_chain1 : deriv Ψ_k u_k = μ * ((ρ_seq k : ℂ) * (z_star - aₑ)) := by
    rw [hΨ_ev.deriv_eq, (hfP_chart_diff.hasDerivAt.comp u_k hγ_deriv).deriv, ← hμ_deriv]
  -- Compare `‖deriv Ψ_k u_k‖` and `‖(ρ_seq k : ℂ) * (z_star - aₑ)‖` via `Δ_k := G_aff k u_k - w₀`.
  let y_k : ℂ := G_aff k u_k
  let Δ_k : ℂ := y_k - w₀
  have hy_k_w₁ : y_k ∈ ball w₀ δ_w₁ := hcb_w_sub₁ (ball_subset_closedBall (hGaff_in_w u_k hu_k_cb))
  have hz_sub_eq : z_star - aₑ = Δ_k ^ d * φ_m y_k := by
    have h1 : Ψ_k u_k = z_star := sub_eq_zero.mp hΦ_uk
    rw [← h1]
    exact (hball_φQ hy_k_w₁).2.1
  have hΔ_nz : Δ_k ≠ 0 := fun h0 ↦ by
    have hpow0 : Δ_k ^ d = 0 := by rw [h0, zero_pow (by omega)]
    have hz0 : z_star - aₑ = 0 := by rw [hz_sub_eq, hpow0, zero_mul]
    exact hγ_sub_ne k u_k hz0
  have hΔ_pos : 0 < ‖Δ_k‖ := norm_pos_iff.mpr hΔ_nz
  have hΔ_pow_pos : 0 < ‖Δ_k‖ ^ (d - 1) := pow_pos hΔ_pos (d - 1)
  have hφ_yk_ge : ‖φ_m w₀‖ / 2 ≤ ‖φ_m y_k‖ := (hball_φQ hy_k_w₁).2.2.2.1.1.le
  have hφ_yk_le : ‖φ_m y_k‖ ≤ 2 * ‖φ_m w₀‖ := (hball_φQ hy_k_w₁).2.2.2.1.2.le
  have hQ_yk_ge : ‖Q_m w₀‖ / 2 ≤ ‖Q_m y_k‖ := (hball_φQ hy_k_w₁).2.2.2.2.le
  have hΔ_lt_ε : ‖Δ_k‖ < ε_Δ := by
    by_contra hge
    push Not at hge
    have hpow_ge : ε_Δ ^ d ≤ ‖Δ_k‖ ^ d := pow_le_pow_left₀ hε_Δ_pos.le hge d
    have hnorm_z_ge : ε_Δ ^ d * (‖φ_m w₀‖ / 2) ≤ ‖z_star - aₑ‖ := by
      rw [hz_sub_eq, norm_mul, norm_pow]
      exact mul_le_mul hpow_ge hφ_yk_ge (by positivity) (by positivity)
    have hnorm_z_lt : ‖z_star - aₑ‖ < ε_Δ ^ d * (‖φ_m w₀‖ / 2) :=
      (hγ_norm_le k u_k (hcb_u_sub hu_k_cb)).trans_lt (hk_γ.trans_le (min_le_right _ _))
    linarith
  have hdGaff_ge : ‖deriv g_aff u₀‖ / 4 ≤ ‖deriv (G_aff k) u_k‖ := by
    have h1 : ‖deriv g_aff u₀‖ / 2 < ‖deriv g_aff u_k‖ := (hball_u (hcb_u_sub hu_k_cb)).2.2.1
    have h2 : dist (deriv g_aff u_k) (deriv (G_aff k) u_k) < ‖deriv g_aff u₀‖ / 4 :=
      hk_der u_k hu_k_cb
    rw [dist_eq_norm] at h2
    linarith [norm_le_norm_sub_add (deriv g_aff u_k) (deriv (G_aff k) u_k)]
  have hΨ_chain2 : deriv Ψ_k u_k = Δ_k ^ (d - 1) * Q_m y_k * deriv (G_aff k) u_k := by
    have hy_w₀ : y_k ∈ ball w₀ δ_w₀ := (hball_φQ hy_k_w₁).1
    have hc := deriv_comp u_k (hHm_an₀ y_k hy_w₀).differentiableAt
      (hGaff_an u_k (closedBall_subset_ball hr_mid_gt hu_k_cb)).differentiableAt
    change deriv (H_m ∘ G_aff k) u_k = _
    rw [hc, hdHm_formula y_k hy_k_w₁]
  have hΨ_lower : ‖Δ_k‖ ^ (d - 1) * c_num ≤ ‖deriv Ψ_k u_k‖ := by
    rw [hΨ_chain2, norm_mul, norm_mul, norm_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hQ_yk_ge hdGaff_ge (by positivity) (by positivity)) hΔ_pow_pos.le
  have hrhs_upper : ‖(ρ_seq k : ℂ) * (z_star - aₑ)‖ ≤ ‖Δ_k‖ ^ (d - 1) * (c_num / 2) := by
    rw [hz_sub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_bounds k).1.le,
      norm_mul, norm_pow]
    have hd_split : ‖Δ_k‖ ^ d = ‖Δ_k‖ ^ (d - 1) * ‖Δ_k‖ := by
      conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ]
    rw [hd_split]
    have hsmall : ρ_seq k * (‖Δ_k‖ * ‖φ_m y_k‖) ≤ c_num / 2 := by
      have h1 : ‖Δ_k‖ * ‖φ_m y_k‖ ≤ ε_Δ * (2 * ‖φ_m w₀‖) :=
        mul_le_mul hΔ_lt_ε.le hφ_yk_le (norm_nonneg _) hε_Δ_pos.le
      have h2 : ρ_seq k * (‖Δ_k‖ * ‖φ_m y_k‖) ≤ 1 * (ε_Δ * (2 * ‖φ_m w₀‖)) :=
        mul_le_mul (hρ_bounds k).2 h1 (by positivity) zero_le_one
      have h3 : 1 * (ε_Δ * (2 * ‖φ_m w₀‖)) = c_num / 2 := by
        dsimp only [ε_Δ]
        field_simp [hφ_pos.ne']
        ring
      linarith
    calc
      ρ_seq k * (‖Δ_k‖ ^ (d - 1) * ‖Δ_k‖ * ‖φ_m y_k‖) =
          ‖Δ_k‖ ^ (d - 1) * (ρ_seq k * (‖Δ_k‖ * ‖φ_m y_k‖)) := by ring
      _ ≤ ‖Δ_k‖ ^ (d - 1) * (c_num / 2) := mul_le_mul_of_nonneg_left hsmall hΔ_pow_pos.le
  have hμ_ge_two : 2 ≤ ‖μ‖ := by
    have heq_norm : ‖deriv Ψ_k u_k‖ = ‖μ‖ * ‖(ρ_seq k : ℂ) * (z_star - aₑ)‖ := by
      rw [hΨ_chain1, norm_mul]
    have hineq : ‖Δ_k‖ ^ (d - 1) * c_num ≤ ‖μ‖ * (‖Δ_k‖ ^ (d - 1) * (c_num / 2)) := by
      calc
        ‖Δ_k‖ ^ (d - 1) * c_num ≤ ‖deriv Ψ_k u_k‖ := hΨ_lower
        _ = ‖μ‖ * ‖(ρ_seq k : ℂ) * (z_star - aₑ)‖ := heq_norm
        _ ≤ ‖μ‖ * (‖Δ_k‖ ^ (d - 1) * (c_num / 2)) :=
          mul_le_mul_of_nonneg_left hrhs_upper (norm_nonneg μ)
    have hprod_pos : 0 < ‖Δ_k‖ ^ (d - 1) * (c_num / 2) := by positivity
    nlinarith
  exact ⟨(z_star : OnePoint ℂ), hz_star_U₂, P, hP_pos, hz_star_dom, hz_star_fix,
    lt_of_lt_of_le one_lt_two hμ_ge_two⟩

end RoucheEngines

/-! ### Section 4: Density of Repelling Periodic Points and BDH Theorem A -/

section MainTheoremA

private lemma exists_mem_inter_repellingSet {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) {U₀ : Set (OnePoint ℂ)} (hU₀ : IsOpen U₀)
    (hU₀J : (U₀ ∩ sphereJuliaSet E f).Nonempty) :
    (U₀ ∩ repellingSet E f).Nonempty := by
  classical
  -- Step 1: Remove `E` from `U₀`.
  let U₁ : Set (OnePoint ℂ) := U₀ ∩ Eᶜ
  have hU₁ : IsOpen U₁ := hU₀.inter hf.isOpen_compl
  have hU₁J : (U₁ ∩ sphereJuliaSet E f).Nonempty := by
    by_contra hemp
    have hsub : U₀ ∩ sphereJuliaSet E f ⊆ E := fun x ⟨hxU₀, hxJ⟩ ↦ by
      by_contra hxEc
      exact hemp ⟨x, ⟨hxU₀, hxEc⟩, hxJ⟩
    exact hf.not_countable_inter_sphereJuliaSet hnm hU₀ hU₀J (hf.countable.mono hsub)
  -- Step 2: Pick 6 pairwise disjoint finite Julia balls `B_sph i` and remove their finite omitted
  -- sets `Om i` from `U₁` to obtain `U₂`.
  obtain ⟨q, r_q, hr_q, hq_disj, hqJ⟩ := exists_six_disjoint_julia_balls hf hnm
  let B_sph : Fin 6 → Set (OnePoint ℂ) := fun i ↦ OnePoint.some '' ball (q i) r_q
  have hB_open : ∀ i : Fin 6, IsOpen (B_sph i) := fun _ ↦ OnePoint.isOpen_image_coe.mpr isOpen_ball
  have hBJ : ∀ i : Fin 6, (B_sph i ∩ sphereJuliaSet E f).Nonempty :=
    fun i ↦ ⟨(q i : OnePoint ℂ), ⟨q i, mem_ball_self hr_q, rfl⟩, hqJ i⟩
  let Om : Fin 6 → Set (OnePoint ℂ) :=
    fun i ↦ (⋃ n ≥ 1, f^[n] '' (B_sph i ∩ iterateDom E f n))ᶜ
  have hOm_fin : ∀ i : Fin 6, (Om i).Finite :=
    fun i ↦ (hf.ncard_compl_biUnion_image_iterate_le_two (hB_open i) (hBJ i)).1
  let Om_all : Set (OnePoint ℂ) := ⋃ i : Fin 6, Om i
  have hOm_all_fin : Om_all.Finite := finite_iUnion hOm_fin
  let U₂ : Set (OnePoint ℂ) := U₁ \ Om_all
  have hU₂ : IsOpen U₂ := hU₁.sdiff hOm_all_fin.isClosed
  have hU₂_U₀ : U₂ ⊆ U₀ := fun _ hx ↦ hx.1.1
  have hU₂_Ec : U₂ ⊆ Eᶜ := fun _ hx ↦ hx.1.2
  have hU₂J : (U₂ ∩ sphereJuliaSet E f).Nonempty := by
    by_contra hemp
    have hsub : U₁ ∩ sphereJuliaSet E f ⊆ Om_all := fun x ⟨hxU₁, hxJ⟩ ↦ by
      by_contra hxOm
      exact hemp ⟨x, ⟨hxU₁, hxOm⟩, hxJ⟩
    exact hf.not_countable_inter_sphereJuliaSet hnm hU₁ hU₁J
      (hOm_all_fin.countable.mono hsub)
  have hpre_six : ∀ x ∈ U₂, ∀ i : Fin 6,
      ∃ n ≥ 1, ∃ w ∈ ball (q i) r_q,
        (w : OnePoint ℂ) ∈ iterateDom E f n ∧ f^[n] (w : OnePoint ℂ) = x := by
    intro x hx i
    have hx_not_Om : x ∉ Om i := fun hi ↦ hx.2 (mem_iUnion.mpr ⟨i, hi⟩)
    obtain ⟨n, hn1, _, ⟨⟨w, hw_b, rfl⟩, hw_dom⟩, hfn⟩ :=
      mem_iUnion₂.mp (not_not.mp hx_not_Om)
    exact ⟨n, hn1, w, hw_b, hw_dom, hfn⟩
  -- Step 3: Split on whether all iterates of `f` stay outside `E` on `U₂`.
  by_cases hall_dom : ∀ n : ℕ, U₂ ⊆ iterateDom E f n
  · -- Case I: `∀ n, U₂ ⊆ iterateDom E f n`.
    let CritVal : Set (OnePoint ℂ) :=
      ⋃ m : ℕ, f^[m] '' {x ∈ iterateDom E f m | (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[m]) x (1 : ℂ) : ℂ) = 0}
    have hCrit_cnt : CritVal.Countable :=
      countable_iUnion fun m ↦ (hf.countable_criticalPts_iterateDom m).image (f^[m])
    have hBad_cnt : ({(∞ : OnePoint ℂ)} ∪ CritVal).Countable :=
      (countable_singleton _).union hCrit_cnt
    have hex_a₀ : ∃ x ∈ U₂ ∩ sphereJuliaSet E f, x ∉ ({(∞ : OnePoint ℂ)} ∪ CritVal) := by
      by_contra hall_bad
      push Not at hall_bad
      exact hf.not_countable_inter_sphereJuliaSet hnm hU₂ hU₂J (hBad_cnt.mono hall_bad)
    obtain ⟨x_a, ⟨hxa_U₂, hxa_J⟩, hxa_nbad⟩ := hex_a₀
    have hxa_fin : x_a ≠ (∞ : OnePoint ℂ) := fun h ↦ hxa_nbad (Or.inl h)
    have hxa_ncrit : x_a ∉ CritVal := fun h ↦ hxa_nbad (Or.inr h)
    obtain ⟨a₀, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hxa_fin
    obtain ⟨r_D, hr_D, hball_D⟩ := Metric.isOpen_iff.mp
      (hU₂.preimage OnePoint.continuous_coe) a₀ hxa_U₂
    let F_seq : ℕ → ℂ → OnePoint ℂ := fun n z ↦ f^[n] (z : OnePoint ℂ)
    have hF_md : ∀ n : ℕ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F_seq n) (ball a₀ r_D) := fun n z hz ↦ by
      have hz_dom : (z : OnePoint ℂ) ∈ iterateDom E f n := hall_dom n (hball_D hz)
      exact (((hf.mdifferentiableOn_iterate_iterateDom n _ hz_dom).mdifferentiableAt
        ((hf.isOpen_iterateDom n).mem_nhds hz_dom)).comp z
          (OnePoint.contMDiff_coe.mdifferentiableAt (by simp))).mdifferentiableWithinAt
    have hnot_norm : ¬ Complex.IsNormalMeromorphicSeqAt F_seq (ball a₀ r_D) a₀ :=
      fun hnorm ↦ hxa_J (mem_sphereFatouSet_of_isNormalMeromorphicSeqAt hf
        (fun n _ hz ↦ hall_dom n (hball_D hz)) hnorm)
    obtain ⟨φ, z_seq, ρ_seq, g, -, -, hz_lim, hρ_pos, hρ_lim, hg, -, -, hnc, hconv⟩ :=
      Complex.exists_zalcman_rescaling_of_not_isNormalMeromorphicSeqAt isOpen_ball
        (mem_ball_self hr_D) hF_md hnot_norm
    -- Extract 5 distinct finite preimages `w₀..w₄` of `↑a₀` from `i = 0..4`.
    choose m_fn hm_ge w_fn hw_ball hw_dom hw_eq using
      fun j : Fin 5 ↦ hpre_six (a₀ : OnePoint ℂ) hxa_U₂ (Fin.castSucc j)
    have hw_inj : Injective w_fn := fun j₁ j₂ hj ↦ by
      by_contra hne
      have hd := hq_disj (Fin.castSucc_injective 5 |>.ne hne)
      exact hd.notMem_of_mem_left (hw_ball j₁) (hj ▸ hw_ball j₂)
    let s_w : Finset ℂ := Finset.univ.image w_fn
    have hs_card : s_w.card = 5 := by
      rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin]
    obtain ⟨w₀, hw₀_s, u₀, hgu₀, hgu₀_unram⟩ :=
      exists_unramified_root_of_card_eq_five hg hnc hs_card
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp hw₀_s
    have hncrit_j₀ : (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[m_fn j₀]) (w_fn j₀ : OnePoint ℂ) (1 : ℂ) : ℂ) ≠ 0 :=
      fun h0 ↦ hxa_ncrit (mem_iUnion.mpr ⟨m_fn j₀, (w_fn j₀ : OnePoint ℂ), ⟨hw_dom j₀, h0⟩,
        hw_eq j₀⟩)
    obtain ⟨z_rep, hz_U₂, hz_rep⟩ := exists_repelling_of_zalcman_rescaling hf hr_D
      (fun z hz ↦ show (z : OnePoint ℂ) ∈ U₂ from hball_D hz) hall_dom
      hz_lim hρ_pos hρ_lim hg hgu₀ hgu₀_unram (hm_ge j₀) (hw_dom j₀) (hw_eq j₀) hncrit_j₀ hconv
    exact ⟨z_rep, hU₂_U₀ hz_U₂, hz_rep⟩
  · -- Case II: Some iterate leaves `Eᶜ` on `U₂`.
    push Not at hall_dom
    let n₀ : ℕ := Nat.find hall_dom
    have hn₀_spec : ¬ U₂ ⊆ iterateDom E f n₀ := Nat.find_spec hall_dom
    have hn₀_ne0 : n₀ ≠ 0 := fun h0 ↦ hn₀_spec (by simp [h0, iterateDom_zero])
    have hn₀_ne1 : n₀ ≠ 1 := fun h1 ↦ hn₀_spec fun x hx k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      exact hU₂_Ec hx
    let m₀ : ℕ := n₀ - 1
    have hm₀_ge1 : 1 ≤ m₀ := by omega
    have hm₀_succ : m₀ + 1 = n₀ := by omega
    have hU₂_dom_m₀ : U₂ ⊆ iterateDom E f m₀ := by
      by_contra hnot
      exact Nat.find_min hall_dom (by omega : m₀ < n₀) hnot
    have hex_hitE : ∃ x ∈ U₂, f^[m₀] x ∈ E := by
      by_contra hnone
      push Not at hnone
      refine hn₀_spec (hm₀_succ ▸ fun x hx k hk ↦ ?_)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact hU₂_dom_m₀ hx k hlt
      · exact hnone x hx
    obtain ⟨x_hit, hx_hit_U₂, hfx_hit_E⟩ := hex_hitE
    let W_img : Set (OnePoint ℂ) := f^[m₀] '' U₂
    have hW_open : IsOpen W_img := hf.isOpen_image_iterateDom hU₂ hU₂_dom_m₀
    obtain ⟨c₀, ⟨⟨x_pre, hx_pre_U₂, hfx_pre⟩, hc₀E⟩, V₀, hV₀_open, hV₀_iso⟩ :=
      hf.exists_isolated_mem_inter hW_open ⟨f^[m₀] x_hit, ⟨x_hit, hx_hit_U₂, rfl⟩, hfx_hit_E⟩
    -- Conjugate `c₀ ↦ ∞` by `hm := Homeomorph.smul m_gl`.
    obtain ⟨m_gl, hm_c₀⟩ := exists_gl_smul_eq_infty c₀
    let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m_gl
    let E' : Set (OnePoint ℂ) := hm '' E
    let f' : OnePoint ℂ → OnePoint ℂ := hm ∘ f ∘ hm.symm
    let U₂' : Set (OnePoint ℂ) := hm '' U₂
    let V₀' : Set (OnePoint ℂ) := hm '' V₀
    have hf' : IsClassK E' f' := hf.conj_smul m_gl
    have hU₂'_open : IsOpen U₂' := hm.isOpenMap _ hU₂
    have hV₀'_open : IsOpen V₀' := hm.isOpenMap _ hV₀_open
    have hinf_E' : (∞ : OnePoint ℂ) ∈ E' := ⟨c₀, hc₀E, hm_c₀⟩
    have hinf_V₀' : (∞ : OnePoint ℂ) ∈ V₀' :=
      ⟨c₀, (hV₀_iso.symm ▸ mem_singleton c₀).1, hm_c₀⟩
    have hV₀'_iso : V₀' ∩ E' = {(∞ : OnePoint ℂ)} := by
      ext y
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨?_, fun hy ↦ hy ▸ ⟨hinf_V₀', hinf_E'⟩⟩
      rintro ⟨⟨u, huV₀, rfl⟩, ⟨v, hvE, hveq⟩⟩
      have huv : u = v := hm.injective hveq.symm
      have huc₀ : u = c₀ := mem_singleton_iff.mp (hV₀_iso ▸ ⟨huV₀, huv ▸ hvE⟩)
      rw [huc₀]
      exact hm_c₀
    have hU₂'_dom_m₀ : U₂' ⊆ iterateDom E' f' m₀ := by
      rw [iterateDom_conj_smul E f m_gl m₀]
      exact image_mono hU₂_dom_m₀
    have hx_pre_fin : hm x_pre ≠ (∞ : OnePoint ℂ) := fun h ↦
      hU₂_Ec hx_pre_U₂ (hm.injective (h.trans hm_c₀.symm) ▸ hc₀E)
    obtain ⟨aₑ, haₑ_eq⟩ := OnePoint.ne_infty_iff_exists.mp hx_pre_fin
    have haₑ_U₂' : (aₑ : OnePoint ℂ) ∈ U₂' := haₑ_eq ▸ ⟨x_pre, hx_pre_U₂, rfl⟩
    have hfaₑ_inf : f'^[m₀] (aₑ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
      rw [haₑ_eq]
      change (hm ∘ f ∘ hm.symm)^[m₀] (hm x_pre) = (∞ : OnePoint ℂ)
      rw [iterate_conj_smul f m_gl m₀]
      simp [hm, hfx_pre, hm_c₀]
    -- Isolate `aₑ` in `(z ↦ f'^[m₀] ↑z) ⁻¹' {∞}` inside `OnePoint.some ⁻¹' U₂'`.
    have haₑ_dom : (aₑ : OnePoint ℂ) ∈ iterateDom E' f' m₀ := hU₂'_dom_m₀ haₑ_U₂'
    let e_a := chartAt ℂ (aₑ : OnePoint ℂ)
    let e_inf := chartAt ℂ (f'^[m₀] (aₑ : OnePoint ℂ))
    have hmd_nhds : ∀ᶠ y in 𝓝 (aₑ : OnePoint ℂ), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f'^[m₀]) y :=
      Filter.mem_of_superset ((hf'.isOpen_iterateDom m₀).mem_nhds haₑ_dom) fun y hy ↦
        (hf'.mdifferentiableOn_iterate_iterateDom m₀ y hy).mdifferentiableAt
          ((hf'.isOpen_iterateDom m₀).mem_nhds hy)
    have han_chart := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hmd_nhds
    have hnc_chart := TauCeti.RiemannSurface.not_eventuallyConst_chartAt_comp_comp_chartAt_symm
      hmd_nhds (hf'.not_eventuallyConst_iterateDom m₀ haₑ_dom)
    have hpunct_chart : ∀ᶠ z in 𝓝[≠] (e_a (aₑ : OnePoint ℂ)),
        (e_inf ∘ f'^[m₀]) (e_a.symm z) ≠ e_inf (f'^[m₀] (aₑ : OnePoint ℂ)) :=
      (han_chart.eventually_eq_or_eventually_ne analyticAt_const).resolve_left fun heq ↦
        hnc_chart (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨_, heq⟩)
    have hea_val : e_a (aₑ : OnePoint ℂ) = aₑ := by
      simp [e_a, OnePoint.chartAt_coe]
    have hea_symm : ∀ z : ℂ, e_a.symm z = (z : OnePoint ℂ) := fun z ↦ by
      simp [e_a, OnePoint.chartAt_coe, OnePoint.affineChart_symm_apply]
    rw [hea_val] at hpunct_chart
    have hfm₀_cont_aₑ : ContinuousAt (fun z : ℂ ↦ f'^[m₀] (z : OnePoint ℂ)) aₑ :=
      ((hf'.mdifferentiableOn_iterate_iterateDom m₀ _ haₑ_dom).mdifferentiableAt
        ((hf'.isOpen_iterateDom m₀).mem_nhds haₑ_dom)).continuousAt.comp
          OnePoint.continuous_coe.continuousAt
    obtain ⟨rₑ, hrₑ, hball_rₑ⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (inter_mem ((hU₂'_open.preimage OnePoint.continuous_coe).mem_nhds haₑ_U₂')
        (inter_mem (hfm₀_cont_aₑ.eventually (hfaₑ_inf.symm ▸ hV₀'_open.mem_nhds hinf_V₀'))
          (eventually_nhdsWithin_iff.mp hpunct_chart)))
    have hpunc_dom' : ∀ z ∈ ball aₑ rₑ \ {aₑ},
        (z : OnePoint ℂ) ∈ iterateDom E' f' (m₀ + 1) := by
      intro z ⟨hz_b, hz_ne⟩ k hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact hU₂'_dom_m₀ (hball_rₑ hz_b).1 k hlt
      · intro hzE'
        have hzV₀' : f'^[m₀] (z : OnePoint ℂ) ∈ V₀' := (hball_rₑ hz_b).2.1
        have hz_inf : f'^[m₀] (z : OnePoint ℂ) = (∞ : OnePoint ℂ) :=
          mem_singleton_iff.mp (hV₀'_iso ▸ ⟨hzV₀', hzE'⟩)
        have hne_chart := (hball_rₑ hz_b).2.2 hz_ne
        rw [hea_symm z, Function.comp_apply, hz_inf, ← hfaₑ_inf] at hne_chart
        exact hne_chart rfl
    -- Apply `exists_exponential_rescaling_of_omits_le_two` to `H z := f'^[m₀ + 1] ↑z`.
    let H : ℂ → OnePoint ℂ := fun z ↦ f'^[m₀ + 1] (z : OnePoint ℂ)
    have hH_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H (ball aₑ rₑ \ {aₑ}) := fun z hz ↦
      (((hf'.mdifferentiableOn_iterate_iterateDom (m₀ + 1) _ (hpunc_dom' z hz)).mdifferentiableAt
        ((hf'.isOpen_iterateDom (m₀ + 1)).mem_nhds (hpunc_dom' z hz))).comp z
          (OnePoint.contMDiff_coe.mdifferentiableAt (by simp))).mdifferentiableWithinAt
    have hH_omit : ∀ ρ, 0 < ρ → ρ ≤ rₑ →
        ∀ v₁ v₂ v₃ : OnePoint ℂ, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
          ∃ z ∈ ball aₑ ρ \ {aₑ}, H z = v₁ ∨ H z = v₂ ∨ H z = v₃ := by
      intro ρ hρ_pos hρ_le v₁ v₂ v₃ h12 h13 h23
      let B_ρ : Set (OnePoint ℂ) := OnePoint.some '' ball aₑ ρ
      have hB_ρ_open : IsOpen B_ρ := OnePoint.isOpen_image_coe.mpr isOpen_ball
      have hB_ρ_dom : B_ρ ⊆ iterateDom E' f' m₀ := by
        rintro _ ⟨z, hz, rfl⟩
        exact hU₂'_dom_m₀ (hball_rₑ (ball_subset_ball hρ_le hz)).1
      let N_ρ : Set (OnePoint ℂ) := f'^[m₀] '' B_ρ
      have hN_ρ_open : IsOpen N_ρ := hf'.isOpen_image_iterateDom hB_ρ_open hB_ρ_dom
      have hinf_N_ρ : (∞ : OnePoint ℂ) ∈ N_ρ :=
        ⟨(aₑ : OnePoint ℂ), ⟨aₑ, mem_ball_self hρ_pos, rfl⟩, hfaₑ_inf⟩
      obtain ⟨y, ⟨⟨_, ⟨z, hz_b, rfl⟩, rfl⟩, hyEc'⟩, hfy⟩ :=
        hf'.exists_mem_inter_compl_eq_of_three hinf_E' hN_ρ_open hinf_N_ρ h12 h13 h23
      have hz_ne : z ≠ aₑ := fun heq ↦ hyEc' (heq ▸ hfaₑ_inf ▸ hinf_E')
      refine ⟨z, ⟨hz_b, hz_ne⟩, ?_⟩
      dsimp only [H]
      rwa [Function.iterate_succ_apply']
    obtain ⟨w_seq, ρ_seq, g, hw_re, hρ_bounds, hg, hnc, hconv⟩ :=
      exists_exponential_rescaling_of_omits_le_two hrₑ hH_md hH_omit
    -- Extract 6 pairwise distinct preimages of `↑aₑ` under iterates of `f'`, hence at least 5
    -- finite ones!
    choose m_six hm_six_ge w_six hw_six_b hw_six_dom hw_six_eq using hpre_six x_pre hx_pre_U₂
    let y_six : Fin 6 → OnePoint ℂ := fun i ↦ hm (w_six i : OnePoint ℂ)
    have hy_six_inj : Injective y_six := fun i₁ i₂ hy ↦ by
      have hw_eq_i : w_six i₁ = w_six i₂ := OnePoint.coe_injective (hm.injective hy)
      by_contra hne
      exact (hq_disj hne).notMem_of_mem_left (hw_six_b i₁) (hw_eq_i ▸ hw_six_b i₂)
    have hy_six_spec : ∀ i : Fin 6, y_six i ∈ iterateDom E' f' (m_six i) ∧
        f'^[m_six i] (y_six i) = (aₑ : OnePoint ℂ) := fun i ↦ by
      refine ⟨(iterateDom_conj_smul E f m_gl (m_six i)).symm ▸ ⟨_, hw_six_dom i, rfl⟩, ?_⟩
      change (hm ∘ f ∘ hm.symm)^[m_six i] (hm (w_six i : OnePoint ℂ)) = (aₑ : OnePoint ℂ)
      rw [iterate_conj_smul f m_gl (m_six i)]
      simp [hm, hw_six_eq i, haₑ_eq]
    let S_six : Finset (OnePoint ℂ) := Finset.univ.image y_six
    have hS_six_card : S_six.card = 6 := by
      rw [Finset.card_image_of_injective _ hy_six_inj, Finset.card_fin]
    let S_fin_op : Finset (OnePoint ℂ) := S_six.erase (∞ : OnePoint ℂ)
    have hS_fin_ge5 : 5 ≤ S_fin_op.card := by
      have hge := Finset.pred_card_le_card_erase (s := S_six) (a := (∞ : OnePoint ℂ))
      dsimp only [S_fin_op]
      rw [hS_six_card] at hge
      omega
    obtain ⟨S₅, hS₅_sub, hS₅_card⟩ := Finset.exists_subset_card_eq hS_fin_ge5
    let s_w : Finset ℂ := S₅.image OnePoint.affineChart
    have hS₅_ne_inf : ∀ y ∈ S₅, y ≠ (∞ : OnePoint ℂ) :=
      fun y hy ↦ (Finset.mem_erase.mp (hS₅_sub hy)).1
    have hs_w_card : s_w.card = 5 := by
      rw [Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ heq ↦ by
        rw [← OnePoint.coe_affineChart_of_ne_infty (hS₅_ne_inf y₁ hy₁),
          ← OnePoint.coe_affineChart_of_ne_infty (hS₅_ne_inf y₂ hy₂), heq], hS₅_card]
    obtain ⟨w₀, hw₀_s, u₀, hgu₀, hgu₀_unram⟩ :=
      exists_unramified_root_of_card_eq_five hg hnc hs_w_card
    obtain ⟨y₀, hy₀_S₅, rfl⟩ := Finset.mem_image.mp hw₀_s
    have hy₀_coe : ((OnePoint.affineChart y₀ : ℂ) : OnePoint ℂ) = y₀ :=
      OnePoint.coe_affineChart_of_ne_infty (hS₅_ne_inf y₀ hy₀_S₅)
    have hy₀_S₆ : y₀ ∈ S_six := Finset.erase_subset _ _ (hS₅_sub hy₀_S₅)
    obtain ⟨i₀, -, hi₀_eq⟩ := Finset.mem_image.mp hy₀_S₆
    have hw₀_dom' : ((OnePoint.affineChart y₀ : ℂ) : OnePoint ℂ) ∈ iterateDom E' f' (m_six i₀) := by
      rw [hy₀_coe, ← hi₀_eq]
      exact (hy_six_spec i₀).1
    have hw₀_eq' : f'^[m_six i₀] ((OnePoint.affineChart y₀ : ℂ) : OnePoint ℂ) =
        (aₑ : OnePoint ℂ) := by
      rw [hy₀_coe, ← hi₀_eq]
      exact (hy_six_spec i₀).2
    obtain ⟨y_rep, hy_U₂', hy_rep⟩ := exists_repelling_of_exponential_rescaling hf' hrₑ
      (fun z hz ↦ show (z : OnePoint ℂ) ∈ U₂' from (hball_rₑ hz).1) hm₀_ge1 hpunc_dom'
      hw_re hρ_bounds hg hgu₀ hgu₀_unram
      (hm_six_ge i₀) hw₀_dom' hw₀_eq' hconv
    obtain ⟨z_orig, hz_U₂, rfl⟩ := hy_U₂'
    exact ⟨z_orig, hU₂_U₀ hz_U₂,
      (hm.symm_apply_apply z_orig) ▸ mem_repellingSet_of_conj_smul hf m_gl hy_rep⟩

/-- **Density of Repelling Periodic Points in $\mathcal{J}(E, f)$**: for every non-Möbius map
$f \in \mathbb{K}$, $\mathcal{J}(E, f)$ equals the closure of its repelling periodic points. -/
theorem IsClassK.sphereJuliaSet_eq_closure_repellingPeriodicPts_core
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) :
    sphereJuliaSet E f =
      closure {z : OnePoint ℂ | ∃ p : ℕ, 0 < p ∧ z ∈ iterateDom E f p ∧
        IsPeriodicPt f p z ∧
        1 < @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[p]) z (1 : ℂ))} := by
  refine Subset.antisymm (fun x hxJ ↦ _root_.mem_closure_iff.mpr fun U hU hxU ↦
    exists_mem_inter_repellingSet hf hnm hU ⟨x, hxU, hxJ⟩) ?_
  refine (isClosed_sphereJuliaSet E f).closure_subset_iff.mpr ?_
  rintro z ⟨_, _, hz_dom, hz_per, hz_rep⟩
  exact hf.mem_sphereJuliaSet_of_isPeriodicPt_of_one_lt_norm_mfderiv hz_dom hz_per hz_rep

/-- **Baker–Domínguez–Herring Fatou–Julia Structure Theorem (Core Proof)**: for every non-Möbius
map $f$ of class $\mathbb{K}$ with singularity set $E$:
1. for every $k \ge 1$, $\mathcal{F}(\Omega_k(E, f)^c, f^{[k]}) = \mathcal{F}(E, f)$;
2. $\mathcal{J}(E, f)$ is nonempty and perfect; and
3. the repelling periodic points of $f$ are dense in $\mathcal{J}(E, f)$. -/
theorem bakerDominguezHerring_fatou_julia_core
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) :
    (∀ k : ℕ, 1 ≤ k → sphereFatouSet (iterateDom E f k)ᶜ (f^[k]) = sphereFatouSet E f) ∧
      (sphereJuliaSet E f).Nonempty ∧
      Perfect (sphereJuliaSet E f) ∧
      sphereJuliaSet E f =
        closure {z : OnePoint ℂ | ∃ p : ℕ, 0 < p ∧ z ∈ iterateDom E f p ∧
          IsPeriodicPt f p z ∧
          1 < @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[p]) z (1 : ℂ))} :=
  ⟨fun _ hk ↦ hf.sphereFatouSet_iterate_eq_core hk,
    hf.nonempty_sphereJuliaSet_core hnm,
    hf.perfect_sphereJuliaSet_core hnm,
    hf.sphereJuliaSet_eq_closure_repellingPeriodicPts_core hnm⟩

end MainTheoremA

end Dynamics
