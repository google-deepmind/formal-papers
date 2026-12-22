module

public import PaperLib.Geometry.Complex.KobayashiRoyden

import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Taut Complex Manifolds, Lempert Manifolds, and Kobayashi Indicatrix Geometry

Taut complex manifolds, Lempert manifolds (where `l_M = k_M = c_M` and `κ_M = γ_M`),
biholomorphism invariance of tautness and the Lempert property, attainment of extremal
Kobayashi–Royden discs, continuity, coercivity, convexity, boundedness, Minkowski gauge, closure,
and frontier of the Kobayashi indicatrix `I_M(p)`, and the Montel tautness criterion for bounded
open subsets of `E`, developed under standard Lean axioms.

## Main declarations

* `Complex.IsTautManifold`, `Complex.isTautManifold_iff`,
  `Complex.isTautManifold_of_diffeomorph`: taut complex manifolds via compact divergence vs
  compact-open subsequence convergence of holomorphic discs, and biholomorphism invariance.
* `Complex.IsLempertManifold`, `Complex.isLempertManifold_iff`,
  `Complex.isLempertManifold_of_diffeomorph`: Lempert manifolds and biholomorphism invariance.
* `Complex.exists_kobayashiRoyden_extremal_disc_of_isTautManifold`,
  `Complex.exists_kobayashiRoyden_extremal_disc`,
  `Complex.kobayashiRoyden_eq_zero_iff_of_isTautManifold`, `Complex.kobayashiRoyden_eq_zero_iff`:
  existence of unit-velocity extremal discs at `κ_M(p; X) = 1` and non-degeneracy of `κ_M`.
* `Complex.kobayashiRoyden_add_le`, `Complex.continuous_kobayashiRoyden`,
  `Complex.exists_pos_mul_norm_le_kobayashiRoyden`: subadditivity, continuity, and
  finite-dimensional coercivity of `κ_M(p; ·)` on Lempert manifolds.
* `Complex.zero_mem_kobayashiIndicatrix`, `Complex.isOpen_kobayashiIndicatrix`,
  `Complex.balanced_kobayashiIndicatrix`, `Complex.convex_kobayashiIndicatrix`,
  `Complex.isBounded_image_kobayashiIndicatrix`, `Complex.gauge_kobayashiIndicatrix`,
  `Complex.closure_kobayashiIndicatrix`, `Complex.frontier_kobayashiIndicatrix`:
  geometric, topological, and Minkowski-gauge properties of `I_M(p)`.
* `Complex.isTautManifold_of_bounded_opens`: Montel tautness criterion for bounded open subsets
  `U : Opens E` whose boundary admits a holomorphic disc dichotomy.

## References

* Anand Chavan, *Rigidity of Kobayashi isometries of a class of 2-dimensional Lempert
  manifolds*, arXiv:2509.05480 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace Topology TauCeti
open scoped ContDiff Manifold

namespace Complex

/-! ### 1. Taut manifolds, Lempert manifolds, and biholomorphism invariance -/

section TautAndLempertDefinitions

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A complex manifold `M` is **taut** (`IsTautManifold E M`) if every sequence of holomorphic
discs `f : ℕ → ℂ → M` either is compactly divergent or admits a subsequence converging in the
compact-open topology on `C(unitBallOpens ℂ, M)` to `g ∈ holomorphicDiscs E M`. -/
def IsTautManifold : Prop :=
  ∀ f : ℕ → ℂ → M, (∀ n, f n ∈ holomorphicDiscs E M) →
    (∀ (K : Set (unitBallOpens ℂ)) (L : Set M), IsCompact K → IsCompact L →
      ∀ᶠ n in Filter.atTop, Disjoint ((fun z : unitBallOpens ℂ ↦ f n z.val) '' K) L) ∨
    ∃ (ψ : ℕ → ℕ) (g : ℂ → M)
      (hcont_n : ∀ k, Continuous fun z : unitBallOpens ℂ ↦ f (ψ k) z.val)
      (hcont_g : Continuous fun z : unitBallOpens ℂ ↦ g z.val),
      StrictMono ψ ∧ g ∈ holomorphicDiscs E M ∧
      Tendsto (fun k ↦ (⟨fun z ↦ f (ψ k) z.val, hcont_n k⟩ : C(unitBallOpens ℂ, M)))
        Filter.atTop (𝓝 ⟨fun z ↦ g z.val, hcont_g⟩)

/-- Definitional unfolding of `Complex.IsTautManifold`. -/
theorem isTautManifold_def :
    IsTautManifold E M =
      (∀ f : ℕ → ℂ → M, (∀ n, f n ∈ holomorphicDiscs E M) →
        (∀ (K : Set (unitBallOpens ℂ)) (L : Set M), IsCompact K → IsCompact L →
          ∀ᶠ n in Filter.atTop, Disjoint ((fun z : unitBallOpens ℂ ↦ f n z.val) '' K) L) ∨
        ∃ (ψ : ℕ → ℕ) (g : ℂ → M)
          (hcont_n : ∀ k, Continuous fun z : unitBallOpens ℂ ↦ f (ψ k) z.val)
          (hcont_g : Continuous fun z : unitBallOpens ℂ ↦ g z.val),
          StrictMono ψ ∧ g ∈ holomorphicDiscs E M ∧
          Tendsto (fun k ↦ (⟨fun z ↦ f (ψ k) z.val, hcont_n k⟩ : C(unitBallOpens ℂ, M)))
            Filter.atTop (𝓝 ⟨fun z ↦ g z.val, hcont_g⟩)) := by rfl

/-- A complex manifold `M` is a **Lempert manifold** (`IsLempertManifold E M`) if it is taut and
satisfies `l_M = k_M = c_M` on pairs of points and `κ_M = γ_M` on tangent vectors. -/
def IsLempertManifold : Prop :=
  IsTautManifold E M ∧
    (∀ z w : M, lempertFun E M z w = kobayashiManifoldDist E M z w ∧
      kobayashiManifoldDist E M z w = caratheodoryPoincareDist E M z w) ∧
    ∀ (p : M) (X : TangentSpace 𝓘(ℂ, E) p),
      kobayashiRoyden E M p X = caratheodoryReiffen E M p X

/-- Definitional unfolding of `Complex.IsLempertManifold`. -/
theorem isLempertManifold_def :
    IsLempertManifold E M =
      (IsTautManifold E M ∧
        (∀ z w : M, lempertFun E M z w = kobayashiManifoldDist E M z w ∧
          kobayashiManifoldDist E M z w = caratheodoryPoincareDist E M z w) ∧
        ∀ (p : M) (X : TangentSpace 𝓘(ℂ, E) p),
          kobayashiRoyden E M p X = caratheodoryReiffen E M p X) := by rfl

variable {E M}

/-- Characterization of `Complex.IsTautManifold`. -/
@[simp, grind =]
theorem isTautManifold_iff :
    IsTautManifold E M ↔
      ∀ f : ℕ → ℂ → M, (∀ n, f n ∈ holomorphicDiscs E M) →
        (∀ (K : Set (unitBallOpens ℂ)) (L : Set M), IsCompact K → IsCompact L →
          ∀ᶠ n in Filter.atTop, Disjoint ((fun z : unitBallOpens ℂ ↦ f n z.val) '' K) L) ∨
        ∃ (ψ : ℕ → ℕ) (g : ℂ → M)
          (hcont_n : ∀ k, Continuous fun z : unitBallOpens ℂ ↦ f (ψ k) z.val)
          (hcont_g : Continuous fun z : unitBallOpens ℂ ↦ g z.val),
          StrictMono ψ ∧ g ∈ holomorphicDiscs E M ∧
          Tendsto (fun k ↦ (⟨fun z ↦ f (ψ k) z.val, hcont_n k⟩ : C(unitBallOpens ℂ, M)))
            Filter.atTop (𝓝 ⟨fun z ↦ g z.val, hcont_g⟩) := by rfl

/-- Characterization of `Complex.IsLempertManifold`. -/
@[simp, grind =]
theorem isLempertManifold_iff :
    IsLempertManifold E M ↔
      IsTautManifold E M ∧
        (∀ z w : M, lempertFun E M z w = kobayashiManifoldDist E M z w ∧
          kobayashiManifoldDist E M z w = caratheodoryPoincareDist E M z w) ∧
        ∀ (p : M) (X : TangentSpace 𝓘(ℂ, E) p),
          kobayashiRoyden E M p X = caratheodoryReiffen E M p X := by rfl

end TautAndLempertDefinitions

section TautAndLempertInvariance

variable {E E' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]

/-- **Biholomorphism invariance of tautness**: if `Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N` and `M` is
taut, then `N` is taut. -/
theorem isTautManifold_of_diffeomorph (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N)
    (hM : IsTautManifold E M) : IsTautManifold E' N := by
  rw [isTautManifold_iff] at hM ⊢
  intro f hf
  have hΨ : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) Φ.symm := Φ.symm.mdifferentiable (by simp)
  have hΦ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') Φ := Φ.mdifferentiable (by simp)
  rcases hM (fun n ↦ Φ.symm ∘ f n) fun n ↦ comp_mem_holomorphicDiscs hΨ (hf n) with
    hdiv | ⟨ψ, g₀, hcont_n, hcont_g₀, hψ, hg₀, htend⟩
  · left
    intro K L hK hL
    refine (hdiv K (Φ.symm '' L) hK (hL.image Φ.symm.continuous)).mono fun n hn ↦ ?_
    rw [Set.disjoint_left] at hn ⊢
    rintro y ⟨z, hzK, rfl⟩ hyL
    exact hn ⟨z, hzK, rfl⟩ ⟨f n z.val, hyL, rfl⟩
  · right
    have hcont_n' : ∀ k, Continuous fun z : unitBallOpens ℂ ↦ f (ψ k) z.val := fun k ↦ by
      simpa only [Function.comp_def, Φ.apply_symm_apply] using Φ.continuous.comp (hcont_n k)
    have hcont_g' : Continuous fun z : unitBallOpens ℂ ↦ (Φ ∘ g₀) z.val :=
      Φ.continuous.comp hcont_g₀
    refine ⟨ψ, Φ ∘ g₀, hcont_n', hcont_g', hψ, comp_mem_holomorphicDiscs hΦ hg₀, ?_⟩
    have hcomp : Continuous (fun φ : C(unitBallOpens ℂ, M) ↦
        (⟨Φ, Φ.continuous⟩ : C(M, N)).comp φ) :=
      ContinuousMap.continuous_postcomp ⟨Φ, Φ.continuous⟩
    have htend' := hcomp.continuousAt.tendsto.comp htend
    have hlim_eq : (⟨Φ, Φ.continuous⟩ : C(M, N)).comp
        (⟨fun z : unitBallOpens ℂ ↦ g₀ z.val, hcont_g₀⟩ : C(unitBallOpens ℂ, M)) =
        ⟨fun z ↦ (Φ ∘ g₀) z.val, hcont_g'⟩ := by ext z; rfl
    have hfun_eq : ∀ k, (⟨Φ, Φ.continuous⟩ : C(M, N)).comp
        (⟨fun z : unitBallOpens ℂ ↦ (Φ.symm ∘ f (ψ k)) z.val, hcont_n k⟩ :
          C(unitBallOpens ℂ, M)) = ⟨fun z ↦ f (ψ k) z.val, hcont_n' k⟩ :=
      fun k ↦ by ext z; simp
    rw [hlim_eq] at htend'
    exact htend'.congr hfun_eq

/-- **Biholomorphism invariance of the Lempert property**: if `Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N`
between `C^1` complex manifolds and `M` is a Lempert manifold, then `N` is a Lempert manifold. -/
theorem isLempertManifold_of_diffeomorph [IsManifold 𝓘(ℂ, E) 1 M] [IsManifold 𝓘(ℂ, E') 1 N]
    (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) (hM : IsLempertManifold E M) :
    IsLempertManifold E' N := by
  rw [isLempertManifold_iff] at hM ⊢
  refine ⟨isTautManifold_of_diffeomorph Φ hM.1, fun z w ↦ ?_, fun p X ↦ ?_⟩
  · rw [← lempertFun_of_diffeomorph Φ.symm z w,
      ← kobayashiManifoldDist_of_diffeomorph Φ.symm z w,
      ← caratheodoryPoincareDist_of_diffeomorph Φ.symm z w]
    exact hM.2.1 (Φ.symm z) (Φ.symm w)
  · rw [← kobayashiRoyden_of_diffeomorph Φ.symm p X,
      ← caratheodoryReiffen_of_diffeomorph Φ.symm p X]
    exact hM.2.2 (Φ.symm p) (mfderiv 𝓘(ℂ, E') 𝓘(ℂ, E) Φ.symm p X)

end TautAndLempertInvariance

/-! ### 2. Extremal discs, non-degeneracy, and Kobayashi indicatrix geometry -/

section TautAndLempertProperties

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Subsequence extraction with convergence of `holomorphicDiscDeriv` for pinned discs on a taut
Hausdorff complex `C^1` manifold. -/
private lemma exists_subseq_deriv_tendsto_of_isTautManifold [T2Space M] [IsManifold 𝓘(ℂ, E) 1 M]
    (htaut : IsTautManifold E M) {p : M} {f : ℕ → ℂ → M}
    (hf : ∀ n, f n ∈ holomorphicDiscs E M) (hf0 : ∀ n, f n 0 = p) :
    ∃ (ψ : ℕ → ℕ) (g : ℂ → M), StrictMono ψ ∧ g ∈ holomorphicDiscs E M ∧ g 0 = p ∧
      Tendsto (fun k ↦ tangentSpaceCastModel 𝓘(ℂ, E) (f (ψ k) 0)
        (holomorphicDiscDeriv E M (f (ψ k)))) atTop
        (𝓝 (tangentSpaceCastModel 𝓘(ℂ, E) (g 0) (holomorphicDiscDeriv E M g))) := by
  let z₀ : unitBallOpens ℂ := ⟨0, zero_mem_unitBallOpens ℂ⟩
  have hnot_div : ¬ ∀ (K : Set (unitBallOpens ℂ)) (L : Set M), IsCompact K → IsCompact L →
      ∀ᶠ n in atTop, Disjoint ((fun z : unitBallOpens ℂ ↦ f n z.val) '' K) L := fun hdiv ↦ by
    obtain ⟨n, hn⟩ := (hdiv {z₀} {p} isCompact_singleton isCompact_singleton).exists
    exact Set.disjoint_left.mp hn ⟨z₀, rfl, hf0 n⟩ rfl
  obtain ⟨ψ, g, hcont_n, hcont_g, hψ, hg, htend⟩ :=
    ((isTautManifold_iff.mp htaut) f hf).resolve_left hnot_div
  have hg0_tend : Tendsto (fun k ↦ f (ψ k) 0) atTop (𝓝 (g 0)) := by
    refine tendsto_nhds.mpr fun U hU hgU ↦ ?_
    have hev := ContinuousMap.tendsto_nhds_compactOpen.mp htend {z₀} isCompact_singleton U hU
      (fun w hw ↦ by rw [mem_singleton_iff.mp hw]; exact hgU)
    exact hev.mono fun k hk ↦ hk (mem_singleton z₀)
  have hg0 : g 0 = p := by
    have hconst : Tendsto (fun k ↦ f (ψ k) 0) atTop (𝓝 p) := by
      simp_rw [hf0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hg0_tend hconst
  let e := chartAt E p
  have hg_cont0 : ContinuousAt g 0 :=
    ((mem_holomorphicDiscs_iff.mp hg).mdifferentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
  obtain ⟨δ, hδ, hδ_src⟩ := Metric.mem_nhds_iff.mp
    (hg_cont0.preimage_mem_nhds (e.open_source.mem_nhds (hg0 ▸ mem_chart_source E p)))
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr_lt1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hr_ltδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hcl_sub_ball1 : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr_lt1
  have hg_maps_cl : MapsTo g (Metric.closedBall (0 : ℂ) r) e.source :=
    fun ζ hζ ↦ hδ_src (closedBall_subset_ball hr_ltδ hζ)
  let ι : Metric.closedBall (0 : ℂ) r → unitBallOpens ℂ := fun x ↦
    ⟨x.val, mem_unitBallOpens.mpr (mem_ball_zero_iff.mp (hcl_sub_ball1 x.property))⟩
  have hι_cont : Continuous ι := continuous_subtypeVal.subtype_mk _
  have : CompactSpace (Metric.closedBall (0 : ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  let K : Set (unitBallOpens ℂ) := Set.range ι
  have hK_cpt : IsCompact K := isCompact_range hι_cont
  have hK_mem : ∀ ζ (hζ : ζ ∈ Metric.closedBall (0 : ℂ) r),
      (⟨ζ, mem_unitBallOpens.mpr (mem_ball_zero_iff.mp (hcl_sub_ball1 hζ))⟩ :
        unitBallOpens ℂ) ∈ K :=
    fun ζ hζ ↦ ⟨⟨ζ, hζ⟩, rfl⟩
  have hev_src : ∀ᶠ k in atTop, MapsTo (f (ψ k)) (Metric.closedBall (0 : ℂ) r) e.source := by
    have hev := ContinuousMap.tendsto_nhds_compactOpen.mp htend K hK_cpt e.source e.open_source
      (by rintro _ ⟨⟨ζ, hζ⟩, rfl⟩; exact hg_maps_cl hζ)
    exact hev.mono fun k hk ζ hζ ↦ hk (hK_mem ζ hζ)
  have hunif : TendstoUniformlyOn (fun k ζ ↦ e (f (ψ k) ζ)) (fun ζ ↦ e (g ζ)) atTop
      (Metric.closedBall (0 : ℂ) r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hloc : ∀ z : K, ∃ ρ > 0, ∀ w ∈ K ∩ Metric.closedBall z.val ρ,
        g w.val ∈ e.source ∩ e ⁻¹' Metric.ball (e (g z.val.val)) (ε / 2) := fun z ↦ by
      rcases z with ⟨z, ⟨⟨ζ, hζ⟩, rfl⟩⟩
      have hVz : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e (g ζ)) (ε / 2)) :=
        e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
      have hz_mem : (fun w : unitBallOpens ℂ ↦ g w.val) (ι ⟨ζ, hζ⟩) ∈
          e.source ∩ e ⁻¹' Metric.ball (e (g ζ)) (ε / 2) :=
        ⟨hg_maps_cl hζ, mem_ball_self (half_pos hε)⟩
      obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.mem_nhds_iff.mp
        (hcont_g.continuousAt.preimage_mem_nhds (hVz.mem_nhds hz_mem))
      exact ⟨ρ₀ / 2, half_pos hρ₀, fun w hw ↦
        hball₀ (closedBall_subset_ball (half_lt_self hρ₀) hw.2)⟩
    choose ρ hρ_pos hρ_maps using hloc
    obtain ⟨s, hs_cov⟩ := hK_cpt.elim_finite_subcover (fun z : K ↦ Metric.ball z.val (ρ z))
      (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hρ_pos ⟨z, hz⟩)⟩)
    have hev_all : ∀ᶠ k in atTop, ∀ z ∈ s,
        MapsTo (fun w : unitBallOpens ℂ ↦ f (ψ k) w.val) (K ∩ Metric.closedBall z.val (ρ z))
          (e.source ∩ e ⁻¹' Metric.ball (e (g z.val.val)) (ε / 2)) := by
      rw [Finset.eventually_all]
      intro z _
      have hWz : IsCompact (K ∩ Metric.closedBall z.val (ρ z)) :=
        hK_cpt.inter_right isClosed_closedBall
      have hVz : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e (g z.val.val)) (ε / 2)) :=
        e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
      exact ContinuousMap.tendsto_nhds_compactOpen.mp htend _ hWz _ hVz (hρ_maps z)
    refine hev_all.mono fun k hk ζ hζ ↦ ?_
    let w : unitBallOpens ℂ :=
      ⟨ζ, mem_unitBallOpens.mpr (mem_ball_zero_iff.mp (hcl_sub_ball1 hζ))⟩
    have hwK : w ∈ K := ⟨⟨ζ, hζ⟩, rfl⟩
    obtain ⟨z, hzs, hw_ball⟩ := mem_iUnion₂.mp (hs_cov hwK)
    have hwW : w ∈ K ∩ Metric.closedBall z.val (ρ z) := ⟨hwK, ball_subset_closedBall hw_ball⟩
    have hgw := mem_ball'.mp ((hρ_maps z w hwW).2)
    have hfw := mem_ball'.mp ((hk z hzs hwW).2)
    have hd := (dist_triangle_left (e (g ζ)) (e (f (ψ k) ζ)) (e (g z.val.val))).trans_lt
      (add_lt_add hgw hfw)
    simpa only [add_halves] using hd
  have hchart_md : ∀ {h : ℂ → M}, h ∈ holomorphicDiscs E M →
      MapsTo h (Metric.ball (0 : ℂ) r) e.source →
      DifferentiableOn ℂ (e ∘ h) (Metric.ball (0 : ℂ) r) := fun {h} hh hmaps ζ hζ ↦ by
    have hh_at : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) h ζ :=
      (mem_holomorphicDiscs_iff.mp hh).mdifferentiableAt
        (isOpen_ball.mem_nhds (ball_subset_closedBall.trans hcl_sub_ball1 hζ))
    have he_at : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e (h ζ) :=
      ((contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := p)).mdifferentiableOn
        one_ne_zero).mdifferentiableAt (e.open_source.mem_nhds (hmaps hζ))
    exact (mdifferentiableAt_iff_differentiableAt.mp (he_at.comp ζ hh_at)).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ (e ∘ g) (Metric.ball (0 : ℂ) r) :=
    hchart_md hg (hg_maps_cl.mono_left ball_subset_closedBall)
  refine ⟨ψ, g, hψ, hg, hg0, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hε' : 0 < ε * r / 4 := by positivity
  filter_upwards [hev_src, Metric.tendstoUniformlyOn_iff.mp hunif (ε * r / 4) hε'] with
    k hk_s hk_u
  have hfk_diff : DifferentiableOn ℂ (e ∘ f (ψ k)) (Metric.ball (0 : ℂ) r) :=
    hchart_md (hf (ψ k)) (hk_s.mono_left ball_subset_closedBall)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr_pos
  have hd_fk := hfk_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)
  have hd_g := hg_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)
  have hest := norm_fderiv_le_of_forall_mem_ball_norm_le (hfk_diff.sub hg_diff) hr_pos
    fun ζ hζ ↦ by
      simpa [dist_eq_norm, norm_sub_rev] using (hk_u ζ (ball_subset_closedBall hζ)).le
  rw [fderiv_sub hd_fk hd_g] at hest
  have hfk0_md := (mem_holomorphicDiscs_iff.mp (hf (ψ k))).mdifferentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hg0_md := (mem_holomorphicDiscs_iff.mp hg).mdifferentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  rw [tangentSpaceCastModel_holomorphicDiscDeriv hfk0_md,
    tangentSpaceCastModel_holomorphicDiscDeriv hg0_md, hf0 (ψ k), hg0, dist_eq_norm,
    ← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv, ← sub_apply]
  calc ‖(fderiv ℂ (e ∘ f (ψ k)) 0 - fderiv ℂ (e ∘ g) 0) 1‖
      ≤ ‖fderiv ℂ (e ∘ f (ψ k)) 0 - fderiv ℂ (e ∘ g) 0‖ * ‖(1 : ℂ)‖ :=
        ContinuousLinearMap.le_opNorm _ 1
    _ ≤ (2 * (ε * r / 4) / r) * 1 := by rw [norm_one]; gcongr
    _ = ε / 2 := by field_simp [hr_pos.ne']; ring
    _ < ε := half_lt_self hε

/-- **Attainment of extremal Kobayashi–Royden discs on taut manifolds**: if `M` is a taut
Hausdorff complex `C^1` manifold and `kobayashiRoyden E M p X = 1`, there exists
`g ∈ holomorphicDiscs E M` with `g 0 = p` and `g'(0) = X`. -/
theorem exists_kobayashiRoyden_extremal_disc_of_isTautManifold [T2Space M]
    [IsManifold 𝓘(ℂ, E) 1 M] (htaut : IsTautManifold E M) {p : M} {X : TangentSpace 𝓘(ℂ, E) p}
    (hκ : kobayashiRoyden E M p X = 1) :
    ∃ g ∈ holomorphicDiscs E M, ∃ hg0 : g 0 = p,
      (hg0 ▸ holomorphicDiscDeriv E M g : TangentSpace 𝓘(ℂ, E) p) = X := by
  have hseq : ∀ n : ℕ, ∃ (f : ℂ → M) (r : ℝ), f ∈ holomorphicDiscs E M ∧ f 0 = p ∧
      (r : ℂ) • tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) =
        tangentSpaceCastModel 𝓘(ℂ, E) p X ∧ 1 ≤ r ∧ r < 1 + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : kobayashiRoyden E M p X < 1 + 1 / ((n : ℝ) + 1) := by
      rw [hκ]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨f, α, hf, hp, hα, rfl⟩, hα_lt⟩ :=
      exists_lt_of_csInf_lt (kobayashiRoyden_set_nonempty p X) (by rwa [← kobayashiRoyden_def])
    have h1_le : 1 ≤ ‖α‖ := hκ ▸ kobayashiRoyden_le hf hp hα
    have hα_ne : α ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h1_le)
    let u : ℂ := α / (‖α‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, _root_.Complex.norm_real, Real.norm_of_nonneg (norm_nonneg α),
        div_self (norm_ne_zero_iff.mpr hα_ne)]
    let f' : ℂ → M := fun ζ ↦ f (u * ζ)
    have hf'_disc : f' ∈ holomorphicDiscs E M :=
      precomp_mem_holomorphicDiscs hf
        ((differentiable_const u).mul differentiable_id).differentiableOn
        fun ζ hζ ↦ by rw [mem_ball_zero_iff] at hζ ⊢; rwa [norm_mul, hu_norm, one_mul]
    have hf'0 : f' 0 = p := by simp [f', hp]
    have hf0_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f 0 :=
      (mem_holomorphicDiscs_iff.mp hf).mdifferentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hf'0_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f' 0 :=
      (mem_holomorphicDiscs_iff.mp hf'_disc).mdifferentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hderiv_mul : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
    have hderiv_f' : tangentSpaceCastModel 𝓘(ℂ, E) (f' 0) (holomorphicDiscDeriv E M f') =
        u • tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) := by
      rw [tangentSpaceCastModel_holomorphicDiscDeriv hf'0_md,
        tangentSpaceCastModel_holomorphicDiscDeriv hf0_md, show f' 0 = f 0 by simp [f']]
      have hd_ef : DifferentiableAt ℂ (chartAt E (f 0) ∘ f) (u * 0) := by
        rw [mul_zero]; exact hf0_md.differentiableAt_chartAt_comp
      have hchain := (hd_ef.hasFDerivAt.comp_hasDerivAt 0 hderiv_mul).deriv
      rw [show (chartAt E (f 0) ∘ f') = ((chartAt E (f 0) ∘ f) ∘ fun ζ ↦ u * ζ) from rfl,
        hchain]
      change (fderiv ℂ (chartAt E (f 0) ∘ f) (u * 0)) u = u • deriv (chartAt E (f 0) ∘ f) 0
      rw [mul_zero, ← fderiv_apply_one_eq_deriv, show u = u • (1 : ℂ) by simp, map_smul,
        smul_eq_mul, mul_one]
    refine ⟨f', ‖α‖, hf'_disc, hf'0, ?_, h1_le, hα_lt⟩
    rw [hderiv_f', smul_smul,
      show (‖α‖ : ℂ) * u = α from mul_div_cancel₀ α (_root_.Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr hα_ne)), hα]
  choose f r hf hf0 hr_eq hr_ge hr_lt using hseq
  obtain ⟨ψ, g, hψ, hg, hg0, hderiv_lim⟩ :=
    exists_subseq_deriv_tendsto_of_isTautManifold htaut hf hf0
  have hr_lim : Tendsto (fun k ↦ (r (ψ k) : ℂ)) atTop (𝓝 1) := by
    have hreal : Tendsto (fun k ↦ r (ψ k)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun k ↦ hr_ge (ψ k)) (fun k ↦ (hr_lt (ψ k)).le)
      have htop : Tendsto (fun k : ℕ ↦ (ψ k : ℝ) + 1) atTop atTop := tendsto_atTop_mono
        (fun k : ℕ ↦ (by exact_mod_cast Nat.add_le_add_right (hψ.id_le k) 1 : (k : ℝ) + 1 ≤ _))
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop)
    exact (_root_.Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun _ ↦ rfl
  have hprod := hr_lim.smul hderiv_lim
  simp_rw [hr_eq, one_smul] at hprod
  have heq : tangentSpaceCastModel 𝓘(ℂ, E) (g 0) (holomorphicDiscDeriv E M g) =
      tangentSpaceCastModel 𝓘(ℂ, E) p X :=
    tendsto_nhds_unique hprod tendsto_const_nhds
  refine ⟨g, hg, hg0, ?_⟩
  subst hg0
  exact (tangentSpaceCastModel 𝓘(ℂ, E) (g 0)).injective heq

/-- **Attainment of extremal Kobayashi–Royden discs on Lempert manifolds**. -/
theorem exists_kobayashiRoyden_extremal_disc [T2Space M] [IsManifold 𝓘(ℂ, E) 1 M]
    (hM : IsLempertManifold E M) {p : M} {X : TangentSpace 𝓘(ℂ, E) p}
    (hκ : kobayashiRoyden E M p X = 1) :
    ∃ g ∈ holomorphicDiscs E M, ∃ hg0 : g 0 = p,
      (hg0 ▸ holomorphicDiscDeriv E M g : TangentSpace 𝓘(ℂ, E) p) = X :=
  exists_kobayashiRoyden_extremal_disc_of_isTautManifold (isLempertManifold_iff.mp hM).1 hκ

/-- On a taut Hausdorff complex `C^1` manifold, `kobayashiRoyden E M p X = 0 ↔ X = 0`. -/
theorem kobayashiRoyden_eq_zero_iff_of_isTautManifold [T2Space M] [IsManifold 𝓘(ℂ, E) 1 M]
    (htaut : IsTautManifold E M) {p : M} {X : TangentSpace 𝓘(ℂ, E) p} :
    kobayashiRoyden E M p X = 0 ↔ X = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hX ↦ by subst hX; exact kobayashiRoyden_zero_vec p⟩
  by_contra hX_ne
  let u : E := tangentSpaceCastModel 𝓘(ℂ, E) p X
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun hu ↦ hX_ne
    ((tangentSpaceCastModel 𝓘(ℂ, E) p).injective (by simpa [u] using hu))
  have hseq : ∀ n : ℕ, ∃ (f : ℂ → M) (α : ℂ), f ∈ holomorphicDiscs E M ∧ f 0 = p ∧
      α • tangentSpaceCastModel 𝓘(ℂ, E) (f 0) (holomorphicDiscDeriv E M f) = u ∧
      ‖α‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : kobayashiRoyden E M p X < 1 / ((n : ℝ) + 1) := by rw [h0]; positivity
    obtain ⟨_, ⟨f, α, hf, hp, hα, rfl⟩, hα_lt⟩ :=
      exists_lt_of_csInf_lt (kobayashiRoyden_set_nonempty p X) (by rwa [← kobayashiRoyden_def])
    exact ⟨f, α, hf, hp, hα, hα_lt⟩
  choose f α hf hf0 hα_eq hα_lt using hseq
  obtain ⟨ψ, g, hψ, -, -, hderiv_lim⟩ :=
    exists_subseq_deriv_tendsto_of_isTautManifold htaut hf hf0
  have hα_zero : Tendsto (fun k ↦ α (ψ k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hα_lt (ψ k)).le) ?_)
    have htop : Tendsto (fun k : ℕ ↦ (ψ k : ℝ) + 1) atTop atTop := tendsto_atTop_mono
      (fun k : ℕ ↦ (by exact_mod_cast Nat.add_le_add_right (hψ.id_le k) 1 : (k : ℝ) + 1 ≤ _))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop
  have hprod := hα_zero.smul hderiv_lim
  simp_rw [hα_eq, zero_smul] at hprod
  have hu0 : u = 0 := tendsto_nhds_unique tendsto_const_nhds hprod
  exact hu_pos.ne' (by simp [hu0])

/-- On a Hausdorff Lempert manifold, `kobayashiRoyden E M p X = 0 ↔ X = 0`. -/
theorem kobayashiRoyden_eq_zero_iff [T2Space M] [IsManifold 𝓘(ℂ, E) 1 M]
    (hM : IsLempertManifold E M) {p : M} {X : TangentSpace 𝓘(ℂ, E) p} :
    kobayashiRoyden E M p X = 0 ↔ X = 0 :=
  kobayashiRoyden_eq_zero_iff_of_isTautManifold (isLempertManifold_iff.mp hM).1

/-- On a Lempert manifold, `kobayashiRoyden E M p` is subadditive in the tangent vector. -/
theorem kobayashiRoyden_add_le [IsManifold 𝓘(ℂ, E) 1 M] (hM : IsLempertManifold E M) (p : M)
    (X Y : TangentSpace 𝓘(ℂ, E) p) :
    kobayashiRoyden E M p (X + Y) ≤ kobayashiRoyden E M p X + kobayashiRoyden E M p Y := by
  have hEq := (isLempertManifold_iff.mp hM).2.2 p
  rw [hEq (X + Y), hEq X, hEq Y]
  exact caratheodoryReiffen_add_le p X Y

/-- On a Lempert manifold, `kobayashiRoyden E M p` is continuous on `TangentSpace 𝓘(ℂ, E) p`. -/
theorem continuous_kobayashiRoyden [IsManifold 𝓘(ℂ, E) 1 M] (hM : IsLempertManifold E M)
    (p : M) : Continuous (kobayashiRoyden E M p) := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (chartAt E p).open_target (chartAt E p p)
    ((chartAt E p).map_source (mem_chart_source E p))
  have hub : ∀ Z : TangentSpace 𝓘(ℂ, E) p,
      kobayashiRoyden E M p Z ≤ (2 / R) * ‖tangentSpaceCastModel 𝓘(ℂ, E) p Z‖ := fun Z ↦ by
    obtain ⟨f, α, hf, hp, hα, hnorm⟩ := exists_chart_disc_kobayashiRoyden p hR hball Z
    exact hnorm ▸ kobayashiRoyden_le hf hp hα
  have hlip : LipschitzWith ⟨2 / R, by positivity⟩
      (fun u : E ↦ kobayashiRoyden E M p ((tangentSpaceCastModel 𝓘(ℂ, E) p).symm u)) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have hdiff : ∀ a b : E,
        kobayashiRoyden E M p ((tangentSpaceCastModel 𝓘(ℂ, E) p).symm a) -
          kobayashiRoyden E M p ((tangentSpaceCastModel 𝓘(ℂ, E) p).symm b) ≤
          (2 / R) * ‖a - b‖ := fun a b ↦ by
      let X := (tangentSpaceCastModel 𝓘(ℂ, E) p).symm a
      let Y := (tangentSpaceCastModel 𝓘(ℂ, E) p).symm b
      have ha := kobayashiRoyden_add_le hM p Y (X - Y)
      rw [add_sub_cancel] at ha
      have hu := hub (X - Y)
      rw [show tangentSpaceCastModel 𝓘(ℂ, E) p (X - Y) = a - b by simp [X, Y]] at hu
      linarith
    rw [Real.dist_eq, abs_le, dist_eq_norm]
    exact ⟨by change -((2 / R) * ‖u - v‖) ≤ _
              have := hdiff v u; rw [norm_sub_rev] at this; linarith, hdiff u v⟩
  have hcomp : kobayashiRoyden E M p =
      (fun u : E ↦ kobayashiRoyden E M p ((tangentSpaceCastModel 𝓘(ℂ, E) p).symm u)) ∘
        tangentSpaceCastModel 𝓘(ℂ, E) p := by
    ext X; simp
  rw [hcomp]
  exact hlip.continuous.comp (tangentSpaceCastModel 𝓘(ℂ, E) p).continuous

/-- **Coercivity of `kobayashiRoyden` on finite-dimensional Hausdorff Lempert manifolds**:
there exists `c > 0` such that `c * ‖tangentSpaceCastModel 𝓘(ℂ, E) p X‖ ≤ kobayashiRoyden E M p X`
for all `X : TangentSpace 𝓘(ℂ, E) p`. -/
theorem exists_pos_mul_norm_le_kobayashiRoyden [FiniteDimensional ℂ E] [T2Space M]
    [IsManifold 𝓘(ℂ, E) 1 M] (hM : IsLempertManifold E M) (p : M) :
    ∃ c > 0, ∀ X : TangentSpace 𝓘(ℂ, E) p,
      c * ‖tangentSpaceCastModel 𝓘(ℂ, E) p X‖ ≤ kobayashiRoyden E M p X := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  by_cases hne : (Metric.sphere (0 : E) 1).Nonempty
  · let g : E → ℝ := fun u ↦ kobayashiRoyden E M p ((tangentSpaceCastModel 𝓘(ℂ, E) p).symm u)
    have hg_cont : Continuous g :=
      (continuous_kobayashiRoyden hM p).comp (tangentSpaceCastModel 𝓘(ℂ, E) p).symm.continuous
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
      hg_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
    have hu₀_ne : (tangentSpaceCastModel 𝓘(ℂ, E) p).symm u₀ ≠ 0 := fun h0 ↦ by
      have : u₀ = 0 := by simpa using congrArg (tangentSpaceCastModel 𝓘(ℂ, E) p) h0
      simp [this] at hu₀_norm
    have hc_pos : 0 < g u₀ := (kobayashiRoyden_nonneg p _).lt_of_ne'
      (mt (kobayashiRoyden_eq_zero_iff hM).mp hu₀_ne)
    refine ⟨g u₀, hc_pos, fun X ↦ ?_⟩
    set u := tangentSpaceCastModel 𝓘(ℂ, E) p X
    by_cases hu : u = 0
    · rw [hu, norm_zero, mul_zero]; exact kobayashiRoyden_nonneg p X
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let w : E := ((‖u‖⁻¹ : ℝ) : ℂ) • u
      have hw_mem : w ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, _root_.Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hmin : g u₀ ≤ g w := hu₀_min hw_mem
      have hgw : g w = ‖u‖⁻¹ * kobayashiRoyden E M p X := by
        dsimp only [g, w]
        rw [map_smul, kobayashiRoyden_smul, ContinuousLinearEquiv.symm_apply_apply,
          _root_.Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
      rw [hgw, le_inv_mul_iff₀' hu_pos] at hmin
      simpa only [mul_comm] using hmin
  · refine ⟨1, zero_lt_one, fun X ↦ ?_⟩
    set u := tangentSpaceCastModel 𝓘(ℂ, E) p X
    have hu0 : u = 0 := by
      by_contra hu_ne
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      exact hne ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, _root_.Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']⟩
    rw [hu0, norm_zero, mul_zero]
    exact kobayashiRoyden_nonneg p X

/-- The origin `0` belongs to `kobayashiIndicatrix E M p`. -/
theorem zero_mem_kobayashiIndicatrix (p : M) :
    (0 : TangentSpace 𝓘(ℂ, E) p) ∈ kobayashiIndicatrix E M p := by
  simp

/-- On a Lempert manifold, `kobayashiIndicatrix E M p` is open. -/
theorem isOpen_kobayashiIndicatrix [IsManifold 𝓘(ℂ, E) 1 M] (hM : IsLempertManifold E M)
    (p : M) : IsOpen (kobayashiIndicatrix E M p) := by
  rw [kobayashiIndicatrix_def]
  exact isOpen_Iio.preimage (continuous_kobayashiRoyden hM p)

/-- On a `C^1` complex manifold, `kobayashiIndicatrix E M p` is balanced over `ℂ`. -/
theorem balanced_kobayashiIndicatrix [IsManifold 𝓘(ℂ, E) 1 M] (p : M) :
    Balanced ℂ (kobayashiIndicatrix E M p) := fun a ha y hy ↦ by
  rcases hy with ⟨X, hX, rfl⟩
  rw [mem_kobayashiIndicatrix_iff] at hX ⊢
  rw [kobayashiRoyden_smul]
  exact (mul_le_of_le_one_left (kobayashiRoyden_nonneg p X) ha).trans_lt hX

/-- On a Lempert manifold, `kobayashiIndicatrix E M p` is convex over `ℝ`. -/
theorem convex_kobayashiIndicatrix [IsManifold 𝓘(ℂ, E) 1 M] (hM : IsLempertManifold E M)
    (p : M) : Convex ℝ (kobayashiIndicatrix E M p) := fun X hX Y hY a b ha hb hab ↦ by
  rw [mem_kobayashiIndicatrix_iff] at hX hY ⊢
  have hsmul : ∀ (t : ℝ) (Z : TangentSpace 𝓘(ℂ, E) p),
      0 ≤ t → kobayashiRoyden E M p (t • Z) = t * kobayashiRoyden E M p Z := fun t Z ht ↦ by
    rw [← _root_.Complex.coe_smul, kobayashiRoyden_smul, _root_.Complex.norm_real,
      Real.norm_of_nonneg ht]
  calc kobayashiRoyden E M p (a • X + b • Y)
      ≤ kobayashiRoyden E M p (a • X) + kobayashiRoyden E M p (b • Y) :=
        kobayashiRoyden_add_le hM p _ _
    _ = a * kobayashiRoyden E M p X + b * kobayashiRoyden E M p Y := by
        rw [hsmul a X ha, hsmul b Y hb]
    _ < a * 1 + b * 1 := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simp [hY]
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hX ha_pos)
            (mul_le_mul_of_nonneg_left hY.le hb)
    _ = 1 := by linarith

/-- On a finite-dimensional Hausdorff Lempert manifold, the model-space image of
`kobayashiIndicatrix E M p` is metric-bounded (`Bornology.IsBounded`), and `kobayashiIndicatrix`
itself is von Neumann bounded over `ℂ` and `ℝ`. -/
theorem isBounded_image_kobayashiIndicatrix [FiniteDimensional ℂ E] [T2Space M]
    [IsManifold 𝓘(ℂ, E) 1 M] (hM : IsLempertManifold E M) (p : M) :
    Bornology.IsBounded (tangentSpaceCastModel 𝓘(ℂ, E) p '' kobayashiIndicatrix E M p) ∧
      Bornology.IsVonNBounded ℂ (kobayashiIndicatrix E M p) ∧
      Bornology.IsVonNBounded ℝ (kobayashiIndicatrix E M p) := by
  obtain ⟨c, hc, hcoer⟩ := exists_pos_mul_norm_le_kobayashiRoyden hM p
  have hsub : tangentSpaceCastModel 𝓘(ℂ, E) p '' kobayashiIndicatrix E M p ⊆
      Metric.ball (0 : E) (1 / c) := by
    rintro _ ⟨X, hX, rfl⟩
    rw [mem_ball_zero_iff, lt_div_iff₀' hc]
    exact (hcoer X).trans_lt (mem_kobayashiIndicatrix_iff.mp hX)
  have hbdd : Bornology.IsBounded
      (tangentSpaceCastModel 𝓘(ℂ, E) p '' kobayashiIndicatrix E M p) :=
    isBounded_ball.subset hsub
  have hvonC_img : Bornology.IsVonNBounded ℂ
      (tangentSpaceCastModel 𝓘(ℂ, E) p '' kobayashiIndicatrix E M p) :=
    NormedSpace.isVonNBounded_iff ℂ |>.mpr hbdd
  have hvonR_img : Bornology.IsVonNBounded ℝ
      (tangentSpaceCastModel 𝓘(ℂ, E) p '' kobayashiIndicatrix E M p) :=
    NormedSpace.isVonNBounded_iff ℝ |>.mpr hbdd
  have himg_eq : (tangentSpaceCastModel 𝓘(ℂ, E) p).symm ''
      (tangentSpaceCastModel 𝓘(ℂ, E) p '' kobayashiIndicatrix E M p) =
      kobayashiIndicatrix E M p := by
    ext X; simp
  refine ⟨hbdd, ?_, ?_⟩
  · rw [← himg_eq]
    exact hvonC_img.image
      ((tangentSpaceCastModel 𝓘(ℂ, E) p).symm : E →L[ℂ] TangentSpace 𝓘(ℂ, E) p)
  · rw [← himg_eq]
    exact hvonR_img.image
      (((tangentSpaceCastModel 𝓘(ℂ, E) p).symm : E →L[ℂ] TangentSpace 𝓘(ℂ, E) p).restrictScalars
        ℝ)

/-- **Minkowski gauge identity on Lempert manifolds**: `gauge (kobayashiIndicatrix E M p) X`
equals `kobayashiRoyden E M p X`. -/
theorem gauge_kobayashiIndicatrix [IsManifold 𝓘(ℂ, E) 1 M] (hM : IsLempertManifold E M) (p : M)
    (X : TangentSpace 𝓘(ℂ, E) p) :
    gauge (kobayashiIndicatrix E M p) X = kobayashiRoyden E M p X := by
  let q : Seminorm ℂ (TangentSpace 𝓘(ℂ, E) p) :=
    Seminorm.of (kobayashiRoyden E M p) (kobayashiRoyden_add_le hM p) (kobayashiRoyden_smul p)
  have hball : (q.restrictScalars ℝ).ball 0 1 = kobayashiIndicatrix E M p := by
    ext Y
    rw [Seminorm.mem_ball_zero, Seminorm.coe_restrictScalars, mem_kobayashiIndicatrix_iff]
    rfl
  rw [← hball]
  exact congrFun (Seminorm.gauge_ball (q.restrictScalars ℝ)) X

/-- **Closure of `kobayashiIndicatrix` on Lempert manifolds**:
`closure (kobayashiIndicatrix E M p) = {X | kobayashiRoyden E M p X ≤ 1}`. -/
theorem closure_kobayashiIndicatrix [IsManifold 𝓘(ℂ, E) 1 M] (hM : IsLempertManifold E M)
    (p : M) : closure (kobayashiIndicatrix E M p) = {X | kobayashiRoyden E M p X ≤ 1} := by
  let cast : TangentSpace 𝓘(ℂ, E) p ≃L[ℂ] E := tangentSpaceCastModel 𝓘(ℂ, E) p
  let sE : Set E := cast '' kobayashiIndicatrix E M p
  have hsE_open : IsOpen sE := cast.toHomeomorph.isOpenMap _ (isOpen_kobayashiIndicatrix hM p)
  have hsE_conv : Convex ℝ sE :=
    (convex_kobayashiIndicatrix hM p).linear_image
      ((cast : TangentSpace 𝓘(ℂ, E) p →L[ℂ] E).toLinearMap.restrictScalars ℝ)
  have hsE0 : sE ∈ 𝓝 (0 : E) := hsE_open.mem_nhds ⟨0, zero_mem_kobayashiIndicatrix p, map_zero _⟩
  have hcl_img : cast.toHomeomorph '' closure (kobayashiIndicatrix E M p) = closure sE :=
    cast.toHomeomorph.image_closure (kobayashiIndicatrix E M p)
  ext X
  have hmem : X ∈ closure (kobayashiIndicatrix E M p) ↔ cast X ∈ closure sE := by
    rw [← hcl_img]
    exact cast.toHomeomorph.injective.mem_set_image.symm
  rw [hmem, ← gauge_le_one_iff_mem_closure hsE_conv hsE0]
  have hgauge : gauge sE (cast X) = kobayashiRoyden E M p X := by
    rw [← gauge_kobayashiIndicatrix hM p X]
    simp only [gauge, sE]
    congr 1; ext r
    refine and_congr_right fun hr ↦ ?_
    constructor
    · rintro ⟨u, ⟨Y, hY, rfl⟩, hu⟩
      refine ⟨Y, hY, cast.injective ?_⟩
      simpa only [← _root_.Complex.coe_smul, map_smul] using hu
    · rintro ⟨Y, hY, hYX⟩
      refine ⟨cast Y, ⟨Y, hY, rfl⟩, ?_⟩
      simpa only [← _root_.Complex.coe_smul, map_smul] using congrArg cast hYX
  rw [hgauge, Set.mem_ofPred_eq]

/-- **Frontier of `kobayashiIndicatrix` on Lempert manifolds**:
`frontier (kobayashiIndicatrix E M p) = {X | kobayashiRoyden E M p X = 1}`. -/
theorem frontier_kobayashiIndicatrix [IsManifold 𝓘(ℂ, E) 1 M] (hM : IsLempertManifold E M)
    (p : M) :
    frontier (kobayashiIndicatrix E M p) = {X | kobayashiRoyden E M p X = 1} := by
  ext X
  rw [frontier_eq_closure_inter_closure,
    (isOpen_kobayashiIndicatrix hM p).isClosed_compl.closure_eq, mem_inter_iff,
    closure_kobayashiIndicatrix hM p, mem_compl_iff, mem_kobayashiIndicatrix_iff,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, eq_iff_le_not_lt, not_lt]

end TautAndLempertProperties

/-! ### 3. Montel tautness criterion for bounded open subsets -/

section BoundedOpensTautness

/-- Tautness criterion for bounded open subsets `U : Opens E` of finite-dimensional complex normed
spaces whose boundary satisfies a holomorphic dichotomy on `Metric.ball (0 : ℂ) 1`. -/
theorem isTautManifold_of_bounded_opens {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (U : Opens E)
    (hbdd : Bornology.IsBounded (U : Set E)) (h0 : (0 : E) ∈ U)
    (hmax : ∀ g : ℂ → E, DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ∈ closure (U : Set E)) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ∈ (U : Set E)) ∨
        ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ∉ (U : Set E)) :
    IsTautManifold E U := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  rw [isTautManifold_iff]
  intro f hf
  by_cases hdiv : ∀ (K : Set (unitBallOpens ℂ)) (L : Set U), IsCompact K → IsCompact L →
      ∀ᶠ n in atTop, Disjoint (Set.image (fun z : unitBallOpens ℂ ↦ f n z.val) K) L
  · exact Or.inl hdiv
  · refine Or.inr ?_
    push Not at hdiv
    rcases hdiv with ⟨K₀, L₀, hK₀, hL₀, hfreq⟩
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    let F : ℕ → ℂ → E := fun n z ↦ (f n z : E)
    have hF_holo : ∀ n, DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) 1) := fun n z hz ↦ by
      have hfn := (mem_holomorphicDiscs_iff.mp (hf n)).mdifferentiableAt (isOpen_ball.mem_nhds hz)
      have hv := ((contMDiff_subtypeVal (U := U)).mdifferentiable one_ne_zero (f n z)).comp z hfn
      exact (mdifferentiableAt_iff_differentiableAt.mp hv).differentiableWithinAt
    obtain ⟨α, hα, hhit⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hFα_lbdd : IsLocallyBoundedOn (fun m ↦ F (α m)) (Metric.ball (0 : ℂ) 1) :=
      isLocallyBoundedOn_of_forall_norm_le (C := max R 0) fun m z _ ↦
        (mem_closedBall_zero_iff.mp (hR (f (α m) z).property)).trans (le_max_left R 0)
    obtain ⟨β, gE, hβ, hgE_holo, hgE_lu⟩ := montel isOpen_ball (fun m ↦ hF_holo (α m)) hFα_lbdd
    have hgE_unif : ∀ K ⊆ Metric.ball (0 : ℂ) 1, IsCompact K →
        TendstoUniformlyOn (fun k ↦ F (α (β k))) gE atTop K := fun K hKb hK ↦
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hgE_lu.mono hKb)
    have hgE_cl : ∀ z ∈ Metric.ball (0 : ℂ) 1, gE z ∈ closure (U : Set E) := fun z hz ↦
      mem_closure_of_tendsto (hgE_lu.tendsto_at hz) (Eventually.of_forall fun k ↦ (f _ z).property)
    have hex_in_U : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, gE z₀ ∈ (U : Set E) := by
      have hhit_β : ∀ k, ∃ z ∈ K₀, f (α (β k)) z.val ∈ L₀ := fun k ↦ by
        obtain ⟨y, ⟨z, hzK, rfl⟩, hyL⟩ := Set.not_disjoint_iff.mp (hhit (β k))
        exact ⟨z, hzK, hyL⟩
      choose zk hzk_K hzk_L using hhit_β
      obtain ⟨z_lim, -, γ, hγ, hz_tend⟩ := hK₀.tendsto_subseq hzk_K
      obtain ⟨w_lim, -, δ, hδ, hw_tend⟩ := hL₀.tendsto_subseq fun j ↦ hzk_L (γ j)
      have hK₀_sub :
          Set.image (Subtype.val : unitBallOpens ℂ → ℂ) K₀ ⊆ Metric.ball (0 : ℂ) 1 := by
        rintro _ ⟨w, -, rfl⟩; exact mem_ball_zero_iff.mpr (mem_unitBallOpens.mp w.property)
      have hunif_K₀ := hgE_unif _ hK₀_sub (hK₀.image continuous_subtypeVal)
      have hz_b : z_lim.val ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (mem_unitBallOpens.mp z_lim.property)
      have hlim_gE : Tendsto (fun j ↦ F (α (β (γ (δ j)))) (zk (γ (δ j))).val) atTop
          (𝓝 (gE z_lim.val)) := by
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        have hgE_cont : ContinuousAt gE z_lim.val :=
          (hgE_holo.differentiableAt (isOpen_ball.mem_nhds hz_b)).continuousAt
        have hz_sub_tend : Tendsto (fun j ↦ (zk (γ (δ j))).val) atTop (𝓝 z_lim.val) :=
          continuous_subtypeVal.continuousAt.tendsto.comp (hz_tend.comp hδ.tendsto_atTop)
        have hev1 := hz_sub_tend.eventually
          (Metric.tendsto_nhds.mp hgE_cont (ε / 2) (half_pos hε))
        have hev2 := (hγ.comp hδ).tendsto_atTop.eventually
          (Metric.tendstoUniformlyOn_iff.mp hunif_K₀ (ε / 2) (half_pos hε))
        filter_upwards [hev1, hev2] with j hj1 hj2
        have hd2 : dist (F (α (β (γ (δ j)))) (zk (γ (δ j))).val) (gE (zk (γ (δ j))).val) <
            ε / 2 := by
          rw [dist_comm]; exact hj2 (zk (γ (δ j))).val ⟨zk (γ (δ j)), hzk_K _, rfl⟩
        simpa only [add_halves] using
          (dist_triangle _ (gE (zk (γ (δ j))).val) (gE z_lim.val)).trans_lt (add_lt_add hd2 hj1)
      have hw_E : Tendsto (fun j ↦ F (α (β (γ (δ j)))) (zk (γ (δ j))).val) atTop
          (𝓝 (w_lim : E)) := continuous_subtypeVal.continuousAt.tendsto.comp hw_tend
      exact ⟨z_lim.val, hz_b, (tendsto_nhds_unique hlim_gE hw_E) ▸ w_lim.property⟩
    have hgE_in_U : ∀ z ∈ Metric.ball (0 : ℂ) 1, gE z ∈ (U : Set E) := by
      rcases hmax gE hgE_holo hgE_cl with hall | hnone
      · exact hall
      · obtain ⟨z₀, hz₀_b, hz₀_U⟩ := hex_in_U
        exact False.elim (hnone z₀ hz₀_b hz₀_U)
    obtain ⟨g, hg_disc, hg_val, -⟩ := exists_holomorphicDisc_lift_opens_deriv (U := U) ⟨0, h0⟩
      hgE_holo fun z hz ↦ hgE_in_U z (mem_ball_zero_iff.mpr hz)
    let ψ : ℕ → ℕ := α ∘ β
    refine ⟨ψ, g, fun k ↦ continuous_unitBallOpens_of_mem_holomorphicDiscs (hf (ψ k)),
      continuous_unitBallOpens_of_mem_holomorphicDiscs hg_disc, hα.comp hβ, hg_disc, ?_⟩
    rw [(ContinuousMap.isEmbedding_postcomp ⟨Subtype.val, continuous_subtypeVal⟩
      IsEmbedding.subtypeVal).tendsto_nhds_iff,
      ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    have hK_sub : Set.image (Subtype.val : unitBallOpens ℂ → ℂ) K ⊆ Metric.ball (0 : ℂ) 1 := by
      rintro _ ⟨w, -, rfl⟩; exact mem_ball_zero_iff.mpr (mem_unitBallOpens.mp w.property)
    have hunif := hgE_unif _ hK_sub (hK.image continuous_subtypeVal)
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    refine (hunif ε hε).mono fun k hk w hw ↦ ?_
    have hw_lt : ‖w.val‖ < 1 := mem_unitBallOpens.mp w.property
    simpa [Function.comp_apply, hg_val w.val hw_lt, F, ψ] using hk w.val ⟨w, hw, rfl⟩

end BoundedOpensTautness

end Complex
