module

public import PaperLib.Analysis.Complex.HyperbolicDomain.Basic
public import PaperLib.Analysis.Complex.HyperbolicDomain.DeckLimitSet
public import PaperLib.Analysis.Complex.UnitDisc.AutomorphismDynamics
public import PaperLib.Dynamics.Complex.ClassKClassification.RepellingDensity

import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
import PaperLib.Analysis.CoronaCauchyBeltrami.TransitiveAut
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Cardinality
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph

/-!
# Uniformization, Non-Identity, and Siegel Disks for Planar Class-$\mathbb{K}$ Domains

Develops the universal-covering uniformization infrastructure for planar Fatou components of
non-Möbius maps $f \in \mathbb{K}$:

1. **Hyperbolicity of twice-punctured planar domains**
   (`Complex.isHyperbolicDomain_of_omits_two`): Poincaré–Koebe uniformization combined with Little
   Picard's theorem shows every connected open $W \subseteq \mathbb{C}$ omitting two distinct
   points $a \ne b$ is a `Complex.IsHyperbolicDomain`.
2. **Non-identity of positive iterates** (`Dynamics.IsClassK.not_eventuallyEq_iterate_id`):
   uncountably many interior-disjoint parabolic arcs show $\Omega_k(E, f)$ is preconnected, so
   local agreement $f^{[k]} =_{\mathcal{F}} \mathrm{id}$ propagates across $\Omega_k(E, f)$,
   forces $\Omega_k(E, f)^c = \emptyset$ by Casorati–Weierstrass, and contradicts
   `not_isMobiusSphere_iterate`.
3. **Covering lifts, deck subgroups, and approximate identity sequences**
   (`Dynamics.localInverse_covering_ball`, `Dynamics.lift_biholomorph_to_unitDiscAut`,
   `Dynamics.mem_deckRange_iff`, `Dynamics.deckRange_conj_mem`,
   `Dynamics.deckRange_eq_one_of_fixed_and_discrete`, `Dynamics.exists_commuting_approx_seq`):
   holomorphic automorphisms of $\Omega$ lift to `TauCeti.unitDiscAut` normalizing the discrete
   torsion-free deck subgroup $H$, and any locally uniform identity approximation $F^{[m_j]} \to
   \mathrm{id}$ lifts to $h_j = d_j^{-1} e_F^{m_j}$ with $h_j(0) \to 0$, $h_j'(0) \to 1$, and
   eventual centralization of every $g \in H$.
4. **Trivial deck subgroup yields a Siegel disk** (`Dynamics.isSiegelDisk_of_trivial_deck`):
   when $H = \{1\}$, $p \colon \mathbb{D} \to \Omega$ is biholomorphic, $e_F$ is elliptic, and
   non-identity of positive iterates forces irrationality of the rotation angle.

## Main declarations

* `Complex.isHyperbolicDomain_of_omits_two`
* `Dynamics.IsClassK.not_eventuallyEq_iterate_id`
* `Dynamics.irrational_of_forall_pow_exp_two_pi_ne_one`
* `Dynamics.localInverse_covering_ball`
* `Dynamics.lift_biholomorph_to_unitDiscAut`
* `Dynamics.unitDiscAutFormula_deckToUnitDiscAut`
* `Dynamics.mem_deckRange_iff`
* `Dynamics.deckRange_conj_mem`
* `Dynamics.deckRange_eq_one_of_fixed_and_discrete`
* `Dynamics.exists_commuting_approx_seq`
* `Dynamics.isSiegelDisk_of_trivial_deck`
* `Dynamics.exists_pos_generator_of_discrete_addSubgroup`
* `Dynamics.not_bijOn_punctured_ball_fatouComponent_planar`
-/

@[expose] public section

/-! ### Section 1: Hyperbolicity of Planar Domains Omitting Two Finite Points -/

namespace Complex

open Filter Metric Set Topology
open scoped ContDiff Manifold

/-- Every connected open set $W \subseteq \mathbb{C}$ omitting two distinct finite points $a \ne b$
is a hyperbolic domain (`Complex.IsHyperbolicDomain W`). -/
theorem isHyperbolicDomain_of_omits_two {W : Set ℂ} (hWo : IsOpen W) (hWc : IsConnected W)
    {a b : ℂ} (hab : a ≠ b) (ha : a ∉ W) (hb : b ∉ W) :
    IsHyperbolicDomain W := by
  classical
  obtain ⟨z₁, hz₁⟩ := hWc.nonempty
  have hW_ne_univ : W ≠ Set.univ := fun huniv ↦ ha (huniv ▸ mem_univ a)
  let W_open : TopologicalSpace.Opens ℂ := ⟨W, hWo⟩
  let x₀ : W_open := ⟨z₁, hz₁⟩
  have : Nonempty W_open := ⟨x₀⟩
  have : LocallyPathConnectedSpace W_open :=
    _root_.ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) W_open
  have : TauCeti.SemilocallySimplyConnectedSpace W_open :=
    _root_.ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) W_open
  let U := TauCeti.UniversalCover x₀
  have hcov_proj := TauCeti.UniversalCover.isCoveringMap x₀
  have : T2Space U := hcov_proj.t2Space
  have : ConnectedSpace U := inferInstance
  have : SecondCountableTopology U := hcov_proj.secondCountableTopology
  have hU_sc : TopologicalSpace.IsSimplyConnectedSpace U :=
    TopologicalSpace.isSimplyConnectedSpace_of_simplyConnectedSpace U
  have : PreconnectedSpace W_open := isPreconnected_iff_preconnectedSpace.mp hWc.isPreconnected
  have hU_nc : ¬ CompactSpace U := by
    intro hcomp
    have hW_comp : IsCompact W := by
      have himg : Subtype.val '' (TauCeti.UniversalCover.proj (x₀ := x₀) '' Set.univ) = W := by
        rw [Set.image_univ, hcov_proj.surjective.range_eq, Set.image_univ, Subtype.range_coe]
        rfl
      rw [← himg]
      exact (isCompact_univ.image hcov_proj.continuous).image continuous_subtypeVal
    exact hW_ne_univ (IsClopen.eq_univ ⟨hW_comp.isClosed, hWo⟩ hWc.nonempty)
  have hH : Nonempty (U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ UpperHalfPlane) := by
    rcases Complex.noncompact_uniformization_complex_or_upperHalfPlane U hU_sc hU_nc with hC | hH
    · exfalso
      obtain ⟨eC⟩ := hC
      let g : ℂ → ℂ := Subtype.val ∘ TauCeti.UniversalCover.proj (x₀ := x₀) ∘ eC.symm
      have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) eC.symm :=
        (eC.symm.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
      have hproj_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (TauCeti.UniversalCover.proj (x₀ := x₀)) :=
        ((TauCeti.UniversalCover.contMDiff_proj (I := 𝓘(ℂ)) (n := ω) x₀).of_le
          (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
      have hval_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : W_open → ℂ) :=
        ((contMDiff_subtypeVal (n := ω) (U := W_open)).of_le
          (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
      have hg_diff : Differentiable ℂ g := fun z ↦
        mdifferentiableAt_iff_differentiableAt.mp
          ((hval_md _).comp z ((hproj_md _).comp z (he_md z)))
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hWo z₁ hz₁
      have hz₂_mem : z₁ + (r / 2 : ℝ) ∈ W := hr_sub (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hr).le]
        exact half_lt_self hr)
      obtain ⟨u₁, hu₁⟩ := hcov_proj.surjective ⟨z₁, hz₁⟩
      obtain ⟨u₂, hu₂⟩ := hcov_proj.surjective ⟨z₁ + (r / 2 : ℝ), hz₂_mem⟩
      have hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂ := by
        refine ⟨eC u₁, eC u₂, fun heq ↦ ?_⟩
        have h1 : g (eC u₁) = z₁ := by
          dsimp only [g, Function.comp_apply]
          rw [eC.symm_apply_apply, hu₁]
        have h2 : g (eC u₂) = z₁ + (r / 2 : ℝ) := by
          dsimp only [g, Function.comp_apply]
          rw [eC.symm_apply_apply, hu₂]
        have h0 : ((r / 2 : ℝ) : ℂ) = 0 :=
          (add_left_cancel (((h1.symm.trans heq).trans h2).symm.trans (add_zero z₁).symm))
        exact (half_pos hr).ne' (Complex.ofReal_eq_zero.mp h0)
      have hsub := Complex.subsingleton_compl_range_of_differentiable hg_diff hg_nc
      have ha_c : a ∈ (Set.range g)ᶜ := by
        rintro ⟨w, rfl⟩
        exact ha (TauCeti.UniversalCover.proj (eC.symm w)).property
      have hb_c : b ∈ (Set.range g)ᶜ := by
        rintro ⟨w, rfl⟩
        exact hb (TauCeti.UniversalCover.proj (eC.symm w)).property
      exact hab (hsub ha_c hb_c)
    · exact hH
  obtain ⟨eU⟩ := hH
  let e := eU.trans Complex.cayleyBiholomorphBallUpperHalfPlane.symm
  let p : ℂ → ℂ := fun z ↦ if hz : z ∈ ball (0 : ℂ) 1 then
    ((TauCeti.UniversalCover.proj (e.symm ⟨z, hz⟩) : W_open) : ℂ) else 0
  have hmaps : MapsTo p (ball (0 : ℂ) 1) W := fun z hz ↦ by
    simp only [p, hz, ↓reduceDIte]
    exact (TauCeti.UniversalCover.proj (e.symm ⟨z, hz⟩)).property
  have hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1) := by
    have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
    let hopen := (Metric.isOpen_ball : IsOpen (ball (0 : ℂ) 1)).isOpenEmbedding_subtypeVal
    have hsymm_cm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
        (hopen.toOpenPartialHomeomorph (Subtype.val : ball (0 : ℂ) 1 → ℂ)).symm
        (ball (0 : ℂ) 1) := by
      convert contMDiffOn_isOpenEmbedding_symm hopen
      exact Subtype.range_coe.symm
    have hcomp_cd : ContDiffOn ℂ ω
        ((Subtype.val ∘ TauCeti.UniversalCover.proj ∘ e.symm) ∘
          (hopen.toOpenPartialHomeomorph (Subtype.val : ball (0 : ℂ) 1 → ℂ)).symm)
        (ball (0 : ℂ) 1) :=
      contMDiffOn_iff_contDiffOn.mp
        ((((contMDiff_subtypeVal (n := ω) (U := W_open)).comp
          (TauCeti.UniversalCover.contMDiff_proj (I := 𝓘(ℂ)) (n := ω) x₀)).comp
            e.symm.contMDiff).comp_contMDiffOn hsymm_cm)
    refine (hcomp_cd.differentiableOn (by simp)).congr fun w hw ↦ ?_
    have hleft :
        (hopen.toOpenPartialHomeomorph (Subtype.val : ball (0 : ℂ) 1 → ℂ)).symm w = ⟨w, hw⟩ :=
      Subtype.ext (hopen.toOpenPartialHomeomorph_right_inv Subtype.val ⟨⟨w, hw⟩, rfl⟩)
    simp only [Function.comp_apply, hleft, p, hw, ↓reduceDIte]
  have hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) W) := by
    have hrestr : hmaps.restrict p (ball (0 : ℂ) 1) W =
        TauCeti.UniversalCover.proj ∘ e.symm.toHomeomorph := by
      ext ⟨z, hz⟩
      simp only [MapsTo.restrict, Subtype.map, Function.comp_apply, p, hz, ↓reduceDIte]
      rfl
    rw [hrestr]
    exact hcov_proj.comp_homeomorph e.symm.toHomeomorph
  exact ⟨hWo, hWc, p, hmaps, hdiff, hcov⟩

end Complex

/-! ### Section 2: Non-Identity Principle for Positive Iterates of Class $\mathbb{K}$ Maps -/

namespace Dynamics

open Filter Function Metric OnePoint Set TauCeti TauCeti.unitDiscAut Topology
open scoped ComplexConjugate ContDiff Manifold OnePoint

section NonIdentityIterate

private lemma not_countable_univ_real : ¬ (Set.univ : Set ℝ).Countable := by
  intro hcnt
  have hsub : (Set.Ioo (0 : ℝ) 1).Countable := hcnt.mono (subset_univ _)
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr hsub
  rw [Cardinal.mk_Ioo_real zero_lt_one] at hcard
  exact Cardinal.aleph0_lt_continuum.not_ge hcard

private lemma not_countable_ball_complex_rot (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ (Metric.ball c r).Countable := by
  intro hcnt
  have hinj : Function.Injective (fun t : ℝ ↦ c + (t : ℂ)) :=
    fun _ _ h ↦ Complex.ofReal_injective (add_left_cancel h)
  have hmaps : MapsTo (fun t : ℝ ↦ c + (t : ℂ)) (Set.Ioo 0 r) (Metric.ball c r) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1]
    exact ht.2
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr ((hcnt.preimage hinj).mono hmaps)
  rw [Cardinal.mk_Ioo_real hr] at hcard
  exact Cardinal.aleph0_lt_continuum.not_ge hcard

private lemma isPreconnected_compl_of_countable_complex {C : Set ℂ} (hC : C.Countable) :
    IsPreconnected Cᶜ := by
  intro U V hU hV hcov ⟨z₁, hz₁C, hz₁U⟩ ⟨z₂, hz₂C, hz₂V⟩
  by_cases hz12 : z₁ = z₂
  · exact ⟨z₁, hz₁C, hz₁U, hz12 ▸ hz₂V⟩
  · have hdiff_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hz12)
    let arc (t s : ℝ) : ℂ :=
      z₁ + (z₂ - z₁) * ((s : ℂ) + ((s * (1 - s) * t : ℝ) : ℂ) * Complex.I)
    let bad_t (w : ℂ) : ℝ :=
      let q : ℂ := (w - z₁) / (z₂ - z₁)
      q.im / (q.re * (1 - q.re))
    have hex_t : ∃ t : ℝ, t ∉ bad_t '' C := by
      by_contra hall
      push Not at hall
      exact not_countable_univ_real ((hC.image bad_t).mono fun t _ ↦ hall t)
    obtain ⟨t₀, ht₀⟩ := hex_t
    have harc_cont : Continuous (arc t₀) := by fun_prop
    have harc_maps : MapsTo (arc t₀) (Icc (0 : ℝ) 1) Cᶜ := by
      intro s hs hwC
      have hs0 : s ≠ 0 := fun h0 ↦ hz₁C (by simpa [arc, h0] using hwC)
      have hs1 : s ≠ 1 := fun h1 ↦ hz₂C (by simpa [arc, h1] using hwC)
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
      have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
      have hprod_ne : s * (1 - s) ≠ 0 := mul_ne_zero hs_pos.ne' (sub_pos.mpr hs_lt1).ne'
      have hq : (arc t₀ s - z₁) / (z₂ - z₁) =
          (s : ℂ) + ((s * (1 - s) * t₀ : ℝ) : ℂ) * Complex.I := by
        dsimp only [arc]
        field_simp [hdiff_ne]
        ring
      have hre : ((arc t₀ s - z₁) / (z₂ - z₁)).re = s := by
        rw [hq]
        simp
      have him : ((arc t₀ s - z₁) / (z₂ - z₁)).im = s * (1 - s) * t₀ := by
        rw [hq]
        simp
      have hbad : bad_t (arc t₀ s) = t₀ := by
        dsimp only [bad_t]
        rw [hre, him, mul_div_cancel_left₀ t₀ hprod_ne]
      exact ht₀ ⟨arc t₀ s, hwC, hbad⟩
    let A : Set ℂ := arc t₀ '' Icc (0 : ℝ) 1
    have hA_pre : IsPreconnected A :=
      isPreconnected_Icc.image (arc t₀) harc_cont.continuousOn
    have hA_sub : A ⊆ Cᶜ := by
      rintro _ ⟨s, hs, rfl⟩
      exact harc_maps hs
    have hz₁A : z₁ ∈ A := ⟨0, left_mem_Icc.mpr zero_le_one, by simp [arc]⟩
    have hz₂A : z₂ ∈ A := ⟨1, right_mem_Icc.mpr zero_le_one, by simp [arc]⟩
    obtain ⟨w, hwA, hwUV⟩ := hA_pre U V hU hV (hA_sub.trans hcov) ⟨z₁, hz₁A, hz₁U⟩ ⟨z₂, hz₂A, hz₂V⟩
    exact ⟨w, hA_sub hwA, hwUV⟩

private lemma isPreconnected_of_countable_compl_onePoint {D : Set (OnePoint ℂ)}
    (hcnt : Dᶜ.Countable) : IsPreconnected D := by
  let C_fin : Set ℂ := {z : ℂ | (z : OnePoint ℂ) ∈ Dᶜ}
  have hC_cnt : C_fin.Countable := hcnt.preimage OnePoint.coe_injective
  let S : Set (OnePoint ℂ) := OnePoint.some '' C_finᶜ
  have hS_pre : IsPreconnected S :=
    (isPreconnected_compl_of_countable_complex hC_cnt).image OnePoint.some
      OnePoint.continuous_coe.continuousOn
  have hS_sub : S ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact not_not.mp hz
  have hS_dense : Dense S := by
    rw [dense_iff_inter_open]
    intro W hW ⟨w₀, hw₀W⟩
    have hW_fin_ne : (OnePoint.some ⁻¹' W).Nonempty := by
      induction w₀ using OnePoint.rec with
      | coe z₀ => exact ⟨z₀, hw₀W⟩
      | infty =>
        let c := chartAt ℂ (∞ : OnePoint ℂ)
        have hsrc : (∞ : OnePoint ℂ) ∈ c.source := mem_chart_source ℂ (∞ : OnePoint ℂ)
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
          (c.isOpen_image_of_subset_source (hW.inter c.open_source) inter_subset_right)
          (c (∞ : OnePoint ℂ)) ⟨(∞ : OnePoint ℂ), ⟨hw₀W, hsrc⟩, rfl⟩
        let z' : ℂ := c (∞ : OnePoint ℂ) + (r / 2 : ℝ)
        have hz'_mem : z' ∈ ball (c (∞ : OnePoint ℂ)) r := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg (half_pos hr).le]
          exact half_lt_self hr
        obtain ⟨y, ⟨hyW, _⟩, hy_eq⟩ := hball hz'_mem
        have hy_ne : y ≠ (∞ : OnePoint ℂ) := fun h_inf ↦ by
          rw [h_inf] at hy_eq
          have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by
            dsimp only [z'] at hy_eq
            linear_combination -hy_eq
          exact (half_pos hr).ne' (Complex.ofReal_eq_zero.mp h0)
        obtain ⟨z₀, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy_ne
        exact ⟨z₀, hyW⟩
    obtain ⟨z₀, hz₀W⟩ := hW_fin_ne
    obtain ⟨r, hr, hball_W⟩ := Metric.isOpen_iff.mp (hW.preimage OnePoint.continuous_coe) z₀ hz₀W
    have hball_not_sub : ¬ ball z₀ r ⊆ C_fin := fun hsub ↦
      not_countable_ball_complex_rot z₀ hr (hC_cnt.mono hsub)
    rw [not_subset] at hball_not_sub
    obtain ⟨z, hz_b, hz_notC⟩ := hball_not_sub
    exact ⟨(z : OnePoint ℂ), hball_W hz_b, z, hz_notC, rfl⟩
  refine hS_pre.subset_closure hS_sub ?_
  rw [hS_dense.closure_eq]
  exact subset_univ _

/-- **Non-Identity Principle for Positive Iterates**: for every non-Möbius map $f \in \mathbb{K}$,
every $k \ge 1$, and every $x_0 \in \Omega_k(E, f)$, $f^{[k]}$ does not agree with $\mathrm{id}$ in
any neighborhood of $x_0$. -/
theorem IsClassK.not_eventuallyEq_iterate_id {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) {k : ℕ} (hk : 1 ≤ k)
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ iterateDom E f k) :
    ¬ (f^[k] =ᶠ[𝓝 x₀] id) := by
  intro hev₀
  let D : Set (OnePoint ℂ) := iterateDom E f k
  have hD_open : IsOpen D := hf.isOpen_iterateDom k
  have hD_pre : IsPreconnected D :=
    isPreconnected_of_countable_compl_onePoint (hf.countable_compl_iterateDom k)
  let A : Set (OnePoint ℂ) := {x ∈ D | f^[k] =ᶠ[𝓝 x] id}
  let B : Set (OnePoint ℂ) := {x ∈ D | ¬ (f^[k] =ᶠ[𝓝 x] id)}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxD, hfx⟩
    obtain ⟨V, hV_sub, hV_open, hxV⟩ :=
      _root_.mem_nhds_iff.mp (inter_mem (hD_open.mem_nhds hxD) hfx)
    refine Filter.mem_of_superset (hV_open.mem_nhds hxV) fun y hyV ↦
      ⟨(hV_sub hyV).1, Filter.mem_of_superset (hV_open.mem_nhds hyV) fun z hzV ↦ (hV_sub hzV).2⟩
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxD, hnot_ev⟩
    have hfk_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[k]) x :=
      (hf.mdifferentiableOn_iterate_iterateDom k x hxD).mdifferentiableAt (hD_open.mem_nhds hxD)
    by_cases hfix : f^[k] x = x
    · let c := chartAt ℂ x
      have hxc : x ∈ c.source := mem_chart_source ℂ x
      have hD_fk_open : IsOpen (D ∩ f^[k] ⁻¹' c.source) :=
        (hf.mdifferentiableOn_iterate_iterateDom k).continuousOn.isOpen_inter_preimage
          hD_open c.open_source
      let V_c : Set ℂ := c.target ∩ c.symm ⁻¹' (D ∩ f^[k] ⁻¹' c.source)
      have hVc_open : IsOpen V_c :=
        c.continuousOn_symm.isOpen_inter_preimage c.open_target hD_fk_open
      have hcx_Vc : c x ∈ V_c := by
        refine ⟨c.map_source hxc, ?_⟩
        rw [mem_preimage, c.left_inv hxc]
        refine ⟨hxD, ?_⟩
        rw [mem_preimage, hfix]
        exact hxc
      let g : ℂ → ℂ := c ∘ f^[k] ∘ c.symm
      have hg_diff : DifferentiableOn ℂ g V_c := fun z hz ↦ by
        have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm z :=
          mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz.1
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[k]) (c.symm z) :=
          (hf.mdifferentiableOn_iterate_iterateDom k _ hz.2.1).mdifferentiableAt
            (hD_open.mem_nhds hz.2.1)
        have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c (f^[k] (c.symm z)) :=
          mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hz.2.2
        exact (mdifferentiableAt_iff_differentiableAt.mp
          (h3.comp z (h2.comp z h1))).differentiableWithinAt
      have hg_an : AnalyticAt ℂ g (c x) := hg_diff.analyticAt (hVc_open.mem_nhds hcx_Vc)
      have hg_not_id : ¬ (fun z ↦ g z - z) =ᶠ[𝓝 (c x)] 0 := fun hz0 ↦ hnot_ev (by
        have hc_cont : ContinuousAt c x := c.continuousAt hxc
        filter_upwards [c.open_source.mem_nhds hxc,
          hc_cont.eventually (hz0.and (hVc_open.mem_nhds hcx_Vc))] with y hy_src ⟨hy_eq0, hy_Vc⟩
        have hsymm : c.symm (c y) = y := c.left_inv hy_src
        have hfk_src : f^[k] y ∈ c.source := by
          have hmem := hy_Vc.2.2
          rwa [hsymm] at hmem
        have hcy_eq : c (f^[k] y) = c y := by
          have hg_eq : g (c y) = c y := sub_eq_zero.mp hy_eq0
          dsimp only [g, Function.comp_apply] at hg_eq
          rwa [hsymm] at hg_eq
        exact c.injOn hfk_src hy_src hcy_eq)
      have hpunct : ∀ᶠ z in 𝓝[≠] (c x), g z - z ≠ 0 :=
        ((hg_an.sub analyticAt_id).eventually_eq_or_eventually_ne analyticAt_const).resolve_left
          hg_not_id
      obtain ⟨r, hr, hball_r⟩ := Metric.nhds_basis_ball.mem_iff.mp
        (inter_mem (hVc_open.mem_nhds hcx_Vc) (eventually_nhdsWithin_iff.mp hpunct))
      have hWx_open : IsOpen (c.source ∩ c ⁻¹' ball (c x) r) :=
        c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
      filter_upwards [hWx_open.mem_nhds ⟨hxc, mem_ball_self hr⟩] with y ⟨hy_src, hy_b⟩
      have hsymm : c.symm (c y) = y := c.left_inv hy_src
      have hyD : y ∈ D := by
        have hmem := (hball_r hy_b).1.2.1
        rwa [hsymm] at hmem
      refine ⟨hyD, ?_⟩
      by_cases hyx : y = x
      · exact hyx ▸ hnot_ev
      · intro hev_y
        have hcy_ne : c y ≠ c x := fun hce ↦ hyx (c.injOn hy_src hxc hce)
        have hg_ne : g (c y) - c y ≠ 0 := (hball_r hy_b).2 hcy_ne
        have hfky : f^[k] y = y := hev_y.self_of_nhds
        dsimp only [g, Function.comp_apply] at hg_ne
        rw [hsymm, hfky, sub_self] at hg_ne
        exact hg_ne rfl
    · obtain ⟨V₁, V₂, hV₁, hV₂, hfV₁, hxV₂, hdisj_V⟩ := t2_separation hfix
      filter_upwards [hD_open.mem_nhds hxD, hfk_md.continuousAt.eventually (hV₁.mem_nhds hfV₁),
        hV₂.mem_nhds hxV₂] with y hyD hy1 hy2
      exact ⟨hyD, fun hev_y ↦ hdisj_V.notMem_of_mem_left hy1 (hev_y.self_of_nhds ▸ hy2)⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hcov : D ⊆ A ∪ B := fun x hxD ↦
    (Classical.em (f^[k] =ᶠ[𝓝 x] id)).elim (fun h ↦ Or.inl ⟨hxD, h⟩) (fun h ↦ Or.inr ⟨hxD, h⟩)
  have hDA : D ⊆ A :=
    hD_pre.subset_left_of_subset_union hA_open hB_open hdisj hcov ⟨x₀, hx₀, hx₀, hev₀⟩
  have hfk_D : ∀ x ∈ D, f^[k] x = x := fun x hxD ↦ (hDA hxD).2.self_of_nhds
  have hDc_empty : Dᶜ = ∅ := by
    by_contra hne_c
    obtain ⟨p₀, hp₀⟩ := ne_empty_iff_nonempty.mp hne_c
    have hp₀_ne : p₀ ≠ x₀ := fun heq ↦ hp₀ (heq ▸ hx₀)
    obtain ⟨U_p, U_x, hUp, hUx, hpUp, hxUx, hdisj_px⟩ := t2_separation hp₀_ne
    have hdense := (hf.iterate k).dense_image hp₀ hUp hpUp
    obtain ⟨_, hyUx, y, ⟨hyUp, hyDc⟩, rfl⟩ :=
      hdense.inter_open_nonempty U_x hUx ⟨x₀, hxUx⟩
    have hyD : y ∈ D := not_not.mp hyDc
    rw [hfk_D y hyD] at hyUx
    exact hdisj_px.notMem_of_mem_left hyUp hyUx
  have hD_univ : D = Set.univ := compl_empty_iff.mp hDc_empty
  have hfk_id : f^[k] = Homeomorph.smul (1 : GL (Fin 2) ℂ) := by
    ext x
    rw [hfk_D x (hD_univ ▸ mem_univ x)]
    simp
  exact hf.not_isMobiusSphere_iterate hnm hk ⟨1, hfk_id⟩

/-- If every positive integer power of $\exp(2\pi i \theta)$ is different from $1$, then $\theta$
is irrational. -/
lemma irrational_of_forall_pow_exp_two_pi_ne_one {θ : ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → Complex.exp (2 * Real.pi * θ * Complex.I) ^ N ≠ 1) :
    Irrational θ := by
  rintro ⟨q, rfl⟩
  have hN : 1 ≤ q.den := Nat.succ_le_of_lt q.pos
  refine h q.den hN ?_
  rw [← Complex.exp_natCast_mul]
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hden_ne]
  have hexp_arg : (q.den : ℂ) * (2 * Real.pi * ((q : ℝ) : ℂ) * Complex.I) =
      (q.num : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmul_c : (q.den : ℂ) * ((q : ℝ) : ℂ) = (q.num : ℂ) := by exact_mod_cast hmul
    linear_combination (2 * Real.pi * Complex.I) * hmul_c
  rw [hexp_arg, Complex.exp_int_mul_two_pi_mul_I]

end NonIdentityIterate

/-! ### Section 3: Universal Covering Lift and Approximate Identity Sequence -/

section CoveringLiftAndApprox

/-- Every holomorphic covering map $p \colon \mathbb{D} \to \Omega$ admits an open neighborhood
$U_0 \subseteq \mathbb{D}$ of any $w_0 \in \mathbb{D}$ on which $p$ is injective with open image
and holomorphic local inverse `Function.invFunOn p U₀`. -/
lemma localInverse_covering_ball {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) (w₀ : ball (0 : ℂ) 1) :
    ∃ U₀ : Set ℂ, IsOpen U₀ ∧ U₀ ⊆ ball (0 : ℂ) 1 ∧ (w₀ : ℂ) ∈ U₀ ∧ InjOn p U₀ ∧
      IsOpen (p '' U₀) ∧ DifferentiableOn ℂ (Function.invFunOn p U₀) (p '' U₀) := by
  obtain ⟨V, hVo, hw₀V, hVinj⟩ := hp_cov.isLocalHomeomorph.isLocallyInjective w₀
  let U₀ : Set ℂ := Subtype.val '' V
  have hU₀_open : IsOpen U₀ := isOpen_ball.isOpenMap_subtypeVal V hVo
  have hU₀_sub : U₀ ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨a, -, rfl⟩
    exact a.property
  have hU₀_inj : InjOn p U₀ := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg Subtype.val (hVinj ha hb (Subtype.ext hab))
  exact ⟨U₀, hU₀_open, hU₀_sub, ⟨w₀, hw₀V, rfl⟩, hU₀_inj,
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hU₀_open (hp_diff.mono hU₀_sub) hU₀_inj,
    DifferentiableOn.invFunOn (hp_diff.mono hU₀_sub) hU₀_open hU₀_inj⟩

/-- Every holomorphic bijection $F \colon \Omega \to \Omega$ of a hyperbolic domain lifts along a
holomorphic covering $p \colon \mathbb{D} \to \Omega$ to an automorphism $e_F \in
\mathrm{Aut}(\mathbb{D})$. -/
lemma lift_biholomorph_to_unitDiscAut {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    {F : ℂ → ℂ} (hF_bij : BijOn F Ω Ω) (hF_diff : DifferentiableOn ℂ F Ω) :
    ∃ e_F : TauCeti.unitDiscAut,
      ∀ z ∈ ball (0 : ℂ) 1, p (unitDiscAutFormula e_F z) = F (p z) := by
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  let F_inv : ℂ → ℂ := Function.invFunOn F Ω
  have hFinv_diff : DifferentiableOn ℂ F_inv Ω := by
    rw [← hF_bij.image_eq]
    exact DifferentiableOn.invFunOn hF_diff hΩ.isOpen hF_bij.injOn
  have hFinv_left : ∀ x ∈ Ω, F_inv (F x) = x := fun _ hx ↦ hF_bij.injOn.leftInvOn_invFunOn hx
  have hFinv_right : ∀ y ∈ Ω, F (F_inv y) = y := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hF_bij.surjOn hy
    rw [hFinv_left x hx]
  have hFinv_maps : MapsTo F_inv Ω Ω := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hF_bij.surjOn hy
    rw [hFinv_left x hx]
    exact hx
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨u₁, hu₁, hpu₁⟩ := Complex.surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov
    (F (p 0)) (hF_bij.mapsTo (hmaps h0_mem))
  obtain ⟨G, hG_diff, hG_maps, hG0, hpG⟩ :=
    Complex.exists_holomorphic_lift_ball_of_isCoveringMap isOpen_ball
      (hF_diff.comp hp_diff hmaps) (hF_bij.mapsTo.comp hmaps) Subset.rfl
      hmaps hp_diff hp_cov h0_mem hu₁ hpu₁.symm
  have hpu₁_inv : (F_inv ∘ p) u₁ = p 0 := by
    dsimp only [Function.comp_apply]
    rw [hpu₁, hFinv_left (p 0) (hmaps h0_mem)]
  obtain ⟨G_inv, hGinv_diff, hGinv_maps, hGinv_u₁, hpGinv⟩ :=
    Complex.exists_holomorphic_lift_ball_of_isCoveringMap isOpen_ball
      (hFinv_diff.comp hp_diff hmaps) (hFinv_maps.comp hmaps) Subset.rfl
      hmaps hp_diff hp_cov hu₁ h0_mem hpu₁_inv
  let G_c : C(ball (0 : ℂ) 1, ball (0 : ℂ) 1) :=
    ⟨fun z ↦ ⟨G z.val, hG_maps z.property⟩,
      Continuous.subtype_mk (hG_diff.continuousOn.comp_continuous continuous_subtypeVal
          (·.property)) _⟩
  let Ginv_c : C(ball (0 : ℂ) 1, ball (0 : ℂ) 1) :=
    ⟨fun z ↦ ⟨G_inv z.val, hGinv_maps z.property⟩, Continuous.subtype_mk
      (hGinv_diff.continuousOn.comp_continuous continuous_subtypeVal (·.property)) _⟩
  have hcomp_l : Ginv_c ∘ G_c = id := hp_cov.eq_of_comp_eq
    (Ginv_c.continuous.comp G_c.continuous) continuous_id
    (by
      ext z
      change p (G_inv (G z.val)) = p z.val
      rw [hpGinv (G z.val) (hG_maps z.property)]
      dsimp only [Function.comp_apply]
      rw [hpG z.val z.property]
      dsimp only [Function.comp_apply]
      exact hFinv_left (p z.val) (hmaps z.property))
    ⟨0, h0_mem⟩ (Subtype.ext (by simp [G_c, Ginv_c, hG0, hGinv_u₁]))
  have hcomp_r : G_c ∘ Ginv_c = id := hp_cov.eq_of_comp_eq
    (G_c.continuous.comp Ginv_c.continuous) continuous_id
    (by
      ext z
      change p (G (G_inv z.val)) = p z.val
      rw [hpG (G_inv z.val) (hGinv_maps z.property)]
      dsimp only [Function.comp_apply]
      rw [hpGinv z.val z.property]
      dsimp only [Function.comp_apply]
      exact hFinv_right (p z.val) (hmaps z.property))
    ⟨u₁, hu₁⟩ (Subtype.ext (by simp [G_c, Ginv_c, hGinv_u₁, hG0]))
  obtain ⟨u, a, -, hua⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    hG_diff hGinv_diff hG_maps hGinv_maps
    (fun z hz ↦ congrArg Subtype.val (congrFun hcomp_l ⟨z, hz⟩))
    (fun z hz ↦ congrArg Subtype.val (congrFun hcomp_r ⟨z, hz⟩))
  let e_F : TauCeti.unitDiscAut :=
    ⟨TauCeti.unitDiscStandardAutomorphismEquiv u a,
      TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut u a⟩
  refine ⟨e_F, fun z hz ↦ ?_⟩
  let z_ud : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  have heq : unitDiscAutFormula e_F z = G z := by
    change unitDiscAutFormula e_F (z_ud : ℂ) = G z
    rw [unitDiscAutFormula_eqOn_unitDisc e_F z_ud]
    exact (hua z_ud).symm
  rw [heq]
  exact hpG z hz

/-- Pointwise evaluation of `unitDiscAutFormula (deckToUnitDiscAut hp_diff hp_cov γ)` on
`ball (0 : ℂ) 1`. -/
lemma unitDiscAutFormula_deckToUnitDiscAut {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    unitDiscAutFormula (Complex.deckToUnitDiscAut hp_diff hp_cov γ) z =
      ((γ • (⟨z, hz⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ) := by
  let z_ud : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  have happ := Complex.deckToUnitDiscAut_apply hp_diff hp_cov γ z_ud
  have hzc : (z_ud : ℂ) = z := Complex.UnitDisc.coe_mk z (mem_ball_zero_iff.mp hz)
  have hsmul_eq :
      ((γ • (⟨z_ud.val, mem_ball_zero_iff.mpr z_ud.norm_lt_one⟩ : ball (0 : ℂ) 1) :
        ball (0 : ℂ) 1) : ℂ) =
      ((γ • (⟨z, hz⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ) :=
    congrArg (fun x : ball (0 : ℂ) 1 ↦ ((γ • x : ball (0 : ℂ) 1) : ℂ)) (Subtype.ext hzc)
  have huf := unitDiscAutFormula_eqOn_unitDisc (Complex.deckToUnitDiscAut hp_diff hp_cov γ) z_ud
  rw [hzc] at huf
  exact huf.trans (happ.trans hsmul_eq)

/-- An automorphism $e \in \mathrm{Aut}(\mathbb{D})$ belongs to the image of `deckToUnitDiscAut` if
and only if $p \circ e = p$ on $\mathbb{D}$. -/
lemma mem_deckRange_iff {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (e : TauCeti.unitDiscAut) :
    e ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range ↔
      ∀ z ∈ ball (0 : ℂ) 1, p (unitDiscAutFormula e z) = p z := by
  constructor
  · rintro ⟨γ, rfl⟩ z hz
    rw [unitDiscAutFormula_deckToUnitDiscAut hp_diff hp_cov γ hz]
    exact congrArg Subtype.val (deck.proj_smul γ ⟨z, hz⟩)
  · intro he
    let γ₀ : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
      { toFun w := ⟨unitDiscAutFormula e w.val, mapsTo_unitDiscAutFormula_ball e w.property⟩
        invFun w := ⟨unitDiscAutFormula e⁻¹ w.val, mapsTo_unitDiscAutFormula_ball e⁻¹ w.property⟩
        left_inv w := Subtype.ext (unitDiscAutFormula_inv e (ball_subset_closedBall w.property))
        right_inv w := Subtype.ext (unitDiscAutFormula_apply_inv e
            (ball_subset_closedBall w.property))
        continuous_toFun := Continuous.subtype_mk
          ((continuousOn_unitDiscAutFormula_closedBall e).comp_continuous continuous_subtypeVal
            fun w ↦ ball_subset_closedBall w.property) _
        continuous_invFun := Continuous.subtype_mk
          ((continuousOn_unitDiscAutFormula_closedBall e⁻¹).comp_continuous continuous_subtypeVal
            fun w ↦ ball_subset_closedBall w.property) _ }
    have hγ₀_mem : γ₀ ∈ deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω) := by
      rw [deck.mem_iff]
      ext w
      exact he w.val w.property
    let γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω) := ⟨γ₀, hγ₀_mem⟩
    refine ⟨γ, Subtype.ext (Equiv.ext fun z ↦ Complex.UnitDisc.coe_injective ?_)⟩
    rw [Complex.deckToUnitDiscAut_apply, coe_apply_eq_unitDiscAutFormula]
    rfl

/-- Any lift $e_F \in \mathrm{Aut}(\mathbb{D})$ of a bijection $F \colon \Omega \to \Omega$
normalizes the deck subgroup `(deckToUnitDiscAut hp_diff hp_cov).range`. -/
lemma deckRange_conj_mem {Ω : Set ℂ} {p F : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (hF_bij : BijOn F Ω Ω) {e_F : TauCeti.unitDiscAut}
    (he_F : ∀ z ∈ ball (0 : ℂ) 1, p (unitDiscAutFormula e_F z) = F (p z)) :
    (∀ e ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range,
        e_F * e * e_F⁻¹ ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range) ∧
      (∀ e ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range,
        e_F⁻¹ * e * e_F ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range) := by
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rw [mem_deckRange_iff] at he ⊢
    intro z hz
    have hz_cb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hw₁ : unitDiscAutFormula e_F⁻¹ z ∈ ball (0 : ℂ) 1 :=
      mapsTo_unitDiscAutFormula_ball e_F⁻¹ hz
    have hw₂ : unitDiscAutFormula e (unitDiscAutFormula e_F⁻¹ z) ∈ ball (0 : ℂ) 1 :=
      mapsTo_unitDiscAutFormula_ball e hw₁
    rw [unitDiscAutFormula_mul (e_F * e) e_F⁻¹ hz_cb,
      unitDiscAutFormula_mul e_F e (ball_subset_closedBall hw₁),
      he_F _ hw₂, he _ hw₁, ← he_F _ hw₁, unitDiscAutFormula_apply_inv e_F hz_cb]
  · rw [mem_deckRange_iff] at he ⊢
    intro z hz
    have hz_cb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hw₁ : unitDiscAutFormula e_F z ∈ ball (0 : ℂ) 1 :=
      mapsTo_unitDiscAutFormula_ball e_F hz
    have hw₂ : unitDiscAutFormula e (unitDiscAutFormula e_F z) ∈ ball (0 : ℂ) 1 :=
      mapsTo_unitDiscAutFormula_ball e hw₁
    have hw₃ : unitDiscAutFormula e_F⁻¹ (unitDiscAutFormula e (unitDiscAutFormula e_F z)) ∈
        ball (0 : ℂ) 1 := mapsTo_unitDiscAutFormula_ball e_F⁻¹ hw₂
    rw [unitDiscAutFormula_mul (e_F⁻¹ * e) e_F hz_cb,
      unitDiscAutFormula_mul e_F⁻¹ e (ball_subset_closedBall hw₁)]
    apply hF_bij.injOn (hmaps hw₃) (hmaps hz)
    rw [← he_F _ hw₃, unitDiscAutFormula_apply_inv e_F (ball_subset_closedBall hw₂),
      he _ hw₁, he_F z hz]

/-- The deck subgroup `(deckToUnitDiscAut hp_diff hp_cov).range` acts freely and discretely on
$\mathbb{D}$ and contains no non-identity elliptic automorphisms. -/
lemma deckRange_eq_one_of_fixed_and_discrete {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) :
    (∀ e ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range,
        ∀ w ∈ ball (0 : ℂ) 1, unitDiscAutFormula e w = w → e = 1) ∧
      (∀ e ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range,
        e ≠ 1 → ¬ IsEllipticUnitDiscAut e) ∧
      (∀ w₀ ∈ ball (0 : ℂ) 1, ∃ δ₀ > 0,
        ∀ e ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range,
          dist (unitDiscAutFormula e w₀) w₀ < δ₀ → e = 1) := by
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  have hfix_one : ∀ e ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range,
      ∀ w ∈ ball (0 : ℂ) 1, unitDiscAutFormula e w = w → e = 1 := by
    rintro _ ⟨γ, rfl⟩ w hw hfw
    have hsmul : γ.val ⟨w, hw⟩ = id ⟨w, hw⟩ := by
      apply Subtype.ext
      change ((γ • (⟨w, hw⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ) = w
      rw [← unitDiscAutFormula_deckToUnitDiscAut hp_diff hp_cov γ hw]
      exact hfw
    have hγ1_fun : (γ.val : ball (0 : ℂ) 1 → ball (0 : ℂ) 1) = id :=
      hp_cov.eq_of_comp_eq γ.val.continuous continuous_id
        (by
          ext x
          exact congrArg Subtype.val (deck.proj_smul γ x))
        ⟨w, hw⟩ hsmul
    have hγ1 : γ = 1 := Subtype.ext (Homeomorph.ext (congrFun hγ1_fun))
    rw [hγ1, map_one]
  refine ⟨hfix_one, fun e he hne1 hell ↦ ?_, fun w₀ hw₀ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := isEllipticUnitDiscAut_iff.mp hell
    refine hne1 (hfix_one e he (z : ℂ) (mem_ball_zero_iff.mpr z.norm_lt_one) ?_)
    rw [unitDiscAutFormula_eqOn_unitDisc, hz]
  · obtain ⟨U₀, hU₀_open, _, hw₀_U₀, hU₀_inj, _, _⟩ :=
      localInverse_covering_ball hp_diff hp_cov ⟨w₀, hw₀⟩
    obtain ⟨δ₀, hδ₀, hball_U₀⟩ := Metric.isOpen_iff.mp hU₀_open w₀ hw₀_U₀
    refine ⟨δ₀, hδ₀, fun e he hdist ↦ hfix_one e he w₀ hw₀ ?_⟩
    exact hU₀_inj (hball_U₀ (mem_ball.mpr hdist)) hw₀_U₀
      ((mem_deckRange_iff hp_diff hp_cov e).mp he w₀ hw₀)

private lemma tendsto_commutator_zero_of_tendsto_zero_deriv_one
    {h_seq : ℕ → TauCeti.unitDiscAut}
    (hh0 : Tendsto (fun j ↦ unitDiscAutFormula (h_seq j) 0) atTop (𝓝 0))
    (hhd : Tendsto (fun j ↦ deriv (unitDiscAutFormula (h_seq j)) 0) atTop (𝓝 1))
    (g : TauCeti.unitDiscAut) :
    Tendsto (fun j ↦ unitDiscAutFormula (h_seq j * g * (h_seq j)⁻¹ * g⁻¹) 0) atTop (𝓝 0) := by
  let u_s : ℕ → Circle := fun j ↦ (unitDiscAutEquivProd (h_seq j)).1
  let a_s : ℕ → ℂ := fun j ↦ ((unitDiscAutEquivProd (h_seq j)).2 : ℂ)
  have ha_norm_eq : ∀ j, ‖a_s j‖ = ‖unitDiscAutFormula (h_seq j) 0‖ := fun j ↦ by
    rw [unitDiscAutFormula_apply]
    simp only [zero_sub, mul_zero, sub_zero, div_one, norm_mul, Circle.norm_coe, one_mul, norm_neg]
    rfl
  have ha_lim : Tendsto a_s atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_zero_iff_norm_tendsto_zero.mp hh0).congr fun j ↦ (ha_norm_eq j).symm)
  have h1a2_lim : Tendsto (fun j ↦ ((1 - ‖a_s j‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 1) := by
    have hr : Tendsto (fun j ↦ 1 - ‖a_s j‖ ^ 2) atTop (𝓝 (1 - 0 ^ 2)) :=
      tendsto_const_nhds.sub ((tendsto_zero_iff_norm_tendsto_zero.mp ha_lim).pow 2)
    have hc := (Complex.continuous_ofReal.tendsto _).comp hr
    simpa only [Function.comp_def, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Complex.ofReal_one] using hc
  have hderiv_eq : ∀ j, deriv (unitDiscAutFormula (h_seq j)) 0 =
      (u_s j : ℂ) * ((1 - ‖a_s j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
    rw [deriv_unitDiscAutFormula (h_seq j) (by norm_num : ‖(0 : ℂ)‖ ≤ 1)]
    simp only [mul_zero, sub_zero, one_pow, div_one, Complex.conj_mul', Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
    rfl
  have hu_lim : Tendsto (fun j ↦ (u_s j : ℂ)) atTop (𝓝 1) := by
    have hdiv := hhd.div h1a2_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [h1a2_lim.eventually_ne one_ne_zero] with j hj
    dsimp only [Pi.div_apply]
    rw [hderiv_eq j, mul_div_cancel_right₀ _ hj]
  let w₁ : ℂ := unitDiscAutFormula g⁻¹ 0
  have hw₁_ball : w₁ ∈ ball (0 : ℂ) 1 :=
    mapsTo_unitDiscAutFormula_ball g⁻¹ (mem_ball_self one_pos)
  have hw₁_cb : w₁ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hw₁_ball
  have hconj_a_lim : Tendsto (fun j ↦ starRingEnd ℂ (a_s j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (Complex.continuous_conj.tendsto 0).comp ha_lim
  have hinv_w₁ : Tendsto (fun j ↦ unitDiscAutFormula (h_seq j)⁻¹ w₁) atTop (𝓝 w₁) := by
    have hinv_form : ∀ j, unitDiscAutFormula (h_seq j)⁻¹ w₁ =
        ((u_s j : ℂ)⁻¹ * w₁ + a_s j) / (1 + starRingEnd ℂ (a_s j) * ((u_s j : ℂ)⁻¹ * w₁)) := by
      intro j
      have hu_ne : (u_s j : ℂ) ≠ 0 := (u_s j).coe_ne_zero
      rw [unitDiscAutFormula_apply, unitDiscAutEquivProd_inv]
      have hfst : ((unitDiscAutEquivProd (h_seq j)).1⁻¹,
          (unitDiscAutEquivProd (h_seq j)).1 • -(unitDiscAutEquivProd (h_seq j)).2).1 =
          (u_s j)⁻¹ := rfl
      have hsnd : (((unitDiscAutEquivProd (h_seq j)).1⁻¹,
          (unitDiscAutEquivProd (h_seq j)).1 • -(unitDiscAutEquivProd (h_seq j)).2).2 : ℂ) =
          -(u_s j : ℂ) * a_s j := by
        change (u_s j : ℂ) * (-a_s j) = -(u_s j : ℂ) * a_s j
        ring
      have hinv_u : (((u_s j)⁻¹ : Circle) : ℂ) = (u_s j : ℂ)⁻¹ := by simp
      rw [hfst, hsnd, hinv_u]
      have hconj_u : starRingEnd ℂ (u_s j : ℂ) = (u_s j : ℂ)⁻¹ :=
        (Complex.inv_eq_conj (Circle.norm_coe (u_s j))).symm
      simp only [map_mul, map_neg, hconj_u]
      field_simp [hu_ne]
      ring
    have hu_inv_lim : Tendsto (fun j ↦ (u_s j : ℂ)⁻¹) atTop (𝓝 1) := by
      simpa using hu_lim.inv₀ one_ne_zero
    have hnum : Tendsto (fun j ↦ (u_s j : ℂ)⁻¹ * w₁ + a_s j) atTop (𝓝 (1 * w₁ + 0)) :=
      (hu_inv_lim.mul_const w₁).add ha_lim
    have hden : Tendsto (fun j ↦ 1 + starRingEnd ℂ (a_s j) * ((u_s j : ℂ)⁻¹ * w₁))
        atTop (𝓝 (1 + 0 * (1 * w₁))) :=
      tendsto_const_nhds.add (hconj_a_lim.mul (hu_inv_lim.mul_const w₁))
    simp only [one_mul, add_zero, zero_mul] at hnum hden
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun j ↦ (hinv_form j).symm
  let z_s : ℕ → ℂ := fun j ↦ unitDiscAutFormula g (unitDiscAutFormula (h_seq j)⁻¹ w₁)
  have hz_lim : Tendsto z_s atTop (𝓝 0) := by
    have hgw₁ : unitDiscAutFormula g w₁ = 0 :=
      unitDiscAutFormula_apply_inv g (mem_closedBall_zero_iff.mpr (by norm_num))
    have hcont_g : ContinuousAt (unitDiscAutFormula g) w₁ :=
      (analyticOnNhd_unitDiscAutFormula_closedBall g w₁ hw₁_cb).continuousAt
    have hc := hcont_g.tendsto.comp hinv_w₁
    simpa only [Function.comp_def, z_s, hgw₁] using hc
  have hhj_z : Tendsto (fun j ↦ unitDiscAutFormula (h_seq j) (z_s j)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun j ↦ (u_s j : ℂ) * (z_s j - a_s j)) atTop (𝓝 (1 * (0 - 0))) :=
      hu_lim.mul (hz_lim.sub ha_lim)
    have hden : Tendsto (fun j ↦ 1 - starRingEnd ℂ (a_s j) * z_s j) atTop (𝓝 (1 - 0 * 0)) :=
      tendsto_const_nhds.sub (hconj_a_lim.mul hz_lim)
    simp only [sub_zero, mul_zero] at hnum hden
    have hdiv := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr fun j ↦ ?_
    dsimp only [Pi.div_apply]
    rw [unitDiscAutFormula_apply, mul_div_assoc']
  refine hhj_z.congr fun j ↦ ?_
  have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by norm_num)
  have hw₂_cb : unitDiscAutFormula (h_seq j)⁻¹ w₁ ∈ closedBall (0 : ℂ) 1 :=
    mapsTo_unitDiscAutFormula_closedBall (h_seq j)⁻¹ hw₁_cb
  rw [unitDiscAutFormula_mul (h_seq j * g * (h_seq j)⁻¹) g⁻¹ h0_cb,
    unitDiscAutFormula_mul (h_seq j * g) (h_seq j)⁻¹ hw₁_cb,
    unitDiscAutFormula_mul (h_seq j) g hw₂_cb]

/-- Given a locally uniform approximation $F^{[m_j]} \to \mathrm{id}$ on a hyperbolic domain
$\Omega$, there exist deck elements $d_j \in H$ such that $h_j := d_j^{-1} e_F^{m_j}$ satisfies
$h_j(0) \to 0$, $h_j'(0) \to 1$, and for each $g \in H$ eventually $h_j g h_j^{-1} = g$. -/
lemma exists_commuting_approx_seq {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω)
    {p F : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (hF_bij : BijOn F Ω Ω) {e_F : TauCeti.unitDiscAut}
    (he_F : ∀ z ∈ ball (0 : ℂ) 1, p (unitDiscAutFormula e_F z) = F (p z))
    {m_seq : ℕ → ℕ}
    (hF_rot : TendstoLocallyUniformlyOn (fun j z ↦ F^[m_seq j] z) id atTop Ω) :
    ∃ d_seq : ℕ → TauCeti.unitDiscAut,
      (∀ j, d_seq j ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range) ∧
      Tendsto (fun j ↦ unitDiscAutFormula ((d_seq j)⁻¹ * e_F ^ m_seq j) 0) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ deriv (unitDiscAutFormula ((d_seq j)⁻¹ * e_F ^ m_seq j)) 0) atTop (𝓝 1) ∧
      (∀ g ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range,
        ∀ᶠ j in atTop,
          ((d_seq j)⁻¹ * e_F ^ m_seq j) * g * ((d_seq j)⁻¹ * e_F ^ m_seq j)⁻¹ = g) := by
  classical
  let H : Subgroup TauCeti.unitDiscAut := (Complex.deckToUnitDiscAut hp_diff hp_cov).range
  have he_iter : ∀ (n : ℕ), ∀ z ∈ ball (0 : ℂ) 1,
      p (unitDiscAutFormula (e_F ^ n) z) = F^[n] (p z) := by
    intro n
    induction n with
    | zero =>
      intro z _
      rw [pow_zero, unitDiscAutFormula_one, Function.iterate_zero_apply]
    | succ n ih =>
      intro z hz
      rw [pow_succ', unitDiscAutFormula_mul e_F (e_F ^ n) (ball_subset_closedBall hz),
        he_F _ (mapsTo_unitDiscAutFormula_ball (e_F ^ n) hz), ih z hz,
        Function.iterate_succ_apply']
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨U₀, hU₀_open, hU₀_sub, h0_U₀, hU₀_inj, hV₀_open, hinv_diff⟩ :=
    localInverse_covering_ball hp_diff hp_cov ⟨0, h0_mem⟩
  let inv_p : ℂ → ℂ := Function.invFunOn p U₀
  have hp_inv_right : ∀ y ∈ p '' U₀, inv_p y ∈ U₀ ∧ p (inv_p y) = y := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp only [inv_p]
    rw [hU₀_inj.leftInvOn_invFunOn hu]
    exact ⟨hu, rfl⟩
  let y₀ : ℂ := p 0
  have hy₀_V₀ : y₀ ∈ p '' U₀ := ⟨0, h0_U₀, rfl⟩
  obtain ⟨ρ₀, hρ₀, hball_V₀⟩ := Metric.isOpen_iff.mp hV₀_open y₀ hy₀_V₀
  let r_v : ℝ := ρ₀ / 2
  have hr_v : 0 < r_v := half_pos hρ₀
  have hcb_V₀ : closedBall y₀ r_v ⊆ p '' U₀ :=
    (closedBall_subset_ball (half_lt_self hρ₀)).trans hball_V₀
  have hp_cont0 : ContinuousAt p 0 :=
    hp_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem)
  obtain ⟨δ_r, hδ_r, hball_p⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (hU₀_open.mem_nhds h0_U₀) (hp_cont0.eventually (ball_mem_nhds y₀ (half_pos hr_v))))
  let r₁ : ℝ := δ_r / 2
  have hr₁ : 0 < r₁ := half_pos hδ_r
  have hcb_r₁_U₀ : closedBall (0 : ℂ) r₁ ⊆ U₀ :=
    (closedBall_subset_ball (half_lt_self hδ_r)).trans fun _ hz ↦ (hball_p hz).1
  have hp_cb_sub : p '' closedBall (0 : ℂ) r₁ ⊆ ball y₀ (r_v / 2) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hball_p (closedBall_subset_ball (half_lt_self hδ_r) hz)).2
  have hK_cpt : IsCompact (p '' closedBall (0 : ℂ) r₁) :=
    (isCompact_closedBall (0 : ℂ) r₁).image_of_continuousOn
      (hp_diff.continuousOn.mono (hcb_r₁_U₀.trans hU₀_sub))
  have hK_sub_Ω : p '' closedBall (0 : ℂ) r₁ ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps (hU₀_sub (hcb_r₁_U₀ hz))
  have hunif_F : TendstoUniformlyOn (fun j y ↦ F^[m_seq j] y) id atTop
      (p '' closedBall (0 : ℂ) r₁) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ.isOpen).mp hF_rot
      (p '' closedBall (0 : ℂ) r₁) hK_sub_Ω hK_cpt
  have hev_in_cb : ∀ᶠ j in atTop, ∀ z ∈ closedBall (0 : ℂ) r₁,
      F^[m_seq j] (p z) ∈ closedBall y₀ r_v := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_F (r_v / 2) (half_pos hr_v)] with
      j hj z hz
    have hd1 : dist (p z) (F^[m_seq j] (p z)) < r_v / 2 := hj (p z) ⟨z, hz, rfl⟩
    have hd2 : dist (p z) y₀ < r_v / 2 := mem_ball.mp (hp_cb_sub ⟨z, hz, rfl⟩)
    rw [mem_closedBall]
    calc
      dist (F^[m_seq j] (p z)) y₀ ≤ dist (F^[m_seq j] (p z)) (p z) + dist (p z) y₀ :=
        dist_triangle _ _ _
      _ ≤ r_v / 2 + r_v / 2 := by
        rw [dist_comm (F^[m_seq j] (p z))]
        exact add_le_add hd1.le hd2.le
      _ = r_v := add_halves r_v
  let ψ_seq : ℕ → ℂ → ℂ := fun j z ↦ inv_p (F^[m_seq j] (p z))
  have hunif_ψ : TendstoUniformlyOn ψ_seq id atTop (closedBall (0 : ℂ) r₁) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hinv_uc : UniformContinuousOn inv_p (closedBall y₀ r_v) :=
      isCompact_closedBall y₀ r_v |>.uniformContinuousOn_of_continuous
        (hinv_diff.continuousOn.mono hcb_V₀)
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp hinv_uc ε hε
    filter_upwards [hev_in_cb, Metric.tendstoUniformlyOn_iff.mp hunif_F η hη] with j hj_cb hj_F z hz
    have h1 : p z ∈ closedBall y₀ r_v :=
      ball_subset_closedBall (ball_subset_ball (half_lt_self hr_v).le (hp_cb_sub ⟨z, hz, rfl⟩))
    have h2 : F^[m_seq j] (p z) ∈ closedBall y₀ r_v := hj_cb z hz
    have hleft_z : inv_p (p z) = z := hU₀_inj.leftInvOn_invFunOn (hcb_r₁_U₀ hz)
    have hd_uc := huc (p z) h1 (F^[m_seq j] (p z)) h2 (hj_F (p z) ⟨z, hz, rfl⟩)
    simpa [ψ_seq, hleft_z] using hd_uc
  have hex_d : ∀ j : ℕ,
      (∀ z ∈ closedBall (0 : ℂ) r₁, F^[m_seq j] (p z) ∈ closedBall y₀ r_v) →
      ∃ d : TauCeti.unitDiscAut, d ∈ H ∧
        ∀ z ∈ ball (0 : ℂ) r₁,
          unitDiscAutFormula (d⁻¹ * e_F ^ m_seq j) z = ψ_seq j z := by
    intro j hj_cb
    have h0_cb_r₁ : (0 : ℂ) ∈ closedBall (0 : ℂ) r₁ := mem_closedBall_self hr₁.le
    have hψ_mem : ∀ z ∈ closedBall (0 : ℂ) r₁, ψ_seq j z ∈ ball (0 : ℂ) 1 ∧
        p (ψ_seq j z) = F^[m_seq j] (p z) := fun z hz ↦ by
      obtain ⟨hu, hpu⟩ := hp_inv_right _ (hcb_V₀ (hj_cb z hz))
      exact ⟨hU₀_sub hu, hpu⟩
    have hp_eq0 : p (ψ_seq j 0) = p (unitDiscAutFormula (e_F ^ m_seq j) 0) :=
      (hψ_mem 0 h0_cb_r₁).2.trans (he_iter (m_seq j) 0 h0_mem).symm
    have hreg := Complex.isRegular_restrict_of_isHyperbolicDomain hΩ hp_diff hp_cov
    obtain ⟨γ, hγ⟩ := hreg.exists_apply_eq
      (Subtype.ext hp_eq0 :
        hmaps.restrict p (ball (0 : ℂ) 1) Ω ⟨ψ_seq j 0, (hψ_mem 0 h0_cb_r₁).1⟩ =
          hmaps.restrict p (ball (0 : ℂ) 1) Ω ⟨unitDiscAutFormula (e_F ^ m_seq j) 0,
            mapsTo_unitDiscAutFormula_ball (e_F ^ m_seq j) h0_mem⟩)
    let d : TauCeti.unitDiscAut := Complex.deckToUnitDiscAut hp_diff hp_cov γ
    have hd_H : d ∈ H := ⟨γ, rfl⟩
    have hd_apply0 : unitDiscAutFormula d (ψ_seq j 0) = unitDiscAutFormula (e_F ^ m_seq j) 0 := by
      let w_ud : Complex.UnitDisc :=
        Complex.UnitDisc.mk (ψ_seq j 0) (mem_ball_zero_iff.mp (hψ_mem 0 h0_cb_r₁).1)
      change unitDiscAutFormula d (w_ud : ℂ) = _
      rw [unitDiscAutFormula_eqOn_unitDisc, Complex.deckToUnitDiscAut_apply]
      exact congrArg Subtype.val hγ
    have hhj_0 : unitDiscAutFormula (d⁻¹ * e_F ^ m_seq j) 0 = ψ_seq j 0 := by
      rw [unitDiscAutFormula_mul d⁻¹ (e_F ^ m_seq j) (mem_closedBall_zero_iff.mpr (by norm_num)),
        ← hd_apply0, unitDiscAutFormula_inv d (ball_subset_closedBall (hψ_mem 0 h0_cb_r₁).1)]
    have : PreconnectedSpace (ball (0 : ℂ) r₁) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) r₁).isPreconnected
    have hF_cont : ContinuousOn (F^[m_seq j]) (p '' closedBall (0 : ℂ) r₁) := by
      have hF_cont_Ω : ContinuousOn F Ω := by
        have hp_surj : Function.Surjective (hmaps.restrict p (ball (0 : ℂ) 1) Ω) :=
          fun ⟨y, hy⟩ ↦
            let ⟨u, hu, hpu⟩ := Complex.surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov y hy
            ⟨⟨u, hu⟩, Subtype.ext hpu⟩
        rw [continuousOn_iff_continuous_domRestrict, (hp_cov.isQuotientMap hp_surj).continuous_iff]
        have hcomp_eq : Ω.domRestrict F ∘ hmaps.restrict p (ball (0 : ℂ) 1) Ω =
            fun w : ball (0 : ℂ) 1 ↦ p (unitDiscAutFormula e_F w.val) := by
          ext w
          exact (he_F w.val w.property).symm
        rw [hcomp_eq]
        exact hp_diff.continuousOn.comp_continuous
          ((continuousOn_unitDiscAutFormula_closedBall e_F).comp_continuous
            continuous_subtypeVal fun w ↦ ball_subset_closedBall w.property)
          fun w ↦ mapsTo_unitDiscAutFormula_ball e_F w.property
      have hiter_cont : ∀ n : ℕ, ContinuousOn (F^[n]) Ω := by
        intro n
        induction n with
        | zero => exact continuousOn_id
        | succ n ih =>
          rw [Function.iterate_succ']
          exact hF_cont_Ω.comp ih (hF_bij.mapsTo.iterate n)
      exact hiter_cont (m_seq j) |>.mono hK_sub_Ω
    let lift₁ : ball (0 : ℂ) r₁ → ball (0 : ℂ) 1 := fun z ↦
      ⟨unitDiscAutFormula (d⁻¹ * e_F ^ m_seq j) z.val,
        mapsTo_unitDiscAutFormula_ball _ (hU₀_sub (hcb_r₁_U₀ (ball_subset_closedBall z.property)))⟩
    let lift₂ : ball (0 : ℂ) r₁ → ball (0 : ℂ) 1 := fun z ↦
      ⟨ψ_seq j z.val, (hψ_mem z.val (ball_subset_closedBall z.property)).1⟩
    have hlift₁_cont : Continuous lift₁ := Continuous.subtype_mk
      ((continuousOn_unitDiscAutFormula_closedBall _).comp_continuous continuous_subtypeVal
        fun z ↦ ball_subset_closedBall (hU₀_sub (hcb_r₁_U₀ (ball_subset_closedBall z.property)))) _
    have hlift₂_cont : Continuous lift₂ := by
      refine Continuous.subtype_mk ?_ _
      have hp_sub_cont : Continuous (fun z : ball (0 : ℂ) r₁ ↦ p z.val) :=
        hp_diff.continuousOn.comp_continuous continuous_subtypeVal
          fun z ↦ hU₀_sub (hcb_r₁_U₀ (ball_subset_closedBall z.property))
      have hFp_cont : Continuous (fun z : ball (0 : ℂ) r₁ ↦ F^[m_seq j] (p z.val)) :=
        hF_cont.comp_continuous hp_sub_cont fun z ↦ ⟨z.val, ball_subset_closedBall z.property, rfl⟩
      exact (hinv_diff.continuousOn.mono hcb_V₀).comp_continuous hFp_cont
        fun z ↦ hj_cb z.val (ball_subset_closedBall z.property)
    have hcomp_lifts : hmaps.restrict p (ball (0 : ℂ) 1) Ω ∘ lift₁ =
        hmaps.restrict p (ball (0 : ℂ) 1) Ω ∘ lift₂ := by
      ext z
      have hz_b1 : z.val ∈ ball (0 : ℂ) 1 := hU₀_sub (hcb_r₁_U₀ (ball_subset_closedBall z.property))
      have hd_inv_H : d⁻¹ ∈ H := H.inv_mem hd_H
      change p (unitDiscAutFormula (d⁻¹ * e_F ^ m_seq j) z.val) = p (ψ_seq j z.val)
      rw [unitDiscAutFormula_mul d⁻¹ (e_F ^ m_seq j) (ball_subset_closedBall hz_b1),
        (mem_deckRange_iff hp_diff hp_cov d⁻¹).mp hd_inv_H _
          (mapsTo_unitDiscAutFormula_ball (e_F ^ m_seq j) hz_b1),
        he_iter (m_seq j) z.val hz_b1, (hψ_mem z.val (ball_subset_closedBall z.property)).2]
    have hlifts_eq := hp_cov.eq_of_comp_eq hlift₁_cont hlift₂_cont hcomp_lifts
      ⟨0, mem_ball_self hr₁⟩ (Subtype.ext hhj_0)
    exact ⟨d, hd_H, fun z hz ↦ congrArg Subtype.val (congrFun hlifts_eq ⟨z, hz⟩)⟩
  let d_seq : ℕ → TauCeti.unitDiscAut := fun j ↦
    if h : ∀ z ∈ closedBall (0 : ℂ) r₁, F^[m_seq j] (p z) ∈ closedBall y₀ r_v then
      (hex_d j h).choose
    else 1
  have hd_mem : ∀ j, d_seq j ∈ H := fun j ↦ by
    dsimp only [d_seq]
    split_ifs with h
    · exact (hex_d j h).choose_spec.1
    · exact H.one_mem
  let h_seq : ℕ → TauCeti.unitDiscAut := fun j ↦ (d_seq j)⁻¹ * e_F ^ m_seq j
  have hev_eq_ψ : ∀ᶠ j in atTop, ∀ z ∈ ball (0 : ℂ) r₁,
      unitDiscAutFormula (h_seq j) z = ψ_seq j z := by
    filter_upwards [hev_in_cb] with j hj z hz
    dsimp only [h_seq, d_seq]
    split_ifs
    exact (hex_d j hj).choose_spec.2 z hz
  have hunif_h : TendstoUniformlyOn (fun j z ↦ unitDiscAutFormula (h_seq j) z) id
      atTop (ball (0 : ℂ) r₁) :=
    (hunif_ψ.mono ball_subset_closedBall).congr
      (hev_eq_ψ.mono fun j hj _ hz ↦ (hj _ hz).symm)
  have hlu_h : TendstoLocallyUniformlyOn (fun j z ↦ unitDiscAutFormula (h_seq j) z) id
      atTop (ball (0 : ℂ) r₁) :=
    hunif_h.tendstoLocallyUniformlyOn
  have h0_r₁ : (0 : ℂ) ∈ ball (0 : ℂ) r₁ := mem_ball_self hr₁
  have hh0 : Tendsto (fun j ↦ unitDiscAutFormula (h_seq j) 0) atTop (𝓝 0) :=
    hlu_h.tendsto_at h0_r₁
  have hhd_lu : TendstoLocallyUniformlyOn
      (deriv ∘ fun j z ↦ unitDiscAutFormula (h_seq j) z) (deriv id) atTop (ball (0 : ℂ) r₁) :=
    hlu_h.deriv (Eventually.of_forall fun j ↦
      (differentiableOn_unitDiscAutFormula_ball (h_seq j)).mono
        (fun _ hz ↦ hU₀_sub (hcb_r₁_U₀ (ball_subset_closedBall hz)))) isOpen_ball
  have hhd : Tendsto (fun j ↦ deriv (unitDiscAutFormula (h_seq j)) 0) atTop (𝓝 1) := by
    simpa [deriv_id''] using hhd_lu.tendsto_at h0_r₁
  refine ⟨d_seq, hd_mem, hh0, hhd, fun g hg ↦ ?_⟩
  obtain ⟨-, -, hdisc⟩ := deckRange_eq_one_of_fixed_and_discrete hp_diff hp_cov
  obtain ⟨δ₀, hδ₀, hδ₀_one⟩ := hdisc 0 h0_mem
  obtain ⟨hnorm_f, _⟩ := deckRange_conj_mem hp_diff hp_cov hF_bij he_F
  have heF_pow_norm : ∀ (n : ℕ), ∀ e ∈ H, e_F ^ n * e * (e_F ^ n)⁻¹ ∈ H := by
    intro n
    induction n with
    | zero =>
      intro e he
      simpa using he
    | succ n ih =>
      intro e he
      have h1 : e_F ^ (n + 1) * e * (e_F ^ (n + 1))⁻¹ =
          e_F * (e_F ^ n * e * (e_F ^ n)⁻¹) * e_F⁻¹ := by
        rw [pow_succ', mul_inv_rev]
        group
      rw [h1]
      exact hnorm_f _ (ih e he)
  have hcomm_mem : ∀ j, h_seq j * g * (h_seq j)⁻¹ * g⁻¹ ∈ H := fun j ↦ by
    have h1 : h_seq j * g * (h_seq j)⁻¹ =
        (d_seq j)⁻¹ * (e_F ^ m_seq j * g * (e_F ^ m_seq j)⁻¹) * d_seq j := by
      dsimp only [h_seq]
      group
    rw [h1]
    exact H.mul_mem
      (H.mul_mem (H.mul_mem (H.inv_mem (hd_mem j)) (heF_pow_norm (m_seq j) g hg)) (hd_mem j))
      (H.inv_mem hg)
  have htend0 := tendsto_commutator_zero_of_tendsto_zero_deriv_one hh0 hhd g
  filter_upwards [htend0.eventually (Metric.ball_mem_nhds 0 hδ₀)] with j hj
  have hone : h_seq j * g * (h_seq j)⁻¹ * g⁻¹ = 1 := hδ₀_one _ (hcomm_mem j) (mem_ball.mp hj)
  exact mul_inv_eq_one.mp hone

end CoveringLiftAndApprox

/-! ### Section 4: Trivial Deck Subgroup Yields a Siegel Disk -/

section SiegelDiskCase

/-- When the deck subgroup of $p \colon \mathbb{D} \to \Omega$ is trivial, a planar rotation domain
$U = \iota(\Omega)$ of a non-Möbius map $f \in \mathbb{K}$ is a Siegel disk. -/
theorem isSiegelDisk_of_trivial_deck {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) {Ω : Set ℂ}
    (hΩ : Complex.IsHyperbolicDomain Ω)
    (hU : IsInvariantFatouComponent E f (OnePoint.some '' Ω))
    {F p : ℂ → ℂ} (hF_coe : ∀ z ∈ Ω, f (z : OnePoint ℂ) = (F z : OnePoint ℂ))
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    {e_F : TauCeti.unitDiscAut}
    (he_F : ∀ z ∈ ball (0 : ℂ) 1, p (unitDiscAutFormula e_F z) = F (p z))
    {m_seq : ℕ → ℕ} (hm_strict : StrictMono m_seq)
    {d_seq : ℕ → TauCeti.unitDiscAut}
    (hd_mem : ∀ j, d_seq j ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range)
    (hh0 : Tendsto (fun j ↦ unitDiscAutFormula ((d_seq j)⁻¹ * e_F ^ m_seq j) 0) atTop (𝓝 0))
    (htriv : ∀ e ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range, e = 1) :
    IsSiegelDisk E f (OnePoint.some '' Ω) := by
  have hp_bij : BijOn p (ball (0 : ℂ) 1) Ω := by
    refine ⟨hmaps, fun u₁ hu₁ u₂ hu₂ hpu ↦ ?_, fun y hy ↦
      Complex.surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov y hy⟩
    have hreg := Complex.isRegular_restrict_of_isHyperbolicDomain hΩ hp_diff hp_cov
    obtain ⟨γ, hγ⟩ := hreg.exists_apply_eq
      (Subtype.ext hpu :
        hmaps.restrict p (ball (0 : ℂ) 1) Ω ⟨u₁, hu₁⟩ =
          hmaps.restrict p (ball (0 : ℂ) 1) Ω ⟨u₂, hu₂⟩)
    have hγ1 : γ = 1 := Complex.deckToUnitDiscAut_injective hp_diff hp_cov
      ((htriv _ ⟨γ, rfl⟩).trans (map_one _).symm)
    rw [hγ1] at hγ
    exact congrArg Subtype.val hγ
  have heF_ell : IsEllipticUnitDiscAut e_F := by
    by_contra hne_ell
    have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by norm_num)
    have hsub0 : Tendsto (fun j ↦ (unitDiscAutFormula e_F)^[m_seq j] 0) atTop (𝓝 0) :=
      hh0.congr fun j ↦ by
        rw [htriv (d_seq j) (hd_mem j), inv_one, one_mul,
          unitDiscAutFormula_pow e_F (m_seq j) h0_cb]
    rcases trichotomy_of_ne_one
        (fun h1 ↦ hne_ell (isEllipticUnitDiscAut_iff.mpr
          ⟨0, congrArg (fun g : TauCeti.unitDiscAut ↦ (g : Equiv.Perm Complex.UnitDisc) 0) h1⟩))
        with hell | hhyp | hpar
    · exact hne_ell hell
    · obtain ⟨pq, ⟨_, _, _, _, _, _, hlu, _, _, _⟩, _⟩ :=
        existsUnique_attracting_repelling_of_isHyperbolicUnitDiscAut hhyp
      have hfull0 : Tendsto (fun n ↦ (unitDiscAutFormula e_F)^[n] 0) atTop (𝓝 (pq.1 : ℂ)) :=
        hlu.tendsto_at (mem_ball_self one_pos)
      exact pq.1.coe_ne_zero
        (tendsto_nhds_unique (hfull0.comp hm_strict.tendsto_atTop) hsub0)
    · obtain ⟨q, ⟨_, _, _, _, hlu, _, _⟩, _⟩ := existsUnique_fixedPt_of_isParabolicUnitDiscAut hpar
      have hfull0 : Tendsto (fun n ↦ (unitDiscAutFormula e_F)^[n] 0) atTop (𝓝 (q : ℂ)) :=
        hlu.tendsto_at (mem_ball_self one_pos)
      exact q.coe_ne_zero
        (tendsto_nhds_unique (hfull0.comp hm_strict.tendsto_atTop) hsub0)
  obtain ⟨z_fix, hz_fix⟩ := isEllipticUnitDiscAut_iff.mp heF_ell
  let g_c : TauCeti.unitDiscAut := unitDiscAutEquivProd.symm (1, z_fix)
  have hgc_z : (g_c : Equiv.Perm Complex.UnitDisc) z_fix = 0 := by simp [g_c]
  have hgc_inv0 : ((g_c⁻¹ : TauCeti.unitDiscAut) : Equiv.Perm Complex.UnitDisc) 0 = z_fix := by
    have h1 : g_c⁻¹ * g_c = 1 := inv_mul_cancel g_c
    have h0 := congrArg (fun g : TauCeti.unitDiscAut ↦ (g : Equiv.Perm Complex.UnitDisc) z_fix) h1
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hgc_z, Subgroup.coe_one, Equiv.Perm.one_apply] at h0
    exact h0
  let e_rot : TauCeti.unitDiscAut := g_c * e_F * g_c⁻¹
  have herot_0 : (e_rot : Equiv.Perm Complex.UnitDisc) 0 = 0 := by
    dsimp only [e_rot]
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hgc_inv0, hz_fix, hgc_z]
  have ha_rot : (unitDiscAutEquivProd e_rot).2 = 0 := by
    rw [TauCeti.unitDiscAutEquivProd_apply_snd]
    exact (Equiv.symm_apply_eq _).mpr herot_0.symm
  let u : Circle := (unitDiscAutEquivProd e_rot).1
  have herot_form : ∀ w : ℂ, unitDiscAutFormula e_rot w = (u : ℂ) * w := fun w ↦ by
    rw [unitDiscAutFormula_apply, ha_rot, Complex.UnitDisc.coe_zero]
    simp [u]
  let θ : ℝ := (u : ℂ).arg / (2 * Real.pi)
  have hu_exp : (u : ℂ) = Complex.exp (2 * Real.pi * θ * Complex.I) := by
    have hnorm := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hnorm
    have harg : ((u : ℂ).arg : ℂ) * Complex.I = 2 * Real.pi * θ * Complex.I := by
      dsimp only [θ]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast Real.two_pi_pos.ne'
      push_cast
      field_simp [hpi]
    rw [← harg]
    exact hnorm.symm
  let φ_plan : ℂ → ℂ := fun w ↦ p (unitDiscAutFormula g_c⁻¹ w)
  let φ : ℂ → OnePoint ℂ := fun w ↦ (φ_plan w : OnePoint ℂ)
  have hφ_plan_bij : BijOn φ_plan (ball (0 : ℂ) 1) Ω :=
    hp_bij.comp (bijOn_unitDiscAutFormula_ball g_c⁻¹)
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) (OnePoint.some '' Ω) :=
    (OnePoint.coe_injective.injOn.bijOn_image).comp hφ_plan_bij
  have hφ_plan_diff : DifferentiableOn ℂ φ_plan (ball (0 : ℂ) 1) :=
    hp_diff.comp (differentiableOn_unitDiscAutFormula_ball g_c⁻¹)
      (mapsTo_unitDiscAutFormula_ball g_c⁻¹)
  have hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (ball (0 : ℂ) 1) := fun w hw ↦
    (OnePoint.mdifferentiableAt_coe_comp_iff.mpr (mdifferentiableAt_iff_differentiableAt.mpr
      ((hφ_plan_diff w hw).differentiableAt (isOpen_ball.mem_nhds hw)))).mdifferentiableWithinAt
  have hconj : ∀ w ∈ ball (0 : ℂ) 1,
      f (φ w) = φ (Complex.exp (2 * Real.pi * θ * Complex.I) * w) := fun w hw ↦ by
    have hw_cb : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hw
    have hg_inv_b : unitDiscAutFormula g_c⁻¹ w ∈ ball (0 : ℂ) 1 :=
      mapsTo_unitDiscAutFormula_ball g_c⁻¹ hw
    have heF_eq : unitDiscAutFormula e_F (unitDiscAutFormula g_c⁻¹ w) =
        unitDiscAutFormula g_c⁻¹ (unitDiscAutFormula e_rot w) := by
      have heq : e_F * g_c⁻¹ = g_c⁻¹ * e_rot := by simp [e_rot, mul_assoc]
      rw [← unitDiscAutFormula_mul e_F g_c⁻¹ hw_cb, heq,
        unitDiscAutFormula_mul g_c⁻¹ e_rot hw_cb]
    dsimp only [φ, φ_plan]
    rw [hF_coe _ (hφ_plan_bij.mapsTo hw), ← he_F _ hg_inv_b, heF_eq, herot_form w, hu_exp]
  have hθ_irr : Irrational θ := by
    refine irrational_of_forall_pow_exp_two_pi_ne_one fun N hN hpow1 ↦ ?_
    let lam : ℂ := Complex.exp (2 * Real.pi * θ * Complex.I)
    have hconj_lam : ∀ w ∈ ball (0 : ℂ) 1, f (φ w) = φ (lam * w) := hconj
    have hrot_iter : ∀ n : ℕ, ∀ w ∈ ball (0 : ℂ) 1,
        f^[n] (φ w) = φ (lam ^ n * w) := by
      intro n
      induction n with
      | zero =>
        intro w _
        simp
      | succ n ih =>
        intro w hw
        have hlam_norm : ‖lam‖ = 1 := by
          dsimp only [lam]
          rw [← hu_exp, Circle.norm_coe]
        have hnw : lam ^ n * w ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, norm_pow, hlam_norm, one_pow, one_mul]
          exact mem_ball_zero_iff.mp hw
        rw [Function.iterate_succ_apply', ih w hw, hconj_lam _ hnw, pow_succ', mul_assoc]
    have h0_U : φ 0 ∈ OnePoint.some '' Ω := hφ_bij.mapsTo (mem_ball_self one_pos)
    have hU_dom : OnePoint.some '' Ω ⊆ iterateDom E f N := fun x hx ↦
      mem_iterateDom_iff.mpr fun j _ ↦
        (isNormalIterateOn_sphereFatouSet E f).mapsTo_iterate j (hU.1.subset_sphereFatouSet hx)
    have hU_open : IsOpen (OnePoint.some '' Ω) := by
      have heq : OnePoint.some '' Ω = OnePoint.affineChart.symm '' Ω := by
        ext x
        simp [OnePoint.affineChart_symm_apply]
      rw [heq]
      exact OnePoint.affineChart.symm.isOpen_image_of_subset_source hΩ.isOpen fun _ _ ↦ by simp
    refine hf.not_eventuallyEq_iterate_id hnm hN (hU_dom h0_U) ?_
    filter_upwards [hU_open.mem_nhds h0_U] with x hx
    obtain ⟨w, hw, rfl⟩ := hφ_bij.surjOn hx
    have hpow_lam : lam ^ N = 1 := hpow1
    rw [hrot_iter N w hw, hpow_lam, one_mul]
    rfl
  exact ⟨hU, φ, θ, hθ_irr, hφ_bij, hφ_md, hconj⟩

end SiegelDiskCase

/-! ### Section 5: Discrete Additive Subgroups and Punctured-Disc Obstruction -/

section NonTrivialDeckPreliminaries

/-- Every discrete additive subgroup $S \le \mathbb{R}$ containing a positive element is generated
by a unique minimal positive element $a > 0$. -/
lemma exists_pos_generator_of_discrete_addSubgroup (S : AddSubgroup ℝ)
    (hex_pos : ∃ t₀ ∈ S, 0 < t₀) (hdisc : ∃ δ > 0, ∀ t ∈ S, |t| < δ → t = 0) :
    ∃ a > 0, a ∈ S ∧ ∀ t : ℝ, t ∈ S ↔ ∃ n : ℤ, t = (n : ℝ) * a := by
  obtain ⟨t₀, ht₀_S, ht₀_pos⟩ := hex_pos
  obtain ⟨δ, hδ, hδ_zero⟩ := hdisc
  let P : Set ℝ := {t : ℝ | t ∈ S ∧ 0 < t}
  have hP_ne : P.Nonempty := ⟨t₀, ht₀_S, ht₀_pos⟩
  have hP_lb : ∀ t ∈ P, δ ≤ t := fun t ht ↦ by
    by_contra hlt
    push Not at hlt
    have habs : |t| < δ := by rwa [abs_of_pos ht.2]
    exact ht.2.ne' (hδ_zero t ht.1 habs)
  have hP_bdd : BddBelow P := ⟨δ, hP_lb⟩
  let a : ℝ := sInf P
  have hδ_le_a : δ ≤ a := le_csInf hP_ne hP_lb
  have ha_pos : 0 < a := hδ.trans_le hδ_le_a
  have ha_P : a ∈ P := by
    by_contra ha_notP
    obtain ⟨t₁, ht₁_P, ht₁_lt⟩ := exists_lt_of_csInf_lt hP_ne (lt_add_of_pos_right a hδ)
    have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne (csInf_le hP_bdd ht₁_P) fun heq ↦
      ha_notP (heq ▸ ht₁_P)
    obtain ⟨t₂, ht₂_P, ht₂_lt⟩ := exists_lt_of_csInf_lt hP_ne ha_lt_t₁
    have ha_le_t₂ : a ≤ t₂ := csInf_le hP_bdd ht₂_P
    have hdiff_S : t₁ - t₂ ∈ S := S.sub_mem ht₁_P.1 ht₂_P.1
    have hdiff_pos : 0 < t₁ - t₂ := sub_pos.mpr ht₂_lt
    have hdiff_lt : |t₁ - t₂| < δ := by
      rw [abs_of_pos hdiff_pos]
      linarith
    exact hdiff_pos.ne' (hδ_zero (t₁ - t₂) hdiff_S hdiff_lt)
  refine ⟨a, ha_pos, ha_P.1, fun t ↦ ⟨fun ht ↦ ?_, ?_⟩⟩
  · let n : ℤ := ⌊t / a⌋
    let r_t : ℝ := t - (n : ℝ) * a
    have hna_S : (n : ℝ) * a ∈ S := by
      rw [← zsmul_eq_mul]
      exact S.zsmul_mem ha_P.1 n
    have hrt_S : r_t ∈ S := S.sub_mem ht hna_S
    have hle1 : (n : ℝ) ≤ t / a := Int.floor_le (t / a)
    have hlt2 : t / a < (n : ℝ) + 1 := Int.lt_floor_add_one (t / a)
    have hrt_nn : 0 ≤ r_t := by
      have hm := (le_div_iff₀ ha_pos).mp hle1
      dsimp only [r_t]
      linarith
    have hrt_lt : r_t < a := by
      have hm := (div_lt_iff₀ ha_pos).mp hlt2
      dsimp only [r_t]
      linarith
    have hrt_zero : r_t = 0 := by
      by_contra hne0
      have hrt_pos : 0 < r_t := lt_of_le_of_ne hrt_nn (Ne.symm hne0)
      have ha_le_rt : a ≤ r_t := csInf_le hP_bdd ⟨hrt_S, hrt_pos⟩
      linarith
    exact ⟨n, sub_eq_zero.mp hrt_zero⟩
  · rintro ⟨n, rfl⟩
    rw [← zsmul_eq_mul]
    exact S.zsmul_mem ha_P.1 n

/-- No invariant planar Fatou component $U = \iota(\Omega)$ of a non-Möbius map $f \in \mathbb{K}$
is biholomorphic to the punctured unit disc $\mathbb{D} \setminus \{0\}$. -/
lemma not_bijOn_punctured_ball_fatouComponent_planar {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f)
    {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hU : IsInvariantFatouComponent E f (OnePoint.some '' Ω))
    {φ_plan : ℂ → ℂ} (hφ_plan_bij : BijOn φ_plan (ball (0 : ℂ) 1 \ {0}) Ω)
    (hφ_plan_diff : DifferentiableOn ℂ φ_plan (ball (0 : ℂ) 1 \ {0})) :
    False := by
  let φ : ℂ → OnePoint ℂ := fun w ↦ (φ_plan w : OnePoint ℂ)
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1 \ {0}) (OnePoint.some '' Ω) :=
    (OnePoint.coe_injective.injOn.bijOn_image).comp hφ_plan_bij
  have hpunc_open : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (ball (0 : ℂ) 1 \ {0}) := fun w hw ↦
    (OnePoint.mdifferentiableAt_coe_comp_iff.mpr (mdifferentiableAt_iff_differentiableAt.mpr
      ((hφ_plan_diff w hw).differentiableAt (hpunc_open.mem_nhds hw)))).mdifferentiableWithinAt
  have hJ_inf : (sphereJuliaSet E f).Infinite := hf.infinite_sphereJuliaSet hnm
  let embJ := hJ_inf.natEmbedding (sphereJuliaSet E f)
  let q₁ : OnePoint ℂ := (embJ 0).val
  let q₂ : OnePoint ℂ := (embJ 1).val
  let q₃ : OnePoint ℂ := (embJ 2).val
  have hq12 : q₁ ≠ q₂ := fun h ↦ (by decide : (0 : ℕ) ≠ 1) (embJ.injective (Subtype.ext h))
  have hq13 : q₁ ≠ q₃ := fun h ↦ (by decide : (0 : ℕ) ≠ 2) (embJ.injective (Subtype.ext h))
  have hq23 : q₂ ≠ q₃ := fun h ↦ (by decide : (1 : ℕ) ≠ 2) (embJ.injective (Subtype.ext h))
  have hq₁_J : q₁ ∈ sphereJuliaSet E f := (embJ 0).property
  have hq₂_J : q₂ ∈ sphereJuliaSet E f := (embJ 1).property
  have hq₃_J : q₃ ∈ sphereJuliaSet E f := (embJ 2).property
  have homit : ∀ w ∈ ball (0 : ℂ) 1 \ {0}, φ w ≠ q₁ ∧ φ w ≠ q₂ ∧ φ w ≠ q₃ := fun w hw ↦ by
    have hφU : φ w ∈ sphereFatouSet E f := hU.1.subset_sphereFatouSet (hφ_bij.mapsTo hw)
    exact ⟨fun h ↦ hq₁_J (h ▸ hφU), fun h ↦ hq₂_J (h ▸ hφU), fun h ↦ hq₃_J (h ▸ hφU)⟩
  obtain ⟨Φ_ext, hΦ_md, hΦ_eq⟩ :=
    exists_mdifferentiableOn_extension_of_omits_three
      (by norm_num : (0 : ℝ) < 1)
      (by simpa using hφ_md) hq12 hq13 hq23
      (by simpa using homit)
  let z_seq : ℕ → ℂ := fun n ↦ (1 / ((n : ℝ) + 2) : ℂ)
  have hz_punc : ∀ n : ℕ, z_seq n ∈ ball (0 : ℂ) 1 \ {0} := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
    refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
    · simp only [z_seq, one_div, norm_inv]
      have hn_eq : ‖(((n : ℝ) : ℂ) + 2)‖ = (n : ℝ) + 2 := by
        exact_mod_cast abs_of_pos hpos
      rw [hn_eq]
      simpa [one_div] using hlt
    · simp only [z_seq, mem_singleton_iff, one_div, inv_eq_zero]
      exact_mod_cast hpos.ne'
  have hz_lim0 : Tendsto z_seq atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
    simpa only [Function.comp_def, z_seq, one_div, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_zero] using hc
  have hΦ_z_lim : Tendsto (fun n ↦ φ (z_seq n)) atTop (𝓝 (Φ_ext 0)) := by
    have hcont0 : ContinuousAt Φ_ext 0 :=
      ((hΦ_md 0 (mem_ball_self one_pos)).mdifferentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
    exact (hcont0.tendsto.comp hz_lim0).congr fun n ↦ hΦ_eq (hz_punc n)
  have hΦ0_cl : Φ_ext 0 ∈ closure (OnePoint.some '' Ω) :=
    mem_closure_of_tendsto hΦ_z_lim (Eventually.of_forall fun n ↦ hφ_bij.mapsTo (hz_punc n))
  have hΦ0_notU : Φ_ext 0 ∉ OnePoint.some '' Ω := by
    rintro ⟨y₀, hy₀Ω, hy₀_eq⟩
    have hinv_diff : DifferentiableOn ℂ (Function.invFunOn φ_plan (ball (0 : ℂ) 1 \ {0})) Ω := by
      rw [← hφ_plan_bij.image_eq]
      exact DifferentiableOn.invFunOn hφ_plan_diff hpunc_open hφ_plan_bij.injOn
    have hplan_lim : Tendsto (fun n ↦ φ_plan (z_seq n)) atTop (𝓝 y₀) := by
      have hcoe_lim : Tendsto (OnePoint.some ∘ fun n ↦ φ_plan (z_seq n))
          atTop (𝓝 (OnePoint.some y₀)) := by
        change Tendsto (fun n ↦ φ (z_seq n)) atTop (𝓝 (y₀ : OnePoint ℂ))
        rw [hy₀_eq]
        exact hΦ_z_lim
      exact OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.mpr hcoe_lim
    have hinv_cont : ContinuousAt (Function.invFunOn φ_plan (ball (0 : ℂ) 1 \ {0})) y₀ :=
      hinv_diff.continuousOn.continuousAt (hΩo.mem_nhds hy₀Ω)
    have hleft_lim : Tendsto z_seq atTop
        (𝓝 (Function.invFunOn φ_plan (ball (0 : ℂ) 1 \ {0}) y₀)) :=
      (hinv_cont.tendsto.comp hplan_lim).congr fun n ↦
        hφ_plan_bij.injOn.leftInvOn_invFunOn (hz_punc n)
    obtain ⟨w₀, hw₀_punc, rfl⟩ := hφ_plan_bij.surjOn hy₀Ω
    have hw₀_eq : Function.invFunOn φ_plan (ball (0 : ℂ) 1 \ {0}) (φ_plan w₀) = w₀ :=
      hφ_plan_bij.injOn.leftInvOn_invFunOn hw₀_punc
    rw [hw₀_eq] at hleft_lim
    exact hw₀_punc.2 (tendsto_nhds_unique hleft_lim hz_lim0)
  have hΦ0_J : Φ_ext 0 ∈ sphereJuliaSet E f :=
    hU.1.frontier_subset_sphereJuliaSet ⟨hΦ0_cl, fun hint ↦ hΦ0_notU (interior_subset hint)⟩
  have hΦ_md_nhds : ∀ᶠ z in 𝓝 (0 : ℂ), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ_ext z :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun z hz ↦
      (hΦ_md z hz).mdifferentiableAt (isOpen_ball.mem_nhds hz)
  have hΦ_nc : ¬ EventuallyConst Φ_ext (𝓝 0) := by
    intro hconst
    obtain ⟨c₀, hc₀⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
    obtain ⟨r, hr, hball_r⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hc₀.and (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
    let w₁ : ℂ := ((r / 2 : ℝ) : ℂ)
    let w₂ : ℂ := ((r / 3 : ℝ) : ℂ)
    have hw₁_r : w₁ ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      simp only [w₁, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
      linarith
    have hw₂_r : w₂ ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      simp only [w₂, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 3)]
      linarith
    have hw₁_p : w₁ ∈ ball (0 : ℂ) 1 \ {0} := ⟨ball_subset_ball (by norm_num) (hball_r hw₁_r).2, by
      simp only [w₁, mem_singleton_iff, Complex.ofReal_eq_zero]
      linarith⟩
    have hw₂_p : w₂ ∈ ball (0 : ℂ) 1 \ {0} := ⟨ball_subset_ball (by norm_num) (hball_r hw₂_r).2, by
      simp only [w₂, mem_singleton_iff, Complex.ofReal_eq_zero]
      linarith⟩
    have hw₁_eq : φ w₁ = c₀ := (hΦ_eq hw₁_p).symm.trans (hball_r hw₁_r).1
    have hw₂_eq : φ w₂ = c₀ := (hΦ_eq hw₂_p).symm.trans (hball_r hw₂_r).1
    have heq_w : w₁ = w₂ := hφ_bij.injOn hw₁_p hw₂_p (hw₁_eq.trans hw₂_eq.symm)
    have hr_eq : r / 2 = r / 3 := Complex.ofReal_injective heq_w
    linarith
  have hmap_nhds : Φ_ext '' ball (0 : ℂ) 1 ∈ 𝓝 (Φ_ext 0) :=
    (TauCeti.RiemannSurface.nhds_le_map_nhds_of_not_eventuallyConst hΦ_md_nhds hΦ_nc)
      (mem_map.mpr (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self one_pos))
        (subset_preimage_image Φ_ext _)))
  obtain ⟨W₀, hW₀_sub, hW₀_open, hΦ0_W₀⟩ := _root_.mem_nhds_iff.mp hmap_nhds
  have hsub_sing : W₀ ∩ sphereJuliaSet E f ⊆ {Φ_ext 0} := by
    rintro y ⟨hyW₀, hyJ⟩
    obtain ⟨z, hz_b, rfl⟩ := hW₀_sub hyW₀
    by_cases hz0 : z = 0
    · rw [hz0]
      rfl
    · exfalso
      have hzp : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hz_b, hz0⟩
      rw [hΦ_eq hzp] at hyJ
      exact hyJ (hU.1.subset_sphereFatouSet (hφ_bij.mapsTo hzp))
  exact hf.not_countable_inter_sphereJuliaSet hnm hW₀_open ⟨Φ_ext 0, hΦ0_W₀, hΦ0_J⟩
    ((countable_singleton _).mono hsub_sing)

end NonTrivialDeckPreliminaries

end Dynamics
