module

public import PaperLib.Dynamics.Complex.ClassKClassification.PlanarUniformization

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Topology.Covering.Homeomorph

/-!
# Classification of Planar Rotation Domains into Siegel Disks and Herman Rings

Completes the uniformization classification of invariant planar rotation domains $U = \iota(\Omega)$
for non-Möbius maps $f \in \mathbb{K}$:

1. **Parabolic deck exclusion** (`not_isParabolicUnitDiscAut_deck`): if the deck subgroup
   $H \le \mathrm{Aut}(\mathbb{D})$ of $p \colon \mathbb{D} \to \Omega$ contains a parabolic
   automorphism, eventual centralization by $h_j = d_j^{-1} e_F^{m_j} \ne 1$ forces $H$ to be a
   discrete infinite cyclic subgroup of the parabolic one-parameter group, yielding a
   biholomorphism $\mathbb{D} \setminus \{0\} \to U$ that extends holomorphically across $0$ by
   Great Picard and isolates $\Phi(0) \in \mathcal{J}(E, f)$, contradicting perfection of
   $\mathcal{J}(E, f)$.
2. **Hyperbolic deck subgroup yields a Herman ring**
   (`isHermanRing_of_isHyperbolicUnitDiscAut_deck`): if $H$ contains a hyperbolic automorphism,
   $H$ is conjugate to the discrete dilation subgroup $\langle z \mapsto a_0^n z \rangle$ on
   $\mathbb{H}$ ($a_0 > 1$); normalization of $H$ together with non-identity of $f^{[2]}$ rules out
   boundary fixed-point swapping, so $e_F$ acts as a positive scaling $\lambda_F > 0$ and descends
   via `Fuchsian.annulusToFunnel` to an irrational rotation on $\{r < \lVert w \rVert < 1\}$.
3. **Main classification theorem**
   (`Dynamics.isSiegelDisk_or_isHermanRing_of_planar_rotation`): every invariant planar Fatou
   component admitting a holomorphic bijection $F \colon \Omega \to \Omega$ with
   $F^{[m_j]} \to \mathrm{id}$ locally uniformly on $\Omega$ is either a Siegel disk or a Herman
   ring.

## Main declarations

* `Dynamics.isSiegelDisk_or_isHermanRing_of_planar_rotation`
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set TauCeti TauCeti.unitDiscAut Topology
open scoped ComplexConjugate ContDiff Manifold OnePoint

/-! ### Section 1: Discrete Subgroups of $\mathbb{R}$ and Exclusion of Parabolic Deck Elements -/

section ParabolicExclusion

private lemma exists_eq_parabolicUnitDiscAut_of_comm {β₀ : ℝ} (hβ₀ : β₀ ≠ 0)
    {h : TauCeti.unitDiscAut}
    (hcomm : h * parabolicUnitDiscAut β₀ = parabolicUnitDiscAut β₀ * h) :
    ∃ β : ℝ, h = parabolicUnitDiscAut β := by
  by_cases hh1 : h = 1
  · exact ⟨0, hh1.trans parabolicUnitDiscAut_zero.symm⟩
  · obtain ⟨_, _, hfix_g₀⟩ := isParabolicUnitDiscAut_parabolicUnitDiscAut hβ₀
    have hg₀_1 : unitDiscAutBoundaryPerm (parabolicUnitDiscAut β₀) 1 = 1 :=
      Subtype.ext (by
        rw [coe_unitDiscAutBoundaryPerm_apply, Circle.coe_one]
        exact (hfix_g₀ 1 (mem_closedBall_zero_iff.mpr norm_one.le)).mpr rfl)
    have hh_fix1 : unitDiscAutBoundaryPerm h 1 = 1 := by
      have hc := congrArg (fun e ↦ unitDiscAutBoundaryPerm e 1) hcomm.symm
      rw [unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hg₀_1] at hc
      have hc_val := congrArg Subtype.val hc
      rw [coe_unitDiscAutBoundaryPerm_apply] at hc_val
      have heq1 := (hfix_g₀ _ (sphere_subset_closedBall
          (unitDiscAutBoundaryPerm h 1).property)).mp hc_val
      exact Circle.ext heq1
    rcases trichotomy_of_ne_one hh1 with hell | hhyp | hpar
    · obtain ⟨z₀, hz₀⟩ := isEllipticUnitDiscAut_iff.mp hell
      exact absurd (eq_one_of_fixedPt_unitDisc_of_fixedPt_boundary hz₀ hh_fix1) hh1
    · exfalso
      obtain ⟨pq, ⟨hp_f, _, hq_f, _, hpq, hfix_h, _, _, _, _⟩, _⟩ :=
        existsUnique_attracting_repelling_of_isHyperbolicUnitDiscAut hhyp
      have hex_w₂ : ∃ w₂ : Circle, w₂ ≠ 1 ∧ unitDiscAutBoundaryPerm h w₂ = w₂ := by
        by_cases hp1 : pq.1 = 1
        · exact ⟨pq.2, fun hq1 ↦ hpq (hp1.trans hq1.symm), hq_f⟩
        · exact ⟨pq.1, hp1, hp_f⟩
      obtain ⟨w₂, hw₂_ne1, hw₂_fix⟩ := hex_w₂
      let w₂' : Circle := unitDiscAutBoundaryPerm (parabolicUnitDiscAut β₀) w₂
      have hw₂'_fix_h : unitDiscAutBoundaryPerm h w₂' = w₂' := by
        have hc := congrArg (fun e ↦ unitDiscAutBoundaryPerm e w₂) hcomm
        rw [unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply, hw₂_fix] at hc
        exact hc
      have hw₂'_ne1 : w₂' ≠ 1 := by
        rw [← hg₀_1]
        exact (unitDiscAutBoundaryPerm (parabolicUnitDiscAut β₀)).injective.ne hw₂_ne1
      have hw₂'_eq_w₂ : w₂' = w₂ := by
        have hw₂_c := (hfix_h (w₂ : ℂ) (sphere_subset_closedBall w₂.property)).mp
          (by simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hw₂_fix)
        have hw₂'_c := (hfix_h (w₂' : ℂ) (sphere_subset_closedBall w₂'.property)).mp
          (by simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hw₂'_fix_h)
        rcases hw₂_c with h1 | h1
        · rcases hw₂'_c with h2 | h2
          · exact Circle.ext (h2.trans h1.symm)
          · have hp1 : pq.2 = 1 := by
              have h1_c := (hfix_h 1 (mem_closedBall_zero_iff.mpr norm_one.le)).mp
                (by simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hh_fix1)
              rcases h1_c with ha | hb
              · exact absurd (Circle.ext (h1.trans ha.symm)) hw₂_ne1
              · exact Circle.ext hb.symm
            exact absurd (Circle.ext (h2.trans (congrArg Subtype.val hp1))) hw₂'_ne1
        · rcases hw₂'_c with h2 | h2
          · have hp1 : pq.1 = 1 := by
              have h1_c := (hfix_h 1 (mem_closedBall_zero_iff.mpr norm_one.le)).mp
                (by simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hh_fix1)
              rcases h1_c with ha | hb
              · exact Circle.ext ha.symm
              · exact absurd (Circle.ext (h1.trans hb.symm)) hw₂_ne1
            exact absurd (Circle.ext (h2.trans (congrArg Subtype.val hp1))) hw₂'_ne1
          · exact Circle.ext (h2.trans h1.symm)
      have hw₂_g₀ : unitDiscAutFormula (parabolicUnitDiscAut β₀) (w₂ : ℂ) = (w₂ : ℂ) := by
        simpa [w₂', coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hw₂'_eq_w₂
      exact hw₂_ne1 (Circle.ext ((hfix_g₀ (w₂ : ℂ)
          (sphere_subset_closedBall w₂.property)).mp hw₂_g₀))
    · obtain ⟨β, _, hβ_eq⟩ := exists_eq_parabolicUnitDiscAut_of_fixes_one hpar hh_fix1
      exact ⟨β, hβ_eq⟩

private lemma h_seq_ne_one_of_strictMono {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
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
    (hd_mem : ∀ j, d_seq j ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range) :
    ∀ j ≥ 1, (d_seq j)⁻¹ * e_F ^ m_seq j ≠ 1 := fun j hj h1 ↦ by
  have hm_ge1 : 1 ≤ m_seq j := by
    have hlt : m_seq 0 < m_seq j := hm_strict (by omega)
    omega
  have heF_eq_d : e_F ^ m_seq j = d_seq j := (inv_mul_eq_one.mp h1).symm
  have hiter_f : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) 1,
      f^[n] ((p z : ℂ) : OnePoint ℂ) = ((p (unitDiscAutFormula (e_F ^ n) z) : ℂ) : OnePoint ℂ) :=
    fun n ↦ by
      induction n with
      | zero =>
        intro z _
        simp
      | succ n ih =>
        intro z hz
        rw [Function.iterate_succ_apply', ih z hz,
          hF_coe _ (hmaps (mapsTo_unitDiscAutFormula_ball (e_F ^ n) hz)),
          ← he_F _ (mapsTo_unitDiscAutFormula_ball (e_F ^ n) hz),
          ← unitDiscAutFormula_mul e_F (e_F ^ n) (ball_subset_closedBall hz), ← pow_succ']
  have h0_U : ((p 0 : ℂ) : OnePoint ℂ) ∈ OnePoint.some '' Ω :=
    ⟨p 0, hmaps (mem_ball_self one_pos), rfl⟩
  have hU_dom : OnePoint.some '' Ω ⊆ iterateDom E f (m_seq j) := fun x hx ↦
    mem_iterateDom_iff.mpr fun i _ ↦
      (isNormalIterateOn_sphereFatouSet E f).mapsTo_iterate i (hU.1.subset_sphereFatouSet hx)
  have hU_open : IsOpen (OnePoint.some '' Ω) := by
    have heq : OnePoint.some '' Ω = OnePoint.affineChart.symm '' Ω := by
      ext x
      simp [OnePoint.affineChart_symm_apply]
    rw [heq]
    exact OnePoint.affineChart.symm.isOpen_image_of_subset_source hΩ.isOpen fun _ _ ↦ by simp
  refine hf.not_eventuallyEq_iterate_id hnm hm_ge1 (hU_dom h0_U) ?_
  filter_upwards [hU_open.mem_nhds h0_U] with x hx
  obtain ⟨y, hyΩ, rfl⟩ := hx
  obtain ⟨z, hz, rfl⟩ := Complex.surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov y hyΩ
  rw [hiter_f (m_seq j) z hz, heF_eq_d,
    (mem_deckRange_iff hp_diff hp_cov (d_seq j)).mp (hd_mem j) z hz]
  rfl

private lemma not_isParabolicUnitDiscAut_deck {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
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
    (hcomm_ev : ∀ g ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range,
      ∀ᶠ j in atTop,
        ((d_seq j)⁻¹ * e_F ^ m_seq j) * g * ((d_seq j)⁻¹ * e_F ^ m_seq j)⁻¹ = g)
    {g₀ : TauCeti.unitDiscAut}
    (hg₀_H : g₀ ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range)
    (hg₀_par : IsParabolicUnitDiscAut g₀) :
    False := by
  let H : Subgroup TauCeti.unitDiscAut := (Complex.deckToUnitDiscAut hp_diff hp_cov).range
  let h_seq : ℕ → TauCeti.unitDiscAut := fun j ↦ (d_seq j)⁻¹ * e_F ^ m_seq j
  have h_seq_ne1 := h_seq_ne_one_of_strictMono hf hnm hΩ hU hF_coe hp_diff hp_cov he_F hm_strict
    hd_mem
  obtain ⟨c, hc_par, hc_1⟩ := exists_conj_fixing_one_of_isParabolicUnitDiscAut hg₀_par
  obtain ⟨β₀, hβ₀, hg₀_conj⟩ := exists_eq_parabolicUnitDiscAut_of_fixes_one hc_par hc_1
  let H' : Subgroup TauCeti.unitDiscAut := Subgroup.map (MulAut.conj c).toMonoidHom H
  have hH'_par : ∀ g' ∈ H', ∃ β : ℝ, g' = parabolicUnitDiscAut β := by
    rintro _ ⟨e, he_H, rfl⟩
    obtain ⟨j, hj_ge1, hj_g₀, hj_e⟩ := ((eventually_ge_atTop 1).and
      ((hcomm_ev g₀ hg₀_H).and (hcomm_ev e he_H))).exists
    have hcomm_hj_g₀ : (c * h_seq j * c⁻¹) * parabolicUnitDiscAut β₀ =
        parabolicUnitDiscAut β₀ * (c * h_seq j * c⁻¹) := by
      rw [← hg₀_conj]
      have h1 : h_seq j * g₀ = g₀ * h_seq j := mul_inv_eq_iff_eq_mul.mp hj_g₀
      calc (c * h_seq j * c⁻¹) * (c * g₀ * c⁻¹)
          = c * (h_seq j * g₀) * c⁻¹ := by group
        _ = c * (g₀ * h_seq j) * c⁻¹ := by rw [h1]
        _ = (c * g₀ * c⁻¹) * (c * h_seq j * c⁻¹) := by group
    obtain ⟨β_j, hβ_j_eq⟩ := exists_eq_parabolicUnitDiscAut_of_comm hβ₀ hcomm_hj_g₀
    have hβ_j_ne0 : β_j ≠ 0 := fun h0 ↦ by
      rw [h0, parabolicUnitDiscAut_zero] at hβ_j_eq
      exact h_seq_ne1 j hj_ge1 (by
        have hc_inv := congrArg (fun x ↦ c⁻¹ * x * c) hβ_j_eq
        simpa [mul_assoc] using hc_inv)
    have hcomm_e_hj : (c * e * c⁻¹) * parabolicUnitDiscAut β_j =
        parabolicUnitDiscAut β_j * (c * e * c⁻¹) := by
      rw [← hβ_j_eq]
      have h1 : h_seq j * e = e * h_seq j := mul_inv_eq_iff_eq_mul.mp hj_e
      calc (c * e * c⁻¹) * (c * h_seq j * c⁻¹)
          = c * (e * h_seq j) * c⁻¹ := by group
        _ = c * (h_seq j * e) * c⁻¹ := by rw [h1]
        _ = (c * h_seq j * c⁻¹) * (c * e * c⁻¹) := by group
    exact exists_eq_parabolicUnitDiscAut_of_comm hβ_j_ne0 hcomm_e_hj
  let S_β : AddSubgroup ℝ :=
    { carrier := {β : ℝ | parabolicUnitDiscAut β ∈ H'}
      zero_mem' := by
        change parabolicUnitDiscAut 0 ∈ H'
        rw [parabolicUnitDiscAut_zero]
        exact H'.one_mem
      add_mem' := fun {b₁ b₂} hb₁ hb₂ ↦ by
        change parabolicUnitDiscAut (b₁ + b₂) ∈ H'
        rw [parabolicUnitDiscAut_add]
        exact H'.mul_mem hb₁ hb₂
      neg_mem' := fun {b} hb ↦ by
        change parabolicUnitDiscAut (-b) ∈ H'
        have hinv : parabolicUnitDiscAut (-b) = (parabolicUnitDiscAut b)⁻¹ := by
          apply mul_left_cancel (a := parabolicUnitDiscAut b)
          rw [← parabolicUnitDiscAut_add, add_neg_cancel, parabolicUnitDiscAut_zero, mul_inv_cancel]
        rw [hinv]
        exact H'.inv_mem hb }
  have hex_pos_β : ∃ b ∈ S_β, 0 < b := by
    have hb₀_mem : β₀ ∈ S_β := by
      change parabolicUnitDiscAut β₀ ∈ H'
      rw [← hg₀_conj]
      exact ⟨g₀, hg₀_H, rfl⟩
    rcases lt_or_gt_of_ne hβ₀ with hneg | hpos
    · exact ⟨-β₀, S_β.neg_mem hb₀_mem, neg_pos.mpr hneg⟩
    · exact ⟨β₀, hb₀_mem, hpos⟩
  have hdisc_β : ∃ δ_b > 0, ∀ b ∈ S_β, |b| < δ_b → b = 0 := by
    obtain ⟨-, -, hdisc⟩ := deckRange_eq_one_of_fixed_and_discrete hp_diff hp_cov
    let w_c : ℂ := unitDiscAutFormula c⁻¹ 0
    have hwc_b : w_c ∈ ball (0 : ℂ) 1 := mapsTo_unitDiscAutFormula_ball c⁻¹ (mem_ball_self one_pos)
    obtain ⟨δ₀, hδ₀, hδ₀_one⟩ := hdisc w_c hwc_b
    have hcinv_cont : ContinuousAt (unitDiscAutFormula c⁻¹) 0 :=
      (analyticOnNhd_unitDiscAutFormula_closedBall c⁻¹ 0
        (mem_closedBall_zero_iff.mpr (by norm_num))).continuousAt
    have hpar_cont :
        ContinuousAt (fun b : ℝ ↦ unitDiscAutFormula (parabolicUnitDiscAut b) 0) 0 := by
      have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by norm_num)
      have hform : (fun b : ℝ ↦ unitDiscAutFormula (parabolicUnitDiscAut b) 0) =
          fun b : ℝ ↦ 1 - 2 * Complex.I / (2 * Complex.I - (b : ℂ)) := by
        ext b
        rw [unitDiscAutFormula_parabolicUnitDiscAut b h0_cb]
        simp
      rw [hform]
      refine continuousAt_const.sub (continuousAt_const.div ?_ (by simp))
      exact continuousAt_const.sub Complex.continuous_ofReal.continuousAt
    have h0_val : unitDiscAutFormula (parabolicUnitDiscAut 0) 0 = 0 := by simp
    have hcinv_cont' :
        ContinuousAt (unitDiscAutFormula c⁻¹) (unitDiscAutFormula (parabolicUnitDiscAut 0) 0) := by
      rw [h0_val]
      exact hcinv_cont
    have hcomp_cont : ContinuousAt
        ((unitDiscAutFormula c⁻¹) ∘
          (fun b : ℝ ↦ unitDiscAutFormula (parabolicUnitDiscAut b) 0)) 0 :=
      ContinuousAt.comp hcinv_cont' hpar_cont
    have hball_mem := hcomp_cont.eventually
      (by
        change ball w_c δ₀ ∈ 𝓝 (unitDiscAutFormula c⁻¹
          (unitDiscAutFormula (parabolicUnitDiscAut 0) 0))
        rw [h0_val]
        exact ball_mem_nhds w_c hδ₀)
    obtain ⟨δ_b, hδ_b, hball_b⟩ := Metric.nhds_basis_ball.mem_iff.mp hball_mem
    refine ⟨δ_b, hδ_b, fun b hb habs ↦ ?_⟩
    obtain ⟨e, he_H, he_eq⟩ := hb
    have he_def : e = c⁻¹ * parabolicUnitDiscAut b * c := by
      have he_conj : c * e * c⁻¹ = parabolicUnitDiscAut b := he_eq
      calc e = c⁻¹ * (c * e * c⁻¹) * c := by group
        _ = c⁻¹ * parabolicUnitDiscAut b * c := by rw [he_conj]
    have hdist_lt : dist (unitDiscAutFormula e w_c) w_c < δ₀ := by
      have hb_mem : b ∈ ball (0 : ℝ) δ_b := by simpa [Real.dist_eq] using habs
      have hmem : dist (unitDiscAutFormula c⁻¹
          (unitDiscAutFormula (parabolicUnitDiscAut b) 0)) w_c < δ₀ := hball_b hb_mem
      have heval : unitDiscAutFormula e w_c =
          unitDiscAutFormula c⁻¹ (unitDiscAutFormula (parabolicUnitDiscAut b) 0) := by
        have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by norm_num)
        rw [he_def,
          unitDiscAutFormula_mul (c⁻¹ * parabolicUnitDiscAut b) c (ball_subset_closedBall hwc_b),
          unitDiscAutFormula_apply_inv c h0_cb,
          unitDiscAutFormula_mul c⁻¹ (parabolicUnitDiscAut b) h0_cb]
      rwa [heval]
    have he1 : e = 1 := hδ₀_one e he_H hdist_lt
    have hpb1 : parabolicUnitDiscAut b = 1 := by
      rw [← he_eq, he1, map_one]
    by_contra hb_ne0
    obtain ⟨_, _, hfix_b⟩ := isParabolicUnitDiscAut_parabolicUnitDiscAut hb_ne0
    have h01 := (hfix_b 0 (mem_closedBall_zero_iff.mpr (by norm_num))).mp
      (by rw [hpb1, unitDiscAutFormula_one])
    exact zero_ne_one h01
  obtain ⟨β_star, hβ_star_pos, _, hS_iff⟩ :=
    exists_pos_generator_of_discrete_addSubgroup S_β hex_pos_β hdisc_β
  let rhpToDisc : ℂ → ℂ := fun W ↦ (W - 1) / (W + 1)
  let p_rhp : ℂ → ℂ := fun W ↦ p (unitDiscAutFormula c⁻¹ (rhpToDisc W))
  let puncToRhp : ℂ → ℂ := fun w ↦ -(β_star : ℂ) * Complex.log w / (2 * Real.pi)
  let φ_plan : ℂ → ℂ := fun w ↦ p_rhp (puncToRhp w)
  have hrhp_ball : ∀ {W : ℂ}, 0 < W.re → rhpToDisc W ∈ ball (0 : ℂ) 1 := fun {W} hW ↦ by
    have hden_pos : 0 < ‖W + 1‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    rw [mem_ball_zero_iff, norm_div, div_lt_one hden_pos,
      ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re,
      Complex.add_im]
    linarith
  have hrhp_inv : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      0 < ((1 + z) / (1 - z)).re ∧ rhpToDisc ((1 + z) / (1 - z)) = z := fun {z} hz ↦ by
    have h1z : 1 - z ≠ 0 := fun h0 ↦ (mem_ball_zero_iff.mp hz).ne (by
      rw [← sub_eq_zero.mp h0, norm_one])
    have hre_pos : 0 < ((1 + z) / (1 - z)).re := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
      refine div_pos ?_ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1z))
      have hz2 := Complex.normSq_apply z
      rw [Complex.normSq_eq_norm_sq] at hz2
      have hlt : ‖z‖ ^ 2 < 1 := by
        nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
        Complex.sub_im]
      linarith
    refine ⟨hre_pos, ?_⟩
    dsimp only [rhpToDisc]
    have hsum_eq : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by
      field_simp [h1z]
      ring
    have hden : (1 + z) / (1 - z) + 1 ≠ 0 := by
      rw [hsum_eq]
      exact div_ne_zero two_ne_zero h1z
    field_simp [h1z, hden]
    ring
  have hcay_rhp : ∀ {W : ℂ}, 0 < W.re → (1 + rhpToDisc W) / (1 - rhpToDisc W) = W :=
    fun {W} hW ↦ by
      have hw1 : W + 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp at hre
        linarith
      dsimp only [rhpToDisc]
      have hden : (1 : ℂ) - (W - 1) / (W + 1) ≠ 0 := by
        rw [one_sub_div hw1]
        have h2 : W + 1 - (W - 1) = 2 := by ring
        rw [h2]
        exact div_ne_zero two_ne_zero hw1
      field_simp [hw1, hden]
      ring
  have hp_rhp_eq_iff : ∀ {W₁ W₂ : ℂ}, 0 < W₁.re → 0 < W₂.re →
      (p_rhp W₁ = p_rhp W₂ ↔ ∃ n : ℤ, W₁ = W₂ + (n : ℂ) * (β_star : ℂ) * Complex.I) :=
    fun {W₁ W₂} hW₁ hW₂ ↦ by
      have hz₁ := hrhp_ball hW₁
      have hz₂ := hrhp_ball hW₂
      have hcz₁ := mapsTo_unitDiscAutFormula_ball c⁻¹ hz₁
      have hcz₂ := mapsTo_unitDiscAutFormula_ball c⁻¹ hz₂
      constructor
      · intro hpeq
        have hreg := Complex.isRegular_restrict_of_isHyperbolicDomain hΩ hp_diff hp_cov
        obtain ⟨γ, hγ⟩ := hreg.exists_apply_eq
          (Subtype.ext hpeq.symm :
            hmaps.restrict p (ball (0 : ℂ) 1) Ω ⟨_, hcz₂⟩ =
              hmaps.restrict p (ball (0 : ℂ) 1) Ω ⟨_, hcz₁⟩)
        let e : TauCeti.unitDiscAut := Complex.deckToUnitDiscAut hp_diff hp_cov γ
        have he_H : e ∈ H := ⟨γ, rfl⟩
        have he_apply : unitDiscAutFormula e (unitDiscAutFormula c⁻¹ (rhpToDisc W₂)) =
            unitDiscAutFormula c⁻¹ (rhpToDisc W₁) := by
          dsimp only [e]
          rw [unitDiscAutFormula_deckToUnitDiscAut hp_diff hp_cov γ hcz₂]
          exact congrArg Subtype.val hγ
        let g' : TauCeti.unitDiscAut := c * e * c⁻¹
        have hg'_H' : g' ∈ H' := ⟨e, he_H, rfl⟩
        obtain ⟨β, hβ_eq⟩ := hH'_par g' hg'_H'
        have hβ_S : β ∈ S_β := by
          change parabolicUnitDiscAut β ∈ H'
          rwa [← hβ_eq]
        obtain ⟨n, rfl⟩ := (hS_iff β).mp hβ_S
        refine ⟨n, ?_⟩
        have hg'_z₂ : unitDiscAutFormula g' (rhpToDisc W₂) = rhpToDisc W₁ := by
          dsimp only [g']
          rw [unitDiscAutFormula_mul (c * e) c⁻¹ (ball_subset_closedBall hz₂),
            unitDiscAutFormula_mul c e (ball_subset_closedBall hcz₂), he_apply,
            unitDiscAutFormula_apply_inv c (ball_subset_closedBall hz₁)]
        have hcay := congrArg (fun ζ ↦ (1 + ζ) / (1 - ζ)) hg'_z₂
        rw [hβ_eq, cayley_parabolicUnitDiscAut ((n : ℝ) * β_star) hz₂, hcay_rhp hW₂,
          hcay_rhp hW₁] at hcay
        push_cast at hcay
        linear_combination -hcay
      · rintro ⟨n, rfl⟩
        have hbn_S : (n : ℝ) * β_star ∈ S_β := (hS_iff _).mpr ⟨n, rfl⟩
        obtain ⟨e, he_H, he_eq⟩ := hbn_S
        have hW_eq : rhpToDisc (W₂ + (n : ℂ) * (β_star : ℂ) * Complex.I) =
            unitDiscAutFormula (parabolicUnitDiscAut ((n : ℝ) * β_star)) (rhpToDisc W₂) := by
          let g_n : TauCeti.unitDiscAut := parabolicUnitDiscAut ((n : ℝ) * β_star)
          have h1 : rhpToDisc ((1 + unitDiscAutFormula g_n (rhpToDisc W₂)) /
              (1 - unitDiscAutFormula g_n (rhpToDisc W₂))) =
              unitDiscAutFormula g_n (rhpToDisc W₂) :=
            (hrhp_inv (mapsTo_unitDiscAutFormula_ball g_n hz₂)).2
          have hcay : (1 + unitDiscAutFormula g_n (rhpToDisc W₂)) /
              (1 - unitDiscAutFormula g_n (rhpToDisc W₂)) =
              W₂ + (n : ℂ) * (β_star : ℂ) * Complex.I := by
            dsimp only [g_n]
            rw [cayley_parabolicUnitDiscAut ((n : ℝ) * β_star) hz₂, hcay_rhp hW₂]
            push_cast
            ring
          rwa [hcay] at h1
        dsimp only [p_rhp]
        rw [hW_eq, ← he_eq]
        change p (unitDiscAutFormula c⁻¹ (unitDiscAutFormula (c * e * c⁻¹) (rhpToDisc W₂))) = _
        have he_def : c⁻¹ * (c * e * c⁻¹) = e * c⁻¹ := by group
        rw [← unitDiscAutFormula_mul c⁻¹ (c * e * c⁻¹) (ball_subset_closedBall hz₂), he_def,
          unitDiscAutFormula_mul e c⁻¹ (ball_subset_closedBall hz₂),
          (mem_deckRange_iff hp_diff hp_cov e).mp he_H _ hcz₂]
  let q_punc : ℂ → ℂ := fun W ↦ Complex.exp (-2 * Real.pi * W / (β_star : ℂ))
  have hq_punc_eq_iff : ∀ {W₁ W₂ : ℂ},
      q_punc W₁ = q_punc W₂ ↔ ∃ n : ℤ, W₁ = W₂ + (n : ℂ) * (β_star : ℂ) * Complex.I :=
    fun {W₁ W₂} ↦ by
      have hb_ne : (β_star : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_star_pos.ne'
      have h2pi_ne : (-2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      rw [Complex.exp_eq_exp_iff_exists_int]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        have hmul := congrArg (fun ξ ↦ ξ * (β_star : ℂ) / (-2 * Real.pi)) hk
        push_cast
        field_simp [hb_ne, h2pi_ne] at hmul ⊢
        linear_combination hmul
      · rintro ⟨n, rfl⟩
        refine ⟨-n, ?_⟩
        push_cast
        field_simp [hb_ne]
        ring
  have h2pi_cast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    rfl
  have hpunc_spec : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 \ {0} →
      0 < (puncToRhp w).re ∧ q_punc (puncToRhp w) = w := fun {w} ⟨hw_b, hw_nz⟩ ↦ by
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_nz
    have hw_norm_lt1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_b
    have hlog_neg : Real.log ‖w‖ < 0 := Real.log_neg hw_norm_pos hw_norm_lt1
    have hre : (puncToRhp w).re = -β_star * Real.log ‖w‖ / (2 * Real.pi) := by
      dsimp only [puncToRhp]
      rw [h2pi_cast, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.log_re,
        Complex.neg_im, Complex.ofReal_im]
      ring
    refine ⟨hre ▸ div_pos (by nlinarith) Real.two_pi_pos, ?_⟩
    dsimp only [q_punc, puncToRhp]
    have hb_ne : (β_star : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_star_pos.ne'
    have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hcancel : -2 * (Real.pi : ℂ) * (-(β_star : ℂ) * Complex.log w / (2 * Real.pi)) /
        (β_star : ℂ) = Complex.log w := by
      field_simp [hb_ne, hpi_ne]
    rw [hcancel, Complex.exp_log hw_nz]
  have hφ_plan_bij : BijOn φ_plan (ball (0 : ℂ) 1 \ {0}) Ω := by
    refine ⟨fun w hw ↦
      hmaps (mapsTo_unitDiscAutFormula_ball c⁻¹ (hrhp_ball (hpunc_spec hw).1)),
      fun w₁ hw₁ w₂ hw₂ hp_eq ↦ ?_, ?_⟩
    · have hq_eq := hq_punc_eq_iff.mpr
        ((hp_rhp_eq_iff (hpunc_spec hw₁).1 (hpunc_spec hw₂).1).mp hp_eq)
      rwa [(hpunc_spec hw₁).2, (hpunc_spec hw₂).2] at hq_eq
    · intro y hyΩ
      obtain ⟨u, hu, rfl⟩ := Complex.surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov y hyΩ
      let z : ℂ := unitDiscAutFormula c u
      have hz_b : z ∈ ball (0 : ℂ) 1 := mapsTo_unitDiscAutFormula_ball c hu
      let W : ℂ := (1 + z) / (1 - z)
      have hW_re : 0 < W.re := (hrhp_inv hz_b).1
      let w : ℂ := q_punc W
      have hw_punc : w ∈ ball (0 : ℂ) 1 \ {0} := by
        refine ⟨mem_ball_zero_iff.mpr ?_, Complex.exp_ne_zero _⟩
        dsimp only [w, q_punc]
        rw [Complex.norm_exp]
        have hre_exp : (-2 * (Real.pi : ℂ) * W / (β_star : ℂ)).re =
            -2 * Real.pi * W.re / β_star := by
          rw [Complex.div_ofReal_re]
          simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.re_ofNat,
            Complex.ofReal_re, Complex.neg_im, Complex.im_ofNat, Complex.ofReal_im]
          ring
        rw [hre_exp, Real.exp_lt_one_iff]
        exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hβ_star_pos
      refine ⟨w, hw_punc, ?_⟩
      have hq_eq : q_punc (puncToRhp w) = q_punc W := (hpunc_spec hw_punc).2
      have hp_eq : p_rhp (puncToRhp w) = p_rhp W :=
        (hp_rhp_eq_iff (hpunc_spec hw_punc).1 hW_re).mpr (hq_punc_eq_iff.mp hq_eq)
      dsimp only [φ_plan]
      rw [hp_eq]
      dsimp only [p_rhp, W]
      rw [(hrhp_inv hz_b).2, unitDiscAutFormula_inv c (ball_subset_closedBall hu)]
  have hφ_plan_diff : DifferentiableOn ℂ φ_plan (ball (0 : ℂ) 1 \ {0}) := fun w₀ hw₀ ↦ by
    have hw₀_nz : w₀ ≠ 0 := hw₀.2
    let U_w : Set ℂ := (ball (0 : ℂ) 1 \ {0}) ∩ {w : ℂ | w / w₀ ∈ Complex.slitPlane}
    have hUw_open : IsOpen U_w := (isOpen_ball.sdiff isClosed_singleton).inter
      (Complex.isOpen_slitPlane.preimage (continuous_id.div_const w₀))
    have hw₀_Uw : w₀ ∈ U_w := by
      refine ⟨hw₀, ?_⟩
      rw [mem_ofPred_eq, div_self hw₀_nz]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    let s_loc : ℂ → ℂ :=
      fun w ↦ puncToRhp w₀ - (β_star : ℂ) * Complex.log (w / w₀) / (2 * Real.pi)
    have hs_re : ∀ w ∈ U_w, 0 < (s_loc w).re ∧ q_punc (s_loc w) = w := fun w hw ↦ by
      have h1 : (s_loc w).re = -β_star * Real.log ‖w‖ / (2 * Real.pi) := by
        dsimp only [s_loc, puncToRhp]
        rw [← sub_div, h2pi_cast, Complex.div_ofReal_re]
        simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
          Complex.log_re, Complex.neg_im, Complex.ofReal_im]
        rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hw.1.2) (norm_ne_zero_iff.mpr hw₀_nz)]
        ring
      have hlog_neg : Real.log ‖w‖ < 0 :=
        Real.log_neg (norm_pos_iff.mpr hw.1.2) (mem_ball_zero_iff.mp hw.1.1)
      refine ⟨h1 ▸ div_pos (by nlinarith) Real.two_pi_pos, ?_⟩
      dsimp only [q_punc, s_loc]
      have hb_ne : (β_star : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_star_pos.ne'
      have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hsplit : -2 * (Real.pi : ℂ) *
          (puncToRhp w₀ - (β_star : ℂ) * Complex.log (w / w₀) / (2 * Real.pi)) / (β_star : ℂ) =
          -2 * Real.pi * puncToRhp w₀ / (β_star : ℂ) + Complex.log (w / w₀) := by
        field_simp [hb_ne, hpi_ne]
        ring
      rw [hsplit, Complex.exp_add, show Complex.exp (-2 * Real.pi * puncToRhp w₀ / (β_star : ℂ)) =
          q_punc (puncToRhp w₀) from rfl, (hpunc_spec hw₀).2,
        Complex.exp_log (div_ne_zero hw.1.2 hw₀_nz), mul_div_cancel₀ w hw₀_nz]
    have hs_diff : DifferentiableAt ℂ s_loc w₀ := by
      have hdiv_at : DifferentiableAt ℂ (fun w : ℂ ↦ w / w₀) w₀ :=
        ((hasDerivAt_id w₀).div_const w₀).differentiableAt
      have hlog_at : DifferentiableAt ℂ (Complex.log ∘ fun w : ℂ ↦ w / w₀) w₀ :=
        DifferentiableAt.comp w₀ (Complex.hasDerivAt_log hw₀_Uw.2).differentiableAt hdiv_at
      exact (differentiableAt_const (puncToRhp w₀)).sub
        ((hlog_at.const_mul (β_star : ℂ)).div_const (2 * (Real.pi : ℂ)))
    have hrhp_diff : DifferentiableAt ℂ rhpToDisc (s_loc w₀) := by
      have hw1 : s_loc w₀ + 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp at hre
        linarith [(hs_re w₀ hw₀_Uw).1]
      exact (differentiableAt_id.sub_const 1).div (differentiableAt_id.add_const 1) hw1
    have hcinv_at : DifferentiableAt ℂ (unitDiscAutFormula c⁻¹) (rhpToDisc (s_loc w₀)) :=
      (differentiableOn_unitDiscAutFormula_ball c⁻¹).differentiableAt
        (isOpen_ball.mem_nhds (hrhp_ball (hs_re w₀ hw₀_Uw).1))
    have hp_at : DifferentiableAt ℂ p (unitDiscAutFormula c⁻¹ (rhpToDisc (s_loc w₀))) :=
      hp_diff.differentiableAt (isOpen_ball.mem_nhds
        (mapsTo_unitDiscAutFormula_ball c⁻¹ (hrhp_ball (hs_re w₀ hw₀_Uw).1)))
    have hcomp_diff : DifferentiableAt ℂ (p_rhp ∘ s_loc) w₀ :=
      (hp_at.comp w₀ (hcinv_at.comp w₀ (hrhp_diff.comp w₀ hs_diff))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hev_eq : φ_plan =ᶠ[𝓝 w₀] (p_rhp ∘ s_loc) := by
      filter_upwards [hUw_open.mem_nhds hw₀_Uw] with w hw
      exact (hp_rhp_eq_iff (hpunc_spec hw.1).1 (hs_re w hw).1).mpr
        (hq_punc_eq_iff.mp ((hpunc_spec hw.1).2.trans (hs_re w hw).2.symm))
    exact (hcomp_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
  exact not_bijOn_punctured_ball_fatouComponent_planar hf hnm hΩ.isOpen hU hφ_plan_bij hφ_plan_diff

end ParabolicExclusion

/-! ### Section 2: Hyperbolic Deck Subgroup, Herman Rings, and Main Classification -/

section HermanRingAndMain

private lemma unitDiscAutOfPosMultiplier_congr {d₁ d₂ : ℝ} (h : d₁ = d₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    unitDiscAutOfPosMultiplier hd₁ = unitDiscAutOfPosMultiplier hd₂ := by
  subst h
  rfl

private lemma exp_nat_mul_local (x : ℝ) : ∀ n : ℕ, Real.exp ((n : ℝ) * x) = Real.exp x ^ n
  | 0 => by simp
  | n + 1 => by
      push_cast
      rw [add_mul, one_mul, Real.exp_add, exp_nat_mul_local x n, pow_succ]

private lemma exp_int_mul_local (x : ℝ) : ∀ k : ℤ, Real.exp ((k : ℝ) * x) = Real.exp x ^ k
  | (n : ℕ) => by
      rw [Int.cast_natCast, zpow_natCast, exp_nat_mul_local]
  | Int.negSucc n => by
      rw [Int.cast_negSucc, neg_mul, Real.exp_neg, exp_nat_mul_local, zpow_negSucc]

private lemma exists_eq_unitDiscAutOfPosMultiplier_of_comm {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hd₀_ne1 : d₀ ≠ 1) {h : TauCeti.unitDiscAut}
    (hcomm : h * unitDiscAutOfPosMultiplier hd₀ = unitDiscAutOfPosMultiplier hd₀ * h) :
    ∃ d : ℝ, ∃ hd : 0 < d, h = unitDiscAutOfPosMultiplier hd := by
  let g₀ : TauCeti.unitDiscAut := unitDiscAutOfPosMultiplier hd₀
  obtain ⟨hg₀_1, hg₀_neg1, hd1_val, hd_neg1_val⟩ :=
    deriv_and_fixedPts_unitDiscAutOfPosMultiplier hd₀
  obtain ⟨_, hfix_g₀⟩ := isHyperbolicUnitDiscAut_unitDiscAutOfPosMultiplier hd₀ hd₀_ne1
  let w₁ : Circle := unitDiscAutBoundaryPerm h 1
  have hw₁_fix : unitDiscAutBoundaryPerm g₀ w₁ = w₁ := by
    have hc := congrArg (fun e ↦ unitDiscAutBoundaryPerm e 1) hcomm.symm
    rw [unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, hg₀_1] at hc
    exact hc
  have hw₁_or : (w₁ : ℂ) = 1 ∨ (w₁ : ℂ) = -1 :=
    (hfix_g₀ (w₁ : ℂ) (sphere_subset_closedBall w₁.property)).mp
      (by simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hw₁_fix)
  have hderiv_eq : deriv (unitDiscAutFormula g₀) (w₁ : ℂ) = (d₀ : ℂ) := by
    have hd_mul := congrArg (fun e ↦ deriv (unitDiscAutFormula e) 1) hcomm
    rw [deriv_unitDiscAutFormula_mul h g₀ norm_one.le,
      deriv_unitDiscAutFormula_mul g₀ h norm_one.le] at hd_mul
    have hg₀_1c : unitDiscAutFormula g₀ 1 = 1 := by
      simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hg₀_1
    have hw₁_c : unitDiscAutFormula h 1 = (w₁ : ℂ) :=
      (coe_unitDiscAutBoundaryPerm_apply h 1).symm
    rw [hg₀_1c, hd1_val, hw₁_c] at hd_mul
    have hdh_ne : deriv (unitDiscAutFormula h) 1 ≠ 0 :=
      norm_pos_iff.mp (norm_deriv_unitDiscAutFormula_pos h norm_one.le)
    exact mul_right_cancel₀ hdh_ne (hd_mul.symm.trans (mul_comm _ _))
  have hw₁_eq1 : w₁ = 1 := by
    rcases hw₁_or with h1 | hneg1
    · exact Circle.ext h1
    · exfalso
      rw [hneg1, hd_neg1_val] at hderiv_eq
      have hd₀_inv : d₀⁻¹ = d₀ := Complex.ofReal_injective (by simpa using hderiv_eq)
      have hd₀_sq : d₀ * d₀ = 1 := by
        calc d₀ * d₀ = d₀ * d₀⁻¹ := by nth_rw 2 [← hd₀_inv]
          _ = 1 := mul_inv_cancel₀ hd₀.ne'
      have hd₀_eq1 : d₀ = 1 := by nlinarith
      exact hd₀_ne1 hd₀_eq1
  let w₂ : Circle := unitDiscAutBoundaryPerm h (-1)
  have hw₂_fix : unitDiscAutBoundaryPerm g₀ w₂ = w₂ := by
    have hc := congrArg (fun e ↦ unitDiscAutBoundaryPerm e (-1)) hcomm.symm
    rw [unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, hg₀_neg1] at hc
    exact hc
  have hw₂_or : (w₂ : ℂ) = 1 ∨ (w₂ : ℂ) = -1 :=
    (hfix_g₀ (w₂ : ℂ) (sphere_subset_closedBall w₂.property)).mp
      (by simpa [coe_unitDiscAutBoundaryPerm_apply] using congrArg Subtype.val hw₂_fix)
  have h1_ne_neg1 : (1 : Circle) ≠ -1 := fun h12 ↦ by
    have hc := congrArg Subtype.val h12
    norm_num at hc
  have hw₂_ne1 : w₂ ≠ 1 := by
    rw [← hw₁_eq1]
    exact (unitDiscAutBoundaryPerm h).injective.ne h1_ne_neg1.symm
  have hw₂_eq_neg1 : w₂ = -1 := by
    rcases hw₂_or with h1 | hneg1
    · exact absurd (Circle.ext h1) hw₂_ne1
    · exact Circle.ext hneg1
  exact exists_eq_unitDiscAutOfPosMultiplier_of_fixes_one_neg_one hw₁_eq1 hw₂_eq_neg1

private lemma sq_eq_one_of_swaps_one_neg_one {e : TauCeti.unitDiscAut}
    (h1 : unitDiscAutBoundaryPerm e 1 = -1) (hneg1 : unitDiscAutBoundaryPerm e (-1) = 1) :
    e ^ 2 = 1 := by
  let neg_aut : TauCeti.unitDiscAut := unitDiscAutEquivProd.symm (-1, 0)
  have hneg_form : ∀ z : ℂ, unitDiscAutFormula neg_aut z = -z := fun z ↦ by
    rw [unitDiscAutFormula_symm_apply]
    simp
  have hneg_sq : neg_aut * neg_aut = 1 := by
    refine Subtype.ext (Equiv.ext fun z ↦ Complex.UnitDisc.coe_injective ?_)
    rw [coe_apply_eq_unitDiscAutFormula,
      unitDiscAutFormula_mul neg_aut neg_aut (mem_closedBall_zero_iff.mpr z.norm_lt_one.le),
      hneg_form, hneg_form, neg_neg, Subgroup.coe_one, Equiv.Perm.one_apply]
  have hfix1 : unitDiscAutBoundaryPerm (neg_aut * e) 1 = 1 := by
    rw [unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply, h1]
    apply Circle.ext
    rw [coe_unitDiscAutBoundaryPerm_apply, hneg_form, Circle.coe_neg, Circle.coe_one, neg_neg]
  have hfix_neg1 : unitDiscAutBoundaryPerm (neg_aut * e) (-1) = -1 := by
    rw [unitDiscAutBoundaryPerm_mul, Equiv.Perm.mul_apply, hneg1]
    apply Circle.ext
    rw [coe_unitDiscAutBoundaryPerm_apply, hneg_form, Circle.coe_neg, Circle.coe_one]
  obtain ⟨d, hd, hprod⟩ :=
    exists_eq_unitDiscAutOfPosMultiplier_of_fixes_one_neg_one hfix1 hfix_neg1
  have he_eq : e = neg_aut * unitDiscAutOfPosMultiplier hd := by
    calc e = 1 * e := (one_mul e).symm
      _ = (neg_aut * neg_aut) * e := by rw [hneg_sq]
      _ = neg_aut * (neg_aut * e) := mul_assoc _ _ _
      _ = neg_aut * unitDiscAutOfPosMultiplier hd := by rw [hprod]
  refine Subtype.ext (Equiv.ext fun z ↦ Complex.UnitDisc.coe_injective ?_)
  have hz_cb : (z : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr z.norm_lt_one.le
  have he_z : ∀ w ∈ closedBall (0 : ℂ) 1,
      unitDiscAutFormula e w =
        -(((1 + (d : ℂ)) * w + (1 - (d : ℂ))) / ((1 + (d : ℂ)) + (1 - (d : ℂ)) * w)) :=
    fun w hw ↦ by
      rw [he_eq, unitDiscAutFormula_mul neg_aut (unitDiscAutOfPosMultiplier hd) hw, hneg_form,
        unitDiscAutFormula_unitDiscAutOfPosMultiplier hd]
  have hew_cb : unitDiscAutFormula e (z : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    mapsTo_unitDiscAutFormula_closedBall e hz_cb
  rw [coe_apply_eq_unitDiscAutFormula, sq, unitDiscAutFormula_mul e e hz_cb,
    he_z _ hew_cb, he_z (z : ℂ) hz_cb, Subgroup.coe_one, Equiv.Perm.one_apply]
  have hden_ne : (1 + (d : ℂ)) + (1 - (d : ℂ)) * (z : ℂ) ≠ 0 := by
    intro h0
    have hd1_pos : (0 : ℝ) < 1 + d := by linarith
    have hd1_ne : (1 : ℂ) + (d : ℂ) ≠ 0 := by exact_mod_cast hd1_pos.ne'
    have hmul : (1 - (d : ℂ)) * (z : ℂ) = -(1 + (d : ℂ)) := eq_neg_of_add_eq_zero_right h0
    have hnorm_eq := congrArg norm hmul
    rw [norm_mul, norm_neg] at hnorm_eq
    have hn1 : ‖(1 : ℂ) + (d : ℂ)‖ = 1 + d := by
      have hc : (1 : ℂ) + (d : ℂ) = ((1 + d : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hc, Complex.norm_real, Real.norm_of_nonneg hd1_pos.le]
    have hn2 : ‖(1 : ℂ) - (d : ℂ)‖ = |1 - d| := by
      have hc : (1 : ℂ) - (d : ℂ) = ((1 - d : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
    rw [hn1, hn2] at hnorm_eq
    have habs_le : |1 - d| < 1 + d := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hlt : |1 - d| * ‖(z : ℂ)‖ < 1 + d := by
      calc |1 - d| * ‖(z : ℂ)‖ ≤ |1 - d| * 1 :=
          mul_le_mul_of_nonneg_left z.norm_lt_one.le (abs_nonneg _)
        _ = |1 - d| := mul_one _
        _ < 1 + d := habs_le
    linarith
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have h4d_ne : (4 : ℂ) * (d : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hd_ne
  have hden2 : (1 + (d : ℂ)) + (1 - (d : ℂ)) *
      -(((1 + (d : ℂ)) * (z : ℂ) + (1 - (d : ℂ))) / ((1 + (d : ℂ)) + (1 - (d : ℂ)) * (z : ℂ))) =
      4 * (d : ℂ) / ((1 + (d : ℂ)) + (1 - (d : ℂ)) * (z : ℂ)) := by
    field_simp [hden_ne]
    ring
  have hnum2 : (1 + (d : ℂ)) *
      -(((1 + (d : ℂ)) * (z : ℂ) + (1 - (d : ℂ))) / ((1 + (d : ℂ)) + (1 - (d : ℂ)) * (z : ℂ))) +
      (1 - (d : ℂ)) =
      -(4 * (d : ℂ) * (z : ℂ)) / ((1 + (d : ℂ)) + (1 - (d : ℂ)) * (z : ℂ)) := by
    rw [mul_neg, mul_div_assoc', ← neg_div, div_add' _ _ _ hden_ne, div_eq_div_iff hden_ne hden_ne]
    ring
  rw [hnum2, hden2, div_div_div_cancel_right₀ hden_ne, neg_div, neg_neg,
    mul_div_cancel_left₀ (z : ℂ) h4d_ne]

private lemma uhpToDisc_posMultiplier {d : ℝ} (hd : 0 < d) {W : ℂ} (hW : 0 < W.im) :
    let uhpToDisc : ℂ → ℂ := fun ζ ↦ (ζ - Complex.I) / (ζ + Complex.I)
    unitDiscAutFormula (unitDiscAutOfPosMultiplier hd) (uhpToDisc W) =
      uhpToDisc ((d⁻¹ : ℝ) * W) := by
  intro uhpToDisc
  have hwI : W + Complex.I ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hdW_im : 0 < (((d⁻¹ : ℝ) : ℂ) * W).im := by
    rw [Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.mpr hd) hW
  have hdwI : ((d⁻¹ : ℝ) : ℂ) * W + Complex.I ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
    linarith
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  dsimp only [uhpToDisc]
  rw [unitDiscAutFormula_unitDiscAutOfPosMultiplier hd]
  have hden1 : (1 + (d : ℂ)) + (1 - (d : ℂ)) * ((W - Complex.I) / (W + Complex.I)) =
      2 * (W + (d : ℂ) * Complex.I) / (W + Complex.I) := by
    field_simp [hwI]
    ring
  have hnum1 : (1 + (d : ℂ)) * ((W - Complex.I) / (W + Complex.I)) + (1 - (d : ℂ)) =
      2 * (W - (d : ℂ) * Complex.I) / (W + Complex.I) := by
    field_simp [hwI]
    ring
  have hWdI : W + (d : ℂ) * Complex.I ≠ 0 := by
    intro h0
    apply hdwI
    have hm := congrArg ((d : ℂ)⁻¹ * ·) h0
    push_cast
    field_simp [hd_ne] at hm ⊢
    linear_combination hm
  rw [hnum1, hden1, div_div_div_cancel_right₀ hwI]
  push_cast
  field_simp [hd_ne, hWdI, hdwI]

private lemma isHermanRing_of_isHyperbolicUnitDiscAut_deck {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) {Ω : Set ℂ}
    (hΩ : Complex.IsHyperbolicDomain Ω)
    (hU : IsInvariantFatouComponent E f (OnePoint.some '' Ω))
    {F p : ℂ → ℂ} (hF_bij : BijOn F Ω Ω)
    (hF_coe : ∀ z ∈ Ω, f (z : OnePoint ℂ) = (F z : OnePoint ℂ))
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    {e_F : TauCeti.unitDiscAut}
    (he_F : ∀ z ∈ ball (0 : ℂ) 1, p (unitDiscAutFormula e_F z) = F (p z))
    {m_seq : ℕ → ℕ} (hm_strict : StrictMono m_seq)
    {d_seq : ℕ → TauCeti.unitDiscAut}
    (hd_mem : ∀ j, d_seq j ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range)
    (hcomm_ev : ∀ g ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range,
      ∀ᶠ j in atTop,
        ((d_seq j)⁻¹ * e_F ^ m_seq j) * g * ((d_seq j)⁻¹ * e_F ^ m_seq j)⁻¹ = g)
    {g₀ : TauCeti.unitDiscAut}
    (hg₀_H : g₀ ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range)
    (hg₀_hyp : IsHyperbolicUnitDiscAut g₀) :
    IsHermanRing E f (OnePoint.some '' Ω) := by
  let H : Subgroup TauCeti.unitDiscAut := (Complex.deckToUnitDiscAut hp_diff hp_cov).range
  let h_seq : ℕ → TauCeti.unitDiscAut := fun j ↦ (d_seq j)⁻¹ * e_F ^ m_seq j
  have h_seq_ne1 := h_seq_ne_one_of_strictMono hf hnm hΩ hU hF_coe hp_diff hp_cov he_F hm_strict
    hd_mem
  obtain ⟨c, _, hc_1, hc_neg1, hc_dlt⟩ :=
    exists_conj_fixing_one_neg_one_of_isHyperbolicUnitDiscAut hg₀_hyp
  obtain ⟨d₀, hd₀_pos, hg₀_conj⟩ :=
    exists_eq_unitDiscAutOfPosMultiplier_of_fixes_one_neg_one hc_1 hc_neg1
  obtain ⟨_, _, hd₀_val, _⟩ := deriv_and_fixedPts_unitDiscAutOfPosMultiplier hd₀_pos
  have hd₀_lt1 : d₀ < 1 := by
    rwa [hg₀_conj, hd₀_val, Complex.norm_real, Real.norm_of_nonneg hd₀_pos.le] at hc_dlt
  let H' : Subgroup TauCeti.unitDiscAut := Subgroup.map (MulAut.conj c).toMonoidHom H
  have hH'_hyp : ∀ g' ∈ H', ∃ d : ℝ, ∃ hd : 0 < d, g' = unitDiscAutOfPosMultiplier hd := by
    rintro _ ⟨e, he_H, rfl⟩
    obtain ⟨j, hj_ge1, hj_g₀, hj_e⟩ := ((eventually_ge_atTop 1).and
      ((hcomm_ev g₀ hg₀_H).and (hcomm_ev e he_H))).exists
    have hcomm_hj_g₀ : (c * h_seq j * c⁻¹) * unitDiscAutOfPosMultiplier hd₀_pos =
        unitDiscAutOfPosMultiplier hd₀_pos * (c * h_seq j * c⁻¹) := by
      rw [← hg₀_conj]
      have h1 : h_seq j * g₀ = g₀ * h_seq j := mul_inv_eq_iff_eq_mul.mp hj_g₀
      calc (c * h_seq j * c⁻¹) * (c * g₀ * c⁻¹)
          = c * (h_seq j * g₀) * c⁻¹ := by group
        _ = c * (g₀ * h_seq j) * c⁻¹ := by rw [h1]
        _ = (c * g₀ * c⁻¹) * (c * h_seq j * c⁻¹) := by group
    obtain ⟨d_j, hd_j, hd_j_eq⟩ :=
      exists_eq_unitDiscAutOfPosMultiplier_of_comm hd₀_pos hd₀_lt1.ne hcomm_hj_g₀
    have hd_j_ne1 : d_j ≠ 1 := fun h1 ↦ by
      subst h1
      rw [unitDiscAutOfPosMultiplier_one] at hd_j_eq
      exact h_seq_ne1 j hj_ge1 (by
        have hc_inv := congrArg (fun x ↦ c⁻¹ * x * c) hd_j_eq
        simpa [mul_assoc] using hc_inv)
    have hcomm_e_hj : (c * e * c⁻¹) * unitDiscAutOfPosMultiplier hd_j =
        unitDiscAutOfPosMultiplier hd_j * (c * e * c⁻¹) := by
      rw [← hd_j_eq]
      have h1 : h_seq j * e = e * h_seq j := mul_inv_eq_iff_eq_mul.mp hj_e
      calc (c * e * c⁻¹) * (c * h_seq j * c⁻¹)
          = c * (e * h_seq j) * c⁻¹ := by group
        _ = c * (h_seq j * e) * c⁻¹ := by rw [h1]
        _ = (c * h_seq j * c⁻¹) * (c * e * c⁻¹) := by group
    exact exists_eq_unitDiscAutOfPosMultiplier_of_comm hd_j hd_j_ne1 hcomm_e_hj
  let S_t : AddSubgroup ℝ :=
    { carrier := {t : ℝ | unitDiscAutOfPosMultiplier (Real.exp_pos t) ∈ H'}
      zero_mem' := by
        change unitDiscAutOfPosMultiplier (Real.exp_pos 0) ∈ H'
        rw [unitDiscAutOfPosMultiplier_congr Real.exp_zero (Real.exp_pos 0) one_pos,
          unitDiscAutOfPosMultiplier_one]
        exact H'.one_mem
      add_mem' := fun {t₁ t₂} ht₁ ht₂ ↦ by
        change unitDiscAutOfPosMultiplier (Real.exp_pos (t₁ + t₂)) ∈ H'
        rw [unitDiscAutOfPosMultiplier_congr (Real.exp_add t₁ t₂) (Real.exp_pos (t₁ + t₂))
            (mul_pos (Real.exp_pos t₁) (Real.exp_pos t₂)),
          unitDiscAutOfPosMultiplier_mul (Real.exp_pos t₁) (Real.exp_pos t₂)]
        exact H'.mul_mem ht₁ ht₂
      neg_mem' := fun {t} ht ↦ by
        change unitDiscAutOfPosMultiplier (Real.exp_pos (-t)) ∈ H'
        have hinv : unitDiscAutOfPosMultiplier (Real.exp_pos (-t)) =
            (unitDiscAutOfPosMultiplier (Real.exp_pos t))⁻¹ := by
          apply mul_left_cancel (a := unitDiscAutOfPosMultiplier (Real.exp_pos t))
          rw [← unitDiscAutOfPosMultiplier_mul (Real.exp_pos t) (Real.exp_pos (-t)),
            unitDiscAutOfPosMultiplier_congr (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
              (mul_pos (Real.exp_pos t) (Real.exp_pos (-t))) one_pos,
            unitDiscAutOfPosMultiplier_one, mul_inv_cancel]
        rw [hinv]
        exact H'.inv_mem ht }
  have hex_pos_t : ∃ t₀ ∈ S_t, 0 < t₀ := by
    refine ⟨-Real.log d₀, ?_, neg_pos.mpr (Real.log_neg hd₀_pos hd₀_lt1)⟩
    have hlog_mem : Real.log d₀ ∈ S_t := by
      change unitDiscAutOfPosMultiplier (Real.exp_pos (Real.log d₀)) ∈ H'
      rw [unitDiscAutOfPosMultiplier_congr (Real.exp_log hd₀_pos)
          (Real.exp_pos (Real.log d₀)) hd₀_pos, ← hg₀_conj]
      exact ⟨g₀, hg₀_H, rfl⟩
    exact S_t.neg_mem hlog_mem
  have hdisc_t : ∃ δ_t > 0, ∀ t ∈ S_t, |t| < δ_t → t = 0 := by
    obtain ⟨-, -, hdisc⟩ := deckRange_eq_one_of_fixed_and_discrete hp_diff hp_cov
    let w_c : ℂ := unitDiscAutFormula c⁻¹ 0
    have hwc_b : w_c ∈ ball (0 : ℂ) 1 := mapsTo_unitDiscAutFormula_ball c⁻¹ (mem_ball_self one_pos)
    obtain ⟨δ₀, hδ₀, hδ₀_one⟩ := hdisc w_c hwc_b
    have hcinv_cont : ContinuousAt (unitDiscAutFormula c⁻¹) 0 :=
      (analyticOnNhd_unitDiscAutFormula_closedBall c⁻¹ 0
        (mem_closedBall_zero_iff.mpr (by norm_num))).continuousAt
    have hhyp_cont : ContinuousAt
        (fun t : ℝ ↦ unitDiscAutFormula (unitDiscAutOfPosMultiplier (Real.exp_pos t)) 0) 0 := by
      have hform : (fun t : ℝ ↦
          unitDiscAutFormula (unitDiscAutOfPosMultiplier (Real.exp_pos t)) 0) =
          fun t : ℝ ↦ (1 - (Real.exp t : ℂ)) / (1 + (Real.exp t : ℂ)) := by
        ext t
        rw [unitDiscAutFormula_unitDiscAutOfPosMultiplier]
        simp
      rw [hform]
      have hexp_c : ContinuousAt (fun t : ℝ ↦ (Real.exp t : ℂ)) 0 :=
        (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt
      refine (continuousAt_const.sub hexp_c).div (continuousAt_const.add hexp_c) ?_
      norm_num
    have h0_val : unitDiscAutFormula (unitDiscAutOfPosMultiplier (Real.exp_pos 0)) 0 = 0 := by
      rw [unitDiscAutOfPosMultiplier_congr Real.exp_zero (Real.exp_pos 0) one_pos,
        unitDiscAutOfPosMultiplier_one, unitDiscAutFormula_one]
    have hcinv_cont' : ContinuousAt (unitDiscAutFormula c⁻¹)
        (unitDiscAutFormula (unitDiscAutOfPosMultiplier (Real.exp_pos 0)) 0) := by
      rw [h0_val]
      exact hcinv_cont
    have hcomp_cont : ContinuousAt ((unitDiscAutFormula c⁻¹) ∘ (fun t : ℝ ↦
        unitDiscAutFormula (unitDiscAutOfPosMultiplier (Real.exp_pos t)) 0)) 0 :=
      ContinuousAt.comp hcinv_cont' hhyp_cont
    have hball_mem := hcomp_cont.eventually
      (by
        change ball w_c δ₀ ∈ 𝓝 (unitDiscAutFormula c⁻¹
          (unitDiscAutFormula (unitDiscAutOfPosMultiplier (Real.exp_pos 0)) 0))
        rw [h0_val]
        exact ball_mem_nhds w_c hδ₀)
    obtain ⟨δ_t, hδ_t, hball_t⟩ := Metric.nhds_basis_ball.mem_iff.mp hball_mem
    refine ⟨δ_t, hδ_t, fun t ht habs ↦ ?_⟩
    obtain ⟨e, he_H, he_eq⟩ := ht
    have he_def : e = c⁻¹ * unitDiscAutOfPosMultiplier (Real.exp_pos t) * c := by
      have he_conj : c * e * c⁻¹ = unitDiscAutOfPosMultiplier (Real.exp_pos t) := he_eq
      calc e = c⁻¹ * (c * e * c⁻¹) * c := by group
        _ = c⁻¹ * unitDiscAutOfPosMultiplier (Real.exp_pos t) * c := by rw [he_conj]
    have hdist_lt : dist (unitDiscAutFormula e w_c) w_c < δ₀ := by
      have ht_mem : t ∈ ball (0 : ℝ) δ_t := by simpa [Real.dist_eq] using habs
      have hmem : dist (unitDiscAutFormula c⁻¹
          (unitDiscAutFormula (unitDiscAutOfPosMultiplier (Real.exp_pos t)) 0)) w_c < δ₀ :=
        hball_t ht_mem
      have heval : unitDiscAutFormula e w_c =
          unitDiscAutFormula c⁻¹
            (unitDiscAutFormula (unitDiscAutOfPosMultiplier (Real.exp_pos t)) 0) := by
        have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr (by norm_num)
        rw [he_def, unitDiscAutFormula_mul
            (c⁻¹ * unitDiscAutOfPosMultiplier (Real.exp_pos t)) c (ball_subset_closedBall hwc_b),
          unitDiscAutFormula_apply_inv c h0_cb,
          unitDiscAutFormula_mul c⁻¹ (unitDiscAutOfPosMultiplier (Real.exp_pos t)) h0_cb]
      rwa [heval]
    have he1 : e = 1 := hδ₀_one e he_H hdist_lt
    have hpt1 : unitDiscAutOfPosMultiplier (Real.exp_pos t) = 1 := by
      rw [← he_eq, he1, map_one]
    have h0_eval := congrArg (fun g ↦ unitDiscAutFormula g 0) hpt1
    rw [unitDiscAutFormula_unitDiscAutOfPosMultiplier, unitDiscAutFormula_one, mul_zero, zero_add,
      div_eq_zero_iff] at h0_eval
    rcases h0_eval with hnum | hden
    · have hexp1 : Real.exp t = 1 := Complex.ofReal_injective (sub_eq_zero.mp hnum).symm
      exact Real.exp_injective (hexp1.trans Real.exp_zero.symm)
    · exfalso
      have hpos : (0 : ℝ) < 1 + Real.exp t := by positivity
      have hne : (1 : ℂ) + (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact hne (by simpa using hden)
  obtain ⟨t_star, ht_star_pos, ht_star_S, hS_iff⟩ :=
    exists_pos_generator_of_discrete_addSubgroup S_t hex_pos_t hdisc_t
  let a₀ : ℝ := Real.exp t_star
  have ha₀_gt1 : 1 < a₀ := Real.one_lt_exp_iff.mpr ht_star_pos
  have ha₀_pos : 0 < a₀ := zero_lt_one.trans ha₀_gt1
  have hlog_a₀ : Real.log a₀ = t_star := Real.log_exp t_star
  -- Show `e_F' := c * e_F * c⁻¹` fixes `1` and `-1`.
  let e_F' : TauCeti.unitDiscAut := c * e_F * c⁻¹
  obtain ⟨hnorm_f, _⟩ := deckRange_conj_mem hp_diff hp_cov hF_bij he_F
  have heF'_norm : ∀ g' ∈ H', e_F' * g' * (e_F')⁻¹ ∈ H' := by
    rintro _ ⟨e, he_H, rfl⟩
    refine ⟨e_F * e * e_F⁻¹, hnorm_f e he_H, ?_⟩
    change c * (e_F * e * e_F⁻¹) * c⁻¹ = (c * e_F * c⁻¹) * (c * e * c⁻¹) * (c * e_F * c⁻¹)⁻¹
    group
  let g_gen : TauCeti.unitDiscAut := unitDiscAutOfPosMultiplier (Real.exp_pos t_star)
  have hgen_H' : g_gen ∈ H' := ht_star_S
  obtain ⟨d_conj, hd_conj, hconj_gen⟩ := hH'_hyp (e_F' * g_gen * (e_F')⁻¹) (heF'_norm g_gen hgen_H')
  have hd_conj_ne1 : d_conj ≠ 1 := fun h1 ↦ by
    subst h1
    rw [unitDiscAutOfPosMultiplier_one] at hconj_gen
    have hgen_1 : g_gen = 1 := by
      have hc_inv := congrArg (fun x ↦ (e_F')⁻¹ * x * e_F') hconj_gen
      simpa [mul_assoc] using hc_inv
    have h0_eval := congrArg (fun g ↦ unitDiscAutFormula g 0) hgen_1
    rw [unitDiscAutFormula_unitDiscAutOfPosMultiplier, unitDiscAutFormula_one, mul_zero, zero_add,
      div_eq_zero_iff] at h0_eval
    rcases h0_eval with hnum | hden
    · exact ht_star_pos.ne' (Real.exp_injective
        ((Complex.ofReal_injective (sub_eq_zero.mp hnum).symm).trans Real.exp_zero.symm))
    · have hpos : (0 : ℝ) < 1 + Real.exp t_star := by positivity
      have hne : (1 : ℂ) + (Real.exp t_star : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact hne (by simpa using hden)
  obtain ⟨hgen_1, hgen_neg1, _, _⟩ :=
    deriv_and_fixedPts_unitDiscAutOfPosMultiplier (Real.exp_pos t_star)
  obtain ⟨_, hfix_conj⟩ := isHyperbolicUnitDiscAut_unitDiscAutOfPosMultiplier hd_conj hd_conj_ne1
  have heF'_1_or : (unitDiscAutBoundaryPerm e_F' 1 : ℂ) = 1 ∨
      (unitDiscAutBoundaryPerm e_F' 1 : ℂ) = -1 := by
    apply (hfix_conj _ (sphere_subset_closedBall (unitDiscAutBoundaryPerm e_F' 1).property)).mp
    rw [← hconj_gen, ← coe_unitDiscAutBoundaryPerm_apply, ← Equiv.Perm.mul_apply,
      ← unitDiscAutBoundaryPerm_mul, inv_mul_cancel_right, unitDiscAutBoundaryPerm_mul,
      Equiv.Perm.mul_apply, hgen_1]
  have heF'_neg1_or : (unitDiscAutBoundaryPerm e_F' (-1) : ℂ) = 1 ∨
      (unitDiscAutBoundaryPerm e_F' (-1) : ℂ) = -1 := by
    apply (hfix_conj _ (sphere_subset_closedBall (unitDiscAutBoundaryPerm e_F' (-1)).property)).mp
    rw [← hconj_gen, ← coe_unitDiscAutBoundaryPerm_apply, ← Equiv.Perm.mul_apply,
      ← unitDiscAutBoundaryPerm_mul, inv_mul_cancel_right, unitDiscAutBoundaryPerm_mul,
      Equiv.Perm.mul_apply, hgen_neg1]
  have h1_ne_neg1 : (1 : Circle) ≠ -1 := fun h12 ↦ by
    have hc := congrArg Subtype.val h12
    norm_num at hc
  have heF'_fixes : unitDiscAutBoundaryPerm e_F' 1 = 1 ∧
      unitDiscAutBoundaryPerm e_F' (-1) = -1 := by
    rcases heF'_1_or with h1 | h1
    · have hc1 : unitDiscAutBoundaryPerm e_F' 1 = 1 := Circle.ext h1
      rcases heF'_neg1_or with h2 | h2
      · exact absurd ((unitDiscAutBoundaryPerm e_F').injective (hc1.trans (Circle.ext h2).symm))
          h1_ne_neg1
      · exact ⟨hc1, Circle.ext h2⟩
    · exfalso
      have hc1 : unitDiscAutBoundaryPerm e_F' 1 = -1 := Circle.ext h1
      have hc2 : unitDiscAutBoundaryPerm e_F' (-1) = 1 := by
        rcases heF'_neg1_or with h2 | h2
        · exact Circle.ext h2
        · exact absurd ((unitDiscAutBoundaryPerm e_F').injective (hc1.trans (Circle.ext h2).symm))
            h1_ne_neg1
      have hsq' : e_F' ^ 2 = 1 := sq_eq_one_of_swaps_one_neg_one hc1 hc2
      have hsq : e_F ^ 2 = 1 := by
        have hconj_sq : c * (e_F ^ 2) * c⁻¹ = 1 := by
          calc c * (e_F ^ 2) * c⁻¹ = (c * e_F * c⁻¹) ^ 2 := by
                rw [sq, sq]
                group
            _ = 1 := hsq'
        have hc_inv := congrArg (fun x ↦ c⁻¹ * x * c) hconj_sq
        simpa [mul_assoc] using hc_inv
      have h0_U : ((p 0 : ℂ) : OnePoint ℂ) ∈ OnePoint.some '' Ω :=
        ⟨p 0, hmaps (mem_ball_self one_pos), rfl⟩
      have hU_dom : OnePoint.some '' Ω ⊆ iterateDom E f 2 := fun x hx ↦
        mem_iterateDom_iff.mpr fun i _ ↦
          (isNormalIterateOn_sphereFatouSet E f).mapsTo_iterate i (hU.1.subset_sphereFatouSet hx)
      have hU_open : IsOpen (OnePoint.some '' Ω) := by
        have heq : OnePoint.some '' Ω = OnePoint.affineChart.symm '' Ω := by
          ext x
          simp [OnePoint.affineChart_symm_apply]
        rw [heq]
        exact OnePoint.affineChart.symm.isOpen_image_of_subset_source hΩ.isOpen fun _ _ ↦ by simp
      refine hf.not_eventuallyEq_iterate_id hnm (by decide : 1 ≤ 2) (hU_dom h0_U) ?_
      filter_upwards [hU_open.mem_nhds h0_U] with x hx
      obtain ⟨y, hyΩ, rfl⟩ := hx
      obtain ⟨z, hz, rfl⟩ := Complex.surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov y hyΩ
      have hz_cb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      have hf2 : f^[2] ((p z : ℂ) : OnePoint ℂ) =
          ((p (unitDiscAutFormula (e_F ^ 2) z) : ℂ) : OnePoint ℂ) := by
        rw [Function.iterate_succ_apply', Function.iterate_one, hF_coe _ (hmaps hz), ← he_F z hz,
          hF_coe _ (hmaps (mapsTo_unitDiscAutFormula_ball e_F hz)),
          ← he_F _ (mapsTo_unitDiscAutFormula_ball e_F hz),
          ← unitDiscAutFormula_mul e_F e_F hz_cb, ← sq]
      rw [hf2, hsq, unitDiscAutFormula_one]
      rfl
  obtain ⟨d_F, hd_F, heF'_eq⟩ :=
    exists_eq_unitDiscAutOfPosMultiplier_of_fixes_one_neg_one heF'_fixes.1 heF'_fixes.2
  -- Descend `p ∘ c⁻¹ ∘ uhpToDisc` along `funnelToAnnulus a₀` to `{r < ‖w‖ < 1}`.
  let uhpToDisc : ℂ → ℂ := fun W ↦ (W - Complex.I) / (W + Complex.I)
  let discToUhp : ℂ → ℂ := fun z ↦ Complex.I * (1 + z) / (1 - z)
  let p_uhp : ℂ → ℂ := fun W ↦ p (unitDiscAutFormula c⁻¹ (uhpToDisc W))
  have huhp_ball : ∀ {W : ℂ}, 0 < W.im → uhpToDisc W ∈ ball (0 : ℂ) 1 := fun {W} hW ↦ by
    have hden_pos : 0 < ‖W + Complex.I‖ := norm_pos_iff.mpr fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp at him
      linarith
    rw [mem_ball_zero_iff, norm_div, div_lt_one hden_pos,
      ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.I_re, Complex.sub_im, Complex.I_im, Complex.add_re,
      Complex.add_im]
    linarith
  have huhp_inv : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      0 < (discToUhp z).im ∧ uhpToDisc (discToUhp z) = z := fun {z} hz ↦ by
    have h1z : 1 - z ≠ 0 := fun h0 ↦ (mem_ball_zero_iff.mp hz).ne (by
      rw [← sub_eq_zero.mp h0, norm_one])
    have him_pos : 0 < (discToUhp z).im := by
      dsimp only [discToUhp]
      rw [mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
        Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
      refine div_pos ?_ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1z))
      have hz2 := Complex.normSq_apply z
      rw [Complex.normSq_eq_norm_sq] at hz2
      have hlt : ‖z‖ ^ 2 < 1 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
        Complex.sub_im]
      linarith
    refine ⟨him_pos, ?_⟩
    dsimp only [uhpToDisc, discToUhp]
    have hsum_eq : Complex.I * (1 + z) / (1 - z) + Complex.I = 2 * Complex.I / (1 - z) := by
      field_simp [h1z]
      ring
    have hden : Complex.I * (1 + z) / (1 - z) + Complex.I ≠ 0 := by
      rw [hsum_eq]
      exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h1z
    field_simp [h1z, hden]
    ring
  have hdisc_uhp : ∀ {W : ℂ}, 0 < W.im → discToUhp (uhpToDisc W) = W := fun {W} hW ↦ by
    have hwI : W + Complex.I ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp at him
      linarith
    dsimp only [discToUhp, uhpToDisc]
    have hden : (1 : ℂ) - (W - Complex.I) / (W + Complex.I) ≠ 0 := by
      rw [one_sub_div hwI]
      have h2 : W + Complex.I - (W - Complex.I) = 2 * Complex.I := by ring
      rw [h2]
      exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hwI
    field_simp [hwI, hden]
    ring
  have hp_uhp_eq_iff : ∀ {W₁ W₂ : ℂ}, 0 < W₁.im → 0 < W₂.im →
      (p_uhp W₁ = p_uhp W₂ ↔ ∃ n : ℤ, W₁ = (a₀ : ℂ) ^ n * W₂) :=
    fun {W₁ W₂} hW₁ hW₂ ↦ by
      have hz₁ := huhp_ball hW₁
      have hz₂ := huhp_ball hW₂
      have hcz₁ := mapsTo_unitDiscAutFormula_ball c⁻¹ hz₁
      have hcz₂ := mapsTo_unitDiscAutFormula_ball c⁻¹ hz₂
      constructor
      · intro hpeq
        have hreg := Complex.isRegular_restrict_of_isHyperbolicDomain hΩ hp_diff hp_cov
        obtain ⟨γ, hγ⟩ := hreg.exists_apply_eq
          (Subtype.ext hpeq.symm :
            hmaps.restrict p (ball (0 : ℂ) 1) Ω ⟨_, hcz₂⟩ =
              hmaps.restrict p (ball (0 : ℂ) 1) Ω ⟨_, hcz₁⟩)
        let e : TauCeti.unitDiscAut := Complex.deckToUnitDiscAut hp_diff hp_cov γ
        have he_H : e ∈ H := ⟨γ, rfl⟩
        have he_apply : unitDiscAutFormula e (unitDiscAutFormula c⁻¹ (uhpToDisc W₂)) =
            unitDiscAutFormula c⁻¹ (uhpToDisc W₁) := by
          dsimp only [e]
          rw [unitDiscAutFormula_deckToUnitDiscAut hp_diff hp_cov γ hcz₂]
          exact congrArg Subtype.val hγ
        let g' : TauCeti.unitDiscAut := c * e * c⁻¹
        obtain ⟨d, hd, hg'_eq⟩ := hH'_hyp g' ⟨e, he_H, rfl⟩
        have hlog_S : Real.log d ∈ S_t := by
          change unitDiscAutOfPosMultiplier (Real.exp_pos (Real.log d)) ∈ H'
          rw [unitDiscAutOfPosMultiplier_congr (Real.exp_log hd) (Real.exp_pos (Real.log d)) hd,
            ← hg'_eq]
          exact ⟨e, he_H, rfl⟩
        obtain ⟨k, hk⟩ := (hS_iff (Real.log d)).mp hlog_S
        refine ⟨-k, ?_⟩
        have hd_pow : d⁻¹ = a₀ ^ (-k) := by
          have hexp := congrArg Real.exp hk
          rw [Real.exp_log hd, exp_int_mul_local] at hexp
          change d = a₀ ^ k at hexp
          rw [hexp, ← zpow_neg]
        have hg'_z₂ : unitDiscAutFormula g' (uhpToDisc W₂) = uhpToDisc W₁ := by
          dsimp only [g']
          rw [unitDiscAutFormula_mul (c * e) c⁻¹ (ball_subset_closedBall hz₂),
            unitDiscAutFormula_mul c e (ball_subset_closedBall hcz₂), he_apply,
            unitDiscAutFormula_apply_inv c (ball_subset_closedBall hz₁)]
        rw [hg'_eq, uhpToDisc_posMultiplier hd hW₂] at hg'_z₂
        have hdW₂_im : 0 < (((d⁻¹ : ℝ) : ℂ) * W₂).im := by
          rw [Complex.im_ofReal_mul]
          exact mul_pos (inv_pos.mpr hd) hW₂
        have hW_eq := congrArg discToUhp hg'_z₂
        rw [hdisc_uhp hdW₂_im, hdisc_uhp hW₁] at hW_eq
        rw [← hW_eq, hd_pow]
        push_cast
        rfl
      · rintro ⟨n, rfl⟩
        have hnt_S : ((-n : ℤ) : ℝ) * t_star ∈ S_t := (hS_iff _).mpr ⟨-n, rfl⟩
        obtain ⟨e, he_H, he_eq⟩ := hnt_S
        have hd_inv : (Real.exp (((-n : ℤ) : ℝ) * t_star))⁻¹ = a₀ ^ n := by
          rw [exp_int_mul_local, zpow_neg, inv_inv]
        have haW_im : 0 < ((a₀ : ℂ) ^ n * W₂).im := by
          have hcast : (a₀ : ℂ) ^ n = ((a₀ ^ n : ℝ) : ℂ) := by norm_cast
          rw [hcast, Complex.im_ofReal_mul]
          exact mul_pos (zpow_pos ha₀_pos n) hW₂
        have huhp_eq : uhpToDisc ((a₀ : ℂ) ^ n * W₂) =
            unitDiscAutFormula
              (unitDiscAutOfPosMultiplier (Real.exp_pos (((-n : ℤ) : ℝ) * t_star)))
              (uhpToDisc W₂) := by
          rw [uhpToDisc_posMultiplier (Real.exp_pos _) hW₂, hd_inv]
          push_cast
          rfl
        dsimp only [p_uhp]
        rw [huhp_eq, ← he_eq]
        change p (unitDiscAutFormula c⁻¹ (unitDiscAutFormula (c * e * c⁻¹) (uhpToDisc W₂))) = _
        have he_def : c⁻¹ * (c * e * c⁻¹) = e * c⁻¹ := by group
        rw [← unitDiscAutFormula_mul c⁻¹ (c * e * c⁻¹) (ball_subset_closedBall hz₂), he_def,
          unitDiscAutFormula_mul e c⁻¹ (ball_subset_closedBall hz₂),
          (mem_deckRange_iff hp_diff hp_cov e).mp he_H _ hcz₂]
  -- Parameterize `{r < ‖w‖ < 1}` by `R₀ := exp (2 * π * π / log a₀)` and `r := R₀⁻¹`.
  have hlog_a₀_pos : 0 < Real.log a₀ := Real.log_pos ha₀_gt1
  let R₀ : ℝ := Real.exp (2 * Real.pi * Real.pi / Real.log a₀)
  have hR₀_gt1 : 1 < R₀ :=
    Real.one_lt_exp_iff.mpr (div_pos (mul_pos Real.two_pi_pos Real.pi_pos) hlog_a₀_pos)
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀_gt1
  let r : ℝ := R₀⁻¹
  have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hR₀_pos, inv_lt_one_of_one_lt₀ hR₀_gt1⟩
  let ann : Set ℂ := {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1}
  let φ_plan : ℂ → ℂ := fun w ↦ p_uhp (Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w))
  let φ : ℂ → OnePoint ℂ := fun w ↦ (φ_plan w : OnePoint ℂ)
  have hann_bounds : ∀ {w : ℂ}, w ∈ ann →
      1 < ‖(R₀ : ℂ) * w‖ ∧ ‖(R₀ : ℂ) * w‖ < R₀ := fun {w} hw ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le]
    refine ⟨?_, ?_⟩
    · calc (1 : ℝ) = R₀ * r := (mul_inv_cancel₀ hR₀_pos.ne').symm
        _ < R₀ * ‖w‖ := mul_lt_mul_of_pos_left hw.1 hR₀_pos
    · calc R₀ * ‖w‖ < R₀ * 1 := mul_lt_mul_of_pos_left hw.2 hR₀_pos
        _ = R₀ := mul_one R₀
  have hann_spec : ∀ {w : ℂ}, w ∈ ann →
      0 < (Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w)).im ∧
      (Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w)).arg < Real.pi ∧
      Fuchsian.funnelToAnnulus a₀ (Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w)) = (R₀ : ℂ) * w :=
    fun {w} hw ↦ Fuchsian.annulusToFunnel_mem_sector_and_rightInv ha₀_gt1 le_rfl
      (hann_bounds hw).1 (hann_bounds hw).2
  have hφ_plan_bij : BijOn φ_plan ann Ω := by
    refine ⟨fun w hw ↦
      hmaps (mapsTo_unitDiscAutFormula_ball c⁻¹ (huhp_ball (hann_spec hw).1)),
      fun w₁ hw₁ w₂ hw₂ hp_eq ↦ ?_, ?_⟩
    · have hf_eq : Fuchsian.funnelToAnnulus a₀ (Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w₁)) =
          Fuchsian.funnelToAnnulus a₀ (Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w₂)) :=
        (Fuchsian.funnelToAnnulus_eq_iff ha₀_gt1 (hann_spec hw₁).1 (hann_spec hw₂).1).mpr
          ((hp_uhp_eq_iff (hann_spec hw₁).1 (hann_spec hw₂).1).mp hp_eq)
      rw [(hann_spec hw₁).2.2, (hann_spec hw₂).2.2] at hf_eq
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀_pos.ne') hf_eq
    · intro y hyΩ
      obtain ⟨u, hu, rfl⟩ := Complex.surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov y hyΩ
      let z : ℂ := unitDiscAutFormula c u
      have hz_b : z ∈ ball (0 : ℂ) 1 := mapsTo_unitDiscAutFormula_ball c hu
      let W : ℂ := discToUhp z
      have hW_im : 0 < W.im := (huhp_inv hz_b).1
      have hW_arg : W.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi W)
        (fun hpi ↦ hW_im.ne' (Complex.arg_eq_pi_iff.mp hpi).2)
      have hu_mem : Fuchsian.funnelToAnnulus a₀ W ∈
          {v : ℂ | 1 < ‖v‖ ∧ ‖v‖ < R₀} := by
        rw [← Fuchsian.image_funnelToAnnulus_sector ha₀_gt1 le_rfl]
        exact ⟨W, ⟨hW_im, hW_arg⟩, rfl⟩
      let w : ℂ := Fuchsian.funnelToAnnulus a₀ W / (R₀ : ℂ)
      have hw_mul : (R₀ : ℂ) * w = Fuchsian.funnelToAnnulus a₀ W :=
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR₀_pos.ne')
      have hw_ann : w ∈ ann := by
        dsimp only [ann, w]
        rw [mem_ofPred_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le]
        refine ⟨?_, (div_lt_one hR₀_pos).mpr hu_mem.2⟩
        rw [lt_div_iff₀ hR₀_pos]
        calc r * R₀ = 1 := inv_mul_cancel₀ hR₀_pos.ne'
          _ < ‖Fuchsian.funnelToAnnulus a₀ W‖ := hu_mem.1
      refine ⟨w, hw_ann, ?_⟩
      have hf_eq : Fuchsian.funnelToAnnulus a₀ (Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w)) =
          Fuchsian.funnelToAnnulus a₀ W := (hann_spec hw_ann).2.2.trans hw_mul
      have hp_eq : p_uhp (Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w)) = p_uhp W :=
        (hp_uhp_eq_iff (hann_spec hw_ann).1 hW_im).mpr
          ((Fuchsian.funnelToAnnulus_eq_iff ha₀_gt1 (hann_spec hw_ann).1 hW_im).mp hf_eq)
      dsimp only [φ_plan]
      rw [hp_eq]
      dsimp only [p_uhp, W]
      rw [(huhp_inv hz_b).2, unitDiscAutFormula_inv c (ball_subset_closedBall hu)]
  have hφ_bij : BijOn φ ann (OnePoint.some '' Ω) :=
    (OnePoint.coe_injective.injOn.bijOn_image).comp hφ_plan_bij
  have hann_open : IsOpen ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hφ_plan_diff : DifferentiableOn ℂ φ_plan ann := fun w₀ hw₀ ↦ by
    let W₀ : ℂ := Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w₀)
    have hW₀_im : 0 < W₀.im := (hann_spec hw₀).1
    have hW₀_arg : W₀.arg < Real.pi := (hann_spec hw₀).2.1
    have hfW₀ : Fuchsian.funnelToAnnulus a₀ W₀ = (R₀ : ℂ) * w₀ := (hann_spec hw₀).2.2
    obtain ⟨U_u, hUu_open, hu₀_Uu, s_loc, hs_diff, hs_u₀, hs_maps, hs_inv⟩ :=
      Fuchsian.exists_local_holomorphic_inverse_funnelToAnnulus ha₀_gt1 le_rfl hW₀_im hW₀_arg
    rw [hfW₀] at hu₀_Uu hs_u₀
    let V_w : Set ℂ := ann ∩ (fun w ↦ (R₀ : ℂ) * w) ⁻¹' U_u
    have hVw_open : IsOpen V_w :=
      hann_open.inter (hUu_open.preimage (continuous_const.mul continuous_id))
    have hw₀_Vw : w₀ ∈ V_w := ⟨hw₀, hu₀_Uu⟩
    have hs_comp_at : DifferentiableAt ℂ (fun w ↦ s_loc ((R₀ : ℂ) * w)) w₀ :=
      ((hs_diff _ hu₀_Uu).differentiableAt (hUu_open.mem_nhds hu₀_Uu)).comp w₀
        (differentiableAt_id.const_mul (R₀ : ℂ))
    have hs_im0 : 0 < (s_loc ((R₀ : ℂ) * w₀)).im := (hs_maps hu₀_Uu).1
    have huhp_at : DifferentiableAt ℂ uhpToDisc (s_loc ((R₀ : ℂ) * w₀)) := by
      have hwI : s_loc ((R₀ : ℂ) * w₀) + Complex.I ≠ 0 := fun h0 ↦ by
        have him := congrArg Complex.im h0
        simp at him
        linarith
      exact (differentiableAt_id.sub_const Complex.I).div
        (differentiableAt_id.add_const Complex.I) hwI
    have hcinv_at : DifferentiableAt ℂ (unitDiscAutFormula c⁻¹)
        (uhpToDisc (s_loc ((R₀ : ℂ) * w₀))) :=
      (differentiableOn_unitDiscAutFormula_ball c⁻¹).differentiableAt
        (isOpen_ball.mem_nhds (huhp_ball hs_im0))
    have hp_at : DifferentiableAt ℂ p
        (unitDiscAutFormula c⁻¹ (uhpToDisc (s_loc ((R₀ : ℂ) * w₀)))) :=
      hp_diff.differentiableAt (isOpen_ball.mem_nhds
        (mapsTo_unitDiscAutFormula_ball c⁻¹ (huhp_ball hs_im0)))
    have hcomp_diff : DifferentiableAt ℂ (fun w ↦ p_uhp (s_loc ((R₀ : ℂ) * w))) w₀ :=
      (hp_at.comp w₀ (hcinv_at.comp w₀ (huhp_at.comp w₀ hs_comp_at))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hev_eq : φ_plan =ᶠ[𝓝 w₀] (fun w ↦ p_uhp (s_loc ((R₀ : ℂ) * w))) := by
      filter_upwards [hVw_open.mem_nhds hw₀_Vw] with w hw
      have h1 := (hann_spec hw.1).2.2
      have h2 := hs_inv ((R₀ : ℂ) * w) hw.2
      exact (hp_uhp_eq_iff (hann_spec hw.1).1 (hs_maps hw.2).1).mpr
        ((Fuchsian.funnelToAnnulus_eq_iff ha₀_gt1 (hann_spec hw.1).1 (hs_maps hw.2).1).mp
          (h1.trans h2.symm))
    exact (hcomp_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
  have hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ ann := fun w hw ↦
    (OnePoint.mdifferentiableAt_coe_comp_iff.mpr (mdifferentiableAt_iff_differentiableAt.mpr
      ((hφ_plan_diff w hw).differentiableAt (hann_open.mem_nhds hw)))).mdifferentiableWithinAt
  -- Conjugacy `f (φ w) = φ (exp (2 * π * θ * I) * w)` with `θ := -log (d_F⁻¹) / log a₀`.
  let lam_F : ℝ := d_F⁻¹
  have hlam_F_pos : 0 < lam_F := inv_pos.mpr hd_F
  let θ : ℝ := -Real.log lam_F / Real.log a₀
  have hrot_norm : ‖Complex.exp (2 * Real.pi * θ * Complex.I)‖ = 1 := by
    have hexp_eq : 2 * Real.pi * θ * Complex.I = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      rfl
    rw [hexp_eq, Complex.norm_exp_ofReal_mul_I]
  have hconj : ∀ w ∈ ann, f (φ w) = φ (Complex.exp (2 * Real.pi * θ * Complex.I) * w) :=
    fun w hw ↦ by
      let W : ℂ := Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w)
      have hW_im : 0 < W.im := (hann_spec hw).1
      have hW_ne0 : W ≠ 0 := fun h0 ↦ by simp [h0] at hW_im
      have hz_b : uhpToDisc W ∈ ball (0 : ℂ) 1 := huhp_ball hW_im
      have hcz_b : unitDiscAutFormula c⁻¹ (uhpToDisc W) ∈ ball (0 : ℂ) 1 :=
        mapsTo_unitDiscAutFormula_ball c⁻¹ hz_b
      have heF_uhp : F (p_uhp W) = p_uhp ((lam_F : ℂ) * W) := by
        dsimp only [p_uhp]
        rw [← he_F _ hcz_b]
        have hrel : e_F * c⁻¹ = c⁻¹ * e_F' := by simp [e_F', mul_assoc]
        rw [← unitDiscAutFormula_mul e_F c⁻¹ (ball_subset_closedBall hz_b), hrel,
          unitDiscAutFormula_mul c⁻¹ e_F' (ball_subset_closedBall hz_b), heF'_eq,
          uhpToDisc_posMultiplier hd_F hW_im]
      let w' : ℂ := Complex.exp (2 * Real.pi * θ * Complex.I) * w
      have hw'_ann : w' ∈ ann := by
        dsimp only [ann, w']
        rw [mem_ofPred_eq, norm_mul, hrot_norm, one_mul]
        exact hw
      have hlamW_im : 0 < ((lam_F : ℂ) * W).im := by
        rw [Complex.im_ofReal_mul]
        exact mul_pos hlam_F_pos hW_im
      have hfunnel_lam : Fuchsian.funnelToAnnulus a₀ ((lam_F : ℂ) * W) = (R₀ : ℂ) * w' := by
        rw [Fuchsian.funnelToAnnulus_def, Complex.log_ofReal_mul hlam_F_pos hW_ne0]
        have hlogaC : (Real.log a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_a₀_pos.ne'
        have hsplit : -2 * (Real.pi : ℂ) * Complex.I *
            ((Real.log lam_F : ℂ) + Complex.log W) / (Real.log a₀ : ℂ) =
            2 * Real.pi * θ * Complex.I +
              (-2 * Real.pi * Complex.I * Complex.log W / Real.log a₀) := by
          dsimp only [θ]
          push_cast
          field_simp [hlogaC]
          ring
        rw [hsplit, Complex.exp_add, ← Fuchsian.funnelToAnnulus_def, (hann_spec hw).2.2]
        dsimp only [w']
        ring
      have hp_eq : p_uhp ((lam_F : ℂ) * W) =
          p_uhp (Fuchsian.annulusToFunnel a₀ ((R₀ : ℂ) * w')) :=
        (hp_uhp_eq_iff hlamW_im (hann_spec hw'_ann).1).mpr
          ((Fuchsian.funnelToAnnulus_eq_iff ha₀_gt1 hlamW_im (hann_spec hw'_ann).1).mp
            (hfunnel_lam.trans (hann_spec hw'_ann).2.2.symm))
      dsimp only [φ, φ_plan]
      rw [hF_coe _ (hφ_plan_bij.mapsTo hw), heF_uhp, hp_eq]
  have hθ_irr : Irrational θ := by
    refine irrational_of_forall_pow_exp_two_pi_ne_one fun N hN hpow1 ↦ ?_
    let lam : ℂ := Complex.exp (2 * Real.pi * θ * Complex.I)
    have hconj_lam : ∀ w ∈ ann, f (φ w) = φ (lam * w) := hconj
    have hrot_iter : ∀ n : ℕ, ∀ w ∈ ann, f^[n] (φ w) = φ (lam ^ n * w) := by
      intro n
      induction n with
      | zero =>
        intro w _
        simp
      | succ n ih =>
        intro w hw
        have hnw : lam ^ n * w ∈ ann := by
          dsimp only [ann, lam]
          rw [mem_ofPred_eq, norm_mul, norm_pow, hrot_norm, one_pow, one_mul]
          exact hw
        rw [Function.iterate_succ_apply', ih w hw, hconj_lam _ hnw, pow_succ', mul_assoc]
    let w₀ : ℂ := (((r + 1) / 2 : ℝ) : ℂ)
    have hw₀_ann : w₀ ∈ ann := by
      dsimp only [ann, w₀]
      rw [mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr_mem.1])]
      exact ⟨by linarith [hr_mem.2], by linarith [hr_mem.2]⟩
    have hw₀_U : φ w₀ ∈ OnePoint.some '' Ω := hφ_bij.mapsTo hw₀_ann
    have hU_dom : OnePoint.some '' Ω ⊆ iterateDom E f N := fun x hx ↦
      mem_iterateDom_iff.mpr fun j _ ↦
        (isNormalIterateOn_sphereFatouSet E f).mapsTo_iterate j (hU.1.subset_sphereFatouSet hx)
    have hU_open : IsOpen (OnePoint.some '' Ω) := by
      have heq : OnePoint.some '' Ω = OnePoint.affineChart.symm '' Ω := by
        ext x
        simp [OnePoint.affineChart_symm_apply]
      rw [heq]
      exact OnePoint.affineChart.symm.isOpen_image_of_subset_source hΩ.isOpen fun _ _ ↦ by simp
    refine hf.not_eventuallyEq_iterate_id hnm hN (hU_dom hw₀_U) ?_
    filter_upwards [hU_open.mem_nhds hw₀_U] with x hx
    obtain ⟨w, hw, rfl⟩ := hφ_bij.surjOn hx
    have hpow_lam : lam ^ N = 1 := hpow1
    rw [hrot_iter N w hw, hpow_lam, one_mul]
    rfl
  exact ⟨hU, r, φ, θ, hr_mem.1, hr_mem.2, hθ_irr, hφ_bij, hφ_md, hconj⟩

/-- **Classification of Planar Rotation Domains**: if $U = \iota(\Omega)$ is an invariant Fatou
component of a non-Möbius map $f \in \mathbb{K}$ with $\Omega \subseteq \mathbb{C}$ open and
connected, and $f|_U$ is represented on $\Omega$ by a holomorphic bijection $F \colon \Omega \to
\Omega$ admitting a strictly increasing sequence $m_j$ with $F^{[m_j]} \to \mathrm{id}$ locally
uniformly on $\Omega$, then $U$ is either a Siegel disk or a Herman ring. -/
theorem isSiegelDisk_or_isHermanRing_of_planar_rotation {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f)
    {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hU : IsInvariantFatouComponent E f (OnePoint.some '' Ω))
    {F : ℂ → ℂ} (hF_bij : BijOn F Ω Ω) (hF_diff : DifferentiableOn ℂ F Ω)
    (hF_coe : ∀ z ∈ Ω, f (z : OnePoint ℂ) = (F z : OnePoint ℂ))
    {m_seq : ℕ → ℕ} (hm_strict : StrictMono m_seq)
    (hF_rot : TendstoLocallyUniformlyOn (fun j z ↦ F^[m_seq j] z) id atTop Ω) :
    IsSiegelDisk E f (OnePoint.some '' Ω) ∨ IsHermanRing E f (OnePoint.some '' Ω) := by
  classical
  -- Extract two distinct finite points of `sphereJuliaSet E f`, both omitted by `Ω`.
  have hJ_inf : (sphereJuliaSet E f).Infinite := hf.infinite_sphereJuliaSet hnm
  let embJ := hJ_inf.natEmbedding (sphereJuliaSet E f)
  have hex_two_fin : ∃ a b : ℂ, a ≠ b ∧ a ∉ Ω ∧ b ∉ Ω := by
    let p₀ : OnePoint ℂ := (embJ 0).val
    let p₁ : OnePoint ℂ := (embJ 1).val
    let p₂ : OnePoint ℂ := (embJ 2).val
    have hp01 : p₀ ≠ p₁ := fun h ↦ (by decide : (0 : ℕ) ≠ 1) (embJ.injective (Subtype.ext h))
    have hp02 : p₀ ≠ p₂ := fun h ↦ (by decide : (0 : ℕ) ≠ 2) (embJ.injective (Subtype.ext h))
    have hp12 : p₁ ≠ p₂ := fun h ↦ (by decide : (1 : ℕ) ≠ 2) (embJ.injective (Subtype.ext h))
    have hp₀_J : p₀ ∈ sphereJuliaSet E f := (embJ 0).property
    have hp₁_J : p₁ ∈ sphereJuliaSet E f := (embJ 1).property
    have hp₂_J : p₂ ∈ sphereJuliaSet E f := (embJ 2).property
    have hnot_Ω : ∀ {z : ℂ}, (z : OnePoint ℂ) ∈ sphereJuliaSet E f → z ∉ Ω := fun {z} hzJ hzΩ ↦
      hzJ (hU.1.subset_sphereFatouSet ⟨z, hzΩ, rfl⟩)
    by_cases h0 : p₀ = (∞ : OnePoint ℂ)
    · obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hp01 (h0.trans h.symm))
      obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hp02 (h0.trans h.symm))
      exact ⟨a, b, fun hab ↦ hp12 (ha.symm.trans ((congrArg OnePoint.some hab).trans hb)),
        hnot_Ω (ha.symm ▸ hp₁_J), hnot_Ω (hb.symm ▸ hp₂_J)⟩
    · obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp h0
      by_cases h1 : p₁ = (∞ : OnePoint ℂ)
      · obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hp12 (h1.trans h.symm))
        exact ⟨a, b, fun hab ↦ hp02 (ha.symm.trans ((congrArg OnePoint.some hab).trans hb)),
          hnot_Ω (ha.symm ▸ hp₀_J), hnot_Ω (hb.symm ▸ hp₂_J)⟩
      · obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.mp h1
        exact ⟨a, b, fun hab ↦ hp01 (ha.symm.trans ((congrArg OnePoint.some hab).trans hb)),
          hnot_Ω (ha.symm ▸ hp₀_J), hnot_Ω (hb.symm ▸ hp₁_J)⟩
  obtain ⟨a, b, hab, haΩ, hbΩ⟩ := hex_two_fin
  have hΩ : Complex.IsHyperbolicDomain Ω :=
    Complex.isHyperbolicDomain_of_omits_two hΩo hΩc hab haΩ hbΩ
  obtain ⟨-, -, p, hmaps, hp_diff, hp_cov⟩ := id hΩ
  obtain ⟨e_F, he_F⟩ := lift_biholomorph_to_unitDiscAut hΩ hp_diff hp_cov hF_bij hF_diff
  obtain ⟨d_seq, hd_mem, hh0, -, hcomm_ev⟩ :=
    exists_commuting_approx_seq hΩ hp_diff hp_cov hF_bij he_F hF_rot
  by_cases htriv : ∀ e ∈ (Complex.deckToUnitDiscAut hp_diff hp_cov).range, e = 1
  · exact Or.inl (isSiegelDisk_of_trivial_deck hf hnm hΩ hU hF_coe hp_diff hp_cov he_F hm_strict
      hd_mem hh0 htriv)
  · push Not at htriv
    obtain ⟨g₀, hg₀_H, hg₀_ne1⟩ := htriv
    obtain ⟨-, hno_ell, -⟩ := deckRange_eq_one_of_fixed_and_discrete hp_diff hp_cov
    rcases trichotomy_of_ne_one hg₀_ne1 with hell | hhyp | hpar
    · exact False.elim (hno_ell g₀ hg₀_H hg₀_ne1 hell)
    · exact Or.inr (isHermanRing_of_isHyperbolicUnitDiscAut_deck hf hnm hΩ hU hF_bij hF_coe
        hp_diff hp_cov he_F hm_strict hd_mem hcomm_ev hg₀_H hhyp)
    · exact False.elim (not_isParabolicUnitDiscAut_deck hf hnm hΩ hU hF_coe hp_diff hp_cov he_F
        hm_strict hd_mem hcomm_ev hg₀_H hpar)

end HermanRingAndMain

end Dynamics
