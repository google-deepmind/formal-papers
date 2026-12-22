module

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.PurelyInfiniteCalc
public import Mathlib.Analysis.Convex.Extreme

import PaperLib.Analysis.CStarAlgebra.Calkin
import PaperLib.Analysis.CStarAlgebra.Irreducible
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Lattice

/-!
# Akemann–Anderson–Pedersen Pure State Excision and Glimm's Lemma

Develops (under standard Lean axioms) excision of states on unital simple infinite-dimensional and
purely infinite
simple $C^*$-algebras:
- `CStarAlgebra.Kirchberg.irreducible_vector_state_excision`: Akemann–Anderson–Pedersen excision
  for any unit vector state `⟪ξ, π(·) ξ⟫` of an irreducible representation `π`, proved directly
  from the self-adjoint bicommutant theorem
  (`StarSubalgebra.closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint`).
- `CStarAlgebra.Kirchberg.exists_ortho_vector_approx_pure_state`: approximating any pure state
  by a unit vector in the orthogonal complement of any finite-dimensional subspace using the Calkin
  isometry `π(A) ∩ K(H) = {0}`.
- `CStarAlgebra.Kirchberg.glimm_vector_approx_state`: Glimm's lemma via Krein–Milman on
  `TauCeti.stateSpace A` and inductive orthogonal vector states.
- `CStarAlgebra.Kirchberg.state_excision`: excision of any state on a unital simple
  infinite-dimensional $C^*$-algebra.
- `CStarAlgebra.Kirchberg.exists_isometry_excise_state`: exact isometry excision
  `star W * W = 1` and `‖star W * a * W - σ a • 1‖ < ε` on any unital purely infinite simple
  $C^*$-algebra.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology

namespace CStarAlgebra.Kirchberg

section IrreducibleExcision

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma vectorState_nonneg (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) {a : A} (ha : 0 ≤ a) :
    0 ≤ (⟪ξ, π a ξ⟫_ℂ).re := by
  obtain ⟨r, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have h1 : ⟪ξ, π (star r * r) ξ⟫_ℂ = ⟪π r ξ, π r ξ⟫_ℂ := by
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [h1, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

private lemma vectorState_re_mono (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) {a b : A} (hab : a ≤ b) :
    (⟪ξ, π a ξ⟫_ℂ).re ≤ (⟪ξ, π b ξ⟫_ℂ).re := by
  have h0 : 0 ≤ (⟪ξ, π (b - a) ξ⟫_ℂ).re := vectorState_nonneg π ξ (sub_nonneg.mpr hab)
  rw [map_sub, sub_apply, inner_sub_right, Complex.sub_re] at h0
  linarith

omit [PartialOrder A] [StarOrderedRing A] in
private lemma vectorState_star_mul_self_re (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (x : A) :
    (⟪ξ, π (star x * x) ξ⟫_ℂ).re = ‖π x ξ‖ ^ 2 := by
  have h1 : ⟪ξ, π (star x * x) ξ⟫_ℂ = ⟪π x ξ, π x ξ⟫_ℂ := by
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [h1, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma star_mul_le_star_mul_of_le {a b c : A} (hab : a ≤ b) :
    star c * a * c ≤ star c * b * c := by
  have h0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hconj : 0 ≤ star c * (b - a) * c := star_left_conjugate_nonneg h0 c
  rw [mul_sub, sub_mul] at hconj
  exact sub_nonneg.mp hconj

/-- **Akemann–Anderson–Pedersen excision for irreducible vector states**: for any irreducible
unital `*`-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` and any unit vector `ξ : H`, the vector state
`a ↦ ⟪ξ, π a ξ⟫_ℂ` is excised on any finite set `F : Finset A` to accuracy `ε > 0` by a positive
norm-one element `h : A`. -/
theorem irreducible_vector_state_excision
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : π.IsIrreducible)
    {ξ : H} (hξ : ‖ξ‖ = 1) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : A, 0 ≤ h ∧ ‖h‖ = 1 ∧
      ∀ a ∈ F, ‖h * a * h - ⟪ξ, π a ξ⟫_ℂ • (h * h)‖ < ε := by
  let ω : A → ℂ := fun a ↦ ⟪ξ, π a ξ⟫_ℂ
  have hω1 : ω 1 = 1 := by
    simp only [ω, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ]
    norm_num
  have hω_le (a : A) : ‖ω a‖ ≤ ‖a‖ := by
    calc ‖⟪ξ, π a ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖π a ξ‖ := norm_inner_le_norm _ _
      _ = ‖π a ξ‖ := by rw [hξ, one_mul]
      _ ≤ ‖π a‖ * ‖ξ‖ := (π a).le_opNorm ξ
      _ = ‖π a‖ := by rw [hξ, mul_one]
      _ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a
  let b : A → A := fun a ↦ a - ω a • 1
  have hb_orth (a : A) : ⟪ξ, π (b a) ξ⟫_ℂ = 0 := by
    simp only [b, map_sub, map_smul, map_one, sub_apply,
      smul_apply, one_apply_eq_self, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
    simp [ω]
  -- Projection `Q = 1 - P_{ℂ ξ}`
  let K₀ : Submodule ℂ H := Submodule.span ℂ {ξ}
  have _ : FiniteDimensional ℂ K₀ := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton ξ)
  have _ : CompleteSpace K₀ := FiniteDimensional.completeSpace ℂ K₀
  let Q : H →L[ℂ] H := 1 - K₀.starProjection
  have hQ_sa : IsSelfAdjoint Q := (IsSelfAdjoint.one _).sub (isSelfAdjoint_starProjection K₀)
  have hQ_ξ : Q ξ = 0 := by
    simp only [Q, sub_apply, one_apply_eq_self]
    have hmem : ξ ∈ K₀ := Submodule.mem_span_singleton_self ξ
    rw [K₀.starProjection_eq_self_iff.mpr hmem, sub_self]
  have hQ_b (a : A) : Q (π (b a) ξ) = π (b a) ξ := by
    have horth : π (b a) ξ ∈ K₀ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, hb_orth a, mul_zero]
    dsimp only [Q]
    rw [← Submodule.starProjection_orthogonal' K₀]
    exact K₀ᗮ.starProjection_eq_self_iff.mpr horth
  -- By irreducibility, `(π.range)'' = ⊤`, so `Q ∈ (π.range)''`
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := π.range
  have hvn_top : π.toNonUnitalStarAlgHom.vonNeumannAlgebra = ⊤ :=
    ((NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_vonNeumannAlgebra_eq_top).mp
      (StarAlgHom.isIrreducible_iff.mp hπ)).2
  have hQ_cc : Q ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
    have hcoe : (S : Set (H →L[ℂ] H)) = Set.range π.toNonUnitalStarAlgHom := by
      ext T; exact Iff.rfl
    rw [← VonNeumannAlgebra.coe_adjoin_of_star_subset (StarMemClass.star_coe_eq S).subset, hcoe]
    change Q ∈ (π.toNonUnitalStarAlgHom.vonNeumannAlgebra : Set (H →L[ℂ] H))
    rw [hvn_top]
    exact SetLike.mem_coe.mpr VonNeumannAlgebra.mem_top
  -- Parameters `δ` and `η`
  let δ : ℝ := (ε / 9) ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hsqrt_δ : Real.sqrt δ = ε / 9 := Real.sqrt_sq (by positivity)
  let M : ℝ := (∑ a ∈ F, (1 + ‖b a‖ ^ 2)) + 1
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ a ∈ F, (1 + ‖b a‖ ^ 2) :=
      Finset.sum_nonneg fun a _ ↦ by positivity
    linarith
  let η : ℝ := Real.sqrt (δ / (2 * M))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη_sq : η ^ 2 = δ / (2 * M) := Real.sq_sqrt (by positivity)
  -- SOT approximation of `Q` by a self-adjoint element `T = π x`
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  have hQ_cl : q Q ∈ closure (q '' ((S : Set (H →L[ℂ] H)) ∩ selfAdjoint (H →L[ℂ] H))) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint]
    exact ⟨Q, ⟨hQ_cc, hQ_sa⟩, rfl⟩
  rw [mem_closure_iff_nhds_basis
    ((PointwiseConvergenceCLM.hasBasis_nhds_zero_of_basis
      (σ := RingHom.id ℂ) (E := H) Metric.nhds_basis_ball).nhds_of_zero (q Q))] at hQ_cl
  classical
  let V : Set H := insert ξ (F.image (fun a ↦ π (b a) ξ) : Set H)
  have hV_fin : V.Finite := (Finset.finite_toSet _).insert ξ
  obtain ⟨_, ⟨T, ⟨hTS, hT_sa⟩, rfl⟩, hT_near⟩ := hQ_cl ⟨V, η⟩ ⟨hV_fin, hη_pos⟩
  obtain ⟨x₀, hx₀⟩ := hTS
  have hx₀' : π x₀ = T := hx₀
  let x : A := (2⁻¹ : ℂ) • (x₀ + star x₀)
  have hx_sa : IsSelfAdjoint x := by
    change star x = x
    simp only [x, star_smul, star_add, star_star, add_comm]
    congr 1; norm_num
  have hπx : π x = T := by
    dsimp only [x]
    rw [map_smul, map_add, map_star, hx₀', hT_sa.star_eq, ← two_smul ℂ T, smul_smul]
    norm_num
  have hπx_ξ : ‖π x ξ‖ < η := by
    have hv := hT_near ξ (Set.mem_insert ξ _)
    rw [Metric.mem_ball, dist_zero_right] at hv
    change ‖T ξ - Q ξ‖ < η at hv
    simpa [hπx, hQ_ξ] using hv
  have hπx_b (a : A) (ha : a ∈ F) : ‖(1 - π x) (π (b a) ξ)‖ < η := by
    have hv := hT_near (π (b a) ξ) (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
    rw [Metric.mem_ball, dist_zero_right] at hv
    change ‖T (π (b a) ξ) - Q (π (b a) ξ)‖ < η at hv
    rw [hQ_b a, ← hπx, norm_sub_rev] at hv
    simpa only [sub_apply, one_apply_eq_self] using hv
  -- Construct `c = ∑_{a ∈ F} (y_a^* y_a + z_a z_a^*) ≥ 0`
  let y : A → A := fun a ↦ (1 - x) * b a
  let z : A → A := fun a ↦ x * b a
  let c : A := ∑ a ∈ F, (star (y a) * y a + z a * star (z a))
  have hc_nn : 0 ≤ c :=
    Finset.sum_nonneg fun a _ ↦ add_nonneg (star_mul_self_nonneg _) (mul_star_self_nonneg _)
  have hc_sa : IsSelfAdjoint c := hc_nn.isSelfAdjoint
  have hωc_lt : (ω c).re < δ / 2 := by
    have hre_sum : (ω c).re = ∑ a ∈ F, ((ω (star (y a) * y a)).re + (ω (z a * star (z a))).re) := by
      simp only [ω, c, map_sum, map_add, FunLike.coe_sum, Finset.sum_apply,
        add_apply, inner_sum, inner_add_right, Complex.re_sum, Complex.add_re]
    rw [hre_sum]
    have hterm : ∀ a ∈ F,
        (ω (star (y a) * y a)).re + (ω (z a * star (z a))).re ≤ (1 + ‖b a‖ ^ 2) * η ^ 2 := by
      intro a ha
      have hy_re : (ω (star (y a) * y a)).re ≤ η ^ 2 := by
        rw [vectorState_star_mul_self_re]
        have hpy : π (y a) ξ = (1 - π x) (π (b a) ξ) := by
          simp [y, map_mul, map_sub, map_one]
        rw [hpy]
        exact pow_le_pow_left₀ (norm_nonneg _) (hπx_b a ha).le 2
      have hz_re : (ω (z a * star (z a))).re ≤ ‖b a‖ ^ 2 * η ^ 2 := by
        have hrew : z a * star (z a) = star (star (z a)) * star (z a) := by rw [star_star]
        rw [hrew, vectorState_star_mul_self_re]
        have hsz : star (z a) = star (b a) * x := by
          simp [z, star_mul, hx_sa.star_eq]
        rw [hsz, map_mul, mul_apply_eq_comp]
        have hnorm : ‖π (star (b a)) (π x ξ)‖ ≤ ‖b a‖ * η := by
          calc ‖π (star (b a)) (π x ξ)‖
              ≤ ‖π (star (b a))‖ * ‖π x ξ‖ := (π (star (b a))).le_opNorm _
            _ ≤ ‖star (b a)‖ * η :=
                mul_le_mul (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _)
                  hπx_ξ.le (norm_nonneg _) (norm_nonneg _)
            _ = ‖b a‖ * η := by rw [norm_star]
        calc ‖π (star (b a)) (π x ξ)‖ ^ 2
            ≤ (‖b a‖ * η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = ‖b a‖ ^ 2 * η ^ 2 := by ring
      linarith
    have hsum_le : ∑ a ∈ F, ((ω (star (y a) * y a)).re + (ω (z a * star (z a))).re) ≤
        (∑ a ∈ F, (1 + ‖b a‖ ^ 2)) * η ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hstrict : (∑ a ∈ F, (1 + ‖b a‖ ^ 2)) * η ^ 2 < M * η ^ 2 :=
      mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (pow_pos hη_pos 2)
    have hM_eta : M * η ^ 2 = δ / 2 := by rw [hη_sq]; field_simp [hM_pos.ne']
    linarith
  -- Construct `h₀ = cfc (fun t ↦ max 0 (1 - t / δ)) c`
  let f : ℝ → ℝ := fun t ↦ max 0 (1 - t / δ)
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub (continuous_id.div_const δ))
  let h₀ : A := cfc f c
  have hh₀_nn : 0 ≤ h₀ := cfc_nonneg fun t _ ↦ le_max_left _ _
  have hh₀_sa : IsSelfAdjoint h₀ := hh₀_nn.isSelfAdjoint
  have hh₀_norm_le : ‖h₀‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hc_nn ht
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [div_nonneg ht0 hδ_pos.le])
  have h1_sub_h₀ : 1 - h₀ ≤ δ⁻¹ • c := by
    have h1eq : (1 : A) - h₀ = cfc (fun t : ℝ ↦ 1 - f t) c := by
      rw [← cfc_const_one ℝ c, ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) f c continuousOn_const
        hf_cont.continuousOn]
    have h2eq : δ⁻¹ • c = cfc (fun t : ℝ ↦ δ⁻¹ * t) c := by
      rw [cfc_const_mul δ⁻¹ (fun t : ℝ ↦ t) c continuousOn_id, cfc_id' ℝ c hc_sa]
    rw [h1eq, h2eq]
    refine cfc_mono (fun t _ ↦ ?_) (continuousOn_const.sub hf_cont.continuousOn)
      (continuousOn_const.mul continuousOn_id)
    have hle : 1 - t / δ ≤ f t := le_max_right _ _
    have : t / δ = δ⁻¹ * t := by ring
    linarith
  have hh₀_norm_gt : 1 / 2 < ‖h₀‖ := by
    have hmono := vectorState_re_mono π ξ h1_sub_h₀
    have h1_re : (ω (1 - h₀)).re = 1 - (ω h₀).re := by
      simp only [ω, map_sub, map_one, sub_apply, one_apply_eq_self,
        inner_sub_right, Complex.sub_re]
      have : (⟪ξ, ξ⟫_ℂ).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; norm_num
      linarith
    have h2_re : (ω (δ⁻¹ • c)).re = δ⁻¹ * (ω c).re := by
      have : π (δ⁻¹ • c) = ((δ⁻¹ : ℝ) : ℂ) • π c := by
        rw [← Complex.coe_smul, map_smul]
      simp only [ω, this, smul_apply, inner_smul_right,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1_re, h2_re] at hmono
    have hδc : δ⁻¹ * (ω c).re < 1 / 2 := by
      have := mul_lt_mul_of_pos_left hωc_lt (inv_pos.mpr hδ_pos)
      have hcalc : δ⁻¹ * (δ / 2) = 1 / 2 := by field_simp [hδ_pos.ne']
      linarith
    have hre_le : (ω h₀).re ≤ ‖h₀‖ :=
      (Complex.re_le_norm (ω h₀)).trans (hω_le h₀)
    linarith
  have hh₀_c_h₀ : ‖h₀ * c * h₀‖ ≤ δ := by
    have heq : h₀ * c * h₀ = cfc (fun t : ℝ ↦ f t * t * f t) c := by
      dsimp only [h₀]
      nth_rw 2 [← cfc_id' ℝ c hc_nn.isSelfAdjoint]
      rw [← cfc_mul f (fun t : ℝ ↦ t) c hf_cont.continuousOn continuousOn_id,
        ← cfc_mul (fun t : ℝ ↦ f t * t) f c (hf_cont.continuousOn.mul continuousOn_id)
          hf_cont.continuousOn]
    rw [heq]
    refine norm_cfc_le hδ_pos.le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hc_nn ht
    have hft0 : 0 ≤ f t := le_max_left _ _
    have hft1 : f t ≤ 1 := max_le zero_le_one (by linarith [div_nonneg ht0 hδ_pos.le])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases htd : t ≤ δ
    · calc f t * t * f t = (f t * f t) * t := by ring
        _ ≤ 1 * δ := mul_le_mul (by nlinarith) htd ht0 zero_le_one
        _ = δ := one_mul δ
    · push Not at htd
      have hft_zero : f t = 0 := max_eq_left (by
        have : 1 < t / δ := (one_lt_div hδ_pos).mpr htd
        linarith)
      rw [hft_zero]; linarith
  -- Normalize `h = ‖h₀‖⁻¹ • h₀`
  let h : A := ‖h₀‖⁻¹ • h₀
  have hh₀_pos : 0 < ‖h₀‖ := by linarith
  refine ⟨h, smul_nonneg (inv_nonneg.mpr hh₀_pos.le) hh₀_nn, ?_, fun a ha ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hh₀_pos.le),
      inv_mul_cancel₀ hh₀_pos.ne']
  · have hy_le_c : star (y a) * y a ≤ c := by
      have h1 : star (y a) * y a ≤ star (y a) * y a + z a * star (z a) :=
        le_add_of_nonneg_right (mul_star_self_nonneg _)
      exact h1.trans (Finset.single_le_sum
        (fun a' _ ↦ add_nonneg (star_mul_self_nonneg _) (mul_star_self_nonneg _)) ha)
    have hz_le_c : z a * star (z a) ≤ c := by
      have h1 : z a * star (z a) ≤ star (y a) * y a + z a * star (z a) :=
        le_add_of_nonneg_left (star_mul_self_nonneg _)
      exact h1.trans (Finset.single_le_sum
        (fun a' _ ↦ add_nonneg (star_mul_self_nonneg _) (mul_star_self_nonneg _)) ha)
    have hyh_le : ‖y a * h₀‖ ≤ Real.sqrt δ := by
      have hsq : ‖y a * h₀‖ ^ 2 ≤ δ := by
        have hcs : ‖y a * h₀‖ ^ 2 = ‖h₀ * (star (y a) * y a) * h₀‖ := by
          rw [sq, ← CStarRing.norm_star_mul_self, star_mul, hh₀_sa.star_eq]
          congr 1; simp only [mul_assoc]
        rw [hcs]
        have h0 : 0 ≤ h₀ * (star (y a) * y a) * h₀ := by
          simpa only [hh₀_sa.star_eq] using
            star_left_conjugate_nonneg (star_mul_self_nonneg (y a)) h₀
        have hle : h₀ * (star (y a) * y a) * h₀ ≤ h₀ * c * h₀ := by
          simpa only [hh₀_sa.star_eq] using star_mul_le_star_mul_of_le (c := h₀) hy_le_c
        exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h0).trans hh₀_c_h₀
      calc ‖y a * h₀‖ = Real.sqrt (‖y a * h₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt hsq
    have hhz_le : ‖h₀ * z a‖ ≤ Real.sqrt δ := by
      have hsq : ‖h₀ * z a‖ ^ 2 ≤ δ := by
        have hcs : ‖h₀ * z a‖ ^ 2 = ‖h₀ * (z a * star (z a)) * h₀‖ := by
          rw [sq, ← norm_star (h₀ * z a), ← CStarRing.norm_star_mul_self, star_star,
            star_mul, hh₀_sa.star_eq]
          congr 1; simp only [mul_assoc]
        rw [hcs]
        have h0 : 0 ≤ h₀ * (z a * star (z a)) * h₀ := by
          simpa only [hh₀_sa.star_eq] using
            star_left_conjugate_nonneg (mul_star_self_nonneg (z a)) h₀
        have hle : h₀ * (z a * star (z a)) * h₀ ≤ h₀ * c * h₀ := by
          simpa only [hh₀_sa.star_eq] using star_mul_le_star_mul_of_le (c := h₀) hz_le_c
        exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h0).trans hh₀_c_h₀
      calc ‖h₀ * z a‖ = Real.sqrt (‖h₀ * z a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt hsq
    have hbh_le : ‖h₀ * b a * h₀‖ ≤ 2 * Real.sqrt δ := by
      have hsplit : h₀ * b a * h₀ = h₀ * (y a * h₀) + (h₀ * z a) * h₀ := by
        have hba : b a = y a + z a := by
          simp only [y, z, sub_mul, one_mul, sub_add_cancel]
        rw [hba, mul_add, add_mul, mul_assoc]
      rw [hsplit]
      calc ‖h₀ * (y a * h₀) + (h₀ * z a) * h₀‖
          ≤ ‖h₀ * (y a * h₀)‖ + ‖(h₀ * z a) * h₀‖ := norm_add_le _ _
        _ ≤ ‖h₀‖ * ‖y a * h₀‖ + ‖h₀ * z a‖ * ‖h₀‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ 1 * Real.sqrt δ + Real.sqrt δ * 1 :=
            add_le_add
              (mul_le_mul hh₀_norm_le hyh_le (norm_nonneg _) zero_le_one)
              (mul_le_mul hhz_le hh₀_norm_le (norm_nonneg _) (Real.sqrt_nonneg _))
        _ = 2 * Real.sqrt δ := by ring
    have hrew : h * a * h - ω a • (h * h) = (‖h₀‖⁻¹ ^ 2 : ℝ) • (h₀ * b a * h₀) := by
      have h1 : h * a * h - ω a • (h * h) = h * b a * h := by
        simp only [b, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
      rw [h1]
      simp only [h, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hinv_lt : ‖h₀‖⁻¹ < 2 := by
      rw [inv_lt_comm₀ hh₀_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hinv_sq_lt : ‖h₀‖⁻¹ ^ 2 < 4 := by nlinarith [inv_nonneg.mpr hh₀_pos.le]
    calc ‖h₀‖⁻¹ ^ 2 * ‖h₀ * b a * h₀‖
        ≤ ‖h₀‖⁻¹ ^ 2 * (2 * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left hbh_le (sq_nonneg _)
      _ ≤ 4 * (2 * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_right hinv_sq_lt.le (by positivity)
      _ = 8 * Real.sqrt δ := by ring
      _ < ε := by rw [hsqrt_δ]; linarith

end IrreducibleExcision

section GlimmAndExcision

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma norm_calkinMk_comp_eq (hS : IsSimpleCStarAlgebra A) (hinf : ¬ FiniteDimensional ℂ A)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : π.IsIrreducible) (a : A) :
    ‖ContinuousLinearMap.calkinMk ℂ H (π a)‖ = ‖a‖ := by
  have hntH : Nontrivial H :=
    (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange.mp
      (StarAlgHom.isIrreducible_iff.mp hπ)).1
  have hkerπ : TwoSidedIdeal.ker π.toNonUnitalStarAlgHom = ⊥ := by
    have hcl : IsClosed (TwoSidedIdeal.ker π.toNonUnitalStarAlgHom : Set A) :=
      NonUnitalStarAlgHom.isClosed_ker _
    refine (hS.2 _ hcl).resolve_right fun htop ↦ ?_
    have h1 : (1 : A) ∈ TwoSidedIdeal.ker π.toNonUnitalStarAlgHom := by rw [htop]; trivial
    rw [TwoSidedIdeal.mem_ker] at h1
    change π 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  have hπ_inj : Function.Injective π := fun x y hxy ↦ by
    have hmem : x - y ∈ TwoSidedIdeal.ker π.toNonUnitalStarAlgHom := by
      rw [TwoSidedIdeal.mem_ker]; change π (x - y) = 0; rw [map_sub, hxy, sub_self]
    rw [hkerπ, TwoSidedIdeal.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hinfH : ¬ FiniteDimensional ℂ H := fun hfd ↦
    hinf (FiniteDimensional.of_injective π.toLinearMap hπ_inj)
  let ψ : A →⋆ₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ H :=
    (ContinuousLinearMap.calkinStarAlgHom H).comp π
  have hkerψ : TwoSidedIdeal.ker ψ.toNonUnitalStarAlgHom = ⊥ := by
    have hcl : IsClosed (TwoSidedIdeal.ker ψ.toNonUnitalStarAlgHom : Set A) :=
      NonUnitalStarAlgHom.isClosed_ker _
    refine (hS.2 _ hcl).resolve_right fun htop ↦ ?_
    have h1 : (1 : A) ∈ TwoSidedIdeal.ker ψ.toNonUnitalStarAlgHom := by rw [htop]; trivial
    rw [TwoSidedIdeal.mem_ker] at h1
    change ContinuousLinearMap.calkinStarAlgHom H (π 1) = 0 at h1
    rw [ContinuousLinearMap.calkinStarAlgHom_apply, map_one,
      ContinuousLinearMap.calkinMk_eq_zero_iff,
      ← ContinuousLinearMap.mem_compactTwoSidedIdeal_iff,
      ContinuousLinearMap.one_mem_compactTwoSidedIdeal_iff] at h1
    exact hinfH h1
  have hψ_inj : Function.Injective ψ.toNonUnitalStarAlgHom := fun x y hxy ↦ by
    have hmem : x - y ∈ TwoSidedIdeal.ker ψ.toNonUnitalStarAlgHom := by
      rw [TwoSidedIdeal.mem_ker, map_sub, hxy, sub_self]
    rw [hkerψ, TwoSidedIdeal.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hnorm := NonUnitalStarAlgHom.norm_map ψ.toNonUnitalStarAlgHom hψ_inj a
  simpa only [ψ, StarAlgHom.coe_toNonUnitalStarAlgHom, StarAlgHom.comp_apply,
    ContinuousLinearMap.calkinStarAlgHom_apply] using hnorm

private lemma starProjection_mem_compactTwoSidedIdeal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Submodule ℂ H) [FiniteDimensional ℂ K] [K.HasOrthogonalProjection] :
    K.starProjection ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H := by
  have hfr : (K.starProjection : H →ₗ[ℂ] H).HasFiniteRange := by
    have hle : LinearMap.range (K.starProjection : H →ₗ[ℂ] H) ≤ K := by
      rintro _ ⟨v, rfl⟩
      exact K.starProjection_apply_mem v
    have hfin : FiniteDimensional ℂ (LinearMap.range (K.starProjection : H →ₗ[ℂ] H)) :=
      Submodule.finiteDimensional_of_le hle
    exact Module.Finite.iff_fg.mp hfin
  rw [← SetLike.mem_coe, ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange]
  exact subset_closure hfr

/-- For a faithful irreducible representation `π` of a simple infinite-dimensional unital
$C^*$-algebra `A`, every pure state `ω` can be approximated arbitrarily closely on any finite set
`F` by a unit vector `η` orthogonal to any prescribed finite-dimensional subspace `K`. -/
theorem exists_ortho_vector_approx_pure_state (hS : IsSimpleCStarAlgebra A)
    (hinf : ¬ FiniteDimensional ℂ A)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : π.IsIrreducible)
    (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    {ω : WeakDual ℂ A} (hω : ω ∈ Set.extremePoints ℝ (TauCeti.stateSpace A))
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : H, η ∈ Kᗮ ∧ ‖η‖ = 1 ∧ ∀ a ∈ F, ‖⟪η, π a η⟫_ℂ - ω a‖ < ε := by
  have _ : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  have hω_state : ω ∈ TauCeti.stateSpace A := hω.1
  let ωp : A →ₚ[ℂ] ℂ := TauCeti.stateToPositiveLinearMap ω hω_state
  have hωp1 : ωp 1 = 1 := TauCeti.map_one_of_mem_stateSpace hω_state
  have hωp_irr : ωp.gnsStarAlgHom.IsIrreducible :=
    (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hω_state).mp hω
  obtain ⟨h, hh_nn, hh_norm, hh_exc⟩ :=
    irreducible_vector_state_excision ωp.gnsStarAlgHom hωp_irr (ωp.norm_gnsVector hωp1) F
      (half_pos hε)
  have hh_exc' (a : A) (ha : a ∈ F) : ‖h * a * h - ω a • (h * h)‖ < ε / 2 := by
    have hval : ⟪ωp.gnsVector, ωp.gnsStarAlgHom a ωp.gnsVector⟫_ℂ = ω a := by
      change ⟪ωp.gnsVector, ωp.gnsStarAlgHom a ωp.gnsVector⟫_ℂ = ωp a
      simp [PositiveLinearMap.gnsStarAlgHom]
    simpa only [hval] using hh_exc a ha
  -- Pick small `δ ∈ (0, 1/2)` so all approximation errors stay below `ε / 2`
  let M : ℝ := (∑ a ∈ F, ‖a‖) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ a ∈ F, ‖a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hnorm_le_M {a : A} (ha : a ∈ F) : ‖a‖ ≤ M := by
    have h1 : ‖a‖ ≤ ∑ x ∈ F, ‖x‖ :=
      Finset.single_le_sum (f := fun x : A ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) ha
    dsimp [M]; linarith
  let δ : ℝ := min (1 / 4) ((ε / (16 * M)) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_sq : δ ≤ (ε / (16 * M)) ^ 2 := min_le_right _ _
  have hsqrt_δ : Real.sqrt δ ≤ ε / (16 * M) :=
    (Real.sqrt_le_sqrt hδ_le_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
    have h1 : δ ≤ 1 := hδ_lt.le
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ_pos.le).symm
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt h2
  -- Show `‖Q * π h * Q‖ ≥ 1` using Calkin isometry
  let P : H →L[ℂ] H := K.starProjection
  let Q : H →L[ℂ] H := Kᗮ.starProjection
  have hQ_eq : Q = 1 - P := Submodule.starProjection_orthogonal' K
  have hcalkP : ContinuousLinearMap.calkinMk ℂ H P = 0 := by
    rw [ContinuousLinearMap.calkinMk_eq_zero_iff,
      ← ContinuousLinearMap.mem_compactTwoSidedIdeal_iff]
    exact starProjection_mem_compactTwoSidedIdeal K
  have hcalkQ : ContinuousLinearMap.calkinMk ℂ H Q = 1 := by
    rw [hQ_eq, map_sub, map_one, hcalkP, sub_zero]
  have hQ_norm_ge : 1 ≤ ‖Q * π h * Q‖ := by
    have h1 : ‖ContinuousLinearMap.calkinMk ℂ H (Q * π h * Q)‖ = 1 := by
      rw [map_mul, map_mul, hcalkQ, one_mul, mul_one, norm_calkinMk_comp_eq hS hinf π hπ h, hh_norm]
    rw [← h1, ← ContinuousLinearMap.calkinStarAlgHom_apply]
    exact NonUnitalStarAlgHom.norm_apply_le
      (ContinuousLinearMap.calkinStarAlgHom H).toNonUnitalStarAlgHom (Q * π h * Q)
  -- Extract unit vector `v ∈ Kᗮ` with `‖Q (π h v)‖ > 1 - δ`
  have hex_u : ∃ u : H, (1 - δ) * ‖u‖ < ‖(Q * π h * Q) u‖ := by
    by_contra h_all; push Not at h_all
    have hle : ‖Q * π h * Q‖ ≤ 1 - δ :=
      ContinuousLinearMap.opNorm_le_bound _ (by linarith) h_all
    linarith
  obtain ⟨u, hu⟩ := hex_u
  have hQu_ne : Q u ≠ 0 := fun h0 ↦ by
    have hzero : (Q * π h * Q) u = 0 := by
      simp [mul_apply_eq_comp, h0]
    rw [hzero, norm_zero] at hu
    have : 0 ≤ (1 - δ) * ‖u‖ := mul_nonneg (by linarith) (norm_nonneg _)
    linarith
  have hQu_pos : 0 < ‖Q u‖ := norm_pos_iff.mpr hQu_ne
  let v : H := ‖Q u‖⁻¹ • Q u
  have hv_mem : v ∈ Kᗮ := Submodule.smul_mem _ _ (Kᗮ.starProjection_apply_mem u)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hQu_pos.le),
      inv_mul_cancel₀ hQu_pos.ne']
  have hQu_le_u : ‖Q u‖ ≤ ‖u‖ := Kᗮ.norm_starProjection_apply_le u
  have hQv_gt : 1 - δ < ‖Q (π h v)‖ := by
    have hcalc : Q (π h v) = ‖Q u‖⁻¹ • (Q * π h * Q) u := by
      change Q (π h (‖Q u‖⁻¹ • Q u)) = ‖Q u‖⁻¹ • Q (π h (Q u))
      rw [← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul]
    rw [hcalc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hQu_pos.le)]
    have h1 : 1 - δ ≤ ‖Q u‖⁻¹ * ((1 - δ) * ‖u‖) := by
      rw [← mul_assoc, mul_comm ‖Q u‖⁻¹ (1 - δ), mul_assoc]
      have hge1 : 1 ≤ ‖Q u‖⁻¹ * ‖u‖ := by
        rw [inv_mul_eq_div, one_le_div hQu_pos]; exact hQu_le_u
      nlinarith
    have h2 : ‖Q u‖⁻¹ * ((1 - δ) * ‖u‖) < ‖Q u‖⁻¹ * ‖(Q * π h * Q) u‖ :=
      mul_lt_mul_of_pos_left hu (inv_pos.mpr hQu_pos)
    linarith
  let w : H := Q (π h v)
  have hw_pos : 0 < ‖w‖ := by linarith
  have hπhv_le : ‖π h v‖ ≤ 1 := by
    calc ‖π h v‖ ≤ ‖π h‖ * ‖v‖ := (π h).le_opNorm v
      _ = ‖π h‖ := by rw [hv_norm, mul_one]
      _ ≤ ‖h‖ := NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom h
      _ = 1 := hh_norm
  have hw_le_πhv : ‖w‖ ≤ ‖π h v‖ := Kᗮ.norm_starProjection_apply_le (π h v)
  have hw_le_one : ‖w‖ ≤ 1 := hw_le_πhv.trans hπhv_le
  let η : H := ‖w‖⁻¹ • w
  refine ⟨η, Submodule.smul_mem _ _ (Kᗮ.starProjection_apply_mem _), ?_, fun a ha ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  · have hη_norm : ‖η‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_cancel₀ hw_pos.ne']
    -- Bound `‖η - π h v‖ ≤ δ + √(2 δ)`
    have hη_sub_w : ‖η - w‖ ≤ δ := by
      have hrew : η - w = (‖w‖⁻¹ - 1 : ℝ) • w := by
        simp only [η, sub_smul, one_smul]
      rw [hrew, norm_smul, Real.norm_eq_abs]
      have hge0 : 0 ≤ ‖w‖⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hw_pos |>.mpr hw_le_one)
      rw [abs_of_nonneg hge0, sub_mul, inv_mul_cancel₀ hw_pos.ne', one_mul]
      linarith
    have hw_sub_πhv : ‖w - π h v‖ ≤ Real.sqrt (2 * δ) := by
      have horth : ⟪w, π h v - w⟫_ℂ = 0 := by
        have h1 : π h v - w = P (π h v) := by
          simp [w, hQ_eq, sub_apply]
        rw [h1]
        exact (Submodule.mem_orthogonal' _ _).mp (Kᗮ.starProjection_apply_mem (π h v))
          (P (π h v)) (K.starProjection_apply_mem (π h v))
      have hpyth : ‖w‖ ^ 2 + ‖π h v - w‖ ^ 2 = ‖π h v‖ ^ 2 := by
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w (π h v - w) horth
        rw [add_sub_cancel] at h
        linarith
      have hsq_le : ‖w - π h v‖ ^ 2 ≤ 2 * δ := by
        rw [norm_sub_rev]
        have h1 : (1 - δ) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
        have h2 : ‖π h v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (π h v)]
        nlinarith
      calc ‖w - π h v‖ = Real.sqrt (‖w - π h v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt hsq_le
    have hη_sub_πhv : ‖η - π h v‖ ≤ δ + Real.sqrt (2 * δ) :=
      (norm_sub_le_norm_sub_add_norm_sub η w (π h v)).trans (add_le_add hη_sub_w hw_sub_πhv)
    -- Term 1: `‖⟪η, π a η⟫ - ⟪π h v, π a (π h v)⟫‖ ≤ 2 * ‖a‖ * ‖η - π h v‖`
    have hterm1 : ‖⟪η, π a η⟫_ℂ - ⟪π h v, π a (π h v)⟫_ℂ‖ ≤ 2 * ‖a‖ * ‖η - π h v‖ := by
      have hid : ⟪η, π a η⟫_ℂ - ⟪π h v, π a (π h v)⟫_ℂ =
          ⟪η - π h v, π a η⟫_ℂ + ⟪π h v, π a (η - π h v)⟫_ℂ := by
        rw [inner_sub_left, map_sub, inner_sub_right]; ring
      rw [hid]
      have hπa_le : ‖π a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a
      have ha1 : ‖⟪η - π h v, π a η⟫_ℂ‖ ≤ ‖a‖ * ‖η - π h v‖ := by
        calc ‖⟪η - π h v, π a η⟫_ℂ‖
            ≤ ‖η - π h v‖ * ‖π a η‖ := norm_inner_le_norm _ _
          _ ≤ ‖η - π h v‖ * (‖π a‖ * ‖η‖) :=
              mul_le_mul_of_nonneg_left ((π a).le_opNorm η) (norm_nonneg _)
          _ = ‖π a‖ * ‖η - π h v‖ := by rw [hη_norm, mul_one, mul_comm]
          _ ≤ ‖a‖ * ‖η - π h v‖ := mul_le_mul_of_nonneg_right hπa_le (norm_nonneg _)
      have ha2 : ‖⟪π h v, π a (η - π h v)⟫_ℂ‖ ≤ ‖a‖ * ‖η - π h v‖ := by
        calc ‖⟪π h v, π a (η - π h v)⟫_ℂ‖
            ≤ ‖π h v‖ * ‖π a (η - π h v)‖ := norm_inner_le_norm _ _
          _ ≤ 1 * (‖π a‖ * ‖η - π h v‖) :=
              mul_le_mul hπhv_le ((π a).le_opNorm _) (norm_nonneg _) zero_le_one
          _ ≤ ‖a‖ * ‖η - π h v‖ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right hπa_le (norm_nonneg _)
      exact (norm_add_le _ _).trans (by linarith)
    -- Term 2: `⟪π h v, π a (π h v)⟫ = ⟪v, π (h * a * h) v⟫`
    have hinner_hah : ⟪π h v, π a (π h v)⟫_ℂ = ⟪v, π (h * a * h) v⟫_ℂ := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, hh_nn.isSelfAdjoint.star_eq]
    have hinner_hh : ⟪v, π (h * h) v⟫_ℂ = ((‖π h v‖ ^ 2 : ℝ) : ℂ) := by
      calc ⟪v, π (h * h) v⟫_ℂ
          = ⟪v, π (star h) (π h v)⟫_ℂ := by
            rw [hh_nn.isSelfAdjoint.star_eq, map_mul, mul_apply_eq_comp]
        _ = ⟪π h v, π h v⟫_ℂ := by
            rw [map_star, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
        _ = ((‖π h v‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]
            simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    have hterm2 : ‖⟪v, π (h * a * h) v⟫_ℂ - ω a‖ < ε / 2 + 2 * ‖a‖ * δ := by
      have hid : ⟪v, π (h * a * h) v⟫_ℂ - ω a =
          ⟪v, π (h * a * h - ω a • (h * h)) v⟫_ℂ + ω a * (⟪v, π (h * h) v⟫_ℂ - 1) := by
        have hsub : π (h * a * h - ω a • (h * h)) = π (h * a * h) - ω a • π (h * h) := by
          rw [map_sub, map_smul]
        rw [hsub, sub_apply, smul_apply, inner_sub_right, inner_smul_right]
        ring
      rw [hid]
      have hp1 : ‖⟪v, π (h * a * h - ω a • (h * h)) v⟫_ℂ‖ < ε / 2 := by
        calc ‖⟪v, π (h * a * h - ω a • (h * h)) v⟫_ℂ‖
            ≤ ‖v‖ * ‖π (h * a * h - ω a • (h * h)) v‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖π (h * a * h - ω a • (h * h))‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left ((π _).le_opNorm v) (norm_nonneg v)
          _ = ‖π (h * a * h - ω a • (h * h))‖ := by rw [hv_norm, mul_one, one_mul]
          _ ≤ ‖h * a * h - ω a • (h * h)‖ :=
              NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _
          _ < ε / 2 := hh_exc' a ha
      have hp2 : ‖ω a * (⟪v, π (h * h) v⟫_ℂ - 1)‖ ≤ 2 * ‖a‖ * δ := by
        rw [norm_mul, hinner_hh]
        have hωa : ‖ω a‖ ≤ ‖a‖ := TauCeti.norm_apply_le_of_mem_stateSpace hω_state a
        have hsub : ‖((‖π h v‖ ^ 2 : ℝ) : ℂ) - 1‖ ≤ 2 * δ := by
          have : ((‖π h v‖ ^ 2 : ℝ) : ℂ) - 1 = (((‖π h v‖ ^ 2 - 1 : ℝ) : ℂ)) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith), neg_sub]
          have h1 : 1 - δ < ‖π h v‖ := lt_of_lt_of_le hQv_gt hw_le_πhv
          nlinarith
        calc ‖ω a‖ * ‖((‖π h v‖ ^ 2 : ℝ) : ℂ) - 1‖
            ≤ ‖a‖ * (2 * δ) := mul_le_mul hωa hsub (norm_nonneg _) (norm_nonneg _)
          _ = 2 * ‖a‖ * δ := by ring
      exact (norm_add_le _ _).trans_lt (by linarith)
    -- Combine Term 1 and Term 2
    have hsqrt2 : Real.sqrt (2 * δ) ≤ 2 * Real.sqrt δ := by
      rw [Real.sqrt_mul zero_le_two]
      have h2 : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have herr : 2 * ‖a‖ * ‖η - π h v‖ + 2 * ‖a‖ * δ ≤ ε / 2 := by
      have haM : ‖a‖ ≤ M := hnorm_le_M ha
      have h1 : ‖η - π h v‖ ≤ 3 * Real.sqrt δ := by linarith
      have h2 : 2 * ‖a‖ * ‖η - π h v‖ + 2 * ‖a‖ * δ ≤ 8 * M * Real.sqrt δ := by
        have h2a : 2 * ‖a‖ * ‖η - π h v‖ ≤ 2 * M * (3 * Real.sqrt δ) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
        have h2b : 2 * ‖a‖ * δ ≤ 2 * M * Real.sqrt δ :=
          mul_le_mul (by linarith) hδ_le_sqrt hδ_pos.le (by positivity)
        linarith
      have h3 : 8 * M * Real.sqrt δ ≤ ε / 2 := by
        have := mul_le_mul_of_nonneg_left hsqrt_δ (show (0 : ℝ) ≤ 8 * M by positivity)
        have hcalc : 8 * M * (ε / (16 * M)) = ε / 2 := by field_simp [hM_pos.ne']; ring
        linarith
      linarith
    have htri : ‖⟪η, π a η⟫_ℂ - ω a‖ ≤
        ‖⟪η, π a η⟫_ℂ - ⟪π h v, π a (π h v)⟫_ℂ‖ + ‖⟪v, π (h * a * h) v⟫_ℂ - ω a‖ := by
      rw [← hinner_hah]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith

private lemma exists_ortho_family_approx_pure_states (hS : IsSimpleCStarAlgebra A)
    (hinf : ¬ FiniteDimensional ℂ A)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : π.IsIrreducible)
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∀ (N : ℕ) (ω : Fin N → WeakDual ℂ A),
      (∀ i, ω i ∈ Set.extremePoints ℝ (TauCeti.stateSpace A)) →
      ∃ η : Fin N → H,
        (∀ i, ‖η i‖ = 1) ∧
        (∀ i j, i ≠ j → ⟪η i, η j⟫_ℂ = 0) ∧
        (∀ i j, i ≠ j → ∀ a ∈ F, ⟪η i, π a (η j)⟫_ℂ = 0) ∧
        (∀ i, ∀ a ∈ F, ‖⟪η i, π a (η i)⟫_ℂ - ω i a‖ < ε) := by
  intro N
  induction N with
  | zero =>
    intro ω _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro ω hω
    obtain ⟨η', hη'_norm, hη'_orth, hη'_cross, hη'_approx⟩ :=
      ih (fun i ↦ ω i.castSucc) (fun i ↦ hω i.castSucc)
    -- Build finite-dimensional subspace `K` spanned by `η' j`, `π a (η' j)`, `π (star a) (η' j)`
    classical
    let S₁ : Finset H := Finset.univ.image η'
    let S₂ : Finset H := (Finset.univ ×ˢ F).image fun p : Fin n × A ↦ π p.2 (η' p.1)
    let S₃ : Finset H := (Finset.univ ×ˢ F).image fun p : Fin n × A ↦ π (star p.2) (η' p.1)
    let K : Submodule ℂ H := Submodule.span ℂ ((S₁ ∪ S₂ ∪ S₃ : Finset H) : Set H)
    have _ : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
    obtain ⟨v, hvK, hv_norm, hv_approx⟩ := exists_ortho_vector_approx_pure_state hS hinf π hπ K
      (hω (Fin.last n)) F hε
    let η : Fin (n + 1) → H := Fin.snoc η' v
    have hv_orth_mem (x : H) (hx : x ∈ (S₁ ∪ S₂ ∪ S₃ : Finset H)) : ⟪x, v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal K v).mp hvK x (Submodule.subset_span (Finset.mem_coe.mpr hx))
    have hη_last : η (Fin.last n) = v := by simp [η]
    have hη_cast (j : Fin n) : η j.castSucc = η' j := by simp [η]
    refine ⟨η, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [hη_last]; exact hv_norm
      · rw [hη_cast]; exact hη'_norm j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
        rw [hη_last, hη_cast]
        have h0 : ⟪η' j', v⟫_ℂ = 0 := hv_orth_mem _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j'))))
        rw [← inner_conj_symm, h0, map_zero]
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' h ↦ ?_) j
        · rw [hη_cast, hη_last]
          exact hv_orth_mem _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i'))))
        · rw [hη_cast, hη_cast]
          exact hη'_orth i' j' (fun heq ↦ h (congrArg Fin.castSucc heq))
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ a ha ↦ ?_) j
        rw [hη_last, hη_cast]
        have h0 : ⟪π a (η' j'), v⟫_ℂ = 0 := hv_orth_mem _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(j', a), Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)))
        rw [← inner_conj_symm, h0, map_zero]
      · refine Fin.lastCases (fun _ a ha ↦ ?_) (fun j' h a ha ↦ ?_) j
        · rw [hη_cast, hη_last]
          have h0 : ⟪π (star a) (η' i'), v⟫_ℂ = 0 := hv_orth_mem _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i', a), Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩))
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star]
          exact h0
        · rw [hη_cast, hη_cast]
          exact hη'_cross i' j' (fun heq ↦ h (congrArg Fin.castSucc heq)) a ha
    · intro i a ha
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [hη_last]; exact hv_approx a ha
      · rw [hη_cast]; exact hη'_approx j a ha

/-- **Glimm's lemma**: for a faithful irreducible representation `π` of a simple
infinite-dimensional unital $C^*$-algebra `A`, every state `σ ∈ TauCeti.stateSpace A` is
approximated on any finite set `F` by a unit vector state `⟪ξ, π(·) ξ⟫_ℂ`. -/
theorem glimm_vector_approx_state (hS : IsSimpleCStarAlgebra A) (hinf : ¬ FiniteDimensional ℂ A)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : π.IsIrreducible)
    {σ : WeakDual ℂ A} (hσ : σ ∈ TauCeti.stateSpace A)
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ a ∈ F, ‖⟪ξ, π a ξ⟫_ℂ - σ a‖ < ε := by
  have hσ_cl : σ ∈ closure (convexHull ℝ (Set.extremePoints ℝ (TauCeti.stateSpace A))) := by
    rw [TauCeti.closure_convexHull_extremePoints_stateSpace]; exact hσ
  -- Open weak-* neighborhood around `σ`
  let U : Set (WeakDual ℂ A) := ⋂ a ∈ F, {φ : WeakDual ℂ A | ‖φ a - σ a‖ < ε / 2}
  have hU_open : IsOpen U := isOpen_biInter_finset fun a _ ↦
    isOpen_lt ((WeakDual.continuous_eval continuous_id a).sub continuous_const).norm
      continuous_const
  have hσU : σ ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, norm_zero]
    intro _ _; exact half_pos hε
  obtain ⟨τ, hτU, hτ_hull⟩ := mem_closure_iff.mp hσ_cl U hU_open hσU
  obtain ⟨ι, hfin, w, z, hw0, hw1, hz, hτ_eq⟩ := mem_convexHull_iff_exists_fintype.mp hτ_hull
  let _ := hfin
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let N : ℕ := Fintype.card ι
  let lam : Fin N → ℝ := fun i ↦ w (e.symm i)
  let ω : Fin N → WeakDual ℂ A := fun i ↦ z (e.symm i)
  have hlam0 (i : Fin N) : 0 ≤ lam i := hw0 (e.symm i)
  have hlam1 : ∑ i : Fin N, lam i = 1 := by
    simpa [lam] using Equiv.sum_comp e.symm w |>.trans hw1
  have hω_ext (i : Fin N) : ω i ∈ Set.extremePoints ℝ (TauCeti.stateSpace A) := hz (e.symm i)
  have hτ_val (a : A) : τ a = ∑ i : Fin N, ((lam i : ℝ) : ℂ) * ω i a := by
    rw [← hτ_eq]
    have hsum : ∀ s : Finset ι, (∑ x ∈ s, w x • z x) a = ∑ x ∈ s, ((w x : ℝ) : ℂ) * z x a := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simp; rfl
      | insert x s hxs ih =>
        rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
        change (w x • z x) a + (∑ y ∈ s, w y • z y) a = _
        rw [ih]
        congr 1
    rw [hsum Finset.univ]
    exact (Equiv.sum_comp e.symm (fun x ↦ ((w x : ℝ) : ℂ) * z x a)).symm
  obtain ⟨η, hη_norm, hη_orth, hη_cross, hη_approx⟩ :=
    exists_ortho_family_approx_pure_states hS hinf π hπ F (half_pos hε) N ω hω_ext
  let ξ : H := ∑ i : Fin N, ((Real.sqrt (lam i) : ℝ) : ℂ) • η i
  have hξ_norm : ‖ξ‖ = 1 := by
    have hsq : ‖ξ‖ ^ 2 = 1 := by
      have hinner : ⟪ξ, ξ⟫_ℂ = 1 := by
        dsimp only [ξ]
        rw [sum_inner]
        have hdiag : ∀ i : Fin N,
            ⟪((Real.sqrt (lam i) : ℝ) : ℂ) • η i,
              ∑ j : Fin N, ((Real.sqrt (lam j) : ℝ) : ℂ) • η j⟫_ℂ = ((lam i : ℝ) : ℂ) := fun i ↦ by
          rw [inner_smul_left, inner_sum]
          simp only [inner_smul_right, Complex.conj_ofReal]
          rw [Finset.sum_eq_single i]
          · rw [inner_self_eq_norm_sq_to_K, hη_norm i]
            have hmul : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
              Real.mul_self_sqrt (hlam0 i)
            norm_num; exact_mod_cast hmul
          · intro j _ hji; rw [hη_orth i j hji.symm, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp_rw [hdiag]
        exact_mod_cast hlam1
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ξ
      rw [hinner] at h1
      have h2 := congrArg Complex.re h1
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at h2
      exact h2.symm
    have h0 : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    nlinarith
  refine ⟨ξ, hξ_norm, fun a ha ↦ ?_⟩
  have hξ_val : ⟪ξ, π a ξ⟫_ℂ = ∑ i : Fin N, ((lam i : ℝ) : ℂ) * ⟪η i, π a (η i)⟫_ℂ := by
    dsimp only [ξ]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_sum]
    simp only [map_smul, inner_smul_right, Complex.conj_ofReal]
    rw [Finset.sum_eq_single i]
    · have hmul : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt (hlam0 i)
      rw [← mul_assoc]
      congr 1; exact_mod_cast hmul
    · intro j _ hji; rw [hη_cross i j hji.symm a ha, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h1 : ‖⟪ξ, π a ξ⟫_ℂ - τ a‖ < ε / 2 := by
    rw [hξ_val, hτ_val a, ← Finset.sum_sub_distrib]
    have hsum_le : ‖∑ i : Fin N,
        (((lam i : ℝ) : ℂ) * ⟪η i, π a (η i)⟫_ℂ - ((lam i : ℝ) : ℂ) * ω i a)‖ ≤
        ∑ i : Fin N, lam i * ‖⟪η i, π a (η i)⟫_ℂ - ω i a‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam0 i)]
    have hlt_sum : ∑ i : Fin N, lam i * ‖⟪η i, π a (η i)⟫_ℂ - ω i a‖ <
        ∑ i : Fin N, lam i * (ε / 2) := by
      have hpos_i : ∃ i : Fin N, 0 < lam i := by
        by_contra hall; push Not at hall
        have h0 : ∑ i : Fin N, lam i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hlam0 i)
        linarith
      obtain ⟨i₀, hi₀⟩ := hpos_i
      exact Finset.sum_lt_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_left (hη_approx i a ha).le (hlam0 i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hη_approx i₀ a ha) hi₀⟩
    have hrhs : ∑ i : Fin N, lam i * (ε / 2) = ε / 2 := by
      rw [← Finset.sum_mul, hlam1, one_mul]
    linarith
  have h2 : ‖τ a - σ a‖ < ε / 2 := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hτU
    exact hτU a ha
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)

/-- **State excision** on any unital simple infinite-dimensional $C^*$-algebra `A`: every state
`σ ∈ TauCeti.stateSpace A` is excised on any finite set `F` to accuracy `ε > 0` by a positive
norm-one element `h : A`. -/
theorem state_excision (hS : IsSimpleCStarAlgebra A) (hinf : ¬ FiniteDimensional ℂ A)
    {σ : WeakDual ℂ A} (hσ : σ ∈ TauCeti.stateSpace A)
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : A, 0 ≤ h ∧ ‖h‖ = 1 ∧ ∀ a ∈ F, ‖h * a * h - σ a • (h * h)‖ < ε := by
  have _ : Nontrivial A := hS.1
  obtain ⟨ω₀, hω₀⟩ := TauCeti.extremePoints_stateSpace_nonempty (A := A)
  let ω₀p : A →ₚ[ℂ] ℂ := TauCeti.stateToPositiveLinearMap ω₀ hω₀.1
  have hπ_irr : ω₀p.gnsStarAlgHom.IsIrreducible :=
    (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hω₀.1).mp hω₀
  obtain ⟨ξ, hξ_norm, hξ_approx⟩ :=
    glimm_vector_approx_state hS hinf ω₀p.gnsStarAlgHom hπ_irr hσ F (half_pos hε)
  obtain ⟨h, hh_nn, hh_norm, hh_exc⟩ :=
    irreducible_vector_state_excision ω₀p.gnsStarAlgHom hπ_irr hξ_norm F (half_pos hε)
  refine ⟨h, hh_nn, hh_norm, fun a ha ↦ ?_⟩
  have hhh_norm : ‖h * h‖ ≤ 1 := by
    calc ‖h * h‖ ≤ ‖h‖ * ‖h‖ := norm_mul_le h h
      _ = 1 := by rw [hh_norm, mul_one]
  have hid : h * a * h - σ a • (h * h) =
      (h * a * h - ⟪ξ, ω₀p.gnsStarAlgHom a ξ⟫_ℂ • (h * h)) +
      (⟪ξ, ω₀p.gnsStarAlgHom a ξ⟫_ℂ - σ a) • (h * h) := by
    rw [sub_smul]; abel
  rw [hid]
  have h1 := hh_exc a ha
  have h2 : ‖(⟪ξ, ω₀p.gnsStarAlgHom a ξ⟫_ℂ - σ a) • (h * h)‖ < ε / 2 := by
    rw [norm_smul]
    calc ‖⟪ξ, ω₀p.gnsStarAlgHom a ξ⟫_ℂ - σ a‖ * ‖h * h‖
        ≤ ‖⟪ξ, ω₀p.gnsStarAlgHom a ξ⟫_ℂ - σ a‖ * 1 :=
          mul_le_mul_of_nonneg_left hhh_norm (norm_nonneg _)
      _ = ‖⟪ξ, ω₀p.gnsStarAlgHom a ξ⟫_ℂ - σ a‖ := mul_one _
      _ < ε / 2 := hξ_approx a ha
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Exact isometry excision of states** on a unital purely infinite simple $C^*$-algebra `A`:
for every state `σ : A →ₚ[ℂ] ℂ` (`σ 1 = 1`), finite `F : Finset A`, and `ε > 0`, there is an
exact isometry `W : A` (`star W * W = 1`) such that `‖star W * a * W - σ a • 1‖ < ε` for all
`a ∈ F`. -/
theorem exists_isometry_excise_state (hpi : IsPurelyInfiniteSimple A)
    (σ : A →ₚ[ℂ] ℂ) (hσ1 : σ 1 = 1) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : A, star W * W = 1 ∧ ∀ a ∈ F, ‖star W * a * W - σ a • 1‖ < ε := by
  have _ : Nontrivial A := hpi.1.1
  have hinf : ¬ FiniteDimensional ℂ A := not_finiteDimensional_of_isPurelyInfiniteSimple hpi
  have hσ_mem : σ.toWeakDual ∈ TauCeti.stateSpace A :=
    TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun _ ha ↦ σ.map_nonneg ha, hσ1⟩
  obtain ⟨h, hh_nn, hh_norm, hh_exc⟩ :=
    state_excision hpi.1 hinf hσ_mem F (by positivity : (0 : ℝ) < ε / 4)
  have hh_sa : IsSelfAdjoint h := hh_nn.isSelfAdjoint
  have h1_spec : (1 : ℝ) ∈ spectrum ℝ h := by
    rw [← hh_norm]; exact CStarAlgebra.norm_mem_spectrum_of_nonneg h hh_nn
  -- Continuous functions `g(t) = max 0 (2t - 1)` and `r(t) = (max t (1/2))⁻¹`
  let g : ℝ → ℝ := fun t ↦ max 0 (2 * t - 1)
  let r : ℝ → ℝ := fun t ↦ (max t (1 / 2))⁻¹
  have hg_cont : Continuous g :=
    continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)
  have hr_cont : Continuous r :=
    (continuous_id.max continuous_const).inv₀ fun t h0 ↦ by
      have hge : (1 / 2 : ℝ) ≤ max t (1 / 2) := le_max_right _ _
      change max t (1 / 2) = 0 at h0
      linarith
  let b : A := cfc g h
  let rh : A := cfc r h
  have hb_nn : 0 ≤ b := cfc_nonneg fun t _ ↦ le_max_left _ _
  have hb_sa : IsSelfAdjoint b := hb_nn.isSelfAdjoint
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have hg1 : g 1 = 1 := by dsimp [g]; norm_num
    have hmem : (1 : ℝ) ∈ spectrum ℝ b :=
      (cfc_map_spectrum g h hh_sa hg_cont.continuousOn).symm ▸ ⟨1, h1_spec, hg1⟩
    rw [h0, spectrum.zero_eq] at hmem
    exact one_ne_zero (Set.mem_singleton_iff.mp hmem)
  have hbb_nn : 0 ≤ b * b := by
    simpa only [hb_sa.star_eq] using star_mul_self_nonneg b
  have hbb_ne : b * b ≠ 0 := fun h0 ↦
    hb_ne (star_mul_self_eq_zero.mp (by simpa only [hb_sa.star_eq] using h0))
  obtain ⟨y, hy⟩ := exists_star_mul_mul_eq_one hpi hbb_nn hbb_ne
  let W : A := b * y
  have hW_iso : star W * W = 1 := by
    rw [star_mul, hb_sa.star_eq]
    calc star y * b * (b * y) = star y * (b * b) * y := by simp only [mul_assoc]
      _ = 1 := hy
  have hW_norm : ‖W‖ ≤ 1 := norm_le_one_of_isometry hW_iso
  have hrh_norm : ‖rh‖ ≤ 2 := by
    refine norm_cfc_le (by norm_num) fun t _ ↦ ?_
    have hpos : (1 / 2 : ℝ) ≤ max t (1 / 2) := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h_hrb : h * rh * b = b := by
    dsimp only [rh, b]
    nth_rw 1 [← cfc_id' ℝ h hh_sa]
    rw [← cfc_mul (fun t : ℝ ↦ t) r h continuousOn_id hr_cont.continuousOn,
      ← cfc_mul (fun t : ℝ ↦ t * r t) g h (continuousOn_id.mul hr_cont.continuousOn)
        hg_cont.continuousOn]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : t ≤ 1 / 2
    · have hg0 : g t = 0 := max_eq_left (by linarith)
      simp [hg0]
    · push Not at ht
      have hmax : max t (1 / 2) = t := max_eq_left ht.le
      simp only [r, hmax]
      rw [mul_inv_cancel₀ (by linarith), one_mul]
  let Z : A := rh * W
  have hZ_norm : ‖Z‖ ≤ 2 := by
    calc ‖rh * W‖ ≤ ‖rh‖ * ‖W‖ := norm_mul_le rh W
      _ ≤ 2 * 1 := mul_le_mul hrh_norm hW_norm (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  have hhZ : h * Z = W := by
    calc h * (rh * (b * y)) = (h * rh * b) * y := by simp only [mul_assoc]
      _ = b * y := by rw [h_hrb]
  have hsZh : star Z * h = star W := by
    have := congrArg star hhZ
    simpa only [star_mul, hh_sa.star_eq] using this
  refine ⟨W, hW_iso, fun a ha ↦ ?_⟩
  have hid : star W * a * W - σ a • 1 = star Z * (h * a * h - σ a • (h * h)) * Z := by
    rw [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have h1 : star Z * (h * a * h) * Z = star W * a * W := by
      calc star Z * (h * a * h) * Z = (star Z * h) * a * (h * Z) := by simp only [mul_assoc]
        _ = star W * a * W := by rw [hsZh, hhZ]
    have h2 : star Z * (h * h) * Z = 1 := by
      calc star Z * (h * h) * Z = (star Z * h) * (h * Z) := by simp only [mul_assoc]
        _ = star W * W := by rw [hsZh, hhZ]
        _ = 1 := hW_iso
    rw [h1, h2]
  rw [hid]
  have hlt : ‖h * a * h - σ a • (h * h)‖ < ε / 4 := hh_exc a ha
  calc ‖star Z * (h * a * h - σ a • (h * h)) * Z‖
      ≤ ‖star Z‖ * ‖h * a * h - σ a • (h * h)‖ * ‖Z‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖Z‖ * ‖h * a * h - σ a • (h * h)‖ * ‖Z‖ := by rw [norm_star]
    _ ≤ 2 * ‖h * a * h - σ a • (h * h)‖ * 2 := by
        have h1 : ‖Z‖ * ‖h * a * h - σ a • (h * h)‖ ≤ 2 * ‖h * a * h - σ a • (h * h)‖ :=
          mul_le_mul_of_nonneg_right hZ_norm (norm_nonneg _)
        exact mul_le_mul h1 hZ_norm (norm_nonneg _) (by positivity)
    _ < 2 * (ε / 4) * 2 := by linarith
    _ = ε := by ring

end GlimmAndExcision

end CStarAlgebra.Kirchberg
