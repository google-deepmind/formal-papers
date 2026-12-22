module

public import PaperLib.Analysis.Convex.PolyhedralProximal
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Statistics.HighDimensional.SoftThresholding

/-!
# Hilbert-Space Proximal Operator Calculus and Moreau Envelope

This module develops the real-parameterized calculus of closed proper convex extended-real
functionals `f : H → EReal` on a real Hilbert space `H`
(via `Optimization.ProxMoreau.IsClosedProperConvex`, factored onto `TauCeti.InGamma0`), their
proximal operators `proxOp` (wrapping `TauCeti.proximalMap`), and their Moreau envelopes
`moreauEnv` (wrapping `TauCeti.moreauEnvelope`).

## Main declarations

* `Optimization.ProxMoreau.IsClosedProperConvex`: bundled predicate factoring onto
  `TauCeti.InGamma0` (properness, convexity of the real epigraph, and lower semicontinuity).
* `Optimization.ProxMoreau.proxOp`: real-parameterized proximal operator `prox_{λ f}(x)`.
* `Optimization.ProxMoreau.existsUnique_proxOp`,
  `Optimization.ProxMoreau.proxOp_eq_iff_mem_subdifferential`,
  `Optimization.ProxMoreau.proxOp_variational_ineq`: existence, uniqueness, and subdifferential /
  variational characterization of proximal points.
* `Optimization.ProxMoreau.proxOp_firmlyNonexpansive`,
  `Optimization.ProxMoreau.proxOp_lipschitzWith_one`,
  `Optimization.ProxMoreau.proxOp_eq_self_iff_isMinOn`: firm nonexpansiveness, nonexpansivity, and
  fixed-point characterization of global minimizers.
* `Optimization.ProxMoreau.moreauEnv`, `Optimization.ProxMoreau.hasFDerivAt_moreauEnv`,
  `Optimization.ProxMoreau.hasLipschitzGrad_moreauEnv`: Moreau envelope and its `C^{1,1}` Fréchet
  differentiability with `λ⁻¹`-Lipschitz gradient.
* `Optimization.ProxMoreau.moreau_proxOp_decomp`,
  `Optimization.ProxMoreau.moreau_conjugate_decomp`: Moreau's proximal and conjugate decompositions
  for general positive smoothing parameter `λ > 0`.
* `Optimization.ProxMoreau.softThreshold`,
  `Optimization.ProxMoreau.proxOp_l1Norm_eq_softThreshold`,
  `Optimization.ProxMoreau.moreauEnv_l1Norm_eq_sum_huberLoss`: closed-form soft-thresholding and
  Huber envelope for the `ℓ₁` norm on `EuclideanSpace ℝ ι`.
* `Optimization.ProxMoreau.proxOp_charIndicator_eq_iff`,
  `Optimization.ProxMoreau.proxOp_charIndicator_isMinOn_dist`,
  `Optimization.ProxMoreau.moreauEnv_charIndicator_eq_sq_infDist`: indicator–projection equivalence
  and squared-distance formula for nonempty closed convex sets.

## References

* Hadi Abbaszadehpeivasti, Moslem Zamani, *On the convergence rate of the Douglas-Rachford
  splitting algorithm*, arXiv:2509.06676 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Gradient

namespace Optimization.ProxMoreau

/-! ### Closed proper convex functionals -/

section ClosedProperConvex

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- A functional `f : E → EReal` is *closed, proper, and convex* if it belongs to `Γ₀(E)`
(`TauCeti.InGamma0`), i.e., it is proper (never takes `⊥` and is finite at some point), has a
convex real epigraph `{(x, t) | f x ≤ t}`, and is lower semicontinuous. -/
@[expose] def IsClosedProperConvex (f : E → EReal) : Prop :=
  TauCeti.InGamma0 f

/-- Definitional identification of `IsClosedProperConvex` with `TauCeti.InGamma0`. -/
theorem isClosedProperConvex_eq_inGamma0 (f : E → EReal) :
    IsClosedProperConvex f = TauCeti.InGamma0 f :=
  rfl

/-- Equivalence between `IsClosedProperConvex` and `TauCeti.InGamma0`. -/
theorem isClosedProperConvex_iff_inGamma0 {f : E → EReal} :
    IsClosedProperConvex f ↔ TauCeti.InGamma0 f :=
  Iff.rfl

/-- Definitional unfolding of `IsClosedProperConvex`. -/
theorem isClosedProperConvex_def (f : E → EReal) :
    IsClosedProperConvex f =
      (TauCeti.IsProper f ∧ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous f) :=
  propext (TauCeti.inGamma0_def f)

/-- Characterization of `IsClosedProperConvex`. -/
@[simp, grind =]
theorem isClosedProperConvex_iff {f : E → EReal} :
    IsClosedProperConvex f ↔
      TauCeti.IsProper f ∧ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous f :=
  TauCeti.inGamma0_iff

/-- Every closed proper convex functional is proper. -/
theorem IsClosedProperConvex.isProper {f : E → EReal} (hf : IsClosedProperConvex f) :
    TauCeti.IsProper f := TauCeti.InGamma0.isProper hf

/-- A closed proper convex functional never attains `⊥`. -/
theorem IsClosedProperConvex.ne_bot {f : E → EReal} (hf : IsClosedProperConvex f) (x : E) :
    f x ≠ ⊥ := hf.isProper.ne_bot x

/-- A closed proper convex functional is finite at least at one point. -/
theorem IsClosedProperConvex.exists_ne_top {f : E → EReal} (hf : IsClosedProperConvex f) :
    ∃ x₀ : E, f x₀ ≠ ⊤ := hf.isProper.exists_ne_top

/-- A closed proper convex functional has a convex real epigraph. -/
theorem IsClosedProperConvex.convex_epigraph {f : E → EReal} (hf : IsClosedProperConvex f) :
    Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := TauCeti.InGamma0.convex_epigraph hf

/-- A closed proper convex functional is lower semicontinuous. -/
theorem IsClosedProperConvex.lowerSemicontinuous {f : E → EReal} (hf : IsClosedProperConvex f) :
    LowerSemicontinuous f := TauCeti.InGamma0.lowerSemicontinuous hf

/-- Coercing a continuous convex real-valued function on a nonempty space yields a closed proper
convex extended-real functional. -/
theorem isClosedProperConvex_coe [inst : Nonempty E] {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hcont : Continuous f) : IsClosedProperConvex (fun x ↦ (f x : EReal)) :=
  let _ := inst
  TauCeti.inGamma0_coe_of_convexOn hconv hcont

/-- The characteristic indicator `δ_S` is closed, proper, and convex if and only if `S` is
nonempty, convex, and closed. -/
theorem isClosedProperConvex_charIndicator_iff {S : Set E} :
    IsClosedProperConvex (VariationalAnalysis.charIndicator S) ↔
      S.Nonempty ∧ Convex ℝ S ∧ IsClosed S := by
  rw [isClosedProperConvex_iff, TauCeti.isProper_iff,
    VariationalAnalysis.convex_epigraph_charIndicator_iff,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff]
  constructor
  · rintro ⟨⟨-, x₀, hx₀⟩, hconv, hcl⟩
    exact ⟨⟨x₀, by rwa [← VariationalAnalysis.charIndicator_eq_top_iff.not_left]⟩, hconv, hcl⟩
  · rintro ⟨⟨x₀, hx₀⟩, hconv, hcl⟩
    refine ⟨⟨VariationalAnalysis.charIndicator_ne_bot S, x₀, ?_⟩, hconv, hcl⟩
    rw [VariationalAnalysis.charIndicator_of_mem hx₀]
    exact EReal.coe_ne_top 0

/-- The characteristic indicator of a nonempty closed convex set is closed, proper, and convex. -/
theorem isClosedProperConvex_charIndicator {S : Set E} (hne : S.Nonempty) (hconv : Convex ℝ S)
    (hcl : IsClosed S) : IsClosedProperConvex (VariationalAnalysis.charIndicator S) :=
  isClosedProperConvex_charIndicator_iff.2 ⟨hne, hconv, hcl⟩

private lemma ereal_le_sub_coe {a : EReal} {b c : ℝ}
    (h : a + (c : EReal) ≤ (b : EReal)) : a ≤ ((b - c : ℝ) : EReal) := by
  cases a with
  | bot => exact bot_le
  | top => simp at h
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (by linarith)

private lemma ereal_coe_add_lt_add_coe {u v : ℝ} {a : EReal}
    (h : (u : EReal) < a) : ((u + v : ℝ) : EReal) < a + (v : EReal) := by
  cases a with
  | bot => exact absurd h (not_lt.2 bot_le)
  | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top (u + v)
  | coe x =>
    rw [EReal.coe_lt_coe_iff] at h
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith

/-- Adding a continuous convex real-valued function preserves `IsClosedProperConvex`. -/
theorem IsClosedProperConvex.add_coe {f : E → EReal} {h : E → ℝ}
    (hf : IsClosedProperConvex f) (hh_conv : ConvexOn ℝ univ h) (hh_cont : Continuous h) :
    IsClosedProperConvex (fun x ↦ f x + (h x : EReal)) := by
  refine TauCeti.inGamma0_iff.2 ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ ?_, ?_⟩, ?_, ?_⟩
  · exact EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x, EReal.coe_ne_bot _⟩
  · obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
    exact ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have hp' : f p.1 ≤ ((p.2 - h p.1 : ℝ) : EReal) := ereal_le_sub_coe hp
    have hq' : f q.1 ≤ ((q.2 - h q.1 : ℝ) : EReal) := ereal_le_sub_coe hq
    have hcomb := hf.convex_epigraph (x := (p.1, p.2 - h p.1)) (y := (q.1, q.2 - h q.1))
      hp' hq' ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at hcomb
    have hh_le : h (a • p.1 + b • q.1) ≤ a * h p.1 + b * h q.1 :=
      hh_conv.2 (mem_univ _) (mem_univ _) ha hb hab
    calc f (a • p.1 + b • q.1) + (h (a • p.1 + b • q.1) : EReal)
        ≤ ((a * (p.2 - h p.1) + b * (q.2 - h q.1) : ℝ) : EReal) +
            ((a * h p.1 + b * h q.1 : ℝ) : EReal) :=
          add_le_add hcomb (EReal.coe_le_coe_iff.2 hh_le)
      _ = ((a * p.2 + b * q.2 : ℝ) : EReal) := by rw [← EReal.coe_add]; ring_nf
  · intro x y hy
    rcases eq_or_ne y ⊥ with rfl | hyb
    · exact Filter.Eventually.of_forall fun z ↦
        lt_of_le_of_ne bot_le (EReal.add_ne_bot_iff.2 ⟨hf.ne_bot z, EReal.coe_ne_bot _⟩).symm
    · rcases eq_or_ne y ⊤ with rfl | hyt
      · exact absurd hy (not_lt.2 le_top)
      · lift y to ℝ using ⟨hyt, hyb⟩
        have hy_lt : ((y - h x : ℝ) : EReal) < f x := by
          by_contra hle; push Not at hle
          have h1 : f x + (h x : EReal) ≤ (y : EReal) := by
            calc f x + (h x : EReal)
                ≤ ((y - h x : ℝ) : EReal) + (h x : EReal) := add_le_add hle le_rfl
              _ = (y : EReal) := by rw [← EReal.coe_add, sub_add_cancel]
          exact not_le_of_gt hy h1
        obtain ⟨u, hu1, hu2⟩ := EReal.exists_between_coe_real hy_lt
        have hε : 0 < u - (y - h x) := by
          have := EReal.coe_lt_coe_iff.1 hu1; linarith
        have hf_ev := hf.lowerSemicontinuous x (u : EReal) hu2
        have hh_ev : ∀ᶠ z in 𝓝 x, h x - (u - (y - h x)) < h z :=
          hh_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith))
        filter_upwards [hf_ev, hh_ev] with z hfz hhz
        have hsum : (y : EReal) < ((u + h z : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.2 (by linarith)
        exact hsum.trans (ereal_coe_add_lt_add_coe (v := h z) hfz)

/-- Adding a constant `r : ℝ` preserves `IsClosedProperConvex`. -/
theorem IsClosedProperConvex.add_const {f : E → EReal} (hf : IsClosedProperConvex f) (r : ℝ) :
    IsClosedProperConvex (fun x ↦ f x + (r : EReal)) :=
  hf.add_coe (convexOn_const r convex_univ) continuous_const

end ClosedProperConvex

section ClosedProperConvexInstances

/-- The quadratic functional `x ↦ ‖x‖² / 2` is closed, proper, and convex on any normed real
vector space. -/
theorem isClosedProperConvex_half_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsClosedProperConvex (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  refine isClosedProperConvex_coe ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩ ?_
  · have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖
          ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hident : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  · exact (continuous_norm.pow 2).div_const 2

/-- The absolute value `t ↦ |t|` on `ℝ` is closed, proper, and convex. -/
theorem isClosedProperConvex_abs : IsClosedProperConvex (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) := by
  refine isClosedProperConvex_coe ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩ continuous_abs
  simp only [smul_eq_mul]
  calc |a * x + b * y|
      ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The `ℓ₁` norm `x ↦ ∑ i, |x i|` on `EuclideanSpace ℝ ι` is closed, proper, and convex. -/
theorem isClosedProperConvex_l1Norm {ι : Type*} [Fintype ι] :
    IsClosedProperConvex (fun x : EuclideanSpace ℝ ι ↦ ((∑ i : ι, |x i| : ℝ) : EReal)) := by
  refine isClosedProperConvex_coe ?_ ?_
  · refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  · fun_prop

/-- The Legendre–Fenchel conjugate of a closed proper convex functional on a real Hilbert space is
again closed, proper, and convex. -/
theorem isClosedProperConvex_fenchelConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : IsClosedProperConvex f) :
    IsClosedProperConvex (TauCeti.fenchelConjugate (innerₗ H) f) :=
  TauCeti.inGamma0_iff.2
    ⟨TauCeti.isProper_fenchelConjugate_innerₗ hf.isProper hf.convex_epigraph hf.lowerSemicontinuous,
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f,
      TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f⟩

end ClosedProperConvexInstances

/-! ### Real-parameterized proximal operator and Moreau envelope -/

section ProxAndMoreauDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- The real-parameterized proximal operator `prox_{λ f}(x)` of `f : H → EReal` with parameter
`lam : ℝ`, reducing to the canonical Moreau–Yosida proximal map for `lam.toNNReal`. -/
@[expose] def proxOp (lam : ℝ) (f : H → EReal) (x : H) : H :=
  TauCeti.proximalMap f lam.toNNReal x

/-- Definitional unfolding of `proxOp`. -/
theorem proxOp_def (lam : ℝ) (f : H → EReal) (x : H) :
    proxOp lam f x = TauCeti.proximalMap f lam.toNNReal x := by
  rfl

/-- The real-parameterized Moreau envelope `e_λ f (x)` of `f : H → EReal` with parameter
`lam : ℝ`, reducing to the canonical real Moreau–Yosida envelope for `lam.toNNReal`. -/
@[expose] def moreauEnv (lam : ℝ) (f : H → EReal) (x : H) : ℝ :=
  TauCeti.moreauEnvelope f lam.toNNReal x

/-- Definitional unfolding of `moreauEnv`. -/
theorem moreauEnv_def (lam : ℝ) (f : H → EReal) (x : H) :
    moreauEnv lam f x = TauCeti.moreauEnvelope f lam.toNNReal x := by
  rfl

end ProxAndMoreauDefs

/-! ### Proximal operator calculus on real Hilbert spaces -/

section ProxCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toNNReal_pos {lam : ℝ} (hlam : 0 < lam) : (0 : ℝ≥0) < lam.toNNReal :=
  Real.toNNReal_pos.2 hlam

private lemma coe_toNNReal_of_pos {lam : ℝ} (hlam : 0 < lam) : (lam.toNNReal : ℝ) = lam :=
  Real.coe_toNNReal lam hlam.le

private lemma toNNReal_inv_eq {lam : ℝ} (hlam : 0 < lam) :
    lam⁻¹.toNNReal = lam.toNNReal⁻¹ := by
  ext; simp [coe_toNNReal_of_pos hlam, coe_toNNReal_of_pos (inv_pos.2 hlam)]

/-- **Existence and uniqueness of the proximal point.** For any closed proper convex functional
`f : H → EReal` on a real Hilbert space `H`, `lam > 0`, and `x : H`, there exists a unique global
minimizer `p : H` of `z ↦ f z + ‖x - z‖² / (2 λ)`, and it equals `proxOp lam f x`. -/
theorem existsUnique_proxOp {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) :
    ∃! p : H, IsMinOn (fun z : H ↦ f z + ((‖x - z‖ ^ 2 / (2 * lam) : ℝ) : EReal)) univ p := by
  have hτ : 0 < lam.toNNReal := toNNReal_pos hlam
  have hcoe : (lam.toNNReal : ℝ) = lam := coe_toNNReal_of_pos hlam
  obtain ⟨p, hp, huniq⟩ := TauCeti.existsUnique_mem_moreauYosidaResolvent
    hf.isProper hf.convex_epigraph hf.lowerSemicontinuous hτ x
  have hiff : ∀ q : H,
      IsMinOn (fun z : H ↦ f z + ((‖x - z‖ ^ 2 / (2 * lam) : ℝ) : EReal)) univ q ↔
        q ∈ TauCeti.moreauYosidaResolvent f lam.toNNReal x := by
    intro q
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
    have hfun : (fun z : H ↦ f z + ((‖x - z‖ ^ 2 / (2 * lam) : ℝ) : EReal)) =
        (fun z : H ↦ f z + ((edist x z ^ 2 / (2 * (lam.toNNReal : ℝ≥0∞)) : ℝ≥0∞) : EReal)) := by
      ext z
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z, dist_eq_norm, hcoe]
    rw [hfun]
  exact ⟨p, (hiff p).2 hp, fun q hq ↦ huniq q ((hiff q).1 hq)⟩

/-- Variational minimizer characterization of `proxOp lam f x`. -/
theorem proxOp_eq_iff_isMinOn {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) {x p : H} :
    p = proxOp lam f x ↔
      IsMinOn (fun z : H ↦ f z + ((‖x - z‖ ^ 2 / (2 * lam) : ℝ) : EReal)) univ p := by
  have hτ : 0 < lam.toNNReal := toNNReal_pos hlam
  have hcoe : (lam.toNNReal : ℝ) = lam := coe_toNNReal_of_pos hlam
  rw [proxOp_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    hf.isProper hf.convex_epigraph hf.lowerSemicontinuous hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  have hfun : (fun z : H ↦ f z + ((edist x z ^ 2 / (2 * (lam.toNNReal : ℝ≥0∞)) : ℝ≥0∞) : EReal)) =
      (fun z : H ↦ f z + ((‖x - z‖ ^ 2 / (2 * lam) : ℝ) : EReal)) := by
    ext z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z, dist_eq_norm, hcoe]
  rw [hfun]

/-- The proximal point `proxOp lam f x` always lies in the effective domain of `f`. -/
theorem proxOp_apply_ne_top {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) : f (proxOp lam f x) ≠ ⊤ :=
  TauCeti.apply_proximalMap_ne_top hf.isProper hf.convex_epigraph hf.lowerSemicontinuous
    (toNNReal_pos hlam) x

/-- **Subdifferential characterization of the proximal operator.** For closed proper convex `f` and
`lam > 0`, `p = proxOp lam f x` if and only if `lam⁻¹ • (x - p) ∈ ∂f(p)`. -/
theorem proxOp_eq_iff_mem_subdifferential {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) {x p : H} :
    p = proxOp lam f x ↔ lam⁻¹ • (x - p) ∈ TauCeti.subdifferential (innerₗ H) f p := by
  have hτ : 0 < lam.toNNReal := toNNReal_pos hlam
  rw [proxOp_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    hf.isProper hf.convex_epigraph hf.lowerSemicontinuous hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf.isProper hf.convex_epigraph hτ,
    coe_toNNReal_of_pos hlam]

/-- The proximal subgradient `lam⁻¹ • (x - proxOp lam f x)` belongs to `∂f(proxOp lam f x)`. -/
theorem smul_sub_proxOp_mem_subdifferential {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) :
    lam⁻¹ • (x - proxOp lam f x) ∈ TauCeti.subdifferential (innerₗ H) f (proxOp lam f x) :=
  (proxOp_eq_iff_mem_subdifferential hf hlam).1 rfl

/-- **Variational inequality for the proximal point.** For every `z : H` with `f z ≠ ⊤`,
`⟪x - proxOp lam f x, z - proxOp lam f x⟫ ≤ lam * ((f z).toReal - (f (proxOp lam f x)).toReal)`. -/
theorem proxOp_variational_ineq {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) {z : H} (hz : f z ≠ ⊤) :
    ⟪x - proxOp lam f x, z - proxOp lam f x⟫ ≤
      lam * ((f z).toReal - (f (proxOp lam f x)).toReal) := by
  have hsub := smul_sub_proxOp_mem_subdifferential hf hlam x
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hz
  simp only [innerₗ_apply_apply, real_inner_smul_right] at hle
  rw [real_inner_comm] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hlam.le
  have hne : lam ≠ 0 := hlam.ne'
  have hsimp :
      lam * ((f (proxOp lam f x)).toReal +
        lam⁻¹ * ⟪x - proxOp lam f x, z - proxOp lam f x⟫) =
      lam * (f (proxOp lam f x)).toReal + ⟪x - proxOp lam f x, z - proxOp lam f x⟫ := by
    field_simp
  linarith

/-- **Firm nonexpansiveness of the proximal operator.** For closed proper convex `f` and `lam > 0`,
`‖proxOp lam f x - proxOp lam f y‖² ≤ ⟪x - y, proxOp lam f x - proxOp lam f y⟫`. -/
theorem proxOp_firmlyNonexpansive {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x y : H) :
    ‖proxOp lam f x - proxOp lam f y‖ ^ 2 ≤ ⟪x - y, proxOp lam f x - proxOp lam f y⟫ := by
  rw [real_inner_comm]
  exact TauCeti.norm_proximalMap_sub_sq_le_inner hf.isProper hf.convex_epigraph
    hf.lowerSemicontinuous (toNNReal_pos hlam) x y

/-- Pythagorean form of firm nonexpansiveness for `proxOp lam f`. -/
theorem proxOp_firmlyNonexpansive_residual {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x y : H) :
    ‖proxOp lam f x - proxOp lam f y‖ ^ 2 +
        ‖(x - proxOp lam f x) - (y - proxOp lam f y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hf.isProper hf.convex_epigraph
    hf.lowerSemicontinuous (toNNReal_pos hlam) x y

/-- Every proximal operator `proxOp lam f` is `1`-Lipschitz (nonexpansive). -/
theorem proxOp_lipschitzWith_one {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) : LipschitzWith 1 (proxOp lam f) :=
  TauCeti.lipschitzWith_proximalMap hf.isProper hf.convex_epigraph hf.lowerSemicontinuous
    (toNNReal_pos hlam)

/-- Pointwise nonexpansivity bound `‖proxOp lam f x - proxOp lam f y‖ ≤ ‖x - y‖`. -/
theorem proxOp_norm_sub_le {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x y : H) : ‖proxOp lam f x - proxOp lam f y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (proxOp_lipschitzWith_one hf hlam).dist_le_mul x y

/-- Fixed-point optimality via subdifferentials: `proxOp lam f x = x ↔ 0 ∈ ∂f(x)`. -/
theorem proxOp_eq_self_iff_zero_mem_subdifferential {f : H → EReal} {lam : ℝ}
    (hf : IsClosedProperConvex f) (hlam : 0 < lam) (x : H) :
    proxOp lam f x = x ↔ (0 : H) ∈ TauCeti.subdifferential (innerₗ H) f x :=
  TauCeti.proximalMap_eq_self_iff_zero_mem_subdifferential hf.isProper hf.convex_epigraph
    hf.lowerSemicontinuous (toNNReal_pos hlam) x

/-- **Fixed-point optimality characterization.** `proxOp lam f x = x` if and only if `x` is a
global minimizer of `f`. -/
theorem proxOp_eq_self_iff_isMinOn {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) : proxOp lam f x = x ↔ IsMinOn f univ x :=
  TauCeti.proximalMap_eq_self_iff_isMinOn hf.isProper hf.convex_epigraph hf.lowerSemicontinuous
    (toNNReal_pos hlam) x

/-- The fixed-point set of `proxOp lam f` coincides with the set of global minimizers of `f`. -/
theorem proxOp_fixedPoints_eq_argmin {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) : Function.fixedPoints (proxOp lam f) = {x : H | IsMinOn f univ x} := by
  ext x; exact proxOp_eq_self_iff_isMinOn hf hlam x

end ProxCalculus

/-! ### Moreau envelope, `C^{1,1}` differentiability, and Moreau decomposition -/

section MoreauEnvelopeAndDecomp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Attainment identity for the Moreau envelope at the proximal point. -/
theorem moreauEnv_eq_eval_proxOp {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) :
    moreauEnv lam f x = (f (proxOp lam f x)).toReal + ‖x - proxOp lam f x‖ ^ 2 / (2 * lam) := by
  rw [moreauEnv_def, proxOp_def, TauCeti.moreauEnvelope_eq_toReal_add_div hf.isProper
    hf.convex_epigraph hf.lowerSemicontinuous (toNNReal_pos hlam) x, coe_toNNReal_of_pos hlam]

/-- Upper bound for the Moreau envelope at any point `z` in the effective domain of `f`. -/
theorem moreauEnv_le {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f) (hlam : 0 < lam)
    (x : H) {z : H} (hz : f z ≠ ⊤) :
    moreauEnv lam f x ≤ (f z).toReal + ‖x - z‖ ^ 2 / (2 * lam) := by
  have h := TauCeti.moreauEnvelope_le_toReal_add_div hf.isProper hf.convex_epigraph
    hf.lowerSemicontinuous (toNNReal_pos hlam) x hz
  rwa [coe_toNNReal_of_pos hlam] at h

/-- The Moreau envelope lies below `f` on its effective domain. -/
theorem moreauEnv_le_self {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f) (hlam : 0 < lam)
    {x : H} (hx : f x ≠ ⊤) : moreauEnv lam f x ≤ (f x).toReal := by
  simpa using moreauEnv_le hf hlam x hx

/-- The Moreau envelope `moreauEnv lam f` is convex on `H`. -/
theorem convexOn_moreauEnv {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) : ConvexOn ℝ univ (moreauEnv lam f) :=
  TauCeti.convexOn_moreauEnvelope hf.isProper hf.convex_epigraph hf.lowerSemicontinuous
    (toNNReal_pos hlam)

/-- The Moreau envelope has Hilbert gradient `lam⁻¹ • (x - proxOp lam f x)` at every `x : H`. -/
theorem hasGradientAt_moreauEnv {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) :
    HasGradientAt (moreauEnv lam f) (lam⁻¹ • (x - proxOp lam f x)) x := by
  have h := TauCeti.hasGradientAt_moreauEnvelope hf.isProper hf.convex_epigraph
    hf.lowerSemicontinuous (toNNReal_pos hlam) x
  rwa [coe_toNNReal_of_pos hlam] at h

/-- **Fréchet differentiability of the Moreau envelope (`C^{1,1}`).** For any closed proper convex
`f : H → EReal` and `lam > 0`, `moreauEnv lam f` is Fréchet differentiable at every `x : H` with
derivative `innerSL ℝ (lam⁻¹ • (x - proxOp lam f x))`. -/
theorem hasFDerivAt_moreauEnv {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) :
    HasFDerivAt (moreauEnv lam f) (innerSL ℝ (lam⁻¹ • (x - proxOp lam f x))) x := by
  have h := (hasGradientAt_moreauEnv hf hlam x).hasFDerivAt
  have hmap : InnerProductSpace.toDual ℝ H (lam⁻¹ • (x - proxOp lam f x)) =
      innerSL ℝ (lam⁻¹ • (x - proxOp lam f x)) := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rwa [hmap] at h

/-- Explicit formula for the Hilbert gradient `∇ (moreauEnv lam f) x`. -/
theorem gradient_moreauEnv {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) :
    ∇ (moreauEnv lam f) x = lam⁻¹ • (x - proxOp lam f x) :=
  (hasGradientAt_moreauEnv hf hlam x).gradient

/-- The gradient of `moreauEnv lam f` is `lam⁻¹`-Lipschitz on `H`. -/
theorem lipschitzWith_gradient_moreauEnv {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) : LipschitzWith lam⁻¹.toNNReal (∇ (moreauEnv lam f)) := by
  rw [toNNReal_inv_eq hlam]
  exact TauCeti.lipschitzWith_gradient_moreauEnvelope hf.isProper hf.convex_epigraph
    hf.lowerSemicontinuous (toNNReal_pos hlam)

/-- Full `C^{1,1}` smoothness of `moreauEnv lam f`: Fréchet differentiable everywhere with
`lam⁻¹`-Lipschitz gradient `x ↦ lam⁻¹ • (x - proxOp lam f x)`. -/
theorem hasLipschitzGrad_moreauEnv {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) :
    TauCeti.HasLipschitzGrad lam⁻¹ (moreauEnv lam f) (fun x ↦ lam⁻¹ • (x - proxOp lam f x)) := by
  refine ⟨inv_nonneg.2 hlam.le, hasFDerivAt_moreauEnv hf hlam, fun x y ↦ ?_⟩
  have hlip := (lipschitzWith_gradient_moreauEnv hf hlam).dist_le_mul x y
  simp only [gradient_moreauEnv hf hlam, dist_eq_norm, coe_toNNReal_of_pos (inv_pos.2 hlam)] at hlip
  exact hlip

/-- **Moreau's proximal decomposition.** For any closed proper convex `f : H → EReal`, `lam > 0`,
and `x : H`, `x = proxOp lam f x + lam • proxOp lam⁻¹ f* (lam⁻¹ • x)`. -/
theorem moreau_proxOp_decomp {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) :
    x = proxOp lam f x +
      lam • proxOp lam⁻¹ (TauCeti.fenchelConjugate (innerₗ H) f) (lam⁻¹ • x) := by
  have h := TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate hf.isProper
    hf.convex_epigraph hf.lowerSemicontinuous (toNNReal_pos hlam) x
  rw [coe_toNNReal_of_pos hlam, ← toNNReal_inv_eq hlam] at h
  exact h

/-- **Moreau's conjugate envelope decomposition.** For any closed proper convex `f : H → EReal`,
`lam > 0`, and `x : H`,
`moreauEnv lam f x + moreauEnv lam⁻¹ f* (lam⁻¹ • x) = ‖x‖² / (2 λ)`. -/
theorem moreau_conjugate_decomp {f : H → EReal} {lam : ℝ} (hf : IsClosedProperConvex f)
    (hlam : 0 < lam) (x : H) :
    moreauEnv lam f x +
      moreauEnv lam⁻¹ (TauCeti.fenchelConjugate (innerₗ H) f) (lam⁻¹ • x) =
      ‖x‖ ^ 2 / (2 * lam) := by
  have h := TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate hf.isProper
    hf.convex_epigraph hf.lowerSemicontinuous (toNNReal_pos hlam) x
  rw [coe_toNNReal_of_pos hlam, ← toNNReal_inv_eq hlam] at h
  exact h

/-- Unit-step (`lam = 1`) Moreau proximal decomposition `x = prox_f(x) + prox_{f*}(x)`. -/
theorem moreau_proxOp_decomp_one {f : H → EReal} (hf : IsClosedProperConvex f) (x : H) :
    x = proxOp 1 f x + proxOp 1 (TauCeti.fenchelConjugate (innerₗ H) f) x := by
  simpa using moreau_proxOp_decomp hf one_pos x

/-- Unit-step (`lam = 1`) Moreau conjugate envelope identity
`e_1 f(x) + e_1 f*(x) = ‖x‖² / 2`. -/
theorem moreau_conjugate_decomp_one {f : H → EReal} (hf : IsClosedProperConvex f) (x : H) :
    moreauEnv 1 f x + moreauEnv 1 (TauCeti.fenchelConjugate (innerₗ H) f) x = ‖x‖ ^ 2 / 2 := by
  simpa using moreau_conjugate_decomp hf one_pos x

end MoreauEnvelopeAndDecomp

/-! ### Closed-form soft-thresholding for the `ℓ₁` norm -/

section SoftThresholdingBasic

variable {ι : Type*}

/-- Coordinatewise soft-thresholding operator `S_λ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι`,
defined by `(S_λ x)_i = max (x_i - λ) 0 - max (-x_i - λ) 0`. -/
def softThreshold (lam : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  EuclideanSpace.softThreshold lam x

/-- Definitional unfolding of `softThreshold`. -/
theorem softThreshold_def (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    softThreshold lam x = WithLp.toLp 2 (fun i ↦ Real.softThreshold lam (x i)) :=
  EuclideanSpace.softThreshold_def lam x

/-- Coordinatewise evaluation of `softThreshold`. -/
@[simp, grind =]
theorem softThreshold_apply (lam : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    softThreshold lam x i = Real.softThreshold lam (x i) :=
  EuclideanSpace.softThreshold_apply lam x i

/-- Zero-threshold identity `softThreshold 0 x = x`. -/
@[simp]
theorem softThreshold_zero_left (x : EuclideanSpace ℝ ι) : softThreshold 0 x = x :=
  EuclideanSpace.softThreshold_zero_left x

/-- Oddness `softThreshold lam (-x) = -softThreshold lam x`. -/
@[simp]
theorem softThreshold_neg (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    softThreshold lam (-x) = -softThreshold lam x :=
  EuclideanSpace.softThreshold_neg lam x

/-- Positive-tail formula `(softThreshold lam x) i = x i - lam` when `lam ≤ x i`. -/
theorem softThreshold_apply_of_ge {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ ι) {i : ι}
    (hx : lam ≤ x i) : softThreshold lam x i = x i - lam := by
  rw [softThreshold_apply, Real.softThreshold_of_ge hlam hx]

/-- Dead-zone formula `(softThreshold lam x) i = 0` when `|x i| ≤ lam`. -/
theorem softThreshold_apply_of_abs_le {lam : ℝ} (x : EuclideanSpace ℝ ι) {i : ι}
    (hx : |x i| ≤ lam) : softThreshold lam x i = 0 := by
  rw [softThreshold_apply, Real.softThreshold_of_abs_le hx]

/-- Negative-tail formula `(softThreshold lam x) i = x i + lam` when `x i ≤ -lam`. -/
theorem softThreshold_apply_of_le_neg {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ ι) {i : ι}
    (hx : x i ≤ -lam) : softThreshold lam x i = x i + lam := by
  rw [softThreshold_apply, Real.softThreshold_of_le_neg hlam hx]

end SoftThresholdingBasic

section SoftThresholdingProx

/-- **Scalar proximal operator of `|·|`.** For `lam > 0`, `proxOp lam (fun z ↦ |z|) x` equals
`Real.softThreshold lam x`. -/
theorem proxOp_abs_eq_softThreshold {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    proxOp lam (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) x = Real.softThreshold lam x := by
  symm
  rw [proxOp_eq_iff_isMinOn isClosedProperConvex_abs hlam]
  intro z _
  simp only [Set.mem_ofPred_eq, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, sq_abs]
  have hmin : (1 / 2 : ℝ) * (x - Real.softThreshold lam x) ^ 2 +
      lam * |Real.softThreshold lam x| ≤ (1 / 2 : ℝ) * (x - z) ^ 2 + lam * |z| :=
    Real.isMinOn_proximal_softThreshold hlam.le x (mem_univ z)
  have hmul := mul_le_mul_of_nonneg_left hmin (inv_nonneg.2 hlam.le)
  have hne : lam ≠ 0 := hlam.ne'
  have h1 : lam⁻¹ * ((1 / 2 : ℝ) * (x - Real.softThreshold lam x) ^ 2 +
      lam * |Real.softThreshold lam x|) =
      |Real.softThreshold lam x| + (x - Real.softThreshold lam x) ^ 2 / (2 * lam) := by
    field_simp; ring
  have h2 : lam⁻¹ * ((1 / 2 : ℝ) * (x - z) ^ 2 + lam * |z|) =
      |z| + (x - z) ^ 2 / (2 * lam) := by
    field_simp; ring
  linarith

/-- **Scalar Moreau envelope of `|·|`.** For `lam > 0`, `moreauEnv lam (fun z ↦ |z|) x` equals the
Huber loss `VariationalAnalysis.huberLoss lam x`. -/
theorem moreauEnv_abs_eq_huberLoss {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    moreauEnv lam (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) x = VariationalAnalysis.huberLoss lam x := by
  rw [moreauEnv_eq_eval_proxOp isClosedProperConvex_abs hlam x,
    proxOp_abs_eq_softThreshold hlam x, EReal.toReal_coe, Real.norm_eq_abs, sq_abs]
  by_cases hle : |x| ≤ lam
  · rw [Real.softThreshold_of_abs_le hle, VariationalAnalysis.huberLoss_of_abs_le hle]
    simp
  · push Not at hle
    rw [VariationalAnalysis.huberLoss_of_lt_abs hle]
    rcases le_or_gt 0 x with hx | hx
    · have hge : lam ≤ x := by rwa [abs_of_nonneg hx] at hle |> le_of_lt
      rw [Real.softThreshold_of_ge hlam.le hge, abs_of_nonneg hx,
        abs_of_nonneg (sub_nonneg.2 hge)]
      have hne : lam ≠ 0 := hlam.ne'
      field_simp; ring
    · have hle' : x ≤ -lam := by
        have hlt : lam < -x := by rwa [abs_of_neg hx] at hle
        linarith
      rw [Real.softThreshold_of_le_neg hlam.le hle', abs_of_neg hx,
        abs_of_nonpos (by linarith)]
      have hne : lam ≠ 0 := hlam.ne'
      field_simp; ring

/-- **Closed-form proximal operator of the `ℓ₁` norm.** For any `lam > 0` and
`x : EuclideanSpace ℝ ι`, `proxOp lam (fun z ↦ ∑ i, |z i|) x = softThreshold lam x`. -/
theorem proxOp_l1Norm_eq_softThreshold {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    proxOp lam (fun z : EuclideanSpace ℝ ι ↦ ((∑ i : ι, |z i| : ℝ) : EReal)) x =
      softThreshold lam x := by
  symm
  rw [proxOp_eq_iff_isMinOn (H := EuclideanSpace ℝ ι) isClosedProperConvex_l1Norm hlam]
  intro z _
  simp only [Set.mem_ofPred_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hmin : (1 / 2 : ℝ) * ‖x - softThreshold lam x‖ ^ 2 +
      lam * ∑ i : ι, |softThreshold lam x i| ≤
      (1 / 2 : ℝ) * ‖x - z‖ ^ 2 + lam * ∑ i : ι, |z i| :=
    EuclideanSpace.isMinOn_proximal_softThreshold hlam.le x (mem_univ z)
  have hmul := mul_le_mul_of_nonneg_left hmin (inv_nonneg.2 hlam.le)
  have hne : lam ≠ 0 := hlam.ne'
  have h1 : lam⁻¹ * ((1 / 2 : ℝ) * ‖x - softThreshold lam x‖ ^ 2 +
      lam * ∑ i : ι, |softThreshold lam x i|) =
      (∑ i : ι, |softThreshold lam x i|) + ‖x - softThreshold lam x‖ ^ 2 / (2 * lam) := by
    field_simp; ring
  have h2 : lam⁻¹ * ((1 / 2 : ℝ) * ‖x - z‖ ^ 2 + lam * ∑ i : ι, |z i|) =
      (∑ i : ι, |z i|) + ‖x - z‖ ^ 2 / (2 * lam) := by
    field_simp; ring
  linarith

/-- **Closed-form Moreau envelope of the `ℓ₁` norm.** For `lam > 0` and `x : EuclideanSpace ℝ ι`,
`moreauEnv lam (fun z ↦ ∑ i, |z i|) x = ∑ i, VariationalAnalysis.huberLoss lam (x i)`. -/
theorem moreauEnv_l1Norm_eq_sum_huberLoss {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    moreauEnv lam (fun z : EuclideanSpace ℝ ι ↦ ((∑ i : ι, |z i| : ℝ) : EReal)) x =
      ∑ i : ι, VariationalAnalysis.huberLoss lam (x i) := by
  rw [moreauEnv_eq_eval_proxOp (H := EuclideanSpace ℝ ι) isClosedProperConvex_l1Norm hlam x,
    proxOp_l1Norm_eq_softThreshold hlam x, EReal.toReal_coe,
    EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, softThreshold_apply, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := moreauEnv_abs_eq_huberLoss hlam (x i)
  rw [moreauEnv_eq_eval_proxOp isClosedProperConvex_abs hlam (x i),
    proxOp_abs_eq_softThreshold hlam (x i), EReal.toReal_coe, Real.norm_eq_abs, sq_abs] at h1
  exact h1

end SoftThresholdingProx

/-! ### Indicator–projection equivalence on real Hilbert spaces -/

section IndicatorProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The proximal point of the characteristic indicator `δ_S` of a nonempty closed convex set `S`
lies in `S`. -/
theorem proxOp_charIndicator_mem {S : Set H} {lam : ℝ} (hne : S.Nonempty) (hconv : Convex ℝ S)
    (hcl : IsClosed S) (hlam : 0 < lam) (x : H) :
    proxOp lam (VariationalAnalysis.charIndicator S) x ∈ S := by
  have hne_top := proxOp_apply_ne_top (isClosedProperConvex_charIndicator hne hconv hcl) hlam x
  rwa [← VariationalAnalysis.charIndicator_eq_top_iff.not_left]

/-- **Hilbert projection variational inequality.** For any nonempty closed convex set `S` and
`lam > 0`, `p = proxOp lam (δ_S) x` satisfies `⟪x - p, z - p⟫ ≤ 0` for all `z ∈ S`. -/
theorem proxOp_charIndicator_inner_nonpos {S : Set H} {lam : ℝ} (hne : S.Nonempty)
    (hconv : Convex ℝ S) (hcl : IsClosed S) (hlam : 0 < lam) (x : H) {z : H} (hz : z ∈ S) :
    ⟪x - proxOp lam (VariationalAnalysis.charIndicator S) x,
      z - proxOp lam (VariationalAnalysis.charIndicator S) x⟫ ≤ 0 := by
  have hsub := smul_sub_proxOp_mem_subdifferential
    (isClosedProperConvex_charIndicator hne hconv hcl) hlam x
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff] at hsub
  have hinner := hsub.2 z hz
  simp only [innerₗ_apply_apply, real_inner_smul_right] at hinner
  rw [real_inner_comm] at hinner
  have hmul := mul_nonpos_of_nonneg_of_nonpos hlam.le hinner
  have hne' : lam ≠ 0 := hlam.ne'
  have hsimp : lam * (lam⁻¹ * ⟪x - proxOp lam (VariationalAnalysis.charIndicator S) x,
      z - proxOp lam (VariationalAnalysis.charIndicator S) x⟫) =
      ⟪x - proxOp lam (VariationalAnalysis.charIndicator S) x,
        z - proxOp lam (VariationalAnalysis.charIndicator S) x⟫ := by
    field_simp
  linarith

/-- **Indicator–projection variational equivalence.** For any nonempty closed convex set `S` and
`lam > 0`, `p = proxOp lam (δ_S) x` if and only if `p ∈ S` and `∀ z ∈ S, ⟪x - p, z - p⟫ ≤ 0`. -/
theorem proxOp_charIndicator_eq_iff {S : Set H} {lam : ℝ} (hne : S.Nonempty)
    (hconv : Convex ℝ S) (hcl : IsClosed S) (hlam : 0 < lam) {x p : H} :
    p = proxOp lam (VariationalAnalysis.charIndicator S) x ↔
      p ∈ S ∧ ∀ z ∈ S, ⟪x - p, z - p⟫ ≤ 0 := by
  rw [proxOp_eq_iff_mem_subdifferential (isClosedProperConvex_charIndicator hne hconv hcl) hlam,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  simp only [innerₗ_apply_apply, real_inner_smul_right]
  rw [real_inner_comm]
  have hinv : 0 < lam⁻¹ := inv_pos.2 hlam
  exact ⟨fun h ↦ by nlinarith [mul_nonpos_of_nonneg_of_nonpos hlam.le h, mul_inv_cancel₀ hlam.ne'],
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hinv.le h⟩

/-- **Nearest-point characterization of `proxOp lam (δ_S)`.** The proximal point of `δ_S` minimizes
distance to `x` over `S`. -/
theorem proxOp_charIndicator_isMinOn_dist {S : Set H} {lam : ℝ} (hne : S.Nonempty)
    (hconv : Convex ℝ S) (hcl : IsClosed S) (hlam : 0 < lam) (x : H) :
    IsMinOn (dist x) S (proxOp lam (VariationalAnalysis.charIndicator S) x) := by
  intro z hz
  have hmin : VariationalAnalysis.charIndicator S
        (proxOp lam (VariationalAnalysis.charIndicator S) x) +
        ((‖x - proxOp lam (VariationalAnalysis.charIndicator S) x‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      VariationalAnalysis.charIndicator S z + ((‖x - z‖ ^ 2 / (2 * lam) : ℝ) : EReal) :=
    ((proxOp_eq_iff_isMinOn (x := x)
      (isClosedProperConvex_charIndicator hne hconv hcl) hlam).1 rfl) (mem_univ z)
  have hpS := proxOp_charIndicator_mem hne hconv hcl hlam x
  rw [VariationalAnalysis.charIndicator_of_mem hpS, VariationalAnalysis.charIndicator_of_mem hz,
    zero_add, zero_add, EReal.coe_le_coe_iff] at hmin
  have hsq : ‖x - proxOp lam (VariationalAnalysis.charIndicator S) x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ 2 * lam)
    have hne' : 2 * lam ≠ 0 := by positivity
    have h1 : 2 * lam * (‖x - proxOp lam (VariationalAnalysis.charIndicator S) x‖ ^ 2 /
        (2 * lam)) = ‖x - proxOp lam (VariationalAnalysis.charIndicator S) x‖ ^ 2 := by
      field_simp
    have h2 : 2 * lam * (‖x - z‖ ^ 2 / (2 * lam)) = ‖x - z‖ ^ 2 := by field_simp
    linarith
  change dist x (proxOp lam (VariationalAnalysis.charIndicator S) x) ≤ dist x z
  rw [dist_eq_norm, dist_eq_norm]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- `proxOp lam (δ_S) x = x` if and only if `x ∈ S`. -/
theorem proxOp_charIndicator_eq_self_iff {S : Set H} {lam : ℝ} (hne : S.Nonempty)
    (hconv : Convex ℝ S) (hcl : IsClosed S) (hlam : 0 < lam) (x : H) :
    proxOp lam (VariationalAnalysis.charIndicator S) x = x ↔ x ∈ S := by
  rw [eq_comm, proxOp_charIndicator_eq_iff hne hconv hcl hlam]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun z _ ↦ by simp⟩⟩

/-- Idempotence of the proximal projection `proxOp lam (δ_S)`. -/
theorem proxOp_charIndicator_idempotent {S : Set H} {lam : ℝ} (hne : S.Nonempty)
    (hconv : Convex ℝ S) (hcl : IsClosed S) (hlam : 0 < lam) (x : H) :
    proxOp lam (VariationalAnalysis.charIndicator S)
      (proxOp lam (VariationalAnalysis.charIndicator S) x) =
      proxOp lam (VariationalAnalysis.charIndicator S) x :=
  (proxOp_charIndicator_eq_self_iff hne hconv hcl hlam _).2
    (proxOp_charIndicator_mem hne hconv hcl hlam x)

/-- The proximal operator of the indicator of a closed ball agrees with `TauCeti.projClosedBall`. -/
theorem proxOp_charIndicator_closedBall {c : H} {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 < lam) (x : H) :
    proxOp lam (VariationalAnalysis.charIndicator (Metric.closedBall c r)) x =
      TauCeti.projClosedBall c r x := by
  symm
  rw [proxOp_charIndicator_eq_iff (Metric.nonempty_closedBall.2 hr) (convex_closedBall c r)
    Metric.isClosed_closedBall hlam]
  exact ⟨TauCeti.mem_closedBall_projClosedBall hr x,
    fun z hz ↦ TauCeti.inner_sub_projClosedBall_nonpos c r x hz⟩

/-- **Moreau envelope of an indicator equals scaled squared distance.** For any nonempty closed
convex set `S` and `lam > 0`, `moreauEnv lam (δ_S) x = (Metric.infDist x S)² / (2 λ)`. -/
theorem moreauEnv_charIndicator_eq_sq_infDist {S : Set H} {lam : ℝ} (hne : S.Nonempty)
    (hconv : Convex ℝ S) (hcl : IsClosed S) (hlam : 0 < lam) (x : H) :
    moreauEnv lam (VariationalAnalysis.charIndicator S) x =
      Metric.infDist x S ^ 2 / (2 * lam) := by
  have hcpc := isClosedProperConvex_charIndicator hne hconv hcl
  have hpS := proxOp_charIndicator_mem hne hconv hcl hlam x
  rw [moreauEnv_eq_eval_proxOp hcpc hlam x, VariationalAnalysis.charIndicator_of_mem hpS,
    EReal.toReal_zero, zero_add]
  have hdist : ‖x - proxOp lam (VariationalAnalysis.charIndicator S) x‖ = Metric.infDist x S := by
    rw [← dist_eq_norm]
    refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hpS)
    rw [Metric.le_infDist hne]
    exact fun z hz ↦ proxOp_charIndicator_isMinOn_dist hne hconv hcl hlam x hz
  rw [hdist]

end IndicatorProjection

/-! ### Non-vacuity and concrete witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witness for `IsClosedProperConvex`: on any nontrivial real
Hilbert space `H`, `x ↦ ‖x‖² / 2` satisfies `IsClosedProperConvex`, while `⊤` and `⊥` do not. -/
theorem exists_isClosedProperConvex_and_not (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ f : H → EReal, IsClosedProperConvex f) ∧
      (∃ g₁ g₂ : H → EReal, g₁ ≠ g₂ ∧ ¬ IsClosedProperConvex g₁ ∧ ¬ IsClosedProperConvex g₂) := by
  refine ⟨⟨fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal), isClosedProperConvex_half_norm_sq⟩,
    ⊤, ⊥, ?_, fun h ↦ TauCeti.not_isProper_top h.isProper,
    fun h ↦ TauCeti.not_isProper_bot h.isProper⟩
  intro heq
  have h0 : (⊤ : EReal) = ⊥ := congrFun heq (0 : H)
  exact top_ne_bot h0

-- Concrete 2D witness verifying `proxOp`, `softThreshold`, `moreauEnv`, and
-- `moreau_conjugate_decomp` on `EuclideanSpace ℝ (Fin 2)` for the `ℓ₁` norm at `lam = 1` and
-- `x = (3, -1/2)`: `proxOp 1 ‖·‖₁ (3, -1/2) = (2, 0)` and the Moreau conjugate identity holds
-- nontrivially.
example :
    let f : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ ((∑ i : Fin 2, |z i| : ℝ) : EReal)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -(1 / 2 : ℝ)]
    IsClosedProperConvex f ∧
      proxOp 1 f x = WithLp.toLp 2 ![2, 0] ∧
      moreauEnv 1 f x = 21 / 8 ∧
      moreauEnv 1 (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f) x = 2 := by
  intro f x
  have hf : IsClosedProperConvex f := isClosedProperConvex_l1Norm
  have hprox : proxOp 1 f x = WithLp.toLp 2 ![2, 0] := by
    rw [proxOp_l1Norm_eq_softThreshold one_pos x]
    ext i
    fin_cases i
    · rw [softThreshold_apply]
      change Real.softThreshold 1 3 = 2
      rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    · rw [softThreshold_apply]
      change Real.softThreshold 1 (-(1 / 2 : ℝ)) = 0
      rw [Real.softThreshold_of_abs_le (by norm_num)]
  have hmoreau : moreauEnv 1 f x = 21 / 8 := by
    rw [moreauEnv_l1Norm_eq_sum_huberLoss one_pos x, Fin.sum_univ_two]
    change VariationalAnalysis.huberLoss 1 3 +
      VariationalAnalysis.huberLoss 1 (-(1 / 2 : ℝ)) = 21 / 8
    rw [VariationalAnalysis.huberLoss_of_lt_abs (by norm_num),
      VariationalAnalysis.huberLoss_of_abs_le (by norm_num)]
    norm_num
  have hnorm : ‖x‖ ^ 2 / 2 = 37 / 8 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change (‖(3 : ℝ)‖ ^ 2 + ‖-(1 / 2 : ℝ)‖ ^ 2) / 2 = 37 / 8
    norm_num
  have hconj :
      moreauEnv 1 (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f) x = 2 := by
    have hdec := moreau_conjugate_decomp_one hf x
    linarith
  exact ⟨hf, hprox, hmoreau, hconj⟩

end Witnesses

end Optimization.ProxMoreau
