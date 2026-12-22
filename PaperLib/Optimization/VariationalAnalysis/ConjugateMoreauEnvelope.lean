module

public import PaperLib.Optimization.VariationalAnalysis.MoreauInverse
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import PaperLib.Analysis.Variational.InfimalConvolution
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Conjugate Duality Between Quadratic Augmentation and Moreau–Yosida Regularization

Duality on a real Hilbert space `H` between quadratic augmentation of a proper lower semicontinuous
convex functional $\Omega_0 \in \Gamma_0(H)$,
$$(\Omega_0 + \tfrac{q}{2}\|\cdot\|^2)(x) = \Omega_0(x) + \tfrac{q}{2}\|x\|^2,$$
and the Moreau–Yosida envelope of its Legendre–Fenchel conjugate $P := \Omega_0^\star$:

- **Quadratic augmentation (`quadAugment`)**: properness, lower semicontinuity, epigraphical
  convexity, and $q$-strong convexity (`IsStronglyConvexWith`, `IsStronglyConvexEReal`) of
  `quadAugment Ω₀ q` for $q \ge 0$ (`isGammaZero_quadAugment`).
- **Conjugate–Moreau duality (`fenchelConjugate_quadAugment_eq_moreauYosida`)**: for every
  $\Omega_0 \in \Gamma_0(H)$ and $q > 0$,
  $$(\Omega_0 + \tfrac{q}{2}\|\cdot\|^2)^\star = e_q(\Omega_0^\star),$$
  yielding global finiteness, global Fréchet differentiability, $q^{-1}$-Lipschitz gradient, and
  $q$-cocoercivity of the gradient for all $q > 0$, and extending to $q \ge 0$ whenever $P$ is
  everywhere finite and differentiable.
- **Gradient–proximal optimality (`gradient_fenchelConjugate_quadAugment_eq`,
  `gradient_fenchelConjugate_quadAugment_iff`, `isMin_unique_quadAugment_moreau`)**: writing
  $x = \nabla (\Omega_0 + \tfrac{q}{2}\|\cdot\|^2)^\star(y)$ and $w = y - q x$, one has
  $w = \mathrm{prox}_{q P}(y)$, $x = \nabla P(w)$ (the unique solution to $x = \nabla P(y - q x)$
  for $q \ge 0$), and $w$ is the unique strict global minimizer of
  $u \mapsto P(u) + \frac{1}{2q}\|y - u\|^2$ with minimum value
  $(\Omega_0 + \tfrac{q}{2}\|\cdot\|^2)^\star(y)$.
- **Hilbert-space witnesses and boundary separation**: explicit quadratic evaluation
  (`fenchelConjugate_quadAugment_half_norm_sq`) and necessity of differentiability of $P$ at the
  $q = 0$ boundary (`exists_isGammaZero_fenchelConjugate_not_differentiableAt_zero_smooth_pos`).

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorem 16.4 and
  Theorem 26.3.
- J.-J. Moreau, *Proximité et dualité dans un espace hilbertien*, Bull. Soc. Math. France 93
  (1965), 273–299.
* Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$
  Balls*, arXiv:2610.36097 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Private `EReal` and lower-semicontinuity helpers -/

section Helpers

private lemma ereal_add_coe_sub_coe (u : EReal) (r : ℝ) :
    (u + (r : EReal)) - (r : EReal) = u := by
  cases u with
  | bot => simp
  | top => simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_sub, add_sub_cancel_right]

private lemma ereal_add_coe_add_neg_coe (u : EReal) (r : ℝ) :
    (u + (r : EReal)) + ((-r : ℝ) : EReal) = u := by
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

private lemma ereal_add_coe_ne_bot_iff (u : EReal) (r : ℝ) :
    u + (r : EReal) ≠ ⊥ ↔ u ≠ ⊥ := by
  cases u with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_add]; simp

private lemma ereal_add_coe_ne_top_iff (u : EReal) (r : ℝ) :
    u + (r : EReal) ≠ ⊤ ↔ u ≠ ⊤ := by
  cases u with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_add]; simp

private lemma lsc_add_coe_of_continuous {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hf : LowerSemicontinuous f) {g : X → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage] at hf ⊢
  intro t
  cases t with
  | bot =>
    have h_eq : ((fun x ↦ f x + (g x : EReal)) ⁻¹' Ioi ⊥) = f ⁻¹' Ioi ⊥ := by
      ext x
      simp only [mem_preimage, mem_Ioi, bot_lt_iff_ne_bot, ne_eq, ereal_add_coe_ne_bot_iff]
    rw [h_eq]
    exact hf ⊥
  | top =>
    have h_eq : ((fun x ↦ f x + (g x : EReal)) ⁻¹' Ioi ⊤) = ∅ := by
      ext x; simp
    rw [h_eq]
    exact isOpen_empty
  | coe t₀ =>
    have h_eq : ((fun x ↦ f x + (g x : EReal)) ⁻¹' Ioi (t₀ : EReal)) =
        ⋃ r : ℝ, (f ⁻¹' Ioi (r : EReal)) ∩ {x : X | t₀ < r + g x} := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      cases f x with
      | bot => simp
      | top =>
        simp only [EReal.top_add_coe, EReal.coe_lt_top, true_iff]
        exact ⟨|t₀ - g x| + 1, trivial, by linarith [le_abs_self (t₀ - g x)]⟩
      | coe v =>
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        simp only [EReal.coe_lt_coe_iff]
        exact ⟨fun h ↦ ⟨(t₀ - g x + v) / 2, by linarith, by linarith⟩,
          fun ⟨r, hr1, hr2⟩ ↦ by linarith⟩
    rw [h_eq]
    exact isOpen_iUnion fun r ↦
      (hf (r : EReal)).inter (isOpen_lt continuous_const (continuous_const.add hg))

end Helpers

/-! ### 1. Quadratic Augmentation and Regularity -/

section QuadAugmentBasic

/-- Quadratic augmentation of an extended-real functional `Ω₀ : H → EReal` with parameter
`q : ℝ`: `quadAugment Ω₀ q x = Ω₀ x + (((q / 2) * ‖x‖ ^ 2 : ℝ) : EReal)`. -/
@[expose] def quadAugment {H : Type*} [Norm H] (Ω₀ : H → EReal) (q : ℝ) (x : H) : EReal :=
  Ω₀ x + (((q / 2) * ‖x‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `VariationalAnalysis.quadAugment`. -/
theorem quadAugment_def {H : Type*} [Norm H] (Ω₀ : H → EReal) (q : ℝ) :
    quadAugment Ω₀ q = fun x ↦ Ω₀ x + (((q / 2) * ‖x‖ ^ 2 : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `VariationalAnalysis.quadAugment`. -/
@[simp, grind =]
theorem quadAugment_apply {H : Type*} [Norm H] (Ω₀ : H → EReal) (q : ℝ) (x : H) :
    quadAugment Ω₀ q x = Ω₀ x + (((q / 2) * ‖x‖ ^ 2 : ℝ) : EReal) :=
  rfl

/-- Quadratic augmentation with `q = 0` leaves `Ω₀` unchanged. -/
@[simp]
theorem quadAugment_zero {H : Type*} [Norm H] (Ω₀ : H → EReal) :
    quadAugment Ω₀ 0 = Ω₀ := by
  ext x
  simp

/-- `quadAugment Ω₀ q x ≠ ⊥` if and only if `Ω₀ x ≠ ⊥`. -/
theorem quadAugment_ne_bot_iff {H : Type*} [Norm H] {Ω₀ : H → EReal} {q : ℝ} {x : H} :
    quadAugment Ω₀ q x ≠ ⊥ ↔ Ω₀ x ≠ ⊥ := by
  rw [quadAugment_apply]
  exact ereal_add_coe_ne_bot_iff (Ω₀ x) ((q / 2) * ‖x‖ ^ 2)

/-- `quadAugment Ω₀ q x ≠ ⊤` if and only if `Ω₀ x ≠ ⊤`. -/
theorem quadAugment_ne_top_iff {H : Type*} [Norm H] {Ω₀ : H → EReal} {q : ℝ} {x : H} :
    quadAugment Ω₀ q x ≠ ⊤ ↔ Ω₀ x ≠ ⊤ := by
  rw [quadAugment_apply]
  exact ereal_add_coe_ne_top_iff (Ω₀ x) ((q / 2) * ‖x‖ ^ 2)

/-- `quadAugment Ω₀ q` is proper if and only if `Ω₀` is proper. -/
theorem isProper_quadAugment_iff {H : Type*} [Norm H] {Ω₀ : H → EReal} {q : ℝ} :
    TauCeti.IsProper (quadAugment Ω₀ q) ↔ TauCeti.IsProper Ω₀ := by
  simp only [TauCeti.isProper_iff, quadAugment_ne_bot_iff, quadAugment_ne_top_iff]

end QuadAugmentBasic

section QuadAugmentConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `quadAugment Ω₀ q` is `q`-strongly convex (`IsStronglyConvexWith q`) if and only if `Ω₀`
has convex real epigraph. -/
theorem isStronglyConvexWith_quadAugment_iff {Ω₀ : H → EReal} {q : ℝ} :
    IsStronglyConvexWith q (quadAugment Ω₀ q) ↔ Convex ℝ {p : H × ℝ | Ω₀ p.1 ≤ p.2} := by
  rw [isStronglyConvexWith_iff]
  have hset :
      {p : H × ℝ | quadAugment Ω₀ q p.1 - (((q / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
        {p : H × ℝ | Ω₀ p.1 ≤ p.2} := by
    ext p
    simp only [mem_ofPred_eq, quadAugment_apply]
    rw [ereal_add_coe_sub_coe]
  rw [hset]

/-- `quadAugment Ω₀ q` satisfies `IsStronglyConvexEReal q` if and only if `Ω₀` has convex real
epigraph. -/
theorem isStronglyConvexEReal_quadAugment_iff {Ω₀ : H → EReal} {q : ℝ} :
    IsStronglyConvexEReal q (quadAugment Ω₀ q) ↔ Convex ℝ {p : H × ℝ | Ω₀ p.1 ≤ p.2} := by
  rw [isStronglyConvexEReal_iff]
  have hset :
      {p : H × ℝ | quadAugment Ω₀ q p.1 + ((-((q / 2) * ‖p.1‖ ^ 2) : ℝ) : EReal) ≤ p.2} =
        {p : H × ℝ | Ω₀ p.1 ≤ p.2} := by
    ext p
    simp only [mem_ofPred_eq, quadAugment_apply]
    rw [ereal_add_coe_add_neg_coe]
  rw [hset]

/-- Whenever `Ω₀` has convex real epigraph, `quadAugment Ω₀ q` is `q`-strongly convex. -/
theorem isStronglyConvexWith_quadAugment {Ω₀ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | Ω₀ p.1 ≤ p.2}) (q : ℝ) :
    IsStronglyConvexWith q (quadAugment Ω₀ q) :=
  isStronglyConvexWith_quadAugment_iff.2 hconv

/-- For `0 ≤ q`, quadratic augmentation preserves convexity of the real epigraph. -/
theorem convex_epigraph_quadAugment {Ω₀ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | Ω₀ p.1 ≤ p.2}) {q : ℝ} (hq : 0 ≤ q) :
    Convex ℝ {p : H × ℝ | quadAugment Ω₀ q p.1 ≤ p.2} :=
  (isStronglyConvexWith_quadAugment hconv q).convex_epigraph hq

omit [InnerProductSpace ℝ H] in
/-- Quadratic augmentation preserves lower semicontinuity. -/
theorem lowerSemicontinuous_quadAugment {Ω₀ : H → EReal} (hlsc : LowerSemicontinuous Ω₀)
    (q : ℝ) : LowerSemicontinuous (quadAugment Ω₀ q) := by
  rw [quadAugment_def]
  exact lsc_add_coe_of_continuous hlsc (continuous_const.mul (continuous_norm.pow 2))

/-- For `0 ≤ q`, quadratic augmentation preserves membership in $\Gamma_0(H)$. -/
theorem isGammaZero_quadAugment {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀) {q : ℝ} (hq : 0 ≤ q) :
    IsGammaZero (quadAugment Ω₀ q) :=
  ⟨isProper_quadAugment_iff.2 hΩ.1, convex_epigraph_quadAugment hΩ.2.1 hq,
    lowerSemicontinuous_quadAugment hΩ.2.2 q⟩

end QuadAugmentConvexity

/-! ### 2. Conjugate–Moreau Duality -/

section ConjugateMoreauDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Conjugate–Moreau duality**: for $\Omega_0 \in \Gamma_0(H)$ and $q > 0$, the
Legendre–Fenchel conjugate of `quadAugment Ω₀ q` coincides with the $q$-Moreau–Yosida
regularization of $\Omega_0^\star$:
`fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) =
  moreauYosida (fenchelConjugate (innerₗ H) Ω₀) ⟨q, hq.le⟩`. -/
theorem fenchelConjugate_quadAugment_eq_moreauYosida {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    {q : ℝ} (hq : 0 < q) :
    TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) =
      TauCeti.moreauYosida (TauCeti.fenchelConjugate (innerₗ H) Ω₀) ⟨q, hq.le⟩ := by
  let τ : ℝ≥0 := ⟨q, hq.le⟩
  have hτ : 0 < τ := NNReal.coe_lt_coe.1 hq
  let P : H → EReal := TauCeti.fenchelConjugate (innerₗ H) Ω₀
  let K : H → EReal := fun z ↦ (((‖z‖ ^ 2 / (2 * q) : ℝ) : EReal))
  have hP_gamma : IsGammaZero P := isGammaZero_fenchelConjugate hΩ
  have hK_prop : TauCeti.IsProper K := TauCeti.isProper_coe _
  have hmy_ic : TauCeti.moreauYosida P τ = TauCeti.infimalConv P K :=
    funext fun y ↦ TauCeti.moreauYosida_eq_infimalConv P hτ y
  have hP_conj : TauCeti.fenchelConjugate (innerₗ H) P = Ω₀ :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hΩ.2.1 hΩ.2.2 hΩ.1.ne_bot
  have hK_conj : TauCeti.fenchelConjugate (innerₗ H) K =
      fun x ↦ (((q / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by
    have hK_eq : K = fun z ↦ (((q⁻¹ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
      ext z; dsimp [K]; congr 1; ring
    rw [hK_eq]
    ext x
    rw [TauCeti.fenchelConjugate_half_mul_norm_sq (inv_pos.2 hq) x, EReal.coe_eq_coe_iff]
    field_simp [hq.ne']
  have hconj_my : TauCeti.fenchelConjugate (innerₗ H) (TauCeti.moreauYosida P τ) =
      quadAugment Ω₀ q := by
    ext x
    rw [hmy_ic, TauCeti.fenchelConjugate_infimalConv (innerₗ H) hP_gamma.1 hK_prop x, hP_conj,
      hK_conj, quadAugment_apply]
  have hmy_gamma : IsGammaZero (TauCeti.moreauYosida P τ) :=
    isGammaZero_moreauYosida hP_gamma hτ
  rw [← hconj_my]
  exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hmy_gamma.2.1 hmy_gamma.2.2
    hmy_gamma.1.ne_bot

/-- For $\Omega_0 \in \Gamma_0(H)$ and $q > 0$, the real representative of the conjugate of
`quadAugment Ω₀ q` equals the real Moreau–Yosida envelope of $\Omega_0^\star$. -/
theorem toReal_fenchelConjugate_quadAugment_eq_moreauEnvelope {Ω₀ : H → EReal}
    (hΩ : IsGammaZero Ω₀) {q : ℝ} (hq : 0 < q) (y : H) :
    (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) y).toReal =
      TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ H) Ω₀) ⟨q, hq.le⟩ y := by
  let τ : ℝ≥0 := ⟨q, hq.le⟩
  exact (congrArg EReal.toReal
    (congrFun (fenchelConjugate_quadAugment_eq_moreauYosida hΩ hq) y)).trans
    (TauCeti.moreauEnvelope_def (TauCeti.fenchelConjugate (innerₗ H) Ω₀) τ y).symm

omit [CompleteSpace H] in
/-- For every $\Omega_0 \in \Gamma_0(H)$ and any $q : \mathbb{R}$, the conjugate of
`quadAugment Ω₀ q` never takes the value `⊥`. -/
theorem fenchelConjugate_quadAugment_ne_bot {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    (q : ℝ) (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) y ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := (isProper_quadAugment_iff (q := q)).2 hΩ.1 |>.exists_ne_top
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ H) hx₀ y

/-- For $\Omega_0 \in \Gamma_0(H)$ and $q > 0$, the conjugate of `quadAugment Ω₀ q` is
everywhere finite (`≠ ⊤`). -/
theorem fenchelConjugate_quadAugment_ne_top_pos {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    {q : ℝ} (hq : 0 < q) (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) y ≠ ⊤ := by
  have hτ : (0 : ℝ≥0) < ⟨q, hq.le⟩ := NNReal.coe_lt_coe.1 hq
  rw [fenchelConjugate_quadAugment_eq_moreauYosida hΩ hq]
  exact TauCeti.moreauYosida_ne_top_of_isProper (isGammaZero_fenchelConjugate hΩ).1 hτ y

/-- For $\Omega_0 \in \Gamma_0(H)$ and $q \ge 0$, if $\Omega_0^\star$ is everywhere finite, then
`(quadAugment Ω₀ q)⋆` is also everywhere finite. -/
theorem fenchelConjugate_quadAugment_ne_top {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    (hP_fin : ∀ u : H, TauCeti.fenchelConjugate (innerₗ H) Ω₀ u ≠ ⊤)
    {q : ℝ} (hq : 0 ≤ q) (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) y ≠ ⊤ := by
  rcases eq_or_lt_of_le hq with rfl | hpos
  · simpa [quadAugment_zero] using hP_fin y
  · exact fenchelConjugate_quadAugment_ne_top_pos hΩ hpos y

/-- Explicit Fréchet gradient of `y ↦ ((quadAugment Ω₀ q)⋆ y).toReal` for $q > 0$ in terms of
the proximal map of $\Omega_0^\star$. -/
theorem hasGradientAt_fenchelConjugate_quadAugment_pos {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    {q : ℝ} (hq : 0 < q) (y : H) :
    HasGradientAt
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal)
      (q⁻¹ • (y - TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) Ω₀) ⟨q, hq.le⟩ y))
      y := by
  let P : H → EReal := TauCeti.fenchelConjugate (innerₗ H) Ω₀
  let τ : ℝ≥0 := ⟨q, hq.le⟩
  have hτ : 0 < τ := NNReal.coe_lt_coe.1 hq
  have hP := isGammaZero_fenchelConjugate hΩ
  have hfun : (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) =
      TauCeti.moreauEnvelope P τ :=
    funext fun z ↦ toReal_fenchelConjugate_quadAugment_eq_moreauEnvelope hΩ hq z
  rw [hfun]
  exact TauCeti.hasGradientAt_moreauEnvelope hP.1 hP.2.1 hP.2.2 hτ y

/-- For $\Omega_0 \in \Gamma_0(H)$ and $q > 0$, `y ↦ ((quadAugment Ω₀ q)⋆ y).toReal` is
globally Fréchet differentiable on `H`. -/
theorem differentiable_fenchelConjugate_quadAugment_pos {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    {q : ℝ} (hq : 0 < q) :
    Differentiable ℝ
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) :=
  fun y ↦ (hasGradientAt_fenchelConjugate_quadAugment_pos hΩ hq y).differentiableAt

/-- For $\Omega_0 \in \Gamma_0(H)$ and $q \ge 0$, if `u ↦ (Ω₀⋆ u).toReal` is differentiable on
`H`, then `z ↦ ((quadAugment Ω₀ q)⋆ z).toReal` is differentiable on `H`. -/
theorem differentiable_fenchelConjugate_quadAugment {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    (hP_diff : Differentiable ℝ (fun u ↦ (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal))
    {q : ℝ} (hq : 0 ≤ q) :
    Differentiable ℝ
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) := by
  rcases eq_or_lt_of_le hq with rfl | hpos
  · simpa [quadAugment_zero] using hP_diff
  · exact differentiable_fenchelConjugate_quadAugment_pos hΩ hpos

/-- For $\Omega_0 \in \Gamma_0(H)$ and $q \ge 0$, if `u ↦ (Ω₀⋆ u).toReal` is differentiable on
`H`, then `z ↦ ((quadAugment Ω₀ q)⋆ z).toReal` has Fréchet gradient given by `gradient` at every
`y : H`. -/
theorem hasGradientAt_fenchelConjugate_quadAugment {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    (hP_diff : Differentiable ℝ (fun u ↦ (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal))
    {q : ℝ} (hq : 0 ≤ q) (y : H) :
    HasGradientAt
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal)
      (gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) y)
      y :=
  (differentiable_fenchelConjugate_quadAugment hΩ hP_diff hq y).hasGradientAt

end ConjugateMoreauDuality

/-! ### 3. Gradient–Proximal Identification and Unique Quadratic Minimality -/

section GradientProximal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proximal recovery for $q > 0$:
$\mathrm{prox}_{q \Omega_0^\star}(y) = y - q \nabla (\Omega_0 + \tfrac{q}{2}\|\cdot\|^2)^\star(y)$.
-/
theorem proximalMap_fenchelConjugate_eq_sub_smul_gradient {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    {q : ℝ} (hq : 0 < q) (y : H) :
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) Ω₀) ⟨q, hq.le⟩ y =
      y - q • gradient
        (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) y := by
  have hgrad := (hasGradientAt_fenchelConjugate_quadAugment_pos hΩ hq y).gradient
  rw [hgrad, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  abel

/-- For $q > 0$, the gradient $x = \nabla (\Omega_0 + \tfrac{q}{2}\|\cdot\|^2)^\star(y)$ is a
subgradient of $\Omega_0^\star$ at $w = y - q x$. -/
theorem gradient_fenchelConjugate_quadAugment_mem_subdifferential {Ω₀ : H → EReal}
    (hΩ : IsGammaZero Ω₀) {q : ℝ} (hq : 0 < q) (y : H) :
    let x :=
      gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) y
    x ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) Ω₀) (y - q • x) := by
  intro x
  let τ : ℝ≥0 := ⟨q, hq.le⟩
  have hτ : 0 < τ := NNReal.coe_lt_coe.1 hq
  have hgrad : x =
      q⁻¹ • (y - TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) Ω₀) τ y) :=
    (hasGradientAt_fenchelConjugate_quadAugment_pos hΩ hq y).gradient
  have hw : y - q • x =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) Ω₀) τ y :=
    (proximalMap_fenchelConjugate_eq_sub_smul_gradient hΩ hq y).symm
  have hP := isGammaZero_fenchelConjugate hΩ
  rw [hw, hgrad]
  exact TauCeti.smul_sub_proximalMap_mem_subdifferential hP.1 hP.2.1 hP.2.2 hτ y

/-- **Gradient fixed-point equation**: for $\Omega_0 \in \Gamma_0(H)$ with everywhere finite and
differentiable conjugate $P = \Omega_0^\star$, and for every $q \ge 0$ and $y : H$, writing
$x = \nabla (\Omega_0 + \tfrac{q}{2}\|\cdot\|^2)^\star(y)$, one has $x = \nabla P(y - q x)$. -/
theorem gradient_fenchelConjugate_quadAugment_eq {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    (hP_fin : ∀ u : H, TauCeti.fenchelConjugate (innerₗ H) Ω₀ u ≠ ⊤)
    (hP_diff : Differentiable ℝ (fun u ↦ (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal))
    {q : ℝ} (hq : 0 ≤ q) (y : H) :
    let x :=
      gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) y
    x = gradient (fun u ↦ (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal) (y - q • x) := by
  intro x
  rcases eq_or_lt_of_le hq with rfl | hpos
  · simp [x, quadAugment_zero]
  · have hmem := gradient_fenchelConjugate_quadAugment_mem_subdifferential hΩ hpos y
    change x ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) Ω₀)
      (y - q • x) at hmem
    exact (TauCeti.gradient_toReal_eq_of_mem_subdifferential hmem
      (Filter.Eventually.of_forall hP_fin) (hP_diff (y - q • x))).symm

/-- **Unique characterization of the conjugate gradient**: for $q \ge 0$, $x$ equals
$\nabla (\Omega_0 + \tfrac{q}{2}\|\cdot\|^2)^\star(y)$ if and only if $x$ satisfies the implicit
gradient equation $x = \nabla P(y - q x)$. -/
theorem gradient_fenchelConjugate_quadAugment_iff {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    (hP_fin : ∀ u : H, TauCeti.fenchelConjugate (innerₗ H) Ω₀ u ≠ ⊤)
    (hP_diff : Differentiable ℝ (fun u ↦ (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal))
    {q : ℝ} (hq : 0 ≤ q) (y x : H) :
    x = gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) y ↔
      x = gradient (fun u ↦ (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal) (y - q • x) := by
  refine ⟨fun hx ↦ hx ▸ gradient_fenchelConjugate_quadAugment_eq hΩ hP_fin hP_diff hq y, ?_⟩
  intro hfix
  rcases eq_or_lt_of_le hq with rfl | hpos
  · simpa [quadAugment_zero] using hfix
  · let P : H → EReal := TauCeti.fenchelConjugate (innerₗ H) Ω₀
    let τ : ℝ≥0 := ⟨q, hpos.le⟩
    have hτ : 0 < τ := NNReal.coe_lt_coe.1 hpos
    have hP := isGammaZero_fenchelConjugate hΩ
    have hsub_grad :
        gradient (fun u ↦ (P u).toReal) (y - q • x) ∈
          TauCeti.subdifferential (innerₗ H) P (y - q • x) :=
      TauCeti.gradient_toReal_mem_subdifferential hP.2.1 hP.1.ne_bot (hP_fin _) (hP_diff _)
    have hτ_coe : (τ : ℝ) = q := rfl
    have hsub_x :
        ((τ : ℝ)⁻¹ • (y - (y - q • x))) ∈ TauCeti.subdifferential (innerₗ H) P (y - q • x) := by
      have hsmul : (τ : ℝ)⁻¹ • (y - (y - q • x)) = x := by
        rw [hτ_coe, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      have hfix' : x = gradient (fun u ↦ (P u).toReal) (y - q • x) := hfix
      rw [← hfix'] at hsub_grad
      rw [hsmul]
      exact hsub_grad
    have hres : y - q • x ∈ TauCeti.moreauYosidaResolvent P τ y :=
      (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hP.1 hP.2.1 hτ).2 hsub_x
    have hprox : y - q • x = TauCeti.proximalMap P τ y :=
      (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hP.1 hP.2.1 hP.2.2 hτ).2 hres
    rw [proximalMap_fenchelConjugate_eq_sub_smul_gradient hΩ hpos y] at hprox
    exact smul_right_injective H hpos.ne' (sub_right_inj.1 hprox)

/-- Attainment value for the Moreau–Yosida variational representation of `(quadAugment Ω₀ q)⋆`
($q > 0$): writing $w = y - q \nabla (\Omega_0 + \tfrac{q}{2}\|\cdot\|^2)^\star(y)$,
`((quadAugment Ω₀ q)⋆ y).toReal = (Ω₀⋆ w).toReal + ‖y - w‖ ^ 2 / (2 * q)`. -/
theorem toReal_fenchelConjugate_quadAugment_eq {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    {q : ℝ} (hq : 0 < q) (y : H) :
    let x :=
      gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) y
    let w := y - q • x
    (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) y).toReal =
      (TauCeti.fenchelConjugate (innerₗ H) Ω₀ w).toReal + ‖y - w‖ ^ 2 / (2 * q) := by
  intro x w
  let τ : ℝ≥0 := ⟨q, hq.le⟩
  have hτ : 0 < τ := NNReal.coe_lt_coe.1 hq
  have hP := isGammaZero_fenchelConjugate hΩ
  have hw : w = TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) Ω₀) τ y :=
    (proximalMap_fenchelConjugate_eq_sub_smul_gradient hΩ hq y).symm
  rw [toReal_fenchelConjugate_quadAugment_eq_moreauEnvelope hΩ hq y, hw]
  exact TauCeti.moreauEnvelope_eq_toReal_add_div hP.1 hP.2.1 hP.2.2 hτ y

/-- Extended-real strict quadratic minimality at $w = y - q \nabla (\Omega_0 +
\tfrac{q}{2}\|\cdot\|^2)^\star(y)$ ($q > 0$) without needing global finiteness of $\Omega_0^\star$:
for every $u \ne w$,
`Ω₀⋆ w + ‖y - w‖ ^ 2 / (2 * q) < Ω₀⋆ u + ‖y - u‖ ^ 2 / (2 * q)` in `EReal`. -/
theorem fenchelConjugate_quadAugment_lt_add_div_of_ne {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    {q : ℝ} (hq : 0 < q) (y : H) :
    let x :=
      gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) y
    let w := y - q • x
    ∀ u : H, u ≠ w →
      TauCeti.fenchelConjugate (innerₗ H) Ω₀ w + ((‖y - w‖ ^ 2 / (2 * q) : ℝ) : EReal) <
        TauCeti.fenchelConjugate (innerₗ H) Ω₀ u + ((‖y - u‖ ^ 2 / (2 * q) : ℝ) : EReal) := by
  intro x w u hu
  let P : H → EReal := TauCeti.fenchelConjugate (innerₗ H) Ω₀
  let τ : ℝ≥0 := ⟨q, hq.le⟩
  have hτ : 0 < τ := NNReal.coe_lt_coe.1 hq
  have hP := isGammaZero_fenchelConjugate hΩ
  have hw : w = TauCeti.proximalMap P τ y :=
    (proximalMap_fenchelConjugate_eq_sub_smul_gradient hΩ hq y).symm
  have hle := TauCeti.apply_proximalMap_add_add_le_apply_add hP.1 hP.2.1 hP.2.2 hτ y u
  rw [← hw] at hle
  have hPw_top : P w ≠ ⊤ := by
    rw [hw]; exact TauCeti.apply_proximalMap_ne_top hP.1 hP.2.1 hP.2.2 hτ y
  have hPw_bot : P w ≠ ⊥ := hP.1.ne_bot w
  have hpos : 0 < ‖u - w‖ ^ 2 / (2 * q) :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu))) (by positivity)
  have hlt : P w + ((‖y - w‖ ^ 2 / (2 * q) : ℝ) : EReal) <
      P w + ((‖y - w‖ ^ 2 / (2 * q) : ℝ) : EReal) + ((‖u - w‖ ^ 2 / (2 * q) : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hPw_top hPw_bot, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  exact hlt.trans_le hle

/-- Real-valued strict quadratic minimality against any point `u ≠ w` where `Ω₀⋆ u ≠ ⊤`
($q > 0$). -/
theorem toReal_fenchelConjugate_quadAugment_lt_of_ne {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    {q : ℝ} (hq : 0 < q) (y : H) :
    let x :=
      gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) y
    let w := y - q • x
    ∀ u : H, TauCeti.fenchelConjugate (innerₗ H) Ω₀ u ≠ ⊤ → u ≠ w →
      (TauCeti.fenchelConjugate (innerₗ H) Ω₀ w).toReal + ‖y - w‖ ^ 2 / (2 * q) <
        (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal + ‖y - u‖ ^ 2 / (2 * q) := by
  intro x w u hu_top hu_ne
  let P : H → EReal := TauCeti.fenchelConjugate (innerₗ H) Ω₀
  let τ : ℝ≥0 := ⟨q, hq.le⟩
  have hτ : 0 < τ := NNReal.coe_lt_coe.1 hq
  have hP := isGammaZero_fenchelConjugate hΩ
  have hw : w = TauCeti.proximalMap P τ y :=
    (proximalMap_fenchelConjugate_eq_sub_smul_gradient hΩ hq y).symm
  have hle := TauCeti.moreauEnvelope_add_div_le_toReal_add_div hP.1 hP.2.1 hP.2.2 hτ y hu_top
  have heq := TauCeti.moreauEnvelope_eq_toReal_add_div hP.1 hP.2.1 hP.2.2 hτ y
  have hτ_coe : (τ : ℝ) = q := rfl
  rw [heq, ← hw, hτ_coe] at hle
  have hpos : 0 < ‖u - w‖ ^ 2 / (2 * q) :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne))) (by positivity)
  linarith

/-- **Unique variational minimizer characterization**: for $\Omega_0 \in \Gamma_0(H)$ with
everywhere finite conjugate $P = \Omega_0^\star$ and $q > 0$, writing
$x = \nabla (\Omega_0 + \tfrac{q}{2}\|\cdot\|^2)^\star(y)$ and $w = y - q x$, the point $w$
attains `(quadAugment Ω₀ q)⋆ y` and is the unique strict global minimizer of
`u ↦ (P u).toReal + ‖y - u‖ ^ 2 / (2 * q)` on `H`. -/
theorem isMin_unique_quadAugment_moreau {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀)
    (hP_fin : ∀ u : H, TauCeti.fenchelConjugate (innerₗ H) Ω₀ u ≠ ⊤)
    {q : ℝ} (hq : 0 < q) (y : H) :
    let x :=
      gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) y
    let w := y - q • x
    (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) y).toReal =
        (TauCeti.fenchelConjugate (innerₗ H) Ω₀ w).toReal + ‖y - w‖ ^ 2 / (2 * q) ∧
      IsMinOn (fun u ↦ (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal + ‖y - u‖ ^ 2 / (2 * q))
        Set.univ w ∧
      ∀ u : H, u ≠ w →
        (TauCeti.fenchelConjugate (innerₗ H) Ω₀ w).toReal + ‖y - w‖ ^ 2 / (2 * q) <
          (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal + ‖y - u‖ ^ 2 / (2 * q) := by
  intro x w
  refine ⟨toReal_fenchelConjugate_quadAugment_eq hΩ hq y, ?_, fun u hu ↦
    toReal_fenchelConjugate_quadAugment_lt_of_ne hΩ hq y u (hP_fin u) hu⟩
  rw [isMinOn_univ_iff]
  intro u
  rcases eq_or_ne u w with rfl | hne
  · exact le_rfl
  · exact (toReal_fenchelConjugate_quadAugment_lt_of_ne hΩ hq y u (hP_fin u) hne).le

end GradientProximal

/-! ### 4. Strong Smoothness, Lipschitz Gradient, and Cocoercivity -/

section SmoothnessAndCocoercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isProperPotential_quadAugment {Ω₀ : H → EReal} (hΩ : IsGammaZero Ω₀) (q : ℝ) :
    IsProperPotential (quadAugment Ω₀ q) :=
  have hp := (isProper_quadAugment_iff (q := q)).2 hΩ.1
  isProperPotential_iff.2 ⟨hp.ne_bot, hp.exists_ne_top⟩

/-- For $\Omega_0 \in \Gamma_0(H)$ and $q > 0$, `(quadAugment Ω₀ q)⋆` is $q^{-1}$-strongly
smooth (`IsStronglySmoothWith q⁻¹`). -/
theorem isStronglySmoothWith_fenchelConjugate_quadAugment {Ω₀ : H → EReal}
    (hΩ : IsGammaZero Ω₀) {q : ℝ} (hq : 0 < q) :
    IsStronglySmoothWith q⁻¹ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q)) := by
  have hq_gamma := isGammaZero_quadAugment hΩ hq.le
  have hsc := isStronglyConvexWith_quadAugment hΩ.2.1 q
  exact (isStronglyConvexWith_iff_isStronglySmoothWith_fenchelConjugate
    (isProperPotential_quadAugment hΩ q) hq_gamma.2.1 hq_gamma.2.2 hq).1 hsc

/-- For $\Omega_0 \in \Gamma_0(H)$ and $q > 0$, `y ↦ ((quadAugment Ω₀ q)⋆ y).toReal` has
$q^{-1}$-Lipschitz Fréchet gradient. -/
theorem hasLipschitzGrad_fenchelConjugate_quadAugment {Ω₀ : H → EReal}
    (hΩ : IsGammaZero Ω₀) {q : ℝ} (hq : 0 < q) :
    TauCeti.HasLipschitzGrad q⁻¹
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) y).toReal)
      (gradient (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) y).toReal)) := by
  have hq_gamma := isGammaZero_quadAugment hΩ hq.le
  have hsc := isStronglyConvexWith_quadAugment hΩ.2.1 q
  exact (isStronglyConvexWith_fenchelConjugate_gradient_spec
    (isProperPotential_quadAugment hΩ q) hq_gamma.2.1 hq_gamma.2.2 hq hsc).2.2.1

/-- For $\Omega_0 \in \Gamma_0(H)$ and $q > 0$, the gradient map
`y ↦ gradient (fun z ↦ ((quadAugment Ω₀ q)⋆ z).toReal) y` is $q$-cocoercive. -/
theorem isCocoercive_gradient_fenchelConjugate_quadAugment {Ω₀ : H → EReal}
    (hΩ : IsGammaZero Ω₀) {q : ℝ} (hq : 0 < q) :
    IsCocoercive q
      (gradient (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) y).toReal)) := by
  have hq_gamma := isGammaZero_quadAugment hΩ hq.le
  have hsc := isStronglyConvexWith_quadAugment hΩ.2.1 q
  exact (isStronglyConvexWith_fenchelConjugate_gradient_spec
    (isProperPotential_quadAugment hΩ q) hq_gamma.2.1 hq_gamma.2.2 hq hsc).2.2.2.2.1

end SmoothnessAndCocoercivity

/-! ### 5. Hilbert-Space Witnesses and Boundary Separation -/

section Witnesses

private lemma hasFDerivAt_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (x : H) :
    HasFDerivAt (fun z : H ↦ c * (‖z‖ ^ 2 / 2)) (innerSL ℝ (c • x)) x := by
  have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (c / 2)
  have hfun : (fun z : H ↦ (c / 2) * ‖z‖ ^ 2) = fun z : H ↦ c * (‖z‖ ^ 2 / 2) := by
    ext z; ring
  rw [hfun] at hd
  refine hd.congr_fderiv ?_
  ext w
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_smul_left]
  ring

private lemma gradient_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) (x : H) :
    gradient (fun z : H ↦ c * (‖z‖ ^ 2 / 2)) x = c • x := by
  have hg : HasGradientAt (fun z : H ↦ c * (‖z‖ ^ 2 / 2)) (c • x) x := by
    refine (hasFDerivAt_half_mul_norm_sq c x).congr_fderiv ?_
    ext w
    simp
  exact hg.gradient

/-- Explicit witness on any complete real inner product space `H`: taking
$\Omega_0(x) = \frac{1}{2}\|x\|^2$ (`IsGammaZero Ω₀`, with conjugate $P(u) = \frac{1}{2}\|u\|^2$
everywhere finite and differentiable) and any $q \ge 0$,
`(quadAugment Ω₀ q)⋆ y = ‖y‖ ^ 2 / (2 * (1 + q))`, its gradient at `y` is `(1 + q)⁻¹ • y`, and
`w = y - q • (1 + q)⁻¹ • y = (1 + q)⁻¹ • y` satisfies the gradient fixed-point equation. -/
theorem fenchelConjugate_quadAugment_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {q : ℝ} (hq : 0 ≤ q) (y : H) :
    let Ω₀ : H → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
    let Φq := TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q)
    let x := gradient (fun z ↦ (Φq z).toReal) y
    IsGammaZero Ω₀ ∧
      (∀ u : H, TauCeti.fenchelConjugate (innerₗ H) Ω₀ u = ((‖u‖ ^ 2 / 2 : ℝ) : EReal)) ∧
      Φq y = ((‖y‖ ^ 2 / (2 * (1 + q)) : ℝ) : EReal) ∧
      x = (1 + q)⁻¹ • y ∧
      y - q • x = (1 + q)⁻¹ • y := by
  intro Ω₀ Φq x
  have hΩ_gamma : IsGammaZero Ω₀ :=
    ⟨TauCeti.isProper_half_norm_sq, TauCeti.convex_epigraph_half_norm_sq,
      TauCeti.lowerSemicontinuous_half_norm_sq⟩
  have hP_eval : ∀ u : H,
      TauCeti.fenchelConjugate (innerₗ H) Ω₀ u = ((‖u‖ ^ 2 / 2 : ℝ) : EReal) := fun u ↦ by
    have hΩ_eq : Ω₀ = fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) := by
      ext z; dsimp [Ω₀]; congr 1; ring
    rw [hΩ_eq, TauCeti.fenchelConjugate_half_mul_norm_sq one_pos u, EReal.coe_eq_coe_iff]
    ring
  have hΦ_eval : ∀ z : H, Φq z = ((‖z‖ ^ 2 / (2 * (1 + q)) : ℝ) : EReal) := fun z ↦ by
    have hquad : quadAugment Ω₀ q = fun v : H ↦ ((((1 + q) / 2) * ‖v‖ ^ 2 : ℝ) : EReal) := by
      ext v; simp only [quadAugment_apply, Ω₀, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    dsimp [Φq]
    rw [hquad, TauCeti.fenchelConjugate_half_mul_norm_sq (by linarith) z, EReal.coe_eq_coe_iff]
    have hq1 : 1 + q ≠ 0 := by linarith
    field_simp [hq1]
  have htoReal : (fun z : H ↦ (Φq z).toReal) = fun z : H ↦ (1 + q)⁻¹ * (‖z‖ ^ 2 / 2) := by
    ext z
    rw [hΦ_eval z, EReal.toReal_coe]
    have hq1 : 1 + q ≠ 0 := by linarith
    field_simp [hq1]
  have hx : x = (1 + q)⁻¹ • y := by
    dsimp [x]
    rw [htoReal, gradient_half_mul_norm_sq]
  have hw : y - q • x = (1 + q)⁻¹ • y := by
    rw [hx, smul_smul]
    calc y - (q * (1 + q)⁻¹) • y = (1 : ℝ) • y - (q * (1 + q)⁻¹) • y := by rw [one_smul]
      _ = (1 - q * (1 + q)⁻¹) • y := (sub_smul _ _ y).symm
      _ = (1 + q)⁻¹ • y := by
          congr 1
          have hq1 : 1 + q ≠ 0 := by linarith
          field_simp [hq1]; ring
  exact ⟨hΩ_gamma, hP_eval, hΦ_eval y, hx, hw⟩

/-- Boundary necessity witness: on any nontrivial complete real inner product space `H`, there
exists $\Omega_0 \in \Gamma_0(H)$ whose conjugate $P = \Omega_0^\star$ is everywhere finite
(`∀ u, P u ≠ ⊤`) yet fails differentiability at `0`, while `(quadAugment Ω₀ q)⋆` is everywhere
differentiable for every `q > 0`. -/
theorem exists_isGammaZero_fenchelConjugate_not_differentiableAt_zero_smooth_pos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ Ω₀ : H → EReal, IsGammaZero Ω₀ ∧
      (∀ u : H, TauCeti.fenchelConjugate (innerₗ H) Ω₀ u ≠ ⊤) ∧
      ¬ DifferentiableAt ℝ (fun u ↦ (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal) 0 ∧
      ∀ q : ℝ, 0 < q →
        Differentiable ℝ
          (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (quadAugment Ω₀ q) z).toReal) := by
  let B : Set H := Metric.closedBall (0 : H) 1
  let Ω₀ : H → EReal := TauCeti.erealIndicator B
  have h0B : (0 : H) ∈ B := Metric.mem_closedBall_self zero_le_one
  have hΩ_gamma : IsGammaZero Ω₀ := by
    refine ⟨TauCeti.isProper_erealIndicator_iff.2 ⟨0, h0B⟩, ?_, ?_⟩
    · rw [TauCeti.convex_epigraph_erealIndicator_iff]
      exact convex_closedBall (0 : H) 1
    · rw [TauCeti.lowerSemicontinuous_erealIndicator_iff]
      exact Metric.isClosed_closedBall
  have hP_eval : ∀ u : H, TauCeti.fenchelConjugate (innerₗ H) Ω₀ u = (‖u‖ : EReal) := by
    intro u
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_
      by_cases hx : x ∈ B
      · rw [show Ω₀ x = 0 from TauCeti.erealIndicator_of_mem hx, sub_zero, innerₗ_apply_apply,
          EReal.coe_le_coe_iff]
        have hx_norm : ‖x‖ ≤ 1 := by simpa [B, dist_zero_right] using hx
        calc ⟪x, u⟫_ℝ ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
          _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hx_norm (norm_nonneg u)
          _ = ‖u‖ := one_mul _
      · rw [show Ω₀ x = ⊤ from TauCeti.erealIndicator_of_notMem hx, EReal.sub_top]
        exact bot_le
    · by_cases hu : u = 0
      · subst hu
        have hsup := TauCeti.sub_le_fenchelConjugate (innerₗ H) Ω₀ 0 0
        rw [show Ω₀ 0 = 0 from TauCeti.erealIndicator_of_mem h0B, sub_zero, innerₗ_apply_apply,
          inner_zero_left, EReal.coe_zero] at hsup
        rw [norm_zero, EReal.coe_zero]
        exact hsup
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
        let x₀ : H := ‖u‖⁻¹ • u
        have hx₀ : x₀ ∈ B := by
          simp only [B, Metric.mem_closedBall, dist_zero_right, x₀, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne', le_rfl]
        have hsup := TauCeti.sub_le_fenchelConjugate (innerₗ H) Ω₀ x₀ u
        rw [show Ω₀ x₀ = 0 from TauCeti.erealIndicator_of_mem hx₀, sub_zero, innerₗ_apply_apply,
          show ⟪x₀, u⟫_ℝ = ‖u‖ by
            simp only [x₀, real_inner_smul_left, real_inner_self_eq_norm_sq]
            field_simp [hu_pos.ne']] at hsup
        exact hsup
  have hP_fin : ∀ u : H, TauCeti.fenchelConjugate (innerₗ H) Ω₀ u ≠ ⊤ := fun u ↦ by
    rw [hP_eval u]; exact EReal.coe_ne_top _
  have hP_not_diff :
      ¬ DifferentiableAt ℝ
        (fun u ↦ (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal) 0 := by
    have hfun : (fun u : H ↦ (TauCeti.fenchelConjugate (innerₗ H) Ω₀ u).toReal) =
        fun u : H ↦ ‖u‖ := by
      ext u; rw [hP_eval u, EReal.toReal_coe]
    rw [hfun]
    exact not_differentiableAt_norm_zero H
  exact ⟨Ω₀, hΩ_gamma, hP_fin, hP_not_diff,
    fun q hq ↦ differentiable_fenchelConjugate_quadAugment_pos hΩ_gamma hq⟩

end Witnesses

end VariationalAnalysis
