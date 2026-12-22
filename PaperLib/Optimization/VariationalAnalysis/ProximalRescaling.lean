module

public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# Scalar and Quadratic Rescaling Calculus for Proximal Operators

Positive scalar rescaling, quadratic perturbation absorption, Moreau–Yosida envelope shift,
strongly convex proximal–gradient step-size factorization, and firm nonexpansiveness preservation
for `VariationalAnalysis.proximalOp` and `TauCeti.moreauYosidaResolvent`.

## Main declarations

- **Positive scalar rescaling**: `moreauYosida_coe_mul`, `moreauYosidaResolvent_coe_mul`,
  `proximalOp_coe_mul`, `proximalOp_one_mul`.
- **Quadratic perturbation absorption**: `moreauYosida_add_coe_mul_halfNormSq`,
  `moreauYosidaResolvent_add_coe_mul_halfNormSq`, `proximalOp_add_coe_mul_halfNormSq`,
  `proximalOp_add_zero_mul_halfNormSq`.
- **Combined strong-convexity & step-size factorization**:
  `moreauYosidaResolvent_coe_mul_add_coe_mul_halfNormSq`,
  `proximalOp_coe_mul_add_coe_mul_halfNormSq`, `proximalOp_add_coe_mul_halfNormSq_of_eq`,
  `proximalOp_forwardBackward_rescaling`, `isFirmlyNonexpansive_proximalOp_rescaled`.
- **Concrete nontrivial witnesses on $\mathbb{R}$**: `proximalOp_coe_mul_halfNormSq`,
  `proximalOp_abs_add_coe_mul_halfNormSq_witness`.

## References

* Emilie Chouzenoux, Cecile Della Valle, Jean-Christophe Pesquet, *Stability Bounds for the
  Unfolded Forward-Backward Algorithm*, arXiv:2412.17888 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

private lemma ereal_coe_mul_le_mul {μ : ℝ} (hμ : 0 ≤ μ) {a b : EReal} (hab : a ≤ b) :
    (μ : EReal) * a ≤ (μ : EReal) * b := by
  rcases eq_or_lt_of_le hμ with rfl | hpos
  · simp
  · cases a with
    | bot => rw [EReal.coe_mul_bot_of_pos hpos]; exact bot_le
    | top =>
      have hb : b = ⊤ := top_le_iff.mp hab
      subst hb; rw [EReal.coe_mul_top_of_pos hpos]
    | coe x =>
      cases b with
      | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe x))
      | top => rw [EReal.coe_mul_top_of_pos hpos]; exact le_top
      | coe y =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) hpos.le

private lemma proximalOp_eq_of_moreauYosidaResolvent_eq {H : Type*} [PseudoEMetricSpace H]
    {φ₁ φ₂ : H → EReal} {τ₁ τ₂ : ℝ≥0} {x : H}
    (h : TauCeti.moreauYosidaResolvent φ₁ τ₁ x = TauCeti.moreauYosidaResolvent φ₂ τ₂ x) :
    proximalOp φ₁ τ₁ x = proximalOp φ₂ τ₂ x := by
  classical
  simp only [proximalOp_def, h]

private lemma proximalOp_eq_of_moreauYosidaResolvent_eq_of_nonempty {H : Type*}
    [PseudoEMetricSpace H] {φ₁ φ₂ : H → EReal} {τ₁ τ₂ : ℝ≥0} {x₁ x₂ : H}
    (h : TauCeti.moreauYosidaResolvent φ₁ τ₁ x₁ = TauCeti.moreauYosidaResolvent φ₂ τ₂ x₂)
    (hne : (TauCeti.moreauYosidaResolvent φ₂ τ₂ x₂).Nonempty) :
    proximalOp φ₁ τ₁ x₁ = proximalOp φ₂ τ₂ x₂ := by
  classical
  simp only [proximalOp_def, h, hne, ↓reduceDIte]

private lemma coe_mul_iInf_of_pos {α : Type*} {μ : ℝ} (hμ : 0 < μ) (g : α → EReal) :
    (μ : EReal) * ⨅ z, g z = ⨅ z, (μ : EReal) * g z := by
  refine le_antisymm (le_iInf fun z ↦ ereal_coe_mul_le_mul hμ.le (iInf_le g z)) ?_
  have h : ((μ⁻¹ : ℝ) : EReal) * ⨅ z, (μ : EReal) * g z ≤ ⨅ z, g z := by
    refine le_iInf fun z ↦ ?_
    have hz := ereal_coe_mul_le_mul (inv_nonneg.2 hμ.le)
      (iInf_le (f := fun w ↦ (μ : EReal) * g w) z)
    have hmul : ((μ⁻¹ : ℝ) : EReal) * ((μ : EReal) * g z) = g z := by
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hμ.ne', EReal.coe_one, one_mul]
    rwa [hmul] at hz
  have hmul' := ereal_coe_mul_le_mul hμ.le h
  have hcancel : (μ : EReal) * (((μ⁻¹ : ℝ) : EReal) * ⨅ z, (μ : EReal) * g z) =
      ⨅ z, (μ : EReal) * g z := by
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hμ.ne', EReal.coe_one, one_mul]
  exact hcancel ▸ hmul'

private lemma ereal_iInf_add_coe {α : Type*} (g : α → EReal) (r : ℝ) :
    (⨅ z, g z) + (r : EReal) = ⨅ z, (g z + (r : EReal)) := by
  refine le_antisymm (le_iInf fun z ↦ add_le_add (iInf_le g z) le_rfl) ?_
  refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r))
      (.inl (EReal.coe_ne_top r))).mp (le_iInf fun z ↦ ?_)
  have hsub : (⨅ w, (g w + (r : EReal))) - (r : EReal) ≤ (g z + (r : EReal)) - (r : EReal) :=
    EReal.sub_le_sub (iInf_le (f := fun w ↦ g w + (r : EReal)) z) le_rfl
  refine hsub.trans_eq ?_
  cases hgz : g z with
  | bot => rw [EReal.bot_add, EReal.bot_sub]
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe]
  | coe a => rw [← EReal.coe_add, ← EReal.coe_sub, add_sub_cancel_right]

/-! ### 1. Positive scalar rescaling -/

section ScalarRescaling

variable {H : Type*} [PseudoMetricSpace H]

/-- **Moreau–Yosida envelope positive scaling identity**:
$e_\tau(\mu f)(x) = \mu \, e_{\tau \mu}(f)(x)$ for $\mu > 0$ and $\tau > 0$. -/
theorem moreauYosida_coe_mul (f : H → EReal) {μ : ℝ} (hμ : 0 < μ) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : H) :
    TauCeti.moreauYosida (fun z ↦ (μ : EReal) * f z) τ x =
      (μ : EReal) * TauCeti.moreauYosida f (τ * Real.toNNReal μ) x := by
  have hτμ : 0 < τ * Real.toNNReal μ := mul_pos hτ (Real.toNNReal_pos.2 hμ)
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf, coe_mul_iInf_of_pos hμ]
  refine iInf_congr fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτμ x z,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hμ.le) (EReal.coe_ne_top _),
    ← EReal.coe_mul]
  congr 2
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  change dist x z ^ 2 / (2 * (τ : ℝ)) =
    μ * (dist x z ^ 2 / (2 * ((τ : ℝ) * ↑(Real.toNNReal μ))))
  rw [Real.coe_toNNReal μ hμ.le]
  field_simp [hμ.ne', hτpos.ne']

/-- **Resolvent scalar rescaling identity**:
$J_\tau(\mu f)(x) = J_{\tau \mu}(f)(x)$ for $\mu > 0$ and $\tau > 0$. -/
theorem moreauYosidaResolvent_coe_mul (f : H → EReal) {μ : ℝ} (hμ : 0 < μ) {τ : ℝ≥0}
    (hτ : 0 < τ) (x : H) :
    TauCeti.moreauYosidaResolvent (fun z ↦ (μ : EReal) * f z) τ x =
      TauCeti.moreauYosidaResolvent f (τ * Real.toNNReal μ) x := by
  have hτμ : 0 < τ * Real.toNNReal μ := mul_pos hτ (Real.toNNReal_pos.2 hμ)
  ext p
  rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida,
    TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida,
    moreauYosida_coe_mul f hμ hτ x,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x p,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτμ x p]
  refine and_congr_right fun _ ↦ ?_
  have hterm : (μ : EReal) * f p + ((dist x p ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) =
      (μ : EReal) * (f p +
        ((dist x p ^ 2 / (2 * ((τ * Real.toNNReal μ : ℝ≥0) : ℝ)) : ℝ) : EReal)) := by
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hμ.le) (EReal.coe_ne_top _),
      ← EReal.coe_mul]
    congr 2
    have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    change dist x p ^ 2 / (2 * (τ : ℝ)) =
      μ * (dist x p ^ 2 / (2 * ((τ : ℝ) * ↑(Real.toNNReal μ))))
    rw [Real.coe_toNNReal μ hμ.le]
    field_simp [hμ.ne', hτpos.ne']
  rw [hterm]
  refine ⟨fun heq ↦ ?_, fun heq ↦ congrArg ((μ : EReal) * ·) heq⟩
  have heq' := congrArg (((μ⁻¹ : ℝ) : EReal) * ·) heq
  simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hμ.ne', EReal.coe_one, one_mul]
    using heq'

/-- **Positive scalar rescaling of `proximalOp`**:
$\mathrm{prox}_{\tau (\mu f)}(x) = \mathrm{prox}_{(\tau \mu) f}(x)$ for $\mu > 0$ and $\tau > 0$.
-/
theorem proximalOp_coe_mul (f : H → EReal) {μ : ℝ} (hμ : 0 < μ) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    proximalOp (fun z ↦ (μ : EReal) * f z) τ x = proximalOp f (τ * Real.toNNReal μ) x :=
  proximalOp_eq_of_moreauYosidaResolvent_eq (moreauYosidaResolvent_coe_mul f hμ hτ x)

/-- Unit scalar specialization $\mathrm{prox}_{\tau (1 \cdot f)}(x) = \mathrm{prox}_{\tau f}(x)$. -/
theorem proximalOp_one_mul (f : H → EReal) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    proximalOp (fun z ↦ (1 : EReal) * f z) τ x = proximalOp f τ x := by
  have h := proximalOp_coe_mul f zero_lt_one hτ x
  rwa [Real.toNNReal_one, mul_one] at h

end ScalarRescaling

/-! ### 2. Quadratic perturbation absorption -/

section QuadraticRescaling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma quad_complete_square_identity {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ) (x z : H) :
    let d : ℝ := 1 + τ * c
    let τ' : ℝ := τ / d
    c * ((2 : ℝ)⁻¹ * ‖z‖ ^ 2) + ‖x - z‖ ^ 2 / (2 * τ) =
      ‖d⁻¹ • x - z‖ ^ 2 / (2 * τ') + (c / (2 * d)) * ‖x‖ ^ 2 := by
  intro d τ'
  have hd : 0 < d := by dsimp [d]; nlinarith
  have hnorm1 : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real x z
  have hnorm2 : ‖d⁻¹ • x - z‖ ^ 2 = d⁻¹ ^ 2 * ‖x‖ ^ 2 - 2 * (d⁻¹ * ⟪x, z⟫_ℝ) + ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le), mul_pow,
      real_inner_smul_left]
  rw [hnorm1, hnorm2]
  dsimp [τ', d] at hd ⊢
  field_simp [hτ.ne', hd.ne']
  ring

/-- **Moreau–Yosida quadratic perturbation formula**: for any $f : H \to \overline{\mathbb{R}}$,
$c \ge 0$, and $\tau > 0$, setting $d = 1 + \tau c$,
$$e_\tau\bigl(f + c \, \tfrac{1}{2}\|\cdot\|^2\bigr)(x) = e_{\tau/d}(f)(d^{-1} x) +
\frac{c}{2d} \|x\|^2.$$ -/
theorem moreauYosida_add_coe_mul_halfNormSq (f : H → EReal) {c : ℝ} (hc : 0 ≤ c)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    let d : ℝ := 1 + (τ : ℝ) * c
    let τ' : ℝ≥0 := Real.toNNReal ((τ : ℝ) / d)
    TauCeti.moreauYosida (fun z ↦ f z + (c : EReal) * halfNormSq z) τ x =
      TauCeti.moreauYosida f τ' (d⁻¹ • x) + (((c / (2 * d)) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  intro d τ'
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hd : 0 < d := by dsimp [d]; nlinarith [NNReal.coe_nonneg τ]
  have hτ' : 0 < τ' := Real.toNNReal_pos.2 (div_pos hτpos hd)
  have hτ'coe : (τ' : ℝ) = (τ : ℝ) / d := Real.coe_toNNReal _ (div_nonneg hτpos.le hd.le)
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf, ereal_iInf_add_coe]
  refine iInf_congr fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ' (d⁻¹ • x) z, dist_eq_norm, dist_eq_norm,
    halfNormSq_apply, ← EReal.coe_mul, add_assoc, add_assoc]
  congr 1
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, hτ'coe]
  exact quad_complete_square_identity hc hτpos x z

/-- **Resolvent quadratic perturbation formula**: for any $f : H \to \overline{\mathbb{R}}$,
$c \ge 0$, and $\tau > 0$,
$$J_\tau\bigl(f + c \, \tfrac{1}{2}\|\cdot\|^2\bigr)(x) =
J_{\tau/(1 + \tau c)}(f)\bigl((1 + \tau c)^{-1} x\bigr).$$ -/
theorem moreauYosidaResolvent_add_coe_mul_halfNormSq (f : H → EReal) {c : ℝ} (hc : 0 ≤ c)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    let d : ℝ := 1 + (τ : ℝ) * c
    let τ' : ℝ≥0 := Real.toNNReal ((τ : ℝ) / d)
    TauCeti.moreauYosidaResolvent (fun z ↦ f z + (c : EReal) * halfNormSq z) τ x =
      TauCeti.moreauYosidaResolvent f τ' (d⁻¹ • x) := by
  intro d τ'
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hd : 0 < d := by dsimp [d]; nlinarith [NNReal.coe_nonneg τ]
  have hτ' : 0 < τ' := Real.toNNReal_pos.2 (div_pos hτpos hd)
  have hτ'coe : (τ' : ℝ) = (τ : ℝ) / d := Real.coe_toNNReal _ (div_nonneg hτpos.le hd.le)
  set C : ℝ := (c / (2 * d)) * ‖x‖ ^ 2
  ext p
  have hmy := moreauYosida_add_coe_mul_halfNormSq f hc hτ x
  dsimp only at hmy
  rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida,
    TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida, hmy,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x p,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ' (d⁻¹ • x) p, dist_eq_norm, dist_eq_norm,
    halfNormSq_apply, ← EReal.coe_mul, add_assoc]
  simp only [edist_ne_top, ne_eq, not_false_eq_true, true_and]
  have hquad : (((c * ((2 : ℝ)⁻¹ * ‖p‖ ^ 2) : ℝ) : EReal) +
        ((‖x - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) =
      ((‖d⁻¹ • x - p‖ ^ 2 / (2 * (τ' : ℝ)) : ℝ) : EReal) + (C : EReal) := by
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, hτ'coe]
    exact quad_complete_square_identity hc hτpos x p
  rw [hquad, ← add_assoc]
  change _ + (C : EReal) = _ + (C : EReal) ↔ _
  refine ⟨fun heq ↦ ?_, fun heq ↦ congrArg (· + (C : EReal)) heq⟩
  generalize hA : f p + ((‖d⁻¹ • x - p‖ ^ 2 / (2 * (τ' : ℝ)) : ℝ) : EReal) = A at heq ⊢
  generalize hB : TauCeti.moreauYosida f τ' (d⁻¹ • x) = B at heq ⊢
  have heq' : A + (C : EReal) = B + (C : EReal) := heq
  cases A <;> cases B <;>
    simp only [EReal.bot_add, EReal.top_add_coe, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      bot_ne_top, top_ne_bot, EReal.bot_ne_coe, EReal.coe_ne_bot,
      EReal.top_ne_coe, EReal.coe_ne_top] at heq' ⊢
  linarith

/-- **Quadratic rescaling of `proximalOp`**: for any $f \in \Gamma_0(H)$ on a complete Hilbert space
$H$, $c \ge 0$, and $\tau > 0$,
$$\mathrm{prox}_{\tau (f + c \frac{1}{2}\|\cdot\|^2)}(x) =
\mathrm{prox}_{\frac{\tau}{1 + \tau c} f}\bigl((1 + \tau c)^{-1} x\bigr).$$ -/
theorem proximalOp_add_coe_mul_halfNormSq [CompleteSpace H] {f : H → EReal} (hf : InGamma0 f)
    {c : ℝ} (hc : 0 ≤ c) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    let d : ℝ := 1 + (τ : ℝ) * c
    let τ' : ℝ≥0 := Real.toNNReal ((τ : ℝ) / d)
    proximalOp (fun z ↦ f z + (c : EReal) * halfNormSq z) τ x = proximalOp f τ' (d⁻¹ • x) := by
  intro d τ'
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hd : 0 < d := by dsimp [d]; nlinarith [NNReal.coe_nonneg τ]
  have hτ' : 0 < τ' := Real.toNNReal_pos.2 (div_pos hτpos hd)
  obtain ⟨p, hp, -⟩ := existsUnique_mem_moreauYosidaResolvent hf.isProperPotential
    hf.convex_epigraph hf.lowerSemicontinuous hτ' (d⁻¹ • x)
  exact proximalOp_eq_of_moreauYosidaResolvent_eq_of_nonempty
    (moreauYosidaResolvent_add_coe_mul_halfNormSq f hc hτ x) ⟨p, hp⟩

omit [InnerProductSpace ℝ H] in
/-- Zero quadratic shift reduces `proximalOp_add_coe_mul_halfNormSq` to `proximalOp f τ x`. -/
theorem proximalOp_add_zero_mul_halfNormSq (f : H → EReal) (x : H) (τ : ℝ≥0) :
    proximalOp (fun z ↦ f z + (0 : EReal) * halfNormSq z) τ x = proximalOp f τ x := by
  simp

end QuadraticRescaling

/-! ### 3. Combined strong-convexity and forward-backward step rescaling -/

section CombinedRescaling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Joint resolvent factorization under positive scalar weight $\mu > 0$ and strong convexity
modulus $\chi_0 \ge 0$:
$$J_\tau\bigl(\mu (g_0 + \chi_0 \tfrac{1}{2}\|\cdot\|^2)\bigr)(x) =
J_{\frac{\tau \mu}{1 + \tau \mu \chi_0}}(g_0)\bigl((1 + \tau \mu \chi_0)^{-1} x\bigr).$$ -/
theorem moreauYosidaResolvent_coe_mul_add_coe_mul_halfNormSq (g₀ : H → EReal)
    {μ χ₀ : ℝ} (hμ : 0 < μ) (hχ : 0 ≤ χ₀) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    let χ : ℝ := μ * χ₀
    let d : ℝ := 1 + (τ : ℝ) * χ
    let τ' : ℝ≥0 := Real.toNNReal ((τ : ℝ) * μ / d)
    TauCeti.moreauYosidaResolvent
        (fun z ↦ (μ : EReal) * (g₀ z + (χ₀ : EReal) * halfNormSq z)) τ x =
      TauCeti.moreauYosidaResolvent g₀ τ' (d⁻¹ • x) := by
  intro χ d τ'
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hχ0 : 0 ≤ χ := mul_nonneg hμ.le hχ
  have hd : 0 < d := by dsimp [d]; nlinarith
  have hfun : (fun z ↦ (μ : EReal) * (g₀ z + (χ₀ : EReal) * halfNormSq z)) =
      (fun z ↦ (μ : EReal) * g₀ z + ((χ : ℝ) : EReal) * halfNormSq z) := by
    ext z
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hμ.le) (by simp),
      ← mul_assoc, ← EReal.coe_mul]
  rw [hfun, moreauYosidaResolvent_add_coe_mul_halfNormSq (fun z ↦ (μ : EReal) * g₀ z) hχ0 hτ x]
  have hstep : 0 < Real.toNNReal ((τ : ℝ) / d) := Real.toNNReal_pos.2 (div_pos hτpos hd)
  rw [moreauYosidaResolvent_coe_mul g₀ hμ hstep (d⁻¹ • x)]
  congr 1
  ext
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (div_nonneg hτpos.le hd.le),
    Real.coe_toNNReal _ hμ.le,
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hτpos.le hμ.le) hd.le)]
  ring

/-- Joint `proximalOp` factorization for $g_0 \in \Gamma_0(H)$ on a complete Hilbert space $H$,
positive scalar weight $\mu > 0$, and strong convexity modulus $\chi_0 \ge 0$:
$$\mathrm{prox}_{\tau \mu (g_0 + \chi_0 \frac{1}{2}\|\cdot\|^2)}(x) =
\mathrm{prox}_{\frac{\tau \mu}{1 + \tau \mu \chi_0} g_0}\bigl((1 + \tau \mu \chi_0)^{-1} x\bigr).$$
-/
theorem proximalOp_coe_mul_add_coe_mul_halfNormSq [CompleteSpace H] {g₀ : H → EReal}
    (hg₀ : InGamma0 g₀) {μ χ₀ : ℝ} (hμ : 0 < μ) (hχ : 0 ≤ χ₀) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    let χ : ℝ := μ * χ₀
    let d : ℝ := 1 + (τ : ℝ) * χ
    let τ' : ℝ≥0 := Real.toNNReal ((τ : ℝ) * μ / d)
    proximalOp (fun z ↦ (μ : EReal) * (g₀ z + (χ₀ : EReal) * halfNormSq z)) τ x =
      proximalOp g₀ τ' (d⁻¹ • x) := by
  intro χ d τ'
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hd : 0 < d := by dsimp [d, χ]; nlinarith [mul_nonneg hμ.le hχ]
  have hτ' : 0 < τ' := Real.toNNReal_pos.2 (div_pos (mul_pos hτpos hμ) hd)
  obtain ⟨p, hp, -⟩ := existsUnique_mem_moreauYosidaResolvent hg₀.isProperPotential
    hg₀.convex_epigraph hg₀.lowerSemicontinuous hτ' (d⁻¹ • x)
  exact proximalOp_eq_of_moreauYosidaResolvent_eq_of_nonempty
    (moreauYosidaResolvent_coe_mul_add_coe_mul_halfNormSq g₀ hμ hχ hτ x) ⟨p, hp⟩

/-- Forward form starting from any functional $g$ decomposed as $g(z) = g_0(z) + \chi_0 \,
\frac{1}{2}\|z\|^2$ with $g_0 \in \Gamma_0(H)$ on a complete Hilbert space $H$ and step size
$\tau \cdot \mu$ ($\tau, \mu > 0$, $\chi_0 \ge 0$):
$$\mathrm{prox}_{(\tau \mu) g}(x) =
\mathrm{prox}_{\frac{\tau \mu}{1 + \tau \mu \chi_0} g_0}\bigl((1 + \tau \mu \chi_0)^{-1} x\bigr).$$
-/
theorem proximalOp_add_coe_mul_halfNormSq_of_eq [CompleteSpace H] {g g₀ : H → EReal}
    (hg₀ : InGamma0 g₀) {μ χ₀ : ℝ}
    (hg : ∀ z, g z = g₀ z + (χ₀ : EReal) * halfNormSq z) (hμ : 0 < μ) (hχ : 0 ≤ χ₀)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    let χ : ℝ := μ * χ₀
    let d : ℝ := 1 + (τ : ℝ) * χ
    let τ' : ℝ≥0 := Real.toNNReal ((τ : ℝ) * μ / d)
    proximalOp g (τ * Real.toNNReal μ) x = proximalOp g₀ τ' (d⁻¹ • x) := by
  intro χ d τ'
  have h1 : g = fun z ↦ g₀ z + (χ₀ : EReal) * halfNormSq z := funext hg
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hd : 0 < d := by dsimp [d, χ]; nlinarith [mul_nonneg hμ.le hχ]
  have hτμ : 0 < τ * Real.toNNReal μ := mul_pos hτ (Real.toNNReal_pos.2 hμ)
  rw [h1, proximalOp_add_coe_mul_halfNormSq hg₀ hχ hτμ x]
  have hden : 1 + ((τ * Real.toNNReal μ : ℝ≥0) : ℝ) * χ₀ = d := by
    rw [NNReal.coe_mul, Real.coe_toNNReal μ hμ.le]
    dsimp [d, χ]; ring
  congr 1
  · ext
    rw [Real.coe_toNNReal _ (div_nonneg (NNReal.coe_nonneg _) (by positivity)), hden,
      Real.coe_toNNReal _ (div_nonneg (mul_nonneg hτpos.le hμ.le) hd.le),
      NNReal.coe_mul, Real.coe_toNNReal μ hμ.le]
  · rw [hden]

/-- **Unfolded forward–backward strong-convexity factorization**:
given $g = g_0 + \chi_0 \, \frac{1}{2}\|\cdot\|^2$ with $g_0 \in \Gamma_0(H)$ on a complete Hilbert
space $H$ ($\chi_0 \ge 0$), positive steps $\tau, \mu > 0$, a linear operator $A : H \to H$, and a
bias vector $b \in H$, setting $\chi = \mu \chi_0$ and $d = 1 + \tau \chi$,
$$\mathrm{prox}_{(\tau \mu) g}\bigl(x - \tau A x + \tau b\bigr) =
\mathrm{prox}_{\frac{\tau \mu}{1 + \tau \chi} g_0}\!\left(
  \frac{1}{1 + \tau \chi}(x - \tau A x) + \frac{\tau}{1 + \tau \chi} b\right).$$ -/
theorem proximalOp_forwardBackward_rescaling [CompleteSpace H] {g g₀ : H → EReal}
    (hg₀ : InGamma0 g₀) {μ χ₀ : ℝ}
    (hg : ∀ z, g z = g₀ z + (χ₀ : EReal) * halfNormSq z) (hμ : 0 < μ) (hχ : 0 ≤ χ₀)
    {τ : ℝ≥0} (hτ : 0 < τ) (A : H →ₗ[ℝ] H) (x b : H) :
    let χ : ℝ := μ * χ₀
    let d : ℝ := 1 + (τ : ℝ) * χ
    let τ' : ℝ≥0 := Real.toNNReal ((τ : ℝ) * μ / d)
    proximalOp g (τ * Real.toNNReal μ) (x - (τ : ℝ) • A x + (τ : ℝ) • b) =
      proximalOp g₀ τ' (d⁻¹ • (x - (τ : ℝ) • A x) + ((τ : ℝ) / d) • b) := by
  intro χ d τ'
  rw [proximalOp_add_coe_mul_halfNormSq_of_eq hg₀ hg hμ hχ hτ]
  congr 1
  rw [smul_add, smul_smul, div_eq_inv_mul]

/-- The rescaled proximal operator $\mathrm{prox}_{\tau' g_0}$ appearing in the strong-convexity
factorization is firmly nonexpansive whenever $g_0 \in \Gamma_0(H)$ on a complete Hilbert space $H$.
-/
theorem isFirmlyNonexpansive_proximalOp_rescaled [CompleteSpace H] {g₀ : H → EReal}
    (hg₀ : InGamma0 g₀) {μ χ₀ : ℝ} (hμ : 0 < μ) (hχ : 0 ≤ χ₀) {τ : ℝ≥0} (hτ : 0 < τ) :
    let d : ℝ := 1 + (τ : ℝ) * (μ * χ₀)
    let τ' : ℝ≥0 := Real.toNNReal ((τ : ℝ) * μ / d)
    IsFirmlyNonexpansive (proximalOp g₀ τ') := by
  intro d τ'
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_nonneg hμ.le hχ]
  have hτ' : 0 < τ' := Real.toNNReal_pos.2 (div_pos (mul_pos hτpos hμ) hd)
  exact isFirmlyNonexpansive_proximalOp hg₀.isProperPotential hg₀.convex_epigraph
    hg₀.lowerSemicontinuous hτ'

end CombinedRescaling

section Witnesses

/-- Closed form for `proximalOp (c • halfNormSq) τ x = (1 + τ c)⁻¹ • x` on any complete real
Hilbert space ($c \ge 0$, $\tau > 0$). -/
theorem proximalOp_coe_mul_halfNormSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {c : ℝ} (hc : 0 ≤ c) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : H) :
    proximalOp (fun z ↦ (c : EReal) * halfNormSq z) τ x = (1 + (τ : ℝ) * c)⁻¹ • x := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hd : 0 < 1 + (τ : ℝ) * c := by nlinarith
  have hτ' : 0 < Real.toNNReal ((τ : ℝ) / (1 + (τ : ℝ) * c)) :=
    Real.toNNReal_pos.2 (div_pos hτpos hd)
  have hconst : InGamma0 (fun _ : H ↦ (0 : EReal)) := by
    convert (inGamma0_charIndicator_iff (C := (Set.univ : Set H))).mpr
      ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩ using 1
    ext z
    simp
  have h0 : proximalOp (fun z ↦ (0 : EReal) + (c : EReal) * halfNormSq z) τ x =
      proximalOp (fun _ : H ↦ (0 : EReal)) (Real.toNNReal ((τ : ℝ) / (1 + (τ : ℝ) * c)))
        ((1 + (τ : ℝ) * c)⁻¹ • x) :=
    proximalOp_add_coe_mul_halfNormSq hconst hc hτ x
  have hzero_prox : ∀ y : H, proximalOp (fun _ : H ↦ (0 : EReal))
      (Real.toNNReal ((τ : ℝ) / (1 + (τ : ℝ) * c))) y = y := fun y ↦ by
    exact ((eq_proximalOp_iff_mem_subdifferential hconst.isProperPotential hconst.convex_epigraph
      hconst.lowerSemicontinuous hτ').mpr <| by
        rw [sub_self, smul_zero, TauCeti.mem_subdifferential_iff]
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ by simp⟩).symm
  simpa using h0.trans (hzero_prox ((1 + (τ : ℝ) * c)⁻¹ • x))

/-- Non-vacuity and nontriviality witness on $\mathbb{R}$: for $g(z) = |z| + \frac{1}{2}|z|^2$,
$\mu = 2$, $\chi_0 = 1$, $\tau = 1$, $\mathrm{prox}_{\tau\mu g}(6) = \frac{6 - 2}{3} = \frac{4}{3}$,
matching $\mathrm{prox}_{(2/3)|\cdot|}(6 / 3) = \mathrm{prox}_{(2/3)|\cdot|}(2) = \frac{4}{3}$. -/
theorem proximalOp_abs_add_coe_mul_halfNormSq_witness :
    let g : ℝ → EReal := fun z ↦ (‖z‖ : EReal) + (1 : EReal) * halfNormSq z
    let g₀ : ℝ → EReal := fun z ↦ (‖z‖ : EReal)
    (∀ z, g z = g₀ z + (1 : EReal) * halfNormSq z) ∧
      InGamma0 g₀ ∧
      proximalOp g ((1 : ℝ≥0) * Real.toNNReal 2) (6 : ℝ) =
        proximalOp g₀ (Real.toNNReal ((1 : ℝ) * 2 / (1 + 1 * (2 * 1))))
          ((1 + (1 : ℝ) * (2 * 1))⁻¹ • (6 : ℝ)) ∧
      proximalOp g ((1 : ℝ≥0) * Real.toNNReal 2) (6 : ℝ) = 4 / 3 := by
  intro g g₀
  have hnorm_conv : Convex ℝ {p : ℝ × ℝ | g₀ p.1 ≤ (p.2 : EReal)} := by
    have hconv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ ‖z‖) := convexOn_norm convex_univ
    convert hconv.convex_epigraph using 1
    ext ⟨z, r⟩
    simp [g₀, EReal.coe_le_coe_iff]
  have hg₀ : InGamma0 g₀ :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      continuous_coe_real_ereal.comp continuous_norm |>.lowerSemicontinuous, hnorm_conv⟩
  have hres := proximalOp_add_coe_mul_halfNormSq_of_eq (g := g) hg₀
    (μ := 2) (χ₀ := 1) (fun _ ↦ rfl) (by norm_num) (by norm_num) (τ := 1) zero_lt_one (6 : ℝ)
  have hτ' : (0 : ℝ≥0) < Real.toNNReal ((1 : ℝ) * 2 / (1 + 1 * (2 * 1))) :=
    Real.toNNReal_pos.2 (by norm_num)
  have hval := proximalOp_norm hτ' ((1 + (1 : ℝ) * (2 * 1))⁻¹ • (6 : ℝ))
  have hcalc : proximalOp g₀ (Real.toNNReal ((1 : ℝ) * 2 / (1 + 1 * (2 * 1))))
      ((1 + (1 : ℝ) * (2 * 1))⁻¹ • (6 : ℝ)) = 4 / 3 := by
    change proximalOp (fun z : ℝ ↦ (‖z‖ : EReal)) _ _ = 4 / 3
    rw [hval, Real.coe_toNNReal _ (by norm_num)]
    norm_num
  exact ⟨fun _ ↦ rfl, hg₀, hres, hres.trans hcalc⟩

end Witnesses

end VariationalAnalysis

end
