module

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.ProximalRescaling

import PaperLib.Analysis.Variational.InfimalConvolution
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Strong Convexity and Inverse Moreau–Yosida Regularization

Textbook Hilbert-space convex analysis connecting extended-real strong convexity and the
inverse Moreau–Yosida envelope bijection on $\Gamma_0(H)$:

- **Proper lower semicontinuous convex functionals (`IsGammaZero`)** and **extended-real
  strong convexity (`IsStronglyConvexEReal`)** on a real inner product or Hilbert space `H`.
- **Strong convexity preservation (`strongConvexOn_moreauEnvelope`,
  `isStronglyConvexEReal_of_strongConvexOn_moreauEnvelope`,
  `isStronglyConvexEReal_iff_strongConvexOn_moreauEnvelope`)**: for $f \in \Gamma_0(H)$ and
  $\tau > 0$, $f$ is strongly convex if and only if its Moreau–Yosida envelope
  `TauCeti.moreauEnvelope f τ` is strongly convex, with explicit quantitative modulus
  $\sigma / (1 + \tau \sigma)$ in the forward direction (Planiden & Wang 2016, Lemma 2.23).
- **Inverse Moreau–Yosida theorem (`inverseMoreauEnv`, `moreauEnvelope_inverseMoreauEnv_eq`,
  `existsUnique_moreauEnvelope_eq`)**: for every $\tau > 0$ and every convex function
  $g : H \to \mathbb{R}$ with $(1 / \tau)$-Lipschitz gradient, there exists a unique
  $f \in \Gamma_0(H)$ satisfying `TauCeti.moreauEnvelope f τ = g`, given constructively by
  $f = (g^\star - \frac{\tau}{2}\|\cdot\|^2)^\star$.
- **Nontrivial Hilbert-space witnesses and sharpness**: quadratic potentials on arbitrary
  nontrivial Hilbert spaces and failure of strong convexity for the zero functional.

## Main declarations

- `VariationalAnalysis.IsGammaZero`, `VariationalAnalysis.isGammaZero_def`,
  `VariationalAnalysis.isGammaZero_iff`, `VariationalAnalysis.isGammaZero_coe`,
  `VariationalAnalysis.isGammaZero_fenchelConjugate`,
  `VariationalAnalysis.isGammaZero_moreauYosida`.
- `VariationalAnalysis.IsStronglyConvexEReal`, `VariationalAnalysis.isStronglyConvexEReal_def`,
  `VariationalAnalysis.isStronglyConvexEReal_iff`,
  `VariationalAnalysis.isStronglyConvexEReal_coe_iff`,
  `VariationalAnalysis.IsStronglyConvexEReal.mono`,
  `VariationalAnalysis.IsStronglyConvexEReal.convex_epigraph`.
- `VariationalAnalysis.strongConvexOn_moreauEnvelope`,
  `VariationalAnalysis.isStronglyConvexEReal_of_strongConvexOn_moreauEnvelope`,
  `VariationalAnalysis.isStronglyConvexEReal_iff_strongConvexOn_moreauEnvelope`.
- `VariationalAnalysis.inverseMoreauEnv`, `VariationalAnalysis.inverseMoreauEnv_def`,
  `VariationalAnalysis.isGammaZero_inverseMoreauEnv`,
  `VariationalAnalysis.moreauEnvelope_inverseMoreauEnv_eq`,
  `VariationalAnalysis.existsUnique_moreauEnvelope_eq`.
- `VariationalAnalysis.isStronglyConvexEReal_half_mul_norm_sq`,
  `VariationalAnalysis.not_isStronglyConvexEReal_zero_of_nontrivial`,
  `VariationalAnalysis.inverseMoreauEnv_half_mul_norm_sq`.

## References

* Binh Nguyen, Trinh Tran, Truong X. Nghiem, *LEAF: A Learning-Enabled ADMM Framework for
  Accelerated Convex Optimization*, arXiv:2606.08993 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace VariationalAnalysis

/-! ### Private `EReal` shifting and gradient helpers -/

section Helpers

private lemma add_neg_coe_le_coe_iff {u : EReal} {c r : ℝ} :
    u + ((-c : ℝ) : EReal) ≤ (r : EReal) ↔ u ≤ ((r + c : ℝ) : EReal) := by
  cases u with
  | bot => simp
  | top => simp
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma add_neg_coe_ne_bot {u : EReal} (hu : u ≠ ⊥) (c : ℝ) :
    u + ((-c : ℝ) : EReal) ≠ ⊥ := by
  cases u with
  | bot => exact absurd rfl hu
  | top => simp
  | coe x => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

private lemma add_neg_coe_ne_top {u : EReal} (hu : u ≠ ⊤) (c : ℝ) :
    u + ((-c : ℝ) : EReal) ≠ ⊤ := by
  cases u with
  | bot => simp
  | top => exact absurd rfl hu
  | coe x => rw [← EReal.coe_add]; exact EReal.coe_ne_top _

private lemma add_neg_coe_add_coe (u : EReal) (c : ℝ) :
    u + ((-c : ℝ) : EReal) + (c : EReal) = u := by
  rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]

private lemma add_coe_add_neg_coe (u : EReal) (c : ℝ) :
    u + (c : EReal) + ((-c : ℝ) : EReal) = u := by
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

private lemma gradient_eq_of_hasFDerivAt_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {v x : H}
    (hd : HasFDerivAt f (innerSL ℝ v) x) : ∇ f x = v := by
  have hg : HasGradientAt f v x := by
    refine hd.congr_fderiv ?_
    ext w
    simp
  exact hg.gradient

private lemma lsc_add_coe_of_continuous {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hf : LowerSemicontinuous f) {q : X → ℝ} (hq : Continuous q) :
    LowerSemicontinuous (fun z ↦ f z + (q z : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage] at hf ⊢
  intro t
  cases t with
  | bot =>
    have h_eq : ((fun z ↦ f z + (q z : EReal)) ⁻¹' Ioi ⊥) = f ⁻¹' Ioi ⊥ := by
      ext z
      simp only [mem_preimage, mem_Ioi, bot_lt_iff_ne_bot, ne_eq]
      cases f z <;> simp [← EReal.coe_add]
    rw [h_eq]
    exact hf ⊥
  | top =>
    have h_eq : ((fun z ↦ f z + (q z : EReal)) ⁻¹' Ioi ⊤) = ∅ := by
      ext z
      simp
    rw [h_eq]
    exact isOpen_empty
  | coe t₀ =>
    have h_eq : ((fun z ↦ f z + (q z : EReal)) ⁻¹' Ioi (t₀ : EReal)) =
        ⋃ r : ℝ, (f ⁻¹' Ioi (r : EReal)) ∩ {z : X | t₀ < r + q z} := by
      ext z
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      cases f z with
      | bot => simp
      | top =>
        simp only [EReal.top_add_coe, EReal.coe_lt_top, true_iff]
        exact ⟨|t₀ - q z| + 1, trivial, by linarith [le_abs_self (t₀ - q z)]⟩
      | coe v =>
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        simp only [EReal.coe_lt_coe_iff]
        exact ⟨fun h ↦ ⟨(t₀ - q z + v) / 2, by linarith, by linarith⟩,
          fun ⟨r, hr1, hr2⟩ ↦ by linarith⟩
    rw [h_eq]
    exact isOpen_iUnion fun r ↦
      (hf (r : EReal)).inter (isOpen_lt continuous_const (continuous_const.add hq))

end Helpers

/-! ### 1. Proper Lower Semicontinuous Convex Functionals and Strong Convexity -/

section BasicDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A functional `f : H → EReal` belongs to $\Gamma_0(H)$ if it is proper, has convex real
epigraph, and is lower semicontinuous. -/
def IsGammaZero (f : H → EReal) : Prop :=
  TauCeti.IsProper f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f

/-- Definitional unfolding of `VariationalAnalysis.IsGammaZero`. -/
theorem isGammaZero_def (f : H → EReal) :
    IsGammaZero f =
      (TauCeti.IsProper f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f) :=
  rfl

/-- Logical equivalence characterizing `VariationalAnalysis.IsGammaZero`. -/
@[simp, grind =]
theorem isGammaZero_iff {f : H → EReal} :
    IsGammaZero f ↔
      TauCeti.IsProper f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f :=
  Iff.rfl

/-- Every continuous convex real-valued function on a nonempty inner product space induces an
element of $\Gamma_0(H)$ via coercion to `EReal`. -/
theorem isGammaZero_coe [Nonempty H] {g : H → ℝ} (hconv : ConvexOn ℝ univ g)
    (hcont : Continuous g) : IsGammaZero (fun x ↦ (g x : EReal)) := by
  refine ⟨TauCeti.isProper_coe g, ?_,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  calc g (a • p.1 + b • q.1) ≤ a * g p.1 + b * g q.1 := hconv.2 (mem_univ _) (mem_univ _) ha hb hab
    _ ≤ a * p.2 + b * q.2 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
        (mul_le_mul_of_nonneg_left hq hb)

/-- On a Hilbert space, the inner-product Legendre–Fenchel conjugate of any $f \in \Gamma_0(H)$
also belongs to $\Gamma_0(H)$. -/
theorem isGammaZero_fenchelConjugate [CompleteSpace H] {f : H → EReal} (hf : IsGammaZero f) :
    IsGammaZero (TauCeti.fenchelConjugate (innerₗ H) f) :=
  ⟨TauCeti.isProper_fenchelConjugate_innerₗ hf.1 hf.2.1 hf.2.2,
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f,
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f⟩

/-- For $f \in \Gamma_0(H)$ on a Hilbert space and $\tau > 0$, `TauCeti.moreauYosida f τ` belongs
to $\Gamma_0(H)$. -/
theorem isGammaZero_moreauYosida [CompleteSpace H] {f : H → EReal} (hf : IsGammaZero f)
    {τ : ℝ≥0} (hτ : 0 < τ) : IsGammaZero (TauCeti.moreauYosida f τ) := by
  have heq : TauCeti.moreauYosida f τ = fun x ↦ (TauCeti.moreauEnvelope f τ x : EReal) :=
    funext fun x ↦ (TauCeti.coe_moreauEnvelope_eq_moreauYosida hf.1 hf.2.1 hf.2.2 hτ x).symm
  rw [heq]
  exact isGammaZero_coe (TauCeti.convexOn_moreauEnvelope hf.1 hf.2.1 hf.2.2 hτ)
    (TauCeti.differentiable_moreauEnvelope hf.1 hf.2.1 hf.2.2 hτ).continuous

/-- An extended-real functional `f : H → EReal` is `σ`-strongly convex (`IsStronglyConvexEReal σ f`)
if its quadratic shift `x ↦ f x - (σ / 2) * ‖x‖ ^ 2` has a convex real epigraph. -/
def IsStronglyConvexEReal (σ : ℝ) (f : H → EReal) : Prop :=
  Convex ℝ {p : H × ℝ | f p.1 + ((-((σ / 2) * ‖p.1‖ ^ 2) : ℝ) : EReal) ≤ p.2}

/-- Definitional unfolding of `VariationalAnalysis.IsStronglyConvexEReal`. -/
theorem isStronglyConvexEReal_def (σ : ℝ) (f : H → EReal) :
    IsStronglyConvexEReal σ f =
      Convex ℝ {p : H × ℝ | f p.1 + ((-((σ / 2) * ‖p.1‖ ^ 2) : ℝ) : EReal) ≤ p.2} :=
  rfl

/-- Logical equivalence characterizing `VariationalAnalysis.IsStronglyConvexEReal`. -/
@[simp, grind =]
theorem isStronglyConvexEReal_iff {σ : ℝ} {f : H → EReal} :
    IsStronglyConvexEReal σ f ↔
      Convex ℝ {p : H × ℝ | f p.1 + ((-((σ / 2) * ‖p.1‖ ^ 2) : ℝ) : EReal) ≤ p.2} :=
  Iff.rfl

/-- For a real-valued function `g : H → ℝ`, extended-real `σ`-strong convexity of
`x ↦ (g x : EReal)` is equivalent to Mathlib's `StrongConvexOn Set.univ σ g`. -/
theorem isStronglyConvexEReal_coe_iff {σ : ℝ} {g : H → ℝ} :
    IsStronglyConvexEReal σ (fun x ↦ (g x : EReal)) ↔ StrongConvexOn univ σ g := by
  rw [isStronglyConvexEReal_iff, strongConvexOn_iff_convex]
  refine ⟨fun hconv ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun hconv p hp q hq a b ha hb hab ↦ ?_⟩
  · have hmem := hconv (x := (x, g x - σ / 2 * ‖x‖ ^ 2)) (y := (y, g y - σ / 2 * ‖y‖ ^ 2))
      (by simp only [mem_ofPred_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith)
      (by simp only [mem_ofPred_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith) ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmem
    have h1 : a * (g x - σ / 2 * ‖x‖ ^ 2) + b * (g y - σ / 2 * ‖y‖ ^ 2) =
        a * g x + b * g y - (a * (σ / 2 * ‖x‖ ^ 2) + b * (σ / 2 * ‖y‖ ^ 2)) := by ring
    simp only [smul_eq_mul]
    linarith
  · simp only [mem_ofPred_eq, ← EReal.coe_add, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
    have hstep := hconv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hstep
    nlinarith

private lemma norm_convex_combo_sq_aux (x y : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

/-- **Monotonicity of strong convexity modulus**: if `f` is `σ`-strongly convex and `σ' ≤ σ`,
then `f` is also `σ'`-strongly convex. -/
theorem IsStronglyConvexEReal.mono {σ σ' : ℝ} {f : H → EReal}
    (hf : IsStronglyConvexEReal σ f) (hσ' : σ' ≤ σ) : IsStronglyConvexEReal σ' f := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  rw [add_neg_coe_le_coe_iff] at hp hq ⊢
  have h1 : f p.1 + ((-((σ / 2) * ‖p.1‖ ^ 2) : ℝ) : EReal) ≤
      ((p.2 - ((σ - σ') / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) := by
    rw [add_neg_coe_le_coe_iff]; convert hp using 2; ring
  have h2 : f q.1 + ((-((σ / 2) * ‖q.1‖ ^ 2) : ℝ) : EReal) ≤
      ((q.2 - ((σ - σ') / 2) * ‖q.1‖ ^ 2 : ℝ) : EReal) := by
    rw [add_neg_coe_le_coe_iff]; convert hq using 2; ring
  have hcomb := hf (x := (p.1, p.2 - ((σ - σ') / 2) * ‖p.1‖ ^ 2))
    (y := (q.1, q.2 - ((σ - σ') / 2) * ‖q.1‖ ^ 2)) h1 h2 ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hcomb
  rw [add_neg_coe_le_coe_iff] at hcomb
  refine hcomb.trans (EReal.coe_le_coe_iff.2 ?_)
  rw [norm_convex_combo_sq_aux p.1 q.1 ha hb hab]
  have hdiff_nn : 0 ≤ (σ - σ') / 2 := by linarith
  have hquad_nn : 0 ≤ a * b * ‖p.1 - q.1‖ ^ 2 := by positivity
  nlinarith

/-- Any `σ`-strongly convex functional with `0 ≤ σ` has a convex real epigraph. -/
theorem IsStronglyConvexEReal.convex_epigraph {σ : ℝ} {f : H → EReal}
    (hf : IsStronglyConvexEReal σ f) (hσ : 0 ≤ σ) :
    Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by
  have h0 := hf.mono hσ
  simpa [IsStronglyConvexEReal] using h0

end BasicDefs

/-! ### 2. Forward Strong Convexity of the Moreau–Yosida Envelope -/

section ForwardStrongConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Forward strong convexity of the Moreau–Yosida envelope**: if $f \in \Gamma_0(H)$ is
$\sigma$-strongly convex ($\sigma > 0$) and $\tau > 0$, then `TauCeti.moreauEnvelope f τ` is
$\frac{\sigma}{1 + \tau \sigma}$-strongly convex on $H$. -/
theorem strongConvexOn_moreauEnvelope {f : H → EReal} (hf : IsGammaZero f) {σ : ℝ} (hσ : 0 < σ)
    (hfs : IsStronglyConvexEReal σ f) {τ : ℝ≥0} (hτ : 0 < τ) :
    StrongConvexOn univ (σ / (1 + (τ : ℝ) * σ)) (TauCeti.moreauEnvelope f τ) := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let h : H → EReal := fun z ↦ f z + ((-((σ / 2) * ‖z‖ ^ 2) : ℝ) : EReal)
  have hh_bot : ∀ z, h z ≠ ⊥ := fun z ↦ add_neg_coe_ne_bot (hf.1.ne_bot z) _
  obtain ⟨z₀, hz₀⟩ := hf.1.exists_ne_top
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨hh_bot, z₀, add_neg_coe_ne_top hz₀ _⟩
  have hh_lsc : LowerSemicontinuous h :=
    lsc_add_coe_of_continuous hf.2.2 (by fun_prop)
  have hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2} := hfs
  have hf_eq : f = fun z ↦ h z + (σ : EReal) * halfNormSq z := by
    ext z
    have hquad : (σ : EReal) * halfNormSq z = (((σ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
      simp only [halfNormSq_apply, ← EReal.coe_mul]; congr 1; ring
    rw [hquad]
    exact (add_neg_coe_add_coe (f z) ((σ / 2) * ‖z‖ ^ 2)).symm
  let d : ℝ := 1 + (τ : ℝ) * σ
  let τ' : ℝ≥0 := Real.toNNReal ((τ : ℝ) / d)
  have hd : 0 < d := by dsimp [d]; positivity
  have hτ' : 0 < τ' := Real.toNNReal_pos.2 (div_pos hτpos hd)
  have hmy := moreauYosida_add_coe_mul_halfNormSq h hσ.le hτ
  rw [← hf_eq] at hmy
  have hconv_h := TauCeti.convexOn_moreauEnvelope hh_prop hh_conv hh_lsc hτ'
  have hlin : ConvexOn ℝ univ (fun x : H ↦ TauCeti.moreauEnvelope h τ' (d⁻¹ • x)) := by
    have hcomp := hconv_h.comp_linearMap (d⁻¹ • LinearMap.id)
    simpa [Function.comp_def] using hcomp
  rw [strongConvexOn_iff_convex]
  refine hlin.congr fun x _ ↦ ?_
  have hx_eq := hmy x
  dsimp only at hx_eq
  rw [← TauCeti.coe_moreauEnvelope_eq_moreauYosida hf.1 hf.2.1 hf.2.2 hτ x,
    ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hh_prop hh_conv hh_lsc hτ' (d⁻¹ • x),
    ← EReal.coe_add, EReal.coe_eq_coe_iff] at hx_eq
  rw [hx_eq]
  dsimp [d]
  have hd_ne : 1 + (τ : ℝ) * σ ≠ 0 := hd.ne'
  field_simp [hd_ne]; ring

end ForwardStrongConvex

/-! ### 3. Inverse Moreau–Yosida Regularization Theorem -/

section InverseMoreau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Constructive inverse Moreau–Yosida functional
`inverseMoreauEnv g τ = (g⋆ - (τ / 2) * ‖·‖ ^ 2)⋆` associated to a convex $C^{1,1}_{1/\tau}$
potential `g : H → ℝ` and parameter `τ : ℝ≥0`. -/
noncomputable def inverseMoreauEnv (g : H → ℝ) (τ : ℝ≥0) : H → EReal :=
  TauCeti.fenchelConjugate (innerₗ H)
    (fun y ↦ TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y +
      ((-(((τ : ℝ) / 2) * ‖y‖ ^ 2) : ℝ) : EReal))

/-- Definitional unfolding of `VariationalAnalysis.inverseMoreauEnv`. -/
theorem inverseMoreauEnv_def (g : H → ℝ) (τ : ℝ≥0) :
    inverseMoreauEnv g τ =
      TauCeti.fenchelConjugate (innerₗ H)
        (fun y ↦ TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y +
          ((-(((τ : ℝ) / 2) * ‖y‖ ^ 2) : ℝ) : EReal)) :=
  rfl

variable [CompleteSpace H]

private lemma isGammaZero_fenchelConjugate_sub_quad {g : H → ℝ} (hconv : ConvexOn ℝ univ g)
    {τ : ℝ≥0} (hτ : 0 < τ) (hLip : TauCeti.HasLipschitzGrad (τ : ℝ)⁻¹ g (∇ g)) :
    IsGammaZero (fun y ↦ TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y +
      ((-(((τ : ℝ) / 2) * ‖y‖ ^ 2) : ℝ) : EReal)) := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hinv_pos : (0 : ℝ) < (τ : ℝ)⁻¹ := inv_pos.2 hτpos
  let gStar : H → EReal := TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal))
  have hg_gamma : IsGammaZero (fun x ↦ (g x : EReal)) :=
    isGammaZero_coe hconv hLip.continuous
  have hgStar_prop := (isGammaZero_fenchelConjugate hg_gamma).1
  have hsc_dom : StrongConvexOn {y : H | gStar y ≠ ⊤} (τ : ℝ)
      (fun y ↦ (gStar y).toReal) := by
    simpa [gStar, inv_inv] using
      TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hinv_pos hconv hLip
  refine ⟨?_, ?_, ?_⟩
  · refine TauCeti.isProper_iff.2 ⟨fun y ↦ add_neg_coe_ne_bot (hgStar_prop.ne_bot y) _, ?_⟩
    obtain ⟨y₀, hy₀⟩ := hgStar_prop.exists_ne_top
    exact ⟨y₀, add_neg_coe_ne_top hy₀ _⟩
  · intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    rw [add_neg_coe_le_coe_iff] at hp hq ⊢
    change gStar p.1 ≤ _ at hp
    change gStar q.1 ≤ _ at hq
    change gStar (a • p.1 + b • q.1) ≤ _
    have hp_top : gStar p.1 ≠ ⊤ := fun htop ↦ by
      rw [htop] at hp; exact EReal.coe_ne_top _ (top_le_iff.1 hp)
    have hq_top : gStar q.1 ≠ ⊤ := fun htop ↦ by
      rw [htop] at hq; exact EReal.coe_ne_top _ (top_le_iff.1 hq)
    have hp_real : (gStar p.1).toReal - ((τ : ℝ) / 2) * ‖p.1‖ ^ 2 ≤ p.2 := by
      rw [← EReal.coe_toReal hp_top (hgStar_prop.ne_bot p.1), EReal.coe_le_coe_iff] at hp; linarith
    have hq_real : (gStar q.1).toReal - ((τ : ℝ) / 2) * ‖q.1‖ ^ 2 ≤ q.2 := by
      rw [← EReal.coe_toReal hq_top (hgStar_prop.ne_bot q.1), EReal.coe_le_coe_iff] at hq; linarith
    have hw_top : gStar (a • p.1 + b • q.1) ≠ ⊤ :=
      (TauCeti.convex_setOf_fenchelConjugate_coe_ne_top g) hp_top hq_top ha hb hab
    rw [← EReal.coe_toReal hw_top (hgStar_prop.ne_bot _), EReal.coe_le_coe_iff]
    have hsc_conv := (strongConvexOn_iff_convex.1 hsc_dom).2 hp_top hq_top ha hb hab
    simp only [smul_eq_mul] at hsc_conv
    linarith [mul_le_mul_of_nonneg_left hp_real ha, mul_le_mul_of_nonneg_left hq_real hb]
  · exact lsc_add_coe_of_continuous (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _)
      (by fun_prop)

/-- The constructive inverse Moreau–Yosida functional `inverseMoreauEnv g τ` belongs to
$\Gamma_0(H)$ whenever `g` is convex and has $(1 / \tau)$-Lipschitz gradient (`τ > 0`). -/
theorem isGammaZero_inverseMoreauEnv {g : H → ℝ} (hconv : ConvexOn ℝ univ g)
    {τ : ℝ≥0} (hτ : 0 < τ) (hLip : TauCeti.HasLipschitzGrad (τ : ℝ)⁻¹ g (∇ g)) :
    IsGammaZero (inverseMoreauEnv g τ) :=
  isGammaZero_fenchelConjugate (isGammaZero_fenchelConjugate_sub_quad hconv hτ hLip)

/-- **Moreau–Yosida envelope of `inverseMoreauEnv g τ` recovers `g`**: for `τ > 0`, convex
`g : H → ℝ`, and `HasLipschitzGrad (τ : ℝ)⁻¹ g (∇ g)`,
`TauCeti.moreauEnvelope (inverseMoreauEnv g τ) τ = g`. -/
theorem moreauEnvelope_inverseMoreauEnv_eq {g : H → ℝ} (hconv : ConvexOn ℝ univ g)
    {τ : ℝ≥0} (hτ : 0 < τ) (hLip : TauCeti.HasLipschitzGrad (τ : ℝ)⁻¹ g (∇ g)) :
    TauCeti.moreauEnvelope (inverseMoreauEnv g τ) τ = g := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let gE : H → EReal := fun x ↦ (g x : EReal)
  let gStar : H → EReal := TauCeti.fenchelConjugate (innerₗ H) gE
  let ψ : H → EReal := fun y ↦ gStar y + ((-(((τ : ℝ) / 2) * ‖y‖ ^ 2) : ℝ) : EReal)
  have hψ_gamma : IsGammaZero ψ := isGammaZero_fenchelConjugate_sub_quad hconv hτ hLip
  have hf_gamma : IsGammaZero (inverseMoreauEnv g τ) := isGammaZero_fenchelConjugate hψ_gamma
  have hf_conj : TauCeti.fenchelConjugate (innerₗ H) (inverseMoreauEnv g τ) = ψ :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hψ_gamma.2.1 hψ_gamma.2.2
      hψ_gamma.1.ne_bot
  let q : H → EReal := fun z ↦ (((‖z‖ ^ 2 / (2 * (τ : ℝ)) : ℝ)) : EReal)
  have hq_prop : TauCeti.IsProper q := TauCeti.isProper_coe _
  have hq_conj : TauCeti.fenchelConjugate (innerₗ H) q =
      fun y ↦ ((((τ : ℝ) / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
    have h_eq : q = fun z ↦ ((((τ : ℝ)⁻¹ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
      ext z; dsimp [q]; congr 1; ring
    rw [h_eq]
    ext y
    rw [TauCeti.fenchelConjugate_half_mul_norm_sq (inv_pos.2 hτpos) y, EReal.coe_eq_coe_iff]
    field_simp [hτpos.ne']
  have hmy_eq_ic : TauCeti.moreauYosida (inverseMoreauEnv g τ) τ =
      TauCeti.infimalConv (inverseMoreauEnv g τ) q :=
    funext fun x ↦ TauCeti.moreauYosida_eq_infimalConv (inverseMoreauEnv g τ) hτ x
  have hmy_conj :
      TauCeti.fenchelConjugate (innerₗ H) (TauCeti.moreauYosida (inverseMoreauEnv g τ) τ) =
        gStar := by
    ext y
    rw [hmy_eq_ic, TauCeti.fenchelConjugate_infimalConv (innerₗ H) hf_gamma.1 hq_prop y,
      hf_conj, hq_conj]
    exact add_neg_coe_add_coe (gStar y) (((τ : ℝ) / 2) * ‖y‖ ^ 2)
  have hmy_gamma := isGammaZero_moreauYosida hf_gamma hτ
  have hg_gamma := isGammaZero_coe hconv hLip.continuous
  have hmy_eq_gE : TauCeti.moreauYosida (inverseMoreauEnv g τ) τ = gE := by
    calc TauCeti.moreauYosida (inverseMoreauEnv g τ) τ
        = TauCeti.fenchelConjugate (innerₗ H)
            (TauCeti.fenchelConjugate (innerₗ H)
              (TauCeti.moreauYosida (inverseMoreauEnv g τ) τ)) :=
          (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
            hmy_gamma.2.1 hmy_gamma.2.2 hmy_gamma.1.ne_bot).symm
      _ = TauCeti.fenchelConjugate (innerₗ H) gStar := by rw [hmy_conj]
      _ = gE := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
            hg_gamma.2.1 hg_gamma.2.2 hg_gamma.1.ne_bot
  ext x
  have hx := congrFun hmy_eq_gE x
  rw [← TauCeti.coe_moreauEnvelope_eq_moreauYosida hf_gamma.1 hf_gamma.2.1 hf_gamma.2.2 hτ x,
    EReal.coe_eq_coe_iff] at hx
  exact hx

/-- **Existence and uniqueness of the inverse Moreau–Yosida potential**: given `τ > 0` and any
convex function `g : H → ℝ` with `(1 / τ)`-Lipschitz gradient, there exists a unique functional
$f \in \Gamma_0(H)$ satisfying `TauCeti.moreauEnvelope f τ = g`. -/
theorem existsUnique_moreauEnvelope_eq {g : H → ℝ} (hconv : ConvexOn ℝ univ g)
    {τ : ℝ≥0} (hτ : 0 < τ) (hLip : TauCeti.HasLipschitzGrad (τ : ℝ)⁻¹ g (∇ g)) :
    ∃! f : H → EReal, IsGammaZero f ∧ TauCeti.moreauEnvelope f τ = g := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  refine ⟨inverseMoreauEnv g τ,
    ⟨isGammaZero_inverseMoreauEnv hconv hτ hLip, moreauEnvelope_inverseMoreauEnv_eq hconv hτ hLip⟩,
    fun f' ⟨hf'_gamma, hf'_eq⟩ ↦ ?_⟩
  let q : H → EReal := fun z ↦ (((‖z‖ ^ 2 / (2 * (τ : ℝ)) : ℝ)) : EReal)
  have hq_prop : TauCeti.IsProper q := TauCeti.isProper_coe _
  have hq_conj : TauCeti.fenchelConjugate (innerₗ H) q =
      fun y ↦ ((((τ : ℝ) / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
    have h_eq : q = fun z ↦ ((((τ : ℝ)⁻¹ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
      ext z; dsimp [q]; congr 1; ring
    rw [h_eq]
    ext y
    rw [TauCeti.fenchelConjugate_half_mul_norm_sq (inv_pos.2 hτpos) y, EReal.coe_eq_coe_iff]
    field_simp [hτpos.ne']
  have hmy_f' : TauCeti.moreauYosida f' τ = fun x ↦ (g x : EReal) := by
    ext x
    rw [← TauCeti.coe_moreauEnvelope_eq_moreauYosida hf'_gamma.1 hf'_gamma.2.1 hf'_gamma.2.2 hτ x,
      hf'_eq]
  have hmy_f'_ic : TauCeti.moreauYosida f' τ = TauCeti.infimalConv f' q :=
    funext fun x ↦ TauCeti.moreauYosida_eq_infimalConv f' hτ x
  have hconj_eq : TauCeti.fenchelConjugate (innerₗ H) f' =
      fun y ↦ TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y +
        ((-(((τ : ℝ) / 2) * ‖y‖ ^ 2) : ℝ) : EReal) := by
    ext y
    have hq_conj_y : TauCeti.fenchelConjugate (innerₗ H) q y =
        ((((τ : ℝ) / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := congrFun hq_conj y
    have hsum : TauCeti.fenchelConjugate (innerₗ H) f' y +
        ((((τ : ℝ) / 2) * ‖y‖ ^ 2 : ℝ) : EReal) =
        TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y := by
      rw [← hq_conj_y, ← TauCeti.fenchelConjugate_infimalConv (innerₗ H) hf'_gamma.1 hq_prop y,
        ← hmy_f'_ic, hmy_f']
    rw [← hsum, add_coe_add_neg_coe]
  calc f' = TauCeti.fenchelConjugate (innerₗ H)
              (TauCeti.fenchelConjugate (innerₗ H) f') :=
          (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
            hf'_gamma.2.1 hf'_gamma.2.2 hf'_gamma.1.ne_bot).symm
    _ = inverseMoreauEnv g τ := by rw [hconj_eq, inverseMoreauEnv_def]

end InverseMoreau

/-! ### 4. Converse Strong Convexity Characterization (Planiden–Wang Lemma 2.23) -/

section ConverseStrongConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma conjugate_hasLipschitzGrad_of_strongConvexOn {g : H → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_cont : Continuous g) :
    let gStar : H → ℝ := fun y ↦
      (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y).toReal
    (∀ y, TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y ≠ ⊤) ∧
      TauCeti.HasLipschitzGrad (1 / μ) gStar (∇ gStar) := by
  intro gStar
  have hμ_inv : 0 < μ⁻¹ := inv_pos.2 hμ
  let μInv : ℝ≥0 := Real.toNNReal μ⁻¹
  have hμInv : 0 < μInv := Real.toNNReal_pos.2 hμ_inv
  have hμInv_coe : (μInv : ℝ) = μ⁻¹ := Real.coe_toNNReal _ hμ_inv.le
  let h₀ : H → EReal := fun x ↦ ((g x - μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)
  have hh₀_cont : Continuous (fun x : H ↦ g x - μ / 2 * ‖x‖ ^ 2) :=
    hg_cont.sub (continuous_const.mul (continuous_norm.pow 2))
  have hh₀_gamma : IsGammaZero h₀ :=
    isGammaZero_coe (strongConvexOn_iff_convex.1 hg_sc) hh₀_cont
  let xStar : H → H := fun y ↦ TauCeti.proximalMap h₀ μInv (μ⁻¹ • y)
  have hxStar_max : ∀ y x : H, ⟪y, x⟫_ℝ - g x + (μ / 2) * ‖x - xStar y‖ ^ 2 ≤
      ⟪y, xStar y⟫_ℝ - g (xStar y) := by
    intro y x
    have hq := TauCeti.moreauEnvelope_add_div_le_toReal_add_div hh₀_gamma.1 hh₀_gamma.2.1
      hh₀_gamma.2.2 hμInv (μ⁻¹ • y) (z := x) (EReal.coe_ne_top _)
    have he := TauCeti.moreauEnvelope_eq_toReal_add_div hh₀_gamma.1 hh₀_gamma.2.1
      hh₀_gamma.2.2 hμInv (μ⁻¹ • y)
    rw [he] at hq
    simp only [h₀, EReal.toReal_coe, hμInv_coe] at hq
    have hid : ∀ z : H, g z - μ / 2 * ‖z‖ ^ 2 + ‖μ⁻¹ • y - z‖ ^ 2 / (2 * μ⁻¹) =
        -(⟪y, z⟫_ℝ - g z) + (μ⁻¹ / 2) * ‖y‖ ^ 2 := by
      intro z
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ_inv.le, mul_pow,
        real_inner_smul_left]
      field_simp [hμ.ne']; ring
    rw [hid (TauCeti.proximalMap h₀ μInv (μ⁻¹ • y)), hid x] at hq
    have hdiv_eq : ‖x - TauCeti.proximalMap h₀ μInv (μ⁻¹ • y)‖ ^ 2 / (2 * μ⁻¹) =
        (μ / 2) * ‖x - xStar y‖ ^ 2 := by
      dsimp [xStar]; field_simp [hμ.ne']
    linarith
  have hnot_top : ∀ y, TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y ≠ ⊤ := by
    intro y
    refine ne_top_of_le_ne_top (EReal.coe_ne_top (⟪y, xStar y⟫_ℝ - g (xStar y)))
      (TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_)
    rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hnonneg : 0 ≤ (μ / 2) * ‖x - xStar y‖ ^ 2 := by positivity
    linarith [hxStar_max y x]
  have hgStar_eval : ∀ y, gStar y = ⟪y, xStar y⟫_ℝ - g (xStar y) := by
    intro y
    have hle : gStar y ≤ ⟪y, xStar y⟫_ℝ - g (xStar y) := by
      rw [← EReal.coe_le_coe_iff,
        TauCeti.coe_toReal_fenchelConjugate_coe (hnot_top y)]
      refine TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_
      rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hnonneg : 0 ≤ (μ / 2) * ‖x - xStar y‖ ^ 2 := by positivity
      linarith [hxStar_max y x]
    have hge : ⟪y, xStar y⟫_ℝ - g (xStar y) ≤ gStar y := by
      have hfy := TauCeti.inner_sub_toReal_fenchelConjugate_le (hnot_top y) (xStar y)
      rw [real_inner_comm] at hfy
      linarith
    linarith
  have hlip_x : ∀ y₁ y₂ : H, ‖xStar y₁ - xStar y₂‖ ≤ (1 / μ) * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have h1 := hxStar_max y₁ (xStar y₂)
    have h2 := hxStar_max y₂ (xStar y₁)
    rw [norm_sub_rev (xStar y₂) (xStar y₁)] at h1
    have hinner : ⟪y₁, xStar y₁⟫_ℝ - ⟪y₁, xStar y₂⟫_ℝ +
        (⟪y₂, xStar y₂⟫_ℝ - ⟪y₂, xStar y₁⟫_ℝ) = ⟪y₁ - y₂, xStar y₁ - xStar y₂⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    have hsq : μ * ‖xStar y₁ - xStar y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ * ‖xStar y₁ - xStar y₂‖ := by
      nlinarith [real_inner_le_norm (y₁ - y₂) (xStar y₁ - xStar y₂)]
    by_cases h0 : ‖xStar y₁ - xStar y₂‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖xStar y₁ - xStar y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hle := le_of_mul_le_mul_right
        (by simpa [sq, mul_assoc] using hsq :
          (μ * ‖xStar y₁ - xStar y₂‖) * ‖xStar y₁ - xStar y₂‖ ≤
            ‖y₁ - y₂‖ * ‖xStar y₁ - xStar y₂‖) hpos
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hμ, mul_comm]
      exact hle
  have hderiv : ∀ y : H, HasFDerivAt gStar (innerSL ℝ (xStar y)) y := by
    intro y
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : H) (mul_pos hμ hc)] with h hh
    have hh_norm : ‖h‖ ≤ μ * c := by
      simpa [dist_zero_right] using (Metric.mem_ball.1 hh).le
    have hlow : 0 ≤ gStar (y + h) - gStar y - ⟪xStar y, h⟫_ℝ := by
      have hmax := hxStar_max (y + h) (xStar y)
      rw [hgStar_eval (y + h), hgStar_eval y]
      have hinner : ⟪y + h, xStar y⟫_ℝ - ⟪y, xStar y⟫_ℝ = ⟪xStar y, h⟫_ℝ := by
        rw [inner_add_left, real_inner_comm h (xStar y)]; ring
      nlinarith [sq_nonneg ‖xStar y - xStar (y + h)‖,
        mul_nonneg (by positivity : 0 ≤ μ / 2) (sq_nonneg ‖xStar y - xStar (y + h)‖)]
    have hupp : gStar (y + h) - gStar y - ⟪xStar y, h⟫_ℝ ≤ (1 / μ) * ‖h‖ ^ 2 := by
      have hmax := hxStar_max y (xStar (y + h))
      rw [hgStar_eval (y + h), hgStar_eval y]
      have hinner : ⟪y + h, xStar (y + h)⟫_ℝ - ⟪y, xStar (y + h)⟫_ℝ - ⟪xStar y, h⟫_ℝ =
          ⟪xStar (y + h) - xStar y, h⟫_ℝ := by
        rw [inner_add_left, inner_sub_left, real_inner_comm h (xStar (y + h)),
          real_inner_comm h (xStar y)]; ring
      have hcs : ⟪xStar (y + h) - xStar y, h⟫_ℝ ≤ ‖xStar (y + h) - xStar y‖ * ‖h‖ :=
        real_inner_le_norm _ _
      have hlip := hlip_x (y + h) y
      rw [add_sub_cancel_left] at hlip
      nlinarith [norm_nonneg h, sq_nonneg ‖xStar (y + h) - xStar y‖,
        mul_nonneg (by positivity : 0 ≤ μ / 2) (sq_nonneg ‖xStar (y + h) - xStar y‖)]
    rw [Real.norm_eq_abs, innerSL_apply_apply, abs_of_nonneg hlow]
    calc gStar (y + h) - gStar y - ⟪xStar y, h⟫_ℝ
        ≤ (1 / μ) * ‖h‖ ^ 2 := hupp
      _ = ((1 / μ) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
          gcongr
          rw [one_div, inv_mul_eq_div, div_le_iff₀ hμ, mul_comm]
          exact hh_norm
  have hgrad_eq : ∇ gStar = xStar :=
    funext fun y ↦ gradient_eq_of_hasFDerivAt_innerSL (hderiv y)
  refine ⟨hnot_top, by positivity, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · rw [hgrad_eq]; exact hderiv y
  · rw [hgrad_eq]; exact hlip_x y₁ y₂

private lemma hasLipschitzGrad_moreauEnvelope_of_gammaZero {f : H → EReal}
    (hf : IsGammaZero f) {τ : ℝ≥0} (hτ : 0 < τ) :
    TauCeti.HasLipschitzGrad (τ : ℝ)⁻¹ (TauCeti.moreauEnvelope f τ)
      (∇ (TauCeti.moreauEnvelope f τ)) := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  refine ⟨inv_nonneg.2 hτpos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [TauCeti.gradient_moreauEnvelope hf.1 hf.2.1 hf.2.2 hτ x]
    exact (TauCeti.hasGradientAt_moreauEnvelope hf.1 hf.2.1 hf.2.2 hτ x).hasFDerivAt
  · have hlip :=
      (TauCeti.lipschitzWith_gradient_moreauEnvelope hf.1 hf.2.1 hf.2.2 hτ).dist_le_mul x y
    simpa [dist_eq_norm, NNReal.coe_inv] using hlip

private lemma isStronglyConvexEReal_of_strongConvexOn_moreauEnvelope_lt {f : H → EReal}
    (hf : IsGammaZero f) {τ : ℝ≥0} (hτ : 0 < τ) {μ : ℝ} (hμ : 0 < μ)
    (hmu_lt : μ < (τ : ℝ)⁻¹)
    (hEnv : StrongConvexOn univ μ (TauCeti.moreauEnvelope f τ)) :
    ∃ σ > 0, IsStronglyConvexEReal σ f := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let g := TauCeti.moreauEnvelope f τ
  have hg_conv : ConvexOn ℝ univ g := TauCeti.convexOn_moreauEnvelope hf.1 hf.2.1 hf.2.2 hτ
  have hg_cont : Continuous g :=
    (TauCeti.differentiable_moreauEnvelope hf.1 hf.2.1 hf.2.2 hτ).continuous
  have hg_lip : TauCeti.HasLipschitzGrad (τ : ℝ)⁻¹ g (∇ g) :=
    hasLipschitzGrad_moreauEnvelope_of_gammaZero hf hτ
  have hconj := conjugate_hasLipschitzGrad_of_strongConvexOn hμ hEnv hg_cont
  let gStar : H → ℝ := fun y ↦
    (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y).toReal
  have hnot_top : ∀ y, TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y ≠ ⊤ :=
    hconj.1
  have hgStar_lip : TauCeti.HasLipschitzGrad (1 / μ) gStar (∇ gStar) := hconj.2
  have hgStar_conv : ConvexOn ℝ univ gStar := by
    have hc := TauCeti.convexOn_toReal_fenchelConjugate_coe g
    have hdom : {y : H | TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y ≠ ⊤} =
        univ := eq_univ_of_forall hnot_top
    rwa [hdom] at hc
  let ψ : H → ℝ := fun y ↦ gStar y - ((τ : ℝ) / 2) * ‖y‖ ^ 2
  have hψ_conv : ConvexOn ℝ univ ψ := by
    have hsc_dom : StrongConvexOn {y : H |
        TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y ≠ ⊤} (τ : ℝ)
        gStar := by
      simpa [gStar, inv_inv] using
        TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad
          (inv_pos.2 hτpos) hg_conv hg_lip
    have hdom : {y : H | TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (g x : EReal)) y ≠ ⊤} =
        univ := eq_univ_of_forall hnot_top
    rw [hdom] at hsc_dom
    exact strongConvexOn_iff_convex.1 hsc_dom
  have hψ_deriv : ∀ y : H, HasFDerivAt ψ (innerSL ℝ (∇ gStar y - (τ : ℝ) • y)) y := fun y ↦ by
    have hq : HasFDerivAt (fun z : H ↦ ((τ : ℝ) / 2) * ‖z‖ ^ 2) (innerSL ℝ ((τ : ℝ) • y)) y := by
      convert (((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_mul ((τ : ℝ) / 2)).congr_fderiv ?_
      ext w
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul]
      ring
    refine ((hgStar_lip.hasFDerivAt y).sub hq).congr_fderiv ?_
    ext w
    simp
  have hψ_grad : ∇ ψ = fun y ↦ ∇ gStar y - (τ : ℝ) • y :=
    funext fun y ↦ gradient_eq_of_hasFDerivAt_innerSL (hψ_deriv y)
  have htau_lt_inv_mu : (τ : ℝ) < 1 / μ := by
    rw [lt_div_iff₀ hμ]
    have h1 := mul_lt_mul_of_pos_right hmu_lt hτpos
    rwa [inv_mul_cancel₀ hτpos.ne', mul_comm] at h1
  let Lψ : ℝ := 1 / μ - (τ : ℝ)
  have hLψ_pos : 0 < Lψ := sub_pos.2 htau_lt_inv_mu
  have hψ_quad : ∀ u v : H, ψ v ≤ ψ u + ⟪∇ ψ u, v - u⟫_ℝ + (Lψ / 2) * ‖v - u‖ ^ 2 := by
    intro u v
    have hub := hgStar_lip.apply_le_add_inner_add_div_norm_sq u v
    rw [hψ_grad]
    dsimp only [ψ, Lψ]
    have hnorm : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
      have h1 := norm_add_sq_real u (v - u)
      rw [show u + (v - u) = v by abel] at h1
      linarith
    have hinner : ⟪∇ gStar u - (τ : ℝ) • u, v - u⟫_ℝ =
        ⟪∇ gStar u, v - u⟫_ℝ - (τ : ℝ) * ⟪u, v - u⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left]
    rw [hnorm, hinner]
    linarith
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLψ_pos hψ_conv
    (fun y ↦ hψ_grad ▸ hψ_deriv y) hψ_quad
  have hψ_lip : TauCeti.HasLipschitzGrad Lψ ψ (∇ ψ) := by
    refine ⟨hLψ_pos.le, fun y ↦ hψ_grad ▸ hψ_deriv y, fun u v ↦ ?_⟩
    have hbh_uv := hbh u v
    have hcs : ⟪∇ ψ u - ∇ ψ v, u - v⟫_ℝ ≤ ‖∇ ψ u - ∇ ψ v‖ * ‖u - v‖ := real_inner_le_norm _ _
    by_cases h0 : ‖∇ ψ u - ∇ ψ v‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖∇ ψ u - ∇ ψ v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsq : ‖∇ ψ u - ∇ ψ v‖ ^ 2 ≤ (Lψ * ‖u - v‖) * ‖∇ ψ u - ∇ ψ v‖ := by
        nlinarith [hLψ_pos]
      exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
  let σ : ℝ := 1 / Lψ
  have hσ_pos : 0 < σ := one_div_pos.2 hLψ_pos
  have hψStar_sc :=
    TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hLψ_pos hψ_conv hψ_lip
  have huniq := existsUnique_moreauEnvelope_eq hg_conv hτ hg_lip
  have hf_eq_inv : f = inverseMoreauEnv g τ :=
    huniq.unique ⟨hf, rfl⟩
      ⟨isGammaZero_inverseMoreauEnv hg_conv hτ hg_lip,
        moreauEnvelope_inverseMoreauEnv_eq hg_conv hτ hg_lip⟩
  have hinv_eq_ψStar : inverseMoreauEnv g τ =
      TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (ψ y : EReal)) := by
    rw [inverseMoreauEnv_def]
    congr 1; ext y
    rw [← EReal.coe_toReal (hnot_top y) (TauCeti.fenchelConjugate_coe_ne_bot g y),
      ← EReal.coe_add]
    congr 1
  refine ⟨σ, hσ_pos, ?_⟩
  rw [hf_eq_inv, hinv_eq_ψStar]
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  rw [add_neg_coe_le_coe_iff] at hp hq ⊢
  let ψStar := TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (ψ y : EReal))
  have hψStar_bot : ∀ x, ψStar x ≠ ⊥ := TauCeti.fenchelConjugate_coe_ne_bot ψ
  have hp_top : ψStar p.1 ≠ ⊤ := fun htop ↦ by
    change ψStar p.1 ≤ _ at hp; rw [htop] at hp; exact EReal.coe_ne_top _ (top_le_iff.1 hp)
  have hq_top : ψStar q.1 ≠ ⊤ := fun htop ↦ by
    change ψStar q.1 ≤ _ at hq; rw [htop] at hq; exact EReal.coe_ne_top _ (top_le_iff.1 hq)
  have hp_real : (ψStar p.1).toReal - σ / 2 * ‖p.1‖ ^ 2 ≤ p.2 := by
    change ψStar p.1 ≤ _ at hp
    rw [← EReal.coe_toReal hp_top (hψStar_bot p.1), EReal.coe_le_coe_iff] at hp; linarith
  have hq_real : (ψStar q.1).toReal - σ / 2 * ‖q.1‖ ^ 2 ≤ q.2 := by
    change ψStar q.1 ≤ _ at hq
    rw [← EReal.coe_toReal hq_top (hψStar_bot q.1), EReal.coe_le_coe_iff] at hq; linarith
  have hw_top : ψStar (a • p.1 + b • q.1) ≠ ⊤ :=
    (TauCeti.convex_setOf_fenchelConjugate_coe_ne_top ψ) hp_top hq_top ha hb hab
  change ψStar (a • p.1 + b • q.1) ≤ _
  rw [← EReal.coe_toReal hw_top (hψStar_bot _), EReal.coe_le_coe_iff]
  have hsc_conv := (strongConvexOn_iff_convex.1 hψStar_sc).2 hp_top hq_top ha hb hab
  simp only [smul_eq_mul] at hsc_conv
  linarith [mul_le_mul_of_nonneg_left hp_real ha, mul_le_mul_of_nonneg_left hq_real hb]

private lemma isStronglyConvexEReal_of_strongConvexOn_moreauEnvelope_eq {f : H → EReal}
    (hf : IsGammaZero f) {τ : ℝ≥0} (hτ : 0 < τ)
    (hEnv : StrongConvexOn univ (τ : ℝ)⁻¹ (TauCeti.moreauEnvelope f τ)) :
    ∃ σ > 0, IsStronglyConvexEReal σ f := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let g := TauCeti.moreauEnvelope f τ
  have hg_lip : TauCeti.HasLipschitzGrad (τ : ℝ)⁻¹ g (∇ g) :=
    hasLipschitzGrad_moreauEnvelope_of_gammaZero hf hτ
  let x₀ : H := -((τ : ℝ) • ∇ g 0)
  have hg_quad : ∀ x : H, g x = g 0 + ⟪∇ g 0, x⟫_ℝ + ((τ : ℝ)⁻¹ / 2) * ‖x‖ ^ 2 := by
    intro x
    have hlow := hEnv.add_inner_add_half_le_of_hasFDerivAt (hg_lip.hasFDerivAt 0) x
    have hupp := hg_lip.apply_le_add_inner_add_div_norm_sq 0 x
    simp only [sub_zero] at hlow hupp
    linarith
  have h_expand : ∀ z : H,
      g 0 + ⟪∇ g 0, z⟫_ℝ + ((τ : ℝ)⁻¹ / 2) * ‖z‖ ^ 2 =
        (g 0 - ((τ : ℝ) / 2) * ‖∇ g 0‖ ^ 2) + ((τ : ℝ)⁻¹ / 2) * ‖z - x₀‖ ^ 2 := by
    intro z
    have hn : ‖z - x₀‖ ^ 2 =
        ‖z‖ ^ 2 + 2 * (τ : ℝ) * ⟪∇ g 0, z⟫_ℝ + (τ : ℝ) ^ 2 * ‖∇ g 0‖ ^ 2 := by
      rw [show z - x₀ = z + (τ : ℝ) • ∇ g 0 by simp [x₀], norm_add_sq_real,
        real_inner_smul_right, real_inner_comm z (∇ g 0), norm_smul,
        Real.norm_of_nonneg hτpos.le, mul_pow]
      ring
    rw [hn]; field_simp [hτpos.ne']; ring
  have hf_top_of_ne : ∀ x : H, x ≠ x₀ → f x = ⊤ := by
    intro x hx
    by_contra hne_top
    have hx_sub : x - x₀ ≠ 0 := sub_ne_zero.2 hx
    have hx_pos : 0 < ‖x - x₀‖ := norm_pos_iff.2 hx_sub
    have h_arb : ∀ R : ℝ, 0 < R →
        (g 0 - ((τ : ℝ) / 2) * ‖∇ g 0‖ ^ 2) + ((τ : ℝ)⁻¹ / 2) * ‖x - x₀‖ ^ 2 + R ≤
          (f x).toReal := by
      intro R hR
      let R' : ℝ := R * (τ : ℝ) / ‖x - x₀‖
      have hR' : 0 < R' := by positivity
      let yR' : H := x + (R' / ‖x - x₀‖) • (x - x₀)
      have hleR' := TauCeti.moreauEnvelope_le_toReal_add_div hf.1 hf.2.1 hf.2.2 hτ yR' hne_top
      change g yR' ≤ (f x).toReal + ‖yR' - x‖ ^ 2 / (2 * (τ : ℝ)) at hleR'
      rw [hg_quad yR', h_expand yR'] at hleR'
      have hyR'_x : yR' - x = (R' / ‖x - x₀‖) • (x - x₀) := by simp [yR']
      have hyR'_x₀ : yR' - x₀ = (1 + R' / ‖x - x₀‖) • (x - x₀) := by
        simp only [yR', add_sub_right_comm, add_smul, one_smul]
      have hnorm_yR' : ‖yR' - x₀‖ ^ 2 = (‖x - x₀‖ + R') ^ 2 := by
        rw [hyR'_x₀, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        have : (1 + R' / ‖x - x₀‖) * ‖x - x₀‖ = ‖x - x₀‖ + R' := by field_simp [hx_pos.ne']
        calc (1 + R' / ‖x - x₀‖) ^ 2 * ‖x - x₀‖ ^ 2
            = ((1 + R' / ‖x - x₀‖) * ‖x - x₀‖) ^ 2 := by ring
          _ = (‖x - x₀‖ + R') ^ 2 := by rw [this]
      have hnorm_yR'x : ‖yR' - x‖ ^ 2 = R' ^ 2 := by
        rw [hyR'_x, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        have : (R' / ‖x - x₀‖) * ‖x - x₀‖ = R' := div_mul_cancel₀ _ hx_pos.ne'
        calc (R' / ‖x - x₀‖) ^ 2 * ‖x - x₀‖ ^ 2
            = ((R' / ‖x - x₀‖) * ‖x - x₀‖) ^ 2 := by ring
          _ = R' ^ 2 := by rw [this]
      rw [hnorm_yR', hnorm_yR'x] at hleR'
      have h_algR' : ((τ : ℝ)⁻¹ / 2) * (‖x - x₀‖ + R') ^ 2 - R' ^ 2 / (2 * (τ : ℝ)) =
          ((τ : ℝ)⁻¹ / 2) * ‖x - x₀‖ ^ 2 + R := by
        dsimp [R']; field_simp [hτpos.ne', hx_pos.ne']; ring
      linarith
    have hcontra := h_arb (|(f x).toReal - (g 0 - ((τ : ℝ) / 2) * ‖∇ g 0‖ ^ 2) -
        ((τ : ℝ)⁻¹ / 2) * ‖x - x₀‖ ^ 2| + 1) (by positivity)
    linarith [le_abs_self ((f x).toReal - (g 0 - ((τ : ℝ) / 2) * ‖∇ g 0‖ ^ 2) -
      ((τ : ℝ)⁻¹ / 2) * ‖x - x₀‖ ^ 2)]
  refine ⟨1, zero_lt_one, fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  rw [add_neg_coe_le_coe_iff] at hp hq ⊢
  have hp_eq : p.1 = x₀ := by
    by_contra hne; rw [hf_top_of_ne p.1 hne] at hp; exact EReal.coe_ne_top _ (top_le_iff.1 hp)
  have hq_eq : q.1 = x₀ := by
    by_contra hne; rw [hf_top_of_ne q.1 hne] at hq; exact EReal.coe_ne_top _ (top_le_iff.1 hq)
  have hw_eq : a • p.1 + b • q.1 = x₀ := by rw [hp_eq, hq_eq, ← add_smul, hab, one_smul]
  cases hfx₀ : f x₀ with
  | bot => exact absurd hfx₀ (hf.1.ne_bot x₀)
  | top =>
    rw [hp_eq, hfx₀] at hp
    exact absurd (top_le_iff.1 hp) (EReal.coe_ne_top _)
  | coe r =>
    rw [hp_eq, hfx₀, EReal.coe_le_coe_iff] at hp
    rw [hq_eq, hfx₀, EReal.coe_le_coe_iff] at hq
    rw [hw_eq, hfx₀, EReal.coe_le_coe_iff]
    have hr : r = a * r + b * r := by
      calc r = (a + b) * r := by rw [hab, one_mul]
        _ = a * r + b * r := add_mul a b r
    nlinarith

/-- **Converse strong convexity of the Moreau–Yosida envelope**: if $f \in \Gamma_0(H)$ and
`TauCeti.moreauEnvelope f τ` is $\mu$-strongly convex ($\mu > 0$, $\tau > 0$), then $f$ is
strongly convex with some modulus $\sigma > 0$. -/
theorem isStronglyConvexEReal_of_strongConvexOn_moreauEnvelope {f : H → EReal}
    (hf : IsGammaZero f) {τ : ℝ≥0} (hτ : 0 < τ) {μ : ℝ} (hμ : 0 < μ)
    (hEnv : StrongConvexOn univ μ (TauCeti.moreauEnvelope f τ)) :
    ∃ σ > 0, IsStronglyConvexEReal σ f := by
  by_cases hnt : Nontrivial H
  · have hg_lip : TauCeti.HasLipschitzGrad (τ : ℝ)⁻¹ (TauCeti.moreauEnvelope f τ)
        (∇ (TauCeti.moreauEnvelope f τ)) :=
      hasLipschitzGrad_moreauEnvelope_of_gammaZero hf hτ
    obtain ⟨x, y, hxy⟩ := exists_pair_ne H
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have h1 := TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn hEnv hg_lip.hasFDerivAt x y
    have h2 := hg_lip.lipschitz x y
    have hmu_le : μ ≤ (τ : ℝ)⁻¹ := le_of_mul_le_mul_right (h1.trans h2) hpos
    rcases lt_or_eq_of_le hmu_le with hlt | heq
    · exact isStronglyConvexEReal_of_strongConvexOn_moreauEnvelope_lt hf hτ hμ hlt hEnv
    · exact isStronglyConvexEReal_of_strongConvexOn_moreauEnvelope_eq hf hτ (heq ▸ hEnv)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, zero_lt_one, fun p hp q hq a b ha hb hab ↦ ?_⟩
    have hpq : p.1 = q.1 := Subsingleton.elim p.1 q.1
    have hw_q : a • p.1 + b • q.1 = q.1 := Subsingleton.elim _ _
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    rw [add_neg_coe_le_coe_iff] at hp hq ⊢
    cases hfq : f q.1 with
    | bot => exact absurd hfq (hf.1.ne_bot q.1)
    | top =>
      rw [hfq] at hq
      exact absurd (top_le_iff.1 hq) (EReal.coe_ne_top _)
    | coe r =>
      rw [hpq, hfq, EReal.coe_le_coe_iff] at hp
      rw [hfq, EReal.coe_le_coe_iff] at hq
      rw [hw_q, hfq, EReal.coe_le_coe_iff]
      have hr : r = a * r + b * r := by
        calc r = (a + b) * r := by rw [hab, one_mul]
          _ = a * r + b * r := add_mul a b r
      nlinarith

/-- **Strong convexity equivalence for Moreau–Yosida envelopes (Planiden–Wang Lemma 2.23)**:
a functional $f \in \Gamma_0(H)$ is strongly convex if and only if its Moreau–Yosida envelope
`TauCeti.moreauEnvelope f τ` is strongly convex ($\tau > 0$). -/
theorem isStronglyConvexEReal_iff_strongConvexOn_moreauEnvelope {f : H → EReal}
    (hf : IsGammaZero f) {τ : ℝ≥0} (hτ : 0 < τ) :
    (∃ σ > 0, IsStronglyConvexEReal σ f) ↔
      ∃ μ > 0, StrongConvexOn univ μ (TauCeti.moreauEnvelope f τ) := by
  refine ⟨fun ⟨σ, hσ, hfs⟩ ↦ ?_, fun ⟨μ, hμ, hEnv⟩ ↦
    isStronglyConvexEReal_of_strongConvexOn_moreauEnvelope hf hτ hμ hEnv⟩
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  exact ⟨σ / (1 + (τ : ℝ) * σ), by positivity, strongConvexOn_moreauEnvelope hf hσ hfs hτ⟩

end ConverseStrongConvex

/-! ### 5. Nontrivial Hilbert-Space Witnesses and Sharpness -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic energy `x ↦ ((σ / 2) * ‖x‖ ^ 2 : EReal)` is `σ`-strongly convex on any real
inner product space. -/
theorem isStronglyConvexEReal_half_mul_norm_sq (σ : ℝ) :
    IsStronglyConvexEReal σ (fun x : H ↦ (((σ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  rw [isStronglyConvexEReal_coe_iff]
  exact TauCeti.strongConvexOn_half_mul_norm_sq σ

/-- Sharpness witness: on any nontrivial real inner product space, the zero functional `0` is not
`σ`-strongly convex for any `σ > 0`. -/
theorem not_isStronglyConvexEReal_zero_of_nontrivial [Nontrivial H] {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsStronglyConvexEReal σ (0 : H → EReal) := by
  intro hsc
  have h0 : (0 : H → EReal) = fun x ↦ (((0 : ℝ)) : EReal) := rfl
  rw [h0, isStronglyConvexEReal_coe_iff] at hsc
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_ne_zero hne
  have hmid := hsc.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  nlinarith

/-- Explicit inverse Moreau–Yosida recovery on quadratic potentials: for `0 < τ`, the unique
$\Gamma_0(H)$ functional whose `τ`-Moreau envelope equals `((τ⁻¹) / 2) * ‖x‖ ^ 2` recovers `g`
under `TauCeti.moreauEnvelope`. -/
theorem inverseMoreauEnv_half_mul_norm_sq [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) :
    TauCeti.moreauEnvelope
      (inverseMoreauEnv (fun x : H ↦ (((τ : ℝ)⁻¹ / 2) * ‖x‖ ^ 2)) τ) τ =
      fun x : H ↦ (((τ : ℝ)⁻¹ / 2) * ‖x‖ ^ 2) := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hinv_pos : (0 : ℝ) < (τ : ℝ)⁻¹ := inv_pos.2 hτpos
  have hconv : ConvexOn ℝ univ (fun x : H ↦ (((τ : ℝ)⁻¹ / 2) * ‖x‖ ^ 2)) :=
    TauCeti.convexOn_half_mul_norm_sq hinv_pos.le
  have hLip : TauCeti.HasLipschitzGrad (τ : ℝ)⁻¹
      (fun x : H ↦ (((τ : ℝ)⁻¹ / 2) * ‖x‖ ^ 2))
      (∇ (fun x : H ↦ (((τ : ℝ)⁻¹ / 2) * ‖x‖ ^ 2))) := by
    have hgrad : ∇ (fun x : H ↦ (((τ : ℝ)⁻¹ / 2) * ‖x‖ ^ 2)) = fun x : H ↦ (τ : ℝ)⁻¹ • x := by
      ext x
      have hd : HasFDerivAt (fun z : H ↦ (((τ : ℝ)⁻¹ / 2) * ‖z‖ ^ 2))
          (innerSL ℝ ((τ : ℝ)⁻¹ • x)) x := by
        convert (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul
          ((τ : ℝ)⁻¹ / 2)).congr_fderiv ?_
        ext w
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
          real_inner_smul_left, smul_eq_mul]
        ring
      exact gradient_eq_of_hasFDerivAt_innerSL hd
    rw [hgrad]
    simpa [one_div] using TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := H) hinv_pos.le
  exact moreauEnvelope_inverseMoreauEnv_eq hconv hτ hLip

end Witnesses

end VariationalAnalysis
