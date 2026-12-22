module

public import PaperLib.Analysis.PositiveTypeOperator.Interpolation
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Operator-Induced Banach Scales of Positive-Type Operators

Given a bounded linear operator $G \in \mathcal{L}(E)$ on a real Banach space $E$, its
Balakrishnan fractional powers $G^\tau$ ($\tau \ge 0$) generate a one-parameter scale of normed
subspaces $(X^\tau(G), \|\cdot\|_{X^\tau(G)})_{\tau \in \mathbb{R}}$ inside $E$:

* for $\tau > 0$, $X^\tau(G) = \mathrm{ran}(G^\tau)$ equipped with the preimage norm
  $\|G^\tau w\|_{X^\tau(G)} = \|w\|$ (well-defined whenever $G$ is injective, since $\ker(G^\tau)
  = \ker(G) = \{0\}$);
* for $\tau = 0$, $X^0(G) = E$ with $\|u\|_{X^0(G)} = \|u\|$;
* for $\tau < 0$, $X^\tau(G) = E$ equipped with the weaker operator-weighted norm
  $\|u\|_{X^\tau(G)} = \|G^{-\tau} u\|$.

For $\tau \ge 0$, $(X^\tau(G), \|\cdot\|_{X^\tau(G)})$ is complete (isometrically isomorphic to
$E$ via $G^\tau$ for $\tau > 0$ and via the identity for $\tau = 0$). Across the entire real line,
$\tau_1 \le \tau_2$ yields a continuous linear inclusion $X^{\tau_2}(G) \hookrightarrow
X^{\tau_1}(G)$ bounded by $\|G^{\tau_2 - \tau_1}\|$, and any strict triple $\tau_1 < \tau_2 <
\tau_3$ satisfies the logarithmic convexity / moment interpolation estimate
$$\|u\|_{X^{\tau_2}(G)} \le c \, \|u\|_{X^{\tau_1}(G)}^{(\tau_3 - \tau_2)/(\tau_3 - \tau_1)}
  \|u\|_{X^{\tau_3}(G)}^{(\tau_2 - \tau_1)/(\tau_3 - \tau_1)} \qquad (u \in X^{\tau_3}(G)).$$

## References

* S. G. Krein, Ju. I. Petunin, *Scales of Banach spaces*, Russian Math. Surveys **21** (1966),
  85–159.
* R. Plato, *Iterative and Other Methods for Linear Ill-Posed Equations*, Habilitationsschrift,
  TU Berlin, 1995.
* M. Haase, *The Functional Calculus for Sectorial Operators*, Operator Theory: Advances and
  Applications, Vol. 169, Birkhäuser, Basel, 2006.
* Bernd Hofmann, Chantal Klinkhammer, Robert Plato, *New results for variational regularization
  with oversmoothing penalty term in Banach spaces*, arXiv:2305.00232 (2023) (source licensed
  under CC BY 4.0).

## Main declarations

* `ContinuousLinearMap.posTypeScaleSubmodule`, `ContinuousLinearMap.posTypeScaleNorm`:
  the scale submodule $X^\tau(G) \le E$ and totalized scale norm $\|\cdot\|_{X^\tau(G)}$ on $E$,
  together with complete algebraic and metric API at $\tau \le 0$, $\tau = 0$, $\tau = 1$ (holding
  for any injective $G \in \mathcal{L}(E)$ without positivity or completeness hypotheses), and
  general $\tau \in \mathbb{R}$.
* `ContinuousLinearMap.PosTypeScale`, `ContinuousLinearMap.posTypeScaleIsoOfPos`,
  `ContinuousLinearMap.posTypeScaleIsoZero`,
  `ContinuousLinearMap.completeSpace_posTypeScale_of_pos`,
  `ContinuousLinearMap.completeSpace_posTypeScale_of_nonneg`:
  bundled normed vector space $X^\tau(G)$ for $\tau \in \mathbb{R}$, linear isometric
  equivalences $E \simeq_{\mathrm{li}} X^\tau(G)$ for $\tau > 0$ and $\tau = 0$, and Banach
  completeness for $\tau \ge 0$.
* `ContinuousLinearMap.posTypeScaleSubmodule_antitone`,
  `ContinuousLinearMap.posTypeScaleNorm_le_of_le`,
  `ContinuousLinearMap.posTypeScaleInclusion`:
  antitone submodule hierarchy $X^{\tau_2}(G) \le X^{\tau_1}(G)$ and continuous linear embeddings
  for $\tau_1 \le \tau_2$.
* `ContinuousLinearMap.exists_posTypeScaleNorm_le_interp`:
  three-norm scale interpolation inequality across arbitrary $\tau_1 < \tau_2 < \tau_3$.
-/

public section
noncomputable section

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### 1. Scale submodules and totalized scale norms -/

section ScaleDefs

/-- The operator-induced scale submodule $X^\tau(G) \le E$ associated with $G \in \mathcal{L}(E)$
and real index $\tau \in \mathbb{R}$: equal to $\mathrm{ran}(G^\tau)$ for $\tau > 0$ and to the
ambient space $\top$ for $\tau \le 0$. -/
def posTypeScaleSubmodule (G : E →L[ℝ] E) (τ : ℝ) : Submodule ℝ E :=
  if 0 < τ then LinearMap.range (G.posTypePow τ : E →ₗ[ℝ] E) else ⊤

/-- Definitional unfolding of `posTypeScaleSubmodule`. -/
theorem posTypeScaleSubmodule_def (G : E →L[ℝ] E) (τ : ℝ) :
    G.posTypeScaleSubmodule τ =
      if 0 < τ then LinearMap.range (G.posTypePow τ : E →ₗ[ℝ] E) else ⊤ := by
  rw [posTypeScaleSubmodule]

/-- For $\tau > 0$, `G.posTypeScaleSubmodule τ` equals the range of `G.posTypePow τ`. -/
@[simp, grind =]
theorem posTypeScaleSubmodule_of_pos (G : E →L[ℝ] E) {τ : ℝ} (hτ : 0 < τ) :
    G.posTypeScaleSubmodule τ = LinearMap.range (G.posTypePow τ : E →ₗ[ℝ] E) := by
  rw [posTypeScaleSubmodule_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]

/-- For $\tau \le 0$, `G.posTypeScaleSubmodule τ` is the full space $\top$. -/
@[simp, grind =]
theorem posTypeScaleSubmodule_of_nonpos (G : E →L[ℝ] E) {τ : ℝ} (hτ : τ ≤ 0) :
    G.posTypeScaleSubmodule τ = ⊤ := by
  rw [posTypeScaleSubmodule_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ)]

/-- At $\tau = 0$, `G.posTypeScaleSubmodule 0 = ⊤`. -/
@[grind =]
theorem posTypeScaleSubmodule_zero (G : E →L[ℝ] E) :
    G.posTypeScaleSubmodule 0 = ⊤ :=
  G.posTypeScaleSubmodule_of_nonpos le_rfl

/-- At $\tau = 1$, `G.posTypeScaleSubmodule 1` equals the range of $G$. -/
@[grind =]
theorem posTypeScaleSubmodule_one (G : E →L[ℝ] E) :
    G.posTypeScaleSubmodule 1 = LinearMap.range (G : E →ₗ[ℝ] E) := by
  rw [G.posTypeScaleSubmodule_of_pos zero_lt_one, posTypePow_one]

/-- Membership characterization for `G.posTypeScaleSubmodule τ` when $\tau > 0$. -/
theorem mem_posTypeScaleSubmodule_of_pos {G : E →L[ℝ] E} {τ : ℝ} (hτ : 0 < τ) {u : E} :
    u ∈ G.posTypeScaleSubmodule τ ↔ ∃ w : E, G.posTypePow τ w = u := by
  rw [G.posTypeScaleSubmodule_of_pos hτ, LinearMap.mem_range]
  rfl

/-- Every vector belongs to `G.posTypeScaleSubmodule τ` when $\tau \le 0$. -/
theorem mem_posTypeScaleSubmodule_of_nonpos {G : E →L[ℝ] E} {τ : ℝ} (hτ : τ ≤ 0) (u : E) :
    u ∈ G.posTypeScaleSubmodule τ := by
  rw [G.posTypeScaleSubmodule_of_nonpos hτ]
  trivial

/-- Totalized scale norm $\|u\|_{X^\tau(G)}$ on $E$ for $\tau \in \mathbb{R}$:
for $\tau > 0$, equal to $\|w\|$ when $u = G^\tau w \in \mathrm{ran}(G^\tau)$ (chosen via
classical choice and independent of the preimage whenever $G^\tau$ is injective) and totalized to
$0$ outside $\mathrm{ran}(G^\tau)$; for $\tau \le 0$, equal to $\|G^{-\tau} u\|$. -/
def posTypeScaleNorm (G : E →L[ℝ] E) (τ : ℝ) (u : E) : ℝ :=
  if 0 < τ then
    @dite _ (u ∈ LinearMap.range (G.posTypePow τ : E →ₗ[ℝ] E)) (Classical.propDecidable _)
      (fun h ↦ ‖Classical.choose h‖) (fun _ ↦ 0)
  else
    ‖G.posTypePow (-τ) u‖

/-- Definitional unfolding of `posTypeScaleNorm`. -/
theorem posTypeScaleNorm_def (G : E →L[ℝ] E) (τ : ℝ) (u : E) :
    G.posTypeScaleNorm τ u =
      if 0 < τ then
        @dite _ (u ∈ LinearMap.range (G.posTypePow τ : E →ₗ[ℝ] E)) (Classical.propDecidable _)
          (fun h ↦ ‖Classical.choose h‖) (fun _ ↦ 0)
      else
        ‖G.posTypePow (-τ) u‖ := by
  rw [posTypeScaleNorm]

/-- `posTypeScaleNorm` is nonnegative for every operator $G$, index $\tau$, and vector $u$. -/
theorem posTypeScaleNorm_nonneg (G : E →L[ℝ] E) (τ : ℝ) (u : E) :
    0 ≤ G.posTypeScaleNorm τ u := by
  rw [posTypeScaleNorm_def]
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl
  · exact norm_nonneg _

/-- For $\tau > 0$, `posTypeScaleNorm` vanishes outside `G.posTypeScaleSubmodule τ`. -/
theorem posTypeScaleNorm_of_not_mem_of_pos (G : E →L[ℝ] E) {τ : ℝ} (hτ : 0 < τ) {u : E}
    (hu : u ∉ G.posTypeScaleSubmodule τ) :
    G.posTypeScaleNorm τ u = 0 := by
  rw [G.posTypeScaleSubmodule_of_pos hτ] at hu
  rw [posTypeScaleNorm_def]
  simp [hτ, hu]

/-- For $\tau \le 0$, `G.posTypeScaleNorm τ u = ‖G.posTypePow (-τ) u‖`. -/
theorem posTypeScaleNorm_of_nonpos (G : E →L[ℝ] E) {τ : ℝ} (hτ : τ ≤ 0) (u : E) :
    G.posTypeScaleNorm τ u = ‖G.posTypePow (-τ) u‖ := by
  rw [posTypeScaleNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ)]

/-- At negative index $-a$ with $a \ge 0$, `G.posTypeScaleNorm (-a) u = ‖G.posTypePow a u‖`. -/
@[simp, grind =]
theorem posTypeScaleNorm_neg (G : E →L[ℝ] E) {a : ℝ} (ha : 0 ≤ a) (u : E) :
    G.posTypeScaleNorm (-a) u = ‖G.posTypePow a u‖ := by
  rw [G.posTypeScaleNorm_of_nonpos (neg_nonpos.mpr ha), neg_neg]

/-- At index $\tau = 0$, `posTypeScaleNorm` coincides with the ambient norm on $E$. -/
@[simp, grind =]
theorem posTypeScaleNorm_zero_index (G : E →L[ℝ] E) (u : E) :
    G.posTypeScaleNorm 0 u = ‖u‖ := by
  rw [G.posTypeScaleNorm_of_nonpos le_rfl, neg_zero, posTypePow_zero, id_apply]

/-! #### Index $\tau = 1$ API for arbitrary injective bounded operators -/

/-- Outside $\mathrm{ran}(G)$, `G.posTypeScaleNorm 1 u = 0`. -/
theorem posTypeScaleNorm_one_of_not_mem (G : E →L[ℝ] E) {u : E}
    (hu : u ∉ LinearMap.range (G : E →ₗ[ℝ] E)) :
    G.posTypeScaleNorm 1 u = 0 := by
  apply G.posTypeScaleNorm_of_not_mem_of_pos zero_lt_one
  rwa [G.posTypeScaleSubmodule_one]

/-- When $G$ is injective, `G.posTypeScaleNorm 1 (G w) = ‖w‖` for every $w \in E$. -/
@[simp]
theorem posTypeScaleNorm_one_apply {G : E →L[ℝ] E} (hG : Function.Injective G) (w : E) :
    G.posTypeScaleNorm 1 (G w) = ‖w‖ := by
  have hmem : G w ∈ LinearMap.range (G.posTypePow 1 : E →ₗ[ℝ] E) := by
    rw [posTypePow_one]
    exact ⟨w, rfl⟩
  rw [posTypeScaleNorm_def]
  simp only [zero_lt_one, ↓reduceIte, hmem, ↓reduceDIte]
  have hspec : G.posTypePow 1 (Classical.choose hmem) = G w := Classical.choose_spec hmem
  have hspec' : G (Classical.choose hmem) = G w :=
    (DFunLike.congr_fun (posTypePow_one G) _).symm.trans hspec
  rw [hG hspec']

/-- When $G$ is injective, `G.posTypeScaleNorm 1 0 = 0`. -/
@[simp]
theorem posTypeScaleNorm_one_zero {G : E →L[ℝ] E} (hG : Function.Injective G) :
    G.posTypeScaleNorm 1 0 = 0 := by
  rw [← map_zero G, posTypeScaleNorm_one_apply hG, norm_zero]

/-- For every $u \in \mathrm{ran}(G)$, $\|u\| \le \|G\| \, \|u\|_{X^1(G)}$. -/
theorem norm_le_opNorm_mul_posTypeScaleNorm_one {G : E →L[ℝ] E} {u : E}
    (hu : u ∈ LinearMap.range (G : E →ₗ[ℝ] E)) :
    ‖u‖ ≤ ‖G‖ * G.posTypeScaleNorm 1 u := by
  have hmem : u ∈ LinearMap.range (G.posTypePow 1 : E →ₗ[ℝ] E) := by
    rwa [posTypePow_one]
  rw [posTypeScaleNorm_def]
  simp only [zero_lt_one, ↓reduceIte, hmem, ↓reduceDIte]
  have hspec : G.posTypePow 1 (Classical.choose hmem) = u := Classical.choose_spec hmem
  have hspec' : G (Classical.choose hmem) = u :=
    (DFunLike.congr_fun (posTypePow_one G) _).symm.trans hspec
  conv_lhs => rw [← hspec']
  exact G.le_opNorm (Classical.choose hmem)

/-- Absolute homogeneity of `G.posTypeScaleNorm 1` for injective $G$. -/
theorem posTypeScaleNorm_one_smul {G : E →L[ℝ] E} (hG : Function.Injective G) (c : ℝ) (u : E) :
    G.posTypeScaleNorm 1 (c • u) = |c| * G.posTypeScaleNorm 1 u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [posTypeScaleNorm_one_zero hG]
  · by_cases hu : u ∈ LinearMap.range (G : E →ₗ[ℝ] E)
    · rcases hu with ⟨w, rfl⟩
      simp only [coe_coe, ← map_smul, posTypeScaleNorm_one_apply hG, norm_smul, Real.norm_eq_abs]
    · have hcu : c • u ∉ LinearMap.range (G : E →ₗ[ℝ] E) := by
        intro hmem
        apply hu
        simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ hmem
      rw [G.posTypeScaleNorm_one_of_not_mem hcu, G.posTypeScaleNorm_one_of_not_mem hu, mul_zero]

/-- Symmetry under negation of `G.posTypeScaleNorm 1` for injective $G$. -/
@[simp]
theorem posTypeScaleNorm_one_neg {G : E →L[ℝ] E} (hG : Function.Injective G) (u : E) :
    G.posTypeScaleNorm 1 (-u) = G.posTypeScaleNorm 1 u := by
  rw [← neg_one_smul ℝ u, posTypeScaleNorm_one_smul hG, abs_neg, abs_one, one_mul]

/-- Symmetry of differences under `G.posTypeScaleNorm 1` for injective $G$. -/
theorem posTypeScaleNorm_one_sub_comm {G : E →L[ℝ] E} (hG : Function.Injective G) (u v : E) :
    G.posTypeScaleNorm 1 (u - v) = G.posTypeScaleNorm 1 (v - u) := by
  rw [← neg_sub v u, posTypeScaleNorm_one_neg hG]

/-- Triangle inequality for `G.posTypeScaleNorm 1` on $\mathrm{ran}(G)$ for injective $G$. -/
theorem posTypeScaleNorm_one_add_le {G : E →L[ℝ] E} (hG : Function.Injective G) {u v : E}
    (hu : u ∈ LinearMap.range (G : E →ₗ[ℝ] E)) (hv : v ∈ LinearMap.range (G : E →ₗ[ℝ] E)) :
    G.posTypeScaleNorm 1 (u + v) ≤ G.posTypeScaleNorm 1 u + G.posTypeScaleNorm 1 v := by
  rcases hu with ⟨w₁, rfl⟩
  rcases hv with ⟨w₂, rfl⟩
  simp only [coe_coe, ← map_add, posTypeScaleNorm_one_apply hG]
  exact norm_add_le w₁ w₂

/-- Norm-of-difference inequality for `G.posTypeScaleNorm 1` on $\mathrm{ran}(G)$. -/
theorem posTypeScaleNorm_one_sub_le {G : E →L[ℝ] E} (hG : Function.Injective G) {u v : E}
    (hu : u ∈ LinearMap.range (G : E →ₗ[ℝ] E)) (hv : v ∈ LinearMap.range (G : E →ₗ[ℝ] E)) :
    G.posTypeScaleNorm 1 (u - v) ≤ G.posTypeScaleNorm 1 u + G.posTypeScaleNorm 1 v := by
  rw [sub_eq_add_neg, ← posTypeScaleNorm_one_neg hG v]
  exact posTypeScaleNorm_one_add_le hG hu (Submodule.neg_mem _ hv)

/-- Three-point difference triangle inequality for `G.posTypeScaleNorm 1` on $\mathrm{ran}(G)$. -/
theorem posTypeScaleNorm_one_sub_le_add {G : E →L[ℝ] E} (hG : Function.Injective G) {u v w : E}
    (huv : u - v ∈ LinearMap.range (G : E →ₗ[ℝ] E))
    (hvw : v - w ∈ LinearMap.range (G : E →ₗ[ℝ] E)) :
    G.posTypeScaleNorm 1 (u - w) ≤
      G.posTypeScaleNorm 1 (u - v) + G.posTypeScaleNorm 1 (v - w) := by
  rw [show u - w = (u - v) + (v - w) by abel]
  exact posTypeScaleNorm_one_add_le hG huv hvw

/-- Definite vanishing of `G.posTypeScaleNorm 1` on $\mathrm{ran}(G)$ for injective $G$. -/
theorem posTypeScaleNorm_one_eq_zero_iff {G : E →L[ℝ] E} (hG : Function.Injective G) {u : E}
    (hu : u ∈ LinearMap.range (G : E →ₗ[ℝ] E)) :
    G.posTypeScaleNorm 1 u = 0 ↔ u = 0 := by
  rcases hu with ⟨w, rfl⟩
  simp only [coe_coe, posTypeScaleNorm_one_apply hG, norm_eq_zero]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hG (by rw [h, map_zero])⟩

end ScaleDefs

/-! ### 2. General $\tau$ norm properties and bundled normed / Banach scale spaces -/

section BundledScale

/-- For $\tau > 0$, `G.posTypeScaleNorm τ (G.posTypePow τ w) = ‖w‖` when $G$ is injective and of
positive type on a Banach space $E$. -/
theorem posTypeScaleNorm_apply_of_pos [CompleteSpace E] {G : E →L[ℝ] E} {κ τ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : 0 < τ) (w : E) :
    G.posTypeScaleNorm τ (G.posTypePow τ w) = ‖w‖ := by
  have hinj_pow : Function.Injective (G.posTypePow τ) :=
    posTypePow_injective_of_injective hG hinj hτ
  have hmem : G.posTypePow τ w ∈ LinearMap.range (G.posTypePow τ : E →ₗ[ℝ] E) := ⟨w, rfl⟩
  rw [posTypeScaleNorm_def]
  simp only [hτ, ↓reduceIte, hmem, ↓reduceDIte]
  have hspec : G.posTypePow τ (Classical.choose hmem) = G.posTypePow τ w :=
    Classical.choose_spec hmem
  rw [hinj_pow hspec]

/-- Vanishing of `G.posTypeScaleNorm τ` at $0$ for every $\tau \in \mathbb{R}$. -/
theorem posTypeScaleNorm_zero_apply [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (τ : ℝ) :
    G.posTypeScaleNorm τ 0 = 0 := by
  rcases lt_or_ge 0 τ with hτ | hτ
  · rw [← map_zero (G.posTypePow τ), posTypeScaleNorm_apply_of_pos hG hinj hτ, norm_zero]
  · rw [G.posTypeScaleNorm_of_nonpos hτ, map_zero, norm_zero]

/-- Absolute homogeneity of `G.posTypeScaleNorm τ` for every $\tau, c \in \mathbb{R}$. -/
theorem posTypeScaleNorm_smul [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (τ c : ℝ) (u : E) :
    G.posTypeScaleNorm τ (c • u) = |c| * G.posTypeScaleNorm τ u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [posTypeScaleNorm_zero_apply hG hinj]
  · rcases lt_or_ge 0 τ with hτ | hτ
    · by_cases hu : u ∈ G.posTypeScaleSubmodule τ
      · rcases (G.mem_posTypeScaleSubmodule_of_pos hτ).mp hu with ⟨w, rfl⟩
        rw [← map_smul, posTypeScaleNorm_apply_of_pos hG hinj hτ,
          posTypeScaleNorm_apply_of_pos hG hinj hτ, norm_smul, Real.norm_eq_abs]
      · have hcu : c • u ∉ G.posTypeScaleSubmodule τ := by
          intro hmem
          apply hu
          simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ hmem
        rw [G.posTypeScaleNorm_of_not_mem_of_pos hτ hcu,
          G.posTypeScaleNorm_of_not_mem_of_pos hτ hu, mul_zero]
    · rw [G.posTypeScaleNorm_of_nonpos hτ, G.posTypeScaleNorm_of_nonpos hτ, map_smul,
        norm_smul, Real.norm_eq_abs]

/-- Symmetry under negation of `G.posTypeScaleNorm τ` for every $\tau \in \mathbb{R}$. -/
theorem posTypeScaleNorm_neg_apply [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (τ : ℝ) (u : E) :
    G.posTypeScaleNorm τ (-u) = G.posTypeScaleNorm τ u := by
  rw [← neg_one_smul ℝ u, posTypeScaleNorm_smul hG hinj, abs_neg, abs_one, one_mul]

/-- Triangle inequality for `G.posTypeScaleNorm τ` on `G.posTypeScaleSubmodule τ`. -/
theorem posTypeScaleNorm_add_le [CompleteSpace E] {G : E →L[ℝ] E} {κ τ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) {u v : E}
    (hu : u ∈ G.posTypeScaleSubmodule τ) (hv : v ∈ G.posTypeScaleSubmodule τ) :
    G.posTypeScaleNorm τ (u + v) ≤ G.posTypeScaleNorm τ u + G.posTypeScaleNorm τ v := by
  rcases lt_or_ge 0 τ with hτ | hτ
  · rcases (G.mem_posTypeScaleSubmodule_of_pos hτ).mp hu with ⟨w₁, rfl⟩
    rcases (G.mem_posTypeScaleSubmodule_of_pos hτ).mp hv with ⟨w₂, rfl⟩
    rw [← map_add, posTypeScaleNorm_apply_of_pos hG hinj hτ,
      posTypeScaleNorm_apply_of_pos hG hinj hτ, posTypeScaleNorm_apply_of_pos hG hinj hτ]
    exact norm_add_le w₁ w₂
  · rw [G.posTypeScaleNorm_of_nonpos hτ, G.posTypeScaleNorm_of_nonpos hτ,
      G.posTypeScaleNorm_of_nonpos hτ, map_add]
    exact norm_add_le _ _

/-- Norm-of-difference inequality for `G.posTypeScaleNorm τ` on `G.posTypeScaleSubmodule τ`. -/
theorem posTypeScaleNorm_sub_le [CompleteSpace E] {G : E →L[ℝ] E} {κ τ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) {u v : E}
    (hu : u ∈ G.posTypeScaleSubmodule τ) (hv : v ∈ G.posTypeScaleSubmodule τ) :
    G.posTypeScaleNorm τ (u - v) ≤ G.posTypeScaleNorm τ u + G.posTypeScaleNorm τ v := by
  rw [sub_eq_add_neg, ← posTypeScaleNorm_neg_apply hG hinj τ v]
  exact posTypeScaleNorm_add_le hG hinj hu (Submodule.neg_mem _ hv)

/-- Positive definiteness of `G.posTypeScaleNorm τ` on `G.posTypeScaleSubmodule τ`. -/
theorem posTypeScaleNorm_eq_zero_iff [CompleteSpace E] {G : E →L[ℝ] E} {κ τ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) {u : E}
    (hu : u ∈ G.posTypeScaleSubmodule τ) :
    G.posTypeScaleNorm τ u = 0 ↔ u = 0 := by
  rcases lt_trichotomy 0 τ with hτ | rfl | hτ
  · rcases (G.mem_posTypeScaleSubmodule_of_pos hτ).mp hu with ⟨w, rfl⟩
    have hinj_pow := posTypePow_injective_of_injective hG hinj hτ
    rw [posTypeScaleNorm_apply_of_pos hG hinj hτ, norm_eq_zero]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hinj_pow (by rw [h, map_zero])⟩
  · rw [posTypeScaleNorm_zero_index, norm_eq_zero]
  · have hneg : 0 < -τ := neg_pos.mpr hτ
    have hinj_pow := posTypePow_injective_of_injective hG hinj hneg
    rw [G.posTypeScaleNorm_of_nonpos hτ.le, norm_eq_zero]
    exact ⟨fun h ↦ hinj_pow (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩

/-- Bundled operator-induced normed scale space $X^\tau(G)$ associated with an injective
positive-type bounded operator $G \in \mathcal{L}(E)$ and index $\tau \in \mathbb{R}$, carrying
its own norm topology induced by `G.posTypeScaleNorm τ` rather than the ambient subspace topology
of $E$. -/
@[ext]
structure PosTypeScale (G : E →L[ℝ] E) {κ : ℝ} (hG : G.IsPositiveType κ)
    (hinj : Function.Injective G) (τ : ℝ) where
  /-- Underlying vector in the ambient space $E$. -/
  val : E
  /-- Proof that `val` belongs to `G.posTypeScaleSubmodule τ`. -/
  mem : val ∈ G.posTypeScaleSubmodule τ

namespace PosTypeScale

section Algebraic

variable {G : E →L[ℝ] E} {κ : ℝ} {hG : G.IsPositiveType κ} {hinj : Function.Injective G}
  {τ : ℝ}

instance instZero : Zero (G.PosTypeScale hG hinj τ) :=
  ⟨⟨0, Submodule.zero_mem _⟩⟩

instance instAdd : Add (G.PosTypeScale hG hinj τ) :=
  ⟨fun x y ↦ ⟨x.val + y.val, Submodule.add_mem _ x.mem y.mem⟩⟩

instance instNeg : Neg (G.PosTypeScale hG hinj τ) :=
  ⟨fun x ↦ ⟨-x.val, Submodule.neg_mem _ x.mem⟩⟩

instance instSub : Sub (G.PosTypeScale hG hinj τ) :=
  ⟨fun x y ↦ ⟨x.val - y.val, Submodule.sub_mem _ x.mem y.mem⟩⟩

instance instSMulNat : SMul ℕ (G.PosTypeScale hG hinj τ) :=
  ⟨fun n x ↦ ⟨n • x.val, nsmul_mem x.mem n⟩⟩

instance instSMulInt : SMul ℤ (G.PosTypeScale hG hinj τ) :=
  ⟨fun z x ↦ ⟨z • x.val, zsmul_mem x.mem z⟩⟩

instance instSMulReal : SMul ℝ (G.PosTypeScale hG hinj τ) :=
  ⟨fun c x ↦ ⟨c • x.val, Submodule.smul_mem _ c x.mem⟩⟩

@[simp] theorem val_zero : (0 : G.PosTypeScale hG hinj τ).val = 0 := rfl

@[simp] theorem val_add (x y : G.PosTypeScale hG hinj τ) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : G.PosTypeScale hG hinj τ) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : G.PosTypeScale hG hinj τ) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_smul (c : ℝ) (x : G.PosTypeScale hG hinj τ) : (c • x).val = c • x.val := rfl

instance instAddCommGroup : AddCommGroup (G.PosTypeScale hG hinj τ) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ PosTypeScale.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (G.PosTypeScale hG hinj τ) :=
  Function.Injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ PosTypeScale.ext)
    (fun _ _ ↦ rfl)

instance instNorm : Norm (G.PosTypeScale hG hinj τ) :=
  ⟨fun x ↦ G.posTypeScaleNorm τ x.val⟩

/-- Definitional formula for the norm on `G.PosTypeScale hG hinj τ`. -/
theorem norm_def (x : G.PosTypeScale hG hinj τ) :
    ‖x‖ = G.posTypeScaleNorm τ x.val := rfl

/-- Norm of an explicitly constructed element of `G.PosTypeScale hG hinj τ`. -/
@[simp]
theorem norm_mk (u : E) (hu : u ∈ G.posTypeScaleSubmodule τ) :
    ‖(⟨u, hu⟩ : G.PosTypeScale hG hinj τ)‖ = G.posTypeScaleNorm τ u := rfl

end Algebraic

instance instNormedAddCommGroup [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (τ : ℝ) :
    NormedAddCommGroup (G.PosTypeScale hG hinj τ) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun x ↦ G.posTypeScaleNorm_nonneg τ x.val
      norm_smul := fun c x ↦ by
        rw [norm_def, norm_def, val_smul, Real.norm_eq_abs]
        exact G.posTypeScaleNorm_smul hG hinj τ c x.val
      norm_triangle := fun x y ↦ G.posTypeScaleNorm_add_le hG hinj x.mem y.mem
      norm_eq_zero_iff := fun x ↦
        (G.posTypeScaleNorm_eq_zero_iff hG hinj x.mem).trans
          ⟨fun h ↦ PosTypeScale.ext h, congrArg PosTypeScale.val⟩ }

instance instNormedSpace [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (τ : ℝ) :
    NormedSpace ℝ (G.PosTypeScale hG hinj τ) :=
  NormedSpace.ofCore
    { norm_nonneg := fun x ↦ G.posTypeScaleNorm_nonneg τ x.val
      norm_smul := fun c x ↦ by
        rw [norm_def, norm_def, val_smul, Real.norm_eq_abs]
        exact G.posTypeScaleNorm_smul hG hinj τ c x.val
      norm_triangle := fun x y ↦ G.posTypeScaleNorm_add_le hG hinj x.mem y.mem
      norm_eq_zero_iff := fun x ↦
        (G.posTypeScaleNorm_eq_zero_iff hG hinj x.mem).trans
          ⟨fun h ↦ PosTypeScale.ext h, congrArg PosTypeScale.val⟩ }

end PosTypeScale

/-- For $\tau > 0$, the fractional power $w \mapsto G^\tau w$ defines a linear isometric
equivalence $E \simeq_{\mathrm{li}} X^\tau(G)$. -/
def posTypeScaleIsoOfPos [CompleteSpace E] {G : E →L[ℝ] E} {κ τ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : 0 < τ) :
    E ≃ₗᵢ[ℝ] G.PosTypeScale hG hinj τ where
  toFun w := ⟨G.posTypePow τ w, (G.mem_posTypeScaleSubmodule_of_pos hτ).mpr ⟨w, rfl⟩⟩
  map_add' w₁ w₂ := PosTypeScale.ext (map_add _ w₁ w₂)
  map_smul' c w := PosTypeScale.ext (map_smul _ c w)
  invFun x := Classical.choose ((G.mem_posTypeScaleSubmodule_of_pos hτ).mp x.mem)
  left_inv w := by
    apply posTypePow_injective_of_injective hG hinj hτ
    exact Classical.choose_spec
      ((G.mem_posTypeScaleSubmodule_of_pos hτ).mp
        ((G.mem_posTypeScaleSubmodule_of_pos hτ).mpr ⟨w, rfl⟩))
  right_inv x := PosTypeScale.ext
    (Classical.choose_spec ((G.mem_posTypeScaleSubmodule_of_pos hτ).mp x.mem))
  norm_map' w := posTypeScaleNorm_apply_of_pos hG hinj hτ w

/-- Forward evaluation of `posTypeScaleIsoOfPos` in the ambient space $E$. -/
@[simp]
theorem posTypeScaleIsoOfPos_apply_val [CompleteSpace E] {G : E →L[ℝ] E} {κ τ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : 0 < τ) (w : E) :
    (G.posTypeScaleIsoOfPos hG hinj hτ w).val = G.posTypePow τ w := by
  rfl

/-- Applying `G.posTypePow τ` to the inverse of `posTypeScaleIsoOfPos` recovers `x.val`. -/
@[simp]
theorem posTypePow_posTypeScaleIsoOfPos_symm [CompleteSpace E] {G : E →L[ℝ] E} {κ τ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : 0 < τ)
    (x : G.PosTypeScale hG hinj τ) :
    G.posTypePow τ ((G.posTypeScaleIsoOfPos hG hinj hτ).symm x) = x.val :=
  congrArg PosTypeScale.val ((G.posTypeScaleIsoOfPos hG hinj hτ).apply_symm_apply x)

/-- For $\tau > 0$, the scale space `G.PosTypeScale hG hinj τ` is a Banach space. -/
theorem completeSpace_posTypeScale_of_pos [CompleteSpace E] {G : E →L[ℝ] E} {κ τ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : 0 < τ) :
    CompleteSpace (G.PosTypeScale hG hinj τ) :=
  (G.posTypeScaleIsoOfPos hG hinj hτ).toIsometryEquiv.completeSpace_iff.mp inferInstance

instance PosTypeScale.instCompleteSpaceOfPos [CompleteSpace E] {G : E →L[ℝ] E} {κ τ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) [Fact (0 < τ)] :
    CompleteSpace (G.PosTypeScale hG hinj τ) :=
  completeSpace_posTypeScale_of_pos hG hinj Fact.out

/-- At $\tau = 0$, the scale space `G.PosTypeScale hG hinj 0` is linearly isometrically
isomorphic to $E$ via the identity map. -/
def posTypeScaleIsoZero [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) :
    E ≃ₗᵢ[ℝ] G.PosTypeScale hG hinj 0 where
  toFun u := ⟨u, G.mem_posTypeScaleSubmodule_of_nonpos le_rfl u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := G.posTypeScaleNorm_zero_index u

/-- Forward evaluation of `posTypeScaleIsoZero` in the ambient space $E$. -/
@[simp]
theorem posTypeScaleIsoZero_apply_val [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (u : E) :
    (G.posTypeScaleIsoZero hG hinj u).val = u := by
  rfl

/-- Inverse evaluation of `posTypeScaleIsoZero`. -/
@[simp]
theorem posTypeScaleIsoZero_symm_apply [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G)
    (x : G.PosTypeScale hG hinj 0) :
    (G.posTypeScaleIsoZero hG hinj).symm x = x.val := by
  rfl

/-- For every $\tau \ge 0$, `G.PosTypeScale hG hinj τ` is a Banach space. -/
theorem completeSpace_posTypeScale_of_nonneg [CompleteSpace E] {G : E →L[ℝ] E} {κ τ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : 0 ≤ τ) :
    CompleteSpace (G.PosTypeScale hG hinj τ) := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · exact (G.posTypeScaleIsoZero hG hinj).toIsometryEquiv.completeSpace_iff.mp inferInstance
  · exact completeSpace_posTypeScale_of_pos hG hinj hpos

end BundledScale

/-! ### 3. Continuous embeddings and scale interpolation across $\mathbb{R}$ -/

section EmbeddingsAndInterpolation

private def scaleCoord (G : E →L[ℝ] E) (τ : ℝ) (u : E) : E :=
  if 0 < τ then
    @dite _ (u ∈ LinearMap.range (G.posTypePow τ : E →ₗ[ℝ] E)) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ 0)
  else
    G.posTypePow (-τ) u

private theorem norm_scaleCoord_eq (G : E →L[ℝ] E) (τ : ℝ) (u : E) :
    ‖scaleCoord G τ u‖ = G.posTypeScaleNorm τ u := by
  rw [scaleCoord, posTypeScaleNorm_def]
  split_ifs
  · rfl
  · exact norm_zero
  · rfl

private theorem posTypeScaleNorm_eq_norm_posTypePow_sub [CompleteSpace E] {G : E →L[ℝ] E}
    {κ τ₁ τ₂ : ℝ} (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : τ₁ ≤ τ₂)
    {u : E} (hu : u ∈ G.posTypeScaleSubmodule τ₂) :
    G.posTypeScaleNorm τ₁ u = ‖G.posTypePow (τ₂ - τ₁) (scaleCoord G τ₂ u)‖ := by
  have hsub : 0 ≤ τ₂ - τ₁ := sub_nonneg.mpr hτ
  rcases lt_or_ge 0 τ₂ with hτ₂ | hτ₂
  · have hu_mem : u ∈ LinearMap.range (G.posTypePow τ₂ : E →ₗ[ℝ] E) := by
      rwa [G.posTypeScaleSubmodule_of_pos hτ₂] at hu
    have hw_eq : scaleCoord G τ₂ u = Classical.choose hu_mem := by
      rw [scaleCoord]
      simp only [hτ₂, ↓reduceIte, hu_mem, ↓reduceDIte]
    have hpow_w : G.posTypePow τ₂ (scaleCoord G τ₂ u) = u := by
      rw [hw_eq]
      exact Classical.choose_spec hu_mem
    rcases lt_or_ge 0 τ₁ with hτ₁ | hτ₁
    · have hu₁ : u = G.posTypePow τ₁ (G.posTypePow (τ₂ - τ₁) (scaleCoord G τ₂ u)) := by
        rw [← comp_apply, posTypePow_comp_posTypePow hG hτ₁.le hsub, add_sub_cancel, hpow_w]
      conv_lhs => rw [hu₁]
      exact posTypeScaleNorm_apply_of_pos hG hinj hτ₁ _
    · rw [G.posTypeScaleNorm_of_nonpos hτ₁]
      conv_lhs => rw [← hpow_w]
      rw [← comp_apply, posTypePow_comp_posTypePow hG (neg_nonneg.mpr hτ₁) hτ₂.le, neg_add_eq_sub]
  · have hw_eq : scaleCoord G τ₂ u = G.posTypePow (-τ₂) u := by
      rw [scaleCoord, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ₂)]
    have hτ₁ : τ₁ ≤ 0 := hτ.trans hτ₂
    rw [G.posTypeScaleNorm_of_nonpos hτ₁, hw_eq, ← comp_apply,
      posTypePow_comp_posTypePow hG hsub (neg_nonneg.mpr hτ₂),
      show (τ₂ - τ₁) + -τ₂ = -τ₁ by ring]

/-- **Canonical coordinate representation of lower scale norms**: for every $u \in X^{\tau_2}(G)$,
there exists $w \in E$ with $\|u\|_{X^{\tau_2}(G)} = \|w\|$ such that
$\|u\|_{X^{\tau_1}(G)} = \|G^{\tau_2 - \tau_1} w\|$ simultaneously for all $\tau_1 \le \tau_2$. -/
theorem exists_norm_eq_and_posTypeScaleNorm_eq [CompleteSpace E] {G : E →L[ℝ] E} {κ τ₂ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) {u : E}
    (hu : u ∈ G.posTypeScaleSubmodule τ₂) :
    ∃ w : E, G.posTypeScaleNorm τ₂ u = ‖w‖ ∧
      ∀ τ₁ : ℝ, τ₁ ≤ τ₂ → G.posTypeScaleNorm τ₁ u = ‖G.posTypePow (τ₂ - τ₁) w‖ :=
  ⟨scaleCoord G τ₂ u, (norm_scaleCoord_eq G τ₂ u).symm,
    fun _ hτ ↦ posTypeScaleNorm_eq_norm_posTypePow_sub hG hinj hτ hu⟩

/-- **Antitone scale submodule inclusion**: for $\tau_1 \le \tau_2$,
`G.posTypeScaleSubmodule τ₂ ≤ G.posTypeScaleSubmodule τ₁`. -/
theorem posTypeScaleSubmodule_antitone [CompleteSpace E] {G : E →L[ℝ] E} {κ τ₁ τ₂ : ℝ}
    (hG : G.IsPositiveType κ) (hτ : τ₁ ≤ τ₂) :
    G.posTypeScaleSubmodule τ₂ ≤ G.posTypeScaleSubmodule τ₁ := by
  rcases lt_or_ge 0 τ₁ with hτ₁ | hτ₁
  · have hτ₂ : 0 < τ₂ := hτ₁.trans_le hτ
    rw [G.posTypeScaleSubmodule_of_pos hτ₂, G.posTypeScaleSubmodule_of_pos hτ₁]
    exact range_posTypePow_le_range_posTypePow hG hτ₁ hτ
  · rw [G.posTypeScaleSubmodule_of_nonpos hτ₁]
    exact le_top

/-- **Continuous scale embedding bound**: for $\tau_1 \le \tau_2$ and $u \in X^{\tau_2}(G)$,
$$\|u\|_{X^{\tau_1}(G)} \le \|G^{\tau_2 - \tau_1}\| \, \|u\|_{X^{\tau_2}(G)}.$$ -/
theorem posTypeScaleNorm_le_of_le [CompleteSpace E] {G : E →L[ℝ] E} {κ τ₁ τ₂ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : τ₁ ≤ τ₂) {u : E}
    (hu : u ∈ G.posTypeScaleSubmodule τ₂) :
    G.posTypeScaleNorm τ₁ u ≤ ‖G.posTypePow (τ₂ - τ₁)‖ * G.posTypeScaleNorm τ₂ u := by
  obtain ⟨w, hw_norm, hw_eq⟩ := exists_norm_eq_and_posTypeScaleNorm_eq hG hinj hu
  rw [hw_eq τ₁ hτ, hw_norm]
  exact (G.posTypePow (τ₂ - τ₁)).le_opNorm w

/-- **Bundled continuous linear scale embedding** $X^{\tau_2}(G) \hookrightarrow X^{\tau_1}(G)$
for $\tau_1 \le \tau_2$. -/
def posTypeScaleInclusion [CompleteSpace E] {G : E →L[ℝ] E} {κ τ₁ τ₂ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : τ₁ ≤ τ₂) :
    G.PosTypeScale hG hinj τ₂ →L[ℝ] G.PosTypeScale hG hinj τ₁ :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦ ⟨x.val, G.posTypeScaleSubmodule_antitone hG hτ x.mem⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      G.PosTypeScale hG hinj τ₂ →ₗ[ℝ] G.PosTypeScale hG hinj τ₁)
    ‖G.posTypePow (τ₂ - τ₁)‖
    (fun x ↦ G.posTypeScaleNorm_le_of_le hG hinj hτ x.mem)

/-- Underlying vector evaluation of `posTypeScaleInclusion`. -/
@[simp]
theorem posTypeScaleInclusion_apply_val [CompleteSpace E] {G : E →L[ℝ] E} {κ τ₁ τ₂ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : τ₁ ≤ τ₂)
    (x : G.PosTypeScale hG hinj τ₂) :
    (G.posTypeScaleInclusion hG hinj hτ x).val = x.val := by
  rfl

/-- The continuous linear scale embedding `posTypeScaleInclusion` is injective. -/
theorem posTypeScaleInclusion_injective [CompleteSpace E] {G : E →L[ℝ] E} {κ τ₁ τ₂ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : τ₁ ≤ τ₂) :
    Function.Injective (G.posTypeScaleInclusion hG hinj hτ) :=
  fun _ _ h ↦ PosTypeScale.ext (by simpa using congrArg PosTypeScale.val h)

/-- Operator-norm bound on `posTypeScaleInclusion`:
`‖G.posTypeScaleInclusion hG hinj hτ‖ ≤ ‖G.posTypePow (τ₂ - τ₁)‖`. -/
theorem norm_posTypeScaleInclusion_le [CompleteSpace E] {G : E →L[ℝ] E} {κ τ₁ τ₂ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hτ : τ₁ ≤ τ₂) :
    ‖G.posTypeScaleInclusion hG hinj hτ‖ ≤ ‖G.posTypePow (τ₂ - τ₁)‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- **Scale moment interpolation inequality**: for any $\tau_1 < \tau_2 < \tau_3$, there exists
$c > 0$ such that for every $u \in X^{\tau_3}(G)$,
$$\|u\|_{X^{\tau_2}(G)} \le c \, \|u\|_{X^{\tau_1}(G)}^{(\tau_3 - \tau_2)/(\tau_3 - \tau_1)}
  \|u\|_{X^{\tau_3}(G)}^{(\tau_2 - \tau_1)/(\tau_3 - \tau_1)}.$$ -/
theorem exists_posTypeScaleNorm_le_interp [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) {τ₁ τ₂ τ₃ : ℝ}
    (h₁₂ : τ₁ < τ₂) (h₂₃ : τ₂ < τ₃) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ G.posTypeScaleSubmodule τ₃,
      G.posTypeScaleNorm τ₂ u ≤
        c * G.posTypeScaleNorm τ₁ u ^ ((τ₃ - τ₂) / (τ₃ - τ₁)) *
          G.posTypeScaleNorm τ₃ u ^ ((τ₂ - τ₁) / (τ₃ - τ₁)) := by
  have hp : 0 < τ₃ - τ₂ := sub_pos.mpr h₂₃
  have hpq : τ₃ - τ₂ < τ₃ - τ₁ := sub_lt_sub_left h₁₂ τ₃
  have h₁₃_ne : τ₃ - τ₁ ≠ 0 := (sub_pos.mpr (h₁₂.trans h₂₃)).ne'
  have hexp : 1 - (τ₃ - τ₂) / (τ₃ - τ₁) = (τ₂ - τ₁) / (τ₃ - τ₁) := by
    field_simp [h₁₃_ne]
    ring
  obtain ⟨c, hc_pos, hc⟩ := exists_norm_posTypePow_apply_le_interp hG hp hpq
  refine ⟨c, hc_pos, fun u hu ↦ ?_⟩
  obtain ⟨w, hw_norm, hw_eq⟩ := exists_norm_eq_and_posTypeScaleNorm_eq hG hinj hu
  rw [hw_eq τ₂ h₂₃.le, hw_eq τ₁ (h₁₂.trans h₂₃).le, hw_norm, ← hexp]
  exact hc w

end EmbeddingsAndInterpolation

end ContinuousLinearMap
