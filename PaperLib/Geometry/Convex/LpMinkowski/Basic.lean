module

public import PaperLib.Geometry.Convex.ConvexJoin
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Firey–Lutwak $L_p$-Minkowski Addition and the Lutwak–Yang–Zhang Slice Representation

This module develops the Firey–Lutwak $L_p$-Minkowski sum $K +_p L$ for $p \in [1, \infty]$ in
real inner product spaces (assuming completeness or finite-dimensionality only where required):

- **Set-level inner support function (`Convex.supportFun`)**: bridge to
  `ConvexBody.innerSupportFun`, basic calculus, Hahn–Banach half-space characterization
  (`Convex.mem_iff_forall_inner_le_supportFun`), and sublinear functional realization on Hilbert
  spaces (`Convex.supportFun_eq_of_sublinear`).
- **Firey–Lutwak $L_p$-support function and $L_p$-Minkowski sum (`Convex.lpSupportFun`,
  `Convex.lpMinkowskiSum`)**: uniform definition over `p : ℝ≥0∞` covering finite $p \in [1, \infty)$
  and $p = \infty$, sublinearity via Minkowski's inequality, core geometric and topological
  properties, support-function recovery, endpoints $K +_1 L = K + L$ and
  $K +_\infty L = \mathrm{conv}(K \cup L)$, linear equivariance, and `ConvexBody.lpMinkowskiSum`.
- **Lutwak–Yang–Zhang slice representation (`Convex.lpMinkowskiSum_eq_biUnion`)**: uniform proof
  for $p \in (1, \infty]$ with `ENNReal.HolderConjugate p (ENNReal.ofReal q)` that
  $K +_p L = \bigcup_{t \in [0, 1]} ((1 - t)^{1/q} K + t^{1/q} L)$, built on
  `Convex.sSup_one_sub_rpow_mul_add_rpow_mul`.
- **Nontriviality and sharpness witnesses**: exact closed-ball $L_p$-sums, strict separation
  $B +_\infty B \subsetneq B +_2 B \subsetneq B +_1 B$ and LYZ slice witness on
  `EuclideanSpace ℝ (Fin 2)`, and origin-containment sharpness.

## Main declarations

- `Convex.supportFun`, `Convex.supportFun_eq_innerSupportFun`,
  `Convex.mem_iff_forall_inner_le_supportFun`, `Convex.supportFun_eq_of_sublinear`
- `Convex.lpSupportFun`, `Convex.lpMinkowskiSum`, `Convex.lpSupportFun_add_le`,
  `Convex.supportFun_lpMinkowskiSum`, `Convex.lpMinkowskiSum_one`, `Convex.lpMinkowskiSum_top`,
  `Convex.image_linearEquiv_lpMinkowskiSum`, `Convex.image_linearMap_lpMinkowskiSum`,
  `Convex.zero_mem_interior_lpMinkowskiSum_neg`, `ConvexBody.lpMinkowskiSum`
- `Convex.sSup_one_sub_rpow_mul_add_rpow_mul`, `Convex.lpMinkowskiSum_eq_biUnion`,
  `Convex.mem_lpMinkowskiSum_iff_exists`
- `Convex.lpMinkowskiSum_closedBall_self_of_ne_top`, `Convex.lpMinkowskiSum_closedBall_self_top`,
  `Convex.lpMinkowskiSum_unitBall_strict_chain_euclideanFinTwo`,
  `Convex.exists_supportFun_neg_of_zero_notMem_euclideanFinTwo`

## References

* Zhenan Fan, Huang Fang, Michael P. Friedlander, *Cardinality-constrained structured
  data-fitting problems*, arXiv:2107.11373 (2021) (source licensed under CC BY 4.0).
-/

public section

open Bornology Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic helpers -/

private lemma csSup_mul_image_of_nonneg {X : Type*} {S : Set X} (hS_ne : S.Nonempty)
    {φ : X → ℝ} (hbdd : BddAbove (φ '' S)) {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun x ↦ c * φ x) '' S) = c * sSup (φ '' S) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨x₀, hx₀⟩ := hS_ne
    have himg : (fun x : X ↦ (0 : ℝ) * φ x) '' S = {(0 : ℝ)} := by
      ext y; simp only [mem_image, zero_mul, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
    rw [himg, zero_mul, csSup_singleton]
  · have hbdd_c : BddAbove ((fun x ↦ c * φ x) '' S) :=
      ⟨c * sSup (φ '' S), fun _ ⟨x, hx, h⟩ ↦
        h ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) hc_pos.le⟩
    refine le_antisymm (csSup_le (hS_ne.image _) fun _ ⟨x, hx, h⟩ ↦
        h ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) hc_pos.le) ?_
    rw [← le_inv_mul_iff₀ hc_pos]
    refine csSup_le (hS_ne.image φ) fun _ ⟨x, hx, h⟩ ↦ ?_
    rw [← h, le_inv_mul_iff₀ hc_pos]
    exact le_csSup hbdd_c ⟨x, hx, rfl⟩

private lemma one_le_toReal_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) : 1 ≤ p.toReal := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono hpt hp

private lemma one_le_of_ennreal_holderConjugate {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q)) :
    1 < p ∧ 1 ≤ q := by
  have hp_gt : 1 < p :=
    (ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.ofReal q) p).mp ENNReal.ofReal_lt_top
  have hq_ge : 1 ≤ q := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q :=
      ENNReal.HolderConjugate.one_le (ENNReal.ofReal q) p
    by_contra hlt
    push Not at hlt
    have h2 : ENNReal.ofReal q < 1 := by
      rcases le_or_gt q 0 with hq0 | hq0
      · rw [ENNReal.ofReal_of_nonpos hq0]; exact zero_lt_one
      · rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt
    exact not_lt_of_ge h1 h2
  exact ⟨hp_gt, hq_ge⟩

private lemma real_holderConjugate_of_ennreal {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q)) (hpt : p ≠ ⊤) :
    Real.HolderConjugate p.toReal q := by
  have ⟨hp_gt, hq_ge⟩ := one_le_of_ennreal_holderConjugate hpq
  have hp_toReal_gt : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hpt hp_gt
  have hinv_add : p.toReal⁻¹ + q⁻¹ = 1 := by
    have h1 := congrArg ENNReal.toReal
      (ENNReal.HolderConjugate.inv_add_inv_eq_one p (ENNReal.ofReal q))
    have hp_inv : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp_gt).ne'
    have hq_inv : (ENNReal.ofReal q)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [ENNReal.toReal_add hp_inv hq_inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one] at h1
    exact h1
  exact Real.holderConjugate_iff.mpr ⟨hp_toReal_gt, hinv_add⟩

private lemma two_rpow_add_le {p : ℝ} (hp : 1 ≤ p) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((a + c) ^ p + (b + d) ^ p) ^ (1 / p) ≤
      (a ^ p + b ^ p) ^ (1 / p) + (c ^ p + d ^ p) ^ (1 / p) := by
  simpa [Fin.sum_univ_two] using
    Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := ![a, b]) (g := ![c, d]) hp
      (fun i _ ↦ by fin_cases i <;> assumption) (fun i _ ↦ by fin_cases i <;> assumption)

private lemma add_smul_mem_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a • x + b • y ∈ K := by
  rcases (add_nonneg ha hb).eq_or_lt with h0ab | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simpa [ha0, hb0] using h0
  · set s := a + b
    have hxy : (a / s) • x + (b / s) • y ∈ K :=
      hK hx hy (div_nonneg ha hpos.le) (div_nonneg hb hpos.le)
        (by rw [← add_div, div_self hpos.ne'])
    have hcomb := hK hxy h0 hpos.le (sub_nonneg.mpr hab) (by ring)
    have heq : s • ((a / s) • x + (b / s) • y) + (1 - s) • (0 : E) = a • x + b • y := by
      rw [smul_add, smul_smul, smul_smul, smul_zero, add_zero,
        mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
    rwa [heq] at hcomb

private lemma convex_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (c : ℝ) : Convex ℝ {x : E | ⟪x, u⟫ ≤ c} := by
  intro x hx y hy a b ha hb hab
  change ⟪a • x + b • y, u⟫ ≤ c
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪x, u⟫ + b * ⟪y, u⟫ ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by rw [← add_mul, hab, one_mul]

private lemma norm_le_of_inner_self_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} {x : E} (hx : ⟪x, x⟫ ≤ C * ‖x‖) : ‖x‖ ≤ max C 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hsq : ‖x‖ * ‖x‖ ≤ max C 0 * ‖x‖ := by
      calc ‖x‖ * ‖x‖ = ⟪x, x⟫ := (real_inner_self_eq_norm_mul_norm x).symm
        _ ≤ C * ‖x‖ := hx
        _ ≤ max C 0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left C 0) hpos.le
    exact le_of_mul_le_mul_right hsq hpos

/-! ### Set-level inner support function -/

section SetSupportFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set-level inner support function $h_K(u) = \sup \{ \langle x, u \rangle \mid x \in K \}$
of a subset $K$ in a real inner product space $E$. -/
noncomputable def supportFun (K : Set E) (u : E) : ℝ :=
  sSup ((fun x : E ↦ ⟪x, u⟫) '' K)

/-- Definitional unfolding of `Convex.supportFun`. -/
theorem supportFun_def (K : Set E) (u : E) :
    supportFun K u = sSup ((fun x : E ↦ ⟪x, u⟫) '' K) := (rfl)

/-- Set-level `Convex.supportFun` coincides with `ConvexBody.innerSupportFun`. -/
@[simp, grind =]
theorem supportFun_eq_innerSupportFun (K : ConvexBody E) (u : E) :
    supportFun (K : Set E) u = K.innerSupportFun u := by
  rw [supportFun_def, ConvexBody.innerSupportFun_def]

/-- For a bounded subset $K \subseteq E$ and $u \in E$, $\{\langle x, u \rangle \mid x \in K\}$
is bounded above. -/
theorem bddAbove_inner_image {K : Set E} (hKbdd : IsBounded K) (u : E) :
    BddAbove ((fun x : E ↦ ⟪x, u⟫) '' K) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hKbdd
  refine ⟨max C 0 * ‖u‖, fun _ ⟨x, hx, h⟩ ↦ h ▸ (le_abs_self _).trans
    ((abs_real_inner_le_norm x u).trans
      (mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left C 0)) (norm_nonneg u)))⟩

/-- Every $x \in K$ (for bounded $K$) satisfies $\langle x, u \rangle \le h_K(u)$. -/
theorem inner_le_supportFun {K : Set E} (hKbdd : IsBounded K) {x : E} (hx : x ∈ K) (u : E) :
    ⟪x, u⟫ ≤ supportFun K u :=
  le_csSup (bddAbove_inner_image hKbdd u) ⟨x, hx, rfl⟩

/-- For nonempty bounded $K$, $h_K(u) \le c$ iff $\langle x, u \rangle \le c$ for all $x \in K$. -/
theorem supportFun_le_iff {K : Set E} (hKne : K.Nonempty) (hKbdd : IsBounded K) {u : E} {c : ℝ} :
    supportFun K u ≤ c ↔ ∀ x ∈ K, ⟪x, u⟫ ≤ c :=
  ⟨fun hc _ hx ↦ (inner_le_supportFun hKbdd hx u).trans hc, fun hc ↦
    csSup_le (hKne.image _) fun _ ⟨x, hx, hxu⟩ ↦ hxu ▸ hc x hx⟩

/-- If $K$ is bounded and $0 \in K$, then $h_K(u) \ge 0$ for all $u \in E$. -/
theorem supportFun_nonneg_of_zero_mem {K : Set E} (hKbdd : IsBounded K) (h0 : (0 : E) ∈ K)
    (u : E) :
    0 ≤ supportFun K u := by
  simpa using inner_le_supportFun hKbdd h0 u

/-- For nonempty compact $K$ and any $u \in E$, $h_K(u)$ is attained at some $x \in K$. -/
theorem exists_mem_inner_eq_supportFun {K : Set E} (hKcpt : IsCompact K) (hKne : K.Nonempty)
    (u : E) :
    ∃ x ∈ K, ⟪x, u⟫ = supportFun K u := by
  have himg_cpt : IsCompact ((fun x : E ↦ ⟪x, u⟫) '' K) :=
    hKcpt.image (continuous_id.inner continuous_const)
  have himg_ne : ((fun x : E ↦ ⟪x, u⟫) '' K).Nonempty := hKne.image _
  obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := himg_cpt.exists_isMaxOn himg_ne continuousOn_id
  exact ⟨x, hx, le_antisymm (le_csSup himg_cpt.bddAbove ⟨x, hx, rfl⟩)
    (csSup_le himg_ne fun _ hz ↦ hmax hz)⟩

/-- Evaluating `Convex.supportFun` of a nonempty subset at `0` yields `0`. -/
@[simp, grind =]
theorem supportFun_zero_right {K : Set E} (hKne : K.Nonempty) : supportFun K 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := hKne
  have himg : (fun x : E ↦ ⟪x, (0 : E)⟫) '' K = {(0 : ℝ)} := by
    ext r; simp only [mem_image, inner_zero_right, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨x₀, hx₀, hr.symm⟩⟩
  rw [supportFun_def, himg, csSup_singleton]

/-- Inclusion monotonicity of `Convex.supportFun`: $K \subseteq L \implies h_K(u) \le h_L(u)$. -/
theorem supportFun_mono {K L : Set E} (hKne : K.Nonempty) (hLbdd : IsBounded L) (hKL : K ⊆ L)
    (u : E) :
    supportFun K u ≤ supportFun L u :=
  (supportFun_le_iff hKne (hLbdd.subset hKL)).mpr fun _ hx ↦ inner_le_supportFun hLbdd (hKL hx) u

/-- Positive homogeneity in the direction: $h_K(c u) = c \, h_K(u)$ for $c \ge 0$. -/
theorem supportFun_smul_of_nonneg {K : Set E} (hKne : K.Nonempty) (hKbdd : IsBounded K)
    (u : E) {c : ℝ} (hc : 0 ≤ c) :
    supportFun K (c • u) = c * supportFun K u := by
  have himg : (fun x : E ↦ ⟪x, c • u⟫) = fun x : E ↦ c * ⟪x, u⟫ :=
    funext fun x ↦ real_inner_smul_right x u c
  rw [supportFun_def, himg]
  exact csSup_mul_image_of_nonneg hKne (bddAbove_inner_image hKbdd u) hc

/-- Scaling of the set argument: $h_{c K}(u) = h_K(c u)$ for every $c \in \mathbb{R}$. -/
@[simp, grind =]
theorem supportFun_smul_set (c : ℝ) (K : Set E) (u : E) :
    supportFun (c • K) u = supportFun K (c • u) := by
  rw [supportFun_def, supportFun_def]; congr 1; ext r
  simp only [mem_image, mem_smul_set]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by simpa [real_inner_smul_left, real_inner_smul_right]
    using hr⟩, fun ⟨x, hx, hr⟩ ↦ ⟨c • x, ⟨x, hx, rfl⟩,
    by simpa [real_inner_smul_left, real_inner_smul_right] using hr⟩⟩

/-- Scaling of the set argument by a nonnegative scalar: $h_{c K}(u) = c \, h_K(u)$. -/
theorem supportFun_smul_set_of_nonneg {K : Set E} (hKne : K.Nonempty) (hKbdd : IsBounded K)
    {c : ℝ} (hc : 0 ≤ c) (u : E) :
    supportFun (c • K) u = c * supportFun K u := by
  rw [supportFun_smul_set, supportFun_smul_of_nonneg hKne hKbdd u hc]

/-- Subadditivity in the direction: $h_K(u + v) \le h_K(u) + h_K(v)$. -/
theorem supportFun_add_le {K : Set E} (hKne : K.Nonempty) (hKbdd : IsBounded K) (u v : E) :
    supportFun K (u + v) ≤ supportFun K u + supportFun K v :=
  (supportFun_le_iff hKne hKbdd).mpr fun x hx ↦ by
    rw [inner_add_right]
    exact add_le_add (inner_le_supportFun hKbdd hx u) (inner_le_supportFun hKbdd hx v)

/-- Minkowski additivity: $h_{K + L}(u) = h_K(u) + h_L(u)$ for nonempty bounded $K, L$. -/
theorem supportFun_add {K L : Set E} (hKne : K.Nonempty) (hKbdd : IsBounded K)
    (hLne : L.Nonempty) (hLbdd : IsBounded L) (u : E) :
    supportFun (K + L) u = supportFun K u + supportFun L u := by
  have hKLbdd : IsBounded (K + L) := hKbdd.add hLbdd
  refine le_antisymm ?_ ?_
  · refine (supportFun_le_iff (hKne.add hLne) hKLbdd).mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left]
    exact add_le_add (inner_le_supportFun hKbdd hx u) (inner_le_supportFun hLbdd hy u)
  · rw [← le_sub_iff_add_le]
    refine (supportFun_le_iff hKne hKbdd).mpr fun x hx ↦ ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine (supportFun_le_iff hLne hLbdd).mpr fun y hy ↦ ?_
    rw [le_sub_iff_add_le']
    simpa [inner_add_left] using inner_le_supportFun hKLbdd (add_mem_add hx hy) u

/-- Central negation rule: $h_{-K}(u) = h_K(-u)$. -/
@[simp, grind =]
theorem supportFun_neg (K : Set E) (u : E) : supportFun (-K) u = supportFun K (-u) := by
  rw [supportFun_def, supportFun_def]; congr 1; ext r
  simp only [mem_image, mem_neg]
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨-x, hx, by simpa using hr⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨-x, by simpa using hx, by simpa using hr⟩⟩

/-- Adjoint pullback for a linear map between finite-dimensional inner product spaces:
$h_{T(K)}(u) = h_K(T^* u)$. -/
theorem supportFun_image_linearMap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) (K : Set E) (u : F) :
    supportFun (T '' K) u = supportFun K (LinearMap.adjoint T u) := by
  rw [supportFun_def, supportFun_def]; congr 1; ext r
  simp only [mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by rwa [LinearMap.adjoint_inner_right]⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨T x, ⟨x, hx, rfl⟩, by rwa [← LinearMap.adjoint_inner_right]⟩⟩

/-- Adjoint pullback for a linear equivalence: $h_{T(K)}(u) = h_K(T^* u)$. -/
theorem supportFun_image_linearEquiv [FiniteDimensional ℝ E] (T : E ≃ₗ[ℝ] E) (K : Set E) (u : E) :
    supportFun (T '' K) u = supportFun K (LinearMap.adjoint T.toLinearMap u) :=
  supportFun_image_linearMap T.toLinearMap K u

/-- Convex hull invariance: $h_{\mathrm{conv}(K)}(u) = h_K(u)$ for nonempty bounded $K$. -/
theorem supportFun_convexHull {K : Set E} (hKne : K.Nonempty) (hKbdd : IsBounded K) (u : E) :
    supportFun (convexHull ℝ K) u = supportFun K u := by
  have hcbdd : IsBounded (convexHull ℝ K) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hKbdd
    exact Metric.isBounded_closedBall.subset (convexHull_min
      (fun x hx ↦ mem_closedBall_zero_iff.mpr ((hC x hx).trans (le_max_left C 0)))
      (convex_closedBall (0 : E) (max C 0)))
  refine le_antisymm ?_ (supportFun_mono hKne hcbdd (subset_convexHull ℝ K) u)
  exact (supportFun_le_iff hKne.convexHull hcbdd).mpr
    (convexHull_min (fun x hx ↦ inner_le_supportFun hKbdd hx u) (convex_inner_le u _))

/-- Union formula: $h_{K \cup L}(u) = \max(h_K(u), h_L(u))$ for nonempty bounded $K, L$. -/
theorem supportFun_union {K L : Set E} (hKne : K.Nonempty) (hKbdd : IsBounded K)
    (hLne : L.Nonempty) (hLbdd : IsBounded L) (u : E) :
    supportFun (K ∪ L) u = max (supportFun K u) (supportFun L u) := by
  have hunion_ne : (K ∪ L).Nonempty := hKne.mono subset_union_left
  have hunion_bdd : IsBounded (K ∪ L) := hKbdd.union hLbdd
  refine le_antisymm ((supportFun_le_iff hunion_ne hunion_bdd).mpr fun x hx ↦ ?_)
    (max_le (supportFun_mono hKne hunion_bdd subset_union_left u)
      (supportFun_mono hLne hunion_bdd subset_union_right u))
  rcases hx with hxK | hxL
  · exact (inner_le_supportFun hKbdd hxK u).trans (le_max_left _ _)
  · exact (inner_le_supportFun hLbdd hxL u).trans (le_max_right _ _)

/-- **Half-Space Characterization**: in a real Hilbert space, $x$ lies in a closed, convex,
nonempty, bounded set $K$ if and only if $\langle x, u \rangle \le h_K(u)$ for every $u \in E$. -/
theorem mem_iff_forall_inner_le_supportFun [CompleteSpace E] {K : Set E}
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (hKne : K.Nonempty) (hKbdd : IsBounded K) {x : E} :
    x ∈ K ↔ ∀ u : E, ⟪x, u⟫ ≤ supportFun K u := by
  refine ⟨fun hx u ↦ inner_le_supportFun hKbdd hx u, fun hle ↦ ?_⟩
  by_contra hxK
  obtain ⟨f, t, hfK, hfx⟩ := geometric_hahn_banach_closed_point hKconv hKcl hxK
  let u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfu : ∀ y : E, f y = ⟪y, u⟫ := fun y ↦ by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      LinearIsometryEquiv.apply_symm_apply]
  have hsup_le : supportFun K u ≤ t :=
    (supportFun_le_iff hKne hKbdd).mpr fun y hy ↦ (hfu y ▸ hfK y hy).le
  linarith [hfu x ▸ hfx, hle u]

/-- **Hahn–Banach Realization of Bounded Sublinear Functionals**: on a real Hilbert space $E$,
every positively homogeneous, subadditive, linearly upper-bounded $h \colon E \to \mathbb{R}$ is
attained at any $u \in E$ by some $x \in E$ satisfying $\langle x, v \rangle \le h(v)$ for all
$v \in E$. -/
theorem exists_mem_inner_eq_of_sublinear [CompleteSpace E] {h : E → ℝ}
    (h_hom : ∀ c : ℝ, 0 < c → ∀ v, h (c • v) = c * h v)
    (h_add : ∀ v w, h (v + w) ≤ h v + h w)
    (h_bdd : ∃ C : ℝ, ∀ v, h v ≤ C * ‖v‖) (u : E) :
    ∃ x : E, (∀ v : E, ⟪x, v⟫ ≤ h v) ∧ ⟪x, u⟫ = h u := by
  have h0 : h 0 = 0 := by
    have h2 := h_hom 2 two_pos 0; rw [smul_zero] at h2; linarith
  have hneg : ∀ v : E, -h v ≤ h (-v) := fun v ↦ by
    have h1 := h_add v (-v); rw [add_neg_cancel, h0] at h1; linarith
  have hspan_zero : ∀ c : ℝ, c • u = 0 → c • h u = 0 := fun c hc ↦ by
    rcases smul_eq_zero.mp hc with rfl | rfl <;> simp [h0]
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' u (h u) hspan_zero
  have hf_le : ∀ v : f.domain, f v ≤ h v := fun v ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.property
    have hfv : f v = c * h u := by
      have hv_eq : v = ⟨c • u, hc ▸ v.property⟩ := Subtype.ext hc.symm
      rw [hv_eq, LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul]
    rw [hfv, ← hc]
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · have hmc : 0 < -c := neg_pos.mpr hc_neg
      calc c * h u = (-c) * (-h u) := by ring
        _ ≤ (-c) * h (-u) := mul_le_mul_of_nonneg_left (hneg u) hmc.le
        _ = h ((-c) • (-u)) := (h_hom (-c) hmc (-u)).symm
        _ = h (c • u) := by rw [smul_neg, neg_smul, neg_neg]
    · simp [h0]
    · exact (h_hom c hc_pos u).ge
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f h h_hom h_add hf_le
  have hgu : g u = h u :=
    (hg_ext ⟨u, Submodule.mem_span_singleton_self u⟩).trans
      (LinearPMap.mkSpanSingleton'_apply_self u (h u) hspan_zero _)
  obtain ⟨C, hC⟩ := h_bdd
  have hg_cont : ∀ v : E, ‖g v‖ ≤ max C 0 * ‖v‖ := fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hg_le v).trans ((hC v).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg v)))⟩
    have hmv : -g v ≤ max C 0 * ‖v‖ :=
      (map_neg g v).symm ▸ (hg_le (-v)).trans ((hC (-v)).trans
        (by rw [norm_neg]; exact mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg v)))
    linarith
  let gCont : StrongDual ℝ E := g.mkContinuous (max C 0) hg_cont
  let x : E := (InnerProductSpace.toDual ℝ E).symm gCont
  have hgx : ∀ v : E, ⟪x, v⟫ = g v := fun v ↦ by
    have h1 : InnerProductSpace.toDual ℝ E x v = gCont v :=
      DFunLike.congr_fun ((InnerProductSpace.toDual ℝ E).apply_symm_apply gCont) v
    simpa [InnerProductSpace.toDual_apply_apply, gCont] using h1
  exact ⟨x, fun v ↦ (hgx v).symm ▸ hg_le v, (hgx u).trans hgu⟩

/-- **Sublinear Support Function Recovery**: on a real Hilbert space $E$, the support function of
$\{x \in E \mid \forall v, \langle x, v \rangle \le h(v)\}$ equals $h$ for every positively
homogeneous, subadditive, linearly upper-bounded $h \colon E \to \mathbb{R}$. -/
theorem supportFun_eq_of_sublinear [CompleteSpace E] {h : E → ℝ}
    (h_hom : ∀ c : ℝ, 0 < c → ∀ v, h (c • v) = c * h v)
    (h_add : ∀ v w, h (v + w) ≤ h v + h w)
    (h_bdd : ∃ C : ℝ, ∀ v, h v ≤ C * ‖v‖) (u : E) :
    supportFun {x : E | ∀ v : E, ⟪x, v⟫ ≤ h v} u = h u := by
  obtain ⟨x₀, hx₀, hx₀u⟩ := exists_mem_inner_eq_of_sublinear h_hom h_add h_bdd u
  obtain ⟨C, hC⟩ := h_bdd
  have hbdd : IsBounded {x : E | ∀ v : E, ⟪x, v⟫ ≤ h v} :=
    isBounded_iff_forall_norm_le.mpr ⟨max C 0, fun x hx ↦
      norm_le_of_inner_self_le ((hx x).trans (hC x))⟩
  exact le_antisymm ((supportFun_le_iff ⟨x₀, hx₀⟩ hbdd).mpr fun x hx ↦ hx u)
    (hx₀u ▸ inner_le_supportFun hbdd hx₀ u)

end SetSupportFun

/-! ### Firey–Lutwak $L_p$-support function and $L_p$-Minkowski sum -/

section LpMinkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Firey–Lutwak $L_p$-support function of $K, L \subseteq E$ for $p \in [1, \infty]$:
$\max(h_K(u), h_L(u))$ for $p = \infty$, and $(h_K(u)^p + h_L(u)^p)^{1/p}$ for finite $p$. -/
noncomputable def lpSupportFun (p : ℝ≥0∞) (K L : Set E) (u : E) : ℝ :=
  if p = ⊤ then
    max (supportFun K u) (supportFun L u)
  else
    ((supportFun K u) ^ p.toReal + (supportFun L u) ^ p.toReal) ^ (1 / p.toReal)

/-- Definitional unfolding of `Convex.lpSupportFun`. -/
theorem lpSupportFun_def (p : ℝ≥0∞) (K L : Set E) (u : E) :
    lpSupportFun p K L u =
      if p = ⊤ then max (supportFun K u) (supportFun L u)
      else ((supportFun K u) ^ p.toReal + (supportFun L u) ^ p.toReal) ^ (1 / p.toReal) := (rfl)

/-- The Firey–Lutwak $L_p$-Minkowski sum
$K +_p L = \{x \in E \mid \forall u \in E, \langle x, u \rangle \le h_{K +_p L}(u)\}$. -/
def lpMinkowskiSum (p : ℝ≥0∞) (K L : Set E) : Set E :=
  {x : E | ∀ u : E, ⟪x, u⟫ ≤ lpSupportFun p K L u}

/-- Definitional unfolding of `Convex.lpMinkowskiSum`. -/
theorem lpMinkowskiSum_def (p : ℝ≥0∞) (K L : Set E) :
    lpMinkowskiSum p K L = {x : E | ∀ u : E, ⟪x, u⟫ ≤ lpSupportFun p K L u} := (rfl)

/-- Membership criterion for `Convex.lpMinkowskiSum`. -/
@[simp, grind =]
theorem mem_lpMinkowskiSum_iff {p : ℝ≥0∞} {K L : Set E} {x : E} :
    x ∈ lpMinkowskiSum p K L ↔ ∀ u : E, ⟪x, u⟫ ≤ lpSupportFun p K L u :=
  Iff.rfl

/-- At $p = \infty$, `lpSupportFun` is the pointwise maximum of the two support functions. -/
@[simp, grind =]
theorem lpSupportFun_top (K L : Set E) (u : E) :
    lpSupportFun ⊤ K L u = max (supportFun K u) (supportFun L u) := by
  simp only [lpSupportFun_def, ↓reduceIte]

/-- For finite $p \ne \infty$, `lpSupportFun` equals $(h_K(u)^p + h_L(u)^p)^{1/p}$. -/
theorem lpSupportFun_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (K L : Set E) (u : E) :
    lpSupportFun p K L u =
      ((supportFun K u) ^ p.toReal + (supportFun L u) ^ p.toReal) ^ (1 / p.toReal) := by
  simp only [lpSupportFun_def, hp, ↓reduceIte]

/-- At $p = 1$, `lpSupportFun` is the sum of the two support functions. -/
@[simp, grind =]
theorem lpSupportFun_one (K L : Set E) (u : E) :
    lpSupportFun 1 K L u = supportFun K u + supportFun L u := by
  rw [lpSupportFun_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one, div_one,
    Real.rpow_one, Real.rpow_one, Real.rpow_one]

/-- Commutativity of `Convex.lpSupportFun` in the two set arguments. -/
theorem lpSupportFun_comm (p : ℝ≥0∞) (K L : Set E) (u : E) :
    lpSupportFun p K L u = lpSupportFun p L K u := by
  by_cases hpt : p = ⊤
  · subst hpt; simp [max_comm]
  · rw [lpSupportFun_of_ne_top hpt, lpSupportFun_of_ne_top hpt, add_comm]

/-- Evaluating `lpSupportFun` at `0` yields `0` whenever $1 \le p$ and $K, L$ are nonempty. -/
@[simp, grind =]
theorem lpSupportFun_zero_right {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKne : K.Nonempty) (hLne : L.Nonempty) :
    lpSupportFun p K L 0 = 0 := by
  by_cases hpt : p = ⊤
  · subst hpt; simp [hKne, hLne]
  · have hp0 : p.toReal ≠ 0 := by linarith [one_le_toReal_of_one_le hp hpt]
    rw [lpSupportFun_of_ne_top hpt, supportFun_zero_right hKne, supportFun_zero_right hLne,
      Real.zero_rpow hp0, add_zero, Real.zero_rpow (one_div_ne_zero hp0)]

/-- Nonnegativity of `lpSupportFun` for bounded sets containing the origin. -/
theorem lpSupportFun_nonneg {p : ℝ≥0∞} {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) (u : E) :
    0 ≤ lpSupportFun p K L u := by
  have hK0 := supportFun_nonneg_of_zero_mem hKbdd h0K u
  have hL0 := supportFun_nonneg_of_zero_mem hLbdd h0L u
  by_cases hpt : p = ⊤
  · subst hpt; exact hK0.trans (le_max_left _ _)
  · rw [lpSupportFun_of_ne_top hpt]
    exact Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hL0 _)) _

/-- Lower bound by the left support function: $h_K(u) \le h_{K +_p L}(u)$. -/
theorem supportFun_le_lpSupportFun_left {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) (u : E) :
    supportFun K u ≤ lpSupportFun p K L u := by
  have hK0 := supportFun_nonneg_of_zero_mem hKbdd h0K u
  have hL0 := supportFun_nonneg_of_zero_mem hLbdd h0L u
  by_cases hpt : p = ⊤
  · subst hpt; exact le_max_left _ _
  · have hp_pos : 0 < p.toReal := by linarith [one_le_toReal_of_one_le hp hpt]
    rw [lpSupportFun_of_ne_top hpt]
    calc supportFun K u = ((supportFun K u) ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul hK0, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ ((supportFun K u) ^ p.toReal + (supportFun L u) ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hK0 _)
            (le_add_of_nonneg_right (Real.rpow_nonneg hL0 _)) (by positivity)

/-- Lower bound by the right support function: $h_L(u) \le h_{K +_p L}(u)$. -/
theorem supportFun_le_lpSupportFun_right {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) (u : E) :
    supportFun L u ≤ lpSupportFun p K L u := by
  rw [lpSupportFun_comm]; exact supportFun_le_lpSupportFun_left hp hLbdd h0L hKbdd h0K u

/-- Upper bound by the classical sum: $h_{K +_p L}(u) \le h_K(u) + h_L(u)$. -/
theorem lpSupportFun_le_add {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) (u : E) :
    lpSupportFun p K L u ≤ supportFun K u + supportFun L u := by
  have hK0 := supportFun_nonneg_of_zero_mem hKbdd h0K u
  have hL0 := supportFun_nonneg_of_zero_mem hLbdd h0L u
  by_cases hpt : p = ⊤
  · subst hpt; exact max_le (le_add_of_nonneg_right hL0) (le_add_of_nonneg_left hK0)
  · have hp1 := one_le_toReal_of_one_le hp hpt
    have hp_pos : 0 < p.toReal := by linarith
    rw [lpSupportFun_of_ne_top hpt]
    have hmink := two_rpow_add_le hp1 hK0 le_rfl le_rfl hL0
    rw [add_zero, zero_add, Real.zero_rpow hp_pos.ne', add_zero, zero_add,
      ← Real.rpow_mul hK0, ← Real.rpow_mul hL0, mul_one_div_cancel hp_pos.ne',
      Real.rpow_one, Real.rpow_one] at hmink
    exact hmink

/-- Positive homogeneity of `lpSupportFun`: $h_{K +_p L}(c u) = c \, h_{K +_p L}(u)$ for
$c \ge 0$. -/
theorem lpSupportFun_smul_of_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L)
    (u : E) {c : ℝ} (hc : 0 ≤ c) :
    lpSupportFun p K L (c • u) = c * lpSupportFun p K L u := by
  have hK0 := supportFun_nonneg_of_zero_mem hKbdd h0K u
  have hL0 := supportFun_nonneg_of_zero_mem hLbdd h0L u
  have hKc := supportFun_smul_of_nonneg ⟨0, h0K⟩ hKbdd u hc
  have hLc := supportFun_smul_of_nonneg ⟨0, h0L⟩ hLbdd u hc
  by_cases hpt : p = ⊤
  · subst hpt; rw [lpSupportFun_top, lpSupportFun_top, hKc, hLc, mul_max_of_nonneg _ _ hc]
  · have hp_pos : 0 < p.toReal := by linarith [one_le_toReal_of_one_le hp hpt]
    rw [lpSupportFun_of_ne_top hpt, lpSupportFun_of_ne_top hpt, hKc, hLc,
      Real.mul_rpow hc hK0, Real.mul_rpow hc hL0, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg hc _)
        (add_nonneg (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hL0 _)),
      ← Real.rpow_mul hc, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Subadditivity of `lpSupportFun` via Minkowski's $L_p$-inequality (for finite $p \ge 1$) and
`max_add_le` (for $p = \infty$). -/
theorem lpSupportFun_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L)
    (u v : E) :
    lpSupportFun p K L (u + v) ≤ lpSupportFun p K L u + lpSupportFun p K L v := by
  have hKu := supportFun_nonneg_of_zero_mem hKbdd h0K u
  have hKv := supportFun_nonneg_of_zero_mem hKbdd h0K v
  have hLu := supportFun_nonneg_of_zero_mem hLbdd h0L u
  have hLv := supportFun_nonneg_of_zero_mem hLbdd h0L v
  have hKadd := supportFun_add_le ⟨0, h0K⟩ hKbdd u v
  have hLadd := supportFun_add_le ⟨0, h0L⟩ hLbdd u v
  by_cases hpt : p = ⊤
  · subst hpt; simp only [lpSupportFun_top]
    exact max_le (hKadd.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (hLadd.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  · have hp1 := one_le_toReal_of_one_le hp hpt
    have hp_pos : 0 < p.toReal := by linarith
    have hKuv := supportFun_nonneg_of_zero_mem hKbdd h0K (u + v)
    have hLuv := supportFun_nonneg_of_zero_mem hLbdd h0L (u + v)
    rw [lpSupportFun_of_ne_top hpt, lpSupportFun_of_ne_top hpt, lpSupportFun_of_ne_top hpt]
    exact (Real.rpow_le_rpow
      (add_nonneg (Real.rpow_nonneg hKuv _) (Real.rpow_nonneg hLuv _))
      (add_le_add (Real.rpow_le_rpow hKuv hKadd hp_pos.le)
        (Real.rpow_le_rpow hLuv hLadd hp_pos.le))
      (by positivity)).trans (two_rpow_add_le hp1 hKu hLu hKv hLv)

/-- Inclusion monotonicity of `lpSupportFun` in both set arguments for $1 \le p$. -/
theorem lpSupportFun_mono {p : ℝ≥0∞} (hp : 1 ≤ p) {K₁ K₂ L₁ L₂ : Set E}
    (hK : K₁ ⊆ K₂) (hL : L₁ ⊆ L₂)
    (h0K₁ : (0 : E) ∈ K₁) (hK₂bdd : IsBounded K₂)
    (h0L₁ : (0 : E) ∈ L₁) (hL₂bdd : IsBounded L₂) (u : E) :
    lpSupportFun p K₁ L₁ u ≤ lpSupportFun p K₂ L₂ u := by
  have hKle := supportFun_mono ⟨0, h0K₁⟩ hK₂bdd hK u
  have hLle := supportFun_mono ⟨0, h0L₁⟩ hL₂bdd hL u
  by_cases hpt : p = ⊤
  · subst hpt; exact max_le_max hKle hLle
  · have hp_pos : 0 < p.toReal := by linarith [one_le_toReal_of_one_le hp hpt]
    have hK₁0 := supportFun_nonneg_of_zero_mem (hK₂bdd.subset hK) h0K₁ u
    have hL₁0 := supportFun_nonneg_of_zero_mem (hL₂bdd.subset hL) h0L₁ u
    rw [lpSupportFun_of_ne_top hpt, lpSupportFun_of_ne_top hpt]
    exact Real.rpow_le_rpow
      (add_nonneg (Real.rpow_nonneg hK₁0 _) (Real.rpow_nonneg hL₁0 _))
      (add_le_add (Real.rpow_le_rpow hK₁0 hKle hp_pos.le)
        (Real.rpow_le_rpow hL₁0 hLle hp_pos.le))
      (by positivity)

/-- Scaling of both set arguments in `lpSupportFun` by a nonnegative scalar $c \ge 0$. -/
theorem lpSupportFun_smul_set_of_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L)
    {c : ℝ} (hc : 0 ≤ c) (u : E) :
    lpSupportFun p (c • K) (c • L) u = c * lpSupportFun p K L u := by
  have heq : lpSupportFun p (c • K) (c • L) u = lpSupportFun p K L (c • u) := by
    by_cases hpt : p = ⊤
    · subst hpt; simp
    · rw [lpSupportFun_of_ne_top hpt, lpSupportFun_of_ne_top hpt,
        supportFun_smul_set, supportFun_smul_set]
  rw [heq, lpSupportFun_smul_of_nonneg hp hKbdd h0K hLbdd h0L u hc]

/-- Negation equivariance of `lpSupportFun`: $h_{(-K) +_p (-L)}(u) = h_{K +_p L}(-u)$. -/
@[simp, grind =]
theorem lpSupportFun_neg (p : ℝ≥0∞) (K L : Set E) (u : E) :
    lpSupportFun p (-K) (-L) u = lpSupportFun p K L (-u) := by
  by_cases hpt : p = ⊤
  · subst hpt; simp
  · rw [lpSupportFun_of_ne_top hpt, lpSupportFun_of_ne_top hpt, supportFun_neg, supportFun_neg]

/-- Adjoint pullback for `lpSupportFun` under a linear map in finite dimensions. -/
theorem lpSupportFun_image_linearMap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (p : ℝ≥0∞) (T : E →ₗ[ℝ] F) (K L : Set E) (u : F) :
    lpSupportFun p (T '' K) (T '' L) u = lpSupportFun p K L (LinearMap.adjoint T u) := by
  by_cases hpt : p = ⊤
  · subst hpt; simp [supportFun_image_linearMap]
  · rw [lpSupportFun_of_ne_top hpt, lpSupportFun_of_ne_top hpt,
      supportFun_image_linearMap, supportFun_image_linearMap]

/-- Adjoint pullback for `lpSupportFun` under a linear equivalence in finite dimensions. -/
theorem lpSupportFun_image_linearEquiv [FiniteDimensional ℝ E]
    (p : ℝ≥0∞) (T : E ≃ₗ[ℝ] E) (K L : Set E) (u : E) :
    lpSupportFun p (T '' K) (T '' L) u = lpSupportFun p K L (LinearMap.adjoint T.toLinearMap u) :=
  lpSupportFun_image_linearMap p T.toLinearMap K L u

/-! ### Core properties of `Convex.lpMinkowskiSum` -/

/-- The $L_p$-Minkowski sum $K +_p L$ is always convex. -/
theorem convex_lpMinkowskiSum (p : ℝ≥0∞) (K L : Set E) : Convex ℝ (lpMinkowskiSum p K L) :=
  fun _ hx _ hy _ _ ha hb hab u ↦ convex_inner_le u (lpSupportFun p K L u) (hx u) (hy u) ha hb hab

/-- The $L_p$-Minkowski sum $K +_p L$ is always closed. -/
theorem isClosed_lpMinkowskiSum (p : ℝ≥0∞) (K L : Set E) : IsClosed (lpMinkowskiSum p K L) := by
  have heq : lpMinkowskiSum p K L = ⋂ u : E, {x : E | ⟪x, u⟫ ≤ lpSupportFun p K L u} := by
    ext x; simp [lpMinkowskiSum_def]
  rw [heq]
  exact isClosed_iInter fun u ↦ isClosed_le (continuous_id.inner continuous_const) continuous_const

private lemma lpSupportFun_le_const_mul_norm {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) :
    ∃ C : ℝ, ∀ u : E, lpSupportFun p K L u ≤ C * ‖u‖ := by
  obtain ⟨CK, hCK⟩ := isBounded_iff_forall_norm_le.mp hKbdd
  obtain ⟨CL, hCL⟩ := isBounded_iff_forall_norm_le.mp hLbdd
  refine ⟨max CK 0 + max CL 0, fun u ↦ (lpSupportFun_le_add hp hKbdd h0K hLbdd h0L u).trans ?_⟩
  rw [add_mul]
  exact add_le_add
    ((supportFun_le_iff ⟨0, h0K⟩ hKbdd).mpr fun x hx ↦ (le_abs_self _).trans
      ((abs_real_inner_le_norm x u).trans
        (mul_le_mul_of_nonneg_right ((hCK x hx).trans (le_max_left CK 0)) (norm_nonneg u))))
    ((supportFun_le_iff ⟨0, h0L⟩ hLbdd).mpr fun y hy ↦ (le_abs_self _).trans
      ((abs_real_inner_le_norm y u).trans
        (mul_le_mul_of_nonneg_right ((hCL y hy).trans (le_max_left CL 0)) (norm_nonneg u))))

/-- For $1 \le p$ and bounded $K, L$ containing `0`, $K +_p L$ is bounded. -/
theorem isBounded_lpMinkowskiSum {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) :
    IsBounded (lpMinkowskiSum p K L) := by
  obtain ⟨C, hC⟩ := lpSupportFun_le_const_mul_norm hp hKbdd h0K hLbdd h0L
  exact isBounded_iff_forall_norm_le.mpr ⟨max C 0, fun x hx ↦
    norm_le_of_inner_self_le ((hx x).trans (hC x))⟩

/-- In finite dimensions, $K +_p L$ is compact for $1 \le p$ and bounded $K, L$ containing `0`. -/
theorem isCompact_lpMinkowskiSum [FiniteDimensional ℝ E] {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) :
    IsCompact (lpMinkowskiSum p K L) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_lpMinkowskiSum p K L)
    (isBounded_lpMinkowskiSum hp hKbdd h0K hLbdd h0L)

/-- For bounded $K, L$ containing the origin, $0 \in K +_p L$. -/
theorem zero_mem_lpMinkowskiSum {p : ℝ≥0∞} {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) :
    (0 : E) ∈ lpMinkowskiSum p K L := fun u ↦ by
  simpa using lpSupportFun_nonneg (p := p) hKbdd h0K hLbdd h0L u

/-- Left factor inclusion: $K \subseteq K +_p L$ for $1 \le p$ and bounded $K, L$ containing `0`. -/
theorem subset_lpMinkowskiSum_left {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) :
    K ⊆ lpMinkowskiSum p K L := fun _ hx u ↦
  (inner_le_supportFun hKbdd hx u).trans (supportFun_le_lpSupportFun_left hp hKbdd h0K hLbdd h0L u)

/-- Right factor inclusion: $L \subseteq K +_p L$ for $1 \le p$ and bounded $K, L$ containing `0`.
-/
theorem subset_lpMinkowskiSum_right {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) :
    L ⊆ lpMinkowskiSum p K L := fun _ hy u ↦
  (inner_le_supportFun hLbdd hy u).trans (supportFun_le_lpSupportFun_right hp hKbdd h0K hLbdd h0L u)

/-- Commutativity of $L_p$-Minkowski addition: $K +_p L = L +_p K$. -/
theorem lpMinkowskiSum_comm (p : ℝ≥0∞) (K L : Set E) :
    lpMinkowskiSum p K L = lpMinkowskiSum p L K := by
  ext x; simp only [mem_lpMinkowskiSum_iff, lpSupportFun_comm p K L]

/-- **Support Function of the $L_p$-Minkowski Sum**: in a real Hilbert space, for $1 \le p$ and
bounded $K, L$ containing `0`, $h_{K +_p L}(u)$ equals `lpSupportFun p K L u`. -/
theorem supportFun_lpMinkowskiSum [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) (u : E) :
    supportFun (lpMinkowskiSum p K L) u = lpSupportFun p K L u :=
  supportFun_eq_of_sublinear
    (fun _ hc v ↦ lpSupportFun_smul_of_nonneg hp hKbdd h0K hLbdd h0L v hc.le)
    (lpSupportFun_add_le hp hKbdd h0K hLbdd h0L)
    (lpSupportFun_le_const_mul_norm hp hKbdd h0K hLbdd h0L) u

/-- At $p = 1$, $K +_1 L = K + L$ for compact convex nonempty sets in a real Hilbert space. -/
theorem lpMinkowskiSum_one [CompleteSpace E] {K L : Set E}
    (hKcpt : IsCompact K) (hKconv : Convex ℝ K) (hKne : K.Nonempty)
    (hLcpt : IsCompact L) (hLconv : Convex ℝ L) (hLne : L.Nonempty) :
    lpMinkowskiSum 1 K L = K + L := by
  ext x
  rw [mem_lpMinkowskiSum_iff,
    mem_iff_forall_inner_le_supportFun (hKcpt.add hLcpt).isClosed (hKconv.add hLconv)
      (hKne.add hLne) (hKcpt.isBounded.add hLcpt.isBounded)]
  exact forall_congr' fun u ↦ by
    rw [lpSupportFun_one, supportFun_add hKne hKcpt.isBounded hLne hLcpt.isBounded u]

/-- At $p = \infty$, $K +_\infty L = \mathrm{conv}(K \cup L)$ for compact nonempty sets in finite
dimensions. -/
theorem lpMinkowskiSum_top [FiniteDimensional ℝ E] {K L : Set E}
    (hKcpt : IsCompact K) (hKne : K.Nonempty) (hLcpt : IsCompact L) (hLne : L.Nonempty) :
    lpMinkowskiSum ⊤ K L = convexHull ℝ (K ∪ L) := by
  have hcomp : IsCompact (convexHull ℝ (K ∪ L)) := (hKcpt.union hLcpt).convexHull
  ext x
  rw [mem_lpMinkowskiSum_iff,
    mem_iff_forall_inner_le_supportFun hcomp.isClosed (convex_convexHull ℝ (K ∪ L))
      (hKne.mono subset_union_left).convexHull hcomp.isBounded]
  exact forall_congr' fun u ↦ by
    rw [lpSupportFun_top,
      supportFun_convexHull (hKne.mono subset_union_left) (hKcpt.isBounded.union hLcpt.isBounded),
      supportFun_union hKne hKcpt.isBounded hLne hLcpt.isBounded]

/-- Monotonicity of $L_p$-Minkowski addition in both arguments for $1 \le p$. -/
theorem lpMinkowskiSum_mono {p : ℝ≥0∞} (hp : 1 ≤ p) {K₁ K₂ L₁ L₂ : Set E}
    (hK : K₁ ⊆ K₂) (hL : L₁ ⊆ L₂)
    (h0K₁ : (0 : E) ∈ K₁) (hK₂bdd : IsBounded K₂)
    (h0L₁ : (0 : E) ∈ L₁) (hL₂bdd : IsBounded L₂) :
    lpMinkowskiSum p K₁ L₁ ⊆ lpMinkowskiSum p K₂ L₂ := fun _ hx u ↦
  (hx u).trans (lpSupportFun_mono hp hK hL h0K₁ hK₂bdd h0L₁ hL₂bdd u)

/-- Positive homogeneity: $(c K) +_p (c L) = c (K +_p L)$ for $c \ge 0$, $1 \le p$, and bounded
$K, L$ containing `0`. -/
theorem lpMinkowskiSum_smul {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L)
    {c : ℝ} (hc : 0 ≤ c) :
    lpMinkowskiSum p (c • K) (c • L) = c • lpMinkowskiSum p K L := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · ext x
    simp only [mem_lpMinkowskiSum_iff,
      lpSupportFun_smul_set_of_nonneg hp hKbdd h0K hLbdd h0L le_rfl,
      zero_mul, mem_smul_set, zero_smul]
    refine ⟨fun hx ↦ ⟨0, zero_mem_lpMinkowskiSum hKbdd h0K hLbdd h0L, ?_⟩,
      fun ⟨_, _, h0x⟩ u ↦ by rw [← h0x, inner_zero_left]⟩
    have hx0 : x = 0 := by simpa using hx x
    exact hx0.symm
  · ext x
    rw [mem_lpMinkowskiSum_iff, mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne', mem_lpMinkowskiSum_iff]
    exact forall_congr' fun u ↦ by
      rw [lpSupportFun_smul_set_of_nonneg hp hKbdd h0K hLbdd h0L hc_pos.le, real_inner_smul_left,
        inv_mul_le_iff₀ hc_pos]

/-- Central negation distributes over $L_p$-Minkowski addition: $(-K) +_p (-L) = -(K +_p L)$. -/
theorem lpMinkowskiSum_neg (p : ℝ≥0∞) (K L : Set E) :
    lpMinkowskiSum p (-K) (-L) = -lpMinkowskiSum p K L := by
  ext x; simp only [mem_lpMinkowskiSum_iff, mem_neg, lpSupportFun_neg]
  exact ⟨fun h u ↦ by simpa using h (-u), fun h u ↦ by simpa using h (-u)⟩

/-- Equivariance under a linear equivalence: $T(K +_p L) = T(K) +_p T(L)$. -/
theorem image_linearEquiv_lpMinkowskiSum [FiniteDimensional ℝ E]
    (p : ℝ≥0∞) (T : E ≃ₗ[ℝ] E) (K L : Set E) :
    T '' lpMinkowskiSum p K L = lpMinkowskiSum p (T '' K) (T '' L) := by
  ext y
  have himg : y ∈ T '' lpMinkowskiSum p K L ↔ T.symm y ∈ lpMinkowskiSum p K L :=
    ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, T.symm_apply_apply],
      fun hy ↦ ⟨T.symm y, hy, T.apply_symm_apply y⟩⟩
  rw [himg, mem_lpMinkowskiSum_iff, mem_lpMinkowskiSum_iff]
  refine ⟨fun h u ↦ ?_, fun h v ↦ ?_⟩
  · rw [lpSupportFun_image_linearEquiv]
    simpa [LinearMap.adjoint_inner_right] using h (LinearMap.adjoint T.toLinearMap u)
  · let u : E := LinearMap.adjoint T.symm.toLinearMap v
    have hu : LinearMap.adjoint T.toLinearMap u = v := ext_inner_left ℝ fun x ↦ by
      simp [u, LinearMap.adjoint_inner_right]
    have hinner : ⟪T.symm y, v⟫ = ⟪y, u⟫ := by
      rw [← hu, LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap, T.apply_symm_apply]
    rw [hinner, ← hu, ← lpSupportFun_image_linearEquiv p T K L u]
    exact h u

/-- Equivariance under a linear map between finite-dimensional inner product spaces:
$T(K +_p L) = T(K) +_p T(L)$ for $1 \le p$ and bounded $K, L$ containing `0`. -/
theorem image_linearMap_lpMinkowskiSum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (T : E →ₗ[ℝ] F) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L) :
    T '' lpMinkowskiSum p K L = lpMinkowskiSum p (T '' K) (T '' L) := by
  have hcomp : IsCompact (T '' lpMinkowskiSum p K L) :=
    (isCompact_lpMinkowskiSum hp hKbdd h0K hLbdd h0L).image T.continuous_of_finiteDimensional
  have hne : (T '' lpMinkowskiSum p K L).Nonempty :=
    ⟨0, ⟨0, zero_mem_lpMinkowskiSum hKbdd h0K hLbdd h0L, map_zero T⟩⟩
  ext y
  rw [mem_lpMinkowskiSum_iff,
    mem_iff_forall_inner_le_supportFun hcomp.isClosed
      ((convex_lpMinkowskiSum p K L).linear_image T) hne hcomp.isBounded]
  exact forall_congr' fun u ↦ by
    rw [supportFun_image_linearMap, supportFun_lpMinkowskiSum hp hKbdd h0K hLbdd h0L,
      lpSupportFun_image_linearMap]

/-- If $\mathrm{int}(K)$ is nonempty, then so is $\mathrm{int}(K +_p L)$. -/
theorem nonempty_interior_lpMinkowskiSum_of_left {p : ℝ≥0∞} (hp : 1 ≤ p) {K L : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hLbdd : IsBounded L) (h0L : (0 : E) ∈ L)
    (hint : (interior K).Nonempty) :
    (interior (lpMinkowskiSum p K L)).Nonempty :=
  hint.mono (interior_mono (subset_lpMinkowskiSum_left hp hKbdd h0K hLbdd h0L))

/-- If $K$ is bounded, contains `0`, and has nonempty interior, then
$0 \in \mathrm{int}(K +_p (-K))$ for every $1 \le p \le \infty$. -/
theorem zero_mem_interior_lpMinkowskiSum_neg {p : ℝ≥0∞} (hp : 1 ≤ p) {K : Set E}
    (hKbdd : IsBounded K) (h0K : (0 : E) ∈ K) (hint : (interior K).Nonempty) :
    (0 : E) ∈ interior (lpMinkowskiSum p K (-K)) := by
  have h0neg : (0 : E) ∈ -K := by simpa using h0K
  have hKsub := subset_lpMinkowskiSum_left hp hKbdd h0K hKbdd.neg h0neg
  have hnegsub := subset_lpMinkowskiSum_right hp hKbdd h0K hKbdd.neg h0neg
  obtain ⟨x₀, hx₀⟩ := hint
  have hopen : IsOpen ((1 / 2 : ℝ) • (interior K + -interior K)) :=
    (isOpen_interior.add_right).smul₀ (by norm_num)
  have hsub : (1 / 2 : ℝ) • (interior K + -interior K) ⊆ lpMinkowskiSum p K (-K) := by
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    dsimp only; rw [smul_add]
    exact convex_lpMinkowskiSum p K (-K)
      (hKsub (interior_subset hx)) (hnegsub (mem_neg.mpr (interior_subset (mem_neg.mp hy))))
      (by norm_num) (by norm_num) (by norm_num)
  exact interior_maximal hsub hopen
    ⟨x₀ + (-x₀), ⟨x₀, hx₀, -x₀, by simpa using hx₀, rfl⟩, by simp⟩

/-! ### Lutwak–Yang–Zhang slice representation -/

/-- **Scalar Maximization Identity**: for $p \in (1, \infty]$ and Hölder conjugate
$q \in [1, \infty)$ with `ENNReal.HolderConjugate p (ENNReal.ofReal q)` and any $a, b \ge 0$,
$\sup_{t \in [0, 1]} ((1 - t)^{1/q} a + t^{1/q} b)$ equals $\max(a, b)$ when $p = \infty$ and
$(a^p + b^p)^{1/p}$ when $p < \infty$. -/
theorem sSup_one_sub_rpow_mul_add_rpow_mul {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sSup ((fun t : ℝ ↦ (1 - t) ^ (1 / q) * a + t ^ (1 / q) * b) '' Icc (0 : ℝ) 1) =
      if p = ⊤ then max a b else (a ^ p.toReal + b ^ p.toReal) ^ (1 / p.toReal) := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, h0_mem⟩
  by_cases hpt : p = ⊤
  · subst hpt; simp only [↓reduceIte]
    have hq1 : q = 1 := by
      have h1 := congrArg ENNReal.toReal
        ((ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ (ENNReal.ofReal q)).mp rfl)
      rwa [ENNReal.toReal_ofReal (by linarith [(one_le_of_ennreal_holderConjugate hpq).2]),
        ENNReal.toReal_one] at h1
    subst hq1
    have hupper : ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) ^ (1 / (1 : ℝ)) * a + t ^ (1 / (1 : ℝ)) * b ≤ max a b := fun t ⟨ht0, ht1⟩ ↦ by
      rw [div_one, Real.rpow_one, Real.rpow_one]
      linarith [mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr ht1),
        mul_le_mul_of_nonneg_left (le_max_right a b) ht0]
    have hbdd : BddAbove ((fun t : ℝ ↦ (1 - t) ^ (1 / (1 : ℝ)) * a +
        t ^ (1 / (1 : ℝ)) * b) '' Icc (0 : ℝ) 1) :=
      ⟨max a b, fun _ ⟨t, ht, h⟩ ↦ h ▸ hupper t ht⟩
    refine le_antisymm (csSup_le (hIcc_ne.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ hupper t ht)
      (max_le (le_csSup hbdd ⟨0, h0_mem, by simp⟩) (le_csSup hbdd ⟨1, h1_mem, by simp⟩))
  · simp only [hpt, ↓reduceIte]
    have hconj := real_holderConjugate_of_ennreal hpq hpt
    have hp_pos : 0 < p.toReal := hconj.pos
    have hq_pos : 0 < q := hconj.symm.pos
    have hupper : ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) ^ (1 / q) * a + t ^ (1 / q) * b ≤
          (a ^ p.toReal + b ^ p.toReal) ^ (1 / p.toReal) := fun t ⟨ht0, ht1⟩ ↦ by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
        (f := ![a, b]) (g := ![(1 - t) ^ (1 / q), t ^ (1 / q)]) hconj
        (fun i _ ↦ by fin_cases i <;> assumption)
        (fun i _ ↦ by fin_cases i <;> exact Real.rpow_nonneg (by assumption) _)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hhol
      have hq_norm : (((1 - t) ^ (1 / q)) ^ q + (t ^ (1 / q)) ^ q) ^ (1 / q) = 1 := by
        rw [← Real.rpow_mul h1t, ← Real.rpow_mul ht0, one_div_mul_cancel hq_pos.ne',
          Real.rpow_one, Real.rpow_one, sub_add_cancel, Real.one_rpow]
      rw [hq_norm, mul_one] at hhol; linarith
    have hbdd : BddAbove ((fun t : ℝ ↦ (1 - t) ^ (1 / q) * a + t ^ (1 / q) * b) ''
        Icc (0 : ℝ) 1) :=
      ⟨(a ^ p.toReal + b ^ p.toReal) ^ (1 / p.toReal), by
        rintro _ ⟨t, ht, rfl⟩; exact hupper t ht⟩
    refine le_antisymm (csSup_le (hIcc_ne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hupper t ht)) ?_
    set S : ℝ := a ^ p.toReal + b ^ p.toReal
    have hS0 : 0 ≤ S := add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
    rcases hS0.eq_or_lt with hSeq | hSpos
    · have ha0 : a = 0 := by
        by_contra hane
        have := Real.rpow_pos_of_pos (lt_of_le_of_ne ha (Ne.symm hane)) p.toReal
        linarith [Real.rpow_nonneg hb p.toReal]
      have hb0 : b = 0 := by
        by_contra hbne
        have := Real.rpow_pos_of_pos (lt_of_le_of_ne hb (Ne.symm hbne)) p.toReal
        linarith [Real.rpow_nonneg ha p.toReal]
      rw [← hSeq, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
      exact le_csSup hbdd ⟨0, h0_mem, by simp [ha0, hb0]⟩
    · set t₀ : ℝ := b ^ p.toReal / S
      have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Real.rpow_nonneg hb _) hSpos.le,
          (div_le_one hSpos).mpr (le_add_of_nonneg_left (Real.rpow_nonneg ha _))⟩
      have h1t₀ : 1 - t₀ = a ^ p.toReal / S := by
        rw [one_sub_div hSpos.ne', show S - b ^ p.toReal = a ^ p.toReal by dsimp [S]; ring]
      have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ p.toReal / S) ^ (1 / q) * x =
          x ^ p.toReal / S ^ (1 / q) := fun x hx ↦ by
        rw [Real.div_rpow (Real.rpow_nonneg hx _) hSpos.le, div_mul_eq_mul_div]
        congr 1
        rcases hx.eq_or_lt with rfl | hx_pos
        · rw [mul_zero, Real.zero_rpow hp_pos.ne']
        · rw [← Real.rpow_mul hx_pos.le, mul_one_div, ← Real.rpow_add_one hx_pos.ne',
            hconj.div_conj_eq_sub_one, sub_add_cancel]
      refine le_csSup hbdd ⟨t₀, ht₀_mem, ?_⟩
      dsimp only
      rw [h1t₀, hpow a ha, hpow b hb, ← add_div, div_eq_iff (Real.rpow_pos_of_pos hSpos _).ne',
        ← Real.rpow_add hSpos, show 1 / p.toReal + 1 / q = 1 by
          simpa [one_div] using hconj.inv_add_inv_eq_one, Real.rpow_one]

/-- **Lutwak–Yang–Zhang Slice Representation**: in a real Hilbert space $E$, for $p \in (1, \infty]$
and Hölder conjugate $q \in [1, \infty)$ satisfying `ENNReal.HolderConjugate p (ENNReal.ofReal q)`,
and compact convex sets $K, L \subseteq E$ containing `0`,
$K +_p L = \bigcup_{t \in [0, 1]} ((1 - t)^{1/q} K + t^{1/q} L)$. -/
theorem lpMinkowskiSum_eq_biUnion [CompleteSpace E] {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q))
    {K L : Set E} (hKcpt : IsCompact K) (hKconv : Convex ℝ K) (h0K : (0 : E) ∈ K)
    (hLcpt : IsCompact L) (hLconv : Convex ℝ L) (h0L : (0 : E) ∈ L) :
    lpMinkowskiSum p K L =
      ⋃ t ∈ Icc (0 : ℝ) 1, ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • L) := by
  have ⟨_, hq1⟩ := one_le_of_ennreal_holderConjugate hpq
  have hq_pos : 0 < q := by linarith
  have hinv_nonneg : 0 ≤ 1 / q := by positivity
  have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  set U : Set E := ⋃ t ∈ Icc (0 : ℝ) 1, ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • L)
  have hU_cpt : IsCompact U := by
    have hU_img : U =
        (fun w : ℝ × E × E ↦ (1 - w.1) ^ (1 / q) • w.2.1 + w.1 ^ (1 / q) • w.2.2) ''
          (Icc (0 : ℝ) 1 ×ˢ (K ×ˢ L)) := by
      ext z; simp only [U, mem_iUnion, mem_add, mem_smul_set, mem_image, mem_prod, Prod.exists]
      constructor
      · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨t, x, y, ⟨ht, hx, hy⟩, rfl⟩
      · rintro ⟨t, x, y, ⟨ht, hx, hy⟩, rfl⟩
        exact ⟨t, ht, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [hU_img]
    refine (isCompact_Icc.prod (hKcpt.prod hLcpt)).image ?_
    exact (((continuous_const.sub continuous_fst).rpow_const fun _ ↦ Or.inr hinv_nonneg).smul
        (continuous_fst.comp continuous_snd)).add
      ((continuous_fst.rpow_const fun _ ↦ Or.inr hinv_nonneg).smul
        (continuous_snd.comp continuous_snd))
  have hU_ne : U.Nonempty := ⟨0, mem_biUnion (left_mem_Icc.mpr zero_le_one)
    ⟨0, ⟨0, h0K, smul_zero _⟩, 0, ⟨0, h0L, smul_zero _⟩, add_zero _⟩⟩
  have hU_conv : Convex ℝ U := by
    have hconc := Real.concaveOn_rpow hinv_nonneg (div_le_one_of_le₀ hq1 hq_pos.le)
    have hpart : ∀ {M : Set E}, Convex ℝ M → (0 : E) ∈ M →
        ∀ {s₁ s₂ a b : ℝ}, 0 ≤ s₁ → 0 ≤ s₂ → 0 ≤ a → 0 ≤ b → a + b = 1 →
        ∀ {x₁ x₂ : E}, x₁ ∈ M → x₂ ∈ M →
        (a * s₁ ^ (1 / q)) • x₁ + (b * s₂ ^ (1 / q)) • x₂ ∈
          (a * s₁ + b * s₂) ^ (1 / q) • M := by
      intro M hM h0M s₁ s₂ a b hs₁ hs₂ ha hb hab x₁ x₂ hx₁ hx₂
      have hs0 : 0 ≤ a * s₁ + b * s₂ := add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂)
      have hle : a * s₁ ^ (1 / q) + b * s₂ ^ (1 / q) ≤ (a * s₁ + b * s₂) ^ (1 / q) := by
        simpa [smul_eq_mul] using hconc.2 hs₁ hs₂ ha hb hab
      rcases hs0.eq_or_lt with h0s | hpos
      · have hrhs0 : (a * s₁ + b * s₂) ^ (1 / q) = 0 := by
          rw [← h0s, Real.zero_rpow (one_div_ne_zero hq_pos.ne')]
        have h10 : a * s₁ ^ (1 / q) = 0 := by
          linarith [mul_nonneg ha (Real.rpow_nonneg hs₁ (1 / q)),
            mul_nonneg hb (Real.rpow_nonneg hs₂ (1 / q))]
        have h20 : b * s₂ ^ (1 / q) = 0 := by
          linarith [mul_nonneg ha (Real.rpow_nonneg hs₁ (1 / q)),
            mul_nonneg hb (Real.rpow_nonneg hs₂ (1 / q))]
        exact ⟨0, h0M, by dsimp only; rw [smul_zero, h10, h20, zero_smul, zero_smul, add_zero]⟩
      · set c : ℝ := (a * s₁ + b * s₂) ^ (1 / q)
        have hc_pos : 0 < c := Real.rpow_pos_of_pos hpos _
        refine ⟨(a * s₁ ^ (1 / q) / c) • x₁ + (b * s₂ ^ (1 / q) / c) • x₂,
          add_smul_mem_of_zero_mem hM h0M hx₁ hx₂
            (div_nonneg (mul_nonneg ha (Real.rpow_nonneg hs₁ _)) hc_pos.le)
            (div_nonneg (mul_nonneg hb (Real.rpow_nonneg hs₂ _)) hc_pos.le)
            (by rw [← add_div, div_le_one hc_pos]; exact hle), ?_⟩
        dsimp only
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc_pos.ne',
          mul_div_cancel₀ _ hc_pos.ne']
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [U, mem_iUnion, mem_add, mem_smul_set] at hz₁ hz₂ ⊢
    obtain ⟨t₁, ⟨ht₁0, ht₁1⟩, _, ⟨x₁, hx₁, rfl⟩, _, ⟨y₁, hy₁, rfl⟩, rfl⟩ := hz₁
    obtain ⟨t₂, ⟨ht₂0, ht₂1⟩, _, ⟨x₂, hx₂, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩ := hz₂
    set t : ℝ := a * t₁ + b * t₂
    have h1t : 1 - t = a * (1 - t₁) + b * (1 - t₂) := by
      calc 1 - t = (a + b) - (a * t₁ + b * t₂) := by rw [hab]
        _ = a * (1 - t₁) + b * (1 - t₂) := by ring
    obtain ⟨x, hx, hxeq⟩ := hpart hKconv h0K (sub_nonneg.mpr ht₁1) (sub_nonneg.mpr ht₂1)
      ha hb hab hx₁ hx₂
    obtain ⟨y, hy, hyeq⟩ := hpart hLconv h0L ht₁0 ht₂0 ha hb hab hy₁ hy₂
    dsimp only at hxeq hyeq
    refine ⟨t, ⟨by nlinarith, by nlinarith⟩, (1 - t) ^ (1 / q) • x, ⟨x, hx, rfl⟩,
      t ^ (1 / q) • y, ⟨y, hy, rfl⟩, ?_⟩
    rw [h1t, hxeq, hyeq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    abel
  have hU_sup : ∀ u : E, supportFun U u = lpSupportFun p K L u := fun u ↦ by
    have hK0 := supportFun_nonneg_of_zero_mem hKcpt.isBounded h0K u
    have hL0 := supportFun_nonneg_of_zero_mem hLcpt.isBounded h0L u
    rw [lpSupportFun_def, ← sSup_one_sub_rpow_mul_add_rpow_mul hpq hK0 hL0]
    have hslice : ∀ t ∈ Icc (0 : ℝ) 1,
        supportFun ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • L) u =
          (1 - t) ^ (1 / q) * supportFun K u + t ^ (1 / q) * supportFun L u := fun t ⟨ht0, ht1⟩ ↦ by
      have hneK : ((1 - t) ^ (1 / q) • K).Nonempty := ⟨0, 0, h0K, smul_zero _⟩
      have hneL : (t ^ (1 / q) • L).Nonempty := ⟨0, 0, h0L, smul_zero _⟩
      rw [supportFun_add hneK (hKcpt.smul _).isBounded hneL (hLcpt.smul _).isBounded,
        supportFun_smul_set_of_nonneg ⟨0, h0K⟩ hKcpt.isBounded
          (Real.rpow_nonneg (sub_nonneg.mpr ht1) _),
        supportFun_smul_set_of_nonneg ⟨0, h0L⟩ hLcpt.isBounded (Real.rpow_nonneg ht0 _)]
    have hle_U : ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) ^ (1 / q) * supportFun K u + t ^ (1 / q) * supportFun L u ≤ supportFun U u :=
      fun t ht ↦ by
        rw [← hslice t ht]
        have hneS : ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • L).Nonempty :=
          ⟨0, 0, ⟨0, h0K, smul_zero _⟩, 0, ⟨0, h0L, smul_zero _⟩, add_zero _⟩
        exact supportFun_mono hneS hU_cpt.isBounded
          (subset_biUnion_of_mem (u := fun s : ℝ ↦ (1 - s) ^ (1 / q) • K + s ^ (1 / q) • L) ht) u
    have hbdd_t : BddAbove ((fun t : ℝ ↦ (1 - t) ^ (1 / q) * supportFun K u +
        t ^ (1 / q) * supportFun L u) '' Icc (0 : ℝ) 1) :=
      ⟨supportFun U u, by rintro _ ⟨t, ht, rfl⟩; exact hle_U t ht⟩
    refine le_antisymm ((supportFun_le_iff hU_ne hU_cpt.isBounded).mpr fun z hz ↦ ?_)
      (csSup_le (hIcc_ne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hle_U t ht))
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
    calc ⟪z, u⟫ ≤ supportFun ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • L) u :=
          inner_le_supportFun ((hKcpt.smul _).isBounded.add (hLcpt.smul _).isBounded) hzt u
      _ = (1 - t) ^ (1 / q) * supportFun K u + t ^ (1 / q) * supportFun L u := hslice t ht
      _ ≤ _ := le_csSup hbdd_t ⟨t, ht, rfl⟩
  ext z
  rw [mem_lpMinkowskiSum_iff,
    mem_iff_forall_inner_le_supportFun hU_cpt.isClosed hU_conv hU_ne hU_cpt.isBounded]
  exact forall_congr' fun u ↦ by rw [hU_sup u]

/-- Pointwise Lutwak–Yang–Zhang membership characterization of $K +_p L$ for $p \in (1, \infty]$
and Hölder conjugate $q \in [1, \infty)$. -/
theorem mem_lpMinkowskiSum_iff_exists [CompleteSpace E] {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q))
    {K L : Set E} (hKcpt : IsCompact K) (hKconv : Convex ℝ K) (h0K : (0 : E) ∈ K)
    (hLcpt : IsCompact L) (hLconv : Convex ℝ L) (h0L : (0 : E) ∈ L) {z : E} :
    z ∈ lpMinkowskiSum p K L ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ K, ∃ y ∈ L,
        (1 - t) ^ (1 / q) • x + t ^ (1 / q) • y = z := by
  rw [lpMinkowskiSum_eq_biUnion hpq hKcpt hKconv h0K hLcpt hLconv h0L]
  simp only [mem_iUnion, mem_add, mem_smul_set]
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨t, ht, x, hx, y, hy, rfl⟩
  · rintro ⟨t, ht, x, hx, y, hy, rfl⟩
    exact ⟨t, ht, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

end LpMinkowski

end Convex

/-! ### Bundled `ConvexBody.lpMinkowskiSum` -/

namespace ConvexBody

section LpMinkowskiBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Firey–Lutwak $L_p$-Minkowski sum $K +_p L$ of two convex bodies containing `0`, bundled
as a `ConvexBody E`. -/
noncomputable def lpMinkowskiSum {p : ℝ≥0∞} (hp : 1 ≤ p)
    (K L : ConvexBody E) (h0K : (0 : E) ∈ K) (h0L : (0 : E) ∈ L) : ConvexBody E where
  carrier := Convex.lpMinkowskiSum p (K : Set E) (L : Set E)
  convex' := Convex.convex_lpMinkowskiSum p (K : Set E) (L : Set E)
  isCompact' :=
    Convex.isCompact_lpMinkowskiSum hp K.isCompact.isBounded h0K L.isCompact.isBounded h0L
  nonempty' :=
    ⟨0, Convex.zero_mem_lpMinkowskiSum K.isCompact.isBounded h0K L.isCompact.isBounded h0L⟩

/-- Definitional unfolding of `ConvexBody.lpMinkowskiSum`. -/
theorem lpMinkowskiSum_def {p : ℝ≥0∞} (hp : 1 ≤ p)
    (K L : ConvexBody E) (h0K : (0 : E) ∈ K) (h0L : (0 : E) ∈ L) :
    lpMinkowskiSum hp K L h0K h0L =
      ⟨Convex.lpMinkowskiSum p (K : Set E) (L : Set E),
        Convex.convex_lpMinkowskiSum p (K : Set E) (L : Set E),
        Convex.isCompact_lpMinkowskiSum hp K.isCompact.isBounded h0K L.isCompact.isBounded h0L,
        ⟨0, Convex.zero_mem_lpMinkowskiSum K.isCompact.isBounded h0K L.isCompact.isBounded h0L⟩⟩ :=
  (rfl)

/-- The underlying set of `ConvexBody.lpMinkowskiSum` is `Convex.lpMinkowskiSum`. -/
@[simp, norm_cast, grind =]
theorem coe_lpMinkowskiSum {p : ℝ≥0∞} (hp : 1 ≤ p)
    (K L : ConvexBody E) (h0K : (0 : E) ∈ K) (h0L : (0 : E) ∈ L) :
    (lpMinkowskiSum hp K L h0K h0L : Set E) = Convex.lpMinkowskiSum p (K : Set E) (L : Set E) :=
  (rfl)

/-- Membership criterion for `ConvexBody.lpMinkowskiSum`. -/
@[simp, grind =]
theorem mem_lpMinkowskiSum_iff {p : ℝ≥0∞} (hp : 1 ≤ p)
    {K L : ConvexBody E} {h0K : (0 : E) ∈ K} {h0L : (0 : E) ∈ L} {x : E} :
    x ∈ lpMinkowskiSum hp K L h0K h0L ↔
      ∀ u : E, ⟪x, u⟫ ≤ Convex.lpSupportFun p (K : Set E) (L : Set E) u :=
  Iff.rfl

/-- The inner support function of `ConvexBody.lpMinkowskiSum` equals `Convex.lpSupportFun`. -/
@[simp, grind =]
theorem innerSupportFun_lpMinkowskiSum {p : ℝ≥0∞} (hp : 1 ≤ p)
    (K L : ConvexBody E) (h0K : (0 : E) ∈ K) (h0L : (0 : E) ∈ L) (u : E) :
    (lpMinkowskiSum hp K L h0K h0L).innerSupportFun u =
      Convex.lpSupportFun p (K : Set E) (L : Set E) u := by
  rw [← Convex.supportFun_eq_innerSupportFun, coe_lpMinkowskiSum]
  exact Convex.supportFun_lpMinkowskiSum hp K.isCompact.isBounded h0K L.isCompact.isBounded h0L u

/-- At $p = 1$, `ConvexBody.lpMinkowskiSum` coincides with classical Minkowski addition `K + L`. -/
theorem lpMinkowskiSum_one (K L : ConvexBody E) (h0K : (0 : E) ∈ K) (h0L : (0 : E) ∈ L) :
    lpMinkowskiSum (le_refl (1 : ℝ≥0∞)) K L h0K h0L = K + L :=
  ConvexBody.ext (Convex.lpMinkowskiSum_one K.isCompact K.convex K.nonempty
    L.isCompact L.convex L.nonempty)

/-- At $p = \infty$, `ConvexBody.lpMinkowskiSum` coincides with `K.convexJoin L`. -/
theorem lpMinkowskiSum_top (K L : ConvexBody E) (h0K : (0 : E) ∈ K) (h0L : (0 : E) ∈ L) :
    lpMinkowskiSum le_top K L h0K h0L = K.convexJoin L := by
  apply ConvexBody.ext
  rw [coe_lpMinkowskiSum, ConvexBody.coe_convexJoin]
  exact Convex.lpMinkowskiSum_top K.isCompact K.nonempty L.isCompact L.nonempty

end LpMinkowskiBody

end ConvexBody

/-! ### Closed-ball identities and nontriviality / sharpness witnesses -/

namespace Convex

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function of $\overline{B}(0, r)$ ($r \ge 0$) is $r \|u\|$. -/
theorem supportFun_closedBall {r : ℝ} (hr : 0 ≤ r) (u : E) :
    supportFun (Metric.closedBall (0 : E) r) u = r * ‖u‖ := by
  have hne : (Metric.closedBall (0 : E) r).Nonempty := Metric.nonempty_closedBall.mpr hr
  have hbdd : IsBounded (Metric.closedBall (0 : E) r) := Metric.isBounded_closedBall
  refine le_antisymm ((supportFun_le_iff hne hbdd).mpr fun x hx ↦ (le_abs_self _).trans
    ((abs_real_inner_le_norm x u).trans
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (norm_nonneg u)))) ?_
  by_cases hu : u = 0
  · simp [hu, hne]
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hx : (r / ‖u‖) • u ∈ Metric.closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr hupos.le),
        div_mul_cancel₀ _ hupos.ne']
    have hval : ⟪(r / ‖u‖) • u, u⟫ = r * ‖u‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm]; field_simp [hupos.ne']
    exact hval ▸ inner_le_supportFun hbdd hx u

private lemma mem_closedBall_zero_iff_forall_inner_le {R : ℝ} (hR : 0 ≤ R) {x : E} :
    x ∈ Metric.closedBall (0 : E) R ↔ ∀ u : E, ⟪x, u⟫ ≤ R * ‖u‖ := by
  rw [mem_closedBall_zero_iff]
  refine ⟨fun hx u ↦ (le_abs_self _).trans ((abs_real_inner_le_norm x u).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg u))), fun hle ↦ ?_⟩
  simpa [max_eq_left hR] using norm_le_of_inner_self_le (hle x)

/-- For finite $p \in [1, \infty)$ and $r \ge 0$,
$\overline{B}(0, r) +_p \overline{B}(0, r) = \overline{B}(0, 2^{1/p} r)$. -/
theorem lpMinkowskiSum_closedBall_self_of_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {r : ℝ} (hr : 0 ≤ r) :
    lpMinkowskiSum p (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r) =
      Metric.closedBall (0 : E) ((2 : ℝ) ^ (1 / p.toReal) * r) := by
  have hp_pos : 0 < p.toReal := by linarith [one_le_toReal_of_one_le hp hpt]
  ext x
  rw [mem_lpMinkowskiSum_iff,
    mem_closedBall_zero_iff_forall_inner_le (mul_nonneg (by positivity) hr)]
  exact forall_congr' fun u ↦ by
    rw [lpSupportFun_of_ne_top hpt, supportFun_closedBall hr, ← two_mul,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (mul_nonneg hr (norm_nonneg u)) _),
      ← Real.rpow_mul (mul_nonneg hr (norm_nonneg u)), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one, mul_assoc]

/-- At $p = \infty$, $\overline{B}(0, r) +_\infty \overline{B}(0, r) = \overline{B}(0, r)$. -/
theorem lpMinkowskiSum_closedBall_self_top {r : ℝ} (hr : 0 ≤ r) :
    lpMinkowskiSum ⊤ (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r) =
      Metric.closedBall (0 : E) r := by
  ext x
  rw [mem_lpMinkowskiSum_iff, mem_closedBall_zero_iff_forall_inner_le hr]
  exact forall_congr' fun u ↦ by rw [lpSupportFun_top, supportFun_closedBall hr, max_self]

/-- Strict separation witnesses on `EuclideanSpace ℝ (Fin 2)`: for $B = \overline{B}(0, 1)$,
$B +_\infty B \subsetneq B +_2 B \subsetneq B +_1 B$, witnessed by $\sqrt{2} e_0$ and $2 e_0$. -/
theorem lpMinkowskiSum_unitBall_strict_chain_euclideanFinTwo :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    lpMinkowskiSum ⊤ B B ⊂ lpMinkowskiSum 2 B B ∧
      lpMinkowskiSum 2 B B ⊂ lpMinkowskiSum 1 B B ∧
      Real.sqrt 2 • e₀ ∈ lpMinkowskiSum 2 B B ∧
      Real.sqrt 2 • e₀ ∉ lpMinkowskiSum ⊤ B B ∧
      (2 : ℝ) • e₀ ∈ lpMinkowskiSum 1 B B ∧
      (2 : ℝ) • e₀ ∉ lpMinkowskiSum 2 B B := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have htop : lpMinkowskiSum ⊤ B B = Metric.closedBall 0 1 :=
    lpMinkowskiSum_closedBall_self_top zero_le_one
  have htwo : lpMinkowskiSum 2 B B = Metric.closedBall 0 (Real.sqrt 2) := by
    simpa [Real.sqrt_eq_rpow] using lpMinkowskiSum_closedBall_self_of_ne_top
      (E := EuclideanSpace ℝ (Fin 2)) (p := 2) (by norm_num) (by norm_num) zero_le_one
  have hone : lpMinkowskiSum 1 B B = Metric.closedBall 0 2 := by
    simpa using lpMinkowskiSum_closedBall_self_of_ne_top
      (E := EuclideanSpace ℝ (Fin 2)) (p := 1) le_rfl ENNReal.one_ne_top zero_le_one
  have hgt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hlt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : Real.sqrt 2 • e₀ ∈ lpMinkowskiSum 2 B B := by
    rw [htwo, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      he₀, mul_one]
  have h2 : Real.sqrt 2 • e₀ ∉ lpMinkowskiSum ⊤ B B := by
    rw [htop, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      he₀, mul_one]; linarith
  have h3 : (2 : ℝ) • e₀ ∈ lpMinkowskiSum 1 B B := by
    rw [hone, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      he₀, mul_one]
  have h4 : (2 : ℝ) • e₀ ∉ lpMinkowskiSum 2 B B := by
    rw [htwo, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      he₀, mul_one]; linarith
  exact ⟨ssubset_iff_subset_ne.mpr
      ⟨by rw [htop, htwo]; exact Metric.closedBall_subset_closedBall hgt.le,
        fun h ↦ h2 (h ▸ h1)⟩,
    ssubset_iff_subset_ne.mpr
      ⟨by rw [htwo, hone]; exact Metric.closedBall_subset_closedBall hlt.le,
        fun h ↦ h4 (h ▸ h3)⟩, h1, h2, h3, h4⟩

/-- Positive Lutwak–Yang–Zhang slice witness on `EuclideanSpace ℝ (Fin 2)` for $p = q = 2$. -/
theorem lyz_slice_unitBall_two_euclideanFinTwo :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    lpMinkowskiSum 2 B B =
      ⋃ t ∈ Icc (0 : ℝ) 1, ((1 - t) ^ (1 / (2 : ℝ)) • B + t ^ (1 / (2 : ℝ)) • B) := by
  have hpq : ENNReal.HolderConjugate 2 (ENNReal.ofReal 2) := by
    rw [ENNReal.ofReal_ofNat]; infer_instance
  exact lpMinkowskiSum_eq_biUnion hpq (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (Metric.mem_closedBall_self zero_le_one) (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (Metric.mem_closedBall_self zero_le_one)

/-- Sharpness witness for $0 \in K$: on `EuclideanSpace ℝ (Fin 2)`, $\{e_0\}$ does not contain `0`
and has strictly negative support function $h_{\{e_0\}}(-e_0) = -1 < 0$. -/
theorem exists_supportFun_neg_of_zero_notMem_euclideanFinTwo :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ ({e₀} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      supportFun ({e₀} : Set (EuclideanSpace ℝ (Fin 2))) (-e₀) < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀
  refine ⟨fun h ↦ hne (mem_singleton_iff.mp h).symm, ?_⟩
  rw [supportFun_def, image_singleton, csSup_singleton, inner_neg_right,
    real_inner_self_eq_norm_sq, he₀]
  norm_num

end Witnesses

end Convex
