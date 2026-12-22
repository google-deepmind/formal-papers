module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Analysis.ODE.Frobenius
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas

import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Simultaneous Straightening of Commuting Local Frames

Simultaneous local coordinate straightening for pairwise commuting operator fields and local
vector-field frames on finite-dimensional real normed spaces and boundaryless manifolds (Lee,
*Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.46), bridging `TauCeti`'s local Frobenius
theorem (`TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt`), `C^m` inverse
function theorem (`TauCeti.ContDiffOn.exists_openPartialHomeomorph`), and manifold Lie bracket
calculus:

1. **Frobenius integrability and flat simultaneous straightening on normed spaces**: for a
   state-dependent operator field `V : E → (W →L[ℝ] E)`, the Frobenius integrability condition
   `TauCeti.IsFrobeniusIntegrableAt` for `(w, y) ↦ V y` at a differentiable point `y` is equivalent
   to symmetry of directional derivatives `(u, v) ↦ fderiv ℝ (fun z ↦ V z v) y (V y u)` and to
   vanishing of all model-space Lie brackets `[z ↦ V z u, z ↦ V z v] y = 0`. When `W` and `E` are
   finite-dimensional, `V` is `C^m` (`1 ≤ m`) near `a`, and `V a` is invertible, local Frobenius
   integration followed by `C^m` local inversion yields a centered `C^m` `OpenPartialHomeomorph`
   `φ : OpenPartialHomeomorph E W` sending `V y u` to `u` everywhere on `φ.source`. Specializing to
   an indexed basis `b : Basis ι ℝ E` straightens any linearly independent commuting `C^m` frame to
   `b`, with dual coordinate directional derivatives `fderiv ℝ (w_coord i) y (v j y) = δ_{ij}`, and
   conversely any `C^2` straightening coordinate chart forces `[v i, v j] = 0` on its source.
2. **Manifold commuting-frame straightening**: pulling a linearly independent commuting `C^m` local
   frame `v : ι → (y : M) → TangentSpace I y` (`1 ≤ m`, `(m : ℕ∞ω) + 1 ≤ n`) on a boundaryless
   `C^n` manifold `M` back along `extChartAt I x`, straightening on `E`, and conjugating back into
   `IsManifold.maximalAtlas I m M` produces a centered chart `e` in which
   `mfderiv I 𝓘(ℝ, E) (I ∘ e) y (v i y) = b i` and `v i` agrees on `e.source` with the coordinate
   pullback of `b i`, together with the `C^2` converse and `C^∞` `ContMDiffSection` equivalence.
3. **Planar examples and sharpness on `EuclideanSpace ℝ (Fin 2)`**: the non-constant
   radial-rotational frame `v₀(x) = !₂[x 0, x 1]`, `v₁(x) = !₂[-x 1, x 0]` commutes everywhere and
   straightens near `!₂[1, 0]`, whereas the exponential shear frame `v₀(x) = !₂[1, 0]`,
   `v₁(x) = !₂[0, Real.exp (x 0)]` agrees with the standard basis at `0` yet has nonzero Lie
   bracket `[v₀, v₁](0) = !₂[0, 1] ≠ 0`, obstructing any `C^2` simultaneous straightening chart.

## Main declarations

* `Manifold.isFrobeniusIntegrableAt_snd_iff`,
  `Manifold.isFrobeniusIntegrableAt_snd_iff_mlieBracket_eq_zero`.
* `Manifold.mlieBracket_eq_zero_of_openPartialHomeomorph_fderiv_eq_const`,
  `Manifold.mlieBracket_eq_zero_of_openPartialHomeomorph_contDiffOn`.
* `Manifold.exists_openPartialHomeomorph_fderiv_eq_of_commuting`,
  `Manifold.exists_openPartialHomeomorph_fderiv_eq_of_mlieBracket_eq_zero`.
* `Manifold.exists_openPartialHomeomorph_fderiv_basis_of_mlieBracket_eq_zero`,
  `Manifold.contDiffOn_coord_and_fderiv_eq_ite_of_fderiv_eq_basis`,
  `Manifold.exists_openPartialHomeomorph_fderiv_basis_iff_mlieBracket_eq_zero`.
* `Manifold.mlieBracket_eq_zero_of_chart_mfderiv_eq_const`,
  `Manifold.exists_chart_mfderiv_eq_basis_of_mlieBracket_eq_zero`,
  `Manifold.exists_chart_mfderiv_eq_basis_iff_mlieBracket_eq_zero`,
  `Manifold.exists_smooth_chart_mfderiv_eq_basis_of_mlieBracket_eq_zero`,
  `Manifold.exists_smooth_chart_mfderiv_eq_basis_iff_mlieBracket_eq_zero`.
* `Manifold.planarPolarFrame`, `Manifold.exists_openPartialHomeomorph_planarPolarFrame`,
  `Manifold.planarExpShearFrame`, `Manifold.not_exists_openPartialHomeomorph_planarExpShearFrame`.

## References

* Sara Perletti, Ian A.B. Strachan, *Regular F -manifolds with eventual identities*,
  arXiv:2407.06368 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Manifold Module Set TauCeti Topology VectorField
open scoped ContDiff Manifold

namespace Manifold

/-! ### 1. Frobenius Integrability and Flat Simultaneous Straightening on Normed Spaces -/

section FrobeniusSnd

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mlieBracket_model_eq_zero_iff (V₁ V₂ : E → E) (y : E) :
    mlieBracket 𝓘(ℝ, E) V₁ V₂ y = 0 ↔ fderiv ℝ V₂ y (V₁ y) = fderiv ℝ V₁ y (V₂ y) := by
  rw [congrFun (mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := E) (V := V₁) (W := V₂)) y]
  change fderiv ℝ V₂ y (V₁ y) - fderiv ℝ V₁ y (V₂ y) = (0 : E) ↔ _
  exact sub_eq_zero

private lemma fderiv_clm_eval_apply {V : E → W →L[ℝ] E} {y : E}
    (hV : DifferentiableAt ℝ V y) (d : E) (v : W) :
    fderiv ℝ (fun z ↦ V z v) y d = fderiv ℝ V y d v := by
  have hd : HasFDerivAt (fun z ↦ V z v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ V y)) y :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp y hV.hasFDerivAt
  rw [hd.fderiv]
  rfl

private lemma fderiv_commuting_of_basis {ι : Type*} [Finite ι] (bW : Basis ι ℝ W)
    {V : E → W →L[ℝ] E} {y : E} (hVy : DifferentiableAt ℝ V y)
    (hbij : ∀ i j : ι,
      fderiv ℝ (fun z ↦ V z (bW j)) y (V y (bW i)) =
        fderiv ℝ (fun z ↦ V z (bW i)) y (V y (bW j)))
    (u v : W) :
    fderiv ℝ (fun z ↦ V z v) y (V y u) = fderiv ℝ (fun z ↦ V z u) y (V y v) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [fderiv_clm_eval_apply hVy (V y u) v, fderiv_clm_eval_apply hVy (V y v) u]
  conv_lhs => rw [← bW.sum_repr u, ← bW.sum_repr v]
  conv_rhs => rw [← bW.sum_repr u, ← bW.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij := hbij i j
  rw [fderiv_clm_eval_apply hVy (V y (bW i)) (bW j),
    fderiv_clm_eval_apply hVy (V y (bW j)) (bW i)] at hij
  rw [mul_comm, hij]

/-- For a total differential operator field `(w, y) ↦ V y` independent of `w : W`, Frobenius
integrability at `(w, y)` (when `V` is differentiable at `y`) is equivalent to symmetry of the
directional derivatives `(u, v) ↦ fderiv ℝ (fun z ↦ V z v) y (V y u)`. -/
theorem isFrobeniusIntegrableAt_snd_iff {V : E → W →L[ℝ] E} {y : E}
    (hV : DifferentiableAt ℝ V y) (w : W) :
    IsFrobeniusIntegrableAt (fun p : W × E ↦ V p.2) (w, y) ↔
      ∀ u v : W, fderiv ℝ (fun z ↦ V z v) y (V y u) = fderiv ℝ (fun z ↦ V z u) y (V y v) := by
  rw [isFrobeniusIntegrableAt_iff]
  have hf : HasFDerivAt (fun p : W × E ↦ V p.2)
      ((fderiv ℝ V y).comp (ContinuousLinearMap.snd ℝ W E)) (w, y) :=
    hV.hasFDerivAt.comp (w, y) hasFDerivAt_snd
  refine forall₂_congr fun u v ↦ ?_
  rw [hf.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change fderiv ℝ V y (V y u) v = fderiv ℝ V y (V y v) u ↔ _
  rw [fderiv_clm_eval_apply hV (V y u) v, fderiv_clm_eval_apply hV (V y v) u]

/-- For a total differential operator field `(w, y) ↦ V y` independent of `w : W`, Frobenius
integrability at `(w, y)` (when `V` is differentiable at `y`) is equivalent to vanishing of all
model-space Lie brackets `mlieBracket 𝓘(ℝ, E) (fun z ↦ V z u) (fun z ↦ V z v) y = 0`. -/
theorem isFrobeniusIntegrableAt_snd_iff_mlieBracket_eq_zero {V : E → W →L[ℝ] E} {y : E}
    (hV : DifferentiableAt ℝ V y) (w : W) :
    IsFrobeniusIntegrableAt (fun p : W × E ↦ V p.2) (w, y) ↔
      ∀ u v : W, mlieBracket 𝓘(ℝ, E) (fun z ↦ V z u) (fun z ↦ V z v) y = 0 := by
  rw [isFrobeniusIntegrableAt_snd_iff hV w]
  exact forall₂_congr fun u v ↦
    (mlieBracket_model_eq_zero_iff (fun z ↦ V z u) (fun z ↦ V z v) y).symm

end FrobeniusSnd

section FlatConverse

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Converse to flat simultaneous straightening.** If `φ : OpenPartialHomeomorph E W` is `C^m` on
its source with `2 ≤ m` and has invertible derivative on `φ.source`, and if `dφ` carries two vector
fields `V₁, V₂ : E → E` to constant vectors `u₁, u₂ : W` on `φ.source`, then `V₁` and `V₂` commute
at every point of `φ.source`. -/
theorem mlieBracket_eq_zero_of_openPartialHomeomorph_fderiv_eq_const {m : ℕ∞ω} (hm : 2 ≤ m)
    {φ : OpenPartialHomeomorph E W} (hφ : ContDiffOn ℝ m φ φ.source)
    (hinv : ∀ y ∈ φ.source, (fderiv ℝ φ y).IsInvertible) {V₁ V₂ : E → E} {u₁ u₂ : W}
    (hV₁ : ∀ y ∈ φ.source, fderiv ℝ φ y (V₁ y) = u₁)
    (hV₂ : ∀ y ∈ φ.source, fderiv ℝ φ y (V₂ y) = u₂) {y : E} (hy : y ∈ φ.source) :
    mlieBracket 𝓘(ℝ, E) V₁ V₂ y = 0 := by
  have heq₁ : V₁ =ᶠ[𝓝 y] pullback ℝ φ (fun _ ↦ u₁) := by
    filter_upwards [φ.open_source.mem_nhds hy] with z hz
    obtain ⟨L, hL⟩ := hinv z hz
    rw [pullback_eq_of_fderiv_eq hL]
    exact L.eq_symm_apply.2 ((congrFun (congrArg DFunLike.coe hL) (V₁ z)).trans (hV₁ z hz))
  have heq₂ : V₂ =ᶠ[𝓝 y] pullback ℝ φ (fun _ ↦ u₂) := by
    filter_upwards [φ.open_source.mem_nhds hy] with z hz
    obtain ⟨L, hL⟩ := hinv z hz
    rw [pullback_eq_of_fderiv_eq hL]
    exact L.eq_symm_apply.2 ((congrFun (congrArg DFunLike.coe hL) (V₂ z)).trans (hV₂ z hz))
  have hφAt : ContDiffAt ℝ 2 φ y := (hφ.of_le hm).contDiffAt (φ.open_source.mem_nhds hy)
  have hpull := pullback_lieBracket (𝕜 := ℝ) (n := 2) (by simp) hφAt
    (differentiableAt_const u₁) (differentiableAt_const u₂)
  have hconst : lieBracket ℝ (fun _ : W ↦ u₁) (fun _ : W ↦ u₂) = 0 := by
    ext w
    simp [lieBracket_eq]
  have hp0 : pullback ℝ φ (0 : W → W) y = 0 := by simp [pullback]
  rw [hconst, hp0] at hpull
  rw [congrFun (mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := E) (V := V₁) (W := V₂)) y]
  change lieBracket ℝ V₁ V₂ y = (0 : E)
  rw [heq₁.lieBracket_vectorField_eq heq₂]
  exact hpull.symm

/-- Variant of `mlieBracket_eq_zero_of_openPartialHomeomorph_fderiv_eq_const` deriving derivative
invertibility on `φ.source` from `C^m` regularity of `φ.symm` on `φ.target` (`2 ≤ m`). -/
theorem mlieBracket_eq_zero_of_openPartialHomeomorph_contDiffOn {m : ℕ∞ω} (hm : 2 ≤ m)
    {φ : OpenPartialHomeomorph E W} (hφ : ContDiffOn ℝ m φ φ.source)
    (hφs : ContDiffOn ℝ m φ.symm φ.target) {V₁ V₂ : E → E} {u₁ u₂ : W}
    (hV₁ : ∀ y ∈ φ.source, fderiv ℝ φ y (V₁ y) = u₁)
    (hV₂ : ∀ y ∈ φ.source, fderiv ℝ φ y (V₂ y) = u₂) {y : E} (hy : y ∈ φ.source) :
    mlieBracket 𝓘(ℝ, E) V₁ V₂ y = 0 := by
  have hm0 : m ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℕ∞ω) < 2) hm).ne'
  refine mlieBracket_eq_zero_of_openPartialHomeomorph_fderiv_eq_const hm hφ (fun z hz ↦ ?_)
    hV₁ hV₂ hy
  have hd₁ : DifferentiableAt ℝ φ z :=
    (hφ.contDiffAt (φ.open_source.mem_nhds hz)).differentiableAt hm0
  have hd₂ : DifferentiableAt ℝ φ.symm (φ z) :=
    (hφs.contDiffAt (φ.open_target.mem_nhds (φ.map_source hz))).differentiableAt hm0
  have h_left : φ.symm ∘ φ =ᶠ[𝓝 z] id :=
    eventually_of_mem (φ.open_source.mem_nhds hz) fun x hx ↦ φ.left_inv hx
  have h_right : φ ∘ φ.symm =ᶠ[𝓝 (φ z)] id :=
    eventually_of_mem (φ.open_target.mem_nhds (φ.map_source hz)) fun w hw ↦ φ.right_inv hw
  have hc₁ : (fderiv ℝ φ.symm (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ E :=
    ((hd₂.hasFDerivAt.comp z hd₁.hasFDerivAt).congr_of_eventuallyEq h_left.symm).unique
      (hasFDerivAt_id z)
  have hc₂ : (fderiv ℝ φ z).comp (fderiv ℝ φ.symm (φ z)) = ContinuousLinearMap.id ℝ W := by
    have hd₁' : HasFDerivAt φ (fderiv ℝ φ z) (φ.symm (φ z)) := by
      rw [φ.left_inv hz]
      exact hd₁.hasFDerivAt
    exact ((hd₁'.comp (φ z) hd₂.hasFDerivAt).congr_of_eventuallyEq h_right.symm).unique
      (hasFDerivAt_id (φ z))
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap (fderiv ℝ φ z) (fderiv ℝ φ.symm (φ z))
    hc₂ hc₁, rfl⟩

end FlatConverse

section FlatOperatorStraightening

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise-to-uniform neighborhood upgrade for commuting operator fields on finite-dimensional
spaces: since `fderiv ℝ (fun z ↦ V z v) y (V y u)` is bilinear in `(u, v)` wherever `V` is
differentiable, vanishing of all directional-derivative commutators eventually in `𝓝 a` for each
pair `(u, v)` implies simultaneous vanishing on a single neighborhood of `a`. -/
private lemma eventually_forall_commuting_of_forall_eventually {V : E → W →L[ℝ] E} {s : Set E}
    {a : E} (hV : DifferentiableOn ℝ V (interior s)) (hs : s ∈ 𝓝 a)
    (hcomm : ∀ u v : W, ∀ᶠ y in 𝓝 a,
      fderiv ℝ (fun z ↦ V z v) y (V y u) = fderiv ℝ (fun z ↦ V z u) y (V y v)) :
    ∀ᶠ y in 𝓝 a, ∀ u v : W,
      fderiv ℝ (fun z ↦ V z v) y (V y u) = fderiv ℝ (fun z ↦ V z u) y (V y v) := by
  let bW := Module.finBasis ℝ W
  have hbasis : ∀ᶠ y in 𝓝 a, ∀ i j : Fin (Module.finrank ℝ W),
      fderiv ℝ (fun z ↦ V z (bW j)) y (V y (bW i)) =
        fderiv ℝ (fun z ↦ V z (bW i)) y (V y (bW j)) :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ hcomm (bW i) (bW j)
  filter_upwards [interior_mem_nhds.2 hs, hbasis] with y hy hbij u v
  exact fderiv_commuting_of_basis bW ((hV y hy).differentiableAt (isOpen_interior.mem_nhds hy))
    hbij u v

variable [FiniteDimensional ℝ E]

/-- **Flat simultaneous straightening for a commuting operator field.** Let `W` and `E` be
finite-dimensional real normed spaces, `1 ≤ m` (`m : ℕ∞`), and `V : E → (W →L[ℝ] E)` be `C^m` on a
neighborhood `s` of `a` with `V a` invertible. If the directional derivatives of `V` commute near
`a`, then there exists an `OpenPartialHomeomorph` `φ : OpenPartialHomeomorph E W`, `C^m` on its
source with `C^m` inverse on its target, centered at `φ a = 0` with `φ.source ⊆ interior s`, such
that `dφ_y (V y u) = u` on `φ.source` and `d(φ⁻¹)_z u = V (φ⁻¹ z) u` on `φ.target`. -/
theorem exists_openPartialHomeomorph_fderiv_eq_of_commuting {m : ℕ∞} (hm : 1 ≤ m)
    {V : E → W →L[ℝ] E} {s : Set E} {a : E} (hV : ContDiffOn ℝ m V s) (hs : s ∈ 𝓝 a)
    (hVa : (V a).IsInvertible)
    (hcomm : ∀ u v : W, ∀ᶠ y in 𝓝 a,
      fderiv ℝ (fun z ↦ V z v) y (V y u) = fderiv ℝ (fun z ↦ V z u) y (V y v)) :
    ∃ φ : OpenPartialHomeomorph E W, a ∈ φ.source ∧ φ a = 0 ∧ φ.source ⊆ interior s ∧
      ContDiffOn ℝ m φ φ.source ∧ ContDiffOn ℝ m φ.symm φ.target ∧
      (∀ y ∈ φ.source, ∀ u : W, fderiv ℝ φ y (V y u) = u) ∧
      ∀ z ∈ φ.target, ∀ u : W, fderiv ℝ φ.symm z u = V (φ.symm z) u := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨e₀, he₀⟩ := hVa
  have hm_coe : (1 : ℕ∞ω) ≤ m := WithTop.coe_le_coe.2 hm
  have hm0 : (m : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hm_coe).ne'
  obtain ⟨k, hk⟩ : ∃ k : ℕ∞, m = k + 1 := ⟨m - 1, (tsub_add_cancel_of_le hm).symm⟩
  -- Transport `V` along `e₀ : W ≃L[ℝ] E` so the Frobenius system lives on `E × E` in one universe.
  let post : (W →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] E) :=
    e₀.arrowCongr (ContinuousLinearEquiv.refl ℝ E)
  let V' : E → E →L[ℝ] E := fun y ↦ post (V y)
  have hV'_apply (y u : E) : V' y u = V y (e₀.symm u) := rfl
  have hV_int : ContDiffOn ℝ m V (interior s) := hV.mono interior_subset
  have hV'_int : ContDiffOn ℝ (k + 1 : ℕ∞) V' (interior s) := by
    rw [← hk]
    exact post.contDiff.comp_contDiffOn hV_int
  have hcomm_unif := eventually_forall_commuting_of_forall_eventually
    (hV_int.differentiableOn hm0) hs hcomm
  let f' : E × E → E →L[ℝ] E := fun p ↦ V' p.2
  have hf'_on : ContDiffOn ℝ (k + 1 : ℕ∞) f' (univ ×ˢ interior s) :=
    hV'_int.comp contDiffOn_snd fun _ hp ↦ hp.2
  have hs'_nhds : univ ×ˢ interior s ∈ 𝓝 ((0 : E), a) :=
    prod_mem_nhds univ_mem (interior_mem_nhds.2 hs)
  have hf'_int : ∀ᶠ p in 𝓝 ((0 : E), a), IsFrobeniusIntegrableAt f' p := by
    have hp_int : ∀ᶠ p : E × E in 𝓝 ((0 : E), a), p.2 ∈ interior s :=
      (continuousAt_snd (p := ((0 : E), a))).tendsto.eventually (interior_mem_nhds.2 hs)
    have hp_comm : ∀ᶠ p : E × E in 𝓝 ((0 : E), a), ∀ u v : W,
        fderiv ℝ (fun z ↦ V z v) p.2 (V p.2 u) = fderiv ℝ (fun z ↦ V z u) p.2 (V p.2 v) :=
      (continuousAt_snd (p := ((0 : E), a))).tendsto.eventually hcomm_unif
    filter_upwards [hp_int, hp_comm] with ⟨x, y⟩ hy_int hy_comm
    have hV'y : DifferentiableAt ℝ V' y :=
      (hV'_int.contDiffAt (isOpen_interior.mem_nhds hy_int)).differentiableAt (by simp)
    rw [isFrobeniusIntegrableAt_snd_iff hV'y x]
    intro u' v'
    simpa only [hV'_apply] using hy_comm (e₀.symm u') (e₀.symm v')
  -- Solve the Frobenius total differential system on an open neighborhood and precompose with `e₀`.
  obtain ⟨u, U, hU_open, h0aU, hu_on, hu0, -, hu_sol⟩ :=
    exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt hf'_on hs'_nhds hf'_int
  let ψ : W → E := fun w ↦ u (e₀ w, a)
  let W₀ : Set W := {w : W | (e₀ w, a) ∈ U}
  have hW₀_open : IsOpen W₀ := hU_open.preimage (e₀.continuous.prodMk continuous_const)
  have h0W₀ : (0 : W) ∈ W₀ := by simpa [W₀] using h0aU
  have hψ_W₀ : ContDiffOn ℝ m ψ W₀ := by
    rw [hk]
    exact hu_on.comp (e₀.contDiff.contDiffOn.prodMk contDiffOn_const) fun w hw ↦ hw
  have hψ0 : ψ 0 = a := by simpa [ψ] using hu0
  let W₁ : Set W := W₀ ∩ ψ ⁻¹' interior s
  have hW₁_open : IsOpen W₁ := hψ_W₀.continuousOn.isOpen_inter_preimage hW₀_open isOpen_interior
  have h0W₁ : (0 : W) ∈ W₁ := ⟨h0W₀, by simpa [hψ0] using mem_interior_iff_mem_nhds.2 hs⟩
  have hψ_W₁ : ContDiffOn ℝ m ψ W₁ := hψ_W₀.mono inter_subset_left
  have hψ_deriv (w : W) (hw : w ∈ W₁) : HasFDerivAt ψ (V (ψ w)) w := by
    have hsol := hu_sol (e₀ w, a) hw.1
    have hcomp : HasFDerivAt ψ ((f' (e₀ w, ψ w)).comp (e₀ : W →L[ℝ] E)) w :=
      hsol.comp w e₀.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [f', V', post]
  have he_fderiv : (e₀ : W →L[ℝ] E) = fderiv ℝ ψ 0 :=
    he₀.trans ((hψ_deriv 0 h0W₁).congr_fderiv (by rw [hψ0])).fderiv.symm
  -- Invert `ψ` near `0` with `C^m` local inverse on the whole target.
  obtain ⟨Θ, hΘ, h0Θ, hΘW₁, hΘ_symm⟩ :=
    ContDiffOn.exists_openPartialHomeomorph hψ_W₁ hW₁_open h0W₁ hm_coe he_fderiv
  let φ : OpenPartialHomeomorph E W := Θ.symm
  have ha_src : a ∈ φ.source := by
    change a ∈ Θ.target
    rw [← hψ0, ← hΘ]
    exact Θ.map_source h0Θ
  have hφa : φ a = 0 := by
    change Θ.symm a = 0
    have hΘ0 : Θ 0 = a := by rw [hΘ, hψ0]
    rw [← hΘ0]
    exact Θ.left_inv h0Θ
  have hφ_sub : φ.source ⊆ interior s := by
    intro y hy
    have hz : Θ.symm y ∈ W₁ := hΘW₁ (Θ.map_target hy)
    have hψz : ψ (Θ.symm y) = y := by rw [← hΘ, Θ.right_inv hy]
    exact hψz ▸ hz.2
  have hφ_symm_on : ContDiffOn ℝ m φ.symm φ.target := by
    change ContDiffOn ℝ m Θ Θ.source
    rw [hΘ]
    exact hψ_W₁.mono hΘW₁
  have hφ_symm_deriv (z : W) (hz : z ∈ φ.target) : HasFDerivAt φ.symm (V (φ.symm z)) z := by
    change HasFDerivAt Θ (V (Θ z)) z
    rw [hΘ]
    exact hψ_deriv z (hΘW₁ hz)
  refine ⟨φ, ha_src, hφa, hφ_sub, hΘ_symm, hφ_symm_on, fun y hy u ↦ ?_, fun z hz u ↦ ?_⟩
  · have hz : φ y ∈ φ.target := φ.map_source hy
    have h_left : φ ∘ φ.symm =ᶠ[𝓝 (φ y)] id :=
      eventually_of_mem (φ.open_target.mem_nhds hz) fun z' hz' ↦ φ.right_inv hz'
    have hd_φ : HasFDerivAt φ (fderiv ℝ φ y) (φ.symm (φ y)) := by
      rw [φ.left_inv hy]
      exact ((hΘ_symm.contDiffAt (φ.open_source.mem_nhds hy)).differentiableAt hm0).hasFDerivAt
    have hd_comp : HasFDerivAt (φ ∘ φ.symm) ((fderiv ℝ φ y).comp (V y)) (φ y) := by
      have hd_symm := hφ_symm_deriv (φ y) hz
      rw [φ.left_inv hy] at hd_symm
      exact hd_φ.comp (φ y) hd_symm
    have hid := (hd_comp.congr_of_eventuallyEq h_left.symm).unique (hasFDerivAt_id (φ y))
    exact DFunLike.congr_fun hid u
  · rw [(hφ_symm_deriv z hz).fderiv]

/-- **Flat simultaneous straightening from vanishing Lie brackets.** Reformulation of
`exists_openPartialHomeomorph_fderiv_eq_of_commuting` in terms of the model-space Lie bracket
`mlieBracket 𝓘(ℝ, E) (fun z ↦ V z u) (fun z ↦ V z v) y = 0` near `a`. -/
theorem exists_openPartialHomeomorph_fderiv_eq_of_mlieBracket_eq_zero {m : ℕ∞} (hm : 1 ≤ m)
    {V : E → W →L[ℝ] E} {s : Set E} {a : E} (hV : ContDiffOn ℝ m V s) (hs : s ∈ 𝓝 a)
    (hVa : (V a).IsInvertible)
    (hcomm : ∀ u v : W, ∀ᶠ y in 𝓝 a,
      mlieBracket 𝓘(ℝ, E) (fun z ↦ V z u) (fun z ↦ V z v) y = 0) :
    ∃ φ : OpenPartialHomeomorph E W, a ∈ φ.source ∧ φ a = 0 ∧ φ.source ⊆ interior s ∧
      ContDiffOn ℝ m φ φ.source ∧ ContDiffOn ℝ m φ.symm φ.target ∧
      (∀ y ∈ φ.source, ∀ u : W, fderiv ℝ φ y (V y u) = u) ∧
      ∀ z ∈ φ.target, ∀ u : W, fderiv ℝ φ.symm z u = V (φ.symm z) u := by
  refine exists_openPartialHomeomorph_fderiv_eq_of_commuting hm hV hs hVa fun u v ↦ ?_
  filter_upwards [hcomm u v] with y hy
  exact (mlieBracket_model_eq_zero_iff (fun z ↦ V z u) (fun z ↦ V z v) y).1 hy

end FlatOperatorStraightening

section FlatFrameStraightening

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Indexed commuting-frame straightening on a finite-dimensional real normed space.** Given a
basis `b : Basis ι ℝ E` and `C^m` vector fields `v : ι → E → E` (`1 ≤ m`) on `s ∈ 𝓝 a` that are
linearly independent at `a` and have pairwise vanishing Lie brackets near `a`, there exists a
centered `C^m` `OpenPartialHomeomorph` `φ : OpenPartialHomeomorph E E` (`φ a = 0`,
`φ.source ⊆ interior s`) with `C^m` inverse carrying each `v i` to the constant basis vector `b i`:
`fderiv ℝ φ y (v i y) = b i` on `φ.source` and `fderiv ℝ φ.symm z (b i) = v i (φ.symm z)` on
`φ.target`. -/
theorem exists_openPartialHomeomorph_fderiv_basis_of_mlieBracket_eq_zero {m : ℕ∞} (hm : 1 ≤ m)
    (b : Basis ι ℝ E) {v : ι → E → E} {s : Set E} {a : E}
    (hv : ∀ i, ContDiffOn ℝ m (v i) s) (hs : s ∈ 𝓝 a)
    (hlin : LinearIndependent ℝ (fun i ↦ v i a))
    (hcomm : ∀ i j, ∀ᶠ y in 𝓝 a, mlieBracket 𝓘(ℝ, E) (v i) (v j) y = 0) :
    ∃ φ : OpenPartialHomeomorph E E, a ∈ φ.source ∧ φ a = 0 ∧ φ.source ⊆ interior s ∧
      ContDiffOn ℝ m φ φ.source ∧ ContDiffOn ℝ m φ.symm φ.target ∧
      (∀ y ∈ φ.source, ∀ i : ι, fderiv ℝ φ y (v i y) = b i) ∧
      ∀ z ∈ φ.target, ∀ i : ι, fderiv ℝ φ.symm z (b i) = v i (φ.symm z) := by
  classical
  let _ : Finite ι := Module.Finite.finite_basis b
  let _ : Fintype ι := Fintype.ofFinite ι
  let V : E → E →L[ℝ] E := fun y ↦
    ∑ i : ι, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (v i y)
  have hVb (y : E) (j : ι) : V y (b j) = v j y := by
    dsimp only [V]
    rw [sum_apply]
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
    · change (b.repr (b j) i) • v i y = 0
      rw [b.repr_self, Finsupp.single_eq_of_ne hij, zero_smul]
    · change (b.repr (b j) j) • v j y = v j y
      rw [b.repr_self, Finsupp.single_eq_same, one_smul]
  have hVs : ContDiffOn ℝ m V s :=
    ContDiffOn.sum fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E
        (LinearMap.toContinuousLinearMap (b.coord i))).contDiff.comp_contDiffOn (hv i)
  have hVa : (V a).IsInvertible := by
    rcases isEmpty_or_nonempty ι with h_empty | h_ne
    · have hsub : Subsingleton E :=
        b.repr.toEquiv.subsingleton_congr.2 inferInstance
      refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
      ext u
      exact Subsingleton.elim _ _
    · let b_a : Basis ι ℝ E :=
        basisOfLinearIndependentOfCardEqFinrank hlin (Module.finrank_eq_card_basis b).symm
      let e₀ : E ≃L[ℝ] E := (b.equiv b_a (Equiv.refl ι)).toContinuousLinearEquiv
      refine ⟨e₀, ?_⟩
      apply ContinuousLinearMap.ext
      intro u
      rw [← b.sum_repr u, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, hVb a i]
      change (b.repr u i) • b.equiv b_a (Equiv.refl ι) (b i) = _
      simp [b_a]
  have hm_coe : (1 : ℕ∞ω) ≤ m := WithTop.coe_le_coe.2 hm
  have hm0 : (m : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hm_coe).ne'
  have hcomm_all : ∀ᶠ y in 𝓝 a, ∀ i j : ι, mlieBracket 𝓘(ℝ, E) (v i) (v j) y = 0 :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ hcomm i j
  have hVcomm : ∀ u w : E, ∀ᶠ y in 𝓝 a,
      fderiv ℝ (fun z ↦ V z w) y (V y u) = fderiv ℝ (fun z ↦ V z u) y (V y w) := by
    intro u w
    filter_upwards [interior_mem_nhds.2 hs, hcomm_all] with y hy hbij
    have hVy : DifferentiableAt ℝ V y :=
      ((hVs.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt hm0
    refine fderiv_commuting_of_basis b hVy (fun i j ↦ ?_) u w
    have hbi : (fun z ↦ V z (b i)) = v i := funext fun z ↦ hVb z i
    have hbj : (fun z ↦ V z (b j)) = v j := funext fun z ↦ hVb z j
    rw [hbi, hbj, hVb y i, hVb y j]
    exact (mlieBracket_model_eq_zero_iff (v i) (v j) y).1 (hbij i j)
  obtain ⟨φ, haφ, hφa, hφs, hφ_on, hφ_symm_on, hφV, hφ_symmV⟩ :=
    exists_openPartialHomeomorph_fderiv_eq_of_commuting hm hVs hs hVa hVcomm
  refine ⟨φ, haφ, hφa, hφs, hφ_on, hφ_symm_on, fun y hy i ↦ ?_, fun z hz i ↦ hφ_symmV z hz (b i)
    |>.trans (hVb (φ.symm z) i)⟩
  simpa only [hVb y i] using hφV y hy (b i)

/-- **Dual coordinate directional-derivative identity.** If `φ : OpenPartialHomeomorph E E` is `C^m`
(`1 ≤ m`) on `φ.source` and sends `v j y` to the basis vector `b j`, then the scalar coordinate
functions `y ↦ b.repr (φ y) i` are `C^m` on `φ.source` and satisfy
`fderiv ℝ (fun z ↦ b.repr (φ z) i) y (v j y) = δ_{ij}`. -/
theorem contDiffOn_coord_and_fderiv_eq_ite_of_fderiv_eq_basis [DecidableEq ι] {m : ℕ∞}
    (hm : 1 ≤ m) (b : Basis ι ℝ E) {φ : OpenPartialHomeomorph E E} {v : ι → E → E}
    (hφ : ContDiffOn ℝ m φ φ.source)
    (hφv : ∀ y ∈ φ.source, ∀ i : ι, fderiv ℝ φ y (v i y) = b i) :
    (∀ i : ι, ContDiffOn ℝ m (fun y ↦ b.repr (φ y) i) φ.source) ∧
      ∀ y ∈ φ.source, ∀ i j : ι,
        fderiv ℝ (fun z ↦ b.repr (φ z) i) y (v j y) = if i = j then 1 else 0 := by
  have hm_coe : (1 : ℕ∞ω) ≤ m := WithTop.coe_le_coe.2 hm
  have hm0 : (m : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hm_coe).ne'
  refine ⟨fun i ↦ ?_, fun y hy i j ↦ ?_⟩
  · exact (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp_contDiffOn hφ
  · let ℓ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
    have hφd : DifferentiableAt ℝ φ y :=
      (hφ.contDiffAt (φ.open_source.mem_nhds hy)).differentiableAt hm0
    have hd : HasFDerivAt (fun z ↦ b.repr (φ z) i) (ℓ.comp (fderiv ℝ φ y)) y :=
      ℓ.hasFDerivAt.comp y hφd.hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hφv y hy j]
    change b.repr (b j) i = _
    rw [b.repr_self, Finsupp.single_apply]

/-- **Flat commuting-frame characterization (`2 ≤ m`).** A linearly independent `C^m` local frame
(`2 ≤ m`) on a finite-dimensional real normed space `E` admits a centered `C^m`
`OpenPartialHomeomorph` around `a` straightening it to a basis `b` if and only if its vector fields
have pairwise vanishing Lie brackets on a neighborhood of `a`. -/
theorem exists_openPartialHomeomorph_fderiv_basis_iff_mlieBracket_eq_zero {m : ℕ∞} (hm : 2 ≤ m)
    (b : Basis ι ℝ E) {v : ι → E → E} {s : Set E} {a : E}
    (hv : ∀ i, ContDiffOn ℝ m (v i) s) (hs : s ∈ 𝓝 a)
    (hlin : LinearIndependent ℝ (fun i ↦ v i a)) :
    (∃ φ : OpenPartialHomeomorph E E, a ∈ φ.source ∧ φ a = 0 ∧
      ContDiffOn ℝ m φ φ.source ∧ ContDiffOn ℝ m φ.symm φ.target ∧
      ∀ y ∈ φ.source, ∀ i : ι, fderiv ℝ φ y (v i y) = b i) ↔
      ∀ i j : ι, ∀ᶠ y in 𝓝 a, mlieBracket 𝓘(ℝ, E) (v i) (v j) y = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  constructor
  · rintro ⟨φ, haφ, -, hφ_on, hφ_symm_on, hφv⟩ i j
    have hm_coe : (2 : ℕ∞ω) ≤ m := WithTop.coe_le_coe.2 hm
    filter_upwards [φ.open_source.mem_nhds haφ] with y hy
    exact mlieBracket_eq_zero_of_openPartialHomeomorph_contDiffOn hm_coe hφ_on hφ_symm_on
      (fun z hz ↦ hφv z hz i) (fun z hz ↦ hφv z hz j) hy
  · intro hcomm
    obtain ⟨φ, haφ, hφa, -, hφ_on, hφ_symm_on, hφv, -⟩ :=
      exists_openPartialHomeomorph_fderiv_basis_of_mlieBracket_eq_zero
        ((by norm_num : (1 : ℕ∞) ≤ 2).trans hm) b hv hs hlin hcomm
    exact ⟨φ, haφ, hφa, hφ_on, hφ_symm_on, hφv⟩

end FlatFrameStraightening

/-! ### 2. Manifold Commuting-Frame Straightening Theorem (Lee, Theorem 9.46) -/

section ManifoldConverse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

private lemma eqOn_mpullbackWithin_chart_of_mfderiv_eq
    {e : OpenPartialHomeomorph M H} (he1 : e ∈ IsManifold.maximalAtlas I 1 M)
    {X : (z : M) → TangentSpace I z} {c : E}
    (hX : ∀ z ∈ e.source, mfderiv I 𝓘(ℝ, E) (I ∘ e) z (X z) = c) :
    EqOn X (mpullbackWithin I 𝓘(ℝ, E) (I ∘ e)
      (fun _ ↦ c : Π z : E, TangentSpace 𝓘(ℝ, E) z) e.source) e.source := by
  have hext : (e.extend I : M → E) = I ∘ e := by ext z; simp
  intro z hz
  have hinv : (mfderiv I 𝓘(ℝ, E) (I ∘ e) z).IsInvertible := by
    rw [← hext]; exact isInvertible_mfderiv_extend he1 hz
  have hp : mpullbackWithin I 𝓘(ℝ, E) (I ∘ e) (fun _ ↦ c : Π w : E, TangentSpace 𝓘(ℝ, E) w)
      e.source z = (mfderiv[e.source] (I ∘ e) z).inverse c := rfl
  rw [hp, mfderivWithin_of_isOpen e.open_source hz]
  exact (hinv.inverse_apply_eq.2 (hX z hz).symm).symm

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]

/-- **Converse to manifold simultaneous straightening.** If `e` is a chart in
`IsManifold.maximalAtlas I m M` with `2 ≤ m` on a `C^2` manifold `M`, and the differential of
`I ∘ e` sends two vector fields `V, W` on `e.source` to constant model vectors `u, w : E`, then
`mlieBracket I V W y = 0` for every `y ∈ e.source`. -/
theorem mlieBracket_eq_zero_of_chart_mfderiv_eq_const {m : ℕ∞ω} (hm : 2 ≤ m)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I m M)
    {V W : (y : M) → TangentSpace I y} {u w : E}
    (hV : ∀ y ∈ e.source, mfderiv I 𝓘(ℝ, E) (I ∘ e) y (V y) = u)
    (hW : ∀ y ∈ e.source, mfderiv I 𝓘(ℝ, E) (I ∘ e) y (W y) = w)
    {y : M} (hy : y ∈ e.source) :
    mlieBracket I V W y = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := by rwa [minSmoothness_of_isRCLikeNormedField]
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le ((by norm_num : (1 : ℕ∞ω) ≤ 2).trans hm) he
  have he2 : e ∈ IsManifold.maximalAtlas I 2 M := IsManifold.maximalAtlas_subset_of_le hm he
  have hf_on : ContMDiffOn I 𝓘(ℝ, E) 2 (I ∘ e) e.source :=
    I.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he2)
  have key := mpullbackWithin_mlieBracketWithin (I := I) (I' := 𝓘(ℝ, E)) (f := I ∘ e)
    (V := (fun _ ↦ u : Π z : E, TangentSpace 𝓘(ℝ, E) z))
    (W := (fun _ ↦ w : Π z : E, TangentSpace 𝓘(ℝ, E) z))
    (s := e.source) (t := univ) (x₀ := y) (n := minSmoothness ℝ 2)
    (hV := ((contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt (n := 1)).2
      contDiffWithinAt_const).mdifferentiableWithinAt one_ne_zero)
    (hW := ((contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt (n := 1)).2
      contDiffWithinAt_const).mdifferentiableWithinAt one_ne_zero)
    (hu := e.open_source.uniqueMDiffOn)
    (hf := by rw [minSmoothness_of_isRCLikeNormedField]; exact hf_on y hy)
    (hx₀ := hy) (hn := le_rfl) (hst := by simp)
    (h'x₀ := by rw [e.open_source.interior_eq]; exact subset_closure hy)
  have hconst : mlieBracketWithin 𝓘(ℝ, E) (fun _ ↦ u : Π z : E, TangentSpace 𝓘(ℝ, E) z)
      (fun _ ↦ w : Π z : E, TangentSpace 𝓘(ℝ, E) z) univ = 0 :=
    (mlieBracketWithin_univ (I := 𝓘(ℝ, E))).trans
      (funext fun z ↦ mlieBracket_const_model_space (𝕜 := ℝ) (F := E) u w z)
  have hzero : mpullbackWithin I 𝓘(ℝ, E) (I ∘ e) (0 : Π z : E, TangentSpace 𝓘(ℝ, E) z)
      e.source y = (mfderiv[e.source] (I ∘ e) y).inverse 0 := rfl
  rw [hconst, hzero, map_zero] at key
  rw [← mlieBracketWithin_of_isOpen (I := I) e.open_source hy,
    mlieBracketWithin_congr' (eqOn_mpullbackWithin_chart_of_mfderiv_eq he1 hV)
      (eqOn_mpullbackWithin_chart_of_mfderiv_eq he1 hW) hy]
  exact key.symm

end ManifoldConverse

section ManifoldStraightening

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- **Simultaneous straightening of a commuting local frame on a manifold.** Let `M` be a `C^n`
manifold with finite-dimensional boundaryless model `I : ModelWithCorners ℝ E H`, `1 ≤ m`
(`m : ℕ∞`), `(m : ℕ∞ω) + 1 ≤ n`, `b : Basis ι ℝ E`,
and `v : ι → (y : M) → TangentSpace I y` be `C^m` vector fields on `U ∈ 𝓝 x` that are linearly
independent at `x` and satisfy `mlieBracket I (v i) (v j) = 0` near `x`. Then there exists a chart
`e ∈ IsManifold.maximalAtlas I m M` centered at `x` (`x ∈ e.source`, `(I ∘ e) x = 0`) whose
differential sends `v i y` to `b i` for all `y ∈ e.source` and `i : ι`, equivalently identifying
`v i` on `e.source` with the coordinate pullback of `b i` along `I ∘ e`. -/
theorem exists_chart_mfderiv_eq_basis_of_mlieBracket_eq_zero {m : ℕ∞} {n : ℕ∞ω} (hm : 1 ≤ m)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) [IsManifold I 1 M] [IsManifold I n M] (b : Basis ι ℝ E)
    {v : ι → (y : M) → TangentSpace I y} {U : Set M} {x : M}
    (hv : ∀ i, ContMDiffOn I I.tangent m (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M)) U)
    (hU : U ∈ 𝓝 x) (hlin : LinearIndependent ℝ (fun i ↦ v i x))
    (hcomm : ∀ i j, ∀ᶠ y in 𝓝 x, mlieBracket I (v i) (v j) y = 0) :
    ∃ e : OpenPartialHomeomorph M H, e ∈ IsManifold.maximalAtlas I m M ∧
      x ∈ e.source ∧ (I ∘ e) x = 0 ∧
      (∀ y ∈ e.source, ∀ i : ι, mfderiv I 𝓘(ℝ, E) (I ∘ e) y (v i y) = b i) ∧
      ∀ i : ι, EqOn (v i)
        (mpullbackWithin I 𝓘(ℝ, E) (I ∘ e) (fun _ ↦ b i : Π z : E, TangentSpace 𝓘(ℝ, E) z)
          e.source)
        e.source := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hm1 : (1 : ℕ∞ω) ≤ m := WithTop.coe_le_coe.2 hm
  have hm0 : (m : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hm1).ne'
  have h2n : (2 : ℕ∞ω) ≤ n :=
    ((by norm_num : (2 : ℕ∞ω) = 1 + 1).le.trans (add_le_add_left hm1 1)).trans hmn
  have : IsManifold I m M := .of_le (le_self_add.trans hmn)
  have : IsManifold I 2 M := .of_le h2n
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rwa [minSmoothness_of_isRCLikeNormedField]
  set e₀ := extChartAt I x with he₀
  let w : ι → E → E := fun i z ↦ mpullback 𝓘(ℝ, E) I e₀.symm (v i) z
  let S : Set E := e₀.target ∩ e₀.symm ⁻¹' interior U
  have hSo : IsOpen S :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      isOpen_interior
  have hxS : e₀ x ∈ S := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    rw [mem_preimage, he₀, extChartAt_to_inv]
    exact mem_interior_iff_mem_nhds.2 hU
  have hwS (i : ι) : ContDiffOn ℝ m (w i) S := by
    simpa only [S, he₀, (isOpen_extChartAt_target x).interior_eq] using
      ((hv i).mono interior_subset).contDiffOn_mpullback_extChartAt_symm (x := x) hmn
  have hwe (i : ι) (y : M) (hy : y ∈ e₀.source) :
      w i (e₀ y) = mfderiv I 𝓘(ℝ, E) e₀ y (v i y) :=
    mpullback_extChartAt_symm_apply_eq_mfderiv (v i) hy (I.range_eq_univ ▸ univ_mem)
  -- Linear independence at `x` transfers across the invertible chart differential `mfderiv e₀ x`.
  obtain ⟨L₀, hL₀⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x)
  have hw_lin : LinearIndependent ℝ (fun i ↦ w i (e₀ x)) := by
    have hfun : (fun i ↦ w i (e₀ x)) = fun i ↦ L₀ (v i x) := by
      funext i
      rw [hwe i x (mem_extChartAt_source x), ← hL₀]
      rfl
    rw [hfun]
    exact hlin.map' L₀.toLinearMap (LinearMap.ker_eq_bot.2 L₀.injective)
  -- Vanishing of the Lie brackets near `x` pulls back along `e₀.symm` (`C^n`, `n ≥ 2`).
  have hw_comm (i j : ι) : ∀ᶠ z in 𝓝 (e₀ x), mlieBracket 𝓘(ℝ, E) (w i) (w j) z = 0 := by
    have hpull_zero : ∀ᶠ z in 𝓝 (e₀ x), mlieBracket I (v i) (v j) (e₀.symm z) = 0 := by
      have htend : Tendsto e₀.symm (𝓝 (e₀ x)) (𝓝 x) := by
        simpa only [he₀, extChartAt_to_inv] using (continuousAt_extChartAt_symm x).tendsto
      exact htend.eventually (hcomm i j)
    filter_upwards [hSo.mem_nhds hxS, hpull_zero] with z hz hz_br
    have hyU : U ∈ 𝓝 (e₀.symm z) := mem_interior_iff_mem_nhds.1 hz.2
    have hvi : MDiffAt (T% (v i)) (e₀.symm z) :=
      ((hv i).contMDiffAt hyU).mdifferentiableAt hm0
    have hvj : MDiffAt (T% (v j)) (e₀.symm z) :=
      ((hv j).contMDiffAt hyU).mdifferentiableAt hm0
    have he₀_symm : CMDiffAt n e₀.symm z :=
      (contMDiffOn_extChartAt_symm (I := I) (n := n) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hz.1)
    have hmin : minSmoothness ℝ 2 ≤ n := by
      rwa [minSmoothness_of_isRCLikeNormedField]
    have hnat := mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I) (f := e₀.symm)
      (V := v i) (W := v j) (x₀ := z) hvi hvj he₀_symm hmin
    have hzero : mpullback 𝓘(ℝ, E) I e₀.symm (mlieBracket I (v i) (v j)) z = 0 := by
      rw [mpullback_apply, hz_br, map_zero]
    exact hnat.symm.trans hzero
  -- Straighten the pulled-back frame on `E` and conjugate back to a chart of `M`.
  obtain ⟨φ, hxφ, hφ0, -, hφ_on, hφ_symm_on, hφw, -⟩ :=
    exists_openPartialHomeomorph_fderiv_basis_of_mlieBracket_eq_zero hm b hwS
      (hSo.mem_nhds hxS) hw_lin hw_comm
  have hφA : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) m E := by
    have h := trans_mem_maximalAtlas_of_contDiffAt
      ((contDiffGroupoid m 𝓘(ℝ, E)).id_mem_maximalAtlas)
      (fun z hz ↦ hφ_on.contDiffAt (φ.open_source.mem_nhds hz))
      (fun z hz ↦ hφ_symm_on.contDiffAt (φ.open_target.mem_nhds hz))
    rwa [OpenPartialHomeomorph.refl_trans] at h
  let e := (((chartAt H x).transHomeomorph I.toHomeomorph).trans φ).transHomeomorph
    I.toHomeomorph.symm
  have he_mem : e ∈ IsManifold.maximalAtlas I m M := conj_chartAt_mem_maximalAtlas x hφA
  have hes (y : M) : y ∈ e.source ↔ y ∈ e₀.source ∧ e₀ y ∈ φ.source := by
    simp [e, e₀]
  have heq : I ∘ e = φ ∘ e₀ := by
    ext y
    simp only [Function.comp_apply, e, e₀, OpenPartialHomeomorph.transHomeomorph_apply,
      OpenPartialHomeomorph.trans_apply, ModelWithCorners.toHomeomorph_apply,
      ModelWithCorners.toHomeomorph_symm_apply, extChartAt, OpenPartialHomeomorph.extend_coe]
    exact I.right_inv (by simp [ModelWithCorners.range_eq_univ])
  have hxe : x ∈ e.source := (hes x).2 ⟨mem_extChartAt_source x, hxφ⟩
  have hex0 : (I ∘ e) x = 0 := by rw [heq, Function.comp_apply, hφ0]
  have hmfd (y : M) (hy : y ∈ e.source) (i : ι) :
      mfderiv I 𝓘(ℝ, E) (I ∘ e) y (v i y) = b i := by
    obtain ⟨hy₀, hyφ⟩ := (hes y).1 hy
    have hφd : DifferentiableAt ℝ φ (e₀ y) :=
      (hφ_on.contDiffAt (φ.open_source.mem_nhds hyφ)).differentiableAt hm0
    have hd : mfderiv I 𝓘(ℝ, E) (I ∘ e) y =
        (fderiv ℝ φ (e₀ y)).comp (mfderiv I 𝓘(ℝ, E) e₀ y) := by
      rw [heq, mfderiv_comp y hφd.mdifferentiableAt
        (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := I)])),
        mfderiv_eq_fderiv]
      rfl
    rw [hd]
    exact (congrArg (fderiv ℝ φ (e₀ y)) (hwe i y hy₀).symm).trans (hφw (e₀ y) hyφ i)
  refine ⟨e, he_mem, hxe, hex0, hmfd, fun i ↦ eqOn_mpullbackWithin_chart_of_mfderiv_eq
    (IsManifold.maximalAtlas_subset_of_le hm1 he_mem) (fun y hy ↦ hmfd y hy i)⟩

/-- **Manifold commuting-frame characterization (`2 ≤ m`).** Let `M` be a `C^n` manifold with
finite-dimensional boundaryless model `I`, `2 ≤ m` (`m : ℕ∞`), and `(m : ℕ∞ω) + 1 ≤ n`. A `C^m`
local frame `v` near `x` that is linearly independent at `x` admits a centered chart
`e ∈ IsManifold.maximalAtlas I m M` around `x` carrying `v i` to `b i` if and only if
`mlieBracket I (v i) (v j) = 0` on a neighborhood of `x`. -/
theorem exists_chart_mfderiv_eq_basis_iff_mlieBracket_eq_zero {m : ℕ∞} {n : ℕ∞ω} (hm : 2 ≤ m)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) [IsManifold I 1 M] [IsManifold I n M] (b : Basis ι ℝ E)
    {v : ι → (y : M) → TangentSpace I y} {U : Set M} {x : M}
    (hv : ∀ i, ContMDiffOn I I.tangent m (fun y ↦ (⟨y, v i y⟩ : TangentBundle I M)) U)
    (hU : U ∈ 𝓝 x) (hlin : LinearIndependent ℝ (fun i ↦ v i x)) :
    (∃ e : OpenPartialHomeomorph M H, e ∈ IsManifold.maximalAtlas I m M ∧
      x ∈ e.source ∧ (I ∘ e) x = 0 ∧
      ∀ y ∈ e.source, ∀ i : ι, mfderiv I 𝓘(ℝ, E) (I ∘ e) y (v i y) = b i) ↔
      ∀ i j : ι, ∀ᶠ y in 𝓝 x, mlieBracket I (v i) (v j) y = 0 := by
  have hm_coe : (2 : ℕ∞ω) ≤ m := WithTop.coe_le_coe.2 hm
  have : IsManifold I 2 M := .of_le (hm_coe.trans (le_self_add.trans hmn))
  constructor
  · rintro ⟨e, he, hxe, -, hmfd⟩ i j
    filter_upwards [e.open_source.mem_nhds hxe] with y hy
    exact mlieBracket_eq_zero_of_chart_mfderiv_eq_const hm_coe he
      (fun z hz ↦ hmfd z hz i) (fun z hz ↦ hmfd z hz j) hy
  · intro hcomm
    obtain ⟨e, he, hxe, hex0, hmfd, -⟩ :=
      exists_chart_mfderiv_eq_basis_of_mlieBracket_eq_zero
        ((by norm_num : (1 : ℕ∞) ≤ 2).trans hm) hmn b hv hU hlin hcomm
    exact ⟨e, he, hxe, hex0, hmfd⟩

/-- **Smooth (`C^∞`) simultaneous straightening for bundled vector fields.** Given smooth vector
fields `v : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯` on a boundaryless finite-dimensional
smooth manifold `M` that are linearly independent at `x` and commute near `x`, there exists a
centered smooth chart `e ∈ IsManifold.maximalAtlas I ∞ M` carrying each `v i` to `b i` and
identifying `v i` on `e.source` with the coordinate pullback of `b i`. -/
theorem exists_smooth_chart_mfderiv_eq_basis_of_mlieBracket_eq_zero [IsManifold I ∞ M]
    (b : Basis ι ℝ E) {v : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {x : M}
    (hlin : LinearIndependent ℝ (fun i ↦ v i x))
    (hcomm : ∀ i j, ∀ᶠ y in 𝓝 x, mlieBracket I (v i) (v j) y = 0) :
    ∃ e : OpenPartialHomeomorph M H, e ∈ IsManifold.maximalAtlas I ∞ M ∧
      x ∈ e.source ∧ (I ∘ e) x = 0 ∧
      (∀ y ∈ e.source, ∀ i : ι, mfderiv I 𝓘(ℝ, E) (I ∘ e) y (v i y) = b i) ∧
      ∀ i : ι, EqOn (fun y ↦ v i y)
        (mpullbackWithin I 𝓘(ℝ, E) (I ∘ e) (fun _ ↦ b i : Π z : E, TangentSpace 𝓘(ℝ, E) z)
          e.source)
        e.source :=
  exists_chart_mfderiv_eq_basis_of_mlieBracket_eq_zero (m := (⊤ : ℕ∞)) (n := ∞)
    (by simp) (by simp) b (fun i ↦ (v i).contMDiff.contMDiffOn) univ_mem hlin hcomm

/-- **Smooth (`C^∞`) commuting-frame equivalence for bundled vector fields.** Smooth vector fields
`v : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯` on a boundaryless finite-dimensional smooth
manifold `M` that are linearly independent at `x` admit a centered smooth chart around `x` carrying
each `v i` to `b i` if and only if `[v i, v j] = 0` on a neighborhood of `x`. -/
theorem exists_smooth_chart_mfderiv_eq_basis_iff_mlieBracket_eq_zero [IsManifold I ∞ M]
    (b : Basis ι ℝ E) {v : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {x : M}
    (hlin : LinearIndependent ℝ (fun i ↦ v i x)) :
    (∃ e : OpenPartialHomeomorph M H, e ∈ IsManifold.maximalAtlas I ∞ M ∧
      x ∈ e.source ∧ (I ∘ e) x = 0 ∧
      ∀ y ∈ e.source, ∀ i : ι, mfderiv I 𝓘(ℝ, E) (I ∘ e) y (v i y) = b i) ↔
      ∀ i j : ι, ∀ᶠ y in 𝓝 x, mlieBracket I (v i) (v j) y = 0 :=
  exists_chart_mfderiv_eq_basis_iff_mlieBracket_eq_zero (m := (⊤ : ℕ∞)) (n := ∞)
    (by simp) (by simp) b (fun i ↦ (v i).contMDiff.contMDiffOn) univ_mem hlin

end ManifoldStraightening

/-! ### 3. Planar Examples and Sharpness (`ℝ²`) -/

section PlanarExamples

/-- **Radial-rotational commuting frame on `ℝ²`:** the non-constant frame
`planarPolarFrame 0 x = !₂[x 0, x 1]` and `planarPolarFrame 1 x = !₂[-x 1, x 0]`, corresponding to
`x₀ ∂_{x₀} + x₁ ∂_{x₁}` and `-x₁ ∂_{x₀} + x₀ ∂_{x₁}`. -/
def planarPolarFrame : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  ![fun x ↦ !₂[x 0, x 1], fun x ↦ !₂[-x 1, x 0]]

/-- Definitional unfolding of `planarPolarFrame`. -/
theorem planarPolarFrame_def :
    planarPolarFrame = ![fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0, x 1],
      fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[-x 1, x 0]] := by rfl

/-- Evaluation of the radial component `planarPolarFrame 0` at `x`. -/
@[simp, grind =]
theorem planarPolarFrame_zero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarPolarFrame 0 x = !₂[x 0, x 1] := by rfl

/-- Evaluation of the rotational component `planarPolarFrame 1` at `x`. -/
@[simp, grind =]
theorem planarPolarFrame_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarPolarFrame 1 x = !₂[-x 1, x 0] := by rfl

private def planarRotCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := !₂[-x 1, x 0]
      map_add' x y := by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' c x := by ext i; fin_cases i <;> simp }

private lemma planarPolarFrame_zero_eq_id :
    planarPolarFrame 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i; fin_cases i <;> simp

private lemma planarPolarFrame_one_eq_rot : planarPolarFrame 1 = planarRotCLM := by
  ext x i; fin_cases i <;> rfl

/-- Both vector fields of `planarPolarFrame` are `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarPolarFrame (i : Fin 2) : ContDiff ℝ ∞ (planarPolarFrame i) := by
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · rw [planarPolarFrame_zero_eq_id]
    exact (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).contDiff
  · rw [planarPolarFrame_one_eq_rot]
    exact planarRotCLM.contDiff

/-- At `!₂[1, 0]`, `planarPolarFrame` coincides with the standard orthonormal basis of
`EuclideanSpace ℝ (Fin 2)` and is therefore linearly independent. -/
theorem linearIndependent_planarPolarFrame :
    LinearIndependent ℝ (fun i : Fin 2 ↦ planarPolarFrame i !₂[1, 0]) := by
  have heq : (fun i : Fin 2 ↦ planarPolarFrame i !₂[1, 0]) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    ext i j
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
      simp [EuclideanSpace.basisFun_apply]
  rw [heq]
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent

/-- The radial and rotational vector fields of `planarPolarFrame` commute everywhere on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem mlieBracket_planarPolarFrame (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (planarPolarFrame i) (planarPolarFrame j) x = 0 := by
  rw [mlieBracket_model_eq_zero_iff]
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
  · rfl
  · rw [planarPolarFrame_zero_eq_id, planarPolarFrame_one_eq_rot,
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).fderiv, planarRotCLM.fderiv]
    rfl
  · rw [planarPolarFrame_zero_eq_id, planarPolarFrame_one_eq_rot,
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).fderiv, planarRotCLM.fderiv]
    rfl
  · rfl

/-- **Planar simultaneous straightening example:** despite being non-constant
(`v i 0 = 0`), `planarPolarFrame` admits a centered smooth `OpenPartialHomeomorph` around
`!₂[1, 0]` carrying `planarPolarFrame 0` and `planarPolarFrame 1` to the standard basis of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_openPartialHomeomorph_planarPolarFrame :
    (∀ i : Fin 2, planarPolarFrame i 0 ≠ planarPolarFrame i !₂[1, 0]) ∧
      ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
        !₂[1, 0] ∈ φ.source ∧ φ !₂[1, 0] = 0 ∧
        ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.source, ∀ i : Fin 2,
          fderiv ℝ φ y (planarPolarFrame i y) =
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at h0
    · intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp at h1
  · obtain ⟨φ, haφ, hφa, -, hφ_on, hφ_symm_on, hφv, -⟩ :=
      exists_openPartialHomeomorph_fderiv_basis_of_mlieBracket_eq_zero (m := (⊤ : ℕ∞)) (by simp)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun i ↦ (contDiff_planarPolarFrame i).contDiffOn) univ_mem
        linearIndependent_planarPolarFrame
        (fun i j ↦ Eventually.of_forall (mlieBracket_planarPolarFrame i j))
    exact ⟨φ, haφ, hφa, hφ_on, hφ_symm_on, hφv⟩

/-- **Non-commuting planar exponential shear frame:** `planarExpShearFrame 0 x = !₂[1, 0]` and
`planarExpShearFrame 1 x = !₂[0, Real.exp (x 0)]`, corresponding to `∂_{x₀}` and
`e^{x₀} ∂_{x₁}`. -/
def planarExpShearFrame : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  ![fun _ ↦ !₂[1, 0], fun x ↦ !₂[0, Real.exp (x 0)]]

/-- Definitional unfolding of `planarExpShearFrame`. -/
theorem planarExpShearFrame_def :
    planarExpShearFrame = ![fun _ : EuclideanSpace ℝ (Fin 2) ↦ !₂[1, 0],
      fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[0, Real.exp (x 0)]] := by rfl

/-- Evaluation of the constant coordinate component `planarExpShearFrame 0` at `x`. -/
@[simp, grind =]
theorem planarExpShearFrame_zero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarExpShearFrame 0 x = !₂[1, 0] := by rfl

/-- Evaluation of the exponential shear component `planarExpShearFrame 1` at `x`. -/
@[simp, grind =]
theorem planarExpShearFrame_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarExpShearFrame 1 x = !₂[0, Real.exp (x 0)] := by rfl

private lemma planarExpShearFrame_one_eq_smul :
    planarExpShearFrame 1 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (EuclideanSpace.proj (𝕜 := ℝ) 0 x) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  ext x i; fin_cases i <;> simp

/-- Both vector fields of `planarExpShearFrame` are `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarExpShearFrame (i : Fin 2) : ContDiff ℝ ∞ (planarExpShearFrame i) := by
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · exact contDiff_const
  · rw [planarExpShearFrame_one_eq_smul]
    exact (Real.contDiff_exp.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).smul contDiff_const

/-- At the origin `0`, `planarExpShearFrame` agrees with the standard basis of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planarExpShearFrame_apply_zero (i : Fin 2) :
    planarExpShearFrame i 0 = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i := by
  ext j
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    simp [EuclideanSpace.basisFun_apply]

/-- At the origin `0`, `planarExpShearFrame` is linearly independent. -/
theorem linearIndependent_planarExpShearFrame_zero :
    LinearIndependent ℝ (fun i : Fin 2 ↦ planarExpShearFrame i 0) := by
  rw [funext planarExpShearFrame_apply_zero]
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent

/-- Explicit Lie bracket formula `[v₀, v₁](x) = !₂[0, Real.exp (x 0)]` for `planarExpShearFrame`. -/
theorem mlieBracket_planarExpShearFrame_apply (x : EuclideanSpace ℝ (Fin 2)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (planarExpShearFrame 0) (planarExpShearFrame 1) x =
      !₂[0, Real.exp (x 0)] := by
  rw [congrFun (mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin 2))
    (V := planarExpShearFrame 0) (W := planarExpShearFrame 1)) x]
  change fderiv ℝ (planarExpShearFrame 1) x (planarExpShearFrame 0 x) -
    fderiv ℝ (planarExpShearFrame 0) x (planarExpShearFrame 1 x) = !₂[0, Real.exp (x 0)]
  have h0 : planarExpShearFrame 0 =
      fun _ : EuclideanSpace ℝ (Fin 2) ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
    ext y i; fin_cases i <;> rfl
  rw [planarExpShearFrame_zero_apply, h0,
    (hasFDerivAt_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) x).fderiv,
    zero_apply, sub_zero, planarExpShearFrame_one_eq_smul]
  have hd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (EuclideanSpace.proj (𝕜 := ℝ) 0 y) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
      (((Real.exp (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
      x := by
    have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (EuclideanSpace.proj (𝕜 := ℝ) 0 y))
        (Real.exp (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    exact hexp.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  rw [hd.fderiv]
  ext i
  fin_cases i <;> simp

/-- At `0`, the Lie bracket `[v₀, v₁](0)` of `planarExpShearFrame` is `!₂[0, 1] ≠ 0`. -/
theorem mlieBracket_planarExpShearFrame_zero_ne_zero :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (planarExpShearFrame 0) (planarExpShearFrame 1) 0 ≠ 0 := by
  rw [mlieBracket_planarExpShearFrame_apply]
  intro h
  have h1 : ((!₂[0, Real.exp ((0 : EuclideanSpace ℝ (Fin 2)) 0)] :
      EuclideanSpace ℝ (Fin 2)) 1) = (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp at h1

/-- **Sharpness of the commutativity hypothesis:** although `planarExpShearFrame` is `C^∞` and
coincides with the standard basis at `0`, no `OpenPartialHomeomorph` around `0` that is `C^2` on its
source with invertible derivative on its source (in particular, with `C^2` inverse) can carry both
fields of `planarExpShearFrame` to constant vectors on its source. -/
theorem not_exists_openPartialHomeomorph_planarExpShearFrame {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ¬ ∃ (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) W) (u₀ u₁ : W),
        0 ∈ φ.source ∧ ContDiffOn ℝ 2 φ φ.source ∧
        (∀ y ∈ φ.source, (fderiv ℝ φ y).IsInvertible) ∧
        (∀ y ∈ φ.source, fderiv ℝ φ y (planarExpShearFrame 0 y) = u₀) ∧
        ∀ y ∈ φ.source, fderiv ℝ φ y (planarExpShearFrame 1 y) = u₁ := by
  rintro ⟨φ, u₀, u₁, h0φ, hφ, hinv, hv₀, hv₁⟩
  exact mlieBracket_planarExpShearFrame_zero_ne_zero
    (mlieBracket_eq_zero_of_openPartialHomeomorph_fderiv_eq_const le_rfl hφ hinv hv₀ hv₁ h0φ)

end PlanarExamples

end Manifold
