module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DeRham.Algebra
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Interior
public import TauCeti.Geometry.Symplectic.Manifold.KodairaThurston
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.Volume

import TauCeti.Geometry.Manifold.DeRham.Sphere
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# De Rham Cohomology of Closed Symplectic Manifolds, Lefschetz Classes, and Sphere Obstructions

Building on `TauCeti`'s symplectic volume forms, oriented top-form integration, boundaryless
Stokes' theorem, and the graded de Rham cohomology algebra, this module establishes the global
cohomological obstructions and rigidity theorems of closed symplectic manifolds:

1. **Symplectic power classes and the cohomological Lefschetz operator**: for any closed smooth
   two-form $\sigma \in \Omega^2(M)$, all exterior powers $\sigma^{\wedge k}$ and normalized forms
   $\mathrm{vol}_{\sigma, k} = \frac{1}{k!}\,\sigma^{\wedge k}$ are closed, defining de Rham
   cohomology classes $[\sigma^{\wedge k}], [\mathrm{vol}_{\sigma, k}] \in H^{2k}_{\mathrm{dR}}(M)$
   with $[\mathrm{vol}_{\sigma, k}] = \frac{1}{k!}\,[\sigma^{\wedge k}]$. Right exterior
   multiplication $c \mapsto c \wedge [\sigma]$ defines the $\mathbb{R}$-linear cohomological
   Lefschetz operator $L_{\sigma, r} \colon H^r_{\mathrm{dR}}(M) \to H^{r + 2}_{\mathrm{dR}}(M)$,
   which steps $[\sigma^{\wedge k}]$ to $[\sigma^{\wedge (k + 1)}]$ and intertwines smooth
   pullbacks.
2. **Positivity of oriented symplectic volume integrals**: on a compact, nonempty smooth
   $2n$-manifold ($n \ge 1$) carrying a fiberwise nondegenerate smooth two-form $\sigma$ with its
   canonical symplectic orientation $\mathcal{O}_\sigma$, both
   $\int_{(M, \mathcal{O}_\sigma)} \mathrm{vol}_{\sigma, n} > 0$ and
   $\int_{(M, \mathcal{O}_\sigma)} \sigma^{\wedge n} > 0$.
3. **Even de Rham cohomology obstructions, sphere dichotomy, and conformal rigidity**: on a
   compact, nonempty, boundaryless Hausdorff smooth $2n$-manifold equipped with a symplectic form
   $\sigma$:
   - neither $\sigma^{\wedge k}$ nor $\mathrm{vol}_{\sigma, k}$ is exact for $1 \le k \le n$, and
     $[\sigma^{\wedge k}], [\mathrm{vol}_{\sigma, k}] \neq 0$ in $H^{2k}_{\mathrm{dR}}(M)$ for
     all $0 \le k \le n$, so $H^{2k}_{\mathrm{dR}}(M)$ is nontrivial;
   - when $n \ge 1$, $\sigma$ admits no smooth primitive ($\sigma \neq \pm d\lambda$), and no
     closed smooth $2n$-manifold with trivial $H^2_{\mathrm{dR}}(M)$ admits a symplectic form;
   - the unit sphere $S^{2n} \subseteq F$ of a $(2n + 1)$-dimensional real inner product space $F$
     admits no symplectic form for $n \ge 2$, whereas $S^2 \subseteq \mathbb{R}^3$ and the
     four-dimensional Kodaira--Thurston manifold carry symplectic forms with nonvanishing even
     de Rham power classes;
   - when $n \ge 1$, any smooth vector field $X$ satisfying $\mathcal{L}_X \sigma = c\,\sigma$ has
     $c = 0$, so $(M, \sigma)$ admits no smooth Liouville vector field.

## Main declarations

- `TauCeti.SmoothTwoForm.volumeForm_eq_smul_wedgePow`,
  `TauCeti.SmoothTwoForm.volumeForm_mem_closedForms`,
  `TauCeti.SmoothTwoForm.wedgePowClass`, `TauCeti.SmoothTwoForm.volumeFormClass`,
  `TauCeti.SmoothTwoForm.volumeFormClass_eq_smul_wedgePowClass`,
  `TauCeti.SmoothTwoForm.wedgePowClass_zero`, `TauCeti.SmoothTwoForm.wedgePowClass_one`.
- `TauCeti.deRhamCohomology.lefschetz`, `TauCeti.deRhamCohomology.lefschetz_wedgePowClass`,
  `TauCeti.deRhamCohomology.map_lefschetz`, `TauCeti.deRhamCohomology.map_lefschetz_apply`.
- `TauCeti.integralTopForm_pos_of_forall_pos`,
  `TauCeti.notMem_exactForms_of_integralTopForm_ne_zero`.
- `TauCeti.SmoothTwoForm.integralTopForm_volumeForm_eq_inv_factorial_mul`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm_pos`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_wedgePow_pos`.
- `TauCeti.SmoothTwoForm.IsSymplectic.wedgePow_top_notMem_exactForms`,
  `TauCeti.SmoothTwoForm.IsSymplectic.volumeForm_top_notMem_exactForms`,
  `TauCeti.SmoothTwoForm.IsSymplectic.wedgePow_notMem_exactForms`,
  `TauCeti.SmoothTwoForm.IsSymplectic.volumeForm_notMem_exactForms`,
  `TauCeti.SmoothTwoForm.IsSymplectic.wedgePowClass_ne_zero`,
  `TauCeti.SmoothTwoForm.IsSymplectic.volumeFormClass_ne_zero`,
  `TauCeti.SmoothTwoForm.IsSymplectic.nontrivial_deRhamCohomology_even`.
- `TauCeti.SmoothTwoForm.IsSymplectic.notMem_exactForms`,
  `TauCeti.SmoothTwoForm.IsSymplectic.ne_mextDerivₗ`,
  `TauCeti.SmoothTwoForm.IsSymplectic.ne_neg_mextDerivₗ`,
  `TauCeti.not_exists_isSymplectic_of_subsingleton_deRhamCohomology_two`.
- `TauCeti.not_exists_isSymplectic_sphere_of_two_le`,
  `TauCeti.not_isSymplectic_sphere_of_two_le`,
  `TauCeti.wedgePowClass_sphereAreaForm_one_ne_zero`,
  `TauCeti.nontrivial_deRhamCohomology_sphere_two`,
  `TauCeti.KodairaThurston.symplecticForm_notMem_exactForms`,
  `TauCeti.KodairaThurston.wedgePowClass_symplecticForm_ne_zero`,
  `TauCeti.KodairaThurston.volumeFormClass_symplecticForm_two_ne_zero`,
  `TauCeti.KodairaThurston.nontrivial_deRhamCohomology_even`.
- `TauCeti.SmoothTwoForm.IsSymplectic.eq_zero_of_mlieDerivForm_eq_smul`,
  `TauCeti.SmoothTwoForm.IsSymplectic.not_exists_smooth_isLiouvilleVectorField`.
-/

@[expose] public section

noncomputable section

open Metric Module Set
open scoped ContDiff Manifold EuclideanSpace

namespace TauCeti

/-! ### Symplectic power classes and the cohomological Lefschetz operator -/

namespace SmoothTwoForm

section PowerClasses

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- As a bundled smooth $2k$-form, $\mathrm{vol}_{\sigma, k}$ equals
$\frac{1}{k!}\,\sigma^{\wedge k}$. -/
theorem volumeForm_eq_smul_wedgePow (σ : SmoothTwoForm I M) (k : ℕ) :
    σ.volumeForm k = ((k.factorial : ℝ)⁻¹) • SmoothForm.wedgePow σ k := by
  apply Subtype.ext
  funext x
  rw [volumeForm_apply, Submodule.coe_smul, Pi.smul_apply, SmoothForm.wedgePow_apply]

/-- Every normalized volume form $\mathrm{vol}_{\sigma, k} = \frac{1}{k!}\,\sigma^{\wedge k}$ of a
closed smooth two-form $\sigma$ is closed. -/
theorem volumeForm_mem_closedForms (hσ : σ.IsClosed) (k : ℕ) :
    σ.volumeForm k ∈ closedForms I M (2 * k) :=
  SmoothForm.mem_closedForms_iff_isClosed.mpr (σ.isClosed_volumeForm hσ k)

/-- The de Rham cohomology class $[\sigma^{\wedge k}] \in H^{2k}_{\mathrm{dR}}(M)$ of the $k$-th
exterior power of a closed smooth two-form $\sigma$. -/
def wedgePowClass (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (k : ℕ) :
    deRhamCohomology I M (2 * k) :=
  deRhamCohomology.mk I (2 * k)
    ⟨SmoothForm.wedgePow σ k,
      SmoothForm.wedgePow_mem_closedForms (SmoothForm.mem_closedForms_iff_isClosed.mpr hσ) k⟩

/-- Definitional formula for `SmoothTwoForm.wedgePowClass`. -/
theorem wedgePowClass_def (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (k : ℕ) :
    σ.wedgePowClass hσ k = deRhamCohomology.mk I (2 * k)
      ⟨SmoothForm.wedgePow σ k,
        SmoothForm.wedgePow_mem_closedForms (SmoothForm.mem_closedForms_iff_isClosed.mpr hσ) k⟩ :=
  rfl

/-- The de Rham cohomology class $[\mathrm{vol}_{\sigma, k}] \in H^{2k}_{\mathrm{dR}}(M)$ of the
normalized $k$-th symplectic volume form
$\mathrm{vol}_{\sigma, k} = \frac{1}{k!}\,\sigma^{\wedge k}$ of a closed smooth two-form
$\sigma$. -/
def volumeFormClass (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (k : ℕ) :
    deRhamCohomology I M (2 * k) :=
  deRhamCohomology.mk I (2 * k) ⟨σ.volumeForm k, σ.volumeForm_mem_closedForms hσ k⟩

/-- Definitional formula for `SmoothTwoForm.volumeFormClass`. -/
theorem volumeFormClass_def (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (k : ℕ) :
    σ.volumeFormClass hσ k =
      deRhamCohomology.mk I (2 * k) ⟨σ.volumeForm k, σ.volumeForm_mem_closedForms hσ k⟩ :=
  rfl

/-- In de Rham cohomology, $[\mathrm{vol}_{\sigma, k}] = \frac{1}{k!}\,[\sigma^{\wedge k}]$. -/
theorem volumeFormClass_eq_smul_wedgePowClass (hσ : σ.IsClosed) (k : ℕ) :
    σ.volumeFormClass hσ k = ((k.factorial : ℝ)⁻¹) • σ.wedgePowClass hσ k := by
  rw [volumeFormClass_def, wedgePowClass_def, ← map_smul]
  congr 1
  exact Subtype.ext (volumeForm_eq_smul_wedgePow σ k)

/-- In degree zero, $[\sigma^{\wedge 0}]$ is the constant degree-zero class $[1]$. -/
@[simp, grind =]
theorem wedgePowClass_zero (hσ : σ.IsClosed) :
    σ.wedgePowClass hσ 0 = deRhamCohomology.const I M 1 := by
  apply (deRhamCohomologyZeroEquiv I M).injective
  ext x
  rw [wedgePowClass_def, deRhamCohomologyZeroEquiv_mk,
    deRhamCohomology.deRhamCohomologyZeroEquiv_const, LocallyConstant.coe_const,
    Function.const_apply, SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply]

/-- In degree zero, $[\mathrm{vol}_{\sigma, 0}]$ is the constant degree-zero class $[1]$. -/
@[simp, grind =]
theorem volumeFormClass_zero (hσ : σ.IsClosed) :
    σ.volumeFormClass hσ 0 = deRhamCohomology.const I M 1 := by
  rw [volumeFormClass_eq_smul_wedgePowClass, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    wedgePowClass_zero]

/-- In degree two, $[\sigma^{\wedge 1}]$ equals the de Rham class $[\sigma]$. -/
@[simp, grind =]
theorem wedgePowClass_one (hσ : σ.IsClosed) :
    σ.wedgePowClass hσ 1 =
      deRhamCohomology.mk I 2 ⟨σ, SmoothForm.mem_closedForms_iff_isClosed.mpr hσ⟩ := by
  rw [wedgePowClass_def]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  funext x
  ext v
  rw [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_succ,
    ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply, one_mul]
  rfl

/-- In degree two, $[\mathrm{vol}_{\sigma, 1}]$ equals the de Rham class $[\sigma]$. -/
@[simp, grind =]
theorem volumeFormClass_one (hσ : σ.IsClosed) :
    σ.volumeFormClass hσ 1 =
      deRhamCohomology.mk I 2 ⟨σ, SmoothForm.mem_closedForms_iff_isClosed.mpr hσ⟩ := by
  rw [volumeFormClass_eq_smul_wedgePowClass, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    wedgePowClass_one]

end PowerClasses

end SmoothTwoForm

namespace deRhamCohomology

section Lefschetz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **cohomological Lefschetz operator** $L_{\sigma, r} \colon H^r_{\mathrm{dR}}(M) \to
H^{r + 2}_{\mathrm{dR}}(M)$ associated to a closed smooth two-form $\sigma$, sending a de Rham
cohomology class $c$ to $c \wedge [\sigma]$. -/
def lefschetz (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (r : ℕ) :
    deRhamCohomology I M r →ₗ[ℝ] deRhamCohomology I M (r + 2) :=
  (wedge I M r 2).flip (mk I 2 ⟨σ, SmoothForm.mem_closedForms_iff_isClosed.mpr hσ⟩)

/-- Definitional formula for `deRhamCohomology.lefschetz`. -/
theorem lefschetz_def (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (r : ℕ) :
    lefschetz σ hσ r =
      (wedge I M r 2).flip (mk I 2 ⟨σ, SmoothForm.mem_closedForms_iff_isClosed.mpr hσ⟩) :=
  rfl

/-- Evaluation of `deRhamCohomology.lefschetz` as exterior multiplication on the right by
$[\sigma]$. -/
@[grind =]
theorem lefschetz_apply (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (r : ℕ)
    (c : deRhamCohomology I M r) :
    lefschetz σ hσ r c =
      wedge I M r 2 c (mk I 2 ⟨σ, SmoothForm.mem_closedForms_iff_isClosed.mpr hσ⟩) :=
  rfl

/-- On the de Rham class of a closed $r$-form $\varphi$, `lefschetz` produces the class of
$\varphi \wedge \sigma$. -/
@[simp]
theorem lefschetz_mk (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (r : ℕ)
    (φ : closedForms I M r) :
    lefschetz σ hσ r (mk I r φ) =
      mk I (r + 2) ⟨SmoothForm.wedge φ.val σ,
        SmoothForm.wedge_mem_closedForms φ.property
          (SmoothForm.mem_closedForms_iff_isClosed.mpr hσ)⟩ :=
  wedge_mk φ ⟨σ, SmoothForm.mem_closedForms_iff_isClosed.mpr hσ⟩

/-- Applying the cohomological Lefschetz operator $L_{\sigma, 2k}$ to $[\sigma^{\wedge k}]$ yields
$[\sigma^{\wedge (k + 1)}]$. -/
@[simp, grind =]
theorem lefschetz_wedgePowClass (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (k : ℕ) :
    lefschetz σ hσ (2 * k) (σ.wedgePowClass hσ k) = σ.wedgePowClass hσ (k + 1) := by
  rw [SmoothTwoForm.wedgePowClass_def, SmoothTwoForm.wedgePowClass_def, lefschetz_mk]
  congr 1
  exact Subtype.ext (SmoothForm.wedgePow_succ σ k).symm

section Naturality

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Smooth pullback on de Rham cohomology intertwines the cohomological Lefschetz operator:
$f^*(L_{\sigma, r}(c)) = L_{f^*\sigma, r}(f^*(c))$. -/
theorem map_lefschetz_apply (f : N → M) (hf : ContMDiff J I ∞ f)
    (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (r : ℕ) (c : deRhamCohomology I M r) :
    map f hf (r + 2) (lefschetz σ hσ r c) =
      lefschetz (SmoothForm.mpullback f hf σ) (hσ.mpullback f hf) r (map f hf r c) := by
  obtain ⟨φ, rfl⟩ := mk_surjective I r c
  rw [lefschetz_mk, map_mk, map_mk, lefschetz_mk]
  congr 1
  apply Subtype.ext
  rw [closedForms.coe_mpullback]
  exact (SmoothForm.mpullback_wedge f hf φ.val σ).trans
    (congrArg (fun ψ ↦ SmoothForm.wedge ψ (SmoothForm.mpullback f hf σ))
      (closedForms.coe_mpullback f hf r φ).symm)

/-- Linear-map naturality of `deRhamCohomology.lefschetz` under smooth pullback. -/
theorem map_lefschetz (f : N → M) (hf : ContMDiff J I ∞ f)
    (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) (r : ℕ) :
    (map f hf (r + 2)).comp (lefschetz σ hσ r) =
      (lefschetz (SmoothForm.mpullback f hf σ) (hσ.mpullback f hf) r).comp (map f hf r) :=
  LinearMap.ext (map_lefschetz_apply f hf σ hσ r)

end Naturality

end Lefschetz

end deRhamCohomology

/-! ### Top-form positivity and Stokes' theorem on closed manifolds -/

section ClosedManifoldStokes

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- On a compact, nonempty oriented smooth manifold of positive dimension $k \ge 1$, any smooth
top form $\eta$ that is strictly positive on every positively oriented tangent basis has strictly
positive canonical oriented integral $\int_{(M, o)} \eta > 0$. -/
theorem integralTopForm_pos_of_forall_pos [IsManifold I 1 M] [CompactSpace M] [Nonempty M]
    {k : ℕ} [NeZero k] (o : Manifold.Orientation I M (Fin k)) {η : SmoothForm I M ℝ k}
    (hη : ∀ x (c : Basis (Fin k) ℝ (TangentSpace I x)),
      c.orientation = o.orientationAt x → 0 < η.val x c) :
    0 < integralTopForm o η.val := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hdim : finrank ℝ (TangentSpace I x₀) = k :=
    (finrank_tangentSpace x₀).trans (o.card_eq.symm.trans (Fintype.card_fin k))
  let b₀ : Basis (Fin k) ℝ (TangentSpace I x₀) :=
    (Module.finBasisOfFinrankEq ℝ (TangentSpace I x₀) hdim).adjustToOrientation
      (o.orientationAt x₀)
  have hb₀ : b₀.orientation = o.orientationAt x₀ := Basis.orientation_adjustToOrientation _ _
  exact integralTopForm_pos o (η.isSmoothForm.of_le bot_le)
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    (fun x c hc ↦ (hη x c hc).le)
    ⟨x₀, b₀, hb₀, hη x₀ b₀ hb₀⟩

/-- On a compact, boundaryless Hausdorff smooth manifold, a smooth top form of positive degree
$k \ge 1$ with nonzero canonical oriented integral is not exact. -/
theorem notMem_exactForms_of_integralTopForm_ne_zero [BoundarylessManifold I M] [T2Space M]
    [IsManifold I ∞ M] [CompactSpace M] {k : ℕ} (_hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin k)) {η : SmoothForm I M ℝ k}
    (hη : integralTopForm o η.val ≠ 0) :
    η ∉ exactForms I M k :=
  fun hmem ↦ hη (integralTopForm_eq_zero_of_mem_exactForms o hmem)

end ClosedManifoldStokes

/-! ### Positivity of oriented symplectic volume integrals -/

namespace SmoothTwoForm

section VolumePositivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For any manifold orientation $o$ in top degree $2n$, the oriented integral of
$\mathrm{vol}_{\sigma, n}$ equals $\frac{1}{n!}$ times the oriented integral of
$\sigma^{\wedge n}$. -/
theorem integralTopForm_volumeForm_eq_inv_factorial_mul (σ : SmoothTwoForm I M) {n : ℕ}
    (o : Manifold.Orientation I M (Fin (2 * n))) :
    integralTopForm o (σ.volumeForm n).val =
      (n.factorial : ℝ)⁻¹ * integralTopForm o (SmoothForm.wedgePow σ n).val := by
  rw [volumeForm_eq_smul_wedgePow, Submodule.coe_smul, integralTopForm_smul]

variable [CompactSpace M] [Nonempty M] {σ : SmoothTwoForm I M} {n : ℕ}

/-- On a compact, nonempty smooth $2n$-manifold with $n \ge 1$, the oriented integral of the
symplectic volume form $\mathrm{vol}_{\sigma, n} = \frac{1}{n!}\,\sigma^{\wedge n}$ of a fiberwise
nondegenerate two-form $\sigma$ with respect to its canonical symplectic orientation
$\mathcal{O}_\sigma$ is strictly positive. -/
theorem IsNondegenerate.integralTopForm_volumeForm_pos (hσ : σ.IsNondegenerate)
    (hn : finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n) :
    0 < integralTopForm (hσ.volumeOrientation hn) (σ.volumeForm n).val := by
  have : NeZero (2 * n) := ⟨by omega⟩
  exact integralTopForm_pos_of_forall_pos (hσ.volumeOrientation hn)
    (fun _ c hc ↦ (hσ.orientation_eq_orientationAt_volumeOrientation_iff hn c).mp hc)

/-- On a compact, nonempty smooth $2n$-manifold with $n \ge 1$, the oriented integral of the top
exterior power $\sigma^{\wedge n}$ of a fiberwise nondegenerate two-form $\sigma$ with respect to
its canonical symplectic orientation $\mathcal{O}_\sigma$ is strictly positive. -/
theorem IsNondegenerate.integralTopForm_wedgePow_pos (hσ : σ.IsNondegenerate)
    (hn : finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n) :
    0 < integralTopForm (hσ.volumeOrientation hn) (SmoothForm.wedgePow σ n).val := by
  have hpos := hσ.integralTopForm_volumeForm_pos hn hn₀
  rw [integralTopForm_volumeForm_eq_inv_factorial_mul] at hpos
  exact pos_of_mul_pos_right hpos (inv_nonneg.mpr (Nat.cast_nonneg _))

end VolumePositivity

/-! ### Even de Rham cohomology obstructions and conformal rigidity on closed manifolds -/

section PrivateHelpers

private theorem wedgePow_cast_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {d a b : ℕ} (α : V [⋀^Fin d]→L[ℝ] ℝ) (hab : a = b)
    (u : Fin (d * a) → V) :
    α.wedgePow a u = α.wedgePow b (u ∘ Fin.cast (congrArg (d * ·) hab.symm)) := by
  subst hab
  rfl

private theorem wedgePow_add_apply_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {d : ℕ} (α : V [⋀^Fin d]→L[ℝ] ℝ) (k l : ℕ)
    (v : Fin (d * k + d * l) → V) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α.wedgePow k) (α.wedgePow l) v =
      α.wedgePow (k + l) (v ∘ Fin.cast (Nat.left_distrib d k l)) := by
  induction l with
  | zero =>
    rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right,
      ContinuousAlternatingMap.wedgePow_zero_apply, ContinuousLinearMap.mul_apply', mul_one]
    rfl
  | succ l ih =>
    rw [ContinuousAlternatingMap.wedgePow_succ α l]
    let μ := ContinuousLinearMap.mul ℝ ℝ
    have hassoc := (ContinuousAlternatingMap.pairedWedge_assoc μ μ μ μ
      μ.continuous₂ μ.continuous₂ μ.continuous₂ μ.continuous₂
      (fun a b c ↦ mul_assoc a b c) (α.wedgePow k) (α.wedgePow l) α
      (v ∘ Fin.cast (Nat.add_assoc (d * k) (d * l) d))).symm
    have hv : (v ∘ Fin.cast (Nat.add_assoc (d * k) (d * l) d)) ∘
        Fin.cast (Nat.add_assoc (d * k) (d * l) d).symm = v := by
      ext i; rfl
    rw [hv] at hassoc
    rw [hassoc]
    have hleft := ContinuousAlternatingMap.pairedWedge_apply_of_left_eq_smul_cast
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (Nat.left_distrib d k l) (1 : ℝ)
      (fun w ↦ by rw [one_smul]; exact ih w)
      α (v ∘ Fin.cast (Nat.add_assoc (d * k) (d * l) d))
    rw [hleft, one_smul, ← ContinuousAlternatingMap.wedgePow_succ,
      wedgePow_cast_apply α (Nat.add_assoc k l 1).symm]
    congr 1

private theorem wedge_wedgePow_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (φ : SmoothForm I M ℝ 2) (k l : ℕ) (x : M)
    (v : Fin (2 * k + 2 * l) → TangentSpace I x) :
    (SmoothForm.wedge (SmoothForm.wedgePow φ k) (SmoothForm.wedgePow φ l)).val x v =
      (SmoothForm.wedgePow φ (k + l)).val x (v ∘ Fin.cast (Nat.left_distrib 2 k l)) := by
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply]
  exact wedgePow_add_apply_linear (φ.val x) k l v

private theorem mem_exactForms_of_apply_eq_cast {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {a b : ℕ} (hab : a = b) {φ : SmoothForm I M ℝ a} {ψ : SmoothForm I M ℝ b}
    (hφψ : ∀ x (v : Fin a → TangentSpace I x), φ.val x v = ψ.val x (v ∘ Fin.cast hab.symm))
    (hφ : φ ∈ exactForms I M a) : ψ ∈ exactForms I M b := by
  subst hab
  have heq : φ = ψ := by
    apply Subtype.ext
    funext x
    ext v
    exact hφψ x v
  exact heq ▸ hφ

end PrivateHelpers

section ClosedSymplecticManifolds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M]
  {σ : SmoothTwoForm I M} {n : ℕ}

/-- On a compact, nonempty, boundaryless Hausdorff smooth $2n$-manifold ($n \ge 1$), the top
exterior power $\sigma^{\wedge n}$ of a symplectic form $\sigma$ is not exact. -/
theorem IsSymplectic.wedgePow_top_notMem_exactForms (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n) :
    SmoothForm.wedgePow σ n ∉ exactForms I M (2 * n) :=
  notMem_exactForms_of_integralTopForm_ne_zero (by omega)
    (hσ.isNondegenerate.volumeOrientation hn)
    (hσ.isNondegenerate.integralTopForm_wedgePow_pos hn hn₀).ne'

/-- On a compact, nonempty, boundaryless Hausdorff smooth $2n$-manifold ($n \ge 1$), the symplectic
volume form $\mathrm{vol}_{\sigma, n} = \frac{1}{n!}\,\sigma^{\wedge n}$ of a symplectic form
$\sigma$ is not exact. -/
theorem IsSymplectic.volumeForm_top_notMem_exactForms (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n) :
    σ.volumeForm n ∉ exactForms I M (2 * n) :=
  notMem_exactForms_of_integralTopForm_ne_zero (by omega)
    (hσ.isNondegenerate.volumeOrientation hn)
    (hσ.isNondegenerate.integralTopForm_volumeForm_pos hn hn₀).ne'

/-- On a compact, nonempty, boundaryless Hausdorff smooth $2n$-manifold, for every integer $k$
with $1 \le k \le n$, the exterior power $\sigma^{\wedge k}$ of a symplectic form $\sigma$ is not
an exact $2k$-form. -/
theorem IsSymplectic.wedgePow_notMem_exactForms (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) {k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    SmoothForm.wedgePow σ k ∉ exactForms I M (2 * k) := by
  intro hexact
  have hprod : SmoothForm.wedge (SmoothForm.wedgePow σ k) (SmoothForm.wedgePow σ (n - k)) ∈
      exactForms I M (2 * k + 2 * (n - k)) :=
    SmoothForm.wedge_mem_exactForms_of_left_mem hexact
      (SmoothForm.wedgePow_mem_closedForms
        (SmoothForm.mem_closedForms_iff_isClosed.mpr hσ.isClosed) (n - k))
  have hdeg : 2 * k + 2 * (n - k) = 2 * n := by omega
  have htop : SmoothForm.wedgePow σ n ∈ exactForms I M (2 * n) := by
    refine mem_exactForms_of_apply_eq_cast hdeg (fun x v ↦ ?_) hprod
    rw [wedge_wedgePow_apply, SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply,
      wedgePow_cast_apply (σ.val x) (Nat.add_sub_of_le hkn)]
    congr 1
  exact hσ.wedgePow_top_notMem_exactForms hn (hk₁.trans hkn) htop

/-- On a compact, nonempty, boundaryless Hausdorff smooth $2n$-manifold, for every integer $k$
with $1 \le k \le n$, the normalized form $\mathrm{vol}_{\sigma, k} =
\frac{1}{k!}\,\sigma^{\wedge k}$ of a symplectic form $\sigma$ is not an exact $2k$-form. -/
theorem IsSymplectic.volumeForm_notMem_exactForms (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) {k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    σ.volumeForm k ∉ exactForms I M (2 * k) := by
  intro hexact
  have hsmul := Submodule.smul_mem (exactForms I M (2 * k)) (k.factorial : ℝ) hexact
  rw [volumeForm_eq_smul_wedgePow, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), one_smul] at hsmul
  exact hσ.wedgePow_notMem_exactForms hn hk₁ hkn hsmul

/-- On a closed symplectic $2n$-manifold, the exterior-power cohomology class
$[\sigma^{\wedge k}] \in H^{2k}_{\mathrm{dR}}(M)$ is nonzero for every $0 \le k \le n$. -/
theorem IsSymplectic.wedgePowClass_ne_zero (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) {k : ℕ} (hkn : k ≤ n) :
    σ.wedgePowClass hσ.isClosed k ≠ 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [wedgePowClass_zero]
    intro h0
    exact one_ne_zero (deRhamCohomology.const_injective (I := I) (M := M)
      (h0.trans (map_zero (deRhamCohomology.const I M)).symm))
  · rw [wedgePowClass_def, ne_eq, deRhamCohomology.mk_eq_zero_iff]
    exact hσ.wedgePow_notMem_exactForms hn (Nat.one_le_iff_ne_zero.mpr hk0) hkn

/-- On a closed symplectic $2n$-manifold, the normalized volume-form cohomology class
$[\mathrm{vol}_{\sigma, k}] \in H^{2k}_{\mathrm{dR}}(M)$ is nonzero for every $0 \le k \le n$. -/
theorem IsSymplectic.volumeFormClass_ne_zero (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) {k : ℕ} (hkn : k ≤ n) :
    σ.volumeFormClass hσ.isClosed k ≠ 0 := by
  rw [volumeFormClass_eq_smul_wedgePowClass]
  exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero))
    (hσ.wedgePowClass_ne_zero hn hkn)

/-- Every even de Rham cohomology group $H^{2k}_{\mathrm{dR}}(M)$ ($0 \le k \le n$) of a closed
symplectic $2n$-manifold is nontrivial. -/
theorem IsSymplectic.nontrivial_deRhamCohomology_even (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) {k : ℕ} (hkn : k ≤ n) :
    Nontrivial (deRhamCohomology I M (2 * k)) :=
  ⟨⟨σ.wedgePowClass hσ.isClosed k, 0, hσ.wedgePowClass_ne_zero hn hkn⟩⟩

/-- On a closed symplectic $2n$-manifold of positive dimension ($n \ge 1$), the symplectic form
$\sigma$ is not exact. -/
theorem IsSymplectic.notMem_exactForms (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n) :
    σ ∉ exactForms I M 2 := by
  intro hexact
  have h0 : σ.wedgePowClass hσ.isClosed 1 = 0 := by
    rw [wedgePowClass_one, deRhamCohomology.mk_eq_zero_iff]
    exact hexact
  exact hσ.wedgePowClass_ne_zero hn hn₀ h0

/-- On a closed symplectic $2n$-manifold of positive dimension ($n \ge 1$), $\sigma$ admits no
smooth primitive one-form $\lambda$ with $\sigma = d\lambda$. -/
theorem IsSymplectic.ne_mextDerivₗ (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n) (φ : SmoothForm I M ℝ 1) :
    σ ≠ mextDerivₗ I 1 φ := by
  rintro rfl
  exact hσ.notMem_exactForms hn hn₀
    (by rw [exactForms_succ]; exact LinearMap.mem_range_self _ φ)

/-- On a closed symplectic $2n$-manifold of positive dimension ($n \ge 1$), $\sigma$ admits no
smooth primitive one-form $\lambda$ with $\sigma = -d\lambda$. -/
theorem IsSymplectic.ne_neg_mextDerivₗ (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n) (φ : SmoothForm I M ℝ 1) :
    σ ≠ -mextDerivₗ I 1 φ := by
  intro hneg
  rw [← map_neg] at hneg
  exact hσ.ne_mextDerivₗ hn hn₀ (-φ) hneg

/-- **Conformal rigidity on closed symplectic manifolds**: if $M$ is a compact, nonempty,
boundaryless Hausdorff smooth $2n$-manifold ($n \ge 1$) with symplectic form $\sigma$, and $X$ is
a smooth vector field satisfying $\mathcal{L}_X \sigma = c\,\sigma$, then $c = 0$. -/
theorem IsSymplectic.eq_zero_of_mlieDerivForm_eq_smul (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) {c : ℝ}
    (hX : mlieDerivForm X σ.val = c • σ.val) : c = 0 := by
  by_contra hc
  have hd : mextDeriv (σ.interiorₗ X).val = c • σ.val := by
    rw [coe_interiorₗ,
      ← SmoothForm.mlieDerivForm_eq_mextDeriv_interior (X.contMDiff.mdifferentiable (by simp))
        hσ.isClosed,
      hX]
  have hprim : σ = mextDerivₗ I 1 (c⁻¹ • σ.interiorₗ X) := by
    apply Subtype.ext
    rw [map_smul, Submodule.coe_smul, mextDerivₗ_apply, hd, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  exact hσ.ne_mextDerivₗ hn hn₀ (c⁻¹ • σ.interiorₗ X) hprim

/-- A compact, nonempty, boundaryless Hausdorff smooth $2n$-manifold ($n \ge 1$) with symplectic
form $\sigma$ admits no smooth Liouville vector field. -/
theorem IsSymplectic.not_exists_smooth_isLiouvilleVectorField (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n) :
    ¬ ∃ Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯, IsLiouvilleVectorField σ.val Z := by
  rintro ⟨Z, hZ⟩
  rw [isLiouvilleVectorField_iff] at hZ
  have h1 : (1 : ℝ) = 0 := hσ.eq_zero_of_mlieDerivForm_eq_smul hn hn₀ Z
    (by rw [hZ, one_smul])
  exact one_ne_zero h1

end ClosedSymplecticManifolds

end SmoothTwoForm

/-! ### Second-cohomology obstruction, even-sphere dichotomy, and Kodaira--Thurston witness -/

section SecondCohomologyObstruction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M] {n : ℕ}

/-- No compact, nonempty, boundaryless Hausdorff smooth $2n$-manifold ($n \ge 1$) with trivial
second de Rham cohomology $H^2_{\mathrm{dR}}(M)$ admits a symplectic form. -/
theorem not_exists_isSymplectic_of_subsingleton_deRhamCohomology_two
    [Subsingleton (deRhamCohomology I M 2)]
    (hn : finrank ℝ E = 2 * n) (hn₀ : 1 ≤ n) :
    ¬ ∃ σ : SmoothTwoForm I M, σ.IsSymplectic := by
  rintro ⟨σ, hσ⟩
  have hnt : Nontrivial (deRhamCohomology I M (2 * 1)) :=
    hσ.nontrivial_deRhamCohomology_even hn hn₀
  exact false_of_nontrivial_of_subsingleton (deRhamCohomology I M 2)

end SecondCohomologyObstruction

section EvenSpheres

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  [Fact (finrank ℝ F = 2 * n + 1)]

/-- For every $n \ge 2$ and every $(2n + 1)$-dimensional real inner product space $F$, the unit
sphere $S^{2n} \subseteq F$ admits no symplectic form. -/
theorem not_exists_isSymplectic_sphere_of_two_le (hn : 2 ≤ n) :
    ¬ ∃ σ : SmoothTwoForm (𝓡 (2 * n)) (sphere (0 : F) 1), σ.IsSymplectic := by
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ (2 * n)
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ F = 2 * n + 1)
  have : Nonempty (sphere (0 : F) 1) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have : Subsingleton (deRhamCohomology (𝓡 (2 * n)) (sphere (0 : F) 1) 2) :=
    subsingleton_deRhamCohomology_sphere (by omega) (by omega)
  exact not_exists_isSymplectic_of_subsingleton_deRhamCohomology_two finrank_euclideanSpace_fin
    (by omega)

/-- For every $n \ge 2$, no smooth two-form on the unit sphere $S^{2n} \subseteq F$ of a
$(2n + 1)$-dimensional real inner product space $F$ is symplectic. -/
theorem not_isSymplectic_sphere_of_two_le (hn : 2 ≤ n)
    (σ : SmoothTwoForm (𝓡 (2 * n)) (sphere (0 : F) 1)) :
    ¬ σ.IsSymplectic :=
  fun hσ ↦ not_exists_isSymplectic_sphere_of_two_le hn ⟨σ, hσ⟩

end EvenSpheres

section TwoSphereWitness

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- On $S^2 \subseteq \mathbb{R}^3$, the de Rham class $[\sigma_{S^2}] \in H^2_{\mathrm{dR}}(S^2)$
of the symplectic area form is nonzero. -/
theorem wedgePowClass_sphereAreaForm_one_ne_zero :
    sphereAreaForm.wedgePowClass isSymplectic_sphereAreaForm.isClosed 1 ≠ 0 := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  exact isSymplectic_sphereAreaForm.wedgePowClass_ne_zero (n := 1) finrank_euclideanSpace_fin le_rfl

/-- The second de Rham cohomology $H^2_{\mathrm{dR}}(S^2)$ of $S^2 \subseteq \mathbb{R}^3$ is
nontrivial. -/
theorem nontrivial_deRhamCohomology_sphere_two :
    Nontrivial (deRhamCohomology (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2) :=
  ⟨⟨_, 0, wedgePowClass_sphereAreaForm_one_ne_zero⟩⟩

end TwoSphereWitness

namespace KodairaThurston

/-- On the compact four-dimensional Kodaira--Thurston manifold ($n = 2$), the canonical symplectic
form $\omega_{\mathrm{KT}}$ is not exact. -/
theorem symplecticForm_notMem_exactForms :
    symplecticForm ∉ exactForms 𝓘(ℝ, Cover) KodairaThurston 2 :=
  isSymplectic_symplecticForm.notMem_exactForms (n := 2) Cover.finrank_eq (by omega)

/-- On the Kodaira--Thurston manifold, the exterior-power cohomology classes
$[\omega_{\mathrm{KT}}^{\wedge k}] \in H^{2k}_{\mathrm{dR}}(\mathrm{KT})$ are nonzero for all
$k \le 2$ ($k = 0, 1, 2$). -/
theorem wedgePowClass_symplecticForm_ne_zero {k : ℕ} (hk : k ≤ 2) :
    symplecticForm.wedgePowClass isSymplectic_symplecticForm.isClosed k ≠ 0 :=
  isSymplectic_symplecticForm.wedgePowClass_ne_zero (n := 2) Cover.finrank_eq hk

/-- On the Kodaira--Thurston manifold, the top symplectic volume class
$[\mathrm{vol}_{\omega_{\mathrm{KT}}, 2}] \in H^4_{\mathrm{dR}}(\mathrm{KT})$ is nonzero. -/
theorem volumeFormClass_symplecticForm_two_ne_zero :
    symplecticForm.volumeFormClass isSymplectic_symplecticForm.isClosed 2 ≠ 0 :=
  isSymplectic_symplecticForm.volumeFormClass_ne_zero (n := 2) Cover.finrank_eq le_rfl

/-- All even de Rham cohomology groups $H^{2k}_{\mathrm{dR}}(\mathrm{KT})$ ($k \le 2$, i.e.
$H^0, H^2, H^4$) of the Kodaira--Thurston manifold are nontrivial. -/
theorem nontrivial_deRhamCohomology_even {k : ℕ} (hk : k ≤ 2) :
    Nontrivial (deRhamCohomology 𝓘(ℝ, Cover) KodairaThurston (2 * k)) :=
  isSymplectic_symplecticForm.nontrivial_deRhamCohomology_even (n := 2) Cover.finrank_eq hk

end KodairaThurston

end TauCeti
