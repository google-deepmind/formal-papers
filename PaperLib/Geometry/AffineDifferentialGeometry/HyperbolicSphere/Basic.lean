module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.DivisibleCone
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Alternating.Curry
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.CompactSupport
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Hyperbolic Affine Spheres and Blaschke Volume-Form Normalization

Hyperbolic affine spheres on smooth Riemannian manifolds, Blaschke volume-form normalization,
covariant-derivative pullback along diffeomorphisms, `GL(ℝ, V)` and Riemannian-isometry
invariance, smooth factorization through embedded spheres, and algebraic/volume-normalized Legendre
duality.

## Main declarations

- `TauCeti.IsHyperbolicAffineSphere`, `TauCeti.IsBlaschkeNormalized`,
  `TauCeti.pullbackCovariantDerivative`.
- `TauCeti.IsHyperbolicAffineSphere.conormal_imm`,
  `TauCeti.IsHyperbolicAffineSphere.imm_ne_zero`,
  `TauCeti.IsHyperbolicAffineSphere.conormal_ne_zero`,
  `TauCeti.IsHyperbolicAffineSphere.existsUnique_decomp`,
  `TauCeti.IsHyperbolicAffineSphere.comp_cle`, `TauCeti.IsHyperbolicAffineSphere.homothety`,
  `TauCeti.IsHyperbolicAffineSphere.comp_gl`,
  `TauCeti.IsHyperbolicAffineSphere.comp_unimodularGL`,
  `TauCeti.IsHyperbolicAffineSphere.legendreDual`,
  `TauCeti.IsHyperbolicAffineSphere.volumeNormalizedLegendreDual`,
  `TauCeti.IsHyperbolicAffineSphere.comp_riemannianIsometry`.
- `TauCeti.contMDiff_of_comp_imm`, `TauCeti.conormal_and_inner_eq_of_imm_comp`,
  `TauCeti.mpullback_diffeo_symm_apply`, `TauCeti.pullbackCovariantDerivative_apply`,
  `TauCeti.contMDiff_pullbackCovariantDerivative`,
  `TauCeti.isTorsionFree_pullbackCovariantDerivative`,
  `TauCeti.trace_pullbackCovariantDerivative_difference`.
- `TauCeti.isBlaschkeNormalized_of_exists_orthonormalBasis`, `TauCeti.abs_eval_smul_blaschke`,
  `TauCeti.IsBlaschkeNormalized.comp_riemannianIsometry`,
  `TauCeti.IsBlaschkeNormalized.comp_unimodularGL`, `TauCeti.IsBlaschkeNormalized.comp_gl`,
  `TauCeti.IsBlaschkeNormalized.legendreDual`,
  `TauCeti.IsBlaschkeNormalized.volumeNormalizedLegendreDual`.

## References

* Charles Reid, *Limits of Convex Projective Surfaces and Finsler Metrics*, arXiv:2309.10290
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Filter Function Manifold Module Set
open scoped Bundle ContDiff Manifold Matrix Submodule

namespace TauCeti

/-! ### Hyperbolic affine spheres and Blaschke volume-form normalization -/

section HyperbolicAffineSpheres

/-- A triple `(f, ν, lam)` is a *hyperbolic affine sphere* on a smooth Riemannian `n`-manifold `M`
in `V` (with affine normal `ξ p = lam • f p` and Blaschke metric `⟪·, ·⟫`). -/
@[mk_iff]
structure IsHyperbolicAffineSphere (n : ℕ) {M V : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : M → V) (ν : M → StrongDual ℝ V) (lam : ℝ) : Prop where
  /-- The hyperbolic mean-curvature parameter `lam` is strictly positive. -/
  lam_pos : 0 < lam
  /-- The immersion `f : M → V` is smooth (`C^∞`). -/
  contMDiff_imm : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ f
  /-- The conormal map `ν : M → StrongDual ℝ V` is smooth (`C^∞`). -/
  contMDiff_conormal : ContMDiff (𝓡 n) 𝓘(ℝ, StrongDual ℝ V) ∞ ν
  /-- The differential `mvfderiv (𝓡 n) f p` is injective at every point `p : M`. -/
  injective_mvfderiv : ∀ p : M, Injective (mvfderiv (𝓡 n) f p)
  /-- The tangent image and affine-normal line `ℝ ∙ (lam • f p)` are complementary subspaces. -/
  isCompl_range_span :
    ∀ p : M, IsCompl (LinearMap.range (mvfderiv (𝓡 n) f p).toLinearMap) (ℝ ∙ (lam • f p))
  /-- The conormal functional `ν p` annihilates the tangent image `df_p(T_p M)`. -/
  conormal_mvfderiv : ∀ (p : M) (X : TangentSpace (𝓡 n) p), ν p (mvfderiv (𝓡 n) f p X) = 0
  /-- The conormal functional pairs with the affine normal `lam • f p` to `1`. -/
  conormal_affineNormal : ∀ p : M, ν p (lam • f p) = 1
  /-- The differential of `ν` pairs with `df` to the negative Blaschke inner product. -/
  dconormal_df : ∀ (p : M) (X Y : TangentSpace (𝓡 n) p),
    (mvfderiv (𝓡 n) ν p X) (mvfderiv (𝓡 n) f p Y) = -inner ℝ X Y
  /-- The differential of `ν` annihilates the affine normal `lam • f p`. -/
  dconormal_affineNormal : ∀ (p : M) (X : TangentSpace (𝓡 n) p),
    (mvfderiv (𝓡 n) ν p X) (lam • f p) = 0
  /-- Existence of smooth torsion-free primal and dual Blaschke connections satisfying the primal
  and dual Gauss equations and trace-zero apolarity. -/
  exists_connections :
    ∃ (cov covBar : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _)),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      CovariantDerivative.ContMDiffCovariantDerivative covBar ∞ ∧
      cov.IsTorsionFree ∧ covBar.IsTorsionFree ∧
      (∀ (Y : Π x : M, TangentSpace (𝓡 n) x), CMDiff ∞ (T% Y) →
        ∀ (p : M) (X : TangentSpace (𝓡 n) p),
          mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) f q (Y q)) p X =
            mvfderiv (𝓡 n) f p (cov Y p X) + inner ℝ X (Y p) • (lam • f p)) ∧
      (∀ (Y : Π x : M, TangentSpace (𝓡 n) x), CMDiff ∞ (T% Y) →
        ∀ (p : M) (X : TangentSpace (𝓡 n) p),
          mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) ν q (Y q)) p X =
            mvfderiv (𝓡 n) ν p (covBar Y p X) + (lam * inner ℝ X (Y p)) • ν p) ∧
      (∀ (p : M) (X : TangentSpace (𝓡 n) p), LinearMap.trace ℝ (TangentSpace (𝓡 n) p)
        (((cov.difference covBar p).flip X).toLinearMap) = 0)

variable {n : ℕ} {M V : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma mvfderiv_comp_clm_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {f : M → V} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ f) (p : M)
    (X : TangentSpace (𝓡 n) p) : mvfderiv (𝓡 n) (L ∘ f) p X = L (mvfderiv (𝓡 n) f p X) :=
  L.mvfderiv_comp_apply ((hf.contMDiffAt (x := p)).mdifferentiableAt (by simp)) X

private lemma mdiffAt_mvfderiv_apply [IsManifold (𝓡 n) ∞ M] {f : M → V}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ f) {Y : Π x : M, TangentSpace (𝓡 n) x} (hY : CMDiff ∞ (T% Y))
    (p : M) : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) (fun q ↦ mvfderiv (𝓡 n) f q (Y q)) p :=
  (((hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hY) p).mdifferentiableAt (by simp)

variable [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]

/-- Blaschke volume-form normalization of `(f, lam)` on `M` relative to `vol`. -/
def IsBlaschkeNormalized (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (f : M → V) (lam : ℝ) : Prop :=
  ∀ (p : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p)),
    |vol (Fin.snoc (fun i ↦ mvfderiv (𝓡 n) f p (e i)) (lam • f p))| = 1

/-- Unfolded characterization of `IsBlaschkeNormalized vol f lam`. -/
@[simp, grind =] lemma isBlaschkeNormalized_iff
    (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (f : M → V) (lam : ℝ) :
    IsBlaschkeNormalized vol f lam ↔
      ∀ (p : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p)),
        |vol (Fin.snoc (fun i ↦ mvfderiv (𝓡 n) f p (e i)) (lam • f p))| = 1 := Iff.rfl

section SphereBasic

variable [IsManifold (𝓡 n) ∞ M] {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}

/-- The conormal functional evaluates on the immersion to `lam⁻¹`. -/
theorem IsHyperbolicAffineSphere.conormal_imm (hS : IsHyperbolicAffineSphere n f ν lam) (p : M) :
    ν p (f p) = lam⁻¹ :=
  eq_inv_of_mul_eq_one_right (by simpa [map_smul, smul_eq_mul] using hS.conormal_affineNormal p)

/-- The immersion of a hyperbolic affine sphere never vanishes. -/
theorem IsHyperbolicAffineSphere.imm_ne_zero (hS : IsHyperbolicAffineSphere n f ν lam) (p : M) :
    f p ≠ 0 := fun h0 ↦ (inv_ne_zero hS.lam_pos.ne') (by simpa [h0] using (hS.conormal_imm p).symm)

/-- The conormal map of a hyperbolic affine sphere never vanishes. -/
theorem IsHyperbolicAffineSphere.conormal_ne_zero (hS : IsHyperbolicAffineSphere n f ν lam)
    (p : M) : ν p ≠ 0 :=
  fun h0 ↦ (zero_ne_one (α := ℝ)) (by simpa [h0] using hS.conormal_affineNormal p)

/-- Unique decomposition of any ambient vector `w : V` into a tangent component `df_p(X)` and the
affine-normal component `ν p w • (lam • f p)`. -/
theorem IsHyperbolicAffineSphere.existsUnique_decomp (hS : IsHyperbolicAffineSphere n f ν lam)
    (p : M) (w : V) :
    ∃! X : TangentSpace (𝓡 n) p, mvfderiv (𝓡 n) f p X + ν p w • (lam • f p) = w := by
  obtain ⟨_, ⟨X, rfl⟩, _, hy, rfl⟩ := Submodule.mem_sup.mp
    (show w ∈ _ ⊔ _ by rw [(hS.isCompl_range_span p).sup_eq_top]; trivial)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hc : ν p (mvfderiv (𝓡 n) f p X + c • (lam • f p)) = c := by
    rw [map_add, hS.conormal_mvfderiv, zero_add, map_smul, hS.conormal_affineNormal, smul_eq_mul,
      mul_one]
  exact ⟨X, by simp only [ContinuousLinearMap.coe_coe, hc], fun X' hX' ↦ hS.injective_mvfderiv p
    (add_right_cancel (by simpa only [ContinuousLinearMap.coe_coe, hc] using hX'))⟩

/-- Pushforward of a hyperbolic affine sphere by a continuous linear equivalence `e : V ≃L[ℝ] W`. -/
theorem IsHyperbolicAffineSphere.comp_cle {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hS : IsHyperbolicAffineSphere n f ν lam) (e : V ≃L[ℝ] W) :
    IsHyperbolicAffineSphere n (e ∘ f) (fun p ↦ (ν p).comp e.symm.toContinuousLinearMap) lam := by
  let eD := ContinuousLinearEquiv.arrowCongr e (ContinuousLinearEquiv.refl ℝ ℝ)
  have hν : (fun p ↦ (ν p).comp e.symm.toContinuousLinearMap) = eD ∘ ν := rfl
  have hdf : ∀ p X, mvfderiv (𝓡 n) (e ∘ f) p X = e (mvfderiv (𝓡 n) f p X) :=
    mvfderiv_comp_clm_eq e.toContinuousLinearMap hS.contMDiff_imm
  have hdν : ∀ p X, mvfderiv (𝓡 n) (eD ∘ ν) p X = eD (mvfderiv (𝓡 n) ν p X) :=
    mvfderiv_comp_clm_eq eD.toContinuousLinearMap hS.contMDiff_conormal
  obtain ⟨cov, covBar, hsm, hsmBar, htf, htfBar, hG, hGBar, hap⟩ := hS.exists_connections
  refine ⟨hS.lam_pos, (e.contDiff.contMDiff (n := ∞)).comp hS.contMDiff_imm,
    hν ▸ (eD.contDiff.contMDiff (n := ∞)).comp hS.contMDiff_conormal,
    fun p X₁ X₂ h ↦ hS.injective_mvfderiv p (e.injective (by simpa [hdf] using h)), fun p ↦ ?_,
    fun p X ↦ by
      rw [hdf]; change ν p (e.symm (e (mvfderiv (𝓡 n) f p X))) = 0
      rw [e.symm_apply_apply, hS.conormal_mvfderiv],
    fun p ↦ by
      change ν p (e.symm (lam • e (f p))) = 1
      rw [map_smul, e.symm_apply_apply, hS.conormal_affineNormal],
    fun p X Y ↦ by
      rw [hν, hdν, hdf]; change (mvfderiv (𝓡 n) ν p X) (e.symm (e (mvfderiv (𝓡 n) f p Y))) = _
      rw [e.symm_apply_apply, hS.dconormal_df],
    fun p X ↦ by
      rw [hν, hdν]; change (mvfderiv (𝓡 n) ν p X) (e.symm (lam • e (f p))) = 0
      rw [map_smul, e.symm_apply_apply, hS.dconormal_affineNormal],
    cov, covBar, hsm, hsmBar, htf, htfBar,
    fun Y hY p X ↦ by
      rw [show (fun q ↦ mvfderiv (𝓡 n) (e ∘ f) q (Y q)) = e.toContinuousLinearMap ∘
        fun q ↦ mvfderiv (𝓡 n) f q (Y q) from funext fun q ↦ hdf q (Y q),
        e.toContinuousLinearMap.mvfderiv_comp_apply (mdiffAt_mvfderiv_apply hS.contMDiff_imm hY p),
        hG Y hY p X, map_add, map_smul, map_smul, ContinuousLinearEquiv.coe_coe, hdf]; rfl,
    fun Y hY p X ↦ by
      rw [hν, show (fun q ↦ mvfderiv (𝓡 n) (eD ∘ ν) q (Y q)) = eD.toContinuousLinearMap ∘
        fun q ↦ mvfderiv (𝓡 n) ν q (Y q) from funext fun q ↦ hdν q (Y q),
        eD.toContinuousLinearMap.mvfderiv_comp_apply
          (mdiffAt_mvfderiv_apply hS.contMDiff_conormal hY p),
        hGBar Y hY p X, map_add, map_smul, ContinuousLinearEquiv.coe_coe, hdν]; rfl, hap⟩
  rw [show LinearMap.range (mvfderiv (𝓡 n) (e ∘ f) p).toLinearMap =
      (LinearMap.range (mvfderiv (𝓡 n) f p).toLinearMap).map e.toLinearEquiv.toLinearMap by
      ext w; simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe, hdf]
      exact ⟨fun ⟨X, hX⟩ ↦ ⟨_, ⟨X, rfl⟩, hX⟩, fun ⟨_, ⟨X, rfl⟩, hX⟩ ↦ ⟨X, hX⟩⟩,
    show (ℝ ∙ (lam • (e ∘ f) p)) = (ℝ ∙ (lam • f p)).map e.toLinearEquiv.toLinearMap by
      rw [Submodule.map_span, image_singleton]; simp [map_smul], isCompl_iff, disjoint_iff,
    codisjoint_iff]
  exact ⟨by rw [← Submodule.map_inf _ e.injective, (hS.isCompl_range_span p).disjoint.eq_bot,
      Submodule.map_bot], by rw [← Submodule.map_sup, (hS.isCompl_range_span p).codisjoint.eq_top,
      Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]⟩

/-- Positive homothety `(c • f, c⁻¹ • ν, lam)` of a hyperbolic affine sphere. -/
theorem IsHyperbolicAffineSphere.homothety (hS : IsHyperbolicAffineSphere n f ν lam) {c : ℝ}
    (hc : 0 < c) : IsHyperbolicAffineSphere n (fun p ↦ c • f p) (fun p ↦ c⁻¹ • ν p) lam := by
  let e : V ≃L[ℝ] V := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  have he : ∀ w : V, e.symm w = c⁻¹ • w := fun w ↦
    e.injective (by rw [e.apply_symm_apply]; exact (smul_inv_smul₀ hc.ne' w).symm)
  simpa only [show e ∘ f = fun p ↦ c • f p from rfl,
    show (fun p ↦ (ν p).comp e.symm.toContinuousLinearMap) = fun p ↦ c⁻¹ • ν p by
      ext p w; simp [he]] using hS.comp_cle e

/-- Pushforward of a hyperbolic affine sphere by `g ∈ GL(ℝ, V)` with contragredient conormal. -/
theorem IsHyperbolicAffineSphere.comp_gl [FiniteDimensional ℝ V]
    (hS : IsHyperbolicAffineSphere n f ν lam) (g : LinearMap.GeneralLinearGroup ℝ V) :
    IsHyperbolicAffineSphere n (fun p ↦ g • f p) (fun p ↦ contragredientGLHom V g • ν p) lam :=
  hS.comp_cle (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ V g).toContinuousLinearEquiv

/-- Unimodularly rescaled `GL(ℝ, V)` pushforward of a hyperbolic affine sphere. -/
theorem IsHyperbolicAffineSphere.comp_unimodularGL [FiniteDimensional ℝ V]
    (hS : IsHyperbolicAffineSphere n f ν lam) (g : LinearMap.GeneralLinearGroup ℝ V) :
    IsHyperbolicAffineSphere n (fun p ↦ unimodularScale n g • (g • f p))
      (fun p ↦ (unimodularScale n g)⁻¹ • (contragredientGLHom V g • ν p)) lam :=
  (hS.comp_gl g).homothety (unimodularScale_pos n g)

/-- **Algebraic Legendre Duality**: `(ν, ι ∘ f, lam)` is a hyperbolic affine sphere in `V*`. -/
theorem IsHyperbolicAffineSphere.legendreDual (hS : IsHyperbolicAffineSphere n f ν lam) :
    IsHyperbolicAffineSphere n ν (fun p ↦ NormedSpace.inclusionInDoubleDual ℝ V (f p)) lam := by
  let ι : V →L[ℝ] StrongDual ℝ (StrongDual ℝ V) := NormedSpace.inclusionInDoubleDual ℝ V
  have hdι : ∀ p X, mvfderiv (𝓡 n) (fun q ↦ ι (f q)) p X = ι (mvfderiv (𝓡 n) f p X) :=
    mvfderiv_comp_clm_eq ι hS.contMDiff_imm
  have hdν_f : ∀ p X, (mvfderiv (𝓡 n) ν p X) (f p) = 0 := fun p X ↦ by
    have h := hS.dconormal_affineNormal p X
    rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hS.lam_pos.ne'
  obtain ⟨cov, covBar, hsm, hsmBar, htf, htfBar, hG, hGBar, hap⟩ := hS.exists_connections
  refine ⟨hS.lam_pos, hS.contMDiff_conormal, (ι.contDiff.contMDiff (n := ∞)).comp hS.contMDiff_imm,
    fun p X₁ X₂ h ↦ by
      have h0 := hS.dconormal_df p (X₁ - X₂) (X₁ - X₂); rw [map_sub, h, sub_self, zero_apply] at h0
      exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith)),
    fun p ↦ ?_, hdν_f,
    fun p ↦ by exact (by simpa [map_smul] using hS.conormal_affineNormal p : (lam • ν p) (f p) = 1),
    fun p X Y ↦ by rw [hdι]
                   exact (by rw [hS.dconormal_df, real_inner_comm] :
                     (mvfderiv (𝓡 n) ν p Y) (mvfderiv (𝓡 n) f p X) = -inner ℝ X Y),
    fun p X ↦ by
      rw [hdι]; change (lam • ν p) (mvfderiv (𝓡 n) f p X) = 0
      rw [smul_apply, hS.conormal_mvfderiv, smul_zero],
    covBar, cov, hsmBar, hsm, htfBar, htf,
    fun Y hY p X ↦ by simpa [smul_smul, mul_comm] using hGBar Y hY p X,
    fun Y hY p X ↦ by
      rw [show (fun q ↦ mvfderiv (𝓡 n) (fun r ↦ ι (f r)) q (Y q)) =
          ι ∘ fun q ↦ mvfderiv (𝓡 n) f q (Y q) from funext fun q ↦ hdι q (Y q),
        ι.mvfderiv_comp_apply (mdiffAt_mvfderiv_apply hS.contMDiff_imm hY p), hG Y hY p X,
        map_add, map_smul, map_smul, hdι, smul_smul, mul_comm],
    fun p X ↦ by
      rw [show ((covBar.difference cov p).flip X).toLinearMap =
          -(((cov.difference covBar p).flip X).toLinearMap) by
        ext v; change covBar.difference cov p v X = -(cov.difference covBar p v X)
        rw [covBar.difference_apply_eq_extend cov p v, cov.difference_apply_eq_extend covBar p v]
        simp [sub_eq_add_neg, add_comm], map_neg, hap, neg_zero]⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun φ ⟨⟨X, hX⟩, hspan⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    have h0 : (c • (lam • ν p)) (f p) = 0 := hX ▸ hdν_f p X
    simp only [smul_apply, smul_eq_mul, hS.conormal_imm,
      mul_inv_cancel₀ hS.lam_pos.ne', mul_one] at h0; simp [h0], fun φ _ ↦ ?_⟩
  let ψ : StrongDual ℝ V := φ - (φ (f p)) • (lam • ν p)
  have hψ_ξ : ψ (lam • f p) = 0 := by
    simp only [ψ, sub_apply, smul_apply, smul_eq_mul, map_smul, hS.conormal_imm,
      mul_inv_cancel₀ hS.lam_pos.ne', mul_comm]; ring
  let X := (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 n) p)).symm (-ψ.comp (mvfderiv (𝓡 n) f p))
  have hX_eq : mvfderiv (𝓡 n) ν p X = ψ := by
    ext w; obtain ⟨Y, hY, -⟩ := hS.existsUnique_decomp p w
    rw [← hY, map_add, map_add, map_smul (f := mvfderiv (𝓡 n) ν p X) (ν p w),
      map_smul (f := ψ) (ν p w), hS.dconormal_affineNormal, hψ_ξ, hS.dconormal_df]
    simp [X, InnerProductSpace.toDual_symm_apply]
  exact Submodule.mem_sup.mpr ⟨mvfderiv (𝓡 n) ν p X, ⟨X, rfl⟩, (φ (f p)) • (lam • ν p),
    Submodule.mem_span_singleton.mpr ⟨φ (f p), rfl⟩, by rw [hX_eq]; simp [ψ]⟩

/-- Volume-normalized Legendre dual `(lam ^ (-(n + 1)⁻¹) • ν, lam ^ ((n + 1)⁻¹) • (ι ∘ f), lam)`
of a hyperbolic affine sphere. -/
theorem IsHyperbolicAffineSphere.volumeNormalizedLegendreDual
    (hS : IsHyperbolicAffineSphere n f ν lam) :
    IsHyperbolicAffineSphere n (fun p ↦ lam ^ (-(((n : ℝ) + 1)⁻¹)) • ν p)
      (fun p ↦ lam ^ (((n : ℝ) + 1)⁻¹) • NormedSpace.inclusionInDoubleDual ℝ V (f p)) lam := by
  simpa only [show (lam ^ (-(((n : ℝ) + 1)⁻¹)))⁻¹ = lam ^ (((n : ℝ) + 1)⁻¹) by
      rw [Real.rpow_neg hS.lam_pos.le, inv_inv]] using
    hS.legendreDual.homothety (Real.rpow_pos_of_pos hS.lam_pos (-(((n : ℝ) + 1)⁻¹)))

end SphereBasic

/-! ### Pullback along smooth Riemannian isometries and smooth recovery -/

section PullbackAndRecovery

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁]
  [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]

/-- Smooth factorization through an embedded hyperbolic affine sphere. -/
theorem contMDiff_of_comp_imm [IsManifold (𝓡 n) ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace (𝓡 n) y)] [FiniteDimensional ℝ V]
    {f : M₂ → V} {ν : M₂ → StrongDual ℝ V} {lam : ℝ} (hS : IsHyperbolicAffineSphere n f ν lam)
    (hemb : Topology.IsEmbedding f) {φ : M₁ → M₂} (hfφ : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (f ∘ φ)) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ φ := fun p ↦ by
  have himm := hS.contMDiff_imm.isImmersion_of_injective_mfderiv (by simp) fun q ↦
    (injective_mvfderiv_iff (I := 𝓡 n) (g := f) (x := q)).mp (hS.injective_mvfderiv q)
  obtain ⟨τ, hτ, -, hτeq⟩ := (TauCeti.isImmersion_iff_forall_isImmersionAt.mp himm
    (φ p)).exists_contMDiffAt_comp_eventuallyEq hemb (hfφ.contMDiffAt (x := p)) rfl
    (Eventually.of_forall fun q ↦ ⟨φ q, rfl⟩)
  exact hτ.congr_of_eventuallyEq (hτeq.mono fun q hq ↦ hemb.injective hq.symm)

private lemma mvfderiv_comp_riem {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace (𝓡 n) x)]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace (𝓡 n) y)]
    (Φ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M₁ M₂) {g : M₂ → W}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ g) (p : M₁) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (g ∘ Φ) p X =
      mvfderiv (𝓡 n) g (Φ p) (mfderiv (𝓡 n) (𝓡 n) Φ.toDiffeomorph p X) :=
  mvfderiv_comp_apply p (hg.contMDiffAt.mdifferentiableAt (by simp))
    (Φ.toDiffeomorph.mdifferentiable (by simp) p) X

/-- Pulling back a Blaschke-normalized immersion along a smooth `TauCeti.RiemannianIsometry`
preserves Blaschke normalization. -/
theorem IsBlaschkeNormalized.comp_riemannianIsometry
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace (𝓡 n) x)]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace (𝓡 n) y)]
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} {f : M₂ → V} {lam : ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ f) (hB : IsBlaschkeNormalized vol f lam)
    (Φ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M₁ M₂) :
    IsBlaschkeNormalized vol (f ∘ Φ) lam := fun p e ↦ by
  let eT := Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (x := p)
  have heT : ∀ v, eT v = mfderiv (𝓡 n) (𝓡 n) Φ.toDiffeomorph p v := fun v ↦
    congrArg (· v) (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := p))
  let e' : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) (Φ p)) := e.map
    { toLinearEquiv := eT.toLinearEquiv
      norm_map' := fun v ↦ (congrArg norm (heT v)).trans (Φ.norm_mfderiv p v) }
  rw [show Fin.snoc (α := fun _ ↦ V) (fun i ↦ mvfderiv (𝓡 n) (f ∘ Φ) p (e i)) (lam • (f ∘ Φ) p) =
      Fin.snoc (α := fun _ ↦ V) (fun i ↦ mvfderiv (𝓡 n) f (Φ p) (e' i)) (lam • f (Φ p)) by
    funext j; cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; rfl
    | cast i =>
      simp only [Fin.snoc_castSucc, e', OrthonormalBasis.map_apply]
      rw [mvfderiv_comp_riem Φ hf p (e i)]; exact congrArg _ (heT (e i)).symm]
  exact hB (Φ p) e'

/-- Evaluating the pushforward of a vector field `Y` along `Ψ : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M₂` at `Ψ x`
equals `mfderiv (𝓡 n) (𝓡 n) Ψ x (Y x)`. -/
lemma mpullback_diffeo_symm_apply (Ψ : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M₂)
    (Y : Π x : M₁, TangentSpace (𝓡 n) x) (x : M₁) :
    VectorField.mpullback (𝓡 n) (𝓡 n) Ψ.symm Y (Ψ x) = mfderiv (𝓡 n) (𝓡 n) Ψ x (Y x) :=
  (Ψ.symm.isInvertible_mfderiv (by simp) (x := Ψ x)).injective <| by
    rw [Diffeomorph.mfderiv_apply_mpullback Ψ.symm (by simp) Y (Ψ x),
      Diffeomorph.mfderiv_symm_apply_mfderiv_apply Ψ (by simp) x (Y x), Ψ.symm_apply_apply]

variable [IsManifold (𝓡 n) ∞ M₁] [IsManifold (𝓡 n) ∞ M₂]

private lemma mdiffAt_mpullback_symm (Ψ : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M₂)
    {σ : Π x : M₁, TangentSpace (𝓡 n) x} {x : M₁} (hσ : MDiffAt (T% σ) x) :
    MDiffAt (T% (VectorField.mpullback (𝓡 n) (𝓡 n) Ψ.symm σ)) (Ψ x) :=
  ((Ψ.symm_apply_apply x).symm ▸ hσ).mpullback_vectorField Ψ.symm.contMDiff.contMDiffAt
    (Ψ.symm.isInvertible_mfderiv (by simp)) (by simp)

/-- Pullback of a tangent-bundle covariant derivative along a smooth diffeomorphism
`Φ : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M₂`. -/
noncomputable def pullbackCovariantDerivative (Φ : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M₂)
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M₂ → Type _)) :
    CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M₁ → Type _) where
  toFun σ x := ((mfderiv (𝓡 n) (𝓡 n) Φ.symm (Φ x)).comp
    (cov (VectorField.mpullback (𝓡 n) (𝓡 n) Φ.symm σ) (Φ x))).comp (mfderiv (𝓡 n) (𝓡 n) Φ x)
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ ↦ by
        ext v; simp [VectorField.mpullback_add, cov.isCovariantDerivativeOnUniv.add
          (mdiffAt_mpullback_symm Φ hσ) (mdiffAt_mpullback_symm Φ hσ')]; rfl
      leibniz := fun {σ g x} hσ hg _ ↦ by
        have hg' : MDiffAt (g ∘ Φ.symm) (Φ x) :=
          ((Φ.symm_apply_apply x).symm ▸ hg).comp (Φ x) (Φ.symm.mdifferentiable (by simp) (Φ x))
        ext v; simp only [VectorField.mpullback_smul, ContinuousLinearMap.comp_apply, add_apply,
          smul_apply, ContinuousLinearMap.smulRight_apply,
          cov.isCovariantDerivativeOnUniv.leibniz (mdiffAt_mpullback_symm Φ hσ) hg', map_add,
          map_smul, comp_apply, Φ.symm_apply_apply,
          show mvfderiv (𝓡 n) (g ∘ Φ.symm) (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v) = mvfderiv (𝓡 n) g x v
            by rw [← mvfderiv_comp_apply x hg' (Φ.mdifferentiable (by simp) x) v,
              show (g ∘ Φ.symm) ∘ Φ = g by ext y; simp]]
        congr 2; rw [Diffeomorph.mfderiv_apply_mpullback Φ.symm (by simp) σ (Φ x),
          Φ.symm_apply_apply] }

/-- Pointwise evaluation formula for `pullbackCovariantDerivative Φ cov σ x v`. -/
lemma pullbackCovariantDerivative_apply (Φ : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M₂)
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M₂ → Type _))
    (σ : Π x : M₁, TangentSpace (𝓡 n) x) (x : M₁) (v : TangentSpace (𝓡 n) x) :
    pullbackCovariantDerivative Φ cov σ x v =
      mfderiv (𝓡 n) (𝓡 n) Φ.symm (Φ x)
        (cov (VectorField.mpullback (𝓡 n) (𝓡 n) Φ.symm σ) (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)) := rfl

/-- Smoothness (`C^∞`) of the pullback of a smooth covariant derivative along a diffeomorphism. -/
lemma contMDiff_pullbackCovariantDerivative (Φ : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M₂)
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M₂ → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    CovariantDerivative.ContMDiffCovariantDerivative (pullbackCovariantDerivative Φ cov) ∞ :=
  ⟨⟨fun {σ} hσ ↦ contMDiffOn_univ.mpr <| by
    have hmp : CMDiff (∞ + 1) (T% (VectorField.mpullback (𝓡 n) (𝓡 n) Φ.symm σ)) := by
      rw [show (∞ + 1 : ℕ∞ω) = ∞ by simp]
      exact ((contMDiffOn_univ.mp hσ).of_le (by simp)).mpullback_vectorField Φ.symm.contMDiff
        (fun _ ↦ Φ.symm.isInvertible_mfderiv (by simp)) (by simp)
    rw [TauCeti.contMDiff_hom_bundle_iff]
    exact ((Φ.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (((TauCeti.contMDiff_hom_bundle_iff _).mp
        (contMDiffOn_univ.mp (hcov.contMDiff.contMDiff hmp.contMDiffOn))).comp
        (Φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)))).congr
      fun p ↦ TotalSpace.ext (Φ.symm_apply_apply p.proj).symm (heq_of_eq rfl)⟩⟩

/-- Pulling back a torsion-free covariant derivative along a smooth diffeomorphism preserves
torsion-freeness. -/
lemma isTorsionFree_pullbackCovariantDerivative (Ψ : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M₂)
    (c : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M₂ → Type _))
    (hc : c.IsTorsionFree) : (pullbackCovariantDerivative Ψ c).IsTorsionFree := by
  let _ : IsManifold (𝓡 n) (minSmoothness ℝ 2) M₁ := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 n) (minSmoothness ℝ 2) M₂ := IsManifold.of_le (n := ∞) (by simp)
  refine (CovariantDerivative.isTorsionFree_iff _).mpr fun {X Y x} hX hY ↦ ?_
  have h := (CovariantDerivative.isTorsionFree_iff c).mp hc
    (mdiffAt_mpullback_symm Ψ hX) (mdiffAt_mpullback_symm Ψ hY)
  rw [mpullback_diffeo_symm_apply Ψ X x, mpullback_diffeo_symm_apply Ψ Y x] at h
  have happ := congrArg (mfderiv (𝓡 n) (𝓡 n) Ψ.symm (Ψ x)) h
  rw [map_sub, ← VectorField.mpullback_mlieBracket (I := 𝓡 n) (I' := 𝓡 n) (f := Ψ.symm)
    ((Ψ.symm_apply_apply x).symm ▸ hX) ((Ψ.symm_apply_apply x).symm ▸ hY)
    Ψ.symm.contMDiff.contMDiffAt (by simp), Diffeomorph.mfderiv_apply_mpullback Ψ.symm
    (by simp), Ψ.symm_apply_apply] at happ
  exact happ

variable [RiemannianBundle (fun x : M₁ ↦ TangentSpace (𝓡 n) x)]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace (𝓡 n) y)]

/-- Pulling back two covariant derivatives along a diffeomorphism preserves the trace of their
difference tensor. -/
lemma trace_pullbackCovariantDerivative_difference (Ψ : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M₂)
    (cov covBar : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M₂ → Type _))
    (p : M₁) (X : TangentSpace (𝓡 n) p) :
    LinearMap.trace ℝ (TangentSpace (𝓡 n) p)
        ((((pullbackCovariantDerivative Ψ cov).difference
          (pullbackCovariantDerivative Ψ covBar) p).flip X).toLinearMap) =
      LinearMap.trace ℝ (TangentSpace (𝓡 n) (Ψ p))
        (((cov.difference covBar (Ψ p)).flip (mfderiv (𝓡 n) (𝓡 n) Ψ p X)).toLinearMap) := by
  let eT := (Ψ.mfderivToContinuousLinearEquiv (by simp) (x := p)).toLinearEquiv
  have heT : ∀ v, eT v = mfderiv (𝓡 n) (𝓡 n) Ψ p v := fun v ↦
    congrArg (· v) (Ψ.mfderivToContinuousLinearEquiv_coe (by simp) (x := p))
  have heTs : ∀ w, eT.symm w = mfderiv (𝓡 n) (𝓡 n) Ψ.symm (Ψ p) w := fun w ↦
    (Ψ.isInvertible_mfderiv (by simp)).injective <| by
      rw [← heT, eT.apply_symm_apply, Diffeomorph.mfderiv_apply_mfderiv_symm_apply Ψ (by simp)]
  rw [show ((((pullbackCovariantDerivative Ψ cov).difference
        (pullbackCovariantDerivative Ψ covBar) p).flip X).toLinearMap) =
      eT.symm.conj (((cov.difference covBar (Ψ p)).flip
        (mfderiv (𝓡 n) (𝓡 n) Ψ p X)).toLinearMap) by
    ext v; let s := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
    have hs' := mdiffAt_mpullback_symm Ψ
      (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v)
    have hval : VectorField.mpullback (𝓡 n) (𝓡 n) Ψ.symm s (Ψ p) = mfderiv (𝓡 n) (𝓡 n) Ψ p v := by
      rw [mpullback_diffeo_symm_apply Ψ _ p]; exact congrArg _ (FiberBundle.extend_apply_self _ _)
    change (pullbackCovariantDerivative Ψ cov).difference
        (pullbackCovariantDerivative Ψ covBar) p v X =
      eT.symm (cov.difference covBar (Ψ p) (eT v) (mfderiv (𝓡 n) (𝓡 n) Ψ p X))
    rw [(pullbackCovariantDerivative Ψ cov).difference_apply_eq_extend
        (pullbackCovariantDerivative Ψ covBar) p v, sub_apply, heT v, ← hval,
      cov.difference_apply covBar hs', sub_apply, heTs, map_sub]; rfl,
    LinearMap.trace_conj']

private lemma mvfderiv_gauss_pullback {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M₁ M₂) {g : M₂ → W}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ g)
    (c : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M₂ → Type _))
    (r : M₂ → W)
    (hGg : ∀ (Y : Π x : M₂, TangentSpace (𝓡 n) x), CMDiff ∞ (T% Y) →
      ∀ (p : M₂) (X : TangentSpace (𝓡 n) p), mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) g q (Y q)) p X =
        mvfderiv (𝓡 n) g p (c Y p X) + inner ℝ X (Y p) • r p)
    (Y : Π x : M₁, TangentSpace (𝓡 n) x) (hY : CMDiff ∞ (T% Y))
    (p : M₁) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) (g ∘ Φ) q (Y q)) p X =
      mvfderiv (𝓡 n) (g ∘ Φ) p (pullbackCovariantDerivative Φ.toDiffeomorph c Y p X) +
        inner ℝ X (Y p) • r (Φ p) := by
  let Ψ := Φ.toDiffeomorph; let Y' := VectorField.mpullback (𝓡 n) (𝓡 n) Ψ.symm Y
  have hY' : CMDiff ∞ (T% Y') := hY.mpullback_vectorField Ψ.symm.contMDiff
    (fun _ ↦ Ψ.symm.isInvertible_mfderiv (by simp)) (by simp)
  rw [show (fun q ↦ mvfderiv (𝓡 n) (g ∘ Φ) q (Y q)) = (fun s ↦ mvfderiv (𝓡 n) g s (Y' s)) ∘ Ψ from
      funext fun q ↦ by rw [comp_apply, mvfderiv_comp_riem Φ hg q (Y q)]
                        exact congrArg _ (mpullback_diffeo_symm_apply Ψ Y q).symm,
    mvfderiv_comp_apply p (mdiffAt_mvfderiv_apply hg hY' (Ψ p)) (Ψ.mdifferentiable (by simp) p) X,
    hGg Y' hY' (Ψ p), mvfderiv_comp_riem Φ hg p,
    show Y' (Ψ p) = mfderiv (𝓡 n) (𝓡 n) Ψ p (Y p) from mpullback_diffeo_symm_apply Ψ Y p,
    show inner ℝ (mfderiv (𝓡 n) (𝓡 n) Ψ p X) (mfderiv (𝓡 n) (𝓡 n) Ψ p (Y p)) = inner ℝ X (Y p) from
      Φ.inner_mfderiv p X (Y p), pullbackCovariantDerivative_apply,
    Diffeomorph.mfderiv_apply_mfderiv_symm_apply Ψ (by simp)]; rfl

/-- Pulling back a hyperbolic affine sphere along a smooth `TauCeti.RiemannianIsometry`. -/
theorem IsHyperbolicAffineSphere.comp_riemannianIsometry
    {f : M₂ → V} {ν : M₂ → StrongDual ℝ V} {lam : ℝ} (hS : IsHyperbolicAffineSphere n f ν lam)
    (Φ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M₁ M₂) :
    IsHyperbolicAffineSphere n (f ∘ Φ) (ν ∘ Φ) lam := by
  let Ψ := Φ.toDiffeomorph
  have hdf := mvfderiv_comp_riem Φ hS.contMDiff_imm
  have hdν := mvfderiv_comp_riem Φ hS.contMDiff_conormal
  obtain ⟨cov, covBar, hsm, hsmBar, htf, htfBar, hG, hGBar, hap⟩ := hS.exists_connections
  refine ⟨hS.lam_pos, hS.contMDiff_imm.comp Ψ.contMDiff, hS.contMDiff_conormal.comp Ψ.contMDiff,
    fun p X₁ X₂ h ↦ (Ψ.isInvertible_mfderiv (by simp)).injective
      (hS.injective_mvfderiv (Φ p) (by rw [← hdf p X₁, ← hdf p X₂]; exact h)), fun p ↦ ?_,
    fun p X ↦ by rw [hdf]; exact hS.conormal_mvfderiv (Φ p) _,
    fun p ↦ hS.conormal_affineNormal (Φ p),
    fun p X Y ↦ by rw [hdν, hdf, hS.dconormal_df]; exact congrArg Neg.neg (Φ.inner_mfderiv p X Y),
    fun p X ↦ by rw [hdν]; exact hS.dconormal_affineNormal (Φ p) _,
    pullbackCovariantDerivative Ψ cov, pullbackCovariantDerivative Ψ covBar,
    contMDiff_pullbackCovariantDerivative Ψ cov, contMDiff_pullbackCovariantDerivative Ψ covBar,
    isTorsionFree_pullbackCovariantDerivative Ψ cov htf,
    isTorsionFree_pullbackCovariantDerivative Ψ covBar htfBar,
    mvfderiv_gauss_pullback Φ hS.contMDiff_imm cov (fun q ↦ lam • f q) hG,
    fun Y hY p X ↦ by
      simpa [smul_smul, mul_comm] using mvfderiv_gauss_pullback Φ hS.contMDiff_conormal covBar
        (fun q ↦ lam • ν q) (fun Y' hY' q Z ↦ by simpa [smul_smul, mul_comm] using hGBar Y' hY' q Z)
        Y hY p X,
    fun p X ↦ (trace_pullbackCovariantDerivative_difference Ψ cov covBar p X).trans (hap _ _)⟩
  let eT := Ψ.mfderivToContinuousLinearEquiv (by simp) (x := p)
  have heT : ∀ v, mfderiv (𝓡 n) (𝓡 n) Ψ p v = eT v := fun v ↦
    (congrArg (· v) (Ψ.mfderivToContinuousLinearEquiv_coe (by simp) (x := p))).symm
  rw [show LinearMap.range (mvfderiv (𝓡 n) (f ∘ Φ) p).toLinearMap =
      LinearMap.range (mvfderiv (𝓡 n) f (Φ p)).toLinearMap by
    ext w; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hdf]
    exact ⟨fun ⟨X, hX⟩ ↦ ⟨_, hX⟩, fun ⟨Y, hY⟩ ↦ ⟨eT.symm Y, by
      rw [heT (eT.symm Y), eT.apply_symm_apply, hY]⟩⟩]
  exact hS.isCompl_range_span (Φ p)

/-- If `f₂ ∘ φ = f₁` for smooth `φ : M₁ → M₂` between spheres of equal `lam`, then `φ` preserves
the conormal map and pulls back the Blaschke metric. -/
theorem conormal_and_inner_eq_of_imm_comp
    {f₁ : M₁ → V} {ν₁ : M₁ → StrongDual ℝ V} {f₂ : M₂ → V} {ν₂ : M₂ → StrongDual ℝ V} {lam : ℝ}
    (hS₁ : IsHyperbolicAffineSphere n f₁ ν₁ lam) (hS₂ : IsHyperbolicAffineSphere n f₂ ν₂ lam)
    {φ : M₁ → M₂} (hφ : ContMDiff (𝓡 n) (𝓡 n) ∞ φ) (hf : ∀ p : M₁, f₂ (φ p) = f₁ p) :
    (∀ p : M₁, ν₂ (φ p) = ν₁ p) ∧ ∀ (p : M₁) (X Y : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p X) (mfderiv (𝓡 n) (𝓡 n) φ p Y) = inner ℝ X Y := by
  have hdf : ∀ p X, mvfderiv (𝓡 n) f₂ (φ p) (mfderiv (𝓡 n) (𝓡 n) φ p X) =
      mvfderiv (𝓡 n) f₁ p X := fun p X ↦ by
    rw [← mvfderiv_comp_apply p (hS₂.contMDiff_imm.contMDiffAt.mdifferentiableAt (by simp))
      (hφ.contMDiffAt.mdifferentiableAt (by simp)), (funext hf : f₂ ∘ φ = f₁)]
  have hcon : ∀ p : M₁, ν₂ (φ p) = ν₁ p := fun p ↦ by
    ext w; obtain ⟨X, hX, -⟩ := hS₁.existsUnique_decomp p w
    rw [← hX, map_add, map_add, map_smul (f := ν₂ (φ p)) (ν₁ p w), map_smul (f := ν₁ p) (ν₁ p w),
      hS₁.conormal_mvfderiv, hS₁.conormal_affineNormal, ← hdf p X, hS₂.conormal_mvfderiv, ← hf p,
      hS₂.conormal_affineNormal]
  refine ⟨hcon, fun p X Y ↦ ?_⟩
  have h2 := hS₂.dconormal_df (φ p) (mfderiv (𝓡 n) (𝓡 n) φ p X) (mfderiv (𝓡 n) (𝓡 n) φ p Y)
  rw [← mvfderiv_comp_apply p (hS₂.contMDiff_conormal.contMDiffAt.mdifferentiableAt (by simp))
    (hφ.contMDiffAt.mdifferentiableAt (by simp)), (funext hcon : ν₂ ∘ φ = ν₁), hdf p Y,
    hS₁.dconormal_df p X Y] at h2; linarith

end PullbackAndRecovery

/-! ### Blaschke volume-form normalization lemmas -/

section BlaschkeNormalization

variable {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} {f : M → V} {lam : ℝ}

/-- Blaschke volume-form normalization holds for all orthonormal bases once it holds for a single
orthonormal basis at each point `p : M`. -/
theorem isBlaschkeNormalized_of_exists_orthonormalBasis
    (h : ∀ p : M, ∃ e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p),
      |vol (Fin.snoc (fun i ↦ mvfderiv (𝓡 n) f p (e i)) (lam • f p))| = 1) :
    IsBlaschkeNormalized vol f lam := fun p e₂ ↦ by
  obtain ⟨e₁, he₁⟩ := h p; let A : Matrix (Fin n) (Fin n) ℝ := e₁.toBasis.toMatrix e₂
  have hdetA : |A.det| = 1 := by
    have hA : Aᵀ * A = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, A,
        Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
      rw [← (orthonormal_iff_ite.mp e₂.orthonormal) i j]
      conv_rhs => rw [← e₁.sum_repr' (e₂ i), ← e₁.sum_repr' (e₂ j)]
      simp [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp e₁.orthonormal, real_inner_comm, mul_comm]
    have hsq : A.det ^ 2 = 1 := by
      have := congrArg Matrix.det hA
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this; linarith [sq A.det]
    exact (sq_eq_one_iff.mp hsq).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  let α : AlternatingMap ℝ (TangentSpace (𝓡 n) p) ℝ (Fin n) :=
    ((vol.domDomCongr (finRotate (n + 1))).curryLeft (lam • f p)).compLinearMap
      (mvfderiv (𝓡 n) f p).toLinearMap
  have hsnoc : ∀ e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p),
      vol (Fin.snoc (fun i ↦ mvfderiv (𝓡 n) f p (e i)) (lam • f p)) = α e := fun e ↦ by
    rw [Fin.snoc_eq_cons_rotate]; simp only [α, AlternatingMap.compLinearMap_apply,
      AlternatingMap.curryLeft_apply_apply, AlternatingMap.domDomCongr_apply]; rfl
  rw [hsnoc e₂, α.eq_smul_basis_det e₁.toBasis, smul_apply, smul_eq_mul, Basis.det_apply, abs_mul,
    hdetA, mul_one, OrthonormalBasis.coe_toBasis, ← hsnoc e₁, he₁]

/-- Positive homothety `c • f` multiplies the Blaschke volume-form evaluation by `c ^ (n + 1)`. -/
theorem abs_eval_smul_blaschke (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (f : M → V) (lam c : ℝ)
    (hc : 0 < c) (p : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p)) :
    |vol (Fin.snoc (fun i ↦ mvfderiv (𝓡 n) (fun q ↦ c • f q) p (e i)) (lam • (c • f p)))| =
      c ^ (n + 1) * |vol (Fin.snoc (fun i ↦ mvfderiv (𝓡 n) f p (e i)) (lam • f p))| := by
  rw [show Fin.snoc (α := fun _ ↦ V)
        (fun i ↦ mvfderiv (𝓡 n) (fun q ↦ c • f q) p (e i)) (lam • (c • f p)) =
      fun j ↦ c • Fin.snoc (α := fun _ ↦ V) (fun i ↦ mvfderiv (𝓡 n) f p (e i)) (lam • f p) j by
    funext j; cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact smul_comm lam c (f p)
    | cast i => simp only [Fin.snoc_castSucc]; change mvfderiv (𝓡 n) (c • f) p (e i) = _
                rw [mvfderiv_const_smul_field]; rfl,
    vol.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, abs_mul,
    abs_pow, abs_of_pos hc]

variable [FiniteDimensional ℝ V]

/-- Unimodularly rescaled `GL(ℝ, V)` pushforward preserves Blaschke volume-form normalization. -/
theorem IsBlaschkeNormalized.comp_unimodularGL (hdim : Module.finrank ℝ V = n + 1)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ f) (hB : IsBlaschkeNormalized vol f lam)
    (g : LinearMap.GeneralLinearGroup ℝ V) :
    IsBlaschkeNormalized vol (fun p ↦ unimodularScale n g • (g • f p)) lam := fun p e ↦ by
  let v : Fin (n + 1) → V := Fin.snoc (fun i ↦ mvfderiv (𝓡 n) f p (e i)) (lam • f p)
  let T : V →ₗ[ℝ] V := unimodularScale n g • (↑g : V →ₗ[ℝ] V)
  rw [show Fin.snoc (α := fun _ ↦ V)
        (fun i ↦ mvfderiv (𝓡 n) (fun q ↦ unimodularScale n g • (g • f q)) p (e i))
        (lam • (unimodularScale n g • (g • f p))) = T ∘ v by
    funext j; cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last, comp_apply, T, v, LinearMap.smul_apply, map_smul]; rfl
    | cast i =>
      simp only [Fin.snoc_castSucc, comp_apply, v]
      exact mvfderiv_comp_clm_eq T.toContinuousLinearMap hf p (e i)]
  change |(vol.compLinearMap T) v| = 1
  rw [AlternatingMap.compLinearMap_eq_det_smul ((Module.finBasis ℝ V).reindex (finCongr hdim)),
    smul_apply, smul_eq_mul, abs_mul, abs_det_smul_unimodularScale hdim g, one_mul, hB p e]

/-- Pushforward by a unimodular linear automorphism (`|det g| = 1`) preserves Blaschke
normalization without rescaling. -/
theorem IsBlaschkeNormalized.comp_gl (hdim : Module.finrank ℝ V = n + 1)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ f) (hB : IsBlaschkeNormalized vol f lam)
    {g : LinearMap.GeneralLinearGroup ℝ V} (hdet : |LinearMap.det (g : V →ₗ[ℝ] V)| = 1) :
    IsBlaschkeNormalized vol (fun p ↦ g • f p) lam := by
  simpa [unimodularScale_eq_one_of_abs_det_eq_one n hdet] using hB.comp_unimodularGL hdim hf g

/-- **Dual Blaschke Normalization**: raw Legendre dual `(ν, ι ∘ f, lam)` is Blaschke-normalized
w.r.t. `lam⁻¹ • dualVolumeForm vol`. -/
theorem IsBlaschkeNormalized.legendreDual [IsManifold (𝓡 n) ∞ M]
    (hdim : Module.finrank ℝ V = n + 1) (hvol : vol ≠ 0) {ν : M → StrongDual ℝ V}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam) :
    IsBlaschkeNormalized (lam⁻¹ • dualVolumeForm vol) ν lam := fun p e ↦ by
  let v : Fin (n + 1) → V := Fin.snoc (fun i ↦ mvfderiv (𝓡 n) f p (e i)) (lam • f p)
  have hvolv : |vol v| = 1 := hB p e; let b0 := (Module.finBasis ℝ V).reindex (finCongr hdim)
  obtain ⟨hli, hspan⟩ := (b0.is_basis_iff_det (v := v)).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h1 := congrArg (fun g : AlternatingMap ℝ V ℝ (Fin (n + 1)) ↦ g v)
      (vol.eq_smul_basis_det b0)
    simp only [h0, smul_apply, smul_eq_mul, mul_zero] at h1
    rw [h1, abs_zero] at hvolv; exact zero_ne_one hvolv
  let bv : Module.Basis (Fin (n + 1)) ℝ V := Basis.mk hli hspan.ge
  let α : Fin (n + 1) → StrongDual ℝ V := Fin.snoc (fun i ↦ mvfderiv (𝓡 n) ν p (e i)) (lam • ν p)
  have hbv : (bv : Fin (n + 1) → V) = v := by ext i; simp [bv]
  have hmat : (Matrix.of fun i j ↦ α i (bv j)) =
      Matrix.diagonal (Fin.snoc (fun _ : Fin n ↦ (-1 : ℝ)) lam) := by
    ext i j; rw [hbv]
    refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp only [Matrix.of_apply, α, v, Fin.snoc_last, smul_apply, smul_eq_mul,
        hS.conormal_affineNormal, Matrix.diagonal_apply_eq, mul_one]
    · simp only [Matrix.of_apply, α, v, Fin.snoc_last, Fin.snoc_castSucc, smul_apply, smul_eq_mul,
        hS.conormal_mvfderiv, mul_zero, Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last b).symm]
    · simp only [Matrix.of_apply, α, v, Fin.snoc_last, Fin.snoc_castSucc,
        hS.dconormal_affineNormal, Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last a)]
    · simp only [Matrix.of_apply, α, v, Fin.snoc_castSucc, Matrix.diagonal_apply, Fin.castSucc_inj,
        hS.dconormal_df, orthonormal_iff_ite.mp e.orthonormal]; split_ifs <;> simp
  simp only [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hS.lam_pos)]
  rw [dualVolumeForm_apply_of_basis hvol bv α, abs_div, hmat, Matrix.det_diagonal,
    Fin.prod_univ_castSucc, Fin.snoc_last, hbv, hvolv, div_one]
  simp only [Fin.snoc_castSucc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hS.lam_pos,
    inv_mul_cancel₀ hS.lam_pos.ne']

/-- The volume-normalized Legendre dual `lam ^ (-(n + 1)⁻¹) • ν` is Blaschke-normalized with
respect to `dualVolumeForm vol`. -/
theorem IsBlaschkeNormalized.volumeNormalizedLegendreDual [IsManifold (𝓡 n) ∞ M]
    (hdim : Module.finrank ℝ V = n + 1) (hvol : vol ≠ 0) {ν : M → StrongDual ℝ V}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam) :
    IsBlaschkeNormalized (dualVolumeForm vol)
      (fun p ↦ lam ^ (-(((n : ℝ) + 1)⁻¹)) • ν p) lam := fun p e ↦ by
  rw [abs_eval_smul_blaschke (dualVolumeForm vol) ν lam _ (Real.rpow_pos_of_pos hS.lam_pos _) p e,
    show (lam ^ (-(((n : ℝ) + 1)⁻¹))) ^ (n + 1) = lam⁻¹ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS.lam_pos.le, Nat.cast_add, Nat.cast_one, neg_mul,
        inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), Real.rpow_neg_one]]
  simpa only [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hS.lam_pos)] using
    hB.legendreDual hdim hvol hS p e

end BlaschkeNormalization
end HyperbolicAffineSpheres

end TauCeti
