module

public import PaperLib.Geometry.Finsler.BerwaldRicci
public import PaperLib.Geometry.Finsler.AlphaBetaBerwald
public import PaperLib.Geometry.PseudoRiemannian.ConformalMetric

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Trace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Berwald Characterization, Skew-Ricci Curvature, and Conformal Twist for $m$-Kropina Metrics

Characterization of Berwald connections for manifold $m$-Kropina metrics in dimension $\ge 3$
under standard Lean axioms: parallel $1$-form Berwald criteria, quadratic divisibility, Berwald
horizontal constancy, the $m$-Kropina Berwald $1$-form equation `IsMKropinaBerwaldOneForm` and its
uniqueness, sufficiency and necessity via conformal twist shifts, the skew-symmetric affine Ricci
identity, the exact logarithmic-norm formula in the nowhere-null regime, and three-dimensional
Euclidean and conformal-rescaling witnesses.

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set
open PaperLib
open TauCeti.Manifold (ContMDiffNondegenerateMetric christoffelMap contMDiffOn_christoffelMap
  contMDiffOn_symm_baseSet covariantDerivative_symm_apply_symm)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FinslerGeometry

/-! ### 1. Parallel 1-Form Berwald Criteria -/

section ParallelBerwald

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- If `cov` is a Levi-Civita connection of `g` and `b` is `cov`-parallel, then `cov` is a Berwald
connection for any manifold `(α, β)`-metric `manifoldAlphaBeta g b φ` on `A`. -/
theorem isBerwaldConnection_manifoldAlphaBeta_of_isParallel
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hpar : ∀ x : M, cov.hom (CovariantDerivative.trivial ℝ) b x = 0)
    {A : Set (TangentBundle I M)} {φ : ℝ → ℝ}
    (hA : IsManifoldFinslerMetric I A (manifoldAlphaBeta g b φ))
    {V : Set ℝ} (hV : IsOpen V) (hφ : DifferentiableOn ℝ φ V)
    (hg₀ : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0)
    (hV₀ : ∀ p ∈ A, manifoldBeta b p / manifoldAlpha g p ∈ V) :
    IsBerwaldConnection I A (manifoldAlphaBeta g b φ) cov :=
  (isBerwaldConnection_iff I).2 ⟨hcov.torsion, fun x₀ _ _ hz hy u ↦
    modelNonlinearConn_manifoldAlphaBeta_of_isParallel hcov hb hpar hA hV hφ
      (Module.finBasis ℝ E) x₀ (interior_subset hz) hy (hg₀ _ hy) (hV₀ _ hy) u⟩

/-- If `cov` is a Levi-Civita connection of `g` and `b` is `cov`-parallel, then `cov` is a Berwald
connection for the `m`-Kropina metric `mKropinaMetric g b m` on `A`. -/
theorem isBerwaldConnection_mKropinaMetric_of_isParallel
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hpar : ∀ x : M, cov.hom (CovariantDerivative.trivial ℝ) b x = 0)
    {A : Set (TangentBundle I M)} {m : ℝ}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd) :
    IsBerwaldConnection I A (mKropinaMetric g b m) cov :=
  (isBerwaldConnection_iff I).2 ⟨hcov.torsion, fun x₀ _ _ hz hy u ↦
    modelNonlinearConn_mKropinaMetric_of_isParallel hcov hb hpar hA (Module.finBasis ℝ E) x₀
      (interior_subset hz) hy (hdom _ hy).1 (hdom _ hy).2 u⟩

end ParallelBerwald

/-! ### 2. Elementary Quadratic Divisibility in Dimension $\ge 3$ -/

section QuadDivisibility

private lemma exists_mem_ker_quad_ne_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : 2 < Module.finrank ℝ V)
    {g : LinearMap.BilinForm ℝ V} (hg_sym : g.IsSymm) (hg_nd : g.Nondegenerate)
    {b : Module.Dual ℝ V} (hb : b ≠ 0) :
    ∃ v₀ : V, b v₀ = 0 ∧ g v₀ v₀ ≠ 0 := by
  by_contra h
  push Not at h
  have hbilin : ∀ u v : V, b u = 0 → b v = 0 → g u v = 0 := fun u v hu hv ↦ by
    have hsum : g (u + v) (u + v) = 0 := h (u + v) (by simp [hu, hv])
    simp only [map_add, LinearMap.add_apply, h u hu, h v hv, hg_sym.eq v u] at hsum
    linarith
  have ⟨w₀, hw₀⟩ : ∃ w₀ : V, b w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hb (LinearMap.ext hall)
  let T : LinearMap.ker b →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ g v.val w₀
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }
  have hT_inj : Function.Injective T := fun u v huv ↦ Subtype.ext <|
    sub_eq_zero.mp <| hg_nd.1 (u.val - v.val) fun x ↦ by
      have hkx : b (x - (b x / b w₀) • w₀) = 0 := by
        simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw₀]
      have hkuv : b (u.val - v.val) = 0 := by rw [map_sub, u.property, v.property, sub_self]
      have h1 : g (u.val - v.val) (x - (b x / b w₀) • w₀) = 0 := hbilin _ _ hkuv hkx
      have h2 : g (u.val - v.val) w₀ = 0 := by
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; exact huv
      have hx_eq : x = (x - (b x / b w₀) • w₀) + (b x / b w₀) • w₀ := by abel
      conv_lhs => rw [hx_eq]
      rw [map_add, map_smul, h1, h2, smul_zero, add_zero]
  have hker_le : Module.finrank ℝ (LinearMap.ker b) ≤ 1 := by
    simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hT_inj
  have hrng_le : Module.finrank ℝ (LinearMap.range b) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range b)
  have hrn := LinearMap.finrank_range_add_finrank_ker b
  omega

/-- **Elementary Quadratic Divisibility (`dim ≥ 3`)**: on a finite-dimensional real vector space `V`
with `dim V ≥ 3`, if `g` is symmetric nondegenerate, `b ≠ 0` is linear, `L` is linear, `S` is
symmetric bilinear, and `g y y * L y = b y * S y y` for all `y : V`, then `L = c • b` and
`S = c • g` for some `c : ℝ`. -/
theorem exists_smul_eq_of_quad_mul_linear_eq_linear_mul_quad
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : 2 < Module.finrank ℝ V)
    {g : LinearMap.BilinForm ℝ V} (hg_sym : g.IsSymm) (hg_nd : g.Nondegenerate)
    {b L : Module.Dual ℝ V} (hb : b ≠ 0)
    {S : LinearMap.BilinForm ℝ V} (hS_sym : S.IsSymm)
    (heq : ∀ y : V, g y y * L y = b y * S y y) :
    ∃ c : ℝ, L = c • b ∧ S = c • g := by
  obtain ⟨v₀, hv₀_ker, hv₀_q⟩ := exists_mem_ker_quad_ne_zero hdim hg_sym hg_nd hb
  have hL_ker : ∀ w : V, b w = 0 → L w = 0 := fun w hw ↦ by
    let p : Polynomial ℝ :=
      Polynomial.C (g w w) + Polynomial.C (2 * g w v₀) * Polynomial.X +
        Polynomial.C (g v₀ v₀) * Polynomial.X ^ 2
    let q : Polynomial ℝ := Polynomial.C (L w) + Polynomial.C (L v₀) * Polynomial.X
    have hpq_eval : ∀ t : ℝ, Polynomial.eval t (p * q) = 0 := fun t ↦ by
      have h0 := heq (w + t • v₀)
      have hbt : b (w + t • v₀) = 0 := by simp [hw, hv₀_ker]
      rw [hbt, zero_mul] at h0
      have hgt : g (w + t • v₀) (w + t • v₀) = g w w + 2 * g w v₀ * t + g v₀ v₀ * t ^ 2 := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hg_sym.eq v₀ w]; ring
      have hLt : L (w + t • v₀) = L w + L v₀ * t := by
        simp only [map_add, map_smul, smul_eq_mul]; ring
      rw [hgt, hLt] at h0
      simpa [p, q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow] using h0
    have hpq_zero : p * q = 0 := by
      by_contra hne
      have hsub : (Set.univ : Set ℝ) ⊆ (p * q).roots.toFinset := fun t _ ↦ by
        simp [Polynomial.mem_roots hne, Polynomial.IsRoot.def, hpq_eval t]
      exact Set.infinite_univ ((p * q).roots.toFinset.finite_toSet.subset hsub)
    have hp_ne : p ≠ 0 := fun hp0 ↦ hv₀_q <| by
      have h2 : p.coeff 2 = g v₀ v₀ := by simp [p, Polynomial.coeff_X_pow]
      rw [← h2, hp0, Polynomial.coeff_zero]
    have hq_zero : q = 0 := (mul_eq_zero.mp hpq_zero).resolve_left hp_ne
    simpa [q] using congrArg (fun r : Polynomial ℝ ↦ r.coeff 0) hq_zero
  have ⟨w₀, hw₀⟩ : ∃ w₀ : V, b w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hb (LinearMap.ext hall)
  let c : ℝ := L w₀ / b w₀
  have hL : L = c • b := by
    ext y
    have h0 := hL_ker (y - (b y / b w₀) • w₀) (by
      simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw₀])
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    simp only [LinearMap.smul_apply, smul_eq_mul, c, h0]; ring
  have hQ_nz : ∀ y : V, b y ≠ 0 → S y y = c * g y y := fun y hby ↦ by
    have h0 := heq y
    rw [hL, LinearMap.smul_apply, smul_eq_mul] at h0
    exact mul_left_cancel₀ hby (by linarith)
  have hQ : ∀ y : V, S y y = c * g y y := fun y ↦ by
    by_cases hby : b y = 0
    · have h1 := hQ_nz (y + w₀) (by simp [hby, hw₀])
      have h2 := hQ_nz (y - w₀) (by simp [hby, hw₀])
      have h3 := hQ_nz w₀ hw₀
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        hS_sym.eq w₀ y, hg_sym.eq w₀ y] at h1 h2
      linarith
    · exact hQ_nz y hby
  refine ⟨c, hL, ?_⟩
  ext u v
  have huv := hQ (u + v); have hu := hQ u; have hv := hQ v
  simp only [map_add, LinearMap.add_apply, hS_sym.eq v u, hg_sym.eq v u,
    LinearMap.smul_apply, smul_eq_mul] at huv ⊢
  linarith

end QuadDivisibility

/-! ### 3. Berwald Horizontal Constancy Lemma -/

section HorizontalConstancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma christoffelMap_congr_basis
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℝ E) (b₂ : Module.Basis ι₂ ℝ E)
    (x₀ : M) {x : M} (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (y u : E) :
    christoffelMap b₁
        (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
        x y u =
      christoffelMap b₂
        (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
        x y u := by
  let e := trivializationAt E (TangentSpace I) x₀
  have heq := (covariantDerivative_symm_apply_symm b₁
    (cov.isCovariantDerivativeOn (s := e.baseSet)) hx y u).symm.trans
    (covariantDerivative_symm_apply_symm b₂
      (cov.isCovariantDerivativeOn (s := e.baseSet)) hx y u)
  simpa only [e.apply_mk_symm hx] using congrArg (fun v : TangentSpace I x ↦ (e ⟨x, v⟩).2) heq

omit [FiniteDimensional ℝ E] in
private theorem contMDiffOn_inChartTotalSpace (x₀ : M) :
    ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞
      (fun p : E × E ↦ TotalSpace.mk' E (E := TangentSpace I) ((extChartAt I x₀).symm p.1)
        ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm p.1) p.2))
      ((extChartAt I x₀).target ×ˢ Set.univ) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have he : MapsTo (fun p : E × E ↦ TotalSpace.mk' E (E := TangentSpace I)
      ((extChartAt I x₀).symm p.1) (e.symm ((extChartAt I x₀).symm p.1) p.2))
      ((extChartAt I x₀).target ×ˢ Set.univ) e.source := fun p hp ↦ by
    rw [e.mem_source]; simpa [e] using (extChartAt I x₀).map_target hp.1
  rw [e.contMDiffOn_iff he]
  refine ⟨(contMDiffOn_extChartAt_symm x₀).comp contDiff_fst.contMDiff.contMDiffOn
    fun _ hp ↦ hp.1, contDiff_snd.contMDiff.contMDiffOn.congr fun p hp ↦ ?_⟩
  change (e ⟨(extChartAt I x₀).symm p.1, e.symm ((extChartAt I x₀).symm p.1) p.2⟩).2 = p.2
  rw [e.apply_mk_symm (by simpa [e] using (extChartAt I x₀).map_target hp.1)]

/-- **Berwald Horizontal Constancy Lemma**: if `cov'` is a Berwald connection for a smooth
pseudo-Finsler metric `(A, F)`, then in any preferred chart `x₀` at `(z, y)` lifting into `A`,
the horizontal derivative of `halfSq (inChartFinsler I F x₀)` vanishes along the Christoffel map
of `cov'`. -/
theorem fderiv_halfSq_inChartFinsler_eq_christoffelMap_of_isBerwaldConnection
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    (hF : IsManifoldFinslerMetric I A F)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov' : IsBerwaldConnection I A F cov')
    {ι : Type*} [Fintype ι] (bBas : Module.Basis ι ℝ E)
    (x₀ : M) {z y : E} (hz : z ∈ interior (extChartAt I x₀).target)
    (hy : (⟨(extChartAt I x₀).symm z,
      (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ :
        TangentBundle I M) ∈ A) (u : E) :
    fderiv ℝ (fun z' ↦ halfSq (inChartFinsler I F x₀ z') y) z u =
      fderiv ℝ (halfSq (inChartFinsler I F x₀ z)) y
        (christoffelMap bBas
          (cov'.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
          ((extChartAt I x₀).symm z) y u) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let Ω : Set (E × E) := {p : E × E | p.1 ∈ interior (extChartAt I x₀).target ∧
    (⟨(extChartAt I x₀).symm p.1, e.symm ((extChartAt I x₀).symm p.1) p.2⟩ :
      TangentBundle I M) ∈ A}
  have hΩ_open : IsOpen Ω := by
    have hcont := (contMDiffOn_inChartTotalSpace (I := I) x₀).continuousOn.mono
      (Set.prod_mono interior_subset Subset.rfl)
    simpa [Ω, Set.inter_def, Set.mem_prod] using
      hcont.isOpen_inter_preimage (isOpen_interior.prod isOpen_univ) hF.isConicSubbundle.isOpen
  have hsmul : ∀ {z' y' : E} (hz' : z' ∈ interior (extChartAt I x₀).target) (c : ℝ),
      e.symm ((extChartAt I x₀).symm z') (c • y') =
        c • e.symm ((extChartAt I x₀).symm z') y' := fun hz' c ↦ by
    have hxb := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (interior_subset hz')
    rw [← e.symmL_apply (R := ℝ) hxb, map_smul, e.symmL_apply hxb]
  have hcone : ∀ z' : E, LorentzFinsler.IsPosCone {y' : E | (z', y') ∈ Ω} :=
    fun z' y' hy' c hc ↦ ⟨hy'.1, by rw [hsmul hy'.1]; exact hF.isConicSubbundle.smul_mem hy'.2 hc⟩
  have hhom : ∀ z' : E,
      LorentzFinsler.IsPosHomogeneousOn 2 {y' : E | (z', y') ∈ Ω}
        (halfSq (inChartFinsler I F x₀ z')) := fun z' y' hy' c hc ↦ by
    rw [halfSq_apply, halfSq_apply, inChartFinsler_apply, inChartFinsler_apply, hsmul hy'.1,
      hF.smul_pos hy'.2 hc]
    norm_cast; ring
  have hfwd := fderiv_halfSq_pos_eq_vel_modelNonlinearConn hΩ_open hcone
    (inChartFinsler_halfSq_contDiffOn hF x₀) hhom
    (fun _ hp ↦ inChartFinsler_fundamentalTensor_nondegenerate hF x₀ (interior_subset hp.1) hp.2)
    (z := z) (y := y) ⟨hz, hy⟩ u
  rw [hfwd, ((isBerwaldConnection_iff I).1 hcov').2 x₀ z y hz hy u]
  have hxb : (extChartAt I x₀).symm z ∈ e.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (interior_subset hz)
  rw [christoffelMap_congr_basis (Module.finBasis ℝ E) bBas x₀ hxb y u]

end HorizontalConstancy

/-! ### 4. The $m$-Kropina Berwald One-Form Condition and Uniqueness -/

section MKropinaOneForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **m-Kropina Berwald one-form equation**: a `1`-form `f` satisfies the Berwald condition
for `(g, cov, b, m)` when at every `x : M` and `u v : T_x M`,
`(∇_u b)(v) = m g(f♯, b♯) g(u, v) + f(u) b(v) - m b(u) f(v)`. -/
def IsMKropinaBerwaldOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (m : ℝ)
    (f : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    cov.hom (CovariantDerivative.trivial (I := I) ℝ) b x u v =
      m * g x (g.sharp x (f x)) (g.sharp x (b x)) * g x u v +
        f x u * b x v - m * b x u * f x v

/-- Definitional expansion of `IsMKropinaBerwaldOneForm`. -/
theorem isMKropinaBerwaldOneForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (m : ℝ)
    (f : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsMKropinaBerwaldOneForm g cov b m f =
      (∀ (x : M) (u v : TangentSpace I x),
        cov.hom (CovariantDerivative.trivial (I := I) ℝ) b x u v =
          m * g x (g.sharp x (f x)) (g.sharp x (b x)) * g x u v +
            f x u * b x v - m * b x u * f x v) := by rfl

/-- Characterization of `IsMKropinaBerwaldOneForm`. -/
@[simp, grind =]
theorem isMKropinaBerwaldOneForm_iff {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {m : ℝ}
    {f : (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsMKropinaBerwaldOneForm g cov b m f ↔
      ∀ (x : M) (u v : TangentSpace I x),
        cov.hom (CovariantDerivative.trivial (I := I) ℝ) b x u v =
          m * g x (g.sharp x (f x)) (g.sharp x (b x)) * g x u v +
            f x u * b x v - m * b x u * f x v := by rfl

/-- **Uniqueness of the `m`-Kropina Berwald `1`-form**: in dimension `≥ 3`, for `m ≠ 0`, nowhere
vanishing `b`, and under the sharp non-nullness condition `m ≠ 1 ∨ ‖b_x‖²_g ≠ 0` at every `x : M`,
the `1`-form `f` satisfying `IsMKropinaBerwaldOneForm g cov b m f` is uniquely determined. -/
theorem IsMKropinaBerwaldOneForm.eq_of_isMKropinaBerwaldOneForm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {m : ℝ}
    {f₁ f₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hdim : 2 < Module.finrank ℝ E) (hm : m ≠ 0) (hb₀ : ∀ x : M, b x ≠ 0)
    (hnull : ∀ x : M, m ≠ 1 ∨ covectorNormSqManifold g b x ≠ 0)
    (h₁ : IsMKropinaBerwaldOneForm g cov b m f₁)
    (h₂ : IsMKropinaBerwaldOneForm g cov b m f₂) : f₁ = f₂ := by
  funext x
  let h : TangentSpace I x →L[ℝ] ℝ := f₁ x - f₂ x
  have hsharp_sub : g.sharp x h = g.sharp x (f₁ x) - g.sharp x (f₂ x) := by
    rw [eq_comm, g.eq_sharp_iff]; intro w; simp [h, map_sub, g.apply_sharp_apply]
  let α : ℝ := m * g x (g.sharp x h) (g.sharp x (b x))
  have heq : ∀ u v : TangentSpace I x, α * g x u v + h u * b x v - m * b x u * h v = 0 :=
    fun u v ↦ by
      have h1 := h₁ x u v; have h2 := h₂ x u v
      have hsub : m * g x (g.sharp x (f₁ x)) (g.sharp x (b x)) -
          m * g x (g.sharp x (f₂ x)) (g.sharp x (b x)) = α := by
        simp only [α, hsharp_sub, map_sub, sub_apply]; ring
      change α * g x u v + (f₁ x u - f₂ x u) * b x v - m * b x u * (f₁ x v - f₂ x v) = 0
      rw [← hsub]; linarith
  have hdim_x : 2 < Module.finrank ℝ (TangentSpace I x) := by
    rwa [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
  have hb_lin : (b x).toLinearMap ≠ 0 := fun h0 ↦
    hb₀ x (ContinuousLinearMap.ext fun v ↦ congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ ↦ L v) h0)
  obtain ⟨v₀, hv₀_ker, hv₀_q⟩ := exists_mem_ker_quad_ne_zero hdim_x (g.symm x) (g.nondegenerate x)
    hb_lin
  have hα : α = 0 := by
    have h0 := heq v₀ v₀
    rw [show b x v₀ = 0 from hv₀_ker, mul_zero, add_zero, mul_zero, zero_mul, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hv₀_q
  have hlin : ∀ u v : TangentSpace I x, h u * b x v = m * b x u * h v := fun u v ↦ by
    have h0 := heq u v; rw [hα, zero_mul, zero_add] at h0; linarith
  have ⟨w₀, hw₀⟩ : ∃ w₀ : TangentSpace I x, b x w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hb₀ x (ContinuousLinearMap.ext hall)
  have hker : ∀ u : TangentSpace I x, b x u = 0 → h u = 0 := fun u hu ↦ by
    have h0 := hlin u w₀; rw [hu, mul_zero, zero_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right hw₀
  let c : ℝ := h w₀ / b x w₀
  have hc_eq : h = c • b x := by
    ext u
    have h0 := hker (u - (b x u / b x w₀) • w₀) (by
      simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw₀])
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    simp only [smul_apply, smul_eq_mul, c, h0]; ring
  have hc0 : c = 0 := by
    rcases hnull x with hm1 | hν
    · have h0 := hlin w₀ w₀
      rw [hc_eq, smul_apply, smul_eq_mul] at h0
      have hfac : (1 - m) * c * (b x w₀ * b x w₀) = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
        (mul_ne_zero hw₀ hw₀))).resolve_left (sub_ne_zero.mpr hm1.symm)
    · have hsharp_c : g.sharp x h = c • g.sharp x (b x) := by
        rw [hc_eq, eq_comm, g.eq_sharp_iff]; intro w; simp [map_smul, g.apply_sharp_apply]
      have h0 : m * (c * covectorNormSqManifold g b x) = 0 := by
        simpa only [α, hsharp_c, map_smul, smul_apply, smul_eq_mul,
          covectorNormSqManifold_apply] using hα
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hm)).resolve_right hν
  exact sub_eq_zero.mp (by rw [hc_eq, hc0, zero_smul] : h = 0)

end MKropinaOneForm

/-! ### 5. Sufficiency and Conformal-Twist Connection Shift -/

section SufficiencyAndDifference

private theorem hasFDerivAt_bilin_diag_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (y : E) : HasFDerivAt (fun w : E ↦ B w w) (B y + B.flip y) y := by
  refine (B.hasFDerivAt.clm_apply (hasFDerivAt_id y)).congr_fderiv ?_
  ext u; simp [ContinuousLinearMap.flip_apply]

private theorem hasDerivAt_abs_rpow {r : ℝ} (hr : r ≠ 0) (p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |r| ^ p / r) r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · refine (((Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr hlt).ne')).comp r
      (hasDerivAt_neg r)).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt)
        fun t (ht : t < 0) ↦ congrArg (· ^ p) (abs_of_neg ht))).congr_deriv ?_
    rw [abs_of_neg hlt, Real.rpow_sub (neg_pos.mpr hlt), Real.rpow_one]; ring
  · refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hgt.ne')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt)
        fun t (ht : 0 < t) ↦ congrArg (· ^ p) (abs_of_pos ht))).congr_deriv ?_
    rw [abs_of_pos hgt, Real.rpow_sub hgt, Real.rpow_one]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma difference_addOneForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    (cov.addOneForm A).difference cov = A := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  ext x v u
  rw [CovariantDerivative.difference_apply_eq_extend, CovariantDerivative.addOneForm_apply,
    FiberBundle.extend_apply_self]
  simp

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_inChartCovector_left {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y))) (x₀ : M) (y : E) :
    ContDiffOn ℝ ∞ (fun z' ↦ b ((extChartAt I x₀).symm z')
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z') y))
      (extChartAt I x₀).target := by
  have hβ : ContMDiff I.tangent 𝓘(ℝ) ∞ (manifoldBeta b) := by
    rw [manifoldBeta_def]
    intro p
    exact (contMDiffAt_totalSpace_iff.mp
      ((hb.comp (contMDiff_proj (TangentSpace I))).clm_bundle_apply
        (E₂ := Trivial M ℝ) (contMDiff_id : ContMDiff I.tangent (I.prod 𝓘(ℝ, E)) ∞ _) p)).2
  simpa only [Function.comp_def, manifoldBeta_apply, id_eq] using contMDiffOn_iff_contDiffOn.mp
    (hβ.comp_contMDiffOn ((contMDiffOn_inChartTotalSpace x₀).comp
      ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn :
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E × E) ∞ (fun z' ↦ (z', y)) (extChartAt I x₀).target)
      fun _ hz' ↦ ⟨hz', trivial⟩))

variable [I.Boundaryless]

private theorem fderiv_chartMetric_diag_sub_christoffelMap
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    (cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) (y u : E) :
    let e := trivializationAt E (TangentSpace I) x₀
    let x := (extChartAt I x₀).symm z
    fderiv ℝ (fun z' ↦ g.chartMetric x₀ z' y y) z u -
      fderiv ℝ (fun y' ↦ g.chartMetric x₀ z y' y') y
        (christoffelMap (Module.finBasis ℝ E)
          (cov'.isCovariantDerivativeOn (s := e.baseSet)) x y u) =
      -2 * g x (e.symm x y) (cov'.difference cov x (e.symm x y) (e.symm x u)) := by
  intro e x
  have hxb : x ∈ e.baseSet := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  let Γ := christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet)) x
  let Γ' := christoffelMap (Module.finBasis ℝ E) (cov'.isCovariantDerivativeOn (s := e.baseSet)) x
  rw [fderiv_chartMetric_diag_eq_christoffelMap hcov (Module.finBasis ℝ E) x₀ hz y u]
  have hdiag : ∀ w : E, fderiv ℝ (fun y' ↦ g.chartMetric x₀ z y' y') y w =
      2 * g.chartMetric x₀ z y w := fun w ↦ by
    have h := DFunLike.congr_fun (hasFDerivAt_bilin_diag_self (g.chartMetric x₀ z) y).fderiv w
    have hs : g.chartMetric x₀ z w y = g.chartMetric x₀ z y w := (g.isSymm_chartMetric hz).eq w y
    simp only [add_apply, ContinuousLinearMap.flip_apply, hs] at h
    rw [h, two_mul]
  change fderiv ℝ (fun y' ↦ g.chartMetric x₀ z y' y') y (Γ y u) -
      fderiv ℝ (fun y' ↦ g.chartMetric x₀ z y' y') y (Γ' y u) = _
  have hsub := TauCeti.Manifold.symmL_christoffelMap_sub_christoffelMap
    (e := e) (Module.finBasis ℝ E) cov' cov hxb y u
  simp only [e.symmL_apply hxb] at hsub
  rw [← map_sub, hdiag, show Γ y u - Γ' y u = -(Γ' y u - Γ y u) by abel, map_neg,
    g.chartMetric_apply hz, hsub]
  ring

private theorem fderiv_inChartCovector_sub_christoffelMap
    (cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) (y u : E) :
    let e := trivializationAt E (TangentSpace I) x₀
    let x := (extChartAt I x₀).symm z
    fderiv ℝ (fun z' ↦ b ((extChartAt I x₀).symm z')
        (e.symm ((extChartAt I x₀).symm z') y)) z u -
      fderiv ℝ (fun y' ↦ b x (e.symm x y')) y
        (christoffelMap (Module.finBasis ℝ E)
          (cov'.isCovariantDerivativeOn (s := e.baseSet)) x y u) =
      cov'.hom (CovariantDerivative.trivial ℝ) b x (e.symm x u) (e.symm x y) := by
  intro e x
  have hx : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hxz : extChartAt I x₀ x = z := (extChartAt I x₀).right_inv hz
  have hbase : x ∈ e.baseSet := by simpa [e] using hx
  have hrhs : fderiv ℝ (fun y' ↦ b x (e.symm x y')) y
      (christoffelMap (Module.finBasis ℝ E) (cov'.isCovariantDerivativeOn (s := e.baseSet)) x y u) =
      b x (e.symm x (christoffelMap (Module.finBasis ℝ E)
        (cov'.isCovariantDerivativeOn (s := e.baseSet)) x y u)) := by
    rw [show (fun y' ↦ b x (e.symm x y')) = ⇑((b x).comp (e.symmL ℝ x)) by
      ext y'; simp [e.symmL_apply hbase], ContinuousLinearMap.fderiv]
    simp [e.symmL_apply hbase]
  let f₀ : E → ℝ := fun z' ↦ b ((extChartAt I x₀).symm z') (e.symm ((extChartAt I x₀).symm z') y)
  have hf₀_md : MDiffAt f₀ (extChartAt I x₀ x) := by
    rw [hxz]
    exact (((contDiffOn_inChartCovector_left hb x₀ y).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp)).mdifferentiableAt
  have hloc : (fun p : M ↦ b p (e.symm p y)) =ᶠ[𝓝 x] f₀ ∘ extChartAt I x₀ :=
    Filter.eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hx) fun p hp ↦ by
      dsimp only [Function.comp_apply, f₀]; rw [(extChartAt I x₀).left_inv hp]
  have hcomp : mvfderiv I (fun p ↦ b p (e.symm p y)) x (e.symm x u) = fderiv ℝ f₀ z u := by
    have hφ : mfderiv% (extChartAt I x₀) x (e.symm x u) = u := by
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hx),
        ← e.symmL_apply (R := ℝ) hbase]
      exact e.continuousLinearMapAt_symmL hbase u
    rw [hloc.mvfderiv_eq, mvfderiv_comp_apply x hf₀_md
      (mdifferentiableAt_extChartAt (I := I) (x := x₀) (y := x) (by simpa using hx)),
      hφ, mvfderiv_eq_fderiv, hxz]
    rfl
  have hhom := CovariantDerivative.hom_apply cov' (CovariantDerivative.trivial ℝ)
    ((hb.mdifferentiable (by simp)) x)
    (((contMDiffOn_symm_baseSet (n := 1) y).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hbase)) (e.symm x u)
  rw [CovariantDerivative.trivial_apply,
    covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
      (cov'.isCovariantDerivativeOn (s := e.baseSet)) hbase y u] at hhom
  rw [hrhs, ← hcomp, hhom]

private theorem fderiv_halfSq_inChartMKropina_sub_christoffelMap
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    (cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (m : ℝ) (x₀ : M) {z y : E} (hz : z ∈ (extChartAt I x₀).target)
    (hg₀ : g ((extChartAt I x₀).symm z)
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y)
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y) ≠ 0)
    (hb₀ : 0 < b ((extChartAt I x₀).symm z)
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y)) (u : E) :
    let e := trivializationAt E (TangentSpace I) x₀
    let x := (extChartAt I x₀).symm z
    let q := g x (e.symm x y) (e.symm x y)
    let β₀ := b x (e.symm x y)
    fderiv ℝ (fun z' ↦ halfSq (inChartFinsler I (mKropinaMetric g b m) x₀ z') y) z u -
      fderiv ℝ (halfSq (inChartFinsler I (mKropinaMetric g b m) x₀ z)) y
        (christoffelMap (Module.finBasis ℝ E)
          (cov'.isCovariantDerivativeOn (s := e.baseSet)) x y u) =
      (|q| ^ (1 + m) * β₀ ^ (-2 * m)) *
        (-(1 + m) / q * g x (e.symm x y) (cov'.difference cov x (e.symm x y) (e.symm x u)) -
          m / β₀ * cov'.hom (CovariantDerivative.trivial ℝ) b x (e.symm x u) (e.symm x y)) := by
  intro e x q β₀
  have hxb : x ∈ e.baseSet := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  let qf : E → E → ℝ := fun z' y' ↦ g.chartMetric x₀ z' y' y'
  let βf : E → E → ℝ := fun z' y' ↦
    b ((extChartAt I x₀).symm z') (e.symm ((extChartAt I x₀).symm z') y')
  let L₀ : ℝ × ℝ → ℝ := fun p ↦ (2⁻¹ : ℝ) * (|p.1| ^ (1 + m) * p.2 ^ (-2 * m))
  have hq_val : qf z y = q := g.chartMetric_apply hz y y
  have hβ_val : βf z y = β₀ := rfl
  have hhalf_eq : ∀ z' y', z' ∈ (extChartAt I x₀).target → 0 < βf z' y' →
      halfSq (inChartFinsler I (mKropinaMetric g b m) x₀ z') y' = L₀ (qf z' y', βf z' y') := by
    intro z' y' hz' hβ'
    rw [halfSq_apply, inChartFinsler_apply, mKropinaMetric_apply, manifoldAlpha_apply,
      manifoldBeta_apply, mul_pow, show qf z' y' = g ((extChartAt I x₀).symm z')
        (e.symm ((extChartAt I x₀).symm z') y') (e.symm ((extChartAt I x₀).symm z') y') from
        g.chartMetric_apply hz' y' y']
    dsimp only [L₀, βf]
    rw [show (Real.sqrt |g ((extChartAt I x₀).symm z') (e.symm ((extChartAt I x₀).symm z') y')
          (e.symm ((extChartAt I x₀).symm z') y')| ^ (1 + m)) ^ 2 =
        |g ((extChartAt I x₀).symm z') (e.symm ((extChartAt I x₀).symm z') y')
          (e.symm ((extChartAt I x₀).symm z') y')| ^ (1 + m) by
        rw [← Real.rpow_two, ← Real.rpow_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring,
      show (b ((extChartAt I x₀).symm z') (e.symm ((extChartAt I x₀).symm z') y') ^ (-m)) ^ 2 =
        b ((extChartAt I x₀).symm z') (e.symm ((extChartAt I x₀).symm z') y') ^ (-2 * m) by
        rw [← Real.rpow_two, ← Real.rpow_mul hβ'.le]; congr 1; ring]
  have hqz : DifferentiableAt ℝ (fun z' ↦ qf z' y) z :=
    ((((g.contDiffOn_chartMetric x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const y)).clm_apply (differentiableAt_const y)
  have hqy : DifferentiableAt ℝ (fun y' ↦ qf z y') y :=
    (hasFDerivAt_bilin_diag_self (g.chartMetric x₀ z) y).differentiableAt
  have hβz : DifferentiableAt ℝ (fun z' ↦ βf z' y) z :=
    ((contDiffOn_inChartCovector_left hb x₀ y).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp)
  have hβy : DifferentiableAt ℝ (fun y' ↦ βf z y') y := by
    rw [show (fun y' ↦ βf z y') = ⇑((b x).comp (e.symmL ℝ x)) by
      ext y'; simp only [ContinuousLinearMap.comp_apply, e.symmL_apply hxb, βf, x]]
    exact ContinuousLinearMap.differentiableAt _
  have hL₀_deriv : HasFDerivAt L₀
      ((2⁻¹ : ℝ) • (((1 + m) * |q| ^ (1 + m) / q * β₀ ^ (-2 * m)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (|q| ^ (1 + m) * (-2 * m * β₀ ^ (-2 * m) / β₀)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) (qf z y, βf z y) := by
    rw [hq_val, hβ_val]
    have hg₀' : q ≠ 0 := hg₀
    have hb₀' : 0 < β₀ := hb₀
    have h1 : HasFDerivAt ((fun t : ℝ ↦ |t| ^ (1 + m)) ∘ Prod.fst)
        (((1 + m) * |q| ^ (1 + m) / q) • ContinuousLinearMap.fst ℝ ℝ ℝ) (q, β₀) :=
      (hasDerivAt_abs_rpow hg₀' (1 + m)).comp_hasFDerivAt (q, β₀)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h2 : HasFDerivAt ((fun t : ℝ ↦ t ^ (-2 * m)) ∘ Prod.snd)
        ((-2 * m * β₀ ^ (-2 * m) / β₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, β₀) := by
      have hr : HasDerivAt (fun t : ℝ ↦ t ^ (-2 * m)) (-2 * m * β₀ ^ (-2 * m) / β₀) β₀ := by
        refine (Real.hasDerivAt_rpow_const (x := β₀) (p := -2 * m) (Or.inl hb₀'.ne')).congr_deriv ?_
        rw [Real.rpow_sub hb₀', Real.rpow_one]; ring
      exact hr.comp_hasFDerivAt (q, β₀) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine ((h1.mul h2).const_mul (2⁻¹ : ℝ)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b'⟩
    simp only [Function.comp_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hz_loc : (fun z' ↦ halfSq (inChartFinsler I (mKropinaMetric g b m) x₀ z') y) =ᶠ[𝓝 z]
      L₀ ∘ fun z' ↦ (qf z' y, βf z' y) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz,
      hβz.continuousAt.eventually (isOpen_Ioi.mem_nhds hb₀)] with z' hz' hβ'
    exact hhalf_eq z' y hz' hβ'
  have hy_loc : halfSq (inChartFinsler I (mKropinaMetric g b m) x₀ z) =ᶠ[𝓝 y]
      L₀ ∘ fun y' ↦ (qf z y', βf z y') := by
    filter_upwards [hβy.continuousAt.eventually (isOpen_Ioi.mem_nhds hb₀)] with y' hβ'
    exact hhalf_eq z y' hz hβ'
  have hdz := (hL₀_deriv.comp z (hqz.hasFDerivAt.prodMk hβz.hasFDerivAt)).fderiv
  have hdy := (hL₀_deriv.comp y (hqy.hasFDerivAt.prodMk hβy.hasFDerivAt)).fderiv
  rw [hz_loc.fderiv_eq, hy_loc.fderiv_eq, DFunLike.congr_fun hdz u, DFunLike.congr_fun hdy _]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hdq := fderiv_chartMetric_diag_sub_christoffelMap hcov cov' x₀ hz y u
  have hdβ := fderiv_inChartCovector_sub_christoffelMap cov' hb x₀ hz y u
  dsimp only [qf, βf] at hdq hdβ ⊢
  linear_combination
    (2⁻¹ * ((1 + m) * |q| ^ (1 + m) / q * β₀ ^ (-2 * m))) * hdq +
    (2⁻¹ * (|q| ^ (1 + m) * (-2 * m * β₀ ^ (-2 * m) / β₀))) * hdβ

/-- **Sufficiency and Connection Shift**: if `f` satisfies `IsMKropinaBerwaldOneForm g cov b m f`
for a Levi-Civita connection `cov` of `g`, then the conformally twisted connection
`cov.addOneForm ((-m) • g.conformalTwistForm f)` is a Berwald connection for
`(A, mKropinaMetric g b m)`. -/
theorem isBerwaldConnection_mKropinaMetric_of_isMKropinaBerwaldOneForm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    {m : ℝ} (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd) :
    IsBerwaldConnection I A (mKropinaMetric g b m)
      (cov.addOneForm ((-m) • g.conformalTwistForm f)) := by
  let cov' := cov.addOneForm ((-m) • g.conformalTwistForm f)
  have ht' : cov'.torsion = 0 :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov').1 <|
      CovariantDerivative.isTorsionFree_addOneForm
        ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2 hcov.torsion)
        fun x u v ↦ by simp only [Pi.smul_apply, smul_apply, g.conformalTwistForm_comm]
  refine IsBerwaldConnection.of_symmetric_horiz_const hA ht' fun x₀ z y hz hy u ↦ ?_
  let e := trivializationAt E (TangentSpace I) x₀
  let x := (extChartAt I x₀).symm z
  let yT : TangentSpace I x := e.symm x y
  let uT : TangentSpace I x := e.symm x u
  have hg₀ : g x yT yT ≠ 0 := (hdom _ hy).1
  have hb₀ : 0 < b x yT := (hdom _ hy).2
  have hsub := fderiv_halfSq_inChartMKropina_sub_christoffelMap hcov cov' hb m x₀ hz hg₀ hb₀ u
  dsimp only at hsub
  have hdiff : g x yT (cov'.difference cov x yT uT) = -m * f x uT * g x yT yT := by
    rw [difference_addOneForm cov ((-m) • g.conformalTwistForm f)]
    change g x yT ((-m) • g.conformalTwistForm f x yT uT) = _
    rw [map_smul, smul_eq_mul, g.apply_comm x yT, g.apply_conformalTwistForm, g.apply_comm x uT yT]
    ring
  have hhom : cov'.hom (CovariantDerivative.trivial ℝ) b x uT yT = (1 + m) * f x uT * b x yT := by
    rw [PseudoRiemannian.hom_addOneForm_conformalTwistForm_apply g cov f (-m)
      ((hb.mdifferentiable (by simp)) x) uT yT, hmkb x uT yT]
    ring
  change _ = (|g x yT yT| ^ (1 + m) * b x yT ^ (-2 * m)) *
    (-(1 + m) / g x yT yT * g x yT (cov'.difference cov x yT uT) -
      m / b x yT * cov'.hom (CovariantDerivative.trivial ℝ) b x uT yT) at hsub
  rw [hdiff, hhom] at hsub
  have hzero : -(1 + m) / g x yT yT * (-m * f x uT * g x yT yT) -
      m / b x yT * ((1 + m) * f x uT * b x yT) = 0 := by
    field_simp [hg₀, hb₀.ne']; ring
  rw [hzero, mul_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Smooth `m`-Kropina Berwald `1`-forms yield `IsBerwaldMetric` via the conformal twist shift. -/
theorem isBerwaldMetric_mKropinaMetric_of_isMKropinaBerwaldOneForm [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (f y)))
    {m : ℝ} (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd) :
    IsBerwaldMetric I A (mKropinaMetric g b m) :=
  (isBerwaldMetric_iff I).2 ⟨cov.addOneForm ((-m) • g.conformalTwistForm f),
    PseudoRiemannian.contMDiffCovariantDerivative_addOneForm_conformalTwistForm g cov hf (-m),
    isBerwaldConnection_mKropinaMetric_of_isMKropinaBerwaldOneForm hcov hb hmkb hA hdom⟩

end SufficiencyAndDifference

/-! ### 6. Necessity, Smoothness, and Uniqueness of the Berwald One-Form -/

section Necessity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma quad_mul_linear_eq_on_all_of_open
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V]
    {g S : LinearMap.BilinForm ℝ V} {b L : Module.Dual ℝ V}
    {U : Set V} (hU : IsOpen U) {y₀ : V} (hy₀ : y₀ ∈ U)
    (heq : ∀ y ∈ U, g y y * L y = b y * S y y) :
    ∀ y : V, g y y * L y = b y * S y y := by
  intro y
  let v : V := y - y₀
  have hcont : Continuous (fun t : ℝ ↦ y₀ + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen ((fun t : ℝ ↦ y₀ + t • v) ⁻¹' U) := hU.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ y₀ + t • v) ⁻¹' U := by simpa using hy₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  let c0 : ℝ := g y₀ y₀ * L y₀ - b y₀ * S y₀ y₀
  let c1 : ℝ := (g y₀ v + g v y₀) * L y₀ + g y₀ y₀ * L v -
    (b y₀ * (S y₀ v + S v y₀) + b v * S y₀ y₀)
  let c2 : ℝ := g v v * L y₀ + (g y₀ v + g v y₀) * L v -
    (b y₀ * S v v + b v * (S y₀ v + S v y₀))
  let c3 : ℝ := g v v * L v - b v * S v v
  let P : Polynomial ℝ :=
    Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
      Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3
  have hP_eval : ∀ t : ℝ, Polynomial.eval t P =
      g (y₀ + t • v) (y₀ + t • v) * L (y₀ + t • v) -
        b (y₀ + t • v) * S (y₀ + t • v) (y₀ + t • v) := fun t ↦ by
    simp only [P, c0, c1, c2, c3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  have hP_zero : P = 0 := by
    by_contra hne
    have hsub : Set.Ioo (-ε) ε ⊆ P.roots.toFinset := fun t ht ↦ by
      have htU : y₀ + t • v ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, hP_eval t, heq _ htU, sub_self]
    exact (Set.Ioo_infinite (by linarith)).mono hsub P.roots.toFinset.finite_toSet
  have h1 := hP_eval 1
  rw [hP_zero, Polynomial.eval_zero, one_smul, add_sub_cancel] at h1
  linarith

private lemma contMDiff_oneForm_of_trace_christoffel_sub [T2Space M]
    (cov' cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov' ∞] [ContMDiffCovariantDerivative cov ∞]
    (f : (x : M) → TangentSpace I x →L[ℝ] ℝ) (k : ℝ)
    (htr : ∀ (x : M) (u : TangentSpace I x),
      f x u = k * LinearMap.trace ℝ (TangentSpace I x) (cov'.difference cov x u).toLinearMap) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (f y)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (∞ + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let trMap : (E →L[ℝ] E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := fun T ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun u ↦ k * LinearMap.trace ℝ E (T u).toLinearMap
            map_add' := fun u v ↦ by simp [map_add, mul_add]
            map_smul' := fun c u ↦ by simp [map_smul, smul_eq_mul]; ring }
      map_add' := fun T₁ T₂ ↦ by
        ext u
        change k * LinearMap.trace ℝ E ((T₁ u + T₂ u).toLinearMap) =
          k * LinearMap.trace ℝ E (T₁ u).toLinearMap + k * LinearMap.trace ℝ E (T₂ u).toLinearMap
        rw [ContinuousLinearMap.toLinearMap_add, map_add, mul_add]
      map_smul' := fun c T ↦ by
        ext u
        change k * LinearMap.trace ℝ E ((c • T u).toLinearMap) =
          c * (k * LinearMap.trace ℝ E (T u).toLinearMap)
        rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]; ring }
  let trCLM : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) := trMap.toContinuousLinearMap
  refine (TauCeti.Manifold.contMDiff_hom_iff (W := Trivial M ℝ) f).2 fun Y hY x₀ ↦ ?_
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have : ContMDiffCovariantDerivativeOn E ∞ cov'.toFun e.baseSet :=
    cov'.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
  have hΓ'_sm : CMDiff[e.baseSet] ∞ (christoffelMap (Module.finBasis ℝ E)
      (cov'.isCovariantDerivativeOn (s := e.baseSet))) :=
    contMDiffOn_christoffelMap (n := ∞) (Module.finBasis ℝ E) _
  have hΓ_sm : CMDiff[e.baseSet] ∞ (christoffelMap (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e.baseSet))) :=
    contMDiffOn_christoffelMap (n := ∞) (Module.finBasis ℝ E) _
  have htr_sm : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fun x ↦ trCLM
      (christoffelMap (Module.finBasis ℝ E) (cov'.isCovariantDerivativeOn (s := e.baseSet)) x -
        christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet)) x))
      x₀ :=
    (trCLM.contDiff.contMDiff.comp_contMDiffOn (hΓ'_sm.sub hΓ_sm)).contMDiffAt
      (e.open_baseSet.mem_nhds hx₀)
  have hY_sm : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x ↦ (e ⟨x, Y x⟩).2) x₀ :=
    (contMDiffAt_section_iff (E := TangentSpace I) x₀).1 (hY x₀)
  rw [contMDiffAt_section_iff]
  refine (htr_sm.clm_apply hY_sm).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
  let u : E := (e ⟨x, Y x⟩).2
  have hu : e.symm x u = Y x := e.symm_apply_apply_mk hx (Y x)
  rw [show f x (Y x) = f x (e.symm x u) by rw [hu], htr x (e.symm x u)]
  change k * LinearMap.trace ℝ (TangentSpace I x)
      (cov'.difference cov x (e.symm x u)).toLinearMap =
    k * LinearMap.trace ℝ E ((christoffelMap (Module.finBasis ℝ E)
      (cov'.isCovariantDerivativeOn (s := e.baseSet)) x -
      christoffelMap (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e.baseSet)) x) u).toLinearMap
  congr 1
  let eqv : TangentSpace I x ≃ₗ[ℝ] E := (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv
  rw [← LinearMap.trace_conj' (cov'.difference cov x (e.symm x u)).toLinearMap eqv]
  congr 1; ext w
  change e.continuousLinearEquivAt ℝ x hx
      (cov'.difference cov x (e.symm x u) ((e.continuousLinearEquivAt ℝ x hx).symm w)) =
    (christoffelMap (Module.finBasis ℝ E) (cov'.isCovariantDerivativeOn (s := e.baseSet)) x -
      christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet)) x) u w
  have hsub := TauCeti.Manifold.symmL_christoffelMap_sub_christoffelMap
    (e := e) (Module.finBasis ℝ E) cov' cov hx u w
  simp only [e.symmL_apply hx] at hsub
  rw [e.continuousLinearEquivAt_symm_apply ℝ x hx, e.continuousLinearEquivAt_apply ℝ x hx, ← hsub]
  change (e ⟨x, e.symm x _⟩).2 = _
  rw [e.apply_mk_symm hx]
  simp only [sub_apply]

/-- **Necessity, Smoothness, and Uniqueness (`dim ≥ 3`)**: if `cov'` is a smooth Berwald
connection of a smooth `m`-Kropina metric (`m ≠ 0`, nowhere-vanishing smooth `b`) in dimension
`≥ 3`, then there exists a unique `1`-form `f` satisfying `IsMKropinaBerwaldOneForm g cov b m f`;
moreover `f` is `C^∞` smooth and `cov'` coincides with the conformally twisted connection
`cov.addOneForm ((-m) • g.conformalTwistForm f)`. -/
theorem existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection
    [T2Space M] [I.Boundaryless]
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov') :
    ∃ f : (x : M) → TangentSpace I x →L[ℝ] ℝ,
      IsMKropinaBerwaldOneForm g cov b m f ∧
      (∀ f', IsMKropinaBerwaldOneForm g cov b m f' → f' = f) ∧
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (f y)) ∧
      cov'.difference cov = (-m) • g.conformalTwistForm f ∧
      (∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x →
        cov' σ x = (cov.addOneForm ((-m) • g.conformalTwistForm f)) σ x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let D := cov'.difference cov
  have hD_comm : ∀ (x : M) (u v : TangentSpace I x), D x u v = D x v u :=
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov').2
      ((isBerwaldConnection_iff I).1 hcov').1).difference_apply_comm
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2 hcov.torsion)
  have hpoint : ∀ x : M, ∃ fx : TangentSpace I x →L[ℝ] ℝ,
      (∀ u v : TangentSpace I x,
        cov'.hom (CovariantDerivative.trivial ℝ) b x u v = (1 + m) * fx u * b x v) ∧
      (∀ u v : TangentSpace I x,
        D x u v = (-m) • (fx v • u + fx u • v - g x u v • g.sharp x fx)) := by
    intro x
    obtain ⟨y₀, hy₀⟩ := hA.isConicSubbundle.exists_mem_fiber x
    have hm_neg1 : m ≠ -1 :=
      (hA.mKropinaMetric_ne_neg_one (by omega) hy₀ (hdom _ hy₀).1 (hdom _ hy₀).2).1
    have h1m : 1 + m ≠ 0 := by intro h; exact hm_neg1 (by linarith)
    have hdim_x : 2 < Module.finrank ℝ (TangentSpace I x) := by
      rwa [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
    have hb_lin : (b x).toLinearMap ≠ 0 := fun h0 ↦
      hb₀ x (ContinuousLinearMap.ext fun v ↦ congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ ↦ L v) h0)
    have hU_open : IsOpen {y : TangentSpace I x | (⟨x, y⟩ : TangentBundle I M) ∈ A} := by
      simpa using hA.isConicSubbundle.fiberOpen x
    have hcubic : ∀ (u : TangentSpace I x),
        ∃ c : ℝ,
          (∀ y : TangentSpace I x,
            m * cov'.hom (CovariantDerivative.trivial ℝ) b x u y = c * b x y) ∧
          (∀ y w : TangentSpace I x,
            -(1 + m) / 2 * (g x y (D x w u) + g x w (D x y u)) = c * g x y w) := by
      intro u
      let Lu : Module.Dual ℝ (TangentSpace I x) :=
        m • (cov'.hom (CovariantDerivative.trivial ℝ) b x u).toLinearMap
      let Su : LinearMap.BilinForm ℝ (TangentSpace I x) :=
        { toFun := fun y ↦
            { toFun := fun w ↦ -(1 + m) / 2 * (g x y (D x w u) + g x w (D x y u))
              map_add' := fun w₁ w₂ ↦ by simp [map_add]; ring
              map_smul' := fun r w ↦ by simp [map_smul]; ring }
          map_add' := fun y₁ y₂ ↦ by ext w; simp [map_add]; ring
          map_smul' := fun r y ↦ by ext w; simp [map_smul]; ring }
      have hSu_sym : Su.IsSymm := ⟨fun y w ↦ by dsimp [Su]; ring⟩
      have heq_on : ∀ y ∈ {y : TangentSpace I x | (⟨x, y⟩ : TangentBundle I M) ∈ A},
          (g x).toBilinForm y y * Lu y = (b x).toLinearMap y * Su y y := by
        intro y hy
        let e := trivializationAt E (TangentSpace I) x
        let z := extChartAt I x x
        have hx_src : x ∈ (extChartAt I x).source := mem_extChartAt_source x
        have hz_tgt : z ∈ (extChartAt I x).target := (extChartAt I x).map_source hx_src
        have hz_int : z ∈ interior (extChartAt I x).target := by
          rwa [(isOpen_extChartAt_target (I := I) x).interior_eq]
        have hxz : (extChartAt I x).symm z = x := (extChartAt I x).left_inv hx_src
        have hxb : x ∈ e.baseSet := by simp [e]
        let yE : E := e.continuousLinearMapAt ℝ x y
        let uE : E := e.continuousLinearMapAt ℝ x u
        have hyE : e.symm x yE = y := by
          rw [← e.symmL_apply (R := ℝ) hxb]; exact e.symmL_continuousLinearMapAt hxb y
        have huE : e.symm x uE = u := by
          rw [← e.symmL_apply (R := ℝ) hxb]; exact e.symmL_continuousLinearMapAt hxb u
        have hyA : (⟨(extChartAt I x).symm z, e.symm ((extChartAt I x).symm z) yE⟩ :
            TangentBundle I M) ∈ A := by rwa [hxz, hyE]
        have hconst := fderiv_halfSq_inChartFinsler_eq_christoffelMap_of_isBerwaldConnection
          hA hcov' (Module.finBasis ℝ E) x hz_int hyA uE
        have hsub := fderiv_halfSq_inChartMKropina_sub_christoffelMap hcov cov' hb m x hz_tgt
          (hdom _ hyA).1 (hdom _ hyA).2 uE
        dsimp only at hsub
        rw [hconst, sub_self] at hsub
        dsimp only [e] at hyE huE
        rw [hxz, hyE, huE] at hsub
        have hc_pos : 0 < |g x y y| ^ (1 + m) * b x y ^ (-2 * m) :=
          mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hdom _ hy).1) _)
            (Real.rpow_pos_of_pos (hdom _ hy).2 _)
        have hfac : -(1 + m) / g x y y * g x y (D x y u) -
            m / b x y * cov'.hom (CovariantDerivative.trivial ℝ) b x u y = 0 :=
          (mul_eq_zero.mp hsub.symm).resolve_left hc_pos.ne'
        have hclear : -(1 + m) * g x y (D x y u) * b x y -
            m * cov'.hom (CovariantDerivative.trivial ℝ) b x u y * g x y y = 0 := by
          have hgne : g x y y ≠ 0 := (hdom _ hy).1
          have hbne : b x y ≠ 0 := (hdom _ hy).2.ne'
          field_simp [hgne, hbne] at hfac; linarith
        change g x y y * (m * cov'.hom (CovariantDerivative.trivial ℝ) b x u y) =
          b x y * (-(1 + m) / 2 * (g x y (D x y u) + g x y (D x y u)))
        linarith
      have heq_all := quad_mul_linear_eq_on_all_of_open hU_open hy₀ heq_on
      obtain ⟨c, hLc, hSc⟩ := exists_smul_eq_of_quad_mul_linear_eq_linear_mul_quad
        hdim_x (g.symm x) (g.nondegenerate x) hb_lin hSu_sym heq_all
      refine ⟨c, fun y ↦ ?_, fun y w ↦ ?_⟩
      · simpa [Lu] using congrArg (fun φ : Module.Dual ℝ (TangentSpace I x) ↦ φ y) hLc
      · simpa [Su] using
          congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I x) ↦ B y w) hSc
    choose cf hcf₁ hcf₂ using hcubic
    have ⟨w₀, hw₀⟩ : ∃ w₀ : TangentSpace I x, b x w₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hb₀ x (ContinuousLinearMap.ext hall)
    let fx_lin : TangentSpace I x →ₗ[ℝ] ℝ :=
      ((1 + m) * b x w₀)⁻¹ •
        { toFun := fun u ↦ cov'.hom (CovariantDerivative.trivial ℝ) b x u w₀
          map_add' := fun u₁ u₂ ↦ by simp
          map_smul' := fun r u ↦ by simp }
    let fx : TangentSpace I x →L[ℝ] ℝ := fx_lin.toContinuousLinearMap
    have hfx_eq : ∀ u : TangentSpace I x, cf u = m * (1 + m) * fx u := fun u ↦ by
      have h1 := hcf₁ u w₀
      change cf u = m * (1 + m) * (((1 + m) * b x w₀)⁻¹ *
        cov'.hom (CovariantDerivative.trivial ℝ) b x u w₀)
      have hbw : b x w₀ ≠ 0 := hw₀
      field_simp [h1m, hbw]; linarith
    have h1 : ∀ u v : TangentSpace I x,
        cov'.hom (CovariantDerivative.trivial ℝ) b x u v = (1 + m) * fx u * b x v := fun u v ↦ by
      have h := hcf₁ u v; rw [hfx_eq u] at h; exact mul_left_cancel₀ hm (by linarith)
    have h2 : ∀ u y w : TangentSpace I x,
        g x y (D x w u) + g x w (D x y u) = -2 * m * fx u * g x y w := fun u y w ↦ by
      have h := hcf₂ u y w; rw [hfx_eq u] at h
      have hfac : (1 + m) * (g x y (D x w u) + g x w (D x y u) + 2 * m * fx u * g x y w) = 0 := by
        linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left h1m]
    refine ⟨fx, h1, fun u v ↦ ?_⟩
    refine sub_eq_zero.mp ((g.nondegenerate x).2 _ fun w ↦ ?_)
    rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_eq_zero]
    have e1 := h2 u v w; have e2 := h2 v w u; have e3 := h2 w u v
    have hc1 : g x v (D x u w) = g x v (D x w u) := by rw [hD_comm x u w]
    have hc2 : g x u (D x w v) = g x u (D x v w) := by rw [hD_comm x w v]
    have hc3 : g x w (D x v u) = g x w (D x u v) := by rw [hD_comm x v u]
    have hgwD : g x w (D x u v) =
        -m * (fx u * g x v w + fx v * g x w u - fx w * g x u v) := by linarith
    rw [map_smul, map_sub, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
      g.apply_apply_sharp, g.apply_comm x w v]
    simp only [smul_eq_mul, ContinuousLinearMap.coe_coe]
    linarith
  choose f hf_hom hf_D using hpoint
  have hD_eq : cov'.difference cov = (-m) • g.conformalTwistForm f := by
    ext x u v
    rw [show cov'.difference cov x u v = D x u v from rfl, hf_D x u v]
    simp only [Pi.smul_apply, smul_apply, ContMDiffNondegenerateMetric.conformalTwistForm_apply]
  have hcov'_eq : ∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x →
      cov' σ x = (cov.addOneForm ((-m) • g.conformalTwistForm f)) σ x := fun σ x hσ ↦ by
    have hd := cov'.difference_apply cov hσ
    rw [hD_eq] at hd
    rw [CovariantDerivative.addOneForm_apply, add_comm]
    exact eq_add_of_sub_eq hd.symm
  have hmkb : IsMKropinaBerwaldOneForm g cov b m f := by
    intro x u v
    have hhom_eq : cov'.hom (CovariantDerivative.trivial ℝ) b x u v =
        (cov.addOneForm ((-m) • g.conformalTwistForm f)).hom
          (CovariantDerivative.trivial ℝ) b x u v := by
      let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
      have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
      rw [← FiberBundle.extend_apply_self E v,
        cov'.hom_apply (CovariantDerivative.trivial ℝ) ((hb.mdifferentiable (by simp)) x) hV u,
        (cov.addOneForm ((-m) • g.conformalTwistForm f)).hom_apply
          (CovariantDerivative.trivial ℝ) ((hb.mdifferentiable (by simp)) x) hV u,
        hcov'_eq V x hV]
    have h1 := hf_hom x u v
    rw [hhom_eq, PseudoRiemannian.hom_addOneForm_conformalTwistForm_apply g cov f (-m)
      ((hb.mdifferentiable (by simp)) x) u v] at h1
    linarith
  have hnull : ∀ x : M, m ≠ 1 ∨ covectorNormSqManifold g b x ≠ 0 := fun x ↦ by
    by_cases hν : covectorNormSqManifold g b x = 0
    · obtain ⟨y₀, hy₀⟩ := hA.isConicSubbundle.exists_mem_fiber x
      exact Or.inl (hA.mKropinaMetric_ne_one_of_null (by omega) hy₀ (hdom _ hy₀).1
        (hdom _ hy₀).2 hν)
    · exact Or.inr hν
  have huniq : ∀ f', IsMKropinaBerwaldOneForm g cov b m f' → f' = f := fun f' hf' ↦
    hf'.eq_of_isMKropinaBerwaldOneForm hdim hm hb₀ hnull hmkb
  have hf_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (f y)) := by
    refine contMDiff_oneForm_of_trace_christoffel_sub cov' cov f
      (-(1 / (m * (Module.finrank ℝ E : ℝ)))) fun x u ↦ ?_
    have htr : LinearMap.trace ℝ (TangentSpace I x) (cov'.difference cov x u).toLinearMap =
        (-m) * (Module.finrank ℝ E : ℝ) * f x u := by
      have heq : (cov'.difference cov x u).toLinearMap =
          (-m) • (g.conformalTwistForm f x u).toLinearMap := by
        ext w; rw [hD_eq]; rfl
      rw [heq, map_smul, smul_eq_mul, PseudoRiemannian.trace_conformalTwistForm g f x u, mul_assoc]
    have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [htr]; field_simp [hm, hdim_ne]
  exact ⟨f, hmkb, huniq, hf_smooth, hD_eq, hcov'_eq⟩

end Necessity

/-! ### 7. Skew-Symmetric Affine Ricci Formula -/

section SkewRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Skew-symmetric affine Ricci formula** for a conformally twisted Levi-Civita connection
`cov' = cov.addOneForm ((-m) • g.conformalTwistForm f)`:
`2⁻¹ * (cov'.ricciTensor x v u - cov'.ricciTensor x u v) = -(m * dim M / 2) * df_x(u, v)`. -/
theorem mKropina_skewRicci_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (f y)))
    (m : ℝ)
    [ContMDiffCovariantDerivative (cov.addOneForm ((-m) • g.conformalTwistForm f)) ∞]
    (x : M) (u v : TangentSpace I x) :
    let cov' := cov.addOneForm ((-m) • g.conformalTwistForm f)
    2⁻¹ * (cov'.ricciTensor x v u - cov'.ricciTensor x u v) =
      -(m * (Module.finrank ℝ E : ℝ) / 2) *
        TauCeti.mextDeriv (fun y ↦
          ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ 0 (f y)) x ![u, v] :=
  PseudoRiemannian.isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_half_sub
    g hcov hf m x u v

/-- **Skew-symmetric affine Ricci formula for any smooth Berwald connection** `cov'` of an
`m`-Kropina metric whose Berwald `1`-form is `f`. -/
theorem IsBerwaldConnection.mKropina_skewRicci_eq [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (f y)))
    {m : ℝ} (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov')
    (x : M) (u v : TangentSpace I x) :
    2⁻¹ * (cov'.ricciTensor x v u - cov'.ricciTensor x u v) =
      -(m * (Module.finrank ℝ E : ℝ) / 2) *
        TauCeti.mextDeriv (fun y ↦
          ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ 0 (f y)) x ![u, v] := by
  let cov'' := cov.addOneForm ((-m) • g.conformalTwistForm f)
  have _ : ContMDiffCovariantDerivative cov'' ∞ :=
    PseudoRiemannian.contMDiffCovariantDerivative_addOneForm_conformalTwistForm g cov hf (-m)
  have hcov'' : IsBerwaldConnection I A (mKropinaMetric g b m) cov'' :=
    isBerwaldConnection_mKropinaMetric_of_isMKropinaBerwaldOneForm hcov hb hmkb hA hdom
  rw [hcov'.ricciTensor_eq hA hcov'' x]
  exact FinslerGeometry.mKropina_skewRicci_eq g hcov hf m x u v

end SkewRicci

/-! ### 8. Nowhere-Null Exactness Formula for $f$ -/

section NowhereNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Nowhere-null `f` formula**: if `f` satisfies `IsMKropinaBerwaldOneForm g cov b m f` for a
Levi-Civita connection `cov` of `g`, and `b` is nowhere null (`‖b_x‖²_g ≠ 0` everywhere), then
`f = d (log √|‖b‖²_g|)` is globally exact. -/
theorem isMKropinaBerwaldOneForm_nowhereNull_eq_mvfderiv_log_sqrt
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    {m : ℝ} (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    (hν : ∀ x : M, covectorNormSqManifold g b x ≠ 0) :
    ∀ (x : M) (u : TangentSpace I x),
      f x u = mvfderiv I (fun y ↦ Real.log (Real.sqrt |covectorNormSqManifold g b y|)) x u := by
  intro x u
  let B : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (b y)
  have hB_sm : CMDiff ∞ (T% B) := g.contMDiff_sharp le_rfl hb
  have hB : MDiffAt (T% B) x := (hB_sm.mdifferentiable (by simp)) x
  have hν_deriv : mvfderiv I (covectorNormSqManifold g b) x u =
      2 * f x u * covectorNormSqManifold g b x := by
    have hcomp := hcov.isMetricCompatible.mvfderiv_eq hB hB u
    have hhom := cov.hom_apply (CovariantDerivative.trivial ℝ)
      ((hb.mdifferentiable (by simp)) x) hB u
    rw [CovariantDerivative.trivial_apply] at hhom
    rw [show (fun y ↦ g y (B y) (B y)) = covectorNormSqManifold g b from
      funext fun y ↦ (covectorNormSqManifold_apply g b y).symm] at hcomp
    rw [show (fun y ↦ b y (B y)) = covectorNormSqManifold g b from
      funext fun y ↦ (covectorNormSqManifold_eq_eval g b y).symm] at hhom
    have hsym : g x (B x) (cov B x u) = g x (cov B x u) (B x) := g.apply_comm x _ _
    have hb_cov : b x (cov B x u) = g x (B x) (cov B x u) :=
      (g.apply_sharp_apply x (b x) (cov B x u)).symm
    have h2 : mvfderiv I (covectorNormSqManifold g b) x u =
        2 * cov.hom (CovariantDerivative.trivial ℝ) b x u (B x) := by
      rw [hhom, hb_cov, hsym]; linarith [hcomp]
    rw [h2, hmkb x u (B x), g.apply_apply_sharp x (b x) u, g.apply_sharp_apply x (f x) (B x),
      ← covectorNormSqManifold_eq_eval g b x]
    simp only [ContinuousLinearMap.coe_coe]
    ring
  have hfun : (fun y ↦ Real.log (Real.sqrt |covectorNormSqManifold g b y|)) =
      (fun t : ℝ ↦ Real.log t / 2) ∘ covectorNormSqManifold g b := by
    ext y; simp only [Function.comp_apply, Real.log_sqrt (abs_nonneg _), Real.log_abs]
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log t / 2) ((covectorNormSqManifold g b x)⁻¹ / 2)
      (covectorNormSqManifold g b x) :=
    (Real.hasDerivAt_log (hν x)).div_const 2
  have hν_md : MDiffAt (covectorNormSqManifold g b) x :=
    ((contMDiff_covectorNormSqManifold g hb).mdifferentiable (by simp)) x
  rw [hfun, TauCeti.mvfderiv_comp_apply_of_differentiableAt hd_log.differentiableAt hν_md u,
    hd_log.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hν_deriv]
  field_simp [hν x]
  exact (mul_div_cancel_right₀ _ (hν x)).symm

end NowhereNull

/-! ### 9. Non-Degenerate Three-Dimensional Witnesses -/

section Witnesses

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

private abbrev I₃ : ModelWithCorners ℝ E₃ E₃ := 𝓘(ℝ, E₃)

private theorem contMDiff_constCovector3 (L : E₃ →L[ℝ] ℝ) :
    ContMDiff I₃ (I₃.prod 𝓘(ℝ, E₃ →L[ℝ] ℝ)) ∞
      (fun y : E₃ ↦ TotalSpace.mk' (E₃ →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I₃ z →L[ℝ] ℝ) y L) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := E₃) (V := TangentSpace I₃) (F₂ := ℝ) (W := Trivial E₃ ℝ) (c := fun _ ↦ L)
    fun _ _ _ _ ↦ ?_
  ext u
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

private theorem flat_hom_constCovector3 (L : E₃ →L[ℝ] ℝ) (x : E₃) :
    (CovariantDerivative.leviCivitaConnection I₃ E₃).hom (CovariantDerivative.trivial ℝ)
      (fun y : E₃ ↦ (L : TangentSpace I₃ y →L[ℝ] ℝ)) x = 0 := by
  ext a v
  let b : (y : E₃) → TangentSpace I₃ y →L[ℝ] ℝ := fun _ ↦ L
  let vE : E₃ := v
  let aE : E₃ := a
  let V : Π y : E₃, TangentSpace I₃ y := fun _ ↦ vE
  have hV : MDifferentiableAt I₃ I₃.tangent (T% V) x :=
    ((_root_.contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt
      (by simp)
  have hhom := CovariantDerivative.hom_apply (CovariantDerivative.leviCivitaConnection I₃ E₃)
    (CovariantDerivative.trivial ℝ)
    (A := b) (((contMDiff_constCovector3 L).mdifferentiable (by simp)) x) hV a
  have htriv : (CovariantDerivative.trivial ℝ) (fun y ↦ b y (V y)) x a = 0 := by
    rw [CovariantDerivative.trivial_apply, mvfderiv_eq_fderiv]
    change fderiv ℝ (fun _ : E₃ ↦ L vE) x aE = 0
    rw [(hasFDerivAt_const (L vE) x).fderiv, zero_apply]
  have hlc : CovariantDerivative.leviCivitaConnection I₃ E₃ V x a = 0 :=
    DFunLike.congr_fun (TauCeti.Manifold.leviCivitaConnection_const_model_space vE x) a
  change ((CovariantDerivative.leviCivitaConnection I₃ E₃).hom (CovariantDerivative.trivial ℝ)
    b x a) (V x) = (0 : TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x →L[ℝ] ℝ) a v
  rw [hhom, htriv, hlc, zero_apply, zero_apply]
  change (0 : ℝ) - L (0 : E₃) = 0
  rw [map_zero, sub_zero]

private theorem covectorNormSqManifold_euclidean3_proj0 (x : E₃) :
    covectorNormSqManifold (ContMDiffNondegenerateMetric.ofRiemannianBundle I₃ E₃)
      (fun y : E₃ ↦ (EuclideanSpace.proj (0 : Fin 3) : TangentSpace I₃ y →L[ℝ] ℝ)) x = 1 := by
  let g₀ := ContMDiffNondegenerateMetric.ofRiemannianBundle I₃ E₃
  let b₀ : (y : E₃) → TangentSpace I₃ y →L[ℝ] ℝ := fun _ ↦ EuclideanSpace.proj (0 : Fin 3)
  let e₀E : E₃ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hsharp : g₀.sharp x (b₀ x) = e₀E :=
    ((g₀.eq_sharp_iff x e₀E (b₀ x)).2 fun w ↦
      (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I₃ E₃ x e₀E w).trans
        (by let wE : E₃ := w; change inner ℝ e₀E wE = EuclideanSpace.proj 0 wE
            simp [e₀E, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left])).symm
  change covectorNormSqManifold g₀ b₀ x = 1
  rw [covectorNormSqManifold_eq_eval, hsharp]
  change EuclideanSpace.proj (0 : Fin 3) e₀E = 1
  simp [e₀E]

/-- **Parallel 3D Euclidean Kropina witness**: on `EuclideanSpace ℝ (Fin 3)` with the standard
metric and constant `1`-form `dx₀`, the flat Levi-Civita connection is a Berwald connection for
the `m = 1` Kropina metric, `f = 0` is the unique Berwald `1`-form, and `(0, e₀)` lies in the
conic domain. -/
theorem euclidean3_kropina_parallel_witness :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let I₃ : ModelWithCorners ℝ E₃ E₃ := 𝓘(ℝ, E₃)
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I₃ E₃
    let cov := CovariantDerivative.leviCivitaConnection I₃ E₃
    let b : (x : E₃) → TangentSpace I₃ x →L[ℝ] ℝ := fun _ ↦ EuclideanSpace.proj 0
    let e₀ : TangentSpace I₃ (0 : E₃) := EuclideanSpace.basisFun (Fin 3) ℝ 0
    IsBerwaldConnection I₃ (mKropinaConicDomain g b 1) (mKropinaMetric g b 1) cov ∧
      IsMKropinaBerwaldOneForm g cov b 1 0 ∧
      (∀ f', IsMKropinaBerwaldOneForm g cov b 1 f' → f' = 0) ∧
      (⟨0, e₀⟩ : TangentBundle I₃ E₃) ∈ mKropinaConicDomain g b 1 := by
  intro E₃ I₃ g cov b e₀
  have hcov : g.IsLeviCivitaConnection cov :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I₃ E₃
  have hb := contMDiff_constCovector3 (EuclideanSpace.proj 0)
  have hpar : ∀ x : E₃, cov.hom (CovariantDerivative.trivial ℝ) b x = 0 :=
    flat_hom_constCovector3 (EuclideanSpace.proj 0)
  have hmkb0 : IsMKropinaBerwaldOneForm g cov b 1 0 := fun x u v ↦ by
    rw [hpar x]; simp
  have hb_ne : ∀ x : E₃, b x ≠ 0 := fun x hx ↦ by
    have h0 := DFunLike.congr_fun hx (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    change EuclideanSpace.proj (0 : Fin 3) (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 0 at h0
    simp at h0
  refine ⟨isBerwaldConnection_mKropinaMetric_of_isParallel hcov hb hpar
      isManifoldFinslerMetric_euclidean3_kropina.1
      (fun _ hp ↦ let h := mem_mKropinaConicDomain_iff.1 hp; ⟨h.1, h.2.1⟩),
    hmkb0,
    fun f' hf' ↦ hf'.eq_of_isMKropinaBerwaldOneForm (by rw [finrank_euclideanSpace_fin]; norm_num)
      one_ne_zero hb_ne
      (fun x ↦ Or.inr (by rw [covectorNormSqManifold_euclidean3_proj0 x]; exact one_ne_zero)) hmkb0,
    isManifoldFinslerMetric_euclidean3_kropina.2⟩

/-- **Conformal-rescaling 3D Kropina witness with nonzero `f = dψ`**: on `EuclideanSpace ℝ (Fin 3)`
with `ψ(x) = x₀`, conformally rescaled metric `g = e^{2 ψ} g₀`, Levi-Civita connection `cov`, and
`1`-form `b = e^{2 ψ} dx₀`, the nonzero `1`-form `f = dx₀` is the unique Berwald `1`-form for
`m = 1`, agrees with `d (log √|‖b‖²_g|)`, and yields a smooth Berwald connection via the conformal
twist shift. -/
theorem euclidean3_kropina_conformal_witness :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let I₃ : ModelWithCorners ℝ E₃ E₃ := 𝓘(ℝ, E₃)
    let g₀ := ContMDiffNondegenerateMetric.ofRiemannianBundle I₃ E₃
    let cov₀ := CovariantDerivative.leviCivitaConnection I₃ E₃
    let ψ : E₃ → ℝ := fun x ↦ EuclideanSpace.proj 0 x
    let φ : E₃ → ℝ := fun x ↦ Real.exp (2 * ψ x)
    let hφ : ContMDiff I₃ 𝓘(ℝ) ∞ φ :=
      ((contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3)).contDiff).exp).contMDiff
    let g := g₀.rescale φ hφ (fun _ ↦ (Real.exp_pos _).ne')
    let f : (x : E₃) → TangentSpace I₃ x →L[ℝ] ℝ := fun _ ↦ EuclideanSpace.proj 0
    let cov := cov₀.addOneForm (g₀.conformalTwistForm f)
    let b : (x : E₃) → TangentSpace I₃ x →L[ℝ] ℝ := fun x ↦ φ x • EuclideanSpace.proj 0
    let e₀ : TangentSpace I₃ (0 : E₃) := EuclideanSpace.basisFun (Fin 3) ℝ 0
    g.IsLeviCivitaConnection cov ∧
      IsMKropinaBerwaldOneForm g cov b 1 f ∧
      f 0 e₀ ≠ 0 ∧
      IsManifoldFinslerMetric I₃ (mKropinaConicDomain g b 1) (mKropinaMetric g b 1) ∧
      IsBerwaldConnection I₃ (mKropinaConicDomain g b 1) (mKropinaMetric g b 1)
        (cov.addOneForm ((-1 : ℝ) • g.conformalTwistForm f)) ∧
      (∀ (x : E₃) (u : TangentSpace I₃ x),
        f x u = mvfderiv I₃ (fun y ↦ Real.log (Real.sqrt |covectorNormSqManifold g b y|)) x u) ∧
      (⟨0, e₀⟩ : TangentBundle I₃ E₃) ∈ mKropinaConicDomain g b 1 := by
  intro E₃ I₃ g₀ cov₀ ψ φ hφ g f cov b e₀
  have hcov₀ : g₀.IsLeviCivitaConnection cov₀ :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I₃ E₃
  have hψ : ContMDiff I₃ 𝓘(ℝ) ∞ ψ :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).contMDiff
  have hdψ : ∀ x : E₃, mvfderiv I₃ ψ x = f x := fun x ↦ by
    ext u
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (EuclideanSpace.proj (0 : Fin 3) : E₃ →L[ℝ] ℝ) x u =
      (EuclideanSpace.proj (0 : Fin 3) : E₃ →L[ℝ] ℝ) u
    rw [ContinuousLinearMap.fderiv]
  have hcov : g.IsLeviCivitaConnection cov := by
    have hlc := hcov₀.rescale_exp hψ
    have htw : g₀.conformalTwistForm (fun y ↦ mvfderiv I₃ ψ y) = g₀.conformalTwistForm f := by
      ext x u v; simp only [ContMDiffNondegenerateMetric.conformalTwistForm_apply, hdψ]
    simpa only [g, φ, cov, htw] using hlc
  have hb₀_sm := contMDiff_constCovector3 (EuclideanSpace.proj 0)
  have hb_sm : ContMDiff I₃ (I₃.prod 𝓘(ℝ, E₃ →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E₃ →L[ℝ] ℝ)
      (E := fun z : E₃ ↦ TangentSpace I₃ z →L[ℝ] ℝ) y (b y)) :=
    hφ.smul_section hb₀_sm
  have hmkb : IsMKropinaBerwaldOneForm g cov b 1 f := by
    intro x u v
    have hφ_deriv : mvfderiv I₃ φ x u = 2 * φ x * f x u := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (Real.exp (2 * ψ x) * 2) (ψ x) := by
        simpa using ((hasDerivAt_id (ψ x)).const_mul 2).exp
      have hm := TauCeti.mvfderiv_comp_apply_of_differentiableAt
        (φ := fun t : ℝ ↦ Real.exp (2 * t)) hd.differentiableAt
        ((hψ.mdifferentiable (by simp)) x) u
      change mvfderiv I₃ ((fun t : ℝ ↦ Real.exp (2 * t)) ∘ ψ) x u = _
      rw [hm, hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hdψ]
      ring
    have hcov₀_b : cov₀.hom (CovariantDerivative.trivial ℝ) b x u v = 2 * f x u * b x v := by
      have hf_sm : ContMDiff I₃ (I₃.prod 𝓘(ℝ, E₃ →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E₃ →L[ℝ] ℝ)
          (E := fun z : E₃ ↦ TangentSpace I₃ z →L[ℝ] ℝ) y (f y)) := hb₀_sm
      change cov₀.hom (CovariantDerivative.trivial ℝ) (fun y ↦ φ y • f y) x u v = _
      rw [PseudoRiemannian.hom_trivial_smul_apply cov₀ ((hφ.mdifferentiable (by simp)) x)
        ((hf_sm.mdifferentiable (by simp)) x) u v, hφ_deriv,
        flat_hom_constCovector3 (EuclideanSpace.proj 0) x]
      simp only [zero_apply, mul_zero, add_zero, b, f]
      change 2 * φ x * EuclideanSpace.proj (0 : Fin 3) u * EuclideanSpace.proj (0 : Fin 3) v =
        2 * EuclideanSpace.proj (0 : Fin 3) u * (φ x * EuclideanSpace.proj (0 : Fin 3) v)
      ring
    have hcov_b := PseudoRiemannian.hom_addOneForm_conformalTwistForm_apply g₀ cov₀ f 1
      ((hb_sm.mdifferentiable (by simp)) x) u v
    rw [show cov₀.addOneForm ((1 : ℝ) • g₀.conformalTwistForm f) = cov by simp [cov],
      hcov₀_b] at hcov_b
    have hsharp_eq : g x (g.sharp x (f x)) (g.sharp x (b x)) * g x u v =
        g₀ x (g₀.sharp x (f x)) (g₀.sharp x (b x)) * g₀ x u v := by
      rw [ContMDiffNondegenerateMetric.rescale_sharp, ContMDiffNondegenerateMetric.rescale_sharp,
        ContMDiffNondegenerateMetric.rescale_apply, ContMDiffNondegenerateMetric.rescale_apply]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hφne : φ x ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hφne]
    linarith [hcov_b, hsharp_eq]
  have hf_ne : f 0 e₀ ≠ 0 := by
    change EuclideanSpace.proj (0 : Fin 3) (EuclideanSpace.basisFun (Fin 3) ℝ 0) ≠ 0; simp
  have hb_ne : ∀ x : E₃, b x ≠ 0 := fun x hx ↦ by
    have h0 := DFunLike.congr_fun hx (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    change φ x * EuclideanSpace.proj (0 : Fin 3) (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 0 at h0
    simp [φ, (Real.exp_pos _).ne'] at h0
  have hν : ∀ x : E₃, covectorNormSqManifold g b x = φ x := fun x ↦ by
    have h1 := covectorNormSqManifold_rescale (g := g₀) (g' := g) (Real.exp_pos (2 * ψ x)).ne'
      (fun u v ↦ ContMDiffNondegenerateMetric.rescale_apply g₀ φ hφ _ x u v) b
    have h2 : covectorNormSqManifold g₀ b x =
        φ x ^ 2 * covectorNormSqManifold g₀ f x := by
      have hsharp : g₀.sharp x (b x) = φ x • g₀.sharp x (f x) :=
        ((g₀.eq_sharp_iff x _ (b x)).2 fun w ↦ by
          simp only [map_smul, smul_apply, g₀.apply_sharp_apply, smul_eq_mul, b, f]; rfl).symm
      rw [covectorNormSqManifold_apply, hsharp, covectorNormSqManifold_apply]
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [h1, h2, covectorNormSqManifold_euclidean3_proj0 x, mul_one]
    have hφne : φ x ≠ 0 := (Real.exp_pos _).ne'
    change (φ x)⁻¹ * (φ x ^ 2) = φ x
    field_simp [hφne]
  have hν_ne : ∀ x : E₃, covectorNormSqManifold g b x ≠ 0 := fun x ↦ by
    rw [hν x]; exact (Real.exp_pos _).ne'
  have hA : IsManifoldFinslerMetric I₃ (mKropinaConicDomain g b 1) (mKropinaMetric g b 1) :=
    isManifoldFinslerMetric_mKropinaMetric g hb_sm (by norm_num) hb_ne (fun x ↦ Or.inr (hν_ne x))
  have hmem : (⟨0, e₀⟩ : TangentBundle I₃ E₃) ∈ mKropinaConicDomain g b 1 := by
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have h00 : g 0 e₀ e₀ = 1 := by
      rw [ContMDiffNondegenerateMetric.rescale_apply]
      have h1 : g₀ 0 e₀ e₀ = 1 :=
        (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I₃ E₃ 0 _ _).trans
          (by change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ 0)
                (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1
              simp [EuclideanSpace.basisFun_apply])
      simp [φ, hψ0, h1]
    have hb0 : 0 < b 0 e₀ := by
      change (0 : ℝ) < φ 0 * EuclideanSpace.proj (0 : Fin 3) (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      simp [φ, hψ0]
    rw [mem_mKropinaConicDomain_iff]
    refine ⟨by norm_num [h00], hb0, ?_⟩
    rw [mKropinaDetFactor_apply, h00, hν 0]; simp [φ, hψ0]
  exact ⟨hcov, hmkb, hf_ne, hA,
    isBerwaldConnection_mKropinaMetric_of_isMKropinaBerwaldOneForm hcov hb_sm hmkb hA
      (fun _ hp ↦ let h := mem_mKropinaConicDomain_iff.1 hp; ⟨h.1, h.2.1⟩),
    isMKropinaBerwaldOneForm_nowhereNull_eq_mvfderiv_log_sqrt hcov hb_sm hmkb hν_ne,
    hmem⟩

end Witnesses

end FinslerGeometry
