module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Analytic.Germ
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Meromorphic.Germ
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Analytic.Hadamard
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.SingularDirection

/-!
# Local Commutative Algebra, Cotangent Duality, and One-Variable Valuation Theory of Analytic Germs

Scalar algebra, local ring, integral domain, cotangent space, and one-variable discrete valuation
and meromorphic fraction-field theory of `TauCeti.analyticGerms 𝕜 a` at `a ∈ E` over a nontrivially
normed field `𝕜`. Radial convergence establishes the local-ring and domain properties without
completeness or finite-dimensionality; over `ℝ` or `ℂ` in finite dimensions, Hadamard's lemma gives
coordinate generation of `𝔪` and `𝔪 / 𝔪² ≃ₗ[𝕜] StrongDual 𝕜 E`; for `E = 𝕜`, Taylor expansion,
the uniformizer `z - a`, and punctured restriction yield the DVR and meromorphic fraction field.

## Main declarations

* `TauCeti.analyticGerms.instAlgebra`, `TauCeti.analyticGerms.eval`,
  `TauCeti.analyticGerms.pullbackAlgHom`, `TauCeti.analyticGerms.germFDeriv`,
  `TauCeti.analyticGerms.coordGerm`: algebra structure, evaluation, differential, and coordinates.
* `TauCeti.analyticGerms.isUnit_iff`, `TauCeti.analyticGerms.instIsLocalRing`,
  `TauCeti.analyticGerms.residueFieldEquiv`, `TauCeti.analyticGerms.residueFieldAlgEquiv`: units,
  local ring, and residue field isomorphisms.
* `AnalyticAt.eventuallyEq_zero_iff_forall_line`: radial line-identity principle over any
  nontrivially normed field (the `IsDomain` instance comes from `TauCeti.Analysis.Analytic.Germ`).
* `TauCeti.analyticGerms.maximalIdeal_eq_span_coordGerm`,
  `TauCeti.analyticGerms.mem_maximalIdeal_sq_iff`, `TauCeti.analyticGerms.cotangentLinearEquiv`,
  `TauCeti.analyticGerms.finrank_cotangent`: coordinate generation and cotangent duality.
* `TauCeti.analyticGerms.taylorSeriesAlgHom`, `TauCeti.analyticGerms.uniformizer`,
  `TauCeti.analyticGerms.instIsDiscreteValuationRing`, `TauCeti.analyticGerms.toMeromorphicGerms`,
  `TauCeti.analyticGerms.fractionRingAlgEquivMeromorphicGerms`: Taylor embedding, DVR, and
  meromorphic fraction field.

## References

* Cristhian Garay-López, Johana Luviano-Flores, Carla Valencia-Negrete, *Elementary solutions of
  ordinary tropical differential equations, and vanishing orders of solutions of algebraic
  differential equations*, arXiv:2606.21829 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Polynomial Topology

section RadialLineIdentity

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **General radial line-identity principle.** Over any nontrivially normed field `𝕜` (without
completeness or archimedean assumptions), a map `f : E → F` analytic at `a ∈ E` vanishes near `a`
if and only if for every direction `v ∈ E`, `t ↦ f (a + t • v)` vanishes near `0 ∈ 𝕜`. -/
theorem AnalyticAt.eventuallyEq_zero_iff_forall_line {f : E → F} {a : E} (hf : AnalyticAt 𝕜 f a) :
    f =ᶠ[𝓝 a] 0 ↔ ∀ v : E, (fun t : 𝕜 ↦ f (a + t • v)) =ᶠ[𝓝 0] 0 := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · have hline : Tendsto (fun t : 𝕜 ↦ a + t • v) (𝓝 0) (𝓝 a) := by
      have hcont : Continuous fun t : 𝕜 ↦ a + t • v := by fun_prop
      simpa using hcont.tendsto (0 : 𝕜)
    exact hline.eventually h
  · obtain ⟨p, r, hp⟩ := hf
    have hp0 (n : ℕ) (v : E) : p n (fun _ ↦ v) = 0 :=
      (hp.hasFPowerSeriesAt.eventually_apply_add_smul_eq_zero_iff.1 (h v)) n
    filter_upwards [Metric.eball_mem_nhds a hp.r_pos] with x hx
    have hxa : x - a ∈ Metric.eball (0 : E) r := by
      rwa [Metric.mem_eball, edist_zero_right, ← eDist_eq_eNorm_sub]
    have hsum := hp.hasSum hxa
    rw [add_sub_cancel] at hsum; simp only [hp0] at hsum; exact hsum.unique hasSum_zero

end RadialLineIdentity

namespace TauCeti.analyticGerms

section AlgebraAndDifferential

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Constant functions `E → 𝕜` endow `TauCeti.analyticGerms 𝕜 a` with its `𝕜`-algebra structure. -/
instance instAlgebra (a : E) : Algebra 𝕜 (analyticGerms 𝕜 a) :=
  RingHom.toAlgebra
    { toFun c := ⟨Germ.const c, mem_analyticGerms_iff.2 ⟨fun _ ↦ c, analyticAt_const, rfl⟩⟩
      map_zero' := rfl, map_one' := rfl, map_add' _ _ := rfl, map_mul' _ _ := rfl }

@[simp, norm_cast] theorem coe_algebraMap (a : E) (c : 𝕜) :
    ((algebraMap 𝕜 (analyticGerms 𝕜 a) c : analyticGerms 𝕜 a) : Germ (𝓝 a) 𝕜) = Germ.const c := rfl

/-- The algebra map `𝕜 → analyticGerms 𝕜 a` sends `c` to the germ of `fun _ ↦ c`. -/
theorem algebraMap_apply (a : E) (c : 𝕜) :
    algebraMap 𝕜 (analyticGerms 𝕜 a) c = ofAnalyticAt (fun _ : E ↦ c) analyticAt_const :=
  Subtype.ext (by rw [coe_algebraMap, coe_ofAnalyticAt]; rfl)

@[simp] theorem ofAnalyticAt_const {a : E} (c : 𝕜) :
    ofAnalyticAt (fun _ : E ↦ c) analyticAt_const = algebraMap 𝕜 (analyticGerms 𝕜 a) c :=
  (algebraMap_apply a c).symm

@[simp, norm_cast] theorem coe_smul {a : E} (c : 𝕜) (φ : analyticGerms 𝕜 a) :
    ((c • φ : analyticGerms 𝕜 a) : Germ (𝓝 a) 𝕜) = c • (φ : Germ (𝓝 a) 𝕜) := by
  obtain ⟨f, _, hφ⟩ := mem_analyticGerms_iff.1 φ.property
  rw [Algebra.smul_def, Subring.coe_mul, coe_algebraMap, ← hφ, ← Germ.coe_smul]
  exact (Germ.coe_mul (fun _ ↦ c) f).symm.trans (Germ.coe_eq.2 (.of_forall fun _ ↦ smul_eq_mul c _))

@[simp] theorem ofAnalyticAt_smul {a : E} (c : 𝕜) (f : E → 𝕜) (hf : AnalyticAt 𝕜 f a) :
    ofAnalyticAt (c • f) (analyticAt_const.smul hf) = c • ofAnalyticAt f hf :=
  Subtype.ext (by rw [coe_ofAnalyticAt, coe_smul, coe_ofAnalyticAt, Germ.coe_smul])

/-- Base-point evaluation `𝒪_{E, a}(𝕜) →ₐ[𝕜] 𝕜` sending the germ of `f` at `a` to `f a`. -/
def eval (a : E) : analyticGerms 𝕜 a →ₐ[𝕜] 𝕜 where
  toFun φ := (φ : Germ (𝓝 a) 𝕜).liftOn (fun f ↦ f a) fun _ _ h ↦ h.self_of_nhds
  map_zero' := rfl
  map_one' := rfl
  map_add' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [← ofAnalyticAt_add, coe_ofAnalyticAt, coe_ofAnalyticAt, coe_ofAnalyticAt]; rfl
  map_mul' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [← ofAnalyticAt_mul, coe_ofAnalyticAt, coe_ofAnalyticAt, coe_ofAnalyticAt]; rfl
  commutes' _ := rfl

/-- Unfolding lemma for base-point evaluation `eval a` in terms of `Filter.Germ.liftOn`. -/
theorem eval_def (a : E) (φ : analyticGerms 𝕜 a) :
    eval a φ = (φ : Germ (𝓝 a) 𝕜).liftOn (fun f ↦ f a) (fun _ _ h ↦ h.self_of_nhds) := by rfl

@[simp, grind =] theorem eval_ofAnalyticAt {a : E} (f : E → 𝕜) (hf : AnalyticAt 𝕜 f a) :
    eval a (ofAnalyticAt f hf) = f a := by rw [eval_def, coe_ofAnalyticAt]; rfl

/-- Base-point evaluation sends a constant germ `algebraMap 𝕜 _ c` back to `c`. -/
theorem eval_algebraMap (a : E) (c : 𝕜) :
    eval a (algebraMap 𝕜 (analyticGerms 𝕜 a) c) = c := (eval a).commutes c

/-- Base-point evaluation `eval a : analyticGerms 𝕜 a →ₐ[𝕜] 𝕜` is surjective. -/
theorem eval_surjective (a : E) : Surjective (eval (𝕜 := 𝕜) a) :=
  fun c ↦ ⟨algebraMap 𝕜 _ c, eval_algebraMap a c⟩

/-- Contravariant `𝕜`-algebra pullback of analytic germs along `g : E → F` with `g a = b`. -/
def pullbackAlgHom {a : E} {b : F} (g : E → F) (hg : AnalyticAt 𝕜 g a) (hga : g a = b) :
    analyticGerms 𝕜 b →ₐ[𝕜] analyticGerms 𝕜 a where
  toRingHom := pullback g hg hga
  commutes' c := by
    change pullback g hg hga (algebraMap 𝕜 _ c) = algebraMap 𝕜 _ c
    rw [algebraMap_apply, pullback_ofAnalyticAt]; exact ofAnalyticAt_const c

@[simp, grind =] theorem pullbackAlgHom_apply {a : E} {b : F} (g : E → F)
    (hg : AnalyticAt 𝕜 g a) (hga : g a = b) (φ : analyticGerms 𝕜 b) :
    pullbackAlgHom g hg hga φ = pullback g hg hga φ := by rfl

@[simp] theorem pullback_algebraMap {a : E} {b : F} (g : E → F) (hg : AnalyticAt 𝕜 g a)
    (hga : g a = b) (c : 𝕜) :
    pullback g hg hga (algebraMap 𝕜 (analyticGerms 𝕜 b) c) = algebraMap 𝕜 (analyticGerms 𝕜 a) c :=
  (pullbackAlgHom g hg hga).commutes c

/-- Contravariant pullback commutes with base-point evaluation. -/
@[simp] theorem eval_pullback {a : E} {b : F} (g : E → F) (hg : AnalyticAt 𝕜 g a) (hga : g a = b)
    (φ : analyticGerms 𝕜 b) : eval a (pullback g hg hga φ) = eval b φ := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  rw [pullback_ofAnalyticAt, eval_ofAnalyticAt, eval_ofAnalyticAt, Function.comp_apply, hga]

/-- The **germ Fréchet differential** `d_a : analyticGerms 𝕜 a →ₗ[𝕜] StrongDual 𝕜 E` sending the
germ of any analytic representative `f` at `a` to `fderiv 𝕜 f a`. -/
noncomputable def germFDeriv (a : E) : analyticGerms 𝕜 a →ₗ[𝕜] StrongDual 𝕜 E where
  toFun φ := (φ : Germ (𝓝 a) 𝕜).liftOn (fun f ↦ fderiv 𝕜 f a) fun _ _ h ↦ h.fderiv_eq
  map_add' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [← ofAnalyticAt_add, coe_ofAnalyticAt, coe_ofAnalyticAt, coe_ofAnalyticAt]
    exact fderiv_add hf.differentiableAt hg.differentiableAt
  map_smul' c φ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
    rw [← ofAnalyticAt_smul, coe_ofAnalyticAt, coe_ofAnalyticAt]
    exact fderiv_const_smul hf.differentiableAt c

/-- Unfolding lemma for `germFDeriv a` in terms of `Filter.Germ.liftOn`. -/
theorem germFDeriv_def (a : E) (φ : analyticGerms 𝕜 a) :
    germFDeriv a φ =
      (φ : Germ (𝓝 a) 𝕜).liftOn (fun f ↦ fderiv 𝕜 f a) (fun _ _ h ↦ h.fderiv_eq) := by rfl

@[simp, grind =] theorem germFDeriv_ofAnalyticAt {a : E} (f : E → 𝕜) (hf : AnalyticAt 𝕜 f a) :
    germFDeriv a (ofAnalyticAt f hf) = fderiv 𝕜 f a := by rw [germFDeriv_def, coe_ofAnalyticAt]; rfl

@[simp] theorem germFDeriv_algebraMap (a : E) (c : 𝕜) :
    germFDeriv a (algebraMap 𝕜 (analyticGerms 𝕜 a) c) = 0 := by
  rw [algebraMap_apply, germFDeriv_ofAnalyticAt, fderiv_const_apply]

@[simp] theorem germFDeriv_one (a : E) : germFDeriv a (1 : analyticGerms 𝕜 a) = 0 := by
  simpa using germFDeriv_algebraMap a (1 : 𝕜)

/-- The **Leibniz product rule** for the germ Fréchet differential `germFDeriv`. -/
theorem germFDeriv_mul {a : E} (φ ψ : analyticGerms 𝕜 a) :
    germFDeriv a (φ * ψ) = eval a φ • germFDeriv a ψ + eval a ψ • germFDeriv a φ := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
  rw [← ofAnalyticAt_mul, germFDeriv_ofAnalyticAt, germFDeriv_ofAnalyticAt,
    germFDeriv_ofAnalyticAt, eval_ofAnalyticAt, eval_ofAnalyticAt]
  exact fderiv_mul hf.differentiableAt hg.differentiableAt

/-- The **centered linear coordinate germ** `ζ_{a, ℓ}` at `a` associated to `ℓ : StrongDual 𝕜 E`,
represented by `x ↦ ℓ (x - a)`. -/
def coordGerm (a : E) (ℓ : StrongDual 𝕜 E) : analyticGerms 𝕜 a :=
  ofAnalyticAt (fun x ↦ ℓ (x - a)) ((ℓ.analyticAt _).comp (analyticAt_id.sub analyticAt_const))

/-- Unfolding lemma for the centered linear coordinate germ `coordGerm a ℓ`. -/
theorem coordGerm_def (a : E) (ℓ : StrongDual 𝕜 E) : coordGerm a ℓ =
    ofAnalyticAt (fun x ↦ ℓ (x - a)) ((ℓ.analyticAt _).comp (analyticAt_id.sub analyticAt_const)) :=
  by rfl

@[simp] theorem coe_coordGerm (a : E) (ℓ : StrongDual 𝕜 E) :
    ((coordGerm a ℓ : analyticGerms 𝕜 a) : Germ (𝓝 a) 𝕜) = (fun x ↦ ℓ (x - a) : E → 𝕜) := by
  rw [coordGerm_def, coe_ofAnalyticAt]

@[simp, grind =] theorem eval_coordGerm (a : E) (ℓ : StrongDual 𝕜 E) :
    eval a (coordGerm a ℓ) = 0 := by rw [coordGerm_def, eval_ofAnalyticAt, sub_self, map_zero]

/-- The germ Fréchet differential of `coordGerm a ℓ` is `ℓ`. -/
@[simp, grind =] theorem germFDeriv_coordGerm (a : E) (ℓ : StrongDual 𝕜 E) :
    germFDeriv a (coordGerm a ℓ) = ℓ := by
  rw [coordGerm_def, germFDeriv_ofAnalyticAt]
  simpa only [Function.comp_def, map_sub, id_eq, ContinuousLinearMap.comp_id] using
    (ℓ.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)).fderiv

/-- A scalar analytic germ at `a` is a unit if and only if its value at `a` is nonzero. -/
@[simp, grind =] theorem isUnit_iff {a : E} {φ : analyticGerms 𝕜 a} : IsUnit φ ↔ eval a φ ≠ 0 := by
  refine ⟨fun h ↦ (h.map (eval a).toRingHom).ne_zero, fun hne ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; rw [eval_ofAnalyticAt] at hne
  refine IsUnit.of_mul_eq_one (ofAnalyticAt (fun x ↦ (f x)⁻¹) (hf.inv hne)) ?_
  rw [← ofAnalyticAt_mul, ← ofAnalyticAt_one]; apply ofAnalyticAt_congr
  filter_upwards [hf.continuousAt.eventually_ne hne] with x hx using mul_inv_cancel₀ hx

/-- Contravariant pullback along an analytic map preserving base points is a local morphism. -/
instance instIsLocalHomPullback {a : E} {b : F} (g : E → F) (hg : AnalyticAt 𝕜 g a)
    (hga : g a = b) : IsLocalHom (pullback g hg hga) where
  map_nonunit _ hφ := by rw [isUnit_iff, eval_pullback] at hφ; exact isUnit_iff.2 hφ

/-- The ring of scalar analytic germs at `a` is a local ring. -/
instance instIsLocalRing (a : E) : IsLocalRing (analyticGerms 𝕜 a) := by
  apply IsLocalRing.of_nonunits_add; intro φ ψ hφ hψ
  rw [mem_nonunits_iff, isUnit_iff, not_not] at hφ hψ ⊢; rw [map_add, hφ, hψ, add_zero]

/-- The unique maximal ideal of `analyticGerms 𝕜 a` is the kernel of base-point evaluation. -/
theorem maximalIdeal_eq_ker_eval (a : E) :
    IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) = RingHom.ker (eval a).toRingHom := by
  ext φ
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, not_not, RingHom.mem_ker]; rfl

/-- A scalar analytic germ belongs to the maximal ideal at `a` iff its evaluation at `a` is `0`. -/
@[grind =] theorem mem_maximalIdeal_iff {a : E} {φ : analyticGerms 𝕜 a} :
    φ ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) ↔ eval a φ = 0 := by
  rw [maximalIdeal_eq_ker_eval, RingHom.mem_ker]; rfl

/-- Every centered linear coordinate germ `coordGerm a ℓ` lies in the maximal ideal at `a`. -/
theorem coordGerm_mem_maximalIdeal (a : E) (ℓ : StrongDual 𝕜 E) :
    coordGerm a ℓ ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) := by
  rw [mem_maximalIdeal_iff, eval_coordGerm]

/-- Base-point evaluation identifies the residue field of `analyticGerms 𝕜 a` with `𝕜`. -/
noncomputable def residueFieldEquiv (a : E) :
    IsLocalRing.ResidueField (analyticGerms 𝕜 a) ≃+* 𝕜 :=
  (Ideal.quotEquivOfEq (maximalIdeal_eq_ker_eval a)).trans
    ((eval a).toRingHom.quotientKerEquivOfSurjective (eval_surjective a))

/-- Unfolding lemma for `residueFieldEquiv a`. -/
theorem residueFieldEquiv_def (a : E) :
    residueFieldEquiv (𝕜 := 𝕜) a =
      (Ideal.quotEquivOfEq (maximalIdeal_eq_ker_eval a)).trans
        ((eval a).toRingHom.quotientKerEquivOfSurjective (eval_surjective a)) := by rfl

@[simp] theorem residueFieldEquiv_residue (a : E) (φ : analyticGerms 𝕜 a) :
    residueFieldEquiv a (IsLocalRing.residue (analyticGerms 𝕜 a) φ) = eval a φ := by
  let hker := maximalIdeal_eq_ker_eval (𝕜 := 𝕜) a
  have h1 := Ideal.quotEquivOfEq_mk hker φ
  have h2 := RingHom.quotientKerEquivOfSurjective_apply_mk (eval_surjective (𝕜 := 𝕜) a) φ
  change ((eval (𝕜 := 𝕜) a).toRingHom.quotientKerEquivOfSurjective (eval_surjective (𝕜 := 𝕜) a))
      (Ideal.quotEquivOfEq hker
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (analyticGerms 𝕜 a)) φ)) =
    (eval (𝕜 := 𝕜) a).toRingHom φ
  exact (congrArg _ h1).trans h2

@[simp] theorem residueFieldEquiv_symm_apply (a : E) (c : 𝕜) :
    (residueFieldEquiv a).symm c =
      IsLocalRing.residue (analyticGerms 𝕜 a) (algebraMap 𝕜 (analyticGerms 𝕜 a) c) := by
  apply (residueFieldEquiv a).injective
  rw [RingEquiv.apply_symm_apply, residueFieldEquiv_residue, eval_algebraMap]

/-- Base-point evaluation identifies `ResidueField (analyticGerms 𝕜 a) ≃ₐ[𝕜] 𝕜`. -/
noncomputable def residueFieldAlgEquiv (a : E) :
    IsLocalRing.ResidueField (analyticGerms 𝕜 a) ≃ₐ[𝕜] 𝕜 :=
  AlgEquiv.ofCommutes (e := residueFieldEquiv a) fun c ↦ by
    change residueFieldEquiv a (IsLocalRing.residue (analyticGerms 𝕜 a) (algebraMap 𝕜 _ c)) = c
    rw [residueFieldEquiv_residue, eval_algebraMap]

/-- Unfolding lemma for `residueFieldAlgEquiv a` in terms of `residueFieldEquiv a`. -/
theorem residueFieldAlgEquiv_def (a : E) (x : IsLocalRing.ResidueField (analyticGerms 𝕜 a)) :
    residueFieldAlgEquiv a x = residueFieldEquiv a x := by rfl

@[simp] theorem residueFieldAlgEquiv_residue (a : E) (φ : analyticGerms 𝕜 a) :
    residueFieldAlgEquiv a (IsLocalRing.residue (analyticGerms 𝕜 a) φ) = eval a φ :=
  residueFieldEquiv_residue a φ

@[simp] theorem residueFieldAlgEquiv_symm_apply (a : E) (c : 𝕜) :
    (residueFieldAlgEquiv a).symm c =
      IsLocalRing.residue (analyticGerms 𝕜 a) (algebraMap 𝕜 (analyticGerms 𝕜 a) c) :=
  residueFieldEquiv_symm_apply a c

/-- Over any nontrivially normed field `𝕜`, every germ in the square `𝔪²` of the maximal ideal
vanishes at `a` together with its Fréchet differential. -/
theorem mem_maximalIdeal_sq_imp {a : E} {φ : analyticGerms 𝕜 a}
    (hφ : φ ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) ^ 2) :
    eval a φ = 0 ∧ germFDeriv a φ = 0 := by
  refine ⟨mem_maximalIdeal_iff.1 (Ideal.pow_le_self (by decide) hφ), ?_⟩
  rw [pow_two] at hφ
  refine Submodule.mul_induction_on hφ (fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_) (fun ψ₁ ψ₂ h₁ h₂ ↦ ?_)
  · rw [germFDeriv_mul, mem_maximalIdeal_iff.1 hψ₁, mem_maximalIdeal_iff.1 hψ₂]; ext v; simp
  · rw [map_add, h₁, h₂, add_zero]

end AlgebraAndDifferential

section CotangentDuality

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Hadamard coordinate factorization** of an analytic germ vanishing at `a` over `ℝ` or `ℂ` on
a finite-dimensional normed space `E` with basis `b`. -/
theorem exists_eq_sum_coordGerm_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 E)
    {a : E} {φ : analyticGerms 𝕜 a} (hφ : eval a φ = 0) :
    ∃ q : ι → analyticGerms 𝕜 a,
      φ = ∑ i, coordGerm a (LinearMap.toContinuousLinearMap (b.coord i)) * q i ∧
      ∀ i, eval a (q i) = germFDeriv a φ (b i) := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; rw [eval_ofAnalyticAt] at hφ
  obtain ⟨G, hG, hGa, hGeq⟩ := hf.exists_analyticAt_eventually_sub_eq
  have hqi (i : ι) : AnalyticAt 𝕜 (fun x ↦ G x (b i)) a :=
    ((ContinuousLinearMap.apply 𝕜 𝕜 (b i)).analyticAt _).comp hG
  refine ⟨fun i ↦ ofAnalyticAt (fun x ↦ G x (b i)) (hqi i), ?_, fun i ↦ ?_⟩
  · apply Subtype.ext; rw [coe_ofAnalyticAt, AddSubmonoidClass.coe_finsetSum]
    have hev : f =ᶠ[𝓝 a] ∑ i, (fun x ↦ b.coord i (x - a)) * fun x ↦ G x (b i) := by
      filter_upwards [hGeq] with x hx
      rw [hφ, sub_zero] at hx; rw [hx]
      conv_lhs => rw [← b.sum_repr (x - a)]
      simp [map_sum]
    rw [Germ.coe_eq.2 hev, ← Germ.coe_coeRingHom (l := 𝓝 a), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Germ.coe_coeRingHom, Subring.coe_mul, coe_coordGerm, coe_ofAnalyticAt,
      LinearMap.coe_toContinuousLinearMap', Germ.coe_mul]
  · rw [eval_ofAnalyticAt, germFDeriv_ofAnalyticAt, hGa]

/-- **Coordinate generation of the maximal ideal** by centered basis coordinates over `ℝ` or `ℂ`
on a finite-dimensional normed space `E`. -/
theorem maximalIdeal_eq_span_coordGerm {ι : Type*} (b : Module.Basis ι 𝕜 E) (a : E) :
    IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) =
      Ideal.span (Set.range fun i ↦ coordGerm a (LinearMap.toContinuousLinearMap (b.coord i))) := by
  refine le_antisymm (fun φ hφ ↦ ?_) <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun i ↦
    coordGerm_mem_maximalIdeal a _
  have := Module.Finite.finite_basis b; have := Fintype.ofFinite ι
  obtain ⟨q, rfl, -⟩ := exists_eq_sum_coordGerm_mul b (mem_maximalIdeal_iff.1 hφ)
  exact sum_mem fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **Square-ideal jet characterization.** Over `ℝ` or `ℂ` in finite dimensions, an analytic germ
belongs to `𝔪²` if and only if both its value and its Fréchet differential at `a` vanish. -/
theorem mem_maximalIdeal_sq_iff {a : E} {φ : analyticGerms 𝕜 a} :
    φ ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) ^ 2 ↔
      eval a φ = 0 ∧ germFDeriv a φ = 0 := by
  refine ⟨mem_maximalIdeal_sq_imp, fun ⟨hev, hdf⟩ ↦ ?_⟩
  obtain ⟨q, rfl, hq⟩ := exists_eq_sum_coordGerm_mul (Module.finBasis 𝕜 E) hev
  rw [pow_two]; refine sum_mem fun i _ ↦ Ideal.mul_mem_mul (coordGerm_mem_maximalIdeal a _) ?_
  rw [mem_maximalIdeal_iff, hq i, hdf, zero_apply]

/-- **Cotangent space isomorphism** `𝔪 / 𝔪² ≃ₗ[𝕜] StrongDual 𝕜 E` induced by `germFDeriv a` over
`ℝ` or `ℂ` on a finite-dimensional normed space `E`. -/
noncomputable def cotangentLinearEquiv (a : E) :
    (IsLocalRing.maximalIdeal (analyticGerms 𝕜 a)).Cotangent ≃ₗ[𝕜] StrongDual 𝕜 E :=
  { toFun v := Quotient.liftOn' v
      (fun s : IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) ↦ germFDeriv a s.val) fun s t hst ↦ by
        have hker :
            s - t ∈ LinearMap.ker (IsLocalRing.maximalIdeal (analyticGerms 𝕜 a)).toCotangent := by
          rw [Ideal.toCotangent, Submodule.ker_mkQ]; exact (Submodule.quotientRel_def _).1 hst
        exact sub_eq_zero.1 <| by
          rw [← map_sub]
          exact (mem_maximalIdeal_sq_iff.1
            ((Ideal.mem_toCotangent_ker (IsLocalRing.maximalIdeal (analyticGerms 𝕜 a))).1 hker)).2
    map_add' x y := by
      obtain ⟨s, rfl⟩ := Ideal.toCotangent_surjective _ x
      obtain ⟨t, rfl⟩ := Ideal.toCotangent_surjective _ y; exact map_add (germFDeriv a) s.val t.val
    map_smul' c x := by
      obtain ⟨s, rfl⟩ := Ideal.toCotangent_surjective _ x
      change germFDeriv a (algebraMap 𝕜 (analyticGerms 𝕜 a) c • s).val = c • germFDeriv a s.val
      change germFDeriv a (algebraMap 𝕜 (analyticGerms 𝕜 a) c * s.val) = c • germFDeriv a s.val
      rw [← Algebra.smul_def, map_smul]
    invFun ℓ := (IsLocalRing.maximalIdeal (analyticGerms 𝕜 a)).toCotangent
      ⟨coordGerm a ℓ, coordGerm_mem_maximalIdeal a ℓ⟩
    left_inv x := by
      obtain ⟨s, rfl⟩ := Ideal.toCotangent_surjective _ x
      refine (Ideal.toCotangent_eq _).2 <| mem_maximalIdeal_sq_iff.2 ⟨?_, ?_⟩
      · rw [map_sub, eval_coordGerm, mem_maximalIdeal_iff.1 s.property, sub_zero]
      · change germFDeriv a (coordGerm a (germFDeriv a s.val) - s.val) = 0
        rw [map_sub, germFDeriv_coordGerm, sub_self]
    right_inv ℓ := germFDeriv_coordGerm a ℓ }

@[simp, grind =] theorem cotangentLinearEquiv_toCotangent (a : E)
    (s : IsLocalRing.maximalIdeal (analyticGerms 𝕜 a)) :
    cotangentLinearEquiv a (Ideal.toCotangent (IsLocalRing.maximalIdeal (analyticGerms 𝕜 a)) s) =
      germFDeriv a s.val := by rfl

@[simp, grind =] theorem cotangentLinearEquiv_symm_apply (a : E) (ℓ : StrongDual 𝕜 E) :
    (cotangentLinearEquiv a).symm ℓ =
      Ideal.toCotangent _ ⟨coordGerm a ℓ, coordGerm_mem_maximalIdeal a ℓ⟩ := by rfl

/-- Over `ℝ` or `ℂ` in finite dimensions, the `𝕜`-vector space dimension of the cotangent space
`𝔪 / 𝔪²` of `analyticGerms 𝕜 a` equals `Module.finrank 𝕜 E`. -/
theorem finrank_cotangent (a : E) :
    Module.finrank 𝕜 (IsLocalRing.maximalIdeal (analyticGerms 𝕜 a)).Cotangent =
      Module.finrank 𝕜 E := by
  rw [(cotangentLinearEquiv a).finrank_eq]
  exact LinearEquiv.finrank_eq
    ((Module.finBasis 𝕜 E).equivFun.trans (Module.finBasis 𝕜 E).dualBasis.equivFun.symm |>.trans
      { toFun := LinearMap.toContinuousLinearMap, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, invFun := ContinuousLinearMap.toLinearMap,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).symm

end CotangentDuality

section OneVariable

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Divided-difference Taylor expansion at `a ∈ 𝕜` descends to a `𝕜`-algebra homomorphism
`TauCeti.analyticGerms 𝕜 a →ₐ[𝕜] PowerSeries 𝕜`. -/
noncomputable def taylorSeriesAlgHom (a : 𝕜) : analyticGerms 𝕜 a →ₐ[𝕜] PowerSeries 𝕜 where
  toFun φ := (φ : Germ (𝓝 a) 𝕜).liftOn (fun f ↦ TauCeti.taylorSeries f a)
    fun _ _ h ↦ TauCeti.taylorSeries_congr h
  map_zero' := (TauCeti.taylorSeries_const (a := a) (0 : 𝕜)).trans (map_zero PowerSeries.C)
  map_one' := (TauCeti.taylorSeries_const (a := a) (1 : 𝕜)).trans (map_one PowerSeries.C)
  map_add' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [← ofAnalyticAt_add, coe_ofAnalyticAt, coe_ofAnalyticAt, coe_ofAnalyticAt]
    exact TauCeti.taylorSeries_add hf hg
  map_mul' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [← ofAnalyticAt_mul, coe_ofAnalyticAt, coe_ofAnalyticAt, coe_ofAnalyticAt]
    exact TauCeti.taylorSeries_mul hf hg
  commutes' c := by
    change TauCeti.taylorSeries (fun _ : 𝕜 ↦ c) a = algebraMap 𝕜 (PowerSeries 𝕜) c
    rw [TauCeti.taylorSeries_const, PowerSeries.algebraMap_eq]

/-- Unfolding lemma for `taylorSeriesAlgHom a` in terms of `Filter.Germ.liftOn`. -/
theorem taylorSeriesAlgHom_def (a : 𝕜) (φ : analyticGerms 𝕜 a) :
    taylorSeriesAlgHom a φ = (φ : Germ (𝓝 a) 𝕜).liftOn (fun f ↦ TauCeti.taylorSeries f a)
      (fun _ _ h ↦ TauCeti.taylorSeries_congr h) := by rfl

@[simp, grind =] theorem taylorSeriesAlgHom_ofAnalyticAt {a : 𝕜} (f : 𝕜 → 𝕜)
    (hf : AnalyticAt 𝕜 f a) :
    taylorSeriesAlgHom a (ofAnalyticAt f hf) = TauCeti.taylorSeries f a := by
  rw [taylorSeriesAlgHom_def, coe_ofAnalyticAt]; rfl

/-- The formal Taylor series homomorphism `taylorSeriesAlgHom a` is injective over any nontrivially
normed field `𝕜`. -/
theorem taylorSeriesAlgHom_injective (a : 𝕜) : Injective (taylorSeriesAlgHom (𝕜 := 𝕜) a) := by
  rw [injective_iff_map_eq_zero]; intro φ hφ
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; rw [taylorSeriesAlgHom_ofAnalyticAt] at hφ
  have hcopy : AnalyticAt 𝕜 f a := hf; obtain ⟨p, _, hp_ball⟩ := hcopy
  have hp : HasFPowerSeriesAt f p a := hp_ball.hasFPowerSeriesAt
  have hp0 : p = 0 := by
    ext1 n; apply ContinuousMultilinearMap.ext; intro v
    have hc : p.coeff n = 0 := by rw [← hp.coeff_taylorSeries, hφ, map_zero]
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, hc, smul_zero,
      FormalMultilinearSeries.zero_apply, zero_apply]
  have hf0 : f =ᶠ[𝓝 a] 0 := (hp0 ▸ hp).eventually_eq_zero
  exact Subtype.ext
    (by rw [coe_ofAnalyticAt, Subring.coe_zero, ← Germ.coe_zero, Germ.coe_eq]; exact hf0)

/-- When `𝕜` is complete, a formal power series `P ∈ PowerSeries 𝕜` lies in the range of
`taylorSeriesAlgHom a` if and only if its associated scalar formal multilinear series has strictly
positive radius of convergence. -/
theorem mem_range_taylorSeriesAlgHom_iff [CompleteSpace 𝕜] {a : 𝕜} {P : PowerSeries 𝕜} :
    P ∈ Set.range (taylorSeriesAlgHom (𝕜 := 𝕜) a) ↔
      0 < (FormalMultilinearSeries.ofScalars 𝕜 fun n ↦ PowerSeries.coeff n P).radius := by
  refine ⟨?_, fun hpos ↦ ?_⟩
  · rintro ⟨φ, rfl⟩; obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
    rw [taylorSeriesAlgHom_ofAnalyticAt]; obtain ⟨p, _, hp⟩ := hf
    have heq : (FormalMultilinearSeries.ofScalars 𝕜 fun n ↦
        PowerSeries.coeff n (TauCeti.taylorSeries f a)) = p := by
      ext1 n; apply ContinuousMultilinearMap.ext; intro v
      rw [FormalMultilinearSeries.ofScalars, smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn,
        hp.hasFPowerSeriesAt.coeff_taylorSeries, p.apply_eq_prod_smul_coeff,
        smul_eq_mul, smul_eq_mul, mul_comm]
    rw [heq]; exact hp.r_pos.trans_le hp.r_le
  · set q := FormalMultilinearSeries.ofScalars 𝕜 fun n ↦ PowerSeries.coeff n P
    have hshift : HasFPowerSeriesOnBall (fun z ↦ q.sum (z - a)) q a q.radius := by
      simpa only [zero_add] using (q.hasFPowerSeriesOnBall hpos).comp_sub a
    refine ⟨ofAnalyticAt (fun z ↦ q.sum (z - a)) hshift.analyticAt, ?_⟩
    rw [taylorSeriesAlgHom_ofAnalyticAt]; ext n
    rw [hshift.hasFPowerSeriesAt.coeff_taylorSeries]
    simp only [q, FormalMultilinearSeries.coeff, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul]
    have hprod : (List.ofFn (1 : Fin n → 𝕜)).prod = 1 := by
      rw [show (1 : Fin n → 𝕜) = fun _ ↦ (1 : 𝕜) from rfl, List.prod_ofFn]; simp
    rw [hprod, mul_one]

/-- The canonical local uniformizer `ϖ_a = [z ↦ z - a]_a` of `analyticGerms 𝕜 a`. -/
def uniformizer (a : 𝕜) : analyticGerms 𝕜 a :=
  ofAnalyticAt (fun z : 𝕜 ↦ z - a) (analyticAt_id.sub analyticAt_const)

/-- Unfolding lemma for the canonical local uniformizer `uniformizer a`. -/
theorem uniformizer_def (a : 𝕜) :
    uniformizer a = ofAnalyticAt (fun z : 𝕜 ↦ z - a) (analyticAt_id.sub analyticAt_const) := by rfl

@[simp] theorem coe_uniformizer (a : 𝕜) :
    ((uniformizer a : analyticGerms 𝕜 a) : Germ (𝓝 a) 𝕜) = (fun z : 𝕜 ↦ z - a) := by
  rw [uniformizer_def, coe_ofAnalyticAt]

@[simp, grind =] theorem eval_uniformizer (a : 𝕜) : eval a (uniformizer a) = 0 := by
  rw [uniformizer_def, eval_ofAnalyticAt, sub_self]

@[simp, grind =] theorem taylorSeriesAlgHom_uniformizer (a : 𝕜) :
    taylorSeriesAlgHom a (uniformizer a) = PowerSeries.X := by
  rw [uniformizer_def, taylorSeriesAlgHom_ofAnalyticAt, TauCeti.taylorSeries_sub_const]

/-- The canonical local uniformizer `uniformizer a` is nonzero in `analyticGerms 𝕜 a`. -/
theorem uniformizer_ne_zero (a : 𝕜) : uniformizer a ≠ 0 := fun h ↦ by
  have hX := congrArg (taylorSeriesAlgHom a) h
  rw [taylorSeriesAlgHom_uniformizer, map_zero] at hX; exact (PowerSeries.X_ne_zero (R := 𝕜)) hX

/-- Every nonzero one-variable analytic germ `φ` at `a` factors as `uniformizer a ^ n * u` for a
unit `u`, where `n` equals `analyticOrderNatAt f a` for every analytic representative `f`. -/
theorem exists_eq_uniformizer_pow_mul_unit {a : 𝕜} {φ : analyticGerms 𝕜 a} (hφ : φ ≠ 0) :
    ∃ (n : ℕ) (u : (analyticGerms 𝕜 a)ˣ),
      φ = uniformizer a ^ n * (u : analyticGerms 𝕜 a) ∧
      ∀ (f : 𝕜 → 𝕜) (hf : AnalyticAt 𝕜 f a), ofAnalyticAt f hf = φ →
        analyticOrderNatAt f a = n := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  have hnot_top : analyticOrderAt f a ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    exact fun h0 ↦ hφ (Subtype.ext
      (by rw [coe_ofAnalyticAt, Subring.coe_zero, ← Germ.coe_zero, Germ.coe_eq]; exact h0))
  set n := analyticOrderNatAt f a
  obtain ⟨g, hg, hga, hfg⟩ :=
    hf.analyticOrderAt_eq_natCast.1 (Nat.cast_analyticOrderNatAt hnot_top).symm
  obtain ⟨u, hu⟩ : IsUnit (ofAnalyticAt g hg) := by rw [isUnit_iff, eval_ofAnalyticAt]; exact hga
  refine ⟨n, u, ?_, fun f' _ hff' ↦
    TauCeti.analyticOrderNatAt_congr (ofAnalyticAt_eq_ofAnalyticAt_iff.1 hff')⟩
  rw [hu]; apply Subtype.ext
  rw [Subring.coe_mul, SubmonoidClass.coe_pow, coe_uniformizer, coe_ofAnalyticAt,
    coe_ofAnalyticAt, ← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
  filter_upwards [hfg] with z hz using by simpa [smul_eq_mul] using hz

/-- The maximal ideal of the one-variable analytic germ ring `analyticGerms 𝕜 a` is principal and
generated by `uniformizer a`. -/
theorem maximalIdeal_eq_span_uniformizer (a : 𝕜) :
    IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) = Ideal.span {uniformizer a} := by
  refine le_antisymm (fun φ hφ ↦ ?_) (Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_))
  · by_cases h0 : φ = 0
    · simp [h0]
    · obtain ⟨n, u, hfac, -⟩ := exists_eq_uniformizer_pow_mul_unit h0
      rcases n with _ | m
      · rw [pow_zero, one_mul] at hfac
        exact absurd (mem_maximalIdeal_iff.1 hφ) (isUnit_iff.1 (hfac ▸ u.isUnit))
      · rw [Ideal.mem_span_singleton, hfac, pow_succ', mul_assoc]; exact dvd_mul_right _ _
  · change uniformizer a ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 a)
    rw [mem_maximalIdeal_iff, eval_uniformizer]

/-- The uniformizer `z ↦ z - a` is an irreducible element of `analyticGerms 𝕜 a`. -/
theorem irreducible_uniformizer (a : 𝕜) : Irreducible (uniformizer a) :=
  IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal (uniformizer a)
    (uniformizer_ne_zero a) (maximalIdeal_eq_span_uniformizer a)

/-- **Discrete valuation ring structure.** Over any nontrivially normed field `𝕜`, the one-variable
analytic germ ring `TauCeti.analyticGerms 𝕜 a` is a discrete valuation ring. -/
instance instIsDiscreteValuationRing (a : 𝕜) : IsDiscreteValuationRing (analyticGerms 𝕜 a) := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨uniformizer a, irreducible_uniformizer a, fun {φ} hφ ↦ ?_⟩
  obtain ⟨n, u, hfac, -⟩ := exists_eq_uniformizer_pow_mul_unit hφ; exact ⟨n, u, hfac.symm⟩

/-- Restriction from full neighborhoods `𝓝 a` to punctured neighborhoods `𝓝[≠] a` embeds
`TauCeti.analyticGerms 𝕜 a` into `TauCeti.meromorphicGerms 𝕜 a` as a `𝕜`-algebra homomorphism. -/
def toMeromorphicGerms (a : 𝕜) : analyticGerms 𝕜 a →ₐ[𝕜] TauCeti.meromorphicGerms 𝕜 a where
  toFun φ := ⟨(φ : Germ (𝓝 a) 𝕜).compTendsto id (tendsto_id.mono_left nhdsWithin_le_nhds), by
    obtain ⟨f, hf, hφ⟩ := mem_analyticGerms_iff.1 φ.property
    rw [← hφ, Germ.coe_compTendsto, Function.comp_id, TauCeti.coe_mem_meromorphicGerms]
    exact hf.meromorphicAt⟩
  map_zero' := Subtype.ext (Germ.const_compTendsto 0 (tendsto_id.mono_left nhdsWithin_le_nhds))
  map_one' := Subtype.ext (Germ.const_compTendsto 1 (tendsto_id.mono_left nhdsWithin_le_nhds))
  map_add' φ ψ := by
    obtain ⟨f, _, hφ⟩ := mem_analyticGerms_iff.1 φ.property
    obtain ⟨g, _, hψ⟩ := mem_analyticGerms_iff.1 ψ.property
    exact Subtype.ext (by simp only [Subring.coe_add, ← hφ, ← hψ, ← Germ.coe_add]; rfl)
  map_mul' φ ψ := by
    obtain ⟨f, _, hφ⟩ := mem_analyticGerms_iff.1 φ.property
    obtain ⟨g, _, hψ⟩ := mem_analyticGerms_iff.1 ψ.property
    exact Subtype.ext (by simp only [Subring.coe_mul, ← hφ, ← hψ, ← Germ.coe_mul]; rfl)
  commutes' c := Subtype.ext (Germ.const_compTendsto c (tendsto_id.mono_left nhdsWithin_le_nhds))

@[simp, grind =] theorem coe_toMeromorphicGerms (a : 𝕜) (φ : analyticGerms 𝕜 a) :
    (toMeromorphicGerms a φ : Germ (𝓝[≠] a) 𝕜) =
      (φ : Germ (𝓝 a) 𝕜).compTendsto id (tendsto_id.mono_left nhdsWithin_le_nhds) := by rfl

@[simp, grind =] theorem toMeromorphicGerms_ofAnalyticAt {a : 𝕜} (f : 𝕜 → 𝕜)
    (hf : AnalyticAt 𝕜 f a) :
    toMeromorphicGerms a (ofAnalyticAt f hf) = TauCeti.meromorphicGerms.mk f hf.meromorphicAt := by
  apply Subtype.ext; rw [coe_toMeromorphicGerms, coe_ofAnalyticAt, Germ.coe_compTendsto,
    Function.comp_id, TauCeti.meromorphicGerms.coe_mk]

@[simp] theorem toMeromorphicGerms_uniformizer (a : 𝕜) :
    toMeromorphicGerms a (uniformizer a) = TauCeti.meromorphicGerms.coordinate a := by
  apply Subtype.ext; rw [uniformizer_def, toMeromorphicGerms_ofAnalyticAt,
    TauCeti.meromorphicGerms.coe_mk, TauCeti.meromorphicGerms.coe_coordinate]

/-- Punctured-neighborhood restriction `toMeromorphicGerms a` is injective on analytic germs. -/
theorem toMeromorphicGerms_injective (a : 𝕜) : Injective (toMeromorphicGerms (𝕜 := 𝕜) a) := by
  rw [injective_iff_map_eq_zero]; intro φ hφ
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  rw [toMeromorphicGerms_ofAnalyticAt, ← TauCeti.meromorphicGerms.mk_zero,
    TauCeti.meromorphicGerms.mk_eq_mk_iff] at hφ
  have hf0 : f =ᶠ[𝓝 a] 0 := by
    by_contra hnot
    obtain ⟨z, hz1, hz2⟩ :=
      ((hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot).and hφ).exists
    exact hz1 hz2
  exact Subtype.ext
    (by rw [coe_ofAnalyticAt, Subring.coe_zero, ← Germ.coe_zero, Germ.coe_eq]; exact hf0)

/-- `TauCeti.meromorphicGerms 𝕜 a` is an algebra over `TauCeti.analyticGerms 𝕜 a` via
`toMeromorphicGerms a`. -/
instance instAlgebraMeromorphicGerms (a : 𝕜) :
    Algebra (analyticGerms 𝕜 a) (TauCeti.meromorphicGerms 𝕜 a) :=
  (toMeromorphicGerms a).toRingHom.toAlgebra

@[simp] theorem algebraMap_meromorphicGerms_apply (a : 𝕜) (φ : analyticGerms 𝕜 a) :
    algebraMap (analyticGerms 𝕜 a) (TauCeti.meromorphicGerms 𝕜 a) φ = toMeromorphicGerms a φ := rfl

/-- Scalar actions of `𝕜` and `TauCeti.analyticGerms 𝕜 a` on `TauCeti.meromorphicGerms 𝕜 a` form a
scalar tower. -/
instance instIsScalarTowerMeromorphicGerms (a : 𝕜) :
    IsScalarTower 𝕜 (analyticGerms 𝕜 a) (TauCeti.meromorphicGerms 𝕜 a) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ ((toMeromorphicGerms a).commutes c).symm

/-- **Meromorphic germs as the fraction field of analytic germs** over any nontrivially normed
field `𝕜`. -/
noncomputable instance instIsFractionRingMeromorphicGerms (a : 𝕜) :
    IsFractionRing (analyticGerms 𝕜 a) (TauCeti.meromorphicGerms 𝕜 a) := by
  have : FaithfulSMul (analyticGerms 𝕜 a) (TauCeti.meromorphicGerms 𝕜 a) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (toMeromorphicGerms_injective a)
  refine IsFractionRing.of_field _ _ fun μ ↦ ?_
  obtain ⟨h, ⟨n, hn⟩, hμ⟩ := TauCeti.mem_meromorphicGerms_iff.1 μ.property
  have hp_an : AnalyticAt 𝕜 (fun z : 𝕜 ↦ (z - a) ^ n) a :=
    (analyticAt_id.sub analyticAt_const).pow n
  set num := ofAnalyticAt _ hn
  set den := ofAnalyticAt (fun z : 𝕜 ↦ (z - a) ^ n) hp_an with hden_def
  refine ⟨num, den, ?_⟩
  have hden0 : algebraMap (analyticGerms 𝕜 a) (TauCeti.meromorphicGerms 𝕜 a) den ≠ 0 := fun h0 ↦ by
    apply pow_ne_zero n (uniformizer_ne_zero a) (toMeromorphicGerms_injective a ?_)
    have hden_eq : den = uniformizer a ^ n := Subtype.ext (by
      rw [hden_def, SubmonoidClass.coe_pow, coe_uniformizer, coe_ofAnalyticAt, ← Germ.coe_pow]; rfl)
    rwa [← hden_eq, map_zero]
  rw [eq_div_iff hden0]; apply Subtype.ext
  change ((μ : TauCeti.meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) *
    ((toMeromorphicGerms a den : TauCeti.meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) =
    ((toMeromorphicGerms a num : TauCeti.meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜)
  rw [← hμ, toMeromorphicGerms_ofAnalyticAt, toMeromorphicGerms_ofAnalyticAt,
    TauCeti.meromorphicGerms.coe_mk, TauCeti.meromorphicGerms.coe_mk, ← Germ.coe_mul]
  exact Germ.coe_eq.2 (.of_forall fun z ↦ by simp [smul_eq_mul, mul_comm])

/-- Canonical `𝕜`-algebra isomorphism between `FractionRing (TauCeti.analyticGerms 𝕜 a)` and the
field `TauCeti.meromorphicGerms 𝕜 a` of punctured meromorphic germs at `a`. -/
noncomputable def fractionRingAlgEquivMeromorphicGerms (a : 𝕜) :
    FractionRing (analyticGerms 𝕜 a) ≃ₐ[𝕜] TauCeti.meromorphicGerms 𝕜 a :=
  AlgEquiv.ofCommutes
    (e := (IsLocalization.algEquiv (nonZeroDivisors (analyticGerms 𝕜 a))
      (FractionRing (analyticGerms 𝕜 a)) (TauCeti.meromorphicGerms 𝕜 a)).toRingEquiv) fun c ↦ by
    rw [IsScalarTower.algebraMap_apply 𝕜 (analyticGerms 𝕜 a) (FractionRing (analyticGerms 𝕜 a)),
      IsScalarTower.algebraMap_apply 𝕜 (analyticGerms 𝕜 a) (TauCeti.meromorphicGerms 𝕜 a)]
    exact (IsLocalization.algEquiv (nonZeroDivisors (analyticGerms 𝕜 a))
      (FractionRing (analyticGerms 𝕜 a)) (TauCeti.meromorphicGerms 𝕜 a)).commutes
      (algebraMap 𝕜 (analyticGerms 𝕜 a) c)

/-- Unfolding lemma for `fractionRingAlgEquivMeromorphicGerms a` via `IsLocalization.algEquiv`. -/
theorem fractionRingAlgEquivMeromorphicGerms_def (a : 𝕜)
    (x : FractionRing (analyticGerms 𝕜 a)) :
    fractionRingAlgEquivMeromorphicGerms a x =
      IsLocalization.algEquiv (nonZeroDivisors (analyticGerms 𝕜 a))
        (FractionRing (analyticGerms 𝕜 a)) (TauCeti.meromorphicGerms 𝕜 a) x := by rfl

@[simp] theorem fractionRingAlgEquivMeromorphicGerms_algebraMap (a : 𝕜) (φ : analyticGerms 𝕜 a) :
    fractionRingAlgEquivMeromorphicGerms a
        (algebraMap (analyticGerms 𝕜 a) (FractionRing (analyticGerms 𝕜 a)) φ) =
      toMeromorphicGerms a φ :=
  (IsLocalization.algEquiv (nonZeroDivisors (analyticGerms 𝕜 a))
    (FractionRing (analyticGerms 𝕜 a)) (TauCeti.meromorphicGerms 𝕜 a)).commutes φ

@[simp] theorem fractionRingAlgEquivMeromorphicGerms_symm_toMeromorphicGerms
    (a : 𝕜) (φ : analyticGerms 𝕜 a) :
    (fractionRingAlgEquivMeromorphicGerms a).symm (toMeromorphicGerms a φ) =
      algebraMap (analyticGerms 𝕜 a) (FractionRing (analyticGerms 𝕜 a)) φ := by
  apply (fractionRingAlgEquivMeromorphicGerms a).injective
  rw [AlgEquiv.apply_symm_apply]; exact (fractionRingAlgEquivMeromorphicGerms_algebraMap a φ).symm

end OneVariable

section Witnesses

/-- In `TauCeti.analyticGerms ℝ 0`, the germ `[x ↦ 1 + x]_0 = 1 + uniformizer 0` is a unit. -/
theorem isUnit_one_add_uniformizer_real :
    IsUnit ((1 : analyticGerms ℝ (0 : ℝ)) + uniformizer (0 : ℝ)) := by
  rw [isUnit_iff, map_add, map_one, eval_uniformizer, add_zero]; exact one_ne_zero

/-- In `TauCeti.analyticGerms ℝ 0`, the coordinate germ `[x ↦ x]_0 = uniformizer 0` belongs to the
maximal ideal `𝔪` but not to `𝔪²`. -/
theorem uniformizer_mem_maximalIdeal_notMem_sq_real :
    uniformizer (0 : ℝ) ∈ IsLocalRing.maximalIdeal (analyticGerms ℝ (0 : ℝ)) ∧
      uniformizer (0 : ℝ) ∉ IsLocalRing.maximalIdeal (analyticGerms ℝ (0 : ℝ)) ^ 2 := by
  refine ⟨by rw [mem_maximalIdeal_iff, eval_uniformizer], fun hsq ↦ ?_⟩
  have hdf : germFDeriv (0 : ℝ) (uniformizer (0 : ℝ)) = 0 := (mem_maximalIdeal_sq_imp hsq).2
  have hunif : uniformizer (0 : ℝ) = coordGerm (0 : ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
    Subtype.ext (by rw [coe_uniformizer, coe_coordGerm]; rfl)
  have h1 : germFDeriv (0 : ℝ) (uniformizer (0 : ℝ)) 1 = 1 := by
    rw [hunif, germFDeriv_coordGerm, ContinuousLinearMap.id_apply]
  rw [hdf, zero_apply] at h1; exact zero_ne_one h1

/-- In `TauCeti.analyticGerms ℝ 0`, `uniformizer 0 ^ 2` lies in `𝔪²` and is nonzero. -/
theorem uniformizer_sq_mem_maximalIdeal_sq_ne_zero_real :
    uniformizer (0 : ℝ) ^ 2 ∈ IsLocalRing.maximalIdeal (analyticGerms ℝ (0 : ℝ)) ^ 2 ∧
      uniformizer (0 : ℝ) ^ 2 ≠ 0 :=
  ⟨Ideal.pow_mem_pow (by rw [mem_maximalIdeal_iff, eval_uniformizer]) 2,
    pow_ne_zero 2 (uniformizer_ne_zero (0 : ℝ))⟩

/-- Cauchy's flat function `x ↦ exp (-1 / x^2)` (extended by `0` at `x = 0`) is `C^∞`-smooth on
`ℝ` yet fails to be real-analytic at `0`. -/
theorem contDiff_and_not_analyticAt_expNegInvSq :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)) ∧
      ¬ AnalyticAt ℝ (fun x : ℝ ↦ if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)) 0 := by
  refine ⟨?_, ?_⟩
  · have hglue : (fun x : ℝ ↦ if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)) =
        fun x : ℝ ↦ expNegInvGlue (x ^ 2) := by
      ext x; by_cases hx : x = 0
      · simp [hx]
      · simp [hx, expNegInvGlue, not_le.2 (sq_pos_of_ne_zero hx)]
    rw [hglue]; exact expNegInvGlue.contDiff.comp (contDiff_id.pow 2)
  · intro han
    have hne : analyticOrderAt (fun x : ℝ ↦ if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)) 0 ≠ ⊤ :=
      TauCeti.analyticOrderAt_ne_top_of_forall_ne_zero zero_lt_one fun _ _ hz ↦ by
        simp [hz, (Real.exp_pos _).ne']
    apply hne (han.analyticOrderAt_eq_top_iff_forall_isBigO.2 fun n ↦ ?_)
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    have ht := (expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ n)).comp
      (by simpa using (continuous_pow 2).tendsto (0 : ℝ) : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 0) (𝓝 0))
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      Metric.ball_mem_nhds 0 zero_lt_one] with x hx hx1
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx1
    simp only [Function.comp_apply, dist_zero_right, Polynomial.eval_pow,
      Polynomial.eval_X, Real.norm_eq_abs, one_mul, sub_zero] at hx ⊢
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
      simp only [hx0, ↓reduceIte, abs_of_pos (Real.exp_pos _), abs_pow]
      have hx' : ((x ^ 2) ^ n)⁻¹ * Real.exp (-(x ^ 2)⁻¹) ≤ 1 := by
        simpa only [expNegInvGlue, not_le.2 hpos, ↓reduceIte, inv_pow,
          abs_of_pos (mul_pos (inv_pos.2 (pow_pos hpos n)) (Real.exp_pos _))] using hx.le
      have hle1 : Real.exp (-(x ^ 2)⁻¹) ≤ (x ^ 2) ^ n := by
        simpa only [mul_one] using (inv_mul_le_iff₀ (pow_pos hpos n)).1 hx'
      calc Real.exp (-(x ^ 2)⁻¹)
          ≤ (x ^ 2) ^ n := hle1
        _ = |x| ^ (n * 2) := by rw [← sq_abs, ← pow_mul, mul_comm]
        _ ≤ |x| ^ n := pow_le_pow_of_le_one (abs_nonneg x) hx1.le
            (Nat.le_mul_of_pos_right n two_pos)

end Witnesses

end TauCeti.analyticGerms
