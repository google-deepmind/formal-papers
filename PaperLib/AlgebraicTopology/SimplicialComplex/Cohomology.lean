module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Ordered Simplicial Cohomology, Functoriality, Duality, and Connected Components
Develops ordered simplicial cochains, the alternating coboundary, categorical and concrete
cohomology modules, contravariant functoriality under arbitrary simplicial maps and subcomplex
inclusions, total-order independence, field duality against ordered simplicial homology,
finite-dimensionality and Betti-number agreement, and the `H^0` connected-component
characterization on `AbstractSimplicialComplex` and `PreAbstractSimplicialComplex`.

## Main declarations
- Active-vertex simplicial equivalences: `PreAbstractSimplicialComplex.VertexSimplicialEquiv`,
  `PreAbstractSimplicialComplex.SimplicialEquiv.onVertexComplex`,
  `PreAbstractSimplicialComplex.VertexSimplicialEquiv.ofEquiv`,
  `PreAbstractSimplicialComplex.VertexSimplicialEquiv.ofSimplicialMaps`,
  `AbstractSimplicialComplex.vertexComplexEquiv`.
- Ordered cochains, coboundary, and cohomology on `AbstractSimplicialComplex`:
  `AbstractSimplicialComplex.OrderedSimplicialCochain`,
  `AbstractSimplicialComplex.orderedCoboundary`, `AbstractSimplicialComplex.cochainEval`,
  `AbstractSimplicialComplex.cochainEquivDualChain`,
  `AbstractSimplicialComplex.orderedSimplicialCochainComplex`,
  `AbstractSimplicialComplex.SimplicialCohomology`,
  `AbstractSimplicialComplex.simplicialCohomologyZeroEquiv`,
  `AbstractSimplicialComplex.simplicialCohomologyIsoHomology`,
  `AbstractSimplicialComplex.cochainMap`, `AbstractSimplicialComplex.cohomologyMap`,
  `AbstractSimplicialComplex.cohomologyEquivOfLinearOrder`,
  `AbstractSimplicialComplex.simplicialCohomologyEquivDualHomology`,
  `AbstractSimplicialComplex.finiteDimensional_simplicialCohomology_of_finite`,
  `AbstractSimplicialComplex.finrank_simplicialCohomology_eq_bettiNumber`,
  `AbstractSimplicialComplex.simplicialCohomologyZeroEquivComponents`.
- Pre-abstract simplicial complex API in `PreAbstractSimplicialComplex`:
  `realizationCellEquivFace`, `OrderedSimplicialCochain`, `cochainEquivFaceFun`,
  `cochainEquivDualChain`, `orderedCoboundary`, `orderedSimplicialCochainComplex`,
  `SimplicialCohomology`, `simplicialCohomologyZeroEquiv`, `simplicialCohomologyIsoHomology`,
  `cochainMap`, `cochainMapOfSimplicialMap`, `cohomologyMap`, `cohomologyMapOfSimplicialMap`,
  `cohomologyEquivOfVertexSimplicialEquiv`, `cohomologyEquivOfSimplicialEquiv`,
  `cochainRestrict`, `cohomologyRestrict`, `cohomologyEquivOfLinearOrder`,
  `simplicialCohomologyEquivDualHomology`, `finiteDimensional_simplicialCohomology_of_finite`,
  `finrank_simplicialCohomology_eq_bettiNumber`, `simplicialCohomologyZeroEquivComponents`,
  `finrank_simplicialCohomology_zero_eq_natCard_components`.

## References
* Pablo Hernández-García, Daniel Hernández Serrano, Darío Sánchez Gómez, *From Persistence to
  Resilience: New Betti Numbers for Analyzing Robustness in Simplicial Complex Networks*,
  arXiv:2505.10467 (2025) (source licensed under CC BY 4.0). -/

public section
noncomputable section

open CategoryTheory

universe u v w

/-! ### 1. Active-Vertex Simplicial Equivalences -/

namespace PreAbstractSimplicialComplex

section VertexSimplicialEquiv

variable {α β γ : Type*}
variable {K : PreAbstractSimplicialComplex α}
variable {L : PreAbstractSimplicialComplex β}
variable {M : PreAbstractSimplicialComplex γ}

/-- A simplicial isomorphism between the active-vertex complexes of `K` and `L`. -/
abbrev VertexSimplicialEquiv [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :=
  SimplicialEquiv K.vertexComplex.toPreAbstractSimplicialComplex
    L.vertexComplex.toPreAbstractSimplicialComplex

/-- Restrict an ambient simplicial equivalence `SimplicialEquiv K L` to active-vertex complexes. -/
def SimplicialEquiv.onVertexComplex [DecidableEq α] [DecidableEq β]
    (e : SimplicialEquiv K L) : VertexSimplicialEquiv K L :=
  let eqV : K.vertices ≃ L.vertices :=
    { toFun := fun v ↦ ⟨e v.val, by
        simpa [Finset.map_singleton] using (e.map_mem_iff {v.val}).mpr v.property⟩
      invFun := fun w ↦ ⟨e.symm w.val, by
        simpa [Finset.map_singleton] using (e.symm.map_mem_iff {w.val}).mpr w.property⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val) }
  { toEquiv := eqV
    map_mem_iff' := fun σ ↦ by
      change (σ.map eqV.toEmbedding).image Subtype.val ∈ L ↔ σ.image Subtype.val ∈ K
      rw [← e.map_mem_iff (σ.image Subtype.val)]
      have hEq : (σ.map eqV.toEmbedding).image Subtype.val =
          (σ.image Subtype.val).map e.toEquiv.toEmbedding := by
        ext y
        simp only [Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply,
          SimplicialEquiv.coe_toEquiv]
        constructor
        · rintro ⟨w, ⟨v, hv, hw⟩, rfl⟩
          exact ⟨v.val, ⟨v, hv, rfl⟩, by rw [← hw]; rfl⟩
        · rintro ⟨x, ⟨v, hv, hx⟩, rfl⟩
          exact ⟨eqV v, ⟨v, hv, rfl⟩, by rw [← hx]; rfl⟩
      rw [hEq] }

/-- Pointwise action of `SimplicialEquiv.onVertexComplex`. -/
@[simp] theorem SimplicialEquiv.onVertexComplex_apply [DecidableEq α] [DecidableEq β]
    (e : SimplicialEquiv K L) (v : K.vertices) : (e.onVertexComplex v).val = e v.val := by rfl

/-- `onVertexComplex` sends `refl` to `refl`. -/
@[simp] theorem SimplicialEquiv.onVertexComplex_refl [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) :
    (SimplicialEquiv.refl K).onVertexComplex =
      SimplicialEquiv.refl K.vertexComplex.toPreAbstractSimplicialComplex := by ext v; rfl

/-- `onVertexComplex` commutes with `symm`. -/
@[simp] theorem SimplicialEquiv.onVertexComplex_symm [DecidableEq α] [DecidableEq β]
    (e : SimplicialEquiv K L) : e.symm.onVertexComplex = e.onVertexComplex.symm := by ext v; rfl

/-- `onVertexComplex` commutes with `trans`. -/
@[simp] theorem SimplicialEquiv.onVertexComplex_trans [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (e₁ : SimplicialEquiv K L) (e₂ : SimplicialEquiv L M) :
    (e₁.trans e₂).onVertexComplex = e₁.onVertexComplex.trans e₂.onVertexComplex := by ext v; rfl

/-- `e.onVertexComplex.toSimplicialMap` agrees with `e.toSimplicialMap.onVertexComplex`. -/
theorem SimplicialEquiv.toSimplicialMap_onVertexComplex [DecidableEq α] [DecidableEq β]
    (e : SimplicialEquiv K L) :
    e.onVertexComplex.toSimplicialMap = e.toSimplicialMap.onVertexComplex := by ext v; rfl

/-- Construct an active-vertex simplicial isomorphism from a bijection preserving and reflecting
faces via `Finset.image`. -/
def VertexSimplicialEquiv.ofEquiv [DecidableEq α] [DecidableEq β]
    (e : K.vertices ≃ L.vertices)
    (h : ∀ σ : Finset K.vertices, σ.image e ∈ L.vertexComplex ↔ σ ∈ K.vertexComplex) :
    VertexSimplicialEquiv K L where
  toEquiv := e
  map_mem_iff' σ := by rw [Finset.map_eq_image]; exact h σ

/-- Pointwise evaluation of `VertexSimplicialEquiv.ofEquiv`. -/
@[simp] theorem VertexSimplicialEquiv.ofEquiv_apply [DecidableEq α] [DecidableEq β]
    (e : K.vertices ≃ L.vertices)
    (h : ∀ σ : Finset K.vertices, σ.image e ∈ L.vertexComplex ↔ σ ∈ K.vertexComplex)
    (v : K.vertices) : VertexSimplicialEquiv.ofEquiv e h v = e v := by rfl

/-- Construct an active-vertex simplicial isomorphism from mutually inverse simplicial maps. -/
def VertexSimplicialEquiv.ofSimplicialMaps [DecidableEq α] [DecidableEq β]
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.vertexComplex.toPreAbstractSimplicialComplex
      K.vertexComplex.toPreAbstractSimplicialComplex)
    (hfg : g.comp f = SimplicialMap.id K.vertexComplex.toPreAbstractSimplicialComplex)
    (hgf : f.comp g = SimplicialMap.id L.vertexComplex.toPreAbstractSimplicialComplex) :
    VertexSimplicialEquiv K L :=
  let eqV : K.vertices ≃ L.vertices :=
    { toFun := f
      invFun := g
      left_inv := fun v ↦ by simpa using DFunLike.congr_fun hfg v
      right_inv := fun w ↦ by simpa using DFunLike.congr_fun hgf w }
  { toEquiv := eqV
    map_mem_iff' := fun σ ↦ by
      rw [Finset.map_eq_image]
      have hcoe : (⇑eqV.toEmbedding : K.vertices → L.vertices) = ⇑f := rfl
      rw [hcoe]
      refine ⟨fun hσ ↦ ?_, fun hσ ↦ f.map_face hσ⟩
      have hback := g.map_face hσ
      have heq : (σ.image f).image g = σ := by
        ext v
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          have hgf' : g (f u) = u := eqV.left_inv u
          rwa [hgf']
        · intro hv
          exact ⟨f v, ⟨v, hv, rfl⟩, eqV.left_inv v⟩
      rwa [heq] at hback }

/-- Pointwise evaluation of `VertexSimplicialEquiv.ofSimplicialMaps`. -/
@[simp] theorem VertexSimplicialEquiv.ofSimplicialMaps_apply [DecidableEq α] [DecidableEq β]
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.vertexComplex.toPreAbstractSimplicialComplex
      K.vertexComplex.toPreAbstractSimplicialComplex)
    (hfg : g.comp f = SimplicialMap.id K.vertexComplex.toPreAbstractSimplicialComplex)
    (hgf : f.comp g = SimplicialMap.id L.vertexComplex.toPreAbstractSimplicialComplex)
    (v : K.vertices) : VertexSimplicialEquiv.ofSimplicialMaps f g hfg hgf v = f v := by rfl

end VertexSimplicialEquiv

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- An abstract simplicial complex is canonically simplicially equivalent to its active-vertex
complex. -/
def vertexComplexEquiv {α : Type*} [DecidableEq α] (K : AbstractSimplicialComplex α) :
    PreAbstractSimplicialComplex.SimplicialEquiv K.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex.vertexComplex.toPreAbstractSimplicialComplex :=
  let eqV : α ≃ K.toPreAbstractSimplicialComplex.vertices :=
    { toFun := fun v ↦ ⟨v, K.singleton_mem v⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  { toEquiv := eqV
    map_mem_iff' := fun σ ↦ by
      change (σ.map eqV.toEmbedding).image Subtype.val ∈ K ↔ σ ∈ K
      have heq : (σ.map eqV.toEmbedding).image Subtype.val = σ := by
        ext v
        simp only [Finset.mem_image, Finset.mem_map_equiv, Subtype.exists,
          PreAbstractSimplicialComplex.mem_vertices, mem_toPreAbstractSimplicialComplex,
          exists_and_right, exists_eq_right, Equiv.coe_fn_symm_mk, eqV]
        exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨K.singleton_mem v, hv⟩⟩
      rw [heq] }

/-- Pointwise evaluation of `AbstractSimplicialComplex.vertexComplexEquiv`. -/
@[simp] theorem vertexComplexEquiv_apply {α : Type*} [DecidableEq α]
    (K : AbstractSimplicialComplex α) (v : α) : (K.vertexComplexEquiv v).val = v := by rfl

/-- Pointwise inverse evaluation of `AbstractSimplicialComplex.vertexComplexEquiv`. -/
@[simp] theorem vertexComplexEquiv_symm_apply {α : Type*} [DecidableEq α]
    (K : AbstractSimplicialComplex α) (v : K.toPreAbstractSimplicialComplex.vertices) :
    K.vertexComplexEquiv.symm v = v.val := by rfl

/-! ### 2. Ordered Simplicial Cochains, Coboundary, and Cohomology on `AbstractSimplicialComplex` -/

section CochainEvalBasic

variable {ι : Type u}

/-- Ordered simplicial `n`-cochains on an abstract simplicial complex `K` with values in `R`. -/
abbrev OrderedSimplicialCochain (K : AbstractSimplicialComplex ι) (R : Type v) (n : ℕ) :
    Type (max u v) :=
  K.RealizationCell n → R

/-- The canonical evaluation pairing `⟨x, z⟩ = ∑ c, z(c) * x(c)` of an `n`-cochain `x` against an
ordered `n`-chain `z`, as an `R`-linear functional on chains over any ring `R`. -/
def cochainEval (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ)
    (x : K.OrderedSimplicialCochain R n) :
    TauCeti.OrderedSimplicialChain K R n →ₗ[R] R :=
  Finsupp.linearCombination R x

/-- Evaluation of `cochainEval` on a single basis chain. -/
@[simp] theorem cochainEval_single (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (n : ℕ) (x : K.OrderedSimplicialCochain R n) (c : K.RealizationCell n) (a : R) :
    K.cochainEval R n x (Finsupp.single c a) = a * x c := by simp [cochainEval]

/-- Over a commutative ring `R`, ordered `n`-cochains are canonically `R`-linearly isomorphic to
the algebraic dual `Module.Dual R (TauCeti.OrderedSimplicialChain K R n)`. -/
def cochainEquivDualChain (K : AbstractSimplicialComplex ι) (R : Type v) [CommRing R] (n : ℕ) :
    K.OrderedSimplicialCochain R n ≃ₗ[R]
      Module.Dual R (TauCeti.OrderedSimplicialChain K R n) where
  toFun := K.cochainEval R n
  invFun φ c := φ (Finsupp.single c 1)
  left_inv x := by ext c; simp
  right_inv φ := Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring (by simp)
  map_add' x y := Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring (by simp)
  map_smul' r x := Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring (by simp [mul_comm])

/-- Pointwise evaluation of `AbstractSimplicialComplex.cochainEquivDualChain`. -/
@[simp] theorem cochainEquivDualChain_apply (K : AbstractSimplicialComplex ι) (R : Type v)
    [CommRing R] (n : ℕ) (x : K.OrderedSimplicialCochain R n)
    (z : TauCeti.OrderedSimplicialChain K R n) :
    K.cochainEquivDualChain R n x z = K.cochainEval R n x z := by rfl

/-- Pointwise evaluation of `(AbstractSimplicialComplex.cochainEquivDualChain).symm`. -/
@[simp] theorem cochainEquivDualChain_symm_apply (K : AbstractSimplicialComplex ι) (R : Type v)
    [CommRing R] (n : ℕ) (φ : Module.Dual R (TauCeti.OrderedSimplicialChain K R n))
    (c : K.RealizationCell n) :
    (K.cochainEquivDualChain R n).symm φ c = φ (Finsupp.single c 1) := by rfl

end CochainEvalBasic

section CochainCore

variable {ι : Type u} [LinearOrder ι]

/-- The alternating simplicial coboundary `δ^n : C^n(K; R) →ₗ[R] C^{n+1}(K; R)` given by
`(δ^n x)(c) = ∑ j, (-1)^j * x (c.face j)`. -/
def orderedCoboundary (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    K.OrderedSimplicialCochain R n →ₗ[R] K.OrderedSimplicialCochain R (n + 1) where
  toFun x c := ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) * x (c.face j)
  map_add' x y := by ext c; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ((Commute.neg_one_left r).pow_left (j : ℕ)).eq, mul_assoc]

/-- Definitional formula for `AbstractSimplicialComplex.orderedCoboundary`. -/
theorem orderedCoboundary_def (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ)
    (x : K.OrderedSimplicialCochain R n) (c : K.RealizationCell (n + 1)) :
    K.orderedCoboundary R n x c = ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) * x (c.face j) := by rfl

/-- Evaluation of `AbstractSimplicialComplex.orderedCoboundary` on an `(n + 1)`-cell. -/
@[simp, grind =] theorem orderedCoboundary_apply (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] (n : ℕ) (x : K.OrderedSimplicialCochain R n) (c : K.RealizationCell (n + 1)) :
    K.orderedCoboundary R n x c = ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) * x (c.face j) := by rfl

/-- The coboundary is adjoint to the ordered simplicial boundary under `cochainEval`. -/
theorem cochainEval_orderedCoboundary (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (n : ℕ) (x : K.OrderedSimplicialCochain R n)
    (z : TauCeti.OrderedSimplicialChain K R (n + 1)) :
    K.cochainEval R (n + 1) (K.orderedCoboundary R n x) z =
      K.cochainEval R n x (TauCeti.OrderedSimplicialChain.boundary R n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single c a =>
    simp only [cochainEval_single, orderedCoboundary_apply,
      TauCeti.OrderedSimplicialChain.boundary_single, map_sum, map_smul, Finset.mul_sum,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ((Commute.neg_one_right a).pow_right (j : ℕ)).eq, mul_assoc]

/-- The coboundary squares to zero: `δ^{n+1} ∘ δ^n = 0`. -/
@[simp, grind =] theorem orderedCoboundary_comp_orderedCoboundary (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    (K.orderedCoboundary R (n + 1)).comp (K.orderedCoboundary R n) = 0 := by
  ext x c
  have hbb := LinearMap.congr_fun
    (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) R n) (Finsupp.single c 1)
  have h0 : K.cochainEval R (n + 2) (K.orderedCoboundary R (n + 1) (K.orderedCoboundary R n x))
      (Finsupp.single c 1) = 0 := by
    rw [cochainEval_orderedCoboundary, cochainEval_orderedCoboundary]
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
    rw [hbb, map_zero]
  simpa [LinearMap.comp_apply] using h0

/-- Under `cochainEquivDualChain`, `orderedCoboundary` is the dual of `boundary`. -/
theorem cochainEquivDualChain_orderedCoboundary (K : AbstractSimplicialComplex ι)
    (R : Type v) [CommRing R] (n : ℕ) (x : K.OrderedSimplicialCochain R n) :
    K.cochainEquivDualChain R (n + 1) (K.orderedCoboundary R n x) =
      (TauCeti.OrderedSimplicialChain.boundary R n).dualMap (K.cochainEquivDualChain R n x) :=
  LinearMap.ext fun z ↦ K.cochainEval_orderedCoboundary R n x z

/-- Incoming ordered coboundary `δ_n^{\mathrm{in}}` into degree `n`: `0` for `n = 0` and
`K.orderedCoboundary R (n - 1)` for `n ≥ 1`. -/
@[expose] def orderedInCoboundary (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (n : ℕ) → (K.OrderedPrevCell n → R) →ₗ[R] K.OrderedSimplicialCochain R n
  | 0 => 0
  | n + 1 => K.orderedCoboundary R n

/-- In degree `0`, the incoming ordered coboundary vanishes. -/
@[simp, grind =] theorem orderedInCoboundary_zero (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] : K.orderedInCoboundary R 0 = 0 := rfl

/-- In degree `n + 1`, the incoming ordered coboundary is `K.orderedCoboundary R n`. -/
@[simp, grind =] theorem orderedInCoboundary_succ (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] (n : ℕ) : K.orderedInCoboundary R (n + 1) = K.orderedCoboundary R n := rfl

/-- The outgoing coboundary composed with the incoming coboundary vanishes in every degree `n`. -/
@[simp, grind =] theorem orderedCoboundary_comp_orderedInCoboundary
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (n : ℕ) → (K.orderedCoboundary R n).comp (K.orderedInCoboundary R n) = 0
  | 0 => by simp
  | n + 1 => K.orderedCoboundary_comp_orderedCoboundary R n

/-- Every `n`-coboundary lies in the kernel of `K.orderedCoboundary R n`. -/
theorem range_orderedInCoboundary_le_ker_orderedCoboundary (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    LinearMap.range (K.orderedInCoboundary R n) ≤ LinearMap.ker (K.orderedCoboundary R n) :=
  LinearMap.range_le_ker_iff.mpr (K.orderedCoboundary_comp_orderedInCoboundary R n)

/-- Concrete `n`-th simplicial cohomology module
`H^n(K; R) = \ker δ^n / \mathrm{im} δ_n^{\mathrm{in}}` of an abstract simplicial complex `K`. -/
abbrev SimplicialCohomology (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    Type (max u v) :=
  LinearMap.ker (K.orderedCoboundary R n) ⧸
    (LinearMap.range (K.orderedInCoboundary R n)).comap
      (LinearMap.ker (K.orderedCoboundary R n)).subtype

/-- The ordered simplicial cochain complex of `K` in `CochainComplex (ModuleCat R) ℕ`. -/
def orderedSimplicialCochainComplex (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (K.OrderedSimplicialCochain R n))
    (fun n ↦ ModuleCat.ofHom (K.orderedCoboundary R n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, K.orderedCoboundary_comp_orderedCoboundary R n]; rfl

/-- Degree-`n` object of `AbstractSimplicialComplex.orderedSimplicialCochainComplex`. -/
@[simp] theorem orderedSimplicialCochainComplex_X (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] (n : ℕ) :
    (K.orderedSimplicialCochainComplex R).X n =
      ModuleCat.of R (K.OrderedSimplicialCochain R n) := by rfl

/-- Differential `d n (n + 1)` of `AbstractSimplicialComplex.orderedSimplicialCochainComplex`. -/
@[simp] theorem orderedSimplicialCochainComplex_d (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] (n : ℕ) :
    (K.orderedSimplicialCochainComplex R).d n (n + 1) =
      eqToHom (K.orderedSimplicialCochainComplex_X R n) ≫
        ModuleCat.ofHom (K.orderedCoboundary R n) ≫
          eqToHom (K.orderedSimplicialCochainComplex_X R (n + 1)).symm := by
  simp only [orderedSimplicialCochainComplex, CochainComplex.of_d]; rfl

/-- Canonical `R`-linear isomorphism `H^0(K; R) ≃ₗ[R] ker(δ^0)`. -/
def simplicialCohomologyZeroEquiv (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    K.SimplicialCohomology R 0 ≃ₗ[R] LinearMap.ker (K.orderedCoboundary R 0) :=
  (Submodule.quotEquivOfEq _ ⊥ (by ext ⟨x, hx⟩; simp [orderedInCoboundary_zero])).trans
    (Submodule.quotEquivOfEqBot ⊥ rfl)

/-- `simplicialCohomologyZeroEquiv` sends a `0`-cocycle class to its underlying cocycle. -/
@[simp] theorem simplicialCohomologyZeroEquiv_mk (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] (x : LinearMap.ker (K.orderedCoboundary R 0)) :
    K.simplicialCohomologyZeroEquiv R (Submodule.Quotient.mk x) = x := by rfl

/-- The inverse of `simplicialCohomologyZeroEquiv` is the quotient projection. -/
@[simp] theorem simplicialCohomologyZeroEquiv_symm_apply (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (x : LinearMap.ker (K.orderedCoboundary R 0)) :
    (K.simplicialCohomologyZeroEquiv R).symm x = Submodule.Quotient.mk x := by rfl

private theorem d_cochain_apply_eq_coboundary (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] (n : ℕ) (w : (K.orderedSimplicialCochainComplex R).X n) :
    (eqToIso (K.orderedSimplicialCochainComplex_X R (n + 1))).toLinearEquiv
      (((K.orderedSimplicialCochainComplex R).d n (n + 1)).hom w) =
    K.orderedCoboundary R n
      ((eqToIso (K.orderedSimplicialCochainComplex_X R n)).toLinearEquiv w) := by
  have hd : (K.orderedSimplicialCochainComplex R).d n (n + 1) ≫
      eqToHom (K.orderedSimplicialCochainComplex_X R (n + 1)) =
    eqToHom (K.orderedSimplicialCochainComplex_X R n) ≫
      ModuleCat.ofHom (K.orderedCoboundary R n) := by simp [orderedSimplicialCochainComplex_d]
  exact congr(($hd).hom w)

/-- Canonical `ModuleCat R`-isomorphism identifying concrete simplicial cohomology
`K.SimplicialCohomology R n` with `(K.orderedSimplicialCochainComplex R).homology n`. -/
def simplicialCohomologyIsoHomology (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (n : ℕ) →
      ModuleCat.of R (K.SimplicialCohomology R n) ≅
        (K.orderedSimplicialCochainComplex R).homology n
  | 0 =>
    let C := K.orderedSimplicialCochainComplex R
    let S' := C.sc' 0 0 1
    let e0 : C.homology 0 ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' 0 0 1 (by simp) (by simp)) ≪≫ S'.moduleCatHomologyIso
    let eX0 := (eqToIso (K.orderedSimplicialCochainComplex_X R 0)).toLinearEquiv
    let eX1 := (eqToIso (K.orderedSimplicialCochainComplex_X R 1)).toLinearEquiv
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R] LinearMap.ker (K.orderedCoboundary R 0) :=
      { toFun := fun x ↦ ⟨eX0 x.val, LinearMap.mem_ker.mpr (by
          rw [← d_cochain_apply_eq_coboundary K R 0 x.val]
          have hx : (C.d 0 1).hom x.val = 0 := LinearMap.mem_ker.mp x.property
          rw [hx, map_zero])⟩
        invFun := fun y ↦ ⟨eX0.symm y.val, LinearMap.mem_ker.mpr (by
          apply eX1.injective
          change eX1 ((C.d 0 1).hom (eX0.symm y.val)) = eX1 0
          rw [d_cochain_apply_eq_coboundary K R 0, eX0.apply_symm_apply, map_zero,
            LinearMap.mem_ker.mp y.property])⟩
        left_inv := fun x ↦ Subtype.ext (eX0.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eX0.apply_symm_apply y.val)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX0 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX0 _ _) }
    (e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk, orderedInCoboundary_zero,
        LinearMap.zero_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
        have hw' : (C.d 0 0).hom w = x := congrArg Subtype.val hw
        have hx0 : x = 0 := by rw [← hw', hd0]; rfl
        have hy' : eX0 x = y := congrArg Subtype.val hxy
        exact ⟨fun p ↦ PEmpty.elim p, by rw [← hy', hx0, map_zero]⟩
      · rintro ⟨_, hy0⟩
        refine ⟨⟨0, Submodule.zero_mem _⟩, ⟨0, Subtype.ext (map_zero _)⟩, Subtype.ext ?_⟩
        change eX0 0 = y; rw [map_zero, hy0]))).symm.toModuleIso
  | n + 1 =>
    let C := K.orderedSimplicialCochainComplex R
    let S' := C.sc' n (n + 1) (n + 2)
    let e0 : C.homology (n + 1) ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' n (n + 1) (n + 2) (by simp) (by simp)) ≪≫
        S'.moduleCatHomologyIso
    let eX0 := (eqToIso (K.orderedSimplicialCochainComplex_X R n)).toLinearEquiv
    let eX1 := (eqToIso (K.orderedSimplicialCochainComplex_X R (n + 1))).toLinearEquiv
    let eX2 := (eqToIso (K.orderedSimplicialCochainComplex_X R (n + 2))).toLinearEquiv
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R]
        LinearMap.ker (K.orderedCoboundary R (n + 1)) :=
      { toFun := fun x ↦ ⟨eX1 x.val, LinearMap.mem_ker.mpr (by
          rw [← d_cochain_apply_eq_coboundary K R (n + 1) x.val]
          have hx : (C.d (n + 1) (n + 2)).hom x.val = 0 := LinearMap.mem_ker.mp x.property
          rw [hx, map_zero])⟩
        invFun := fun y ↦ ⟨eX1.symm y.val, LinearMap.mem_ker.mpr (by
          apply eX2.injective
          change eX2 ((C.d (n + 1) (n + 2)).hom (eX1.symm y.val)) = eX2 0
          rw [d_cochain_apply_eq_coboundary K R (n + 1), eX1.apply_symm_apply, map_zero,
            LinearMap.mem_ker.mp y.property])⟩
        left_inv := fun x ↦ Subtype.ext (eX1.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eX1.apply_symm_apply y.val)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX1 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX1 _ _) }
    (e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX0 w, ?_⟩
        have hw' : (C.d n (n + 1)).hom w = x := congrArg Subtype.val hw
        have hy' : eX1 x = y := congrArg Subtype.val hxy
        change K.orderedCoboundary R n (eX0 w) = y
        rw [← d_cochain_apply_eq_coboundary K R n w, hw', hy']
      · rintro ⟨u, hu⟩
        let u' : K.OrderedSimplicialCochain R n := u
        have hu' : K.orderedCoboundary R n u' = y := hu
        refine ⟨⟨eX1.symm y, LinearMap.mem_ker.mpr (by
          apply eX2.injective
          change eX2 ((C.d (n + 1) (n + 2)).hom (eX1.symm y)) = eX2 0
          rw [d_cochain_apply_eq_coboundary K R (n + 1), eX1.apply_symm_apply, map_zero,
            LinearMap.mem_ker.mp hy])⟩,
          ⟨eX0.symm u', Subtype.ext ?_⟩, Subtype.ext (eX1.apply_symm_apply y)⟩
        apply eX1.injective
        change eX1 ((C.d n (n + 1)).hom (eX0.symm u')) = eX1 (eX1.symm y)
        rw [d_cochain_apply_eq_coboundary K R n (eX0.symm u'), eX0.apply_symm_apply,
          eX1.apply_symm_apply, hu']))).symm.toModuleIso

/-- Action of `(K.simplicialCohomologyIsoHomology R j).inv` on a homology class represented by a
cycle `z`. -/
theorem simplicialCohomologyIsoHomology_inv_homologyπ
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (j : ℕ)
    (z : ((K.orderedSimplicialCochainComplex R).cycles j : Type (max u v))) :
    (K.simplicialCohomologyIsoHomology R j).inv.hom
        (((K.orderedSimplicialCochainComplex R).homologyπ j).hom z) =
      Submodule.Quotient.mk
        ⟨(eqToIso (K.orderedSimplicialCochainComplex_X R j)).hom.hom
            (((K.orderedSimplicialCochainComplex R).iCycles j).hom z),
          LinearMap.mem_ker.mpr (by
            have hdz := ConcreteCategory.congr_hom
              ((K.orderedSimplicialCochainComplex R).iCycles_d j (j + 1)) z
            erw [← d_cochain_apply_eq_coboundary K R j, ← ConcreteCategory.comp_apply, hdz]
            simp; rfl)⟩ := by
  have he0 : ∀ {a b : ℕ} (ha : (ComplexShape.up ℕ).prev j = a)
      (hb : (ComplexShape.up ℕ).next j = b),
      let C := K.orderedSimplicialCochainComplex R; let S' := C.sc' a j b
      (ShortComplex.homologyMapIso (C.isoSc' a j b ha hb) ≪≫ S'.moduleCatHomologyIso).hom.hom
          ((C.homologyπ j).hom z) = Submodule.Quotient.mk ⟨(C.iCycles j).hom z,
            LinearMap.mem_ker.mpr (ConcreteCategory.congr_hom (C.iCycles_d j b) z)⟩ := by
    intro a b ha hb C S'
    have h1 : C.homologyπ j ≫ (ShortComplex.homologyMapIso (C.isoSc' a j b ha hb)).hom =
        (HomologicalComplex.cyclesIsoSc' C a j b ha hb).hom ≫ S'.homologyπ := by
      rw [HomologicalComplex.homologyπ, ShortComplex.homologyMapIso_hom,
        ShortComplex.homologyπ_naturality]; rfl
    change ((C.homologyπ j ≫ ((ShortComplex.homologyMapIso (C.isoSc' a j b ha hb)).hom ≫
      S'.moduleCatHomologyIso.hom))).hom z = _
    rw [← Category.assoc, h1, Category.assoc, ShortComplex.π_moduleCatCyclesIso_hom]
    exact congrArg Submodule.Quotient.mk (Subtype.ext
      ((ConcreteCategory.congr_hom S'.moduleCatCyclesIso_hom_i _).trans
        (ConcreteCategory.congr_hom (HomologicalComplex.cyclesIsoSc'_hom_iCycles C a j b ha hb) z)))
  cases j <;> (dsimp only [simplicialCohomologyIsoHomology, LinearEquiv.toModuleIso,
    ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]; rw [he0 (by simp) (by simp)]; rfl)

end CochainCore

/-! ### 3. Functoriality on `AbstractSimplicialComplex` -/

section Functoriality

private theorem injOn_iff_injective_comp_vertexEmbedding {ι : Type u} {κ : Type w} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (f : ι → κ) (c : K.RealizationCell n) :
    Set.InjOn f (c.val.val : Set ι) ↔ Function.Injective (f ∘ c.vertexEmbedding) := by
  refine ⟨fun hf i j hij ↦ c.vertexEmbedding.injective
    (hf (c.vertexEmbedding_mem i) (c.vertexEmbedding_mem j) hij), fun hf x hx y hy hxy ↦ ?_⟩
  have hx' : x ∈ Finset.univ.image c.vertexEmbedding := by
    rw [RealizationCell.image_vertexEmbedding]; exact Finset.mem_coe.mp hx
  have hy' : y ∈ Finset.univ.image c.vertexEmbedding := by
    rw [RealizationCell.image_vertexEmbedding]; exact Finset.mem_coe.mp hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy'
  exact congrArg c.vertexEmbedding (hf hxy)

variable {ι : Type u} {κ : Type w} {τ : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
variable {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
variable {P : AbstractSimplicialComplex τ}

private theorem tupleChain_apply_commute {R : Type v} [Ring R] {n : ℕ}
    (g : Fin (n + 1) → κ) (hg : Finset.univ.image g ∈ L) (d : L.RealizationCell n) (r : R) :
    TauCeti.OrderedSimplicialChain.tupleChain (K := L) R g d * r =
      r * TauCeti.OrderedSimplicialChain.tupleChain (K := L) R g d := by
  by_cases hinj : Function.Injective g
  · obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp (K := L) hinj hg
    rw [TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      smul_apply, Finsupp.single_apply]
    split_ifs
    · rw [zsmul_eq_mul, mul_one]; exact Int.cast_comm (Equiv.Perm.sign σ : ℤ) r
    · simp
  · rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]; simp

/-- Contravariant cochain pullback `f^* : C^n(L; R) →ₗ[R] C^n(K; R)` induced by a simplicial map
`f : K → L`, dual to `TauCeti.OrderedSimplicialChain.map`. -/
def cochainMap (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    L.OrderedSimplicialCochain R n →ₗ[R] K.OrderedSimplicialCochain R n where
  toFun y c :=
    L.cochainEval R n y (TauCeti.OrderedSimplicialChain.map R f n (Finsupp.single c 1))
  map_add' y₁ y₂ := by
    ext c
    simp only [Pi.add_apply, cochainEval, Finsupp.linearCombination_apply, Finsupp.sum,
      smul_eq_mul, mul_add, Finset.sum_add_distrib]
  map_smul' r y := by
    ext c
    have hc : Finset.univ.image (f ∘ c.vertexEmbedding) ∈ L :=
      f.image_comp_mem (c.image_vertexEmbedding ▸ c.val.property)
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, cochainEval,
      Finsupp.linearCombination_apply, TauCeti.OrderedSimplicialChain.map_single, one_smul]
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← mul_assoc, tupleChain_apply_commute (f ∘ c.vertexEmbedding) hc d r, mul_assoc]

/-- Evaluation of `AbstractSimplicialComplex.cochainMap` on a cell `c`. -/
theorem cochainMap_apply (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) (y : L.OrderedSimplicialCochain R n) (c : K.RealizationCell n) :
    cochainMap R f n y c =
      L.cochainEval R n y (TauCeti.OrderedSimplicialChain.map R f n (Finsupp.single c 1)) := by
  rfl

/-- `cochainMap R f n` is adjoint to `TauCeti.OrderedSimplicialChain.map R f n`. -/
theorem cochainEval_cochainMap (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) (y : L.OrderedSimplicialCochain R n)
    (z : TauCeti.OrderedSimplicialChain K R n) :
    K.cochainEval R n (cochainMap R f n y) z =
      L.cochainEval R n y (TauCeti.OrderedSimplicialChain.map R f n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single c a =>
    rw [cochainEval_single, cochainMap_apply, ← smul_eq_mul, ← map_smul, ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Over a commutative ring, `cochainEquivDualChain` intertwines `cochainMap` with `dualMap`. -/
theorem cochainEquivDualChain_cochainMap (R : Type v) [CommRing R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) (y : L.OrderedSimplicialCochain R n) :
    K.cochainEquivDualChain R n (cochainMap R f n y) =
      (TauCeti.OrderedSimplicialChain.map R f n).dualMap (L.cochainEquivDualChain R n y) :=
  LinearMap.ext fun z ↦ cochainEval_cochainMap R f n y z

/-- If `f` is not injective on a cell `c`, then `(cochainMap R f n y) c = 0`. -/
theorem cochainMap_apply_of_not_injOn (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) (y : L.OrderedSimplicialCochain R n) (c : K.RealizationCell n)
    (hf : ¬ Set.InjOn f (c.val.val : Set ι)) :
    cochainMap R f n y c = 0 := by
  have hni : ¬ Function.Injective (f ∘ c.vertexEmbedding) := by
    rwa [← injOn_iff_injective_comp_vertexEmbedding]
  simp [cochainMap_apply, TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hni]

/-- If `f` is strictly increasing on a cell `c`, then `(cochainMap R f n y) c = y (c.map f _)`. -/
theorem cochainMap_apply_of_strictMonoOn (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) (y : L.OrderedSimplicialCochain R n) (c : K.RealizationCell n)
    (hc : StrictMonoOn f (c.val.val : Set ι)) :
    cochainMap R f n y c = y (c.map f hc.injOn) := by
  rw [cochainMap_apply, TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn f c hc 1,
    cochainEval_single, one_mul]

/-- If `f` is injective on a cell `c`, then `(cochainMap R f n y) c` is `y (c.map f hf)` signed
by the sorting permutation `Tuple.sort (f ∘ c.vertexEmbedding)`. -/
theorem cochainMap_apply_of_injOn (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) (y : L.OrderedSimplicialCochain R n) (c : K.RealizationCell n)
    (hf : Set.InjOn f (c.val.val : Set ι)) :
    cochainMap R f n y c =
      Equiv.Perm.sign (Tuple.sort (f ∘ c.vertexEmbedding)) • y (c.map f hf) := by
  have hinj : Function.Injective (f ∘ c.vertexEmbedding) :=
    (injOn_iff_injective_comp_vertexEmbedding f c).mp hf
  have himg : Finset.univ.image (f ∘ c.vertexEmbedding) = (c.map f hf).val.val := by
    simp [← Finset.image_image]
  have hsort : (f ∘ c.vertexEmbedding) ∘ Tuple.sort (f ∘ c.vertexEmbedding) =
      (c.map f hf).vertexEmbedding := by
    have h1 := Tuple.comp_sort_eq_orderEmbOfFin hinj
    have hcard : (Finset.univ.image (f ∘ c.vertexEmbedding)).card = n + 1 := by
      rw [himg, (c.map f hf).property]
    have h2 : (Finset.univ.image (f ∘ c.vertexEmbedding)).orderEmbOfFin hcard =
        (c.map f hf).val.val.orderEmbOfFin (c.map f hf).property := by congr 1
    have h3 : ⇑((c.map f hf).val.val.orderEmbOfFin (c.map f hf).property) =
        ⇑(c.map f hf).vertexEmbedding :=
      (Finset.orderEmbOfFin_unique (c.map f hf).property (fun i ↦
          (c.map f hf).vertexEmbedding_mem i)
        (c.map f hf).strictMono_vertexEmbedding).symm
    exact h1.trans (by rw [h2, h3])
  let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort (f ∘ c.vertexEmbedding)
  have hcomp : f ∘ c.vertexEmbedding = (c.map f hf).vertexEmbedding ∘ σ.symm := by
    ext i; simpa [σ] using congrFun hsort (σ.symm i)
  change L.cochainEval R n y
      (TauCeti.OrderedSimplicialChain.map R f n (Finsupp.single c 1)) =
    Equiv.Perm.sign σ • y (c.map f hf)
  rw [TauCeti.OrderedSimplicialChain.map_single, one_smul, hcomp,
    TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul,
    cochainEval_single, one_mul, Equiv.Perm.sign_symm, ← Units.smul_def]

/-- `cochainMap` commutes with `orderedCoboundary`. -/
theorem orderedCoboundary_comp_cochainMap (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    (K.orderedCoboundary R n).comp (cochainMap R f n) =
      (cochainMap R f (n + 1)).comp (L.orderedCoboundary R n) := by
  ext y c
  have hcomm := LinearMap.congr_fun
    (TauCeti.OrderedSimplicialChain.boundary_comp_map (R := R) f n) (Finsupp.single c 1)
  have heq : K.cochainEval R (n + 1) (K.orderedCoboundary R n (cochainMap R f n y))
      (Finsupp.single c 1) =
    K.cochainEval R (n + 1) (cochainMap R f (n + 1) (L.orderedCoboundary R n y))
      (Finsupp.single c 1) := by
    rw [cochainEval_orderedCoboundary, cochainEval_cochainMap, cochainEval_cochainMap,
      cochainEval_orderedCoboundary]
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm]
  simpa [LinearMap.comp_apply] using heq

/-- The identity simplicial map induces the identity on ordered cochains. -/
@[simp] theorem cochainMap_id (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    cochainMap R (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
      n = LinearMap.id := by
  ext y c; simp [cochainMap_apply, TauCeti.OrderedSimplicialChain.map_id]

/-- Contravariant functoriality of `cochainMap`: `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem cochainMap_comp (R : Type v) [Ring R]
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    cochainMap R (g.comp f) n = (cochainMap R f n).comp (cochainMap R g n) := by
  ext y c
  simp only [LinearMap.comp_apply, cochainMap_apply,
    TauCeti.OrderedSimplicialChain.map_comp f g n]
  exact (cochainEval_cochainMap R g n y
    (TauCeti.OrderedSimplicialChain.map R f n (Finsupp.single c 1))).symm

/-- Induced contravariant map `H^n(f; R) : H^n(L; R) →ₗ[R] H^n(K; R)` on simplicial cohomology. -/
def cohomologyMap (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    L.SimplicialCohomology R n →ₗ[R] K.SimplicialCohomology R n :=
  Submodule.mapQ _ _
    ((cochainMap R f n).restrict (p := LinearMap.ker (L.orderedCoboundary R n))
      (q := LinearMap.ker (K.orderedCoboundary R n)) fun y hy ↦ by
        rw [LinearMap.mem_ker] at hy ⊢
        have hc := LinearMap.congr_fun (orderedCoboundary_comp_cochainMap R f n) y
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hy, map_zero])
    (by
      rintro ⟨y, hy⟩ hyb
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hyb ⊢
      cases n with
      | zero =>
        obtain ⟨u, hu⟩ := hyb
        simp only [orderedInCoboundary_zero, LinearMap.zero_apply] at hu ⊢
        exact ⟨fun p ↦ PEmpty.elim p, by simp [LinearMap.restrict_apply, ← hu]⟩
      | succ m =>
        obtain ⟨u, hu⟩ := hyb
        let u' : L.OrderedSimplicialCochain R m := u
        have hu' : L.orderedCoboundary R m u' = y := hu
        refine ⟨cochainMap R f m u', ?_⟩
        change K.orderedCoboundary R m (cochainMap R f m u') = cochainMap R f (m + 1) y
        have hc := LinearMap.congr_fun (orderedCoboundary_comp_cochainMap R f m) u'
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hu'])

/-- Action of `cohomologyMap` on a cocycle cohomology class. -/
@[simp] theorem cohomologyMap_mk (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) (y : LinearMap.ker (L.orderedCoboundary R n)) :
    cohomologyMap R f n (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨cochainMap R f n y.val, by
        have hc := LinearMap.congr_fun (orderedCoboundary_comp_cochainMap R f n) y.val
        simp only [LinearMap.comp_apply] at hc
        rw [LinearMap.mem_ker, hc, LinearMap.mem_ker.mp y.property, map_zero]⟩ := by rfl

/-- The identity simplicial map induces the identity on simplicial cohomology. -/
@[simp] theorem cohomologyMap_id (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    cohomologyMap R
        (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) n =
      LinearMap.id := by
  apply Submodule.linearMap_qext; ext ⟨y, hy⟩; simp [cohomologyMap_mk, cochainMap_id]

/-- Contravariant functoriality of `cohomologyMap`: `H^n(g ∘ f) = H^n(f) ∘ H^n(g)`. -/
theorem cohomologyMap_comp (R : Type v) [Ring R]
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    cohomologyMap R (g.comp f) n = (cohomologyMap R f n).comp (cohomologyMap R g n) := by
  apply Submodule.linearMap_qext; ext ⟨y, hy⟩; simp [cohomologyMap_mk, cochainMap_comp]

/-- Independence of total order: any two `LinearOrder` structures on `α` induce canonically
isomorphic ordered simplicial cohomology modules via the identity simplicial map. -/
@[expose] def cohomologyEquivOfLinearOrder {α : Type u} (K : AbstractSimplicialComplex α)
    (lo₁ lo₂ : LinearOrder α) (R : Type v) [Ring R] (n : ℕ) :
    @SimplicialCohomology α lo₁ K R _ n ≃ₗ[R] @SimplicialCohomology α lo₂ K R _ n :=
  let id₁ : @PreAbstractSimplicialComplex.SimplicialMap α α lo₁.toDecidableEq
      K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    @PreAbstractSimplicialComplex.SimplicialMap.id α lo₁.toDecidableEq
      K.toPreAbstractSimplicialComplex
  let id₂ : @PreAbstractSimplicialComplex.SimplicialMap α α lo₂.toDecidableEq
      K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    @PreAbstractSimplicialComplex.SimplicialMap.id α lo₂.toDecidableEq
      K.toPreAbstractSimplicialComplex
  LinearEquiv.ofLinearMap
    (@cohomologyMap α α lo₂ lo₁ K K R _ id₁ n)
    (@cohomologyMap α α lo₁ lo₂ K K R _ id₂ n)
    (by
      rw [← @cohomologyMap_comp α α α lo₂ lo₁ lo₂ K K K R _ id₂ id₁ n]
      have hid : @PreAbstractSimplicialComplex.SimplicialMap.comp α α α
          lo₁.toDecidableEq lo₂.toDecidableEq _ _ _ id₂ id₁ = id₂ := by
        apply DFunLike.ext; intro x; simp [id₁, id₂]
      rw [hid]; exact @cohomologyMap_id α lo₂ K R _ n)
    (by
      rw [← @cohomologyMap_comp α α α lo₁ lo₂ lo₁ K K K R _ id₁ id₂ n]
      have hid : @PreAbstractSimplicialComplex.SimplicialMap.comp α α α
          lo₂.toDecidableEq lo₁.toDecidableEq _ _ _ id₁ id₂ = id₁ := by
        apply DFunLike.ext; intro x; simp [id₁, id₂]
      rw [hid]; exact @cohomologyMap_id α lo₁ K R _ n)

end Functoriality

/-! ### 4. Field Duality, Finite-Dimensionality, and `H^0` Connected Components -/

section FieldDuality

variable {ι : Type u} [LinearOrder ι]

/-- Over any field `k`, `H^n(K; k)` is canonically `k`-linearly isomorphic to
`Module.Dual k (H_n(K; k))` (with no finiteness hypothesis on `K`). -/
def simplicialCohomologyEquivDualHomology (K : AbstractSimplicialComplex ι)
    (k : Type v) [Field k] (n : ℕ) :
    K.SimplicialCohomology k n ≃ₗ[k] Module.Dual k (K.SimplicialHomology k n) := by
  let evalCocycle : LinearMap.ker (K.orderedCoboundary k n) →ₗ[k]
      Module.Dual k (K.SimplicialHomology k n) :=
    { toFun := fun x ↦
        Submodule.liftQ _
          ((K.cochainEval k n x.val).comp (LinearMap.ker (K.orderedOutBoundary k n)).subtype)
          (by
            rintro ⟨z, hz⟩ hzb
            simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hzb
            obtain ⟨w, rfl⟩ := hzb
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
            rw [← K.cochainEval_orderedCoboundary k n x.val w, LinearMap.mem_ker.mp x.property]
            simp [cochainEval])
      map_add' := fun x y ↦ by
        apply Submodule.linearMap_qext; ext ⟨z, hz⟩
        change K.cochainEval k n (x.val + y.val) z =
            K.cochainEval k n x.val z + K.cochainEval k n y.val z
        simp only [cochainEval, Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        apply Submodule.linearMap_qext; ext ⟨z, hz⟩
        change K.cochainEval k n (r • x.val) z = r * K.cochainEval k n x.val z
        simp only [cochainEval, Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring }
  have hsurj : Function.Surjective evalCocycle := by
    intro ψ
    let ψZ : LinearMap.ker (K.orderedOutBoundary k n) →ₗ[k] k := ψ.comp (Submodule.mkQ _)
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ψZ
    let x : K.OrderedSimplicialCochain k n := (K.cochainEquivDualChain k n).symm φ
    have hφeq : K.cochainEval k n x = φ := (K.cochainEquivDualChain k n).apply_symm_apply φ
    have hx_ker : x ∈ LinearMap.ker (K.orderedCoboundary k n) := by
      rw [LinearMap.mem_ker]; ext c
      have h1 : K.orderedCoboundary k n x c =
          K.cochainEval k (n + 1) (K.orderedCoboundary k n x) (Finsupp.single c 1) := by simp
      rw [h1, K.cochainEval_orderedCoboundary k n x (Finsupp.single c 1), hφeq]
      have hmem : TauCeti.OrderedSimplicialChain.boundary k n (Finsupp.single c 1) ∈
          LinearMap.ker (K.orderedOutBoundary k n) :=
        K.boundary_le_ker_orderedOutBoundary k n ⟨Finsupp.single c 1, rfl⟩
      have hsub := LinearMap.congr_fun hφ ⟨_, hmem⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, ψZ, Submodule.mkQ_apply] at hsub
      rw [hsub]
      have hq : (Submodule.Quotient.mk ⟨_, hmem⟩ : K.SimplicialHomology k n) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨Finsupp.single c 1, rfl⟩
      rw [hq, map_zero]; rfl
    refine ⟨⟨x, hx_ker⟩, ?_⟩
    apply Submodule.linearMap_qext; ext ⟨z, hz⟩
    have hsub := LinearMap.congr_fun hφ ⟨z, hz⟩
    simpa [evalCocycle, ψZ, hφeq] using hsub
  have hker : LinearMap.ker evalCocycle =
      (LinearMap.range (K.orderedInCoboundary k n)).comap
        (LinearMap.ker (K.orderedCoboundary k n)).subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    refine ⟨fun hx0 ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hvan : ∀ z ∈ LinearMap.ker (K.orderedOutBoundary k n), K.cochainEval k n x z = 0 :=
        fun z hz ↦ by
          simpa [evalCocycle] using LinearMap.congr_fun hx0 (Submodule.Quotient.mk ⟨z, hz⟩)
      cases n with
      | zero =>
        have hx_zero : x = 0 := by
          ext c; simpa using hvan (Finsupp.single c 1) (LinearMap.mem_ker.mpr rfl)
        exact ⟨fun p ↦ PEmpty.elim p, by simp [orderedInCoboundary_zero, hx_zero]⟩
      | succ m =>
        let dm := TauCeti.OrderedSimplicialChain.boundary (K := K) k m
        let desc : (TauCeti.OrderedSimplicialChain K k (m + 1) ⧸ LinearMap.ker dm) →ₗ[k] k :=
          Submodule.liftQ (LinearMap.ker dm) (K.cochainEval k (m + 1) x)
            (fun z hz ↦ LinearMap.mem_ker.mpr (hvan z hz))
        let onRange : LinearMap.range dm →ₗ[k] k :=
          desc.comp dm.quotKerEquivRange.symm.toLinearMap
        obtain ⟨η, hη⟩ := LinearMap.exists_extend onRange
        let y : K.OrderedSimplicialCochain k m := (K.cochainEquivDualChain k m).symm η
        refine ⟨y, ?_⟩
        ext c
        have hηeq : K.cochainEval k m y = η := (K.cochainEquivDualChain k m).apply_symm_apply η
        have h1 : K.orderedInCoboundary k (m + 1) y c =
            K.cochainEval k (m + 1) (K.orderedCoboundary k m y) (Finsupp.single c 1) := by
          simp only [orderedInCoboundary_succ, cochainEval_single, one_mul]; rfl
        rw [h1, K.cochainEval_orderedCoboundary k m y (Finsupp.single c 1), hηeq]
        have hmem : dm (Finsupp.single c 1) ∈ LinearMap.range dm := ⟨Finsupp.single c 1, rfl⟩
        have hstep := LinearMap.congr_fun hη ⟨dm (Finsupp.single c 1), hmem⟩
        have hq : dm.quotKerEquivRange.symm ⟨dm (Finsupp.single c 1), hmem⟩ =
            Submodule.Quotient.mk (Finsupp.single c 1) := by
          apply dm.quotKerEquivRange.injective; simp
        change η (dm (Finsupp.single c 1)) = x c
        simpa [onRange, desc, hq] using hstep
    · apply Submodule.linearMap_qext; ext ⟨z, hz⟩
      change K.cochainEval k n x z = 0
      cases n with
      | zero =>
        simp only [orderedInCoboundary_zero, LinearMap.zero_apply] at hu
        rw [← hu]; simp [cochainEval]
      | succ m =>
        let u' : K.OrderedSimplicialCochain k m := u
        have hu' : K.orderedCoboundary k m u' = x := hu
        have hz' : TauCeti.OrderedSimplicialChain.boundary k m z = 0 := LinearMap.mem_ker.mp hz
        rw [← hu', K.cochainEval_orderedCoboundary k m u' z, hz', map_zero]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (evalCocycle.quotKerEquivOfSurjective hsurj)

/-- Evaluation of `simplicialCohomologyEquivDualHomology` on a cocycle class and homology class. -/
@[simp] theorem simplicialCohomologyEquivDualHomology_mk_mk
    (K : AbstractSimplicialComplex ι) (k : Type v) [Field k] (n : ℕ)
    (x : LinearMap.ker (K.orderedCoboundary k n))
    (z : LinearMap.ker (K.orderedOutBoundary k n)) :
    K.simplicialCohomologyEquivDualHomology k n (Submodule.Quotient.mk x)
        (Submodule.Quotient.mk z) = K.cochainEval k n x.val z.val := by rfl

/-- If `K` has finitely many faces, `K.SimplicialCohomology k n` is finite-dimensional. -/
theorem finiteDimensional_simplicialCohomology_of_finite (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (k : Type v) [Field k] (n : ℕ) :
    Module.Finite k (K.SimplicialCohomology k n) := by
  have : Finite (TauCeti.SetLike.Face K) := hK.to_subtype
  have : Finite (K.RealizationCell n) := Subtype.finite
  have : Module.Finite k (K.OrderedSimplicialCochain k n) := Module.Finite.pi
  infer_instance

/-- For finite `K` and any field `k`, `finrank k (H^n(K; k)) = K.bettiNumber k n`. -/
theorem finrank_simplicialCohomology_eq_bettiNumber (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (k : Type v) [Field k] (n : ℕ) :
    Module.finrank k (K.SimplicialCohomology k n) = K.bettiNumber k n := by
  have : Finite (TauCeti.SetLike.Face K) := hK.to_subtype
  have : Finite (K.RealizationCell n) := Subtype.finite
  have : Module.Finite k (TauCeti.OrderedSimplicialChain K k n) := Module.Finite.finsupp
  have : Module.Finite k (K.SimplicialHomology k n) := inferInstance
  rw [(K.simplicialCohomologyEquivDualHomology k n).finrank_eq,
    Subspace.dual_finrank_eq, K.bettiNumber_def]

/-- Over any ring `R`, `H^0(K; R)` is canonically isomorphic to functions on the connected
components of the `1`-skeleton of `K`. -/
def simplicialCohomologyZeroEquivComponents (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] :
    K.SimplicialCohomology R 0 ≃ₗ[R]
      (Quot (fun u v : ι ↦ ({u, v} : Finset ι) ∈ K) → R) :=
  let eKer : LinearMap.ker (K.orderedCoboundary R 0) ≃ₗ[R]
      (Quot (fun u v : ι ↦ ({u, v} : Finset ι) ∈ K) → R) :=
    { toFun := fun x ↦ Quot.lift (fun v ↦ x.val (RealizationCell.vertex K v)) fun u v huv ↦ by
        by_cases h : u = v
        · subst h; rfl
        · let e : K.RealizationCell 1 := ⟨⟨{u, v}, huv⟩, Finset.card_pair h⟩
          have hx0 : ∑ j : Fin 2, (-1 : R) ^ (j : ℕ) * x.val (e.face j) = 0 :=
            congrFun (LinearMap.mem_ker.mp x.property) e
          rw [Fin.sum_univ_two] at hx0
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul] at hx0
          have heq : x.val (e.face 0) = x.val (e.face 1) :=
            eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hx0)
          have hlt : e.vertexEmbedding 0 < e.vertexEmbedding 1 :=
            e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
          have h0m : e.vertexEmbedding 0 ∈ ({u, v} : Finset ι) := e.vertexEmbedding_mem 0
          have h1m : e.vertexEmbedding 1 ∈ ({u, v} : Finset ι) := e.vertexEmbedding_mem 1
          have himg : e.val.val = {e.vertexEmbedding 0, e.vertexEmbedding 1} := by
            rw [← e.image_vertexEmbedding]; ext w
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, eq_comm]
            refine ⟨fun ⟨a, ha⟩ ↦ by fin_cases a <;> simp [ha],
              fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩)⟩
          have hf0 : e.face 0 = RealizationCell.vertex K (e.vertexEmbedding 1) := by
            apply RealizationCell.ext
            rw [RealizationCell.face_val, RealizationCell.vertex_val, himg]
            ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h0, h1⟩ ↦ h1.resolve_left h0, fun hw ↦ ⟨hw ▸ hlt.ne', Or.inr hw⟩⟩
          have hf1 : e.face 1 = RealizationCell.vertex K (e.vertexEmbedding 0) := by
            apply RealizationCell.ext
            rw [RealizationCell.face_val, RealizationCell.vertex_val, himg]
            ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h0⟩ ↦ h0.resolve_right h1, fun hw ↦ ⟨hw ▸ hlt.ne, Or.inl hw⟩⟩
          rw [hf0, hf1] at heq
          rcases Finset.mem_insert.mp h0m with h0u | h0v
          · rcases Finset.mem_insert.mp h1m with h1u | h1v
            · exact (hlt.ne (h0u.trans h1u.symm)).elim
            · rw [Finset.mem_singleton.mp h1v, h0u] at heq; exact heq.symm
          · rw [Finset.mem_singleton.mp h0v] at heq hlt
            rcases Finset.mem_insert.mp h1m with h1u | h1v
            · rw [h1u] at heq; exact heq
            · exact (hlt.ne (Finset.mem_singleton.mp h1v).symm).elim
      invFun := fun f ↦
        ⟨fun c ↦ f (Quot.mk _ (c.vertexEmbedding 0)), LinearMap.mem_ker.mpr (by
          ext e
          change ∑ j : Fin 2, (-1 : R) ^ (j : ℕ) *
            f (Quot.mk _ ((e.face j).vertexEmbedding 0)) = 0
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
          have hsub : ({e.vertexEmbedding 1, e.vertexEmbedding 0} : Finset ι) ⊆ e.val.val := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact e.vertexEmbedding_mem 1
            · rw [Finset.mem_singleton.mp hw]; exact e.vertexEmbedding_mem 0
          have hadj : ({e.vertexEmbedding 1, e.vertexEmbedding 0} : Finset ι) ∈ K :=
            K.isRelLowerSet_faces.mem_of_le e.val.property hsub (Finset.insert_nonempty _ _)
          have hq : Quot.mk (fun u v : ι ↦ ({u, v} : Finset ι) ∈ K) (e.vertexEmbedding 1) =
              Quot.mk _ (e.vertexEmbedding 0) := Quot.sound hadj
          have h0 : (e.face 0).vertexEmbedding 0 = e.vertexEmbedding 1 := by simp
          have h1 : (e.face 1).vertexEmbedding 0 = e.vertexEmbedding 0 := by simp
          rw [h0, h1, hq, add_neg_cancel])⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext c
        change x.val (RealizationCell.vertex K (c.vertexEmbedding 0)) = x.val c
        rw [← c.eq_vertex]
      right_inv := fun f ↦ by ext q; induction q using Quot.ind with | _ v => simp
      map_add' := fun _ _ ↦ by ext q; induction q using Quot.ind with | _ v => rfl
      map_smul' := fun _ _ ↦ by ext q; induction q using Quot.ind with | _ v => rfl }
  (K.simplicialCohomologyZeroEquiv R).trans eKer

/-- Evaluation of `simplicialCohomologyZeroEquivComponents` on a `0`-cocycle class. -/
@[simp] theorem simplicialCohomologyZeroEquivComponents_mk (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (x : LinearMap.ker (K.orderedCoboundary R 0)) (v : ι) :
    K.simplicialCohomologyZeroEquivComponents R (Submodule.Quotient.mk x) (Quot.mk _ v) =
      x.val (RealizationCell.vertex K v) := by rfl

end FieldDuality

end AbstractSimplicialComplex

/-! ### 5. Pre-Abstract Simplicial Complex Cohomology API -/

namespace PreAbstractSimplicialComplex

section PreComplexCohomology

variable {α : Type u} {β : Type w} {γ : Type*}
variable [LinearOrder α] [LinearOrder β] [LinearOrder γ]

private def redecMap {ι₁ ι₂ : Type*} {d₁ d₂ : DecidableEq ι₂}
    {A : PreAbstractSimplicialComplex ι₁} {B : PreAbstractSimplicialComplex ι₂}
    (f : @SimplicialMap ι₁ ι₂ d₁ A B) : @SimplicialMap ι₁ ι₂ d₂ A B :=
  Subsingleton.elim d₁ d₂ ▸ f

private theorem coe_redecMap {ι₁ ι₂ : Type*} {d₁ d₂ : DecidableEq ι₂}
    {A : PreAbstractSimplicialComplex ι₁} {B : PreAbstractSimplicialComplex ι₂}
    (f : @SimplicialMap ι₁ ι₂ d₁ A B) :
    ⇑(redecMap (d₂ := d₂) f) = ⇑f := by
  cases Subsingleton.elim d₁ d₂; rfl

private def castCohomologyOfEq {V : Type u} [LinearOrder V]
    {K₁ K₂ : AbstractSimplicialComplex V} (h : K₁ = K₂) (R : Type v) [Ring R] (n : ℕ) :
    K₁.SimplicialCohomology R n ≃ₗ[R] K₂.SimplicialCohomology R n := by
  subst h; exact LinearEquiv.refl R _

/-- Canonical bijection between `n`-cells of `K.vertexComplex` and `(n + 1)`-element faces
of `K`. -/
def realizationCellEquivFace (K : PreAbstractSimplicialComplex α) (n : ℕ) :
    K.vertexComplex.RealizationCell n ≃ {σ : Finset α // σ ∈ K ∧ σ.card = n + 1} := by
  classical
  exact
    { toFun := fun c ↦
        ⟨c.val.val.image Subtype.val, c.val.property, by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, c.property]⟩
      invFun := fun s ↦
        have heq : (s.val.subtype (· ∈ K.vertices)).image Subtype.val = s.val := by
          ext v
          simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨mem_vertices_of_mem s.property.1 hv, hv⟩⟩
        ⟨⟨s.val.subtype (· ∈ K.vertices), by
          change (s.val.subtype
              (· ∈ K.vertices)).image Subtype.val ∈ K; rw [heq]; exact s.property.1⟩,
          by rw [← Finset.card_image_of_injective _ Subtype.val_injective, heq]; exact s.property.2⟩
      left_inv := fun c ↦ by
        apply AbstractSimplicialComplex.RealizationCell.ext; ext v
        simp only [Finset.mem_subtype, Finset.mem_image, Subtype.exists, mem_vertices,
          exists_and_right, exists_eq_right, Subtype.coe_eta, exists_prop, and_iff_right_iff_imp]
        exact fun _ ↦ v.property
      right_inv := fun s ↦ by
        apply Subtype.ext; ext v
        simp only [Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hv⟩ ↦ by simpa using hv,
          fun hv ↦ ⟨mem_vertices_of_mem s.property.1 hv, by simpa⟩⟩ }

/-- Underlying ambient face of a realization cell under `realizationCellEquivFace`. -/
@[simp] theorem realizationCellEquivFace_coe (K : PreAbstractSimplicialComplex α) (n : ℕ)
    (c : K.vertexComplex.RealizationCell n) :
    (K.realizationCellEquivFace n c).val = c.val.val.image Subtype.val := by rfl

/-- Ordered simplicial `n`-cochains on a pre-abstract simplicial complex `K` with values in `R`. -/
abbrev OrderedSimplicialCochain (K : PreAbstractSimplicialComplex α) (R : Type v) (n : ℕ) :
    Type (max u v) :=
  K.vertexComplex.OrderedSimplicialCochain R n

/-- Canonical `R`-linear isomorphism between `OrderedSimplicialCochain K R n` and `R`-valued
functions on `(n + 1)`-element faces `{σ : Finset α // σ ∈ K ∧ σ.card = n + 1}`. -/
@[expose] def cochainEquivFaceFun (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R]
    (n : ℕ) :
    OrderedSimplicialCochain K R n ≃ₗ[R]
      ({σ : Finset α // σ ∈ K ∧ σ.card = n + 1} → R) :=
  LinearEquiv.funCongrLeft R R (K.realizationCellEquivFace n).symm

/-- Over a commutative ring `R`, `OrderedSimplicialCochain K R n` is canonically `R`-linearly
isomorphic to `Module.Dual R (TauCeti.OrderedSimplicialChain K.vertexComplex R n)`. -/
def cochainEquivDualChain (K : PreAbstractSimplicialComplex α) (R : Type v) [CommRing R]
    (n : ℕ) :
    OrderedSimplicialCochain K R n ≃ₗ[R]
      Module.Dual R (TauCeti.OrderedSimplicialChain K.vertexComplex R n) :=
  K.vertexComplex.cochainEquivDualChain R n

/-- The ordered simplicial coboundary `δ^n : C^n(K; R) →ₗ[R] C^{n+1}(K; R)` on `K`. -/
@[expose] def orderedCoboundary (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R]
    (n : ℕ) :
    OrderedSimplicialCochain K R n →ₗ[R] OrderedSimplicialCochain K R (n + 1) :=
  K.vertexComplex.orderedCoboundary R n

/-- Definitional equation for `PreAbstractSimplicialComplex.orderedCoboundary`. -/
theorem orderedCoboundary_def (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R] (n : ℕ) :
    orderedCoboundary K R n = K.vertexComplex.orderedCoboundary R n := by rfl

/-- Evaluation of `PreAbstractSimplicialComplex.orderedCoboundary` on an `(n + 1)`-cell. -/
@[simp, grind =] theorem orderedCoboundary_apply (K : PreAbstractSimplicialComplex α) (R : Type v)
    [Ring R] (n : ℕ) (x : OrderedSimplicialCochain K R n)
    (c : K.vertexComplex.RealizationCell (n + 1)) :
    orderedCoboundary K R n x c = ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) * x (c.face j) := by rfl

/-- The ordered coboundary on `K` squares to zero. -/
@[simp, grind =] theorem orderedCoboundary_comp_orderedCoboundary
    (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R] (n : ℕ) :
    (orderedCoboundary K R (n + 1)).comp (orderedCoboundary K R n) = 0 :=
  K.vertexComplex.orderedCoboundary_comp_orderedCoboundary R n

/-- Under `cochainEquivDualChain`, `orderedCoboundary K R n` is the linear dual of `boundary`. -/
theorem cochainEquivDualChain_orderedCoboundary (K : PreAbstractSimplicialComplex α)
    (R : Type v) [CommRing R] (n : ℕ) (x : OrderedSimplicialCochain K R n) :
    cochainEquivDualChain K R (n + 1) (orderedCoboundary K R n x) =
      (TauCeti.OrderedSimplicialChain.boundary R n).dualMap (cochainEquivDualChain K R n x) :=
  K.vertexComplex.cochainEquivDualChain_orderedCoboundary R n x

/-- The ordered simplicial cochain complex of `K` in `CochainComplex (ModuleCat R) ℕ`. -/
@[expose] def orderedSimplicialCochainComplex (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] :
    CochainComplex (ModuleCat.{max u v} R) ℕ :=
  K.vertexComplex.orderedSimplicialCochainComplex R

/-- Concrete `n`-th ordered simplicial cohomology module `H^n(K; R)` of `K`. -/
abbrev SimplicialCohomology (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R] (n : ℕ) :
    Type (max u v) :=
  K.vertexComplex.SimplicialCohomology R n

/-- Canonical `R`-linear isomorphism `H^0(K; R) ≃ₗ[R] ker(δ^0)`. -/
@[expose] def simplicialCohomologyZeroEquiv (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] :
    SimplicialCohomology K R 0 ≃ₗ[R] LinearMap.ker (orderedCoboundary K R 0) :=
  K.vertexComplex.simplicialCohomologyZeroEquiv R

/-- Canonical isomorphism identifying `SimplicialCohomology K R n` with the categorical homology of
`orderedSimplicialCochainComplex K R`. -/
@[expose] def simplicialCohomologyIsoHomology (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] (n : ℕ) :
    ModuleCat.of R (SimplicialCohomology K R n) ≅
      (orderedSimplicialCochainComplex K R).homology n :=
  K.vertexComplex.simplicialCohomologyIsoHomology R n

variable {K K' K'' : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
variable {M : PreAbstractSimplicialComplex γ}

/-- Contravariant cochain map induced by a simplicial map between active-vertex complexes. -/
def cochainMap (R : Type v) [Ring R]
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    OrderedSimplicialCochain L R n →ₗ[R] OrderedSimplicialCochain K R n :=
  AbstractSimplicialComplex.cochainMap R (redecMap f) n

/-- Convenience wrapper for the cochain map induced by an ambient simplicial map `f : K → L`. -/
@[expose] def cochainMapOfSimplicialMap (R : Type v) [Ring R] (f : SimplicialMap K L) (n : ℕ) :
    OrderedSimplicialCochain L R n →ₗ[R] OrderedSimplicialCochain K R n :=
  cochainMap R f.onVertexComplex n

/-- If `f` is not injective on a cell `c`, then `(cochainMap R f n y) c = 0`. -/
theorem cochainMap_apply_of_not_injOn (R : Type v) [Ring R]
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (n : ℕ) (y : OrderedSimplicialCochain L R n) (c : K.vertexComplex.RealizationCell n)
    (hf : ¬ Set.InjOn f (c.val.val : Set K.vertices)) :
    cochainMap R f n y c = 0 :=
  AbstractSimplicialComplex.cochainMap_apply_of_not_injOn R (redecMap f) n y c
    (by rwa [coe_redecMap])

/-- If `f` is strictly increasing on `c`, then `(cochainMap R f n y) c = y (c.map f _)`. -/
theorem cochainMap_apply_of_strictMonoOn (R : Type v) [Ring R]
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (n : ℕ) (y : OrderedSimplicialCochain L R n) (c : K.vertexComplex.RealizationCell n)
    (hc : StrictMonoOn f (c.val.val : Set K.vertices)) :
    cochainMap R f n y c = y (c.map f hc.injOn) := by
  have h1 := AbstractSimplicialComplex.cochainMap_apply_of_strictMonoOn R (redecMap f) n y c
    (by rwa [coe_redecMap])
  rw [cochainMap, h1]
  congr 1; apply AbstractSimplicialComplex.RealizationCell.ext; ext w; simp [coe_redecMap]

/-- If `f` is injective on `c`, then `(cochainMap R f n y) c` is `y (c.map f hf)` signed by
`Tuple.sort (f ∘ c.vertexEmbedding)`. -/
theorem cochainMap_apply_of_injOn (R : Type v) [Ring R]
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (n : ℕ) (y : OrderedSimplicialCochain L R n) (c : K.vertexComplex.RealizationCell n)
    (hf : Set.InjOn f (c.val.val : Set K.vertices)) :
    cochainMap R f n y c =
      Equiv.Perm.sign (Tuple.sort (f ∘ c.vertexEmbedding)) • y (c.map f hf) := by
  have h1 := AbstractSimplicialComplex.cochainMap_apply_of_injOn R (redecMap f) n y c
    (by rwa [coe_redecMap])
  rw [cochainMap, h1]
  congr 1
  · congr 1; congr 1; rw [coe_redecMap]
  · congr 1; apply AbstractSimplicialComplex.RealizationCell.ext; ext w; simp [coe_redecMap]

/-- `cochainMap` commutes with `orderedCoboundary`. -/
theorem orderedCoboundary_comp_cochainMap (R : Type v) [Ring R]
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    (orderedCoboundary K R n).comp (cochainMap R f n) =
      (cochainMap R f (n + 1)).comp (orderedCoboundary L R n) :=
  AbstractSimplicialComplex.orderedCoboundary_comp_cochainMap R (redecMap f) n

/-- The identity active-vertex simplicial map induces the identity on cochains. -/
@[simp] theorem cochainMap_id (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R] (n : ℕ) :
    cochainMap R (SimplicialMap.id K.vertexComplex.toPreAbstractSimplicialComplex) n =
      LinearMap.id := by
  have hid : redecMap (d₂ := LinearOrder.toDecidableEq)
      (SimplicialMap.id K.vertexComplex.toPreAbstractSimplicialComplex) =
      @SimplicialMap.id K.vertices LinearOrder.toDecidableEq
        K.vertexComplex.toPreAbstractSimplicialComplex := by
    apply DFunLike.ext; intro v; rw [coe_redecMap]; simp
  rw [cochainMap, hid, AbstractSimplicialComplex.cochainMap_id]

/-- Contravariant functoriality of `PreAbstractSimplicialComplex.cochainMap`. -/
theorem cochainMap_comp (R : Type v) [Ring R]
    (g : SimplicialMap L.vertexComplex.toPreAbstractSimplicialComplex
      M.vertexComplex.toPreAbstractSimplicialComplex)
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    cochainMap R (g.comp f) n = (cochainMap R f n).comp (cochainMap R g n) := by
  have hcomp : redecMap (d₂ := LinearOrder.toDecidableEq) (g.comp f) =
      @SimplicialMap.comp _ _ _ LinearOrder.toDecidableEq LinearOrder.toDecidableEq _ _ _
        (redecMap g) (redecMap f) := by
    apply DFunLike.ext; intro v; simp [coe_redecMap]
  rw [cochainMap, hcomp, AbstractSimplicialComplex.cochainMap_comp]; rfl

/-- Induced contravariant map `H^n(f; R) : H^n(L; R) →ₗ[R] H^n(K; R)` on simplicial cohomology. -/
def cohomologyMap (R : Type v) [Ring R]
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    SimplicialCohomology L R n →ₗ[R] SimplicialCohomology K R n :=
  AbstractSimplicialComplex.cohomologyMap R (redecMap f) n

/-- Identification of `PreAbstractSimplicialComplex.cohomologyMap` with
`AbstractSimplicialComplex.cohomologyMap` for any `LinearOrder.toDecidableEq`-typed simplicial map
with the same underlying vertex function. -/
theorem cohomologyMap_eq_abstract (R : Type v) [Ring R]
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (f' : @SimplicialMap K.vertices L.vertices LinearOrder.toDecidableEq
      K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (h : ∀ v, f' v = f v) (n : ℕ) :
    cohomologyMap R f n = AbstractSimplicialComplex.cohomologyMap R f' n := by
  have heq : redecMap (d₂ := LinearOrder.toDecidableEq) f = f' := by
    apply DFunLike.ext; intro v; rw [coe_redecMap, h]
  rw [cohomologyMap, heq]

/-- Convenience wrapper for the cohomology map induced by an ambient simplicial map `f : K → L`. -/
def cohomologyMapOfSimplicialMap (R : Type v) [Ring R] (f : SimplicialMap K L) (n : ℕ) :
    SimplicialCohomology L R n →ₗ[R] SimplicialCohomology K R n :=
  cohomologyMap R f.onVertexComplex n

/-- Unfolding lemma for `cohomologyMapOfSimplicialMap`. -/
theorem cohomologyMapOfSimplicialMap_def (R : Type v) [Ring R] (f : SimplicialMap K L) (n : ℕ) :
    cohomologyMapOfSimplicialMap R f n = cohomologyMap R f.onVertexComplex n := by rfl

/-- The identity simplicial map induces the identity on `SimplicialCohomology`. -/
@[simp] theorem cohomologyMap_id (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R]
    (n : ℕ) :
    cohomologyMap R (SimplicialMap.id K.vertexComplex.toPreAbstractSimplicialComplex) n =
      LinearMap.id := by
  have hid : redecMap (d₂ := LinearOrder.toDecidableEq)
      (SimplicialMap.id K.vertexComplex.toPreAbstractSimplicialComplex) =
      @SimplicialMap.id K.vertices LinearOrder.toDecidableEq
        K.vertexComplex.toPreAbstractSimplicialComplex := by
    apply DFunLike.ext; intro v; rw [coe_redecMap]; simp
  rw [cohomologyMap, hid, AbstractSimplicialComplex.cohomologyMap_id]

/-- Contravariant functoriality of `PreAbstractSimplicialComplex.cohomologyMap`. -/
theorem cohomologyMap_comp (R : Type v) [Ring R]
    (g : SimplicialMap L.vertexComplex.toPreAbstractSimplicialComplex
      M.vertexComplex.toPreAbstractSimplicialComplex)
    (f : SimplicialMap K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    cohomologyMap R (g.comp f) n = (cohomologyMap R f n).comp (cohomologyMap R g n) := by
  have hcomp : redecMap (d₂ := LinearOrder.toDecidableEq) (g.comp f) =
      @SimplicialMap.comp _ _ _ LinearOrder.toDecidableEq LinearOrder.toDecidableEq _ _ _
        (redecMap g) (redecMap f) := by
    apply DFunLike.ext; intro v; simp [coe_redecMap]
  rw [cohomologyMap, hcomp, AbstractSimplicialComplex.cohomologyMap_comp]; rfl

/-- An active-vertex simplicial isomorphism induces an `R`-linear isomorphism on cohomology. -/
@[expose] def cohomologyEquivOfVertexSimplicialEquiv (R : Type v) [Ring R]
    (e : VertexSimplicialEquiv K L) (n : ℕ) :
    SimplicialCohomology L R n ≃ₗ[R] SimplicialCohomology K R n :=
  LinearEquiv.ofLinearMap
    (cohomologyMap R e.toSimplicialMap n)
    (cohomologyMap R e.symm.toSimplicialMap n)
    (by
      rw [← cohomologyMap_comp]
      have hid : e.symm.toSimplicialMap.comp e.toSimplicialMap =
          SimplicialMap.id K.vertexComplex.toPreAbstractSimplicialComplex := by
        apply DFunLike.ext; intro v
        simp [SimplicialMap.comp_apply, SimplicialEquiv.toSimplicialMap_apply]
      rw [hid, cohomologyMap_id])
    (by
      rw [← cohomologyMap_comp]
      have hid : e.toSimplicialMap.comp e.symm.toSimplicialMap =
          SimplicialMap.id L.vertexComplex.toPreAbstractSimplicialComplex := by
        apply DFunLike.ext; intro w
        simp [SimplicialMap.comp_apply, SimplicialEquiv.toSimplicialMap_apply]
      rw [hid, cohomologyMap_id])

/-- An ambient simplicial equivalence `e : SimplicialEquiv K L` induces an `R`-linear isomorphism
on simplicial cohomology in every degree. -/
@[expose] def cohomologyEquivOfSimplicialEquiv (R : Type v) [Ring R]
    (e : SimplicialEquiv K L) (n : ℕ) :
    SimplicialCohomology L R n ≃ₗ[R] SimplicialCohomology K R n :=
  cohomologyEquivOfVertexSimplicialEquiv R e.onVertexComplex n

/-- Cochain restriction along a subcomplex inclusion `h : K' ≤ K`. -/
@[expose] def cochainRestrict (R : Type v) [Ring R] (h : K' ≤ K) (n : ℕ) :
    OrderedSimplicialCochain K R n →ₗ[R] OrderedSimplicialCochain K' R n :=
  cochainMap R (SimplicialMap.inclusion h).onVertexComplex n

/-- Cohomology restriction `H^n(K; R) →ₗ[R] H^n(K'; R)` along a subcomplex inclusion
`h : K' ≤ K`. -/
def cohomologyRestrict (R : Type v) [Ring R] (h : K' ≤ K) (n : ℕ) :
    SimplicialCohomology K R n →ₗ[R] SimplicialCohomology K' R n :=
  cohomologyMap R (SimplicialMap.inclusion h).onVertexComplex n

/-- Definitional equation for `PreAbstractSimplicialComplex.cohomologyRestrict`. -/
theorem cohomologyRestrict_def (R : Type v) [Ring R] (h : K' ≤ K) (n : ℕ) :
    cohomologyRestrict R h n = cohomologyMap R (SimplicialMap.inclusion h).onVertexComplex n := by
  rfl

/-- Restricting along the reflexive inclusion `le_rfl` is the identity on cohomology. -/
@[simp] theorem cohomologyRestrict_id (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R]
    (n : ℕ) : cohomologyRestrict R (le_rfl : K ≤ K) n = LinearMap.id := by
  have hid : (SimplicialMap.inclusion (le_rfl : K ≤ K)).onVertexComplex =
      SimplicialMap.id K.vertexComplex.toPreAbstractSimplicialComplex := by
    apply DFunLike.ext; intro v; apply Subtype.ext; simp
  rw [cohomologyRestrict, hid, cohomologyMap_id]

/-- Cohomology restriction is contravariantly functorial for nested subcomplex inclusions. -/
theorem cohomologyRestrict_comp (R : Type v) [Ring R] (h₁ : K'' ≤ K') (h₂ : K' ≤ K) (n : ℕ) :
    cohomologyRestrict R (h₁.trans h₂) n =
      (cohomologyRestrict R h₁ n).comp (cohomologyRestrict R h₂ n) := by
  have hcomp : (SimplicialMap.inclusion (h₁.trans h₂)).onVertexComplex =
      (SimplicialMap.inclusion h₂).onVertexComplex.comp
        (SimplicialMap.inclusion h₁).onVertexComplex := by
    apply DFunLike.ext; intro v; apply Subtype.ext; simp
  rw [cohomologyRestrict, hcomp, cohomologyMap_comp]; rfl

/-- Independence of total order on the ambient vertex type `V`: any two `LinearOrder V` structures
yield canonically isomorphic `SimplicialCohomology K R n`. -/
def cohomologyEquivOfLinearOrder {V : Type u} (K : PreAbstractSimplicialComplex V)
    (lo₁ lo₂ : LinearOrder V) (R : Type v) [Ring R] (n : ℕ) :
    @SimplicialCohomology V lo₁ K R _ n ≃ₗ[R] @SimplicialCohomology V lo₂ K R _ n :=
  have hdec : lo₁.toDecidableEq = lo₂.toDecidableEq := Subsingleton.elim _ _
  have hvc : @PreAbstractSimplicialComplex.vertexComplex V lo₁.toDecidableEq K =
      @PreAbstractSimplicialComplex.vertexComplex V lo₂.toDecidableEq K := by rw [hdec]
  let e1 := AbstractSimplicialComplex.cohomologyEquivOfLinearOrder
    (@PreAbstractSimplicialComplex.vertexComplex V lo₁.toDecidableEq K)
    (@Subtype.instLinearOrder V lo₁ (· ∈ K.vertices))
    (@Subtype.instLinearOrder V lo₂ (· ∈ K.vertices)) R n
  e1.trans (@castCohomologyOfEq K.vertices (@Subtype.instLinearOrder V lo₂ (· ∈ K.vertices))
    _ _ hvc R _ n)

/-- Changing to the same linear order induces the identity isomorphism on `SimplicialCohomology`. -/
@[simp] theorem cohomologyEquivOfLinearOrder_self {V : Type u}
    (K : PreAbstractSimplicialComplex V) (lo : LinearOrder V) (R : Type v) [Ring R] (n : ℕ) :
    @cohomologyEquivOfLinearOrder V K lo lo R _ n = LinearEquiv.refl R _ := by
  ext x
  simp [cohomologyEquivOfLinearOrder, AbstractSimplicialComplex.cohomologyEquivOfLinearOrder,
    castCohomologyOfEq]

/-- Over any field `k`, `SimplicialCohomology K k n` is canonically `k`-linearly isomorphic to
`Module.Dual k (K.vertexComplex.SimplicialHomology k n)`. -/
@[expose] def simplicialCohomologyEquivDualHomology (K : PreAbstractSimplicialComplex α)
    (k : Type v) [Field k] (n : ℕ) :
    SimplicialCohomology K k n ≃ₗ[k] Module.Dual k (K.vertexComplex.SimplicialHomology k n) :=
  K.vertexComplex.simplicialCohomologyEquivDualHomology k n

/-- If `K` has finitely many faces, `SimplicialCohomology K k n` is finite-dimensional. -/
theorem finiteDimensional_simplicialCohomology_of_finite (K : PreAbstractSimplicialComplex α)
    (hK : K.faces.Finite) (k : Type v) [Field k] (n : ℕ) :
    Module.Finite k (SimplicialCohomology K k n) :=
  K.vertexComplex.finiteDimensional_simplicialCohomology_of_finite
    (K.vertexComplex_faces_finite (isFinite_iff_faces_finite.mpr hK)) k n

/-- If `K` has finitely many faces, `finrank k (SimplicialCohomology K k n)` equals
`K.vertexComplex.bettiNumber k n`. -/
theorem finrank_simplicialCohomology_eq_bettiNumber (K : PreAbstractSimplicialComplex α)
    (hK : K.faces.Finite) (k : Type v) [Field k] (n : ℕ) :
    Module.finrank k (SimplicialCohomology K k n) = K.vertexComplex.bettiNumber k n :=
  K.vertexComplex.finrank_simplicialCohomology_eq_bettiNumber
    (K.vertexComplex_faces_finite (isFinite_iff_faces_finite.mpr hK)) k n

/-- Over any ring `R`, `SimplicialCohomology K R 0` is canonically `R`-linearly isomorphic to
`R`-valued functions on connected components of `K`. -/
@[expose] def simplicialCohomologyZeroEquivComponents (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] :
    SimplicialCohomology K R 0 ≃ₗ[R]
      (Quot (fun u v : K.vertices ↦ ({u.val, v.val} : Finset α) ∈ K) → R) :=
  let hrel :
      (fun u v : K.vertices ↦
        (@insert K.vertices (Finset K.vertices)
          (@Finset.instInsert K.vertices LinearOrder.toDecidableEq) u {v}) ∈ K.vertexComplex) =
      (fun u v : K.vertices ↦ ({u.val, v.val} : Finset α) ∈ K) := by
    have hdec : (LinearOrder.toDecidableEq : DecidableEq K.vertices) =
        @Subtype.instDecidableEq α (· ∈ K.vertices) LinearOrder.toDecidableEq :=
      Subsingleton.elim _ _
    funext u v
    rw [hdec]
    simp [mem_vertexComplex, Finset.image_insert, Finset.image_singleton]
  (K.vertexComplex.simplicialCohomologyZeroEquivComponents R).trans
    (LinearEquiv.funCongrLeft R R (Equiv.cast (congrArg Quot hrel)).symm)

/-- When `K` has finitely many faces, `finrank k (H^0(K; k))` equals the number of connected
components of `K`. -/
theorem finrank_simplicialCohomology_zero_eq_natCard_components
    (K : PreAbstractSimplicialComplex α) (hK : K.faces.Finite) (k : Type v) [Field k] :
    Module.finrank k (SimplicialCohomology K k 0) =
      Nat.card (Quot (fun u v : K.vertices ↦ ({u.val, v.val} : Finset α) ∈ K)) := by
  have hfinV : K.vertices.Finite :=
    hK.preimage (Finset.singleton_injective (α := α)).injOn
  have : Finite K.vertices := hfinV.to_subtype
  have : Finite (Quot (fun u v : K.vertices ↦ ({u.val, v.val} : Finset α) ∈ K)) :=
    Finite.of_surjective _ Quot.mk_surjective
  let := Fintype.ofFinite (Quot (fun u v : K.vertices ↦ ({u.val, v.val} : Finset α) ∈ K))
  rw [(K.simplicialCohomologyZeroEquivComponents k).finrank_eq, Module.finrank_pi,
    Nat.card_eq_fintype_card]

end PreComplexCohomology

/-! ### 6. Non-Degenerate Finite Witnesses -/

section Witnesses

/-- The boundary of the `2`-simplex on `Fin 3` has `1`-dimensional first cohomology over any field
`k`. -/
theorem finrank_simplicialCohomology_standardSuccSimplexBoundary_one (k : Type v) [Field k] :
    Module.finrank k
        ((AbstractSimplicialComplex.standardSuccSimplexBoundary 1).SimplicialCohomology k 1) =
      1 := by
  rw [AbstractSimplicialComplex.finrank_simplicialCohomology_eq_bettiNumber _ (Set.toFinite _) k 1]
  exact AbstractSimplicialComplex.bettiNumber_standardSuccSimplexBoundary_one_one k

/-- The full `2`-simplex on `Fin 3` has vanishing first cohomology over any field `k`. -/
theorem finrank_simplicialCohomology_top_fin_three_one (k : Type v) [Field k] :
    Module.finrank k ((⊤ : AbstractSimplicialComplex (Fin 3)).SimplicialCohomology k 1) = 0 := by
  rw [AbstractSimplicialComplex.finrank_simplicialCohomology_eq_bettiNumber _ (Set.toFinite _) k 1]
  exact AbstractSimplicialComplex.bettiNumber_top_fin_three_one k

end Witnesses

end PreAbstractSimplicialComplex
