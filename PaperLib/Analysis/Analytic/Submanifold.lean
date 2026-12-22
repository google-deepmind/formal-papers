module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.Analytic.Submanifold.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Submanifold.Immersion
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Topology.Algebra.Module.Equiv.Fin

/-!
# Intrinsic Algebra, Regular Level Sets, Tangent Spaces, and Transversality on Submanifolds

We develop the intrinsic algebraic, differential, and intersection theory of coordinate analytic
submanifolds `S ⊆ 𝕜ⁿ` of dimension `d ≤ n` over a nontrivially normed field `𝕜`
(`TauCeti.IsAnalyticSubmanifold`):
1. Algebraic and coordinate closure laws for `TauCeti.AnalyticOnSubmanifold`, the scalar
   `𝕜`-subalgebra `TauCeti.IsAnalyticSubmanifold.subalgebra`, and the preconnected identity
   principle over `RCLike` fields.
2. The intrinsic tangent space `TauCeti.submanifoldTangentSpace 𝕜 d S x`, unconditional chart
   independence, the linear slice criterion, exact dimension `d`, and local set-germ invariance.
3. Over complete `𝕜`, the analytic regular-value submersion theorem, the kernel tangent-space
   formula on regular fibers, transverse intersections, and concrete witnesses in `ℝ²` and `ℝ³`.

## Main declarations

* `TauCeti.IsAnalyticSubmanifold.analyticOnSubmanifold_const`, `analyticOnSubmanifold_id`,
  `analyticOnSubmanifold_proj`, `analyticOnSubmanifold_pi_iff`, `analyticOnSubmanifold_sum`,
  `analyticOnSubmanifold_prod`, `TauCeti.IsAnalyticSubmanifold.subalgebra`,
  `TauCeti.AnalyticOnSubmanifold.add`, `neg`, `sub`, `const_smul`, `smul`, `mul`, `pow`, `inv`,
  `div`: intrinsic algebraic operations and scalar `𝕜`-subalgebra.
* `TauCeti.IsAnalyticSubmanifold.eqOn_zero_of_isPreconnected_of_eventuallyEq`,
  `TauCeti.IsAnalyticSubmanifold.eqOn_of_isPreconnected_of_eventuallyEq`: preconnected identity
  principle.
* `TauCeti.submanifoldTangentSpace`, `TauCeti.IsAnalyticChart.submanifoldTangentSpace_eq_range`,
  `TauCeti.IsAnalyticChart.mem_submanifoldTangentSpace_iff`,
  `TauCeti.IsAnalyticSubmanifold.finrank_submanifoldTangentSpace`,
  `TauCeti.submanifoldTangentSpace_congr_of_eventuallyEq`: intrinsic tangent space API.
* `TauCeti.isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv`,
  `TauCeti.submanifoldTangentSpace_setOf_eq_of_surjective_fderiv`: regular-value submersion theorem
  and kernel tangent-space formula.
* `TauCeti.IsAnalyticSubmanifold.le_add_of_sup_tangentSpace_eq_top`,
  `TauCeti.IsAnalyticSubmanifold.inter_of_sup_tangentSpace_eq_top`,
  `TauCeti.IsAnalyticSubmanifold.submanifoldTangentSpace_inter_of_sup_eq_top`,
  `TauCeti.exists_transverse_coordPlanes_finThree_real`,
  `TauCeti.exists_nontransverse_parabola_axis_finTwo_real`: transverse intersections and witnesses.

## References

* Wenqiang Yang, Wenyuan Wu, Greg Reid, *Index Reduction for Degenerated Differential-Algebraic
  Equations by Embedding*, arXiv:2210.16707 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology

namespace TauCeti

/-! ### Intrinsic algebraic operations and function subalgebra -/

section Algebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {n d : ℕ} {S : Set (Fin n → 𝕜)}

/-- Every constant map into `E` is analytic on a `d`-dimensional analytic submanifold `S`. -/
theorem IsAnalyticSubmanifold.analyticOnSubmanifold_const
    (hS : IsAnalyticSubmanifold d S) (c : E) :
    AnalyticOnSubmanifold d (fun _ : Fin n → 𝕜 ↦ c) S :=
  analyticOnNhd_const.analyticOnSubmanifold hS

/-- The ambient identity map on `Fin n → 𝕜` is analytic on every `d`-dimensional analytic
submanifold `S`. -/
theorem IsAnalyticSubmanifold.analyticOnSubmanifold_id
    (hS : IsAnalyticSubmanifold d S) :
    AnalyticOnSubmanifold d (id : (Fin n → 𝕜) → Fin n → 𝕜) S :=
  analyticOnNhd_id.analyticOnSubmanifold hS

/-- Every ambient coordinate projection `x ↦ x i` is analytic on a `d`-dimensional analytic
submanifold `S`. -/
theorem IsAnalyticSubmanifold.analyticOnSubmanifold_proj
    (hS : IsAnalyticSubmanifold d S) (i : Fin n) :
    AnalyticOnSubmanifold d (fun x : Fin n → 𝕜 ↦ x i) S :=
  ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n ↦ 𝕜) i).analyticOnNhd
    S).analyticOnSubmanifold hS

/-- On a `d`-dimensional analytic submanifold `S`, a map into a finite product of normed spaces is
analytic in dimension `d` if and only if each coordinate component is analytic in dimension `d`. -/
theorem IsAnalyticSubmanifold.analyticOnSubmanifold_pi_iff
    {ι : Type*} [Fintype ι] {Fm : ι → Type*}
    [∀ i, NormedAddCommGroup (Fm i)] [∀ i, NormedSpace 𝕜 (Fm i)]
    (hS : IsAnalyticSubmanifold d S) {f : (Fin n → 𝕜) → ∀ i, Fm i} :
    AnalyticOnSubmanifold d f S ↔ ∀ i, AnalyticOnSubmanifold d (fun x ↦ f x i) S := by
  refine ⟨fun hf i ↦ ?_, fun hf ↦ TauCeti.analyticOnSubmanifold_iff.2 fun x hx ↦ ?_⟩
  · exact ((ContinuousLinearMap.proj (R := 𝕜) (φ := Fm) i).analyticOnNhd
      univ).comp_analyticOnSubmanifold hf (mapsTo_univ _ _)
  · obtain ⟨e, hxe, he⟩ := hS.exists_isAnalyticChart x hx
    exact ⟨e, hxe, he, analyticAt_pi_iff.2 fun i ↦ (hf i).analyticAt_chart hx he hxe⟩

namespace AnalyticOnSubmanifold

variable {f g : (Fin n → 𝕜) → E}

/-- Pointwise addition preserves `AnalyticOnSubmanifold`. -/
theorem add (hf : AnalyticOnSubmanifold d f S) (hg : AnalyticOnSubmanifold d g S) :
    AnalyticOnSubmanifold d (f + g) S :=
  analyticOnSubmanifold_iff.2 fun x hx ↦
    let ⟨e, hxe, he, hf'⟩ := analyticOnSubmanifold_iff.1 hf x hx
    ⟨e, hxe, he, hf'.add (hg.analyticAt_chart hx he hxe)⟩

/-- Pointwise negation preserves `AnalyticOnSubmanifold`. -/
theorem neg (hf : AnalyticOnSubmanifold d f S) :
    AnalyticOnSubmanifold d (-f) S :=
  analyticOnSubmanifold_iff.2 fun x hx ↦
    let ⟨e, hxe, he, hf'⟩ := analyticOnSubmanifold_iff.1 hf x hx
    ⟨e, hxe, he, hf'.neg⟩

/-- Pointwise subtraction preserves `AnalyticOnSubmanifold`. -/
theorem sub (hf : AnalyticOnSubmanifold d f S) (hg : AnalyticOnSubmanifold d g S) :
    AnalyticOnSubmanifold d (f - g) S :=
  analyticOnSubmanifold_iff.2 fun x hx ↦
    let ⟨e, hxe, he, hf'⟩ := analyticOnSubmanifold_iff.1 hf x hx
    ⟨e, hxe, he, hf'.sub (hg.analyticAt_chart hx he hxe)⟩

/-- Left scalar multiplication by a constant in a normed `𝕜`-algebra preserves
`AnalyticOnSubmanifold`. -/
theorem const_smul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    [Module A E] [IsBoundedSMul A E] [IsScalarTower 𝕜 A E]
    (hf : AnalyticOnSubmanifold d f S) (c : A) :
    AnalyticOnSubmanifold d (c • f) S :=
  analyticOnSubmanifold_iff.2 fun x hx ↦
    let ⟨e, hxe, he, hf'⟩ := analyticOnSubmanifold_iff.1 hf x hx
    ⟨e, hxe, he, analyticAt_const.smul hf'⟩

/-- Pointwise scalar multiplication by an `A`-valued intrinsic analytic map preserves
`AnalyticOnSubmanifold`. -/
theorem smul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    [Module A E] [IsBoundedSMul A E] [IsScalarTower 𝕜 A E]
    {φ : (Fin n → 𝕜) → A} (hφ : AnalyticOnSubmanifold d φ S)
    (hf : AnalyticOnSubmanifold d f S) :
    AnalyticOnSubmanifold d (φ • f) S :=
  analyticOnSubmanifold_iff.2 fun x hx ↦
    let ⟨e, hxe, he, hφ'⟩ := analyticOnSubmanifold_iff.1 hφ x hx
    ⟨e, hxe, he, hφ'.smul (hf.analyticAt_chart hx he hxe)⟩

/-- Pointwise multiplication in a normed `𝕜`-algebra preserves `AnalyticOnSubmanifold`. -/
theorem mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {f g : (Fin n → 𝕜) → A} (hf : AnalyticOnSubmanifold d f S)
    (hg : AnalyticOnSubmanifold d g S) :
    AnalyticOnSubmanifold d (f * g) S :=
  analyticOnSubmanifold_iff.2 fun x hx ↦
    let ⟨e, hxe, he, hf'⟩ := analyticOnSubmanifold_iff.1 hf x hx
    ⟨e, hxe, he, hf'.mul (hg.analyticAt_chart hx he hxe)⟩

/-- Pointwise natural-number powers in a normed `𝕜`-algebra preserve `AnalyticOnSubmanifold`. -/
theorem pow {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {f : (Fin n → 𝕜) → A} (hf : AnalyticOnSubmanifold d f S) (m : ℕ) :
    AnalyticOnSubmanifold d (f ^ m) S :=
  analyticOnSubmanifold_iff.2 fun x hx ↦
    let ⟨e, hxe, he, hf'⟩ := analyticOnSubmanifold_iff.1 hf x hx
    ⟨e, hxe, he, hf'.pow m⟩

/-- Pointwise inversion in a normed division `𝕜`-algebra preserves `AnalyticOnSubmanifold`
whenever the function is nonvanishing at every point of `S`. -/
theorem inv {𝕝 : Type*} [NormedDivisionRing 𝕝] [NormedAlgebra 𝕜 𝕝]
    {f : (Fin n → 𝕜) → 𝕝} (hf : AnalyticOnSubmanifold d f S)
    (h0 : ∀ x ∈ S, f x ≠ 0) :
    AnalyticOnSubmanifold d f⁻¹ S :=
  analyticOnSubmanifold_iff.2 fun x hx ↦ by
    obtain ⟨e, hxe, he, hf'⟩ := analyticOnSubmanifold_iff.1 hf x hx
    refine ⟨e, hxe, he, hf'.inv ?_⟩
    rw [he.symm_firstCoords_firstCoords_apply hxe hx]
    exact h0 x hx

/-- Pointwise division in a normed division `𝕜`-algebra preserves `AnalyticOnSubmanifold`
whenever the denominator is nonvanishing at every point of `S`. -/
theorem div {𝕝 : Type*} [NormedDivisionRing 𝕝] [NormedAlgebra 𝕜 𝕝]
    {f g : (Fin n → 𝕜) → 𝕝} (hf : AnalyticOnSubmanifold d f S)
    (hg : AnalyticOnSubmanifold d g S) (h0 : ∀ x ∈ S, g x ≠ 0) :
    AnalyticOnSubmanifold d (f / g) S :=
  analyticOnSubmanifold_iff.2 fun x hx ↦ by
    obtain ⟨e, hxe, he, hf'⟩ := analyticOnSubmanifold_iff.1 hf x hx
    refine ⟨e, hxe, he, hf'.div (hg.analyticAt_chart hx he hxe) ?_⟩
    rw [he.symm_firstCoords_firstCoords_apply hxe hx]
    exact h0 x hx

end AnalyticOnSubmanifold

/-- Finite sums of maps analytic on a `d`-dimensional analytic submanifold `S` are analytic on
`S`. -/
theorem IsAnalyticSubmanifold.analyticOnSubmanifold_sum {ι : Type*}
    (hS : IsAnalyticSubmanifold d S) (s : Finset ι) {f : ι → (Fin n → 𝕜) → E}
    (hf : ∀ i ∈ s, AnalyticOnSubmanifold d (f i) S) :
    AnalyticOnSubmanifold d (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hS.analyticOnSubmanifold_const (0 : E)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite products of maps into a commutative normed `𝕜`-algebra analytic on a `d`-dimensional
analytic submanifold `S` are analytic on `S`. -/
theorem IsAnalyticSubmanifold.analyticOnSubmanifold_prod {ι A : Type*} [NormedCommRing A]
    [NormedAlgebra 𝕜 A] (hS : IsAnalyticSubmanifold d S) (s : Finset ι) {f : ι → (Fin n → 𝕜) → A}
    (hf : ∀ i ∈ s, AnalyticOnSubmanifold d (f i) S) :
    AnalyticOnSubmanifold d (fun x ↦ ∏ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hS.analyticOnSubmanifold_const (1 : A)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The `𝕜`-subalgebra of scalar functions `(Fin n → 𝕜) → 𝕜` analytic on a `d`-dimensional
analytic submanifold `S`. -/
def IsAnalyticSubmanifold.subalgebra (hS : IsAnalyticSubmanifold d S) :
    Subalgebra 𝕜 ((Fin n → 𝕜) → 𝕜) where
  carrier := {f | AnalyticOnSubmanifold d f S}
  mul_mem' hf hg := hf.mul hg
  one_mem' := hS.analyticOnSubmanifold_const 1
  add_mem' hf hg := hf.add hg
  zero_mem' := hS.analyticOnSubmanifold_const 0
  algebraMap_mem' c := hS.analyticOnSubmanifold_const c

/-- Underlying set characterization of `IsAnalyticSubmanifold.subalgebra`. -/
theorem IsAnalyticSubmanifold.subalgebra_def (hS : IsAnalyticSubmanifold d S) :
    (hS.subalgebra : Set ((Fin n → 𝕜) → 𝕜)) = {f | AnalyticOnSubmanifold d f S} := by rfl

/-- Membership in `hS.subalgebra` is equivalent to `AnalyticOnSubmanifold d f S`. -/
@[simp, grind =]
theorem IsAnalyticSubmanifold.mem_subalgebra_iff (hS : IsAnalyticSubmanifold d S)
    {f : (Fin n → 𝕜) → 𝕜} :
    f ∈ hS.subalgebra ↔ AnalyticOnSubmanifold d f S := by rfl

end Algebra

/-! ### Identity principle on preconnected analytic submanifolds -/

section IdentityPrinciple

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {n d : ℕ} {S : Set (Fin n → 𝕜)} {f g : (Fin n → 𝕜) → E} {x₀ : Fin n → 𝕜}

/-- **Identity principle for vanishing on preconnected analytic submanifolds.** Over `ℝ` or `ℂ`
(`RCLike 𝕜`), if `S ⊆ 𝕜ⁿ` is a preconnected `d`-dimensional analytic submanifold and `f` is
analytic on `S` in dimension `d` and vanishes on a relative neighborhood of some `x₀ ∈ S`, then `f`
vanishes identically on `S`. -/
theorem IsAnalyticSubmanifold.eqOn_zero_of_isPreconnected_of_eventuallyEq
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hf : AnalyticOnSubmanifold d f S) (hx₀ : x₀ ∈ S) (hzero : f =ᶠ[𝓝[S] x₀] 0) :
    EqOn f 0 S := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hconn
  let Z : Set S := {x : S | f =ᶠ[𝓝[S] x.val] 0}
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, hxS⟩ hxZ
    obtain ⟨U, hU, hxU, hUS⟩ := mem_nhdsWithin.1 (hxZ : {y | f y = 0} ∈ 𝓝[S] x)
    refine mem_of_superset ((hU.preimage continuous_subtypeVal).mem_nhds hxU) ?_
    rintro ⟨y, _⟩ hyU
    change f =ᶠ[𝓝[S] y] 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU), self_mem_nhdsWithin]
      with z hzU hzS
    exact hUS ⟨hzU, hzS⟩
  have hZ_closed : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨x, hxS⟩ hxZ
    obtain ⟨e, hxe, he⟩ := hS.exists_isAnalyticChart x hxS
    let u₀ := firstCoords 𝕜 n d (e x)
    let φ : (Fin d → 𝕜) → Fin n → 𝕜 := fun u ↦ e.symm (firstCoords 𝕜 d n u)
    have ht : firstCoords 𝕜 d n ⁻¹' e.target ∈ 𝓝 u₀ := by
      refine (firstCoords 𝕜 d n).continuous.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds ?_)
      rw [he.firstCoords_firstCoords_apply hxe hxS]
      exact e.map_source hxe
    obtain ⟨r, hr, hBr⟩ := Metric.mem_nhds_iff.1 ht
    let B := Metric.ball u₀ r
    have hV : IsOpen (e.source ∩ e ⁻¹' (firstCoords 𝕜 n d ⁻¹' B)) :=
      e.isOpen_inter_preimage (Metric.isOpen_ball.preimage (firstCoords 𝕜 n d).continuous)
    have hxV : x ∈ e.source ∩ e ⁻¹' (firstCoords 𝕜 n d ⁻¹' B) :=
      ⟨hxe, by simpa [B, u₀] using hr⟩
    refine mem_of_superset ((hV.preimage continuous_subtypeVal).mem_nhds hxV) ?_
    rintro ⟨y, hyS⟩ hyV hyZ
    let u₁ := firstCoords 𝕜 n d (e y)
    have hu₁ : u₁ ∈ B := hyV.2
    have hφy : φ u₁ = y := he.symm_firstCoords_firstCoords_apply hyV.1 hyS
    have hφan : AnalyticOnNhd 𝕜 (f ∘ φ) B :=
      (hf.analyticOnNhd he).mono hBr
    have hφzero : (f ∘ φ) =ᶠ[𝓝 u₁] 0 := by
      have hcont : Tendsto φ (𝓝 u₁) (𝓝[S] y) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · rw [← hφy]
          exact (he.analyticAt_symm_firstCoords hyV.1 hyS).continuousAt.tendsto
        · exact (he.eventually_symm_firstCoords_mem hyV.1 hyS).mono fun _ hw ↦ hw.2
      exact hcont.eventually hyZ
    let _ : NormedSpace ℝ 𝕜 := NormedSpace.restrictScalars ℝ 𝕜 𝕜
    have hBzero : EqOn (f ∘ φ) 0 B :=
      hφan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball u₀ r).isPreconnected hu₁ hφzero
    apply hxZ
    change f =ᶠ[𝓝[S] x] 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), self_mem_nhdsWithin]
      with z hzV hzS
    have hφz : φ (firstCoords 𝕜 n d (e z)) = z :=
      he.symm_firstCoords_firstCoords_apply hzV.1 hzS
    have hz0 : (f ∘ φ) (firstCoords 𝕜 n d (e z)) = 0 := hBzero hzV.2
    change f z = 0
    simpa only [Function.comp_apply, hφz] using hz0
  have hZ_univ : Z = univ :=
    IsClopen.eq_univ ⟨hZ_closed, hZ_open⟩ ⟨⟨x₀, hx₀⟩, hzero⟩
  intro x hxS
  have hxZ : (⟨x, hxS⟩ : S) ∈ Z := hZ_univ ▸ mem_univ _
  exact mem_of_mem_nhdsWithin hxS hxZ

/-- **Identity principle on preconnected analytic submanifolds.** Over `ℝ` or `ℂ` (`RCLike 𝕜`), if
`S ⊆ 𝕜ⁿ` is a preconnected `d`-dimensional analytic submanifold and `f, g : (Fin n → 𝕜) → E` are
analytic on `S` in dimension `d` and agree on a relative neighborhood of some `x₀ ∈ S`, then `f` and
`g` agree at every point of `S`. -/
theorem IsAnalyticSubmanifold.eqOn_of_isPreconnected_of_eventuallyEq
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hf : AnalyticOnSubmanifold d f S) (hg : AnalyticOnSubmanifold d g S)
    (hx₀ : x₀ ∈ S) (hfg : f =ᶠ[𝓝[S] x₀] g) :
    EqOn f g S := by
  have hzero : (f - g) =ᶠ[𝓝[S] x₀] 0 :=
    hfg.mono fun _ hx ↦ sub_eq_zero.2 hx
  intro x hxS
  exact sub_eq_zero.1
    (hS.eqOn_zero_of_isPreconnected_of_eventuallyEq hconn (hf.sub hg) hx₀ hzero hxS)

end IdentityPrinciple

/-! ### Intrinsic tangent space, chart independence, and dimension -/

section TangentSpace

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {n : ℕ}

/-- The *intrinsic tangent space* `T_x^{(d)} S` of a subset `S ⊆ 𝕜ⁿ` at `x ∈ 𝕜ⁿ` in dimension `d`,
defined as the supremum of the ranges of the local chart-parametrization derivatives
`D(u ↦ e.symm (u, 0))(u₀)` over all `d`-dimensional analytic charts `e` of `S` with
`x ∈ e.source ∩ S` (defaulting to `⊥` when `x ∉ S` or no such chart exists). By
`TauCeti.IsAnalyticChart.submanifoldTangentSpace_eq_range`, every chart around `x ∈ S` realizes the
exact same `d`-dimensional subspace. -/
noncomputable def submanifoldTangentSpace (d : ℕ) (S : Set (Fin n → 𝕜)) (x : Fin n → 𝕜) :
    Submodule 𝕜 (Fin n → 𝕜) :=
  sSup {W : Submodule 𝕜 (Fin n → 𝕜) |
    ∃ e, x ∈ e.source ∧ x ∈ S ∧ IsAnalyticChart d S e ∧
      W = LinearMap.range
        (fderiv 𝕜 (fun u ↦ e.symm (firstCoords 𝕜 d n u)) (firstCoords 𝕜 n d (e x))).toLinearMap}

variable {𝕜} {d : ℕ} {S T : Set (Fin n → 𝕜)}
  {e : OpenPartialHomeomorph (Fin n → 𝕜) (Fin n → 𝕜)} {x : Fin n → 𝕜}

/-- Explicit supremum definition of `submanifoldTangentSpace`. -/
theorem submanifoldTangentSpace_def :
    submanifoldTangentSpace 𝕜 d S x =
      sSup {W : Submodule 𝕜 (Fin n → 𝕜) |
        ∃ e, x ∈ e.source ∧ x ∈ S ∧ IsAnalyticChart d S e ∧
          W = LinearMap.range
            (fderiv 𝕜 (fun u ↦ e.symm (firstCoords 𝕜 d n u))
              (firstCoords 𝕜 n d (e x))).toLinearMap} := by rfl

/-- Outside `S`, the intrinsic tangent space `submanifoldTangentSpace 𝕜 d S x` defaults to `⊥`. -/
@[simp, grind =]
theorem submanifoldTangentSpace_eq_bot_of_notMem (hx : x ∉ S) :
    submanifoldTangentSpace 𝕜 d S x = ⊥ :=
  submanifoldTangentSpace_def.trans <| sSup_eq_bot.2 fun _ ⟨_, _, hxS, _, _⟩ ↦ absurd hxS hx

/-- At a point admitting no `d`-dimensional analytic chart of `S`, `submanifoldTangentSpace`
evaluates to `⊥`. -/
theorem submanifoldTangentSpace_eq_bot_of_forall_not_isAnalyticChart
    (h : ∀ e, x ∈ e.source → ¬ IsAnalyticChart d S e) :
    submanifoldTangentSpace 𝕜 d S x = ⊥ :=
  submanifoldTangentSpace_def.trans <| sSup_eq_bot.2 fun _ ⟨e, hxe, _, he, _⟩ ↦ absurd he (h e hxe)

private lemma mem_range_fderiv_symm_firstCoords_iff
    (he : IsAnalyticChart d S e) (hx : x ∈ e.source) (hxS : x ∈ S) {v : Fin n → 𝕜} :
    v ∈ LinearMap.range
        (fderiv 𝕜 (fun u ↦ e.symm (firstCoords 𝕜 d n u)) (firstCoords 𝕜 n d (e x))).toLinearMap ↔
      ∀ i : Fin n, d ≤ i.val → fderiv 𝕜 e x v i = 0 := by
  obtain ⟨A, hA⟩ := e.exists_hasFDerivAt_of_chart hx (he.analyticOnNhd x hx).differentiableAt
    (he.analyticOnNhd_symm (e x) (e.map_source hx)).differentiableAt
  have hAd : fderiv 𝕜 e x = (A : (Fin n → 𝕜) →L[𝕜] Fin n → 𝕜) := hA.fderiv
  have hA' : HasFDerivAt e (A : (Fin n → 𝕜) →L[𝕜] Fin n → 𝕜) (e.symm (e x)) := by
    rwa [e.left_inv hx]
  have hAsymm : fderiv 𝕜 e.symm (e x) = (A.symm : (Fin n → 𝕜) →L[𝕜] Fin n → 𝕜) :=
    (e.hasFDerivAt_symm (e.map_source hx) hA').fderiv
  set u₀ := firstCoords 𝕜 n d (e x)
  set φ : (Fin d → 𝕜) → Fin n → 𝕜 := fun u ↦ e.symm (firstCoords 𝕜 d n u)
  have hφd : fderiv 𝕜 φ u₀ = (fderiv 𝕜 e.symm (e x)).comp (firstCoords 𝕜 d n) := by
    have h1 : DifferentiableAt 𝕜 e.symm (firstCoords 𝕜 d n u₀) := by
      rw [he.firstCoords_firstCoords_apply hx hxS]
      exact (he.analyticOnNhd_symm (e x) (e.map_source hx)).differentiableAt
    rw [show φ = e.symm ∘ firstCoords 𝕜 d n from rfl,
      fderiv_comp u₀ h1 (firstCoords 𝕜 d n).differentiableAt,
      he.firstCoords_firstCoords_apply hx hxS, (firstCoords 𝕜 d n).fderiv]
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨w, rfl⟩ i hi
    rw [hφd, hAsymm, hAd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, A.apply_symm_apply]
    exact firstCoords_apply_of_le w hi
  · intro hv
    refine ⟨firstCoords 𝕜 n d (A v), ?_⟩
    rw [hφd, hAsymm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hAv : firstCoords 𝕜 d n (firstCoords 𝕜 n d (A v)) = A v := by
      refine firstCoords_firstCoords_eq_self_iff.2 fun i hi ↦ ?_
      simpa [hAd] using hv i hi
    rw [hAv, A.symm_apply_apply]

/-- **Chart independence of the intrinsic tangent space.** In any `d`-dimensional analytic chart `e`
of `S` around `x ∈ S`, `submanifoldTangentSpace 𝕜 d S x` equals the range of the parametrization
derivative `fderiv 𝕜 (fun u ↦ e.symm (firstCoords 𝕜 d n u)) (firstCoords 𝕜 n d (e x))`. -/
theorem IsAnalyticChart.submanifoldTangentSpace_eq_range
    (he : IsAnalyticChart d S e) (hx : x ∈ e.source) (hxS : x ∈ S) :
    submanifoldTangentSpace 𝕜 d S x =
      LinearMap.range
        (fderiv 𝕜 (fun u ↦ e.symm (firstCoords 𝕜 d n u))
          (firstCoords 𝕜 n d (e x))).toLinearMap := by
  rw [submanifoldTangentSpace_def]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨e, hx, hxS, he, rfl⟩)
  rintro W ⟨e', hxe', -, he', rfl⟩ v hv
  rw [mem_range_fderiv_symm_firstCoords_iff he hx hxS]
  rcases hv with ⟨w, rfl⟩
  intro i hi
  set u₀' := firstCoords 𝕜 n d (e' x)
  set φ' : (Fin d → 𝕜) → Fin n → 𝕜 := fun u ↦ e'.symm (firstCoords 𝕜 d n u)
  have hmem : ∀ᶠ u in 𝓝 u₀', e (φ' u) i = 0 := by
    have hφ'x : φ' u₀' = x := he'.symm_firstCoords_firstCoords_apply hxe' hxS
    have hcont : ContinuousAt φ' u₀' := (he'.analyticAt_symm_firstCoords hxe' hxS).continuousAt
    filter_upwards [he'.eventually_symm_firstCoords_mem hxe' hxS,
      hcont.preimage_mem_nhds (hφ'x ▸ e.open_source.mem_nhds hx)] with u hu hue
    exact (he.mem_iff hue).1 hu.2 i hi
  have hcomp_zero : fderiv 𝕜 (fun u ↦ e (φ' u) i) u₀' = 0 := by
    have hzero_ev : (fun u ↦ e (φ' u) i) =ᶠ[𝓝 u₀'] (0 : (Fin d → 𝕜) → 𝕜) := hmem
    simpa using hzero_ev.fderiv_eq
  have hφ'x : φ' u₀' = x := he'.symm_firstCoords_firstCoords_apply hxe' hxS
  have hd_φ' : DifferentiableAt 𝕜 φ' u₀' :=
    (he'.analyticAt_symm_firstCoords hxe' hxS).differentiableAt
  have hd_e : DifferentiableAt 𝕜 e (φ' u₀') :=
    hφ'x ▸ (he.analyticOnNhd x hx).differentiableAt
  let p_i := ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n ↦ 𝕜) i
  have hchain : fderiv 𝕜 (fun u ↦ e (φ' u) i) u₀' =
      p_i.comp ((fderiv 𝕜 e x).comp (fderiv 𝕜 φ' u₀')) := by
    change fderiv 𝕜 (p_i ∘ (e ∘ φ')) u₀' = _
    rw [fderiv_comp u₀' p_i.differentiableAt (hd_e.comp u₀' hd_φ'),
      p_i.fderiv, fderiv_comp u₀' hd_e hd_φ', hφ'x]
  have hw0 := DFunLike.congr_fun (hchain.symm.trans hcomp_zero) w
  simpa [p_i] using hw0

/-- **Chart slice characterization of tangent vectors.** In any `d`-dimensional analytic chart `e`
of `S` around `x ∈ S`, an ambient vector `v` lies in `submanifoldTangentSpace 𝕜 d S x` if and only
if all coordinates of `fderiv 𝕜 e x v` of index at least `d` vanish. -/
theorem IsAnalyticChart.mem_submanifoldTangentSpace_iff
    (he : IsAnalyticChart d S e) (hx : x ∈ e.source) (hxS : x ∈ S) {v : Fin n → 𝕜} :
    v ∈ submanifoldTangentSpace 𝕜 d S x ↔
      ∀ i : Fin n, d ≤ i.val → fderiv 𝕜 e x v i = 0 := by
  rw [he.submanifoldTangentSpace_eq_range hx hxS, mem_range_fderiv_symm_firstCoords_iff he hx hxS]

/-- At every point `x` of a `d`-dimensional analytic submanifold `S ⊆ 𝕜ⁿ`, the intrinsic tangent
space `submanifoldTangentSpace 𝕜 d S x` has `𝕜`-dimension `d`. -/
theorem IsAnalyticSubmanifold.finrank_submanifoldTangentSpace
    (hS : IsAnalyticSubmanifold d S) (hx : x ∈ S) :
    Module.finrank 𝕜 (submanifoldTangentSpace 𝕜 d S x) = d := by
  obtain ⟨e, hxe, he⟩ := hS.exists_isAnalyticChart x hx
  rw [he.submanifoldTangentSpace_eq_range hxe hx]
  simpa using LinearMap.finrank_range_of_inj
    (he.injective_fderiv_symm_firstCoords hxe hx hS.le)

/-- Local germ invariance: if two sets `S` and `T` agree on a neighborhood of `x`, they have the
same intrinsic tangent space at `x`. -/
theorem submanifoldTangentSpace_congr_of_eventuallyEq
    (hST : S =ᶠ[𝓝 x] T) :
    submanifoldTangentSpace 𝕜 d S x = submanifoldTangentSpace 𝕜 d T x := by
  have haux : ∀ {A B : Set (Fin n → 𝕜)}, A =ᶠ[𝓝 x] B →
      submanifoldTangentSpace 𝕜 d A x ≤ submanifoldTangentSpace 𝕜 d B x := by
    intro A B hAB
    rw [submanifoldTangentSpace_def]
    refine sSup_le ?_
    rintro W ⟨e, hxe, hxA, he, rfl⟩
    obtain ⟨U, hU_sub, hU, hxU⟩ := eventually_nhds_iff.1 (eventuallyEqSet_iff.1 hAB)
    have hxB : x ∈ B := (hU_sub x hxU).1 hxA
    let e' := e.restrOpen U hU
    have hxe' : x ∈ e'.source := ⟨hxe, hxU⟩
    have he' : IsAnalyticChart d B e' := by
      refine (isAnalyticChart_congr_set ?_).1 (he.restrOpen hU)
      ext y
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨hye, hyU⟩, hyA⟩ ↦ ⟨⟨hye, hyU⟩, (hU_sub y hyU).1 hyA⟩,
        fun ⟨⟨hye, hyU⟩, hyB⟩ ↦ ⟨⟨hye, hyU⟩, (hU_sub y hyU).2 hyB⟩⟩
    rw [he'.submanifoldTangentSpace_eq_range hxe' hxB]
    have hparam : (fun u ↦ e'.symm (firstCoords 𝕜 d n u)) =
        fun u ↦ e.symm (firstCoords 𝕜 d n u) := by ext u; simp [e']
    have hpt : e' x = e x := by simp [e']
    rw [hparam, hpt]
  exact le_antisymm (haux hST) (haux hST.symm)

/-- **Dimension bound for transverse intersections.** If analytic submanifolds `S₁` and `S₂` of
dimensions `d₁` and `d₂` in `𝕜ⁿ` meet transversely at some point `x ∈ S₁ ∩ S₂`, then
`n ≤ d₁ + d₂`. -/
theorem IsAnalyticSubmanifold.le_add_of_sup_tangentSpace_eq_top
    {d₁ d₂ : ℕ} {S₁ S₂ : Set (Fin n → 𝕜)} {x : Fin n → 𝕜}
    (hS₁ : IsAnalyticSubmanifold d₁ S₁) (hS₂ : IsAnalyticSubmanifold d₂ S₂)
    (hx : x ∈ S₁ ∩ S₂)
    (htrans : submanifoldTangentSpace 𝕜 d₁ S₁ x ⊔ submanifoldTangentSpace 𝕜 d₂ S₂ x = ⊤) :
    n ≤ d₁ + d₂ := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (submanifoldTangentSpace 𝕜 d₁ S₁ x) (submanifoldTangentSpace 𝕜 d₂ S₂ x)
  rw [htrans, finrank_top, Module.finrank_fin_fun,
    hS₁.finrank_submanifoldTangentSpace hx.1, hS₂.finrank_submanifoldTangentSpace hx.2] at hsup
  omega

end TangentSpace

/-! ### Analytic regular-value submersion theorem and transverse intersections -/

section SubmersionAndTransversality

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {n k : ℕ}

/-- **Analytic regular-value submersion theorem.** Over a complete nontrivially normed field `𝕜`,
if `k ≤ n`, `U ⊆ 𝕜ⁿ` is open, `F : (Fin n → 𝕜) → Fin k → 𝕜` is analytic on `U`, the level set
`{x ∈ U | F x = c}` is nonempty, and `fderiv 𝕜 F x` is surjective at every `x ∈ U` with `F x = c`,
then `{x ∈ U | F x = c}` is an `(n - k)`-dimensional analytic submanifold of `𝕜ⁿ`. -/
theorem isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv
    {U : Set (Fin n → 𝕜)} {F : (Fin n → 𝕜) → Fin k → 𝕜} {c : Fin k → 𝕜}
    (hk : k ≤ n) (hU : IsOpen U) (hF : AnalyticOnNhd 𝕜 F U)
    (hne : {x ∈ U | F x = c}.Nonempty)
    (hsurj : ∀ x ∈ U, F x = c → Function.Surjective (fderiv 𝕜 F x)) :
    IsAnalyticSubmanifold (n - k) {x ∈ U | F x = c} := by
  set d := n - k
  have hdk : d ≤ n := Nat.sub_le n k
  have hk_eq : n - d = k := by omega
  refine ⟨hne, hdk, fun x₀ hx₀ ↦ ?_⟩
  rcases hx₀ with ⟨hx₀U, hFx₀⟩
  let L : (Fin n → 𝕜) →L[𝕜] Fin k → 𝕜 := fderiv 𝕜 F x₀
  have hL_surj : Function.Surjective L.toLinearMap := hsurj x₀ hx₀U hFx₀
  let K : Submodule 𝕜 (Fin n → 𝕜) := LinearMap.ker L.toLinearMap
  have hK_finrank : Module.finrank 𝕜 K = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [LinearMap.range_eq_top.2 hL_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    dsimp [K, d]
    omega
  set ι : (Fin d → 𝕜) →L[𝕜] Fin n → 𝕜 := firstCoords 𝕜 d n
  have hιinj : Function.Injective ι := fun u v huv ↦ by
    simpa [ι, firstCoords_firstCoords_of_le hdk] using congrArg (firstCoords 𝕜 n d) huv
  let Rι : Submodule 𝕜 (Fin n → 𝕜) := LinearMap.range ι.toLinearMap
  have hRι_finrank : Module.finrank 𝕜 Rι = d := by
    simpa [Rι] using LinearMap.finrank_range_of_inj hιinj
  let α : K ≃ₗ[𝕜] Rι := LinearEquiv.ofFinrankEq K Rι (hK_finrank.trans hRι_finrank.symm)
  obtain ⟨B₀, hB₀⟩ := Submodule.exists_linearEquiv_restrict_eq α
  let π : (Fin n → 𝕜) →L[𝕜] Fin d → 𝕜 :=
    (firstCoords 𝕜 n d).comp B₀.toLinearMap.toContinuousLinearMap
  let C_eq : (Fin k → 𝕜) ≃L[𝕜] Fin (n - d) → 𝕜 :=
    ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ ↦ 𝕜) (finCongr hk_eq.symm)
  let S_eq : ((Fin d → 𝕜) × (Fin (n - d) → 𝕜)) ≃L[𝕜] Fin n → 𝕜 :=
    (splitAt (𝕜 := 𝕜) (M := 𝕜) hdk).symm
  let Φ : (Fin n → 𝕜) → Fin n → 𝕜 :=
    fun x ↦ S_eq (π (x - x₀), C_eq (F x - c))
  have hΦ_an : AnalyticAt 𝕜 Φ x₀ := by
    have h1 : AnalyticAt 𝕜 (fun x ↦ π (x - x₀)) x₀ :=
      (π.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    have h2 : AnalyticAt 𝕜 (fun x ↦ C_eq (F x - c)) x₀ :=
      (C_eq.analyticAt _).comp ((hF x₀ hx₀U).sub analyticAt_const)
    exact (S_eq.analyticAt _).comp (h1.prod h2)
  let DΦ : (Fin n → 𝕜) →L[𝕜] Fin n → 𝕜 :=
    (S_eq : ((Fin d → 𝕜) × (Fin (n - d) → 𝕜)) →L[𝕜] Fin n → 𝕜).comp
      (π.prod ((C_eq : (Fin k → 𝕜) →L[𝕜] Fin (n - d) → 𝕜).comp L))
  have hΦ_fderiv : HasFDerivAt Φ DΦ x₀ := by
    have h1 : HasFDerivAt (fun x ↦ π (x - x₀)) π x₀ := by
      simpa using π.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)
    have h2 : HasFDerivAt (fun x ↦ C_eq (F x - c))
        ((C_eq : (Fin k → 𝕜) →L[𝕜] Fin (n - d) → 𝕜).comp L) x₀ :=
      C_eq.hasFDerivAt.comp x₀ ((hF x₀ hx₀U).differentiableAt.hasFDerivAt.sub_const c)
    exact S_eq.hasFDerivAt.comp x₀ (h1.prodMk h2)
  have hDΦ_inj : Function.Injective DΦ.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : S_eq (π v, C_eq (L v)) = 0 := hv
    have hv_pair : (π v, C_eq (L v)) = 0 := S_eq.map_eq_zero_iff.1 hv'
    have hπv : π v = 0 := (Prod.mk_eq_zero.1 hv_pair).1
    have hLv : L v = 0 := C_eq.map_eq_zero_iff.1 (Prod.mk_eq_zero.1 hv_pair).2
    have hvK : v ∈ K := hLv
    obtain ⟨u, hu⟩ : (α ⟨v, hvK⟩ : Fin n → 𝕜) ∈ Rι := (α ⟨v, hvK⟩).property
    have hBu : B₀ v = ι u := (hB₀ ⟨v, hvK⟩).symm.trans hu.symm
    have hu0 : u = 0 := by
      have : firstCoords 𝕜 n d (B₀ v) = 0 := hπv
      rwa [hBu, firstCoords_firstCoords_of_le hdk] at this
    have hα0 : α ⟨v, hvK⟩ = 0 := Subtype.ext (by rw [← hu, hu0, map_zero]; rfl)
    exact congrArg Subtype.val (α.map_eq_zero_iff.1 hα0)
  let A : (Fin n → 𝕜) ≃L[𝕜] Fin n → 𝕜 :=
    (LinearEquiv.ofBijective DΦ.toLinearMap
      ⟨hDΦ_inj, LinearMap.surjective_of_injective hDΦ_inj⟩).toContinuousLinearEquiv
  have hAd : fderiv 𝕜 Φ x₀ = (A : (Fin n → 𝕜) →L[𝕜] Fin n → 𝕜) :=
    hΦ_fderiv.fderiv.trans (by ext; rfl)
  obtain ⟨e, he_coe, hx₀e, heU, he_an, he_symm_an⟩ :=
    hΦ_an.exists_openPartialHomeomorph (L := A) hAd (hU.mem_nhds hx₀U)
  refine ⟨e, hx₀e, ⟨he_coe.symm ▸ he_an, he_symm_an, fun y hy ↦ ?_⟩⟩
  rw [he_coe, mem_ofPred_eq, ← splitAt_snd_eq_zero_iff (𝕜 := 𝕜) hdk]
  simp only [Φ, S_eq, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.map_eq_zero_iff,
    sub_eq_zero, mem_ofPred_eq]
  exact ⟨fun hyF ↦ ⟨heU hy, hyF⟩, fun hyS ↦ hyS.2⟩

/-- **Kernel formula on regular level sets.** At every point `x` of a regular analytic level set
`S = {y ∈ U | F y = c}` where `fderiv 𝕜 F` is surjective along `S`, the intrinsic tangent space
`submanifoldTangentSpace 𝕜 (n - k) S x` equals `LinearMap.ker (fderiv 𝕜 F x).toLinearMap`. -/
theorem submanifoldTangentSpace_setOf_eq_of_surjective_fderiv
    {U : Set (Fin n → 𝕜)} {F : (Fin n → 𝕜) → Fin k → 𝕜} {c : Fin k → 𝕜} {x : Fin n → 𝕜}
    (hk : k ≤ n) (hU : IsOpen U) (hF : AnalyticOnNhd 𝕜 F U)
    (hsurj : ∀ y ∈ U, F y = c → Function.Surjective (fderiv 𝕜 F y))
    (hxU : x ∈ U) (hFx : F x = c) :
    submanifoldTangentSpace 𝕜 (n - k) {y ∈ U | F y = c} x =
      LinearMap.ker (fderiv 𝕜 F x).toLinearMap := by
  have hx : x ∈ {y ∈ U | F y = c} := ⟨hxU, hFx⟩
  have hS : IsAnalyticSubmanifold (n - k) {y ∈ U | F y = c} :=
    isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv hk hU hF ⟨x, hx⟩ hsurj
  obtain ⟨e, hxe, he⟩ := hS.exists_isAnalyticChart x hx
  set d := n - k
  set u₀ := firstCoords 𝕜 n d (e x)
  set φ : (Fin d → 𝕜) → Fin n → 𝕜 := fun u ↦ e.symm (firstCoords 𝕜 d n u)
  have hle : submanifoldTangentSpace 𝕜 d {y ∈ U | F y = c} x ≤
      LinearMap.ker (fderiv 𝕜 F x).toLinearMap := by
    rw [he.submanifoldTangentSpace_eq_range hxe hx]
    rintro _ ⟨w, rfl⟩
    have hconst : (F ∘ φ) =ᶠ[𝓝 u₀] fun _ ↦ c := by
      filter_upwards [he.eventually_symm_firstCoords_mem hxe hx] with u hu
      exact hu.2.2
    have hφx : φ u₀ = x := he.symm_firstCoords_firstCoords_apply hxe hx
    have hd_φ : DifferentiableAt 𝕜 φ u₀ :=
      (he.analyticAt_symm_firstCoords hxe hx).differentiableAt
    have hd_F : DifferentiableAt 𝕜 F (φ u₀) :=
      hφx ▸ (hF x hxU).differentiableAt
    have hchain : (fderiv 𝕜 F x).comp (fderiv 𝕜 φ u₀) = 0 := by
      rw [← hφx, ← fderiv_comp u₀ hd_F hd_φ, hconst.fderiv_eq]
      exact fderiv_const_apply c
    have hw0 : ((fderiv 𝕜 F x).comp (fderiv 𝕜 φ u₀)) w = 0 := by rw [hchain]; rfl
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply] using hw0
  have hdim_ker : Module.finrank 𝕜 (LinearMap.ker (fderiv 𝕜 F x).toLinearMap) = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv 𝕜 F x).toLinearMap
    rw [LinearMap.range_eq_top.2 (hsurj x hxU hFx), finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    dsimp [d]
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((hS.finrank_submanifoldTangentSpace hx).trans hdim_ker.symm)

private lemma exists_local_transverse_inter
    {d₁ d₂ : ℕ} {S₁ S₂ : Set (Fin n → 𝕜)}
    (hS₁ : IsAnalyticSubmanifold d₁ S₁) (hS₂ : IsAnalyticSubmanifold d₂ S₂)
    (hne : (S₁ ∩ S₂).Nonempty)
    (htrans : ∀ x ∈ S₁ ∩ S₂,
      submanifoldTangentSpace 𝕜 d₁ S₁ x ⊔ submanifoldTangentSpace 𝕜 d₂ S₂ x = ⊤) :
    ∀ x₀ ∈ S₁ ∩ S₂, ∃ U, IsOpen U ∧ x₀ ∈ U ∧
      IsAnalyticSubmanifold (d₁ + d₂ - n) ((S₁ ∩ S₂) ∩ U) ∧
      submanifoldTangentSpace 𝕜 (d₁ + d₂ - n) ((S₁ ∩ S₂) ∩ U) x₀ =
        submanifoldTangentSpace 𝕜 d₁ S₁ x₀ ⊓ submanifoldTangentSpace 𝕜 d₂ S₂ x₀ := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hdim_sum : n ≤ d₁ + d₂ :=
    hS₁.le_add_of_sup_tangentSpace_eq_top hS₂ hz₀ (htrans z₀ hz₀)
  set k := (n - d₁) + (n - d₂)
  have hd₁ : d₁ ≤ n := hS₁.le
  have hd₂ : d₂ ≤ n := hS₂.le
  have hk_le : k ≤ n := by omega
  have hnk : n - k = d₁ + d₂ - n := by omega
  intro x₀ hx₀
  obtain ⟨e₁, hxe₁, he₁⟩ := hS₁.exists_isAnalyticChart x₀ hx₀.1
  obtain ⟨e₂, hxe₂, he₂⟩ := hS₂.exists_isAnalyticChart x₀ hx₀.2
  let U := e₁.source ∩ e₂.source
  have hU : IsOpen U := e₁.open_source.inter e₂.open_source
  have hx₀U : x₀ ∈ U := ⟨hxe₁, hxe₂⟩
  let ρ₁ : (Fin n → 𝕜) →L[𝕜] Fin (n - d₁) → 𝕜 :=
    (ContinuousLinearMap.snd 𝕜 (Fin d₁ → 𝕜) (Fin (n - d₁) → 𝕜)).comp
      ((splitAt (𝕜 := 𝕜) (M := 𝕜) hd₁) : (Fin n → 𝕜) →L[𝕜] _)
  let ρ₂ : (Fin n → 𝕜) →L[𝕜] Fin (n - d₂) → 𝕜 :=
    (ContinuousLinearMap.snd 𝕜 (Fin d₂ → 𝕜) (Fin (n - d₂) → 𝕜)).comp
      ((splitAt (𝕜 := 𝕜) (M := 𝕜) hd₂) : (Fin n → 𝕜) →L[𝕜] _)
  let J : ((Fin (n - d₁) → 𝕜) × (Fin (n - d₂) → 𝕜)) ≃L[𝕜] Fin k → 𝕜 :=
    (splitCoords (𝕜 := 𝕜) (M := 𝕜) (n - d₁) (n - d₂)).symm
  let F : (Fin n → 𝕜) → Fin k → 𝕜 := fun y ↦ J (ρ₁ (e₁ y), ρ₂ (e₂ y))
  have hF_an : AnalyticOnNhd 𝕜 F U := by
    intro y hy
    have h1 : AnalyticAt 𝕜 (fun z ↦ ρ₁ (e₁ z)) y :=
      (ρ₁.analyticAt _).comp (he₁.analyticOnNhd y hy.1)
    have h2 : AnalyticAt 𝕜 (fun z ↦ ρ₂ (e₂ z)) y :=
      (ρ₂.analyticAt _).comp (he₂.analyticOnNhd y hy.2)
    exact (J.analyticAt _).comp (h1.prod h2)
  have hρ₁_zero (w : Fin n → 𝕜) : ρ₁ w = 0 ↔ ∀ i : Fin n, d₁ ≤ i.val → w i = 0 :=
    splitAt_snd_eq_zero_iff (𝕜 := 𝕜) hd₁ w
  have hρ₂_zero (w : Fin n → 𝕜) : ρ₂ w = 0 ↔ ∀ i : Fin n, d₂ ≤ i.val → w i = 0 :=
    splitAt_snd_eq_zero_iff (𝕜 := 𝕜) hd₂ w
  have hset : {y ∈ U | F y = 0} = (S₁ ∩ S₂) ∩ U := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, F, J.map_eq_zero_iff, Prod.mk_eq_zero,
      hρ₁_zero, hρ₂_zero]
    exact ⟨fun ⟨hyU, h1, h2⟩ ↦ ⟨⟨(he₁.mem_iff hyU.1).2 h1, (he₂.mem_iff hyU.2).2 h2⟩, hyU⟩,
      fun ⟨⟨hy1, hy2⟩, hyU⟩ ↦ ⟨hyU, (he₁.mem_iff hyU.1).1 hy1, (he₂.mem_iff hyU.2).1 hy2⟩⟩
  have hker_eq : ∀ y ∈ U, y ∈ S₁ ∩ S₂ →
      LinearMap.ker (fderiv 𝕜 F y).toLinearMap =
        submanifoldTangentSpace 𝕜 d₁ S₁ y ⊓ submanifoldTangentSpace 𝕜 d₂ S₂ y := by
    intro y hyU hyS
    have hd1 : HasFDerivAt (fun z ↦ ρ₁ (e₁ z)) (ρ₁.comp (fderiv 𝕜 e₁ y)) y :=
      ρ₁.hasFDerivAt.comp y (he₁.analyticOnNhd y hyU.1).differentiableAt.hasFDerivAt
    have hd2 : HasFDerivAt (fun z ↦ ρ₂ (e₂ z)) (ρ₂.comp (fderiv 𝕜 e₂ y)) y :=
      ρ₂.hasFDerivAt.comp y (he₂.analyticOnNhd y hyU.2).differentiableAt.hasFDerivAt
    have hdF : HasFDerivAt F
        ((J : _ →L[𝕜] Fin k → 𝕜).comp ((ρ₁.comp (fderiv 𝕜 e₁ y)).prod (ρ₂.comp (fderiv 𝕜 e₂ y))))
        y :=
      J.hasFDerivAt.comp y (hd1.prodMk hd2)
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_inf,
      he₁.mem_submanifoldTangentSpace_iff hyU.1 hyS.1,
      he₂.mem_submanifoldTangentSpace_iff hyU.2 hyS.2]
    simp only [ContinuousLinearMap.coe_coe, hdF.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, J.map_eq_zero_iff,
      Prod.mk_eq_zero, hρ₁_zero, hρ₂_zero]
  have hsurj : ∀ y ∈ U, F y = 0 → Function.Surjective (fderiv 𝕜 F y) := by
    intro y hyU hFy
    have hyS : y ∈ S₁ ∩ S₂ := ((Set.ext_iff.1 hset y).1 ⟨hyU, hFy⟩).1
    have hker := hker_eq y hyU hyS
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (submanifoldTangentSpace 𝕜 d₁ S₁ y) (submanifoldTangentSpace 𝕜 d₂ S₂ y)
    rw [htrans y hyS, finrank_top, Module.finrank_fin_fun,
      hS₁.finrank_submanifoldTangentSpace hyS.1, hS₂.finrank_submanifoldTangentSpace hyS.2] at hsup
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv 𝕜 F y).toLinearMap
    rw [hker, Module.finrank_fin_fun] at hrn
    have hrange_dim : Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 F y).toLinearMap) = k := by
      omega
    have htop : LinearMap.range (fderiv 𝕜 F y).toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrange_dim.trans (Module.finrank_fin_fun 𝕜).symm)
    exact LinearMap.range_eq_top.1 htop
  have hx₀F : x₀ ∈ {y ∈ U | F y = 0} := hset.symm ▸ ⟨hx₀, hx₀U⟩
  have hsubm_U : IsAnalyticSubmanifold (d₁ + d₂ - n) ((S₁ ∩ S₂) ∩ U) := by
    rw [← hnk, ← hset]
    exact isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv hk_le hU hF_an ⟨x₀, hx₀F⟩ hsurj
  have htan_U : submanifoldTangentSpace 𝕜 (d₁ + d₂ - n) ((S₁ ∩ S₂) ∩ U) x₀ =
      submanifoldTangentSpace 𝕜 d₁ S₁ x₀ ⊓ submanifoldTangentSpace 𝕜 d₂ S₂ x₀ := by
    rw [← hnk, ← hset,
      submanifoldTangentSpace_setOf_eq_of_surjective_fderiv hk_le hU hF_an hsurj hx₀F.1 hx₀F.2,
      hker_eq x₀ hx₀U hx₀]
  exact ⟨U, hU, hx₀U, hsubm_U, htan_U⟩

/-- **Transverse intersection theorem for analytic submanifolds.** Over a complete nontrivially
normed field `𝕜`, if `S₁, S₂ ⊆ 𝕜ⁿ` are analytic submanifolds of dimensions `d₁` and `d₂` whose
intersection `S₁ ∩ S₂` is nonempty and transverse (`T_x S₁ ⊔ T_x S₂ = ⊤`) at every `x ∈ S₁ ∩ S₂`,
then `S₁ ∩ S₂` is a `(d₁ + d₂ - n)`-dimensional analytic submanifold of `𝕜ⁿ`. -/
theorem IsAnalyticSubmanifold.inter_of_sup_tangentSpace_eq_top
    {d₁ d₂ : ℕ} {S₁ S₂ : Set (Fin n → 𝕜)}
    (hS₁ : IsAnalyticSubmanifold d₁ S₁) (hS₂ : IsAnalyticSubmanifold d₂ S₂)
    (hne : (S₁ ∩ S₂).Nonempty)
    (htrans : ∀ x ∈ S₁ ∩ S₂,
      submanifoldTangentSpace 𝕜 d₁ S₁ x ⊔ submanifoldTangentSpace 𝕜 d₂ S₂ x = ⊤) :
    IsAnalyticSubmanifold (d₁ + d₂ - n) (S₁ ∩ S₂) :=
  isAnalyticSubmanifold_of_locally_isAnalyticSubmanifold hne fun x hx ↦
    let ⟨U, hU, hxU, hSU, _⟩ := exists_local_transverse_inter hS₁ hS₂ hne htrans x hx
    ⟨U, hU, hxU, hSU⟩

/-- **Tangent space of a transverse intersection.** Under the hypotheses of
`TauCeti.IsAnalyticSubmanifold.inter_of_sup_tangentSpace_eq_top`, at every `x ∈ S₁ ∩ S₂` the
intrinsic tangent space of `S₁ ∩ S₂` equals the intersection of the intrinsic tangent spaces of
`S₁` and `S₂`. -/
theorem IsAnalyticSubmanifold.submanifoldTangentSpace_inter_of_sup_eq_top
    {d₁ d₂ : ℕ} {S₁ S₂ : Set (Fin n → 𝕜)}
    (hS₁ : IsAnalyticSubmanifold d₁ S₁) (hS₂ : IsAnalyticSubmanifold d₂ S₂)
    (htrans : ∀ y ∈ S₁ ∩ S₂,
      submanifoldTangentSpace 𝕜 d₁ S₁ y ⊔ submanifoldTangentSpace 𝕜 d₂ S₂ y = ⊤)
    {x : Fin n → 𝕜} (hx : x ∈ S₁ ∩ S₂) :
    submanifoldTangentSpace 𝕜 (d₁ + d₂ - n) (S₁ ∩ S₂) x =
      submanifoldTangentSpace 𝕜 d₁ S₁ x ⊓ submanifoldTangentSpace 𝕜 d₂ S₂ x := by
  obtain ⟨U, hU, hxU, _, htan_U⟩ :=
    exists_local_transverse_inter hS₁ hS₂ ⟨x, hx⟩ htrans x hx
  have hev : (S₁ ∩ S₂) =ᶠ[𝓝 x] ((S₁ ∩ S₂) ∩ U) := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hU.mem_nhds hxU] with y hyU
    simp [hyU]
  rw [submanifoldTangentSpace_congr_of_eventuallyEq hev, htan_U]

end SubmersionAndTransversality

/-! ### Concrete transverse and non-transverse separation witnesses in `ℝ³` and `ℝ²` -/

section Witnesses

private lemma coordPlane_levelSet {n : ℕ} (j : Fin n) :
    IsAnalyticSubmanifold (n - 1) {x : Fin n → ℝ | x j = 0} ∧
      ∀ x : Fin n → ℝ, x j = 0 →
        submanifoldTangentSpace ℝ (n - 1) {y : Fin n → ℝ | y j = 0} x =
          LinearMap.ker
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).toLinearMap := by
  let F : (Fin n → ℝ) →L[ℝ] Fin 1 → ℝ :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj j
  have hn : 1 ≤ n := by have := j.isLt; omega
  have hset : {x : Fin n → ℝ | x j = 0} = {x ∈ univ | F x = 0} := by ext x; simp [F, funext_iff]
  have hsurj : ∀ x ∈ (univ : Set (Fin n → ℝ)), F x = 0 →
      Function.Surjective (fderiv ℝ F x) := by
    intro x _ _ y
    rw [F.fderiv]
    refine ⟨Pi.single j (y 0), ?_⟩
    ext k; fin_cases k; simp [F]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [hset]
    exact isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv hn isOpen_univ
      (F.analyticOnNhd univ) ⟨0, trivial, by simp⟩ hsurj
  · have hFx : F x = 0 := by ext; simpa [F] using hx
    rw [hset, submanifoldTangentSpace_setOf_eq_of_surjective_fderiv hn isOpen_univ
      (F.analyticOnNhd univ) hsurj trivial hFx, F.fderiv]
    ext v
    simp [LinearMap.mem_ker, F, funext_iff]

/-- In `Fin 3 → ℝ`, the two coordinate planes `{x | x 2 = 0}` and `{x | x 1 = 0}` are
`2`-dimensional analytic submanifolds meeting transversely along the `1`-dimensional coordinate
line `{x | x 1 = 0 ∧ x 2 = 0}`. -/
theorem exists_transverse_coordPlanes_finThree_real :
    ∃ S₁ S₂ : Set (Fin 3 → ℝ),
      S₁ = {x | x 2 = 0} ∧ S₂ = {x | x 1 = 0} ∧
      IsAnalyticSubmanifold 2 S₁ ∧ IsAnalyticSubmanifold 2 S₂ ∧
      (S₁ ∩ S₂).Nonempty ∧
      (∀ x ∈ S₁ ∩ S₂, submanifoldTangentSpace ℝ 2 S₁ x ⊔ submanifoldTangentSpace ℝ 2 S₂ x = ⊤) ∧
      IsAnalyticSubmanifold 1 (S₁ ∩ S₂) ∧
      S₁ ∩ S₂ = {x : Fin 3 → ℝ | x 1 = 0 ∧ x 2 = 0} := by
  obtain ⟨hS₁, hk₁⟩ := coordPlane_levelSet (2 : Fin 3)
  obtain ⟨hS₂, hk₂⟩ := coordPlane_levelSet (1 : Fin 3)
  let S₁ : Set (Fin 3 → ℝ) := {x | x 2 = 0}
  let S₂ : Set (Fin 3 → ℝ) := {x | x 1 = 0}
  have hne : (S₁ ∩ S₂).Nonempty := ⟨0, by simp [S₁, S₂]⟩
  have htrans : ∀ x ∈ S₁ ∩ S₂,
      submanifoldTangentSpace ℝ 2 S₁ x ⊔ submanifoldTangentSpace ℝ 2 S₂ x = ⊤ := by
    intro x hx
    rw [hk₁ x hx.1, hk₂ x hx.2, eq_top_iff]
    intro v _
    have hv : v = ![v 0, v 1, 0] + ![0, 0, v 2] := by ext i; fin_cases i <;> simp
    rw [hv]
    exact Submodule.add_mem_sup (by simp [LinearMap.mem_ker]) (by simp [LinearMap.mem_ker])
  refine ⟨S₁, S₂, rfl, rfl, hS₁, hS₂, hne, htrans,
    hS₁.inter_of_sup_tangentSpace_eq_top hS₂ hne htrans, by ext x; simp [S₁, S₂, and_comm]⟩

/-- In `Fin 2 → ℝ`, the parabola `{x | x 1 = (x 0) ^ 2}` and the horizontal axis `{x | x 1 = 0}`
are `1`-dimensional analytic submanifolds meeting at `0` with coinciding tangent spaces
`T_0 P = T_0 L = {v | v 1 = 0} ≠ ⊤` (non-transverse tangency). -/
theorem exists_nontransverse_parabola_axis_finTwo_real :
    ∃ P L : Set (Fin 2 → ℝ),
      P = {x | x 1 = (x 0) ^ 2} ∧ L = {x | x 1 = 0} ∧
      IsAnalyticSubmanifold 1 P ∧ IsAnalyticSubmanifold 1 L ∧
      (0 : Fin 2 → ℝ) ∈ P ∩ L ∧
      submanifoldTangentSpace ℝ 1 P 0 = submanifoldTangentSpace ℝ 1 L 0 ∧
      (∀ v : Fin 2 → ℝ, v ∈ submanifoldTangentSpace ℝ 1 P 0 ↔ v 1 = 0) ∧
      submanifoldTangentSpace ℝ 1 P 0 ⊔ submanifoldTangentSpace ℝ 1 L 0 ≠ ⊤ := by
  obtain ⟨hL, hkL₀⟩ := coordPlane_levelSet (1 : Fin 2)
  let P : Set (Fin 2 → ℝ) := {x | x 1 = (x 0) ^ 2}
  let L : Set (Fin 2 → ℝ) := {x | x 1 = 0}
  let G₁ : (Fin 2 → ℝ) → Fin 1 → ℝ := fun x _ ↦ x 1 - (x 0) ^ 2
  have hG₁_an : AnalyticOnNhd ℝ G₁ univ := by
    intro x _
    refine analyticAt_pi_iff.2 fun _ ↦ ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt x).sub
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt x).pow 2)
  have hG₁_fderiv : ∀ x : Fin 2 → ℝ, HasFDerivAt G₁
      (ContinuousLinearMap.pi fun _ ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
          (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
    intro x
    refine hasFDerivAt_pi.2 fun _ ↦ ?_
    have p0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := x)
    have p1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := x)
    have hpow : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2)
        ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
      have hlin : (2 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 x) ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 =
          (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 := by
        ext v; simp [two_smul, two_mul]
      exact hlin ▸ p0.pow 2
    exact p1.sub hpow
  have hG₁_surj : ∀ x ∈ (univ : Set (Fin 2 → ℝ)), G₁ x = 0 →
      Function.Surjective (fderiv ℝ G₁ x) := by
    intro x _ _ y
    rw [(hG₁_fderiv x).fderiv]
    refine ⟨![0, y 0], ?_⟩
    ext i; fin_cases i; simp
  have hP_set : P = {x ∈ univ | G₁ x = 0} := by ext x; simp [P, G₁, funext_iff, sub_eq_zero]
  have hP : IsAnalyticSubmanifold 1 P := by
    rw [hP_set]
    exact isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv (by decide) isOpen_univ
      hG₁_an ⟨0, trivial, by ext; simp [G₁]⟩ hG₁_surj
  have h0_mem : (0 : Fin 2 → ℝ) ∈ P ∩ L := by simp [P, L]
  have hkP : submanifoldTangentSpace ℝ 1 P 0 =
      LinearMap.ker (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).toLinearMap := by
    have hG₁0 : G₁ 0 = 0 := by ext; simp [G₁]
    rw [hP_set, submanifoldTangentSpace_setOf_eq_of_surjective_fderiv (by decide) isOpen_univ
      hG₁_an hG₁_surj trivial hG₁0, (hG₁_fderiv 0).fderiv]
    ext v
    simp [LinearMap.mem_ker, funext_iff]
  have hkL : submanifoldTangentSpace ℝ 1 L 0 =
      LinearMap.ker (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).toLinearMap :=
    hkL₀ 0 rfl
  refine ⟨P, L, rfl, rfl, hP, hL, h0_mem, hkP.trans hkL.symm,
    fun v ↦ by rw [hkP]; simp [LinearMap.mem_ker], ?_⟩
  · rw [hkP, hkL, sup_idem]
    intro htop
    have hmem : (![0, 1] : Fin 2 → ℝ) ∈
        LinearMap.ker (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).toLinearMap :=
      htop.symm ▸ Submodule.mem_top
    simp [LinearMap.mem_ker] at hmem

end Witnesses

end TauCeti
