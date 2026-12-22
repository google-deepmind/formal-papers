module

public import PaperLib.Analysis.GraphCStarAlgebra.Basic
public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.Action.Basic

import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Cuntz–Krieger $E$-Families, Universal Graph $C^*$-Algebras, Diagonal, and Gauge Actions

Develops Cuntz–Krieger $E$-families, path elements and Cuntz–Krieger contraction, the universal
graph $C^*$-algebra $C^*(E)$, the boundary-path representation on $\ell^2(\partial E^*)$, the
commutative diagonal subalgebra $\mathcal{D}(E)$, and weighted circle gauge actions $\gamma^{E,f}$.

## Main declarations

- `DirectedGraph.IsCuntzKriegerFamily`, `DirectedGraph.isCuntzKriegerFamily_iff_inFinset`,
  `DirectedGraph.isCuntzKriegerFamily_zero`, `DirectedGraph.IsCuntzKriegerFamily.map`,
  `DirectedGraph.IsCuntzKriegerFamily.of_injective`: Cuntz–Krieger $E$-families.
- `DirectedGraph.ckPath`, `DirectedGraph.IsCuntzKriegerFamily.p_range_mul_s`,
  `DirectedGraph.IsCuntzKriegerFamily.rangeProj_mul_rangeProj_of_ne`,
  `DirectedGraph.IsCuntzKriegerFamily.star_s_mul_s_of_ne`,
  `DirectedGraph.IsCuntzKriegerFamily.ckPath_append`,
  `DirectedGraph.IsCuntzKriegerFamily.star_ckPath_mul_ckPath_self`,
  `DirectedGraph.IsCuntzKriegerFamily.star_ckPath_mul_ckPath_append`,
  `DirectedGraph.IsCuntzKriegerFamily.star_ckPath_append_mul_ckPath`,
  `DirectedGraph.IsCuntzKriegerFamily.star_ckPath_mul_ckPath_eq_zero_of_not_isPrefix`,
  `DirectedGraph.IsCuntzKriegerFamily.adjoin_p_s_eq_span`,
  `DirectedGraph.IsCuntzKriegerFamily.commute_ckPath_mul_star`: path elements and contraction.
- `DirectedGraph.CStarAlgebra`, `DirectedGraph.p`, `DirectedGraph.s`, `DirectedGraph.pathElem`,
  `DirectedGraph.isCuntzKriegerFamily_p_s`, `DirectedGraph.liftCK`,
  `DirectedGraph.cstarAlgebra_hom_ext`, `DirectedGraph.coreSpan`,
  `DirectedGraph.dense_coreSpan`, `DirectedGraph.norm_p_le_one`, `DirectedGraph.norm_s_le_one`:
  universal graph $C^*$-algebra $C^*(E)$.
- `DirectedGraph.boundaryProj`, `DirectedGraph.boundaryShift`,
  `DirectedGraph.isCuntzKriegerFamily_boundary`, `DirectedGraph.boundaryProj_ne_zero`,
  `DirectedGraph.p_ne_zero`, `DirectedGraph.norm_p_eq_one`, `DirectedGraph.pathElem_ne_zero`,
  `DirectedGraph.s_ne_zero`: boundary-path representation and nonvanishing.
- `DirectedGraph.diagonal`, `DirectedGraph.coe_diagonal_eq_closure_span`,
  `DirectedGraph.mul_comm_of_mem_diagonal`, `DirectedGraph.weightedGaugeAction`,
  `DirectedGraph.gaugeAction`, `DirectedGraph.weightedGaugeAction_zero`: diagonal and gauge.

## References

* Kevin Aguyar Brix, Pete Gautam, *On strong shift equivalence for row-finite graphs and
  C*-algebras*, arXiv:2212.05481 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace

namespace DirectedGraph

universe u w w'

/-! ### 1. Cuntz–Krieger $E$-Families -/

section CuntzKriegerFamily

/-- A Cuntz–Krieger $E$-family `(P, S)` in a complex $C^*$-algebra `B`: mutually orthogonal
$*$-projections `P v` and partial isometries `S e` with `star (S e) * S e = P (E.source e)` and
`P v = ∑ᶠ e ∈ E.inEdges v, S e * star (S e)` at every non-source vertex `v`. -/
def IsCuntzKriegerFamily (E : DirectedGraph.{u}) {B : Type w} [NonUnitalCStarAlgebra B]
    (P : E.Vertex → B) (S : E.Edge → B) : Prop :=
  (∀ v : E.Vertex, IsStarProjection (P v)) ∧ (∀ ⦃v w : E.Vertex⦄, v ≠ w → P v * P w = 0) ∧
    (∀ e : E.Edge, star (S e) * S e = P (E.source e)) ∧
    (∀ v : E.Vertex, ¬ E.IsSource v → P v = ∑ᶠ e ∈ E.inEdges v, S e * star (S e))

/-- Definitional characterization of `DirectedGraph.IsCuntzKriegerFamily`. -/
theorem isCuntzKriegerFamily_def {E : DirectedGraph.{u}} {B : Type w} [NonUnitalCStarAlgebra B]
    {P : E.Vertex → B} {S : E.Edge → B} :
    E.IsCuntzKriegerFamily P S ↔
      (∀ v : E.Vertex, IsStarProjection (P v)) ∧ (∀ ⦃v w : E.Vertex⦄, v ≠ w → P v * P w = 0) ∧
        (∀ e : E.Edge, star (S e) * S e = P (E.source e)) ∧
        (∀ v : E.Vertex, ¬ E.IsSource v → P v = ∑ᶠ e ∈ E.inEdges v, S e * star (S e)) :=
  Iff.rfl

/-- Row-finite `Finset.sum` characterization of `DirectedGraph.IsCuntzKriegerFamily`. -/
theorem isCuntzKriegerFamily_iff_inFinset {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {B : Type w} [NonUnitalCStarAlgebra B] {P : E.Vertex → B} {S : E.Edge → B} :
    E.IsCuntzKriegerFamily P S ↔
      (∀ v : E.Vertex, IsStarProjection (P v)) ∧ (∀ ⦃v w : E.Vertex⦄, v ≠ w → P v * P w = 0) ∧
        (∀ e : E.Edge, star (S e) * S e = P (E.source e)) ∧
        (∀ v : E.Vertex, ¬ E.IsSource v → P v = ∑ e ∈ E.inFinset hE v, S e * star (S e)) := by
  simp only [isCuntzKriegerFamily_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun v ↦ forall_congr' fun _ ↦ ?_
  rw [inEdges_def, finsum_mem_eq_finite_toFinset_sum (fun e ↦ S e * star (S e)) (hE v),
    inFinset_def]

/-- The zero family `(0, 0)` is a Cuntz–Krieger $E$-family in any $C^*$-algebra `B`. -/
theorem isCuntzKriegerFamily_zero (E : DirectedGraph.{u}) (B : Type w) [NonUnitalCStarAlgebra B] :
    E.IsCuntzKriegerFamily (0 : E.Vertex → B) (0 : E.Edge → B) :=
  ⟨fun _ ↦ IsStarProjection.zero B, fun _ _ _ ↦ zero_mul 0, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

namespace IsCuntzKriegerFamily

variable {E : DirectedGraph.{u}} {B : Type w} [NonUnitalCStarAlgebra B]
  {P : E.Vertex → B} {S : E.Edge → B}

theorem isStarProjection_p (hCK : E.IsCuntzKriegerFamily P S) (v : E.Vertex) :
    IsStarProjection (P v) := hCK.1 v
theorem p_mul_p_of_ne (hCK : E.IsCuntzKriegerFamily P S) {v w : E.Vertex} (hvw : v ≠ w) :
    P v * P w = 0 := hCK.2.1 hvw
theorem star_s_mul_s (hCK : E.IsCuntzKriegerFamily P S) (e : E.Edge) :
    star (S e) * S e = P (E.source e) := hCK.2.2.1 e
theorem p_eq_finsum_s_mul_star_s (hCK : E.IsCuntzKriegerFamily P S) {v : E.Vertex}
    (hv : ¬ E.IsSource v) : P v = ∑ᶠ e ∈ E.inEdges v, S e * star (S e) := hCK.2.2.2 v hv
theorem p_eq_sum_inFinset (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    {v : E.Vertex} (hv : ¬ E.IsSource v) : P v = ∑ e ∈ E.inFinset hE v, S e * star (S e) :=
  ((isCuntzKriegerFamily_iff_inFinset hE).mp hCK).2.2.2 v hv

/-- Pushforward of a Cuntz–Krieger $E$-family along a nonunital $*$-homomorphism. -/
theorem map (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    {C : Type w'} [NonUnitalCStarAlgebra C] (φ : B →⋆ₙₐ[ℂ] C) :
    E.IsCuntzKriegerFamily (φ ∘ P) (φ ∘ S) := by
  rw [isCuntzKriegerFamily_iff_inFinset hE]
  refine ⟨fun v ↦ (hCK.isStarProjection_p v).map φ, fun v w hvw ↦ ?_, fun e ↦ ?_, fun v hv ↦ ?_⟩
  · simp only [Function.comp_apply, ← map_mul, hCK.p_mul_p_of_ne hvw, map_zero]
  · simp only [Function.comp_apply, ← map_star, ← map_mul, hCK.star_s_mul_s e]
  · simp only [Function.comp_apply, ← map_star, ← map_mul, ← map_sum, ← hCK.p_eq_sum_inFinset hE hv]

/-- An injective nonunital $*$-homomorphism reflects Cuntz–Krieger $E$-families. -/
theorem of_injective {C : Type w'} [NonUnitalCStarAlgebra C] {φ : B →⋆ₙₐ[ℂ] C}
    (hφ : Function.Injective φ) (hCK : E.IsCuntzKriegerFamily (φ ∘ P) (φ ∘ S)) :
    E.IsCuntzKriegerFamily P S := by
  refine ⟨fun v ↦ ?_, fun v w hvw ↦ hφ ?_, fun e ↦ hφ ?_, fun v hv ↦ hφ ?_⟩
  · have hp := hCK.isStarProjection_p v; rw [isStarProjection_iff] at hp ⊢
    exact ⟨hφ (by simpa [map_mul] using hp.1.eq), hφ (by simpa [map_star] using hp.2.star_eq)⟩
  · simpa [map_mul, map_zero] using hCK.p_mul_p_of_ne hvw
  · simpa [map_mul, map_star] using hCK.star_s_mul_s e
  · have hck2 := hCK.p_eq_finsum_s_mul_star_s hv; simp only [Function.comp_apply] at hck2
    let f : E.Edge → B := fun e ↦ S e * star (S e)
    have hsupp : E.inEdges v ∩ Function.support (fun e ↦ φ (S e) * star (φ (S e))) =
        E.inEdges v ∩ Function.support f := by
      ext e; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, f]
      exact and_congr_right fun _ ↦
        not_congr (by rw [← map_star, ← map_mul, ← map_zero φ, hφ.eq_iff])
    by_cases hfin : (E.inEdges v ∩ Function.support f).Finite
    · have hmap : φ (∑ᶠ e ∈ E.inEdges v, f e) = ∑ᶠ e ∈ E.inEdges v, φ (f e) :=
        (φ : B →+ C).map_finsum_mem' (s := E.inEdges v) (f := f) hfin
      have hck2' : φ (P v) = ∑ᶠ e ∈ E.inEdges v, φ (f e) := by
        simpa [f, map_mul, map_star] using hck2
      rw [← hmap] at hck2'; exact hck2'
    · have hinfC : (E.inEdges v ∩
          Function.support (fun e ↦ φ (S e) * star (φ (S e)))).Infinite := by rwa [hsupp]
      change φ (P v) = φ (∑ᶠ e ∈ E.inEdges v, f e)
      rw [finsum_mem_eq_zero_of_infinite hfin, map_zero, hck2,
        finsum_mem_eq_zero_of_infinite hinfC]

end IsCuntzKriegerFamily
end CuntzKriegerFamily

/-! ### 2. Path Elements and Cuntz–Krieger Contraction -/

section PathElements

private lemma partial_isometry_of_star_mul_self_proj {A : Type*} [NonUnitalCStarAlgebra A]
    {x p : A} (hp : IsStarProjection p) (hx : star x * x = p) : x * star x * x = x := by
  have h1 : star x * (x * star x * x) = p * p := by
    calc star x * (x * star x * x) = (star x * x) * (star x * x) := by noncomm_ring
      _ = p * p := by rw [hx]
  have h2 : star x * (x * star x) * (x * star x * x) = p * (p * p) := by
    calc star x * (x * star x) * (x * star x * x)
        = (star x * x) * (star x * x) * (star x * x) := by noncomm_ring
      _ = p * (p * p) := by rw [hx, mul_assoc]
  have h3 : star x * (x * star x) * x = p * p := by
    calc star x * (x * star x) * x = (star x * x) * (star x * x) := by noncomm_ring
      _ = p * p := by rw [hx]
  have hstar : star (x * star x * x - x) * (x * star x * x - x) = 0 := by
    rw [star_sub, star_mul, star_mul, star_star, sub_mul, mul_sub, mul_sub, h2, h3, h1, hx]
    simp [hp.isIdempotentElem.eq]
  exact sub_eq_zero.mp (star_mul_self_eq_zero.mp hstar)

private lemma span_eq_adjoin_of_mul_star {A : Type*} [NonUnitalCStarAlgebra A]
    (s₀ gens : Set A) (hs₀ : s₀ ⊆ Submodule.span ℂ gens)
    (hgens : Submodule.span ℂ gens ≤ (NonUnitalStarAlgebra.adjoin ℂ s₀).toSubmodule)
    (hmul : ∀ x ∈ gens, ∀ y ∈ gens, x * y ∈ Submodule.span ℂ gens)
    (hstar : ∀ x ∈ gens, star x ∈ Submodule.span ℂ gens) :
    (NonUnitalStarAlgebra.adjoin ℂ s₀).toSubmodule = Submodule.span ℂ gens := by
  let M : Submodule ℂ A := Submodule.span ℂ gens
  have hM_mul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := fun x hx y hy ↦ by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | mem v hv => exact hmul u hu v hv
      | zero => rw [mul_zero]; exact M.zero_mem
      | add _ _ _ _ hv₁ hv₂ => rw [mul_add]; exact M.add_mem hv₁ hv₂
      | smul c _ _ hv => rw [mul_smul_comm]; exact M.smul_mem c hv
    | zero => rw [zero_mul]; exact M.zero_mem
    | add _ _ _ _ hu₁ hu₂ => rw [add_mul]; exact M.add_mem hu₁ hu₂
    | smul c _ _ hu => rw [smul_mul_assoc]; exact M.smul_mem c hu
  have hM_star : ∀ x ∈ M, star x ∈ M := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem u hu => exact hstar u hu | zero => rw [star_zero]; exact M.zero_mem
    | add _ _ _ _ hu₁ hu₂ => rw [star_add]; exact M.add_mem hu₁ hu₂
    | smul c _ _ hu => rw [star_smul]; exact M.smul_mem (star c) hu
  exact le_antisymm (NonUnitalStarAlgebra.adjoin_le (A := A) (S :=
    { toSubmodule := M, mul_mem' := fun hx hy ↦ hM_mul _ hx _ hy,
      star_mem' := fun hx ↦ hM_star _ hx }) hs₀) hgens
private lemma inr_mul_star_nonneg {B : Type w} [NonUnitalCStarAlgebra B] (x : B) :
    let _ := CStarAlgebra.spectralOrder (Unitization ℂ B)
    (0 : Unitization ℂ B) ≤ (Unitization.inrNonUnitalStarAlgHom ℂ B) (x * star x) := by
  let _ := CStarAlgebra.spectralOrder (Unitization ℂ B)
  have _ := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
  rw [map_mul, map_star]; nth_rw 1 [← star_star ((Unitization.inrNonUnitalStarAlgHom ℂ B) x)]
  exact star_mul_self_nonneg _

private def ckRawPath {E : DirectedGraph.{u}} {B : Type w} [Mul B]
    (P : E.Vertex → B) (S : E.Edge → B) : {r s : E.Vertex} → E.RawPath r s → B
  | _, _, .vertex v => P v
  | _, _, .cons e μ => S e * ckRawPath P S μ

/-- The path element $S_\mu \in B$ associated to a finite path $\mu \in E^*$ and families `P`,
`S`, defined by $S_v = P_v$ and $S_{e\mu'} = S_e S_{\mu'}$. -/
def ckPath (E : DirectedGraph.{u}) {B : Type w} [NonUnitalCStarAlgebra B]
    (P : E.Vertex → B) (S : E.Edge → B) (μ : E.Path) : B :=
  ckRawPath P S μ.raw

@[simp, grind =] theorem ckPath_vertex (E : DirectedGraph.{u}) {B : Type w}
    [NonUnitalCStarAlgebra B] (P : E.Vertex → B) (S : E.Edge → B) (v : E.Vertex) :
    E.ckPath P S (.vertex v) = P v := by rfl

@[simp, grind =] theorem ckPath_cons (E : DirectedGraph.{u}) {B : Type w}
    [NonUnitalCStarAlgebra B] (P : E.Vertex → B) (S : E.Edge → B) (e : E.Edge) (μ : E.Path)
    (h : E.source e = μ.range) : E.ckPath P S (.cons e μ h) = S e * E.ckPath P S μ := by
  rcases μ with ⟨_, _, _⟩; cases h; rfl

namespace IsCuntzKriegerFamily

variable {E : DirectedGraph.{u}} {B : Type w} [NonUnitalCStarAlgebra B]
  {P : E.Vertex → B} {S : E.Edge → B}

/-- Every edge generator `S e` is a partial isometry: `S e * star (S e) * S e = S e`. -/
theorem s_mul_star_s_mul_s (hCK : E.IsCuntzKriegerFamily P S) (e : E.Edge) :
    S e * star (S e) * S e = S e :=
  partial_isometry_of_star_mul_self_proj (hCK.isStarProjection_p (E.source e)) (hCK.star_s_mul_s e)
/-- Right source-projection absorption `S e * P (E.source e) = S e`. -/
theorem s_mul_p_source (hCK : E.IsCuntzKriegerFamily P S) (e : E.Edge) :
    S e * P (E.source e) = S e := by
  rw [← hCK.star_s_mul_s e, ← mul_assoc, hCK.s_mul_star_s_mul_s e]
/-- Evaluation of `ckPath` on a single-edge path recovers `S e`. -/
theorem ckPath_single (hCK : E.IsCuntzKriegerFamily P S) (e : E.Edge) :
    E.ckPath P S (.single e) = S e := by
  change E.ckPath P S (.cons e (.vertex (E.source e)) _) = S e
  rw [ckPath_cons, ckPath_vertex, hCK.s_mul_p_source e]
/-- Every edge range projection `S e * star (S e)` is a $*$-projection. -/
theorem isStarProjection_s_mul_star_s (hCK : E.IsCuntzKriegerFamily P S) (e : E.Edge) :
    IsStarProjection (S e * star (S e)) :=
  ⟨by change (S e * star (S e)) * (S e * star (S e)) = _
      rw [← mul_assoc, hCK.s_mul_star_s_mul_s e],
   IsSelfAdjoint.mul_star_self (S e)⟩
theorem norm_p_le_one (hCK : E.IsCuntzKriegerFamily P S) (v : E.Vertex) : ‖P v‖ ≤ 1 :=
  (hCK.isStarProjection_p v).norm_le
theorem norm_s_le_one (hCK : E.IsCuntzKriegerFamily P S) (e : E.Edge) : ‖S e‖ ≤ 1 := by
  have hsq : ‖S e‖ * ‖S e‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hCK.star_s_mul_s e]; exact hCK.norm_p_le_one (E.source e)
  nlinarith [norm_nonneg (S e)]

private theorem p_range_mul_rangeProj (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    (e : E.Edge) : P (E.range e) * (S e * star (S e)) = S e * star (S e) := by
  classical
  let _ := CStarAlgebra.spectralOrder (Unitization ℂ B)
  have _ := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
  let v := E.range e; let ι := Unitization.inrNonUnitalStarAlgHom ℂ B
  have hdiff : ι (P v) - ι (S e * star (S e)) =
      ∑ g ∈ (E.inFinset hE v).erase e, ι (S g * star (S g)) := by
    have hpv : ι (P v) = ∑ g ∈ E.inFinset hE v, ι (S g * star (S g)) := by
      rw [hCK.p_eq_sum_inFinset hE (not_isSource_iff.mpr ⟨e, rfl⟩), map_sum]
    rw [sub_eq_iff_eq_add', hpv]
    exact (Finset.add_sum_erase (E.inFinset hE v)
      (fun g ↦ ι (S g * star (S g))) (mem_inFinset_iff.mpr rfl)).symm
  have hqe_le : ι (S e * star (S e)) ≤ ι (P v) := by
    rw [← sub_nonneg, hdiff]; exact Finset.sum_nonneg fun g _ ↦ inr_mul_star_nonneg (S g)
  have hmul := ((hCK.isStarProjection_p v).inr (R := ℂ)).mul_right_and_mul_left_of_nonneg_of_le
    (inr_mul_star_nonneg (S e)) hqe_le |>.2
  change ι (P (E.range e)) * ι (S e * star (S e)) = ι (S e * star (S e)) at hmul
  rw [← map_mul] at hmul; exact Unitization.inr_injective hmul

/-- Left range-projection absorption `P (E.range e) * S e = S e`. -/
theorem p_range_mul_s (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite) (e : E.Edge) :
    P (E.range e) * S e = S e := by
  calc P (E.range e) * S e = P (E.range e) * (S e * star (S e) * S e) := by
        rw [hCK.s_mul_star_s_mul_s e]
    _ = (P (E.range e) * (S e * star (S e))) * S e := by rw [← mul_assoc]
    _ = (S e * star (S e)) * S e := by rw [hCK.p_range_mul_rangeProj hE e]
    _ = S e := hCK.s_mul_star_s_mul_s e

private theorem star_s_mul_p_range (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    (e : E.Edge) : star (S e) * P (E.range e) = star (S e) := by
  simpa [star_mul, (hCK.isStarProjection_p (E.range e)).isSelfAdjoint.star_eq]
    using congrArg star (hCK.p_range_mul_s hE e)

/-- Distinct edges have orthogonal range projections. -/
theorem rangeProj_mul_rangeProj_of_ne (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    {e f : E.Edge} (hne : e ≠ f) : (S e * star (S e)) * (S f * star (S f)) = 0 := by
  by_cases hrf : E.range e = E.range f
  · classical
    let _ := CStarAlgebra.spectralOrder (Unitization ℂ B)
    have _ := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
    let v := E.range e; let ι := Unitization.inrNonUnitalStarAlgHom ℂ B
    let pv := ι (P v); let qe := ι (S e * star (S e)); let qf := ι (S f * star (S f))
    have hqe_proj : IsStarProjection qe := (hCK.isStarProjection_s_mul_star_s e).inr
    have hpv_proj : IsStarProjection pv := (hCK.isStarProjection_p v).inr
    have hpe : pv * qe = qe := by
      simpa [pv, qe, ι, ← map_mul] using congrArg ι (hCK.p_range_mul_rangeProj hE e)
    have hdiff : pv - qe - qf =
        ∑ g ∈ ((E.inFinset hE v).erase e).erase f, ι (S g * star (S g)) := by
      have hpv : pv = ∑ g ∈ E.inFinset hE v, ι (S g * star (S g)) := by
        dsimp [pv]; rw [hCK.p_eq_sum_inFinset hE (not_isSource_iff.mpr ⟨e, rfl⟩), map_sum]
      rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add', hpv]
      nth_rw 1 [← Finset.add_sum_erase _ _ (mem_inFinset_iff.mpr rfl),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, mem_inFinset_iff.mpr hrf.symm⟩)]
    have hqf_le : qf ≤ pv - qe := by
      rw [← sub_nonneg, hdiff]; exact Finset.sum_nonneg fun g _ ↦ inr_mul_star_nonneg (S g)
    have hmul_sub := ((hqe_proj.sub_of_mul_eq_right hpv_proj
      hpe).mul_right_and_mul_left_of_nonneg_of_le (inr_mul_star_nonneg (S f)) hqf_le).2
    have hep : qe * pv = qe := by
      simpa [hpv_proj.isSelfAdjoint.star_eq, hqe_proj.isSelfAdjoint.star_eq] using congrArg star hpe
    have h0 : qe * qf = 0 := by
      calc qe * qf = qe * ((pv - qe) * qf) := by rw [hmul_sub]
        _ = (qe * pv - qe * qe) * qf := by noncomm_ring
        _ = 0 := by rw [hep, hqe_proj.isIdempotentElem.eq, sub_self, zero_mul]
    rw [show qe = ι (S e * star (S e)) from rfl, show qf = ι (S f * star (S f)) from rfl,
      ← map_mul, ← map_zero ι] at h0
    exact Unitization.inr_injective h0
  · calc (S e * star (S e)) * (S f * star (S f))
        = S e * (star (S e) * P (E.range e)) * ((P (E.range f) * S f) * star (S f)) := by
          rw [hCK.star_s_mul_p_range hE e, hCK.p_range_mul_s hE f]
      _ = S e * star (S e) * (P (E.range e) * P (E.range f)) * (S f * star (S f)) := by
          noncomm_ring
      _ = 0 := by rw [hCK.p_mul_p_of_ne hrf, mul_zero, zero_mul]

/-- Distinct edges satisfy `star (S e) * S f = 0`. -/
theorem star_s_mul_s_of_ne (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    {e f : E.Edge} (hne : e ≠ f) : star (S e) * S f = 0 := by
  have he : star (S e) = star (S e) * (S e * star (S e)) := by
    simpa [star_mul, mul_assoc] using (congrArg star (hCK.s_mul_star_s_mul_s e)).symm
  calc star (S e) * S f
      = (star (S e) * (S e * star (S e))) * ((S f * star (S f)) * S f) := by
        nth_rw 1 [he, ← hCK.s_mul_star_s_mul_s f]
    _ = star (S e) * ((S e * star (S e)) * (S f * star (S f))) * S f := by noncomm_ring
    _ = 0 := by rw [hCK.rangeProj_mul_rangeProj_of_ne hE hne, mul_zero, zero_mul]

/-- Left range-projection absorption: `P μ.range * E.ckPath P S μ = E.ckPath P S μ`. -/
theorem p_range_mul_ckPath (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite) (μ : E.Path) :
    P μ.range * E.ckPath P S μ = E.ckPath P S μ := by
  induction μ using Path.inductionOn with
  | vertex v =>
    rw [Path.range_vertex, ckPath_vertex, (hCK.isStarProjection_p v).isIdempotentElem.eq]
  | cons e μ' h _ => rw [Path.range_cons, ckPath_cons, ← mul_assoc, hCK.p_range_mul_s hE e]
/-- Right source-projection absorption: `E.ckPath P S μ * P μ.source = E.ckPath P S μ`. -/
theorem ckPath_mul_p_source (hCK : E.IsCuntzKriegerFamily P S) (μ : E.Path) :
    E.ckPath P S μ * P μ.source = E.ckPath P S μ := by
  induction μ using Path.inductionOn with
  | vertex v =>
    rw [Path.source_vertex, ckPath_vertex, (hCK.isStarProjection_p v).isIdempotentElem.eq]
  | cons e μ' h ih => rw [Path.source_cons, ckPath_cons, mul_assoc, ih]
/-- Multiplicativity under path concatenation. -/
theorem ckPath_append (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    {μ ν : E.Path} (h : μ.source = ν.range) :
    E.ckPath P S (μ.append ν h) = E.ckPath P S μ * E.ckPath P S ν := by
  induction μ using Path.inductionOn with
  | vertex v =>
    rw [Path.vertex_append, ckPath_vertex]; have hv : v = ν.range := h
    rw [hv, hCK.p_range_mul_ckPath hE ν]
  | cons e μ' hμ ih => rw [Path.cons_append, ckPath_cons, ckPath_cons, ih, mul_assoc]
/-- Initial projection of a path element: `star (E.ckPath P S μ) * E.ckPath P S μ = P μ.source`. -/
theorem star_ckPath_mul_ckPath_self (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    (μ : E.Path) : star (E.ckPath P S μ) * E.ckPath P S μ = P μ.source := by
  induction μ using Path.inductionOn with
  | vertex v =>
    rw [Path.source_vertex, ckPath_vertex, (hCK.isStarProjection_p v).isSelfAdjoint.star_eq,
      (hCK.isStarProjection_p v).isIdempotentElem.eq]
  | cons e μ' h ih =>
    rw [Path.source_cons, ckPath_cons, star_mul, mul_assoc, ← mul_assoc (star (S e)),
      hCK.star_s_mul_s e, h, hCK.p_range_mul_ckPath hE μ', ih]
/-- Every path element is a partial isometry. -/
theorem ckPath_mul_star_mul_ckPath (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    (μ : E.Path) : E.ckPath P S μ * star (E.ckPath P S μ) * E.ckPath P S μ = E.ckPath P S μ :=
  partial_isometry_of_star_mul_self_proj (hCK.isStarProjection_p μ.source)
    (hCK.star_ckPath_mul_ckPath_self hE μ)
/-- Every path range projection `E.ckPath P S μ * star (E.ckPath P S μ)` is a $*$-projection. -/
theorem isStarProjection_ckPath_mul_star (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    (μ : E.Path) : IsStarProjection (E.ckPath P S μ * star (E.ckPath P S μ)) :=
  ⟨by change (E.ckPath P S μ * star (E.ckPath P S μ)) *
      (E.ckPath P S μ * star (E.ckPath P S μ)) = _
      rw [← mul_assoc, hCK.ckPath_mul_star_mul_ckPath hE μ],
   IsSelfAdjoint.mul_star_self (E.ckPath P S μ)⟩
/-- Cuntz–Krieger contraction (prefix on the left). -/
theorem star_ckPath_mul_ckPath_append (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    {μ α : E.Path} (h : μ.source = α.range) :
    star (E.ckPath P S μ) * E.ckPath P S (μ.append α h) = E.ckPath P S α := by
  rw [hCK.ckPath_append hE h, ← mul_assoc, hCK.star_ckPath_mul_ckPath_self hE μ, h,
    hCK.p_range_mul_ckPath hE α]
/-- Cuntz–Krieger contraction (prefix on the right). -/
theorem star_ckPath_append_mul_ckPath (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    {ν β : E.Path} (h : ν.source = β.range) :
    star (E.ckPath P S (ν.append β h)) * E.ckPath P S ν = star (E.ckPath P S β) := by
  simpa [star_mul, star_star] using congrArg star (hCK.star_ckPath_mul_ckPath_append hE h)

/-- Cuntz–Krieger contraction (incomparable paths). -/
theorem star_ckPath_mul_ckPath_eq_zero_of_not_isPrefix (hCK : E.IsCuntzKriegerFamily P S)
    (hE : E.IsRowFinite) {μ ν : E.Path} (h₁ : ¬ μ.IsPrefix ν) (h₂ : ¬ ν.IsPrefix μ) :
    star (E.ckPath P S μ) * E.ckPath P S ν = 0 := by
  induction μ using Path.inductionOn generalizing ν with
  | vertex v =>
    induction ν using Path.inductionOn with
    | vertex w =>
      rw [ckPath_vertex, ckPath_vertex, (hCK.isStarProjection_p v).isSelfAdjoint.star_eq,
        hCK.p_mul_p_of_ne (fun h ↦ h₁ (Path.vertex_isPrefix_iff.mpr (by simpa using h)))]
    | cons f ν' hf _ =>
      rw [ckPath_vertex, ckPath_cons, (hCK.isStarProjection_p v).isSelfAdjoint.star_eq,
        ← hCK.p_range_mul_s hE f, ← mul_assoc, ← mul_assoc,
        hCK.p_mul_p_of_ne (fun h ↦ h₁ (Path.vertex_isPrefix_iff.mpr (by simpa using h))),
        zero_mul, zero_mul]
  | cons e μ' he ih =>
    induction ν using Path.inductionOn with
    | vertex w =>
      rw [ckPath_cons, ckPath_vertex, star_mul, mul_assoc, ← hCK.star_s_mul_p_range hE e,
        mul_assoc (star (S e)),
        hCK.p_mul_p_of_ne (fun h ↦ h₂ (Path.vertex_isPrefix_iff.mpr (by simpa using h.symm))),
        mul_zero, mul_zero]
    | cons f ν' hf _ =>
      by_cases hef : e = f
      · subst hef
        rw [ckPath_cons, ckPath_cons, star_mul, mul_assoc, ← mul_assoc (star (S e)),
          hCK.star_s_mul_s e, hf, hCK.p_range_mul_ckPath hE ν']
        exact ih (fun h ↦ h₁ (Path.cons_isPrefix_cons_iff.mpr ⟨rfl, h⟩))
          (fun h ↦ h₂ (Path.cons_isPrefix_cons_iff.mpr ⟨rfl, h⟩))
      · rw [ckPath_cons, ckPath_cons, star_mul, mul_assoc, ← mul_assoc (star (S e)),
          hCK.star_s_mul_s_of_ne hE hef, zero_mul, mul_zero]

theorem ckPath_mul_star_mul_ckPath_append_mul_star (hCK : E.IsCuntzKriegerFamily P S)
    (hE : E.IsRowFinite) {α β ξ δ : E.Path} (hαβ : α.source = β.source)
    (hβ : β.source = ξ.range) :
    (E.ckPath P S α * star (E.ckPath P S β)) *
        (E.ckPath P S (β.append ξ hβ) * star (E.ckPath P S δ)) =
      E.ckPath P S (α.append ξ (hαβ.trans hβ)) * star (E.ckPath P S δ) := by
  rw [mul_assoc (E.ckPath P S α), ← mul_assoc (star (E.ckPath P S β)),
    hCK.star_ckPath_mul_ckPath_append hE hβ, ← mul_assoc, hCK.ckPath_append hE]

theorem ckPath_mul_star_append_mul_ckPath_mul_star (hCK : E.IsCuntzKriegerFamily P S)
    (hE : E.IsRowFinite) {α γ η δ : E.Path} (hγδ : γ.source = δ.source)
    (hγ : γ.source = η.range) :
    (E.ckPath P S α * star (E.ckPath P S (γ.append η hγ))) *
        (E.ckPath P S γ * star (E.ckPath P S δ)) =
      E.ckPath P S α * star (E.ckPath P S (δ.append η (hγδ.symm.trans hγ))) := by
  calc (E.ckPath P S α * star (E.ckPath P S (γ.append η hγ))) *
        (E.ckPath P S γ * star (E.ckPath P S δ))
      = E.ckPath P S α * (star (E.ckPath P S (γ.append η hγ)) * E.ckPath P S γ) *
          star (E.ckPath P S δ) := by noncomm_ring
    _ = E.ckPath P S α * star (E.ckPath P S (δ.append η (hγδ.symm.trans hγ))) := by
        rw [hCK.star_ckPath_append_mul_ckPath hE hγ, mul_assoc, hCK.ckPath_append hE, star_mul]

theorem ckPath_mul_star_mul_ckPath_mul_star_eq_zero (hCK : E.IsCuntzKriegerFamily P S)
    (hE : E.IsRowFinite) (α : E.Path) {β γ : E.Path} (δ : E.Path)
    (h₁ : ¬ β.IsPrefix γ) (h₂ : ¬ γ.IsPrefix β) :
    (E.ckPath P S α * star (E.ckPath P S β)) * (E.ckPath P S γ * star (E.ckPath P S δ)) = 0 := by
  rw [mul_assoc (E.ckPath P S α), ← mul_assoc (star (E.ckPath P S β)),
    hCK.star_ckPath_mul_ckPath_eq_zero_of_not_isPrefix hE h₁ h₂, zero_mul, mul_zero]

theorem ckPath_mul_star_mul_ckPath_mul_star_of_isPrefix (hCK : E.IsCuntzKriegerFamily P S)
    (hE : E.IsRowFinite) {μ ν : E.Path} (hpre : μ.IsPrefix ν) :
    (E.ckPath P S μ * star (E.ckPath P S μ)) * (E.ckPath P S ν * star (E.ckPath P S ν)) =
      E.ckPath P S ν * star (E.ckPath P S ν) := by
  rcases hpre with ⟨α, hα, rfl⟩; rw [hCK.ckPath_mul_star_mul_ckPath_append_mul_star hE rfl hα]

/-- The path range projections `{S_μ S_μ^* : μ ∈ E*}` pairwise commute. -/
theorem commute_ckPath_mul_star (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite)
    (μ ν : E.Path) :
    Commute (E.ckPath P S μ * star (E.ckPath P S μ)) (E.ckPath P S ν * star (E.ckPath P S ν)) := by
  have hsym : ∀ {α β : E.Path}, α.IsPrefix β →
      (E.ckPath P S α * star (E.ckPath P S α)) * (E.ckPath P S β * star (E.ckPath P S β)) =
      (E.ckPath P S β * star (E.ckPath P S β)) * (E.ckPath P S α * star (E.ckPath P S α)) := by
    intro α β h; have hp := hCK.ckPath_mul_star_mul_ckPath_mul_star_of_isPrefix hE h
    have hs := congrArg star hp
    rw [star_mul, (hCK.isStarProjection_ckPath_mul_star hE α).isSelfAdjoint.star_eq,
      (hCK.isStarProjection_ckPath_mul_star hE β).isSelfAdjoint.star_eq] at hs
    exact hp.trans hs.symm
  rcases Path.isPrefix_or_isPrefix_or_not_exists_common_ext μ ν with h | h | hno
  · exact hsym h
  · exact (hsym h).symm
  · rw [Commute, SemiconjBy,
      hCK.ckPath_mul_star_mul_ckPath_mul_star_eq_zero hE μ ν
        (fun h ↦ hno ⟨ν, h, Path.IsPrefix.refl ν⟩) (fun h ↦ hno ⟨μ, Path.IsPrefix.refl μ, h⟩),
      hCK.ckPath_mul_star_mul_ckPath_mul_star_eq_zero hE ν μ
        (fun h ↦ hno ⟨μ, Path.IsPrefix.refl μ, h⟩) (fun h ↦ hno ⟨ν, h, Path.IsPrefix.refl ν⟩)]

/-- The nonunital $*$-subalgebra generated by `{P_v} ∪ {S_e}` coincides as a `ℂ`-submodule with
`span_ℂ {S_μ S_ν^* : μ, ν ∈ E*, s(μ) = s(ν)}`. -/
theorem adjoin_p_s_eq_span (hCK : E.IsCuntzKriegerFamily P S) (hE : E.IsRowFinite) :
    (NonUnitalStarAlgebra.adjoin ℂ (Set.range P ∪ Set.range S)).toSubmodule = Submodule.span ℂ
      {x : B | ∃ (μ ν : E.Path), μ.source = ν.source ∧
        E.ckPath P S μ * star (E.ckPath P S ν) = x} := by
  let gens : Set B :=
    {x : B | ∃ (μ ν : E.Path), μ.source = ν.source ∧ E.ckPath P S μ * star (E.ckPath P S ν) = x}
  have hck_mem : ∀ μ : E.Path,
      E.ckPath P S μ ∈ NonUnitalStarAlgebra.adjoin ℂ (Set.range P ∪ Set.range S) := fun μ ↦ by
    induction μ using Path.inductionOn with
    | vertex v => rw [ckPath_vertex]; exact NonUnitalStarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨v, rfl⟩)
    | cons e _ _ ih =>
      rw [ckPath_cons]; exact mul_mem (NonUnitalStarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨e, rfl⟩)) ih
  refine span_eq_adjoin_of_mul_star (Set.range P ∪ Set.range S) gens ?_ ?_ ?_ ?_
  · rintro _ (⟨v, rfl⟩ | ⟨e, rfl⟩)
    · refine Submodule.subset_span ⟨.vertex v, .vertex v, rfl, ?_⟩
      rw [ckPath_vertex, (hCK.isStarProjection_p v).isSelfAdjoint.star_eq,
        (hCK.isStarProjection_p v).isIdempotentElem.eq]
    · refine Submodule.subset_span ⟨.single e, .vertex (E.source e), rfl, ?_⟩
      rw [hCK.ckPath_single e, ckPath_vertex,
        (hCK.isStarProjection_p (E.source e)).isSelfAdjoint.star_eq, hCK.s_mul_p_source e]
  · rw [Submodule.span_le]; rintro _ ⟨μ, ν, _, rfl⟩
    change E.ckPath P S μ * star (E.ckPath P S ν) ∈
      NonUnitalStarAlgebra.adjoin ℂ (Set.range P ∪ Set.range S)
    exact mul_mem (hck_mem μ) (star_mem (hck_mem ν))
  · rintro _ ⟨α, β, hαβ, rfl⟩ _ ⟨γ, δ, hγδ, rfl⟩
    rcases Path.isPrefix_or_isPrefix_or_not_exists_common_ext β γ with h | h | hno
    · rcases h with ⟨ξ, hβξ, rfl⟩
      rw [hCK.ckPath_mul_star_mul_ckPath_append_mul_star hE hαβ hβξ]
      exact Submodule.subset_span ⟨α.append ξ (hαβ.trans hβξ), δ,
        by rw [Path.source_append, ← Path.source_append β ξ hβξ, hγδ], rfl⟩
    · rcases h with ⟨η, hγη, rfl⟩
      rw [hCK.ckPath_mul_star_append_mul_ckPath_mul_star hE hγδ hγη]
      exact Submodule.subset_span ⟨α, δ.append η (hγδ.symm.trans hγη),
        by rw [Path.source_append, ← Path.source_append γ η hγη, hαβ], rfl⟩
    · rw [hCK.ckPath_mul_star_mul_ckPath_mul_star_eq_zero hE α δ
        (fun h ↦ hno ⟨γ, h, Path.IsPrefix.refl γ⟩) (fun h ↦ hno ⟨β, Path.IsPrefix.refl β, h⟩)]
      exact Submodule.zero_mem _
  · rintro _ ⟨μ, ν, hμν, rfl⟩
    rw [star_mul, star_star]; exact Submodule.subset_span ⟨ν, μ, hμν.symm, rfl⟩
end IsCuntzKriegerFamily
end PathElements

/-! ### 3. Universal Graph $C^*$-Algebra $C^*(E)$ -/

section UniversalAlgebra

private abbrev FreeWord (E : DirectedGraph.{u}) : Type u :=
  TauCeti.StarPolynomial ℂ (E.Vertex ⊕ E.Edge)
/-- The free nonunital complex $*$-algebra generated by vertex and edge symbols of `E`. -/
noncomputable abbrev FreeNonUnital (E : DirectedGraph.{u}) : Type u :=
  NonUnitalStarAlgebra.adjoin ℂ
    (Set.range (TauCeti.StarPolynomial.X (R := ℂ) (ι := E.Vertex ⊕ E.Edge)))
/-- The free vertex generator in `FreeNonUnital E`. -/
@[expose] noncomputable def genP (E : DirectedGraph.{u}) (v : E.Vertex) : FreeNonUnital E :=
  ⟨TauCeti.StarPolynomial.X (.inl v), NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨.inl v, rfl⟩⟩
/-- The free edge generator in `FreeNonUnital E`. -/
@[expose] noncomputable def genS (E : DirectedGraph.{u}) (e : E.Edge) : FreeNonUnital E :=
  ⟨TauCeti.StarPolynomial.X (.inr e), NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨.inr e, rfl⟩⟩

@[elab_as_elim]
private lemma freeNonUnital_induction {E : DirectedGraph.{u}} {motive : FreeNonUnital E → Prop}
    (p : ∀ v, motive (genP E v)) (s : ∀ e, motive (genS E e))
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (smul : ∀ (c : ℂ) a, motive a → motive (c • a))
    (star_ : ∀ a, motive a → motive (star a)) (a : FreeNonUnital E) : motive a := by
  rcases a with ⟨x, hx⟩
  induction hx using NonUnitalStarAlgebra.adjoin_induction with
  | mem y hy => rcases hy with ⟨i, rfl⟩; cases i with | inl v => exact p v | inr e => exact s e
  | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ => exact add ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ih₁ ih₂
  | zero => exact zero
  | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ => exact mul ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ih₁ ih₂
  | smul c x hx ih => exact smul c ⟨x, hx⟩ ih
  | star x hx ih => exact star_ ⟨x, hx⟩ ih

/-- The set of Cuntz–Krieger $C^*$-seminorms on `FreeNonUnital E`. -/
@[expose] def ckSeminorms (E : DirectedGraph.{u}) : Set (CStarSeminorm (FreeNonUnital E)) :=
  {q : CStarSeminorm (FreeNonUnital E) |
    E.IsCuntzKriegerFamily (fun v ↦ q.toCompletion (genP E v))
      (fun e ↦ q.toCompletion (genS E e))}

private lemma zero_mem_ckSeminorms (E : DirectedGraph.{u}) :
    (0 : CStarSeminorm (FreeNonUnital E)) ∈ ckSeminorms E := by
  have hp : (fun v ↦ (0 : CStarSeminorm (FreeNonUnital E)).toCompletion (genP E v)) = 0 := by
    ext v; simp
  have hs : (fun e ↦ (0 : CStarSeminorm (FreeNonUnital E)).toCompletion (genS E e)) = 0 := by
    ext e; simp
  change E.IsCuntzKriegerFamily _ _; rw [hp, hs]; exact isCuntzKriegerFamily_zero E _

private lemma bddAbove_ckSeminorms (E : DirectedGraph.{u}) : BddAbove (ckSeminorms E) := by
  rw [CStarSeminorm.bddAbove_iff]; intro a
  change BddAbove {r : ℝ | ∃ q ∈ ckSeminorms E, q a = r}
  have hm : ∀ {a : FreeNonUnital E} {M : ℝ}, (∀ q ∈ ckSeminorms E, q a ≤ M) →
      M ∈ upperBounds {r : ℝ | ∃ q ∈ ckSeminorms E, q a = r} := fun h _ ⟨q, hq, hy⟩ ↦ hy ▸ h q hq
  induction a using freeNonUnital_induction with
  | p v => exact ⟨1, hm fun q hq ↦ by rw [← q.norm_toCompletion]; exact hq.norm_p_le_one v⟩
  | s e => exact ⟨1, hm fun q hq ↦ by rw [← q.norm_toCompletion]; exact hq.norm_s_le_one e⟩
  | zero => exact ⟨0, hm fun q _ ↦ q.map_zero.le⟩
  | add a b ih₁ ih₂ =>
    obtain ⟨M₁, hM₁⟩ := ih₁; obtain ⟨M₂, hM₂⟩ := ih₂
    exact ⟨M₁ + M₂, hm fun q hq ↦ (q.map_add_le_add a b).trans
      (add_le_add (hM₁ ⟨q, hq, rfl⟩) (hM₂ ⟨q, hq, rfl⟩))⟩
  | mul a b ih₁ ih₂ =>
    obtain ⟨M₁, hM₁⟩ := ih₁; obtain ⟨M₂, hM₂⟩ := ih₂
    have h0 : 0 ≤ M₁ := (CStarSeminorm.zero_apply _).ge.trans (hM₁ ⟨0, zero_mem_ckSeminorms E, rfl⟩)
    exact ⟨M₁ * max M₂ 0, hm fun q hq ↦ (q.map_mul_le_mul a b).trans (mul_le_mul (hM₁ ⟨q, hq, rfl⟩)
      ((hM₂ ⟨q, hq, rfl⟩).trans (le_max_left _ _)) (q.apply_nonneg _) h0)⟩
  | smul c a ih =>
    obtain ⟨M, hM⟩ := ih; exact ⟨‖c‖ * M, hm fun q hq ↦ by
      rw [q.map_smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hM ⟨q, hq, rfl⟩) (norm_nonneg c)⟩
  | star_ a ih =>
    obtain ⟨M, hM⟩ := ih; exact ⟨M, hm fun q hq ↦ by rw [q.map_star]; exact hM ⟨q, hq, rfl⟩⟩

/-- The maximal Cuntz–Krieger $C^*$-seminorm `sSup (ckSeminorms E)` on `FreeNonUnital E`. -/
@[expose] noncomputable def envelopingGraphSeminorm (E : DirectedGraph.{u}) :
    CStarSeminorm (FreeNonUnital E) := sSup (ckSeminorms E)

/-- The universal graph $C^*$-algebra $C^*(E)$ of a directed graph `E`. -/
@[expose] noncomputable def CStarAlgebra (E : DirectedGraph.{u}) : Type u :=
  (envelopingGraphSeminorm E).Completion

noncomputable instance instNonUnitalCStarAlgebraCStarAlgebra (E : DirectedGraph.{u}) :
    NonUnitalCStarAlgebra E.CStarAlgebra :=
  CStarSeminorm.instNonUnitalCStarAlgebraCompletion (envelopingGraphSeminorm E)

private noncomputable def castToCStar (E : DirectedGraph.{u}) :
    (envelopingGraphSeminorm E).Completion →⋆ₙₐ[ℂ] E.CStarAlgebra where
  toFun := id
  map_zero' := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  map_mul' _ _ := by rfl
  map_star' _ := by rfl
private noncomputable def castFromCStar (E : DirectedGraph.{u}) :
    E.CStarAlgebra →⋆ₙₐ[ℂ] (envelopingGraphSeminorm E).Completion where
  toFun := id
  map_zero' := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  map_mul' _ _ := by rfl
  map_star' _ := by rfl
private noncomputable def toCStarAlgebra (E : DirectedGraph.{u}) :
    FreeNonUnital E →⋆ₙₐ[ℂ] E.CStarAlgebra :=
  (castToCStar E).comp (envelopingGraphSeminorm E).toCompletion
private noncomputable def liftToCStar (E : DirectedGraph.{u}) {B : Type w} [NonUnitalCStarAlgebra B]
    (f : FreeNonUnital E →⋆ₙₐ[ℂ] B) (hf : ∀ a, ‖f a‖ ≤ envelopingGraphSeminorm E a) :
    E.CStarAlgebra →⋆ₙₐ[ℂ] B :=
  ((envelopingGraphSeminorm E).liftNonUnital f hf).comp (castFromCStar E)
private lemma liftToCStar_toCStarAlgebra (E : DirectedGraph.{u}) {B : Type w}
    [NonUnitalCStarAlgebra B] (f : FreeNonUnital E →⋆ₙₐ[ℂ] B)
    (hf : ∀ a, ‖f a‖ ≤ envelopingGraphSeminorm E a) (a : FreeNonUnital E) :
    liftToCStar E f hf (toCStarAlgebra E a) = f a :=
  (envelopingGraphSeminorm E).liftNonUnital_toCompletion f hf a
private lemma toCStarAlgebra_eq_zero_iff {E : DirectedGraph.{u}} {a : FreeNonUnital E} :
    toCStarAlgebra E a = 0 ↔ envelopingGraphSeminorm E a = 0 :=
  (envelopingGraphSeminorm E).toCompletion_eq_zero_iff
private lemma norm_toCStarAlgebra (E : DirectedGraph.{u}) (a : FreeNonUnital E) :
    ‖toCStarAlgebra E a‖ = envelopingGraphSeminorm E a :=
  (envelopingGraphSeminorm E).norm_toCompletion a
private lemma denseRange_toCStarAlgebra (E : DirectedGraph.{u}) :
    DenseRange (toCStarAlgebra E) := (envelopingGraphSeminorm E).denseRange_toCompletion
/-- Canonical vertex projection generator $p_v \in C^*(E)$ for $v \in E^0$. -/
noncomputable def p (E : DirectedGraph.{u}) (v : E.Vertex) : E.CStarAlgebra :=
  toCStarAlgebra E (genP E v)
/-- Canonical edge partial-isometry generator $s_e \in C^*(E)$ for $e \in E^1$. -/
noncomputable def s (E : DirectedGraph.{u}) (e : E.Edge) : E.CStarAlgebra :=
  toCStarAlgebra E (genS E e)
/-- Canonical path element $s_\mu \in C^*(E)$ for a finite path $\mu \in E^*$. -/
noncomputable def pathElem (E : DirectedGraph.{u}) (μ : E.Path) : E.CStarAlgebra :=
  E.ckPath E.p E.s μ

@[simp, grind =] theorem pathElem_vertex (E : DirectedGraph.{u}) (v : E.Vertex) :
    E.pathElem (.vertex v) = E.p v := by rfl

@[simp, grind =] theorem pathElem_cons (E : DirectedGraph.{u}) (e : E.Edge) (μ : E.Path)
    (h : E.source e = μ.range) : E.pathElem (.cons e μ h) = E.s e * E.pathElem μ :=
  E.ckPath_cons E.p E.s e μ h

private lemma toCStarAlgebra_eq_zero_of_forall_mem {E : DirectedGraph.{u}} {a : FreeNonUnital E}
    (ha : ∀ q ∈ ckSeminorms E, q.toCompletion a = 0) : toCStarAlgebra E a = 0 := by
  rw [toCStarAlgebra_eq_zero_iff, envelopingGraphSeminorm,
    CStarSeminorm.sSup_apply (bddAbove_ckSeminorms E) a]
  refine le_antisymm (csSup_le (Set.insert_nonempty 0 _) ?_) ?_
  · rintro r (rfl | ⟨q, hq, rfl⟩)
    · exact le_rfl
    · exact ((q.toCompletion_eq_zero_iff).mp (ha q hq)).le
  · exact le_csSup ((CStarSeminorm.bddAbove_iff.mp (bddAbove_ckSeminorms E) a).insert 0)
      (Set.mem_insert 0 _)

/-- Every canonical vertex generator `E.p v` is a $*$-projection in $C^*(E)$. -/
theorem isStarProjection_p (E : DirectedGraph.{u}) (v : E.Vertex) : IsStarProjection (E.p v) := by
  rw [isStarProjection_iff']; refine ⟨?_, ?_⟩
  · rw [← sub_eq_zero, p, ← map_mul, ← map_sub]
    refine toCStarAlgebra_eq_zero_of_forall_mem fun q hq ↦ ?_
    rw [map_sub, map_mul, sub_eq_zero]; exact (hq.isStarProjection_p v).isIdempotentElem.eq
  · rw [← sub_eq_zero, p, ← map_star, ← map_sub]
    refine toCStarAlgebra_eq_zero_of_forall_mem fun q hq ↦ ?_
    rw [map_sub, map_star, sub_eq_zero]; exact (hq.isStarProjection_p v).isSelfAdjoint.star_eq
/-- Distinct canonical vertex generators in $C^*(E)$ are mutually orthogonal. -/
theorem p_mul_p_of_ne (E : DirectedGraph.{u}) {v w : E.Vertex} (hvw : v ≠ w) :
    E.p v * E.p w = 0 := by
  rw [p, p, ← map_mul]
  refine toCStarAlgebra_eq_zero_of_forall_mem fun q hq ↦ ?_
  rw [map_mul]; exact hq.p_mul_p_of_ne hvw
/-- Relation (CK1) in $C^*(E)$: `star (E.s e) * E.s e = E.p (E.source e)`. -/
theorem star_s_mul_s (E : DirectedGraph.{u}) (e : E.Edge) :
    star (E.s e) * E.s e = E.p (E.source e) := by
  rw [← sub_eq_zero, s, p, ← map_star, ← map_mul, ← map_sub]
  refine toCStarAlgebra_eq_zero_of_forall_mem fun q hq ↦ ?_
  rw [map_sub, map_mul, map_star, sub_eq_zero]; exact hq.star_s_mul_s e
/-- Norm bound `‖E.p v‖ ≤ 1` in $C^*(E)$. -/
theorem norm_p_le_one (E : DirectedGraph.{u}) (v : E.Vertex) : ‖E.p v‖ ≤ 1 :=
  (E.isStarProjection_p v).norm_le
/-- Norm bound `‖E.s e‖ ≤ 1` in $C^*(E)$. -/
theorem norm_s_le_one (E : DirectedGraph.{u}) (e : E.Edge) : ‖E.s e‖ ≤ 1 := by
  have hsq : ‖E.s e‖ * ‖E.s e‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, E.star_s_mul_s e]; exact E.norm_p_le_one (E.source e)
  nlinarith [norm_nonneg (E.s e)]
@[simp, grind =]
theorem pathElem_single (E : DirectedGraph.{u}) (e : E.Edge) : E.pathElem (.single e) = E.s e := by
  change E.s e * E.p (E.source e) = E.s e
  have hs := partial_isometry_of_star_mul_self_proj (E.isStarProjection_p (E.source e))
    (E.star_s_mul_s e)
  rw [← E.star_s_mul_s e, ← mul_assoc, hs]
/-- When `E` is row-finite, `(E.p, E.s)` is a Cuntz–Krieger $E$-family in $C^*(E)$. -/
theorem isCuntzKriegerFamily_p_s (E : DirectedGraph.{u}) (hE : E.IsRowFinite) :
    E.IsCuntzKriegerFamily E.p E.s := by
  rw [isCuntzKriegerFamily_iff_inFinset hE]
  refine ⟨E.isStarProjection_p, fun _ _ hvw ↦ E.p_mul_p_of_ne hvw, E.star_s_mul_s, fun v hv ↦ ?_⟩
  rw [← sub_eq_zero]; simp only [p, s, ← map_star, ← map_mul, ← map_sum, ← map_sub]
  refine toCStarAlgebra_eq_zero_of_forall_mem fun q hq ↦ ?_
  rw [map_sub, map_sum, sub_eq_zero]; simp only [map_mul, map_star]
  exact hq.p_eq_sum_inFinset hE hv
private noncomputable def freeWordEval (E : DirectedGraph.{u}) {B : Type w}
    [NonUnitalCStarAlgebra B] (P : E.Vertex → B) (S : E.Edge → B) :
    FreeWord E →⋆ₐ[ℂ] Unitization ℂ B :=
  TauCeti.StarPolynomial.lift
    (Sum.elim (fun v ↦ (P v : Unitization ℂ B)) (fun e ↦ (S e : Unitization ℂ B)))
private lemma fst_freeWordEval_eq_zero {E : DirectedGraph.{u}} {B : Type w}
    [NonUnitalCStarAlgebra B] (P : E.Vertex → B) (S : E.Edge → B) (a : FreeNonUnital E) :
    (freeWordEval E P S a.val).fst = 0 := by
  induction a using freeNonUnital_induction with
  | p v => simp [freeWordEval, genP] | s e => simp [freeWordEval, genS] | zero => simp
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [map_mul, ih₁, ih₂]
  | smul c _ ih => simp [map_smul, ih] | star_ _ ih => simp [map_star, ih]
private noncomputable def freeEval (E : DirectedGraph.{u}) {B : Type w}
    [NonUnitalCStarAlgebra B] (P : E.Vertex → B) (S : E.Edge → B) :
    FreeNonUnital E →⋆ₙₐ[ℂ] B where
  toFun a := (freeWordEval E P S a.val).snd
  map_zero' := by simp
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]
  map_mul' a b := by simp [map_mul, fst_freeWordEval_eq_zero P S a, fst_freeWordEval_eq_zero P S b]
  map_star' _ := by simp [map_star]
@[simp] private lemma freeEval_genP {E : DirectedGraph.{u}} {B : Type w} [NonUnitalCStarAlgebra B]
    (P : E.Vertex → B) (S : E.Edge → B) (v : E.Vertex) : freeEval E P S (genP E v) = P v := by
  simp [freeEval, freeWordEval, genP]
@[simp] private lemma freeEval_genS {E : DirectedGraph.{u}} {B : Type w} [NonUnitalCStarAlgebra B]
    (P : E.Vertex → B) (S : E.Edge → B) (e : E.Edge) : freeEval E P S (genS E e) = S e := by
  simp [freeEval, freeWordEval, genS]
private lemma ofStarHom_freeEval_mem_ckSeminorms {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {B : Type w} [NonUnitalCStarAlgebra B] {P : E.Vertex → B} {S : E.Edge → B}
    (hCK : E.IsCuntzKriegerFamily P S) :
    CStarSeminorm.ofStarHom (freeEval E P S) ∈ ckSeminorms E := by
  let q := CStarSeminorm.ofStarHom (freeEval E P S)
  let ψ : q.Completion →⋆ₙₐ[ℂ] B :=
    q.liftNonUnital (freeEval E P S) fun a ↦ (CStarSeminorm.ofStarHom_apply _ a).ge
  have hψ_norm : ∀ x : q.Completion, ‖ψ x‖ = ‖x‖ := fun x ↦ by
    induction x using q.completion_induction_on with
    | hclosed => exact isClosed_eq (StarAlgebra.continuous_starHom ψ).norm continuous_norm
    | ih a => rw [CStarSeminorm.liftNonUnital_toCompletion, q.norm_toCompletion]; rfl
  have hψ_inj : Function.Injective ψ := (AddMonoidHomClass.isometry_of_norm ψ hψ_norm).injective
  have hcompP : ψ ∘ (fun v ↦ q.toCompletion (genP E v)) = P := by ext v; simp [ψ]
  have hcompS : ψ ∘ (fun e ↦ q.toCompletion (genS E e)) = S := by ext e; simp [ψ]
  rw [ckSeminorms, Set.mem_ofPred_eq]
  refine IsCuntzKriegerFamily.of_injective hψ_inj ?_; rw [hcompP, hcompS]; have := hE; exact hCK
/-- Universal property of $C^*(E)$ for a row-finite directed graph `E`: every Cuntz–Krieger
$E$-family `(P, S)` in `B` induces `E.CStarAlgebra →⋆ₙₐ[ℂ] B` sending `E.p v ↦ P v` and
`E.s e ↦ S e`. -/
noncomputable def liftCK {E : DirectedGraph.{u}} (hE : E.IsRowFinite) {B : Type w}
    [NonUnitalCStarAlgebra B] {P : E.Vertex → B} {S : E.Edge → B}
    (hCK : E.IsCuntzKriegerFamily P S) : E.CStarAlgebra →⋆ₙₐ[ℂ] B :=
  liftToCStar E (freeEval E P S) fun a ↦ by
    have hmem := ofStarHom_freeEval_mem_ckSeminorms hE hCK
    simpa [envelopingGraphSeminorm] using CStarSeminorm.le_csSup (bddAbove_ckSeminorms E) hmem a
@[simp, grind =] theorem liftCK_p {E : DirectedGraph.{u}} (hE : E.IsRowFinite) {B : Type w}
    [NonUnitalCStarAlgebra B] {P : E.Vertex → B} {S : E.Edge → B}
    (hCK : E.IsCuntzKriegerFamily P S) (v : E.Vertex) : E.liftCK hE hCK (E.p v) = P v := by
  rw [liftCK, p, liftToCStar_toCStarAlgebra, freeEval_genP]
@[simp, grind =] theorem liftCK_s {E : DirectedGraph.{u}} (hE : E.IsRowFinite) {B : Type w}
    [NonUnitalCStarAlgebra B] {P : E.Vertex → B} {S : E.Edge → B}
    (hCK : E.IsCuntzKriegerFamily P S) (e : E.Edge) : E.liftCK hE hCK (E.s e) = S e := by
  rw [liftCK, s, liftToCStar_toCStarAlgebra, freeEval_genS]
@[simp, grind =] theorem liftCK_pathElem {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {B : Type w} [NonUnitalCStarAlgebra B] {P : E.Vertex → B} {S : E.Edge → B}
    (hCK : E.IsCuntzKriegerFamily P S) (μ : E.Path) :
    E.liftCK hE hCK (E.pathElem μ) = E.ckPath P S μ := by
  induction μ using Path.inductionOn with
  | vertex v => rw [pathElem_vertex, ckPath_vertex, liftCK_p]
  | cons e μ' h ih => rw [pathElem_cons, ckPath_cons, map_mul, liftCK_s, ih]

/-- Two nonunital $*$-homomorphisms out of $C^*(E)$ agree whenever they agree on all `E.p v` and
all `E.s e`. -/
@[ext]
theorem cstarAlgebra_hom_ext {E : DirectedGraph.{u}} {B : Type w} [NonUnitalCStarAlgebra B]
    {φ ψ : E.CStarAlgebra →⋆ₙₐ[ℂ] B}
    (hp : ∀ v : E.Vertex, φ (E.p v) = ψ (E.p v))
    (hs : ∀ e : E.Edge, φ (E.s e) = ψ (E.s e)) : φ = ψ := by
  have hcomp : (φ.comp (castToCStar E)).comp (envelopingGraphSeminorm E).toCompletion =
      (ψ.comp (castToCStar E)).comp (envelopingGraphSeminorm E).toCompletion := by
    ext a; induction a using freeNonUnital_induction with
    | p v => exact hp v | s e => exact hs e | zero => simp
    | add _ _ ih₁ ih₂ =>
      simp only [NonUnitalStarAlgHom.comp_apply, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
    | mul _ _ ih₁ ih₂ =>
      simp only [NonUnitalStarAlgHom.comp_apply, map_mul] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
    | smul c _ ih => simp only [NonUnitalStarAlgHom.comp_apply, map_smul] at ih ⊢; rw [ih]
    | star_ _ ih => simp only [NonUnitalStarAlgHom.comp_apply, map_star] at ih ⊢; rw [ih]
  exact NonUnitalStarAlgHom.ext fun x ↦ DFunLike.congr_fun (CStarSeminorm.starAlgHom_ext hcomp) x
/-- Uniqueness of the universal morphism `E.liftCK hE hCK`. -/
theorem liftCK_unique {E : DirectedGraph.{u}} (hE : E.IsRowFinite) {B : Type w}
    [NonUnitalCStarAlgebra B] {P : E.Vertex → B} {S : E.Edge → B}
    (hCK : E.IsCuntzKriegerFamily P S) {φ : E.CStarAlgebra →⋆ₙₐ[ℂ] B}
    (hp : ∀ v : E.Vertex, φ (E.p v) = P v) (hs : ∀ e : E.Edge, φ (E.s e) = S e) :
    φ = E.liftCK hE hCK :=
  cstarAlgebra_hom_ext (fun v ↦ (hp v).trans (E.liftCK_p hE hCK v).symm)
    (fun e ↦ (hs e).trans (E.liftCK_s hE hCK e).symm)
/-- The canonical dense $*$-subalgebra core $\mathrm{span}_{\mathbb{C}}\{s_\mu s_\nu^* :
\mu, \nu \in E^*,\, s(\mu) = s(\nu)\}$ inside $C^*(E)$. -/
noncomputable def coreSpan (E : DirectedGraph.{u}) : Submodule ℂ E.CStarAlgebra :=
  Submodule.span ℂ
    {x : E.CStarAlgebra | ∃ (μ ν : E.Path), μ.source = ν.source ∧
      E.pathElem μ * star (E.pathElem ν) = x}
theorem coreSpan_def (E : DirectedGraph.{u}) :
    E.coreSpan = Submodule.span ℂ
      {x : E.CStarAlgebra | ∃ (μ ν : E.Path), μ.source = ν.source ∧
        E.pathElem μ * star (E.pathElem ν) = x} := by rfl
theorem pathElem_mul_star_mem_coreSpan (E : DirectedGraph.{u}) {μ ν : E.Path}
    (h : μ.source = ν.source) : E.pathElem μ * star (E.pathElem ν) ∈ E.coreSpan :=
  Submodule.subset_span ⟨μ, ν, h, rfl⟩
/-- The nonunital $*$-subalgebra generated by `E.p` and `E.s` is norm-dense in $C^*(E)$. -/
theorem topologicalClosure_adjoin_p_s (E : DirectedGraph.{u}) :
    (NonUnitalStarAlgebra.adjoin ℂ (Set.range E.p ∪ Set.range E.s)).topologicalClosure = ⊤ := by
  have hrange : (toCStarAlgebra E).range =
      NonUnitalStarAlgebra.adjoin ℂ (Set.range E.p ∪ Set.range E.s) := by
    apply le_antisymm
    · intro x hx; rw [NonUnitalStarAlgHom.mem_range] at hx; obtain ⟨a, rfl⟩ := hx
      induction a using freeNonUnital_induction with
      | p v => exact NonUnitalStarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨v, rfl⟩)
      | s e => exact NonUnitalStarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨e, rfl⟩)
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
      | mul _ _ ih₁ ih₂ => rw [map_mul]; exact mul_mem ih₁ ih₂
      | smul c _ ih => rw [map_smul]; exact SMulMemClass.smul_mem c ih
      | star_ _ ih => rw [map_star]; exact star_mem ih
    · rw [NonUnitalStarAlgebra.adjoin_le_iff]
      rintro _ (⟨v, rfl⟩ | ⟨e, rfl⟩); exacts [⟨genP E v, rfl⟩, ⟨genS E e, rfl⟩]
  apply SetLike.coe_injective
  change closure (NonUnitalStarAlgebra.adjoin ℂ (Set.range E.p ∪ Set.range E.s) :
      Set E.CStarAlgebra) = Set.univ
  rw [← SetLike.coe_set_eq.mpr hrange, NonUnitalStarAlgHom.coe_range]
  exact (denseRange_toCStarAlgebra E).closure_range
/-- For a row-finite directed graph `E`, `E.coreSpan` is norm-dense in $C^*(E)$. -/
theorem dense_coreSpan (E : DirectedGraph.{u}) (hE : E.IsRowFinite) :
    Dense (E.coreSpan : Set E.CStarAlgebra) := by
  have hset : (E.coreSpan : Set E.CStarAlgebra) =
      (NonUnitalStarAlgebra.adjoin ℂ (Set.range E.p ∪ Set.range E.s) : Set E.CStarAlgebra) :=
    SetLike.coe_set_eq.mpr ((E.isCuntzKriegerFamily_p_s hE).adjoin_p_s_eq_span hE).symm
  rw [hset, dense_iff_closure_eq]; exact SetLike.coe_set_eq.mpr E.topologicalClosure_adjoin_p_s
end UniversalAlgebra

/-! ### 4. Boundary-Path Representation on $\ell^2(\partial E^*)$ and Nonvanishing -/

section BoundaryRepresentation

private noncomputable def partialPullbackLp {ι : Type*} (p : ι → Prop)
    (g : ∀ x, p x → ι) (hg : ∀ x₁ h₁ x₂ h₂, g x₁ h₁ = g x₂ h₂ → x₁ = x₂) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  let fn (ξ : ι → ℂ) (x : ι) : ℂ :=
    @dite _ (p x) (Classical.propDecidable _) (fun h ↦ ξ (g x h)) (fun _ ↦ 0)
  have hsum (ξ : lp (fun _ : ι ↦ ℂ) 2) (s : Finset ι) :
      ∑ x ∈ s, ‖fn ξ x‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖ξ‖ ^ (2 : ℝ≥0∞).toReal := by
    classical
    let s' := s.filter p
    have h1 : ∑ x ∈ s, ‖fn ξ x‖ ^ (2 : ℝ≥0∞).toReal = ∑ x ∈ s', ‖fn ξ x‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [← Finset.sum_filter_add_sum_filter_not s p]
      have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ p x), ‖fn ξ x‖ ^ (2 : ℝ≥0∞).toReal = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [fn, dite_eq_right (Finset.mem_filter.mp hx).2]
      rw [h0, add_zero]
    have h2 : ∑ x ∈ s', ‖fn ξ x‖ ^ (2 : ℝ≥0∞).toReal =
        ∑ y ∈ s'.attach,
          ‖ξ (g y.val (Finset.mem_filter.mp y.property).2)‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [← Finset.sum_attach s' fun x ↦ ‖fn ξ x‖ ^ (2 : ℝ≥0∞).toReal]
      exact Finset.sum_congr rfl fun y _ ↦ by
        simp [fn, dite_eq_left (Finset.mem_filter.mp y.property).2]
    have h3 : ∑ y ∈ s'.attach,
          ‖ξ (g y.val (Finset.mem_filter.mp y.property).2)‖ ^ (2 : ℝ≥0∞).toReal ≤
        ∑ z ∈ s'.attach.image (fun y ↦ g y.val (Finset.mem_filter.mp y.property).2),
          ‖ξ z‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [Finset.sum_image]; exact fun y₁ _ y₂ _ heq ↦ Subtype.ext (hg _ _ _ _ heq)
    rw [h1, h2]; exact h3.trans (lp.sum_rpow_le_norm_rpow (by norm_num) ξ _)
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fn ξ, memℓp_gen' fun s ↦ by simpa using hsum ξ s⟩
      map_add' := fun _ _ ↦ by
        ext x; simp only [FunLike.coe_add, Pi.add_apply]; by_cases h : p x <;> simp [fn, h]
      map_smul' := fun _ _ ↦ by
        ext x; simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
        by_cases h : p x <;> simp [fn, h] }
    1 fun ξ ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg ξ) (hsum ξ)

private lemma partialPullbackLp_apply_pos {ι : Type*} {p : ι → Prop}
    {g : ∀ x, p x → ι} (hg : ∀ x₁ h₁ x₂ h₂, g x₁ h₁ = g x₂ h₂ → x₁ = x₂)
    (ξ : lp (fun _ : ι ↦ ℂ) 2) {x : ι} (hx : p x) :
    partialPullbackLp p g hg ξ x = ξ (g x hx) := by
  change @dite _ (p x) (Classical.propDecidable _) (fun h ↦ ξ (g x h)) (fun _ ↦ 0) = ξ (g x hx)
  rw [dite_eq_left hx]

private lemma partialPullbackLp_apply_neg {ι : Type*} {p : ι → Prop}
    {g : ∀ x, p x → ι} (hg : ∀ x₁ h₁ x₂ h₂, g x₁ h₁ = g x₂ h₂ → x₁ = x₂)
    (ξ : lp (fun _ : ι ↦ ℂ) 2) {x : ι} (hx : ¬ p x) :
    partialPullbackLp p g hg ξ x = 0 := by
  change @dite _ (p x) (Classical.propDecidable _) (fun h ↦ ξ (g x h)) (fun _ ↦ 0) = 0
  rw [dite_eq_right hx]

private noncomputable def tailIfEdge {E : DirectedGraph.{u}} (e : E.Edge) :
    E.BoundaryPath → Option E.BoundaryPath
  | .inl ⟨⟨_, _, .vertex _⟩, _⟩ => none
  | .inl ⟨⟨_, s, .cons f μ'⟩, hsrc⟩ =>
    @dite _ (f = e) (Classical.propDecidable _)
      (fun _ ↦ some (.inl ⟨⟨E.source f, s, μ'⟩, hsrc⟩)) (fun _ ↦ none)
  | .inr ω => @dite _ (ω.val 0 = e) (Classical.propDecidable _)
      (fun _ ↦ some (.inr ω.tail)) (fun _ ↦ none)

private lemma tailIfEdge_prepend {E : DirectedGraph.{u}} (e : E.Edge) (ω : E.BoundaryPath)
    (h : E.source e = ω.range) : tailIfEdge e (BoundaryPath.prepend e ω h) = some ω := by
  cases ω with
  | inl μ =>
    rcases μ with ⟨⟨r, s, raw⟩, hsrc⟩; have hr : E.source e = r := h; subst hr
    change @dite _ (e = e) (Classical.propDecidable _)
      (fun _ ↦ some (Sum.inl ⟨⟨E.source e, s, raw⟩, hsrc⟩ : E.BoundaryPath)) (fun _ ↦ none) =
      some (Sum.inl ⟨⟨E.source e, s, raw⟩, hsrc⟩ : E.BoundaryPath)
    rw [dite_eq_left rfl]
  | inr ω =>
    have h' : E.source e = ω.range := h
    change tailIfEdge e (Sum.inr (InfinitePath.prepend e ω h')) = some (Sum.inr ω)
    dsimp [tailIfEdge]
    change @dite _ (e = e) (Classical.propDecidable _)
      (fun _ ↦ some (Sum.inr (InfinitePath.prepend e ω h').tail)) (fun _ ↦ none) = some (Sum.inr ω)
    rw [dite_eq_left rfl, InfinitePath.tail_prepend]

private lemma tailIfEdge_eq_some_iff {E : DirectedGraph.{u}} {e : E.Edge} {η ω : E.BoundaryPath} :
    tailIfEdge e η = some ω ↔ ∃ h : E.source e = ω.range, BoundaryPath.prepend e ω h = η := by
  constructor
  · intro htail; cases η with
    | inl μ =>
      rcases μ with ⟨⟨r, s, raw⟩, hsrc⟩
      cases raw with
      | vertex v => simp [tailIfEdge] at htail
      | cons f μ' =>
        simp only [tailIfEdge] at htail; by_cases hfe : f = e
        · rw [dite_eq_left hfe] at htail; cases htail; subst hfe; exact ⟨rfl, rfl⟩
        · rw [dite_eq_right hfe] at htail; cases htail
    | inr η' =>
      simp only [tailIfEdge] at htail; by_cases h0 : η'.val 0 = e
      · rw [dite_eq_left h0] at htail; cases htail
        refine ⟨by rw [BoundaryPath.range_inr, InfinitePath.range_tail, h0], congrArg Sum.inr ?_⟩
        ext n; cases n with | zero => exact h0.symm | succ m => rfl
      · rw [dite_eq_right h0] at htail; cases htail
  · rintro ⟨h, rfl⟩; exact tailIfEdge_prepend e ω h

private lemma tailIfEdge_inj {E : DirectedGraph.{u}} {e : E.Edge} {η₁ η₂ ω : E.BoundaryPath}
    (h₁ : tailIfEdge e η₁ = some ω) (h₂ : tailIfEdge e η₂ = some ω) : η₁ = η₂ := by
  obtain ⟨_, rfl⟩ := tailIfEdge_eq_some_iff.mp h₁
  obtain ⟨_, rfl⟩ := tailIfEdge_eq_some_iff.mp h₂; rfl

/-- Orthogonal projection `P_v` on $\ell^2(\partial E^*)$ onto boundary paths with range `v`. -/
noncomputable def boundaryProj (E : DirectedGraph.{u}) (v : E.Vertex) :
    lp (fun _ : E.BoundaryPath ↦ ℂ) 2 →L[ℂ] lp (fun _ : E.BoundaryPath ↦ ℂ) 2 :=
  partialPullbackLp (fun ω : E.BoundaryPath ↦ ω.range = v) (fun ω _ ↦ ω) fun _ _ _ _ h ↦ h

@[simp] theorem boundaryProj_apply_of_range_eq {E : DirectedGraph.{u}} {v : E.Vertex}
    (ξ : lp (fun _ : E.BoundaryPath ↦ ℂ) 2) {ω : E.BoundaryPath} (h : ω.range = v) :
    E.boundaryProj v ξ ω = ξ ω := partialPullbackLp_apply_pos _ ξ h

@[simp] theorem boundaryProj_apply_of_range_ne {E : DirectedGraph.{u}} {v : E.Vertex}
    (ξ : lp (fun _ : E.BoundaryPath ↦ ℂ) 2) {ω : E.BoundaryPath} (h : ω.range ≠ v) :
    E.boundaryProj v ξ ω = 0 := partialPullbackLp_apply_neg _ ξ h

/-- Partial-isometry shift operator `S_e` on $\ell^2(\partial E^*)$ prepending `e`. -/
noncomputable def boundaryShift (E : DirectedGraph.{u}) (e : E.Edge) :
    lp (fun _ : E.BoundaryPath ↦ ℂ) 2 →L[ℂ] lp (fun _ : E.BoundaryPath ↦ ℂ) 2 :=
  partialPullbackLp (fun η : E.BoundaryPath ↦ (tailIfEdge e η).isSome)
    (fun η h ↦ (tailIfEdge e η).get h)
    fun _ h₁ _ h₂ heq ↦ tailIfEdge_inj (Option.some_get h₁).symm (heq ▸ (Option.some_get h₂).symm)

@[simp] theorem boundaryShift_apply_prepend {E : DirectedGraph.{u}} {e : E.Edge}
    (ξ : lp (fun _ : E.BoundaryPath ↦ ℂ) 2) (ω : E.BoundaryPath) (h : E.source e = ω.range) :
    E.boundaryShift e ξ (BoundaryPath.prepend e ω h) = ξ ω := by
  have hs : (tailIfEdge e (BoundaryPath.prepend e ω h)).isSome = true := by
    rw [tailIfEdge_prepend]; rfl
  rw [boundaryShift, partialPullbackLp_apply_pos _ ξ hs]
  exact congrArg ξ (Option.some.inj ((Option.some_get hs).trans (tailIfEdge_prepend e ω h)))

theorem boundaryShift_apply_of_not_prepend {E : DirectedGraph.{u}} {e : E.Edge}
    (ξ : lp (fun _ : E.BoundaryPath ↦ ℂ) 2) {η : E.BoundaryPath}
    (h : ¬ ∃ (ω : E.BoundaryPath) (hr : E.source e = ω.range), BoundaryPath.prepend e ω hr = η) :
    E.boundaryShift e ξ η = 0 := by
  have hs : ¬ (tailIfEdge e η).isSome = true := by
    intro hsome; obtain ⟨ω, hω⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hr, hprep⟩ := tailIfEdge_eq_some_iff.mp hω; exact h ⟨ω, hr, hprep⟩
  exact partialPullbackLp_apply_neg _ ξ hs

private noncomputable def boundaryShiftAdj (E : DirectedGraph.{u}) (e : E.Edge) :
    lp (fun _ : E.BoundaryPath ↦ ℂ) 2 →L[ℂ] lp (fun _ : E.BoundaryPath ↦ ℂ) 2 :=
  partialPullbackLp (fun ω : E.BoundaryPath ↦ E.source e = ω.range)
    (fun ω h ↦ BoundaryPath.prepend e ω h) fun _ _ _ _ h ↦ BoundaryPath.prepend_injective h

private lemma star_boundaryShift_eq (E : DirectedGraph.{u}) (e : E.Edge) :
    star (E.boundaryShift e) = boundaryShiftAdj E e := by
  symm; change boundaryShiftAdj E e = ContinuousLinearMap.adjoint (E.boundaryShift e)
  rw [ContinuousLinearMap.eq_adjoint_iff]; intro ζ ξ
  change (∑' ω, ⟪boundaryShiftAdj E e ζ ω, ξ ω⟫_ℂ) = ∑' η, ⟪ζ η, E.boundaryShift e ξ η⟫_ℂ
  have hi_h : ∀ ω : Function.support (fun ω ↦ ⟪boundaryShiftAdj E e ζ ω, ξ ω⟫_ℂ),
      E.source e = ω.val.range := fun ⟨ω, hω⟩ ↦ by
    by_contra hne; apply hω; change ⟪boundaryShiftAdj E e ζ ω, ξ ω⟫_ℂ = 0
    dsimp only [boundaryShiftAdj]; rw [partialPullbackLp_apply_neg _ ζ hne, inner_zero_left]
  refine (tsum_eq_tsum_of_ne_zero_bij (fun ω ↦ BoundaryPath.prepend e ω.val (hi_h ω))
    (fun _ _ h ↦ Subtype.ext (BoundaryPath.prepend_injective h)) (fun η hη ↦ ?_) fun ω ↦ ?_).symm
  · by_cases hex : ∃ (ω : E.BoundaryPath) (hr : E.source e = ω.range),
        BoundaryPath.prepend e ω hr = η
    · obtain ⟨ω, hr, rfl⟩ := hex; refine ⟨⟨ω, ?_⟩, rfl⟩
      change ⟪boundaryShiftAdj E e ζ ω, ξ ω⟫_ℂ ≠ 0; dsimp only [boundaryShiftAdj]
      rw [partialPullbackLp_apply_pos _ ζ hr]; simpa [boundaryShift_apply_prepend] using hη
    · exfalso; apply hη; simp [E.boundaryShift_apply_of_not_prepend ξ hex]
  · dsimp only [boundaryShiftAdj]
    rw [E.boundaryShift_apply_prepend ξ ω.val (hi_h ω), partialPullbackLp_apply_pos _ ζ (hi_h ω)]

@[simp] theorem star_boundaryShift_apply_of_eq {E : DirectedGraph.{u}} {e : E.Edge}
    (ζ : lp (fun _ : E.BoundaryPath ↦ ℂ) 2) {ω : E.BoundaryPath} (h : E.source e = ω.range) :
    (star (E.boundaryShift e)) ζ ω = ζ (BoundaryPath.prepend e ω h) := by
  rw [star_boundaryShift_eq]; exact partialPullbackLp_apply_pos _ ζ h

@[simp] theorem star_boundaryShift_apply_of_ne {E : DirectedGraph.{u}} {e : E.Edge}
    (ζ : lp (fun _ : E.BoundaryPath ↦ ℂ) 2) {ω : E.BoundaryPath} (h : E.source e ≠ ω.range) :
    (star (E.boundaryShift e)) ζ ω = 0 := by
  rw [star_boundaryShift_eq]; exact partialPullbackLp_apply_neg _ ζ h

/-- For a row-finite graph `E`, `(E.boundaryProj, E.boundaryShift)` is a Cuntz–Krieger $E$-family
in $\mathcal{B}(\ell^2(\partial E^*))$. -/
theorem isCuntzKriegerFamily_boundary (E : DirectedGraph.{u}) (hE : E.IsRowFinite) :
    E.IsCuntzKriegerFamily E.boundaryProj E.boundaryShift := by
  classical
  rw [isCuntzKriegerFamily_iff_inFinset hE]
  refine ⟨fun v ↦ ⟨?_, ?_⟩, fun v w hvw ↦ ?_, fun e ↦ ?_, fun v hv ↦ ?_⟩
  · ext ξ ω; change (E.boundaryProj v (E.boundaryProj v ξ)) ω = E.boundaryProj v ξ ω
    by_cases h : ω.range = v <;> simp [h]
  · rw [isSelfAdjoint_iff]; symm
    change E.boundaryProj v = ContinuousLinearMap.adjoint (E.boundaryProj v)
    rw [ContinuousLinearMap.eq_adjoint_iff]; intro ξ ζ
    change (∑' ω, ⟪E.boundaryProj v ξ ω, ζ ω⟫_ℂ) = ∑' ω, ⟪ξ ω, E.boundaryProj v ζ ω⟫_ℂ
    exact tsum_congr fun ω ↦ by by_cases h : ω.range = v <;> simp [h]
  · ext ξ ω; change (E.boundaryProj v (E.boundaryProj w ξ)) ω = 0
    by_cases hv : ω.range = v
    · rw [E.boundaryProj_apply_of_range_eq _ hv, E.boundaryProj_apply_of_range_ne _ (hv ▸ hvw)]
    · rw [E.boundaryProj_apply_of_range_ne _ hv]
  · ext ξ ω
    change (star (E.boundaryShift e) (E.boundaryShift e ξ)) ω = E.boundaryProj (E.source e) ξ ω
    by_cases h : E.source e = ω.range
    · rw [E.star_boundaryShift_apply_of_eq _ h, E.boundaryShift_apply_prepend _ _ h,
        E.boundaryProj_apply_of_range_eq _ h.symm]
    · rw [E.star_boundaryShift_apply_of_ne _ h, E.boundaryProj_apply_of_range_ne _ (Ne.symm h)]
  · ext ζ η; change E.boundaryProj v ζ η =
      (∑ e ∈ E.inFinset hE v, E.boundaryShift e * star (E.boundaryShift e)) ζ η
    rw [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
    by_cases hη : η.range = v
    · rw [E.boundaryProj_apply_of_range_eq _ hη]
      obtain ⟨e₀, ω₀, h₀, hr₀, hη_eq⟩ := BoundaryPath.exists_prepend_of_not_isSource (hη ▸ hv)
      rw [← Finset.add_sum_erase _ _ (mem_inFinset_iff.mpr (hr₀.trans hη))]
      have hterm₀ : (E.boundaryShift e₀ * star (E.boundaryShift e₀)) ζ η = ζ η := by
        calc E.boundaryShift e₀ ((star (E.boundaryShift e₀)) ζ) η
            = E.boundaryShift e₀ ((star (E.boundaryShift e₀)) ζ)
                (BoundaryPath.prepend e₀ ω₀ h₀) := by rw [hη_eq]
          _ = (star (E.boundaryShift e₀)) ζ ω₀ := E.boundaryShift_apply_prepend _ ω₀ h₀
          _ = ζ (BoundaryPath.prepend e₀ ω₀ h₀) := E.star_boundaryShift_apply_of_eq ζ h₀
          _ = ζ η := by rw [← hη_eq]
      have hother : ∑ e ∈ (E.inFinset hE v).erase e₀,
          (E.boundaryShift e * star (E.boundaryShift e)) ζ η = 0 :=
        Finset.sum_eq_zero fun e he ↦ E.boundaryShift_apply_of_not_prepend _ fun ⟨ω, hr, hprep⟩ ↦
          (Finset.mem_erase.mp he).1 (BoundaryPath.eq_of_prepend_eq_prepend (hprep.trans hη_eq))
      rw [hterm₀, hother, add_zero]
    · rw [E.boundaryProj_apply_of_range_ne _ hη]; symm
      refine Finset.sum_eq_zero fun e he ↦ E.boundaryShift_apply_of_not_prepend _ ?_
      rintro ⟨ω, _, hprep⟩; subst hprep; exact hη (by simpa using mem_inFinset_iff.mp he)

/-- Every vertex boundary projection `E.boundaryProj v` is nonzero. -/
theorem boundaryProj_ne_zero (E : DirectedGraph.{u}) (v : E.Vertex) : E.boundaryProj v ≠ 0 := by
  classical
  obtain ⟨ω, hω⟩ := E.exists_boundaryPath_range v; intro hzero
  have h1 : E.boundaryProj v (lp.single 2 ω (1 : ℂ)) ω = 0 := by
    rw [hzero, zero_apply, FunLike.coe_zero, Pi.zero_apply]
  rw [E.boundaryProj_apply_of_range_eq _ hω, lp.single_apply_self] at h1; exact one_ne_zero h1
/-- In $C^*(E)$ for a row-finite graph `E`, every vertex projection `E.p v` is nonzero. -/
theorem p_ne_zero (E : DirectedGraph.{u}) (hE : E.IsRowFinite) (v : E.Vertex) : E.p v ≠ 0 := by
  intro h0; let π := E.liftCK hE (E.isCuntzKriegerFamily_boundary hE)
  exact E.boundaryProj_ne_zero v (by
    calc E.boundaryProj v = π (E.p v) := (E.liftCK_p hE _ v).symm
      _ = 0 := by rw [h0, map_zero])
/-- In $C^*(E)$ for a row-finite graph `E`, every vertex projection satisfies `‖E.p v‖ = 1`. -/
theorem norm_p_eq_one (E : DirectedGraph.{u}) (hE : E.IsRowFinite) (v : E.Vertex) :
    ‖E.p v‖ = 1 := by
  have hpos : 0 < ‖E.p v‖ := norm_pos_iff.mpr (E.p_ne_zero hE v)
  have hsq : ‖E.p v‖ * ‖E.p v‖ = ‖E.p v‖ := by
    rw [← CStarRing.norm_star_mul_self, (E.isStarProjection_p v).isSelfAdjoint.star_eq,
      (E.isStarProjection_p v).isIdempotentElem.eq]
  exact mul_right_cancel₀ hpos.ne' (hsq.trans (one_mul ‖E.p v‖).symm)
/-- In $C^*(E)$ for a row-finite graph `E`, every path element `E.pathElem μ` is nonzero. -/
theorem pathElem_ne_zero (E : DirectedGraph.{u}) (hE : E.IsRowFinite) (μ : E.Path) :
    E.pathElem μ ≠ 0 := by
  intro h0; have hp : E.p μ.source = 0 := by
    rw [← (E.isCuntzKriegerFamily_p_s hE).star_ckPath_mul_ckPath_self hE μ]
    change star (E.pathElem μ) * E.pathElem μ = 0; rw [h0, mul_zero]
  exact E.p_ne_zero hE μ.source hp
/-- In $C^*(E)$ for a row-finite graph `E`, every edge generator `E.s e` is nonzero. -/
theorem s_ne_zero (E : DirectedGraph.{u}) (hE : E.IsRowFinite) (e : E.Edge) : E.s e ≠ 0 := by
  simpa only [pathElem_single] using E.pathElem_ne_zero hE (.single e)
end BoundaryRepresentation

/-! ### 5. Diagonal Subalgebra $\mathcal{D}(E)$ and Weighted Gauge Actions -/

section DiagonalAndGauge

/-- The commutative diagonal $C^*$-subalgebra $\mathcal{D}(E) \subseteq C^*(E)$ generated by all
path range projections $\{s_\mu s_\mu^* : \mu \in E^*\}$. -/
noncomputable def diagonal (E : DirectedGraph.{u}) : NonUnitalStarSubalgebra ℂ E.CStarAlgebra :=
  (NonUnitalStarAlgebra.adjoin ℂ
    (Set.range fun μ : E.Path ↦ E.pathElem μ * star (E.pathElem μ))).topologicalClosure
theorem diagonal_def (E : DirectedGraph.{u}) :
    E.diagonal = (NonUnitalStarAlgebra.adjoin ℂ
      (Set.range fun μ : E.Path ↦ E.pathElem μ * star (E.pathElem μ))).topologicalClosure := by rfl
instance isClosed_diagonal (E : DirectedGraph.{u}) : IsClosed (E.diagonal : Set E.CStarAlgebra) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _
theorem pathElem_mul_star_mem_diagonal (E : DirectedGraph.{u}) (μ : E.Path) :
    E.pathElem μ * star (E.pathElem μ) ∈ E.diagonal :=
  NonUnitalStarSubalgebra.le_topologicalClosure _ (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨μ, rfl⟩)
theorem p_mem_diagonal (E : DirectedGraph.{u}) (v : E.Vertex) : E.p v ∈ E.diagonal := by
  have h : E.p v = E.pathElem (.vertex v) * star (E.pathElem (.vertex v)) := by
    rw [pathElem_vertex, (E.isStarProjection_p v).isSelfAdjoint.star_eq,
      (E.isStarProjection_p v).isIdempotentElem.eq]
  rw [h]; exact E.pathElem_mul_star_mem_diagonal (.vertex v)

/-- For a row-finite graph `E`, `E.diagonal` coincides with the norm closure of
$\mathrm{span}_{\mathbb{C}}\{s_\mu s_\mu^* : \mu \in E^*\}$. -/
theorem coe_diagonal_eq_closure_span (E : DirectedGraph.{u}) (hE : E.IsRowFinite) :
    (E.diagonal : Set E.CStarAlgebra) =
      closure (Submodule.span ℂ
        (Set.range fun μ : E.Path ↦ E.pathElem μ * star (E.pathElem μ)) :
          Set E.CStarAlgebra) := by
  let gens : Set E.CStarAlgebra :=
    Set.range fun μ : E.Path ↦ E.pathElem μ * star (E.pathElem μ)
  have hcoe : (NonUnitalStarAlgebra.adjoin ℂ gens).toSubmodule = Submodule.span ℂ gens := by
    refine span_eq_adjoin_of_mul_star gens gens Submodule.subset_span
      (Submodule.span_le.mpr (NonUnitalStarAlgebra.subset_adjoin ℂ gens)) ?_ ?_
    · rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩; dsimp only
      rcases Path.isPrefix_or_isPrefix_or_not_exists_common_ext μ ν with h | h | hno
      · change (E.ckPath E.p E.s μ * star (E.ckPath E.p E.s μ)) *
          (E.ckPath E.p E.s ν * star (E.ckPath E.p E.s ν)) ∈ _
        rw [(E.isCuntzKriegerFamily_p_s hE).ckPath_mul_star_mul_ckPath_mul_star_of_isPrefix hE h]
        exact Submodule.subset_span ⟨ν, rfl⟩
      · change (E.ckPath E.p E.s μ * star (E.ckPath E.p E.s μ)) *
          (E.ckPath E.p E.s ν * star (E.ckPath E.p E.s ν)) ∈ _
        rw [(E.isCuntzKriegerFamily_p_s hE).commute_ckPath_mul_star hE μ ν,
          (E.isCuntzKriegerFamily_p_s hE).ckPath_mul_star_mul_ckPath_mul_star_of_isPrefix hE h]
        exact Submodule.subset_span ⟨μ, rfl⟩
      · change (E.ckPath E.p E.s μ * star (E.ckPath E.p E.s μ)) *
          (E.ckPath E.p E.s ν * star (E.ckPath E.p E.s ν)) ∈ _
        rw [(E.isCuntzKriegerFamily_p_s hE).ckPath_mul_star_mul_ckPath_mul_star_eq_zero hE μ ν
          (fun h ↦ hno ⟨ν, h, Path.IsPrefix.refl ν⟩) (fun h ↦ hno ⟨μ, Path.IsPrefix.refl μ, h⟩)]
        exact Submodule.zero_mem _
    · rintro _ ⟨μ, rfl⟩; rw [star_mul, star_star]; exact Submodule.subset_span ⟨μ, rfl⟩
  have hcoe' : (NonUnitalStarAlgebra.adjoin ℂ gens : Set E.CStarAlgebra) =
      (Submodule.span ℂ gens : Set E.CStarAlgebra) := SetLike.coe_set_eq.mpr hcoe
  rw [diagonal_def]
  change closure (NonUnitalStarAlgebra.adjoin ℂ gens : Set E.CStarAlgebra) =
    closure (Submodule.span ℂ gens : Set E.CStarAlgebra)
  rw [hcoe']

/-- For a row-finite graph `E`, the diagonal subalgebra `E.diagonal` is commutative. -/
theorem mul_comm_of_mem_diagonal (E : DirectedGraph.{u}) (hE : E.IsRowFinite)
    {x y : E.CStarAlgebra} (hx : x ∈ E.diagonal) (hy : y ∈ E.diagonal) : x * y = y * x := by
  let gens : Set E.CStarAlgebra := Set.range fun μ : E.Path ↦ E.pathElem μ * star (E.pathElem μ)
  let M : Submodule ℂ E.CStarAlgebra := Submodule.span ℂ gens
  have hM_gen : ∀ a ∈ M, ∀ b ∈ gens, a * b = b * a := fun a ha b hb ↦ by
    induction ha using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨μ, rfl⟩; rcases hb with ⟨ν, rfl⟩
      exact (E.isCuntzKriegerFamily_p_s hE).commute_ckPath_mul_star hE μ ν
    | zero => rw [zero_mul, mul_zero]
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
    | smul c _ _ ih => rw [smul_mul_assoc, mul_smul_comm, ih]
  have hM_M : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a := fun a ha b hb ↦ by
    induction hb using Submodule.span_induction with
    | mem v hv => exact hM_gen a ha v hv
    | zero => rw [mul_zero, zero_mul]
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | smul c _ _ ih => rw [mul_smul_comm, smul_mul_assoc, ih]
  have hcoe := E.coe_diagonal_eq_closure_span hE
  have hM_diag : ∀ a ∈ M, ∀ z ∈ closure (M : Set E.CStarAlgebra), a * z = z * a := fun a ha z hz ↦
    (isClosed_eq (continuous_const_mul a) (continuous_mul_const a)).closure_subset_iff.mpr
      (fun b hb ↦ hM_M a ha b hb) hz
  exact (isClosed_eq (continuous_mul_const y) (continuous_const_mul y)).closure_subset_iff.mpr
    (fun a ha ↦ hM_diag a ha y (hcoe ▸ hy)) (hcoe ▸ hx)

/-- For a row-finite graph `E`, `E.diagonal` satisfies `IsMulCommutative`. -/
theorem isMulCommutative_diagonal (E : DirectedGraph.{u}) (hE : E.IsRowFinite) :
    IsMulCommutative E.diagonal :=
  ⟨⟨fun x y ↦ Subtype.ext (E.mul_comm_of_mem_diagonal hE x.property y.property)⟩⟩

private noncomputable def freeGaugeWordEnd (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) : FreeWord E →⋆ₐ[ℂ] FreeWord E :=
  TauCeti.StarPolynomial.lift
    (Sum.elim (fun v ↦ TauCeti.StarPolynomial.X (.inl v))
      (fun e ↦ ((z ^ f e : Circle) : ℂ) • TauCeti.StarPolynomial.X (.inr e)))

private lemma freeGaugeWordEnd_mem_freeNonUnital (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) {x : FreeWord E}
    (hx : x ∈ NonUnitalStarAlgebra.adjoin ℂ
      (Set.range (TauCeti.StarPolynomial.X (R := ℂ) (ι := E.Vertex ⊕ E.Edge)))) :
    freeGaugeWordEnd E f z x ∈ NonUnitalStarAlgebra.adjoin ℂ
      (Set.range (TauCeti.StarPolynomial.X (R := ℂ) (ι := E.Vertex ⊕ E.Edge))) := by
  induction hx using NonUnitalStarAlgebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩; cases i with
    | inl v =>
      simp only [freeGaugeWordEnd, TauCeti.StarPolynomial.lift_X, Sum.elim_inl]
      exact NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨Sum.inl v, rfl⟩
    | inr e =>
      simp only [freeGaugeWordEnd, TauCeti.StarPolynomial.lift_X, Sum.elim_inr]
      exact SMulMemClass.smul_mem ((z ^ f e : Circle) : ℂ)
        (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨Sum.inr e, rfl⟩)
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
  | zero => rw [map_zero]; exact zero_mem _
  | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact mul_mem ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact SMulMemClass.smul_mem c ih
  | star _ _ ih => rw [map_star]; exact star_mem ih

private noncomputable def freeNonUnitalGaugeHom (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) : FreeNonUnital E →⋆ₙₐ[ℂ] FreeNonUnital E where
  toFun a := ⟨freeGaugeWordEnd E f z a.val, freeGaugeWordEnd_mem_freeNonUnital E f z a.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)
  map_smul' c a := Subtype.ext (map_smul _ c a.val)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)
  map_star' a := Subtype.ext (map_star _ a.val)

@[simp] private lemma freeNonUnitalGaugeHom_genP (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) (v : E.Vertex) : freeNonUnitalGaugeHom E f z (genP E v) = genP E v := by
  ext1; simp [freeNonUnitalGaugeHom, freeGaugeWordEnd, genP]
@[simp] private lemma freeNonUnitalGaugeHom_genS (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) (e : E.Edge) :
    freeNonUnitalGaugeHom E f z (genS E e) = ((z ^ f e : Circle) : ℂ) • genS E e := by
  ext1; simp [freeNonUnitalGaugeHom, freeGaugeWordEnd, genS]

private lemma circle_star_mul_coe (u : Circle) : star (u : ℂ) * (u : ℂ) = 1 := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
private lemma circle_coe_mul_star (u : Circle) : (u : ℂ) * star (u : ℂ) = 1 := by
  rw [mul_comm, circle_star_mul_coe]

private lemma comp_freeNonUnitalGaugeHom_mem_ckSeminorms (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) {q : CStarSeminorm (FreeNonUnital E)} (hq : q ∈ ckSeminorms E) :
    q.comp (freeNonUnitalGaugeHom E f z) ∈ ckSeminorms E := by
  let φz := freeNonUnitalGaugeHom E f z; let q' := q.comp φz
  let ψ : q'.Completion →⋆ₙₐ[ℂ] q.Completion :=
    q'.liftNonUnital (q.toCompletion.comp φz) fun a ↦ by
      rw [NonUnitalStarAlgHom.comp_apply, CStarSeminorm.norm_toCompletion, CStarSeminorm.comp_apply]
  have hψ_norm : ∀ x : q'.Completion, ‖ψ x‖ = ‖x‖ := fun x ↦ by
    induction x using q'.completion_induction_on with
    | hclosed => exact isClosed_eq (StarAlgebra.continuous_starHom ψ).norm continuous_norm
    | ih a => rw [CStarSeminorm.liftNonUnital_toCompletion, NonUnitalStarAlgHom.comp_apply,
        q.norm_toCompletion, q'.norm_toCompletion]; rfl
  have hψ_inj : Function.Injective ψ := (AddMonoidHomClass.isometry_of_norm ψ hψ_norm).injective
  have hCK_twist : E.IsCuntzKriegerFamily (fun v ↦ q.toCompletion (genP E v))
      (fun e ↦ ((z ^ f e : Circle) : ℂ) • q.toCompletion (genS E e)) := by
    refine ⟨hq.1, hq.2.1, fun e ↦ ?_, fun v hv ↦ ?_⟩
    · dsimp only
      rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, circle_star_mul_coe, one_smul,
        hq.star_s_mul_s e]
    · dsimp only; rw [hq.p_eq_finsum_s_mul_star_s hv]
      refine finsum_congr fun e ↦ finsum_congr fun _ ↦ ?_
      rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, circle_coe_mul_star, one_smul]
  have hcompP : ψ ∘ (fun v ↦ q'.toCompletion (genP E v)) = fun v ↦ q.toCompletion (genP E v) := by
    ext v; simp [ψ, φz]
  have hcompS : ψ ∘ (fun e ↦ q'.toCompletion (genS E e)) =
      fun e ↦ ((z ^ f e : Circle) : ℂ) • q.toCompletion (genS E e) := by
    ext e; simp [ψ, φz]
  rw [ckSeminorms, Set.mem_ofPred_eq]
  refine IsCuntzKriegerFamily.of_injective hψ_inj ?_; rw [hcompP, hcompS]; exact hCK_twist

private noncomputable def weightedGaugeHom (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) : E.CStarAlgebra →⋆ₙₐ[ℂ] E.CStarAlgebra :=
  liftToCStar E ((toCStarAlgebra E).comp (freeNonUnitalGaugeHom E f z)) fun a ↦ by
    rw [NonUnitalStarAlgHom.comp_apply, norm_toCStarAlgebra, envelopingGraphSeminorm,
      CStarSeminorm.sSup_apply (bddAbove_ckSeminorms E),
      CStarSeminorm.sSup_apply (bddAbove_ckSeminorms E)]
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro r (rfl | ⟨q, hq, rfl⟩)
    · exact le_csSup ((CStarSeminorm.bddAbove_iff.mp (bddAbove_ckSeminorms E) a).insert 0)
        (Set.mem_insert 0 _)
    · exact le_csSup ((CStarSeminorm.bddAbove_iff.mp (bddAbove_ckSeminorms E) a).insert 0)
        (Set.mem_insert_of_mem 0 ⟨q.comp (freeNonUnitalGaugeHom E f z),
          comp_freeNonUnitalGaugeHom_mem_ckSeminorms E f z hq, rfl⟩)

private lemma weightedGaugeHom_p (E : DirectedGraph.{u}) (f : E.Edge → ℤ) (z : Circle)
    (v : E.Vertex) : weightedGaugeHom E f z (E.p v) = E.p v := by
  rw [weightedGaugeHom, p, liftToCStar_toCStarAlgebra, NonUnitalStarAlgHom.comp_apply,
    freeNonUnitalGaugeHom_genP]
private lemma weightedGaugeHom_s (E : DirectedGraph.{u}) (f : E.Edge → ℤ) (z : Circle)
    (e : E.Edge) : weightedGaugeHom E f z (E.s e) = (z ^ f e) • E.s e := by
  rw [weightedGaugeHom, s, liftToCStar_toCStarAlgebra, NonUnitalStarAlgHom.comp_apply,
    freeNonUnitalGaugeHom_genS, map_smul, Circle.smul_def]
private lemma weightedGaugeHom_one (E : DirectedGraph.{u}) (f : E.Edge → ℤ) :
    weightedGaugeHom E f 1 = NonUnitalStarAlgHom.id ℂ E.CStarAlgebra := by
  ext v
  · exact weightedGaugeHom_p E f 1 v
  · rw [weightedGaugeHom_s]; simp
private lemma weightedGaugeHom_mul (E : DirectedGraph.{u}) (f : E.Edge → ℤ) (z w : Circle) :
    weightedGaugeHom E f (z * w) = (weightedGaugeHom E f z).comp (weightedGaugeHom E f w) := by
  ext v; · simp [weightedGaugeHom_p]
  · simp [weightedGaugeHom_s, mul_zpow, Circle.smul_def, smul_smul, mul_comm]
private noncomputable def weightedGaugeEquiv (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) : E.CStarAlgebra ≃⋆ₐ[ℂ] E.CStarAlgebra where
  __ := weightedGaugeHom E f z
  invFun := weightedGaugeHom E f z⁻¹
  left_inv x := by
    change ((weightedGaugeHom E f z⁻¹).comp (weightedGaugeHom E f z)) x = x
    rw [← weightedGaugeHom_mul, inv_mul_cancel, weightedGaugeHom_one]; rfl
  right_inv x := by
    change ((weightedGaugeHom E f z).comp (weightedGaugeHom E f z⁻¹)) x = x
    rw [← weightedGaugeHom_mul, mul_inv_cancel, weightedGaugeHom_one]; rfl
private lemma continuous_weightedGaugeEquiv_toCStarAlgebra (E : DirectedGraph.{u})
    (f : E.Edge → ℤ) (a : FreeNonUnital E) :
    Continuous fun z : Circle ↦ weightedGaugeEquiv E f z (toCStarAlgebra E a) := by
  induction a using freeNonUnital_induction with
  | p v =>
    have hc : (fun z : Circle ↦ weightedGaugeEquiv E f z (toCStarAlgebra E (genP E v))) =
        fun _ ↦ E.p v := by ext z; exact weightedGaugeHom_p E f z v
    rw [hc]; exact continuous_const
  | s e =>
    have heq : (fun z : Circle ↦ weightedGaugeEquiv E f z (toCStarAlgebra E (genS E e))) =
        fun z : Circle ↦ (z ^ f e) • E.s e := by ext z; exact weightedGaugeHom_s E f z e
    rw [heq]; simp_rw [Circle.smul_def, Circle.coe_zpow]
    exact (continuous_subtypeVal.zpow₀ _ (fun z ↦ Or.inl (Circle.coe_ne_zero z))).smul
      continuous_const
  | zero => simp only [map_zero]; exact continuous_const
  | add a b ih₁ ih₂ =>
    have h : (fun z : Circle ↦ weightedGaugeEquiv E f z (toCStarAlgebra E (a + b))) =
        fun z ↦ weightedGaugeEquiv E f z (toCStarAlgebra E a) +
          weightedGaugeEquiv E f z (toCStarAlgebra E b) := by ext z; simp only [map_add]
    rw [h]; exact ih₁.add ih₂
  | mul a b ih₁ ih₂ =>
    have h : (fun z : Circle ↦ weightedGaugeEquiv E f z (toCStarAlgebra E (a * b))) =
        fun z ↦ weightedGaugeEquiv E f z (toCStarAlgebra E a) *
          weightedGaugeEquiv E f z (toCStarAlgebra E b) := by ext z; simp only [map_mul]
    rw [h]; exact ih₁.mul ih₂
  | smul c a ih =>
    have h : (fun z : Circle ↦ weightedGaugeEquiv E f z (toCStarAlgebra E (c • a))) =
        fun z ↦ c • weightedGaugeEquiv E f z (toCStarAlgebra E a) := by ext z; simp only [map_smul]
    rw [h]; exact ih.const_smul c
  | star_ a ih =>
    have h : (fun z : Circle ↦ weightedGaugeEquiv E f z (toCStarAlgebra E (star a))) =
        fun z ↦ star (weightedGaugeEquiv E f z (toCStarAlgebra E a)) := by
      ext z; simp only [map_star]
    rw [h]; exact ih.star
/-- The weighted circle gauge action $\gamma^{E,f} : \mathbb{T} \curvearrowright C^*(E)$
associated to `f : E.Edge → ℤ`, with $\gamma_z^{E,f}(p_v) = p_v$ and
$\gamma_z^{E,f}(s_e) = z^{f(e)} s_e$. -/
noncomputable def weightedGaugeAction (E : DirectedGraph.{u}) (f : E.Edge → ℤ) :
    TauCeti.CStarAction Circle E.CStarAlgebra where
  toMonoidHom :=
    { toFun := weightedGaugeEquiv E f
      map_one' := StarAlgEquiv.ext fun x ↦ by
        change weightedGaugeHom E f 1 x = x; rw [weightedGaugeHom_one]; rfl
      map_mul' := fun z w ↦ StarAlgEquiv.ext fun x ↦ by
        change weightedGaugeHom E f (z * w) x = weightedGaugeHom E f z (weightedGaugeHom E f w x)
        rw [weightedGaugeHom_mul]; rfl }
  continuous_orbit x := by
    rw [Metric.continuous_iff]; intro z₀ ε hε
    obtain ⟨y, ⟨a, rfl⟩, ha_dist⟩ := Metric.mem_closure_iff.mp
      ((denseRange_toCStarAlgebra E).closure_eq ▸ Set.mem_univ x) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp
      (continuous_weightedGaugeEquiv_toCStarAlgebra E f a) z₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hdist : ∀ w : Circle, dist (weightedGaugeEquiv E f w x)
        (weightedGaugeEquiv E f w (toCStarAlgebra E a)) < ε / 3 := fun w ↦ by
      rw [dist_eq_norm, ← map_sub, StarAlgEquiv.norm_map, ← dist_eq_norm]
      simpa only [dist_comm] using ha_dist
    calc dist (weightedGaugeEquiv E f z x) (weightedGaugeEquiv E f z₀ x)
        ≤ dist (weightedGaugeEquiv E f z x) (weightedGaugeEquiv E f z (toCStarAlgebra E a)) +
          dist (weightedGaugeEquiv E f z (toCStarAlgebra E a))
            (weightedGaugeEquiv E f z₀ (toCStarAlgebra E a)) +
          dist (weightedGaugeEquiv E f z₀ (toCStarAlgebra E a))
            (weightedGaugeEquiv E f z₀ x) :=
          (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
      _ < ε / 3 + ε / 3 + ε / 3 :=
          add_lt_add (add_lt_add (hdist z) (hball z hz)) (by rw [dist_comm]; exact hdist z₀)
      _ = ε := by ring
/-- The canonical circle gauge action $\gamma^E = \gamma^{E,1}$ on $C^*(E)$. -/
noncomputable abbrev gaugeAction (E : DirectedGraph.{u}) :
    TauCeti.CStarAction Circle E.CStarAlgebra := E.weightedGaugeAction (fun _ ↦ 1)
@[simp, grind =] theorem weightedGaugeAction_p (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) (v : E.Vertex) : E.weightedGaugeAction f z (E.p v) = E.p v :=
  weightedGaugeHom_p E f z v
@[simp, grind =] theorem weightedGaugeAction_s (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) (e : E.Edge) : E.weightedGaugeAction f z (E.s e) = (z ^ f e) • E.s e :=
  weightedGaugeHom_s E f z e
@[simp, grind =] theorem weightedGaugeAction_pathElem (E : DirectedGraph.{u}) (f : E.Edge → ℤ)
    (z : Circle) (μ : E.Path) :
    E.weightedGaugeAction f z (E.pathElem μ) = (z ^ μ.weight f) • E.pathElem μ := by
  induction μ using Path.inductionOn with
  | vertex v => rw [Path.weight_vertex, zpow_zero, one_smul, pathElem_vertex, weightedGaugeAction_p]
  | cons e μ' h ih =>
    rw [Path.weight_cons, zpow_add, pathElem_cons, map_mul, weightedGaugeAction_s, ih,
      Circle.smul_def, Circle.smul_def, Circle.smul_def, Circle.coe_mul, smul_mul_assoc,
      mul_smul_comm, smul_smul]
@[simp, grind =] theorem weightedGaugeAction_zero (E : DirectedGraph.{u}) :
    E.weightedGaugeAction 0 = TauCeti.CStarAction.trivial := by
  ext z x; rw [TauCeti.CStarAction.trivial_apply]
  have h : (E.weightedGaugeAction 0 z).toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ E.CStarAlgebra := by ext v <;> simp
  exact DFunLike.congr_fun h x
theorem gaugeAction_p (E : DirectedGraph.{u}) (z : Circle) (v : E.Vertex) :
    E.gaugeAction z (E.p v) = E.p v := E.weightedGaugeAction_p (fun _ ↦ 1) z v
theorem gaugeAction_s (E : DirectedGraph.{u}) (z : Circle) (e : E.Edge) :
    E.gaugeAction z (E.s e) = z • E.s e := by simp
theorem gaugeAction_pathElem (E : DirectedGraph.{u}) (z : Circle) (μ : E.Path) :
    E.gaugeAction z (E.pathElem μ) = (z ^ μ.length) • E.pathElem μ := by
  simp [Path.weight_const_one]
end DiagonalAndGauge

/-! ### 6. Concrete Benchmark Witnesses -/

section Benchmarks
/-- On `singleLoopGraph`, `p ()` is nonzero of norm `1` and `s ()` is a nonzero unitary element in
$C^*(L_1)$ with identity `p ()`. -/
theorem singleLoopGraph_ck_witness :
    singleLoopGraph.p () ≠ 0 ∧ ‖singleLoopGraph.p ()‖ = 1 ∧ singleLoopGraph.s () ≠ 0 ∧
      star (singleLoopGraph.s ()) * singleLoopGraph.s () = singleLoopGraph.p () ∧
      singleLoopGraph.s () * star (singleLoopGraph.s ()) = singleLoopGraph.p () := by
  have hrf := singleLoopGraph_isRowFinite
  have hck := singleLoopGraph.isCuntzKriegerFamily_p_s hrf
  refine ⟨singleLoopGraph.p_ne_zero hrf (), singleLoopGraph.norm_p_eq_one hrf (),
    singleLoopGraph.s_ne_zero hrf (), singleLoopGraph.star_s_mul_s (), ?_⟩
  have hck2 := hck.p_eq_sum_inFinset hrf (singleLoopGraph_not_isSource ())
  have hsum : ∑ e ∈ singleLoopGraph.inFinset hrf (),
      singleLoopGraph.s e * star (singleLoopGraph.s e) =
      singleLoopGraph.s () * star (singleLoopGraph.s ()) :=
    Finset.sum_eq_single (() : singleLoopGraph.Edge)
      (fun e _ he ↦ absurd (Subsingleton.elim e ()) he)
      (fun h ↦ absurd ((mem_inFinset_iff (E := singleLoopGraph)).mpr (Subsingleton.elim _ _)) h)
  exact (hck2.trans hsum).symm
/-- On `twoVertexEdgelessGraph`, `p false` and `p true` are nonzero, mutually orthogonal, and lie in
`twoVertexEdgelessGraph.diagonal`. -/
theorem twoVertexEdgelessGraph_ck_witness :
    twoVertexEdgelessGraph.p false ≠ 0 ∧ twoVertexEdgelessGraph.p true ≠ 0 ∧
      twoVertexEdgelessGraph.p false * twoVertexEdgelessGraph.p true = 0 ∧
      twoVertexEdgelessGraph.p false ∈ twoVertexEdgelessGraph.diagonal ∧
      twoVertexEdgelessGraph.p true ∈ twoVertexEdgelessGraph.diagonal := by
  have hrf := twoVertexEdgelessGraph_isRowFinite
  exact ⟨twoVertexEdgelessGraph.p_ne_zero hrf false, twoVertexEdgelessGraph.p_ne_zero hrf true,
    twoVertexEdgelessGraph.p_mul_p_of_ne Bool.false_ne_true,
    twoVertexEdgelessGraph.p_mem_diagonal false, twoVertexEdgelessGraph.p_mem_diagonal true⟩
end Benchmarks

end DirectedGraph
