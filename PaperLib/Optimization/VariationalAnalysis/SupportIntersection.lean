module

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Support-Function Intersections, Infimal Convolution Attainment, and Tangency Sharpness

Relative-interior calculus for finite convex intersections, infimal-convolution decomposition of
the extended-real support function of intersected convex uncertainty sets, and 2D tangency
sharpness when Rockafellar's relative-interior qualification fails:

1. **Relative interior of finite convex intersections**: `Optimization.intrinsicInterior_biInter`
   and `Optimization.intrinsicInterior_iInter` extend `TauCeti.intrinsicInterior_inter` to finite
   families of convex sets with nonempty relative-interior intersection.
2. **Intersected support functions and robust counterpart decomposition**: weak subadditivity
   (`Optimization.supportFun_inter_le_add`, `Optimization.supportFun_biInter_le_sum`,
   `Optimization.supportFun_iInter_le_sum`, `Optimization.supportFun_iInter_summand_ne_bot`), exact
   attainment (`Optimization.exists_add_eq_and_supportFun_inter_eq`,
   `Optimization.exists_sum_eq_and_supportFun_biInter_eq`,
   `Optimization.exists_sum_eq_and_supportFun_iInter_eq`,
   `Optimization.isLeast_sum_supportFun_of_iInter`), and Ben-Tal–den Hertog–Vial robust linear
   inequality decomposition (`Optimization.forall_mem_inter_add_inner_le_of_exists`,
   `Optimization.forall_mem_inter_add_inner_le_iff`,
   `Optimization.forall_mem_iInter_add_inner_le_of_exists`,
   `Optimization.forall_mem_iInter_add_inner_le_iff`).
3. **2D tangency counterexample**: `Optimization.tangentUpperDisk` and `Optimization.lowerHalfPlane`
   meet only at `0` with disjoint relative interiors, and
   `Optimization.not_exists_supportFun_inter_attainment_tangentDisk` proves strict failure of
   infimal-convolution attainment at `(1, 0)`.

## Main declarations

`Optimization.intrinsicInterior_biInter`, `Optimization.intrinsicInterior_iInter`,
`Optimization.supportFun_inter_le_add`, `Optimization.supportFun_biInter_le_sum`,
`Optimization.supportFun_iInter_le_sum`, `Optimization.supportFun_iInter_summand_ne_bot`,
`Optimization.exists_add_eq_and_supportFun_inter_eq`,
`Optimization.exists_sum_eq_and_supportFun_biInter_eq`,
`Optimization.exists_sum_eq_and_supportFun_iInter_eq`,
`Optimization.isLeast_sum_supportFun_of_iInter`,
`Optimization.forall_mem_inter_add_inner_le_of_exists`,
`Optimization.forall_mem_inter_add_inner_le_iff`,
`Optimization.forall_mem_iInter_add_inner_le_of_exists`,
`Optimization.forall_mem_iInter_add_inner_le_iff`, `Optimization.tangentUpperDisk`,
`Optimization.lowerHalfPlane`, `Optimization.not_exists_supportFun_inter_attainment_tangentDisk`.

## References

* Baichuan Mo, Haris N. Koutsopoulos, Max Zuo-Jun Shen, Jinhua Zhao, *Robust Path
  Recommendations During Public Transit Disruptions Under Demand Uncertainty*, arXiv:2201.01437
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Set VariationalAnalysis
open scoped BigOperators InnerProductSpace Topology

namespace Optimization

/-! ### 1. Relative interior of finite convex intersections -/

private lemma biInter_cons {E α : Type*} {a : α} {t : Finset α} (hat : a ∉ t) (f : α → Set E) :
    (⋂ i ∈ Finset.cons a t hat, f i) = f a ∩ ⋂ i ∈ t, f i := by ext x; simp

section RelativeInteriorIntersection

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Relative interior of a nonempty `Finset`-indexed convex intersection.** Over any real normed
space `E`, if `{Z i}_{i ∈ s}` is a nonempty finite family of convex subsets whose intrinsic
interiors have a common point, then `intrinsicInterior ℝ (⋂ i ∈ s, Z i)` equals
`⋂ i ∈ s, intrinsicInterior ℝ (Z i)`. -/
theorem intrinsicInterior_biInter {s : Finset α} (hs : s.Nonempty) {Z : α → Set E}
    (hconv : ∀ i ∈ s, Convex ℝ (Z i)) (hne : (⋂ i ∈ s, intrinsicInterior ℝ (Z i)).Nonempty) :
    intrinsicInterior ℝ (⋂ i ∈ s, Z i) = ⋂ i ∈ s, intrinsicInterior ℝ (Z i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [biInter_cons] at hne
    rw [biInter_cons, biInter_cons]
    simp only [Finset.mem_cons, forall_eq_or_imp] at hconv
    have ih_eq := ih hconv.2 (hne.mono inter_subset_right)
    have hne_pair : (intrinsicInterior ℝ (Z a) ∩ intrinsicInterior ℝ (⋂ i ∈ t, Z i)).Nonempty := by
      rwa [ih_eq]
    rw [TauCeti.intrinsicInterior_inter hconv.1 (convex_iInter₂ hconv.2) hne_pair, ih_eq]

/-- **Relative interior of a finite-type convex intersection.** Over any real normed space `E`,
for a nonempty finite index type `α` and convex sets `Z : α → Set E` with
`(⋂ i, intrinsicInterior ℝ (Z i)).Nonempty`, `intrinsicInterior ℝ (⋂ i, Z i)` equals
`⋂ i, intrinsicInterior ℝ (Z i)`. -/
theorem intrinsicInterior_iInter [Finite α] [Nonempty α] {Z : α → Set E}
    (hconv : ∀ i, Convex ℝ (Z i)) (hne : (⋂ i, intrinsicInterior ℝ (Z i)).Nonempty) :
    intrinsicInterior ℝ (⋂ i, Z i) = ⋂ i, intrinsicInterior ℝ (Z i) := by
  cases nonempty_fintype α
  simpa using intrinsicInterior_biInter (s := Finset.univ) Finset.univ_nonempty
    (fun i _ ↦ hconv i) (by simpa using hne)

end RelativeInteriorIntersection

/-! ### 2. Support function of intersected convex sets and robust counterpart decomposition -/

section SupportFunIntersection

section WeakSubadditivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma supportFun_ne_bot_of_nonempty {S : Set E} (hne : S.Nonempty) (y : E) :
    supportFun (innerₗ E) S y ≠ ⊥ := by
  obtain ⟨z₀, hz₀⟩ := hne; intro hbot
  have hle := le_supportFun (innerₗ E) hz₀ y
  rw [hbot, le_bot_iff] at hle; exact EReal.coe_ne_bot _ hle

/-- If `⋂ i, Z i` is nonempty, every individual support-function summand
`supportFun (innerₗ E) (Z i) (v i)` avoids `⊥`. -/
theorem supportFun_iInter_summand_ne_bot {α : Type*} {Z : α → Set E}
    (hne : (⋂ i, Z i).Nonempty) (v : α → E) (i : α) :
    supportFun (innerₗ E) (Z i) (v i) ≠ ⊥ :=
  let ⟨z₀, hz₀⟩ := hne; supportFun_ne_bot_of_nonempty ⟨z₀, mem_iInter.1 hz₀ i⟩ (v i)

/-- **Weak subadditivity of the support function over a binary intersection.** In any real inner
product space `E`, whenever `y₁ + y₂ = y`, the support function of `Z₁ ∩ Z₂` at `y` is bounded
above by the sum of the support functions of `Z₁` at `y₁` and `Z₂` at `y₂`. -/
theorem supportFun_inter_le_add {Z₁ Z₂ : Set E} {y y₁ y₂ : E} (hy : y₁ + y₂ = y) :
    supportFun (innerₗ E) (Z₁ ∩ Z₂) y ≤
      supportFun (innerₗ E) Z₁ y₁ + supportFun (innerₗ E) Z₂ y₂ := by
  rw [supportFun_le_iff]; rintro z ⟨hz₁, hz₂⟩; rw [← hy, map_add, EReal.coe_add]
  exact add_le_add (le_supportFun (innerₗ E) hz₁ y₁) (le_supportFun (innerₗ E) hz₂ y₂)

/-- **Weak subadditivity of the support function over a `Finset`-indexed intersection.** Whenever
`∑ i ∈ s, v i = y`, `supportFun (innerₗ E) (⋂ i ∈ s, Z i) y` is at most
`∑ i ∈ s, supportFun (innerₗ E) (Z i) (v i)`. -/
theorem supportFun_biInter_le_sum {α : Type*} {s : Finset α} {Z : α → Set E} {y : E}
    {v : α → E} (hv : ∑ i ∈ s, v i = y) :
    supportFun (innerₗ E) (⋂ i ∈ s, Z i) y ≤ ∑ i ∈ s, supportFun (innerₗ E) (Z i) (v i) := by
  rw [supportFun_le_iff]; intro z hz; rw [← hv, map_sum]
  change Real.toERealAddHom (∑ i ∈ s, ((innerₗ E) z) (v i)) ≤ _; rw [map_sum]
  exact Finset.sum_le_sum fun i hi ↦ le_supportFun (innerₗ E) (mem_iInter₂.1 hz i hi) (v i)

/-- **Weak subadditivity of the support function over a finite intersection.** Whenever
`∑ i, v i = y`, `supportFun (innerₗ E) (⋂ i, Z i) y` is bounded above by
`∑ i, supportFun (innerₗ E) (Z i) (v i)`. -/
theorem supportFun_iInter_le_sum {α : Type*} [Fintype α] {Z : α → Set E} {y : E}
    {v : α → E} (hv : ∑ i, v i = y) :
    supportFun (innerₗ E) (⋂ i, Z i) y ≤ ∑ i, supportFun (innerₗ E) (Z i) (v i) := by
  simpa using supportFun_biInter_le_sum (s := Finset.univ) (Z := Z) hv

private lemma coe_add_le_coe_iff (a₀ b : ℝ) (x : EReal) :
    (a₀ : EReal) + x ≤ (b : EReal) ↔ x ≤ ((b - a₀ : ℝ) : EReal) := by
  induction x with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | top =>
    rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot a₀)]; simp only [top_le_iff, EReal.coe_ne_top]

private lemma forall_mem_add_inner_le_iff_supportFun (S : Set E) (a₀ b : ℝ) (w : E) :
    (∀ z ∈ S, a₀ + ⟪w, z⟫_ℝ ≤ b) ↔ (a₀ : EReal) + supportFun (innerₗ E) S w ≤ (b : EReal) := by
  rw [coe_add_le_coe_iff, supportFun_le_iff]; refine forall₂_congr fun z _ ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm, EReal.coe_le_coe_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Unconditional sufficiency for robust linear inequalities on a binary intersection.** In any
real inner product space `E`, if `y₁ + y₂ = w` and
`(a₀ : EReal) + (supportFun (innerₗ E) Z₁ y₁ + supportFun (innerₗ E) Z₂ y₂) ≤ (b : EReal)`, then
`a₀ + ⟪w, z⟫_ℝ ≤ b` holds for all `z ∈ Z₁ ∩ Z₂`. -/
theorem forall_mem_inter_add_inner_le_of_exists {Z₁ Z₂ : Set E} {a₀ b : ℝ} {w : E}
    (h : ∃ y₁ y₂ : E, y₁ + y₂ = w ∧
      (a₀ : EReal) + (supportFun (innerₗ E) Z₁ y₁ + supportFun (innerₗ E) Z₂ y₂) ≤ (b : EReal)) :
    ∀ z ∈ Z₁ ∩ Z₂, a₀ + ⟪w, z⟫_ℝ ≤ b := by
  rcases h with ⟨y₁, y₂, hy, hle⟩; rw [forall_mem_add_inner_le_iff_supportFun]
  exact (add_le_add le_rfl (supportFun_inter_le_add hy)).trans hle

/-- **Unconditional sufficiency for robust linear inequalities on a finite intersection.** In any
real inner product space `E`, if `∑ i, v i = w` and
`(a₀ : EReal) + ∑ i, supportFun (innerₗ E) (Z i) (v i) ≤ (b : EReal)`, then
`a₀ + ⟪w, z⟫_ℝ ≤ b` holds for all `z ∈ ⋂ i, Z i`. -/
theorem forall_mem_iInter_add_inner_le_of_exists {α : Type*} [Fintype α] {Z : α → Set E}
    {a₀ b : ℝ} {w : E}
    (h : ∃ v : α → E, (∑ i, v i = w) ∧
      (a₀ : EReal) + ∑ i, supportFun (innerₗ E) (Z i) (v i) ≤ (b : EReal)) :
    ∀ z ∈ ⋂ i, Z i, a₀ + ⟪w, z⟫_ℝ ≤ b := by
  rcases h with ⟨v, hv, hle⟩; rw [forall_mem_add_inner_le_iff_supportFun]
  exact (add_le_add le_rfl (supportFun_iInter_le_sum hv)).trans hle

end WeakSubadditivity

section ExactAttainment

/-- Homogeneous finite-dimensional Hahn–Banach separation of a nonempty convex set `K` missing `0`
by a nonzero vector `u` with nonpositive inner product on `K`. -/
private lemma exists_inner_nonpos_of_convex_notMem_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {K : Set F} (hK : Convex ℝ K)
    (hne : K.Nonempty) (h0 : (0 : F) ∉ K) :
    ∃ u : F, u ≠ 0 ∧ ∀ x ∈ K, ⟪u, x⟫_ℝ ≤ 0 := by
  by_cases h0A : (0 : F) ∈ affineSpan ℝ K
  · let L : Submodule ℝ F := (affineSpan ℝ K).direction
    have hmemL : ∀ x : F, x ∈ affineSpan ℝ K ↔ x ∈ L := fun x ↦
      ⟨fun hx ↦ by simpa [L] using AffineSubspace.vsub_mem_direction hx h0A,
       fun hx ↦ by simpa [L] using AffineSubspace.vadd_mem_of_mem_direction hx h0A⟩
    let A : Set L := ((↑) : L → F) ⁻¹' K
    have h0_notMem : (0 : L) ∉ interior A := fun h0int ↦
      h0 (by simpa [A] using (interior_subset h0int : (0 : L) ∈ A))
    have hA_int : (interior A).Nonempty := by
      obtain ⟨p, hp⟩ := hne.intrinsicInterior hK
      obtain ⟨hp_span, hp_ev⟩ := TauCeti.mem_intrinsicInterior_iff_eventually.1 hp
      let pL : L := ⟨p, (hmemL p).1 hp_span⟩
      refine ⟨pL, mem_interior_iff_mem_nhds.2 ?_⟩
      filter_upwards [(continuous_subtypeVal.tendsto pL).eventually hp_ev] with q hq
        using hq ((hmemL (q : F)).2 q.property)
    obtain ⟨f, hf_ne, hfA⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point (hK.linear_preimage L.subtype)
        h0_notMem hA_int
    let uL : L := (InnerProductSpace.toDual ℝ L).symm f
    refine ⟨(uL : F), Submodule.coe_eq_zero.not.2 (by simpa [uL] using hf_ne), fun x hx ↦ ?_⟩
    let xL : L := ⟨x, (hmemL x).1 (subset_affineSpan ℝ K hx)⟩
    exact (InnerProductSpace.toDual_symm_apply : ⟪uL, xL⟫_ℝ = f xL).trans_le
      (by simpa using hfA xL hx)
  · obtain ⟨ℓ, c, hℓ0, hℓA⟩ := geometric_hahn_banach_point_closed
      (affineSpan ℝ K).convex (affineSpan ℝ K).isClosed_of_finiteDimensional h0A
    have hc_pos : 0 < c := by simpa using hℓ0
    let w : F := (InnerProductSpace.toDual ℝ F).symm ℓ
    have hw_apply : ∀ x : F, ⟪w, x⟫_ℝ = ℓ x := fun _ ↦ InnerProductSpace.toDual_symm_apply
    refine ⟨-w, ?_, fun x hx ↦ ?_⟩
    · obtain ⟨x₀, hx₀⟩ := hne; intro hneg
      have hx₀' := hc_pos.trans (hℓA x₀ (subset_affineSpan ℝ K hx₀))
      rw [← hw_apply, neg_eq_zero.1 hneg, inner_zero_left] at hx₀'; exact lt_irrefl 0 hx₀'
    · have hx' := hc_pos.trans (hℓA x (subset_affineSpan ℝ K hx))
      rw [← hw_apply] at hx'; rw [inner_neg_left]; linarith

private lemma inner_eq_zero_of_mem_direction_of_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Z : Set E} {z₀ η : E}
    (hz₀ : z₀ ∈ intrinsicInterior ℝ Z) (hnonpos : ∀ z ∈ Z, ⟪η, z - z₀⟫_ℝ ≤ 0) :
    ∀ v ∈ (affineSpan ℝ Z).direction, ⟪η, v⟫_ℝ = 0 := by
  have hle : ∀ v ∈ (affineSpan ℝ Z).direction, ⟪η, v⟫_ℝ ≤ 0 := fun v hv ↦ by
    obtain ⟨ε, hεZ, hεpos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz₀ hv).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h := hnonpos (z₀ + ε • v) hεZ
    rw [add_sub_cancel_left, inner_smul_right] at h
    exact nonpos_of_mul_nonpos_right h (mem_Ioi.1 hεpos)
  intro v hv; refine le_antisymm (hle v hv) ?_
  have hneg := hle (-v) (neg_mem hv); rw [inner_neg_right] at hneg; linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Core separation step for two convex sets whose relative interiors meet at `z₀`: any finite
upper bound `M` on `⟪z, y⟫_ℝ` across `z ∈ Z₁ ∩ Z₂` splits into `y + w` and `-w` across `Z₁ × Z₂`. -/
private lemma exists_dual_shift_of_forall_mem_inter_inner_le {Z₁ Z₂ : Set E}
    (h₁ : Convex ℝ Z₁) (h₂ : Convex ℝ Z₂) {z₀ y : E} {M : ℝ}
    (hz₀₁ : z₀ ∈ intrinsicInterior ℝ Z₁) (hz₀₂ : z₀ ∈ intrinsicInterior ℝ Z₂)
    (hM_bound : ∀ z ∈ Z₁ ∩ Z₂, ⟪z, y⟫_ℝ ≤ M) :
    ∃ w : E, ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₂, ⟪z₁, y + w⟫_ℝ + ⟪z₂, -w⟫_ℝ ≤ M := by
  have hz₀ : z₀ ∈ Z₁ ∩ Z₂ := ⟨intrinsicInterior_subset hz₀₁, intrinsicInterior_subset hz₀₂⟩
  let M' : ℝ := M - ⟪z₀, y⟫_ℝ
  let L₁ : Submodule ℝ E := (affineSpan ℝ Z₁).direction
  let L₂ : Submodule ℝ E := (affineSpan ℝ Z₂).direction
  let V : Submodule ℝ E := L₁ ⊔ L₂
  have hmem₁ : ∀ z₁ ∈ Z₁, z₁ - z₀ ∈ L₁ := fun z₁ hz₁ ↦ by
    simpa [L₁] using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Z₁ hz₁)
      (subset_affineSpan ℝ Z₁ hz₀.1)
  have hmem₂ : ∀ z₂ ∈ Z₂, z₂ - z₀ ∈ L₂ := fun z₂ hz₂ ↦ by
    simpa [L₂] using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Z₂ hz₂)
      (subset_affineSpan ℝ Z₂ hz₀.2)
  have hdiff_mem : ∀ {z₁ z₂ : E}, z₁ ∈ Z₁ → z₂ ∈ Z₂ → z₁ - z₂ ∈ V := fun {z₁ z₂} hz₁ hz₂ ↦ by
    rw [show z₁ - z₂ = (z₁ - z₀) - (z₂ - z₀) by abel]
    exact sub_mem (Submodule.mem_sup_left (hmem₁ z₁ hz₁))
      (Submodule.mem_sup_right (hmem₂ z₂ hz₂))
  let K : Set (WithLp 2 (V × ℝ)) :=
    {p | ∃ (z₁ : E) (hz₁ : z₁ ∈ Z₁) (z₂ : E) (hz₂ : z₂ ∈ Z₂) (s : ℝ), M' < s ∧
      p = WithLp.toLp 2 (⟨z₁ - z₂, hdiff_mem hz₁ hz₂⟩, ⟪z₁ - z₀, y⟫_ℝ - s)}
  have hK_ne : K.Nonempty := by
    refine ⟨WithLp.toLp 2 (0, ⟪z₀ - z₀, y⟫_ℝ - (M' + 1)), z₀, hz₀.1, z₀, hz₀.2, M' + 1,
      lt_add_one M', ?_⟩
    apply WithLp.ofLp_injective 2; ext1; · ext1; simp
    · simp
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨z₁, hz₁, z₂, hz₂, s, hs, rfl⟩ _ ⟨z₁', hz₁', z₂', hz₂', s', hs', rfl⟩ a b ha hb hab
    refine ⟨a • z₁ + b • z₁', h₁ hz₁ hz₁' ha hb hab, a • z₂ + b • z₂', h₂ hz₂ hz₂' ha hb hab,
      a * s + b * s', convex_Ioi M' hs hs' ha hb hab, ?_⟩
    have hz₀_comb : z₀ = a • z₀ + b • z₀ := by rw [← add_smul, hab, one_smul]
    have hvec₁ : (a • z₁ + b • z₁') - (a • z₂ + b • z₂') = a • (z₁ - z₂) + b • (z₁' - z₂') := by
      simp only [smul_sub]; abel
    have hvec₂ : (a • z₁ + b • z₁') - z₀ = a • (z₁ - z₀) + b • (z₁' - z₀) := by
      nth_rw 1 [hz₀_comb]; simp only [smul_sub]; abel
    apply WithLp.ofLp_injective 2; ext1
    · ext1; simp [hvec₁]
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        hvec₂, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
  have hK_zero : (0 : WithLp 2 (V × ℝ)) ∉ K := by
    rintro ⟨z₁, hz₁, z₂, hz₂, s, hs, h0eq⟩
    have hfst : z₁ - z₂ = 0 := by
      simpa using (congrArg (fun p : WithLp 2 (V × ℝ) ↦ ((WithLp.ofLp p).1 : E)) h0eq).symm
    have hsnd : ⟪z₁ - z₀, y⟫_ℝ - s = 0 := by
      simpa using (congrArg (fun p : WithLp 2 (V × ℝ) ↦ (WithLp.ofLp p).2) h0eq).symm
    have hle := hM_bound z₁ ⟨hz₁, (sub_eq_zero.1 hfst) ▸ hz₂⟩
    rw [inner_sub_left] at hsnd; linarith [show M' = M - ⟪z₀, y⟫_ℝ from rfl]
  obtain ⟨u, hu_ne, huK⟩ := exists_inner_nonpos_of_convex_notMem_zero hK_conv hK_ne hK_zero
  let η : V := (WithLp.ofLp u).1
  let lam : ℝ := (WithLp.ofLp u).2
  have hsep : ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₂, ∀ s : ℝ, M' < s →
      ⟪(η : E), z₁ - z₂⟫_ℝ + lam * (⟪z₁ - z₀, y⟫_ℝ - s) ≤ 0 := fun z₁ hz₁ z₂ hz₂ s hs ↦ by
    have hp := huK _ ⟨z₁, hz₁, z₂, hz₂, s, hs, rfl⟩
    simp only [WithLp.prod_inner_apply, Submodule.coe_inner, RCLike.inner_apply, conj_trivial] at hp
    linarith [show η = (WithLp.ofLp u).1 from rfl, show lam = (WithLp.ofLp u).2 from rfl]
  have hlam_nonneg : 0 ≤ lam := by
    let s₀ : ℝ := max M' 0 + 1
    have h0 := hsep z₀ hz₀.1 z₀ hz₀.2 s₀ (lt_of_le_of_lt (le_max_left M' 0) (lt_add_one _))
    simp only [sub_self, inner_zero_right, inner_zero_left, zero_sub, mul_neg, zero_add] at h0
    nlinarith [lt_of_le_of_lt (le_max_right M' 0) (lt_add_one _)]
  have hlam_ne : lam ≠ 0 := fun hlam0 ↦ by
    have hη₁ : ∀ v ∈ L₁, ⟪(η : E), v⟫_ℝ = 0 :=
      inner_eq_zero_of_mem_direction_of_intrinsicInterior hz₀₁ fun z₁ hz₁ ↦ by
        simpa [hlam0] using hsep z₁ hz₁ z₀ hz₀.2 (M' + 1) (lt_add_one M')
    have hη₂ : ∀ v ∈ L₂, ⟪-(η : E), v⟫_ℝ = 0 :=
      inner_eq_zero_of_mem_direction_of_intrinsicInterior hz₀₂ fun z₂ hz₂ ↦ by
        have h := hsep z₀ hz₀.1 z₂ hz₂ (M' + 1) (lt_add_one M')
        rw [inner_neg_left, ← inner_neg_right, neg_sub]; simpa [hlam0] using h
    obtain ⟨v₁, hv₁, v₂, hv₂, hη_sum⟩ := Submodule.mem_sup.1 η.property
    have hv₂' : ⟪(η : E), v₂⟫_ℝ = 0 := by
      have := hη₂ v₂ hv₂; rw [inner_neg_left] at this; linarith
    have hnorm0 : ⟪(η : E), (η : E)⟫_ℝ = 0 := by
      nth_rw 2 [← hη_sum]; rw [inner_add_right, hη₁ v₁ hv₁, hv₂', add_zero]
    apply hu_ne; apply WithLp.ofLp_injective 2; ext1
    · exact Subtype.ext (inner_self_eq_zero.1 hnorm0)
    · exact hlam0
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg hlam_ne.symm
  let w : E := lam⁻¹ • (η : E)
  refine ⟨w, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hδ : ∀ δ : ℝ, 0 < δ → ⟪z₁, y + w⟫_ℝ + ⟪z₂, -w⟫_ℝ ≤ M + δ := fun δ hδ_pos ↦ by
    have hs := hsep z₁ hz₁ z₂ hz₂ (M' + δ) (lt_add_of_pos_right M' hδ_pos)
    have hηw : (η : E) = lam • w := by simp [w, smul_smul, mul_inv_cancel₀ hlam_pos.ne']
    rw [hηw, inner_smul_left, RCLike.conj_to_real] at hs
    have hexpand : ⟪z₁, y + w⟫_ℝ + ⟪z₂, -w⟫_ℝ =
        ⟪w, z₁ - z₂⟫_ℝ + ⟪z₁ - z₀, y⟫_ℝ + ⟪z₀, y⟫_ℝ := by
      rw [inner_add_right, inner_neg_right, inner_sub_right, inner_sub_left,
        real_inner_comm w z₁, real_inner_comm w z₂]; ring
    rw [hexpand]; nlinarith [show M' = M - ⟪z₀, y⟫_ℝ from rfl]
  by_contra! hgt; linarith [hδ ((⟪z₁, y + w⟫_ℝ + ⟪z₂, -w⟫_ℝ - M) / 2) (by linarith)]

/-- **Exact infimal-convolution attainment for the support function of a binary convex
intersection.** On a finite-dimensional real inner product space `E`, if `Z₁` and `Z₂` are convex
sets whose intrinsic interiors intersect, then for every `y : E` there exist `y₁, y₂ : E` with
`y₁ + y₂ = y` and
`supportFun (innerₗ E) (Z₁ ∩ Z₂) y = supportFun (innerₗ E) Z₁ y₁ + supportFun (innerₗ E) Z₂ y₂`. -/
theorem exists_add_eq_and_supportFun_inter_eq {Z₁ Z₂ : Set E} (h₁ : Convex ℝ Z₁)
    (h₂ : Convex ℝ Z₂) (hri : (intrinsicInterior ℝ Z₁ ∩ intrinsicInterior ℝ Z₂).Nonempty)
    (y : E) :
    ∃ y₁ y₂ : E, y₁ + y₂ = y ∧
      supportFun (innerₗ E) (Z₁ ∩ Z₂) y =
        supportFun (innerₗ E) Z₁ y₁ + supportFun (innerₗ E) Z₂ y₂ := by
  obtain ⟨z₀, hz₀₁, hz₀₂⟩ := hri
  have hz₀ : z₀ ∈ Z₁ ∩ Z₂ := ⟨intrinsicInterior_subset hz₀₁, intrinsicInterior_subset hz₀₂⟩
  rcases eq_or_ne (supportFun (innerₗ E) (Z₁ ∩ Z₂) y) ⊤ with htop | hne_top
  · refine ⟨y, 0, add_zero y, ?_⟩
    have hle := supportFun_inter_le_add (Z₁ := Z₁) (Z₂ := Z₂) (add_zero y)
    rw [htop, top_le_iff] at hle; rw [htop, hle]
  have hne_bot := supportFun_ne_bot_of_nonempty ⟨z₀, hz₀⟩ y
  set M : ℝ := (supportFun (innerₗ E) (Z₁ ∩ Z₂) y).toReal
  have hM : ((M : ℝ) : EReal) = supportFun (innerₗ E) (Z₁ ∩ Z₂) y :=
    EReal.coe_toReal hne_top hne_bot
  have hM_bound : ∀ z ∈ Z₁ ∩ Z₂, ⟪z, y⟫_ℝ ≤ M := fun z hz ↦ by
    have hz' := le_supportFun (innerₗ E) hz y
    rwa [← hM, innerₗ_apply_apply, EReal.coe_le_coe_iff] at hz'
  obtain ⟨w, hpair_le⟩ := exists_dual_shift_of_forall_mem_inter_inner_le h₁ h₂ hz₀₁ hz₀₂ hM_bound
  refine ⟨y + w, -w, by abel, le_antisymm (supportFun_inter_le_add (by abel)) ?_⟩
  have hsup₁_le_z₀ : supportFun (innerₗ E) Z₁ (y + w) ≤ ((M - ⟪z₀, -w⟫_ℝ : ℝ) : EReal) := by
    rw [supportFun_le_iff]; intro z₁ hz₁
    rw [innerₗ_apply_apply, EReal.coe_le_coe_iff]; linarith [hpair_le z₁ hz₁ z₀ hz₀.2]
  set r₁ : ℝ := (supportFun (innerₗ E) Z₁ (y + w)).toReal
  have hr₁ : ((r₁ : ℝ) : EReal) = supportFun (innerₗ E) Z₁ (y + w) :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hsup₁_le_z₀)
      (supportFun_ne_bot_of_nonempty ⟨z₀, hz₀.1⟩ (y + w))
  have hsup₂_le : supportFun (innerₗ E) Z₂ (-w) ≤ ((M - r₁ : ℝ) : EReal) := by
    rw [supportFun_le_iff]; intro z₂ hz₂
    have hz₂_bound : supportFun (innerₗ E) Z₁ (y + w) ≤ ((M - ⟪z₂, -w⟫_ℝ : ℝ) : EReal) := by
      rw [supportFun_le_iff]; intro z₁ hz₁
      rw [innerₗ_apply_apply, EReal.coe_le_coe_iff]; linarith [hpair_le z₁ hz₁ z₂ hz₂]
    rw [← hr₁, EReal.coe_le_coe_iff] at hz₂_bound
    rw [innerₗ_apply_apply, EReal.coe_le_coe_iff]; linarith
  rw [← hM, ← hr₁]
  exact (add_le_add le_rfl hsup₂_le).trans (by rw [← EReal.coe_add, add_sub_cancel])

/-- **Exact infimal-convolution attainment for a nonempty `Finset`-indexed convex intersection.**
On a finite-dimensional real inner product space `E`, if `{Z i}_{i ∈ s}` is a nonempty finite
family of convex subsets whose intrinsic interiors intersect, then every `y : E` decomposes as
`∑ i ∈ s, v i = y` with
`supportFun (innerₗ E) (⋂ i ∈ s, Z i) y = ∑ i ∈ s, supportFun (innerₗ E) (Z i) (v i)`. -/
theorem exists_sum_eq_and_supportFun_biInter_eq {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {Z : α → Set E} (hconv : ∀ i ∈ s, Convex ℝ (Z i))
    (hri : (⋂ i ∈ s, intrinsicInterior ℝ (Z i)).Nonempty) (y : E) :
    ∃ v : α → E, (∑ i ∈ s, v i = y) ∧
      supportFun (innerₗ E) (⋂ i ∈ s, Z i) y = ∑ i ∈ s, supportFun (innerₗ E) (Z i) (v i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing y with
  | singleton a => exact ⟨fun _ ↦ y, by simp, by simp⟩
  | cons a t hat ht ih =>
    rw [biInter_cons] at hri ⊢
    simp only [Finset.mem_cons, forall_eq_or_imp] at hconv
    have hri_t : (⋂ i ∈ t, intrinsicInterior ℝ (Z i)).Nonempty := hri.mono inter_subset_right
    have hri_eq_t := intrinsicInterior_biInter ht hconv.2 hri_t
    have hri_pair : (intrinsicInterior ℝ (Z a) ∩ intrinsicInterior ℝ (⋂ i ∈ t, Z i)).Nonempty := by
      rwa [hri_eq_t]
    obtain ⟨ya, yt, hy_add, hy_sup⟩ :=
      exists_add_eq_and_supportFun_inter_eq hconv.1 (convex_iInter₂ hconv.2) hri_pair y
    obtain ⟨vt, hvt_sum, hvt_sup⟩ := ih hconv.2 hri_t yt
    refine ⟨fun i ↦ if i = a then ya else vt i, ?_, ?_⟩
    · rw [Finset.sum_cons]; simp only [↓reduceIte]
      have hsum_t : ∑ i ∈ t, (if i = a then ya else vt i) = ∑ i ∈ t, vt i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [ne_of_mem_of_not_mem hi hat]
      rw [hsum_t, hvt_sum, hy_add]
    · rw [Finset.sum_cons]; simp only [↓reduceIte]
      have hsum_t : (∑ i ∈ t, supportFun (innerₗ E) (Z i) (if i = a then ya else vt i)) =
          ∑ i ∈ t, supportFun (innerₗ E) (Z i) (vt i) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [ne_of_mem_of_not_mem hi hat]
      rw [hsum_t, ← hvt_sup, hy_sup]

/-- **Exact infimal-convolution attainment for a finite-type convex intersection.** On a
finite-dimensional real inner product space `E`, for a nonempty finite index type `α` and convex
sets `Z : α → Set E` with `(⋂ i, intrinsicInterior ℝ (Z i)).Nonempty`, every `y : E` admits
`v : α → E` with `∑ i, v i = y` and
`supportFun (innerₗ E) (⋂ i, Z i) y = ∑ i, supportFun (innerₗ E) (Z i) (v i)`. -/
theorem exists_sum_eq_and_supportFun_iInter_eq {α : Type*} [Fintype α] [Nonempty α]
    {Z : α → Set E} (hconv : ∀ i, Convex ℝ (Z i))
    (hri : (⋂ i, intrinsicInterior ℝ (Z i)).Nonempty) (y : E) :
    ∃ v : α → E, (∑ i, v i = y) ∧
      supportFun (innerₗ E) (⋂ i, Z i) y = ∑ i, supportFun (innerₗ E) (Z i) (v i) := by
  simpa using exists_sum_eq_and_supportFun_biInter_eq (s := Finset.univ) Finset.univ_nonempty
    (fun i _ ↦ hconv i) (by simpa using hri) y

/-- **Minimum characterization of the intersected support function as an exact infimal
convolution.** Under `(⋂ i, intrinsicInterior ℝ (Z i)).Nonempty`, the value
`supportFun (innerₗ E) (⋂ i, Z i) y` is the least element of
`{∑ i, supportFun (innerₗ E) (Z i) (v i) | ∑ i, v i = y}`. -/
theorem isLeast_sum_supportFun_of_iInter {α : Type*} [Fintype α] [Nonempty α]
    {Z : α → Set E} (hconv : ∀ i, Convex ℝ (Z i))
    (hri : (⋂ i, intrinsicInterior ℝ (Z i)).Nonempty) (y : E) :
    IsLeast
      {val : EReal | ∃ v : α → E, (∑ i, v i = y) ∧ val = ∑ i, supportFun (innerₗ E) (Z i) (v i)}
      (supportFun (innerₗ E) (⋂ i, Z i) y) :=
  ⟨let ⟨v, hv_sum, hv_eq⟩ := exists_sum_eq_and_supportFun_iInter_eq hconv hri y; ⟨v, hv_sum, hv_eq⟩,
   fun _ ⟨_, hv_sum, hval⟩ ↦ hval ▸ supportFun_iInter_le_sum hv_sum⟩

/-- **Robust linear inequality decomposition over a binary convex intersection.** On a
finite-dimensional real inner product space `E`, if `Z₁` and `Z₂` are convex sets with
`(intrinsicInterior ℝ Z₁ ∩ intrinsicInterior ℝ Z₂).Nonempty`, then `a₀ + ⟪w, z⟫_ℝ ≤ b` holds for
all `z ∈ Z₁ ∩ Z₂` if and only if there exist `y₁, y₂ : E` with `y₁ + y₂ = w` and
`(a₀ : EReal) + (supportFun (innerₗ E) Z₁ y₁ + supportFun (innerₗ E) Z₂ y₂) ≤ (b : EReal)`. -/
theorem forall_mem_inter_add_inner_le_iff {Z₁ Z₂ : Set E} (h₁ : Convex ℝ Z₁)
    (h₂ : Convex ℝ Z₂) (hri : (intrinsicInterior ℝ Z₁ ∩ intrinsicInterior ℝ Z₂).Nonempty)
    (a₀ b : ℝ) (w : E) :
    (∀ z ∈ Z₁ ∩ Z₂, a₀ + ⟪w, z⟫_ℝ ≤ b) ↔
      ∃ y₁ y₂ : E, y₁ + y₂ = w ∧
        (a₀ : EReal) + (supportFun (innerₗ E) Z₁ y₁ + supportFun (innerₗ E) Z₂ y₂) ≤
          (b : EReal) := by
  refine ⟨fun h ↦ ?_, forall_mem_inter_add_inner_le_of_exists⟩
  obtain ⟨y₁, y₂, hy, heq⟩ := exists_add_eq_and_supportFun_inter_eq h₁ h₂ hri w
  exact ⟨y₁, y₂, hy, heq ▸ (forall_mem_add_inner_le_iff_supportFun _ a₀ b w).1 h⟩

/-- **Robust linear inequality decomposition over a finite convex intersection
(Ben-Tal, den Hertog, and Vial).** On a finite-dimensional real inner product space `E`, for a
nonempty finite family of convex sets `Z : α → Set E` with
`(⋂ i, intrinsicInterior ℝ (Z i)).Nonempty`, `a₀ + ⟪w, z⟫_ℝ ≤ b` holds for all `z ∈ ⋂ i, Z i` if
and only if there exists `v : α → E` with `∑ i, v i = w` and
`(a₀ : EReal) + ∑ i, supportFun (innerₗ E) (Z i) (v i) ≤ (b : EReal)`. -/
theorem forall_mem_iInter_add_inner_le_iff {α : Type*} [Fintype α] [Nonempty α]
    {Z : α → Set E} (hconv : ∀ i, Convex ℝ (Z i))
    (hri : (⋂ i, intrinsicInterior ℝ (Z i)).Nonempty) (a₀ b : ℝ) (w : E) :
    (∀ z ∈ ⋂ i, Z i, a₀ + ⟪w, z⟫_ℝ ≤ b) ↔
      ∃ v : α → E, (∑ i, v i = w) ∧
        (a₀ : EReal) + ∑ i, supportFun (innerₗ E) (Z i) (v i) ≤ (b : EReal) := by
  refine ⟨fun h ↦ ?_, forall_mem_iInter_add_inner_le_of_exists⟩
  obtain ⟨v, hv_sum, hv_eq⟩ := exists_sum_eq_and_supportFun_iInter_eq hconv hri w
  exact ⟨v, hv_sum, hv_eq ▸ (forall_mem_add_inner_le_iff_supportFun _ a₀ b w).1 h⟩

end ExactAttainment

end SupportFunIntersection

/-! ### 3. Sharpness of the relative-interior qualification in `EuclideanSpace ℝ (Fin 2)` -/

section TangencyCounterexample

/-- The closed Euclidean disk of radius `1` centered at `(0, 1)` in `EuclideanSpace ℝ (Fin 2)`,
tangent to the horizontal axis at the origin. -/
noncomputable def tangentUpperDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 1

/-- Explicit closed-ball definition of `tangentUpperDisk` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem tangentUpperDisk_def :
    tangentUpperDisk =
      Metric.closedBall (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 1 := (rfl)

/-- A point `z : EuclideanSpace ℝ (Fin 2)` belongs to `tangentUpperDisk` if and only if it lies in
the closed Euclidean unit ball centered at `(0, 1)`. -/
@[simp, grind =] theorem mem_tangentUpperDisk_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ tangentUpperDisk ↔
      z ∈ Metric.closedBall (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 1 :=
  (Iff.rfl)

/-- The closed lower half-plane `{z | z 1 ≤ 0}` in `EuclideanSpace ℝ (Fin 2)`. -/
def lowerHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 1 ≤ 0}

/-- Explicit set-builder definition of `lowerHalfPlane` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem lowerHalfPlane_def : lowerHalfPlane = {z : EuclideanSpace ℝ (Fin 2) | z 1 ≤ 0} := (rfl)

/-- A point `z : EuclideanSpace ℝ (Fin 2)` belongs to `lowerHalfPlane` if and only if `z 1 ≤ 0`. -/
@[simp, grind =] theorem mem_lowerHalfPlane_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ lowerHalfPlane ↔ z 1 ≤ 0 := (Iff.rfl)

/-- `tangentUpperDisk` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_tangentUpperDisk : IsClosed tangentUpperDisk :=
  tangentUpperDisk_def ▸ Metric.isClosed_closedBall

/-- `tangentUpperDisk` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_tangentUpperDisk : Convex ℝ tangentUpperDisk :=
  tangentUpperDisk_def ▸ convex_closedBall _ 1

private lemma zero_mem_tangentUpperDisk : (0 : EuclideanSpace ℝ (Fin 2)) ∈ tangentUpperDisk := by
  rw [mem_tangentUpperDisk_iff, Metric.mem_closedBall, dist_zero_left,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  norm_num

/-- `tangentUpperDisk` is nonempty. -/
theorem tangentUpperDisk_nonempty : tangentUpperDisk.Nonempty := ⟨0, zero_mem_tangentUpperDisk⟩

/-- `lowerHalfPlane` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_lowerHalfPlane : IsClosed lowerHalfPlane :=
  lowerHalfPlane_def ▸ isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const

/-- `lowerHalfPlane` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_lowerHalfPlane : Convex ℝ lowerHalfPlane := fun _ hx _ hy _ _ ha hb _ ↦ by
  simp only [mem_lowerHalfPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  nlinarith

private lemma zero_mem_lowerHalfPlane : (0 : EuclideanSpace ℝ (Fin 2)) ∈ lowerHalfPlane := by simp

/-- `lowerHalfPlane` is nonempty. -/
theorem lowerHalfPlane_nonempty : lowerHalfPlane.Nonempty := ⟨0, zero_mem_lowerHalfPlane⟩

private lemma norm_sq_sub_center_le_one_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ tangentUpperDisk ↔ z 0 ^ 2 + (z 1 - 1) ^ 2 ≤ 1 := by
  rw [mem_tangentUpperDisk_iff, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [one_pow]

/-- The tangent upper disk and the lower half-plane intersect solely at the origin. -/
theorem tangentUpperDisk_inter_lowerHalfPlane :
    tangentUpperDisk ∩ lowerHalfPlane = {(0 : EuclideanSpace ℝ (Fin 2))} := by
  ext z; simp only [mem_inter_iff, norm_sq_sub_center_le_one_iff, mem_lowerHalfPlane_iff,
    mem_singleton_iff]
  refine ⟨fun ⟨hdisk, hhalf⟩ ↦ ?_, fun hz ↦ by subst hz; norm_num⟩
  have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  ext i; fin_cases i <;> assumption

/-- The relative interiors of `tangentUpperDisk` and `lowerHalfPlane` are disjoint. -/
theorem intrinsicInterior_tangentUpperDisk_inter_lowerHalfPlane :
    intrinsicInterior ℝ tangentUpperDisk ∩ intrinsicInterior ℝ lowerHalfPlane = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨hz₁, hz₂⟩
  have hz_inter : z ∈ tangentUpperDisk ∩ lowerHalfPlane :=
    ⟨intrinsicInterior_subset hz₁, intrinsicInterior_subset hz₂⟩
  rw [tangentUpperDisk_inter_lowerHalfPlane, mem_singleton_iff] at hz_inter
  subst hz_inter
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1
  have hc_mem : c ∈ tangentUpperDisk :=
    mem_tangentUpperDisk_iff.2 (Metric.mem_closedBall_self zero_le_one)
  have hv : (0 : EuclideanSpace ℝ (Fin 2)) - c ∈ (affineSpan ℝ tangentUpperDisk).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ zero_mem_tangentUpperDisk)
      (subset_affineSpan ℝ _ hc_mem)
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz₁ hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.1 hε_pos
  rw [norm_sq_sub_center_le_one_iff] at hε_mem
  simp only [zero_sub, smul_neg, zero_add, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.isValue, ↓reduceIte, mul_zero, neg_zero, one_ne_zero, mul_one, c] at hε_mem
  nlinarith

/-- At the horizontal unit vector `(1, 0)`, the support function of
`tangentUpperDisk ∩ lowerHalfPlane` equals `0`. -/
theorem supportFun_tangentUpperDisk_inter_lowerHalfPlane :
    supportFun (innerₗ (EuclideanSpace ℝ (Fin 2))) (tangentUpperDisk ∩ lowerHalfPlane)
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) = 0 := by
  rw [tangentUpperDisk_inter_lowerHalfPlane, supportFun_apply]; simp

/-- For every decomposition `y₁ + y₂ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`, the sum of the
individual support functions on `tangentUpperDisk` and `lowerHalfPlane` is strictly positive. -/
theorem pos_supportFun_tangentUpperDisk_add_lowerHalfPlane {y₁ y₂ : EuclideanSpace ℝ (Fin 2)}
    (hy : y₁ + y₂ = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) :
    (0 : EReal) < supportFun (innerₗ _) tangentUpperDisk y₁ +
      supportFun (innerₗ _) lowerHalfPlane y₂ := by
  have hbot_disk := supportFun_ne_bot_of_nonempty tangentUpperDisk_nonempty y₁
  by_cases hy2_unbdd : y₂ 0 ≠ 0 ∨ y₂ 1 < 0
  · have htop : supportFun (innerₗ _) lowerHalfPlane y₂ = ⊤ := by
      rw [eq_top_iff]
      refine EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_
      rcases hy2_unbdd with hy20 | hy21
      · let z : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (r + 1) / y₂ 0 else 0
        have hz_mem : z ∈ lowerHalfPlane := by simp [z]
        have hval : ⟪z, y₂⟫_ℝ = r + 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [z, Fin.isValue, ↓reduceIte, RCLike.inner_apply, conj_trivial, one_ne_zero,
            mul_zero, add_zero]
          exact mul_div_cancel₀ (r + 1) hy20
        refine (EReal.coe_le_coe_iff.2 (le_of_lt (lt_add_one r))).trans ?_
        rw [← hval]; exact le_supportFun (innerₗ _) hz_mem y₂
      · let s : ℝ := max r 0 + 1
        have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right r 0) (lt_add_one _)
        have hs_gt : r < s := lt_of_le_of_lt (le_max_left r 0) (lt_add_one _)
        let z : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else s / y₂ 1
        have hz_mem : z ∈ lowerHalfPlane := by
          simp only [mem_lowerHalfPlane_iff, z, Fin.isValue, one_ne_zero, ↓reduceIte]
          exact div_nonpos_of_nonneg_of_nonpos hs_pos.le hy21.le
        have hval : ⟪z, y₂⟫_ℝ = s := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [z, Fin.isValue, ↓reduceIte, RCLike.inner_apply, conj_trivial, mul_zero,
            one_ne_zero, zero_add]
          exact mul_div_cancel₀ s hy21.ne
        refine (EReal.coe_le_coe_iff.2 hs_gt.le).trans ?_
        rw [← hval]; exact le_supportFun (innerₗ _) hz_mem y₂
    rw [htop, EReal.add_top_of_ne_bot hbot_disk]
    exact EReal.coe_lt_top 0
  · push Not at hy2_unbdd
    obtain ⟨hy20, hy21⟩ := hy2_unbdd
    have hy10 : y₁ 0 = 1 := by
      simpa [hy20] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy
    let t : ℝ := y₂ 1
    have ht_nonneg : 0 ≤ t := hy21
    have hy11 : y₁ 1 = -t := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hy
      simp only [PiLp.add_apply, Fin.isValue, one_ne_zero, ↓reduceIte] at h1; linarith
    let u : ℝ := 1 / (t + 1)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then 2 * u / (1 + u ^ 2) else 2 * u ^ 2 / (1 + u ^ 2)
    have hz_disk : z ∈ tangentUpperDisk := by
      rw [norm_sq_sub_center_le_one_iff]
      simp only [z, Fin.isValue, ↓reduceIte, one_ne_zero]
      have hden : 1 + u ^ 2 ≠ 0 := by positivity
      exact (show (2 * u / (1 + u ^ 2)) ^ 2 + (2 * u ^ 2 / (1 + u ^ 2) - 1) ^ 2 = 1 by
        field_simp; ring).le
    have hz_pos : 0 < ⟪z, y₁⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [z, Fin.isValue, ↓reduceIte, RCLike.inner_apply, conj_trivial, hy10, one_mul,
        one_ne_zero, hy11, neg_mul]
      have hcalc : 2 * u / (1 + u ^ 2) + -(t * (2 * u ^ 2 / (1 + u ^ 2))) =
          2 / ((t + 1) ^ 2 * (1 + u ^ 2)) := by
        have ht1 : t + 1 ≠ 0 := by positivity
        have hden : 1 + u ^ 2 ≠ 0 := by positivity
        dsimp [u] at hden ⊢; field_simp; ring
      rw [hcalc]; positivity
    have hpos_disk : (0 : EReal) < supportFun (innerₗ _) tangentUpperDisk y₁ :=
      (EReal.coe_lt_coe_iff.2 hz_pos).trans_le (le_supportFun (innerₗ _) hz_disk y₁)
    have h0_half : (0 : EReal) ≤ supportFun (innerₗ _) lowerHalfPlane y₂ := by
      simpa using le_supportFun (innerₗ _) zero_mem_lowerHalfPlane y₂
    exact add_pos_of_pos_of_nonneg hpos_disk h0_half

/-- **Sharpness of the relative-interior qualification in `EuclideanSpace ℝ (Fin 2)`.** Both
`tangentUpperDisk` and `lowerHalfPlane` are nonempty closed convex sets with
`tangentUpperDisk ∩ lowerHalfPlane = {0}` and disjoint intrinsic interiors; at `w = (1, 0)`,
`supportFun (innerₗ _) (tangentUpperDisk ∩ lowerHalfPlane) w = 0`, yet
`0 < supportFun (innerₗ _) tangentUpperDisk y₁ + supportFun (innerₗ _) lowerHalfPlane y₂` for all
`y₁ + y₂ = w`, so infimal-convolution attainment fails strictly. -/
theorem not_exists_supportFun_inter_attainment_tangentDisk :
    IsClosed tangentUpperDisk ∧ Convex ℝ tangentUpperDisk ∧ tangentUpperDisk.Nonempty ∧
      IsClosed lowerHalfPlane ∧ Convex ℝ lowerHalfPlane ∧ lowerHalfPlane.Nonempty ∧
      tangentUpperDisk ∩ lowerHalfPlane = {(0 : EuclideanSpace ℝ (Fin 2))} ∧
      intrinsicInterior ℝ tangentUpperDisk ∩ intrinsicInterior ℝ lowerHalfPlane = ∅ ∧
      supportFun (innerₗ _) (tangentUpperDisk ∩ lowerHalfPlane)
        (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) = 0 ∧
      (∀ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
        y₁ + y₂ = (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) →
          (0 : EReal) < supportFun (innerₗ _) tangentUpperDisk y₁ +
            supportFun (innerₗ _) lowerHalfPlane y₂) ∧
      ¬ ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
        y₁ + y₂ = (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∧
          supportFun (innerₗ _) (tangentUpperDisk ∩ lowerHalfPlane)
            (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) =
            supportFun (innerₗ _) tangentUpperDisk y₁ +
              supportFun (innerₗ _) lowerHalfPlane y₂ := by
  refine ⟨isClosed_tangentUpperDisk, convex_tangentUpperDisk, tangentUpperDisk_nonempty,
    isClosed_lowerHalfPlane, convex_lowerHalfPlane, lowerHalfPlane_nonempty,
    tangentUpperDisk_inter_lowerHalfPlane, intrinsicInterior_tangentUpperDisk_inter_lowerHalfPlane,
    supportFun_tangentUpperDisk_inter_lowerHalfPlane,
    fun y₁ y₂ hy ↦ pos_supportFun_tangentUpperDisk_add_lowerHalfPlane hy, ?_⟩
  rintro ⟨y₁, y₂, hy, heq⟩
  have hpos := pos_supportFun_tangentUpperDisk_add_lowerHalfPlane hy
  rw [← heq, supportFun_tangentUpperDisk_inter_lowerHalfPlane] at hpos
  exact lt_irrefl (0 : EReal) hpos

end TangencyCounterexample

end Optimization
