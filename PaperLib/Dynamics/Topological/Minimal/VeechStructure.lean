module

public import PaperLib.Dynamics.Minimal.Equicontinuous.Basic
public import PaperLib.Dynamics.Minimal.StrictlyAI

import PaperLib.Dynamics.Topological.Minimal.Veech.Tower
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# The Veech Structure Theorem for Point-Distal Flows

This module proves the Veech–Ellis structure theorem for metrizable point-distal flows of countable
groups, its equicontinuous base case, a sharpness counterexample, and Veech's
nontrivial equicontinuous factor theorem:
1. **Equicontinuous base case** (`PaperLib.MulAction.isStrictlyAI_of_isUniformEquicontinuous`,
   proved under standard Lean axioms): every nonempty compact metrizable minimal uniformly
   equicontinuous group action admits a `StrictlyAITower` of height $1$ via the supremum
   $G$-invariant metric.
2. **Sharpness of the distal-point hypothesis**
   (`PaperLib.MulAction.exists_isMinimal_not_exists_isStrictlyAI_almostOneToOneFactor`, proved
   under standard Lean axioms): there exists a countable group acting minimally and proximally on
   the circle $S^1$ (hence without distal points) admitting no minimal strictly almost-isometric
   extension.
3. **Veech–Ellis structure theorem**
   (`PaperLib.MulAction.exists_isStrictlyAI_almostOneToOneFactor`): every minimal action of a
   countable group on a compact metrizable uniform space possessing a distal point admits a compact
   metrizable minimal strictly almost-isometric almost one-to-one extension.
4. **Nontrivial equicontinuous factor corollary**
   (`PaperLib.MulAction.exists_nontrivial_equicontinuous_factor_of_isPointDistal`): every minimal
   action of a countable group on a nontrivial compact metrizable uniform space possessing a distal
   point admits a nontrivial minimal uniformly equicontinuous factor.

## Main declarations

- `PaperLib.MulAction.isStrictlyAI_of_isUniformEquicontinuous`
- `PaperLib.MulAction.exists_isMinimal_not_exists_isStrictlyAI_almostOneToOneFactor`
- `PaperLib.MulAction.exists_isStrictlyAI_almostOneToOneFactor`
- `PaperLib.MulAction.exists_nontrivial_equicontinuous_factor_of_isPointDistal`

## Proof of the structure theorem

The proof uses a minimal left ideal as a common domain for all stages. The relative
equicontinuity argument is in `Veech.Relative`. The construction and termination of
the tower are in `Veech.Tower`. Lean proof of the structure theorem by
Chunqing Liu, Chuyu Liu.

## References

* W. A. Veech, *Point-distal flows*, Amer. J. Math. 92 (1970), 205–242.
  The original structure theorem assumes a residual set of distal points.
  Theorem 6.1 gives the nontrivial equicontinuous factor. DOI 10.2307/2373504.
* R. Ellis, *The Veech structure theorem*, Trans. Amer. Math. Soc. 186 (1973), 203–218.
  Ellis removes the residuality hypothesis. See Proposition 1.3 on open point-distal extensions.
  DOI 10.1090/S0002-9947-1973-0350712-1.
* J. de Vries, *Elements of Topological Dynamics*, Kluwer Academic Publishers (1993),
  Chapter VI, Theorem 4.26 and Remark 4.29 for the metrizable structure theorem.
  DOI 10.1007/978-94-015-8171-4.
* Su Gao, Hanfeng Li, Ruiwen Li, *On the denseness of distal points*, arXiv:2607.26446 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe u

open Filter Function MulAction Set Topology TopologicalSpace
open scoped OnePoint Uniformity

namespace PaperLib.MulAction

/-! ### 1. Base Case: Uniformly Equicontinuous Minimal Flows are Strictly `AI` -/

section EquicontinuousBaseCase

private lemma exists_invariant_metric_of_isUniformEquicontinuous {G : Type*} {X : Type u} [Group G]
    [UniformSpace X] [CompactSpace X] [MetrizableSpace X] [MulAction G X]
    [IsUniformEquicontinuous G X] :
    ∃ d : X × X → ℝ, Continuous d ∧ (∀ p, 0 ≤ d p) ∧ (∀ x : X, d (x, x) = 0) ∧
      (∀ x y : X, d (x, y) = 0 → x = y) ∧ (∀ x y : X, d (y, x) = d (x, y)) ∧
      (∀ x y z : X, d (x, z) ≤ d (x, y) + d (y, z)) ∧
      (∀ (g : G) (x y : X), d (g • x, g • y) = d (x, y)) := by
  let ms : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let d₀ : X → X → ℝ := @dist X ms.toDist
  have hd₀_cont : Continuous (fun p : X × X ↦ d₀ p.1 p.2) :=
    @continuous_dist X ms.toPseudoMetricSpace
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hd₀_cont.continuousOn
  have hbdd : ∀ x y : X, BddAbove (Set.range fun g : G ↦ d₀ (g • x) (g • y)) := fun x y ↦
    ⟨M, by rintro _ ⟨g, rfl⟩; exact hM ⟨(g • x, g • y), Set.mem_univ _, rfl⟩⟩
  let d : X × X → ℝ := fun p ↦ ⨆ g : G, d₀ (g • p.1) (g • p.2)
  have hd_nonneg : ∀ p : X × X, 0 ≤ d p := fun p ↦
    le_ciSup_of_le (hbdd p.1 p.2) (1 : G) (@dist_nonneg X ms.toPseudoMetricSpace _ _)
  have hd_refl : ∀ x : X, d (x, x) = 0 := fun x ↦ by simp [d, d₀]
  have hd_eq : ∀ x y : X, d (x, y) = 0 → x = y := fun x y h0 ↦ by
    have hle : d₀ x y ≤ d (x, y) := by
      simpa [one_smul] using le_ciSup (hbdd x y) (1 : G)
    have hnonneg : 0 ≤ d₀ x y := @dist_nonneg X ms.toPseudoMetricSpace x y
    exact @eq_of_dist_eq_zero X ms x y (le_antisymm (hle.trans_eq h0) hnonneg)
  have hd_symm : ∀ x y : X, d (y, x) = d (x, y) := fun x y ↦ by
    simp only [d, d₀, @dist_comm X ms.toPseudoMetricSpace]
  have hd_tri : ∀ x y z : X, d (x, z) ≤ d (x, y) + d (y, z) := fun x y z ↦
    ciSup_le fun g ↦ (@dist_triangle X ms.toPseudoMetricSpace (g • x) (g • y) (g • z)).trans
      (add_le_add (le_ciSup (hbdd x y) g) (le_ciSup (hbdd y z) g))
  have hd_inv : ∀ (h : G) (x y : X), d (h • x, h • y) = d (x, y) := fun h x y ↦
    le_antisymm
      (ciSup_le fun g ↦ by rw [← mul_smul, ← mul_smul]; exact le_ciSup (hbdd x y) (g * h))
      (ciSup_le fun g ↦ by
        simpa [mul_smul] using le_ciSup (hbdd (h • x) (h • y)) (g * h⁻¹))
  have hd_cont : Continuous d := by
    have huc_id : @UniformContinuous X X ‹UniformSpace X› ms.toUniformSpace id :=
      @CompactSpace.uniformContinuous_of_continuous X X ‹UniformSpace X› ms.toUniformSpace
        ‹CompactSpace X› id continuous_id
    refine continuous_iff_continuousAt.mpr fun ⟨x₀, y₀⟩ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hε3 : 0 < ε / 3 := by positivity
    have hV : {q : X × X | d₀ q.1 q.2 < ε / 3} ∈ 𝓤 X :=
      huc_id (@Metric.dist_mem_uniformity X ms.toPseudoMetricSpace (ε / 3) hε3)
    obtain ⟨U, hU, hU_eq⟩ :=
      isUniformEquicontinuous_iff_entourage.mp ‹IsUniformEquicontinuous G X› _ hV
    have hnhds : ({x : X | (x₀, x) ∈ U} ×ˢ {y : X | (y₀, y) ∈ U}) ∈ 𝓝 (x₀, y₀) :=
      prod_mem_nhds (mem_nhds_left x₀ hU) (mem_nhds_left y₀ hU)
    refine Filter.mem_of_superset hnhds ?_
    rintro ⟨x, y⟩ ⟨hxU, hyU⟩
    have hd₀_comm : ∀ a b : X, d₀ a b = d₀ b a := @dist_comm X ms.toPseudoMetricSpace
    have h1 : d (x, y) ≤ d (x₀, y₀) + 2 * (ε / 3) := by
      refine ciSup_le fun g ↦ ?_
      have hgx : d₀ (g • x) (g • x₀) < ε / 3 := hd₀_comm (g • x) (g • x₀) ▸ hU_eq hxU g
      have hgy : d₀ (g • y₀) (g • y) < ε / 3 := hU_eq hyU g
      have hmid : d₀ (g • x₀) (g • y₀) ≤ d (x₀, y₀) := le_ciSup (hbdd x₀ y₀) g
      have htri1 := @dist_triangle X ms.toPseudoMetricSpace (g • x) (g • x₀) (g • y)
      have htri2 := @dist_triangle X ms.toPseudoMetricSpace (g • x₀) (g • y₀) (g • y)
      linarith
    have h2 : d (x₀, y₀) ≤ d (x, y) + 2 * (ε / 3) := by
      refine ciSup_le fun g ↦ ?_
      have hgx : d₀ (g • x₀) (g • x) < ε / 3 := hU_eq hxU g
      have hgy : d₀ (g • y) (g • y₀) < ε / 3 := hd₀_comm (g • y) (g • y₀) ▸ hU_eq hyU g
      have hmid : d₀ (g • x) (g • y) ≤ d (x, y) := le_ciSup (hbdd x y) g
      have htri1 := @dist_triangle X ms.toPseudoMetricSpace (g • x₀) (g • x) (g • y₀)
      have htri2 := @dist_triangle X ms.toPseudoMetricSpace (g • x) (g • y) (g • y₀)
      linarith
    change |d (x, y) - d (x₀, y₀)| < ε
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  exact ⟨d, hd_cont, hd_nonneg, hd_refl, hd_eq, hd_symm, hd_tri, hd_inv⟩

/-- Every nonempty compact metrizable minimal uniformly equicontinuous group action is strictly
almost-isometric (`AI`), admitting a strictly `AI` tower of ordinal height $1$. -/
theorem isStrictlyAI_of_isUniformEquicontinuous {G : Type*} {X : Type u} [Group G]
    [UniformSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    [MulAction G X] [MulAction.IsMinimal G X] [IsUniformEquicontinuous G X] :
    IsStrictlyAI G X := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨d, hd_cont, hd_nonneg, hd_refl, hd_eq, hd_symm, hd_tri, hd_inv⟩ :=
    exists_invariant_metric_of_isUniformEquicontinuous (G := G) (X := X)
  let α₁ : Ordinal.{0} := Order.succ (0 : Ordinal.{0})
  have hα₁_ne : α₁ ≠ 0 := (Order.lt_succ (0 : Ordinal.{0})).ne'
  have cInst : ∀ i : Set.Iic α₁, CompactSpace {x : X // i.val = 0 → x = x₀} := fun i ↦ by
    by_cases hi : i.val = 0
    · have hcpt : IsCompact {x : X | i.val = 0 → x = x₀} := by
        convert isCompact_singleton (x := x₀) using 1
        ext x; simp [hi]
      exact isCompact_iff_compactSpace.mp hcpt
    · have hcpt : IsCompact {x : X | i.val = 0 → x = x₀} := by
        convert isCompact_univ (X := X) using 1
        ext x; simp [hi]
      exact isCompact_iff_compactSpace.mp hcpt
  let smulFn (i : Set.Iic α₁) (g : G) (z : {x : X // i.val = 0 → x = x₀}) :
      {x : X // i.val = 0 → x = x₀} :=
    if hi : i.val = 0 then ⟨x₀, fun _ ↦ rfl⟩ else ⟨g • z.val, fun h0 ↦ absurd h0 hi⟩
  let aInst : ∀ i : Set.Iic α₁, MulAction G {x : X // i.val = 0 → x = x₀} := fun i ↦
    { smul := smulFn i
      one_smul z := Subtype.ext (by
        change (smulFn i 1 z).val = z.val
        dsimp only [smulFn]
        split_ifs with hi
        · exact (z.property hi).symm
        · exact one_smul G z.val)
      mul_smul g₁ g₂ z := Subtype.ext (by
        change (smulFn i (g₁ * g₂) z).val = (smulFn i g₁ (smulFn i g₂ z)).val
        dsimp only [smulFn]
        split_ifs with hi
        · rfl
        · exact mul_smul g₁ g₂ z.val) }
  have csInst : ∀ i : Set.Iic α₁,
      @ContinuousConstSMul G {x : X // i.val = 0 → x = x₀} inferInstance (aInst i).toSMul := fun i ↦
    { continuous_const_smul g := by
        change Continuous (smulFn i g)
        by_cases hi : i.val = 0
        · have heq : smulFn i g = fun _ ↦ ⟨x₀, fun _ ↦ rfl⟩ := by
            ext z; simp [smulFn, hi]
          rw [heq]; exact continuous_const
        · have heq : smulFn i g = fun z ↦ ⟨g • z.val, fun h0 ↦ absurd h0 hi⟩ := by
            ext z; simp [smulFn, hi]
          rw [heq]
          exact Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtypeVal) _ }
  have minInst : ∀ i : Set.Iic α₁,
      @MulAction.IsMinimal G {x : X // i.val = 0 → x = x₀} _ inferInstance (aInst i) := fun i ↦ by
    let _ := aInst i
    by_cases hi : i.val = 0
    · refine @MulAction.IsMinimal.mk G {x : X // i.val = 0 → x = x₀} _ inferInstance (aInst i)
        fun z ↦ dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun w ↦ subset_closure ?_)
      refine ⟨1, Subtype.ext ?_⟩
      have hw : w.val = x₀ := w.property hi
      change (smulFn i 1 z).val = w.val
      simp [smulFn, hi, hw]
    · let e_i : X ≃ₜ {x : X // i.val = 0 → x = x₀} :=
        { toFun x := ⟨x, fun h0 ↦ absurd h0 hi⟩
          invFun z := z.val
          left_inv _ := rfl
          right_inv _ := Subtype.ext rfl
          continuous_toFun := Continuous.subtype_mk continuous_id _
          continuous_invFun := continuous_subtypeVal }
      exact MulAction.IsMinimal.of_surjective_equivariant (M := G) (N := G) (φ := fun g ↦ g)
        e_i.continuous e_i.surjective fun g x ↦ Subtype.ext (by
          change g • x = (smulFn i g (e_i x)).val
          simp [smulFn, e_i, hi])
  let pr : ∀ ⦃i j : Set.Iic α₁⦄, i ≤ j →
      {x : X // j.val = 0 → x = x₀} → {x : X // i.val = 0 → x = x₀} := fun i j _ z ↦
    if hi : i.val = 0 then ⟨x₀, fun _ ↦ rfl⟩ else ⟨z.val, fun h0 ↦ absurd h0 hi⟩
  have hne_of_le : ∀ {i j : Set.Iic α₁}, i ≤ j → i.val ≠ 0 → j.val ≠ 0 :=
    fun hij hi hj0 ↦ hi (le_antisymm ((Subtype.mk_le_mk.mp hij).trans_eq hj0) zero_le)
  have hpr_fac : ∀ ⦃i j : Set.Iic α₁⦄ (hij : i ≤ j),
      @IsFactorMap G {x : X // j.val = 0 → x = x₀} {x : X // i.val = 0 → x = x₀}
        inferInstance inferInstance (aInst j).toSMul (aInst i).toSMul (pr hij) := fun i j hij ↦ by
    let _ := aInst i; let _ := aInst j
    refine isFactorMap_iff.mpr ⟨?_, ?_, ?_⟩
    · by_cases hi : i.val = 0
      · have heq : pr hij = fun _ ↦ (⟨x₀, fun _ ↦ rfl⟩ : {x : X // i.val = 0 → x = x₀}) := by
          ext z; simp [pr, hi]
        rw [heq]; exact continuous_const
      · have heq : pr hij =
            fun z ↦ (⟨z.val, fun h0 ↦ absurd h0 hi⟩ : {x : X // i.val = 0 → x = x₀}) := by
          ext z; simp [pr, hi]
        rw [heq]; exact Continuous.subtype_mk continuous_subtypeVal _
    · intro w
      by_cases hi : i.val = 0
      · refine ⟨⟨x₀, fun _ ↦ rfl⟩, Subtype.ext ?_⟩
        simp [pr, hi, w.property hi]
      · have hj : j.val ≠ 0 := hne_of_le hij hi
        refine ⟨⟨w.val, fun h0 ↦ absurd h0 hj⟩, Subtype.ext ?_⟩
        simp [pr, hi]
    · intro g z
      ext
      change (pr hij (smulFn j g z)).val = (smulFn i g (pr hij z)).val
      by_cases hi : i.val = 0
      · simp [pr, smulFn, hi]
      · have hj : j.val ≠ 0 := hne_of_le hij hi
        simp [pr, smulFn, hi, hj]
  have hpr_refl : ∀ (i : Set.Iic α₁) (z : {x : X // i.val = 0 → x = x₀}), pr (le_refl i) z = z :=
    fun i z ↦ by
      ext; by_cases hi : i.val = 0
      · simp [pr, hi, z.property hi]
      · simp [pr, hi]
  have hpr_comp : ∀ ⦃i j k : Set.Iic α₁⦄ (hij : i ≤ j) (hjk : j ≤ k)
      (z : {x : X // k.val = 0 → x = x₀}), pr hij (pr hjk z) = pr (hij.trans hjk) z :=
    fun i j k hij hjk z ↦ by
      ext; by_cases hi : i.val = 0
      · simp [pr, hi]
      · have hj : j.val ≠ 0 := hne_of_le hij hi
        simp [pr, hi, hj]
  have hstep : ∀ (β : Ordinal.{0}) (hβ : β < α₁),
      @IsAlmostOneToOneFactor G _ _ inferInstance inferInstance (aInst _).toSMul (aInst _).toSMul
        (pr (show (⟨β, hβ.le⟩ : Set.Iic α₁) ≤
          ⟨Order.succ β, Order.succ_le_of_lt hβ⟩ from Order.le_succ β)) ∨
      @IsIsometricFactor G _ _ inferInstance inferInstance (aInst _).toSMul (aInst _).toSMul
        (pr (show (⟨β, hβ.le⟩ : Set.Iic α₁) ≤
          ⟨Order.succ β, Order.succ_le_of_lt hβ⟩ from Order.le_succ β)) := fun β hβ ↦ by
    have hβ0 : β = 0 := le_antisymm (Order.lt_succ_iff.mp hβ) zero_le
    let i₀ : Set.Iic α₁ := ⟨β, hβ.le⟩
    let i₁ : Set.Iic α₁ := ⟨Order.succ β, Order.succ_le_of_lt hβ⟩
    have hi₁_ne : i₁.val ≠ 0 := by
      change Order.succ β ≠ 0
      rw [hβ0]; exact hα₁_ne
    let _ := aInst i₀; let _ := aInst i₁
    right
    refine isIsometricFactor_iff.mpr ⟨hpr_fac (show i₀ ≤ i₁ from Order.le_succ β), ?_⟩
    refine ⟨fun p ↦ d (p.val.1.val, p.val.2.val), ?_, fun _ ↦ hd_nonneg _,
      fun z ↦ hd_refl z.val, fun p hp ↦ Subtype.ext (hd_eq _ _ hp),
      fun _ ↦ hd_symm _ _, fun z₁ z₂ z₃ _ _ ↦ hd_tri z₁.val z₂.val z₃.val,
      fun g z₁ z₂ _ _ ↦ ?_⟩
    · exact hd_cont.comp
        ((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)))
    · have hg₁ : (g • z₁).val = g • z₁.val := by
        change (smulFn i₁ g z₁).val = g • z₁.val
        simp [smulFn, hi₁_ne]
      have hg₂ : (g • z₂).val = g • z₂.val := by
        change (smulFn i₁ g z₂).val = g • z₂.val
        simp [smulFn, hi₁_ne]
      dsimp only
      rw [hg₁, hg₂]
      exact hd_inv g z₁.val z₂.val
  have hlim : ∀ (β : Ordinal.{0}) (hβ : β ≤ α₁), Order.IsSuccLimit β →
      Bijective (fun (x : {x : X // (⟨β, hβ⟩ : Set.Iic α₁).val = 0 → x = x₀}) ↦
        (⟨fun (γ : Set.Iio β) ↦
            pr (show (⟨γ.val, γ.property.le.trans hβ⟩ : Set.Iic α₁) ≤
              ⟨β, hβ⟩ from γ.property.le) x,
          fun ⦃γ₁ γ₂ : Set.Iio β⦄ (h₁₂ : γ₁ ≤ γ₂) ↦ hpr_comp
            (show (⟨γ₁.val, γ₁.property.le.trans hβ⟩ : Set.Iic α₁) ≤
              ⟨γ₂.val, γ₂.property.le.trans hβ⟩ from h₁₂)
            (show (⟨γ₂.val, γ₂.property.le.trans hβ⟩ : Set.Iic α₁) ≤
              ⟨β, hβ⟩ from γ₂.property.le) x⟩ :
          {f : ∀ γ : Set.Iio β,
              {x : X // (⟨γ.val, γ.property.le.trans hβ⟩ : Set.Iic α₁).val = 0 → x = x₀} //
            ∀ ⦃γ₁ γ₂ : Set.Iio β⦄ (h₁₂ : γ₁ ≤ γ₂),
              pr (show (⟨γ₁.val, γ₁.property.le.trans hβ⟩ : Set.Iic α₁) ≤
                ⟨γ₂.val, γ₂.property.le.trans hβ⟩ from h₁₂) (f γ₂) = f γ₁})) := fun β hβ hβlim ↦ by
    exfalso
    rcases lt_or_eq_of_le hβ with hlt | rfl
    · have h0 : β = 0 := le_antisymm (Order.lt_succ_iff.mp hlt) zero_le
      subst h0
      exact hβlim.not_isMin (by simp)
    · exact Order.not_isSuccLimit_succ (0 : Ordinal.{0}) hβlim
  let i_top : Set.Iic α₁ := ⟨α₁, Set.mem_Iic.mpr le_rfl⟩
  let _ := aInst i_top
  let topHomeo : {x : X // i_top.val = 0 → x = x₀} ≃ₜ X :=
    { toFun z := z.val
      invFun x := ⟨x, fun h0 ↦ absurd h0 hα₁_ne⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  exact isStrictlyAI_iff.mpr ⟨{
    α := α₁
    space := fun i ↦ {x : X // i.val = 0 → x = x₀}
    instUniform := fun _ ↦ inferInstance
    instCompact := cInst
    instMetrizable := fun i ↦ MetrizableSpace.subtype {x : X | i.val = 0 → x = x₀}
    instAction := aInst
    instContSMul := csInst
    instMinimal := minInst
    proj := pr
    isFactorMap_proj := hpr_fac
    proj_refl := hpr_refl
    proj_comp := hpr_comp
    step := hstep
    limit_bijective := hlim
    nonempty_zero := ⟨⟨x₀, fun _ ↦ rfl⟩⟩
    subsingleton_zero := ⟨fun z₁ z₂ ↦ Subtype.ext ((z₁.property rfl).trans (z₂.property rfl).symm)⟩
    topHomeomorph := topHomeo
    topHomeomorph_smul := fun g z ↦ by
      change (smulFn i_top g z).val = g • z.val
      simp [smulFn, i_top, hα₁_ne]
  }⟩

end EquicontinuousBaseCase

/-! ### 2. Hypothesis Sharpness: Minimal Proximal Circle Action without Distal Points -/

section SharpnessCounterexample

private lemma countable_subgroup_closure {H : Type*} [Group H] {S : Set H} (hS : S.Countable) :
    Countable (Subgroup.closure S) := by
  have : Countable S := hS.to_subtype
  let stepFn : S × Bool → H → H := fun p acc ↦ (if p.2 then p.1.val else p.1.val⁻¹) * acc
  let evalWord : List (S × Bool) → H := fun w ↦ w.foldr stepFn 1
  have heval_append : ∀ w₁ w₂ : List (S × Bool),
      evalWord (w₁ ++ w₂) = evalWord w₁ * evalWord w₂ := by
    intro w₁ w₂
    induction w₁ with
    | nil => simp [evalWord]
    | cons p w₁ ih =>
      simp only [evalWord, List.cons_append, List.foldr_cons] at ih ⊢
      rw [ih]
      simp [stepFn, mul_assoc]
  have hinv : ∀ w : List (S × Bool), ∃ w' : List (S × Bool), evalWord w' = (evalWord w)⁻¹ := by
    intro w
    induction w with
    | nil => exact ⟨[], by simp [evalWord]⟩
    | cons p w ih =>
      obtain ⟨w', hw'⟩ := ih
      refine ⟨w' ++ [(p.1, !p.2)], ?_⟩
      rw [heval_append, hw']
      rcases p with ⟨s, (_ | _)⟩ <;> simp [evalWord, stepFn, mul_inv_rev]
  have hsub : (Subgroup.closure S : Set H) ⊆ Set.range evalWord := fun g hg ↦
    Subgroup.closure_induction
      (fun s hs ↦ ⟨[(⟨s, hs⟩, true)], by simp [evalWord, stepFn]⟩)
      ⟨[], rfl⟩
      (fun _ _ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ ++ w₂, by rw [heval_append, hw₁, hw₂]⟩)
      (fun _ _ ⟨w, hw⟩ ↦ let ⟨w', hw'⟩ := hinv w; ⟨w', hw ▸ hw'⟩)
      hg
  exact Set.Countable.to_subtype ((Set.countable_range evalWord).mono hsub)

private lemma eq_infty_or_exists_real {S : Type*} [TopologicalSpace S] (e : OnePoint ℝ ≃ₜ S)
    (p : S) : p = e (∞ : OnePoint ℝ) ∨ ∃ t : ℝ, p = e (t : OnePoint ℝ) := by
  by_cases h : e.symm p = (∞ : OnePoint ℝ)
  · left; simpa using congrArg e h
  · right
    obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.mp h
    exact ⟨t, by simpa using (congrArg e ht).symm⟩

/-- **Hypothesis Sharpness for the Veech Structure Theorem**: omitting the distal-point hypothesis
`∃ x₀ : X, IsDistalPt G x₀` refutes the conclusion. There exist a countable group $G$ and a
nontrivial compact metrizable uniform space $X$ carrying a minimal continuous $G$-action with no
distal points (indeed globally proximal) that admits no minimal strictly almost-isometric extension
via any almost one-to-one $G$-factor map. -/
theorem exists_isMinimal_not_exists_isStrictlyAI_almostOneToOneFactor :
    ∃ (G : Type) (X : Type u) (_ : Group G) (_ : Countable G) (_ : UniformSpace X)
      (_ : CompactSpace X) (_ : MetrizableSpace X) (_ : Nontrivial X)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X),
      MulAction.IsMinimal G X ∧ (¬ ∃ x₀ : X, IsDistalPt G x₀) ∧
      ¬ ∃ (Y : Type u) (_ : UniformSpace Y) (_ : CompactSpace Y)
          (_ : MetrizableSpace Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y),
          MulAction.IsMinimal G Y ∧ IsStrictlyAI G Y ∧ ∃ π : Y → X, IsAlmostOneToOneFactor G π := by
  let S₀ : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let e₀ : OnePoint ℝ ≃ₜ S₀ :=
    onePointEquivSphereOfFinrankEq (ι := Fin 2) (V := ℝ) (by simp)
  let conj₀ : (OnePoint ℝ ≃ₜ OnePoint ℝ) → (S₀ ≃ₜ S₀) := fun φ ↦ e₀.symm.trans (φ.trans e₀)
  let τ : ℚ → (S₀ ≃ₜ S₀) := fun q ↦ conj₀ (Homeomorph.addRight (q : ℝ)).onePointCongr
  let δ : S₀ ≃ₜ S₀ := conj₀ (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num)).onePointCongr
  let σ : S₀ ≃ₜ S₀ :=
    { toFun v := ⟨-v.val, by simp [mem_sphere_zero_iff_norm.mp v.property]⟩
      invFun v := ⟨-v.val, by simp [mem_sphere_zero_iff_norm.mp v.property]⟩
      left_inv v := Subtype.ext (neg_neg v.val)
      right_inv v := Subtype.ext (neg_neg v.val)
      continuous_toFun := Continuous.subtype_mk continuous_subtypeVal.neg fun v ↦ by
        simp [mem_sphere_zero_iff_norm.mp v.property]
      continuous_invFun := Continuous.subtype_mk continuous_subtypeVal.neg fun v ↦ by
        simp [mem_sphere_zero_iff_norm.mp v.property] }
  let genSet : Set (S₀ ≃ₜ S₀) := {δ, σ} ∪ Set.range τ
  let G_sub : Subgroup (S₀ ≃ₜ S₀) := Subgroup.closure genSet
  have hCountG : Countable G_sub := countable_subgroup_closure
    (((Set.countable_singleton σ).insert δ).union (Set.countable_range τ))
  let X : Type u := ULift.{u} S₀
  let uS : UniformSpace X := UniformSpace.comap ULift.down inferInstance
  let _ := uS
  have hMetX : MetrizableSpace X := Homeomorph.ulift.isEmbedding.metrizableSpace
  have hCptX : CompactSpace X := Homeomorph.ulift.symm.compactSpace
  let e : OnePoint ℝ ≃ₜ X := e₀.trans Homeomorph.ulift.symm
  have hNtX : Nontrivial X :=
    ⟨e ((0 : ℝ) : OnePoint ℝ), e ((1 : ℝ) : OnePoint ℝ), fun h ↦ by
      have h01 : ((0 : ℝ) : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := e.injective h
      exact zero_ne_one (OnePoint.coe_injective h01)⟩
  let actG : MulAction G_sub X :=
    { smul g x := ULift.up (g.val x.down)
      one_smul x := congrArg ULift.up rfl
      mul_smul _ _ _ := rfl }
  let _ := hMetX; let _ := hCptX; let _ := actG
  have hContG : ContinuousConstSMul G_sub X :=
    ⟨fun g ↦ Homeomorph.ulift.symm.continuous.comp
      (g.val.continuous.comp Homeomorph.ulift.continuous)⟩
  let gδ : G_sub := ⟨δ, Subgroup.subset_closure (Or.inl (Set.mem_insert _ _))⟩
  let gσ : G_sub := ⟨σ, Subgroup.subset_closure (Or.inl (Set.mem_insert_of_mem _ rfl))⟩
  let gτ : ℚ → G_sub := fun q ↦ ⟨τ q, Subgroup.subset_closure (Or.inr ⟨q, rfl⟩)⟩
  have hτ_coe : ∀ (q : ℚ) (t : ℝ), gτ q • e (t : OnePoint ℝ) = e ((t + q : ℝ) : OnePoint ℝ) := by
    intro q t
    change ULift.up (e₀ ((Homeomorph.addRight (q : ℝ)).onePointCongr
      (e₀.symm (e₀ (t : OnePoint ℝ))))) = _
    rw [e₀.symm_apply_apply]; rfl
  have hτ_inf : ∀ q : ℚ, gτ q • e (∞ : OnePoint ℝ) = e (∞ : OnePoint ℝ) := by
    intro q
    change ULift.up (e₀ ((Homeomorph.addRight (q : ℝ)).onePointCongr
      (e₀.symm (e₀ (∞ : OnePoint ℝ))))) = _
    rw [e₀.symm_apply_apply]; rfl
  have hδ_pow_coe : ∀ (n : ℕ) (t : ℝ),
      (gδ ^ n) • e (t : OnePoint ℝ) = e (((1 / 2 : ℝ) ^ n * t : ℝ) : OnePoint ℝ) := by
    intro n t
    induction n with
    | zero => simp [one_smul]
    | succ n ih =>
      rw [pow_succ', mul_smul, ih]
      change ULift.up (e₀ ((Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num)).onePointCongr
        (e₀.symm (e₀ (((1 / 2 : ℝ) ^ n * t : ℝ) : OnePoint ℝ))))) = _
      rw [e₀.symm_apply_apply]
      change e (((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * t) : ℝ) : OnePoint ℝ) = _
      rw [← mul_assoc, ← pow_succ']
  have hσ_invol : ∀ p : X, gσ • (gσ • p) = p := fun ⟨v⟩ ↦
    congrArg ULift.up (Subtype.ext (neg_neg v.val))
  have hσ_ne : ∀ p : X, gσ • p ≠ p := fun ⟨v⟩ h ↦ by
    have hv : -v.val = v.val := congrArg (fun z : X ↦ z.down.val) h
    have hsum : (2 : ℝ) • v.val = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hv.symm
    have hnorm1 : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hnorm2 : ‖(2 : ℝ) • v.val‖ = 0 := by rw [hsum, norm_zero]
    rw [norm_smul, Real.norm_ofNat, hnorm1, mul_one] at hnorm2
    norm_num at hnorm2
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, gσ • e (∞ : OnePoint ℝ) = e (r₀ : OnePoint ℝ) := by
    rcases eq_infty_or_exists_real e (gσ • e (∞ : OnePoint ℝ)) with hinf | ⟨r₀, hr₀⟩
    · exact absurd hinf (hσ_ne (e (∞ : OnePoint ℝ)))
    · exact ⟨r₀, hr₀⟩
  have hMin : MulAction.IsMinimal G_sub X := by
    refine @MulAction.IsMinimal.mk G_sub X _ _ actG fun p ↦ ?_
    have hex_fin : ∃ (g₀ : G_sub) (t₀ : ℝ), g₀ • p = e (t₀ : OnePoint ℝ) := by
      rcases eq_infty_or_exists_real e p with rfl | ⟨t₀, rfl⟩
      · exact ⟨gσ, r₀, hr₀⟩
      · exact ⟨1, t₀, one_smul _ _⟩
    obtain ⟨g₀, t₀, hg₀⟩ := hex_fin
    have hsub_cl : Set.range (fun t : ℝ ↦ e (t : OnePoint ℝ)) ⊆
        closure (MulAction.orbit G_sub p) := by
      rintro _ ⟨t, rfl⟩
      rw [mem_closure_iff_nhds]
      intro U hU
      have hpre : (fun s : ℝ ↦ e ((t₀ + s : ℝ) : OnePoint ℝ)) ⁻¹' U ∈ 𝓝 (t - t₀) := by
        have hcont : Continuous (fun s : ℝ ↦ e ((t₀ + s : ℝ) : OnePoint ℝ)) :=
          e.continuous.comp (OnePoint.continuous_coe.comp (continuous_const.add continuous_id))
        exact hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.mem_nhds hpre
      exact ⟨gτ q • (g₀ • p), by simpa [hg₀, hτ_coe] using hq,
        ⟨gτ q * g₀, (mul_smul (gτ q) g₀ p).symm⟩⟩
    have hdense_R : Dense (Set.range (fun t : ℝ ↦ e (t : OnePoint ℝ))) :=
      e.surjective.denseRange.comp OnePoint.denseRange_coe e.continuous
    exact dense_iff_closure_eq.mpr (Set.eq_univ_of_subset
      (closure_minimal hsub_cl isClosed_closure) hdense_R.closure_eq)
  have hProx_fin : ∀ t₁ t₂ : ℝ, Proximal G_sub (e (t₁ : OnePoint ℝ)) (e (t₂ : OnePoint ℝ)) := by
    intro t₁ t₂
    refine proximal_of_mem_closure_orbit_diagonal (z := e ((0 : ℝ) : OnePoint ℝ)) ?_
    have htend : Tendsto (fun n : ℕ ↦ (gδ ^ n) • (e (t₁ : OnePoint ℝ), e (t₂ : OnePoint ℝ)))
        atTop (𝓝 (e ((0 : ℝ) : OnePoint ℝ), e ((0 : ℝ) : OnePoint ℝ))) := by
      have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have ht (t : ℝ) : Tendsto (fun n : ℕ ↦ e (((1 / 2 : ℝ) ^ n * t : ℝ) : OnePoint ℝ))
          atTop (𝓝 (e ((0 : ℝ) : OnePoint ℝ))) := by
        have hm : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * t) atTop (𝓝 0) := by
          simpa using hhalf.mul_const t
        exact (e.continuous.comp OnePoint.continuous_coe).continuousAt.tendsto.comp hm
      simpa [Prod.smul_mk, hδ_pow_coe] using (ht t₁).prodMk_nhds (ht t₂)
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ⟨gδ ^ n, rfl⟩)
  have hProx_inf_fin : ∀ t : ℝ, Proximal G_sub (e (∞ : OnePoint ℝ)) (e (t : OnePoint ℝ)) := by
    intro t
    let h : G_sub := if t = r₀ then gτ 1 else 1
    have hh_inf : h • e (∞ : OnePoint ℝ) = e (∞ : OnePoint ℝ) := by
      dsimp [h]; split_ifs <;> simp [hτ_inf, one_smul]
    obtain ⟨t', ht', ht'_ne⟩ :
        ∃ t' : ℝ, h • e (t : OnePoint ℝ) = e (t' : OnePoint ℝ) ∧ t' ≠ r₀ := by
      by_cases htr : t = r₀
      · subst htr
        refine ⟨t + (1 : ℚ), ?_, by norm_num⟩
        simp [h, hτ_coe]
      · exact ⟨t, by simp [h, htr, one_smul], htr⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, gσ • e (t' : OnePoint ℝ) = e (s : OnePoint ℝ) := by
      rcases eq_infty_or_exists_real e (gσ • e (t' : OnePoint ℝ)) with hinf | ⟨s, hs⟩
      · exfalso
        have heq2 : e (t' : OnePoint ℝ) = e (r₀ : OnePoint ℝ) := by
          rw [← hσ_invol (e (t' : OnePoint ℝ)), hinf, hr₀]
        exact ht'_ne (OnePoint.coe_injective (e.injective heq2))
      · exact ⟨s, hs⟩
    have hsmul_prox :
        Proximal G_sub ((gσ * h) • e (∞ : OnePoint ℝ)) ((gσ * h) • e (t : OnePoint ℝ)) := by
      rw [mul_smul, mul_smul, hh_inf, ht', hr₀, hs]
      exact hProx_fin r₀ s
    exact Proximal.of_smul hsmul_prox
  have hProx_all : ∀ p₁ p₂ : X, Proximal G_sub p₁ p₂ := by
    intro p₁ p₂
    rcases eq_infty_or_exists_real e p₁ with rfl | ⟨t₁, rfl⟩ <;>
      rcases eq_infty_or_exists_real e p₂ with rfl | ⟨t₂, rfl⟩
    · exact proximal_refl _
    · exact hProx_inf_fin t₂
    · exact (hProx_inf_fin t₁).symm
    · exact hProx_fin t₁ t₂
  have hNoDist : ¬ ∃ x₀ : X, IsDistalPt G_sub x₀ := by
    rintro ⟨x₀, hx₀⟩
    obtain ⟨y, hy⟩ := exists_ne x₀
    exact hy (isDistalPt_iff.mp hx₀ y (hProx_all x₀ y)).symm
  refine ⟨G_sub, X, inferInstance, hCountG, uS, hCptX, hMetX, hNtX, actG, hContG,
    hMin, hNoDist, ?_⟩
  rintro ⟨Y, uY, cptY, metY, actY, contY, _, hAIY, π, hπ⟩
  let _ := uY; let _ := cptY; let _ := metY; let _ := actY; let _ := contY
  obtain ⟨y₀, hy₀⟩ := hAIY.exists_isDistalPt
  have hfac : IsFactorMap G_sub π := (isAlmostOneToOneFactor_iff.mp hπ).1
  have horbX : IsOrbitDistalPt G_sub (π y₀) :=
    hy₀.isOrbitDistalPt.map_of_continuous hfac.continuous hfac.map_smul
  exact hNoDist ⟨π y₀, isOrbitDistalPt_iff_isDistalPt.mp horbX⟩

end SharpnessCounterexample

/-! ### 3. The Veech–Ellis Structure Theorem and Equicontinuous Factor Corollary -/

/-- **Veech–Ellis structure theorem.** Every minimal continuous action of a countable
group on a compact metrizable uniform space with a distal point admits a compact
metrizable minimal strictly almost-isometric almost one-to-one extension.

Veech (1970, DOI 10.2307/2373504) assumes residuality in the original structure
theorem. See also his Theorem 6.1 for the factor corollary. Ellis (1973,
DOI 10.1090/S0002-9947-1973-0350712-1) removes the residuality hypothesis, with
Proposition 1.3 treating open point-distal extensions. For the absolute case see
de Vries (1993, Chapter VI, Theorem 4.26 and Remark 4.29,
DOI 10.1007/978-94-015-8171-4). -/
theorem exists_isStrictlyAI_almostOneToOneFactor
    {G : Type*} {X : Type u} [Group G] [Countable G] [UniformSpace X] [CompactSpace X]
    [MetrizableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] (hdist : ∃ x₀ : X, IsDistalPt G x₀) :
    ∃ (Y : Type u) (_ : UniformSpace Y) (_ : CompactSpace Y)
      (_ : MetrizableSpace Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y),
      MulAction.IsMinimal G Y ∧ IsStrictlyAI G Y ∧ ∃ π : Y → X, IsAlmostOneToOneFactor G π := by
  obtain ⟨x, hx⟩ := hdist
  let : Small.{u} G := Countable.toSmall _
  obtain ⟨M, top, sem, base, fr, cp, t2, ed, ac, cs, mi, model, f, hf, hbase⟩ :=
    Veech.exists_minimalIdeal_isFactorMap hx
  exact Veech.exists_isStrictlyAI_almostOneToOneFactor_of_minimalIdeal
    (base := base) hf (hbase.symm ▸ hx)

section EquicontinuousFactorCorollary

private structure StageCopy (Z : Type u) where
  val : Z

private lemma isUniformEquicontinuous_of_isIsometricFactor_subsingleton
    {G : Type*} {Z : Type u} {W : Type*} [Group G] [UniformSpace Z] [CompactSpace Z]
    [TopologicalSpace W] [Subsingleton W] [MulAction G Z] [MulAction G W]
    {p : Z → W} (hiso : IsIsometricFactor G p) : IsUniformEquicontinuous G Z := by
  obtain ⟨_, d, hd_cont, -, hd_refl, hd_eq, hd_symm, hd_tri, hd_inv⟩ :=
    isIsometricFactor_iff.mp hiso
  let ms : MetricSpace (StageCopy Z) :=
    { dist a b := d ⟨(a.val, b.val), Subsingleton.elim _ _⟩
      dist_self a := hd_refl a.val
      dist_comm a b := by simpa using (hd_symm ⟨(a.val, b.val), _⟩).symm
      dist_triangle a b c := hd_tri a.val b.val c.val _ _
      eq_of_dist_eq_zero {a b} h := by
        cases a; cases b; exact congrArg StageCopy.mk (hd_eq _ h) }
  let actCopy : MulAction G (StageCopy Z) :=
    { smul g a := ⟨g • a.val⟩
      one_smul a := congrArg StageCopy.mk (one_smul G a.val)
      mul_smul g₁ g₂ a := congrArg StageCopy.mk (mul_smul g₁ g₂ a.val) }
  let _ := ms; let _ := actCopy
  have heqCopy : IsUniformEquicontinuous G (StageCopy Z) :=
    isUniformEquicontinuous_of_lipschitz_one fun g a b ↦
      (hd_inv g a.val b.val (Subsingleton.elim _ _) (Subsingleton.elim _ _)).le
  let e : Z ≃ StageCopy Z := ⟨StageCopy.mk, StageCopy.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he_cont : Continuous e := by
    refine continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hmap : Continuous (fun z : Z ↦
        (⟨(z, z₀), Subsingleton.elim (p z) (p z₀)⟩ : {q : Z × Z // p q.1 = p q.2})) :=
      Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
    have hd₀ : d ⟨(z₀, z₀), Subsingleton.elim (p z₀) (p z₀)⟩ < ε := by
      simpa [hd_refl z₀] using hε
    exact ((hd_cont.comp hmap).isOpen_preimage (Set.Iio ε) isOpen_Iio).mem_nhds hd₀
  let eh : Z ≃ₜ StageCopy Z := he_cont.homeoOfEquivCompactToT2
  have hCptCopy : CompactSpace (StageCopy Z) := eh.compactSpace
  have heh_uc : UniformContinuous eh :=
    CompactSpace.uniformContinuous_of_continuous eh.continuous
  have heh_symm_uc : UniformContinuous eh.symm :=
    CompactSpace.uniformContinuous_of_continuous eh.symm.continuous
  rw [isUniformEquicontinuous_iff_entourage]
  intro V hV
  have hV' : Prod.map eh.symm eh.symm ⁻¹' V ∈ 𝓤 (StageCopy Z) := heh_symm_uc hV
  obtain ⟨U', hU', hU'_eq⟩ := isUniformEquicontinuous_iff_entourage.mp heqCopy _ hV'
  exact ⟨Prod.map eh eh ⁻¹' U', heh_uc hU', fun z₁ z₂ hz g ↦ hU'_eq hz g⟩

private lemma exists_succ_stage_subsingleton_to_nontrivial
    {G : Type*} {Y : Type u} [Group G] [UniformSpace Y] [MulAction G Y]
    (T : StrictlyAITower G Y) (htop_nt : Nontrivial (T.space ⟨T.α, Set.mem_Iic.mpr le_rfl⟩)) :
    ∃ (β : Ordinal.{0}) (hβ : β < T.α),
      Subsingleton (T.space ⟨β, Set.mem_Iic.mpr hβ.le⟩) ∧
      Nontrivial (T.space ⟨Order.succ β, Set.mem_Iic.mpr (Order.succ_le_of_lt hβ)⟩) := by
  let S : Set Ordinal.{0} :=
    {γ : Ordinal.{0} | ∃ hγ : γ ≤ T.α, Nontrivial (T.space ⟨γ, Set.mem_Iic.mpr hγ⟩)}
  have hSne : S.Nonempty := ⟨T.α, le_rfl, htop_nt⟩
  have hmin_mem : wellFounded_lt.min S hSne ∈ S := wellFounded_lt.min_mem S hSne
  have hnot_lt : ∀ δ ∈ S, ¬ δ < wellFounded_lt.min S hSne := fun δ hmem ↦
    wellFounded_lt.not_lt_min S hmem
  generalize wellFounded_lt.min S hSne = γ₀ at hmin_mem hnot_lt
  obtain ⟨hγ₀_le, hγ₀_nt⟩ := hmin_mem
  have hsub_lt : ∀ (δ : Ordinal.{0}) (hδ : δ < γ₀),
      Subsingleton (T.space ⟨δ, Set.mem_Iic.mpr (hδ.le.trans hγ₀_le)⟩) := fun δ hδ ↦
    not_nontrivial_iff_subsingleton.mp fun hnt ↦
      hnot_lt δ ⟨hδ.le.trans hγ₀_le, hnt⟩ hδ
  refine SuccOrder.limitRecOn (motive := fun γ ↦
    ∀ (hγ_le : γ ≤ T.α), Nontrivial (T.space ⟨γ, Set.mem_Iic.mpr hγ_le⟩) →
      (∀ (δ : Ordinal.{0}) (hδ : δ < γ),
        Subsingleton (T.space ⟨δ, Set.mem_Iic.mpr (hδ.le.trans hγ_le)⟩)) →
      ∃ (β : Ordinal.{0}) (hβ : β < T.α),
        Subsingleton (T.space ⟨β, Set.mem_Iic.mpr hβ.le⟩) ∧
        Nontrivial (T.space ⟨Order.succ β, Set.mem_Iic.mpr (Order.succ_le_of_lt hβ)⟩))
    γ₀ ?_ ?_ ?_ hγ₀_le hγ₀_nt hsub_lt
  · intro γ hmin hγ_le hnt _
    have h0 : γ = 0 := by simpa using IsMin.eq_bot hmin
    subst h0
    exfalso
    exact @false_of_nontrivial_of_subsingleton _ hnt T.subsingleton_zero
  · intro β _ _ hsucc_le hnt hsub
    have hβ_lt : β < Order.succ β := Order.lt_succ β
    exact ⟨β, hβ_lt.trans_le hsucc_le, hsub β hβ_lt, hnt⟩
  · intro δ hlim _ hδ_le hnt hsub
    exfalso
    have hPi : Subsingleton
        (∀ γ : Set.Iio δ, T.space ⟨γ.val, Set.mem_Iic.mpr (γ.property.le.trans hδ_le)⟩) :=
      @Pi.instSubsingleton _ _ fun γ ↦ hsub γ.val γ.property
    let _ := hPi
    have hSubδ : Subsingleton (T.space ⟨δ, Set.mem_Iic.mpr hδ_le⟩) :=
      (T.limit_bijective δ hδ_le hlim).injective.subsingleton
    exact @false_of_nontrivial_of_subsingleton _ hnt hSubδ

/-- **Veech's Nontrivial Equicontinuous Factor Theorem**: every minimal continuous action of a
countable group $G$ on a nontrivial compact metrizable uniform space $X$ possessing at least one
distal point admits a nontrivial compact metrizable minimal uniformly equicontinuous factor.
See Veech (1970, Theorem 6.1, DOI 10.2307/2373504) and de Vries (1993, Chapter VI,
Corollary 4.13, DOI 10.1007/978-94-015-8171-4). -/
theorem exists_nontrivial_equicontinuous_factor_of_isPointDistal
    {G : Type*} {X : Type u} [Group G] [Countable G] [UniformSpace X] [CompactSpace X]
    [MetrizableSpace X] [Nontrivial X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] (hdist : ∃ x₀ : X, IsDistalPt G x₀) :
    ∃ (Z : Type u) (_ : UniformSpace Z) (_ : CompactSpace Z)
      (_ : MetrizableSpace Z) (_ : Nontrivial Z) (_ : MulAction G Z)
      (_ : ContinuousConstSMul G Z),
      MulAction.IsMinimal G Z ∧ IsUniformEquicontinuous G Z ∧ ∃ f : X → Z, IsFactorMap G f := by
  obtain ⟨Y, uY, cptY, metY, actY, contY, hminY, hAI, π, hπ⟩ :=
    exists_isStrictlyAI_almostOneToOneFactor hdist
  let _ := uY; let _ := cptY; let _ := metY; let _ := actY; let _ := contY
  obtain ⟨T⟩ := isStrictlyAI_iff.mp hAI
  obtain ⟨hπ_fac, _, y_u, rfl, huniq⟩ := isAlmostOneToOneFactor_iff.mp hπ
  have htop_nt : Nontrivial (T.space ⟨T.α, Set.mem_Iic.mpr le_rfl⟩) :=
    (hπ_fac.surjective.comp T.topHomeomorph.surjective).nontrivial
  obtain ⟨β, hβ_lt_α, hβ_sub, hsucc_nt⟩ :=
    exists_succ_stage_subsingleton_to_nontrivial T htop_nt
  let i₀ : Set.Iic T.α := ⟨β, Set.mem_Iic.mpr hβ_lt_α.le⟩
  let i₁ : Set.Iic T.α := ⟨Order.succ β, Set.mem_Iic.mpr (Order.succ_le_of_lt hβ_lt_α)⟩
  let i_top : Set.Iic T.α := ⟨T.α, Set.mem_Iic.mpr le_rfl⟩
  let Z := T.space i₁
  have hp_iso : IsIsometricFactor G (T.proj (show i₀ ≤ i₁ from Order.le_succ β)) := by
    rcases T.step β hβ_lt_α with halm | hiso
    · exfalso
      obtain ⟨_, _, z₀, -, hz₀_uniq⟩ := isAlmostOneToOneFactor_iff.mp halm
      have hSubZ : Subsingleton Z :=
        ⟨fun z₁ z₂ ↦ (hz₀_uniq z₁ (hβ_sub.elim _ _)).trans (hz₀_uniq z₂ (hβ_sub.elim _ _)).symm⟩
      exact @false_of_nontrivial_of_subsingleton _ hsucc_nt hSubZ
    · exact hiso
  have hEquicZ : IsUniformEquicontinuous G Z :=
    @isUniformEquicontinuous_of_isIsometricFactor_subsingleton G Z (T.space i₀) _ _ _ _
      hβ_sub _ _ _ hp_iso
  have hDistZ : IsDistal G Z := hEquicZ.isDistal
  have he_symm_smul : ∀ (g : G) (y : Y),
      T.topHomeomorph.symm (g • y) = g • T.topHomeomorph.symm y := fun g y ↦
    T.topHomeomorph.injective (by
      rw [T.topHomeomorph.apply_symm_apply]
      exact (T.topHomeomorph_smul g (T.topHomeomorph.symm y)).trans
        (congrArg (g • ·) (T.topHomeomorph.apply_symm_apply y)) |>.symm)
  have he_symm_fac : IsFactorMap G T.topHomeomorph.symm :=
    isFactorMap_iff.mpr ⟨T.topHomeomorph.symm.continuous, T.topHomeomorph.symm.surjective,
      he_symm_smul⟩
  let q : Y → Z := T.proj (show i₁ ≤ i_top from Order.succ_le_of_lt hβ_lt_α) ∘ T.topHomeomorph.symm
  have hq_fac : IsFactorMap G q := (T.isFactorMap_proj _).comp he_symm_fac
  have hq_fib : ∀ y₁ y₂ : Y, π y₁ = π y₂ → q y₁ = q y₂ := by
    intro y₁ y₂ hπ_eq
    let K : Set (Y × Y) := closure (MulAction.orbit G (y₁, y₂))
    have hKcpt : IsCompact K := isClosed_closure.isCompact
    have himg_cl : IsClosed ((fun r : Y × Y ↦ π r.1) '' K) :=
      (hKcpt.image (hπ_fac.continuous.comp continuous_fst)).isClosed
    have horb_sub_img : MulAction.orbit G (π y₁) ⊆ (fun r : Y × Y ↦ π r.1) '' K := by
      rintro _ ⟨g, rfl⟩
      exact ⟨(g • y₁, g • y₂), subset_closure ⟨g, rfl⟩, hπ_fac.map_smul g y₁⟩
    have huniv_sub : (Set.univ : Set X) ⊆ (fun r : Y × Y ↦ π r.1) '' K := by
      rw [← (MulAction.dense_orbit G (π y₁)).closure_eq]
      exact closure_minimal horb_sub_img himg_cl
    obtain ⟨⟨w₁, w₂⟩, hwK, hw₁⟩ := huniv_sub (Set.mem_univ (π y_u))
    have hdiag_cl : IsClosed {r : Y × Y | π r.1 = π r.2} :=
      isClosed_eq (hπ_fac.continuous.comp continuous_fst) (hπ_fac.continuous.comp continuous_snd)
    have horb_diag : MulAction.orbit G (y₁, y₂) ⊆ {r : Y × Y | π r.1 = π r.2} := by
      rintro _ ⟨g, rfl⟩
      change π (g • y₁) = π (g • y₂)
      rw [hπ_fac.map_smul, hπ_fac.map_smul, hπ_eq]
    have hw_eq : π w₁ = π w₂ := closure_minimal horb_diag hdiag_cl hwK
    have hw₁_eq : w₁ = y_u := huniq w₁ hw₁
    have hw₂_eq : w₂ = y_u := huniq w₂ (hw_eq.symm.trans hw₁)
    subst hw₁_eq; subst hw₂_eq
    have hproxY : Proximal G y₁ y₂ := proximal_of_mem_closure_orbit_diagonal hwK
    have hproxZ : Proximal G (q y₁) (q y₂) :=
      hproxY.map_of_uniformContinuous
        (CompactSpace.uniformContinuous_of_continuous hq_fac.continuous) hq_fac.map_smul
    exact isDistal_iff.mp hDistZ hproxZ
  let f : X → Z := fun x ↦ q (Function.surjInv hπ_fac.surjective x)
  have hf_comp : ∀ y : Y, f (π y) = q y := fun y ↦
    hq_fib _ _ (Function.surjInv_eq hπ_fac.surjective (π y))
  have hf_cont : Continuous f :=
    hπ_fac.isQuotientMap.continuous_iff.mpr (by
      have heq_fn : f ∘ π = q := funext hf_comp
      exact heq_fn ▸ hq_fac.continuous)
  have hf_surj : Surjective f := fun z ↦ by
    obtain ⟨y, rfl⟩ := hq_fac.surjective z
    exact ⟨π y, hf_comp y⟩
  have hf_smul : ∀ (g : G) (x : X), f (g • x) = g • f x := fun g x ↦ by
    obtain ⟨y, rfl⟩ := hπ_fac.surjective x
    rw [← hπ_fac.map_smul, hf_comp, hq_fac.map_smul, hf_comp]
  exact ⟨Z, inferInstance, inferInstance, inferInstance, hsucc_nt, inferInstance, inferInstance,
    inferInstance, hEquicZ, f, isFactorMap_iff.mpr ⟨hf_cont, hf_surj, hf_smul⟩⟩

end EquicontinuousFactorCorollary

/-- The two-point permutation action realizes the joint hypotheses, including nontriviality. -/
private theorem two_point_action :
    let _ : UniformSpace (Fin 2) := uniformSpaceOfCompactR1
    MulAction.IsMinimal (Equiv.Perm (Fin 2)) (Fin 2) ∧
      ∃ x : Fin 2, IsDistalPt (Equiv.Perm (Fin 2)) x := by
  intro u
  constructor
  · exact ⟨fun p q ↦ subset_closure ⟨Equiv.swap p q, Equiv.swap_apply_left p q⟩⟩
  · refine ⟨0, isDistalPt_iff.mpr fun y h ↦ ?_⟩
    obtain ⟨z, hz⟩ := proximal_iff_exists_mem_closure_orbit_diagonal.mp h
    rw [(Set.toFinite _).isClosed.closure_eq] at hz
    obtain ⟨g, hg⟩ := hz
    exact g.injective ((congrArg Prod.fst hg).trans (congrArg Prod.snd hg).symm)

end PaperLib.MulAction
