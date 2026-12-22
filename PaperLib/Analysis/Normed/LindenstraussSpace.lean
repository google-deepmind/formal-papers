module

public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.MeasureTheory.Function.Lp.Order
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Lindenstrauss Spaces ($L^1$-Preduals) and Compact-Center Ball Intersections

This module develops real Lindenstrauss spaces (normed spaces whose continuous dual is linearly
isometric to $L^1(\Omega, \mu; \mathbb{R})$ for some measure space $(\Omega, \mu)$) and proves
Lindenstrauss's ball-intersection theorem (Lindenstrauss, 1964): in a complete real Lindenstrauss
space, every pairwise-intersecting family of closed balls with compact set of centers has a
nonempty common intersection.

We proceed in four stages:
1. Establish `HasALNorm` on `MeasureTheory.Lp E 1 μ` for any `AL`-normed lattice `E`, the
   order-unit ball characterization and exact finite ball-intersection property in `OrderedDual Z`
   for any `AL`-space `Z`, and the isometric identification of `lp` with counting-measure `Lp`.
2. Define `NormedSpace.IsLindenstraussSpace`, its unfolding and `simp`/`grind` API, and invariance
   under surjective real-linear isometries (`LinearIsometryEquiv.isLindenstraussSpace_iff`).
3. Prove the finite almost-intersection property
   (`NormedSpace.IsLindenstraussSpace.nonempty_biInter_closedBall_add_of_finset`) by finding an
   exact intersection point in the bidual via the Riesz--Kantorovich lattice structure of
   `OrderedDual (Lp ℝ 1 μ)` and descending to `X` by geometric Hahn--Banach separation on the
   finite product `s → X`.
4. Prove Lindenstrauss's compact-center ball intersection theorem
   (`NormedSpace.IsLindenstraussSpace.nonempty_biInter_closedBall_of_isCompact`) via Zorn
   minimization of admissible radius profiles, $1$-Lipschitz regularity of minimal profiles, and a
   dyadic Cauchy approximation argument, together with positive witnesses (`ℝ` and `C₀(ℕ, ℝ)`) and
   a sharp two-dimensional Euclidean counterexample (`EuclideanSpace ℝ (Fin 2)`).

## Main declarations

* `MeasureTheory.Lp.instHasALNormOne`: abstract `L`-norm instance on `MeasureTheory.Lp E 1 μ`.
* `lp.toLpCountLinearIsometryEquiv`: isometric equivalence between `lp (fun _ : α ↦ E) p` and
  `MeasureTheory.Lp E p Measure.count` on countable discrete measurable spaces.
* `NormedSpace.nonempty_closedBall_inter_closedBall_iff`: metric criterion
  `(closedBall c₁ r₁ ∩ closedBall c₂ r₂).Nonempty ↔ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ ‖c₁ - c₂‖ ≤ r₁ + r₂`.
* `OrderedDual.norm_le_iff_smul_alNormFunctional_le`,
  `OrderedDual.nonempty_biInter_closedBall_of_hasALNorm`: order-unit ball characterization and
  exact finite closed-ball intersection in the dual of an `AL`-space.
* `NormedSpace.IsLindenstraussSpace`, `NormedSpace.isLindenstraussSpace_def`,
  `NormedSpace.isLindenstraussSpace_iff`, `LinearIsometryEquiv.isLindenstraussSpace_iff`:
  definition and isometric transfer of Lindenstrauss spaces.
* `NormedSpace.nonempty_biInter_ball_add_of_doubleDual`,
  `NormedSpace.IsLindenstraussSpace.nonempty_biInter_ball_add_of_finset`,
  `NormedSpace.IsLindenstraussSpace.nonempty_biInter_closedBall_add_of_finset`: Hahn--Banach
  descent from the bidual and the finite almost-intersection property.
* `NormedSpace.IsLindenstraussSpace.nonempty_biInter_closedBall_of_isCompact`,
  `NormedSpace.IsLindenstraussSpace.nonempty_biInter_closedBall_of_isCompact_image`:
  Lindenstrauss's compact-center ball intersection theorem and its indexed image form.
* `NormedSpace.isLindenstraussSpace_zeroAtInfty`,
  `NormedSpace.isLindenstraussSpace_zeroAtInfty_nat`, `NormedSpace.isLindenstraussSpace_real`,
  `NormedSpace.not_isLindenstraussSpace_euclideanSpace_fin_two`: canonical witnesses and Euclidean
  plane counterexample.

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

universe u

/-! ### `L¹` Abstract `L`-Norm, Counting-Measure Equivalence, and Pairwise Ball Intersections -/

namespace MeasureTheory.Lp

/-- `MeasureTheory.Lp E 1 μ` carries an abstract `L`-norm whenever `E` carries an abstract
`L`-norm. -/
instance instHasALNormOne {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [PartialOrder E] [HasALNorm E] :
    HasALNorm (Lp E 1 μ) where
  norm_add_eq_add f g hf hg := by
    have hf_ae : 0 ≤ᵐ[μ] f := (Lp.coeFn_nonneg f).mpr hf
    have hg_ae : 0 ≤ᵐ[μ] g := (Lp.coeFn_nonneg g).mpr hg
    have hcongr : (fun ω ↦ ‖(f + g) ω‖ₑ) =ᵐ[μ] fun ω ↦ ‖f ω‖ₑ + ‖g ω‖ₑ := by
      filter_upwards [Lp.coeFn_add f g, hf_ae, hg_ae] with ω hadd hωf hωg
      rw [hadd, Pi.add_apply, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        HasALNorm.norm_add_eq_add hωf hωg, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    have heLp : eLpNorm (f + g) 1 μ = eLpNorm f 1 μ + eLpNorm g 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (f + g)),
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g), lintegral_congr_ae hcongr,
        lintegral_add_left' (Lp.aestronglyMeasurable f).eNorm]
    rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, heLp,
      ENNReal.toReal_add (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g)]

end MeasureTheory.Lp

namespace lp

section CountEquiv

variable {α : Type*} (𝕜 : Type*) {E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [Countable α] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Linear isometric equivalence between the sequence space `lp (fun _ : α ↦ E) p` and the
counting-measure Lebesgue space `MeasureTheory.Lp E p Measure.count`. -/
noncomputable def toLpCountLinearIsometryEquiv :
    lp (fun _ : α ↦ E) p ≃ₗᵢ[𝕜] Lp E p (Measure.count : Measure α) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hmem (f : lp (fun _ : α ↦ E) p) : MemLp (⇑f) p (Measure.count : Measure α) :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).mpr ((memℓp_iff_eLpNorm_count_lt_top hp0).mp (lp.memℓp f))
  refine LinearIsometryEquiv.ofSurjective
    { toFun := fun f ↦ (hmem f).toLp (⇑f)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp ⇑f) ((hmem g).toLp ⇑g),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with i hfg hadd hf hg
        rw [hfg, hadd, Pi.add_apply, hf, hg, FunLike.coe_add, Pi.add_apply]
      map_smul' := fun c f ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        filter_upwards [(hmem (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp ⇑f), (hmem f).coeFn_toLp] with i hcf hsmul hf
        rw [hcf, hsmul, Pi.smul_apply, hf, FunLike.coe_smul, Pi.smul_apply]
      norm_map' := fun f ↦ by
        change ‖(hmem f).toLp (⇑f)‖ = ‖f‖
        rw [Lp.norm_toLp, lp.eLpNorm_count, toReal_eNorm] }
    fun g ↦ ?_
  let f : lp (fun _ : α ↦ E) p :=
    ⟨⇑g, (memℓp_iff_eLpNorm_count_lt_top hp0).mpr (Lp.eLpNorm_lt_top g)⟩
  exact ⟨f, Lp.ext (hmem f).coeFn_toLp⟩

@[simp, grind =]
theorem toLpCountLinearIsometryEquiv_apply (f : lp (fun _ : α ↦ E) p) (i : α) :
    (toLpCountLinearIsometryEquiv 𝕜 f : α → E) i = f i := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hmem : MemLp (⇑f) p (Measure.count : Measure α) :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).mpr ((memℓp_iff_eLpNorm_count_lt_top hp0).mp (lp.memℓp f))
  have hae : (toLpCountLinearIsometryEquiv 𝕜 f : α → E) =ᵐ[Measure.count] ⇑f :=
    hmem.coeFn_toLp
  exact (Measure.ae_count_iff.mp hae) i

@[simp, grind =]
theorem toLpCountLinearIsometryEquiv_symm_apply
    (g : Lp E p (Measure.count : Measure α)) (i : α) :
    (toLpCountLinearIsometryEquiv 𝕜).symm g i = (g : α → E) i := by
  have h := toLpCountLinearIsometryEquiv_apply 𝕜
    ((toLpCountLinearIsometryEquiv 𝕜).symm g) i
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

end CountEquiv

end lp

namespace NormedSpace

/-- Two closed balls in a real normed vector space have nonempty intersection if and only if both
radii are nonnegative and the distance between the centers is at most the sum of the radii. -/
theorem nonempty_closedBall_inter_closedBall_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c₁ c₂ : E} {r₁ r₂ : ℝ} :
    (closedBall c₁ r₁ ∩ closedBall c₂ r₂).Nonempty ↔
      0 ≤ r₁ ∧ 0 ≤ r₂ ∧ ‖c₁ - c₂‖ ≤ r₁ + r₂ := by
  refine ⟨fun ⟨w, hw₁, hw₂⟩ ↦ ?_, fun ⟨hr₁, hr₂, hdist⟩ ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hw₁ hw₂
    refine ⟨(norm_nonneg _).trans hw₁, (norm_nonneg _).trans hw₂, ?_⟩
    calc ‖c₁ - c₂‖ = ‖(c₁ - w) + (w - c₂)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖c₁ - w‖ + ‖w - c₂‖ := norm_add_le _ _
      _ = ‖w - c₁‖ + ‖w - c₂‖ := by rw [norm_sub_rev]
      _ ≤ r₁ + r₂ := add_le_add hw₁ hw₂
  · rcases (add_nonneg hr₁ hr₂).eq_or_lt with hzero | hpos
    · have hr₁0 : r₁ = 0 := le_antisymm (by linarith) hr₁
      have hr₂0 : r₂ = 0 := le_antisymm (by linarith) hr₂
      have heq : c₁ = c₂ := sub_eq_zero.mp (norm_le_zero_iff.mp (hdist.trans_eq hzero.symm))
      exact ⟨c₁, by simp [hr₁0], by simp [heq, hr₂0]⟩
    · let t : ℝ := r₁ / (r₁ + r₂)
      have ht0 : 0 ≤ t := div_nonneg hr₁ hpos.le
      have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = r₂ / (r₁ + r₂) := by dsimp only [t]; field_simp [hpos.ne']; ring
        rw [this]; exact div_nonneg hr₂ hpos.le
      refine ⟨c₁ + t • (c₂ - c₁), ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht0, norm_sub_rev]
        calc t * ‖c₁ - c₂‖ ≤ (r₁ / (r₁ + r₂)) * (r₁ + r₂) :=
              mul_le_mul_of_nonneg_left hdist ht0
          _ = r₁ := div_mul_cancel₀ r₁ hpos.ne'
      · have hsub : c₁ + t • (c₂ - c₁) - c₂ = (1 - t) • (c₁ - c₂) := by
          rw [smul_sub, sub_smul, one_smul, smul_sub]; abel
        rw [mem_closedBall, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht1]
        have h1t : 1 - t = r₂ / (r₁ + r₂) := by dsimp only [t]; field_simp [hpos.ne']; ring
        calc (1 - t) * ‖c₁ - c₂‖ ≤ (r₂ / (r₁ + r₂)) * (r₁ + r₂) := by
              rw [h1t]; exact mul_le_mul_of_nonneg_left hdist (h1t ▸ ht1)
          _ = r₂ := div_mul_cancel₀ r₂ hpos.ne'

end NormedSpace

/-! ### Order-Unit Dual Ball Characterization and Exact Finite Ball Intersection on `AL`-Spaces -/

namespace OrderedDual

section ALDualIntersection

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z]
  [PosSMulMono ℝ Z] [HasSolidNorm Z] [HasALNorm Z]

/-- Order-unit characterization of dual closed balls on an `AL`-space: for `0 ≤ ρ`, a dual
functional `Φ : OrderedDual Z` satisfies `‖Φ‖ ≤ ρ` if and only if
`-(ρ • toOrderedDual alNormFunctional) ≤ Φ ≤ ρ • toOrderedDual alNormFunctional`. -/
theorem norm_le_iff_smul_alNormFunctional_le {Φ : OrderedDual Z} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖Φ‖ ≤ ρ ↔
      -(ρ • toOrderedDual (NormedSpace.alNormFunctional (E := Z))) ≤ Φ ∧
        Φ ≤ ρ • toOrderedDual (NormedSpace.alNormFunctional (E := Z)) := by
  refine ⟨fun hnorm ↦ ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · simp only [map_neg, map_smul, ofOrderedDual_toOrderedDual, neg_apply, smul_apply,
      smul_eq_mul, NormedSpace.alNormFunctional_apply_of_nonneg hu]
    have habs : |ofOrderedDual Φ u| ≤ ρ * ‖u‖ :=
      (Real.norm_eq_abs _).symm.trans_le <|
        ((ofOrderedDual Φ).le_opNorm u).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))
    exact neg_le_of_abs_le habs
  · simp only [map_smul, ofOrderedDual_toOrderedDual, smul_apply, smul_eq_mul,
      NormedSpace.alNormFunctional_apply_of_nonneg hu]
    exact (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
      ((ofOrderedDual Φ).le_opNorm u).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))
  · change ‖ofOrderedDual Φ‖ ≤ ρ
    refine (ofOrderedDual Φ).opNorm_le_bound hρ fun x ↦ ?_
    have hp_lo := hlo x⁺ (posPart_nonneg x)
    have hp_hi := hhi x⁺ (posPart_nonneg x)
    have hn_lo := hlo x⁻ (negPart_nonneg x)
    have hn_hi := hhi x⁻ (negPart_nonneg x)
    simp only [map_neg, map_smul, ofOrderedDual_toOrderedDual, neg_apply, smul_apply, smul_eq_mul,
      NormedSpace.alNormFunctional_apply_of_nonneg (posPart_nonneg x),
      NormedSpace.alNormFunctional_apply_of_nonneg (negPart_nonneg x)] at hp_lo hp_hi hn_lo hn_hi
    have hdecomp : ofOrderedDual Φ x = ofOrderedDual Φ x⁺ - ofOrderedDual Φ x⁻ := by
      rw [← map_sub, posPart_sub_negPart]
    have hnorm_parts : ‖x⁺‖ + ‖x⁻‖ = ‖x‖ := by
      rw [← HasALNorm.norm_add_eq_add (posPart_nonneg x) (negPart_nonneg x),
        posPart_add_negPart, norm_abs_eq_norm]
    rw [Real.norm_eq_abs, hdecomp, abs_le]
    constructor <;> nlinarith

/-- In the ordered dual of an `AL`-space, every finite nonempty family of pairwise-intersecting
closed balls has a nonempty common intersection. -/
theorem nonempty_biInter_closedBall_of_hasALNorm {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {Φ : ι → OrderedDual Z} {r : ι → ℝ}
    (hinter : ∀ i ∈ s, ∀ j ∈ s, (closedBall (Φ i) (r i) ∩ closedBall (Φ j) (r j)).Nonempty) :
    (⋂ i ∈ s, closedBall (Φ i) (r i)).Nonempty := by
  let e : OrderedDual Z := toOrderedDual (NormedSpace.alNormFunctional (E := Z))
  have hpair : ∀ i ∈ s, ∀ j ∈ s, Φ i - r i • e ≤ Φ j + r j • e := fun i hi j hj ↦ by
    obtain ⟨hri, hrj, hdist⟩ :=
      NormedSpace.nonempty_closedBall_inter_closedBall_iff.mp (hinter i hi j hj)
    have hle := ((norm_le_iff_smul_alNormFunctional_le (add_nonneg hri hrj)).mp hdist).2
    rw [add_smul] at hle
    exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add'.mp hle).trans_eq (by abel))
  let Ψ : OrderedDual Z := s.sup' hs fun k ↦ Φ k - r k • e
  refine ⟨Ψ, mem_iInter₂.mpr fun i hi ↦ ?_⟩
  obtain ⟨hri, -, -⟩ :=
    NormedSpace.nonempty_closedBall_inter_closedBall_iff.mp (hinter i hi i hi)
  rw [mem_closedBall, dist_eq_norm]
  refine (norm_le_iff_smul_alNormFunctional_le hri).mpr ⟨?_, ?_⟩
  · have h1 : Φ i - r i • e ≤ Ψ := Finset.le_sup' (fun k ↦ Φ k - r k • e) hi
    exact neg_le_sub_iff_le_add'.mpr (sub_le_iff_le_add'.mp h1)
  · have h2 : Ψ ≤ Φ i + r i • e := Finset.sup'_le hs _ fun k hk ↦ hpair k hk i hi
    exact sub_le_iff_le_add'.mpr h2

end ALDualIntersection

end OrderedDual

/-! ### Definition and Isometric Invariance of Lindenstrauss Spaces -/

namespace NormedSpace

/-- A real normed space `X` is a *Lindenstrauss space* (or *$L^1$-predual*) if its strong dual
`StrongDual ℝ X` is linearly isometric to `MeasureTheory.Lp ℝ 1 μ` for some measure space
`(Ω, μ)`. -/
def IsLindenstraussSpace (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω),
    Nonempty (StrongDual ℝ X ≃ₗᵢ[ℝ] Lp ℝ 1 μ)

/-- Definitional equation for `NormedSpace.IsLindenstraussSpace`. -/
theorem isLindenstraussSpace_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsLindenstraussSpace X =
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω),
        Nonempty (StrongDual ℝ X ≃ₗᵢ[ℝ] Lp ℝ 1 μ) := by rfl

@[simp, grind =]
theorem isLindenstraussSpace_iff {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsLindenstraussSpace X ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω),
        Nonempty (StrongDual ℝ X ≃ₗᵢ[ℝ] Lp ℝ 1 μ) := by rfl

end NormedSpace

namespace LinearIsometryEquiv

/-- Surjective real-linear isometry induced on strong duals by `e : X ≃ₗᵢ[ℝ] Y`. -/
private noncomputable def strongDualCongr {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) :
    StrongDual ℝ X ≃ₗᵢ[ℝ] StrongDual ℝ Y :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun f ↦ f.comp e.symm.toLinearIsometry.toContinuousLinearMap
      invFun := fun g ↦ g.comp e.toLinearIsometry.toContinuousLinearMap
      left_inv := fun f ↦ ContinuousLinearMap.ext fun x ↦ by simp
      right_inv := fun g ↦ ContinuousLinearMap.ext fun y ↦ by simp
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
    (fun f ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun y ↦ by
      change ‖f (e.symm y)‖ ≤ ‖f‖ * ‖y‖
      simpa only [norm_map] using f.le_opNorm (e.symm y))
    (fun g ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ by
      change ‖g (e x)‖ ≤ ‖g‖ * ‖x‖
      simpa only [norm_map] using g.le_opNorm (e x))

/-- Being a Lindenstrauss space is invariant under surjective real-linear isometries. -/
theorem isLindenstraussSpace_iff {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) :
    NormedSpace.IsLindenstraussSpace X ↔ NormedSpace.IsLindenstraussSpace Y := by
  simp only [NormedSpace.isLindenstraussSpace_iff]
  exact ⟨fun ⟨Ω, m, μ, ⟨U⟩⟩ ↦ ⟨Ω, m, μ, ⟨(strongDualCongr e).symm.trans U⟩⟩,
    fun ⟨Ω, m, μ, ⟨U⟩⟩ ↦ ⟨Ω, m, μ, ⟨(strongDualCongr e).trans U⟩⟩⟩

end LinearIsometryEquiv

/-! ### Finite Almost-Intersection Property via Hahn--Banach Descent from the Bidual -/

namespace NormedSpace

section FiniteAlmostIntersection

/-- **Bidual-to-primal ball-intersection descent**: if a finite family of closed balls in a real
normed space `X` with nonnegative radii admits a common point in the bidual
`StrongDual ℝ (StrongDual ℝ X)` under `inclusionInDoubleDual`, then for every `ε > 0` the open
balls `ball (x i) (r i + ε)` have a nonempty intersection in `X`. -/
theorem nonempty_biInter_ball_add_of_doubleDual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ι : Type*} {s : Finset ι} {x : ι → X} {r : ι → ℝ} (hr : ∀ i ∈ s, 0 ≤ r i)
    (hbidual : (⋂ i ∈ s, closedBall (inclusionInDoubleDual ℝ X (x i)) (r i)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    (⋂ i ∈ s, ball (x i) (r i + ε)).Nonempty := by
  classical
  obtain ⟨Φstar, hΦstar⟩ := hbidual
  have hΦbound : ∀ i : s, ∀ f : StrongDual ℝ X,
      |Φstar f - f (x i.val)| ≤ r i.val * ‖f‖ := fun i f ↦ by
    have hi : Φstar ∈ closedBall (inclusionInDoubleDual ℝ X (x i.val)) (r i.val) :=
      mem_iInter₂.mp hΦstar i.val i.property
    rw [mem_closedBall, dist_eq_norm] at hi
    calc |Φstar f - f (x i.val)|
        = ‖(Φstar - inclusionInDoubleDual ℝ X (x i.val)) f‖ := by
            rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖Φstar - inclusionInDoubleDual ℝ X (x i.val)‖ * ‖f‖ :=
            ContinuousLinearMap.le_opNorm _ f
      _ ≤ r i.val * ‖f‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg f)
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let B : Set (s → X) := Set.pi Set.univ fun i : s ↦ ball (x i.val) (r i.val + ε)
  let Δ : Submodule ℝ (s → X) := LinearMap.range (LinearMap.pi fun _ : s ↦ LinearMap.id)
  have hB_conv : Convex ℝ B := convex_pi fun i _ ↦ convex_ball (x i.val) (r i.val + ε)
  have hB_open : IsOpen B := isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_ball
  have hdisj : Disjoint B (Δ : Set (s → X)) := by
    rw [Set.disjoint_left]
    rintro y hyB ⟨z, rfl⟩
    have hz : z ∈ ⋂ i ∈ s, ball (x i) (r i + ε) :=
      mem_iInter₂.mpr fun i hi ↦ hyB ⟨i, hi⟩ trivial
    rw [hemp] at hz
    exact hz
  obtain ⟨F, u, hFB, huΔ⟩ := geometric_hahn_banach_open hB_conv hB_open Δ.convex hdisj
  have hu0 : u ≤ 0 := by simpa using huΔ 0 Δ.zero_mem
  have hF_diag : ∀ z : X, F (fun _ : s ↦ z) = 0 := fun z ↦ by
    by_contra hne
    let c : ℝ := (u - 1) / F (fun _ : s ↦ z)
    have hmem : (fun _ : s ↦ c • z) ∈ Δ := ⟨c • z, rfl⟩
    have hle := huΔ _ hmem
    have heval : F (fun _ : s ↦ c • z) = u - 1 := by
      rw [show (fun _ : s ↦ c • z) = c • (fun _ : s ↦ z) from rfl, map_smul, smul_eq_mul]
      exact div_mul_cancel₀ (u - 1) hne
    linarith
  let f : s → StrongDual ℝ X := fun i ↦
    F.comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : s ↦ X) i)
  have hF_decomp : ∀ y : s → X, F y = ∑ i : s, f i (y i) := fun y ↦ by
    have hy : y = ∑ i : s, Pi.single i (y i) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy, map_sum]
    rfl
  have hsum_f_zero : ∑ i : s, f i = 0 := by
    ext z
    rw [FunLike.coe_sum, Finset.sum_apply, zero_apply, ← hF_decomp (fun _ : s ↦ z), hF_diag z]
  have hcenter_mem : (fun i : s ↦ x i.val) ∈ B := fun i _ ↦ by
    rw [mem_ball, dist_self]; linarith [hr i.val i.property]
  have hF_ne : ∑ i : s, ‖f i‖ ≠ 0 := by
    intro h0
    have hfi0 : ∀ i : s, f i = 0 := fun i ↦ norm_eq_zero.mp <|
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j))
        (Finset.mem_univ i)).trans_eq h0) (norm_nonneg _)
    have hFx : F (fun i : s ↦ x i.val) = 0 := by simp [hF_decomp, hfi0]
    linarith [hFB _ hcenter_mem]
  have hS_pos : 0 < ∑ i : s, ‖f i‖ :=
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (f i)).lt_of_ne' hF_ne
  have hR_pos : 0 < (∑ i : s, (r i.val + ε / 2)) + 1 := by
    have : 0 ≤ ∑ i : s, (r i.val + ε / 2) :=
      Finset.sum_nonneg fun i _ ↦ by linarith [hr i.val i.property]
    linarith
  let δ : ℝ := (ε / 4) * (∑ i : s, ‖f i‖) / ((∑ i : s, (r i.val + ε / 2)) + 1)
  have hδ_pos : 0 < δ := div_pos (mul_pos (by linarith) hS_pos) hR_pos
  have hw_exists : ∀ i : s, ∃ w : X, ‖w‖ ≤ 1 ∧ ‖f i‖ - δ ≤ f i w := fun i ↦ by
    by_cases hfi : ‖f i‖ ≤ δ
    · exact ⟨0, by simp, by simp; linarith⟩
    · push Not at hfi
      by_contra hnone
      push Not at hnone
      have hle_op : ‖f i‖ ≤ ‖f i‖ - δ :=
        (f i).opNorm_le_bound (sub_pos.mpr hfi).le fun z ↦ by
          by_cases hz : z = 0
          · subst hz; simp
          · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
            let u₁ : X := ‖z‖⁻¹ • z
            have hu₁_norm : ‖u₁‖ ≤ 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
                inv_mul_cancel₀ hz_pos.ne']
            have h1 : f i u₁ < ‖f i‖ - δ := hnone u₁ hu₁_norm
            have h2 : -(f i u₁) < ‖f i‖ - δ := by
              simpa only [map_neg] using hnone (-u₁) (by rwa [norm_neg])
            have habs : |f i u₁| ≤ ‖f i‖ - δ := abs_le.mpr ⟨by linarith, h1.le⟩
            have hscale : ‖f i z‖ = |f i u₁| * ‖z‖ := by
              dsimp only [u₁]
              rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hz_pos),
                Real.norm_eq_abs, mul_right_comm, inv_mul_cancel₀ hz_pos.ne', one_mul]
            rw [hscale]
            exact mul_le_mul_of_nonneg_right habs hz_pos.le
      linarith
  choose w hw_norm hw_val using hw_exists
  let y : s → X := fun i ↦ x i.val + (r i.val + ε / 2) • w i
  have hyB : y ∈ B := fun i _ ↦ by
    have hri : 0 ≤ r i.val + ε / 2 := by linarith [hr i.val i.property]
    rw [mem_ball, dist_eq_norm, show y i - x i.val = (r i.val + ε / 2) • w i by simp [y],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hri]
    calc (r i.val + ε / 2) * ‖w i‖ ≤ (r i.val + ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left (hw_norm i) hri
      _ < r i.val + ε := by linarith
  have hFy_lt : F y < 0 := (hFB y hyB).trans_le hu0
  have hcenter_lb : -(∑ i : s, r i.val * ‖f i‖) ≤ ∑ i : s, f i (x i.val) := by
    have hΦ0 : ∑ i : s, Φstar (f i) = 0 := by rw [← map_sum, hsum_f_zero, map_zero]
    have hsum_le : ∑ i : s, (Φstar (f i) - f i (x i.val)) ≤ ∑ i : s, r i.val * ‖f i‖ :=
      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hΦbound i (f i))
    rw [Finset.sum_sub_distrib, hΦ0, zero_sub] at hsum_le
    linarith
  have hpert_lb : ∑ i : s, ((r i.val + ε / 2) * ‖f i‖ - (r i.val + ε / 2) * δ) ≤
      ∑ i : s, f i ((r i.val + ε / 2) • w i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hw_val i) (by linarith [hr i.val i.property])
  have hFy_eq : F y = (∑ i : s, f i (x i.val)) + ∑ i : s, f i ((r i.val + ε / 2) • w i) := by
    rw [hF_decomp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ map_add (f i) _ _
  have hδ_sum : (∑ i : s, (r i.val + ε / 2)) * δ ≤ (ε / 4) * ∑ i : s, ‖f i‖ := by
    dsimp only [δ]
    rw [mul_div_assoc', div_le_iff₀ hR_pos]
    have hle : ∑ i : s, (r i.val + ε / 2) ≤ (∑ i : s, (r i.val + ε / 2)) + 1 := by linarith
    calc (∑ i : s, (r i.val + ε / 2)) * ((ε / 4) * ∑ i : s, ‖f i‖)
        = ((ε / 4) * ∑ i : s, ‖f i‖) * ∑ i : s, (r i.val + ε / 2) := mul_comm _ _
      _ ≤ ((ε / 4) * ∑ i : s, ‖f i‖) * ((∑ i : s, (r i.val + ε / 2)) + 1) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (by linarith) hS_pos.le)
  have hsimp : ∑ i : s, ((r i.val + ε / 2) * ‖f i‖ - (r i.val + ε / 2) * δ) =
      (∑ i : s, r i.val * ‖f i‖) + (ε / 2) * (∑ i : s, ‖f i‖) -
        (∑ i : s, (r i.val + ε / 2)) * δ := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hFy_pos : (ε / 4) * (∑ i : s, ‖f i‖) ≤ F y := by linarith
  linarith [mul_pos (show (0 : ℝ) < ε / 4 by linarith) hS_pos]

/-- **Open-ball finite almost-intersection property of Lindenstrauss spaces**: if `X` is a
Lindenstrauss space and `(closedBall (x i) (r i))_{i ∈ s}` is a nonempty finite family of
pairwise-intersecting closed balls in `X`, then for every `ε > 0` the enlarged open balls
`ball (x i) (r i + ε)` have a nonempty intersection in `X`. -/
theorem IsLindenstraussSpace.nonempty_biInter_ball_add_of_finset
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : IsLindenstraussSpace X)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x : ι → X} {r : ι → ℝ}
    (hinter : ∀ i ∈ s, ∀ j ∈ s, (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    (⋂ i ∈ s, ball (x i) (r i + ε)).Nonempty := by
  obtain ⟨Ω, m, μ, ⟨U⟩⟩ := hX
  let V : StrongDual ℝ (StrongDual ℝ X) ≃ₗᵢ[ℝ] OrderedDual (Lp ℝ 1 μ) :=
    (LinearIsometryEquiv.strongDualCongr U).trans OrderedDual.toOrderedDual
  let j := inclusionInDoubleDual ℝ X
  have hr : ∀ i ∈ s, 0 ≤ r i := fun i hi ↦
    (nonempty_closedBall_inter_closedBall_iff.mp (hinter i hi i hi)).1
  have hpairV : ∀ i ∈ s, ∀ k ∈ s,
      (closedBall (V (j (x i))) (r i) ∩ closedBall (V (j (x k))) (r k)).Nonempty := by
    intro i hi k hk
    obtain ⟨hri, hrk, hdist⟩ := nonempty_closedBall_inter_closedBall_iff.mp (hinter i hi k hk)
    refine nonempty_closedBall_inter_closedBall_iff.mpr ⟨hri, hrk, ?_⟩
    rw [← map_sub V, LinearIsometryEquiv.norm_map, ← map_sub j]
    exact (double_dual_bound ℝ X (x i - x k)).trans hdist
  obtain ⟨Ψ, hΨ⟩ := OrderedDual.nonempty_biInter_closedBall_of_hasALNorm hs hpairV
  refine nonempty_biInter_ball_add_of_doubleDual hr ⟨V.symm Ψ, mem_iInter₂.mpr fun i hi ↦ ?_⟩ hε
  have hiΨ : Ψ ∈ closedBall (V (j (x i))) (r i) := mem_iInter₂.mp hΨ i hi
  rw [mem_closedBall, dist_eq_norm] at hiΨ ⊢
  calc ‖V.symm Ψ - j (x i)‖ = ‖V.symm Ψ - V.symm (V (j (x i)))‖ := by
        rw [LinearIsometryEquiv.symm_apply_apply]
    _ = ‖Ψ - V (j (x i))‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
    _ ≤ r i := hiΨ

/-- **Finite almost-intersection property of Lindenstrauss spaces**: if `X` is a Lindenstrauss
space and `(closedBall (x i) (r i))_{i ∈ s}` is a nonempty finite family of pairwise-intersecting
closed balls in `X`, then for every `ε > 0` the enlarged closed balls `closedBall (x i) (r i + ε)`
have a nonempty common intersection in `X`. -/
theorem IsLindenstraussSpace.nonempty_biInter_closedBall_add_of_finset
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : IsLindenstraussSpace X)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x : ι → X} {r : ι → ℝ}
    (hinter : ∀ i ∈ s, ∀ j ∈ s, (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    (⋂ i ∈ s, closedBall (x i) (r i + ε)).Nonempty := by
  obtain ⟨z, hz⟩ := hX.nonempty_biInter_ball_add_of_finset hs hinter hε
  exact ⟨z, mem_iInter₂.mpr fun i hi ↦ ball_subset_closedBall (mem_iInter₂.mp hz i hi)⟩

end FiniteAlmostIntersection

/-! ### Lindenstrauss's Compact-Center Ball Intersection Theorem -/

section CompactBallIntersection

/-- Set of admissible radius profiles on `K` bounded above by `r` whose closed balls remain
pairwise intersecting. -/
private def admissibleRadii {X : Type*} [SeminormedAddCommGroup X] (K : Set X) (r : X → ℝ) :
    Set (K → ℝ) :=
  {ρ : K → ℝ | (∀ c : K, 0 ≤ ρ c ∧ ρ c ≤ r c.val) ∧ ∀ c c' : K, ‖(c : X) - c'‖ ≤ ρ c + ρ c'}

/-- Zorn existence of a pointwise minimal admissible radius profile below `r`. -/
private lemma exists_minimal_admissibleRadii {X : Type*} [SeminormedAddCommGroup X]
    {K : Set X} {r : X → ℝ} (hr0 : ∀ c : K, 0 ≤ r c.val)
    (hpair : ∀ c c' : K, ‖(c : X) - c'‖ ≤ r c.val + r c'.val) :
    ∃ ρ : K → ℝ, Minimal (· ∈ admissibleRadii K r) ρ := by
  have hr_mem : (fun c : K ↦ r c.val) ∈ admissibleRadii K r :=
    ⟨fun c ↦ ⟨hr0 c, le_rfl⟩, hpair⟩
  obtain ⟨ρ, -, hmin⟩ := @zorn_le_nonempty₀ (K → ℝ)ᵒᵈ _ (admissibleRadii K r)
    (fun C hC hchain y hy ↦ by
      let lb : K → ℝ := fun c ↦ sInf ((fun g : K → ℝ ↦ g c) '' C)
      have hne (c : K) : ((fun g : K → ℝ ↦ g c) '' C).Nonempty := ⟨y c, y, hy, rfl⟩
      have hbdd (c : K) : BddBelow ((fun g : K → ℝ ↦ g c) '' C) :=
        ⟨0, fun _ ⟨g, hg, hval⟩ ↦ hval ▸ ((hC hg).1 c).1⟩
      have hlb_le : ∀ z ∈ C, lb ≤ z := fun z hz c ↦ csInf_le (hbdd c) ⟨z, hz, rfl⟩
      refine ⟨lb, ⟨fun c ↦ ⟨le_csInf (hne c) fun _ ⟨g, hg, hval⟩ ↦ hval ▸ ((hC hg).1 c).1,
        (hlb_le y hy c).trans ((hC hy).1 c).2⟩, fun c c' ↦ ?_⟩, hlb_le⟩
      have hcross : ∀ g₁ ∈ C, ∀ g₂ ∈ C, ‖(c : X) - c'‖ ≤ g₁ c + g₂ c' := by
        intro g₁ hg₁ g₂ hg₂
        rcases hchain.total hg₁ hg₂ with hle | hle
        · exact ((hC hg₂).2 c c').trans (add_le_add_left (hle c) _)
        · exact ((hC hg₁).2 c c').trans (add_le_add_right (hle c') _)
      have hstep : ∀ g₂ ∈ C, ‖(c : X) - c'‖ - g₂ c' ≤ lb c := fun g₂ hg₂ ↦
        le_csInf (hne c) fun _ ⟨g₁, hg₁, hval⟩ ↦
          hval ▸ sub_le_iff_le_add.mpr (hcross g₁ hg₁ g₂ hg₂)
      have hstep2 : ‖(c : X) - c'‖ - lb c ≤ lb c' :=
        le_csInf (hne c') fun _ ⟨g₂, hg₂, hval⟩ ↦
          hval ▸ sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (hstep g₂ hg₂))
      linarith)
    (fun c : K ↦ r c.val) hr_mem
  exact ⟨ρ, hmin.1, fun σ hσ hσρ ↦ hmin.2 hσ hσρ⟩

/-- A minimal admissible radius profile satisfies the extremal identity
`ρ c = sSup ((fun c' : K ↦ max 0 (‖c - c'‖ - ρ c')) '' univ)` and is `1`-Lipschitz on `K`. -/
private lemma minimal_admissibleRadii_lipschitz {X : Type*} [SeminormedAddCommGroup X]
    {K : Set X} (hKne : K.Nonempty) {r : X → ℝ} {ρ : K → ℝ}
    (hmin : Minimal (· ∈ admissibleRadii K r) ρ) :
    (∀ c : K, ρ c = sSup ((fun c' : K ↦ max 0 (‖(c : X) - c'‖ - ρ c')) '' Set.univ)) ∧
      ∀ c c' : K, |ρ c - ρ c'| ≤ ‖(c : X) - c'‖ := by
  classical
  have : Nonempty K := hKne.to_subtype
  have hρ := hmin.prop
  let S : K → Set ℝ := fun c ↦ (fun c' : K ↦ max 0 (‖(c : X) - c'‖ - ρ c')) '' Set.univ
  have hS_ne : ∀ c : K, (S c).Nonempty := fun c ↦ ⟨_, c, trivial, rfl⟩
  have hS_ub : ∀ c c' : K, max 0 (‖(c : X) - c'‖ - ρ c') ≤ ρ c := fun c c' ↦
    max_le (hρ.1 c).1 (sub_le_iff_le_add.mpr (hρ.2 c c'))
  have hS_bdd : ∀ c : K, BddAbove (S c) := fun c ↦
    ⟨ρ c, fun _ ⟨c', _, hr⟩ ↦ hr ▸ hS_ub c c'⟩
  have hsup_eq : ∀ c₀ : K, ρ c₀ = sSup (S c₀) := fun c₀ ↦ by
    have hm_le : sSup (S c₀) ≤ ρ c₀ :=
      csSup_le (hS_ne c₀) fun _ ⟨c', _, hr⟩ ↦ hr ▸ hS_ub c₀ c'
    have hm_nonneg : 0 ≤ sSup (S c₀) :=
      (le_max_left 0 (‖(c₀ : X) - c₀‖ - ρ c₀)).trans
        (le_csSup (hS_bdd c₀) ⟨c₀, trivial, rfl⟩)
    let σ : K → ℝ := fun c ↦ if c = c₀ then sSup (S c₀) else ρ c
    have hσ_mem : σ ∈ admissibleRadii K r := by
      refine ⟨fun c ↦ ?_, fun c₁ c₂ ↦ ?_⟩
      · dsimp only [σ]
        split_ifs with h
        · subst h; exact ⟨hm_nonneg, hm_le.trans (hρ.1 c).2⟩
        · exact hρ.1 c
      · dsimp only [σ]
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · subst h1; subst h2
          simp only [↓reduceIte, sub_self, norm_zero]
          linarith
        · subst h1
          simp only [↓reduceIte, h2]
          have hmem := le_csSup (hS_bdd c₁) ⟨c₂, trivial, rfl⟩
          linarith [le_max_right 0 (‖(c₁ : X) - c₂‖ - ρ c₂)]
        · subst h2
          simp only [h1, ↓reduceIte]
          have hmem := le_csSup (hS_bdd c₂) ⟨c₁, trivial, rfl⟩
          have hrev : ‖(c₁ : X) - c₂‖ = ‖(c₂ : X) - c₁‖ := norm_sub_rev _ _
          linarith [le_max_right 0 (‖(c₂ : X) - c₁‖ - ρ c₁)]
        · simp only [h1, h2, ↓reduceIte]
          exact hρ.2 c₁ c₂
    have hσ_le : σ ≤ ρ := fun c ↦ by
      dsimp only [σ]; split_ifs with h; · exact h ▸ hm_le
      · exact le_rfl
    exact le_antisymm (hmin.2 hσ_mem hσ_le c₀ |>.trans_eq (by simp [σ])) hm_le
  refine ⟨hsup_eq, fun c₁ c₂ ↦ ?_⟩
  have hhalf : ∀ a b : K, ρ a - ρ b ≤ ‖(a : X) - b‖ := fun a b ↦ by
    rw [sub_le_iff_le_add', hsup_eq a]
    refine csSup_le (hS_ne a) ?_
    rintro _ ⟨c', -, rfl⟩
    refine max_le (add_nonneg (hρ.1 b).1 (norm_nonneg _)) ?_
    have htri : ‖(a : X) - c'‖ ≤ ‖(a : X) - b‖ + ‖(b : X) - c'‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le ((a : X) - b) ((b : X) - c')
    have hbc' : ‖(b : X) - c'‖ - ρ c' ≤ ρ b :=
      (le_max_right 0 _).trans (hS_ub b c')
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hhalf c₁ c₂, (hhalf c₂ c₁).trans_eq (norm_sub_rev _ _)⟩

/-- Covering a nonempty compact set `K ⊆ X` by finitely many open balls of radius `η > 0` with
centers in `K`. -/
private lemma exists_finset_cover_of_isCompact {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) {η : ℝ} (hη : 0 < η) :
    ∃ t : Finset K, t.Nonempty ∧ ∀ c : K, ∃ d ∈ t, dist (c : X) (d : X) < η := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun c : K ↦ ball (c : X) η)
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hη⟩
  have hcov : ∀ c : K, ∃ d ∈ t, dist (c : X) (d : X) < η := fun c ↦ by
    obtain ⟨d, hdt, hdc⟩ := mem_iUnion₂.mp (ht c.property)
    exact ⟨d, hdt, mem_ball.mp hdc⟩
  obtain ⟨x₀, hx₀⟩ := hKne
  obtain ⟨d₀, hd₀, -⟩ := hcov ⟨x₀, hx₀⟩
  exact ⟨t, ⟨d₀, hd₀⟩, hcov⟩

/-- **Lindenstrauss's compact-center ball intersection theorem**: in a complete real Lindenstrauss
space `X`, if `K : Set X` is compact and `(closedBall c (r c))_{c ∈ K}` is a pairwise-intersecting
family of closed balls, then `(⋂ c ∈ K, closedBall c (r c)).Nonempty`. -/
theorem IsLindenstraussSpace.nonempty_biInter_closedBall_of_isCompact
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsLindenstraussSpace X) {K : Set X} (hK : IsCompact K) {r : X → ℝ}
    (hinter : ∀ c ∈ K, ∀ c' ∈ K, (closedBall c (r c) ∩ closedBall c' (r c')).Nonempty) :
    (⋂ c ∈ K, closedBall c (r c)).Nonempty := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, by simp⟩
  have hr0 : ∀ c : K, 0 ≤ r c.val := fun c ↦
    (nonempty_closedBall_inter_closedBall_iff.mp (hinter c.val c.property c.val c.property)).1
  have hpair : ∀ c c' : K, ‖(c : X) - c'‖ ≤ r c.val + r c'.val := fun c c' ↦
    (nonempty_closedBall_inter_closedBall_iff.mp (hinter c.val c.property c'.val c'.property)).2.2
  obtain ⟨ρ, hmin⟩ := exists_minimal_admissibleRadii hr0 hpair
  have hρ := hmin.prop
  obtain ⟨-, hlip⟩ := minimal_admissibleRadii_lipschitz hKne hmin
  have hbase : ∃ u₀ : X, ∀ c : K, ‖u₀ - c‖ ≤ ρ c + (1 / 2 : ℝ) ^ (0 : ℕ) := by
    obtain ⟨t, htne, hcov⟩ := exists_finset_cover_of_isCompact hK hKne
      (show (0 : ℝ) < 1 / 4 by norm_num)
    have ht_inter : ∀ d₁ ∈ t, ∀ d₂ ∈ t,
        (closedBall (d₁ : X) (ρ d₁) ∩ closedBall (d₂ : X) (ρ d₂)).Nonempty := fun d₁ _ d₂ _ ↦
      nonempty_closedBall_inter_closedBall_iff.mpr ⟨(hρ.1 d₁).1, (hρ.1 d₂).1, hρ.2 d₁ d₂⟩
    obtain ⟨u₀, hu₀⟩ := hX.nonempty_biInter_closedBall_add_of_finset htne ht_inter
      (show (0 : ℝ) < 1 / 2 by norm_num)
    refine ⟨u₀, fun c ↦ ?_⟩
    obtain ⟨d, hdt, hdc⟩ := hcov c
    rw [dist_eq_norm] at hdc
    have hu₀d : ‖u₀ - d‖ ≤ ρ d + 1 / 2 := by
      simpa only [mem_closedBall, dist_eq_norm] using mem_iInter₂.mp hu₀ d hdt
    have hρdc : ρ d ≤ ρ c + ‖(c : X) - d‖ := by
      have := (le_abs_self (ρ d - ρ c)).trans (hlip d c)
      rwa [norm_sub_rev (d : X) c, sub_le_iff_le_add'] at this
    have htri : ‖u₀ - c‖ ≤ ‖u₀ - d‖ + ‖(c : X) - d‖ := by
      calc ‖u₀ - c‖ = ‖(u₀ - d) + ((d : X) - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖u₀ - d‖ + ‖(d : X) - c‖ := norm_add_le _ _
        _ = ‖u₀ - d‖ + ‖(c : X) - d‖ := by rw [norm_sub_rev (d : X) c]
    simp only [pow_zero]
    linarith
  have hstep : ∀ (n : ℕ) (un : X), (∀ c : K, ‖un - c‖ ≤ ρ c + (1 / 2 : ℝ) ^ n) →
      ∃ w : X, (∀ c : K, ‖w - c‖ ≤ ρ c + (1 / 2 : ℝ) ^ (n + 1)) ∧
        ‖w - un‖ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ (n + 1) := by
    intro n un hun
    classical
    let η : ℝ := (1 / 2 : ℝ) ^ (n + 3)
    have hη : 0 < η := by positivity
    obtain ⟨t, -, hcov⟩ := exists_finset_cover_of_isCompact hK hKne hη
    let s : Finset (Option K) := insert none (t.map ⟨some, Option.some_injective K⟩)
    have hs_ne : s.Nonempty := ⟨none, Finset.mem_insert_self none _⟩
    let xc : Option K → X := fun o ↦ o.elim un Subtype.val
    let rc : Option K → ℝ := fun o ↦ o.elim ((1 / 2 : ℝ) ^ n) ρ
    have hs_inter : ∀ i ∈ s, ∀ j ∈ s,
        (closedBall (xc i) (rc i) ∩ closedBall (xc j) (rc j)).Nonempty := by
      intro i _ j _
      refine nonempty_closedBall_inter_closedBall_iff.mpr ?_
      cases i with
      | none =>
        cases j with
        | none =>
          dsimp only [xc, rc, Option.elim_none]
          refine ⟨by positivity, by positivity, ?_⟩
          rw [sub_self, norm_zero]
          positivity
        | some d =>
          dsimp only [xc, rc, Option.elim_none, Option.elim_some]
          exact ⟨by positivity, (hρ.1 d).1, (hun d).trans_eq (add_comm _ _)⟩
      | some d₁ =>
        cases j with
        | none =>
          dsimp only [xc, rc, Option.elim_none, Option.elim_some]
          refine ⟨(hρ.1 d₁).1, by positivity, ?_⟩
          rw [norm_sub_rev]
          exact hun d₁
        | some d₂ =>
          exact ⟨(hρ.1 d₁).1, (hρ.1 d₂).1, hρ.2 d₁ d₂⟩
    obtain ⟨w, hw⟩ := hX.nonempty_biInter_closedBall_add_of_finset hs_ne hs_inter
      (show 0 < 2 * η by positivity)
    refine ⟨w, fun c ↦ ?_, ?_⟩
    · obtain ⟨d, hdt, hdc⟩ := hcov c
      rw [dist_eq_norm] at hdc
      have hd_mem : some d ∈ s := Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hdt)
      have hwd : ‖w - d‖ ≤ ρ d + 2 * η := by
        simpa only [mem_closedBall, dist_eq_norm, xc, rc, Option.elim_some] using
          mem_iInter₂.mp hw (some d) hd_mem
      have hρdc : ρ d ≤ ρ c + ‖(c : X) - d‖ := by
        have := (le_abs_self (ρ d - ρ c)).trans (hlip d c)
        rwa [norm_sub_rev (d : X) c, sub_le_iff_le_add'] at this
      have htri : ‖w - c‖ ≤ ‖w - d‖ + ‖(c : X) - d‖ := by
        calc ‖w - c‖ = ‖(w - d) + ((d : X) - c)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖w - d‖ + ‖(d : X) - c‖ := norm_add_le _ _
          _ = ‖w - d‖ + ‖(c : X) - d‖ := by rw [norm_sub_rev (d : X) c]
      have h4η : 4 * η = (1 / 2 : ℝ) ^ (n + 1) := by dsimp only [η]; ring
      linarith
    · have hnone : ‖w - un‖ ≤ (1 / 2 : ℝ) ^ n + 2 * η := by
        simpa only [mem_closedBall, dist_eq_norm, xc, rc, Option.elim_none] using
          mem_iInter₂.mp hw none (Finset.mem_insert_self none _)
      have h2η : 2 * η ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        have : 2 * η = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by dsimp only [η]; ring
        have hpos : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
        linarith
      linarith
  let seq : ∀ n : ℕ, {w : X // ∀ c : K, ‖w - c‖ ≤ ρ c + (1 / 2 : ℝ) ^ n} :=
    Nat.rec ⟨hbase.choose, hbase.choose_spec⟩ fun n p ↦
      ⟨(hstep n p.val p.property).choose, (hstep n p.val p.property).choose_spec.1⟩
  let u : ℕ → X := fun n ↦ (seq n).val
  have hu_ball : ∀ (n : ℕ) (c : K), ‖u n - c‖ ≤ ρ c + (1 / 2 : ℝ) ^ n :=
    fun n c ↦ (seq n).property c
  have hu_step : ∀ n : ℕ, dist (u n) (u (n + 1)) ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have h := (hstep n (seq n).val (seq n).property).choose_spec.2
    rw [dist_comm, dist_eq_norm]
    exact h.trans_eq (by ring)
  have hcauchy : CauchySeq u :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) (3 / 2 : ℝ) (by norm_num) hu_step
  obtain ⟨xlim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨xlim, mem_iInter₂.mpr fun z hz ↦ ?_⟩
  let c : K := ⟨z, hz⟩
  have hnorm_lim : Tendsto (fun n ↦ ‖u n - c‖) atTop (𝓝 ‖xlim - c‖) :=
    (hlim.sub_const (c : X)).norm
  have hrhs_lim : Tendsto (fun n : ℕ ↦ ρ c + (1 / 2 : ℝ) ^ n) atTop (𝓝 (ρ c + 0)) :=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hle : ‖xlim - c‖ ≤ ρ c + 0 :=
    le_of_tendsto_of_tendsto hnorm_lim hrhs_lim (Eventually.of_forall fun n ↦ hu_ball n c)
  rw [mem_closedBall, dist_eq_norm]
  exact (hle.trans_eq (add_zero _)).trans (hρ.1 c).2

/-- Indexed form of Lindenstrauss's ball intersection theorem: if `(closedBall (c i) (r i))_{i ∈ s}`
is a pairwise-intersecting family in a complete Lindenstrauss space `X` whose center set `c '' s`
is compact, then `(⋂ i ∈ s, closedBall (c i) (r i)).Nonempty`. -/
theorem IsLindenstraussSpace.nonempty_biInter_closedBall_of_isCompact_image
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsLindenstraussSpace X) {ι : Type*} {s : Set ι} {c : ι → X}
    (hc : IsCompact (c '' s)) {r : ι → ℝ}
    (hinter : ∀ i ∈ s, ∀ j ∈ s, (closedBall (c i) (r i) ∩ closedBall (c j) (r j)).Nonempty) :
    (⋂ i ∈ s, closedBall (c i) (r i)).Nonempty := by
  let R : X → ℝ := fun z ↦ sInf {t : ℝ | ∃ i ∈ s, c i = z ∧ r i = t}
  have hne : ∀ z ∈ c '' s, {t : ℝ | ∃ i ∈ s, c i = z ∧ r i = t}.Nonempty := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨r i, i, hi, rfl, rfl⟩
  have hbdd : ∀ z : X, BddBelow {t : ℝ | ∃ i ∈ s, c i = z ∧ r i = t} := fun z ↦
    ⟨0, fun _ ⟨i, hi, _, hri⟩ ↦
      hri ▸ (nonempty_closedBall_inter_closedBall_iff.mp (hinter i hi i hi)).1⟩
  have hpair : ∀ z ∈ c '' s, ∀ z' ∈ c '' s,
      (closedBall z (R z) ∩ closedBall z' (R z')).Nonempty := by
    intro z hz z' hz'
    refine nonempty_closedBall_inter_closedBall_iff.mpr ⟨?_, ?_, ?_⟩
    · exact le_csInf (hne z hz) fun _ ⟨i, hi, _, hri⟩ ↦
        hri ▸ (nonempty_closedBall_inter_closedBall_iff.mp (hinter i hi i hi)).1
    · exact le_csInf (hne z' hz') fun _ ⟨j, hj, _, hrj⟩ ↦
        hrj ▸ (nonempty_closedBall_inter_closedBall_iff.mp (hinter j hj j hj)).1
    · have h1 : ∀ j ∈ s, c j = z' → ‖z - z'‖ - r j ≤ R z := fun j hj hjz' ↦
        le_csInf (hne z hz) fun _ ⟨i, hi, hiz, hri⟩ ↦ by
          subst hiz; subst hjz'; subst hri
          exact sub_le_iff_le_add.mpr
            (nonempty_closedBall_inter_closedBall_iff.mp (hinter i hi j hj)).2.2
      have h2 : ‖z - z'‖ - R z ≤ R z' :=
        le_csInf (hne z' hz') fun _ ⟨j, hj, hjz', hrj⟩ ↦
          hrj ▸ sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (h1 j hj hjz'))
      linarith
  obtain ⟨xlim, hxlim⟩ := hX.nonempty_biInter_closedBall_of_isCompact hc hpair
  refine ⟨xlim, mem_iInter₂.mpr fun i hi ↦ ?_⟩
  have hmem : xlim ∈ closedBall (c i) (R (c i)) :=
    mem_iInter₂.mp hxlim (c i) ⟨i, hi, rfl⟩
  exact closedBall_subset_closedBall (csInf_le (hbdd (c i)) ⟨i, hi, rfl, rfl⟩) hmem

end CompactBallIntersection

/-! ### Canonical Benchmarks and Euclidean Plane Counterexample -/

section Witnesses

/-- For every countable discrete index type `ι`, the real Banach space `C₀(ι, ℝ)` of functions
vanishing at infinity is a Lindenstrauss space (with dual `ℓ¹(ι) ≅ L¹(Measure.count)`). -/
theorem isLindenstraussSpace_zeroAtInfty (ι : Type u) [TopologicalSpace ι] [DiscreteTopology ι]
    [Countable ι] : IsLindenstraussSpace C₀(ι, ℝ) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  exact ⟨ι, ⊤, Measure.count,
    ⟨(ZeroAtInftyContinuousMap.dualEquiv ℝ ι).symm.trans
      (lp.toLpCountLinearIsometryEquiv ℝ (α := ι) (E := ℝ) (p := 1))⟩⟩

/-- The classical sequence space `c₀ = C₀(ℕ, ℝ)` is a Lindenstrauss space. -/
theorem isLindenstraussSpace_zeroAtInfty_nat : IsLindenstraussSpace C₀(ℕ, ℝ) :=
  isLindenstraussSpace_zeroAtInfty ℕ

/-- Surjective real-linear isometry `C₀(Unit, ℝ) ≃ₗᵢ[ℝ] ℝ` given by evaluation at `()`. -/
private noncomputable def zeroAtInftyUnitEquivReal : C₀(Unit, ℝ) ≃ₗᵢ[ℝ] ℝ :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun f ↦ f ()
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun f ↦ by
        rw [ZeroAtInftyContinuousMap.norm_eq_iSup_norm, ciSup_unique]
        rfl }
    fun c ↦ ⟨ZeroAtInftyContinuousMap.single () c, by simp⟩

/-- The real line `ℝ` is a Lindenstrauss space. -/
theorem isLindenstraussSpace_real : IsLindenstraussSpace ℝ :=
  zeroAtInftyUnitEquivReal.isLindenstraussSpace_iff.mp (isLindenstraussSpace_zeroAtInfty Unit)

/-- The two-dimensional Euclidean plane `EuclideanSpace ℝ (Fin 2)` is *not* a Lindenstrauss space:
closed unit balls centered at the vertices `(-1, 0)`, `(1, 0)`, and `(0, √3)` of an equilateral
triangle of side `2` intersect pairwise at the edge midpoints, yet have empty triple intersection.
-/
theorem not_isLindenstraussSpace_euclideanSpace_fin_two :
    ¬ IsLindenstraussSpace (EuclideanSpace ℝ (Fin 2)) := by
  intro hL
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.sqrt 3]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    match i with
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
  have hsq : ∀ i j : Fin 3, i ≠ j → ‖v i - v j‖ ^ 2 = 4 := by
    intro i j hij
    rw [EuclideanSpace.real_norm_sq_eq]
    fin_cases i <;> fin_cases j <;> first
      | contradiction
      | (simp only [v, v₀, v₁, v₂, Fin.isValue, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, WithLp.ofLp_sub, Pi.sub_apply]
         nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  have hpair : ∀ i ∈ (Set.univ : Set (Fin 3)), ∀ j ∈ (Set.univ : Set (Fin 3)),
      (closedBall (v i) 1 ∩ closedBall (v j) 1).Nonempty := by
    intro i _ j _
    refine nonempty_closedBall_inter_closedBall_iff.mpr ⟨zero_le_one, zero_le_one, ?_⟩
    by_cases hij : i = j
    · subst hij; simp
    · have h4 := hsq i j hij
      nlinarith [norm_nonneg (v i - v j)]
  obtain ⟨p, hp⟩ := hL.nonempty_biInter_closedBall_of_isCompact_image
    (Set.finite_univ.image v).isCompact (r := fun _ : Fin 3 ↦ (1 : ℝ)) hpair
  have hpi (i : Fin 3) : ‖p - v i‖ ^ 2 ≤ 1 := by
    have h := mem_closedBall.mp (mem_iInter₂.mp hp i trivial)
    rw [dist_eq_norm] at h
    nlinarith [norm_nonneg (p - v i)]
  have hp0 := hpi 0
  have hp1 := hpi 1
  have hp2 := hpi 2
  rw [EuclideanSpace.real_norm_sq_eq] at hp0 hp1 hp2
  simp only [v, v₀, v₁, v₂, Fin.isValue, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, WithLp.ofLp_sub, Pi.sub_apply] at hp0 hp1 hp2
  have hx0 : p.ofLp 0 = 0 := by nlinarith [sq_nonneg (p.ofLp 0), sq_nonneg (p.ofLp 1)]
  have hy0 : p.ofLp 1 = 0 := by nlinarith [sq_nonneg (p.ofLp 0), sq_nonneg (p.ofLp 1)]
  rw [hx0, hy0] at hp2
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

end Witnesses

end NormedSpace

end
