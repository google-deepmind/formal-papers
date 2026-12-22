module

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import PaperLib.MeasureTheory.Measure.PremeasureCompletion.Completion

/-!
# Isometric Complete Boolean Isomorphism with the Carathéodory Measure Algebra

This module establishes the canonical isometric complete Boolean algebra isomorphism between
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m` and
`MeasureTheory.MeasureAlgebra (PaperLib.MeasureTheory.AddContent.caratheodoryMeasure hΩ m hmσ)`
for a finite $\sigma$-subadditive set-algebra content $m : \Omega \to [0, \infty]$, together with
the Cauchy-approximation quotient $\widetilde{\mathbf{S}}/{\sim}$, the diagonal Cauchy-sequence
construction for countable joins, countable additivity of $\bar{m}$, and frame distributivity:

1. **Canonical isometric Boolean isomorphism
   (`PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra`,
   `PaperLib.MeasureTheory.PremeasureCompletion.isometryEquivMeasureAlgebra`,
   `PaperLib.MeasureTheory.PremeasureCompletion.orderIsoMeasureAlgebra`)**:
   extends $A \mapsto [A]_{\hat{m}}$ to an isometric bijection preserving Boolean operations, order,
   and valuation $\overline{\hat{m}}(\Phi(E)) = \bar{m}(E)$.
2. **Complete Boolean algebra, frame distributivity, and countable additivity
   (`PaperLib.MeasureTheory.PremeasureCompletion.completeBooleanAlgebra`,
   `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure_iSup_of_pairwise_disjoint`,
   `PaperLib.MeasureTheory.PremeasureCompletion.inf_iSup_eq_iSup_inf`)**:
   pulls back `sSup` and `sInf` along `orderIsoMeasureAlgebra` without typeclass diamonds,
   proves countable additivity of $\bar{m}$, and establishes frame (`Order.Frame`) distributivity.
3. **Cauchy-approximation quotient $\widetilde{\mathbf{S}}/{\sim}$
   (`PaperLib.MeasureTheory.AddContent.aeSetoid`,
   `PaperLib.MeasureTheory.AddContent.CauchyClosureQuotient`)**:
   equips $\widetilde{\mathbf{S}}/{\sim}$ with `BooleanAlgebra`, `EMetricSpace`, `MetricSpace`, and
   `CompleteBooleanAlgebra` structures and constructs isometric/order isomorphisms with both
   `MeasureTheory.MeasureAlgebra (PaperLib.MeasureTheory.AddContent.caratheodoryMeasure hΩ m hmσ)`
   and `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`.
4. **Explicit diagonal Cauchy-sequence construction for countable joins
   (`PaperLib.MeasureTheory.PremeasureCompletion.exists_cauchySeq_iSup_approx`)**:
   constructs $Y_L = \bigvee_{i < N_L} B^i_{K_L}$ with sharp set-difference tail bound and unique
   characterization of $\bigsqcup_{i=0}^\infty E_i$ via
   `PaperLib.UniformSpace.Completion.ofCauchySeq`.
5. **Concrete witness on `ℝ`
   (`PaperLib.MeasureTheory.exists_premeasureCompletion_isomorphism_real`)**.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra`,
  `PaperLib.MeasureTheory.PremeasureCompletion.isometryEquivMeasureAlgebra`,
  `PaperLib.MeasureTheory.PremeasureCompletion.orderIsoMeasureAlgebra`,
  `PaperLib.MeasureTheory.PremeasureCompletion.completeBooleanAlgebra`
- `PaperLib.MeasureTheory.AddContent.aeSetoid`,
  `PaperLib.MeasureTheory.AddContent.CauchyClosureQuotient`,
  `PaperLib.MeasureTheory.AddContent.CauchyClosureQuotient.mk`,
  `PaperLib.MeasureTheory.AddContent.cauchyClosureQuotientOrderIsoMeasureAlgebra`,
  `PaperLib.MeasureTheory.AddContent.cauchyClosureQuotientIsometryEquivMeasureAlgebra`,
  `PaperLib.MeasureTheory.AddContent.CauchyClosureQuotient.completeBooleanAlgebra`,
  `PaperLib.MeasureTheory.PremeasureCompletion.isometryEquivCauchyClosureQuotient`,
  `PaperLib.MeasureTheory.PremeasureCompletion.orderIsoCauchyClosureQuotient`

## Main results

- `PaperLib.MeasureTheory.PremeasureCompletion.isometry_toMeasureAlgebra`,
  `PaperLib.MeasureTheory.PremeasureCompletion.bijective_toMeasureAlgebra`,
  `PaperLib.MeasureTheory.PremeasureCompletion.measure_toMeasureAlgebra`,
  `PaperLib.MeasureTheory.PremeasureCompletion.orderIsoMeasureAlgebra_map_sSup`,
  `PaperLib.MeasureTheory.PremeasureCompletion.orderIsoMeasureAlgebra_map_sInf`,
  `PaperLib.MeasureTheory.PremeasureCompletion.orderIsoMeasureAlgebra_map_iSup`,
  `PaperLib.MeasureTheory.PremeasureCompletion.orderIsoMeasureAlgebra_map_iInf`,
  `PaperLib.MeasureTheory.PremeasureCompletion.barMeasure_iSup_of_pairwise_disjoint`,
  `PaperLib.MeasureTheory.PremeasureCompletion.inf_iSup_eq_iSup_inf`,
  `PaperLib.MeasureTheory.PremeasureCompletion.sup_iInf_eq_iInf_sup`,
  `PaperLib.MeasureTheory.AddContent.cauchyClosureQuotient_inf_iSup_eq_iSup_inf`,
  `PaperLib.MeasureTheory.PremeasureCompletion.exists_cauchySeq_iSup_approx`,
  `PaperLib.MeasureTheory.exists_premeasureCompletion_isomorphism_real`

## References

- Paul R. Halmos, *Measure Theory*, Springer-Verlag New York, 1950,
  `doi:10.1007/978-1-4684-9440-2`.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`.
- Donald L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, Springer New York, 2013,
  `doi:10.1007/978-1-4614-6956-8`.
* Jun Tanaka, Peter F. McLoughlin, *Construction of A Lattice on the completion space of an
  algebra and an isomorphism to its Caratheodory Extension*, arXiv:0806.2940 (2008) (source
  licensed under CC BY 3.0).
-/

public section

open scoped ENNReal symmDiff Topology NNReal Function
open Set Filter

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open _root_.UniformSpace

private lemma isLUB_orderIso_symm_image {α β : Type*} [PartialOrder α] [CompleteLattice β]
    (e : α ≃o β) (S : Set α) : IsLUB S (e.symm (sSup (e '' S))) :=
  ⟨fun _ ha ↦ e.le_symm_apply.mpr ((isLUB_sSup (e '' S)).1 ⟨_, ha, rfl⟩), fun _ hb ↦
    e.symm_apply_le.mpr ((isLUB_sSup (e '' S)).2 <| by
      rintro _ ⟨_, ha, rfl⟩; exact e.monotone (hb ha))⟩

private lemma isGLB_orderIso_symm_image {α β : Type*} [PartialOrder α] [CompleteLattice β]
    (e : α ≃o β) (S : Set α) : IsGLB S (e.symm (sInf (e '' S))) :=
  ⟨fun _ ha ↦ e.symm_apply_le.mpr ((isGLB_sInf (e '' S)).1 ⟨_, ha, rfl⟩), fun _ hb ↦
    e.le_symm_apply.mpr ((isGLB_sInf (e '' S)).2 <| by
      rintro _ ⟨_, ha, rfl⟩; exact e.monotone (hb ha))⟩

/-! ### 1. Canonical Isometric Boolean Isomorphism into `MeasureAlgebra` -/

namespace PremeasureCompletion

section BaseIsometry

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
  (hmσ : m.IsSigmaSubadditive)

private lemma isometry_toMeasureAlgebraBase :
    Isometry (fun A : PremeasureSet hΩ m ↦
      @MeasureAlgebra.mk X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ)
        A.set (AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem)) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  intro A B
  have hA : MeasurableSet A.set := AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem
  have hB : MeasurableSet B.set := AddContent.isCaratheodory_outerMeasure_of_mem hΩ m B.mem
  change edist (MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ) A.set hA)
    (MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ) B.set hB) = edist A B
  have hAB : A.set ∆ B.set ∈ Ω := by
    rw [Set.symmDiff_def]; exact hΩ.union_mem (hΩ.sdiff_mem A.mem B.mem) (hΩ.sdiff_mem B.mem A.mem)
  rw [MeasureAlgebra.edist_mk_mk, PremeasureSet.edist_eq,
    AddContent.caratheodoryMeasure_apply_eq_outerMeasure,
    AddContent.outerMeasure_apply_of_mem hΩ hmσ hAB]

end BaseIsometry

section Isomorphism

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
  [AddContent.IsFinite m] (hmσ : m.IsSigmaSubadditive)

/-- Canonical isometric Boolean embedding $\Phi : \overline{\Omega} \to \mathcal{M}(\hat{m})$
extending $A \mapsto [A]_{\hat{m}}$ from `PremeasureSet hΩ m` to `PremeasureCompletion hΩ m`. -/
@[expose] noncomputable def toMeasureAlgebra (E : PremeasureCompletion hΩ m) :
    @MeasureAlgebra X (AddContent.outerMeasure hΩ m).caratheodory
      (AddContent.caratheodoryMeasure hΩ m hmσ) :=
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  Completion.extension
    (fun A : PremeasureSet hΩ m ↦
      MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ) A.set
        (AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem)) E

/-- Definitional unfolding of `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra`. -/
lemma toMeasureAlgebra_def (E : PremeasureCompletion hΩ m) :
    toMeasureAlgebra hΩ m hmσ E =
      @Completion.extension (PremeasureSet hΩ m) _
        (@MeasureAlgebra X (AddContent.outerMeasure hΩ m).caratheodory
          (AddContent.caratheodoryMeasure hΩ m hmσ))
        (@MeasureAlgebra.instMetricSpace X (AddContent.outerMeasure hΩ m).caratheodory
          (AddContent.caratheodoryMeasure hΩ m hmσ) _).toUniformSpace
        (fun A : PremeasureSet hΩ m ↦
          @MeasureAlgebra.mk X (AddContent.outerMeasure hΩ m).caratheodory
            (AddContent.caratheodoryMeasure hΩ m hmσ)
            A.set (AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem)) E := rfl

/-- Evaluating `toMeasureAlgebra` on an embedded element $A \in \Omega$ yields its Carathéodory
measure-algebra class $[A]_{\hat{m}}$. -/
@[simp, grind =]
theorem toMeasureAlgebra_coe (A : PremeasureSet hΩ m) :
    toMeasureAlgebra hΩ m hmσ (A : PremeasureCompletion hΩ m) =
      @MeasureAlgebra.mk X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ)
        A.set (AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  exact Completion.extension_coe (isometry_toMeasureAlgebraBase hΩ m hmσ).uniformContinuous A

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` preserves distances. -/
theorem dist_toMeasureAlgebra (E F : PremeasureCompletion hΩ m) :
    @dist (@MeasureAlgebra X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ))
      (@MeasureAlgebra.instMetricSpace X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) _).toDist
      (toMeasureAlgebra hΩ m hmσ E) (toMeasureAlgebra hΩ m hmσ F) = dist E F := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  change dist (toMeasureAlgebra hΩ m hmσ E) (toMeasureAlgebra hΩ m hmσ F) = dist E F
  simp_rw [toMeasureAlgebra_def]
  refine Completion.induction_on₂ E F
    (isClosed_eq
      ((Completion.continuous_extension.comp continuous_fst).dist
        (Completion.continuous_extension.comp continuous_snd))
      (Completion.continuous_dist continuous_fst continuous_snd))
    fun A B ↦ ?_
  rw [← toMeasureAlgebra_def, ← toMeasureAlgebra_def, toMeasureAlgebra_coe, toMeasureAlgebra_coe,
    Completion.dist_eq]
  exact (isometry_toMeasureAlgebraBase hΩ m hmσ).dist_eq A B

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` preserves extended
distances. -/
theorem edist_toMeasureAlgebra (E F : PremeasureCompletion hΩ m) :
    @edist (@MeasureAlgebra X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ))
      (@MeasureAlgebra.instEMetricSpace X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ)).toPseudoEMetricSpace.toEDist
      (toMeasureAlgebra hΩ m hmσ E) (toMeasureAlgebra hΩ m hmσ F) = edist E F := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  change edist (toMeasureAlgebra hΩ m hmσ E) (toMeasureAlgebra hΩ m hmσ F) = edist E F
  rw [edist_dist, edist_dist, dist_toMeasureAlgebra]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` is an isometry. -/
theorem isometry_toMeasureAlgebra :
    @Isometry (PremeasureCompletion hΩ m)
      (@MeasureAlgebra X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ))
      _ (@MeasureAlgebra.instMetricSpace X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) _).toPseudoEMetricSpace
      (toMeasureAlgebra hΩ m hmσ) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  exact Isometry.of_dist_eq (dist_toMeasureAlgebra hΩ m hmσ)

/-- Continuity of `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra`. -/
@[continuity, fun_prop]
theorem continuous_toMeasureAlgebra :
    @Continuous (PremeasureCompletion hΩ m)
      (@MeasureAlgebra X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ))
      _ (@MeasureAlgebra.instMetricSpace X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) _).toUniformSpace.toTopologicalSpace
      (toMeasureAlgebra hΩ m hmσ) :=
  (isometry_toMeasureAlgebra hΩ m hmσ).continuous

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` is injective. -/
theorem injective_toMeasureAlgebra : Function.Injective (toMeasureAlgebra hΩ m hmσ) :=
  (isometry_toMeasureAlgebra hΩ m hmσ).injective

/-- Sequential realization of `toMeasureAlgebra`: if $(B_n)$ in `PremeasureSet hΩ m` approximates
a Carathéodory-measurable set $S$ in outer measure, `toMeasureAlgebra` sends `ofCauchySeq B` to
$[S]_{\hat{m}}$. -/
theorem toMeasureAlgebra_ofCauchySeq_eq_mk {B : ℕ → PremeasureSet hΩ m} (hBc : CauchySeq B)
    {S : Set X} (hS : MeasurableSet[(AddContent.outerMeasure hΩ m).caratheodory] S)
    (hBS : Tendsto (fun n ↦ (AddContent.outerMeasure hΩ m ((B n).set ∆ S)).toReal) atTop (𝓝 0)) :
    toMeasureAlgebra hΩ m hmσ (PaperLib.UniformSpace.Completion.ofCauchySeq B hBc) =
      @MeasureAlgebra.mk X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) S hS := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  have h1 : Tendsto (fun n ↦ toMeasureAlgebra hΩ m hmσ (B n : PremeasureCompletion hΩ m)) atTop
      (𝓝 (toMeasureAlgebra hΩ m hmσ (PaperLib.UniformSpace.Completion.ofCauchySeq B hBc))) :=
    ((continuous_toMeasureAlgebra hΩ m hmσ).tendsto _).comp
      (PaperLib.UniformSpace.Completion.tendsto_ofCauchySeq B hBc)
  have h2 : Tendsto (fun n ↦ toMeasureAlgebra hΩ m hmσ (B n : PremeasureCompletion hΩ m))
      atTop (𝓝 (MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ) S hS)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine (tendsto_congr fun n ↦ ?_).mpr hBS
    have hBm : MeasurableSet (B n).set :=
      AddContent.isCaratheodory_outerMeasure_of_mem hΩ m (B n).mem
    rw [toMeasureAlgebra_coe]
    change dist (MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ) (B n).set hBm)
      (MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ) S hS) = _
    rw [MeasureAlgebra.dist_mk_mk, measureReal_def,
      AddContent.caratheodoryMeasure_apply_eq_outerMeasure]
  exact tendsto_nhds_unique h1 h2

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` is surjective. -/
theorem surjective_toMeasureAlgebra : Function.Surjective (toMeasureAlgebra hΩ m hmσ) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  intro q
  induction q using MeasureAlgebra.ind with | _ S hS =>
  obtain ⟨B, hBc, hBS⟩ := (AddContent.mem_cauchyClosure_iff hΩ m).mp
    ((AddContent.measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mp hS)
  exact ⟨PaperLib.UniformSpace.Completion.ofCauchySeq B hBc,
    toMeasureAlgebra_ofCauchySeq_eq_mk hΩ m hmσ hBc hS hBS⟩

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` is bijective. -/
theorem bijective_toMeasureAlgebra : Function.Bijective (toMeasureAlgebra hΩ m hmσ) :=
  ⟨injective_toMeasureAlgebra hΩ m hmσ, surjective_toMeasureAlgebra hΩ m hmσ⟩

private lemma measureAlgebra_continuous_compl {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] : Continuous (fun a : MeasureAlgebra μ ↦ aᶜ) := by
  refine Isometry.continuous (Isometry.of_dist_eq fun a b ↦ ?_)
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  rw [← MeasureAlgebra.mk_compl, ← MeasureAlgebra.mk_compl,
    MeasureAlgebra.dist_mk_mk, MeasureAlgebra.dist_mk_mk, _root_.compl_symmDiff_compl]

private lemma measureAlgebra_continuous_sup {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] :
    Continuous (fun p : MeasureAlgebra μ × MeasureAlgebra μ ↦ p.1 ⊔ p.2) := by
  refine LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 2) fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ ?_)
  induction a₁ using MeasureAlgebra.ind with | _ A₁ hA₁ =>
  induction a₂ using MeasureAlgebra.ind with | _ A₂ hA₂ =>
  induction b₁ using MeasureAlgebra.ind with | _ B₁ hB₁ =>
  induction b₂ using MeasureAlgebra.ind with | _ B₂ hB₂ =>
  rw [← MeasureAlgebra.mk_union, ← MeasureAlgebra.mk_union, MeasureAlgebra.dist_mk_mk]
  have hle : μ.real ((A₁ ∪ A₂) ∆ (B₁ ∪ B₂)) ≤ μ.real (A₁ ∆ B₁) + μ.real (A₂ ∆ B₂) :=
    (measureReal_mono Set.union_symmDiff_union_subset).trans (measureReal_union_le _ _)
  have h1 : μ.real (A₁ ∆ B₁) ≤ dist (MeasureAlgebra.mk μ A₁ hA₁, MeasureAlgebra.mk μ A₂ hA₂)
      (MeasureAlgebra.mk μ B₁ hB₁, MeasureAlgebra.mk μ B₂ hB₂) :=
    (MeasureAlgebra.dist_mk_mk hA₁ hB₁).symm.trans_le (le_max_left _ _)
  have h2 : μ.real (A₂ ∆ B₂) ≤ dist (MeasureAlgebra.mk μ A₁ hA₁, MeasureAlgebra.mk μ A₂ hA₂)
      (MeasureAlgebra.mk μ B₁ hB₁, MeasureAlgebra.mk μ B₂ hB₂) :=
    (MeasureAlgebra.dist_mk_mk hA₂ hB₂).symm.trans_le (le_max_right _ _)
  simpa [two_mul] using hle.trans (add_le_add h1 h2)

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` maps $\bot$ to $\bot$. -/
@[simp, grind =]
theorem toMeasureAlgebra_bot : toMeasureAlgebra hΩ m hmσ ⊥ = ⊥ := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  have hbot : MeasurableSet (⊥ : PremeasureSet hΩ m).set :=
    AddContent.isCaratheodory_outerMeasure_of_mem hΩ m (⊥ : PremeasureSet hΩ m).mem
  rw [← coe_bot, toMeasureAlgebra_coe]
  change MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ)
    (⊥ : PremeasureSet hΩ m).set hbot = ⊥
  rw [MeasureAlgebra.mk_eq_bot_iff, PremeasureSet.bot_set,
    AddContent.caratheodoryMeasure_apply_eq_outerMeasure, measure_empty]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` maps $\top$ to $\top$. -/
@[simp, grind =]
theorem toMeasureAlgebra_top : toMeasureAlgebra hΩ m hmσ ⊤ = ⊤ := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  have htop : MeasurableSet (⊤ : PremeasureSet hΩ m).set :=
    AddContent.isCaratheodory_outerMeasure_of_mem hΩ m (⊤ : PremeasureSet hΩ m).mem
  rw [← coe_top, toMeasureAlgebra_coe]
  change MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ)
    (⊤ : PremeasureSet hΩ m).set htop = ⊤
  rw [MeasureAlgebra.mk_eq_top_iff, PremeasureSet.top_set, compl_univ,
    AddContent.caratheodoryMeasure_apply_eq_outerMeasure, measure_empty]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` commutes with
complementation. -/
@[simp, grind =]
theorem toMeasureAlgebra_compl (E : PremeasureCompletion hΩ m) :
    toMeasureAlgebra hΩ m hmσ Eᶜ = (toMeasureAlgebra hΩ m hmσ E)ᶜ := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  refine Completion.induction_on E
    (isClosed_eq ((continuous_toMeasureAlgebra hΩ m hmσ).comp continuous_compl)
      ((measureAlgebra_continuous_compl (AddContent.caratheodoryMeasure hΩ m hmσ)).comp
        (continuous_toMeasureAlgebra hΩ m hmσ)))
    fun A ↦ ?_
  have hAc : MeasurableSet (Aᶜ : PremeasureSet hΩ m).set :=
    AddContent.isCaratheodory_outerMeasure_of_mem hΩ m (Aᶜ : PremeasureSet hΩ m).mem
  have hA : MeasurableSet A.set := AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem
  rw [← coe_compl, toMeasureAlgebra_coe, toMeasureAlgebra_coe]
  change MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ)
      (Aᶜ : PremeasureSet hΩ m).set hAc =
    (MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ) A.set hA)ᶜ
  rw [← MeasureAlgebra.mk_compl, MeasureAlgebra.mk_eq_mk_iff, PremeasureSet.compl_set]; simp

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` commutes with binary join. -/
@[simp, grind =]
theorem toMeasureAlgebra_sup (E F : PremeasureCompletion hΩ m) :
    toMeasureAlgebra hΩ m hmσ (E ⊔ F) =
      toMeasureAlgebra hΩ m hmσ E ⊔ toMeasureAlgebra hΩ m hmσ F := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  refine Completion.induction_on₂ E F
    (isClosed_eq ((continuous_toMeasureAlgebra hΩ m hmσ).comp continuous_sup)
      ((measureAlgebra_continuous_sup (AddContent.caratheodoryMeasure hΩ m hmσ)).comp
        (((continuous_toMeasureAlgebra hΩ m hmσ).comp continuous_fst).prodMk
          ((continuous_toMeasureAlgebra hΩ m hmσ).comp continuous_snd))))
    fun A B ↦ ?_
  have hAB : MeasurableSet (A ⊔ B : PremeasureSet hΩ m).set :=
    AddContent.isCaratheodory_outerMeasure_of_mem hΩ m (A ⊔ B : PremeasureSet hΩ m).mem
  have hA : MeasurableSet A.set := AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem
  have hB : MeasurableSet B.set := AddContent.isCaratheodory_outerMeasure_of_mem hΩ m B.mem
  rw [← coe_sup, toMeasureAlgebra_coe, toMeasureAlgebra_coe, toMeasureAlgebra_coe]
  change MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ)
      (A ⊔ B : PremeasureSet hΩ m).set hAB =
    MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ) A.set hA ⊔
      MeasureAlgebra.mk (AddContent.caratheodoryMeasure hΩ m hmσ) B.set hB
  rw [← MeasureAlgebra.mk_union, MeasureAlgebra.mk_eq_mk_iff, PremeasureSet.sup_set]; simp

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` commutes with binary meet. -/
@[simp, grind =]
theorem toMeasureAlgebra_inf (E F : PremeasureCompletion hΩ m) :
    toMeasureAlgebra hΩ m hmσ (E ⊓ F) =
      toMeasureAlgebra hΩ m hmσ E ⊓ toMeasureAlgebra hΩ m hmσ F := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  have hEF : E ⊓ F = (Eᶜ ⊔ Fᶜ)ᶜ := by rw [compl_sup, compl_compl, compl_compl]
  rw [hEF, toMeasureAlgebra_compl, toMeasureAlgebra_sup, toMeasureAlgebra_compl,
    toMeasureAlgebra_compl, compl_sup, compl_compl, compl_compl]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` commutes with set
difference. -/
@[simp, grind =]
theorem toMeasureAlgebra_sdiff (E F : PremeasureCompletion hΩ m) :
    toMeasureAlgebra hΩ m hmσ (E \ F) =
      toMeasureAlgebra hΩ m hmσ E \ toMeasureAlgebra hΩ m hmσ F := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  rw [_root_.sdiff_eq, toMeasureAlgebra_inf, toMeasureAlgebra_compl, _root_.sdiff_eq]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` commutes with symmetric
difference. -/
@[simp, grind =]
theorem toMeasureAlgebra_symmDiff (E F : PremeasureCompletion hΩ m) :
    toMeasureAlgebra hΩ m hmσ (E ∆ F) =
      toMeasureAlgebra hΩ m hmσ E ∆ toMeasureAlgebra hΩ m hmσ F := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  rw [symmDiff_def, symmDiff_def, toMeasureAlgebra_sup,
    toMeasureAlgebra_sdiff, toMeasureAlgebra_sdiff]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` commutes with Heyting
implication. -/
@[simp, grind =]
theorem toMeasureAlgebra_himp (E F : PremeasureCompletion hΩ m) :
    toMeasureAlgebra hΩ m hmσ (E ⇨ F) =
      toMeasureAlgebra hΩ m hmσ E ⇨ toMeasureAlgebra hΩ m hmσ F := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  rw [_root_.himp_eq, _root_.himp_eq, toMeasureAlgebra_sup, toMeasureAlgebra_compl]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` preserves and reflects the
Boolean order. -/
@[simp, grind =]
theorem toMeasureAlgebra_le_iff (E F : PremeasureCompletion hΩ m) :
    toMeasureAlgebra hΩ m hmσ E ≤ toMeasureAlgebra hΩ m hmσ F ↔ E ≤ F := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  rw [← inf_eq_left, ← toMeasureAlgebra_inf, (injective_toMeasureAlgebra hΩ m hmσ).eq_iff,
    ← PremeasureCompletion.le_iff_inf_eq]

/-- `PaperLib.MeasureTheory.PremeasureCompletion.toMeasureAlgebra` preserves the valuation:
`(toMeasureAlgebra hΩ m hmσ E).measure = E.barMeasure`. -/
@[simp, grind =]
theorem measure_toMeasureAlgebra (E : PremeasureCompletion hΩ m) :
    (@MeasureAlgebra.measure X (AddContent.outerMeasure hΩ m).caratheodory
      (AddContent.caratheodoryMeasure hΩ m hmσ)
      (toMeasureAlgebra hΩ m hmσ E)) = E.barMeasure := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  change (toMeasureAlgebra hΩ m hmσ E).measure = E.barMeasure
  rw [← symmDiff_bot (toMeasureAlgebra hΩ m hmσ E), ← MeasureAlgebra.edist_eq,
    ← toMeasureAlgebra_bot hΩ m hmσ, edist_toMeasureAlgebra,
    edist_eq_barMeasure_symmDiff, symmDiff_bot]

/-- Canonical isometric equivalence $\overline{\Omega} \simeq_i \mathcal{M}(\hat{m})$ between
the premeasure metric completion and the Carathéodory measure algebra. -/
@[expose] noncomputable def isometryEquivMeasureAlgebra :
    @IsometryEquiv (PremeasureCompletion hΩ m)
      (@MeasureAlgebra X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ))
      _ (@MeasureAlgebra.instMetricSpace X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) _).toPseudoEMetricSpace where
  toEquiv := Equiv.ofBijective (toMeasureAlgebra hΩ m hmσ) (bijective_toMeasureAlgebra hΩ m hmσ)
  isometry_toFun := isometry_toMeasureAlgebra hΩ m hmσ

/-- Definitional unfolding of
`PaperLib.MeasureTheory.PremeasureCompletion.isometryEquivMeasureAlgebra`. -/
lemma isometryEquivMeasureAlgebra_def :
    (isometryEquivMeasureAlgebra hΩ m hmσ :
      PremeasureCompletion hΩ m →
        @MeasureAlgebra X (AddContent.outerMeasure hΩ m).caratheodory
          (AddContent.caratheodoryMeasure hΩ m hmσ)) =
      toMeasureAlgebra hΩ m hmσ := rfl

/-- Evaluating `isometryEquivMeasureAlgebra` returns `toMeasureAlgebra`. -/
@[simp, grind =]
lemma isometryEquivMeasureAlgebra_apply (E : PremeasureCompletion hΩ m) :
    isometryEquivMeasureAlgebra hΩ m hmσ E = toMeasureAlgebra hΩ m hmσ E := rfl

/-- The inverse of `isometryEquivMeasureAlgebra` sends the class of $A \in \Omega$ back to
`(A : PremeasureCompletion hΩ m)`. -/
@[simp, grind =]
lemma isometryEquivMeasureAlgebra_symm_apply_coe (A : PremeasureSet hΩ m) :
    (isometryEquivMeasureAlgebra hΩ m hmσ).symm
      (@MeasureAlgebra.mk X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ)
        A.set (AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem)) =
      (A : PremeasureCompletion hΩ m) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  rw [IsometryEquiv.symm_apply_eq, isometryEquivMeasureAlgebra_apply, toMeasureAlgebra_coe]

/-- Canonical Boolean order isomorphism $\overline{\Omega} \simeq_o \mathcal{M}(\hat{m})$
between the premeasure metric completion and the Carathéodory measure algebra. -/
@[expose] noncomputable def orderIsoMeasureAlgebra :
    PremeasureCompletion hΩ m ≃o
      @MeasureAlgebra X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) where
  toEquiv := Equiv.ofBijective (toMeasureAlgebra hΩ m hmσ) (bijective_toMeasureAlgebra hΩ m hmσ)
  map_rel_iff' := toMeasureAlgebra_le_iff hΩ m hmσ _ _

/-- Definitional unfolding of
`PaperLib.MeasureTheory.PremeasureCompletion.orderIsoMeasureAlgebra`. -/
lemma orderIsoMeasureAlgebra_def :
    (orderIsoMeasureAlgebra hΩ m hmσ :
      PremeasureCompletion hΩ m →
        @MeasureAlgebra X (AddContent.outerMeasure hΩ m).caratheodory
          (AddContent.caratheodoryMeasure hΩ m hmσ)) =
      toMeasureAlgebra hΩ m hmσ := rfl

/-- Evaluating `orderIsoMeasureAlgebra` returns `toMeasureAlgebra`. -/
@[simp, grind =]
lemma orderIsoMeasureAlgebra_apply (E : PremeasureCompletion hΩ m) :
    orderIsoMeasureAlgebra hΩ m hmσ E = toMeasureAlgebra hΩ m hmσ E := rfl

/-- The inverse of `orderIsoMeasureAlgebra` sends the class of $A \in \Omega$ back to
`(A : PremeasureCompletion hΩ m)`. -/
@[simp, grind =]
lemma orderIsoMeasureAlgebra_symm_apply_coe (A : PremeasureSet hΩ m) :
    (orderIsoMeasureAlgebra hΩ m hmσ).symm
      (@MeasureAlgebra.mk X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ)
        A.set (AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem)) =
      (A : PremeasureCompletion hΩ m) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  rw [OrderIso.symm_apply_eq, orderIsoMeasureAlgebra_apply, toMeasureAlgebra_coe]

end Isomorphism

/-! ### 2. Complete Boolean Algebra, Frame Distributivity, and Countable Additivity -/

section CompleteBooleanAlgebra

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
  [AddContent.IsFinite m] (hmσ : m.IsSigmaSubadditive)

/-- Complete Boolean algebra structure on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`
extending `PremeasureCompletion.instBooleanAlgebra` definitionally, pulled back from
`MeasureAlgebra.completeBooleanAlgebraOfSFinite` along `orderIsoMeasureAlgebra`. -/
@[expose, instance_reducible]
noncomputable def completeBooleanAlgebra :
    CompleteBooleanAlgebra (PremeasureCompletion hΩ m) where
  __ := instBooleanAlgebra
  sSup S :=
    let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
    let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
      (μ := AddContent.caratheodoryMeasure hΩ m hmσ)
    (orderIsoMeasureAlgebra hΩ m hmσ).symm (sSup (orderIsoMeasureAlgebra hΩ m hmσ '' S))
  isLUB_sSup S := by
    let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
    let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
      (μ := AddContent.caratheodoryMeasure hΩ m hmσ)
    exact isLUB_orderIso_symm_image (orderIsoMeasureAlgebra hΩ m hmσ) S
  sInf S :=
    let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
    let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
      (μ := AddContent.caratheodoryMeasure hΩ m hmσ)
    (orderIsoMeasureAlgebra hΩ m hmσ).symm (sInf (orderIsoMeasureAlgebra hΩ m hmσ '' S))
  isGLB_sInf S := by
    let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
    let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
      (μ := AddContent.caratheodoryMeasure hΩ m hmσ)
    exact isGLB_orderIso_symm_image (orderIsoMeasureAlgebra hΩ m hmσ) S

/-- `orderIsoMeasureAlgebra` preserves arbitrary suprema `sSup`. -/
theorem orderIsoMeasureAlgebra_map_sSup (S : Set (PremeasureCompletion hΩ m)) :
    orderIsoMeasureAlgebra hΩ m hmσ (@sSup _ (completeBooleanAlgebra hΩ m hmσ).toSupSet S) =
      @sSup _ (@MeasureAlgebra.completeBooleanAlgebraOfSFinite X
        (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) _).toSupSet
        (orderIsoMeasureAlgebra hΩ m hmσ '' S) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  let _ := completeBooleanAlgebra hΩ m hmσ
  let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
    (μ := AddContent.caratheodoryMeasure hΩ m hmσ)
  exact map_sSup (orderIsoMeasureAlgebra hΩ m hmσ) S

/-- `orderIsoMeasureAlgebra` preserves arbitrary infima `sInf`. -/
theorem orderIsoMeasureAlgebra_map_sInf (S : Set (PremeasureCompletion hΩ m)) :
    orderIsoMeasureAlgebra hΩ m hmσ (@sInf _ (completeBooleanAlgebra hΩ m hmσ).toInfSet S) =
      @sInf _ (@MeasureAlgebra.completeBooleanAlgebraOfSFinite X
        (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) _).toInfSet
        (orderIsoMeasureAlgebra hΩ m hmσ '' S) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  let _ := completeBooleanAlgebra hΩ m hmσ
  let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
    (μ := AddContent.caratheodoryMeasure hΩ m hmσ)
  exact map_sInf (orderIsoMeasureAlgebra hΩ m hmσ) S

/-- `orderIsoMeasureAlgebra` preserves arbitrary indexed suprema `⨆`. -/
theorem orderIsoMeasureAlgebra_map_iSup {ι : Sort*} (E : ι → PremeasureCompletion hΩ m) :
    orderIsoMeasureAlgebra hΩ m hmσ (@iSup _ _ (completeBooleanAlgebra hΩ m hmσ).toSupSet E) =
      @iSup _ _ (@MeasureAlgebra.completeBooleanAlgebraOfSFinite X
        (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) _).toSupSet
        (fun i ↦ orderIsoMeasureAlgebra hΩ m hmσ (E i)) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  let _ := completeBooleanAlgebra hΩ m hmσ
  let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
    (μ := AddContent.caratheodoryMeasure hΩ m hmσ)
  exact map_iSup (orderIsoMeasureAlgebra hΩ m hmσ) E

/-- `orderIsoMeasureAlgebra` preserves arbitrary indexed infima `⨅`. -/
theorem orderIsoMeasureAlgebra_map_iInf {ι : Sort*} (E : ι → PremeasureCompletion hΩ m) :
    orderIsoMeasureAlgebra hΩ m hmσ (@iInf _ _ (completeBooleanAlgebra hΩ m hmσ).toInfSet E) =
      @iInf _ _ (@MeasureAlgebra.completeBooleanAlgebraOfSFinite X
        (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) _).toInfSet
        (fun i ↦ orderIsoMeasureAlgebra hΩ m hmσ (E i)) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  let _ := completeBooleanAlgebra hΩ m hmσ
  let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
    (μ := AddContent.caratheodoryMeasure hΩ m hmσ)
  exact map_iInf (orderIsoMeasureAlgebra hΩ m hmσ) E

/-- Countable additivity of $\bar{m}$ on `PaperLib.MeasureTheory.PremeasureCompletion hΩ m`: for
any countable pairwise disjoint family $(E_i)$, $\bar{m}\bigl(\bigsqcup_i E_i\bigr) =
\sum_i \bar{m}(E_i)$. -/
theorem barMeasure_iSup_of_pairwise_disjoint {ι : Type*} [Countable ι]
    (E : ι → PremeasureCompletion hΩ m) (hd : Pairwise (Disjoint on E)) :
    (@iSup _ _ (completeBooleanAlgebra hΩ m hmσ).toSupSet E).barMeasure =
      ∑' i, (E i).barMeasure := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  let _ := completeBooleanAlgebra hΩ m hmσ
  let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
    (μ := AddContent.caratheodoryMeasure hΩ m hmσ)
  let e := orderIsoMeasureAlgebra hΩ m hmσ
  have hiSup_eq : (⨆ i, e (E i)) = MeasureAlgebra.cSup (fun i ↦ e (E i)) :=
    (isLUB_sSup (Set.range fun i ↦ e (E i))).unique
      (MeasureAlgebra.isLUB_range_cSup (fun i ↦ e (E i)))
  have hdisj : Pairwise (Disjoint on fun i ↦ e (E i)) := fun i j hij ↦ by
    have hij' : Disjoint (E i) (E j) := hd hij
    change Disjoint (e (E i)) (e (E j))
    rw [disjoint_iff] at hij' ⊢
    calc
      e (E i) ⊓ e (E j) = e (E i ⊓ E j) := (map_inf e (E i) (E j)).symm
      _ = e ⊥ := by rw [hij']
      _ = ⊥ := map_bot e
  calc
    (⨆ i, E i).barMeasure = (toMeasureAlgebra hΩ m hmσ (⨆ i, E i)).measure :=
      (measure_toMeasureAlgebra hΩ m hmσ _).symm
    _ = (e (⨆ i, E i)).measure := rfl
    _ = (⨆ i, e (E i)).measure := by rw [OrderIso.map_iSup]
    _ = (MeasureAlgebra.cSup (fun i ↦ e (E i))).measure := by rw [hiSup_eq]
    _ = ∑' i, (e (E i)).measure := MeasureAlgebra.measure_cSup_of_pairwise_disjoint hdisj
    _ = ∑' i, (E i).barMeasure := tsum_congr fun i ↦ measure_toMeasureAlgebra hΩ m hmσ (E i)

/-- Complete Heyting algebra (`Order.Frame`) distributivity on
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m` for arbitrary (in particular countable) index
types. -/
theorem inf_iSup_eq_iSup_inf {ι : Sort*} (F : PremeasureCompletion hΩ m)
    (E : ι → PremeasureCompletion hΩ m) :
    F ⊓ (@iSup _ _ (completeBooleanAlgebra hΩ m hmσ).toSupSet E) =
      @iSup _ _ (completeBooleanAlgebra hΩ m hmσ).toSupSet (fun i ↦ F ⊓ E i) := by
  let _ := completeBooleanAlgebra hΩ m hmσ; exact _root_.inf_iSup_eq F E

/-- Coframe distributivity of binary join over arbitrary infima on
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem sup_iInf_eq_iInf_sup {ι : Sort*} (F : PremeasureCompletion hΩ m)
    (E : ι → PremeasureCompletion hΩ m) :
    F ⊔ (@iInf _ _ (completeBooleanAlgebra hΩ m hmσ).toInfSet E) =
      @iInf _ _ (completeBooleanAlgebra hΩ m hmσ).toInfSet (fun i ↦ F ⊔ E i) := by
  let _ := completeBooleanAlgebra hΩ m hmσ; exact _root_.sup_iInf_eq F E

end CompleteBooleanAlgebra

end PremeasureCompletion

/-! ### 3. Cauchy-Approximation Quotient $\widetilde{\mathbf{S}}/{\sim}$ and Isomorphisms -/

namespace AddContent

section CauchyClosureQuotient

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [IsFinite m]

/-- Outer-measure null symmetric-difference congruence
$S_1 \sim S_2 \iff m^*(S_1 \triangle S_2) = 0$ on
`PaperLib.MeasureTheory.AddContent.cauchyClosure hΩ m`. -/
@[expose] def aeSetoid : Setoid {S : Set X // S ∈ cauchyClosure hΩ m} where
  r S₁ S₂ := outerMeasure hΩ m (S₁.val ∆ S₂.val) = 0
  iseqv :=
    { refl := fun _ ↦ by simp
      symm := fun h ↦ by rwa [symmDiff_comm]
      trans := fun {S₁ S₂ S₃} h₁₂ h₂₃ ↦
        measure_mono_null (symmDiff_triangle S₁.val S₂.val S₃.val) (measure_union_null h₁₂ h₂₃) }

/-- Equivalence characterization for `PaperLib.MeasureTheory.AddContent.aeSetoid`. -/
@[simp, grind =]
theorem aeSetoid_rel_iff {S₁ S₂ : {S : Set X // S ∈ cauchyClosure hΩ m}} :
    aeSetoid hΩ m S₁ S₂ ↔ outerMeasure hΩ m (S₁.val ∆ S₂.val) = 0 := Iff.rfl

/-- Quotient $\widetilde{\mathbf{S}}/{\sim}$ of the Cauchy-approximation closure modulo
$m^*$-null symmetric difference. -/
abbrev CauchyClosureQuotient : Type _ := Quotient (aeSetoid hΩ m)

namespace CauchyClosureQuotient

private lemma outerMeasure_sdiff_congr {S₁ S₂ S₁' S₂' : {S : Set X // S ∈ cauchyClosure hΩ m}}
    (h₁ : aeSetoid hΩ m S₁ S₁') (h₂ : aeSetoid hΩ m S₂ S₂') :
    (outerMeasure hΩ m (S₁.val \ S₂.val) = 0) = (outerMeasure hΩ m (S₁'.val \ S₂'.val) = 0) := by
  have hle (A₁ A₂ B₁ B₂ : Set X) (hA : outerMeasure hΩ m (A₁ ∆ B₁) = 0)
      (hB : outerMeasure hΩ m (A₂ ∆ B₂) = 0) (h0 : outerMeasure hΩ m (B₁ \ B₂) = 0) :
      outerMeasure hΩ m (A₁ \ A₂) = 0 := by
    have hsub : A₁ \ A₂ ⊆ (B₁ \ B₂) ∪ ((A₁ ∆ B₁) ∪ (A₂ ∆ B₂)) := fun x ⟨hx1, hx2⟩ ↦ by
      by_cases hxB1 : x ∈ B₁
      · by_cases hxB2 : x ∈ B₂
        · exact Or.inr (Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hxB2, hx2⟩)))
        · exact Or.inl ⟨hxB1, hxB2⟩
      · exact Or.inr (Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨hx1, hxB1⟩)))
    exact measure_mono_null hsub (measure_union_null h0 (measure_union_null hA hB))
  rw [aeSetoid_rel_iff] at h₁ h₂
  refine propext ⟨fun h ↦ hle S₁'.val S₂'.val S₁.val S₂.val (by rwa [symmDiff_comm])
    (by rwa [symmDiff_comm]) h, fun h ↦ hle S₁.val S₂.val S₁'.val S₂'.val h₁ h₂ h⟩

private lemma outerMeasure_symmDiff_congr {S₁ S₂ S₁' S₂' : {S : Set X // S ∈ cauchyClosure hΩ m}}
    (h₁ : aeSetoid hΩ m S₁ S₁') (h₂ : aeSetoid hΩ m S₂ S₂') :
    outerMeasure hΩ m (S₁.val ∆ S₂.val) = outerMeasure hΩ m (S₁'.val ∆ S₂'.val) := by
  have hle (A₁ A₂ B₁ B₂ : Set X) (hA : outerMeasure hΩ m (A₁ ∆ B₁) = 0)
      (hB : outerMeasure hΩ m (A₂ ∆ B₂) = 0) :
      outerMeasure hΩ m (A₁ ∆ A₂) ≤ outerMeasure hΩ m (B₁ ∆ B₂) := by
    have hsub : A₁ ∆ A₂ ⊆ (A₁ ∆ B₁) ∪ ((B₁ ∆ B₂) ∪ (B₂ ∆ A₂)) := fun x hx ↦
      (symmDiff_triangle A₁ B₁ A₂ hx).elim Or.inl fun h ↦ Or.inr (symmDiff_triangle B₁ B₂ A₂ h)
    have h1 := ((outerMeasure hΩ m).mono hsub).trans
      (measure_union_le (μ := outerMeasure hΩ m) _ _)
    have h2 := measure_union_le (μ := outerMeasure hΩ m) (B₁ ∆ B₂) (B₂ ∆ A₂)
    calc
      outerMeasure hΩ m (A₁ ∆ A₂) ≤ outerMeasure hΩ m (A₁ ∆ B₁) +
          (outerMeasure hΩ m (B₁ ∆ B₂) + outerMeasure hΩ m (B₂ ∆ A₂)) :=
        h1.trans (add_le_add le_rfl h2)
      _ = outerMeasure hΩ m (B₁ ∆ B₂) := by rw [hA, symmDiff_comm B₂ A₂, hB, zero_add, add_zero]
  rw [aeSetoid_rel_iff] at h₁ h₂
  exact le_antisymm (hle S₁.val S₂.val S₁'.val S₂'.val h₁ h₂)
    (hle S₁'.val S₂'.val S₁.val S₂.val (by rwa [symmDiff_comm]) (by rwa [symmDiff_comm]))

/-- Boolean algebra structure on `PaperLib.MeasureTheory.AddContent.CauchyClosureQuotient hΩ m`
ordered by $[S_1] \le [S_2] \iff m^*(S_1 \setminus S_2) = 0$. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (CauchyClosureQuotient hΩ m) where
  sup := Quotient.map₂
    (fun S₁ S₂ ↦ ⟨S₁.val ∪ S₂.val,
        (isSetAlgebra_cauchyClosure hΩ m).union_mem S₁.property S₂.property⟩)
    (fun _ _ h₁ _ _ h₂ ↦
      measure_mono_null Set.union_symmDiff_union_subset (measure_union_null h₁ h₂))
  inf := Quotient.map₂
    (fun S₁ S₂ ↦ ⟨S₁.val ∩ S₂.val,
        (isSetAlgebra_cauchyClosure hΩ m).inter_mem S₁.property S₂.property⟩)
    (fun S₁ S₁' h₁ S₂ S₂' h₂ ↦ measure_mono_null (fun _ hx ↦ by
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢; tauto)
      (measure_union_null h₁ h₂))
  compl := Quotient.map (fun S ↦ ⟨S.valᶜ, (isSetAlgebra_cauchyClosure hΩ m).compl_mem S.property⟩)
    (fun S₁ S₁' h ↦ by
      change outerMeasure hΩ m (S₁.valᶜ ∆ S₁'.valᶜ) = 0
      rwa [_root_.compl_symmDiff_compl])
  sdiff := Quotient.map₂
    (fun S₁ S₂ ↦ ⟨S₁.val \ S₂.val,
        (isSetAlgebra_cauchyClosure hΩ m).sdiff_mem S₁.property S₂.property⟩)
    (fun S₁ S₁' h₁ S₂ S₂' h₂ ↦ measure_mono_null (fun _ hx ↦ by
      simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_union] at hx ⊢; tauto)
      (measure_union_null h₁ h₂))
  himp := Quotient.map₂
    (fun S₁ S₂ ↦ ⟨S₂.val ∪ S₁.valᶜ,
      (isSetAlgebra_cauchyClosure hΩ m).union_mem S₂.property
        ((isSetAlgebra_cauchyClosure hΩ m).compl_mem S₁.property)⟩)
    (fun S₁ S₁' h₁ S₂ S₂' h₂ ↦ measure_mono_null (fun _ hx ↦ by
      simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_compl_iff] at hx ⊢; tauto)
      (measure_union_null h₂ h₁))
  top := Quotient.mk (aeSetoid hΩ m) ⟨univ, (isSetAlgebra_cauchyClosure hΩ m).univ_mem⟩
  bot := Quotient.mk (aeSetoid hΩ m) ⟨∅, (isSetAlgebra_cauchyClosure hΩ m).empty_mem⟩
  le := Quotient.lift₂ (fun S₁ S₂ ↦ outerMeasure hΩ m (S₁.val \ S₂.val) = 0)
    (by exact fun _ _ _ _ h₁ h₂ ↦ outerMeasure_sdiff_congr hΩ m h₁ h₂)
  le_refl := Quotient.ind fun S ↦ by change outerMeasure hΩ m (S.val \ S.val) = 0; simp
  le_trans q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    exact fun h₁₂ h₂₃ ↦ measure_mono_null (sdiff_triangle _ _ _) (measure_union_null h₁₂ h₂₃)
  le_antisymm := Quotient.ind₂ fun _ _ h₁₂ h₂₁ ↦ Quotient.sound (measure_union_null h₁₂ h₂₁)
  le_sup_left := Quotient.ind₂ fun S₁ S₂ ↦ by
    change outerMeasure hΩ m (S₁.val \ (S₁.val ∪ S₂.val)) = 0
    rw [sdiff_eq_empty.mpr subset_union_left, measure_empty]
  le_sup_right := Quotient.ind₂ fun S₁ S₂ ↦ by
    change outerMeasure hΩ m (S₂.val \ (S₁.val ∪ S₂.val)) = 0
    rw [sdiff_eq_empty.mpr subset_union_right, measure_empty]
  sup_le q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    intro h₁₃ h₂₃; change outerMeasure hΩ m ((_ ∪ _) \ _) = 0; rw [union_sdiff_distrib]
    exact measure_union_null h₁₃ h₂₃
  inf_le_left := Quotient.ind₂ fun S₁ S₂ ↦ by
    change outerMeasure hΩ m ((S₁.val ∩ S₂.val) \ S₁.val) = 0
    rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]
  inf_le_right := Quotient.ind₂ fun S₁ S₂ ↦ by
    change outerMeasure hΩ m ((S₁.val ∩ S₂.val) \ S₂.val) = 0
    rw [sdiff_eq_empty.mpr inter_subset_right, measure_empty]
  le_inf q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    intro h₁₂ h₁₃; change outerMeasure hΩ m (_ \ (_ ∩ _)) = 0; rw [sdiff_inter]
    exact measure_union_null h₁₂ h₁₃
  le_sup_inf q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    change outerMeasure hΩ m (((_ ∪ _) ∩ (_ ∪ _)) \ (_ ∪ (_ ∩ _))) = 0
    rw [← union_inter_distrib_left, Set.sdiff_self, measure_empty]
  inf_compl_le_bot := Quotient.ind fun S ↦ by
    change outerMeasure hΩ m ((S.val ∩ S.valᶜ) \ ∅) = 0; simp
  top_le_sup_compl := Quotient.ind fun S ↦ by
    change outerMeasure hΩ m (univ \ (S.val ∪ S.valᶜ)) = 0; simp
  le_top := Quotient.ind fun S ↦ by change outerMeasure hΩ m (S.val \ univ) = 0; simp
  bot_le := Quotient.ind fun S ↦ by change outerMeasure hΩ m (∅ \ S.val) = 0; simp
  sdiff_eq := Quotient.ind₂ fun S₁ S₂ ↦
    congrArg (Quotient.mk (aeSetoid hΩ m)) (Subtype.ext (Set.sdiff_eq (s := S₁.val) (t := S₂.val)))
  himp_eq := Quotient.ind₂ fun _ _ ↦ rfl

/-- `CauchyClosureQuotient hΩ m` is inhabited by $\bot = [\emptyset]$. -/
noncomputable instance instInhabited : Inhabited (CauchyClosureQuotient hΩ m) := ⟨⊥⟩

/-- Equivalence class $[S] \in \widetilde{\mathbf{S}}/{\sim}$ of a set in `cauchyClosure hΩ m`. -/
@[expose] noncomputable def mk (S : Set X) (hS : S ∈ cauchyClosure hΩ m) :
    CauchyClosureQuotient hΩ m :=
  Quotient.mk (aeSetoid hΩ m) ⟨S, hS⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.AddContent.CauchyClosureQuotient.mk`. -/
lemma mk_def (S : Set X) (hS : S ∈ cauchyClosure hΩ m) :
    mk hΩ m S hS = Quotient.mk (aeSetoid hΩ m) ⟨S, hS⟩ := rfl

/-- Induction principle for `CauchyClosureQuotient hΩ m` along `mk`. -/
@[elab_as_elim]
theorem ind {motive : CauchyClosureQuotient hΩ m → Prop}
    (h : ∀ (S : Set X) (hS : S ∈ cauchyClosure hΩ m), motive (mk hΩ m S hS))
    (q : CauchyClosureQuotient hΩ m) : motive q :=
  Quotient.ind (fun S ↦ h S.val S.property) q

/-- The class of $\emptyset$ in `CauchyClosureQuotient hΩ m` is $\bot$. -/
@[simp, grind =]
theorem mk_empty : mk hΩ m ∅ (isSetAlgebra_cauchyClosure hΩ m).empty_mem = ⊥ := rfl

/-- The class of `Set.univ` in `CauchyClosureQuotient hΩ m` is $\top$. -/
@[simp, grind =]
theorem mk_univ : mk hΩ m univ (isSetAlgebra_cauchyClosure hΩ m).univ_mem = ⊤ := rfl

/-- `CauchyClosureQuotient.mk` maps complements to Boolean complements. -/
@[simp, grind =]
theorem mk_compl {S : Set X} (hS : S ∈ cauchyClosure hΩ m) :
    mk hΩ m Sᶜ ((isSetAlgebra_cauchyClosure hΩ m).compl_mem hS) = (mk hΩ m S hS)ᶜ := rfl

/-- `CauchyClosureQuotient.mk` maps unions to Boolean joins. -/
@[simp, grind =]
theorem mk_union {S₁ S₂ : Set X} (h₁ : S₁ ∈ cauchyClosure hΩ m)
    (h₂ : S₂ ∈ cauchyClosure hΩ m) :
    mk hΩ m (S₁ ∪ S₂) ((isSetAlgebra_cauchyClosure hΩ m).union_mem h₁ h₂) =
      mk hΩ m S₁ h₁ ⊔ mk hΩ m S₂ h₂ := rfl

/-- `CauchyClosureQuotient.mk` maps intersections to Boolean meets. -/
@[simp, grind =]
theorem mk_inter {S₁ S₂ : Set X} (h₁ : S₁ ∈ cauchyClosure hΩ m)
    (h₂ : S₂ ∈ cauchyClosure hΩ m) :
    mk hΩ m (S₁ ∩ S₂) ((isSetAlgebra_cauchyClosure hΩ m).inter_mem h₁ h₂) =
      mk hΩ m S₁ h₁ ⊓ mk hΩ m S₂ h₂ := rfl

/-- `CauchyClosureQuotient.mk` maps set differences to Boolean differences. -/
@[simp, grind =]
theorem mk_sdiff {S₁ S₂ : Set X} (h₁ : S₁ ∈ cauchyClosure hΩ m)
    (h₂ : S₂ ∈ cauchyClosure hΩ m) :
    mk hΩ m (S₁ \ S₂) ((isSetAlgebra_cauchyClosure hΩ m).sdiff_mem h₁ h₂) =
      mk hΩ m S₁ h₁ \ mk hΩ m S₂ h₂ := rfl

/-- `CauchyClosureQuotient.mk` maps symmetric differences to Boolean symmetric differences. -/
@[simp, grind =]
theorem mk_symmDiff {S₁ S₂ : Set X} (h₁ : S₁ ∈ cauchyClosure hΩ m)
    (h₂ : S₂ ∈ cauchyClosure hΩ m) :
    mk hΩ m (S₁ ∆ S₂)
        ((isSetAlgebra_cauchyClosure hΩ m).union_mem
          ((isSetAlgebra_cauchyClosure hΩ m).sdiff_mem h₁ h₂)
          ((isSetAlgebra_cauchyClosure hΩ m).sdiff_mem h₂ h₁)) =
      mk hΩ m S₁ h₁ ∆ mk hΩ m S₂ h₂ := by
  change mk hΩ m ((S₁ \ S₂) ∪ (S₂ \ S₁)) _ =
    (mk hΩ m S₁ h₁ \ mk hΩ m S₂ h₂) ⊔ (mk hΩ m S₂ h₂ \ mk hΩ m S₁ h₁)
  rw [← mk_sdiff, ← mk_sdiff, ← mk_union]

/-- Two sets in `cauchyClosure hΩ m` represent the same quotient class iff their symmetric
difference has outer measure zero. -/
@[simp, grind =]
theorem mk_eq_mk_iff {S₁ S₂ : Set X} {h₁ : S₁ ∈ cauchyClosure hΩ m}
    {h₂ : S₂ ∈ cauchyClosure hΩ m} :
    mk hΩ m S₁ h₁ = mk hΩ m S₂ h₂ ↔ outerMeasure hΩ m (S₁ ∆ S₂) = 0 := Quotient.eq

/-- Order characterization on `CauchyClosureQuotient hΩ m`: $[S_1] \le [S_2]$ iff
$m^*(S_1 \setminus S_2) = 0$. -/
@[simp, grind =]
theorem mk_le_mk_iff {S₁ S₂ : Set X} {h₁ : S₁ ∈ cauchyClosure hΩ m}
    {h₂ : S₂ ∈ cauchyClosure hΩ m} :
    mk hΩ m S₁ h₁ ≤ mk hΩ m S₂ h₂ ↔ outerMeasure hΩ m (S₁ \ S₂) = 0 := Iff.rfl

/-- Extended Fréchet–Nikodym metric $\bar{d}^*([S_1], [S_2]) = m^*(S_1 \triangle S_2)$ on
`CauchyClosureQuotient hΩ m`. -/
noncomputable instance instEMetricSpace : EMetricSpace (CauchyClosureQuotient hΩ m) where
  edist := Quotient.lift₂ (fun S₁ S₂ ↦ outerMeasure hΩ m (S₁.val ∆ S₂.val))
    (by exact fun _ _ _ _ h₁ h₂ ↦ outerMeasure_symmDiff_congr hΩ m h₁ h₂)
  edist_self := Quotient.ind fun S ↦ by change outerMeasure hΩ m (S.val ∆ S.val) = 0; simp
  edist_comm := Quotient.ind₂ fun S₁ S₂ ↦ by
    change outerMeasure hΩ m (S₁.val ∆ S₂.val) =
        outerMeasure hΩ m (S₂.val ∆ S₁.val); rw [symmDiff_comm]
  edist_triangle q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind with | _ S₁ =>
    induction q₂ using Quotient.ind with | _ S₂ =>
    induction q₃ using Quotient.ind with | _ S₃ =>
    change outerMeasure hΩ m (S₁.val ∆ S₃.val) ≤
      outerMeasure hΩ m (S₁.val ∆ S₂.val) + outerMeasure hΩ m (S₂.val ∆ S₃.val)
    exact ((outerMeasure hΩ m).mono (symmDiff_triangle S₁.val S₂.val S₃.val)).trans
      (measure_union_le (μ := outerMeasure hΩ m) _ _)
  eq_of_edist_eq_zero {q₁ q₂} := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind; exact fun h ↦ Quotient.sound h

/-- Extended distance between classes $[S_1], [S_2] \in \widetilde{\mathbf{S}}/{\sim}$ equals
$m^*(S_1 \triangle S_2)$. -/
@[simp, grind =]
theorem edist_mk_mk {S₁ S₂ : Set X} (h₁ : S₁ ∈ cauchyClosure hΩ m)
    (h₂ : S₂ ∈ cauchyClosure hΩ m) :
    edist (mk hΩ m S₁ h₁) (mk hΩ m S₂ h₂) = outerMeasure hΩ m (S₁ ∆ S₂) := rfl

/-- Fréchet–Nikodym metric $d([S_1], [S_2]) = m^*(S_1 \triangle S_2).\mathrm{toReal}$ on
`CauchyClosureQuotient hΩ m`. -/
noncomputable instance instMetricSpace : MetricSpace (CauchyClosureQuotient hΩ m) :=
  EMetricSpace.toMetricSpace
    (by exact Quotient.ind₂ fun S₁ S₂ ↦ outerMeasure_ne_top hΩ m (S₁.val ∆ S₂.val))

/-- Distance between classes $[S_1], [S_2] \in \widetilde{\mathbf{S}}/{\sim}$ equals
$m^*(S_1 \triangle S_2).\mathrm{toReal}$. -/
@[simp, grind =]
theorem dist_mk_mk {S₁ S₂ : Set X} (h₁ : S₁ ∈ cauchyClosure hΩ m)
    (h₂ : S₂ ∈ cauchyClosure hΩ m) :
    dist (mk hΩ m S₁ h₁) (mk hΩ m S₂ h₂) = (outerMeasure hΩ m (S₁ ∆ S₂)).toReal := rfl

end CauchyClosureQuotient

end CauchyClosureQuotient

section QuotientIsomorphism

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [IsFinite m]
  (hmσ : m.IsSigmaSubadditive)

/-- Canonical Boolean order isomorphism between the Cauchy-approximation quotient
$\widetilde{\mathbf{S}}/{\sim}$ and `MeasureAlgebra (caratheodoryMeasure hΩ m hmσ)`. -/
@[expose] noncomputable def cauchyClosureQuotientOrderIsoMeasureAlgebra :
    CauchyClosureQuotient hΩ m ≃o
      @MeasureAlgebra X (outerMeasure hΩ m).caratheodory (caratheodoryMeasure hΩ m hmσ) where
  toFun := @Quotient.map _ _ (aeSetoid hΩ m)
    (@MeasureAlgebra.setoid X (outerMeasure hΩ m).caratheodory (caratheodoryMeasure hΩ m hmσ))
    (fun S ↦ ⟨S.val, (measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mpr S.property⟩)
    (fun S₁ S₂ h ↦ by
      change (caratheodoryMeasure hΩ m hmσ) (S₁.val ∆ S₂.val) = 0
      rwa [caratheodoryMeasure_apply_eq_outerMeasure])
  invFun := @Quotient.map _ _
    (@MeasureAlgebra.setoid X (outerMeasure hΩ m).caratheodory (caratheodoryMeasure hΩ m hmσ))
    (aeSetoid hΩ m)
    (fun S ↦ ⟨S.val, (measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mp S.property⟩)
    (fun S₁ S₂ h ↦ by
      change outerMeasure hΩ m (S₁.val ∆ S₂.val) = 0
      rwa [← caratheodoryMeasure_apply_eq_outerMeasure hΩ m hmσ])
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv := Quotient.ind fun _ ↦ rfl
  map_rel_iff' {q₁ q₂} := by
    let _ : MeasurableSpace X := (outerMeasure hΩ m).caratheodory
    induction q₁ using CauchyClosureQuotient.ind with | _ S₁ h₁ =>
    induction q₂ using CauchyClosureQuotient.ind with | _ S₂ h₂ =>
    change MeasureAlgebra.mk (caratheodoryMeasure hΩ m hmσ) S₁ _ ≤
        MeasureAlgebra.mk (caratheodoryMeasure hΩ m hmσ) S₂ _ ↔
      CauchyClosureQuotient.mk hΩ m S₁ h₁ ≤ CauchyClosureQuotient.mk hΩ m S₂ h₂
    rw [MeasureAlgebra.mk_le_mk_iff, CauchyClosureQuotient.mk_le_mk_iff,
      caratheodoryMeasure_apply_eq_outerMeasure]

/-- Definitional unfolding of
`PaperLib.MeasureTheory.AddContent.cauchyClosureQuotientOrderIsoMeasureAlgebra`. -/
lemma cauchyClosureQuotientOrderIsoMeasureAlgebra_def :
    (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ :
      CauchyClosureQuotient hΩ m →
        @MeasureAlgebra X (outerMeasure hΩ m).caratheodory (caratheodoryMeasure hΩ m hmσ)) =
      @Quotient.map _ _ (aeSetoid hΩ m)
        (@MeasureAlgebra.setoid X (outerMeasure hΩ m).caratheodory
          (caratheodoryMeasure hΩ m hmσ))
        (fun S ↦ ⟨S.val, (measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mpr
            S.property⟩)
        (fun S₁ S₂ h ↦ by
          change (caratheodoryMeasure hΩ m hmσ) (S₁.val ∆ S₂.val) = 0
          rwa [caratheodoryMeasure_apply_eq_outerMeasure]) := rfl

/-- Evaluating `cauchyClosureQuotientOrderIsoMeasureAlgebra` on `[S]` yields `MeasureAlgebra.mk`
of `S`. -/
@[simp, grind =]
theorem cauchyClosureQuotientOrderIsoMeasureAlgebra_apply_mk {S : Set X}
    (hS : S ∈ cauchyClosure hΩ m) :
    cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ (CauchyClosureQuotient.mk hΩ m S hS) =
      @MeasureAlgebra.mk X (outerMeasure hΩ m).caratheodory (caratheodoryMeasure hΩ m hmσ) S
        ((measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mpr hS) := rfl

/-- Evaluating the inverse of `cauchyClosureQuotientOrderIsoMeasureAlgebra` on `[S]` yields
`CauchyClosureQuotient.mk` of `S`. -/
@[simp, grind =]
theorem cauchyClosureQuotientOrderIsoMeasureAlgebra_symm_apply_mk {S : Set X}
    (hS : MeasurableSet[(outerMeasure hΩ m).caratheodory] S) :
    (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ).symm
        (@MeasureAlgebra.mk X (outerMeasure hΩ m).caratheodory
          (caratheodoryMeasure hΩ m hmσ) S hS) =
      CauchyClosureQuotient.mk hΩ m S
        ((measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mp hS) := rfl

/-- Canonical isometric equivalence between the Cauchy-approximation quotient
$\widetilde{\mathbf{S}}/{\sim}$ and `MeasureAlgebra (caratheodoryMeasure hΩ m hmσ)`. -/
@[expose] noncomputable def cauchyClosureQuotientIsometryEquivMeasureAlgebra :
    @IsometryEquiv (CauchyClosureQuotient hΩ m)
      (@MeasureAlgebra X (outerMeasure hΩ m).caratheodory (caratheodoryMeasure hΩ m hmσ))
      _ (@MeasureAlgebra.instMetricSpace X (outerMeasure hΩ m).caratheodory
        (caratheodoryMeasure hΩ m hmσ) _).toPseudoEMetricSpace where
  toEquiv := (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ).toEquiv
  isometry_toFun := by
    let _ : MeasurableSpace X := (outerMeasure hΩ m).caratheodory
    refine Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
    induction q₁ using CauchyClosureQuotient.ind with | _ S₁ h₁ =>
    induction q₂ using CauchyClosureQuotient.ind with | _ S₂ h₂ =>
    change dist (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ
          (CauchyClosureQuotient.mk hΩ m S₁ h₁))
        (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ
          (CauchyClosureQuotient.mk hΩ m S₂ h₂)) =
      dist (CauchyClosureQuotient.mk hΩ m S₁ h₁) (CauchyClosureQuotient.mk hΩ m S₂ h₂)
    rw [cauchyClosureQuotientOrderIsoMeasureAlgebra_apply_mk,
      cauchyClosureQuotientOrderIsoMeasureAlgebra_apply_mk,
      MeasureAlgebra.dist_mk_mk, CauchyClosureQuotient.dist_mk_mk,
      measureReal_def, caratheodoryMeasure_apply_eq_outerMeasure]

/-- Definitional unfolding of
`PaperLib.MeasureTheory.AddContent.cauchyClosureQuotientIsometryEquivMeasureAlgebra`. -/
lemma cauchyClosureQuotientIsometryEquivMeasureAlgebra_def :
    (cauchyClosureQuotientIsometryEquivMeasureAlgebra hΩ m hmσ :
      CauchyClosureQuotient hΩ m →
        @MeasureAlgebra X (outerMeasure hΩ m).caratheodory (caratheodoryMeasure hΩ m hmσ)) =
      cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ := rfl

/-- Evaluating `cauchyClosureQuotientIsometryEquivMeasureAlgebra` on `[S]` yields
`MeasureAlgebra.mk` of `S`. -/
@[simp, grind =]
theorem cauchyClosureQuotientIsometryEquivMeasureAlgebra_apply_mk {S : Set X}
    (hS : S ∈ cauchyClosure hΩ m) :
    cauchyClosureQuotientIsometryEquivMeasureAlgebra hΩ m hmσ (CauchyClosureQuotient.mk hΩ m S hS) =
      @MeasureAlgebra.mk X (outerMeasure hΩ m).caratheodory (caratheodoryMeasure hΩ m hmσ) S
        ((measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mpr hS) := rfl

/-- Evaluating the inverse of `cauchyClosureQuotientIsometryEquivMeasureAlgebra` on `[S]` yields
`CauchyClosureQuotient.mk` of `S`. -/
@[simp, grind =]
theorem cauchyClosureQuotientIsometryEquivMeasureAlgebra_symm_apply_mk {S : Set X}
    (hS : MeasurableSet[(outerMeasure hΩ m).caratheodory] S) :
    (cauchyClosureQuotientIsometryEquivMeasureAlgebra hΩ m hmσ).symm
        (@MeasureAlgebra.mk X (outerMeasure hΩ m).caratheodory
          (caratheodoryMeasure hΩ m hmσ) S hS) =
      CauchyClosureQuotient.mk hΩ m S
        ((measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mp hS) := rfl

/-- Complete Boolean algebra structure on `CauchyClosureQuotient hΩ m` extending
`CauchyClosureQuotient.instBooleanAlgebra` definitionally, pulled back from
`MeasureAlgebra.completeBooleanAlgebraOfSFinite`. -/
@[expose, instance_reducible]
noncomputable def CauchyClosureQuotient.completeBooleanAlgebra :
    CompleteBooleanAlgebra (CauchyClosureQuotient hΩ m) where
  __ := CauchyClosureQuotient.instBooleanAlgebra hΩ m
  sSup S :=
    let _ : MeasurableSpace X := (outerMeasure hΩ m).caratheodory
    let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite (μ := caratheodoryMeasure hΩ m hmσ)
    (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ).symm
      (sSup (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ '' S))
  isLUB_sSup S := by
    let _ : MeasurableSpace X := (outerMeasure hΩ m).caratheodory
    let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite (μ := caratheodoryMeasure hΩ m hmσ)
    exact isLUB_orderIso_symm_image (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ) S
  sInf S :=
    let _ : MeasurableSpace X := (outerMeasure hΩ m).caratheodory
    let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite (μ := caratheodoryMeasure hΩ m hmσ)
    (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ).symm
      (sInf (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ '' S))
  isGLB_sInf S := by
    let _ : MeasurableSpace X := (outerMeasure hΩ m).caratheodory
    let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite (μ := caratheodoryMeasure hΩ m hmσ)
    exact isGLB_orderIso_symm_image (cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ) S

/-- Complete Heyting algebra (`Order.Frame`) distributivity on `CauchyClosureQuotient hΩ m`. -/
theorem cauchyClosureQuotient_inf_iSup_eq_iSup_inf {ι : Sort*}
    (b : CauchyClosureQuotient hΩ m) (f : ι → CauchyClosureQuotient hΩ m) :
    b ⊓ (@iSup _ _ (CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ).toSupSet f) =
      @iSup _ _ (CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ).toSupSet
        (fun i ↦ b ⊓ f i) := by
  let _ := CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ; exact _root_.inf_iSup_eq b f

end QuotientIsomorphism

end AddContent

namespace PremeasureCompletion

section QuotientBridge

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
  [AddContent.IsFinite m] (hmσ : m.IsSigmaSubadditive)

/-- Canonical isometric equivalence $\overline{\Omega} \simeq_i \widetilde{\mathbf{S}}/{\sim}$. -/
@[expose] noncomputable def isometryEquivCauchyClosureQuotient :
    PremeasureCompletion hΩ m ≃ᵢ AddContent.CauchyClosureQuotient hΩ m :=
  (isometryEquivMeasureAlgebra hΩ m hmσ).trans
    (AddContent.cauchyClosureQuotientIsometryEquivMeasureAlgebra hΩ m hmσ).symm

/-- Definitional unfolding of
`PaperLib.MeasureTheory.PremeasureCompletion.isometryEquivCauchyClosureQuotient`. -/
lemma isometryEquivCauchyClosureQuotient_def :
    isometryEquivCauchyClosureQuotient hΩ m hmσ =
      (isometryEquivMeasureAlgebra hΩ m hmσ).trans
        (AddContent.cauchyClosureQuotientIsometryEquivMeasureAlgebra hΩ m hmσ).symm := rfl

/-- Evaluating `isometryEquivCauchyClosureQuotient` on an embedded element $A \in \Omega$ yields
$[A] \in \widetilde{\mathbf{S}}/{\sim}$. -/
@[simp, grind =]
theorem isometryEquivCauchyClosureQuotient_apply_coe (A : PremeasureSet hΩ m) :
    isometryEquivCauchyClosureQuotient hΩ m hmσ (A : PremeasureCompletion hΩ m) =
      AddContent.CauchyClosureQuotient.mk hΩ m A.set
        (AddContent.subset_cauchyClosure hΩ m A.mem) := by
  have hAm : MeasurableSet[(AddContent.outerMeasure hΩ m).caratheodory] A.set :=
    AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem
  rw [isometryEquivCauchyClosureQuotient_def, IsometryEquiv.trans_apply,
    isometryEquivMeasureAlgebra_apply, toMeasureAlgebra_coe]
  change (AddContent.cauchyClosureQuotientIsometryEquivMeasureAlgebra hΩ m hmσ).symm
      (@MeasureAlgebra.mk X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) A.set hAm) = _
  rw [AddContent.cauchyClosureQuotientIsometryEquivMeasureAlgebra_symm_apply_mk]

/-- Canonical Boolean order isomorphism
$\overline{\Omega} \simeq_o \widetilde{\mathbf{S}}/{\sim}$. -/
@[expose] noncomputable def orderIsoCauchyClosureQuotient :
    PremeasureCompletion hΩ m ≃o AddContent.CauchyClosureQuotient hΩ m :=
  (orderIsoMeasureAlgebra hΩ m hmσ).trans
    (AddContent.cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ).symm

/-- Definitional unfolding of
`PaperLib.MeasureTheory.PremeasureCompletion.orderIsoCauchyClosureQuotient`. -/
lemma orderIsoCauchyClosureQuotient_def :
    orderIsoCauchyClosureQuotient hΩ m hmσ =
      (orderIsoMeasureAlgebra hΩ m hmσ).trans
        (AddContent.cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ).symm := rfl

/-- Evaluating `orderIsoCauchyClosureQuotient` on an embedded element $A \in \Omega$ yields
$[A] \in \widetilde{\mathbf{S}}/{\sim}$. -/
@[simp, grind =]
theorem orderIsoCauchyClosureQuotient_apply_coe (A : PremeasureSet hΩ m) :
    orderIsoCauchyClosureQuotient hΩ m hmσ (A : PremeasureCompletion hΩ m) =
      AddContent.CauchyClosureQuotient.mk hΩ m A.set
        (AddContent.subset_cauchyClosure hΩ m A.mem) := by
  have hAm : MeasurableSet[(AddContent.outerMeasure hΩ m).caratheodory] A.set :=
    AddContent.isCaratheodory_outerMeasure_of_mem hΩ m A.mem
  rw [orderIsoCauchyClosureQuotient_def, OrderIso.trans_apply,
    orderIsoMeasureAlgebra_apply, toMeasureAlgebra_coe]
  change (AddContent.cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ).symm
      (@MeasureAlgebra.mk X (AddContent.outerMeasure hΩ m).caratheodory
        (AddContent.caratheodoryMeasure hΩ m hmσ) A.set hAm) = _
  rw [AddContent.cauchyClosureQuotientOrderIsoMeasureAlgebra_symm_apply_mk]

end QuotientBridge

/-! ### 4. Explicit Diagonal Cauchy-Sequence Construction for Countable Joins -/

section DiagonalHelpers

private lemma premeasureSet_finsetSup_set {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω)
    (m : AddContent ℝ≥0∞ Ω) {ι : Type*} (s : Finset ι) (f : ι → PremeasureSet hΩ m) :
    (s.sup f).set = ⋃ i ∈ s, (f i).set := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _ ih => rw [Finset.sup_insert, Finset.set_biUnion_insert, PremeasureSet.sup_set, ih]

private lemma biUnion_symmDiff_biUnion_subset {X : Type*} {ι : Type*} (s : Finset ι)
    (A B : ι → Set X) :
    (⋃ i ∈ s, A i) ∆ (⋃ i ∈ s, B i) ⊆ ⋃ i ∈ s, (A i ∆ B i) := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_iUnion] at hx ⊢
  rcases hx with ⟨⟨i, hi, hxA⟩, hno⟩ | ⟨⟨i, hi, hxB⟩, hno⟩
  · exact ⟨i, hi, Or.inl ⟨hxA, fun hxB ↦ hno ⟨i, hi, hxB⟩⟩⟩
  · exact ⟨i, hi, Or.inr ⟨hxB, fun hxA ↦ hno ⟨i, hi, hxA⟩⟩⟩

private lemma measureAlgebra_mk_finsetSup {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {ι : Type*} (s : Finset ι) (S : ι → Set Y) (hS : ∀ i, MeasurableSet (S i)) :
    s.sup (fun i ↦ MeasureAlgebra.mk μ (S i) (hS i)) =
      MeasureAlgebra.mk μ (⋃ i ∈ s, S i) (.biUnion s.countable_toSet fun i _ ↦ hS i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.sup_insert, ih, ← MeasureAlgebra.mk_union]
    congr 1; exact (Finset.set_biUnion_insert a s S).symm

end DiagonalHelpers

section DiagonalJoin

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
  [AddContent.IsFinite m] (hmσ : m.IsSigmaSubadditive)

private lemma toMeasureAlgebra_finsetSup {ι : Type*} (s : Finset ι)
    (f : ι → PremeasureCompletion hΩ m) :
    toMeasureAlgebra hΩ m hmσ (s.sup f) = s.sup (fun i ↦ toMeasureAlgebra hΩ m hmσ (f i)) := by
  classical
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _ ih => rw [Finset.sup_insert, Finset.sup_insert, toMeasureAlgebra_sup, ih]

include hmσ in
private lemma tendsto_outerMeasure_iUnion_sdiff_range
    (S : ℕ → Set X)
    (hS_meas : ∀ i, MeasurableSet[(AddContent.outerMeasure hΩ m).caratheodory] (S i)) :
    Tendsto
      (fun n ↦ (AddContent.outerMeasure hΩ m ((⋃ i, S i) \ ⋃ i ∈ Finset.range n, S i)).toReal)
      atTop (𝓝 0) := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  let μ_hat := AddContent.caratheodoryMeasure hΩ m hmσ
  let U : Set X := ⋃ i, S i
  let P : ℕ → Set X := fun n ↦ ⋃ i ∈ Finset.range n, S i
  have hP_meas : ∀ n, MeasurableSet (P n) := fun n ↦
    MeasurableSet.biUnion (Finset.range n).countable_toSet fun i _ ↦ hS_meas i
  have hP_sub : ∀ n, P n ⊆ U := fun n ↦ iUnion₂_subset fun i _ ↦ subset_iUnion S i
  have hP_mono : Monotone P := fun _ _ hmn ↦
    biUnion_mono (Finset.range_mono hmn) fun _ _ ↦ Subset.rfl
  have hP_iUnion : (⋃ n, P n) = U := by
    ext x; simp only [mem_iUnion, P, Finset.mem_range, U]
    exact ⟨fun ⟨_, i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
  have h_meas_lim : Tendsto (fun n ↦ μ_hat (P n)) atTop (𝓝 (μ_hat U)) := by
    simpa only [hP_iUnion, Function.comp_def] using tendsto_measure_iUnion_atTop hP_mono
  have h_real_lim : Tendsto (fun n ↦ (μ_hat (P n)).toReal) atTop (𝓝 ((μ_hat U).toReal)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ_hat U)).tendsto.comp h_meas_lim
  have h_diff_eq : ∀ n, (AddContent.outerMeasure hΩ m (U \ P n)).toReal =
      (μ_hat U).toReal - (μ_hat (P n)).toReal := fun n ↦ by
    rw [← AddContent.caratheodoryMeasure_apply_eq_outerMeasure hΩ m hmσ,
      measure_sdiff (hP_sub n) (hP_meas n).nullMeasurableSet (measure_ne_top μ_hat _),
      ENNReal.toReal_sub_of_le (measure_mono (hP_sub n)) (measure_ne_top μ_hat U)]
  change Tendsto (fun n ↦ (AddContent.outerMeasure hΩ m (U \ P n)).toReal) atTop (𝓝 0)
  simpa only [h_diff_eq, sub_self] using (tendsto_const_nhds (x := (μ_hat U).toReal)).sub h_real_lim

private lemma exists_diagonal_indices_iSup
    (B : ℕ → ℕ → PremeasureSet hΩ m) (S : ℕ → Set X)
    (hBS : ∀ i,
      Tendsto (fun n ↦ (AddContent.outerMeasure hΩ m ((B i n).set ∆ S i)).toReal) atTop (𝓝 0))
    (hP_lim : Tendsto
      (fun n ↦ (AddContent.outerMeasure hΩ m ((⋃ i, S i) \ ⋃ i ∈ Finset.range n, S i)).toReal)
      atTop (𝓝 0)) :
    ∃ N K : ℕ → ℕ, (∀ L, L + 1 ≤ N L) ∧ (∀ L, L ≤ K L) ∧
      (∀ L,
        (AddContent.outerMeasure hΩ m ((⋃ i, S i) \ ⋃ i ∈ Finset.range (N L), S i)).toReal +
          (AddContent.outerMeasure hΩ m ((⋃ i ∈ Finset.range (N L), S i) ∆
            ((Finset.range (N L)).sup (fun i ↦ B i (K L))).set)).toReal <
        1 / ((L : ℝ) + 1)) := by
  have hchoose : ∀ L : ℕ, ∃ N_L K_L : ℕ, L + 1 ≤ N_L ∧ L ≤ K_L ∧
      (AddContent.outerMeasure hΩ m ((⋃ i, S i) \ ⋃ i ∈ Finset.range N_L, S i)).toReal +
          (AddContent.outerMeasure hΩ m ((⋃ i ∈ Finset.range N_L, S i) ∆
            ((Finset.range N_L).sup (fun i ↦ B i K_L)).set)).toReal <
        1 / ((L : ℝ) + 1) := by
    intro L
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hP_lim _
      (by positivity : (0 : ℝ) < 1 / (2 * ((L : ℝ) + 1)))
    let N_L : ℕ := max (L + 1) n₀
    have hNL_ge : L + 1 ≤ N_L := le_max_left _ _
    have hNL_pos : 0 < N_L := lt_of_lt_of_le (Nat.succ_pos L) hNL_ge
    have hNL_tail :
        (AddContent.outerMeasure hΩ m ((⋃ i, S i) \ ⋃ i ∈ Finset.range N_L, S i)).toReal <
          1 / (2 * ((L : ℝ) + 1)) := by
      have h := hn₀ N_L (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
    have h_ev : ∀ i ∈ Finset.range N_L, ∀ᶠ k in atTop,
        (AddContent.outerMeasure hΩ m ((B i k).set ∆ S i)).toReal <
          1 / (2 * ((L : ℝ) + 1) * (N_L : ℝ)) := fun i _ ↦ by
      obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp (hBS i) _
        (by positivity : (0 : ℝ) < 1 / (2 * ((L : ℝ) + 1) * (N_L : ℝ)))
      exact eventually_atTop.mpr ⟨k₀, fun k hk ↦ by
        have h := hk₀ k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h⟩
    obtain ⟨K_L, hKL_ge, hKL_lt⟩ :=
      ((eventually_ge_atTop L).and ((eventually_all_finset (Finset.range N_L)).mpr h_ev)).exists
    refine ⟨N_L, K_L, hNL_ge, hKL_ge, ?_⟩
    let YL := (Finset.range N_L).sup (fun i ↦ B i K_L)
    have hsub : (⋃ i ∈ Finset.range N_L, S i) ∆ YL.set ⊆
        ⋃ i ∈ Finset.range N_L, (S i ∆ (B i K_L).set) := by
      rw [premeasureSet_finsetSup_set hΩ m]
      exact biUnion_symmDiff_biUnion_subset (Finset.range N_L) S (fun i ↦ (B i K_L).set)
    have houter := ((AddContent.outerMeasure hΩ m).mono hsub).trans
      (measure_biUnion_finset_le (μ := AddContent.outerMeasure hΩ m) (Finset.range N_L)
        fun i ↦ S i ∆ (B i K_L).set)
    have h_symm_le :
        (AddContent.outerMeasure hΩ m ((⋃ i ∈ Finset.range N_L, S i) ∆ YL.set)).toReal ≤
          ∑ i ∈ Finset.range N_L,
            (AddContent.outerMeasure hΩ m ((B i K_L).set ∆ S i)).toReal := by
      have htoReal := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun i _ ↦ AddContent.outerMeasure_ne_top hΩ m _) houter
      rw [ENNReal.toReal_sum fun i _ ↦ AddContent.outerMeasure_ne_top hΩ m _] at htoReal
      exact htoReal.trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [symmDiff_comm])
    have h_sum_lt : (∑ i ∈ Finset.range N_L,
        (AddContent.outerMeasure hΩ m ((B i K_L).set ∆ S i)).toReal) <
          1 / (2 * ((L : ℝ) + 1)) := by
      have hlt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hNL_pos⟩ hKL_lt
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
      exact hlt.trans_eq (by field_simp [Nat.cast_ne_zero.mpr hNL_pos.ne'])
    have hsum2 : 1 / (2 * ((L : ℝ) + 1)) + 1 / (2 * ((L : ℝ) + 1)) = 1 / ((L : ℝ) + 1) := by
      field_simp; ring
    linarith [hNL_tail, h_symm_le.trans_lt h_sum_lt]
  choose N K hN hK h_pair using hchoose
  exact ⟨N, K, hN, hK, h_pair⟩

include hmσ in
private lemma cauchySeq_of_outerMeasure_symmDiff_inv
    (Y : ℕ → PremeasureSet hΩ m) (U : Set X)
    (hU : ∀ L, (AddContent.outerMeasure hΩ m (U ∆ (Y L).set)).toReal < 1 / ((L : ℝ) + 1)) :
    CauchySeq Y := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M, fun k hk l hl ↦ ?_⟩
  have hsub := symmDiff_triangle (Y k).set U (Y l).set
  rw [symmDiff_comm U (Y l).set] at hsub
  have htri := ((AddContent.outerMeasure hΩ m).mono hsub).trans
    (measure_union_le (μ := AddContent.outerMeasure hΩ m) _ _)
  have hdist : dist (Y k) (Y l) ≤
      (AddContent.outerMeasure hΩ m (U ∆ (Y k).set)).toReal +
        (AddContent.outerMeasure hΩ m (U ∆ (Y l).set)).toReal := by
    rw [PremeasureSet.dist_eq_outerMeasure_symmDiff hmσ, symmDiff_comm U (Y k).set,
      symmDiff_comm U (Y l).set]
    exact ENNReal.toReal_le_add htri
      (AddContent.outerMeasure_ne_top hΩ m _) (AddContent.outerMeasure_ne_top hΩ m _)
  have hk_lt : (AddContent.outerMeasure hΩ m (U ∆ (Y k).set)).toReal < ε / 2 :=
    (hU k).trans_le <| (one_div_le_one_div_of_le (Nat.cast_add_one_pos M)
      (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hM.le
  have hl_lt : (AddContent.outerMeasure hΩ m (U ∆ (Y l).set)).toReal < ε / 2 :=
    (hU l).trans_le <| (one_div_le_one_div_of_le (Nat.cast_add_one_pos M)
      (by exact_mod_cast Nat.add_le_add_right hl 1)).trans hM.le
  linarith

/-- **Explicit diagonal Cauchy-sequence construction for countable joins**: given a sequence
$(E_i)_{i \ge 0}$ in `PremeasureCompletion hΩ m` represented by Cauchy sequences $(B^i_n)_{n \ge 0}$
in `PremeasureSet hΩ m` approximating sets $S_i$ in outer measure, there exist $N_L \ge L + 1$ and
$K_L \ge L$ such that the finite diagonal union $Y_L := \bigvee_{i < N_L} B^i_{K_L}$ achieves the
sharp set-difference tail and approximation bound
$m^*\bigl(\bigl(\bigcup_i S_i\bigr) \setminus \bigcup_{i < N_L} S_i\bigr) +
m^*\bigl(\bigl(\bigcup_{i < N_L} S_i\bigr) \triangle Y_L\bigr) < (L + 1)^{-1}$,
$(Y_L)$ is Cauchy, and its completion limit $E_{\sup}$ is uniquely characterized as the countable
join $\bigsqcup_{i=0}^\infty E_i$. -/
theorem exists_cauchySeq_iSup_approx (E : ℕ → PremeasureCompletion hΩ m)
    (B : ℕ → ℕ → PremeasureSet hΩ m) (hBc : ∀ i, CauchySeq (B i))
    (hBE : ∀ i, PaperLib.UniformSpace.Completion.ofCauchySeq (B i) (hBc i) = E i)
    (S : ℕ → Set X)
    (hBS : ∀ i,
      Tendsto (fun n ↦ (AddContent.outerMeasure hΩ m ((B i n).set ∆ S i)).toReal) atTop (𝓝 0)) :
    ∃ (N K : ℕ → ℕ), (∀ L, L + 1 ≤ N L) ∧ (∀ L, L ≤ K L) ∧
      let Y : ℕ → PremeasureSet hΩ m := fun L ↦ (Finset.range (N L)).sup (fun i ↦ B i (K L))
      (∀ L,
        (AddContent.outerMeasure hΩ m ((⋃ i, S i) \ (⋃ i ∈ Finset.range (N L), S i))).toReal +
          (AddContent.outerMeasure hΩ m ((⋃ i ∈ Finset.range (N L), S i) ∆ (Y L).set)).toReal <
        1 / ((L : ℝ) + 1)) ∧
      (∀ L, (AddContent.outerMeasure hΩ m ((⋃ i, S i) ∆ (Y L).set)).toReal < 1 / ((L : ℝ) + 1)) ∧
      ∃ hYc : CauchySeq Y,
        let E_sup : PremeasureCompletion hΩ m := PaperLib.UniformSpace.Completion.ofCauchySeq Y hYc
        (∀ n, (Finset.range n).sup E ≤ E_sup) ∧
        (∀ i, E i ≤ E_sup) ∧
        Tendsto (fun n ↦ (E_sup \ (Finset.range n).sup E).barMeasureReal) atTop (𝓝 0) ∧
        (∀ E' : PremeasureCompletion hΩ m,
          (∀ n, (Finset.range n).sup E ≤ E') →
          Tendsto (fun n ↦ (E' \ (Finset.range n).sup E).barMeasureReal) atTop (𝓝 0) →
          E' = E_sup) ∧
        E_sup = @iSup _ _ (completeBooleanAlgebra hΩ m hmσ).toSupSet E := by
  let _ : MeasurableSpace X := (AddContent.outerMeasure hΩ m).caratheodory
  let μ_hat := AddContent.caratheodoryMeasure hΩ m hmσ
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦
    (AddContent.measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mpr
      ((AddContent.mem_cauchyClosure_iff hΩ m).mpr ⟨B i, hBc i, hBS i⟩)
  let U : Set X := ⋃ i, S i
  let P : ℕ → Set X := fun n ↦ ⋃ i ∈ Finset.range n, S i
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hS_meas
  have hP_meas : ∀ n, MeasurableSet (P n) := fun n ↦
    MeasurableSet.biUnion (Finset.range n).countable_toSet fun i _ ↦ hS_meas i
  have hP_sub : ∀ n, P n ⊆ U := fun n ↦ iUnion₂_subset fun i _ ↦ subset_iUnion S i
  have hP_lim := tendsto_outerMeasure_iUnion_sdiff_range hΩ m hmσ S hS_meas
  obtain ⟨N, K, hN_ge, hK_ge, h_pair⟩ := exists_diagonal_indices_iSup hΩ m B S hBS hP_lim
  let Y : ℕ → PremeasureSet hΩ m := fun L ↦ (Finset.range (N L)).sup (fun i ↦ B i (K L))
  have hU_symm : ∀ L, (AddContent.outerMeasure hΩ m (U ∆ (Y L).set)).toReal <
      1 / ((L : ℝ) + 1) := fun L ↦ by
    have hU_eq : U ∆ P (N L) = U \ P (N L) := by
      rw [Set.symmDiff_def, sdiff_eq_empty.mpr (hP_sub (N L)), union_empty]
    have houter := ((AddContent.outerMeasure hΩ m).mono
        (hU_eq ▸ symmDiff_triangle U (P (N L)) (Y L).set)).trans
      (measure_union_le (μ := AddContent.outerMeasure hΩ m) _ _)
    exact (ENNReal.toReal_le_add houter
      (AddContent.outerMeasure_ne_top hΩ m _) (AddContent.outerMeasure_ne_top hΩ m _)).trans_lt
      (h_pair L)
  have hYc : CauchySeq Y := cauchySeq_of_outerMeasure_symmDiff_inv hΩ m hmσ Y U hU_symm
  let E_sup : PremeasureCompletion hΩ m := PaperLib.UniformSpace.Completion.ofCauchySeq Y hYc
  have hY_lim : Tendsto (fun L ↦ (AddContent.outerMeasure hΩ m ((Y L).set ∆ U)).toReal)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun L ↦ by rw [symmDiff_comm]; exact (hU_symm L).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hΦ_Esup : toMeasureAlgebra hΩ m hmσ E_sup = MeasureAlgebra.mk μ_hat U hU_meas :=
    toMeasureAlgebra_ofCauchySeq_eq_mk hΩ m hmσ hYc hU_meas hY_lim
  have hΦ_E : ∀ i, toMeasureAlgebra hΩ m hmσ (E i) = MeasureAlgebra.mk μ_hat (S i) (hS_meas i) :=
    fun i ↦ hBE i ▸ toMeasureAlgebra_ofCauchySeq_eq_mk hΩ m hmσ (hBc i) (hS_meas i) (hBS i)
  have hΦ_Pn : ∀ n, toMeasureAlgebra hΩ m hmσ ((Finset.range n).sup E) =
      MeasureAlgebra.mk μ_hat (P n) (hP_meas n) := fun n ↦ by
    rw [toMeasureAlgebra_finsetSup]; simp_rw [hΦ_E]
    exact measureAlgebra_mk_finsetSup μ_hat (Finset.range n) S hS_meas
  have h_le_sup : ∀ n, (Finset.range n).sup E ≤ E_sup := fun n ↦ by
    rw [← toMeasureAlgebra_le_iff hΩ m hmσ, hΦ_Pn n, hΦ_Esup, MeasureAlgebra.mk_le_mk_iff,
      sdiff_eq_empty.mpr (hP_sub n), measure_empty]
  have h_le_each : ∀ i, E i ≤ E_sup := fun i ↦
    (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (h_le_sup (i + 1))
  have h_tail_lim :
      Tendsto (fun n ↦ (E_sup \ (Finset.range n).sup E).barMeasureReal) atTop (𝓝 0) := by
    have h_eq : ∀ n, (E_sup \ (Finset.range n).sup E).barMeasureReal =
        (AddContent.outerMeasure hΩ m (U \ P n)).toReal := fun n ↦ by
      rw [← toReal_barMeasure, ← measure_toMeasureAlgebra hΩ m hmσ, toMeasureAlgebra_sdiff,
        hΦ_Esup, hΦ_Pn n, ← MeasureAlgebra.mk_sdiff, MeasureAlgebra.measure_mk,
        AddContent.caratheodoryMeasure_apply_eq_outerMeasure]
    simpa only [h_eq] using hP_lim
  have h_le_of_tail : ∀ {A B : PremeasureCompletion hΩ m} {F : ℕ → PremeasureCompletion hΩ m},
      (∀ n, F n ≤ B) → Tendsto (fun n ↦ (A \ F n).barMeasureReal) atTop (𝓝 0) → A ≤ B :=
    fun hFB htend ↦ by
      rw [le_iff_sdiff_eq_bot, ← barMeasureReal_eq_zero_iff]
      exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun n ↦
        barMeasureReal_mono (sdiff_le_sdiff_left (hFB n)))) (barMeasureReal_nonneg _)
  have h_uniq : ∀ E' : PremeasureCompletion hΩ m,
      (∀ n, (Finset.range n).sup E ≤ E') →
      Tendsto (fun n ↦ (E' \ (Finset.range n).sup E).barMeasureReal) atTop (𝓝 0) → E' = E_sup :=
    fun E' h1 h2 ↦ le_antisymm (h_le_of_tail h_le_sup h2) (h_le_of_tail h1 h_tail_lim)
  have h_iSup : E_sup = @iSup _ _ (completeBooleanAlgebra hΩ m hmσ).toSupSet E := by
    let _ := completeBooleanAlgebra hΩ m hmσ
    exact le_antisymm
      (h_le_of_tail (fun n ↦ Finset.sup_le fun i _ ↦ le_iSup E i) h_tail_lim)
      (iSup_le h_le_each)
  exact ⟨N, K, hN_ge, hK_ge, h_pair, hU_symm, hYc, h_le_sup, h_le_each, h_tail_lim, h_uniq, h_iSup⟩

end DiagonalJoin

end PremeasureCompletion

/-! ### 5. Concrete Witness on `ℝ` -/

section Witnesses

/-- Concrete witness on `ℝ`: for Lebesgue measure restricted to $[0, 1]$ on measurable sets,
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m` is isometrically and order-isomorphic to
`MeasureTheory.MeasureAlgebra (PaperLib.MeasureTheory.AddContent.caratheodoryMeasure hΩ m hmσ)`,
the intervals $[1/(n+2), 1/(n+1)]$ are pairwise disjoint in
`PaperLib.MeasureTheory.PremeasureCompletion hΩ m`, and their countable join has strictly positive
extended valuation $\bar{m}\bigl(\bigsqcup_{n=0}^\infty E_n\bigr) > 0$. -/
theorem exists_premeasureCompletion_isomorphism_real :
    let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
    let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let m : AddContent ℝ≥0∞ Ω := Measure.toAddContent μ₀
    let hmσ : m.IsSigmaSubadditive :=
      (isCountablyAdditive_toAddContent μ₀).isSigmaSubadditive hΩ
    let E : ℕ → PremeasureCompletion hΩ m := fun n ↦
      ((⟨Icc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)), by simp [Ω]⟩ :
        PremeasureSet hΩ m) : PremeasureCompletion hΩ m)
    Nonempty (@IsometryEquiv (PremeasureCompletion hΩ m)
        (@MeasureAlgebra ℝ (AddContent.outerMeasure hΩ m).caratheodory
          (AddContent.caratheodoryMeasure hΩ m hmσ))
        _ (@MeasureAlgebra.instMetricSpace ℝ (AddContent.outerMeasure hΩ m).caratheodory
          (AddContent.caratheodoryMeasure hΩ m hmσ) _).toPseudoEMetricSpace) ∧
      Nonempty (PremeasureCompletion hΩ m ≃o
        @MeasureAlgebra ℝ (AddContent.outerMeasure hΩ m).caratheodory
          (AddContent.caratheodoryMeasure hΩ m hmσ)) ∧
      Pairwise (Disjoint on E) ∧
      (@iSup _ _ (PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ).toSupSet E).barMeasure =
        ∑' n, (E n).barMeasure ∧
      0 < (@iSup _ _
        (PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ).toSupSet E).barMeasure := by
  let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
  let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let m : AddContent ℝ≥0∞ Ω := Measure.toAddContent μ₀
  have hmσ : m.IsSigmaSubadditive :=
    (isCountablyAdditive_toAddContent μ₀).isSigmaSubadditive hΩ
  let A : ℕ → PremeasureSet hΩ m := fun n ↦
    ⟨Icc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)), by simp [Ω]⟩
  let E : ℕ → PremeasureCompletion hΩ m := fun n ↦ (A n : PremeasureCompletion hΩ m)
  have hdisj : Pairwise (Disjoint on E) := by
    have h_lt (i j : ℕ) (hij : i < j) : Disjoint (E i) (E j) := by
      rw [PremeasureCompletion.disjoint_iff_barMeasure_inf]
      change PremeasureCompletion.barMeasure
        ((A i : PremeasureCompletion hΩ m) ⊓ (A j : PremeasureCompletion hΩ m)) = 0
      rw [← PremeasureCompletion.coe_inf, PremeasureCompletion.barMeasure_coe,
        PremeasureSet.inf_set]
      dsimp only [A, m]; rw [Measure.toAddContent_apply, Icc_inter_Icc]
      refine le_antisymm ?_ zero_le
      have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hij) 1)
      have hminmax : min (1 / ((i : ℝ) + 1)) (1 / ((j : ℝ) + 1)) ≤
          max (1 / ((i : ℝ) + 2)) (1 / ((j : ℝ) + 2)) :=
        (min_le_right _ _).trans (hle.trans (le_max_left _ _))
      exact (Measure.restrict_le_self _).trans_eq
        (by rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith)
    exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim (h_lt i j) fun h ↦ (h_lt j i h).symm
  let _ := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
  have hsum : (⨆ n, E n).barMeasure = ∑' n, (E n).barMeasure :=
    PremeasureCompletion.barMeasure_iSup_of_pairwise_disjoint hΩ m hmσ E hdisj
  have hE0_pos : 0 < (E 0).barMeasure := by
    change 0 < PremeasureCompletion.barMeasure (A 0 : PremeasureCompletion hΩ m)
    rw [PremeasureCompletion.barMeasure_coe]
    dsimp only [A, m, μ₀]; rw [Measure.toAddContent_apply, Measure.restrict_apply measurableSet_Icc]
    simp only [Nat.cast_zero]
    have hsub : Icc (1 / ((0 : ℝ) + 2)) (1 / ((0 : ℝ) + 1)) ⊆ Icc (0 : ℝ) 1 := by
      refine Icc_subset_Icc ?_ ?_ <;> norm_num
    rw [inter_eq_left.mpr hsub, Real.volume_Icc]; norm_num
  have hpos : 0 < (⨆ n, E n).barMeasure :=
    lt_of_lt_of_le hE0_pos (PremeasureCompletion.barMeasure_mono (le_iSup E 0))
  exact ⟨⟨PremeasureCompletion.isometryEquivMeasureAlgebra hΩ m hmσ⟩,
    ⟨PremeasureCompletion.orderIsoMeasureAlgebra hΩ m hmσ⟩, hdisj, hsum, hpos⟩

end Witnesses

end PaperLib.MeasureTheory
