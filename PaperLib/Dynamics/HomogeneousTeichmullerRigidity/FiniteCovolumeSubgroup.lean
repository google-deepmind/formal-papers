module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ProjectiveMeasure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.Sl2.Basic

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BorelHarishChandra
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SpinOppenheim
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Closed Finite-Covolume Subgroups of $\mathrm{SL}(2, \mathbb{R})$

Classification under standard Lean axioms of closed subgroups of $\mathrm{SL}(2, \mathbb{R})$
whose left-coset quotient admits an $\mathrm{SL}(2, \mathbb{R})$-invariant Borel probability
measure:

1. **Discrete finite-covolume lattice criterion and unimodularity of $\mathrm{SL}(2, \mathbb{R})$**:
   for a locally compact, second-countable, Hausdorff Borel topological group $G$ with bi-invariant
   Haar measure $\mu_G$, any discrete subgroup $\Gamma \le G$ carrying a $G$-invariant Borel
   probability measure on $G / \Gamma$ is a finite-covolume measure lattice
   (`Dynamics.isMeasureLattice_of_discreteTopology_of_smulInvariant_probMeasure`); and every left
   Haar measure on $\mathrm{SL}(2, \mathbb{R})$ is right-invariant
   (`Dynamics.isMulRightInvariant_haar_sl2`), via `Dynamics.isMulRightInvariant_of_isMeasureLattice`
   and the Borel--Harish-Chandra lattice $\mathrm{SL}(2, \mathbb{Z})$.
2. **Adjoint representation of $\mathrm{SL}(2, \mathbb{R})$ and projective measure obstruction**:
   using `TauCeti.slFinTwoEquivFun ℝ` identifying $\mathfrak{sl}(2, \mathbb{R}) \simeq \mathbb{R}^3$
   in the standard basis $(e, f, h)$, the adjoint representation is realized as a continuous
   homomorphism `Dynamics.adSL2Rep : SL(2, ℝ) →ₜ* GL (Fin 3) ℝ`. We prove irreducibility
   (`Dynamics.adSL2Rep_irreducible`) and deduce via Furstenberg's projective measure lemma
   (`Dynamics.exists_invariant_subspace_precompact`) that $\mathbb{P}(\mathbb{R}^3)$ admits no
   `adSL2Rep`-invariant Borel probability measure
   (`Dynamics.not_exists_adSL2Rep_invariant_probMeasure_projSpace`).
3. **Borel density dichotomy for closed finite-covolume subgroups of $\mathrm{SL}(2, \mathbb{R})$**:
   for any closed subgroup $H \le \mathrm{SL}(2, \mathbb{R})$ whose quotient
   $\mathrm{SL}(2, \mathbb{R}) / H$ carries an $\mathrm{SL}(2, \mathbb{R})$-invariant Borel
   probability measure, either $H$ is discrete or $H = \mathrm{SL}(2, \mathbb{R})$
   (`Dynamics.discrete_or_eq_top_of_closed_smulInvariant_probMeasure_sl2`), and consequently either
   $H$ is a finite-covolume measure lattice or $H = \mathrm{SL}(2, \mathbb{R})$
   (`Dynamics.isMeasureLattice_or_eq_top_of_closed_smulInvariant_probMeasure_sl2`).
4. **Sharpness and non-vacuity witnesses**: both branches are inhabited by
   $\mathrm{SL}(2, \mathbb{Z})$ and $\mathrm{SL}(2, \mathbb{R})$, while the connected
   upper-triangular parabolic subgroup $P \le \mathrm{SL}(2, \mathbb{R})$ is closed, non-discrete,
   and proper, so $\mathrm{SL}(2, \mathbb{R}) / P$ carries no $\mathrm{SL}(2, \mathbb{R})$-invariant
   Borel probability measure
   (`Dynamics.not_exists_smulInvariant_probMeasure_quotient_upperParabolicSubgroup`).

## Main declarations

- `Dynamics.isMeasureLattice_of_discreteTopology_of_smulInvariant_probMeasure`,
  `Dynamics.isMulRightInvariant_haar_sl2`: finite-covolume lattice criterion from an invariant
  quotient probability measure and unimodularity of $\mathrm{SL}(2, \mathbb{R})$.
- `Dynamics.adSL2Matrix`, `Dynamics.adSL2Rep`, `Dynamics.adSL2Rep_mulVec_slFinTwoEquivFun`,
  `Dynamics.adSL2Rep_sl2Geodesic`, `Dynamics.adSL2Rep_sl2UpperHorocycle`,
  `Dynamics.adSL2Rep_sl2LowerHorocycle`, `Dynamics.adSL2Rep_irreducible`,
  `Dynamics.not_exists_adSL2Rep_invariant_probMeasure_projSpace`: explicit $3$-dimensional adjoint
  representation of $\mathrm{SL}(2, \mathbb{R})$ in `TauCeti.slFinTwoEquivFun ℝ` coordinates,
  irreducibility, and absence of invariant projective probability measures.
- `Dynamics.discrete_or_eq_top_of_closed_smulInvariant_probMeasure_sl2`,
  `Dynamics.isMeasureLattice_or_eq_top_of_closed_smulInvariant_probMeasure_sl2`: closed
  finite-covolume subgroup dichotomy in $\mathrm{SL}(2, \mathbb{R})$.
- `Dynamics.isMeasureLattice_specialLinearIntSubgroup_two`,
  `Dynamics.exists_smulInvariant_probMeasure_quotient_top_sl2`,
  `Dynamics.not_discreteTopology_upperParabolicSubgroup`,
  `Dynamics.upperParabolicSubgroup_ne_top`,
  `Dynamics.not_exists_smulInvariant_probMeasure_quotient_upperParabolicSubgroup`: positive and
  negative sharpness witnesses.

## References

* Florent Ygouf, *Isoperiodic dynamics in rank 1 affine invariant orbifolds*, arXiv:2101.01436
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Module Set Topology
open scoped ContDiff ENNReal Manifold Matrix MatrixGroups Matrix.Norms.Elementwise NNReal Pointwise

namespace Dynamics

/-! ### 1. Discrete finite-covolume lattices from invariant quotient measures and unimodularity -/

section DiscreteLatticeAndUnimodularity

private lemma exists_countable_injOn_open_cover_of_discrete {G : Type*} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] [SecondCountableTopology G]
    {Γ : Subgroup G} [DiscreteTopology Γ] :
    ∃ U : ℕ → Set G, (∀ n, IsOpen (U n)) ∧ (⋃ n, U n) = univ ∧
      ∀ n, InjOn (QuotientGroup.mk (s := Γ)) (U n) := by
  obtain ⟨V, hVo, hV1⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1V : (1 : G) ∈ V := show (1 : Γ) ∈ Subtype.val ⁻¹' V by rw [hV1]; rfl
  have hnhds : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' V ∈ 𝓝 ((1 : G), (1 : G)) :=
    (continuous_fst.inv.mul continuous_snd).continuousAt (hVo.mem_nhds (by simpa using h1V))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  rcases hnhds with ⟨U₁, hU₁, U₂, hU₂, hsub⟩
  rcases mem_nhds_iff.mp hU₁ with ⟨W₁, hW₁U, hW₁o, h1W₁⟩
  rcases mem_nhds_iff.mp hU₂ with ⟨W₂, hW₂U, hW₂o, h1W₂⟩
  let W := W₁ ∩ W₂
  have h1W : (1 : G) ∈ W := ⟨h1W₁, h1W₂⟩
  have hinjW : ∀ x : G, InjOn (QuotientGroup.mk (s := Γ)) ((x * ·) '' W) := by
    rintro x _ ⟨u, ⟨hu₁, _⟩, rfl⟩ _ ⟨v, ⟨_, hv₂⟩, rfl⟩ hab
    have hmem : u⁻¹ * v ∈ Γ := by simpa [mul_assoc] using QuotientGroup.eq.mp hab
    have h1 : (⟨u⁻¹ * v, hmem⟩ : Γ) ∈ ({(1 : Γ)} : Set Γ) := by
      rw [← hV1]; exact hsub (show (u, v) ∈ U₁ ×ˢ U₂ from ⟨hW₁U hu₁, hW₂U hv₂⟩)
    rw [inv_mul_eq_one.mp (congrArg Subtype.val (mem_singleton_iff.mp h1))]
  have hWo' : ∀ x : G, IsOpen ((x * ·) '' W) := fun x ↦ by
    rw [show (x * ·) '' W = (x⁻¹ * ·) ⁻¹' W by
      ext y; exact ⟨by rintro ⟨w, hw, rfl⟩; simpa [mul_assoc] using hw,
        fun hy ↦ ⟨x⁻¹ * y, hy, by group⟩⟩]
    exact (hW₁o.inter hW₂o).preimage (continuous_const_mul x⁻¹)
  obtain ⟨t, htc, htcov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : G ↦ (x * ·) '' W) hWo'
  obtain ⟨x₀, hx₀, _⟩ := mem_iUnion₂.mp
    (by rw [htcov]; exact mem_iUnion.mpr ⟨1, 1, h1W, mul_one 1⟩ : (1 : G) ∈ ⋃ x ∈ t, (x * ·) '' W)
  obtain ⟨f, rfl⟩ := htc.exists_eq_range ⟨x₀, hx₀⟩
  refine ⟨fun n ↦ (f n * ·) '' W, fun n ↦ hWo' (f n), eq_univ_iff_forall.mpr fun y ↦ ?_,
    fun n ↦ hinjW (f n)⟩
  rcases mem_iUnion₂.mp (by rw [htcov]; exact mem_iUnion.mpr ⟨y, 1, h1W, mul_one y⟩ :
    y ∈ ⋃ x ∈ range f, (x * ·) '' W) with ⟨_, ⟨n, rfl⟩, hyn⟩
  exact mem_iUnion.mpr ⟨n, hyn⟩

private lemma isOpenEmbedding_quotientMk_on {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {Γ : Subgroup G} {U : Set G} (hUo : IsOpen U)
    (hinj : InjOn (QuotientGroup.mk (s := Γ)) U) :
    Topology.IsOpenEmbedding (fun u : U ↦ QuotientGroup.mk (s := Γ) u.val) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_subtypeVal)
    (fun a b hab ↦ Subtype.ext (hinj a.property b.property hab))
    (QuotientGroup.isOpenMap_coe.comp hUo.isOpenEmbedding_subtypeVal.isOpenMap)

private lemma measurableSet_quotientMk_image {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {U S : Set G} (hUo : IsOpen U)
    (hinj : InjOn (QuotientGroup.mk (s := Γ)) U) (hSm : MeasurableSet S) (hSU : S ⊆ U) :
    MeasurableSet (QuotientGroup.mk (s := Γ) '' S) := by
  rw [show QuotientGroup.mk (s := Γ) '' S =
      (fun u : U ↦ QuotientGroup.mk (s := Γ) u.val) '' (Subtype.val ⁻¹' S) by
    ext y; exact ⟨by rintro ⟨x, hxS, rfl⟩; exact ⟨⟨x, hSU hxS⟩, hxS, rfl⟩,
      by rintro ⟨⟨x, _⟩, hxS, rfl⟩; exact ⟨x, hxS, rfl⟩⟩]
  exact (isOpenEmbedding_quotientMk_on hUo hinj).measurableEmbedding.measurableSet_image.mpr
    (hSm.preimage measurable_subtypeVal)

private noncomputable def liftQuotientMeasure {G : Type*} [Group G] [MeasurableSpace G]
    {Γ : Subgroup G} [MeasurableSpace (G ⧸ Γ)] (U : ℕ → Set G) (m : Measure (G ⧸ Γ)) :
    Measure G :=
  Measure.sum fun n : ℕ ↦
    ((m.comap (fun u : U n ↦ QuotientGroup.mk (s := Γ) u.val)).restrict
      (Subtype.val ⁻¹' disjointed U n)).map Subtype.val

private lemma liftQuotientMeasure_apply {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {U : ℕ → Set G} (hUo : ∀ n, IsOpen (U n))
    (hinj : ∀ n, InjOn (QuotientGroup.mk (s := Γ)) (U n)) (m : Measure (G ⧸ Γ))
    {A : Set G} (hA : MeasurableSet A) :
    liftQuotientMeasure U m A =
      ∑' n : ℕ, m (QuotientGroup.mk (s := Γ) '' (A ∩ disjointed U n)) := by
  rw [liftQuotientMeasure, Measure.sum_apply _ hA]; congr 1; ext n
  rw [Measure.map_apply measurable_subtypeVal hA,
    Measure.restrict_apply'
      ((MeasurableSet.disjointed (fun k ↦ (hUo k).measurableSet) n).preimage
        measurable_subtypeVal),
    (isOpenEmbedding_quotientMk_on (hUo n) (hinj n)).measurableEmbedding.comap_apply]
  congr 1; ext y
  exact ⟨by rintro ⟨⟨x, _⟩, ⟨hxA, hxE⟩, rfl⟩; exact ⟨x, ⟨hxA, hxE⟩, rfl⟩,
    by rintro ⟨x, ⟨hxA, hxE⟩, rfl⟩; exact ⟨⟨x, disjointed_subset U n hxE⟩, ⟨hxA, hxE⟩, rfl⟩⟩

private lemma liftQuotientMeasure_eq_of_injOn {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {U : ℕ → Set G} (hUo : ∀ n, IsOpen (U n))
    (hcov : (⋃ n, U n) = univ) (hinj : ∀ n, InjOn (QuotientGroup.mk (s := Γ)) (U n))
    (m : Measure (G ⧸ Γ)) {B : Set G} (hB : MeasurableSet B)
    (hBinj : InjOn (QuotientGroup.mk (s := Γ)) B) :
    liftQuotientMeasure U m B = m (QuotientGroup.mk (s := Γ) '' B) := by
  rw [liftQuotientMeasure_apply hUo hinj m hB]
  have hdisj : Pairwise fun i j ↦
      Disjoint (QuotientGroup.mk (s := Γ) '' (B ∩ disjointed U i))
        (QuotientGroup.mk (s := Γ) '' (B ∩ disjointed U j)) := fun i j hij ↦
    Set.disjoint_iff.mpr fun _ ⟨⟨a, ⟨haB, haE⟩, ha⟩, ⟨b, ⟨hbB, hbE⟩, hb⟩⟩ ↦ by
      obtain rfl : a = b := hBinj haB hbB (ha.trans hb.symm)
      exact Set.disjoint_left.mp (disjoint_disjointed U hij) haE hbE
  rw [← measure_iUnion hdisj fun n ↦ measurableSet_quotientMk_image (hUo n) (hinj n)
      (hB.inter (MeasurableSet.disjointed (fun k ↦ (hUo k).measurableSet) n))
      (inter_subset_right.trans (disjointed_subset U n)),
    ← image_iUnion, ← inter_iUnion, iUnion_disjointed, hcov, inter_univ]

private lemma isHaarMeasure_liftQuotientMeasure {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Γ : Subgroup G} [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {U : ℕ → Set G} (hUo : ∀ n, IsOpen (U n)) (hcov : (⋃ n, U n) = univ)
    (hinj : ∀ n, InjOn (QuotientGroup.mk (s := Γ)) (U n))
    {m : Measure (G ⧸ Γ)} [IsFiniteMeasure m] [NeZero m] [SMulInvariantMeasure G (G ⧸ Γ) m] :
    Measure.IsHaarMeasure (liftQuotientMeasure U m) := by
  have hinv : ∀ g : G, Measure.map (fun x : G ⧸ Γ ↦ g • x) m = m := fun g ↦ by
    ext E hE
    rw [Measure.map_apply (continuous_const_smul g).measurable hE,
      MeasureTheory.measure_preimage_smul]
  have _ : Measure.IsMulLeftInvariant (liftQuotientMeasure U m) := ⟨fun g ↦ by
    ext A hA
    rw [Measure.map_apply (continuous_const_mul g).measurable hA,
      liftQuotientMeasure_apply hUo hinj m hA]
    have hpre : (g * ·) ⁻¹' A = ⋃ n : ℕ, (g⁻¹ * ·) '' (A ∩ disjointed U n) := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_image, mem_inter_iff]
      refine ⟨fun hx ↦ ?_, by rintro ⟨n, y, ⟨hyA, _⟩, rfl⟩; simpa [mul_assoc] using hyA⟩
      rcases mem_iUnion.mp
        (by rw [iUnion_disjointed, hcov]; trivial : g * x ∈ ⋃ n, disjointed U n) with ⟨n, hn⟩
      exact ⟨n, g * x, ⟨hx, hn⟩, by group⟩
    have hmeas : ∀ n : ℕ, MeasurableSet ((g⁻¹ * ·) '' (A ∩ disjointed U n)) := fun n ↦ by
      rw [show (g⁻¹ * ·) '' (A ∩ disjointed U n) = (g * ·) ⁻¹' (A ∩ disjointed U n) by
        ext x; simp]
      exact (hA.inter (MeasurableSet.disjointed (fun k ↦ (hUo k).measurableSet) n)).preimage
        (continuous_const_mul g).measurable
    have hdisj : Pairwise fun i j ↦
        Disjoint ((g⁻¹ * ·) '' (A ∩ disjointed U i)) ((g⁻¹ * ·) '' (A ∩ disjointed U j)) :=
      fun i j hij ↦ Set.disjoint_iff.mpr fun _ ⟨⟨a, ⟨_, haE⟩, ha⟩, ⟨b, ⟨_, hbE⟩, hb⟩⟩ ↦ by
        obtain rfl : a = b := mul_left_cancel (ha.trans hb.symm)
        exact Set.disjoint_left.mp (disjoint_disjointed U hij) haE hbE
    rw [hpre, measure_iUnion hdisj hmeas]; congr 1; ext n
    have hinjn : InjOn (QuotientGroup.mk (s := Γ)) ((g⁻¹ * ·) '' (A ∩ disjointed U n)) := by
      rintro _ ⟨a, ⟨_, haE⟩, rfl⟩ _ ⟨b, ⟨_, hbE⟩, rfl⟩ hab
      have h1 : (g⁻¹ * a)⁻¹ * (g⁻¹ * b) ∈ Γ := QuotientGroup.eq.mp hab
      rw [show (g⁻¹ * a)⁻¹ * (g⁻¹ * b) = a⁻¹ * b by group] at h1
      rw [hinj n (disjointed_subset U n haE) (disjointed_subset U n hbE) (QuotientGroup.eq.mpr h1)]
    rw [liftQuotientMeasure_eq_of_injOn hUo hcov hinj m (hmeas n) hinjn]
    have himg : QuotientGroup.mk (s := Γ) '' ((g⁻¹ * ·) '' (A ∩ disjointed U n)) =
        (fun x : G ⧸ Γ ↦ g • x) ⁻¹' (QuotientGroup.mk (s := Γ) '' (A ∩ disjointed U n)) := by
      ext y; induction y using QuotientGroup.induction_on with | H z =>
      simp only [mem_image, mem_preimage]
      refine ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, hzw⟩
                 exact ⟨a, ha, by simpa [mul_assoc] using congrArg (g • ·) hzw⟩,
              by rintro ⟨a, ha, hza⟩
                 exact ⟨g⁻¹ * a, ⟨a, ha, rfl⟩,
                   by simpa [smul_smul] using congrArg (g⁻¹ • ·) hza⟩⟩
    rw [himg, ← Measure.map_apply (continuous_const_smul g).measurable
      (measurableSet_quotientMk_image (hUo n) (hinj n)
        (hA.inter (MeasurableSet.disjointed (fun k ↦ (hUo k).measurableSet) n))
        (inter_subset_right.trans (disjointed_subset U n))), hinv g]⟩
  have hm_openPos : m.IsOpenPosMeasure := ⟨fun V hVo ⟨v₀, hv₀⟩ ↦ by
    induction v₀ using QuotientGroup.induction_on with | H g₀ =>
    have hcovV : ∀ y : G ⧸ Γ, ∃ g : G, y ∈ (fun x : G ⧸ Γ ↦ g • x) '' V := fun y ↦ by
      induction y using QuotientGroup.induction_on with | H g =>
      exact ⟨g * g₀⁻¹, QuotientGroup.mk g₀, hv₀, by
        change QuotientGroup.mk (g * g₀⁻¹ * g₀) = QuotientGroup.mk g; rw [inv_mul_cancel_right]⟩
    choose f hf using hcovV
    have hpreV : ∀ y : G ⧸ Γ,
        (fun x : G ⧸ Γ ↦ f y • x) '' V = (fun x : G ⧸ Γ ↦ (f y)⁻¹ • x) ⁻¹' V := fun y ↦ by
      ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; simpa [smul_smul] using hw,
        fun hz ↦ ⟨(f y)⁻¹ • z, hz, by simp [smul_smul]⟩⟩
    obtain ⟨t, htc, htcov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun y : G ⧸ Γ ↦ (fun x : G ⧸ Γ ↦ f y • x) '' V)
      fun y ↦ by rw [hpreV y]; exact hVo.preimage (continuous_const_smul _)
    intro hmV0
    exact NeZero.ne m <| Measure.measure_univ_eq_zero.mp <| by
      rw [← eq_univ_iff_forall.mpr fun y ↦ htcov.symm ▸ mem_iUnion.mpr ⟨y, hf y⟩]
      refine (measure_biUnion_null_iff htc).mpr fun y _ ↦ ?_
      rw [hpreV y, ← Measure.map_apply (continuous_const_smul _).measurable hVo.measurableSet,
        hinv (f y)⁻¹, hmV0]⟩
  have _ : IsFiniteMeasureOnCompacts (liftQuotientMeasure U m) := ⟨fun K hKc ↦ by
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover U hUo (by rw [hcov]; exact subset_univ K)
    exact ((measure_mono hs).trans (measure_biUnion_finset_le s U)).trans_lt <|
      ENNReal.sum_lt_top.mpr fun n _ ↦ by
        rw [liftQuotientMeasure_eq_of_injOn hUo hcov hinj m (hUo n).measurableSet (hinj n)]
        exact measure_lt_top m _⟩
  have _ : (liftQuotientMeasure U m).IsOpenPosMeasure := ⟨fun V hVo ⟨v₀, hv₀⟩ ↦ by
    rcases mem_iUnion.mp (by rw [hcov]; trivial : v₀ ∈ ⋃ n, U n) with ⟨n, hn⟩
    have hle : liftQuotientMeasure U m (V ∩ U n) ≤ liftQuotientMeasure U m V :=
      measure_mono inter_subset_left
    rw [liftQuotientMeasure_eq_of_injOn hUo hcov hinj m (hVo.inter (hUo n)).measurableSet
      ((hinj n).mono inter_subset_right)] at hle
    exact fun h0 ↦ (QuotientGroup.isOpenMap_coe (V ∩ U n) (hVo.inter (hUo n))).measure_ne_zero m
      ⟨QuotientGroup.mk v₀, v₀, ⟨hv₀, hn⟩, rfl⟩
      (nonpos_iff_eq_zero.mp (hle.trans (le_of_eq h0)))⟩
  exact {}

private lemma isInvInvariant_of_isHaarMeasure_of_isMulRightInvariant {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular] [μG.IsMulRightInvariant] :
    μG.IsInvInvariant := by
  refine ⟨?_⟩
  have hmod : ∀ x : G, Measure.modularCharacter x = 1 := fun x ↦ by
    have hmap : Measure.map (· * x) μG = μG := Measure.IsMulRightInvariant.map_mul_right_eq_self x
    have hmc := Measure.map_right_mul_eq_modularCharacter_smul_of_regular μG x
    rw [hmap] at hmc
    have K : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
    have hK := congrArg (fun ν : Measure G ↦ ν K) hmc
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul] at hK
    have hK_pos : μG K ≠ 0 := (Measure.measure_pos_of_nonempty_interior μG K.interior_nonempty).ne'
    have hK_top : μG K ≠ ⊤ := K.isCompact.measure_lt_top.ne
    exact ENNReal.coe_eq_one.mp ((ENNReal.mul_eq_right hK_pos hK_top).mp hK.symm)
  rw [Measure.inv_eq_withDensity_modularCharacter_of_regular μG]
  simp only [hmod, ENNReal.coe_one]
  exact withDensity_one

/-- **Discrete finite-covolume lattice criterion from an invariant quotient probability measure.**
In a locally compact, second-countable, Hausdorff Borel topological group `G` equipped with a
bi-invariant Haar measure `μG`, any discrete subgroup `Γ ≤ G` whose left-coset quotient `G ⧸ Γ`
carries a `G`-left-invariant Borel probability measure `μ₀` is a finite-covolume measure lattice
(`Subgroup.IsMeasureLattice μG`). -/
theorem isMeasureLattice_of_discreteTopology_of_smulInvariant_probMeasure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    {Γ : Subgroup G} [DiscreteTopology Γ] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (μ₀ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ₀] [SMulInvariantMeasure G (G ⧸ Γ) μ₀] :
    Γ.IsMeasureLattice μG := by
  have _ : Countable Γ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ)
  obtain ⟨U, hUo, hcov, hinj⟩ := exists_countable_injOn_open_cover_of_discrete (Γ := Γ)
  let μLift : Measure G := liftQuotientMeasure U μ₀
  have _ : μLift.IsHaarMeasure := isHaarMeasure_liftQuotientMeasure hUo hcov hinj
  obtain ⟨F₀, hF₀_meas, hF₀_uniq, _, _, hF₀_fd⟩ :=
    Γ.exists_borel_fundamentalDomain_of_discreteTopology
  let F : Set G := F₀⁻¹
  have hF_inj : InjOn (QuotientGroup.mk (s := Γ)) F := fun a ha b hb hab ↦ by
    let γ : Γ := ⟨a⁻¹ * b, QuotientGroup.eq.mp hab⟩
    have hγ_mem : γ • b⁻¹ ∈ F₀ := by
      rw [show γ • b⁻¹ = a⁻¹ by change (a⁻¹ * b) * b⁻¹ = a⁻¹; group]; exact ha
    have hb' : (1 : Γ) • b⁻¹ ∈ F₀ := by rw [one_smul]; exact hb
    exact inv_mul_eq_one.mp (congrArg Subtype.val ((hF₀_uniq b⁻¹).unique hγ_mem hb'))
  have hF_surj : QuotientGroup.mk (s := Γ) '' F = univ := by
    ext y; induction y using QuotientGroup.induction_on with | H g =>
    simp only [mem_image, mem_univ, iff_true]
    obtain ⟨γ, hγF₀, _⟩ := hF₀_uniq g⁻¹
    refine ⟨g * (γ : G)⁻¹, ?_, ?_⟩
    · change (g * (γ : G)⁻¹)⁻¹ ∈ F₀
      rw [show (g * (γ : G)⁻¹)⁻¹ = γ • g⁻¹ by change (g * (γ : G)⁻¹)⁻¹ = (γ : G) * g⁻¹; group]
      exact hγF₀
    · exact QuotientGroup.eq.mpr
        (by rw [show (g * (γ : G)⁻¹)⁻¹ * g = (γ : G) by group]; exact γ.property)
  have hμLift_F : μLift F = 1 := by
    rw [liftQuotientMeasure_eq_of_injOn hUo hcov hinj μ₀ hF₀_meas.inv hF_inj, hF_surj, measure_univ]
  let c : ℝ≥0 := Measure.haarScalarFactor μLift μG
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure μLift μG
  have hmul : (c : ℝ≥0∞) * μG F = 1 := by
    have h := congrArg (fun ν : Measure G ↦ ν F) (Measure.isMulLeftInvariant_eq_smul μLift μG)
    rw [hμLift_F, smul_apply, ENNReal.smul_def, smul_eq_mul] at h; exact h.symm
  have hμG_F_ne_zero : μG F ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  have hμG_F_ne_top : μG F ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc_pos.ne')] at hmul
    exact ENNReal.top_ne_one hmul
  have _ : μG.IsInvInvariant := isInvInvariant_of_isHaarMeasure_of_isMulRightInvariant μG
  have hcov_eq : covolume Γ G μG = μG F :=
    ((hF₀_fd μG).covolume_eq_volume μG).trans (Measure.measure_inv μG F₀).symm
  rw [Subgroup.isMeasureLattice_iff]
  exact ⟨inferInstance, inferInstance, ⟨F₀, hF₀_fd μG⟩, hcov_eq ▸ hμG_F_ne_zero,
    hcov_eq ▸ hμG_F_ne_top⟩

/-- **Unimodularity of $\mathrm{SL}(2, \mathbb{R})$.** Every left Haar measure on
$\mathrm{SL}(2, \mathbb{R})$ is also right-invariant. -/
theorem isMulRightInvariant_haar_sl2 (μSL : Measure SL(2, ℝ)) [μSL.IsHaarMeasure] :
    μSL.IsMulRightInvariant := by
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.locallyCompactSpace_of_finite
  have _ : LocallyCompactSpace SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  obtain ⟨μ₀, hμ₀_haar, hμ₀_reg, hlat₀⟩ :=
    (borelHarishChandra_pglIntLattice_proof (n := 2) (by norm_num)).2
  have _ : μ₀.IsMulRightInvariant := isMulRightInvariant_of_isMeasureLattice hlat₀
  refine ⟨fun g ↦ ?_⟩
  rw [Measure.isMulLeftInvariant_eq_smul μSL μ₀,
    Measure.map_smul _ (continuous_mul_const g).measurable.aemeasurable,
    Measure.IsMulRightInvariant.map_mul_right_eq_self]

end DiscreteLatticeAndUnimodularity

/-! ### 2. Adjoint representation of $\mathrm{SL}(2, \mathbb{R})$ and projective obstruction -/

section AdjointSL2

/-- Explicit $3 \times 3$ matrix of conjugation $X \mapsto g X g^{-1}$ on
$\mathfrak{sl}(2, \mathbb{R})$ in the `TauCeti.slFinTwoEquivFun ℝ` coordinates $(e, f, h)$. -/
def adSL2Matrix (g : SL(2, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => g.val 0 0 ^ 2
    | 0, 1 => -(g.val 0 1 ^ 2)
    | 0, 2 => -2 * g.val 0 0 * g.val 0 1
    | 1, 0 => -(g.val 1 0 ^ 2)
    | 1, 1 => g.val 1 1 ^ 2
    | 1, 2 => 2 * g.val 1 0 * g.val 1 1
    | 2, 0 => -(g.val 0 0 * g.val 1 0)
    | 2, 1 => g.val 0 1 * g.val 1 1
    | 2, 2 => g.val 0 0 * g.val 1 1 + g.val 0 1 * g.val 1 0

/-- Conjugation by `g : SL(2, ℝ)` preserves the trace-zero Lie algebra `sl (Fin 2) ℝ`. -/
theorem sl2_conj_mem_sl (g : SL(2, ℝ)) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    g.val * X.val * g⁻¹.val ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := by
  rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_mul_cycle,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mul]
  exact LieAlgebra.SpecialLinear.mem_sl_iff.mp X.property

private lemma sl2_coe_inv_entry (g : SL(2, ℝ)) :
    g⁻¹.val 0 0 = g.val 1 1 ∧ g⁻¹.val 0 1 = -g.val 0 1 ∧
      g⁻¹.val 1 0 = -g.val 1 0 ∧ g⁻¹.val 1 1 = g.val 0 0 := by simp

private lemma adSL2Matrix_mulVec (g : SL(2, ℝ)) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    (adSL2Matrix g).mulVec (TauCeti.slFinTwoEquivFun ℝ X) =
      TauCeti.slFinTwoEquivFun ℝ ⟨g.val * X.val * g⁻¹.val, sl2_conj_mem_sl g X⟩ := by
  have hX11 : X.val 1 1 = -X.val 0 0 := by simp
  have hinv := sl2_coe_inv_entry g
  rw [TauCeti.slFinTwoEquivFun_apply, TauCeti.slFinTwoEquivFun_apply]
  ext i; fin_cases i
  · change _ = (g.val * X.val * g⁻¹.val) 0 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adSL2Matrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.mul_apply, Fin.sum_univ_two, hinv.2.1, hinv.2.2.2, hX11]
    ring
  · change _ = (g.val * X.val * g⁻¹.val) 1 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adSL2Matrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.mul_apply, Fin.sum_univ_two, hinv.1, hinv.2.2.1, hX11]
    ring
  · change _ = (g.val * X.val * g⁻¹.val) 0 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adSL2Matrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.mul_apply, Fin.sum_univ_two, hinv.1, hinv.2.2.1, hX11]
    ring

private lemma adSL2Matrix_one : adSL2Matrix (1 : SL(2, ℝ)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adSL2Matrix]

private lemma adSL2Matrix_mul (g₁ g₂ : SL(2, ℝ)) :
    adSL2Matrix (g₁ * g₂) = adSL2Matrix g₁ * adSL2Matrix g₂ := by
  ext i j
  have hv : ((adSL2Matrix (g₁ * g₂)).mulVec (Pi.single j 1)) i =
      ((adSL2Matrix g₁ * adSL2Matrix g₂).mulVec (Pi.single j 1)) i := by
    let X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
      (TauCeti.slFinTwoEquivFun ℝ).symm (Pi.single j 1)
    rw [← (TauCeti.slFinTwoEquivFun ℝ).apply_symm_apply (Pi.single j 1), ← Matrix.mulVec_mulVec,
      adSL2Matrix_mulVec, adSL2Matrix_mulVec, adSL2Matrix_mulVec]
    have hsub : (⟨(g₁ * g₂).val * X.val * (g₁ * g₂)⁻¹.val, sl2_conj_mem_sl (g₁ * g₂) X⟩ :
        LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) =
      ⟨g₁.val * (g₂.val * X.val * g₂⁻¹.val) * g₁⁻¹.val,
        sl2_conj_mem_sl g₁ ⟨g₂.val * X.val * g₂⁻¹.val, sl2_conj_mem_sl g₂ X⟩⟩ :=
      Subtype.ext (by simp only [Matrix.SpecialLinearGroup.coe_mul, mul_inv_rev, Matrix.mul_assoc])
    exact congrArg (fun Y ↦ TauCeti.slFinTwoEquivFun ℝ Y i) hsub
  simpa [Matrix.mulVec_single] using hv

private lemma continuous_adSL2Matrix : Continuous adSL2Matrix := by
  refine continuous_matrix fun i j ↦ ?_
  have hc (a b : Fin 2) : Continuous (fun g : SL(2, ℝ) ↦ g.val a b) :=
    (continuous_apply_apply a b).comp continuous_subtypeVal
  fin_cases i <;> fin_cases j <;> dsimp [adSL2Matrix] <;> fun_prop

/-- The adjoint representation `adSL2Rep : SL(2, ℝ) →ₜ* GL (Fin 3) ℝ` of
$\mathrm{SL}(2, \mathbb{R})$ on $\mathfrak{sl}(2, \mathbb{R}) \simeq \mathbb{R}^3$ via
`TauCeti.slFinTwoEquivFun ℝ`. -/
noncomputable def adSL2Rep : SL(2, ℝ) →ₜ* GL (Fin 3) ℝ where
  toFun g :=
    ⟨adSL2Matrix g, adSL2Matrix g⁻¹,
      by rw [← adSL2Matrix_mul, mul_inv_cancel, adSL2Matrix_one],
      by rw [← adSL2Matrix_mul, inv_mul_cancel, adSL2Matrix_one]⟩
  map_one' := Units.ext adSL2Matrix_one
  map_mul' g₁ g₂ := Units.ext (adSL2Matrix_mul g₁ g₂)
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_adSL2Matrix, continuous_adSL2Matrix.comp continuous_inv⟩

/-- Definitional matrix formula for `Dynamics.adSL2Rep`. -/
theorem adSL2Rep_def (g : SL(2, ℝ)) : (adSL2Rep g).val = adSL2Matrix g := by rfl

/-- Conjugation intertwining law: `adSL2Rep g` acts on `TauCeti.slFinTwoEquivFun ℝ X` as
`g * X * g⁻¹`. -/
theorem adSL2Rep_mulVec_slFinTwoEquivFun (g : SL(2, ℝ))
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    (adSL2Rep g).val.mulVec (TauCeti.slFinTwoEquivFun ℝ X) =
      TauCeti.slFinTwoEquivFun ℝ ⟨g.val * X.val * g⁻¹.val, sl2_conj_mem_sl g X⟩ :=
  adSL2Matrix_mulVec g X

/-- Explicit diagonal action of `adSL2Rep` on `sl2Geodesic t`:
$\mathrm{diag}(e^{2t}, e^{-2t}, 1)$. -/
@[simp, grind =]
theorem adSL2Rep_sl2Geodesic (t : ℝ) :
    (adSL2Rep (sl2Geodesic t)).val = Matrix.diagonal ![Real.exp (2 * t), Real.exp (-2 * t), 1] := by
  have h1 : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [sq, ← Real.exp_add, two_mul]
  have h2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [adSL2Rep_def, adSL2Matrix, h1, h2, h3]

/-- Explicit matrix of `adSL2Rep` on `sl2UpperHorocycle s`. -/
@[simp, grind =]
theorem adSL2Rep_sl2UpperHorocycle (s : ℝ) :
    (adSL2Rep (sl2UpperHorocycle s)).val =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => 1 | 0, 1 => -(s ^ 2) | 0, 2 => -2 * s
        | 1, 1 => 1 | 2, 1 => s | 2, 2 => 1 | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adSL2Rep_def, adSL2Matrix]

/-- Explicit matrix of `adSL2Rep` on `sl2LowerHorocycle s`. -/
@[simp, grind =]
theorem adSL2Rep_sl2LowerHorocycle (s : ℝ) :
    (adSL2Rep (sl2LowerHorocycle s)).val =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => 1 | 1, 0 => -(s ^ 2) | 1, 1 => 1
        | 1, 2 => 2 * s | 2, 0 => -s | 2, 2 => 1 | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adSL2Rep_def, adSL2Matrix]

/-- **Irreducibility of the adjoint representation of $\mathrm{SL}(2, \mathbb{R})$.** Every
`adSL2Rep`-invariant subspace $W \le \mathbb{R}^3$ is either $\bot$ or $\top$. -/
theorem adSL2Rep_irreducible (W : Submodule ℝ (Fin 3 → ℝ))
    (hinv : ∀ g : SL(2, ℝ), W.map (Matrix.mulVecLin (adSL2Rep g).val) = W) :
    W = ⊥ ∨ W = ⊤ := by
  have hmem (g : SL(2, ℝ)) {v : Fin 3 → ℝ} (hv : v ∈ W) : (adSL2Rep g).val.mulVec v ∈ W := by
    rw [← hinv g]; exact ⟨v, hv, rfl⟩
  have hgeod (t : ℝ) (v : Fin 3 → ℝ) :
      (adSL2Rep (sl2Geodesic t)).val.mulVec v =
        ![Real.exp (2 * t) * v 0, Real.exp (-2 * t) * v 1, v 2] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hup (s : ℝ) (v : Fin 3 → ℝ) :
      (adSL2Rep (sl2UpperHorocycle s)).val.mulVec v =
        ![v 0 - s ^ 2 * v 1 - 2 * s * v 2, v 1, s * v 1 + v 2] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hlo (s : ℝ) (v : Fin 3 → ℝ) :
      (adSL2Rep (sl2LowerHorocycle s)).val.mulVec v =
        ![v 0, -(s ^ 2) * v 0 + v 1 + 2 * s * v 2, -s * v 0 + v 2] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv_ne⟩ : ∃ v ∈ W, v ≠ 0 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr fun w hw ↦ h w hw)
    let e0 : Fin 3 → ℝ := ![1, 0, 0]
    let e1 : Fin 3 → ℝ := ![0, 1, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    have hsplit (w : Fin 3 → ℝ) (hw : w ∈ W) : w 0 • e0 ∈ W ∧ w 1 • e1 ∈ W ∧ w 2 • e2 ∈ W := by
      let a : ℝ := Real.exp 2
      have ha_pos : 0 < a := Real.exp_pos 2
      have ha_gt : 1 < a := Real.one_lt_exp_iff.mpr (by norm_num)
      have ha_inv : Real.exp (-2) = a⁻¹ := Real.exp_neg 2
      have h1 : (adSL2Rep (sl2Geodesic 1)).val.mulVec w ∈ W := hmem (sl2Geodesic 1) hw
      have h2 : (adSL2Rep (sl2Geodesic (-1))).val.mulVec w ∈ W := hmem (sl2Geodesic (-1)) hw
      rw [hgeod, show (2 : ℝ) * 1 = 2 by ring, show (-2 : ℝ) * 1 = -2 by ring, ha_inv] at h1
      rw [hgeod, show (2 : ℝ) * (-1) = -2 by ring, show (-2 : ℝ) * (-1) = 2 by ring, ha_inv] at h2
      let u1 : Fin 3 → ℝ := ![(a - 1) * w 0, (a⁻¹ - 1) * w 1, 0]
      let u2 : Fin 3 → ℝ := ![(a⁻¹ - 1) * w 0, (a - 1) * w 1, 0]
      have hu1W : u1 ∈ W := by
        convert W.sub_mem h1 hw using 1; ext i; fin_cases i
        · change (a - 1) * w 0 = a * w 0 - w 0; ring
        · change (a⁻¹ - 1) * w 1 = a⁻¹ * w 1 - w 1; ring
        · change (0 : ℝ) = w 2 - w 2; ring
      have hu2W : u2 ∈ W := by
        convert W.sub_mem h2 hw using 1; ext i; fin_cases i
        · change (a⁻¹ - 1) * w 0 = a⁻¹ * w 0 - w 0; ring
        · change (a - 1) * w 1 = a * w 1 - w 1; ring
        · change (0 : ℝ) = w 2 - w 2; ring
      let D : ℝ := (a - 1) ^ 2 - (a⁻¹ - 1) ^ 2
      have hD_ne : D ≠ 0 := by
        have hlt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha_gt
        have hlt2 : 1 - a⁻¹ < a - 1 := by
          have : a⁻¹ * a = 1 := inv_mul_cancel₀ ha_pos.ne'; nlinarith
        dsimp [D]; nlinarith
      have hw0W : w 0 • e0 ∈ W := by
        have hcomb := W.smul_mem D⁻¹
          (W.sub_mem (W.smul_mem (a - 1) hu1W) (W.smul_mem (a⁻¹ - 1) hu2W))
        have heq : D⁻¹ • ((a - 1) • u1 - (a⁻¹ - 1) • u2) = w 0 • e0 := by
          ext i; fin_cases i
          · change D⁻¹ * ((a - 1) * ((a - 1) * w 0) - (a⁻¹ - 1) * ((a⁻¹ - 1) * w 0)) = w 0 * 1
            rw [show (a - 1) * ((a - 1) * w 0) - (a⁻¹ - 1) * ((a⁻¹ - 1) * w 0) = D * w 0 by
              dsimp [D]; ring, ← mul_assoc, inv_mul_cancel₀ hD_ne, one_mul, mul_one]
          · change D⁻¹ * ((a - 1) * ((a⁻¹ - 1) * w 1) - (a⁻¹ - 1) * ((a - 1) * w 1)) = w 0 * 0
            ring
          · change D⁻¹ * ((a - 1) * 0 - (a⁻¹ - 1) * 0) = w 0 * 0; ring
        rwa [heq] at hcomb
      have hw1W : w 1 • e1 ∈ W := by
        have hcomb := W.smul_mem D⁻¹
          (W.sub_mem (W.smul_mem (a - 1) hu2W) (W.smul_mem (a⁻¹ - 1) hu1W))
        have heq : D⁻¹ • ((a - 1) • u2 - (a⁻¹ - 1) • u1) = w 1 • e1 := by
          ext i; fin_cases i
          · change D⁻¹ * ((a - 1) * ((a⁻¹ - 1) * w 0) - (a⁻¹ - 1) * ((a - 1) * w 0)) = w 1 * 0
            ring
          · change D⁻¹ * ((a - 1) * ((a - 1) * w 1) - (a⁻¹ - 1) * ((a⁻¹ - 1) * w 1)) = w 1 * 1
            rw [show (a - 1) * ((a - 1) * w 1) - (a⁻¹ - 1) * ((a⁻¹ - 1) * w 1) = D * w 1 by
              dsimp [D]; ring, ← mul_assoc, inv_mul_cancel₀ hD_ne, one_mul, mul_one]
          · change D⁻¹ * ((a - 1) * 0 - (a⁻¹ - 1) * 0) = w 1 * 0; ring
        rwa [heq] at hcomb
      have hw2W : w 2 • e2 ∈ W := by
        have hcomb := W.sub_mem (W.sub_mem hw hw0W) hw1W
        have heq : w - w 0 • e0 - w 1 • e1 = w 2 • e2 := by
          ext i; fin_cases i
          · change w 0 - w 0 * 1 - w 1 * 0 = w 2 * 0; ring
          · change w 1 - w 0 * 0 - w 1 * 1 = w 2 * 0; ring
          · change w 2 - w 0 * 0 - w 1 * 0 = w 2 * 1; ring
        rwa [heq] at hcomb
      exact ⟨hw0W, hw1W, hw2W⟩
    have hfrom_e0 (he0 : e0 ∈ W) : W = ⊤ := by
      have hlo1 : (adSL2Rep (sl2LowerHorocycle 1)).val.mulVec e0 ∈ W :=
        hmem (sl2LowerHorocycle 1) he0
      rw [hlo] at hlo1
      have ⟨_, h1W, h2W⟩ := hsplit _ hlo1
      have he1 : e1 ∈ W := by
        simpa using W.smul_mem (-1 : ℝ) (show (-1 : ℝ) • e1 ∈ W by simpa [e0] using h1W)
      have he2 : e2 ∈ W := by
        simpa using W.smul_mem (-1 : ℝ) (show (-1 : ℝ) • e2 ∈ W by simpa [e0] using h2W)
      refine eq_top_iff.mpr fun w _ ↦ ?_
      have hw_eq : w = w 0 • e0 + w 1 • e1 + w 2 • e2 := by
        ext i; fin_cases i
        · change w 0 = w 0 * 1 + w 1 * 0 + w 2 * 0; ring
        · change w 1 = w 0 * 0 + w 1 * 1 + w 2 * 0; ring
        · change w 2 = w 0 * 0 + w 1 * 0 + w 2 * 1; ring
      rw [hw_eq]
      exact W.add_mem (W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)) (W.smul_mem _ he2)
    have hfrom_e1 (he1 : e1 ∈ W) : W = ⊤ := by
      have hup1 := hmem (sl2UpperHorocycle 1) he1
      rw [hup] at hup1
      have ⟨h0W, _, _⟩ := hsplit _ hup1
      have h0W' : (-1 : ℝ) • e0 ∈ W := by simpa [e1] using h0W
      exact hfrom_e0 (by simpa using W.smul_mem (-1 : ℝ) h0W')
    have hfrom_e2 (he2 : e2 ∈ W) : W = ⊤ := by
      have hup1 := hmem (sl2UpperHorocycle 1) he2
      rw [hup] at hup1
      have ⟨h0W, _, _⟩ := hsplit _ hup1
      have he0 : e0 ∈ W := by
        have := W.smul_mem (-2 : ℝ)⁻¹ (show (-2 : ℝ) • e0 ∈ W by simpa [e2] using h0W)
        rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this
      exact hfrom_e0 he0
    have ⟨hv0W, hv1W, hv2W⟩ := hsplit v hvW
    by_cases h0 : v 0 ≠ 0
    · exact hfrom_e0 (by simpa [smul_smul, inv_mul_cancel₀ h0] using W.smul_mem (v 0)⁻¹ hv0W)
    · by_cases h1 : v 1 ≠ 0
      · exact hfrom_e1 (by simpa [smul_smul, inv_mul_cancel₀ h1] using W.smul_mem (v 1)⁻¹ hv1W)
      · have h2 : v 2 ≠ 0 := fun h2 ↦ by
          push Not at h0 h1; exact hv_ne (by ext i; fin_cases i <;> assumption)
        exact hfrom_e2 (by simpa [smul_smul, inv_mul_cancel₀ h2] using W.smul_mem (v 2)⁻¹ hv2W)

/-- **Absence of invariant projective probability measures for the adjoint action of
$\mathrm{SL}(2, \mathbb{R})$.** There is no Borel probability measure on
$\mathbb{P}(\mathbb{R}^3)$ invariant under `adSL2Rep`. -/
theorem not_exists_adSL2Rep_invariant_probMeasure_projSpace :
    ¬ ∃ (ν : Measure (ProjSpace 3)), IsProbabilityMeasure ν ∧
      ∀ g : SL(2, ℝ), Measure.map (glProjAct (adSL2Rep g)) ν = ν := by
  rintro ⟨ν, hν_prob, hinv⟩
  have _ : ConnectedSpace SL(2, ℝ) := connectedSpace_specialLinearGroup 2
  obtain ⟨W, d, hd_pos, E, ρW, hW_pos, hW_inv, hE_range, hρ_inter, hprecomp⟩ :=
    exists_invariant_subspace_precompact adSL2Rep ν hinv
  have hW_top : W = ⊤ := by
    rcases adSL2Rep_irreducible W hW_inv with hbot | htop
    · exfalso; rw [hbot, projSubspace_bot, measure_empty] at hW_pos; exact lt_irrefl 0 hW_pos
    · exact htop
  let g : ℕ → SL(2, ℝ) := fun n ↦ sl2Geodesic (n : ℝ)
  let A : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n ↦ (ρW (g n)).val
  have hA_ne (n : ℕ) : A n ≠ 0 := fun h0 ↦ by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
      have hv : A n * (ρW (g n))⁻¹.val = 1 := (ρW (g n)).mul_inv
      rw [h0, Matrix.zero_mul] at hv; exact hv.symm
    have h00 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M ⟨0, hd_pos⟩ ⟨0, hd_pos⟩) h1
    simp at h00
  let c : ℕ → ℝ := fun n ↦ ‖A n‖⁻¹
  have hc_pos (n : ℕ) : 0 < c n := inv_pos.mpr (norm_pos_iff.mpr (hA_ne n))
  have hmemS (n : ℕ) : c n • A n ∈ Metric.sphere (0 : Matrix (Fin d) (Fin d) ℝ) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hc_pos n), c]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hA_ne n))
  obtain ⟨B, hBS, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere 0 1).isSeqCompact hmemS
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hBS; norm_num at hBS
  have hB_unit : IsUnit B :=
    hprecomp (fun k ↦ g (φ k)) (fun k ↦ c (φ k)) (fun k ↦ hc_pos (φ k)) B hB_ne hφ_lim
  have hE_surj : Function.Surjective (Matrix.mulVecLin E) :=
    LinearMap.range_eq_top.mp (hE_range.trans hW_top)
  have hEB_surj : Function.Surjective (Matrix.mulVecLin (E * B)) := by
    rw [Matrix.mulVecLin_mul]
    obtain ⟨uB, rfl⟩ := hB_unit
    exact hE_surj.comp fun w ↦ ⟨(uB⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ).val.mulVec w, by
      change (uB : Matrix (Fin d) (Fin d) ℝ).mulVec
          ((uB⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ).val.mulVec w) = w
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩
  obtain ⟨v₀, hv₀⟩ := hE_surj ![1, 0, 0]
  have hEB_lim : Tendsto (fun k ↦ c (φ k) • ((adSL2Rep (g (φ k))).val * E)) atTop (𝓝 (E * B)) :=
    (((continuous_const.matrix_mul continuous_id).tendsto B).comp hφ_lim).congr fun k ↦ by
      change E * (c (φ k) • A (φ k)) = _
      rw [Matrix.mul_smul, ← hρ_inter (g (φ k))]
  have h00_lim : Tendsto (fun k ↦ (c (φ k) • ((adSL2Rep (g (φ k))).val * E)).mulVec v₀ 0)
      atTop (𝓝 ((E * B).mulVec v₀ 0)) := by
    have hcont : Continuous (fun M : Matrix (Fin 3) (Fin d) ℝ ↦ M.mulVec v₀ 0) := by
      change Continuous (fun M : Matrix (Fin 3) (Fin d) ℝ ↦ ∑ j : Fin d, M 0 j * v₀ j)
      exact continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply 0 j).mul continuous_const
    exact (hcont.tendsto _).comp hEB_lim
  have h00_eq (k : ℕ) : (c (φ k) • ((adSL2Rep (g (φ k))).val * E)).mulVec v₀ 0 =
      c (φ k) * Real.exp (2 * (φ k : ℝ)) := by
    have hv₀' : E.mulVec v₀ = ![1, 0, 0] := hv₀
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, hv₀',
      adSL2Rep_sl2Geodesic]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp_rw [h00_eq] at h00_lim
  have hexp_inv_lim : Tendsto (fun k ↦ (Real.exp (2 * (φ k : ℝ)))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).const_mul_atTop
        zero_lt_two))).congr fun k ↦ Real.exp_neg (2 * (φ k : ℝ))
  have hc_lim : Tendsto (fun k ↦ c (φ k)) atTop (𝓝 0) := by
    have hprod := h00_lim.mul hexp_inv_lim; rw [mul_zero] at hprod
    exact hprod.congr fun k ↦ by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hrow2_zero : ∀ j : Fin d, (E * B) 2 j = 0 := fun j ↦ by
    have hlim_ij : Tendsto (fun k ↦ (c (φ k) • ((adSL2Rep (g (φ k))).val * E)) 2 j)
        atTop (𝓝 ((E * B) 2 j)) :=
      ((continuous_apply_apply 2 j).tendsto _).comp hEB_lim
    have heq_ij (k : ℕ) : (c (φ k) • ((adSL2Rep (g (φ k))).val * E)) 2 j = c (φ k) * E 2 j := by
      have hgk : (adSL2Rep (g (φ k))).val =
          Matrix.diagonal ![Real.exp (2 * (φ k : ℝ)), Real.exp (-2 * (φ k : ℝ)), 1] :=
        adSL2Rep_sl2Geodesic (φ k : ℝ)
      rw [Matrix.smul_apply, smul_eq_mul, hgk, Matrix.diagonal_mul]; simp
    simp_rw [heq_ij] at hlim_ij
    exact tendsto_nhds_unique hlim_ij (by simpa using hc_lim.mul_const (E 2 j))
  obtain ⟨w, hw⟩ := hEB_surj ![0, 0, 1]
  have hw2 : (E * B).mulVec w 2 = 1 := congrFun hw 2
  have hw2_zero : (E * B).mulVec w 2 = 0 := by simp [Matrix.mulVec, dotProduct, hrow2_zero]
  linarith

end AdjointSL2

/-! ### 3. Borel density dichotomy for closed finite-covolume subgroups of `SL(2, ℝ)` -/

section ClosedFiniteCovolumeDichotomy

private def sl2TraceForm : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ 2 * x 2 * y 2 + x 0 * y 1 + x 1 * y 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma sl2TraceForm_eq_trace (X Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    sl2TraceForm (TauCeti.slFinTwoEquivFun ℝ X) (TauCeti.slFinTwoEquivFun ℝ Y) =
      (X.val * Y.val).trace := by
  have hX : X.val 1 1 = -X.val 0 0 := by
    have h := LieAlgebra.SpecialLinear.mem_sl_iff.mp X.property
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h; linarith
  have hY : Y.val 1 1 = -Y.val 0 0 := by
    have h := LieAlgebra.SpecialLinear.mem_sl_iff.mp Y.property
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h; linarith
  simp only [sl2TraceForm, LinearMap.mk₂_apply, TauCeti.slFinTwoEquivFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hX, hY]
  ring

private lemma sl2TraceForm_adSL2Rep (g : SL(2, ℝ)) (x y : Fin 3 → ℝ) :
    sl2TraceForm ((adSL2Rep g).val.mulVec x) ((adSL2Rep g).val.mulVec y) = sl2TraceForm x y := by
  let X := (TauCeti.slFinTwoEquivFun ℝ).symm x
  let Y := (TauCeti.slFinTwoEquivFun ℝ).symm y
  rw [← (TauCeti.slFinTwoEquivFun ℝ).apply_symm_apply x,
    ← (TauCeti.slFinTwoEquivFun ℝ).apply_symm_apply y,
    adSL2Rep_mulVec_slFinTwoEquivFun, adSL2Rep_mulVec_slFinTwoEquivFun,
    sl2TraceForm_eq_trace, sl2TraceForm_eq_trace]
  have hginv : g⁻¹.val * g.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc (g.val * X.val * g⁻¹.val * (g.val * Y.val * g⁻¹.val)).trace
      = (g.val * (X.val * (g⁻¹.val * g.val) * Y.val) * g⁻¹.val).trace := by simp [Matrix.mul_assoc]
    _ = (g.val * (X.val * Y.val) * g⁻¹.val).trace := by rw [hginv, Matrix.mul_one]
    _ = (g⁻¹.val * g.val * (X.val * Y.val)).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = (X.val * Y.val).trace := by rw [hginv, Matrix.one_mul]

private lemma sl2TraceForm_nondegenerate :
    Function.Injective (sl2TraceForm : (Fin 3 → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin 3 → ℝ)) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have h0 : 2 * x 2 * 0 + x 0 * 1 + x 1 * 0 = 0 := congrArg (fun f ↦ f ![0, 1, 0]) hx
  have h1 : 2 * x 2 * 0 + x 0 * 0 + x 1 * 1 = 0 := congrArg (fun f ↦ f ![1, 0, 0]) hx
  have h2 : 2 * x 2 * 1 + x 0 * 0 + x 1 * 0 = 0 := congrArg (fun f ↦ f ![0, 0, 1]) hx
  ext i; fin_cases i
  · change x 0 = 0; linarith
  · change x 1 = 0; linarith
  · change x 2 = 0; linarith

private lemma not_exists_fixed_line_of_smulInvariant_probMeasure
    {H : Subgroup SL(2, ℝ)} [MeasurableSpace (SL(2, ℝ) ⧸ H)] [BorelSpace (SL(2, ℝ) ⧸ H)]
    (μ₀ : Measure (SL(2, ℝ) ⧸ H)) [IsProbabilityMeasure μ₀]
    [SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ H) μ₀]
    (L : Submodule ℝ (Fin 3 → ℝ)) (hL_dim : Module.finrank ℝ L = 1)
    (hL_inv : ∀ h ∈ H, L.map (Matrix.mulVecLin (adSL2Rep h).val) = L) : False := by
  have hL_ne : L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL_dim; norm_num at hL_dim
  obtain ⟨u, huL, hu_ne⟩ : ∃ u ∈ L, u ≠ 0 := by
    by_contra h; push Not at h; exact hL_ne (eq_bot_iff.mpr fun w hw ↦ h w hw)
  let p₀ : ProjSpace 3 := projOfVec u hu_ne
  have hp₀_fix : ∀ h ∈ H, glProjAct (adSL2Rep h) p₀ = p₀ := fun h hh ↦ by
    have hhu_ne : (adSL2Rep h).val.mulVec u ≠ 0 := fun h0 ↦ hu_ne <| by
      have := congrArg (adSL2Rep h)⁻¹.val.mulVec h0
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have hhuL : (adSL2Rep h).val.mulVec u ∈ L := by rw [← hL_inv h hh]; exact ⟨u, huL, rfl⟩
    have hspan : Submodule.span ℝ {u} = L :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr huL))
        (by rw [finrank_span_singleton hu_ne, hL_dim])
    rw [← hspan, Submodule.mem_span_singleton] at hhuL
    obtain ⟨c, hc⟩ := hhuL
    have hc_ne : c ≠ 0 := fun h0 ↦ hhu_ne (by rw [← hc, h0, zero_smul])
    rw [glProjAct_projOfVec (adSL2Rep h) hu_ne hhu_ne, projOfVec_eq_iff]
    exact ⟨c⁻¹, inv_ne_zero hc_ne, by rw [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩
  let Φ : SL(2, ℝ) ⧸ H → ProjSpace 3 :=
    Quotient.lift (fun g : SL(2, ℝ) ↦ glProjAct (adSL2Rep g) p₀) fun a b hab ↦ by
      calc glProjAct (adSL2Rep a) p₀
          = glProjAct (adSL2Rep a) (glProjAct (adSL2Rep (a⁻¹ * b)) p₀) := by
              rw [hp₀_fix _ (QuotientGroup.leftRel_apply.mp hab)]
        _ = glProjAct (adSL2Rep a * adSL2Rep (a⁻¹ * b)) p₀ := (glProjAct_mul _ _ _).symm
        _ = glProjAct (adSL2Rep (a * (a⁻¹ * b))) p₀ := by rw [← map_mul]
        _ = glProjAct (adSL2Rep b) p₀ := by rw [mul_inv_cancel_left]
  have hΦ_cont : Continuous Φ :=
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr <|
      continuous_glProjAct.comp (adSL2Rep.continuous.prodMk continuous_const)
  have hΦ_equiv (g : SL(2, ℝ)) (x : SL(2, ℝ) ⧸ H) :
      Φ (g • x) = glProjAct (adSL2Rep g) (Φ x) := by
    induction x using QuotientGroup.induction_on with | H a =>
    change glProjAct (adSL2Rep (g * a)) p₀ = glProjAct (adSL2Rep g) (glProjAct (adSL2Rep a) p₀)
    rw [map_mul, glProjAct_mul]
  let ν : Measure (ProjSpace 3) := Measure.map Φ μ₀
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hΦ_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_inv (g : SL(2, ℝ)) : Measure.map (glProjAct (adSL2Rep g)) ν = ν := by
    have hact_meas : Measurable (glProjAct (adSL2Rep g)) :=
      (continuous_glProjAct.comp (continuous_const.prodMk continuous_id)).measurable
    rw [show ν = Measure.map Φ μ₀ from rfl, Measure.map_map hact_meas hΦ_cont.measurable,
      show glProjAct (adSL2Rep g) ∘ Φ = Φ ∘ (g • ·) from funext fun x ↦ (hΦ_equiv g x).symm,
      ← Measure.map_map hΦ_cont.measurable (continuous_const_smul g).measurable]
    congr 1; ext s hs
    rw [Measure.map_apply (continuous_const_smul g).measurable hs,
      MeasureTheory.measure_preimage_smul]
  exact not_exists_adSL2Rep_invariant_probMeasure_projSpace ⟨ν, hν_prob, hν_inv⟩

section LieAlgebraReduction

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma exp_smul_nilpotent {A : Matrix (Fin 2) (Fin 2) ℝ} (hsq : A ^ 2 = 0) (t : ℝ) :
    NormedSpace.exp (t • A) = 1 + t • A := by
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ ?_]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
    rw [smul_pow, pow_add A, hsq, zero_mul, smul_zero, smul_zero]

private lemma exp_smul_e01 (t : ℝ) :
    NormedSpace.exp (t • ((TauCeti.slFinTwoEquivFun ℝ).symm ![1, 0, 0]).val) =
      (sl2UpperHorocycle t : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [exp_smul_nilpotent
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply])]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma exp_smul_e10 (t : ℝ) :
    NormedSpace.exp (t • ((TauCeti.slFinTwoEquivFun ℝ).symm ![0, 1, 0]).val) =
      (sl2LowerHorocycle t : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [exp_smul_nilpotent
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply])]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma exists_lieSubmodule_of_closed_sl2 {H : Subgroup SL(2, ℝ)}
    (hH : IsClosed (H : Set SL(2, ℝ))) :
    ∃ 𝔥 : Submodule ℝ (Fin 3 → ℝ),
      (∀ h ∈ H, 𝔥.map (Matrix.mulVecLin (adSL2Rep h).val) = 𝔥) ∧
      (𝔥 = ⊥ → DiscreteTopology H) ∧
      (𝔥 = ⊤ → H = ⊤) := by
  let IGL := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
  let eGL := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)
  let H_GL : Subgroup (GL (Fin 2) ℝ) := H.map Matrix.SpecialLinearGroup.toGL
  have hH_GL_closed : IsClosed (H_GL : Set (GL (Fin 2) ℝ)) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_toGL.isClosedMap _ hH
  let 𝔨 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := IGL) H_GL
  have h𝔨_le_sl : ∀ Z ∈ 𝔨, eGL Z ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := fun Z hZ ↦ by
    have hmono := TauCeti.Lie.lieSubalgebraOfSubgroup_mono (I := IGL) (K := H_GL)
      (K' := (Matrix.SpecialLinearGroup.toGL : SL(2, ℝ) →* GL (Fin 2) ℝ).range)
      (by rintro _ ⟨g, _, rfl⟩; exact ⟨g, rfl⟩)
    exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl
      (n := Fin 2) (𝕂 := ℝ) (eGL Z)).mp ((eGL.symm_apply_apply Z).symm ▸ hmono hZ)
  let 𝔥 : Submodule ℝ (Fin 3 → ℝ) :=
    (𝔨.toSubmodule.comap (eGL.symm.toLinearEquiv.toLinearMap.comp
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ).incl.toLinearMap)).map
        (TauCeti.slFinTwoEquivFun ℝ).toLinearMap
  have hmem_𝔥 (v : Fin 3 → ℝ) :
      v ∈ 𝔥 ↔ eGL.symm ((TauCeti.slFinTwoEquivFun ℝ).symm v).val ∈ 𝔨 := by
    simp only [𝔥, Submodule.mem_map, Submodule.mem_comap, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LieSubalgebra.mem_toSubmodule]
    exact ⟨by rintro ⟨X, hX, rfl⟩; rwa [LinearEquiv.symm_apply_apply],
      fun hv ↦ ⟨(TauCeti.slFinTwoEquivFun ℝ).symm v, hv,
        (TauCeti.slFinTwoEquivFun ℝ).apply_symm_apply v⟩⟩
  refine ⟨𝔥, fun h hh ↦ ?_, fun h𝔥_bot ↦ ?_, fun h𝔥_top ↦ ?_⟩
  · have hlin_inj : Function.Injective (Matrix.mulVecLin (adSL2Rep h).val) := fun v₁ v₂ hv ↦ by
      have := congrArg (adSL2Rep h)⁻¹.val.mulVec hv
      simpa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul] using this
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (Submodule.equivMapOfInjective (Matrix.mulVecLin (adSL2Rep h).val) hlin_inj 𝔥).finrank_eq.symm
    rintro _ ⟨v, hv, rfl⟩
    have hv' : eGL.symm ((TauCeti.slFinTwoEquivFun ℝ).symm v).val ∈ 𝔨 := (hmem_𝔥 v).mp hv
    rw [Matrix.mulVecLin_apply, hmem_𝔥]
    let X := (TauCeti.slFinTwoEquivFun ℝ).symm v
    have hconj : (adSL2Rep h).val.mulVec v =
        TauCeti.slFinTwoEquivFun ℝ ⟨h.val * X.val * h⁻¹.val, sl2_conj_mem_sl h X⟩ := by
      rw [← (TauCeti.slFinTwoEquivFun ℝ).apply_symm_apply v, adSL2Rep_mulVec_slFinTwoEquivFun]
    rw [hconj, LinearEquiv.symm_apply_apply]
    have hh_norm : h.toGL ∈ Subgroup.normalizer (H_GL : Set (GL (Fin 2) ℝ)) :=
      Subgroup.le_normalizer ⟨h, hh, rfl⟩
    have had := TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (I := IGL) hh_norm hv'
    have heq_ad : TauCeti.Lie.Ad (I := IGL) h.toGL (eGL.symm X.val) =
        eGL.symm (h.val * X.val * h⁻¹.val) := by
      refine eGL.toLinearEquiv.injective ?_
      change eGL (TauCeti.Lie.Ad (I := IGL) h.toGL (eGL.symm X.val)) =
        eGL (eGL.symm (h.val * X.val * h⁻¹.val))
      rw [eGL.apply_symm_apply]; dsimp only [eGL]
      rw [TauCeti.Lie.unitsLieAlgebraLieEquiv_apply, TauCeti.Lie.unitsLieAlgebraEquiv_Ad,
        ← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply, LieEquiv.apply_symm_apply]
      rw [show ((h.toGL⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = h⁻¹.val by
        rw [← map_inv]; rfl]; rfl
    rwa [← heq_ad]
  · have h𝔨_bot : 𝔨 = ⊥ := eq_bot_iff.mpr fun Z hZ ↦ by
      rw [LieSubalgebra.mem_bot]
      let X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := ⟨eGL Z, h𝔨_le_sl Z hZ⟩
      have hv_mem : TauCeti.slFinTwoEquivFun ℝ X ∈ 𝔥 := by
        rw [hmem_𝔥, LinearEquiv.symm_apply_apply]; simpa [X] using hZ
      rw [h𝔥_bot, Submodule.mem_bot] at hv_mem
      have heZ0 : eGL Z = 0 :=
        congrArg Subtype.val ((TauCeti.slFinTwoEquivFun ℝ).injective
          (hv_mem.trans (TauCeti.slFinTwoEquivFun ℝ).map_zero.symm))
      exact eGL.injective (heZ0.trans eGL.map_zero.symm)
    have hH_GL_disc : DiscreteTopology H_GL :=
      (TauCeti.Lie.discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot
        (I := IGL) hH_GL_closed).mpr h𝔨_bot
    let eH : H ≃ₜ H_GL :=
      { toFun := fun g ↦ ⟨g.val.toGL, g.val, g.property, rfl⟩
        invFun := fun u ↦
          ⟨⟨u.val.val, by obtain ⟨g, _, hg⟩ := u.property; rw [← hg]; exact g.property⟩,
            by obtain ⟨g, hg, hge⟩ := u.property
               have heqg : (⟨u.val.val, by rw [← hge]; exact g.property⟩ : SL(2, ℝ)) = g :=
                 Subtype.ext (congrArg Units.val hge).symm
               exact heqg.symm ▸ hg⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
        continuous_toFun :=
          (Matrix.SpecialLinearGroup.continuous_toGL.comp continuous_subtypeVal).subtype_mk _
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact (Units.continuous_val.comp continuous_subtypeVal).subtype_mk _ }
    exact eH.symm.discreteTopology
  · have hmem_exp (v : Fin 3 → ℝ) (g : SL(2, ℝ)) (s : ℝ)
        (hexp : NormedSpace.exp (s • ((TauCeti.slFinTwoEquivFun ℝ).symm v).val) = g.val) :
        g ∈ H := by
      have hv : v ∈ 𝔥 := h𝔥_top ▸ Submodule.mem_top
      rw [hmem_𝔥,
        TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff hH_GL_closed] at hv
      obtain ⟨g', hg'H, hge⟩ := hv s
      have heq : g' = g := Subtype.ext <| by
        have hval := congrArg Units.val hge; rwa [TauCeti.expUnit_coe, hexp] at hval
      exact heq ▸ hg'H
    rw [eq_top_iff, ← closure_range_sl2Horocycles_eq_top, Subgroup.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact hmem_exp ![1, 0, 0] (sl2UpperHorocycle s) s (exp_smul_e01 s)
    · exact hmem_exp ![0, 1, 0] (sl2LowerHorocycle s) s (exp_smul_e10 s)

end LieAlgebraReduction

/-- **Borel density dichotomy for closed finite-covolume subgroups of `SL(2, ℝ)`.**
Every closed subgroup $H \le \mathrm{SL}(2, \mathbb{R})$ whose left-coset space
$\mathrm{SL}(2, \mathbb{R}) / H$ carries an $\mathrm{SL}(2, \mathbb{R})$-invariant Borel
probability measure is either discrete or equal to all of $\mathrm{SL}(2, \mathbb{R})$. -/
theorem discrete_or_eq_top_of_closed_smulInvariant_probMeasure_sl2
    {H : Subgroup SL(2, ℝ)} (hH : IsClosed (H : Set SL(2, ℝ)))
    [MeasurableSpace (SL(2, ℝ) ⧸ H)] [BorelSpace (SL(2, ℝ) ⧸ H)]
    (μ₀ : Measure (SL(2, ℝ) ⧸ H)) [IsProbabilityMeasure μ₀]
    [SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ H) μ₀] :
    DiscreteTopology H ∨ H = ⊤ := by
  obtain ⟨𝔥, h𝔥_inv, h𝔥_bot, h𝔥_top⟩ := exists_lieSubmodule_of_closed_sl2 hH
  have hdim_le : Module.finrank ℝ 𝔥 ≤ 3 := (Submodule.finrank_le 𝔥).trans (by simp)
  rcases (show Module.finrank ℝ 𝔥 = 0 ∨ Module.finrank ℝ 𝔥 = 1 ∨
      Module.finrank ℝ 𝔥 = 2 ∨ Module.finrank ℝ 𝔥 = 3 by omega) with h0 | h1 | h2 | h3
  · exact Or.inl (h𝔥_bot (Submodule.finrank_eq_zero.mp h0))
  · exact (not_exists_fixed_line_of_smulInvariant_probMeasure μ₀ 𝔥 h1 h𝔥_inv).elim
  · exfalso
    let L' : Submodule ℝ (Fin 3 → ℝ) :=
      { carrier := {v : Fin 3 → ℝ | ∀ w ∈ 𝔥, sl2TraceForm v w = 0}
        zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun ha hb w hw ↦ by simp [ha w hw, hb w hw]
        smul_mem' := fun _ _ ha w hw ↦ by simp [ha w hw] }
    let ψ : (Fin 3 → ℝ) →ₗ[ℝ] Module.Dual ℝ 𝔥 :=
      { toFun := fun v ↦ (sl2TraceForm v).comp 𝔥.subtype
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    have hkerψ : LinearMap.ker ψ = L' := by ext v; simp [ψ, L', LinearMap.ext_iff]
    have hψ_surj : Function.Surjective ψ := fun f ↦ by
      obtain ⟨f', hf'⟩ := LinearMap.exists_extend f
      have hbij : Function.Bijective
          (sl2TraceForm : (Fin 3 → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin 3 → ℝ)) :=
        ⟨sl2TraceForm_nondegenerate,
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (Subspace.dual_finrank_eq.symm)).mp sl2TraceForm_nondegenerate⟩
      obtain ⟨v, hv⟩ := hbij.2 f'
      refine ⟨v, LinearMap.ext fun w ↦ ?_⟩
      change sl2TraceForm v w.val = f w
      rw [hv]; exact congrArg (fun g : 𝔥 →ₗ[ℝ] ℝ ↦ g w) hf'
    have hL'_dim : Module.finrank ℝ L' = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq, h2, hkerψ]
        at hrn
      have h3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
      omega
    have hL'_inv (h : SL(2, ℝ)) (hh : h ∈ H) :
        L'.map (Matrix.mulVecLin (adSL2Rep h).val) = L' := by
      have hlin_inj : Function.Injective (Matrix.mulVecLin (adSL2Rep h).val) := fun v₁ v₂ hv ↦ by
        have := congrArg (adSL2Rep h)⁻¹.val.mulVec hv
        simpa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul] using this
      refine Submodule.eq_of_le_of_finrank_eq ?_
        (Submodule.equivMapOfInjective (Matrix.mulVecLin (adSL2Rep h).val)
          hlin_inj L').finrank_eq.symm
      rintro _ ⟨v, hv, rfl⟩ w hw
      have hw' : (adSL2Rep h⁻¹).val.mulVec w ∈ 𝔥 := by
        rw [← h𝔥_inv h⁻¹ (H.inv_mem hh)]; exact ⟨w, hw, rfl⟩
      have hinv_eq : (adSL2Rep h).val.mulVec ((adSL2Rep h⁻¹).val.mulVec w) = w := by
        rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, ← map_mul,
          mul_inv_cancel, map_one, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
      calc sl2TraceForm ((adSL2Rep h).val.mulVec v) w
          = sl2TraceForm ((adSL2Rep h).val.mulVec v)
              ((adSL2Rep h).val.mulVec ((adSL2Rep h⁻¹).val.mulVec w)) := by rw [hinv_eq]
        _ = sl2TraceForm v ((adSL2Rep h⁻¹).val.mulVec w) := sl2TraceForm_adSL2Rep h _ _
        _ = 0 := hv _ hw'
    exact not_exists_fixed_line_of_smulInvariant_probMeasure μ₀ L' hL'_dim hL'_inv
  · exact Or.inr (h𝔥_top (Submodule.eq_top_of_finrank_eq (by simpa using h3)))

/-- **Finite-covolume measure lattice dichotomy for closed subgroups of `SL(2, ℝ)`.**
For any left Haar measure `μSL` on $\mathrm{SL}(2, \mathbb{R})$ and any closed subgroup
$H \le \mathrm{SL}(2, \mathbb{R})$ whose quotient $\mathrm{SL}(2, \mathbb{R}) / H$ carries an
$\mathrm{SL}(2, \mathbb{R})$-invariant Borel probability measure, either $H$ is a finite-covolume
measure lattice (`H.IsMeasureLattice μSL`) or $H = \top$. -/
theorem isMeasureLattice_or_eq_top_of_closed_smulInvariant_probMeasure_sl2
    (μSL : Measure SL(2, ℝ)) [μSL.IsHaarMeasure]
    {H : Subgroup SL(2, ℝ)} (hH : IsClosed (H : Set SL(2, ℝ)))
    [MeasurableSpace (SL(2, ℝ) ⧸ H)] [BorelSpace (SL(2, ℝ) ⧸ H)]
    (μ₀ : Measure (SL(2, ℝ) ⧸ H)) [IsProbabilityMeasure μ₀]
    [SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ H) μ₀] :
    H.IsMeasureLattice μSL ∨ H = ⊤ := by
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.locallyCompactSpace_of_finite
  have _ : LocallyCompactSpace SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  have _ : μSL.IsMulRightInvariant := isMulRightInvariant_haar_sl2 μSL
  rcases discrete_or_eq_top_of_closed_smulInvariant_probMeasure_sl2 hH μ₀ with hdisc | htop
  · exact Or.inl (isMeasureLattice_of_discreteTopology_of_smulInvariant_probMeasure μSL μ₀)
  · exact Or.inr htop

end ClosedFiniteCovolumeDichotomy

/-! ### 4. `[Nontrivial]` positive and negative sharpness witnesses -/

section SharpnessWitnesses

/-- **Positive discrete-lattice witness**: for every left Haar measure `μSL` on
$\mathrm{SL}(2, \mathbb{R})$, the arithmetic subgroup $\mathrm{SL}(2, \mathbb{Z})$ is a
finite-covolume measure lattice (`(specialLinearIntSubgroup 2).IsMeasureLattice μSL`). -/
theorem isMeasureLattice_specialLinearIntSubgroup_two
    (μSL : Measure SL(2, ℝ)) [μSL.IsHaarMeasure] :
    (specialLinearIntSubgroup 2).IsMeasureLattice μSL := by
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.locallyCompactSpace_of_finite
  have _ : LocallyCompactSpace SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  obtain ⟨μ₀, hμ₀_haar, hμ₀_reg, hlat₀⟩ :=
    (borelHarishChandra_pglIntLattice_proof (n := 2) (by norm_num)).2
  have _ : DiscreteTopology (specialLinearIntSubgroup 2) := hlat₀.discreteTopology
  have _ : Countable (specialLinearIntSubgroup 2) := hlat₀.countable
  let c : ℝ≥0 := Measure.haarScalarFactor μSL μ₀
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure μSL μ₀
  have hμeq : μSL = c • μ₀ := Measure.isMulLeftInvariant_eq_smul μSL μ₀
  obtain ⟨F, hF⟩ := hlat₀.hasFundamentalDomain.ExistsIsFundamentalDomain
  have hF_sl : IsFundamentalDomain (specialLinearIntSubgroup 2) F μSL :=
    hμeq ▸ hF.mono Measure.smul_absolutelyContinuous
  have hcov_sl : covolume (specialLinearIntSubgroup 2) SL(2, ℝ) μSL = (c : ℝ≥0∞) * μ₀ F := by
    rw [hF_sl.covolume_eq_volume μSL, hμeq, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hF_ne_zero : μ₀ F ≠ 0 := by rw [← hF.covolume_eq_volume μ₀]; exact hlat₀.covolume_ne_zero
  have hF_ne_top : μ₀ F ≠ ⊤ := by rw [← hF.covolume_eq_volume μ₀]; exact hlat₀.covolume_ne_top
  rw [Subgroup.isMeasureLattice_iff]
  exact ⟨inferInstance, inferInstance, ⟨F, hF_sl⟩,
    by rw [hcov_sl]; exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hc_pos.ne') hF_ne_zero,
    by rw [hcov_sl]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hF_ne_top⟩

/-- **Positive full-group witness**: on the one-point quotient $\mathrm{SL}(2, \mathbb{R}) / \top$
equipped with its Borel $\sigma$-algebra, the Dirac probability measure is
$\mathrm{SL}(2, \mathbb{R})$-invariant. -/
theorem exists_smulInvariant_probMeasure_quotient_top_sl2 :
    ∃ μ₀ : @Measure (SL(2, ℝ) ⧸ (⊤ : Subgroup SL(2, ℝ))) (borel _),
      @IsProbabilityMeasure _ (borel _) μ₀ ∧
        @SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ (⊤ : Subgroup SL(2, ℝ))) _ (borel _) μ₀ := by
  let _ : MeasurableSpace (SL(2, ℝ) ⧸ (⊤ : Subgroup SL(2, ℝ))) := borel _
  have _ : BorelSpace (SL(2, ℝ) ⧸ (⊤ : Subgroup SL(2, ℝ))) := ⟨rfl⟩
  let x₀ : SL(2, ℝ) ⧸ (⊤ : Subgroup SL(2, ℝ)) := QuotientGroup.mk 1
  have hsub : Subsingleton (SL(2, ℝ) ⧸ (⊤ : Subgroup SL(2, ℝ))) :=
    ⟨fun a b ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective b
      exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  refine ⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure, ⟨fun g s hs ↦ ?_⟩⟩
  rw [Measure.dirac_apply' _ (hs.preimage (continuous_const_smul g).measurable),
    Measure.dirac_apply' _ hs]
  have hiff : x₀ ∈ (g • ·) ⁻¹' s ↔ x₀ ∈ s := by simp
  by_cases hx : x₀ ∈ s
  · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]

/-- The connected upper-triangular parabolic subgroup `upperParabolicSubgroup ≤ SL(2, ℝ)` is not
discrete. -/
theorem not_discreteTopology_upperParabolicSubgroup :
    ¬ DiscreteTopology upperParabolicSubgroup := fun hdisc ↦ by
  let γ : ℝ → upperParabolicSubgroup := fun t ↦
    ⟨sl2Geodesic t, sl2Geodesic_mem_upperParabolicSubgroup t⟩
  have hpre_open : IsOpen (γ ⁻¹' {(1 : upperParabolicSubgroup)}) :=
    (isOpen_discrete _).preimage (continuous_sl2Geodesic.subtype_mk _)
  have hpre_eq : γ ⁻¹' {(1 : upperParabolicSubgroup)} = {0} := by
    ext t; simp only [mem_preimage, mem_singleton_iff, γ]
    refine ⟨fun h ↦ Real.exp_injective (by
        simpa using congrArg (fun M : upperParabolicSubgroup ↦ M.val.val 0 0) h),
      fun h ↦ Subtype.ext (by simp [h])⟩
  rw [hpre_eq] at hpre_open
  exact absurd (IsClopen.eq_univ ⟨isClosed_singleton, hpre_open⟩ ⟨0, rfl⟩)
    (fun h ↦ by have : (1 : ℝ) ∈ ({0} : Set ℝ) := h ▸ mem_univ (1 : ℝ); norm_num at this)

/-- The connected upper-triangular parabolic subgroup `upperParabolicSubgroup` is a proper subgroup
of `SL(2, ℝ)`. -/
theorem upperParabolicSubgroup_ne_top : upperParabolicSubgroup ≠ ⊤ := fun htop ↦ by
  have h10 : (sl2LowerHorocycle 1).val 1 0 = 0 :=
    (mem_upperParabolicSubgroup_iff.mp (htop ▸ Subgroup.mem_top _)).1
  simp at h10

/-- **Negative sharpness witness**: the closed, non-discrete, proper subgroup
`upperParabolicSubgroup ≤ SL(2, ℝ)` carries no $\mathrm{SL}(2, \mathbb{R})$-invariant Borel
probability measure on `SL(2, ℝ) ⧸ upperParabolicSubgroup`. -/
theorem not_exists_smulInvariant_probMeasure_quotient_upperParabolicSubgroup :
    ¬ ∃ (μ₀ : @Measure (SL(2, ℝ) ⧸ upperParabolicSubgroup) (borel _)),
      @IsProbabilityMeasure _ (borel _) μ₀ ∧
        @SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ upperParabolicSubgroup) _ (borel _) μ₀ := by
  let _ : MeasurableSpace (SL(2, ℝ) ⧸ upperParabolicSubgroup) := borel _
  have _ : BorelSpace (SL(2, ℝ) ⧸ upperParabolicSubgroup) := ⟨rfl⟩
  rintro ⟨μ₀, hprob, hinv⟩
  rcases discrete_or_eq_top_of_closed_smulInvariant_probMeasure_sl2
      isClosed_upperParabolicSubgroup μ₀ with hdisc | htop
  · exact not_discreteTopology_upperParabolicSubgroup hdisc
  · exact upperParabolicSubgroup_ne_top htop

end SharpnessWitnesses

end Dynamics
