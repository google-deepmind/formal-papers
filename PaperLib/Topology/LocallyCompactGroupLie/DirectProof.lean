module

public import PaperLib.Topology.LocallyCompactGroupLie.OperatorDisintegration

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Order.Filter.CountablyGenerated
import TauCeti.Analysis.CStarAlgebra.Action.Convolution.ApproximateUnit
import TauCeti.Analysis.CStarAlgebra.Action.Convolution.Multiplier
import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Normed
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Mautner–Segal Direct-Integral Decomposition Proof

This module proves the Mautner–Segal direct-integral decomposition theorem for strongly continuous
unitary representations of second-countable locally compact Hausdorff groups on separable
nontrivial Hilbert spaces, assembling:

- Zorn maximal abelian subalgebra selection (`MaximalAbelian`),
- Spectral direct-integral diagonalization on a Polish standard Borel coordinate bundle
  (`AbelianSpectrum`, `CoordinateBundle`),
- Commutant disintegration and Jankov–von Neumann measurable selection for almost-everywhere
  irreducibility (`OperatorDisintegration`),
- Disintegration of the twisted $L^1$ convolution algebra and strong-operator reconstruction of
  the unitary fiber group representations $\rho_x$.
-/

public section

open Filter Set TopologicalSpace MeasureTheory
open scoped Topology CompactlySupported InnerProductSpace ComplexOrder ENNReal

universe u v

namespace ContRepresentation

section RationalSubalgebra

private def qToC (p : ℚ × ℚ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma exists_seq_qToC_tendsto (z : ℂ) :
    ∃ p : ℕ → ℚ × ℚ, Tendsto (fun k : ℕ ↦ qToC (p k)) atTop (𝓝 z) := by
  have hex (r : ℝ) : ∃ q : ℕ → ℚ, Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 r) := by
    have h1 (k : ℕ) : ∃ q : ℚ, r < q ∧ (q : ℝ) < r + 1 / (k + 1 : ℝ) :=
      exists_rat_btwn (lt_add_of_pos_right r (by positivity))
    choose q hq1 hq2 using h1
    refine ⟨q, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hq1 k))]
    have hle : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) := by gcongr
    linarith [hq2 k]
  obtain ⟨qr, hqr⟩ := hex z.re
  obtain ⟨qi, hqi⟩ := hex z.im
  refine ⟨fun k ↦ (qr k, qi k), ?_⟩
  have h1 : Tendsto (fun k ↦ (qr k : ℂ)) atTop (𝓝 (z.re : ℂ)) :=
    (Complex.continuous_ofReal.tendsto z.re).comp hqr
  have h2 : Tendsto (fun k ↦ (qi k : ℂ) * Complex.I) atTop (𝓝 ((z.im : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto z.im).comp hqi).mul tendsto_const_nhds
  simpa only [qToC, Complex.re_add_im] using h1.add h2

private def ratAlgLayer {R : Type*} [NonUnitalRing R] [Module ℂ R] (S : Set R) : Set R :=
  S ∪ {0} ∪ ((fun p : R × R ↦ p.1 + p.2) '' (S ×ˢ S)) ∪
    ((fun p : R × R ↦ p.1 * p.2) '' (S ×ˢ S)) ∪
    ((fun p : (ℚ × ℚ) × R ↦ qToC p.1 • p.2) '' (Set.univ ×ˢ S))

private def ratAlg {R : Type*} [NonUnitalRing R] [Module ℂ R] (S : Set R) : Set R :=
  ⋃ n : ℕ, (ratAlgLayer^[n]) S

private lemma subset_ratAlgLayer {R : Type*} [NonUnitalRing R] [Module ℂ R] (S : Set R) :
    S ⊆ ratAlgLayer S :=
  subset_union_left.trans <| subset_union_left.trans <| subset_union_left.trans subset_union_left

private lemma ratAlgLayer_mono {R : Type*} [NonUnitalRing R] [Module ℂ R] {S T : Set R}
    (h : S ⊆ T) : ratAlgLayer S ⊆ ratAlgLayer T := by
  intro x hx
  rcases hx with (((hx | hx) | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩) | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩) |
    ⟨⟨p, a⟩, ⟨_, ha⟩, rfl⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (h hx))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  · exact Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨h ha, h hb⟩, rfl⟩))
  · exact Or.inl (Or.inr ⟨(a, b), ⟨h ha, h hb⟩, rfl⟩)
  · exact Or.inr ⟨(p, a), ⟨Set.mem_univ p, h ha⟩, rfl⟩

private lemma ratAlgLayer_iter_mono {R : Type*} [NonUnitalRing R] [Module ℂ R] (S : Set R)
    {m n : ℕ} (h : m ≤ n) : (ratAlgLayer^[m]) S ⊆ (ratAlgLayer^[n]) S := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact subset_ratAlgLayer _)

private lemma countable_ratAlg {R : Type*} [NonUnitalRing R] [Module ℂ R] {S : Set R}
    (hS : S.Countable) : (ratAlg S).Countable := by
  have hlayer (T : Set R) (hT : T.Countable) : (ratAlgLayer T).Countable :=
    ((((hT.union (Set.countable_singleton 0)).union ((hT.prod hT).image _)).union
      ((hT.prod hT).image _)).union ((Set.countable_univ.prod hT).image _))
  refine Set.countable_iUnion fun n ↦ ?_
  induction n with
  | zero => exact hS
  | succ n ih => rw [Function.iterate_succ_apply']; exact hlayer _ ih

private lemma subset_ratAlg {R : Type*} [NonUnitalRing R] [Module ℂ R] (S : Set R) :
    S ⊆ ratAlg S := Set.subset_iUnion (fun n ↦ (ratAlgLayer^[n]) S) 0

private lemma zero_mem_ratAlg {R : Type*} [NonUnitalRing R] [Module ℂ R] (S : Set R) :
    (0 : R) ∈ ratAlg S :=
  Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inr rfl)))⟩

private lemma add_mem_ratAlg {R : Type*} [NonUnitalRing R] [Module ℂ R] {S : Set R}
    {x y : R} (hx : x ∈ ratAlg S) (hy : y ∈ ratAlg S) : x + y ∈ ratAlg S := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inl (Or.inl (Or.inr ⟨(x, y),
    ⟨ratAlgLayer_iter_mono S (le_max_left m n) hm,
     ratAlgLayer_iter_mono S (le_max_right m n) hn⟩, rfl⟩))

private lemma mul_mem_ratAlg {R : Type*} [NonUnitalRing R] [Module ℂ R] {S : Set R}
    {x y : R} (hx : x ∈ ratAlg S) (hy : y ∈ ratAlg S) : x * y ∈ ratAlg S := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inl (Or.inr ⟨(x, y),
    ⟨ratAlgLayer_iter_mono S (le_max_left m n) hm,
     ratAlgLayer_iter_mono S (le_max_right m n) hn⟩, rfl⟩)

private lemma qsmul_mem_ratAlg {R : Type*} [NonUnitalRing R] [Module ℂ R] {S : Set R}
    (p : ℚ × ℚ) {x : R} (hx : x ∈ ratAlg S) : qToC p • x ∈ ratAlg S := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inr ⟨(p, x), ⟨Set.mem_univ p, hm⟩, rfl⟩

end RationalSubalgebra

section ConvolutionSetup

open TauCeti.CStarAction

private def scalarCovariant {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ G V) (hπ : π.IsUnitary)
    (hcont : ∀ v : V, Continuous fun g : G ↦ π g v) :
    CovariantRepresentation (TauCeti.CStarAction.trivial (G := G) (A := ℂ)) V where
  coefficient :=
    { toFun := fun z ↦ z • ContinuousLinearMap.id ℂ V
      map_zero' := zero_smul ℂ _
      map_add' := fun x y ↦ add_smul x y _
      map_mul' := fun x y ↦ ContinuousLinearMap.ext fun v ↦ mul_smul x y v
      map_smul' := fun c x ↦ ContinuousLinearMap.ext fun v ↦ mul_smul c x v
      map_star' := fun x ↦ by
        change star x • (1 : V →L[ℂ] V) = star (x • (1 : V →L[ℂ] V))
        rw [star_smul, star_one] }
  group := π
  isUnitary := hπ
  continuous_orbit := hcont
  covariance := fun g a v ↦ by
    rw [TauCeti.CStarAction.trivial_apply]
    exact (π g).map_smul a v

private lemma exists_countable_approxId
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary)
    (hcont : ∀ v : V, Continuous fun g : G ↦ π g v) :
    ∃ u : ℕ →
        ConvolutionAlgebra (TauCeti.CStarAction.trivial (G := G) (A := ℂ))
          (Measure.haar : Measure G),
      (∀ k : ℕ, ‖u k‖ = 1) ∧
      (∀ f : ConvolutionAlgebra (TauCeti.CStarAction.trivial (G := G) (A := ℂ))
          (Measure.haar : Measure G),
        Tendsto (fun k : ℕ ↦ u k * f) atTop (𝓝 f)) ∧
      (∀ v : V, Tendsto (fun k : ℕ ↦
        (scalarCovariant π hπ hcont).integratedOperatorCLM (Measure.haar : Measure G) (u k) v)
        atTop (𝓝 v)) := by
  let μ : Measure G := Measure.haar
  let α := TauCeti.CStarAction.trivial (G := G) (A := ℂ)
  let P := scalarCovariant π hπ hcont
  obtain ⟨B, hB_basis, hB_anti⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have hpeak (k : ℕ) :
      ∃ φ : C_c(G, ℝ), 0 ≤ φ ∧ tsupport φ ⊆ B k ∧ ∫ g, φ g ∂μ = 1 :=
    TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
      (hB_basis.mem_iff.mpr ⟨k, True.intro, Subset.rfl⟩)
  choose φ hφ_nonneg hφ_supp hφ_int using hpeak
  let u (k : ℕ) : ConvolutionAlgebra α μ := ConvolutionAlgebra.smulRight (φ k) (1 : ℂ)
  have hu_norm (k : ℕ) : ‖u k‖ = 1 := by
    rw [ConvolutionAlgebra.norm_smulRight, norm_one, mul_one]
    have hEq : (fun s : G ↦ |φ k s|) = fun s ↦ φ k s :=
      funext fun s ↦ abs_of_nonneg (hφ_nonneg k s)
    rw [hEq, hφ_int k]
  have hφ_small : Tendsto (fun k : ℕ ↦ tsupport (φ k)) atTop (𝓝 (1 : G)).smallSets := by
    rw [Filter.tendsto_smallSets_iff]
    intro U hU
    obtain ⟨K, -, hKB⟩ := hB_basis.mem_iff.mp hU
    exact Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ (hφ_supp k).trans ((hB_anti hk).trans hKB)⟩
  have hu_mul (f : ConvolutionAlgebra α μ) : Tendsto (fun k : ℕ ↦ u k * f) atTop (𝓝 f) := by
    have hprod := ConvolutionAlgebra.tendsto_smulRight_mul (α := α) (μ := μ)
      (Eventually.of_forall hφ_nonneg) (Eventually.of_forall hφ_int) hφ_small
      (Filter.IsIncreasingApproximateUnit.pure_one ℂ) f
    have hcomp : Tendsto (fun k : ℕ ↦ (k, (1 : ℂ))) atTop (atTop ×ˢ (pure (1 : ℂ))) :=
      tendsto_id.prodMk tendsto_const_pure
    exact hprod.comp hcomp
  have hu_op (v : V) : Tendsto (fun k : ℕ ↦ P.integratedOperatorCLM μ (u k) v) atTop (𝓝 v) := by
    let fL1 (k : ℕ) : G →₁[μ] ℝ :=
      ((φ k).continuous.integrable_of_hasCompactSupport (φ k).hasCompactSupport).toL1 (φ k)
    have hfL1_ae (k : ℕ) : fL1 k =ᵐ[μ] φ k :=
      ((φ k).continuous.integrable_of_hasCompactSupport (φ k).hasCompactSupport).coeFn_toL1
    have hfL1_int (k : ℕ) : ∫ g, fL1 k g ∂μ = 1 :=
      (integral_congr_ae (hfL1_ae k)).trans (hφ_int k)
    have hfL1_norm (k : ℕ) : ‖fL1 k‖ ≤ 1 := by
      rw [L1.norm_eq_integral_norm]
      have hEq : ∫ g, ‖fL1 k g‖ ∂μ = ∫ g, φ k g ∂μ :=
        integral_congr_ae ((hfL1_ae k).mono fun g hg ↦ by
          dsimp only
          rw [hg, Real.norm_of_nonneg (hφ_nonneg k g)])
      rw [hEq, hφ_int k]
    have hfL1_conc : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, ∀ᵐ g ∂μ, g ∉ U → fL1 k g = 0 := by
      intro U hU
      obtain ⟨K, -, hKB⟩ := hB_basis.mem_iff.mp hU
      refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      filter_upwards [hfL1_ae k] with g hg hgU
      rw [hg]
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hgU (hB_anti hk (hφ_supp k hmem) |> hKB)
    have hfL1_asm (k : ℕ) : AEStronglyMeasurable (fun g : G ↦ (fL1 k g : ℝ) • π g v) μ := by
      have hcont_g : Continuous fun g : G ↦ (φ k g : ℝ) • π g v :=
        (φ k).continuous.smul (hcont v)
      exact hcont_g.aestronglyMeasurable.congr
        ((hfL1_ae k).symm.mono fun g hg ↦ by dsimp only; rw [hg])
    have hlim := TauCeti.tendsto_integral_smul_of_tendsto (𝕜 := ℝ) (μ := μ)
      (f := fL1) (C := 1) (x₀ := (1 : G))
      (Eventually.of_forall hfL1_int) (Eventually.of_forall hfL1_norm) hfL1_conc
      (Eventually.of_forall hfL1_asm) (by simpa using (hcont v).tendsto 1)
    refine hlim.congr fun k ↦ ?_
    rw [CovariantRepresentation.integratedOperatorCLM_apply,
      CovariantRepresentation.integratedOperator_apply]
    refine integral_congr_ae ((hfL1_ae k).mono fun g hg ↦ ?_)
    change fL1 k g • π g v = ((u k).ofConv g) • π g v
    rw [ConvolutionAlgebra.ofConv_smulRight_apply, hg, smul_assoc, one_smul]
  exact ⟨u, hu_norm, hu_mul, hu_op⟩

end ConvolutionSetup

section OpFieldAlgebra

private lemma opField_zero {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    (e : ℕ → ∀ x : X, H x) :
    IsBoundedMeasurableOpField e ν (fun _ ↦ (0 : H _ →L[ℂ] H _)) :=
  ⟨fun _ _ ↦ isMeasurableSection_zero e, 0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩

private lemma opField_add {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} {S T : ∀ x : X, H x →L[ℂ] H x}
    (hS : IsBoundedMeasurableOpField e ν S) (hT : IsBoundedMeasurableOpField e ν T) :
    IsBoundedMeasurableOpField e ν (fun x ↦ S x + T x) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hS.2
  obtain ⟨C₂, hC₂0, hC₂⟩ := hT.2
  refine ⟨fun s hs ↦ (hS.1 s hs).add (hT.1 s hs), C₁ + C₂, add_nonneg hC₁0 hC₂0, ?_⟩
  exact hC₁.mp (hC₂.mono fun x hx₂ hx₁ ↦ (norm_add_le _ _).trans (add_le_add hx₁ hx₂))

private lemma opField_sub {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} {S T : ∀ x : X, H x →L[ℂ] H x}
    (hS : IsBoundedMeasurableOpField e ν S) (hT : IsBoundedMeasurableOpField e ν T) :
    IsBoundedMeasurableOpField e ν (fun x ↦ S x - T x) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hS.2
  obtain ⟨C₂, hC₂0, hC₂⟩ := hT.2
  refine ⟨fun s hs ↦ (hS.1 s hs).sub (hT.1 s hs), C₁ + C₂, add_nonneg hC₁0 hC₂0, ?_⟩
  exact hC₁.mp (hC₂.mono fun x hx₂ hx₁ ↦ (norm_sub_le _ _).trans (add_le_add hx₁ hx₂))

private lemma opField_smul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} {T : ∀ x : X, H x →L[ℂ] H x}
    (c : ℂ) (hT : IsBoundedMeasurableOpField e ν T) :
    IsBoundedMeasurableOpField e ν (fun x ↦ c • T x) := by
  obtain ⟨C, hC0, hC⟩ := hT.2
  refine ⟨fun s hs ↦ (hT.1 s hs).smul measurable_const, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC0,
    hC.mono fun x hx ↦ ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg c)

private lemma decomposableOp_zero_eq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (h0 : IsBoundedMeasurableOpField e ν (fun _ ↦ (0 : H _ →L[ℂ] H _))) :
    decomposableOp he ν (fun _ ↦ 0) h0 = 0 := by
  refine ContinuousLinearMap.ext fun a ↦ Quotient.inductionOn a fun s ↦ ?_
  change DirectIntegralL2.mk he ν (fun _ ↦ 0) _ = 0
  rw [← DirectIntegralL2.mk_zero he ν, DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun _ ↦ rfl

private lemma decomposableOp_add_eq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    {S T : ∀ x : X, H x →L[ℂ] H x}
    (hS : IsBoundedMeasurableOpField e ν S) (hT : IsBoundedMeasurableOpField e ν T) :
    decomposableOp he ν (fun x ↦ S x + T x) (opField_add hS hT) =
      decomposableOp he ν S hS + decomposableOp he ν T hT := by
  refine ContinuousLinearMap.ext fun a ↦ Quotient.inductionOn a fun s ↦ ?_
  change DirectIntegralL2.mk he ν (fun x ↦ S x (s.val x) + T x (s.val x)) _ =
    DirectIntegralL2.mk he ν (fun x ↦ S x (s.val x)) _ +
      DirectIntegralL2.mk he ν (fun x ↦ T x (s.val x)) _
  rw [DirectIntegralL2.mk_add]
  exact DirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)

private lemma decomposableOp_sub_eq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    {S T : ∀ x : X, H x →L[ℂ] H x}
    (hS : IsBoundedMeasurableOpField e ν S) (hT : IsBoundedMeasurableOpField e ν T) :
    decomposableOp he ν (fun x ↦ S x - T x) (opField_sub hS hT) =
      decomposableOp he ν S hS - decomposableOp he ν T hT := by
  refine ContinuousLinearMap.ext fun a ↦ Quotient.inductionOn a fun s ↦ ?_
  change DirectIntegralL2.mk he ν (fun x ↦ S x (s.val x) - T x (s.val x)) _ =
    DirectIntegralL2.mk he ν (fun x ↦ S x (s.val x)) _ -
      DirectIntegralL2.mk he ν (fun x ↦ T x (s.val x)) _
  rw [DirectIntegralL2.mk_sub]
  exact DirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)

private lemma decomposableOp_smul_eq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (c : ℂ) {T : ∀ x : X, H x →L[ℂ] H x} (hT : IsBoundedMeasurableOpField e ν T) :
    decomposableOp he ν (fun x ↦ c • T x) (opField_smul c hT) =
      c • decomposableOp he ν T hT := by
  refine ContinuousLinearMap.ext fun a ↦ Quotient.inductionOn a fun s ↦ ?_
  change DirectIntegralL2.mk he ν (fun x ↦ c • T x (s.val x)) _ =
    c • DirectIntegralL2.mk he ν (fun x ↦ T x (s.val x)) _
  rw [DirectIntegralL2.mk_smul]
  exact DirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)

end OpFieldAlgebra

section MainTheorem

open TauCeti.CStarAction

private lemma disintegrate_convolution_algebra
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary)
    (hcont : ∀ v : V, Continuous fun g : G ↦ π g v)
    {A : VonNeumannAlgebra V}
    (hA_le_M : A ≤ (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : V →L[ℂ] V))).commutant)
    {X : Type u} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {E : ℕ → Set X} (hE : ∀ n : ℕ, MeasurableSet (E n))
    (U : V ≃ₗᵢ[ℂ] DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν)
    (hdiag_mem : ∀ (φ : X → ℂ) (hφ : Measurable φ)
      (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        diagMulOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν φ hφ hbd ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap ∈ A) :
    ∃ (Gset : Set X)
      (Φx : ∀ x : X,
        ConvolutionAlgebra (TauCeti.CStarAction.trivial (G := G) (A := ℂ))
          (Measure.haar : Measure G) →
          FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x)
      (uj : ℕ → ConvolutionAlgebra (TauCeti.CStarAction.trivial (G := G) (A := ℂ))
          (Measure.haar : Measure G)),
      MeasurableSet Gset ∧ (∀ᵐ x ∂ν, x ∈ Gset) ∧
      (∀ x f, ‖Φx x f‖ ≤ ‖f‖) ∧
      (∀ {x}, x ∈ Gset → ∀ f g, Φx x (f - g) = Φx x f - Φx x g) ∧
      (∀ {x}, x ∈ Gset → ∀ f g, Φx x (f * g) = (Φx x f).comp (Φx x g)) ∧
      (∀ f, IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν (fun x ↦ Φx x f)) ∧
      (∀ (f : ConvolutionAlgebra (TauCeti.CStarAction.trivial (G := G) (A := ℂ))
          (Measure.haar : Measure G))
        (hfield : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν (fun x ↦ Φx x f)) (v : V),
        U ((scalarCovariant π hπ hcont).integratedOperatorCLM (Measure.haar : Measure G) f v) =
          decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν
            (fun x ↦ Φx x f) hfield (U v)) ∧
      (∀ j, ‖uj j‖ = 1) ∧
      (∀ f, Tendsto (fun j : ℕ ↦ uj j * f) atTop (𝓝 f)) ∧
      (∀ v : V, Tendsto (fun j : ℕ ↦
        (scalarCovariant π hπ hcont).integratedOperatorCLM (Measure.haar : Measure G) (uj j) v)
        atTop (𝓝 v)) ∧
      (∀ {x}, x ∈ Gset → ∀ m : ℕ,
        Tendsto (fun j : ℕ ↦ Φx x (uj j) (fiberBasis.{u, v} E m x)) atTop
          (𝓝 (fiberBasis.{u, v} E m x))) := by
  classical
  let μ : Measure G := Measure.haar
  let α := TauCeti.CStarAction.trivial (G := G) (A := ℂ)
  let P := scalarCovariant π hπ hcont
  let Φ : ConvolutionAlgebra α μ →L[ℂ] (V →L[ℂ] V) := P.integratedOperatorCLM μ
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  have hΦ_norm (f : ConvolutionAlgebra α μ) : ‖Φ f‖ ≤ ‖f‖ := by
    calc ‖Φ f‖ ≤ ‖Φ‖ * ‖f‖ := Φ.le_opNorm f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (P.norm_integratedOperatorCLM_le μ) (norm_nonneg _)
      _ = ‖f‖ := one_mul _
  have hΦ_mul (f g : ConvolutionAlgebra α μ) : Φ (f * g) = Φ f * Φ g := by
    simpa only [Φ, CovariantRepresentation.integratedNonUnitalAlgHom_apply,
      CovariantRepresentation.integratedOperatorCLM_apply] using
      (P.integratedNonUnitalAlgHom μ).map_mul f g
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hsc_conv : SecondCountableTopology (ConvolutionAlgebra α μ) :=
    (Isometry.isUniformInducing (ConvolutionAlgebra.toL1LI α μ).isometry).isInducing
      |>.secondCountableTopology
  have : SeparableSpace (ConvolutionAlgebra α μ) :=
    @TopologicalSpace.SecondCountableTopology.to_separableSpace _ _ hsc_conv
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq (ConvolutionAlgebra α μ)
  obtain ⟨u, hu_norm, hu_mul, hu_op⟩ := exists_countable_approxId hπ hcont
  have hΦ_comm (f : ConvolutionAlgebra α μ) : Φ f ∈ A.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro a ha
    have haM := hA_le_M ha
    have ha_comm_g (g : G) : a * (π g : V →L[ℂ] V) = (π g : V →L[ℂ] V) * a := by
      have hg_mem : (π g : V →L[ℂ] V) ∈
          VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : V →L[ℂ] V)) :=
        VonNeumannAlgebra.subset_adjoin _ ⟨g, rfl⟩
      exact (VonNeumannAlgebra.mem_commutant_iff.mp haM) _ hg_mem |>.symm
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change a (Φ f v) = Φ f (a v)
    simp only [Φ, CovariantRepresentation.integratedOperatorCLM_apply,
      CovariantRepresentation.integratedOperator_apply]
    rw [← a.integral_comp_comm (P.integrable_integrand μ f.ofConv v)]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    change a (f.ofConv g • π g v) = f.ofConv g • π g (a v)
    rw [map_smul]
    exact congrArg (f.ofConv g • ·) (congrArg (· v) (ha_comm_g g))
  let gen : Set (ConvolutionAlgebra α μ) := Set.range d ∪ Set.range u
  have hgen_count : gen.Countable := (Set.countable_range d).union (Set.countable_range u)
  let S0 : Type u := { f : ConvolutionAlgebra α μ // f ∈ ratAlg gen }
  have hS0_count : Countable S0 := (countable_ratAlg hgen_count).to_subtype
  have hS0_dense : ∀ f : ConvolutionAlgebra α μ,
      ∃ a : ℕ → S0, Tendsto (fun k : ℕ ↦ (a k).val) atTop (𝓝 f) := by
    intro f
    have hmem : f ∈ closure (Set.range d) := hd_dense f
    rw [mem_closure_iff_seq_limit] at hmem
    obtain ⟨w, hw_mem, hw_lim⟩ := hmem
    refine ⟨fun k ↦ ⟨w k, subset_ratAlg gen (Or.inl (hw_mem k))⟩, hw_lim⟩
  choose seq hseq_lim using hS0_dense
  let sZero : S0 := ⟨0, zero_mem_ratAlg gen⟩
  let sAdd (a b : S0) : S0 := ⟨a.val + b.val, add_mem_ratAlg a.property b.property⟩
  let sMul (a b : S0) : S0 := ⟨a.val * b.val, mul_mem_ratAlg a.property b.property⟩
  let sQSmul (p : ℚ × ℚ) (a : S0) : S0 := ⟨qToC p • a.val, qsmul_mem_ratAlg p a.property⟩
  let sU (k : ℕ) : S0 := ⟨u k, subset_ratAlg gen (Or.inr ⟨k, rfl⟩)⟩
  have hdis (a : S0) :
      ∃ (Tf : ∀ x : X, FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x)
        (hTf : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν Tf),
        (∀ x : X, ‖Tf x‖ ≤ ‖a.val‖) ∧
        ∀ v : V, U (Φ a.val v) = decomposableOp he ν Tf hTf (U v) := by
    obtain ⟨Tf, hTf, hnorm, hinter⟩ :=
      exists_decomposableOp_of_mem_commutant hE U hdiag_mem (hΦ_comm a.val)
    exact ⟨Tf, hTf, fun x ↦ (hnorm x).trans (hΦ_norm a.val), hinter⟩
  choose Tf hTf_field hTf_norm hTf_inter using hdis
  have hTf_zero_ae : ∀ᵐ x ∂ν, Tf sZero x = 0 := by
    refine ae_eq_of_decomposableOp_eq hE (hTf_field sZero)
      (opField_zero (fiberBasis.{u, v} E)) ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h1 := hTf_inter sZero (U.symm w)
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    change decomposableOp he ν (Tf sZero) (hTf_field sZero) w =
      decomposableOp he ν (fun _ ↦ 0) (opField_zero _) w
    rw [← h1, decomposableOp_zero_eq]
    simp [sZero]
  have hTf_add_ae (a b : S0) : ∀ᵐ x ∂ν, Tf (sAdd a b) x = Tf a x + Tf b x := by
    refine ae_eq_of_decomposableOp_eq hE (hTf_field (sAdd a b))
      (opField_add (hTf_field a) (hTf_field b)) ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h1 := hTf_inter (sAdd a b) (U.symm w)
    have h2 := hTf_inter a (U.symm w)
    have h3 := hTf_inter b (U.symm w)
    rw [LinearIsometryEquiv.apply_symm_apply] at h1 h2 h3
    rw [decomposableOp_add_eq he (hTf_field a) (hTf_field b),
      add_apply, ← h1, ← h2, ← h3, ← map_add]
    change U (Φ (a.val + b.val) (U.symm w)) = U (Φ a.val (U.symm w) + Φ b.val (U.symm w))
    rw [map_add, add_apply]
  have hTf_mul_ae (a b : S0) : ∀ᵐ x ∂ν, Tf (sMul a b) x = (Tf a x).comp (Tf b x) := by
    refine ae_eq_of_decomposableOp_eq hE (hTf_field (sMul a b))
      ((hTf_field a).comp (hTf_field b)) ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h1 := hTf_inter (sMul a b) (U.symm w)
    have h2 := hTf_inter a (Φ b.val (U.symm w))
    have h3 := hTf_inter b (U.symm w)
    rw [LinearIsometryEquiv.apply_symm_apply] at h1 h3
    rw [decomposableOp_comp he ν (Tf a) (Tf b) (hTf_field a) (hTf_field b)
      (hST := (hTf_field a).comp (hTf_field b)),
      ContinuousLinearMap.comp_apply, ← h3, ← h2, ← h1]
    change U (Φ (a.val * b.val) (U.symm w)) = U ((Φ a.val * Φ b.val) (U.symm w))
    rw [hΦ_mul]
  have hTf_smul_ae (p : ℚ × ℚ) (a : S0) : ∀ᵐ x ∂ν, Tf (sQSmul p a) x = qToC p • Tf a x := by
    refine ae_eq_of_decomposableOp_eq hE (hTf_field (sQSmul p a))
      (opField_smul (qToC p) (hTf_field a)) ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h1 := hTf_inter (sQSmul p a) (U.symm w)
    have h2 := hTf_inter a (U.symm w)
    rw [LinearIsometryEquiv.apply_symm_apply] at h1 h2
    rw [decomposableOp_smul_eq he (qToC p) (hTf_field a),
      smul_apply, ← h1, ← h2, ← map_smul]
    change U (Φ (qToC p • a.val) (U.symm w)) = U (qToC p • Φ a.val (U.symm w))
    rw [map_smul, smul_apply]
  let errTerm (k m : ℕ) (x : X) : ℝ :=
    (1 / 2 : ℝ) ^ (m + 1) * ‖Tf (sU k) x (fiberBasis.{u, v} E m x) - fiberBasis.{u, v} E m x‖ ^ 2
  have herr_meas (k m : ℕ) : Measurable (errTerm k m) := by
    have hsec : IsMeasurableSection (fiberBasis.{u, v} E)
        (fun x ↦ Tf (sU k) x (fiberBasis.{u, v} E m x) - fiberBasis.{u, v} E m x) :=
      ((hTf_field (sU k)).1 _ (isSquareIntegrableSection_fiberBasis (ν := ν) hE m).1).sub
        (isSquareIntegrableSection_fiberBasis (ν := ν) hE m).1
    exact measurable_const.mul ((he.measurable_norm hsec).pow_const 2)
  have herr_nonneg (k m : ℕ) (x : X) : 0 ≤ errTerm k m x := by positivity
  have herr_le (k m : ℕ) (x : X) : errTerm k m x ≤ (1 / 2 : ℝ) ^ (m + 1) * 4 := by
    have h1 : ‖fiberBasis.{u, v} E m x‖ ≤ 1 := by
      rw [norm_fiberBasis]; by_cases hx : x ∈ E m <;> simp [hx]
    have h2 : ‖Tf (sU k) x (fiberBasis.{u, v} E m x) - fiberBasis.{u, v} E m x‖ ≤ 2 := by
      calc ‖Tf (sU k) x (fiberBasis.{u, v} E m x) - fiberBasis.{u, v} E m x‖
          ≤ ‖Tf (sU k) x (fiberBasis.{u, v} E m x)‖ + ‖fiberBasis.{u, v} E m x‖ :=
            norm_sub_le _ _
        _ ≤ ‖Tf (sU k) x‖ * ‖fiberBasis.{u, v} E m x‖ + 1 :=
            add_le_add ((Tf (sU k) x).le_opNorm _) h1
        _ ≤ ‖u k‖ * 1 + 1 :=
            add_le_add (mul_le_mul (hTf_norm (sU k) x) h1 (norm_nonneg _) (norm_nonneg _)) le_rfl
        _ = 2 := by rw [hu_norm k]; norm_num
    have hsq : ‖Tf (sU k) x (fiberBasis.{u, v} E m x) - fiberBasis.{u, v} E m x‖ ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have herr_int (k m : ℕ) : Integrable (errTerm k m) ν :=
    (integrable_const ((1 / 2 : ℝ) ^ (m + 1) * 4)).mono' (herr_meas k m).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (herr_nonneg k m x)]; exact herr_le k m x)
  have hgeo : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) := by
    have h1 : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa only [pow_succ'] using h1.mul_left (1 / 2 : ℝ)
  have herr_int_le (k m : ℕ) :
      ∫ x, errTerm k m x ∂ν ≤ (1 / 2 : ℝ) ^ (m + 1) * (4 * ν.real Set.univ) := by
    calc ∫ x, errTerm k m x ∂ν
        ≤ ∫ _, ((1 / 2 : ℝ) ^ (m + 1) * 4) ∂ν :=
          integral_mono (herr_int k m) (integrable_const _) (herr_le k m)
      _ = (1 / 2 : ℝ) ^ (m + 1) * (4 * ν.real Set.univ) := by
          rw [integral_const, smul_eq_mul]; ring
  have herr_tendsto (m : ℕ) : Tendsto (fun k : ℕ ↦ ∫ x, errTerm k m x ∂ν) atTop (𝓝 0) := by
    let em : DirectIntegralL2 he ν :=
      DirectIntegralL2.mk he ν (fiberBasis.{u, v} E m)
        (isSquareIntegrableSection_fiberBasis hE m)
    let vm : V := U.symm em
    have hI (k : ℕ) :
        ∫ x, ‖Tf (sU k) x (fiberBasis.{u, v} E m x) - fiberBasis.{u, v} E m x‖ ^ 2 ∂ν =
          ‖Φ (u k) vm - vm‖ ^ 2 := by
      have hdiff : U (Φ (u k) vm - vm) = DirectIntegralL2.mk he ν
          (fun x ↦ Tf (sU k) x (fiberBasis.{u, v} E m x) - fiberBasis.{u, v} E m x)
          (((hTf_field (sU k)).isSquareIntegrableSection_apply he
            (isSquareIntegrableSection_fiberBasis hE m)).sub he
            (isSquareIntegrableSection_fiberBasis hE m)) := by
        rw [map_sub, hTf_inter (sU k) vm, LinearIsometryEquiv.apply_symm_apply, decomposableOp_mk,
          DirectIntegralL2.mk_sub]
        exact DirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
      have hnorm : ‖Φ (u k) vm - vm‖ = ‖U (Φ (u k) vm - vm)‖ := (U.norm_map _).symm
      rw [hnorm, hdiff, norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hlim_vm : Tendsto (fun k : ℕ ↦ ‖Φ (u k) vm - vm‖ ^ 2) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k : ℕ ↦ Φ (u k) vm - vm) atTop (𝓝 0) := by
        simpa only [sub_self] using (hu_op vm).sub (tendsto_const_nhds (x := vm))
      simpa only [norm_zero, zero_pow two_ne_zero] using hsub.norm.pow 2
    have hmul :
        Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) * ‖Φ (u k) vm - vm‖ ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim_vm.const_mul ((1 / 2 : ℝ) ^ (m + 1))
    refine hmul.congr fun k ↦ ?_
    simp only [errTerm, integral_const_mul, hI k]
  let ψ (k : ℕ) (x : X) : ℝ := ∑' m : ℕ, errTerm k m x
  have hψ_meas (k : ℕ) : Measurable (ψ k) := Measurable.tsum (herr_meas k)
  have hψ_nonneg (k : ℕ) (x : X) : 0 ≤ ψ k x := tsum_nonneg (fun m ↦ herr_nonneg k m x)
  have hψ_int_eq (k : ℕ) : ∫ x, ψ k x ∂ν = ∑' m : ℕ, ∫ x, errTerm k m x ∂ν := by
    symm
    refine integral_tsum_of_summable_integral_norm (herr_int k) ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (hgeo.mul_right (4 * ν.real Set.univ))
    have hEq : ∫ x, ‖errTerm k m x‖ ∂ν = ∫ x, errTerm k m x ∂ν :=
      integral_congr_ae (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (herr_nonneg k m x))
    rw [hEq]
    exact herr_int_le k m
  have hψ_int_tendsto : Tendsto (fun k : ℕ ↦ ∫ x, ψ k x ∂ν) atTop (𝓝 0) := by
    simp_rw [hψ_int_eq]
    have hdom := tendsto_tsum_of_dominated_convergence
      (hgeo.mul_right (4 * ν.real Set.univ)) herr_tendsto
      (Eventually.of_forall fun k m ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg (herr_nonneg k m))]
        exact herr_int_le k m)
    simpa only [tsum_zero] using hdom
  have hψ_eLp : Tendsto (fun k : ℕ ↦ eLpNorm (ψ k - (0 : X → ℝ)) 1 ν) atTop (𝓝 0) := by
    have hEq (k : ℕ) : eLpNorm (ψ k - (0 : X → ℝ)) 1 ν = ENNReal.ofReal (∫ x, ψ k x ∂ν) := by
      rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hψ_meas k).aestronglyMeasurable]
      have hψ_int : Integrable (ψ k) ν := by
        refine (integrable_const ((∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) * 4)).mono'
          (hψ_meas k).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (hψ_nonneg k x), ← tsum_mul_right]
        have hsumm_x : Summable fun m : ℕ ↦ errTerm k m x :=
          Summable.of_nonneg_of_le (fun m ↦ herr_nonneg k m x) (fun m ↦ herr_le k m x)
            (hgeo.mul_right 4)
        exact Summable.tsum_le_tsum (fun m ↦ herr_le k m x) hsumm_x (hgeo.mul_right 4)
      rw [ofReal_integral_eq_lintegral_ofReal hψ_int (Eventually.of_forall (hψ_nonneg k))]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (hψ_nonneg k x)]
    simp_rw [hEq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hψ_int_tendsto
  have hψ_meas_conv : TendstoInMeasure ν ψ atTop (0 : X → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hψ_eLp
  obtain ⟨ns, hns_mono, hns_ae⟩ := hψ_meas_conv.exists_seq_tendsto_ae
  let Good (x : X) : Prop :=
    Tf sZero x = 0 ∧
    (∀ a b : S0, Tf (sAdd a b) x = Tf a x + Tf b x) ∧
    (∀ a b : S0, Tf (sMul a b) x = (Tf a x).comp (Tf b x)) ∧
    (∀ (p : ℚ × ℚ) (a : S0), Tf (sQSmul p a) x = qToC p • Tf a x) ∧
    Tendsto (fun j : ℕ ↦ ψ (ns j) x) atTop (𝓝 0)
  have hGood_ae : ∀ᵐ x ∂ν, Good x := by
    have h1 : ∀ᵐ x ∂ν, ∀ a b : S0, Tf (sAdd a b) x = Tf a x + Tf b x :=
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hTf_add_ae a b
    have h2 : ∀ᵐ x ∂ν, ∀ a b : S0, Tf (sMul a b) x = (Tf a x).comp (Tf b x) :=
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hTf_mul_ae a b
    have h3 : ∀ᵐ x ∂ν, ∀ (p : ℚ × ℚ) (a : S0), Tf (sQSmul p a) x = qToC p • Tf a x :=
      ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun a ↦ hTf_smul_ae p a
    filter_upwards [hTf_zero_ae, h1, h2, h3, hns_ae] with x hx0 hx1 hx2 hx3 hx4
    exact ⟨hx0, hx1, hx2, hx3, hx4⟩
  let Gset : Set X := (toMeasurable ν { x : X | ¬ Good x })ᶜ
  have hGset_meas : MeasurableSet Gset := (measurableSet_toMeasurable ν _).compl
  have hGset_good {x : X} (hx : x ∈ Gset) : Good x := by
    by_contra hnot
    exact hx (subset_toMeasurable ν { x : X | ¬ Good x } hnot)
  have hGset_ae : ∀ᵐ x ∂ν, x ∈ Gset := by
    rw [ae_iff]
    have hcompl : { x : X | ¬ x ∈ Gset } = toMeasurable ν { x : X | ¬ Good x } := by
      ext x; simp [Gset]
    rw [hcompl, measure_toMeasurable]
    exact ae_iff.mp hGood_ae
  have hTf_sub {x : X} (hx : x ∈ Gset) (a b : S0) :
      ‖Tf a x - Tf b x‖ ≤ ‖a.val - b.val‖ := by
    have hg := hGset_good hx
    have hneg : qToC (-1, 0) = (-1 : ℂ) := by simp [qToC]
    have hEq : Tf (sAdd a (sQSmul (-1, 0) b)) x = Tf a x - Tf b x := by
      rw [hg.2.1 a _, hg.2.2.2.1 (-1, 0) b, hneg, neg_one_smul, sub_eq_add_neg]
    have hval : (sAdd a (sQSmul (-1, 0) b)).val = a.val - b.val := by
      change a.val + qToC (-1, 0) • b.val = a.val - b.val
      rw [hneg, neg_one_smul, sub_eq_add_neg]
    rw [← hEq, ← hval]
    exact hTf_norm _ x
  have hTf_seq_cauchy {x : X} (hx : x ∈ Gset) (a : ℕ → S0) (f : ConvolutionAlgebra α μ)
      (ha : Tendsto (fun k : ℕ ↦ (a k).val) atTop (𝓝 f)) :
      CauchySeq fun k : ℕ ↦ Tf (a k) x := by
    have hc := ha.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hTf_sub hx (a m) (a n)).trans_lt (by simpa only [dist_eq_norm] using hN m hm n hn)
  let Φx (x : X) (f : ConvolutionAlgebra α μ) :
      FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x :=
    if x ∈ Gset then limUnder atTop fun k : ℕ ↦ Tf (seq f k) x else 0
  have hΦx_tendsto {x : X} (hx : x ∈ Gset) (a : ℕ → S0) (f : ConvolutionAlgebra α μ)
      (ha : Tendsto (fun k : ℕ ↦ (a k).val) atTop (𝓝 f)) :
      Tendsto (fun k : ℕ ↦ Tf (a k) x) atTop (𝓝 (Φx x f)) := by
    have hseq : Tendsto (fun k : ℕ ↦ Tf (seq f k) x) atTop (𝓝 (Φx x f)) := by
      simp only [Φx, hx, ↓reduceIte]
      exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
        (hTf_seq_cauchy hx (seq f) f (hseq_lim f)))
    have hdiff0 : Tendsto (fun k : ℕ ↦ Tf (a k) x - Tf (seq f k) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ hTf_sub hx (a k) (seq f k)) ?_
      simpa only [sub_self, norm_zero] using (ha.sub (hseq_lim f)).norm
    simpa only [sub_add_cancel, zero_add] using hdiff0.add hseq
  have hΦx_on_S0 {x : X} (hx : x ∈ Gset) (a : S0) : Φx x a.val = Tf a x :=
    tendsto_nhds_unique (hΦx_tendsto hx (fun _ ↦ a) a.val tendsto_const_nhds) tendsto_const_nhds
  have hΦx_norm (x : X) (f : ConvolutionAlgebra α μ) : ‖Φx x f‖ ≤ ‖f‖ := by
    by_cases hx : x ∈ Gset
    · exact le_of_tendsto_of_tendsto (hΦx_tendsto hx (seq f) f (hseq_lim f)).norm
        (hseq_lim f).norm (Eventually.of_forall fun k ↦ hTf_norm (seq f k) x)
    · simp [Φx, hx]
  have hΦx_add {x : X} (hx : x ∈ Gset) (f g : ConvolutionAlgebra α μ) :
      Φx x (f + g) = Φx x f + Φx x g := by
    have h1 := hΦx_tendsto hx (fun k ↦ sAdd (seq f k) (seq g k)) (f + g)
      ((hseq_lim f).add (hseq_lim g))
    have h2 : Tendsto (fun k ↦ Tf (sAdd (seq f k) (seq g k)) x) atTop (𝓝 (Φx x f + Φx x g)) := by
      refine ((hΦx_tendsto hx (seq f) f (hseq_lim f)).add
        (hΦx_tendsto hx (seq g) g (hseq_lim g))).congr fun k ↦ ?_
      exact ((hGset_good hx).2.1 (seq f k) (seq g k)).symm
    exact tendsto_nhds_unique h1 h2
  have hΦx_smul {x : X} (hx : x ∈ Gset) (c : ℂ) (f : ConvolutionAlgebra α μ) :
      Φx x (c • f) = c • Φx x f := by
    obtain ⟨p, hp⟩ := exists_seq_qToC_tendsto c
    have h1 := hΦx_tendsto hx (fun k ↦ sQSmul (p k) (seq f k)) (c • f) (hp.smul (hseq_lim f))
    have h2 : Tendsto (fun k ↦ Tf (sQSmul (p k) (seq f k)) x) atTop (𝓝 (c • Φx x f)) := by
      refine (hp.smul (hΦx_tendsto hx (seq f) f (hseq_lim f))).congr fun k ↦ ?_
      exact ((hGset_good hx).2.2.2.1 (p k) (seq f k)).symm
    exact tendsto_nhds_unique h1 h2
  have hΦx_sub {x : X} (hx : x ∈ Gset) (f g : ConvolutionAlgebra α μ) :
      Φx x (f - g) = Φx x f - Φx x g := by
    rw [sub_eq_add_neg, hΦx_add hx, ← neg_one_smul ℂ g, hΦx_smul hx, neg_one_smul, sub_eq_add_neg]
  have hΦx_mul {x : X} (hx : x ∈ Gset) (f g : ConvolutionAlgebra α μ) :
      Φx x (f * g) = (Φx x f).comp (Φx x g) := by
    have h1 := hΦx_tendsto hx (fun k ↦ sMul (seq f k) (seq g k)) (f * g)
      ((hseq_lim f).mul (hseq_lim g))
    have h2 : Tendsto (fun k ↦ Tf (sMul (seq f k) (seq g k)) x) atTop
        (𝓝 ((Φx x f).comp (Φx x g))) := by
      refine ((hΦx_tendsto hx (seq f) f (hseq_lim f)).mul
        (hΦx_tendsto hx (seq g) g (hseq_lim g))).congr fun k ↦ ?_
      exact ((hGset_good hx).2.2.1 (seq f k) (seq g k)).symm
    exact tendsto_nhds_unique h1 h2
  have hΦx_field (f : ConvolutionAlgebra α μ) :
      IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν (fun x ↦ Φx x f) := by
    refine isBoundedMeasurableOpField_fiberBasis_of_inner (fun m n ↦ ?_)
      ⟨‖f‖, norm_nonneg f, Eventually.of_forall fun x ↦ hΦx_norm x f⟩
    refine measurable_of_tendsto_metrizable
      (f := fun k x ↦ Gset.indicator
        (fun y ↦ ⟪fiberBasis.{u, v} E m y, Tf (seq f k) y (fiberBasis.{u, v} E n y)⟫_ℂ) x)
      (fun k ↦ ?_) (tendsto_pi_nhds.mpr fun x ↦ ?_)
    · have hm : Measurable fun y : X ↦
          ⟪fiberBasis.{u, v} E m y, Tf (seq f k) y (fiberBasis.{u, v} E n y)⟫_ℂ := by
        simpa only [inner_fiberBasis_left] using (isMeasurableSection_fiberBasis_iff _).mp
          ((hTf_field (seq f k)).1 _ (isSquareIntegrableSection_fiberBasis (ν := ν) hE n).1) m
      exact hm.indicator hGset_meas
    · by_cases hx : x ∈ Gset
      · simp_rw [Set.indicator_of_mem hx]
        have hlim := ((ContinuousLinearMap.apply ℂ (FiberSpace.{u, v} E x)
            (fiberBasis.{u, v} E n x)).continuous.tendsto _).comp
          (hΦx_tendsto hx (seq f) f (hseq_lim f))
        exact ((innerSL ℂ (fiberBasis.{u, v} E m x)).continuous.tendsto _).comp hlim
      · simp [Φx, hx]
  have hΦx_inter (f : ConvolutionAlgebra α μ)
      (hfield : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν (fun x ↦ Φx x f)) (v : V) :
      U (Φ f v) = decomposableOp he ν (fun x ↦ Φx x f) hfield (U v) := by
    have hL : Tendsto (fun k : ℕ ↦ U (Φ (seq f k).val v)) atTop (𝓝 (U (Φ f v))) :=
      ((U.continuous.comp ((ContinuousLinearMap.apply ℂ V v).continuous.comp
        Φ.continuous)).tendsto f).comp (hseq_lim f)
    have hR : Tendsto (fun k : ℕ ↦ decomposableOp he ν (Tf (seq f k)) (hTf_field (seq f k)) (U v))
        atTop (𝓝 (decomposableOp he ν (fun x ↦ Φx x f) hfield (U v))) := by
      have hdiff0 : Tendsto (fun k : ℕ ↦
          decomposableOp he ν (Tf (seq f k)) (hTf_field (seq f k)) (U v) -
          decomposableOp he ν (fun x ↦ Φx x f) hfield (U v)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k ↦ ‖(seq f k).val - f‖ * ‖U v‖) (fun k ↦ ?_) ?_
        · have hsub_op : decomposableOp he ν (Tf (seq f k)) (hTf_field (seq f k)) -
              decomposableOp he ν (fun x ↦ Φx x f) hfield =
              decomposableOp he ν (fun x ↦ Tf (seq f k) x - Φx x f)
                (opField_sub (hTf_field (seq f k)) hfield) :=
            (decomposableOp_sub_eq he (hTf_field (seq f k)) hfield).symm
          have hnorm_sub : ‖decomposableOp he ν (fun x ↦ Tf (seq f k) x - Φx x f)
              (opField_sub (hTf_field (seq f k)) hfield)‖ ≤ ‖(seq f k).val - f‖ := by
            refine norm_decomposableOp_le he ν _ _ (norm_nonneg _) ?_
            filter_upwards [hGset_ae] with x hx
            rw [← hΦx_on_S0 hx (seq f k), ← hΦx_sub hx]
            exact hΦx_norm x ((seq f k).val - f)
          calc ‖decomposableOp he ν (Tf (seq f k)) (hTf_field (seq f k)) (U v) -
                decomposableOp he ν (fun x ↦ Φx x f) hfield (U v)‖
              = ‖(decomposableOp he ν (Tf (seq f k)) (hTf_field (seq f k)) -
                  decomposableOp he ν (fun x ↦ Φx x f) hfield) (U v)‖ := rfl
            _ = ‖decomposableOp he ν (fun x ↦ Tf (seq f k) x - Φx x f)
                  (opField_sub (hTf_field (seq f k)) hfield) (U v)‖ := by rw [hsub_op]
            _ ≤ ‖decomposableOp he ν (fun x ↦ Tf (seq f k) x - Φx x f)
                  (opField_sub (hTf_field (seq f k)) hfield)‖ * ‖U v‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖(seq f k).val - f‖ * ‖U v‖ :=
                mul_le_mul_of_nonneg_right hnorm_sub (norm_nonneg _)
        · simpa only [sub_self, norm_zero, zero_mul] using
            ((hseq_lim f).sub (tendsto_const_nhds (x := f))).norm.mul_const ‖U v‖
      simpa only [sub_add_cancel, zero_add] using
        hdiff0.add (tendsto_const_nhds (x := decomposableOp he ν (fun x ↦ Φx x f) hfield (U v)))
    have hL' : Tendsto (fun k : ℕ ↦ decomposableOp he ν (Tf (seq f k)) (hTf_field (seq f k)) (U v))
        atTop (𝓝 (U (Φ f v))) := hL.congr fun k ↦ hTf_inter (seq f k) v
    exact tendsto_nhds_unique hL' hR
  let uj (j : ℕ) : ConvolutionAlgebra α μ := u (ns j)
  have huj_norm (j : ℕ) : ‖uj j‖ = 1 := hu_norm (ns j)
  have huj_mul (f : ConvolutionAlgebra α μ) : Tendsto (fun j : ℕ ↦ uj j * f) atTop (𝓝 f) :=
    (hu_mul f).comp hns_mono.tendsto_atTop
  have huj_op (v : V) : Tendsto (fun j : ℕ ↦ Φ (uj j) v) atTop (𝓝 v) :=
    (hu_op v).comp hns_mono.tendsto_atTop
  have hΦx_uj_basis {x : X} (hx : x ∈ Gset) (m : ℕ) :
      Tendsto (fun j : ℕ ↦ Φx x (uj j) (fiberBasis.{u, v} E m x)) atTop
        (𝓝 (fiberBasis.{u, v} E m x)) := by
    have hψ0 : Tendsto (fun j : ℕ ↦ ψ (ns j) x) atTop (𝓝 0) := (hGset_good hx).2.2.2.2
    have hterm_le (j : ℕ) : errTerm (ns j) m x ≤ ψ (ns j) x := by
      have hsumm : Summable fun n : ℕ ↦ errTerm (ns j) n x :=
        Summable.of_nonneg_of_le (fun n ↦ herr_nonneg (ns j) n x)
          (fun n ↦ herr_le (ns j) n x) (hgeo.mul_right 4)
      exact hsumm.le_tsum m fun n _ ↦ herr_nonneg (ns j) n x
    have hterm0 : Tendsto (fun j : ℕ ↦ errTerm (ns j) m x) atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ herr_nonneg (ns j) m x) hterm_le hψ0
    have hsq0 : Tendsto (fun j : ℕ ↦
        ‖Tf (sU (ns j)) x (fiberBasis.{u, v} E m x) - fiberBasis.{u, v} E m x‖ ^ 2)
        atTop (𝓝 0) := by
      have hc : (1 / 2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      have hdiv := hterm0.div_const ((1 / 2 : ℝ) ^ (m + 1))
      simp only [zero_div] at hdiv
      refine hdiv.congr fun j ↦ ?_
      simp only [errTerm, mul_div_cancel_left₀ _ hc]
    have hnorm0 : Tendsto (fun j : ℕ ↦
        ‖Tf (sU (ns j)) x (fiberBasis.{u, v} E m x) - fiberBasis.{u, v} E m x‖)
        atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      simp only [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)
    have hsub0 : Tendsto (fun j : ℕ ↦
        Φx x (uj j) (fiberBasis.{u, v} E m x) - fiberBasis.{u, v} E m x) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm0.congr fun j ↦ ?_)
      rw [← hΦx_on_S0 hx (sU (ns j))]
    simpa only [sub_add_cancel, zero_add] using
      hsub0.add (tendsto_const_nhds (x := fiberBasis.{u, v} E m x))
  exact ⟨Gset, Φx, uj, hGset_meas, hGset_ae, hΦx_norm, hΦx_sub, hΦx_mul, hΦx_field, hΦx_inter,
    huj_norm, huj_mul, huj_op, hΦx_uj_basis⟩

private lemma reconstruct_fiber_reps
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary)
    (hcont : ∀ v : V, Continuous fun g : G ↦ π g v)
    {X : Type u} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {E : ℕ → Set X} (hE : ∀ n : ℕ, MeasurableSet (E n))
    (U : V ≃ₗᵢ[ℂ] DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν)
    (Gset : Set X) (hGset_meas : MeasurableSet Gset) (hGset_ae : ∀ᵐ x ∂ν, x ∈ Gset)
    (Φx : ∀ x : X,
      ConvolutionAlgebra (TauCeti.CStarAction.trivial (G := G) (A := ℂ))
        (Measure.haar : Measure G) →
        FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x)
    (hΦx_norm : ∀ x f, ‖Φx x f‖ ≤ ‖f‖)
    (hΦx_sub : ∀ {x}, x ∈ Gset → ∀ f g, Φx x (f - g) = Φx x f - Φx x g)
    (hΦx_mul : ∀ {x}, x ∈ Gset → ∀ f g, Φx x (f * g) = (Φx x f).comp (Φx x g))
    (hΦx_field : ∀ f, IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν (fun x ↦ Φx x f))
    (hΦx_inter : ∀ (f : ConvolutionAlgebra (TauCeti.CStarAction.trivial (G := G) (A := ℂ))
        (Measure.haar : Measure G))
      (hfield : IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν (fun x ↦ Φx x f)) (v : V),
      U ((scalarCovariant π hπ hcont).integratedOperatorCLM (Measure.haar : Measure G) f v) =
        decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν
          (fun x ↦ Φx x f) hfield (U v))
    (uj : ℕ → ConvolutionAlgebra (TauCeti.CStarAction.trivial (G := G) (A := ℂ))
        (Measure.haar : Measure G))
    (huj_norm : ∀ j, ‖uj j‖ = 1)
    (huj_mul : ∀ f, Tendsto (fun j : ℕ ↦ uj j * f) atTop (𝓝 f))
    (huj_op : ∀ v : V, Tendsto (fun j : ℕ ↦
      (scalarCovariant π hπ hcont).integratedOperatorCLM (Measure.haar : Measure G) (uj j) v)
      atTop (𝓝 v))
    (hΦx_uj_basis : ∀ {x}, x ∈ Gset → ∀ m : ℕ,
      Tendsto (fun j : ℕ ↦ Φx x (uj j) (fiberBasis.{u, v} E m x)) atTop
        (𝓝 (fiberBasis.{u, v} E m x))) :
    ∃ (ρ : ∀ x : X, ContRepresentation ℂ G (FiberSpace.{u, v} E x))
      (hρ_bd : ∀ g : G, IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν (fun x ↦ ρ x g)),
      (∀ x, (ρ x).IsUnitary) ∧
      (∀ x (ξ : FiberSpace.{u, v} E x), Continuous fun g : G ↦ ρ x g ξ) ∧
      ∀ (g : G) (v : V),
        U (π g v) = decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{u, v} hE) ν
          (fun x ↦ ρ x g) (hρ_bd g) (U v) := by
  classical
  let μ : Measure G := Measure.haar
  let α := TauCeti.CStarAction.trivial (G := G) (A := ℂ)
  let P := scalarCovariant π hπ hcont
  let Φ : ConvolutionAlgebra α μ →L[ℂ] (V →L[ℂ] V) := P.integratedOperatorCLM μ
  let he := isFundamentalMeasurableSeq_fiberBasis.{u, v} hE
  have hΦ_trans (r : G) (f : ConvolutionAlgebra α μ) :
      Φ (ConvolutionAlgebra.translateLIE r f) = π r * Φ f := by
    have hgrp : P.group r = π r := rfl
    rw [← hgrp]
    simpa only [Φ, CovariantRepresentation.integratedOperatorCLM_apply,
      ConvolutionAlgebra.ofConv_translateLIE] using
      P.integratedOperator_translate μ r f.ofConv
  have hΦx_uj_vec {x : X} (hx : x ∈ Gset) (ξ : FiberSpace.{u, v} E x) :
      Tendsto (fun j : ℕ ↦ Φx x (uj j) ξ) atTop (𝓝 ξ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hasSum_fiberBasis ξ).tendsto_sum_nat
      (ε / 3) (by positivity)
    let η : FiberSpace.{u, v} E x := ∑ m ∈ Finset.range N, ξ.val m • fiberBasis.{u, v} E m x
    have hη_dist : ‖η - ξ‖ < ε / 3 := by simpa only [dist_eq_norm] using hN N le_rfl
    have hη_lim : Tendsto (fun j : ℕ ↦ Φx x (uj j) η) atTop (𝓝 η) := by
      have hsum : Tendsto (fun j : ℕ ↦ ∑ m ∈ Finset.range N,
          ξ.val m • Φx x (uj j) (fiberBasis.{u, v} E m x)) atTop (𝓝 η) :=
        tendsto_finsetSum (Finset.range N) fun m _ ↦
          (hΦx_uj_basis hx m).const_smul (ξ.val m)
      refine hsum.congr fun j ↦ ?_
      simp only [η, map_sum, map_smul]
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hη_lim (ε / 3) (by positivity)
    refine ⟨J, fun j hj ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖Φx x (uj j) (ξ - η)‖ ≤ ‖η - ξ‖ := by
      calc ‖Φx x (uj j) (ξ - η)‖ ≤ ‖Φx x (uj j)‖ * ‖ξ - η‖ := (Φx x (uj j)).le_opNorm _
        _ ≤ 1 * ‖ξ - η‖ := mul_le_mul_of_nonneg_right
            ((hΦx_norm x (uj j)).trans_eq (huj_norm j)) (norm_nonneg _)
        _ = ‖η - ξ‖ := by rw [one_mul, norm_sub_rev]
    have h2 : ‖Φx x (uj j) η - η‖ < ε / 3 := by simpa only [dist_eq_norm] using hJ j hj
    have htri : Φx x (uj j) ξ - ξ = Φx x (uj j) (ξ - η) + (Φx x (uj j) η - η) + (η - ξ) := by
      rw [map_sub]; abel
    calc ‖Φx x (uj j) ξ - ξ‖
        ≤ ‖Φx x (uj j) (ξ - η) + (Φx x (uj j) η - η)‖ + ‖η - ξ‖ := by
          rw [htri]; exact norm_add_le _ _
      _ ≤ ‖Φx x (uj j) (ξ - η)‖ + ‖Φx x (uj j) η - η‖ + ‖η - ξ‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have htrans_on_range {x : X} (hx : x ∈ Gset) (g : G) (f : ConvolutionAlgebra α μ)
      (ξ : FiberSpace.{u, v} E x) :
      Tendsto (fun j : ℕ ↦ Φx x (ConvolutionAlgebra.translateLIE g (uj j)) (Φx x f ξ))
        atTop (𝓝 (Φx x (ConvolutionAlgebra.translateLIE g f) ξ)) := by
    have hmul_lim : Tendsto (fun j : ℕ ↦ ConvolutionAlgebra.translateLIE g (uj j * f))
        atTop (𝓝 (ConvolutionAlgebra.translateLIE g f)) :=
      ((ConvolutionAlgebra.translateLIE (α := α) (μ := μ) g).continuous.tendsto f).comp (huj_mul f)
    have hop_lim : Tendsto (fun j : ℕ ↦ Φx x (ConvolutionAlgebra.translateLIE g (uj j * f)))
        atTop (𝓝 (Φx x (ConvolutionAlgebra.translateLIE g f))) := by
      rw [Metric.tendsto_atTop] at hmul_lim ⊢
      intro ε hε
      obtain ⟨J, hJ⟩ := hmul_lim ε hε
      refine ⟨J, fun j hj ↦ ?_⟩
      rw [dist_eq_norm, ← hΦx_sub hx]
      exact (hΦx_norm x _).trans_lt (by simpa only [dist_eq_norm] using hJ j hj)
    have hvec := ((ContinuousLinearMap.apply ℂ (FiberSpace.{u, v} E x) ξ).continuous.tendsto _).comp
      hop_lim
    refine hvec.congr fun j ↦ ?_
    change Φx x (ConvolutionAlgebra.translateLIE g (uj j * f)) ξ =
      Φx x (ConvolutionAlgebra.translateLIE g (uj j)) (Φx x f ξ)
    rw [ConvolutionAlgebra.translateLIE_apply_mul, hΦx_mul hx]
    rfl
  have hρ_tendsto {x : X} (hx : x ∈ Gset) (g : G) (ξ : FiberSpace.{u, v} E x) :
      Tendsto (fun j : ℕ ↦ Φx x (ConvolutionAlgebra.translateLIE g (uj j)) ξ) atTop
        (𝓝 (limUnder atTop fun j : ℕ ↦ Φx x (ConvolutionAlgebra.translateLIE g (uj j)) ξ)) := by
    have hcauchy : CauchySeq fun j : ℕ ↦ Φx x (ConvolutionAlgebra.translateLIE g (uj j)) ξ := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (hΦx_uj_vec hx ξ) (ε / 3) (by positivity)
      have hξm : ‖Φx x (uj m) ξ - ξ‖ < ε / 3 := by simpa only [dist_eq_norm] using hm m le_rfl
      have hcm := (htrans_on_range hx g (uj m) ξ).cauchySeq
      obtain ⟨J, hJ⟩ := Metric.cauchySeq_iff.mp hcm (ε / 3) (by positivity)
      refine ⟨J, fun j hj k hk ↦ ?_⟩
      rw [dist_eq_norm]
      have hbound (n : ℕ) :
          ‖Φx x (ConvolutionAlgebra.translateLIE g (uj n)) (ξ - Φx x (uj m) ξ)‖ ≤
            ‖Φx x (uj m) ξ - ξ‖ := by
        calc ‖Φx x (ConvolutionAlgebra.translateLIE g (uj n)) (ξ - Φx x (uj m) ξ)‖
            ≤ ‖Φx x (ConvolutionAlgebra.translateLIE g (uj n))‖ * ‖ξ - Φx x (uj m) ξ‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖ξ - Φx x (uj m) ξ‖ := mul_le_mul_of_nonneg_right
              ((hΦx_norm x _).trans_eq (by
                rw [(ConvolutionAlgebra.translateLIE g).norm_map, huj_norm n])) (norm_nonneg _)
          _ = ‖Φx x (uj m) ξ - ξ‖ := by rw [one_mul, norm_sub_rev]
      have hmid : ‖Φx x (ConvolutionAlgebra.translateLIE g (uj j)) (Φx x (uj m) ξ) -
          Φx x (ConvolutionAlgebra.translateLIE g (uj k)) (Φx x (uj m) ξ)‖ < ε / 3 := by
        simpa only [dist_eq_norm] using hJ j hj k hk
      have hsplit :
          Φx x (ConvolutionAlgebra.translateLIE g (uj j)) ξ -
            Φx x (ConvolutionAlgebra.translateLIE g (uj k)) ξ =
          Φx x (ConvolutionAlgebra.translateLIE g (uj j)) (ξ - Φx x (uj m) ξ) +
            (Φx x (ConvolutionAlgebra.translateLIE g (uj j)) (Φx x (uj m) ξ) -
              Φx x (ConvolutionAlgebra.translateLIE g (uj k)) (Φx x (uj m) ξ)) -
            Φx x (ConvolutionAlgebra.translateLIE g (uj k)) (ξ - Φx x (uj m) ξ) := by
        rw [map_sub, map_sub]; abel
      calc ‖Φx x (ConvolutionAlgebra.translateLIE g (uj j)) ξ -
            Φx x (ConvolutionAlgebra.translateLIE g (uj k)) ξ‖
          ≤ ‖Φx x (ConvolutionAlgebra.translateLIE g (uj j)) (ξ - Φx x (uj m) ξ) +
              (Φx x (ConvolutionAlgebra.translateLIE g (uj j)) (Φx x (uj m) ξ) -
                Φx x (ConvolutionAlgebra.translateLIE g (uj k)) (Φx x (uj m) ξ))‖ +
            ‖Φx x (ConvolutionAlgebra.translateLIE g (uj k)) (ξ - Φx x (uj m) ξ)‖ := by
              rw [hsplit]; exact norm_sub_le _ _
        _ ≤ ‖Φx x (ConvolutionAlgebra.translateLIE g (uj j)) (ξ - Φx x (uj m) ξ)‖ +
            ‖Φx x (ConvolutionAlgebra.translateLIE g (uj j)) (Φx x (uj m) ξ) -
              Φx x (ConvolutionAlgebra.translateLIE g (uj k)) (Φx x (uj m) ξ)‖ +
            ‖Φx x (ConvolutionAlgebra.translateLIE g (uj k)) (ξ - Φx x (uj m) ξ)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hbound j, hbound k]
        _ = ε := by ring
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  let ρOp {x : X} (hx : x ∈ Gset) (g : G) :
      FiberSpace.{u, v} E x →L[ℂ] FiberSpace.{u, v} E x :=
    LinearMap.mkContinuous
      { toFun := fun ξ ↦
          limUnder atTop fun j : ℕ ↦ Φx x (ConvolutionAlgebra.translateLIE g (uj j)) ξ
        map_add' := fun ξ₁ ξ₂ ↦ by
          have h12 := hρ_tendsto hx g (ξ₁ + ξ₂)
          have hsum := ((hρ_tendsto hx g ξ₁).add (hρ_tendsto hx g ξ₂)).congr fun j ↦
            (map_add (Φx x (ConvolutionAlgebra.translateLIE g (uj j))) ξ₁ ξ₂).symm
          exact tendsto_nhds_unique h12 hsum
        map_smul' := fun c ξ ↦ by
          have hc := hρ_tendsto hx g (c • ξ)
          have hsm := ((hρ_tendsto hx g ξ).const_smul c).congr fun j ↦
            (map_smul (Φx x (ConvolutionAlgebra.translateLIE g (uj j))) c ξ).symm
          exact tendsto_nhds_unique hc hsm }
      1 fun ξ ↦ by
        refine le_of_tendsto (hρ_tendsto hx g ξ).norm (Eventually.of_forall fun j ↦ ?_)
        calc ‖Φx x (ConvolutionAlgebra.translateLIE g (uj j)) ξ‖
            ≤ ‖Φx x (ConvolutionAlgebra.translateLIE g (uj j))‖ * ‖ξ‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right
              ((hΦx_norm x _).trans_eq (by
                rw [(ConvolutionAlgebra.translateLIE g).norm_map, huj_norm j])) (norm_nonneg _)
  have hρOp_norm {x : X} (hx : x ∈ Gset) (g : G) : ‖ρOp hx g‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hρOp_Φx {x : X} (hx : x ∈ Gset) (g : G) (f : ConvolutionAlgebra α μ)
      (ξ : FiberSpace.{u, v} E x) :
      ρOp hx g (Φx x f ξ) = Φx x (ConvolutionAlgebra.translateLIE g f) ξ :=
    tendsto_nhds_unique (hρ_tendsto hx g (Φx x f ξ)) (htrans_on_range hx g f ξ)
  have hρOp_one {x : X} (hx : x ∈ Gset) : ρOp hx 1 = 1 := by
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    have h1 : Tendsto (fun j : ℕ ↦ Φx x (ConvolutionAlgebra.translateLIE 1 (uj j)) ξ)
        atTop (𝓝 ξ) :=
      (hΦx_uj_vec hx ξ).congr fun j ↦ by
        rw [map_one]; rfl
    exact tendsto_nhds_unique (hρ_tendsto hx 1 ξ) h1
  have hρOp_mul {x : X} (hx : x ∈ Gset) (g h : G) : ρOp hx (g * h) = ρOp hx g * ρOp hx h := by
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    have hEq (m : ℕ) : ρOp hx (g * h) (Φx x (uj m) ξ) = (ρOp hx g * ρOp hx h) (Φx x (uj m) ξ) := by
      change ρOp hx (g * h) (Φx x (uj m) ξ) = ρOp hx g (ρOp hx h (Φx x (uj m) ξ))
      rw [hρOp_Φx hx (g * h), hρOp_Φx hx h, hρOp_Φx hx g, map_mul]
      rfl
    have hL := ((ρOp hx (g * h)).continuous.tendsto ξ).comp (hΦx_uj_vec hx ξ)
    have hR := (((ρOp hx g * ρOp hx h).continuous.tendsto ξ).comp (hΦx_uj_vec hx ξ)).congr
      fun m ↦ (hEq m).symm
    exact tendsto_nhds_unique hL hR
  let ρ (x : X) : ContRepresentation ℂ G (FiberSpace.{u, v} E x) :=
    if hx : x ∈ Gset then
      { toMonoidHom :=
          { toFun := ρOp hx
            map_one' := hρOp_one hx
            map_mul' := hρOp_mul hx } }
    else ContRepresentation.trivial ℂ G (FiberSpace.{u, v} E x)
  have hρ_eq {x : X} (hx : x ∈ Gset) (g : G) : ρ x g = ρOp hx g := by
    simp only [ρ, hx, ↓reduceDIte]
    rfl
  have hρ_unit (x : X) : (ρ x).IsUnitary := by
    by_cases hx : x ∈ Gset
    · refine (ContRepresentation.isUnitary_iff_norm_map (ρ x)).mpr fun g ξ ↦ ?_
      have hle (h : G) (w : FiberSpace.{u, v} E x) : ‖ρ x h w‖ ≤ ‖w‖ := by
        rw [hρ_eq hx h]
        calc ‖ρOp hx h w‖ ≤ ‖ρOp hx h‖ * ‖w‖ := (ρOp hx h).le_opNorm w
          _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hρOp_norm hx h) (norm_nonneg w)
          _ = ‖w‖ := one_mul _
      refine le_antisymm (hle g ξ) ?_
      have hinv := hle g⁻¹ (ρ x g ξ)
      have hcancel : ρ x g⁻¹ (ρ x g ξ) = ξ := by
        change (ρ x g⁻¹ * ρ x g) ξ = ξ
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rwa [hcancel] at hinv
    · have htriv : ρ x = ContRepresentation.trivial ℂ G (FiberSpace.{u, v} E x) := by
        simp [ρ, hx]
      rw [htriv]
      exact (ContRepresentation.isUnitary_iff_norm_map _).mpr fun _ _ ↦ rfl
  have hρ_cont (x : X) (ξ : FiberSpace.{u, v} E x) : Continuous fun g : G ↦ ρ x g ξ := by
    by_cases hx : x ∈ Gset
    · have hEq : (fun g : G ↦ ρ x g ξ) = fun g ↦ ρOp hx g ξ :=
        funext fun g ↦ congrArg (· ξ) (hρ_eq hx g)
      rw [hEq]
      have happrox_cont (m : ℕ) : Continuous fun g : G ↦ ρOp hx g (Φx x (uj m) ξ) := by
        have hEqm : (fun g : G ↦ ρOp hx g (Φx x (uj m) ξ)) =
            fun g ↦ Φx x (ConvolutionAlgebra.translateLIE g (uj m)) ξ :=
          funext fun g ↦ hρOp_Φx hx g (uj m) ξ
        rw [hEqm]
        have hΦ_cont : Continuous fun f : ConvolutionAlgebra α μ ↦ Φx x f ξ := by
          rw [Metric.continuous_iff]
          intro f ε hε
          refine ⟨ε / (‖ξ‖ + 1), by positivity, fun f' hf' ↦ ?_⟩
          rw [dist_eq_norm] at hf' ⊢
          calc ‖Φx x f' ξ - Φx x f ξ‖ = ‖Φx x (f' - f) ξ‖ := by rw [hΦx_sub hx]; rfl
            _ ≤ ‖Φx x (f' - f)‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖f' - f‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right (hΦx_norm x _) (norm_nonneg _)
            _ ≤ (ε / (‖ξ‖ + 1)) * ‖ξ‖ := mul_le_mul_of_nonneg_right hf'.le (norm_nonneg _)
            _ < (ε / (‖ξ‖ + 1)) * (‖ξ‖ + 1) :=
                mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
            _ = ε := div_mul_cancel₀ ε (by positivity)
        exact hΦ_cont.comp (ConvolutionAlgebra.continuous_translateLIE (uj m))
      have hunif : TendstoUniformly (fun m g ↦ ρOp hx g (Φx x (uj m) ξ))
          (fun g ↦ ρOp hx g ξ) atTop := by
        rw [Metric.tendstoUniformly_iff]
        intro ε hε
        obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (hΦx_uj_vec hx ξ) ε hε
        refine Filter.eventually_atTop.mpr ⟨M₀, fun m hm g ↦ ?_⟩
        rw [dist_eq_norm, ← map_sub]
        calc ‖ρOp hx g (ξ - Φx x (uj m) ξ)‖ ≤ ‖ρOp hx g‖ * ‖ξ - Φx x (uj m) ξ‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖ξ - Φx x (uj m) ξ‖ :=
              mul_le_mul_of_nonneg_right (hρOp_norm hx g) (norm_nonneg _)
          _ = ‖Φx x (uj m) ξ - ξ‖ := by rw [one_mul, norm_sub_rev]
          _ < ε := by simpa only [dist_eq_norm] using hM₀ m hm
      exact hunif.continuous (Eventually.of_forall happrox_cont).frequently
    · have hEq : (fun g : G ↦ ρ x g ξ) = fun _ ↦ ξ := funext fun g ↦ by simp [ρ, hx]
      rw [hEq]
      exact continuous_const
  have hρ_bd (g : G) :
      IsBoundedMeasurableOpField (fiberBasis.{u, v} E) ν (fun x ↦ ρ x g) := by
    refine isBoundedMeasurableOpField_fiberBasis_of_inner (fun m n ↦ ?_)
      ⟨1, zero_le_one, Eventually.of_forall fun x ↦ (hρ_unit x).norm_le_one g⟩
    have hsplit : (fun x : X ↦ ⟪fiberBasis.{u, v} E m x, ρ x g (fiberBasis.{u, v} E n x)⟫_ℂ) =
        Gset.indicator (fun x ↦ ⟪fiberBasis.{u, v} E m x, ρ x g (fiberBasis.{u, v} E n x)⟫_ℂ) +
        Gsetᶜ.indicator
          (fun x ↦ ⟪fiberBasis.{u, v} E m x, fiberBasis.{u, v} E n x⟫_ℂ) := by
      ext x
      by_cases hx : x ∈ Gset
      · simp [hx]
      · simp [ρ, hx]
    rw [hsplit]
    refine Measurable.add ?_ ?_
    · refine measurable_of_tendsto_metrizable
        (f := fun j x ↦ Gset.indicator (fun y ↦
          ⟪fiberBasis.{u, v} E m y,
            Φx y (ConvolutionAlgebra.translateLIE g (uj j)) (fiberBasis.{u, v} E n y)⟫_ℂ) x)
        (fun j ↦ ?_) (tendsto_pi_nhds.mpr fun x ↦ ?_)
      · have hm : Measurable fun y : X ↦
            ⟪fiberBasis.{u, v} E m y,
              Φx y (ConvolutionAlgebra.translateLIE g (uj j)) (fiberBasis.{u, v} E n y)⟫_ℂ := by
          simpa only [inner_fiberBasis_left] using (isMeasurableSection_fiberBasis_iff _).mp
            ((hΦx_field _).1 _ (isSquareIntegrableSection_fiberBasis (ν := ν) hE n).1) m
        exact hm.indicator hGset_meas
      · by_cases hx : x ∈ Gset
        · simp_rw [Set.indicator_of_mem hx, hρ_eq hx g]
          exact ((innerSL ℂ (fiberBasis.{u, v} E m x)).continuous.tendsto _).comp
            (hρ_tendsto hx g (fiberBasis.{u, v} E n x))
        · simp [hx]
    · exact (he.2 m n).indicator hGset_meas.compl
  have hU_inter (g : G) (v : V) :
      U (π g v) = decomposableOp he ν (fun x ↦ ρ x g) (hρ_bd g) (U v) := by
    have hstep (j : ℕ) :
        U (π g (Φ (uj j) v)) =
          decomposableOp he ν (fun x ↦ ρ x g) (hρ_bd g) (U (Φ (uj j) v)) := by
      have h1 : π g (Φ (uj j) v) = Φ (ConvolutionAlgebra.translateLIE g (uj j)) v := by
        change (π g * Φ (uj j)) v = _
        rw [hΦ_trans g (uj j)]
      have hdec_eq :
          decomposableOp he ν (fun x ↦ Φx x (ConvolutionAlgebra.translateLIE g (uj j)))
              (hΦx_field _) =
            decomposableOp he ν (fun x ↦ (ρ x g).comp (Φx x (uj j)))
              ((hρ_bd g).comp (hΦx_field (uj j))) := by
        refine ContinuousLinearMap.ext fun a ↦ Quotient.inductionOn a fun s ↦ ?_
        change decomposableOp he ν (fun x ↦ Φx x (ConvolutionAlgebra.translateLIE g (uj j)))
            (hΦx_field _) (DirectIntegralL2.mk he ν s.val s.property) =
          decomposableOp he ν (fun x ↦ (ρ x g).comp (Φx x (uj j)))
            ((hρ_bd g).comp (hΦx_field (uj j))) (DirectIntegralL2.mk he ν s.val s.property)
        rw [decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
        filter_upwards [hGset_ae] with x hx
        change Φx x (ConvolutionAlgebra.translateLIE g (uj j)) (s.val x) =
          ρ x g (Φx x (uj j) (s.val x))
        rw [hρ_eq hx g, hρOp_Φx hx g (uj j) (s.val x)]
      rw [h1, hΦx_inter _ (hΦx_field _) v, hdec_eq,
        decomposableOp_comp he ν (fun x ↦ ρ x g) (fun x ↦ Φx x (uj j))
          (hρ_bd g) (hΦx_field (uj j)) (hST := (hρ_bd g).comp (hΦx_field (uj j))),
        ContinuousLinearMap.comp_apply, ← hΦx_inter (uj j) (hΦx_field (uj j)) v]
    have hL : Tendsto (fun j : ℕ ↦ U (π g (Φ (uj j) v))) atTop (𝓝 (U (π g v))) :=
      ((U.continuous.comp (π g).continuous).tendsto v).comp (huj_op v)
    have hR : Tendsto (fun j : ℕ ↦ U (π g (Φ (uj j) v))) atTop
        (𝓝 (decomposableOp he ν (fun x ↦ ρ x g) (hρ_bd g) (U v))) := by
      refine (((decomposableOp he ν (fun x ↦ ρ x g) (hρ_bd g)).continuous.comp
        U.continuous).tendsto v |>.comp (huj_op v)).congr fun j ↦ (hstep j).symm
    exact tendsto_nhds_unique hL hR
  exact ⟨ρ, hρ_bd, hρ_unit, hρ_cont, hU_inter⟩

private theorem exists_irreducible_directIntegral_borel
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [SeparableSpace V] [Nontrivial V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsUnitary) (hcont : ∀ v : V, Continuous fun g : G ↦ π g v) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (ν : Measure X)
      (_ : SFinite ν) (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x))
      (_ : ∀ x, InnerProductSpace ℂ (H x)) (_ : ∀ x, CompleteSpace (H x))
      (e : ℕ → ∀ x : X, H x) (he : MeasureTheory.IsFundamentalMeasurableSeq e)
      (ρ : ∀ x : X, ContRepresentation ℂ G (H x))
      (hbd : ∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e ν (fun x ↦ ρ x g)),
      (∀ x, (∀ w : H x, Continuous fun g : G ↦ ρ x g w) ∧ (ρ x).IsUnitary) ∧
        (∀ᵐ x ∂ν, Nontrivial (H x) ∧ (ρ x).IsUnitary ∧
          ∀ T : H x →L[ℂ] H x, (∀ g : G, T ∘L ρ x g = ρ x g ∘L T) →
            ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (H x)) ∧
        ∃ U : V ≃ₗᵢ[ℂ] MeasureTheory.DirectIntegralL2 he ν,
          ∀ (g : G) (v : V),
            U (π g v) = MeasureTheory.decomposableOp he ν (fun x ↦ ρ x g) (hbd g) (U v) := by
  let M : VonNeumannAlgebra V :=
    (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π g : V →L[ℂ] V))).commutant
  obtain ⟨A, hA_le_M, hA_comm, hA_max⟩ := VonNeumannAlgebra.exists_maximal_abelian_le M
  obtain ⟨X, htopX, hpolX, hmeasX, hborelX, hstdX, ν, hν_fin, E, hE, U, hE_ae, hdiag_mem,
      C, hC_adjoin, hC_diag⟩ := VonNeumannAlgebra.exists_spectral_directIntegral.{u, v} hA_comm
  obtain ⟨Gset, Φx, uj, hGset_meas, hGset_ae, hΦx_norm, hΦx_sub, hΦx_mul, hΦx_field, hΦx_inter,
      huj_norm, huj_mul, huj_op, hΦx_uj_basis⟩ :=
    disintegrate_convolution_algebra hπ hcont hA_le_M hE U hdiag_mem
  obtain ⟨ρ, hρ_bd, hρ_unit, hρ_cont, hU_inter⟩ :=
    reconstruct_fiber_reps hπ hcont hE U Gset hGset_meas hGset_ae Φx hΦx_norm hΦx_sub hΦx_mul
      hΦx_field hΦx_inter uj huj_norm huj_mul huj_op hΦx_uj_basis
  have hae_irr := ae_irreducible_of_maximal_abelian hπ hA_max hE U hE_ae C hC_adjoin hC_diag
    ρ hρ_unit hρ_cont hρ_bd hU_inter
  exact ⟨X, hmeasX, hstdX, ν, inferInstance, FiberSpace.{u, v} E, inferInstance, inferInstance,
    inferInstance, fiberBasis.{u, v} E, isFundamentalMeasurableSeq_fiberBasis.{u, v} hE,
    ρ, hρ_bd, fun x ↦ ⟨hρ_cont x, hρ_unit x⟩, hae_irr, U, hU_inter⟩

/-- **Mautner–Segal Direct-Integral Decomposition**: every strongly continuous unitary
representation of a second-countable locally compact topological group $G$ on a separable
nontrivial complete complex Hilbert space $V$ admits a direct-integral decomposition into
irreducible unitary representations over a standard Borel $s$-finite measure space. -/
theorem exists_irreducible_directIntegral
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [SeparableSpace V] [Nontrivial V] {π : ContRepresentation ℂ G V}
    (hπ : π.IsUnitary) (hcont : ∀ v : V, Continuous fun g : G ↦ π g v) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (ν : Measure X)
      (_ : SFinite ν) (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x))
      (_ : ∀ x, InnerProductSpace ℂ (H x)) (_ : ∀ x, CompleteSpace (H x))
      (e : ℕ → ∀ x : X, H x) (he : MeasureTheory.IsFundamentalMeasurableSeq e)
      (ρ : ∀ x : X, ContRepresentation ℂ G (H x))
      (hbd : ∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e ν (fun x ↦ ρ x g)),
      (∀ x, (∀ w : H x, Continuous fun g : G ↦ ρ x g w) ∧ (ρ x).IsUnitary) ∧
        (∀ᵐ x ∂ν, Nontrivial (H x) ∧ (ρ x).IsUnitary ∧
          ∀ T : H x →L[ℂ] H x, (∀ g : G, T ∘L ρ x g = ρ x g ∘L T) →
            ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (H x)) ∧
        ∃ U : V ≃ₗᵢ[ℂ] MeasureTheory.DirectIntegralL2 he ν,
          ∀ (g : G) (v : V),
            U (π g v) = MeasureTheory.decomposableOp he ν (fun x ↦ ρ x g) (hbd g) (U v) :=
  @exists_irreducible_directIntegral_borel G _ _ _ _ _ (borel G)
    (@BorelSpace.mk G _ (borel G) rfl) V _ _ _ _ _ π hπ hcont

end MainTheorem

end ContRepresentation
