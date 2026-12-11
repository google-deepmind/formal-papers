/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.ProjectedPacketRegular

/-!
# The coincidence-rank bound for a native history realization

## Main results

* `exists_small_cycle_of_regular_packets` constructs a slow cycle for every positive rank.
* `native_packet_rank_le_one_of_small_cycle` rules out distinct regular rows by comparison
  with the fast cycle of two parents whose descendants stay disjoint.
* `native_packet_rank_le_one` bounds the almost-everywhere rank of the history factor.

## References

* S. Akiyama, M. Barge, V. Berthé, J.-Y. Lee and A. Siegel, *On the Pisot substitution
  conjecture*, in Mathematics of Aperiodic Order, Progr. Math. 309 (2015), 33–72.
  DOI 10.1007/978-3-0348-0903-0_2.
* Chunqing Liu and Chuyu Liu, *Pure discrete spectrum for irreducible Pisot substitutions*
  (2026).
-/

public section

noncomputable section
namespace PaperLib.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Function Filter MeasureTheory PaperLib.Pisot.Geometry PaperLib.Pisot.Observation
open scoped Topology

/-- Let `σ` be a primitive irreducible Pisot substitution on at least two letters with
eigenvalue `β` and Perron lengths `ℓ`. Suppose a compact metrizable history flow projects to
the suspension and factors onto a dense rotation on a compact metrizable abelian group. The
factor refines the native phase, and bijective history inflation intertwines the projection
with native inflation and the factor with an injective map. If Haar-almost every fibre has
cardinality `c > 0` and distinct regular rows are tile-disjoint, then
`(regularEnumerations p c).Nonempty` and there is a nonzero closed chain `C` with
`Strip.chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n → 0`. -/
theorem exists_small_cycle_of_regular_packets [Nat.AtLeastTwo AlphabetSize.card]
    {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hprim : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (d : NativeTorusLift σ β ℓ) (π : C(X, Suspension σ ℓ)) (φ : Flow ℝ X)
    (hπflow : ∀ t x, π (φ t x) = translate σ ℓ t (π x))
    (p : C(X, G)) (ρ : ℝ →+ G) (hρ : Continuous ρ) (hd : DenseRange ρ)
    (hequiv : ∀ t z, p (φ t z) = ρ t + p z)
    (hfiner : ∀ x y, p x = p y → d.phase (π x) = d.phase (π y))
    (F : C(X, X)) (A : C(G, G)) (hF : Bijective F) (hA : Injective A)
    (hs : Semiconj p F A) (hπ : Semiconj π F (nativeInflation σ β ℓ hprim.nonerasing hlen))
    (m : ProbabilityMeasure G) [Measure.IsAddHaarMeasure (m : Measure G)] (c : ℕ)
    (hcard : ∀ᵐ g ∂(m : Measure G), (p ⁻¹' {g}).encard = c)
    (hdis : RegularRowsTileDisjoint p c π) (hpos : 0 < c) :
    (regularEnumerations p c).Nonempty ∧
      ∃ C : Chain, C ≠ 0 ∧ boundary C = 0 ∧
        Tendsto (fun n : ℕ ↦ Strip.chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n) atTop (𝓝 0) := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hdense : Dense {g : G | (p ⁻¹' {g}).encard = c} := (m : Measure G).dense_of_ae hcard
  obtain ⟨P,Q,hPQ,i,u,_,hneq⟩ := exists_projected_complete_packets_unequal_tile_multiplicity
    σ β hprim hP ℓ hlen.left d π φ hπflow p ρ hρ hequiv hfiner hpos hdense 1 zero_lt_one
  have hreg : (regularEnumerations p c).Nonempty := by
    by_contra! h
    have hx := P.property
    simp [completePackets_def,h] at hx
  let : CompactSpace (completePackets p c) :=
    isCompact_iff_compactSpace.mp (isClosed_closure (s := regularEnumerations p c)).isCompact
  let Y := samePhasePairs (packetPhase p c)
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isClosed_samePhasePairs (packetPhase p
      c)).isCompact
  let ψ : Flow ℝ G :=
    { toFun := fun t g ↦ ρ t+g
      cont' := (hρ.comp continuous_fst).add continuous_snd
      map_add' := fun t s g ↦ by simp [add_assoc]
      map_zero' := fun g ↦ by simp }
  have hψ (t : ℝ) : Semiconj p (φ t) (ψ t) := hequiv t
  let flow := samePhaseFlow (packetPhase p c) (completePacketFlow p c φ ψ hψ) ψ
    (packetPhase_semiconj p c φ ψ hψ)
  let L (w : Y) := π ∘ w.val.fst.val.snd
  let R (w : Y) := π ∘ w.val.snd.val.snd
  have hL (j : Fin c) : Continuous (fun w ↦ L w j) := by
    dsimp only [L, Function.comp_apply]
    fun_prop
  have hR (j : Fin c) : Continuous (fun w ↦ R w j) := by
    dsimp only [R, Function.comp_apply]
    fun_prop
  have hphase (w : Y) (T : Suspension σ ℓ) (hT : T ∈ range (L w) ∪ range (R w)) :
      ∃ x, π x=T ∧ p x=w.val.fst.val.fst := by
    rcases hT with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨_,rfl,completePacket_row_phase w.val.fst j⟩
    · exact ⟨_,rfl,(completePacket_row_phase w.val.snd j).trans w.property.symm⟩
  have hcom (w : Y) (T : Suspension σ ℓ) (hT : T ∈ range (L w) ∪ range (R w))
      (U : Suspension σ ℓ) (hU : U ∈ range (L w) ∪ range (R w)) : d.phase T = d.phase U := by
    obtain ⟨x,rfl,hx⟩ := hphase w T hT
    obtain ⟨y,rfl,hy⟩ := hphase w U hU
    exact hfiner _ _ (hx.trans hy.symm)
  obtain ⟨δ,hδ,hsep⟩ := projected_regular_row_separation d hlen.left π p hfiner hdis
  obtain ⟨B,hB,hnull,hdet⟩ := exists_closed_null_native_packet_event flow d hlen.left L R hL hR hcom
    (fun μ hμ ↦ invariant_ae_permuted_projected_rows p c π φ ψ hψ hd (fun _ _ ↦ rfl)
      m hcard hδ hsep μ hμ)
  let w : Y := ⟨(P,Q),hPQ⟩
  let pair := projectedPacketImageIterate p c F A hF hA hs w
  have hi (n : ℕ) (j : Fin c) := projectedPacketImageIterate_rows p c F A hF hA hs π
    (nativeInflation σ β ℓ hprim.nonerasing hlen) hπ w n j
  refine ⟨hreg, ?_⟩
  exact exists_small_cycle_of_observed_packet_pair flow hB hnull σ β ℓ hprim
    hP hlen d hpos (L w) (R w)
    (fun j ↦ hcom w _ (Or.inl (mem_range_self _)) _ (Or.inl (mem_range_self j)))
    (fun j ↦ hcom w _ (Or.inl (mem_range_self _)) _ (Or.inr (mem_range_self j)))
    u i hneq L R pair (fun t y j ↦ hπflow t (y.val.fst.val.snd j))
    (fun t y j ↦ hπflow t (y.val.snd.val.snd j))
    (fun n j ↦ (hi n j).left) (fun n j ↦ (hi n j).right) hdet

/-- Suppose the factor refines the native phase, intertwines inflation and has a
regular enumeration of size `c` with tile-disjoint rows. For an irreducible Pisot substitution
with Perron lengths and closed-chain norm comparison, a nonzero closed chain of sub-Perron
growth forces `c ≤ 1`. -/
theorem native_packet_rank_le_one_of_small_cycle
    {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hσ : Nonerasing σ)
    (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (hcompare : CycleNormComparison σ) (d : NativeTorusLift σ β ℓ) (p : C(X, G))
    (π : X → Suspension σ ℓ) (hfiner : ∀ x y, p x = p y → d.phase (π x) = d.phase (π y))
    (F : C(X, X)) (A : C(G, G)) (hF : Bijective F) (hA : Injective A) (hs : Semiconj p F A)
    (hπ : Semiconj π F (nativeInflation σ β ℓ hσ hlen)) {c : ℕ}
    (hreg : (regularEnumerations p c).Nonempty) (hdis : RegularRowsTileDisjoint p c π)
    (C : Chain) (hne : C ≠ 0) (hcl : boundary C = 0)
    (hsmall : Tendsto (fun n : ℕ ↦ Strip.chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n)
      atTop (𝓝 0)) : c ≤ 1 := by
  by_contra! hc
  obtain ⟨i, j, z, hover, hfast⟩ := exists_disjoint_parents_of_regular_packet σ β ℓ hσ
    hlen d p π hfiner F A hF hA hs hπ hc hreg hdis
  exact cut_cycle_excludes_disjoint_overlapping_parents σ β ℓ hP hlen hcompare C hne hcl hsmall
    i j z hover hfast

/-- A finite almost-everywhere fibre rank of an inflating compact history
realization of the native Pisot flow is at most one when different
regular histories have tile-disjoint projections. Both signed cycles are
constructed in the native group algebra. -/
theorem native_packet_rank_le_one [Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card]
    {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hprim : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (hcompare : CycleNormComparison σ)
    (d : NativeTorusLift σ β ℓ) (π : C(X, Suspension σ ℓ)) (φ : Flow ℝ X)
    (hπflow : ∀ t x, π (φ t x) = translate σ ℓ t (π x))
    (p : C(X, G)) (ρ : ℝ →+ G) (hρ : Continuous ρ) (hd : DenseRange ρ)
    (hequiv : ∀ t z, p (φ t z) = ρ t + p z)
    (hfiner : ∀ x y, p x = p y → d.phase (π x) = d.phase (π y))
    (F : C(X, X)) (A : C(G, G)) (hF : Bijective F) (hA : Injective A)
    (hs : Semiconj p F A) (hπ : Semiconj π F (nativeInflation σ β ℓ hprim.nonerasing hlen))
    (m : ProbabilityMeasure G) [Measure.IsAddHaarMeasure (m : Measure G)] (c : ℕ)
    (hcard : ∀ᵐ g ∂(m : Measure G), (p ⁻¹' {g}).encard = c)
    (hdis : RegularRowsTileDisjoint p c π) : c ≤ 1 := by
  by_cases hpos : 0 < c
  · obtain ⟨hreg, C, hne, hcl, hsmall⟩ := exists_small_cycle_of_regular_packets
      σ β ℓ hprim hP hlen d π φ hπflow p ρ hρ hd hequiv hfiner F A hF hA hs hπ m c hcard hdis hpos
    exact native_packet_rank_le_one_of_small_cycle σ β ℓ hprim.nonerasing hP hlen hcompare
      d p π hfiner F A hF hA hs hπ hreg hdis C hne hcl hsmall
  · omega

end PaperLib.Pisot.Native
