/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFibres
public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativePacketRank

/-!
# Slow cycles and uniqueness of native histories

## Main results

* `NativeTorusLift.exists_small_cycle_and_history_rank` gives a slow cycle for the history
  factor and identifies the almost-everywhere rank under closed-chain norm comparison.
* `NativeTorusLift.ae_unique_history` gives a unique history over Haar-almost every phase.

## References

* S. Akiyama, M. Barge, V. Berthé, J.-Y. Lee and A. Siegel, *On the Pisot substitution
  conjecture*, in Mathematics of Aperiodic Order, Progr. Math. 309 (2015), 33–72.
  DOI 10.1007/978-3-0348-0903-0_2.
* Chunqing Liu and Chuyu Liu, *Pure discrete spectrum for irreducible Pisot substitutions*
  (2026).
-/

public section

noncomputable section
open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace PaperLib.Pisot.Native.NativeTorusLift

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
  {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}
  (d : NativeTorusLift σ β ℓ)
  [MeasurableSpace d.historyGroup] [BorelSpace d.historyGroup]

/-- For a primitive irreducible Pisot substitution on at least two letters with Perron lengths
`ℓ`, the history factor yields a nonzero closed chain whose normalized iterates tend to zero.
If closed-chain norms are comparable, Haar-almost every fibre has cardinality one. -/
theorem exists_small_cycle_and_history_rank [Nat.AtLeastTwo AlphabetSize.card]
    (hP : IsIrreduciblePisot σ β) (o : NativeHistory hp hl) :
    let hb := (zero_lt_one.trans hP.right.left).ne'
    (∃ C : Chain, C ≠ 0 ∧ boundary C = 0 ∧
      Tendsto (fun n : ℕ ↦ Strip.chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n) atTop (𝓝 0)) ∧
    (CycleNormComparison σ → ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ((d.historyFactor hb o) ⁻¹' {g}).encard = 1) := by
  let : MeasurableSpace (NativeHistory hp hl) := borel _
  let : BorelSpace (NativeHistory hp hl) := ⟨rfl⟩
  have hβ : 1 < β := hP.right.left
  let hb := (zero_lt_one.trans hβ).ne'
  let p := d.historyFactor hb o
  let u := NativeHistory.projection hp hl
  let F : C(NativeHistory hp hl, NativeHistory hp hl) :=
    ⟨NativeHistory.inflation hp hl, (NativeHistory.inflation hp hl).continuous⟩
  let A : C(d.historyGroup, d.historyGroup) :=
    ⟨d.affineInflation hb o, (d.affineInflation hb o).continuous⟩
  have hfiner (x y : NativeHistory hp hl) (h : p x = p y) :
      d.phase (u x) = d.phase (u y) := by
    dsimp only [u]
    rw [NativeHistory.projection_def]
    exact (d.historyFactor_eq_iff hb o x y).mp h 0
  obtain ⟨c, hc, hcard, hgood⟩ := d.exists_dense_disjoint_history_fibres hβ o
  rw [← NativeHistory.projection_def hp hl] at hgood
  have hdis : RegularRowsTileDisjoint p c u := by
    intro w hw j k hjk
    obtain ⟨_, hrows⟩ := d.regularEnumerations_subset_disjointPacketSet p u c hfiner hgood hw
    exact (hrows j k hjk).right
  have hF : Bijective F := (NativeHistory.inflation hp hl).bijective
  have hA : Injective A := (d.affineInflation hb o).injective
  have hs := d.historyFactor_inflation hb o
  have hu := NativeHistory.projection_inflation hp hl
  obtain ⟨hreg, C, hne, hcl, hsmall⟩ := exists_small_cycle_of_regular_packets
    σ β ℓ hp hP hl d u (NativeHistory.flow hp hl hb)
    (NativeHistory.projection_isSemiconjugacy hp hl hb).semiconj
    p d.historyRotation d.continuous_historyRotation d.denseRange_historyRotation
    (d.historyFactor_flow hb o) hfiner F A hF hA hs hu d.historyHaar c hcard hdis hc
  refine ⟨⟨C, hne, hcl, hsmall⟩, fun hcompare ↦ ?_⟩
  have hle := native_packet_rank_le_one_of_small_cycle σ β ℓ hp.nonerasing hP hl hcompare
    d p u hfiner F A hF hA hs hu hreg hdis C hne hcl hsmall
  have hc1 : c = 1 := by omega
  simpa only [hc1, Nat.cast_one] using hcard

/-- Under closed-chain norm comparison the native history factor has rank one almost
everywhere for primitive irreducible Pisot substitutions on at least two letters. -/
theorem ae_history_fibre_encard_one [Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card]
    (hP : IsIrreduciblePisot σ β) (hcompare : CycleNormComparison σ)
    (o : NativeHistory hp hl) :
    let hb := (zero_lt_one.trans hP.right.left).ne'
    ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ((d.historyFactor hb o) ⁻¹' {g}).encard = 1 :=
  (d.exists_small_cycle_and_history_rank hP o).right hcompare

/-- Under the same Pisot and norm-comparison hypotheses, Haar-almost every phase has a
unique history above it. -/
theorem ae_unique_history [Nat.AtLeastTwo PaperLib.Pisot.Native.AlphabetSize.card]
    (hP : IsIrreduciblePisot σ β) (hcompare : CycleNormComparison σ)
    (o : NativeHistory hp hl) :
    let hb := (zero_lt_one.trans hP.right.left).ne'
    ∀ᵐ g ∂(d.historyHaar : Measure d.historyGroup),
      ∃! x : NativeHistory hp hl, d.historyFactor hb o x = g := by
  let hb := (zero_lt_one.trans hP.right.left).ne'
  filter_upwards [d.ae_history_fibre_encard_one hP hcompare o] with g hg
  obtain ⟨x,hx⟩ := d.historyFactor_surjective hb o g
  refine ⟨x,hx,fun y hy => ?_⟩
  exact Set.encard_le_one_iff.mp hg.le y x hy hx

end PaperLib.Pisot.Native.NativeTorusLift
