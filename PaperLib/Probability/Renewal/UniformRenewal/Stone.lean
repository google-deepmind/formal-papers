module

public import PaperLib.Probability.Renewal.Blackwell.NonLattice
public import PaperLib.Probability.Renewal.SpreadOut
public import PaperLib.Probability.Renewal.UniformRenewal.Defective

import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Lattice.Renewal
import TauCeti.Probability.Renewal.LocalBound

/-!
# Spread-Out Half-Line Laws, Independent Sums, and Stone's Renewal Decomposition

This module develops regularity transfer from real Lebesgue measure to half-line interarrival laws,
absolute continuity of sums of independent random variables when one summand is absolutely
continuous, and Stone's additive decomposition of the renewal measure $U = \sum_{n=0}^\infty
\mu^{*n}$ of a probability measure $\mu$ on $\mathbb{R}_{\ge 0}$ whose real pushforward is
spread-out.

1. **Half-line spread-out laws and absolute continuity**: if $\mu \mapsto \mathbb{R}$ is
   spread-out, then $\mu$ is non-lattice with $\mu(\{0\}) < 1$; if $\mu \mapsto \mathbb{R}$ is
   absolutely continuous with respect to Lebesgue measure (for instance, for a sum $X + Y$ of
   independent nonnegative random variables where $X$ has an absolutely continuous law), then
   $\mu \mapsto \mathbb{R}$ is spread-out, $\mu(\{0\}) = 0$, and $\mu$ is non-lattice.
2. **Stone's renewal decomposition**: for every probability measure $\mu$ on $\mathbb{R}_{\ge 0}$
   such that $\mu \mapsto \mathbb{R}$ is spread-out, its renewal measure splits as
   $U = W_1 + \nu_{\mathrm{ac}}$ where $W_1$ is a finite measure on $\mathbb{R}_{\ge 0}$ and
   $\nu_{\mathrm{ac}} = (\mathrm{nnvolume}).\mathrm{withDensity}(\mathrm{ofReal} \circ p)$ has a
   nonnegative bounded measurable half-line Lebesgue density $p : \mathbb{R}_{\ge 0} \to \mathbb{R}$
   converging at infinity to the renewal rate $r = ((\int u\,d\mu(u))^{-1}).\mathrm{toReal}$.

## Main declarations

- `ProbabilityTheory.IndepFun.absolutelyContinuous_map_add_volume`,
  `ProbabilityTheory.IndepFun.absolutelyContinuous_map_coe_add_volume`,
  `ProbabilityTheory.IndepFun.isSpreadOut_map_coe_add_of_hasLaw_expMeasure`: absolute continuity
  and spread-outness for independent sums $X + Y$ on $\mathbb{R}$ and $\mathbb{R}_{\ge 0}$.
- `MeasureTheory.Measure.not_isLattice_of_isSpreadOut_map_coe`,
  `MeasureTheory.Measure.measure_singleton_zero_lt_one_of_isSpreadOut_map_coe`,
  `MeasureTheory.Measure.isSpreadOut_map_coe_of_absolutelyContinuous`,
  `MeasureTheory.Measure.measure_singleton_zero_eq_zero_of_absolutelyContinuous_map_coe`,
  `MeasureTheory.Measure.not_isLattice_of_absolutelyContinuous_map_coe`: automatic non-lattice,
  no-zero-atom, and spread-out consequences on $\mathbb{R}_{\ge 0}$.
- `MeasureTheory.Measure.exists_stone_renewalMeasure_decomposition`: Stone's decomposition
  $U = W_1 + \mathrm{nnvolume.withDensity}(\mathrm{ofReal} \circ p)$ with `IsFiniteMeasure W₁` and
  `Tendsto p atTop (𝓝 (((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal))`.

## References

* Volker Betz, Steffen Polzer, *A functional central limit theorem for Polaron path measures*,
  arXiv:2106.06447 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti
open scoped ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

section IndependentSumAC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- If `X, Y : Ω → ℝ` are independent on a finite measure space and `P.map X ≪ volume`, then the
law `P.map (X + Y)` of their sum is absolutely continuous with respect to Lebesgue measure. -/
theorem IndepFun.absolutelyContinuous_map_add_volume {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hindep : X ⟂ᵢ[P] Y)
    (hac : P.map X ≪ volume) :
    P.map (fun ω ↦ X ω + Y ω) ≪ volume := by
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have : IsFiniteMeasure (P.map Y) := Measure.isFiniteMeasure_map P Y
  have hsum : P.map (fun ω ↦ X ω + Y ω) = P.map Y ∗ P.map X := by
    change P.map (X + Y) = P.map Y ∗ P.map X
    rw [hindep.map_add_eq_map_conv_map₀ hX hY, Measure.conv_comm]
  rw [hsum]
  exact Measure.conv_absolutelyContinuous hac

/-- If `X, Y : Ω → ℝ≥0` are independent on a finite measure space and the real pushforward of `X`
is absolutely continuous with respect to Lebesgue measure, then the real pushforward of `X + Y` is
absolutely continuous with respect to Lebesgue measure. -/
theorem IndepFun.absolutelyContinuous_map_coe_add_volume {X Y : Ω → ℝ≥0}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hindep : X ⟂ᵢ[P] Y)
    (hac : (P.map X).map ((↑) : ℝ≥0 → ℝ) ≪ volume) :
    (P.map (fun ω ↦ X ω + Y ω)).map ((↑) : ℝ≥0 → ℝ) ≪ volume := by
  let X' : Ω → ℝ := fun ω ↦ (X ω : ℝ)
  let Y' : Ω → ℝ := fun ω ↦ (Y ω : ℝ)
  have hX' : AEMeasurable X' P := measurable_coe_nnreal_real.comp_aemeasurable hX
  have hY' : AEMeasurable Y' P := measurable_coe_nnreal_real.comp_aemeasurable hY
  have hindep' : X' ⟂ᵢ[P] Y' :=
    hindep.comp measurable_coe_nnreal_real measurable_coe_nnreal_real
  have hac' : P.map X' ≪ volume := by
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_coe_nnreal_real.aemeasurable hX] at hac
  have hmap : (P.map (fun ω ↦ X ω + Y ω)).map ((↑) : ℝ≥0 → ℝ) = P.map (fun ω ↦ X' ω + Y' ω) := by
    change (P.map (X + Y)).map ((↑) : ℝ≥0 → ℝ) = P.map (fun ω ↦ X' ω + Y' ω)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_coe_nnreal_real.aemeasurable (hX.add hY)]
    rfl
  rw [hmap]
  exact hindep'.absolutelyContinuous_map_add_volume hX' hY' hac'

end IndependentSumAC

end ProbabilityTheory

namespace MeasureTheory.Measure

section HalfLineSpreadOut

private def nnrealCoeAddHom : ℝ≥0 →+ ℝ where
  toFun := (↑)
  map_zero' := NNReal.coe_zero
  map_add' := NNReal.coe_add

/-- If a Borel probability measure `μ` on `ℝ≥0` has real pushforward absolutely continuous with
respect to Lebesgue measure, then its real pushforward is spread-out. -/
theorem isSpreadOut_map_coe_of_absolutelyContinuous {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (hac : μ.map ((↑) : ℝ≥0 → ℝ) ≪ volume) :
    (μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut := by
  refine isSpreadOut_of_not_mutuallySingular_volume fun hsing ↦ ?_
  have hzero := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hsing
  exact NeZero.ne (μ.map ((↑) : ℝ≥0 → ℝ)) hzero

/-- If `μ.map ((↑) : ℝ≥0 → ℝ) ≪ volume`, then `μ` has no atom at `0`. -/
theorem measure_singleton_zero_eq_zero_of_absolutelyContinuous_map_coe {μ : Measure ℝ≥0}
    (hac : μ.map ((↑) : ℝ≥0 → ℝ) ≪ volume) :
    μ {0} = 0 := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' ({0} : Set ℝ) = ({0} : Set ℝ≥0) := by
    ext x
    simp
  rw [← hpre, ← Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton (0 : ℝ))]
  exact hac Real.volume_singleton

/-- Every Borel measure `μ` on `ℝ≥0` whose real pushforward is spread-out is non-lattice
(`¬ μ.IsLattice`). -/
theorem not_isLattice_of_isSpreadOut_map_coe {μ : Measure ℝ≥0} [SFinite μ]
    (hμ : (μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut) :
    ¬ μ.IsLattice := by
  rw [isLattice_iff]
  rintro ⟨a, ha⟩
  obtain ⟨n, -, hnsing⟩ := isSpreadOut_iff.1 hμ
  have hpow_span : (μ.convolutionPower n).IsLatticeSpan a := ha.convolutionPower n
  let S : Set ℝ := range fun k : ℕ ↦ ((k : ℝ≥0) * a : ℝ)
  have hS_meas : MeasurableSet S := (Set.countable_range _).measurableSet
  have hvol_S : volume S = 0 := (Set.countable_range _).measure_zero volume
  have hmap_compl : ((μ.map ((↑) : ℝ≥0 → ℝ)).convolutionPower n) Sᶜ = 0 := by
    have hhom : (μ.map ((↑) : ℝ≥0 → ℝ)).convolutionPower n =
        (μ.convolutionPower n).map ((↑) : ℝ≥0 → ℝ) :=
      (μ.map_convolutionPower nnrealCoeAddHom measurable_coe_nnreal_real n).symm
    rw [hhom, Measure.map_apply measurable_coe_nnreal_real hS_meas.compl]
    have hsub : ((↑) : ℝ≥0 → ℝ) ⁻¹' Sᶜ ⊆ (range fun k : ℕ ↦ (k : ℝ≥0) * a)ᶜ := by
      intro x hx hmem
      obtain ⟨k, rfl⟩ := hmem
      exact hx ⟨k, rfl⟩
    exact measure_mono_null hsub hpow_span.measure_compl_range
  exact hnsing ⟨Sᶜ, hS_meas.compl, hmap_compl, by simpa using hvol_S⟩

/-- Every probability measure `μ` on `ℝ≥0` whose real pushforward is spread-out satisfies
`μ {0} < 1`. -/
theorem measure_singleton_zero_lt_one_of_isSpreadOut_map_coe {μ : Measure ℝ≥0}
    [IsProbabilityMeasure μ] (hμ : (μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut) :
    μ {0} < 1 := by
  have hnot := not_isLattice_of_isSpreadOut_map_coe hμ
  by_contra hge
  push Not at hge
  have hae : ∀ᵐ x ∂μ, x ∈ ({0} : Set ℝ≥0) :=
    (mem_ae_iff_prob_eq_one (measurableSet_singleton 0)).2 (le_antisymm prob_le_one hge)
  refine hnot (isLattice_iff.2 ⟨1, ⟨one_pos, ?_⟩⟩)
  filter_upwards [hae] with x hx
  exact ⟨0, by simp [mem_singleton_iff.mp hx]⟩

/-- If `μ : Measure ℝ≥0` is a probability measure with `μ.map ((↑) : ℝ≥0 → ℝ) ≪ volume`, then `μ`
is non-lattice. -/
theorem not_isLattice_of_absolutelyContinuous_map_coe {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (hac : μ.map ((↑) : ℝ≥0 → ℝ) ≪ volume) :
    ¬ μ.IsLattice :=
  not_isLattice_of_isSpreadOut_map_coe (isSpreadOut_map_coe_of_absolutelyContinuous hac)

end HalfLineSpreadOut

end MeasureTheory.Measure

namespace ProbabilityTheory

/-- If `X, Y : Ω → ℝ≥0` are independent on a probability space and `(X ω : ℝ)` has law
`expMeasure r` (`r > 0` automatic on a probability space), then the law of `X + Y` has a
spread-out pushforward to `ℝ`. -/
theorem IndepFun.isSpreadOut_map_coe_add_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ≥0} {r : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hindep : X ⟂ᵢ[P] Y)
    (hlaw : HasLaw (fun ω ↦ (X ω : ℝ)) (expMeasure r) P) :
    ((P.map (fun ω ↦ X ω + Y ω)).map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut := by
  have hacX : (P.map X).map ((↑) : ℝ≥0 → ℝ) ≪ volume := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_coe_nnreal_real.aemeasurable hX]
    change P.map (fun ω ↦ (X ω : ℝ)) ≪ volume
    rw [hlaw.map_eq, TauCeti.Probability.expMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  exact Measure.isSpreadOut_map_coe_of_absolutelyContinuous
    (hindep.absolutelyContinuous_map_coe_add_volume hX hY hacX)

end ProbabilityTheory

namespace MeasureTheory.Measure

section StoneDecomposition

private instance isFiniteMeasure_finset_sum {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ≥0)
    [∀ i, IsFiniteMeasure (m i)] : IsFiniteMeasure (∑ i ∈ s, m i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; infer_instance
  | cons a s _ ihs => rw [Finset.sum_cons]; infer_instance

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ≥0)
    (t : Set ℝ≥0) : (∑ i ∈ s, m i) t = ∑ i ∈ s, m i t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ihs => rw [Finset.sum_cons, Finset.sum_cons, _root_.add_apply, ihs]

/-- Euclidean division decomposition of `μ.renewalMeasure` along a positive block length `k ≥ 1`. -/
private lemma renewalMeasure_eq_sum_range_conv_renewalMeasure_convolutionPower
    {μ : Measure ℝ≥0} [IsFiniteMeasure μ] {k : ℕ} (hk : 1 ≤ k) :
    μ.renewalMeasure =
      (∑ j ∈ Finset.range k, μ.convolutionPower j) ∗ (μ.convolutionPower k).renewalMeasure := by
  have hk0 : 0 < k := hk
  have hpow_mul (q : ℕ) : (μ.convolutionPower k).convolutionPower q =
      μ.convolutionPower (k * q) := by
    induction q with
    | zero => simp
    | succ q ih => rw [convolutionPower_succ, ih, Nat.mul_succ, convolutionPower_add]
  have hfin_conv (s : Finset ℕ) :
      (∑ j ∈ s, μ.convolutionPower j) ∗ (μ.convolutionPower k).renewalMeasure =
        ∑ j ∈ s, μ.convolutionPower j ∗ (μ.convolutionPower k).renewalMeasure := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ihs => rw [Finset.sum_cons, Finset.sum_cons, Measure.add_conv, ihs]
  ext s hs
  rw [hfin_conv, finset_sum_measure_apply, renewalMeasure_apply]
  have hterm (j : ℕ) : (μ.convolutionPower j ∗ (μ.convolutionPower k).renewalMeasure) s =
      ∑' q : ℕ, μ.convolutionPower (k * q + j) s := by
    rw [renewalMeasure_def, Measure.conv_sum, Measure.sum_apply _ hs]
    exact tsum_congr fun q ↦ by rw [hpow_mul, Measure.conv_comm, ← convolutionPower_add]
  simp_rw [hterm]
  let e : (Fin k × ℕ) ≃ ℕ :=
    { toFun := fun p ↦ k * p.2 + p.1.val
      invFun := fun n ↦ (⟨n % k, Nat.mod_lt n hk0⟩, n / k)
      left_inv := fun ⟨⟨j, hj⟩, q⟩ ↦ by
        ext <;> dsimp only
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        · rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt hj, add_zero]
      right_inv := fun n ↦ Nat.div_add_mod n k }
  let f₀ : Fin k → ℕ → ℝ≥0∞ := fun i q ↦ μ.convolutionPower (k * q + i.val) s
  calc
    (∑' n : ℕ, μ.convolutionPower n s)
      = ∑' p : Fin k × ℕ, f₀ p.1 p.2 := (Equiv.tsum_eq e (fun n ↦ μ.convolutionPower n s)).symm
    _ = ∑' i : Fin k, ∑' q : ℕ, f₀ i q := _root_.tsum_prod
    _ = ∑ j ∈ Finset.range k, ∑' q : ℕ, μ.convolutionPower (k * q + j) s := by
      rw [tsum_fintype]
      exact Fin.sum_univ_eq_sum_range (fun j ↦ ∑' q : ℕ, μ.convolutionPower (k * q + j) s) k

/-- First-hit renewal identity for an additive measure splitting `(λ + ν).renewalMeasure`:
`(λ + ν).renewalMeasure = ν.renewalMeasure + ν.renewalMeasure ∗ λ ∗ (λ + ν).renewalMeasure`. -/
private lemma add_renewalMeasure_eq_add_conv (lam nu : Measure ℝ≥0)
    [IsFiniteMeasure lam] [IsFiniteMeasure nu] :
    (lam + nu).renewalMeasure =
      nu.renewalMeasure + (nu.renewalMeasure ∗ lam) ∗ (lam + nu).renewalMeasure := by
  have hpow (n : ℕ) : (lam + nu).convolutionPower n =
      nu.convolutionPower n +
        ∑ r ∈ Finset.range n,
          (nu.convolutionPower r ∗ lam) ∗ (lam + nu).convolutionPower (n - 1 - r) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hsum_conv (s : Finset ℕ) :
          nu ∗ (∑ r ∈ s, (nu.convolutionPower r ∗ lam) ∗
            (lam + nu).convolutionPower (m - 1 - r)) =
          ∑ r ∈ s, (nu.convolutionPower (r + 1) ∗ lam) ∗
            (lam + nu).convolutionPower (m - 1 - r) := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s _ ihs =>
          rw [Finset.sum_cons, Finset.sum_cons, Measure.conv_add, ihs,
            ← Measure.conv_assoc, ← Measure.conv_assoc, ← convolutionPower_succ']
      calc
        (lam + nu).convolutionPower (m + 1)
          = (lam + nu) ∗ (lam + nu).convolutionPower m := convolutionPower_succ' _ m
        _ = lam ∗ (lam + nu).convolutionPower m + nu ∗ (lam + nu).convolutionPower m :=
          Measure.add_conv _ _ _
        _ = (nu.convolutionPower 0 ∗ lam) ∗ (lam + nu).convolutionPower m +
            (nu.convolutionPower (m + 1) +
              ∑ r ∈ Finset.range m,
                (nu.convolutionPower (r + 1) ∗ lam) ∗ (lam + nu).convolutionPower (m - 1 - r)) := by
          rw [convolutionPower_zero, Measure.dirac_zero_conv]
          congr 1
          rw [ih, Measure.conv_add, ← convolutionPower_succ', hsum_conv]
        _ = nu.convolutionPower (m + 1) +
            ∑ r ∈ Finset.range (m + 1),
              (nu.convolutionPower r ∗ lam) ∗ (lam + nu).convolutionPower (m - r) := by
          rw [Finset.sum_range_succ', Nat.sub_zero]
          have hidx : ∑ r ∈ Finset.range m,
              (nu.convolutionPower (r + 1) ∗ lam) ∗ (lam + nu).convolutionPower (m - 1 - r) =
            ∑ r ∈ Finset.range m,
              (nu.convolutionPower (r + 1) ∗ lam) ∗ (lam + nu).convolutionPower (m - (r + 1)) :=
            Finset.sum_congr rfl fun r _ ↦ by
              have hsub_eq : m - 1 - r = m - (r + 1) := by omega
              rw [hsub_eq]
          rw [← hidx]
          abel
  ext s hs
  rw [_root_.add_apply, renewalMeasure_apply, renewalMeasure_apply]
  have hpow_apply (n : ℕ) : (lam + nu).convolutionPower n s =
      nu.convolutionPower n s +
        ∑ r ∈ Finset.range n,
          ((nu.convolutionPower r ∗ lam) ∗ (lam + nu).convolutionPower (n - 1 - r)) s := by
    rw [hpow n, _root_.add_apply, finset_sum_measure_apply]
  simp_rw [hpow_apply]
  rw [_root_.tsum_add]
  congr 1
  have hsum_comm :
      ((nu.renewalMeasure ∗ lam) ∗ (lam + nu).renewalMeasure) s =
        ∑' r : ℕ, ∑' m : ℕ,
          ((nu.convolutionPower r ∗ lam) ∗ (lam + nu).convolutionPower m) s := by
    have hleft : nu.renewalMeasure ∗ lam =
        Measure.sum fun r : ℕ ↦ nu.convolutionPower r ∗ lam := by
      ext t ht
      rw [Measure.conv_comm, renewalMeasure_def, Measure.conv_sum,
        Measure.sum_apply _ ht, Measure.sum_apply _ ht]
      exact tsum_congr fun r ↦ by rw [Measure.conv_comm]
    rw [hleft, Measure.conv_comm, Measure.conv_sum, Measure.sum_apply _ hs]
    refine tsum_congr fun r ↦ ?_
    rw [Measure.conv_comm, renewalMeasure_def, Measure.conv_sum, Measure.sum_apply _ hs]
  rw [hsum_comm]
  let g : ℕ → ℕ → ℝ≥0∞ := fun r m ↦
    ((nu.convolutionPower r ∗ lam) ∗ (lam + nu).convolutionPower m) s
  let e : (Σ n : ℕ, Fin n) ≃ (ℕ × ℕ) :=
    { toFun := fun ⟨n, ⟨r, _⟩⟩ ↦ (r, n - 1 - r)
      invFun := fun ⟨r, m⟩ ↦ ⟨r + m + 1, ⟨r, by omega⟩⟩
      left_inv := fun ⟨n, ⟨r, hr⟩⟩ ↦
        Sigma.ext (by dsimp only; omega) (Fin.heq_ext_iff (by dsimp only; omega) |>.2 rfl)
      right_inv := fun ⟨r, m⟩ ↦ Prod.ext rfl (by dsimp only; omega) }
  calc
    (∑' n : ℕ, ∑ r ∈ Finset.range n,
      ((nu.convolutionPower r ∗ lam) ∗ (lam + nu).convolutionPower (n - 1 - r)) s)
      = ∑' n : ℕ, ∑' i : Fin n, g (e ⟨n, i⟩).1 (e ⟨n, i⟩).2 := by
        refine tsum_congr fun n ↦ ?_
        rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
        rfl
    _ = ∑' x : Σ n : ℕ, Fin n, g (e x).1 (e x).2 :=
        (_root_.tsum_sigma fun n (i : Fin n) ↦ g (e ⟨n, i⟩).1 (e ⟨n, i⟩).2).symm
    _ = ∑' p : ℕ × ℕ, g p.1 p.2 := Equiv.tsum_eq e (fun p ↦ g p.1 p.2)
    _ = ∑' r : ℕ, ∑' m : ℕ, g r m := _root_.tsum_prod

/-- Half-line interval minorization for a probability measure `μ` on `ℝ≥0` whose real pushforward
is spread-out: there exist `k ≥ 1`, `c > 0`, and `a < b` in `ℝ≥0` such that
`ENNReal.ofReal c • nnvolume.restrict (Icc a b) ≤ μ.convolutionPower k` and
`(ENNReal.ofReal c • nnvolume.restrict (Icc a b)) Set.univ < 1`. -/
private lemma exists_nnvolume_Icc_le_convolutionPower
    {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (hμ : (μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut) :
    ∃ k ≥ 1, ∃ c : ℝ, 0 < c ∧ ∃ a b : ℝ≥0, a < b ∧
      ENNReal.ofReal c • nnvolume.restrict (Icc a b) ≤ μ.convolutionPower k ∧
      (ENNReal.ofReal c • nnvolume.restrict (Icc a b)) Set.univ < 1 := by
  obtain ⟨k, hk, c₀, hc₀, α, β, hαβ, hminor⟩ :=
    hμ.exists_Icc_convolutionPower_lintegral_minorization
  have hhom : (μ.map ((↑) : ℝ≥0 → ℝ)).convolutionPower k =
      (μ.convolutionPower k).map ((↑) : ℝ≥0 → ℝ) :=
    (μ.map_convolutionPower nnrealCoeAddHom measurable_coe_nnreal_real k).symm
  have hneg_zero : (μ.convolutionPower k).map ((↑) : ℝ≥0 → ℝ) (Iio 0) = 0 := by
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Iio]
    have hempty : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iio 0 = ∅ := by ext u; simp
    simp [hempty]
  have hβ_pos : 0 < β := by
    by_contra hβ_le
    push Not at hβ_le
    have htest := hminor ((Iio (0 : ℝ)).indicator fun _ ↦ 1)
      (measurable_const.indicator measurableSet_Iio)
    have hrhs : ∫⁻ z, (Iio (0 : ℝ)).indicator (fun _ ↦ 1) z
        ∂(μ.convolutionPower k).map ((↑) : ℝ≥0 → ℝ) = 0 := by
      rw [lintegral_indicator measurableSet_Iio, lintegral_const, one_mul,
        Measure.restrict_apply_univ, hneg_zero]
    rw [hhom, hrhs, nonpos_iff_eq_zero, mul_eq_zero] at htest
    rcases htest with hc0_eq | hint_eq
    · exact (ENNReal.ofReal_pos.2 hc₀).ne' hc0_eq
    · have hsub : Ico α β ⊆ Iio 0 ∩ Icc α β := fun x hx ↦
        ⟨hx.2.trans_le hβ_le, ⟨hx.1, hx.2.le⟩⟩
      have hvol_pos : 0 < volume (Ico α β) := by
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_pos.2 (sub_pos.2 hαβ)
      have hle_int : volume (Ico α β) ≤
          ∫⁻ z in Icc α β, (Iio (0 : ℝ)).indicator (fun _ ↦ 1) z ∂volume := by
        rw [setLIntegral_indicator measurableSet_Iio, lintegral_const, one_mul,
          Measure.restrict_apply_univ]
        exact measure_mono hsub
      exact hvol_pos.ne' (nonpos_iff_eq_zero.1 (hle_int.trans_eq hint_eq))
  let a : ℝ≥0 := Real.toNNReal (max α 0)
  let b : ℝ≥0 := Real.toNNReal β
  have hab : a < b := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (le_max_right α 0),
      Real.coe_toNNReal _ hβ_pos.le]
    exact max_lt hαβ hβ_pos
  let c : ℝ := min (c₀ / 2) ((2 * (b - a : ℝ))⁻¹)
  have hba_pos : 0 < (b : ℝ) - a := sub_pos.2 (NNReal.coe_lt_coe.2 hab)
  have hc_pos : 0 < c := lt_min (half_pos hc₀) (inv_pos.2 (by positivity))
  have hc_le : c ≤ c₀ := (min_le_left _ _).trans (half_le_self hc₀.le)
  refine ⟨k, hk, c, hc_pos, a, b, hab, ?_, ?_⟩
  · refine Measure.le_intro fun s hs _ ↦ ?_
    have himg_meas : MeasurableSet (((↑) : ℝ≥0 → ℝ) '' s) :=
      (NNReal.isEmbedding_coe.measurableEmbedding
        (NNReal.range_coe ▸ measurableSet_Ici)).measurableSet_image.2 hs
    have hpre_img : ((↑) : ℝ≥0 → ℝ) ⁻¹' (((↑) : ℝ≥0 → ℝ) '' s) = s :=
      Set.preimage_image_eq s NNReal.coe_injective
    have htest := hminor ((((↑) : ℝ≥0 → ℝ) '' s).indicator fun _ ↦ 1)
      (measurable_const.indicator himg_meas)
    have hrhs : ∫⁻ z, (((↑) : ℝ≥0 → ℝ) '' s).indicator (fun _ ↦ 1) z
        ∂(μ.convolutionPower k).map ((↑) : ℝ≥0 → ℝ) = μ.convolutionPower k s := by
      rw [lintegral_indicator himg_meas, lintegral_const, one_mul, Measure.restrict_apply_univ,
        Measure.map_apply measurable_coe_nnreal_real himg_meas, hpre_img]
    rw [hhom, hrhs] at htest
    have hsub_img : ((↑) : ℝ≥0 → ℝ) '' (s ∩ Icc a b) ⊆ (((↑) : ℝ≥0 → ℝ) '' s) ∩ Icc α β := by
      rintro _ ⟨u, ⟨hus, hau, hub⟩, rfl⟩
      have ha_coe : (a : ℝ) = max α 0 := Real.coe_toNNReal _ (le_max_right α 0)
      have hb_coe : (b : ℝ) = β := Real.coe_toNNReal _ hβ_pos.le
      refine ⟨⟨u, hus, rfl⟩, ⟨(le_max_left α 0).trans (ha_coe ▸ NNReal.coe_le_coe.2 hau),
        hb_coe ▸ NNReal.coe_le_coe.2 hub⟩⟩
    calc
      (ENNReal.ofReal c • nnvolume.restrict (Icc a b)) s
        = ENNReal.ofReal c * volume (((↑) : ℝ≥0 → ℝ) '' (s ∩ Icc a b)) := by
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, nnvolume_apply]
      _ ≤ ENNReal.ofReal c₀ * volume ((((↑) : ℝ≥0 → ℝ) '' s) ∩ Icc α β) := by
          have hm := measure_mono (μ := volume) hsub_img
          gcongr
      _ = ENNReal.ofReal c₀ *
          ∫⁻ z in Icc α β, (((↑) : ℝ≥0 → ℝ) '' s).indicator (fun _ ↦ 1) z ∂volume := by
          rw [setLIntegral_indicator himg_meas, lintegral_const, one_mul,
            Measure.restrict_apply_univ]
      _ ≤ μ.convolutionPower k s := htest
  · rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, nnvolume_Icc]
    have hcoe : ((b - a : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((b : ℝ) - a) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hab.le]
    rw [hcoe, ← ENNReal.ofReal_mul hc_pos.le]
    have hprod : c * ((b : ℝ) - a) ≤ 1 / 2 := by
      calc
        c * ((b : ℝ) - a) ≤ (2 * ((b : ℝ) - a))⁻¹ * ((b : ℝ) - a) := by
          gcongr; exact min_le_right _ _
        _ = 1 / 2 := by field_simp [hba_pos.ne']
    exact (ENNReal.ofReal_le_ofReal hprod).trans_lt (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num))

private lemma measurable_measure_Ico_add (W : Measure ℝ≥0) [SFinite W] (a b : ℝ≥0) :
    Measurable fun z : ℝ≥0 ↦ W {y : ℝ≥0 | y + a ≤ z ∧ z < y + b} := by
  have hp_set : MeasurableSet {q : ℝ≥0 × ℝ≥0 | q.1 + a ≤ q.2 ∧ q.2 < q.1 + b} :=
    (measurableSet_le (measurable_fst.add_const a) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.add_const b))
  have hsec : (fun z : ℝ≥0 ↦ W {y : ℝ≥0 | y + a ≤ z ∧ z < y + b}) =
      fun z ↦ ∫⁻ y, {q : ℝ≥0 × ℝ≥0 | q.1 + a ≤ q.2 ∧ q.2 < q.1 + b}.indicator
        (fun _ ↦ 1) (y, z) ∂W := by
    ext z
    have hmz : MeasurableSet {y : ℝ≥0 | y + a ≤ z ∧ z < y + b} :=
      (measurableSet_le (measurable_id.add_const a) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_id.add_const b))
    rw [← lintegral_indicator_one hmz]
    exact lintegral_congr fun y ↦ by by_cases hy : y + a ≤ z ∧ z < y + b <;> simp [hy]
  rw [hsec]
  exact (measurable_const.indicator hp_set).lintegral_prod_left'

private lemma renewalMeasure_preimage_add_Icc_le (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (y c d : ℝ≥0) :
    μ.renewalMeasure ((fun x : ℝ≥0 ↦ y + x) ⁻¹' Icc c (c + d)) ≤ μ.renewalMeasure (Iic d) := by
  by_cases hyc : y ≤ c
  · have hset : ((fun x : ℝ≥0 ↦ y + x) ⁻¹' Icc c (c + d)) ⊆ Icc (c - y) (c - y + d) := by
      rintro x ⟨h1, h2⟩
      refine ⟨tsub_le_iff_left.2 h1, ?_⟩
      rw [tsub_add_eq_add_tsub hyc]
      exact le_tsub_of_add_le_left h2
    exact (measure_mono hset).trans (μ.renewalMeasure_Icc_add_le (c - y) d)
  · push Not at hyc
    by_cases hyd : y ≤ c + d
    · have hset : ((fun x : ℝ≥0 ↦ y + x) ⁻¹' Icc c (c + d)) ⊆ Iic d := by
        rintro x ⟨-, h2⟩
        have hlt : c + x < y + x := by rw [add_comm c x, add_comm y x]; exact add_lt_add_right hyc x
        exact (add_le_add_iff_left c).1 (hlt.le.trans h2)
      exact measure_mono hset
    · push Not at hyd
      have hemp : ((fun x : ℝ≥0 ↦ y + x) ⁻¹' Icc c (c + d)) = ∅ := by
        ext x
        simp only [mem_preimage, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        exact fun _ ↦ not_le_of_gt (hyd.trans_le le_self_add)
      rw [hemp, measure_empty]
      exact bot_le

/-- Convolution of `nnvolume.restrict (Ico a b)` with an s-finite locally finite measure `W` on
`ℝ≥0` is `nnvolume.withDensity` with density `z ↦ W {y : ℝ≥0 | y + a ≤ z ∧ z < y + b}`. -/
private lemma nnvolume_restrict_Ico_conv_eq_withDensity {a b : ℝ≥0} (W : Measure ℝ≥0)
    [IsLocallyFiniteMeasure W] :
    nnvolume.restrict (Ico a b) ∗ W =
      nnvolume.withDensity (fun z ↦ W {y : ℝ≥0 | y + a ≤ z ∧ z < y + b}) := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.conv_comm, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator_one (μ := W ∗ nnvolume.restrict (Ico a b)) hs,
    Measure.lintegral_conv (measurable_one.indicator hs)]
  have hshift (y : ℝ≥0) :
      ∫⁻ x in Ico a b, s.indicator 1 (y + x) ∂nnvolume =
        ∫⁻ z, s.indicator (fun z ↦ {w : ℝ≥0 | w + a ≤ z ∧ z < w + b}.indicator 1 y) z
          ∂nnvolume := by
    let f₁ : ℝ → ℝ≥0∞ := fun r ↦
      (Ico a b).indicator (fun x ↦ s.indicator 1 (y + x)) r.toNNReal
    let f₂ : ℝ → ℝ≥0∞ := fun r ↦
      s.indicator (fun z ↦ {w : ℝ≥0 | w + a ≤ z ∧ z < w + b}.indicator 1 y) r.toNNReal
    have hf₁ (x : ℝ≥0) : (Ico a b).indicator (fun u ↦ s.indicator 1 (y + u)) x = f₁ (x : ℝ) := by
      simp [f₁]
    have hf₂ (z : ℝ≥0) :
        s.indicator (fun u ↦ {w : ℝ≥0 | w + a ≤ u ∧ u < w + b}.indicator 1 y) z = f₂ (z : ℝ) := by
      simp [f₂]
    rw [← lintegral_indicator measurableSet_Ico]
    simp_rw [hf₁, hf₂]
    rw [← hemb.lintegral_map, ← hemb.lintegral_map, map_coe_nnvolume,
      ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
    let g : ℝ → ℝ≥0∞ := (Ici (0 : ℝ)).indicator f₁
    change ∫⁻ r, g r ∂volume = ∫⁻ r, (Ici (0 : ℝ)).indicator f₂ r ∂volume
    rw [← lintegral_sub_right_eq_self g (y : ℝ)]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : 0 ≤ r
    · rw [indicator_of_mem (show r ∈ Ici (0 : ℝ) from hr)]
      by_cases hry : (y : ℝ) ≤ r
      · have hsub_nn : 0 ≤ r - (y : ℝ) := sub_nonneg.2 hry
        have htoNN : y + (r - (y : ℝ)).toNNReal = r.toNNReal := by
          rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ hsub_nn,
            Real.coe_toNNReal _ hr, add_sub_cancel]
        have hIco_iff : (r - (y : ℝ)).toNNReal ∈ Ico a b ↔
            y + a ≤ r.toNNReal ∧ r.toNNReal < y + b := by
          simp only [mem_Ico, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe, NNReal.coe_add,
            Real.coe_toNNReal _ hsub_nn, Real.coe_toNNReal _ hr]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        dsimp only [g, f₁, f₂]
        rw [indicator_of_mem hsub_nn]
        by_cases hcond : y + a ≤ r.toNNReal ∧ r.toNNReal < y + b
        · rw [indicator_of_mem (hIco_iff.2 hcond), htoNN]
          by_cases hsr : r.toNNReal ∈ s <;> simp [hsr, hcond]
        · rw [indicator_of_notMem (mt hIco_iff.1 hcond)]
          by_cases hsr : r.toNNReal ∈ s <;> simp [hsr, hcond]
      · have hnot_sub : r - (y : ℝ) ∉ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith
        have hnot_ya : y ∉ {w : ℝ≥0 | w + a ≤ r.toNNReal ∧ r.toNNReal < w + b} := by
          rintro ⟨h1, -⟩
          have h1' : (y : ℝ) + a ≤ r := by
            simpa [NNReal.coe_add, Real.coe_toNNReal _ hr] using NNReal.coe_le_coe.2 h1
          linarith [a.coe_nonneg]
        dsimp only [g, f₁, f₂]
        rw [indicator_of_notMem hnot_sub]
        by_cases hsr : r.toNNReal ∈ s
        · rw [indicator_of_mem hsr, indicator_of_notMem hnot_ya]
        · rw [indicator_of_notMem hsr]
    · have hnot_sub : r - (y : ℝ) ∉ Ici (0 : ℝ) := by
        simp only [mem_Ici] at hr ⊢; linarith [y.coe_nonneg]
      dsimp only [g]
      rw [indicator_of_notMem hnot_sub, indicator_of_notMem (show r ∉ Ici (0 : ℝ) from hr)]
  rw [lintegral_congr hshift]
  have hprod_meas : Measurable fun p : ℝ≥0 × ℝ≥0 ↦
      s.indicator (fun z ↦ {w : ℝ≥0 | w + a ≤ z ∧ z < w + b}.indicator
        (1 : ℝ≥0 → ℝ≥0∞) p.1) p.2 := by
    have hset : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 ∈ s ∧ p.1 + a ≤ p.2 ∧ p.2 < p.1 + b} :=
      (measurable_snd hs).inter
        ((measurableSet_le (measurable_fst.add_const a) measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_fst.add_const b)))
    have heq_ind : (fun p : ℝ≥0 × ℝ≥0 ↦
        s.indicator (fun z ↦ {w : ℝ≥0 | w + a ≤ z ∧ z < w + b}.indicator
          (1 : ℝ≥0 → ℝ≥0∞) p.1) p.2) =
        {p : ℝ≥0 × ℝ≥0 | p.2 ∈ s ∧ p.1 + a ≤ p.2 ∧ p.2 < p.1 + b}.indicator 1 := by
      ext ⟨y, z⟩
      by_cases hzs : z ∈ s
      · by_cases hy : y + a ≤ z ∧ z < y + b
        · rw [indicator_of_mem (show (y, z) ∈ {p : ℝ≥0 × ℝ≥0 | p.2 ∈ s ∧ p.1 + a ≤ p.2 ∧
            p.2 < p.1 + b} from ⟨hzs, hy⟩), indicator_of_mem hzs,
            indicator_of_mem (show y ∈ {w : ℝ≥0 | w + a ≤ z ∧ z < w + b} from hy)]
          rfl
        · rw [indicator_of_notMem (show (y, z) ∉ {p : ℝ≥0 × ℝ≥0 | p.2 ∈ s ∧ p.1 + a ≤ p.2 ∧
            p.2 < p.1 + b} from fun h ↦ hy h.2), indicator_of_mem hzs,
            indicator_of_notMem (show y ∉ {w : ℝ≥0 | w + a ≤ z ∧ z < w + b} from hy)]
      · rw [indicator_of_notMem (show (y, z) ∉ {p : ℝ≥0 × ℝ≥0 | p.2 ∈ s ∧ p.1 + a ≤ p.2 ∧
          p.2 < p.1 + b} from fun h ↦ hzs h.1), indicator_of_notMem hzs]
    rw [heq_ind]
    exact measurable_one.indicator hset
  rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  by_cases hzs : z ∈ s
  · simp only [indicator_of_mem hzs]
    exact lintegral_indicator_one ((measurableSet_le (measurable_id.add_const a)
      measurable_const).inter (measurableSet_lt measurable_const (measurable_id.add_const b)))
  · simp [hzs]

/-- Convolving a finite measure `V` on `ℝ≥0` with a renewal measure `μ.renewalMeasure` satisfying
Blackwell interval-mass convergence preserves interval-mass convergence with rate multiplied by
`V.real Set.univ`. -/
private lemma tendsto_conv_renewalMeasure_Ioc
    {μ V : Measure ℝ≥0} [IsProbabilityMeasure μ] [IsFiniteMeasure V] (hμ0 : μ {0} < 1)
    {r : ℝ} (hlim : ∀ d : ℝ≥0,
      Tendsto (fun t : ℝ≥0 ↦ μ.renewalMeasure.real (Ioc t (t + d))) atTop (𝓝 (r * d)))
    (d : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ (V ∗ μ.renewalMeasure).real (Ioc t (t + d))) atTop
      (𝓝 (V.real Set.univ * (r * d))) := by
  have := isLocallyFiniteMeasure_renewalMeasure μ hμ0
  let F : ℝ≥0 → ℝ≥0 → ℝ := fun t y ↦
    μ.renewalMeasure.real ((fun x : ℝ≥0 ↦ y + x) ⁻¹' Ioc t (t + d))
  have hU_sub (t y : ℝ≥0) :
      μ.renewalMeasure ((fun x : ℝ≥0 ↦ y + x) ⁻¹' Ioc t (t + d)) ≤ μ.renewalMeasure (Iic d) :=
    (measure_mono (preimage_mono Ioc_subset_Icc_self)).trans
      (renewalMeasure_preimage_add_Icc_le μ y t d)
  have hUd_fin : μ.renewalMeasure (Iic d) ≠ ∞ := (μ.renewalMeasure_Iic_lt_top hμ0 d).ne
  have hmeas_y (t : ℝ≥0) :
      Measurable fun y : ℝ≥0 ↦ μ.renewalMeasure ((fun x : ℝ≥0 ↦ y + x) ⁻¹' Ioc t (t + d)) := by
    have hp : MeasurableSet ((fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ⁻¹' Ioc t (t + d)) :=
      measurable_add measurableSet_Ioc
    have hsec : (fun y : ℝ≥0 ↦ μ.renewalMeasure ((fun x : ℝ≥0 ↦ y + x) ⁻¹' Ioc t (t + d))) =
        fun y ↦ ∫⁻ x, ((fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ⁻¹' Ioc t (t + d)).indicator 1 (y, x)
          ∂μ.renewalMeasure := by
      ext y
      rw [← lintegral_indicator_one ((measurable_const_add y) measurableSet_Ioc)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : y + x ∈ Ioc t (t + d)
      · rw [indicator_of_mem (show x ∈ (fun x ↦ y + x) ⁻¹' Ioc t (t + d) from hx),
          indicator_of_mem (show (y, x) ∈ (fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ⁻¹' Ioc t (t + d)
            from hx)]
        rfl
      · rw [indicator_of_notMem (show x ∉ (fun x ↦ y + x) ⁻¹' Ioc t (t + d) from hx),
          indicator_of_notMem (show (y, x) ∉ (fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ⁻¹' Ioc t (t + d)
            from hx)]
    rw [hsec]
    exact (measurable_one.indicator hp).lintegral_prod_right'
  have hconv_real (t : ℝ≥0) : (V ∗ μ.renewalMeasure).real (Ioc t (t + d)) = ∫ y, F t y ∂V := by
    have hlintegral : (V ∗ μ.renewalMeasure) (Ioc t (t + d)) =
        ∫⁻ y, μ.renewalMeasure ((fun x : ℝ≥0 ↦ y + x) ⁻¹' Ioc t (t + d)) ∂V := by
      rw [← lintegral_indicator_one measurableSet_Ioc,
        Measure.lintegral_conv (measurable_one.indicator measurableSet_Ioc)]
      refine lintegral_congr fun y ↦ ?_
      rw [← lintegral_indicator_one ((measurable_const_add y) measurableSet_Ioc)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : y + x ∈ Ioc t (t + d)
      · rw [indicator_of_mem hx,
          indicator_of_mem (show x ∈ (fun x ↦ y + x) ⁻¹' Ioc t (t + d) from hx)]
        rfl
      · rw [indicator_of_notMem hx,
          indicator_of_notMem (show x ∉ (fun x ↦ y + x) ⁻¹' Ioc t (t + d) from hx)]
    rw [measureReal_def, hlintegral, ← integral_toReal (hmeas_y t).aemeasurable
      (ae_of_all _ fun y ↦ (hU_sub t y).trans_lt hUd_fin.lt_top)]
    rfl
  rw [funext hconv_real]
  have hF_meas (t : ℝ≥0) : AEStronglyMeasurable (F t) V :=
    (ENNReal.measurable_toReal.comp (hmeas_y t)).aestronglyMeasurable
  have hF_bdd (t : ℝ≥0) : ∀ᵐ y ∂V, ‖F t y‖ ≤ μ.renewalMeasure.real (Iic d) := by
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono hUd_fin (hU_sub t y)
  have hF_lim : ∀ᵐ y ∂V, Tendsto (fun t ↦ F t y) atTop (𝓝 (r * d)) := by
    refine ae_of_all _ fun y ↦ ?_
    have hshift : Tendsto (fun t : ℝ≥0 ↦ t - y) atTop atTop :=
      tendsto_atTop.2 fun c ↦ (eventually_ge_atTop (c + y)).mono fun _ ht ↦
        le_tsub_of_add_le_right ht
    refine ((hlim d).comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop y] with t ht
    dsimp only [Function.comp_apply, F]
    congr 1
    ext x
    simp only [mem_Ioc, mem_preimage, tsub_lt_iff_left ht]
    exact and_congr_right fun _ ↦ by
      rw [tsub_add_eq_add_tsub ht, le_tsub_iff_left (ht.trans le_self_add)]
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ μ.renewalMeasure.real (Iic d)) (Eventually.of_forall hF_meas)
    (Eventually.of_forall hF_bdd) (integrable_const _) hF_lim
  simpa [integral_const, smul_eq_mul] using hdct

/-- **Stone's Renewal Decomposition on `[0, ∞)`.** Let `μ` be a Borel probability measure on `ℝ≥0`
whose pushforward to `ℝ` is spread-out (`(μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut`). Then there exist a
finite measure `W₁` on `ℝ≥0` and a nonnegative bounded measurable density `p : ℝ≥0 → ℝ` such that:
1. `μ.renewalMeasure = W₁ + nnvolume.withDensity (fun x ↦ ENNReal.ofReal (p x))`,
2. `0 ≤ p x` for all `x : ℝ≥0` and `∃ M, ∀ x, p x ≤ M`,
3. `Tendsto p atTop (𝓝 (((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal))`. -/
theorem exists_stone_renewalMeasure_decomposition (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hμ : (μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut) :
    ∃ (W₁ : Measure ℝ≥0) (p : ℝ≥0 → ℝ),
      IsFiniteMeasure W₁ ∧
      Measurable p ∧
      (∀ x, 0 ≤ p x) ∧
      (∃ M, ∀ x, p x ≤ M) ∧
      Tendsto p atTop (𝓝 (((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal)) ∧
      μ.renewalMeasure = W₁ + nnvolume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  have hnot_lat : ¬ μ.IsLattice := not_isLattice_of_isSpreadOut_map_coe hμ
  have hμ0 : μ {0} < 1 := measure_singleton_zero_lt_one_of_isSpreadOut_map_coe hμ
  have := isLocallyFiniteMeasure_renewalMeasure μ hμ0
  obtain ⟨k, hk, c, hc_pos, a, b, hab, hle_pow, hlam_lt_one⟩ :=
    exists_nnvolume_Icc_le_convolutionPower hμ
  let lam : Measure ℝ≥0 := ENNReal.ofReal c • nnvolume.restrict (Ico a b)
  have hlam_eq_Icc : lam = ENNReal.ofReal c • nnvolume.restrict (Icc a b) := by
    dsimp only [lam]
    congr 1
    ext s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    have hunion : s ∩ Icc a b = (s ∩ Ico a b) ∪ (s ∩ {b}) := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_union, mem_Ico, mem_singleton_iff]
      exact ⟨fun ⟨hxs, hax, hxb⟩ ↦ (lt_or_eq_of_le hxb).imp (fun hlt ↦ ⟨hxs, hax, hlt⟩)
        (fun heq ↦ ⟨hxs, heq⟩),
        fun h ↦ h.elim (fun ⟨hxs, hax, hlt⟩ ↦ ⟨hxs, hax, hlt.le⟩)
          (fun ⟨hxs, heq⟩ ↦ ⟨hxs, heq ▸ hab.le, heq.le⟩)⟩
    rw [hunion]
    refine le_antisymm (measure_mono subset_union_left) ?_
    calc
      nnvolume ((s ∩ Ico a b) ∪ (s ∩ {b}))
        ≤ nnvolume (s ∩ Ico a b) + nnvolume {b} :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_mono inter_subset_right))
      _ = nnvolume (s ∩ Ico a b) := by rw [measure_singleton b, add_zero]
  have hlam_le : lam ≤ μ.convolutionPower k := hlam_eq_Icc.symm ▸ hle_pow
  have hlam_univ_lt : lam Set.univ < 1 := hlam_eq_Icc.symm ▸ hlam_lt_one
  have : IsFiniteMeasure lam := ⟨hlam_univ_lt.trans_le le_top⟩
  let nu : Measure ℝ≥0 := μ.convolutionPower k - lam
  have hsplit_pow : lam + nu = μ.convolutionPower k := by
    rw [add_comm]; exact Measure.sub_add_cancel_of_le hlam_le
  have hnu_univ : nu Set.univ = 1 - lam Set.univ := by
    rw [Measure.sub_apply MeasurableSet.univ hlam_le, measure_univ]
  have hlam_pos : 0 < lam Set.univ := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, nnvolume_Ico]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc_pos).ne'
      (ENNReal.coe_pos.2 (tsub_pos_of_lt hab)).ne'
  have hnu_lt_one : nu Set.univ < 1 :=
    hnu_univ ▸ ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hlam_pos.ne'
  have : IsFiniteMeasure nu := ⟨hnu_lt_one.trans_le le_top⟩
  let V : Measure ℝ≥0 := nu.renewalMeasure
  have : IsFiniteMeasure V := isFiniteMeasure_renewalMeasure_of_lt_one hnu_lt_one
  let F_lt : Measure ℝ≥0 := ∑ j ∈ Finset.range k, μ.convolutionPower j
  let W₁ : Measure ℝ≥0 := F_lt ∗ V
  let W₂ : Measure ℝ≥0 := V ∗ μ.renewalMeasure
  have hU_decomp : μ.renewalMeasure = W₁ + lam ∗ W₂ := by
    have hUk : (μ.convolutionPower k).renewalMeasure =
        V + (V ∗ lam) ∗ (μ.convolutionPower k).renewalMeasure := by
      simpa [hsplit_pow] using add_renewalMeasure_eq_add_conv lam nu
    calc
      μ.renewalMeasure = F_lt ∗ (μ.convolutionPower k).renewalMeasure :=
        renewalMeasure_eq_sum_range_conv_renewalMeasure_convolutionPower hk
      _ = F_lt ∗ (V + (V ∗ lam) ∗ (μ.convolutionPower k).renewalMeasure) :=
        congrArg (F_lt ∗ ·) hUk
      _ = W₁ + F_lt ∗ ((V ∗ lam) ∗ (μ.convolutionPower k).renewalMeasure) :=
        Measure.conv_add _ _ _
      _ = W₁ + lam ∗ W₂ := by
        congr 1
        calc
          F_lt ∗ ((V ∗ lam) ∗ (μ.convolutionPower k).renewalMeasure)
            = F_lt ∗ ((lam ∗ V) ∗ (μ.convolutionPower k).renewalMeasure) := by
              rw [Measure.conv_comm V lam]
          _ = (F_lt ∗ (lam ∗ V)) ∗ (μ.convolutionPower k).renewalMeasure :=
              (Measure.conv_assoc F_lt (lam ∗ V) _).symm
          _ = ((lam ∗ V) ∗ F_lt) ∗ (μ.convolutionPower k).renewalMeasure := by
              rw [Measure.conv_comm F_lt (lam ∗ V)]
          _ = (lam ∗ (V ∗ F_lt)) ∗ (μ.convolutionPower k).renewalMeasure := by
              rw [Measure.conv_assoc lam V F_lt]
          _ = lam ∗ ((V ∗ F_lt) ∗ (μ.convolutionPower k).renewalMeasure) :=
              Measure.conv_assoc lam (V ∗ F_lt) _
          _ = lam ∗ (V ∗ (F_lt ∗ (μ.convolutionPower k).renewalMeasure)) := by
              rw [Measure.conv_assoc V F_lt _]
          _ = lam ∗ W₂ := by
              rw [← renewalMeasure_eq_sum_range_conv_renewalMeasure_convolutionPower hk]
  have hW₂_loc : IsLocallyFiniteMeasure W₂ :=
    ⟨fun x ↦ ⟨Iic (x + 1), Iic_mem_nhds (lt_add_one x),
      (Measure.conv_Iic_le V μ.renewalMeasure (x + 1)).trans_lt
        (ENNReal.mul_lt_top (measure_lt_top V _) (μ.renewalMeasure_Iic_lt_top hμ0 (x + 1)))⟩⟩
  let p : ℝ≥0 → ℝ := fun z ↦ c * W₂.real {y : ℝ≥0 | y + a ≤ z ∧ z < y + b}
  have hp_nonneg (z : ℝ≥0) : 0 ≤ p z := mul_nonneg hc_pos.le measureReal_nonneg
  have hW₂_set_le (z : ℝ≥0) :
      W₂ {y : ℝ≥0 | y + a ≤ z ∧ z < y + b} ≤ V Set.univ * μ.renewalMeasure (Iic b) := by
    have hsub : {y : ℝ≥0 | y + a ≤ z ∧ z < y + b} ⊆ Icc (z - b) (z - b + b) := fun y ⟨h1, h2⟩ ↦
      ⟨tsub_le_iff_right.2 h2.le, (le_self_add.trans h1).trans le_tsub_add⟩
    refine (measure_mono hsub).trans ?_
    rw [← lintegral_indicator_one (μ := W₂) measurableSet_Icc]
    dsimp only [W₂]
    rw [Measure.lintegral_conv (measurable_one.indicator measurableSet_Icc)]
    calc
      ∫⁻ v, ∫⁻ u, (Icc (z - b) (z - b + b)).indicator 1 (v + u) ∂μ.renewalMeasure ∂V
        ≤ ∫⁻ _v, μ.renewalMeasure (Iic b) ∂V := by
          refine lintegral_mono fun v ↦ ?_
          let Sv : Set ℝ≥0 := (fun u : ℝ≥0 ↦ v + u) ⁻¹' Icc (z - b) (z - b + b)
          have heq : (fun u ↦ (Icc (z - b) (z - b + b)).indicator (1 : ℝ≥0 → ℝ≥0∞) (v + u)) =
              Sv.indicator 1 := by
            ext u
            by_cases hu : v + u ∈ Icc (z - b) (z - b + b)
            · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ Sv from hu)]; rfl
            · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ Sv from hu)]
          rw [heq, lintegral_indicator_one ((measurable_const_add v) measurableSet_Icc)]
          exact renewalMeasure_preimage_add_Icc_le μ v (z - b) b
      _ = V Set.univ * μ.renewalMeasure (Iic b) := by rw [lintegral_const, mul_comm]
  have hM_fin : V Set.univ * μ.renewalMeasure (Iic b) ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top V _) (μ.renewalMeasure_Iic_lt_top hμ0 b).ne
  have hp_bdd (z : ℝ≥0) : p z ≤ c * (V Set.univ * μ.renewalMeasure (Iic b)).toReal :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hM_fin (hW₂_set_le z)) hc_pos.le
  have hW₂_meas : Measurable fun z : ℝ≥0 ↦ W₂ {y : ℝ≥0 | y + a ≤ z ∧ z < y + b} :=
    measurable_measure_Ico_add W₂ a b
  have hp_meas : Measurable p := measurable_const.mul (ENNReal.measurable_toReal.comp hW₂_meas)
  have hlam_W₂ : lam ∗ W₂ = nnvolume.withDensity (fun z ↦ ENNReal.ofReal (p z)) := by
    dsimp only [lam]
    rw [Measure.conv_smul_left, nnvolume_restrict_Ico_conv_eq_withDensity W₂,
      ← withDensity_smul _ hW₂_meas]
    congr 1
    ext z
    have hz_fin : W₂ {y : ℝ≥0 | y + a ≤ z ∧ z < y + b} ≠ ∞ :=
      ne_top_of_le_ne_top hM_fin (hW₂_set_le z)
    dsimp only [Pi.smul_apply, smul_eq_mul, p, measureReal_def]
    rw [ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_toReal hz_fin]
  let r : ℝ := ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal
  have hp_lim : Tendsto p atTop (𝓝 r) := by
    have hW₂_Ioc := tendsto_conv_renewalMeasure_Ioc (V := V) hμ0
      (μ.tendsto_renewalMeasure_Ioc_of_not_isLattice hnot_lat) (b - a)
    have hshift : Tendsto (fun z : ℝ≥0 ↦ z - b) atTop atTop :=
      tendsto_atTop.2 fun u ↦ (eventually_ge_atTop (u + b)).mono fun _ hz ↦
        le_tsub_of_add_le_right hz
    have hp_ev : p =ᶠ[atTop] fun z : ℝ≥0 ↦ c * W₂.real (Ioc (z - b) (z - b + (b - a))) := by
      filter_upwards [eventually_ge_atTop b] with z hzb
      dsimp only [p]
      congr 2
      ext y
      rw [tsub_add_tsub_cancel hzb hab.le]
      simp only [mem_ofPred_eq, mem_Ioc, tsub_lt_iff_right hzb,
        le_tsub_iff_right (hab.le.trans hzb), and_comm]
    have hV_univ : V.real Set.univ = (c * ((b : ℝ) - a))⁻¹ := by
      rw [renewalMeasure_real_univ_of_lt_one hnu_lt_one]
      have hnu_real : nu.real Set.univ = 1 - c * ((b : ℝ) - a) := by
        rw [measureReal_def, hnu_univ, ENNReal.toReal_sub_of_le hlam_univ_lt.le ENNReal.one_ne_top,
          ENNReal.toReal_one]
        congr 1
        dsimp only [lam]
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, nnvolume_Ico,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le, ENNReal.coe_toReal,
          NNReal.coe_sub hab.le]
      rw [hnu_real, sub_sub_cancel]
    have hlim_val : c * (V.real Set.univ * (r * ↑(b - a))) = r := by
      have hba_pos : (b : ℝ) - a ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 hab)).ne'
      rw [hV_univ, NNReal.coe_sub hab.le]
      field_simp [hc_pos.ne', hba_pos]
    rw [← hlim_val]
    exact ((hW₂_Ioc.comp hshift).const_mul c).congr' hp_ev.symm
  exact ⟨W₁, p, inferInstance, hp_meas, hp_nonneg,
    ⟨c * (V Set.univ * μ.renewalMeasure (Iic b)).toReal, hp_bdd⟩, hp_lim,
    hU_decomp.trans (by rw [hlam_W₂])⟩

end StoneDecomposition

end MeasureTheory.Measure
