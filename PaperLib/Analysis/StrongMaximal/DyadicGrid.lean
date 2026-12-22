module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicSparseA2
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.ReverseHolder
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Integral.Average

/-!
# General Dyadic Grids, Axis-Parallel Rectangles, and Strong Maximal Operators

This module develops general one-dimensional dyadic grids on `ℝ`, product dyadic rectangle families
and continuous axis-parallel rectangles on `ℝ^d` (`Fin d → ℝ`), and the associated one-dimensional,
dyadic strong, and continuous strong maximal operators:

1. **One-dimensional dyadic grids (`DyadicGrid`)**: scale-origin sequences `origin : ℤ → ℝ`
   satisfying `origin (k + 1) - origin k ∈ ℤ · 2 ^ k`, encompassing `DyadicGrid.standard` and the
   shifted grids `DyadicGrid.shifted s` (`s : Fin 3`), with partition, volume, dyadic nestedness,
   countability, relative dyadic bisection closure (`DyadicGrid.dyadicSubinterval_mem_intervals`),
   scale-bounded maximal disjoint extraction
   (`DyadicGrid.exists_subset_pairwiseDisjoint_interval_of_le`), and one-dimensional three-lattice
   covering (`exists_shifted_interval_superset_Icc`).
2. **Product dyadic and continuous axis-parallel rectangles**: `dyadicRect`, `IsDyadicRect`,
   nondegenerate bounded intervals `IsInterval1D` (`Ioo a b ⊆ J ⊆ Icc a b`), and
   `IsAxisParallelRect` on `Fin d → ℝ`, with Borel measurability, positive finite volume, open-box
   almost-everywhere equivalence (`IsAxisParallelRect.exists_pi_Ioo_ae_eq`), and three-lattice
   rectangle covering (`exists_shifted_dyadicRect_superset`).
3. **Strong maximal operators**: `dyadicMaximal1D`, `dyadicStrongMaximal`, and `strongMaximal`, with
   open-rectangle characterization (`lt_strongMaximal_iff_open`), lower semicontinuity
   (`lowerSemicontinuous_strongMaximal`), unconditional Borel measurability, `L^∞`
   non-expansiveness, subadditivity, one-dimensional compatibility
   (`dyadicStrongMaximal_fin_one_eq`), pointwise **three-lattice domination**
   (`strongMaximal_le_six_pow_mul_sum_shifted`) with constant `6 ^ d`, and the unit-box boundary
   evaluation `strongMaximal_indicator_unitBox_zero`.

## Main declarations

* `MeasureTheory.DyadicGrid`, `MeasureTheory.DyadicGrid.standard`,
  `MeasureTheory.DyadicGrid.shifted`, `MeasureTheory.DyadicGrid.interval`,
  `MeasureTheory.DyadicGrid.index`, `MeasureTheory.DyadicGrid.intervals`: general one-dimensional
  dyadic grids and their intervals.
* `MeasureTheory.DyadicGrid.intervals_nested_or_disjoint`,
  `MeasureTheory.DyadicGrid.dyadicSubinterval_mem_intervals`,
  `MeasureTheory.DyadicGrid.exists_subset_pairwiseDisjoint_interval_of_le`,
  `MeasureTheory.exists_shifted_interval_superset_Icc`: grid geometry, relative bisection closure,
  maximal intervals, and one-dimensional three-lattice covering.
* `MeasureTheory.dyadicRect`, `MeasureTheory.IsDyadicRect`, `MeasureTheory.IsInterval1D`,
  `MeasureTheory.IsAxisParallelRect`, `MeasureTheory.isInterval1D_iff_Ioo_Icc`,
  `MeasureTheory.isAxisParallelRect_iff_Ioo_Icc`: product dyadic rectangles and continuous
  axis-parallel rectangles.
* `MeasureTheory.dyadicMaximal1D`, `MeasureTheory.dyadicStrongMaximal`,
  `MeasureTheory.strongMaximal`: one-dimensional dyadic, dyadic strong, and continuous strong
  maximal operators.
* `MeasureTheory.lt_strongMaximal_iff_open`, `MeasureTheory.lowerSemicontinuous_strongMaximal`,
  `MeasureTheory.measurable_strongMaximal`, `MeasureTheory.measurable_dyadicStrongMaximal`,
  `MeasureTheory.measurable_dyadicMaximal1D`: open-rectangle characterization, lower
  semicontinuity, and unconditional Borel measurability.
* `MeasureTheory.strongMaximal_le_six_pow_mul_sum_shifted`,
  `MeasureTheory.strongMaximal_indicator_unitBox_zero`: pointwise `6 ^ d` three-lattice domination
  and unit-box boundary benchmark.

## References

* Sheldy Ombrosi, Guillermo Rey, *Improved weighted bounds for the strong maximal function*,
  arXiv:2609.17246 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. One-Dimensional Dyadic Grids -/

/-- A one-dimensional dyadic grid on `ℝ`, specified by a scale-origin sequence `origin : ℤ → ℝ`
whose consecutive steps `origin (k + 1) - origin k` are integer multiples of `2 ^ k`. -/
structure DyadicGrid where
  /-- Scale-origin sequence `o(k)` of the dyadic grid at scale `k : ℤ`. -/
  origin : ℤ → ℝ
  /-- Nestedness step condition: `o(k + 1) - o(k) ∈ ℤ · 2 ^ k` for every scale `k : ℤ`. -/
  origin_step : ∀ k : ℤ, ∃ n : ℤ, origin (k + 1) - origin k = (n : ℝ) * (2 : ℝ) ^ k

/-- Two one-dimensional dyadic grids are equal if and only if they have the same scale origins. -/
@[ext]
theorem DyadicGrid.ext {G G' : DyadicGrid} (h : ∀ k, G.origin k = G'.origin k) : G = G' := by
  cases G; cases G'; congr; exact funext h

/-- The standard one-dimensional dyadic grid on `ℝ`, with `origin k = 0` for all `k : ℤ`. -/
def DyadicGrid.standard : DyadicGrid where
  origin _ := 0
  origin_step _ := ⟨0, by simp⟩

@[simp]
theorem DyadicGrid.standard_origin (k : ℤ) : DyadicGrid.standard.origin k = 0 := by rfl

/-- The shifted one-dimensional dyadic grid `𝒟^(s)` for `s : Fin 3`, with scale origin
`((shiftedSign k * s) / 3) * 2 ^ k`. -/
noncomputable def DyadicGrid.shifted (s : Fin 3) : DyadicGrid where
  origin k := ((shiftedSign k : ℝ) * (s.val : ℝ) / 3) * (2 : ℝ) ^ k
  origin_step k := by
    refine ⟨-shiftedSign k * (s.val : ℤ), ?_⟩
    rw [shiftedSign_add_one, zpow_add_one₀ two_ne_zero]; push_cast; ring

@[simp]
theorem DyadicGrid.shifted_origin (s : Fin 3) (k : ℤ) :
    (DyadicGrid.shifted s).origin k = ((shiftedSign k : ℝ) * (s.val : ℝ) / 3) * (2 : ℝ) ^ k := by
  rfl

/-- The half-open dyadic interval `[o(k) + m * 2 ^ k, o(k) + (m + 1) * 2 ^ k)` of `G` at scale `k`
and integer position `m`. -/
noncomputable def DyadicGrid.interval (G : DyadicGrid) (k m : ℤ) : Set ℝ :=
  Ico (G.origin k + (m : ℝ) * (2 : ℝ) ^ k) (G.origin k + ((m : ℝ) + 1) * (2 : ℝ) ^ k)

theorem DyadicGrid.interval_def (G : DyadicGrid) (k m : ℤ) :
    G.interval k m =
      Ico (G.origin k + (m : ℝ) * (2 : ℝ) ^ k) (G.origin k + ((m : ℝ) + 1) * (2 : ℝ) ^ k) := by
  rfl

/-- The integer position `⌊(x - o(k)) / 2 ^ k⌋` of the unique scale-`k` interval of `G`
containing `x`. -/
noncomputable def DyadicGrid.index (G : DyadicGrid) (k : ℤ) (x : ℝ) : ℤ :=
  ⌊(x - G.origin k) / (2 : ℝ) ^ k⌋

theorem DyadicGrid.index_def (G : DyadicGrid) (k : ℤ) (x : ℝ) :
    G.index k x = ⌊(x - G.origin k) / (2 : ℝ) ^ k⌋ := by rfl

/-- The family `{G.interval k m | k, m : ℤ}` of all dyadic intervals in `G`. -/
def DyadicGrid.intervals (G : DyadicGrid) : Set (Set ℝ) :=
  {I | ∃ k m : ℤ, I = G.interval k m}

@[simp]
theorem DyadicGrid.mem_intervals_iff {G : DyadicGrid} {I : Set ℝ} :
    I ∈ G.intervals ↔ ∃ k m : ℤ, I = G.interval k m := by rfl

/-- Every interval `G.interval k m` belongs to `G.intervals`. -/
theorem DyadicGrid.interval_mem_intervals (G : DyadicGrid) (k m : ℤ) :
    G.interval k m ∈ G.intervals := ⟨k, m, rfl⟩

@[simp]
theorem DyadicGrid.mem_interval_iff {G : DyadicGrid} {k m : ℤ} {x : ℝ} :
    x ∈ G.interval k m ↔ G.index k x = m := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  rw [DyadicGrid.interval_def, DyadicGrid.index_def, mem_Ico, Int.floor_eq_iff,
    le_div_iff₀ h2, div_lt_iff₀ h2]
  constructor <;> (rintro ⟨h1, h2'⟩; constructor <;> linarith)

/-- Every real number `x` belongs to the scale-`k` interval of `G` indexed by `G.index k x`. -/
theorem DyadicGrid.mem_interval_index (G : DyadicGrid) (k : ℤ) (x : ℝ) :
    x ∈ G.interval k (G.index k x) := G.mem_interval_iff.mpr rfl

/-- Every dyadic interval of `G` is Borel measurable. -/
theorem DyadicGrid.measurableSet_interval (G : DyadicGrid) (k m : ℤ) :
    MeasurableSet (G.interval k m) := measurableSet_Ico

@[simp]
theorem DyadicGrid.volume_interval (G : DyadicGrid) (k m : ℤ) :
    volume (G.interval k m) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  rw [DyadicGrid.interval_def, Real.volume_Ico]; congr 1; ring

/-- Every dyadic interval of `G` has strictly positive Lebesgue measure. -/
theorem DyadicGrid.volume_interval_pos (G : DyadicGrid) (k m : ℤ) :
    0 < volume (G.interval k m) := by
  rw [G.volume_interval]; exact ENNReal.ofReal_pos.mpr (zpow_pos two_pos k)

/-- Every dyadic interval of `G` has finite Lebesgue measure. -/
theorem DyadicGrid.volume_interval_ne_top (G : DyadicGrid) (k m : ℤ) :
    volume (G.interval k m) ≠ ∞ := by
  rw [G.volume_interval]; exact ENNReal.ofReal_ne_top

/-- Every dyadic interval of `G` is nonempty. -/
theorem DyadicGrid.interval_nonempty (G : DyadicGrid) (k m : ℤ) :
    (G.interval k m).Nonempty :=
  nonempty_of_measure_ne_zero (G.volume_interval_pos k m).ne'

@[simp]
theorem DyadicGrid.disjoint_interval_iff {G : DyadicGrid} {k m m' : ℤ} :
    Disjoint (G.interval k m) (G.interval k m') ↔ m ≠ m' := by
  refine ⟨fun h hm ↦ ?_, fun h ↦ Set.disjoint_left.mpr fun _ hx hx' ↦
    h ((G.mem_interval_iff.mp hx).symm.trans (G.mem_interval_iff.mp hx'))⟩
  subst hm; exact (G.interval_nonempty k m).ne_empty (disjoint_self.mp h)

/-- Across any scales `j ≤ k`, `G.origin k - G.origin j` is an integer multiple of `2 ^ j`. -/
theorem DyadicGrid.origin_sub_eq_int_mul_zpow (G : DyadicGrid) {j k : ℤ} (hjk : j ≤ k) :
    ∃ c : ℤ, G.origin k - G.origin j = (c : ℝ) * (2 : ℝ) ^ j := by
  induction k, hjk using Int.leInduction with
  | base => exact ⟨0, by simp⟩
  | succ k _ ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨n, hn⟩ := G.origin_step k
    have hkj : j + ((k - j).toNat : ℤ) = k := by omega
    have hzpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - j).toNat * (2 : ℝ) ^ j := by
      conv_lhs => rw [← hkj]
      rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
    refine ⟨c + n * (2 : ℤ) ^ (k - j).toNat, ?_⟩
    calc G.origin (k + 1) - G.origin j
        = (G.origin k - G.origin j) + (G.origin (k + 1) - G.origin k) := by ring
      _ = (c : ℝ) * (2 : ℝ) ^ j + (n : ℝ) * ((2 : ℝ) ^ (k - j).toNat * (2 : ℝ) ^ j) := by
          rw [hc, hn, hzpow]
      _ = ((c + n * (2 : ℤ) ^ (k - j).toNat : ℤ) : ℝ) * (2 : ℝ) ^ j := by push_cast; ring

/-- If `j ≤ k` and `x ∈ G.interval j m`, then `G.interval j m` is contained in the scale-`k`
interval `G.interval k (G.index k x)`. -/
theorem DyadicGrid.interval_subset_interval_index (G : DyadicGrid) {j k m : ℤ} {x : ℝ}
    (hjk : j ≤ k) (hx : x ∈ G.interval j m) :
    G.interval j m ⊆ G.interval k (G.index k x) := by
  set m' : ℤ := G.index k x
  have hxk : x ∈ G.interval k m' := G.mem_interval_index k x
  obtain ⟨c, hc⟩ := G.origin_sub_eq_int_mul_zpow hjk
  set q : ℕ := (k - j).toNat
  have hkj : j + (q : ℤ) = k := by omega
  have hzpow : (2 : ℝ) ^ k = (2 : ℝ) ^ q * (2 : ℝ) ^ j := by
    conv_lhs => rw [← hkj]
    rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  have horig : G.origin k = G.origin j + (c : ℝ) * (2 : ℝ) ^ j := by linarith
  simp only [DyadicGrid.interval_def] at hx hxk ⊢
  have hlo_eq : G.origin k + (m' : ℝ) * (2 : ℝ) ^ k =
      G.origin j + ((c + m' * (2 : ℤ) ^ q : ℤ) : ℝ) * (2 : ℝ) ^ j := by
    rw [horig, hzpow]; push_cast; ring
  have hhi_eq : G.origin k + ((m' : ℝ) + 1) * (2 : ℝ) ^ k =
      G.origin j + ((c + (m' + 1) * (2 : ℤ) ^ q : ℤ) : ℝ) * (2 : ℝ) ^ j := by
    rw [horig, hzpow]; push_cast; ring
  rw [hlo_eq, hhi_eq] at hxk ⊢
  have hlo_lt : ((c + m' * (2 : ℤ) ^ q : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by
    conv_rhs => rw [Int.cast_add, Int.cast_one]
    exact lt_of_mul_lt_mul_right (by linarith [hxk.1, hx.2] :
      ((c + m' * (2 : ℤ) ^ q : ℤ) : ℝ) * (2 : ℝ) ^ j < ((m : ℝ) + 1) * (2 : ℝ) ^ j) h2j.le
  have hhi_lt : (m : ℝ) < ((c + (m' + 1) * (2 : ℤ) ^ q : ℤ) : ℝ) :=
    lt_of_mul_lt_mul_right (by linarith [hx.1, hxk.2] :
      (m : ℝ) * (2 : ℝ) ^ j < ((c + (m' + 1) * (2 : ℤ) ^ q : ℤ) : ℝ) * (2 : ℝ) ^ j) h2j.le
  have hlo_int : c + m' * (2 : ℤ) ^ q ≤ m := by linarith [Int.cast_lt.mp hlo_lt]
  have hhi_int : m + 1 ≤ c + (m' + 1) * (2 : ℤ) ^ q := by linarith [Int.cast_lt.mp hhi_lt]
  have hlo_real : ((c + m' * (2 : ℤ) ^ q : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo_int
  have hhi_real : (m : ℝ) + 1 ≤ ((c + (m' + 1) * (2 : ℤ) ^ q : ℤ) : ℝ) := by
    exact_mod_cast hhi_int
  exact Ico_subset_Ico (by nlinarith) (by nlinarith)

/-- For scales `j ≤ k`, any scale-`j` interval of `G` is either contained in or disjoint from any
scale-`k` interval of `G`. -/
theorem DyadicGrid.interval_subset_or_disjoint (G : DyadicGrid) {j k : ℤ} (hjk : j ≤ k)
    (m m' : ℤ) :
    G.interval j m ⊆ G.interval k m' ∨ Disjoint (G.interval j m) (G.interval k m') := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨x, hxj, hxk⟩
  rw [← G.mem_interval_iff.mp hxk]
  exact G.interval_subset_interval_index hjk hxj

/-- Any two dyadic intervals in `G.intervals` are either nested (`I ⊆ J` or `J ⊆ I`) or disjoint. -/
theorem DyadicGrid.intervals_nested_or_disjoint (G : DyadicGrid) {I J : Set ℝ}
    (hI : I ∈ G.intervals) (hJ : J ∈ G.intervals) :
    I ⊆ J ∨ J ⊆ I ∨ Disjoint I J := by
  obtain ⟨j, m, rfl⟩ := hI
  obtain ⟨k, m', rfl⟩ := hJ
  rcases le_total j k with hjk | hkj
  · exact (G.interval_subset_or_disjoint hjk m m').imp id Or.inr
  · exact (G.interval_subset_or_disjoint hkj m' m).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ symm)

/-- The family `G.intervals` of all dyadic intervals in `G` is countable. -/
theorem DyadicGrid.countable_intervals (G : DyadicGrid) : G.intervals.Countable := by
  have heq : G.intervals = Set.range fun p : ℤ × ℤ ↦ G.interval p.1 p.2 := by
    ext I; simp [Prod.exists, eq_comm]
  rw [heq]; exact Set.countable_range _

/-- Every relative dyadic bisection subinterval `dyadicSubinterval a b n r` of a grid interval
`[a, b) = G.interval k m` belongs to `G.intervals`. -/
theorem DyadicGrid.dyadicSubinterval_mem_intervals (G : DyadicGrid) (k m : ℤ) (n : ℕ)
    (r : Fin (2 ^ n)) :
    dyadicSubinterval (G.origin k + (m : ℝ) * (2 : ℝ) ^ k)
      (G.origin k + ((m : ℝ) + 1) * (2 : ℝ) ^ k) n r ∈ G.intervals := by
  obtain ⟨c, hc⟩ := G.origin_sub_eq_int_mul_zpow (j := k - (n : ℤ)) (k := k) (by omega)
  have horig : G.origin k = G.origin (k - (n : ℤ)) + (c : ℝ) * (2 : ℝ) ^ (k - (n : ℤ)) := by
    linarith
  have hzpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - (n : ℤ)) * (2 : ℝ) ^ n := by
    rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ two_ne_zero]; congr 1; omega
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  refine ⟨k - (n : ℤ), c + m * (2 : ℤ) ^ n + (r.val : ℤ), ?_⟩
  rw [dyadicSubinterval_def, DyadicGrid.interval_def]
  congr 1 <;> (rw [horig, hzpow]; field_simp [h2n]; push_cast; ring)

/-- **Maximal dyadic intervals.** In any scale-bounded index family `T ⊆ ℤ × ℤ` (`p.1 ≤ N` for
`p ∈ T`), the inclusion-maximal intervals form a pairwise disjoint subfamily `T' ⊆ T` covering
every interval indexed by `T`. -/
theorem DyadicGrid.exists_subset_pairwiseDisjoint_interval_of_le {G : DyadicGrid}
    {T : Set (ℤ × ℤ)} {N : ℤ} (hT : ∀ p ∈ T, p.1 ≤ N) :
    ∃ T' ⊆ T, T'.PairwiseDisjoint (fun p ↦ G.interval p.1 p.2) ∧
      ∀ p ∈ T, ∃ p' ∈ T', G.interval p.1 p.2 ⊆ G.interval p'.1 p'.2 := by
  refine ⟨{p ∈ T | ∀ p' ∈ T, G.interval p.1 p.2 ⊆ G.interval p'.1 p'.2 → p'.1 ≤ p.1},
    sep_subset _ _, ?_, fun p hp ↦ ?_⟩
  · have key : ∀ p ∈ {p ∈ T | ∀ p' ∈ T,
        G.interval p.1 p.2 ⊆ G.interval p'.1 p'.2 → p'.1 ≤ p.1},
        ∀ p' ∈ T, p.1 ≤ p'.1 → p ≠ p' →
        Disjoint (G.interval p.1 p.2) (G.interval p'.1 p'.2) := by
      intro p hp p' hp' hle hne
      refine (G.interval_subset_or_disjoint hle p.2 p'.2).resolve_left fun hsub ↦ hne ?_
      have heq : p.1 = p'.1 := le_antisymm hle (hp.2 p' hp' hsub)
      rw [← heq] at hsub
      exact Prod.ext heq (not_not.mp fun h ↦
        (G.interval_nonempty _ _).ne_empty ((G.disjoint_interval_iff.mpr h).eq_bot_of_le hsub))
    intro p hp p' hp' hne
    rcases le_total p.1 p'.1 with h | h
    · exact key p hp p' hp'.1 h hne
    · exact (key p' hp' p hp.1 h hne.symm).symm
  · obtain ⟨j₀, ⟨p₀, hp₀T, rfl, hp₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun j ↦ ∃ p' ∈ T, p'.1 = j ∧ G.interval p.1 p.2 ⊆ G.interval p'.1 p'.2)
      ⟨N, fun _ ⟨p', hp', hpj, _⟩ ↦ hpj ▸ hT p' hp'⟩ ⟨p.1, p, hp, rfl, subset_rfl⟩
    exact ⟨p₀, ⟨hp₀T, fun p' hp' hsub ↦ hmax _ ⟨p', hp', rfl, hp₀.trans hsub⟩⟩, hp₀⟩

/-- **One-dimensional three-lattice covering.** Every nondegenerate closed interval `Icc a b`
(`a < b`) is contained in a shifted dyadic interval `(DyadicGrid.shifted s).interval k m` for one
of the three shifts `s : Fin 3`, of length `2 ^ k ≤ 6 * (b - a)`. -/
theorem exists_shifted_interval_superset_Icc {a b : ℝ} (hab : a < b) :
    ∃ (s : Fin 3) (k m : ℤ),
      Icc a b ⊆ (DyadicGrid.shifted s).interval k m ∧ (2 : ℝ) ^ k ≤ 6 * (b - a) := by
  obtain ⟨j, hj_le, hj_lt⟩ := exists_mem_Ico_zpow (by linarith : 0 < 3 * (b - a)) one_lt_two
  set k : ℤ := j + 1
  have hzpow : (2 : ℝ) ^ k = (2 : ℝ) ^ j * 2 := zpow_add_one₀ two_ne_zero j
  have hdiff : b - a < (2 : ℝ) ^ k / 3 := by linarith
  obtain ⟨ω, m, hsub⟩ := exists_shiftedDyadicCube_superset_pi_Icc (ι := Unit) (k := k)
    (a := fun _ ↦ a) (b := fun _ ↦ b) (fun _ ↦ hab.le) (fun _ ↦ hdiff)
  rw [shiftedDyadicCube_eq_pi] at hsub
  refine ⟨ω (), k, m (), fun x hx ↦ ?_, by linarith⟩
  have hx_pi : (fun _ : Unit ↦ x) ∈ Set.univ.pi (fun _ : Unit ↦ Icc a b) := fun _ _ ↦ hx
  have hx' := hsub hx_pi () trivial
  rw [DyadicGrid.interval_def, DyadicGrid.shifted_origin]
  convert hx' using 2 <;> ring

/-! ### 2. Product Dyadic Rectangles and Continuous Axis-Parallel Rectangles -/

section ProductRect

variable {d : ℕ} {𝒟 : Fin d → DyadicGrid}

/-- The product dyadic rectangle `∏ᵢ (𝒟 i).interval (k i) (m i)` in `Fin d → ℝ`. -/
noncomputable def dyadicRect (𝒟 : Fin d → DyadicGrid) (k m : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ (𝒟 i).interval (k i) (m i)

theorem dyadicRect_def (𝒟 : Fin d → DyadicGrid) (k m : Fin d → ℤ) :
    dyadicRect 𝒟 k m = Set.univ.pi fun i ↦ (𝒟 i).interval (k i) (m i) := by rfl

@[simp] theorem mem_dyadicRect_iff {k m : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ dyadicRect 𝒟 k m ↔ ∀ i, (𝒟 i).index (k i) (x i) = m i := by simp [dyadicRect_def]

/-- Every `x : Fin d → ℝ` belongs to the scale-`k` product dyadic rectangle containing `x`. -/
theorem mem_dyadicRect_index (𝒟 : Fin d → DyadicGrid) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    x ∈ dyadicRect 𝒟 k (fun i ↦ (𝒟 i).index (k i) (x i)) := mem_dyadicRect_iff.mpr fun _ ↦ rfl

/-- Every product dyadic rectangle is Borel measurable. -/
theorem measurableSet_dyadicRect (𝒟 : Fin d → DyadicGrid) (k m : Fin d → ℤ) :
    MeasurableSet (dyadicRect 𝒟 k m) :=
  MeasurableSet.univ_pi fun i ↦ (𝒟 i).measurableSet_interval (k i) (m i)

@[simp] theorem volume_dyadicRect (𝒟 : Fin d → DyadicGrid) (k m : Fin d → ℤ) :
    volume (dyadicRect 𝒟 k m) = ∏ i, ENNReal.ofReal ((2 : ℝ) ^ (k i)) := by
  rw [dyadicRect_def, volume_pi_pi]; simp

/-- Every product dyadic rectangle has strictly positive Lebesgue measure. -/
theorem volume_dyadicRect_pos (𝒟 : Fin d → DyadicGrid) (k m : Fin d → ℤ) :
    0 < volume (dyadicRect 𝒟 k m) := by
  rw [volume_dyadicRect]
  exact pos_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ENNReal.ofReal_pos.mpr (zpow_pos two_pos (k i))).ne')

/-- Every product dyadic rectangle has finite Lebesgue measure. -/
theorem volume_dyadicRect_ne_top (𝒟 : Fin d → DyadicGrid) (k m : Fin d → ℤ) :
    volume (dyadicRect 𝒟 k m) ≠ ∞ := by
  rw [volume_dyadicRect]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

/-- Every product dyadic rectangle is nonempty. -/
theorem dyadicRect_nonempty (𝒟 : Fin d → DyadicGrid) (k m : Fin d → ℤ) :
    (dyadicRect 𝒟 k m).Nonempty := nonempty_of_measure_ne_zero (volume_dyadicRect_pos 𝒟 k m).ne'

@[simp] theorem disjoint_dyadicRect_iff {k m m' : Fin d → ℤ} :
    Disjoint (dyadicRect 𝒟 k m) (dyadicRect 𝒟 k m') ↔ m ≠ m' := by
  refine ⟨fun h hm ↦ ?_, fun h ↦ Set.disjoint_left.mpr fun _ hx hx' ↦
    h (funext fun i ↦ (mem_dyadicRect_iff.mp hx i).symm.trans (mem_dyadicRect_iff.mp hx' i))⟩
  subst hm; exact (dyadicRect_nonempty 𝒟 k m).ne_empty (disjoint_self.mp h)

/-- Predicate asserting that `R ⊆ ℝ^d` belongs to the product dyadic rectangle family over `𝒟`. -/
def IsDyadicRect (𝒟 : Fin d → DyadicGrid) (R : Set (Fin d → ℝ)) : Prop :=
  ∃ k m : Fin d → ℤ, R = dyadicRect 𝒟 k m

theorem isDyadicRect_def (𝒟 : Fin d → DyadicGrid) (R : Set (Fin d → ℝ)) :
    IsDyadicRect 𝒟 R ↔ ∃ k m : Fin d → ℤ, R = dyadicRect 𝒟 k m := by rfl

/-- Every `dyadicRect 𝒟 k m` satisfies `IsDyadicRect 𝒟`. -/
theorem dyadicRect_isDyadicRect (𝒟 : Fin d → DyadicGrid) (k m : Fin d → ℤ) :
    IsDyadicRect 𝒟 (dyadicRect 𝒟 k m) := ⟨k, m, rfl⟩

/-- `R` is a product dyadic rectangle over `𝒟` iff `R = ∏ᵢ Iᵢ` with each `Iᵢ ∈ (𝒟 i).intervals`. -/
theorem isDyadicRect_iff_pi {R : Set (Fin d → ℝ)} :
    IsDyadicRect 𝒟 R ↔ ∃ I : Fin d → Set ℝ, (∀ i, I i ∈ (𝒟 i).intervals) ∧ R = Set.univ.pi I := by
  constructor
  · rintro ⟨k, m, rfl⟩
    exact ⟨fun i ↦ (𝒟 i).interval (k i) (m i),
      fun i ↦ (𝒟 i).interval_mem_intervals (k i) (m i), rfl⟩
  · rintro ⟨I, hI, rfl⟩
    choose k m hkm using hI
    exact ⟨k, m, by rw [dyadicRect_def]; exact Set.pi_congr rfl fun i _ ↦ hkm i⟩

/-- Every product dyadic rectangle is Borel measurable. -/
theorem IsDyadicRect.measurableSet {R : Set (Fin d → ℝ)} (hR : IsDyadicRect 𝒟 R) :
    MeasurableSet R := by obtain ⟨k, m, rfl⟩ := hR; exact measurableSet_dyadicRect 𝒟 k m

/-- Every product dyadic rectangle has strictly positive Lebesgue measure. -/
theorem IsDyadicRect.volume_pos {R : Set (Fin d → ℝ)} (hR : IsDyadicRect 𝒟 R) : 0 < volume R := by
  obtain ⟨k, m, rfl⟩ := hR; exact volume_dyadicRect_pos 𝒟 k m

/-- Every product dyadic rectangle has finite Lebesgue measure (`≠ ∞`). -/
theorem IsDyadicRect.volume_ne_top {R : Set (Fin d → ℝ)} (hR : IsDyadicRect 𝒟 R) :
    volume R ≠ ∞ := by obtain ⟨k, m, rfl⟩ := hR; exact volume_dyadicRect_ne_top 𝒟 k m

/-- Every product dyadic rectangle has finite Lebesgue measure (`< ∞`). -/
theorem IsDyadicRect.volume_lt_top {R : Set (Fin d → ℝ)} (hR : IsDyadicRect 𝒟 R) :
    volume R < ∞ := hR.volume_ne_top.lt_top

/-- Every product dyadic rectangle is nonempty. -/
theorem IsDyadicRect.nonempty {R : Set (Fin d → ℝ)} (hR : IsDyadicRect 𝒟 R) : R.Nonempty := by
  obtain ⟨k, m, rfl⟩ := hR; exact dyadicRect_nonempty 𝒟 k m

/-- The family `{R | IsDyadicRect 𝒟 R}` of all product dyadic rectangles over `𝒟` is countable. -/
theorem countable_setOf_isDyadicRect (𝒟 : Fin d → DyadicGrid) :
    {R | IsDyadicRect 𝒟 R}.Countable := by
  have heq : {R | IsDyadicRect 𝒟 R} =
      Set.range fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ dyadicRect 𝒟 p.1 p.2 := by
    ext R; simp [isDyadicRect_def, Prod.exists, eq_comm]
  rw [heq]; exact Set.countable_range _

end ProductRect

/-- A nondegenerate bounded interval in `ℝ`: an order-connected bounded set of positive Lebesgue
measure. -/
def IsInterval1D (J : Set ℝ) : Prop :=
  J.OrdConnected ∧ Bornology.IsBounded J ∧ 0 < volume J

theorem isInterval1D_def (J : Set ℝ) :
    IsInterval1D J ↔ J.OrdConnected ∧ Bornology.IsBounded J ∧ 0 < volume J := by rfl

/-- Characterization of nondegenerate bounded intervals in `ℝ`: `IsInterval1D J` holds if and only
if `Ioo a b ⊆ J ⊆ Icc a b` for some `a < b`. -/
theorem isInterval1D_iff_Ioo_Icc {J : Set ℝ} :
    IsInterval1D J ↔ ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ J ∧ J ⊆ Icc a b := by
  constructor
  · rw [isInterval1D_def]
    rintro ⟨hord, hbdd, hvol⟩
    obtain ⟨x₀, hx₀⟩ : J.Nonempty := nonempty_of_measure_ne_zero hvol.ne'
    have hlow : BddBelow J := hbdd.bddBelow
    have hhigh : BddAbove J := hbdd.bddAbove
    set a : ℝ := sInf J
    set b : ℝ := sSup J
    have hJcc : J ⊆ Icc a b := fun x hx ↦ ⟨csInf_le hlow hx, le_csSup hhigh hx⟩
    have hab_le : a ≤ b := (csInf_le hlow hx₀).trans (le_csSup hhigh hx₀)
    have hab : a < b := hab_le.lt_of_ne fun heq ↦
      hvol.ne' (measure_mono_null hJcc
        (by rw [Real.volume_Icc, heq, sub_self, ENNReal.ofReal_zero]))
    refine ⟨a, b, hab, fun x hx ↦ ?_, hJcc⟩
    obtain ⟨u, huJ, hux⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hx.1
    obtain ⟨v, hvJ, hxv⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hx.2
    exact hord.out huJ hvJ ⟨hux.le, hxv.le⟩
  · rintro ⟨a, b, hab, hIoo, hIcc⟩
    rw [isInterval1D_def]
    refine ⟨ordConnected_def.mpr fun x hx y hy z hz ↦ ?_, (isBounded_Icc a b).subset hIcc, ?_⟩
    · rcases eq_or_lt_of_le hz.1 with rfl | hxz
      · exact hx
      · rcases eq_or_lt_of_le hz.2 with rfl | hzy
        · exact hy
        · exact hIoo ⟨(hIcc hx).1.trans_lt hxz, hzy.trans_le (hIcc hy).2⟩
    · have hpos : 0 < volume (Ioo a b) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      exact hpos.trans_le (measure_mono hIoo)

/-- Every nondegenerate bounded interval in `ℝ` is Borel measurable. -/
theorem IsInterval1D.measurableSet {J : Set ℝ} (hJ : IsInterval1D J) : MeasurableSet J :=
  hJ.1.measurableSet

/-- Every nondegenerate bounded interval in `ℝ` has finite Lebesgue measure (`< ∞`). -/
theorem IsInterval1D.volume_lt_top {J : Set ℝ} (hJ : IsInterval1D J) : volume J < ∞ := by
  obtain ⟨a, b, _, _, hIcc⟩ := isInterval1D_iff_Ioo_Icc.mp hJ
  exact (measure_mono hIcc).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- Every nondegenerate bounded interval in `ℝ` has finite Lebesgue measure (`≠ ∞`). -/
theorem IsInterval1D.volume_ne_top {J : Set ℝ} (hJ : IsInterval1D J) : volume J ≠ ∞ :=
  hJ.volume_lt_top.ne

/-- Every nondegenerate bounded interval in `ℝ` is nonempty. -/
theorem IsInterval1D.nonempty {J : Set ℝ} (hJ : IsInterval1D J) : J.Nonempty :=
  nonempty_of_measure_ne_zero hJ.2.2.ne'

/-- Open intervals `Ioo a b` with `a < b` satisfy `IsInterval1D`. -/
theorem isInterval1D_Ioo {a b : ℝ} (hab : a < b) : IsInterval1D (Ioo a b) :=
  isInterval1D_iff_Ioo_Icc.mpr ⟨a, b, hab, subset_rfl, Ioo_subset_Icc_self⟩

/-- Half-open intervals `Ico a b` with `a < b` satisfy `IsInterval1D`. -/
theorem isInterval1D_Ico {a b : ℝ} (hab : a < b) : IsInterval1D (Ico a b) :=
  isInterval1D_iff_Ioo_Icc.mpr ⟨a, b, hab, Ioo_subset_Ico_self, Ico_subset_Icc_self⟩

/-- Closed intervals `Icc a b` with `a < b` satisfy `IsInterval1D`. -/
theorem isInterval1D_Icc {a b : ℝ} (hab : a < b) : IsInterval1D (Icc a b) :=
  isInterval1D_iff_Ioo_Icc.mpr ⟨a, b, hab, Ioo_subset_Icc_self, subset_rfl⟩

/-- Every dyadic interval `G.interval k m` is a nondegenerate bounded interval. -/
theorem DyadicGrid.isInterval1D_interval (G : DyadicGrid) (k m : ℤ) :
    IsInterval1D (G.interval k m) := by
  rw [DyadicGrid.interval_def]
  exact isInterval1D_Ico (by linarith [zpow_pos (zero_lt_two : (0 : ℝ) < 2) k])

/-- Every member of `G.intervals` is a nondegenerate bounded interval. -/
theorem DyadicGrid.isInterval1D_of_mem_intervals {G : DyadicGrid} {I : Set ℝ}
    (hI : I ∈ G.intervals) : IsInterval1D I := by
  obtain ⟨k, m, rfl⟩ := hI; exact G.isInterval1D_interval k m

private lemma volume_eq_ofReal_of_Ioo_subset_subset_Icc {J : Set ℝ} {a b : ℝ}
    (hIoo : Ioo a b ⊆ J) (hIcc : J ⊆ Icc a b) :
    volume J = ENNReal.ofReal (b - a) :=
  le_antisymm ((measure_mono hIcc).trans_eq Real.volume_Icc)
    (Real.volume_Ioo.symm.trans_le (measure_mono hIoo))

/-- An axis-parallel rectangle in `ℝ^d` (`Fin d → ℝ`): a Cartesian product `∏ᵢ Iᵢ` of
nondegenerate bounded one-dimensional intervals `Iᵢ`. -/
def IsAxisParallelRect (d : ℕ) (R : Set (Fin d → ℝ)) : Prop :=
  ∃ I : Fin d → Set ℝ, (∀ i, IsInterval1D (I i)) ∧ R = Set.univ.pi I

theorem isAxisParallelRect_def (d : ℕ) (R : Set (Fin d → ℝ)) :
    IsAxisParallelRect d R ↔
      ∃ I : Fin d → Set ℝ, (∀ i, IsInterval1D (I i)) ∧ R = Set.univ.pi I := by rfl

/-- Characterization of axis-parallel rectangles via coordinate endpoint bounds
`a i < b i` and `Ioo (a i) (b i) ⊆ I i ⊆ Icc (a i) (b i)`. -/
theorem isAxisParallelRect_iff_Ioo_Icc {d : ℕ} {R : Set (Fin d → ℝ)} :
    IsAxisParallelRect d R ↔
      ∃ (I : Fin d → Set ℝ) (a b : Fin d → ℝ),
        (∀ i, a i < b i ∧ Ioo (a i) (b i) ⊆ I i ∧ I i ⊆ Icc (a i) (b i)) ∧
          R = Set.univ.pi I := by
  constructor
  · rintro ⟨I, hI, rfl⟩
    choose a b hab using fun i ↦ isInterval1D_iff_Ioo_Icc.mp (hI i)
    exact ⟨I, a, b, hab, rfl⟩
  · rintro ⟨I, a, b, hab, rfl⟩
    exact ⟨I, fun i ↦ isInterval1D_iff_Ioo_Icc.mpr ⟨a i, b i, hab i⟩, rfl⟩

/-- Every axis-parallel rectangle in `ℝ^d` is Borel measurable. -/
theorem IsAxisParallelRect.measurableSet {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : IsAxisParallelRect d R) : MeasurableSet R := by
  obtain ⟨I, hI, rfl⟩ := hR; exact MeasurableSet.univ_pi fun i ↦ (hI i).measurableSet

/-- Every axis-parallel rectangle in `ℝ^d` has strictly positive Lebesgue measure. -/
theorem IsAxisParallelRect.volume_pos {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : IsAxisParallelRect d R) : 0 < volume R := by
  obtain ⟨I, hI, rfl⟩ := hR; rw [volume_pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hI i).2.2.ne')

/-- Every axis-parallel rectangle in `ℝ^d` has finite Lebesgue measure (`< ∞`). -/
theorem IsAxisParallelRect.volume_lt_top {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : IsAxisParallelRect d R) : volume R < ∞ := by
  obtain ⟨I, hI, rfl⟩ := hR; rw [volume_pi_pi]
  exact ENNReal.prod_lt_top fun i _ ↦ (hI i).volume_lt_top

/-- Every axis-parallel rectangle in `ℝ^d` has finite Lebesgue measure (`≠ ∞`). -/
theorem IsAxisParallelRect.volume_ne_top {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : IsAxisParallelRect d R) : volume R ≠ ∞ := hR.volume_lt_top.ne

/-- Every axis-parallel rectangle in `ℝ^d` is nonempty. -/
theorem IsAxisParallelRect.nonempty {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : IsAxisParallelRect d R) : R.Nonempty := nonempty_of_measure_ne_zero hR.volume_pos.ne'

/-- Every axis-parallel rectangle `R` in `ℝ^d` contains a nonempty open coordinate box
`∏ᵢ Ioo (a i) (b i)` (`a i < b i`) that equals `R` almost everywhere under Lebesgue measure. -/
theorem IsAxisParallelRect.exists_pi_Ioo_ae_eq {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : IsAxisParallelRect d R) :
    ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧
      (Set.univ.pi fun i ↦ Ioo (a i) (b i)) ⊆ R ∧
      (Set.univ.pi fun i ↦ Ioo (a i) (b i)) =ᵐ[volume] R := by
  obtain ⟨I, a, b, hab, rfl⟩ := isAxisParallelRect_iff_Ioo_Icc.mp hR
  have hsub : (Set.univ.pi fun i ↦ Ioo (a i) (b i)) ⊆ Set.univ.pi I :=
    Set.pi_mono fun i _ ↦ (hab i).2.1
  have hvol : volume (Set.univ.pi I) ≤ volume (Set.univ.pi fun i ↦ Ioo (a i) (b i)) := by
    rw [volume_pi_pi, Real.volume_pi_Ioo]
    exact le_of_eq (Finset.prod_congr rfl fun i _ ↦
      volume_eq_ofReal_of_Ioo_subset_subset_Icc (hab i).2.1 (hab i).2.2)
  exact ⟨a, b, fun i ↦ (hab i).1, hsub, ae_eq_of_subset_of_measure_ge hsub hvol
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet hR.volume_ne_top⟩

/-- Open coordinate boxes `∏ᵢ Ioo (a i) (b i)` (`a i < b i`) satisfy `IsAxisParallelRect`. -/
theorem isAxisParallelRect_pi_Ioo {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    IsAxisParallelRect d (Set.univ.pi fun i ↦ Ioo (a i) (b i)) :=
  ⟨fun i ↦ Ioo (a i) (b i), fun i ↦ isInterval1D_Ioo (hab i), rfl⟩

/-- Half-open coordinate boxes `∏ᵢ Ico (a i) (b i)` (`a i < b i`) satisfy `IsAxisParallelRect`. -/
theorem isAxisParallelRect_pi_Ico {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    IsAxisParallelRect d (Set.univ.pi fun i ↦ Ico (a i) (b i)) :=
  ⟨fun i ↦ Ico (a i) (b i), fun i ↦ isInterval1D_Ico (hab i), rfl⟩

/-- Closed coordinate boxes `∏ᵢ Icc (a i) (b i)` (`a i < b i`) satisfy `IsAxisParallelRect`. -/
theorem isAxisParallelRect_pi_Icc {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    IsAxisParallelRect d (Set.univ.pi fun i ↦ Icc (a i) (b i)) :=
  ⟨fun i ↦ Icc (a i) (b i), fun i ↦ isInterval1D_Icc (hab i), rfl⟩

/-- Every product dyadic rectangle is a continuous axis-parallel rectangle. -/
theorem IsDyadicRect.isAxisParallelRect {d : ℕ} {𝒟 : Fin d → DyadicGrid} {R : Set (Fin d → ℝ)}
    (hR : IsDyadicRect 𝒟 R) : IsAxisParallelRect d R := by
  obtain ⟨k, m, rfl⟩ := hR
  exact ⟨fun i ↦ (𝒟 i).interval (k i) (m i), fun i ↦ (𝒟 i).isInterval1D_interval (k i) (m i), rfl⟩

/-- **Three-lattice covering for axis-parallel rectangles.** Every axis-parallel rectangle `R` in
`ℝ^d` is contained in a shifted product dyadic rectangle `dyadicRect (fun i ↦ shifted (ω i)) k m`
for some shift tuple `ω : Fin d → Fin 3`, of volume at most `6 ^ d * volume R`. -/
theorem exists_shifted_dyadicRect_superset {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : IsAxisParallelRect d R) :
    ∃ (ω : Fin d → Fin 3) (k m : Fin d → ℤ),
      R ⊆ dyadicRect (fun i ↦ DyadicGrid.shifted (ω i)) k m ∧
        volume (dyadicRect (fun i ↦ DyadicGrid.shifted (ω i)) k m) ≤
          (6 : ℝ≥0∞) ^ d * volume R := by
  obtain ⟨I, a, b, hab, rfl⟩ := isAxisParallelRect_iff_Ioo_Icc.mp hR
  choose ω k m hsub hscale using fun i ↦ exists_shifted_interval_superset_Icc (hab i).1
  refine ⟨ω, k, m, Set.pi_mono fun i _ ↦ (hab i).2.2.trans (hsub i), ?_⟩
  rw [volume_dyadicRect, volume_pi_pi]
  calc ∏ i : Fin d, ENNReal.ofReal ((2 : ℝ) ^ (k i))
      ≤ ∏ i : Fin d, ENNReal.ofReal (6 * (b i - a i)) := by gcongr with i; exact hscale i
    _ = ∏ i : Fin d, ((6 : ℝ≥0∞) * volume (I i)) := Finset.prod_congr rfl fun i _ ↦ by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          volume_eq_ofReal_of_Ioo_subset_subset_Icc (hab i).2.1 (hab i).2.2]
    _ = (6 : ℝ≥0∞) ^ d * ∏ i : Fin d, volume (I i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 3. Dyadic and Continuous Strong Maximal Operators -/

section MaximalOperators

variable {d : ℕ} {F F' : Type*} [ENorm F] [ENorm F']

/-- The one-dimensional dyadic maximal operator associated with a general dyadic grid `G`:
`M_G f(x) = ⨆_{k ∈ ℤ} ⨍_{I_G(k, index_G(k, x))} ‖f(y)‖ₑ dy`. -/
noncomputable def dyadicMaximal1D (G : DyadicGrid) (f : ℝ → F) (x : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℤ, ⨍⁻ y in G.interval k (G.index k x), ‖f y‖ₑ ∂volume

theorem dyadicMaximal1D_def (G : DyadicGrid) (f : ℝ → F) (x : ℝ) :
    dyadicMaximal1D G f x =
      ⨆ k : ℤ, ⨍⁻ y in G.interval k (G.index k x), ‖f y‖ₑ ∂volume := by rfl

/-- The dyadic strong maximal operator associated with a product dyadic grid
`𝒟 : Fin d → DyadicGrid`:
`M_{ℛ_d} f(x) = ⨆_{k ∈ ℤ^d} ⨍_{∏ᵢ I_{𝒟ᵢ}(kᵢ, index_{𝒟ᵢ}(kᵢ, xᵢ))} ‖f(y)‖ₑ dy`. -/
noncomputable def dyadicStrongMaximal (𝒟 : Fin d → DyadicGrid) (f : (Fin d → ℝ) → F)
    (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k : Fin d → ℤ, ⨍⁻ y in dyadicRect 𝒟 k (fun i ↦ (𝒟 i).index (k i) (x i)), ‖f y‖ₑ ∂volume

theorem dyadicStrongMaximal_def (𝒟 : Fin d → DyadicGrid) (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    dyadicStrongMaximal 𝒟 f x =
      ⨆ k : Fin d → ℤ,
        ⨍⁻ y in dyadicRect 𝒟 k (fun i ↦ (𝒟 i).index (k i) (x i)), ‖f y‖ₑ ∂volume := by rfl

/-- The continuous strong maximal operator on `ℝ^d` (`Fin d → ℝ`), taking the supremum of integral
averages of `‖f‖ₑ` over all axis-parallel rectangles `R` containing `x`. -/
noncomputable def strongMaximal (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (R : Set (Fin d → ℝ)) (_ : IsAxisParallelRect d R) (_ : x ∈ R), ⨍⁻ y in R, ‖f y‖ₑ ∂volume

theorem strongMaximal_def (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    strongMaximal f x =
      ⨆ (R : Set (Fin d → ℝ)) (_ : IsAxisParallelRect d R) (_ : x ∈ R),
        ⨍⁻ y in R, ‖f y‖ₑ ∂volume := by rfl

/-- The average of `‖f‖ₑ` over any dyadic interval `G.interval k m` containing `x` is bounded by
`dyadicMaximal1D G f x`. -/
theorem setLAverage_le_dyadicMaximal1D {G : DyadicGrid} (f : ℝ → F) {k m : ℤ} {x : ℝ}
    (hx : x ∈ G.interval k m) :
    ⨍⁻ y in G.interval k m, ‖f y‖ₑ ∂volume ≤ dyadicMaximal1D G f x := by
  rw [← G.mem_interval_iff.mp hx, dyadicMaximal1D_def]
  exact le_iSup (fun k ↦ ⨍⁻ y in G.interval k (G.index k x), ‖f y‖ₑ ∂volume) k

/-- The average of `‖f‖ₑ` over any `I ∈ G.intervals` containing `x` is bounded by
`dyadicMaximal1D G f x`. -/
theorem setLAverage_le_dyadicMaximal1D_of_mem_intervals {G : DyadicGrid} (f : ℝ → F) {I : Set ℝ}
    {x : ℝ} (hI : I ∈ G.intervals) (hx : x ∈ I) :
    ⨍⁻ y in I, ‖f y‖ₑ ∂volume ≤ dyadicMaximal1D G f x := by
  obtain ⟨k, m, rfl⟩ := hI; exact setLAverage_le_dyadicMaximal1D f hx

/-- Elimination rule for `dyadicMaximal1D`. -/
theorem dyadicMaximal1D_le {G : DyadicGrid} {f : ℝ → F} {x : ℝ} {a : ℝ≥0∞}
    (h : ∀ k m, x ∈ G.interval k m → ⨍⁻ y in G.interval k m, ‖f y‖ₑ ∂volume ≤ a) :
    dyadicMaximal1D G f x ≤ a := by
  rw [dyadicMaximal1D_def]; exact iSup_le fun k ↦ h k _ (G.mem_interval_index k x)

theorem lt_dyadicMaximal1D_iff {G : DyadicGrid} {f : ℝ → F} {x : ℝ} {t : ℝ≥0∞} :
    t < dyadicMaximal1D G f x ↔
      ∃ k m, x ∈ G.interval k m ∧ t < ⨍⁻ y in G.interval k m, ‖f y‖ₑ ∂volume := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hx, hlt⟩ ↦ hlt.trans_le (setLAverage_le_dyadicMaximal1D f hx)⟩
  rw [dyadicMaximal1D_def, lt_iSup_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, _, G.mem_interval_index k x, hk⟩

/-- The average of `‖f‖ₑ` over `dyadicRect 𝒟 k m` containing `x` is bounded by
`dyadicStrongMaximal 𝒟 f x`. -/
theorem setLAverage_dyadicRect_le_dyadicStrongMaximal {𝒟 : Fin d → DyadicGrid}
    (f : (Fin d → ℝ) → F) {k m : Fin d → ℤ} {x : Fin d → ℝ} (hx : x ∈ dyadicRect 𝒟 k m) :
    ⨍⁻ y in dyadicRect 𝒟 k m, ‖f y‖ₑ ∂volume ≤ dyadicStrongMaximal 𝒟 f x := by
  rw [← funext (mem_dyadicRect_iff.mp hx), dyadicStrongMaximal_def]
  exact le_iSup
    (fun k ↦ ⨍⁻ y in dyadicRect 𝒟 k (fun i ↦ (𝒟 i).index (k i) (x i)), ‖f y‖ₑ ∂volume) k

/-- The average of `‖f‖ₑ` over any dyadic rectangle `R` (`IsDyadicRect 𝒟 R`) containing `x` is
bounded by `dyadicStrongMaximal 𝒟 f x`. -/
theorem setLAverage_le_dyadicStrongMaximal {𝒟 : Fin d → DyadicGrid} (f : (Fin d → ℝ) → F)
    {R : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hR : IsDyadicRect 𝒟 R) (hx : x ∈ R) :
    ⨍⁻ y in R, ‖f y‖ₑ ∂volume ≤ dyadicStrongMaximal 𝒟 f x := by
  obtain ⟨k, m, rfl⟩ := hR; exact setLAverage_dyadicRect_le_dyadicStrongMaximal f hx

/-- Elimination rule for `dyadicStrongMaximal`. -/
theorem dyadicStrongMaximal_le {𝒟 : Fin d → DyadicGrid} {f : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    {a : ℝ≥0∞} (h : ∀ R, IsDyadicRect 𝒟 R → x ∈ R → ⨍⁻ y in R, ‖f y‖ₑ ∂volume ≤ a) :
    dyadicStrongMaximal 𝒟 f x ≤ a := by
  rw [dyadicStrongMaximal_def]
  exact iSup_le fun k ↦ h _ (dyadicRect_isDyadicRect 𝒟 k _) (mem_dyadicRect_index 𝒟 k x)

theorem lt_dyadicStrongMaximal_iff {𝒟 : Fin d → DyadicGrid} {f : (Fin d → ℝ) → F}
    {x : Fin d → ℝ} {t : ℝ≥0∞} :
    t < dyadicStrongMaximal 𝒟 f x ↔
      ∃ R, IsDyadicRect 𝒟 R ∧ x ∈ R ∧ t < ⨍⁻ y in R, ‖f y‖ₑ ∂volume := by
  refine ⟨fun h ↦ ?_,
    fun ⟨_, hR, hx, hlt⟩ ↦ hlt.trans_le (setLAverage_le_dyadicStrongMaximal f hR hx)⟩
  rw [dyadicStrongMaximal_def, lt_iSup_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨_, dyadicRect_isDyadicRect 𝒟 k _, mem_dyadicRect_index 𝒟 k x, hk⟩

/-- The average of `‖f‖ₑ` over any axis-parallel rectangle `R` containing `x` is bounded by
`strongMaximal f x`. -/
theorem setLAverage_le_strongMaximal (f : (Fin d → ℝ) → F) {R : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hR : IsAxisParallelRect d R) (hx : x ∈ R) :
    ⨍⁻ y in R, ‖f y‖ₑ ∂volume ≤ strongMaximal f x := by
  rw [strongMaximal_def]
  exact le_iSup₂_of_le R hR (le_iSup (fun _ : x ∈ R ↦ ⨍⁻ y in R, ‖f y‖ₑ ∂volume) hx)

/-- Elimination rule for `strongMaximal`. -/
theorem strongMaximal_le {f : (Fin d → ℝ) → F} {x : Fin d → ℝ} {a : ℝ≥0∞}
    (h : ∀ R, IsAxisParallelRect d R → x ∈ R → ⨍⁻ y in R, ‖f y‖ₑ ∂volume ≤ a) :
    strongMaximal f x ≤ a := by
  rw [strongMaximal_def]; exact iSup₂_le fun R hR ↦ iSup_le (h R hR)

theorem lt_strongMaximal_iff {f : (Fin d → ℝ) → F} {x : Fin d → ℝ} {t : ℝ≥0∞} :
    t < strongMaximal f x ↔
      ∃ R, IsAxisParallelRect d R ∧ x ∈ R ∧ t < ⨍⁻ y in R, ‖f y‖ₑ ∂volume := by
  simp only [strongMaximal_def, lt_iSup_iff, exists_prop]

/-- **Open-rectangle superlevel characterization.** `t < strongMaximal f x` holds if and only if
there exists an open coordinate box `∏ᵢ Ioo (a i) (b i)` strictly containing `x` in every
coordinate (`a i < x i < b i`) on which the average of `‖f‖ₑ` exceeds `t`. -/
theorem lt_strongMaximal_iff_open {f : (Fin d → ℝ) → F} {x : Fin d → ℝ} {t : ℝ≥0∞} :
    t < strongMaximal f x ↔
      ∃ a b : Fin d → ℝ, (∀ i, a i < x i ∧ x i < b i) ∧
        t < ⨍⁻ y in Set.univ.pi (fun i ↦ Ioo (a i) (b i)), ‖f y‖ₑ ∂volume := by
  constructor
  · intro ht
    have ht_top : t ≠ ∞ := ne_top_of_lt ht
    obtain ⟨R, hR, hxR, hlt⟩ := lt_strongMaximal_iff.mp ht
    obtain ⟨I, a, b, hab, rfl⟩ := isAxisParallelRect_iff_Ioo_Icc.mp hR
    have hvolR : volume (Set.univ.pi I) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
      rw [volume_pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦
        volume_eq_ofReal_of_Ioo_subset_subset_Icc (hab i).2.1 (hab i).2.2
    rw [setLAverage_eq, hvolR] at hlt
    have hmul : t * ∏ i : Fin d, ENNReal.ofReal (b i - a i) <
        ∫⁻ y in Set.univ.pi I, ‖f y‖ₑ ∂volume := ENNReal.mul_lt_of_lt_div hlt
    set V : ℝ → ℝ≥0∞ := fun δ ↦ ENNReal.ofReal (∏ i : Fin d, (b i - a i + 2 * δ))
    have hV0 : V 0 = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
      simp only [V, mul_zero, add_zero]
      exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (sub_pos.mpr (hab i).1).le
    have hVcont : Continuous V := ENNReal.continuous_ofReal.comp (by fun_prop)
    have htend : Tendsto (fun δ ↦ t * V δ) (𝓝 0) (𝓝 (t * V 0)) :=
      ENNReal.Tendsto.const_mul (hVcont.tendsto 0) (.inr ht_top)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (htend.eventually (isOpen_Iio.mem_nhds (hV0.symm ▸ hmul)))
    set δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    have hδ_lt : t * V δ < ∫⁻ y in Set.univ.pi I, ‖f y‖ₑ ∂volume :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hε)
    refine ⟨fun i ↦ a i - δ, fun i ↦ b i + δ, fun i ↦ ?_, ?_⟩
    · have hxi : x i ∈ Icc (a i) (b i) := (hab i).2.2 (hxR i trivial)
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · set U : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Ioo (a i - δ) (b i + δ)
      have hsub : Set.univ.pi I ⊆ U := Set.pi_mono fun i _ _ hy ↦ by
        have hy' := (hab i).2.2 hy
        exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
      have hvolU : volume U = V δ := by
        rw [Real.volume_pi_Ioo]
        simp only [V]
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by linarith [(hab i).1]]
        exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
      have hU_rect : IsAxisParallelRect d U :=
        isAxisParallelRect_pi_Ioo fun i ↦ by linarith [(hab i).1]
      rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (.inl hU_rect.volume_pos.ne')
        (.inl hU_rect.volume_ne_top), hvolU]
      exact hδ_lt.trans_le (lintegral_mono_set hsub)
  · rintro ⟨a, b, hx, hlt⟩
    exact hlt.trans_le (setLAverage_le_strongMaximal f
      (isAxisParallelRect_pi_Ioo fun i ↦ (hx i).1.trans (hx i).2) fun i _ ↦ hx i)

/-- The one-dimensional dyadic maximal function `dyadicMaximal1D G f` is Borel measurable for every
function `f` (with no measurability hypothesis on `f`). -/
@[fun_prop]
theorem measurable_dyadicMaximal1D (G : DyadicGrid) (f : ℝ → F) :
    Measurable (dyadicMaximal1D G f) := by
  refine Measurable.iSup fun k ↦ (measurable_of_countable
    fun m : ℤ ↦ ⨍⁻ y in G.interval k m, ‖f y‖ₑ ∂volume).comp ?_
  refine measurable_to_countable' fun m ↦ ?_
  rw [show G.index k ⁻¹' {m} = G.interval k m from Set.ext fun _ ↦ G.mem_interval_iff.symm]
  exact G.measurableSet_interval k m

/-- The dyadic strong maximal function `dyadicStrongMaximal 𝒟 f` is Borel measurable for every
function `f` (with no measurability hypothesis on `f`). -/
@[fun_prop]
theorem measurable_dyadicStrongMaximal (𝒟 : Fin d → DyadicGrid) (f : (Fin d → ℝ) → F) :
    Measurable (dyadicStrongMaximal 𝒟 f) := by
  refine Measurable.iSup fun k ↦ (measurable_of_countable
    fun m : Fin d → ℤ ↦ ⨍⁻ y in dyadicRect 𝒟 k m, ‖f y‖ₑ ∂volume).comp ?_
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : (fun x : Fin d → ℝ ↦ fun i ↦ (𝒟 i).index (k i) (x i)) ⁻¹' {m} =
      dyadicRect 𝒟 k m := by ext x; simp [funext_iff]
  rw [hpre]; exact measurableSet_dyadicRect 𝒟 k m

/-- The continuous strong maximal function `strongMaximal f` is lower semicontinuous on `ℝ^d` for
every function `f` (with no measurability hypothesis on `f`). -/
theorem lowerSemicontinuous_strongMaximal (f : (Fin d → ℝ) → F) :
    LowerSemicontinuous (strongMaximal f) := by
  intro x t ht
  obtain ⟨a, b, hx, hlt⟩ := lt_strongMaximal_iff_open.mp ht
  have hopen : IsOpen (Set.univ.pi fun i ↦ Ioo (a i) (b i)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  filter_upwards [hopen.mem_nhds (fun i _ ↦ hx i)] with z hz
  exact hlt.trans_le
    (setLAverage_le_strongMaximal f (isAxisParallelRect_pi_Ioo fun i ↦ (hx i).1.trans (hx i).2) hz)

/-- The continuous strong maximal function `strongMaximal f` is Borel measurable for every function
`f` (with no measurability hypothesis on `f`). -/
@[fun_prop]
theorem measurable_strongMaximal (f : (Fin d → ℝ) → F) :
    Measurable (strongMaximal f) :=
  (lowerSemicontinuous_strongMaximal f).measurable

/-- Pointwise monotonicity of `dyadicMaximal1D` from an almost-everywhere norm inequality. -/
theorem dyadicMaximal1D_mono_ae {G : DyadicGrid} {f : ℝ → F} {g : ℝ → F'}
    (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : ℝ) :
    dyadicMaximal1D G f x ≤ dyadicMaximal1D G g x :=
  dyadicMaximal1D_le fun _ _ hx ↦
    (setLAverage_mono_ae _ h).trans (setLAverage_le_dyadicMaximal1D g hx)

/-- Almost-everywhere norm congruence invariance for `dyadicMaximal1D`. -/
theorem dyadicMaximal1D_congr_ae {G : DyadicGrid} {f : ℝ → F} {g : ℝ → F'}
    (h : (fun y ↦ ‖f y‖ₑ) =ᵐ[volume] fun y ↦ ‖g y‖ₑ) :
    dyadicMaximal1D G f = dyadicMaximal1D G g :=
  funext fun x ↦ le_antisymm (dyadicMaximal1D_mono_ae (h.mono fun _ hy ↦ hy.le) x)
    (dyadicMaximal1D_mono_ae (h.mono fun _ hy ↦ hy.ge) x)

@[simp]
theorem dyadicMaximal1D_enorm (G : DyadicGrid) (f : ℝ → F) :
    dyadicMaximal1D G (fun y ↦ ‖f y‖ₑ) = dyadicMaximal1D G f :=
  dyadicMaximal1D_congr_ae (.of_forall fun _ ↦ by simp)

/-- `dyadicMaximal1D G f` is bounded pointwise by the `L^∞` essential supremum of `f`. -/
theorem dyadicMaximal1D_le_eLpNormEssSup (G : DyadicGrid) (f : ℝ → F) (x : ℝ) :
    dyadicMaximal1D G f x ≤ eLpNormEssSup f volume := by
  rw [eLpNormEssSup_eq_essSup_eNorm]; exact dyadicMaximal1D_le fun _ _ _ ↦ setLAverage_le_essSup _ _

/-- Pointwise `L^∞` non-expansiveness for `dyadicMaximal1D`. -/
theorem dyadicMaximal1D_le_of_forall_le {G : DyadicGrid} {f : ℝ → F} {b : ℝ≥0∞}
    (h : ∀ y, ‖f y‖ₑ ≤ b) (x : ℝ) : dyadicMaximal1D G f x ≤ b :=
  (dyadicMaximal1D_le_eLpNormEssSup G f x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall h))

/-- Pointwise monotonicity of `dyadicStrongMaximal` from an almost-everywhere norm inequality. -/
theorem dyadicStrongMaximal_mono_ae {𝒟 : Fin d → DyadicGrid} {f : (Fin d → ℝ) → F}
    {g : (Fin d → ℝ) → F'} (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : Fin d → ℝ) :
    dyadicStrongMaximal 𝒟 f x ≤ dyadicStrongMaximal 𝒟 g x :=
  dyadicStrongMaximal_le fun _ hR hx ↦
    (setLAverage_mono_ae _ h).trans (setLAverage_le_dyadicStrongMaximal g hR hx)

/-- Almost-everywhere norm congruence invariance for `dyadicStrongMaximal`. -/
theorem dyadicStrongMaximal_congr_ae {𝒟 : Fin d → DyadicGrid} {f : (Fin d → ℝ) → F}
    {g : (Fin d → ℝ) → F'} (h : (fun y ↦ ‖f y‖ₑ) =ᵐ[volume] fun y ↦ ‖g y‖ₑ) :
    dyadicStrongMaximal 𝒟 f = dyadicStrongMaximal 𝒟 g :=
  funext fun x ↦ le_antisymm (dyadicStrongMaximal_mono_ae (h.mono fun _ hy ↦ hy.le) x)
    (dyadicStrongMaximal_mono_ae (h.mono fun _ hy ↦ hy.ge) x)

@[simp]
theorem dyadicStrongMaximal_enorm (𝒟 : Fin d → DyadicGrid) (f : (Fin d → ℝ) → F) :
    dyadicStrongMaximal 𝒟 (fun y ↦ ‖f y‖ₑ) = dyadicStrongMaximal 𝒟 f :=
  dyadicStrongMaximal_congr_ae (.of_forall fun _ ↦ by simp)

/-- `dyadicStrongMaximal 𝒟 f` is bounded pointwise by the `L^∞` essential supremum of `f`. -/
theorem dyadicStrongMaximal_le_eLpNormEssSup (𝒟 : Fin d → DyadicGrid) (f : (Fin d → ℝ) → F)
    (x : Fin d → ℝ) : dyadicStrongMaximal 𝒟 f x ≤ eLpNormEssSup f volume := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact dyadicStrongMaximal_le fun _ _ _ ↦ setLAverage_le_essSup _ _

/-- Pointwise `L^∞` non-expansiveness for `dyadicStrongMaximal`. -/
theorem dyadicStrongMaximal_le_of_forall_le {𝒟 : Fin d → DyadicGrid} {f : (Fin d → ℝ) → F}
    {b : ℝ≥0∞} (h : ∀ y, ‖f y‖ₑ ≤ b) (x : Fin d → ℝ) : dyadicStrongMaximal 𝒟 f x ≤ b :=
  (dyadicStrongMaximal_le_eLpNormEssSup 𝒟 f x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall h))

/-- Pointwise monotonicity of `strongMaximal` from an almost-everywhere norm inequality. -/
theorem strongMaximal_mono_ae {f : (Fin d → ℝ) → F} {g : (Fin d → ℝ) → F'}
    (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : Fin d → ℝ) :
    strongMaximal f x ≤ strongMaximal g x :=
  strongMaximal_le fun _ hR hx ↦
    (setLAverage_mono_ae _ h).trans (setLAverage_le_strongMaximal g hR hx)

/-- Almost-everywhere norm congruence invariance for `strongMaximal`. -/
theorem strongMaximal_congr_ae {f : (Fin d → ℝ) → F} {g : (Fin d → ℝ) → F'}
    (h : (fun y ↦ ‖f y‖ₑ) =ᵐ[volume] fun y ↦ ‖g y‖ₑ) :
    strongMaximal f = strongMaximal g :=
  funext fun x ↦ le_antisymm (strongMaximal_mono_ae (h.mono fun _ hy ↦ hy.le) x)
    (strongMaximal_mono_ae (h.mono fun _ hy ↦ hy.ge) x)

@[simp]
theorem strongMaximal_enorm (f : (Fin d → ℝ) → F) :
    strongMaximal (fun y ↦ ‖f y‖ₑ) = strongMaximal f :=
  strongMaximal_congr_ae (.of_forall fun _ ↦ by simp)

/-- `strongMaximal f` is bounded pointwise by the `L^∞` essential supremum of `f`. -/
theorem strongMaximal_le_eLpNormEssSup (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    strongMaximal f x ≤ eLpNormEssSup f volume := by
  rw [eLpNormEssSup_eq_essSup_eNorm]; exact strongMaximal_le fun _ _ _ ↦ setLAverage_le_essSup _ _

/-- Pointwise `L^∞` non-expansiveness for `strongMaximal`. -/
theorem strongMaximal_le_of_forall_le {f : (Fin d → ℝ) → F} {b : ℝ≥0∞}
    (h : ∀ y, ‖f y‖ₑ ≤ b) (x : Fin d → ℝ) : strongMaximal f x ≤ b :=
  (strongMaximal_le_eLpNormEssSup f x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall h))

/-- Every dyadic strong maximal function is pointwise dominated by the continuous strong maximal
function. -/
theorem dyadicStrongMaximal_le_strongMaximal (𝒟 : Fin d → DyadicGrid) (f : (Fin d → ℝ) → F)
    (x : Fin d → ℝ) : dyadicStrongMaximal 𝒟 f x ≤ strongMaximal f x :=
  dyadicStrongMaximal_le fun _ hR hx ↦ setLAverage_le_strongMaximal f hR.isAxisParallelRect hx

/-- In dimension `d = 1`, `dyadicStrongMaximal 𝒟` coincides with `dyadicMaximal1D (𝒟 0)` under the
canonical coordinate identification `(Fin 1 → ℝ) ≃ ℝ`. -/
theorem dyadicStrongMaximal_fin_one_eq (𝒟 : Fin 1 → DyadicGrid) (f : (Fin 1 → ℝ) → F)
    (x : Fin 1 → ℝ) :
    dyadicStrongMaximal 𝒟 f x = dyadicMaximal1D (𝒟 0) (fun t ↦ f (fun _ ↦ t)) (x 0) := by
  rw [dyadicStrongMaximal_def, dyadicMaximal1D_def, ← (Equiv.funUnique (Fin 1) ℤ).symm.iSup_comp]
  refine iSup_congr fun k₀ ↦ ?_
  set e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e.symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  set R : Set (Fin 1 → ℝ) := dyadicRect 𝒟 ((Equiv.funUnique (Fin 1) ℤ).symm k₀)
    (fun i ↦ (𝒟 i).index (((Equiv.funUnique (Fin 1) ℤ).symm k₀) i) (x i))
  set I : Set ℝ := (𝒟 0).interval k₀ ((𝒟 0).index k₀ (x 0))
  have hpre : e.symm ⁻¹' R = I := by ext t; simp [R, I, e, dyadicRect_def, Equiv.funUnique]
  have hvol : volume R = volume I := by
    rw [← hpre, ← he.map_eq, Measure.map_apply e.symm.measurable (measurableSet_dyadicRect _ _ _)]
  have hint : ∫⁻ y in R, ‖f y‖ₑ ∂volume = ∫⁻ t in I, ‖f (fun _ ↦ t)‖ₑ ∂volume := by
    rw [← hpre]
    exact (he.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding (fun y ↦ ‖f y‖ₑ) R).symm
  rw [setLAverage_eq, setLAverage_eq, hint, hvol]

/-- **Pointwise three-lattice domination of the strong maximal operator.** For every `d : ℕ`, every
`f : (Fin d → ℝ) → F`, and every `x : Fin d → ℝ`, `strongMaximal f x` is bounded by `6 ^ d` times
the sum of `dyadicStrongMaximal` over the `3 ^ d` shifted dyadic grids `ω : Fin d → Fin 3`. -/
theorem strongMaximal_le_six_pow_mul_sum_shifted (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    strongMaximal f x ≤
      (6 : ℝ≥0∞) ^ d *
        ∑ ω : Fin d → Fin 3, dyadicStrongMaximal (fun i ↦ DyadicGrid.shifted (ω i)) f x := by
  refine strongMaximal_le fun R hR hxR ↦ ?_
  obtain ⟨ω, k, m, hsub, hvol⟩ := exists_shifted_dyadicRect_superset hR
  set Q : Set (Fin d → ℝ) := dyadicRect (fun i ↦ DyadicGrid.shifted (ω i)) k m
  calc ⨍⁻ y in R, ‖f y‖ₑ ∂volume
      ≤ volume Q / volume R * ⨍⁻ y in Q, ‖f y‖ₑ ∂volume :=
        setLAverage_le_div_mul_setLAverage_of_subset hsub (volume_dyadicRect_ne_top _ k m)
    _ ≤ (6 : ℝ≥0∞) ^ d * dyadicStrongMaximal (fun i ↦ DyadicGrid.shifted (ω i)) f x :=
        mul_le_mul' (ENNReal.div_le_of_le_mul hvol)
          (setLAverage_dyadicRect_le_dyadicStrongMaximal f (hsub hxR))
    _ ≤ (6 : ℝ≥0∞) ^ d *
          ∑ ω' : Fin d → Fin 3, dyadicStrongMaximal (fun i ↦ DyadicGrid.shifted (ω' i)) f x := by
        gcongr
        exact Finset.single_le_sum
          (f := fun ω' : Fin d → Fin 3 ↦
            dyadicStrongMaximal (fun i ↦ DyadicGrid.shifted (ω' i)) f x)
          (fun _ _ ↦ zero_le) (Finset.mem_univ ω)

end MaximalOperators

section Subadditive

variable {d : ℕ} {H : Type*} [TopologicalSpace H] [ESeminormedAddMonoid H]

private lemma setLAverage_enorm_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → H} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (s : Set α) :
    ⨍⁻ y in s, ‖(f + g) y‖ₑ ∂μ ≤ ⨍⁻ y in s, ‖f y‖ₑ ∂μ + ⨍⁻ y in s, ‖g y‖ₑ ∂μ := by
  calc ⨍⁻ y in s, ‖(f + g) y‖ₑ ∂μ
      ≤ ⨍⁻ y in s, (‖f y‖ₑ + ‖g y‖ₑ) ∂μ :=
        setLAverage_mono_ae _ (.of_forall fun y ↦ eNorm_add_le (f y) (g y))
    _ = ⨍⁻ y in s, ‖f y‖ₑ ∂μ + ⨍⁻ y in s, ‖g y‖ₑ ∂μ := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' hf.restrict,
          ENNReal.add_div]

@[simp] theorem dyadicMaximal1D_zero (G : DyadicGrid) (x : ℝ) :
    dyadicMaximal1D G (0 : ℝ → H) x = 0 := by simp [dyadicMaximal1D_def]

/-- Pointwise subadditivity of `dyadicMaximal1D`. Only the extended norm of the first summand need
be almost everywhere measurable. -/
theorem dyadicMaximal1D_add_le {G : DyadicGrid} {f g : ℝ → H}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (x : ℝ) :
    dyadicMaximal1D G (f + g) x ≤ dyadicMaximal1D G f x + dyadicMaximal1D G g x :=
  dyadicMaximal1D_le fun k m hx ↦ (setLAverage_enorm_add_le hf (G.interval k m)).trans
    (add_le_add (setLAverage_le_dyadicMaximal1D f hx) (setLAverage_le_dyadicMaximal1D g hx))

@[simp] theorem dyadicStrongMaximal_zero (𝒟 : Fin d → DyadicGrid) (x : Fin d → ℝ) :
    dyadicStrongMaximal 𝒟 (0 : (Fin d → ℝ) → H) x = 0 := by simp [dyadicStrongMaximal_def]

/-- Pointwise subadditivity of `dyadicStrongMaximal`. Only the extended norm of the first summand
need be almost everywhere measurable. -/
theorem dyadicStrongMaximal_add_le {𝒟 : Fin d → DyadicGrid} {f g : (Fin d → ℝ) → H}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (x : Fin d → ℝ) :
    dyadicStrongMaximal 𝒟 (f + g) x ≤ dyadicStrongMaximal 𝒟 f x + dyadicStrongMaximal 𝒟 g x :=
  dyadicStrongMaximal_le fun R hR hx ↦ (setLAverage_enorm_add_le hf R).trans
    (add_le_add (setLAverage_le_dyadicStrongMaximal f hR hx)
      (setLAverage_le_dyadicStrongMaximal g hR hx))

@[simp] theorem strongMaximal_zero (x : Fin d → ℝ) :
    strongMaximal (0 : (Fin d → ℝ) → H) x = 0 := by simp [strongMaximal_def]

/-- Pointwise subadditivity of `strongMaximal`. Only the extended norm of the first summand need be
almost everywhere measurable. -/
theorem strongMaximal_add_le {f g : (Fin d → ℝ) → H}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (x : Fin d → ℝ) :
    strongMaximal (f + g) x ≤ strongMaximal f x + strongMaximal g x :=
  strongMaximal_le fun R hR hx ↦ (setLAverage_enorm_add_le hf R).trans
    (add_le_add (setLAverage_le_strongMaximal f hR hx) (setLAverage_le_strongMaximal g hR hx))

end Subadditive

/-! ### 4. Boundary Benchmark on the Unit Open Box -/

/-- At the corner `0 ∈ ℝ^d` of the open unit box `(0, 1)^d`, the continuous strong maximal
function of the indicator `1_{(0, 1)^d}` equals `1`. -/
theorem strongMaximal_indicator_unitBox_zero {d : ℕ} :
    strongMaximal ((Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1).indicator
      (1 : (Fin d → ℝ) → ℝ)) 0 = 1 := by
  set U : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1
  set R : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Ico (0 : ℝ) 1
  set f : (Fin d → ℝ) → ℝ := U.indicator 1
  refine le_antisymm (strongMaximal_le_of_forall_le (fun y ↦ ?_) 0) ?_
  · by_cases hy : y ∈ U <;> simp [f, hy]
  · have hR : IsAxisParallelRect d R := isAxisParallelRect_pi_Ico fun _ ↦ zero_lt_one
    have h0R : (0 : Fin d → ℝ) ∈ R := fun _ _ ↦ ⟨le_rfl, zero_lt_one⟩
    have hUmeas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hvolU : volume U = 1 := by simp [U, Real.volume_pi_Ioo]
    have hvolR : volume R = 1 := by simp [R, Real.volume_pi_Ico]
    have hae : U =ᵐ[volume] R :=
      ae_eq_of_subset_of_measure_ge (Set.pi_mono fun _ _ ↦ Ioo_subset_Ico_self)
        (by rw [hvolU, hvolR]) hUmeas.nullMeasurableSet hR.volume_ne_top
    have havg : ⨍⁻ y in R, ‖f y‖ₑ ∂volume = 1 := by
      rw [← setLAverage_congr hae, setLAverage_congr_fun hUmeas
        (g := fun _ ↦ (1 : ℝ≥0∞)) (fun y hy ↦ by simp [f, Set.indicator_of_mem hy])]
      exact setLAverage_one (by rw [hvolU]; exact one_ne_zero)
        (by rw [hvolU]; exact ENNReal.one_ne_top)
    exact havg.ge.trans (setLAverage_le_strongMaximal f hR h0R)

end MeasureTheory
