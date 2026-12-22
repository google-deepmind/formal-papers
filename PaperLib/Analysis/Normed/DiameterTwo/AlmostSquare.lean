module

public import PaperLib.Analysis.Normed.DiameterTwo.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.Normed.DiameterTwo.Bourgain
import PaperLib.Analysis.LocallyConvex.ConeSeparation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Reflexive

/-!
# Almost Square Properties in Real Seminormed and Normed Spaces

This module formalizes the hierarchy of almost square properties for real seminormed and normed
vector spaces introduced by Abrahamsen, Langemets, and Lima (2016) and Kubiak (2014): local almost
squareness (`IsLASQ`), weak almost squareness (`IsWASQ`), and almost squareness (`IsASQ`), together
with their diameter-two consequences, finite-dimensional obstructions, linear-isometric invariance,
and canonical sequence-space witnesses.

## Main definitions

* `PaperLib.NormedSpace.IsLASQ`, `PaperLib.NormedSpace.IsWASQ`, `PaperLib.NormedSpace.IsASQ`:
  local, weak, and strong almost squareness on real seminormed spaces.

## Main results

* `_def`/`_iff` APIs, `PaperLib.NormedSpace.isLASQ_iff_lt`,
  `PaperLib.NormedSpace.isLASQ_iff_norm_eq_one`, `PaperLib.NormedSpace.isWASQ_iff_sphere`, and
  `PaperLib.NormedSpace.isASQ_iff_lt`: definitional and equivalent characterizations of almost
  squareness.
* `PaperLib.NormedSpace.IsASQ.isLASQ`, `PaperLib.NormedSpace.IsWASQ.isLASQ`: implications to
  `PaperLib.NormedSpace.IsLASQ`.
* `PaperLib.NormedSpace.IsLASQ.hasLD2P`, `PaperLib.NormedSpace.IsASQ.hasSD2P`,
  `PaperLib.NormedSpace.IsASQ.hasD2P`, `PaperLib.NormedSpace.IsWASQ.hasD2P`: diameter-two
  implications (`LD2P`, `SD2P`, and `D2P`).
* `PaperLib.NormedSpace.not_finiteDimensional_of_isLASQ`: no nontrivial finite-dimensional real
  normed space is locally almost square.
* `PaperLib.LinearIsometryEquiv.isLASQ_iff`, `PaperLib.LinearIsometryEquiv.isWASQ_iff`,
  `PaperLib.LinearIsometryEquiv.isASQ_iff`: invariance under real linear isometric equivalences.
* `PaperLib.ZeroAtInftyContinuousMap.isASQ_nat`, `PaperLib.ZeroAtInftyContinuousMap.isWASQ_nat`,
  `PaperLib.ZeroAtInftyContinuousMap.isLASQ_nat`, `PaperLib.NormedSpace.not_isLASQ_real`,
  `PaperLib.NormedSpace.not_isWASQ_real`, `PaperLib.NormedSpace.not_isASQ_real`,
  `PaperLib.NormedSpace.isASQ_of_subsingleton`, `PaperLib.NormedSpace.isWASQ_of_subsingleton`,
  `PaperLib.NormedSpace.isLASQ_of_subsingleton`, `PaperLib.NormedSpace.isLASQ_punit`,
  `PaperLib.NormedSpace.isWASQ_punit`, `PaperLib.NormedSpace.isASQ_punit`: positive, negative, and
  subsingleton witnesses on `C₀(ℕ, ℝ)`, `ℝ`, and `PUnit`.

## References

* T. A. Abrahamsen, V. Lima, and O. Nygaard, *Remarks on diameter 2 properties*,
  J. Convex Anal. **20** (2013), no. 2, 439–452, DOI `10.68381/jca20026`.
* V. M. Kadets, R. V. Shvidkoy, G. G. Sirotkin, and D. Werner, *Banach spaces with the Daugavet
  property*, Trans. Amer. Math. Soc. **352** (2000), no. 2, 855–873,
  DOI `10.1090/s0002-9947-99-02377-6`.
* R. Shvydkoy, *Geometric aspects of the Daugavet property*,
  J. Funct. Anal. **176** (2000), no. 2, 198–212, DOI `10.1006/jfan.2000.3626`.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI `10.1007/978-1-4612-0603-3`.
* T. Hytönen, J. van Neerven, M. Veraar, and L. W. Weis, *Analysis in Banach Spaces*,
  Springer, 2016, DOI `10.1007/978-3-319-48520-1`.
* Stefano Ciaci, *Locally almost square Banach lattices*, arXiv:2210.13306 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology ZeroAtInfty

namespace PaperLib.NormedSpace

/-! ### Definitions and characterizations of almost squareness -/

section Definitions

/-- A real seminormed space or seminormed group `E` is **locally almost square** (`LASQ`) if for
every unit vector `y` and every `ε > 0`, there exists a unit vector `x` such that `‖y + x‖ ≤ 1 + ε`
and `‖y - x‖ ≤ 1 + ε`. -/
def IsLASQ (E : Type*) [SeminormedAddCommGroup E] : Prop :=
  ∀ y ∈ Metric.sphere (0 : E) 1, ∀ ε : ℝ, 0 < ε →
    ∃ x ∈ Metric.sphere (0 : E) 1, ‖y + x‖ ≤ 1 + ε ∧ ‖y - x‖ ≤ 1 + ε

/-- A real seminormed space `E` is **weakly almost square** (`WASQ`) if for every unit vector `y`
there exists a sequence `x : ℕ → E` converging weakly to `0` such that `‖x n‖ → 1`,
`‖y + x n‖ → 1`, and `‖y - x n‖ → 1`. -/
def IsWASQ (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ y ∈ Metric.sphere (0 : E) 1, ∃ x : ℕ → E,
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ‖y + x n‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ‖y - x n‖) atTop (𝓝 1)

/-- A real seminormed space or seminormed group `E` is **almost square** (`ASQ`) if for every
nonempty finite tuple of unit vectors `y : Fin n → E` and every `ε > 0`, there exists a unit
vector `x` such that `‖y i + x‖ ≤ 1 + ε` and `‖y i - x‖ ≤ 1 + ε` for every index `i`. -/
def IsASQ (E : Type*) [SeminormedAddCommGroup E] : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (y : Fin n → E) (_ : ∀ i, y i ∈ Metric.sphere (0 : E) 1)
    (ε : ℝ) (_ : 0 < ε), ∃ x ∈ Metric.sphere (0 : E) 1,
      ∀ i, ‖y i + x‖ ≤ 1 + ε ∧ ‖y i - x‖ ≤ 1 + ε

end Definitions

section DefinitionAPI

section SeminormedGroupAPI

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Definitional equality for `PaperLib.NormedSpace.IsLASQ`. -/
theorem isLASQ_def :
    IsLASQ E =
      (∀ y ∈ Metric.sphere (0 : E) 1, ∀ ε : ℝ, 0 < ε →
        ∃ x ∈ Metric.sphere (0 : E) 1, ‖y + x‖ ≤ 1 + ε ∧ ‖y - x‖ ≤ 1 + ε) := by
  rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.IsLASQ`. -/
@[grind =]
theorem isLASQ_iff :
    IsLASQ E ↔
      ∀ y ∈ Metric.sphere (0 : E) 1, ∀ ε : ℝ, 0 < ε →
        ∃ x ∈ Metric.sphere (0 : E) 1, ‖y + x‖ ≤ 1 + ε ∧ ‖y - x‖ ≤ 1 + ε := by
  rfl

/-- Strict-inequality characterization of `PaperLib.NormedSpace.IsLASQ`. -/
theorem isLASQ_iff_lt :
    IsLASQ E ↔
      ∀ y ∈ Metric.sphere (0 : E) 1, ∀ ε : ℝ, 0 < ε →
        ∃ x ∈ Metric.sphere (0 : E) 1, ‖y + x‖ < 1 + ε ∧ ‖y - x‖ < 1 + ε := by
  rw [isLASQ_iff]
  refine ⟨fun h y hy ε hε ↦ ?_, fun h y hy ε hε ↦ ?_⟩
  · obtain ⟨x, hx, hadd, hsub⟩ := h y hy (ε / 2) (half_pos hε)
    exact ⟨x, hx, by linarith, by linarith⟩
  · obtain ⟨x, hx, hadd, hsub⟩ := h y hy ε hε
    exact ⟨x, hx, hadd.le, hsub.le⟩

/-- Norm-equality phrasing of `PaperLib.NormedSpace.IsLASQ`. -/
theorem isLASQ_iff_norm_eq_one :
    IsLASQ E ↔
      ∀ y : E, ‖y‖ = 1 → ∀ ε : ℝ, 0 < ε →
        ∃ x : E, ‖x‖ = 1 ∧ ‖y + x‖ ≤ 1 + ε ∧ ‖y - x‖ ≤ 1 + ε := by
  simp only [isLASQ_iff, Metric.mem_sphere, dist_zero_right]

/-- Definitional equality for `PaperLib.NormedSpace.IsASQ`. -/
theorem isASQ_def :
    IsASQ E =
      (∀ (n : ℕ) (_ : 0 < n) (y : Fin n → E) (_ : ∀ i, y i ∈ Metric.sphere (0 : E) 1)
        (ε : ℝ) (_ : 0 < ε), ∃ x ∈ Metric.sphere (0 : E) 1,
          ∀ i, ‖y i + x‖ ≤ 1 + ε ∧ ‖y i - x‖ ≤ 1 + ε) := by
  rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.IsASQ`. -/
@[grind =]
theorem isASQ_iff :
    IsASQ E ↔
      ∀ (n : ℕ) (_ : 0 < n) (y : Fin n → E) (_ : ∀ i, y i ∈ Metric.sphere (0 : E) 1)
        (ε : ℝ) (_ : 0 < ε), ∃ x ∈ Metric.sphere (0 : E) 1,
          ∀ i, ‖y i + x‖ ≤ 1 + ε ∧ ‖y i - x‖ ≤ 1 + ε := by
  rfl

/-- Strict-inequality characterization of `PaperLib.NormedSpace.IsASQ`. -/
theorem isASQ_iff_lt :
    IsASQ E ↔
      ∀ (n : ℕ) (_ : 0 < n) (y : Fin n → E) (_ : ∀ i, y i ∈ Metric.sphere (0 : E) 1)
        (ε : ℝ) (_ : 0 < ε), ∃ x ∈ Metric.sphere (0 : E) 1,
          ∀ i, ‖y i + x‖ < 1 + ε ∧ ‖y i - x‖ < 1 + ε := by
  rw [isASQ_iff]
  refine ⟨fun h n hn y hy ε hε ↦ ?_, fun h n hn y hy ε hε ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := h n hn y hy (ε / 2) (half_pos hε)
    exact ⟨x, hx, fun i ↦ ⟨by linarith [(hxy i).1], by linarith [(hxy i).2]⟩⟩
  · obtain ⟨x, hx, hxy⟩ := h n hn y hy ε hε
    exact ⟨x, hx, fun i ↦ ⟨(hxy i).1.le, (hxy i).2.le⟩⟩

end SeminormedGroupAPI

section WASQAPI

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Definitional equality for `PaperLib.NormedSpace.IsWASQ`. -/
theorem isWASQ_def :
    IsWASQ E =
      (∀ y ∈ Metric.sphere (0 : E) 1, ∃ x : ℕ → E,
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ ‖y + x n‖) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ ‖y - x n‖) atTop (𝓝 1)) := by
  rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.IsWASQ`. -/
@[grind =]
theorem isWASQ_iff :
    IsWASQ E ↔
      ∀ y ∈ Metric.sphere (0 : E) 1, ∃ x : ℕ → E,
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ ‖y + x n‖) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ ‖y - x n‖) atTop (𝓝 1) := by
  rfl

private lemma norm_sub_inv_smul_sub_norm_le (z w : E) (hw : 0 < ‖w‖) :
    ‖‖z + ‖w‖⁻¹ • w‖ - ‖z + w‖‖ ≤ |1 - ‖w‖| := by
  calc
    ‖‖z + ‖w‖⁻¹ • w‖ - ‖z + w‖‖
        ≤ ‖(z + ‖w‖⁻¹ • w) - (z + w)‖ := by
          simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (z + ‖w‖⁻¹ • w) (z + w)
    _ = ‖(‖w‖⁻¹ - 1) • w‖ := by congr 1; rw [sub_smul, one_smul]; abel
    _ = |‖w‖⁻¹ - 1| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = |‖w‖⁻¹ - 1| * |‖w‖| := by rw [abs_of_pos hw]
    _ = |(‖w‖⁻¹ - 1) * ‖w‖| := (abs_mul _ _).symm
    _ = |1 - ‖w‖| := by rw [sub_mul, inv_mul_cancel₀ hw.ne', one_mul]

/-- Unit-sphere sequence characterization of `PaperLib.NormedSpace.IsWASQ`: every witness sequence
may be normalized to lie on `Metric.sphere (0 : E) 1` for all indices. -/
theorem isWASQ_iff_sphere :
    IsWASQ E ↔
      ∀ y ∈ Metric.sphere (0 : E) 1, ∃ x : ℕ → E,
        (∀ n, x n ∈ Metric.sphere (0 : E) 1) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ ‖y + x n‖) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ ‖y - x n‖) atTop (𝓝 1) := by
  rw [isWASQ_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hweak, hnorm, hadd, hsub⟩ := h y hy
    have hev_pos : ∀ᶠ n in atTop, 0 < ‖x n‖ :=
      ((tendsto_order.mp hnorm).1 (1 / 2) (by norm_num)).mono fun _ hn ↦ by linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_pos
    let x' : ℕ → E := fun n ↦ ‖x (n + N)‖⁻¹ • x (n + N)
    have hx'_sphere : ∀ n, x' n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
      have hpos : 0 < ‖x (n + N)‖ := hN (n + N) (Nat.le_add_left N n)
      rw [Metric.mem_sphere, dist_zero_right]
      simp [x', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hshift : Tendsto (fun n : ℕ ↦ n + N) atTop atTop := tendsto_add_atTop_nat N
    have hnorm_shift : Tendsto (fun n ↦ ‖x (n + N)‖) atTop (𝓝 1) := hnorm.comp hshift
    have hinv_shift : Tendsto (fun n ↦ ‖x (n + N)‖⁻¹) atTop (𝓝 1) := by
      simpa using hnorm_shift.inv₀ one_ne_zero
    have hweak' : Tendsto (fun n ↦ toWeakSpace ℝ E (x' n)) atTop (𝓝 0) := by
      simpa [x', map_smul, one_smul] using hinv_shift.smul (hweak.comp hshift)
    have hdiff_zero : Tendsto (fun n ↦ |1 - ‖x (n + N)‖|) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_abs.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub hnorm_shift) :
        Tendsto (fun n ↦ |1 - ‖x (n + N)‖|) atTop (𝓝 |1 - (1 : ℝ)|))
    have hdiff_add : Tendsto (fun n ↦ ‖y + x' n‖ - ‖y + x (n + N)‖) atTop (𝓝 0) :=
      squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦
        norm_sub_inv_smul_sub_norm_le y (x (n + N)) (hN (n + N) (Nat.le_add_left N n))) hdiff_zero
    have hdiff_sub : Tendsto (fun n ↦ ‖y - x' n‖ - ‖y - x (n + N)‖) atTop (𝓝 0) :=
      squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ by
        have hpos : 0 < ‖-x (n + N)‖ := by
          rw [norm_neg]; exact hN (n + N) (Nat.le_add_left N n)
        simpa [x', sub_eq_add_neg, smul_neg, norm_neg] using
          norm_sub_inv_smul_sub_norm_le y (-x (n + N)) hpos) hdiff_zero
    exact ⟨x', hx'_sphere, hweak', by simpa using hdiff_add.add (hadd.comp hshift),
      by simpa using hdiff_sub.add (hsub.comp hshift)⟩
  · intro h y hy
    obtain ⟨x, hx_sphere, hweak, hadd, hsub⟩ := h y hy
    have hnorm : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 1) := by
      have hcon : (fun n ↦ ‖x n‖) = fun _ ↦ (1 : ℝ) := by
        funext n; simpa [Metric.mem_sphere, dist_zero_right] using hx_sphere n
      rw [hcon]; exact tendsto_const_nhds
    exact ⟨x, hweak, hnorm, hadd, hsub⟩

end WASQAPI

end DefinitionAPI

/-! ### Implications to local, strong, and global diameter-two properties -/

section Implications

/-- Every almost square space is locally almost square (`ASQ → LASQ`). -/
theorem IsASQ.isLASQ {E : Type*} [SeminormedAddCommGroup E] (h : IsASQ E) : IsLASQ E := by
  rw [isLASQ_iff]
  intro y hy ε hε
  obtain ⟨x, hx, hxy⟩ := (isASQ_iff.mp h) 1 one_pos (fun _ ↦ y) (fun _ ↦ hy) ε hε
  exact ⟨x, hx, hxy 0⟩

section Local

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every weakly almost square space is locally almost square (`WASQ → LASQ`). -/
theorem IsWASQ.isLASQ (h : IsWASQ E) : IsLASQ E := by
  rw [isLASQ_iff]
  intro y hy ε hε
  obtain ⟨x, hx_sphere, _, hadd, hsub⟩ := isWASQ_iff_sphere.mp h y hy
  have hadd_ev : ∀ᶠ n in atTop, ‖y + x n‖ < 1 + ε :=
    (tendsto_order.mp hadd).2 (1 + ε) (by linarith)
  have hsub_ev : ∀ᶠ n in atTop, ‖y - x n‖ < 1 + ε :=
    (tendsto_order.mp hsub).2 (1 + ε) (by linarith)
  obtain ⟨n, hn_add, hn_sub⟩ := (hadd_ev.and hsub_ev).exists
  exact ⟨x n, hx_sphere n, hn_add.le, hn_sub.le⟩

private lemma slice_mem_of_scaled {xStar : StrongDual ℝ E} {α δ : ℝ} (hδ : 0 < δ)
    (hδα : 4 * δ ≤ α) {z : E} (hz_norm : ‖z‖ ≤ 1 + δ) (hz_val : 1 - 3 * δ < xStar z) :
    (1 + δ)⁻¹ • z ∈ slice xStar α := by
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hquot_lt : 4 * δ / (1 + δ) < α :=
    (div_lt_self (by positivity) (by linarith)).trans_le hδα
  have hnorm : ‖(1 + δ)⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1δ_pos.le)]
    calc
      (1 + δ)⁻¹ * ‖z‖ ≤ (1 + δ)⁻¹ * (1 + δ) :=
        mul_le_mul_of_nonneg_left hz_norm (inv_nonneg.mpr h1δ_pos.le)
      _ = 1 := inv_mul_cancel₀ h1δ_pos.ne'
  have hxStar : 1 - α < xStar ((1 + δ)⁻¹ • z) := by
    rw [map_smul, smul_eq_mul, inv_mul_eq_div]
    have hdiv : (1 - 3 * δ) / (1 + δ) < xStar z / (1 + δ) := div_lt_div_of_pos_right hz_val h1δ_pos
    have hid : (1 - 3 * δ) / (1 + δ) = 1 - 4 * δ / (1 + δ) := by field_simp [h1δ_pos.ne']; ring
    linarith
  exact mem_slice_iff.mpr ⟨hnorm, hxStar⟩

private lemma slice_pair_of_almostSquare_step {xStar : StrongDual ℝ E}
    (hxStar : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {α δ : ℝ} (hδ : 0 < δ)
    (hδα : 4 * δ ≤ α) {y x : E} (hy : y ∈ slice xStar δ) (hadd : ‖y + x‖ ≤ 1 + δ)
    (hsub : ‖y - x‖ ≤ 1 + δ) :
    (1 + δ)⁻¹ • (y + x) ∈ slice xStar α ∧ (1 + δ)⁻¹ • (y - x) ∈ slice xStar α ∧
      (1 + δ)⁻¹ • (y + x) - (1 + δ)⁻¹ • (y - x) = (2 / (1 + δ)) • x := by
  have hxStar_norm : ‖xStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hxStar
  have hxStar_y : 1 - δ < xStar y := (mem_slice_iff.mp hy).2
  have hxStar_add : xStar y + xStar x ≤ 1 + δ :=
    calc
      xStar y + xStar x = xStar (y + x) := (map_add xStar y x).symm
      _ ≤ ‖xStar (y + x)‖ := Real.le_norm_self _
      _ ≤ ‖xStar‖ * ‖y + x‖ := xStar.le_opNorm (y + x)
      _ = ‖y + x‖ := by rw [hxStar_norm, one_mul]
      _ ≤ 1 + δ := hadd
  have hxStar_sub : xStar y - xStar x ≤ 1 + δ :=
    calc
      xStar y - xStar x = xStar (y - x) := (map_sub xStar y x).symm
      _ ≤ ‖xStar (y - x)‖ := Real.le_norm_self _
      _ ≤ ‖xStar‖ * ‖y - x‖ := xStar.le_opNorm (y - x)
      _ = ‖y - x‖ := by rw [hxStar_norm, one_mul]
      _ ≤ 1 + δ := hsub
  refine ⟨slice_mem_of_scaled hδ hδα hadd (by rw [map_add]; linarith),
    slice_mem_of_scaled hδ hδα hsub (by rw [map_sub]; linarith), ?_⟩
  rw [← smul_sub, show (y + x) - (y - x) = (2 : ℝ) • x by rw [two_smul]; abel, smul_smul,
    div_eq_inv_mul, mul_comm (1 + δ)⁻¹ 2]

private lemma two_sub_lt_two_div_one_add {δ ε : ℝ} (hδ : 0 < δ) (hδε : 2 * δ ≤ ε) :
    2 - ε < 2 / (1 + δ) := by
  have h1δ : 0 < 1 + δ := by linarith
  have hquot : 2 * δ / (1 + δ) < ε := (div_lt_self (by positivity) (by linarith)).trans_le hδε
  have hid : 2 / (1 + δ) = 2 - 2 * δ / (1 + δ) := by
    field_simp [h1δ.ne']
    ring
  linarith

/-- Every locally almost square real seminormed space has the local diameter two property
(`LASQ → LD2P`). -/
theorem IsLASQ.hasLD2P (h : IsLASQ E) : HasLD2P E := by
  rw [hasLD2P_iff_forall_lt]
  intro xStar hxStar α hα ε hε
  let δ : ℝ := min (α / 4) (ε / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδα : 4 * δ ≤ α := by linarith [min_le_left (α / 4) (ε / 2)]
  have hδε : 2 * δ ≤ ε := by linarith [min_le_right (α / 4) (ε / 2)]
  obtain ⟨y, hy_slice, hy_norm⟩ := exists_mem_slice_norm_eq_one hxStar hδ
  have hy_sphere : y ∈ Metric.sphere (0 : E) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hy_norm
  obtain ⟨x, hx_sphere, hadd, hsub⟩ := (isLASQ_iff.mp h) y hy_sphere δ hδ
  obtain ⟨hu, hv, hdiff⟩ :=
    slice_pair_of_almostSquare_step hxStar hδ hδα hy_slice hadd hsub
  refine ⟨(1 + δ)⁻¹ • (y + x), hu, (1 + δ)⁻¹ • (y - x), hv, ?_⟩
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx_sphere
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hx_norm, mul_one]
  exact two_sub_lt_two_div_one_add hδ hδε

/-- Every almost square real seminormed space has the strong diameter two property
(`ASQ → SD2P`). -/
theorem IsASQ.hasSD2P (h : IsASQ E) : HasSD2P E := by
  rw [hasSD2P_iff_forall_lt]
  intro n hn w _ hw₁ f hf α hα ε hε
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    let ⟨i⟩ := Fin.pos_iff_nonempty.mp hn; ⟨i, Finset.mem_univ i⟩
  let α₀ : ℝ := Finset.univ.inf' hne α
  have hα₀ : 0 < α₀ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hα i
  let δ : ℝ := min (α₀ / 4) (ε / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδα : ∀ i : Fin n, 4 * δ ≤ α i := fun i ↦ by
    have hle : α₀ ≤ α i := Finset.inf'_le α (Finset.mem_univ i)
    linarith [min_le_left (α₀ / 4) (ε / 2)]
  have hδε : 2 * δ ≤ ε := by linarith [min_le_right (α₀ / 4) (ε / 2)]
  have hy_exists : ∀ i : Fin n, ∃ y, y ∈ slice (f i) δ ∧ ‖y‖ = 1 :=
    fun i ↦ exists_mem_slice_norm_eq_one (hf i) hδ
  choose y hy_slice hy_norm using hy_exists
  have hy_sphere : ∀ i, y i ∈ Metric.sphere (0 : E) 1 := fun i ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hy_norm i
  obtain ⟨x, hx_sphere, hxy⟩ := (isASQ_iff.mp h) n hn y hy_sphere δ hδ
  let u : Fin n → E := fun i ↦ (1 + δ)⁻¹ • (y i + x)
  let v : Fin n → E := fun i ↦ (1 + δ)⁻¹ • (y i - x)
  have hstep : ∀ i : Fin n,
      u i ∈ slice (f i) (α i) ∧ v i ∈ slice (f i) (α i) ∧ u i - v i = (2 / (1 + δ)) • x :=
    fun i ↦ slice_pair_of_almostSquare_step (hf i) hδ (hδα i) (hy_slice i) (hxy i).1 (hxy i).2
  refine ⟨∑ i, w i • u i, ⟨u, fun i ↦ (hstep i).1, rfl⟩,
    ∑ i, w i • v i, ⟨v, fun i ↦ (hstep i).2.1, rfl⟩, ?_⟩
  have hdiff : ∑ i, w i • u i - ∑ i, w i • v i = (2 / (1 + δ)) • x := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n, w i • u i - w i • v i = w i • ((2 / (1 + δ)) • x) := fun i ↦ by
      rw [← smul_sub, (hstep i).2.2]
    simp_rw [hterm, ← Finset.sum_smul, hw₁, one_smul]
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx_sphere
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hx_norm, mul_one]
  exact two_sub_lt_two_div_one_add hδ hδε

end Local

/-- Every nontrivial almost square real normed space has the diameter two property
(`ASQ → D2P`). -/
theorem IsASQ.hasD2P {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (h : IsASQ E) : HasD2P E :=
  h.hasSD2P.hasD2P

end Implications

/-! ### Finite-dimensional obstruction and `WASQ → D2P` -/

section FiniteDimAndWASQ

/-- No nontrivial finite-dimensional real normed space can be locally almost square. -/
theorem not_finiteDimensional_of_isLASQ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E] : ¬ IsLASQ E := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector ℝ u (by rw [hu_norm]; exact one_ne_zero)
  obtain ⟨e, he_ext, he_max⟩ := (isCompact_closedBall (0 : E) 1).exists_mem_extremePoints_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ f
  have he_norm_le : ‖e‖ ≤ 1 := mem_closedBall_zero_iff.mp (extremePoints_subset he_ext)
  have hfe_ge : 1 ≤ f e := by
    have h1 : f u = 1 := by simpa [hu_norm] using hf_val
    rw [← h1]
    exact he_max (mem_closedBall_zero_iff.mpr hu_norm.le)
  have hfe_le : f e ≤ ‖e‖ :=
    (Real.le_norm_self _).trans ((f.le_opNorm e).trans (by rw [hf_norm, one_mul]))
  have he_sphere : e ∈ Metric.sphere (0 : E) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using le_antisymm he_norm_le (by linarith)
  have hx_exists : ∀ n : ℕ, ∃ x ∈ Metric.sphere (0 : E) 1,
      ‖e + x‖ ≤ 1 + (1 : ℝ) / (n + 1) ∧ ‖e - x‖ ≤ 1 + (1 : ℝ) / (n + 1) :=
    fun n ↦ (isLASQ_iff.mp h) e he_sphere (1 / (n + 1 : ℝ)) (by positivity)
  choose x hx_sphere hx_add hx_sub using hx_exists
  obtain ⟨x₀, hx₀_sphere, φ, hφ_strict, hφ_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hx_sphere
  have hbound_lim : Tendsto (fun k : ℕ ↦ 1 + (1 : ℝ) / (φ k + 1 : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_strict.tendsto_atTop)
  have hadd_le : ‖e + x₀‖ ≤ 1 := le_of_tendsto_of_tendsto
    ((continuous_norm.comp (continuous_const.add continuous_id)).continuousAt.tendsto.comp hφ_lim)
    hbound_lim (Filter.Eventually.of_forall fun k ↦ hx_add (φ k))
  have hsub_le : ‖e - x₀‖ ≤ 1 := le_of_tendsto_of_tendsto
    ((continuous_norm.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hφ_lim)
    hbound_lim (Filter.Eventually.of_forall fun k ↦ hx_sub (φ k))
  have he_seg : e ∈ openSegment ℝ (e + x₀) (e - x₀) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← smul_add, show (e + x₀) + (e - x₀) = (2 : ℝ) • e by rw [two_smul]; abel, smul_smul]
    norm_num
  have hx₀_zero : x₀ = 0 := by
    simpa using (mem_extremePoints_iff_left.mp he_ext).2 (e + x₀)
      (mem_closedBall_zero_iff.mpr hadd_le) (e - x₀) (mem_closedBall_zero_iff.mpr hsub_le) he_seg
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀_sphere
  rw [hx₀_zero, norm_zero] at hx₀_norm
  norm_num at hx₀_norm

private lemma exists_fin_strongDual_ball_subset_weakSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (WeakSpace ℝ E)} (hU : IsOpen U) {x₀ : E}
    (hx₀ : toWeakSpace ℝ E x₀ ∈ U) :
    ∃ (m : ℕ) (g : Fin m → StrongDual ℝ E) (δ : ℝ), 0 < δ ∧
      { x : E | ∀ j : Fin m, |g j x - g j x₀| < δ } ⊆ (toWeakSpace ℝ E) ⁻¹' U := by
  let f : WeakSpace ℝ E → (StrongDual ℝ E → ℝ) := fun x φ ↦ φ ((toWeakSpace ℝ E).symm x)
  have hf_open : @IsOpen (WeakSpace ℝ E) (TopologicalSpace.induced f Pi.topologicalSpace) U := hU
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hf_open
  have hW_nhds : W ∈ 𝓝 (f (toWeakSpace ℝ E x₀)) :=
    hW_open.mem_nhds (by rw [← Set.mem_preimage, hW_eq]; exact hx₀)
  rw [nhds_pi, Filter.mem_pi'] at hW_nhds
  obtain ⟨I, t, ht_nhds, hpi_sub⟩ := hW_nhds
  choose r hr_pos hr_sub using fun φ : StrongDual ℝ E ↦
    Metric.mem_nhds_iff.mp (by simpa [f] using ht_nhds φ)
  by_cases hI : I.Nonempty
  · let δ : ℝ := I.inf' hI r
    refine ⟨I.card, fun j ↦ (I.equivFin.symm j).val, δ,
      (Finset.lt_inf'_iff hI).mpr fun φ _ ↦ hr_pos φ, fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    refine hpi_sub fun φ hφ ↦ hr_sub φ ?_
    have hgx : |φ x - φ x₀| < δ := by simpa using hx (I.equivFin ⟨φ, hφ⟩)
    simpa [f, Real.dist_eq] using hgx.trans_le (Finset.inf'_le r hφ)
  · refine ⟨0, Fin.elim0, 1, one_pos, fun x _ ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    exact hpi_sub fun φ hφ ↦ False.elim (hI ⟨φ, hφ⟩)

/-- Every nontrivial weakly almost square real normed space has the diameter two property
(`WASQ → D2P`). -/
theorem IsWASQ.hasD2P {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (h : IsWASQ E) : HasD2P E := by
  rw [hasD2P_iff_forall_lt]
  intro U hU hne ε hε
  obtain ⟨z₀, hz₀_U, hz₀_ball⟩ := hne
  obtain ⟨m, g, δ, hδ, hg_sub⟩ := exists_fin_strongDual_ball_subset_weakSpace hU hz₀_U
  let T : E →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi g
  have hw₀ : ∃ w₀ : E, w₀ ≠ 0 ∧ T w₀ = 0 := by
    by_contra hnone; push Not at hnone
    have hfin : FiniteDimensional ℝ E := Module.Finite.of_injective T.toLinearMap
      ((injective_iff_map_eq_zero T.toLinearMap).mpr fun x hx ↦
        by_contra fun hx0 ↦ hnone x hx0 hx)
    exact not_finiteDimensional_of_isLASQ h.isLASQ
  obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ := hw₀
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let b : ℝ := (2 + ‖z₀‖) / ‖w₀‖
  have hb_nonneg : 0 ≤ b := div_nonneg (by positivity) hw₀_pos.le
  let φ : ℝ → ℝ := fun t ↦ ‖z₀ + t • w₀‖
  have hφ_cont : Continuous φ :=
    continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hφ0 : φ 0 ≤ 1 := by simpa [φ] using mem_closedBall_zero_iff.mp hz₀_ball
  have hφb : 1 ≤ φ b := by
    have hbw : ‖b • w₀‖ = 2 + ‖z₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg hb_nonneg, div_mul_cancel₀ _ hw₀_pos.ne']
    have htri : ‖b • w₀‖ ≤ ‖z₀ + b • w₀‖ + ‖z₀‖ := by
      calc ‖b • w₀‖ = ‖(z₀ + b • w₀) - z₀‖ := by congr 1; abel
      _ ≤ ‖z₀ + b • w₀‖ + ‖z₀‖ := norm_sub_le _ _
    dsimp [φ]; linarith
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc hb_nonneg hφ_cont.continuousOn ⟨hφ0, hφb⟩
  let y : E := z₀ + t₀ • w₀
  have hy_sphere : y ∈ Metric.sphere (0 : E) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right, φ, y] using ht₀
  have hgy : ∀ j : Fin m, g j y = g j z₀ := fun j ↦ by
    have hgj : g j w₀ = 0 := by simpa [T] using congr_fun hw₀_ker j
    simp [y, hgj]
  obtain ⟨x, hweak, hnorm, hadd, hsub⟩ := (isWASQ_iff.mp h) y hy_sphere
  let M : ℕ → ℝ := fun n ↦ max 1 (max ‖y + x n‖ ‖y - x n‖)
  have hM_pos : ∀ n, 0 < M n := fun n ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hM_lim : Tendsto M atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max (hadd.max hsub)
  have hMinv_lim : Tendsto (fun n ↦ (M n)⁻¹) atTop (𝓝 1) := by
    simpa using hM_lim.inv₀ one_ne_zero
  let u : ℕ → E := fun n ↦ (M n)⁻¹ • (y + x n)
  let v : ℕ → E := fun n ↦ (M n)⁻¹ • (y - x n)
  have hball_of : ∀ (n : ℕ) (z : E), ‖z‖ ≤ M n → (M n)⁻¹ • z ∈ Metric.closedBall (0 : E) 1 :=
    fun n z hz ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hM_pos n).le)]
      calc
        (M n)⁻¹ * ‖z‖ ≤ (M n)⁻¹ * M n :=
          mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr (hM_pos n).le)
        _ = 1 := inv_mul_cancel₀ (hM_pos n).ne'
  have hu_ball : ∀ n, u n ∈ Metric.closedBall (0 : E) 1 :=
    fun n ↦ hball_of n (y + x n) ((le_max_left _ _).trans (le_max_right 1 _))
  have hv_ball : ∀ n, v n ∈ Metric.closedBall (0 : E) 1 :=
    fun n ↦ hball_of n (y - x n) ((le_max_right _ _).trans (le_max_right 1 _))
  have hweak_coord : ∀ j : Fin m, Tendsto (fun n ↦ g j (x n)) atTop (𝓝 0) := fun j ↦ by
    have heval : Continuous (fun w : WeakSpace ℝ E ↦ g j ((toWeakSpace ℝ E).symm w)) :=
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) (hB := WeakSpace.isWeak) (g j)
    simpa [Function.comp_def] using (heval.tendsto 0).comp hweak
  have hU_of : ∀ (wseq : ℕ → E),
      (∀ j : Fin m, Tendsto (fun n ↦ g j (wseq n)) atTop (𝓝 (g j z₀))) →
        ∀ᶠ n in atTop, wseq n ∈ (toWeakSpace ℝ E) ⁻¹' U := fun wseq hw_lim ↦ by
    have hev : ∀ j : Fin m, ∀ᶠ n in atTop, |g j (wseq n) - g j z₀| < δ := fun j ↦
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hw_lim j) δ hδ)).mono fun n hn ↦ by
        simpa [Real.dist_eq] using hn
    exact (Filter.eventually_all.mpr hev).mono fun n hn ↦ hg_sub hn
  have hu_U : ∀ᶠ n in atTop, u n ∈ (toWeakSpace ℝ E) ⁻¹' U := hU_of u fun j ↦ by
    have hgu : (fun n ↦ g j (u n)) = fun n ↦ (M n)⁻¹ * (g j y + g j (x n)) := by
      funext n; simp [u, map_smul, map_add, smul_eq_mul]; ring
    rw [hgu, ← hgy j]
    simpa using hMinv_lim.mul (tendsto_const_nhds.add (hweak_coord j))
  have hv_U : ∀ᶠ n in atTop, v n ∈ (toWeakSpace ℝ E) ⁻¹' U := hU_of v fun j ↦ by
    have hgv : (fun n ↦ g j (v n)) = fun n ↦ (M n)⁻¹ * (g j y - g j (x n)) := by
      funext n; simp [v, map_smul, map_sub, smul_eq_mul, mul_sub]
    rw [hgv, ← hgy j]
    simpa using hMinv_lim.mul (tendsto_const_nhds.sub (hweak_coord j))
  have hdiff_lim : Tendsto (fun n ↦ ‖u n - v n‖) atTop (𝓝 2) := by
    have hnorm_eq : (fun n ↦ ‖u n - v n‖) = fun n ↦ 2 * (M n)⁻¹ * ‖x n‖ := by
      funext n
      have heq : u n - v n = (2 * (M n)⁻¹) • x n := by
        dsimp [u, v]
        rw [← smul_sub, show (y + x n) - (y - x n) = (2 : ℝ) • x n by rw [two_smul]; abel,
          smul_smul, mul_comm (M n)⁻¹ 2]
      rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_eq]
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hMinv_lim).mul hnorm
  have hdiff_ev : ∀ᶠ n in atTop, 2 - ε < ‖u n - v n‖ :=
    (tendsto_order.mp hdiff_lim).1 (2 - ε) (by linarith)
  obtain ⟨n, hn_u, hn_v, hn_dist⟩ := (hu_U.and (hv_U.and hdiff_ev)).exists
  exact ⟨u n, ⟨hn_u, hu_ball n⟩, v n, ⟨hn_v, hv_ball n⟩, hn_dist⟩

end FiniteDimAndWASQ

/-! ### Linear-isometric invariance -/

section LinearIsometryTransfer

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma IsLASQ.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (h : IsLASQ E) : IsLASQ F := by
  rw [isLASQ_iff] at h ⊢
  intro y hy ε hε
  obtain ⟨x, hx, hadd, hsub⟩ := h (e.symm y) (by simpa [e.symm.norm_map] using hy) ε hε
  refine ⟨e x, by simpa [e.norm_map] using hx, ?_, ?_⟩
  · simpa [← e.norm_map (e.symm y + x), map_add, e.apply_symm_apply] using hadd
  · simpa [← e.norm_map (e.symm y - x), map_sub, e.apply_symm_apply] using hsub

private lemma IsWASQ.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (h : IsWASQ E) : IsWASQ F := by
  rw [isWASQ_iff] at h ⊢
  intro y hy
  obtain ⟨x, hweak, hnorm, hadd, hsub⟩ := h (e.symm y) (by simpa [e.symm.norm_map] using hy)
  refine ⟨fun n ↦ e (x n), ?_, ?_, ?_, ?_⟩
  · have hmap := ((WeakSpace.map (e : E →L[ℝ] F)).continuous.tendsto 0).comp hweak
    rw [map_zero] at hmap
    exact hmap
  · simpa [e.norm_map] using hnorm
  · simpa [← e.norm_map (e.symm y + x _), map_add, e.apply_symm_apply] using hadd
  · simpa [← e.norm_map (e.symm y - x _), map_sub, e.apply_symm_apply] using hsub

private lemma IsASQ.of_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (h : IsASQ E) : IsASQ F := by
  rw [isASQ_iff] at h ⊢
  intro n hn y hy ε hε
  obtain ⟨x, hx, hxy⟩ := h n hn (fun i ↦ e.symm (y i))
    (fun i ↦ by simpa [e.symm.norm_map] using hy i) ε hε
  refine ⟨e x, by simpa [e.norm_map] using hx, fun i ↦ ?_⟩
  exact ⟨by simpa [← e.norm_map (e.symm (y i) + x), map_add, e.apply_symm_apply] using (hxy i).1,
    by simpa [← e.norm_map (e.symm (y i) - x), map_sub, e.apply_symm_apply] using (hxy i).2⟩

end LinearIsometryTransfer

end PaperLib.NormedSpace

namespace PaperLib.LinearIsometryEquiv

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.IsLASQ`. -/
theorem isLASQ_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.IsLASQ E ↔ PaperLib.NormedSpace.IsLASQ F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.IsWASQ`. -/
theorem isWASQ_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.IsWASQ E ↔ PaperLib.NormedSpace.IsWASQ F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.IsASQ`. -/
theorem isASQ_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.IsASQ E ↔ PaperLib.NormedSpace.IsASQ F :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e, fun h ↦ h.of_linearIsometryEquiv e.symm⟩

end PaperLib.LinearIsometryEquiv

/-! ### Sequence-space, real-line, and subsingleton witnesses -/

namespace PaperLib.ZeroAtInftyContinuousMap

private lemma norm_add_single_le (y : C₀(ℕ, ℝ)) (hy : ‖y‖ = 1) (m : ℕ) (c : ℝ) (hc : |c| = 1) :
    ‖y + ZeroAtInftyContinuousMap.single m c‖ ≤ 1 + |y m| := by
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun k ↦ ?_
  rw [_root_.add_apply]
  by_cases hk : k = m
  · rw [hk, ZeroAtInftyContinuousMap.single_eq_same, Real.norm_eq_abs]
    calc
      |y m + c| ≤ |y m| + |c| := abs_add_le _ _
      _ = 1 + |y m| := by rw [hc, add_comm]
  · rw [ZeroAtInftyContinuousMap.single_eq_of_ne hk c, add_zero]
    exact (y.norm_coe_le_norm k).trans (by linarith [hy, abs_nonneg (y m)])

private lemma norm_sub_single_one_le (y : C₀(ℕ, ℝ)) (hy : ‖y‖ = 1) (m : ℕ) :
    ‖y - ZeroAtInftyContinuousMap.single m (1 : ℝ)‖ ≤ 1 + |y m| := by
  rw [sub_eq_add_neg, ← ZeroAtInftyContinuousMap.single_neg m (1 : ℝ)]
  exact norm_add_single_le y hy m (-1) (by simp)

/-- The sequence space `C₀(ℕ, ℝ)` is almost square (`ASQ`). -/
theorem isASQ_nat : PaperLib.NormedSpace.IsASQ C₀(ℕ, ℝ) := by
  rw [PaperLib.NormedSpace.isASQ_iff]
  intro n _ y hy ε hε
  have hy_tail : ∀ i : Fin n, ∃ Nᵢ : ℕ, ∀ k : ℕ, Nᵢ ≤ k → |y i k| < ε := fun i ↦ by
    have htend : Tendsto (y i) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (y i).tendsto_cofinite
    simpa [Real.dist_eq] using Metric.tendsto_atTop.mp htend ε hε
  choose N hN using hy_tail
  let M : ℕ := Finset.univ.sup N
  have hM : ∀ i : Fin n, |y i M| ≤ ε :=
    fun i ↦ (hN i M (Finset.le_sup (Finset.mem_univ i))).le
  let x : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single M (1 : ℝ)
  have hx_norm : ‖x‖ = 1 := by simp [x]
  refine ⟨x, by simpa [Metric.mem_sphere, dist_zero_right] using hx_norm, fun i ↦ ?_⟩
  have hy_norm : ‖y i‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy i
  exact ⟨(norm_add_single_le (y i) hy_norm M 1 (by simp)).trans (by linarith [hM i]),
    (norm_sub_single_one_le (y i) hy_norm M).trans (by linarith [hM i])⟩

/-- The sequence space `C₀(ℕ, ℝ)` is locally almost square (`LASQ`). -/
theorem isLASQ_nat : PaperLib.NormedSpace.IsLASQ C₀(ℕ, ℝ) := isASQ_nat.isLASQ

/-- The sequence space `C₀(ℕ, ℝ)` is weakly almost square (`WASQ`). -/
theorem isWASQ_nat : PaperLib.NormedSpace.IsWASQ C₀(ℕ, ℝ) := by
  rw [PaperLib.NormedSpace.isWASQ_iff_sphere]
  intro y hy
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  let x : ℕ → C₀(ℕ, ℝ) := fun n ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ)
  have hx_sphere : ∀ n, x n ∈ Metric.sphere (0 : C₀(ℕ, ℝ)) 1 := fun n ↦ by simp [x]
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ C₀(ℕ, ℝ) (x n)) atTop (𝓝 0) := by
    simpa [x, Nat.cofinite_eq_atTop, map_zero] using
      (_root_.ZeroAtInftyContinuousMap.tendsto_toWeakSpace_single_one_cofinite (𝕜 := ℝ) (ι := ℕ))
  have hy_zero : Tendsto (fun n ↦ |y n|) atTop (𝓝 0) := by
    have htend : Tendsto y atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using y.tendsto_cofinite
    simpa [Function.comp_def] using continuous_abs.continuousAt.tendsto.comp htend
  have hadd_err : Tendsto (fun n ↦ ‖y + x n‖ - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) hy_zero
    have hupper := norm_add_single_le y hy_norm n 1 (by simp)
    have hlower : 1 - |y n| ≤ ‖y + x n‖ := by
      have hcoord : |y n + 1| ≤ ‖y + x n‖ := by
        simpa [x, Real.norm_eq_abs] using (y + x n).norm_coe_le_norm n
      have htri : (1 : ℝ) - |y n| ≤ |y n + 1| := by
        simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (1 : ℝ) (-y n)
      exact htri.trans hcoord
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hsub_err : Tendsto (fun n ↦ ‖y - x n‖ - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) hy_zero
    have hupper := norm_sub_single_one_le y hy_norm n
    have hlower : 1 - |y n| ≤ ‖y - x n‖ := by
      have hcoord : |y n - 1| ≤ ‖y - x n‖ := by
        simpa [x, Real.norm_eq_abs] using (y - x n).norm_coe_le_norm n
      have htri : (1 : ℝ) - |y n| ≤ |y n - 1| := by
        have := abs_sub_abs_le_abs_sub (1 : ℝ) (y n)
        rwa [abs_one, abs_sub_comm] at this
      exact htri.trans hcoord
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  refine ⟨x, hx_sphere, hweak, ?_, ?_⟩
  · simpa using hadd_err.add (tendsto_const_nhds (x := (1 : ℝ)))
  · simpa using hsub_err.add (tendsto_const_nhds (x := (1 : ℝ)))

end PaperLib.ZeroAtInftyContinuousMap

namespace PaperLib.NormedSpace

section Witnesses

/-- The real line `ℝ` is not locally almost square (`LASQ`). -/
theorem not_isLASQ_real : ¬ IsLASQ ℝ := not_finiteDimensional_of_isLASQ

/-- The real line `ℝ` is not weakly almost square (`WASQ`). -/
theorem not_isWASQ_real : ¬ IsWASQ ℝ := fun h ↦ not_isLASQ_real h.isLASQ

/-- The real line `ℝ` is not almost square (`ASQ`). -/
theorem not_isASQ_real : ¬ IsASQ ℝ := fun h ↦ not_isLASQ_real h.isLASQ

/-- Every subsingleton seminormed group vacuously satisfies `PaperLib.NormedSpace.IsASQ`, since its
unit sphere is empty. -/
theorem isASQ_of_subsingleton {E : Type*} [SeminormedAddCommGroup E] [Subsingleton E] :
    IsASQ E := by
  rw [isASQ_iff]
  intro n hn y hy _ _
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hn
  have hmem := hy i
  rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim (y i) 0, norm_zero] at hmem
  norm_num at hmem

/-- Every subsingleton real seminormed space vacuously satisfies `PaperLib.NormedSpace.IsWASQ`. -/
theorem isWASQ_of_subsingleton {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] : IsWASQ E := by
  rw [isWASQ_iff]
  intro y hy
  rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim y 0, norm_zero] at hy
  norm_num at hy

/-- Every subsingleton seminormed group vacuously satisfies `PaperLib.NormedSpace.IsLASQ`. -/
theorem isLASQ_of_subsingleton {E : Type*} [SeminormedAddCommGroup E] [Subsingleton E] :
    IsLASQ E :=
  (isASQ_of_subsingleton (E := E)).isLASQ

/-- `PUnit` vacuously satisfies `PaperLib.NormedSpace.IsASQ`. -/
theorem isASQ_punit : IsASQ PUnit := isASQ_of_subsingleton

/-- `PUnit` vacuously satisfies `PaperLib.NormedSpace.IsWASQ`. -/
theorem isWASQ_punit : IsWASQ PUnit := isWASQ_of_subsingleton

/-- `PUnit` vacuously satisfies `PaperLib.NormedSpace.IsLASQ`. -/
theorem isLASQ_punit : IsLASQ PUnit := isLASQ_of_subsingleton

end Witnesses

end PaperLib.NormedSpace
