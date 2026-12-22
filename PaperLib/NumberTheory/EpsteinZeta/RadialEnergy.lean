module

public import PaperLib.RepresentationTheory.Rep.IsodualLattice.Isometric

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Radial Decay Profiles and Lattice Energies

This module establishes the radial-sum foundations for Epstein zeta functions and lattice
energies:

1. **Radial decay predicates** (`ZLattice.HasRadialDecay`, `ZLattice.HasNonnegRadialDecay`):
   asymptotic bounds `ρ r = O(r ^ (-d - η))` (`η > 0`) as `r → ∞` and nonnegativity on `(0, ∞)`,
   satisfied by inverse powers `r ↦ r ^ (-s)` (`s > d`) and Gaussians `r ↦ exp (-c * r ^ 2)`
   (`c > 0`), and closed under addition, subtraction, negation, scalar multiplication, positive
   argument rescaling, and dimension monotonicity.
2. **Lattice energies** (`ZLattice.latticeEnergy`): the sum `∑' q : {q : L // q ≠ 0}, ρ ‖(q : E)‖`
   for a discrete finite-rank `ℤ`-submodule `L` with `Module.finrank ℤ L ≤ d`, together with
   summability (`HasRadialDecay.summable_latticeEnergy`), linearity, positivity, monotonicity,
   isometry invariance (`IsIsometric.latticeEnergy_eq`), and lattice-scaling formula
   (`latticeEnergy_smul_lattice`).
3. **Scaling continuity, monotonicity, and limits**: for `l ∈ (0, ∞)`, the scaled energy
   `l ↦ latticeEnergy ρ (l • L)` is continuous, strictly antitone on `(0, ∞)` (when `L` is
   nontrivial and `ρ` is strictly decreasing), tends to `0` as `l → ∞`, and tends to `+∞` as
   `l → 0⁺` (for both singular and bounded strictly decreasing nonnegative potentials).

## Main declarations

* `ZLattice.HasRadialDecay`, `ZLattice.HasNonnegRadialDecay`: radial decay conditions.
* `ZLattice.latticeEnergy`: lattice sum `∑' q : {q : L // q ≠ 0}, ρ ‖(q : E)‖`.
* `ZLattice.HasRadialDecay.summable_latticeEnergy`: summability for discrete finite-rank lattices.
* `ZLattice.IsIsometric.latticeEnergy_eq`, `ZLattice.latticeEnergy_smul_lattice`: invariance and
  scaling laws.
* `ZLattice.strictAntiOn_latticeEnergy_smul`, `ZLattice.continuousOn_latticeEnergy_smul`,
  `ZLattice.tendsto_latticeEnergy_smul_atTop`, `ZLattice.tendsto_latticeEnergy_smul_nhdsGT_zero`:
  regularity, monotonicity, and asymptotic limits in the lattice scale parameter.

## References

* Laurent Bétermin, Manuel Friedrich, Ulisse Stefanelli, *Lattice ground states for
  Embedded-Atom Models in 2D and 3D*, arXiv:2101.05602 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Module Submodule Topology
open scoped Pointwise

namespace ZLattice

open PaperLib.ZLattice

/-! ### Radial decay and lattice energies -/

section LatticeEnergy

/-- A radial profile `ρ : ℝ → ℝ` has *radial decay* of dimension `d` if
`ρ r = O(r ^ (-d - η))` as `r → ∞` for some `η > 0`. -/
def HasRadialDecay (d : ℕ) (ρ : ℝ → ℝ) : Prop :=
  ∃ η > (0 : ℝ), ρ =O[Filter.atTop] fun r : ℝ ↦ r ^ (-(d : ℝ) - η)

/-- A radial profile `ρ : ℝ → ℝ` has *nonnegative radial decay* of dimension `d` if it has
radial decay of dimension `d` and `0 ≤ ρ r` for all `r > 0`. -/
def HasNonnegRadialDecay (d : ℕ) (ρ : ℝ → ℝ) : Prop :=
  HasRadialDecay d ρ ∧ ∀ r > 0, 0 ≤ ρ r

/-- The lattice energy `∑_{q ∈ L \ {0}} ρ ‖q‖` of a radial profile `ρ` on a `ℤ`-submodule `L`. -/
noncomputable def latticeEnergy {E : Type*} [NormedAddCommGroup E] (ρ : ℝ → ℝ)
    (L : Submodule ℤ E) : ℝ :=
  ∑' q : {q : L // q ≠ 0}, ρ ‖(q : E)‖

/-- Definitional expansion of `ZLattice.HasRadialDecay`. -/
theorem hasRadialDecay_def (d : ℕ) (ρ : ℝ → ℝ) :
    HasRadialDecay d ρ ↔ ∃ η > (0 : ℝ), ρ =O[Filter.atTop] fun r : ℝ ↦ r ^ (-(d : ℝ) - η) :=
  Iff.rfl

/-- Definitional expansion of `ZLattice.HasNonnegRadialDecay`. -/
theorem hasNonnegRadialDecay_def (d : ℕ) (ρ : ℝ → ℝ) :
    HasNonnegRadialDecay d ρ ↔ HasRadialDecay d ρ ∧ ∀ r > 0, 0 ≤ ρ r :=
  Iff.rfl

/-- Equivalence expanding `ZLattice.HasNonnegRadialDecay`. -/
theorem hasNonnegRadialDecay_iff (d : ℕ) (ρ : ℝ → ℝ) :
    HasNonnegRadialDecay d ρ ↔
      (∃ η > (0 : ℝ), ρ =O[Filter.atTop] fun r : ℝ ↦ r ^ (-(d : ℝ) - η)) ∧
        ∀ r > 0, 0 ≤ ρ r :=
  Iff.rfl

/-- Definitional expansion of `ZLattice.latticeEnergy`. -/
theorem latticeEnergy_def {E : Type*} [NormedAddCommGroup E] (ρ : ℝ → ℝ)
    (L : Submodule ℤ E) :
    latticeEnergy ρ L = ∑' q : {q : L // q ≠ 0}, ρ ‖(q : E)‖ :=
  rfl

/-- Extract `HasRadialDecay d ρ` from `HasNonnegRadialDecay d ρ`. -/
theorem HasNonnegRadialDecay.hasRadialDecay {d : ℕ} {ρ : ℝ → ℝ}
    (h : HasNonnegRadialDecay d ρ) : HasRadialDecay d ρ := h.1

/-- Extract nonnegativity on `(0, ∞)` from `HasNonnegRadialDecay d ρ`. -/
theorem HasNonnegRadialDecay.nonneg {d : ℕ} {ρ : ℝ → ℝ}
    (h : HasNonnegRadialDecay d ρ) {r : ℝ} (hr : 0 < r) : 0 ≤ ρ r := h.2 r hr

/-- The zero profile has radial decay of every dimension `d`. -/
theorem HasRadialDecay.zero (d : ℕ) : HasRadialDecay d (fun _ ↦ 0) :=
  ⟨1, zero_lt_one, isBigO_zero _ _⟩

/-- The inverse power `r ↦ r ^ (-s)` has radial decay of dimension `d` whenever `(d : ℝ) < s`. -/
theorem HasRadialDecay.rpow_neg {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    HasRadialDecay d (fun r : ℝ ↦ r ^ (-s)) := by
  refine ⟨s - d, sub_pos.mpr hs, ?_⟩
  have heq : (fun r : ℝ ↦ r ^ (-s)) = (fun r : ℝ ↦ r ^ (-(d : ℝ) - (s - d))) := by ext r; ring_nf
  rw [heq]

/-- The Gaussian `r ↦ exp (-c * r ^ 2)` (`c > 0`) has radial decay of every dimension `d`. -/
theorem HasRadialDecay.exp_neg_mul_sq (d : ℕ) {c : ℝ} (hc : 0 < c) :
    HasRadialDecay d (fun r : ℝ ↦ Real.exp (-c * r ^ 2)) := by
  refine ⟨1, zero_lt_one, ?_⟩
  have htend : Tendsto (fun r : ℝ ↦ Real.exp (-c * r ^ 2) / r ^ (-(d : ℝ) - 1))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ (r ^ 2) ^ (((d : ℝ) + 1) / 2) * Real.exp (-c * r ^ 2))
        atTop (𝓝 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((d : ℝ) + 1) / 2) c hc).comp
        (tendsto_pow_atTop two_ne_zero)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr2 : (r ^ 2) ^ (((d : ℝ) + 1) / 2) = r ^ ((d : ℝ) + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; ring
    rw [hr2, div_eq_mul_inv, ← Real.rpow_neg hr.le]
    ring_nf
  refine (isLittleO_iff_tendsto' ?_).mpr htend |>.isBigO
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
  exact False.elim ((Real.rpow_pos_of_pos hr _).ne' h0)

/-- The sum of two profiles with radial decay of dimension `d` has radial decay of dimension `d`. -/
theorem HasRadialDecay.add {d : ℕ} {ρ₁ ρ₂ : ℝ → ℝ} (h₁ : HasRadialDecay d ρ₁)
    (h₂ : HasRadialDecay d ρ₂) : HasRadialDecay d (fun r ↦ ρ₁ r + ρ₂ r) := by
  obtain ⟨η₁, hη₁, hO₁⟩ := h₁
  obtain ⟨η₂, hη₂, hO₂⟩ := h₂
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, IsBigO.add ?_ ?_⟩
  · refine hO₁.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _)]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith [min_le_left η₁ η₂])
  · refine hO₂.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _)]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith [min_le_right η₁ η₂])

/-- Negating a profile preserves radial decay of dimension `d`. -/
theorem HasRadialDecay.neg {d : ℕ} {ρ : ℝ → ℝ} (h : HasRadialDecay d ρ) :
    HasRadialDecay d (fun r ↦ -ρ r) :=
  let ⟨η, hη, hO⟩ := h; ⟨η, hη, hO.neg_left⟩

/-- Subtracting two profiles with radial decay of dimension `d` preserves radial decay. -/
theorem HasRadialDecay.sub {d : ℕ} {ρ₁ ρ₂ : ℝ → ℝ} (h₁ : HasRadialDecay d ρ₁)
    (h₂ : HasRadialDecay d ρ₂) : HasRadialDecay d (fun r ↦ ρ₁ r - ρ₂ r) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scaling a profile preserves radial decay of dimension `d`. -/
theorem HasRadialDecay.smul {d : ℕ} {ρ : ℝ → ℝ} (c : ℝ) (h : HasRadialDecay d ρ) :
    HasRadialDecay d (fun r ↦ c * ρ r) :=
  let ⟨η, hη, hO⟩ := h; ⟨η, hη, hO.const_mul_left c⟩

/-- Radial decay is monotone in the dimension parameter (`d' ≤ d` implies decay of `d'`). -/
theorem HasRadialDecay.mono {d d' : ℕ} {ρ : ℝ → ℝ} (hd : d' ≤ d) (h : HasRadialDecay d ρ) :
    HasRadialDecay d' ρ := by
  obtain ⟨η, hη, hO⟩ := h
  refine ⟨η, hη, hO.trans (IsBigO.of_bound 1 ?_)⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _)]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith [(Nat.cast_le (α := ℝ)).mpr hd])

/-- Radial decay is inherited under pointwise `IsBigO` domination at `atTop`. -/
theorem HasRadialDecay.of_isBigO {d : ℕ} {ρ₁ ρ₂ : ℝ → ℝ} (hO : ρ₁ =O[atTop] ρ₂)
    (h₂ : HasRadialDecay d ρ₂) : HasRadialDecay d ρ₁ :=
  let ⟨η, hη, hO₂⟩ := h₂; ⟨η, hη, hO.trans hO₂⟩

/-- Scaling the argument by a positive constant `c > 0` preserves radial decay. -/
theorem HasRadialDecay.comp_mul_left {d : ℕ} {ρ : ℝ → ℝ} (hρ : HasRadialDecay d ρ)
    {c : ℝ} (hc : 0 < c) : HasRadialDecay d (fun r ↦ ρ (c * r)) := by
  obtain ⟨η, hη, hO⟩ := hρ
  refine ⟨η, hη, (hO.comp_tendsto (tendsto_id.const_mul_atTop hc)).trans
    (IsBigO.of_bound (c ^ (-(d : ℝ) - η)) ?_)⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.mul_rpow hc.le hr.le, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]

/-- Any profile with radial decay of dimension `d` tends to `0` at `+∞`. -/
theorem HasRadialDecay.tendsto_atTop_zero {d : ℕ} {ρ : ℝ → ℝ} (hρ : HasRadialDecay d ρ) :
    Tendsto ρ atTop (𝓝 0) := by
  obtain ⟨η, hη, hO⟩ := hρ
  have hneg : Tendsto (fun r : ℝ ↦ r ^ (-(d : ℝ) - η)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < (d : ℝ) + η)).congr fun r ↦ by
      congr 1; ring
  exact hO.trans_tendsto hneg

/-- Addition of nonnegative radial-decay profiles preserves `HasNonnegRadialDecay`. -/
theorem HasNonnegRadialDecay.add {d : ℕ} {ρ₁ ρ₂ : ℝ → ℝ} (h₁ : HasNonnegRadialDecay d ρ₁)
    (h₂ : HasNonnegRadialDecay d ρ₂) : HasNonnegRadialDecay d (fun r ↦ ρ₁ r + ρ₂ r) :=
  ⟨h₁.1.add h₂.1, fun r hr ↦ add_nonneg (h₁.2 r hr) (h₂.2 r hr)⟩

/-- Scaling by a nonnegative constant preserves `HasNonnegRadialDecay`. -/
theorem HasNonnegRadialDecay.smul {d : ℕ} {ρ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : HasNonnegRadialDecay d ρ) : HasNonnegRadialDecay d (fun r ↦ c * ρ r) :=
  ⟨h.1.smul c, fun r hr ↦ mul_nonneg hc (h.2 r hr)⟩

/-- Inverse powers `r ↦ r ^ (-s)` (`s > d`) have nonnegative radial decay of dimension `d`. -/
theorem HasNonnegRadialDecay.rpow_neg {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    HasNonnegRadialDecay d (fun r : ℝ ↦ r ^ (-s)) :=
  ⟨HasRadialDecay.rpow_neg hs, fun _ hr ↦ Real.rpow_nonneg hr.le _⟩

/-- Gaussians `r ↦ exp (-c * r ^ 2)` (`c > 0`) have nonnegative radial decay of dimension `d`. -/
theorem HasNonnegRadialDecay.exp_neg_mul_sq (d : ℕ) {c : ℝ} (hc : 0 < c) :
    HasNonnegRadialDecay d (fun r : ℝ ↦ Real.exp (-c * r ^ 2)) :=
  ⟨HasRadialDecay.exp_neg_mul_sq d hc, fun _ _ ↦ (Real.exp_pos _).le⟩

private lemma summable_norm_rpow_of_moduleFinite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [Module.Finite ℤ L]
    {r : ℝ} (hr : r < -(Module.finrank ℤ L : ℝ)) :
    Summable fun q : L ↦ ‖(q : E)‖ ^ r := by
  let F := Submodule.span ℝ (L : Set E)
  let L₀ : Submodule ℤ F := L.comap ((F.subtype).restrictScalars ℤ)
  have hLF : L ≤ F.restrictScalars ℤ := Submodule.subset_span
  let e : L₀ ≃ₗ[ℤ] L := Submodule.comapSubtypeEquivOfLe hLF
  have : DiscreteTopology L₀ := DiscreteTopology.of_continuous_injective
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _) e.injective
  have : FiniteDimensional ℝ F :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp inferInstance : L.FG).span)
  have hsum : Summable fun q : L₀ ↦ ‖(q : F)‖ ^ r :=
    ZLattice.summable_norm_rpow L₀ r (e.finrank_eq.symm ▸ hr)
  exact (e.toEquiv.summable_iff (f := fun q : L ↦ ‖(q : E)‖ ^ r)).mp hsum

private lemma finite_lattice_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [Module.Finite ℤ L] (R : ℝ) :
    {q : L | ‖(q : E)‖ ≤ R}.Finite := by
  let F := Submodule.span ℝ (L : Set E)
  let L₀ : Submodule ℤ F := L.comap ((F.subtype).restrictScalars ℤ)
  have hLF : L ≤ F.restrictScalars ℤ := Submodule.subset_span
  let e : L₀ ≃ₗ[ℤ] L := Submodule.comapSubtypeEquivOfLe hLF
  have : DiscreteTopology L₀ := DiscreteTopology.of_continuous_injective
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _) e.injective
  have : FiniteDimensional ℝ F :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp inferInstance : L.FG).span)
  have hfin : (Metric.closedBall (0 : F) R ∩ (L₀ : Set F)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall L₀.toAddSubgroup.isClosed_of_discreteTopology
  have hfin0 : {q : L₀ | ‖(q : F)‖ ≤ R}.Finite := by
    refine (hfin.preimage Subtype.coe_injective.injOn).subset ?_
    intro q hq
    simpa [Metric.mem_closedBall, dist_zero_right] using hq
  refine (hfin0.image e).subset ?_
  intro q hq
  exact ⟨e.symm q, hq, e.apply_symm_apply q⟩

private lemma hasRadialDecay_bound {d : ℕ} {ρ : ℝ → ℝ} (hρ : HasRadialDecay d ρ) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R ≥ (1 : ℝ),
      ∀ r ≥ R, ‖ρ r‖ ≤ C * r ^ (-(d : ℝ) - η) := by
  obtain ⟨η, hη, hO⟩ := hρ
  obtain ⟨C, hC, hbound⟩ := hO.exists_pos
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hbound.bound
  refine ⟨η, hη, C, hC, max R 1, le_max_right R 1, fun r hr ↦ ?_⟩
  have hbd := hR r ((le_max_left R 1).trans hr)
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ((le_max_right R 1).trans hr)) _)]
    at hbd

/-- If `ρ` has radial decay of dimension `d` and `L` is a discrete finite-rank `ℤ`-submodule of
rank at most `d`, then `q ↦ ρ ‖(q : E)‖` is summable over `L \ {0}`. -/
theorem HasRadialDecay.summable_latticeEnergy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {ρ : ℝ → ℝ} (hρ : HasRadialDecay d ρ)
    {L : Submodule ℤ E} [DiscreteTopology L] [Module.Finite ℤ L]
    (hrank : Module.finrank ℤ L ≤ d) :
    Summable fun q : {q : L // q ≠ 0} ↦ ρ ‖(q : E)‖ := by
  obtain ⟨η, hη, C, hC, R, _, hR⟩ := hasRadialDecay_bound hρ
  have hexp : -(d : ℝ) - η < -(Module.finrank ℤ L : ℝ) := by
    have : (Module.finrank ℤ L : ℝ) ≤ d := by exact_mod_cast hrank
    linarith
  have hpow : Summable fun q : {q : L // q ≠ 0} ↦ C * ‖(q : E)‖ ^ (-(d : ℝ) - η) :=
    ((summable_norm_rpow_of_moduleFinite hexp).subtype _).mul_left C
  refine Summable.of_norm_bounded_eventually hpow ?_
  rw [Filter.eventually_cofinite]
  refine ((finite_lattice_norm_le L R).preimage Subtype.coe_injective.injOn).subset ?_
  intro q hq
  change ‖(q.val : E)‖ ≤ R
  by_contra! hlt
  exact hq (hR ‖(q.val : E)‖ hlt.le)

/-- The zero profile has lattice energy `0`. -/
@[simp]
theorem latticeEnergy_zero {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) :
    latticeEnergy (fun _ ↦ 0) L = 0 := by simp [latticeEnergy_def]

/-- The trivial lattice `{0}` has lattice energy `0`. -/
@[simp]
theorem latticeEnergy_bot {E : Type*} [NormedAddCommGroup E] (ρ : ℝ → ℝ) :
    latticeEnergy ρ (⊥ : Submodule ℤ E) = 0 := by
  have : IsEmpty {q : (⊥ : Submodule ℤ E) // q ≠ 0} := ⟨fun q ↦ q.property (Subsingleton.elim _ _)⟩
  simp [latticeEnergy_def]

/-- Additivity of lattice energy in the radial profile. -/
theorem latticeEnergy_add {E : Type*} [NormedAddCommGroup E] {ρ₁ ρ₂ : ℝ → ℝ}
    {L : Submodule ℤ E}
    (h₁ : Summable fun q : {q : L // q ≠ 0} ↦ ρ₁ ‖(q : E)‖)
    (h₂ : Summable fun q : {q : L // q ≠ 0} ↦ ρ₂ ‖(q : E)‖) :
    latticeEnergy (fun r ↦ ρ₁ r + ρ₂ r) L = latticeEnergy ρ₁ L + latticeEnergy ρ₂ L :=
  h₁.tsum_add h₂

/-- Negation of the radial profile negates the lattice energy. -/
theorem latticeEnergy_neg {E : Type*} [NormedAddCommGroup E] (ρ : ℝ → ℝ)
    (L : Submodule ℤ E) :
    latticeEnergy (fun r ↦ -ρ r) L = -latticeEnergy ρ L := tsum_neg

/-- Subtracting radial profiles subtracts lattice energies. -/
theorem latticeEnergy_sub {E : Type*} [NormedAddCommGroup E] {ρ₁ ρ₂ : ℝ → ℝ}
    {L : Submodule ℤ E}
    (h₁ : Summable fun q : {q : L // q ≠ 0} ↦ ρ₁ ‖(q : E)‖)
    (h₂ : Summable fun q : {q : L // q ≠ 0} ↦ ρ₂ ‖(q : E)‖) :
    latticeEnergy (fun r ↦ ρ₁ r - ρ₂ r) L = latticeEnergy ρ₁ L - latticeEnergy ρ₂ L :=
  h₁.tsum_sub h₂

/-- Scaling the radial profile scales the lattice energy. -/
theorem latticeEnergy_smul {E : Type*} [NormedAddCommGroup E] (c : ℝ) (ρ : ℝ → ℝ)
    (L : Submodule ℤ E) :
    latticeEnergy (fun r ↦ c * ρ r) L = c * latticeEnergy ρ L := tsum_mul_left

/-- A nonnegative radial profile has nonnegative lattice energy. -/
theorem latticeEnergy_nonneg {E : Type*} [NormedAddCommGroup E] {ρ : ℝ → ℝ}
    {L : Submodule ℤ E} (hρ : ∀ r > 0, 0 ≤ ρ r) : 0 ≤ latticeEnergy ρ L :=
  tsum_nonneg fun q ↦ hρ _ (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0))

/-- A strictly positive summable radial profile on a nontrivial lattice has strictly positive
lattice energy. -/
theorem latticeEnergy_pos {E : Type*} [NormedAddCommGroup E] {ρ : ℝ → ℝ}
    {L : Submodule ℤ E} [Nontrivial L] (hρ : ∀ r > 0, 0 < ρ r)
    (hsum : Summable fun q : {q : L // q ≠ 0} ↦ ρ ‖(q : E)‖) :
    0 < latticeEnergy ρ L := by
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : L)
  have hpos : 0 < ρ ‖(q₀ : E)‖ := hρ _ (norm_pos_iff.mpr fun h0 ↦ hq₀ (Subtype.ext h0))
  exact hpos.trans_le (hsum.le_tsum ⟨q₀, hq₀⟩ fun q _ ↦
    (hρ _ (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0))).le)

/-- Monotonicity of lattice energy in the radial profile. -/
theorem latticeEnergy_le_latticeEnergy {E : Type*} [NormedAddCommGroup E] {ρ₁ ρ₂ : ℝ → ℝ}
    {L : Submodule ℤ E} (hmono : ∀ r > 0, ρ₁ r ≤ ρ₂ r)
    (h₁ : Summable fun q : {q : L // q ≠ 0} ↦ ρ₁ ‖(q : E)‖)
    (h₂ : Summable fun q : {q : L // q ≠ 0} ↦ ρ₂ ‖(q : E)‖) :
    latticeEnergy ρ₁ L ≤ latticeEnergy ρ₂ L :=
  h₁.tsum_le_tsum (fun q ↦ hmono _ (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0))) h₂

/-- Monotonicity of lattice energy under lattice inclusion for nonnegative summable profiles. -/
theorem latticeEnergy_le_of_le {E : Type*} [NormedAddCommGroup E] {ρ : ℝ → ℝ}
    {L₁ L₂ : Submodule ℤ E} (hle : L₁ ≤ L₂) (hρ : ∀ r > 0, 0 ≤ ρ r)
    (hsum : Summable fun q : {q : L₂ // q ≠ 0} ↦ ρ ‖(q : E)‖) :
    latticeEnergy ρ L₁ ≤ latticeEnergy ρ L₂ := by
  let ι : {q : L₁ // q ≠ 0} → {q : L₂ // q ≠ 0} :=
    fun q ↦ ⟨⟨q.val, hle q.val.property⟩, fun h0 ↦ q.property (Subtype.ext (congr_arg
        (fun p : L₂ ↦ (p : E)) h0))⟩
  have hinj : Function.Injective ι := fun q₁ q₂ h ↦
    Subtype.ext (Subtype.ext (congr_arg (fun p : {q : L₂ // q ≠ 0} ↦ (p.val : E)) h))
  exact (hsum.comp_injective hinj).tsum_le_tsum_of_inj ι hinj
    (fun p _ ↦ hρ _ (norm_pos_iff.mpr fun h0 ↦ p.property (Subtype.ext h0))) (fun _ ↦ le_rfl) hsum

/-- Isometric lattices have equal lattice energies for every radial profile `ρ`. -/
theorem IsIsometric.latticeEnergy_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) (ρ : ℝ → ℝ) :
    latticeEnergy ρ L = latticeEnergy ρ M := by
  obtain ⟨e, he⟩ := isIsometric_iff_forall_mem.mp h
  let σ : {q : L // q ≠ 0} ≃ {p : M // p ≠ 0} :=
    { toFun := fun q ↦ ⟨⟨e q.val, (he q.val).mpr q.val.property⟩, fun h0 ↦
        q.property (Subtype.ext (e.injective (by simpa using congr_arg Subtype.val h0)))⟩
      invFun := fun p ↦ ⟨⟨e.symm p.val, (he (e.symm p.val)).mp (by simp)⟩, fun h0 ↦
        p.property (Subtype.ext (e.symm.injective (by simpa using congr_arg Subtype.val h0)))⟩
      left_inv := fun q ↦ by ext; simp
      right_inv := fun p ↦ by ext; simp }
  rw [latticeEnergy_def, latticeEnergy_def]
  refine (σ.symm.tsum_eq (fun q ↦ ρ ‖(q.val : E)‖)).symm.trans ?_
  congr 1; ext p; simp [σ, e.symm.norm_map]

/-- Scaling the lattice by `c ≠ 0` scales the radial norm argument by `|c|`. -/
theorem latticeEnergy_smul_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℝ → ℝ) (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    latticeEnergy ρ (c • L) = latticeEnergy (fun r ↦ ρ (|c| * r)) L := by
  let σ : {q : L // q ≠ 0} ≃ {p : (c • L : Submodule ℤ E) // p ≠ 0} :=
    { toFun := fun q ↦ ⟨⟨c • (q.val : E), Submodule.smul_mem_pointwise_smul _ _ _ q.val.property⟩,
        fun h0 ↦ q.property (Subtype.ext ((smul_eq_zero.mp
            (congr_arg Subtype.val h0)).resolve_left hc))⟩
      invFun := fun p ↦ ⟨⟨c⁻¹ • (p.val : E), by
          obtain ⟨y, hy, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp p.val.property
          simpa [← hyx, inv_smul_smul₀ hc] using hy⟩, fun h0 ↦
        p.property (Subtype.ext ((smul_eq_zero.mp (congr_arg Subtype.val h0)).resolve_left
          (inv_ne_zero hc)))⟩
      left_inv := fun q ↦ by ext; simp [inv_smul_smul₀ hc]
      right_inv := fun p ↦ by ext; simp [smul_inv_smul₀ hc] }
  rw [latticeEnergy_def, latticeEnergy_def]
  refine (σ.tsum_eq (f := fun p ↦ ρ ‖(p.val : E)‖)).symm.trans ?_
  congr 1; ext q; simp [σ, norm_smul, Real.norm_eq_abs]

private lemma summable_latticeEnergy_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {ρ : ℝ → ℝ} (hρ : HasRadialDecay d ρ)
    {L : Submodule ℤ E} [DiscreteTopology L] [Module.Finite ℤ L]
    (hrank : Module.finrank ℤ L ≤ d) {l : ℝ} (hl : 0 < l) :
    Summable fun q : {q : L // q ≠ 0} ↦ ρ (l * ‖(q : E)‖) :=
  (hρ.comp_mul_left hl).summable_latticeEnergy hrank

/-- For a nonnegative, strictly decreasing radial-decay profile and a nontrivial discrete
finite-rank lattice `L`, the scaled energy `l ↦ latticeEnergy ρ (l • L)` is strictly
antitone on `(0, ∞)`. -/
theorem strictAntiOn_latticeEnergy_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {ρ : ℝ → ℝ} (hρ : HasNonnegRadialDecay d ρ) (hanti : StrictAntiOn ρ (Set.Ioi 0))
    {L : Submodule ℤ E} [DiscreteTopology L] [Module.Finite ℤ L] [Nontrivial L]
    (hrank : Module.finrank ℤ L ≤ d) :
    StrictAntiOn (fun l : ℝ ↦ latticeEnergy ρ (l • L)) (Set.Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  have h1_pos : 0 < l₁ := hl₁
  have h2_pos : 0 < l₂ := hl₂
  dsimp only
  rw [latticeEnergy_smul_lattice ρ L h1_pos.ne', latticeEnergy_smul_lattice ρ L h2_pos.ne',
    abs_of_pos h1_pos, abs_of_pos h2_pos, latticeEnergy_def, latticeEnergy_def]
  have hs1 := summable_latticeEnergy_smul hρ.hasRadialDecay hrank h1_pos
  have hs2 := summable_latticeEnergy_smul hρ.hasRadialDecay hrank h2_pos
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : L)
  refine hs2.tsum_lt_tsum (fun q ↦ (hanti ?_ ?_ ?_).le) (i := ⟨q₀, hq₀⟩) (hanti ?_ ?_ ?_) hs1
  · exact mul_pos h1_pos (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0))
  · exact mul_pos h2_pos (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0))
  · exact mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0))
  · exact mul_pos h1_pos (norm_pos_iff.mpr fun h0 ↦ hq₀ (Subtype.ext h0))
  · exact mul_pos h2_pos (norm_pos_iff.mpr fun h0 ↦ hq₀ (Subtype.ext h0))
  · exact mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr fun h0 ↦ hq₀ (Subtype.ext h0))

/-- If `ρ` has radial decay of dimension `d` and is continuous on `(0, ∞)`, then
`l ↦ latticeEnergy ρ (l • L)` is continuous on `(0, ∞)`. -/
theorem continuousOn_latticeEnergy_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {ρ : ℝ → ℝ} (hρ : HasRadialDecay d ρ) (hcont : ContinuousOn ρ (Set.Ioi 0))
    {L : Submodule ℤ E} [DiscreteTopology L] [Module.Finite ℤ L]
    (hrank : Module.finrank ℤ L ≤ d) :
    ContinuousOn (fun l : ℝ ↦ latticeEnergy ρ (l • L)) (Set.Ioi 0) := by
  intro l₀ hl₀
  have hl₀_pos : 0 < l₀ := hl₀
  let a : ℝ := l₀ / 2
  have ha_pos : 0 < a := half_pos hl₀_pos
  let s : Set ℝ := Set.Icc a (2 * l₀)
  have hs_nhds : s ∈ 𝓝 l₀ := Icc_mem_nhds (half_lt_self hl₀_pos) (lt_two_mul_self hl₀_pos)
  obtain ⟨η, hη, C, hC, R, _, hR⟩ := hasRadialDecay_bound hρ
  let u : {q : L // q ≠ 0} → ℝ := fun q ↦ C * (a * ‖(q.val : E)‖) ^ (-(d : ℝ) - η)
  have hu : Summable u := by
    have hexp : -(d : ℝ) - η < -(Module.finrank ℤ L : ℝ) := by
      have : (Module.finrank ℤ L : ℝ) ≤ d := by exact_mod_cast hrank
      linarith
    have heq : u = fun q : {q : L // q ≠ 0} ↦
        (C * a ^ (-(d : ℝ) - η)) * ‖(q.val : E)‖ ^ (-(d : ℝ) - η) := by
      ext q; simp [u, Real.mul_rpow ha_pos.le (norm_nonneg _), mul_assoc]
    rw [heq]
    exact ((summable_norm_rpow_of_moduleFinite hexp).subtype _).mul_left _
  have hfu : ∀ᶠ q : {q : L // q ≠ 0} in cofinite, ∀ l ∈ s, ‖ρ (l * ‖(q.val : E)‖)‖ ≤ u q := by
    rw [Filter.eventually_cofinite]
    refine ((finite_lattice_norm_le L (R / a)).preimage Subtype.coe_injective.injOn).subset ?_
    intro q hq
    change ‖(q.val : E)‖ ≤ R / a
    by_contra! hlt
    rw [Set.mem_ofPred_eq, not_forall] at hq
    obtain ⟨l, hl⟩ := hq
    rw [not_imp] at hl
    obtain ⟨hl_mem, hl_gt⟩ := hl
    have haq_ge_R : R ≤ a * ‖(q.val : E)‖ := ((div_lt_iff₀' ha_pos).mp hlt).le
    have hbd := hR (l * ‖(q.val : E)‖)
      (haq_ge_R.trans (mul_le_mul_of_nonneg_right hl_mem.1 (norm_nonneg _)))
    have haq_pos : 0 < a * ‖(q.val : E)‖ :=
      mul_pos ha_pos (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0))
    have hpow_le := Real.rpow_le_rpow_of_nonpos haq_pos
      (mul_le_mul_of_nonneg_right hl_mem.1 (norm_nonneg _)) (by linarith : -(d : ℝ) - η ≤ 0)
    linarith [hbd.trans (mul_le_mul_of_nonneg_left hpow_le hC.le)]
  have hcont_sum : ContinuousOn (fun l : ℝ ↦ ∑' q : {q : L // q ≠ 0}, ρ (l * ‖(q.val : E)‖)) s := by
    refine (tendstoUniformlyOn_tsum_of_cofinite_eventually hu hfu).continuousOn
      (Frequently.of_forall fun t ↦ continuousOn_finsetSum t fun q _ ↦ ?_)
    exact hcont.comp (continuousOn_id.mul continuousOn_const) fun l hl ↦
      mul_pos (ha_pos.trans_le hl.1) (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0))
  have heq : (fun l : ℝ ↦ latticeEnergy ρ (l • L)) =ᶠ[𝓝 l₀]
      fun l : ℝ ↦ ∑' q : {q : L // q ≠ 0}, ρ (l * ‖(q.val : E)‖) := by
    filter_upwards [Ioi_mem_nhds hl₀_pos] with l hl
    rw [latticeEnergy_smul_lattice ρ L hl.ne', abs_of_pos hl, latticeEnergy_def]
  exact ((hcont_sum.continuousAt hs_nhds).congr heq.symm).continuousWithinAt

/-- As `l → ∞`, the scaled lattice energy `latticeEnergy ρ (l • L)` tends to `0`. -/
theorem tendsto_latticeEnergy_smul_atTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {ρ : ℝ → ℝ} (hρ : HasRadialDecay d ρ)
    {L : Submodule ℤ E} [DiscreteTopology L] [Module.Finite ℤ L]
    (hrank : Module.finrank ℤ L ≤ d) :
    Tendsto (fun l : ℝ ↦ latticeEnergy ρ (l • L)) atTop (𝓝 0) := by
  obtain ⟨η, hη, C, hC, R, _, hR⟩ := hasRadialDecay_bound hρ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_singleton_iff.mp (isOpen_discrete ({0} : Set L))
  have hnorm_ge (q : {q : L // q ≠ 0}) : δ ≤ ‖(q.val : E)‖ := by
    by_contra! h; exact q.property (hδ q.val (by simpa [dist_eq_norm] using h))
  let bound : {q : L // q ≠ 0} → ℝ := fun q ↦ C * ‖(q.val : E)‖ ^ (-(d : ℝ) - η)
  have h_sum : Summable bound := by
    have hexp : -(d : ℝ) - η < -(Module.finrank ℤ L : ℝ) := by
      have : (Module.finrank ℤ L : ℝ) ≤ d := by exact_mod_cast hrank
      linarith
    exact ((summable_norm_rpow_of_moduleFinite hexp).subtype _).mul_left C
  have hab (q : {q : L // q ≠ 0}) : Tendsto (fun l : ℝ ↦ ρ (l * ‖(q.val : E)‖)) atTop (𝓝 0) :=
    hρ.tendsto_atTop_zero.comp
      (tendsto_id.atTop_mul_const (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0)))
  have h_bound : ∀ᶠ l : ℝ in atTop, ∀ q : {q : L // q ≠ 0},
      ‖ρ (l * ‖(q.val : E)‖)‖ ≤ bound q := by
    filter_upwards [eventually_ge_atTop (max 1 (R / δ))] with l hl q
    have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
    have hlRδ : R / δ ≤ l := (le_max_right _ _).trans hl
    have hlq_ge_R : R ≤ l * ‖(q.val : E)‖ :=
      calc R = (R / δ) * δ := (div_mul_cancel₀ _ hδ_pos.ne').symm
        _ ≤ l * δ := mul_le_mul_of_nonneg_right hlRδ hδ_pos.le
        _ ≤ l * ‖(q.val : E)‖ := mul_le_mul_of_nonneg_left (hnorm_ge q) (zero_le_one.trans hl1)
    have hq_pos : 0 < ‖(q.val : E)‖ := norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0)
    have hpow_le : (l * ‖(q.val : E)‖) ^ (-(d : ℝ) - η) ≤ ‖(q.val : E)‖ ^ (-(d : ℝ) - η) :=
      Real.rpow_le_rpow_of_nonpos hq_pos (le_mul_of_one_le_left hq_pos.le hl1) (by linarith)
    exact (hR (l * ‖(q.val : E)‖) hlq_ge_R).trans (mul_le_mul_of_nonneg_left hpow_le hC.le)
  have htsum : Tendsto (fun l : ℝ ↦ ∑' q : {q : L // q ≠ 0}, ρ (l * ‖(q.val : E)‖))
      atTop (𝓝 (∑' _ : {q : L // q ≠ 0}, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence h_sum hab h_bound
  rw [tsum_zero] at htsum
  refine htsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  rw [latticeEnergy_smul_lattice ρ L hl.ne', abs_of_pos hl, latticeEnergy_def]

/-- As `l → 0⁺`, for a nonnegative strictly decreasing radial-decay profile and a nontrivial
discrete finite-rank lattice `L`, the scaled energy `latticeEnergy ρ (l • L)` tends to `+∞`. -/
theorem tendsto_latticeEnergy_smul_nhdsGT_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {ρ : ℝ → ℝ} (hρ : HasNonnegRadialDecay d ρ)
    (hanti : StrictAntiOn ρ (Set.Ioi 0)) {L : Submodule ℤ E} [DiscreteTopology L]
    [Module.Finite ℤ L] [Nontrivial L] (hrank : Module.finrank ℤ L ≤ d) :
    Tendsto (fun l : ℝ ↦ latticeEnergy ρ (l • L)) (𝓝[>] 0) atTop := by
  have hρ1_pos : 0 < ρ 1 :=
    (hρ.nonneg (by norm_num : (0 : ℝ) < 2)).trans_lt
      (hanti (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : L)
  have hq₀E : (q₀ : E) ≠ 0 := fun h0 ↦ hq₀ (Subtype.ext h0)
  have hq₀_pos : 0 < ‖(q₀ : E)‖ := norm_pos_iff.mpr hq₀E
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ρ 1)
  let N' := max N 1
  have hMN' : M ≤ (N' : ℝ) * ρ 1 :=
    ((div_lt_iff₀ hρ1_pos).mp hN).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left N 1) hρ1_pos.le)
  let f : ℕ → {q : L // q ≠ 0} := fun k ↦
    ⟨((k + 1 : ℕ) : ℤ) • q₀, fun h0 ↦ by
      have h1 : (((k + 1 : ℕ) : ℝ) • (q₀ : E)) = 0 := by
        have hv : (((k + 1 : ℕ) : ℤ) • (q₀ : E)) = 0 := congr_arg (fun x : L ↦ (x : E)) h0
        rwa [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at hv
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) ((smul_eq_zero.mp h1).resolve_right hq₀E)⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk
    have hv : (((k₁ + 1 : ℕ) : ℤ) • (q₀ : E)) = (((k₂ + 1 : ℕ) : ℤ) • (q₀ : E)) :=
      congr_arg (fun x : {q : L // q ≠ 0} ↦ (x.val : E)) hk
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
      Int.cast_natCast, Int.cast_natCast] at hv
    exact Nat.succ.inj (Nat.cast_injective (smul_left_injective ℝ hq₀E hv))
  let S : Finset {q : L // q ≠ 0} := (Finset.range N').map ⟨f, hf_inj⟩
  have hS_card : S.card = N' := by simp [S]
  have hN'_pos : (0 : ℝ) < N' := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  let l₀ : ℝ := ((N' : ℝ) * ‖(q₀ : E)‖)⁻¹
  have hl₀_pos : 0 < l₀ := inv_pos.mpr (mul_pos hN'_pos hq₀_pos)
  filter_upwards [Ioo_mem_nhdsGT hl₀_pos] with l hl
  have hl_pos : 0 < l := hl.1
  rw [latticeEnergy_smul_lattice ρ L hl_pos.ne', abs_of_pos hl_pos, latticeEnergy_def]
  have hsum := summable_latticeEnergy_smul hρ.hasRadialDecay hrank hl_pos
  have hS_le : ∑ q ∈ S, ρ (l * ‖(q.val : E)‖) ≤
      ∑' q : {q : L // q ≠ 0}, ρ (l * ‖(q.val : E)‖) :=
    hsum.sum_le_tsum S fun q _ ↦
      hρ.nonneg (mul_pos hl_pos (norm_pos_iff.mpr fun h0 ↦ q.property (Subtype.ext h0)))
  have hterm_ge : ∑ q ∈ S, ρ 1 ≤ ∑ q ∈ S, ρ (l * ‖(q.val : E)‖) := by
    refine Finset.sum_le_sum fun q hqS ↦ ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hqS
    have hk_lt : k < N' := Finset.mem_range.mp hk
    have hnorm_f : ‖((f k).val : E)‖ = ((k + 1 : ℕ) : ℝ) * ‖(q₀ : E)‖ := by
      have hcast : ((f k).val : E) = ((k + 1 : ℕ) : ℝ) • (q₀ : E) := by
        change (((k + 1 : ℕ) : ℤ) • (q₀ : E)) = _
        rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
      rw [hcast, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hl_mul_pos : 0 < l * ‖((f k).val : E)‖ :=
      mul_pos hl_pos (norm_pos_iff.mpr fun h0 ↦ (f k).property (Subtype.ext h0))
    have hl_mul_le : l * ‖((f k).val : E)‖ ≤ 1 := by
      rw [hnorm_f]
      calc l * (((k + 1 : ℕ) : ℝ) * ‖(q₀ : E)‖)
          ≤ l₀ * ((N' : ℝ) * ‖(q₀ : E)‖) := by
            gcongr
            · exact hl.2.le
            · exact_mod_cast hk_lt
        _ = 1 := inv_mul_cancel₀ (mul_pos hN'_pos hq₀_pos).ne'
    exact hanti.antitoneOn hl_mul_pos (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hl_mul_le
  have hS_sum : ∑ _ ∈ S, ρ 1 = (N' : ℝ) * ρ 1 := by
    rw [Finset.sum_const, hS_card, nsmul_eq_mul]
  exact hMN'.trans ((hS_sum ▸ hterm_ge).trans hS_le)

end LatticeEnergy

end ZLattice

end
