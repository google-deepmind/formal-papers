module

public import PaperLib.Analysis.ModularSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Modular Quasi-Contractions, Khamsi's Fixed-Point Theorem, and Weighted Function-Space Modulars

This module develops fixed-point theory for nonlinear self-maps in Nakano–Musielak modular spaces
without convexity or the `Δ_2` doubling condition, together with Sadeghi's Luxemburg-type weighted
function-space modular lifting modular structure to spaces of maps `X → ρ.space`.

## Main declarations

* `FunctionModular.orbitDiam`, `FunctionModular.tailOrbitDiam`,
  `FunctionModular.le_orbitDiam`, `FunctionModular.tailOrbitDiam_zero`,
  `FunctionModular.tailOrbitDiam_antitone`: modular orbit diameter and tail orbit diameters of
  Picard iterates in `ℝ≥0∞`.
* `FunctionModular.IsQuasiContractionOn`, `FunctionModular.IsStrictContractionOn`,
  `FunctionModular.IsStrictContractionOn.isQuasiContractionOn`: modular Ćirić-type
  quasi-contractions and strict contractions on subsets `C ⊆ Y`.
* `FunctionModular.tailOrbitDiam_succ_le`,
  `FunctionModular.tailOrbitDiam_le_pow_mul_orbitDiam`,
  `FunctionModular.isCauchySeq_iterate_of_isQuasiContractionOn`: geometric contraction of tail
  orbit diameters and the modular Cauchy property of Picard iterates.
* `FunctionModular.exists_tendsto_of_isQuasiContractionOn`,
  `FunctionModular.iterate_sub_tendsto_le_of_isQuasiContractionOn`,
  `FunctionModular.isFixedPt_of_tendsto_isQuasiContractionOn`,
  `FunctionModular.eq_of_isFixedPt_isQuasiContractionOn`,
  `FunctionModular.khamsi_quasiContraction_fixedPoint`,
  `FunctionModular.khamsi_quasiContraction_fixedPoint_of_hasGlobalFatou`,
  `FunctionModular.khamsi_quasiContraction_fixedPoint_restrictSpace`,
  `FunctionModular.khamsi_quasiContraction_fixedPoint_subtype`: Khamsi's modular quasi-contraction
  fixed-point theorem on `ρ.space`, under `HasGlobalFatou`, on `ρ.restrictSpace`, and for subtype
  self-maps `T : C → C`.
* `FunctionModular.strictContraction_fixedPoint`,
  `FunctionModular.strictContraction_fixedPoint_of_hasGlobalFatou`,
  `FunctionModular.strictContraction_fixedPoint_restrictSpace`: modular strict contraction
  fixed-point theorem bypassing auxiliary finiteness assumptions at the limit.
* `FunctionModular.mem_space_of_tendsto`: sequential `ρ`-closedness of `ρ.space` for arbitrary
  function modulars (without convexity).
* `FunctionModular.weightedFunModular`, `FunctionModular.weightedFunModular_le_ofReal_iff`,
  `FunctionModular.map_le_weightedFunModular_mul`,
  `FunctionModular.instIsConvexWeightedFunModular`,
  `FunctionModular.hasGlobalFatou_weightedFunModular`,
  `FunctionModular.hasFatouProperty_weightedFunModular`,
  `FunctionModular.isComplete_univ_weightedFunModular`,
  `FunctionModular.isCompleteSpace_weightedFunModular`: Sadeghi's Luxemburg-type weighted
  function-space modular on `X → ρ.space` and preservation of convexity, the Fatou property, and
  completeness.

## References

* Abderrahman Baza, Mohamed Rossafi, *On the stability of radical functional equation in modular
  space*, arXiv:2408.10225 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace FunctionModular

/-! ### Modular Orbit Diameters, Quasi-Contractions, and Strict Contractions -/

section OrbitAndContractions

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- The modular orbit diameter `⨆ (m n : ℕ), ρ (T^[n] x - T^[m] x)` of the Picard orbit of `x`
under `T` in `ℝ≥0∞`. -/
noncomputable def orbitDiam (ρ : FunctionModular 𝕜 Y) (T : Y → Y) (x : Y) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (n : ℕ), ρ (T^[n] x - T^[m] x)

/-- Definitional unfolding of `FunctionModular.orbitDiam`. -/
theorem orbitDiam_def (ρ : FunctionModular 𝕜 Y) (T : Y → Y) (x : Y) :
    ρ.orbitDiam T x = ⨆ (m : ℕ) (n : ℕ), ρ (T^[n] x - T^[m] x) := rfl

/-- Every pairwise modular difference along the Picard orbit is bounded by `ρ.orbitDiam T x`. -/
theorem le_orbitDiam (ρ : FunctionModular 𝕜 Y) (T : Y → Y) (x : Y) (m n : ℕ) :
    ρ (T^[n] x - T^[m] x) ≤ ρ.orbitDiam T x :=
  le_iSup₂ (f := fun m n ↦ ρ (T^[n] x - T^[m] x)) m n

/-- Upper-bound characterization of `FunctionModular.orbitDiam`. -/
theorem orbitDiam_le_iff {ρ : FunctionModular 𝕜 Y} {T : Y → Y} {x : Y} {c : ℝ≥0∞} :
    ρ.orbitDiam T x ≤ c ↔ ∀ m n : ℕ, ρ (T^[n] x - T^[m] x) ≤ c := by simp [orbitDiam_def]

/-- The `k`-th modular tail orbit diameter `⨆ (m ≥ k) (n ≥ k), ρ (T^[n] x - T^[m] x)` in `ℝ≥0∞`. -/
noncomputable def tailOrbitDiam (ρ : FunctionModular 𝕜 Y) (T : Y → Y) (x : Y) (k : ℕ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (_ : k ≤ m) (n : ℕ) (_ : k ≤ n), ρ (T^[n] x - T^[m] x)

/-- Definitional unfolding of `FunctionModular.tailOrbitDiam`. -/
theorem tailOrbitDiam_def (ρ : FunctionModular 𝕜 Y) (T : Y → Y) (x : Y) (k : ℕ) :
    ρ.tailOrbitDiam T x k = ⨆ (m : ℕ) (_ : k ≤ m) (n : ℕ) (_ : k ≤ n), ρ (T^[n] x - T^[m] x) := rfl

/-- Pairwise modular differences at indices `m, n ≥ k` are bounded by `ρ.tailOrbitDiam T x k`. -/
theorem le_tailOrbitDiam {ρ : FunctionModular 𝕜 Y} {T : Y → Y} {x : Y} {k m n : ℕ}
    (hm : k ≤ m) (hn : k ≤ n) : ρ (T^[n] x - T^[m] x) ≤ ρ.tailOrbitDiam T x k := by
  rw [tailOrbitDiam_def]
  exact (le_iSup₂ (f := fun n (_ : k ≤ n) ↦ ρ (T^[n] x - T^[m] x)) n hn).trans
    (le_iSup₂ (f := fun m (_ : k ≤ m) ↦ ⨆ (n : ℕ) (_ : k ≤ n), ρ (T^[n] x - T^[m] x)) m hm)

/-- Upper-bound characterization of `FunctionModular.tailOrbitDiam`. -/
theorem tailOrbitDiam_le_iff {ρ : FunctionModular 𝕜 Y} {T : Y → Y} {x : Y} {k : ℕ} {c : ℝ≥0∞} :
    ρ.tailOrbitDiam T x k ≤ c ↔ ∀ m ≥ k, ∀ n ≥ k, ρ (T^[n] x - T^[m] x) ≤ c := by
  simp [tailOrbitDiam_def]

/-- At index `0`, the tail orbit diameter coincides with the full modular orbit diameter. -/
@[simp, grind =] theorem tailOrbitDiam_zero (ρ : FunctionModular 𝕜 Y) (T : Y → Y) (x : Y) :
    ρ.tailOrbitDiam T x 0 = ρ.orbitDiam T x := by simp [tailOrbitDiam_def, orbitDiam_def]

/-- The tail orbit diameter `k ↦ ρ.tailOrbitDiam T x k` is antitone in `k`. -/
theorem tailOrbitDiam_antitone (ρ : FunctionModular 𝕜 Y) (T : Y → Y) (x : Y) :
    Antitone (ρ.tailOrbitDiam T x) := fun _ _ hkl ↦
  tailOrbitDiam_le_iff.2 fun _ hm _ hn ↦ le_tailOrbitDiam (hkl.trans hm) (hkl.trans hn)

/-- Every tail orbit diameter is bounded above by the full modular orbit diameter. -/
theorem tailOrbitDiam_le_orbitDiam (ρ : FunctionModular 𝕜 Y) (T : Y → Y) (x : Y) (k : ℕ) :
    ρ.tailOrbitDiam T x k ≤ ρ.orbitDiam T x :=
  (ρ.tailOrbitDiam_antitone T x (Nat.zero_le k)).trans_eq (ρ.tailOrbitDiam_zero T x)

/-- Ćirić-type modular quasi-contraction condition on `C ⊆ Y` with constant `K : ℝ`: for all
`x, y ∈ C`, `ρ (T x - T y)` is bounded by `ENNReal.ofReal K` times the maximum of the five modular
distances among `{x, y, T x, T y}`. -/
def IsQuasiContractionOn (ρ : FunctionModular 𝕜 Y) (K : ℝ) (C : Set Y) (T : Y → Y) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C,
    ρ (T x - T y) ≤ ENNReal.ofReal K *
      max (ρ (x - y)) (max (ρ (x - T x)) (max (ρ (y - T y)) (max (ρ (x - T y)) (ρ (y - T x)))))

/-- Definitional unfolding of `FunctionModular.IsQuasiContractionOn`. -/
theorem isQuasiContractionOn_def (ρ : FunctionModular 𝕜 Y) (K : ℝ) (C : Set Y) (T : Y → Y) :
    ρ.IsQuasiContractionOn K C T =
      ∀ x ∈ C, ∀ y ∈ C,
        ρ (T x - T y) ≤ ENNReal.ofReal K *
          max (ρ (x - y))
            (max (ρ (x - T x)) (max (ρ (y - T y)) (max (ρ (x - T y)) (ρ (y - T x))))) := rfl

/-- Logical equivalence unfolding `FunctionModular.IsQuasiContractionOn`. -/
theorem isQuasiContractionOn_iff (ρ : FunctionModular 𝕜 Y) {K : ℝ} {C : Set Y} {T : Y → Y} :
    ρ.IsQuasiContractionOn K C T ↔
      ∀ x ∈ C, ∀ y ∈ C,
        ρ (T x - T y) ≤ ENNReal.ofReal K *
          max (ρ (x - y))
            (max (ρ (x - T x)) (max (ρ (y - T y)) (max (ρ (x - T y)) (ρ (y - T x))))) := Iff.rfl

/-- Applying `IsQuasiContractionOn` to a pair of points `x, y ∈ C`. -/
theorem IsQuasiContractionOn.le {ρ : FunctionModular 𝕜 Y} {K : ℝ} {C : Set Y} {T : Y → Y}
    (h : ρ.IsQuasiContractionOn K C T) {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    ρ (T x - T y) ≤ ENNReal.ofReal K *
      max (ρ (x - y)) (max (ρ (x - T x)) (max (ρ (y - T y)) (max (ρ (x - T y)) (ρ (y - T x))))) :=
  h x hx y hy

/-- Monotonicity of `IsQuasiContractionOn` under shrinking the domain `D ⊆ C`. -/
theorem IsQuasiContractionOn.mono {ρ : FunctionModular 𝕜 Y} {K : ℝ} {C D : Set Y} {T : Y → Y}
    (h : ρ.IsQuasiContractionOn K C T) (hDC : D ⊆ C) : ρ.IsQuasiContractionOn K D T :=
  fun x hx y hy ↦ h x (hDC hx) y (hDC hy)

/-- Modular strict contraction condition on `C ⊆ Y` with constant `K : ℝ`:
`ρ (T x - T y) ≤ ENNReal.ofReal K * ρ (x - y)` for all `x, y ∈ C`. -/
def IsStrictContractionOn (ρ : FunctionModular 𝕜 Y) (K : ℝ) (C : Set Y) (T : Y → Y) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ρ (T x - T y) ≤ ENNReal.ofReal K * ρ (x - y)

/-- Definitional unfolding of `FunctionModular.IsStrictContractionOn`. -/
theorem isStrictContractionOn_def (ρ : FunctionModular 𝕜 Y) (K : ℝ) (C : Set Y) (T : Y → Y) :
    ρ.IsStrictContractionOn K C T =
      ∀ x ∈ C, ∀ y ∈ C, ρ (T x - T y) ≤ ENNReal.ofReal K * ρ (x - y) := rfl

/-- Logical equivalence unfolding `FunctionModular.IsStrictContractionOn`. -/
theorem isStrictContractionOn_iff (ρ : FunctionModular 𝕜 Y) {K : ℝ} {C : Set Y} {T : Y → Y} :
    ρ.IsStrictContractionOn K C T ↔
      ∀ x ∈ C, ∀ y ∈ C, ρ (T x - T y) ≤ ENNReal.ofReal K * ρ (x - y) := Iff.rfl

/-- Applying `IsStrictContractionOn` to a pair of points `x, y ∈ C`. -/
theorem IsStrictContractionOn.le {ρ : FunctionModular 𝕜 Y} {K : ℝ} {C : Set Y} {T : Y → Y}
    (h : ρ.IsStrictContractionOn K C T) {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    ρ (T x - T y) ≤ ENNReal.ofReal K * ρ (x - y) :=
  h x hx y hy

/-- Monotonicity of `IsStrictContractionOn` under shrinking the domain `D ⊆ C`. -/
theorem IsStrictContractionOn.mono {ρ : FunctionModular 𝕜 Y} {K : ℝ} {C D : Set Y} {T : Y → Y}
    (h : ρ.IsStrictContractionOn K C T) (hDC : D ⊆ C) : ρ.IsStrictContractionOn K D T :=
  fun x hx y hy ↦ h x (hDC hx) y (hDC hy)

/-- Every modular strict contraction on `C` with constant `K` is a modular quasi-contraction on `C`
with the same constant `K`. -/
theorem IsStrictContractionOn.isQuasiContractionOn {ρ : FunctionModular 𝕜 Y} {K : ℝ} {C : Set Y}
    {T : Y → Y} (h : ρ.IsStrictContractionOn K C T) : ρ.IsQuasiContractionOn K C T :=
  fun x hx y hy ↦ (h x hx y hy).trans (mul_le_mul_right (le_max_left _ _) _)

end OrbitAndContractions

/-! ### Khamsi's Modular Quasi-Contraction Fixed-Point Theorem -/

section KhamsiFixedPoint

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- One-step contraction of modular tail orbit diameters for a `ρ`-quasi-contraction preserving
`C`: `ρ.tailOrbitDiam T x (k + 1) ≤ ENNReal.ofReal K * ρ.tailOrbitDiam T x k`. -/
theorem tailOrbitDiam_succ_le {ρ : FunctionModular 𝕜 Y} {K : ℝ} {C : Set Y} {T : Y → Y} {x : Y}
    (hT : Set.MapsTo T C C) (hx : x ∈ C) (hq : ρ.IsQuasiContractionOn K C T)
    (k : ℕ) : ρ.tailOrbitDiam T x (k + 1) ≤ ENNReal.ofReal K * ρ.tailOrbitDiam T x k := by
  refine tailOrbitDiam_le_iff.2 fun m hm n hn ↦ ?_
  cases m with
  | zero => omega
  | succ p =>
    cases n with
    | zero => omega
    | succ q =>
      have hp : k ≤ p := by omega
      have hq' : k ≤ q := by omega
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (hq.le ((hT.iterate q) hx) ((hT.iterate p) hx)).trans (mul_le_mul_right ?_ _)
      refine max_le (le_tailOrbitDiam hp hq') (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
      · rw [← Function.iterate_succ_apply' T]; exact le_tailOrbitDiam (hq'.trans q.le_succ) hq'
      · rw [← Function.iterate_succ_apply' T]; exact le_tailOrbitDiam (hp.trans p.le_succ) hp
      · rw [← Function.iterate_succ_apply' T]; exact le_tailOrbitDiam (hp.trans p.le_succ) hq'
      · rw [← Function.iterate_succ_apply' T]; exact le_tailOrbitDiam (hq'.trans q.le_succ) hp

/-- Geometric decay of modular tail orbit diameters:
`ρ.tailOrbitDiam T x k ≤ (ENNReal.ofReal K) ^ k * ρ.orbitDiam T x`. -/
theorem tailOrbitDiam_le_pow_mul_orbitDiam {ρ : FunctionModular 𝕜 Y} {K : ℝ} {C : Set Y}
    {T : Y → Y} {x : Y} (hT : Set.MapsTo T C C) (hx : x ∈ C)
    (hq : ρ.IsQuasiContractionOn K C T) (k : ℕ) :
    ρ.tailOrbitDiam T x k ≤ (ENNReal.ofReal K) ^ k * ρ.orbitDiam T x := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact (tailOrbitDiam_succ_le hT hx hq k).trans
      ((mul_le_mul_right ih _).trans_eq (by rw [← mul_assoc, ← pow_succ']))

/-- If `T` is a modular quasi-contraction on `C` with `0 ≤ K < 1` and `x ∈ C` has finite modular
orbit diameter, then the Picard orbit `n ↦ T^[n] x` is `ρ`-Cauchy. -/
theorem isCauchySeq_iterate_of_isQuasiContractionOn {ρ : FunctionModular 𝕜 Y} {K : ℝ} {C : Set Y}
    {T : Y → Y} {x : Y} (hT : Set.MapsTo T C C) (hx : x ∈ C) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hq : ρ.IsQuasiContractionOn K C T) (hDiam : ρ.orbitDiam T x < ⊤) :
    ρ.IsCauchySeq (fun n ↦ T^[n] x) := by
  rw [ρ.isCauchySeq_iff]
  intro ε hε
  have hKlt : ENNReal.ofReal K < 1 :=
    ENNReal.ofReal_eq_coe_nnreal hK0 ▸ ENNReal.coe_lt_one_iff.2 (NNReal.coe_lt_coe.1 hK1)
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x)
      Filter.atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hKlt) (Or.inr hDiam.ne)
  obtain ⟨N, hN⟩ := (hpow.eventually (Iio_mem_nhds hε)).exists
  exact ⟨N, fun m hm n hn ↦ (le_tailOrbitDiam hm hn).trans_lt
    ((tailOrbitDiam_le_pow_mul_orbitDiam hT hx hq N).trans_lt hN)⟩

/-- On a `ρ`-complete invariant subset `C`, the Picard orbit of any `x ∈ C` with finite modular
orbit diameter under a quasi-contraction (`0 ≤ K < 1`) `ρ`-converges to a unique limit `ω ∈ C`. -/
theorem exists_tendsto_of_isQuasiContractionOn {ρ : FunctionModular 𝕜 Y} {K : ℝ} {C : Set Y}
    {T : Y → Y} {x : Y} (hC : ρ.IsComplete C) (hT : Set.MapsTo T C C) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hq : ρ.IsQuasiContractionOn K C T) (hx : x ∈ C) (hDiam : ρ.orbitDiam T x < ⊤) :
    ∃! ω, ω ∈ C ∧ ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω := by
  have hcauchy := isCauchySeq_iterate_of_isQuasiContractionOn hT hx hK0 hK1 hq hDiam
  obtain ⟨ω, hωC, hωlim⟩ := (ρ.isComplete_iff.1 hC) (fun n ↦ T^[n] x)
    (fun n ↦ (hT.iterate n) hx) hcauchy
  exact ⟨ω, ⟨hωC, hωlim⟩, fun ω' ⟨_, hω'lim⟩ ↦ ρ.tendsto_unique hω'lim hωlim⟩

/-- Private Fatou helper unified across a `𝕜`-submodule `S` (`ρ.space` or `⊤`): bounds
`ρ (T^[n] x - ω)` by `ρ.tailOrbitDiam T x n`. -/
private lemma iterate_sub_tendsto_le_tailOrbitDiam_aux {ρ : FunctionModular 𝕜 Y}
    (S : Submodule 𝕜 Y)
    (hFatou : ∀ u : ℕ → Y, ∀ z : Y, (∀ n, u n ∈ S) → z ∈ S →
      ρ.Tendsto u Filter.atTop z → ρ z ≤ Filter.liminf (fun n ↦ ρ (u n)) Filter.atTop)
    {C : Set Y} {T : Y → Y} {x ω : Y} (hCS : C ⊆ S) (hT : Set.MapsTo T C C)
    (hx : x ∈ C) (hω : ω ∈ C) (hlim : ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω) (n : ℕ) :
    ρ (T^[n] x - ω) ≤ ρ.tailOrbitDiam T x n := by
  have hsub_lim : ρ.Tendsto (fun m ↦ T^[n] x - T^[m] x) Filter.atTop (T^[n] x - ω) := by
    rw [ρ.tendsto_iff] at hlim ⊢
    refine hlim.congr fun m ↦ ?_
    rw [sub_sub_sub_cancel_left, ρ.map_sub_rev]
  refine (hFatou (fun m ↦ T^[n] x - T^[m] x) (T^[n] x - ω)
    (fun m ↦ S.sub_mem (hCS ((hT.iterate n) hx)) (hCS ((hT.iterate m) hx)))
    (S.sub_mem (hCS ((hT.iterate n) hx)) (hCS hω)) hsub_lim).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
  exact Filter.eventually_atTop.2 ⟨n, fun m hm ↦ by
    rw [ρ.map_sub_rev]; exact le_tailOrbitDiam le_rfl hm⟩

/-- Quantitative modular error bound along the Picard orbit under `HasFatouProperty` on `ρ.space`:
`ρ (T^[n] x - ω) ≤ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x`. -/
theorem iterate_sub_tendsto_le_of_isQuasiContractionOn {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set Y} {T : Y → Y} {x ω : Y} (hF : ρ.HasFatouProperty)
    (hCspace : C ⊆ ρ.space) (hT : Set.MapsTo T C C)
    (hq : ρ.IsQuasiContractionOn K C T) (hx : x ∈ C) (hω : ω ∈ C)
    (hlim : ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω) (n : ℕ) :
    ρ (T^[n] x - ω) ≤ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x :=
  (iterate_sub_tendsto_le_tailOrbitDiam_aux ρ.space (ρ.hasFatouProperty_iff.1 hF)
    hCspace hT hx hω hlim n).trans (tailOrbitDiam_le_pow_mul_orbitDiam hT hx hq n)

/-- Quantitative modular error bound along the Picard orbit under `HasGlobalFatou`. -/
theorem iterate_sub_tendsto_le_of_hasGlobalFatou {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set Y} {T : Y → Y} {x ω : Y} (hF : ρ.HasGlobalFatou)
    (hT : Set.MapsTo T C C) (hq : ρ.IsQuasiContractionOn K C T)
    (hx : x ∈ C) (hω : ω ∈ C) (hlim : ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω) (n : ℕ) :
    ρ (T^[n] x - ω) ≤ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x :=
  (iterate_sub_tendsto_le_tailOrbitDiam_aux ⊤ (fun u z _ _ ht ↦ ρ.hasGlobalFatou_iff.1 hF u z ht)
    (Set.subset_univ C) hT hx hω hlim n).trans (tailOrbitDiam_le_pow_mul_orbitDiam hT hx hq n)

/-- Cancellation helper: `u ≤ r * u` with `r < 1` and `u < ⊤` forces `u = 0` in `ℝ≥0∞`. -/
private lemma eq_zero_of_le_mul_of_lt_one {r u : ℝ≥0∞} (hr : r < 1) (hu : u < ⊤)
    (hle : u ≤ r * u) : u = 0 := by
  by_contra hu0
  have hlt : u * r < u * 1 := ENNReal.mul_lt_mul_right hu0 hu.ne hr
  rw [mul_comm u r, mul_one] at hlt
  exact hlt.not_ge hle

/-- Private fixed-point verification unified across a `𝕜`-submodule `S` (`ρ.space` or `⊤`). -/
private lemma isFixedPt_of_tendsto_isQuasiContractionOn_aux {ρ : FunctionModular 𝕜 Y}
    (S : Submodule 𝕜 Y)
    (hFatou : ∀ u : ℕ → Y, ∀ z : Y, (∀ n, u n ∈ S) → z ∈ S →
      ρ.Tendsto u Filter.atTop z → ρ z ≤ Filter.liminf (fun n ↦ ρ (u n)) Filter.atTop)
    {K : ℝ} {C : Set Y} {T : Y → Y} {x ω : Y} (hCS : C ⊆ S) (hT : Set.MapsTo T C C)
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hq : ρ.IsQuasiContractionOn K C T)
    (hx : x ∈ C) (hω : ω ∈ C) (hDiam : ρ.orbitDiam T x < ⊤)
    (hlim : ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω)
    (hωT : ρ (ω - T ω) < ⊤) (hxT : ρ (x - T ω) < ⊤) : T ω = ω := by
  have hKlt : ENNReal.ofReal K < 1 :=
    ENNReal.ofReal_eq_coe_nnreal hK0 ▸ ENNReal.coe_lt_one_iff.2 (NNReal.coe_lt_coe.1 hK1)
  have hKle1 : ENNReal.ofReal K ≤ 1 := hKlt.le
  let a : ℕ → ℝ≥0∞ := fun n ↦ ρ (T^[n] x - T ω)
  let ε : ℕ → ℝ≥0∞ := fun n ↦
    max (ρ (T^[n] x - ω)) (max (ρ (T^[n] x - T^[n + 1] x)) (ρ (ω - T^[n + 1] x)))
  have hstep (n : ℕ) : a (n + 1) ≤ ENNReal.ofReal K * max (ε n) (max (ρ (ω - T ω)) (a n)) := by
    dsimp only [a]
    rw [Function.iterate_succ_apply']
    refine (hq.le ((hT.iterate n) hx) hω).trans (mul_le_mul_right ?_ _)
    refine max_le ((le_max_left _ _).trans (le_max_left _ _))
      (max_le ?_ (max_le ((le_max_left _ _).trans (le_max_right _ _))
        (max_le ((le_max_right _ _).trans (le_max_right _ _)) ?_)))
    · rw [← Function.iterate_succ_apply' T]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    · rw [← Function.iterate_succ_apply' T]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have htail_ω (n : ℕ) : ρ (T^[n] x - ω) ≤ ρ.tailOrbitDiam T x n :=
    iterate_sub_tendsto_le_tailOrbitDiam_aux S hFatou hCS hT hx hω hlim n
  have hε_le (n : ℕ) : ε n ≤ ρ.orbitDiam T x := by
    refine max_le ((htail_ω n).trans (ρ.tailOrbitDiam_le_orbitDiam T x n)) (max_le ?_ ?_)
    · exact ρ.le_orbitDiam T x (n + 1) n
    · rw [ρ.map_sub_rev]
      exact (htail_ω (n + 1)).trans (ρ.tailOrbitDiam_le_orbitDiam T x (n + 1))
  have hε_lim : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x)
        Filter.atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hKlt) (Or.inr hDiam.ne)
    have hmid : Filter.Tendsto (fun n ↦ ρ (T^[n] x - T^[n + 1] x)) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ ↦ bot_le) fun n ↦
        (le_tailOrbitDiam (Nat.le_succ n) le_rfl).trans
          (tailOrbitDiam_le_pow_mul_orbitDiam hT hx hq n)
    have hlim' := ρ.tendsto_iff.1 hlim
    have hlim_succ : Filter.Tendsto (fun n ↦ ρ (ω - T^[n + 1] x)) Filter.atTop (𝓝 0) := by
      refine (hlim'.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      exact ρ.map_sub_rev (T^[n + 1] x) ω
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim'.add (hmid.add hlim_succ)) (fun _ ↦ bot_le) fun n ↦ ?_
    exact max_le le_self_add
      ((max_le le_self_add le_add_self).trans le_add_self)
  set M : ℝ≥0∞ := max (a 0) (max (ρ.orbitDiam T x) (ρ (ω - T ω)))
  have hM_lt : M < ⊤ := max_lt hxT (max_lt hDiam hωT)
  have ha_le (n : ℕ) : a n ≤ M := by
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have vmax : max (ε n) (max (ρ (ω - T ω)) (a n)) ≤ M :=
        max_le ((hε_le n).trans ((le_max_left _ _).trans (le_max_right _ _)))
          (max_le ((le_max_right _ _).trans (le_max_right _ _)) ih)
      calc
        a (n + 1) ≤ ENNReal.ofReal K * max (ε n) (max (ρ (ω - T ω)) (a n)) := hstep n
        _ ≤ 1 * M := mul_le_mul hKle1 vmax bot_le bot_le
        _ = M := one_mul M
  let v : ℕ → ℝ≥0∞ := fun n ↦ max (ε n) (max (ρ (ω - T ω)) (a n))
  have hv_le (n : ℕ) : v n ≤ M :=
    max_le ((hε_le n).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (max_le ((le_max_right _ _).trans (le_max_right _ _)) (ha_le n))
  have hv_lt : Filter.limsup v Filter.atTop < ⊤ :=
    (Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hv_le)).trans_lt hM_lt
  set L : ℝ≥0∞ := Filter.limsup a Filter.atTop
  have hL_lt : L < ⊤ :=
    (Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall ha_le)).trans_lt hM_lt
  have hL_rec : L ≤ ENNReal.ofReal K * max (ρ (ω - T ω)) L := by
    have hv_eq : Filter.limsup v Filter.atTop = max (ρ (ω - T ω)) L := by
      have hv1 : Filter.limsup v Filter.atTop =
          max (Filter.limsup ε Filter.atTop)
            (Filter.limsup (fun n ↦ max (ρ (ω - T ω)) (a n)) Filter.atTop) := limsup_max
      rw [hv1, hε_lim.limsup_eq, limsup_max, Filter.limsup_const]
      exact max_eq_right bot_le
    calc
      L = Filter.limsup (fun n ↦ a (n + 1)) Filter.atTop := (Filter.limsup_nat_add a 1).symm
      _ ≤ Filter.limsup (fun n ↦ ENNReal.ofReal K * v n) Filter.atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hstep)
      _ ≤ Filter.limsup (fun _ : ℕ ↦ ENNReal.ofReal K) Filter.atTop *
            Filter.limsup v Filter.atTop :=
        ENNReal.limsup_mul_le' (Or.inr hv_lt.ne)
          (Or.inl (by simp [ENNReal.ofReal_ne_top]))
      _ = ENNReal.ofReal K * max (ρ (ω - T ω)) L := by rw [Filter.limsup_const, hv_eq]
  have hL_le : L ≤ ENNReal.ofReal K * ρ (ω - T ω) := by
    rcases le_total L (ρ (ω - T ω)) with hLω | hωL
    · rwa [max_eq_left hLω] at hL_rec
    · rw [max_eq_right hωL] at hL_rec
      have hL0 : L = 0 := eq_zero_of_le_mul_of_lt_one hKlt hL_lt hL_rec
      simp [hL0]
  have hsub_Tω : ρ.Tendsto (fun n ↦ T^[n] x - T ω) Filter.atTop (ω - T ω) := by
    rw [ρ.tendsto_iff] at hlim ⊢
    exact hlim.congr fun n ↦ by rw [sub_sub_sub_cancel_right]
  have hω_le : ρ (ω - T ω) ≤ ENNReal.ofReal K * ρ (ω - T ω) :=
    ((hFatou (fun n ↦ T^[n] x - T ω) (ω - T ω)
      (fun n ↦ S.sub_mem (hCS ((hT.iterate n) hx)) (hCS (hT hω)))
      (S.sub_mem (hCS hω) (hCS (hT hω))) hsub_Tω).trans Filter.liminf_le_limsup).trans hL_le
  have hzero : ρ (ω - T ω) = 0 := eq_zero_of_le_mul_of_lt_one hKlt hωT hω_le
  exact (sub_eq_zero.1 ((ρ.map_eq_zero_iff (ω - T ω)).1 hzero)).symm

/-- Fixed-point verification for Khamsi's quasi-contraction theorem under `HasFatouProperty`: if
`T^[n] x` `ρ`-converges to `ω ∈ C ⊆ ρ.space` and `ρ (ω - T ω) < ⊤`, `ρ (x - T ω) < ⊤`, then
`T ω = ω`. -/
theorem isFixedPt_of_tendsto_isQuasiContractionOn {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set Y} {T : Y → Y} {x ω : Y} (hF : ρ.HasFatouProperty)
    (hCspace : C ⊆ ρ.space) (hT : Set.MapsTo T C C) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hq : ρ.IsQuasiContractionOn K C T) (hx : x ∈ C) (hω : ω ∈ C)
    (hDiam : ρ.orbitDiam T x < ⊤) (hlim : ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω)
    (hωT : ρ (ω - T ω) < ⊤) (hxT : ρ (x - T ω) < ⊤) : T ω = ω :=
  isFixedPt_of_tendsto_isQuasiContractionOn_aux ρ.space (ρ.hasFatouProperty_iff.1 hF)
    hCspace hT hK0 hK1 hq hx hω hDiam hlim hωT hxT

/-- Fixed-point verification for Khamsi's quasi-contraction theorem under `HasGlobalFatou`, without
requiring `C ⊆ ρ.space`. -/
theorem isFixedPt_of_tendsto_isQuasiContractionOn_of_hasGlobalFatou {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set Y} {T : Y → Y} {x ω : Y} (hF : ρ.HasGlobalFatou)
    (hT : Set.MapsTo T C C) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hq : ρ.IsQuasiContractionOn K C T) (hx : x ∈ C) (hω : ω ∈ C)
    (hDiam : ρ.orbitDiam T x < ⊤) (hlim : ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω)
    (hωT : ρ (ω - T ω) < ⊤) (hxT : ρ (x - T ω) < ⊤) : T ω = ω :=
  isFixedPt_of_tendsto_isQuasiContractionOn_aux ⊤
    (fun u z _ _ ht ↦ ρ.hasGlobalFatou_iff.1 hF u z ht)
    (Set.subset_univ C) hT hK0 hK1 hq hx hω hDiam hlim hωT hxT

/-- Uniqueness of fixed points at finite modular distance for a `ρ`-quasi-contraction with
`K < 1`. -/
theorem eq_of_isFixedPt_isQuasiContractionOn {ρ : FunctionModular 𝕜 Y} {K : ℝ} {C : Set Y}
    {T : Y → Y} {ω ω' : Y} (hK1 : K < 1) (hq : ρ.IsQuasiContractionOn K C T)
    (hω : ω ∈ C) (hω' : ω' ∈ C) (hfω : T ω = ω) (hfω' : T ω' = ω')
    (hfin : ρ (ω - ω') < ⊤) : ω = ω' := by
  have hKlt : ENNReal.ofReal K < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hK1
  have hle := hq.le hω hω'
  rw [hfω, hfω', ρ.map_sub_rev ω' ω] at hle
  simp only [sub_self, ρ.map_zero, max_self, zero_le, max_eq_right] at hle
  exact sub_eq_zero.1 ((ρ.map_eq_zero_iff _).1 (eq_zero_of_le_mul_of_lt_one hKlt hfin hle))

/-- **Khamsi's modular quasi-contraction fixed-point theorem** on `C ⊆ ρ.space` under
`HasFatouProperty`: the Picard orbit of `x ∈ C` with finite modular orbit diameter `ρ`-converges to
a unique `ω ∈ C` with geometric error bound `(ENNReal.ofReal K) ^ n * ρ.orbitDiam T x`, `T ω = ω`
whenever `ρ (ω - T ω) < ⊤` and `ρ (x - T ω) < ⊤`, and `ω` is unique among fixed points in `C` at
finite modular distance. -/
theorem khamsi_quasiContraction_fixedPoint {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set Y} {T : Y → Y} {x : Y} (hF : ρ.HasFatouProperty)
    (hCspace : C ⊆ ρ.space) (hC : ρ.IsComplete C)
    (hT : Set.MapsTo T C C) (hK0 : 0 ≤ K) (hK1 : K < 1) (hq : ρ.IsQuasiContractionOn K C T)
    (hx : x ∈ C) (hDiam : ρ.orbitDiam T x < ⊤) :
    ∃ ω ∈ C,
      ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω ∧
      (∀ ω' : Y, ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω' → ω' = ω) ∧
      (∀ n : ℕ, ρ (T^[n] x - ω) ≤ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x) ∧
      (ρ (ω - T ω) < ⊤ → ρ (x - T ω) < ⊤ → T ω = ω) ∧
      (T ω = ω → ∀ ω' ∈ C, T ω' = ω' → ρ (ω - ω') < ⊤ → ω = ω') := by
  obtain ⟨ω, ⟨hωC, hωlim⟩, _⟩ := exists_tendsto_of_isQuasiContractionOn hC hT hK0 hK1 hq hx hDiam
  exact ⟨ω, hωC, hωlim, fun ω' hω' ↦ ρ.tendsto_unique hω' hωlim,
    iterate_sub_tendsto_le_of_isQuasiContractionOn hF hCspace hT hq hx hωC hωlim,
    fun hωT hxT ↦ isFixedPt_of_tendsto_isQuasiContractionOn hF hCspace hT hK0 hK1 hq hx hωC
      hDiam hωlim hωT hxT,
    fun hfω ω' hω'C hfω' hfin ↦ eq_of_isFixedPt_isQuasiContractionOn hK1 hq hωC hω'C hfω hfω' hfin⟩

/-- Global-Fatou variant of `khamsi_quasiContraction_fixedPoint` on arbitrary `ρ`-complete subsets
`C ⊆ Y` (without requiring `C ⊆ ρ.space`). -/
theorem khamsi_quasiContraction_fixedPoint_of_hasGlobalFatou {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set Y} {T : Y → Y} {x : Y} (hF : ρ.HasGlobalFatou) (hC : ρ.IsComplete C)
    (hT : Set.MapsTo T C C) (hK0 : 0 ≤ K) (hK1 : K < 1) (hq : ρ.IsQuasiContractionOn K C T)
    (hx : x ∈ C) (hDiam : ρ.orbitDiam T x < ⊤) :
    ∃ ω ∈ C,
      ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω ∧
      (∀ ω' : Y, ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω' → ω' = ω) ∧
      (∀ n : ℕ, ρ (T^[n] x - ω) ≤ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x) ∧
      (ρ (ω - T ω) < ⊤ → ρ (x - T ω) < ⊤ → T ω = ω) ∧
      (T ω = ω → ∀ ω' ∈ C, T ω' = ω' → ρ (ω - ω') < ⊤ → ω = ω') := by
  obtain ⟨ω, ⟨hωC, hωlim⟩, _⟩ := exists_tendsto_of_isQuasiContractionOn hC hT hK0 hK1 hq hx hDiam
  exact ⟨ω, hωC, hωlim, fun ω' hω' ↦ ρ.tendsto_unique hω' hωlim,
    iterate_sub_tendsto_le_of_hasGlobalFatou hF hT hq hx hωC hωlim,
    fun hωT hxT ↦ isFixedPt_of_tendsto_isQuasiContractionOn_of_hasGlobalFatou hF hT hK0 hK1 hq
      hx hωC hDiam hωlim hωT hxT,
    fun hfω ω' hω'C hfω' hfin ↦ eq_of_isFixedPt_isQuasiContractionOn hK1 hq hωC hω'C hfω hfω' hfin⟩

/-- Subspace wrapper of `khamsi_quasiContraction_fixedPoint` on `C : Set ρ.space` via
`ρ.restrictSpace`, using `ρ.HasFatouProperty` directly without any ambient inclusion check. -/
theorem khamsi_quasiContraction_fixedPoint_restrictSpace {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set ρ.space} {T : ρ.space → ρ.space} {x : ρ.space} (hF : ρ.HasFatouProperty)
    (hC : ρ.restrictSpace.IsComplete C) (hT : Set.MapsTo T C C) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hq : ρ.restrictSpace.IsQuasiContractionOn K C T) (hx : x ∈ C)
    (hDiam : ρ.restrictSpace.orbitDiam T x < ⊤) :
    ∃ ω ∈ C,
      ρ.restrictSpace.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω ∧
      (∀ ω' : ρ.space, ρ.restrictSpace.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω' → ω' = ω) ∧
      (∀ n : ℕ, ρ.restrictSpace (T^[n] x - ω) ≤
        (ENNReal.ofReal K) ^ n * ρ.restrictSpace.orbitDiam T x) ∧
      (ρ.restrictSpace (ω - T ω) < ⊤ → ρ.restrictSpace (x - T ω) < ⊤ → T ω = ω) ∧
      (T ω = ω → ∀ ω' ∈ C, T ω' = ω' → ρ.restrictSpace (ω - ω') < ⊤ → ω = ω') :=
  khamsi_quasiContraction_fixedPoint_of_hasGlobalFatou (ρ.hasGlobalFatou_restrictSpace_iff.2 hF)
    hC hT hK0 hK1 hq hx hDiam

/-- Subtype self-map wrapper of `khamsi_quasiContraction_fixedPoint` for a map `T : C → C` on
`C ⊆ ρ.space`. -/
theorem khamsi_quasiContraction_fixedPoint_subtype {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set Y} (T : C → C) (x : C) (hF : ρ.HasFatouProperty)
    (hCspace : C ⊆ ρ.space) (hC : ρ.IsComplete C) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hq : ∀ u v : C, ρ ((T u : Y) - (T v : Y)) ≤ ENNReal.ofReal K *
      max (ρ ((u : Y) - (v : Y))) (max (ρ ((u : Y) - (T u : Y)))
        (max (ρ ((v : Y) - (T v : Y)))
          (max (ρ ((u : Y) - (T v : Y))) (ρ ((v : Y) - (T u : Y)))))))
    (hDiam : (⨆ (m : ℕ) (n : ℕ), ρ ((T^[n] x : Y) - (T^[m] x : Y))) < ⊤) :
    ∃ ω : C,
      ρ.Tendsto (fun n ↦ (T^[n] x : Y)) Filter.atTop (ω : Y) ∧
      (∀ ω' : C, ρ.Tendsto (fun n ↦ (T^[n] x : Y)) Filter.atTop (ω' : Y) → ω' = ω) ∧
      (∀ n : ℕ, ρ ((T^[n] x : Y) - (ω : Y)) ≤
        (ENNReal.ofReal K) ^ n * ⨆ (m : ℕ) (n : ℕ), ρ ((T^[n] x : Y) - (T^[m] x : Y))) ∧
      (ρ ((ω : Y) - (T ω : Y)) < ⊤ → ρ ((x : Y) - (T ω : Y)) < ⊤ → T ω = ω) ∧
      (T ω = ω → ∀ ω' : C, T ω' = ω' → ρ ((ω : Y) - (ω' : Y)) < ⊤ → ω = ω') := by
  let T' : Y → Y := Function.extend Subtype.val (fun u : C ↦ (T u : Y)) id
  have hT'_apply (u : C) : T' (u : Y) = (T u : Y) :=
    Subtype.val_injective.extend_apply (fun u : C ↦ (T u : Y)) id u
  have hT'_maps : Set.MapsTo T' C C := fun y hy ↦ by
    simpa only [hT'_apply ⟨y, hy⟩] using (T ⟨y, hy⟩).property
  have hT'_iter (u : C) (n : ℕ) : T'^[n] (u : Y) = (T^[n] u : Y) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hT'_apply]
  have hq' : ρ.IsQuasiContractionOn K C T' := fun y₁ hy₁ y₂ hy₂ ↦ by
    simpa only [hT'_apply ⟨y₁, hy₁⟩, hT'_apply ⟨y₂, hy₂⟩] using hq ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
  have hDiam_eq : ρ.orbitDiam T' (x : Y) =
      ⨆ (m : ℕ) (n : ℕ), ρ ((T^[n] x : Y) - (T^[m] x : Y)) := by
    simp only [orbitDiam_def, hT'_iter x]
  obtain ⟨ω₀, hω₀C, hlim, huniq, herr, hfp, hfp_uniq⟩ :=
    khamsi_quasiContraction_fixedPoint hF hCspace hC hT'_maps hK0 hK1 hq' x.property
      (hDiam_eq.symm ▸ hDiam)
  let ω : C := ⟨ω₀, hω₀C⟩
  refine ⟨ω, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hT'_iter x] using hlim
  · intro ω' hω'
    exact Subtype.ext (huniq (ω' : Y) (by simpa only [hT'_iter x] using hω'))
  · intro n
    simpa only [hT'_iter x, hDiam_eq] using herr n
  · intro hωT hxT
    apply Subtype.ext
    have hT'ω : T' ω₀ = (T ω : Y) := hT'_apply ω
    have hωT' : ρ (ω₀ - T' ω₀) < ⊤ := by rw [hT'ω]; exact hωT
    have hxT' : ρ ((x : Y) - T' ω₀) < ⊤ := by rw [hT'ω]; exact hxT
    exact hT'ω.symm.trans (hfp hωT' hxT')
  · intro hfω ω' hfω' hfin
    apply Subtype.ext
    refine hfp_uniq ?_ ω'.val ω'.property ?_ hfin
    · exact (hT'_apply ω).trans (congrArg Subtype.val hfω)
    · exact (hT'_apply ω').trans (congrArg Subtype.val hfω')

/-- Private strict-contraction fixed-point helper unified across `S : Submodule 𝕜 Y`. -/
private lemma strictContraction_fixedPoint_aux {ρ : FunctionModular 𝕜 Y} (S : Submodule 𝕜 Y)
    (hFatou : ∀ u : ℕ → Y, ∀ z : Y, (∀ n, u n ∈ S) → z ∈ S →
      ρ.Tendsto u Filter.atTop z → ρ z ≤ Filter.liminf (fun n ↦ ρ (u n)) Filter.atTop)
    {K : ℝ} {C : Set Y} {T : Y → Y} {x : Y} (hCS : C ⊆ S) (hC : ρ.IsComplete C)
    (hT : Set.MapsTo T C C) (hK0 : 0 ≤ K) (hK1 : K < 1) (hs : ρ.IsStrictContractionOn K C T)
    (hx : x ∈ C) (hDiam : ρ.orbitDiam T x < ⊤) :
    ∃ ω ∈ C,
      T ω = ω ∧
      ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω ∧
      (∀ n : ℕ, ρ (T^[n] x - ω) ≤ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x) ∧
      (∀ ω' ∈ C, T ω' = ω' → ρ (ω - ω') < ⊤ → ω = ω') := by
  have hq := hs.isQuasiContractionOn
  obtain ⟨ω, ⟨hωC, hωlim⟩, _⟩ := exists_tendsto_of_isQuasiContractionOn hC hT hK0 hK1 hq hx hDiam
  have herr (n : ℕ) : ρ (T^[n] x - ω) ≤ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x :=
    (iterate_sub_tendsto_le_tailOrbitDiam_aux S hFatou hCS hT hx hωC hωlim n).trans
      (tailOrbitDiam_le_pow_mul_orbitDiam hT hx hq n)
  have hstep_lim : Filter.Tendsto (fun n ↦ ρ (T^[n + 1] x - T ω)) Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto (fun n ↦ ENNReal.ofReal K * ρ (T^[n] x - ω))
        Filter.atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ρ.tendsto_iff.1 hωlim) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ bot_le)
      fun n ↦ ?_
    rw [Function.iterate_succ_apply']
    exact hs.le ((hT.iterate n) hx) hωC
  have hsub_lim : ρ.Tendsto (fun n ↦ T^[n + 1] x - T ω) Filter.atTop (ω - T ω) := by
    rw [ρ.tendsto_iff]
    refine ((ρ.tendsto_iff.1 hωlim).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    rw [Function.comp_apply, sub_sub_sub_cancel_right]
  have hω_le : ρ (ω - T ω) ≤ 0 := by
    refine (hFatou (fun n ↦ T^[n + 1] x - T ω) (ω - T ω)
      (fun n ↦ S.sub_mem (hCS ((hT.iterate (n + 1)) hx)) (hCS (hT hωC)))
      (S.sub_mem (hCS hωC) (hCS (hT hωC))) hsub_lim).trans ?_
    exact hstep_lim.liminf_eq.le
  have hfω : T ω = ω :=
    (sub_eq_zero.1 ((ρ.map_eq_zero_iff _).1 (nonpos_iff_eq_zero.1 hω_le))).symm
  exact ⟨ω, hωC, hfω, hωlim, herr,
    fun ω' hω'C hfω' hfin ↦ eq_of_isFixedPt_isQuasiContractionOn hK1 hq hωC hω'C hfω hfω' hfin⟩

/-- **Modular strict contraction fixed-point theorem** on `C ⊆ ρ.space` under `HasFatouProperty`:
for a `ρ`-strict contraction `T` (`0 ≤ K < 1`) preserving a `ρ`-complete subset `C ⊆ ρ.space`,
every `x ∈ C` with finite modular orbit diameter has Picard orbit `ρ`-converging to a fixed point
`ω ∈ C` of `T` (without requiring `ρ (ω - T ω) < ⊤` or `ρ (x - T ω) < ⊤`), with geometric rate and
uniqueness at finite modular distance. -/
theorem strictContraction_fixedPoint {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set Y} {T : Y → Y} {x : Y} (hF : ρ.HasFatouProperty)
    (hCspace : C ⊆ ρ.space) (hC : ρ.IsComplete C)
    (hT : Set.MapsTo T C C) (hK0 : 0 ≤ K) (hK1 : K < 1) (hs : ρ.IsStrictContractionOn K C T)
    (hx : x ∈ C) (hDiam : ρ.orbitDiam T x < ⊤) :
    ∃ ω ∈ C,
      T ω = ω ∧
      ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω ∧
      (∀ n : ℕ, ρ (T^[n] x - ω) ≤ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x) ∧
      (∀ ω' ∈ C, T ω' = ω' → ρ (ω - ω') < ⊤ → ω = ω') :=
  strictContraction_fixedPoint_aux ρ.space (ρ.hasFatouProperty_iff.1 hF)
    hCspace hC hT hK0 hK1 hs hx hDiam

/-- Global-Fatou variant of `strictContraction_fixedPoint` on arbitrary `ρ`-complete subsets
`C ⊆ Y` (without requiring `C ⊆ ρ.space`). -/
theorem strictContraction_fixedPoint_of_hasGlobalFatou {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set Y} {T : Y → Y} {x : Y} (hF : ρ.HasGlobalFatou) (hC : ρ.IsComplete C)
    (hT : Set.MapsTo T C C) (hK0 : 0 ≤ K) (hK1 : K < 1) (hs : ρ.IsStrictContractionOn K C T)
    (hx : x ∈ C) (hDiam : ρ.orbitDiam T x < ⊤) :
    ∃ ω ∈ C,
      T ω = ω ∧
      ρ.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω ∧
      (∀ n : ℕ, ρ (T^[n] x - ω) ≤ (ENNReal.ofReal K) ^ n * ρ.orbitDiam T x) ∧
      (∀ ω' ∈ C, T ω' = ω' → ρ (ω - ω') < ⊤ → ω = ω') :=
  strictContraction_fixedPoint_aux ⊤ (fun u z _ _ ht ↦ ρ.hasGlobalFatou_iff.1 hF u z ht)
    (Set.subset_univ C) hC hT hK0 hK1 hs hx hDiam

/-- Subspace wrapper of `strictContraction_fixedPoint` on `C : Set ρ.space` via
`ρ.restrictSpace`. -/
theorem strictContraction_fixedPoint_restrictSpace {ρ : FunctionModular 𝕜 Y}
    {K : ℝ} {C : Set ρ.space} {T : ρ.space → ρ.space} {x : ρ.space} (hF : ρ.HasFatouProperty)
    (hC : ρ.restrictSpace.IsComplete C) (hT : Set.MapsTo T C C) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hs : ρ.restrictSpace.IsStrictContractionOn K C T) (hx : x ∈ C)
    (hDiam : ρ.restrictSpace.orbitDiam T x < ⊤) :
    ∃ ω ∈ C,
      T ω = ω ∧
      ρ.restrictSpace.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω ∧
      (∀ n : ℕ, ρ.restrictSpace (T^[n] x - ω) ≤
        (ENNReal.ofReal K) ^ n * ρ.restrictSpace.orbitDiam T x) ∧
      (∀ ω' ∈ C, T ω' = ω' → ρ.restrictSpace (ω - ω') < ⊤ → ω = ω') :=
  strictContraction_fixedPoint_of_hasGlobalFatou (ρ.hasGlobalFatou_restrictSpace_iff.2 hF)
    hC hT hK0 hK1 hs hx hDiam

end KhamsiFixedPoint

/-! ### Sadeghi's Luxemburg-Type Weighted Function-Space Modular -/

section WeightedFunModular

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Sequential `ρ`-closedness of the modular vector space `ρ.space` for an arbitrary function
modular `ρ` (without assuming convexity): if `u n ∈ ρ.space` for all `n` and `u n` `ρ`-converges to
`z`, then `z ∈ ρ.space`. -/
theorem mem_space_of_tendsto (ρ : FunctionModular 𝕜 Y) {u : ℕ → Y} {z : Y}
    (hu : ∀ n, u n ∈ ρ.space) (ht : ρ.Tendsto u Filter.atTop z) : z ∈ ρ.space := by
  rw [ρ.mem_space_iff]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨N, hN⟩ := ((ρ.tendsto_iff.1 ht).eventually (Iic_mem_nhds hε2)).exists
  have hzu : ρ (z - u N) ≤ ε / 2 := by rw [ρ.map_sub_rev]; exact hN
  have hmul : Filter.Tendsto (fun c : 𝕜 ↦ (2 : 𝕜) * c) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : 𝕜))).mul (tendsto_id (x := 𝓝 (0 : 𝕜)))
  have huN : Filter.Tendsto (fun c : 𝕜 ↦ ρ (((2 : 𝕜) * c) • u N)) (𝓝 0) (𝓝 0) :=
    (ρ.mem_space_iff.1 (hu N)).comp hmul
  have hnorm : Filter.Tendsto (fun c : 𝕜 ↦ ‖(2 : 𝕜) * c‖) (𝓝 0) (𝓝 0) := by
    rw [← norm_zero (E := 𝕜)]
    exact ((continuous_norm (E := 𝕜)).tendsto 0).comp hmul
  filter_upwards [ENNReal.tendsto_nhds_zero.1 huN (ε / 2) hε2,
    hnorm.eventually (Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with c hc_mod hc_norm
  have hhalf : (RCLike.ofReal (1 / 2) : 𝕜) * ((2 : 𝕜) * c) = c := by
    have hcast : (RCLike.ofReal (1 / 2) : 𝕜) = (2 : 𝕜)⁻¹ := by simp [map_ofNat]
    rw [hcast, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
  have hsplit : c • z =
      (RCLike.ofReal (1 / 2) : 𝕜) • (((2 : 𝕜) * c) • u N) +
        (RCLike.ofReal (1 / 2) : 𝕜) • (((2 : 𝕜) * c) • (z - u N)) := by
    rw [← smul_add, ← smul_add, add_sub_cancel, smul_smul, hhalf]
  have hle_diff : ρ (((2 : 𝕜) * c) • (z - u N)) ≤ ε / 2 := by
    have h1 : ‖(2 : 𝕜) * c‖ ≤ ‖(1 : 𝕜)‖ := by rw [norm_one]; exact hc_norm
    calc
      ρ (((2 : 𝕜) * c) • (z - u N)) ≤ ρ ((1 : 𝕜) • (z - u N)) := ρ.mono_smul_of_norm_le h1 _
      _ = ρ (z - u N) := by rw [one_smul]
      _ ≤ ε / 2 := hzu
  rw [hsplit]
  exact (ρ.map_smul_add_le (by norm_num) (by norm_num) (by norm_num) _ _).trans
    ((add_le_add hc_mod hle_diff).trans_eq (ENNReal.add_halves ε))

/-- Real-increment upper bound helper in `ℝ≥0∞`. -/
private lemma le_of_forall_pos_real_le_add {a b : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → a ≤ b + ENNReal.ofReal δ) : a ≤ b := by
  refine _root_.le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt : min δ 1 < ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
  have hpos : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' hlt.ne
  refine (h _ hpos).trans (add_le_add le_rfl ?_)
  rw [ENNReal.ofReal_toReal hlt.ne]
  exact min_le_left _ _

/-- Private raw Luxemburg-weighted functional on `X → ρ.space`. -/
private noncomputable def weightedFunVal (ρ : FunctionModular 𝕜 Y) {X : Type*} (w : X → ℝ)
    (g : X → ρ.space) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ c = ENNReal.ofReal lam ∧
    ∀ x : X, ρ (g x : Y) ≤ ENNReal.ofReal lam * ENNReal.ofReal (w x)}

/-- Private threshold equivalence for `weightedFunVal` before bundling `weightedFunModular`. -/
private lemma weightedFunVal_le_ofReal_iff (ρ : FunctionModular 𝕜 Y) {X : Type*} (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) {g : X → ρ.space} {c : ℝ} (hc : 0 ≤ c) :
    weightedFunVal ρ w g ≤ ENNReal.ofReal c ↔
      ∀ x : X, ρ (g x : Y) ≤ ENNReal.ofReal c * ENNReal.ofReal (w x) := by
  refine ⟨fun h x ↦ le_of_forall_pos_real_le_add fun δ hδ ↦ ?_,
    fun h ↦ le_of_forall_pos_real_le_add fun δ hδ ↦ ?_⟩
  · have hden_pos : 0 < w x + 1 := by linarith [hw x]
    let ε : ℝ := δ / (w x + 1)
    have hε_pos : 0 < ε := div_pos hδ hden_pos
    have hlt : ENNReal.ofReal c < ENNReal.ofReal (c + ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hc hε_pos)).2 (by linarith)
    obtain ⟨d, ⟨lam, -, rfl, hlam⟩, hd_lt⟩ := sInf_lt_iff.1 (h.trans_lt hlt)
    have hεw : ε * w x ≤ δ := by
      have hdiv : w x / (w x + 1) ≤ 1 := (div_le_one hden_pos).2 (by linarith [hw x])
      calc
        ε * w x = δ * (w x / (w x + 1)) := by dsimp only [ε]; ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hdiv hδ.le
        _ = δ := mul_one _
    calc
      ρ (g x : Y) ≤ ENNReal.ofReal lam * ENNReal.ofReal (w x) := hlam x
      _ ≤ ENNReal.ofReal (c + ε) * ENNReal.ofReal (w x) := mul_le_mul_left hd_lt.le _
      _ = ENNReal.ofReal c * ENNReal.ofReal (w x) + ENNReal.ofReal (ε * w x) := by
        rw [ENNReal.ofReal_add hc hε_pos.le, add_mul, ENNReal.ofReal_mul hε_pos.le]
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (w x) + ENNReal.ofReal δ :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal hεw)
  · let lam : ℝ := c + δ
    have hlam_pos : 0 < lam := add_pos_of_nonneg_of_pos hc hδ
    have hmem : ENNReal.ofReal lam ∈ {d : ℝ≥0∞ | ∃ l : ℝ, 0 < l ∧ d = ENNReal.ofReal l ∧
        ∀ x : X, ρ (g x : Y) ≤ ENNReal.ofReal l * ENNReal.ofReal (w x)} :=
      ⟨lam, hlam_pos, rfl, fun x ↦
        (h x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp only [lam]; linarith)) _)⟩
    exact (sInf_le hmem).trans_eq (ENNReal.ofReal_add hc hδ.le)

/-- **Sadeghi's Luxemburg-type weighted function-space modular** on `X → ρ.space` with nonnegative
weight `w : X → ℝ`, defined by
`g ↦ sInf {ENNReal.ofReal λ | λ > 0 ∧ ∀ x, ρ (g x) ≤ ENNReal.ofReal λ * ENNReal.ofReal (w x)}`. -/
noncomputable def weightedFunModular (ρ : FunctionModular 𝕜 Y) {X : Type*} (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) : FunctionModular 𝕜 (X → ρ.space) where
  toFun g := sInf {c : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ c = ENNReal.ofReal lam ∧
    ∀ x : X, ρ (g x : Y) ≤ ENNReal.ofReal lam * ENNReal.ofReal (w x)}
  map_eq_zero_iff' g := by
    change weightedFunVal ρ w g = 0 ↔ g = 0
    rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero,
      weightedFunVal_le_ofReal_iff ρ w hw (le_refl 0)]
    refine ⟨fun h ↦ funext fun x ↦ Subtype.ext ?_, fun h x ↦ by simp [h]⟩
    exact (ρ.map_eq_zero_iff (g x : Y)).1 (nonpos_iff_eq_zero.1 (by simpa using h x))
  map_smul_of_norm_eq_one' {α} hα g := by
    congr 1; ext c
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Submodule.coe_smul_of_tower,
      ρ.map_smul_of_norm_eq_one hα]
  map_smul_add_le' {a b} ha hb hab g h := by
    change weightedFunVal ρ w ((RCLike.ofReal a : 𝕜) • g + (RCLike.ofReal b : 𝕜) • h) ≤
      weightedFunVal ρ w g + weightedFunVal ρ w h
    by_cases htop : weightedFunVal ρ w g = ⊤ ∨ weightedFunVal ρ w h = ⊤
    · rcases htop with hg | hh
      · simp [hg]
      · simp [hh]
    · push Not at htop
      rcases htop with ⟨hg_ne, hh_ne⟩
      set c₁ : ℝ := (weightedFunVal ρ w g).toReal
      set c₂ : ℝ := (weightedFunVal ρ w h).toReal
      have hc₁ : 0 ≤ c₁ := ENNReal.toReal_nonneg
      have hc₂ : 0 ≤ c₂ := ENNReal.toReal_nonneg
      have hg_le := (weightedFunVal_le_ofReal_iff ρ w hw hc₁).1
        (ENNReal.ofReal_toReal hg_ne).ge
      have hh_le := (weightedFunVal_le_ofReal_iff ρ w hw hc₂).1
        (ENNReal.ofReal_toReal hh_ne).ge
      rw [← ENNReal.ofReal_toReal hg_ne, ← ENNReal.ofReal_toReal hh_ne,
        ← ENNReal.ofReal_add hc₁ hc₂]
      refine (weightedFunVal_le_ofReal_iff ρ w hw (add_nonneg hc₁ hc₂)).2 fun x ↦ ?_
      calc
        ρ ((((RCLike.ofReal a : 𝕜) • g + (RCLike.ofReal b : 𝕜) • h) x : ρ.space) : Y) =
            ρ ((RCLike.ofReal a : 𝕜) • (g x : Y) + (RCLike.ofReal b : 𝕜) • (h x : Y)) := rfl
        _ ≤ ρ (g x : Y) + ρ (h x : Y) := ρ.map_smul_add_le ha hb hab (g x : Y) (h x : Y)
        _ ≤ ENNReal.ofReal c₁ * ENNReal.ofReal (w x) +
              ENNReal.ofReal c₂ * ENNReal.ofReal (w x) := add_le_add (hg_le x) (hh_le x)
        _ = ENNReal.ofReal (c₁ + c₂) * ENNReal.ofReal (w x) := by
          rw [ENNReal.ofReal_add hc₁ hc₂, add_mul]

/-- Definitional unfolding of `FunctionModular.weightedFunModular`. -/
theorem weightedFunModular_def (ρ : FunctionModular 𝕜 Y) {X : Type*} (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (g : X → ρ.space) :
    weightedFunModular ρ w hw g = sInf {c : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧
      c = ENNReal.ofReal lam ∧
      ∀ x : X, ρ (g x : Y) ≤ ENNReal.ofReal lam * ENNReal.ofReal (w x)} := rfl

/-- Fundamental Luxemburg threshold equivalence: for any finite real `c ≥ 0` and
`g : X → ρ.space`, `weightedFunModular ρ w hw g ≤ ENNReal.ofReal c` holds if and only if
`ρ (g x : Y) ≤ ENNReal.ofReal c * ENNReal.ofReal (w x)` for every `x : X`. -/
theorem weightedFunModular_le_ofReal_iff (ρ : FunctionModular 𝕜 Y) {X : Type*} (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) {g : X → ρ.space} {c : ℝ} (hc : 0 ≤ c) :
    weightedFunModular ρ w hw g ≤ ENNReal.ofReal c ↔
      ∀ x : X, ρ (g x : Y) ≤ ENNReal.ofReal c * ENNReal.ofReal (w x) :=
  weightedFunVal_le_ofReal_iff ρ w hw hc

/-- Pointwise modular upper bound when `weightedFunModular ρ w hw g < ⊤`:
`ρ (g x : Y) ≤ weightedFunModular ρ w hw g * ENNReal.ofReal (w x)` for all `x : X`. -/
theorem map_le_weightedFunModular_mul {ρ : FunctionModular 𝕜 Y} {X : Type*} {w : X → ℝ}
    {hw : ∀ x, 0 ≤ w x} {g : X → ρ.space} (hfin : weightedFunModular ρ w hw g < ⊤) (x : X) :
    ρ (g x : Y) ≤ weightedFunModular ρ w hw g * ENNReal.ofReal (w x) := by
  have heq := ENNReal.ofReal_toReal hfin.ne
  rw [← heq]
  exact (weightedFunModular_le_ofReal_iff ρ w hw ENNReal.toReal_nonneg).1 heq.ge x

/-- Convexity of `ρ` lifts to `weightedFunModular ρ w hw` on `X → ρ.space`. -/
instance instIsConvexWeightedFunModular (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {X : Type*}
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) : (weightedFunModular ρ w hw).IsConvex where
  map_smul_add_le_convex {a b} ha hb hab g h := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      · by_cases htop : weightedFunModular ρ w hw g = ⊤ ∨ weightedFunModular ρ w hw h = ⊤
        · rcases htop with hg | hh
          · have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha_pos).ne'
            simp [hg, ENNReal.mul_top ha_ne]
          · have hb_ne : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb_pos).ne'
            simp [hh, ENNReal.mul_top hb_ne]
        · push Not at htop
          rcases htop with ⟨hg_ne, hh_ne⟩
          set c₁ : ℝ := (weightedFunModular ρ w hw g).toReal
          set c₂ : ℝ := (weightedFunModular ρ w hw h).toReal
          have hc₁ : 0 ≤ c₁ := ENNReal.toReal_nonneg
          have hc₂ : 0 ≤ c₂ := ENNReal.toReal_nonneg
          have hg_le (x : X) : ρ (g x : Y) ≤ ENNReal.ofReal c₁ * ENNReal.ofReal (w x) :=
            (weightedFunModular_le_ofReal_iff ρ w hw hc₁).1 (ENNReal.ofReal_toReal hg_ne).ge x
          have hh_le (x : X) : ρ (h x : Y) ≤ ENNReal.ofReal c₂ * ENNReal.ofReal (w x) :=
            (weightedFunModular_le_ofReal_iff ρ w hw hc₂).1 (ENNReal.ofReal_toReal hh_ne).ge x
          rw [← ENNReal.ofReal_toReal hg_ne, ← ENNReal.ofReal_toReal hh_ne,
            ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
            ← ENNReal.ofReal_add (mul_nonneg ha hc₁) (mul_nonneg hb hc₂)]
          refine (weightedFunModular_le_ofReal_iff ρ w hw
            (add_nonneg (mul_nonneg ha hc₁) (mul_nonneg hb hc₂))).2 fun x ↦ ?_
          calc
            ρ ((((RCLike.ofReal a : 𝕜) • g + (RCLike.ofReal b : 𝕜) • h) x : ρ.space) : Y) =
                ρ ((RCLike.ofReal a : 𝕜) • (g x : Y) + (RCLike.ofReal b : 𝕜) • (h x : Y)) := rfl
            _ ≤ ENNReal.ofReal a * ρ (g x : Y) + ENNReal.ofReal b * ρ (h x : Y) :=
              ρ.map_smul_add_le_convex ha hb hab (g x : Y) (h x : Y)
            _ ≤ ENNReal.ofReal a * (ENNReal.ofReal c₁ * ENNReal.ofReal (w x)) +
                  ENNReal.ofReal b * (ENNReal.ofReal c₂ * ENNReal.ofReal (w x)) :=
              add_le_add (mul_le_mul_right (hg_le x) _) (mul_le_mul_right (hh_le x) _)
            _ = ENNReal.ofReal (a * c₁ + b * c₂) * ENNReal.ofReal (w x) := by
              rw [ENNReal.ofReal_add (mul_nonneg ha hc₁) (mul_nonneg hb hc₂),
                ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, add_mul, mul_assoc, mul_assoc]

/-- Modular convergence in `weightedFunModular ρ w hw` implies pointwise `ρ`-convergence at every
`x : X`. -/
theorem tendsto_eval_of_tendsto_weightedFunModular {ρ : FunctionModular 𝕜 Y} {X : Type*}
    {w : X → ℝ} {hw : ∀ x, 0 ≤ w x} {ι : Type*} {g : ι → X → ρ.space} {l : Filter ι}
    {g₀ : X → ρ.space} (ht : (weightedFunModular ρ w hw).Tendsto g l g₀) (x : X) :
    ρ.Tendsto (fun i ↦ (g i x : Y)) l (g₀ x : Y) := by
  rw [tendsto_iff] at ht ⊢
  have hmul : Filter.Tendsto
      (fun i ↦ weightedFunModular ρ w hw (g i - g₀) * ENNReal.ofReal (w x)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ht (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [ht.eventually (Iio_mem_nhds one_pos)] with i hi
  exact map_le_weightedFunModular_mul (hi.trans_le le_top) x

/-- If `ρ` satisfies `HasFatouProperty` on `ρ.space`, then `weightedFunModular ρ w hw` satisfies
`HasGlobalFatou` on the full function space `X → ρ.space`. -/
theorem hasGlobalFatou_weightedFunModular {ρ : FunctionModular 𝕜 Y} {X : Type*}
    (hF : ρ.HasFatouProperty) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (weightedFunModular ρ w hw).HasGlobalFatou := by
  rw [hasGlobalFatou_iff]
  intro g g₀ ht
  set L : ℝ≥0∞ := Filter.liminf (fun n ↦ weightedFunModular ρ w hw (g n)) Filter.atTop
  rcases eq_or_ne L ⊤ with htop | hL_ne
  · simp [htop]
  · refine le_of_forall_pos_real_le_add fun δ hδ ↦ ?_
    let c : ℝ := L.toReal + δ
    have hc_nonneg : 0 ≤ c := add_nonneg ENNReal.toReal_nonneg hδ.le
    have hL_lt : L < ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal hL_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ)).2
        (by linarith)
    have hfreq : ∃ᶠ n in Filter.atTop,
        weightedFunModular ρ w hw (g n) < ENNReal.ofReal c :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hL_lt
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := Nat.exists_strictMono_subsequence fun N ↦ by
      obtain ⟨n, hn, hlt⟩ := Filter.frequently_atTop.1 hfreq (N + 1)
      exact ⟨n, by omega, hlt⟩
    have hgx (x : X) : ρ (g₀ x : Y) ≤ ENNReal.ofReal c * ENNReal.ofReal (w x) := by
      have hsub_lim : ρ.Tendsto (fun k ↦ (g (φ k) x : Y)) Filter.atTop (g₀ x : Y) := by
        rw [ρ.tendsto_iff]
        exact (ρ.tendsto_iff.1 (tendsto_eval_of_tendsto_weightedFunModular ht x)).comp
          hφ_mono.tendsto_atTop
      refine hF.le_of_eventually_le (fun k ↦ (g (φ k) x).property) (g₀ x).property hsub_lim
        (Eventually.of_forall fun k ↦ ?_)
      exact (weightedFunModular_le_ofReal_iff ρ w hw hc_nonneg).1 (hφ_lt k).le x
    refine ((weightedFunModular_le_ofReal_iff ρ w hw hc_nonneg).2 hgx).trans_eq ?_
    dsimp only [c]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le, ENNReal.ofReal_toReal hL_ne]

/-- If `ρ` satisfies `HasFatouProperty` on `ρ.space`, then `weightedFunModular ρ w hw` satisfies
`HasFatouProperty` on `(weightedFunModular ρ w hw).space`. -/
theorem hasFatouProperty_weightedFunModular {ρ : FunctionModular 𝕜 Y} {X : Type*}
    (hF : ρ.HasFatouProperty) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (weightedFunModular ρ w hw).HasFatouProperty :=
  (hasGlobalFatou_weightedFunModular hF w hw).hasFatouProperty

/-- If `ρ` satisfies `HasFatouProperty` and `IsCompleteSpace`, then the ambient function space
`Set.univ : Set (X → ρ.space)` is sequentially complete with respect to `weightedFunModular ρ w hw`.
-/
theorem isComplete_univ_weightedFunModular {ρ : FunctionModular 𝕜 Y} {X : Type*}
    (hF : ρ.HasFatouProperty) (hComp : ρ.IsCompleteSpace) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (weightedFunModular ρ w hw).IsComplete Set.univ := by
  rw [isComplete_iff]
  intro g _ hcauchy
  have hpt_cauchy (x : X) : ρ.IsCauchySeq (fun n ↦ (g n x : Y)) := by
    rw [isCauchySeq_def] at hcauchy ⊢
    have hmul : Filter.Tendsto
        (fun p : ℕ × ℕ ↦ weightedFunModular ρ w hw (g p.1 - g p.2) * ENNReal.ofReal (w x))
        Filter.atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hcauchy (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hcauchy.eventually (Iio_mem_nhds one_pos)] with p hp
    exact map_le_weightedFunModular_mul (hp.trans_le le_top) x
  choose y hy_mem hy_lim using fun x ↦
    (ρ.isComplete_iff.1 (ρ.isCompleteSpace_def ▸ hComp))
      (fun n ↦ (g n x : Y)) (fun n ↦ (g n x).property) (hpt_cauchy x)
  let g₀ : X → ρ.space := fun x ↦ ⟨y x, hy_mem x⟩
  refine ⟨g₀, Set.mem_univ g₀, ?_⟩
  rw [tendsto_iff]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hδ_pos : 0 < (min (ε / 2) 1).toReal :=
    ENNReal.toReal_pos (lt_min (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top) one_pos).ne'
      (min_le_right _ _ |>.trans_lt ENNReal.one_lt_top).ne
  set δ : ℝ := (min (ε / 2) 1).toReal
  have hδ_le_ε : ENNReal.ofReal δ ≤ ε := by
    rw [ENNReal.ofReal_toReal (min_le_right _ _ |>.trans_lt ENNReal.one_lt_top).ne]
    exact (min_le_left _ _).trans ENNReal.half_le_self
  obtain ⟨N, hN⟩ := (weightedFunModular ρ w hw).isCauchySeq_iff.1 hcauchy
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ_pos)
  refine Filter.eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
  refine ((weightedFunModular_le_ofReal_iff ρ w hw hδ_pos.le).2 fun x ↦ ?_).trans hδ_le_ε
  have hsub_lim : ρ.Tendsto (fun n ↦ (g n x : Y) - (g m x : Y))
      Filter.atTop ((g₀ x : Y) - (g m x : Y)) := by
    simpa [sub_eq_add_neg] using ρ.tendsto_add_const (hy_lim x) (-(g m x : Y))
  rw [Pi.sub_apply, Submodule.coe_sub, ρ.map_sub_rev]
  refine hF.le_of_eventually_le
    (fun n ↦ ρ.space.sub_mem (g n x).property (g m x).property)
    (ρ.space.sub_mem (g₀ x).property (g m x).property) hsub_lim ?_
  refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  exact (weightedFunModular_le_ofReal_iff ρ w hw hδ_pos.le).1 (hN m hm n hn).le x

/-- If `ρ` satisfies `HasFatouProperty` and `IsCompleteSpace`, then the modular vector space of
`weightedFunModular ρ w hw` is `weightedFunModular`-complete (`IsCompleteSpace`). -/
theorem isCompleteSpace_weightedFunModular {ρ : FunctionModular 𝕜 Y} {X : Type*}
    (hF : ρ.HasFatouProperty) (hComp : ρ.IsCompleteSpace) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (weightedFunModular ρ w hw).IsCompleteSpace := by
  rw [isCompleteSpace_def, isComplete_iff]
  intro g hg hcauchy
  have huniv := isComplete_univ_weightedFunModular hF hComp w hw
  obtain ⟨g₀, -, hlim⟩ :=
    ((weightedFunModular ρ w hw).isComplete_iff.1 huniv) g (fun _ ↦ Set.mem_univ _) hcauchy
  exact ⟨g₀, (weightedFunModular ρ w hw).mem_space_of_tendsto hg hlim, hlim⟩

end WeightedFunModular

end FunctionModular
