module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Upper Asymptotic Density, Besicovitch Pseudometrics, and Bounded Hausdorff Distance

Density and Besicovitch-type metric infrastructure for average shadowing and vague specification:
1. **Upper asymptotic density** `Dynamics.upperAsymptoticDensity` on `Set ℕ`, with shift
   invariance and finite-union subadditivity.
2. **Besicovitch pseudometrics**: `Dynamics.besicovitchDist`, `Dynamics.besicovitchDensityDist`,
   and orbit versions `Dynamics.orbitBesicovitchDist`, `Dynamics.orbitBesicovitchDensityDist`.
3. **Kwietniak–Łącka–Oprocha uniform equivalence** (`[KLO17, Lemma 2]`): quantitative equivalence
   between `Dynamics.besicovitchDist` and `Dynamics.besicovitchDensityDist` on bounded spaces.
4. **Generic bounded Hausdorff pseudometric**: `Dynamics.boundedDirectedDist` and
   `Dynamics.boundedHausdorffDist` for an explicit `d : α → α → ℝ`, with separation on closed
   nonempty sets, avoiding typeclass diamonds when multiple pseudometrics coexist on `ℤ → X` or
   spaces of probability measures.
5. **Nontrivial `[Nontrivial]` witnesses**: constant `0` vs `1` and power-of-`2` sequences on
   `[0, 1]`, plus an asymmetric nonzero `Dynamics.boundedHausdorffDist` witness on `Bool`.

## References

* Amirali Fatehizadeh, *A generalization of the Erdős-Sierpiński conjecture*, arXiv:2605.21524
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter
open scoped Topology

/-! ### Upper Asymptotic Density -/

section UpperAsymptoticDensity

/-- Upper asymptotic density of `A : Set ℕ`: `limsup_{n → ∞} #(A ∩ {0, ..., n - 1}) / n`. -/
noncomputable def upperAsymptoticDensity (A : Set ℕ) : ℝ :=
  limsup (fun n : ℕ ↦
    (@Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)).card / (n : ℝ)) atTop

/-- Unfolding lemma for `Dynamics.upperAsymptoticDensity`. -/
theorem upperAsymptoticDensity_def (A : Set ℕ) : upperAsymptoticDensity A = limsup (fun n : ℕ ↦
    (@Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)).card / (n : ℝ))
    atTop := rfl

/-- Alternative unfolding of `Dynamics.upperAsymptoticDensity` using `[DecidablePred (· ∈ A)]`. -/
theorem upperAsymptoticDensity_eq_limsup_filter (A : Set ℕ) [DecidablePred (· ∈ A)] :
    upperAsymptoticDensity A =
      limsup (fun n : ℕ ↦ ((Finset.range n).filter (fun k ↦ k ∈ A)).card / (n : ℝ)) atTop := by
  rw [upperAsymptoticDensity_def]
  exact limsup_congr (Eventually.of_forall fun n ↦ congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / n)
    (@Finset.filter_congr_decidable ℕ (Finset.range n) (fun k ↦ k ∈ A) (Classical.decPred _) _))

private lemma densityRatio_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤
    (@Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)).card / (n : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma densityRatio_le_one (A : Set ℕ) (n : ℕ) :
    (@Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)).card /
      (n : ℝ) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    have hcard := Finset.card_le_card
      (@Finset.filter_subset ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n))
    simpa [Finset.card_range] using (Nat.cast_le (α := ℝ)).mpr hcard

private lemma isBoundedUnder_densityRatio (A : Set ℕ) : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
    (@Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)).card / (n : ℝ)) :=
  isBoundedUnder_of ⟨1, densityRatio_le_one A⟩

private lemma isCoboundedUnder_densityRatio (A : Set ℕ) : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦
    (@Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)).card / (n : ℝ)) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (densityRatio_nonneg A))

private lemma isBoundedUnder_ge_densityRatio (A : Set ℕ) : IsBoundedUnder (· ≥ ·) atTop (fun n ↦
    (@Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)).card / (n : ℝ)) :=
  isBoundedUnder_of ⟨0, densityRatio_nonneg A⟩

/-- Upper asymptotic density of any subset of `ℕ` is nonnegative. -/
theorem upperAsymptoticDensity_nonneg (A : Set ℕ) : 0 ≤ upperAsymptoticDensity A :=
  le_limsup_of_frequently_le (Frequently.of_forall (densityRatio_nonneg A))
    (isBoundedUnder_densityRatio A)

/-- Upper asymptotic density of any subset of `ℕ` is at most `1`. -/
theorem upperAsymptoticDensity_le_one (A : Set ℕ) : upperAsymptoticDensity A ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_densityRatio A) (Eventually.of_forall (densityRatio_le_one A))

/-- The empty set has upper asymptotic density `0`. -/
@[simp] theorem upperAsymptoticDensity_empty : upperAsymptoticDensity ∅ = 0 := by
  rw [upperAsymptoticDensity_eq_limsup_filter]; simp

/-- The full set `Set.univ : Set ℕ` has upper asymptotic density `1`. -/
@[simp] theorem upperAsymptoticDensity_univ : upperAsymptoticDensity Set.univ = 1 := by
  rw [upperAsymptoticDensity_eq_limsup_filter]
  have htend : Tendsto
      (fun n : ℕ ↦ ((Finset.range n).filter (fun k ↦ k ∈ (Set.univ : Set ℕ))).card / (n : ℝ))
      atTop (𝓝 1) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Finset.filter_true_of_mem (fun _ _ ↦ Set.mem_univ _), Finset.card_range,
      div_self (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))]
  exact htend.limsup_eq

/-- Monotonicity of `Dynamics.upperAsymptoticDensity`. -/
theorem upperAsymptoticDensity_mono {A B : Set ℕ} (hAB : A ⊆ B) :
    upperAsymptoticDensity A ≤ upperAsymptoticDensity B := by
  refine limsup_le_limsup ?_ (isCoboundedUnder_densityRatio A) (isBoundedUnder_densityRatio B)
  refine Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hAB hk.2⟩

/-- Finite subadditivity of `Dynamics.upperAsymptoticDensity`. -/
theorem upperAsymptoticDensity_union_le (A B : Set ℕ) :
    upperAsymptoticDensity (A ∪ B) ≤ upperAsymptoticDensity A + upperAsymptoticDensity B := by
  let r (S : Set ℕ) (n : ℕ) : ℝ :=
    (@Finset.filter ℕ (fun k ↦ k ∈ S) (Classical.decPred _) (Finset.range n)).card / (n : ℝ)
  have hle : ∀ n : ℕ, r (A ∪ B) n ≤ r A n + r B n := fun n ↦ by
    dsimp [r]; rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    let f (S : Set ℕ) := @Finset.filter ℕ (fun k ↦ k ∈ S) (Classical.decPred _) (Finset.range n)
    have hsub : f (A ∪ B) ⊆ f A ∪ f B := fun k hk ↦ by
      simp only [f, Finset.mem_filter, Finset.mem_union] at hk ⊢
      exact hk.2.elim (fun h ↦ Or.inl ⟨hk.1, h⟩) (fun h ↦ Or.inr ⟨hk.1, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact (limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_densityRatio (A ∪ B))
    (isBoundedUnder_le_add (isBoundedUnder_densityRatio A) (isBoundedUnder_densityRatio B))).trans
    (limsup_add_le (isBoundedUnder_ge_densityRatio A) (isBoundedUnder_densityRatio A)
      (isCoboundedUnder_densityRatio B) (isBoundedUnder_densityRatio B))

/-- Every finite subset of `ℕ` has upper asymptotic density `0`. -/
theorem upperAsymptoticDensity_eq_zero_of_finite {A : Set ℕ} (hA : A.Finite) :
    upperAsymptoticDensity A = 0 := by
  have hzero : Tendsto (fun n : ℕ ↦ (hA.toFinset.card : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (densityRatio_nonneg A) fun n ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)).limsup_eq
  exact_mod_cast Finset.card_le_card (s := @Finset.filter ℕ (fun k ↦ k ∈ A)
    (Classical.decPred _) (Finset.range n)) (t := hA.toFinset) fun k hk ↦ by
      simp only [Finset.mem_filter] at hk; exact hA.mem_toFinset.mpr hk.2

private lemma limsup_le_of_add_div {u v : ℕ → ℝ} {m : ℕ} (hu0 : ∀ n, 0 ≤ u n)
    (hv0 : ∀ n, 0 ≤ v n) (hv1 : ∀ n, v n ≤ 1)
    (h : ∀ᶠ n in atTop, u n ≤ v n + (m : ℝ) / (n : ℝ)) : limsup u atTop ≤ limsup v atTop := by
  have hw : Tendsto (fun n : ℕ ↦ (m : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hv_bdd : IsBoundedUnder (· ≤ ·) atTop v := isBoundedUnder_of ⟨1, hv1⟩
  rw [← add_zero (limsup v atTop), ← hw.limsup_eq]
  exact (limsup_le_limsup h (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall hu0))
    (isBoundedUnder_le_add hv_bdd hw.isBoundedUnder_le)).trans
    (limsup_add_le (isBoundedUnder_of ⟨0, hv0⟩) hv_bdd
      (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ by positivity))
      hw.isBoundedUnder_le)

/-- Shift invariance of `Dynamics.upperAsymptoticDensity` under right-addition preimage. -/
theorem upperAsymptoticDensity_preimage_add_right (A : Set ℕ) (m : ℕ) :
    upperAsymptoticDensity ((· + m) ⁻¹' A) = upperAsymptoticDensity A := by
  classical
  let c (S : Set ℕ) (n : ℕ) : ℕ :=
    (@Finset.filter ℕ (fun k ↦ k ∈ S) (Classical.decPred _) (Finset.range n)).card
  let A' : Set ℕ := (· + m) ⁻¹' A
  let u (n : ℕ) : ℝ := (c A' n : ℝ) / (n : ℝ)
  let v (n : ℕ) : ℝ := (c A (n + m) : ℝ) / ((n + m : ℕ) : ℝ)
  have hcard : ∀ n, c A' n ≤ c A (n + m) ∧ c A (n + m) ≤ c A' n + m := fun n ↦ by
    let S' := @Finset.filter ℕ (fun k ↦ k ∈ A') (Classical.decPred _) (Finset.range n)
    refine ⟨Finset.card_le_card_of_injOn (· + m) (fun k hk ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, A', Set.mem_preimage]
        at hk ⊢; exact ⟨by omega, hk.2⟩) (add_left_injective m).injOn, ?_⟩
    have hsub : @Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range (n + m)) ⊆
        Finset.range m ∪ S'.image (· + m) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rcases lt_or_ge j m with hjm | hmj
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hjm)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - m, ?_, Nat.sub_add_cancel hmj⟩)
        simp only [S', Finset.mem_filter, Finset.mem_range, A', Set.mem_preimage]
        exact ⟨by omega, by rw [Nat.sub_add_cancel hmj]; exact hj.2⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by simpa [S', Finset.card_range, add_comm] using add_le_add_left Finset.card_image_le m))
  have hbound : ∀ᶠ n in atTop,
      u n ≤ v n + (m : ℝ) / (n : ℝ) ∧ v n ≤ u n + (m : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : (c A (n + m) : ℝ) / (n : ℝ) = v n + v n * ((m : ℝ) / (n : ℝ)) := by
      dsimp [v]; push_cast; field_simp [hn_pos.ne', hnm_pos.ne']
    have hv1 : v n ≤ 1 := densityRatio_le_one A (n + m)
    have hm_nn : 0 ≤ (m : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg m) hn_pos.le
    refine ⟨(div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcard n).1) hn_pos.le).trans
      (hdiv.trans_le (by nlinarith)), (div_le_div_of_nonneg_right (by exact_mod_cast (hcard n).2)
        hnm_pos.le).trans ((div_le_div_of_nonneg_left (by positivity) hn_pos
          (Nat.cast_le.mpr (Nat.le_add_right n m))).trans_eq (add_div _ _ _))⟩
  have hv_lim : limsup v atTop = upperAsymptoticDensity A := by
    change limsup ((fun k : ℕ ↦ (@Finset.filter ℕ (fun j ↦ j ∈ A) (Classical.decPred _)
      (Finset.range k)).card / (k : ℝ)) ∘ (· + m)) atTop = upperAsymptoticDensity A
    rw [limsup_comp, Filter.map_add_atTop_eq_nat, upperAsymptoticDensity_def]
  rw [upperAsymptoticDensity_def, ← hv_lim]
  exact le_antisymm
    (limsup_le_of_add_div (densityRatio_nonneg A') (fun n ↦ densityRatio_nonneg A (n + m))
      (fun n ↦ densityRatio_le_one A (n + m)) (hbound.mono fun _ h ↦ h.1))
    (limsup_le_of_add_div (fun n ↦ densityRatio_nonneg A (n + m)) (densityRatio_nonneg A')
      (densityRatio_le_one A') (hbound.mono fun _ h ↦ h.2))

/-- Shift invariance of `Dynamics.upperAsymptoticDensity` under right-addition image. -/
theorem upperAsymptoticDensity_image_add_right (A : Set ℕ) (m : ℕ) :
    upperAsymptoticDensity ((· + m) '' A) = upperAsymptoticDensity A := by
  rw [← upperAsymptoticDensity_preimage_add_right ((· + m) '' A) m,
    Set.preimage_image_eq A (add_left_injective m)]

/-- Finite-union subadditivity of `Dynamics.upperAsymptoticDensity`. -/
theorem upperAsymptoticDensity_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set ℕ) :
    upperAsymptoticDensity (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, upperAsymptoticDensity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
      exact (upperAsymptoticDensity_union_le _ _).trans (add_le_add le_rfl ih)

end UpperAsymptoticDensity

/-! ### Cesàro-Limsup Besicovitch Pseudometric -/

section BesicovitchDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Besicovitch pseudometric on `ℕ → X`: `limsup_{n → ∞} (1 / n) ∑_{j < n} dist (x j) (y j)`. -/
noncomputable def besicovitchDist (x y : ℕ → X) : ℝ :=
  limsup (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ)) atTop

/-- Unfolding lemma for `Dynamics.besicovitchDist`. -/
theorem besicovitchDist_def (x y : ℕ → X) : besicovitchDist x y =
    limsup (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ)) atTop := rfl

/-- Dynamical Besicovitch pseudometric between points `x y : X` under `T : X → X`. -/
noncomputable def orbitBesicovitchDist (T : X → X) (x y : X) : ℝ :=
  besicovitchDist (fun n ↦ T^[n] x) (fun n ↦ T^[n] y)

/-- Unfolding lemma for `Dynamics.orbitBesicovitchDist`. -/
theorem orbitBesicovitchDist_def (T : X → X) (x y : X) :
    orbitBesicovitchDist T x y = besicovitchDist (fun n ↦ T^[n] x) (fun n ↦ T^[n] y) := rfl

private lemma cesaroAvg_nonneg (x y : ℕ → X) (n : ℕ) :
    0 ≤ (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg n)

private lemma isCoboundedUnder_cesaroAvg (x y : ℕ → X) : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦
    (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ)) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (cesaroAvg_nonneg x y))

private lemma isBoundedUnder_ge_cesaroAvg (x y : ℕ → X) : IsBoundedUnder (· ≥ ·) atTop (fun n ↦
    (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ)) :=
  isBoundedUnder_of ⟨0, cesaroAvg_nonneg x y⟩

private lemma cesaroAvg_le_diam [BoundedSpace X] (x y : ℕ → X) (n : ℕ) :
    (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ) ≤ Metric.diam (Set.univ : Set X) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Metric.diam_nonneg]
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
    rw [div_le_iff₀ hpos]
    calc ∑ j ∈ Finset.range n, dist (x j) (y j) ≤ ∑ _j ∈ Finset.range n, Metric.diam Set.univ :=
          Finset.sum_le_sum fun _ _ ↦
            Metric.dist_le_diam_of_mem hbdd (Set.mem_univ _) (Set.mem_univ _)
      _ = Metric.diam (Set.univ : Set X) * n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

private lemma isBoundedUnder_cesaroAvg [BoundedSpace X] (x y : ℕ → X) : IsBoundedUnder (· ≤ ·)
    atTop (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ)) :=
  isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), cesaroAvg_le_diam x y⟩

/-- Nonnegativity of `Dynamics.besicovitchDist`. -/
theorem besicovitchDist_nonneg (x y : ℕ → X) : 0 ≤ besicovitchDist x y := by
  rw [besicovitchDist_def, Filter.limsup_eq]
  exact Real.sInf_nonneg fun _ ha ↦ let ⟨n, hn⟩ := ha.exists; (cesaroAvg_nonneg x y n).trans hn

/-- Self-distance vanishes for `Dynamics.besicovitchDist`. -/
@[simp] theorem besicovitchDist_self (x : ℕ → X) : besicovitchDist x x = 0 := by
  simp [besicovitchDist_def]

/-- Symmetry of `Dynamics.besicovitchDist`. -/
theorem besicovitchDist_comm (x y : ℕ → X) : besicovitchDist x y = besicovitchDist y x := by
  simp only [besicovitchDist_def, dist_comm]

/-- On a bounded pseudometric space, `Dynamics.besicovitchDist` is at most `Metric.diam univ`. -/
theorem besicovitchDist_le_diam [BoundedSpace X] (x y : ℕ → X) :
    besicovitchDist x y ≤ Metric.diam (Set.univ : Set X) :=
  limsup_le_of_le (isCoboundedUnder_cesaroAvg x y) (Eventually.of_forall (cesaroAvg_le_diam x y))

/-- Triangle inequality for `Dynamics.besicovitchDist` on a bounded pseudometric space. -/
theorem besicovitchDist_triangle [BoundedSpace X] (x y z : ℕ → X) :
    besicovitchDist x z ≤ besicovitchDist x y + besicovitchDist y z := by
  have hle : ∀ n : ℕ, (∑ j ∈ Finset.range n, dist (x j) (z j)) / (n : ℝ) ≤
      (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ) +
        (∑ j ∈ Finset.range n, dist (y j) (z j)) / (n : ℝ) := fun n ↦ by
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ ↦ dist_triangle (x j) (y j) (z j)) (Nat.cast_nonneg n)
  exact (limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_cesaroAvg x z)
    (isBoundedUnder_le_add (isBoundedUnder_cesaroAvg x y) (isBoundedUnder_cesaroAvg y z))).trans
    (limsup_add_le (isBoundedUnder_ge_cesaroAvg x y) (isBoundedUnder_cesaroAvg x y)
      (isCoboundedUnder_cesaroAvg y z) (isBoundedUnder_cesaroAvg y z))

/-- If `dist (x n) (y n) → 0`, then `besicovitchDist x y = 0`. -/
theorem besicovitchDist_eq_zero_of_tendsto_zero {x y : ℕ → X}
    (htend : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) : besicovitchDist x y = 0 := by
  have hcesaro :
      Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε; obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
    let C : ℝ := ∑ j ∈ Finset.range N, dist (x j) (y j)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
    refine ⟨max N (max 1 M), fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr ((le_max_left 1 M).trans ((le_max_right _ _).trans hn))
    have hnM : (2 * C / ε : ℝ) < n :=
      hM.trans_le (Nat.cast_le.mpr ((le_max_right 1 M).trans ((le_max_right _ _).trans hn)))
    have htail : ∑ j ∈ Finset.Ico N n, dist (x j) (y j) ≤ (ε / 2) * (n : ℝ) :=
      (Finset.sum_le_sum fun j hj ↦ by
        simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using
          (hN j (Finset.mem_Ico.mp hj).1).le).trans
        (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
            gcongr; exact Nat.sub_le n N)
    have hC_lt : C / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]; linarith [(div_lt_iff₀ hε).mp hnM]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (cesaroAvg_nonneg x y n),
      ← Finset.sum_range_add_sum_Ico _ hnN, add_div]
    linarith [(div_le_iff₀ hn_pos).mpr htail]
  exact hcesaro.limsup_eq

/-- Nonnegativity of `Dynamics.orbitBesicovitchDist`. -/
theorem orbitBesicovitchDist_nonneg (T : X → X) (x y : X) : 0 ≤ orbitBesicovitchDist T x y :=
  besicovitchDist_nonneg _ _

/-- Self-distance vanishes for `Dynamics.orbitBesicovitchDist`. -/
@[simp] theorem orbitBesicovitchDist_self (T : X → X) (x : X) : orbitBesicovitchDist T x x = 0 :=
  besicovitchDist_self _

/-- Symmetry of `Dynamics.orbitBesicovitchDist`. -/
theorem orbitBesicovitchDist_comm (T : X → X) (x y : X) :
    orbitBesicovitchDist T x y = orbitBesicovitchDist T y x := besicovitchDist_comm _ _

/-- Upper diameter bound for `Dynamics.orbitBesicovitchDist`. -/
theorem orbitBesicovitchDist_le_diam [BoundedSpace X] (T : X → X) (x y : X) :
    orbitBesicovitchDist T x y ≤ Metric.diam (Set.univ : Set X) := besicovitchDist_le_diam _ _

/-- Triangle inequality for `Dynamics.orbitBesicovitchDist`. -/
theorem orbitBesicovitchDist_triangle [BoundedSpace X] (T : X → X) (x y z : X) :
    orbitBesicovitchDist T x z ≤ orbitBesicovitchDist T x y + orbitBesicovitchDist T y z :=
  besicovitchDist_triangle _ _ _

end BesicovitchDist

/-! ### Density-Threshold Besicovitch Pseudometric -/

section BesicovitchDensityDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Density-threshold Besicovitch pseudometric on `ℕ → X`:
`inf {δ > 0 | upperAsymptoticDensity {k | δ ≤ dist (x k) (y k)} < δ}`. -/
noncomputable def besicovitchDensityDist (x y : ℕ → X) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ upperAsymptoticDensity {k : ℕ | δ ≤ dist (x k) (y k)} < δ}

/-- Unfolding lemma for `Dynamics.besicovitchDensityDist`. -/
theorem besicovitchDensityDist_def (x y : ℕ → X) : besicovitchDensityDist x y =
    sInf {δ : ℝ | 0 < δ ∧ upperAsymptoticDensity {k : ℕ | δ ≤ dist (x k) (y k)} < δ} := rfl

/-- Dynamical density-threshold Besicovitch pseudometric on orbits of `T : X → X`. -/
noncomputable def orbitBesicovitchDensityDist (T : X → X) (x y : X) : ℝ :=
  besicovitchDensityDist (fun n ↦ T^[n] x) (fun n ↦ T^[n] y)

/-- Unfolding lemma for `Dynamics.orbitBesicovitchDensityDist`. -/
theorem orbitBesicovitchDensityDist_def (T : X → X) (x y : X) : orbitBesicovitchDensityDist T x y =
    besicovitchDensityDist (fun n ↦ T^[n] x) (fun n ↦ T^[n] y) := rfl

private lemma densitySet_nonempty (x y : ℕ → X) :
    {δ : ℝ | 0 < δ ∧ upperAsymptoticDensity {k : ℕ | δ ≤ dist (x k) (y k)} < δ}.Nonempty :=
  ⟨2, by norm_num, (upperAsymptoticDensity_le_one _).trans_lt (by norm_num)⟩

private lemma densitySet_bddBelow (x y : ℕ → X) :
    BddBelow {δ : ℝ | 0 < δ ∧ upperAsymptoticDensity {k : ℕ | δ ≤ dist (x k) (y k)} < δ} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Nonnegativity of `Dynamics.besicovitchDensityDist`. -/
theorem besicovitchDensityDist_nonneg (x y : ℕ → X) : 0 ≤ besicovitchDensityDist x y :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- `Dynamics.besicovitchDensityDist` is bounded above by `1`. -/
theorem besicovitchDensityDist_le_one (x y : ℕ → X) : besicovitchDensityDist x y ≤ 1 :=
  le_of_forall_pos_le_add fun ε hε ↦ csInf_le (densitySet_bddBelow x y)
    ⟨by linarith, (upperAsymptoticDensity_le_one _).trans_lt (by linarith)⟩

/-- Upper bound for `Dynamics.besicovitchDensityDist` from a density-threshold witness. -/
theorem besicovitchDensityDist_le_of_upperAsymptoticDensity_lt {x y : ℕ → X} {δ : ℝ} (hδ : 0 < δ)
    (hd : upperAsymptoticDensity {k : ℕ | δ ≤ dist (x k) (y k)} < δ) :
    besicovitchDensityDist x y ≤ δ := csInf_le (densitySet_bddBelow x y) ⟨hδ, hd⟩

/-- Witness extraction below an upper bound on `Dynamics.besicovitchDensityDist`. -/
theorem exists_upperAsymptoticDensity_lt_of_lt {x y : ℕ → X} {r : ℝ}
    (hr : besicovitchDensityDist x y < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ upperAsymptoticDensity {k : ℕ | δ ≤ dist (x k) (y k)} < δ :=
  let ⟨δ, ⟨hδ0, hδd⟩, hδr⟩ :=
    (csInf_lt_iff (densitySet_bddBelow x y) (densitySet_nonempty x y)).mp hr
  ⟨δ, hδ0, hδr, hδd⟩

/-- Self-distance vanishes for `Dynamics.besicovitchDensityDist`. -/
@[simp] theorem besicovitchDensityDist_self (x : ℕ → X) : besicovitchDensityDist x x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (besicovitchDensityDist_nonneg x x)
  rw [zero_add]; refine besicovitchDensityDist_le_of_upperAsymptoticDensity_lt hε ?_
  have hempty : {k : ℕ | ε ≤ dist (x k) (x k)} = ∅ := by ext k; simp [hε.not_ge]
  rwa [hempty, upperAsymptoticDensity_empty]

/-- Symmetry of `Dynamics.besicovitchDensityDist`. -/
theorem besicovitchDensityDist_comm (x y : ℕ → X) :
    besicovitchDensityDist x y = besicovitchDensityDist y x := by
  simp only [besicovitchDensityDist_def, dist_comm]

/-- Triangle inequality for `Dynamics.besicovitchDensityDist`. -/
theorem besicovitchDensityDist_triangle (x y z : ℕ → X) :
    besicovitchDensityDist x z ≤ besicovitchDensityDist x y + besicovitchDensityDist y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁0, _, hδ₁d⟩ := exists_upperAsymptoticDensity_lt_of_lt
    (lt_add_of_pos_right (besicovitchDensityDist x y) (half_pos hε))
  obtain ⟨δ₂, hδ₂0, _, hδ₂d⟩ := exists_upperAsymptoticDensity_lt_of_lt
    (lt_add_of_pos_right (besicovitchDensityDist y z) (half_pos hε))
  have hsub : {k : ℕ | δ₁ + δ₂ ≤ dist (x k) (z k)} ⊆
      {k : ℕ | δ₁ ≤ dist (x k) (y k)} ∪ {k : ℕ | δ₂ ≤ dist (y k) (z k)} := fun k hk ↦ by
    by_contra hmem; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hmem
    linarith [dist_triangle (x k) (y k) (z k), show δ₁ + δ₂ ≤ dist (x k) (z k) from hk]
  have hd : upperAsymptoticDensity {k : ℕ | δ₁ + δ₂ ≤ dist (x k) (z k)} < δ₁ + δ₂ :=
    (upperAsymptoticDensity_mono hsub).trans_lt
      ((upperAsymptoticDensity_union_le _ _).trans_lt (add_lt_add hδ₁d hδ₂d))
  linarith [besicovitchDensityDist_le_of_upperAsymptoticDensity_lt (add_pos hδ₁0 hδ₂0) hd]

/-- Nonnegativity of `Dynamics.orbitBesicovitchDensityDist`. -/
theorem orbitBesicovitchDensityDist_nonneg (T : X → X) (x y : X) :
    0 ≤ orbitBesicovitchDensityDist T x y := besicovitchDensityDist_nonneg _ _

/-- Upper unit bound for `Dynamics.orbitBesicovitchDensityDist`. -/
theorem orbitBesicovitchDensityDist_le_one (T : X → X) (x y : X) :
    orbitBesicovitchDensityDist T x y ≤ 1 := besicovitchDensityDist_le_one _ _

/-- Self-distance vanishes for `Dynamics.orbitBesicovitchDensityDist`. -/
@[simp] theorem orbitBesicovitchDensityDist_self (T : X → X) (x : X) :
    orbitBesicovitchDensityDist T x x = 0 := besicovitchDensityDist_self _

/-- Symmetry of `Dynamics.orbitBesicovitchDensityDist`. -/
theorem orbitBesicovitchDensityDist_comm (T : X → X) (x y : X) :
    orbitBesicovitchDensityDist T x y = orbitBesicovitchDensityDist T y x :=
  besicovitchDensityDist_comm _ _

/-- Triangle inequality for `Dynamics.orbitBesicovitchDensityDist`. -/
theorem orbitBesicovitchDensityDist_triangle (T : X → X) (x y z : X) :
    orbitBesicovitchDensityDist T x z ≤
      orbitBesicovitchDensityDist T x y + orbitBesicovitchDensityDist T y z :=
  besicovitchDensityDist_triangle _ _ _

end BesicovitchDensityDist

/-! ### Kwietniak–Łącka–Oprocha Uniform Equivalence -/

section UniformEquivalence

variable {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]

/-- Kwietniak–Łącka–Oprocha lower comparison (`[KLO17, Lemma 2]`): on any bounded pseudometric
space, `(besicovitchDensityDist x y) ^ 2 ≤ besicovitchDist x y`. -/
theorem besicovitchDensityDist_sq_le_besicovitchDist (x y : ℕ → X) :
    (besicovitchDensityDist x y) ^ 2 ≤ besicovitchDist x y := by
  by_cases h0 : besicovitchDensityDist x y = 0
  · simp [h0, besicovitchDist_nonneg]
  have hpos := lt_of_le_of_ne (besicovitchDensityDist_nonneg x y) (Ne.symm h0)
  have hlt : ∀ r : ℝ, 0 < r → r < besicovitchDensityDist x y → r ^ 2 ≤ besicovitchDist x y := by
    intro r hr0 hr; classical
    let A : Set ℕ := {k : ℕ | r ≤ dist (x k) (y k)}
    let u (n : ℕ) : ℝ :=
      (@Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)).card / (n : ℝ)
    have hr_le_d : r ≤ upperAsymptoticDensity A := by
      by_contra hnot; push Not at hnot
      exact (besicovitchDensityDist_le_of_upperAsymptoticDensity_lt hr0 hnot).not_gt hr
    have hterm : ∀ n : ℕ, u n * r ≤ (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ) := fun n ↦ by
      dsimp [u]; rw [div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      let S := @Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)
      calc (S.card : ℝ) * r = ∑ _j ∈ S, r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S, dist (x j) (y j) := Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j ∈ Finset.range n, dist (x j) (y j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ dist_nonneg
    have hmul_le : upperAsymptoticDensity A * r ≤ limsup (fun n ↦ u n * r) atTop := by
      have hconst := le_limsup_mul (f := atTop) (u := u) (v := fun _ ↦ r)
        (Frequently.of_forall (densityRatio_nonneg A)) (isBoundedUnder_densityRatio A)
        (Eventually.of_forall fun _ ↦ hr0.le) isBoundedUnder_const
      simpa [upperAsymptoticDensity_def, u, liminf_const, Pi.mul_def] using hconst
    exact (sq r).symm ▸ (mul_le_mul_of_nonneg_right hr_le_d hr0.le).trans (hmul_le.trans
      (limsup_le_limsup (Eventually.of_forall hterm) (isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun n ↦ mul_nonneg (densityRatio_nonneg A n) hr0.le))
        (isBoundedUnder_cesaroAvg x y)))
  by_contra hnot; push Not at hnot
  set d := besicovitchDensityDist x y
  set ε := min (d / 2) ((d ^ 2 - besicovitchDist x y) / (4 * d))
  have hε0 : 0 < ε := lt_min (half_pos hpos) (div_pos (sub_pos.mpr hnot) (by linarith))
  have hε_bound : 4 * d * ε ≤ d ^ 2 - besicovitchDist x y :=
    (le_div_iff₀' (by linarith)).mp (min_le_right _ _)
  have hsq := hlt (d - ε) (sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self hpos)))
    (sub_lt_self d hε0)
  nlinarith [sq_nonneg ε]

/-- Kwietniak–Łącka–Oprocha upper comparison (`[KLO17, Lemma 2]`): on any bounded pseudometric
space, `besicovitchDist x y ≤ (1 + Metric.diam (Set.univ : Set X)) * besicovitchDensityDist x y`.
-/
theorem besicovitchDist_le_add_diam_mul_besicovitchDensityDist (x y : ℕ → X) :
    besicovitchDist x y ≤ (1 + Metric.diam (Set.univ : Set X)) * besicovitchDensityDist x y := by
  classical
  set D : ℝ := Metric.diam (Set.univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1D : 0 < 1 + D := by linarith
  obtain ⟨δ, _, hδlt, hδd⟩ := exists_upperAsymptoticDensity_lt_of_lt
    (lt_add_of_pos_right (besicovitchDensityDist x y) (div_pos hε h1D))
  let A : Set ℕ := {k : ℕ | δ ≤ dist (x k) (y k)}
  have hev_ratio : ∀ᶠ n in atTop,
      (@Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)).card /
        (n : ℝ) < δ := eventually_lt_of_limsup_lt hδd (isBoundedUnder_densityRatio A)
  have hev_avg : ∀ᶠ n in atTop,
      (∑ j ∈ Finset.range n, dist (x j) (y j)) / (n : ℝ) ≤ (1 + D) * δ := by
    filter_upwards [hev_ratio, eventually_ge_atTop 1] with n hn_rat hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let S : Finset ℕ := @Finset.filter ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)
    let T : Finset ℕ := Finset.range n \ S
    have hS : ∑ j ∈ S, dist (x j) (y j) ≤ (S.card : ℝ) * D :=
      (Finset.sum_le_sum fun _ _ ↦ Metric.dist_le_diam_of_mem hbdd (Set.mem_univ _)
        (Set.mem_univ _)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hT : ∑ j ∈ T, dist (x j) (y j) ≤ (n : ℝ) * δ :=
      (Finset.sum_le_sum fun j hj ↦ by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp hj).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hlt.le⟩)).trans
        (by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr; simpa [Finset.card_range] using
            (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card (Finset.sdiff_subset : T ⊆ _)))
    rw [div_le_iff₀ hn_pos, ← Finset.union_sdiff_of_subset
      (@Finset.filter_subset ℕ (fun k ↦ k ∈ A) (Classical.decPred _) (Finset.range n)),
      Finset.sum_union disjoint_sdiff_self_right]
    calc ∑ j ∈ S, dist (x j) (y j) + ∑ j ∈ T, dist (x j) (y j)
        ≤ (S.card : ℝ) * D + (n : ℝ) * δ := add_le_add hS hT
      _ = (((S.card : ℝ) / (n : ℝ)) * D + δ) * (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ (δ * D + δ) * (n : ℝ) := by gcongr
      _ = (1 + D) * δ * (n : ℝ) := by ring
  have hmul_lt : (1 + D) * δ < (1 + D) * besicovitchDensityDist x y + ε := by
    nlinarith [mul_lt_mul_of_pos_left hδlt h1D, mul_div_cancel₀ ε h1D.ne']
  exact (limsup_le_of_le (isCoboundedUnder_cesaroAvg x y) hev_avg).trans hmul_lt.le

/-- Control of `Dynamics.besicovitchDist` by `Dynamics.besicovitchDensityDist`. -/
theorem besicovitchDist_lt_of_besicovitchDensityDist_lt {x y : ℕ → X} {ε : ℝ}
    (h : besicovitchDensityDist x y < ε / (1 + Metric.diam (Set.univ : Set X))) :
    besicovitchDist x y < ε := by
  have h1D : 0 < 1 + Metric.diam (Set.univ : Set X) := by
    linarith [Metric.diam_nonneg (s := (Set.univ : Set X))]
  exact (besicovitchDist_le_add_diam_mul_besicovitchDensityDist x y).trans_lt
    ((mul_lt_mul_of_pos_left h h1D).trans_eq (mul_div_cancel₀ _ h1D.ne'))

/-- Control of `Dynamics.besicovitchDensityDist` by `Dynamics.besicovitchDist`. -/
theorem besicovitchDensityDist_lt_of_besicovitchDist_lt {x y : ℕ → X} {ε : ℝ} (hε : 0 < ε)
    (h : besicovitchDist x y < ε ^ 2) : besicovitchDensityDist x y < ε := by
  have hsq := (besicovitchDensityDist_sq_le_besicovitchDist x y).trans_lt h
  by_contra hnot; push Not at hnot; exact (pow_le_pow_left₀ hε.le hnot 2).not_gt hsq

/-- On a bounded pseudometric space, `besicovitchDist x y = 0` iff
`besicovitchDensityDist x y = 0`. -/
theorem besicovitchDist_eq_zero_iff_besicovitchDensityDist_eq_zero (x y : ℕ → X) :
    besicovitchDist x y = 0 ↔ besicovitchDensityDist x y = 0 :=
  ⟨fun h ↦ sq_eq_zero_iff.mp (le_antisymm
    ((besicovitchDensityDist_sq_le_besicovitchDist x y).trans_eq h) (sq_nonneg _)),
  fun h ↦ le_antisymm
    (by simpa [h] using besicovitchDist_le_add_diam_mul_besicovitchDensityDist x y)
    (besicovitchDist_nonneg x y)⟩

end UniformEquivalence

/-! ### Generic Bounded Hausdorff Pseudometric -/

section BoundedHausdorff

/-- Directed Hausdorff distance between `A B : Set α` with respect to an explicit function
`d : α → α → ℝ`, avoiding typeclass diamonds when multiple pseudometrics coexist. -/
noncomputable def boundedDirectedDist {α : Type*} (d : α → α → ℝ) (A B : Set α) : ℝ :=
  sSup {r : ℝ | ∃ a ∈ A, r = sInf {d a b | b ∈ B}}

/-- Unfolding lemma for `Dynamics.boundedDirectedDist`. -/
theorem boundedDirectedDist_def {α : Type*} (d : α → α → ℝ) (A B : Set α) :
    boundedDirectedDist d A B = sSup {r : ℝ | ∃ a ∈ A, r = sInf {d a b | b ∈ B}} := rfl

/-- Symmetric bounded Hausdorff distance between `A B : Set α` for an explicit `d`. -/
noncomputable def boundedHausdorffDist {α : Type*} (d : α → α → ℝ) (A B : Set α) : ℝ :=
  max (boundedDirectedDist d A B) (boundedDirectedDist d B A)

/-- Unfolding lemma for `Dynamics.boundedHausdorffDist`. -/
theorem boundedHausdorffDist_def {α : Type*} (d : α → α → ℝ) (A B : Set α) :
    boundedHausdorffDist d A B = max (boundedDirectedDist d A B) (boundedDirectedDist d B A) := rfl

private lemma bddBelow_distSet {α : Type*} {d : α → α → ℝ} {a : α} {B : Set α}
    (hd : ∀ b ∈ B, 0 ≤ d a b) : BddBelow {d a b | b ∈ B} :=
  ⟨0, fun _ ⟨b, hb, hdb⟩ ↦ hdb ▸ hd b hb⟩

private lemma bddAbove_directedSet {α : Type*} {d : α → α → ℝ} {A B : Set α}
    (hd_nonneg : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ d a b) (hd_bdd : ∃ M : ℝ, ∀ a ∈ A, ∀ b ∈ B, d a b ≤ M) :
    BddAbove {r : ℝ | ∃ a ∈ A, r = sInf {d a b | b ∈ B}} := by
  obtain ⟨M, hM⟩ := hd_bdd
  refine ⟨max M 0, fun _ ⟨a, ha, hr⟩ ↦ hr ▸ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp
  · exact le_max_of_le_left
      ((csInf_le (bddBelow_distSet (hd_nonneg a ha)) ⟨b₀, hb₀, rfl⟩).trans (hM a ha b₀ hb₀))

/-- Nonnegativity of `Dynamics.boundedDirectedDist` for nonnegative `d`. -/
theorem boundedDirectedDist_nonneg {α : Type*} {d : α → α → ℝ} {A B : Set α}
    (hd : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ d a b) : 0 ≤ boundedDirectedDist d A B :=
  Real.sSup_nonneg fun _ ⟨a, ha, hr⟩ ↦
    hr ▸ Real.sInf_nonneg fun _ ⟨b, hb, hdb⟩ ↦ hdb ▸ hd a ha b hb

/-- Nonnegativity of `Dynamics.boundedHausdorffDist` for nonnegative `d`. -/
theorem boundedHausdorffDist_nonneg {α : Type*} {d : α → α → ℝ} {A B : Set α}
    (hd : ∀ x y, 0 ≤ d x y) : 0 ≤ boundedHausdorffDist d A B :=
  le_max_of_le_left (boundedDirectedDist_nonneg fun a _ b _ ↦ hd a b)

/-- Left empty-set simplification for `Dynamics.boundedDirectedDist`. -/
@[simp] theorem boundedDirectedDist_empty_left {α : Type*} (d : α → α → ℝ) (B : Set α) :
    boundedDirectedDist d ∅ B = 0 := by simp [boundedDirectedDist_def]

/-- Right empty-set simplification for `Dynamics.boundedDirectedDist`. -/
@[simp] theorem boundedDirectedDist_empty_right {α : Type*} (d : α → α → ℝ) (A : Set α) :
    boundedDirectedDist d A ∅ = 0 := by
  refine le_antisymm ?_ (boundedDirectedDist_nonneg fun _ _ _ hb ↦ hb.elim)
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · exact csSup_le ⟨0, a₀, ha₀, by simp⟩ fun _ ⟨_, _, hr⟩ ↦ by simp [hr]

/-- Left empty-set simplification for `Dynamics.boundedHausdorffDist`. -/
@[simp] theorem boundedHausdorffDist_empty_left {α : Type*} (d : α → α → ℝ) (B : Set α) :
    boundedHausdorffDist d ∅ B = 0 := by simp [boundedHausdorffDist_def]

/-- Right empty-set simplification for `Dynamics.boundedHausdorffDist`. -/
@[simp] theorem boundedHausdorffDist_empty_right {α : Type*} (d : α → α → ℝ) (A : Set α) :
    boundedHausdorffDist d A ∅ = 0 := by simp [boundedHausdorffDist_def]

/-- Symmetry of `Dynamics.boundedHausdorffDist`. -/
theorem boundedHausdorffDist_comm {α : Type*} (d : α → α → ℝ) (A B : Set α) :
    boundedHausdorffDist d A B = boundedHausdorffDist d B A := max_comm _ _

/-- Directed self-distance vanishes when `d` is nonnegative on `A` and vanishes on the diagonal. -/
theorem boundedDirectedDist_self {α : Type*} {d : α → α → ℝ} {A : Set α}
    (hd_nonneg : ∀ a ∈ A, ∀ b ∈ A, 0 ≤ d a b) (hd_self : ∀ a ∈ A, d a a = 0) :
    boundedDirectedDist d A A = 0 := by
  refine le_antisymm ?_ (boundedDirectedDist_nonneg hd_nonneg)
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · exact csSup_le ⟨sInf {d a₀ b | b ∈ A}, a₀, ha₀, rfl⟩ fun _ ⟨a, ha, hr⟩ ↦
      hr ▸ csInf_le (bddBelow_distSet (hd_nonneg a ha)) ⟨a, ha, hd_self a ha⟩

/-- Self-distance vanishes for `Dynamics.boundedHausdorffDist`. -/
theorem boundedHausdorffDist_self {α : Type*} {d : α → α → ℝ} {A : Set α}
    (hd_nonneg : ∀ a ∈ A, ∀ b ∈ A, 0 ≤ d a b) (hd_self : ∀ a ∈ A, d a a = 0) :
    boundedHausdorffDist d A A = 0 := by
  simp [boundedHausdorffDist_def, boundedDirectedDist_self hd_nonneg hd_self]

/-- Characterization of `boundedDirectedDist d A B ≤ c`. -/
theorem boundedDirectedDist_le_iff {α : Type*} {d : α → α → ℝ} {A B : Set α}
    (hAne : A.Nonempty) (hd_nonneg : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ d a b)
    (hd_bdd : ∃ M : ℝ, ∀ a ∈ A, ∀ b ∈ B, d a b ≤ M) {c : ℝ} :
    boundedDirectedDist d A B ≤ c ↔ ∀ a ∈ A, sInf {d a b | b ∈ B} ≤ c := by
  obtain ⟨a₀, ha₀⟩ := hAne
  rw [boundedDirectedDist_def,
    csSup_le_iff (bddAbove_directedSet hd_nonneg hd_bdd) ⟨_, a₀, ha₀, rfl⟩]
  simp only [Set.mem_ofPred_eq, forall_exists_index, and_imp]
  exact ⟨fun h a ha ↦ h (sInf {d a b | b ∈ B}) a ha rfl, fun h _ a ha hr ↦ hr ▸ h a ha⟩

/-- Characterization of `boundedHausdorffDist d A B ≤ c`. -/
theorem boundedHausdorffDist_le_iff {α : Type*} {d : α → α → ℝ} {A B : Set α}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_bdd : ∃ M : ℝ, ∀ x y, d x y ≤ M) {c : ℝ} :
    boundedHausdorffDist d A B ≤ c ↔
      (∀ a ∈ A, sInf {d a b | b ∈ B} ≤ c) ∧ (∀ b ∈ B, sInf {d b a | a ∈ A} ≤ c) := by
  rw [boundedHausdorffDist_def, max_le_iff,
    boundedDirectedDist_le_iff hAne (fun a _ b _ ↦ hd_nonneg a b)
      ⟨hd_bdd.choose, fun a _ b _ ↦ hd_bdd.choose_spec a b⟩,
    boundedDirectedDist_le_iff hBne (fun b _ a _ ↦ hd_nonneg b a)
      ⟨hd_bdd.choose, fun b _ a _ ↦ hd_bdd.choose_spec b a⟩]

/-- Upper bound for `Dynamics.boundedDirectedDist` from pointwise point-to-set bounds. -/
theorem boundedDirectedDist_le_of_sup_inf {α : Type*} {d : α → α → ℝ} {A B : Set α} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a ∈ A, sInf {d a b | b ∈ B} ≤ c) : boundedDirectedDist d A B ≤ c := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simpa using hc
  · exact csSup_le ⟨_, a₀, ha₀, rfl⟩ fun _ ⟨a, ha, hr⟩ ↦ hr ▸ h a ha

/-- Upper bound for `Dynamics.boundedHausdorffDist` from pointwise point-to-set bounds. -/
theorem boundedHausdorffDist_le_of_sup_inf {α : Type*} {d : α → α → ℝ} {A B : Set α} {c : ℝ}
    (hc : 0 ≤ c) (hAB : ∀ a ∈ A, sInf {d a b | b ∈ B} ≤ c)
    (hBA : ∀ b ∈ B, sInf {d b a | a ∈ A} ≤ c) : boundedHausdorffDist d A B ≤ c :=
  max_le (boundedDirectedDist_le_of_sup_inf hc hAB) (boundedDirectedDist_le_of_sup_inf hc hBA)

/-- Upper bound for `Dynamics.boundedDirectedDist` from `∀ a ∈ A, ∃ b ∈ B, d a b ≤ c`. -/
theorem boundedDirectedDist_le_of_forall_exists {α : Type*} {d : α → α → ℝ} {A B : Set α} {c : ℝ}
    (hc : 0 ≤ c) (hd_nonneg : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ d a b) (h : ∀ a ∈ A, ∃ b ∈ B, d a b ≤ c) :
    boundedDirectedDist d A B ≤ c :=
  boundedDirectedDist_le_of_sup_inf hc fun a ha ↦ let ⟨b, hb, hbc⟩ := h a ha
    (csInf_le (bddBelow_distSet (hd_nonneg a ha)) ⟨b, hb, rfl⟩).trans hbc

/-- Upper bound for `Dynamics.boundedHausdorffDist` from bidirectional witness matching. -/
theorem boundedHausdorffDist_le_of_forall_exists {α : Type*} {d : α → α → ℝ} {A B : Set α} {c : ℝ}
    (hc : 0 ≤ c) (hd_nonneg : ∀ x y, 0 ≤ d x y) (hAB : ∀ a ∈ A, ∃ b ∈ B, d a b ≤ c)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, d b a ≤ c) : boundedHausdorffDist d A B ≤ c :=
  max_le (boundedDirectedDist_le_of_forall_exists hc (fun a _ b _ ↦ hd_nonneg a b) hAB)
    (boundedDirectedDist_le_of_forall_exists hc (fun b _ a _ ↦ hd_nonneg b a) hBA)

/-- If `A ⊆ B` and `d` is nonnegative and vanishes on `A`, `boundedDirectedDist d A B = 0`. -/
theorem boundedDirectedDist_eq_zero_of_subset {α : Type*} {d : α → α → ℝ} {A B : Set α}
    (hAB : A ⊆ B) (hd_nonneg : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ d a b) (hd_self : ∀ a ∈ A, d a a = 0) :
    boundedDirectedDist d A B = 0 :=
  le_antisymm (boundedDirectedDist_le_of_forall_exists le_rfl hd_nonneg fun a ha ↦
    ⟨a, hAB ha, (hd_self a ha).le⟩) (boundedDirectedDist_nonneg hd_nonneg)

/-- If `A ⊆ B` and `B ⊆ A`, `boundedHausdorffDist d A B = 0` when `d` vanishes on the diagonal. -/
theorem boundedHausdorffDist_eq_zero_of_subset {α : Type*} {d : α → α → ℝ} {A B : Set α}
    (hAB : A ⊆ B) (hBA : B ⊆ A) (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_self : ∀ x, d x x = 0) :
    boundedHausdorffDist d A B = 0 := by
  rw [Set.Subset.antisymm hAB hBA,
    boundedHausdorffDist_self (fun a _ b _ ↦ hd_nonneg a b) (fun a _ ↦ hd_self a)]

/-- Left-hand monotonicity of `Dynamics.boundedDirectedDist`. -/
theorem boundedDirectedDist_mono_left {α : Type*} {d : α → α → ℝ} {A₁ A₂ B : Set α}
    (hsub : A₁ ⊆ A₂) (hd_nonneg : ∀ a ∈ A₂, ∀ b ∈ B, 0 ≤ d a b)
    (hd_bdd : ∃ M : ℝ, ∀ a ∈ A₂, ∀ b ∈ B, d a b ≤ M) :
    boundedDirectedDist d A₁ B ≤ boundedDirectedDist d A₂ B := by
  rcases A₁.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simpa using boundedDirectedDist_nonneg hd_nonneg
  · exact csSup_le_csSup (bddAbove_directedSet hd_nonneg hd_bdd) ⟨_, a₀, ha₀, rfl⟩
      fun _ ⟨a, ha, hr⟩ ↦ ⟨a, hsub ha, hr⟩

/-- Right-hand antitonicity of `Dynamics.boundedDirectedDist` for nonempty `B₁ ⊆ B₂`. -/
theorem boundedDirectedDist_antitone_right {α : Type*} {d : α → α → ℝ} {A B₁ B₂ : Set α}
    (hB₁ne : B₁.Nonempty) (hsub : B₁ ⊆ B₂) (hd_nonneg : ∀ a ∈ A, ∀ b ∈ B₂, 0 ≤ d a b)
    (hd_bdd : ∃ M : ℝ, ∀ a ∈ A, ∀ b ∈ B₁, d a b ≤ M) :
    boundedDirectedDist d A B₂ ≤ boundedDirectedDist d A B₁ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · obtain ⟨b₀, hb₀⟩ := hB₁ne
    refine csSup_le ⟨_, a₀, ha₀, rfl⟩ fun _ ⟨a, ha, hr⟩ ↦ hr ▸ ?_
    have hinf_le : sInf {d a b | b ∈ B₂} ≤ sInf {d a b | b ∈ B₁} :=
      csInf_le_csInf (bddBelow_distSet (hd_nonneg a ha)) ⟨d a b₀, b₀, hb₀, rfl⟩
        fun _ ⟨b, hb, hdb⟩ ↦ ⟨b, hsub hb, hdb⟩
    exact hinf_le.trans (le_csSup
      (bddAbove_directedSet (fun a' ha' b' hb' ↦ hd_nonneg a' ha' b' (hsub hb')) hd_bdd)
      ⟨a, ha, rfl⟩)

/-- Triangle inequality for `Dynamics.boundedDirectedDist`. -/
theorem boundedDirectedDist_triangle {α : Type*} {d : α → α → ℝ} {A B C : Set α}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hCne : C.Nonempty) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_bdd : ∃ M : ℝ, ∀ x y, d x y ≤ M) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) :
    boundedDirectedDist d A C ≤ boundedDirectedDist d A B + boundedDirectedDist d B C := by
  obtain ⟨M, hM⟩ := hd_bdd
  rw [boundedDirectedDist_le_iff hAne (fun a _ c _ ↦ hd_nonneg a c) ⟨M, fun a _ c _ ↦ hM a c⟩]
  intro a ha
  have hBdd (U V : Set α) := bddAbove_directedSet (A := U) (B := V)
    (fun x _ y _ ↦ hd_nonneg x y) ⟨M, fun x _ y _ ↦ hM x y⟩
  have hstep1 : ∀ b ∈ B, sInf {d a c | c ∈ C} - d a b ≤ boundedDirectedDist d B C := fun b hb ↦ by
    obtain ⟨c₀, hc₀⟩ := hCne
    have hinf_le : sInf {d a c | c ∈ C} - d a b ≤ sInf {d b c | c ∈ C} :=
      le_csInf ⟨d b c₀, c₀, hc₀, rfl⟩ fun _ ⟨c, hc, hbc⟩ ↦ by
        rw [← hbc]
        linarith [csInf_le (bddBelow_distSet fun c' _ ↦ hd_nonneg a c') ⟨c, hc, rfl⟩, hd_tri a b c]
    exact hinf_le.trans (le_csSup (hBdd B C) ⟨b, hb, rfl⟩)
  obtain ⟨b₀, hb₀⟩ := hBne
  have hstep2 : sInf {d a c | c ∈ C} - boundedDirectedDist d B C ≤ sInf {d a b | b ∈ B} :=
    le_csInf ⟨d a b₀, b₀, hb₀, rfl⟩ fun _ ⟨b, hb, hdb⟩ ↦ by rw [← hdb]; linarith [hstep1 b hb]
  exact (sub_le_iff_le_add.mp hstep2).trans (add_le_add (le_csSup (hBdd A B) ⟨a, ha, rfl⟩) le_rfl)

/-- Triangle inequality for `Dynamics.boundedHausdorffDist` for symmetric `d`. -/
theorem boundedHausdorffDist_triangle {α : Type*} {d : α → α → ℝ} {A B C : Set α}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hCne : C.Nonempty) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_bdd : ∃ M : ℝ, ∀ x y, d x y ≤ M) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) :
    boundedHausdorffDist d A C ≤ boundedHausdorffDist d A B + boundedHausdorffDist d B C := by
  rw [boundedHausdorffDist_def]
  exact max_le
    ((boundedDirectedDist_triangle hAne hBne hCne hd_nonneg hd_bdd hd_tri).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((boundedDirectedDist_triangle hCne hBne hAne hd_nonneg hd_bdd hd_tri).trans
      ((add_le_add (le_max_right _ _) (le_max_right _ _)).trans_eq (add_comm _ _)))

/-- For a nonempty set `B` in a pseudometric space, `sInf ((fun b ↦ dist x b) '' B) = 0` iff
`x ∈ closure B`. -/
theorem sInf_dist_eq_zero_iff_mem_closure {α : Type*} [PseudoMetricSpace α] {x : α} {B : Set α}
    (hBne : B.Nonempty) : sInf ((fun b ↦ dist x b) '' B) = 0 ↔ x ∈ closure B := by
  have hbdd : BddBelow ((fun b ↦ dist x b) '' B) := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ dist_nonneg⟩
  have hne : ((fun b ↦ dist x b) '' B).Nonempty := let ⟨b₀, hb₀⟩ := hBne; ⟨dist x b₀, b₀, hb₀, rfl⟩
  rw [Metric.mem_closure_iff]
  refine ⟨fun hinf ε hε ↦ let ⟨_, ⟨b, hb, rfl⟩, hlt⟩ := (csInf_lt_iff hbdd hne).mp (hinf.symm ▸ hε);
    ⟨b, hb, hlt⟩, fun hmem ↦ le_antisymm (le_of_forall_pos_le_add fun ε hε ↦
      let ⟨b, hb, hlt⟩ := hmem ε hε; (zero_add ε).symm ▸ (csInf_le hbdd ⟨b, hb, rfl⟩).trans hlt.le)
    (Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ dist_nonneg)⟩

/-- Separation of `Dynamics.boundedDirectedDist` for `dist` on nonempty bounded sets:
`boundedDirectedDist dist A B = 0 ↔ A ⊆ closure B`. -/
theorem boundedDirectedDist_dist_eq_zero_iff {α : Type*} [PseudoMetricSpace α] {A B : Set α}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hd_bdd : ∃ M : ℝ, ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ M) :
    boundedDirectedDist dist A B = 0 ↔ A ⊆ closure B := by
  rw [le_antisymm_iff, and_iff_left (boundedDirectedDist_nonneg fun _ _ _ _ ↦ dist_nonneg),
    boundedDirectedDist_le_iff hAne (fun _ _ _ _ ↦ dist_nonneg) hd_bdd]
  exact ⟨fun h a ha ↦ (sInf_dist_eq_zero_iff_mem_closure hBne).mp (le_antisymm (h a ha)
    (Real.sInf_nonneg fun _ ⟨_, _, hdb⟩ ↦ hdb ▸ dist_nonneg)),
    fun h a ha ↦ ((sInf_dist_eq_zero_iff_mem_closure hBne).mpr (h ha)).le⟩

/-- Separation of `Dynamics.boundedHausdorffDist` for `dist` on closed nonempty bounded sets:
`boundedHausdorffDist dist A B = 0 ↔ A = B`. -/
theorem boundedHausdorffDist_dist_eq_zero_iff {α : Type*} [PseudoMetricSpace α] {A B : Set α}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hA : IsClosed A) (hB : IsClosed B)
    (hd_bdd : ∃ M : ℝ, ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ M) :
    boundedHausdorffDist dist A B = 0 ↔ A = B := by
  have hle0 (C D : Set α) : boundedDirectedDist dist C D ≤ 0 ↔
      boundedDirectedDist dist C D = 0 :=
    ⟨fun h ↦ le_antisymm h (boundedDirectedDist_nonneg fun _ _ _ _ ↦ dist_nonneg), le_of_eq⟩
  rw [le_antisymm_iff, and_iff_left (boundedHausdorffDist_nonneg fun _ _ ↦ dist_nonneg),
    boundedHausdorffDist_def, max_le_iff, hle0, hle0,
    boundedDirectedDist_dist_eq_zero_iff hAne hBne hd_bdd,
    boundedDirectedDist_dist_eq_zero_iff hBne hAne
      ⟨hd_bdd.choose, fun b hb a ha ↦ (dist_comm b a).trans_le (hd_bdd.choose_spec a ha b hb)⟩,
    hB.closure_eq, hA.closure_eq, Set.Subset.antisymm_iff]

end BoundedHausdorff

/-! ### Nontrivial `[Nontrivial]` Witnesses -/

section Witnesses

private lemma sq_le_two_mul_two_pow : ∀ m : ℕ, (m : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ m
  | 0 | 1 | 2 | 3 => by norm_num
  | m + 4 => by
    have ih := sq_le_two_mul_two_pow (m + 3)
    have hm : (3 : ℝ) ≤ (m + 3 : ℕ) := by exact_mod_cast (by omega : 3 ≤ m + 3)
    have hcast : ((m + 4 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hpow : (2 : ℝ) ^ (m + 4) = 2 * (2 : ℝ) ^ (m + 3) := by rw [pow_succ']
    nlinarith

/-- The set of powers of `2` has upper asymptotic density `0`. -/
theorem upperAsymptoticDensity_pow_two :
    upperAsymptoticDensity {n : ℕ | ∃ k : ℕ, n = 2 ^ k} = 0 := by
  classical
  let P : Set ℕ := {n : ℕ | ∃ k : ℕ, n = 2 ^ k}
  have htend_log : Tendsto (fun n : ℕ ↦ Nat.log 2 n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨2 ^ M, fun _ hn ↦ Nat.le_log_of_pow_le one_lt_two hn⟩
  have hlog_div : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun m : ℕ ↦ (4 : ℝ) / (m : ℝ)) atTop (𝓝 0))
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hsq := sq_le_two_mul_two_pow m
    rw [div_le_div_iff₀ (by positivity) hm_pos]; nlinarith
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hlog_div.comp htend_log) (Eventually.of_forall (densityRatio_nonneg P)) ?_).limsup_eq
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsub : (Finset.range n).filter (fun k ↦ k ∈ P) ⊆
      (Finset.range (Nat.log 2 n + 1)).image (fun k ↦ 2 ^ k) := fun j hj ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hj; rcases hj.2 with ⟨k, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right one_lt_two).mp
      (hj.1.trans (Nat.lt_pow_succ_log_self one_lt_two n))), rfl⟩
  have hcard : (((Finset.range n).filter (fun k ↦ k ∈ P)).card : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (Finset.card_range _).le)
  have hpow_le : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  exact (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg n)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)

/-- Constant-sequence witness on `[0, 1]`: `0` vs `1` gives `besicovitchDist = 1` and
`besicovitchDensityDist = 1`. -/
theorem besicovitchDist_const_Icc_witness :
    let zeroIcc : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let oneIcc : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    besicovitchDist (fun _ : ℕ ↦ zeroIcc) (fun _ : ℕ ↦ oneIcc) = 1 ∧
      besicovitchDensityDist (fun _ : ℕ ↦ zeroIcc) (fun _ : ℕ ↦ oneIcc) = 1 := by
  intro zeroIcc oneIcc
  have hdist : dist zeroIcc oneIcc = 1 := by change dist (0 : ℝ) 1 = 1; rw [Real.dist_eq]; norm_num
  refine ⟨Tendsto.limsup_eq (tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdist, mul_one,
      div_self (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))]),
    le_antisymm (besicovitchDensityDist_le_one _ _) (le_csInf (densitySet_nonempty _ _) ?_)⟩
  rintro δ ⟨_, hδd⟩; by_contra hlt; push Not at hlt
  have huniv : {k : ℕ | δ ≤ dist zeroIcc oneIcc} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ by rw [hdist]; exact hlt.le
  rw [huniv, upperAsymptoticDensity_univ] at hδd; linarith

/-- Sequences on `[0, 1]` differing only at powers of `2` differ infinitely often yet have zero
`Dynamics.besicovitchDist` and zero `Dynamics.besicovitchDensityDist`. -/
theorem besicovitchDist_pow_two_witness :
    let zeroIcc : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let oneIcc : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    let x : ℕ → Set.Icc (0 : ℝ) 1 := fun _ ↦ zeroIcc
    let y : ℕ → Set.Icc (0 : ℝ) 1 :=
      fun n ↦ @ite _ (∃ k : ℕ, n = 2 ^ k) (Classical.propDecidable _) oneIcc zeroIcc
    (∀ N : ℕ, ∃ n ≥ N, x n ≠ y n) ∧
      besicovitchDensityDist x y = 0 ∧ besicovitchDist x y = 0 := by
  intro zeroIcc oneIcc x y
  have hinf : ∀ N : ℕ, ∃ n ≥ N, x n ≠ y n := fun N ↦
    ⟨2 ^ N, (Nat.lt_pow_self one_lt_two (n := N)).le, fun hxy ↦ by
      have hy : y (2 ^ N) = oneIcc := by
        dsimp [y]; rw [@ite_eq_left_iff _ _ (Classical.propDecidable _)]
        exact fun h ↦ (h ⟨N, rfl⟩).elim
      have h01 := congrArg Subtype.val (hxy.trans hy); norm_num [zeroIcc, oneIcc] at h01⟩
  have hd : besicovitchDensityDist x y = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (besicovitchDensityDist_nonneg x y)
    refine (zero_add ε).symm ▸ besicovitchDensityDist_le_of_upperAsymptoticDensity_lt hε ?_
    have hsub : {k : ℕ | ε ≤ dist (x k) (y k)} ⊆ {k : ℕ | ∃ m : ℕ, k = 2 ^ m} := fun k hk ↦ by
      by_contra hnot
      have hy0 : y k = zeroIcc := by
        dsimp [y]; rw [@ite_eq_right_iff _ _ (Classical.propDecidable _)]
        exact fun hm ↦ (hnot hm).elim
      have h0 : dist (x k) (y k) = 0 := by simp [x, hy0]
      rw [Set.mem_ofPred_eq, h0] at hk; exact hε.not_ge hk
    rwa [le_antisymm ((upperAsymptoticDensity_mono hsub).trans_eq upperAsymptoticDensity_pow_two)
      (upperAsymptoticDensity_nonneg _)]
  exact ⟨hinf, hd, (besicovitchDist_eq_zero_iff_besicovitchDensityDist_eq_zero x y).mpr hd⟩

/-- Asymmetric nonzero witness for `Dynamics.boundedDirectedDist` and
`Dynamics.boundedHausdorffDist` on `Bool` equipped with the discrete `0-1` distance. -/
theorem boundedHausdorffDist_bool_witness :
    let d : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else 1
    boundedDirectedDist d {false} {false, true} = 0 ∧
      boundedDirectedDist d {false, true} {false} = 1 ∧
      boundedHausdorffDist d {false} {false, true} = 1 ∧
      boundedHausdorffDist d {false} {false, true} ≠ 0 := by
  intro d
  have hd_nonneg : ∀ a b : Bool, 0 ≤ d a b := fun a b ↦ by cases a <;> cases b <;> norm_num [d]
  have h1 : boundedDirectedDist d {false} {false, true} = 0 :=
    boundedDirectedDist_eq_zero_of_subset (by simp) (fun _ _ _ _ ↦ hd_nonneg _ _)
      fun _ _ ↦ by simp [d]
  have h2 : boundedDirectedDist d {false, true} {false} = 1 := by
    refine le_antisymm (boundedDirectedDist_le_of_forall_exists zero_le_one
      (fun a _ b _ ↦ hd_nonneg a b) fun a _ ↦ ⟨false, rfl, by cases a <;> norm_num [d]⟩) ?_
    have hBdd := bddAbove_directedSet (A := ({false, true} : Set Bool))
      (B := ({false} : Set Bool)) (fun a _ b _ ↦ hd_nonneg a b)
      ⟨1, fun a _ b _ ↦ by cases a <;> cases b <;> norm_num [d]⟩
    exact (show sInf {d true b | b ∈ ({false} : Set Bool)} = 1 by
      have : {d true b | b ∈ ({false} : Set Bool)} = {1} := by ext r; simp [d, eq_comm]
      rw [this, csInf_singleton]).symm.trans_le (le_csSup hBdd ⟨true, by simp, rfl⟩)
  have h3 : boundedHausdorffDist d {false} {false, true} = 1 := by
    simp [boundedHausdorffDist_def, h1, h2]
  exact ⟨h1, h2, h3, by simp [h3]⟩

end Witnesses

end Dynamics

end
