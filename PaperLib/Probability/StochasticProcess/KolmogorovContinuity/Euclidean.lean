module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.DyadicChaining
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Topology.MetricSpace.Holder

/-!
# Multidimensional Kolmogorov–Chentsov Continuity on Cubes and `ℝ^d`

This module generalizes the Kolmogorov–Chentsov continuity theorem to arbitrary finite dimension
`d : ℕ` on compact cubes `Fin d → Set.Icc a b` and globally on `Fin d → ℝ` (threshold `d < q`,
Hölder range `0 < γ < (q - d) / p`), constructs `IsAEKolmogorovProcess.holderModificationCube`
(with coordinatewise measurability when `E` is second-countable Borel), patches cube modifications
onto `Fin d → ℝ`, proves a local Bochner-moment criterion on `Fin d → ℝ`, and exhibits a nontrivial
witness on `Fin 3 → ℝ`.

## Main declarations

* `ProbabilityTheory.dyadicGridCube`, `ProbabilityTheory.dyadicGridCube_def`,
  `ProbabilityTheory.mem_dyadicGridCube_iff`, `ProbabilityTheory.countable_dyadicGridCube`,
  `ProbabilityTheory.dense_dyadicGridCube`: countable dense product dyadic skeleton on
  `Fin d → Set.Icc a b`.
* `ProbabilityTheory.IsAEKolmogorovProcess.holderModificationCube`,
  `ProbabilityTheory.IsAEKolmogorovProcess.isModification_holderModificationCube`,
  `ProbabilityTheory.IsAEKolmogorovProcess.continuous_holderModificationCube`,
  `ProbabilityTheory.IsAEKolmogorovProcess.memHolder_holderModificationCube`,
  `ProbabilityTheory.IsAEKolmogorovProcess.indistinguishable_holderModificationCube`,
  `ProbabilityTheory.IsAEKolmogorovProcess.measurable_holderModificationCube`,
  `ProbabilityTheory.IsAEKolmogorovProcess.exists_holderModification_cube`,
  `ProbabilityTheory.IsAEKolmogorovProcess.exists_measurable_holderModification_cube`: canonical
  Hölder-continuous modification on `Fin d → Set.Icc a b` and measurability.
* `ProbabilityTheory.exists_locallyHolder_modification_pi_real`,
  `ProbabilityTheory.exists_measurable_locallyHolder_modification_pi_real`,
  `ProbabilityTheory.IsAEKolmogorovProcess.exists_locallyHolder_modification_pi_real`: global
  continuous and locally `γ`-Hölder modifications on `Fin d → ℝ`.
* `ProbabilityTheory.exists_measurable_locallyHolder_modification_pi_real_of_local_moment_bound`:
  local Bochner-moment criterion on `Fin d → ℝ`.
* `ProbabilityTheory.exists_nontrivial_locallyHolder_modification_fin3`: nontrivial 3D witness on
  `Fin 3 → ℝ`.

## References

* Paul Dommel, Alois Pichler, *Foundations of Multistage Stochastic Programming*,
  arXiv:2102.07464 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

/-! ### Multidimensional dyadic skeleton on compact cubes -/

section DyadicGridCube

/-- The full product dyadic skeleton `∏_{i : Fin d} D([a, b])` inside `Fin d → Set.Icc a b`. -/
@[expose] def dyadicGridCube (d : ℕ) (a b : ℝ) : Set (Fin d → Icc a b) :=
  Set.pi univ fun _ ↦ dyadicGridSet a b

/-- Unfolded definition of `dyadicGridCube`. -/
theorem dyadicGridCube_def (d : ℕ) (a b : ℝ) :
    dyadicGridCube d a b = Set.pi univ fun _ ↦ dyadicGridSet a b := rfl

/-- Membership characterization of `dyadicGridCube`. -/
@[simp, grind =] theorem mem_dyadicGridCube_iff {d : ℕ} {a b : ℝ} {u : Fin d → Icc a b} :
    u ∈ dyadicGridCube d a b ↔ ∀ i, u i ∈ dyadicGridSet a b := by simp [dyadicGridCube_def]

/-- The product dyadic skeleton `dyadicGridCube d a b` is countable when `a ≤ b`. -/
theorem countable_dyadicGridCube {d : ℕ} {a b : ℝ} (hab : a ≤ b) :
    (dyadicGridCube d a b).Countable := by
  rw [dyadicGridCube_def]; exact countable_univ_pi fun _ ↦ countable_dyadicGridSet hab

/-- The product dyadic skeleton `dyadicGridCube d a b` is dense when `a ≤ b`. -/
theorem dense_dyadicGridCube {d : ℕ} {a b : ℝ} (hab : a ≤ b) : Dense (dyadicGridCube d a b) :=
  dense_pi univ fun _ _ ↦ dense_dyadicGridSet hab

end DyadicGridCube

/-! ### Private deterministic `d`-dimensional dyadic chaining on `[0, 1]^d` -/

section UnitCubeChaining

private noncomputable def unitDyadicPt (n k : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨dyadicGridPt 0 1 n (min k (2 ^ n)), dyadicGridPt_mem_Icc zero_le_one n (min_le_right k _)⟩

private lemma coe_unitDyadicPt (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (unitDyadicPt n k : ℝ) = (k : ℝ) * (2⁻¹ : ℝ) ^ n := by
  simp [unitDyadicPt, dyadicGridPt_def, min_eq_left hk]

private noncomputable def unitCubePt {d : ℕ} (n : ℕ) (k : Fin d → ℕ) : Fin d → Icc (0 : ℝ) 1 :=
  fun i ↦ unitDyadicPt n (k i)

private lemma unitCubePt_succ_two_mul {d : ℕ} (n : ℕ) {k : Fin d → ℕ}
    (hk : ∀ i, k i ≤ 2 ^ n) : unitCubePt (n + 1) (fun i ↦ 2 * k i) = unitCubePt n k := funext
  fun i ↦ Subtype.ext <| by
    have h2k : 2 * k i ≤ 2 ^ (n + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 (hk i)
    simp only [unitCubePt, unitDyadicPt, min_eq_left h2k, min_eq_left (hk i)]
    exact dyadicGridPt_succ_two_mul 0 1 n (k i)

private lemma exists_nat_two_inv_pow_bounds_cube {δ : ℝ} {n₀ : ℕ}
    (hδ : 0 < δ) (hhi : δ ≤ (2⁻¹ : ℝ) ^ n₀) :
    ∃ m : ℕ, n₀ ≤ m ∧ (2⁻¹ : ℝ) ^ (m + 1) < δ ∧ δ ≤ (2⁻¹ : ℝ) ^ m := by
  classical
  have hlt : ∃ n : ℕ, (2⁻¹ : ℝ) ^ n < δ := exists_pow_lt_of_lt_one hδ (by norm_num)
  let N := Nat.find hlt; have hN_lt : (2⁻¹ : ℝ) ^ N < δ := Nat.find_spec hlt
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, pow_zero] at hN_lt
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := n₀)]
  refine ⟨N - 1, Nat.le_sub_of_add_le (Nat.not_lt.mp fun h ↦ ?_),
    Nat.sub_add_cancel hN_pos ▸ hN_lt,
    le_of_not_gt (Nat.find_min hlt (Nat.sub_lt hN_pos zero_lt_one))⟩
  linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (by omega : N ≤ n₀)]

private lemma sum_Ioc_dyadic_rpow_le_cube {C₀ : ℝ} {γ : ℝ≥0} (hC₀ : 0 ≤ C₀) (hγ : 0 < γ)
    (m s : ℕ) :
    C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) +
      ∑ i ∈ Finset.Ioc m (m + s), C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) ≤
      C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
  set r : ℝ := (2 : ℝ) ^ (-(γ : ℝ))
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (by exact hγ))
  have hterm (k : ℕ) :
      (2⁻¹ : ℝ) ^ (((m + k : ℕ) : ℝ) * (γ : ℝ)) = (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) * r ^ k := by
    rw [show r ^ k = (2⁻¹ : ℝ) ^ ((k : ℝ) * (γ : ℝ)) from by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul zero_le_two,
        show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1; ring, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2⁻¹)]; congr 1; push_cast; ring
  have hsum_eq : C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) +
      ∑ i ∈ Finset.Ioc m (m + s), C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) =
      C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) * ∑ k ∈ Finset.range (s + 1), r ^ k := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show m + (s + 1) = (m + s) + 1 by omega, Finset.sum_Ioc_succ_top (by omega), ← add_assoc,
        ih, show (m + s) + 1 = m + (s + 1) by omega, hterm (s + 1),
        Finset.sum_range_succ (f := fun k ↦ r ^ k) (s + 1)]; ring
  rw [hsum_eq]; exact (mul_le_mul_of_nonneg_left (sum_le_hasSum (Finset.range (s + 1))
    (fun _ _ ↦ by positivity) (hasSum_geometric_of_lt_one (by positivity) hr1))
    (by positivity)).trans_eq (by ring)

private lemma dist_unitCubePt_update_le {d : ℕ} {E : Type*} [PseudoMetricSpace E]
    {C₀ : ℝ} {γ : ℝ≥0} {n₀ : ℕ} (hC₀ : 0 ≤ C₀) {f : (Fin d → Icc (0 : ℝ) 1) → E}
    (hadj : ∀ n, n₀ ≤ n → ∀ (i : Fin d) (k : Fin d → ℕ), (∀ j, k j ≤ 2 ^ n) → k i < 2 ^ n →
      dist (f (unitCubePt n (Function.update k i (k i + 1)))) (f (unitCubePt n k)) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ)))
    {m : ℕ} (hm : n₀ ≤ m) (i : Fin d) (k : Fin d → ℕ) (hk : ∀ j, k j ≤ 2 ^ m)
    {a b B : ℕ} (ha : a ≤ 2 ^ m) (hb : b ≤ 2 ^ m) (hab : a ≤ b + B ∧ b ≤ a + B) :
    dist (f (unitCubePt m (Function.update k i a)))
      (f (unitCubePt m (Function.update k i b))) ≤
      (B : ℝ) * (C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ))) := by
  classical
  have hadd (c s : ℕ) (hcs : c + s ≤ 2 ^ m) :
      dist (f (unitCubePt m (Function.update k i (c + s))))
        (f (unitCubePt m (Function.update k i c))) ≤
        (s : ℝ) * (C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ))) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hstep := hadj m hm i (Function.update k i (c + s))
        (fun j ↦ by by_cases hj : j = i <;> [subst hj; rw [Function.update_of_ne hj]] <;>
          [rw [Function.update_self]; exact hk j]; omega) (by rw [Function.update_self]; omega)
      rw [Function.update_self, Function.update_idem, show c + s + 1 = c + (s + 1) by omega]
        at hstep
      have hih := ih (by omega); push_cast
      linarith [dist_triangle (f (unitCubePt m (Function.update k i (c + (s + 1)))))
        (f (unitCubePt m (Function.update k i (c + s))))
        (f (unitCubePt m (Function.update k i c)))]
  rcases le_total a b with hle | hge
  · exact (Nat.add_sub_of_le hle ▸ dist_comm (f (unitCubePt m (Function.update k i a)))
      (f (unitCubePt m (Function.update k i (a + (b - a))))) ▸ hadd a (b - a) (by omega)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : b - a ≤ B)) (by positivity))
  · exact (Nat.add_sub_of_le hge ▸ hadd b (a - b) (by omega)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : a - b ≤ B)) (by positivity))

private lemma dist_unitCubePt_walk_le {d : ℕ} {E : Type*} [PseudoMetricSpace E]
    {C₀ : ℝ} {γ : ℝ≥0} {n₀ : ℕ} (hC₀ : 0 ≤ C₀) {f : (Fin d → Icc (0 : ℝ) 1) → E}
    (hadj : ∀ n, n₀ ≤ n → ∀ (i : Fin d) (k : Fin d → ℕ), (∀ j, k j ≤ 2 ^ n) → k i < 2 ^ n →
      dist (f (unitCubePt n (Function.update k i (k i + 1)))) (f (unitCubePt n k)) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ)))
    (B : ℕ) {m : ℕ} (hm : n₀ ≤ m) {k r : Fin d → ℕ}
    (hk : ∀ i, k i ≤ 2 ^ m) (hr : ∀ i, r i ≤ 2 ^ m)
    (hkr : ∀ i, k i ≤ r i + B ∧ r i ≤ k i + B) :
    dist (f (unitCubePt m k)) (f (unitCubePt m r)) ≤
      ((B : ℝ) * (d : ℝ)) * C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
  classical
  let mix : ℕ → Fin d → ℕ := fun t i ↦ if (i : ℕ) < t then r i else k i
  have hwalk (t : ℕ) (ht : t ≤ d) :
      dist (f (unitCubePt m k)) (f (unitCubePt m (mix t))) ≤
        ((B : ℝ) * (t : ℝ)) * C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
    induction t with
    | zero => rw [show mix 0 = k from funext fun i ↦ by simp [mix], dist_self]; simp
    | succ t ih =>
      let i₀ : Fin d := ⟨t, ht⟩
      have hmt : mix t = Function.update (mix t) i₀ (k i₀) :=
        funext fun j ↦ by by_cases hj : j = i₀ <;> simp [mix, i₀, hj]
      have hmt1 : mix (t + 1) = Function.update (mix t) i₀ (r i₀) := funext fun j ↦ by
        by_cases hj : j = i₀
        · simp [mix, i₀, hj]
        · have hne : (j : ℕ) ≠ t := fun h ↦ hj (Fin.ext h)
          simp only [mix, Function.update_of_ne hj]
          rw [if_congr (by omega : (j : ℕ) < t + 1 ↔ (j : ℕ) < t) rfl rfl]
      have hstep := dist_unitCubePt_update_le hC₀ hadj hm i₀ (mix t)
        (fun i ↦ by dsimp [mix]; split_ifs <;> [exact hr i; exact hk i]) (hk i₀) (hr i₀) (hkr i₀)
      rw [← hmt, ← hmt1] at hstep
      have hih := ih (by omega); have htri := dist_triangle (f (unitCubePt m k))
        (f (unitCubePt m (mix t))) (f (unitCubePt m (mix (t + 1))))
      linarith [show ((B : ℝ) * (t : ℝ)) * C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) +
        (B : ℝ) * (C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ))) =
        ((B : ℝ) * ((t + 1 : ℕ) : ℝ)) * C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) by push_cast; ring]
  exact (funext fun i ↦ by simp [mix, i.isLt] : mix d = r) ▸ hwalk d le_rfl

private lemma dist_unitCubePt_floor_chaining {d : ℕ} {E : Type*} [PseudoMetricSpace E]
    {C₀ : ℝ} {γ : ℝ≥0} {n₀ : ℕ} (hC₀ : 0 ≤ C₀) {f : (Fin d → Icc (0 : ℝ) 1) → E}
    (hadj : ∀ n, n₀ ≤ n → ∀ (i : Fin d) (k : Fin d → ℕ), (∀ j, k j ≤ 2 ^ n) → k i < 2 ^ n →
      dist (f (unitCubePt n (Function.update k i (k i + 1)))) (f (unitCubePt n k)) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ))) :
    ∀ (s m : ℕ), n₀ ≤ m → ∀ (j : Fin d → ℕ), (∀ i, j i ≤ 2 ^ (m + s)) →
      dist (f (unitCubePt (m + s) j)) (f (unitCubePt m (fun i ↦ j i / 2 ^ s))) ≤
        ∑ l ∈ Finset.Ioc m (m + s), (d : ℝ) * C₀ * (2⁻¹ : ℝ) ^ ((l : ℝ) * (γ : ℝ)) := by
  intro s; induction s with
  | zero => intro m _ j _; simp
  | succ s ih =>
    intro m hm j hj; have hpow : 2 ^ (m + (s + 1)) = 2 ^ (m + s + 1) := by rw [add_assoc]
    let q : Fin d → ℕ := fun i ↦ j i / 2
    have hq : ∀ i, q i ≤ 2 ^ (m + s) := fun i ↦
      Nat.div_le_of_le_mul (by rw [← pow_succ']; exact (hj i).trans_eq hpow)
    have hstep := dist_unitCubePt_walk_le hC₀ hadj 1 (m := m + s + 1) (by omega)
      (r := fun i ↦ 2 * q i) (fun i ↦ (hj i).trans_eq hpow)
      (fun i ↦ by rw [pow_succ']; exact Nat.mul_le_mul_left 2 (hq i))
      (fun i ↦ by dsimp [q]; omega)
    rw [unitCubePt_succ_two_mul (m + s) hq, Nat.cast_one, one_mul] at hstep
    have hih := ih m hm q hq
    rw [show (fun i ↦ q i / 2 ^ s) = fun i ↦ j i / 2 ^ (s + 1) from funext fun i ↦ by
      dsimp [q]; rw [Nat.div_div_eq_div_mul, pow_succ']] at hih
    rw [show unitCubePt (m + (s + 1)) j = unitCubePt (m + s + 1) j by rw [add_assoc],
      ← add_assoc m s 1, Finset.sum_Ioc_succ_top (by omega)]
    linarith [dist_triangle (f (unitCubePt (m + s + 1) j)) (f (unitCubePt (m + s) q))
      (f (unitCubePt m (fun i ↦ j i / 2 ^ (s + 1))))]

private lemma nat_div_diff_le_one_cube {m s j l : ℕ}
    (hdist : |(j : ℝ) * (2⁻¹ : ℝ) ^ (m + s) - (l : ℝ) * (2⁻¹ : ℝ) ^ (m + s)| ≤ (2⁻¹ : ℝ) ^ m) :
    j / 2 ^ s ≤ l / 2 ^ s + 1 ∧ l / 2 ^ s ≤ j / 2 ^ s + 1 := by
  have hpow : (2⁻¹ : ℝ) ^ (m + s) * (2 : ℝ) ^ s = (2⁻¹ : ℝ) ^ m := by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
  have h1 : |(j : ℝ) - (l : ℝ)| ≤ (2 : ℝ) ^ s := le_of_mul_le_mul_left (a := (2⁻¹ : ℝ) ^ (m + s))
    (by rwa [← abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (m + s)), ← abs_mul, mul_sub,
      mul_comm ((2⁻¹ : ℝ) ^ (m + s)), mul_comm ((2⁻¹ : ℝ) ^ (m + s)),
      abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (m + s)), hpow])
    (by positivity)
  have hs_pos : 0 < 2 ^ s := by positivity
  have haux {a b : ℕ} (hab : a ≤ b + 2 ^ s) : a / 2 ^ s ≤ b / 2 ^ s + 1 :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hs_pos).mpr <| by
      have := Nat.lt_div_mul_add (a := b) hs_pos; nlinarith)
  exact ⟨haux (by exact_mod_cast (by linarith [(abs_sub_le_iff.mp h1).1] : (j : ℝ) ≤ l + 2 ^ s)),
    haux (by exact_mod_cast (by linarith [(abs_sub_le_iff.mp h1).2] : (l : ℝ) ≤ j + 2 ^ s))⟩

private lemma exists_unitCubePt_of_mem {d : ℕ} {u : Fin d → Icc (0 : ℝ) 1}
    (hu : u ∈ dyadicGridCube d 0 1) :
    ∃ s₀ : ℕ, ∀ r, s₀ ≤ r → ∃ j : Fin d → ℕ, (∀ i, j i ≤ 2 ^ r) ∧ u = unitCubePt r j := by
  classical
  choose nu ku hku hxu using fun i ↦ mem_dyadicGridSet_iff.mp (mem_dyadicGridCube_iff.mp hu i)
  refine ⟨Finset.univ.sup nu, fun r hr ↦ ?_⟩
  choose j hj hxj using fun i ↦ mem_dyadicGridLevelSet_iff.mp (dyadicGridLevelSet_mono (a := 0)
    (b := 1) ((Finset.le_sup (Finset.mem_univ i)).trans hr) ⟨ku i, hku i, hxu i⟩)
  exact ⟨j, hj, funext fun i ↦ Subtype.ext (by
    simp only [unitCubePt, unitDyadicPt, min_eq_left (hj i)]; exact hxj i)⟩

private lemma memHolderOn_dyadicGridCube_unit_of_adjacent_bound {d : ℕ} {E : Type*}
    [PseudoMetricSpace E] {C₀ : ℝ} {γ : ℝ≥0} (n₀ : ℕ) (hC₀ : 0 ≤ C₀) (hγ : 0 < γ)
    {f : (Fin d → Icc (0 : ℝ) 1) → E}
    (hadj : ∀ n, n₀ ≤ n → ∀ (i : Fin d) (k : Fin d → ℕ), (∀ j, k j ≤ 2 ^ n) → k i < 2 ^ n →
      dist (f (unitCubePt n (Function.update k i (k i + 1)))) (f (unitCubePt n k)) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ))) :
    MemHolderOn γ f (dyadicGridCube d 0 1) := by
  classical
  have hγ_pos : (0 : ℝ) < γ := hγ
  have h1q : 0 < 1 - (2 : ℝ) ^ (-(γ : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ_pos))
  set Kshort : ℝ := 2 * (d : ℝ) * (2 : ℝ) ^ (γ : ℝ) / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * C₀
  have hshort : ∀ u ∈ dyadicGridCube d 0 1, ∀ v ∈ dyadicGridCube d 0 1,
      dist u v < (2⁻¹ : ℝ) ^ n₀ → dist (f u) (f v) ≤ Kshort * dist u v ^ (γ : ℝ) := by
    intro u hu v hv huv
    rcases eq_or_ne u v with rfl | hne
    · simp only [dist_self, Real.zero_rpow hγ_pos.ne', mul_zero, le_refl]
    obtain ⟨m, hm_ge, hm_lo, hm_hi⟩ := exists_nat_two_inv_pow_bounds_cube (dist_pos.mpr hne) huv.le
    obtain ⟨su, hsu⟩ := exists_unitCubePt_of_mem hu; obtain ⟨sv, hsv⟩ := exists_unitCubePt_of_mem hv
    let s := max su sv; let r := m + s
    obtain ⟨j, hj, hu_eq⟩ := hsu r ((le_max_left _ _).trans (Nat.le_add_left s m))
    obtain ⟨l, hl, hv_eq⟩ := hsv r ((le_max_right _ _).trans (Nat.le_add_left s m))
    have hd_coord (i : Fin d) :
        |(j i : ℝ) * (2⁻¹ : ℝ) ^ r - (l i : ℝ) * (2⁻¹ : ℝ) ^ r| ≤ (2⁻¹ : ℝ) ^ m := by
      have hi : dist (u i) (v i) ≤ (2⁻¹ : ℝ) ^ m := (dist_le_pi_dist u v i).trans hm_hi
      rw [hu_eq, hv_eq, Subtype.dist_eq, Real.dist_eq] at hi
      simpa only [unitCubePt, coe_unitDyadicPt r (j i) (hj i),
        coe_unitDyadicPt r (l i) (hl i)] using hi
    have hjm : ∀ i, j i / 2 ^ s ≤ 2 ^ m := fun i ↦
      Nat.div_le_of_le_mul (by rw [← pow_add, add_comm s m]; exact hj i)
    have hlm : ∀ i, l i / 2 ^ s ≤ 2 ^ m := fun i ↦
      Nat.div_le_of_le_mul (by rw [← pow_add, add_comm s m]; exact hl i)
    have htot : dist (f u) (f v) ≤
        2 * (d : ℝ) * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
      have hcu := dist_unitCubePt_floor_chaining hC₀ hadj s m hm_ge j hj
      have hcv := dist_unitCubePt_floor_chaining hC₀ hadj s m hm_ge l hl
      have hmid := dist_unitCubePt_walk_le hC₀ hadj 1 hm_ge hjm hlm
        fun i ↦ nat_div_diff_le_one_cube (hd_coord i)
      have hsum := sum_Ioc_dyadic_rpow_le_cube (C₀ := (d : ℝ) * C₀) (by positivity) hγ m s
      rw [hu_eq, hv_eq]; rw [Nat.cast_one, one_mul] at hmid
      have ht1 := dist_triangle (f (unitCubePt r j))
        (f (unitCubePt m (fun i ↦ j i / 2 ^ s))) (f (unitCubePt r l))
      have ht2 := dist_triangle (f (unitCubePt m (fun i ↦ j i / 2 ^ s)))
        (f (unitCubePt m (fun i ↦ l i / 2 ^ s))) (f (unitCubePt r l))
      rw [dist_comm (f (unitCubePt m (fun i ↦ l i / 2 ^ s))) (f (unitCubePt r l))] at ht2
      linarith [show (0 : ℝ) ≤ (d : ℝ) * C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) by positivity,
        show 2 * ((d : ℝ) * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ))) =
          2 * (d : ℝ) * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) by ring]
    have hle : (2⁻¹ : ℝ) ^ m ≤ 2 * dist u v := by
      rw [show (2⁻¹ : ℝ) ^ m = 2 * (2⁻¹ : ℝ) ^ (m + 1) by rw [pow_succ']; ring]; linarith
    have hpow_le : (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) ≤ (2 : ℝ) ^ (γ : ℝ) * dist u v ^ (γ : ℝ) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact (Real.rpow_le_rpow (by positivity) hle hγ_pos.le).trans_eq
        (Real.mul_rpow zero_le_two dist_nonneg)
    exact htot.trans <| (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq
      (by dsimp only [Kshort]; ring)
  let a₀ : Fin d → Icc (0 : ℝ) 1 := unitCubePt n₀ (fun _ ↦ 0)
  set M_coarse : ℝ := (2 ^ n₀ : ℝ) * (d : ℝ) * C₀ * (2⁻¹ : ℝ) ^ ((n₀ : ℝ) * (γ : ℝ))
  have hdist_a₀ (u : Fin d → Icc (0 : ℝ) 1) (hu : u ∈ dyadicGridCube d 0 1) :
      dist (f u) (f a₀) ≤ M_coarse + (d : ℝ) * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) := by
    obtain ⟨s, hs⟩ := exists_unitCubePt_of_mem hu
    obtain ⟨j, hj, hu_eq⟩ := hs (n₀ + s) (Nat.le_add_left s n₀)
    have hk₀ : ∀ i, j i / 2 ^ s ≤ 2 ^ n₀ := fun i ↦
      Nat.div_le_of_le_mul (by rw [← pow_add, add_comm s n₀]; exact hj i)
    have hfine : dist (f u) (f (unitCubePt n₀ (fun i ↦ j i / 2 ^ s))) ≤
        (d : ℝ) * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) :=
      ((hu_eq ▸ dist_unitCubePt_floor_chaining hC₀ hadj s n₀ le_rfl j hj).trans
        (le_add_of_nonneg_left (by positivity))).trans
        ((sum_Ioc_dyadic_rpow_le_cube (C₀ := (d : ℝ) * C₀) (by positivity) hγ n₀ s).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_one (by norm_num) (by norm_num)
            (by positivity)) (by positivity)).trans_eq (mul_one _)))
    have hcoarse : dist (f (unitCubePt n₀ (fun i ↦ j i / 2 ^ s))) (f a₀) ≤ M_coarse := by
      rw [dist_comm]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        dist_unitCubePt_walk_le hC₀ hadj (2 ^ n₀) le_rfl (fun _ ↦ Nat.zero_le _) hk₀
          fun i ↦ ⟨Nat.zero_le _, by simpa using hk₀ i⟩
    linarith [dist_triangle (f u) (f (unitCubePt n₀ (fun i ↦ j i / 2 ^ s))) (f a₀)]
  set D : ℝ≥0 := (2 * (M_coarse + (d : ℝ) * C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))))).toNNReal
  set δ : ℝ≥0 := ((2⁻¹ : ℝ) ^ n₀).toNNReal
  refine ⟨Kshort.toNNReal + D * δ ^ (-(γ : ℝ)),
    HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.mpr (by positivity))
      (fun u hu v hv huv ↦ ?_) fun u hu v hv ↦ ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity)] at huv ⊢; exact hshort u hu v hv huv
  · rw [Real.coe_toNNReal _ (by positivity)]
    linarith [dist_triangle_right (f u) (f v) (f a₀), hdist_a₀ u hu, hdist_a₀ v hv]

end UnitCubeChaining

/-! ### Kolmogorov–Chentsov Hölder modification on compact cubes `Fin d → [a, b]` -/

section CompactCubeModification

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MetricSpace E]
  {p q : ℝ} {M : ℝ≥0}

private noncomputable def kolmogorovCubeSeqExp (d : ℕ) (p q : ℝ) (m : ℕ) : ℝ≥0 :=
  ((q - d) / p * ((m : ℝ) + 1) / ((m : ℝ) + 2)).toNNReal

private lemma kolmogorovCubeSeqExp_pos {d : ℕ} {p q : ℝ} (hp : 0 < p) (hq : (d : ℝ) < q)
    (m : ℕ) : 0 < kolmogorovCubeSeqExp d p q m :=
  have : 0 < q - d := sub_pos.mpr hq; Real.toNNReal_pos.mpr (by positivity)

private lemma coe_kolmogorovCubeSeqExp_lt {d : ℕ} {p q : ℝ} (hp : 0 < p) (hq : (d : ℝ) < q)
    (m : ℕ) : (kolmogorovCubeSeqExp d p q m : ℝ) < (q - d) / p := by
  have h1 : 0 < (q - d) / p := div_pos (sub_pos.mpr hq) hp
  rw [kolmogorovCubeSeqExp, Real.coe_toNNReal _ (by positivity), mul_div_assoc]
  exact mul_lt_of_lt_one_right h1 ((div_lt_one (by positivity)).mpr (by linarith))

private lemma exists_le_kolmogorovCubeSeqExp {d : ℕ} {p q : ℝ} (hp : 0 < p) (hq : (d : ℝ) < q)
    {γ : ℝ≥0} (hγ : (γ : ℝ) < (q - d) / p) : ∃ m : ℕ, γ ≤ kolmogorovCubeSeqExp d p q m := by
  have htop : 0 < (q - d) / p := div_pos (sub_pos.mpr hq) hp
  have hgap : 0 < (q - d) / p - (γ : ℝ) := sub_pos.mpr hγ
  obtain ⟨m, hm⟩ := exists_nat_gt (((q - d) / p) / ((q - d) / p - (γ : ℝ)))
  refine ⟨m, ?_⟩
  rw [← NNReal.coe_le_coe, kolmogorovCubeSeqExp, Real.coe_toNNReal _ (by positivity),
    le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
  nlinarith [(div_lt_iff₀ hgap).mp hm, γ.coe_nonneg]

private lemma measure_unitCube_edge_ge_le {d : ℕ} {X : (Fin d → Icc (0 : ℝ) 1) → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) {n : ℕ} {γ : ℝ}
    {u v : Fin d → Icc (0 : ℝ) 1} (hed : edist u v = ENNReal.ofReal ((2⁻¹ : ℝ) ^ n)) :
    P {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤ dist (X u ω) (X v ω)} ≤
      (M : ℝ≥0∞) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
  have hp : 0 < p := hX.p_pos; have hε_pos : 0 < (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) := by positivity
  set ε : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * γ))
  have hεp_ne_zero : ε ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε_pos) ENNReal.ofReal_ne_top).ne'
  have hsub : {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤ dist (X u ω) (X v ω)} ⊆
      {ω | ε ^ p ≤ edist (X u ω) (X v ω) ^ p} := fun ω hω ↦
    ENNReal.rpow_le_rpow (edist_dist (X u ω) (X v ω) ▸ ENNReal.ofReal_le_ofReal hω) hp.le
  refine ((measure_mono hsub).trans (meas_ge_le_lintegral_div
    (hX.aemeasurable_edist.pow_const p) hεp_ne_zero
    (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))).trans
    ((ENNReal.div_le_div_right (hX.kolmogorovCondition u v) (ε ^ p)).trans_eq ?_)
  rw [hed, div_eq_mul_inv, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_natCast (2⁻¹ : ℝ) n, ← Real.rpow_mul (by norm_num),
    ENNReal.ofReal_rpow_of_pos hε_pos, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
  congr 3; ring

private lemma edist_unitCubePt_succ_eq {d : ℕ} (n : ℕ) (i : Fin d) (k : Fin d → ℕ)
    (hk : ∀ l, k l ≤ 2 ^ n) (hki : k i < 2 ^ n) :
    edist (unitCubePt n (Function.update k i (k i + 1))) (unitCubePt n k) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) := by
  have hk_upd : Function.update k i (k i + 1) i ≤ 2 ^ n := by rw [Function.update_self]; exact hki
  have hcoord : dist (unitCubePt n (Function.update k i (k i + 1)) i) (unitCubePt n k i) =
      (2⁻¹ : ℝ) ^ n := by
    rw [unitCubePt, unitCubePt, Subtype.dist_eq, Real.dist_eq, coe_unitDyadicPt n _ hk_upd,
      coe_unitDyadicPt n _ (hk i), Function.update_self]; push_cast
    rw [show ((k i : ℝ) + 1) * (2⁻¹ : ℝ) ^ n - (k i : ℝ) * (2⁻¹ : ℝ) ^ n = (2⁻¹ : ℝ) ^ n by ring,
      abs_of_pos (by positivity)]
  rw [edist_dist]; refine congrArg ENNReal.ofReal (le_antisymm ((dist_pi_le_iff
    (by positivity)).mpr fun l ↦ ?_) (hcoord ▸ dist_le_pi_dist _ _ i))
  by_cases hl : l = i
  · exact hl ▸ hcoord.le
  · rw [unitCubePt, unitCubePt, Function.update_of_ne hl, dist_self]; positivity

private lemma ae_eventually_unitCube_adjacent_lt {d : ℕ}
    {X : (Fin d → Icc (0 : ℝ) 1) → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) {γ : ℝ} (hq : (d : ℝ) < q) (hγ : γ < (q - d) / p) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ (i : Fin d) (k : Fin d → ℕ), (∀ j, k j ≤ 2 ^ n) → k i < 2 ^ n →
        dist (X (unitCubePt n (Function.update k i (k i + 1))) ω)
          (X (unitCubePt n k) ω) < (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ i ↦ i.elim0
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  have hexp_pos : 0 < q - (d' + 1 : ℕ) - p * γ := by
    have hlt := (lt_div_iff₀ hX.p_pos).mp hγ; push_cast at hlt ⊢; linarith
  set r : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - (d' + 1 : ℕ) - p * γ))
  let bad (n : ℕ) : Set Ω := {ω | ∃ (i : Fin (d' + 1)) (k : Fin (d' + 1) → ℕ),
    (∀ j, k j ≤ 2 ^ n) ∧ k i < 2 ^ n ∧ (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
      dist (X (unitCubePt n (Function.update k i (k i + 1))) ω) (X (unitCubePt n k) ω)}
  have hbad_le (n : ℕ) : P (bad n) ≤ (((d' + 1) * 2 ^ d' : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) * r ^ n := by
    let kOf : Fin (d' + 1) × Fin (2 ^ n) × (Fin d' → Fin (2 ^ n + 1)) → (Fin (d' + 1) → ℕ) :=
      fun idx ↦ idx.1.insertNth idx.2.1.val (fun m ↦ (idx.2.2 m).val)
    let E_idx : Fin (d' + 1) × Fin (2 ^ n) × (Fin d' → Fin (2 ^ n + 1)) → Set Ω := fun idx ↦
      {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤ dist (X (unitCubePt n (Function.update (kOf idx) idx.1
        (kOf idx idx.1 + 1))) ω) (X (unitCubePt n (kOf idx)) ω)}
    have hsub : bad n ⊆ ⋃ idx, E_idx idx := fun ω ⟨i, k, hk, hki, hω⟩ ↦ by
      let idx : Fin (d' + 1) × Fin (2 ^ n) × (Fin d' → Fin (2 ^ n + 1)) :=
        (i, ⟨k i, hki⟩, fun m ↦ ⟨k (i.succAbove m), Nat.lt_succ_of_le (hk _)⟩)
      have hk_eq : kOf idx = k := funext fun l ↦ by
        by_cases hli : l = i
        · rw [hli]; exact Fin.insertNth_apply_same i _ _
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hli
          exact Fin.insertNth_apply_succAbove i _ _ m
      exact mem_iUnion.mpr ⟨idx, by dsimp only [E_idx, idx]; rw [hk_eq]; exact hω⟩
    have hed idx : edist (unitCubePt n (Function.update (kOf idx) idx.1 (kOf idx idx.1 + 1)))
        (unitCubePt n (kOf idx)) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) := by
      refine edist_unitCubePt_succ_eq n idx.1 (kOf idx) (fun l ↦ ?_)
        (by rw [show kOf idx idx.1 = idx.2.1.val from Fin.insertNth_apply_same _ _ _]
            exact idx.2.1.isLt)
      by_cases hli : l = idx.1
      · rw [hli, show kOf idx idx.1 = idx.2.1.val from Fin.insertNth_apply_same _ _ _]
        exact idx.2.1.isLt.le
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hli
        rw [show kOf idx (idx.1.succAbove m) = (idx.2.2 m).val from
          Fin.insertNth_apply_succAbove _ _ _ m]; exact Nat.le_of_lt_succ (idx.2.2 m).isLt
    have hcard_cast : (((d' + 1) * (2 ^ n * (2 ^ n + 1) ^ d') : ℕ) : ℝ≥0∞) ≤
        (((d' + 1) * 2 ^ d' : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((d' + 1) * n)) := by
      have hle1 : 2 ^ n + 1 ≤ 2 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
      refine (Nat.cast_le.mpr (show (d' + 1) * (2 ^ n * (2 ^ n + 1) ^ d') ≤
          (d' + 1) * 2 ^ d' * 2 ^ ((d' + 1) * n) from (calc
        (d' + 1) * (2 ^ n * (2 ^ n + 1) ^ d') ≤ (d' + 1) * (2 ^ n * (2 * 2 ^ n) ^ d') := by
          gcongr
        _ = _ := by rw [mul_pow, ← pow_mul, show 2 ^ n * (2 ^ d' * 2 ^ (n * d')) =
            2 ^ d' * (2 ^ n * 2 ^ (n * d')) by ring, ← pow_add,
            show n + n * d' = (d' + 1) * n by ring]; ring))).trans_eq ?_
      rw [Nat.cast_mul, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
        Nat.cast_pow, Nat.cast_ofNat]
    have hrn : r ^ n = ENNReal.ofReal ((2 : ℝ) ^ ((d' + 1) * n) *
        (2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
      rw [← ENNReal.ofReal_pow (by positivity),
        ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (q - (d' + 1 : ℕ) - p * γ)) n,
        ← Real.rpow_mul (by norm_num), show (2 : ℝ) ^ ((d' + 1) * n) =
          (2⁻¹ : ℝ) ^ (-(((d' + 1 : ℕ) : ℝ) * (n : ℝ))) by
          rw [Real.rpow_neg (by norm_num), show (((d' + 1 : ℕ) : ℝ) * (n : ℝ)) =
            (((d' + 1) * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, inv_pow, inv_inv],
        ← Real.rpow_add (by norm_num)]; congr 2; push_cast; ring
    refine ((measure_mono hsub).trans (measure_iUnion_fintype_le P E_idx)).trans
      ((Finset.sum_le_sum fun idx _ ↦ measure_unitCube_edge_ge_le hX (hed idx)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, nsmul_eq_mul]
    calc (((d' + 1) * (2 ^ n * (2 ^ n + 1) ^ d') : ℕ) : ℝ≥0∞) *
          ((M : ℝ≥0∞) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))))
        ≤ ((((d' + 1) * 2 ^ d' : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((d' + 1) * n))) *
          ((M : ℝ≥0∞) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ)))) := by gcongr
      _ = (((d' + 1) * 2 ^ d' : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) * r ^ n := by
          rw [hrn, ENNReal.ofReal_mul (by positivity)]; ring
  filter_upwards [ae_eventually_notMem ((ENNReal.tsum_mul_left ▸ tsum_le_tsum hbad_le).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.coe_lt_top)
      (tsum_geometric_lt_top.mpr (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff
        zero_lt_one).mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos))))).ne]
    with ω hω
  exact hω.mono fun n hn i k hk hki ↦ lt_of_not_ge fun hge ↦ hn ⟨i, k, hk, hki, hge⟩

private def unitCubeToCube {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    (u : Fin d → Icc (0 : ℝ) 1) : Fin d → Icc a b := fun i ↦
  ⟨a + (u i).val * (b -
      a), ⟨le_add_of_nonneg_right (mul_nonneg (u i).property.1 (sub_nonneg.mpr hab)),
    by nlinarith [(u i).property.2, sub_nonneg.mpr hab]⟩⟩

private noncomputable def cubeToUnitCube {d : ℕ} {a b : ℝ} (hab : a < b)
    (u : Fin d → Icc a b) : Fin d → Icc (0 : ℝ) 1 := fun i ↦
  ⟨((u i).val - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr (u i).property.1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right (u i).property.2 a)⟩⟩

private def cubeGoodSet {d : ℕ} {a b : ℝ} {Ω E : Type*} [PseudoEMetricSpace E]
    (p q : ℝ) (Z : (Fin d → Icc a b) → Ω → E) : Set Ω :=
  ⋂ (m : ℕ), ⋃ (K : ℕ), ⋂ (q₁ ∈ dyadicGridCube d a b), ⋂ (q₂ ∈ dyadicGridCube d a b),
    {ω | edist (Z q₁ ω) (Z q₂ ω) ≤ (K : ℝ≥0∞) * edist q₁ q₂ ^ (kolmogorovCubeSeqExp d p q m : ℝ)}

private lemma mem_cubeGoodSet_iff {d : ℕ} {a b : ℝ} {E : Type*} [PseudoEMetricSpace E]
    {p q : ℝ} {Z : (Fin d → Icc a b) → Ω → E} {ω : Ω} :
    ω ∈ cubeGoodSet p q Z ↔
      ∀ m : ℕ, MemHolderOn (kolmogorovCubeSeqExp d p q m) (Z · ω) (dyadicGridCube d a b) := by
  simp only [cubeGoodSet, mem_iInter, mem_iUnion, mem_ofPred_eq, memHolderOn_iff]
  refine forall_congr' fun m ↦ ⟨fun ⟨K, hK⟩ ↦ ⟨K, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  · simpa only [ENNReal.coe_natCast] using hK q₁ hq₁ q₂ hq₂
  · exact ⟨⌈(C : ℝ)⌉₊, fun q₁ hq₁ q₂ hq₂ ↦ (hC q₁ hq₁ q₂ hq₂).trans (by
      gcongr; exact_mod_cast Nat.le_ceil (C : ℝ))⟩

private lemma measurableSet_cubeGoodSet {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {Z : (Fin d → Icc a b) → Ω → E} (hZ : IsKolmogorovProcess Z P p q M) :
    MeasurableSet (cubeGoodSet p q Z) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.biInter (countable_dyadicGridCube hab) fun _ _ ↦
      MeasurableSet.biInter (countable_dyadicGridCube hab) fun _ _ ↦
        measurableSet_le hZ.measurable_edist measurable_const

private lemma ae_mem_cubeGoodSet {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {X : (Fin d → Icc a b) → Ω → E} (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    ∀ᵐ ω ∂P, ω ∈ cubeGoodSet p q (hX.mk X) := by
  by_cases hlt : a < b
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hφ : LipschitzWith (b - a).toNNReal (unitCubeToCube (d := d) hab) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [Real.coe_toNNReal _ hba_pos.le]
        refine (dist_pi_le_iff (mul_nonneg hba_pos.le dist_nonneg)).mpr fun i ↦ ?_
        change |a + (u i).val * (b - a) - (a + (v i).val * (b - a))| ≤ (b - a) * dist u v
        rw [show a + (u i).val * (b - a) - (a + (v i).val * (b - a)) =
            ((u i).val - (v i).val) * (b - a)
          by ring, abs_mul, abs_of_pos hba_pos, mul_comm]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist u v i) hba_pos.le
    have hψ : LipschitzWith (b - a)⁻¹.toNNReal (cubeToUnitCube (d := d) hlt) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [Real.coe_toNNReal _ (inv_nonneg.mpr hba_pos.le)]
        refine (dist_pi_le_iff (mul_nonneg (inv_nonneg.mpr hba_pos.le) dist_nonneg)).mpr fun i ↦ ?_
        change |((u i).val - a) / (b - a) - ((v i).val - a) / (b - a)| ≤ (b - a)⁻¹ * dist u v
        rw [show ((u i).val - a) / (b - a) - ((v i).val - a) / (b - a) = (b - a)⁻¹ * ((u i).val -
          (v i).val) by ring, abs_mul, abs_of_pos (inv_pos.mpr hba_pos)]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist u v i) (inv_nonneg.mpr hba_pos.le)
    have hX0 := hX.IsKolmogorovProcess_mk.IsAEKolmogorovProcess.comp_lipschitzWith hφ
    have hgood0 : ∀ᵐ ω ∂P, ∀ m : ℕ, MemHolderOn (kolmogorovCubeSeqExp d p q m)
        (fun u ↦ hX.mk X (unitCubeToCube hab u) ω) (dyadicGridCube d 0 1) := by
      rw [ae_all_iff]; intro m
      filter_upwards [ae_eventually_unitCube_adjacent_lt hX0 hq
        (coe_kolmogorovCubeSeqExp_lt hX.p_pos hq m)] with ω hω
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hω
      exact memHolderOn_dyadicGridCube_unit_of_adjacent_bound n₀ zero_le_one
        (kolmogorovCubeSeqExp_pos hX.p_pos hq m) fun n hn i k hk hki ↦ by
          simpa only [one_mul] using (hn₀ n hn i k hk hki).le
    have hmaps : MapsTo (cubeToUnitCube hlt) (dyadicGridCube d a b) (dyadicGridCube d 0 1) :=
      fun u hu ↦ mem_dyadicGridCube_iff.mpr fun i ↦ by
        obtain ⟨n, k, hk, hx⟩ := mem_dyadicGridSet_iff.mp (mem_dyadicGridCube_iff.mp hu i)
        refine mem_dyadicGridSet_iff.mpr ⟨n, k, hk, ?_⟩
        change ((u i : ℝ) - a) / (b - a) = dyadicGridPt 0 1 n k
        rw [hx, dyadicGridPt_def, dyadicGridPt_def]; simp only [add_sub_cancel_left, zero_add,
          sub_zero, mul_one]; exact mul_div_cancel_right₀ _ hba_pos.ne'
    have hinv (u : Fin d → Icc a b) : unitCubeToCube hab (cubeToUnitCube hlt u) = u := funext fun i
      ↦ Subtype.ext (by simp [unitCubeToCube, cubeToUnitCube, div_mul_cancel₀ _ hba_pos.ne'])
    filter_upwards [hgood0] with ω hω; rw [mem_cubeGoodSet_iff]; intro m; obtain ⟨C, hC⟩ := hω m
    exact ⟨C * (b - a)⁻¹.toNNReal ^ (kolmogorovCubeSeqExp d p q m : ℝ), by
      simpa only [Function.comp_def, hinv, mul_one] using
        hC.comp (hψ.holderWith.holderOnWith _) hmaps⟩
  · have hab_eq : a = b := hab.antisymm (not_lt.mp hlt)
    have : Subsingleton (Fin d → Icc a b) := ⟨fun u v ↦ funext fun i ↦ Subtype.ext
      (((u i).property.1.antisymm (hab_eq ▸ (u i).property.2)).symm.trans
        ((v i).property.1.antisymm (hab_eq ▸ (v i).property.2)))⟩
    exact Eventually.of_forall fun ω ↦ mem_cubeGoodSet_iff.mpr fun m ↦ ⟨0, fun q₁ _ q₂ _ ↦ by
      rw [Subsingleton.elim q₁ q₂, edist_self]; simp⟩

private noncomputable def dyadicSeqCube {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    (u : Fin d → Icc a b) : ℕ → Fin d → Icc a b :=
  (mem_closure_iff_seq_limit.mp ((dense_dyadicGridCube hab).closure_eq.symm ▸ mem_univ u)).choose

private lemma dyadicSeqCube_spec {d : ℕ} {a b : ℝ} (hab : a ≤ b) (u : Fin d → Icc a b) :
    (∀ k, dyadicSeqCube hab u k ∈ dyadicGridCube d a b) ∧
      Tendsto (dyadicSeqCube hab u) atTop (𝓝 u) :=
  (mem_closure_iff_seq_limit.mp ((dense_dyadicGridCube hab).closure_eq.symm ▸
    mem_univ u)).choose_spec

variable [CompleteSpace E] [Nonempty E]

/-- Canonical Hölder modification on `Fin d → Set.Icc a b` (`a ≤ b`) for `(d : ℝ) < q`. -/
noncomputable def IsAEKolmogorovProcess.holderModificationCube {d : ℕ} {a b : ℝ}
    {X : (Fin d → Icc a b) → Ω → E} (hab : a ≤ b)
    (hX : IsAEKolmogorovProcess X P p q M) (_ : (d : ℝ) < q) : (Fin d → Icc a b) → Ω → E := by
  classical
  exact fun u ω ↦ if ω ∈ cubeGoodSet p q (hX.mk X) then
    limUnder atTop (fun k ↦ hX.mk X (dyadicSeqCube hab u k) ω) else Classical.arbitrary E

/-- Every sample path of `hX.holderModificationCube hab hq` is globally `γ`-Hölder on
`Fin d → Set.Icc a b` for all `0 < γ < (q - d) / p`. -/
theorem IsAEKolmogorovProcess.memHolder_holderModificationCube {d : ℕ} {a b : ℝ}
    {X : (Fin d → Icc a b) → Ω → E} (hab : a ≤ b)
    (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) (ω : Ω)
    {γ : ℝ≥0} (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - d) / p) :
    MemHolder γ (hX.holderModificationCube hab hq · ω) := by
  classical
  have : BoundedSpace (Fin d → Icc a b) := ⟨isCompact_univ.isBounded⟩
  by_cases hgood : ω ∈ cubeGoodSet p q (hX.mk X)
  · obtain ⟨m, hm⟩ := exists_le_kolmogorovCubeSeqExp hX.p_pos hq hγ
    obtain ⟨C, hC⟩ := mem_cubeGoodSet_iff.mp hgood m
    have hm_pos : 0 < kolmogorovCubeSeqExp d p q m := (NNReal.coe_pos.mp hγ₀).trans_le hm
    obtain ⟨g, hg_hold, hg_eq⟩ := hC.extend_of_dense (dense_dyadicGridCube hab)
    rw [show (hX.holderModificationCube hab hq · ω) = g from funext fun u ↦ by
      simp only [IsAEKolmogorovProcess.holderModificationCube, ite_eq_left hgood]
      exact ((((hg_hold.continuous hm_pos).tendsto u).comp (dyadicSeqCube_spec hab u).2).congr
        fun k ↦ (hg_eq ((dyadicSeqCube_spec hab u).1 k)).symm).limUnder_eq]
    exact hg_hold.memHolder.of_le hm
  · rw [show (hX.holderModificationCube hab hq · ω) = fun _ ↦ Classical.arbitrary E from
      funext fun u ↦ by simp only [IsAEKolmogorovProcess.holderModificationCube,
        ite_eq_right hgood]]; exact memHolder_const'

/-- Every sample path of `hX.holderModificationCube hab hq` is continuous. -/
theorem IsAEKolmogorovProcess.continuous_holderModificationCube {d : ℕ} {a b : ℝ}
    {X : (Fin d → Icc a b) → Ω → E} (hab : a ≤ b)
    (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) (ω : Ω) :
    Continuous (hX.holderModificationCube hab hq · ω) :=
  have hpos := kolmogorovCubeSeqExp_pos hX.p_pos hq (d := d) 0
  (hX.memHolder_holderModificationCube hab hq ω (NNReal.coe_pos.mpr hpos)
    (coe_kolmogorovCubeSeqExp_lt hX.p_pos hq 0)).choose_spec.continuous hpos

/-- `hX.holderModificationCube hab hq` is a `P`-modification of `X` on `Fin d → Set.Icc a b`. -/
theorem IsAEKolmogorovProcess.isModification_holderModificationCube {d : ℕ} {a b : ℝ}
    {X : (Fin d → Icc a b) → Ω → E} (hab : a ≤ b)
    (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    IsModification P X (hX.holderModificationCube hab hq) := isModification_iff.mpr fun u ↦ by
  classical
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    ((hX.IsKolmogorovProcess_mk.IsAEKolmogorovProcess.isContinuousInMeasureAt u).comp
      (dyadicSeqCube_spec hab u).2).exists_seq_tendsto_ae
  filter_upwards [ae_mem_cubeGoodSet hab hX hq, hns_ae, hX.ae_eq_mk u]
    with ω hgood hω_lim hω_eq
  obtain ⟨_, hC⟩ := mem_cubeGoodSet_iff.mp hgood 0
  have hext (k : ℕ) : hX.holderModificationCube hab hq (dyadicSeqCube hab u (ns k)) ω =
      hX.mk X (dyadicSeqCube hab u (ns k)) ω := by
    simp only [IsAEKolmogorovProcess.holderModificationCube, ite_eq_left hgood]
    exact ((hC.continuousOn (kolmogorovCubeSeqExp_pos hX.p_pos hq 0) _
      ((dyadicSeqCube_spec hab u).1 (ns k))).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(dyadicSeqCube_spec hab _).2,
        Eventually.of_forall (dyadicSeqCube_spec hab _).1⟩)).limUnder_eq
  exact hω_eq.trans (tendsto_nhds_unique hω_lim ((((hX.continuous_holderModificationCube hab hq
    ω).tendsto u).comp ((dyadicSeqCube_spec hab u).2.comp hns_mono.tendsto_atTop)).congr hext))

/-- Uniqueness of continuous modifications on `Fin d → Set.Icc a b` up to `Indistinguishable P`. -/
theorem IsAEKolmogorovProcess.indistinguishable_holderModificationCube {d : ℕ} {a b : ℝ}
    {X : (Fin d → Icc a b) → Ω → E} (hab : a ≤ b)
    (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q)
    {Y : (Fin d → Icc a b) → Ω → E} (hY_mod : IsModification P X Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous (Y · ω)) : Y ≡ᵐ[P] hX.holderModificationCube hab hq :=
  (hY_mod.symm.trans
    (hX.isModification_holderModificationCube hab hq)).indistinguishable_of_continuous
    hY_cont (.of_forall (hX.continuous_holderModificationCube hab hq))

/-- Coordinatewise measurability of `hX.holderModificationCube hab hq` (second-countable Borel). -/
theorem IsAEKolmogorovProcess.measurable_holderModificationCube
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {d : ℕ} {a b : ℝ} {X : (Fin d → Icc a b) → Ω → E} (hab : a ≤ b)
    (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) (u : Fin d → Icc a b) :
    Measurable (hX.holderModificationCube hab hq u) := by
  classical
  exact Measurable.ite (measurableSet_cubeGoodSet hab hX.IsKolmogorovProcess_mk)
    (StronglyMeasurable.limUnder fun k ↦
      (hX.IsKolmogorovProcess_mk.measurable (dyadicSeqCube hab u k)).stronglyMeasurable).measurable
    measurable_const

/-- **Multidimensional Kolmogorov–Chentsov Theorem on Compact Cubes**: for `(d : ℝ) < q`,
`X : (Fin d → Set.Icc a b) → Ω → E` (`a ≤ b`) admits a globally continuous `γ`-Hölder modification
for all `0 < γ < (q - d) / p`, unique up to indistinguishability. -/
theorem IsAEKolmogorovProcess.exists_holderModification_cube {d : ℕ} {a b : ℝ}
    {X : (Fin d → Icc a b) → Ω → E} (hab : a ≤ b)
    (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    ∃ Y : (Fin d → Icc a b) → Ω → E,
      IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p → MemHolder γ (Y · ω)) ∧
      (∀ Z : (Fin d → Icc a b) → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) :=
  ⟨hX.holderModificationCube hab hq, hX.isModification_holderModificationCube hab hq,
    hX.continuous_holderModificationCube hab hq,
    fun ω _ hγ₀ hγ ↦ hX.memHolder_holderModificationCube hab hq ω hγ₀ hγ,
    fun _ hZ hZc ↦ hX.indistinguishable_holderModificationCube hab hq hZ hZc⟩

/-- **Measurable Multidimensional Kolmogorov–Chentsov Theorem on Compact Cubes** (when `E` is
second-countable Borel). -/
theorem IsAEKolmogorovProcess.exists_measurable_holderModification_cube
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {d : ℕ} {a b : ℝ} {X : (Fin d → Icc a b) → Ω → E} (hab : a ≤ b)
    (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    ∃ Y : (Fin d → Icc a b) → Ω → E,
      IsModification P X Y ∧ (∀ u, Measurable (Y u)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p → MemHolder γ (Y · ω)) ∧
      (∀ Z : (Fin d → Icc a b) → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) :=
  ⟨hX.holderModificationCube hab hq, hX.isModification_holderModificationCube hab hq,
    hX.measurable_holderModificationCube hab hq, hX.continuous_holderModificationCube hab hq,
    fun ω _ hγ₀ hγ ↦ hX.memHolder_holderModificationCube hab hq ω hγ₀ hγ,
    fun _ hZ hZc ↦ hX.indistinguishable_holderModificationCube hab hq hZ hZc⟩

end CompactCubeModification

/-! ### Global patching on `Fin d → ℝ` -/

section GlobalEuclideanModification

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MetricSpace E]

private lemma neg_succ_le_succ (k : ℕ) : (-((k + 1 : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
  linarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity]

private def cubeIncl {d : ℕ} {k m : ℕ} (hkm : k ≤ m)
    (u : Fin d → Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) :
    Fin d → Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) := fun i ↦
  ⟨(u i).val, ⟨(neg_le_neg (by exact_mod_cast Nat.add_le_add_right hkm 1)).trans (u i).property.1,
    (u i).property.2.trans (by exact_mod_cast Nat.add_le_add_right hkm 1)⟩⟩

private noncomputable def piRealRadiusNat {d : ℕ} (u : Fin d → ℝ) : ℕ :=
  Finset.univ.sup fun i ↦ ⌈|u i|⌉₊

private lemma mem_cube_piRealRadiusNat {d : ℕ} (u : Fin d → ℝ) (i : Fin d) :
    u i ∈ Icc (-((piRealRadiusNat u + 1 : ℕ) : ℝ)) ((piRealRadiusNat u + 1 : ℕ) : ℝ) :=
  abs_le.mp <| (Nat.le_ceil |u i|).trans <| by
    exact_mod_cast (Finset.le_sup (f := fun j ↦ ⌈|u j|⌉₊) (Finset.mem_univ i)).trans (Nat.le_succ _)

private def piRealCoh {d : ℕ}
    (Yk : ∀ k : ℕ, (Fin d → Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) → Ω → E)
    (ω : Ω) : Prop :=
  ∀ k m : ℕ, ∀ hkm : k ≤ m, ∀ q ∈ dyadicGridCube d (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
    Yk k q ω = Yk m (cubeIncl hkm q) ω

private noncomputable def piRealPatched {d : ℕ}
    (Yk : ∀ k : ℕ, (Fin d → Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) → Ω → E)
    (x₀ : E) : (Fin d → ℝ) → Ω → E := by
  classical
  exact fun u ω ↦
    if piRealCoh Yk ω then Yk (piRealRadiusNat u) (fun i ↦ ⟨u i, mem_cube_piRealRadiusNat u i⟩) ω
    else x₀

variable [CompleteSpace E] [Nonempty E]

private lemma piRealPatched_spec {d : ℕ} {p q : ℝ} (hq : (d : ℝ) < q)
    {X : (Fin d → ℝ) → Ω → E} {M_k : ℕ → ℝ≥0}
    (hXk : ∀ k : ℕ, IsAEKolmogorovProcess
      (fun u : Fin d → Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) ↦ X (fun i ↦ (u i).val))
      P p q (M_k k)) :
    let Yk := fun k ↦ (hXk k).holderModificationCube (neg_succ_le_succ k) hq
    let Y := piRealPatched Yk (Classical.arbitrary E)
    IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
    (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p →
      ∀ R : ℝ, 0 ≤ R → MemHolderOn γ (Y · ω) {u | ∀ i, u i ∈ Icc (-R) R}) ∧
    (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p → MemHolderLocally γ (Y · ω)) ∧
    (∀ Z : (Fin d → ℝ) → Ω → E, IsModification P X Z →
      (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  classical
  let Yk := fun k ↦ (hXk k).holderModificationCube (neg_succ_le_succ k) hq
  let Y := piRealPatched Yk (Classical.arbitrary E)
  have hYk_mod k := (hXk k).isModification_holderModificationCube (neg_succ_le_succ k) hq
  have hYk_cont k ω := (hXk k).continuous_holderModificationCube (neg_succ_le_succ k) hq ω
  have hincl_cont {k m : ℕ} (hkm : k ≤ m) : Continuous (cubeIncl (d := d) hkm) :=
    continuous_pi fun i ↦ Continuous.subtype_mk (continuous_subtypeVal.comp (continuous_apply i)) _
  have hcompat_all : ∀ᵐ ω ∂P, piRealCoh Yk ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun hkm ↦ by
      filter_upwards [((hYk_mod k).symm.trans ((hYk_mod m).reindex
        (cubeIncl hkm))).indistinguishable_of_continuous (.of_forall (hYk_cont k))
        (.of_forall fun ω ↦ (hYk_cont m ω).comp (hincl_cont hkm))] with ω hω q _ using hω q
  have hcoh_ext {ω : Ω} (hω : piRealCoh Yk ω) {k m : ℕ} (hkm : k ≤ m) u :
      Yk k u ω = Yk m (cubeIncl hkm u) ω :=
    congr_fun (Continuous.ext_on (dense_dyadicGridCube (neg_succ_le_succ k)) (hYk_cont k ω)
      ((hYk_cont m ω).comp (hincl_cont hkm)) fun q hq ↦ hω k m hkm q hq) u
  have hY_eq_stage (ω : Ω) (hω : piRealCoh Yk ω) (N : ℕ) (u : Fin d → ℝ)
      (hu : ∀ i, u i ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) :
      Y u ω = Yk N (fun i ↦ ⟨u i, hu i⟩) ω := by
    simp only [Y, piRealPatched, ite_eq_left hω]
    rcases le_total (piRealRadiusNat u) N with hle | hge
    · exact hcoh_ext hω hle (fun i ↦ ⟨u i, mem_cube_piRealRadiusNat u i⟩)
    · exact (hcoh_ext hω hge (fun i ↦ ⟨u i, hu i⟩)).symm
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - d) / p)
      (R : ℝ) (_ : 0 ≤ R) : MemHolderOn γ (Y · ω) {u | ∀ i, u i ∈ Icc (-R) R} := by
    by_cases hω : piRealCoh Yk ω
    · let N : ℕ := ⌈R⌉₊
      have hRN : R ≤ ((N + 1 : ℕ) : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast Nat.le_succ N)
      obtain ⟨C, hC⟩ := (hXk N).memHolder_holderModificationCube (neg_succ_le_succ N) hq ω hγ₀ hγ
      have hN {w : Fin d → ℝ} (hw : ∀ i, w i ∈ Icc (-R) R) (i : Fin d) :
          w i ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
        ⟨(neg_le_neg hRN).trans (hw i).1, (hw i).2.trans hRN⟩
      refine ⟨C, fun u hu v hv ↦ ?_⟩
      change edist (Y u ω) (Y v ω) ≤ (C : ℝ≥0∞) * edist u v ^ (γ : ℝ)
      rw [hY_eq_stage ω hω N u (hN hu), hY_eq_stage ω hω N v (hN hv)]
      exact hC (fun i ↦ ⟨u i, hN hu i⟩) (fun i ↦ ⟨v i, hN hv i⟩)
    · rw [show (Y · ω) = fun _ ↦ Classical.arbitrary E from funext fun u ↦ by
        simp only [Y, piRealPatched, ite_eq_right hω]]
      exact ⟨0, (HolderWith.const (C := 0)).holderOnWith _⟩
  have hY_loc (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - d) / p) :
      MemHolderLocally γ (Y · ω) := fun u ↦
    ⟨Metric.ball u 1, Metric.ball_mem_nhds u zero_lt_one,
      (hY_hold ω γ hγ₀ hγ (dist u 0 + 1) (by positivity)).mono fun v hv i ↦ abs_le.mp <| by
        have h1 : |v i - u i| ≤ dist v u := (Real.dist_eq (v i) (u i)) ▸ dist_le_pi_dist v u i
        have h2 : |u i| ≤ dist u 0 := by
          simpa only [Pi.zero_apply, Real.dist_eq, sub_zero] using dist_le_pi_dist u 0 i
        have h3 : dist v u < 1 := Metric.mem_ball.mp hv
        linarith [show |v i| ≤ |v i - u i| + |u i| by simpa using abs_add_le (v i - u i) (u i)]⟩
  have hY_cont (ω : Ω) : Continuous (Y · ω) :=
    have hpos := kolmogorovCubeSeqExp_pos (hXk 0).p_pos hq (d := d) 0
    (hY_loc ω (kolmogorovCubeSeqExp d p q 0) (NNReal.coe_pos.mpr hpos)
      (coe_kolmogorovCubeSeqExp_lt (hXk 0).p_pos hq 0)).continuous hpos
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun u ↦ by
    filter_upwards [hYk_mod (piRealRadiusNat u)
      (fun i ↦ ⟨u i, mem_cube_piRealRadiusNat u i⟩), hcompat_all] with ω hω_mod hω_coh
    simpa only [Y, piRealPatched, ite_eq_left hω_coh] using hω_mod
  exact ⟨hY_mod, hY_cont, hY_hold, hY_loc,
    fun _ hZ hZc ↦ (hZ.symm.trans hY_mod).indistinguishable_of_continuous hZc (.of_forall hY_cont)⟩

/-- **Global Continuous and Locally Hölder Modification on `Fin d → ℝ`**:
given `IsAEKolmogorovProcess` on each compact cube `Fin d → Set.Icc (-R) R` (`R ≥ 1`), `X` admits
a globally continuous modification on `Fin d → ℝ` that is `γ`-Hölder on every `Set.Icc (-R) R`
cube and locally `γ`-Hölder for `0 < γ < (q - d) / p`, unique up to `Indistinguishable P`. -/
theorem exists_locallyHolder_modification_pi_real
    {d : ℕ} {p q : ℝ} (hq : (d : ℝ) < q) {X : (Fin d → ℝ) → Ω → E}
    (hX : ∀ R : ℕ, 1 ≤ R →
      ∃ M_R : ℝ≥0, IsAEKolmogorovProcess
        (fun u : Fin d → Icc (-(R : ℝ)) (R : ℝ) ↦ X (fun i ↦ (u i).val)) P p q M_R) :
    ∃ Y : (Fin d → ℝ) → Ω → E,
      IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p →
        ∀ R : ℝ, 0 ≤ R → MemHolderOn γ (Y · ω) {u | ∀ i, u i ∈ Icc (-R) R}) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : (Fin d → ℝ) → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  classical
  choose M_k hXk using fun k : ℕ ↦ hX (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  exact ⟨_, piRealPatched_spec hq hXk⟩

/-- **Measurable Global Continuous and Locally Hölder Modification on `Fin d → ℝ`** (when `E` is
second-countable Borel). -/
theorem exists_measurable_locallyHolder_modification_pi_real
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {d : ℕ} {p q : ℝ} (hq : (d : ℝ) < q) {X : (Fin d → ℝ) → Ω → E}
    (hX : ∀ R : ℕ, 1 ≤ R →
      ∃ M_R : ℝ≥0, IsAEKolmogorovProcess
        (fun u : Fin d → Icc (-(R : ℝ)) (R : ℝ) ↦ X (fun i ↦ (u i).val)) P p q M_R) :
    ∃ Y : (Fin d → ℝ) → Ω → E,
      IsModification P X Y ∧ (∀ u, Measurable (Y u)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p →
        ∀ R : ℝ, 0 ≤ R → MemHolderOn γ (Y · ω) {u | ∀ i, u i ∈ Icc (-R) R}) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : (Fin d → ℝ) → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  classical
  choose M_k hXk using fun k : ℕ ↦ hX (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  let Yk := fun k ↦ (hXk k).holderModificationCube (neg_succ_le_succ k) hq
  have hYk_meas (k : ℕ) u : Measurable (Yk k u) :=
    (hXk k).measurable_holderModificationCube (neg_succ_le_succ k) hq u
  have hcoh_meas : MeasurableSet {ω | piRealCoh Yk ω} := by
    rw [show {ω | piRealCoh Yk ω} = ⋂ (k : ℕ), ⋂ (m : ℕ), ⋂ (hkm : k ≤ m),
      ⋂ (q ∈ dyadicGridCube d (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)),
        {ω | Yk k q ω = Yk m (cubeIncl hkm q) ω} by ext ω; simp [piRealCoh]]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun hkm ↦
      MeasurableSet.biInter (countable_dyadicGridCube (neg_succ_le_succ k)) fun q _ ↦
        (hYk_meas k q).stronglyMeasurable.measurableSet_eq_fun
          (hYk_meas m (cubeIncl hkm q)).stronglyMeasurable
  obtain ⟨hmod, hcont, hhold, hloc, huniq⟩ := piRealPatched_spec hq hXk
  exact ⟨piRealPatched Yk (Classical.arbitrary E), hmod, fun u ↦ Measurable.ite hcoh_meas
    (hYk_meas (piRealRadiusNat u) (fun i ↦ ⟨u i, mem_cube_piRealRadiusNat u i⟩))
    measurable_const, hcont, hhold, hloc, huniq⟩

/-- Direct global specialization of `exists_locallyHolder_modification_pi_real` for
`IsAEKolmogorovProcess X P p q M` on `Fin d → ℝ` (`(d : ℝ) < q`). -/
theorem IsAEKolmogorovProcess.exists_locallyHolder_modification_pi_real
    {d : ℕ} {p q : ℝ} {M : ℝ≥0} {X : (Fin d → ℝ) → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    ∃ Y : (Fin d → ℝ) → Ω → E,
      IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p →
        ∀ R : ℝ, 0 ≤ R → MemHolderOn γ (Y · ω) {u | ∀ i, u i ∈ Icc (-R) R}) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : (Fin d → ℝ) → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) :=
  ProbabilityTheory.exists_locallyHolder_modification_pi_real hq fun R _ ↦
    ⟨M, by
      have hiso : Isometry (fun (u : Fin d → Icc (-(R : ℝ)) (R : ℝ)) (i : Fin d) ↦ (u i).val) :=
        Isometry.of_dist_eq fun u v ↦ le_antisymm
          ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u v i)
          ((dist_pi_le_iff dist_nonneg).mpr fun i ↦
            dist_le_pi_dist (fun j ↦ (u j).val) (fun j ↦ (v j).val) i)
      simpa using hX.comp_lipschitzWith hiso.lipschitzWith⟩

end GlobalEuclideanModification

/-! ### Local Bochner-moment criterion on `Fin d → ℝ` and nontrivial 3D witness -/

section RealLocalMomentCriterion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma isAEKolmogorovProcess_cube_of_local_bochner_bound
    {d : ℕ} (R : ℕ) {p q δ C : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) (hC : 0 ≤ C)
    {X : (Fin d → ℝ) → Ω → ℝ}
    (hmeas : ∀ u, AEStronglyMeasurable (X u) P)
    (hint : ∀ u v, dist u v ≤ δ → Integrable (fun ω ↦ |X u ω - X v ω| ^ p) P)
    (hmom : ∀ u v, dist u v ≤ δ → ∫ ω, |X u ω - X v ω| ^ p ∂P ≤ C * dist u v ^ q) :
    ∃ M_R : ℝ≥0, IsAEKolmogorovProcess
      (fun u : Fin d → Icc (-(R : ℝ)) (R : ℝ) ↦ X (fun i ↦ (u i).val)) P p q M_R := by
  let N : ℕ := ⌈2 * (R : ℝ) / δ⌉₊ + 1; have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let C_R : ℝ := C * (N : ℝ) ^ (p + 1 - q); have hC_R : 0 ≤ C_R := by positivity
  let X' : (Fin d → Icc (-(R : ℝ)) (R : ℝ)) → Ω → ℝ :=
    fun u ↦ (hmeas (fun i ↦ (u i).val)).mk (X (fun i ↦ (u i).val))
  have hX'_ae u : X (fun i ↦ (u i).val) =ᵐ[P] X' u := (hmeas (fun i ↦ (u i).val)).ae_eq_mk
  refine ⟨C_R.toNNReal, X', IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun u ↦ (hmeas (fun i ↦ (u i).val)).stronglyMeasurable_mk.measurable) (fun u v ↦ ?_) hp hq,
    hX'_ae⟩
  let u' : Fin d → ℝ := fun i ↦ (u i).val; let v' : Fin d → ℝ := fun i ↦ (v i).val
  have huv_bd : dist u' v' ≤ 2 * (R : ℝ) := (dist_pi_le_iff (by positivity)).mpr fun i ↦
    ((abs_sub (u' i) (v' i)).trans (add_le_add (abs_le.mpr (u i).property) (abs_le.mpr
        (v i).property))).trans_eq
      (by ring)
  let w : ℕ → Fin d → ℝ := fun k i ↦ u' i + ((k : ℝ) / (N : ℝ)) * (v' i - u' i)
  have hw_step (k : ℕ) : dist (w (k + 1)) (w k) ≤ dist u' v' / (N : ℝ) :=
    (dist_pi_le_iff (by positivity)).mpr fun i ↦ by
      change |w (k + 1) i - w k i| ≤ dist u' v' / (N : ℝ)
      rw [show w (k + 1) i - w k i = (v' i - u' i) / (N : ℝ) by dsimp [w]; push_cast; ring,
        abs_div, abs_of_pos hN_real]
      exact div_le_div_of_nonneg_right
        ((Real.dist_eq (v' i) (u' i) ▸ dist_comm (u' i) (v' i)) ▸ dist_le_pi_dist u' v' i)
        hN_real.le
  have hstep_delta (k : ℕ) : dist (w (k + 1)) (w k) ≤ δ :=
    (hw_step k).trans ((div_le_iff₀ hN_real).mpr (huv_bd.trans (((div_le_iff₀ hδ).mp
      ((Nat.le_ceil _).trans (by simp [N]))).trans_eq (mul_comm _ _))))
  have hpoint (ω : Ω) : |X u' ω - X v' ω| ^ p ≤
      (N : ℝ) ^ p * ∑ k ∈ Finset.range N, |X (w (k + 1)) ω - X (w k) ω| ^ p := by
    let a : ℕ → ℝ := fun k ↦ |X (w (k + 1)) ω - X (w k) ω|
    have htri : |X u' ω - X v' ω| ≤ ∑ k ∈ Finset.range N, a k := by
      have hdist := dist_le_range_sum_dist (fun k ↦ X (w k) ω) N
      rw [show w 0 = u' from funext fun i ↦ by simp [w],
        show w N = v' from funext fun i ↦ by simp [w, hN_real.ne']] at hdist
      exact hdist.trans_eq (Finset.sum_congr rfl fun k _ ↦ by rw [Real.dist_eq, abs_sub_comm])
    obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.range N) a
      (Finset.nonempty_range_iff.mpr hN_pos.ne')
    exact ((Real.rpow_le_rpow (abs_nonneg _) (htri.trans ((Finset.sum_le_sum fun k hk ↦
      hk₀_max k hk).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])))
      hp.le).trans_eq (Real.mul_rpow hN_real.le (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k ↦ (a k) ^ p)
        (fun _ _ ↦ by positivity) hk₀_mem) (by positivity))
  have hint_sum : Integrable
      (fun ω ↦ (N : ℝ) ^ p * ∑ k ∈ Finset.range N, |X (w (k + 1)) ω - X (w k) ω| ^ p) P :=
    (integrable_finsetSum _ fun k _ ↦ hint (w (k + 1)) (w k) (hstep_delta k)).const_mul _
  have hint_uv : Integrable (fun ω ↦ |X u' ω - X v' ω| ^ p) P := hint_sum.mono'
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
      ((hmeas u').sub (hmeas v')))
    (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpoint ω)
  have hint_bd : ∫ ω, |X u' ω - X v' ω| ^ p ∂P ≤ C_R * dist u' v' ^ q := calc
    ∫ ω, |X u' ω - X v' ω| ^ p ∂P
        ≤ ∫ ω, (N : ℝ) ^ p * ∑ k ∈ Finset.range N, |X (w (k + 1)) ω - X (w k) ω| ^ p ∂P :=
          integral_mono hint_uv hint_sum hpoint
    _ = (N : ℝ) ^ p * ∑ k ∈ Finset.range N, ∫ ω, |X (w (k + 1)) ω - X (w k) ω| ^ p ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint _ _ (hstep_delta k)]
    _ ≤ (N : ℝ) ^ p * ((N : ℝ) * (C * (dist u' v' / (N : ℝ)) ^ q)) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ ↦ (hmom _ _ (hstep_delta k)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hw_step k) hq.le)
            hC)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
          (by positivity)
    _ = C_R * dist u' v' ^ q := by
        rw [Real.div_rpow dist_nonneg hN_real.le, div_eq_mul_inv, ← Real.rpow_neg hN_real.le]
        have hpowN : (N : ℝ) ^ p * (N : ℝ) * (N : ℝ) ^ (-q) = (N : ℝ) ^ (p + 1 - q) := by
          nth_rw 2 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_real, ← Real.rpow_add hN_real, sub_eq_add_neg]
        dsimp only [C_R]; linear_combination C * dist u' v' ^ q * hpowN
  have hcongr : (fun ω ↦ edist (X' u ω) (X' v ω) ^ p) =ᵐ[P]
      (fun ω ↦ ENNReal.ofReal (|X u' ω - X v' ω| ^ p)) := by
    filter_upwards [hX'_ae u, hX'_ae v] with ω h₁ h₂
    rw [← h₁, ← h₂, edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hed : edist u v = ENNReal.ofReal (dist u' v') := by
    rw [edist_dist]; exact congrArg ENNReal.ofReal (le_antisymm
      ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u' v' i)
      ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u v i))
  rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_uv
      (.of_forall fun _ ↦ by positivity), hed, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq.le,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C_R hC_R, ← ENNReal.ofReal_mul hC_R]
  exact ENNReal.ofReal_le_ofReal hint_bd

/-- **Local Bochner-Moment Criterion on `Fin d → ℝ`**: coordinatewise `AEStronglyMeasurable`
`X : (Fin d → ℝ) → Ω → ℝ` with `p`-th increment moments `≤ C * dist u v ^ q` (`0 < p`, `d < q`)
for `dist u v ≤ δ` (`δ > 0`) admits a measurable, everywhere continuous, locally `γ`-Hölder
modification for `0 < γ < (q - d) / p`, unique up to `Indistinguishable P`. -/
theorem exists_measurable_locallyHolder_modification_pi_real_of_local_moment_bound
    {d : ℕ} {p q δ C : ℝ} (hp : 0 < p) (hq : (d : ℝ) < q) (hδ : 0 < δ) (hC : 0 ≤ C)
    {X : (Fin d → ℝ) → Ω → ℝ}
    (hmeas : ∀ u, AEStronglyMeasurable (X u) P)
    (hint : ∀ u v, dist u v ≤ δ → Integrable (fun ω ↦ |X u ω - X v ω| ^ p) P)
    (hmom : ∀ u v, dist u v ≤ δ → ∫ ω, |X u ω - X v ω| ^ p ∂P ≤ C * dist u v ^ q) :
    ∃ Y : (Fin d → ℝ) → Ω → ℝ,
      IsModification P X Y ∧ (∀ u, Measurable (Y u)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p →
        ∀ R : ℝ, 0 ≤ R → MemHolderOn γ (Y · ω) {u | ∀ i, u i ∈ Icc (-R) R}) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - d) / p → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : (Fin d → ℝ) → Ω → ℝ, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) :=
  exists_measurable_locallyHolder_modification_pi_real hq fun R _ ↦
    isAEKolmogorovProcess_cube_of_local_bochner_bound R hp ((Nat.cast_nonneg d).trans_lt hq) hδ hC
      hmeas hint hmom

/-- **Nontrivial 3D Witness on `Fin 3 → ℝ`**: on `P := volume.restrict (Set.Icc (0 : ℝ) 1)`,
`X u ω = (if ω = 0 ∧ u 0 = 0 then 1 else 0) + ∑ i : Fin 3, ω * u i` fails continuity at `ω = 0`
yet admits a measurable, everywhere continuous, locally `(1 / 8)`-Hölder modification (`p = 4`,
`q = 4`, `δ = 1`, `C = 81`). -/
theorem exists_nontrivial_locallyHolder_modification_fin3 :
    let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let X : (Fin 3 → ℝ) → ℝ → ℝ := fun u ω ↦
      (if ω = 0 ∧ u 0 = 0 then 1 else 0) + ∑ i : Fin 3, ω * u i
    (¬ Continuous (X · 0)) ∧
    ∃ Y : (Fin 3 → ℝ) → ℝ → ℝ,
      IsModification P X Y ∧ (∀ u, Measurable (Y u)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ ω, MemHolderLocally (1 / 8 : ℝ≥0) (Y · ω)) := by
  classical
  let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let X : (Fin 3 → ℝ) → ℝ → ℝ := fun u ω ↦
    (if ω = 0 ∧ u 0 = 0 then 1 else 0) + ∑ i : Fin 3, ω * u i
  let X₀ : (Fin 3 → ℝ) → ℝ → ℝ := fun u ω ↦ ∑ i : Fin 3, ω * u i
  have hP_zero : P {(0 : ℝ)} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) zero_le
  have hX_ae (u : Fin 3 → ℝ) : X u =ᵐ[P] X₀ u := by
    rw [EventuallyEq, ae_iff]
    refine le_antisymm ((measure_mono fun ω hω ↦ ?_).trans_eq hP_zero) zero_le
    by_contra hne; simp only [mem_singleton_iff] at hne; exact hω (by simp [X, X₀, hne])
  have hX_meas (u : Fin 3 → ℝ) : AEStronglyMeasurable (X u) P :=
    (Finset.measurable_sum Finset.univ fun _ _ ↦
      measurable_id.mul_const _).aestronglyMeasurable.congr (hX_ae u).symm
  have hbound (u v : Fin 3 → ℝ) {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1) :
      |X₀ u ω - X₀ v ω| ^ (4 : ℝ) ≤ 81 * dist u v ^ (4 : ℝ) := by
    have hdiff : |X₀ u ω - X₀ v ω| ≤ 3 * dist u v := calc
      |X₀ u ω - X₀ v ω| = |∑ i : Fin 3, ω * (u i - v i)| := by
        simp only [X₀, ← Finset.sum_sub_distrib, ← mul_sub]
      _ ≤ ∑ i : Fin 3, |ω| * |u i - v i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [abs_mul])
      _ ≤ ∑ _i : Fin 3, 1 * dist u v := Finset.sum_le_sum fun i _ ↦ mul_le_mul
        (abs_le.mpr ⟨by linarith [hω.1], hω.2⟩) ((Real.dist_eq (u i) (v i)) ▸
          dist_le_pi_dist u v i) (abs_nonneg _) zero_le_one
      _ = 3 * dist u v := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (Real.rpow_le_rpow (abs_nonneg _) hdiff (by norm_num)).trans_eq (by
      rw [Real.mul_rpow (by norm_num) dist_nonneg, show (3 : ℝ) ^ (4 : ℝ) = 81 by norm_num])
  have hint0 (u v : Fin 3 → ℝ) : Integrable (fun ω ↦ |X₀ u ω - X₀ v ω| ^ (4 : ℝ)) P :=
    (integrable_const (81 * dist u v ^ (4 : ℝ))).mono'
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).comp_aestronglyMeasurable
        (((Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_id.mul_const _).sub
          (Finset.measurable_sum Finset.univ fun _ _ ↦
            measurable_id.mul_const _)).aestronglyMeasurable))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
          rw [Real.norm_of_nonneg (by positivity)]; exact hbound u v hω)
  have hmom (u v : Fin 3 → ℝ) (_ : dist u v ≤ 1) :
      ∫ ω, |X u ω - X v ω| ^ (4 : ℝ) ∂P ≤ 81 * dist u v ^ (4 : ℝ) := by
    rw [integral_congr_ae (by filter_upwards [hX_ae u, hX_ae v] with ω h₁ h₂ using by rw [h₁, h₂])]
    refine (integral_mono_ae (hint0 u v) (integrable_const (81 * dist u v ^ (4 : ℝ))) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω; exact hbound u v hω
    · rw [integral_const, smul_eq_mul, measureReal_def]
      dsimp only [P]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hdisc : ¬ Continuous (X · 0) := fun hc ↦ by
    have hlim := (hc.tendsto 0).comp
      (tendsto_pi_nhds.mpr fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [show ((X · 0) ∘ fun n : ℕ ↦ fun _ : Fin 3 ↦ (1 : ℝ) / ((n : ℝ) + 1)) = fun _ ↦ 0 from
      funext fun n ↦ by simp [X, (by positivity : (n : ℝ) + 1 ≠ 0)]] at hlim
    linarith [(by simp [X] : X 0 0 = 1) ▸ tendsto_nhds_unique tendsto_const_nhds hlim]
  obtain ⟨Y, hY_mod, hY_meas, hY_cont, _, hY_loc, _⟩ :=
    exists_measurable_locallyHolder_modification_pi_real_of_local_moment_bound (d := 3) (p := 4)
      (q := 4) (δ := 1) (C := 81) (by norm_num) (by norm_num) zero_lt_one (by norm_num) hX_meas
      (fun u v _ ↦ (hint0 u v).congr
        (by filter_upwards [hX_ae u, hX_ae v] with ω h₁ h₂ using by rw [h₁, h₂])) hmom
  exact ⟨hdisc, Y, hY_mod, hY_meas, hY_cont,
    fun ω ↦ hY_loc ω (1 / 8 : ℝ≥0) (by norm_num) (by norm_num)⟩

end RealLocalMomentCriterion

end ProbabilityTheory
