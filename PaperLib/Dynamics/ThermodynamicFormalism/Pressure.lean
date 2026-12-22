module

public import PaperLib.Dynamics.ThermodynamicFormalism.PartitionSum
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.ContinuousMap.Algebra

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Bowen–Walters Topological Pressure: Coincidence, Calculus, Iterates, Factors, and Witnesses

Building on `PaperLib.Dynamics.ThermodynamicFormalism.PartitionSum`, this module establishes
coincidence of lower and upper Bowen–Walters topological pressure, the algebraic, cohomological,
convexity, iterate-power, and semiconjugacy calculus of `Dynamics.topologicalPressure`, exact
identity-map evaluation, and finite separation witnesses.

## Main declarations

- `Dynamics.topologicalPressureInf_eq_topologicalPressure_of_mapsTo`,
  `Dynamics.topologicalPressureInf_eq_topologicalPressure`: coincidence of lower and upper pressure.
- `Dynamics.topologicalPressure_mono_subset`, `Dynamics.topologicalPressure_mono`,
  `Dynamics.topologicalPressure_mono_of_mapsTo`, `Dynamics.topologicalPressure_add_const`,
  `Dynamics.topologicalPressure_le_add_of_sub_le`: monotonicity, shifts, and difference bounds.
- `Dynamics.coverEntropy_sub_le_topologicalPressure`,
  `Dynamics.topologicalPressure_le_coverEntropy_add`,
  `Dynamics.topologicalPressure_ne_bot_of_mapsTo`,
  `Dynamics.netPressureEntourage_lt_top_of_isCompact_invariant`,
  `Dynamics.topologicalPressure_ne_top_of_coverEntropy_lt_top`: entropy sandwich and finiteness.
- `Dynamics.netPartitionSum_smul_add_le_rpow_mul_rpow`,
  `Dynamics.topologicalPressure_smul_add_le_of_mapsTo`,
  `Dynamics.convexOn_univ_toReal_topologicalPressure`: Hölder log-convexity and convexity on
  `C(X, ℝ)`.
- `Dynamics.topologicalPressure_add_coboundary`, `Dynamics.topologicalPressure_iterate`,
  `Dynamics.topologicalPressure_image_le_of_semiconj`, `UniformEquiv.topologicalPressure_image`:
  coboundary invariance, iterate power formula, and semiconjugacy/conjugacy functoriality.
- `Dynamics.coverEntropy_id_of_totallyBounded`, `Dynamics.topologicalPressure_id_eq_sSup`,
  `Dynamics.topologicalPressure_id_bool_zero_lt_one`: identity-map formula and separation witness.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set UniformSpace
open scoped Topology Uniformity SetRel NNReal

namespace Dynamics

section Helpers

private lemma ereal_add_neg_coe_cancel (x : EReal) (c : ℝ) :
    (x + (c : EReal)) + ((-c : ℝ) : EReal) = x := by
  induction x <;> [simp; (norm_cast; ring); simp]

private noncomputable def erealAddConstOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := x + (c : EReal)
  invFun x := x + ((-c : ℝ) : EReal)
  left_inv x := ereal_add_neg_coe_cancel x c
  right_inv x := by simpa using ereal_add_neg_coe_cancel x (-c)
  map_rel_iff' {x y} := ⟨fun h ↦ by
    have h' : (x + (c : EReal)) + ((-c : ℝ) : EReal) ≤ (y + (c : EReal)) + ((-c : ℝ) : EReal) :=
      add_le_add_left h _
    rwa [ereal_add_neg_coe_cancel, ereal_add_neg_coe_cancel] at h', fun h ↦ add_le_add_left h _⟩

private lemma ereal_mul_inv_coe_cancel {c : ℝ} (hc : 0 < c) (x : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) = x := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  induction x with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr hci)]
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc),
      EReal.mul_top_of_pos (EReal.coe_pos.mpr hci)]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']

private noncomputable def erealMulPosOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal where
  toFun x := (c : EReal) * x
  invFun x := ((c⁻¹ : ℝ) : EReal) * x
  left_inv x := ereal_mul_inv_coe_cancel hc x
  right_inv x := by simpa using ereal_mul_inv_coe_cancel (inv_pos.mpr hc) x
  map_rel_iff' {x y} := ⟨fun h ↦ by
    have h' : ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) ≤ ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * y) :=
      mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr hc).le)
    rwa [ereal_mul_inv_coe_cancel hc, ereal_mul_inv_coe_cancel hc] at h',
    fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)⟩

private lemma expGrowthSup_rpow_le_of_pos {u : ℕ → ℝ≥0∞} {a : ℝ} (ha : 0 < a) :
    expGrowthSup (fun n ↦ u n ^ a) ≤ (a : EReal) * expGrowthSup u := by
  rw [expGrowthSup_le_iff]
  intro b hb
  induction b with
  | bot => exact absurd hb not_lt_bot
  | top =>
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn), EReal.exp_top]; exact le_top
  | coe β =>
    have hb' : erealMulPosOrderIso ha (expGrowthSup u) < (β : EReal) := hb
    have hu_lt : expGrowthSup u < ((a⁻¹ * β : ℝ) : EReal) := by
      have h1 := (erealMulPosOrderIso ha).symm.strictMono hb'
      rw [(erealMulPosOrderIso ha).symm_apply_apply] at h1
      simpa [erealMulPosOrderIso, ← EReal.coe_mul] using h1
    filter_upwards [eventually_le_exp hu_lt] with n hn
    calc u n ^ a ≤ EReal.exp (((a⁻¹ * β : ℝ) : EReal) * (n : EReal)) ^ a :=
          ENNReal.rpow_le_rpow hn ha.le
      _ = EReal.exp ((β : EReal) * (n : EReal)) := by
          rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul, EReal.exp_coe, EReal.exp_coe,
            ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
          congr 2; field_simp [ha.ne']

private lemma expGrowthSup_rpow_of_pos {u : ℕ → ℝ≥0∞} {a : ℝ} (ha : 0 < a) :
    expGrowthSup (fun n ↦ u n ^ a) = (a : EReal) * expGrowthSup u := by
  refine le_antisymm (expGrowthSup_rpow_le_of_pos ha) ?_
  have h1 := expGrowthSup_rpow_le_of_pos (u := fun n ↦ u n ^ a) (inv_pos.mpr ha)
  have hu : (fun n ↦ (u n ^ a) ^ a⁻¹) = u := funext fun n ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ ha.ne', rpow_one]
  rw [hu] at h1
  exact ((erealMulPosOrderIso ha).le_symm_apply).mp h1

private lemma mul_div_succ_linear_bound {m : ℕ} (hm : 1 ≤ m) (s : ℝ) (n : ℕ) :
    n < m * (n / m + 1) ∧ m * (n / m + 1) - n ≤ m ∧
      s * ((n / m + 1 : ℕ) : ℝ) ≤ (s / (m : ℝ)) * (n : ℝ) + |s| := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnq : n < m * (n / m + 1) := by simpa [mul_comm] using Nat.lt_mul_div_succ n hm
  have hdiff : m * (n / m + 1) - n ≤ m := by
    have hdiv : m * (n / m) ≤ n := Nat.mul_div_le n m
    have hmq : m * (n / m + 1) = m * (n / m) + m := by simp [Nat.mul_add]
    omega
  have hq_up : ((n / m + 1 : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) + 1 := by
    have h1 : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
    simpa using add_le_add_right ((le_div_iff₀ hm_pos).mpr h1) 1
  have hq_lo : (n : ℝ) / (m : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) ≤ (m : ℝ) * ((n / m + 1 : ℕ) : ℝ) := by exact_mod_cast hnq.le
    exact (div_le_iff₀ hm_pos).mpr (by linarith)
  have hid : s * ((n : ℝ) / (m : ℝ)) = (s / (m : ℝ)) * (n : ℝ) := by ring
  refine ⟨hnq, hdiff, ?_⟩
  rcases le_or_gt 0 s with hs0 | hsneg
  · exact (mul_le_mul_of_nonneg_left hq_up hs0).trans (by linarith [hid, le_abs_self s])
  · exact (mul_le_mul_of_nonpos_left hq_lo hsneg.le).trans (by linarith [hid, abs_nonneg s])

end Helpers

/-! ### Coincidence of lower and upper topological pressure -/

section Coincidence

variable {X : Type*}

private lemma spanPressureEntourage_comp_le_log_div_add {T : X → X} {φ : X → ℝ} {F : Set X}
    {U : SetRel X X} [U.IsRefl] [U.IsSymm] {ε C : ℝ} (hF : F.Nonempty) (hT : MapsTo T F F)
    (hC : 0 ≤ C) (hm_lb : ∀ x ∈ F, -C ≤ φ x)
    (hosc : ∀ ⦃x y⦄, x ∈ F → y ∈ F → (x, y) ∈ U ○ U → φ y - φ x ≤ ε)
    {m : ℕ} (hm : 1 ≤ m) :
    spanPressureEntourage T φ F (U ○ U) ≤
      ENNReal.log (spanPartitionSum T φ F U m) / (m : EReal) + (ε : EReal) := by
  rcases eq_top_or_lt_top (spanPartitionSum T φ F U m) with htop | hlt
  · rw [htop, ENNReal.log_top,
      EReal.top_div_of_pos_ne_top (Nat.cast_pos'.mpr hm) (EReal.natCast_ne_top m),
      EReal.top_add_coe]
    exact le_top
  have hpos : 0 < spanPartitionSum T φ F U m := by
    refine (ENNReal.ofReal_pos.mpr (Real.exp_pos (-((m : ℝ) * C)))).trans_le ?_
    refine le_iInf₂ fun s hs ↦ ?_
    obtain ⟨x₀, hx₀⟩ := hs.nonempty hF
    have hx₀_s : x₀ ∈ s := Finset.mem_coe.mp hx₀
    have hsum : -((m : ℝ) * C) ≤ birkhoffSum T φ m x₀ := by
      simpa [_root_.nsmul_eq_mul] using nsmul_le_birkhoffSum_of_forall_le (n := m) (b := -C)
        fun j _ ↦ hm_lb _ (hT.iterate j (hs.1 hx₀_s))
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hsum)).trans <|
      Finset.single_le_sum (f := fun x ↦ ENNReal.ofReal (Real.exp (birkhoffSum T φ m x)))
        (fun _ _ ↦ bot_le) hx₀_s
  set r : ℝ := Real.log (spanPartitionSum T φ F U m).toReal
  have hZ_eq : spanPartitionSum T φ F U m = ENNReal.ofReal (Real.exp r) := by
    rw [Real.exp_log (ENNReal.toReal_pos hpos.ne' hlt.ne), ENNReal.ofReal_toReal hlt.ne]
  have hlog_eq : ENNReal.log (spanPartitionSum T φ F U m) / (m : EReal) + (ε : EReal) =
      ((r / (m : ℝ) + ε : ℝ) : EReal) := by
    rw [hZ_eq, ENNReal.log_ofReal_of_pos (Real.exp_pos r), Real.log_exp, ← EReal.coe_natCast,
      ← EReal.coe_div, ← EReal.coe_add]
  rw [hlog_eq, spanPressureEntourage_def, expGrowthSup_le_iff]
  intro b hb
  induction b with
  | bot => exact absurd hb not_lt_bot
  | top =>
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn), EReal.exp_top]; exact le_top
  | coe β =>
    have hb' : r / (m : ℝ) + ε < β := EReal.coe_lt_coe_iff.mp hb
    have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hgap : 0 < β - (r / (m : ℝ) + ε) := sub_pos.mpr hb'
    let K : ℝ := (m : ℝ) * C + |(m : ℝ) * ε + r|
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (K / (β - (r / (m : ℝ) + ε)))
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hn_ge : N₀ ≤ n := le_of_max_le_left hn
    let q : ℕ := n / m + 1
    obtain ⟨hnq, hdiff, hterm⟩ := mul_div_succ_linear_bound hm ((m : ℝ) * ε + r) n
    have hterm' : ((m : ℝ) * ε + r) * (q : ℝ) ≤
        (r / (m : ℝ) + ε) * (n : ℝ) + |(m : ℝ) * ε + r| := by
      have hid : (((m : ℝ) * ε + r) / (m : ℝ)) * (n : ℝ) = (r / (m : ℝ) + ε) * (n : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ ε hm_real_pos.ne', add_comm]
      linarith
    have hbound1 := spanPartitionSum_le_exp_mul_of_le (U ○ U) hT hm_lb hnq.le
    have hbound2 := spanPartitionSum_mul_le_exp_mul_pow hT hm hosc q
    have hpow : spanPartitionSum T φ F U m ^ q = ENNReal.ofReal (Real.exp ((q : ℝ) * r)) := by
      rw [hZ_eq, ← ENNReal.ofReal_pow (Real.exp_nonneg r), ← Real.exp_natCast_mul]
    have hexp_le : (((m * q - n : ℕ) : ℝ) * C) + (((m * q : ℕ) : ℝ) * ε + (q : ℝ) * r) ≤
        β * (n : ℝ) := by
      have hdiff_r : (((m * q - n : ℕ) : ℝ) * C) ≤ (m : ℝ) * C :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff) hC
      have hKn : K ≤ (β - (r / (m : ℝ) + ε)) * (n : ℝ) :=
        ((div_le_iff₀ hgap).mp hN₀).trans ((by gcongr : (N₀ : ℝ) * _ ≤ (n : ℝ) * _).trans_eq
          (mul_comm _ _))
      have hmq_eq : ((m * q : ℕ) : ℝ) * ε + (q : ℝ) * r = ((m : ℝ) * ε + r) * (q : ℝ) := by
        push_cast; ring
      linarith
    have hexp_ereal : EReal.exp ((β : EReal) * (n : EReal)) =
        ENNReal.ofReal (Real.exp (β * (n : ℝ))) := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
    rw [hexp_ereal]
    calc spanPartitionSum T φ F (U ○ U) n
        ≤ ENNReal.ofReal (Real.exp (((m * q - n : ℕ) : ℝ) * C)) *
            (ENNReal.ofReal (Real.exp ((m * q : ℕ) * ε)) *
              ENNReal.ofReal (Real.exp ((q : ℝ) * r))) := by
          rw [← hpow]; exact hbound1.trans (by gcongr)
      _ = ENNReal.ofReal (Real.exp ((((m * q - n : ℕ) : ℝ) * C) +
            (((m * q : ℕ) : ℝ) * ε + (q : ℝ) * r))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← Real.exp_add, ← Real.exp_add]
      _ ≤ ENNReal.ofReal (Real.exp (β * (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)

/-- Coincidence of lower and upper Bowen–Walters topological pressure on a `T`-invariant subset `F`
when `φ` is uniformly continuous and bounded below on `F`. -/
theorem topologicalPressureInf_eq_topologicalPressure_of_mapsTo [UniformSpace X] {T : X → X}
    {φ : X → ℝ} {F : Set X} (hT : MapsTo T F F) (hφ : UniformContinuousOn φ F)
    (hm : ∃ m : ℝ, ∀ x ∈ F, m ≤ φ x) :
    topologicalPressureInf T φ F = topologicalPressure T φ F := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  refine le_antisymm (topologicalPressureInf_le_topologicalPressure T φ F) ?_
  rw [topologicalPressure_eq_spanTopologicalPressure_of_mapsTo hT hφ hm,
    topologicalPressureInf_eq_spanTopologicalPressureInf_of_mapsTo hT hφ hm]
  obtain ⟨m₀, hm₀⟩ := hm
  let C : ℝ := max (-m₀) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hm_lb : ∀ x ∈ F, -C ≤ φ x := fun x hx ↦ by
    have : -C ≤ m₀ := neg_le.mp (le_max_left (-m₀) 0)
    linarith [hm₀ x hx]
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ iSup₂_le fun U₀ hU₀ ↦ ?_
  obtain ⟨W, hW, hW_osc⟩ := exists_mem_uniformity_osc_on hφ hε
  obtain ⟨U : SetRel X X, hU_mem, _, hUU_sub⟩ := comp_symm_mem_uniformity_sets (inter_mem hU₀ hW)
  have : U.IsRefl := isRefl_of_mem_uniformity hU_mem
  have hosc_UU : ∀ ⦃x y⦄, x ∈ F → y ∈ F → (x, y) ∈ U ○ U → φ y - φ x ≤ ε := fun x y hx hy hxy ↦ by
    have hd := hW_osc hx hy (hUU_sub hxy).2
    rw [abs_sub_comm] at hd; exact (le_abs_self _).trans hd
  have h_liminf : spanPressureEntourage T φ F (U ○ U) ≤
      spanPressureInfEntourage T φ F U + (ε : EReal) := by
    have h_ev : ∀ᶠ m : ℕ in atTop,
        (erealAddConstOrderIso ε).symm (spanPressureEntourage T φ F (U ○ U)) ≤
          ENNReal.log (spanPartitionSum T φ F U m) / (m : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with m hm1
      exact ((erealAddConstOrderIso ε).symm_apply_le).mpr
        (spanPressureEntourage_comp_le_log_div_add hF hT hC hm_lb hosc_UU hm1)
    exact ((erealAddConstOrderIso ε).symm_apply_le).mp (Filter.le_liminf_of_le (h := h_ev))
  exact (spanPressureEntourage_antitone T φ F (hUU_sub.trans inter_subset_left)).trans <|
    h_liminf.trans
      (add_le_add_left (spanPressureInfEntourage_le_spanTopologicalPressureInf T φ F hU_mem) _)

/-- Coincidence of lower and upper Bowen–Walters topological pressure on a `T`-invariant subset `F`
when `φ : X → ℝ` is uniformly continuous and bounded below on `F`. -/
theorem topologicalPressureInf_eq_topologicalPressure [UniformSpace X] {T : X → X} {φ : X → ℝ}
    {F : Set X} (hT : MapsTo T F F) (hφ : UniformContinuous φ) (hm : ∃ m : ℝ, ∀ x ∈ F, m ≤ φ x) :
    topologicalPressureInf T φ F = topologicalPressure T φ F :=
  topologicalPressureInf_eq_topologicalPressure_of_mapsTo hT hφ.uniformContinuousOn hm

end Coincidence

/-! ### Algebraic, cohomological, convexity, iterate, and factor calculus -/

section Calculus

variable {X Y : Type*}

/-- Subset monotonicity of Bowen–Walters topological pressure: `F₁ ⊆ F₂` implies
`P(T, φ, F₁) ≤ P(T, φ, F₂)`. -/
theorem topologicalPressure_mono_subset [UniformSpace X] {T : X → X} {φ : X → ℝ} {F₁ F₂ : Set X}
    (hF : F₁ ⊆ F₂) : topologicalPressure T φ F₁ ≤ topologicalPressure T φ F₂ := by
  rw [topologicalPressure_def, topologicalPressure_def]
  exact iSup₂_mono fun U _ ↦ by
    rw [netPressureEntourage_def, netPressureEntourage_def]
    exact expGrowthSup_monotone fun _ ↦ netPartitionSum_mono_subset hF

private lemma netPartitionSum_mono_of_forall_orbit_le {T : X → X} {φ ψ : X → ℝ} {F : Set X}
    {U : SetRel X X} {n : ℕ} (h : ∀ x ∈ F, ∀ k < n, φ (T^[k] x) ≤ ψ (T^[k] x)) :
    netPartitionSum T φ F U n ≤ netPartitionSum T ψ F U n := by
  rw [netPartitionSum_def]
  exact iSup₂_le fun s hs ↦
    (Finset.sum_le_sum fun x hxs ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (birkhoffSum_mono_of_forall_le (h x (hs.1 hxs))))).trans
      (le_netPartitionSum_of_isDynNetIn hs)

/-- Potential monotonicity of Bowen–Walters topological pressure on a `T`-invariant subset `F`. -/
theorem topologicalPressure_mono_of_mapsTo [UniformSpace X] {T : X → X} {φ ψ : X → ℝ} {F : Set X}
    (hT : MapsTo T F F) (hφψ : ∀ x ∈ F, φ x ≤ ψ x) :
    topologicalPressure T φ F ≤ topologicalPressure T ψ F := by
  rw [topologicalPressure_def, topologicalPressure_def]
  refine iSup₂_mono fun U _ ↦ ?_
  rw [netPressureEntourage_def, netPressureEntourage_def]
  exact expGrowthSup_monotone fun _ ↦
    netPartitionSum_mono_of_forall_orbit_le fun _ hx k _ ↦ hφψ _ (hT.iterate k hx)

/-- Global potential monotonicity of Bowen–Walters topological pressure: if `φ ≤ ψ` pointwise on
`X`, then `P(T, φ, F) ≤ P(T, ψ, F)` for every `F ⊆ X`. -/
theorem topologicalPressure_mono [UniformSpace X] {T : X → X} {φ ψ : X → ℝ} (F : Set X)
    (hφψ : ∀ x, φ x ≤ ψ x) : topologicalPressure T φ F ≤ topologicalPressure T ψ F := by
  rw [topologicalPressure_def, topologicalPressure_def]
  refine iSup₂_mono fun U _ ↦ ?_
  rw [netPressureEntourage_def, netPressureEntourage_def]
  exact expGrowthSup_monotone fun _ ↦
    netPartitionSum_mono_of_forall_orbit_le fun x _ k _ ↦ hφψ (T^[k] x)

private lemma netPartitionSum_add_const_le (T : X → X) (φ : X → ℝ) (c : ℝ) (F : Set X)
    (U : SetRel X X) (n : ℕ) :
    netPartitionSum T (fun x ↦ φ x + c) F U n ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * c)) * netPartitionSum T φ F U n := by
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * c))
  rw [netPartitionSum_def]
  refine iSup₂_le fun s hs ↦ ?_
  have hsum : ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T (fun y ↦ φ y + c) n x)) =
      a * ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hb_eq : birkhoffSum T (fun y ↦ φ y + c) n x = birkhoffSum T φ n x + (n : ℝ) * c := by
      change birkhoffSum T (φ + fun _ ↦ c) n x = birkhoffSum T φ n x + (n : ℝ) * c
      rw [birkhoffSum_add_apply, birkhoffSum_const_apply, _root_.nsmul_eq_mul]
    rw [hb_eq, add_comm (birkhoffSum T φ n x), Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [hsum]
  exact mul_le_mul_right (le_netPartitionSum_of_isDynNetIn hs) a

private lemma netPressureEntourage_add_const_le (T : X → X) (φ : X → ℝ) (c : ℝ) (F : Set X)
    (U : SetRel X X) :
    netPressureEntourage T (fun x ↦ φ x + c) F U ≤ netPressureEntourage T φ F U + (c : EReal) := by
  let w : ℕ → ℝ≥0∞ := fun n ↦ EReal.exp ((c : EReal) * (n : EReal))
  have hw_sup : expGrowthSup w = (c : EReal) := expGrowthSup_exp
  have hseq : netPartitionSum T (fun x ↦ φ x + c) F U ≤ w * netPartitionSum T φ F U := fun n ↦ by
    have hexp : ENNReal.ofReal (Real.exp ((n : ℝ) * c)) = w n := by
      dsimp [w]; rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_comm c (n : ℝ), EReal.exp_coe]
    simpa [Pi.mul_apply, hexp] using netPartitionSum_add_const_le T φ c F U n
  rw [netPressureEntourage_def, netPressureEntourage_def]
  calc expGrowthSup (netPartitionSum T (fun x ↦ φ x + c) F U)
      ≤ expGrowthSup (w * netPartitionSum T φ F U) := expGrowthSup_monotone hseq
    _ ≤ expGrowthSup w + expGrowthSup (netPartitionSum T φ F U) :=
        expGrowthSup_mul_le (.inl (hw_sup ▸ EReal.coe_ne_bot c))
          (.inl (hw_sup ▸ EReal.coe_ne_top c))
    _ = expGrowthSup (netPartitionSum T φ F U) + (c : EReal) := by rw [hw_sup, add_comm]

/-- Additive constant shift formula for Bowen–Walters topological pressure:
`P(T, φ + c, F) = P(T, φ, F) + c` (valid unconditionally, including `F = ∅`). -/
theorem topologicalPressure_add_const [UniformSpace X] (T : X → X) (φ : X → ℝ) (c : ℝ)
    (F : Set X) : topologicalPressure T (fun x ↦ φ x + c) F =
      topologicalPressure T φ F + (c : EReal) := by
  have hle : ∀ (ψ : X → ℝ) (d : ℝ),
      topologicalPressure T (fun x ↦ ψ x + d) F ≤ topologicalPressure T ψ F + (d : EReal) := by
    intro ψ d
    rw [topologicalPressure_def]
    exact iSup₂_le fun U hU ↦ (netPressureEntourage_add_const_le T ψ d F U).trans
      (add_le_add_left (netPressureEntourage_le_topologicalPressure T ψ F hU) _)
  refine le_antisymm (hle φ c) ?_
  have hrev := hle (fun x ↦ φ x + c) (-c)
  have hfun : (fun x ↦ φ x + c + -c) = φ := funext fun x ↦ by ring
  rw [hfun] at hrev
  exact ((erealAddConstOrderIso c).le_symm_apply).mp hrev

/-- Difference bound for Bowen–Walters topological pressure: if `φ x - ψ x ≤ C` for all `x ∈ X`,
then `P(T, φ, F) ≤ P(T, ψ, F) + C`. -/
theorem topologicalPressure_le_add_of_sub_le [UniformSpace X] {T : X → X} {φ ψ : X → ℝ}
    {C : ℝ} (F : Set X) (h : ∀ x, φ x - ψ x ≤ C) :
    topologicalPressure T φ F ≤ topologicalPressure T ψ F + (C : EReal) :=
  (topologicalPressure_mono F fun x ↦ by linarith [h x]).trans_eq
    (topologicalPressure_add_const T ψ C F)

/-- Lower entropy sandwich bound `h_top(T, F) - M ≤ P(T, φ, F)` on `T`-invariant `F`. -/
theorem coverEntropy_sub_le_topologicalPressure [UniformSpace X] {T : X → X} {φ : X → ℝ}
    {F : Set X} {M : ℝ} (hT : MapsTo T F F) (hφ : ∀ x ∈ F, |φ x| ≤ M) :
    coverEntropy T F - (M : EReal) ≤ topologicalPressure T φ F := by
  rw [← topologicalPressure_zero T F, sub_eq_add_neg, ← EReal.coe_neg,
    ← topologicalPressure_add_const]
  exact topologicalPressure_mono_of_mapsTo hT fun x hx ↦ by simpa using (abs_le.mp (hφ x hx)).1

/-- Upper entropy sandwich bound `P(T, φ, F) ≤ h_top(T, F) + M` on `T`-invariant `F`. -/
theorem topologicalPressure_le_coverEntropy_add [UniformSpace X] {T : X → X} {φ : X → ℝ}
    {F : Set X} {M : ℝ} (hT : MapsTo T F F) (hφ : ∀ x ∈ F, |φ x| ≤ M) :
    topologicalPressure T φ F ≤ coverEntropy T F + (M : EReal) := by
  rw [← topologicalPressure_zero T F, ← topologicalPressure_add_const]
  exact topologicalPressure_mono_of_mapsTo hT fun x hx ↦ by simpa using (abs_le.mp (hφ x hx)).2

/-- On a nonempty `T`-invariant subset `F` with `|φ x| ≤ M` on `F`, `P(T, φ, F) ≠ ⊥`. -/
theorem topologicalPressure_ne_bot_of_mapsTo [UniformSpace X] {T : X → X} {φ : X → ℝ} {F : Set X}
    {M : ℝ} (hF : F.Nonempty) (hT : MapsTo T F F) (hφ : ∀ x ∈ F, |φ x| ≤ M) :
    topologicalPressure T φ F ≠ ⊥ := by
  have hlb : ((-M : ℝ) : EReal) ≤ topologicalPressure T φ F :=
    (coe_le_topologicalPressureInf_of_mapsTo hF hT fun x hx ↦ (abs_le.mp (hφ x hx)).1).trans
      (topologicalPressureInf_le_topologicalPressure T φ F)
  exact ne_of_gt ((EReal.bot_lt_coe (-M)).trans_le hlb)

/-- On any compact `T`-invariant subset `F` with `|φ x| ≤ M` on `F`, entourage net pressure is
finite (`< ⊤`) at every entourage scale `U ∈ 𝓤 X`. -/
theorem netPressureEntourage_lt_top_of_isCompact_invariant [UniformSpace X] {T : X → X}
    {φ : X → ℝ} {F : Set X} {U : SetRel X X} {M : ℝ} (hF_comp : IsCompact F)
    (hT : MapsTo T F F) (hU : U ∈ 𝓤 X) (hφ : ∀ x ∈ F, |φ x| ≤ M) :
    netPressureEntourage T φ F U < ⊤ := by
  have hmono : netPressureEntourage T φ F U ≤
      netPressureEntourage T (fun x ↦ (0 : X → ℝ) x + M) F U := by
    rw [netPressureEntourage_def, netPressureEntourage_def]
    exact expGrowthSup_monotone fun _ ↦ netPartitionSum_mono_of_forall_orbit_le fun _ hx k _ ↦ by
      simpa using (abs_le.mp (hφ _ (hT.iterate k hx))).2
  calc netPressureEntourage T φ F U
      ≤ netPressureEntourage T 0 F U + (M : EReal) :=
        hmono.trans (netPressureEntourage_add_const_le T 0 M F U)
    _ ≤ coverEntropyEntourage T F U + (M : EReal) := by
        rw [netPressureEntourage_zero]
        exact add_le_add_left (netEntropyEntourage_le_coverEntropyEntourage T F) _
    _ < ⊤ := EReal.add_lt_top (coverEntropyEntourage_finite_of_isCompact_invariant hF_comp hT hU).ne
        (EReal.coe_ne_top M)

/-- On a `T`-invariant subset `F` with `coverEntropy T F < ⊤` and `|φ x| ≤ M` on `F`,
`P(T, φ, F) ≠ ⊤`. -/
theorem topologicalPressure_ne_top_of_coverEntropy_lt_top [UniformSpace X] {T : X → X}
    {φ : X → ℝ} {F : Set X} {M : ℝ} (hT : MapsTo T F F) (hent : coverEntropy T F < ⊤)
    (hφ : ∀ x ∈ F, |φ x| ≤ M) : topologicalPressure T φ F ≠ ⊤ :=
  ((topologicalPressure_le_coverEntropy_add hT hφ).trans_lt
    (EReal.add_lt_top hent.ne (EReal.coe_ne_top M))).ne

/-- Finite-horizon Hölder log-convexity of separated-net partition sums for `t ∈ [0, 1]`. -/
theorem netPartitionSum_smul_add_le_rpow_mul_rpow {T : X → X} {φ ψ : X → ℝ} {F : Set X}
    {U : SetRel X X} {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    netPartitionSum T (fun x ↦ t * φ x + (1 - t) * ψ x) F U n ≤
      netPartitionSum T φ F U n ^ t * netPartitionSum T ψ F U n ^ (1 - t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let p : ℝ := 1 / t
  let q : ℝ := 1 / (1 - t)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]; refine ⟨one_lt_one_div ht0 ht1, by simp [p, q]⟩
  rw [netPartitionSum_def]
  refine iSup₂_le fun s hs ↦ ?_
  let f : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (t * birkhoffSum T φ n x))
  let g : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp ((1 - t) * birkhoffSum T ψ n x))
  have hfg : ∀ x, ENNReal.ofReal (Real.exp (birkhoffSum T (fun y ↦ t * φ y + (1 - t) * ψ y) n x)) =
      f x * g x := fun x ↦ by
    have hb : birkhoffSum T (fun y ↦ t * φ y + (1 - t) * ψ y) n x =
        t * birkhoffSum T φ n x + (1 - t) * birkhoffSum T ψ n x := by
      change birkhoffSum T ((fun y ↦ t • φ y) + (fun y ↦ (1 - t) • ψ y)) n x = _
      rw [birkhoffSum_add_apply, birkhoffSum_smul_apply, birkhoffSum_smul_apply,
        smul_eq_mul, smul_eq_mul]
    rw [hb, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hfp : ∀ x, f x ^ p = ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) := fun x ↦ by
    dsimp [f, p]; rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; field_simp [ht0.ne']
  have hgq : ∀ x, g x ^ q = ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x)) := fun x ↦ by
    dsimp [g, q]; rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; field_simp [h1t.ne']
  calc ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T (fun y ↦ t * φ y + (1 - t) * ψ y) n x))
      = ∑ x ∈ s, f x * g x := Finset.sum_congr rfl fun x _ ↦ hfg x
    _ ≤ (∑ x ∈ s, f x ^ p) ^ (1 / p) * (∑ x ∈ s, g x ^ q) ^ (1 / q) :=
        ENNReal.inner_le_Lp_mul_Lq s f g hpq
    _ = (∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))) ^ t *
          (∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x))) ^ (1 - t) := by
        rw [one_div_one_div t, one_div_one_div (1 - t)]; simp_rw [hfp, hgq]
    _ ≤ netPartitionSum T φ F U n ^ t * netPartitionSum T ψ F U n ^ (1 - t) :=
        mul_le_mul (ENNReal.rpow_le_rpow (le_netPartitionSum_of_isDynNetIn hs) ht0.le)
          (ENNReal.rpow_le_rpow (le_netPartitionSum_of_isDynNetIn hs) h1t.le) bot_le bot_le

/-- Convexity inequality for Bowen–Walters topological pressure on a nonempty `T`-invariant subset
`F` for potentials bounded below on `F`. -/
theorem topologicalPressure_smul_add_le_of_mapsTo [UniformSpace X] {T : X → X} {φ ψ : X → ℝ}
    {F : Set X} {t : ℝ} (hF : F.Nonempty) (hT : MapsTo T F F)
    (hφ : ∃ m : ℝ, ∀ x ∈ F, m ≤ φ x) (hψ : ∃ m : ℝ, ∀ x ∈ F, m ≤ ψ x)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    topologicalPressure T (fun x ↦ t * φ x + (1 - t) * ψ x) F ≤
      (t : EReal) * topologicalPressure T φ F +
        ((1 - t : ℝ) : EReal) * topologicalPressure T ψ F := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  obtain ⟨m₁, hm₁⟩ := hφ
  obtain ⟨m₂, hm₂⟩ := hψ
  obtain ⟨x₀, hx₀⟩ := hF
  rw [topologicalPressure_def]
  refine iSup₂_le fun U hU ↦ ?_
  have hbot_aux : ∀ {χ : X → ℝ} {m c : ℝ}, (∀ x ∈ F, m ≤ χ x) → 0 < c →
      expGrowthSup (fun n ↦ netPartitionSum T χ F U n ^ c) ≠ ⊥ := by
    intro χ m c hm hc
    rw [expGrowthSup_rpow_of_pos hc, ← netPressureEntourage_def]
    have hlb : (m : EReal) ≤ netPressureEntourage T χ F U :=
      (coe_le_netPressureInfEntourage_of_orbit_le U hx₀ fun n ↦ by
        simpa [_root_.nsmul_eq_mul] using nsmul_le_birkhoffSum_of_forall_le (n := n) (b := m)
          fun k _ ↦ hm _ (hT.iterate k hx₀)).trans
        (netPressureInfEntourage_le_netPressureEntourage T χ F U)
    have hmul : ((c * m : ℝ) : EReal) ≤ (c : EReal) * netPressureEntourage T χ F U := by
      rw [EReal.coe_mul]; exact mul_le_mul_of_nonneg_left hlb (EReal.coe_nonneg.mpr hc.le)
    exact ne_of_gt ((EReal.bot_lt_coe (c * m)).trans_le hmul)
  let u₁ : ℕ → ℝ≥0∞ := fun n ↦ netPartitionSum T φ F U n ^ t
  let u₂ : ℕ → ℝ≥0∞ := fun n ↦ netPartitionSum T ψ F U n ^ (1 - t)
  rw [netPressureEntourage_def]
  calc expGrowthSup (netPartitionSum T (fun x ↦ t * φ x + (1 - t) * ψ x) F U)
      ≤ expGrowthSup (u₁ * u₂) :=
        expGrowthSup_monotone fun n ↦ netPartitionSum_smul_add_le_rpow_mul_rpow ht
    _ ≤ expGrowthSup u₁ + expGrowthSup u₂ :=
        expGrowthSup_mul_le (.inl (hbot_aux hm₁ ht0)) (.inr (hbot_aux hm₂ h1t))
    _ = (t : EReal) * netPressureEntourage T φ F U +
          ((1 - t : ℝ) : EReal) * netPressureEntourage T ψ F U := by
        rw [expGrowthSup_rpow_of_pos ht0, expGrowthSup_rpow_of_pos h1t,
          netPressureEntourage_def, netPressureEntourage_def]
    _ ≤ (t : EReal) * topologicalPressure T φ F +
          ((1 - t : ℝ) : EReal) * topologicalPressure T ψ F :=
        add_le_add
          (mul_le_mul_of_nonneg_left (netPressureEntourage_le_topologicalPressure T φ F hU)
            (EReal.coe_nonneg.mpr ht0.le))
          (mul_le_mul_of_nonneg_left (netPressureEntourage_le_topologicalPressure T ψ F hU)
            (EReal.coe_nonneg.mpr h1t.le))

/-- On a nonempty compact uniform space `X` with `coverEntropy T Set.univ < ⊤`, the real-valued
topological pressure functional `φ ↦ (P(T, φ, X)).toReal` is convex on `C(X, ℝ)`. -/
theorem convexOn_univ_toReal_topologicalPressure [UniformSpace X] [CompactSpace X] [Nonempty X]
    {T : X → X} (hent : coverEntropy T univ < ⊤) :
    ConvexOn ℝ univ (fun φ : C(X, ℝ) ↦ (topologicalPressure T φ univ).toReal) := by
  have hfin : ∀ φ : C(X, ℝ),
      topologicalPressure T φ univ ≠ ⊥ ∧ topologicalPressure T φ univ ≠ ⊤ := by
    intro φ
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image φ.continuous).isBounded
    have hM' : ∀ x ∈ (univ : Set X), |φ x| ≤ M := fun x _ ↦ by
      simpa [Real.norm_eq_abs] using hM (φ x) (mem_image_of_mem φ (Set.mem_univ x))
    exact ⟨topologicalPressure_ne_bot_of_mapsTo (M := M) Set.univ_nonempty (mapsTo_univ T _) hM',
      topologicalPressure_ne_top_of_coverEntropy_lt_top (M := M) (mapsTo_univ T _) hent hM'⟩
  refine ⟨convex_univ, fun φ _ ψ _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image φ.continuous).isBounded
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image ψ.continuous).isBounded
  have hle := topologicalPressure_smul_add_le_of_mapsTo (T := T) (F := univ) Set.univ_nonempty
    (mapsTo_univ T _)
    ⟨-M₁, fun x _ ↦ (abs_le.mp (by
      simpa [Real.norm_eq_abs] using hM₁ (φ x) (mem_image_of_mem φ (Set.mem_univ x)))).1⟩
    ⟨-M₂, fun x _ ↦ (abs_le.mp (by
      simpa [Real.norm_eq_abs] using hM₂ (ψ x) (mem_image_of_mem ψ (Set.mem_univ x)))).1⟩
    ⟨ha, by linarith⟩
  have hφ_coe := EReal.coe_toReal (hfin φ).2 (hfin φ).1
  have hψ_coe := EReal.coe_toReal (hfin ψ).2 (hfin ψ).1
  have hcomb : (⇑(a • φ + (1 - a) • ψ) : X → ℝ) = fun x ↦ a * φ x + (1 - a) * ψ x := rfl
  have hcomb_coe := EReal.coe_toReal (hfin (a • φ + (1 - a) • ψ)).2 (hfin (a • φ + (1 - a) • ψ)).1
  rw [← hφ_coe, ← hψ_coe, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← hcomb,
    ← hcomb_coe, EReal.coe_le_coe_iff] at hle
  simpa [smul_eq_mul] using hle

/-- Bounded coboundary invariance of Bowen–Walters topological pressure: for any bounded function
`u : X → ℝ` (`∀ x, |u x| ≤ C`), `P(T, φ + u ∘ T - u, F) = P(T, φ, F)`. -/
theorem topologicalPressure_add_coboundary [UniformSpace X] {T : X → X} {φ u : X → ℝ} {C : ℝ}
    (F : Set X) (hu : ∀ x, |u x| ≤ C) :
    topologicalPressure T (fun x ↦ φ x + u (T x) - u x) F = topologicalPressure T φ F := by
  have hpart : ∀ (ψ v : X → ℝ), (∀ x, |v x| ≤ C) → ∀ (U : SetRel X X) (n : ℕ),
      netPartitionSum T (fun x ↦ ψ x + v (T x) - v x) F U n ≤
        ENNReal.ofReal (Real.exp (2 * C)) * netPartitionSum T ψ F U n := by
    intro ψ v hv U n
    rw [netPartitionSum_def]
    refine iSup₂_le fun s hs ↦ ?_
    calc ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T (fun y ↦ ψ y + v (T y) - v y) n x))
        ≤ ∑ x ∈ s, ENNReal.ofReal (Real.exp (2 * C)) *
            ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hfun : (fun y ↦ ψ y + v (T y) - v y) = ψ + fun y ↦ v (T y) - v y :=
            funext fun _ ↦ add_sub_assoc _ _ _
          rw [hfun, birkhoffSum_add_apply, birkhoffSum_sub_comp_apply]
          linarith [(abs_le.mp (hv (T^[n] x))).2, (abs_le.mp (hv x)).1]
      _ ≤ ENNReal.ofReal (Real.exp (2 * C)) * netPartitionSum T ψ F U n := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_right (le_netPartitionSum_of_isDynNetIn hs) _
  rw [topologicalPressure_def, topologicalPressure_def]
  refine le_antisymm (iSup₂_mono fun U _ ↦ ?_) (iSup₂_mono fun U _ ↦ ?_)
  · rw [netPressureEntourage_def, netPressureEntourage_def]
    exact expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top
      (Eventually.of_forall (hpart φ u hu U))
  · rw [netPressureEntourage_def, netPressureEntourage_def]
    have hrev := hpart (fun x ↦ φ x + u (T x) - u x) (-u) (fun x ↦ by simpa using hu x) U
    have hfun : (fun x ↦ (φ x + u (T x) - u x) + (-u) (T x) - (-u) x) = φ :=
      funext fun x ↦ by simp; ring
    rw [hfun] at hrev
    exact expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top (Eventually.of_forall hrev)

private lemma birkhoffSum_iterate_eq {T : X → X} (φ : X → ℝ) (k m : ℕ) (x : X) :
    birkhoffSum (T^[k]) (birkhoffSum T φ k) m x = birkhoffSum T φ (k * m) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [birkhoffSum_succ_apply, ih, ← Function.iterate_mul, Nat.mul_succ,
      birkhoffSum_add_right_apply]

private lemma dynEntourage_iterate_dynEntourage {T : X → X} (U : SetRel X X) {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) : dynEntourage (T^[k]) (dynEntourage T U k) m = dynEntourage T U (k * m) := by
  ext ⟨x, y⟩; simp only [mem_dynEntourage, ← Function.iterate_mul]
  refine ⟨fun h i hi ↦ ?_, fun h j hj r hr ↦ ?_⟩
  · have hxy := h (i / k) (Nat.div_lt_of_lt_mul hi) (i % k) (Nat.mod_lt i hk)
    rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.mod_add_div i k] at hxy
  · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact h (r + k * j) ((Nat.add_lt_add_right hr _).trans_le
      ((by ring : k + k * j = k * (j + 1)).trans_le (Nat.mul_le_mul_left k hj)))

private lemma dynEntourage_mul_subset_iterate {T : X → X} (U : SetRel X X) {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) : dynEntourage T U (k * m) ⊆ dynEntourage (T^[k]) U m := fun ⟨_, _⟩ hxy ↦ by
  simp only [mem_dynEntourage, ← Function.iterate_mul] at hxy ⊢
  exact fun j hj ↦ hxy (k * j) (Nat.mul_lt_mul_of_pos_left hj hk)

private lemma expGrowthSup_comp_mul_netPartitionSum {T : X → X} {φ : X → ℝ} {F : Set X}
    {U : SetRel X X} {M : ℝ} {k : ℕ} (hF : F.Nonempty) (hT : MapsTo T F F)
    (hφ : ∀ x ∈ F, |φ x| ≤ M) (hk : 1 ≤ k) :
    expGrowthSup (fun m ↦ netPartitionSum T φ F U (k * m)) =
      (k : EReal) * netPressureEntourage T φ F U := by
  obtain ⟨x₀, hx₀⟩ := hF
  have hM0 : 0 ≤ M := (abs_nonneg (φ x₀)).trans (hφ x₀ hx₀)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ereal : ((k : ℝ) : EReal) = (k : EReal) := EReal.coe_natCast
  apply le_antisymm
  · rw [expGrowthSup_le_iff]
    intro b hb
    induction b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      filter_upwards [eventually_ge_atTop 1] with m hm
      simp [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hm)]
    | coe β =>
      have hb' : erealMulPosOrderIso hk_pos (netPressureEntourage T φ F U) < (β : EReal) := by
        simpa [erealMulPosOrderIso, hk_ereal] using hb
      have hlt : netPressureEntourage T φ F U < (((k : ℝ)⁻¹ * β : ℝ) : EReal) := by
        have h1 := (erealMulPosOrderIso hk_pos).symm.strictMono hb'
        rw [(erealMulPosOrderIso hk_pos).symm_apply_apply] at h1
        simpa [erealMulPosOrderIso, ← EReal.coe_mul] using h1
      rw [netPressureEntourage_def] at hlt
      have hev := (eventually_le_exp hlt).filter_mono
        (tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m hk) tendsto_id)
      filter_upwards [hev] with m hm
      have hm' : netPartitionSum T φ F U (k * m) ≤
          EReal.exp ((((k : ℝ)⁻¹ * β : ℝ) : EReal) * ((k * m : ℕ) : EReal)) := hm
      calc netPartitionSum T φ F U (k * m)
          ≤ EReal.exp ((((k : ℝ)⁻¹ * β : ℝ) : EReal) * ((k * m : ℕ) : EReal)) := hm'
        _ = EReal.exp ((β : EReal) * (m : EReal)) := by
            congr 1
            rw [← EReal.coe_natCast, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul]
            congr 1; push_cast; field_simp [hk_pos.ne']
  · rw [← hk_ereal]
    change erealMulPosOrderIso hk_pos (netPressureEntourage T φ F U) ≤
      expGrowthSup (fun m ↦ netPartitionSum T φ F U (k * m))
    rw [← (erealMulPosOrderIso hk_pos).le_symm_apply, netPressureEntourage_def]
    change expGrowthSup (netPartitionSum T φ F U) ≤
      (((k : ℝ)⁻¹ : ℝ) : EReal) * expGrowthSup (fun m ↦ netPartitionSum T φ F U (k * m))
    rw [expGrowthSup_le_iff]
    intro b hb
    induction b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn)]
    | coe β =>
      have hb' : (erealMulPosOrderIso hk_pos).symm
          (expGrowthSup (fun m ↦ netPartitionSum T φ F U (k * m))) < (β : EReal) := hb
      have hA_lt : expGrowthSup (fun m ↦ netPartitionSum T φ F U (k * m)) <
          (((k : ℝ) * β : ℝ) : EReal) := by
        have h1 := (erealMulPosOrderIso hk_pos).strictMono hb'
        change erealMulPosOrderIso hk_pos _ < ((k : ℝ) : EReal) * (β : EReal) at h1
        rwa [(erealMulPosOrderIso hk_pos).apply_symm_apply, ← EReal.coe_mul] at h1
      obtain ⟨γ, hA_γ, hγ_kβ⟩ : ∃ γ : ℝ,
          expGrowthSup (fun m ↦ netPartitionSum T φ F U (k * m)) < (γ : EReal) ∧
            γ < (k : ℝ) * β := by
        generalize expGrowthSup (fun m ↦ netPartitionSum T φ F U (k * m)) = A at hA_lt
        induction A with
        | bot => exact ⟨(k : ℝ) * β - 1, EReal.bot_lt_coe _, by linarith⟩
        | top => exact absurd hA_lt not_top_lt
        | coe α =>
          have hα : α < (k : ℝ) * β := EReal.coe_lt_coe_iff.mp hA_lt
          exact ⟨(α + (k : ℝ) * β) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
      have hgap : 0 < β - γ / (k : ℝ) := sub_pos.mpr ((div_lt_iff₀ hk_pos).mpr (by linarith))
      have hdiv_tendsto : Tendsto (fun n : ℕ ↦ n / k + 1) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        refine ⟨B * k, fun n hn ↦ ?_⟩
        have : B ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr hn
        omega
      have hev_km : ∀ᶠ n : ℕ in atTop,
          netPartitionSum T φ F U (k * (n / k + 1)) ≤
            EReal.exp ((γ : EReal) * ((n / k + 1 : ℕ) : EReal)) :=
        hdiv_tendsto.eventually (eventually_le_exp hA_γ)
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (((k : ℝ) * M + |γ|) / (β - γ / (k : ℝ)))
      filter_upwards [hev_km, eventually_ge_atTop N₀] with n hn_km hn_N₀
      let q : ℕ := n / k + 1
      obtain ⟨hnq, hdiff, hγq⟩ := mul_div_succ_linear_bound hk γ n
      have hstep : netPartitionSum T φ F U n ≤
          ENNReal.ofReal (Real.exp ((k : ℝ) * M)) * netPartitionSum T φ F U (k * q) := by
        rw [netPartitionSum_def]
        refine iSup₂_le fun s hs ↦ ?_
        calc ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))
            ≤ ∑ x ∈ s, ENNReal.ofReal (Real.exp ((k : ℝ) * M)) *
                ENNReal.ofReal (Real.exp (birkhoffSum T φ (k * q) x)) := by
              refine Finset.sum_le_sum fun x hxs ↦ ?_
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
              have hrem : -(((k * q - n : ℕ) : ℝ) * M) ≤
                  birkhoffSum T φ (k * q - n) (T^[n] x) := by
                simpa [_root_.nsmul_eq_mul] using
                  nsmul_le_birkhoffSum_of_forall_le (T := T) (φ := φ) (b := -M)
                    (n := k * q - n) (x := T^[n] x) fun j _ ↦ by
                      rw [← Function.iterate_add_apply]
                      exact (abs_le.mp (hφ _ (hT.iterate _ (hs.1 hxs)))).1
              have hbkq : birkhoffSum T φ (k * q) x =
                  birkhoffSum T φ n x + birkhoffSum T φ (k * q - n) (T^[n] x) := by
                conv_lhs => rw [← Nat.add_sub_of_le hnq.le]
                exact birkhoffSum_add_right_apply T φ n (k * q - n) x
              have hdiff_r : (((k * q - n : ℕ) : ℝ) * M) ≤ (k : ℝ) * M :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff) hM0
              linarith
          _ ≤ ENNReal.ofReal (Real.exp ((k : ℝ) * M)) * netPartitionSum T φ F U (k * q) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_right (le_netPartitionSum_of_isDynNetIn (hs.of_le hnq.le)) _
      have hexp_le : (k : ℝ) * M + γ * (q : ℝ) ≤ β * (n : ℝ) := by
        have hKn : (k : ℝ) * M + |γ| ≤ (β - γ / (k : ℝ)) * (n : ℝ) :=
          ((div_le_iff₀ hgap).mp hN₀).trans ((by gcongr : (N₀ : ℝ) * _ ≤ (n : ℝ) * _).trans_eq
            (mul_comm _ _))
        linarith
      have hexp_γ : EReal.exp ((γ : EReal) * (q : EReal)) =
          ENNReal.ofReal (Real.exp (γ * (q : ℝ))) := by
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
      have hexp_β : EReal.exp ((β : EReal) * (n : EReal)) =
          ENNReal.ofReal (Real.exp (β * (n : ℝ))) := by
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
      have hn_km' : netPartitionSum T φ F U (k * q) ≤
          ENNReal.ofReal (Real.exp (γ * (q : ℝ))) := hexp_γ ▸ hn_km
      rw [hexp_β]
      calc netPartitionSum T φ F U n
          ≤ ENNReal.ofReal (Real.exp ((k : ℝ) * M)) *
              ENNReal.ofReal (Real.exp (γ * (q : ℝ))) := hstep.trans (by gcongr)
        _ = ENNReal.ofReal (Real.exp ((k : ℝ) * M + γ * (q : ℝ))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        _ ≤ ENNReal.ofReal (Real.exp (β * (n : ℝ))) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)

/-- Iterate power formula for Bowen–Walters topological pressure: for uniformly continuous `T`,
`T`-invariant `F`, bounded `φ` on `F`, and `1 ≤ k`, `P(T^[k], S_k φ, F) = k * P(T, φ, F)`. -/
theorem topologicalPressure_iterate [UniformSpace X] {T : X → X} {φ : X → ℝ} {F : Set X}
    {M : ℝ} {k : ℕ} (hT_uc : UniformContinuous T) (hT : MapsTo T F F)
    (hφ : ∀ x ∈ F, |φ x| ≤ M) (hk : 1 ≤ k) :
    topologicalPressure (T^[k]) (birkhoffSum T φ k) F =
      (k : EReal) * topologicalPressure T φ F := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp [EReal.mul_bot_of_pos (Nat.cast_pos'.mpr hk)]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  apply le_antisymm
  · rw [topologicalPressure_def]
    refine iSup₂_le fun U hU ↦ ?_
    have hnet : ∀ m : ℕ, netPartitionSum (T^[k]) (birkhoffSum T φ k) F U m ≤
        netPartitionSum T φ F U (k * m) := fun m ↦ by
      rw [netPartitionSum_def]
      refine iSup₂_le fun s hs ↦ ?_
      have hs' : IsDynNetIn T F U (k * m) (s : Set X) :=
        ⟨hs.1, hs.2.mono fun z ↦ SetRel.ball_mono (SetRel.inv_mono
          (dynEntourage_mul_subset_iterate U hk m)) z⟩
      simpa [birkhoffSum_iterate_eq] using le_netPartitionSum_of_isDynNetIn (φ := φ) hs'
    rw [netPressureEntourage_def]
    calc expGrowthSup (netPartitionSum (T^[k]) (birkhoffSum T φ k) F U)
        ≤ expGrowthSup (fun m ↦ netPartitionSum T φ F U (k * m)) := expGrowthSup_monotone hnet
      _ = (k : EReal) * netPressureEntourage T φ F U :=
          expGrowthSup_comp_mul_netPartitionSum hF hT hφ hk
      _ ≤ (k : EReal) * topologicalPressure T φ F :=
          mul_le_mul_of_nonneg_left (netPressureEntourage_le_topologicalPressure T φ F hU)
            (Nat.cast_nonneg' k)
  · rw [← EReal.coe_natCast]
    change erealMulPosOrderIso hk_pos (topologicalPressure T φ F) ≤
      topologicalPressure (T^[k]) (birkhoffSum T φ k) F
    rw [← (erealMulPosOrderIso hk_pos).le_symm_apply, topologicalPressure_def (T := T)]
    refine iSup₂_le fun U hU ↦ ?_
    rw [(erealMulPosOrderIso hk_pos).le_symm_apply]
    change ((k : ℝ) : EReal) * netPressureEntourage T φ F U ≤
      topologicalPressure (T^[k]) (birkhoffSum T φ k) F
    rw [EReal.coe_natCast, ← expGrowthSup_comp_mul_netPartitionSum hF hT hφ hk]
    have h_eq : netPartitionSum (T^[k]) (birkhoffSum T φ k) F (dynEntourage T U k) =
        fun m ↦ netPartitionSum T φ F U (k * m) := by
      ext m
      simp only [netPartitionSum_def, IsDynNetIn, dynEntourage_iterate_dynEntourage U hk m,
        birkhoffSum_iterate_eq]
    rw [← h_eq, ← netPressureEntourage_def]
    exact netPressureEntourage_le_topologicalPressure (T^[k]) (birkhoffSum T φ k) F
      (dynEntourage_mem_uniformity hT_uc hU k)

/-- Uniform semiconjugacy inequality for Bowen–Walters topological pressure: if `f : X → Y` is
uniformly continuous and semiconjugates `T` to `S`, then `P(S, χ, f '' F) ≤ P(T, χ ∘ f, F)`. -/
theorem topologicalPressure_image_le_of_semiconj [UniformSpace X] [UniformSpace Y] {T : X → X}
    {S : Y → Y} {f : X → Y} (hf : Function.Semiconj f T S) (huc : UniformContinuous f)
    (χ : Y → ℝ) (F : Set X) :
    topologicalPressure S χ (f '' F) ≤ topologicalPressure T (χ ∘ f) F := by
  classical
  rw [topologicalPressure_def]
  refine iSup₂_le fun V hV ↦ ?_
  let U : SetRel X X := Prod.map f f ⁻¹' V
  have hpart : ∀ n : ℕ,
      netPartitionSum S χ (f '' F) V n ≤ netPartitionSum T (χ ∘ f) F U n := fun n ↦ by
    rw [netPartitionSum_def]
    refine iSup₂_le fun t ht ↦ ?_
    rcases t.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · simp
    obtain ⟨x₀, _, _⟩ := ht.1 hy₀
    have : Nonempty X := ⟨x₀⟩
    choose! g hg_mem hg_eq using fun y (hyt : y ∈ t) ↦ ht.1 hyt
    have hinj : Set.InjOn g t := fun y₁ hy₁ y₂ hy₂ hgy ↦ by
      rw [← hg_eq y₁ hy₁, ← hg_eq y₂ hy₂, hgy]
    let s : Finset X := t.image g
    have hs_net : IsDynNetIn T F U n (s : Set X) := by
      refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hxne ↦ ?_⟩
      · rcases mem_image.mp (by simpa [s] using hx) with ⟨y, hyt, rfl⟩
        exact hg_mem y hyt
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨y₁, hy₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₂) with ⟨y₂, hy₂, rfl⟩
        refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        have hfz₁ : f z ∈ (dynEntourage S V n).inv.ball y₁ := by
          change (y₁, f z) ∈ dynEntourage S V n
          rw [← hg_eq y₁ hy₁]
          change (g y₁, z) ∈ Prod.map f f ⁻¹' dynEntourage S V n
          rwa [hf.preimage_dynEntourage V n]
        have hfz₂ : f z ∈ (dynEntourage S V n).inv.ball y₂ := by
          change (y₂, f z) ∈ dynEntourage S V n
          rw [← hg_eq y₂ hy₂]
          change (g y₂, z) ∈ Prod.map f f ⁻¹' dynEntourage S V n
          rwa [hf.preimage_dynEntourage V n]
        exact Set.disjoint_left.mp (ht.2 hy₁ hy₂ fun hy ↦ hxne (congrArg g hy)) hfz₁ hfz₂
    have hsum : ∑ y ∈ t, ENNReal.ofReal (Real.exp (birkhoffSum S χ n y)) =
        ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T (χ ∘ f) n x)) := by
      rw [Finset.sum_image fun y₁ hy₁ y₂ hy₂ hgy ↦ hinj hy₁ hy₂ hgy]
      exact Finset.sum_congr rfl fun y hyt ↦ by
        rw [hf.birkhoffSum_comp_apply χ n (g y), hg_eq y hyt]
    rw [hsum]
    exact le_netPartitionSum_of_isDynNetIn hs_net
  rw [netPressureEntourage_def]
  exact (expGrowthSup_monotone hpart).trans <| by
    rw [← netPressureEntourage_def]
    exact netPressureEntourage_le_topologicalPressure T (χ ∘ f) F (huc hV)

/-- Uniform isomorphism invariance of Bowen–Walters topological pressure: if `e : X ≃ᵤ Y`
conjugates `T` to `S`, then `P(S, χ, e '' F) = P(T, χ ∘ e, F)`. -/
theorem _root_.UniformEquiv.topologicalPressure_image [UniformSpace X] [UniformSpace Y]
    (e : X ≃ᵤ Y) {T : X → X} {S : Y → Y} (he : Function.Semiconj e T S) (χ : Y → ℝ)
    (F : Set X) : topologicalPressure S χ (e '' F) = topologicalPressure T (χ ∘ e) F := by
  refine le_antisymm (topologicalPressure_image_le_of_semiconj he e.uniformContinuous χ F) ?_
  have he_symm : Function.Semiconj e.symm S T := fun y ↦
    e.injective (by rw [e.apply_symm_apply, he (e.symm y), e.apply_symm_apply])
  have h2 := topologicalPressure_image_le_of_semiconj he_symm e.symm.uniformContinuous
    (χ ∘ e) (e '' F)
  have himg : e.symm '' (e '' F) = F := e.toEquiv.symm_image_image F
  rwa [himg, show (χ ∘ e) ∘ e.symm = χ from funext fun _ ↦ by simp] at h2

end Calculus

/-! ### Exact pressure of identity maps and finite separation witnesses -/

section Witnesses

variable {X : Type*}

/-- Every nonempty totally bounded subset `F` of a uniform space has zero topological entropy under
the identity map `id : X → X`. -/
theorem coverEntropy_id_of_totallyBounded [UniformSpace X] {F : Set X} (hF : F.Nonempty)
    (htb : TotallyBounded F) : coverEntropy (id : X → X) F = 0 := by
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) (coverEntropy_nonneg id hF)
  obtain ⟨t, ht_fin, ht_cov⟩ := htb U hU
  have hcov_one : IsDynCoverOf (id : X → X) F U 1 (ht_fin.toFinset : Set X) := by
    intro x hxF
    have hx_mem := ht_cov hxF
    simp only [mem_iUnion, mem_ofPred_eq] at hx_mem
    obtain ⟨y, hyt, hxy⟩ := hx_mem
    exact ⟨y, ht_fin.mem_toFinset.mpr hyt, by rwa [dynEntourage_one]⟩
  have hev : ∀ᶠ n : ℕ in atTop,
      (coverMincard (id : X → X) F U n).toENNReal ≤ (ht_fin.toFinset.card : ℝ≥0∞) * 1 := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hcov_n : IsDynCoverOf (id : X → X) F U n (ht_fin.toFinset : Set X) := fun x hxF ↦ by
      obtain ⟨y, hyt, hxy⟩ := hcov_one hxF
      rw [dynEntourage_one] at hxy
      exact ⟨y, hyt, mem_dynEntourage.mpr fun _ _ ↦ by simpa using hxy⟩
    rw [mul_one]
    exact mod_cast hcov_n.coverMincard_le_card
  exact (expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top _) hev).trans_eq
    (expGrowthSup_const one_ne_zero one_ne_top)

/-- Exact identity-map pressure formula: when `F` is nonempty, `coverEntropy id F = 0`, and `φ` is
bounded above on `F`, `P(id, φ, F) = sSup (φ '' F)`. -/
theorem topologicalPressure_id_eq_sSup [UniformSpace X] {φ : X → ℝ} {F : Set X} (hF : F.Nonempty)
    (hent : coverEntropy (id : X → X) F = 0) (hbdd : BddAbove (φ '' F)) :
    topologicalPressure (id : X → X) φ F = ((sSup (φ '' F) : ℝ) : EReal) := by
  let S : ℝ := sSup (φ '' F)
  apply le_antisymm
  · calc topologicalPressure (id : X → X) φ F
        ≤ topologicalPressure (id : X → X) (fun x ↦ (0 : X → ℝ) x + S) F :=
          topologicalPressure_mono_of_mapsTo (mapsTo_id F) fun x hx ↦ by
            simpa [S] using le_csSup hbdd (mem_image_of_mem φ hx)
      _ = ((S : ℝ) : EReal) := by
          rw [topologicalPressure_add_const, topologicalPressure_zero, hent, zero_add]
  · refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨x, hxF, rfl⟩, hy_lt⟩ := exists_lt_of_lt_csSup (hF.image φ) (sub_lt_self S hε)
    have hx_le : ((φ x : ℝ) : EReal) ≤ topologicalPressure (id : X → X) φ F := by
      refine (coe_le_netPressureInfEntourage_of_orbit_le univ hxF fun n ↦ ?_).trans
        ((netPressureInfEntourage_le_topologicalPressureInf id φ F univ_mem).trans
          (topologicalPressureInf_le_topologicalPressure id φ F))
      rw [(Function.isFixedPt_id x).birkhoffSum_eq φ n, _root_.nsmul_eq_mul]
    have hS_le : ((S : ℝ) : EReal) ≤ ((φ x + ε : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    calc ((S : ℝ) : EReal) ≤ ((φ x : ℝ) : EReal) + (ε : EReal) := by rwa [EReal.coe_add] at hS_le
      _ ≤ topologicalPressure (id : X → X) φ F + (ε : EReal) := add_le_add_left hx_le _

/-- On the two-point discrete uniform space `Bool` (`⊥ : UniformSpace Bool`), the zero potential
and `b ↦ if b then 1 else 0` have exact identity pressures `0` and `1` (`0 < 1`). -/
theorem topologicalPressure_id_bool_zero_lt_one :
    let _ : UniformSpace Bool := ⊥
    topologicalPressure (id : Bool → Bool) 0 univ = 0 ∧
      topologicalPressure (id : Bool → Bool) (fun b ↦ if b then (1 : ℝ) else 0) univ = 1 ∧
      topologicalPressure (id : Bool → Bool) 0 univ <
        topologicalPressure (id : Bool → Bool) (fun b ↦ if b then (1 : ℝ) else 0) univ := by
  let _ : UniformSpace Bool := ⊥
  have hent : coverEntropy (id : Bool → Bool) univ = 0 :=
    coverEntropy_id_of_totallyBounded Set.univ_nonempty (Set.toFinite univ).totallyBounded
  have hp0 : topologicalPressure (id : Bool → Bool) 0 univ = 0 := by
    rw [topologicalPressure_zero, hent]
  let φ₂ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hb2 : BddAbove (φ₂ '' univ) := (Set.toFinite _).bddAbove
  have hsup : sSup (φ₂ '' univ) = 1 :=
    le_antisymm
      (csSup_le (Set.univ_nonempty.image φ₂) (by rintro _ ⟨b, _, rfl⟩; cases b <;> simp [φ₂]))
      (le_csSup hb2 ⟨true, Set.mem_univ true, rfl⟩)
  have hp1 : topologicalPressure (id : Bool → Bool) φ₂ univ = 1 := by
    rw [topologicalPressure_id_eq_sSup Set.univ_nonempty hent hb2, hsup, EReal.coe_one]
  exact ⟨hp0, hp1, hp0.symm ▸ hp1.symm ▸ zero_lt_one⟩

end Witnesses

end Dynamics
