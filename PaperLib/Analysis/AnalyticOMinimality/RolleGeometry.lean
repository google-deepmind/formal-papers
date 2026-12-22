/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.DifferentialTameness
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Differential Geometry of Rolle Leaves

Pure differential-geometric and ODE properties of Rolle leaves `Real.IsRolleLeaf` needed for
Khovanskii–Rolle finiteness in Speissegger's Pfaffian closure theorem:

1. `rolleCutoff` and `IsRolleLeaf.exists_tangent_of_Ioo`: upgrades the `[0, 1]` Rolle tangency
   property from globally `C¹` curves to curves `C¹` on an open interval `Ioo a₀ b₀ ⊇ [0, 1]`.
2. `IsRolleLeaf.mem_of_tangent_curve`: a `C¹` curve on an open interval tangent to a nowhere-
   vanishing `C¹` 1-form `a` that meets a Rolle leaf `L` once remains inside `L` everywhere.
3. `formCLM` and `pullbackForm`: 1-form linear functionals, pullback 1-forms along `C²` maps,
   and chain-rule identities along `C¹` curves.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-- A nonempty clopen subset of a preconnected subspace equals `univ`. -/
theorem eq_univ_of_isClopen_of_isPreconnected {α : Type*} [TopologicalSpace α]
    {T : Set α} (hT : IsPreconnected T) {S : Set T}
    (hS_closed : IsClosed S) (hS_open : IsOpen S) (hS_ne : S.Nonempty) :
    S = univ := by
  have hpc : PreconnectedSpace T := Subtype.preconnectedSpace hT
  exact ((@isClopen_iff T _ hpc S).mp ⟨hS_closed, hS_open⟩).resolve_left hS_ne.ne_empty

/-! ### `C¹` rational cutoff and Rolle tangency on open intervals -/

/-- A `C¹` strictly increasing rational map `ℝ → (-δ, 1 + δ)` equal to the identity on `[0, 1]`. -/
noncomputable def rolleCutoff (δ s : ℝ) : ℝ :=
  if s < 0 then s / (1 - s / δ)
  else if s ≤ 1 then s
  else 1 + (s - 1) / (1 + (s - 1) / δ)

/-- Derivative of `rolleCutoff δ` at `s`. -/
noncomputable def rolleCutoffDeriv (δ s : ℝ) : ℝ :=
  if s < 0 then (1 - s / δ)⁻¹ ^ 2
  else if s ≤ 1 then 1
  else (1 + (s - 1) / δ)⁻¹ ^ 2

@[simp]
theorem rolleCutoff_of_mem_Icc {δ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    rolleCutoff δ s = s := by
  simp only [rolleCutoff, not_lt.mpr hs.1, ↓reduceIte, hs.2]

theorem rolleCutoff_zero (δ : ℝ) : rolleCutoff δ 0 = 0 :=
  rolleCutoff_of_mem_Icc ⟨le_rfl, zero_le_one⟩

theorem rolleCutoff_one (δ : ℝ) : rolleCutoff δ 1 = 1 :=
  rolleCutoff_of_mem_Icc ⟨zero_le_one, le_rfl⟩

@[simp]
theorem rolleCutoffDeriv_of_mem_Icc {δ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    rolleCutoffDeriv δ s = 1 := by
  simp only [rolleCutoffDeriv, not_lt.mpr hs.1, ↓reduceIte, hs.2]

theorem rolleCutoff_mem_Ioo {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    rolleCutoff δ s ∈ Ioo (-δ) (1 + δ) := by
  unfold rolleCutoff
  split_ifs with h0 h1
  · have hden : 0 < 1 - s / δ := by
      have : s / δ < 0 := div_neg_of_neg_of_pos h0 hδ
      linarith
    have hlt0 : s / (1 - s / δ) < 0 := div_neg_of_neg_of_pos h0 hden
    have hgt : -δ < s / (1 - s / δ) := by
      rw [lt_div_iff₀ hden]
      have hmul : (-δ) * (1 - s / δ) = -δ + s := by field_simp; ring
      linarith
    exact ⟨hgt, by linarith⟩
  · push Not at h0
    exact ⟨by linarith, by linarith⟩
  · push Not at h0 h1
    have hden : 0 < 1 + (s - 1) / δ := by
      have : 0 < (s - 1) / δ := div_pos (by linarith) hδ
      linarith
    have hpos : 0 < (s - 1) / (1 + (s - 1) / δ) := div_pos (by linarith) hden
    have hlt : (s - 1) / (1 + (s - 1) / δ) < δ := by
      rw [div_lt_iff₀ hden]
      have hmul : δ * (1 + (s - 1) / δ) = δ + (s - 1) := by field_simp
      linarith
    exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_left_branch {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ 0) :
    HasDerivAt (fun t : ℝ ↦ t / (1 - t / δ)) ((1 - s / δ)⁻¹ ^ 2) s := by
  have hden : 1 - s / δ ≠ 0 := by
    have : s / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hδ.le
    linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id' s
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - t / δ) (-(1 / δ)) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).sub (hd1.div_const δ)
    convert h using 1; ring
  convert hd1.div hd2 hden using 1
  field_simp [hden, hδ.ne']
  ring

private lemma hasDerivAt_right_branch {δ s : ℝ} (hδ : 0 < δ) (hs : 1 ≤ s) :
    HasDerivAt (fun t : ℝ ↦ 1 + (t - 1) / (1 + (t - 1) / δ)) ((1 + (s - 1) / δ)⁻¹ ^ 2) s := by
  have hden : 1 + (s - 1) / δ ≠ 0 := by
    have : 0 ≤ (s - 1) / δ := div_nonneg (by linarith) hδ.le
    linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := by
    have h := (hasDerivAt_id' s).sub (hasDerivAt_const s (1 : ℝ))
    convert h using 1; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + (t - 1) / δ) (1 / δ) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).add (hd1.div_const δ)
    convert h using 1; ring
  have hdq := (hasDerivAt_const s (1 : ℝ)).add (hd1.div hd2 hden)
  convert hdq using 1
  field_simp [hden, hδ.ne']
  ring

theorem hasDerivAt_rolleCutoff {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (rolleCutoff δ) (rolleCutoffDeriv δ s) s := by
  by_cases h0 : s < 0
  · have hEq : rolleCutoff δ =ᶠ[𝓝 s] fun t ↦ t / (1 - t / δ) := by
      filter_upwards [Iio_mem_nhds h0] with t ht
      have hlt : t < 0 := Set.mem_Iio.mp ht
      simp only [rolleCutoff, hlt, ↓reduceIte]
    simpa [rolleCutoffDeriv, h0] using (hasDerivAt_left_branch hδ h0.le).congr_of_eventuallyEq hEq
  · push Not at h0
    by_cases h0eq : s = 0
    · subst h0eq
      have hL : HasDerivWithinAt (rolleCutoff δ) 1 (Iic 0) 0 := by
        have hEq : EqOn (rolleCutoff δ) (fun t ↦ t / (1 - t / δ)) (Iic 0) := fun t ht ↦ by
          by_cases hlt : t < 0
          · simp only [rolleCutoff, hlt, ↓reduceIte]
          · have ht0 : t = 0 := le_antisymm ht (not_lt.mp hlt)
            subst ht0; simp [rolleCutoff]
        have h := (hasDerivAt_left_branch hδ le_rfl).hasDerivWithinAt (s := Iic 0)
        simpa using h.congr hEq (by simp [rolleCutoff])
      have hR : HasDerivWithinAt (rolleCutoff δ) 1 (Ici 0) 0 := by
        have hEq : rolleCutoff δ =ᶠ[𝓝[Ici 0] 0] id := by
          have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[Ici 0] 0 := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Iio 1, Iio_mem_nhds zero_lt_one, fun t ⟨ht1, ht0⟩ ↦ ⟨ht0, ht1⟩⟩
          filter_upwards [hmem] with t ht
          exact rolleCutoff_of_mem_Icc ⟨ht.1, ht.2.le⟩
        exact (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hEq
          (rolleCutoff_zero δ)
      have hU := hL.union hR
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hU
      simpa [rolleCutoffDeriv] using hU
    · have h0lt : 0 < s := lt_of_le_of_ne h0 (Ne.symm h0eq)
      by_cases h1 : s < 1
      · have hEq : rolleCutoff δ =ᶠ[𝓝 s] id := by
          filter_upwards [Ioo_mem_nhds h0lt h1] with t ht
          exact rolleCutoff_of_mem_Icc ⟨ht.1.le, ht.2.le⟩
        simpa [rolleCutoffDeriv, not_lt.mpr h0, h1.le] using
          (hasDerivAt_id s).congr_of_eventuallyEq hEq
      · push Not at h1
        by_cases h1eq : s = 1
        · subst h1eq
          have hL : HasDerivWithinAt (rolleCutoff δ) 1 (Iic 1) 1 := by
            have hEq : rolleCutoff δ =ᶠ[𝓝[Iic 1] 1] id := by
              have hmem : Ioc (0 : ℝ) 1 ∈ 𝓝[Iic 1] 1 := by
                rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
                exact ⟨Ioi 0, Ioi_mem_nhds zero_lt_one, fun t ⟨ht0, ht1⟩ ↦ ⟨ht0, ht1⟩⟩
              filter_upwards [hmem] with t ht
              exact rolleCutoff_of_mem_Icc ⟨ht.1.le, ht.2⟩
            exact (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hEq
              (rolleCutoff_one δ)
          have hR : HasDerivWithinAt (rolleCutoff δ) 1 (Ici 1) 1 := by
            have hEq : EqOn (rolleCutoff δ)
                (fun t ↦ 1 + (t - 1) / (1 + (t - 1) / δ)) (Ici 1) := fun t ht ↦ by
              by_cases hle : t ≤ 1
              · have ht1 : t = 1 := le_antisymm hle ht
                subst ht1; simp [rolleCutoff]
              · have ht0 : ¬ t < 0 := not_lt.mpr (by linarith)
                simp only [rolleCutoff, ht0, hle, ↓reduceIte]
            have h := (hasDerivAt_right_branch hδ le_rfl).hasDerivWithinAt (s := Ici 1)
            simpa using h.congr hEq (by simp [rolleCutoff])
          have hU := hL.union hR
          rw [Iic_union_Ici, hasDerivWithinAt_univ] at hU
          simpa [rolleCutoffDeriv, not_lt.mpr zero_le_one] using hU
        · have h1lt : 1 < s := lt_of_le_of_ne h1 (Ne.symm h1eq)
          have hEq : rolleCutoff δ =ᶠ[𝓝 s] fun t ↦ 1 + (t - 1) / (1 + (t - 1) / δ) := by
            filter_upwards [Ioi_mem_nhds h1lt] with t ht
            have ht' : 1 < t := Set.mem_Ioi.mp ht
            have ht0 : ¬ t < 0 := not_lt.mpr (by linarith)
            have ht1 : ¬ t ≤ 1 := not_le.mpr ht'
            simp only [rolleCutoff, ht0, ht1, ↓reduceIte]
          simpa [rolleCutoffDeriv, not_lt.mpr h0, not_le.mpr h1lt] using
            (hasDerivAt_right_branch hδ h1).congr_of_eventuallyEq hEq

theorem continuous_rolleCutoffDeriv {δ : ℝ} (hδ : 0 < δ) : Continuous (rolleCutoffDeriv δ) := by
  have hEq : rolleCutoffDeriv δ =
      fun s ↦ (1 - min 0 s / δ)⁻¹ ^ 2 * (1 + (max 1 s - 1) / δ)⁻¹ ^ 2 := by
    funext s
    unfold rolleCutoffDeriv
    split_ifs with h0 h1
    · rw [min_eq_right h0.le, max_eq_left (by linarith)]; simp
    · push Not at h0
      rw [min_eq_left h0, max_eq_left h1]; simp
    · push Not at h0 h1
      rw [min_eq_left h0, max_eq_right h1.le]; simp
  rw [hEq]
  have hden1 : ∀ s : ℝ, 1 - min 0 s / δ ≠ 0 := fun s ↦ by
    have : min 0 s / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (min_le_left 0 s) hδ.le
    linarith
  have hden2 : ∀ s : ℝ, 1 + (max 1 s - 1) / δ ≠ 0 := fun s ↦ by
    have : 0 ≤ (max 1 s - 1) / δ := div_nonneg (sub_nonneg.mpr (le_max_left 1 s)) hδ.le
    linarith
  have hc1 : Continuous (fun s : ℝ ↦ (1 - min 0 s / δ)⁻¹ ^ 2) :=
    ((continuous_const.sub ((continuous_const.min continuous_id).div_const δ)).inv₀ hden1).pow 2
  have hc2 : Continuous (fun s : ℝ ↦ (1 + (max 1 s - 1) / δ)⁻¹ ^ 2) :=
    ((continuous_const.add (((continuous_const.max continuous_id).sub continuous_const).div_const
      δ)).inv₀ hden2).pow 2
  exact hc1.mul hc2

theorem contDiff_rolleCutoff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (rolleCutoff δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_rolleCutoff hδ s).differentiableAt, ?_⟩
  have hEq : deriv (rolleCutoff δ) = rolleCutoffDeriv δ :=
    funext fun s ↦ (hasDerivAt_rolleCutoff hδ s).deriv
  rw [hEq]
  exact continuous_rolleCutoffDeriv hδ

/-- Upgrades the Rolle tangency property of `Real.IsRolleLeaf` to curves `C¹` on an open interval
`Ioo a₀ b₀` containing `[0, 1]`. -/
theorem IsRolleLeaf.exists_tangent_of_Ioo {n : ℕ} {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} {L : Set (Fin n → ℝ)}
    (hL : IsRolleLeaf U a L) {γ : ℝ → Fin n → ℝ} {a₀ b₀ : ℝ}
    (ha₀ : a₀ < 0) (hb₀ : 1 < b₀) (hγ : ContDiffOn ℝ 1 γ (Ioo a₀ b₀))
    (hγU : ∀ t ∈ Ioo a₀ b₀, γ t ∈ U) (h0 : γ 0 ∈ L) (h1 : γ 1 ∈ L) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∑ i : Fin n, a (γ t) i * deriv (fun s ↦ γ s i) t = 0 := by
  let δ : ℝ := min (-a₀) (b₀ - 1)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hmaps : ∀ s : ℝ, rolleCutoff δ s ∈ Ioo a₀ b₀ := fun s ↦ by
    have hs := rolleCutoff_mem_Ioo hδ s
    have hδ1 : δ ≤ -a₀ := min_le_left _ _
    have hδ2 : δ ≤ b₀ - 1 := min_le_right _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcomp : ContDiff ℝ 1 (γ ∘ rolleCutoff δ) :=
    hγ.comp_contDiff (contDiff_rolleCutoff hδ) hmaps
  obtain ⟨t, ht, htang⟩ := hL.2.2.2.2 (γ ∘ rolleCutoff δ) hcomp
    (fun s _ ↦ hγU _ (hmaps s))
    (by simpa [Function.comp_apply, rolleCutoff_zero] using h0)
    (by simpa [Function.comp_apply, rolleCutoff_one] using h1)
  refine ⟨t, ht, ?_⟩
  have hEq : (fun s ↦ γ (rolleCutoff δ s)) =ᶠ[𝓝 t] γ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [rolleCutoff_of_mem_Icc ⟨hs.1.le, hs.2.le⟩]
  have hEq_i : ∀ i : Fin n, (fun s ↦ γ (rolleCutoff δ s) i) =ᶠ[𝓝 t] fun s ↦ γ s i := fun i ↦ by
    filter_upwards [hEq] with s hs; exact congrFun hs i
  have hγt : γ (rolleCutoff δ t) = γ t := by
    rw [rolleCutoff_of_mem_Icc ⟨ht.1.le, ht.2.le⟩]
  simpa only [Function.comp_apply, hγt,
    (Filter.EventuallyEq.deriv_eq (hEq_i _))] using htang

/-! ### Tangent curves remain inside a Rolle leaf -/

/-- The continuous linear functional `v ↦ ∑ i, w i * v i` on `Fin m → ℝ`. -/
def formCLM {m : ℕ} (w : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin m, w i • ContinuousLinearMap.proj (R := ℝ) i

@[simp]
theorem formCLM_apply {m : ℕ} (w v : Fin m → ℝ) :
    formCLM w v = ∑ i : Fin m, w i * v i := by
  simp [formCLM]

private noncomputable def updateCoordEquiv {n : ℕ} (w : Fin n → ℝ) (i₀ : Fin n) (lam : ℝ)
    (hlam : lam ≠ 0) (hw : w i₀ ≠ 0) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := by
  let fwd : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v ↦ Function.update v i₀ (lam * ∑ i : Fin n, w i * v i)
      map_add' := fun u v ↦ by
        ext j
        by_cases hj : j = i₀
        · rw [hj]
          simp only [Function.update_self, Pi.add_apply]
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro i _; ring
        · simp [Function.update_of_ne hj]
      map_smul' := fun c v ↦ by
        ext j
        by_cases hj : j = i₀
        · rw [hj]
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have : ∑ i : Fin n, w i * (c * v i) = c * ∑ i : Fin n, w i * v i := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          rw [this]; ring
        · simp [Function.update_of_ne hj] }
  let inv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun y ↦ Function.update y i₀
        ((y i₀ - lam * ∑ i ∈ Finset.univ.erase i₀, w i * y i) / (lam * w i₀))
      map_add' := fun u v ↦ by
        ext j
        by_cases hj : j = i₀
        · rw [hj]
          simp only [Function.update_self, Pi.add_apply]
          have hsum : ∑ i ∈ Finset.univ.erase i₀, w i * (u i + v i) =
              (∑ i ∈ Finset.univ.erase i₀, w i * u i) +
                ∑ i ∈ Finset.univ.erase i₀, w i * v i := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
          rw [hsum]; ring
        · simp [Function.update_of_ne hj]
      map_smul' := fun c y ↦ by
        ext j
        by_cases hj : j = i₀
        · rw [hj]
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hsum : ∑ i ∈ Finset.univ.erase i₀, w i * (c * y i) =
              c * ∑ i ∈ Finset.univ.erase i₀, w i * y i := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          rw [hsum]; ring
        · simp [Function.update_of_ne hj] }
  have hli : Function.LeftInverse inv fwd := fun v ↦ by
    ext j
    by_cases hj : j = i₀
    · rw [hj]
      simp only [inv, fwd, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self]
      have hsum : ∑ i ∈ Finset.univ.erase i₀,
          w i * Function.update v i₀ (lam * ∑ k, w k * v k) i =
          ∑ i ∈ Finset.univ.erase i₀, w i * v i :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hsum, ← Finset.add_sum_erase Finset.univ (fun i ↦ w i * v i) (Finset.mem_univ i₀)]
      field_simp [hlam, hw]
      ring
    · simp [inv, fwd, Function.update_of_ne hj]
  have hri : Function.RightInverse inv fwd := fun y ↦ by
    ext j
    by_cases hj : j = i₀
    · rw [hj]
      simp only [inv, fwd, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [Function.update_self]
      have hsum : ∑ i ∈ Finset.univ.erase i₀,
          w i * Function.update y i₀
            ((y i₀ - lam * ∑ k ∈ Finset.univ.erase i₀, w k * y k) / (lam * w i₀)) i =
          ∑ i ∈ Finset.univ.erase i₀, w i * y i :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hsum]
      field_simp [hlam, hw]
      ring
    · simp [inv, fwd, Function.update_of_ne hj]
  exact (LinearEquiv.ofLinearMap fwd inv (LinearMap.ext hri)
    (LinearMap.ext hli)).toContinuousLinearEquiv

private lemma updateCoordEquiv_apply {n : ℕ} (w : Fin n → ℝ) (i₀ : Fin n) (lam : ℝ)
    (hlam : lam ≠ 0) (hw : w i₀ ≠ 0) (v : Fin n → ℝ) :
    updateCoordEquiv w i₀ lam hlam hw v =
      Function.update v i₀ (lam * ∑ i : Fin n, w i * v i) := rfl

private lemma isOpen_in_Ioo_of_tangent {n : ℕ} {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} {L : Set (Fin n → ℝ)}
    (hL : IsRolleLeaf U a L) (hU : IsOpen U) (ha : ContDiffOn ℝ 1 a U)
    (ha_nz : ∀ x ∈ U, a x ≠ 0) {γ : ℝ → Fin n → ℝ} {t₀ t₁ tStar : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ioo t₀ t₁)) (hγU : ∀ t ∈ Ioo t₀ t₁, γ t ∈ U)
    (htang : ∀ t ∈ Ioo t₀ t₁, ∑ i : Fin n, a (γ t) i * deriv (fun s ↦ γ s i) t = 0)
    (htStar : tStar ∈ Ioo t₀ t₁) (hmem : γ tStar ∈ L) :
    ∀ᶠ t in 𝓝 tStar, γ t ∈ L := by
  let p : Fin n → ℝ := γ tStar
  have hpU : p ∈ U := hγU tStar htStar
  have hap_ne : a p ≠ 0 := ha_nz p hpU
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, a p i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hap_ne (funext hall)
  obtain ⟨V, hV_open, hVU, hpV, F, hF_cd, hLV, hF_deriv⟩ := hL.2.2.2.1 p hmem
  have hpLV : p ∈ L ∩ V := ⟨hmem, hpV⟩
  have hFp : F p = 0 := ((Set.ext_iff.mp hLV p).mp hpLV).2
  obtain ⟨lam, hlam, hF_p⟩ := hF_deriv p hpLV
  let H : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ Function.update x i₀ (F x)
  have hHp : H p = Function.update p i₀ 0 := by simp [H, hFp]
  let e := updateCoordEquiv (a p) i₀ lam hlam hi₀
  have hH_cd : ContDiffAt ℝ 1 H p := by
    rw [contDiffAt_pi]
    intro j
    by_cases hj : j = i₀
    · rw [hj]
      simpa [H] using hF_cd.contDiffAt (hV_open.mem_nhds hpV)
    · simpa [H, Function.update_of_ne hj] using
        (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).contDiffAt (x := p)
  have hH_fd : HasFDerivAt H (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) p := by
    have hpi : HasFDerivAt H
        (ContinuousLinearMap.pi fun j : Fin n ↦
          (ContinuousLinearMap.proj (R := ℝ) j).comp (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) p := by
      rw [hasFDerivAt_pi]
      intro j
      by_cases hj : j = i₀
      · rw [hj]
        have hproj : (ContinuousLinearMap.proj (R := ℝ) i₀).comp
            (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
            lam • ∑ i : Fin n, a p i • ContinuousLinearMap.proj (R := ℝ) i := by
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
          change e v i₀ = _
          simp [e, updateCoordEquiv_apply, Finset.mul_sum]
        simpa [H, hproj] using hF_p
      · have hproj : (ContinuousLinearMap.proj (R := ℝ) j).comp
            (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
            ContinuousLinearMap.proj (R := ℝ) j := by
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
          change e v j = v j
          simp [e, updateCoordEquiv_apply, Function.update_of_ne hj]
        simpa [H, Function.update_of_ne hj, hproj] using
          hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) j p
    convert hpi using 1
    ext v j; rfl
  have hH_strict := hH_cd.hasStrictFDerivAt hH_fd one_ne_zero
  let G : (Fin n → ℝ) → (Fin n → ℝ) := hH_cd.localInverse hH_fd one_ne_zero
  have hG_cd : ContDiffAt ℝ 1 G (H p) := hH_cd.to_localInverse hH_fd one_ne_zero
  have hG_cont : ContinuousAt G (H p) := hG_cd.continuousAt
  have hG_hp : G (H p) = p := hH_cd.localInverse_apply_image hH_fd one_ne_zero
  have hG_right : ∀ᶠ y in 𝓝 (H p), H (G y) = y := hH_strict.eventually_right_inverse
  let proj0 : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ Function.update x i₀ 0
  have hproj0_cont : Continuous proj0 :=
    continuous_pi fun j ↦ by
      by_cases hj : j = i₀
      · rw [hj]; simpa [proj0] using continuous_const
      · simpa [proj0, Function.update_of_ne hj] using continuous_apply j
  have hproj0_cd : ContDiff ℝ 1 proj0 :=
    contDiff_pi.mpr fun j ↦ by
      by_cases hj : j = i₀
      · rw [hj]; simpa [proj0] using contDiff_const
      · simpa [proj0, Function.update_of_ne hj] using contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j
  let φ : (Fin n → ℝ) → ℝ := fun x ↦ G (proj0 x) i₀
  let xtilde : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ Function.update x i₀ (φ x)
  have hproj0_p : proj0 p = H p := hHp.symm
  have hφ_cd : ContDiffAt ℝ 1 φ p := by
    have h1 : ContDiffAt ℝ 1 (fun x ↦ G (proj0 x)) p :=
      (hproj0_p ▸ hG_cd).comp p hproj0_cd.contDiffAt
    exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i₀).contDiffAt.comp p h1
  have hxtilde_eq : ∀ᶠ x in 𝓝 p, xtilde x = G (proj0 x) := by
    have h1 : ∀ᶠ x in 𝓝 p, H (G (proj0 x)) = proj0 x :=
      hproj0_cont.continuousAt.eventually (hproj0_p ▸ hG_right)
    filter_upwards [h1] with x hx
    ext j
    by_cases hj : j = i₀
    · rw [hj]; simp [xtilde, φ]
    · have hxj := congrFun hx j
      simp only [H, proj0, Function.update_of_ne hj] at hxj
      simp only [xtilde, Function.update_of_ne hj]
      exact hxj.symm
  have hxtilde_LV : ∀ᶠ x in 𝓝 p, xtilde x ∈ L ∩ V := by
    have h1 : ∀ᶠ x in 𝓝 p, H (G (proj0 x)) = proj0 x :=
      hproj0_cont.continuousAt.eventually (hproj0_p ▸ hG_right)
    have h2 : ∀ᶠ x in 𝓝 p, G (proj0 x) ∈ V := by
      have hGp : G (proj0 p) ∈ V := by rw [hproj0_p, hG_hp]; exact hpV
      exact (hproj0_p ▸ hG_cont).comp hproj0_cont.continuousAt (hV_open.mem_nhds hGp)
    filter_upwards [hxtilde_eq, h1, h2] with x hxeq hHG hGV
    rw [hxeq, hLV]
    have hF0 : F (G (proj0 x)) = 0 := by
      have h0 := congrFun hHG i₀
      simpa [H, proj0] using h0
    exact ⟨hGV, hF0⟩
  -- Build the scalar ODE RHS and verify uniform local Lipschitz continuity
  have ha_at : ContDiffAt ℝ 1 a p := ha.contDiffAt (hU.mem_nhds hpU)
  have ha_i0_at : ContDiffAt ℝ 1 (fun x ↦ a x i₀) p :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i₀).contDiffAt.comp p ha_at
  have ha_j_at : ∀ j : Fin n, ContDiffAt ℝ 1 (fun x ↦ a x j) p := fun j ↦
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).contDiffAt.comp p ha_at
  have hg_lip : ∀ j : Fin n, ∃ K : NNReal, ∃ r > (0 : ℝ),
      LipschitzOnWith K (fun x ↦ -(a x j) / a x i₀) (Metric.ball p r) := fun j ↦ by
    have hcd : ContDiffAt ℝ 1 (fun x ↦ -(a x j) / a x i₀) p :=
      (ha_j_at j).neg.div ha_i0_at hi₀
    obtain ⟨K, s, hs, hlip⟩ := hcd.exists_lipschitzOnWith
    obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨K, r, hr, hlip.mono hbr⟩
  choose Kj rj hrj hlipj using hg_lip
  have ha_nz_ev : ∀ᶠ x in 𝓝 p, a x i₀ ≠ 0 :=
    ha_i0_at.continuousAt.eventually_ne hi₀
  obtain ⟨r_nz, hr_nz, hbr_nz⟩ := Metric.mem_nhds_iff.mp ha_nz_ev
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let r₀ : ℝ := Finset.univ.inf' hne (fun j ↦ min r_nz (rj j))
  have hr₀_pos : 0 < r₀ := by
    exact (Finset.lt_inf'_iff hne).mpr fun j _ ↦ lt_min hr_nz (hrj j)
  have hr₀_le_nz : r₀ ≤ r_nz := le_trans (Finset.inf'_le _ (Finset.mem_univ i₀)) (min_le_left _ _)
  have hr₀_le_j : ∀ j : Fin n, r₀ ≤ rj j := fun j ↦
    le_trans (Finset.inf'_le _ (Finset.mem_univ j)) (min_le_right _ _)
  have hγ_cd_at : ContDiffAt ℝ 1 γ tStar := hγ.contDiffAt (Ioo_mem_nhds htStar.1 htStar.2)
  have hγ_cont_at : ContinuousAt γ tStar := hγ_cd_at.continuousAt
  have hderiv_cont : ∀ j : Fin n, ContinuousAt (fun t ↦ deriv (fun s ↦ γ s j) t) tStar := by
    intro j
    have hcdj : ContDiffOn ℝ 1 (fun s ↦ γ s j) (Ioo t₀ t₁) :=
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp_contDiffOn hγ
    exact (hcdj.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
      (Ioo_mem_nhds htStar.1 htStar.2)
  have hderiv_bdd : ∀ j : Fin n, ∃ M : NNReal, ∀ᶠ t in 𝓝 tStar,
      ‖deriv (fun s ↦ γ s j) t‖ ≤ (M : ℝ) := fun j ↦ by
    have hM := (hderiv_cont j).norm.eventually_lt_const
      (lt_add_one ‖deriv (fun s ↦ γ s j) tStar‖)
    exact ⟨⟨max 0 (‖deriv (fun s ↦ γ s j) tStar‖ + 1), le_max_left _ _⟩,
      by filter_upwards [hM] with t ht; exact le_trans ht.le (le_max_right _ _)⟩
  choose Mj hMj using hderiv_bdd
  let K : NNReal := ∑ j ∈ Finset.univ.erase i₀, Kj j * Mj j
  let rhs : ℝ → ℝ → ℝ := fun t z ↦
    ∑ j ∈ Finset.univ.erase i₀,
      (-(a (Function.update (γ t) i₀ z) j) / a (Function.update (γ t) i₀ z) i₀) *
        deriv (fun s ↦ γ s j) t
  have hupd_ball : ∀ {x : Fin n → ℝ} {z : ℝ}, dist x p < r₀ / 2 → dist z (p i₀) < r₀ / 2 →
      Function.update x i₀ z ∈ Metric.ball p r₀ := by
    intro x z hx hz
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]
    intro j
    by_cases hj : j = i₀
    · rw [hj]; simp only [Function.update_self]; linarith
    · simp only [Function.update_of_ne hj]
      have hx' := (dist_pi_lt_iff (by linarith : 0 < r₀ / 2)).mp hx j
      linarith
  have hupd_dist : ∀ (x : Fin n → ℝ) (z₁ z₂ : ℝ),
      dist (Function.update x i₀ z₁) (Function.update x i₀ z₂) ≤ dist z₁ z₂ := by
    intro x z₁ z₂
    rw [dist_pi_le_iff dist_nonneg]
    intro j
    by_cases hj : j = i₀
    · rw [hj]; simp
    · simp [Function.update_of_ne hj]
  have hlip_rhs : ∀ᶠ t in 𝓝 tStar,
      LipschitzOnWith K (rhs t) (Metric.ball (p i₀) (r₀ / 2)) := by
    have h1 : ∀ᶠ t in 𝓝 tStar, dist (γ t) p < r₀ / 2 :=
      hγ_cont_at (Metric.ball_mem_nhds p (by linarith))
    have h2 : ∀ᶠ t in 𝓝 tStar, ∀ j : Fin n, ‖deriv (fun s ↦ γ s j) t‖ ≤ (Mj j : ℝ) :=
      Filter.eventually_all.mpr hMj
    filter_upwards [h1, h2] with t htγ htM
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z₁ hz₁ z₂ hz₂
    have hb1 : Function.update (γ t) i₀ z₁ ∈ Metric.ball p r₀ :=
      hupd_ball htγ (Metric.mem_ball.mp hz₁)
    have hb2 : Function.update (γ t) i₀ z₂ ∈ Metric.ball p r₀ :=
      hupd_ball htγ (Metric.mem_ball.mp hz₂)
    rw [dist_eq_norm]
    have hdiff : rhs t z₁ - rhs t z₂ = ∑ j ∈ Finset.univ.erase i₀,
        ((-(a (Function.update (γ t) i₀ z₁) j) / a (Function.update (γ t) i₀ z₁) i₀) -
          (-(a (Function.update (γ t) i₀ z₂) j) / a (Function.update (γ t) i₀ z₂) i₀)) *
          deriv (fun s ↦ γ s j) t := by
      simp only [rhs, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hdiff]
    calc ‖∑ j ∈ Finset.univ.erase i₀, _‖
      _ ≤ ∑ j ∈ Finset.univ.erase i₀,
            ‖((-(a (Function.update (γ t) i₀ z₁) j) / a (Function.update (γ t) i₀ z₁) i₀) -
              (-(a (Function.update (γ t) i₀ z₂) j) / a (Function.update (γ t) i₀ z₂) i₀)) *
              deriv (fun s ↦ γ s j) t‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, ((Kj j : ℝ) * dist z₁ z₂) * (Mj j : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul, ← dist_eq_norm]
          have hlj := (hlipj j).dist_le_mul _ (Metric.ball_subset_ball (hr₀_le_j j) hb1)
            _ (Metric.ball_subset_ball (hr₀_le_j j) hb2)
          have hdu : dist (Function.update (γ t) i₀ z₁) (Function.update (γ t) i₀ z₂) ≤
              dist z₁ z₂ := hupd_dist (γ t) z₁ z₂
          have h1' : dist
              (-(a (Function.update (γ t) i₀ z₁) j) / a (Function.update (γ t) i₀ z₁) i₀)
              (-(a (Function.update (γ t) i₀ z₂) j) / a (Function.update (γ t) i₀ z₂) i₀) ≤
              (Kj j : ℝ) * dist z₁ z₂ :=
            le_trans hlj (mul_le_mul_of_nonneg_left hdu (NNReal.coe_nonneg _))
          exact mul_le_mul h1' (htM j) (norm_nonneg _)
            (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)
      _ = (K : ℝ) * dist z₁ z₂ := by
          simp only [K, NNReal.coe_sum, NNReal.coe_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; ring
  let u : ℝ → ℝ := fun t ↦ γ t i₀
  let v : ℝ → ℝ := fun t ↦ φ (γ t)
  have hu_sol : ∀ᶠ t in 𝓝 tStar, HasDerivAt u (rhs t (u t)) t ∧
      u t ∈ Metric.ball (p i₀) (r₀ / 2) := by
    have h1 : ∀ᶠ t in 𝓝 tStar, t ∈ Ioo t₀ t₁ := Ioo_mem_nhds htStar.1 htStar.2
    have h2 : ∀ᶠ t in 𝓝 tStar, dist (γ t) p < r₀ / 2 :=
      hγ_cont_at (Metric.ball_mem_nhds p (by linarith))
    filter_upwards [h1, h2] with t htI htγ
    have hu_mem : u t ∈ Metric.ball (p i₀) (r₀ / 2) := by
      rw [Metric.mem_ball]
      exact (dist_pi_lt_iff (by linarith : 0 < r₀ / 2)).mp htγ i₀
    have hγ_diff : DifferentiableAt ℝ γ t :=
      (hγ.contDiffAt (Ioo_mem_nhds htI.1 htI.2)).differentiableAt one_ne_zero
    have hu_diff : HasDerivAt u (deriv u t) t :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀).differentiableAt.comp
        t hγ_diff).hasDerivAt
    have han : a (γ t) i₀ ≠ 0 := by
      have hbt : γ t ∈ Metric.ball p r_nz :=
        Metric.ball_subset_ball (by linarith) (Metric.mem_ball.mpr htγ)
      exact hbr_nz hbt
    have hsum := htang t htI
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum
    have hdu : deriv u t = rhs t (u t) := by
      have hupd : Function.update (γ t) i₀ (u t) = γ t := Function.update_eq_self i₀ (γ t)
      simp only [rhs, hupd]
      have h1' : a (γ t) i₀ * deriv u t =
          -(∑ j ∈ Finset.univ.erase i₀, a (γ t) j * deriv (fun s ↦ γ s j) t) := by
        linarith
      have h2' : ∑ j ∈ Finset.univ.erase i₀,
          (-(a (γ t) j) / a (γ t) i₀) * deriv (fun s ↦ γ s j) t =
          (-(∑ j ∈ Finset.univ.erase i₀, a (γ t) j * deriv (fun s ↦ γ s j) t)) / a (γ t) i₀ := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [h2', ← h1']
      field_simp [han]
    exact ⟨hdu ▸ hu_diff, hu_mem⟩
  have hv_sol : ∀ᶠ t in 𝓝 tStar, HasDerivAt v (rhs t (v t)) t ∧
      v t ∈ Metric.ball (p i₀) (r₀ / 2) := by
    have hφp : φ p = p i₀ := by simp [φ, hproj0_p, hG_hp]
    have h1 : ∀ᶠ t in 𝓝 tStar, t ∈ Ioo t₀ t₁ := Ioo_mem_nhds htStar.1 htStar.2
    have h2 : ∀ᶠ t in 𝓝 tStar, dist (γ t) p < r₀ / 2 :=
      hγ_cont_at (Metric.ball_mem_nhds p (by linarith))
    have h3 : ∀ᶠ t in 𝓝 tStar, xtilde (γ t) ∈ L ∩ V :=
      hγ_cont_at.eventually hxtilde_LV
    have h4 : ∀ᶠ t in 𝓝 tStar, v t ∈ Metric.ball (p i₀) (r₀ / 2) :=
      (hφ_cd.continuousAt.comp hγ_cont_at) (by
        rw [Function.comp_apply, hφp]
        exact Metric.ball_mem_nhds _ (by linarith))
    have h5 : ∀ᶠ t in 𝓝 tStar, ContDiffAt ℝ 1 φ (γ t) :=
      hγ_cont_at.eventually (hφ_cd.eventually (by simp))
    have h6 : ∀ᶠ t in 𝓝 tStar, ∀ᶠ s in 𝓝 t, F (xtilde (γ s)) = 0 := by
      have hF0 : ∀ᶠ s in 𝓝 tStar, F (xtilde (γ s)) = 0 := by
        filter_upwards [h3] with s hs
        exact ((Set.ext_iff.mp hLV _).mp hs).2
      exact hF0.eventually_nhds
    filter_upwards [h1, h2, h3, h4, h5, h6] with t htI htγ hxtLV hv_mem hφ_t hF0_nhds
    have hγ_diff : DifferentiableAt ℝ γ t :=
      (hγ.contDiffAt (Ioo_mem_nhds htI.1 htI.2)).differentiableAt one_ne_zero
    have hv_diff : HasDerivAt v (deriv v t) t :=
      ((hφ_t.differentiableAt one_ne_zero).comp t hγ_diff).hasDerivAt
    obtain ⟨lam_t, hlam_t, hF_xt⟩ := hF_deriv (xtilde (γ t)) hxtLV
    have hxt_deriv : HasDerivAt (fun s ↦ xtilde (γ s))
        (Function.update (fun j ↦ deriv (fun s ↦ γ s j) t) i₀ (deriv v t)) t := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hj : j = i₀
      · subst hj; simpa [xtilde, v] using hv_diff
      · simp only [xtilde, Function.update_of_ne hj]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).differentiableAt.comp
          t hγ_diff).hasDerivAt
    have hcomp_deriv := hF_xt.comp_hasDerivAt t hxt_deriv
    have hzero : deriv (fun s ↦ F (xtilde (γ s))) t = 0 := by
      have hEq0 : (fun s ↦ F (xtilde (γ s))) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := hF0_nhds
      rw [hEq0.deriv_eq, deriv_const]
    have hsum0 : lam_t * ∑ j : Fin n, a (xtilde (γ t)) j *
        Function.update (fun k ↦ deriv (fun s ↦ γ s k) t) i₀ (deriv v t) j = 0 := by
      have hd := hcomp_deriv.deriv
      change deriv (fun s ↦ F (xtilde (γ s))) t = _ at hd
      rw [hzero] at hd
      simpa [Finset.mul_sum, mul_assoc] using hd.symm
    have hsum0' : ∑ j : Fin n, a (xtilde (γ t)) j *
        Function.update (fun k ↦ deriv (fun s ↦ γ s k) t) i₀ (deriv v t) j = 0 :=
      (mul_eq_zero.mp hsum0).resolve_left hlam_t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum0'
    simp only [Function.update_self] at hsum0'
    have herase : ∑ j ∈ Finset.univ.erase i₀, a (xtilde (γ t)) j *
        Function.update (fun k ↦ deriv (fun s ↦ γ s k) t) i₀ (deriv v t) j =
        ∑ j ∈ Finset.univ.erase i₀, a (xtilde (γ t)) j * deriv (fun s ↦ γ s j) t :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [herase] at hsum0'
    have hxt_ball : xtilde (γ t) ∈ Metric.ball p r_nz :=
      Metric.ball_subset_ball hr₀_le_nz (hupd_ball htγ (Metric.mem_ball.mp hv_mem))
    have han : a (xtilde (γ t)) i₀ ≠ 0 := hbr_nz hxt_ball
    have hdv : deriv v t = rhs t (v t) := by
      have h1' : a (xtilde (γ t)) i₀ * deriv v t =
          -(∑ j ∈ Finset.univ.erase i₀, a (xtilde (γ t)) j * deriv (fun s ↦ γ s j) t) := by
        linarith
      have h2' : rhs t (v t) =
          (-(∑ j ∈ Finset.univ.erase i₀, a (xtilde (γ t)) j * deriv (fun s ↦ γ s j) t)) /
            a (xtilde (γ t)) i₀ := by
        simp only [rhs, xtilde, v]
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [h2', ← h1']
      field_simp [han]
    exact ⟨hdv ▸ hv_diff, hv_mem⟩
  have huv_eq : u tStar = v tStar := by
    simp [u, v, φ, p, hproj0_p, hG_hp]
  have huv_ev : u =ᶠ[𝓝 tStar] v :=
    ODE_solution_unique_of_eventually hlip_rhs hu_sol hv_sol huv_eq
  filter_upwards [huv_ev, hγ_cont_at.eventually hxtilde_LV] with t htuv hxtLV
  have hγeq : γ t = xtilde (γ t) := by
    ext j
    by_cases hj : j = i₀
    · subst hj; simpa [xtilde, u, v] using htuv
    · simp [xtilde, Function.update_of_ne hj]
  rw [hγeq]
  exact hxtLV.1

/-- If a `C¹` curve `γ` on an open interval `Ioo t₀ t₁` lies in `U`, is tangent to a nowhere-
vanishing `C¹` 1-form `a` on `U`, and meets a Rolle leaf `L` of `a` at some `tStar ∈ Ioo t₀ t₁`,
then `γ t ∈ L` for all `t ∈ Ioo t₀ t₁`. -/
theorem IsRolleLeaf.mem_of_tangent_curve {n : ℕ} {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} {L : Set (Fin n → ℝ)}
    (hL : IsRolleLeaf U a L) (hU : IsOpen U) (ha : ContDiffOn ℝ 1 a U)
    (ha_nz : ∀ x ∈ U, a x ≠ 0) {γ : ℝ → Fin n → ℝ} {t₀ t₁ tStar : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ioo t₀ t₁)) (hγU : ∀ t ∈ Ioo t₀ t₁, γ t ∈ U)
    (htang : ∀ t ∈ Ioo t₀ t₁, ∑ i : Fin n, a (γ t) i * deriv (fun s ↦ γ s i) t = 0)
    (htStar : tStar ∈ Ioo t₀ t₁) (hmem : γ tStar ∈ L) :
    ∀ t ∈ Ioo t₀ t₁, γ t ∈ L := by
  let S : Set (Ioo t₀ t₁) := {t | γ t.val ∈ L}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hev := isOpen_in_Ioo_of_tangent hL hU ha ha_nz hγ hγU htang t.property ht
    exact continuous_subtypeVal.continuousAt.eventually hev
  have hS_closed : IsClosed S := by
    let γU : Ioo t₀ t₁ → U := fun t ↦ ⟨γ t.val, hγU t.val t.property⟩
    have hγU_cont : Continuous γU :=
      (hγ.continuousOn.comp_continuous continuous_subtypeVal fun t ↦ t.property).subtype_mk _
    exact hL.2.2.1.preimage hγU_cont
  have hS_univ : S = univ :=
    eq_univ_of_isClopen_of_isPreconnected isPreconnected_Ioo hS_closed hS_open
      ⟨⟨tStar, htStar⟩, hmem⟩
  intro t ht
  have : (⟨t, ht⟩ : Ioo t₀ t₁) ∈ S := hS_univ ▸ trivial
  exact this

/-! ### Pullback 1-forms and chain rules -/

/-- Pullback of a 1-form `a` on `Fin n → ℝ` along `Ψ : (Fin m → ℝ) → Fin n → ℝ`.
-/
noncomputable def pullbackForm {m n : ℕ} (Ψ : (Fin m → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ l : Fin n, a (Ψ u) l * fderiv ℝ Ψ u (Pi.single i 1) l

@[simp]
theorem pullbackForm_apply {m n : ℕ} (Ψ : (Fin m → ℝ) → Fin n → ℝ) (a : (Fin n → ℝ) → (Fin n → ℝ))
    (u : Fin m → ℝ) (i : Fin m) :
    pullbackForm Ψ a u i = ∑ l : Fin n, a (Ψ u) l * fderiv ℝ Ψ u (Pi.single i 1) l := rfl

theorem formCLM_pullbackForm_apply {m n : ℕ} {Ψ : (Fin m → ℝ) → Fin n → ℝ}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} {u : Fin m → ℝ} (v : Fin m → ℝ) :
    formCLM (pullbackForm Ψ a u) v = ∑ l : Fin n, a (Ψ u) l * fderiv ℝ Ψ u v l := by
  have hv : v = ∑ i : Fin m, v i • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  calc formCLM (pullbackForm Ψ a u) v
    _ = ∑ i : Fin m, (∑ l : Fin n, a (Ψ u) l * fderiv ℝ Ψ u (Pi.single i 1) l) * v i := by
        simp [formCLM_apply, pullbackForm]
    _ = ∑ l : Fin n, a (Ψ u) l * ∑ i : Fin m, v i * fderiv ℝ Ψ u (Pi.single i 1) l := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ l : Fin n, a (Ψ u) l * fderiv ℝ Ψ u v l := by
        apply Finset.sum_congr rfl
        intro l _
        congr 1
        conv_rhs => rw [hv]
        simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]

theorem contDiffOn_pullbackForm {m n : ℕ} {V : Set (Fin m → ℝ)} {U : Set (Fin n → ℝ)}
    {Ψ : (Fin m → ℝ) → Fin n → ℝ} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (hV : IsOpen V) (hΨ : ContDiffOn ℝ 2 Ψ V) (_hU : IsOpen U) (ha : ContDiffOn ℝ 1 a U)
    (hmaps : MapsTo Ψ V U) :
    ContDiffOn ℝ 1 (pullbackForm Ψ a) V := by
  rw [contDiffOn_pi]
  intro i
  refine ContDiffOn.sum fun l _ ↦ ?_
  have h1 : ContDiffOn ℝ 1 (fun u ↦ a (Ψ u) l) V := by
    have hcomp := (ha.comp (hΨ.of_le (by norm_num)) hmaps)
    exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) l).comp_contDiffOn hcomp
  have h2 : ContDiffOn ℝ 1 (fun u ↦ fderiv ℝ Ψ u (Pi.single i 1) l) V := by
    have hfd : ContDiffOn ℝ 1 (fun u ↦ fderiv ℝ Ψ u) V := by
      have hfdW : ContDiffOn ℝ 1 (fun u ↦ fderivWithin ℝ Ψ V u) V :=
        hΨ.fderivWithin (hV.uniqueDiffOn) (by norm_num)
      exact hfdW.congr fun u hu ↦ (fderivWithin_of_isOpen hV hu).symm
    have hev : ContDiffOn ℝ 1 (fun u ↦ fderiv ℝ Ψ u (Pi.single i 1)) V :=
      hfd.clm_apply contDiffOn_const
    exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) l).comp_contDiffOn hev
  exact h1.mul h2

theorem hasFDerivAt_comp_of_isRolleLeaf {m n : ℕ} {Ψ : (Fin m → ℝ) → Fin n → ℝ}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ} {u : Fin m → ℝ} {lam : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ u)
    (hF : HasFDerivAt F (lam • ∑ l : Fin n, a (Ψ u) l • ContinuousLinearMap.proj (R := ℝ) l)
      (Ψ u)) :
    HasFDerivAt (fun x ↦ F (Ψ x)) (lam • formCLM (pullbackForm Ψ a u)) u := by
  have hcomp : HasFDerivAt (fun x ↦ F (Ψ x))
      ((lam • ∑ l : Fin n, a (Ψ u) l • ContinuousLinearMap.proj (R := ℝ) l).comp
        (fderiv ℝ Ψ u)) u := hF.comp u hΨ.hasFDerivAt
  have heq : (lam • ∑ l : Fin n, a (Ψ u) l • ContinuousLinearMap.proj (R := ℝ) l).comp
      (fderiv ℝ Ψ u) = lam • formCLM (pullbackForm Ψ a u) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [formCLM_pullbackForm_apply]
  exact heq ▸ hcomp

theorem sum_pullbackForm_mul_deriv {m n : ℕ} {Ψ : (Fin m → ℝ) → Fin n → ℝ}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} {γ : ℝ → Fin m → ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hΨ : DifferentiableAt ℝ Ψ (γ t)) :
    ∑ i : Fin m, pullbackForm Ψ a (γ t) i * deriv (fun s ↦ γ s i) t =
      ∑ l : Fin n, a (Ψ (γ t)) l * deriv (fun s ↦ Ψ (γ s) l) t := by
  have h1 : deriv γ t = fun i ↦ deriv (fun s ↦ γ s i) t := by
    have hhd : HasDerivAt γ (fun i ↦ deriv (fun s ↦ γ s i) t) t := by
      rw [hasDerivAt_pi]
      intro i
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).differentiableAt.comp
        t hγ).hasDerivAt
    exact hhd.deriv
  have h2 : fderiv ℝ Ψ (γ t) (deriv γ t) = fun l ↦ deriv (fun s ↦ Ψ (γ s) l) t := by
    have hhd : HasDerivAt (fun s ↦ Ψ (γ s)) (fderiv ℝ Ψ (γ t) (deriv γ t)) t :=
      hΨ.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
    ext l
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      l).hasFDerivAt.comp_hasDerivAt t hhd).deriv.symm
  calc ∑ i : Fin m, pullbackForm Ψ a (γ t) i * deriv (fun s ↦ γ s i) t
    _ = formCLM (pullbackForm Ψ a (γ t)) (deriv γ t) := by rw [formCLM_apply, h1]
    _ = ∑ l : Fin n, a (Ψ (γ t)) l * fderiv ℝ Ψ (γ t) (deriv γ t) l :=
        formCLM_pullbackForm_apply _
    _ = ∑ l : Fin n, a (Ψ (γ t)) l * deriv (fun s ↦ Ψ (γ s) l) t := by rw [h2]

end Real
