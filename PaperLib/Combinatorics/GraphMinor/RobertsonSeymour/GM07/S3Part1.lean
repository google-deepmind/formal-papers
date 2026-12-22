/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Open
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11f
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CutParallel

/-!
# Graph Minors VII, Section 3: Matchings and Forests

This file formalizes Section 3 (pages 218–221) of N. Robertson and P. D. Seymour,
*Graph Minors. VII. Disjoint paths on a surface*, J. Combin. Theory Ser. B 45 (1988) 212–254:
- `(3.1)` (`theorem_3_1`): For any fixed surface `Σ` there are only finitely many similarity
  classes of proper `I`-arcs.
- `(3.2)` (`theorem_3_2_claim_1`, `theorem_3_2`): For any fixed surface `Σ` and `s, t ∈ bd(Σ)`,
  there are only finitely many parallel classes of `I`-arcs with ends `s, t`.
- `(3.3)` (`theorem_3_3`): For any surface `Σ` and finite `X ⊆ bd(Σ)`, there are only finitely many
  congruence classes of `X`-matchings.
- `(3.4)` (`theorem_3_4`): For any surface `Σ` and finite `Y ⊆ bd(Σ)`, there are only finitely many
  homoplasty classes of `Y`-forests.
- `(3.5)` (`theorem_3_5`): For every matching `G` in `Σ` and every homoplasty class `ℬ` there
  exists `H ∈ ℬ` with `U(G) ∩ U(H)` finite.
- `(3.6)` (`theorem_3_6`): Existence of the bound `w(Σ, k, n)` (`wSurface S k n`).
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM07

open Set Function Topology PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11

universe u v w

variable {S : Type u} [TopologicalSpace S]

/-! ## 1. Equivalence properties of similarity and parallelism, and Theorem (3.1) -/

theorem AreSimilarIArcs.refl (F : Set S) : AreSimilarIArcs F F :=
  ⟨Homeomorph.refl S, image_id F⟩

theorem AreSimilarIArcs.symm {F F' : Set S} (h : AreSimilarIArcs F F') :
    AreSimilarIArcs F' F := by
  rcases h with ⟨α, rfl⟩
  exact ⟨α.symm, α.symm_image_image F⟩

theorem AreSimilarIArcs.trans {F₁ F₂ F₃ : Set S}
    (h₁₂ : AreSimilarIArcs F₁ F₂) (h₂₃ : AreSimilarIArcs F₂ F₃) :
    AreSimilarIArcs F₁ F₃ := by
  rcases h₁₂ with ⟨α, rfl⟩
  rcases h₂₃ with ⟨β, rfl⟩
  refine ⟨α.trans β, ?_⟩
  ext y
  simp [Homeomorph.trans_apply]

theorem AreParallelIArcs.refl (F : Set S) : AreParallelIArcs F F :=
  ⟨Homeomorph.refl S, image_id F, fun _ _ => rfl⟩

theorem AreParallelIArcs.symm {F F' : Set S} (h : AreParallelIArcs F F') :
    AreParallelIArcs F' F := by
  rcases h with ⟨α, rfl, hbd⟩
  refine ⟨α.symm, α.symm_image_image F, fun x hx => ?_⟩
  exact (α.symm_apply_eq).mpr (hbd x hx).symm

theorem AreParallelIArcs.trans {F₁ F₂ F₃ : Set S}
    (h₁₂ : AreParallelIArcs F₁ F₂) (h₂₃ : AreParallelIArcs F₂ F₃) :
    AreParallelIArcs F₁ F₃ := by
  rcases h₁₂ with ⟨α, rfl, hα⟩
  rcases h₂₃ with ⟨β, rfl, hβ⟩
  refine ⟨α.trans β, ?_, fun x hx => ?_⟩
  · ext y
    simp [Homeomorph.trans_apply]
  · simp [Homeomorph.trans_apply, hα x hx, hβ x hx]

theorem AreParallelIArcs.areSimilarIArcs {F F' : Set S} (h : AreParallelIArcs F F') :
    AreSimilarIArcs F F' := by
  rcases h with ⟨α, hF, -⟩
  exact ⟨α, hF⟩

/-- Graph Minors VII, (3.1) (page 218):
"(3.1) *For any fixed $\Sigma$ there are only finitely many similarity classes.*" -/
theorem theorem_3_1_proof (hS : IsSurface S) :
    ∃ 𝓕 : Set (Set S), 𝓕.Finite ∧ ∀ F : Set S, IsProperIArc F →
      ∃ F₀ ∈ 𝓕, AreSimilarIArcs F₀ F :=
  similarArcsFinite S hS

/-! ## 2. Circle orientation, cuff signatures, and Theorem (3.2) -/

/-- Graph Minors VII, (3.2), Claim (1) (page 219), with the hypothesis of `ParallelArcsStatement`
that `α` fixes `s` and `t` (see the correction to the proof of (3.2) in `corrections/GM07.md`):
"(1) *Let $F, F' \in \mathcal{F}$. If there is a homeomorphism $\alpha \colon \Sigma \to \Sigma$
with $\alpha(F) = F'$ and with null signature, then $F$ is parallel to $F'$.*" -/
theorem theorem_3_2_claim_1 {F F' : Set S} {s t : S} (α : S ≃ₜ S) (hS : IsSurface S)
    (hne : s ≠ t) (hb : F ∩ bd S = {s, t}) (hb' : F' ∩ bd S = {s, t})
    (hl : IsLineWithEnds F s t) (hl' : IsLineWithEnds F' s t)
    (hαF : α '' F = F') (hs : α s = s) (ht : α t = t) (hα : HasNullSignature α) :
    AreParallelIArcs F F' :=
  parallelArcs S F F' s t α hS hne hb hb' hl hl' hαF hs ht hα

/-- Orientation-preserving circle homeomorphisms are closed under composition. -/
theorem PreservesCircleOrientation.trans {h₁ h₂ : Circle ≃ₜ Circle}
    (H₁ : PreservesCircleOrientation h₁) (H₂ : PreservesCircleOrientation h₂) :
    PreservesCircleOrientation (h₁.trans h₂) := by
  rcases H₁ with ⟨l₁, hc₁, hm₁, hl₁⟩
  rcases H₂ with ⟨l₂, hc₂, hm₂, hl₂⟩
  refine ⟨l₂ ∘ l₁, hc₂.comp hc₁, hm₂.comp hm₁, fun t => ?_⟩
  simp [Homeomorph.trans_apply, hl₁ t, hl₂ (l₁ t)]

/-- Orientation-preserving circle homeomorphisms are closed under inversion. -/
theorem PreservesCircleOrientation.symm {h : Circle ≃ₜ Circle}
    (H : PreservesCircleOrientation h) :
    PreservesCircleOrientation h.symm := by
  rcases H with ⟨l, hc, hm, hl⟩
  have hpi := Real.pi_pos
  have hper : ∃ k : ℤ, 1 ≤ k ∧ ∀ t : ℝ, l (t + 2 * Real.pi) = l t + k * (2 * Real.pi) := by
    have h0 : Circle.exp (l (0 + 2 * Real.pi)) = Circle.exp (l 0) := by
      rw [← hl, ← hl, zero_add, Circle.exp_two_pi, Circle.exp_zero]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h0
    have hk_pos : (0 : ℝ) < k * (2 * Real.pi) := by
      have : l 0 < l (0 + 2 * Real.pi) := hm (by positivity)
      linarith
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < k := pos_of_mul_pos_left hk_pos (by positivity)
      exact_mod_cast this
    refine ⟨k, hk1, fun t => ?_⟩
    set g : ℝ → ℝ := fun x => (l (x + 2 * Real.pi) - l x) / (2 * Real.pi)
    have hg_cont : Continuous g :=
      ((hc.comp (continuous_id.add continuous_const)).sub hc).div_const _
    have hg_int : ∀ x : ℝ, ∃ m : ℤ, g x = m := by
      intro x
      have hx_eq : Circle.exp (l (x + 2 * Real.pi)) = Circle.exp (l x) := by
        rw [← hl, ← hl, Circle.periodic_exp]
      obtain ⟨m, hm_eq⟩ := Circle.exp_eq_exp.mp hx_eq
      refine ⟨m, ?_⟩
      change (l (x + 2 * Real.pi) - l x) / (2 * Real.pi) = m
      have : l (x + 2 * Real.pi) - l x = m * (2 * Real.pi) := by linarith
      rw [this, mul_div_cancel_right₀ _ (by positivity)]
    obtain ⟨m_t, hmt⟩ := hg_int t
    have hk0 : g 0 = k := by
      change (l (0 + 2 * Real.pi) - l 0) / (2 * Real.pi) = k
      have : l (0 + 2 * Real.pi) - l 0 = k * (2 * Real.pi) := by linarith
      rw [this, mul_div_cancel_right₀ _ (by positivity)]
    have hmt_eq : (m_t : ℝ) = (k : ℝ) := by
      by_contra hne
      have hmid_mem : ((m_t : ℝ) + (k : ℝ)) / 2 < (k : ℝ) ∧ (m_t : ℝ) < ((m_t : ℝ) + (k : ℝ)) / 2 ∨
          (k : ℝ) < ((m_t : ℝ) + (k : ℝ)) / 2 ∧ ((m_t : ℝ) + (k : ℝ)) / 2 < (m_t : ℝ) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; constructor <;> linarith
        · right; constructor <;> linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : m_t < k := by exact_mod_cast hlt
        have hval : (m_t : ℝ) + 1 / 2 ∈ uIcc (g 0) (g t) := by
          rw [hk0, hmt, uIcc_of_ge hlt.le]
          have : (m_t : ℝ) + 1 ≤ k := by exact_mod_cast hlt'
          constructor <;> linarith
        obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hg_cont.continuousOn hval
        obtain ⟨m_x, hmx⟩ := hg_int x
        have : (m_x : ℝ) = (m_t : ℝ) + 1 / 2 := hmx.symm.trans hx
        have h2 : (2 * m_x : ℤ) = (2 * m_t + 1 : ℤ) := by
          exact_mod_cast (show (2 * (m_x : ℝ)) = 2 * (m_t : ℝ) + 1 by linarith)
        omega
      · have hgt' : k < m_t := by exact_mod_cast hgt
        have hval : (k : ℝ) + 1 / 2 ∈ uIcc (g 0) (g t) := by
          rw [hk0, hmt, uIcc_of_le hgt.le]
          have : (k : ℝ) + 1 ≤ m_t := by exact_mod_cast hgt'
          constructor <;> linarith
        obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hg_cont.continuousOn hval
        obtain ⟨m_x, hmx⟩ := hg_int x
        have : (m_x : ℝ) = (k : ℝ) + 1 / 2 := hmx.symm.trans hx
        have h2 : (2 * m_x : ℤ) = (2 * k + 1 : ℤ) := by
          exact_mod_cast (show (2 * (m_x : ℝ)) = 2 * (k : ℝ) + 1 by linarith)
        omega
    have hdiv : (l (t + 2 * Real.pi) - l t) / (2 * Real.pi) = k := hmt.trans hmt_eq
    have := (div_eq_iff (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).mp hdiv
    linarith
  obtain ⟨k, hk1, hper⟩ := hper
  have hn : ∀ n : ℤ, l (n * (2 * Real.pi)) = l 0 + n * (k * (2 * Real.pi)) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      push_cast at ih ⊢
      have : ((m : ℝ) + 1) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) + 2 * Real.pi := by ring
      rw [this, hper, ih]
      ring
    | pred m ih =>
      push_cast at ih ⊢
      have : (-(m : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = -(m : ℝ) * (2 * Real.pi) := by ring
      have hp := hper ((-(m : ℝ) - 1) * (2 * Real.pi))
      rw [this, ih] at hp
      linarith
  have hsurj : Surjective l := by
    intro y
    have hpos : (0 : ℝ) < k * (2 * Real.pi) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    set n : ℤ := ⌊(y - l 0) / (k * (2 * Real.pi))⌋
    have hn_le : l (n * (2 * Real.pi)) ≤ y := by
      rw [hn n]
      have := Int.floor_le ((y - l 0) / (k * (2 * Real.pi)))
      have hmul := (le_div_iff₀ hpos).mp this
      linarith
    have hy_le : y ≤ l ((n + 1 : ℤ) * (2 * Real.pi)) := by
      rw [hn (n + 1)]
      have := (Int.lt_floor_add_one ((y - l 0) / (k * (2 * Real.pi)))).le
      have hmul := (div_le_iff₀ hpos).mp this
      push_cast
      linarith
    have hle_x : (n : ℝ) * (2 * Real.pi) ≤ ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      nlinarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle_x hc.continuousOn ⟨hn_le, hy_le⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := hm.orderIsoOfSurjective l hsurj
  have he : ∀ x, e x = l x := fun _ => rfl
  refine ⟨e.symm, e.symm.continuous, e.symm.strictMono, fun t => ?_⟩
  apply h.injective
  rw [h.apply_symm_apply, hl (e.symm t), ← he, e.apply_symm_apply]

/-- Conjugating an orientation-preserving circle homeomorphism by `Homeomorph.inv Circle` preserves
orientation. -/
theorem PreservesCircleOrientation.conj_inv {h : Circle ≃ₜ Circle}
    (H : PreservesCircleOrientation h) :
    PreservesCircleOrientation ((Homeomorph.inv Circle).trans (h.trans (Homeomorph.inv Circle))) :=
        by
  rcases H with ⟨l, hc, hm, hl⟩
  refine ⟨fun t => -l (-t), (hc.comp continuous_neg).neg,
    fun x y hxy => neg_lt_neg (hm (neg_lt_neg hxy)), fun t => ?_⟩
  simp only [Homeomorph.trans_apply]
  change (h ((Circle.exp t)⁻¹))⁻¹ = Circle.exp (-l (-t))
  rw [← Circle.exp_neg, hl (-t), ← Circle.exp_neg]

/-- Every homeomorphism of `Circle` either preserves orientation or preserves orientation after
composing with `Homeomorph.inv Circle`. -/
theorem preservesCircleOrientation_or_trans_inv (h : Circle ≃ₜ Circle) :
    PreservesCircleOrientation h ∨
      PreservesCircleOrientation (h.trans (Homeomorph.inv Circle)) := by
  have hpi := Real.pi_pos
  let φ : Circle ≃ₜ (univ : Set Circle) := (Homeomorph.Set.univ Circle).symm
  have hη : ContinuousOn (fun u : ℝ => (h (ee u) : Circle)) (Icc 0 1) :=
    (h.continuous.comp continuous_ee).continuousOn
  obtain ⟨m, hmc, hm_eq⟩ := exists_lift φ hη (fun _ _ => trivial)
  have hm_val : ∀ u ∈ Icc (0 : ℝ) 1, ee (m u) = h (ee u) := by
    intro u hu
    exact hm_eq u hu
  have hinj_ee : InjOn (fun u => ee (m u)) (Ico 0 1) := by
    intro x hx y hy hxy
    change ee (m x) = ee (m y) at hxy
    rw [hm_val x (Ico_subset_Icc_self hx), hm_val y (Ico_subset_Icc_self hy)] at hxy
    have he := h.injective hxy
    obtain ⟨k, hk⟩ := ee_eq_iff.mp he
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < k := by linarith [hx.1, hy.2]
      have h2 : (k : ℝ) < 1 := by linarith [hx.2, hy.1]
      have h3 : -1 < k := by exact_mod_cast h1
      have h4 : k < 1 := by exact_mod_cast h2
      omega
    rw [hk, hk0]
    simp
  have h01 : ee (m 1) = ee (m 0) := by
    rw [hm_val 1 (by simp), hm_val 0 (by simp)]
    have he10 : ee 1 = ee 0 := by simpa using ee_add_one 0
    rw [he10]
  obtain ⟨k, hk⟩ := ee_eq_iff.mp h01
  rcases lift_mono_loop hmc hinj_ee with hmono | hanti
  · left
    have hk_pos : (0 : ℝ) < k := by
      have := hmono (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one
      linarith
    have hk1 : 1 ≤ k := by exact_mod_cast hk_pos
    have hk_eq : k = 1 := by
      by_contra hne
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      obtain ⟨x, hx, hx_eq⟩ := intermediate_value_Ioo zero_le_one hmc
        (show m 0 + 1 ∈ Ioo (m 0) (m 1) by rw [hk]; constructor <;> linarith)
      have he : ee (m x) = ee (m 0) := by
        rw [hx_eq]
        exact ee_add_one (m 0)
      have hx0 := hinj_ee ⟨hx.1.le, hx.2⟩ ⟨le_rfl, zero_lt_one⟩ he
      linarith [hx.1]
    have hm1 : m 1 = m 0 + 1 := by rw [hk, hk_eq]; push_cast; rfl
    obtain ⟨h', hh'o, hh'⟩ := exists_circle_homeo hmc hmono hm1
    have h_eq : h' = h := by
      apply Homeomorph.ext
      intro z
      obtain ⟨u, hu, rfl⟩ := exists_param z
      rw [hh' u (Ico_subset_Icc_self hu), hm_val u (Ico_subset_Icc_self hu)]
    rwa [← h_eq]
  · right
    have hmc' : ContinuousOn (fun u => -m u) (Icc 0 1) := hmc.neg
    have hmono' : StrictMonoOn (fun u => -m u) (Icc 0 1) :=
      fun x hx y hy hxy => neg_lt_neg (hanti hx hy hxy)
    have hk_neg : (k : ℝ) < 0 := by
      have := hanti (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one
      linarith
    have hk1 : k ≤ -1 := by
      have : k < 0 := by exact_mod_cast hk_neg
      omega
    have hk_eq : k = -1 := by
      by_contra hne
      have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      obtain ⟨x, hx, hx_eq⟩ := intermediate_value_Ioo zero_le_one hmc'
        (show -m 0 + 1 ∈ Ioo (-m 0) (-m 1) by rw [hk]; constructor <;> linarith)
      have hmx : m x = m 0 + (-1 : ℤ) := by push_cast; linarith
      have he : ee (m x) = ee (m 0) := by
        rw [hmx]
        exact ee_add_int (m 0) (-1)
      have hx0 := hinj_ee ⟨hx.1.le, hx.2⟩ ⟨le_rfl, zero_lt_one⟩ he
      linarith [hx.1]
    have hm1 : -m 1 = -m 0 + 1 := by rw [hk, hk_eq]; push_cast; ring
    obtain ⟨h', hh'o, hh'⟩ := exists_circle_homeo hmc' hmono' hm1
    have h_eq : h' = h.trans (Homeomorph.inv Circle) := by
      apply Homeomorph.ext
      intro z
      obtain ⟨u, hu, rfl⟩ := exists_param z
      have hu' := Ico_subset_Icc_self hu
      rw [hh' u hu']
      change ee (-m u) = (h (ee u))⁻¹
      rw [← hm_val u hu']
      unfold ee
      rw [← Circle.exp_neg]
      ring_nf
    rwa [← h_eq]

/-- Conjugating an orientation-preserving circle homeomorphism by ANY circle homeomorphism `ψ`
preserves orientation. -/
theorem PreservesCircleOrientation.conj {h : Circle ≃ₜ Circle}
    (H : PreservesCircleOrientation h) (ψ : Circle ≃ₜ Circle) :
    PreservesCircleOrientation (ψ.symm.trans (h.trans ψ)) := by
  rcases preservesCircleOrientation_or_trans_inv ψ.symm with hψ | hψ
  · exact PreservesCircleOrientation.trans hψ
      (PreservesCircleOrientation.trans H (PreservesCircleOrientation.symm hψ))
  · have h_inv_symm : (Homeomorph.inv Circle).symm = Homeomorph.inv Circle := rfl
    have h_eq : ψ.symm.trans (h.trans ψ) =
        (ψ.symm.trans (Homeomorph.inv Circle)).trans
          (((Homeomorph.inv Circle).trans (h.trans (Homeomorph.inv Circle))).trans
            (ψ.symm.trans (Homeomorph.inv Circle)).symm) := by
      apply Homeomorph.ext
      intro z
      simp only [Homeomorph.trans_apply, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
        h_inv_symm]
      change ψ (h (ψ.symm z)) = ψ ((h ((ψ.symm z)⁻¹)⁻¹)⁻¹)⁻¹
      rw [inv_inv, inv_inv]
    rw [h_eq]
    exact PreservesCircleOrientation.trans hψ
      (PreservesCircleOrientation.trans (PreservesCircleOrientation.conj_inv H)
        (PreservesCircleOrientation.symm hψ))

/-- If two circle homeomorphisms `h₁, h₂` have the same orientation parity, then `h₁.trans h₂.symm`
preserves orientation. -/
theorem preservesCircleOrientation_trans_symm_of_iff {h₁ h₂ : Circle ≃ₜ Circle}
    (hiff : PreservesCircleOrientation h₁ ↔ PreservesCircleOrientation h₂) :
    PreservesCircleOrientation (h₁.trans h₂.symm) := by
  by_cases h1 : PreservesCircleOrientation h₁
  · exact PreservesCircleOrientation.trans h1 (PreservesCircleOrientation.symm (hiff.mp h1))
  · have h2 : ¬ PreservesCircleOrientation h₂ := fun h => h1 (hiff.mpr h)
    have h1' : PreservesCircleOrientation (h₁.trans (Homeomorph.inv Circle)) :=
      (preservesCircleOrientation_or_trans_inv h₁).resolve_left h1
    have h2' : PreservesCircleOrientation (h₂.trans (Homeomorph.inv Circle)) :=
      (preservesCircleOrientation_or_trans_inv h₂).resolve_left h2
    have hcomb := PreservesCircleOrientation.trans h1' (PreservesCircleOrientation.symm h2')
    have h_inv_symm : (Homeomorph.inv Circle).symm = Homeomorph.inv Circle := rfl
    have h_eq : (h₁.trans (Homeomorph.inv Circle)).trans
        (h₂.trans (Homeomorph.inv Circle)).symm = h₁.trans h₂.symm := by
      apply Homeomorph.ext
      intro z
      simp only [Homeomorph.trans_apply, Homeomorph.symm_trans_apply, h_inv_symm]
      change h₂.symm ((h₁ z)⁻¹)⁻¹ = h₂.symm (h₁ z)
      rw [inv_inv]
    rwa [h_eq] at hcomb

/-- A homeomorphism `α : S ≃ₜ S` maps every cuff of `S` to a cuff of `S`. -/
theorem image_cuff_mem_cuffs (α : S ≃ₜ S) {C : Set S} (hC : C ∈ cuffs S) :
    α '' C ∈ cuffs S := by
  have h1 := image_componentsIn α (bd S)
  rw [image_bd_homeomorph α] at h1
  unfold cuffs at hC ⊢
  rw [← h1]
  exact ⟨C, hC, rfl⟩

/-- If `F₀, F` are lines with ends in `bd S` and `F₀ ∩ bd S = {s, t}` and `F ∩ bd S = {s, t}`, then
any homeomorphism `α : S ≃ₜ S` with `α '' F = F₀` satisfies `(α s = s ∧ α t = t) ∨ (α s = t ∧ α t =
s)`. -/
theorem homeo_ends_cases {F₀ F : Set S} {s t : S} (hne : s ≠ t)
    (hb₀ : F₀ ∩ bd S = {s, t}) (hb : F ∩ bd S = {s, t})
    (α : S ≃ₜ S) (hα : α '' F = F₀) :
    (α s = s ∧ α t = t) ∨ (α s = t ∧ α t = s) := by
  have hst : α '' ({s, t} : Set S) = {s, t} := by
    calc
      α '' ({s, t} : Set S) = α '' (F ∩ bd S) := by rw [hb]
      _ = α '' F ∩ α '' bd S := image_inter α.injective
      _ = F₀ ∩ bd S := by rw [hα, image_bd_homeomorph α]
      _ = {s, t} := hb₀
  have hs_mem : α s ∈ ({s, t} : Set S) := hst ▸ mem_image_of_mem α (mem_insert s {t})
  have ht_mem : α t ∈ ({s, t} : Set S) := hst ▸ mem_image_of_mem α (mem_insert_of_mem s rfl)
  rcases hs_mem with hs_eq | hs_eq
  · left
    refine ⟨hs_eq, ?_⟩
    rcases ht_mem with ht_eq | ht_eq
    · exact absurd (α.injective (hs_eq.trans ht_eq.symm)) hne
    · exact mem_singleton_iff.mp ht_eq
  · right
    have hs_eq' : α s = t := mem_singleton_iff.mp hs_eq
    refine ⟨hs_eq', ?_⟩
    rcases ht_mem with ht_eq | ht_eq
    · exact ht_eq
    · have ht_eq' : α t = t := mem_singleton_iff.mp ht_eq
      exact absurd (α.injective (hs_eq'.trans ht_eq'.symm)) hne

/-- Within a single similarity class of proper `I`-arcs with ends `s, t`, there are only finitely
many parallel classes (Graph Minors VII, proof of (3.2), page 219). -/
theorem finite_parallel_classes_in_similarity_class (hS : IsSurface S) {s t : S} (hne : s ≠ t)
    (B : Set S) :
    ∃ 𝓖₀ : Set (Set S), 𝓖₀.Finite ∧
      (∀ F₀ ∈ 𝓖₀, F₀ ∩ bd S = {s, t} ∧ IsLineWithEnds F₀ s t ∧ AreSimilarIArcs B F₀) ∧
      ∀ F : Set S, F ∩ bd S = {s, t} → IsLineWithEnds F s t → AreSimilarIArcs B F →
        ∃ F₀ ∈ 𝓖₀, AreParallelIArcs F₀ F := by
  classical
  let 𝒮 : Set (Set S) :=
    {F : Set S | F ∩ bd S = {s, t} ∧ IsLineWithEnds F s t ∧ AreSimilarIArcs B F}
  by_cases h𝒮 : 𝒮.Nonempty
  · obtain ⟨F_star, hb_star, hl_star, hsim_star⟩ := h𝒮
    have hsim_to_star : ∀ F ∈ 𝒮, ∃ α : S ≃ₜ S, α '' F = F_star := by
      intro F ⟨_, _, hsimF⟩
      exact hsimF.symm.trans hsim_star
    choose! α_map hα_map using hsim_to_star
    have hcuff := cuff_statement.{u} S hS
    have : Fintype (cuffs S) := hcuff.2.1.fintype
    have hφ_ex : ∀ C : cuffs S, ∃ φ : Circle ≃ₜ C.val, True := by
      intro C
      obtain ⟨φ⟩ := hcuff.2.2 C.val C.property
      exact ⟨φ, trivial⟩
    choose φ_cuff _ using hφ_ex
    let cuffImg (α : S ≃ₜ S) (C : cuffs S) : cuffs S :=
      ⟨α '' C.val, image_cuff_mem_cuffs α C.property⟩
    let circleAct (α : S ≃ₜ S) (C : cuffs S) : Circle ≃ₜ Circle :=
      ((φ_cuff C).trans (α.image C.val)).trans (φ_cuff (cuffImg α C)).symm
    let SigType := (cuffs S → cuffs S × Bool) × Bool
    let sig (F : Set S) : SigType :=
      (fun C => (cuffImg (α_map F) C,
        decide (PreservesCircleOrientation (circleAct (α_map F) C))),
        decide (α_map F s = s))
    have hSigFin : ( sig '' 𝒮 ).Finite := toFinite (sig '' 𝒮)
    have h_rep : ∀ σ ∈ sig '' 𝒮, ∃ F₀ ∈ 𝒮, sig F₀ = σ := by
      rintro σ ⟨F₀, hF₀, rfl⟩
      exact ⟨F₀, hF₀, rfl⟩
    choose! rep hrep_mem hrep_sig using h_rep
    refine ⟨rep '' (sig '' 𝒮), hSigFin.image rep, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact hrep_mem σ hσ
    · intro F hb hl hsim
      have hF : F ∈ 𝒮 := ⟨hb, hl, hsim⟩
      have hσ : sig F ∈ sig '' 𝒮 := mem_image_of_mem sig hF
      set F₀ := rep (sig F)
      have hF₀ : F₀ ∈ 𝒮 := hrep_mem (sig F) hσ
      have hsig_eq : sig F₀ = sig F := hrep_sig (sig F) hσ
      refine ⟨F₀, mem_image_of_mem rep hσ, ?_⟩
      set α₁ := α_map F₀
      set α₂ := α_map F
      have hα₁F : α₁ '' F₀ = F_star := hα_map F₀ hF₀
      have hα₂F : α₂ '' F = F_star := hα_map F hF
      let α : S ≃ₜ S := α₁.trans α₂.symm
      have hα_img : α '' F₀ = F := by
        calc
          α '' F₀ = α₂.symm '' (α₁ '' F₀) := by ext y; simp [α, Homeomorph.trans_apply]
          _ = α₂.symm '' (α₂ '' F) := by rw [hα₁F, ← hα₂F]
          _ = F := α₂.symm_image_image F
      have h_ends_iff : α₁ s = s ↔ α₂ s = s :=
        decide_eq_decide.mp (congrArg Prod.snd hsig_eq)
      have h_ends : α s = s ∧ α t = t := by
        rcases homeo_ends_cases hne hb_star hF₀.1 α₁ hα₁F with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;>
        rcases homeo_ends_cases hne hb_star hF.1 α₂ hα₂F with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩
        · refine ⟨?_, ?_⟩
          · simp [α, Homeomorph.trans_apply, hs1, (α₂.symm_apply_eq).mpr hs2.symm]
          · simp [α, Homeomorph.trans_apply, ht1, (α₂.symm_apply_eq).mpr ht2.symm]
        · exfalso
          exact hne ((h_ends_iff.mp hs1).symm.trans hs2)
        · exfalso
          exact hne ((h_ends_iff.mpr hs2).symm.trans hs1)
        · refine ⟨?_, ?_⟩
          · simp [α, Homeomorph.trans_apply, hs1, (α₂.symm_apply_eq).mpr hs2.symm]
          · simp [α, Homeomorph.trans_apply, ht1, (α₂.symm_apply_eq).mpr ht2.symm]
      have h_null : HasNullSignature α := by
        intro C φ hC
        let C' : cuffs S := ⟨C, hC⟩
        have hC_sig := congrFun (congrArg Prod.fst hsig_eq) C'
        have hD_eq : cuffImg α₁ C' = cuffImg α₂ C' := congrArg Prod.fst hC_sig
        have horient_eq :
            decide (PreservesCircleOrientation (circleAct α₁ C')) =
              decide (PreservesCircleOrientation (circleAct α₂ C')) :=
          congrArg Prod.snd hC_sig
        have horient_iff :
            PreservesCircleOrientation (circleAct α₁ C') ↔
              PreservesCircleOrientation (circleAct α₂ C') :=
          decide_eq_decide.mp horient_eq
        have h₀_orient :
            PreservesCircleOrientation ((circleAct α₁ C').trans (circleAct α₂ C').symm) :=
          preservesCircleOrientation_trans_symm_of_iff horient_iff
        set h₀ := (circleAct α₁ C').trans (circleAct α₂ C').symm
        have hh₀_val : ∀ z : Circle, (φ_cuff C' (h₀ z)).val = α (φ_cuff C' z).val := by
          intro z
          have h1 : (φ_cuff (cuffImg α₁ C') (circleAct α₁ C' z)).val = α₁ (φ_cuff C' z).val := by
            simp [circleAct, Homeomorph.trans_apply]
          have h2 : ∀ w : Circle,
              (φ_cuff (cuffImg α₂ C') w).val = α₂ (φ_cuff C' ((circleAct α₂ C').symm w)).val := by
            intro w
            have hw := (φ_cuff (cuffImg α₂ C')).apply_symm_apply
              ((α₂.image C'.val) (φ_cuff C' ((circleAct α₂ C').symm w)))
            have hact : circleAct α₂ C' ((circleAct α₂ C').symm w) = w :=
              (circleAct α₂ C').apply_symm_apply w
            have hact' : (φ_cuff (cuffImg α₂ C') (circleAct α₂ C' ((circleAct α₂ C').symm w))).val =
                α₂ (φ_cuff C' ((circleAct α₂ C').symm w)).val := by
              simp [circleAct, Homeomorph.trans_apply]
            rw [hact] at hact'
            exact hact'
          have h_same_φ : ∀ w : Circle,
              (φ_cuff (cuffImg α₂ C') w).val = (φ_cuff (cuffImg α₁ C') w).val := by
            intro w
            rw [hD_eq]
          have h3 := h2 (circleAct α₁ C' z)
          rw [h_same_φ, h1] at h3
          change (φ_cuff C' ((circleAct α₂ C').symm (circleAct α₁ C' z))).val =
            α₂.symm (α₁ (φ_cuff C' z).val)
          exact ((α₂.symm_apply_eq).mpr h3).symm
        let ψ : Circle ≃ₜ Circle := (φ_cuff C').trans φ.symm
        let h_final : Circle ≃ₜ Circle := ψ.symm.trans (h₀.trans ψ)
        refine ⟨h_final, PreservesCircleOrientation.conj h₀_orient ψ, fun x => ?_⟩
        have hx1 : (φ_cuff C' (ψ.symm x)).val = (φ x).val := by
          simp [ψ]
        have hx2 : (φ (h_final x)).val = (φ_cuff C' (h₀ (ψ.symm x))).val := by
          simp [h_final, ψ, Homeomorph.trans_apply]
        rw [hx2, hh₀_val, hx1]
      exact theorem_3_2_claim_1 α hS hne hF₀.1 hb hF₀.2.1 hl hα_img h_ends.1 h_ends.2 h_null
  · refine ⟨∅, finite_empty, by simp, fun F hb hl hsim => ?_⟩
    exact absurd ⟨F, hb, hl, hsim⟩ h𝒮

/-- Graph Minors VII, (3.2) (page 219):
"(3.2) *For any fixed $\Sigma$ and $s, t \in bd(\Sigma)$, there are only finitely many parallel
classes of $I$-arcs with ends $s, t$.*" -/
theorem theorem_3_2_proof (hS : IsSurface S) (s t : S) :
    ∃ 𝓖 : Set (Set S), 𝓖.Finite ∧
      (∀ F₀ ∈ 𝓖, F₀ ∩ bd S = {s, t} ∧ IsLineWithEnds F₀ s t) ∧
      ∀ F : Set S, F ∩ bd S = {s, t} → IsLineWithEnds F s t →
        ∃ F₀ ∈ 𝓖, AreParallelIArcs F₀ F := by
  by_cases hne : s = t
  · subst hne
    refine ⟨∅, finite_empty, by simp, fun F _ hl => ?_⟩
    obtain ⟨f, hf0, hf1⟩ := hl
    have h01 : (0 : unitInterval) = 1 :=
      f.injective (Subtype.ext (hf0.trans hf1.symm))
    exact absurd (congrArg Subtype.val h01) zero_ne_one
  · obtain ⟨𝓕, h𝓕_fin, h𝓕⟩ := theorem_3_1_proof hS
    choose 𝓖_of h𝓖_fin h𝓖_mem h𝓖_cov using
      fun B => finite_parallel_classes_in_similarity_class hS hne B
    refine ⟨⋃ B ∈ 𝓕, 𝓖_of B, h𝓕_fin.biUnion fun B _ => h𝓖_fin B, ?_, ?_⟩
    · rintro F₀ hF₀
      obtain ⟨B, _, hF₀B⟩ := mem_iUnion₂.mp hF₀
      exact ⟨(h𝓖_mem B F₀ hF₀B).1, (h𝓖_mem B F₀ hF₀B).2.1⟩
    · intro F hb hl
      have hprop : IsProperIArc F := ⟨s, t, hne, hb, hl⟩
      obtain ⟨B, hB, hsim⟩ := h𝓕 F hprop
      obtain ⟨F₀, hF₀, hpar⟩ := h𝓖_cov B F hb hl hsim
      exact ⟨F₀, mem_iUnion₂.mpr ⟨B, hB, hF₀⟩, hpar⟩

/-! ## 3. Cutting a general surface along a proper `I`-arc and Theorem (3.3) -/

/-- The disjoint union of two surfaces is a surface. -/
theorem isSurface_sum {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (hA : IsSurface A) (hB : IsSurface B) : IsSurface (A ⊕ B) := by
  have : CompactSpace A := hA.1
  have : CompactSpace B := hB.1
  have : T2Space A := hA.2.1
  have : T2Space B := hB.2.1
  refine ⟨inferInstance, inferInstance, ?_⟩
  rintro (a | b)
  · obtain ⟨U, V, hU, hV, ha, ⟨e⟩⟩ := hA.2.2 a
    refine ⟨Sum.inl '' U, V, isOpenMap_inl U hU, hV, mem_image_of_mem Sum.inl ha,
      ⟨(IsOpenEmbedding.inl.isEmbedding.homeomorphImage U).symm.trans e⟩⟩
  · obtain ⟨U, V, hU, hV, hb, ⟨e⟩⟩ := hB.2.2 b
    refine ⟨Sum.inr '' U, V, isOpenMap_inr U hU, hV, mem_image_of_mem Sum.inr hb,
      ⟨(IsOpenEmbedding.inr.isEmbedding.homeomorphImage U).symm.trans e⟩⟩

/-- Boundary points of `A` map to boundary points of `A ⊕ B` under `Sum.inl`. -/
theorem mem_bd_inl {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} (ha : a ∈ bd A) : (Sum.inl a : A ⊕ B) ∈ bd (A ⊕ B) := by
  intro hint
  apply ha
  obtain ⟨U, hU, hmem, hsub, ⟨e⟩⟩ :=
    hint.exists_subset isOpen_range_inl (mem_range_self a)
  have hpre : Sum.inl '' (Sum.inl ⁻¹' U) = U :=
    Subset.antisymm (image_preimage_subset Sum.inl U) (by
      intro z hz
      obtain ⟨x, rfl⟩ := hsub hz
      exact ⟨x, hz, rfl⟩)
  refine ⟨Sum.inl ⁻¹' U, hU.preimage continuous_inl, hmem,
    ⟨((IsOpenEmbedding.inl.isEmbedding.homeomorphImage (Sum.inl ⁻¹' U)).trans
      (Homeomorph.setCongr hpre)).trans e⟩⟩

/-- Cutting any (not necessarily connected) surface `S` along a proper `I`-arc `F` with ends
`s, t` gives a surface `Y` and a cutting map `ψ : Y → S`. -/
theorem exists_cut_arc_surface (hS : IsSurface S) {F : Set S} {s t : S}
    (hne : s ≠ t) (hb : F ∩ bd S = {s, t}) (hl : IsLineWithEnds F s t) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (ψ : Y → S),
      IsSurface Y ∧ IsCutting ψ F := by
  have : T2Space S := hS.2.1
  have := hS.locallyConnected
  set W : Set S := connectedComponent s
  have hW : IsClopen W := isClopen_connectedComponent
  have hW_surf : IsSurface W := isSurface_sub hS hW
  have : ConnectedSpace W := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hsub : F ⊆ W := by
    obtain ⟨a, ha, rfl, -, -⟩ := hl.exists_arc
    exact (isPreconnected_range ha.1).subset_connectedComponent hl.left_mem
  have hsW : s ∈ W := mem_connectedComponent
  have htW : t ∈ W := hsub hl.right_mem
  let sW : W := ⟨s, hsW⟩
  let tW : W := ⟨t, htW⟩
  let FW : Set W := Subtype.val ⁻¹' F
  have hneW : sW ≠ tW := fun h => hne (congrArg Subtype.val h)
  have hbW : FW ∩ bd W = {sW, tW} := by
    ext y
    have hy_bd : y ∈ bd W ↔ y.val ∈ bd S := mem_bd_sub hW.2
    have hy_F := Set.ext_iff.mp hb y.val
    simp only [FW, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_preimage,
      hy_bd, Subtype.ext_iff, sW, tW]
    simpa using hy_F
  have hlW : IsLineWithEnds FW sW tW := by
    obtain ⟨u', v', e1, e2, h5⟩ :=
      hl.pull (j := (Subtype.val : W → S)) IsEmbedding.subtypeVal (by rwa [Subtype.range_coe])
    have e3 : u' = sW := Subtype.ext e1
    have e4 : v' = tW := Subtype.ext e2
    rwa [e3, e4] at h5
  obtain ⟨YW, tYW, t2YW, ψW, hYW, hψW, -, -, -⟩ := exists_cut_arc hW_surf hneW hbW hlW
  have hWc_surf : IsSurface ↥Wᶜ := isSurface_sub hS hW.compl
  let Y : Type u := YW ⊕ ↥Wᶜ
  let ψ : Y → S := Sum.elim (Subtype.val ∘ ψW) Subtype.val
  refine ⟨Y, inferInstance, ψ, isSurface_sum hYW hWc_surf, ?_⟩
  refine ⟨continuous_sum_dom.mpr ⟨continuous_subtypeVal.comp hψW.1, continuous_subtypeVal⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ W
    · obtain ⟨y, hy⟩ := hψW.2.1 ⟨x, hx⟩
      exact ⟨Sum.inl y, congrArg Subtype.val hy⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  · rintro (y₁ | y₁) hy₁ (y₂ | y₂) hy₂ heq
    · congr 1
      exact hψW.2.2.1 hy₁ hy₂ (Subtype.ext heq)
    · exfalso
      change (ψW y₁).val = y₂.val at heq
      exact y₂.property (heq ▸ (ψW y₁).property)
    · exfalso
      change y₁.val = (ψW y₂).val at heq
      exact y₁.property (heq.symm ▸ (ψW y₂).property)
    · congr 1
      exact Subtype.ext heq
  · intro x hx
    have hxW : x ∈ W := hsub hx
    have hpre_eq : ψ ⁻¹' {x} = Sum.inl '' (ψW ⁻¹' {⟨x, hxW⟩}) := by
      ext (y | z)
      · simp only [ψ, Sum.elim_inl, comp_apply, mem_preimage, mem_singleton_iff, mem_image,
          Subtype.ext_iff]
        constructor
        · intro h
          exact ⟨y, h, rfl⟩
        · rintro ⟨y', hy', h_eq⟩
          cases h_eq
          exact hy'
      · simp only [ψ, Sum.elim_inr, mem_preimage, mem_singleton_iff, mem_image, reduceCtorEq,
          and_false, exists_false, iff_false]
        intro hzx
        exact z.property (hzx ▸ hxW)
    rw [hpre_eq, ncard_image_of_injective _ Sum.inl_injective]
    exact hψW.2.2.2.1 ⟨x, hxW⟩ hx
  · rintro (y | z) hy
    · exact mem_bd_inl (hψW.2.2.2.2 hy)
    · exfalso
      exact z.property (hsub hy)

/-- A compact line `L` disjoint from `F` lifts along a cutting `ψ : Y → S` to a line `ψ ⁻¹' L`
whose ends map to the ends of `L`. -/
@[nolint unusedArguments] theorem IsLineWithEnds.preimage_cutting {Y : Type u} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [T2Space S] {ψ : Y → S} {F L : Set S} {u v : S}
    (hψ : IsCutting ψ F) (hl : IsLineWithEnds L u v) (hdisj : Disjoint L F) :
    ∃ u' v' : Y, ψ u' = u ∧ ψ v' = v ∧ ψ ⁻¹' {u} = {u'} ∧ ψ ⁻¹' {v} = {v'} ∧
      IsLineWithEnds (ψ ⁻¹' L) u' v' := by
  have hLF : ∀ x ∈ L, x ∉ F := Set.disjoint_left.mp hdisj
  have huL : u ∈ L := hl.left_mem
  have hvL : v ∈ L := hl.right_mem
  have hL_cl : IsClosed L := hl.isCompact.isClosed
  have hK_cl : IsClosed (ψ ⁻¹' L) := hL_cl.preimage hψ.1
  have : CompactSpace (ψ ⁻¹' L) := isCompact_iff_compactSpace.mp hK_cl.isCompact
  let g : (ψ ⁻¹' L) → L := fun y => ⟨ψ y.val, y.property⟩
  have hg_cont : Continuous g := (hψ.1.comp continuous_subtypeVal).subtype_mk _
  have hg_inj : Injective g := by
    intro a b hab
    apply Subtype.ext
    exact hψ.2.2.1 (hLF _ a.property) (hLF _ b.property) (congrArg Subtype.val hab)
  have hg_surj : Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hψ.2.1 x
    exact ⟨⟨y, hx⟩, rfl⟩
  let eKL : (ψ ⁻¹' L) ≃ₜ L :=
    hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)
  have heKL : ∀ y : ψ ⁻¹' L, (eKL y).val = ψ y.val := fun _ => rfl
  obtain ⟨f, hf0, hf1⟩ := hl
  let f' : unitInterval ≃ₜ (ψ ⁻¹' L) := f.trans eKL.symm
  let u' : Y := (f' 0).val
  let v' : Y := (f' 1).val
  have hu' : ψ u' = u := by
    have := heKL (f' 0)
    simp only [f', Homeomorph.trans_apply, Homeomorph.apply_symm_apply] at this
    exact this.symm.trans hf0
  have hv' : ψ v' = v := by
    have := heKL (f' 1)
    simp only [f', Homeomorph.trans_apply, Homeomorph.apply_symm_apply] at this
    exact this.symm.trans hf1
  have hpre_pt : ∀ {w : S} {w' : Y}, w ∈ L → ψ w' = w → ψ ⁻¹' {w} = {w'} := by
    intro w w' hw hww'
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hyw
      have hyF : ψ y ∉ F := by rw [hyw]; exact hLF w hw
      have hw'F : ψ w' ∉ F := by rw [hww']; exact hLF w hw
      exact hψ.2.2.1 hyF hw'F (hyw.trans hww'.symm)
    · rintro rfl
      exact hww'
  exact ⟨u', v', hu', hv', hpre_pt huL hu', hpre_pt hvL hv', ⟨f', rfl, rfl⟩⟩

/-- An *`X`-arc matching* on `S` is a finite set `𝒜` of pairwise disjoint proper `I`-arcs whose
ends lie in `X` and cover `X`. -/
def IsArcMatching (X : Set S) (𝒜 : Set (Set S)) : Prop :=
  𝒜.Finite ∧
  (∀ F ∈ 𝒜, ∃ u v : S, u ≠ v ∧ F ∩ bd S = {u, v} ∧ u ∈ X ∧ v ∈ X ∧ IsLineWithEnds F u v) ∧
  (∀ F₁ ∈ 𝒜, ∀ F₂ ∈ 𝒜, F₁ ≠ F₂ → Disjoint F₁ F₂) ∧
  X ⊆ ⋃₀ 𝒜

theorem IsLineWithEnds.symm {L : Set S} {u v : S} (h : IsLineWithEnds L u v) :
    IsLineWithEnds L v u := by
  rcases h with ⟨f, hf0, hf1⟩
  let rev : unitInterval ≃ₜ unitInterval :=
    { toFun := unitInterval.symm
      invFun := unitInterval.symm
      left_inv := unitInterval.symm_symm
      right_inv := unitInterval.symm_symm
      continuous_toFun := unitInterval.continuous_symm
      continuous_invFun := unitInterval.continuous_symm }
  refine ⟨rev.trans f, ?_, ?_⟩
  · simp [rev, hf1]
  · simp [rev, hf0]

/-- By induction on `|X|`, for any surface `S` and finite `X ⊆ bd S`, there are only finitely many
carriers `⋃₀ 𝒜` of `X`-arc matchings up to homeomorphisms of `S` fixing `bd S` pointwise. -/
theorem finite_arcMatching_classes :
    ∀ (n : ℕ) {S : Type u} [TopologicalSpace S], IsSurface S → ∀ {X : Set S},
      X ⊆ bd S → X.Finite → X.ncard = n →
      ∃ 𝓤 : Set (Set S), 𝓤.Finite ∧
        ∀ 𝒜 : Set (Set S), IsArcMatching X 𝒜 →
          ∃ U₀ ∈ 𝓤, ∃ α : S ≃ₜ S, α '' U₀ = ⋃₀ 𝒜 ∧ ∀ x ∈ bd S, α x = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S _ hS X hX hXfin hn
    have : T2Space S := hS.2.1
    have : CompactSpace S := hS.1
    by_cases hXne : X.Nonempty
    · obtain ⟨s, hsX⟩ := hXne
      have hs_bd : s ∈ bd S := hX hsX
      have hX_diff_fin : (X \ {s}).Finite := hXfin.sdiff
      choose 𝓖_of h𝓖_fin h𝓖_mem h𝓖_cov using fun t : S => theorem_3_2_proof hS s t
      have h_pair_step : ∀ t ∈ X \ {s}, ∀ F₀ ∈ 𝓖_of t,
          ∃ 𝓤_sub : Set (Set S), 𝓤_sub.Finite ∧
            ∀ 𝒜 : Set (Set S), IsArcMatching X 𝒜 →
              (∃ F_s ∈ 𝒜, F_s ∩ bd S = {s, t} ∧ IsLineWithEnds F_s s t ∧ AreParallelIArcs F₀ F_s) →
              ∃ U₀ ∈ 𝓤_sub, ∃ α : S ≃ₜ S, α '' U₀ = ⋃₀ 𝒜 ∧ ∀ x ∈ bd S, α x = x := by
        intro t ht F₀ hF₀_mem
        have hst : s ≠ t := fun h => ht.2 (mem_singleton_iff.mpr h.symm)
        obtain ⟨hb₀, hl₀⟩ := h𝓖_mem t F₀ hF₀_mem
        obtain ⟨Y, tY, ψ, hY, hψ⟩ := exists_cut_arc_surface hS hst hb₀ hl₀
        have : CompactSpace Y := hY.1
        have : T2Space Y := hY.2.1
        have hF₀_cl : IsClosed F₀ := hl₀.isCompact.isClosed
        set X' : Set S := X \ {s, t}
        have hX'_sub_bd : X' ⊆ bd S := sdiff_subset.trans hX
        have hX'_disj_F₀ : Disjoint X' F₀ := by
          rw [Set.disjoint_left]
          intro x hx hxF₀
          have : x ∈ ({s, t} : Set S) := hb₀ ▸ ⟨hxF₀, hX'_sub_bd hx⟩
          exact hx.2 this
        set X_Y : Set Y := ψ ⁻¹' X'
        have hXY_bd : X_Y ⊆ bd Y := by
          intro y hy
          exact bd_lift hψ hF₀_cl (hX'_sub_bd hy) (Set.disjoint_left.mp hX'_disj_F₀ hy)
        have hψ_inj_XY : InjOn ψ X_Y := by
          intro y₁ hy₁ y₂ hy₂ h12
          exact hψ.2.2.1 (Set.disjoint_left.mp hX'_disj_F₀ hy₁)
            (Set.disjoint_left.mp hX'_disj_F₀ hy₂) h12
        have hψ_img_XY : ψ '' X_Y = X' := image_preimage_eq X' hψ.2.1
        have hX'_fin : X'.Finite := hXfin.sdiff
        have hXY_fin : X_Y.Finite := hX'_fin.preimage hψ_inj_XY
        have hXY_card : X_Y.ncard < n := by
          have h1 : X_Y.ncard = X'.ncard := by
            rw [← hψ_img_XY, hψ_inj_XY.ncard_image]
          have h2 : X'.ncard < X.ncard :=
            ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h_eq => by
              have : s ∈ X' := h_eq ▸ hsX
              exact this.2 (mem_insert s {t})⟩) hXfin
          omega
        obtain ⟨𝓤_Y, h𝓤Y_fin, h𝓤Y_cov⟩ :=
          ih X_Y.ncard hXY_card hY hXY_bd hXY_fin rfl
        refine ⟨(fun U_Y => F₀ ∪ ψ '' U_Y) '' 𝓤_Y, h𝓤Y_fin.image _, ?_⟩
        intro 𝒜 h𝒜 ⟨F_s, hFs_mem, hFs_bd, hFs_line, α₁, hα₁_F, hα₁_bd⟩
        set 𝒜_rem : Set (Set S) := 𝒜 \ {F_s}
        have h_disj_Fs : ∀ F ∈ 𝒜_rem, Disjoint F F_s :=
          fun F hF => h𝒜.2.2.1 F hF.1 F_s hFs_mem hF.2
        have h_union_𝒜 : ⋃₀ 𝒜 = F_s ∪ ⋃₀ 𝒜_rem := by
          ext x
          simp only [mem_sUnion, mem_union]
          constructor
          · rintro ⟨F, hF, hxF⟩
            by_cases hFF : F = F_s
            · exact Or.inl (hFF ▸ hxF)
            · exact Or.inr ⟨F, ⟨hF, hFF⟩, hxF⟩
          · rintro (hx | ⟨F, ⟨hF, _⟩, hxF⟩)
            · exact ⟨F_s, hFs_mem, hx⟩
            · exact ⟨F, hF, hxF⟩
        set 𝒜' : Set (Set S) := (fun F => α₁.symm '' F) '' 𝒜_rem
        have hα₁_symm_bd : ∀ x ∈ bd S, α₁.symm x = x :=
          fun x hx => (α₁.symm_apply_eq).mpr (hα₁_bd x hx).symm
        have hα₁_symm_Fs : α₁.symm '' F_s = F₀ := by
          rw [← hα₁_F]
          exact α₁.symm_image_image F₀
        have h_disj_F₀ : ∀ F' ∈ 𝒜', Disjoint F' F₀ := by
          rintro _ ⟨F, hF, rfl⟩
          rw [← hα₁_symm_Fs]
          rw [Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
          exact Set.disjoint_left.mp (h_disj_Fs F hF) hx (α₁.symm.injective hyx ▸ hy)
        set 𝒜_Y : Set (Set Y) := (fun F' => ψ ⁻¹' F') '' 𝒜'
        have h𝒜Y_match : IsArcMatching X_Y 𝒜_Y := by
          refine ⟨((h𝒜.1.sdiff).image _).image _, ?_, ?_, ?_⟩
          · rintro _ ⟨F', ⟨F, hF, rfl⟩, rfl⟩
            obtain ⟨u, v, huv, hF_bd, huX, hvX, hF_line⟩ := h𝒜.2.1 F hF.1
            have hu_bd : u ∈ bd S := hX huX
            have hv_bd : v ∈ bd S := hX hvX
            have hu_not_st : u ∉ ({s, t} : Set S) := by
              intro h_in
              have hu_Fs : u ∈ F_s := by
                have : u ∈ F_s ∩ bd S := hFs_bd.symm ▸ h_in
                exact this.1
              exact Set.disjoint_left.mp (h_disj_Fs F hF) hF_line.left_mem hu_Fs
            have hv_not_st : v ∉ ({s, t} : Set S) := by
              intro h_in
              have hv_Fs : v ∈ F_s := by
                have : v ∈ F_s ∩ bd S := hFs_bd.symm ▸ h_in
                exact this.1
              exact Set.disjoint_left.mp (h_disj_Fs F hF) hF_line.right_mem hv_Fs
            have hF'_bd : α₁.symm '' F ∩ bd S = {u, v} := by
              calc
                α₁.symm '' F ∩ bd S = α₁.symm '' F ∩ α₁.symm '' bd S := by
                  rw [image_bd_homeomorph α₁.symm]
                _ = α₁.symm '' (F ∩ bd S) := (image_inter α₁.symm.injective).symm
                _ = α₁.symm '' {u, v} := by rw [hF_bd]
                _ = {u, v} := by
                  rw [image_pair, hα₁_symm_bd u hu_bd, hα₁_symm_bd v hv_bd]
            have hF'_line : IsLineWithEnds (α₁.symm '' F) u v := by
              have hl' := hF_line.map_of_embedding α₁.symm.isEmbedding
              rwa [hα₁_symm_bd u hu_bd, hα₁_symm_bd v hv_bd] at hl'
            have hF'_disj : Disjoint (α₁.symm '' F) F₀ :=
              h_disj_F₀ _ ⟨F, hF, rfl⟩
            obtain ⟨u', v', hu', hv', hpre_u, hpre_v, hl_Y⟩ :=
              IsLineWithEnds.preimage_cutting hψ hF'_line hF'_disj
            refine ⟨u', v', fun h => huv (hu'.symm.trans ((congrArg ψ h).trans hv')),
              ?_, ?_, ?_, hl_Y⟩
            · ext y
              simp only [mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff]
              constructor
              · rintro ⟨hyF', hy_bd⟩
                have hy_not_F₀ : ψ y ∉ F₀ :=
                  Set.disjoint_left.mp hF'_disj hyF'
                have hψy_bd : ψ y ∈ bd S := bd_of_bd hψ hF₀_cl hy_bd hy_not_F₀
                have hψy_uv : ψ y ∈ ({u, v} : Set S) := hF'_bd ▸ ⟨hyF', hψy_bd⟩
                rcases hψy_uv with h_eq | h_eq
                · left
                  exact mem_singleton_iff.mp (hpre_u ▸ h_eq)
                · right
                  exact mem_singleton_iff.mp (hpre_v ▸ mem_singleton_iff.mp h_eq)
              · rintro (rfl | rfl)
                · refine ⟨hF'_line.left_mem |> fun h => by rwa [← hu'] at h, ?_⟩
                  exact hXY_bd (show y ∈ X_Y by
                    change ψ y ∈ X \ {s, t}
                    rw [hu']
                    exact ⟨huX, hu_not_st⟩)
                · refine ⟨hF'_line.right_mem |> fun h => by rwa [← hv'] at h, ?_⟩
                  exact hXY_bd (show y ∈ X_Y by
                    change ψ y ∈ X \ {s, t}
                    rw [hv']
                    exact ⟨hvX, hv_not_st⟩)
            · change ψ u' ∈ X \ {s, t}
              rw [hu']
              exact ⟨huX, hu_not_st⟩
            · change ψ v' ∈ X \ {s, t}
              rw [hv']
              exact ⟨hvX, hv_not_st⟩
          · rintro _ ⟨F₁', ⟨F₁, hF₁, rfl⟩, rfl⟩ _ ⟨F₂', ⟨F₂, hF₂, rfl⟩, rfl⟩ hne_Y
            have hne_F : F₁ ≠ F₂ := fun h => hne_Y (by rw [h])
            have hdisj_img : Disjoint (α₁.symm '' F₁) (α₁.symm '' F₂) := by
              rw [Set.disjoint_left]
              rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
              exact Set.disjoint_left.mp (h𝒜.2.2.1 F₁ hF₁.1 F₂ hF₂.1 hne_F)
                hx (α₁.symm.injective hyx ▸ hy)
            exact hdisj_img.preimage ψ
          · intro y hy
            have hψy_X' : ψ y ∈ X \ {s, t} := hy
            obtain ⟨F, hF_mem, hψy_F⟩ := h𝒜.2.2.2 hψy_X'.1
            have hF_ne_Fs : F ≠ F_s := by
              rintro rfl
              have : ψ y ∈ ({s, t} : Set S) := hFs_bd ▸ ⟨hψy_F, hX hψy_X'.1⟩
              exact hψy_X'.2 this
            refine ⟨ψ ⁻¹' (α₁.symm '' F), ⟨α₁.symm '' F, ⟨F, ⟨hF_mem, hF_ne_Fs⟩, rfl⟩, rfl⟩, ?_⟩
            change ψ y ∈ α₁.symm '' F
            rw [← hα₁_symm_bd (ψ y) (hX hψy_X'.1)]
            exact mem_image_of_mem α₁.symm hψy_F
        obtain ⟨U_Y, hUY_mem, H, hH_U, hH_bd⟩ := h𝓤Y_cov 𝒜_Y h𝒜Y_match
        have hH_fix_F₀ : ∀ z : Y, ψ z ∈ F₀ → H z = z :=
          fun z hz => hH_bd z (hψ.2.2.2.2 hz)
        obtain ⟨γ, hγ⟩ := exists_descend_cut hψ H hH_fix_F₀
        have hγ_bd : ∀ x ∈ bd S, γ x = x := by
          intro x hx
          obtain ⟨y, rfl⟩ := hψ.2.1 x
          by_cases hyF₀ : ψ y ∈ F₀
          · rw [hγ y, hH_fix_F₀ y hyF₀]
          · rw [hγ y, hH_bd y (bd_lift hψ hF₀_cl hx hyF₀)]
        have hγ_F₀ : γ '' F₀ = F₀ := by
          ext x
          constructor
          · rintro ⟨w, hw, rfl⟩
            obtain ⟨y, rfl⟩ := hψ.2.1 w
            rw [hγ y, hH_fix_F₀ y hw]
            exact hw
          · intro hx
            obtain ⟨y, rfl⟩ := hψ.2.1 x
            exact ⟨ψ y, hx, by rw [hγ y, hH_fix_F₀ y hx]⟩
        have h_sUnion_AY : ψ '' (⋃₀ 𝒜_Y) = ⋃₀ 𝒜' := by
          ext x
          simp only [𝒜_Y, mem_image, mem_sUnion, exists_exists_and_eq_and]
          constructor
          · rintro ⟨y, ⟨F', hF', hy⟩, rfl⟩
            exact ⟨F', hF', hy⟩
          · rintro ⟨F', hF', hx⟩
            obtain ⟨y, rfl⟩ := hψ.2.1 x
            exact ⟨y, ⟨F', hF', hx⟩, rfl⟩
        have hγ_UY : γ '' (ψ '' U_Y) = ⋃₀ 𝒜' := by
          calc
            γ '' (ψ '' U_Y) = ψ '' (H '' U_Y) := by
              ext x
              simp only [mem_image, exists_exists_and_eq_and]
              constructor
              · rintro ⟨y, hy, rfl⟩
                exact ⟨y, hy, (hγ y).symm⟩
              · rintro ⟨y, hy, rfl⟩
                exact ⟨y, hy, hγ y⟩
            _ = ψ '' (⋃₀ 𝒜_Y) := by rw [hH_U]
            _ = ⋃₀ 𝒜' := h_sUnion_AY
        have hα₁_A' : α₁ '' (⋃₀ 𝒜') = ⋃₀ 𝒜_rem := by
          ext x
          simp only [𝒜', mem_image, mem_sUnion, exists_exists_and_eq_and]
          constructor
          · rintro ⟨w, ⟨F, hF, ⟨z, hz, rfl⟩⟩, rfl⟩
            exact ⟨F, hF, by simpa using hz⟩
          · rintro ⟨F, hF, hx⟩
            exact ⟨α₁.symm x, ⟨F, hF, mem_image_of_mem α₁.symm hx⟩, α₁.apply_symm_apply x⟩
        let α : S ≃ₜ S := γ.trans α₁
        refine ⟨F₀ ∪ ψ '' U_Y, mem_image_of_mem _ hUY_mem, α, ?_, fun x hx => ?_⟩
        · calc
            α '' (F₀ ∪ ψ '' U_Y) = α₁ '' (γ '' (F₀ ∪ ψ '' U_Y)) := by
              ext x
              simp [α, Homeomorph.trans_apply]
            _ = α₁ '' (γ '' F₀ ∪ γ '' (ψ '' U_Y)) := by rw [image_union]
            _ = α₁ '' (F₀ ∪ ⋃₀ 𝒜') := by rw [hγ_F₀, hγ_UY]
            _ = α₁ '' F₀ ∪ α₁ '' (⋃₀ 𝒜') := image_union α₁ F₀ (⋃₀ 𝒜')
            _ = F_s ∪ ⋃₀ 𝒜_rem := by rw [hα₁_F, hα₁_A']
            _ = ⋃₀ 𝒜 := h_union_𝒜.symm
        · simp [α, Homeomorph.trans_apply, hγ_bd x hx, hα₁_bd x hx]
      choose 𝓤_sub h𝓤_sub_fin h𝓤_sub_cov using h_pair_step
      refine ⟨⋃ t ∈ X \ {s}, ⋃ (ht : t ∈ X \ {s}), ⋃ F₀ ∈ 𝓖_of t, ⋃ (hF₀ : F₀ ∈ 𝓖_of t),
        𝓤_sub t ht F₀ hF₀, ?_, ?_⟩
      · refine hX_diff_fin.biUnion fun t ht => finite_iUnion fun _ => ?_
        exact (h𝓖_fin t).biUnion fun F₀ hF₀ => finite_iUnion fun _ => h𝓤_sub_fin t ht F₀ hF₀
      · intro 𝒜 h𝒜
        obtain ⟨F_s, hFs_mem, hs_Fs⟩ := h𝒜.2.2.2 hsX
        obtain ⟨u, v, huv, hFs_bd, huX, hvX, hFs_line⟩ := h𝒜.2.1 F_s hFs_mem
        have hs_uv : s ∈ ({u, v} : Set S) := hFs_bd ▸ ⟨hs_Fs, hs_bd⟩
        have h_ex_t : ∃ t ∈ X \ {s}, F_s ∩ bd S = {s, t} ∧ IsLineWithEnds F_s s t := by
          rcases hs_uv with rfl | hs_v
          · exact ⟨v, ⟨hvX, fun h => huv (mem_singleton_iff.mp h).symm⟩, hFs_bd, hFs_line⟩
          · have hsv : s = v := mem_singleton_iff.mp hs_v
            subst hsv
            exact ⟨u, ⟨huX, fun h => huv (mem_singleton_iff.mp h)⟩,
              by rw [pair_comm]; exact hFs_bd, hFs_line.symm⟩
        obtain ⟨t, ht, hFs_bd', hFs_line'⟩ := h_ex_t
        obtain ⟨F₀, hF₀, hpar⟩ := h𝓖_cov t F_s hFs_bd' hFs_line'
        obtain ⟨U₀, hU₀, α, hα_U, hα_bd⟩ :=
          h𝓤_sub_cov t ht F₀ hF₀ 𝒜 h𝒜 ⟨F_s, hFs_mem, hFs_bd', hFs_line', hpar⟩
        refine ⟨U₀, ?_, α, hα_U, hα_bd⟩
        exact mem_iUnion₂.mpr ⟨t, ht, mem_iUnion.mpr ⟨ht,
          mem_iUnion₂.mpr ⟨F₀, hF₀, mem_iUnion.mpr ⟨hF₀, hU₀⟩⟩⟩⟩
    · have hX_emp : X = ∅ := not_nonempty_iff_eq_empty.mp hXne
      subst hX_emp
      refine ⟨{∅}, finite_singleton ∅, fun 𝒜 h𝒜 => ⟨∅, mem_singleton ∅, Homeomorph.refl S, ?_,
        fun _ _ => rfl⟩⟩
      simp only [Homeomorph.refl_apply, image_id]
      ext x
      simp only [mem_empty_iff_false, mem_sUnion, false_iff, not_exists, not_and]
      intro F hF _
      obtain ⟨u, _, _, _, hu, _, _⟩ := h𝒜.2.1 F hF
      exact hu

/-- Every `X`-matching `G` gives an `X`-arc matching `closure '' G.E` with carrier `G.U`. -/
@[nolint unusedArguments] theorem isArcMatching_of_isXMatching [T2Space S] {X : Set S}
    (hX : X ⊆ bd S)
    {G : Drawing S} (hG : IsXMatching X G) :
    IsArcMatching X (closure '' G.E) ∧ ⋃₀ (closure '' G.E) = G.U := by
  rcases hG with ⟨⟨hprop, hV_bd, hval⟩, rfl⟩
  have htilde_eq : ∀ e ∈ G.E, tilde e = closure e ∩ G.V := by
    intro e he
    have hdiff := G.closure_diff_V he
    ext x
    simp only [tilde, mem_sdiff, mem_inter_iff]
    constructor
    · rintro ⟨hxe, hxne⟩
      refine ⟨hxe, ?_⟩
      by_contra hxV
      apply hxne
      rw [← hdiff]
      exact ⟨hxe, hxV⟩
    · rintro ⟨hxe, hxV⟩
      refine ⟨hxe, fun h_in => ?_⟩
      rw [← hdiff] at h_in
      exact h_in.2 hxV
  have h_no_loop : ∀ e ∈ G.E,
      ∃ u v : S, u ≠ v ∧ closure e ∩ G.V = {u, v} ∧ IsLineWithEnds (closure e) u v ∧
        (tilde e).ncard = 2 := by
    intro e he
    rcases G.edge_cond e he with ⟨u, v, huv, hcap, hL⟩ | ⟨u, hcap, _⟩
    · refine ⟨u, v, huv, hcap, hL, ?_⟩
      rw [htilde_eq e he, hcap, ncard_pair huv]
    · exfalso
      have hu_mem : u ∈ closure e ∩ G.V := hcap.symm ▸ mem_singleton u
      have hinc : G.VertexIncident u e := ⟨hu_mem.2, Or.inl he, hu_mem.1⟩
      have htilde1 : (tilde e).ncard = 1 := by
        rw [htilde_eq e he, hcap, ncard_singleton]
      have h_sub : ({e} : Set (Set S)) ⊆ {f ∈ G.E | G.VertexIncident u f ∧ (tilde f).ncard = 1} :=
          by
        rintro f rfl
        exact ⟨he, hinc, htilde1⟩
      have h_le : 1 ≤ {f ∈ G.E | G.VertexIncident u f ∧ (tilde f).ncard = 1}.ncard := by
        have := ncard_le_ncard h_sub (G.finite_edges.subset fun _ hf => hf.1)
        simpa using this
      have h_val_u := hval u hu_mem.2
      unfold vertexValency at h_val_u
      omega
  have h_disj_cl : ∀ e₁ ∈ G.E, ∀ e₂ ∈ G.E, e₁ ≠ e₂ → Disjoint (closure e₁) (closure e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    by_cases hxV : x ∈ G.V
    · obtain ⟨_, _, _, _, _, ht1⟩ := h_no_loop e₁ he₁
      obtain ⟨_, _, _, _, _, ht2⟩ := h_no_loop e₂ he₂
      have h_sub : ({e₁, e₂} : Set (Set S)) ⊆
          {f ∈ G.E | G.VertexIncident x f ∧ (tilde f).ncard = 2} := by
        rintro f (rfl | rfl)
        · exact ⟨he₁, ⟨hxV, Or.inl he₁, hx1⟩, ht1⟩
        · exact ⟨he₂, ⟨hxV, Or.inl he₂, hx2⟩, ht2⟩
      have h_le : 2 ≤ {f ∈ G.E | G.VertexIncident x f ∧ (tilde f).ncard = 2}.ncard := by
        have := ncard_le_ncard h_sub (G.finite_edges.subset fun _ hf => hf.1)
        rwa [ncard_pair hne] at this
      have h_val_x := hval x hxV
      unfold vertexValency at h_val_x
      omega
    · have hx_e₁ : x ∈ e₁ := by rw [← G.closure_diff_V he₁]; exact ⟨hx1, hxV⟩
      have hx_e₂ : x ∈ e₂ := by rw [← G.closure_diff_V he₂]; exact ⟨hx2, hxV⟩
      exact hne (G.edge_eq_of_mem he₁ he₂ hx_e₁ hx_e₂)
  have hV_sub : G.V ⊆ ⋃₀ (closure '' G.E) := by
    intro v hv
    have h_val_v := hval v hv
    unfold vertexValency at h_val_v
    have h_pos : 0 < {f ∈ G.E | G.VertexIncident v f ∧ (tilde f).ncard = 2}.ncard := by
      by_contra h0
      have h0' : {f ∈ G.E | G.VertexIncident v f ∧ (tilde f).ncard = 2}.ncard = 0 := by omega
      omega
    obtain ⟨e, he, hinc, -⟩ :=
      (ncard_pos (G.finite_edges.sep _)).mp h_pos
    exact ⟨closure e, mem_image_of_mem closure he, hinc.2.2⟩
  refine ⟨⟨G.finite_edges.image closure, ?_, ?_, hV_sub⟩, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨u, v, huv, hcap, hL, -⟩ := h_no_loop e he
    have huV : u ∈ G.V := by
      have : u ∈ closure e ∩ G.V := hcap ▸ mem_insert u {v}
      exact this.2
    have hvV : v ∈ G.V := by
      have : v ∈ closure e ∩ G.V := hcap ▸ mem_insert_of_mem u rfl
      exact this.2
    refine ⟨u, v, huv, ?_, huV, hvV, hL⟩
    apply Subset.antisymm
    · intro x ⟨hxe, hx_bd⟩
      have hxV : x ∈ G.V := hprop ⟨hx_bd, G.closure_subset_U he hxe⟩
      rw [← hcap]
      exact ⟨hxe, hxV⟩
    · rintro x (rfl | rfl)
      · exact ⟨hL.left_mem, hV_bd huV⟩
      · exact ⟨hL.right_mem, hV_bd hvV⟩
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    exact h_disj_cl e₁ he₁ e₂ he₂ fun h => hne (congrArg closure h)
  · apply Subset.antisymm
    · rintro x ⟨_, ⟨e, he, rfl⟩, hx⟩
      exact G.closure_subset_U he hx
    · intro x hxU
      by_cases hxV : x ∈ G.V
      · exact hV_sub hxV
      · have he : pathComponentIn (G.U \ G.V) x ∈ G.E :=
          pathComponentIn_mem_arcComponentsIn ⟨hxU, hxV⟩
        exact ⟨closure (pathComponentIn (G.U \ G.V) x), mem_image_of_mem closure he,
          subset_closure (mem_pathComponentIn_self ⟨hxU, hxV⟩)⟩

instance : Inhabited (Drawing S) := ⟨emptyDrawing S⟩

/-- Graph Minors VII, (3.3) (page 219):
"(3.3) *For any surface $\Sigma$ and finite $X \subseteq bd(\Sigma)$, there are only finitely many
congruence classes of $X$-matchings.*" -/
theorem theorem_3_3_proof (hS : IsSurface S) {X : Set S} (hX : X ⊆ bd S) (hXfin : X.Finite) :
    ∃ 𝓜 : Set (Drawing S), 𝓜.Finite ∧
      (∀ G₀ ∈ 𝓜, IsXMatching X G₀) ∧
      ∀ G : Drawing S, IsXMatching X G → ∃ G₀ ∈ 𝓜, AreCongruentMatchings G₀ G := by
  have : T2Space S := hS.2.1
  obtain ⟨𝓤, h𝓤_fin, h𝓤_cov⟩ := finite_arcMatching_classes X.ncard hS hX hXfin rfl
  let good (U₀ : Set S) : Prop :=
    ∃ G₀ : Drawing S, IsXMatching X G₀ ∧
      ∃ α : S ≃ₜ S, α '' U₀ = G₀.U ∧ ∀ x ∈ bd S, α x = x
  set 𝓤' : Set (Set S) := {U₀ ∈ 𝓤 | good U₀}
  have h𝓤'_fin : 𝓤'.Finite := h𝓤_fin.subset (sep_subset 𝓤 good)
  have h_rep : ∀ U₀ ∈ 𝓤', ∃ G₀ : Drawing S, IsXMatching X G₀ ∧
      ∃ α : S ≃ₜ S, α '' U₀ = G₀.U ∧ ∀ x ∈ bd S, α x = x :=
    fun _ h => h.2
  choose! rep hrep_match hrep_congr using h_rep
  refine ⟨rep '' 𝓤', h𝓤'_fin.image rep, ?_, ?_⟩
  · rintro _ ⟨U₀, hU₀, rfl⟩
    exact hrep_match U₀ hU₀
  · intro G hG
    obtain ⟨h𝒜, hU_eq⟩ := isArcMatching_of_isXMatching hX hG
    obtain ⟨U₀, hU₀_mem, α, hα_U, hα_bd⟩ := h𝓤_cov (closure '' G.E) h𝒜
    rw [hU_eq] at hα_U
    have hU₀_good : U₀ ∈ {U₀ ∈ 𝓤 | good U₀} := ⟨hU₀_mem, ⟨G, hG, α, hα_U, hα_bd⟩⟩
    obtain ⟨α₀, hα₀_U, hα₀_bd⟩ := hrep_congr U₀ hU₀_good
    refine ⟨rep U₀, mem_image_of_mem rep hU₀_good, α₀.symm.trans α, ?_, fun x hx => ?_⟩
    · calc
        (α₀.symm.trans α) '' (rep U₀).U = α '' (α₀.symm '' (α₀ '' U₀)) := by
          rw [← hα₀_U]
          ext y
          simp [Homeomorph.trans_apply]
        _ = α '' U₀ := by congr 1; exact α₀.symm_image_image U₀
        _ = G.U := hα_U
    · have hx₀ : α₀.symm x = x := (α₀.symm_apply_eq).mpr (hα₀_bd x hx).symm
      simp [Homeomorph.trans_apply, hx₀, hα_bd x hx]

/-! ## 4. Properties of `CurveTracesWalk` -/

open unitInterval

theorem _root_.PaperLib.GraphMinor.Surface.CurveTracesWalk.endpoints {Γ : Drawing S} {u v : S}
    {φ : Curve S}
    {W : GraphWalk Γ.toGraph u v} (h : CurveTracesWalk Γ φ W) :
    φ 0 = u ∧ φ 1 = v := by
  induction h with
  | nil _ _ hconst => exact ⟨hconst 0, hconst 1⟩
  | cons _ _ _ _ _ _ hconcat _ =>
    rcases hconcat with ⟨_, _, _, h0, _, h1, _, _⟩
    exact ⟨h0, h1⟩

theorem _root_.PaperLib.GraphMinor.Surface.CurveTracesWalk.range_subset_U {Γ : Drawing S} {u v : S}
    {φ : Curve S}
    {W : GraphWalk Γ.toGraph u v} (h : CurveTracesWalk Γ φ W) :
    range φ ⊆ Γ.U := by
  induction h with
  | nil hv φ hconst =>
    rintro _ ⟨x, rfl⟩
    rw [hconst x]
    exact Γ.V_subset_U hv
  | cons hlink _ _ φ _ _ hconcat ih =>
    rcases hconcat with ⟨t₀, _, _, _, _, _, hle, hge⟩
    rintro _ ⟨x, rfl⟩
    rcases le_total x.val t₀.val with hx | hx
    · exact Γ.closure_subset_U hlink.1 (hle x hx)
    · exact ih (hge x hx)

/-- Every edge closure `closure e` (`e ∈ Γ.E`) is path-connected between its ends. -/
theorem isLink_joinedIn_closure {Γ : Drawing S} {e : Set S} {u v : S}
    (hlink : Γ.toGraph.IsLink e u v) : JoinedIn (closure e) u v := by
  have huv_mem : ({u, v} : Set S) ⊆ closure e := by
    have hcap : closure e ∩ Γ.V = {u, v} := hlink.2.2.2
    rw [← hcap]
    exact inter_subset_left
  have hu : u ∈ closure e := huv_mem (mem_insert u {v})
  have hv : v ∈ closure e := huv_mem (mem_insert_of_mem u rfl)
  rcases Γ.edge_cond e hlink.1 with ⟨a, b, _, _, f, _, _⟩ | ⟨a, _, ⟨f⟩⟩
  · let p0 : Path (f.symm ⟨u, hu⟩) (f.symm ⟨v, hv⟩) :=
      { toContinuousMap :=
          ⟨fun t => ⟨(1 - t.val) * (f.symm ⟨u, hu⟩).val + t.val * (f.symm ⟨v, hv⟩).val,
            convex_Icc (0 : ℝ) 1 (f.symm ⟨u, hu⟩).property (f.symm ⟨v, hv⟩).property
              (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)⟩, by fun_prop⟩
        source' := by ext; simp
        target' := by ext; simp }
    let p : Path u v :=
      { toContinuousMap :=
          ⟨fun t => (f (p0 t)).val, continuous_subtypeVal.comp (f.continuous.comp p0.continuous)⟩
        source' := by
          change (f (p0 0)).val = u
          rw [p0.source, f.apply_symm_apply]
        target' := by
          change (f (p0 1)).val = v
          rw [p0.target, f.apply_symm_apply] }
    exact ⟨p, fun t => (f (p0 t)).property⟩
  · have hpc : IsPathConnected (closure e) := by
      have hIcc : IsPathConnected (Icc (0 : ℝ) 1) :=
        (convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.mpr zero_le_one⟩
      have himg : (fun t : ℝ => (f (ee t)).val) '' Icc 0 1 = closure e := by
        ext x
        constructor
        · rintro ⟨t, _, rfl⟩
          exact (f _).property
        · intro hx
          obtain ⟨t, ht, ht_eq⟩ := exists_param (f.symm ⟨x, hx⟩)
          refine ⟨t, Ico_subset_Icc_self ht, ?_⟩
          change (f (ee t)).val = x
          rw [ht_eq, f.apply_symm_apply]
      rw [← himg]
      exact hIcc.image (continuous_subtypeVal.comp (f.continuous.comp continuous_ee))
    exact hpc.joinedIn u hu v hv

/-- Concatenation of two curves `φ₁, φ₂ : Curve S` with `φ₁ 1 = φ₂ 0` at `t₀ = 1/2`. -/
noncomputable def concatCurves (φ₁ φ₂ : Curve S) (h : φ₁ 1 = φ₂ 0) : Curve S where
  toFun x :=
    if x.val ≤ 1 / 2 then φ₁ (projIcc 0 1 zero_le_one (2 * x.val))
    else φ₂ (projIcc 0 1 zero_le_one (2 * x.val - 1))
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ continuous_subtypeVal continuous_const (fun x hx => ?_)
    · exact φ₁.continuous.comp (continuous_projIcc.comp (by fun_prop))
    · exact φ₂.continuous.comp (continuous_projIcc.comp (by fun_prop))
    · have hp1 : projIcc 0 1 zero_le_one (2 * x.val) = 1 := by
        ext; change max (0 : ℝ) (min 1 (2 * x.val)) = 1; rw [hx]; norm_num
      have hp0 : projIcc 0 1 zero_le_one (2 * x.val - 1) = 0 := by
        ext; change max (0 : ℝ) (min 1 (2 * x.val - 1)) = 0; rw [hx]; norm_num
      rw [hp1, hp0, h]

/-- Every walk `W : GraphWalk Γ.toGraph u v` is traced by some curve `φ : Curve S` in the sense of
`CurveTracesWalk`. -/
theorem exists_curveTracesWalk {Γ : Drawing S} {u v : S} (W : GraphWalk Γ.toGraph u v) :
    ∃ φ : Curve S, CurveTracesWalk Γ φ W := by
  induction W with
  | nil hv =>
    exact ⟨ContinuousMap.const unitInterval _, .nil hv _ (fun _ => rfl)⟩
  | @cons u v w e hlink rest ih =>
    obtain ⟨p₁, hp₁⟩ := isLink_joinedIn_closure hlink
    obtain ⟨φ₂, hφ₂⟩ := ih
    obtain ⟨hφ₂0, hφ₂1⟩ := hφ₂.endpoints
    let φ₁ : Curve S := p₁.toContinuousMap
    have h12 : φ₁ 1 = φ₂ 0 := p₁.target.trans hφ₂0.symm
    let φ : Curve S := concatCurves φ₁ φ₂ h12
    refine ⟨φ, .cons hlink φ₁ φ₂ φ ⟨p₁.source, p₁.target, ?_⟩ hφ₂ ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hp₁ x
    · let t₀ : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
      refine ⟨t₀, by norm_num [t₀], by norm_num [t₀], ?_, ?_, ?_, ?_, ?_⟩
      · change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = u
        have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
        simp only [hle, ↓reduceIte]
        have hp : projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
          ext; change max (0 : ℝ) (min 1 (2 * 0)) = 0; norm_num
        rw [hp]
        exact p₁.source
      · change (if (1 / 2 : ℝ) ≤ 1 / 2 then _ else _) = v
        simp only [le_refl, ↓reduceIte]
        have hp : projIcc 0 1 zero_le_one (2 * (1 / 2 : ℝ)) = 1 := by
          ext; change max (0 : ℝ) (min 1 (2 * (1 / 2))) = 1; norm_num
        rw [hp]
        exact p₁.target
      · change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = w
        have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
        simp only [hnot, ↓reduceIte]
        have hp : projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
          ext; change max (0 : ℝ) (min 1 (2 * 1 - 1)) = 1; norm_num
        rw [hp]
        exact hφ₂1
      · intro x hx
        change (if x.val ≤ 1 / 2 then _ else _) ∈ closure e
        have hx' : x.val ≤ 1 / 2 := hx
        simp only [hx', ↓reduceIte]
        exact hp₁ _
      · intro x hx
        change (if x.val ≤ 1 / 2 then _ else _) ∈ range φ₂
        by_cases hx' : x.val ≤ 1 / 2
        · have h_eq : x.val = 1 / 2 := le_antisymm hx' hx
          simp only [hx', ↓reduceIte]
          have hp : projIcc 0 1 zero_le_one (2 * x.val) = 1 := by
            ext; change max (0 : ℝ) (min 1 (2 * x.val)) = 1; rw [h_eq]; norm_num
          rw [hp, h12]
          exact mem_range_self 0
        · simp only [hx', ↓reduceIte]
          exact mem_range_self _

/-! ## 5. Homeomorphism Transport of Drawings, Walks, Curves, and Homotopy -/

theorem mapDrawingHomeo_E {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S') (Γ : Drawing S) :
    (mapDrawingHomeo α Γ).E = (image α) '' Γ.E := by
  change arcComponentsIn (α '' Γ.U \ α '' Γ.V) = (image α) '' arcComponentsIn (Γ.U \ Γ.V)
  rw [← image_sdiff α.injective, arcComponentsIn_image_homeo]

theorem mapDrawingHomeo_isLink {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S') {Γ : Drawing S}
    {e : Set S} {u v : S} (h : Γ.toGraph.IsLink e u v) :
    (mapDrawingHomeo α Γ).toGraph.IsLink (α '' e) (α u) (α v) := by
  rcases h with ⟨he, hu, hv, hcap⟩
  refine ⟨?_, mem_image_of_mem α hu, mem_image_of_mem α hv, ?_⟩
  · rw [mapDrawingHomeo_E]
    exact mem_image_of_mem (image α) he
  · change closure (α '' e) ∩ α '' Γ.V = {α u, α v}
    rw [← α.image_closure, ← image_inter α.injective, hcap, image_pair]

/-- Transport of a walk `W` in `Γ.toGraph` along a homeomorphism `α : S ≃ₜ S'`. -/
def mapWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S') {Γ : Drawing S}
    {u v : S} : GraphWalk Γ.toGraph u v → GraphWalk (mapDrawingHomeo α Γ).toGraph (α u) (α v)
  | .nil hv => .nil (mem_image_of_mem α hv)
  | .cons hlink rest => .cons (mapDrawingHomeo_isLink α hlink) (mapWalkHomeo α rest)

theorem support_mapWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u v : S} (W : GraphWalk Γ.toGraph u v) :
    (mapWalkHomeo α W).support = W.support.map α := by
  induction W with
  | nil _ => rfl
  | cons _ _ ih => simp [mapWalkHomeo, GraphWalk.support, ih]

theorem edges_mapWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u v : S} (W : GraphWalk Γ.toGraph u v) :
    (mapWalkHomeo α W).edges = W.edges.map (image α) := by
  induction W with
  | nil _ => rfl
  | cons _ _ ih => simp [mapWalkHomeo, GraphWalk.edges, ih]

theorem length_mapWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u v : S} (W : GraphWalk Γ.toGraph u v) :
    (mapWalkHomeo α W).length = W.length := by
  simp [GraphWalk.length, edges_mapWalkHomeo]

theorem isSimple_mapWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u v : S} {W : GraphWalk Γ.toGraph u v} (hW : W.IsSimple) :
    (mapWalkHomeo α W).IsSimple := by
  unfold GraphWalk.IsSimple at hW ⊢
  rw [support_mapWalkHomeo]
  exact hW.map α.injective

theorem isSimpleClosed_mapWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u : S} {W : GraphWalk Γ.toGraph u u} (hW : W.IsSimpleClosed) :
    (mapWalkHomeo α W).IsSimpleClosed := by
  rcases hW with ⟨hs, he⟩
  refine ⟨?_, ?_⟩
  · rw [support_mapWalkHomeo, ← List.map_tail]
    exact hs.map α.injective
  · rw [edges_mapWalkHomeo]
    exact he.map (image_injective.mpr α.injective)

theorem mapDrawingHomeo_symm_mapDrawingHomeo {S' : Type v} [TopologicalSpace S']
    (α : S ≃ₜ S') (Γ : Drawing S) :
    mapDrawingHomeo α.symm (mapDrawingHomeo α Γ) = Γ := by
  cases Γ
  simp only [mapDrawingHomeo, Drawing.mk.injEq]
  exact ⟨α.symm_image_image _, α.symm_image_image _⟩

theorem _root_.PaperLib.GraphMinor.Surface.CurveTracesWalk.map_homeo {S' : Type v}
    [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u v : S} {φ : Curve S} {W : GraphWalk Γ.toGraph u v}
    (h : CurveTracesWalk Γ φ W) :
    CurveTracesWalk (mapDrawingHomeo α Γ)
      (ContinuousMap.comp ⟨α, α.continuous⟩ φ) (mapWalkHomeo α W) := by
  induction h with
  | nil hv φ hconst =>
    have hv' : α _ ∈ (mapDrawingHomeo α Γ).V := mem_image_of_mem α hv
    refine .nil hv' _ (fun x => ?_)
    change α (φ x) = α _
    rw [hconst x]
  | cons hlink φ₁ φ₂ φ hφ₁ hφ₂ hconcat ih =>
    rcases hconcat with ⟨t₀, ht0, ht1, h0, htv, h1, hle, hge⟩
    refine .cons (mapDrawingHomeo_isLink α hlink)
      (ContinuousMap.comp ⟨α, α.continuous⟩ φ₁)
      (ContinuousMap.comp ⟨α, α.continuous⟩ φ₂)
      (ContinuousMap.comp ⟨α, α.continuous⟩ φ)
      ⟨by change α (φ₁ 0) = _; rw [hφ₁.1],
       by change α (φ₁ 1) = _; rw [hφ₁.2.1], ?_⟩
      ih
      ⟨t₀, ht0, ht1,
       by change α (φ 0) = _; rw [h0],
       by change α (φ t₀) = _; rw [htv],
       by change α (φ 1) = _; rw [h1], ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      rw [← α.image_closure]
      exact mem_image_of_mem α (hφ₁.2.2 (mem_range_self x))
    · intro x hx
      rw [← α.image_closure]
      exact mem_image_of_mem α (hle x hx)
    · intro x hx
      obtain ⟨y, hy⟩ := hge x hx
      exact ⟨y, by change α (φ₂ y) = α (φ x); rw [hy]⟩

/-! ## 6. Equivalence of Curve Homotopy and `IsFlat.curvesHomotopic` -/

theorem CurvesHomotopicIn.refl {Z : Set S} {φ : Curve S} (hZ : range φ ⊆ Z) :
    CurvesHomotopicIn Z φ φ :=
  ⟨φ.comp ⟨Prod.fst, continuous_fst⟩,
   fun p => hZ (mem_range_self p.1),
   fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end PaperLib.GraphMinor.GM07
end
