module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.ExponentialSum.VanDerCorput

/-!
# Van der Corput's $k$-th Derivative Test for Smooth Phases

This module proves van der Corput's $k$-th derivative exponential sum estimates in `CircleMethod`
for all $k \ge 2$:

- `CircleMethod.norm_sum_Ioc_stdExp_le_second_deriv`: $k = 2$ bound without a lower bound on $g'$.
- `CircleMethod.norm_sum_Ioc_stdExp_sq_le_differencing` and
  `CircleMethod.iteratedDeriv_sub_shift_bound`: Weyl--van der Corput differencing and derivative
  transfer on shift differences.
- `CircleMethod.norm_sum_Ioc_stdExp_le_kth_deriv`: van der Corput's $k$-th derivative test
  ($k \ge 2$).

## References

* Ataleshvara Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem*,
  arXiv:2608.18356 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace CircleMethod

/-! ### Calculus helpers and second-derivative test -/

section SecondDeriv

private lemma continuousOn_Ioo_iteratedDeriv {a b : ℝ} {f : ℝ → ℝ} (m : ℕ)
    (hcd : ContDiffOn ℝ ⊤ f (Set.Icc a b)) : ContinuousOn (iteratedDeriv m f) (Set.Ioo a b) := by
  by_cases hab : a < b
  · exact ((hcd.mono Set.Ioo_subset_Icc_self).continuousOn_iteratedDerivWithin (by simp)
      isOpen_Ioo.uniqueDiffOn).congr
      (fun x hx ↦ (iteratedDerivWithin_of_isOpen (f := f) (n := m) isOpen_Ioo hx).symm)
  · intro x hx; exact absurd (lt_trans hx.1 hx.2) (not_lt.mpr (le_of_not_gt hab))

private lemma differentiableOn_Ioo_iteratedDeriv {a b : ℝ} {f : ℝ → ℝ} (m : ℕ)
    (hcd : ContDiffOn ℝ ⊤ f (Set.Icc a b)) :
    DifferentiableOn ℝ (iteratedDeriv m f) (Set.Ioo a b) := by
  by_cases hab : a < b
  · exact ((hcd.mono Set.Ioo_subset_Icc_self).differentiableOn_iteratedDerivWithin (by simp)
      isOpen_Ioo.uniqueDiffOn).congr
      (fun x hx ↦ (iteratedDerivWithin_of_isOpen (f := f) (n := m) isOpen_Ioo hx).symm)
  · intro x hx; exact absurd (lt_trans hx.1 hx.2) (not_lt.mpr (le_of_not_gt hab))

private lemma const_sign_of_continuousOn_Ioo_ne_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < f x) ∨ (∀ x ∈ Set.Ioo a b, f x < 0) := by
  rcases le_or_gt b a with hba | hab
  · exact Or.inl fun x hx ↦ absurd (lt_trans hx.1 hx.2) (not_lt.mpr hba)
  have hno : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, f x < 0 → 0 < f y → False :=
    fun x hx y hy h0 h1 ↦ by
      rcases le_total x y with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hy.2)) ⟨h0.le, h1.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hy.1 hx.2)) ⟨h0.le, h1.le⟩
        exact hne z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
  have hx₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne _ hx₀) with hneg | hpos
  · exact Or.inr fun x hx ↦ lt_of_le_of_ne (not_lt.mp fun hgt ↦ hno _ hx₀ x hx hneg hgt) (hne x hx)
  · exact Or.inl fun x hx ↦
      lt_of_le_of_ne (not_lt.mp fun hlt ↦ hno x hx _ hx₀ hlt hpos) (hne x hx).symm

private lemma exists_second_deriv_eq_second_diff {M N m : ℕ} {g : ℝ → ℝ}
    (hm : m ∈ Finset.Ico (M + 1) (N - 1)) (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ))) :
    ∃ c ∈ Set.Ioo (M : ℝ) (N : ℝ),
      (g ((m + 2 : ℕ) : ℝ) - g ((m + 1 : ℕ) : ℝ)) -
        (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) = iteratedDeriv 2 g c := by
  rw [Finset.mem_Ico] at hm
  have hcd_at : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), ContDiffAt ℝ ⊤ g x :=
    fun x hx ↦ hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hm1_le_N : ((m + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show m + 2 ≤ N by omega)
  have hh_cont : ContinuousOn (fun t ↦ g (t + 1) - g t) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    (hcd.continuousOn.comp (f := fun t : ℝ ↦ t + 1)
      (continuous_id.add continuous_const).continuousOn
      fun _ hy ↦ ⟨by linarith [hy.1, show (M : ℝ) < m by exact_mod_cast hm.1],
        by linarith [hy.2, hm1_le_N]⟩).sub
      (hcd.continuousOn.mono (Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ m by omega))
        (by exact_mod_cast (show m + 1 ≤ N by omega))))
  have hh_deriv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun x ↦ g (x + 1) - g x) (deriv g (t + 1) - deriv g t) t := fun t ht ↦ by
    have ht0 : t ∈ Set.Ioo (M : ℝ) (N : ℝ) :=
      ⟨lt_trans (by exact_mod_cast (show M < m by omega)) ht.1,
        lt_trans ht.2 (by exact_mod_cast (show m + 1 < N by omega))⟩
    exact ((((hcd_at (t + 1) ⟨by linarith [ht0.1], by linarith [ht.2, hm1_le_N]⟩).differentiableAt
      (by simp)).hasDerivAt).comp t ((hasDerivAt_id t).add_const 1)).sub
      (((hcd_at t ht0).differentiableAt (by simp)).hasDerivAt) |>.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope (fun x ↦ g (x + 1) - g x)
    (fun t ↦ deriv g (t + 1) - deriv g t) (by exact_mod_cast Nat.lt_succ_self m) hh_cont hh_deriv
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Ioo (M : ℝ) (N : ℝ) := fun y hy ↦
    ⟨lt_of_lt_of_le (lt_trans (by exact_mod_cast (show M < m by omega)) hξ.1) hy.1,
      lt_of_le_of_lt hy.2 (by linarith [hξ.2, hm1_le_N])⟩
  obtain ⟨c, hc, hslope2⟩ := exists_deriv_eq_slope (deriv g) (by linarith : ξ < ξ + 1)
    (by rw [← iteratedDeriv_one]; exact (continuousOn_Ioo_iteratedDeriv 1 hcd).mono hξ_sub)
    (by
      rw [← iteratedDeriv_one]
      exact (differentiableOn_Ioo_iteratedDeriv 1 hcd).mono (Set.Ioo_subset_Icc_self.trans hξ_sub))
  refine ⟨c, hξ_sub ⟨hc.1.le, hc.2.le⟩, ?_⟩
  rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hslope1
  rw [show ξ + 1 - ξ = 1 by ring, div_one, show deriv (deriv g) c = iteratedDeriv 2 g c by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]] at hslope2
  rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]; linarith

private lemma second_diff_mono_pair {M N : ℕ} {Δ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hstep_lo : ∀ n ∈ Finset.Ico (M + 1) (N - 1), lam2 ≤ Δ (n + 1) - Δ n)
    (hstep_hi : ∀ n ∈ Finset.Ico (M + 1) (N - 1), Δ (n + 1) - Δ n ≤ U2) :
    ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N, n₁ ≤ n₂ →
      Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂ ∧
        Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2 := fun n₁ hn₁ n₂ hn₂ hle ↦ by
  rw [Finset.mem_Ico] at hn₁ hn₂; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have htele : Δ (n₁ + d) - Δ n₁ = ∑ j ∈ Finset.range d, (Δ (n₁ + j + 1) - Δ (n₁ + j)) := by
    simpa [Nat.add_assoc] using (Finset.sum_range_sub (fun j ↦ Δ (n₁ + j)) d).symm
  have hlo : (d : ℝ) * lam2 ≤ ∑ j ∈ Finset.range d, (Δ (n₁ + j + 1) - Δ (n₁ + j)) := by
    rw [show (d : ℝ) * lam2 = ∑ _j ∈ Finset.range d, lam2 by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun j hj ↦ hstep_lo (n₁ + j)
      (Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
  have hhi : ∑ j ∈ Finset.range d, (Δ (n₁ + j + 1) - Δ (n₁ + j)) ≤ (d : ℝ) * U2 := by
    rw [show (d : ℝ) * U2 = ∑ _j ∈ Finset.range d, U2 by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun j hj ↦ hstep_hi (n₁ + j)
      (Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
  rw [Nat.add_sub_cancel_left]; exact ⟨by linarith, by linarith⟩

private lemma second_diff_partition_Ico {M N : ℕ} {Δ : ℕ → ℝ} {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_q : θ ≤ 1 / 4)
    (hk_range : ∀ n ∈ Finset.Ico (M + 1) N,
      (⌊Δ (M + 1)⌋ : ℝ) ≤ Δ n ∧ Δ n ≤ ((⌊Δ (N - 1)⌋ + 1 : ℤ) : ℝ)) :
    let Ks := Finset.Icc ⌊Δ (M + 1)⌋ (⌊Δ (N - 1)⌋ + 1)
    let Bset : ℤ → Finset ℕ := fun k ↦
      (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) - θ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + θ)
    let Gopen : ℤ → Finset ℕ := fun k ↦
      (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
    (∀ k₁' k₂' : ℤ, Disjoint (Bset k₁') (Gopen k₂')) ∧
      (Ks : Set ℤ).PairwiseDisjoint Bset ∧ (Ks : Set ℤ).PairwiseDisjoint Gopen ∧
      Finset.Ico (M + 1) N = Ks.biUnion Bset ∪ Ks.biUnion Gopen := by
  intro Ks Bset Gopen
  refine ⟨fun k₁' k₂' ↦ Finset.disjoint_left.mpr fun n hnB hnG ↦ ?_,
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun n hna hnb ↦ ?_,
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun n hna hnb ↦ ?_, ?_⟩
  · simp only [Bset, Gopen, Finset.mem_filter] at hnB hnG
    rcases lt_or_ge k₁' (k₂' + 1) with hlt | hge
    · have h1 : (k₁' : ℝ) ≤ k₂' := by exact_mod_cast Int.le_of_lt_add_one hlt
      linarith [hnB.2.2, hnG.2.1]
    · have h1 : (k₂' : ℝ) + 1 ≤ k₁' := by exact_mod_cast hge
      linarith [hnB.2.1, hnG.2.2]
  · simp only [Bset, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
      linarith [hna.2.2, hnb.2.1, hθ_q]
    · have h1 : (b : ℝ) + 1 ≤ a := by exact_mod_cast hgt
      linarith [hna.2.1, hnb.2.2, hθ_q]
  · simp only [Gopen, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
      linarith [hna.2.2, hnb.2.1, hθ_pos]
    · have h1 : (b : ℝ) + 1 ≤ a := by exact_mod_cast hgt
      linarith [hna.2.1, hnb.2.2, hθ_pos]
  · ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Bset, Gopen, Finset.mem_filter, Ks,
      Finset.mem_Icc]
    refine ⟨fun hn ↦ ?_, by rintro (⟨_, _, hn, _⟩ | ⟨_, _, hn, _⟩) <;> exact hn⟩
    obtain ⟨hlo, hhi⟩ := hk_range n hn; set m : ℤ := ⌊Δ n⌋
    have hm_le : (m : ℝ) ≤ Δ n := Int.floor_le (Δ n)
    have hm_gt : Δ n < (m : ℝ) + 1 := Int.lt_floor_add_one (Δ n)
    have hm_k₀ : ⌊Δ (M + 1)⌋ ≤ m := by
      by_contra! hlt; have h1 : (m : ℝ) + 1 ≤ ⌊Δ (M + 1)⌋ := by exact_mod_cast hlt
      linarith
    have hm_k₁ : m ≤ ⌊Δ (N - 1)⌋ + 1 := Int.floor_le_iff.mpr (by linarith)
    by_cases hleft : Δ n ≤ (m : ℝ) + θ
    · exact Or.inl ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, hleft⟩⟩
    · by_cases hright : (m : ℝ) + 1 - θ ≤ Δ n
      · have hm1_k₁ : m + 1 ≤ ⌊Δ (N - 1)⌋ + 1 := by
          by_contra! hgt
          have h1 : ((⌊Δ (N - 1)⌋ + 1 : ℤ) : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast hgt
          linarith [hθ_q]
        exact Or.inl ⟨m + 1, ⟨by omega, hm1_k₁⟩, hn,
          ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · exact Or.inr ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, by linarith⟩⟩

private lemma second_diff_good_sum_bound {M N : ℕ} {φ Δ : ℕ → ℝ} {θ lam2 : ℝ}
    (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2) (hlam2 : 0 < lam2)
    (hΔ_def : ∀ n, Δ n = φ (n + 1) - φ n)
    (hmono_pair : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N, n₁ ≤ n₂ →
      Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂) (k : ℤ) :
    ‖∑ n ∈ (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ),
        stdExp (φ n)‖ ≤ 1 + 1 / θ := by
  set G := (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
  have hmono_Δ : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
      n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    linarith [hmono_pair n₁ hn₁ n₂ hn₂ hle,
      show (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * lam2 by positivity]
  by_cases hne : G.Nonempty
  · let u₀ := G.min' hne; let u := u₀ - 1; let v := G.max' hne
    have hu₀_mem := Finset.min'_mem G hne; have hv_mem := Finset.max'_mem G hne
    have hu₀_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀_mem).1
    have hv_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hv_mem).1
    have hu₀_bd := (Finset.mem_filter.mp hu₀_mem).2; have hv_bd := (Finset.mem_filter.mp hv_mem).2
    have hG_eq : G = Finset.Ioc u v := by
      ext n; refine ⟨fun hn ↦ Finset.mem_Ioc.mpr
        ⟨by have := Finset.min'_le G n hn; omega, Finset.le_max' G n hn⟩, fun hn ↦ ?_⟩
      rw [Finset.mem_Ioc] at hn
      have hn_Ico : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      exact Finset.mem_filter.mpr ⟨hn_Ico,
        lt_of_lt_of_le hu₀_bd.1 (hmono_Δ u₀ (Finset.mem_Ico.mpr hu₀_Ico) n hn_Ico (by omega)),
        lt_of_le_of_lt (hmono_Δ n hn_Ico v (Finset.mem_Ico.mpr hv_Ico) hn.2) hv_bd.2⟩
    rw [hG_eq]
    refine norm_sum_Ioc_stdExp_le_kusminLandau (k := k) hθ_pos hθ_half (fun n hn ↦ ?_) (Or.inl ?_)
    · rw [Finset.mem_Ico] at hn
      have hn_bd := (Finset.mem_filter.mp (by rw [hG_eq, Finset.mem_Ioc]; omega : n ∈ G)).2
      rw [← hΔ_def n]; exact ⟨hn_bd.1.le, hn_bd.2.le⟩
    · intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂; rw [← hΔ_def n₁, ← hΔ_def n₂]
      exact hmono_Δ n₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        n₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity

private lemma norm_sum_stdExp_inc_second_deriv {M N : ℕ} {φ Δ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam2 : 0 < lam2) (hU2_lt : U2 < Real.sqrt lam2)
    (hΔ_def : ∀ n, Δ n = φ (n + 1) - φ n)
    (hstep_lo : ∀ n ∈ Finset.Ico (M + 1) (N - 1), lam2 ≤ Δ (n + 1) - Δ n)
    (hstep_hi : ∀ n ∈ Finset.Ico (M + 1) (N - 1), Δ (n + 1) - Δ n ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
  have hsqrt_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  set θ : ℝ := min (1 / 4) (Real.sqrt lam2 / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_quarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_half : θ ≤ 1 / 2 := hθ_quarter.trans (by norm_num)
  have hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam2 := by
    linarith [min_le_right (1 / 4) (Real.sqrt lam2 / 2)]
  have hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt lam2 := by
    rcases le_total (1 / 4) (Real.sqrt lam2 / 2) with hle | hle
    · rw [show θ = 1 / 4 from min_eq_left hle]
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt lam2 by positivity]
    · rw [show θ = Real.sqrt lam2 / 2 from min_eq_right hle,
        show 1 / (Real.sqrt lam2 / 2) = 2 / Real.sqrt lam2 by field_simp [hsqrt_pos.ne']]; linarith
  have hmono_pair := second_diff_mono_pair hstep_lo hstep_hi
  have hlam2_le_U2 : lam2 ≤ U2 := by
    have hmem := Finset.mem_Ico.mpr ⟨le_rfl, show M + 1 < N - 1 by omega⟩
    linarith [hstep_lo (M + 1) hmem, hstep_hi (M + 1) hmem]
  have hsqrt_lt_one : Real.sqrt lam2 < 1 := lt_of_mul_lt_mul_right
    (by rw [Real.mul_self_sqrt hlam2.le, one_mul]; exact hlam2_le_U2.trans_lt hU2_lt) hsqrt_pos.le
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam2 := (one_le_div hsqrt_pos).mpr hsqrt_lt_one.le
  set k₀ : ℤ := ⌊Δ (M + 1)⌋; set k₁ : ℤ := ⌊Δ (N - 1)⌋ + 1
  have hk_range : ∀ n ∈ Finset.Ico (M + 1) N, (k₀ : ℝ) ≤ Δ n ∧ Δ n ≤ (k₁ : ℝ) := fun n hn ↦ by
    have hM_mem := Finset.mem_Ico.mpr ⟨le_rfl, show M + 1 < N by omega⟩
    have hN_mem := Finset.mem_Ico.mpr ⟨show M + 1 ≤ N - 1 by omega, show N - 1 < N by omega⟩
    rw [Finset.mem_Ico] at hn
    have h1 := (hmono_pair (M + 1) hM_mem n (Finset.mem_Ico.mpr hn) hn.1).1
    have h2 := (hmono_pair n (Finset.mem_Ico.mpr hn) (N - 1) hN_mem (by omega)).1
    exact ⟨(Int.floor_le (Δ (M + 1))).trans
        (by linarith [show (0 : ℝ) ≤ ((n - (M + 1) : ℕ) : ℝ) * lam2 by positivity]),
      (by linarith [show (0 : ℝ) ≤ ((N - 1 - n : ℕ) : ℝ) * lam2 by positivity] :
        Δ n ≤ Δ (N - 1)).trans (by push_cast [k₁]; linarith [Int.lt_floor_add_one (Δ (N - 1))])⟩
  have hk_span : ((k₁ - k₀ : ℤ) : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 2 := by
    have hdiff := (hmono_pair (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) (N - 1)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega)).2
    have hlen : ((N - 1 - (M + 1) : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
      exact_mod_cast (show N - 1 - (M + 1) ≤ N - M by omega)
    have hk0_gt : Δ (M + 1) - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
    have hk1_le : (k₁ : ℝ) ≤ Δ (N - 1) + 1 := by
      dsimp [k₁]; push_cast; linarith [Int.floor_le (Δ (N - 1))]
    push_cast; nlinarith [lt_of_lt_of_le hlam2 hlam2_le_U2]
  obtain ⟨hdisj_BG, hdisj_B, hdisj_G, hpart⟩ := second_diff_partition_Ico hθ_pos hθ_quarter hk_range
  set Ks : Finset ℤ := Finset.Icc k₀ k₁
  set Bset : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) - θ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + θ)
  set Gopen : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
  have hB_card : ∀ k ∈ Ks, ((Bset k).card : ℝ) ≤ 2 * θ / lam2 + 1 := fun k _ ↦ by
    by_cases hne : (Bset k).Nonempty
    · set u := (Bset k).min' hne; set v := (Bset k).max' hne
      have hu_mem := Finset.min'_mem (Bset k) hne; have hv_mem := Finset.max'_mem (Bset k) hne
      have huv : u ≤ v := Finset.min'_le (Bset k) _ hv_mem
      have hcard_le : ((Bset k).card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
        have h1 : (Bset k).card ≤ v + 1 - u := (Finset.card_le_card fun n hn ↦
          Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩).trans
          (by rw [Nat.card_Icc])
        exact_mod_cast h1.trans_eq (by omega)
      simp only [Bset, Finset.mem_filter] at hu_mem hv_mem
      have hstep := (hmono_pair u hu_mem.1 v hv_mem.1 huv).1
      linarith [(le_div_iff₀ hlam2).mpr (by linarith [hu_mem.2.1, hv_mem.2.2] :
        ((v - u : ℕ) : ℝ) * lam2 ≤ 2 * θ)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hdisj_union : Disjoint (Ks.biUnion Bset) (Ks.biUnion Gopen) := by
    rw [Finset.disjoint_biUnion_left]; intro k₁' _
    rw [Finset.disjoint_biUnion_right]; intro k₂' _; exact hdisj_BG k₁' k₂'
  rw [show Finset.Ioc M N = insert N (Finset.Ico (M + 1) N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), hpart, Finset.sum_union hdisj_union,
    Finset.sum_biUnion hdisj_B, Finset.sum_biUnion hdisj_G]
  have h2θ_lam : 2 * θ / lam2 ≤ 1 / Real.sqrt lam2 := by
    rw [div_le_div_iff₀ hlam2 hsqrt_pos, one_mul, show 2 * θ * Real.sqrt lam2 ≤ lam2 ↔
      2 * θ * Real.sqrt lam2 ≤ Real.sqrt lam2 * Real.sqrt lam2 by rw [Real.mul_self_sqrt hlam2.le]]
    exact mul_le_mul_of_nonneg_right hθ_le_sqrt hsqrt_pos.le
  have hB_norm : ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) := by
    calc ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖
        ≤ ∑ k ∈ Ks, ((Bset k).card : ℝ) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans_eq (by simp))
      _ ≤ ∑ _k ∈ Ks, (1 / Real.sqrt lam2 + 1) :=
          Finset.sum_le_sum fun k hk ↦ by linarith [hB_card k hk]
      _ = (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG_norm : ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) := by
    calc ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖
        ≤ ∑ _k ∈ Ks, (5 + 2 / Real.sqrt lam2) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (second_diff_good_sum_bound hθ_pos hθ_half hlam2 hΔ_def
            (fun a ha b hb h ↦ (hmono_pair a ha b hb h).1) k).trans (by linarith))
      _ = (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hKs_card : (Ks.card : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 3 := by
    have hk₀_le_k₁ : k₀ ≤ k₁ := by
      have h := hk_range (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      exact_mod_cast h.1.trans h.2
    have hcard_eq : (Ks.card : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) + 1 := by
      dsimp [Ks]; rw [Int.card_Icc k₀ k₁]
      have hcastR : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (a := k₁ + 1 - k₀) (by omega)
      rw [hcastR]; push_cast; ring
    linarith
  have hfactor_le : 6 + 3 / Real.sqrt lam2 ≤ 9 / Real.sqrt lam2 := by
    have h6 : 6 ≤ 6 / Real.sqrt lam2 :=
      (le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt).trans_eq (by ring)
    linarith [show 6 / Real.sqrt lam2 + 3 / Real.sqrt lam2 = 9 / Real.sqrt lam2 by ring]
  have htri1 := norm_add_le (stdExp (φ N))
    ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) + ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  have htri2 := norm_add_le (∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n))
    (∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  rw [norm_stdExp] at htri1
  have hsum_BG : ‖stdExp (φ N) + ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) +
        ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))‖ ≤ 1 + (Ks.card : ℝ) * (9 / Real.sqrt lam2) := by
    have h1 : (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) +
        (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) = (Ks.card : ℝ) * (6 + 3 / Real.sqrt lam2) := by
      ring
    have h2 := mul_le_mul_of_nonneg_left hfactor_le (Nat.cast_nonneg Ks.card)
    linarith
  have h2 : (Ks.card : ℝ) * (9 / Real.sqrt lam2) ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 := by
    have hm := mul_le_mul_of_nonneg_right hKs_card (by positivity : 0 ≤ 9 / Real.sqrt lam2)
    linarith [show (((N - M : ℕ) : ℝ) * U2 + 3) * (9 / Real.sqrt lam2) =
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 by ring]
  have hsum28 : 1 / Real.sqrt lam2 + 27 / Real.sqrt lam2 = 28 / Real.sqrt lam2 := by ring
  linarith

/-- **Van der Corput's second-derivative test** ($k = 2$, without any lower bound on $g'$). -/
theorem norm_sum_Ioc_stdExp_le_second_deriv {M N : ℕ} {g : ℝ → ℝ} {c₂ lam₂ : ℝ}
    (hMN : M ≤ N) (hc₂ : 1 ≤ c₂) (hlam₂ : 0 < lam₂)
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ)))
    (hd₂ : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ),
      lam₂ ≤ |iteratedDeriv 2 g x| ∧ |iteratedDeriv 2 g x| ≤ c₂ * lam₂) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
      (9 * c₂ + 30) * (((N - M : ℕ) : ℝ) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-(1 / 2 : ℝ))) := by
  have hC_pos : 0 < 9 * c₂ + 30 := by linarith
  have hsqrt_pos : 0 < Real.sqrt lam₂ := Real.sqrt_pos.mpr hlam₂
  have hlam₂_half : lam₂ ^ (1 / 2 : ℝ) = Real.sqrt lam₂ := (Real.sqrt_eq_rpow lam₂).symm
  have hlam₂_nhalf : lam₂ ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt lam₂ := by
    rw [Real.rpow_neg hlam₂.le, ← Real.sqrt_eq_rpow, one_div]
  by_cases hMN2 : N ≤ M + 2
  · rcases hMN.eq_or_lt with rfl | hlt
    · simp only [Finset.Ioc_self, Finset.sum_empty, norm_zero]; positivity
    have hle2 : ((N - M : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show N - M ≤ 2 by omega)
    have hcard : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤ 2 :=
      ((norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])).trans hle2
    have hNM_ge1 : (1 : ℝ) ≤ ((N - M : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - M by omega)
    have hsum_ge1 : 1 ≤ ((N - M : ℕ) : ℝ) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-(1 / 2 : ℝ)) := by
      rcases le_or_gt 1 lam₂ with h1 | h1
      · have hA : 1 ≤ ((N - M : ℕ) : ℝ) * lam₂ ^ (1 / 2 : ℝ) :=
          one_le_mul_of_one_le_of_one_le hNM_ge1 (Real.one_le_rpow h1 (by norm_num))
        linarith [Real.rpow_nonneg hlam₂.le (-(1 / 2 : ℝ))]
      · rw [hlam₂_nhalf]
        have hsq : Real.sqrt lam₂ ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        linarith [(one_le_div hsqrt_pos).mpr hsq,
          show 0 ≤ ((N - M : ℕ) : ℝ) * lam₂ ^ (1 / 2 : ℝ) by positivity]
    nlinarith
  push Not at hMN2
  by_cases hbig : Real.sqrt lam₂ ≤ c₂ * lam₂
  · have hratio : 1 ≤ c₂ * lam₂ ^ (1 / 2 : ℝ) := by
      rw [hlam₂_half, show c₂ * Real.sqrt lam₂ = (c₂ * lam₂) / Real.sqrt lam₂ by
        field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hlam₂.le]]
      exact (one_le_div hsqrt_pos).mpr hbig
    have htriv : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
        ((N - M : ℕ) : ℝ) * (c₂ * lam₂ ^ (1 / 2 : ℝ)) :=
      ((norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) hratio)
    nlinarith [show 0 ≤ ((N - M : ℕ) : ℝ) * lam₂ ^ (1 / 2 : ℝ) by positivity,
      Real.rpow_nonneg hlam₂.le (-(1 / 2 : ℝ))]
  push Not at hbig
  have hsign := const_sign_of_continuousOn_Ioo_ne_zero (continuousOn_Ioo_iteratedDeriv 2 hcd)
    (fun x hx h0 ↦ by have hlo := (hd₂ x hx).1; rw [h0, abs_zero] at hlo; linarith)
  wlog hpos : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), 0 < iteratedDeriv 2 g x generalizing g
  · rcases hsign with hpos' | hneg; · exact False.elim (hpos hpos')
    have hneg_cd : ContDiffOn ℝ ⊤ (-g) (Set.Icc (M : ℝ) (N : ℝ)) := hcd.neg
    have hneg_d2 : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ),
        lam₂ ≤ |iteratedDeriv 2 (-g) x| ∧ |iteratedDeriv 2 (-g) x| ≤ c₂ * lam₂ := fun x hx ↦ by
      rw [iteratedDeriv_neg, abs_neg]; exact hd₂ x hx
    have hneg_sign := const_sign_of_continuousOn_Ioo_ne_zero
      (continuousOn_Ioo_iteratedDeriv 2 hneg_cd)
      (fun x hx h0 ↦ by have hlo := (hneg_d2 x hx).1; rw [h0, abs_zero] at hlo; linarith)
    have hneg_pos : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), 0 < iteratedDeriv 2 (-g) x := fun x hx ↦ by
      rw [iteratedDeriv_neg]; exact neg_pos.mpr (hneg x hx)
    have hnorm_eq : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ =
        ‖∑ n ∈ Finset.Ioc M N, stdExp ((-g) n)‖ := by
      rw [← norm_star, star_sum]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ star_stdExp (g n)
    rw [hnorm_eq]; exact this hneg_cd hneg_d2 hneg_sign hneg_pos
  have hbound := norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ g n)
    (Δ := fun n ↦ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) hMN2 hlam₂ hbig (fun _ ↦ rfl)
    (fun m hm ↦ by
      obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm hcd
      have h := hd₂ c hc; rw [abs_of_pos (hpos c hc)] at h; linarith)
    (fun m hm ↦ by
      obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm hcd
      have h := hd₂ c hc; rw [abs_of_pos (hpos c hc)] at h; linarith)
  have hrew : 9 * ((N - M : ℕ) : ℝ) * (c₂ * lam₂) / Real.sqrt lam₂ + 28 / Real.sqrt lam₂ =
      (9 * c₂) * (((N - M : ℕ) : ℝ) * lam₂ ^ (1 / 2 : ℝ)) + 28 * lam₂ ^ (-(1 / 2 : ℝ)) := by
    rw [hlam₂_half, hlam₂_nhalf]
    have hdiv : lam₂ / Real.sqrt lam₂ = Real.sqrt lam₂ := by
      field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hlam₂.le]
    calc 9 * ((N - M : ℕ) : ℝ) * (c₂ * lam₂) / Real.sqrt lam₂ + 28 / Real.sqrt lam₂
        = (9 * c₂) * (((N - M : ℕ) : ℝ) * (lam₂ / Real.sqrt lam₂)) +
            28 * (1 / Real.sqrt lam₂) := by ring
      _ = _ := by rw [hdiv]
  rw [hrew] at hbound
  nlinarith [show 0 ≤ ((N - M : ℕ) : ℝ) * lam₂ ^ (1 / 2 : ℝ) by positivity,
    Real.rpow_nonneg hlam₂.le (-(1 / 2 : ℝ))]

end SecondDeriv

/-! ### Weyl--van der Corput differencing and derivative transfer -/

section DifferencingTransfer

/-- Weyl--van der Corput differencing inequality on $(M, N]$ for `CircleMethod.stdExp`. -/
theorem norm_sum_Ioc_stdExp_sq_le_differencing {M N H : ℕ} (f : ℝ → ℝ) (hH : 1 ≤ H) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ^ 2 ≤
      (((N - M : ℕ) : ℝ) + H) / H * (((N - M : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ioc (M + h) N, stdExp (f (n : ℝ) - f ((n : ℝ) - h))‖) := by
  have hvdc := norm_sum_Ioc_nat_sq_le_weylVanDerCorput (M₁ := M) (M₂ := N)
    (ξ := fun m ↦ stdExp (f m)) hH
  have hdiag : ∑ m ∈ Finset.Ioc M N, ‖stdExp (f (m : ℝ))‖ ^ 2 = ((N - M : ℕ) : ℝ) := by
    simp [Nat.card_Ioc]
  have hshift_eq : ∀ h ∈ Finset.Ico 1 H,
      ∑ m ∈ Finset.Ioc M (N - h), stdExp (f ((m + h : ℕ) : ℝ)) * star (stdExp (f (m : ℝ))) =
        ∑ n ∈ Finset.Ioc (M + h) N, stdExp (f (n : ℝ) - f ((n : ℝ) - h)) := fun h _ ↦ by
    refine Finset.sum_bij (fun m _ ↦ m + h) (fun m hm ↦ by rw [Finset.mem_Ioc] at hm ⊢; omega)
      (fun _ _ _ _ heq ↦ by omega) (fun n hn ↦ ?_) (fun m _ ↦ ?_)
    · rw [Finset.mem_Ioc] at hn; exact ⟨n - h, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [star_stdExp, ← stdExp_add, Nat.cast_add, add_sub_cancel_right, ← sub_eq_add_neg]
  have hoff_le : ∑ h ∈ Finset.Ico 1 H, (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M (N - h),
        stdExp (f ((m + h : ℕ) : ℝ)) * star (stdExp (f (m : ℝ)))).re ≤
      ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ioc (M + h) N, stdExp (f (n : ℝ) - f ((n : ℝ) - h))‖ :=
    Finset.sum_le_sum fun h hh ↦ by
      rw [hshift_eq h hh]
      have hcoeff_nn : 0 ≤ 1 - (h : ℝ) / H := sub_nonneg.mpr
        ((div_le_one (by exact_mod_cast hH)).mpr (by exact_mod_cast (Finset.mem_Ico.mp hh).2.le))
      exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hcoeff_nn).trans
        (mul_le_of_le_one_left (norm_nonneg _)
          (by linarith [show (0 : ℝ) ≤ (h : ℝ) / H by positivity]))
  rw [hdiag] at hvdc
  calc ‖∑ n ∈ Finset.Ioc M N, stdExp (f n)‖ ^ 2
      ≤ (((N - M : ℕ) + H : ℝ) / H) * ((N - M : ℕ) : ℝ) +
          (2 * ((N - M : ℕ) + H : ℝ) / H) * ∑ h ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc (M + h) N, stdExp (f (n : ℝ) - f ((n : ℝ) - h))‖ := by
          linarith [mul_le_mul_of_nonneg_left hoff_le
            (show 0 ≤ 2 * ((N - M : ℕ) + H : ℝ) / H by positivity)]
    _ = _ := by ring

/-- **Derivative transfer lemma**: if $h > 0$ and $\lambda \le |f^{(k+1)}| \le c\lambda$ on
$(a, b)$, then $h\lambda \le |\partial_x^k(f(x) - f(x - h))| \le c h\lambda$ on $(a + h, b)$. -/
theorem iteratedDeriv_sub_shift_bound {k : ℕ} {a b h lam c : ℝ} {f : ℝ → ℝ}
    (hh : 0 < h) (hcd : ContDiffOn ℝ ⊤ f (Set.Icc a b))
    (hbd : ∀ x ∈ Set.Ioo a b,
      lam ≤ |iteratedDeriv (k + 1) f x| ∧ |iteratedDeriv (k + 1) f x| ≤ c * lam) :
    ContDiffOn ℝ ⊤ (fun x ↦ f x - f (x - h)) (Set.Icc (a + h) b) ∧
      ∀ x ∈ Set.Ioo (a + h) b,
        h * lam ≤ |iteratedDeriv k (fun y ↦ f y - f (y - h)) x| ∧
          |iteratedDeriv k (fun y ↦ f y - f (y - h)) x| ≤ c * (h * lam) := by
  refine ⟨(hcd.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).sub
      (hcd.comp (contDiff_id.sub contDiff_const).contDiffOn
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩), fun x hx ↦ ?_⟩
  have hx_Ioo : x ∈ Set.Ioo a b := ⟨by linarith [hx.1], hx.2⟩
  have hxh_Ioo : x - h ∈ Set.Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx_cd : ContDiffAt ℝ ⊤ f x := hcd.contDiffAt (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)
  have hxh_cd : ContDiffAt ℝ ⊤ (fun y ↦ f (y - h)) x :=
    (hcd.contDiffAt (Icc_mem_nhds hxh_Ioo.1 hxh_Ioo.2)).comp x (contDiffAt_id.sub contDiffAt_const)
  have hsub_eq : iteratedDeriv k (fun y ↦ f y - f (y - h)) x =
      iteratedDeriv k f x - iteratedDeriv k f (x - h) := by
    rw [iteratedDeriv_fun_sub (hx_cd.of_le le_top) (hxh_cd.of_le le_top),
      iteratedDeriv_comp_sub_const]
  have hsub_Ioo : Set.Icc (x - h) x ⊆ Set.Ioo a b := fun t ht ↦
    ⟨lt_of_lt_of_le hxh_Ioo.1 ht.1, lt_of_le_of_lt ht.2 hx_Ioo.2⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv k f) (by linarith : x - h < x)
    ((continuousOn_Ioo_iteratedDeriv k hcd).mono hsub_Ioo)
    ((differentiableOn_Ioo_iteratedDeriv k hcd).mono (Set.Ioo_subset_Icc_self.trans hsub_Ioo))
  have hmvt : iteratedDeriv k (fun y ↦ f y - f (y - h)) x = h * iteratedDeriv (k + 1) f ξ := by
    rw [hsub_eq, ← show deriv (iteratedDeriv k f) ξ = iteratedDeriv (k + 1) f ξ by
      rw [iteratedDeriv_succ], hslope, show x - (x - h) = h by ring]; field_simp [hh.ne']
  rw [hmvt, abs_mul, abs_of_pos hh]
  obtain ⟨hlo, hhi⟩ := hbd ξ (hsub_Ioo ⟨hξ.1.le, hξ.2.le⟩)
  exact ⟨mul_le_mul_of_nonneg_left hlo hh.le,
    (mul_le_mul_of_nonneg_left hhi hh.le).trans_eq (by ring)⟩

end DifferencingTransfer

/-! ### Van der Corput's $k$-th derivative test ($k \ge 2$) -/

section KthDeriv

private lemma sum_Ico_rpow_neg_le {K : ℕ} (hK : 2 ≤ K) (H : ℕ) :
    ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ (-1 / (K : ℝ)) ≤ 2 * (H : ℝ) ^ (1 - 1 / (K : ℝ)) := by
  set α : ℝ := 1 / (K : ℝ)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_half : α ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hK)
  have h1α_pos : 0 < 1 - α := by linarith
  have hterm : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (-α) ≤ 2 * ((n : ℝ) ^ (1 - α) - ((n - 1 : ℕ) : ℝ) ^ (1 - α)) := fun n hn ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr h1α_pos.le)).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ (1 - α)) ((1 - α) * t ^ (-α)) t := fun t ht ↦ by
      simpa [show 1 - α - 1 = -α by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - α)
          (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg _) ht.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
      (fun t ↦ (1 - α) * t ^ (-α)) (by exact_mod_cast (by omega : n - 1 < n)) hcont hderiv
    rw [show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub hn]; ring, div_one] at hslope
    have hξ_pos : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg _) hξ.1
    calc (n : ℝ) ^ (-α) ≤ ξ ^ (-α) := Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
      _ = 2 * ((1 / 2) * ξ ^ (-α)) := by ring
      _ ≤ 2 * ((1 - α) * ξ ^ (-α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
            (Real.rpow_pos_of_pos hξ_pos _).le) zero_le_two
      _ = 2 * ((n : ℝ) ^ (1 - α) - ((n - 1 : ℕ) : ℝ) ^ (1 - α)) := by rw [← hslope]
  by_cases hH0 : H ≤ 1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg H) _)
  push Not at hH0
  have hsum_le : ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ (-α) ≤
      2 * ∑ h ∈ Finset.Ico 1 H, ((h : ℝ) ^ (1 - α) - ((h - 1 : ℕ) : ℝ) ^ (1 - α)) :=
    (Finset.sum_le_sum fun h hh ↦ hterm h (Finset.mem_Ico.mp hh).1).trans_eq
      (Finset.mul_sum _ _ _).symm
  have htele : ∑ h ∈ Finset.Ico 1 H, ((h : ℝ) ^ (1 - α) - ((h - 1 : ℕ) : ℝ) ^ (1 - α)) =
      ((H - 1 : ℕ) : ℝ) ^ (1 - α) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub := Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (1 - α)) (H - 1)
    simp only [Nat.cast_zero, Real.zero_rpow h1α_pos.ne', sub_zero] at hsub
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsub
    rw [Nat.add_comm 1 j, Nat.add_sub_cancel j 1]
  rw [htele] at hsum_le
  have hle : H - 1 ≤ H := Nat.sub_le H 1
  have hres := hsum_le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) h1α_pos.le) zero_le_two)
  simpa only [α, ← neg_div] using hres

private lemma kth_deriv_small_range_bound {k : ℕ} (hk : 2 ≤ k) {M N : ℕ} {g : ℝ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hL_lt : ((N - M : ℕ) : ℝ) ≤ 2 * lam ^ (-1 / ((2 ^ k - 1 : ℕ) : ℝ))) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
      2 * (((N - M : ℕ) : ℝ) ^ (1 - 1 / ((2 ^ (k - 1) : ℕ) : ℝ)) *
        lam ^ (-1 / ((2 ^ (k + 1) - 2 : ℕ) : ℝ))) := by
  set L : ℝ := ((N - M : ℕ) : ℝ)
  have htriv : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤ L :=
    (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc, L])
  rcases Nat.eq_zero_or_pos (N - M) with h0 | hpos
  · have : L = 0 := by simp [L, h0]
    rw [this] at htriv; exact htriv.trans (by positivity)
  have hL_pos : 0 < L := by dsimp [L]; exact_mod_cast hpos
  set R' : ℕ := 2 ^ (k - 1); set K' : ℕ := 2 ^ (k + 1) - 2
  have hR'_ge2 : (2 : ℝ) ≤ R' := by
    have hk1 : 1 ≤ k - 1 := by omega
    exact_mod_cast (show 2 ≤ R' by simpa using Nat.pow_le_pow_right two_pos hk1)
  have hK'_eq : (K' : ℝ) = 2 * ((2 ^ k - 1 : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos (by omega : 1 ≤ k)
    exact_mod_cast (by dsimp [K']; rw [pow_succ]; omega : K' = 2 * (2 ^ k - 1))
  have hexp_le : 1 / (((2 ^ k - 1 : ℕ) : ℝ) * (R' : ℝ)) ≤ 1 / (K' : ℝ) := by
    have h2k_pos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := by
      have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos (by omega : 1 ≤ k)
      exact_mod_cast (by omega : 0 < 2 ^ k - 1)
    rw [hK'_eq]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hL_rpow : L ^ (1 / (R' : ℝ)) ≤ 2 * lam ^ (-1 / (K' : ℝ)) := by
    set X₀ := lam ^ (-1 / ((2 ^ k - 1 : ℕ) : ℝ))
    have h1 := (Real.rpow_le_rpow hL_pos.le hL_lt (by positivity : 0 ≤ 1 / (R' : ℝ))).trans_eq
      (Real.mul_rpow zero_le_two (Real.rpow_nonneg hlam.le _))
    have h2 : (2 : ℝ) ^ (1 / (R' : ℝ)) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
      (div_le_one_of_le₀ (by linarith) (by positivity))).trans_eq (Real.rpow_one 2)
    have hX₀ : X₀ ^ (1 / (R' : ℝ)) = lam ^ (-1 / (((2 ^ k - 1 : ℕ) : ℝ) * (R' : ℝ))) := by
      dsimp [X₀]; rw [← Real.rpow_mul hlam.le]; congr 1; ring
    have hlam_cmp : lam ^ (-1 / (((2 ^ k - 1 : ℕ) : ℝ) * (R' : ℝ))) ≤ lam ^ (-1 / (K' : ℝ)) := by
      rw [show (-1 : ℝ) / (((2 ^ k - 1 : ℕ) : ℝ) * (R' : ℝ)) =
          -(1 / (((2 ^ k - 1 : ℕ) : ℝ) * (R' : ℝ))) by ring,
        show (-1 : ℝ) / (K' : ℝ) = -(1 / (K' : ℝ)) by ring, Real.rpow_neg hlam.le,
        Real.rpow_neg hlam.le, ← Real.inv_rpow hlam.le, ← Real.inv_rpow hlam.le]
      exact Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hlam).mpr hlam1) hexp_le
    exact h1.trans (by rw [hX₀]; exact mul_le_mul h2 hlam_cmp (by positivity) zero_le_two)
  have hL_eq : L = L ^ (1 - 1 / (R' : ℝ)) * L ^ (1 / (R' : ℝ)) := by
    rw [← Real.rpow_add hL_pos, show 1 - 1 / (R' : ℝ) + 1 / (R' : ℝ) = 1 by ring, Real.rpow_one]
  refine htriv.trans ?_
  conv_lhs => rw [hL_eq]
  calc L ^ (1 - 1 / (R' : ℝ)) * L ^ (1 / (R' : ℝ))
      ≤ L ^ (1 - 1 / (R' : ℝ)) * (2 * lam ^ (-1 / (K' : ℝ))) :=
        mul_le_mul_of_nonneg_left hL_rpow (Real.rpow_nonneg hL_pos.le _)
    _ = 2 * (L ^ (1 - 1 / (R' : ℝ)) * lam ^ (-1 / (K' : ℝ))) := by ring

private lemma kth_deriv_sum_h_bound {k H : ℕ} (hk : 2 ≤ k) (hH : 1 ≤ H) {c Ck : ℝ} (hCk : 0 < Ck)
    (ih : ∀ (M N : ℕ) (g : ℝ → ℝ) (lam : ℝ),
      M ≤ N → 0 < lam → ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ)) →
      (∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ),
        lam ≤ |iteratedDeriv k g x| ∧ |iteratedDeriv k g x| ≤ c * lam) →
      ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
        Ck * (((N - M : ℕ) : ℝ) * lam ^ (1 / ((2 ^ k - 2 : ℕ) : ℝ)) +
          ((N - M : ℕ) : ℝ) ^ (1 - 1 / ((2 ^ (k - 2) : ℕ) : ℝ)) *
            lam ^ (-1 / ((2 ^ k - 2 : ℕ) : ℝ))))
    {M N : ℕ} {g : ℝ → ℝ} {lam : ℝ} (hMN : M ≤ N) (hlam : 0 < lam)
    (hH_le : H ≤ N - M) (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ)))
    (hbd : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv (k + 1) g x| ∧ |iteratedDeriv (k + 1) g x| ≤ c * lam) :
    ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ioc (M + h) N, stdExp (g (n : ℝ) - g ((n : ℝ) - h))‖ ≤
      Ck * ((N - M : ℕ) : ℝ) * (H : ℝ) * ((H : ℝ) * lam) ^ (1 / ((2 ^ k - 2 : ℕ) : ℝ)) +
        2 * Ck * ((N - M : ℕ) : ℝ) ^ (1 - 1 / ((2 ^ (k - 2) : ℕ) : ℝ)) *
          lam ^ (-1 / ((2 ^ k - 2 : ℕ) : ℝ)) * (H : ℝ) ^ (1 - 1 / ((2 ^ k - 2 : ℕ) : ℝ)) := by
  set K := 2 ^ k - 2; set R := 2 ^ (k - 2); set L : ℝ := ((N - M : ℕ) : ℝ)
  have hK_ge2 : 2 ≤ K := by
    have : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos hk
    dsimp [K]; omega
  have hR_pos : 1 ≤ R := Nat.one_le_pow _ _ two_pos
  have hsum_h : ∀ h ∈ Finset.Ico 1 H,
      ‖∑ n ∈ Finset.Ioc (M + h) N, stdExp (g (n : ℝ) - g ((n : ℝ) - h))‖ ≤
        Ck * (L * ((h : ℝ) * lam) ^ (1 / (K : ℝ)) +
          L ^ (1 - 1 / (R : ℝ)) * ((h : ℝ) * lam) ^ (-1 / (K : ℝ))) := fun h hh ↦ by
    have hMh_le_N : M + h ≤ N := by have := Finset.mem_Ico.mp hh; omega
    have hh_pos : (0 : ℝ) < h := by exact_mod_cast (Finset.mem_Ico.mp hh).1
    have htr := iteratedDeriv_sub_shift_bound (k := k) (a := (M : ℝ)) (b := (N : ℝ))
      (h := (h : ℝ)) (c := c) hh_pos hcd hbd
    have hih := ih (M + h) N (fun x ↦ g x - g (x - (h : ℝ))) ((h : ℝ) * lam) hMh_le_N
      (mul_pos hh_pos hlam) (by simpa [Nat.cast_add] using htr.1)
      (by simpa [Nat.cast_add] using htr.2)
    have hlen_le : ((N - (M + h) : ℕ) : ℝ) ≤ L := by
      dsimp [L]; exact_mod_cast (show N - (M + h) ≤ N - M by omega)
    have hexp_nn : 0 ≤ 1 - 1 / (R : ℝ) := by
      have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR_pos
      linarith [div_le_one_of_le₀ hR1 (by positivity : (0 : ℝ) ≤ R)]
    exact hih.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hlen_le (Real.rpow_nonneg (by positivity) _))
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hlen_le hexp_nn)
        (Real.rpow_nonneg (by positivity) _))) hCk.le)
  have h1 := Finset.sum_le_sum hsum_h
  have hsplit : ∑ h ∈ Finset.Ico 1 H, Ck * (L * ((h : ℝ) * lam) ^ (1 / (K : ℝ)) +
        L ^ (1 - 1 / (R : ℝ)) * ((h : ℝ) * lam) ^ (-1 / (K : ℝ))) =
      (Ck * L) * ∑ h ∈ Finset.Ico 1 H, ((h : ℝ) * lam) ^ (1 / (K : ℝ)) +
        (Ck * L ^ (1 - 1 / (R : ℝ)) * lam ^ (-1 / (K : ℝ))) *
          ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ (-1 / (K : ℝ)) := by
    calc ∑ h ∈ Finset.Ico 1 H, Ck * (L * ((h : ℝ) * lam) ^ (1 / (K : ℝ)) +
          L ^ (1 - 1 / (R : ℝ)) * ((h : ℝ) * lam) ^ (-1 / (K : ℝ)))
        = ∑ h ∈ Finset.Ico 1 H, ((Ck * L) * ((h : ℝ) * lam) ^ (1 / (K : ℝ)) +
            (Ck * L ^ (1 - 1 / (R : ℝ)) * lam ^ (-1 / (K : ℝ))) * (h : ℝ) ^ (-1 / (K : ℝ))) :=
          Finset.sum_congr rfl fun h _ ↦ by
            simp_rw [Real.mul_rpow (Nat.cast_nonneg _) hlam.le]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpart1 : ∑ h ∈ Finset.Ico 1 H, ((h : ℝ) * lam) ^ (1 / (K : ℝ)) ≤
      (H : ℝ) * ((H : ℝ) * lam) ^ (1 / (K : ℝ)) := by
    have hconst : ∑ _h ∈ Finset.Ico 1 H, ((H : ℝ) * lam) ^ (1 / (K : ℝ)) =
        ((H - 1 : ℕ) : ℝ) * ((H : ℝ) * lam) ^ (1 / (K : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact (Finset.sum_le_sum fun h hh ↦ Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hh).2.le) hlam.le)
      (by positivity)).trans (hconst.trans_le (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le H 1) (by positivity)))
  rw [hsplit] at h1
  nlinarith [mul_le_mul_of_nonneg_left hpart1 (by positivity : 0 ≤ Ck * L),
    mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_le hK_ge2 H)
      (by positivity : 0 ≤ Ck * L ^ (1 - 1 / (R : ℝ)) * lam ^ (-1 / (K : ℝ)))]

private lemma kth_deriv_step_terms_le {K K' R R' H : ℕ} {Ck L lam : ℝ}
    (hK_ge1 : (1 : ℝ) ≤ (K : ℝ)) (hK'_eq : K' = 2 * (K + 1)) (hR'_eq : R' = 2 * R)
    (hH_pos : (0 : ℝ) < H) (hL_pos : 0 < L) (hlam : 0 < lam) (hCk : 0 < Ck)
    (hH_le_X₀ : (H : ℝ) ≤ lam ^ (-1 / ((K + 1 : ℕ) : ℝ)))
    (hX₀_le_2H : lam ^ (-1 / ((K + 1 : ℕ) : ℝ)) ≤ 2 * (H : ℝ)) :
    let A := L * lam ^ (1 / (K' : ℝ))
    let B := L ^ (1 - 1 / (R' : ℝ)) * lam ^ (-1 / (K' : ℝ))
    (2 * L / H) * L ≤ 4 * A ^ 2 ∧
      (2 * L / H) * (2 * (Ck * L * (H : ℝ) * ((H : ℝ) * lam) ^ (1 / (K : ℝ)))) ≤
        4 * Ck * A ^ 2 ∧
      (2 * L / H) * (2 * (2 * Ck * L ^ (1 - 1 / (R : ℝ)) * lam ^ (-1 / (K : ℝ)) *
        (H : ℝ) ^ (1 - 1 / (K : ℝ)))) ≤ 16 * Ck * B ^ 2 := by
  intro A B
  set X₀ : ℝ := lam ^ (-1 / ((K + 1 : ℕ) : ℝ))
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hlam_sq_pos : lam ^ (1 / ((K + 1 : ℕ) : ℝ)) = (lam ^ (1 / (K' : ℝ))) ^ 2 := by
    rw [← Real.rpow_two (lam ^ (1 / (K' : ℝ))), ← Real.rpow_mul hlam.le]; congr 1
    rw [show (K' : ℝ) = 2 * ((K + 1 : ℕ) : ℝ) by exact_mod_cast hK'_eq]; field_simp
  have hlam_sq_neg : lam ^ (-1 / ((K + 1 : ℕ) : ℝ)) = (lam ^ (-1 / (K' : ℝ))) ^ 2 := by
    rw [← Real.rpow_two (lam ^ (-1 / (K' : ℝ))), ← Real.rpow_mul hlam.le]; congr 1
    rw [show (K' : ℝ) = 2 * ((K + 1 : ℕ) : ℝ) by exact_mod_cast hK'_eq]; field_simp
  have hL_sq : L ^ (2 - 1 / (R : ℝ)) = (L ^ (1 - 1 / (R' : ℝ))) ^ 2 := by
    rw [← Real.rpow_two (L ^ (1 - 1 / (R' : ℝ))), ← Real.rpow_mul hL_pos.le]; congr 1
    rw [show (R' : ℝ) = 2 * (R : ℝ) by exact_mod_cast hR'_eq]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hinvH : 1 / (H : ℝ) ≤ 2 * lam ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
      have h1 : 1 / (H : ℝ) ≤ 2 / X₀ := by rw [div_le_div_iff₀ hH_pos (by positivity)]; linarith
      have h2 : 1 / X₀ = lam ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
        dsimp [X₀]; rw [one_div, ← Real.rpow_neg hlam.le]; congr 1; ring
      linarith [show 2 / X₀ = 2 * (1 / X₀) by ring]
    calc (2 * L / H) * L = 2 * L ^ 2 * (1 / (H : ℝ)) := by ring
      _ ≤ 2 * L ^ 2 * (2 * lam ^ (1 / ((K + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hinvH (by positivity)
      _ = 4 * A ^ 2 := by rw [hlam_sq_pos]; dsimp [A]; ring
  · have hHX₀ : ((H : ℝ) * lam) ^ (1 / (K : ℝ)) ≤ lam ^ (1 / ((K + 1 : ℕ) : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right hH_le_X₀ hlam.le) (by positivity : 0 ≤ 1 / (K : ℝ))
      have h2 : X₀ * lam = lam ^ ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) := by
        dsimp [X₀]; conv_lhs => rhs; rw [← Real.rpow_one lam]
        rw [← Real.rpow_add hlam]; congr 1; rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
      rw [h2, ← Real.rpow_mul hlam.le] at h1
      exact h1.trans_eq (by congr 1; field_simp [hK_pos.ne'])
    calc _ = 4 * Ck * L ^ 2 * ((H : ℝ) * lam) ^ (1 / (K : ℝ)) := by
          field_simp [hH_pos.ne']; norm_num
      _ ≤ 4 * Ck * L ^ 2 * lam ^ (1 / ((K + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hHX₀ (by positivity)
      _ = 4 * Ck * A ^ 2 := by rw [hlam_sq_pos]; dsimp [A]; ring
  · have hH_negK : (H : ℝ) ^ (-1 / (K : ℝ)) ≤ 2 * X₀ ^ (-1 / (K : ℝ)) := by
      have h1 : (H : ℝ) ^ (-1 / (K : ℝ)) ≤ (X₀ / 2) ^ (-1 / (K : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      have h2 : (X₀ / 2) ^ (-1 / (K : ℝ)) = (2 : ℝ) ^ (1 / (K : ℝ)) * X₀ ^ (-1 / (K : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          ← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two]; ring_nf
      have h2_le : (2 : ℝ) ^ (1 / (K : ℝ)) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_le_one_of_le₀ hK_ge1 hK_pos.le)).trans_eq (Real.rpow_one 2)
      exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right h2_le (by positivity))
    have hX₀_lam_neg : X₀ ^ (-1 / (K : ℝ)) * lam ^ (-1 / (K : ℝ)) =
        lam ^ (-1 / ((K + 1 : ℕ) : ℝ)) := by
      dsimp [X₀]; rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]; congr 1
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hK_pos.ne']; ring
    have hH_split : (H : ℝ) ^ (1 - 1 / (K : ℝ)) / (H : ℝ) = (H : ℝ) ^ (-1 / (K : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (H : ℝ)]
      rw [← Real.rpow_sub hH_pos]; congr 1; ring
    have hL_comb : L * L ^ (1 - 1 / (R : ℝ)) = L ^ (2 - 1 / (R : ℝ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    have hH_lam_le : (H : ℝ) ^ (-1 / (K : ℝ)) * lam ^ (-1 / (K : ℝ)) ≤
        2 * lam ^ (-1 / ((K + 1 : ℕ) : ℝ)) :=
      (mul_le_mul_of_nonneg_right hH_negK (Real.rpow_nonneg hlam.le _)).trans_eq
        (by rw [mul_assoc, hX₀_lam_neg])
    calc _ = 8 * Ck * (L * L ^ (1 - 1 / (R : ℝ))) *
            (((H : ℝ) ^ (1 - 1 / (K : ℝ)) / H) * lam ^ (-1 / (K : ℝ))) := by ring
      _ = 8 * Ck * L ^ (2 - 1 / (R : ℝ)) * ((H : ℝ) ^ (-1 / (K : ℝ)) * lam ^ (-1 / (K : ℝ))) := by
          rw [hL_comb, hH_split]
      _ ≤ 8 * Ck * L ^ (2 - 1 / (R : ℝ)) * (2 * lam ^ (-1 / ((K + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hH_lam_le (by positivity)
      _ = 16 * Ck * B ^ 2 := by rw [hL_sq, hlam_sq_neg]; dsimp [B]; ring

private lemma norm_sum_Ioc_stdExp_le_kth_deriv_step {k : ℕ} (hk : 2 ≤ k) {c Ck : ℝ}
    (hCk : 0 < Ck)
    (ih : ∀ (M N : ℕ) (g : ℝ → ℝ) (lam : ℝ),
      M ≤ N → 0 < lam → ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ)) →
      (∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ),
        lam ≤ |iteratedDeriv k g x| ∧ |iteratedDeriv k g x| ≤ c * lam) →
      ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
        Ck * (((N - M : ℕ) : ℝ) * lam ^ (1 / ((2 ^ k - 2 : ℕ) : ℝ)) +
          ((N - M : ℕ) : ℝ) ^ (1 - 1 / ((2 ^ (k - 2) : ℕ) : ℝ)) *
            lam ^ (-1 / ((2 ^ k - 2 : ℕ) : ℝ))))
    {M N : ℕ} {g : ℝ → ℝ} {lam : ℝ} (hMN : M ≤ N) (hlam : 0 < lam)
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ)))
    (hbd : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv (k + 1) g x| ∧ |iteratedDeriv (k + 1) g x| ≤ c * lam) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
      Real.sqrt (4 + 16 * Ck) *
        (((N - M : ℕ) : ℝ) * lam ^ (1 / ((2 ^ (k + 1) - 2 : ℕ) : ℝ)) +
          ((N - M : ℕ) : ℝ) ^ (1 - 1 / ((2 ^ ((k + 1) - 2) : ℕ) : ℝ)) *
            lam ^ (-1 / ((2 ^ (k + 1) - 2 : ℕ) : ℝ))) := by
  set C' : ℝ := Real.sqrt (4 + 16 * Ck)
  have hC'_ge2 : 2 ≤ C' := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4]; exact Real.sqrt_le_sqrt (by linarith)
  set K : ℕ := 2 ^ k - 2; set K' : ℕ := 2 ^ (k + 1) - 2
  set R : ℕ := 2 ^ (k - 2); set R' : ℕ := 2 ^ ((k + 1) - 2)
  have h4 : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by dsimp [K]; omega : 0 < K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by dsimp [K]; omega : 1 ≤ K)
  have hK1_eq : K + 1 = 2 ^ k - 1 := by dsimp [K]; omega
  have hK'_eq : K' = 2 * (K + 1) := by dsimp [K', K]; rw [pow_succ]; omega
  have hR'_eq : R' = 2 * R := by
    dsimp [R', R]; rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]; ring
  set L : ℝ := ((N - M : ℕ) : ℝ); set A : ℝ := L * lam ^ (1 / (K' : ℝ))
  set B : ℝ := L ^ (1 - 1 / (R' : ℝ)) * lam ^ (-1 / (K' : ℝ))
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  rcases hMN.eq_or_lt with rfl | hMN_lt
  · simp only [Finset.Ioc_self, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg hA_nn hB_nn)
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast (show 1 ≤ N - M by omega)
  by_cases hlam1 : 1 < lam
  · have htriv : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤ L :=
      (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc, L])
    have hA_ge : L ≤ A :=
      le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hlam1.le (by positivity))
    exact htriv.trans ((by linarith : L ≤ 1 * (A + B)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hA_nn hB_nn)))
  push Not at hlam1
  set X₀ : ℝ := lam ^ (-1 / ((K + 1 : ℕ) : ℝ))
  have hX₀_ge1 : 1 ≤ X₀ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  set H : ℕ := ⌊X₀⌋₊
  have hH_ge1 : 1 ≤ H := Nat.le_floor (by simpa using hX₀_ge1)
  have hH_le_X₀ : (H : ℝ) ≤ X₀ := Nat.floor_le (by positivity)
  have hX₀_le_2H : X₀ ≤ 2 * (H : ℝ) := by
    have h1 := Nat.lt_floor_add_one X₀
    have h2 : (1 : ℝ) ≤ H := by exact_mod_cast hH_ge1
    linarith
  by_cases hH_half : (N - M) / 2 < H
  · have hL_lt_2H : L < 2 * (H : ℝ) := by
      dsimp [L]; exact_mod_cast (show N - M < 2 * H by omega)
    have hL_le_2X : ((N - M : ℕ) : ℝ) ≤ 2 * lam ^ (-1 / ((2 ^ k - 1 : ℕ) : ℝ)) := by
      rw [← hK1_eq]; exact hL_lt_2H.le.trans (mul_le_mul_of_nonneg_left hH_le_X₀ zero_le_two)
    have hsmall := kth_deriv_small_range_bound (g := g) hk hlam hlam1 hL_le_2X
    have hB_le : 2 * B ≤ C' * (A + B) := by nlinarith [hA_nn, hB_nn, hC'_ge2]
    exact hsmall.trans (by simpa only [show k - 1 = (k + 1) - 2 by omega] using hB_le)
  push Not at hH_half
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH_ge1
  have hfac_le : (L + (H : ℝ)) / H ≤ 2 * L / H := by
    have hH_le_L : (H : ℝ) ≤ L := by dsimp [L]; exact_mod_cast (show H ≤ N - M by omega)
    exact div_le_div_of_nonneg_right (by linarith) hH_pos.le
  have hsum_all := kth_deriv_sum_h_bound hk hH_ge1 hCk ih hMN hlam (by omega : H ≤ N - M) hcd hbd
  have hvdc2 : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ^ 2 ≤
      (2 * L / H) * (L + 2 * (Ck * L * (H : ℝ) * ((H : ℝ) * lam) ^ (1 / (K : ℝ)) +
        2 * Ck * L ^ (1 - 1 / (R : ℝ)) * lam ^ (-1 / (K : ℝ)) * (H : ℝ) ^ (1 - 1 / (K : ℝ)))) :=
    (norm_sum_Ioc_stdExp_sq_le_differencing g hH_ge1).trans
      ((mul_le_mul_of_nonneg_right hfac_le (add_nonneg (by positivity)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  obtain ⟨hterm0, hterm1, hterm2⟩ := kth_deriv_step_terms_le (L := L) hK_ge1 hK'_eq hR'_eq hH_pos
    (by linarith : 0 < L) hlam hCk hH_le_X₀ hX₀_le_2H
  have hsq_final : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ^ 2 ≤ (C' * (A + B)) ^ 2 := by
    have h1 : 4 * A ^ 2 + 4 * Ck * A ^ 2 + 16 * Ck * B ^ 2 ≤
        (4 + 16 * Ck) * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg A, hCk]
    have h2 : (4 + 16 * Ck) * (A ^ 2 + B ^ 2) ≤ (4 + 16 * Ck) * (A + B) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hA_nn hB_nn]) (by positivity)
    calc ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ^ 2
        ≤ (2 * L / H) * L +
            (2 * L / H) * (2 * (Ck * L * (H : ℝ) * ((H : ℝ) * lam) ^ (1 / (K : ℝ)))) +
            (2 * L / H) * (2 * (2 * Ck * L ^ (1 - 1 / (R : ℝ)) * lam ^ (-1 / (K : ℝ)) *
              (H : ℝ) ^ (1 - 1 / (K : ℝ)))) := by linarith [hvdc2]
      _ ≤ 4 * A ^ 2 + 4 * Ck * A ^ 2 + 16 * Ck * B ^ 2 := by linarith
      _ ≤ (4 + 16 * Ck) * (A + B) ^ 2 := h1.trans h2
      _ = (C' * (A + B)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  exact le_of_sq_le_sq hsq_final (mul_nonneg (by positivity) (add_nonneg hA_nn hB_nn))

/-- **Van der Corput's $k$-th derivative test** ($k \ge 2$): for every $k \ge 2$ and $c \ge 1$,
there exists $C > 0$ such that for all $M \le N$, $\lambda > 0$, and $g$ $C^\infty$ on $[M, N]$
satisfying $\lambda \le |g^{(k)}(x)| \le c \lambda$ for all $x \in (M, N)$,
$$\left|\sum_{M < n \le N} e(g(n))\right| \le C \left(
(N - M)\,\lambda^{1/(2^k - 2)} + (N - M)^{1 - 2^{-(k - 2)}} \lambda^{-1/(2^k - 2)}
\right).$$ -/
theorem norm_sum_Ioc_stdExp_le_kth_deriv {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M N : ℕ) (g : ℝ → ℝ) (lam : ℝ),
        M ≤ N → 0 < lam → ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ)) →
        (∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ),
          lam ≤ |iteratedDeriv k g x| ∧ |iteratedDeriv k g x| ≤ c * lam) →
        ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
          C * (((N - M : ℕ) : ℝ) * lam ^ (1 / ((2 ^ k - 2 : ℕ) : ℝ)) +
            ((N - M : ℕ) : ℝ) ^ (1 - 1 / ((2 ^ (k - 2) : ℕ) : ℝ)) *
              lam ^ (-1 / ((2 ^ k - 2 : ℕ) : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    refine ⟨9 * c + 30, by linarith, fun M N g lam hMN hlam hcd hbd ↦ ?_⟩
    simpa [neg_div] using norm_sum_Ioc_stdExp_le_second_deriv hMN hc hlam hcd hbd
  | succ r ih =>
    obtain ⟨Ck, hCk_pos, hCk_bd⟩ := ih (by omega)
    refine ⟨Real.sqrt (4 + 16 * Ck), Real.sqrt_pos.mpr (by linarith),
      fun M N g lam hMN hlam hcd hbd ↦ ?_⟩
    rw [show r + 1 + 2 = (r + 2) + 1 by omega] at hbd ⊢
    exact norm_sum_Ioc_stdExp_le_kth_deriv_step (by omega) hCk_pos hCk_bd hMN hlam hcd hbd

end KthDeriv

end CircleMethod
