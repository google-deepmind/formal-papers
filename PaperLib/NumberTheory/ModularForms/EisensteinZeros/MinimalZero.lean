module

public import PaperLib.NumberTheory.ModularForms.EisensteinZeros.RankinSwinnertonDyer

import Mathlib.Analysis.Meromorphic.Order
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Maximal-Height Zero, Kohnen Angle Bound, and Minimal $q$-Disc Zeros of $E_k$

Building on the Rankin–Swinnerton-Dyer zero locus (`RankinSwinnertonDyer`), this module
constructs the unique maximal-imaginary-part zero `ModularForm.eisensteinMaxImZero` of
`ModularForm.E hk` in `ModularGroup.stdFd` for every even $k \ge 4$, establishes Kohnen's
2004 angle bound, characterizes the minimal-modulus zeros of `cuspFunction 1 (E hk)` on the
open unit $q$-disc `Metric.ball 0 1` together with their derivative nonvanishing, and records
concrete witnesses at weights $4, 6, 8, 12$.

## Main declarations

- `ModularForm.existsUnique_eisensteinMaxImZero`, `ModularForm.eisensteinMaxImZero`,
  `ModularForm.eisensteinMaxImZero_def`, `ModularForm.eisensteinMaxImZero_mem_stdFd`,
  `ModularForm.eisensteinMaxImZero_mem_stdFdArc`, `ModularForm.E_eisensteinMaxImZero`,
  `ModularForm.im_le_im_eisensteinMaxImZero`, `ModularForm.eq_eisensteinMaxImZero_of_mem_stdFd`:
  the unique maximal-height zero $z_0(k) \in \mathrm{stdFd}$ of $E_k$.
- `ModularForm.eisensteinMaxImZero_eq_I`, `ModularForm.eisensteinMaxImZero_four`,
  `ModularForm.eisensteinMaxImZero_eight`, `ModularForm.eisensteinMaxImZero_mem_stdFdArc_sdiff`,
  `ModularForm.orderOfVanishingAt_eisensteinMaxImZero_eight`,
  `ModularForm.orderOfVanishingAt_eisensteinMaxImZero_eq_one_iff`: exact location and
  simplicity ($k \neq 8$) vs double vanishing ($k = 8$) of $z_0(k)$.
- `ModularForm.kohnen_eisensteinMaxImZero_angle`: Kohnen's angle bound
  $(N - 1)/N < \varphi < 1$ where $z_0(k) = e^{\pi i \varphi / 2}$ for $k = 12 N + s$
  ($k \ge 12$, $4 \mid k$).
- `ModularForm.norm_qParam_eisensteinMaxImZero_le_of_cuspFunction_eq_zero`,
  `ModularForm.norm_qParam_eisensteinMaxImZero_eq_iff_of_mod_four_eq_two`,
  `ModularForm.norm_qParam_eisensteinMaxImZero_eq_iff_of_four_or_eight`,
  `ModularForm.norm_qParam_eisensteinMaxImZero_eq_iff_of_twelve_le`,
  `ModularForm.cuspFunction_E_star_qParam_eisensteinMaxImZero`,
  `ModularForm.deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff`,
  `ModularForm.deriv_cuspFunction_E_star_qParam_eisensteinMaxImZero_ne_zero`: minimal-modulus
  zeros on the unit $q$-disc and simple-zero derivative nonvanishing.
- Concrete weight-$4, 6, 8, 12$ witnesses: `ModularForm.E₄_minimal_qZero_unique`,
  `ModularForm.E₆_minimal_qZero_unique`, `ModularForm.E₈_minimal_qZero_unique`,
  `ModularForm.E₁₂_minimal_qZeros_distinct`.

## References

* Bernhard Heim, Markus Neuhauser, *Asymptotic expansion of Fourier coefficients of reciprocals
  of Eisenstein series*, arXiv:2101.07309 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex EisensteinSeries Filter ModularForm ModularGroup Set UpperHalfPlane
open scoped MatrixGroups Modular Real Topology

namespace ModularForm

/-! ### 1. Unique Maximal-Imaginary-Part Zero in `ModularGroup.stdFd` -/

private lemma E_coe_ne_zero' {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    (⇑(E hk) : ℍ → ℂ) ≠ 0 := by
  intro h
  exact EisensteinSeries.E_ne_zero hk hk2 (DFunLike.coe_injective h)

private lemma E_ne_zero_at_I_of_four_dvd {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k)
    (hk4 : k % 4 = 0) : E (by omega : 3 ≤ k) UpperHalfPlane.I ≠ 0 := by
  have hord := orderOfVanishingAt_E_I hk hk2
  split_ifs at hord with h
  · omega
  · exact (TauCeti.orderOfVanishingAt_eq_zero_iff (ModularFormClass.holo _)
      (E_coe_ne_zero' (by omega) hk2)).mp (by exact_mod_cast hord)

private lemma E_zero_at_I_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k)
    (hk4 : k % 4 = 2) : E (by omega : 3 ≤ k) UpperHalfPlane.I = 0 := by
  have hord := orderOfVanishingAt_E_I hk hk2
  split_ifs at hord
  exact (TauCeti.orderOfVanishingAt_pos_iff (ModularFormClass.holo _)
    (E_coe_ne_zero' (by omega) hk2)).mp (by omega)

private lemma E_zero_at_rhoFD_of_not_three_dvd {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k)
    (hk3 : k % 3 ≠ 0) : E (by omega : 3 ≤ k) UpperHalfPlane.rhoFD = 0 := by
  have hord := orderOfVanishingAt_E_rhoFD hk hk2
  exact (TauCeti.orderOfVanishingAt_pos_iff (ModularFormClass.holo _)
    (E_coe_ne_zero' (by omega) hk2)).mp (by omega)

/-- Existence and uniqueness of the zero of $E_k$ ($k \ge 4$ even) in
`ModularGroup.stdFd` maximizing the imaginary part $\mathrm{Im}(z)$. -/
theorem existsUnique_eisensteinMaxImZero {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    ∃! z : ℍ, z ∈ ModularGroup.stdFd ∧ E (by omega : 3 ≤ k) z = 0 ∧
      ∀ w ∈ ModularGroup.stdFd, E (by omega : 3 ≤ k) w = 0 → w.im ≤ z.im := by
  have huniq : ∀ z₁ z₂ : ℍ,
      z₁ ∈ ModularGroup.stdFd → E (by omega : 3 ≤ k) z₁ = 0 →
      z₂ ∈ ModularGroup.stdFd → E (by omega : 3 ≤ k) z₂ = 0 →
      z₁.im = z₂.im → z₁ = z₂ := by
    intro z₁ z₂ hz₁ hE₁ hz₂ hE₂ him
    have ha₁ := ModularGroup.mem_stdFdArc_iff.mp (E_zero_mem_stdFdArc hk hk2 hz₁ hE₁)
    have ha₂ := ModularGroup.mem_stdFdArc_iff.mp (E_zero_mem_stdFdArc hk hk2 hz₂ hE₂)
    have hns₁ : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by
      have h' : ‖(z₁ : ℂ)‖ ^ 2 = 1 := by rw [ha₁.1, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im] at h'
      linarith
    have hns₂ : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
      have h' : ‖(z₂ : ℂ)‖ ^ 2 = 1 := by rw [ha₂.1, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im] at h'
      linarith
    have hre_sq : z₁.re ^ 2 = z₂.re ^ 2 := by
      rw [him] at hns₁
      linarith
    have hre : z₁.re = z₂.re := by
      nlinarith [ha₁.2.1, ha₂.2.1, (sq_eq_sq₀ ha₁.2.1 ha₂.2.1).mp hre_sq]
    exact UpperHalfPlane.ext_re_im hre him
  rcases hk2 with ⟨n, hn⟩
  rcases Nat.even_or_odd (k / 2) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk4 : k % 4 = 0 := by omega
    by_cases hk_small : k = 4 ∨ k = 8
    · have hk2' : Even k := ⟨n, hn⟩
      refine ⟨UpperHalfPlane.rhoFD, ⟨ModularGroup.rhoFD_mem_stdFd,
          E_zero_at_rhoFD_of_not_three_dvd hk hk2' (by omega), fun w hwFd hw0 ↦ ?_⟩,
          fun w ⟨hwFd, hw0, hwMax⟩ ↦ huniq w UpperHalfPlane.rhoFD hwFd hw0
            ModularGroup.rhoFD_mem_stdFd (E_zero_at_rhoFD_of_not_three_dvd hk hk2' (by omega))
            (le_antisymm (by
              have hN0 : eisensteinArcZeroCount k = 0 :=
                (eisensteinArcZeroCount_eq_zero_iff hk hk2').mpr (by
                  rcases hk_small with rfl | rfl <;> simp)
              have hwArc := E_zero_mem_stdFdArc hk hk2' hwFd hw0
              by_cases hI : w = UpperHalfPlane.I
              · exact absurd (hI ▸ hw0) (E_ne_zero_at_I_of_four_dvd hk hk2' hk4)
              by_cases hρ : w = UpperHalfPlane.rhoFD
              · rw [hρ]
              exfalso
              obtain ⟨θ, _, _, _, hiff⟩ := exists_strictMono_eisenstein_arc_zeros hk hk2'
              obtain ⟨j, _⟩ := (hiff w).mp ⟨⟨hwArc, fun h ↦ h.elim hI hρ⟩, hw0⟩
              have hj := j.isLt
              omega) (hwMax UpperHalfPlane.rhoFD ModularGroup.rhoFD_mem_stdFd
              (E_zero_at_rhoFD_of_not_three_dvd hk hk2' (by omega))))⟩
      have hwArc := E_zero_mem_stdFdArc hk hk2' hwFd hw0
      by_cases hI : w = UpperHalfPlane.I
      · exact absurd (hI ▸ hw0) (E_ne_zero_at_I_of_four_dvd hk hk2' hk4)
      by_cases hρ : w = UpperHalfPlane.rhoFD
      · rw [hρ]
      exfalso
      have hN0 : eisensteinArcZeroCount k = 0 :=
        (eisensteinArcZeroCount_eq_zero_iff hk hk2').mpr (by
          rcases hk_small with rfl | rfl <;> simp)
      obtain ⟨θ, _, _, _, hiff⟩ := exists_strictMono_eisenstein_arc_zeros hk hk2'
      obtain ⟨j, _⟩ := (hiff w).mp ⟨⟨hwArc, fun h ↦ h.elim hI hρ⟩, hw0⟩
      have hj := j.isLt
      omega
    · have hk12 : 12 ≤ k := by omega
      have hk2' : Even k := ⟨n, hn⟩
      have hN_pos : 1 ≤ eisensteinArcZeroCount k :=
        (one_le_eisensteinArcZeroCount_iff hk hk2').mpr ⟨hk12, by omega⟩
      obtain ⟨θ, hst, hIoo, _, hiff⟩ := exists_strictMono_eisenstein_arc_zeros hk hk2'
      let jLast : Fin (eisensteinArcZeroCount k) := ⟨eisensteinArcZeroCount k - 1, by omega⟩
      let z₀ : ℍ := ⟨Complex.exp (Complex.I * (θ jLast : ℂ)),
        im_cexp_I_mul_pos ⟨lt_of_lt_of_le (by positivity) (hIoo jLast).1.le,
          lt_of_le_of_lt (hIoo jLast).2.le (by linarith [Real.pi_pos])⟩⟩
      have hz₀_arc :
          z₀ ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} ∧
            E (by omega : 3 ≤ k) z₀ = 0 :=
        (hiff z₀).mpr ⟨jLast, rfl⟩
      have hz₀_fd : z₀ ∈ ModularGroup.stdFd :=
        ModularGroup.stdFdArc_subset_stdFd hz₀_arc.1.1
      have hmax : ∀ w ∈ ModularGroup.stdFd, E (by omega : 3 ≤ k) w = 0 → w.im ≤ z₀.im := by
        intro w hwFd hw0
        have hwArc := E_zero_mem_stdFdArc hk hk2' hwFd hw0
        by_cases hI : w = UpperHalfPlane.I
        · exact absurd (hI ▸ hw0) (E_ne_zero_at_I_of_four_dvd hk hk2' hk4)
        by_cases hρ : w = UpperHalfPlane.rhoFD
        · rw [hρ, UpperHalfPlane.rhoFD_im]
          have hsin_pi3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
          have hsin_lt : Real.sin (Real.pi / 3) < Real.sin (θ jLast) :=
            Real.strictMonoOn_sin
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos, (hIoo jLast).1], (hIoo jLast).2.le⟩
              (hIoo jLast).1
          have hz₀_im : z₀.im = Real.sin (θ jLast) := by
            change (Complex.exp (Complex.I * (θ jLast : ℂ))).im = Real.sin (θ jLast)
            rw [mul_comm, Complex.exp_ofReal_mul_I_im]
          linarith
        · obtain ⟨j, hj⟩ := (hiff w).mp ⟨⟨hwArc, fun h ↦ h.elim hI hρ⟩, hw0⟩
          have hw_im : w.im = Real.sin (θ j) := by
            rw [← UpperHalfPlane.coe_im, hj, mul_comm, Complex.exp_ofReal_mul_I_im]
          have hz₀_im : z₀.im = Real.sin (θ jLast) := by
            change (Complex.exp (Complex.I * (θ jLast : ℂ))).im = Real.sin (θ jLast)
            rw [mul_comm, Complex.exp_ofReal_mul_I_im]
          rw [hw_im, hz₀_im]
          have hj_le : j ≤ jLast := Nat.le_pred_of_lt j.isLt
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos, (hIoo j).1], (hIoo j).2.le⟩
            ⟨by linarith [Real.pi_pos, (hIoo jLast).1], (hIoo jLast).2.le⟩
            (hst.monotone hj_le)
      refine ⟨z₀, ⟨hz₀_fd, hz₀_arc.2, hmax⟩, fun w ⟨hwFd, hw0, hwMax⟩ ↦
        huniq w z₀ hwFd hw0 hz₀_fd hz₀_arc.2
          (le_antisymm (hmax w hwFd hw0) (hwMax z₀ hz₀_fd hz₀_arc.2))⟩
  · have hk4 : k % 4 = 2 := by omega
    have hk2' : Even k := ⟨n, hn⟩
    refine ⟨UpperHalfPlane.I, ⟨ModularGroup.I_mem_stdFd,
        E_zero_at_I_of_mod_four_eq_two hk hk2' hk4, fun w hwFd hw0 ↦ ?_⟩,
        fun w ⟨hwFd, hw0, hwMax⟩ ↦ huniq w UpperHalfPlane.I hwFd hw0 ModularGroup.I_mem_stdFd
          (E_zero_at_I_of_mod_four_eq_two hk hk2' hk4)
          (le_antisymm (by
            have hwArc := ModularGroup.mem_stdFdArc_iff.mp (E_zero_mem_stdFdArc hk hk2' hwFd hw0)
            calc
              w.im ≤ ‖(w : ℂ)‖ := by
                simpa only [UpperHalfPlane.coe_im] using Complex.im_le_norm (w : ℂ)
              _ = 1 := hwArc.1
              _ = UpperHalfPlane.I.im := UpperHalfPlane.I_im.symm)
            (hwMax UpperHalfPlane.I ModularGroup.I_mem_stdFd
              (E_zero_at_I_of_mod_four_eq_two hk hk2' hk4)))⟩
    have hwArc := ModularGroup.mem_stdFdArc_iff.mp (E_zero_mem_stdFdArc hk hk2' hwFd hw0)
    calc
      w.im ≤ ‖(w : ℂ)‖ := by
        simpa only [UpperHalfPlane.coe_im] using Complex.im_le_norm (w : ℂ)
      _ = 1 := hwArc.1
      _ = UpperHalfPlane.I.im := UpperHalfPlane.I_im.symm

/-- The unique zero of $E_k$ ($k \ge 4$ even) in `ModularGroup.stdFd` with maximal imaginary
part (equivalently minimizing $|q(\tau)|$ among all zeros of $E_k$ in $\mathbb{H}$). -/
def eisensteinMaxImZero {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) : ℍ :=
  (existsUnique_eisensteinMaxImZero hk hk2).choose

/-- Definitional unfolding of `ModularForm.eisensteinMaxImZero`. -/
theorem eisensteinMaxImZero_def {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    eisensteinMaxImZero hk hk2 = (existsUnique_eisensteinMaxImZero hk hk2).choose := by
  rw [eisensteinMaxImZero]

/-- `ModularForm.eisensteinMaxImZero` belongs to `ModularGroup.stdFd`. -/
theorem eisensteinMaxImZero_mem_stdFd {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    eisensteinMaxImZero hk hk2 ∈ ModularGroup.stdFd :=
  (existsUnique_eisensteinMaxImZero hk hk2).choose_spec.1.1

/-- `ModularForm.eisensteinMaxImZero` vanishes under $E_k$. -/
@[simp]
theorem E_eisensteinMaxImZero {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    E (by omega : 3 ≤ k) (eisensteinMaxImZero hk hk2) = 0 :=
  (existsUnique_eisensteinMaxImZero hk hk2).choose_spec.1.2.1

/-- `ModularForm.eisensteinMaxImZero` belongs to `ModularGroup.stdFdArc`. -/
theorem eisensteinMaxImZero_mem_stdFdArc {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    eisensteinMaxImZero hk hk2 ∈ ModularGroup.stdFdArc :=
  E_zero_mem_stdFdArc hk hk2 (eisensteinMaxImZero_mem_stdFd hk hk2)
    (E_eisensteinMaxImZero hk hk2)

/-- Every zero of $E_k$ in `ModularGroup.stdFd` has imaginary part at most
`(eisensteinMaxImZero hk hk2).im`. -/
theorem im_le_im_eisensteinMaxImZero {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) {w : ℍ}
    (hw : w ∈ ModularGroup.stdFd) (hwE : E (by omega : 3 ≤ k) w = 0) :
    w.im ≤ (eisensteinMaxImZero hk hk2).im :=
  (existsUnique_eisensteinMaxImZero hk hk2).choose_spec.1.2.2 w hw hwE

/-- Characterization of `ModularForm.eisensteinMaxImZero` as the unique maximal-height zero
of $E_k$ in `ModularGroup.stdFd`. -/
theorem eq_eisensteinMaxImZero_of_mem_stdFd {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) {w : ℍ}
    (hw : w ∈ ModularGroup.stdFd) (hwE : E (by omega : 3 ≤ k) w = 0)
    (hwMax : ∀ u ∈ ModularGroup.stdFd, E (by omega : 3 ≤ k) u = 0 → u.im ≤ w.im) :
    w = eisensteinMaxImZero hk hk2 :=
  (existsUnique_eisensteinMaxImZero hk hk2).choose_spec.2 w ⟨hw, hwE, hwMax⟩

/-- When $k \equiv 2 \pmod 4$, `eisensteinMaxImZero` is `UpperHalfPlane.I`. -/
theorem eisensteinMaxImZero_eq_I {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) (hk4 : k % 4 = 2) :
    eisensteinMaxImZero hk hk2 = UpperHalfPlane.I := by
  symm
  refine eq_eisensteinMaxImZero_of_mem_stdFd hk hk2 ModularGroup.I_mem_stdFd
    (E_zero_at_I_of_mod_four_eq_two hk hk2 hk4) fun u hu _ ↦ ?_
  have huArc := ModularGroup.mem_stdFdArc_iff.mp
    (E_zero_mem_stdFdArc hk hk2 hu (by assumption))
  calc
    u.im ≤ ‖(u : ℂ)‖ := by
      simpa only [UpperHalfPlane.coe_im] using Complex.im_le_norm (u : ℂ)
    _ = 1 := huArc.1
    _ = UpperHalfPlane.I.im := UpperHalfPlane.I_im.symm

/-- At weight $k = 4$, `eisensteinMaxImZero` is `UpperHalfPlane.rhoFD` $= \rho + 1$. -/
@[simp]
theorem eisensteinMaxImZero_four :
    eisensteinMaxImZero (by norm_num : 4 ≤ 4) (by decide) = UpperHalfPlane.rhoFD := by
  symm
  refine eq_eisensteinMaxImZero_of_mem_stdFd (by norm_num) (by decide)
    ModularGroup.rhoFD_mem_stdFd (E_zero_at_rhoFD_of_not_three_dvd (by norm_num) (by decide)
      (by norm_num)) fun u hu hu0 ↦ ?_
  have him := im_le_im_eisensteinMaxImZero (by norm_num : 4 ≤ 4) (by decide) hu hu0
  have hrho : (eisensteinMaxImZero (by norm_num : 4 ≤ 4) (by decide)).im ≤
      UpperHalfPlane.rhoFD.im := by
    have hz := eisensteinMaxImZero_mem_stdFdArc (by norm_num : 4 ≤ 4) (by decide)
    by_cases hI : eisensteinMaxImZero (by norm_num : 4 ≤ 4) (by decide) = UpperHalfPlane.I
    · exfalso
      have h0 := E_eisensteinMaxImZero (by norm_num : 4 ≤ 4) (by decide)
      rw [hI] at h0
      exact E_ne_zero_at_I_of_four_dvd (by norm_num) (by decide) (by norm_num) h0
    by_cases hρ : eisensteinMaxImZero (by norm_num : 4 ≤ 4) (by decide) = UpperHalfPlane.rhoFD
    · rw [hρ]
    exfalso
    obtain ⟨θ, _, _, _, hiff⟩ := exists_strictMono_eisenstein_arc_zeros (by norm_num : 4 ≤ 4)
      (by decide)
    obtain ⟨j, _⟩ := (hiff _).mp ⟨⟨hz, fun h ↦ h.elim hI hρ⟩, E_eisensteinMaxImZero _ _⟩
    have hj := j.isLt
    simp [eisensteinArcZeroCount_def] at hj
  linarith

/-- At weight $k = 8$, `eisensteinMaxImZero` is `UpperHalfPlane.rhoFD` $= \rho + 1$. -/
@[simp]
theorem eisensteinMaxImZero_eight :
    eisensteinMaxImZero (by norm_num : 4 ≤ 8) (by decide) = UpperHalfPlane.rhoFD := by
  symm
  refine eq_eisensteinMaxImZero_of_mem_stdFd (by norm_num) (by decide)
    ModularGroup.rhoFD_mem_stdFd (E_zero_at_rhoFD_of_not_three_dvd (by norm_num) (by decide)
      (by norm_num)) fun u hu hu0 ↦ ?_
  have him := im_le_im_eisensteinMaxImZero (by norm_num : 4 ≤ 8) (by decide) hu hu0
  have hrho : (eisensteinMaxImZero (by norm_num : 4 ≤ 8) (by decide)).im ≤
      UpperHalfPlane.rhoFD.im := by
    have hz := eisensteinMaxImZero_mem_stdFdArc (by norm_num : 4 ≤ 8) (by decide)
    by_cases hI : eisensteinMaxImZero (by norm_num : 4 ≤ 8) (by decide) = UpperHalfPlane.I
    · exfalso
      have h0 := E_eisensteinMaxImZero (by norm_num : 4 ≤ 8) (by decide)
      rw [hI] at h0
      exact E_ne_zero_at_I_of_four_dvd (by norm_num) (by decide) (by norm_num) h0
    by_cases hρ : eisensteinMaxImZero (by norm_num : 4 ≤ 8) (by decide) = UpperHalfPlane.rhoFD
    · rw [hρ]
    exfalso
    obtain ⟨θ, _, _, _, hiff⟩ := exists_strictMono_eisenstein_arc_zeros (by norm_num : 4 ≤ 8)
      (by decide)
    obtain ⟨j, _⟩ := (hiff _).mp ⟨⟨hz, fun h ↦ h.elim hI hρ⟩, E_eisensteinMaxImZero _ _⟩
    have hj := j.isLt
    simp [eisensteinArcZeroCount_def] at hj
  linarith

/-- When $k \ge 12$ and $4 \mid k$, `eisensteinMaxImZero` lies strictly in
`ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD}`. -/
theorem eisensteinMaxImZero_mem_stdFdArc_sdiff {k : ℕ} (hk : 12 ≤ k) (hk2 : Even k)
    (hk4 : k % 4 = 0) :
    eisensteinMaxImZero (by omega : 4 ≤ k) hk2 ∈
      ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} := by
  have hN1 : 1 ≤ eisensteinArcZeroCount k :=
    (one_le_eisensteinArcZeroCount_iff (by omega) hk2).mpr ⟨hk, by omega⟩
  obtain ⟨θ, _, hIoo, _, hiff⟩ := exists_strictMono_eisenstein_arc_zeros (by omega : 4 ≤ k) hk2
  let j0 : Fin (eisensteinArcZeroCount k) := ⟨0, hN1⟩
  let zTest : ℍ := ⟨Complex.exp (Complex.I * (θ j0 : ℂ)),
    im_cexp_I_mul_pos ⟨lt_of_lt_of_le (by positivity) (hIoo j0).1.le,
      lt_of_le_of_lt (hIoo j0).2.le (by linarith [Real.pi_pos])⟩⟩
  have hzTest := (hiff zTest).mpr ⟨j0, rfl⟩
  have hsin_lt : UpperHalfPlane.rhoFD.im < zTest.im := by
    rw [UpperHalfPlane.rhoFD_im, ← Real.sin_pi_div_three]
    have hzim : zTest.im = Real.sin (θ j0) := by
      change (Complex.exp (Complex.I * (θ j0 : ℂ))).im = Real.sin (θ j0)
      rw [mul_comm, Complex.exp_ofReal_mul_I_im]
    rw [hzim]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, (hIoo j0).1], (hIoo j0).2.le⟩
      (hIoo j0).1
  have hle := im_le_im_eisensteinMaxImZero (by omega : 4 ≤ k) hk2
    (ModularGroup.stdFdArc_subset_stdFd hzTest.1.1) hzTest.2
  refine ⟨eisensteinMaxImZero_mem_stdFdArc (by omega) hk2, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun hI ↦ ?_, fun hρ ↦ ?_⟩
  · have h0 := E_eisensteinMaxImZero (by omega : 4 ≤ k) hk2
    rw [hI] at h0
    exact E_ne_zero_at_I_of_four_dvd (by omega) hk2 hk4 h0
  · rw [hρ] at hle
    linarith

/-- At weight $k = 8$, `eisensteinMaxImZero` has vanishing order $2$. -/
theorem orderOfVanishingAt_eisensteinMaxImZero_eight :
    TauCeti.orderOfVanishingAt (⇑(E (by norm_num : 3 ≤ 8)))
      (eisensteinMaxImZero (by norm_num : 4 ≤ 8) (by decide)) = 2 := by
  rw [eisensteinMaxImZero_eight]
  simpa using orderOfVanishingAt_E_rhoFD (by norm_num : 4 ≤ 8) (by decide)

/-- For every even $k \ge 4$, the maximal-height zero `eisensteinMaxImZero` is simple
($\mathrm{ord} = 1$) if and only if $k \neq 8$. -/
theorem orderOfVanishingAt_eisensteinMaxImZero_eq_one_iff {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k)))
      (eisensteinMaxImZero hk hk2) = 1 ↔ k ≠ 8 := by
  by_cases hk8 : k = 8
  · subst hk8
    simp only [ne_eq, not_true_eq_false, iff_false]
    rw [orderOfVanishingAt_eisensteinMaxImZero_eight]
    norm_num
  · simp only [hk8, ne_eq, not_false_eq_true, iff_true]
    rcases hk2 with ⟨n, hn⟩
    rcases Nat.even_or_odd (k / 2) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk4 : k % 4 = 0 := by omega
      have hk2' : Even k := ⟨n, hn⟩
      by_cases hk4_eq : k = 4
      · subst hk4_eq
        rw [eisensteinMaxImZero_four]
        simpa using orderOfVanishingAt_E_rhoFD (by norm_num : 4 ≤ 4) (by decide)
      · have hk12 : 12 ≤ k := by omega
        exact orderOfVanishingAt_E_eq_one_of_mem_stdFdArc_sdiff hk hk2'
          (eisensteinMaxImZero_mem_stdFdArc_sdiff hk12 hk2' hk4)
          (E_eisensteinMaxImZero hk hk2')
    · have hk4 : k % 4 = 2 := by omega
      have hk2' : Even k := ⟨n, hn⟩
      rw [eisensteinMaxImZero_eq_I hk hk2' hk4]
      simpa [hk4] using orderOfVanishingAt_E_I hk hk2'

/-! ### 2. Kohnen's Angle Bound -/

/-- **Kohnen's angle bound** (2004): when $k \ge 12$ and $4 \mid k$, writing $k = 12 N + s$ with
$s \in \{0, 4, 8\}$ and $N = k / 12 \ge 1$, the maximal-height zero satisfies
`eisensteinMaxImZero hk hk2 = cexp (Real.pi / 2 * I * φ)` for some $\varphi \in \mathbb{R}$
with $(N - 1)/N < \varphi < 1$. -/
theorem kohnen_eisensteinMaxImZero_angle {k : ℕ} (hk : 12 ≤ k) (hk2 : Even k)
    (hk4 : k % 4 = 0) :
    ∃ φ : ℝ, (((k / 12 : ℕ) : ℝ) - 1) / (k / 12 : ℕ) < φ ∧ φ < 1 ∧
      (eisensteinMaxImZero (by omega : 4 ≤ k) hk2 : ℂ) =
        Complex.exp (Real.pi / 2 * Complex.I * (φ : ℂ)) := by
  have hN_eq : eisensteinArcZeroCount k = k / 12 := by
    rw [eisensteinArcZeroCount_def]
    split_ifs <;> omega
  have hN1 : 1 ≤ eisensteinArcZeroCount k :=
    (one_le_eisensteinArcZeroCount_iff (by omega) hk2).mpr ⟨hk, by omega⟩
  obtain ⟨θ, hst, hIoo, hmem, hiff⟩ := exists_strictMono_eisenstein_arc_zeros (by omega : 4 ≤ k) hk2
  let jLast : Fin (eisensteinArcZeroCount k) := ⟨eisensteinArcZeroCount k - 1, by omega⟩
  let zLast : ℍ := ⟨Complex.exp (Complex.I * (θ jLast : ℂ)),
    im_cexp_I_mul_pos ⟨lt_of_lt_of_le (by positivity) (hIoo jLast).1.le,
      lt_of_le_of_lt (hIoo jLast).2.le (by linarith [Real.pi_pos])⟩⟩
  have hzLast : zLast ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} ∧
      E (by omega : 3 ≤ k) zLast = 0 :=
    (hiff zLast).mpr ⟨jLast, rfl⟩
  have hz₀_mem := eisensteinMaxImZero_mem_stdFdArc_sdiff hk hk2 hk4
  obtain ⟨j₀, hj₀⟩ := (hiff (eisensteinMaxImZero (by omega : 4 ≤ k) hk2)).mp
    ⟨hz₀_mem, E_eisensteinMaxImZero (by omega) hk2⟩
  have hmax_im : zLast.im ≤ (eisensteinMaxImZero (by omega : 4 ≤ k) hk2).im :=
    im_le_im_eisensteinMaxImZero (by omega : 4 ≤ k) hk2
      (ModularGroup.stdFdArc_subset_stdFd hzLast.1.1) hzLast.2
  have hz₀_im : (eisensteinMaxImZero (by omega : 4 ≤ k) hk2).im = Real.sin (θ j₀) := by
    rw [← UpperHalfPlane.coe_im, hj₀, mul_comm, Complex.exp_ofReal_mul_I_im]
  have hzLast_im : zLast.im = Real.sin (θ jLast) := by
    change (Complex.exp (Complex.I * (θ jLast : ℂ))).im = Real.sin (θ jLast)
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have hj₀_eq : j₀ = jLast := by
    by_contra hne
    have hlt : j₀.val < jLast.val := lt_of_le_of_ne (Nat.le_pred_of_lt j₀.isLt)
      (fun h ↦ hne (Fin.ext h))
    have hsin_lt : Real.sin (θ j₀) < Real.sin (θ jLast) :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, (hIoo j₀).1], (hIoo j₀).2.le⟩
        ⟨by linarith [Real.pi_pos, (hIoo jLast).1], (hIoo jLast).2.le⟩
        (hst hlt)
    linarith
  rw [hj₀_eq] at hj₀
  let φ : ℝ := θ jLast / (Real.pi / 2)
  refine ⟨φ, ?_, (div_lt_one (by positivity)).mpr (hIoo jLast).2, ?_⟩
  · have hleft := (hmem jLast).1
    have hnum_gt :
        (((k / 12 : ℕ) : ℝ) - 1) / (k / 12 : ℕ) * (Real.pi / 2) <
          2 * Real.pi * ((2 * eisensteinArcZeroCount k + (eisensteinResidualWeight k + 1) / 4 +
            jLast.val : ℕ) : ℝ) / (k : ℝ) := by
      have hs := eisensteinResidualWeight_mem (by omega : 4 ≤ k) hk2
      have hdecomp := twelve_mul_eisensteinArcZeroCount_add_eisensteinResidualWeight
        (by omega : 4 ≤ k)
      let N : ℕ := k / 12
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hineq_nat :
          (N - 1) * k < 4 * N * (2 * eisensteinArcZeroCount k +
            (eisensteinResidualWeight k + 1) / 4 + jLast.val) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        have hN_1 : 1 ≤ N := by omega
        have h12 : 12 * N + eisensteinResidualWeight k = k := by
          dsimp [N]
          rw [← hN_eq]
          exact hdecomp
        dsimp [N, jLast] at h12 hN_1 ⊢
        rw [hN_eq]
        generalize k / 12 = M at h12 hN_1 ⊢
        rcases hs with hs0 | hs4 | hs6 | hs8 | hs10 | hs14
        · rw [hs0] at h12 ⊢
          norm_num
          zify [hN_1]
          have h12Z : 12 * (M : ℤ) = (k : ℤ) := by exact_mod_cast h12
          nlinarith [h12Z]
        · rw [hs4] at h12 ⊢
          norm_num
          zify [hN_1]
          have h12Z : 12 * (M : ℤ) + 4 = (k : ℤ) := by exact_mod_cast h12
          nlinarith [h12Z]
        · omega
        · rw [hs8] at h12 ⊢
          norm_num
          zify [hN_1]
          have h12Z : 12 * (M : ℤ) + 8 = (k : ℤ) := by exact_mod_cast h12
          nlinarith [h12Z]
        · omega
        · omega
      have hineq_real :
          (((N : ℝ) - 1) * (k : ℝ)) <
            4 * (N : ℝ) * ((2 * eisensteinArcZeroCount k + (eisensteinResidualWeight k + 1) / 4 +
              jLast.val : ℕ) : ℝ) := by
        have h1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        rw [← h1]
        exact_mod_cast hineq_nat
      have hN_pos : (0 : ℝ) < (k / 12 : ℕ) := by exact_mod_cast (by omega : 0 < k / 12)
      rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) hk_pos]
      nlinarith [Real.pi_pos]
    rw [lt_div_iff₀ (by positivity)]
    exact hnum_gt.trans hleft
  · rw [hj₀]
    congr 1
    dsimp [φ]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]

/-! ### 3. Minimal $q$-Disc Zeros and Derivative Nonvanishing -/

private lemma orderOfVanishingAt_E_eq_analyticOrderAt_cuspFunction {k : ℕ} (hk : 3 ≤ k)
    (hk2 : Even k) (z : ℍ) :
    ((TauCeti.orderOfVanishingAt (⇑(E hk)) z).toNat : ℕ∞) =
      analyticOrderAt (cuspFunction 1 (⇑(E hk))) (Function.Periodic.qParam 1 (z : ℂ)) := by
  let F : ℂ → ℂ := cuspFunction 1 (⇑(E hk))
  have hF_an : AnalyticAt ℂ F (Function.Periodic.qParam 1 (z : ℂ)) := by
    have hdiff : DifferentiableOn ℂ F (Metric.ball 0 1) := fun q hq ↦
      (ModularFormClass.differentiableAt_cuspFunction (E hk) one_pos one_mem_strictPeriods_SL
        (mem_ball_zero_iff.mp hq)).differentiableWithinAt
    exact (hdiff.analyticOnNhd Metric.isOpen_ball) _ (mem_ball_zero_iff.mpr
      (by simpa only [Nat.cast_one] using UpperHalfPlane.norm_qParam_lt_one 1 z))
  have hq_an : AnalyticAt ℂ (Function.Periodic.qParam 1) (z : ℂ) :=
    (Function.Periodic.differentiable_qParam.differentiableOn.analyticOnNhd isOpen_univ) _
      trivial
  have hq_deriv : deriv (Function.Periodic.qParam 1) (z : ℂ) ≠ 0 := by
    rw [TauCeti.Periodic.deriv_qParam, Complex.ofReal_one, div_one]
    exact mul_ne_zero (Function.Periodic.qParam_ne_zero _) Complex.two_pi_I_ne_zero
  have hcomp_eq : (⇑(E hk) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
      F ∘ Function.Periodic.qParam 1 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, F, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    exact (SlashInvariantFormClass.eq_cuspFunction (E hk) ⟨w, hw⟩
      one_mem_strictPeriods_SL one_ne_zero).symm
  have hE_an : AnalyticAt ℂ (⇑(E hk) ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo _) z.im_pos
  have hE_top : analyticOrderAt (⇑(E hk) ∘ UpperHalfPlane.ofComplex) (z : ℂ) ≠ ⊤ := by
    intro htop
    have hmero : meromorphicOrderAt (⇑(E hk) ∘ UpperHalfPlane.ofComplex) (z : ℂ) = ⊤ := by
      rw [hE_an.meromorphicOrderAt_eq, htop]
      rfl
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp (E_coe_ne_zero' hk hk2)
    refine MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (fun w hw ↦ (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
        (ModularFormClass.holo _) hw).meromorphicAt)
      (Convex.isPreconnected (convex_halfSpace_im_gt 0)) τ.im_pos z.im_pos ?_ hmero
    rw [((TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo _)
      τ.im_pos).meromorphicNFAt).meromorphicOrderAt_eq_zero_iff.mpr
      (by simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hτ)]
    exact WithTop.zero_ne_top
  have hord_eq :
      analyticOrderAt (⇑(E hk) ∘ UpperHalfPlane.ofComplex) (z : ℂ) =
        analyticOrderAt F (Function.Periodic.qParam 1 (z : ℂ)) := by
    rw [analyticOrderAt_congr hcomp_eq]
    exact analyticOrderAt_comp_of_deriv_ne_zero hq_an hq_deriv
  have hnat : ((TauCeti.orderOfVanishingAt (⇑(E hk)) z).toNat : ℕ∞) =
      analyticOrderAt (⇑(E hk) ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
    rw [TauCeti.orderOfVanishingAt_def, hE_an.meromorphicOrderAt_eq]
    cases h : analyticOrderAt (⇑(E hk) ∘ UpperHalfPlane.ofComplex) (z : ℂ) with
    | top => exact absurd h hE_top
    | coe n => simp
  exact hnat.trans hord_eq

private lemma deriv_cuspFunction_ne_zero_iff_of_E_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    {z : ℍ} (hz : E hk z = 0) :
    deriv (cuspFunction 1 (⇑(E hk))) (Function.Periodic.qParam 1 (z : ℂ)) ≠ 0 ↔
      TauCeti.orderOfVanishingAt (⇑(E hk)) z = 1 := by
  let F : ℂ → ℂ := cuspFunction 1 (⇑(E hk))
  have hF_an : AnalyticAt ℂ F (Function.Periodic.qParam 1 (z : ℂ)) := by
    have hdiff : DifferentiableOn ℂ F (Metric.ball 0 1) := fun q hq ↦
      (ModularFormClass.differentiableAt_cuspFunction (E hk) one_pos one_mem_strictPeriods_SL
        (mem_ball_zero_iff.mp hq)).differentiableWithinAt
    exact (hdiff.analyticOnNhd Metric.isOpen_ball) _ (mem_ball_zero_iff.mpr
      (by simpa only [Nat.cast_one] using UpperHalfPlane.norm_qParam_lt_one 1 z))
  have hFz : F (Function.Periodic.qParam 1 (z : ℂ)) = 0 := by
    dsimp only [F]
    rw [SlashInvariantFormClass.eq_cuspFunction (E hk) z one_mem_strictPeriods_SL one_ne_zero, hz]
  have h1 := hF_an.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero
  simp only [hFz, sub_zero] at h1
  rw [← h1, ← orderOfVanishingAt_E_eq_analyticOrderAt_cuspFunction hk hk2 z]
  have hnonneg : 0 ≤ TauCeti.orderOfVanishingAt (⇑(E hk)) z :=
    TauCeti.orderOfVanishingAt_nonneg (ModularFormClass.holo _) z
  constructor
  · intro h
    have hnat : (TauCeti.orderOfVanishingAt (⇑(E hk)) z).toNat = 1 := by exact_mod_cast h
    omega
  · intro h
    rw [h]
    rfl

private lemma qParam_pullback_of_cuspFunction_eq_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    {q : ℂ} (hq : q ∈ Metric.ball 0 1) (hq0 : cuspFunction 1 (⇑(E hk)) q = 0) :
    ∃ w : ℍ, Function.Periodic.qParam 1 (w : ℂ) = q ∧ E hk w = 0 := by
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0] at hq0
    have hc0 : cuspFunction 1 (⇑(E hk)) 0 = (qExpansion 1 (E hk)).coeff 0 := by
      simp [UpperHalfPlane.qExpansion_coeff]
    rw [hc0, EisensteinSeries.E_qExpansion_coeff_zero hk hk2] at hq0
    exact one_ne_zero hq0
  have hnorm : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  let w : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hnorm hq_ne⟩
  have hqw : Function.Periodic.qParam 1 (w : ℂ) = q :=
    Function.Periodic.qParam_right_inv one_ne_zero hq_ne
  refine ⟨w, hqw, ?_⟩
  rw [← SlashInvariantFormClass.eq_cuspFunction (E hk) w one_mem_strictPeriods_SL one_ne_zero,
    hqw, hq0]

private lemma exists_stdFd_zero_of_cuspFunction_eq_zero {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k)
    {q : ℂ} (hq : q ∈ Metric.ball 0 1)
    (hq0 : cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q = 0) :
    ∃ (w : ℍ) (γ : SL(2, ℤ)),
      Function.Periodic.qParam 1 (w : ℂ) = q ∧
      γ • w ∈ ModularGroup.stdFd ∧
      E (by omega : 3 ≤ k) (γ • w) = 0 ∧
      w.im ≤ (γ • w).im := by
  obtain ⟨w, hqw, hw0⟩ := qParam_pullback_of_cuspFunction_eq_zero (by omega) hk2 hq hq0
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_stdFd w
  have hz0 : E (by omega : 3 ≤ k) (γ • w) = 0 := by
    have hinv : (⇑(E (by omega : 3 ≤ k)) ∣[(k : ℤ)] γ) = ⇑(E (by omega : 3 ≤ k)) :=
      (E (by omega : 3 ≤ k)).slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩
    have hslash : E (by omega : 3 ≤ k) (γ • w) =
        ((γ 1 0 : ℂ) * w + γ 1 1) ^ (k : ℤ) * E (by omega : 3 ≤ k) w :=
      (slash_action_eq'_iff (k : ℤ) (⇑(E (by omega : 3 ≤ k))) γ w).mp (congrFun hinv w)
    rw [hslash, hw0, mul_zero]
  have him_le : w.im ≤ (γ • w).im := by
    simpa only [inv_smul_smul] using
      ModularGroup.im_smul_le_of_mem_fd (ModularGroup.stdFd_subset_fd hγ) γ⁻¹
  exact ⟨w, γ, hqw, hγ, hz0, him_le⟩

/-- **Minimal-modulus $q$-disc lower bound**: every zero $q \in B(0, 1)$ of
`cuspFunction 1 (E hk)` satisfies
$\|q(\mathrm{eisensteinMaxImZero})\| \le \|q\|$. -/
theorem norm_qParam_eisensteinMaxImZero_le_of_cuspFunction_eq_zero {k : ℕ} (hk : 4 ≤ k)
    (hk2 : Even k) {q : ℂ} (hq : q ∈ Metric.ball 0 1)
    (hq0 : cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q = 0) :
    ‖Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ)‖ ≤ ‖q‖ := by
  obtain ⟨w, γ, rfl, hγ, hz0, him_le₁⟩ :=
    exists_stdFd_zero_of_cuspFunction_eq_zero hk hk2 hq hq0
  have him_le₂ : (γ • w).im ≤ (eisensteinMaxImZero hk hk2).im :=
    im_le_im_eisensteinMaxImZero hk hk2 hγ hz0
  have him : w.im ≤ (eisensteinMaxImZero hk hk2).im := him_le₁.trans him_le₂
  rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_le_exp]
  simp only [UpperHalfPlane.coe_im, div_one]
  nlinarith [Real.pi_pos]

/-- Equality characterization on the minimal $q$-circle when $k \equiv 2 \pmod 4$:
the unique minimal-modulus zero of `cuspFunction 1 (E hk)` is
$q(i) = e^{-2\pi}$. -/
theorem norm_qParam_eisensteinMaxImZero_eq_iff_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k)
    (hk2 : Even k) (hk4 : k % 4 = 2) {q : ℂ} (hq : q ∈ Metric.ball 0 1)
    (hq0 : cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q = 0) :
    ‖q‖ = ‖Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ)‖ ↔
      q = Real.exp (-2 * Real.pi) := by
  rw [eisensteinMaxImZero_eq_I hk hk2 hk4, ← UpperHalfPlane.qParam_I]
  constructor
  · intro heq
    obtain ⟨w, γ, rfl, hγ, hz0, him_le₁⟩ :=
      exists_stdFd_zero_of_cuspFunction_eq_zero hk hk2 hq hq0
    have him_w_I : w.im = UpperHalfPlane.I.im := by
      rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_eq_exp] at heq
      simp only [UpperHalfPlane.coe_im, div_one] at heq
      exact mul_left_cancel₀ (by linarith [Real.pi_pos] : -2 * Real.pi ≠ 0) heq
    have him_le₂ : (γ • w).im ≤ UpperHalfPlane.I.im := by
      simpa only [eisensteinMaxImZero_eq_I hk hk2 hk4] using
        im_le_im_eisensteinMaxImZero hk hk2 hγ hz0
    have hgz_im : (γ • w).im = UpperHalfPlane.I.im := by linarith
    have hgz_eq_I : γ • w = UpperHalfPlane.I := by
      have hmax : ∀ u ∈ ModularGroup.stdFd, E (by omega : 3 ≤ k) u = 0 →
          u.im ≤ (γ • w).im := by
        intro u hu hu0
        have := im_le_im_eisensteinMaxImZero hk hk2 hu hu0
        rw [eisensteinMaxImZero_eq_I hk hk2 hk4] at this
        linarith
      rw [eq_eisensteinMaxImZero_of_mem_stdFd hk hk2 hγ hz0 hmax,
        eisensteinMaxImZero_eq_I hk hk2 hk4]
    have hw_eq : w = γ⁻¹ • UpperHalfPlane.I := by
      rw [← hgz_eq_I, inv_smul_smul]
    rw [hw_eq]
    exact ModularGroup.qParam_smul_I_eq_of_im_smul_eq (by rw [← hw_eq]; exact him_w_I)
  · rintro rfl
    rfl

/-- Equality characterization on the minimal $q$-circle when $k \in \{4, 8\}$:
the unique minimal-modulus zero of `cuspFunction 1 (E hk)` is
$q(\rho + 1) = -e^{-\pi\sqrt{3}}$. -/
theorem norm_qParam_eisensteinMaxImZero_eq_iff_of_four_or_eight {k : ℕ} (hk : 4 ≤ k)
    (hk2 : Even k) (hk48 : k = 4 ∨ k = 8) {q : ℂ} (hq : q ∈ Metric.ball 0 1)
    (hq0 : cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q = 0) :
    ‖q‖ = ‖Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ)‖ ↔
      q = -Real.exp (-Real.pi * Real.sqrt 3) := by
  have hz₀_rhoFD : eisensteinMaxImZero hk hk2 = UpperHalfPlane.rhoFD := by
    rcases hk48 with rfl | rfl
    · exact eisensteinMaxImZero_four
    · exact eisensteinMaxImZero_eight
  rw [hz₀_rhoFD, ← UpperHalfPlane.qParam_rhoFD]
  constructor
  · intro heq
    obtain ⟨w, γ, rfl, hγ, hz0, him_le₁⟩ :=
      exists_stdFd_zero_of_cuspFunction_eq_zero hk hk2 hq hq0
    have him_w : w.im = UpperHalfPlane.rhoFD.im := by
      rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_eq_exp] at heq
      simp only [UpperHalfPlane.coe_im, div_one] at heq
      exact mul_left_cancel₀ (by linarith [Real.pi_pos] : -2 * Real.pi ≠ 0) heq
    have him_le₂ : (γ • w).im ≤ UpperHalfPlane.rhoFD.im := by
      simpa only [hz₀_rhoFD] using im_le_im_eisensteinMaxImZero hk hk2 hγ hz0
    have hgz_eq : γ • w = UpperHalfPlane.rhoFD := by
      have hmax : ∀ u ∈ ModularGroup.stdFd, E (by omega : 3 ≤ k) u = 0 →
          u.im ≤ (γ • w).im := by
        intro u hu hu0
        have := im_le_im_eisensteinMaxImZero hk hk2 hu hu0
        rw [hz₀_rhoFD] at this
        linarith
      rw [eq_eisensteinMaxImZero_of_mem_stdFd hk hk2 hγ hz0 hmax, hz₀_rhoFD]
    have hw_eq : w = γ⁻¹ • UpperHalfPlane.rhoFD := by
      rw [← hgz_eq, inv_smul_smul]
    rw [hw_eq]
    exact ModularGroup.qParam_smul_rhoFD_eq_of_im_smul_eq (by rw [← hw_eq]; exact him_w)
  · rintro rfl
    rfl

/-- Equality characterization on the minimal $q$-circle when $k \ge 12$ and $4 \mid k$:
the minimal-modulus zeros of `cuspFunction 1 (E hk)` are the two complex conjugate points
$q(z_0)$ and $\overline{q(z_0)}$. -/
theorem norm_qParam_eisensteinMaxImZero_eq_iff_of_twelve_le {k : ℕ} (hk : 12 ≤ k) (hk2 : Even k)
    (hk4 : k % 4 = 0) {q : ℂ} (hq : q ∈ Metric.ball 0 1)
    (hq0 : cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q = 0) :
    ‖q‖ = ‖Function.Periodic.qParam 1 (eisensteinMaxImZero (by omega : 4 ≤ k) hk2 : ℂ)‖ ↔
      q = Function.Periodic.qParam 1 (eisensteinMaxImZero (by omega : 4 ≤ k) hk2 : ℂ) ∨
        q = star (Function.Periodic.qParam 1 (eisensteinMaxImZero (by omega : 4 ≤ k) hk2 : ℂ)) := by
  let z₀ := eisensteinMaxImZero (by omega : 4 ≤ k) hk2
  constructor
  · intro heq
    obtain ⟨w, γ, rfl, hγ, hz0, him_le₁⟩ :=
      exists_stdFd_zero_of_cuspFunction_eq_zero (by omega) hk2 hq hq0
    have him_w : w.im = z₀.im := by
      rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_eq_exp] at heq
      simp only [UpperHalfPlane.coe_im, div_one] at heq
      exact mul_left_cancel₀ (by linarith [Real.pi_pos] : -2 * Real.pi ≠ 0) heq
    have him_le₂ : (γ • w).im ≤ z₀.im :=
      im_le_im_eisensteinMaxImZero (by omega : 4 ≤ k) hk2 hγ hz0
    have hgz_eq : γ • w = z₀ := by
      have hmax : ∀ u ∈ ModularGroup.stdFd, E (by omega : 3 ≤ k) u = 0 →
          u.im ≤ (γ • w).im := fun u hu hu0 ↦
        (im_le_im_eisensteinMaxImZero (by omega : 4 ≤ k) hk2 hu hu0).trans (by linarith)
      exact eq_eisensteinMaxImZero_of_mem_stdFd (by omega : 4 ≤ k) hk2 hγ hz0 hmax
    have hw_eq : w = γ⁻¹ • z₀ := by
      rw [← hgz_eq, inv_smul_smul]
    rw [hw_eq]
    exact ModularGroup.qParam_smul_eq_or_star_of_im_smul_eq
      (eisensteinMaxImZero_mem_stdFdArc (by omega) hk2) (by rw [← hw_eq]; exact him_w)
  · rintro (rfl | rfl)
    · rfl
    · exact norm_star _

/-- Both $q(z_0)$ and $\overline{q(z_0)}$ are zeros of `cuspFunction 1 (E hk)`. -/
theorem cuspFunction_E_star_qParam_eisensteinMaxImZero {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))
      (star (Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ))) = 0 := by
  have hnorm : ‖(eisensteinMaxImZero hk hk2 : ℂ)‖ = 1 :=
    (ModularGroup.mem_stdFdArc_iff.mp (eisensteinMaxImZero_mem_stdFdArc hk hk2)).1
  rw [← ModularGroup.qParam_S_smul_of_norm_eq_one hnorm,
    SlashInvariantFormClass.eq_cuspFunction (E (by omega : 3 ≤ k))
      (ModularGroup.S • eisensteinMaxImZero hk hk2) one_mem_strictPeriods_SL one_ne_zero]
  have hinv : (⇑(E (by omega : 3 ≤ k)) ∣[(k : ℤ)] ModularGroup.S) =
      ⇑(E (by omega : 3 ≤ k)) :=
    (E (by omega : 3 ≤ k)).slash_action_eq'
      (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) ⟨ModularGroup.S, rfl⟩
  have hslash : E (by omega : 3 ≤ k) (ModularGroup.S • eisensteinMaxImZero hk hk2) =
      ((ModularGroup.S 1 0 : ℂ) * eisensteinMaxImZero hk hk2 + ModularGroup.S 1 1) ^ (k : ℤ) *
        E (by omega : 3 ≤ k) (eisensteinMaxImZero hk hk2) :=
    (slash_action_eq'_iff (k : ℤ) (⇑(E (by omega : 3 ≤ k))) ModularGroup.S
      (eisensteinMaxImZero hk hk2)).mp (congrFun hinv (eisensteinMaxImZero hk hk2))
  rw [hslash, E_eisensteinMaxImZero hk hk2, mul_zero]

/-- Derivative nonvanishing at $q(z_0)$: `deriv (cuspFunction 1 (E hk)) (qParam 1 z₀) ≠ 0`
if and only if $k \neq 8$. -/
theorem deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff {k : ℕ} (hk : 4 ≤ k)
    (hk2 : Even k) :
    deriv (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
        (Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ)) ≠ 0 ↔ k ≠ 8 := by
  rw [deriv_cuspFunction_ne_zero_iff_of_E_zero (by omega) hk2 (E_eisensteinMaxImZero hk hk2),
    orderOfVanishingAt_eisensteinMaxImZero_eq_one_iff hk hk2]

/-- Derivative nonvanishing at the conjugate minimal zero $\overline{q(z_0)}$ when
$k \ge 12$ and $4 \mid k$. -/
theorem deriv_cuspFunction_E_star_qParam_eisensteinMaxImZero_ne_zero {k : ℕ} (hk : 12 ≤ k)
    (hk2 : Even k) (hk4 : k % 4 = 0) :
    deriv (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
        (star (Function.Periodic.qParam 1 (eisensteinMaxImZero (by omega : 4 ≤ k) hk2 : ℂ))) ≠
      0 := by
  let z₀ := eisensteinMaxImZero (by omega : 4 ≤ k) hk2
  have hnorm : ‖(z₀ : ℂ)‖ = 1 :=
    (ModularGroup.mem_stdFdArc_iff.mp (eisensteinMaxImZero_mem_stdFdArc (by omega) hk2)).1
  rw [← ModularGroup.qParam_S_smul_of_norm_eq_one hnorm]
  have hS0 : E (by omega : 3 ≤ k) (ModularGroup.S • z₀) = 0 := by
    rw [← SlashInvariantFormClass.eq_cuspFunction (E (by omega : 3 ≤ k))
      (ModularGroup.S • z₀) one_mem_strictPeriods_SL one_ne_zero,
      ModularGroup.qParam_S_smul_of_norm_eq_one hnorm]
    exact cuspFunction_E_star_qParam_eisensteinMaxImZero (by omega) hk2
  rw [deriv_cuspFunction_ne_zero_iff_of_E_zero (by omega) hk2 hS0]
  have hord_smul :
      TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) (ModularGroup.S • z₀) =
        TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) z₀ := by
    rw [ModularGroup.sl_moeb]
    have hmem : (ModularGroup.S : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
    have hdet : 0 < (ModularGroup.S : GL (Fin 2) ℝ).val.det := by
      simp [ModularGroup.S, Matrix.det_fin_two]
    exact TauCeti.orderOfVanishingAt_smul (E (by omega : 3 ≤ k)) hmem hdet z₀
  rw [hord_smul, orderOfVanishingAt_eisensteinMaxImZero_eq_one_iff (by omega) hk2]
  omega

/-! ### 4. Concrete Low-Weight Witnesses ($k = 4, 6, 8, 12$) -/

/-- Weight-$4$ witness: `E₄` has unique minimal $q$-disc zero $-e^{-\pi\sqrt{3}}$ (simple),
$\mathrm{ord}_{\rho+1}(E_4) = 1$, and $E_4(i) \neq 0$. -/
theorem E₄_minimal_qZero_unique :
    (∀ q ∈ Metric.ball (0 : ℂ) 1, cuspFunction 1 (⇑E₄) q = 0 →
      Real.exp (-Real.pi * Real.sqrt 3) ≤ ‖q‖) ∧
    (∀ q ∈ Metric.ball (0 : ℂ) 1, cuspFunction 1 (⇑E₄) q = 0 →
      ‖q‖ = Real.exp (-Real.pi * Real.sqrt 3) → q = -Real.exp (-Real.pi * Real.sqrt 3)) ∧
    deriv (cuspFunction 1 (⇑E₄)) (-Real.exp (-Real.pi * Real.sqrt 3)) ≠ 0 ∧
    TauCeti.orderOfVanishingAt (⇑E₄) UpperHalfPlane.rhoFD = 1 := by
  have hnorm_q : ‖Function.Periodic.qParam 1 (UpperHalfPlane.rhoFD : ℂ)‖ =
      Real.exp (-Real.pi * Real.sqrt 3) := by
    rw [UpperHalfPlane.qParam_rhoFD, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨fun q hq hq0 ↦ ?_, fun q hq hq0 heq ↦ ?_, ?_, ?_⟩
  · have h := norm_qParam_eisensteinMaxImZero_le_of_cuspFunction_eq_zero
      (by norm_num : 4 ≤ 4) (by decide) hq hq0
    rwa [eisensteinMaxImZero_four, hnorm_q] at h
  · refine (norm_qParam_eisensteinMaxImZero_eq_iff_of_four_or_eight
      (by norm_num : 4 ≤ 4) (by decide) (Or.inl rfl) hq hq0).mp ?_
    rw [eisensteinMaxImZero_four, hnorm_q, heq]
  · have h := (deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff
      (by norm_num : 4 ≤ 4) (by decide)).mpr (by norm_num)
    rwa [eisensteinMaxImZero_four, UpperHalfPlane.qParam_rhoFD] at h
  · simpa using orderOfVanishingAt_E_rhoFD (by norm_num : 4 ≤ 4) (by decide)

/-- Weight-$6$ witness: `E₆` has unique minimal $q$-disc zero $e^{-2\pi}$ (simple),
$\mathrm{ord}_i(E_6) = 1$, and $E_6(\rho+1) \neq 0$. -/
theorem E₆_minimal_qZero_unique :
    (∀ q ∈ Metric.ball (0 : ℂ) 1, cuspFunction 1 (⇑E₆) q = 0 →
      Real.exp (-2 * Real.pi) ≤ ‖q‖) ∧
    (∀ q ∈ Metric.ball (0 : ℂ) 1, cuspFunction 1 (⇑E₆) q = 0 →
      ‖q‖ = Real.exp (-2 * Real.pi) → q = Real.exp (-2 * Real.pi)) ∧
    deriv (cuspFunction 1 (⇑E₆)) (Real.exp (-2 * Real.pi)) ≠ 0 ∧
    TauCeti.orderOfVanishingAt (⇑E₆) UpperHalfPlane.I = 1 := by
  have hz6 : eisensteinMaxImZero (by norm_num : 4 ≤ 6) (by decide) = UpperHalfPlane.I :=
    eisensteinMaxImZero_eq_I (by norm_num) (by decide) (by norm_num)
  have hnorm_q : ‖Function.Periodic.qParam 1 (UpperHalfPlane.I : ℂ)‖ =
      Real.exp (-2 * Real.pi) := by
    rw [UpperHalfPlane.qParam_I, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨fun q hq hq0 ↦ ?_, fun q hq hq0 heq ↦ ?_, ?_, ?_⟩
  · have h := norm_qParam_eisensteinMaxImZero_le_of_cuspFunction_eq_zero
      (by norm_num : 4 ≤ 6) (by decide) hq hq0
    rwa [hz6, hnorm_q] at h
  · refine (norm_qParam_eisensteinMaxImZero_eq_iff_of_mod_four_eq_two
      (by norm_num : 4 ≤ 6) (by decide) (by norm_num) hq hq0).mp ?_
    rw [hz6, hnorm_q, heq]
  · have h := (deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff
      (by norm_num : 4 ≤ 6) (by decide)).mpr (by norm_num)
    rwa [hz6, UpperHalfPlane.qParam_I] at h
  · simpa using orderOfVanishingAt_E_I (by norm_num : 4 ≤ 6) (by decide)

/-- Weight-$8$ witness: $E_8$ has unique minimal $q$-disc zero $-e^{-\pi\sqrt{3}}$, which is
a double zero ($\mathrm{ord}_{\rho+1}(E_8) = 2$ and derivative $0$). -/
theorem E₈_minimal_qZero_unique :
    (∀ q ∈ Metric.ball (0 : ℂ) 1, cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 8))) q = 0 →
      Real.exp (-Real.pi * Real.sqrt 3) ≤ ‖q‖) ∧
    (∀ q ∈ Metric.ball (0 : ℂ) 1, cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 8))) q = 0 →
      ‖q‖ = Real.exp (-Real.pi * Real.sqrt 3) → q = -Real.exp (-Real.pi * Real.sqrt 3)) ∧
    deriv (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 8)))) (-Real.exp (-Real.pi * Real.sqrt 3)) = 0 ∧
    TauCeti.orderOfVanishingAt (⇑(E (by norm_num : 3 ≤ 8))) UpperHalfPlane.rhoFD = 2 := by
  have hnorm_q : ‖Function.Periodic.qParam 1 (UpperHalfPlane.rhoFD : ℂ)‖ =
      Real.exp (-Real.pi * Real.sqrt 3) := by
    rw [UpperHalfPlane.qParam_rhoFD, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨fun q hq hq0 ↦ ?_, fun q hq hq0 heq ↦ ?_, ?_, ?_⟩
  · have h := norm_qParam_eisensteinMaxImZero_le_of_cuspFunction_eq_zero
      (by norm_num : 4 ≤ 8) (by decide) hq hq0
    rwa [eisensteinMaxImZero_eight, hnorm_q] at h
  · refine (norm_qParam_eisensteinMaxImZero_eq_iff_of_four_or_eight
      (by norm_num : 4 ≤ 8) (by decide) (Or.inr rfl) hq hq0).mp ?_
    rw [eisensteinMaxImZero_eight, hnorm_q, heq]
  · have h := deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff
      (by norm_num : 4 ≤ 8) (by decide)
    rw [eisensteinMaxImZero_eight, UpperHalfPlane.qParam_rhoFD] at h
    by_contra hne
    exact h.mp hne rfl
  · simpa using orderOfVanishingAt_E_rhoFD (by norm_num : 4 ≤ 8) (by decide)

/-- Weight-$12$ witness: $E_{12}$ has a unique zero $z_0 \in \mathrm{stdFdArc} \setminus
\{i, \rho+1\}$, yielding two distinct simple complex-conjugate minimal $q$-disc zeros
$q(z_0)$ and $\overline{q(z_0)}$. -/
theorem E₁₂_minimal_qZeros_distinct :
    let z₀ := eisensteinMaxImZero (by norm_num : 4 ≤ 12) (by decide)
    let q₀ := Function.Periodic.qParam 1 (z₀ : ℂ)
    z₀ ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} ∧
    star q₀ ≠ q₀ ∧
    deriv (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 12)))) q₀ ≠ 0 ∧
    deriv (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 12)))) (star q₀) ≠ 0 := by
  intro z₀ q₀
  have hz₀ := eisensteinMaxImZero_mem_stdFdArc_sdiff (by norm_num : 12 ≤ 12) (by decide)
    (by norm_num)
  have hnorm : ‖(z₀ : ℂ)‖ = 1 := (ModularGroup.mem_stdFdArc_iff.mp hz₀.1).1
  have hre_ge : 0 ≤ z₀.re := (ModularGroup.mem_stdFdArc_iff.mp hz₀.1).2.1
  have hre_le : z₀.re ≤ 1 / 2 := (ModularGroup.mem_stdFdArc_iff.mp hz₀.1).2.2
  have hre_pos : 0 < z₀.re := lt_of_le_of_ne hre_ge fun h0 ↦
    hz₀.2 (Or.inl (eq_I_of_re_eq_zero hnorm h0.symm))
  have hre_lt : z₀.re < 1 / 2 := lt_of_le_of_ne hre_le fun h1 ↦
    hz₀.2 (Or.inr (UpperHalfPlane.rhoFD_def ▸ eq_vadd_one_ρ_of_re_eq_half hnorm h1))
  have hq₀_im : q₀.im ≠ 0 := by
    dsimp [q₀]
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    have hre_add_im :
        2 * (Real.pi : ℂ) * Complex.I * (z₀ : ℂ) =
          ((-2 * Real.pi * z₀.im : ℝ) : ℂ) + ((2 * Real.pi * z₀.re : ℝ) : ℂ) * Complex.I := by
      rw [← UpperHalfPlane.re_add_im z₀]
      push_cast
      linear_combination (2 * Real.pi * z₀.im : ℂ) * Complex.I_sq
    rw [hre_add_im, Complex.exp_add, Complex.exp_ofReal_mul_I]
    simp only [← Complex.ofReal_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.I_im, Complex.I_re, zero_mul, add_zero, zero_add, mul_one,
      mul_zero]
    have hsin : 0 < Real.sin (2 * Real.pi * z₀.re) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    exact ne_of_gt (mul_pos (Real.exp_pos _) hsin)
  have hstar_ne : star q₀ ≠ q₀ := by
    intro h
    have him := congrArg Complex.im h
    change -q₀.im = q₀.im at him
    exact hq₀_im (by linarith)
  refine ⟨hz₀, hstar_ne, ?_, ?_⟩
  · exact (deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff
      (by norm_num : 4 ≤ 12) (by decide)).mpr (by norm_num)
  · exact deriv_cuspFunction_E_star_qParam_eisensteinMaxImZero_ne_zero
      (by norm_num : 12 ≤ 12) (by decide) (by norm_num)

end ModularForm

end
