module

public import PaperLib.Optimization.Combinatorial.MultilinearCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Optimization.Combinatorial.PipageRounding
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Monoid

/-!
# Piecewise-Differentiable Continuous Greedy ODE Approximation

This module proves the `(1 - 1 / e)` continuous greedy ordinary differential equation
approximation theorem for monotone submodular set functions under piecewise-differentiable
trajectories (allowing finitely many switching points `B : Set ℝ` where the greedy velocity jumps,
avoiding the Darboux constancy obstruction of everywhere-differentiable indicator velocities).

## Main results

* `PaperLib.Optimization.Submodular.monotoneOn_of_hasDerivAt_nonneg_diff_finite`: a continuous
  function on `[a, b]` with nonnegative derivative outside a finite set `B` is monotone on `[a, b]`.
* `PaperLib.Optimization.Submodular.sum_le_of_hasDerivAt_sum_le_diff_finite`: coordinate-sum bound
  `∑ e, x t e ≤ C * t` for a piecewise-differentiable trajectory starting at `0` whose velocity
  has coordinate sum at most `C` outside a finite set `B`.
* `PaperLib.Optimization.Submodular.continuousGreedy_piecewise_ode_approx`: `(1 - 1 / e)`
  multilinear-extension approximation bound for any piecewise-differentiable continuous greedy
  trajectory with velocity `v t ∈ [0, 1]^E` outside a finite exceptional set `B`.

## References

* Gruia Calinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák, *Maximizing a Monotone Submodular
  Function Subject to a Matroid Constraint*, SIAM J. Comput. 40(6):1740–1766 (2011),
  DOI `10.1137/080733991`.
* Jan Vondrák, *Optimal Approximation for the Submodular Welfare Problem in the Value Oracle
  Model*, Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008),
  pp. 67–74 (2008), DOI `10.1145/1374376.1374389`.
* Mohamad H. Kazma, Ahmad F. Taha, *Multilinear Extensions in Submodular Optimization for
  Optimal Sensor Scheduling in Nonlinear Networks*, arXiv:2408.03833 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization.Submodular

/-- A continuous function `φ : ℝ → ℝ` on `[a, b]` with nonnegative derivative at all points of
`(a, b) \ B` for a finite exceptional set `B` is monotone on `[a, b]`. -/
theorem monotoneOn_of_hasDerivAt_nonneg_diff_finite {φ : ℝ → ℝ} {a b : ℝ} {B : Set ℝ}
    (hB : B.Finite) (hcont : ContinuousOn φ (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b \ B, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt φ d t) :
    MonotoneOn φ (Set.Icc a b) := by
  let Bfin : Finset ℝ := hB.toFinset
  have haux : ∀ n : ℕ, ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      (Bfin.filter fun t ↦ x < t ∧ t < y).card = n → φ x ≤ φ y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hx hy hxy hcard
      by_cases hn : n = 0
      · subst hn
        have hnoB : ∀ t ∈ Set.Ioo x y, t ∉ B := by
          intro t ht htB
          have hmem : t ∈ Bfin.filter fun u ↦ x < u ∧ u < y :=
            Finset.mem_filter.mpr ⟨hB.mem_toFinset.mpr htB, ht.1, ht.2⟩
          exact Finset.notMem_empty t ((Finset.card_eq_zero.mp hcard) ▸ hmem)
        have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
        have hmono : MonotoneOn φ (Set.Icc x y) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc x y) (hcont.mono hsub) ?_ ?_
          · rw [interior_Icc]
            intro t ht
            obtain ⟨d, _, hd⟩ := hderiv t ⟨⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩,
              hnoB t ht⟩
            exact hd.differentiableAt.differentiableWithinAt
          · rw [interior_Icc]
            intro t ht
            obtain ⟨d, hd0, hd⟩ := hderiv t ⟨⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩,
              hnoB t ht⟩
            rwa [hd.deriv]
        exact hmono (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
      · have hpos : 0 < (Bfin.filter fun t ↦ x < t ∧ t < y).card :=
          hcard.symm ▸ Nat.pos_of_ne_zero hn
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        obtain ⟨_, hxc, hcy⟩ := Finset.mem_filter.mp hc
        have hc_mem : c ∈ Set.Icc a b := ⟨hx.1.trans hxc.le, hcy.le.trans hy.2⟩
        have hss1 : (Bfin.filter fun t ↦ x < t ∧ t < c) ⊂
            (Bfin.filter fun t ↦ x < t ∧ t < y) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨htB, hxt, htc⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr ⟨htB, hxt, htc.trans hcy⟩
          · have hc1 : c ∈ Bfin.filter fun t ↦ x < t ∧ t < c := heq ▸ hc
            exact lt_irrefl c (Finset.mem_filter.mp hc1).2.2
        have hss2 : (Bfin.filter fun t ↦ c < t ∧ t < y) ⊂
            (Bfin.filter fun t ↦ x < t ∧ t < y) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨htB, hct, hty⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr ⟨htB, hxc.trans hct, hty⟩
          · have hc2 : c ∈ Bfin.filter fun t ↦ c < t ∧ t < y := heq ▸ hc
            exact lt_irrefl c (Finset.mem_filter.mp hc2).2.1
        have hle1 := ih _ (hcard ▸ Finset.card_lt_card hss1) x c hx hc_mem hxc.le rfl
        have hle2 := ih _ (hcard ▸ Finset.card_lt_card hss2) c y hc_mem hy hcy.le rfl
        exact hle1.trans hle2
  intro x hx y hy hxy
  exact haux _ x y hx hy hxy rfl

/-- If a continuous trajectory `x : ℝ → E → ℝ` on `[0, 1]` starts at `0` and has coordinate sum
of velocity bounded by `C` outside a finite set `B`, then `∑ e, x t e ≤ C * t` on `[0, 1]`. -/
theorem sum_le_of_hasDerivAt_sum_le_diff_finite {E : Type*} [Fintype E]
    {B : Set ℝ} (hB : B.Finite) {x v : ℝ → E → ℝ} {C : ℝ}
    (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1)) (hx0 : x 0 = 0)
    (hx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ B, HasDerivAt x (v t) t)
    (hsum : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ B, ∑ e : E, v t e ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ e : E, x t e ≤ C * t := by
  let φ : ℝ → ℝ := fun s ↦ C * s - ∑ e : E, x s e
  have hsum_cont : ContinuousOn (fun s ↦ ∑ e : E, x s e) (Set.Icc (0 : ℝ) 1) := by
    classical
    induction (Finset.univ : Finset E) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert e s he ih =>
      simp only [Finset.sum_insert he]
      exact ((continuous_apply e).comp_continuousOn hx_cont).add ih
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul continuousOn_id).sub hsum_cont
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1 \ B, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt φ d s := by
    intro s hs
    have hsum_d : HasDerivAt (fun u ↦ ∑ e : E, x u e) (∑ e : E, v s e) s :=
      HasDerivAt.fun_sum fun e _ ↦ (hasDerivAt_pi.mp (hx_deriv s hs)) e
    have hmul_d : HasDerivAt (fun u ↦ C * u) C s := by
      simpa using (hasDerivAt_id s).const_mul C
    exact ⟨C - ∑ e : E, v s e, sub_nonneg.mpr (hsum s hs), hmul_d.sub hsum_d⟩
  have hmono := monotoneOn_of_hasDerivAt_nonneg_diff_finite hB hcont hderiv
  have h0t := hmono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
  have hφ0 : φ 0 = 0 := by simp [φ, hx0]
  rw [hφ0] at h0t
  linarith

/-- **Piecewise-Differentiable Continuous Greedy `(1 - 1 / e)` Approximation Bound**: for any
monotone submodular set function `f : Finset E → ℝ`, target family `ℐ`, and continuous trajectory
`x : ℝ → E → ℝ` on `[0, 1]` starting at `0` whose velocity `v t ∈ [0, 1]^E` outside a finite set
`B` dominates every `O ∈ ℐ` in gradient inner product, `x t ∈ [0, 1]^E` for all `t ∈ [0, 1]` and
`(1 - Real.exp (-1)) * (f O - f ∅) ≤ Optimization.multilinearExtension f (x 1) - f ∅`. -/
theorem continuousGreedy_piecewise_ode_approx {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hmono : Monotone f) (hsub : TauCeti.IsSubmodular f) (ℐ : Set (Finset E))
    {B : Set ℝ} (hB : B.Finite) {x v : ℝ → E → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1)) (hx0 : x 0 = 0)
    (hv_box : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ B, ∀ e, v t e ∈ Set.Icc (0 : ℝ) 1)
    (hx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ B, HasDerivAt x (v t) t)
    (hgreedy : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ B, ∀ O ∈ ℐ,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t) ≤
        ∑ s : E, v t s * Optimization.multilinearPartialDeriv f s (x t)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e, x t e ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ O ∈ ℐ,
        (1 - Real.exp (-1)) * (f O - f ∅) ≤
          Optimization.multilinearExtension f (x 1) - f ∅ := by
  have hx_box : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, x t e ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht e
    have hcont_e : ContinuousOn (fun s ↦ x s e) (Set.Icc (0 : ℝ) 1) :=
      (continuous_apply e).comp_continuousOn hx_cont
    have hmono_lo : MonotoneOn (fun s ↦ x s e) (Set.Icc (0 : ℝ) 1) :=
      monotoneOn_of_hasDerivAt_nonneg_diff_finite hB hcont_e fun s hs ↦
        ⟨v s e, (hv_box s hs e).1, (hasDerivAt_pi.mp (hx_deriv s hs)) e⟩
    have hlo : 0 ≤ x t e := by
      have h0t := hmono_lo (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
      simpa [hx0] using h0t
    have hmono_hi : MonotoneOn (fun s ↦ s - x s e) (Set.Icc (0 : ℝ) 1) :=
      monotoneOn_of_hasDerivAt_nonneg_diff_finite hB (continuousOn_id.sub hcont_e) fun s hs ↦
        ⟨1 - v s e, sub_nonneg.mpr (hv_box s hs e).2,
          (hasDerivAt_id s).sub ((hasDerivAt_pi.mp (hx_deriv s hs)) e)⟩
    have hhi : x t e ≤ 1 := by
      have h0t := hmono_hi (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
      simp only [hx0, Pi.zero_apply, sub_zero] at h0t
      linarith [ht.2]
    exact ⟨hlo, hhi⟩
  let f' : Finset E → ℝ := fun S ↦ f S - f ∅
  have hf' : IsPolymatroidFn f' := by
    rw [isPolymatroidFn_iff]
    refine ⟨sub_self (f ∅), fun S T hST ↦ sub_le_sub_right (hmono hST) (f ∅),
      (TauCeti.isSubmodular_def _).mpr fun S T ↦ ?_⟩
    have hST := hsub.apply S T
    dsimp only [f']
    linarith
  have hF' : ∀ y : E → ℝ,
      Optimization.multilinearExtension f' y = Optimization.multilinearExtension f y - f ∅ :=
    fun y ↦ by rw [Optimization.multilinearExtension_sub, Optimization.multilinearExtension_const]
  have hpd' : ∀ (s : E) (y : E → ℝ),
      Optimization.multilinearPartialDeriv f' s y = Optimization.multilinearPartialDeriv f s y := by
    intro s y
    rw [Optimization.multilinearPartialDeriv_eq_update_sub,
      Optimization.multilinearPartialDeriv_eq_update_sub, hF', hF']
    ring
  refine ⟨hx_box, fun O hO ↦ ?_⟩
  let F : (E → ℝ) → ℝ := Optimization.multilinearExtension f
  let g : ℝ → ℝ := fun t ↦ Real.exp t * (F (x t) - f O)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    Real.continuous_exp.continuousOn.mul
      (((Optimization.continuous_multilinearExtension f).comp_continuousOn hx_cont).sub
        continuousOn_const)
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ B, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d t := by
    intro t ht
    have hcomp := (Optimization.hasFDerivAt_multilinearExtension f (x t)).comp_hasDerivAt t
      (hx_deriv t ht)
    have hval : (∑ e : E, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).smulRight
        (Optimization.multilinearPartialDeriv f e (x t))) (v t) =
        ∑ s : E, v t s * Optimization.multilinearPartialDeriv f s (x t) := by
      simp [ContinuousLinearMap.smulRight_apply]
    rw [hval] at hcomp
    have hgt := (Real.hasDerivAt_exp t).mul (hcomp.sub_const (f O))
    refine ⟨_, ?_, hgt⟩
    have hdom' := hf'.sub_multilinearExtension_le_sum_partialDeriv
      (hx_box t (Set.Ioo_subset_Icc_self ht.1)) O
    have hdom : f O - F (x t) ≤ ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t) := by
      simp only [f', hF', hpd'] at hdom'
      dsimp only [F]
      linarith
    have hgr := hgreedy t ht O hO
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    dsimp only [Function.comp_apply]
    nlinarith
  have hg_mono := monotoneOn_of_hasDerivAt_nonneg_diff_finite hB hg_cont hg_deriv
  have h01 := hg_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hg0 : g 0 = f ∅ - f O := by
    simp [g, F, hx0, Optimization.multilinearExtension_zero_vec]
  have hg1 : g 1 = Real.exp 1 * (F (x 1) - f O) := rfl
  rw [hg0, hg1] at h01
  have hmul := mul_le_mul_of_nonneg_left h01 (Real.exp_pos (-1)).le
  have hexp_cancel : Real.exp (-1) * (Real.exp 1 * (F (x 1) - f O)) = F (x 1) - f O := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  dsimp only [F] at hmul
  linarith [show (1 - Real.exp (-1)) * (f O - f ∅) =
    (f O - f ∅) + Real.exp (-1) * (f ∅ - f O) by ring]

/-- Non-vacuity witness for piecewise-differentiable continuous greedy with an interior switching
point `t = 1 / 2` on `Fin 3`. -/
example :
    let f : Finset (Fin 3) → ℝ := fun S ↦ (S.card : ℝ)
    let ℐ : Set (Finset (Fin 3)) := {S | S.card ≤ 1}
    let x : ℝ → Fin 3 → ℝ := fun t ↦
      ![min t (1 / 2 : ℝ), max (t - (1 / 2 : ℝ)) 0, 0]
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : Fin 3, x t e ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ O ∈ ℐ, (1 - Real.exp (-1)) * (f O - f ∅) ≤
        Optimization.multilinearExtension f (x 1) - f ∅ := by
  intro f ℐ x
  let v : ℝ → Fin 3 → ℝ := fun t ↦
    if t < (1 / 2 : ℝ) then ![(1 : ℝ), 0, 0] else ![0, 1, 0]
  have hmono : Monotone f := fun S T hST ↦ by
    change (S.card : ℝ) ≤ (T.card : ℝ)
    exact_mod_cast Finset.card_le_card hST
  have hsub : TauCeti.IsSubmodular f := (TauCeti.isSubmodular_def _).mpr fun S T ↦ by
    change ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ) ≤ (S.card : ℝ) + (T.card : ℝ)
    exact_mod_cast (Finset.card_union_add_card_inter S T).le
  have hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1) := by
    refine Continuous.continuousOn ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_id.min continuous_const
    · exact (continuous_id.sub continuous_const).max continuous_const
    · exact continuous_const
  have hx0 : x 0 = 0 := by
    ext i
    fin_cases i <;> norm_num [x]
  have hv_box : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, ∀ e : Fin 3,
      v t e ∈ Set.Icc (0 : ℝ) 1 := by
    intro t _ e
    dsimp only [v]
    split_ifs <;> fin_cases e <;> norm_num
  have hx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, HasDerivAt x (v t) t := by
    intro t ht
    have hne : t ≠ (1 / 2 : ℝ) := ht.2
    rw [hasDerivAt_pi]
    intro i
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnhds : ∀ᶠ s in nhds t, s < (1 / 2 : ℝ) := eventually_lt_nhds hlt
      have hv_eq : v t = ![(1 : ℝ), 0, 0] := by
        dsimp only [v]; split_ifs with h
        · rfl
        · exact absurd hlt h
      rw [hv_eq]
      fin_cases i
      · have heq : (fun s ↦ x s 0) =ᶠ[nhds t] id :=
          hnhds.mono fun s hs ↦ by dsimp only [x, id]; exact min_eq_left hs.le
        simpa using (hasDerivAt_id t).congr_of_eventuallyEq heq
      · have heq : (fun s ↦ x s 1) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
          hnhds.mono fun s hs ↦ by dsimp only [x]; exact max_eq_right (sub_nonpos.mpr hs.le)
        simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
      · simpa [x] using hasDerivAt_const t (0 : ℝ)
    · have hnhds : ∀ᶠ s in nhds t, (1 / 2 : ℝ) < s := eventually_gt_nhds hgt
      have hv_eq : v t = ![(0 : ℝ), 1, 0] := by
        dsimp only [v]; split_ifs with h
        · exact absurd h (not_lt.mpr hgt.le)
        · rfl
      rw [hv_eq]
      fin_cases i
      · have heq : (fun s ↦ x s 0) =ᶠ[nhds t] fun _ ↦ (1 / 2 : ℝ) :=
          hnhds.mono fun s hs ↦ by dsimp only [x]; exact min_eq_right hs.le
        simpa using (hasDerivAt_const t (1 / 2 : ℝ)).congr_of_eventuallyEq heq
      · have heq : (fun s ↦ x s 1) =ᶠ[nhds t] fun s ↦ s - (1 / 2 : ℝ) :=
          hnhds.mono fun s hs ↦ by dsimp only [x]; exact max_eq_left (sub_nonneg.mpr hs.le)
        simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq heq
      · simpa [x] using hasDerivAt_const t (0 : ℝ)
  have hpd : ∀ (s : Fin 3) (y : Fin 3 → ℝ),
      Optimization.multilinearPartialDeriv f s y = 1 := by
    intro s y
    rw [Optimization.multilinearPartialDeriv_eq_update_sub,
      Optimization.multilinearExtension_card, Optimization.multilinearExtension_card]
    fin_cases s <;> simp [Fin.sum_univ_three]
  have hgreedy : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}, ∀ O ∈ ℐ,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t) ≤
        ∑ s : Fin 3, v t s * Optimization.multilinearPartialDeriv f s (x t) := by
    intro t _ O hO
    simp only [hpd, mul_one, Finset.sum_const, nsmul_eq_mul]
    have hsum : ∑ s : Fin 3, v t s = 1 := by
      dsimp only [v]
      split_ifs <;> norm_num [Fin.sum_univ_three]
    rw [hsum]
    exact_mod_cast hO
  exact continuousGreedy_piecewise_ode_approx hmono hsub ℐ (Set.finite_singleton (1 / 2 : ℝ))
    hx_cont hx0 hv_box hx_deriv hgreedy

end PaperLib.Optimization.Submodular
