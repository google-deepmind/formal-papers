module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.BoxPatching

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical Patching and the Local-to-Global Positive-Tuple Criterion

This module proves the Einsiedler–Mouat–Tuncel local-to-global patching theorem for submodules
`M ⊆ (ℝ[X₁^{±1}, ..., Xₖ^{±1}])ⁿ` (`k ≥ 1`): `M` contains a coefficientwise positive Laurent tuple
if and only if:
1. `ExistPosOnBox M (1 / N) N` holds for every positive integer `N`, and
2. for every nonzero direction `v : Fin k → ℝ`, there exists `f ∈ M` whose coordinatewise initial
   forms `laurentInitialForm v (f i)` are all positive Laurent polynomials.

The proof combines:
* spherical net patching on the unit sphere to assemble a single `F_∞ ∈ M` whose directional
  initial form is positive in every nonzero direction `v`;
* an asymptotic lower bound for `F_∞` outside a large logarithmic box `[-R₀, R₀]ᵏ`, combined with
  box patching (`exists_mem_evalLaurent_pos_on_box`) and a positive radial cutoff Laurent
  polynomial `P` to glue `F_box + P^T • F_∞ ∈ M` positive everywhere on `(0, ∞)ᵏ` with all
  directional initial forms positive;
* Handelman's theorem (`exists_pos_smul_isPosLaurentTuple_of_eval_pos_of_initialForm_pos`) to
  produce a positive Laurent multiplier `u` with `u • (F_box + P^T • F_∞)` coefficientwise positive.

## Main declarations

* `PaperLib.exists_mem_forall_initialForm_pos`: spherical net patching from pointwise directional
  initial-form positivity to a single `F_∞ ∈ M` with positive initial forms in all nonzero
  directions.
* `PaperLib.exists_isPosLaurentTuple_iff_box_and_dir`: main local-to-global criterion for positive
  Laurent tuples in submodules (`k ≥ 1`).

## References

* M. Einsiedler, R. Mouat, and S. Tuncel, *When Does a Submodule of
  $(\mathbb{R}[x_1, \dots, x_k])^n$ Contain a Positive Element?*, Monatshefte für Mathematik 140
  (2003), no. 4, 267–283, Proposition 4.4 and Theorem 4.5.
* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open BigOperators

namespace PaperLib

section Patching

variable {k : ℕ}

/-! ### 1. Spherical Net Patching for All-Direction Positive Initial Forms -/

/-- Spherical net patching: if `k ≥ 1` and for every nonzero direction `v : Fin k → ℝ` there exists
`f ∈ M` with all coordinatewise initial forms `laurentInitialForm v (f i)` positive, then there
exists a single `F_∞ ∈ M` whose coordinatewise initial forms are positive in every nonzero
direction. -/
theorem exists_mem_forall_initialForm_pos {n : ℕ} (hk : 1 ≤ k)
    (M : Submodule (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
      (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)))
    (hdir : ∀ v : Fin k → ℝ, v ≠ 0 → ∃ f ∈ M,
      ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v (f i))) :
    ∃ F ∈ M, ∀ v : Fin k → ℝ, v ≠ 0 →
      ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v (F i)) := by
  classical
  by_cases hn : n = 0
  · subst hn
    exact ⟨0, M.zero_mem, fun _ _ i ↦ Fin.elim0 i⟩
  let S : Set (Fin k → ℝ) := { v : Fin k → ℝ | ∑ j : Fin k, (v j) ^ 2 = 1 }
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).pow 2) continuous_const
  have hS_sub : S ⊆ Set.univ.pi fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1 := by
    intro v hv j _
    have hsq : (v j) ^ 2 ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun i : Fin k ↦ (v i) ^ 2)
        (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ j)
      linarith [show ∑ i : Fin k, (v i) ^ 2 = 1 from hv]
    exact ⟨by nlinarith [sq_nonneg (v j + 1)], by nlinarith [sq_nonneg (v j - 1)]⟩
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_ne_zero : ∀ v ∈ S, v ≠ 0 := by
    intro v hv h0
    have hsum0 : ∑ j : Fin k, (v j) ^ 2 = 0 := by simp [h0]
    have hsum1 : ∑ j : Fin k, (v j) ^ 2 = 1 := hv
    linarith
  -- For each `v ∈ S`, find `f_v ∈ M` and radius `r_v > 0` with `B_∞(v, r_v) ⊆ U(f_v)`.
  have hball_exists : ∀ v ∈ S, ∃ f ∈ M, ∃ r : ℝ, 0 < r ∧
      ∀ w : Fin k → ℝ, (∀ j : Fin k, |w j - v j| < r) →
        ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm w (f i)) := by
    intro v hv
    obtain ⟨f, hfM, hfpos⟩ := hdir v (hS_ne_zero v hv)
    have hUopen : IsOpen { w : Fin k → ℝ |
        ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm w (f i)) } := by
      have hEq : { w : Fin k → ℝ |
          ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm w (f i)) } =
          ⋂ i : Fin n, { w : Fin k → ℝ |
            AddMonoidAlgebra.IsPosLaurent (laurentInitialForm w (f i)) } := by
        ext w; simp
      rw [hEq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_setOf_isPosLaurent_laurentInitialForm (f i)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUopen v hfpos
    refine ⟨f, hfM, r, hr_pos, fun w hw ↦ hr_sub ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro j
    rw [Real.dist_eq]
    exact hw j
  let fChoice : S → (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :=
    fun v ↦ Classical.choose (hball_exists v.val v.property)
  let rChoice : S → ℝ :=
    fun v ↦ Classical.choose (Classical.choose_spec (hball_exists v.val v.property)).2
  have hchoice_spec : ∀ v : S, fChoice v ∈ M ∧ 0 < rChoice v ∧
      ∀ w : Fin k → ℝ, (∀ j : Fin k, |w j - v.val j| < rChoice v) →
        ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm w (fChoice v i)) :=
    fun v ↦
      ⟨(Classical.choose_spec (hball_exists v.val v.property)).1,
        Classical.choose_spec (Classical.choose_spec (hball_exists v.val v.property)).2⟩
  -- Cover `S` by half-radius balls `B_∞(v, rChoice v / 2)`.
  have hhalf_open : ∀ v : S,
      IsOpen { w : Fin k → ℝ | ∀ j : Fin k, |w j - v.val j| < rChoice v / 2 } := by
    intro v
    have hEq : { w : Fin k → ℝ | ∀ j : Fin k, |w j - v.val j| < rChoice v / 2 } =
        ⋂ j : Fin k, { w : Fin k → ℝ | |w j - v.val j| < rChoice v / 2 } := by
      ext w; simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt ((continuous_apply j).sub continuous_const).abs continuous_const
  obtain ⟨sFin, hsCov⟩ := hS_compact.elim_finite_subcover
    (fun v : S ↦ { w : Fin k → ℝ | ∀ j : Fin k, |w j - v.val j| < rChoice v / 2 })
    hhalf_open
    (fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, fun j ↦ by
      simp [half_pos (hchoice_spec ⟨v, hv⟩).2.1]⟩)
  have hsFin_ne : sFin.Nonempty := by
    let e0 : Fin k → ℝ := fun j ↦ if j.val = 0 then 1 else 0
    have he0S : e0 ∈ S := by
      change ∑ j : Fin k, (e0 j) ^ 2 = 1
      rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
      · simp [e0]
      · intro j _ hj
        have hval : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        simp [e0, hval]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    obtain ⟨v, hv, _⟩ := Set.mem_iUnion₂.mp (hsCov he0S)
    exact ⟨v, hv⟩
  let δ : ℝ := sFin.inf' hsFin_ne fun v ↦ rChoice v / 2
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff hsFin_ne).mpr fun v _ ↦ half_pos (hchoice_spec v).2.1
  let ε : ℝ := min (1 / 4 : ℝ) (δ ^ 2 / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le2 : ε ≤ δ ^ 2 / 4 := min_le_right _ _
  -- Cover `S` by fine balls of radius `ε / (4 * k)`.
  let ρ : ℝ := ε / (4 * (k : ℝ))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_open : ∀ w : S, IsOpen { v : Fin k → ℝ | ∀ j : Fin k, |v j - w.val j| < ρ } := by
    intro w
    have hEq : { v : Fin k → ℝ | ∀ j : Fin k, |v j - w.val j| < ρ } =
        ⋂ j : Fin k, { v : Fin k → ℝ | |v j - w.val j| < ρ } := by
      ext v; simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt ((continuous_apply j).sub continuous_const).abs continuous_const
  obtain ⟨pFin, hpCov⟩ := hS_compact.elim_finite_subcover
    (fun w : S ↦ { v : Fin k → ℝ | ∀ j : Fin k, |v j - w.val j| < ρ })
    hρ_open
    (fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, fun j ↦ by simp [hρ_pos]⟩)
  have hpFin_ne : pFin.Nonempty := by
    let e0 : Fin k → ℝ := fun j ↦ if j.val = 0 then 1 else 0
    have he0S : e0 ∈ S := by
      change ∑ j : Fin k, (e0 j) ^ 2 = 1
      rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
      · simp [e0]
      · intro j _ hj
        have hval : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        simp [e0, hval]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.mp (hpCov he0S)
    exact ⟨w, hw⟩
  have hpFin_univ_ne : (Finset.univ : Finset pFin).Nonempty :=
    ⟨⟨hpFin_ne.choose, hpFin_ne.choose_spec⟩, Finset.mem_univ _⟩
  -- For each net point `w ∈ pFin`, assign `tMap w ∈ sFin` with `w ∈ B_∞(tMap w, r / 2)`.
  have ht_exists : ∀ w : pFin, ∃ v ∈ sFin, ∀ j : Fin k, |w.val.val j - v.val j| < rChoice v / 2 :=
    fun w ↦ by simpa using Set.mem_iUnion₂.mp (hsCov w.val.property)
  let tMap : pFin → S := fun w ↦ Classical.choose (ht_exists w)
  have htMap_spec : ∀ w : pFin, tMap w ∈ sFin ∧
      ∀ j : Fin k, |w.val.val j - (tMap w).val j| < rChoice (tMap w) / 2 :=
    fun w ↦ Classical.choose_spec (ht_exists w)
  -- Choose integer grid scale `L ≥ 1` with `(k : ℝ) / L ≤ ε / 8`.
  obtain ⟨L, hL⟩ := exists_nat_gt (8 * (k : ℝ) / ε)
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hL0, Nat.cast_zero] at hL
    have : 0 < 8 * (k : ℝ) / ε := by positivity
    linarith
  have hkL : (k : ℝ) / (L : ℝ) < ε / 8 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hL_pos)]
    have h1 : 8 * (k : ℝ) < (L : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hL
    linarith
  -- Integer exponent vectors `mVec w` approximating `L * w`.
  let mVec : pFin → (Fin k →₀ ℤ) := fun w ↦
    Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ ⌊(L : ℝ) * w.val.val j⌋
  have hmVec_approx : ∀ (w : pFin) (j : Fin k),
      |(mVec w j : ℝ) / (L : ℝ) - w.val.val j| ≤ 1 / (L : ℝ) := by
    intro w j
    have hval : mVec w j = ⌊(L : ℝ) * w.val.val j⌋ := rfl
    rw [hval]
    have hfl1 : ((⌊(L : ℝ) * w.val.val j⌋ : ℤ) : ℝ) ≤ (L : ℝ) * w.val.val j := Int.floor_le _
    have hfl2 : (L : ℝ) * w.val.val j - 1 < ((⌊(L : ℝ) * w.val.val j⌋ : ℤ) : ℝ) :=
      sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _)
    have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,
        show -(1 / (L : ℝ)) + w.val.val j = ((L : ℝ) * w.val.val j - 1) / (L : ℝ) by
          field_simp [hLp.ne']; ring]
      exact div_le_div_of_nonneg_right hfl2.le hLp.le
    · rw [sub_le_iff_le_add]
      have h1 : ((⌊(L : ℝ) * w.val.val j⌋ : ℤ) : ℝ) / (L : ℝ) ≤ w.val.val j :=
        (div_le_iff₀ hLp).mpr (by linarith)
      linarith [show (0 : ℝ) ≤ 1 / (L : ℝ) by positivity]
  -- Uniform bound on `|laurentWeightedDeg v (fChoice (tMap w) i)|` for `v ∈ S`.
  let degBoundOf : AddMonoidAlgebra ℝ (Fin k →₀ ℤ) → ℝ := fun g ↦
    ∑ m ∈ g.coeff.support, ∑ j : Fin k, |(m j : ℝ)|
  have hdegBound : ∀ (v : Fin k → ℝ), v ∈ S → ∀ (g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)),
      |laurentWeightedDeg v g| ≤ degBoundOf g := by
    intro v hv g
    by_cases hg : g = 0
    · subst hg
      rw [laurentWeightedDeg_zero, abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · obtain ⟨m, hm, hdeg⟩ := exists_mem_support_laurentWeight_eq v hg
      rw [← hdeg, laurentWeight_def]
      calc
        |∑ j : Fin k, v j * (m j : ℝ)| ≤ ∑ j : Fin k, |v j * (m j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, |(m j : ℝ)| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hv1 : |v j| ≤ 1 := abs_le.mpr (hS_sub hv j (Set.mem_univ j))
          calc
            |v j| * |(m j : ℝ)| ≤ 1 * |(m j : ℝ)| :=
              mul_le_mul_of_nonneg_right hv1 (abs_nonneg _)
            _ = |(m j : ℝ)| := one_mul _
        _ ≤ degBoundOf g := Finset.single_le_sum
            (f := fun m' : Fin k →₀ ℤ ↦ ∑ j : Fin k, |(m' j : ℝ)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hm
  let Mdeg : ℝ := 1 + ∑ w : pFin, ∑ i : Fin n, degBoundOf (fChoice (tMap w) i)
  have hMdeg_le : ∀ (v : Fin k → ℝ), v ∈ S → ∀ (w : pFin) (i : Fin n),
      |laurentWeightedDeg v (fChoice (tMap w) i)| ≤ Mdeg := by
    intro v hv w i
    have h1 := hdegBound v hv (fChoice (tMap w) i)
    have h2 : degBoundOf (fChoice (tMap w) i) ≤
        ∑ i' : Fin n, degBoundOf (fChoice (tMap w) i') :=
      Finset.single_le_sum (f := fun i' : Fin n ↦ degBoundOf (fChoice (tMap w) i'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          abs_nonneg _) (Finset.mem_univ i)
    have h3 : (∑ i' : Fin n, degBoundOf (fChoice (tMap w) i')) ≤
        ∑ w' : pFin, ∑ i' : Fin n, degBoundOf (fChoice (tMap w') i') :=
      Finset.single_le_sum (f := fun w' : pFin ↦ ∑ i' : Fin n, degBoundOf (fChoice (tMap w') i'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
    linarith
  -- Choose large `N : ℕ` so `N * (L * ε / 2) > 2 * Mdeg + 1`.
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * Mdeg + 1) / ((L : ℝ) * ε / 2))
  have hN_mul : 2 * Mdeg + 1 < (N : ℝ) * ((L : ℝ) * ε / 2) :=
    (div_lt_iff₀ (by positivity)).mp hN
  let term : pFin → (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) := fun w ↦
    AddMonoidAlgebra.single ((N : ℤ) • mVec w) (1 : ℝ) • fChoice (tMap w)
  let F : Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ) := ∑ w : pFin, term w
  refine ⟨F, M.sum_mem fun w _ ↦ M.smul_mem _ (hchoice_spec (tMap w)).1, fun v hv i ↦ ?_⟩
  -- Scale `v ≠ 0` to `v₀ ∈ S`.
  have hnorm_pos : 0 < ∑ j : Fin k, (v j) ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (v j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  let rNorm : ℝ := Real.sqrt (∑ j : Fin k, (v j) ^ 2)
  have hrNorm_pos : 0 < rNorm := Real.sqrt_pos.mpr hnorm_pos
  let v₀ : Fin k → ℝ := rNorm⁻¹ • v
  have hv₀S : v₀ ∈ S := by
    change ∑ j : Fin k, (rNorm⁻¹ * v j) ^ 2 = 1
    have hmul : ∑ j : Fin k, (rNorm⁻¹ * v j) ^ 2 =
        (rNorm ^ 2)⁻¹ * ∑ j : Fin k, (v j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, inv_pow]
    rw [hmul, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  rw [show v = rNorm • v₀ by
    ext j; simp [v₀, smul_eq_mul, mul_inv_cancel_left₀ hrNorm_pos.ne'],
    laurentInitialForm_smul_dir hrNorm_pos]
  -- Evaluate `laurentInitialForm v₀ (F i)` via `laurentInitialForm_pos_finset_sum`.
  have hFi : F i = ∑ w : pFin, term w i := by simp [F, Finset.sum_apply]
  rw [hFi]
  let dMax : ℝ := Finset.univ.sup' hpFin_univ_ne fun w : pFin ↦
    laurentWeightedDeg v₀ (term w i)
  have hmax_pos : ∀ w : pFin, laurentWeightedDeg v₀ (term w i) = dMax →
      AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v₀ (term w i)) := by
    intro w hw_max
    -- Pick a net point `w_b ∈ pFin` within `ρ` of `v₀`.
    obtain ⟨wb, hwb_mem, hwb_close⟩ := Set.mem_iUnion₂.mp (hpCov hv₀S)
    let wbP : pFin := ⟨wb, hwb_mem⟩
    -- Compare `dot v₀ wb` and `dot v₀ w`.
    have hdot_wb : 1 - ε / 8 ≤ ∑ j : Fin k, v₀ j * wb.val j := by
      have hdiff_sq : ∑ j : Fin k, (v₀ j - wb.val j) ^ 2 ≤ ε / 4 := by
        calc
          ∑ j : Fin k, (v₀ j - wb.val j) ^ 2 ≤ ∑ _j : Fin k, ρ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← sq_abs (v₀ j - wb.val j)]
            exact sq_le_sq' (by linarith [abs_nonneg (v₀ j - wb.val j), hwb_close j])
              (hwb_close j).le
          _ = (k : ℝ) * ρ ^ 2 := by simp
          _ ≤ ε / 4 := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have h1 : (k : ℝ) * ρ ^ 2 = ε ^ 2 / (16 * (k : ℝ)) := by
              simp only [ρ]; field_simp [(Nat.cast_pos.mpr hk).ne']; ring
            rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
      have hid : ∑ j : Fin k, (v₀ j - wb.val j) ^ 2 =
          (∑ j : Fin k, (v₀ j) ^ 2) + (∑ j : Fin k, (wb.val j) ^ 2) -
            2 * ∑ j : Fin k, v₀ j * wb.val j := by
        have h1 : ∀ j : Fin k, (v₀ j - wb.val j) ^ 2 =
            (v₀ j) ^ 2 + (wb.val j) ^ 2 - 2 * (v₀ j * wb.val j) := fun j ↦ by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      have hv1 : ∑ j : Fin k, (v₀ j) ^ 2 = 1 := hv₀S
      have hwb1 : ∑ j : Fin k, (wb.val j) ^ 2 = 1 := wb.property
      linarith
    have hdot_approx : ∀ u : pFin,
        |laurentWeight v₀ (mVec u) / (L : ℝ) - ∑ j : Fin k, v₀ j * u.val.val j| ≤
          (k : ℝ) / (L : ℝ) := by
      intro u
      have hrewrite : laurentWeight v₀ (mVec u) / (L : ℝ) - ∑ j : Fin k, v₀ j * u.val.val j =
          ∑ j : Fin k, v₀ j * ((mVec u j : ℝ) / (L : ℝ) - u.val.val j) := by
        rw [laurentWeight_def, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrewrite]
      calc
        |∑ j : Fin k, v₀ j * ((mVec u j : ℝ) / (L : ℝ) - u.val.val j)|
            ≤ ∑ j : Fin k, |v₀ j * ((mVec u j : ℝ) / (L : ℝ) - u.val.val j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (1 / (L : ℝ)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              have hvj : |v₀ j| ≤ 1 := abs_le.mpr (hS_sub hv₀S j (Set.mem_univ j))
              calc
                |v₀ j| * |(mVec u j : ℝ) / (L : ℝ) - u.val.val j|
                    ≤ 1 * (1 / (L : ℝ)) :=
                      mul_le_mul hvj (hmVec_approx u j) (abs_nonneg _) zero_le_one
                _ = 1 / (L : ℝ) := one_mul _
        _ = (k : ℝ) / (L : ℝ) := by simp [div_eq_mul_inv]
    -- Show `∑ j, v₀ j * w.1.1 j > 1 - ε`.
    have hdot_w : 1 - ε < ∑ j : Fin k, v₀ j * w.val.val j := by
      by_contra hle
      push Not at hle
      have hwb_lb : 1 - ε / 4 < laurentWeight v₀ (mVec wbP) / (L : ℝ) := by
        have := (abs_sub_le_iff.mp (hdot_approx wbP)).2
        linarith
      have hw_ub : laurentWeight v₀ (mVec w) / (L : ℝ) < 1 - 7 * ε / 8 := by
        have := (abs_sub_le_iff.mp (hdot_approx w)).1
        linarith
      have hdiff_m :
          (L : ℝ) * ε / 2 < laurentWeight v₀ (mVec wbP) - laurentWeight v₀ (mVec w) := by
        have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
        have hdiv :
            ε / 2 < (laurentWeight v₀ (mVec wbP) - laurentWeight v₀ (mVec w)) / (L : ℝ) := by
          rw [sub_div]; linarith
        have := (lt_div_iff₀ hLp).mp hdiv
        linarith
      have hdeg_eq : ∀ u : pFin, laurentWeightedDeg v₀ (term u i) =
          (N : ℝ) * laurentWeight v₀ (mVec u) + laurentWeightedDeg v₀ (fChoice (tMap u) i) := by
        intro u
        change laurentWeightedDeg v₀ (AddMonoidAlgebra.single ((N : ℤ) • mVec u) (1 : ℝ) *
          fChoice (tMap u) i) = _
        have hfne : fChoice (tMap u) i ≠ 0 := by
          have hpos := (hchoice_spec (tMap u)).2.2 (tMap u).val
            (fun j ↦ by simp [(hchoice_spec (tMap u)).2.1]) i
          intro h0; rw [h0, laurentInitialForm_zero] at hpos; exact hpos.ne_zero rfl
        rw [laurentWeightedDeg_single_mul v₀ _ one_ne_zero hfne]
        congr 1
        simp only [laurentWeight_def, smul_apply, zsmul_eq_mul, Int.cast_mul,
          Int.cast_natCast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hle_max :
          laurentWeightedDeg v₀ (term wbP i) ≤ laurentWeightedDeg v₀ (term w i) := by
        rw [hw_max]
        exact Finset.le_sup' (fun u : pFin ↦ laurentWeightedDeg v₀ (term u i))
          (Finset.mem_univ wbP)
      rw [hdeg_eq wbP, hdeg_eq w] at hle_max
      have hb1 := (abs_le.mp (hMdeg_le v₀ hv₀S w i)).2
      have hb2 := (abs_le.mp (hMdeg_le v₀ hv₀S wbP i)).1
      have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hmul_gap : (N : ℝ) * ((L : ℝ) * ε / 2) ≤
          (N : ℝ) * (laurentWeight v₀ (mVec wbP) - laurentWeight v₀ (mVec w)) :=
        mul_le_mul_of_nonneg_left hdiff_m.le hNpos
      linarith
    -- From `dot v₀ w > 1 - ε`, deduce `∀ j, |v₀ j - w.1.1 j| < δ`, so `v₀ ∈ B_∞(tMap w, r)`.
    have hv₀_close_t : ∀ j : Fin k, |v₀ j - (tMap w).val j| < rChoice (tMap w) := by
      intro j
      have hsq_sum : ∑ j' : Fin k, (v₀ j' - w.val.val j') ^ 2 < 2 * ε := by
        have hid : ∑ j' : Fin k, (v₀ j' - w.val.val j') ^ 2 =
            (∑ j' : Fin k, (v₀ j') ^ 2) + (∑ j' : Fin k, (w.val.val j') ^ 2) -
              2 * ∑ j' : Fin k, v₀ j' * w.val.val j' := by
          have h1 : ∀ j' : Fin k, (v₀ j' - w.val.val j') ^ 2 =
              (v₀ j') ^ 2 + (w.val.val j') ^ 2 - 2 * (v₀ j' * w.val.val j') := fun j' ↦ by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        have hv1 : ∑ j' : Fin k, (v₀ j') ^ 2 = 1 := hv₀S
        have hw1 : ∑ j' : Fin k, (w.val.val j') ^ 2 = 1 := w.val.property
        linarith
      have hsq_j : (v₀ j - w.val.val j) ^ 2 < δ ^ 2 := by
        have hle := Finset.single_le_sum (f := fun j' : Fin k ↦ (v₀ j' - w.val.val j') ^ 2)
          (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)
        linarith
      have habs_j : |v₀ j - w.val.val j| < δ := by
        nlinarith [sq_abs (v₀ j - w.val.val j), abs_nonneg (v₀ j - w.val.val j)]
      have hδ_le : δ ≤ rChoice (tMap w) / 2 :=
        Finset.inf'_le (fun v : S ↦ rChoice v / 2) (htMap_spec w).1
      have hw_close := (htMap_spec w).2 j
      calc
        |v₀ j - (tMap w).val j| = |(v₀ j - w.val.val j) + (w.val.val j - (tMap w).val j)| := by
            ring_nf
        _ ≤ |v₀ j - w.val.val j| + |w.val.val j - (tMap w).val j| := abs_add_le _ _
        _ < δ + rChoice (tMap w) / 2 := add_lt_add habs_j hw_close
        _ ≤ rChoice (tMap w) := by linarith
    have hf_pos : AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v₀ (fChoice (tMap w) i)) :=
      (hchoice_spec (tMap w)).2.2 v₀ hv₀_close_t i
    change AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v₀
      (AddMonoidAlgebra.single ((N : ℤ) • mVec w) (1 : ℝ) * fChoice (tMap w) i))
    rw [laurentInitialForm_single_mul v₀ _ one_ne_zero]
    exact isPosLaurent_mul (AddMonoidAlgebra.isPosLaurent_single_iff.mpr zero_lt_one) hf_pos
  have hD_att : ∃ w ∈ (Finset.univ : Finset pFin), laurentWeightedDeg v₀ (term w i) = dMax := by
    obtain ⟨w, hw, hdeg⟩ := Finset.exists_mem_eq_sup' hpFin_univ_ne
      (fun w : pFin ↦ laurentWeightedDeg v₀ (term w i))
    exact ⟨w, hw, hdeg.symm⟩
  exact (laurentInitialForm_pos_finset_sum v₀ Finset.univ (fun w : pFin ↦ term w i) dMax
    (fun w _ ↦ Finset.le_sup' (fun u : pFin ↦ laurentWeightedDeg v₀ (term u i)) (Finset.mem_univ w))
    hD_att (fun w _ hw ↦ hmax_pos w hw)).2

/-! ### 2. Asymptotic Lower Bound and Radial Cutoff Gluing -/

/-- If every nonzero directional initial form of `g` is positive (`k ≥ 1`), then `g` enjoys an
exponential asymptotic lower bound outside a sufficiently large logarithmic box. -/
private theorem exists_asymptotic_lower_bound_of_forall_initialForm_pos (hk : 1 ≤ k)
    (g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
    (hinit : ∀ v : Fin k → ℝ, v ≠ 0 → AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v g)) :
    ∃ (R₀ c₀ C₀ : ℝ), 0 < R₀ ∧ 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ a : Fin k → ℝ, (∀ j : Fin k, 0 < a j) →
        ∀ M : ℝ, R₀ ≤ M → (∀ j : Fin k, |Real.log (a j)| ≤ M) →
          (∃ j : Fin k, |Real.log (a j)| = M) →
            c₀ * Real.exp (-C₀ * M) ≤ AddMonoidAlgebra.evalLaurent a g := by
  classical
  let Sinf : Set (Fin k → ℝ) :=
    { v : Fin k → ℝ | (∀ j : Fin k, |v j| ≤ 1) ∧ ∃ j : Fin k, |v j| = 1 }
  have hSinf_closed : IsClosed Sinf := by
    have h1 : IsClosed { v : Fin k → ℝ | ∀ j : Fin k, |v j| ≤ 1 } := by
      have hEq : { v : Fin k → ℝ | ∀ j : Fin k, |v j| ≤ 1 } =
          ⋂ j : Fin k, { v : Fin k → ℝ | |v j| ≤ 1 } := by ext v; simp
      rw [hEq]
      exact isClosed_iInter fun j ↦ isClosed_le (continuous_apply j).abs continuous_const
    have h2 : IsClosed { v : Fin k → ℝ | ∃ j : Fin k, |v j| = 1 } := by
      have hEq : { v : Fin k → ℝ | ∃ j : Fin k, |v j| = 1 } =
          ⋃ j : Fin k, { v : Fin k → ℝ | |v j| = 1 } := by ext v; simp
      rw [hEq]
      exact isClosed_iUnion_of_finite fun j ↦
        isClosed_eq (continuous_apply j).abs continuous_const
    exact h1.inter h2
  have hSinf_compact : IsCompact Sinf :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hSinf_closed
      fun v hv j _ ↦ abs_le.mp (hv.1 j)
  have hg0 : g ≠ 0 := by
    let e0 : Fin k → ℝ := fun j ↦ if j.val = 0 then 1 else 0
    have he0 : e0 ≠ 0 := fun h0 ↦ by
      have := congrFun h0 ⟨0, hk⟩
      simp [e0] at this
    intro hg; subst hg
    exact (hinit e0 he0).ne_zero (laurentInitialForm_zero e0)
  have hloc : ∀ v₀ ∈ Sinf, ∃ U : Set (Fin k → ℝ), IsOpen U ∧ v₀ ∈ U ∧
      ∃ (R c C : ℝ), 0 < R ∧ 0 < c ∧ 0 ≤ C ∧
        ∀ v ∈ U, ∀ M : ℝ, R ≤ M →
          c * Real.exp (-C * M) ≤
            ∑ m ∈ g.coeff.support, g.coeff m * Real.exp (M * laurentWeight v m) := by
    intro v₀ hv₀
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      obtain ⟨j, hj⟩ := hv₀.2
      simp [h0] at hj
    have hpos0 := hinit v₀ hv₀_ne
    let D₀ : ℝ := laurentWeightedDeg v₀ g
    let M0 : Finset (Fin k →₀ ℤ) := g.coeff.support.filter fun m ↦ laurentWeight v₀ m = D₀
    let Rest : Finset (Fin k →₀ ℤ) := g.coeff.support \ M0
    have hM0_ne : M0.Nonempty := by
      obtain ⟨m, hm, hdeg⟩ := exists_mem_support_laurentWeight_eq v₀ hg0
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hdeg⟩⟩
    obtain ⟨m₀, hm₀M0⟩ := hM0_ne
    have hM0_pos : ∀ m ∈ M0, 0 < g.coeff m := by
      intro m hm
      have hnn := hpos0.1 m
      rw [coeff_laurentInitialForm] at hnn
      have hwm : laurentWeight v₀ m = laurentWeightedDeg v₀ g := (Finset.mem_filter.mp hm).2
      rw [ite_eq_left hwm] at hnn
      exact lt_of_le_of_ne hnn
        (Ne.symm (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).1))
    have hgap_exists : ∃ gap : ℝ, 0 < gap ∧ ∀ m ∈ Rest, laurentWeight v₀ m ≤ D₀ - gap := by
      by_cases hR : Rest.Nonempty
      · let maxR : ℝ := Rest.sup' hR fun m ↦ laurentWeight v₀ m
        have hlt : maxR < D₀ := by
          rw [Finset.sup'_lt_iff hR]
          intro m hm
          have hsupp : m ∈ g.coeff.support := (Finset.mem_sdiff.mp hm).1
          have hne : laurentWeight v₀ m ≠ D₀ := fun hEq ↦
            (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨hsupp, hEq⟩)
          exact lt_of_le_of_ne (le_laurentWeightedDeg v₀ hsupp) hne
        exact ⟨D₀ - maxR, sub_pos.mpr hlt, fun m hm ↦ by
          have := Finset.le_sup' (fun m ↦ laurentWeight v₀ m) hm; linarith⟩
      · exact ⟨1, zero_lt_one, fun m hm ↦ (hR ⟨m, hm⟩).elim⟩
    obtain ⟨gap, hgap_pos, hgap_le⟩ := hgap_exists
    let U : Set (Fin k → ℝ) :=
      (⋂ m ∈ M0, { v : Fin k → ℝ | D₀ - gap / 4 < laurentWeight v m }) ∩
      (⋂ m ∈ Rest, { v : Fin k → ℝ | laurentWeight v m < D₀ - 3 * gap / 4 })
    have hU_open : IsOpen U :=
      (isOpen_biInter_finset fun m _ ↦
          isOpen_lt continuous_const (continuous_laurentWeight m)).inter
        (isOpen_biInter_finset fun m _ ↦
          isOpen_lt (continuous_laurentWeight m) continuous_const)
    have hv₀_U : v₀ ∈ U := by
      refine ⟨Set.mem_iInter₂.mpr fun m hm ↦ ?_, Set.mem_iInter₂.mpr fun m hm ↦ ?_⟩
      · change D₀ - gap / 4 < laurentWeight v₀ m
        rw [(Finset.mem_filter.mp hm).2]; linarith
      · change laurentWeight v₀ m < D₀ - 3 * gap / 4
        linarith [hgap_le m hm]
    let B_rest : ℝ := ∑ m ∈ Rest, |g.coeff m|
    let c₀ : ℝ := g.coeff m₀ / 2
    have hc₀_pos : 0 < c₀ := half_pos (hM0_pos m₀ hm₀M0)
    let C₀ : ℝ := max 0 (-(D₀ - gap / 4))
    let R : ℝ := max 1 (2 / gap * Real.log (1 + B_rest / c₀))
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨U, hU_open, hv₀_U, R, c₀, C₀, hR_pos, hc₀_pos, le_max_left _ _, fun v hv M hM ↦ ?_⟩
    have hM_pos : 0 < M := lt_of_lt_of_le hR_pos hM
    have hpart : g.coeff.support = M0 ∪ Rest := by
      ext m
      simp only [M0, Rest, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    have hdisj : Disjoint M0 Rest := disjoint_sdiff_self_right
    rw [hpart, Finset.sum_union hdisj]
    have hM0_lb : g.coeff m₀ * Real.exp (M * (D₀ - gap / 4)) ≤
        ∑ m ∈ M0, g.coeff m * Real.exp (M * laurentWeight v m) := by
      have hm₀_term : g.coeff m₀ * Real.exp (M * (D₀ - gap / 4)) ≤
          g.coeff m₀ * Real.exp (M * laurentWeight v m₀) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hM0_pos m₀ hm₀M0).le
        have hv_m₀ : D₀ - gap / 4 < laurentWeight v m₀ := Set.mem_iInter₂.mp hv.1 m₀ hm₀M0
        exact mul_le_mul_of_nonneg_left hv_m₀.le hM_pos.le
      exact hm₀_term.trans (Finset.single_le_sum
        (f := fun m : Fin k →₀ ℤ ↦ g.coeff m * Real.exp (M * laurentWeight v m))
        (fun m hm ↦ mul_nonneg (hM0_pos m hm).le (Real.exp_pos _).le) hm₀M0)
    have hRest_ub : |∑ m ∈ Rest, g.coeff m * Real.exp (M * laurentWeight v m)| ≤
        B_rest * Real.exp (M * (D₀ - 3 * gap / 4)) := by
      calc
        |∑ m ∈ Rest, g.coeff m * Real.exp (M * laurentWeight v m)|
            ≤ ∑ m ∈ Rest, |g.coeff m * Real.exp (M * laurentWeight v m)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Rest, |g.coeff m| * Real.exp (M * (D₀ - 3 * gap / 4)) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
              have hv_m : laurentWeight v m < D₀ - 3 * gap / 4 :=
                Set.mem_iInter₂.mp hv.2 m hm
              exact mul_le_mul_of_nonneg_left hv_m.le hM_pos.le
        _ = B_rest * Real.exp (M * (D₀ - 3 * gap / 4)) := by rw [← Finset.sum_mul]
    have hratio : B_rest * Real.exp (M * (D₀ - 3 * gap / 4)) ≤
        c₀ * Real.exp (M * (D₀ - gap / 4)) := by
      have hexp_split : Real.exp (M * (D₀ - 3 * gap / 4)) =
          Real.exp (-(M * gap / 2)) * Real.exp (M * (D₀ - gap / 4)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hlog_le : Real.log (1 + B_rest / c₀) ≤ M * gap / 2 := by
        have h1 : 2 / gap * Real.log (1 + B_rest / c₀) ≤ M := (le_max_right _ _).trans hM
        have h2 := mul_le_mul_of_nonneg_right h1 (half_pos hgap_pos).le
        have hsimp : 2 / gap * Real.log (1 + B_rest / c₀) * (gap / 2) =
            Real.log (1 + B_rest / c₀) := by field_simp [hgap_pos.ne']
        linarith
      have hBnn : 0 ≤ B_rest := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hexp_le : 1 + B_rest / c₀ ≤ Real.exp (M * gap / 2) := by
        rw [← Real.exp_log (by positivity : 0 < 1 + B_rest / c₀)]
        exact Real.exp_le_exp.mpr hlog_le
      have hmul := mul_le_mul_of_nonneg_left hexp_le hc₀_pos.le
      have hinv : B_rest ≤ c₀ * Real.exp (M * gap / 2) := by
        have : c₀ * (1 + B_rest / c₀) = c₀ + B_rest := by field_simp [hc₀_pos.ne']
        linarith
      calc
        B_rest * Real.exp (-(M * gap / 2))
            ≤ (c₀ * Real.exp (M * gap / 2)) * Real.exp (-(M * gap / 2)) :=
              mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
        _ = c₀ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hRest_neg : -(c₀ * Real.exp (M * (D₀ - gap / 4))) ≤
        ∑ m ∈ Rest, g.coeff m * Real.exp (M * laurentWeight v m) := by
      have := (abs_le.mp hRest_ub).1
      linarith
    have hC_le : -C₀ * M ≤ M * (D₀ - gap / 4) := by
      have h1 : -(D₀ - gap / 4) ≤ C₀ := le_max_right _ _
      nlinarith
    calc
      c₀ * Real.exp (-C₀ * M) ≤ c₀ * Real.exp (M * (D₀ - gap / 4)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hC_le) hc₀_pos.le
      _ = g.coeff m₀ * Real.exp (M * (D₀ - gap / 4)) - c₀ * Real.exp (M * (D₀ - gap / 4)) := by
        simp only [c₀]; ring
      _ ≤ (∑ m ∈ M0, g.coeff m * Real.exp (M * laurentWeight v m)) +
          ∑ m ∈ Rest, g.coeff m * Real.exp (M * laurentWeight v m) := by linarith
  -- Finite subcover of compact `Sinf`.
  let Umap : Sinf → Set (Fin k → ℝ) := fun v ↦ Classical.choose (hloc v.val v.property)
  have hUmap : ∀ v : Sinf, IsOpen (Umap v) ∧ v.val ∈ Umap v ∧
      ∃ (R c C : ℝ), 0 < R ∧ 0 < c ∧ 0 ≤ C ∧
        ∀ w ∈ Umap v, ∀ M : ℝ, R ≤ M →
          c * Real.exp (-C * M) ≤
            ∑ m ∈ g.coeff.support, g.coeff m * Real.exp (M * laurentWeight w m) :=
    fun v ↦ Classical.choose_spec (hloc v.val v.property)
  obtain ⟨tFin, htCov⟩ := hSinf_compact.elim_finite_subcover Umap (fun v ↦ (hUmap v).1)
    (fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, (hUmap ⟨v, hv⟩).2.1⟩)
  have htFin_ne : tFin.Nonempty := by
    let e0 : Fin k → ℝ := fun j ↦ if j.val = 0 then 1 else 0
    have he0 : e0 ∈ Sinf := ⟨fun j ↦ by simp [e0]; split_ifs <;> norm_num,
      ⟨⟨0, hk⟩, by simp [e0]⟩⟩
    obtain ⟨v, hv, _⟩ := Set.mem_iUnion₂.mp (htCov he0)
    exact ⟨v, hv⟩
  let Rmap : Sinf → ℝ := fun v ↦ Classical.choose (hUmap v).2.2
  let cmap : Sinf → ℝ := fun v ↦ Classical.choose (Classical.choose_spec (hUmap v).2.2)
  let Cmap : Sinf → ℝ :=
    fun v ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hUmap v).2.2))
  have hRCC : ∀ v : Sinf, 0 < Rmap v ∧ 0 < cmap v ∧ 0 ≤ Cmap v ∧
      ∀ w ∈ Umap v, ∀ M : ℝ, Rmap v ≤ M →
        cmap v * Real.exp (-Cmap v * M) ≤
          ∑ m ∈ g.coeff.support, g.coeff m * Real.exp (M * laurentWeight w m) :=
    fun v ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hUmap v).2.2))
  let R₀ : ℝ := tFin.sup' htFin_ne Rmap
  let c₀ : ℝ := tFin.inf' htFin_ne cmap
  let C₀ : ℝ := tFin.sup' htFin_ne Cmap
  have hR₀_pos : 0 < R₀ := by
    obtain ⟨v, hv⟩ := htFin_ne
    exact lt_of_lt_of_le (hRCC v).1 (Finset.le_sup' Rmap hv)
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff htFin_ne).mpr fun v _ ↦ (hRCC v).2.1
  have hC₀_nn : 0 ≤ C₀ := by
    obtain ⟨v, hv⟩ := htFin_ne
    exact (hRCC v).2.2.1.trans (Finset.le_sup' Cmap hv)
  refine ⟨R₀, c₀, C₀, hR₀_pos, hc₀_pos, hC₀_nn, fun a ha M hMR hMle hMeq ↦ ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le hR₀_pos hMR
  let v : Fin k → ℝ := fun j ↦ Real.log (a j) / M
  have hvSinf : v ∈ Sinf := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [show |v j| = |Real.log (a j)| / M by simp [v, abs_div, abs_of_pos hM_pos]]
      exact (div_le_one hM_pos).mpr (hMle j)
    · obtain ⟨j₀, hj₀⟩ := hMeq
      refine ⟨j₀, ?_⟩
      rw [show |v j₀| = |Real.log (a j₀)| / M by simp [v, abs_div, abs_of_pos hM_pos],
        hj₀, div_self hM_pos.ne']
  obtain ⟨u, hu_t, hv_U⟩ := Set.mem_iUnion₂.mp (htCov hvSinf)
  have heval_eq : AddMonoidAlgebra.evalLaurent a g =
      ∑ m ∈ g.coeff.support, g.coeff m * Real.exp (M * laurentWeight v m) := by
    rw [AddMonoidAlgebra.evalLaurent_def, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [laurentWeight_def, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hmul : M * (v j * (m j : ℝ)) = Real.log (a j) * (m j : ℝ) := by
      simp only [v]; field_simp [hM_pos.ne']
    rw [hmul, Real.exp_mul, Real.exp_log (ha j), Real.rpow_intCast]
  rw [heval_eq]
  have h1 := (hRCC u).2.2.2 v hv_U M ((Finset.le_sup' Rmap hu_t).trans hMR)
  have h2 : c₀ ≤ cmap u := Finset.inf'_le cmap hu_t
  have h3 : -C₀ * M ≤ -Cmap u * M := by
    have : Cmap u ≤ C₀ := Finset.le_sup' Cmap hu_t
    nlinarith
  exact (mul_le_mul h2 (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (hRCC u).2.1.le).trans h1

/-- **Einsiedler–Mouat–Tuncel local-to-global patching theorem** (`k ≥ 1`): a submodule
`M ⊆ (ℝ[X₁^{±1}, ..., Xₖ^{±1}])ⁿ` contains a coefficientwise positive Laurent tuple if and only if
`ExistPosOnBox M (1 / N) N` holds for every positive integer `N` and every nonzero direction admits
an element of `M` whose coordinatewise initial forms are positive. -/
theorem exists_isPosLaurentTuple_iff_box_and_dir {n : ℕ} (hk : 1 ≤ k)
    (M : Submodule (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
      (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ))) :
    (∃ f ∈ M, AddMonoidAlgebra.IsPosLaurentTuple f) ↔
      (∀ N : ℕ, 0 < N → AddMonoidAlgebra.ExistPosOnBox M (1 / (N : ℝ)) (N : ℝ)) ∧
      (∀ v : Fin k → ℝ, v ≠ 0 → ∃ f ∈ M,
        ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v (f i))) := by
  classical
  constructor
  · rintro ⟨f, hfM, hfpos⟩
    exact ⟨fun N hN ↦ AddMonoidAlgebra.existPosOnBox_of_exists_isPosLaurentTuple
        ⟨f, hfM, hfpos⟩ (by positivity : (0 : ℝ) < 1 / (N : ℝ)),
      fun v _ ↦ ⟨f, hfM, fun i ↦ isPosLaurent_laurentInitialForm_of_isPosLaurent v (hfpos i)⟩⟩
  · rintro ⟨hboxAll, hdir⟩
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, M.zero_mem, fun i ↦ Fin.elim0 i⟩
    have hFinK : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hFinN : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    -- Step 1: Spherical patching yields `F_∞ ∈ M` with positive initial forms in all directions.
    obtain ⟨Finf, hFinfM, hFinfInit⟩ := exists_mem_forall_initialForm_pos hk M hdir
    -- Step 2: Uniform asymptotic lower bound for `Finf` across all `i : Fin n`.
    have hasymp : ∀ i : Fin n, ∃ (R c C : ℝ), 0 < R ∧ 0 < c ∧ 0 ≤ C ∧
        ∀ a : Fin k → ℝ, (∀ j : Fin k, 0 < a j) →
          ∀ Mval : ℝ, R ≤ Mval → (∀ j : Fin k, |Real.log (a j)| ≤ Mval) →
            (∃ j : Fin k, |Real.log (a j)| = Mval) →
              c * Real.exp (-C * Mval) ≤ AddMonoidAlgebra.evalLaurent a (Finf i) :=
      fun i ↦ exists_asymptotic_lower_bound_of_forall_initialForm_pos hk (Finf i)
        (fun v hv ↦ hFinfInit v hv i)
    let Rvec : Fin n → ℝ := fun i ↦ Classical.choose (hasymp i)
    let cvec : Fin n → ℝ := fun i ↦ Classical.choose (Classical.choose_spec (hasymp i))
    let Cvec : Fin n → ℝ :=
      fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hasymp i)))
    have hRCC : ∀ i : Fin n, 0 < Rvec i ∧ 0 < cvec i ∧ 0 ≤ Cvec i ∧
        ∀ a : Fin k → ℝ, (∀ j : Fin k, 0 < a j) →
          ∀ Mval : ℝ, Rvec i ≤ Mval → (∀ j : Fin k, |Real.log (a j)| ≤ Mval) →
            (∃ j : Fin k, |Real.log (a j)| = Mval) →
              cvec i * Real.exp (-Cvec i * Mval) ≤ AddMonoidAlgebra.evalLaurent a (Finf i) :=
      fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hasymp i)))
    let R₀ : ℝ := Finset.univ.sup' hFinN Rvec
    let c_inf : ℝ := Finset.univ.inf' hFinN cvec
    let C_inf : ℝ := Finset.univ.sup' hFinN Cvec
    have hR₀_pos : 0 < R₀ :=
      lt_of_lt_of_le (hRCC i0).1 (Finset.le_sup' Rvec (Finset.mem_univ i0))
    have hc_inf_pos : 0 < c_inf :=
      (Finset.lt_inf'_iff hFinN).mpr fun i _ ↦ (hRCC i).2.1
    have hC_inf_nn : 0 ≤ C_inf :=
      (hRCC i0).2.2.1.trans (Finset.le_sup' Cvec (Finset.mem_univ i0))
    have hFinf_lb : ∀ a : Fin k → ℝ, (∀ j : Fin k, 0 < a j) →
        ∀ Mval : ℝ, R₀ ≤ Mval → (∀ j : Fin k, |Real.log (a j)| ≤ Mval) →
          (∃ j : Fin k, |Real.log (a j)| = Mval) →
            ∀ i : Fin n, c_inf * Real.exp (-C_inf * Mval) ≤
              AddMonoidAlgebra.evalLaurent a (Finf i) := by
      intro a ha Mval hMR hMle hMeq i
      have h1 := (hRCC i).2.2.2 a ha Mval
        ((Finset.le_sup' Rvec (Finset.mem_univ i)).trans hMR) hMle hMeq
      have h2 : c_inf ≤ cvec i := Finset.inf'_le cvec (Finset.mem_univ i)
      have h3 : -C_inf * Mval ≤ -Cvec i * Mval := by
        have hM_pos : 0 < Mval := lt_of_lt_of_le hR₀_pos hMR
        have : Cvec i ≤ C_inf := Finset.le_sup' Cvec (Finset.mem_univ i)
        nlinarith
      exact (mul_le_mul h2 (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (hRCC i).2.1.le).trans h1
    -- Step 3: Build positive radial cutoff Laurent polynomial `P`.
    obtain ⟨Sexp, hSexp⟩ := exists_nat_gt (2 * Real.log (8 * (k : ℝ)) + 2)
    have hSexp_pos : 0 < Sexp := by
      by_contra h0
      have hS0 : Sexp = 0 := Nat.eq_zero_of_not_pos h0
      rw [hS0, Nat.cast_zero] at hSexp
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlog : 0 ≤ Real.log (8 * (k : ℝ)) := Real.log_nonneg (by linarith)
      linarith
    have hexp_halfS : 8 * (k : ℝ) ≤ Real.exp ((Sexp : ℝ) / 2) := by
      rw [← Real.exp_log (by positivity : 0 < 8 * (k : ℝ))]
      exact Real.exp_le_exp.mpr (by linarith)
    let Q : AddMonoidAlgebra ℝ (Fin k →₀ ℤ) :=
      ∑ j : Fin k, (AddMonoidAlgebra.single (Finsupp.single j (Sexp : ℤ)) (1 : ℝ) +
        AddMonoidAlgebra.single (Finsupp.single j (-(Sexp : ℤ))) (1 : ℝ))
    have hQ_pos : AddMonoidAlgebra.IsPosLaurent Q :=
      isPosLaurent_finset_sum Finset.univ _ hFinK fun j _ ↦
        isPosLaurent_add (AddMonoidAlgebra.isPosLaurent_single_iff.mpr zero_lt_one)
          (AddMonoidAlgebra.isPosLaurent_single_iff.mpr zero_lt_one)
    let cP : ℝ := 1 / (4 * (k : ℝ) * Real.exp ((Sexp : ℝ) * R₀))
    have hcP_pos : 0 < cP := by positivity
    let P : AddMonoidAlgebra ℝ (Fin k →₀ ℤ) := cP • Q
    have hP_pos : AddMonoidAlgebra.IsPosLaurent P := isPosLaurent_smul hcP_pos hQ_pos
    have hQ_eval : ∀ a : Fin k → ℝ, (∀ j : Fin k, 0 < a j) →
        AddMonoidAlgebra.evalLaurent a Q =
          ∑ j : Fin k, (Real.exp ((Sexp : ℝ) * Real.log (a j)) +
            Real.exp (-(Sexp : ℝ) * Real.log (a j))) := by
      intro a ha
      rw [AddMonoidAlgebra.evalLaurent_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [AddMonoidAlgebra.evalLaurent_add, AddMonoidAlgebra.evalLaurent_single,
        AddMonoidAlgebra.evalLaurent_single, one_mul, one_mul]
      have hprod : ∀ z : ℤ, ∏ j' : Fin k, (a j') ^ ((Finsupp.single j z) j') = (a j) ^ z := by
        intro z
        rw [Finset.prod_eq_single j]
        · simp
        · intro j' _ hj'; simp [Finsupp.single_eq_of_ne hj']
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
      rw [hprod (Sexp : ℤ), hprod (-(Sexp : ℤ))]
      have h1 : (a j) ^ (Sexp : ℤ) = Real.exp ((Sexp : ℝ) * Real.log (a j)) := by
        rw [← Real.rpow_intCast, mul_comm, Real.exp_mul, Real.exp_log (ha j), Int.cast_natCast]
      have h2 : (a j) ^ (-(Sexp : ℤ)) = Real.exp (-(Sexp : ℝ) * Real.log (a j)) := by
        rw [← Real.rpow_intCast, mul_comm, Real.exp_mul, Real.exp_log (ha j), Int.cast_neg,
          Int.cast_natCast]
      rw [h1, h2]
    have hP_inner : ∀ a : Fin k → ℝ, (∀ j : Fin k, 0 < a j) →
        (∀ j : Fin k, |Real.log (a j)| ≤ R₀) → AddMonoidAlgebra.evalLaurent a P ≤ 1 / 2 := by
      intro a ha hle
      rw [AddMonoidAlgebra.evalLaurent_smul_real, hQ_eval a ha]
      have hQle : ∑ j : Fin k, (Real.exp ((Sexp : ℝ) * Real.log (a j)) +
          Real.exp (-(Sexp : ℝ) * Real.log (a j))) ≤
          2 * (k : ℝ) * Real.exp ((Sexp : ℝ) * R₀) := by
        calc
          ∑ j : Fin k, (Real.exp ((Sexp : ℝ) * Real.log (a j)) +
              Real.exp (-(Sexp : ℝ) * Real.log (a j)))
              ≤ ∑ _j : Fin k, (2 * Real.exp ((Sexp : ℝ) * R₀)) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have h1 : (Sexp : ℝ) * Real.log (a j) ≤ (Sexp : ℝ) * R₀ :=
                  mul_le_mul_of_nonneg_left (abs_le.mp (hle j)).2 (Nat.cast_nonneg Sexp)
                have h2 : -(Sexp : ℝ) * Real.log (a j) ≤ (Sexp : ℝ) * R₀ := by
                  have := (abs_le.mp (hle j)).1
                  nlinarith [Nat.cast_nonneg (α := ℝ) Sexp]
                linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
          _ = 2 * (k : ℝ) * Real.exp ((Sexp : ℝ) * R₀) := by simp; ring
      calc
        cP * ∑ j : Fin k, (Real.exp ((Sexp : ℝ) * Real.log (a j)) +
            Real.exp (-(Sexp : ℝ) * Real.log (a j)))
            ≤ cP * (2 * (k : ℝ) * Real.exp ((Sexp : ℝ) * R₀)) :=
              mul_le_mul_of_nonneg_left hQle hcP_pos.le
        _ = 1 / 2 := by
              simp only [cP]
              field_simp [(Nat.cast_pos.mpr hk).ne', (Real.exp_pos _).ne']
              ring
    let αP : ℝ := (Sexp : ℝ) / (2 * (R₀ + 1))
    have hαP_pos : 0 < αP := by positivity
    have hP_outer : ∀ a : Fin k → ℝ, (∀ j : Fin k, 0 < a j) →
        ∀ Mval : ℝ, R₀ + 1 ≤ Mval → (∃ j : Fin k, |Real.log (a j)| = Mval) →
          2 * Real.exp (αP * Mval) ≤ AddMonoidAlgebra.evalLaurent a P := by
      intro a ha Mval hMR ⟨j₀, hj₀⟩
      rw [AddMonoidAlgebra.evalLaurent_smul_real, hQ_eval a ha]
      have hterm_ge : Real.exp ((Sexp : ℝ) * Mval) ≤
          Real.exp ((Sexp : ℝ) * Real.log (a j₀)) +
            Real.exp (-(Sexp : ℝ) * Real.log (a j₀)) := by
        rcases le_or_gt 0 (Real.log (a j₀)) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hj₀
          rw [← hj₀]; linarith [Real.exp_pos (-(Sexp : ℝ) * Real.log (a j₀))]
        · rw [abs_of_neg hneg] at hj₀
          rw [show (Sexp : ℝ) * Mval = -(Sexp : ℝ) * Real.log (a j₀) by rw [← hj₀]; ring]
          linarith [Real.exp_pos ((Sexp : ℝ) * Real.log (a j₀))]
      have hQ_ge : Real.exp ((Sexp : ℝ) * Mval) ≤
          ∑ j : Fin k, (Real.exp ((Sexp : ℝ) * Real.log (a j)) +
            Real.exp (-(Sexp : ℝ) * Real.log (a j))) :=
        hterm_ge.trans (Finset.single_le_sum
          (f := fun j : Fin k ↦ Real.exp ((Sexp : ℝ) * Real.log (a j)) +
            Real.exp (-(Sexp : ℝ) * Real.log (a j)))
          (fun j _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ j₀))
      have hexp_ge : (Sexp : ℝ) / 2 + αP * Mval ≤ (Sexp : ℝ) * (Mval - R₀) := by
        have h1 : Mval / (R₀ + 1) ≤ Mval - R₀ := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have h2 : αP * Mval = ((Sexp : ℝ) / 2) * (Mval / (R₀ + 1)) := by
          simp only [αP]
          field_simp [(by positivity : (R₀ + 1) ≠ 0)]
        rw [h2]
        nlinarith [Nat.cast_nonneg (α := ℝ) Sexp]
      calc
        2 * Real.exp (αP * Mval)
            = (8 * (k : ℝ)) / (4 * (k : ℝ)) * Real.exp (αP * Mval) := by
              field_simp [(Nat.cast_pos.mpr hk).ne']; ring
        _ ≤ Real.exp ((Sexp : ℝ) / 2) / (4 * (k : ℝ)) * Real.exp (αP * Mval) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact div_le_div_of_nonneg_right hexp_halfS (by positivity)
        _ = (1 / (4 * (k : ℝ))) * Real.exp ((Sexp : ℝ) / 2 + αP * Mval) := by
              rw [Real.exp_add]; ring
        _ ≤ (1 / (4 * (k : ℝ))) * Real.exp ((Sexp : ℝ) * (Mval - R₀)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge) (by positivity)
        _ = cP * Real.exp ((Sexp : ℝ) * Mval) := by
              simp only [cP, mul_sub, Real.exp_sub]; ring
        _ ≤ cP * ∑ j : Fin k, (Real.exp ((Sexp : ℝ) * Real.log (a j)) +
              Real.exp (-(Sexp : ℝ) * Real.log (a j))) :=
              mul_le_mul_of_nonneg_left hQ_ge hcP_pos.le
    have hP_deg : ∀ v : Fin k → ℝ, (∀ j : Fin k, |v j| ≤ 1) → (∃ j : Fin k, |v j| = 1) →
        (Sexp : ℝ) ≤ laurentWeightedDeg v P := by
      intro v _ ⟨j₀, hj₀⟩
      have hcoeff_pos : ∀ z : ℤ, z = Sexp ∨ z = -(Sexp : ℤ) →
          0 < P.coeff (Finsupp.single j₀ z) := by
        intro z hz
        have hQcoeff : 0 < Q.coeff (Finsupp.single j₀ z) := by
          rw [coeff_finset_sum_apply]
          have hterm : 0 < (AddMonoidAlgebra.single (Finsupp.single j₀ (Sexp : ℤ)) (1 : ℝ) +
              AddMonoidAlgebra.single (Finsupp.single j₀ (-(Sexp : ℤ))) (1 : ℝ)).coeff
                (Finsupp.single j₀ z) := by
            rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
              AddMonoidAlgebra.coeff_single, add_apply, Finsupp.single_apply,
              Finsupp.single_apply]
            rcases hz with rfl | rfl
            · rw [ite_eq_left rfl]
              split_ifs <;> norm_num
            · rw [ite_eq_left rfl]
              split_ifs <;> norm_num
          exact hterm.trans_le (Finset.single_le_sum
            (f := fun j : Fin k ↦
              (AddMonoidAlgebra.single (Finsupp.single j (Sexp : ℤ)) (1 : ℝ) +
                AddMonoidAlgebra.single (Finsupp.single j (-(Sexp : ℤ))) (1 : ℝ)).coeff
                  (Finsupp.single j₀ z))
            (fun j _ ↦
              (isPosLaurent_add (AddMonoidAlgebra.isPosLaurent_single_iff.mpr zero_lt_one)
                (AddMonoidAlgebra.isPosLaurent_single_iff.mpr zero_lt_one)).1 _)
            (Finset.mem_univ j₀))
        simpa [P] using mul_pos hcP_pos hQcoeff
      rcases le_or_gt 0 (v j₀) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hj₀
        have hm : Finsupp.single j₀ (Sexp : ℤ) ∈ P.coeff.support :=
          Finsupp.mem_support_iff.mpr (hcoeff_pos _ (Or.inl rfl)).ne'
        have hw : laurentWeight v (Finsupp.single j₀ (Sexp : ℤ)) = (Sexp : ℝ) := by
          rw [laurentWeight_def, Finset.sum_eq_single j₀]
          · simp [hj₀]
          · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
          · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
        exact hw ▸ le_laurentWeightedDeg v hm
      · rw [abs_of_neg hneg] at hj₀
        have hm : Finsupp.single j₀ (-(Sexp : ℤ)) ∈ P.coeff.support :=
          Finsupp.mem_support_iff.mpr (hcoeff_pos _ (Or.inr rfl)).ne'
        have hw : laurentWeight v (Finsupp.single j₀ (-(Sexp : ℤ))) = (Sexp : ℝ) := by
          rw [laurentWeight_def, Finset.sum_eq_single j₀]
          · simp only [Finsupp.single_eq_same, Int.cast_neg, Int.cast_natCast]
            nlinarith
          · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
          · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
        exact hw ▸ le_laurentWeightedDeg v hm
    -- Step 4: Box patching on `[1 / Nbox, Nbox]ᵏ` containing `[-(R₀ + 1), R₀ + 1]ᵏ` in log coords.
    obtain ⟨Nbox, hNbox⟩ := exists_nat_gt (Real.exp (R₀ + 1))
    have hNbox_pos : 0 < Nbox := by
      by_contra h0
      have hN0 : Nbox = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0, Nat.cast_zero] at hNbox
      linarith [Real.exp_pos (R₀ + 1)]
    have hNbox_ge1 : (1 : ℝ) ≤ (Nbox : ℝ) := by exact_mod_cast hNbox_pos
    have hpq_box : 1 / (Nbox : ℝ) ≤ (Nbox : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hNbox_pos)]
      nlinarith
    obtain ⟨Fbox, hFboxM, hFbox_pos⟩ :=
      exists_mem_evalLaurent_pos_on_box M (by positivity) hpq_box (hboxAll Nbox hNbox_pos)
    let Box1 : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (1 / (Nbox : ℝ)) (Nbox : ℝ)
    have hlog_in_Box1 : ∀ a : Fin k → ℝ, (∀ j : Fin k, 0 < a j) →
        (∀ j : Fin k, |Real.log (a j)| ≤ R₀ + 1) → a ∈ Box1 := by
      intro a ha hle j _
      have habs := abs_le.mp (hle j)
      have hub : a j ≤ (Nbox : ℝ) := by
        rw [← Real.exp_log (ha j)]
        exact (Real.exp_le_exp.mpr habs.2).trans hNbox.le
      have hlb : 1 / (Nbox : ℝ) ≤ a j := by
        rw [← Real.exp_log (ha j), one_div, ← inv_inv (Real.exp (Real.log (a j))),
          ← Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.mpr (by linarith)).trans hNbox.le)
      exact ⟨hlb, hub⟩
    -- Compactness bounds on `Box1` for `Fbox` (lower bound `m_box > 0`) and `Finf` (upper `M_inf`).
    have hBox1_compact : IsCompact Box1 := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hBox1_ne : Box1.Nonempty := ⟨fun _ ↦ 1, fun _ _ ↦ ⟨by
      rw [div_le_one (Nat.cast_pos.mpr hNbox_pos)]; exact hNbox_ge1, hNbox_ge1⟩⟩
    have hcontOn_Box1 : ∀ g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ),
        ContinuousOn (fun a : Fin k → ℝ ↦ AddMonoidAlgebra.evalLaurent a g) Box1 := fun g ↦
      (continuousOn_evalLaurent g).mono fun a ha j ↦
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (Nbox : ℝ))
          (ha j (Set.mem_univ j)).1).ne'
    have hm_box_exists : ∃ m_box : ℝ, 0 < m_box ∧ ∀ (i : Fin n) (a : Fin k → ℝ), a ∈ Box1 →
        m_box ≤ AddMonoidAlgebra.evalLaurent a (Fbox i) := by
      have hi_min : ∀ i : Fin n, ∃ mi : ℝ, 0 < mi ∧ ∀ a ∈ Box1,
          mi ≤ AddMonoidAlgebra.evalLaurent a (Fbox i) := by
        intro i
        obtain ⟨aMin, haMin_mem, haMin⟩ :=
          hBox1_compact.exists_isMinOn hBox1_ne (hcontOn_Box1 (Fbox i))
        exact ⟨_, hFbox_pos aMin haMin_mem i, fun a ha ↦ haMin ha⟩
      let mFun : Fin n → ℝ := fun i ↦ Classical.choose (hi_min i)
      have hmFun : ∀ i : Fin n, 0 < mFun i ∧ ∀ a ∈ Box1,
          mFun i ≤ AddMonoidAlgebra.evalLaurent a (Fbox i) :=
        fun i ↦ Classical.choose_spec (hi_min i)
      refine ⟨Finset.univ.inf' hFinN mFun,
        (Finset.lt_inf'_iff hFinN).mpr fun i _ ↦ (hmFun i).1,
        fun i a ha ↦ (Finset.inf'_le mFun (Finset.mem_univ i)).trans ((hmFun i).2 a ha)⟩
    obtain ⟨m_box, hm_box_pos, hm_box_le⟩ := hm_box_exists
    have hM_inf_exists : ∃ M_inf : ℝ, 0 < M_inf ∧ ∀ (i : Fin n) (a : Fin k → ℝ), a ∈ Box1 →
        |AddMonoidAlgebra.evalLaurent a (Finf i)| ≤ M_inf := by
      have hi_max : ∀ i : Fin n, ∃ Mi : ℝ, ∀ a ∈ Box1,
          |AddMonoidAlgebra.evalLaurent a (Finf i)| ≤ Mi := by
        intro i
        obtain ⟨aMax, _, haMax⟩ :=
          hBox1_compact.exists_isMaxOn hBox1_ne (hcontOn_Box1 (Finf i)).abs
        exact ⟨_, fun a ha ↦ haMax ha⟩
      let MFun : Fin n → ℝ := fun i ↦ Classical.choose (hi_max i)
      have hMFun : ∀ i : Fin n, ∀ a ∈ Box1,
          |AddMonoidAlgebra.evalLaurent a (Finf i)| ≤ MFun i :=
        fun i ↦ Classical.choose_spec (hi_max i)
      refine ⟨1 + ∑ i : Fin n, |MFun i|, by positivity, fun i a ha ↦ ?_⟩
      have h1 := (hMFun i a ha).trans (le_abs_self _)
      have h2 := Finset.single_le_sum (f := fun i' : Fin n ↦ |MFun i'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith
    obtain ⟨M_inf, hM_inf_pos, hM_inf_le⟩ := hM_inf_exists
    -- Exponential growth bound for `Fbox` everywhere on `(0, ∞)ᵏ` and degree bounds on `Sinf`.
    let C_box : ℝ := 1 + ∑ i : Fin n, ∑ m ∈ (Fbox i).coeff.support, |(Fbox i).coeff m|
    let D_box : ℝ := 1 + ∑ i : Fin n, ∑ m ∈ (Fbox i).coeff.support, ∑ j : Fin k, |(m j : ℝ)|
    let D_inf : ℝ := 1 + ∑ i : Fin n, ∑ m ∈ (Finf i).coeff.support, ∑ j : Fin k, |(m j : ℝ)|
    have hC_box_pos : 0 < C_box := by
      have : 0 ≤ ∑ i : Fin n, ∑ m ∈ (Fbox i).coeff.support, |(Fbox i).coeff m| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hD_box_nn : 0 ≤ D_box := by
      have : 0 ≤ ∑ i : Fin n, ∑ m ∈ (Fbox i).coeff.support, ∑ j : Fin k, |(m j : ℝ)| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hD_inf_nn : 0 ≤ D_inf := by
      have : 0 ≤ ∑ i : Fin n, ∑ m ∈ (Finf i).coeff.support, ∑ j : Fin k, |(m j : ℝ)| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hFbox_growth : ∀ a : Fin k → ℝ, (∀ j : Fin k, 0 < a j) →
        ∀ Mval : ℝ, 0 ≤ Mval → (∀ j : Fin k, |Real.log (a j)| ≤ Mval) →
          ∀ i : Fin n, |AddMonoidAlgebra.evalLaurent a (Fbox i)| ≤
            C_box * Real.exp (D_box * Mval) := by
      intro a ha Mval hMnn hMle i
      rw [AddMonoidAlgebra.evalLaurent_def, Finsupp.sum]
      calc
        |∑ m ∈ (Fbox i).coeff.support, (Fbox i).coeff m * ∏ j : Fin k, (a j) ^ (m j)|
            ≤ ∑ m ∈ (Fbox i).coeff.support, |(Fbox i).coeff m| * Real.exp (D_box * Mval) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
              have hprod : ∏ j : Fin k, (a j) ^ (m j) =
                  Real.exp (∑ j : Fin k, (m j : ℝ) * Real.log (a j)) := by
                rw [Real.exp_sum]
                refine Finset.prod_congr rfl fun j _ ↦ ?_
                rw [mul_comm, Real.exp_mul, Real.exp_log (ha j), Real.rpow_intCast]
              rw [hprod, abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
              have hsum_le : ∑ j : Fin k, (m j : ℝ) * Real.log (a j) ≤
                  (∑ j : Fin k, |(m j : ℝ)|) * Mval := by
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum fun j _ ↦ ?_
                calc
                  (m j : ℝ) * Real.log (a j) ≤ |(m j : ℝ) * Real.log (a j)| := le_abs_self _
                  _ = |(m j : ℝ)| * |Real.log (a j)| := abs_mul _ _
                  _ ≤ |(m j : ℝ)| * Mval := mul_le_mul_of_nonneg_left (hMle j) (abs_nonneg _)
              have hmD : ∑ j : Fin k, |(m j : ℝ)| ≤ D_box := by
                have h1 : (∑ j : Fin k, |(m j : ℝ)|) ≤
                    ∑ m' ∈ (Fbox i).coeff.support, ∑ j : Fin k, |(m' j : ℝ)| :=
                  Finset.single_le_sum
                    (f := fun m' : Fin k →₀ ℤ ↦ ∑ j : Fin k, |(m' j : ℝ)|)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hm
                have h2 : (∑ m' ∈ (Fbox i).coeff.support, ∑ j : Fin k, |(m' j : ℝ)|) ≤
                    ∑ i' : Fin n, ∑ m' ∈ (Fbox i').coeff.support, ∑ j : Fin k, |(m' j : ℝ)| :=
                  Finset.single_le_sum
                    (f := fun i' : Fin n ↦
                      ∑ m' ∈ (Fbox i').coeff.support, ∑ j : Fin k, |(m' j : ℝ)|)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
                linarith
              exact hsum_le.trans (mul_le_mul_of_nonneg_right hmD hMnn)
        _ = (∑ m ∈ (Fbox i).coeff.support, |(Fbox i).coeff m|) * Real.exp (D_box * Mval) := by
              rw [← Finset.sum_mul]
        _ ≤ C_box * Real.exp (D_box * Mval) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              have h1 := Finset.single_le_sum
                (f := fun i' : Fin n ↦ ∑ m ∈ (Fbox i').coeff.support, |(Fbox i').coeff m|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
              linarith
    -- Step 5: Choose large exponent `T : ℕ` so `F := Fbox + P^T • Finf` works everywhere!
    obtain ⟨T1, hT1⟩ := exists_nat_gt (Real.log (M_inf / m_box + 1) / Real.log 2)
    obtain ⟨T2, hT2⟩ := exists_nat_gt ((D_box + C_inf) / αP)
    obtain ⟨T3, hT3⟩ := exists_nat_gt (Real.log (C_box / c_inf + 1) / Real.log 2)
    obtain ⟨T4, hT4⟩ := exists_nat_gt ((D_box + D_inf + 1) / (Sexp : ℝ))
    let T : ℕ := max (max T1 T2) (max T3 T4)
    have hT_ge1 : (T1 : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
    have hT_ge2 : (T2 : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have hT_ge3 : (T3 : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    have hT_ge4 : (T4 : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    have hpow2_T1 : M_inf / m_box < (2 : ℝ) ^ T := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : Real.log (M_inf / m_box + 1) < (T : ℝ) * Real.log 2 :=
        (div_lt_iff₀ hlog2).mp (hT1.trans_le hT_ge1)
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity), mul_comm, Real.exp_mul, Real.exp_log two_pos,
        Real.rpow_natCast] at h2
      linarith
    have hpow2_T3 : C_box / c_inf < (2 : ℝ) ^ T := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : Real.log (C_box / c_inf + 1) < (T : ℝ) * Real.log 2 :=
        (div_lt_iff₀ hlog2).mp (hT3.trans_le hT_ge3)
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity), mul_comm, Real.exp_mul, Real.exp_log two_pos,
        Real.rpow_natCast] at h2
      linarith
    have hT_αP : D_box + C_inf ≤ (T : ℝ) * αP :=
      ((div_lt_iff₀ hαP_pos).mp (hT2.trans_le hT_ge2)).le
    have hT_Sexp : D_box + D_inf < (T : ℝ) * (Sexp : ℝ) := by
      have h1 := (div_lt_iff₀ (Nat.cast_pos.mpr hSexp_pos)).mp (hT4.trans_le hT_ge4)
      linarith
    let F : Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ) := Fbox + (P ^ T) • Finf
    have hFM : F ∈ M := M.add_mem hFboxM (M.smul_mem (P ^ T) hFinfM)
    -- Verify `evalLaurent a (F i) > 0` for ALL `a > 0` and ALL `i : Fin n`.
    have hF_eval_pos : ∀ a : Fin k → ℝ, (∀ j : Fin k, 0 < a j) →
        ∀ i : Fin n, 0 < AddMonoidAlgebra.evalLaurent a (F i) := by
      intro a ha i
      have hFeval : AddMonoidAlgebra.evalLaurent a (F i) =
          AddMonoidAlgebra.evalLaurent a (Fbox i) +
            (AddMonoidAlgebra.evalLaurent a P) ^ T * AddMonoidAlgebra.evalLaurent a (Finf i) := by
        change AddMonoidAlgebra.evalLaurent a (Fbox i + P ^ T * Finf i) = _
        rw [AddMonoidAlgebra.evalLaurent_add,
          AddMonoidAlgebra.evalLaurent_mul (fun j ↦ (ha j).ne')]
        congr 2
        induction T with
        | zero =>
          change AddMonoidAlgebra.evalLaurent a (AddMonoidAlgebra.single 0 (1 : ℝ)) = 1
          simp [AddMonoidAlgebra.evalLaurent_single]
        | succ t ih =>
          rw [pow_succ, pow_succ, AddMonoidAlgebra.evalLaurent_mul (fun j ↦ (ha j).ne'), ih]
      rw [hFeval]
      let Mval : ℝ := Finset.univ.sup' hFinK fun j : Fin k ↦ |Real.log (a j)|
      have hMle : ∀ j : Fin k, |Real.log (a j)| ≤ Mval :=
        fun j ↦ Finset.le_sup' (fun j' : Fin k ↦ |Real.log (a j')|) (Finset.mem_univ j)
      have hMeq : ∃ j : Fin k, |Real.log (a j)| = Mval := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hFinK
          (fun j' : Fin k ↦ |Real.log (a j')|)
        exact ⟨j, hj.symm⟩
      have hMnn : 0 ≤ Mval := by
        obtain ⟨j, hj⟩ := hMeq
        exact hj ▸ abs_nonneg _
      have hP_eval_pos : 0 < AddMonoidAlgebra.evalLaurent a P :=
        AddMonoidAlgebra.evalLaurent_pos_of_isPosLaurent ha hP_pos
      by_cases h1 : Mval ≤ R₀
      · -- Inner box: `Fbox i ≥ m_box`, `|Finf i| ≤ M_inf`, `P ≤ 1/2`.
        have haBox1 : a ∈ Box1 := hlog_in_Box1 a ha fun j ↦ (hMle j).trans (by linarith)
        have hfb : m_box ≤ AddMonoidAlgebra.evalLaurent a (Fbox i) := hm_box_le i a haBox1
        have hfi : |AddMonoidAlgebra.evalLaurent a (Finf i)| ≤ M_inf := hM_inf_le i a haBox1
        have hPle : AddMonoidAlgebra.evalLaurent a P ≤ 1 / 2 :=
          hP_inner a ha fun j ↦ (hMle j).trans h1
        have hPpow : (AddMonoidAlgebra.evalLaurent a P) ^ T ≤ (1 / 2 : ℝ) ^ T :=
          pow_le_pow_left₀ hP_eval_pos.le hPle T
        have hterm_small : |(AddMonoidAlgebra.evalLaurent a P) ^ T *
            AddMonoidAlgebra.evalLaurent a (Finf i)| < m_box := by
          rw [abs_mul, abs_of_pos (pow_pos hP_eval_pos T)]
          calc
            (AddMonoidAlgebra.evalLaurent a P) ^ T * |AddMonoidAlgebra.evalLaurent a (Finf i)|
                ≤ (1 / 2 : ℝ) ^ T * M_inf :=
                  mul_le_mul hPpow hfi (abs_nonneg _) (by positivity)
            _ < m_box := by
                  rw [one_div, inv_pow, ← div_eq_inv_mul, div_lt_iff₀ (pow_pos two_pos T)]
                  have := (div_lt_iff₀ hm_box_pos).mp hpow2_T1
                  linarith
        have := (abs_lt.mp hterm_small).1
        linarith
      · push Not at h1
        by_cases h2 : Mval ≤ R₀ + 1
        · -- Annulus: both `Fbox i > 0` and `Finf i > 0`!
          have haBox1 : a ∈ Box1 := hlog_in_Box1 a ha fun j ↦ (hMle j).trans h2
          have hfb : 0 < AddMonoidAlgebra.evalLaurent a (Fbox i) := hFbox_pos a haBox1 i
          have hfi : 0 < AddMonoidAlgebra.evalLaurent a (Finf i) :=
            lt_of_lt_of_le (mul_pos hc_inf_pos (Real.exp_pos _))
              (hFinf_lb a ha Mval h1.le hMle hMeq i)
          exact add_pos hfb (mul_pos (pow_pos hP_eval_pos T) hfi)
        · -- Outer region: `P^T * Finf i > |Fbox i|`.
          push Not at h2
          have hPge : 2 * Real.exp (αP * Mval) ≤ AddMonoidAlgebra.evalLaurent a P :=
            hP_outer a ha Mval h2.le hMeq
          have hPpow : (2 : ℝ) ^ T * Real.exp ((T : ℝ) * αP * Mval) ≤
              (AddMonoidAlgebra.evalLaurent a P) ^ T := by
            have hpow := pow_le_pow_left₀ (by positivity) hPge T
            rw [mul_pow, ← Real.exp_natCast_mul] at hpow
            simpa [mul_assoc] using hpow
          have hfi : c_inf * Real.exp (-C_inf * Mval) ≤ AddMonoidAlgebra.evalLaurent a (Finf i) :=
            hFinf_lb a ha Mval (by linarith) hMle hMeq i
          have hprod : (2 : ℝ) ^ T * c_inf * Real.exp (((T : ℝ) * αP - C_inf) * Mval) ≤
              (AddMonoidAlgebra.evalLaurent a P) ^ T * AddMonoidAlgebra.evalLaurent a (Finf i) := by
            calc
              (2 : ℝ) ^ T * c_inf * Real.exp (((T : ℝ) * αP - C_inf) * Mval)
                  = ((2 : ℝ) ^ T * Real.exp ((T : ℝ) * αP * Mval)) *
                      (c_inf * Real.exp (-C_inf * Mval)) := by
                    rw [show ((T : ℝ) * αP - C_inf) * Mval =
                      (T : ℝ) * αP * Mval + (-C_inf * Mval) by ring, Real.exp_add]; ring
              _ ≤ (AddMonoidAlgebra.evalLaurent a P) ^ T *
                    AddMonoidAlgebra.evalLaurent a (Finf i) :=
                    mul_le_mul hPpow hfi (by positivity) (pow_pos hP_eval_pos T).le
          have hfb : |AddMonoidAlgebra.evalLaurent a (Fbox i)| ≤
              C_box * Real.exp (D_box * Mval) := hFbox_growth a ha Mval hMnn hMle i
          have hstrict : C_box * Real.exp (D_box * Mval) <
              (2 : ℝ) ^ T * c_inf * Real.exp (((T : ℝ) * αP - C_inf) * Mval) := by
            have hcoef : C_box < (2 : ℝ) ^ T * c_inf := (div_lt_iff₀ hc_inf_pos).mp hpow2_T3
            have hexp : Real.exp (D_box * Mval) ≤ Real.exp (((T : ℝ) * αP - C_inf) * Mval) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hMnn)
            exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hcoef (Real.exp_pos _))
              (mul_le_mul_of_nonneg_left hexp (by positivity))
          have := (abs_le.mp hfb).1
          linarith
    -- Verify `IsPosLaurent (laurentInitialForm v (F i))` for ALL `v ≠ 0` and ALL `i : Fin n`.
    have hF_init_pos : ∀ v : Fin k → ℝ, v ≠ 0 →
        ∀ i : Fin n, AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v (F i)) := by
      intro v hv i
      let Mv : ℝ := Finset.univ.sup' hFinK fun j : Fin k ↦ |v j|
      have hMv_pos : 0 < Mv := by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
        exact lt_of_lt_of_le (abs_pos.mpr hj₀)
          (Finset.le_sup' (fun j' : Fin k ↦ |v j'|) (Finset.mem_univ j₀))
      let v₀ : Fin k → ℝ := Mv⁻¹ • v
      have hv₀_le : ∀ j : Fin k, |v₀ j| ≤ 1 := by
        intro j
        rw [show |v₀ j| = |v j| / Mv by
          simp [v₀, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hMv_pos), div_eq_inv_mul]]
        exact (div_le_one hMv_pos).mpr
          (Finset.le_sup' (fun j' : Fin k ↦ |v j'|) (Finset.mem_univ j))
      have hv₀_eq : ∃ j : Fin k, |v₀ j| = 1 := by
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hFinK (fun j' : Fin k ↦ |v j'|)
        refine ⟨j₀, ?_⟩
        rw [show |v₀ j₀| = |v j₀| / Mv by
          simp [v₀, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hMv_pos), div_eq_inv_mul],
          ← hj₀, div_self hMv_pos.ne']
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0; obtain ⟨j, hj⟩ := hv₀_eq; simp [h0] at hj
      rw [show v = Mv • v₀ by
        ext j; simp [v₀, smul_eq_mul, mul_inv_cancel_left₀ hMv_pos.ne'],
        laurentInitialForm_smul_dir hMv_pos]
      change AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v₀ (Fbox i + P ^ T * Finf i))
      have hPT_pos : AddMonoidAlgebra.IsPosLaurent (P ^ T) := isPosLaurent_pow hP_pos T
      have hPT_init : AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v₀ (P ^ T)) :=
        isPosLaurent_laurentInitialForm_of_isPosLaurent v₀ hPT_pos
      have hFinf_init : AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v₀ (Finf i)) :=
        hFinfInit v₀ hv₀_ne i
      have hPTFinf_ne : P ^ T * Finf i ≠ 0 := by
        have hprod := isPosLaurent_mul hPT_init hFinf_init
        rw [← laurentInitialForm_mul_of_initialForm_pos v₀ hPT_init hFinf_init] at hprod
        intro h0; rw [h0, laurentInitialForm_zero] at hprod; exact hprod.ne_zero rfl
      have hdeg_lt : laurentWeightedDeg v₀ (Fbox i) < laurentWeightedDeg v₀ (P ^ T * Finf i) := by
        have hFbox_deg : laurentWeightedDeg v₀ (Fbox i) ≤ D_box := by
          by_cases h0 : Fbox i = 0
          · rw [h0, laurentWeightedDeg_zero]; exact hD_box_nn
          · obtain ⟨m, hm, hdeg⟩ := exists_mem_support_laurentWeight_eq v₀ h0
            rw [← hdeg, laurentWeight_def]
            have h1 : ∑ j : Fin k, v₀ j * (m j : ℝ) ≤ ∑ j : Fin k, |(m j : ℝ)| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              calc
                v₀ j * (m j : ℝ) ≤ |v₀ j * (m j : ℝ)| := le_abs_self _
                _ = |v₀ j| * |(m j : ℝ)| := abs_mul _ _
                _ ≤ 1 * |(m j : ℝ)| := mul_le_mul_of_nonneg_right (hv₀_le j) (abs_nonneg _)
                _ = |(m j : ℝ)| := one_mul _
            have h2 := Finset.single_le_sum
              (f := fun m' : Fin k →₀ ℤ ↦ ∑ j : Fin k, |(m' j : ℝ)|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hm
            have h3 := Finset.single_le_sum
              (f := fun i' : Fin n ↦ ∑ m' ∈ (Fbox i').coeff.support, ∑ j : Fin k, |(m' j : ℝ)|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ i)
            linarith
        have hFinf_deg : -D_inf ≤ laurentWeightedDeg v₀ (Finf i) := by
          have hne : Finf i ≠ 0 := by
            intro h0; rw [h0, laurentInitialForm_zero] at hFinf_init; exact hFinf_init.ne_zero rfl
          obtain ⟨m, hm, hdeg⟩ := exists_mem_support_laurentWeight_eq v₀ hne
          rw [← hdeg, laurentWeight_def]
          have h1 : -(∑ j : Fin k, |(m j : ℝ)|) ≤ ∑ j : Fin k, v₀ j * (m j : ℝ) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have habs : |v₀ j * (m j : ℝ)| ≤ |(m j : ℝ)| := by
              rw [abs_mul]
              calc
                |v₀ j| * |(m j : ℝ)| ≤ 1 * |(m j : ℝ)| :=
                  mul_le_mul_of_nonneg_right (hv₀_le j) (abs_nonneg _)
                _ = |(m j : ℝ)| := one_mul _
            exact (abs_le.mp habs).1
          have h2 := Finset.single_le_sum
            (f := fun m' : Fin k →₀ ℤ ↦ ∑ j : Fin k, |(m' j : ℝ)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hm
          have h3 := Finset.single_le_sum
            (f := fun i' : Fin n ↦ ∑ m' ∈ (Finf i').coeff.support, ∑ j : Fin k, |(m' j : ℝ)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i)
          linarith
        rw [laurentWeightedDeg_mul_of_initialForm_pos v₀ hPT_init hFinf_init,
          laurentWeightedDeg_pow_of_isPosLaurent v₀ hP_pos T]
        have hP_d : (Sexp : ℝ) ≤ laurentWeightedDeg v₀ P := hP_deg v₀ hv₀_le hv₀_eq
        have hPT_d : (T : ℝ) * (Sexp : ℝ) ≤ (T : ℝ) * laurentWeightedDeg v₀ P :=
          mul_le_mul_of_nonneg_left hP_d (Nat.cast_nonneg T)
        linarith
      rw [laurentInitialForm_add_of_lt v₀ hPTFinf_ne hdeg_lt,
        laurentInitialForm_mul_of_initialForm_pos v₀ hPT_init hFinf_init]
      exact isPosLaurent_mul hPT_init hFinf_init
    -- Step 6: Apply Handelman's theorem to `F`!
    obtain ⟨u, _, huF⟩ :=
      exists_pos_smul_isPosLaurentTuple_of_eval_pos_of_initialForm_pos F hF_eval_pos hF_init_pos
    exact ⟨u • F, M.smul_mem u hFM, huF⟩

end Patching

end PaperLib
