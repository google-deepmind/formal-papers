module

public import PaperLib.Analysis.Pseudodifferential.UniformSobolevBounds
public import PaperLib.Analysis.Pseudodifferential.FriedrichsCommutator
public import PaperLib.Analysis.PseudodifferentialHyperbolic.FriedrichsMollifier
public import PaperLib.Analysis.PseudodifferentialHyperbolic.HyperbolicEnergy
public import PaperLib.Analysis.PseudodifferentialHyperbolic.TimeDependentSymbols

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy Estimates, Uniqueness, and Double-Mollified ODE Bounds for Diagonal Hyperbolic Systems

This module establishes the energy-method infrastructure for first-order diagonal
pseudodifferential hyperbolic systems on `[0, T] × ℝⁿ` of the form
`(-i) ∂_t U_j = Op(a_j(t)) U_j + ∑_k Op(b_{jk}(t)) U_k + G_j(t)`
with real-valued first-order diagonal symbols `a_j ∈ C([0, T], S¹_{\mathrm{unif}})` and
zero-order coupling symbols `b_{jk} ∈ C([0, T], S⁰_{\mathrm{unif}})`:

1. **System and solution predicates**:
   `PaperLib.PseudodifferentialHyperbolic.IsDiagonalHyperbolicSys`,
   `PaperLib.PseudodifferentialHyperbolic.IsDiagonalHyperbolicSol`, and linearity under subtraction
   `PaperLib.PseudodifferentialHyperbolic.isDiagonalHyperbolicSol_sub`.
2. **Differential Gronwall inequality**:
   `PaperLib.PseudodifferentialHyperbolic.gronwall_Icc_of_hasDerivWithinAt` and its
   nonnegative-forcing corollary
   `PaperLib.PseudodifferentialHyperbolic.gronwall_Icc_of_hasDerivWithinAt_nonneg`.
3. **Uniqueness of `H⁰` solutions**:
   `PaperLib.PseudodifferentialHyperbolic.diagonalHyperbolic_unique`.
4. **Double-mollified Friedrichs regularization and uniform `H⁰` / `H²` ODE bounds**:
   `PaperLib.PseudodifferentialHyperbolic.doubleMollDiagCLM`,
   `PaperLib.PseudodifferentialHyperbolic.regLowerCLM`,
   `PaperLib.PseudodifferentialHyperbolic.exists_uniform_H0_energy_const`,
   `PaperLib.PseudodifferentialHyperbolic.exists_doubleMoll_H0_ode_sol`, and
   `PaperLib.PseudodifferentialHyperbolic.exists_doubleMoll_H2_ode_sol_and_uniform_bound`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Topology MeasureTheory
open scoped InnerProductSpace BesselPotentialSpace

namespace PaperLib.PseudodifferentialHyperbolic

open TauCeti _root_.PseudodifferentialHyperbolic

/-! ### Private Auxiliary Lemmas -/

section Helpers

private lemma copy_self_bessel {n : ℕ} {s : ℝ} (u : H^{s}(CoordinateSpace n, ℂ)) :
    u.copy s rfl = u :=
  BesselPotentialSpace.ext (BesselPotentialSpace.toDistr_copy u rfl)

private lemma norm_copy_bessel {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (u : H^{s₁}(CoordinateSpace n, ℂ)) : ‖u.copy s₂ h‖ = ‖u‖ := by
  subst h; simp only [copy_self_bessel]

private lemma copy_eq_inclusion_bessel {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (u : H^{s₁}(CoordinateSpace n, ℂ)) :
    u.copy s₂ h = BesselPotentialSpace.inclusion (le_of_eq h.symm) u := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_copy u h, BesselPotentialSpace.toDistr_inclusion]

private lemma copy_sub_bessel {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (u v : H^{s₁}(CoordinateSpace n, ℂ)) : u.copy s₂ h - v.copy s₂ h = (u - v).copy s₂ h := by
  subst h; simp only [copy_self_bessel]

private lemma copy_smul_bessel {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂) (c : ℂ)
    (u : H^{s₁}(CoordinateSpace n, ℂ)) : (c • u).copy s₂ h = c • u.copy s₂ h := by
  subst h; simp only [copy_self_bessel]

private lemma mollifierCLM_copy {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂) (ε : ℝ)
    (u : H^{s₁}(CoordinateSpace n, ℂ)) :
    (TauCeti.mollifierCLM s₁ ε u).copy s₂ h = TauCeti.mollifierCLM s₂ ε (u.copy s₂ h) := by
  subst h; simp only [copy_self_bessel]

private lemma toDistr_sobolevMap_copy {n : ℕ} {s₁ s₂ m : ℝ} (h : s₁ = s₂)
    (a : Symbol n ℂ ℂ m) (ha : a.IsUniform) (u : H^{s₁}(CoordinateSpace n, ℂ)) :
    (sobolevMap s₂ a ha (u.copy s₂ h)).toDistr = (sobolevMap s₁ a ha u).toDistr := by
  subst h; simp only [copy_self_bessel]

private lemma sobolevMap_congr_symbol {n : ℕ} {s m : ℝ} {a₁ a₂ : Symbol n ℂ ℂ m}
    (h : a₁ = a₂) (h₁ : a₁.IsUniform) (h₂ : a₂.IsUniform) :
    sobolevMap s a₁ h₁ = sobolevMap s a₂ h₂ := by
  subst h; exact sobolevMap_congr_proof s a₁ h₁ h₂

private lemma toDistr_sum_bessel {n : ℕ} {s : ℝ} {ι : Type*} (I : Finset ι)
    (f : ι → H^{s}(CoordinateSpace n, ℂ)) :
    (∑ j ∈ I, f j).toDistr = ∑ j ∈ I, (f j).toDistr := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, BesselPotentialSpace.toDistr_add, ih, Finset.sum_insert ha]

private lemma tendsto_sum_real {ι α : Type*} {l : Filter α} (I : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ I, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ I, f i x) l (𝓝 (∑ i ∈ I, c i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_real {ι : Type*} {S : Set ℝ} (I : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ I, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ ∑ i ∈ I, f i t) S := fun t ht ↦
  tendsto_sum_real I fun i hi ↦ hf i hi t ht

private lemma sq_sum_fin_le {m : ℕ} (x : Fin m → ℝ) :
    (∑ i : Fin m, x i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) x (fun _ ↦ (1 : ℝ))
  simpa [Fintype.card_fin, mul_comm] using h

private lemma isBoundedBilinearMap_re_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    IsBoundedBilinearMap ℝ (fun p : H × H ↦ (⟪p.1, p.2⟫_ℂ).re) where
  add_left x₁ x₂ y := by rw [inner_add_left, Complex.add_re]
  smul_left c x y := by
    change (⟪(c : ℂ) • x, y⟫_ℂ).re = c * (⟪x, y⟫_ℂ).re
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  add_right x y₁ y₂ := by rw [inner_add_right, Complex.add_re]
  smul_right c x y := by
    change (⟪x, (c : ℂ) • y⟫_ℂ).re = c * (⟪x, y⟫_ℂ).re
    rw [inner_smul_right, Complex.re_ofReal_mul]
  bound := ⟨1, zero_lt_one, fun x y ↦ by
    rw [one_mul, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y)⟩

private lemma hasDerivWithinAt_norm_sq_bessel {n : ℕ} {s : ℝ} {S : Set ℝ} {t : ℝ}
    {u : ℝ → H^{s}(CoordinateSpace n, ℂ)} {du : H^{s}(CoordinateSpace n, ℂ)}
    (hu : HasDerivWithinAt u du S t) :
    HasDerivWithinAt (fun τ ↦ ‖u τ‖ ^ 2) (2 * (⟪du.toLp, (u t).toLp⟫_ℂ).re) S t := by
  let L0 := (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ s 2).toLinearIsometry
  let L : H^{s}(CoordinateSpace n, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    L0.toContinuousLinearMap.restrictScalars ℝ
  have hL : ∀ v : H^{s}(CoordinateSpace n, ℂ), L v = v.toLp := fun v ↦
    BesselPotentialSpace.toLpₗᵢ_apply v
  have hlp : HasDerivWithinAt (fun τ ↦ (u τ).toLp) du.toLp S t := by
    have h := L.hasFDerivAt.comp_hasDerivWithinAt t hu
    simpa only [Function.comp_def, hL] using h
  have hpair : HasDerivWithinAt (fun τ ↦ ((u τ).toLp, (u τ).toLp)) (du.toLp, du.toLp) S t :=
    ((ContinuousLinearMap.id ℝ (Lp ℂ 2 (volume : Measure (CoordinateSpace n)))).prod
      (ContinuousLinearMap.id ℝ _)).hasFDerivAt.comp_hasDerivWithinAt t hlp
  have hre :=
    (isBoundedBilinearMap_re_inner.hasFDerivAt ((u t).toLp, (u t).toLp)).comp_hasDerivWithinAt t
      hpair
  have hfun : (fun τ ↦ ‖u τ‖ ^ 2) = fun τ ↦ (⟪(u τ).toLp, (u τ).toLp⟫_ℂ).re := by
    funext τ
    rw [← BesselPotentialSpace.norm_toLp_eq (u τ), inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hval :
      (isBoundedBilinearMap_re_inner.deriv ((u t).toLp, (u t).toLp)) (du.toLp, du.toLp) =
        2 * (⟪du.toLp, (u t).toLp⟫_ℂ).re := by
    change (⟪(u t).toLp, du.toLp⟫_ℂ).re + (⟪du.toLp, (u t).toLp⟫_ℂ).re = _
    rw [← inner_conj_symm du.toLp (u t).toLp, Complex.conj_re]; ring
  rw [hfun, ← hval]
  exact hre

private lemma norm_inclusion_apply_le {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    (u : H^{s₂}(CoordinateSpace n, ℂ)) : ‖BesselPotentialSpace.inclusion h u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (BesselPotentialSpace.inclusion h).le_of_opNorm_le (BesselPotentialSpace.norm_inclusion_le h) u

private lemma norm_mollifier_apply_le {n : ℕ} (s ε : ℝ) (u : H^{s}(CoordinateSpace n, ℂ)) :
    ‖TauCeti.mollifierCLM s ε u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (TauCeti.mollifierCLM s ε).le_of_opNorm_le (TauCeti.norm_mollifierCLM_le_one s ε) u

private lemma continuousOnUniform_extendZero {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ} {S : Set ℝ}
    [DecidablePred (· ∈ S)] {a : ℝ → Symbol n V W m} (ha : ContinuousOnUniform S a) :
    ContinuousOnUniform S (fun t ↦ if t ∈ S then a t else 0) := by
  rw [continuousOnUniform_iff] at ha ⊢
  refine ⟨fun t ht ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact ha.1 t ht,
    fun α β t₀ ht₀ ↦ (ha.2 α β t₀ ht₀).congr' ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, ite_eq_left_iff.mpr fun h ↦ absurd ht₀ h]

private lemma isUniform_extendZero {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ} {S : Set ℝ}
    [DecidablePred (· ∈ S)] {a : ℝ → Symbol n V W m} (ha : ContinuousOnUniform S a) :
    ∀ t : ℝ, (if t ∈ S then a t else (0 : Symbol n V W m)).IsUniform := fun t ↦ by
  by_cases ht : t ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact ha.isUniform ht
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]; exact Symbol.isUniform_zero

private lemma sum_sq_le_of_add_bound {m : ℕ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {x y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, y i ≤ M₁ * x i + M₂ * ∑ j : Fin m, x j) :
    ∑ i : Fin m, y i ^ 2 ≤ (2 * M₁ + 2 * (m : ℝ) * M₂) ^ 2 * ∑ i : Fin m, x i ^ 2 := by
  have hcs := sq_sum_fin_le x
  have hterm : ∀ i : Fin m,
      y i ^ 2 ≤ 2 * M₁ ^ 2 * x i ^ 2 + 2 * M₂ ^ 2 * (∑ j : Fin m, x j) ^ 2 := fun i ↦ by
    have h1 : y i ^ 2 ≤ (M₁ * x i + M₂ * ∑ j : Fin m, x j) ^ 2 := by nlinarith [hy i, hxy i]
    nlinarith [sq_nonneg (M₁ * x i - M₂ * ∑ j : Fin m, x j)]
  have hsum : ∑ i : Fin m, y i ^ 2 ≤
      (2 * M₁ ^ 2 + 2 * (m : ℝ) ^ 2 * M₂ ^ 2) * ∑ i : Fin m, x i ^ 2 := by
    calc ∑ i : Fin m, y i ^ 2
        ≤ ∑ i : Fin m, (2 * M₁ ^ 2 * x i ^ 2 + 2 * M₂ ^ 2 * (∑ j : Fin m, x j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * M₁ ^ 2 * (∑ i : Fin m, x i ^ 2) +
            (m : ℝ) * (2 * M₂ ^ 2 * (∑ j : Fin m, x j) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 2 * M₁ ^ 2 * (∑ i : Fin m, x i ^ 2) +
            (m : ℝ) * (2 * M₂ ^ 2 * ((m : ℝ) * ∑ j : Fin m, x j ^ 2)) := by gcongr
      _ = (2 * M₁ ^ 2 + 2 * (m : ℝ) ^ 2 * M₂ ^ 2) * ∑ i : Fin m, x i ^ 2 := by ring
  have hcoeff : 2 * M₁ ^ 2 + 2 * (m : ℝ) ^ 2 * M₂ ^ 2 ≤ (2 * M₁ + 2 * (m : ℝ) * M₂) ^ 2 := by
    nlinarith [mul_nonneg hM₁ (mul_nonneg (Nat.cast_nonneg m) hM₂), sq_nonneg M₁,
      sq_nonneg ((m : ℝ) * M₂)]
  exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)))

private lemma exists_real_principal_energy_bound_on_Icc {n m : ℕ} {T : ℝ}
    {a : Fin m → ℝ → Symbol n ℂ ℂ 1}
    (hreal : ∀ i : Fin m, ∀ t ∈ Set.Icc 0 T, ∀ x ξ : CoordinateSpace n,
      (((a i t).coefficient (x, ξ)) 1).im = 0)
    (ha : ∀ i : Fin m, ContinuousOnUniform (Set.Icc 0 T) (a i))
    (haU : ∀ i t, (a i t).IsUniform) :
    ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ i : Fin m, ∀ t ∈ Set.Icc 0 T, ∀ v : H^{1}(CoordinateSpace n, ℂ),
        (⟪(Complex.I • sobolevMap 1 (a i t) (haU i t) v).toLp,
            (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v).toLp⟫_ℂ).re ≤
          C_p * ‖BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v‖ ^ 2 := by
  obtain ⟨C_a, K₁, K₂, hCa0, hCa⟩ := exists_abs_re_inner_I_smul_sobolevMap_le n
  choose Ma_i hMa_i0 hMa_i using fun i ↦
    ContinuousOnUniform.exists_uniformSeminorm_bound_on_Icc (ha i) K₁ K₂
  refine ⟨C_a * ∑ i : Fin m, Ma_i i, mul_nonneg hCa0 (Finset.sum_nonneg fun i _ ↦ hMa_i0 i),
    fun i t ht v ↦ ?_⟩
  have hbd := hCa (haU i t) (hreal i t ht) (Finset.sum_nonneg fun j _ ↦ hMa_i0 j)
    (fun γ δ hγ hδ ↦ (hMa_i i t ht γ δ hγ hδ).trans
      (Finset.single_le_sum (f := Ma_i) (fun j _ ↦ hMa_i0 j) (Finset.mem_univ i))) v
  rw [BesselPotentialSpace.norm_toLp_eq] at hbd
  exact (le_abs_self _).trans hbd

private lemma exists_norm_sobolevMap_family_bound_on_Icc {n : ℕ} {ι : Type*} [Finite ι]
    {s m T : ℝ} {b : ι → ℝ → Symbol n ℂ ℂ m}
    (hb : ∀ i : ι, ContinuousOnUniform (Set.Icc 0 T) (b i)) (hbU : ∀ i t, (b i t).IsUniform) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι, ∀ t ∈ Set.Icc 0 T, ‖sobolevMap s (b i t) (hbU i t)‖ ≤ M := by
  have _ : Fintype ι := Fintype.ofFinite ι
  choose Mi hMi0 hMi using fun i : ι ↦
    ContinuousOnUniform.exists_norm_sobolevMap_bound_on_Icc s (hb i) (hbU i)
  exact ⟨∑ i : ι, Mi i, Finset.sum_nonneg fun i _ ↦ hMi0 i, fun i t ht ↦
    (hMi i t ht).trans (Finset.single_le_sum (f := Mi) (fun k _ ↦ hMi0 k) (Finset.mem_univ i))⟩

private lemma exists_pos_le_finite {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i : ι, δ ≤ f i := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let S : Finset ℝ := insert 1 (Finset.univ.image f)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨S.min' hS, (Finset.lt_min'_iff S hS).mpr fun x hx ↦ ?_, fun i ↦
    Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i)))⟩
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact zero_lt_one
  · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩; exact hf i

end Helpers

/-! ### 1. System and Solution Predicates -/

section SystemAndSolution

/-- A first-order diagonal-real pseudodifferential hyperbolic system on `[0, T] × ℝⁿ`
with `m` components: `0 < T`, each diagonal first-order symbol `a i t` has real scalar value
on `[0, T]`, each `a i` is uniformly continuous in `S¹_{\mathrm{unif}}`, and each lower-order
coupling symbol `b i j` is uniformly continuous in `S⁰_{\mathrm{unif}}`. -/
def IsDiagonalHyperbolicSys {n m : ℕ} (T : ℝ)
    (a : Fin m → ℝ → Symbol n ℂ ℂ 1)
    (b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0) : Prop :=
  0 < T ∧
    (∀ i : Fin m, ∀ t ∈ Set.Icc 0 T, ∀ x ξ : CoordinateSpace n,
      (((a i t).coefficient (x, ξ)) 1).im = 0) ∧
    (∀ i : Fin m, ContinuousOnUniform (Set.Icc 0 T) (a i)) ∧
    (∀ i j : Fin m, ContinuousOnUniform (Set.Icc 0 T) (b i j))

/-- Unfolding characterization of
`PaperLib.PseudodifferentialHyperbolic.IsDiagonalHyperbolicSys`. -/
theorem isDiagonalHyperbolicSys_iff {n m : ℕ} (T : ℝ)
    (a : Fin m → ℝ → Symbol n ℂ ℂ 1)
    (b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0) :
    IsDiagonalHyperbolicSys T a b ↔
      0 < T ∧
        (∀ i : Fin m, ∀ t ∈ Set.Icc 0 T, ∀ x ξ : CoordinateSpace n,
          (((a i t).coefficient (x, ξ)) 1).im = 0) ∧
        (∀ i : Fin m, ContinuousOnUniform (Set.Icc 0 T) (a i)) ∧
        (∀ i j : Fin m, ContinuousOnUniform (Set.Icc 0 T) (b i j)) :=
  Iff.rfl

/-- An `H⁰`-solution `U ∈ C([0, T], H⁰(ℝⁿ, ℂ)^m) ∩ C¹([0, T], H⁻¹(ℝⁿ, ℂ)^m)` to the diagonal
first-order hyperbolic Cauchy problem
`(-i) ∂_t U_j = Op(a_j(t)) U_j + ∑_k Op(b_{jk}(t)) U_k + G_j(t)`, `U(0) = U₀`. -/
def IsDiagonalHyperbolicSol {n m : ℕ} (T : ℝ)
    (a : Fin m → ℝ → Symbol n ℂ ℂ 1)
    (b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0)
    (U₀ : Fin m → H^{0}(CoordinateSpace n, ℂ))
    (G : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ))
    (U : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ)) : Prop :=
  (∀ i : Fin m, ContinuousOn (U i) (Set.Icc 0 T)) ∧
    (∀ i : Fin m, U i 0 = U₀ i) ∧
    ∃ dtU : Fin m → ℝ → H^{-1}(CoordinateSpace n, ℂ),
      (∀ i : Fin m, ContinuousOn (dtU i) (Set.Icc 0 T)) ∧
      (∀ i : Fin m, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt
          (fun τ ↦ BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U i τ))
          (dtU i t) (Set.Icc 0 T) t) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ ha : ∀ i, (a i t).IsUniform, ∀ hb : ∀ i j, (b i j t).IsUniform,
        ∀ i : Fin m,
          ((-Complex.I : ℂ) • (dtU i t).toDistr) =
            (sobolevMap 0 (a i t) (ha i) (U i t)).toDistr +
              (∑ j : Fin m, (sobolevMap 0 (b i j t) (hb i j) (U j t)).toDistr) +
              (G i t).toDistr

/-- Unfolding characterization of
`PaperLib.PseudodifferentialHyperbolic.IsDiagonalHyperbolicSol`. -/
theorem isDiagonalHyperbolicSol_iff {n m : ℕ} (T : ℝ)
    (a : Fin m → ℝ → Symbol n ℂ ℂ 1)
    (b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0)
    (U₀ : Fin m → H^{0}(CoordinateSpace n, ℂ))
    (G : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ))
    (U : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ)) :
    IsDiagonalHyperbolicSol T a b U₀ G U ↔
      (∀ i : Fin m, ContinuousOn (U i) (Set.Icc 0 T)) ∧
        (∀ i : Fin m, U i 0 = U₀ i) ∧
        ∃ dtU : Fin m → ℝ → H^{-1}(CoordinateSpace n, ℂ),
          (∀ i : Fin m, ContinuousOn (dtU i) (Set.Icc 0 T)) ∧
          (∀ i : Fin m, ∀ t ∈ Set.Icc 0 T,
            HasDerivWithinAt
              (fun τ ↦ BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U i τ))
              (dtU i t) (Set.Icc 0 T) t) ∧
          ∀ t ∈ Set.Icc 0 T, ∀ ha : ∀ i, (a i t).IsUniform, ∀ hb : ∀ i j, (b i j t).IsUniform,
            ∀ i : Fin m,
              ((-Complex.I : ℂ) • (dtU i t).toDistr) =
                (sobolevMap 0 (a i t) (ha i) (U i t)).toDistr +
                  (∑ j : Fin m, (sobolevMap 0 (b i j t) (hb i j) (U j t)).toDistr) +
                  (G i t).toDistr :=
  Iff.rfl

/-- Difference of two `H⁰` solutions solves the diagonal hyperbolic system with the
difference of their initial data and forcing terms. -/
theorem isDiagonalHyperbolicSol_sub {n m : ℕ} {T : ℝ}
    {a : Fin m → ℝ → Symbol n ℂ ℂ 1} {b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    {U₀₁ U₀₂ : Fin m → H^{0}(CoordinateSpace n, ℂ)}
    {G₁ G₂ U₁ U₂ : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ)}
    (h₁ : IsDiagonalHyperbolicSol T a b U₀₁ G₁ U₁)
    (h₂ : IsDiagonalHyperbolicSol T a b U₀₂ G₂ U₂) :
    IsDiagonalHyperbolicSol T a b
      (fun i ↦ U₀₁ i - U₀₂ i) (fun i t ↦ G₁ i t - G₂ i t) (fun i t ↦ U₁ i t - U₂ i t) := by
  rcases h₁ with ⟨hU₁_cont, hU₁_0, dtU₁, hdt₁_cont, hdt₁_deriv, hdt₁_pde⟩
  rcases h₂ with ⟨hU₂_cont, hU₂_0, dtU₂, hdt₂_cont, hdt₂_deriv, hdt₂_pde⟩
  refine ⟨fun i ↦ (hU₁_cont i).sub (hU₂_cont i),
    fun i ↦ by dsimp only; rw [hU₁_0 i, hU₂_0 i],
    fun i t ↦ dtU₁ i t - dtU₂ i t,
    fun i ↦ (hdt₁_cont i).sub (hdt₂_cont i),
    fun i t ht ↦ ?_,
    fun t ht ha hb i ↦ ?_⟩
  · have hsub : HasDerivWithinAt
        (fun τ ↦ BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U₁ i τ) -
          BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (U₂ i τ))
        (dtU₁ i t - dtU₂ i t) (Set.Icc 0 T) t :=
      (hdt₁_deriv i t ht).sub (hdt₂_deriv i t ht)
    simpa only [map_sub] using hsub
  · dsimp only
    rw [BesselPotentialSpace.toDistr_sub, smul_sub, hdt₁_pde t ht ha hb i, hdt₂_pde t ht ha hb i]
    simp only [map_sub, BesselPotentialSpace.toDistr_sub, Finset.sum_sub_distrib]
    abel

end SystemAndSolution

/-! ### 2. Differential Gronwall Lemma on `[0, T]` -/

section Gronwall

/-- **Differential Gronwall inequality on `[0, T]`**: if `E, g` are continuous on `[0, T]` and
at every `t ∈ [0, T]` the function `E` admits a derivative within `[0, T]` satisfying
`dE ≤ γ * E t + g t`, then
`E t ≤ exp (γ * t) * (E 0 + ∫ τ in 0..t, exp (-(γ * τ)) * g τ)` for all `t ∈ [0, T]`. -/
theorem gronwall_Icc_of_hasDerivWithinAt {T γ : ℝ} (hT : 0 < T) (_hγ : 0 ≤ γ)
    {E g : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hE_deriv : ∀ t ∈ Set.Icc 0 T,
      ∃ dE : ℝ, HasDerivWithinAt E dE (Set.Icc 0 T) t ∧ dE ≤ γ * E t + g t) :
    ∀ t ∈ Set.Icc 0 T,
      E t ≤ Real.exp (γ * t) * (E 0 + ∫ τ in (0 : ℝ)..t, Real.exp (-(γ * τ)) * g τ) := by
  classical
  let h : ℝ → ℝ := fun τ ↦ Real.exp (-(γ * τ)) * g τ
  have hexp_cont : Continuous fun τ : ℝ ↦ Real.exp (-(γ * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hInt_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, h s) (h t) (Set.Icc 0 T) t :=
    fun t ht ↦ TauCeti.hasDerivWithinAt_integral_Icc (hexp_cont.continuousOn.mul hg_cont) ht
  let F : ℝ → ℝ := fun τ ↦ Real.exp (-(γ * τ)) * E τ - ∫ s in (0 : ℝ)..τ, h s
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    (hexp_cont.continuousOn.mul hE_cont).sub (fun t ht ↦ (hInt_deriv t ht).continuousWithinAt)
  let dEfun : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc 0 T then Classical.choose (hE_deriv t ht) else 0
  let F' : ℝ → ℝ := fun t ↦ Real.exp (-(γ * t)) * (dEfun t - γ * E t - g t)
  have hF_deriv : ∀ t ∈ interior (Set.Icc 0 T),
      HasDerivWithinAt F (F' t) (interior (Set.Icc 0 T)) t := fun t ht_int ↦ by
    have ht : t ∈ Set.Icc 0 T := interior_subset ht_int
    have hE_t : HasDerivWithinAt E (dEfun t) (Set.Icc 0 T) t := by
      simpa only [dEfun, ht, ↓reduceDIte] using (Classical.choose_spec (hE_deriv t ht)).1
    have hlin : HasDerivAt (fun τ : ℝ ↦ -(γ * τ)) (-γ) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (-γ) * τ) (-γ) t := by
        simpa using (hasDerivAt_id t).const_mul (-γ)
      simpa only [neg_mul] using h1
    have hsub := (hlin.exp.hasDerivWithinAt.mul hE_t).sub (hInt_deriv t ht)
    have hval : Real.exp (-(γ * t)) * (-γ) * E t + Real.exp (-(γ * t)) * dEfun t - h t =
        F' t := by simp only [h, F']; ring
    rw [hval] at hsub
    exact hsub.mono interior_subset
  have hF'_nonpos : ∀ t ∈ interior (Set.Icc 0 T), F' t ≤ 0 := fun t ht_int ↦ by
    have ht : t ∈ Set.Icc 0 T := interior_subset ht_int
    have hle : dEfun t ≤ γ * E t + g t := by
      simpa only [dEfun, ht, ↓reduceDIte] using (Classical.choose_spec (hE_deriv t ht)).2
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hF_cont hF_deriv hF'_nonpos
  intro t ht
  have hFt_le : F t ≤ F 0 := hanti ⟨le_rfl, hT.le⟩ ht ht.1
  have hF0 : F 0 = E 0 := by simp [F]
  have hstep : Real.exp (-(γ * t)) * E t ≤ E 0 + ∫ s in (0 : ℝ)..t, h s := by
    rw [hF0] at hFt_le; dsimp only [F] at hFt_le; linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (γ * t)).le
  have hcancel : Real.exp (γ * t) * (Real.exp (-(γ * t)) * E t) = E t := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

/-- Nonnegative-forcing corollary of `gronwall_Icc_of_hasDerivWithinAt`: when `0 ≤ γ` and
`0 ≤ g τ` on `[0, T]`, `E t ≤ exp (γ * t) * (E 0 + ∫ τ in 0..t, g τ)`. -/
theorem gronwall_Icc_of_hasDerivWithinAt_nonneg {T γ : ℝ} (hT : 0 < T) (hγ : 0 ≤ γ)
    {E g : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (hE_deriv : ∀ t ∈ Set.Icc 0 T,
      ∃ dE : ℝ, HasDerivWithinAt E dE (Set.Icc 0 T) t ∧ dE ≤ γ * E t + g t) :
    ∀ t ∈ Set.Icc 0 T,
      E t ≤ Real.exp (γ * t) * (E 0 + ∫ τ in (0 : ℝ)..t, g τ) := fun t ht ↦ by
  have hbase := gronwall_Icc_of_hasDerivWithinAt hT hγ hE_cont hg_cont hE_deriv t ht
  have hexp_cont : Continuous fun τ : ℝ ↦ Real.exp (-(γ * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht
  have hint_le :
      (∫ τ in (0 : ℝ)..t, Real.exp (-(γ * τ)) * g τ) ≤ ∫ τ in (0 : ℝ)..t, g τ := by
    refine intervalIntegral.integral_mono_on ht.1
      ((hexp_cont.continuousOn.mul hg_cont).mono hsub).intervalIntegrable
      (hg_cont.mono hsub).intervalIntegrable fun τ hτ ↦ ?_
    have hexp_le : Real.exp (-(γ * τ)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [hτ.1]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hexp_le (hg_nonneg τ ⟨hτ.1, hτ.2.trans ht.2⟩)
  exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)

end Gronwall

/-! ### 3. Uniqueness of `H⁰` Solutions -/

section Uniqueness

private lemma liftNegOneToZero_inclusion {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (u : H^{0}(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ -1 + 1)
        (symbolMollifierLift1CLM (-1) hε
          (BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) u)) =
      symbolMollifierCLM 0 ε u := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_inclusion,
    ← BesselPotentialSpace.toDistr_inclusion (show (-1 : ℝ) ≤ -1 + 1 by linarith),
    inclusion_symbolMollifierLift1CLM, ← inclusion_symbolMollifierCLM,
    BesselPotentialSpace.toDistr_inclusion]

private lemma mollified_homog_pde_eq {n m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {a : Fin m → Symbol n ℂ ℂ 1} (ha : ∀ i, (a i).IsUniform)
    {b : Fin m → Fin m → Symbol n ℂ ℂ 0} (hb : ∀ i j, (b i j).IsUniform)
    {W : Fin m → H^{0}(CoordinateSpace n, ℂ)}
    {dtW : Fin m → H^{-1}(CoordinateSpace n, ℂ)}
    (hpde : ∀ i : Fin m,
      ((-Complex.I : ℂ) • (dtW i).toDistr) =
        (sobolevMap 0 (a i) (ha i) (W i)).toDistr +
          (∑ j : Fin m, (sobolevMap 0 (b i j) (hb i j) (W j)).toDistr) + 0)
    (i : Fin m) :
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ -1 + 1)
        (symbolMollifierLift1CLM (-1) hε (dtW i)) =
      (Complex.I : ℂ) •
          ((sobolevMap 1 (a i) (ha i)
              ((symbolMollifierLift1CLM 0 hε (W i)).copy 1 (by ring))).copy 0 (by ring)) +
        (Complex.I : ℂ) • mollifierCommCLM ε (ha i) (W i) +
        (Complex.I : ℂ) •
          ∑ j : Fin m,
            symbolMollifierCLM 0 ε ((sobolevMap 0 (b i j) (hb i j) (W j)).copy 0 (by ring)) := by
  let lift0 : H^{-1}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ -1 + 1)).comp
      (symbolMollifierLift1CLM (-1) hε)
  have hdtW_eq : dtW i =
      (Complex.I : ℂ) • ((sobolevMap 0 (a i) (ha i) (W i)).copy (-1) (by ring)) +
      (Complex.I : ℂ) •
        BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
          (∑ j : Fin m, (sobolevMap 0 (b i j) (hb i j) (W j)).copy 0 (by ring)) := by
    apply BesselPotentialSpace.ext
    have hmul := congrArg (fun d ↦ (Complex.I : ℂ) • d) (hpde i)
    have hI : (Complex.I : ℂ) * (-Complex.I) = 1 := by simp
    rw [smul_smul, hI, one_smul, add_zero, smul_add] at hmul
    rw [hmul, BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_smul,
      BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_copy _ (by ring),
      BesselPotentialSpace.toDistr_inclusion, toDistr_sum_bessel]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ (BesselPotentialSpace.toDistr_copy _ (by ring)).symm
  have hlift_a :
      lift0 ((sobolevMap 0 (a i) (ha i) (W i)).copy (-1) (by ring)) =
        ((sobolevMap 1 (a i) (ha i)
            ((symbolMollifierLift1CLM 0 hε (W i)).copy 1 (by ring))).copy 0 (by ring)) +
          mollifierCommCLM ε (ha i) (W i) := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_copy _ (by ring),
      toDistr_mollifierCommCLM hε (ha i) (W i)]
    simp only [lift0, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
    abel
  have hlift_b :
      lift0 (BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0)
        (∑ j : Fin m, (sobolevMap 0 (b i j) (hb i j) (W j)).copy 0 (by ring))) =
        ∑ j : Fin m,
          symbolMollifierCLM 0 ε ((sobolevMap 0 (b i j) (hb i j) (W j)).copy 0 (by ring)) := by
    change BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ -1 + 1)
        (symbolMollifierLift1CLM (-1) hε
          (BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) _)) = _
    rw [liftNegOneToZero_inclusion hε, map_sum]
  change lift0 (dtW i) = _
  rw [hdtW_eq, map_add, map_smul, map_smul, hlift_a, hlift_b, smul_add]

/-- **Uniqueness of `H⁰` solutions** for diagonal-real first-order pseudodifferential hyperbolic
systems on `[0, T] × ℝⁿ`. -/
theorem diagonalHyperbolic_unique {n m : ℕ} {T : ℝ}
    {a : Fin m → ℝ → Symbol n ℂ ℂ 1}
    {b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsDiagonalHyperbolicSys T a b)
    {U₀ : Fin m → H^{0}(CoordinateSpace n, ℂ)}
    {G U₁ U₂ : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ)}
    (h₁ : IsDiagonalHyperbolicSol T a b U₀ G U₁)
    (h₂ : IsDiagonalHyperbolicSol T a b U₀ G U₂) :
    ∀ i : Fin m, ∀ t ∈ Set.Icc 0 T, U₁ i t = U₂ i t := by
  classical
  rcases hSys with ⟨hT, hreal, ha_cont, hb_cont⟩
  rcases isDiagonalHyperbolicSol_sub h₁ h₂ with
    ⟨hW_cont, hW_0, dtW, _hdtW_cont, hdtW_deriv, hdtW_pde⟩
  let W : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ) := fun i t ↦ U₁ i t - U₂ i t
  have hW_zero : ∀ i : Fin m, W i 0 = 0 := fun i ↦ by
    have h0 := hW_0 i; dsimp only at h0; simpa [W] using h0
  let a' : Fin m → ℝ → Symbol n ℂ ℂ 1 := fun i t ↦ if t ∈ Set.Icc 0 T then a i t else 0
  let b' : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0 := fun i j t ↦ if t ∈ Set.Icc 0 T then b i j t else 0
  have ha'_cont : ∀ i, ContinuousOnUniform (Set.Icc 0 T) (a' i) :=
    fun i ↦ continuousOnUniform_extendZero (ha_cont i)
  have ha'U : ∀ i t, (a' i t).IsUniform := fun i ↦ isUniform_extendZero (ha_cont i)
  have hb'_cont : ∀ i j, ContinuousOnUniform (Set.Icc 0 T) (b' i j) :=
    fun i j ↦ continuousOnUniform_extendZero (hb_cont i j)
  have hb'U : ∀ i j t, (b' i j t).IsUniform := fun i j ↦ isUniform_extendZero (hb_cont i j)
  have ha'_real : ∀ i : Fin m, ∀ t ∈ Set.Icc 0 T, ∀ x ξ : CoordinateSpace n,
      (((a' i t).coefficient (x, ξ)) 1).im = 0 := fun i t ht x ξ ↦ by
    dsimp only [a']; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact hreal i t ht x ξ
  obtain ⟨C_p, hCp0, hCp⟩ := exists_real_principal_energy_bound_on_Icc ha'_real ha'_cont ha'U
  obtain ⟨Mb, hMb0, hMb'⟩ := exists_norm_sobolevMap_family_bound_on_Icc (s := 0)
    (b := fun p : Fin m × Fin m ↦ b' p.1 p.2) (fun p ↦ hb'_cont p.1 p.2) (fun p ↦ hb'U p.1 p.2)
  have hMb : ∀ i j t, t ∈ Set.Icc 0 T → ‖sobolevMap 0 (b' i j t) (hb'U i j t)‖ ≤ Mb :=
    fun i j t ht ↦ hMb' (i, j) t ht
  let γ : ℝ := 2 * C_p + 2 * (m : ℝ) * Mb + 1
  have hγ0 : 0 ≤ γ := by positivity
  have hbound_eta : ∀ η : ℝ, 0 < η → ∀ t ∈ Set.Icc 0 T,
      ∑ i : Fin m, ‖W i t‖ ^ 2 ≤ Real.exp (γ * T) * (T * η) := fun η hη ↦ by
    let s : ℝ := Real.sqrt (η / ((m : ℝ) + 1))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    let r₁ : ℝ := s / 2
    let r₂ : ℝ := s / (4 * ((m : ℝ) + 1))
    let r₃ : ℝ := s / (4 * ((m : ℝ) + 1) * (Mb + 1))
    choose δc hδc_pos hδc using fun i : Fin m ↦
      uniform_tendsto_mollifierCommCLM_zero_on_Icc (ha'_cont i) (ha'U i)
        (ContinuousOnUniform.continuousOn_sobolevMap_general 1 (ha'_cont i) (ha'U i)) (hW_cont i)
        (show 0 < r₁ by positivity)
    let bW : Fin m → Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ) :=
      fun i j t ↦ (sobolevMap 0 (b' i j t) (hb'U i j t) (W j t)).copy 0 (by ring)
    have hbW_cont : ∀ i j : Fin m, ContinuousOn (bW i j) (Set.Icc 0 T) := fun i j ↦ by
      have heq : bW i j = fun t ↦
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - 0)
            (sobolevMap 0 (b' i j t) (hb'U i j t) (W j t)) :=
        funext fun t ↦ copy_eq_inclusion_bessel (by ring) _
      rw [heq]
      exact (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤
        0 - 0)).continuous.comp_continuousOn
        ((ContinuousOnUniform.continuousOn_sobolevMap_general 0
          (hb'_cont i j) (hb'U i j)).clm_apply (hW_cont j))
    choose δb hδb_pos hδb using fun i j : Fin m ↦
      uniform_tendsto_symbolMollifierCLM_on_Icc (hbW_cont i j) (show 0 < r₂ by positivity)
    choose δw hδw_pos hδw using fun j : Fin m ↦
      uniform_tendsto_symbolMollifierCLM_on_Icc (hW_cont j) (show 0 < r₃ by positivity)
    obtain ⟨δ₁, hδ₁, hδ_c'⟩ := exists_pos_le_finite hδc_pos
    obtain ⟨δ₂, hδ₂, hδ_b'⟩ := exists_pos_le_finite (f := fun p : Fin m × Fin m ↦ δb p.1 p.2)
      fun p ↦ hδb_pos p.1 p.2
    obtain ⟨δ₃, hδ₃, hδ_w'⟩ := exists_pos_le_finite hδw_pos
    let δ : ℝ := min δ₁ (min δ₂ δ₃)
    have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    have hδ_c : ∀ i, δ ≤ δc i := fun i ↦ (min_le_left _ _).trans (hδ_c' i)
    have hδ_b : ∀ i j, δ ≤ δb i j := fun i j ↦
      ((min_le_right _ _).trans (min_le_left _ _)).trans (hδ_b' (i, j))
    have hδ_w : ∀ j, δ ≤ δw j := fun j ↦
      ((min_le_right _ _).trans (min_le_right _ _)).trans (hδ_w' j)
    have hE_eps : ∀ ε : ℝ, 0 < ε → ε < δ → ∀ t ∈ Set.Icc 0 T,
        ∑ i : Fin m, ‖symbolMollifierCLM 0 ε (W i t)‖ ^ 2 ≤ Real.exp (γ * T) * (T * η) := by
      intro ε hε hε_lt
      let wε : Fin m → ℝ → H^{0}(CoordinateSpace n, ℂ) :=
        fun i τ ↦ symbolMollifierCLM 0 ε (W i τ)
      let lift0 : H^{-1}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ -1 + 1)).comp
          (symbolMollifierLift1CLM (-1) hε)
      let Eε : ℝ → ℝ := fun τ ↦ ∑ i : Fin m, ‖wε i τ‖ ^ 2
      have hEε_cont : ContinuousOn Eε (Set.Icc 0 T) := continuousOn_sum_real Finset.univ fun i _ ↦
        (((symbolMollifierCLM 0 ε).continuous.comp_continuousOn (hW_cont i)).norm).pow 2
      have hEε_0 : Eε 0 = 0 := by simp [Eε, wε, hW_zero]
      have hEε_deriv : ∀ t ∈ Set.Icc 0 T,
          ∃ dE : ℝ, HasDerivWithinAt Eε dE (Set.Icc 0 T) t ∧ dE ≤ γ * Eε t + η := fun t ht ↦ by
        have hw_deriv : ∀ i : Fin m,
            HasDerivWithinAt (wε i) (lift0 (dtW i t)) (Set.Icc 0 T) t := fun i ↦ by
          have hfun : wε i = fun τ ↦
              lift0 (BesselPotentialSpace.inclusion (by linarith : (-1 : ℝ) ≤ 0) (W i τ)) :=
            funext fun τ ↦ (liftNegOneToZero_inclusion hε (W i τ)).symm
          rw [hfun]
          exact (lift0.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hdtW_deriv i t ht)
        refine ⟨∑ i : Fin m, 2 * (⟪(lift0 (dtW i t)).toLp, (wε i t).toLp⟫_ℂ).re,
          HasDerivWithinAt.fun_sum fun i _ ↦ hasDerivWithinAt_norm_sq_bessel (hw_deriv i), ?_⟩
        have hpde_t : ∀ i : Fin m,
            ((-Complex.I : ℂ) • (dtW i t).toDistr) =
              (sobolevMap 0 (a' i t) (ha'U i t) (W i t)).toDistr +
                (∑ j : Fin m, (sobolevMap 0 (b' i j t) (hb'U i j t) (W j t)).toDistr) + 0 := by
          intro i
          have ha_mem : ∀ k, (a k t).IsUniform := fun k ↦ (ha_cont k).isUniform ht
          have hb_mem : ∀ k l, (b k l t).IsUniform := fun k l ↦ (hb_cont k l).isUniform ht
          have hp := hdtW_pde t ht ha_mem hb_mem i
          simp only [sub_self, BesselPotentialSpace.toDistr_zero] at hp
          rw [hp, sobolevMap_congr_symbol (s := 0) (ite_eq_left_iff.mpr fun h ↦ absurd ht h)
            (ha'U i t) (ha_mem i)]
          congr 2
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [sobolevMap_congr_symbol (s := 0) (ite_eq_left_iff.mpr fun h ↦ absurd ht h)
              (hb'U i j t) (hb_mem i j)]
        let rem : Fin m → H^{0}(CoordinateSpace n, ℂ) := fun i ↦
          (Complex.I : ℂ) • mollifierCommCLM ε (ha'U i t) (W i t) +
            (Complex.I : ℂ) • ∑ j : Fin m,
              (symbolMollifierCLM 0 ε (bW i j t) -
                (sobolevMap 0 (b' i j t) (hb'U i j t) (wε j t)).copy 0 (by ring))
        have hrem_norm : ∀ i : Fin m, ‖rem i‖ ≤ s := fun i ↦ by
          have h1 : ‖(Complex.I : ℂ) • mollifierCommCLM ε (ha'U i t) (W i t)‖ ≤ r₁ := by
            rw [norm_smul, Complex.norm_I, one_mul]
            exact (hδc i ε hε (lt_of_lt_of_le hε_lt (hδ_c i)) t ht).le
          have h2 : ∀ j : Fin m,
              ‖symbolMollifierCLM 0 ε (bW i j t) -
                  (sobolevMap 0 (b' i j t) (hb'U i j t) (wε j t)).copy 0 (by ring)‖ ≤
                r₂ + Mb * r₃ := fun j ↦ by
            have hsplit :
                symbolMollifierCLM 0 ε (bW i j t) -
                    (sobolevMap 0 (b' i j t) (hb'U i j t) (wε j t)).copy 0 (by ring) =
                  (symbolMollifierCLM 0 ε (bW i j t) - bW i j t) +
                    (sobolevMap 0 (b' i j t) (hb'U i j t) (W j t - wε j t)).copy 0 (by ring) := by
              apply BesselPotentialSpace.ext
              simp only [bW, BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_sub]
              rw [BesselPotentialSpace.toDistr_copy _ (by ring),
                BesselPotentialSpace.toDistr_copy _ (by ring),
                BesselPotentialSpace.toDistr_copy _ (by ring),
                map_sub (sobolevMap 0 (b' i j t) (hb'U i j t)) (W j t) (wε j t),
                BesselPotentialSpace.toDistr_sub]
              abel
            rw [hsplit]
            have hA : ‖symbolMollifierCLM 0 ε (bW i j t) - bW i j t‖ ≤ r₂ :=
              (hδb i j ε (by rw [abs_of_pos hε]; exact lt_of_lt_of_le hε_lt (hδ_b i j)) t ht).le
            have hB : ‖(sobolevMap 0 (b' i j t) (hb'U i j t) (W j t - wε j t)).copy 0
                (by ring)‖ ≤ Mb * r₃ := by
              rw [norm_copy_bessel]
              have hop := (sobolevMap 0 (b' i j t) (hb'U i j t)).le_of_opNorm_le
                (hMb i j t ht) (W j t - wε j t)
              have hwdiff : ‖W j t - wε j t‖ ≤ r₃ := by
                rw [norm_sub_rev]
                exact (hδw j ε (by rw [abs_of_pos hε]; exact lt_of_lt_of_le hε_lt (hδ_w j)) t ht).le
              exact hop.trans (mul_le_mul_of_nonneg_left hwdiff hMb0)
            exact (norm_add_le _ _).trans (add_le_add hA hB)
          have hsum_rem :
              ‖(Complex.I : ℂ) • ∑ j : Fin m,
                  (symbolMollifierCLM 0 ε (bW i j t) -
                    (sobolevMap 0 (b' i j t) (hb'U i j t) (wε j t)).copy 0 (by ring))‖ ≤
                (m : ℝ) * (r₂ + Mb * r₃) := by
            rw [norm_smul, Complex.norm_I, one_mul]
            exact (norm_sum_le _ _).trans
              ((Finset.sum_le_sum fun j _ ↦ h2 j).trans_eq (by simp; ring))
          have hpart1 : (m : ℝ) * r₂ ≤ s / 4 := by
            calc (m : ℝ) * r₂ ≤ ((m : ℝ) + 1) * (s / (4 * ((m : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = s / 4 := by field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
          have hpart2 : (m : ℝ) * (Mb * r₃) ≤ s / 4 := by
            calc (m : ℝ) * (Mb * r₃)
                ≤ ((m : ℝ) + 1) * ((Mb + 1) * (s / (4 * ((m : ℝ) + 1) * (Mb + 1)))) := by
                  gcongr <;> linarith
              _ = s / 4 := by
                  field_simp [show (m : ℝ) + 1 ≠ 0 by positivity, show Mb + 1 ≠ 0 by positivity]
          exact (norm_add_le _ _).trans
            ((add_le_add h1 hsum_rem).trans (by dsimp only [r₁]; linarith))
        have hterm_le : ∀ i : Fin m,
            2 * (⟪(lift0 (dtW i t)).toLp, (wε i t).toLp⟫_ℂ).re ≤
              2 * C_p * ‖wε i t‖ ^ 2 +
                2 * Mb * (∑ j : Fin m, ‖wε j t‖ * ‖wε i t‖) + (‖wε i t‖ ^ 2 + s ^ 2) := fun i ↦ by
          let v : H^{1}(CoordinateSpace n, ℂ) := (symbolMollifierLift1CLM 0 hε (W i t)).copy 1
            (by ring)
          have hv_inc :
              BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v = wε i t := by
            apply BesselPotentialSpace.ext
            rw [BesselPotentialSpace.toDistr_inclusion,
              BesselPotentialSpace.toDistr_copy _ (by ring),
              ← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 1 by linarith),
              inclusion_symbolMollifierLift1CLM]
          have hdecomp' : lift0 (dtW i t) =
              (Complex.I : ℂ) • ((sobolevMap 1 (a' i t) (ha'U i t) v).copy 0 (by ring)) +
              (Complex.I : ℂ) •
                (∑ j : Fin m, (sobolevMap 0 (b' i j t) (hb'U i j t) (wε j t)).copy 0 (by ring)) +
              rem i := by
            change BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ -1 + 1)
              (symbolMollifierLift1CLM (-1) hε (dtW i t)) = _
            rw [mollified_homog_pde_eq hε (fun k ↦ ha'U k t) (fun k l ↦ hb'U k l t) hpde_t i]
            dsimp only [rem, v, bW]
            rw [Finset.sum_sub_distrib, smul_sub]
            abel
          have hlp_eq : (lift0 (dtW i t)).toLp =
              (Complex.I • sobolevMap 1 (a' i t) (ha'U i t) v).toLp +
              (∑ j : Fin m,
                ((Complex.I : ℂ) •
                  (sobolevMap 0 (b' i j t) (hb'U i j t) (wε j t)).copy 0 (by ring)).toLp) +
              (rem i).toLp := by
            rw [hdecomp', ← BesselPotentialSpace.toLpₗᵢ_apply, map_add, map_add, map_smul,
              map_smul, map_sum, BesselPotentialSpace.toLpₗᵢ_apply,
              BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLp_copy _ (by ring),
              ← BesselPotentialSpace.toLpₗᵢ_apply, ← map_smul,
              BesselPotentialSpace.toLpₗᵢ_apply, Finset.smul_sum]
            congr 1; congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [BesselPotentialSpace.toLpₗᵢ_apply, ← BesselPotentialSpace.toLpₗᵢ_apply,
                ← map_smul, BesselPotentialSpace.toLpₗᵢ_apply]
          rw [hlp_eq, inner_add_left, inner_add_left, Complex.add_re, Complex.add_re]
          have hprin : (⟪(Complex.I • sobolevMap 1 (a' i t) (ha'U i t) v).toLp,
              (wε i t).toLp⟫_ℂ).re ≤ C_p * ‖wε i t‖ ^ 2 := by
            rw [← hv_inc]; exact hCp i t ht v
          have hlow : (⟪∑ j : Fin m,
                ((Complex.I : ℂ) •
                  (sobolevMap 0 (b' i j t) (hb'U i j t) (wε j t)).copy 0 (by ring)).toLp,
                (wε i t).toLp⟫_ℂ).re ≤ Mb * ∑ j : Fin m, ‖wε j t‖ * ‖wε i t‖ := by
            rw [sum_inner, Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 := (Complex.re_le_norm _).trans (norm_inner_le_norm
              ((Complex.I : ℂ) •
                (sobolevMap 0 (b' i j t) (hb'U i j t) (wε j t)).copy 0 (by ring)).toLp
              (wε i t).toLp)
            rw [BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq,
              norm_smul, Complex.norm_I, one_mul, norm_copy_bessel] at h1
            have h2 := (sobolevMap 0 (b' i j t) (hb'U i j t)).le_of_opNorm_le (hMb i j t ht)
              (wε j t)
            exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (by ring))
          have hrem_in : 2 * (⟪(rem i).toLp, (wε i t).toLp⟫_ℂ).re ≤ ‖wε i t‖ ^ 2 + s ^ 2 := by
            have h1 := (Complex.re_le_norm _).trans (norm_inner_le_norm (rem i).toLp (wε i t).toLp)
            rw [BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq] at h1
            have h2 := mul_le_mul_of_nonneg_right (hrem_norm i) (norm_nonneg (wε i t))
            nlinarith [sq_nonneg (‖wε i t‖ - s)]
          linarith
        have hcross : ∑ i : Fin m, ∑ j : Fin m, ‖wε j t‖ * ‖wε i t‖ ≤ (m : ℝ) * Eε t := by
          have hprod : (∑ i : Fin m, ∑ j : Fin m, ‖wε j t‖ * ‖wε i t‖) =
              (∑ i : Fin m, ‖wε i t‖) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [hprod]; exact sq_sum_fin_le fun i ↦ ‖wε i t‖
        have hms : (m : ℝ) * s ^ 2 ≤ η := by
          rw [Real.sq_sqrt (by positivity)]
          calc (m : ℝ) * (η / ((m : ℝ) + 1))
              ≤ ((m : ℝ) + 1) * (η / ((m : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = η := by field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
        calc ∑ i : Fin m, 2 * (⟪(lift0 (dtW i t)).toLp, (wε i t).toLp⟫_ℂ).re
            ≤ ∑ i : Fin m, (2 * C_p * ‖wε i t‖ ^ 2 +
                2 * Mb * (∑ j : Fin m, ‖wε j t‖ * ‖wε i t‖) + (‖wε i t‖ ^ 2 + s ^ 2)) :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = 2 * C_p * Eε t + 2 * Mb * (∑ i : Fin m, ∑ j : Fin m, ‖wε j t‖ * ‖wε i t‖) +
                Eε t + (m : ℝ) * s ^ 2 := by
              simp only [Eε, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ 2 * C_p * Eε t + 2 * Mb * ((m : ℝ) * Eε t) + Eε t + η := by
              nlinarith [mul_le_mul_of_nonneg_left hcross (show 0 ≤ 2 * Mb by positivity), hms]
          _ = γ * Eε t + η := by dsimp only [γ]; ring
      intro t ht
      have hgron := gronwall_Icc_of_hasDerivWithinAt_nonneg hT hγ0 hEε_cont continuousOn_const
        (fun _ _ ↦ hη.le) hEε_deriv t ht
      rw [hEε_0, zero_add, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hgron
      exact hgron.trans (mul_le_mul
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hγ0))
        (mul_le_mul_of_nonneg_right ht.2 hη.le) (mul_nonneg ht.1 hη.le) (Real.exp_pos _).le)
    intro t ht
    have htend : Tendsto (fun ε : ℝ ↦ ∑ i : Fin m, ‖symbolMollifierCLM 0 ε (W i t)‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin m, ‖W i t‖ ^ 2)) :=
      tendsto_sum_real Finset.univ fun i _ ↦
        (((tendsto_symbolMollifierCLM_zero 0 (W i t)).mono_left nhdsWithin_le_nhds).norm).pow 2
    exact le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε; exact hE_eps ε hε.1 hε.2 t ht)
  intro i t ht
  have hsum_nonpos : ∑ j : Fin m, ‖W j t‖ ^ 2 ≤ 0 := by
    by_contra hpos; push Not at hpos
    set S : ℝ := ∑ j : Fin m, ‖W j t‖ ^ 2
    have hCpos : 0 < Real.exp (γ * T) * T := mul_pos (Real.exp_pos _) hT
    have hle := hbound_eta (S / (2 * (Real.exp (γ * T) * T))) (div_pos hpos (by positivity)) t ht
    have hrhs : Real.exp (γ * T) * (T * (S / (2 * (Real.exp (γ * T) * T)))) = S / 2 := by
      field_simp [hCpos.ne']
    linarith
  have hi_le : ‖W i t‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j : Fin m ↦ ‖W j t‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum_nonpos
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (W i t)]))

end Uniqueness

/-! ### 4. Double-Mollified Friedrichs Operators, Uniform `H⁰` Energy, and `H⁰` / `H²` ODEs -/

section DoubleMollifiedODE

/-- Double-mollified diagonal first-order pseudodifferential operator on `Fin m → H^s(ℝⁿ, ℂ)`:
component `i` acts by `i J_ε Op(a_i) J_ε u_i`. -/
noncomputable def doubleMollDiagCLM {n m : ℕ} (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (a : Fin m → Symbol n ℂ ℂ 1) (ha : ∀ i, (a i).IsUniform) :
    (Fin m → H^{s}(CoordinateSpace n, ℂ)) →L[ℂ] (Fin m → H^{s}(CoordinateSpace n, ℂ)) :=
  ContinuousLinearMap.pi fun i ↦
    (Complex.I : ℂ) •
      ((TauCeti.mollifierCLM s ε).comp
        ((BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1 - 1)).comp
          ((sobolevMap (s + 1) (a i) (ha i)).comp
            ((TauCeti.mollifierLift1CLM s hε).comp
              (ContinuousLinearMap.proj (R := ℂ)
                (φ := fun _ : Fin m ↦ H^{s}(CoordinateSpace n, ℂ)) i)))))

/-- Componentwise evaluation of `PaperLib.PseudodifferentialHyperbolic.doubleMollDiagCLM`. -/
@[simp]
theorem doubleMollDiagCLM_apply {n m : ℕ} (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (a : Fin m → Symbol n ℂ ℂ 1) (ha : ∀ i, (a i).IsUniform)
    (u : Fin m → H^{s}(CoordinateSpace n, ℂ)) (i : Fin m) :
    doubleMollDiagCLM s hε a ha u i =
      (Complex.I : ℂ) • TauCeti.mollifierCLM s ε
        ((sobolevMap (s + 1) (a i) (ha i) (TauCeti.mollifierLift1CLM s hε (u i))).copy s
          (by ring)) := by
  simp only [doubleMollDiagCLM, ContinuousLinearMap.pi_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  congr 2
  exact (copy_eq_inclusion_bessel (by ring) _).symm

/-- Operator-norm continuity of `t ↦ doubleMollDiagCLM s hε (a t)` on `S` when each
`a i ∈ C(S, S¹_{\mathrm{unif}})`. -/
theorem continuousOn_doubleMollDiagCLM {n m : ℕ} (s : ℝ) {ε : ℝ} (hε : 0 < ε) {S : Set ℝ}
    {a : Fin m → ℝ → Symbol n ℂ ℂ 1} (ha : ∀ i, ContinuousOnUniform S (a i))
    (haU : ∀ i t, (a i t).IsUniform) :
    ContinuousOn
      (fun t ↦ doubleMollDiagCLM s hε (fun i ↦ a i t) (fun i ↦ haU i t)) S := fun t₀ ht₀ ↦ by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let C_op : ℝ := ‖TauCeti.mollifierLift1CLM (d := n) s hε‖
  have hsum_tend : Tendsto (fun t ↦ C_op * ∑ i : Fin m,
        ‖sobolevMap (s + 1) (a i t) (haU i t) - sobolevMap (s + 1) (a i t₀) (haU i t₀)‖)
      (𝓝[S] t₀) (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ ∑ i : Fin m,
          ‖sobolevMap (s + 1) (a i t) (haU i t) - sobolevMap (s + 1) (a i t₀) (haU i t₀)‖)
        (𝓝[S] t₀) (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_sum_real Finset.univ fun i _ ↦
        tendsto_iff_norm_sub_tendsto_zero.mp
          (ContinuousOnUniform.continuousOn_sobolevMap_general (s + 1) (ha i) (haU i) t₀ ht₀)
    simpa only [mul_zero] using h0.const_mul C_op
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun t ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_)
    hsum_tend
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [sub_apply, Pi.sub_apply, doubleMollDiagCLM_apply, doubleMollDiagCLM_apply,
    ← smul_sub, ← map_sub, copy_sub_bessel, ← sub_apply, norm_smul, Complex.norm_I, one_mul]
  let D : Fin m → H^{s + 1}(CoordinateSpace n, ℂ) →L[ℂ] H^{s + 1 - 1}(CoordinateSpace n, ℂ) :=
    fun j ↦ sobolevMap (s + 1) (a j t) (haU j t) - sobolevMap (s + 1) (a j t₀) (haU j t₀)
  have h1 : ‖TauCeti.mollifierCLM s ε ((D i (TauCeti.mollifierLift1CLM s hε (u i))).copy s
      (by ring))‖ ≤ C_op * ‖D i‖ * ‖u‖ := by
    have hm := norm_mollifier_apply_le s ε ((D i (TauCeti.mollifierLift1CLM s hε (u i))).copy s
      (by ring))
    rw [norm_copy_bessel] at hm
    have hop := (D i).le_opNorm (TauCeti.mollifierLift1CLM s hε (u i))
    have hl := ((TauCeti.mollifierLift1CLM (d := n) s hε).le_opNorm (u i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _))
    exact (hm.trans (hop.trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _)))).trans_eq (by ring)
  have hle_sum : ‖D i‖ ≤ ∑ j : Fin m, ‖D j‖ :=
    Finset.single_le_sum (f := fun j ↦ ‖D j‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
  exact h1.trans (by gcongr)

/-- Lower-order coupling operator on `Fin m → H^s(ℝⁿ, ℂ)`:
component `i` acts by `i ∑_j Op(b_{ij}) u_j`. -/
noncomputable def regLowerCLM {n m : ℕ} (s : ℝ)
    (b : Fin m → Fin m → Symbol n ℂ ℂ 0) (hb : ∀ i j, (b i j).IsUniform) :
    (Fin m → H^{s}(CoordinateSpace n, ℂ)) →L[ℂ] (Fin m → H^{s}(CoordinateSpace n, ℂ)) :=
  ContinuousLinearMap.pi fun i ↦
    (Complex.I : ℂ) •
      ∑ j : Fin m,
        (BesselPotentialSpace.inclusion (by linarith : s ≤ s - 0)).comp
          ((sobolevMap s (b i j) (hb i j)).comp
            (ContinuousLinearMap.proj (R := ℂ)
              (φ := fun _ : Fin m ↦ H^{s}(CoordinateSpace n, ℂ)) j))

/-- Componentwise evaluation of `PaperLib.PseudodifferentialHyperbolic.regLowerCLM`. -/
@[simp]
theorem regLowerCLM_apply {n m : ℕ} (s : ℝ)
    (b : Fin m → Fin m → Symbol n ℂ ℂ 0) (hb : ∀ i j, (b i j).IsUniform)
    (u : Fin m → H^{s}(CoordinateSpace n, ℂ)) (i : Fin m) :
    regLowerCLM s b hb u i =
      (Complex.I : ℂ) • ∑ j : Fin m, (sobolevMap s (b i j) (hb i j) (u j)).copy s (by ring) := by
  simp only [regLowerCLM, ContinuousLinearMap.pi_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (copy_eq_inclusion_bessel (by ring) _).symm

/-- Operator-norm continuity of `t ↦ regLowerCLM s (b t)` on `S` when each
`b i j ∈ C(S, S⁰_{\mathrm{unif}})`. -/
theorem continuousOn_regLowerCLM {n m : ℕ} (s : ℝ) {S : Set ℝ}
    {b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0} (hb : ∀ i j, ContinuousOnUniform S (b i j))
    (hbU : ∀ i j t, (b i j t).IsUniform) :
    ContinuousOn
      (fun t ↦ regLowerCLM s (fun i j ↦ b i j t) (fun i j ↦ hbU i j t)) S := fun t₀ ht₀ ↦ by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsum_tend : Tendsto (fun t ↦ ∑ i : Fin m, ∑ j : Fin m,
        ‖sobolevMap s (b i j t) (hbU i j t) - sobolevMap s (b i j t₀) (hbU i j t₀)‖)
      (𝓝[S] t₀) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_sum_real Finset.univ fun i _ ↦
      tendsto_sum_real Finset.univ fun j _ ↦
        tendsto_iff_norm_sub_tendsto_zero.mp
          (ContinuousOnUniform.continuousOn_sobolevMap_general s (hb i j) (hbU i j) t₀ ht₀)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun t ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_)
    hsum_tend
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [sub_apply, Pi.sub_apply, regLowerCLM_apply, regLowerCLM_apply,
    ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Complex.norm_I, one_mul]
  let D : Fin m → Fin m → H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{s - 0}(CoordinateSpace n, ℂ) :=
    fun k j ↦ sobolevMap s (b k j t) (hbU k j t) - sobolevMap s (b k j t₀) (hbU k j t₀)
  have h1 : ‖∑ j : Fin m, ((sobolevMap s (b i j t) (hbU i j t) (u j)).copy s (by ring) -
        (sobolevMap s (b i j t₀) (hbU i j t₀) (u j)).copy s (by ring))‖ ≤
      (∑ j : Fin m, ‖D i j‖) * ‖u‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [copy_sub_bessel, ← sub_apply, norm_copy_bessel]
    exact ((D i j).le_opNorm (u j)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (norm_nonneg _))
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun k ↦ ∑ j : Fin m, ‖D k j‖)
      (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg u))

/-- **Generic `ε`-uniform `H⁰` energy estimate** for double-mollified diagonal hyperbolic ODEs
`∂_t U = doubleMollDiagCLM 0 hε (a t) (U t) + B t (U t) + F t`, where `B` satisfies a uniform
`L²`-to-`L²` bound `∑ i ‖B t u i‖² ≤ M_B² ∑ i ‖u i‖²` on `[0, T]`. -/
theorem exists_uniform_H0_energy_const {n m : ℕ} {T : ℝ} (hT : 0 < T)
    (a : Fin m → ℝ → Symbol n ℂ ℂ 1)
    (hreal : ∀ i : Fin m, ∀ t ∈ Set.Icc 0 T, ∀ x ξ : CoordinateSpace n,
      (((a i t).coefficient (x, ξ)) 1).im = 0)
    (ha : ∀ i : Fin m, ContinuousOnUniform (Set.Icc 0 T) (a i))
    (haU : ∀ i t, (a i t).IsUniform)
    {M_B : ℝ} (hMB : 0 ≤ M_B) :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ {ε : ℝ} (hε : 0 < ε)
        (B : ℝ → (Fin m → H^{0}(CoordinateSpace n, ℂ)) →L[ℂ]
          (Fin m → H^{0}(CoordinateSpace n, ℂ))),
        (∀ t ∈ Set.Icc 0 T, ∀ u : Fin m → H^{0}(CoordinateSpace n, ℂ),
          ∑ i : Fin m, ‖B t u i‖ ^ 2 ≤ M_B ^ 2 * ∑ i : Fin m, ‖u i‖ ^ 2) →
        ∀ {U F : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ)},
          ContinuousOn U (Set.Icc 0 T) → ContinuousOn F (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T,
            HasDerivWithinAt U
              (doubleMollDiagCLM 0 hε (fun i ↦ a i t) (fun i ↦ haU i t) (U t) +
                B t (U t) + F t) (Set.Icc 0 T) t) →
          ∀ t ∈ Set.Icc 0 T,
            ∑ i : Fin m, ‖U t i‖ ^ 2 ≤
              C_E * (∑ i : Fin m, ‖U 0 i‖ ^ 2 +
                ∫ τ in (0 : ℝ)..t, ∑ i : Fin m, ‖F τ i‖ ^ 2) := by
  obtain ⟨C_p, hCp0, hCp⟩ := exists_real_principal_energy_bound_on_Icc hreal ha haU
  let γ : ℝ := 2 * C_p + 2 * M_B + 1
  have hγ0 : 0 ≤ γ := by positivity
  refine ⟨Real.exp (γ * T), Real.exp_pos _, fun {ε} hε B hB {U F} hU_cont hF_cont hU_deriv ↦ ?_⟩
  let E : ℝ → ℝ := fun τ ↦ ∑ i : Fin m, ‖U τ i‖ ^ 2
  let g : ℝ → ℝ := fun τ ↦ ∑ i : Fin m, ‖F τ i‖ ^ 2
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := continuousOn_sum_real Finset.univ fun i _ ↦
    (((continuous_apply i).comp_continuousOn hU_cont).norm).pow 2
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := continuousOn_sum_real Finset.univ fun i _ ↦
    (((continuous_apply i).comp_continuousOn hF_cont).norm).pow 2
  have hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_deriv : ∀ t ∈ Set.Icc 0 T,
      ∃ dE : ℝ, HasDerivWithinAt E dE (Set.Icc 0 T) t ∧ dE ≤ γ * E t + g t := fun t ht ↦ by
    let dU : Fin m → H^{0}(CoordinateSpace n, ℂ) :=
      doubleMollDiagCLM 0 hε (fun i ↦ a i t) (fun i ↦ haU i t) (U t) + B t (U t) + F t
    have hUi_deriv : ∀ i : Fin m, HasDerivWithinAt (fun τ ↦ U τ i) (dU i) (Set.Icc 0 T) t :=
      fun i ↦ (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m ↦ H^{0}(CoordinateSpace n, ℂ)) i).hasFDerivAt.comp_hasDerivWithinAt t
        (hU_deriv t ht)
    refine ⟨∑ i : Fin m, 2 * (⟪(dU i).toLp, (U t i).toLp⟫_ℂ).re,
      HasDerivWithinAt.fun_sum fun i _ ↦ hasDerivWithinAt_norm_sq_bessel (hUi_deriv i), ?_⟩
    have hprin : ∀ i : Fin m,
        2 * (⟪(doubleMollDiagCLM 0 hε (fun k ↦ a k t) (fun k ↦ haU k t) (U t) i).toLp,
            (U t i).toLp⟫_ℂ).re ≤ 2 * C_p * ‖U t i‖ ^ 2 := fun i ↦ by
      let v : H^{1}(CoordinateSpace n, ℂ) := (TauCeti.mollifierLift1CLM 0 hε (U t i)).copy 1
        (by ring)
      have hv_inc : BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v =
          TauCeti.mollifierCLM 0 ε (U t i) := by
        apply BesselPotentialSpace.ext
        rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_copy _ (by ring),
          ← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 1 by linarith),
          TauCeti.inclusion_mollifierLift1CLM]
      have hsobolev_eq :
          (sobolevMap (0 + 1) (a i t) (haU i t) (TauCeti.mollifierLift1CLM 0 hε (U t i))).copy 0
              (by ring) = (sobolevMap 1 (a i t) (haU i t) v).copy 0 (by ring) := by
        apply BesselPotentialSpace.ext
        rw [BesselPotentialSpace.toDistr_copy _ (by ring),
          BesselPotentialSpace.toDistr_copy _ (by ring),
          toDistr_sobolevMap_copy (by ring : (0 : ℝ) + 1 = 1) (a i t) (haU i t)]
      have hlp_eq :
          (doubleMollDiagCLM 0 hε (fun k ↦ a k t) (fun k ↦ haU k t) (U t) i).toLp =
            TauCeti.mollifierL2 ε ((Complex.I • sobolevMap 1 (a i t) (haU i t) v).toLp) := by
        rw [doubleMollDiagCLM_apply, hsobolev_eq, ← map_smul, TauCeti.toLp_mollifierCLM]
        congr 1
        rw [← BesselPotentialSpace.toLpₗᵢ_apply, map_smul, BesselPotentialSpace.toLpₗᵢ_apply,
          BesselPotentialSpace.toLp_copy _ (by ring), ← BesselPotentialSpace.toLpₗᵢ_apply,
          ← map_smul, BesselPotentialSpace.toLpₗᵢ_apply]
      rw [hlp_eq, TauCeti.adjoint_mollifierL2, ← TauCeti.toLp_mollifierCLM]
      have hbd := hCp i t ht v
      have hmoll := norm_mollifier_apply_le 0 ε (U t i)
      rw [hv_inc] at hbd
      have hsq : ‖TauCeti.mollifierCLM 0 ε (U t i)‖ ^ 2 ≤ ‖U t i‖ ^ 2 := by
        nlinarith [norm_nonneg (U t i), norm_nonneg (TauCeti.mollifierCLM 0 ε (U t i))]
      linarith [hbd.trans (mul_le_mul_of_nonneg_left hsq hCp0)]
    have hB_est : ∑ i : Fin m, 2 * (⟪(B t (U t) i).toLp, (U t i).toLp⟫_ℂ).re ≤ 2 * M_B * E t := by
      by_cases hMB0 : M_B = 0
      · have hB0 : ∀ i : Fin m, B t (U t) i = 0 := fun i ↦ by
          have hsum0 := hB t ht (U t)
          rw [hMB0, zero_pow two_ne_zero, zero_mul] at hsum0
          have hi0 : ‖B t (U t) i‖ ^ 2 ≤ 0 :=
            (Finset.single_le_sum (f := fun j : Fin m ↦ ‖B t (U t) j‖ ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum0
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (B t (U t) i)])
        simp [hB0, hMB0]
      · have hMB_pos : 0 < M_B := lt_of_le_of_ne hMB (Ne.symm hMB0)
        calc ∑ i : Fin m, 2 * (⟪(B t (U t) i).toLp, (U t i).toLp⟫_ℂ).re
            ≤ ∑ i : Fin m, (M_B⁻¹ * ‖B t (U t) i‖ ^ 2 + M_B * ‖U t i‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 := (Complex.re_le_norm _).trans
                (norm_inner_le_norm (B t (U t) i).toLp (U t i).toLp)
              rw [BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq] at h1
              have hmul := mul_nonneg (inv_nonneg.mpr hMB_pos.le)
                (sq_nonneg (‖B t (U t) i‖ - M_B * ‖U t i‖))
              have hid : M_B⁻¹ * (‖B t (U t) i‖ - M_B * ‖U t i‖) ^ 2 =
                  M_B⁻¹ * ‖B t (U t) i‖ ^ 2 + M_B * ‖U t i‖ ^ 2 -
                    2 * (‖B t (U t) i‖ * ‖U t i‖) := by field_simp [hMB_pos.ne']; ring
              linarith
          _ = M_B⁻¹ * (∑ i : Fin m, ‖B t (U t) i‖ ^ 2) + M_B * E t := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ M_B⁻¹ * (M_B ^ 2 * E t) + M_B * E t := by gcongr; exact hB t ht (U t)
          _ = 2 * M_B * E t := by field_simp [hMB_pos.ne']; ring
    have hF_est : ∑ i : Fin m, 2 * (⟪(F t i).toLp, (U t i).toLp⟫_ℂ).re ≤ E t + g t := by
      calc ∑ i : Fin m, 2 * (⟪(F t i).toLp, (U t i).toLp⟫_ℂ).re
          ≤ ∑ i : Fin m, (‖U t i‖ ^ 2 + ‖F t i‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
            have h1 := (Complex.re_le_norm _).trans (norm_inner_le_norm (F t i).toLp (U t i).toLp)
            rw [BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq] at h1
            nlinarith [sq_nonneg (‖U t i‖ - ‖F t i‖)]
        _ = E t + g t := Finset.sum_add_distrib
    have hsplit_sum :
        (∑ i : Fin m, 2 * (⟪(dU i).toLp, (U t i).toLp⟫_ℂ).re) =
          (∑ i : Fin m,
            2 * (⟪(doubleMollDiagCLM 0 hε (fun k ↦ a k t) (fun k ↦ haU k t) (U t) i).toLp,
              (U t i).toLp⟫_ℂ).re) +
          (∑ i : Fin m, 2 * (⟪(B t (U t) i).toLp, (U t i).toLp⟫_ℂ).re) +
          (∑ i : Fin m, 2 * (⟪(F t i).toLp, (U t i).toLp⟫_ℂ).re) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdi : (dU i).toLp =
          (doubleMollDiagCLM 0 hε (fun k ↦ a k t) (fun k ↦ haU k t) (U t) i).toLp +
            (B t (U t) i).toLp + (F t i).toLp := by
        change (doubleMollDiagCLM 0 hε (fun k ↦ a k t) (fun k ↦ haU k t) (U t) i +
          B t (U t) i + F t i).toLp = _
        rw [← BesselPotentialSpace.toLpₗᵢ_apply, map_add, map_add]
        simp only [BesselPotentialSpace.toLpₗᵢ_apply]
      rw [hdi, inner_add_left, inner_add_left, Complex.add_re, Complex.add_re]; ring
    have hprin_sum :
        (∑ i : Fin m,
          2 * (⟪(doubleMollDiagCLM 0 hε (fun k ↦ a k t) (fun k ↦ haU k t) (U t) i).toLp,
            (U t i).toLp⟫_ℂ).re) ≤ 2 * C_p * E t := by
      calc _ ≤ ∑ i : Fin m, 2 * C_p * ‖U t i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hprin i
        _ = 2 * C_p * E t := by rw [← Finset.mul_sum]
    rw [hsplit_sum]; dsimp only [γ]; linarith
  intro t ht
  have hgron := gronwall_Icc_of_hasDerivWithinAt_nonneg hT hγ0 hE_cont hg_cont hg_nn hE_deriv t ht
  have hrhs_nn : 0 ≤ E 0 + ∫ τ in (0 : ℝ)..t, g τ :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ hg_nn τ ⟨hτ.1, hτ.2.trans ht.2⟩)
  exact hgron.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hγ0)) hrhs_nn)

/-- Global existence of a `C¹` solution on `[0, T]` to the double-mollified `H⁰` ODE
`∂_t U = doubleMollDiagCLM 0 hε (a t) (U t) + regLowerCLM 0 (b t) (U t) + i G(t)`. -/
theorem exists_doubleMoll_H0_ode_sol {n m : ℕ} {T : ℝ}
    {a : Fin m → ℝ → Symbol n ℂ ℂ 1}
    {b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsDiagonalHyperbolicSys T a b)
    (haU : ∀ i t, (a i t).IsUniform)
    (hbU : ∀ i j t, (b i j t).IsUniform)
    {ε : ℝ} (hε : 0 < ε)
    (U₀ : Fin m → H^{0}(CoordinateSpace n, ℂ))
    {G : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ)}
    (hG : ContinuousOn G (Set.Icc 0 T)) :
    ∃ U : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ),
      ContinuousOn U (Set.Icc 0 T) ∧ U 0 = U₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt U
            (doubleMollDiagCLM 0 hε (fun i ↦ a i t) (fun i ↦ haU i t) (U t) +
              regLowerCLM 0 (fun i j ↦ b i j t) (fun i j ↦ hbU i j t) (U t) +
              (Complex.I : ℂ) • G t)
            (Set.Icc 0 T) t :=
  TauCeti.exists_linear_ode_solution_Icc hSys.1
    (fun t ↦ doubleMollDiagCLM 0 hε (fun i ↦ a i t) (fun i ↦ haU i t) +
      regLowerCLM 0 (fun i j ↦ b i j t) (fun i j ↦ hbU i j t))
    (fun t ↦ (Complex.I : ℂ) • G t)
    ((continuousOn_doubleMollDiagCLM 0 hε hSys.2.2.1 haU).add
      (continuousOn_regLowerCLM 0 hSys.2.2.2 hbU))
    ((continuous_const_smul (Complex.I : ℂ)).comp_continuousOn hG) U₀

private lemma besselShift20_doubleMollDiag_eq {n m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (a : Fin m → Symbol n ℂ ℂ 1) (ha : ∀ i, (a i).IsUniform)
    (u : Fin m → H^{2}(CoordinateSpace n, ℂ)) (i : Fin m) :
    (TauCeti.besselShiftCLM 2 2 (doubleMollDiagCLM 2 hε a ha u i)).copy 0 (by ring) =
      doubleMollDiagCLM 0 hε a ha
          (fun j ↦ (TauCeti.besselShiftCLM 2 2 (u j)).copy 0 (by ring)) i +
        (Complex.I : ℂ) • TauCeti.mollifierCLM 0 ε
          ((sobolevMap 0 (besselConjRemainder 2 (a i) (ha i))
            (isUniform_besselConjRemainder 2 (ha i))
            (TauCeti.mollifierCLM 0 ε
              ((TauCeti.besselShiftCLM 2 2 (u i)).copy 0 (by ring)))).copy 0 (by ring)) := by
  let w : H^{0}(CoordinateSpace n, ℂ) := (TauCeti.besselShiftCLM 2 2 (u i)).copy 0 (by ring)
  let v₁ : H^{3 - 2}(CoordinateSpace n, ℂ) :=
    (TauCeti.mollifierLift1CLM 0 hε w).copy (3 - 2) (by ring)
  have hv₁_lift :
      (TauCeti.besselShiftCLM (3 - 2) (-2) v₁).copy 3 (by ring) =
        (TauCeti.mollifierLift1CLM 2 hε (u i)).copy 3 (by ring) := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_copy _ (by ring),
      BesselPotentialSpace.toDistr_copy _ (by ring), TauCeti.toDistr_besselShiftCLM]
    have hv₁_distr : v₁.toDistr =
        (TauCeti.besselShiftCLM (2 + 1) 2 (TauCeti.mollifierLift1CLM 2 hε (u i))).toDistr := by
      have hcomm := congrArg BesselPotentialSpace.toDistr
        (besselShiftCLM_mollifierLift1CLM 2 2 hε (u i))
      rw [BesselPotentialSpace.toDistr_copy _ (by ring)] at hcomm
      rw [hcomm]
      dsimp only [v₁]
      rw [BesselPotentialSpace.toDistr_copy _ (by ring),
        ← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 1 by linarith),
        TauCeti.inclusion_mollifierLift1CLM,
        ← BesselPotentialSpace.toDistr_inclusion (show (2 - 2 : ℝ) ≤ 2 - 2 + 1 by linarith),
        TauCeti.inclusion_mollifierLift1CLM,
        show w = BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2 - 2)
          (TauCeti.besselShiftCLM 2 2 (u i)) from copy_eq_inclusion_bessel (by ring) _,
        ← TauCeti.inclusion_mollifierCLM, BesselPotentialSpace.toDistr_inclusion]
    rw [hv₁_distr, TauCeti.toDistr_besselShiftCLM]
    have hcancel := congrArg BesselPotentialSpace.toDistr
      (TauCeti.besselShiftCLM_neg_cancel (2 + 1) 2 (TauCeti.mollifierLift1CLM 2 hε (u i)))
    rw [BesselPotentialSpace.toDistr_copy _ (by ring), TauCeti.toDistr_besselShiftCLM,
      TauCeti.toDistr_besselShiftCLM] at hcancel
    exact hcancel
  have hconj := toDistr_besselShiftCLM_sobolevMap_same_order 3 2 (a i) (ha i) v₁
  rw [hv₁_lift] at hconj
  have hrem_0 :
      (sobolevMap (3 - 2) (besselConjRemainder 2 (a i) (ha i))
          (isUniform_besselConjRemainder 2 (ha i)) v₁).toDistr =
        (sobolevMap 0 (besselConjRemainder 2 (a i) (ha i))
          (isUniform_besselConjRemainder 2 (ha i)) (TauCeti.mollifierCLM 0 ε w)).toDistr := by
    have hv₁_inc0 : TauCeti.mollifierCLM 0 ε w =
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 3 - 2) v₁ := by
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_inclusion]; dsimp only [v₁]
      rw [BesselPotentialSpace.toDistr_copy _ (by ring),
        ← BesselPotentialSpace.toDistr_inclusion (show (0 : ℝ) ≤ 0 + 1 by linarith),
        TauCeti.inclusion_mollifierLift1CLM]
    rw [hv₁_inc0, ← ContinuousLinearMap.comp_apply,
      ← inclusion_comp_sobolevMap (by linarith : (0 : ℝ) ≤ 3 - 2)
        (besselConjRemainder 2 (a i) (ha i)) (isUniform_besselConjRemainder 2 (ha i)),
      ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
  have hinner_eq :
      (TauCeti.besselShiftCLM 2 2
          ((sobolevMap (2 + 1) (a i) (ha i) (TauCeti.mollifierLift1CLM 2 hε (u i))).copy 2
            (by ring))).copy 0 (by ring) =
        (sobolevMap (0 + 1) (a i) (ha i) (TauCeti.mollifierLift1CLM 0 hε w)).copy 0 (by ring) +
        (sobolevMap 0 (besselConjRemainder 2 (a i) (ha i))
          (isUniform_besselConjRemainder 2 (ha i)) (TauCeti.mollifierCLM 0 ε w)).copy 0
          (by ring) := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_copy _ (by ring), TauCeti.toDistr_besselShiftCLM,
      BesselPotentialSpace.toDistr_copy _ (by ring),
      ← toDistr_sobolevMap_copy (by ring : (2 : ℝ) + 1 = 3) (a i) (ha i),
      ← TauCeti.toDistr_besselShiftCLM (3 - 1) 2, hconj,
      toDistr_sobolevMap_copy (by ring : (0 : ℝ) + 1 = 3 - 2) (a i) (ha i), hrem_0,
      BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_copy _ (by ring),
      BesselPotentialSpace.toDistr_copy _ (by ring)]
  rw [doubleMollDiagCLM_apply, doubleMollDiagCLM_apply, map_smul, besselShiftCLM_mollifierCLM,
    copy_smul_bessel, mollifierCLM_copy, hinner_eq, map_add, smul_add]

private lemma besselShift20_regLower_eq {n m : ℕ}
    (b : Fin m → Fin m → Symbol n ℂ ℂ 0) (hb : ∀ i j, (b i j).IsUniform)
    (u : Fin m → H^{2}(CoordinateSpace n, ℂ)) (i : Fin m) :
    (TauCeti.besselShiftCLM 2 2 (regLowerCLM 2 b hb u i)).copy 0 (by ring) =
      (Complex.I : ℂ) •
        ∑ j : Fin m,
          (sobolevMap (2 - 2) (besselConjSymbol 2 2 (b i j) (hb i j))
            (isUniform_besselConjSymbol 2 2 (hb i j))
            (TauCeti.besselShiftCLM 2 2 (u j))).copy 0 (by ring) := by
  apply BesselPotentialSpace.ext
  rw [regLowerCLM_apply, BesselPotentialSpace.toDistr_copy _ (by ring),
    TauCeti.toDistr_besselShiftCLM, BesselPotentialSpace.toDistr_smul, map_smul,
    BesselPotentialSpace.toDistr_smul, toDistr_sum_bessel, map_sum, toDistr_sum_bessel]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [BesselPotentialSpace.toDistr_copy _ (by ring),
    BesselPotentialSpace.toDistr_copy _ (by ring),
    ← TauCeti.toDistr_besselShiftCLM (2 - 0) 2]
  have hconj := toDistr_besselShiftCLM_sobolevMap 2 2 2 (b i j) (hb i j)
    (TauCeti.besselShiftCLM 2 2 (u j))
  rwa [TauCeti.besselShiftCLM_neg_cancel 2 2 (u j)] at hconj

/-- **Global existence and `ε`-uniform `H²` energy bound for the double-mollified ODE**:
there exists `C₂ > 0` (independent of `ε > 0`, `U₀`, and `G`) such that for every `ε > 0`,
`U₀ : Fin m → H²(ℝⁿ, ℂ)`, and `G ∈ C([0, T], H²(ℝⁿ, ℂ)^m)`, the double-mollified `H²` ODE
has a `C¹` solution `U` on `[0, T]` with `U 0 = U₀` and
`∑ i ‖U t i‖_{H²}² ≤ C₂ * (∑ i ‖U₀ i‖_{H²}² + ∫ τ in 0..t, ∑ i ‖G τ i‖_{H²}²)`. -/
theorem exists_doubleMoll_H2_ode_sol_and_uniform_bound {n m : ℕ} {T : ℝ}
    {a : Fin m → ℝ → Symbol n ℂ ℂ 1}
    {b : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hSys : IsDiagonalHyperbolicSys T a b)
    (haU : ∀ i t, (a i t).IsUniform)
    (hbU : ∀ i j t, (b i j t).IsUniform) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (U₀ : Fin m → H^{2}(CoordinateSpace n, ℂ))
        {G : ℝ → Fin m → H^{2}(CoordinateSpace n, ℂ)},
        ContinuousOn G (Set.Icc 0 T) →
        ∃ U : ℝ → Fin m → H^{2}(CoordinateSpace n, ℂ),
          ContinuousOn U (Set.Icc 0 T) ∧ U 0 = U₀ ∧
            (∀ t ∈ Set.Icc 0 T,
              HasDerivWithinAt U
                (doubleMollDiagCLM 2 hε (fun i ↦ a i t) (fun i ↦ haU i t) (U t) +
                  regLowerCLM 2 (fun i j ↦ b i j t) (fun i j ↦ hbU i j t) (U t) +
                  (Complex.I : ℂ) • G t)
                (Set.Icc 0 T) t) ∧
            ∀ t ∈ Set.Icc 0 T,
              ∑ i : Fin m, ‖U t i‖ ^ 2 ≤
                C₂ * (∑ i : Fin m, ‖U₀ i‖ ^ 2 +
                  ∫ τ in (0 : ℝ)..t, ∑ i : Fin m, ‖G τ i‖ ^ 2) := by
  obtain ⟨M_rem, hMrem0, hMrem⟩ := exists_norm_sobolevMap_family_bound_on_Icc (s := 0)
    (b := fun i t ↦ besselConjRemainder 2 (a i t) (haU i t))
    (fun i ↦ ContinuousOnUniform.besselConjRemainder 2 (hSys.2.2.1 i) (haU i))
    (fun i t ↦ isUniform_besselConjRemainder 2 (haU i t))
  obtain ⟨M_conj, hMconj0, hMconj'⟩ := exists_norm_sobolevMap_family_bound_on_Icc (s := 2 - 2)
    (b := fun (p : Fin m × Fin m) t ↦ besselConjSymbol 2 2 (b p.1 p.2 t) (hbU p.1 p.2 t))
    (fun p ↦ ContinuousOnUniform.besselConjSymbol 2 2 (hSys.2.2.2 p.1 p.2) (hbU p.1 p.2))
    (fun p t ↦ isUniform_besselConjSymbol 2 2 (hbU p.1 p.2 t))
  have hMconj : ∀ i j t, t ∈ Set.Icc 0 T →
      ‖sobolevMap (2 - 2) (besselConjSymbol 2 2 (b i j t) (hbU i j t))
        (isUniform_besselConjSymbol 2 2 (hbU i j t))‖ ≤ M_conj :=
    fun i j t ht ↦ hMconj' (i, j) t ht
  let M_B : ℝ := 2 * M_rem + 2 * (m : ℝ) * M_conj
  obtain ⟨C₂, hC₂_pos, hEnergy⟩ :=
    exists_uniform_H0_energy_const hSys.1 a hSys.2.1 hSys.2.2.1 haU (by positivity : 0 ≤ M_B)
  refine ⟨C₂, hC₂_pos, fun {ε} hε U₀ {G} hG ↦ ?_⟩
  let L2 : ℝ → (Fin m → H^{2}(CoordinateSpace n, ℂ)) →L[ℂ]
      (Fin m → H^{2}(CoordinateSpace n, ℂ)) := fun t ↦
    doubleMollDiagCLM 2 hε (fun i ↦ a i t) (fun i ↦ haU i t) +
      regLowerCLM 2 (fun i j ↦ b i j t) (fun i j ↦ hbU i j t)
  have hL2 : ContinuousOn L2 (Set.Icc 0 T) :=
    (continuousOn_doubleMollDiagCLM 2 hε hSys.2.2.1 haU).add
      (continuousOn_regLowerCLM 2 hSys.2.2.2 hbU)
  obtain ⟨U, hU_cont, hU_0, hU_deriv⟩ :=
    TauCeti.exists_linear_ode_solution_Icc hSys.1 L2 (fun t ↦ (Complex.I : ℂ) • G t) hL2
      ((continuous_const_smul (Complex.I : ℂ)).comp_continuousOn hG) U₀
  refine ⟨U, hU_cont, hU_0, hU_deriv, ?_⟩
  let shift20 : (Fin m → H^{2}(CoordinateSpace n, ℂ)) →L[ℂ]
      (Fin m → H^{0}(CoordinateSpace n, ℂ)) :=
    ContinuousLinearMap.pi fun i ↦
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 2 - 2)).comp
        ((TauCeti.besselShiftCLM 2 2).comp
          (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : Fin m ↦ H^{2}(CoordinateSpace n, ℂ)) i))
  have hshift20_apply : ∀ (u : Fin m → H^{2}(CoordinateSpace n, ℂ)) (i : Fin m),
      shift20 u i = (TauCeti.besselShiftCLM 2 2 (u i)).copy 0 (by ring) := fun u i ↦ by
    simp only [shift20, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    exact (copy_eq_inclusion_bessel (by ring) _).symm
  have hshift20_norm : ∀ (u : Fin m → H^{2}(CoordinateSpace n, ℂ)) (i : Fin m),
      ‖shift20 u i‖ = ‖u i‖ := fun u i ↦ by
    rw [hshift20_apply, norm_copy_bessel, TauCeti.norm_besselShiftCLM_apply]
  let Bε : ℝ → (Fin m → H^{0}(CoordinateSpace n, ℂ)) →L[ℂ]
      (Fin m → H^{0}(CoordinateSpace n, ℂ)) := fun t ↦
    ContinuousLinearMap.pi fun i ↦
      (Complex.I : ℂ) •
        ((TauCeti.mollifierCLM 0 ε).comp
          ((BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (1 - 1))).comp
            ((sobolevMap 0 (besselConjRemainder 2 (a i t) (haU i t))
                (isUniform_besselConjRemainder 2 (haU i t))).comp
              ((TauCeti.mollifierCLM 0 ε).comp
                (ContinuousLinearMap.proj (R := ℂ)
                  (φ := fun _ : Fin m ↦ H^{0}(CoordinateSpace n, ℂ)) i))))) +
      (Complex.I : ℂ) •
        ∑ j : Fin m,
          (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ (2 - 2) - (2 + (0 + (-2))))).comp
            ((sobolevMap (2 - 2) (besselConjSymbol 2 2 (b i j t) (hbU i j t))
                (isUniform_besselConjSymbol 2 2 (hbU i j t))).comp
              ((BesselPotentialSpace.inclusion (by linarith : (2 : ℝ) - 2 ≤ 0)).comp
                (ContinuousLinearMap.proj (R := ℂ)
                  (φ := fun _ : Fin m ↦ H^{0}(CoordinateSpace n, ℂ)) j)))
  have hBε_bound : ∀ t ∈ Set.Icc 0 T, ∀ u : Fin m → H^{0}(CoordinateSpace n, ℂ),
      ∑ i : Fin m, ‖Bε t u i‖ ^ 2 ≤ M_B ^ 2 * ∑ i : Fin m, ‖u i‖ ^ 2 := fun t ht u ↦ by
    refine sum_sq_le_of_add_bound hMrem0 hMconj0 (fun i ↦ norm_nonneg (Bε t u i)) fun i ↦ ?_
    simp only [Bε, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.proj_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_I, one_mul]
      refine ((norm_mollifier_apply_le 0 ε _).trans (norm_inclusion_apply_le _ _)).trans ?_
      exact ((sobolevMap 0 (besselConjRemainder 2 (a i t) (haU i t))
        (isUniform_besselConjRemainder 2 (haU i t))).le_of_opNorm_le (hMrem i t ht) _).trans
        (mul_le_mul_of_nonneg_left (norm_mollifier_apply_le 0 ε (u i)) hMrem0)
    · rw [norm_smul, Complex.norm_I, one_mul, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine (norm_inclusion_apply_le _ _).trans ?_
      exact ((sobolevMap (2 - 2) (besselConjSymbol 2 2 (b i j t) (hbU i j t))
        (isUniform_besselConjSymbol 2 2 (hbU i j t))).le_of_opNorm_le (hMconj i j t ht) _).trans
        (mul_le_mul_of_nonneg_left (norm_inclusion_apply_le _ (u j)) hMconj0)
  let W : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ) := fun t ↦ shift20 (U t)
  let F : ℝ → Fin m → H^{0}(CoordinateSpace n, ℂ) := fun t ↦ shift20 ((Complex.I : ℂ) • G t)
  have hW_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt W
        (doubleMollDiagCLM 0 hε (fun i ↦ a i t) (fun i ↦ haU i t) (W t) +
          Bε t (W t) + F t) (Set.Icc 0 T) t := fun t ht ↦ by
    have hd : HasDerivWithinAt W (shift20 (L2 t (U t) + (Complex.I : ℂ) • G t)) (Set.Icc 0 T) t :=
      (shift20.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hU_deriv t ht)
    have hrhs : shift20 (L2 t (U t) + (Complex.I : ℂ) • G t) =
        doubleMollDiagCLM 0 hε (fun i ↦ a i t) (fun i ↦ haU i t) (W t) + Bε t (W t) + F t := by
      funext i
      rw [map_add]
      change shift20 (doubleMollDiagCLM 2 hε (fun k ↦ a k t) (fun k ↦ haU k t) (U t) +
        regLowerCLM 2 (fun k l ↦ b k l t) (fun k l ↦ hbU k l t) (U t)) i + F t i = _
      rw [map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, hshift20_apply, hshift20_apply,
        besselShift20_doubleMollDiag_eq hε (fun k ↦ a k t) (fun k ↦ haU k t) (U t) i,
        besselShift20_regLower_eq (fun k l ↦ b k l t) (fun k l ↦ hbU k l t) (U t) i]
      have hW_eq : (fun j ↦ (TauCeti.besselShiftCLM 2 2 (U t j)).copy 0 (by ring)) = W t :=
        funext fun j ↦ (hshift20_apply (U t) j).symm
      rw [hW_eq]
      have hB_eq : Bε t (W t) i =
          (Complex.I : ℂ) • TauCeti.mollifierCLM 0 ε
            ((sobolevMap 0 (besselConjRemainder 2 (a i t) (haU i t))
              (isUniform_besselConjRemainder 2 (haU i t))
              (TauCeti.mollifierCLM 0 ε
                ((TauCeti.besselShiftCLM 2 2 (U t i)).copy 0 (by ring)))).copy 0 (by ring)) +
          (Complex.I : ℂ) • ∑ j : Fin m,
            (sobolevMap (2 - 2) (besselConjSymbol 2 2 (b i j t) (hbU i j t))
              (isUniform_besselConjSymbol 2 2 (hbU i j t))
              (TauCeti.besselShiftCLM 2 2 (U t j))).copy 0 (by ring) := by
        simp only [Bε, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.proj_apply]
        congr 1
        · congr 2; dsimp only [W]; rw [hshift20_apply (U t) i]
          exact (copy_eq_inclusion_bessel (by ring) _).symm
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have harg : BesselPotentialSpace.inclusion (by linarith : (2 : ℝ) - 2 ≤ 0) (W t j) =
              TauCeti.besselShiftCLM 2 2 (U t j) := by
            apply BesselPotentialSpace.ext
            rw [BesselPotentialSpace.toDistr_inclusion]; dsimp only [W]
            rw [hshift20_apply, BesselPotentialSpace.toDistr_copy _ (by ring)]
          rw [harg]; exact (copy_eq_inclusion_bessel (by ring) _).symm
      rw [hB_eq]; abel
    rwa [hrhs] at hd
  have hW_cont : ContinuousOn W (Set.Icc 0 T) := shift20.continuous.comp_continuousOn hU_cont
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    shift20.continuous.comp_continuousOn
      ((continuous_const_smul (Complex.I : ℂ)).comp_continuousOn hG)
  intro t ht
  have he := hEnergy hε Bε hBε_bound hW_cont hF_cont hW_deriv t ht
  have hWt : ∑ i : Fin m, ‖W t i‖ ^ 2 = ∑ i : Fin m, ‖U t i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [W]; rw [hshift20_norm]
  have hW0 : ∑ i : Fin m, ‖W 0 i‖ ^ 2 = ∑ i : Fin m, ‖U₀ i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [W]; rw [hshift20_norm, hU_0]
  have hF_norm : ∀ τ, ∑ i : Fin m, ‖F τ i‖ ^ 2 = ∑ i : Fin m, ‖G τ i‖ ^ 2 := fun τ ↦
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [F]; rw [hshift20_norm, Pi.smul_apply, norm_smul, Complex.norm_I, one_mul]
  simpa only [hWt, hW0, hF_norm] using he

end DoubleMollifiedODE

end PaperLib.PseudodifferentialHyperbolic
