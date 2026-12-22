/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.ParabolicCauchyRegularity.InteriorSmoothing.Smoothing
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.PDE.Parabolic.Holder.Operator

/-!
# One-Step Higher-Order Parabolic Schauder Estimate

Parabolic directional derivatives, jet-expression differentiation of fully nonlinear uniformly
parabolic equations `∂_t u = F(x, t, u, ∇ u, D² u)`, global slab cutoff lifting, and the
one-step interior Schauder bootstrap lemma
`PaperLib.Analysis.PDE.EvansKrylov.exists_schauder_step`, proved under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.EvansKrylov.ParDir`, `PaperLib.Analysis.PDE.EvansKrylov.dirWeight`,
  `PaperLib.Analysis.PDE.EvansKrylov.parWeight`, `PaperLib.Analysis.PDE.EvansKrylov.parDeriv`:
  space-time parabolic directions, parabolic weights, and iterated directional derivatives, with
  smoothness (`parDeriv_contDiffAt`), permutation invariance (`parDeriv_perm`), and
  `iteratedFDeriv` comparison (`norm_iteratedFDeriv_le_of_parDeriv_le`).
* `PaperLib.Analysis.PDE.EvansKrylov.HasParHolder`,
  `PaperLib.Analysis.PDE.EvansKrylov.hasParHolder_iff`,
  `PaperLib.Analysis.PDE.EvansKrylov.HasParHolder.mono_set`,
  `PaperLib.Analysis.PDE.EvansKrylov.HasParHolder.mono_const`,
  `PaperLib.Analysis.PDE.EvansKrylov.norm_sub_le_parabolicDist_rpow`: quantitative parabolic
  `C^{0,β}` bounds.
* `PaperLib.Analysis.PDE.EvansKrylov.jetMap`, `PaperLib.Analysis.PDE.EvansKrylov.jetMap_def`,
  `PaperLib.Analysis.PDE.EvansKrylov.opNorm_le_sum_apply_single`: the `2`-jet map
  `(x, t) ↦ (x, t, u(x, t), ∇ u(x, t), D² u(x, t))` and coordinate operator-norm bound.
* `PaperLib.Analysis.PDE.EvansKrylov.exists_schauder_step`: one-step interior higher-order
  parabolic Schauder estimate lifting `C^{0,β}` derivative bounds of weight `≤ k` on
  `closure W × [a, T]` to weight `k + 1` on `closure W' × [a + τ, T]`.
-/

public section
noncomputable section

namespace PaperLib.Analysis.PDE.EvansKrylov

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal BoundedContinuousFunction

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev PDEFn (n : ℕ) := Rn n → ℝ → ℝ → Rn n → Mat n → ℝ

private abbrev eVec {n : ℕ} (i : Fin n) : Rn n := EuclideanSpace.single i (1 : ℝ)

private lemma hasFDerivAt_slice_fst {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × F → G} {p : E × F}
    (hg : DifferentiableAt ℝ g p) :
    HasFDerivAt (fun x ↦ g (x, p.2))
      ((fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ E F)) p.1 :=
  hg.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))

/-! ### Parabolic directions, iterated partial derivatives, and `iteratedFDeriv` -/

section ParabolicDerivatives
variable {n : ℕ}

/-- Space-time parabolic differentiation directions: `n` spatial coordinates and time. -/
abbrev ParDir (n : ℕ) := Fin n ⊕ Unit

private def dirVec : ParDir n → Rn n × ℝ | .inl i => (eVec i, 0) | .inr () => (0, 1)

private def dirCoord : ParDir n → Rn n × ℝ → ℝ | .inl i, v => v.1 i | .inr (), v => v.2

/-- Parabolic weight of a direction: `1` for spatial directions, `2` for time. -/
def dirWeight : ParDir n → ℕ | .inl _ => 1 | .inr () => 2

/-- Defining formula for `dirWeight`. -/
theorem dirWeight_def (d : ParDir n) :
    dirWeight d = match d with | .inl _ => 1 | .inr () => 2 := by
  rcases d with _ | ⟨⟩ <;> rfl

/-- Total parabolic weight of a list of space-time directions. -/
def parWeight (l : List (ParDir n)) : ℕ := (l.map dirWeight).sum

/-- Defining formula for `parWeight`. -/
theorem parWeight_def (l : List (ParDir n)) :
    parWeight l = (l.map dirWeight).sum := by rfl

/-- Iterated directional derivative along a list of space-time parabolic directions. -/
def parDeriv : List (ParDir n) →
    (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) → (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
  | [], f => f
  | d :: ds, f => fun z ↦ fderiv ℝ (parDeriv ds f) z (dirVec d)

/-- Defining formula for `parDeriv`. -/
theorem parDeriv_def (l : List (ParDir n)) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    parDeriv l f z = match l with
      | [] => f z
      | .inl i :: ds => fderiv ℝ (parDeriv ds f) z (EuclideanSpace.single i 1, 0)
      | .inr () :: ds => fderiv ℝ (parDeriv ds f) z (0, 1) := by
  cases l with
  | nil => rfl
  | cons d ds => rcases d with i | ⟨⟩ <;> rfl

/-- Spatial directions have parabolic weight `1`. -/
@[simp] theorem dirWeight_inl (i : Fin n) : dirWeight (Sum.inl i : ParDir n) = 1 := by rfl

/-- The time direction has parabolic weight `2`. -/
@[simp] theorem dirWeight_inr : dirWeight (Sum.inr () : ParDir n) = 2 := by rfl

/-- The empty direction list has parabolic weight `0`. -/
@[simp] theorem parWeight_nil : parWeight ([] : List (ParDir n)) = 0 := by rfl

/-- Prepending a direction adds its weight to `parWeight`. -/
@[simp] theorem parWeight_cons (d : ParDir n) (l : List (ParDir n)) :
    parWeight (d :: l) = dirWeight d + parWeight l := by rfl

/-- Permutations preserve the total parabolic weight `parWeight`. -/
theorem parWeight_perm {l₁ l₂ : List (ParDir n)} (hp : l₁.Perm l₂) :
    parWeight l₁ = parWeight l₂ := by exact (hp.map dirWeight).sum_eq

/-- The empty directional derivative is the identity. -/
@[simp] theorem parDeriv_nil (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    parDeriv ([] : List (ParDir n)) f = f := by rfl

/-- Prepending a spatial direction differentiates along `(e_i, 0)`. -/
theorem parDeriv_inl_cons (i : Fin n) (l : List (ParDir n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    parDeriv (Sum.inl i :: l) f z =
      fderiv ℝ (parDeriv l f) z (EuclideanSpace.single i 1, 0) := by rfl

/-- Prepending the time direction differentiates along `(0, 1)`. -/
theorem parDeriv_inr_cons (l : List (ParDir n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    parDeriv (Sum.inr () :: l) f z = fderiv ℝ (parDeriv l f) z (0, 1) := by rfl

/-- Every parabolic direction has weight between `1` and `2`. -/
theorem dirWeight_bounds (d : ParDir n) : 1 ≤ dirWeight d ∧ dirWeight d ≤ 2 := by
  rcases d with _ | ⟨⟩ <;> simp [dirWeight]

private lemma length_le_parWeight (l : List (ParDir n)) : l.length ≤ parWeight l := by
  induction l with
  | nil => simp [parWeight]
  | cons d _ ih => have := (dirWeight_bounds d).1; simp [parWeight] at ih ⊢; omega

private lemma parWeight_le_two_mul_length (l : List (ParDir n)) : parWeight l ≤ 2 * l.length := by
  induction l with
  | nil => simp [parWeight]
  | cons d _ ih => have := (dirWeight_bounds d).2; simp [parWeight] at ih ⊢; omega

/-- A monotone property holding with an individual constant for each direction list of weight `≤ k`
holds with a single uniform constant over all such lists. -/
theorem exists_uniform_bound_of_parWeight_le {P : List (ParDir n) → ℝ → Prop}
    (k : ℕ) (hmono : ∀ l {C₁ C₂}, C₁ ≤ C₂ → P l C₁ → P l C₂)
    (h : ∀ l : List (ParDir n), parWeight l ≤ k → ∃ C ≥ 0, P l C) :
    ∃ C ≥ 0, ∀ l : List (ParDir n), parWeight l ≤ k → P l C := by
  classical
  have hfin : {l : List (ParDir n) | parWeight l ≤ k}.Finite :=
    (Set.finite_range fun p : (m : Fin (k + 1)) × (Fin m.val → ParDir n) ↦
      List.ofFn p.2).subset fun l hl ↦
        ⟨⟨⟨l.length, Nat.lt_succ_of_le ((length_le_parWeight l).trans hl)⟩, l.get⟩, by simp⟩
  let s := hfin.toFinset
  choose f hf0 hfP using fun l (hl : parWeight l ≤ k) ↦ h l hl
  let g : List (ParDir n) → ℝ := fun l ↦ if hl : parWeight l ≤ k then f l hl else 0
  have hnil : ([] : List (ParDir n)) ∈ s := by simp [s, parWeight]
  refine ⟨s.sup' ⟨[], hnil⟩ g, (show 0 ≤ g [] by
    simpa [g, parWeight] using hf0 [] (by simp [parWeight])).trans (Finset.le_sup' g hnil),
    fun l hl ↦ hmono l (by simpa [g, hl] using Finset.le_sup' g (show l ∈ s by simp [s, hl]))
      (hfP l hl)⟩

private lemma parDeriv_contDiffAt_nat {m : ℕ} {l : List (ParDir n)}
    {f : Rn n × ℝ → ℝ} {z : Rn n × ℝ}
    (hf : ContDiffAt ℝ (m + l.length : ℕ) f z) : ContDiffAt ℝ (m : ℕ) (parDeriv l f) z := by
  induction l generalizing m with
  | nil => simpa [parDeriv] using hf
  | cons d ds ih =>
    have hds : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (parDeriv ds f) z :=
      ih (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf)
    exact (hds.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

/-- Iterated parabolic directional derivatives preserve `C^∞` smoothness. -/
theorem parDeriv_contDiffAt {l : List (ParDir n)}
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (parDeriv l f) z := by
  induction l with
  | nil => exact hf
  | cons _ _ ih => exact (ih.fderiv_right (by simp)).clm_apply contDiffAt_const

private lemma parDeriv_perm_nat {l₁ l₂ : List (ParDir n)} (hp : l₁.Perm l₂)
    {f : Rn n × ℝ → ℝ} {z : Rn n × ℝ}
    (hf : ContDiffAt ℝ (l₁.length : ℕ) f z) : parDeriv l₁ f z = parDeriv l₂ f z := by
  induction hp generalizing z with
  | nil => rfl
  | @cons d l₁' l₂' _ ih =>
    have hcongr : parDeriv l₁' f =ᶠ[𝓝 z] parDeriv l₂' f :=
      (hf.eventually (by simp)).mono fun w hw ↦ ih (hw.of_le (by norm_cast; simp))
    simp only [parDeriv, hcongr.fderiv_eq]
  | swap d₁ d₂ l =>
    have hg : ContDiffAt ℝ (2 : ℕ) (parDeriv l f) z :=
      parDeriv_contDiffAt_nat ((show (d₂ :: d₁ :: l).length = 2 + l.length by simp; omega) ▸ hf)
    have hfd := (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have heq : ∀ a b : ParDir n, parDeriv (a :: b :: l) f z =
        fderiv ℝ (fderiv ℝ (parDeriv l f)) z (dirVec a) (dirVec b) := fun a b ↦ by
      change fderiv ℝ (fun w ↦ fderiv ℝ (parDeriv l f) w (dirVec b)) z (dirVec a) = _
      rw [(hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (dirVec b) z)).fderiv]; simp
    rw [heq d₂ d₁, heq d₁ d₂]
    exact (hg.isSymmSndFDerivAt (by simp) (dirVec d₁) (dirVec d₂)).symm
  | trans h₁₂ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ (h₁₂.length_eq ▸ hf))

/-- Smooth iterated parabolic directional derivatives are invariant under permutations. -/
theorem parDeriv_perm {l₁ l₂ : List (ParDir n)} (hp : l₁.Perm l₂)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hf : ContDiffAt ℝ ∞ f z) :
    parDeriv l₁ f z = parDeriv l₂ f z := parDeriv_perm_nat hp (hf.of_le (by simp))

private lemma euclideanSpace_decomp (x : Rn n) : x = ∑ i : Fin n, x i • eVec i := by
  ext j; simp [eVec, Pi.single_apply]

private lemma matrix_decomp (M : Mat n) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b; simp [Matrix.sum_apply, Matrix.single, ite_and, Finset.sum_ite_eq']

private lemma dirVec_decomp (v : Rn n × ℝ) : v = ∑ d : ParDir n, dirCoord d v • dirVec d := by
  rw [Fintype.sum_sum_type]; ext i
  · simp [dirCoord, dirVec, eVec, Prod.fst_sum, Pi.single_apply]
  · simp [dirCoord, dirVec, Prod.snd_sum]

private lemma parDeriv_ofFn_eq_iteratedFDeriv {m : ℕ} {f : Rn n × ℝ → ℝ} {z : Rn n × ℝ}
    (hf : ContDiffAt ℝ (m : ℕ) f z) (l : Fin m → ParDir n) :
    parDeriv (List.ofFn l) f z = iteratedFDeriv ℝ m f z (fun k ↦ dirVec (l k)) := by
  induction m generalizing z with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    let evL := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Rn n × ℝ) ℝ
      (fun k ↦ dirVec (l k.succ))
    have hcongr : parDeriv (List.ofFn fun i : Fin m ↦ l i.succ) f =ᶠ[𝓝 z]
        evL ∘ iteratedFDeriv ℝ m f := (hf.eventually (by simp)).mono fun w hw ↦
      ih (hw.of_le (by norm_cast; omega)) (fun i ↦ l i.succ)
    have hdiff := (hf.iteratedFDeriv_right (i := m) (m := (1 : ℕ))
      (by norm_cast; omega)).differentiableAt one_ne_zero
    rw [List.ofFn_succ]
    change fderiv ℝ (parDeriv (List.ofFn fun i : Fin m ↦ l i.succ) f) z (dirVec (l 0)) = _
    rw [hcongr.fderiv_eq, (evL.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, evL, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_succ_apply_left]; rfl

/-- Bounds on all parabolic derivatives of weight `≤ 2 m` control `‖iteratedFDeriv ℝ m f z‖`. -/
theorem norm_iteratedFDeriv_le_of_parDeriv_le {m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hf : ContDiffAt ℝ ∞ f z) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ l : List (ParDir n), parWeight l ≤ 2 * m → |parDeriv l f z| ≤ C) :
    ‖iteratedFDeriv ℝ m f z‖ ≤ (n + 1 : ℝ) ^ m * C := by
  let M := iteratedFDeriv ℝ m f z
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hsum : M v = ∑ l : Fin m → ParDir n, (∏ k, dirCoord (l k) (v k)) *
      M (fun k ↦ dirVec (l k)) := by
    conv_lhs => rw [show v = fun k ↦ ∑ d ∈ (Finset.univ : Finset (ParDir n)),
      dirCoord d (v k) • dirVec d from funext fun k ↦ dirVec_decomp (v k)]
    rw [ContinuousMultilinearMap.map_sum_finset]; simp only [Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [M.map_smul_univ, smul_eq_mul]
  rw [hsum, Real.norm_eq_abs]
  calc |∑ l : Fin m → ParDir n, (∏ k, dirCoord (l k) (v k)) * M (fun k ↦ dirVec (l k))|
      ≤ ∑ l : Fin m → ParDir n, |(∏ k, dirCoord (l k) (v k)) * M (fun k ↦ dirVec (l k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin m → ParDir n, (∏ k, ‖v k‖) * C := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul ?_ (by
          rw [← parDeriv_ofFn_eq_iteratedFDeriv (hf.of_le (by simp)) l]
          exact hbd (List.ofFn l) (by simpa using parWeight_le_two_mul_length (List.ofFn l)))
          (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        gcongr with k _; rcases l k with i | ⟨⟩
        · exact (Real.norm_eq_abs _).symm.trans_le
            ((PiLp.norm_apply_le (v k).1 i).trans (norm_fst_le (v k)))
        · exact (Real.norm_eq_abs _).symm.trans_le (norm_snd_le (v k))
    _ = (n + 1 : ℝ) ^ m * C * ∏ k, ‖v k‖ := by simp [Fintype.card_sum]; ring

/-- First spatial parabolic derivative agrees with the `i`-th coordinate of the spatial gradient. -/
theorem parDeriv_inl_uncurry_of_diff {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (uncurry u) (x, t)) (i : Fin n) :
    parDeriv [Sum.inl i] (uncurry u) (x, t) = gradient (fun y ↦ u y t) x i := by
  have hinner : inner ℝ (gradient (fun y ↦ u y t) x) (eVec i) = gradient (fun y ↦ u y t) x i := by
    rw [eVec, EuclideanSpace.inner_single_right]; simp
  rw [← hinner, gradient, InnerProductSpace.toDual_symm_apply]
  exact (congrArg (fun L : _ →L[ℝ] ℝ ↦ L (eVec i)) (hasFDerivAt_slice_fst hdiff).fderiv).symm

/-- First time parabolic derivative agrees with the time derivative `deriv (u x) t`. -/
theorem parDeriv_inr_uncurry {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : ContDiffAt ℝ ∞ (uncurry u) (x, t)) :
    parDeriv [Sum.inr ()] (uncurry u) (x, t) = deriv (u x) t :=
  (show HasDerivAt (u x) (fderiv ℝ (uncurry u) (x, t) (0, 1)) t by
    simpa [Function.comp_def] using ((hu.differentiableAt (by simp)).hasFDerivAt.comp t
      ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))).hasDerivAt).deriv.symm

/-- Second spatial parabolic derivative agrees with the `(i, j)` entry of `hessianMatrix`. -/
theorem parDeriv_inl_inl_uncurry_of_c2 {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hu : ContDiffAt ℝ (2 : ℕ) (uncurry u) (x, t)) (i j : Fin n) :
    parDeriv [Sum.inl i, Sum.inl j] (uncurry u) (x, t) = hessianMatrix (fun y ↦ u y t) x i j := by
  rw [hessianMatrix_apply]
  have hslice_ev : (fun y ↦ parDeriv [Sum.inl j] (uncurry u) (y, t)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun y' ↦ u y' t) y (eVec j) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hu.eventually (by simp))] with y hy
    exact (congrArg (fun L : _ →L[ℝ] ℝ ↦ L (eVec j))
      (hasFDerivAt_slice_fst (hy.differentiableAt (by decide))).fderiv).symm
  have h1 := hasFDerivAt_slice_fst
    ((parDeriv_contDiffAt_nat (m := 1) (l := [Sum.inl j]) hu).differentiableAt one_ne_zero)
  have hu_x : ContDiffAt ℝ (2 : ℕ) (fun y ↦ u y t) x :=
    hu.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have h2 := ((hu_x.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (eVec j) x)
  simpa [parDeriv, dirVec, eVec] using congrArg (fun L : Rn n →L[ℝ] ℝ ↦ L (eVec i))
    ((h1.congr_of_eventuallyEq hslice_ev.symm).unique h2)

end ParabolicDerivatives

/-! ### Parabolic Hölder bounds, compact Lipschitz estimates, and cutoff extensions -/

section HolderAndCutoffs
variable {n : ℕ}

private abbrev SlabE (n : ℕ) (a b : ℝ) := ParabolicSpaceTime.slab (E := Rn n) a b

private def slabSpace {a b : ℝ} (p : SlabE n a b) : Rn n := (p : ParabolicSpaceTime (Rn n)).space

private def slabTimeVal {a b : ℝ} (p : SlabE n a b) : ℝ := (p : ParabolicSpaceTime (Rn n)).time

private lemma slabSpace_slabMk {a b : ℝ} (x : Rn n) (t : Icc a b) :
    slabSpace (ParabolicSpaceTime.slabMk x t) = x := ParabolicSpaceTime.space_slabMk x t

private lemma slabTimeVal_slabMk {a b : ℝ} (x : Rn n) (t : Icc a b) :
    slabTimeVal (ParabolicSpaceTime.slabMk x t) = t.val := ParabolicSpaceTime.time_slabMk x t

private lemma slabTimeVal_mem {a b : ℝ} (p : SlabE n a b) : slabTimeVal p ∈ Icc a b :=
  ParabolicSpaceTime.mem_slab.mp p.property

/-- Boundedness and parabolic `β`-Hölder bound on a space-time set `S`. -/
def HasParHolder (β C : ℝ) (S : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  (∀ z ∈ S, |f z| ≤ C) ∧ ∀ z₁ ∈ S, ∀ z₂ ∈ S, |f z₁ - f z₂| ≤ C * parabolicDist z₁ z₂ ^ β

/-- Characterization of `HasParHolder` in terms of sup and parabolic `β`-Hölder bounds. -/
theorem hasParHolder_iff {β C : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    HasParHolder β C S f ↔
      (∀ z ∈ S, |f z| ≤ C) ∧ ∀ z₁ ∈ S, ∀ z₂ ∈ S, |f z₁ - f z₂| ≤ C * parabolicDist z₁ z₂ ^ β :=
  Iff.rfl

/-- Restriction of a `HasParHolder` bound to a subset. -/
theorem HasParHolder.mono_set {β C : ℝ} {S S' : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (h : HasParHolder β C S f) (hsub : S' ⊆ S) : HasParHolder β C S' f :=
  ⟨fun z hz ↦ h.1 z (hsub hz), fun z₁ hz₁ z₂ hz₂ ↦ h.2 z₁ (hsub hz₁) z₂ (hsub hz₂)⟩

/-- Monotonicity of `HasParHolder` in the bound constant. -/
theorem HasParHolder.mono_const {β C C' : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (h : HasParHolder β C S f) (hle : C ≤ C') : HasParHolder β C' S f :=
  ⟨fun z hz ↦ (h.1 z hz).trans hle, fun z₁ hz₁ z₂ hz₂ ↦ (h.2 z₁ hz₁ z₂ hz₂).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) β))⟩

example {n : ℕ} (hn : 0 < n) (β : ℝ) :
    (∃ f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, HasParHolder β 0 Set.univ f) ∧
    (∃ g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, ∀ C : ℝ, ¬ HasParHolder β C Set.univ g) := by
  refine ⟨⟨fun _ ↦ 0, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩,
    ⟨fun z ↦ z.1 ⟨0, hn⟩, fun C h ↦ ?_⟩⟩
  have hbd := h.1 ((max C 0 + 1) • eVec ⟨0, hn⟩, 0) trivial
  have hval : |((max C 0 + 1) • eVec ⟨0, hn⟩) ⟨0, hn⟩| = max C 0 + 1 := by
    simp [eVec, abs_of_pos (show 0 < max C 0 + 1 by positivity)]
  linarith [le_max_left C 0]

private lemma HasParHolder.add {β C₁ C₂ : ℝ} {S : Set (Rn n × ℝ)} {f g : Rn n × ℝ → ℝ}
    (hf : HasParHolder β C₁ S f) (hg : HasParHolder β C₂ S g) :
    HasParHolder β (C₁ + C₂) S (fun z ↦ f z + g z) :=
  ⟨fun z hz ↦ (abs_add_le _ _).trans (add_le_add (hf.1 z hz) (hg.1 z hz)), fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [show f z₁ + g z₁ - (f z₂ + g z₂) = (f z₁ - f z₂) + (g z₁ - g z₂) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf.2 z₁ hz₁ z₂ hz₂) (hg.2 z₁ hz₁ z₂ hz₂))⟩

private lemma HasParHolder.mul {β C₁ C₂ : ℝ} {S : Set (Rn n × ℝ)} {f g : Rn n × ℝ → ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hf : HasParHolder β C₁ S f) (hg : HasParHolder β C₂ S g) :
    HasParHolder β (2 * C₁ * C₂) S (fun z ↦ f z * g z) := by
  refine ⟨fun z hz ↦ by
      rw [abs_mul]; nlinarith [mul_le_mul (hf.1 z hz) (hg.1 z hz) (abs_nonneg _) hC₁,
        mul_nonneg hC₁ hC₂],
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [show f z₁ * g z₁ - f z₂ * g z₂ = f z₁ * (g z₁ - g z₂) + (f z₁ - f z₂) * g z₂ by ring]
  have h1 := mul_le_mul (hf.1 z₁ hz₁) (hg.2 z₁ hz₁ z₂ hz₂) (abs_nonneg _) hC₁
  have h2 := mul_le_mul (hf.2 z₁ hz₁ z₂ hz₂) (hg.1 z₂ hz₂) (abs_nonneg _)
    (mul_nonneg hC₁ (Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) β))
  rw [← abs_mul] at h1 h2; linarith [abs_add_le (f z₁ * (g z₁ - g z₂)) ((f z₁ - f z₂) * g z₂)]

private lemma exists_bound_and_lipschitz_on_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {G : E → ℝ} (hK : IsCompact K)
    (hG : ∀ q ∈ K, ContDiffAt ℝ (1 : ℕ) G q) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ q ∈ K, |G q| ≤ M) ∧
      ∀ q₁ ∈ K, ∀ q₂ ∈ K, |G q₁ - G q₂| ≤ L * ‖q₁ - q₂‖ := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn fun q hq ↦
    (hG q hq).continuousAt.continuousWithinAt
  have hloc : LocallyLipschitzOn K G := fun q hq ↦ by
    obtain ⟨L₀, t, ht, hlip⟩ := (hG q hq).exists_lipschitzOnWith
    exact ⟨L₀, t, nhdsWithin_le_nhds ht, hlip⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨max M₀ 0, L, le_max_right _ _, L.coe_nonneg,
    fun q hq ↦ (Real.norm_eq_abs _).symm.trans_le ((hM₀ q hq).trans (le_max_left _ _)),
    fun q₁ hq₁ q₂ hq₂ ↦ by simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul q₁ hq₁ q₂ hq₂⟩

private lemma hasParHolder_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    {S : Set (Rn n × ℝ)} {G : E → ℝ} {φ : Rn n × ℝ → E} {β M L K_lip : ℝ}
    (hβ0 : 0 < β) (hM : 0 ≤ M) (hL : 0 ≤ L) (hG_bd : ∀ z ∈ S, |G (φ z)| ≤ M)
    (hG_lip : ∀ z₁ ∈ S, ∀ z₂ ∈ S, |G (φ z₁) - G (φ z₂)| ≤ L * ‖φ z₁ - φ z₂‖)
    (hφ : ∀ z₁ ∈ S, ∀ z₂ ∈ S, parabolicDist z₁ z₂ ≤ 1 →
      ‖φ z₁ - φ z₂‖ ≤ K_lip * parabolicDist z₁ z₂ ^ β) :
    HasParHolder β (max (max M (L * K_lip)) (2 * M)) S (fun z ↦ G (φ z)) := by
  let C : ℝ := max (max M (L * K_lip)) (2 * M)
  have hC0 : 0 ≤ C := (hM.trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨fun z hz ↦ (hG_bd z hz).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hd0 : 0 ≤ parabolicDist z₁ z₂ := parabolicDist_nonneg z₁ z₂
  by_cases hd1 : parabolicDist z₁ z₂ ≤ 1
  · calc |G (φ z₁) - G (φ z₂)| ≤ (L * K_lip) * parabolicDist z₁ z₂ ^ β := by
          rw [mul_assoc]; exact (hG_lip z₁ hz₁ z₂ hz₂).trans
            (mul_le_mul_of_nonneg_left (hφ z₁ hz₁ z₂ hz₂ hd1) hL)
      _ ≤ C * parabolicDist z₁ z₂ ^ β := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hd0 β)
  · calc |G (φ z₁) - G (φ z₂)| ≤ 2 * M * 1 := by
          linarith [abs_sub (G (φ z₁)) (G (φ z₂)), hG_bd z₁ hz₁, hG_bd z₂ hz₂]
      _ ≤ C * parabolicDist z₁ z₂ ^ β := mul_le_mul (le_max_right _ _)
          (Real.one_le_rpow (le_of_not_ge hd1) hβ0.le) zero_le_one hC0

/-- At unit parabolic scale, the product norm `‖z₁ - z₂‖` is bounded by
`parabolicDist z₁ z₂ ^ β`. -/
theorem norm_sub_le_parabolicDist_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ} (hd1 : parabolicDist z₁ z₂ ≤ 1) :
    ‖z₁ - z₂‖ ≤ parabolicDist z₁ z₂ ^ β := by
  let d := parabolicDist z₁ z₂
  have hd0 : 0 ≤ d := parabolicDist_nonneg z₁ z₂
  have hnorm : ‖z₁ - z₂‖ ≤ d := by
    rw [Prod.norm_def, max_le_iff]
    refine ⟨by dsimp only [d]; rw [parabolicDist_def]
               exact le_add_of_nonneg_right (Real.sqrt_nonneg _), ?_⟩
    have hsq : Real.sqrt |z₁.2 - z₂.2| ≤ d := by
      dsimp only [d]; rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
    rw [Real.norm_eq_abs, Prod.snd_sub, ← Real.sq_sqrt (abs_nonneg (z₁.2 - z₂.2))]
    nlinarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]
  rcases eq_or_lt_of_le hd0 with h0 | hpos
  · change ‖z₁ - z₂‖ ≤ d ^ β
    rw [← h0, Real.zero_rpow hβ0.ne']; exact hnorm.trans (le_of_eq h0.symm)
  · exact hnorm.trans ((Real.rpow_one d).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hpos hd1 hβ1))

private lemma exists_hasParHolder_on_compact {S : Set (Rn n × ℝ)} {g : Rn n × ℝ → ℝ} {β : ℝ}
    (hS : IsCompact S) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hg : ∀ z ∈ S, ContDiffAt ℝ (1 : ℕ) g z) : ∃ C ≥ 0, HasParHolder β C S g := by
  obtain ⟨M, L, hM, hL, hM_bd, hL_bd⟩ := exists_bound_and_lipschitz_on_compact hS hg
  exact ⟨max (max M (L * 1)) (2 * M), (hM.trans (le_max_left _ _)).trans (le_max_left _ _),
    hasParHolder_of_lipschitz (φ := id) hβ0 hM hL hM_bd hL_bd fun _ _ _ _ hd1 ↦ by
      simpa using norm_sub_le_parabolicDist_rpow hβ0 hβ1 hd1⟩

private lemma holderWith_iff_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y} :
    HolderWith C α f ↔ ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ) := by
  constructor <;> intro h x y
  · have hxy := h x y
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at hxy
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hxy
  · rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (h x y)

private lemma dist_slab_eq_parabolicDist {a b : ℝ} (p q : SlabE n a b) :
    dist p q = parabolicDist (slabSpace p, slabTimeVal p) (slabSpace q, slabTimeVal q) := by
  rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, parabolicDist_def, dist_eq_norm]; rfl

private lemma exists_cutoff_mul_holderSpace {W : Set (Rn n)} {φ : Rn n → ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hφ : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ W) :
    ∃ C_φ ≥ 0, ∀ {a b : ℝ} {g : Rn n × ℝ → ℝ} {C_g : ℝ},
      0 ≤ C_g → HasParHolder (α : ℝ) C_g (closure W ×ˢ Icc a b) g →
      ∃ h : HolderSpace α (SlabE n a b) ℝ,
        (∀ p, h p = φ (slabSpace p) * g (slabSpace p, slabTimeVal p)) ∧ ‖h‖ ≤ C_φ * C_g := by
  obtain ⟨Kφ, hKφ_hold, hKφ_bd⟩ :=
    (hφ.of_le (by simp)).exists_holderWith_and_norm_le_of_hasCompactSupport hφ_cpt hα1
  refine ⟨3 * (Kφ : ℝ), by positivity, fun {a b g C_g} hCg hg ↦ ?_⟩
  let f : SlabE n a b → ℝ := fun p ↦ φ (slabSpace p) * g (slabSpace p, slabTimeVal p)
  have hf_zero : ∀ p : SlabE n a b, slabSpace p ∉ W → f p = 0 := fun p hp ↦ by
    simp [f, image_eq_zero_of_notMem_tsupport fun h ↦ hp (hφ_tsupp h)]
  have hf_bd : ∀ p : SlabE n a b, ‖f p‖ ≤ (Kφ : ℝ) * C_g := fun p ↦ by
    by_cases hx : slabSpace p ∈ W
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hKφ_bd (slabSpace p))
        (hg.1 (slabSpace p, slabTimeVal p) ⟨subset_closure hx, slabTimeVal_mem p⟩)
        (abs_nonneg _) Kφ.coe_nonneg
    · rw [hf_zero p hx, norm_zero]; exact mul_nonneg Kφ.coe_nonneg hCg
  have hφ_sp : ∀ p q : SlabE n a b,
      |φ (slabSpace p) - φ (slabSpace q)| ≤ (Kφ : ℝ) * dist p q ^ (α : ℝ) := fun p q ↦ by
    have h1 : |φ (slabSpace p) - φ (slabSpace q)| ≤
        (Kφ : ℝ) * ‖slabSpace p - slabSpace q‖ ^ (α : ℝ) := by
      simpa [Real.dist_eq, dist_eq_norm] using holderWith_iff_dist_le.mp hKφ_hold _ _
    have h2 : ‖slabSpace p - slabSpace q‖ ≤ dist p q := by
      rw [Subtype.dist_eq, ← dist_eq_norm]; exact ParabolicSpaceTime.dist_space_le p.val q.val
    exact h1.trans (by gcongr)
  let H : ℝ≥0 := ⟨2 * (Kφ : ℝ) * C_g, by positivity⟩
  have hcross : ∀ p q : SlabE n a b, slabSpace p ∈ W → slabSpace q ∉ W →
      |f p - f q| ≤ (H : ℝ) * dist p q ^ (α : ℝ) := fun p q hx hy ↦ by
    have hφy : φ (slabSpace q) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφ_tsupp h)
    rw [hf_zero q hy, sub_zero, show f p = (φ (slabSpace p) - φ (slabSpace q)) *
      g (slabSpace p, slabTimeVal p) by simp [f, hφy], abs_mul]
    have h1 := mul_le_mul (hφ_sp p q)
      (hg.1 (slabSpace p, slabTimeVal p) ⟨subset_closure hx, slabTimeVal_mem p⟩)
      (abs_nonneg _) (by positivity)
    change _ ≤ 2 * (Kφ : ℝ) * C_g * dist p q ^ (α : ℝ)
    nlinarith [mul_nonneg (mul_nonneg Kφ.coe_nonneg hCg)
      (Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) (α : ℝ))]
  have hf_hold : HolderWith H α f := holderWith_iff_dist_le.mpr fun p q ↦ by
    rw [Real.dist_eq]
    by_cases hx : slabSpace p ∈ W <;> by_cases hy : slabSpace q ∈ W
    · have hpt : (slabSpace p, slabTimeVal p) ∈ closure W ×ˢ Icc a b :=
        ⟨subset_closure hx, slabTimeVal_mem p⟩
      have hqs : (slabSpace q, slabTimeVal q) ∈ closure W ×ˢ Icc a b :=
        ⟨subset_closure hy, slabTimeVal_mem q⟩
      rw [show f p - f q = φ (slabSpace p) * (g (slabSpace p, slabTimeVal p) -
        g (slabSpace q, slabTimeVal q)) +
        (φ (slabSpace p) - φ (slabSpace q)) * g (slabSpace q, slabTimeVal q) by dsimp [f]; ring]
      have h1 : |φ (slabSpace p) * (g (slabSpace p, slabTimeVal p) -
          g (slabSpace q, slabTimeVal q))| ≤ (Kφ : ℝ) * C_g * dist p q ^ (α : ℝ) := by
        rw [abs_mul, dist_slab_eq_parabolicDist]
        linarith [mul_le_mul (by simpa [Real.norm_eq_abs] using hKφ_bd (slabSpace p))
          (hg.2 _ hpt _ hqs) (abs_nonneg _) Kφ.coe_nonneg]
      have h2 := mul_le_mul (hφ_sp p q) (hg.1 _ hqs) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at h2; change _ ≤ 2 * (Kφ : ℝ) * C_g * dist p q ^ (α : ℝ)
      linarith [abs_add_le
        (φ (slabSpace p) * (g (slabSpace p, slabTimeVal p) - g (slabSpace q, slabTimeVal q)))
        ((φ (slabSpace p) - φ (slabSpace q)) * g (slabSpace q, slabTimeVal q))]
    · exact hcross p q hx hy
    · rw [abs_sub_comm, dist_comm]; exact hcross q p hy hx
    · rw [hf_zero p hx, hf_zero q hy, sub_self, abs_zero]
      exact mul_nonneg H.coe_nonneg (Real.rpow_nonneg dist_nonneg _)
  let h := HolderSpace.ofBoundedContinuousFunction (BoundedContinuousFunction.ofNormedAddCommGroup f
    (hf_hold.continuous hα0) ((Kφ : ℝ) * C_g) hf_bd) hf_hold.memHolder
  have hh_apply : ∀ p, h p = f p := HolderSpace.ofBoundedContinuousFunction_apply _ _
  refine ⟨h, hh_apply, ?_⟩
  have hnorm := HolderSpace.norm_le_of_norm_le_of_holderWith (f := h) (M := (Kφ : ℝ) * C_g) (K := H)
    (mul_nonneg Kφ.coe_nonneg hCg) (fun p ↦ by rw [hh_apply]; exact hf_bd p)
    (holderWith_iff_dist_le.mpr fun p q ↦ by
      rw [hh_apply, hh_apply]; exact holderWith_iff_dist_le.mp hf_hold p q)
  change ‖h‖ ≤ (Kφ : ℝ) * C_g + 2 * (Kφ : ℝ) * C_g at hnorm; linarith

private lemma exists_spatial_cutoff_holderSpace {φ : Rn n → ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hφ : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ) :
    ∃ C_φ ≥ 0, ∀ (a b : ℝ), ∃ h : HolderSpace α (SlabE n a b) ℝ,
      (∀ p, h p = φ (slabSpace p)) ∧ ‖h‖ ≤ C_φ := by
  obtain ⟨C, hC0, hex⟩ := exists_cutoff_mul_holderSpace (W := Set.univ) hα0 hα1 hφ hφ_cpt
    (subset_univ _)
  refine ⟨C, hC0, fun a b ↦ ?_⟩
  obtain ⟨h, hh, hbd⟩ := hex (g := fun _ ↦ (1 : ℝ)) zero_le_one
    ⟨fun _ _ ↦ by simp, fun z₁ _ z₂ _ ↦ by
      simpa using Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) (α : ℝ)⟩
  exact ⟨h, fun p ↦ by simpa using hh p, by simpa using hbd⟩

end HolderAndCutoffs

/-! ### Jet space, jet expressions, and differentiated PDE identities -/

section JetExpressions
variable {n : ℕ}

private abbrev JetSpace (n : ℕ) := Rn n × ℝ × ℝ × Rn n × Mat n

private abbrev uncurryF (F : PDEFn n) (q : JetSpace n) : ℝ :=
  F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

/-- The `2`-jet map `(x, t) ↦ (x, t, u x t, ∇u(x, t), D²u(x, t))` of a space-time function `u`. -/
def jetMap (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
  (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1, hessianMatrix (fun y ↦ u y z.2) z.1)

/-- Defining formula for `jetMap`. -/
theorem jetMap_def (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    jetMap u z = (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
      hessianMatrix (fun y ↦ u y z.2) z.1) := by rfl

private def jetEmbX (i : Fin n) : JetSpace n := (eVec i, 0, 0, 0, 0)

private def jetEmbT : JetSpace n := (0, 1, 0, 0, 0)

private def jetEmbZ : JetSpace n := (0, 0, 1, 0, 0)

private def jetEmbP (i : Fin n) : JetSpace n := (0, 0, 0, eVec i, 0)

private def jetEmbR (i j : Fin n) : JetSpace n := (0, 0, 0, 0, Matrix.single i j 1)

private lemma jetSpace_decomp (v : JetSpace n) :
    v = (∑ i : Fin n, v.1 i • jetEmbX i) + v.2.1 • jetEmbT + v.2.2.1 • jetEmbZ +
      (∑ i : Fin n, v.2.2.2.1 i • jetEmbP i) +
      ∑ i : Fin n, ∑ j : Fin n, v.2.2.2.2 i j • jetEmbR i j := by
  rcases v with ⟨vx, vt, vz, vp, vR⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simpa [jetEmbX, jetEmbT, jetEmbZ, jetEmbP, jetEmbR, Prod.fst_sum] using euclideanSpace_decomp vx
  · simp [jetEmbX, jetEmbT, jetEmbZ, jetEmbP, jetEmbR, Prod.snd_sum, Prod.fst_sum]
  · simp [jetEmbX, jetEmbT, jetEmbZ, jetEmbP, jetEmbR, Prod.snd_sum, Prod.fst_sum]
  · simpa [jetEmbX, jetEmbT, jetEmbZ, jetEmbP, jetEmbR, Prod.snd_sum, Prod.fst_sum] using
      euclideanSpace_decomp vp
  · simpa [jetEmbX, jetEmbT, jetEmbZ, jetEmbP, jetEmbR, Prod.snd_sum] using matrix_decomp vR

private lemma jetMap_eventuallyEq_parDeriv {u : Rn n → ℝ → ℝ} {z : Rn n × ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) z) :
    jetMap u =ᶠ[𝓝 z] fun w ↦ (w.1, w.2, uncurry u w,
      ∑ i : Fin n, parDeriv [Sum.inl i] (uncurry u) w • eVec i,
      ∑ i : Fin n, ∑ j : Fin n,
        parDeriv [Sum.inl i, Sum.inl j] (uncurry u) w • Matrix.single i j (1 : ℝ)) := by
  filter_upwards [(hu.of_le (by simp)).eventually (by simp : ((2 : ℕ) : WithTop ℕ∞) ≠ ∞)] with w hw
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · dsimp only [jetMap]; conv_lhs => rw [euclideanSpace_decomp (gradient (fun y ↦ u y w.2) w.1)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [parDeriv_inl_uncurry_of_diff (hw.differentiableAt (by decide)) i]
  · dsimp only [jetMap]; conv_lhs => rw [matrix_decomp (hessianMatrix (fun y ↦ u y w.2) w.1)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [parDeriv_inl_inl_uncurry_of_c2 hw i j]

private lemma jetMap_contDiffAt {u : Rn n → ℝ → ℝ} {z : Rn n × ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) z) : ContDiffAt ℝ ∞ (jetMap u) z :=
  ContDiffAt.congr_of_eventuallyEq (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (hu.prodMk
    ((ContDiffAt.sum fun _ _ ↦ (parDeriv_contDiffAt hu).smul contDiffAt_const).prodMk
      (ContDiffAt.sum fun _ _ ↦ ContDiffAt.sum fun _ _ ↦
        (parDeriv_contDiffAt hu).smul contDiffAt_const))))) (jetMap_eventuallyEq_parDeriv hu)

private lemma fderiv_jetMap_dirVec {u : Rn n → ℝ → ℝ} {z : Rn n × ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) z) (d : ParDir n) :
    fderiv ℝ (jetMap u) z (dirVec d) = ((dirVec d).1, (dirVec d).2, parDeriv [d] (uncurry u) z,
      ∑ i : Fin n, parDeriv [d, Sum.inl i] (uncurry u) z • eVec i,
      ∑ i : Fin n, ∑ j : Fin n,
        parDeriv [d, Sum.inl i, Sum.inl j] (uncurry u) z • Matrix.single i j (1 : ℝ)) := by
  rw [(jetMap_eventuallyEq_parDeriv hu).fderiv_eq]
  have hf1 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    ((parDeriv_contDiffAt (l := [Sum.inl i]) hu).differentiableAt (by simp)).hasFDerivAt.smul_const
      (eVec i)
  have hf2 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((parDeriv_contDiffAt (l := [Sum.inl i, Sum.inl j]) hu).differentiableAt
        (by simp)).hasFDerivAt.smul_const (Matrix.single i j (1 : ℝ))
  have htot := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk
      ((hu.differentiableAt (by simp)).hasFDerivAt.prodMk (hf1.prodMk hf2)))
  refine (congrArg (fun L ↦ L (dirVec d)) htot.fderiv).trans ?_
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · change (∑ i : Fin n, (fderiv ℝ (parDeriv [Sum.inl i] (uncurry u)) z).smulRight (eVec i))
      (dirVec d) = _; simp [_root_.sum_apply, parDeriv]
  · change (∑ i : Fin n, ∑ j : Fin n, (fderiv ℝ (parDeriv [Sum.inl i, Sum.inl j] (uncurry u))
      z).smulRight (Matrix.single i j (1 : ℝ))) (dirVec d) = _; simp [_root_.sum_apply, parDeriv]

private lemma parDeriv_comp_jetMap {G : JetSpace n → ℝ} {u : Rn n → ℝ → ℝ} {z : Rn n × ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) z) (hG : ContDiffAt ℝ ∞ G (jetMap u z)) (d : ParDir n) :
    parDeriv [d] (fun w ↦ G (jetMap u w)) z =
      (∑ i : Fin n, (dirVec d).1 i * fderiv ℝ G (jetMap u z) (jetEmbX i)) +
      (dirVec d).2 * fderiv ℝ G (jetMap u z) jetEmbT +
      fderiv ℝ G (jetMap u z) jetEmbZ * parDeriv [d] (uncurry u) z +
      (∑ i : Fin n, fderiv ℝ G (jetMap u z) (jetEmbP i) * parDeriv [d, Sum.inl i] (uncurry u) z) +
      ∑ i : Fin n, ∑ j : Fin n, fderiv ℝ G (jetMap u z) (jetEmbR i j) *
        parDeriv [d, Sum.inl i, Sum.inl j] (uncurry u) z := by
  have hcomp := (hG.differentiableAt (by simp)).hasFDerivAt.comp z
    ((jetMap_contDiffAt hu).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (G ∘ jetMap u) z (dirVec d) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  let v : JetSpace n := fderiv ℝ (jetMap u) z (dirVec d)
  change fderiv ℝ G (jetMap u z) v = _
  conv_lhs => rw [jetSpace_decomp v]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, v, fderiv_jetMap_dirVec hu d]
  have h4 : ∀ i : Fin n, (∑ a : Fin n, parDeriv [d, Sum.inl a] (uncurry u) z • eVec a) i =
      parDeriv [d, Sum.inl i] (uncurry u) z := fun i ↦ by simp [eVec, Pi.single_apply]
  have h5 : ∀ i j : Fin n, (∑ a : Fin n, ∑ b : Fin n,
      parDeriv [d, Sum.inl a, Sum.inl b] (uncurry u) z • Matrix.single a b (1 : ℝ)) i j =
      parDeriv [d, Sum.inl i, Sum.inl j] (uncurry u) z := fun i j ↦ by
    simp [Matrix.sum_apply, Matrix.single, ite_and, Finset.sum_ite_eq']
  simp only [h4, h5, mul_comm]

private lemma matrixPartialDeriv_eq_fderiv_jetEmbR {F : PDEFn n}
    {x : Rn n} {t z_val : ℝ} {p : Rn n} {R : Mat n}
    (hF : DifferentiableAt ℝ (uncurryF F) (x, t, z_val, p, R)) (i j : Fin n) :
    matrixPartialDeriv (F x t z_val p) R i j = fderiv ℝ (uncurryF F) (x, t, z_val, p, R)
      (jetEmbR i j) := by
  rw [matrixPartialDeriv_apply]
  let γ : ℝ → JetSpace n := fun s ↦ (x, t, z_val, p, R + s • Matrix.single i j (1 : ℝ))
  have hR : HasDerivAt (fun s : ℝ ↦ R + s • Matrix.single i j (1 : ℝ))
      (Matrix.single i j (1 : ℝ)) (0 : ℝ) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i j (1 : ℝ))).const_add R
    rwa [one_smul] at h
  have hγ : HasDerivAt γ (jetEmbR i j) (0 : ℝ) := (hasDerivAt_const (0 : ℝ) x).prodMk
    ((hasDerivAt_const (0 : ℝ) t).prodMk ((hasDerivAt_const (0 : ℝ) z_val).prodMk
      ((hasDerivAt_const (0 : ℝ) p).prodMk hR)))
  have hγ0 : γ 0 = (x, t, z_val, p, R) := by simp [γ]
  have hd := ((hγ0 ▸ hF.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ).deriv; rwa [hγ0] at hd

private lemma contDiffOn_fderiv_const {Ω : Set (JetSpace n)} {G : JetSpace n → ℝ}
    (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) (v : JetSpace n) :
    ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ G q v) Ω := fun q hq ↦
  (((hG.contDiffAt (hΩ.mem_nhds hq)).fderiv_right (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

private inductive JetExpr (Ω_jet : Set (JetSpace n)) : ℕ → ((Rn n → ℝ → ℝ) → Rn n × ℝ → ℝ) → Prop
  | comp (G : JetSpace n → ℝ) (hG : ContDiffOn ℝ ∞ G Ω_jet) (k : ℕ) :
      JetExpr Ω_jet k (fun u z ↦ G (jetMap u z))
  | deriv (l : List (ParDir n)) {k : ℕ} (hl : parWeight l ≤ k) :
      JetExpr Ω_jet k (fun u z ↦ parDeriv l (uncurry u) z)
  | add {k : ℕ} {R₁ R₂} (h₁ : JetExpr Ω_jet k R₁) (h₂ : JetExpr Ω_jet k R₂) :
      JetExpr Ω_jet k (fun u z ↦ R₁ u z + R₂ u z)
  | mul {k : ℕ} {R₁ R₂} (h₁ : JetExpr Ω_jet k R₁) (h₂ : JetExpr Ω_jet k R₂) :
      JetExpr Ω_jet k (fun u z ↦ R₁ u z * R₂ u z)

private lemma JetExpr.mono {Ω_jet : Set (JetSpace n)} {k k' : ℕ} {R}
    (h : JetExpr Ω_jet k R) (hle : k ≤ k') : JetExpr Ω_jet k' R := by
  induction h with
  | comp G hG _ => exact .comp G hG k'
  | deriv l hl => exact .deriv l (hl.trans hle)
  | add _ _ ih₁ ih₂ => exact .add (ih₁ hle) (ih₂ hle)
  | mul _ _ ih₁ ih₂ => exact .mul (ih₁ hle) (ih₂ hle)

private lemma JetExpr.finset_sum {ι : Type*} {Ω_jet : Set (JetSpace n)} {k : ℕ}
    (s : Finset ι) {R : ι → (Rn n → ℝ → ℝ) → Rn n × ℝ → ℝ}
    (hR : ∀ i ∈ s, JetExpr Ω_jet k (R i)) : JetExpr Ω_jet k (fun u z ↦ ∑ i ∈ s, R i u z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using JetExpr.comp (fun _ ↦ (0 : ℝ)) contDiffOn_const k
  | insert a s ha ih =>
    rw [show (fun u z ↦ ∑ i ∈ insert a s, R i u z) = fun u z ↦ R a u z + ∑ i ∈ s, R i u z from
      funext fun _ ↦ funext fun _ ↦ Finset.sum_insert ha]
    exact .add (hR a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hR i (Finset.mem_insert_of_mem hi))

private lemma JetExpr.contDiffAt {Ω_jet : Set (JetSpace n)} {k : ℕ} {R}
    (hΩ : IsOpen Ω_jet) (hR : JetExpr Ω_jet k R) {u : Rn n → ℝ → ℝ} {z : Rn n × ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) z) (hjet : jetMap u z ∈ Ω_jet) : ContDiffAt ℝ ∞ (R u) z := by
  induction hR with
  | comp G hG _ => exact (hG.contDiffAt (hΩ.mem_nhds hjet)).comp z (jetMap_contDiffAt hu)
  | deriv _ _ => exact parDeriv_contDiffAt hu
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂

private lemma JetExpr.parDeriv_step {Ω_jet : Set (JetSpace n)} {k : ℕ} {R}
    (hΩ : IsOpen Ω_jet) (hR : JetExpr Ω_jet k R) (d : ParDir n) :
    ∃ R', JetExpr Ω_jet (max (k + dirWeight d) (dirWeight d + 2)) R' ∧
      ∀ (u : Rn n → ℝ → ℝ) (z : Rn n × ℝ), ContDiffAt ℝ ∞ (uncurry u) z → jetMap u z ∈ Ω_jet →
        parDeriv [d] (R u) z = R' u z := by
  induction hR with
  | comp G hG k' =>
    let m := max (k' + dirWeight d) (dirWeight d + 2)
    refine ⟨_, .add (.add (.add (.add
      (JetExpr.finset_sum Finset.univ fun i _ ↦ .mul (.comp (fun _ ↦ (dirVec d).1 i)
        contDiffOn_const m) (.comp _ (contDiffOn_fderiv_const hΩ hG (jetEmbX i)) m))
      (.mul (.comp (fun _ ↦ (dirVec d).2) contDiffOn_const m)
        (.comp _ (contDiffOn_fderiv_const hΩ hG jetEmbT) m)))
      (.mul (.comp _ (contDiffOn_fderiv_const hΩ hG jetEmbZ) m) (.deriv [d] (by simp [parWeight]))))
      (JetExpr.finset_sum Finset.univ fun i _ ↦
        .mul (.comp _ (contDiffOn_fderiv_const hΩ hG (jetEmbP i)) m)
          (.deriv [d, Sum.inl i] (by simp [parWeight, dirWeight]))))
      (JetExpr.finset_sum Finset.univ fun i _ ↦ JetExpr.finset_sum Finset.univ fun j _ ↦
        .mul (.comp _ (contDiffOn_fderiv_const hΩ hG (jetEmbR i j)) m)
          (.deriv [d, Sum.inl i, Sum.inl j] (by simp [parWeight, dirWeight]))),
      fun u z hu hjet ↦ parDeriv_comp_jetMap hu (hG.contDiffAt (hΩ.mem_nhds hjet)) d⟩
  | deriv l hl =>
    exact ⟨fun u z ↦ parDeriv (d :: l) (uncurry u) z,
      .deriv (d :: l) (by simp only [parWeight, List.map_cons, List.sum_cons] at hl ⊢; omega),
      fun _ _ _ _ ↦ rfl⟩
  | @add k' R₁ R₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨R₁', hR₁', heq₁⟩ := ih₁; obtain ⟨R₂', hR₂', heq₂⟩ := ih₂
    refine ⟨fun u z ↦ R₁' u z + R₂' u z, .add hR₁' hR₂', fun u z hu hjet ↦ ?_⟩
    change fderiv ℝ (fun w ↦ R₁ u w + R₂ u w) z (dirVec d) = _
    rw [(((h₁.contDiffAt hΩ hu hjet).differentiableAt (by simp)).hasFDerivAt.fun_add
      ((h₂.contDiffAt hΩ hu hjet).differentiableAt (by simp)).hasFDerivAt).fderiv, _root_.add_apply]
    exact congrArg₂ (· + ·) (heq₁ u z hu hjet) (heq₂ u z hu hjet)
  | @mul k' R₁ R₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨R₁', hR₁', heq₁⟩ := ih₁; obtain ⟨R₂', hR₂', heq₂⟩ := ih₂
    refine ⟨fun u z ↦ R₁ u z * R₂' u z + R₂ u z * R₁' u z,
      .add (.mul (h₁.mono (by omega)) hR₂') (.mul (h₂.mono (by omega)) hR₁'),
      fun u z hu hjet ↦ ?_⟩
    change fderiv ℝ (fun w ↦ R₁ u w * R₂ u w) z (dirVec d) = _
    rw [(((h₁.contDiffAt hΩ hu hjet).differentiableAt (by simp)).hasFDerivAt.fun_mul
      ((h₂.contDiffAt hΩ hu hjet).differentiableAt (by simp)).hasFDerivAt).fderiv, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    exact congrArg₂ (· + ·) (congrArg _ (heq₂ u z hu hjet)) (congrArg _ (heq₁ u z hu hjet))

private lemma exists_differentiated_pde {U : Set (Rn n)} {Ω_jet : Set (JetSpace n)} {F : PDEFn n}
    (hU : IsOpen U) (hΩ : IsOpen Ω_jet) (hF_sm : ContDiffOn ℝ ∞ (uncurryF F) Ω_jet)
    (l : List (ParDir n)) (hl : l ≠ []) :
    ∃ R, JetExpr Ω_jet (parWeight l + 1) R ∧
      ∀ (t₀ T : ℝ) (u : Rn n → ℝ → ℝ), t₀ < T →
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ z ∈ U ×ˢ Ioc t₀ T, jetMap u z ∈ Ω_jet) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t = uncurryF F (jetMap u (x, t))) →
        ∀ z ∈ U ×ˢ Ioc t₀ T, parDeriv (Sum.inr () :: l) (uncurry u) z =
          (∑ a : Fin n, ∑ b : Fin n, fderiv ℝ (uncurryF F) (jetMap u z) (jetEmbR a b) *
            parDeriv (Sum.inl a :: Sum.inl b :: l) (uncurry u) z) + R u z := by
  have hopen : ∀ l₀ : List (ParDir n), l₀ ≠ [] → ∃ R, JetExpr Ω_jet (parWeight l₀ + 1) R ∧
      ∀ (t₀ T : ℝ) (u : Rn n → ℝ → ℝ),
        (∀ z ∈ U ×ˢ Ioo t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ z ∈ U ×ˢ Ioo t₀ T, jetMap u z ∈ Ω_jet) →
        (∀ x ∈ U, ∀ t ∈ Ioo t₀ T, deriv (u x) t = uncurryF F (jetMap u (x, t))) →
        ∀ z ∈ U ×ˢ Ioo t₀ T, parDeriv (Sum.inr () :: l₀) (uncurry u) z =
          (∑ a : Fin n, ∑ b : Fin n, fderiv ℝ (uncurryF F) (jetMap u z) (jetEmbR a b) *
            parDeriv (Sum.inl a :: Sum.inl b :: l₀) (uncurry u) z) + R u z := by
    intro l₀ hl₀; induction l₀ with
    | nil => exact absurd rfl hl₀
    | cons d l' ih =>
      by_cases hl' : l' = []
      · subst hl'
        refine ⟨_, .add (.add (.add
          (JetExpr.finset_sum Finset.univ fun i _ ↦ .mul (.comp (fun _ ↦ (dirVec d).1 i)
            contDiffOn_const _) (.comp _ (contDiffOn_fderiv_const hΩ hF_sm (jetEmbX i)) _))
          (.mul (.comp (fun _ ↦ (dirVec d).2) contDiffOn_const _)
            (.comp _ (contDiffOn_fderiv_const hΩ hF_sm jetEmbT) _)))
          (.mul (.comp _ (contDiffOn_fderiv_const hΩ hF_sm jetEmbZ) _)
            (.deriv [d] (by simp [parWeight]))))
          (JetExpr.finset_sum Finset.univ fun i _ ↦
            .mul (.comp _ (contDiffOn_fderiv_const hΩ hF_sm (jetEmbP i)) _)
              (.deriv [d, Sum.inl i] (by simp [parWeight, dirWeight]))),
          fun t₀ T u hu_sm hu_jet hu_pde z hz ↦ ?_⟩
        have heq_ev : parDeriv [Sum.inr ()] (uncurry u) =ᶠ[𝓝 z] fun w ↦ uncurryF F (jetMap u w) :=
          Filter.eventually_of_mem ((hU.prod isOpen_Ioo).mem_nhds hz) fun w hw ↦ by
            rw [parDeriv_inr_uncurry (hu_sm w hw)]; exact hu_pde w.1 hw.1 w.2 hw.2
        rw [parDeriv_perm (List.Perm.swap d (Sum.inr ()) []) (hu_sm z hz)]
        change fderiv ℝ (parDeriv [Sum.inr ()] (uncurry u)) z (dirVec d) = _
        rw [heq_ev.fderiv_eq]
        change parDeriv [d] (fun w ↦ uncurryF F (jetMap u w)) z = _
        rw [parDeriv_comp_jetMap (hu_sm z hz) (hF_sm.contDiffAt (hΩ.mem_nhds (hu_jet z hz))) d]
        have hswap : ∀ a b : Fin n, parDeriv [d, Sum.inl a, Sum.inl b] (uncurry u) z =
            parDeriv [Sum.inl a, Sum.inl b, d] (uncurry u) z := fun a b ↦
          parDeriv_perm ((List.Perm.swap (Sum.inl a) d [Sum.inl b]).trans
            (List.Perm.cons (Sum.inl a) (List.Perm.swap (Sum.inl b) d []))) (hu_sm z hz)
        simp only [hswap]; ring
      · obtain ⟨R', hR'_je, hR'_eq⟩ := ih hl'
        have hwl' : 1 ≤ parWeight l' :=
          (Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr hl')).trans (length_le_parWeight l')
        have hwd : 1 ≤ dirWeight d := (dirWeight_bounds d).1
        have hw_cons : parWeight (d :: l') = dirWeight d + parWeight l' := rfl
        obtain ⟨R'', hR''_je, hR''_eq⟩ := hR'_je.parDeriv_step hΩ d
        choose S hS_je hS_eq using fun a b : Fin n ↦
          (JetExpr.comp (fun q ↦ fderiv ℝ (uncurryF F) q (jetEmbR a b))
            (contDiffOn_fderiv_const hΩ hF_sm _) 0).parDeriv_step hΩ d
        refine ⟨fun u z ↦ (∑ a : Fin n, ∑ b : Fin n,
            S a b u z * parDeriv (Sum.inl a :: Sum.inl b :: l') (uncurry u) z) + R'' u z,
          .add (JetExpr.finset_sum Finset.univ fun a _ ↦ JetExpr.finset_sum Finset.univ fun b _ ↦
            .mul ((hS_je a b).mono (by rw [hw_cons]; omega)) (.deriv _ (by
              change 1 + (1 + parWeight l') ≤ parWeight (d :: l') + 1; rw [hw_cons]; omega)))
            (hR''_je.mono (by rw [hw_cons]; omega)),
          fun t₀ T u hu_sm hu_jet hu_pde z hz ↦ ?_⟩
        have heq_ev : parDeriv (Sum.inr () :: l') (uncurry u) =ᶠ[𝓝 z] fun w ↦
            (∑ a : Fin n, ∑ b : Fin n, fderiv ℝ (uncurryF F) (jetMap u w) (jetEmbR a b) *
              parDeriv (Sum.inl a :: Sum.inl b :: l') (uncurry u) w) + R' u w :=
          Filter.eventually_of_mem ((hU.prod isOpen_Ioo).mem_nhds hz)
            (hR'_eq t₀ T u hu_sm hu_jet hu_pde)
        rw [parDeriv_perm (List.Perm.swap d (Sum.inr ()) l') (hu_sm z hz)]
        change fderiv ℝ (parDeriv (Sum.inr () :: l') (uncurry u)) z (dirVec d) = _
        rw [heq_ev.fderiv_eq]
        have hA_diff : ∀ a b : Fin n,
            DifferentiableAt ℝ (fun w ↦ fderiv ℝ (uncurryF F) (jetMap u w) (jetEmbR a b)) z :=
          fun a b ↦ (((contDiffOn_fderiv_const hΩ hF_sm (jetEmbR a b)).contDiffAt
            (hΩ.mem_nhds (hu_jet z hz))).comp z (jetMap_contDiffAt (hu_sm z hz))).differentiableAt
              (by simp)
        have hsum_fd := HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
          HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦ (hA_diff a b).hasFDerivAt.fun_mul
            ((parDeriv_contDiffAt (l := Sum.inl a :: Sum.inl b :: l')
              (hu_sm z hz)).differentiableAt (by simp)).hasFDerivAt
        rw [(hsum_fd.fun_add ((hR'_je.contDiffAt hΩ (hu_sm z hz)
          (hu_jet z hz)).differentiableAt (by simp)).hasFDerivAt).fderiv]
        simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
        rw [show fderiv ℝ (R' u) z (dirVec d) = R'' u z from hR''_eq u z (hu_sm z hz) (hu_jet z hz)]
        have hterm : ∀ a b : Fin n, fderiv ℝ (uncurryF F) (jetMap u z) (jetEmbR a b) *
              fderiv ℝ (parDeriv (Sum.inl a :: Sum.inl b :: l') (uncurry u)) z (dirVec d) +
            parDeriv (Sum.inl a :: Sum.inl b :: l') (uncurry u) z *
              fderiv ℝ (fun w ↦ fderiv ℝ (uncurryF F) (jetMap u w) (jetEmbR a b)) z (dirVec d) =
            fderiv ℝ (uncurryF F) (jetMap u z) (jetEmbR a b) *
              parDeriv (Sum.inl a :: Sum.inl b :: d :: l') (uncurry u) z +
            S a b u z * parDeriv (Sum.inl a :: Sum.inl b :: l') (uncurry u) z := fun a b ↦ by
          change fderiv ℝ (uncurryF F) (jetMap u z) (jetEmbR a b) *
              parDeriv (d :: Sum.inl a :: Sum.inl b :: l') (uncurry u) z +
            parDeriv (Sum.inl a :: Sum.inl b :: l') (uncurry u) z *
              parDeriv [d] (fun w ↦ fderiv ℝ (uncurryF F) (jetMap u w) (jetEmbR a b)) z = _
          rw [parDeriv_perm ((List.Perm.swap (Sum.inl a) d (Sum.inl b :: l')).trans
            (List.Perm.cons (Sum.inl a) (List.Perm.swap (Sum.inl b) d l'))) (hu_sm z hz),
            hS_eq a b u z (hu_sm z hz) (hu_jet z hz)]; ring
        simp_rw [hterm, Finset.sum_add_distrib]; ring
  obtain ⟨R, hR_je, hR_open⟩ := hopen l hl
  refine ⟨R, hR_je, fun t₀ T u ht₀T hu_sm hu_jet hu_pde z hz ↦ ?_⟩
  have hsub : U ×ˢ Ioo t₀ T ⊆ U ×ˢ Ioc t₀ T := prod_mono subset_rfl Ioo_subset_Ioc_self
  have hcont_r : ContinuousAt (fun w ↦ (∑ a : Fin n, ∑ b : Fin n, fderiv ℝ (uncurryF F)
      (jetMap u w) (jetEmbR a b) * parDeriv (Sum.inl a :: Sum.inl b :: l) (uncurry u) w) +
      R u w) z := ((ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦
    (((contDiffOn_fderiv_const hΩ hF_sm (jetEmbR a b)).contDiffAt (hΩ.mem_nhds (hu_jet z hz))).comp
      z (jetMap_contDiffAt (hu_sm z hz))).mul (parDeriv_contDiffAt (hu_sm z hz))).add
      (hR_je.contDiffAt hΩ (hu_sm z hz) (hu_jet z hz))).continuousAt
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp
    (show z ∈ closure (U ×ˢ Ioo t₀ T) by
      rw [closure_prod_eq, closure_Ioo ht₀T.ne]
      exact ⟨subset_closure hz.1, Ioc_subset_Icc_self hz.2⟩)
  exact tendsto_nhds_unique ((parDeriv_contDiffAt (hu_sm z hz)).continuousAt.tendsto.comp hseq_lim)
    ((hcont_r.tendsto.comp hseq_lim).congr fun k ↦
      (hR_open t₀ T u (fun y hy ↦ hu_sm y (hsub hy)) (fun y hy ↦ hu_jet y (hsub hy))
        (fun x hx t ht ↦ hu_pde x hx t (Ioo_subset_Ioc_self ht)) _ (hseq_mem k)).symm)

private lemma exists_hasParHolder_comp_jetMap
    {Ω_jet K_jet : Set (JetSpace n)} {G : JetSpace n → ℝ} {β C_base : ℝ}
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hG : ContDiffOn ℝ ∞ G Ω_jet) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C_G ≥ 0, ∀ (S : Set (Rn n × ℝ)) (u : Rn n → ℝ → ℝ),
      (∀ z ∈ S, ContDiffAt ℝ ∞ (uncurry u) z) → (∀ z ∈ S, jetMap u z ∈ K_jet) →
      (∀ l : List (ParDir n), parWeight l ≤ 2 → HasParHolder β C_base S (parDeriv l (uncurry u))) →
      HasParHolder β C_G S (fun z ↦ G (jetMap u z)) := by
  obtain ⟨M, L, hM, hL, hM_bd, hL_bd⟩ := exists_bound_and_lipschitz_on_compact hK_jet
    fun q hq ↦ (hG.contDiffAt (hΩ.mem_nhds (hK_sub hq))).of_le (by simp)
  let K_lip : ℝ := max 1 (max ((n : ℝ) * C_base) C_base)
  have hK_lip_nn : 0 ≤ K_lip := zero_le_one.trans (le_max_left _ _)
  refine ⟨max (max M (L * K_lip)) (2 * M), (hM.trans (le_max_left _ _)).trans (le_max_left _ _),
    fun S u hu_sm hu_jet hbd ↦ hasParHolder_of_lipschitz hβ0 hM hL
      (fun z hz ↦ hM_bd _ (hu_jet z hz))
      (fun z₁ hz₁ z₂ hz₂ ↦ hL_bd _ (hu_jet z₁ hz₁) _ (hu_jet z₂ hz₂))
      fun z₁ hz₁ z₂ hz₂ hd1 ↦ ?_⟩
  let d := parabolicDist z₁ z₂
  have hd0 : 0 ≤ d := parabolicDist_nonneg z₁ z₂
  have hrp : 0 ≤ d ^ β := Real.rpow_nonneg hd0 β
  have hz_bd := norm_sub_le_parabolicDist_rpow hβ0 hβ1.le hd1
  simp only [jetMap, Prod.mk_sub_mk, Prod.norm_def, max_le_iff]
  refine ⟨((norm_fst_le (z₁ - z₂)).trans hz_bd).trans (by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 _) hrp),
    ((norm_snd_le (z₁ - z₂)).trans hz_bd).trans (by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 _) hrp),
    (Real.norm_eq_abs _).trans_le (((hbd [] (by simp [parWeight])).2 z₁ hz₁ z₂ hz₂).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hrp)), ?_, ?_⟩
  · let v := gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1
    have h1 : ‖v‖ ≤ ∑ i : Fin n, |v i| := by
      conv_lhs => rw [euclideanSpace_decomp v]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, eVec, PiLp.norm_single, norm_one, mul_one])
    refine h1.trans ((Finset.sum_le_sum (g := fun _ ↦ C_base * d ^ β) fun i _ ↦ ?_).trans ?_)
    · have hi := (hbd [Sum.inl i] (by simp [parWeight, dirWeight])).2 z₁ hz₁ z₂ hz₂
      rw [parDeriv_inl_uncurry_of_diff ((hu_sm z₁ hz₁).differentiableAt (by simp)) i,
        parDeriv_inl_uncurry_of_diff ((hu_sm z₂ hz₂).differentiableAt (by simp)) i] at hi
      simpa [v] using hi
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hrp
  · rw [Matrix.norm_le_iff (mul_nonneg hK_lip_nn hrp)]; intro i j
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    have hij := (hbd [Sum.inl i, Sum.inl j] (by simp [parWeight, dirWeight])).2 z₁ hz₁ z₂ hz₂
    rw [parDeriv_inl_inl_uncurry_of_c2 ((hu_sm z₁ hz₁).of_le (by simp)) i j,
      parDeriv_inl_inl_uncurry_of_c2 ((hu_sm z₂ hz₂).of_le (by simp)) i j] at hij
    exact hij.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hrp)

private lemma JetExpr.exists_hasParHolder
    {Ω_jet K_jet : Set (JetSpace n)} {β C_k : ℝ} {k : ℕ} {R}
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 2 ≤ k) (hCk : 0 ≤ C_k) (hR : JetExpr Ω_jet k R) :
    ∃ C_R ≥ 0, ∀ (S : Set (Rn n × ℝ)) (u : Rn n → ℝ → ℝ),
      (∀ z ∈ S, ContDiffAt ℝ ∞ (uncurry u) z) → (∀ z ∈ S, jetMap u z ∈ K_jet) →
      (∀ l : List (ParDir n), parWeight l ≤ k → HasParHolder β C_k S (parDeriv l (uncurry u))) →
      HasParHolder β C_R S (R u) := by
  induction hR with
  | comp G hG _ =>
    obtain ⟨C_G, hCG0, hbd⟩ := exists_hasParHolder_comp_jetMap hΩ hK_jet hK_sub hG hβ0 hβ1
    exact ⟨C_G, hCG0, fun S u hu_sm hu_jet h ↦ hbd S u hu_sm hu_jet fun l hl ↦ h l (hl.trans hk)⟩
  | deriv l hl => exact ⟨C_k, hCk, fun _ _ _ _ h ↦ h l hl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih₁ hk; obtain ⟨C₂, hC₂, h₂⟩ := ih₂ hk
    exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun S u hu hj h ↦ (h₁ S u hu hj h).add (h₂ S u hu hj h)⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih₁ hk; obtain ⟨C₂, hC₂, h₂⟩ := ih₂ hk
    exact ⟨2 * C₁ * C₂, by positivity,
      fun S u hu hj h ↦ (h₁ S u hu hj h).mul hC₁ hC₂ (h₂ S u hu hj h)⟩

end JetExpressions

/-! ### Global slab lifting and one-step interior Schauder bootstrap -/

section OneStepSchauder
open ParabolicC2HolderSpace
variable {n : ℕ}

private def coordProj (i : Fin n) : Rn n →L[ℝ] ℝ := EuclideanSpace.proj i

private def coordBilin (i j : Fin n) : Rn n →L[ℝ] Rn n →L[ℝ] ℝ :=
  (coordProj i).smulRight (coordProj j)

private def spDeriv1 (φ : Rn n → ℝ) (i : Fin n) (x : Rn n) : ℝ := fderiv ℝ φ x (eVec i)

private def spDeriv2 (φ : Rn n → ℝ) (i j : Fin n) (x : Rn n) : ℝ := spDeriv1 (spDeriv1 φ j) i x

private lemma clm_eq_sum_coordProj (L : Rn n →L[ℝ] ℝ) :
    L = ∑ i : Fin n, L (eVec i) • coordProj i := by
  ext v; conv_lhs => rw [euclideanSpace_decomp v]
  simp [coordProj, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, mul_comm]

/-- Operator norm bound for a continuous linear functional on `EuclideanSpace ℝ (Fin n)` in terms
of its coordinate evaluations. -/
theorem opNorm_le_sum_apply_single (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin n, |L (EuclideanSpace.single i 1)| := by
  conv_lhs => rw [clm_eq_sum_coordProj L]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hp : ‖coordProj i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact PiLp.norm_apply_le v i
  simpa [eVec] using mul_le_mul_of_nonneg_left hp (abs_nonneg (L (eVec i)))

private lemma spDeriv1_contDiff {φ : Rn n → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin n) :
    ContDiff ℝ ∞ (spDeriv1 φ i) := (hφ.fderiv_right (by simp)).clm_apply contDiff_const

private lemma spDeriv1_tsupport {φ : Rn n → ℝ} (i : Fin n) : tsupport (spDeriv1 φ i) ⊆ tsupport φ :=
  closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx (by
    simp [spDeriv1, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq])) (isClosed_tsupport φ)

private lemma spDeriv1_hasCompactSupport {φ : Rn n → ℝ} (hφ : HasCompactSupport φ) (i : Fin n) :
    HasCompactSupport (spDeriv1 φ i) := hφ.of_isClosed_subset isClosed_closure (spDeriv1_tsupport i)

private lemma spDeriv_eq_zero_of_notMem {φ : Rn n → ℝ} {x : Rn n} (hx : x ∉ tsupport φ) :
    φ x = 0 ∧ (∀ i, spDeriv1 φ i x = 0) ∧ (∀ i j, spDeriv2 φ i j x = 0) :=
  ⟨image_eq_zero_of_notMem_tsupport hx,
   fun i ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (spDeriv1_tsupport i h),
   fun i j ↦ image_eq_zero_of_notMem_tsupport fun h ↦
     hx (spDeriv1_tsupport j (spDeriv1_tsupport i h))⟩

private lemma spDeriv_eq_zero_of_const_one {φ : Rn n → ℝ} {x : Rn n}
    (hx : x ∈ interior (φ ⁻¹' {1})) :
    (∀ i, spDeriv1 φ i x = 0) ∧ (∀ i j, spDeriv2 φ i j x = 0) := by
  have h1 : ∀ {y}, y ∈ interior (φ ⁻¹' {1}) → ∀ i, spDeriv1 φ i y = 0 := fun {y} hy i ↦ by
    have hev : φ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hy) fun z hz ↦ interior_subset hz
    simp [spDeriv1, hev.fderiv_eq]
  refine ⟨h1 hx, fun i j ↦ ?_⟩
  have hev : spDeriv1 φ j =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦ h1 hy j
  simp [spDeriv2, spDeriv1, hev.fderiv_eq]

private lemma liftCutoffToParabolicC2 {α : ℝ≥0} {U W : Set (Rn n)} {χ : Rn n → ℝ} {t₀ T a b : ℝ}
    {w : Rn n × ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hW_cpt : IsCompact (closure W))
    (hW_sub : closure W ⊆ U) (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_tsupp : tsupport χ ⊆ W) (hab : a < b) (hIcc : Icc a b ⊆ Ioc t₀ T)
    (hw_sm : ∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ w z) :
    ∃ v : ParabolicC2HolderSpace α (Rn n) ℝ hab,
      (∀ p : SlabE n a b, valueL v p = χ (slabSpace p) * w (slabSpace p, slabTimeVal p)) ∧
      (∀ (p : SlabE n a b) (i j : Fin n), spatialSecondFDerivL v p (eVec i) (eVec j) =
        spDeriv2 χ i j (slabSpace p) * w (slabSpace p, slabTimeVal p) +
        spDeriv1 χ i (slabSpace p) * parDeriv [Sum.inl j] w (slabSpace p, slabTimeVal p) +
        spDeriv1 χ j (slabSpace p) * parDeriv [Sum.inl i] w (slabSpace p, slabTimeVal p) +
        χ (slabSpace p) * parDeriv [Sum.inl i, Sum.inl j] w (slabSpace p, slabTimeVal p)) ∧
      (∀ p : SlabE n a b, timeDerivL v p =
        χ (slabSpace p) * parDeriv [Sum.inr ()] w (slabSpace p, slabTimeVal p)) := by
  have hS_sub : closure W ×ˢ Icc a b ⊆ U ×ˢ Ioc t₀ T := prod_mono hW_sub hIcc
  have hlift : ∀ {φ : Rn n → ℝ} (l : List (ParDir n)),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∃ h : HolderSpace α (SlabE n a b) ℝ,
        ∀ p, h p = φ (slabSpace p) * parDeriv l w (slabSpace p, slabTimeVal p) := by
    intro φ l hφ hφ_cpt hφ_ts
    obtain ⟨Cg, hCg0, hpar⟩ := exists_hasParHolder_on_compact (hW_cpt.prod isCompact_Icc)
      (by exact_mod_cast hα0) (by exact_mod_cast hα1) fun z hz ↦
        (parDeriv_contDiffAt (hw_sm z (hS_sub hz))).of_le (by simp)
    obtain ⟨_, _, hex⟩ := exists_cutoff_mul_holderSpace hα0 hα1 hφ hφ_cpt hφ_ts
    obtain ⟨h, hh, _⟩ := hex hCg0 hpar; exact ⟨h, hh⟩
  obtain ⟨u_h, hu_h⟩ := hlift [] hχ hχ_cpt hχ_tsupp
  obtain ⟨ut_h, hut_h⟩ := hlift [Sum.inr ()] hχ hχ_cpt hχ_tsupp
  choose ux1_h hux1 using fun i : Fin n ↦ hlift [] (spDeriv1_contDiff hχ i)
    (spDeriv1_hasCompactSupport hχ_cpt i) ((spDeriv1_tsupport i).trans hχ_tsupp)
  choose ux2_h hux2 using fun i : Fin n ↦ hlift [Sum.inl i] hχ hχ_cpt hχ_tsupp
  choose uxx1_h huxx1 using fun i j : Fin n ↦
    hlift [] (spDeriv1_contDiff (spDeriv1_contDiff hχ j) i)
      (spDeriv1_hasCompactSupport (spDeriv1_hasCompactSupport hχ_cpt j) i)
      (((spDeriv1_tsupport i).trans (spDeriv1_tsupport j)).trans hχ_tsupp)
  choose uxx2_h huxx2 using fun i j : Fin n ↦ hlift [Sum.inl j] (spDeriv1_contDiff hχ i)
    (spDeriv1_hasCompactSupport hχ_cpt i) ((spDeriv1_tsupport i).trans hχ_tsupp)
  choose uxx3_h huxx3 using fun i j : Fin n ↦ hlift [Sum.inl i] (spDeriv1_contDiff hχ j)
    (spDeriv1_hasCompactSupport hχ_cpt j) ((spDeriv1_tsupport j).trans hχ_tsupp)
  choose uxx4_h huxx4 using fun i j : Fin n ↦ hlift [Sum.inl i, Sum.inl j] hχ hχ_cpt hχ_tsupp
  let ux_H : HolderSpace α (SlabE n a b) (Rn n →L[ℝ] ℝ) := ∑ i : Fin n,
    HolderSpace.compLeftL ((ContinuousLinearMap.id ℝ ℝ).smulRight (coordProj i)) (ux1_h i + ux2_h i)
  let uxx_H : HolderSpace α (SlabE n a b) (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := ∑ i : Fin n, ∑ j : Fin n,
    HolderSpace.compLeftL ((ContinuousLinearMap.id ℝ ℝ).smulRight (coordBilin i j))
      (uxx1_h i j + uxx2_h i j + uxx3_h i j + uxx4_h i j)
  have hux_ev : ∀ p, ux_H p = ∑ i : Fin n, (spDeriv1 χ i (slabSpace p) *
      w (slabSpace p, slabTimeVal p) + χ (slabSpace p) *
      parDeriv [Sum.inl i] w (slabSpace p, slabTimeVal p)) • coordProj i := fun p ↦ by
    simp [ux_H, HolderSpace.compLeftL_apply, hux1, hux2, parDeriv, add_smul]
  have huxx_ev : ∀ p, uxx_H p = ∑ i : Fin n, ∑ j : Fin n,
      (spDeriv2 χ i j (slabSpace p) * w (slabSpace p, slabTimeVal p) +
        spDeriv1 χ i (slabSpace p) * parDeriv [Sum.inl j] w (slabSpace p, slabTimeVal p) +
        spDeriv1 χ j (slabSpace p) * parDeriv [Sum.inl i] w (slabSpace p, slabTimeVal p) +
        χ (slabSpace p) * parDeriv [Sum.inl i, Sum.inl j] w (slabSpace p, slabTimeVal p)) •
        coordBilin i j := fun p ↦ by
    simp [uxx_H, HolderSpace.compLeftL_apply, huxx1, huxx2, huxx3, huxx4, parDeriv, spDeriv2,
      add_smul]
  have hx : ∀ (t : Icc a b) (x : Rn n),
      HasFDerivAt (fun y ↦ u_h.toBoundedContinuousFunction (ParabolicSpaceTime.slabMk y t))
        (ux_H.toBoundedContinuousFunction (ParabolicSpaceTime.slabMk x t)) x := fun t x ↦ by
    rw [show (fun y ↦ u_h.toBoundedContinuousFunction (ParabolicSpaceTime.slabMk y t)) =
      fun y ↦ χ y * w (y, t.val) from funext fun y ↦ by
        rw [HolderSpace.coe_toBoundedContinuousFunction, hu_h, slabSpace_slabMk,
          slabTimeVal_slabMk]; rfl,
      HolderSpace.coe_toBoundedContinuousFunction, hux_ev, slabSpace_slabMk, slabTimeVal_slabMk]
    by_cases hxW : x ∈ W
    · have hw_x := hasFDerivAt_slice_fst
        ((hw_sm (x, t.val) ⟨hW_sub (subset_closure hxW), hIcc t.property⟩).differentiableAt
            (by simp))
      have hfd_w : fderiv ℝ (fun y ↦ w (y, t.val)) x =
          ∑ i : Fin n, parDeriv [Sum.inl i] w (x, t.val) • coordProj i := by
        conv_lhs => rw [clm_eq_sum_coordProj (fderiv ℝ (fun y ↦ w (y, t.val)) x)]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_x.fderiv]; rfl
      convert (hχ.differentiable (by simp) x).hasFDerivAt.fun_mul
        hw_x.differentiableAt.hasFDerivAt using 1
      rw [hfd_w, clm_eq_sum_coordProj (fderiv ℝ χ x), Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [spDeriv1, smul_smul, add_smul, add_comm, mul_comm]
    · have hnot : x ∉ tsupport χ := fun h ↦ hxW (hχ_tsupp h)
      have hz0 := spDeriv_eq_zero_of_notMem hnot
      simpa [hz0.1, hz0.2.1] using (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun y hy ↦ by simp [hy])
  have hxx : ∀ (t : Icc a b) (x : Rn n),
      HasFDerivAt (fun y ↦ ux_H.toBoundedContinuousFunction (ParabolicSpaceTime.slabMk y t))
        (uxx_H (ParabolicSpaceTime.slabMk x t)) x := fun t x ↦ by
    rw [show (fun y ↦ ux_H.toBoundedContinuousFunction (ParabolicSpaceTime.slabMk y t)) =
      fun y ↦ ∑ j : Fin n, (spDeriv1 χ j y * w (y, t.val) +
        χ y * parDeriv [Sum.inl j] w (y, t.val)) • coordProj j from funext fun y ↦ by
          rw [HolderSpace.coe_toBoundedContinuousFunction, hux_ev, slabSpace_slabMk,
            slabTimeVal_slabMk], huxx_ev, slabSpace_slabMk, slabTimeVal_slabMk]
    by_cases hxW : x ∈ W
    · have hw0 := hw_sm (x, t.val) ⟨hW_sub (subset_closure hxW), hIcc t.property⟩
      have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        ((((spDeriv1_contDiff hχ j).differentiable (by simp) x).hasFDerivAt.fun_mul
          (hasFDerivAt_slice_fst (hw0.differentiableAt (by simp)))).fun_add
          ((hχ.differentiable (by simp) x).hasFDerivAt.fun_mul
            (hasFDerivAt_slice_fst
              ((parDeriv_contDiffAt (l := [Sum.inl j]) hw0).differentiableAt
                (by simp))))).smul_const (coordProj j)
      have hproj : ∀ (k : Fin n) (v : Rn n), (EuclideanSpace.proj k) v = v k := fun _ _ ↦ rfl
      convert hsum using 1; ext v₁ v₂; conv_rhs => rw [euclideanSpace_decomp v₁]
      simp only [coordBilin, coordProj, ContinuousLinearMap.smulRight_apply, _root_.sum_apply,
        _root_.smul_apply, _root_.add_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, map_sum, map_smul, hproj, spDeriv2, spDeriv1, parDeriv,
        dirVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    · have hnot : x ∉ tsupport χ := fun h ↦ hxW (hχ_tsupp h)
      have hz0 := spDeriv_eq_zero_of_notMem hnot
      have hχ0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd0 : ∀ᶠ y in 𝓝 x, fderiv ℝ χ y = 0 :=
        hχ0.eventuallyEq_nhds.mono fun y hy ↦ hy.fderiv_eq.trans (by simp)
      simpa [hz0.1, hz0.2.1, hz0.2.2] using
        (hasFDerivAt_const (0 : Rn n →L[ℝ] ℝ) x).congr_of_eventuallyEq (by
          filter_upwards [hχ0, hfd0] with y hy hfd
          exact Finset.sum_eq_zero fun j _ ↦ by simp [spDeriv1, hy, hfd])
  have ht : ∀ (x : Rn n) (t : Icc a b),
      HasDerivWithinAt (timeExtension hab.le u_h.toBoundedContinuousFunction x)
        (ut_h (ParabolicSpaceTime.slabMk x t)) (Icc a b) t := fun x t ↦ by
    have hcongr : EqOn (timeExtension hab.le u_h.toBoundedContinuousFunction x)
        (fun s ↦ χ x * w (x, s)) (Icc a b) := fun s hs ↦ by
      rw [timeExtension_of_mem hab.le _ x ⟨s, hs⟩, HolderSpace.coe_toBoundedContinuousFunction,
        hu_h, slabSpace_slabMk, slabTimeVal_slabMk]; rfl
    refine HasDerivWithinAt.congr ?_ hcongr (hcongr t.property)
    rw [hut_h, slabSpace_slabMk, slabTimeVal_slabMk]
    by_cases hxW : x ∈ W
    · have hdiff :=
        (hw_sm (x, t.val) ⟨hW_sub (subset_closure hxW), hIcc t.property⟩).differentiableAt
        (by simp)
      exact ((show HasDerivAt (fun s ↦ w (x, s)) (parDeriv [Sum.inr ()] w (x, t.val)) t.val by
        simpa [Function.comp_def, parDeriv, dirVec] using (hdiff.hasFDerivAt.comp t.val
          ((hasFDerivAt_const x t.val).prodMk (hasFDerivAt_id t.val))).hasDerivAt).const_mul
        (χ x)).hasDerivWithinAt
    · simpa [(spDeriv_eq_zero_of_notMem fun h ↦ hxW (hχ_tsupp h)).1] using
        hasDerivWithinAt_const t.val (Icc a b) (0 : ℝ)
  refine ⟨mk u_h.toBoundedContinuousFunction ux_H.toBoundedContinuousFunction uxx_H ut_h hx hxx ht,
    fun p ↦ by rw [valueL_mk]; simpa [parDeriv] using hu_h p,
    fun p i j ↦ by
      rw [spatialSecondFDerivL_mk, huxx_ev]; simp [coordBilin, coordProj, eVec, Finset.sum_ite_eq'],
    fun p ↦ by rw [timeDerivL_mk]; exact hut_h p⟩

private lemma hasParHolder_of_holderSpace_post {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b B : ℝ} {S : Set (Rn n)}
    {h : HolderSpace α (SlabE n a b) Y} {L : Y →L[ℝ] ℝ} {g : Rn n × ℝ → ℝ}
    (hL : ‖L‖ ≤ 1) (hB : ‖h‖ ≤ B)
    (heq : ∀ (x : Rn n) (t : Icc a b), x ∈ S →
        L (h (ParabolicSpaceTime.slabMk x t)) = g (x, t.val)) :
    HasParHolder (α : ℝ) B (S ×ˢ Icc a b) g := by
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · rw [← heq z.1 ⟨z.2, hz.2⟩ hz.1, ← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans ((mul_le_mul hL ((h.norm_apply_le _).trans hB) (norm_nonneg _)
      zero_le_one).trans (by rw [one_mul]))
  · let p₁ : SlabE n a b := ParabolicSpaceTime.slabMk z₁.1 ⟨z₁.2, hz₁.2⟩
    let p₂ : SlabE n a b := ParabolicSpaceTime.slabMk z₂.1 ⟨z₂.2, hz₂.2⟩
    have hhd := holderWith_iff_dist_le.mp h.holderWith_nnnorm p₁ p₂
    rw [dist_eq_norm, dist_slab_eq_parabolicDist, slabSpace_slabMk, slabTimeVal_slabMk,
      slabSpace_slabMk, slabTimeVal_slabMk, coe_nnNorm] at hhd
    rw [← heq z₁.1 ⟨z₁.2, hz₁.2⟩ hz₁.1, ← heq z₂.1 ⟨z₂.2, hz₂.2⟩ hz₂.1, ← map_sub,
      ← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans ((mul_le_mul hL (hhd.trans (mul_le_mul_of_nonneg_right hB
      (Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) _))) (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul]))

private lemma exists_schauder_coeff_ext {W : Set (Rn n)} {Ω_jet K_jet : Set (JetSpace n)}
    {F : PDEFn n} {η : Rn n → ℝ} {α : ℝ≥0} {lam₀ Lam₀ C_A : ℝ}
    (hΩ : IsOpen Ω_jet) (hK_sub : K_jet ⊆ Ω_jet) (hF_sm : ContDiffOn ℝ ∞ (uncurryF F) Ω_jet)
    (hlam₀ : 0 < lam₀) (hlam_le : lam₀ ≤ Lam₀)
    (hparab : ∀ q ∈ K_jet, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hCA0 : 0 ≤ C_A) (hη : ContDiff ℝ ∞ η)
    (hη_ran : Set.range η ⊆ Icc 0 1) (hη_cpt : HasCompactSupport η) (hη_ts : tsupport η ⊆ W) :
    ∃ K_coeff ≥ 0, ∀ (a T : ℝ) (u : Rn n → ℝ → ℝ),
      (∀ z ∈ closure W ×ˢ Icc a T, jetMap u z ∈ K_jet) →
      (∀ i j : Fin n, HasParHolder (α : ℝ) C_A (closure W ×ˢ Icc a T)
        (fun z ↦ fderiv ℝ (uncurryF F) (jetMap u z) (jetEmbR i j))) →
      ∃ a_ext : Fin n → Fin n → HolderSpace α (SlabE n a T) ℝ,
        (∀ i j p, a_ext i j p = η (slabSpace p) *
          fderiv ℝ (uncurryF F) (jetMap u (slabSpace p, slabTimeVal p)) (jetEmbR i j) +
          (1 - η (slabSpace p)) * (lam₀ * (1 : Mat n) i j)) ∧
        (∀ i j, ‖a_ext i j‖ ≤ K_coeff) ∧ IsUniformlyParabolic a_ext lam₀ Lam₀ := by
  obtain ⟨C_η1, hCη10, hη1⟩ := exists_cutoff_mul_holderSpace hα0 hα1 hη hη_cpt hη_ts
  obtain ⟨C_η2, hCη20, hη2⟩ := exists_spatial_cutoff_holderSpace hα0 hα1 hη hη_cpt
  refine ⟨C_η1 * C_A + |lam₀| * (1 + C_η2), by positivity, fun a T u hu_jet hA_par ↦ ?_⟩
  obtain ⟨h_η, hh_η, hh_η_bd⟩ := hη2 a T
  choose h_ηA hh_ηA hh_ηA_bd using fun i j : Fin n ↦ hη1 hCA0 (hA_par i j)
  let a_ext : Fin n → Fin n → HolderSpace α (SlabE n a T) ℝ := fun i j ↦
    h_ηA i j + (lam₀ * (1 : Mat n) i j) • (HolderSpace.const 1 - h_η)
  have ha_val : ∀ i j p, a_ext i j p = η (slabSpace p) *
      fderiv ℝ (uncurryF F) (jetMap u (slabSpace p, slabTimeVal p)) (jetEmbR i j) +
      (1 - η (slabSpace p)) * (lam₀ * (1 : Mat n) i j) := fun i j p ↦ by
    simp [a_ext, hh_ηA, hh_η, HolderSpace.const_apply]; ring
  refine ⟨a_ext, ha_val, fun i j ↦ ?_, ?_⟩
  · have h2 : |lam₀ * (1 : Mat n) i j| ≤ |lam₀| := by
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have h3 : ‖HolderSpace.const (α := α) (X := SlabE n a T) (1 : ℝ) - h_η‖ ≤ 1 + C_η2 :=
      (norm_sub_le _ _).trans
        (add_le_add ((HolderSpace.norm_const_le (1 : ℝ)).trans (by simp)) hh_η_bd)
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (hh_ηA_bd i j) (mul_le_mul h2 h3 (norm_nonneg _) (abs_nonneg _)))
  · rw [isUniformlyParabolic_iff]; refine ⟨hlam₀, fun p ξ ↦ ?_⟩
    have hid_sum : ∑ i : Fin n, ∑ j : Fin n, (lam₀ * (1 : Mat n) i j) * ξ i * ξ j =
        lam₀ * ‖ξ‖ ^ 2 := by
      rw [show ‖ξ‖ ^ 2 = ∑ i : Fin n, ξ i ^ 2 by
        simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq ξ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [Matrix.one_apply, mul_ite, Finset.sum_ite_eq, sq]; ring
    have hql : lam₀ * ‖ξ‖ ^ 2 ≤ Lam₀ * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hlam_le (sq_nonneg _)
    rw [show (Matrix.of fun i j ↦ a_ext i j p).toQuadraticForm' ξ =
      ∑ i : Fin n, ∑ j : Fin n, a_ext i j p * ξ i * ξ j by
        simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
          mul_left_comm, mul_comm]]
    by_cases hxW : slabSpace p ∈ W
    · have hq : jetMap u (slabSpace p, slabTimeVal p) ∈ K_jet :=
        hu_jet _ ⟨subset_closure hxW, slabTimeVal_mem p⟩
      have hp_mat := (isUniformlyParabolicMatrix_iff.mp (hparab _ hq)).2.2.2 ξ
      dsimp only [jetMap] at hp_mat
      have hF_diff := (hF_sm.contDiffAt (hΩ.mem_nhds (hK_sub hq))).differentiableAt (by simp)
      have hsum_split : ∑ i : Fin n, ∑ j : Fin n, a_ext i j p * ξ i * ξ j =
          η (slabSpace p) * (∑ i : Fin n, ∑ j : Fin n,
            matrixPartialDeriv (F (slabSpace p) (slabTimeVal p) (u (slabSpace p) (slabTimeVal p))
              (gradient (fun y ↦ u y (slabTimeVal p)) (slabSpace p)))
              (hessianMatrix (fun y ↦ u y (slabTimeVal p)) (slabSpace p)) i j * ξ i * ξ j) +
          (1 - η (slabSpace p)) * (lam₀ * ‖ξ‖ ^ 2) := by
        rw [← hid_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ha_val, show fderiv ℝ (uncurryF F) (jetMap u (slabSpace p, slabTimeVal p))
          (jetEmbR i j) = _ from (matrixPartialDeriv_eq_fderiv_jetEmbR hF_diff i j).symm]; ring
      have hη_mem := hη_ran (Set.mem_range_self (slabSpace p))
      rw [hsum_split]; constructor <;> nlinarith [hη_mem.1, hη_mem.2, hp_mat.1, hp_mat.2, hql]
    · have hη0 : η (slabSpace p) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxW (hη_ts h)
      rw [show ∑ i : Fin n, ∑ j : Fin n, a_ext i j p * ξ i * ξ j = lam₀ * ‖ξ‖ ^ 2 by
        rw [← hid_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [ha_val, hη0]; ring]
      exact ⟨le_rfl, hql⟩

/-- One-step interior parabolic Schauder estimate for a differentiated nonlinear parabolic PDE:
given `C^{0,β}` bounds on all derivatives of weight `≤ k` on `closure W × [a, T]` and a nonempty
direction list `l` of weight `k - 1`, the derivatives `∂_t ∂^l u` and `∂_i ∂_j ∂^l u` satisfy
uniform `C^{0,β}` bounds on `closure W' × [a + τ, T]`. -/
theorem exists_schauder_step {U W W' : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ β τ C_k : ℝ} {k : ℕ}
    (hU : IsOpen U) (hW : IsOpen W) (hW_cpt : IsCompact (closure W)) (hW_sub : closure W ⊆ U)
    (hW'_sub : closure W' ⊆ W) (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet)
    (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hlam₀ : 0 < lam₀) (hlam_le : lam₀ ≤ Lam₀)
    (hparab : ∀ q ∈ K_jet, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2))
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hk : 2 ≤ k) (hCk : 0 ≤ C_k) (l : List (ParDir n)) (hl : l ≠ []) (hwl : parWeight l = k - 1) :
    ∃ B ≥ 0, ∀ (t₀ T a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ), t₀ < a → a + τ < T →
      (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ z ∈ U ×ˢ Ioc t₀ T, jetMap u z ∈ K_jet) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
        F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ l' : List (ParDir n), parWeight l' ≤ k →
        HasParHolder β C_k (closure W ×ˢ Icc a T) (parDeriv l' (uncurry u))) →
      HasParHolder β B (closure W' ×ˢ Icc (a + τ) T) (parDeriv (Sum.inr () :: l) (uncurry u)) ∧
      ∀ i j : Fin n, HasParHolder β B (closure W' ×ˢ Icc (a + τ) T)
        (parDeriv (Sum.inl i :: Sum.inl j :: l) (uncurry u)) := by
  let α : ℝ≥0 := ⟨β, hβ0.le⟩; have hα0 : 0 < α := hβ0; have hα1 : α < 1 := hβ1
  obtain ⟨χ, hχ, hχ_ran, hχ_one, hχ_cpt, hχ_ts⟩ := (hW_cpt.of_isClosed_subset isClosed_closure
    (hW'_sub.trans subset_closure)).exists_contDiff_cutoff hW hW'_sub
  obtain ⟨η, hη, hη_ran, hη_one, hη_cpt, hη_ts⟩ := hχ_cpt.exists_contDiff_cutoff hW hχ_ts
  obtain ⟨R, hR_je, hR_pde⟩ := exists_differentiated_pde hU hΩ hF_sm l hl
  obtain ⟨C_R, hCR0, hCR⟩ := (hR_je.mono (by omega : parWeight l + 1 ≤ k)).exists_hasParHolder
    hΩ hK_jet hK_sub hβ0 hβ1 hk hCk
  choose C_A_ij hCA0_ij hCA_ij using fun i j : Fin n ↦
    exists_hasParHolder_comp_jetMap (C_base := C_k) hΩ hK_jet hK_sub
      (contDiffOn_fderiv_const hΩ hF_sm (jetEmbR i j)) hβ0 hβ1
  let C_A : ℝ := ∑ i : Fin n, ∑ j : Fin n, C_A_ij i j
  have hCA0 : 0 ≤ C_A := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCA0_ij i j
  have hCA_le : ∀ i j, C_A_ij i j ≤ C_A := fun i j ↦
    (Finset.single_le_sum (fun b _ ↦ hCA0_ij i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hCA0_ij a b) (Finset.mem_univ i))
  obtain ⟨K_coeff, hKc0, hcoeff⟩ := exists_schauder_coeff_ext hΩ hK_sub hF_sm hlam₀ hlam_le hparab
    hα0 hα1.le hCA0 hη hη_ran hη_cpt hη_ts
  obtain ⟨C_χ0, hCχ0, hχ0⟩ := exists_cutoff_mul_holderSpace hα0 hα1.le hχ hχ_cpt hχ_ts
  choose C_χ1_i hCχ10_i hχ1_i using fun i : Fin n ↦
    exists_cutoff_mul_holderSpace hα0 hα1.le (spDeriv1_contDiff hχ i)
      (spDeriv1_hasCompactSupport hχ_cpt i) ((spDeriv1_tsupport i).trans hχ_ts)
  choose C_χ2_ij hCχ20_ij hχ2_ij using fun i j : Fin n ↦
    exists_cutoff_mul_holderSpace hα0 hα1.le (spDeriv1_contDiff (spDeriv1_contDiff hχ j) i)
      (spDeriv1_hasCompactSupport (spDeriv1_hasCompactSupport hχ_cpt j) i)
      (((spDeriv1_tsupport i).trans (spDeriv1_tsupport j)).trans hχ_ts)
  obtain ⟨C_sch, hCsch0, hsch⟩ :=
    exists_norm_restrictL_le_euclideanParabolicOperatorL_add_rpow_mul_norm_valueL
      (ι := Fin n) hα0 hα1 (Lam := Lam₀) hlam₀ hKc0
  let C_rhs : ℝ := C_χ0 * C_R + ∑ i : Fin n, ∑ j : Fin n,
    (C_χ2_ij i j * (2 * C_A * C_k) + C_χ1_i i * (2 * C_A * C_k) + C_χ1_i j * (2 * C_A * C_k))
  let B : ℝ := C_sch * (C_rhs + τ ^ (-((2 + β) / (1 - β))) * C_k)
  have hCrhs0 : 0 ≤ C_rhs := add_nonneg (mul_nonneg hCχ0 hCR0) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ by
      have := hCχ20_ij i j; have := hCχ10_i i; have := hCχ10_i j; positivity)
  refine ⟨B, by positivity, fun t₀ T a u ht₀a haτT hu_sm hu_jet hu_pde hbd ↦ ?_⟩
  have haT : a < T := by linarith
  have hIcc : Icc a T ⊆ Ioc t₀ T := fun t ht ↦ ⟨ht₀a.trans_le ht.1, ht.2⟩
  have hS_sub : closure W ×ˢ Icc a T ⊆ U ×ˢ Ioc t₀ T := prod_mono hW_sub hIcc
  have hA_par : ∀ i j, HasParHolder β C_A (closure W ×ˢ Icc a T)
      (fun z ↦ fderiv ℝ (uncurryF F) (jetMap u z) (jetEmbR i j)) := fun i j ↦
    (hCA_ij i j _ u (fun z hz ↦ hu_sm z (hS_sub hz)) (fun z hz ↦ hu_jet z (hS_sub hz))
      fun l' hl' ↦ hbd l' (hl'.trans hk)).mono_const (hCA_le i j)
  obtain ⟨a_ext, ha_ext_val, ha_ext_norm, ha_parab⟩ :=
    hcoeff a T u (fun z hz ↦ hu_jet z (hS_sub hz)) hA_par
  obtain ⟨v, hv_val, hv_hess, hv_t⟩ := liftCutoffToParabolicC2 (α := α) hα0 hα1.le hW_cpt hW_sub
    hχ hχ_cpt hχ_ts haT hIcc fun z hz ↦ parDeriv_contDiffAt (hu_sm z hz)
  obtain ⟨h_χR, hh_χR, hh_χR_bd⟩ := hχ0 hCR0 (hCR _ u (fun z hz ↦ hu_sm z (hS_sub hz))
    (fun z hz ↦ hu_jet z (hS_sub hz)) hbd)
  choose h_t2 hh_t2 hh_t2_bd using fun i j : Fin n ↦
    hχ2_ij i j (by positivity) ((hA_par i j).mul hCA0 hCk (hbd l (by omega)))
  choose h_t1a hh_t1a hh_t1a_bd using fun i j : Fin n ↦
    hχ1_i i (by positivity) ((hA_par i j).mul hCA0 hCk
      (hbd (Sum.inl j :: l) (by change 1 + parWeight l ≤ k; omega)))
  choose h_t1b hh_t1b hh_t1b_bd using fun i j : Fin n ↦
    hχ1_i j (by positivity) ((hA_par i j).mul hCA0 hCk
      (hbd (Sum.inl i :: l) (by change 1 + parWeight l ≤ k; omega)))
  have hop_eq : euclideanParabolicOperatorL hα1.le a_ext 0 0 v =
      h_χR - ∑ i : Fin n, ∑ j : Fin n, (h_t2 i j + h_t1a i j + h_t1b i j) := by
    ext p; rw [euclideanParabolicOperatorL_apply]
    simp only [Pi.zero_apply, HolderSpace.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      HolderSpace.sub_apply, HolderSpace.sum_apply, HolderSpace.add_apply, hv_t, hv_hess, hh_χR,
      hh_t2, hh_t1a, hh_t1b]
    by_cases hxp : slabSpace p ∈ tsupport χ
    · have hz : (slabSpace p, slabTimeVal p) ∈ U ×ˢ Ioc t₀ T :=
        hS_sub ⟨subset_closure (hχ_ts hxp), slabTimeVal_mem p⟩
      have ha_p : ∀ i j, a_ext i j p = fderiv ℝ (uncurryF F)
          (jetMap u (slabSpace p, slabTimeVal p)) (jetEmbR i j) := fun i j ↦ by
        rw [ha_ext_val, show η (slabSpace p) = 1 from interior_subset (hη_one hxp)]; ring
      have hpde := hR_pde t₀ T u (ht₀a.trans haT) hu_sm (fun z hz ↦ hK_sub (hu_jet z hz))
        hu_pde _ hz
      simp_rw [ha_p]
      let z := (slabSpace p, slabTimeVal p); let A := fun i j ↦ fderiv ℝ (uncurryF F)
        (jetMap u z) (jetEmbR i j)
      change χ (slabSpace p) * parDeriv (Sum.inr () :: l) (uncurry u) z -
        ∑ i, ∑ j, A i j * (spDeriv2 χ i j (slabSpace p) * parDeriv l (uncurry u) z +
          spDeriv1 χ i (slabSpace p) * parDeriv (Sum.inl j :: l) (uncurry u) z +
          spDeriv1 χ j (slabSpace p) * parDeriv (Sum.inl i :: l) (uncurry u) z +
          χ (slabSpace p) * parDeriv (Sum.inl i :: Sum.inl j :: l) (uncurry u) z) = _
      rw [hpde, mul_add, Finset.mul_sum]
      have hterm : ∀ i j, A i j * (spDeriv2 χ i j (slabSpace p) * parDeriv l (uncurry u) z +
          spDeriv1 χ i (slabSpace p) * parDeriv (Sum.inl j :: l) (uncurry u) z +
          spDeriv1 χ j (slabSpace p) * parDeriv (Sum.inl i :: l) (uncurry u) z +
          χ (slabSpace p) * parDeriv (Sum.inl i :: Sum.inl j :: l) (uncurry u) z) =
          (spDeriv1 (spDeriv1 χ j) i (slabSpace p) * (A i j * parDeriv l (uncurry u) z) +
           spDeriv1 χ i (slabSpace p) * (A i j * parDeriv (Sum.inl j :: l) (uncurry u) z) +
           spDeriv1 χ j (slabSpace p) * (A i j * parDeriv (Sum.inl i :: l) (uncurry u) z)) +
          χ (slabSpace p) * (A i j * parDeriv (Sum.inl i :: Sum.inl j :: l) (uncurry u) z) :=
        fun i j ↦ by simp only [spDeriv2]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]; ring
    · have hz0 := spDeriv_eq_zero_of_notMem hxp
      have h3 : ∀ i j, spDeriv1 (spDeriv1 χ j) i (slabSpace p) = 0 := hz0.2.2
      simp [spDeriv2, hz0.1, hz0.2.1, h3]
  have hop_norm : ‖euclideanParabolicOperatorL hα1.le a_ext 0 0 v‖ ≤ C_rhs := by
    rw [hop_eq]
    exact ((norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))))).trans
      (add_le_add hh_χR_bd (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        add_le_add (add_le_add (hh_t2_bd i j) (hh_t1a_bd i j)) (hh_t1b_bd i j)))
  have hval_norm : ‖valueL v‖ ≤ C_k := by
    rw [BoundedContinuousFunction.norm_le hCk]; intro p; rw [hv_val, Real.norm_eq_abs, abs_mul]
    by_cases hxW : slabSpace p ∈ W
    · have hχ_mem := hχ_ran (Set.mem_range_self (slabSpace p))
      have hχ1 : |χ (slabSpace p)| ≤ 1 := abs_le.mpr ⟨by linarith [hχ_mem.1], hχ_mem.2⟩
      have hw_bd := (hbd l (by omega)).1 (slabSpace p, slabTimeVal p)
        ⟨subset_closure hxW, slabTimeVal_mem p⟩
      nlinarith [abs_nonneg (parDeriv l (uncurry u) (slabSpace p, slabTimeVal p))]
    · simp [(spDeriv_eq_zero_of_notMem fun h ↦ hxW (hχ_ts h)).1, hCk]
  let w_r := restrictL (le_add_of_nonneg_right hτ0.le) le_rfl haτT v
  have hsch_v := hsch hτ0 hτ1 haτT (ht := haT) a_ext 0 0 ha_parab ha_ext_norm
    (fun _ ↦ by simpa using hKc0) (by simpa using hKc0) v
  rw [norm_eq] at hsch_v
  have hB_rhs : C_sch * (‖euclideanParabolicOperatorL hα1.le a_ext 0 0 v‖ +
      τ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) * ‖valueL v‖) ≤ B :=
    mul_le_mul_of_nonneg_left (add_le_add hop_norm
      (mul_le_mul_of_nonneg_left hval_norm (Real.rpow_nonneg hτ0.le _))) hCsch0.le
  have hsum_le := hsch_v.trans hB_rhs
  have ht_le : ‖timeDerivL w_r‖ ≤ B :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hsum_le)
  have hxx_le : ‖spatialSecondFDerivL w_r‖ ≤ B :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hsum_le)
  refine ⟨hasParHolder_of_holderSpace_post (L := ContinuousLinearMap.id ℝ ℝ)
      ContinuousLinearMap.norm_id_le ht_le fun x t hx ↦ ?_,
    fun i j ↦ hasParHolder_of_holderSpace_post
      (L := (ContinuousLinearMap.apply ℝ ℝ (eVec j)).comp (ContinuousLinearMap.apply ℝ _ (eVec i)))
      ?_ hxx_le fun x t hx ↦ ?_⟩
  · dsimp only [w_r]
    rw [ContinuousLinearMap.id_apply, timeDerivL_restrictL, hv_t,
      ParabolicSpaceTime.inclusion_slabMk, slabSpace_slabMk, slabTimeVal_slabMk,
      show χ x = 1 from interior_subset (hχ_one hx)]; simp [parDeriv]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H ↦ ?_
    have hei : ‖eVec i‖ = 1 := by simp [eVec, PiLp.norm_single]
    have hej : ‖eVec j‖ = 1 := by simp [eVec, PiLp.norm_single]
    exact ((H _).le_opNorm _).trans (by
      rw [hej, mul_one]; exact (H.le_opNorm _).trans (by rw [hei]; ring_nf; rfl))
  · dsimp only [w_r]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.apply_apply, spatialSecondFDerivL_restrictL, hv_hess,
      ParabolicSpaceTime.inclusion_slabMk, slabSpace_slabMk, slabTimeVal_slabMk,
      show χ x = 1 from interior_subset (hχ_one hx)]
    have hz1 := spDeriv_eq_zero_of_const_one (hχ_one hx); simp [hz1.1, hz1.2, parDeriv]

end OneStepSchauder

end PaperLib.Analysis.PDE.EvansKrylov
end
