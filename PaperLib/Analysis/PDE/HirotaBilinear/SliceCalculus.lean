/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Directional and Coordinate Slice Calculus

Reusable finite-order affine slice differentiation (`lineDeriv ℝ`), iterated directional slice
derivatives (`iterSliceDeriv`), coordinate slice derivatives (`coordSliceDeriv`) on `ℝ^d`,
pointwise slice algebra and logarithmic rules, planar `C^k` Schwarz–Clairaut symmetry, affine
chain rules, and Fréchet–`TauCeti.coordinateDeriv` bridges on open and global `C^k` domains.

## Main declarations

* `HirotaBilinear.iterSliceDeriv`, `HirotaBilinear.coordSliceDeriv`, `HirotaBilinear.planarSlice`:
  iterated directional slice derivative, Euclidean coordinate slice derivative, and 2D affine slice.
* `HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt`,
  `HirotaBilinear.lineDeriv_const_smul_of_lineDifferentiableAt`,
  `HirotaBilinear.lineDeriv_eq_zero_of_const_along`,
  `HirotaBilinear.lineDeriv_mul_of_lineDifferentiableAt`,
  `HirotaBilinear.lineDeriv_div_of_lineDifferentiableAt`,
  `HirotaBilinear.lineDeriv_log_comp_of_lineDifferentiableAt`,
  `HirotaBilinear.lineDeriv_comp_affine`, `HirotaBilinear.iterSliceDeriv_comp_affine`:
  pointwise slice calculus laws and continuous affine chain rules.
* `HirotaBilinear.iterSliceDeriv_comm_twoDir`, `List.Perm.iterSliceDeriv_twoDir`,
  `List.Perm.iterSliceDeriv_eq_of_contDiffOn`,
  `HirotaBilinear.iterSliceDeriv_eq_iteratedFDeriv_of_contDiffOn`,
  `List.Perm.iterSliceDeriv_eq_of_contDiff`,
  `HirotaBilinear.iterSliceDeriv_eq_iteratedFDeriv`,
  `HirotaBilinear.coordSliceDeriv_eq_iteratedFDeriv`,
  `HirotaBilinear.coordSliceDeriv_eq_coordinateDeriv`:
  planar and open-set Schwarz symmetry plus Fréchet derivative identification.

## References

* Wen-Hui Zhu, Jian-Guo Liu, *Stripe solitons and lump solutions to a generalized (3 +
  1)-dimensional B-type Kadomtsev-Petviashvili equation with variable coefficients in fluid
  dynamics*, arXiv:1911.07230 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace HirotaBilinear

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Iterated Directional and Coordinate Slice Derivatives -/

section SliceCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Iterated directional slice derivative along a finite list `L = [v₁, …, vₖ]` of directions
in `E`, differentiating along `v₁` first (`iterSliceDeriv [v₁, v₂] f = D_{v₂}(D_{v₁} f)`). -/
def iterSliceDeriv : List E → (E → F) → E → F
  | [], f, p => f p
  | v :: L, f, p => iterSliceDeriv L (fun q ↦ lineDeriv ℝ f q v) p

theorem iterSliceDeriv_def (L : List E) (f : E → F) (p : E) :
    iterSliceDeriv L f p = match L with
      | [] => f p
      | v :: L' => iterSliceDeriv L' (fun q ↦ lineDeriv ℝ f q v) p := by
  cases L <;> rfl

@[simp, grind =]
theorem iterSliceDeriv_nil (f : E → F) (p : E) : iterSliceDeriv [] f p = f p := rfl

theorem iterSliceDeriv_cons (v : E) (L : List E) (f : E → F) (p : E) :
    iterSliceDeriv (v :: L) f p = iterSliceDeriv L (fun q ↦ lineDeriv ℝ f q v) p := rfl

@[simp, grind =]
theorem iterSliceDeriv_singleton (v : E) (f : E → F) (p : E) :
    iterSliceDeriv [v] f p = lineDeriv ℝ f p v := rfl

/-- Concatenating two direction lists differentiates along the first list then the second. -/
theorem iterSliceDeriv_append (L₁ L₂ : List E) (f : E → F) (p : E) :
    iterSliceDeriv (L₁ ++ L₂) f p = iterSliceDeriv L₂ (iterSliceDeriv L₁ f) p := by
  induction L₁ generalizing f with
  | nil => rfl
  | cons v L₁ ih => exact ih (fun q ↦ lineDeriv ℝ f q v)

/-- Appending a trailing direction takes the outer line derivative along that direction. -/
theorem iterSliceDeriv_concat (L : List E) (v : E) (f : E → F) (p : E) :
    iterSliceDeriv (L ++ [v]) f p = lineDeriv ℝ (iterSliceDeriv L f) p v := by
  rw [iterSliceDeriv_append, iterSliceDeriv_singleton]

@[simp]
theorem iterSliceDeriv_zero (L : List E) (p : E) :
    iterSliceDeriv L (0 : E → F) p = 0 := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    have h0 : (fun q : E ↦ lineDeriv ℝ (0 : E → F) q v) = 0 := by
      ext q; simp [lineDeriv, deriv_const]
    rw [iterSliceDeriv_cons, h0, ih]

@[simp]
theorem iterSliceDeriv_const (L : List E) (c : F) (p : E) :
    iterSliceDeriv L (fun _ ↦ c) p = if L = [] then c else 0 := by
  cases L with
  | nil => simp
  | cons v L =>
    have h0 : (fun q : E ↦ lineDeriv ℝ (fun _ ↦ c) q v) = (0 : E → F) := by
      ext q; simp [lineDeriv, deriv_const]
    simp [iterSliceDeriv_cons, h0]

/-- Congruence of `iterSliceDeriv` for maps agreeing on a neighborhood of `p`. -/
theorem _root_.Filter.EventuallyEq.iterSliceDeriv_eq {f g : E → F} {p : E} (h : f =ᶠ[𝓝 p] g)
    (L : List E) : iterSliceDeriv L f =ᶠ[𝓝 p] iterSliceDeriv L g := by
  induction L generalizing f g with
  | nil => exact h
  | cons v L ih =>
    apply ih
    filter_upwards [h.eventuallyEq_nhds] with q hq
    exact hq.lineDeriv_eq

/-- Chain rule for `lineDeriv` under precomposition with an affine map `y ↦ q + A y` where
`A : E →L[ℝ] G`. -/
theorem lineDeriv_comp_affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] G) (q : G) (f : G → F) (x v : E) :
    lineDeriv ℝ (fun y ↦ f (q + A y)) x v = lineDeriv ℝ f (q + A x) (A v) := by
  simp only [lineDeriv, A.map_add, A.map_smul, add_assoc]

/-- Chain rule for `iterSliceDeriv` under precomposition with an affine map `y ↦ q + A y`. -/
theorem iterSliceDeriv_comp_affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] G) (q : G) (L : List E) (f : G → F) (x : E) :
    iterSliceDeriv L (fun y ↦ f (q + A y)) x = iterSliceDeriv (L.map A) f (q + A x) := by
  induction L generalizing f with
  | nil => simp
  | cons v L ih =>
    simp only [iterSliceDeriv_cons, List.map_cons]
    have hfn : (fun y ↦ lineDeriv ℝ (fun r ↦ f (q + A r)) y v) =
        fun y ↦ lineDeriv ℝ f (q + A y) (A v) :=
      funext fun y ↦ lineDeriv_comp_affine A q f y v
    rw [hfn]
    exact ih (fun z ↦ lineDeriv ℝ f z (A v))

/-- Coordinate slice derivative along index list `α` on `EuclideanSpace ℝ (Fin d)`. -/
def coordSliceDeriv {d : ℕ} (α : List (Fin d)) (f : EuclideanSpace ℝ (Fin d) → F)
    (p : EuclideanSpace ℝ (Fin d)) : F :=
  iterSliceDeriv (α.map (EuclideanSpace.single · (1 : ℝ))) f p

theorem coordSliceDeriv_def {d : ℕ} (α : List (Fin d)) (f : EuclideanSpace ℝ (Fin d) → F)
    (p : EuclideanSpace ℝ (Fin d)) :
    coordSliceDeriv α f p = iterSliceDeriv (α.map (EuclideanSpace.single · (1 : ℝ))) f p := rfl

@[simp, grind =]
theorem coordSliceDeriv_nil {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → F)
    (p : EuclideanSpace ℝ (Fin d)) :
    coordSliceDeriv ([] : List (Fin d)) f p = f p := rfl

theorem coordSliceDeriv_cons {d : ℕ} (i : Fin d) (α : List (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → F) (p : EuclideanSpace ℝ (Fin d)) :
    coordSliceDeriv (i :: α) f p =
      coordSliceDeriv α (fun q ↦ lineDeriv ℝ f q (EuclideanSpace.single i 1)) p := rfl

@[simp, grind =]
theorem coordSliceDeriv_singleton {d : ℕ} (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) (p : EuclideanSpace ℝ (Fin d)) :
    coordSliceDeriv [i] f p = lineDeriv ℝ f p (EuclideanSpace.single i 1) := rfl

theorem coordSliceDeriv_append {d : ℕ} (α β : List (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → F) (p : EuclideanSpace ℝ (Fin d)) :
    coordSliceDeriv (α ++ β) f p = coordSliceDeriv β (coordSliceDeriv α f) p := by
  rw [coordSliceDeriv_def, List.map_append, iterSliceDeriv_append]
  rfl

@[simp]
theorem coordSliceDeriv_zero {d : ℕ} (α : List (Fin d)) (p : EuclideanSpace ℝ (Fin d)) :
    coordSliceDeriv α (0 : EuclideanSpace ℝ (Fin d) → F) p = 0 := by
  simp [coordSliceDeriv_def]

@[simp]
theorem coordSliceDeriv_const {d : ℕ} (α : List (Fin d)) (c : F)
    (p : EuclideanSpace ℝ (Fin d)) :
    coordSliceDeriv α (fun _ ↦ c) p = if α = [] then c else 0 := by
  cases α <;> simp [coordSliceDeriv_def]

/-! ### 2. Pointwise Line-Derivative Calculus Laws -/

/-- Additivity of `lineDeriv` at a common line-differentiable point. -/
theorem lineDeriv_add_of_lineDifferentiableAt {f g : E → F} {p v : E}
    (hf : LineDifferentiableAt ℝ f p v) (hg : LineDifferentiableAt ℝ g p v) :
    lineDeriv ℝ (fun q ↦ f q + g q) p v = lineDeriv ℝ f p v + lineDeriv ℝ g p v :=
  (hf.hasLineDerivAt.add hg.hasLineDerivAt).deriv

/-- Scalar homogeneity of `lineDeriv` at a line-differentiable point. -/
theorem lineDeriv_const_smul_of_lineDifferentiableAt {f : E → F} {p v : E} (c : ℝ)
    (hf : LineDifferentiableAt ℝ f p v) :
    lineDeriv ℝ (fun q ↦ c • f q) p v = c • lineDeriv ℝ f p v :=
  (hf.hasLineDerivAt.const_smul c).deriv

/-- Vanishing of `lineDeriv` when `f` is constant along the affine line `p + ℝ v`. -/
theorem lineDeriv_eq_zero_of_const_along {f : E → F} {p v : E}
    (hf : ∀ t : ℝ, f (p + t • v) = f p) :
    lineDeriv ℝ f p v = 0 := by
  rw [lineDeriv, show (fun t : ℝ ↦ f (p + t • v)) = fun _ ↦ f p from funext hf, deriv_const]

/-- Product rule for scalar `lineDeriv` at a common line-differentiable point. -/
theorem lineDeriv_mul_of_lineDifferentiableAt {f g : E → ℝ} {p v : E}
    (hf : LineDifferentiableAt ℝ f p v) (hg : LineDifferentiableAt ℝ g p v) :
    lineDeriv ℝ (fun q ↦ f q * g q) p v =
      lineDeriv ℝ f p v * g p + f p * lineDeriv ℝ g p v := by
  simpa [lineDeriv] using deriv_fun_mul (𝕜 := ℝ) hf hg

/-- Quotient rule for scalar `lineDeriv` when `g p ≠ 0`. -/
theorem lineDeriv_div_of_lineDifferentiableAt {f g : E → ℝ} {p v : E}
    (hf : LineDifferentiableAt ℝ f p v) (hg : LineDifferentiableAt ℝ g p v) (hg0 : g p ≠ 0) :
    lineDeriv ℝ (fun q ↦ f q / g q) p v =
      (lineDeriv ℝ f p v * g p - f p * lineDeriv ℝ g p v) / (g p) ^ 2 := by
  simpa [lineDeriv] using deriv_fun_div (𝕜 := ℝ) hf hg (by simpa using hg0)

/-- Logarithmic derivative along a line for `ξ` positive and line-differentiable at `p`. -/
theorem lineDeriv_log_comp_of_lineDifferentiableAt {ξ : E → ℝ} {p v : E}
    (hξ : LineDifferentiableAt ℝ ξ p v) (hξp : 0 < ξ p) :
    LineDifferentiableAt ℝ (fun q ↦ Real.log (ξ q)) p v ∧
      lineDeriv ℝ (fun q ↦ Real.log (ξ q)) p v = lineDeriv ℝ ξ p v / ξ p := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.log (ξ (p + t • v)))
      (lineDeriv ℝ ξ p v / ξ (p + (0 : ℝ) • v)) 0 :=
    hξ.hasLineDerivAt.log (by simpa using hξp.ne')
  have hd' : HasDerivAt (fun t : ℝ ↦ Real.log (ξ (p + t • v)))
      (lineDeriv ℝ ξ p v / ξ p) 0 := by simpa using hd
  exact ⟨hd'.differentiableAt, hd'.deriv⟩

/-! ### 3. Fréchet Coordinate Bridge and Open-Set Schwarz Symmetry -/

private lemma lineDeriv_eq_fderiv_of_contDiffOn {f : E → F} {s : Set E} (hs : IsOpen s)
    {n : WithTop ℕ∞} (hn : (1 : ℕ∞ω) ≤ n) (hf : ContDiffOn ℝ n f s) (v : E) :
    EqOn (fun q ↦ lineDeriv ℝ f q v) (fun q ↦ fderiv ℝ f q v) s := fun _ hq ↦
  ((hf.differentiableOn (ne_of_gt (lt_of_lt_of_le (by norm_num) hn))) _ hq).differentiableAt
    (hs.mem_nhds hq) |>.lineDeriv_eq_fderiv

private lemma iterSliceDeriv_eq_iteratedFDerivAlong_reverse {f : E → F} {s : Set E} (hs : IsOpen s)
    (L : List E) (hf : ContDiffOn ℝ L.length f s) {p : E} (hp : p ∈ s) :
    iterSliceDeriv L f p = TauCeti.iteratedFDerivAlong ℝ L.reverse f p := by
  induction L generalizing f with
  | nil => simp
  | cons v L ih =>
    have hL1 : (L.length : ℕ∞ω) + 1 ≤ ((v :: L).length : ℕ∞ω) := by
      simp only [List.length_cons]; norm_cast
    have h1 : (1 : ℕ∞ω) ≤ ((v :: L).length : ℕ∞ω) := by
      simp only [List.length_cons]; norm_cast; omega
    have hf1 : ContDiffOn ℝ L.length (fun q ↦ fderiv ℝ f q v) s :=
      (hf.fderiv_of_isOpen hs (m := L.length) hL1).clm_apply contDiffOn_const
    have heq : (fun q ↦ lineDeriv ℝ f q v) =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q v := by
      filter_upwards [hs.mem_nhds hp] with q hq
      exact lineDeriv_eq_fderiv_of_contDiffOn hs h1 hf v hq
    rw [iterSliceDeriv_cons, (heq.iterSliceDeriv_eq L).eq_of_nhds, ih hf1,
      List.reverse_cons, TauCeti.iteratedFDerivAlong_append]
    congr 1; ext q; simp

private lemma iteratedFDerivAlong_swap_of_contDiffOn {f : E → F} {s : Set E} (hs : IsOpen s)
    {n : ℕ∞ω} (hf : ContDiffOn ℝ n f s) (v w : E) (vs : List E)
    (hvs : (v :: w :: vs).length ≤ n) {p : E} (hp : p ∈ s) :
    TauCeti.iteratedFDerivAlong ℝ (v :: w :: vs) f p =
      TauCeti.iteratedFDerivAlong ℝ (w :: v :: vs) f p := by
  have h2 : ContDiffOn ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs f) s :=
    hf.iteratedFDerivAlong hs vs
      (le_of_eq_of_le (by simp only [List.length_cons]; push_cast; ring) hvs)
  have hd : DifferentiableAt ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f)) p :=
    ((h2.contDiffAt (hs.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hfn : ∀ a b : E, TauCeti.iteratedFDerivAlong ℝ (a :: b :: vs) f p =
      fderiv ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f)) p a b := fun a b ↦ by
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
      fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  rw [hfn v w, hfn w v]
  exact ((h2.contDiffAt (hs.mem_nhds hp)).isSymmSndFDerivAt (by simp)) v w

private lemma perm_iteratedFDerivAlong_of_contDiffOn {vs ws : List E} (h : vs.Perm ws)
    {f : E → F} {s : Set E} (hs : IsOpen s) {n : ℕ∞ω} (hf : ContDiffOn ℝ n f s)
    (hvs : vs.length ≤ n) {p : E} (hp : p ∈ s) :
    TauCeti.iteratedFDerivAlong ℝ vs f p = TauCeti.iteratedFDerivAlong ℝ ws f p := by
  induction h generalizing p with
  | nil => rfl
  | @cons v l₁ l₂ _ ih =>
    have heq : TauCeti.iteratedFDerivAlong ℝ l₁ f =ᶠ[𝓝 p]
        TauCeti.iteratedFDerivAlong ℝ l₂ f := by
      filter_upwards [hs.mem_nhds hp] with q hq
      exact ih (le_trans (by exact_mod_cast Nat.le_succ _) hvs) hq
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      heq.fderiv_eq]
  | swap v w l => exact iteratedFDerivAlong_swap_of_contDiffOn hs hf w v l hvs hp
  | trans h₁₂ _ ih₁ ih₂ => exact (ih₁ hvs hp).trans (ih₂ (h₁₂.length_eq ▸ hvs) hp)

private lemma iteratedFDerivAlong_ofFn_of_contDiffOn {f : E → F} {s : Set E} (hs : IsOpen s)
    {k : ℕ} (hf : ContDiffOn ℝ k f s) (m : Fin k → E) {p : E} (hp : p ∈ s) :
    TauCeti.iteratedFDerivAlong ℝ (List.ofFn m) f p = iteratedFDeriv ℝ k f p m := by
  induction k generalizing p with
  | zero => simp [Subsingleton.elim m Fin.elim0]
  | succ k ih =>
    have hfk : ContDiffOn ℝ k f s := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have heq : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i ↦ m i.succ) f =ᶠ[𝓝 p]
        fun q ↦ iteratedFDeriv ℝ k f q (fun i ↦ m i.succ) := by
      filter_upwards [hs.mem_nhds hp] with q hq using ih hfk (fun i ↦ m i.succ) hq
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) p :=
      (hf.contDiffAt (hs.mem_nhds hp)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)
    rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, heq.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hd, iteratedFDeriv_succ_apply_left]
    rfl

/-- On an open set `s` where `f` is `C^k` (`L₁.length ≤ k`), permuting the direction list `L₁`
leaves `iterSliceDeriv L₁ f p` unchanged for every `p ∈ s`. -/
theorem _root_.List.Perm.iterSliceDeriv_eq_of_contDiffOn {L₁ L₂ : List E} (h : L₁.Perm L₂)
    {f : E → F} {s : Set E} (hs : IsOpen s) {n : ℕ∞ω} (hf : ContDiffOn ℝ n f s)
    (hL : (L₁.length : ℕ∞ω) ≤ n) {p : E} (hp : p ∈ s) :
    iterSliceDeriv L₁ f p = iterSliceDeriv L₂ f p := by
  have hf₁ : ContDiffOn ℝ L₁.length f s := hf.of_le hL
  have hf₂ : ContDiffOn ℝ L₂.length f s := h.length_eq ▸ hf₁
  have hrev : L₁.reverse.Perm L₂.reverse :=
    (List.reverse_perm L₁).trans (h.trans (List.reverse_perm L₂).symm)
  rw [iterSliceDeriv_eq_iteratedFDerivAlong_reverse hs L₁ hf₁ hp,
    iterSliceDeriv_eq_iteratedFDerivAlong_reverse hs L₂ hf₂ hp]
  exact perm_iteratedFDerivAlong_of_contDiffOn hrev hs hf (by simpa using hL) hp

/-- On an open set `s` where `f` is `C^k` (`L.length ≤ k`), `iterSliceDeriv L f p` equals the
`L.length`-th Fréchet derivative evaluated on `L`. -/
theorem iterSliceDeriv_eq_iteratedFDeriv_of_contDiffOn {f : E → F} {s : Set E} (hs : IsOpen s)
    (L : List E) (hf : ContDiffOn ℝ L.length f s) {p : E} (hp : p ∈ s) :
    iterSliceDeriv L f p = iteratedFDeriv ℝ L.length f p (fun j ↦ L[j]) := by
  have h1 : iterSliceDeriv L f p =
      iterSliceDeriv (List.ofFn fun j : Fin L.length ↦ L[j]) f p := by
    congr 1; simp [List.ofFn_getElem]
  rw [h1, iterSliceDeriv_eq_iteratedFDerivAlong_reverse hs _ (by simpa using hf) hp,
    perm_iteratedFDerivAlong_of_contDiffOn
      (List.reverse_perm (List.ofFn fun j : Fin L.length ↦ L[j])) hs (by simpa using hf)
      (by simp) hp]
  exact iteratedFDerivAlong_ofFn_of_contDiffOn hs hf (fun j ↦ L[j]) hp

/-- Globally on a `C^k` map (`L₁.length ≤ k`), permuting `L₁` preserves `iterSliceDeriv`. -/
theorem _root_.List.Perm.iterSliceDeriv_eq_of_contDiff {L₁ L₂ : List E} (h : L₁.Perm L₂)
    {f : E → F} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hL : (L₁.length : ℕ∞ω) ≤ n) (p : E) :
    iterSliceDeriv L₁ f p = iterSliceDeriv L₂ f p :=
  h.iterSliceDeriv_eq_of_contDiffOn isOpen_univ hf.contDiffOn hL (mem_univ p)

/-- Fréchet derivative bridge for globally `C^k` maps (`L.length ≤ k`). -/
theorem iterSliceDeriv_eq_iteratedFDeriv {f : E → F} (L : List E)
    (hf : ContDiff ℝ L.length f) (p : E) :
    iterSliceDeriv L f p = iteratedFDeriv ℝ L.length f p (fun j ↦ L[j]) :=
  iterSliceDeriv_eq_iteratedFDeriv_of_contDiffOn isOpen_univ L hf.contDiffOn (mem_univ p)

private lemma iteratedFDeriv_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂) (f : E → F) (p : E)
    (v₁ : Fin k₁ → E) (v₂ : Fin k₂ → E) (hv : ∀ i : Fin k₁, v₁ i = v₂ (Fin.cast hk i)) :
    iteratedFDeriv ℝ k₁ f p v₁ = iteratedFDeriv ℝ k₂ f p v₂ := by
  subst hk; exact congrArg _ (funext hv)

/-- Fréchet derivative bridge for coordinate slice derivatives on `ℝ^d`. -/
theorem coordSliceDeriv_eq_iteratedFDeriv {d : ℕ} (α : List (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ α.length f)
    (p : EuclideanSpace ℝ (Fin d)) :
    coordSliceDeriv α f p =
      iteratedFDeriv ℝ α.length f p (fun j ↦ EuclideanSpace.single α[j] 1) := by
  rw [coordSliceDeriv_def]
  have h := iterSliceDeriv_eq_iteratedFDeriv (α.map (EuclideanSpace.single · (1 : ℝ)))
    (by simpa using hf) p
  exact h.trans (iteratedFDeriv_cast (List.length_map _) f p _ _ fun i ↦ by simp)

/-- Compatibility of `coordSliceDeriv` with `TauCeti.coordinateDeriv` on `ℝ^d`. -/
theorem coordSliceDeriv_eq_coordinateDeriv {d : ℕ} (α : List (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ α.length f)
    (p : EuclideanSpace ℝ (Fin d)) :
    coordSliceDeriv α f p = TauCeti.coordinateDeriv α f p := by
  rw [coordSliceDeriv_eq_iteratedFDeriv α hf p,
    TauCeti.coordinateDeriv_eq_iteratedFDeriv α hf p]
  rfl

/-! ### 4. Planar Restriction and Two-Direction Schwarz Symmetry -/

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Two-dimensional affine slice `Φ(s, r) = f (p + s • u + r • v)` on `ℝ × ℝ`. -/
def planarSlice (f : E → F) (p u v : E) : ℝ × ℝ → F :=
  fun q ↦ f (p + q.1 • u + q.2 • v)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem planarSlice_def (f : E → F) (p u v : E) :
    planarSlice f p u v = fun q ↦ f (p + q.1 • u + q.2 • v) := rfl

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
@[simp, grind =]
theorem planarSlice_apply (f : E → F) (p u v : E) (q : ℝ × ℝ) :
    planarSlice f p u v q = f (p + q.1 • u + q.2 • v) := rfl

private def twoCoordDir : Bool → ℝ × ℝ
  | true => (1, 0)
  | false => (0, 1)

private lemma lineDeriv_planarSlice_twoDir (f : E → F) (p u v : E) (b : Bool) (q : ℝ × ℝ) :
    lineDeriv ℝ (planarSlice f p u v) q (twoCoordDir b) =
      lineDeriv ℝ f (p + q.1 • u + q.2 • v) (if b then u else v) := by
  cases b <;>
    simp only [lineDeriv, planarSlice_apply, twoCoordDir, ↓reduceIte, Bool.false_eq_true]
  · congr 1 with t; congr 1; simp [add_smul]; abel
  · congr 1 with t; congr 1; simp [add_smul]; abel

private lemma iterSliceDeriv_twoDir_eq_planarSlice (f : E → F) (p u v : E)
    (W : List Bool) (q : ℝ × ℝ) :
    iterSliceDeriv (W.map (fun b ↦ if b then u else v)) f (p + q.1 • u + q.2 • v) =
      iterSliceDeriv (W.map twoCoordDir) (planarSlice f p u v) q := by
  induction W generalizing f with
  | nil => simp
  | cons b W ih =>
    simp only [List.map_cons, iterSliceDeriv_cons]
    rw [ih (fun x ↦ lineDeriv ℝ f x (if b then u else v))]
    congr 1 with r
    exact (lineDeriv_planarSlice_twoDir f p u v b r).symm

/-- Planar `C^2` Schwarz–Clairaut symmetry: if `(s, r) ↦ f (p + s • u + r • v)` is `C^2` on an
open set `U ⊆ ℝ × ℝ`, then `D_{u, v} f = D_{v, u} f` at every `p + s • u + r • v` with
`(s, r) ∈ U`. -/
theorem iterSliceDeriv_comm_twoDir {f : E → F} {p u v : E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 (planarSlice f p u v) U)
    {q : ℝ × ℝ} (hq : q ∈ U) :
    iterSliceDeriv [u, v] f (p + q.1 • u + q.2 • v) =
      iterSliceDeriv [v, u] f (p + q.1 • u + q.2 • v) := by
  have h1 := iterSliceDeriv_twoDir_eq_planarSlice f p u v [true, false] q
  have h2 := iterSliceDeriv_twoDir_eq_planarSlice f p u v [false, true] q
  simp only [List.map_cons, List.map_nil, ↓reduceIte, Bool.false_eq_true, twoCoordDir] at h1 h2
  rw [h1, h2]
  have hperm : [((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))].Perm
      [((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ))] :=
    List.Perm.swap _ _ []
  exact hperm.iterSliceDeriv_eq_of_contDiffOn hU hΦ (by simp) hq

/-- Arbitrary-order planar permutation symmetry: if `(s, r) ↦ f (p + s • u + r • v)` is `C^k` on
an open set `U ⊆ ℝ × ℝ`, any permutation of a `{u, v}`-word `W` of length `≤ k` preserves its
iterated slice derivative on `p + U`. -/
theorem _root_.List.Perm.iterSliceDeriv_twoDir {W₁ W₂ : List Bool} (hperm : W₁.Perm W₂)
    {f : E → F} {p u v : E} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {n : ℕ∞ω}
    (hΦ : ContDiffOn ℝ n (planarSlice f p u v) U) (hW : (W₁.length : ℕ∞ω) ≤ n)
    {q : ℝ × ℝ} (hq : q ∈ U) :
    iterSliceDeriv (W₁.map (fun b ↦ if b then u else v)) f (p + q.1 • u + q.2 • v) =
      iterSliceDeriv (W₂.map (fun b ↦ if b then u else v)) f (p + q.1 • u + q.2 • v) := by
  rw [iterSliceDeriv_twoDir_eq_planarSlice, iterSliceDeriv_twoDir_eq_planarSlice]
  exact (hperm.map twoCoordDir).iterSliceDeriv_eq_of_contDiffOn hU hΦ
    (by simpa [List.length_map] using hW) hq

end SliceCalculus

end HirotaBilinear
