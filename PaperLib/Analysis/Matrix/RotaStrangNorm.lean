/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.JointSpectralRadius
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson

/-!
# Rota–Strang Adapted Norm and Affine Iterated Function System Hyperbolicity

This module constructs the Rota–Strang adapted norm for finite matrix families over $\mathbb{C}$
and establishes hyperbolicity of induced affine iterated function systems under standard Lean
axioms:
1. **Rota–Strang adapted norm**: for any sub-unit radius $r \in (0, 1)$ satisfying
   `Matrix.IsRotaStrangRadius A r` (whenever `Matrix.familyJointSpectralRadius A < 1`), the
   Rota–Strang supremum norm `Matrix.rotaStrangNorm A r` is equivalent to the $\ell^\infty$ norm
   on $n \to \mathbb{C}$ and contracts each linear map $x \mapsto A_i x$ by at most $r$.
2. **Complete normed space `RotaStrangVec` and affine IFS hyperbolicity**: the type synonym
   `Matrix.RotaStrangVec A r` carries a complete normed and metric space structure homeomorphic to
   $n \to \mathbb{C}$ on which every affine iterated function system $x \mapsto A_i x + b_i$
   satisfies `Dynamics.IsHyperbolicIFSWith r`.
3. **Concrete `Fin 2` witnesses**: explicit non-commuting upper-triangular pairs on $\mathbb{C}^2$
   with joint spectral radius $1 / 2 < 1$ (including an induced hyperbolic affine IFS) and joint
   spectral radius $1 \ge 1$.

## Main definitions

- `Matrix.IsRotaStrangRadius`: predicate asserting $r > 0$ and
  $\exists C > 0, \forall w, \|A_w\| \le C r^{|w|}$.
- `Matrix.rotaStrangNorm`: adapted supremum norm $\sup_w r^{-|w|} \|A_w x\|_\infty$ on
  $n \to \mathbb{C}$.
- `Matrix.RotaStrangVec`: type synonym for $n \to \mathbb{C}$ equipped with
  `Matrix.rotaStrangNorm A r`, together with `Matrix.RotaStrangVec.toPiUniformEquiv` and
  `Matrix.RotaStrangVec.toPiEquiv`.
- `Matrix.rotaStrangAffineIFS`: affine iterated function system $x \mapsto A_i x + b_i$ on
  `Matrix.RotaStrangVec A r`.
- `Matrix.jsrWitnessContracting`, `Matrix.jsrWitnessNoncontracting`: $2 \times 2$ complex
  upper-triangular witness families with joint spectral radius $1/2$ and $1$, respectively.

## Main results

- `Matrix.isRotaStrangRadius_of_familyJointSpectralRadius_lt`: every $r > \rho(A)$ is a Rota–Strang
  radius.
- `Matrix.norm_le_rotaStrangNorm`, `Matrix.rotaStrangNorm_le_mul_norm`: equivalence with the
  $\ell^\infty$ norm.
- `Matrix.rotaStrangNorm_nonneg`, `Matrix.rotaStrangNorm_eq_zero_iff`,
  `Matrix.rotaStrangNorm_add_le`, `Matrix.rotaStrangNorm_smul`: norm axioms for
  `Matrix.rotaStrangNorm A r`.
- `Matrix.rotaStrangNorm_mulVec_le`: generator contraction $\|A_i x\|_{A, r} \le r \|x\|_{A, r}$.
- `Matrix.isHyperbolicIFSWith_rotaStrangAffineIFS`, `Matrix.isHyperbolicIFS_rotaStrangAffineIFS`:
  hyperbolicity of the induced affine IFS on `Matrix.RotaStrangVec A r`.
- `Matrix.familyJointSpectralRadius_witness_lt_one`,
  `Matrix.isHyperbolicIFSWith_jsrWitnessContracting`,
  `Matrix.familyJointSpectralRadius_witness_ge_one`: joint spectral radius and hyperbolicity
  witnesses.

## References

- G.-C. Rota and G. Strang, *A note on the joint spectral radius*, Indagationes Mathematicae
  **22** (1960), 379–381.
- C. Heil and D. Colella, *Dilation equations and the smoothness of compactly supported wavelets*,
  in *Wavelets: Mathematics and Applications*, CRC Press, 1992, 163–201.
- J. E. Hutchinson, *Fractals and self similarity*, Indiana University Mathematics Journal
  **30** (1981), no. 5, 713–747.
* Lenka Ptackova, Franco Vivaldi, *Bézier curves and the Takagi function*, arXiv:2401.16178
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped NNReal Matrix

namespace Matrix

/-! ### 3. Rota–Strang Adapted Norm and Affine IFS Contraction Metric -/

section RotaStrang

open scoped Matrix.Norms.Operator

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- A nonnegative radius $r \in \mathbb{R}_{\ge 0}$ is a *Rota–Strang radius* for a matrix family
$A : \iota \to \mathrm{Matrix}\;n\;n\;\mathbb{C}$ if $r > 0$ and there exists $C > 0$ such that
$\|A_w\| \le C r^{|w|}$ for every word $w \in \mathrm{List}\;\iota$. -/
@[expose] def IsRotaStrangRadius (A : ι → Matrix n n ℂ) (r : ℝ≥0) : Prop :=
  (0 : ℝ) < r ∧ ∃ C > 0, ∀ w : List ι, ‖wordProd A w‖ ≤ C * (r : ℝ) ^ w.length

/-- Definitional equation for `Matrix.IsRotaStrangRadius`. -/
theorem isRotaStrangRadius_def (A : ι → Matrix n n ℂ) (r : ℝ≥0) :
    IsRotaStrangRadius A r =
      ((0 : ℝ) < r ∧ ∃ C > 0, ∀ w : List ι, ‖wordProd A w‖ ≤ C * (r : ℝ) ^ w.length) := rfl

/-- Simp characterization of `Matrix.IsRotaStrangRadius`. -/
@[simp, grind =]
theorem isRotaStrangRadius_iff {A : ι → Matrix n n ℂ} {r : ℝ≥0} :
    IsRotaStrangRadius A r ↔
      (0 : ℝ) < r ∧ ∃ C > 0, ∀ w : List ι, ‖wordProd A w‖ ≤ C * (r : ℝ) ^ w.length := Iff.rfl

/-- Any radius $r \in \mathbb{R}_{\ge 0}$ strictly exceeding `familyJointSpectralRadius A` is a
Rota–Strang radius for $A$. -/
theorem isRotaStrangRadius_of_familyJointSpectralRadius_lt [Fintype ι] [Nonempty ι]
    (A : ι → Matrix n n ℂ) {r : ℝ≥0} (hr : familyJointSpectralRadius A < r) :
    IsRotaStrangRadius A r :=
  ⟨lt_of_le_of_lt (familyJointSpectralRadius_nonneg A) hr,
    exists_norm_wordProd_le_of_familyJointSpectralRadius_lt A hr⟩

/-- The Rota–Strang adapted norm on $n \to \mathbb{C}$ associated to a matrix family $A$ and a
radius $r \in \mathbb{R}_{\ge 0}$:
$$\|x\|_{A, r} := \sup_{w \in \mathrm{List}\;\iota} r^{-|w|} \|A_w x\|_\infty.$$ -/
@[expose] def rotaStrangNorm (A : ι → Matrix n n ℂ) (r : ℝ≥0) (x : n → ℂ) : ℝ :=
  ⨆ w : List ι, ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ x‖

/-- Definitional equation for `Matrix.rotaStrangNorm`. -/
theorem rotaStrangNorm_def (A : ι → Matrix n n ℂ) (r : ℝ≥0) (x : n → ℂ) :
    rotaStrangNorm A r x = ⨆ w : List ι, ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ x‖ := rfl

private lemma rotaStrangNorm_term_le {A : ι → Matrix n n ℂ} {r : ℝ≥0}
    (hr₀ : (0 : ℝ) < r) {C : ℝ}
    (hbound : ∀ w : List ι, ‖wordProd A w‖ ≤ C * (r : ℝ) ^ w.length)
    (x : n → ℂ) (w : List ι) :
    ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ x‖ ≤ C * ‖x‖ := by
  have hmul : ‖wordProd A w *ᵥ x‖ ≤ C * (r : ℝ) ^ w.length * ‖x‖ :=
    (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (hbound w) (norm_nonneg x))
  calc
    ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ x‖ ≤
        ((r : ℝ)⁻¹) ^ w.length * (C * (r : ℝ) ^ w.length * ‖x‖) :=
      mul_le_mul_of_nonneg_left hmul (pow_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) _)
    _ = C * ‖x‖ * (((r : ℝ)⁻¹ * (r : ℝ)) ^ w.length) := by rw [mul_pow]; ring
    _ = C * ‖x‖ := by rw [inv_mul_cancel₀ (ne_of_gt hr₀), one_pow, mul_one]

private lemma rotaStrangNorm_bddAbove {A : ι → Matrix n n ℂ} {r : ℝ≥0}
    (hr : IsRotaStrangRadius A r) (x : n → ℂ) :
    BddAbove (Set.range fun w : List ι ↦ ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ x‖) := by
  obtain ⟨hr₀, C, _, hbound⟩ := hr
  exact ⟨C * ‖x‖, Set.forall_mem_range.mpr (rotaStrangNorm_term_le hr₀ hbound x)⟩

/-- The standard $\ell^\infty$ vector norm is dominated by `rotaStrangNorm A r`. -/
theorem norm_le_rotaStrangNorm {A : ι → Matrix n n ℂ} {r : ℝ≥0}
    (hr : IsRotaStrangRadius A r) (x : n → ℂ) :
    ‖x‖ ≤ rotaStrangNorm A r x := by
  have h0 := le_ciSup (rotaStrangNorm_bddAbove hr x) ([] : List ι)
  rw [List.length_nil, pow_zero, one_mul, wordProd_nil, Matrix.one_mulVec] at h0
  exact h0

/-- `rotaStrangNorm A r x` is bounded by $C \|x\|$ whenever $\|A_w\| \le C r^{|w|}$. -/
theorem rotaStrangNorm_le_mul_norm {A : ι → Matrix n n ℂ} {r : ℝ≥0}
    (hr₀ : (0 : ℝ) < r) {C : ℝ}
    (hbound : ∀ w : List ι, ‖wordProd A w‖ ≤ C * (r : ℝ) ^ w.length) (x : n → ℂ) :
    rotaStrangNorm A r x ≤ C * ‖x‖ :=
  ciSup_le (rotaStrangNorm_term_le hr₀ hbound x)

/-- `rotaStrangNorm A r x` is nonnegative. -/
theorem rotaStrangNorm_nonneg {A : ι → Matrix n n ℂ} {r : ℝ≥0}
    (hr : IsRotaStrangRadius A r) (x : n → ℂ) :
    0 ≤ rotaStrangNorm A r x :=
  (norm_nonneg x).trans (norm_le_rotaStrangNorm hr x)

/-- Definiteness of `rotaStrangNorm A r`: $\|x\|_{A, r} = 0 \iff x = 0$. -/
theorem rotaStrangNorm_eq_zero_iff {A : ι → Matrix n n ℂ} {r : ℝ≥0}
    (hr : IsRotaStrangRadius A r) (x : n → ℂ) :
    rotaStrangNorm A r x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle : ‖x‖ ≤ 0 := h ▸ norm_le_rotaStrangNorm hr x
    exact norm_le_zero_iff.mp hle
  · subst h
    simp [rotaStrangNorm]

/-- Triangle inequality for `rotaStrangNorm A r`. -/
theorem rotaStrangNorm_add_le {A : ι → Matrix n n ℂ} {r : ℝ≥0}
    (hr : IsRotaStrangRadius A r) (x y : n → ℂ) :
    rotaStrangNorm A r (x + y) ≤ rotaStrangNorm A r x + rotaStrangNorm A r y := by
  have hr₀ : (0 : ℝ) < r := hr.1
  refine ciSup_le fun w ↦ ?_
  have hnonneg : 0 ≤ ((r : ℝ)⁻¹) ^ w.length := pow_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) _
  calc
    ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ (x + y)‖ =
        ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ x + wordProd A w *ᵥ y‖ := by
      rw [Matrix.mulVec_add]
    _ ≤ ((r : ℝ)⁻¹) ^ w.length * (‖wordProd A w *ᵥ x‖ + ‖wordProd A w *ᵥ y‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hnonneg
    _ = ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ x‖ +
          ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ y‖ := mul_add _ _ _
    _ ≤ rotaStrangNorm A r x + rotaStrangNorm A r y :=
      add_le_add (le_ciSup (rotaStrangNorm_bddAbove hr x) w)
        (le_ciSup (rotaStrangNorm_bddAbove hr y) w)

/-- Complex homogeneity of `rotaStrangNorm A r`: $\|c x\|_{A, r} = \|c\| \|x\|_{A, r}$. -/
theorem rotaStrangNorm_smul {A : ι → Matrix n n ℂ} {r : ℝ≥0}
    (hr : IsRotaStrangRadius A r) (c : ℂ) (x : n → ℂ) :
    rotaStrangNorm A r (c • x) = ‖c‖ * rotaStrangNorm A r x := by
  by_cases hc : c = 0
  · subst hc
    simp [rotaStrangNorm_eq_zero_iff hr]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun w ↦ ?_
      have heq :
          ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ (c • x)‖ =
            ‖c‖ * (((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ x‖) := by
        rw [Matrix.mulVec_smul, norm_smul]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (le_ciSup (rotaStrangNorm_bddAbove hr x) w) (le_of_lt hc_pos)
    · rw [mul_comm, ← le_div_iff₀ hc_pos]
      refine ciSup_le fun w ↦ ?_
      rw [le_div_iff₀ hc_pos, mul_comm]
      have heq :
          ‖c‖ * (((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ x‖) =
            ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ (c • x)‖ := by
        rw [Matrix.mulVec_smul, norm_smul]; ring
      rw [heq]
      exact le_ciSup (rotaStrangNorm_bddAbove hr (c • x)) w

/-- Linear contraction property of `rotaStrangNorm A r`: $\|A_i x\|_{A, r} \le r \|x\|_{A, r}$ for
every generator $i \in \iota$. -/
theorem rotaStrangNorm_mulVec_le {A : ι → Matrix n n ℂ} {r : ℝ≥0}
    (hr : IsRotaStrangRadius A r) (i : ι) (x : n → ℂ) :
    rotaStrangNorm A r (A i *ᵥ x) ≤ (r : ℝ) * rotaStrangNorm A r x := by
  have hr₀ : (0 : ℝ) < r := hr.1
  refine ciSup_le fun w ↦ ?_
  have hword : wordProd A w *ᵥ (A i *ᵥ x) = wordProd A (w ++ [i]) *ᵥ x := by
    rw [Matrix.mulVec_mulVec, wordProd_append, wordProd_singleton]
  have hlen : (w ++ [i]).length = w.length + 1 := by simp
  have hstep :
      ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A w *ᵥ (A i *ᵥ x)‖ =
        (r : ℝ) * (((r : ℝ)⁻¹) ^ (w ++ [i]).length * ‖wordProd A (w ++ [i]) *ᵥ x‖) := by
    rw [hword, hlen, pow_succ]
    calc
      ((r : ℝ)⁻¹) ^ w.length * ‖wordProd A (w ++ [i]) *ᵥ x‖ =
          ((r : ℝ) * (r : ℝ)⁻¹) * (((r : ℝ)⁻¹) ^ w.length * ‖wordProd A (w ++ [i]) *ᵥ x‖) := by
        rw [mul_inv_cancel₀ (ne_of_gt hr₀), one_mul]
      _ = (r : ℝ) * (((r : ℝ)⁻¹) ^ w.length * (r : ℝ)⁻¹ * ‖wordProd A (w ++ [i]) *ᵥ x‖) := by ring
  rw [hstep]
  exact mul_le_mul_of_nonneg_left (le_ciSup (rotaStrangNorm_bddAbove hr x) (w ++ [i]))
    (le_of_lt hr₀)

end RotaStrang

/-! ### 4. Complete Normed Space `RotaStrangVec` and Affine IFS Hyperbolicity -/

/-- Type synonym for `n → ℂ` equipped with the Rota–Strang adapted norm
`Matrix.rotaStrangNorm A r`. -/
@[ext]
structure RotaStrangVec {ι n : Type*} (A : ι → Matrix n n ℂ) (r : ℝ≥0) where
  /-- Construct an element of `Matrix.RotaStrangVec A r` from a vector in `n → ℂ`. -/
  ofPi ::
  /-- Underlying vector in `n → ℂ`. -/
  toPi : n → ℂ

namespace RotaStrangVec

variable {ι n : Type*} {A : ι → Matrix n n ℂ} {r : ℝ≥0}

instance : Zero (RotaStrangVec A r) := ⟨⟨0⟩⟩

instance : Nonempty (RotaStrangVec A r) := ⟨0⟩

instance : Add (RotaStrangVec A r) := ⟨fun x y ↦ ⟨x.toPi + y.toPi⟩⟩

instance : Neg (RotaStrangVec A r) := ⟨fun x ↦ ⟨-x.toPi⟩⟩

instance : Sub (RotaStrangVec A r) := ⟨fun x y ↦ ⟨x.toPi - y.toPi⟩⟩

instance : SMul ℕ (RotaStrangVec A r) := ⟨fun k x ↦ ⟨k • x.toPi⟩⟩

instance : SMul ℤ (RotaStrangVec A r) := ⟨fun z x ↦ ⟨z • x.toPi⟩⟩

instance : SMul ℂ (RotaStrangVec A r) := ⟨fun c x ↦ ⟨c • x.toPi⟩⟩

/-- The underlying vector of `0 : RotaStrangVec A r` is `0`. -/
@[simp] theorem toPi_zero : (0 : RotaStrangVec A r).toPi = 0 := rfl

/-- Coordinate projection commutes with addition in `RotaStrangVec A r`. -/
@[simp] theorem toPi_add (x y : RotaStrangVec A r) : (x + y).toPi = x.toPi + y.toPi := rfl

/-- Coordinate projection commutes with negation in `RotaStrangVec A r`. -/
@[simp] theorem toPi_neg (x : RotaStrangVec A r) : (-x).toPi = -x.toPi := rfl

/-- Coordinate projection commutes with subtraction in `RotaStrangVec A r`. -/
@[simp] theorem toPi_sub (x y : RotaStrangVec A r) : (x - y).toPi = x.toPi - y.toPi := rfl

/-- Coordinate projection commutes with complex scalar multiplication in `RotaStrangVec A r`. -/
@[simp] theorem toPi_smul (c : ℂ) (x : RotaStrangVec A r) : (c • x).toPi = c • x.toPi := rfl

/-- Extracting coordinates after `ofPi` recovers the original vector. -/
@[simp] theorem toPi_ofPi (v : n → ℂ) : (ofPi (A := A) (r := r) v).toPi = v := rfl

/-- Wrapping coordinates via `ofPi` recovers the original element of `RotaStrangVec A r`. -/
@[simp] theorem ofPi_toPi (x : RotaStrangVec A r) : ofPi x.toPi = x := rfl

instance : AddCommGroup (RotaStrangVec A r) :=
  Function.Injective.addCommGroup toPi (fun _ _ h ↦ RotaStrangVec.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (RotaStrangVec A r) :=
  Function.Injective.module ℂ ⟨⟨toPi, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ RotaStrangVec.ext h) (fun _ _ ↦ rfl)

section Normed

variable [Fintype n] [DecidableEq n] (A : ι → Matrix n n ℂ) (r : ℝ≥0)
  [hr : Fact (IsRotaStrangRadius A r)]
omit hr in
instance instNorm : Norm (RotaStrangVec A r) := ⟨fun x ↦ rotaStrangNorm A r x.toPi⟩

omit hr in
/-- Definitional formula for the norm on `Matrix.RotaStrangVec A r`. -/
theorem norm_def (x : RotaStrangVec A r) : ‖x‖ = rotaStrangNorm A r x.toPi := rfl

instance instSeminormedAddCommGroup : SeminormedAddCommGroup (RotaStrangVec A r) :=
  SeminormedAddCommGroup.ofCore
    { norm_nonneg := fun x ↦ rotaStrangNorm_nonneg hr.out x.toPi
      norm_smul := fun c x ↦ rotaStrangNorm_smul hr.out c x.toPi
      norm_triangle := fun x y ↦ rotaStrangNorm_add_le hr.out x.toPi y.toPi }

instance instNormedAddCommGroup : NormedAddCommGroup (RotaStrangVec A r) :=
  NormedAddCommGroup.ofSeparation fun x hx ↦ by
    rw [norm_def, rotaStrangNorm_eq_zero_iff hr.out] at hx
    exact RotaStrangVec.ext hx

instance instNormedSpace : NormedSpace ℂ (RotaStrangVec A r) where
  norm_smul_le c x := (rotaStrangNorm_smul hr.out c x.toPi).le

/-- Bilipschitz uniform equivalence between `Matrix.RotaStrangVec A r` and `n → ℂ`. -/
@[expose] def toPiUniformEquiv : RotaStrangVec A r ≃ᵤ (n → ℂ) where
  toFun := toPi
  invFun := ofPi
  left_inv := ofPi_toPi
  right_inv := toPi_ofPi
  uniformContinuous_toFun := by
    refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {x y} hxy ↦ ?_⟩
    rw [dist_eq_norm, norm_def] at hxy
    rw [dist_eq_norm]
    exact (norm_le_rotaStrangNorm hr.out (x - y).toPi).trans_lt hxy
  uniformContinuous_invFun := by
    obtain ⟨hr₀, C, hC, hbound⟩ := hr.out
    refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε / C, div_pos hε hC, fun {u v} huv ↦ ?_⟩
    rw [dist_eq_norm, norm_def, toPi_sub, toPi_ofPi, toPi_ofPi]
    rw [dist_eq_norm] at huv
    calc
      rotaStrangNorm A r (u - v) ≤ C * ‖u - v‖ :=
        rotaStrangNorm_le_mul_norm hr₀ hbound (u - v)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left huv hC
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)

instance instCompleteSpace : CompleteSpace (RotaStrangVec A r) :=
  (toPiUniformEquiv A r).completeSpace_iff.mpr inferInstance

/-- Canonical homeomorphism `Matrix.RotaStrangVec A r ≃ₜ (n → ℂ)`. -/
@[expose] def toPiEquiv : RotaStrangVec A r ≃ₜ (n → ℂ) :=
  (toPiUniformEquiv A r).toHomeomorph

/-- Forward evaluation of `Matrix.RotaStrangVec.toPiEquiv`. -/
@[simp]
theorem toPiEquiv_apply (x : RotaStrangVec A r) :
    (toPiEquiv A r) x = x.toPi := rfl

/-- Inverse evaluation of `Matrix.RotaStrangVec.toPiEquiv`. -/
@[simp]
theorem toPiEquiv_symm_apply (v : n → ℂ) :
    (toPiEquiv A r).symm v = ofPi v := rfl

end Normed

end RotaStrangVec

section AffineIFSDef

variable {ι n : Type*} [Fintype n]

/-- The affine iterated function system $x \mapsto A_i x + b_i$ induced on
`Matrix.RotaStrangVec A r` by a matrix family `A : ι → Matrix n n ℂ` and translation family
`b : ι → n → ℂ`. -/
@[expose] def rotaStrangAffineIFS (A : ι → Matrix n n ℂ) (r : ℝ≥0) (b : ι → n → ℂ)
    (i : ι) (x : RotaStrangVec A r) : RotaStrangVec A r :=
  RotaStrangVec.ofPi (A i *ᵥ x.toPi + b i)

/-- Definitional equation for `Matrix.rotaStrangAffineIFS`. -/
theorem rotaStrangAffineIFS_def (A : ι → Matrix n n ℂ) (r : ℝ≥0) (b : ι → n → ℂ) :
    rotaStrangAffineIFS A r b = fun i x ↦ RotaStrangVec.ofPi (A i *ᵥ x.toPi + b i) := rfl

/-- Simp evaluation of `Matrix.rotaStrangAffineIFS`. -/
@[simp, grind =]
theorem rotaStrangAffineIFS_apply (A : ι → Matrix n n ℂ) (r : ℝ≥0) (b : ι → n → ℂ)
    (i : ι) (x : RotaStrangVec A r) :
    rotaStrangAffineIFS A r b i x = RotaStrangVec.ofPi (A i *ᵥ x.toPi + b i) := rfl

end AffineIFSDef

section AffineIFSContract

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- For any sub-unit Rota–Strang radius $r < 1$ and any translation family
$b : \iota \to n \to \mathbb{C}$, the induced affine IFS `Matrix.rotaStrangAffineIFS A r b` is
hyperbolic with contraction factor $r$ on the complete metric space
`Matrix.RotaStrangVec A r`. -/
theorem isHyperbolicIFSWith_rotaStrangAffineIFS (A : ι → Matrix n n ℂ) (r : ℝ≥0)
    [hr : Fact (IsRotaStrangRadius A r)] (hr₁ : r < 1) (b : ι → n → ℂ) :
    Dynamics.IsHyperbolicIFSWith r (rotaStrangAffineIFS A r b) := by
  refine ⟨hr₁, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, RotaStrangVec.norm_def, RotaStrangVec.norm_def,
    RotaStrangVec.toPi_sub, rotaStrangAffineIFS_apply, rotaStrangAffineIFS_apply,
    RotaStrangVec.toPi_ofPi, RotaStrangVec.toPi_ofPi, add_sub_add_right_eq_sub,
    ← Matrix.mulVec_sub, ← RotaStrangVec.toPi_sub]
  exact rotaStrangNorm_mulVec_le hr.out i (x - y).toPi

/-- For any sub-unit Rota–Strang radius $r < 1$ and any translation family $b$, the induced affine
IFS `Matrix.rotaStrangAffineIFS A r b` is hyperbolic. -/
theorem isHyperbolicIFS_rotaStrangAffineIFS (A : ι → Matrix n n ℂ) (r : ℝ≥0)
    [hr : Fact (IsRotaStrangRadius A r)] (hr₁ : r < 1) (b : ι → n → ℂ) :
    Dynamics.IsHyperbolicIFS (rotaStrangAffineIFS A r b) :=
  (isHyperbolicIFSWith_rotaStrangAffineIFS A r hr₁ b).isHyperbolicIFS

end AffineIFSContract

/-! ### 5. Concrete `Fin 2` Witnesses -/

section Witnesses

private lemma iSup_fin2_eq_max (f : Fin 2 → ℝ) : (⨆ j : Fin 2, f j) = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun j ↦ ?_
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (le_ciSup (Finite.bddAbove_range f) (0 : Fin 2))
      (le_ciSup (Finite.bddAbove_range f) (1 : Fin 2))

private lemma familyJointSpectralRadius_fin2_upperTri
    (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ i : Fin 2, (M i).BlockTriangular id) :
    familyJointSpectralRadius M =
      max (max ‖M 0 0 0‖ ‖M 0 1 1‖) (max ‖M 1 0 0‖ ‖M 1 1 1‖) := by
  have hconj : ∀ i : Fin 2,
      (↑((1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * M i *
        (↑(1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) = M i := by
    intro i; simp
  have hU : ∀ i : Fin 2,
      ((↑((1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * M i *
        (↑(1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)).BlockTriangular id :=
    fun i ↦ by rw [hconj i]; exact hM i
  have hpair := familyJointSpectralRadius_pair_eq_max (M 0) (M 1) 1 (hU 0) (hU 1)
  have h_eq_pair : ![M 0, M 1] = M := by ext i a b; fin_cases i <;> rfl
  rw [h_eq_pair, hconj 0, hconj 1, iSup_fin2_eq_max, iSup_fin2_eq_max] at hpair
  exact hpair

/-- A non-commuting upper-triangular pair of $2 \times 2$ complex matrices with diagonal entries
$(1/2, 1/3)$ and $(1/4, 1/2)$ and joint spectral radius $1 / 2 < 1$. -/
@[expose] def jsrWitnessContracting : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![(1 / 2 : ℂ), (1 : ℂ); 0, (1 / 3 : ℂ)], !![(1 / 4 : ℂ), (-1 : ℂ); 0, (1 / 2 : ℂ)]]

/-- Definitional equation for `Matrix.jsrWitnessContracting`. -/
theorem jsrWitnessContracting_def :
    jsrWitnessContracting =
      ![!![(1 / 2 : ℂ), (1 : ℂ); 0, (1 / 3 : ℂ)], !![(1 / 4 : ℂ), (-1 : ℂ); 0, (1 / 2 : ℂ)]] :=
  rfl

private lemma blockTriangular_jsrWitnessContracting (i : Fin 2) :
    (jsrWitnessContracting i).BlockTriangular id := by
  intro a b hba
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [jsrWitnessContracting]

/-- The contracting witness family `Matrix.jsrWitnessContracting` has joint spectral radius
$1 / 2 < 1$. -/
theorem familyJointSpectralRadius_witness_lt_one :
    familyJointSpectralRadius jsrWitnessContracting = 1 / 2 ∧
      familyJointSpectralRadius jsrWitnessContracting < 1 := by
  have hpair := familyJointSpectralRadius_fin2_upperTri jsrWitnessContracting
    blockTriangular_jsrWitnessContracting
  have hmax :
      max (max ‖jsrWitnessContracting 0 0 0‖ ‖jsrWitnessContracting 0 1 1‖)
          (max ‖jsrWitnessContracting 1 0 0‖ ‖jsrWitnessContracting 1 1 1‖) = 1 / 2 := by
    simp [jsrWitnessContracting]
    norm_num
  rw [hmax] at hpair
  exact ⟨hpair, by linarith⟩

/-- With Rota–Strang radius $r = 3 / 4$, any affine IFS built from
`Matrix.jsrWitnessContracting` is hyperbolic on `Matrix.RotaStrangVec`. -/
theorem isHyperbolicIFSWith_jsrWitnessContracting (b : Fin 2 → Fin 2 → ℂ) :
    let r : ℝ≥0 := ⟨3 / 4, by norm_num⟩
    have : Fact (IsRotaStrangRadius jsrWitnessContracting r) :=
      ⟨isRotaStrangRadius_of_familyJointSpectralRadius_lt jsrWitnessContracting
        (by
          rw [familyJointSpectralRadius_witness_lt_one.1]
          change (1 / 2 : ℝ) < 3 / 4
          norm_num)⟩
    Dynamics.IsHyperbolicIFSWith r (rotaStrangAffineIFS jsrWitnessContracting r b) := by
  intro r
  have : Fact (IsRotaStrangRadius jsrWitnessContracting r) :=
    ⟨isRotaStrangRadius_of_familyJointSpectralRadius_lt jsrWitnessContracting
      (by
        rw [familyJointSpectralRadius_witness_lt_one.1]
        change (1 / 2 : ℝ) < 3 / 4
        norm_num)⟩
  have hr₁ : r < 1 := by
    rw [← NNReal.coe_lt_coe]
    change (3 / 4 : ℝ) < 1
    norm_num
  exact isHyperbolicIFSWith_rotaStrangAffineIFS jsrWitnessContracting r hr₁ b

/-- An upper-triangular pair of $2 \times 2$ complex matrices with unit diagonal entries and
joint spectral radius $1 \ge 1$. -/
@[expose] def jsrWitnessNoncontracting : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![(1 : ℂ), (1 : ℂ); 0, (1 / 2 : ℂ)], !![(1 / 2 : ℂ), 0; 0, (1 : ℂ)]]

/-- Definitional equation for `Matrix.jsrWitnessNoncontracting`. -/
theorem jsrWitnessNoncontracting_def :
    jsrWitnessNoncontracting =
      ![!![(1 : ℂ), (1 : ℂ); 0, (1 / 2 : ℂ)], !![(1 / 2 : ℂ), 0; 0, (1 : ℂ)]] :=
  rfl

private lemma blockTriangular_jsrWitnessNoncontracting (i : Fin 2) :
    (jsrWitnessNoncontracting i).BlockTriangular id := by
  intro a b hba
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [jsrWitnessNoncontracting]

/-- The non-contracting witness family `Matrix.jsrWitnessNoncontracting` has joint spectral
radius $1 \ge 1$. -/
theorem familyJointSpectralRadius_witness_ge_one :
    familyJointSpectralRadius jsrWitnessNoncontracting = 1 ∧
      1 ≤ familyJointSpectralRadius jsrWitnessNoncontracting := by
  have hpair := familyJointSpectralRadius_fin2_upperTri jsrWitnessNoncontracting
    blockTriangular_jsrWitnessNoncontracting
  have hmax :
      max (max ‖jsrWitnessNoncontracting 0 0 0‖ ‖jsrWitnessNoncontracting 0 1 1‖)
          (max ‖jsrWitnessNoncontracting 1 0 0‖ ‖jsrWitnessNoncontracting 1 1 1‖) = 1 := by
    simp [jsrWitnessNoncontracting]
    norm_num
  rw [hmax] at hpair
  exact ⟨hpair, by linarith⟩

end Witnesses

end Matrix
