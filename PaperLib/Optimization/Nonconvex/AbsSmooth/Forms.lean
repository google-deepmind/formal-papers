module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import PaperLib.Optimization.Nonconvex.AbsSmooth.AbsLinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Abs-Smooth Forms, Regularity, Closure Properties, and Multi-Stage Witnesses

Reusable theory of $C^d$ abs-smooth forms and abs-smooth functions on finite-dimensional real
Euclidean spaces `EuclideanSpace ℝ (Fin n)`. Following Griewank and Walther, an abs-smooth form
with $s$ switching variables isolates all nonsmoothness inside a finite vector of switching
variables $z \in \mathbb{R}^s$ governed by a strictly lower-triangular $C^d$ switching map
$F : \mathbb{R}^n \times \mathbb{R}^s \times \mathbb{R}^s \to \mathbb{R}^s$ via the implicit
triangular equation $z = F(x, z, |z|)$ and scalar output $\varphi(x) = g(x, z)$ for a $C^d$
output map $g : \mathbb{R}^n \times \mathbb{R}^s \to \mathbb{R}$.

## Main declarations

- `PaperLib.Optimization.AbsSmoothForm`, `PaperLib.Optimization.AbsSmoothForm.switchVec`,
  `PaperLib.Optimization.AbsSmoothForm.switchVec_apply_lt`,
  `PaperLib.Optimization.AbsSmoothForm.switchVec_eq`,
  `PaperLib.Optimization.AbsSmoothForm.eq_switchVec_of_fixedPoint`,
  `PaperLib.Optimization.AbsSmoothForm.existsUnique_switchVec_fixedPoint`,
  `PaperLib.Optimization.AbsSmoothForm.eval`:
  $C^d$ abs-smooth forms, unique recursive triangular switching evaluation, and scalar evaluation.
- `PaperLib.Optimization.IsAbsSmooth`, `PaperLib.Optimization.IsAbsSmooth.locallyLipschitz`:
  predicate characterizing locally Lipschitz functions representable by a $C^d$ abs-smooth form.
- `PaperLib.Optimization.AbsSmoothForm.locallyLipschitz_switchVec`,
  `PaperLib.Optimization.AbsSmoothForm.continuous_switchVec`,
  `PaperLib.Optimization.AbsSmoothForm.locallyLipschitz_eval`,
  `PaperLib.Optimization.AbsSmoothForm.continuous_eval`,
  `PaperLib.Optimization.AbsSmoothForm.isAbsSmooth`:
  automatic local Lipschitz and topological continuity for $d \ge 1$.
- `PaperLib.Optimization.AbsSmoothForm.ofContDiff`,
  `PaperLib.Optimization.AbsSmoothForm.eval_ofContDiff`,
  `PaperLib.Optimization.IsAbsSmooth.of_contDiff`,
  `PaperLib.Optimization.AbsSmoothForm.ofAbsLinear`,
  `PaperLib.Optimization.AbsSmoothForm.switchVec_ofAbsLinear`,
  `PaperLib.Optimization.AbsSmoothForm.eval_ofAbsLinear`,
  `PaperLib.Optimization.AbsLinearForm.isAbsSmooth`:
  embeddings of $C^d$ smooth functions ($s = 0$) and abs-linear forms into $C^d$ abs-smooth forms.
- `PaperLib.Optimization.IsAbsSmooth.smul`, `PaperLib.Optimization.IsAbsSmooth.add`,
  `PaperLib.Optimization.IsAbsSmooth.neg`, `PaperLib.Optimization.IsAbsSmooth.sub`,
  `PaperLib.Optimization.IsAbsSmooth.abs`, `PaperLib.Optimization.IsAbsSmooth.max`,
  `PaperLib.Optimization.IsAbsSmooth.min`, `PaperLib.Optimization.IsAbsSmooth.relu`,
  `PaperLib.Optimization.IsAbsSmooth.l1Norm`:
  closure of $C^d$ abs-smooth functions under scalar multiplication, addition, negation,
  subtraction, absolute value, binary maximum and minimum, ReLU, and the $\ell^1$ norm.
- `PaperLib.Optimization.threeStageMaxAbsSmoothForm`,
  `PaperLib.Optimization.threeStageMaxAbsSmoothForm_switchVec`,
  `PaperLib.Optimization.threeStageMaxAbsSmoothForm_eval`,
  `PaperLib.Optimization.not_differentiableAt_threeStageMaxAbsSmoothForm`,
  `PaperLib.Optimization.differentiableAt_threeStageMaxAbsSmoothForm`:
  three-stage multi-layer witness representing $\max(0, x_0, 2x_0 + 1)$, illustrating an
  essential kink at $x_0 = -1/2$ ($z_1 = 0$) and a smooth switching surface at $x_0 = -1$
  ($z_0 = 0$).

## References

* Timo Kreimeier, Sebastian Pokutta, Andrea Walther, Zev Woodstock, *On a Frank-Wolfe Approach
  for Abs-smooth Functions*, arXiv:2303.09881 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

namespace PaperLib.Optimization

/-! ### Abs-smooth forms, unique triangular switching evaluation, and abs-smooth functions -/

/-- A $C^d$ abs-smooth form `(F, g)` on `EuclideanSpace ℝ (Fin n)` with `s` switching variables,
where `F = switchFun` is strictly lower triangular in its switching arguments `(z, w)`. -/
@[ext]
structure AbsSmoothForm (d n s : ℕ) where
  /-- Strictly lower-triangular switching map `F : ℝ^n × ℝ^s × ℝ^s → ℝ^s`. -/
  switchFun :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s) →
      EuclideanSpace ℝ (Fin s)
  /-- Smooth output map `g : ℝ^n × ℝ^s → ℝ`. -/
  outFun : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) → ℝ
  /-- `C^d` regularity of `switchFun`. -/
  contDiff_switchFun : ContDiff ℝ d switchFun
  /-- `C^d` regularity of `outFun`. -/
  contDiff_outFun : ContDiff ℝ d outFun
  /-- Strict lower-triangularity of `switchFun`: coordinate `i` depends only on coordinates
  `j < i` of `(z, w)`. -/
  strictLowerTriangular :
    ∀ (i : Fin s) (x : EuclideanSpace ℝ (Fin n)) (z z' w w' : EuclideanSpace ℝ (Fin s)),
      (∀ j : Fin s, j < i → z j = z' j ∧ w j = w' j) →
      switchFun (x, z, w) i = switchFun (x, z', w') i

namespace AbsSmoothForm

section Basic

variable {d n s : ℕ}

private def truncSwitchVec (z : EuclideanSpace ℝ (Fin s)) (i : Fin s) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun j ↦ if j < i then z j else 0

@[simp]
private lemma truncSwitchVec_apply (z : EuclideanSpace ℝ (Fin s)) (i j : Fin s) :
    truncSwitchVec z i j = if j < i then z j else 0 := rfl

/-- Switching vector `z_R(x) ∈ EuclideanSpace ℝ (Fin s)` of an abs-smooth form `R` at `x`,
defined recursively along `Fin s` from its strictly lower-triangular dependencies. -/
noncomputable def switchVec (R : AbsSmoothForm d n s) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 <|
    WellFounded.fix (wellFounded_lt (α := Fin s)) fun i rec ↦
      let zPrev : EuclideanSpace ℝ (Fin s) :=
        WithLp.toLp 2 fun j ↦ if h : j < i then rec j h else 0
      R.switchFun (x, zPrev, euclidAbs zPrev) i

/-- Definitional unfolding lemma for `AbsSmoothForm.switchVec`. -/
theorem switchVec_def (R : AbsSmoothForm d n s) (x : EuclideanSpace ℝ (Fin n)) :
    R.switchVec x = WithLp.toLp 2 (WellFounded.fix (wellFounded_lt (α := Fin s)) fun i rec ↦
      let zPrev : EuclideanSpace ℝ (Fin s) :=
        WithLp.toLp 2 fun j ↦ if h : j < i then rec j h else 0
      R.switchFun (x, zPrev, euclidAbs zPrev) i) := by rfl

/-- Coordinate `i` of `R.switchVec x` depends solely on coordinates `j < i` of `R.switchVec x`. -/
theorem switchVec_apply_lt (R : AbsSmoothForm d n s) (x : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    R.switchVec x i =
      R.switchFun (x,
        WithLp.toLp 2 (fun j ↦ if j < i then R.switchVec x j else 0),
        euclidAbs (WithLp.toLp 2 (fun j ↦ if j < i then R.switchVec x j else 0))) i := by
  nth_rw 1 [switchVec_def]
  dsimp only [PiLp.toLp_apply]
  rw [WellFounded.fix_eq]
  have hvec :
      (WithLp.toLp 2 fun j ↦ if _h : j < i then
        WellFounded.fix (wellFounded_lt (α := Fin s)) (fun k rec ↦
          let zPrev : EuclideanSpace ℝ (Fin s) :=
            WithLp.toLp 2 fun m ↦ if hm : m < k then rec m hm else 0
          R.switchFun (x, zPrev, euclidAbs zPrev) k) j else 0) =
      WithLp.toLp 2 (fun j ↦ if j < i then R.switchVec x j else 0) := rfl
  rw [hvec]

/-- `AbsSmoothForm.switchVec` solves the triangular switching equation
`z = F(x, z, |z|)`. -/
theorem switchVec_eq (R : AbsSmoothForm d n s) (x : EuclideanSpace ℝ (Fin n)) :
    R.switchVec x = R.switchFun (x, R.switchVec x, euclidAbs (R.switchVec x)) := by
  ext i
  rw [R.switchVec_apply_lt x i]
  refine R.strictLowerTriangular i x _ _ _ _ fun j hj ↦ ?_
  simp [hj]

/-- Any solution `z` of the triangular switching equation `z = F(x, z, |z|)` equals
`R.switchVec x`. -/
theorem eq_switchVec_of_fixedPoint (R : AbsSmoothForm d n s) (x : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin s)}
    (hz : z = R.switchFun (x, z, euclidAbs z)) :
    z = R.switchVec x := by
  ext i
  refine WellFounded.induction (C := fun i ↦ z i = R.switchVec x i) wellFounded_lt i
    fun i ih ↦ ?_
  have hzi := congrArg (fun w : EuclideanSpace ℝ (Fin s) ↦ w i) hz
  rw [hzi, R.switchVec_apply_lt x i]
  refine R.strictLowerTriangular i x _ _ _ _ fun j hj ↦ ?_
  simp [hj, ih j hj]

/-- Unique solvability of the triangular switching system `z = F(x, z, |z|)` for every input
`x ∈ EuclideanSpace ℝ (Fin n)`. -/
theorem existsUnique_switchVec_fixedPoint (R : AbsSmoothForm d n s)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃! z : EuclideanSpace ℝ (Fin s), z = R.switchFun (x, z, euclidAbs z) :=
  ⟨R.switchVec x, R.switchVec_eq x, fun _ hz ↦ R.eq_switchVec_of_fixedPoint x hz⟩

/-- Scalar evaluation `φ_R(x) = g(x, z_R(x))` of an abs-smooth form `R`. -/
noncomputable def eval (R : AbsSmoothForm d n s) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  R.outFun (x, R.switchVec x)

/-- Definitional unfolding lemma for `AbsSmoothForm.eval`. -/
theorem eval_def (R : AbsSmoothForm d n s) (x : EuclideanSpace ℝ (Fin n)) :
    R.eval x = R.outFun (x, R.switchVec x) := by rfl

/-- Evaluation formula for `AbsSmoothForm.eval`. -/
@[simp, grind =]
theorem eval_apply (R : AbsSmoothForm d n s) (x : EuclideanSpace ℝ (Fin n)) :
    R.eval x = R.outFun (x, R.switchVec x) := by rfl

end Basic

end AbsSmoothForm

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` is $C^d$ abs-smooth if it is locally
Lipschitz continuous and admits a representation `R.eval = f` by a $C^d$ abs-smooth form `R`. -/
def IsAbsSmooth (d : ℕ) {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyLipschitz f ∧ ∃ (s : ℕ) (R : AbsSmoothForm d n s), R.eval = f

/-- Definitional unfolding lemma for `IsAbsSmooth`. -/
theorem isAbsSmooth_def (d : ℕ) {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAbsSmooth d f ↔ LocallyLipschitz f ∧ ∃ (s : ℕ) (R : AbsSmoothForm d n s), R.eval = f :=
  Iff.rfl

/-- Every $C^d$ abs-smooth function is locally Lipschitz continuous. -/
theorem IsAbsSmooth.locallyLipschitz {d n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsAbsSmooth d f) : LocallyLipschitz f :=
  hf.1

/-! ### Automatic local Lipschitz regularity for `1 ≤ d` -/

namespace AbsSmoothForm

section Regularity

variable {d n s : ℕ}

private lemma lipschitzWith_coord_eval (i : Fin s) :
    LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin s) ↦ w i) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul,
    ← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  simpa [PiLp.sub_apply] using
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j - v j)) (Finset.mem_univ i)

private lemma locallyLipschitz_truncSwitchVec_of_lt (R : AbsSmoothForm d n s) (i : Fin s)
    (ih : ∀ j : Fin s, j < i → LocallyLipschitz (fun x ↦ R.switchVec x j)) :
    LocallyLipschitz (fun x ↦ truncSwitchVec (R.switchVec x) i) := by
  intro x
  let S := Finset.univ.filter (· < i)
  choose K hK using fun j : S ↦ ih j.val (Finset.mem_filter.mp j.property).2 x
  choose t ht hLip using hK
  refine ⟨∑ j : S, K j, ⋂ j : S, t j, Filter.iInter_mem.mpr ht,
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsq :
      ‖truncSwitchVec (R.switchVec u) i - truncSwitchVec (R.switchVec v) i‖ ^ 2 ≤
        (∑ j : S, |R.switchVec u j.val - R.switchVec v j.val|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum_eq :
        ∑ j : Fin s,
            ((truncSwitchVec (R.switchVec u) i - truncSwitchVec (R.switchVec v) i) j) ^ 2 =
          ∑ j ∈ S, |R.switchVec u j - R.switchVec v j| ^ 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (· < i) Finset.univ)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j < i := (Finset.mem_filter.mp hj).2
        simp [truncSwitchVec_apply, hji, sq_abs]
      · intro j _ hj
        have hji : ¬ j < i := by simpa [S] using hj
        simp [truncSwitchVec_apply, hji]
    rw [hsum_eq, ← Finset.sum_attach]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun j : S ↦ |R.switchVec u j.val - R.switchVec v j.val|) (fun _ _ ↦ abs_nonneg _)
  have hnorm :
      ‖truncSwitchVec (R.switchVec u) i - truncSwitchVec (R.switchVec v) i‖ ≤
        ∑ j : S, |R.switchVec u j.val - R.switchVec v j.val| :=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq
  have hsum :
      ∑ j : S, |R.switchVec u j.val - R.switchVec v j.val| ≤
        (∑ j : S, (K j : ℝ)) * ‖u - v‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have huj : u ∈ t j := (Set.mem_iInter.mp hu) j
    have hvj : v ∈ t j := (Set.mem_iInter.mp hv) j
    simpa [Real.dist_eq, dist_eq_norm] using (hLip j).dist_le_mul u huj v hvj
  exact hnorm.trans (by simpa [NNReal.coe_sum] using hsum)

private lemma locallyLipschitz_switchVec_coord (R : AbsSmoothForm d n s) (hd : 1 ≤ d) (i : Fin s) :
    LocallyLipschitz (fun x ↦ R.switchVec x i) := by
  have hF : LocallyLipschitz R.switchFun :=
    (R.contDiff_switchFun.of_le (Nat.one_le_cast.mpr hd)).locallyLipschitz
  refine WellFounded.induction (C := fun i ↦ LocallyLipschitz (fun x ↦ R.switchVec x i))
    wellFounded_lt i fun i ih ↦ ?_
  have htrunc := R.locallyLipschitz_truncSwitchVec_of_lt i ih
  have habs : LocallyLipschitz (fun x ↦ euclidAbs (truncSwitchVec (R.switchVec x) i)) :=
    lipschitzWith_euclidAbs.locallyLipschitz.comp htrunc
  have hpair :
      LocallyLipschitz (fun x ↦ (x, truncSwitchVec (R.switchVec x) i,
        euclidAbs (truncSwitchVec (R.switchVec x) i))) :=
    LocallyLipschitz.id.prodMk (htrunc.prodMk habs)
  have hcomp :
      LocallyLipschitz (fun x ↦
        R.switchFun (x, truncSwitchVec (R.switchVec x) i,
          euclidAbs (truncSwitchVec (R.switchVec x) i)) i) :=
    (lipschitzWith_coord_eval i).locallyLipschitz.comp (hF.comp hpair)
  convert hcomp using 1
  ext x
  exact R.switchVec_apply_lt x i

/-- When `1 ≤ d`, the switching vector map `R.switchVec` of any $C^d$ abs-smooth form `R` is
locally Lipschitz continuous. -/
theorem locallyLipschitz_switchVec (R : AbsSmoothForm d n s) (hd : 1 ≤ d) :
    LocallyLipschitz R.switchVec := by
  intro x
  choose K hK using fun i : Fin s ↦ R.locallyLipschitz_switchVec_coord hd i x
  choose t ht hLip using hK
  refine ⟨∑ i : Fin s, K i, ⋂ i : Fin s, t i, Filter.iInter_mem.mpr ht,
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖R.switchVec u - R.switchVec v‖ ^ 2 ≤
      (∑ i : Fin s, |R.switchVec u i - R.switchVec v i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [PiLp.sub_apply, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i : Fin s ↦ |R.switchVec u i - R.switchVec v i|) (fun _ _ ↦ abs_nonneg _)
  have hnorm : ‖R.switchVec u - R.switchVec v‖ ≤
      ∑ i : Fin s, |R.switchVec u i - R.switchVec v i| :=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq
  have hsum : ∑ i : Fin s, |R.switchVec u i - R.switchVec v i| ≤
      (∑ i : Fin s, (K i : ℝ)) * ‖u - v‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [Real.dist_eq, dist_eq_norm] using
      (hLip i).dist_le_mul u ((Set.mem_iInter.mp hu) i) v ((Set.mem_iInter.mp hv) i)
  exact hnorm.trans (by simpa [NNReal.coe_sum] using hsum)

/-- Continuity of `R.switchVec` when `1 ≤ d`. -/
theorem continuous_switchVec (R : AbsSmoothForm d n s) (hd : 1 ≤ d) :
    Continuous R.switchVec :=
  (R.locallyLipschitz_switchVec hd).continuous

/-- When `1 ≤ d`, the scalar evaluation `R.eval` of any $C^d$ abs-smooth form `R` is locally
Lipschitz continuous. -/
theorem locallyLipschitz_eval (R : AbsSmoothForm d n s) (hd : 1 ≤ d) :
    LocallyLipschitz R.eval := by
  have hg : LocallyLipschitz R.outFun :=
    (R.contDiff_outFun.of_le (Nat.one_le_cast.mpr hd)).locallyLipschitz
  exact hg.comp (LocallyLipschitz.id.prodMk (R.locallyLipschitz_switchVec hd))

/-- Continuity of `R.eval` when `1 ≤ d`. -/
theorem continuous_eval (R : AbsSmoothForm d n s) (hd : 1 ≤ d) :
    Continuous R.eval :=
  (R.locallyLipschitz_eval hd).continuous

/-- Every $C^d$ abs-smooth form with `1 ≤ d` defines a $C^d$ abs-smooth function. -/
theorem isAbsSmooth (R : AbsSmoothForm d n s) (hd : 1 ≤ d) :
    IsAbsSmooth d R.eval :=
  ⟨R.locallyLipschitz_eval hd, s, R, rfl⟩

end Regularity

end AbsSmoothForm

/-! ### Smooth and abs-linear embeddings -/

namespace AbsSmoothForm

/-- Canonical $0$-switching-variable $C^d$ abs-smooth form representing a $C^d$ smooth function
`f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def ofContDiff {d n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ d f) :
    AbsSmoothForm d n 0 where
  switchFun _ := 0
  outFun p := f p.1
  contDiff_switchFun := contDiff_const
  contDiff_outFun := hf.comp (contDiff_fst (n := d))
  strictLowerTriangular i := Fin.elim0 i

/-- Definitional unfolding lemma for `AbsSmoothForm.ofContDiff`. -/
theorem ofContDiff_def {d n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ d f) :
    ofContDiff hf =
      { switchFun := fun _ ↦ 0
        outFun := fun p ↦ f p.1
        contDiff_switchFun := contDiff_const
        contDiff_outFun := ContDiff.comp hf (contDiff_fst (n := d))
        strictLowerTriangular := fun i ↦ Fin.elim0 i } := by rfl

/-- Scalar evaluation of `AbsSmoothForm.ofContDiff hf` equals `f`. -/
theorem eval_ofContDiff {d n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ d f) :
    (ofContDiff hf).eval = f := by
  ext x
  rfl

/-- Pointwise evaluation formula for `AbsSmoothForm.ofContDiff hf`. -/
@[grind =]
theorem eval_ofContDiff_apply {d n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ d f)
    (x : EuclideanSpace ℝ (Fin n)) :
    (ofContDiff hf).eval x = f x := by rfl

end AbsSmoothForm

/-- Every $C^d$ smooth function (`1 ≤ d`) is $C^d$ abs-smooth. -/
theorem IsAbsSmooth.of_contDiff {d n : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ d f) : IsAbsSmooth d f := by
  have hev := AbsSmoothForm.eval_ofContDiff hf
  rw [← hev]
  exact (AbsSmoothForm.ofContDiff hf).isAbsSmooth hd

namespace AbsSmoothForm

/-- Canonical embedding of an abs-linear form `A : AbsLinearForm n s` as a $C^d$ abs-smooth form. -/
noncomputable def ofAbsLinear (d : ℕ) {n s : ℕ} (A : AbsLinearForm n s) :
    AbsSmoothForm d n s where
  switchFun p :=
    A.constSwitch + euclidMulVec A.inputMat p.1 +
      euclidMulVec A.linSwitch p.2.1 + euclidMulVec A.absSwitch p.2.2
  outFun p := A.constVal + inner ℝ A.linInput p.1 + inner ℝ A.linOut p.2
  contDiff_switchFun := by
    have h1 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ×
          EuclideanSpace ℝ (Fin s) ↦ euclidMulVec A.inputMat p.1) :=
      A.inputMat.toEuclideanLin.toContinuousLinearMap.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ×
          EuclideanSpace ℝ (Fin s) ↦ euclidMulVec A.linSwitch p.2.1) :=
      A.linSwitch.toEuclideanLin.toContinuousLinearMap.contDiff.comp
        (contDiff_fst.comp contDiff_snd)
    have h3 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ×
          EuclideanSpace ℝ (Fin s) ↦ euclidMulVec A.absSwitch p.2.2) :=
      A.absSwitch.toEuclideanLin.toContinuousLinearMap.contDiff.comp
        (contDiff_snd.comp contDiff_snd)
    exact ((contDiff_const.add h1).add h2).add h3
  contDiff_outFun := by
    have h1 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
          inner ℝ A.linInput p.1) :=
      (innerSL ℝ A.linInput).contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
          inner ℝ A.linOut p.2) :=
      (innerSL ℝ A.linOut).contDiff.comp contDiff_snd
    exact (contDiff_const.add h1).add h2
  strictLowerTriangular i x z z' w w' h := by
    simp only [PiLp.add_apply, euclidMulVec_apply]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j < i
      · rw [(h j hji).1]
      · rw [A.linSwitch_strictLower i j (not_lt.mp hji), zero_mul, zero_mul]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j < i
      · rw [(h j hji).2]
      · rw [A.absSwitch_strictLower i j (not_lt.mp hji), zero_mul, zero_mul]

/-- Switching map formula for `AbsSmoothForm.ofAbsLinear d A`. -/
theorem switchFun_ofAbsLinear (d : ℕ) {n s : ℕ} (A : AbsLinearForm n s) :
    (ofAbsLinear d A).switchFun = fun p ↦
      A.constSwitch + euclidMulVec A.inputMat p.1 +
        euclidMulVec A.linSwitch p.2.1 + euclidMulVec A.absSwitch p.2.2 := by
  rfl

/-- Output map formula for `AbsSmoothForm.ofAbsLinear d A`. -/
theorem outFun_ofAbsLinear (d : ℕ) {n s : ℕ} (A : AbsLinearForm n s) :
    (ofAbsLinear d A).outFun = fun p ↦
      A.constVal + inner ℝ A.linInput p.1 + inner ℝ A.linOut p.2 := by
  rfl

/-- The switching vector map of `AbsSmoothForm.ofAbsLinear d A` coincides with `A.switchVec`. -/
theorem switchVec_ofAbsLinear (d : ℕ) {n s : ℕ} (A : AbsLinearForm n s) :
    (ofAbsLinear d A).switchVec = A.switchVec := by
  funext x
  symm
  exact (ofAbsLinear d A).eq_switchVec_of_fixedPoint x (A.switchVec_eq x)

/-- Scalar evaluation of `AbsSmoothForm.ofAbsLinear d A` coincides with `A.eval`. -/
theorem eval_ofAbsLinear (d : ℕ) {n s : ℕ} (A : AbsLinearForm n s) :
    (ofAbsLinear d A).eval = A.eval := by
  funext x
  rw [eval_def, switchVec_ofAbsLinear, AbsLinearForm.eval_def]
  rfl

/-- Pointwise evaluation formula for `AbsSmoothForm.ofAbsLinear d A`. -/
@[grind =]
theorem eval_ofAbsLinear_apply (d : ℕ) {n s : ℕ} (A : AbsLinearForm n s)
    (x : EuclideanSpace ℝ (Fin n)) :
    (ofAbsLinear d A).eval x = A.eval x :=
  congrFun (eval_ofAbsLinear d A) x

end AbsSmoothForm

/-- Every abs-linear form defines a $C^d$ abs-smooth function for all `d : ℕ`. -/
theorem AbsLinearForm.isAbsSmooth (d : ℕ) {n s : ℕ} (A : AbsLinearForm n s) :
    IsAbsSmooth d A.eval :=
  ⟨let ⟨_, hK⟩ := A.exists_lipschitzWith_eval; hK.locallyLipschitz,
    s, AbsSmoothForm.ofAbsLinear d A, AbsSmoothForm.eval_ofAbsLinear d A⟩

/-! ### Algebraic and lattice closure properties of `IsAbsSmooth` -/

namespace AbsSmoothForm

section Combinators

variable {d n s s₁ s₂ : ℕ}

/-- Scalar multiplication of an abs-smooth form `R` by `c : ℝ`. -/
def smul (c : ℝ) (R : AbsSmoothForm d n s) : AbsSmoothForm d n s where
  switchFun := R.switchFun
  outFun p := c * R.outFun p
  contDiff_switchFun := R.contDiff_switchFun
  contDiff_outFun := contDiff_const.mul R.contDiff_outFun
  strictLowerTriangular := R.strictLowerTriangular

@[simp]
private lemma switchVec_smul (c : ℝ) (R : AbsSmoothForm d n s) :
    (R.smul c).switchVec = R.switchVec := by
  funext x
  symm
  exact (R.smul c).eq_switchVec_of_fixedPoint x (R.switchVec_eq x)

@[simp]
private lemma eval_smul (c : ℝ) (R : AbsSmoothForm d n s) :
    (R.smul c).eval = c • R.eval := by
  funext x
  rw [eval_def, switchVec_smul, Pi.smul_apply, eval_def, smul_eq_mul]
  rfl

private noncomputable def projLeft (z : EuclideanSpace ℝ (Fin (s₁ + s₂))) :
    EuclideanSpace ℝ (Fin s₁) :=
  WithLp.toLp 2 fun i ↦ z (finSumFinEquiv (Sum.inl i))

private noncomputable def projRight (z : EuclideanSpace ℝ (Fin (s₁ + s₂))) :
    EuclideanSpace ℝ (Fin s₂) :=
  WithLp.toLp 2 fun j ↦ z (finSumFinEquiv (Sum.inr j))

private noncomputable def combineVec (z₁ : EuclideanSpace ℝ (Fin s₁))
    (z₂ : EuclideanSpace ℝ (Fin s₂)) : EuclideanSpace ℝ (Fin (s₁ + s₂)) :=
  WithLp.toLp 2 fun k ↦ Sum.elim (fun i ↦ z₁ i) (fun j ↦ z₂ j) (finSumFinEquiv.symm k)

private lemma contDiff_projLeft : ContDiff ℝ d (projLeft (s₁ := s₁) (s₂ := s₂)) := by
  let L : EuclideanSpace ℝ (Fin (s₁ + s₂)) →ₗ[ℝ] EuclideanSpace ℝ (Fin s₁) :=
    { toFun := projLeft
      map_add' := fun u v ↦ by ext i; rfl
      map_smul' := fun c u ↦ by ext i; rfl }
  exact L.toContinuousLinearMap.contDiff

private lemma contDiff_projRight : ContDiff ℝ d (projRight (s₁ := s₁) (s₂ := s₂)) := by
  let L : EuclideanSpace ℝ (Fin (s₁ + s₂)) →ₗ[ℝ] EuclideanSpace ℝ (Fin s₂) :=
    { toFun := projRight
      map_add' := fun u v ↦ by ext j; rfl
      map_smul' := fun c u ↦ by ext j; rfl }
  exact L.toContinuousLinearMap.contDiff

private lemma contDiff_combineVec {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f₁ : α → EuclideanSpace ℝ (Fin s₁)} {f₂ : α → EuclideanSpace ℝ (Fin s₂)}
    (hf₁ : ContDiff ℝ d f₁) (hf₂ : ContDiff ℝ d f₂) :
    ContDiff ℝ d (fun y ↦ combineVec (f₁ y) (f₂ y)) := by
  let L₁ : EuclideanSpace ℝ (Fin s₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin (s₁ + s₂)) :=
    { toFun := fun z₁ ↦ combineVec z₁ 0
      map_add' := fun u v ↦ by
        ext k; cases hk : finSumFinEquiv.symm k <;> simp [combineVec, hk]
      map_smul' := fun c u ↦ by
        ext k; cases hk : finSumFinEquiv.symm k <;> simp [combineVec, hk] }
  let L₂ : EuclideanSpace ℝ (Fin s₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin (s₁ + s₂)) :=
    { toFun := fun z₂ ↦ combineVec 0 z₂
      map_add' := fun u v ↦ by
        ext k; cases hk : finSumFinEquiv.symm k <;> simp [combineVec, hk]
      map_smul' := fun c u ↦ by
        ext k; cases hk : finSumFinEquiv.symm k <;> simp [combineVec, hk] }
  have hsum : (fun y ↦ combineVec (f₁ y) (f₂ y)) =
      fun y ↦ L₁.toContinuousLinearMap (f₁ y) + L₂.toContinuousLinearMap (f₂ y) := by
    ext y k
    change (combineVec (f₁ y) (f₂ y)).ofLp k =
      (combineVec (f₁ y) 0).ofLp k + (combineVec 0 (f₂ y)).ofLp k
    simp only [combineVec, PiLp.toLp_apply, PiLp.zero_apply]
    cases hk : finSumFinEquiv.symm k <;> simp
  rw [hsum]
  exact (L₁.toContinuousLinearMap.contDiff.comp hf₁).add
    (L₂.toContinuousLinearMap.contDiff.comp hf₂)

/-- Direct-sum addition of two abs-smooth forms `R₁` and `R₂` with `s₁ + s₂` switching
variables. -/
noncomputable def add (R₁ : AbsSmoothForm d n s₁) (R₂ : AbsSmoothForm d n s₂) :
    AbsSmoothForm d n (s₁ + s₂) where
  switchFun p :=
    combineVec
      (R₁.switchFun (p.1, projLeft p.2.1, projLeft p.2.2))
      (R₂.switchFun (p.1, projRight p.2.1, projRight p.2.2))
  outFun p := R₁.outFun (p.1, projLeft p.2) + R₂.outFun (p.1, projRight p.2)
  contDiff_switchFun := by
    have h1 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (s₁ + s₂)) ×
          EuclideanSpace ℝ (Fin (s₁ + s₂)) ↦
          R₁.switchFun (p.1, projLeft p.2.1, projLeft p.2.2)) :=
      R₁.contDiff_switchFun.comp
        (contDiff_fst.prodMk
          ((contDiff_projLeft.comp (contDiff_fst.comp contDiff_snd)).prodMk
            (contDiff_projLeft.comp (contDiff_snd.comp contDiff_snd))))
    have h2 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (s₁ + s₂)) ×
          EuclideanSpace ℝ (Fin (s₁ + s₂)) ↦
          R₂.switchFun (p.1, projRight p.2.1, projRight p.2.2)) :=
      R₂.contDiff_switchFun.comp
        (contDiff_fst.prodMk
          ((contDiff_projRight.comp (contDiff_fst.comp contDiff_snd)).prodMk
            (contDiff_projRight.comp (contDiff_snd.comp contDiff_snd))))
    exact contDiff_combineVec h1 h2
  contDiff_outFun :=
    (R₁.contDiff_outFun.comp (contDiff_fst.prodMk (contDiff_projLeft.comp contDiff_snd))).add
      (R₂.contDiff_outFun.comp (contDiff_fst.prodMk (contDiff_projRight.comp contDiff_snd)))
  strictLowerTriangular k x z z' w w' h := by
    simp only [combineVec, PiLp.toLp_apply]
    rcases hk : finSumFinEquiv.symm k with i | j
    · have hk_eq : k = finSumFinEquiv (Sum.inl i) := finSumFinEquiv.symm_apply_eq.mp hk
      simp only [Sum.elim_inl]
      refine R₁.strictLowerTriangular i x _ _ _ _ fun i' hi' ↦ ?_
      have hlt : finSumFinEquiv (Sum.inl i') < k := by
        rw [hk_eq]
        exact Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hi')
      exact h _ hlt
    · have hk_eq : k = finSumFinEquiv (Sum.inr j) := finSumFinEquiv.symm_apply_eq.mp hk
      simp only [Sum.elim_inr]
      refine R₂.strictLowerTriangular j x _ _ _ _ fun j' hj' ↦ ?_
      have hlt : finSumFinEquiv (Sum.inr j') < k := by
        rw [hk_eq]
        exact Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hj')
      exact h _ hlt

@[simp]
private lemma switchVec_add (R₁ : AbsSmoothForm d n s₁) (R₂ : AbsSmoothForm d n s₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    (R₁.add R₂).switchVec x = combineVec (R₁.switchVec x) (R₂.switchVec x) := by
  symm
  refine (R₁.add R₂).eq_switchVec_of_fixedPoint x ?_
  have hpl : projLeft (combineVec (R₁.switchVec x) (R₂.switchVec x)) = R₁.switchVec x := by
    ext i; simp [projLeft, combineVec]
  have hpr : projRight (combineVec (R₁.switchVec x) (R₂.switchVec x)) = R₂.switchVec x := by
    ext j; simp [projRight, combineVec]
  have hpal :
      projLeft (euclidAbs (combineVec (R₁.switchVec x) (R₂.switchVec x))) =
        euclidAbs (R₁.switchVec x) := by
    ext i; simp [projLeft, combineVec]
  have hpar :
      projRight (euclidAbs (combineVec (R₁.switchVec x) (R₂.switchVec x))) =
        euclidAbs (R₂.switchVec x) := by
    ext j; simp [projRight, combineVec]
  ext k
  change (combineVec (R₁.switchVec x) (R₂.switchVec x)) k =
    (combineVec
      (R₁.switchFun (x, projLeft (combineVec (R₁.switchVec x) (R₂.switchVec x)),
        projLeft (euclidAbs (combineVec (R₁.switchVec x) (R₂.switchVec x)))))
      (R₂.switchFun (x, projRight (combineVec (R₁.switchVec x) (R₂.switchVec x)),
        projRight (euclidAbs (combineVec (R₁.switchVec x) (R₂.switchVec x)))))) k
  rw [hpl, hpr, hpal, hpar]
  simp only [combineVec, PiLp.toLp_apply]
  cases finSumFinEquiv.symm k with
  | inl i =>
      simp only [Sum.elim_inl]
      exact congrFun (congrArg WithLp.ofLp (R₁.switchVec_eq x)) i
  | inr j =>
      simp only [Sum.elim_inr]
      exact congrFun (congrArg WithLp.ofLp (R₂.switchVec_eq x)) j

@[simp]
private lemma eval_add (R₁ : AbsSmoothForm d n s₁) (R₂ : AbsSmoothForm d n s₂) :
    (R₁.add R₂).eval = R₁.eval + R₂.eval := by
  funext x
  have hpl : projLeft (combineVec (R₁.switchVec x) (R₂.switchVec x)) = R₁.switchVec x := by
    ext i; simp [projLeft, combineVec]
  have hpr : projRight (combineVec (R₁.switchVec x) (R₂.switchVec x)) = R₂.switchVec x := by
    ext j; simp [projRight, combineVec]
  rw [eval_def, switchVec_add, Pi.add_apply, eval_def, eval_def]
  simp [add, hpl, hpr]

private noncomputable def projInit (z : EuclideanSpace ℝ (Fin (s + 2))) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun i ↦ z (Fin.castAdd 2 i)

private noncomputable def extendTwo (z : EuclideanSpace ℝ (Fin s)) (a b : ℝ) :
    EuclideanSpace ℝ (Fin (s + 2)) :=
  WithLp.toLp 2 fun k ↦
    if h : k.val < s then z ⟨k.val, h⟩
    else if k.val = s then a else b

private lemma contDiff_projInit : ContDiff ℝ d (projInit (s := s)) := by
  let L : EuclideanSpace ℝ (Fin (s + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) :=
    { toFun := projInit
      map_add' := fun u v ↦ by ext i; rfl
      map_smul' := fun c u ↦ by ext i; rfl }
  exact L.toContinuousLinearMap.contDiff

private lemma contDiff_extendTwo {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : α → EuclideanSpace ℝ (Fin s)} {a b : α → ℝ}
    (hf : ContDiff ℝ d f) (ha : ContDiff ℝ d a) (hb : ContDiff ℝ d b) :
    ContDiff ℝ d (fun y ↦ extendTwo (f y) (a y) (b y)) := by
  let L₀ : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ (Fin (s + 2)) :=
    { toFun := fun z ↦ extendTwo z 0 0
      map_add' := fun u v ↦ by
        ext k; simp only [extendTwo, PiLp.add_apply, PiLp.toLp_apply]; split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext k; simp only [extendTwo, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
        split_ifs <;> simp }
  let La : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (s + 2)) :=
    { toFun := fun r ↦ extendTwo 0 r 0
      map_add' := fun u v ↦ by
        ext k; simp only [extendTwo, PiLp.add_apply, PiLp.toLp_apply]; split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext k; simp only [extendTwo, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
        split_ifs <;> simp }
  let Lb : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (s + 2)) :=
    { toFun := fun r ↦ extendTwo 0 0 r
      map_add' := fun u v ↦ by
        ext k; simp only [extendTwo, PiLp.add_apply, PiLp.toLp_apply]; split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext k; simp only [extendTwo, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
        split_ifs <;> simp }
  have hsum : (fun y ↦ extendTwo (f y) (a y) (b y)) =
      fun y ↦ L₀.toContinuousLinearMap (f y) + La.toContinuousLinearMap (a y) +
        Lb.toContinuousLinearMap (b y) := by
    ext y k
    change (extendTwo (f y) (a y) (b y)).ofLp k =
      (extendTwo (f y) 0 0).ofLp k + (extendTwo 0 (a y) 0).ofLp k + (extendTwo 0 0 (b y)).ofLp k
    simp only [extendTwo, PiLp.toLp_apply, PiLp.zero_apply]
    split_ifs <;> ring
  rw [hsum]
  exact ((L₀.toContinuousLinearMap.contDiff.comp hf).add
    (La.toContinuousLinearMap.contDiff.comp ha)).add
    (Lb.toContinuousLinearMap.contDiff.comp hb)

/-- Absolute value of an abs-smooth form `R`, obtained by appending two switching variables
`z_s = R.eval x` and `z_{s+1} = |z_s|`. -/
noncomputable def absForm (R : AbsSmoothForm d n s) : AbsSmoothForm d n (s + 2) where
  switchFun p :=
    extendTwo
      (R.switchFun (p.1, projInit p.2.1, projInit p.2.2))
      (R.outFun (p.1, projInit p.2.1))
      (p.2.2 (Fin.natAdd s 0))
  outFun p := p.2 (Fin.natAdd s 1)
  contDiff_switchFun := by
    have h1 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (s + 2)) ×
          EuclideanSpace ℝ (Fin (s + 2)) ↦
          R.switchFun (p.1, projInit p.2.1, projInit p.2.2)) :=
      R.contDiff_switchFun.comp
        (contDiff_fst.prodMk
          ((contDiff_projInit.comp (contDiff_fst.comp contDiff_snd)).prodMk
            (contDiff_projInit.comp (contDiff_snd.comp contDiff_snd))))
    have h2 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (s + 2)) ×
          EuclideanSpace ℝ (Fin (s + 2)) ↦
          R.outFun (p.1, projInit p.2.1)) :=
      R.contDiff_outFun.comp
        (contDiff_fst.prodMk (contDiff_projInit.comp (contDiff_fst.comp contDiff_snd)))
    have h3 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (s + 2)) ×
          EuclideanSpace ℝ (Fin (s + 2)) ↦
          p.2.2 (Fin.natAdd s 0)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd s 0)).contDiff.comp
        (contDiff_snd.comp contDiff_snd)
    exact contDiff_extendTwo h1 h2 h3
  contDiff_outFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd s 1)).contDiff.comp contDiff_snd
  strictLowerTriangular k x z z' w w' h := by
    simp only [extendTwo, PiLp.toLp_apply]
    split_ifs with hks hkeq
    · refine R.strictLowerTriangular ⟨k.val, hks⟩ x _ _ _ _ fun j hj ↦ ?_
      have hlt : Fin.castAdd 2 j < k := Fin.lt_def.mpr hj
      exact h (Fin.castAdd 2 j) hlt
    · have hinit : projInit z = projInit z' := by
        ext j
        have hlt : Fin.castAdd 2 j < k := Fin.lt_def.mpr (by simp [hkeq])
        exact (h (Fin.castAdd 2 j) hlt).1
      rw [hinit]
    · have hlt : Fin.natAdd s 0 < k := Fin.lt_def.mpr (by simp; omega)
      exact (h (Fin.natAdd s 0) hlt).2

@[simp]
private lemma switchVec_absForm (R : AbsSmoothForm d n s) (x : EuclideanSpace ℝ (Fin n)) :
    R.absForm.switchVec x = extendTwo (R.switchVec x) (R.eval x) |R.eval x| := by
  symm
  refine R.absForm.eq_switchVec_of_fixedPoint x ?_
  have hpi : projInit (extendTwo (R.switchVec x) (R.eval x) |R.eval x|) = R.switchVec x := by
    ext i; simp [projInit, extendTwo]
  have hpai :
      projInit (euclidAbs (extendTwo (R.switchVec x) (R.eval x) |R.eval x|)) =
        euclidAbs (R.switchVec x) := by
    ext i; simp [projInit, extendTwo]
  ext k
  change (extendTwo (R.switchVec x) (R.eval x) |R.eval x|) k =
    (extendTwo
      (R.switchFun (x, projInit (extendTwo (R.switchVec x) (R.eval x) |R.eval x|),
        projInit (euclidAbs (extendTwo (R.switchVec x) (R.eval x) |R.eval x|))))
      (R.outFun (x, projInit (extendTwo (R.switchVec x) (R.eval x) |R.eval x|)))
      ((euclidAbs (extendTwo (R.switchVec x) (R.eval x) |R.eval x|)) (Fin.natAdd s 0))) k
  rw [hpi, hpai]
  simp only [extendTwo, PiLp.toLp_apply]
  split_ifs with hks hkeq
  · exact congrFun (congrArg WithLp.ofLp (R.switchVec_eq x)) ⟨k.val, hks⟩
  · rw [eval_def]
  · simp [euclidAbs_apply]

private lemma eval_absForm (R : AbsSmoothForm d n s) (x : EuclideanSpace ℝ (Fin n)) :
    R.absForm.eval x = |R.eval x| := by
  rw [eval_def, switchVec_absForm]
  simp [absForm, extendTwo]

end Combinators

end AbsSmoothForm

/-- Scalar multiples of $C^d$ abs-smooth functions (`1 ≤ d`) are $C^d$ abs-smooth. -/
theorem IsAbsSmooth.smul {d n : ℕ} (hd : 1 ≤ d) (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsAbsSmooth d f) : IsAbsSmooth d (c • f) := by
  rcases hf with ⟨_, s, R, rfl⟩
  simpa using (R.smul c).isAbsSmooth hd

/-- Sums of $C^d$ abs-smooth functions (`1 ≤ d`) are $C^d$ abs-smooth. -/
theorem IsAbsSmooth.add {d n : ℕ} (hd : 1 ≤ d) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsAbsSmooth d f) (hg : IsAbsSmooth d g) : IsAbsSmooth d (f + g) := by
  rcases hf with ⟨_, s₁, R₁, rfl⟩
  rcases hg with ⟨_, s₂, R₂, rfl⟩
  simpa using (R₁.add R₂).isAbsSmooth hd

/-- Negations of $C^d$ abs-smooth functions (`1 ≤ d`) are $C^d$ abs-smooth. -/
theorem IsAbsSmooth.neg {d n : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsAbsSmooth d f) : IsAbsSmooth d (-f) := by
  simpa using hf.smul hd (-1)

/-- Differences of $C^d$ abs-smooth functions (`1 ≤ d`) are $C^d$ abs-smooth. -/
theorem IsAbsSmooth.sub {d n : ℕ} (hd : 1 ≤ d) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsAbsSmooth d f) (hg : IsAbsSmooth d g) : IsAbsSmooth d (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hd (hg.neg hd)

/-- Pointwise absolute values of $C^d$ abs-smooth functions (`1 ≤ d`) are $C^d$ abs-smooth. -/
theorem IsAbsSmooth.abs {d n : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsAbsSmooth d f) : IsAbsSmooth d (fun x ↦ |f x|) := by
  rcases hf with ⟨_, s, R, rfl⟩
  rw [← funext R.eval_absForm]
  exact R.absForm.isAbsSmooth hd

/-- Pointwise binary maxima of $C^d$ abs-smooth functions (`1 ≤ d`) are $C^d$ abs-smooth. -/
theorem IsAbsSmooth.max {d n : ℕ} (hd : 1 ≤ d) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsAbsSmooth d f) (hg : IsAbsSmooth d g) :
    IsAbsSmooth d (fun x ↦ _root_.Max.max (f x) (g x)) := by
  have hmax : (fun x ↦ _root_.Max.max (f x) (g x)) =
      (1 / 2 : ℝ) • ((f + g) + fun x ↦ |(f - g) x|) := by
    ext x
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    cases le_total (f x) (g x) with
    | inl h =>
        rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    | inr h =>
        rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
  rw [hmax]
  exact ((hf.add hd hg).add hd ((hf.sub hd hg).abs hd)).smul hd (1 / 2)

/-- Pointwise binary minima of $C^d$ abs-smooth functions (`1 ≤ d`) are $C^d$ abs-smooth. -/
theorem IsAbsSmooth.min {d n : ℕ} (hd : 1 ≤ d) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsAbsSmooth d f) (hg : IsAbsSmooth d g) :
    IsAbsSmooth d (fun x ↦ _root_.Min.min (f x) (g x)) := by
  have hmin : (fun x ↦ _root_.Min.min (f x) (g x)) =
      (1 / 2 : ℝ) • ((f + g) - fun x ↦ |(f - g) x|) := by
    ext x
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    cases le_total (f x) (g x) with
    | inl h =>
        rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    | inr h =>
        rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
  rw [hmin]
  exact ((hf.add hd hg).sub hd ((hf.sub hd hg).abs hd)).smul hd (1 / 2)

/-- The rectified linear unit `x ↦ max (x i) 0` on `EuclideanSpace ℝ (Fin n)` is $C^d$ abs-smooth
for `1 ≤ d`. -/
theorem IsAbsSmooth.relu {d n : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦ _root_.Max.max (x i) 0) :=
  (IsAbsSmooth.of_contDiff hd (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).max hd
    (IsAbsSmooth.of_contDiff hd contDiff_const)

/-- The Euclidean $\ell^1$ norm `x ↦ ∑ i, |x i|` on `EuclideanSpace ℝ (Fin n)` is $C^d$ abs-smooth
for `1 ≤ d`. -/
theorem IsAbsSmooth.l1Norm {d n : ℕ} (hd : 1 ≤ d) :
    IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |x i|) := by
  suffices h : ∀ S : Finset (Fin n),
      IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ S, |x i|) from h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
      simpa using IsAbsSmooth.of_contDiff hd (f := fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
        contDiff_const
  | insert i s hi ih =>
      have hsum : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ insert i s, |x j|) =
          (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i|) +
            (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ s, |x j|) := by
        ext x
        exact Finset.sum_insert hi
      rw [hsum]
      exact
        ((IsAbsSmooth.of_contDiff hd (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).abs hd).add hd ih

/-! ### Multi-stage witness with essential and non-essential switching surfaces -/

section MultiStageWitness

/-- Three-stage abs-smooth form on `EuclideanSpace ℝ (Fin 1)` with `3` switching variables
`z_0 = x_0 + 1`, `z_1 = 3 x_0 + 1 + |z_0|`, and `z_2 = |z_0| + |z_1|`, representing
`f(x) = max(0, x_0, 2 x_0 + 1)`. -/
noncomputable def threeStageMaxAbsSmoothForm (d : ℕ) : AbsSmoothForm d 1 3 where
  switchFun p :=
    WithLp.toLp 2
      ![p.1 0 + 1,
        3 * p.1 0 + 1 + p.2.2 0,
        p.2.2 0 + p.2.2 1]
  outFun p := (1 / 4 : ℝ) * (3 * p.1 0 + 1 + p.2 2)
  contDiff_switchFun := by
    let c0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun p ↦ p.1 0 + 1
    let c1 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun p ↦ 3 * p.1 0 + 1 + p.2.2 0
    let c2 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun p ↦ p.2.2 0 + p.2.2 1
    have hx0 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ×
          EuclideanSpace ℝ (Fin 3) ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
    have hw0 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ×
          EuclideanSpace ℝ (Fin 3) ↦ p.2.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (contDiff_snd.comp contDiff_snd)
    have hw1 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ×
          EuclideanSpace ℝ (Fin 3) ↦ p.2.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (contDiff_snd.comp contDiff_snd)
    have hc0 : ContDiff ℝ d c0 := hx0.add contDiff_const
    have hc1 : ContDiff ℝ d c1 := ((contDiff_const.mul hx0).add contDiff_const).add hw0
    have hc2 : ContDiff ℝ d c2 := hw0.add hw1
    let L0 : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun r ↦ WithLp.toLp 2 ![r, 0, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
    let L1 : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun r ↦ WithLp.toLp 2 ![0, r, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
    let L2 : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun r ↦ WithLp.toLp 2 ![0, 0, r]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
    have hsum :
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ×
          EuclideanSpace ℝ (Fin 3) ↦
          WithLp.toLp 2 ![p.1 0 + 1, 3 * p.1 0 + 1 + p.2.2 0, p.2.2 0 + p.2.2 1]) =
        fun p ↦ L0.toContinuousLinearMap (c0 p) + L1.toContinuousLinearMap (c1 p) +
          L2.toContinuousLinearMap (c2 p) := by
      ext p i
      fin_cases i <;> simp [L0, L1, L2, c0, c1, c2]
    rw [hsum]
    exact ((L0.toContinuousLinearMap.contDiff.comp hc0).add
      (L1.toContinuousLinearMap.contDiff.comp hc1)).add
      (L2.toContinuousLinearMap.contDiff.comp hc2)
  contDiff_outFun := by
    have hx0 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
    have hz2 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ↦ p.2 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
    exact contDiff_const.mul (((contDiff_const.mul hx0).add contDiff_const).add hz2)
  strictLowerTriangular i x z z' w w' h := by
    fin_cases i
    · rfl
    · have h0 := (h 0 (by decide)).2
      simp [h0]
    · have h0 := (h 0 (by decide)).2
      have h1 := (h 1 (by decide)).2
      simp [h0, h1]

/-- Explicit coordinates of the three switching variables of `threeStageMaxAbsSmoothForm d`. -/
theorem threeStageMaxAbsSmoothForm_switchVec (d : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    (threeStageMaxAbsSmoothForm d).switchVec x 0 = x 0 + 1 ∧
      (threeStageMaxAbsSmoothForm d).switchVec x 1 = 3 * x 0 + 1 + |x 0 + 1| ∧
      (threeStageMaxAbsSmoothForm d).switchVec x 2 =
        |x 0 + 1| + |3 * x 0 + 1 + (|x 0 + 1|)| := by
  have hz0 : (threeStageMaxAbsSmoothForm d).switchVec x 0 = x 0 + 1 := by
    rw [(threeStageMaxAbsSmoothForm d).switchVec_eq x]
    rfl
  have hz1 : (threeStageMaxAbsSmoothForm d).switchVec x 1 = 3 * x 0 + 1 + |x 0 + 1| := by
    rw [(threeStageMaxAbsSmoothForm d).switchVec_eq x]
    have h1 : (threeStageMaxAbsSmoothForm d).switchFun
        (x, (threeStageMaxAbsSmoothForm d).switchVec x,
          euclidAbs ((threeStageMaxAbsSmoothForm d).switchVec x)) 1 =
        3 * x 0 + 1 + |(threeStageMaxAbsSmoothForm d).switchVec x 0| := rfl
    rw [h1, hz0]
  have hz2 : (threeStageMaxAbsSmoothForm d).switchVec x 2 =
      |x 0 + 1| + |3 * x 0 + 1 + (|x 0 + 1|)| := by
    rw [(threeStageMaxAbsSmoothForm d).switchVec_eq x]
    have h2 : (threeStageMaxAbsSmoothForm d).switchFun
        (x, (threeStageMaxAbsSmoothForm d).switchVec x,
          euclidAbs ((threeStageMaxAbsSmoothForm d).switchVec x)) 2 =
        |(threeStageMaxAbsSmoothForm d).switchVec x 0| +
          |(threeStageMaxAbsSmoothForm d).switchVec x 1| := rfl
    rw [h2, hz0, hz1]
  exact ⟨hz0, hz1, hz2⟩

/-- Scalar evaluation of `threeStageMaxAbsSmoothForm d` equals
`max 0 (max (x 0) (2 * x 0 + 1))`. -/
theorem threeStageMaxAbsSmoothForm_eval (d : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    (threeStageMaxAbsSmoothForm d).eval x = max 0 (max (x 0) (2 * x 0 + 1)) := by
  obtain ⟨_, _, hz2⟩ := threeStageMaxAbsSmoothForm_switchVec d x
  rw [AbsSmoothForm.eval_apply]
  change (1 / 4 : ℝ) * (3 * x 0 + 1 + (threeStageMaxAbsSmoothForm d).switchVec x 2) = _
  rw [hz2]
  by_cases h1 : x 0 + 1 < 0
  · have h2 : 3 * x 0 + 1 + |x 0 + 1| < 0 := by
      rw [abs_of_neg h1]
      linarith
    rw [abs_of_neg h2, abs_of_neg h1, max_eq_left (max_le (by linarith) (by linarith))]
    ring
  · push Not at h1
    rw [abs_of_nonneg h1]
    by_cases h2 : 3 * x 0 + 1 + (x 0 + 1) < 0
    · rw [abs_of_neg h2, max_eq_left (max_le (by linarith) (by linarith))]
      ring
    · push Not at h2
      rw [abs_of_nonneg h2, max_eq_right (by linarith : x 0 ≤ 2 * x 0 + 1),
        max_eq_right (by linarith : 0 ≤ 2 * x 0 + 1)]
      ring

/-- Although `z_0(-1) = 0`, the evaluation of `threeStageMaxAbsSmoothForm d` is differentiable at
`x = (-1)` (where it vanishes identically on a neighborhood). -/
theorem differentiableAt_threeStageMaxAbsSmoothForm (d : ℕ) :
    DifferentiableAt ℝ (threeStageMaxAbsSmoothForm d).eval (WithLp.toLp 2 ![-1]) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hev : (threeStageMaxAbsSmoothForm d).eval =ᶠ[nhds x₀] fun _ ↦ (0 : ℝ) := by
    have hball : Metric.ball x₀ (1 / 4 : ℝ) ∈ nhds x₀ := Metric.ball_mem_nhds x₀ (by norm_num)
    filter_upwards [hball] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx0 : |x 0 - (-1)| < 1 / 4 := by
      have hle : |x 0 - x₀ 0| ≤ ‖x - x₀‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using
          (AbsSmoothForm.lipschitzWith_coord_eval (0 : Fin 1)).dist_le_mul x x₀
      have hx00 : x₀ 0 = -1 := rfl
      rw [hx00] at hle
      linarith
    rw [threeStageMaxAbsSmoothForm_eval]
    obtain ⟨_, hhi⟩ := abs_lt.mp hx0
    rw [max_eq_left (max_le (by linarith) (by linarith))]
  exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev

/-- The evaluation of `threeStageMaxAbsSmoothForm d` is not differentiable at the active kink
`x = (-1/2)` (where `z_1(-1/2) = 0`). -/
theorem not_differentiableAt_threeStageMaxAbsSmoothForm (d : ℕ) :
    ¬ DifferentiableAt ℝ (threeStageMaxAbsSmoothForm d).eval
      (WithLp.toLp 2 ![-(1 / 2 : ℝ)]) := by
  intro hdiff
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t]
  have hemb_diff : DifferentiableAt ℝ emb (-(1 / 2 : ℝ)) := by
    let L : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := emb
        map_add' := fun u v ↦ by ext i; fin_cases i; simp [emb]
        map_smul' := fun c u ↦ by ext i; fin_cases i; simp [emb] }
    exact L.toContinuousLinearMap.differentiableAt
  have hdiff' : DifferentiableAt ℝ (threeStageMaxAbsSmoothForm d).eval (emb (-(1 / 2 : ℝ))) :=
    hdiff
  have hcomp : DifferentiableAt ℝ (fun t ↦ (threeStageMaxAbsSmoothForm d).eval (emb t))
      (-(1 / 2 : ℝ)) :=
    hdiff'.comp (-(1 / 2 : ℝ)) hemb_diff
  have hev : (fun t ↦ (threeStageMaxAbsSmoothForm d).eval (emb t)) =ᶠ[nhds (-(1 / 2 : ℝ))]
      fun t ↦ t + 1 / 2 + |t + 1 / 2| := by
    have hball : Metric.ball (-(1 / 2 : ℝ)) (1 / 4 : ℝ) ∈ nhds (-(1 / 2 : ℝ)) :=
      Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [hball] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    obtain ⟨hlo, _⟩ := abs_lt.mp ht
    rw [threeStageMaxAbsSmoothForm_eval]
    have hemb0 : emb t 0 = t := rfl
    rw [hemb0]
    by_cases hsign : t + 1 / 2 < 0
    · rw [abs_of_neg hsign, max_eq_left (max_le (by linarith) (by linarith))]
      ring
    · push Not at hsign
      rw [abs_of_nonneg hsign, max_eq_right (by linarith : t ≤ 2 * t + 1),
        max_eq_right (by linarith : 0 ≤ 2 * t + 1)]
      ring
  have hlin_abs : DifferentiableAt ℝ (fun t ↦ t + 1 / 2 + |t + 1 / 2|) (-(1 / 2 : ℝ)) :=
    hcomp.congr_of_eventuallyEq hev.symm
  have habs_shift : DifferentiableAt ℝ (fun t ↦ |t + 1 / 2|) (-(1 / 2 : ℝ)) := by
    have hsub := hlin_abs.sub ((differentiableAt_id).add (differentiableAt_const (1 / 2 : ℝ)))
    convert hsub using 1
    ext t
    simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    ring
  have habs0 : DifferentiableAt ℝ (fun u : ℝ ↦ |u|) 0 := by
    have hshift : DifferentiableAt ℝ (fun u : ℝ ↦ u - 1 / 2) 0 :=
      differentiableAt_id.sub (differentiableAt_const (1 / 2 : ℝ))
    have habs_shift' : DifferentiableAt ℝ (fun t ↦ |t + 1 / 2|) ((0 : ℝ) - 1 / 2) := by
      simpa using habs_shift
    have hc := habs_shift'.comp (0 : ℝ) hshift
    convert hc using 1
    ext u
    simp
  let c : ℝ := deriv (fun u : ℝ ↦ |u|) 0
  have hc : HasDerivAt (fun u : ℝ ↦ |u|) c 0 := habs0.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hc
  have hpos_seq : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop
      (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall fun k ↦ ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  have hneg0 : Filter.Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hneg_seq : Filter.Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1))) Filter.atTop
      (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hneg0, Filter.Eventually.of_forall fun k ↦ ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero]
    positivity
  have hc1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds c) := by
    refine (hc.comp hpos_seq).congr fun k ↦ ?_
    simp only [Function.comp_apply, zero_add, abs_zero, sub_zero, smul_eq_mul, one_div,
      inv_inv, abs_inv]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), mul_inv_cancel₀ (by positivity)]
  have hc2 : Filter.Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) Filter.atTop (nhds c) := by
    refine (hc.comp hneg_seq).congr fun k ↦ ?_
    simp only [Function.comp_apply, zero_add, abs_zero, sub_zero, smul_eq_mul, one_div,
      neg_inv, inv_inv, abs_neg, abs_inv]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    field_simp
  have h1 : (1 : ℝ) = c := tendsto_nhds_unique tendsto_const_nhds hc1
  have h2 : (-1 : ℝ) = c := tendsto_nhds_unique tendsto_const_nhds hc2
  linarith

end MultiStageWitness

end PaperLib.Optimization
