module

public import PaperLib.Algebra.LeftBrace.Retraction
public import PaperLib.Algebra.YangBaxter.SetTheoretic

/-!
# Six-Equation QYBE Characterizations, Dual Cycle Sets, and Finite Non-Degeneracy

This module develops the structural duality between Rump cycle sets and set-theoretic solutions of
the quantum Yang--Baxter equation (QYBE):

1. Six-equation QYBE/unitary and YBE characterizations (`YangBaxter.qybeExp`, `YangBaxter.qybeAct`,
   `YangBaxter.isQYBESolution_iff_three_eqs`, `YangBaxter.isUnitary_iff_two_eqs`,
   `YangBaxter.isYBESolution_iff_three_eqs`).
2. Bijective correspondence between arbitrary `YangBaxter.CycleSet` structures and left
   non-degenerate unitary QYBE solutions (`YangBaxter.IsLeftNondegenerateQYBE`,
   `YangBaxter.LeftNondegenerateUnitaryQYBE`, `YangBaxter.CycleSet.toQYBE`,
   `YangBaxter.CycleSet.equivLeftNondegenerateUnitaryQYBE`), together with sharp single-equation
   sufficiency theorems and sharpness counterexamples on `Bool`.
3. Dual cycle sets (`YangBaxter.CycleSet.IsDualOp`, `YangBaxter.CycleSet.isNondegenerate_tfae`,
   `YangBaxter.CycleSet.dualOp`, `YangBaxter.CycleSet.dualCycleSet`), the equivalence
   `YangBaxter.NondegenerateCycleSet.equivNondegUnitaryQYBE`, and coordinate-swap laws
   (`YangBaxter.isYBESolution_swap_conj`, `YangBaxter.isQYBESolution_comp_swap`).
4. Finite non-degeneracy (`YangBaxter.CycleSet.isNondegenerate_of_finite`) and Rump's infinite
   retraction equivalence (`YangBaxter.CycleSet.instIsNondegenerateRet_of_isNondegenerate`,
   `YangBaxter.CycleSet.retMul`,
   `YangBaxter.CycleSet.isNondegenerate_iff_isNondegenerateCycleSetMul_ret`).
5. Concrete degenerate, non-self-dual, and self-dual separation witnesses on `Int`, `ZMod 3`,
   `Fin 4`, and `Bool`.

## Main declarations

- `YangBaxter.qybeExp`, `YangBaxter.qybeAct`, `YangBaxter.isQYBESolution_iff_three_eqs`,
  `YangBaxter.isUnitary_iff_two_eqs`, `YangBaxter.isYBESolution_iff_three_eqs`: coordinate
  projections and six-equation QYBE/unitarity/YBE characterizations.
- `YangBaxter.IsLeftNondegenerateQYBE`, `YangBaxter.LeftNondegenerateUnitaryQYBE`,
  `YangBaxter.CycleSet.toQYBE`, `YangBaxter.CycleSet.toLeftNondegenerateUnitaryQYBE`,
  `YangBaxter.LeftNondegenerateUnitaryQYBE.toCycleSet`,
  `YangBaxter.CycleSet.equivLeftNondegenerateUnitaryQYBE`: canonical bijection between arbitrary
  cycle sets and left non-degenerate unitary QYBE solutions.
- `YangBaxter.isQYBESolution_of_isUnitary_of_bijective_exp_eq1`,
  `YangBaxter.isYBESolution_of_involutive_of_bijective_right_eq1`,
  `YangBaxter.isYBESolution_of_involutive_of_bijective_left_eq3`,
  `YangBaxter.isQYBESolution_of_isUnitary_of_bijective_act_eq3`,
  `YangBaxter.isQYBESolution_of_isUnitary_of_bijective_exp_of_injective_act_eq2`,
  `YangBaxter.isQYBESolution_of_isUnitary_of_bijective_exp_of_injective_sq_eq2`,
  `YangBaxter.isQYBESolution_of_isUnitary_of_bijective_exp_of_finite_eq2`,
  `YangBaxter.isYBESolution_of_involutive_of_eq2_of_bijective_left_or_right_of_finite`,
  `YangBaxter.isYBESolution_of_involutive_of_isLeftRightNondegenerate_of_one_eq`: sharp
  single-equation sufficiency criteria.
- `YangBaxter.CycleSet.IsDualOp`, `YangBaxter.CycleSet.isNondegenerate_tfae`,
  `YangBaxter.CycleSet.dualOp`, `YangBaxter.CycleSet.dualCycleSet`,
  `YangBaxter.CycleSet.toQYBE_dualCycleSet`, `YangBaxter.NondegUnitaryQYBE`,
  `YangBaxter.NondegenerateCycleSet.equivNondegUnitaryQYBE`: dual cycle sets and equivalence with
  non-degenerate unitary QYBE solutions.
- `YangBaxter.CycleSet.isNondegenerate_of_finite`,
  `YangBaxter.CycleSet.sigma_eq_iff_dualOp_eq`,
  `YangBaxter.CycleSet.instIsNondegenerateRet_of_isNondegenerate`,
  `YangBaxter.CycleSet.retMul`,
  `YangBaxter.CycleSet.isNondegenerate_iff_isNondegenerateCycleSetMul_ret`: finite non-degeneracy
  and infinite retraction characterization.

## References

* Pravin Bhandari, Miguel Córdoba, Jamie Henderson, Scott Warrander, *On the extraordinary
  construction of cycle sets by Wolfgang Rump*, arXiv:2106.05149 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace YangBaxter

/-! ### Section 1: Six-Equation QYBE/Unitary and YBE Characterizations -/

section SixEquations
variable {X : Type*}

/-- The first coordinate map $x^y = (R(x, y))_1$ of a QYBE candidate $R : X^2 \to X^2$. -/
def qybeExp (R : X × X → X × X) (x y : X) : X := (R (x, y)).1

/-- Definitional equality for `YangBaxter.qybeExp`. -/
lemma qybeExp_def (R : X × X → X × X) (x : X) : qybeExp R x = fun y ↦ (R (x, y)).1 := rfl

@[simp, grind =] lemma qybeExp_apply (R : X × X → X × X) (x y : X) :
    qybeExp R x y = (R (x, y)).1 := rfl

/-- The second coordinate map ${}^x y = (R(x, y))_2$ of a QYBE candidate $R : X^2 \to X^2$. -/
def qybeAct (R : X × X → X × X) (x y : X) : X := (R (x, y)).2

/-- Definitional equality for `YangBaxter.qybeAct`. -/
lemma qybeAct_def (R : X × X → X × X) (x : X) : qybeAct R x = fun y ↦ (R (x, y)).2 := rfl

@[simp, grind =] lemma qybeAct_apply (R : X × X → X × X) (x y : X) :
    qybeAct R x y = (R (x, y)).2 := rfl

/-- Decomposition of $R(x, y)$ into $(x^y, {}^x y)$. -/
theorem qybe_pair_eq (R : X × X → X × X) (x y : X) :
    R (x, y) = (qybeExp R x y, qybeAct R x y) := rfl

/-- Coordinatewise three-equation characterization of `YangBaxter.IsQYBESolution`. -/
theorem isQYBESolution_iff_three_eqs (R : X × X → X × X) :
    IsQYBESolution R ↔
      (∀ x y z : X, (R ((R (x, y)).1, z)).1 = (R ((R (x, (R (y, z)).2)).1, (R (y, z)).1)).1) ∧
      (∀ x y z : X, (R ((R (x, (R (y, z)).2)).1, (R (y, z)).1)).2 =
        (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).1) ∧
      (∀ x y z : X, (R (x, (R (y, z)).2)).2 =
        (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).2) := by
  rw [isQYBESolution_iff_bimag]; simp only [forall_and]

/-- Two-equation coordinatewise characterization of `YangBaxter.IsUnitary`. -/
theorem isUnitary_iff_two_eqs (R : X × X → X × X) :
    IsUnitary R ↔
      (∀ x y : X, (R ((R (x, y)).2, (R (x, y)).1)).2 = x) ∧
      (∀ x y : X, (R ((R (x, y)).2, (R (x, y)).1)).1 = y) := by
  rw [isUnitary_iff_forall]
  refine ⟨fun h ↦ ⟨fun x y ↦ congr_arg Prod.fst (h x y),
    fun x y ↦ congr_arg Prod.snd (h x y)⟩, fun ⟨h1, h2⟩ x y ↦ Prod.ext (h1 x y) (h2 x y)⟩

/-- Coordinatewise three-equation characterization of `YangBaxter.IsYBESolution`. -/
theorem isYBESolution_iff_three_eqs (r : X × X → X × X) :
    IsYBESolution r ↔
      (∀ x y z : X, ybeRight r x (ybeRight r y z) =
        ybeRight r (ybeRight r x y) (ybeRight r (ybeLeft r y x) z)) ∧
      (∀ x y z : X, ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
        ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y)) ∧
      (∀ x y z : X, ybeLeft r x (ybeLeft r y z) =
        ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z)) := by
  rw [isYBESolution_iff_isQYBESolution_swap_comp, isQYBESolution_iff_three_eqs]
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  simp only [← ybeLeft_apply, ← ybeRight_apply]
  exact and_congr ⟨fun h x y z ↦ h z y x, fun h x y z ↦ h z y x⟩ Iff.rfl

end SixEquations

/-! ### Section 2: Arbitrary Cycle Sets and Left Non-Degenerate Unitary QYBE Solutions -/

section LeftNondegenerateQYBE
variable {X : Type*}

/-- A map $R : X^2 \to X^2$ is **left non-degenerate** (in QYBE convention) if for every $y \in X$
the map $x \mapsto (R(x, y))_1$ is bijective. -/
def IsLeftNondegenerateQYBE (R : X × X → X × X) : Prop :=
  ∀ y : X, Function.Bijective (fun x ↦ (R (x, y)).1)

/-- Definitional equality for `YangBaxter.IsLeftNondegenerateQYBE`. -/
lemma isLeftNondegenerateQYBE_def (R : X × X → X × X) :
    IsLeftNondegenerateQYBE R = ∀ y : X, Function.Bijective (fun x ↦ (R (x, y)).1) := rfl

@[simp, grind =] lemma isLeftNondegenerateQYBE_iff (R : X × X → X × X) :
    IsLeftNondegenerateQYBE R ↔ ∀ y : X, Function.Bijective (fun x ↦ (R (x, y)).1) := Iff.rfl

/-- Equivalence between `Function.Involutive (Prod.swap ∘ R)` and `YangBaxter.IsUnitary R`. -/
theorem involutive_swap_comp_iff_isUnitary (R : X × X → X × X) :
    Function.Involutive (Prod.swap ∘ R) ↔ IsUnitary R := by
  have h : Prod.swap ∘ (Prod.swap ∘ R) = R := funext fun p ↦ Prod.swap_swap (R p)
  rw [← isUnitary_swap_comp_iff_involutive (Prod.swap ∘ R), h]

/-- A bundled left non-degenerate unitary set-theoretic solution of the QYBE on $X$. -/
structure LeftNondegenerateUnitaryQYBE (X : Type*) where
  /-- The underlying map $R : X \times X \to X \times X$. -/
  toFun : X × X → X × X
  /-- Proof that $R$ satisfies `YangBaxter.IsQYBESolution`. -/
  isQYBESolution' : IsQYBESolution toFun
  /-- Proof that $R$ satisfies `YangBaxter.IsUnitary`. -/
  isUnitary' : IsUnitary toFun
  /-- Proof that $x \mapsto (R(x, y))_1$ is bijective for every $y \in X$. -/
  bijective_exp' : IsLeftNondegenerateQYBE toFun

namespace LeftNondegenerateUnitaryQYBE
variable (R : LeftNondegenerateUnitaryQYBE X)

/-- `FunLike` instance coercing a `LeftNondegenerateUnitaryQYBE` to `X × X → X × X`. -/
instance instFunLike : FunLike (LeftNondegenerateUnitaryQYBE X) (X × X) (X × X) where
  coe s := s.toFun
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr

/-- Extensionality for `YangBaxter.LeftNondegenerateUnitaryQYBE`. -/
@[ext] lemma ext {R₁ R₂ : LeftNondegenerateUnitaryQYBE X}
    (h : ∀ p : X × X, R₁ p = R₂ p) : R₁ = R₂ := DFunLike.ext R₁ R₂ h

@[simp, grind =] lemma toFun_eq_coe : R.toFun = R := rfl

@[simp, grind =] lemma mk_coe (f : X × X → X × X) (h₁ : IsQYBESolution f) (h₂ : IsUnitary f)
    (h₃ : IsLeftNondegenerateQYBE f) (p : X × X) :
    (⟨f, h₁, h₂, h₃⟩ : LeftNondegenerateUnitaryQYBE X) p = f p := rfl

/-- Every `LeftNondegenerateUnitaryQYBE` satisfies `YangBaxter.IsQYBESolution`. -/
theorem isQYBESolution : IsQYBESolution R := R.isQYBESolution'

/-- Every `LeftNondegenerateUnitaryQYBE` satisfies `YangBaxter.IsUnitary`. -/
theorem isUnitary : IsUnitary R := R.isUnitary'

/-- Every `LeftNondegenerateUnitaryQYBE` satisfies `YangBaxter.IsLeftNondegenerateQYBE`. -/
theorem isLeftNondegenerateQYBE : IsLeftNondegenerateQYBE R := R.bijective_exp'

/-- The bijective first-coordinate permutation $x \mapsto (R(x, y))_1$ associated to $y \in X$. -/
noncomputable def expPerm (y : X) : Equiv.Perm X :=
  Equiv.ofBijective (fun x ↦ (R (x, y)).1) (R.bijective_exp' y)

/-- Definitional equality for `YangBaxter.LeftNondegenerateUnitaryQYBE.expPerm`. -/
lemma expPerm_def (y : X) :
    R.expPerm y = Equiv.ofBijective (fun x ↦ (R (x, y)).1) (R.bijective_exp' y) := rfl

@[simp, grind =] lemma expPerm_apply (x y : X) : R.expPerm y x = (R (x, y)).1 := rfl

end LeftNondegenerateUnitaryQYBE

/-- Conjugating $r : X^2 \to X^2$ by `Prod.swap` preserves `YangBaxter.IsYBESolution`. -/
theorem isYBESolution_swap_conj (r : X × X → X × X) :
    IsYBESolution (Prod.swap ∘ r ∘ Prod.swap) ↔ IsYBESolution r := by
  rw [isYBESolution_iff_forall, isYBESolution_iff_forall]
  have hL : ∀ x y z : X, map12 (Prod.swap ∘ r ∘ Prod.swap) (map23 (Prod.swap ∘ r ∘ Prod.swap)
      (map12 (Prod.swap ∘ r ∘ Prod.swap) (x, y, z))) =
      (fun t : X × X × X ↦ (t.2.2, t.2.1, t.1)) (map23 r (map12 r (map23 r (z, y, x)))) :=
    fun _ _ _ ↦ rfl
  have hR : ∀ x y z : X, map23 (Prod.swap ∘ r ∘ Prod.swap) (map12 (Prod.swap ∘ r ∘ Prod.swap)
      (map23 (Prod.swap ∘ r ∘ Prod.swap) (x, y, z))) =
      (fun t : X × X × X ↦ (t.2.2, t.2.1, t.1)) (map12 r (map23 r (map12 r (z, y, x)))) :=
    fun _ _ _ ↦ rfl
  constructor
  · intro h x y z
    have hx := h z y x; rw [hL, hR] at hx
    rcases Prod.ext_iff.mp hx with ⟨h1, h2⟩
    rcases Prod.ext_iff.mp h2 with ⟨h3, h4⟩
    exact (Prod.ext h4 (Prod.ext h3 h1)).symm
  · intro h x y z; rw [hL, hR, (h z y x).symm]

/-- Pre-composing $r : X^2 \to X^2$ with `Prod.swap` turns YBE into QYBE. -/
theorem isQYBESolution_comp_swap (r : X × X → X × X) :
    IsQYBESolution (r ∘ Prod.swap) ↔ IsYBESolution r := by
  have h : r ∘ Prod.swap = Prod.swap ∘ (Prod.swap ∘ r ∘ Prod.swap) :=
    funext fun p ↦ (Prod.swap_swap (r (Prod.swap p))).symm
  rw [h, ← isYBESolution_iff_isQYBESolution_swap_comp, isYBESolution_swap_conj]

namespace CycleSet

variable (X) in
/-- Rump's associated QYBE map $R(x, y) = (\sigma_y^{-1}(x), \sigma_y^{-1}(x) \cdot y)$. -/
def toQYBE [CycleSet X] (p : X × X) : X × X :=
  ((sigma p.2).symm p.1, sigma ((sigma p.2).symm p.1) p.2)

variable (X) in
/-- Definitional equality for `YangBaxter.CycleSet.toQYBE`. -/
lemma toQYBE_def [CycleSet X] (p : X × X) :
    toQYBE X p = ((sigma p.2).symm p.1, sigma ((sigma p.2).symm p.1) p.2) := rfl

@[simp, grind =] lemma toQYBE_apply [CycleSet X] (x y : X) :
    toQYBE X (x, y) = ((sigma y).symm x, sigma ((sigma y).symm x) y) := rfl

@[simp, grind =] lemma qybeExp_toQYBE [CycleSet X] (x y : X) :
    qybeExp (toQYBE X) x y = (sigma y).symm x := rfl

@[simp, grind =] lemma qybeAct_toQYBE [CycleSet X] (x y : X) :
    qybeAct (toQYBE X) x y = sigma ((sigma y).symm x) y := rfl

/-- Relation `toQYBE X = toYBE X ∘ Prod.swap`. -/
theorem toQYBE_eq_toYBE_swap [CycleSet X] : toQYBE X = toYBE X ∘ Prod.swap := rfl

/-- Relation `toYBE X = toQYBE X ∘ Prod.swap`. -/
theorem toYBE_eq_toQYBE_swap [CycleSet X] : toYBE X = toQYBE X ∘ Prod.swap :=
  funext fun ⟨_, _⟩ ↦ rfl

/-- For any cycle set $X$, `YangBaxter.CycleSet.toQYBE` is unitary. -/
theorem isUnitary_toQYBE [CycleSet X] : IsUnitary (toQYBE X) := by
  rw [isUnitary_iff_two_eqs]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
    simp only [toQYBE_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- For any cycle set $X$, `YangBaxter.CycleSet.toQYBE` is left non-degenerate. -/
theorem isLeftNondegenerateQYBE_toQYBE [CycleSet X] : IsLeftNondegenerateQYBE (toQYBE X) :=
  fun y ↦ (sigma y).symm.bijective

/-- For any cycle set $X$, `YangBaxter.CycleSet.toQYBE` satisfies `YangBaxter.IsQYBESolution`. -/
theorem isQYBESolution_toQYBE [CycleSet X] : IsQYBESolution (toQYBE X) := by
  rw [toQYBE_eq_toYBE_swap, isQYBESolution_comp_swap]; exact isYBESolution_toYBE

variable (X) in
/-- Bundled left non-degenerate unitary QYBE solution associated to an arbitrary cycle set $X$. -/
def toLeftNondegenerateUnitaryQYBE [CycleSet X] : LeftNondegenerateUnitaryQYBE X where
  toFun := toQYBE X; isQYBESolution' := isQYBESolution_toQYBE
  isUnitary' := isUnitary_toQYBE; bijective_exp' := isLeftNondegenerateQYBE_toQYBE

variable (X) in
/-- Definitional equality for `YangBaxter.CycleSet.toLeftNondegenerateUnitaryQYBE`. -/
lemma toLeftNondegenerateUnitaryQYBE_def [CycleSet X] :
    (toLeftNondegenerateUnitaryQYBE X : X × X → X × X) = toQYBE X := rfl

@[simp, grind =] lemma toLeftNondegenerateUnitaryQYBE_apply [CycleSet X] (x y : X) :
    toLeftNondegenerateUnitaryQYBE X (x, y) =
      ((sigma y).symm x, sigma ((sigma y).symm x) y) := rfl

end CycleSet

section SufficiencyTheorems

variable {X : Type*}

/-- Inverse left multiplication permutation $\sigma_y$ of a left non-degenerate map $R$. -/
noncomputable def expInvPerm (R : X × X → X × X)
    (hexp : IsLeftNondegenerateQYBE R) (y : X) : Equiv.Perm X :=
  (Equiv.ofBijective (fun x ↦ (R (x, y)).1) (hexp y)).symm

/-- Definitional equality for `YangBaxter.expInvPerm`. -/
lemma expInvPerm_def (R : X × X → X × X) (hexp : IsLeftNondegenerateQYBE R) (y : X) :
    expInvPerm R hexp y = (Equiv.ofBijective (fun x ↦ (R (x, y)).1) (hexp y)).symm := rfl

@[simp, grind =] lemma expInvPerm_symm_apply (R : X × X → X × X)
    (hexp : IsLeftNondegenerateQYBE R) (x y : X) :
    (expInvPerm R hexp y).symm x = (R (x, y)).1 := rfl

private lemma exp_expInvPerm {R : X × X → X × X} (hexp : IsLeftNondegenerateQYBE R) (y x : X) :
    (R (expInvPerm R hexp y x, y)).1 = x := (expInvPerm R hexp y).symm_apply_apply x

private lemma act_eq_expInvPerm {R : X × X → X × X} (hU : IsUnitary R)
    (hexp : IsLeftNondegenerateQYBE R) (x y : X) :
    (R (x, y)).2 = expInvPerm R hexp (R (x, y)).1 y :=
  (expInvPerm R hexp (R (x, y)).1).symm.injective
    ((((isUnitary_iff_two_eqs R).mp hU).2 x y).trans (exp_expInvPerm hexp (R (x, y)).1 y).symm)

private lemma cycle_eq_of_eq1 {R : X × X → X × X} (hU : IsUnitary R)
    (hexp : IsLeftNondegenerateQYBE R)
    (heq1 : ∀ x y z : X, (R ((R (x, y)).1, z)).1 =
      (R ((R (x, (R (y, z)).2)).1, (R (y, z)).1)).1) (a b c : X) :
    expInvPerm R hexp (expInvPerm R hexp a b) (expInvPerm R hexp a c) =
      expInvPerm R hexp (expInvPerm R hexp b a) (expInvPerm R hexp b c) := by
  let s := expInvPerm R hexp; let y := s a b; let x := s y (s a c)
  have hy1 : (R (y, a)).1 = b := exp_expInvPerm hexp a b
  have hy2 : (R (y, a)).2 = s b a := by rw [act_eq_expInvPerm hU hexp y a, hy1]
  have hx1 : (R (x, y)).1 = s a c := exp_expInvPerm hexp y (s a c)
  have h1 := heq1 x y a
  rw [hy1, hy2, hx1, exp_expInvPerm hexp a c] at h1
  have h2 : (s b).symm ((s (s b a)).symm x) = c := h1.symm
  have h3 := congr_arg (s (s b a)) (congr_arg (s b) h2)
  rwa [(s b).apply_symm_apply, (s (s b a)).apply_symm_apply] at h3

/-- A unitary left non-degenerate map $R : X^2 \to X^2$ satisfying `eq1` is a QYBE solution. -/
theorem isQYBESolution_of_isUnitary_of_bijective_exp_eq1 {R : X × X → X × X}
    (hU : IsUnitary R) (hexp : IsLeftNondegenerateQYBE R)
    (heq1 : ∀ x y z : X, (R ((R (x, y)).1, z)).1 =
      (R ((R (x, (R (y, z)).2)).1, (R (y, z)).1)).1) : IsQYBESolution R := by
  let cs : CycleSet X := ⟨expInvPerm R hexp, cycle_eq_of_eq1 hU hexp heq1⟩
  have hR : R = @CycleSet.toQYBE X cs := funext fun ⟨x, y⟩ ↦ by
    rw [CycleSet.toQYBE_apply]
    exact Prod.ext (expInvPerm_symm_apply R hexp x y).symm (act_eq_expInvPerm hU hexp x y)
  rw [hR]; exact @CycleSet.isQYBESolution_toQYBE X cs

/-- **YBE sufficiency for `eq1` with bijective right maps**: an involutive map $r$ with bijective
right maps $\rho_y$ satisfying the first braid equation is a Yang--Baxter solution. -/
theorem isYBESolution_of_involutive_of_bijective_right_eq1 {r : X × X → X × X}
    (hr : Function.Involutive r) (hrho : ∀ y : X, Function.Bijective (ybeRight r y))
    (heq1 : ∀ x y z : X, ybeRight r x (ybeRight r y z) =
      ybeRight r (ybeRight r x y) (ybeRight r (ybeLeft r y x) z)) : IsYBESolution r := by
  rw [isYBESolution_iff_isQYBESolution_swap_comp]
  refine isQYBESolution_of_isUnitary_of_bijective_exp_eq1
    ((isUnitary_swap_comp_iff_involutive r).mpr hr) hrho fun x y z ↦ ?_
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  simpa only [← ybeLeft_apply, ← ybeRight_apply] using heq1 z y x

/-- **YBE sufficiency for `eq3` with bijective left maps**: an involutive map $r$ with bijective
left maps $\lambda_x$ satisfying the third braid equation is a Yang--Baxter solution. -/
theorem isYBESolution_of_involutive_of_bijective_left_eq3 {r : X × X → X × X}
    (hr : Function.Involutive r) (hlam : ∀ x : X, Function.Bijective (ybeLeft r x))
    (heq3 : ∀ x y z : X, ybeLeft r x (ybeLeft r y z) =
      ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z)) : IsYBESolution r := by
  rw [← isYBESolution_swap_conj]
  refine isYBESolution_of_involutive_of_bijective_right_eq1
    (fun ⟨x, y⟩ ↦ by
      have h := hr (y, x); exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
    hlam fun x y z ↦ ?_
  simp only [ybeRight_apply, ybeLeft_apply, Function.comp_apply, Prod.swap_prod_mk,
    Prod.fst_swap, Prod.snd_swap]
  exact heq3 x y z

/-- **QYBE sufficiency for `eq3` with right non-degeneracy**: a unitary map $R$ with bijective
second-coordinate maps $y \mapsto (R(x, y))_2$ satisfying `eq3` is a QYBE solution. -/
theorem isQYBESolution_of_isUnitary_of_bijective_act_eq3 {R : X × X → X × X}
    (hU : IsUnitary R) (hact : ∀ x : X, Function.Bijective (fun y ↦ (R (x, y)).2))
    (heq3 : ∀ x y z : X, (R (x, (R (y, z)).2)).2 =
      (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).2) : IsQYBESolution R := by
  rw [isQYBESolution_iff_isYBESolution_swap_comp]
  refine isYBESolution_of_involutive_of_bijective_left_eq3
    ((involutive_swap_comp_iff_isUnitary R).mpr hU) hact fun x y z ↦ ?_
  simp only [ybeLeft_apply, ybeRight_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  exact heq3 x y z

/-- An involutive map $r : X^2 \to X^2$ with injective right maps $\rho_y$ satisfying `eq2`
automatically satisfies `eq3`. -/
theorem ybe_eq3_of_involutive_of_injective_right_eq2 {r : X × X → X × X}
    (hr : Function.Involutive r) (hrho : ∀ y : X, Function.Injective (ybeRight r y))
    (heq2 : ∀ x y z : X, ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
      ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y)) :
    ∀ x y z : X, ybeLeft r x (ybeLeft r y z) =
      ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z) := by
  intro x y z
  let a := ybeLeft r x y; let c := ybeLeft r (ybeRight r y x) z
  let m := ybeRight r c a; let u := ybeLeft r y z; let v := ybeRight r z y
  have hluv : ybeLeft r u v = y := congr_arg Prod.fst (hr (y, z))
  have hrvu : ybeRight r v u = z := congr_arg Prod.snd (hr (y, z))
  have hrme : ybeRight r m (ybeLeft r a c) = c := congr_arg Prod.snd (hr (a, c))
  have h2 := heq2 x u v
  rw [hluv, hrvu, heq2 x y z] at h2
  exact (hrho m (hrme.trans h2)).symm

/-- For a unitary left non-degenerate map $R$, `eq2` implies `eq3`. -/
theorem eq3_of_isUnitary_of_bijective_exp_eq2 {R : X × X → X × X}
    (hU : IsUnitary R) (hexp : IsLeftNondegenerateQYBE R)
    (heq2 : ∀ x y z : X, (R ((R (x, (R (y, z)).2)).1, (R (y, z)).1)).2 =
      (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).1) :
    ∀ x y z : X, (R (x, (R (y, z)).2)).2 =
      (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).2 := by
  have h3 := ybe_eq3_of_involutive_of_injective_right_eq2
    ((involutive_swap_comp_iff_isUnitary R).mpr hU) (fun y ↦ (hexp y).1)
    fun x y z ↦ by
      simp only [ybeLeft_apply, ybeRight_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      exact heq2 x y z
  intro x y z
  simpa only [ybeLeft_apply, ybeRight_apply, Function.comp_apply, Prod.fst_swap,
    Prod.snd_swap] using h3 x y z

/-- **QYBE sufficiency for `eq2` with injective right-hand action**: a unitary left non-degenerate
map $R$ satisfying `eq2` and injectivity of $y \mapsto (R(x, y))_2$ is a QYBE solution. -/
theorem isQYBESolution_of_isUnitary_of_bijective_exp_of_injective_act_eq2 {R : X × X → X × X}
    (hU : IsUnitary R) (hexp : IsLeftNondegenerateQYBE R)
    (hact : ∀ x : X, Function.Injective (fun y ↦ (R (x, y)).2))
    (heq2 : ∀ x y z : X, (R ((R (x, (R (y, z)).2)).1, (R (y, z)).1)).2 =
      (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).1) : IsQYBESolution R := by
  rw [isQYBESolution_iff_isYBESolution_swap_comp, isYBESolution_iff_three_eqs]
  have hr : Function.Involutive (Prod.swap ∘ R) := (involutive_swap_comp_iff_isUnitary R).mpr hU
  have heq2' : ∀ x y z : X,
      ybeLeft (Prod.swap ∘ R) (ybeRight (Prod.swap ∘ R) (ybeLeft (Prod.swap ∘ R) y z) x)
        (ybeRight (Prod.swap ∘ R) z y) =
      ybeRight (Prod.swap ∘ R) (ybeLeft (Prod.swap ∘ R) (ybeRight (Prod.swap ∘ R) y x) z)
        (ybeLeft (Prod.swap ∘ R) x y) := fun x y z ↦ by
    simp only [ybeLeft_apply, ybeRight_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    exact heq2 x y z
  refine ⟨fun x y z ↦ ?_, heq2',
    ybe_eq3_of_involutive_of_injective_right_eq2 hr (fun y ↦ (hexp y).1) heq2'⟩
  let r := Prod.swap ∘ R; let a := ybeLeft r z y; let b := ybeRight r y z
  let c := ybeLeft r b x; let d := ybeRight r x b; let u := ybeLeft r y x
  let v := ybeRight r x y; let s := ybeRight r u z; let m := ybeRight r c a
  let t := ybeRight r v s
  have hba : ybeRight r b a = y := congr_arg Prod.snd (hr (z, y))
  have hrab : ybeLeft r a b = z := congr_arg Prod.fst (hr (z, y))
  have hmt1 : ybeLeft r m t = s := by
    have hsv : r (s, v) = (m, t) := Prod.ext (heq2' z y x) rfl
    have hmt : r (m, t) = (s, v) := by rw [← hsv]; exact hr (s, v)
    have hfst : (r (m, t)).1 = (s, v).1 := congr_arg Prod.fst hmt
    exact hfst
  have h2 := heq2' a b x
  change ybeLeft r m d = ybeRight r (ybeLeft r (ybeRight r b a) x) (ybeLeft r a b) at h2
  rw [hba, hrab] at h2
  exact hact m (h2.trans hmt1.symm)

private lemma eq2_phi_identities {R : X × X → X × X} (hU : IsUnitary R)
    (hexp : IsLeftNondegenerateQYBE R)
    (heq2 : ∀ x y z : X, (R ((R (x, (R (y, z)).2)).1, (R (y, z)).1)).2 =
      (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).1) :
    let s := expInvPerm R hexp
    let Phi : X → X → X → X := fun y z t ↦ (s y).symm ((s (s y z)).symm (s (s z y) (s z t)))
    (∀ y z t : X, s (s y z) (s y (Phi y z t)) = s (s z y) (s z t)) ∧
    (∀ a b : X, s (s a b) (s a b) = s (s b a) (s b b)) ∧
    (∀ t z v : X, s (Phi t z v) (Phi t z v) = s v v) := by
  intro s Phi
  have hPhi_def : ∀ y z t : X, s (s y z) (s y (Phi y z t)) = s (s z y) (s z t) := fun y z t ↦ by
    dsimp only [Phi]; rw [(s y).apply_symm_apply, (s (s y z)).apply_symm_apply]
  have hPhi_swap : ∀ v z t : X, s (Phi v z t) v = s t (Phi t z v) := fun v z t ↦ by
    let x := s (s z v) (s z t); let y := s z v
    have hy1 : (R (y, z)).1 = v := exp_expInvPerm hexp z v
    have hy2 : (R (y, z)).2 = s v z := by rw [act_eq_expInvPerm hU hexp y z, hy1]
    have hx1 : (R (x, y)).1 = s z t := exp_expInvPerm hexp y (s z t)
    have hxy : (R (x, (R (y, z)).2)).1 = s v (Phi v z t) := by
      rw [hy2]; apply (s (s v z)).injective
      rw [← expInvPerm_symm_apply R hexp, (s (s v z)).apply_symm_apply, hPhi_def]
    have hxy2 : (R ((R (x, (R (y, z)).2)).1, (R (y, z)).1)).2 = s (Phi v z t) v := by
      rw [hy1, hxy, act_eq_expInvPerm hU hexp, ← expInvPerm_symm_apply R hexp,
        (s v).symm_apply_apply]
    have hx2 : (R (x, y)).2 = s (s z t) y := by rw [act_eq_expInvPerm hU hexp x y, hx1]
    have hxz2 : (R ((R (x, y)).1, z)).2 = s t z := by
      rw [hx1, act_eq_expInvPerm hU hexp, ← expInvPerm_symm_apply R hexp, (s z).symm_apply_apply]
    have hrhs : (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).1 = s t (Phi t z v) := by
      rw [hx2, hxz2]; apply (s (s t z)).injective
      rw [← expInvPerm_symm_apply R hexp, (s (s t z)).apply_symm_apply, hPhi_def]
    exact hxy2.symm.trans ((heq2 x y z).trans hrhs)
  have hPhi_diag : ∀ t z : X, Phi t z z = z := fun t z ↦ by
    have h := hPhi_swap z z t
    have hzz : Phi z z t = t := by
      dsimp only [Phi]; rw [(s (s z z)).symm_apply_apply, (s z).symm_apply_apply]
    rw [hzz] at h; exact ((s t).injective h).symm
  have hT_mul : ∀ a b : X, s (s a b) (s a b) = s (s b a) (s b b) := fun a b ↦ by
    have h := hPhi_def a b b; rwa [hPhi_diag a b] at h
  have hT_Phi : ∀ t z v : X, s (Phi t z v) (Phi t z v) = s v v := fun t z v ↦ by
    have h1 := congr_arg (fun w ↦ s w w) (hPhi_swap v z t)
    rw [hT_mul (Phi v z t) v, hT_mul t (Phi t z v), hPhi_swap t z v] at h1
    exact ((s (s v (Phi v z t))).injective h1).symm
  exact ⟨hPhi_def, hT_mul, hT_Phi⟩

/-- **QYBE sufficiency for `eq2` with injective squaring map**: a unitary left non-degenerate
map $R$ satisfying `eq2` with injective $T(x) = \sigma_x(x)$ is a QYBE solution. -/
theorem isQYBESolution_of_isUnitary_of_bijective_exp_of_injective_sq_eq2 {R : X × X → X × X}
    (hU : IsUnitary R) (hexp : IsLeftNondegenerateQYBE R)
    (heq2 : ∀ x y z : X, (R ((R (x, (R (y, z)).2)).1, (R (y, z)).1)).2 =
      (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).1)
    (hsq : Function.Injective (fun x ↦ expInvPerm R hexp x x)) : IsQYBESolution R := by
  rcases eq2_phi_identities hU hexp heq2 with ⟨hPhi_def, _, hT_Phi⟩
  let cs : CycleSet X := ⟨expInvPerm R hexp, fun a b c ↦ by
    have h := hPhi_def b a c; rw [hsq (hT_Phi b a c)] at h; exact h.symm⟩
  have hR : R = @CycleSet.toQYBE X cs := funext fun ⟨x, y⟩ ↦ by
    rw [CycleSet.toQYBE_apply]
    exact Prod.ext (expInvPerm_symm_apply R hexp x y).symm (act_eq_expInvPerm hU hexp x y)
  rw [hR]; exact @CycleSet.isQYBESolution_toQYBE X cs

/-- **QYBE sufficiency for `eq2` on finite carriers**: on any finite set $X$, a unitary left
non-degenerate map $R : X^2 \to X^2$ satisfying `eq2` is a QYBE solution. -/
theorem isQYBESolution_of_isUnitary_of_bijective_exp_of_finite_eq2 [Finite X] {R : X × X → X × X}
    (hU : IsUnitary R) (hexp : IsLeftNondegenerateQYBE R)
    (heq2 : ∀ x y z : X, (R ((R (x, (R (y, z)).2)).1, (R (y, z)).1)).2 =
      (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).1) : IsQYBESolution R := by
  let s := expInvPerm R hexp
  rcases eq2_phi_identities hU hexp heq2 with ⟨_, hT_mul, _⟩
  let T : X → X := fun x ↦ s x x
  have hmaps : ∀ y : X, ∀ w ∈ Set.range T, s y w ∈ Set.range T := by
    rintro y _ ⟨x, rfl⟩; refine ⟨s ((s x).symm y) x, ?_⟩
    dsimp only [T]; rw [hT_mul ((s x).symm y) x, (s x).apply_symm_apply]
  have hT_surj : Function.Surjective T := fun x ↦ by
    let f : Set.range T → Set.range T := fun w ↦ ⟨s x w.val, hmaps x w.val w.property⟩
    have hf_inj : Function.Injective f := fun w₁ w₂ h ↦
      Subtype.ext ((s x).injective (congr_arg Subtype.val h))
    obtain ⟨⟨w, hw_mem⟩, hw⟩ := (Finite.injective_iff_surjective.mp hf_inj) ⟨T x, ⟨x, rfl⟩⟩
    have hwx' : s x w = s x x := congr_arg Subtype.val hw
    rw [← (s x).injective hwx']; exact hw_mem
  exact isQYBESolution_of_isUnitary_of_bijective_exp_of_injective_sq_eq2 hU hexp heq2
    (Finite.surjective_iff_bijective.mp hT_surj).1

/-- **YBE sufficiency for `eq2` on finite carriers with left or right non-degeneracy**: on any
finite set $X$, an involutive map $r$ satisfying `eq2` with either bijective left maps or
bijective right maps is a Yang--Baxter solution. -/
theorem isYBESolution_of_involutive_of_eq2_of_bijective_left_or_right_of_finite [Finite X]
    {r : X × X → X × X} (hr : Function.Involutive r)
    (heq2 : ∀ x y z : X, ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
      ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y))
    (hbij : (∀ x : X, Function.Bijective (ybeLeft r x)) ∨
      (∀ y : X, Function.Bijective (ybeRight r y))) : IsYBESolution r := by
  rcases hbij with hL | hR
  · rw [← isYBESolution_swap_conj, isYBESolution_iff_isQYBESolution_swap_comp]
    refine isQYBESolution_of_isUnitary_of_bijective_exp_of_finite_eq2
      ((isUnitary_swap_comp_iff_involutive _).mpr fun ⟨x, y⟩ ↦ by
        have h := hr (y, x); exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
      hL fun x y z ↦ ?_
    simp only [Function.comp_apply, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]
    simp only [← ybeLeft_apply, ← ybeRight_apply]; exact (heq2 z y x).symm
  · rw [isYBESolution_iff_isQYBESolution_swap_comp]
    refine isQYBESolution_of_isUnitary_of_bijective_exp_of_finite_eq2
      ((isUnitary_swap_comp_iff_involutive r).mpr hr) hR fun x y z ↦ ?_
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    simpa only [← ybeLeft_apply, ← ybeRight_apply] using heq2 x y z

/-- **Single-equation YBE criterion for involutive non-degenerate maps**: for any involutive
left-right non-degenerate map $r$ (on an arbitrary carrier $X$), any single one of the three braid
equations suffices for `YangBaxter.IsYBESolution r`. -/
theorem isYBESolution_of_involutive_of_isLeftRightNondegenerate_of_one_eq {r : X × X → X × X}
    (hr : Function.Involutive r) (hnd : IsLeftRightNondegenerate r)
    (hone :
      (∀ x y z : X, ybeRight r x (ybeRight r y z) =
        ybeRight r (ybeRight r x y) (ybeRight r (ybeLeft r y x) z)) ∨
      (∀ x y z : X, ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
        ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y)) ∨
      (∀ x y z : X, ybeLeft r x (ybeLeft r y z) =
        ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z))) : IsYBESolution r := by
  rcases hone with h1 | h2 | h3
  · exact isYBESolution_of_involutive_of_bijective_right_eq1 hr hnd.2 h1
  · rw [isYBESolution_iff_isQYBESolution_swap_comp]
    refine isQYBESolution_of_isUnitary_of_bijective_exp_of_injective_act_eq2
      ((isUnitary_swap_comp_iff_involutive r).mpr hr) hnd.2 (fun x ↦ (hnd.1 x).1) fun x y z ↦ ?_
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    simpa only [← ybeLeft_apply, ← ybeRight_apply] using h2 x y z
  · exact isYBESolution_of_involutive_of_bijective_left_eq3 hr hnd.1 h3

end SufficiencyTheorems

section CycleSetEquivalence
variable {X : Type*}

/-- Extract the underlying `YangBaxter.CycleSet` structure from a
`YangBaxter.LeftNondegenerateUnitaryQYBE`. -/
@[instance_reducible] noncomputable def LeftNondegenerateUnitaryQYBE.toCycleSet
    (R : LeftNondegenerateUnitaryQYBE X) : CycleSet X where
  sigma y := (R.expPerm y).symm
  cycle_eq a b c := by
    let cs : CycleSet X := ⟨expInvPerm R R.isLeftNondegenerateQYBE,
      cycle_eq_of_eq1 R.isUnitary R.isLeftNondegenerateQYBE
        ((isQYBESolution_iff_three_eqs R).mp R.isQYBESolution).1⟩
    exact @CycleSet.cycle_eq X cs a b c

/-- Definitional equality for `YangBaxter.LeftNondegenerateUnitaryQYBE.toCycleSet`. -/
lemma LeftNondegenerateUnitaryQYBE.toCycleSet_def (R : LeftNondegenerateUnitaryQYBE X) :
    R.toCycleSet = ⟨fun y ↦ (R.expPerm y).symm, R.toCycleSet.cycle_eq⟩ := rfl

/-- Evaluation of `sigma` on `YangBaxter.LeftNondegenerateUnitaryQYBE.toCycleSet`. -/
lemma LeftNondegenerateUnitaryQYBE.toCycleSet_sigma_apply
    (R : LeftNondegenerateUnitaryQYBE X) (y x : X) :
    @CycleSet.sigma X R.toCycleSet y x = (R.expPerm y).symm x := rfl

/-- Evaluation of `(sigma y).symm` on `YangBaxter.LeftNondegenerateUnitaryQYBE.toCycleSet`. -/
lemma LeftNondegenerateUnitaryQYBE.toCycleSet_sigma_symm_apply
    (R : LeftNondegenerateUnitaryQYBE X) (y x : X) :
    (@CycleSet.sigma X R.toCycleSet y).symm x = (R (x, y)).1 := rfl

variable (X) in
/-- Rump's canonical bijection between arbitrary cycle sets on $X$ and left non-degenerate unitary
set-theoretic solutions of the QYBE on $X$. -/
noncomputable def CycleSet.equivLeftNondegenerateUnitaryQYBE :
    CycleSet X ≃ LeftNondegenerateUnitaryQYBE X where
  toFun cs := @CycleSet.toLeftNondegenerateUnitaryQYBE X cs
  invFun R := R.toCycleSet
  left_inv cs := by
    refine @CycleSet.ext X (@CycleSet.toLeftNondegenerateUnitaryQYBE X cs).toCycleSet cs
      fun y x ↦ ?_
    apply ((@CycleSet.toLeftNondegenerateUnitaryQYBE X cs).expPerm y).injective
    rw [LeftNondegenerateUnitaryQYBE.toCycleSet_sigma_apply, Equiv.apply_symm_apply]
    exact ((@CycleSet.sigma X cs y).symm_apply_apply x).symm
  right_inv R := LeftNondegenerateUnitaryQYBE.ext fun ⟨x, y⟩ ↦ by
    change @CycleSet.toQYBE X R.toCycleSet (x, y) = R (x, y)
    rw [@CycleSet.toQYBE_apply X R.toCycleSet]
    exact Prod.ext rfl (act_eq_expInvPerm R.isUnitary R.isLeftNondegenerateQYBE x y).symm

/-- Definitional equality for `YangBaxter.CycleSet.equivLeftNondegenerateUnitaryQYBE`. -/
lemma CycleSet.equivLeftNondegenerateUnitaryQYBE_def (X : Type*) :
    (CycleSet.equivLeftNondegenerateUnitaryQYBE X :
      CycleSet X → LeftNondegenerateUnitaryQYBE X) =
        fun cs ↦ @CycleSet.toLeftNondegenerateUnitaryQYBE X cs := rfl

@[simp, grind =] lemma CycleSet.equivLeftNondegenerateUnitaryQYBE_apply (cs : CycleSet X) :
    CycleSet.equivLeftNondegenerateUnitaryQYBE X cs =
      @CycleSet.toLeftNondegenerateUnitaryQYBE X cs := rfl

@[simp, grind =] lemma CycleSet.equivLeftNondegenerateUnitaryQYBE_symm_apply
    (R : LeftNondegenerateUnitaryQYBE X) :
    (CycleSet.equivLeftNondegenerateUnitaryQYBE X).symm R = R.toCycleSet := rfl

end CycleSetEquivalence
end LeftNondegenerateQYBE

/-! ### Section 3: Dual Cycle Sets and Non-Degenerate Unitary QYBE Solutions -/

section DualCycleSet
namespace CycleSet
variable (X : Type*) [CycleSet X]

/-- Predicate that $\odot : X \to X \to X$ is the **dual operation** to a cycle set $(X, \cdot)$,
satisfying $(x \cdot y) \odot (y \cdot x) = x$ and $(x \odot y) \cdot (y \odot x) = x$. -/
def IsDualOp (dual : X → X → X) : Prop :=
  (∀ x y : X, dual (sigma x y) (sigma y x) = x) ∧ (∀ x y : X, sigma (dual x y) (dual y x) = x)

/-- Definitional equality for `YangBaxter.CycleSet.IsDualOp`. -/
lemma isDualOp_def (dual : X → X → X) :
    IsDualOp X dual =
      ((∀ x y : X, dual (sigma x y) (sigma y x) = x) ∧
        (∀ x y : X, sigma (dual x y) (dual y x) = x)) := rfl

@[simp, grind =] lemma isDualOp_iff (dual : X → X → X) :
    IsDualOp X dual ↔
      (∀ x y : X, dual (sigma x y) (sigma y x) = x) ∧
        (∀ x y : X, sigma (dual x y) (dual y x) = x) := Iff.rfl

/-- Equivalence of non-degeneracy of a cycle set $X$, right-left non-degeneracy of `toQYBE X`,
and existence of a dual binary operation. -/
theorem isNondegenerate_tfae :
    List.TFAE [IsNondegenerate X, IsRightLeftNondegenerate (toQYBE X),
      ∃ dual : X → X → X, IsDualOp X dual] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨fun y ↦ (sigma y).symm.bijective, fun x ↦ @bijective_ybeRight_toYBE X _ h x⟩
  tfae_have 2 → 3 := fun hRL ↦ by
    let e : ∀ x : X, Equiv.Perm X :=
      fun x ↦ Equiv.ofBijective (fun y ↦ (toQYBE X (x, y)).2) (hRL.2 x)
    let dual : X → X → X := fun x y ↦ (e x).symm y
    refine ⟨dual, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · apply (e (sigma x y)).injective
      change (e (sigma x y)) ((e (sigma x y)).symm (sigma y x)) = (toQYBE X (sigma x y, x)).2
      rw [(e (sigma x y)).apply_symm_apply, toQYBE_apply, Equiv.symm_apply_apply]
    · have hact : (toQYBE X (x, dual x y)).2 = y := (e x).apply_symm_apply y
      let u := (sigma (dual x y)).symm x
      have hu : sigma (dual x y) u = x := (sigma (dual x y)).apply_symm_apply x
      have hact' : sigma u (dual x y) = y := hact
      have hdy : dual y x = u := by
        apply (e y).injective
        have h2 : (toQYBE X (y, u)).2 = x := by
          rw [toQYBE_apply, ← hact', Equiv.symm_apply_apply, hu]
        exact ((e y).apply_symm_apply x).trans h2.symm
      rw [hdy, hu]
  tfae_have 3 → 1 := fun ⟨dual, h1, h2⟩ ↦ by
    rw [isNondegenerate_iff]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun x ↦ dual x x, ⟨fun x ↦ h1 x x, fun x ↦ h2 x x⟩⟩
  tfae_finish

variable [IsNondegenerate X]

/-- The dual binary operation $x \odot y$ of a non-degenerate cycle set $X$, inverse to
$z \mapsto (R(x, z))_2 = \sigma_z^{-1}(x) \cdot z$. -/
noncomputable def dualOp (x y : X) : X := (ybeRightPerm X x).symm y

/-- Definitional equality for `YangBaxter.CycleSet.dualOp`. -/
lemma dualOp_def (x : X) : dualOp X x = (ybeRightPerm X x).symm := rfl

@[grind =] lemma dualOp_apply_act (x z : X) :
    dualOp X x ((toQYBE X (x, z)).2) = z := (ybeRightPerm X x).symm_apply_apply z

@[grind =] lemma act_dualOp (x y : X) :
    (toQYBE X (x, dualOp X x y)).2 = y := (ybeRightPerm X x).apply_symm_apply y

/-- The dual operation `YangBaxter.CycleSet.dualOp` satisfies `YangBaxter.CycleSet.IsDualOp`. -/
theorem isDualOp_dualOp : IsDualOp X (dualOp X) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have h : (toQYBE X (sigma x y, x)).2 = sigma y x := by
      simp only [toQYBE_apply, Equiv.symm_apply_apply]
    simpa only [h] using dualOp_apply_act X (sigma x y) x
  · let u := (sigma (dualOp X x y)).symm x
    have hu : sigma (dualOp X x y) u = x := (sigma (dualOp X x y)).apply_symm_apply x
    have hy : sigma u (dualOp X x y) = y := act_dualOp X x y
    have hdy : dualOp X y x = u := by
      apply (ybeRightPerm X y).injective
      have h2 : (toQYBE X (y, u)).2 = x := by
        rw [toQYBE_apply, ← hy, Equiv.symm_apply_apply, hu]
      exact (act_dualOp X y x).trans h2.symm
    rw [hdy, hu]

@[simp, grind =] lemma dualOp_sqMap (x : X) : dualOp X x x = (sqEquiv X).symm x :=
  (sqEquiv X).injective (by
    rw [sqEquiv_apply, (sqEquiv X).apply_symm_apply]; exact (isDualOp_dualOp X).2 x x)

/-- For a non-degenerate cycle set $X$, `YangBaxter.CycleSet.dualOp` defines a non-degenerate
cycle set multiplication. -/
theorem isNondegenerateCycleSetMul_dualOp : IsNondegenerateCycleSetMul (dualOp X) := by
  refine ⟨⟨fun x ↦ (ybeRightPerm X x).symm.bijective, fun x y z ↦ ?_⟩, ?_⟩
  · let z' := dualOp X y z; let u := dualOp X x y; let v := dualOp X (dualOp X y x) z'
    have hz' : (toQYBE X (y, z')).2 = z := act_dualOp X y z
    have hxu : (toQYBE X (x, u)).2 = y := act_dualOp X x y
    have hyx : dualOp X y x = (toQYBE X (x, u)).1 := by
      apply (ybeRightPerm X y).injective
      have hU := ((isUnitary_iff_two_eqs (toQYBE X)).mp isUnitary_toQYBE).1 x u
      rw [hxu] at hU; exact (act_dualOp X y x).trans hU.symm
    have hz : (toQYBE X ((toQYBE X (x, u)).1, v)).2 = z' := by
      rw [← hyx]; exact act_dualOp X (dualOp X y x) z'
    have heq3 := ((isQYBESolution_iff_three_eqs (toQYBE X)).mp isQYBESolution_toQYBE).2.2 x u v
    rw [hxu, hz, hz'] at heq3
    have h1 := congr_arg (dualOp X x) heq3; rw [dualOp_apply_act] at h1
    have h2 := congr_arg (dualOp X u) h1; rw [dualOp_apply_act] at h2
    exact h2.symm
  · exact Function.bijective_iff_has_inverse.mpr ⟨sqMap X,
      ⟨fun x ↦ (isDualOp_dualOp X).2 x x, fun x ↦ (isDualOp_dualOp X).1 x x⟩⟩

/-- The **dual non-degenerate cycle set** $(X, \odot)$ associated to $(X, \cdot)$. -/
noncomputable def dualCycleSet : NondegenerateCycleSet X where
  toCycleSet := ofIsCycleSetMul (isNondegenerateCycleSetMul_dualOp X).1
  bijective_sqMap := (isNondegenerateCycleSetMul_dualOp X).2

/-- Definitional equality for `YangBaxter.CycleSet.dualCycleSet`. -/
lemma dualCycleSet_def :
    dualCycleSet X = ⟨ofIsCycleSetMul (isNondegenerateCycleSetMul_dualOp X).1,
      (isNondegenerateCycleSetMul_dualOp X).2⟩ := rfl

@[simp, grind =] lemma dualCycleSet_sigma_apply (x y : X) :
    @sigma X (dualCycleSet X).toCycleSet x y = dualOp X x y := rfl

/-- Rump's QYBE solution of $(X, \odot)$ is $\tau_X \circ R \circ \tau_X$. -/
theorem toQYBE_dualCycleSet :
    @toQYBE X (dualCycleSet X).toCycleSet = Prod.swap ∘ toQYBE X ∘ Prod.swap := by
  ext ⟨x, y⟩
  · simp only [toQYBE_apply, Function.comp_apply, Prod.swap_prod_mk]
    apply (@sigma X (dualCycleSet X).toCycleSet y).injective
    rw [Equiv.apply_symm_apply, dualCycleSet_sigma_apply]; exact (dualOp_apply_act X y x).symm
  · dsimp only [Function.comp_apply, Prod.swap_prod_mk, Prod.snd_swap]
    rw [@toQYBE_apply X (dualCycleSet X).toCycleSet, dualCycleSet_sigma_apply]
    have hfst : (@sigma X (dualCycleSet X).toCycleSet y).symm x = (toQYBE X (y, x)).2 := by
      apply (@sigma X (dualCycleSet X).toCycleSet y).injective
      rw [Equiv.apply_symm_apply, dualCycleSet_sigma_apply, dualOp_apply_act]
    rw [hfst]
    apply (ybeRightPerm X (toQYBE X (y, x)).2).injective
    change (toQYBE X ((toQYBE X (y, x)).2, dualOp X (toQYBE X (y, x)).2 y)).2 =
      (toQYBE X ((toQYBE X (y, x)).2, (toQYBE X (y, x)).1)).2
    rw [act_dualOp]; exact (((isUnitary_iff_two_eqs (toQYBE X)).mp isUnitary_toQYBE).1 y x).symm

end CycleSet

/-- A bundled non-degenerate unitary set-theoretic solution of the QYBE on $X$. -/
structure NondegUnitaryQYBE (X : Type*) where
  /-- The underlying map $R : X \times X \to X \times X$. -/
  toFun : X × X → X × X
  /-- Proof that $R$ satisfies `YangBaxter.IsQYBESolution`. -/
  isQYBESolution' : IsQYBESolution toFun
  /-- Proof that $R$ satisfies `YangBaxter.IsUnitary`. -/
  isUnitary' : IsUnitary toFun
  /-- Proof that $R$ is right-left non-degenerate (`IsRightLeftNondegenerate`). -/
  isRightLeftNondegenerate' : IsRightLeftNondegenerate toFun

namespace NondegUnitaryQYBE
variable {X : Type*} (R : NondegUnitaryQYBE X)

/-- `FunLike` instance coercing a `NondegUnitaryQYBE` to `X × X → X × X`. -/
instance instFunLike : FunLike (NondegUnitaryQYBE X) (X × X) (X × X) where
  coe s := s.toFun; coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr

/-- Extensionality for `YangBaxter.NondegUnitaryQYBE`. -/
@[ext] lemma ext {R₁ R₂ : NondegUnitaryQYBE X}
    (h : ∀ p : X × X, R₁ p = R₂ p) : R₁ = R₂ := DFunLike.ext R₁ R₂ h

@[simp, grind =] lemma toFun_eq_coe : R.toFun = R := rfl

@[simp, grind =] lemma mk_coe (f : X × X → X × X) (h₁ : IsQYBESolution f) (h₂ : IsUnitary f)
    (h₃ : IsRightLeftNondegenerate f) (p : X × X) :
    (⟨f, h₁, h₂, h₃⟩ : NondegUnitaryQYBE X) p = f p := rfl

end NondegUnitaryQYBE

namespace NondegenerateCycleSet
variable {X : Type*}

/-- Bundled non-degenerate unitary QYBE solution associated to a `NondegenerateCycleSet`. -/
def toNondegUnitaryQYBE (cs : NondegenerateCycleSet X) : NondegUnitaryQYBE X where
  toFun := @CycleSet.toQYBE X cs.toCycleSet
  isQYBESolution' := @CycleSet.isQYBESolution_toQYBE X cs.toCycleSet
  isUnitary' := @CycleSet.isUnitary_toQYBE X cs.toCycleSet
  isRightLeftNondegenerate' :=
    ((@CycleSet.isNondegenerate_tfae X cs.toCycleSet).out 1 2).mp cs.instIsNondegenerate

/-- Definitional equality for `YangBaxter.NondegenerateCycleSet.toNondegUnitaryQYBE`. -/
lemma toNondegUnitaryQYBE_def (cs : NondegenerateCycleSet X) :
    (cs.toNondegUnitaryQYBE : X × X → X × X) = @CycleSet.toQYBE X cs.toCycleSet := rfl

@[simp, grind =] lemma toNondegUnitaryQYBE_apply (cs : NondegenerateCycleSet X) (x y : X) :
    cs.toNondegUnitaryQYBE (x, y) = ((cs.sigma y).symm x, cs.sigma ((cs.sigma y).symm x) y) := rfl

/-- Extract a bundled `NondegenerateCycleSet` from a `NondegUnitaryQYBE`. -/
noncomputable def ofNondegUnitaryQYBE (R : NondegUnitaryQYBE X) : NondegenerateCycleSet X :=
  let R₀ : LeftNondegenerateUnitaryQYBE X :=
    ⟨R, R.isQYBESolution', R.isUnitary', R.isRightLeftNondegenerate'.1⟩
  let cs₀ := R₀.toCycleSet
  have hR : R.toFun = @CycleSet.toQYBE X cs₀ := funext fun ⟨x, y⟩ ↦ by
    rw [@CycleSet.toQYBE_apply X cs₀]
    exact Prod.ext rfl (act_eq_expInvPerm R.isUnitary' R.isRightLeftNondegenerate'.1 x y)
  have hnd : @CycleSet.IsNondegenerate X cs₀ :=
    ((@CycleSet.isNondegenerate_tfae X cs₀).out 2 1).mp (hR ▸ R.isRightLeftNondegenerate')
  ⟨cs₀, hnd.bijective_sqMap⟩

variable (X) in
/-- Rump's canonical bijection between non-degenerate cycle sets on $X$ and non-degenerate unitary
set-theoretic solutions of the QYBE on $X$. -/
noncomputable def equivNondegUnitaryQYBE : NondegenerateCycleSet X ≃ NondegUnitaryQYBE X where
  toFun := toNondegUnitaryQYBE; invFun := ofNondegUnitaryQYBE
  left_inv cs := by
    ext y x
    let cs' := (ofNondegUnitaryQYBE (toNondegUnitaryQYBE cs)).toCycleSet
    have hsymm : ∀ a : X, (@CycleSet.sigma X cs' y).symm a = (cs.sigma y).symm a := fun _ ↦ rfl
    apply (cs.sigma y).symm.injective
    have h1 := (@CycleSet.sigma X cs' y).symm_apply_apply x
    rw [hsymm] at h1; exact h1.trans ((cs.sigma y).symm_apply_apply x).symm
  right_inv R := NondegUnitaryQYBE.ext fun ⟨x, y⟩ ↦ by
    change @CycleSet.toQYBE X (ofNondegUnitaryQYBE R).toCycleSet (x, y) = R (x, y)
    rw [@CycleSet.toQYBE_apply X (ofNondegUnitaryQYBE R).toCycleSet]
    exact Prod.ext rfl (act_eq_expInvPerm R.isUnitary' R.isRightLeftNondegenerate'.1 x y).symm

/-- Definitional equality for `YangBaxter.NondegenerateCycleSet.equivNondegUnitaryQYBE`. -/
lemma equivNondegUnitaryQYBE_def (X : Type*) :
    (equivNondegUnitaryQYBE X : NondegenerateCycleSet X → NondegUnitaryQYBE X) =
      toNondegUnitaryQYBE := rfl

@[simp, grind =] lemma equivNondegUnitaryQYBE_apply (cs : NondegenerateCycleSet X) :
    equivNondegUnitaryQYBE X cs = cs.toNondegUnitaryQYBE := rfl

@[simp, grind =] lemma equivNondegUnitaryQYBE_symm_apply (R : NondegUnitaryQYBE X) :
    (equivNondegUnitaryQYBE X).symm R = ofNondegUnitaryQYBE R := rfl

end NondegenerateCycleSet
end DualCycleSet

/-! ### Section 4: Finite Cycle Sets are Non-Degenerate and Infinite Retraction Equivalence -/

namespace CycleSet
section FiniteAndRetraction

/-- **Rump's finite non-degeneracy theorem**: every finite cycle set is non-degenerate. -/
theorem isNondegenerate_of_finite (X : Type*) [CycleSet X] [Finite X] : IsNondegenerate X := by
  refine isNondegenerate_iff_surjective.mpr fun x ↦ ?_
  have hmaps : ∀ y : X, ∀ w ∈ Set.range (sqMap X), sigma y w ∈ Set.range (sqMap X) := by
    rintro y _ ⟨a, rfl⟩; exact ⟨sigma ((sigma a).symm y) a, sqMap_sigma_symm_self y a⟩
  let f : Set.range (sqMap X) → Set.range (sqMap X) :=
      fun w ↦ ⟨sigma x w.val, hmaps x w.val w.property⟩
  have hf_inj : Function.Injective f := fun w₁ w₂ h ↦
    Subtype.ext ((sigma x).injective (congr_arg Subtype.val h))
  obtain ⟨⟨w, hw_mem⟩, hw⟩ := (Finite.injective_iff_surjective.mp hf_inj) ⟨sqMap X x, ⟨x, rfl⟩⟩
  have hwx : sigma x w = sigma x x := congr_arg Subtype.val hw
  rw [← (sigma x).injective hwx]; exact hw_mem

/-- Two elements of a non-degenerate cycle set have the same left multiplication if and only if
they have the same dual left multiplication. -/
theorem sigma_eq_iff_dualOp_eq {X : Type*} [CycleSet X] [IsNondegenerate X] (u v : X) :
    sigma u = sigma v ↔ dualOp X u = dualOp X v := by
  have hact : ∀ w z : X, sqMap X (dualOp X w z) = (sigma w).symm (sqMap X z) := fun w z ↦ by
    apply (sigma w).injective; rw [Equiv.apply_symm_apply]
    have hact' : sigma ((sigma (dualOp X w z)).symm w) (dualOp X w z) = z := act_dualOp X w z
    have h := sqMap_sigma_symm_self w (dualOp X w z); rw [hact'] at h; exact h.symm
  constructor
  · intro huv; ext z; exact IsNondegenerate.bijective_sqMap.1 (by rw [hact u z, hact v z, huv])
  · intro hduv; ext x
    have hd_sq : ∀ w : X,
        (sqEquiv X).symm x = dualOp X w ((sqEquiv X).symm (sigma w x)) := fun w ↦ by
      have hdsym : @sigma X (dualCycleSet X).toCycleSet
          ((@sigma X (dualCycleSet X).toCycleSet (sigma w x)).symm w) (sigma w x) = x := by
        have h2 := congr_arg Prod.snd (congr_fun (@toQYBE_dualCycleSet X _ _) (w, sigma w x))
        rw [@toQYBE_apply X (dualCycleSet X).toCycleSet] at h2
        simpa only [Function.comp_apply, Prod.swap_prod_mk, Prod.snd_swap, toQYBE_apply,
          Equiv.symm_apply_apply] using h2
      have hss := @sqMap_sigma_symm_self X (dualCycleSet X).toCycleSet w (sigma w x)
      have hsqd : ∀ c : X, @sqMap X (dualCycleSet X).toCycleSet c = (sqEquiv X).symm c := fun c ↦ by
        rw [@sqMap_apply X (dualCycleSet X).toCycleSet, dualCycleSet_sigma_apply, dualOp_sqMap]
      rw [hdsym, hsqd, hsqd, dualCycleSet_sigma_apply] at hss; exact hss
    have h1 : dualOp X u ((sqEquiv X).symm (sigma u x)) =
        dualOp X u ((sqEquiv X).symm (sigma v x)) :=
      ((hd_sq u).symm.trans (hd_sq v)).trans (by rw [hduv])
    exact (sqEquiv X).symm.injective ((isNondegenerateCycleSetMul_dualOp X).1.1 u |>.1 h1)

/-- For an arbitrary (possibly infinite) non-degenerate cycle set $X$, $\mathrm{Ret}(X)$ is
non-degenerate. -/
instance instIsNondegenerateRet_of_isNondegenerate (X : Type*) [CycleSet X] [IsNondegenerate X] :
    IsNondegenerate (Ret X) := by
  rw [isNondegenerate_iff]
  refine ⟨fun q₁ q₂ hsq ↦ Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ ?_) hsq, fun q ↦
    Quotient.inductionOn q fun y ↦ ?_⟩
  · change sqMap (Ret X) (retMk a) = sqMap (Ret X) (retMk b) at hab
    rw [sqMap_retMk, sqMap_retMk, retMk_eq_iff] at hab
    change retMk a = retMk b; rw [retMk_eq_iff]
    have step : ∀ p q : X, sigma (sqMap X p) = sigma (sqMap X q) → sigma p q = sqMap X q :=
      fun p q hpq ↦ by
        have hd : dualOp X (sqMap X p) (sqMap X q) = q := by
          have h := congr_fun ((sigma_eq_iff_dualOp_eq (sqMap X p) (sqMap X q)).mp hpq) (sqMap X q)
          rw [dualOp_sqMap] at h; exact h.trans ((sqEquiv X).symm_apply_apply q)
        have hq_sq : sigma (sqMap X q) (sqMap X p) = sigma (sqMap X p) (sqMap X p) :=
          congr_arg (fun f : Equiv.Perm X ↦ f (sqMap X p)) hpq.symm
        have hpp : sigma (sqMap X p) (sqMap X p) = sqMap X (sqMap X p) := by
          have h := sqMap_sigma p p; rw [← sqMap_apply p] at h; exact h.symm
        have hp1 : sigma ((sigma p).symm (sqMap X q)) p = sqMap X p :=
          IsNondegenerate.bijective_sqMap.1 (by rw [sqMap_sigma_symm_self, hq_sq, hpp])
        have hdual : dualOp X (sqMap X p) (sqMap X q) = (sigma p).symm (sqMap X q) := by
          have h := (isDualOp_dualOp X).1 ((sigma p).symm (sqMap X q)) p
          rwa [hp1, Equiv.apply_symm_apply] at h
        exact (sigma p).symm.injective
          (((sigma p).symm_apply_apply q).trans (hdual.symm.trans hd).symm)
    ext z; have hcyc := cycle_eq a b z
    rw [step a b hab, step b a hab.symm, hab] at hcyc
    exact (sigma (sqMap X b)).injective hcyc
  · obtain ⟨x, hx⟩ := IsNondegenerate.bijective_sqMap.2 y
    exact ⟨retMk x, by change sqMap (Ret X) (retMk x) = retMk y; rw [sqMap_retMk, hx]⟩

/-- Induced retraction binary operation on `YangBaxter.CycleSet.Ret` $X$ for an arbitrary cycle
set $X$ (without requiring `IsNondegenerate X` or `IsCongruence X (retractSetoid X)`). -/
def retMul (X : Type*) [CycleSet X] : Ret X → Ret X → Ret X :=
  Quotient.lift₂ (fun x y ↦ retMk (sigma x y)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (retractSetoid_sigma h₁ h₂)

/-- Definitional equality for `YangBaxter.CycleSet.retMul`. -/
lemma retMul_def (X : Type*) [CycleSet X] :
    retMul X = Quotient.lift₂ (fun x y ↦ retMk (sigma x y)) fun _ _ _ _ h₁ h₂ ↦
      Quotient.sound (retractSetoid_sigma h₁ h₂) := rfl

@[simp, grind =] lemma retMul_mk {X : Type*} [CycleSet X] (x y : X) :
    retMul X (retMk x) (retMk y) = retMk (sigma x y) := rfl

/-- **Rump's infinite retraction equivalence**: an arbitrary (possibly infinite) cycle set $X$ is
non-degenerate if and only if `(Ret X, retMul X)` is a non-degenerate cycle set multiplication. -/
theorem isNondegenerate_iff_isNondegenerateCycleSetMul_ret (X : Type*) [CycleSet X] :
    IsNondegenerate X ↔ IsNondegenerateCycleSetMul (retMul X) := by
  constructor
  · intro _
    have hmul : retMul X = fun q₁ q₂ ↦ sigma q₁ q₂ :=
      funext fun q₁ ↦ funext fun q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ rfl
    rw [hmul]
    exact ⟨⟨fun q ↦ (sigma q).bijective, fun q₁ q₂ q₃ ↦ cycle_eq q₁ q₂ q₃⟩,
      IsNondegenerate.bijective_sqMap⟩
  · intro hnd; rw [isNondegenerate_iff]
    have hinj : Function.Injective (sqMap X) := fun x₁ x₂ hx ↦ by
      have hq12 : retMul X (retMk x₁) (retMk x₁) = retMul X (retMk x₂) (retMk x₂) := by
        rw [retMul_mk, retMul_mk]; exact congr_arg retMk hx
      have h12 : sigma x₁ = sigma x₂ := retMk_eq_iff.mp (hnd.2.1 hq12)
      exact (sigma x₁).injective (hx.trans (congr_arg (fun f : Equiv.Perm X ↦ f x₂) h12.symm))
    refine ⟨hinj, fun y ↦ ?_⟩
    obtain ⟨q, hq⟩ := hnd.2.2 (retMk y)
    refine Quotient.inductionOn q (fun a ha ↦ ?_) hq
    change retMul X (retMk a) (retMk a) = retMk y at ha
    have hTa : sigma (sqMap X a) = sigma y := retMk_eq_iff.mp ha
    let u := (sigma a).symm y; have hau : sigma a u = y := (sigma a).apply_symm_apply y
    have hsy : sigma y (sqMap X a) = sigma (sqMap X a) (sqMap X a) :=
      congr_arg (fun f : Equiv.Perm X ↦ f (sqMap X a)) hTa.symm
    have hsq_u : sqMap X (sigma u a) = sqMap X (sqMap X a) := by
      have h1 : sigma (sqMap X a) (sqMap X a) = sqMap X (sqMap X a) := by
        have h := sqMap_sigma a a; rw [← sqMap_apply a] at h; exact h.symm
      exact (sqMap_sigma_symm_self y a).trans (hsy.trans h1)
    have hret_u : retMk u = retMk a := by
      apply (hnd.1.1 (retMk a)).1; rw [retMul_mk, retMul_mk, hau]
      exact Quotient.sound ((retractSetoid_rel y (sqMap X a)).mpr hTa.symm)
    exact ⟨u, by rw [sqMap_apply, retMk_eq_iff.mp hret_u, hau]⟩

end FiniteAndRetraction
end CycleSet

/-! ### Section 5: Nontrivial Separation Witnesses -/

section Witnesses

/-- Positive witness: `CycleSet.intSubPos` yields a `LeftNondegenerateUnitaryQYBE` on `Int` whose
`IsRightLeftNondegenerate` fails (infinite degenerate cycle set). -/
theorem exists_leftNondegenerateUnitaryQYBE_not_isRightLeftNondegenerate :
    ∃ R : LeftNondegenerateUnitaryQYBE ℤ, ¬ IsRightLeftNondegenerate R := by
  let cs := CycleSet.intSubPos
  refine ⟨@CycleSet.toLeftNondegenerateUnitaryQYBE ℤ cs, fun hRL ↦ ?_⟩
  exact CycleSet.not_isNondegenerate_intSubPos
    (((@CycleSet.isNondegenerate_tfae ℤ cs).out 2 1).mp hRL)

/-- Negative witness on `ZMod 3`: the dual cycle set of `CycleSet.zmod 3` is distinct from
`CycleSet.zmod 3` (`0 ⊙ 0 = 2 ≠ 1 = 0 · 0`). -/
theorem zmod_three_dualOp_zero_zero_ne :
    @CycleSet.dualOp (ZMod 3) (CycleSet.zmod 3) (CycleSet.isNondegenerate_zmod 3) 0 0 ≠
      @CycleSet.sigma (ZMod 3) (CycleSet.zmod 3) 0 0 := by
  intro h
  have h1 := (@CycleSet.isDualOp_dualOp (ZMod 3) (CycleSet.zmod 3)
    (CycleSet.isNondegenerate_zmod 3)).2 0 0
  rw [h, @CycleSet.zmod_sigma_apply 3 0 0, @CycleSet.zmod_sigma_apply 3 (0 + 1) (0 + 1)] at h1
  revert h1; decide

/-- Self-duality witness on `Fin 4`: `CycleSet.rumpFour` is a nontrivial finite cycle set whose
dual operation coincides with its original cycle set operation (`dualOp (Fin 4) = sigma`). -/
theorem rumpFour_dualOp_eq_sigma (x y : Fin 4) :
    @CycleSet.dualOp (Fin 4) CycleSet.rumpFour CycleSet.isNondegenerate_rumpFour x y =
      @CycleSet.sigma (Fin 4) CycleSet.rumpFour x y := by
  have h1 : ∀ a b : Fin 4,
      (@CycleSet.ybeRightPerm (Fin 4) CycleSet.rumpFour CycleSet.isNondegenerate_rumpFour a)
        (@CycleSet.sigma (Fin 4) CycleSet.rumpFour a b) = b := fun a b ↦ by
    rw [@CycleSet.ybeRightPerm_apply (Fin 4) CycleSet.rumpFour CycleSet.isNondegenerate_rumpFour,
      CycleSet.rumpFour_sigma_eq, CycleSet.rumpFour_sigma_eq, CycleSet.rumpFour_sigma_eq,
      CycleSet.rumpFourSigma_apply, CycleSet.rumpFourSigma_symm_apply,
      CycleSet.rumpFourSigma_apply]
    revert a b; decide
  let P := @CycleSet.ybeRightPerm (Fin 4) CycleSet.rumpFour CycleSet.isNondegenerate_rumpFour x
  exact P.injective ((@CycleSet.act_dualOp (Fin 4) CycleSet.rumpFour
    CycleSet.isNondegenerate_rumpFour x y).trans (h1 x y).symm)

/-- Sharpness counterexample for `eq3`: on `Bool`, `R(x, y) = (if y then !x else x, x)` is unitary
and left non-degenerate and satisfies `eq3`, yet fails `IsQYBESolution R`. -/
theorem exists_isUnitary_bijective_exp_eq3_not_isQYBESolution :
    ∃ R : Bool × Bool → Bool × Bool, IsUnitary R ∧ IsLeftNondegenerateQYBE R ∧
      (∀ x y z : Bool, (R (x, (R (y, z)).2)).2 =
        (R ((R (x, y)).2, (R ((R (x, y)).1, z)).2)).2) ∧ ¬ IsQYBESolution R := by
  let R : Bool × Bool → Bool × Bool := fun p ↦ (if p.2 then !p.1 else p.1, p.1)
  refine ⟨R, (isUnitary_iff_two_eqs R).mpr ⟨by decide, by decide⟩, fun y ↦ ?_,
    by decide, fun hQ ↦ ?_⟩
  · cases y
    · exact Function.bijective_id
    · exact Equiv.bijective ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  · have h1 := ((isQYBESolution_iff_three_eqs R).mp hQ).1 false true true; revert h1; decide

/-- Sharpness counterexample without bijectivity: on `Bool`, `r(x, y) = (!x, !y)` is involutive
and satisfies `eq2`, yet fails `IsYBESolution r`. -/
theorem exists_involutive_eq2_not_isYBESolution :
    ∃ r : Bool × Bool → Bool × Bool, Function.Involutive r ∧
      (∀ x y z : Bool, ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
        ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y)) ∧ ¬ IsYBESolution r := by
  let r : Bool × Bool → Bool × Bool := fun p ↦ (!p.1, !p.2)
  refine ⟨r, fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl, ?_, fun hY ↦ ?_⟩
  · intro x y z; simp only [ybeLeft_apply, ybeRight_apply, r]
  · have h1 := (isYBESolution_iff_forall r).mp hY false false false; revert h1; decide

end Witnesses

end YangBaxter
