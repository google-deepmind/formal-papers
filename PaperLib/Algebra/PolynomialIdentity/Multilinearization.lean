module

public import PaperLib.Algebra.PolynomialIdentity.Formanek

import PaperLib.Algebra.PolynomialIdentity.Graded

/-!
# Variable Degree, Partial Linearization, and Kaplansky's Multilinearization Theorem

This module develops Kaplansky's multilinearization procedure for noncommutative polynomial
identities and scalar-extension invariance of homogeneous multilinear identities:

1. **Variable degree, total degree, partial linearization, and multilinear evaluation
   (`FreeMonoid.varDegree`, `FreeAlgebra.totalDegree`, `FreeAlgebra.varDegree`,
   `FreeAlgebra.IsLinearIn`, `FreeAlgebra.IsIndependentOf`, `FreeAlgebra.zeroSubst`,
   `FreeAlgebra.partialLinearize`, `Algebra.multilinearEval`)**:
   variable-occurrence counts and total word lengths in `FreeAlgebra R X`, coordinate
   zero-substitution projections $\pi_{x \mapsto 0}$, partial difference operators
   $\Delta_x^{y_1, y_2}$ into `FreeAlgebra R (Option (Option {z : X // z ≠ x}))`, and bundled
   `R`-multilinear evaluation maps `(Fin d → A) →ₘₗ[R] A`.
2. **Kaplansky's multilinearization theorem and scalar-extension invariance
   (`Algebra.exists_multilinear_satisfiesPoly_of_satisfiesPoly`,
   `Algebra.exists_multilinear_satisfiesPoly_of_ne_zero`,
   `Algebra.SatisfiesPoly.baseChange_of_multilinear`,
   `Algebra.SatisfiesPoly.baseChange_algebra_of_multilinear`)**: eliminating higher variable powers
   while preserving upper degree bounds and unit leading coefficients (yielding a monic homogeneous
   multilinear identity `FreeAlgebra.multilinearPoly R c` of degree `m ≤ d` with `c 1 = 1`), and
   invariance of multilinear polynomial satisfaction under tensor-product base change `S ⊗[R] A`.

## Main declarations

- `FreeMonoid.varDegree`, `FreeAlgebra.totalDegree`, `FreeAlgebra.varDegree`,
  `FreeAlgebra.IsLinearIn`, `FreeAlgebra.IsIndependentOf`, `FreeAlgebra.zeroSubst`,
  `FreeAlgebra.partialLinearize`, `Algebra.multilinearEval`.
- `Algebra.exists_multilinear_satisfiesPoly_of_satisfiesPoly`,
  `Algebra.exists_multilinear_satisfiesPoly_of_ne_zero`,
  `Algebra.SatisfiesPoly.baseChange_of_multilinear`,
  `Algebra.SatisfiesPoly.baseChange_algebra_of_multilinear`.

## References

* Cao Minh Nam, *Orthogonality of Defect Ideals for Jordan Homomorphisms*, arXiv:2610.17518
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open scoped TensorProduct

/-! ### 1. Variable Degree, Total Degree, Partial Linearization, and Multilinear Evaluation -/

namespace FreeMonoid

section VarDegree

variable {X : Type*}

/-- The number of occurrences $\deg_x(w)$ of an indeterminate `x : X` in a free-monoid word
`w : FreeMonoid X`. -/
noncomputable def varDegree (x : X) (w : FreeMonoid X) : ℕ := by
  classical exact w.toList.count x

/-- Definitional characterization of `FreeMonoid.varDegree` when `[DecidableEq X]` is available. -/
theorem varDegree_def [DecidableEq X] (x : X) (w : FreeMonoid X) :
    varDegree x w = w.toList.count x := by
  classical unfold varDegree; congr!

@[simp, grind =]
theorem varDegree_one (x : X) : varDegree x (1 : FreeMonoid X) = 0 := by
  classical simp [varDegree_def]

@[simp, grind =]
theorem varDegree_mul (x : X) (u v : FreeMonoid X) :
    varDegree x (u * v) = varDegree x u + varDegree x v := by
  classical simp [varDegree_def, List.count_append]

@[simp, grind =]
theorem varDegree_of [DecidableEq X] (x y : X) :
    varDegree x (FreeMonoid.of y) = if y = x then 1 else 0 := by
  rw [varDegree_def, FreeMonoid.toList_of, List.count_singleton]
  by_cases h : y = x <;> simp [h]

/-- Variable degree of `FreeMonoid.of x` in `x` is `1`. -/
theorem varDegree_of_self (x : X) : varDegree x (FreeMonoid.of x) = 1 := by
  classical simp

/-- `varDegree x w` is bounded above by the word length `w.toList.length`. -/
theorem varDegree_le_length (x : X) (w : FreeMonoid X) :
    varDegree x w ≤ w.toList.length := by
  classical rw [varDegree_def]; exact List.count_le_length

/-- `varDegree x w = 0` if and only if `x ∉ w.toList`. -/
theorem varDegree_eq_zero_iff {x : X} {w : FreeMonoid X} :
    varDegree x w = 0 ↔ x ∉ w.toList := by
  classical rw [varDegree_def, List.count_eq_zero]

/-- `1 ≤ varDegree x w` if and only if `x ∈ w.toList`. -/
theorem one_le_varDegree_iff {x : X} {w : FreeMonoid X} :
    1 ≤ varDegree x w ↔ x ∈ w.toList := by
  classical rw [varDegree_def, Nat.one_le_iff_ne_zero, ne_eq, List.count_eq_zero, not_not]

/-- If every variable appearing in `w` belongs to `s : Finset X`, then the total word length
`w.toList.length` equals `∑ x ∈ s, varDegree x w`. -/
theorem sum_varDegree_eq_length {s : Finset X} {w : FreeMonoid X}
    (hs : ∀ x ∈ w.toList, x ∈ s) :
    ∑ x ∈ s, varDegree x w = w.toList.length := by
  classical
  have hrec : ∀ l : List X, (∀ x ∈ l, x ∈ s) → ∑ x ∈ s, l.count x = l.length := by
    intro l hl; induction l with
    | nil => simp
    | cons a as ih =>
      have ha : a ∈ s := hl a List.mem_cons_self
      have has : ∀ x ∈ as, x ∈ s := fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      have hcnt : ∀ x ∈ s, (a :: as).count x = as.count x + if x = a then 1 else 0 := fun x _ ↦ by
        rw [List.count_cons]
        by_cases hxa : x = a
        · subst hxa; simp
        · simp [hxa, Ne.symm hxa]
      rw [Finset.sum_congr rfl hcnt, Finset.sum_add_distrib, ih has]; simp [ha]
  simp_rw [varDegree_def]; exact hrec w.toList hs

end VarDegree

end FreeMonoid

namespace FreeAlgebra

section Degrees

variable {R X : Type*} [CommSemiring R]

/-- The **total degree** $\deg(f) := \max_{w \in \mathrm{supp}(f)} |w|$ of `f : FreeAlgebra R X`
(with `totalDegree 0 = 0`). -/
noncomputable def totalDegree (f : FreeAlgebra R X) : ℕ :=
  (equivMonoidAlgebraFreeMonoid f).coeff.support.sup fun w ↦ w.toList.length

/-- Definitional expansion of `FreeAlgebra.totalDegree`. -/
theorem totalDegree_def (f : FreeAlgebra R X) :
    f.totalDegree =
      ((equivMonoidAlgebraFreeMonoid f).coeff.support.sup fun w ↦ w.toList.length) := rfl

@[simp, grind =]
theorem totalDegree_zero : (0 : FreeAlgebra R X).totalDegree = 0 := by simp [totalDegree]

/-- Every word with nonzero coefficient in `f` has length bounded by `f.totalDegree`. -/
theorem length_le_totalDegree {f : FreeAlgebra R X} {w : FreeMonoid X}
    (hw : wordCoeff f w ≠ 0) : w.toList.length ≤ f.totalDegree :=
  Finset.le_sup (f := fun u : FreeMonoid X ↦ u.toList.length) (Finsupp.mem_support_iff.mpr hw)

@[simp, grind =]
theorem totalDegree_le_iff {f : FreeAlgebra R X} {d : ℕ} :
    f.totalDegree ≤ d ↔ ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 → w.toList.length ≤ d := by
  rw [totalDegree, Finset.sup_le_iff]; simp [wordCoeff_def]

/-- Every nonzero `f : FreeAlgebra R X` admits a word `w` in its support of length
`w.toList.length = f.totalDegree`. -/
theorem exists_wordCoeff_ne_zero_length_eq_totalDegree {f : FreeAlgebra R X} (hf : f ≠ 0) :
    ∃ w : FreeMonoid X, wordCoeff f w ≠ 0 ∧ w.toList.length = f.totalDegree := by
  have hsupp : (equivMonoidAlgebraFreeMonoid f).coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    simpa using equivMonoidAlgebraFreeMonoid.map_ne_zero_iff.mpr hf
  obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup _ hsupp (fun u : FreeMonoid X ↦ u.toList.length)
  exact ⟨w, Finsupp.mem_support_iff.mp hw, hmax.symm⟩

/-- The **$x$-degree** $\deg_x(f) := \max_{w \in \mathrm{supp}(f)} \deg_x(w)$ of `f` in `x : X`
(with `varDegree x 0 = 0`). -/
noncomputable def varDegree (x : X) (f : FreeAlgebra R X) : ℕ :=
  (equivMonoidAlgebraFreeMonoid f).coeff.support.sup fun w ↦ FreeMonoid.varDegree x w

/-- Definitional expansion of `FreeAlgebra.varDegree`. -/
theorem varDegree_def (x : X) (f : FreeAlgebra R X) :
    f.varDegree x =
      ((equivMonoidAlgebraFreeMonoid f).coeff.support.sup fun w ↦ FreeMonoid.varDegree x w) := rfl

@[simp, grind =]
theorem varDegree_zero (x : X) : (0 : FreeAlgebra R X).varDegree x = 0 := by simp [varDegree]

@[simp, grind =]
theorem varDegree_le_iff {x : X} {f : FreeAlgebra R X} {d : ℕ} :
    f.varDegree x ≤ d ↔ ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 → FreeMonoid.varDegree x w ≤ d := by
  rw [varDegree, Finset.sup_le_iff]; simp [wordCoeff_def]

/-- `f.varDegree x ≤ f.totalDegree` for every variable `x : X`. -/
theorem varDegree_le_totalDegree (x : X) (f : FreeAlgebra R X) :
    f.varDegree x ≤ f.totalDegree :=
  varDegree_le_iff.mpr fun w hw ↦ (FreeMonoid.varDegree_le_length x w).trans
    (length_le_totalDegree hw)

/-- `f : FreeAlgebra R X` is **linear in `x`** if every word in its support has
`FreeMonoid.varDegree x w = 1`. -/
def IsLinearIn (x : X) (f : FreeAlgebra R X) : Prop :=
  ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 → FreeMonoid.varDegree x w = 1

/-- Definitional expansion of `FreeAlgebra.IsLinearIn`. -/
theorem isLinearIn_def (x : X) (f : FreeAlgebra R X) :
    f.IsLinearIn x = ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 → FreeMonoid.varDegree x w = 1 := rfl

@[grind =]
theorem isLinearIn_iff {x : X} {f : FreeAlgebra R X} :
    f.IsLinearIn x ↔ ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 → FreeMonoid.varDegree x w = 1 :=
  Iff.rfl

/-- `f : FreeAlgebra R X` is **independent of `x`** if every word in its support has
`FreeMonoid.varDegree x w = 0`. -/
def IsIndependentOf (x : X) (f : FreeAlgebra R X) : Prop :=
  ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 → FreeMonoid.varDegree x w = 0

/-- Definitional expansion of `FreeAlgebra.IsIndependentOf`. -/
theorem isIndependentOf_def (x : X) (f : FreeAlgebra R X) :
    f.IsIndependentOf x =
      ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 → FreeMonoid.varDegree x w = 0 := rfl

@[simp, grind =]
theorem isIndependentOf_iff {x : X} {f : FreeAlgebra R X} :
    f.IsIndependentOf x ↔ f.varDegree x = 0 := by
  rw [← Nat.le_zero, varDegree_le_iff]
  exact forall₂_congr fun _ _ ↦ Nat.le_zero.symm

end Degrees

section ZeroSubstAndPartialLinearize

private lemma sum_ite_eq_wordCoeff {R X : Type*} [CommSemiring R] [DecidableEq (FreeMonoid X)]
    (f : FreeAlgebra R X) (w : FreeMonoid X) :
    (∑ u ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
      if u = w then wordCoeff f u else 0) = wordCoeff f w := by
  rw [Finset.sum_ite_eq' _ w]
  by_cases hm : w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support
  · exact ite_eq_left hm
  · rw [ite_eq_right hm]; exact (Finsupp.notMem_support_iff.mp hm).symm

/-- Word coefficient of a generator-filtering endomorphism `FreeAlgebra.lift R (fun z ↦ if p z then
ι R z else 0)` at `w`. -/
private lemma wordCoeff_lift_ite_ι {R X : Type*} [CommSemiring R] (p : X → Prop) [DecidablePred p]
    (f : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (FreeAlgebra.lift R (fun z : X ↦ if p z then FreeAlgebra.ι R z else 0) f) w =
      if ∀ z ∈ w.toList, p z then wordCoeff f w else 0 := by
  classical
  let φ := FreeAlgebra.lift R (fun z : X ↦ if p z then FreeAlgebra.ι R z else 0)
  have hlist : ∀ l : List X,
      φ ((l.map (FreeAlgebra.ι R)).prod) =
        if ∀ z ∈ l, p z then (l.map (FreeAlgebra.ι R)).prod else 0 := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, show φ (FreeAlgebra.ι R a) =
        if p a then FreeAlgebra.ι R a else 0 by simp [φ]]
      by_cases ha : p a <;> by_cases has : ∀ z ∈ as, p z <;> simp [ha, has]
  conv_lhs => rw [eq_sum_wordCoeff_list_prod_map_ι f]
  rw [map_sum, wordCoeff_sum]
  have hterm : ∀ u ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
      wordCoeff (φ (wordCoeff f u • (u.toList.map (FreeAlgebra.ι R)).prod)) w =
        if u = w then (if ∀ z ∈ w.toList, p z then wordCoeff f u else 0) else 0 := fun u _ ↦ by
    rw [map_smul, hlist]
    by_cases hu : ∀ z ∈ u.toList, p z
    · rw [ite_eq_left hu, wordCoeff_smul, wordCoeff_list_prod_map_ι, smul_eq_mul]
      by_cases huw : u = w
      · subst huw; rw [ite_eq_left rfl, mul_one, ite_eq_left rfl, ite_eq_left hu]
      · rw [ite_eq_right (fun h ↦ huw (FreeMonoid.ext h.symm)), mul_zero, ite_eq_right huw]
    · rw [ite_eq_right hu, smul_zero, wordCoeff_zero]
      by_cases huw : u = w
      · subst huw; rw [ite_eq_left rfl, ite_eq_right hu]
      · rw [ite_eq_right huw]
  rw [Finset.sum_congr rfl hterm]
  by_cases hw : ∀ z ∈ w.toList, p z
  · have heq : ∀ u ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
        (if u = w then if ∀ z ∈ w.toList, p z then wordCoeff f u else 0 else 0) =
        if u = w then wordCoeff f u else 0 := fun _ _ ↦ by rw [ite_eq_left hw]
    rw [Finset.sum_congr rfl heq, ite_eq_left hw, sum_ite_eq_wordCoeff f w]
  · rw [ite_eq_right hw]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [ite_eq_right hw, ite_self]

/-- The coordinate **zero-substitution** $R$-algebra endomorphism
$\pi_{x \mapsto 0} : R\langle X\rangle \to R\langle X\rangle$ sending `FreeAlgebra.ι R x` to `0`
and fixing every generator `z ≠ x`. -/
noncomputable def zeroSubst (R : Type*) [CommSemiring R] {X : Type*} (x : X) :
    FreeAlgebra R X →ₐ[R] FreeAlgebra R X := by
  classical exact FreeAlgebra.lift R (fun z : X ↦ if z = x then 0 else FreeAlgebra.ι R z)

section ZeroSubstSemiring

variable {R X : Type*} [CommSemiring R]

/-- Definitional formula for `FreeAlgebra.zeroSubst` when `[DecidableEq X]` is available. -/
theorem zeroSubst_def [DecidableEq X] (x : X) :
    zeroSubst R x = FreeAlgebra.lift R (fun z : X ↦ if z = x then 0 else FreeAlgebra.ι R z) := by
  classical unfold zeroSubst; congr!

@[simp, grind =]
theorem zeroSubst_ι_self (x : X) : zeroSubst R x (FreeAlgebra.ι R x) = 0 := by
  classical simp [zeroSubst_def]

@[simp, grind =]
theorem zeroSubst_ι_of_ne {x z : X} (hz : z ≠ x) :
    zeroSubst R x (FreeAlgebra.ι R z) = FreeAlgebra.ι R z := by
  classical simp [zeroSubst_def, hz]

/-- `FreeAlgebra.zeroSubst R x` projects onto the words of `f` independent of `x`: its word
coefficient at `w` equals `wordCoeff f w` if `varDegree x w = 0` and `0` otherwise. -/
@[simp, grind =]
theorem wordCoeff_zeroSubst (x : X) (f : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (zeroSubst R x f) w =
      if FreeMonoid.varDegree x w = 0 then wordCoeff f w else 0 := by
  classical
  have hEq : zeroSubst R x =
      FreeAlgebra.lift R (fun z : X ↦ if z ≠ x then FreeAlgebra.ι R z else 0) := by
    rw [zeroSubst_def]; apply FreeAlgebra.hom_ext; funext z
    simp only [Function.comp_apply, lift_ι_apply]; by_cases hz : z = x <;> simp [hz]
  rw [hEq, wordCoeff_lift_ite_ι (fun z ↦ z ≠ x)]
  by_cases hxw : x ∈ w.toList
  · have hvd : FreeMonoid.varDegree x w ≠ 0 := by simpa [FreeMonoid.varDegree_eq_zero_iff] using hxw
    have hnot : ¬ ∀ z ∈ w.toList, z ≠ x := fun h ↦ h x hxw rfl
    rw [ite_eq_right hnot, ite_eq_right hvd]
  · have hvd : FreeMonoid.varDegree x w = 0 := FreeMonoid.varDegree_eq_zero_iff.mpr hxw
    have hall : ∀ z ∈ w.toList, z ≠ x := fun _ hz hzx ↦ hxw (hzx ▸ hz)
    rw [ite_eq_left hall, ite_eq_left hvd]

@[simp]
theorem zeroSubst_zeroSubst (x : X) (f : FreeAlgebra R X) :
    zeroSubst R x (zeroSubst R x f) = zeroSubst R x f := by
  apply FreeAlgebra.ext; intro w; rw [wordCoeff_zeroSubst, wordCoeff_zeroSubst]
  by_cases h : FreeMonoid.varDegree x w = 0 <;> simp [h]

/-- `FreeAlgebra.zeroSubst R x f` is independent of `x`. -/
theorem isIndependentOf_zeroSubst (x : X) (f : FreeAlgebra R X) :
    (zeroSubst R x f).IsIndependentOf x := by
  intro w hw; rw [wordCoeff_zeroSubst] at hw; by_contra hne; simp [hne] at hw

/-- `FreeAlgebra.zeroSubst R x` does not increase `totalDegree`. -/
theorem totalDegree_zeroSubst_le (x : X) (f : FreeAlgebra R X) :
    (zeroSubst R x f).totalDegree ≤ f.totalDegree := by
  rw [totalDegree_le_iff]; intro w hw; rw [wordCoeff_zeroSubst] at hw
  by_cases h0 : FreeMonoid.varDegree x w = 0
  · simp only [h0, ↓reduceIte] at hw; exact length_le_totalDegree hw
  · simp [h0] at hw

end ZeroSubstSemiring

/-- For fresh variables $y_1 = \mathrm{some}(\mathrm{none})$ and $y_2 = \mathrm{none}$ adjoined to
$X \setminus \{x\}$ as `Option (Option {z : X // z ≠ x})`, the substitution map sending `x` to
$y_1 + y_2$. -/
noncomputable def partialSubstAdd (R : Type*) [CommSemiring R] {X : Type*} (x : X) :
    FreeAlgebra R X →ₐ[R] FreeAlgebra R (Option (Option {z : X // z ≠ x})) := by
  classical exact FreeAlgebra.lift R fun z : X ↦
    if hz : z = x then FreeAlgebra.ι R (some none) + FreeAlgebra.ι R none
    else FreeAlgebra.ι R (some (some ⟨z, hz⟩))

/-- The substitution map sending `x` to the first fresh variable
$y_1 = \mathrm{some}(\mathrm{none})$. -/
noncomputable def partialSubstLeft (R : Type*) [CommSemiring R] {X : Type*} (x : X) :
    FreeAlgebra R X →ₐ[R] FreeAlgebra R (Option (Option {z : X // z ≠ x})) := by
  classical exact FreeAlgebra.lift R fun z : X ↦
    if hz : z = x then FreeAlgebra.ι R (some none) else FreeAlgebra.ι R (some (some ⟨z, hz⟩))

/-- The substitution map sending `x` to the second fresh variable $y_2 = \mathrm{none}$. -/
noncomputable def partialSubstRight (R : Type*) [CommSemiring R] {X : Type*} (x : X) :
    FreeAlgebra R X →ₐ[R] FreeAlgebra R (Option (Option {z : X // z ≠ x})) := by
  classical exact FreeAlgebra.lift R fun z : X ↦
    if hz : z = x then FreeAlgebra.ι R none else FreeAlgebra.ι R (some (some ⟨z, hz⟩))

/-- The **partial linearization operator**
$$\Delta_x^{y_1, y_2} : R\langle X\rangle \toₗ[R]
  R\langle (X \setminus \{x\}) \sqcup \{y_1, y_2\}\rangle$$
defined by $\Delta_x^{y_1, y_2}(f) := \psi_{y_1 + y_2}(f) - \psi_{y_1}(f) - \psi_{y_2}(f)$, where
$y_1 = \mathrm{some}(\mathrm{none})$ and $y_2 = \mathrm{none}$ in
`Option (Option {z : X // z ≠ x})`. -/
noncomputable def partialLinearize (R : Type*) [CommRing R] {X : Type*} (x : X) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R (Option (Option {z : X // z ≠ x})) :=
  (partialSubstAdd R x).toLinearMap - (partialSubstLeft R x).toLinearMap -
    (partialSubstRight R x).toLinearMap

/-- Collapsing map `Option (Option {z : X // z ≠ x}) → X` sending both fresh variables
$y_1 = \mathrm{some}(\mathrm{none})$ and $y_2 = \mathrm{none}$ back to `x` and `some (some z)` to
`z.1`. -/
def collapsePartialVar {X : Type*} (x : X) : Option (Option {z : X // z ≠ x}) → X
  | none => x
  | some none => x
  | some (some z) => z.val

@[simp]
theorem collapsePartialVar_none {X : Type*} (x : X) : collapsePartialVar x none = x := rfl

@[simp]
theorem collapsePartialVar_some_none {X : Type*} (x : X) :
    collapsePartialVar x (some none) = x := rfl

@[simp]
theorem collapsePartialVar_some_some {X : Type*} (x : X) (z : {z : X // z ≠ x}) :
    collapsePartialVar x (some (some z)) = z.val := rfl

section PartialLinearizeRing

variable {R X : Type*} [CommRing R]

/-- Subtracting `zeroSubst R x f` kills all `x`-free words while leaving every word with
`1 ≤ varDegree x w` unchanged. -/
@[grind =]
theorem wordCoeff_sub_zeroSubst (x : X) (f : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (f - zeroSubst R x f) w =
      if 1 ≤ FreeMonoid.varDegree x w then wordCoeff f w else 0 := by
  rw [wordCoeff_sub, wordCoeff_zeroSubst]
  by_cases h0 : FreeMonoid.varDegree x w = 0
  · simp [h0]
  · simp [h0, show 1 ≤ FreeMonoid.varDegree x w by omega]

/-- Definitional expansion of `FreeAlgebra.partialLinearize`. -/
theorem partialLinearize_def (x : X) (f : FreeAlgebra R X) :
    partialLinearize R x f =
      partialSubstAdd R x f - partialSubstLeft R x f - partialSubstRight R x f := rfl

private theorem varDegree_map_collapsePartialVar_self (x : X)
    (w : FreeMonoid (Option (Option {z : X // z ≠ x}))) :
    FreeMonoid.varDegree x (FreeMonoid.map (collapsePartialVar x) w) =
      FreeMonoid.varDegree (some none) w + FreeMonoid.varDegree none w := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a u ih =>
    rw [map_mul, FreeMonoid.map_of, FreeMonoid.varDegree_mul, FreeMonoid.varDegree_mul,
      FreeMonoid.varDegree_mul, ih]
    classical
    rcases a with _ | (_ | z)
    · simp; omega
    · simp; omega
    · simp [z.property]

private lemma wordCoeff_ι_mul {Y : Type*} [DecidableEq Y] (a : Y)
    (g : FreeAlgebra R Y) (w : FreeMonoid Y) :
    wordCoeff (FreeAlgebra.ι R a * g) w =
      match w.toList with
      | [] => 0
      | b :: ws => if b = a then wordCoeff g (FreeMonoid.ofList ws) else 0 := by
  classical
  conv_lhs => rw [eq_sum_wordCoeff_list_prod_map_ι g]
  rw [Finset.mul_sum, wordCoeff_sum]
  have hterm : ∀ u ∈ (equivMonoidAlgebraFreeMonoid g).coeff.support,
      wordCoeff (FreeAlgebra.ι R a *
        (wordCoeff g u • (u.toList.map (FreeAlgebra.ι R)).prod)) w =
      if w.toList = a :: u.toList then wordCoeff g u else 0 := fun u _ ↦ by
    rw [Algebra.mul_smul_comm, wordCoeff_smul, smul_eq_mul,
      show FreeAlgebra.ι R a * (u.toList.map (FreeAlgebra.ι R)).prod =
        ((a :: u.toList).map (FreeAlgebra.ι R)).prod from rfl,
      wordCoeff_list_prod_map_ι]
    by_cases h : w.toList = a :: u.toList <;> simp [h]
  rw [Finset.sum_congr rfl hterm]
  cases hw : w.toList with
  | nil => simp
  | cons b ws =>
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte, List.cons.injEq, true_and]
      have hcond : ∀ u : FreeMonoid Y, (ws = u.toList) ↔ u = FreeMonoid.ofList ws := fun u ↦
        ⟨fun h ↦ FreeMonoid.ext (by simpa using h.symm), fun h ↦ by simp [h]⟩
      simp_rw [hcond]; exact sum_ite_eq_wordCoeff g (FreeMonoid.ofList ws)
    · dsimp only; rw [ite_eq_right hba]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hba]

private theorem wordCoeff_partialSubstAdd_list [DecidableEq X] (x : X) (l : List X)
    (w : FreeMonoid (Option (Option {z : X // z ≠ x}))) :
    wordCoeff (partialSubstAdd R x ((l.map (FreeAlgebra.ι R)).prod)) w =
      if (FreeMonoid.map (collapsePartialVar x) w).toList = l then 1 else 0 := by
  induction l generalizing w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, wordCoeff_one, FreeMonoid.toList_map,
      List.map_eq_nil_iff]
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    have hdef_a : partialSubstAdd R x (FreeAlgebra.ι R a) =
        if hz : a = x then FreeAlgebra.ι R (some none) + FreeAlgebra.ι R none
        else FreeAlgebra.ι R (some (some ⟨a, hz⟩)) := by
      unfold partialSubstAdd; rw [lift_ι_apply]; congr!
    rw [hdef_a]
    by_cases ha : a = x
    · subst ha
      rw [dite_eq_left rfl, add_mul, wordCoeff_add, wordCoeff_ι_mul, wordCoeff_ι_mul]
      rcases hm : w.toList with _ | ⟨b, bs⟩
      · have hw1 : w = 1 := FreeMonoid.ext hm; subst hw1; simp
      · have hw_eq : (FreeMonoid.map (collapsePartialVar a) w).toList =
            collapsePartialVar a b :: bs.map (collapsePartialVar a) := by
          rw [FreeMonoid.toList_map, hm, List.map_cons]
        have hih := ih (FreeMonoid.ofList bs)
        rw [FreeMonoid.toList_map, FreeMonoid.toList_ofList] at hih
        rw [hw_eq]
        rcases b with _ | (_ | z)
        · simp only [reduceCtorEq, ↓reduceIte, zero_add, collapsePartialVar_none, List.cons.injEq,
            true_and]; exact hih
        · simp only [↓reduceIte, reduceCtorEq, add_zero, collapsePartialVar_some_none,
            List.cons.injEq, true_and]; exact hih
        · simp [z.property]
    · rw [dite_eq_right ha, wordCoeff_ι_mul]
      rcases hm : w.toList with _ | ⟨b, bs⟩
      · have hw1 : w = 1 := FreeMonoid.ext hm; subst hw1; simp
      · have hw_eq : (FreeMonoid.map (collapsePartialVar x) w).toList =
            collapsePartialVar x b :: bs.map (collapsePartialVar x) := by
          rw [FreeMonoid.toList_map, hm, List.map_cons]
        have hih := ih (FreeMonoid.ofList bs)
        rw [FreeMonoid.toList_map, FreeMonoid.toList_ofList] at hih
        rw [hw_eq]
        rcases b with _ | (_ | z)
        · simp [Ne.symm ha]
        · simp [Ne.symm ha]
        · by_cases hza : z.val = a
          · have hz_eq : z = ⟨a, ha⟩ := Subtype.ext hza
            subst hz_eq
            simp only [↓reduceIte, collapsePartialVar_some_some, List.cons.injEq, true_and]
            exact hih
          · have hz_ne : z ≠ ⟨a, ha⟩ := fun h ↦ hza (congrArg Subtype.val h)
            simp [hza, hz_ne]

/-- Word coefficient of `partialSubstAdd R x f` at `w`: equals the coefficient of the collapsed
word `FreeMonoid.map (collapsePartialVar x) w` in `f`. -/
@[simp, grind =]
theorem wordCoeff_partialSubstAdd (x : X) (f : FreeAlgebra R X)
    (w : FreeMonoid (Option (Option {z : X // z ≠ x}))) :
    wordCoeff (partialSubstAdd R x f) w =
      wordCoeff f (FreeMonoid.map (collapsePartialVar x) w) := by
  classical
  conv_lhs => rw [eq_sum_wordCoeff_list_prod_map_ι f]
  rw [map_sum, wordCoeff_sum]
  have hterm : ∀ u ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
      wordCoeff (partialSubstAdd R x (wordCoeff f u • (u.toList.map (FreeAlgebra.ι R)).prod)) w =
        if u = FreeMonoid.map (collapsePartialVar x) w then wordCoeff f u else 0 := fun u _ ↦ by
    rw [map_smul, wordCoeff_smul, wordCoeff_partialSubstAdd_list, smul_eq_mul]
    have hiff : ((FreeMonoid.map (collapsePartialVar x) w).toList = u.toList) ↔
        u = FreeMonoid.map (collapsePartialVar x) w := by rw [eq_comm, FreeMonoid.ext_iff]
    by_cases h : u = FreeMonoid.map (collapsePartialVar x) w
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_one]
    · rw [ite_eq_right fun h' ↦ h (hiff.mp h'), ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl hterm, sum_ite_eq_wordCoeff]

private theorem list_map_eq_self_of_forall {α : Type*} {g : α → α} {l : List α}
    (h : ∀ a ∈ l, g a = a) : l.map g = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, h a List.mem_cons_self, ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))]

private theorem wordCoeff_partialSubstSingle [DecidableEq X] (x : X)
    (y0 yOther : Option (Option {z : X // z ≠ x}))
    (hy0 : collapsePartialVar x y0 = x) (hne : yOther ≠ y0)
    (hyOther_ne_some : ∀ z : {z : X // z ≠ x}, yOther ≠ some (some z))
    (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R (Option (Option {z : X // z ≠ x})))
    (hφ : ∀ z : X, φ (FreeAlgebra.ι R z) =
      if hz : z = x then FreeAlgebra.ι R y0 else FreeAlgebra.ι R (some (some ⟨z, hz⟩)))
    (f : FreeAlgebra R X) (w : FreeMonoid (Option (Option {z : X // z ≠ x}))) :
    wordCoeff (φ f) w =
      if FreeMonoid.varDegree yOther w = 0 then
        wordCoeff f (FreeMonoid.map (collapsePartialVar x) w)
      else 0 := by
  let e : X → Option (Option {z : X // z ≠ x}) := fun z ↦
    if hz : z = x then y0 else some (some ⟨z, hz⟩)
  have hEq : φ = rename e := by
    apply FreeAlgebra.hom_ext; funext z
    simp only [Function.comp_apply, rename_ι, hφ z, e]; split_ifs <;> rfl
  have hy0_ne_some : ∀ z : {z : X // z ≠ x}, y0 ≠ some (some z) := fun z h ↦
    z.property (by simpa [h] using hy0)
  have he_inj : Function.Injective e := by
    intro a b hab; dsimp [e] at hab
    by_cases ha : a = x <;> by_cases hb : b = x
    · exact ha.trans hb.symm
    · simp only [ha, hb, ↓reduceDIte] at hab; exact absurd hab (hy0_ne_some _)
    · simp only [ha, hb, ↓reduceDIte] at hab; exact absurd hab.symm (hy0_ne_some _)
    · simp only [ha, hb, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hab; exact hab
  rw [hEq]
  by_cases hw : FreeMonoid.varDegree yOther w = 0
  · simp only [hw, ↓reduceIte]
    have hnot : yOther ∉ w.toList := FreeMonoid.varDegree_eq_zero_iff.mp hw
    have hmap : FreeMonoid.map e (FreeMonoid.map (collapsePartialVar x) w) = w := by
      refine FreeMonoid.ext ?_
      change (w.toList.map (collapsePartialVar x)).map e = w.toList
      rw [List.map_map]
      exact list_map_eq_self_of_forall fun a ha ↦ by
        rcases a with _ | (_ | z)
        · rcases y0 with _ | (_ | z0)
          · simp [e]
          · rcases yOther with _ | (_ | z1)
            · exact absurd ha hnot
            · exact absurd rfl hne
            · exact absurd rfl (hyOther_ne_some z1)
          · exact absurd rfl (hy0_ne_some z0)
        · rcases y0 with _ | (_ | z0)
          · rcases yOther with _ | (_ | z1)
            · exact absurd rfl hne
            · exact absurd ha hnot
            · exact absurd rfl (hyOther_ne_some z1)
          · simp [e]
          · exact absurd rfl (hy0_ne_some z0)
        · simp [e, z.property]
    conv_lhs => rw [← hmap]
    exact wordCoeff_rename_of_injective he_inj f _
  · simp only [hw, ↓reduceIte]
    refine wordCoeff_rename_eq_zero_of_notMem_range f ?_
    rintro ⟨u, rfl⟩; apply hw; rw [FreeMonoid.varDegree_eq_zero_iff]; intro hmem
    rcases List.mem_map.mp hmem with ⟨z, _, hz⟩
    by_cases hzx : z = x
    · simp only [e, hzx, ↓reduceDIte] at hz; exact hne hz.symm
    · simp only [e, hzx, ↓reduceDIte] at hz; exact hyOther_ne_some _ hz.symm

@[simp, grind =]
theorem wordCoeff_partialSubstLeft (x : X) (f : FreeAlgebra R X)
    (w : FreeMonoid (Option (Option {z : X // z ≠ x}))) :
    wordCoeff (partialSubstLeft R x f) w =
      if FreeMonoid.varDegree none w = 0 then
        wordCoeff f (FreeMonoid.map (collapsePartialVar x) w)
      else 0 := by
  classical
  exact wordCoeff_partialSubstSingle x (some none) none rfl (by simp) (by intro z; simp)
    (partialSubstLeft R x)
    (fun z ↦ by unfold partialSubstLeft; rw [lift_ι_apply]) f w

@[simp, grind =]
theorem wordCoeff_partialSubstRight (x : X) (f : FreeAlgebra R X)
    (w : FreeMonoid (Option (Option {z : X // z ≠ x}))) :
    wordCoeff (partialSubstRight R x f) w =
      if FreeMonoid.varDegree (some none) w = 0 then
        wordCoeff f (FreeMonoid.map (collapsePartialVar x) w)
      else 0 := by
  classical
  exact wordCoeff_partialSubstSingle x none (some none) rfl (by simp) (by intro z; simp)
    (partialSubstRight R x)
    (fun z ↦ by unfold partialSubstRight; rw [lift_ι_apply]) f w

/-- **Exact word-coefficient formula for `FreeAlgebra.partialLinearize`**. -/
theorem wordCoeff_partialLinearize (x : X) (f : FreeAlgebra R X)
    (w : FreeMonoid (Option (Option {z : X // z ≠ x}))) :
    wordCoeff (partialLinearize R x f) w =
      if 1 ≤ FreeMonoid.varDegree (some none) w ∧ 1 ≤ FreeMonoid.varDegree none w then
        wordCoeff f (FreeMonoid.map (collapsePartialVar x) w)
      else if FreeMonoid.varDegree (some none) w = 0 ∧ FreeMonoid.varDegree none w = 0 then
        -wordCoeff f (FreeMonoid.map (collapsePartialVar x) w)
      else 0 := by
  rw [partialLinearize_def, wordCoeff_sub, wordCoeff_sub, wordCoeff_partialSubstAdd,
    wordCoeff_partialSubstLeft, wordCoeff_partialSubstRight]
  by_cases h1 : FreeMonoid.varDegree (some none) w = 0 <;>
    by_cases h2 : FreeMonoid.varDegree none w = 0
  · simp [h1, h2]
  · simp [h1, h2, show 1 ≤ FreeMonoid.varDegree none w by omega]
  · simp [h1, h2, show 1 ≤ FreeMonoid.varDegree (some none) w by omega]
  · simp [h1, h2, show 1 ≤ FreeMonoid.varDegree (some none) w by omega,
      show 1 ≤ FreeMonoid.varDegree none w by omega]

/-- When `f` has no `x`-free words (`zeroSubst R x f = 0`), `partialLinearize R x f` is supported
strictly on mixed words with `1 ≤ varDegree (some none) w` and `1 ≤ varDegree none w`. -/
theorem wordCoeff_partialLinearize_of_zeroSubst_eq_zero (x : X) {f : FreeAlgebra R X}
    (hf : ∀ u : FreeMonoid X, FreeMonoid.varDegree x u = 0 → wordCoeff f u = 0)
    (w : FreeMonoid (Option (Option {z : X // z ≠ x}))) :
    wordCoeff (partialLinearize R x f) w =
      if 1 ≤ FreeMonoid.varDegree (some none) w ∧ 1 ≤ FreeMonoid.varDegree none w then
        wordCoeff f (FreeMonoid.map (collapsePartialVar x) w)
      else 0 := by
  rw [wordCoeff_partialLinearize]
  split_ifs with h12 h00
  · rfl
  · have hx0 : FreeMonoid.varDegree x (FreeMonoid.map (collapsePartialVar x) w) = 0 := by
      rw [varDegree_map_collapsePartialVar_self, h00.1, h00.2]
    rw [hf _ hx0, neg_zero]
  · rfl

/-- `partialLinearize R x` does not increase `totalDegree`. -/
theorem totalDegree_partialLinearize_le (x : X) (f : FreeAlgebra R X) :
    (partialLinearize R x f).totalDegree ≤ f.totalDegree := by
  rw [totalDegree_le_iff]; intro w hw
  have hc : wordCoeff f (FreeMonoid.map (collapsePartialVar x) w) ≠ 0 := by
    rw [wordCoeff_partialLinearize] at hw; split_ifs at hw <;> simp_all
  have hlen : (FreeMonoid.map (collapsePartialVar x) w).toList.length = w.toList.length :=
    List.length_map _
  exact hlen ▸ length_le_totalDegree hc

/-- If `A` satisfies `f : FreeAlgebra R X`, then `A` also satisfies `partialLinearize R x f`. -/
theorem _root_.Algebra.SatisfiesPoly.partialLinearize {A : Type*} [Ring A] [Algebra R A] (x : X)
    {f : FreeAlgebra R X} (hf : Algebra.SatisfiesPoly R A f) :
    Algebra.SatisfiesPoly R A (partialLinearize R x f) :=
  ((hf.comp_algHom (partialSubstAdd R x)).sub
    (hf.comp_algHom (partialSubstLeft R x))).sub
    (hf.comp_algHom (partialSubstRight R x))

end PartialLinearizeRing

end ZeroSubstAndPartialLinearize

end FreeAlgebra

namespace Algebra

section MultilinearEval

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The bundled `R`-multilinear evaluation map `P_A : (Fin d → A) →ₘₗ[R] A` associated to a
homogeneous multilinear polynomial with permutation coefficients `c : Equiv.Perm (Fin d) → R`. -/
def multilinearEval {d : ℕ} (c : Equiv.Perm (Fin d) → R) :
    MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ A) A :=
  ∑ σ : Equiv.Perm (Fin d), c σ • (MultilinearMap.mkPiAlgebraFin R d A).domDomCongr σ

/-- Definitional expansion of `Algebra.multilinearEval`. -/
theorem multilinearEval_def {d : ℕ} (c : Equiv.Perm (Fin d) → R) :
    multilinearEval R A c =
      ∑ σ : Equiv.Perm (Fin d), c σ • (MultilinearMap.mkPiAlgebraFin R d A).domDomCongr σ := rfl

@[simp, grind =]
theorem multilinearEval_apply {d : ℕ} (c : Equiv.Perm (Fin d) → R) (v : Fin d → A) :
    multilinearEval R A c v =
      ∑ σ : Equiv.Perm (Fin d), c σ • (List.ofFn fun i : Fin d ↦ v (σ i)).prod := by
  simp [multilinearEval]

/-- `Algebra.multilinearEval R A c v` agrees with `FreeAlgebra.lift R v (multilinearPoly R c)`. -/
theorem multilinearEval_eq_lift {d : ℕ} (c : Equiv.Perm (Fin d) → R) (v : Fin d → A) :
    multilinearEval R A c v = FreeAlgebra.lift R v (FreeAlgebra.multilinearPoly R c) := by
  rw [multilinearEval_apply, FreeAlgebra.lift_multilinearPoly]

/-- An `R`-algebra `A` satisfies `FreeAlgebra.multilinearPoly R c` if and only if the bundled
multilinear map `Algebra.multilinearEval R A c` is identically zero. -/
theorem satisfiesPoly_multilinearPoly_iff {d : ℕ} {c : Equiv.Perm (Fin d) → R} :
    SatisfiesPoly R A (FreeAlgebra.multilinearPoly R c) ↔ multilinearEval R A c = 0 := by
  rw [satisfiesPoly_iff, MultilinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [zero_apply, multilinearEval_eq_lift]

end MultilinearEval

/-! ### 2. Kaplansky's Multilinearization Theorem and Scalar-Extension Invariance -/

section MultilinearizationAndBaseChange

private lemma wordCoeff_rename_eq_sum {R X Y : Type*} [CommSemiring R]
    [DecidableEq (FreeMonoid Y)] (e : X → Y) (f : FreeAlgebra R X) (w : FreeMonoid Y) :
    FreeAlgebra.wordCoeff (FreeAlgebra.rename e f) w =
      ∑ v ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
        if FreeMonoid.map e v = w then FreeAlgebra.wordCoeff f v else 0 := by
  classical
  conv_lhs => rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f]
  rw [map_sum, FreeAlgebra.wordCoeff_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, FreeAlgebra.wordCoeff_smul, smul_eq_mul, map_list_prod, List.map_map]
  have hcomp : (FreeAlgebra.rename (R := R) e ∘ FreeAlgebra.ι R) = FreeAlgebra.ι R ∘ e := by
    ext x; simp
  rw [hcomp, ← List.map_map, FreeAlgebra.wordCoeff_list_prod_map_ι]
  have hiff : (w.toList = v.toList.map e) ↔ FreeMonoid.map e v = w :=
    ⟨fun h ↦ FreeMonoid.ext (by simpa using h.symm), fun h ↦ by simp [← h]⟩
  by_cases h : FreeMonoid.map e v = w <;> simp [h, hiff]

private lemma eq_of_freeMonoid_map_eq {X Y : Type*} {e : X → Y} {v w : FreeMonoid X}
    (hmap : FreeMonoid.map e v = FreeMonoid.map e w)
    (hinj : ∀ a ∈ v.toList, ∀ b ∈ w.toList, e a = e b → a = b) : v = w := by
  have hlist : v.toList.map e = w.toList.map e := by simpa using congrArg FreeMonoid.toList hmap
  refine FreeMonoid.ext (List.ext_getElem (by simpa using congrArg List.length hlist)
    fun i hi₁ hi₂ ↦ hinj _ (List.getElem_mem hi₁) _ (List.getElem_mem hi₂) ?_)
  have hget := congrArg (fun l : List Y ↦ l[i]?) hlist
  simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using hget

private lemma wordCoeff_rename_of_injOn {R X Y : Type*} [CommSemiring R]
    {e : X → Y} {f : FreeAlgebra R X} {w : FreeMonoid X}
    (hinj : ∀ v : FreeMonoid X, FreeAlgebra.wordCoeff f v ≠ 0 →
      FreeMonoid.map e v = FreeMonoid.map e w → v = w) :
    FreeAlgebra.wordCoeff (FreeAlgebra.rename e f) (FreeMonoid.map e w) =
      FreeAlgebra.wordCoeff f w := by
  classical
  rw [wordCoeff_rename_eq_sum]
  have hterm : ∀ v ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
      (if FreeMonoid.map e v = FreeMonoid.map e w then FreeAlgebra.wordCoeff f v else 0) =
      if v = w then FreeAlgebra.wordCoeff f v else 0 := fun v hv ↦ by
    by_cases h : v = w
    · rw [ite_eq_left (h ▸ rfl), ite_eq_left h]
    · rw [ite_eq_right fun h' ↦ h (hinj v (Finsupp.mem_support_iff.mp hv) h'), ite_eq_right h]
  rw [Finset.sum_congr rfl hterm, FreeAlgebra.sum_ite_eq_wordCoeff]

private noncomputable def filterVars {R X : Type*} [CommRing R] :
    List X → FreeAlgebra R X → FreeAlgebra R X
  | [], f => f
  | z :: zs, f => let g := filterVars zs f; g - FreeAlgebra.zeroSubst R z g

private lemma wordCoeff_filterVars {R X : Type*} [CommRing R] [DecidableEq X] (L : List X)
    (f : FreeAlgebra R X) (w : FreeMonoid X) :
    FreeAlgebra.wordCoeff (filterVars L f) w =
      if ∀ z ∈ L, z ∈ w.toList then FreeAlgebra.wordCoeff f w else 0 := by
  induction L with
  | nil => simp [filterVars]
  | cons z zs ih =>
    rw [filterVars, FreeAlgebra.wordCoeff_sub_zeroSubst, ih]
    by_cases hz : z ∈ w.toList
    · have h1 : 1 ≤ FreeMonoid.varDegree z w := FreeMonoid.one_le_varDegree_iff.mpr hz
      simp [hz, h1]
    · have h1 : ¬ 1 ≤ FreeMonoid.varDegree z w := mt FreeMonoid.one_le_varDegree_iff.mp hz
      simp [hz, h1]

private lemma satisfiesPoly_filterVars {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (L : List X) {f : FreeAlgebra R X} (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R A (filterVars L f) := by
  induction L with
  | nil => exact hf
  | cons z zs ih => exact ih.sub (ih.comp_algHom (FreeAlgebra.zeroSubst R z))

private def replaceFirstOcc {X : Type*} [DecidableEq X] (x : X) :
    List X → List (Option (Option {z : X // z ≠ x}))
  | [] => []
  | a :: as =>
    if ha : a = x then
      some none :: as.map (fun z ↦ if hz : z = x then none else some (some ⟨z, hz⟩))
    else
      some (some ⟨a, ha⟩) :: replaceFirstOcc x as

private lemma replaceFirstOcc_spec {X : Type*} [DecidableEq X] (x : X) (l : List X)
    (hcnt : 2 ≤ l.count x) :
    (replaceFirstOcc x l).length = l.length ∧
      (replaceFirstOcc x l).map (FreeAlgebra.collapsePartialVar x) = l ∧
      some none ∈ replaceFirstOcc x l ∧ none ∈ replaceFirstOcc x l ∧
      (replaceFirstOcc x l).toFinset.card = l.toFinset.card + 1 := by
  induction l with
  | nil => simp at hcnt
  | cons a as ih =>
    by_cases ha : a = x
    · subst ha
      simp only [List.count_cons_self] at hcnt
      have hxin : a ∈ as := List.count_pos_iff.mp (by omega)
      let g : X → Option (Option {z : X // z ≠ a}) :=
        fun z ↦ if hz : z = a then none else some (some ⟨z, hz⟩)
      have hrep : replaceFirstOcc a (a :: as) = some none :: as.map g := by
        simp [replaceFirstOcc, g]
      rw [hrep]
      have hmap_g : (as.map g).map (FreeAlgebra.collapsePartialVar a) = as := by
        rw [List.map_map]
        exact FreeAlgebra.list_map_eq_self_of_forall fun z _ ↦ by
          by_cases hz : z = a <;> simp [g, hz]
      have hnone_mem : none ∈ as.map g := List.mem_map.mpr ⟨a, hxin, by simp [g]⟩
      have hsn_not : some none ∉ (as.map g).toFinset := by
        rw [List.mem_toFinset, List.mem_map]
        rintro ⟨z, _, hz⟩; by_cases hza : z = a <;> simp [g, hza] at hz
      have hcard_g : (as.map g).toFinset.card = as.toFinset.card := by
        have hfin_eq : (as.map g).toFinset = as.toFinset.image g := by
          ext y; simp [List.mem_toFinset]
        rw [hfin_eq]
        exact Finset.card_image_of_injOn fun u _ v _ huv ↦ by
          by_cases hu : u = a <;> by_cases hv : v = a
          · exact hu.trans hv.symm
          · simp [g, hu, hv] at huv
          · simp [g, hu, hv] at huv
          · simp only [g, hu, hv, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at huv
            exact huv
      have hcard_l : (a :: as).toFinset.card = as.toFinset.card := by
        rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hxin)]
      refine ⟨by simp, by simp [hmap_g], List.mem_cons_self,
        List.mem_cons_of_mem _ hnone_mem, ?_⟩
      rw [List.toFinset_cons, Finset.card_insert_of_notMem hsn_not, hcard_g, hcard_l]
    · have hcnt' : 2 ≤ as.count x := by
        rw [List.count_cons, beq_eq_false_iff_ne.mpr ha] at hcnt; simpa using hcnt
      obtain ⟨hlen, hmap, hsn, hn, hcard⟩ := ih hcnt'
      let s0 : Option (Option {z : X // z ≠ x}) := some (some ⟨a, ha⟩)
      have hrep : replaceFirstOcc x (a :: as) = s0 :: replaceFirstOcc x as := by
        simp [replaceFirstOcc, ha, s0]
      rw [hrep]
      have hmem_iff : s0 ∈ (replaceFirstOcc x as).toFinset ↔ a ∈ as.toFinset := by
        simp only [List.mem_toFinset]
        refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
        · rw [← hmap]; exact List.mem_map.mpr ⟨s0, hm, rfl⟩
        · rw [← hmap, List.mem_map] at hm; rcases hm with ⟨b, hb, hba⟩
          rcases b with _ | (_ | z)
          · simp [Ne.symm ha] at hba
          · simp [Ne.symm ha] at hba
          · have hzeq : z = ⟨a, ha⟩ := Subtype.ext hba; subst hzeq; exact hb
      have hcard_step :
          (s0 :: replaceFirstOcc x as).toFinset.card = (a :: as).toFinset.card + 1 := by
        rw [List.toFinset_cons, List.toFinset_cons]
        by_cases has_in : a ∈ as.toFinset
        · rw [Finset.insert_eq_of_mem (hmem_iff.mpr has_in), Finset.insert_eq_of_mem has_in, hcard]
        · rw [Finset.card_insert_of_notMem (mt hmem_iff.mp has_in),
            Finset.card_insert_of_notMem has_in, hcard]
      exact ⟨by simp [hlen], by simp [s0, hmap], List.mem_cons_of_mem _ hsn,
        List.mem_cons_of_mem _ hn, hcard_step⟩

private lemma nodup_of_toFinset_card_eq_length {Z : Type*} [DecidableEq Z] {l : List Z}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  by_contra hnd
  have hsub := List.dedup_sublist l
  have hlt : l.dedup.length < l.length :=
    Nat.lt_of_le_of_ne hsub.length_le fun hle ↦ hnd ((hsub.eq_of_length hle) ▸ List.nodup_dedup _)
  have : l.toFinset.card < l.length := by simpa [List.card_toFinset] using hlt
  omega

private lemma multilinearization_nat_aux {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {m : ℕ} :
    ∀ k : ℕ, ∀ (Y : Type) (g : FreeAlgebra R Y) (u : FreeMonoid Y),
      SatisfiesPoly R A g → g.totalDegree ≤ m →
      FreeAlgebra.wordCoeff g u = 1 → u.toList.length = m →
      (∀ s : Finset Y, (∀ x ∈ u.toList, x ∈ s) → m - s.card ≤ k) →
      ∃ (Z : Type) (h : FreeAlgebra R Z) (v : FreeMonoid Z),
        SatisfiesPoly R A h ∧ h.totalDegree ≤ m ∧
        FreeAlgebra.wordCoeff h v = 1 ∧ v.toList.length = m ∧ v.toList.Nodup := by
  intro k
  induction k with
  | zero =>
    intro Y g u hsat hdeg hu hlen hbound
    classical
    have hle := hbound u.toList.toFinset (fun _ hx ↦ List.mem_toFinset.mpr hx)
    have hcard_le : u.toList.toFinset.card ≤ m := hlen ▸ List.toFinset_card_le u.toList
    exact ⟨Y, g, u, hsat, hdeg, hu, hlen, nodup_of_toFinset_card_eq_length (by omega)⟩
  | succ k ih =>
    intro Y g u hsat hdeg hu hlen hbound
    classical
    by_cases hnodup : u.toList.Nodup
    · exact ⟨Y, g, u, hsat, hdeg, hu, hlen, hnodup⟩
    · have hex_dup : ∃ x ∈ u.toList, 2 ≤ u.toList.count x := by
        by_contra h; push Not at h
        refine hnodup (List.nodup_iff_count_le_one.mpr fun x ↦ ?_)
        by_cases hx : x ∈ u.toList
        · exact Nat.lt_succ_iff.mp (h x hx)
        · rw [List.count_eq_zero.mpr hx]; omega
      obtain ⟨x, hx_mem, hxcnt⟩ := hex_dup
      let g₁ := g - FreeAlgebra.zeroSubst R x g
      have hsat₁ : SatisfiesPoly R A g₁ := hsat.sub (hsat.comp_algHom (FreeAlgebra.zeroSubst R x))
      have hdeg₁ : g₁.totalDegree ≤ m := by
        rw [FreeAlgebra.totalDegree_le_iff]; intro w hw
        rw [FreeAlgebra.wordCoeff_sub_zeroSubst] at hw
        by_cases h1 : 1 ≤ FreeMonoid.varDegree x w
        · simp only [h1, ↓reduceIte] at hw; exact (FreeAlgebra.totalDegree_le_iff.mp hdeg) w hw
        · simp [h1] at hw
      have hg₁_zero : ∀ w, FreeMonoid.varDegree x w = 0 → FreeAlgebra.wordCoeff g₁ w = 0 := by
        intro w hw; rw [FreeAlgebra.wordCoeff_sub_zeroSubst]; simp [hw]
      have hu₁ : FreeAlgebra.wordCoeff g₁ u = 1 := by
        rw [FreeAlgebra.wordCoeff_sub_zeroSubst,
          ite_eq_left (FreeMonoid.one_le_varDegree_iff.mpr hx_mem), hu]
      let Y' := Option (Option {z : Y // z ≠ x})
      let g₂ : FreeAlgebra R Y' := FreeAlgebra.partialLinearize R x g₁
      let u' : FreeMonoid Y' := FreeMonoid.ofList (replaceFirstOcc x u.toList)
      obtain ⟨hlen', hmap', hsn', hn', hcard'⟩ := replaceFirstOcc_spec x u.toList hxcnt
      have hu₂ : FreeAlgebra.wordCoeff g₂ u' = 1 := by
        rw [FreeAlgebra.wordCoeff_partialLinearize_of_zeroSubst_eq_zero x hg₁_zero]
        have h12 : 1 ≤ FreeMonoid.varDegree (some none) u' ∧ 1 ≤ FreeMonoid.varDegree none u' :=
          ⟨FreeMonoid.one_le_varDegree_iff.mpr (by simpa [u'] using hsn'),
           FreeMonoid.one_le_varDegree_iff.mpr (by simpa [u'] using hn')⟩
        rw [ite_eq_left h12, show FreeMonoid.map (FreeAlgebra.collapsePartialVar x) u' = u from
          FreeMonoid.ext (by simpa [u'] using hmap'), hu₁]
      refine ih Y' g₂ u' (hsat₁.partialLinearize x)
        ((FreeAlgebra.totalDegree_partialLinearize_le x g₁).trans hdeg₁) hu₂
        (by simpa [u', hlen'] using hlen) fun s' hs' ↦ ?_
      have hle_u := hbound u.toList.toFinset (fun _ hz ↦ List.mem_toFinset.mpr hz)
      have hs'_ge : u.toList.toFinset.card + 1 ≤ s'.card := by
        calc u.toList.toFinset.card + 1 = u'.toList.toFinset.card := by
              simpa [u'] using hcard'.symm
          _ ≤ s'.card := Finset.card_le_card fun z hz ↦ hs' z (List.mem_toFinset.mp hz)
      have hcard_lt : u.toList.toFinset.card < m :=
        Nat.lt_of_le_of_ne (hlen ▸ List.toFinset_card_le u.toList) fun hEq ↦
          hnodup (nodup_of_toFinset_card_eq_length (hEq.trans hlen.symm))
      omega

/-- **Kaplansky's Multilinearization Theorem (general commutative-ring form)**: if an `R`-algebra
ring `A` satisfies a polynomial `f : FreeAlgebra R X` of total degree `m ≤ d` possessing a word
`w₀` of length `m` whose coefficient `wordCoeff f w₀` is a unit in `R`, then `A` satisfies a monic
homogeneous multilinear polynomial `FreeAlgebra.multilinearPoly R c` of degree `m ≤ d` with
`c 1 = 1`; moreover, if `m = 0` then `Subsingleton A`, and if `Nontrivial A` then
`1 ≤ m ∧ m ≤ d`. -/
theorem exists_multilinear_satisfiesPoly_of_satisfiesPoly {R : Type*} {X : Type u} {A : Type*}
    [CommRing R] [Ring A] [Algebra R A] {m d : ℕ} {f : FreeAlgebra R X} {w₀ : FreeMonoid X}
    (hdeg : f.totalDegree ≤ m) (hmd : m ≤ d) (hw₀_len : w₀.toList.length = m)
    (hw₀_unit : IsUnit (FreeAlgebra.wordCoeff f w₀)) (hsat : SatisfiesPoly R A f) :
    (∃ c : Equiv.Perm (Fin m) → R,
        c 1 = 1 ∧ SatisfiesPoly R A (FreeAlgebra.multilinearPoly R c)) ∧
      (m = 0 → Subsingleton A) ∧ (Nontrivial A → 1 ≤ m ∧ m ≤ d) := by
  classical
  obtain ⟨ucoeff, hucoeff⟩ := hw₀_unit
  let f_norm : FreeAlgebra R X := (↑ucoeff⁻¹ : R) • f
  have hsat_norm : SatisfiesPoly R A f_norm := hsat.smul _
  have hw₀_one : FreeAlgebra.wordCoeff f_norm w₀ = 1 := by
    rw [FreeAlgebra.wordCoeff_smul, smul_eq_mul, ← hucoeff, Units.inv_mul]
  have hdeg_norm : f_norm.totalDegree ≤ m := by
    rw [FreeAlgebra.totalDegree_le_iff]; intro w hw
    rw [FreeAlgebra.wordCoeff_smul] at hw
    exact (FreeAlgebra.totalDegree_le_iff.mp hdeg) w (right_ne_zero_of_smul hw)
  have hm0_sub : m = 0 → Subsingleton A := by
    rintro rfl
    have hf_one : f_norm = 1 := by
      apply FreeAlgebra.ext; intro w; rw [FreeAlgebra.wordCoeff_one]
      by_cases hw_nil : w.toList = []
      · have hw_eq : w = w₀ := FreeMonoid.ext
          (hw_nil.trans (List.eq_nil_of_length_eq_zero hw₀_len).symm)
        rw [ite_eq_left hw_nil, hw_eq, hw₀_one]
      · rw [ite_eq_right hw_nil]; by_contra hne
        exact hw_nil (List.eq_nil_of_length_eq_zero
          (Nat.le_zero.mp ((FreeAlgebra.totalDegree_le_iff.mp hdeg_norm) w hne)))
    exact subsingleton_of_zero_eq_one (by simpa [hf_one] using (hsat_norm (fun _ ↦ (0 : A))).symm)
  have hnt_pos : Nontrivial A → 1 ≤ m ∧ m ≤ d := fun _ ↦
    ⟨by by_contra hm0; exact not_subsingleton A (hm0_sub (by omega)), hmd⟩
  refine ⟨?_, hm0_sub, hnt_pos⟩
  by_cases hm0 : m = 0
  · subst hm0; have : Subsingleton A := hm0_sub rfl
    exact ⟨fun _ ↦ 1, rfl, fun _ ↦ Subsingleton.elim _ _⟩
  · have hm_pos : 1 ≤ m := by omega
    let S₀ : Finset X :=
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid f_norm).coeff.support.biUnion
        (fun w ↦ w.toList.toFinset)
    have hS₀ : ∀ w : FreeMonoid X, FreeAlgebra.wordCoeff f_norm w ≠ 0 →
        ∀ x ∈ w.toList, x ∈ S₀ := fun w hw x hx ↦
      Finset.mem_biUnion.mpr ⟨w, Finsupp.mem_support_iff.mpr hw, List.mem_toFinset.mpr hx⟩
    let eS₀ : S₀ ≃ Fin S₀.card := S₀.equivFin
    let emb : X → ℕ := fun x ↦ if hx : x ∈ S₀ then (eS₀ ⟨x, hx⟩).val + 1 else 0
    let g₀ : FreeAlgebra R ℕ := FreeAlgebra.rename emb f_norm
    let u₀ : FreeMonoid ℕ := FreeMonoid.map emb w₀
    by_cases hR : Subsingleton R
    · have : Subsingleton A := Module.subsingleton R A
      exact ⟨fun _ ↦ 1, rfl, fun _ ↦ Subsingleton.elim _ _⟩
    · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
      have hw₀_ne : FreeAlgebra.wordCoeff f_norm w₀ ≠ 0 := by rw [hw₀_one]; exact one_ne_zero
      have hu₀_one : FreeAlgebra.wordCoeff g₀ u₀ = 1 := by
        rw [show g₀ = FreeAlgebra.rename emb f_norm from rfl,
          wordCoeff_rename_of_injOn fun v hv hmap ↦
            eq_of_freeMonoid_map_eq hmap fun a ha b hb hab ↦ by
              have haS := hS₀ v hv a ha; have hbS := hS₀ w₀ hw₀_ne b hb
              simp only [emb, haS, hbS, ↓reduceDIte, Nat.add_right_cancel_iff] at hab
              exact congrArg Subtype.val (eS₀.injective (Fin.ext hab))]
        exact hw₀_one
      have hdeg₀ : g₀.totalDegree ≤ m := by
        rw [FreeAlgebra.totalDegree_le_iff]; intro w hw
        rw [show g₀ = FreeAlgebra.rename emb f_norm from rfl, wordCoeff_rename_eq_sum] at hw
        obtain ⟨v, hv_mem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
        have hv_eq : FreeMonoid.map emb v = w := by by_contra hne; simp [hne] at hterm
        rw [← hv_eq, FreeMonoid.toList_map, List.length_map]
        exact (FreeAlgebra.totalDegree_le_iff.mp hdeg_norm) v (Finsupp.mem_support_iff.mp hv_mem)
      obtain ⟨Z, h₁, v, hsat₁, hdeg₁, hv_one, hv_len, hv_nodup⟩ :=
        multilinearization_nat_aux (m - u₀.toList.toFinset.card) ℕ g₀ u₀
          (hsat_norm.rename emb) hdeg₀ hu₀_one (by simpa [u₀] using hw₀_len)
          (fun s hs ↦ by
            have := Finset.card_le_card (s := u₀.toList.toFinset) (t := s)
              fun z hz ↦ hs z (List.mem_toFinset.mp hz)
            omega)
      let T : Finset Z := v.toList.toFinset
      have hT_card : T.card = m := by rw [List.toFinset_card_of_nodup hv_nodup, hv_len]
      let killOut : FreeAlgebra R Z →ₐ[R] FreeAlgebra R Z :=
        FreeAlgebra.lift R fun z ↦ if z ∈ T then FreeAlgebra.ι R z else 0
      let h₂ := filterVars v.toList (killOut h₁)
      have hsat₂ : SatisfiesPoly R A h₂ :=
        satisfiesPoly_filterVars v.toList (hsat₁.comp_algHom killOut)
      have hwc_kill : ∀ w : FreeMonoid Z,
          FreeAlgebra.wordCoeff (killOut h₁) w =
            if ∀ z ∈ w.toList, z ∈ T then FreeAlgebra.wordCoeff h₁ w else 0 :=
        FreeAlgebra.wordCoeff_lift_ite_ι (fun z ↦ z ∈ T) h₁
      have hv₂_one : FreeAlgebra.wordCoeff h₂ v = 1 := by
        rw [wordCoeff_filterVars, ite_eq_left (fun z hz ↦ hz), hwc_kill,
          ite_eq_left (fun z hz ↦ List.mem_toFinset.mpr hz), hv_one]
      have hsupp₂ : ∀ w : FreeMonoid Z, FreeAlgebra.wordCoeff h₂ w ≠ 0 →
          w.toList.length = m ∧ w.toList.Nodup ∧ (∀ z ∈ w.toList, z ∈ T) := fun w hw ↦ by
        rw [wordCoeff_filterVars] at hw
        by_cases hsub : ∀ z ∈ v.toList, z ∈ w.toList
        · rw [ite_eq_left hsub, hwc_kill] at hw
          by_cases hwT : ∀ z ∈ w.toList, z ∈ T
          · rw [ite_eq_left hwT] at hw
            have hlen_le := (FreeAlgebra.totalDegree_le_iff.mp hdeg₁) w hw
            have hfin_eq : w.toList.toFinset = T := Finset.Subset.antisymm
              (fun z hz ↦ hwT z (List.mem_toFinset.mp hz))
              (fun z hz ↦ List.mem_toFinset.mpr (hsub z (List.mem_toFinset.mp hz)))
            have hcard_w : w.toList.toFinset.card = m := by rw [hfin_eq, hT_card]
            have hcard_le_len : m ≤ w.toList.length := hcard_w ▸ List.toFinset_card_le w.toList
            have hlen_w : w.toList.length = m := by omega
            exact ⟨hlen_w, nodup_of_toFinset_card_eq_length (hcard_w.trans hlen_w.symm), hwT⟩
          · rw [ite_eq_right hwT] at hw; exact absurd rfl hw
        · rw [ite_eq_right hsub] at hw; exact absurd rfl hw
      let idxFun : Fin m → T := fun i ↦
        ⟨v.toList[i.val]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
      have hidx_inj : Function.Injective idxFun := fun i j hij ↦
        Fin.ext ((hv_nodup.getElem_inj_iff (hi := by omega) (hj := by omega)).mp
          (congrArg Subtype.val hij))
      have : Fintype T := inferInstance
      have hcard_eq_fin : Fintype.card (Fin m) = Fintype.card T := by simp [hT_card]
      let eBij : Fin m ≃ T :=
        Equiv.ofBijective idxFun
          ((Fintype.bijective_iff_injective_and_card idxFun).mpr ⟨hidx_inj, hcard_eq_fin⟩)
      let eT : T ≃ Fin m := eBij.symm
      let proj : Z → Fin m := fun z ↦ if hz : z ∈ T then eT ⟨z, hz⟩ else ⟨0, by omega⟩
      let P : FreeAlgebra R (Fin m) := FreeAlgebra.rename proj h₂
      let c : Equiv.Perm (Fin m) → R := fun σ ↦
        FreeAlgebra.wordCoeff P (FreeMonoid.ofList (List.ofFn σ))
      have hP_eq : P = FreeAlgebra.multilinearPoly R c := by
        apply FreeAlgebra.ext; intro w
        by_cases hex : ∃ σ : Equiv.Perm (Fin m), w = FreeMonoid.ofList (List.ofFn σ)
        · obtain ⟨σ, rfl⟩ := hex; rw [FreeAlgebra.wordCoeff_multilinearPoly_ofFn]
        · push Not at hex
          rw [FreeAlgebra.wordCoeff_multilinearPoly_eq_zero_of_forall_ne R c hex]
          by_contra hw_ne
          rw [show P = FreeAlgebra.rename proj h₂ from rfl, wordCoeff_rename_eq_sum] at hw_ne
          obtain ⟨w₀, hw₀_mem, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw_ne
          have hw_eq : FreeMonoid.map proj w₀ = w := by by_contra hne; simp [hne] at hterm_ne
          obtain ⟨hlen₀, hnodup₀, hwT₀⟩ := hsupp₂ w₀ (Finsupp.mem_support_iff.mp hw₀_mem)
          have hnodup_w : w.toList.Nodup := by
            rw [← hw_eq, FreeMonoid.toList_map]
            exact hnodup₀.map_on fun a ha b hb hab ↦ by
              have haT := hwT₀ a ha; have hbT := hwT₀ b hb
              simp only [proj, haT, hbT, ↓reduceDIte] at hab
              exact congrArg Subtype.val (eT.injective hab)
          have hlen_w : w.toList.length = m := by
            rw [← hw_eq, FreeMonoid.toList_map, List.length_map, hlen₀]
          let f_w : Fin m → Fin m := fun i ↦ w.toList[i.val]'(by omega)
          have hf_inj : Function.Injective f_w := fun i j hij ↦
            Fin.ext ((hnodup_w.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hij)
          let σ : Equiv.Perm (Fin m) :=
            Equiv.ofBijective f_w (Finite.injective_iff_bijective.mp hf_inj)
          refine hex σ (FreeMonoid.ext ?_)
          rw [FreeMonoid.toList_ofList]
          exact List.ext_getElem (by simp [hlen_w]) fun i _ _ ↦ by simp [σ, f_w]
      have hmap_v :
          FreeMonoid.map proj v = FreeMonoid.ofList (List.ofFn (1 : Equiv.Perm (Fin m))) := by
        refine FreeMonoid.ext ?_
        rw [FreeMonoid.toList_map, FreeMonoid.toList_ofList]
        refine List.ext_getElem (by simp [hv_len]) fun i hi₁ _ ↦ ?_
        have hi_lt : i < m := by simpa [hv_len] using hi₁
        have hmem_i : v.toList[i] ∈ T := List.mem_toFinset.mpr (List.getElem_mem _)
        simp only [List.getElem_map, proj, hmem_i, ↓reduceDIte, List.getElem_ofFn,
          Equiv.Perm.one_apply]
        exact eBij.symm_apply_apply ⟨i, hi_lt⟩
      have hc1 : c 1 = 1 := by
        change FreeAlgebra.wordCoeff P (FreeMonoid.ofList (List.ofFn (1 : Equiv.Perm (Fin m)))) = 1
        rw [← hmap_v]
        have hwc : FreeAlgebra.wordCoeff P (FreeMonoid.map proj v) = FreeAlgebra.wordCoeff h₂ v :=
          wordCoeff_rename_of_injOn fun w₀ hw₀ hmap ↦
            eq_of_freeMonoid_map_eq hmap fun a ha b hb hab ↦ by
              have haT := (hsupp₂ w₀ hw₀).2.2 a ha
              have hbT : b ∈ T := List.mem_toFinset.mpr hb
              simp only [proj, haT, hbT, ↓reduceDIte] at hab
              exact congrArg Subtype.val (eT.injective hab)
        rw [hwc, hv₂_one]
      exact ⟨c, hc1, hP_eq ▸ hsat₂.rename proj⟩

/-- **Kaplansky's Multilinearization Theorem over a field**: if a `K`-algebra `A` over a field `K`
satisfies a nonzero polynomial `f : FreeAlgebra K X` of total degree `f.totalDegree ≤ d`, then `A`
satisfies a monic homogeneous multilinear polynomial `FreeAlgebra.multilinearPoly K c` of degree
`m = f.totalDegree ≤ d` with `c 1 = 1` (and `1 ≤ m ∧ m ≤ d` whenever `A` is nontrivial). -/
theorem exists_multilinear_satisfiesPoly_of_ne_zero {K : Type*} {X : Type u} {A : Type*}
    [Field K] [Ring A] [Algebra K A] {d : ℕ} {f : FreeAlgebra K X} (hf : f ≠ 0)
    (hd : f.totalDegree ≤ d) (hsat : SatisfiesPoly K A f) :
    (∃ c : Equiv.Perm (Fin f.totalDegree) → K,
        c 1 = 1 ∧ SatisfiesPoly K A (FreeAlgebra.multilinearPoly K c)) ∧
      (f.totalDegree = 0 → Subsingleton A) ∧
      (Nontrivial A → 1 ≤ f.totalDegree ∧ f.totalDegree ≤ d) := by
  obtain ⟨w₀, hw₀_ne, hw₀_len⟩ := FreeAlgebra.exists_wordCoeff_ne_zero_length_eq_totalDegree hf
  exact exists_multilinear_satisfiesPoly_of_satisfiesPoly le_rfl hd hw₀_len hw₀_ne.isUnit hsat

/-- **Scalar-extension invariance of homogeneous multilinear identities ($R$-algebra form)**: if an
`R`-algebra `A` satisfies `FreeAlgebra.multilinearPoly R c`, then for every commutative `R`-algebra
`S`, the tensor-product base change `S ⊗[R] A` satisfies `FreeAlgebra.multilinearPoly R c` as an
`R`-algebra. -/
theorem SatisfiesPoly.baseChange_of_multilinear {R A : Type*} (S : Type*) [CommSemiring R]
    [CommSemiring S] [Algebra R S] [Semiring A] [Algebra R A] {d : ℕ}
    {c : Equiv.Perm (Fin d) → R} (hsat : SatisfiesPoly R A (FreeAlgebra.multilinearPoly R c)) :
    SatisfiesPoly R (S ⊗[R] A) (FreeAlgebra.multilinearPoly R c) := by
  rw [satisfiesPoly_multilinearPoly_iff] at hsat ⊢
  ext v; rw [zero_apply]
  have hpure : ∀ (s : Fin d → S) (a : Fin d → A),
      multilinearEval R (S ⊗[R] A) c (fun i ↦ s i ⊗ₜ[R] a i) = 0 := by
    intro s a
    have hprod : ∀ σ : Equiv.Perm (Fin d),
        (List.ofFn fun i : Fin d ↦ s (σ i) ⊗ₜ[R] a (σ i)).prod =
          (∏ i : Fin d, s i) ⊗ₜ[R] (List.ofFn fun i : Fin d ↦ a (σ i)).prod := by
      intro σ
      have hlist : ∀ (m : ℕ) (f : Fin m → S) (g : Fin m → A),
          (List.ofFn fun i : Fin m ↦ f i ⊗ₜ[R] g i).prod =
            (List.ofFn f).prod ⊗ₜ[R] (List.ofFn g).prod := by
        intro m f g; induction m with
        | zero => simp [Algebra.TensorProduct.one_def]
        | succ m ih =>
          rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
            List.prod_cons, ih, Algebra.TensorProduct.tmul_mul_tmul]
      rw [hlist d (fun i ↦ s (σ i)) (fun i ↦ a (σ i))]
      have hs_perm : (List.ofFn fun i : Fin d ↦ s (σ i)).prod = ∏ i : Fin d, s i := by
        rw [Fin.prod_ofFn]; exact Equiv.prod_comp σ s
      rw [hs_perm]
    rw [multilinearEval_apply]; simp_rw [hprod, ← TensorProduct.tmul_smul]
    rw [← TensorProduct.tmul_sum, ← multilinearEval_apply, hsat, zero_apply,
      TensorProduct.tmul_zero]
  suffices hrec : ∀ (k : ℕ) (hk : k ≤ d) (w : Fin d → S ⊗[R] A),
      (∀ i : Fin d, k ≤ i.val → ∃ (si : S) (ai : A), w i = si ⊗ₜ[R] ai) →
      multilinearEval R (S ⊗[R] A) c w = 0 from
    hrec d le_rfl v (fun i hi ↦ absurd i.isLt (not_lt_of_ge hi))
  intro k; induction k with
  | zero =>
    intro _ w hw; choose s a hsa using fun i : Fin d ↦ hw i (Nat.zero_le _)
    rw [funext hsa]; exact hpure s a
  | succ k ih =>
    intro hk w hw
    let ik : Fin d := ⟨k, hk⟩
    have hstep : ∀ x : S ⊗[R] A, multilinearEval R (S ⊗[R] A) c (Function.update w ik x) = 0 := by
      intro x; refine TensorProduct.inductionOn x ?_ ?_
      · intro sk ak
        refine ih (Nat.le_of_succ_le hk) (Function.update w ik (sk ⊗ₜ[R] ak)) fun i hi ↦ ?_
        by_cases hik : i = ik
        · subst hik; exact ⟨sk, ak, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne hik]
          exact hw i (Nat.lt_of_le_of_ne hi fun hval ↦ hik (Fin.ext hval.symm))
      · intro y z hy hz; rw [MultilinearMap.map_update_add, hy, hz, add_zero]
    simpa using hstep (w ik)

/-- **Scalar-extension invariance of homogeneous multilinear identities ($S$-algebra form)**: if an
`R`-algebra `A` satisfies `FreeAlgebra.multilinearPoly R c`, then for every commutative `R`-algebra
`S`, `S ⊗[R] A` satisfies `FreeAlgebra.multilinearPoly S (algebraMap R S ∘ c)` (equivalently, the
coefficientwise image `FreeAlgebra.mapRingHom (algebraMap R S) (multilinearPoly R c)`). -/
theorem SatisfiesPoly.baseChange_algebra_of_multilinear {R A : Type*} (S : Type*) [CommSemiring R]
    [CommSemiring S] [Algebra R S] [Semiring A] [Algebra R A] {d : ℕ}
    {c : Equiv.Perm (Fin d) → R} (hsat : SatisfiesPoly R A (FreeAlgebra.multilinearPoly R c)) :
    SatisfiesPoly S (S ⊗[R] A) (FreeAlgebra.multilinearPoly S (algebraMap R S ∘ c)) ∧
      SatisfiesPoly S (S ⊗[R] A)
        (FreeAlgebra.mapRingHom (algebraMap R S) (FreeAlgebra.multilinearPoly R c)) := by
  have hR := hsat.baseChange_of_multilinear S
  have hS : SatisfiesPoly S (S ⊗[R] A) (FreeAlgebra.multilinearPoly S (algebraMap R S ∘ c)) := by
    intro v; rw [FreeAlgebra.lift_multilinearPoly]
    have hv := hR v; rw [FreeAlgebra.lift_multilinearPoly] at hv
    simp_rw [Function.comp_apply, algebraMap_smul S]; exact hv
  have hmap_eq : FreeAlgebra.mapRingHom (algebraMap R S) (FreeAlgebra.multilinearPoly R c) =
      FreeAlgebra.multilinearPoly S (algebraMap R S ∘ c) := by
    rw [FreeAlgebra.multilinearPoly_def, FreeAlgebra.multilinearPoly_def, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Algebra.smul_def, map_mul, FreeAlgebra.mapRingHom_algebraMap, ← Algebra.smul_def,
      map_list_prod]
    congr 2; rw [List.map_ofFn]; ext i; simp
  exact ⟨hS, hmap_eq ▸ hS⟩

end MultilinearizationAndBaseChange

end Algebra
