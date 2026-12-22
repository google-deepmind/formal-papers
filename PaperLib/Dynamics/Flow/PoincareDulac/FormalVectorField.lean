module

public import PaperLib.RingTheory.MvPowerSeries.CoordAuto
public import PaperLib.RingTheory.MvPowerSeries.Derivation
public import Mathlib.RingTheory.Derivation.Lie

import Mathlib.Data.Finset.Interval

/-!
# Multivariate Formal Vector Fields and Lie Brackets

This module formalizes multivariate formal vector fields over an arbitrary commutative ring `R`
and variable index type `σ`, their Lie algebra structure and Lie-algebra isomorphism with formal
`R`-derivations of `MvPowerSeries σ R` (for finite `σ`), and the vanishing-order and homogeneous
gradings compatible with the Lie bracket.

## Main declarations

- `PaperLib.Dynamics.FormalVectorField`, `PaperLib.Dynamics.FormalVectorField.ofFun`,
  `PaperLib.Dynamics.FormalVectorField.coeff`: formal vector fields `∑ i, v_i(X) ∂_i` with
  componentwise `R`-module and `MvPowerSeries σ R`-module operations and coefficient extraction.
- `PaperLib.Dynamics.FormalVectorField.monomial`,
  `PaperLib.Dynamics.FormalVectorField.homogComp`,
  `PaperLib.Dynamics.FormalVectorField.homogSubmodule`,
  `PaperLib.Dynamics.FormalVectorField.diagLinear`: monomial basis vector fields `r X^α ∂_i`,
  degree-`j` homogeneous projections and submodules, and diagonal linear vector fields
  `∑ i, λ_i X_i ∂_i`.
- `PaperLib.Dynamics.FormalVectorField.instBracket`,
  `PaperLib.Dynamics.FormalVectorField.instLieRing`,
  `PaperLib.Dynamics.FormalVectorField.instLieAlgebra`,
  `PaperLib.Dynamics.FormalVectorField.toDerivation`,
  `PaperLib.Dynamics.FormalVectorField.toDerivationEquiv`: the commutator Lie algebra structure
  `⁅u, v⁆_i = ∑ j, (u_j ∂_j v_i - v_j ∂_j u_i)` and its Lie-algebra isomorphism with
  `Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)`.
- `PaperLib.Dynamics.FormalVectorField.lie_monomial_monomial`,
  `PaperLib.Dynamics.FormalVectorField.lie_diagLinear_monomial`,
  `PaperLib.Dynamics.FormalVectorField.toDerivation_diagLinear_one`: explicit bracket formulas on
  monomials and diagonal linear fields, identifying `diagLinear 1` with
  `MvPowerSeries.eulerDerivation`.
- `PaperLib.Dynamics.FormalVectorField.vanishingSubmodule`,
  `PaperLib.Dynamics.FormalVectorField.vanishingLieSubalgebra`,
  `PaperLib.Dynamics.FormalVectorField.le_order_toDerivation_apply`,
  `PaperLib.Dynamics.FormalVectorField.lie_mem_vanishingSubmodule_of_mem`,
  `PaperLib.Dynamics.FormalVectorField.homogComp_lie_homogComp`,
  `PaperLib.Dynamics.FormalVectorField.homogComp_lie`,
  `PaperLib.Dynamics.FormalVectorField.not_lie_monomial_finTwo_mem_vanishingSubmodule_four`:
  the vanishing-order filtration `F^p`, order shift of formal derivations, graded bracket
  inclusions `⁅F^p, F^q⁆ ⊆ F^{p + q - 1}` and `⁅H_p, H_q⁆ ⊆ H_{p + q - 1}`, homogeneous bracket
  expansion, and sharpness witness on `Fin 2`.

## References

- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*,
  Grundlehren der mathematischen Wissenschaften 250, Springer (1988),
  DOI `10.1007/978-1-4612-1037-5`.
- S.-N. Chow, C. Li, and D. Wang, *Normal Forms and Bifurcation of Planar Vector Fields*,
  Cambridge University Press (1994), DOI `10.1017/cbo9780511665639`.
- N. T. Zung, *Convergence versus integrability in Poincaré–Dulac normal form*,
  Math. Res. Lett. (2002), DOI `10.4310/mrl.2002.v9.n2.a8`.
* Tatjana Petek, Valery G. Romanovski, *Computation of Normal Forms for Systems with Many
  Parameters*, arXiv:2305.01739 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Dynamics

open MvPowerSeries

/-! ### 1. Multivariate formal vector fields and module operations -/

/-- A multivariate formal vector field `∑ i, v_i(X) ∂_i` over a commutative ring `R` with
variable index type `σ`, represented by its family of power series components `val i`. -/
@[ext]
structure FormalVectorField (σ R : Type*) [CommRing R] where
  /-- The component power series `(v_i)_{i \in \sigma}` of the formal vector field
  `\sum_i v_i(X) \partial_i`. -/
  val : σ → MvPowerSeries σ R

namespace FormalVectorField

section ModuleStructure

variable {σ R : Type*} [CommRing R]

/-- Componentwise extensionality equivalence for `PaperLib.Dynamics.FormalVectorField`. -/
theorem ext_val_iff {u v : FormalVectorField σ R} : u = v ↔ ∀ i : σ, u.val i = v.val i :=
  ⟨fun h i ↦ congrArg (fun w ↦ w.val i) h, fun h ↦ FormalVectorField.ext (funext h)⟩

private lemma ext_val {u v : FormalVectorField σ R} (h : ∀ i : σ, u.val i = v.val i) : u = v :=
  FormalVectorField.ext (funext h)

instance : Zero (FormalVectorField σ R) := ⟨⟨0⟩⟩

instance : Inhabited (FormalVectorField σ R) := ⟨0⟩

instance : Add (FormalVectorField σ R) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

instance : Neg (FormalVectorField σ R) := ⟨fun u ↦ ⟨-u.val⟩⟩

instance : Sub (FormalVectorField σ R) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

instance instSMul {S : Type*} [SMul S (MvPowerSeries σ R)] : SMul S (FormalVectorField σ R) :=
  ⟨fun c u ↦ ⟨c • u.val⟩⟩

@[simp, grind =] theorem val_zero : (0 : FormalVectorField σ R).val = 0 := rfl

@[simp, grind =] theorem val_add (u v : FormalVectorField σ R) : (u + v).val = u.val + v.val := rfl

@[simp, grind =] theorem val_neg (u : FormalVectorField σ R) : (-u).val = -u.val := rfl

@[simp, grind =] theorem val_sub (u v : FormalVectorField σ R) : (u - v).val = u.val - v.val := rfl

@[simp, grind =]
theorem val_smul {S : Type*} [SMul S (MvPowerSeries σ R)] (c : S) (u : FormalVectorField σ R) :
    (c • u).val = c • u.val :=
  rfl

instance : AddCommGroup (FormalVectorField σ R) where
  add := (· + ·)
  add_assoc u v w := by refine ext_val fun i ↦ add_assoc _ _ _
  zero := 0
  zero_add u := by refine ext_val fun i ↦ zero_add _
  add_zero u := by refine ext_val fun i ↦ add_zero _
  nsmul := (· • ·)
  nsmul_zero u := by refine ext_val fun i ↦ zero_nsmul _
  nsmul_succ n u := by refine ext_val fun i ↦ succ_nsmul _ _
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg u v := by refine ext_val fun i ↦ sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' u := by refine ext_val fun i ↦ zero_zsmul _
  zsmul_succ' n u := by refine ext_val fun i ↦ SubNegMonoid.zsmul_succ' n (u.val i)
  zsmul_neg' n u := by refine ext_val fun i ↦ SubNegMonoid.zsmul_neg' n (u.val i)
  neg_add_cancel u := by refine ext_val fun i ↦ neg_add_cancel _
  add_comm u v := by refine ext_val fun i ↦ add_comm _ _

/-- Componentwise `S`-module structure on `PaperLib.Dynamics.FormalVectorField σ R` induced by
any `S`-module structure on `MvPowerSeries σ R`. -/
instance instModule {S : Type*} [Semiring S] [Module S (MvPowerSeries σ R)] :
    Module S (FormalVectorField σ R) where
  smul := (· • ·)
  one_smul u := by refine ext_val fun i ↦ one_smul S _
  mul_smul r s u := by refine ext_val fun i ↦ mul_smul r s _
  smul_zero r := by refine ext_val fun _ ↦ smul_zero r
  smul_add r u v := by refine ext_val fun i ↦ smul_add r _ _
  add_smul r s u := by refine ext_val fun i ↦ add_smul r s _
  zero_smul u := by refine ext_val fun i ↦ zero_smul S _

/-- Componentwise scalar-tower compatibility on `PaperLib.Dynamics.FormalVectorField σ R`
inherited from `MvPowerSeries σ R`. -/
instance instIsScalarTower {S T : Type*} [SMul S T] [SMul S (MvPowerSeries σ R)]
    [SMul T (MvPowerSeries σ R)] [IsScalarTower S T (MvPowerSeries σ R)] :
    IsScalarTower S T (FormalVectorField σ R) where
  smul_assoc r f u := by refine ext_val fun i ↦ smul_assoc r f _

@[simp, grind =]
theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → FormalVectorField σ R) :
    (∑ k ∈ s, f k).val = ∑ k ∈ s, (f k).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The canonical `R`-linear equivalence between component families `σ → MvPowerSeries σ R`
and `PaperLib.Dynamics.FormalVectorField σ R`. -/
def ofFun : (σ → MvPowerSeries σ R) ≃ₗ[R] FormalVectorField σ R where
  toFun f := ⟨f⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

theorem ofFun_def (f : σ → MvPowerSeries σ R) : ofFun f = ⟨f⟩ := by rfl

@[grind =] theorem ofFun_apply (f : σ → MvPowerSeries σ R) : ofFun f = ⟨f⟩ := by rfl

@[simp, grind =]
theorem ofFun_symm_apply (v : FormalVectorField σ R) : (ofFun (σ := σ) (R := R)).symm v = v.val :=
  by rfl

@[simp, grind =] theorem val_ofFun (f : σ → MvPowerSeries σ R) : (ofFun f).val = f := by rfl

/-- Coefficient of `X^d ∂_i` in a formal vector field `v`. -/
def coeff (i : σ) (d : σ →₀ ℕ) (v : FormalVectorField σ R) : R :=
  MvPowerSeries.coeff d (v.val i)

theorem coeff_def (i : σ) (d : σ →₀ ℕ) (v : FormalVectorField σ R) :
    coeff i d v = MvPowerSeries.coeff d (v.val i) := by rfl

@[simp, grind =]
theorem coeff_mk (f : σ → MvPowerSeries σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff i d (⟨f⟩ : FormalVectorField σ R) = MvPowerSeries.coeff d (f i) := by rfl

@[simp, grind =]
theorem coeff_ofFun (f : σ → MvPowerSeries σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff i d (ofFun f) = MvPowerSeries.coeff d (f i) := by rfl

@[simp]
theorem coeff_zero (i : σ) (d : σ →₀ ℕ) : coeff i d (0 : FormalVectorField σ R) = 0 := by
  simp [coeff_def]

@[simp]
theorem coeff_add (i : σ) (d : σ →₀ ℕ) (u v : FormalVectorField σ R) :
    coeff i d (u + v) = coeff i d u + coeff i d v := by simp [coeff_def]

@[simp]
theorem coeff_neg (i : σ) (d : σ →₀ ℕ) (u : FormalVectorField σ R) :
    coeff i d (-u) = -coeff i d u := by simp [coeff_def]

@[simp]
theorem coeff_sub (i : σ) (d : σ →₀ ℕ) (u v : FormalVectorField σ R) :
    coeff i d (u - v) = coeff i d u - coeff i d v := by simp [coeff_def]

@[simp]
theorem coeff_smul (i : σ) (d : σ →₀ ℕ) (r : R) (u : FormalVectorField σ R) :
    coeff i d (r • u) = r * coeff i d u := by simp [coeff_def]

/-- Scalar multiplication of a formal vector field by `c : S` scales every coefficient by `c`
whenever `(S, R, MvPowerSeries σ R)` forms a scalar tower. -/
theorem coeff_smul_of_tower {S : Type*} [SMul S R] [SMul S (MvPowerSeries σ R)]
    [IsScalarTower S R (MvPowerSeries σ R)] (i : σ) (d : σ →₀ ℕ) (c : S)
    (u : FormalVectorField σ R) :
    coeff i d (c • u) = c • coeff i d u := by
  have h : MvPowerSeries.constantCoeff
      (((c • (1 : R)) * coeff i d u) • (1 : MvPowerSeries σ R)) =
      MvPowerSeries.constantCoeff ((c • coeff i d u) • (1 : MvPowerSeries σ R)) := by
    rw [← smul_smul, smul_one_smul R c, ← smul_assoc]
  rw [MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_smul, map_one,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  rw [← smul_one_smul R c u, coeff_smul, h]

@[simp]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → FormalVectorField σ R)
    (i : σ) (d : σ →₀ ℕ) :
    coeff i d (∑ k ∈ s, f k) = ∑ k ∈ s, coeff i d (f k) := by
  simp [coeff_def, Finset.sum_apply, map_sum]

/-- Two formal vector fields with the same coefficients at every `(i, d)` are equal. -/
theorem ext_coeff {u v : FormalVectorField σ R}
    (h : ∀ (i : σ) (d : σ →₀ ℕ), coeff i d u = coeff i d v) : u = v :=
  ext_val fun i ↦ MvPowerSeries.ext fun d ↦ h i d

/-- Coefficientwise characterization of equality in `PaperLib.Dynamics.FormalVectorField`. -/
theorem ext_coeff_iff {u v : FormalVectorField σ R} :
    u = v ↔ ∀ (i : σ) (d : σ →₀ ℕ), coeff i d u = coeff i d v :=
  ⟨fun h _ _ ↦ h ▸ rfl, ext_coeff⟩

end ModuleStructure

section MonomialHomogDiag

variable {σ R : Type*} [CommRing R]

section Monomial

variable [DecidableEq σ]

/-- The monomial formal vector field `r X^d ∂_i`. -/
def monomial (i : σ) (d : σ →₀ ℕ) (r : R) : FormalVectorField σ R :=
  ⟨Pi.single i (MvPowerSeries.monomial d r)⟩

theorem monomial_def (i : σ) (d : σ →₀ ℕ) (r : R) :
    monomial i d r = ⟨Pi.single i (MvPowerSeries.monomial d r)⟩ := by rfl

@[simp, grind =]
theorem val_monomial (i : σ) (d : σ →₀ ℕ) (r : R) :
    (monomial i d r).val = Pi.single i (MvPowerSeries.monomial d r) := by rfl

@[simp]
theorem val_monomial_self (i : σ) (d : σ →₀ ℕ) (r : R) :
    (monomial i d r).val i = MvPowerSeries.monomial d r := Pi.single_eq_same i _

@[simp]
theorem val_monomial_of_ne {i j : σ} (hji : j ≠ i) (d : σ →₀ ℕ) (r : R) :
    (monomial i d r).val j = 0 := Pi.single_eq_of_ne hji _

@[simp]
theorem coeff_monomial (i j : σ) (d e : σ →₀ ℕ) (r : R) :
    coeff j e (monomial i d r) = if j = i ∧ e = d then r else 0 := by
  by_cases hji : j = i
  · subst hji; simp [coeff_def, MvPowerSeries.coeff_monomial]
  · simp [coeff_def, hji]

theorem coeff_monomial_same (i : σ) (d : σ →₀ ℕ) (r : R) :
    coeff i d (monomial i d r) = r := by simp

theorem coeff_monomial_of_ne {i j : σ} (hji : j ≠ i) (d e : σ →₀ ℕ) (r : R) :
    coeff j e (monomial i d r) = 0 := by simp [hji]

@[simp]
theorem monomial_zero (i : σ) (d : σ →₀ ℕ) : monomial i d (0 : R) = 0 := by
  refine ext_val fun j ↦ ?_; by_cases hji : j = i <;> simp [hji]

theorem monomial_add (i : σ) (d : σ →₀ ℕ) (r s : R) :
    monomial i d (r + s) = monomial i d r + monomial i d s := by
  refine ext_val fun j ↦ ?_; by_cases hji : j = i <;> simp [hji, map_add]

theorem monomial_neg (i : σ) (d : σ →₀ ℕ) (r : R) :
    monomial i d (-r) = -monomial i d r := by
  refine ext_val fun j ↦ ?_; by_cases hji : j = i <;> simp [hji]

theorem monomial_sub (i : σ) (d : σ →₀ ℕ) (r s : R) :
    monomial i d (r - s) = monomial i d r - monomial i d s := by
  refine ext_val fun j ↦ ?_; by_cases hji : j = i <;> simp [hji]

@[simp]
theorem smul_monomial (c r : R) (i : σ) (d : σ →₀ ℕ) :
    c • monomial i d r = monomial i d (c * r) := by
  refine ext_coeff fun j e ↦ ?_
  by_cases hji : j = i <;> by_cases hed : e = d <;> simp [hji, hed]

end Monomial

section HomogComp

/-- The degree-`j` homogeneous component `homogComp j v` of a formal vector field `v`. -/
def homogComp (j : ℕ) (v : FormalVectorField σ R) : FormalVectorField σ R :=
  ⟨MvPowerSeries.homogCompFamily j v.val⟩

theorem homogComp_def (j : ℕ) (v : FormalVectorField σ R) :
    homogComp j v = ⟨MvPowerSeries.homogCompFamily j v.val⟩ := by rfl

@[simp, grind =]
theorem val_homogComp (j : ℕ) (v : FormalVectorField σ R) :
    (homogComp j v).val = MvPowerSeries.homogCompFamily j v.val := by rfl

@[simp, grind =]
theorem val_homogComp_apply (j : ℕ) (v : FormalVectorField σ R) (i : σ) :
    (homogComp j v).val i = MvPowerSeries.homogeneousComponent j (v.val i) :=
  MvPowerSeries.homogCompFamily_apply j v.val i

@[simp, grind =]
theorem coeff_homogComp (j : ℕ) (v : FormalVectorField σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff i d (homogComp j v) = if d.degree = j then coeff i d v else 0 := by
  rw [coeff_def, val_homogComp_apply, MvPowerSeries.coeff_homogeneousComponent]; rfl

@[simp]
theorem homogComp_zero_arg (j : ℕ) : homogComp j (0 : FormalVectorField σ R) = 0 := by
  refine ext_val fun i ↦ ?_; simp

@[simp]
theorem homogComp_add (j : ℕ) (u v : FormalVectorField σ R) :
    homogComp j (u + v) = homogComp j u + homogComp j v := by
  refine ext_val fun i ↦ ?_; simp

@[simp]
theorem homogComp_neg (j : ℕ) (u : FormalVectorField σ R) :
    homogComp j (-u) = -homogComp j u := by
  refine ext_val fun i ↦ ?_; simp

@[simp]
theorem homogComp_sub (j : ℕ) (u v : FormalVectorField σ R) :
    homogComp j (u - v) = homogComp j u - homogComp j v := by
  refine ext_val fun i ↦ ?_; simp

@[simp]
theorem homogComp_smul (j : ℕ) (r : R) (u : FormalVectorField σ R) :
    homogComp j (r • u) = r • homogComp j u := by
  refine ext_val fun i ↦ ?_; simp

@[simp]
theorem homogComp_sum {ι : Type*} (j : ℕ) (s : Finset ι) (f : ι → FormalVectorField σ R) :
    homogComp j (∑ k ∈ s, f k) = ∑ k ∈ s, homogComp j (f k) := by
  refine ext_val fun i ↦ ?_; simp [Finset.sum_apply, map_sum]

/-- Idempotence and orthogonality of homogeneous projections `homogComp p` and `homogComp q`. -/
theorem homogComp_homogComp (p q : ℕ) (v : FormalVectorField σ R) :
    homogComp p (homogComp q v) = if p = q then homogComp p v else 0 := by
  refine ext_val fun i ↦ ?_
  have h := congrFun (MvPowerSeries.homogCompFamily_homogCompFamily p q v.val) i
  split_ifs with hpq <;> simpa [hpq] using h

/-- Every component of `homogComp j v` is a homogeneous power series of total degree `j`. -/
theorem isHomogeneous_val_homogComp (j : ℕ) (v : FormalVectorField σ R) (i : σ) :
    MvPowerSeries.IsHomogeneous ((homogComp j v).val i) j :=
  MvPowerSeries.isHomogeneous_homogCompFamily j v.val i

/-- Action of `homogComp j` on a monomial vector field `monomial i d r`. -/
theorem homogComp_monomial [DecidableEq σ] (j : ℕ) (i : σ) (d : σ →₀ ℕ) (r : R) :
    homogComp j (monomial i d r) = if d.degree = j then monomial i d r else 0 := by
  refine ext_coeff fun k e ↦ ?_
  rw [coeff_homogComp]
  by_cases hd2 : d.degree = j
  · simp only [hd2, ↓reduceIte, coeff_monomial]
    by_cases hed : e = d
    · subst hed; simp [hd2]
    · simp [hed]
  · simp only [hd2, ↓reduceIte, coeff_zero, coeff_monomial]
    by_cases hed : e = d
    · subst hed; simp [hd2]
    · simp [hed]

/-- `homogComp j` packaged as an `R`-linear endomorphism of `FormalVectorField σ R`. -/
def homogCompLM (j : ℕ) : FormalVectorField σ R →ₗ[R] FormalVectorField σ R where
  toFun := homogComp j
  map_add' := by intro u v; exact homogComp_add j u v
  map_smul' := by intro r u; exact homogComp_smul j r u

@[simp, grind =]
theorem homogCompLM_apply (j : ℕ) (v : FormalVectorField σ R) :
    homogCompLM j v = homogComp j v := by rfl

private lemma isHomogeneous_zero {p : ℕ} :
    MvPowerSeries.IsHomogeneous (0 : MvPowerSeries σ R) p := fun hd ↦ (hd rfl).elim

private lemma isHomogeneous_sub {f g : MvPowerSeries σ R} {p : ℕ}
    (hf : MvPowerSeries.IsHomogeneous f p) (hg : MvPowerSeries.IsHomogeneous g p) :
    MvPowerSeries.IsHomogeneous (f - g) p := by
  intro d hd
  rw [map_sub] at hd
  by_cases hfd : MvPowerSeries.coeff d f = 0
  · exact hg fun hgd ↦ hd (by rw [hfd, hgd, sub_zero])
  · exact hf hfd

private lemma isHomogeneous_smul {f : MvPowerSeries σ R} {p : ℕ} (r : R)
    (hf : MvPowerSeries.IsHomogeneous f p) : MvPowerSeries.IsHomogeneous (r • f) p := by
  intro d hd; rw [MvPowerSeries.coeff_smul] at hd; exact hf (right_ne_zero_of_mul hd)

variable (σ R) in
/-- The `R`-submodule of formal vector fields homogeneous of total degree `j`. -/
def homogSubmodule (j : ℕ) : Submodule R (FormalVectorField σ R) where
  carrier := {v | ∀ i : σ, MvPowerSeries.IsHomogeneous (v.val i) j}
  zero_mem' := by intro _; exact isHomogeneous_zero
  add_mem' := by intro _ _ hu hv i; exact MvPowerSeries.IsHomogeneous.add (hu i) (hv i)
  smul_mem' := by intro r _ hv i; exact isHomogeneous_smul r (hv i)

@[grind =]
theorem mem_homogSubmodule_iff {j : ℕ} {v : FormalVectorField σ R} :
    v ∈ homogSubmodule σ R j ↔ ∀ i : σ, MvPowerSeries.IsHomogeneous (v.val i) j := by
  exact Iff.rfl

/-- A formal vector field is homogeneous of degree `j` iff it equals its `j`-th homogeneous
component. -/
theorem mem_homogSubmodule_iff_homogComp {j : ℕ} {v : FormalVectorField σ R} :
    v ∈ homogSubmodule σ R j ↔ homogComp j v = v := by
  rw [mem_homogSubmodule_iff, ext_val_iff]
  refine forall_congr' fun i ↦ ?_
  rw [MvPowerSeries.isHomogeneous_iff_eq_homogeneousComponent, eq_comm, val_homogComp_apply]

/-- Coefficient characterization of `homogSubmodule σ R j`: every coefficient of degree `≠ j`
vanishes. -/
theorem mem_homogSubmodule_iff_coeff {j : ℕ} {v : FormalVectorField σ R} :
    v ∈ homogSubmodule σ R j ↔ ∀ (i : σ) (d : σ →₀ ℕ), d.degree ≠ j → coeff i d v = 0 := by
  refine ⟨fun hv i d hd ↦ MvPowerSeries.IsHomogeneous.coeff_eq_zero (hv i) hd, fun hv i d hd ↦ ?_⟩
  by_contra hne
  change ¬ Finsupp.weight (fun _ ↦ 1) d = j at hne
  rw [← Finsupp.degree_eq_weight_one] at hne
  exact hd (hv i d hne)

/-- Every projection `homogComp j v` belongs to `homogSubmodule σ R j`. -/
theorem homogComp_mem_homogSubmodule (j : ℕ) (v : FormalVectorField σ R) :
    homogComp j v ∈ homogSubmodule σ R j := isHomogeneous_val_homogComp j v

/-- A monomial vector field `monomial i d r` of degree `d.degree = j` belongs to
`homogSubmodule σ R j`. -/
theorem monomial_mem_homogSubmodule [DecidableEq σ] {i : σ} {d : σ →₀ ℕ} {j : ℕ}
    (hd : d.degree = j) (r : R) : monomial i d r ∈ homogSubmodule σ R j := by
  rw [mem_homogSubmodule_iff_homogComp, homogComp_monomial, ite_eq_left hd]

end HomogComp

section DiagLinear

/-- The diagonal linear formal vector field `∑ i, λ_i X_i ∂_i`. -/
def diagLinear (lam : σ → R) : FormalVectorField σ R :=
  ⟨fun i ↦ MvPowerSeries.C (lam i) * MvPowerSeries.X i⟩

theorem diagLinear_def (lam : σ → R) :
    diagLinear lam = ⟨fun i ↦ MvPowerSeries.C (lam i) * MvPowerSeries.X i⟩ := by rfl

@[simp, grind =]
theorem val_diagLinear (lam : σ → R) (i : σ) :
    (diagLinear lam).val i = MvPowerSeries.C (lam i) * MvPowerSeries.X i := by rfl

theorem coeff_diagLinear [DecidableEq σ] (lam : σ → R) (i : σ) (d : σ →₀ ℕ) :
    coeff i d (diagLinear lam) = if d = Finsupp.single i 1 then lam i else 0 := by
  simp [coeff_def, MvPowerSeries.coeff_X]

@[simp]
theorem diagLinear_zero : diagLinear (0 : σ → R) = 0 := by
  refine ext_val fun i ↦ ?_; simp

theorem diagLinear_add (lam₁ lam₂ : σ → R) :
    diagLinear (lam₁ + lam₂) = diagLinear lam₁ + diagLinear lam₂ := by
  refine ext_val fun i ↦ ?_; simp [map_add, add_mul]

theorem diagLinear_neg (lam : σ → R) : diagLinear (-lam) = -diagLinear lam := by
  refine ext_val fun i ↦ ?_; simp

theorem diagLinear_sub (lam₁ lam₂ : σ → R) :
    diagLinear (lam₁ - lam₂) = diagLinear lam₁ - diagLinear lam₂ := by
  refine ext_val fun i ↦ ?_; simp [sub_mul]

@[simp]
theorem diagLinear_smul (r : R) (lam : σ → R) :
    diagLinear (r • lam) = r • diagLinear lam := by
  refine ext_val fun i ↦ ?_; simp [MvPowerSeries.smul_eq_C_mul, mul_assoc]

/-- Decomposition of `diagLinear lam` as a finite sum of degree-`1` monomial vector fields. -/
theorem diagLinear_eq_sum_monomial [Fintype σ] [DecidableEq σ] (lam : σ → R) :
    diagLinear lam = ∑ i : σ, monomial i (Finsupp.single i 1) (lam i) := by
  refine ext_coeff fun j d ↦ ?_
  rw [coeff_diagLinear, coeff_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Every `diagLinear lam` is homogeneous of degree `1`. -/
theorem diagLinear_mem_homogSubmodule_one (lam : σ → R) :
    diagLinear lam ∈ homogSubmodule σ R 1 := by
  rw [mem_homogSubmodule_iff]
  intro i d hd
  classical
  rw [val_diagLinear, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, mul_ite, mul_one,
    mul_zero] at hd
  split_ifs at hd with hdi
  · subst hdi; simp [Finsupp.weight_apply]
  · exact (hd rfl).elim

@[simp]
theorem homogComp_diagLinear_one (lam : σ → R) :
    homogComp 1 (diagLinear lam) = diagLinear lam :=
  mem_homogSubmodule_iff_homogComp.mp (diagLinear_mem_homogSubmodule_one lam)

theorem homogComp_diagLinear_of_ne {j : ℕ} (hj : j ≠ 1) (lam : σ → R) :
    homogComp j (diagLinear lam) = 0 := by
  refine ext_coeff fun i d ↦ ?_
  rw [coeff_homogComp, coeff_zero]
  split_ifs with hd
  · exact mem_homogSubmodule_iff_coeff.mp (diagLinear_mem_homogSubmodule_one lam) i d (by omega)
  · rfl

end DiagLinear

end MonomialHomogDiag

/-! ### 2. Lie algebra structure and isomorphism with formal derivations -/

section MonomialDerivHelpers

variable {σ R : Type*} [CommRing R]

private lemma pderiv_monomial_series (i : σ) (s : σ →₀ ℕ) (a : R) :
    MvPowerSeries.pderiv i (MvPowerSeries.monomial s a) =
      MvPowerSeries.monomial (s - Finsupp.single i 1) (a * s i) := by
  rw [← MvPolynomial.coe_monomial, MvPowerSeries.pderiv_coe, MvPolynomial.pderiv_monomial,
    MvPolynomial.coe_monomial]

private lemma X_mul_pderiv_monomial_series (i : σ) (m : σ →₀ ℕ) (r : R) :
    MvPowerSeries.X i * MvPowerSeries.pderiv i (MvPowerSeries.monomial m r) =
      (m i : R) • MvPowerSeries.monomial m r := by
  rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_monomial, MvPowerSeries.pderiv_coe,
    ← MvPolynomial.coe_mul, MvPolynomial.X_mul_pderiv_monomial,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_nsmul,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial,
    ← Nat.cast_smul_eq_nsmul R]

private lemma monomial_mul_pderiv_monomial_series (i : σ) (α β : σ →₀ ℕ) (a b : R) :
    MvPowerSeries.monomial α a * MvPowerSeries.pderiv i (MvPowerSeries.monomial β b) =
      MvPowerSeries.monomial (α + β - Finsupp.single i 1) (a * b * β i) := by
  rw [pderiv_monomial_series, MvPowerSeries.monomial_mul_monomial, mul_assoc]
  by_cases hβ : β i = 0
  · simp [hβ, map_zero]
  · have hexp : α + (β - Finsupp.single i 1) = α + β - Finsupp.single i 1 := by
      ext k
      by_cases hk : k = i
      · subst hk
        have hbi : 1 ≤ β k := Nat.one_le_iff_ne_zero.mpr hβ
        simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hk]
    rw [hexp]

end MonomialDerivHelpers

section LieStructure

variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- The Lie bracket of formal vector fields `u` and `v`, defined componentwise by
`⁅u, v⁆_i = ∑ j, (u_j ∂_j v_i - v_j ∂_j u_i)`. -/
instance instBracket : Bracket (FormalVectorField σ R) (FormalVectorField σ R) where
  bracket u v :=
    ⟨fun i ↦ ∑ j : σ, (u.val j * MvPowerSeries.pderiv j (v.val i) -
      v.val j * MvPowerSeries.pderiv j (u.val i))⟩

@[simp, grind =]
theorem val_lie (u v : FormalVectorField σ R) (i : σ) :
    ⁅u, v⁆.val i = ∑ j : σ, (u.val j * MvPowerSeries.pderiv j (v.val i) -
      v.val j * MvPowerSeries.pderiv j (u.val i)) := rfl

private lemma mkDerivation_val_apply (v : FormalVectorField σ R) (f : MvPowerSeries σ R) :
    MvPowerSeries.mkDerivation R σ v.val f = ∑ j : σ, MvPowerSeries.pderiv j f * v.val j := by
  rw [MvPowerSeries.mkDerivation_apply]; rfl

private lemma mkDerivation_val_smul (r : R) (v : FormalVectorField σ R) :
    MvPowerSeries.mkDerivation R σ (r • v).val = r • MvPowerSeries.mkDerivation R σ v.val := by
  refine MvPowerSeries.derivation_ext fun i ↦ ?_
  rw [val_smul, MvPowerSeries.mkDerivation_X, smul_apply, MvPowerSeries.mkDerivation_X,
    Pi.smul_apply]

private lemma mkDerivation_val_injective :
    Function.Injective (fun v : FormalVectorField σ R ↦ MvPowerSeries.mkDerivation R σ v.val) := by
  intro u v h
  dsimp only at h
  refine ext_val fun i ↦ ?_
  rw [← MvPowerSeries.mkDerivation_X (R := R) u.val i,
    ← MvPowerSeries.mkDerivation_X (R := R) v.val i, h]

private lemma mkDerivation_val_lie (u v : FormalVectorField σ R) :
    MvPowerSeries.mkDerivation R σ ⁅u, v⁆.val =
      ⁅MvPowerSeries.mkDerivation R σ u.val, MvPowerSeries.mkDerivation R σ v.val⁆ := by
  refine MvPowerSeries.derivation_ext fun i ↦ ?_
  rw [MvPowerSeries.mkDerivation_X, val_lie, Derivation.commutator_apply,
    MvPowerSeries.mkDerivation_X, MvPowerSeries.mkDerivation_X, mkDerivation_val_apply,
    mkDerivation_val_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (u.val j), mul_comm (v.val j)]

instance instLieRing : LieRing (FormalVectorField σ R) where
  add_lie u v w := by
    refine mkDerivation_val_injective ?_; dsimp only
    rw [mkDerivation_val_lie, val_add, map_add, LieRing.add_lie, ← mkDerivation_val_lie,
      ← mkDerivation_val_lie, ← map_add, ← val_add]
  lie_add u v w := by
    refine mkDerivation_val_injective ?_; dsimp only
    rw [mkDerivation_val_lie, val_add, map_add, LieRing.lie_add, ← mkDerivation_val_lie,
      ← mkDerivation_val_lie, ← map_add, ← val_add]
  lie_self u := by
    refine mkDerivation_val_injective ?_; dsimp only
    rw [mkDerivation_val_lie, lie_self, val_zero, map_zero]
  leibniz_lie u v w := by
    refine mkDerivation_val_injective ?_; dsimp only
    rw [mkDerivation_val_lie, mkDerivation_val_lie, LieRing.leibniz_lie, ← mkDerivation_val_lie,
      ← mkDerivation_val_lie, ← mkDerivation_val_lie, ← mkDerivation_val_lie, val_add, map_add]

private lemma lie_smul_ring (r : R) (u v : FormalVectorField σ R) : ⁅u, r • v⁆ = r • ⁅u, v⁆ := by
  refine mkDerivation_val_injective ?_; dsimp only
  rw [mkDerivation_val_lie, mkDerivation_val_smul, mkDerivation_val_smul, mkDerivation_val_lie]
  refine Derivation.ext fun f ↦ ?_
  simp only [Derivation.commutator_apply, smul_apply, Derivation.map_smul, smul_sub]

/-- The commutator `S`-Lie algebra structure on `PaperLib.Dynamics.FormalVectorField σ R` for
any commutative base ring `S` and `S`-algebra `R`. -/
instance instLieAlgebra {S : Type*} [CommRing S] [Algebra S R] :
    LieAlgebra S (FormalVectorField σ R) where
  lie_smul s u v := by
    rw [← algebraMap_smul R s v, ← algebraMap_smul R s ⁅u, v⁆, lie_smul_ring]

/-- The canonical `R`-Lie algebra homomorphism sending a formal vector field `v` to the formal
`R`-derivation `f ↦ ∑ j, ∂_j f * v_j` of `MvPowerSeries σ R`. -/
def toDerivation :
    FormalVectorField σ R →ₗ⁅R⁆ Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) where
  toFun v := MvPowerSeries.mkDerivation R σ v.val
  map_add' _ _ := by rw [val_add, map_add]
  map_smul' r v := by simp only [RingHom.id_apply]; exact mkDerivation_val_smul r v
  map_lie' {u v} := by exact mkDerivation_val_lie u v

theorem toDerivation_def (v : FormalVectorField σ R) :
    toDerivation v = MvPowerSeries.mkDerivation R σ v.val := by rfl

@[simp, grind =]
theorem toDerivation_apply (v : FormalVectorField σ R) (f : MvPowerSeries σ R) :
    toDerivation v f = ∑ j : σ, MvPowerSeries.pderiv j f * v.val j :=
  mkDerivation_val_apply v f

@[simp high, grind =]
theorem toDerivation_X (v : FormalVectorField σ R) (i : σ) :
    toDerivation v (MvPowerSeries.X i) = v.val i :=
  MvPowerSeries.mkDerivation_X v.val i

theorem toDerivation_injective : Function.Injective (toDerivation (σ := σ) (R := R)) :=
  mkDerivation_val_injective

theorem toDerivation_surjective : Function.Surjective (toDerivation (σ := σ) (R := R)) := by
  intro D
  refine ⟨⟨fun i ↦ D (MvPowerSeries.X i)⟩, MvPowerSeries.derivation_ext fun i ↦ ?_⟩
  exact toDerivation_X ⟨fun j ↦ D (MvPowerSeries.X j)⟩ i

theorem toDerivation_bijective : Function.Bijective (toDerivation (σ := σ) (R := R)) :=
  ⟨toDerivation_injective, toDerivation_surjective⟩

/-- The canonical `R`-Lie algebra isomorphism between `FormalVectorField σ R` and
`Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)`. -/
def toDerivationEquiv :
    FormalVectorField σ R ≃ₗ⁅R⁆ Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  { toDerivation with
    invFun := fun D ↦ ⟨fun i ↦ D (MvPowerSeries.X i)⟩
    left_inv := fun v ↦ by refine ext_val fun i ↦ toDerivation_X v i
    right_inv := fun D ↦ MvPowerSeries.derivation_ext fun i ↦ toDerivation_X _ i }

theorem toDerivationEquiv_def :
    (toDerivationEquiv (σ := σ) (R := R)).toLieHom = toDerivation := by rfl

@[simp, grind =]
theorem toDerivationEquiv_apply (v : FormalVectorField σ R) :
    toDerivationEquiv v = toDerivation v := by rfl

@[simp, grind =]
theorem toDerivationEquiv_symm_apply (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) :
    toDerivationEquiv.symm D = ⟨fun i ↦ D (MvPowerSeries.X i)⟩ := by rfl

/-- Componentwise expression for `⁅u, v⁆` in terms of `toDerivation`:
`⁅u, v⁆_i = u(v_i) - v(u_i)`. -/
theorem val_lie_eq_toDerivation (u v : FormalVectorField σ R) (i : σ) :
    ⁅u, v⁆.val i = toDerivation u (v.val i) - toDerivation v (u.val i) := by
  rw [val_lie, toDerivation_apply, toDerivation_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (u.val j), mul_comm (v.val j)]

/-- Action of `toDerivation (monomial i d r)` on any formal power series. -/
theorem toDerivation_monomial [DecidableEq σ] (i : σ) (d : σ →₀ ℕ) (r : R)
    (f : MvPowerSeries σ R) :
    toDerivation (monomial i d r) f = MvPowerSeries.monomial d r * MvPowerSeries.pderiv i f := by
  rw [toDerivation_apply, Finset.sum_eq_single i]
  · rw [val_monomial_self, mul_comm]
  · intro j _ hji; rw [val_monomial_of_ne hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Action of `toDerivation (diagLinear lam)` on any formal power series. -/
theorem toDerivation_diagLinear (lam : σ → R) (f : MvPowerSeries σ R) :
    toDerivation (diagLinear lam) f =
      ∑ i : σ, MvPowerSeries.C (lam i) * MvPowerSeries.X i * MvPowerSeries.pderiv i f := by
  rw [toDerivation_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [val_diagLinear, mul_comm]

/-- Under `toDerivation`, `diagLinear (fun _ ↦ 1)` is the multivariate Euler derivation. -/
theorem toDerivation_diagLinear_one :
    toDerivation (diagLinear (fun _ : σ ↦ (1 : R))) = MvPowerSeries.eulerDerivation σ R := by
  refine MvPowerSeries.derivation_ext fun i ↦ ?_
  rw [toDerivation_X, val_diagLinear, map_one, one_mul, MvPowerSeries.eulerDerivation_X]

/-- Explicit Lie bracket formula for two monomial formal vector fields. -/
theorem lie_monomial_monomial [DecidableEq σ] (i j : σ) (α β : σ →₀ ℕ) (a b : R) :
    ⁅monomial i α a, monomial j β b⁆ =
      monomial j (α + β - Finsupp.single i 1) (a * b * β i) -
        monomial i (α + β - Finsupp.single j 1) (a * b * α j) := by
  refine ext_val fun k ↦ ?_
  rw [val_lie, val_sub, Pi.sub_apply, Finset.sum_sub_distrib]
  have h1 : ∑ s : σ, (monomial i α a).val s *
        MvPowerSeries.pderiv s ((monomial j β b).val k) =
      (monomial j (α + β - Finsupp.single i 1) (a * b * β i)).val k := by
    rw [Finset.sum_eq_single i]
    · rw [val_monomial_self]
      by_cases hkj : k = j
      · subst hkj; rw [val_monomial_self, val_monomial_self, monomial_mul_pderiv_monomial_series]
      · rw [val_monomial_of_ne hkj, val_monomial_of_ne hkj, map_zero, mul_zero]
    · intro s _ hsi; rw [val_monomial_of_ne hsi, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : ∑ s : σ, (monomial j β b).val s *
        MvPowerSeries.pderiv s ((monomial i α a).val k) =
      (monomial i (α + β - Finsupp.single j 1) (a * b * α j)).val k := by
    rw [Finset.sum_eq_single j]
    · rw [val_monomial_self]
      by_cases hki : k = i
      · subst hki; rw [val_monomial_self, val_monomial_self, monomial_mul_pderiv_monomial_series,
          add_comm β α, mul_comm b a]
      · rw [val_monomial_of_ne hki, val_monomial_of_ne hki, map_zero, mul_zero]
    · intro s _ hsj; rw [val_monomial_of_ne hsj, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h1, h2]

/-- Componentwise Lie bracket with a diagonal linear formal vector field `diagLinear lam`:
`⁅diagLinear lam, v⁆_i = (toDerivation (diagLinear lam)) (v_i) - lam i • v_i`. -/
theorem val_lie_diagLinear (lam : σ → R) (v : FormalVectorField σ R) (i : σ) :
    ⁅diagLinear lam, v⁆.val i =
      toDerivation (diagLinear lam) (v.val i) - lam i • v.val i := by
  rw [val_lie_eq_toDerivation, val_diagLinear, ← MvPowerSeries.smul_eq_C_mul, Derivation.map_smul,
    toDerivation_X]

/-- Diagonal linear vector fields act diagonally on monomial vector fields:
`⁅diagLinear lam, monomial i α r⁆ = ((∑ j, (α j : R) * lam j) - lam i) • monomial i α r`. -/
theorem lie_diagLinear_monomial [DecidableEq σ] (lam : σ → R)
    (i : σ) (α : σ →₀ ℕ) (r : R) :
    ⁅diagLinear lam, monomial i α r⁆ =
      ((∑ j : σ, (α j : R) * lam j) - lam i) • monomial i α r := by
  refine ext_val fun k ↦ ?_
  rw [val_lie_diagLinear, val_smul, Pi.smul_apply]
  by_cases hki : k = i
  · subst hki
    rw [val_monomial_self, toDerivation_diagLinear, sub_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, X_mul_pderiv_monomial_series, MvPowerSeries.smul_eq_C_mul,
      MvPowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_comm (lam j)]
  · rw [val_monomial_of_ne hki, map_zero, smul_zero, smul_zero, sub_self]

end LieStructure

/-! ### 3. Vanishing-order filtration and graded bracket compatibility -/

section HomogDerivHelpers

variable {σ R : Type*} [CommRing R]

private lemma isHomogeneous_pderiv {f : MvPowerSeries σ R} {q : ℕ} (j : σ)
    (hf : MvPowerSeries.IsHomogeneous f q) :
    MvPowerSeries.IsHomogeneous (MvPowerSeries.pderiv j f) (q - 1) := by
  intro d hd
  rw [MvPowerSeries.coeff_pderiv] at hd
  have hdeg : (d + Finsupp.single j 1).degree = q := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.degree_single] at hdeg
  change Finsupp.weight (fun _ ↦ 1) d = q - 1
  rw [← Finsupp.degree_eq_weight_one]
  omega

private lemma pderiv_eq_zero_of_isHomogeneous_zero {f : MvPowerSeries σ R} (j : σ)
    (hf : MvPowerSeries.IsHomogeneous f 0) : MvPowerSeries.pderiv j f = 0 := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_zero,
    MvPowerSeries.IsHomogeneous.coeff_eq_zero hf (by simp), zero_mul]

private lemma coeff_mul_pderiv_eq_sum_homogComp (m : ℕ) (f g : MvPowerSeries σ R) (j : σ)
    {d : σ →₀ ℕ} (hd : d.degree = m) :
    MvPowerSeries.coeff d (f * MvPowerSeries.pderiv j g) =
      ∑ p ∈ Finset.range (m + 2), MvPowerSeries.coeff d
        (MvPowerSeries.homogeneousComponent p f *
          MvPowerSeries.pderiv j (MvPowerSeries.homogeneousComponent (m + 1 - p) g)) := by
  classical
  rw [MvPowerSeries.coeff_mul]
  simp_rw [MvPowerSeries.coeff_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  have hdeg : uv.1.degree + uv.2.degree = m := by rw [← map_add, huv, hd]
  rw [Finset.sum_eq_single uv.1.degree]
  · rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left rfl, MvPowerSeries.coeff_pderiv,
      MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_homogeneousComponent, ite_eq_left]
    rw [map_add, Finsupp.degree_single]; omega
  · intro p _ hp
    rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right (Ne.symm hp), zero_mul]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

end HomogDerivHelpers

section FiltrationAndGrading

variable {σ R : Type*} [CommRing R]

private lemma le_order_sum {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries σ R) {m : ℕ∞}
    (hg : ∀ i ∈ s, m ≤ (g i).order) : m ≤ (∑ i ∈ s, g i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact MvPowerSeries.le_order_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

variable (σ R) in
/-- The `R`-submodule `vanishingSubmodule σ R p` (`F^p`) of formal vector fields whose components
all vanish to order at least `p` at the origin. -/
def vanishingSubmodule (p : ℕ) : Submodule R (FormalVectorField σ R) where
  carrier := {v | ∀ i : σ, (p : ℕ∞) ≤ (v.val i).order}
  zero_mem' := by intro _; simp
  add_mem' := by intro _ _ hu hv i; exact MvPowerSeries.le_order_add (hu i) (hv i)
  smul_mem' := by intro _ _ hv i; exact (hv i).trans MvPowerSeries.le_order_smul

@[grind =]
theorem mem_vanishingSubmodule_iff {p : ℕ} {v : FormalVectorField σ R} :
    v ∈ vanishingSubmodule σ R p ↔ ∀ i : σ, (p : ℕ∞) ≤ (v.val i).order := by exact Iff.rfl

/-- Coefficientwise characterization of `vanishingSubmodule σ R p`: all coefficients of total
degree strictly less than `p` vanish. -/
theorem mem_vanishingSubmodule_iff_coeff {p : ℕ} {v : FormalVectorField σ R} :
    v ∈ vanishingSubmodule σ R p ↔
      ∀ (i : σ) (d : σ →₀ ℕ), d.degree < p → coeff i d v = 0 := by
  simp_rw [mem_vanishingSubmodule_iff, MvPowerSeries.le_order_iff, Nat.cast_lt, coeff_def]

/-- The vanishing-order filtration is antitone in `p`. -/
theorem vanishingSubmodule_antitone : Antitone (vanishingSubmodule σ R) := fun _ _ hpq _ hv i ↦
  (Nat.cast_le.mpr hpq).trans (hv i)

@[simp]
theorem vanishingSubmodule_zero : vanishingSubmodule σ R 0 = ⊤ := by
  rw [eq_top_iff]; intro v _ i; simp

/-- Membership in `F^1` is equivalent to vanishing of all constant coefficients. -/
theorem mem_vanishingSubmodule_one_iff_constantCoeff {v : FormalVectorField σ R} :
    v ∈ vanishingSubmodule σ R 1 ↔ ∀ i : σ, MvPowerSeries.constantCoeff (v.val i) = 0 := by
  simp_rw [mem_vanishingSubmodule_iff, Nat.cast_one,
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]

/-- Every diagonal linear vector field belongs to `F^1`. -/
theorem diagLinear_mem_vanishingSubmodule_one (lam : σ → R) :
    diagLinear lam ∈ vanishingSubmodule σ R 1 := by
  rw [mem_vanishingSubmodule_one_iff_constantCoeff]; intro i; simp

/-- Every homogeneous vector field of degree `j` belongs to `F^j`. -/
theorem homogSubmodule_le_vanishingSubmodule (j : ℕ) :
    homogSubmodule σ R j ≤ vanishingSubmodule σ R j := fun _ hv i ↦
  MvPowerSeries.nat_le_order fun _ hd ↦ MvPowerSeries.IsHomogeneous.coeff_eq_zero (hv i) hd.ne

/-- The vanishing-order filtration separates points: `⨅ p, F^p = ⊥`. -/
@[simp]
theorem iInf_vanishingSubmodule : ⨅ p : ℕ, vanishingSubmodule σ R p = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_iInf] at hv
  refine ext_coeff fun i d ↦ ?_
  exact (mem_vanishingSubmodule_iff_coeff.mp (hv (d.degree + 1))) i d (Nat.lt_succ_self _)

/-- A monomial vector field `monomial i d r` belongs to `F^p` whenever `p ≤ d.degree`. -/
theorem monomial_mem_vanishingSubmodule [DecidableEq σ] {i : σ} {d : σ →₀ ℕ} {p : ℕ}
    (hp : p ≤ d.degree) (r : R) : monomial i d r ∈ vanishingSubmodule σ R p := by
  intro k
  by_cases hki : k = i
  · subst hki; rw [val_monomial_self]
    by_cases hr : r = 0
    · simp [hr]
    · rw [MvPowerSeries.order_monomial_of_ne_zero hr]; exact Nat.cast_le.mpr hp
  · simp [hki]

/-- A formal vector field in `F^p` has zero homogeneous components in all degrees `k < p`. -/
theorem homogComp_eq_zero_of_mem_vanishingSubmodule {p k : ℕ} (hkp : k < p)
    {v : FormalVectorField σ R} (hv : v ∈ vanishingSubmodule σ R p) : homogComp k v = 0 := by
  refine ext_coeff fun i d ↦ ?_
  rw [coeff_homogComp, coeff_zero]
  split_ifs with hd
  · exact (mem_vanishingSubmodule_iff_coeff.mp hv) i d (hd ▸ hkp)
  · rfl

section BracketFiltration

variable [Fintype σ]

/-- **Order shift under formal derivations**: if `v ∈ F^p`, then for every power series `f`,
`p + f.order - 1 ≤ (toDerivation v f).order`. -/
theorem le_order_toDerivation_apply {p : ℕ} {v : FormalVectorField σ R}
    (hv : v ∈ vanishingSubmodule σ R p) (f : MvPowerSeries σ R) :
    (p : ℕ∞) + f.order - 1 ≤ (toDerivation v f).order := by
  rw [toDerivation_apply]
  refine le_order_sum Finset.univ _ fun j _ ↦ ?_
  cases hord : f.order using ENat.recTopCoe with
  | top => have hf : f = 0 := MvPowerSeries.order_eq_top_iff.mp hord; simp [hf]
  | coe n =>
    cases n with
    | zero =>
      have hsub : (p : ℕ∞) + (0 : ℕ∞) - 1 ≤ (p : ℕ∞) := by
        rw [add_zero, ← ENat.natCast_one, ← ENat.natCast_sub]
        exact Nat.cast_le.mpr (Nat.sub_le p 1)
      refine hsub.trans ((hv j).trans ?_)
      exact le_add_self.trans MvPowerSeries.le_order_mul
    | succ m =>
      have hpderiv : (m : ℕ∞) ≤ (MvPowerSeries.pderiv j f).order :=
        MvPowerSeries.le_order_pderiv (by simpa [Nat.cast_add] using hord.ge) j
      have hsum : (p : ℕ∞) + ((m + 1 : ℕ) : ℕ∞) - 1 = (m : ℕ∞) + (p : ℕ∞) := by
        rw [← ENat.natCast_add, ← ENat.natCast_one, ← ENat.natCast_sub, ← ENat.natCast_add]
        exact congrArg Nat.cast (by omega)
      rw [hsum]
      exact (add_le_add hpderiv (hv j)).trans MvPowerSeries.le_order_mul

/-- When `1 ≤ p` and `v ∈ F^p`, `toDerivation v` lifts order by at least `p - 1`:
`(p - 1) + f.order ≤ (toDerivation v f).order`. -/
theorem le_order_toDerivation_apply_of_pos {p : ℕ} (hp : 1 ≤ p) {v : FormalVectorField σ R}
    (hv : v ∈ vanishingSubmodule σ R p) (f : MvPowerSeries σ R) :
    ((p - 1 : ℕ) : ℕ∞) + f.order ≤ (toDerivation v f).order := by
  refine le_trans ?_ (le_order_toDerivation_apply hv f)
  cases hord : f.order using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [← ENat.natCast_add (p - 1) n, ← ENat.natCast_add p n, ← ENat.natCast_one,
      ← ENat.natCast_sub]
    exact Nat.cast_le.mpr (by omega)

/-- Every formal vector field in `F^1` preserves vanishing orders:
`f.order ≤ (toDerivation v f).order`. -/
theorem le_order_toDerivation_apply_one {v : FormalVectorField σ R}
    (hv : v ∈ vanishingSubmodule σ R 1) (f : MvPowerSeries σ R) :
    f.order ≤ (toDerivation v f).order := by
  simpa using le_order_toDerivation_apply_of_pos le_rfl hv f

/-- Every formal vector field in `F^2` strictly increases finite vanishing orders by at least `1`:
`f.order + 1 ≤ (toDerivation v f).order`. -/
theorem le_order_toDerivation_apply_two {v : FormalVectorField σ R}
    (hv : v ∈ vanishingSubmodule σ R 2) (f : MvPowerSeries σ R) :
    f.order + 1 ≤ (toDerivation v f).order := by
  simpa [add_comm] using le_order_toDerivation_apply_of_pos (by omega : 1 ≤ 2) hv f

/-- Natural-number version of `le_order_toDerivation_apply`. -/
theorem nat_le_order_toDerivation_apply {p n : ℕ} {v : FormalVectorField σ R}
    (hv : v ∈ vanishingSubmodule σ R p) {f : MvPowerSeries σ R} (hf : (n : ℕ∞) ≤ f.order) :
    ((p + n - 1 : ℕ) : ℕ∞) ≤ (toDerivation v f).order := by
  refine le_trans ?_ (le_order_toDerivation_apply hv f)
  rw [ENat.natCast_sub, ENat.natCast_add, ENat.natCast_one]
  exact tsub_le_tsub_right (add_le_add_right hf _) 1

/-- **Filtration compatibility of the Lie bracket**: `u ∈ F^p` and `v ∈ F^q` imply
`⁅u, v⁆ ∈ F^{p + q - 1}`. -/
theorem lie_mem_vanishingSubmodule_of_mem {p q : ℕ} {u v : FormalVectorField σ R}
    (hu : u ∈ vanishingSubmodule σ R p) (hv : v ∈ vanishingSubmodule σ R q) :
    ⁅u, v⁆ ∈ vanishingSubmodule σ R (p + q - 1) := by
  intro i
  rw [val_lie_eq_toDerivation]
  refine MvPowerSeries.le_order_sub (nat_le_order_toDerivation_apply hu (hv i)) ?_
  rw [add_comm p q]
  exact nat_le_order_toDerivation_apply hv (hu i)

variable (σ R) in
/-- For every `p ≥ 1`, `vanishingSubmodule σ R p` is a Lie subalgebra of
`FormalVectorField σ R`. -/
def vanishingLieSubalgebra {p : ℕ} (hp : 1 ≤ p) :
    LieSubalgebra R (FormalVectorField σ R) where
  __ := vanishingSubmodule σ R p
  lie_mem' := by
    intro u v hu hv
    exact vanishingSubmodule_antitone (by omega : p ≤ p + p - 1)
      (lie_mem_vanishingSubmodule_of_mem hu hv)

@[simp, grind =]
theorem mem_vanishingLieSubalgebra_iff {p : ℕ} (hp : 1 ≤ p) {v : FormalVectorField σ R} :
    v ∈ vanishingLieSubalgebra σ R hp ↔ v ∈ vanishingSubmodule σ R p := by exact Iff.rfl

/-- **Degree-zero Lie vanishing**: any two degree-`0` (constant) formal vector fields commute
and have zero Lie bracket. -/
theorem lie_eq_zero_of_mem_homogSubmodule_zero {u v : FormalVectorField σ R}
    (hu : u ∈ homogSubmodule σ R 0) (hv : v ∈ homogSubmodule σ R 0) : ⁅u, v⁆ = 0 := by
  refine ext_val fun i ↦ ?_
  rw [val_lie, val_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [pderiv_eq_zero_of_isHomogeneous_zero j (hv i),
    pderiv_eq_zero_of_isHomogeneous_zero j (hu i), mul_zero, mul_zero, sub_self]

/-- **Graded bracket compatibility**: if `u ∈ H_p` and `v ∈ H_q`, then `⁅u, v⁆ ∈ H_{p + q - 1}`
(which equals `0 ∈ H_0` when `p = q = 0`). -/
theorem homogComp_lie_homogComp {p q : ℕ} {u v : FormalVectorField σ R}
    (hu : u ∈ homogSubmodule σ R p) (hv : v ∈ homogSubmodule σ R q) :
    ⁅u, v⁆ ∈ homogSubmodule σ R (p + q - 1) := by
  intro i
  have hterm : ∀ (a b : FormalVectorField σ R) {pa qb : ℕ},
      a ∈ homogSubmodule σ R pa → b ∈ homogSubmodule σ R qb →
      ∀ j : σ, MvPowerSeries.IsHomogeneous
        (a.val j * MvPowerSeries.pderiv j (b.val i)) (pa + qb - 1) := by
    intro a b pa qb ha hb j
    rcases Nat.eq_zero_or_pos qb with rfl | hqb
    · rw [pderiv_eq_zero_of_isHomogeneous_zero j (hb i), mul_zero]; exact isHomogeneous_zero
    · rw [show pa + qb - 1 = pa + (qb - 1) by omega]
      exact MvPowerSeries.IsHomogeneous.mul (ha j) (isHomogeneous_pderiv j (hb i))
  intro d hd
  rw [val_lie, map_sum] at hd
  obtain ⟨j, _, hjd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have h1 : MvPowerSeries.IsHomogeneous
      (u.val j * MvPowerSeries.pderiv j (v.val i)) (p + q - 1) := hterm u v hu hv j
  have h2 : MvPowerSeries.IsHomogeneous
      (v.val j * MvPowerSeries.pderiv j (u.val i)) (p + q - 1) := by
    rw [add_comm p q]
    exact hterm v u hv hu j
  exact isHomogeneous_sub h1 h2 hjd

/-- For arbitrary formal vector fields `u` and `v`, `⁅homogComp p u, homogComp q v⁆` is
homogeneous of degree `p + q - 1`. -/
theorem homogComp_lie_homogComp_mem (p q : ℕ) (u v : FormalVectorField σ R) :
    ⁅homogComp p u, homogComp q v⁆ ∈ homogSubmodule σ R (p + q - 1) :=
  homogComp_lie_homogComp (homogComp_mem_homogSubmodule p u) (homogComp_mem_homogSubmodule q v)

/-- **Homogeneous expansion of the Lie bracket**: for every `m : ℕ`,
`homogComp m ⁅u, v⁆ = ∑ p ∈ Finset.range (m + 2), ⁅homogComp p u, homogComp (m + 1 - p) v⁆`. -/
theorem homogComp_lie (m : ℕ) (u v : FormalVectorField σ R) :
    homogComp m ⁅u, v⁆ =
      ∑ p ∈ Finset.range (m + 2), ⁅homogComp p u, homogComp (m + 1 - p) v⁆ := by
  refine ext_coeff fun i d ↦ ?_
  rw [coeff_homogComp, coeff_sum]
  split_ifs with hd
  · simp_rw [coeff_def, val_lie, val_homogComp_apply, map_sum, map_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_sub_distrib]
    congr 1
    · exact coeff_mul_pderiv_eq_sum_homogComp m (u.val j) (v.val i) j hd
    · rw [coeff_mul_pderiv_eq_sum_homogComp m (v.val j) (u.val i) j hd,
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_range] at hp
      rw [show m + 2 - 1 - p = m + 1 - p by omega, show m + 1 - (m + 1 - p) = p by omega]
  · refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
    rw [Finset.mem_range] at hp
    have hmem := homogComp_lie_homogComp_mem p (m + 1 - p) u v
    rw [show p + (m + 1 - p) - 1 = m by omega] at hmem
    exact (mem_homogSubmodule_iff_coeff.mp hmem) i d hd

/-- When `u, v ∈ F^1` vanish at the origin, the degree-`m` part of `⁅u, v⁆` restricts to
`1 ≤ p ≤ m`. -/
theorem homogComp_lie_of_mem_vanishingSubmodule_one {m : ℕ} {u v : FormalVectorField σ R}
    (hu : u ∈ vanishingSubmodule σ R 1) (hv : v ∈ vanishingSubmodule σ R 1) :
    homogComp m ⁅u, v⁆ =
      ∑ p ∈ Finset.Icc 1 m, ⁅homogComp p u, homogComp (m + 1 - p) v⁆ := by
  rw [homogComp_lie]
  have h0 : homogComp 0 u = 0 := homogComp_eq_zero_of_mem_vanishingSubmodule Nat.one_pos hu
  have hv0 : homogComp 0 v = 0 := homogComp_eq_zero_of_mem_vanishingSubmodule Nat.one_pos hv
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (m + 1)),
    h0, zero_lie, zero_add]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hv0]
  · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self, hv0, lie_zero, add_zero,
      ← Order.succ_eq_add_one m, Finset.Ico_succ_right_eq_Icc]

/-- Diagonal linear vector fields preserve each homogeneous degree:
`homogComp m ⁅diagLinear lam, v⁆ = ⁅diagLinear lam, homogComp m v⁆`. -/
theorem lie_diagLinear_homogComp (lam : σ → R) (m : ℕ) (v : FormalVectorField σ R) :
    ⁅diagLinear lam, homogComp m v⁆ = homogComp m ⁅diagLinear lam, v⁆ := by
  rw [homogComp_lie, Finset.sum_eq_single 1]
  · rw [homogComp_diagLinear_one, show m + 1 - 1 = m by omega]
  · intro p _ hp; rw [homogComp_diagLinear_of_ne hp, zero_lie]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega : 1 < m + 2)) h1

end BracketFiltration

end FiltrationAndGrading

section Witnesses

private theorem lie_monomial_finTwo_witness {R : Type*} [CommRing R] :
    ⁅monomial (0 : Fin 2) (Finsupp.single 0 2) (1 : R),
        monomial (1 : Fin 2) (Finsupp.single 0 2) (1 : R)⁆ =
      monomial (1 : Fin 2) (Finsupp.single 0 3) (2 : R) := by
  rw [lie_monomial_monomial]
  have h1 : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 0 2 - Finsupp.single 0 1 =
      Finsupp.single 0 3 := by
    ext k; fin_cases k <;> simp
  have h2 : ((Finsupp.single (0 : Fin 2) 2 1 : ℕ) : R) = 0 := by simp
  have h3 : (1 : R) * 1 * ((Finsupp.single (0 : Fin 2) 2 0 : ℕ) : R) = 2 := by simp
  rw [h1, h2, h3, mul_zero, monomial_zero, sub_zero]

/-- Sharpness of the `F^{p + q - 1}` bracket filtration on `Fin 2`: when `(2 : R) ≠ 0`, the
bracket `⁅X_0^2 ∂_0, X_0^2 ∂_1⁆` of two `F^2` fields lies in `F^3` and not in `F^4`. -/
theorem not_lie_monomial_finTwo_mem_vanishingSubmodule_four {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) :
    ⁅monomial (0 : Fin 2) (Finsupp.single 0 2) (1 : R),
        monomial (1 : Fin 2) (Finsupp.single 0 2) (1 : R)⁆ ∉ vanishingSubmodule (Fin 2) R 4 := by
  rw [lie_monomial_finTwo_witness]
  intro hmem
  have hcoeff := (mem_vanishingSubmodule_iff_coeff.mp hmem) 1 (Finsupp.single 0 3) (by simp)
  rw [coeff_monomial_same] at hcoeff
  exact h2 hcoeff

example {R : Type*} [CommRing R] (a b : R) :
    ⁅diagLinear ![a, b], monomial (1 : Fin 2) (Finsupp.single 0 2) (1 : R)⁆ =
      (2 * a - b) • monomial (1 : Fin 2) (Finsupp.single 0 2) (1 : R) := by
  rw [lie_diagLinear_monomial]
  simp [Fin.sum_univ_two]

example :
    ⁅monomial (0 : Fin 2) (Finsupp.single 0 2) (1 : ℤ),
        monomial (1 : Fin 2) (Finsupp.single 0 2) (1 : ℤ)⁆ ∈
      vanishingLieSubalgebra (Fin 2) ℤ (by omega : 1 ≤ 3) ∧
    ⁅monomial (0 : Fin 2) (Finsupp.single 0 2) (1 : ℤ),
        monomial (1 : Fin 2) (Finsupp.single 0 2) (1 : ℤ)⁆ ∉
      vanishingSubmodule (Fin 2) ℤ 4 := by
  refine ⟨?_, not_lie_monomial_finTwo_mem_vanishingSubmodule_four (by decide)⟩
  rw [mem_vanishingLieSubalgebra_iff, lie_monomial_finTwo_witness]
  exact monomial_mem_vanishingSubmodule (by simp) (2 : ℤ)

end Witnesses

end FormalVectorField

end PaperLib.Dynamics
