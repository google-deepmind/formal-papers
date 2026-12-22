module

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism
public import TauCeti.InformationTheory.Coding.Equivalence

import TauCeti.FieldTheory.FunctionField.Automorphism.Rigidity
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.InformationTheory.Coding.Duality

/-!
# Coordinate Permutation Automorphisms and Automorphisms of Goppa Evaluation Codes

This module develops coordinate-permutation automorphism groups of linear codes in `Equiv.Perm ι`,
the action of divisor-stabilizing function-field automorphisms on functional Goppa evaluation
codes, injectivity of the induced code-automorphism homomorphism in the high-length regime
(Stichtenoth, *Algebraic Function Fields and Codes*, Proposition 8.2.3), and Stichtenoth's
rigidity theorem for rational algebraic-geometry codes on `RatFunc k` (Stichtenoth, *J. Algebra*
130 (1990), 113–121, Lemma 3.5) under standard Lean axioms.

## Main declarations

- `LinearCode.permutationGroupEquivPerm`, `LinearCode.codePermSubgroup`,
  `LinearCode.permutationAutEquivPerm`: canonical group isomorphisms identifying
  `TauCeti.permutationGroup R ι` with `Equiv.Perm ι` and `TauCeti.permutationAut C` with the
  coordinate-permutation stabilizer `LinearCode.codePermSubgroup C ≤ Equiv.Perm ι`.
- `LinearCode.permutationAut_bot`, `LinearCode.permutationAut_top`,
  `LinearCode.permutationAut_span_const`, `LinearCode.permutationAutBotEquivPerm`,
  `LinearCode.permutationAutTopEquivPerm`, `LinearCode.permutationAutSpanConstEquivPerm`,
  `LinearCode.codePermSubgroup_euclideanDual`: full symmetric-group automorphisms of trivial and
  all-ones repetition codes, and invariance of `codePermSubgroup` under Euclidean duality.
- `TauCeti.Place.evalAtRational_congr`, `TauCeti.Place.evalAtRational_smul`: equivariance of
  rational-place evaluation under `k`-algebra automorphisms of `F`.
- `TauCeti.Divisor.autStabilizer`, `TauCeti.Divisor.goppaCodeAutHom`,
  `TauCeti.Divisor.goppaCodeAutHom_apply_eval`, `TauCeti.Divisor.goppaCodeAutHom_apply_place`,
  `TauCeti.Divisor.goppaCodeAutHom_injective`: the joint divisor stabilizer `Aut_{D, G}(F / k)`,
  its canonical homomorphism into `TauCeti.permutationAut (goppaEvalCode hP hG)`, and its
  injectivity when `2 * genus k F + 2 < Fintype.card ι`.
- `TauCeti.Divisor.goppaEvalCode_comp_symm`,
  `TauCeti.Divisor.exists_algEquiv_smul_eq_of_ratFunc_goppaEvalCode_eq`,
  `TauCeti.Divisor.exists_affine_of_ratFunc_goppaEvalCode_eq`,
  `TauCeti.Divisor.exists_affine_of_ratFuncReedSolomonCode_eq`: coordinate-permutation transport of
  Goppa evaluation codes and Stichtenoth's rational Goppa code rigidity theorem together with its
  affine Reed–Solomon specialization.

-
:
  - `LinearCode.permutationGroupEquivPerm`,
    `LinearCode.coe_permutationGroupEquivPerm_symm`,
    `LinearCode.permutationGroupEquivPerm_apply_fun`, `LinearCode.codePermSubgroup`,
    `LinearCode.codePermSubgroup_def`, `LinearCode.mem_codePermSubgroup_iff`,
    `LinearCode.mem_codePermSubgroup_iff_forall`, `LinearCode.mem_codePermSubgroup_of_forall_mem`,
    `LinearCode.permutationAutEquivPerm`, `LinearCode.coe_permutationAutEquivPerm_apply`,
    `LinearCode.coe_permutationAutEquivPerm_symm`, `LinearCode.permutationAutEquivPerm_apply_fun`.
  - `LinearCode.permutationAut_bot`,
    `LinearCode.permutationAut_top`, `LinearCode.permutationAut_span_const`,
    `LinearCode.permutationAutBotEquivPerm`, `LinearCode.permutationAutTopEquivPerm`,
    `LinearCode.permutationAutSpanConstEquivPerm`, `LinearCode.codePermSubgroup_euclideanDual`.
  - `TauCeti.Place.evalAtRational_congr`,
    `TauCeti.Place.evalAtRational_smul`, `TauCeti.Divisor.autStabilizer`,
    `TauCeti.Divisor.autStabilizer_def`, `TauCeti.Divisor.mem_autStabilizer_iff`,
    `TauCeti.Divisor.goppaCodeAutHom`, `TauCeti.Divisor.goppaCodeAutHom_apply_eval`,
    `TauCeti.Divisor.goppaCodeAutHom_apply_place`.
  - `TauCeti.Divisor.goppaCodeAutHom_injective`
    (H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009,
    Proposition 8.2.3).
  - `TauCeti.Divisor.goppaEvalCode_comp_symm`,
    `TauCeti.Divisor.exists_algEquiv_smul_eq_of_ratFunc_goppaEvalCode_eq`,
    `TauCeti.Divisor.exists_affine_of_ratFunc_goppaEvalCode_eq`,
    `TauCeti.Divisor.exists_affine_of_ratFuncReedSolomonCode_eq`
    (H. Stichtenoth, *On automorphisms of geometric Goppa codes*, J. Algebra 130 (1990), 113–121,
    Lemma 3.5).

## References

* Xubin Hu, Liming Ma, *The automorphism groups of a maximal function field with the second
  largest genus and its algebraic geometry codes*, arXiv:2511.21292 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped IntermediateField Polynomial WithZero

/-! ### Coordinate-permutation subgroups and trivial linear codes -/

namespace LinearCode

section PermutationEquiv

variable (R ι : Type*) [Semiring R]

private def permToPermutationGroup : Equiv.Perm ι →* TauCeti.permutationGroup R ι where
  toFun e := ⟨LinearEquiv.funCongrLeft R R e.symm, TauCeti.funCongrLeft_mem_permutationGroup e⟩
  map_one' := Subtype.ext <| by ext; rfl
  map_mul' _ _ := Subtype.ext <| by ext; rfl

private lemma permToPermutationGroup_bijective [Nontrivial R] :
    Function.Bijective (permToPermutationGroup R ι) := by
  classical
  refine ⟨fun e₁ e₂ h ↦ ?_, fun f ↦ ?_⟩
  · have h' := congrArg (fun g : TauCeti.permutationGroup R ι ↦ (g : (ι → R) ≃ₗ[R] (ι → R))) h
    ext i
    have heval := congrFun (DFunLike.congr_fun h' (Pi.single i (1 : R))) (e₁ i)
    simp only [permToPermutationGroup, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.symm_apply_apply,
      Pi.single_eq_same] at heval
    by_contra hne
    have h0 : (Pi.single i (1 : R) : ι → R) (e₂.symm (e₁ i)) = 0 := by
      apply Pi.single_eq_of_ne
      intro heq
      exact hne (by rw [← Equiv.apply_symm_apply e₂ (e₁ i), heq])
    exact one_ne_zero (h0 ▸ heval)
  · obtain ⟨e, he⟩ := TauCeti.mem_permutationGroup.mp f.property
    exact ⟨e, Subtype.ext he⟩

/-- Canonical group isomorphism between `TauCeti.permutationGroup R ι` and `Equiv.Perm ι` over
any nontrivial semiring `R`. -/
noncomputable def permutationGroupEquivPerm [Nontrivial R] :
    TauCeti.permutationGroup R ι ≃* Equiv.Perm ι :=
  (MulEquiv.ofBijective (permToPermutationGroup R ι)
    (permToPermutationGroup_bijective R ι)).symm

variable {R ι}

/-- Inverse of `permutationGroupEquivPerm` acts via `LinearEquiv.funCongrLeft R R e.symm`. -/
@[simp]
theorem coe_permutationGroupEquivPerm_symm [Nontrivial R] (e : Equiv.Perm ι) :
    ((permutationGroupEquivPerm R ι).symm e : (ι → R) ≃ₗ[R] (ι → R)) =
      LinearEquiv.funCongrLeft R R e.symm := by
  have h : (permutationGroupEquivPerm R ι).symm e = permToPermutationGroup R ι e := by
    rw [permutationGroupEquivPerm, MulEquiv.symm_symm]; rfl
  rw [h]; rfl

/-- Coordinatewise action of `f : TauCeti.permutationGroup R ι` via
`permutationGroupEquivPerm R ι f`. -/
theorem permutationGroupEquivPerm_apply_fun [Nontrivial R] (f : TauCeti.permutationGroup R ι)
    (x : ι → R) (j : ι) :
    (f : (ι → R) ≃ₗ[R] (ι → R)) x j = x ((permutationGroupEquivPerm R ι f).symm j) := by
  obtain ⟨e, he⟩ := TauCeti.mem_permutationGroup.mp f.property
  have hsymm : f = (permutationGroupEquivPerm R ι).symm e :=
    Subtype.ext (by rw [coe_permutationGroupEquivPerm_symm, he])
  rw [hsymm, MulEquiv.apply_symm_apply, coe_permutationGroupEquivPerm_symm]; rfl

/-- Subgroup of `Equiv.Perm ι` consisting of coordinate permutations preserving `C`. -/
def codePermSubgroup (C : Submodule R (ι → R)) : Subgroup (Equiv.Perm ι) :=
  (TauCeti.permutationAut C).comap ((Subgroup.subtype _).comp (permToPermutationGroup R ι))

/-- Definitional characterization of `LinearCode.codePermSubgroup`. -/
theorem codePermSubgroup_def (C : Submodule R (ι → R)) :
    (codePermSubgroup C : Set (Equiv.Perm ι)) =
      {e : Equiv.Perm ι |
        C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (ι → R)) = C} := by
  ext e; simp [codePermSubgroup, permToPermutationGroup, TauCeti.mem_permutationAut]

/-- A permutation `e` preserves `C` iff `LinearEquiv.funCongrLeft R R e.symm` maps `C` onto `C`. -/
@[simp, grind =]
theorem mem_codePermSubgroup_iff (C : Submodule R (ι → R)) (e : Equiv.Perm ι) :
    e ∈ codePermSubgroup C ↔
      C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (ι → R)) = C := by
  simp [codePermSubgroup, permToPermutationGroup]

/-- Pointwise characterization of `codePermSubgroup`: `e` preserves `C` iff
`x ∘ e.symm ∈ C ↔ x ∈ C` for every word `x : ι → R`. -/
theorem mem_codePermSubgroup_iff_forall (C : Submodule R (ι → R)) (e : Equiv.Perm ι) :
    e ∈ codePermSubgroup C ↔ ∀ x : ι → R, (x ∘ e.symm) ∈ C ↔ x ∈ C := by
  rw [mem_codePermSubgroup_iff]
  refine ⟨fun h x ↦ ⟨fun hx ↦ ?_, fun hx ↦ h ▸ ⟨x, hx, rfl⟩⟩, fun h ↦ ?_⟩
  · have h' : (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (ι → R))).comap
        (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (ι → R)) = C :=
      Submodule.comap_map_eq_of_injective (LinearEquiv.injective _) C
    rw [← h', h, Submodule.mem_comap]; exact hx
  · ext y; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      LinearEquiv.funCongrLeft_apply]
    refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ (h x).mpr hx, fun hy ↦ ⟨y ∘ e, ?_, by ext i; simp⟩⟩
    exact (h (y ∘ e)).mp (by simpa [Function.comp_def] using hy)

/-- Over a finite index type `ι`, forward invariance `∀ x ∈ C, (x ∘ e) ∈ C` suffices for
membership in `codePermSubgroup C`. -/
theorem mem_codePermSubgroup_of_forall_mem [Finite ι] (C : Submodule R (ι → R))
    (e : Equiv.Perm ι) (h : ∀ x ∈ C, (x ∘ e) ∈ C) : e ∈ codePermSubgroup C := by
  rw [mem_codePermSubgroup_iff_forall]
  obtain ⟨n, hn_pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite e)
  have hpow : ∀ k : ℕ, ∀ x ∈ C, (x ∘ (e ^ k : Equiv.Perm ι)) ∈ C := fun k ↦ by
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; rw [pow_succ', Equiv.Perm.coe_mul]; exact ih (x ∘ e) (h x hx)
  have heq : e.symm = e ^ (n - 1) := (Equiv.Perm.inv_def e).symm.trans <|
    inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hn_pos, hn])
  intro x
  refine ⟨fun hx ↦ ?_, fun hx ↦ heq ▸ hpow (n - 1) x hx⟩
  rw [show x = (x ∘ e.symm) ∘ e by ext i; simp]
  exact h (x ∘ e.symm) hx

/-- Isomorphism between `TauCeti.permutationAut C` and `LinearCode.codePermSubgroup C` over any
nontrivial semiring `R`. -/
noncomputable def permutationAutEquivPerm [Nontrivial R] (C : Submodule R (ι → R)) :
    TauCeti.permutationAut C ≃* codePermSubgroup C where
  toFun f := ⟨permutationGroupEquivPerm R ι ⟨f.val,
      (TauCeti.mem_permutationAut.mp f.property).1⟩, by
    rw [mem_codePermSubgroup_iff]
    have hcoe : (LinearEquiv.funCongrLeft R R
        (permutationGroupEquivPerm R ι ⟨f.val, (TauCeti.mem_permutationAut.mp f.property).1⟩).symm :
        (ι → R) →ₗ[R] (ι → R)) = (f.val : (ι → R) →ₗ[R] (ι → R)) := by
      ext x i
      exact
        (permutationGroupEquivPerm_apply_fun ⟨f.val,
            (TauCeti.mem_permutationAut.mp f.property).1⟩ x i).symm
    rw [hcoe]; exact (TauCeti.mem_permutationAut.mp f.property).2⟩
  invFun e := ⟨((permutationGroupEquivPerm R ι).symm e.val).val,
    TauCeti.mem_permutationAut.mpr ⟨((permutationGroupEquivPerm R ι).symm e.val).property, by
      rw [coe_permutationGroupEquivPerm_symm]; exact
          (mem_codePermSubgroup_iff C e.val).mp e.property⟩⟩
  left_inv f := Subtype.ext <|
    congrArg (fun g : TauCeti.permutationGroup R ι ↦ (g : (ι → R) ≃ₗ[R] (ι → R)))
      ((permutationGroupEquivPerm R ι).symm_apply_apply
        ⟨f.val, (TauCeti.mem_permutationAut.mp f.property).1⟩)
  right_inv e := Subtype.ext <| (permutationGroupEquivPerm R ι).apply_symm_apply e.val
  map_mul' f g := Subtype.ext <| (permutationGroupEquivPerm R ι).map_mul
    ⟨f.val, (TauCeti.mem_permutationAut.mp f.property).1⟩ ⟨g.val,
        (TauCeti.mem_permutationAut.mp g.property).1⟩

/-- Underlying permutation of `permutationAutEquivPerm C f` in `Equiv.Perm ι`. -/
@[simp]
theorem coe_permutationAutEquivPerm_apply [Nontrivial R] (C : Submodule R (ι → R))
    (f : TauCeti.permutationAut C) :
    ((permutationAutEquivPerm C f : codePermSubgroup C) : Equiv.Perm ι) =
      permutationGroupEquivPerm R ι ⟨f.val, (TauCeti.mem_permutationAut.mp f.property).1⟩ := by rfl

/-- Inverse of `permutationAutEquivPerm` acts via `LinearEquiv.funCongrLeft R R (e : Perm ι).symm`.
-/
@[simp]
theorem coe_permutationAutEquivPerm_symm [Nontrivial R] (C : Submodule R (ι → R))
    (e : codePermSubgroup C) :
    (((permutationAutEquivPerm C).symm e : TauCeti.permutationAut C) : (ι → R) ≃ₗ[R] (ι → R)) =
      LinearEquiv.funCongrLeft R R (e : Equiv.Perm ι).symm := by
  have h : (permutationAutEquivPerm C).symm e =
      ⟨((permutationGroupEquivPerm R ι).symm e.val).val,
        TauCeti.mem_permutationAut.mpr ⟨((permutationGroupEquivPerm R ι).symm e.val).property, by
          rw [coe_permutationGroupEquivPerm_symm]
          exact (mem_codePermSubgroup_iff C e.val).mp e.property⟩⟩ := rfl
  rw [h, coe_permutationGroupEquivPerm_symm]

/-- Coordinatewise action of `f : TauCeti.permutationAut C` via `permutationAutEquivPerm C f`. -/
theorem permutationAutEquivPerm_apply_fun [Nontrivial R] (C : Submodule R (ι → R))
    (f : TauCeti.permutationAut C) (x : ι → R) (j : ι) :
    (f : (ι → R) ≃ₗ[R] (ι → R)) x j = x ((permutationAutEquivPerm C f : Equiv.Perm ι).symm j) :=
  permutationGroupEquivPerm_apply_fun ⟨f.val, (TauCeti.mem_permutationAut.mp f.property).1⟩ x j

end PermutationEquiv

section TrivialCodes

/-- The zero code has full coordinate-permutation automorphism group. -/
theorem permutationAut_bot (R ι : Type*) [Semiring R] :
    TauCeti.permutationAut (⊥ : Submodule R (ι → R)) = TauCeti.permutationGroup R ι := by
  ext f; simp [TauCeti.mem_permutationAut]

/-- The full ambient space has full coordinate-permutation automorphism group. -/
theorem permutationAut_top (R ι : Type*) [Semiring R] :
    TauCeti.permutationAut (⊤ : Submodule R (ι → R)) = TauCeti.permutationGroup R ι := by
  ext f; simp [TauCeti.mem_permutationAut, Submodule.map_top, LinearEquiv.range]

/-- The repetition code spanned by the all-ones vector has full permutation automorphism group. -/
theorem permutationAut_span_const (R ι : Type*) [Semiring R] :
    TauCeti.permutationAut (Submodule.span R {fun _ : ι ↦ (1 : R)}) =
      TauCeti.permutationGroup R ι := by
  ext f; rw [TauCeti.mem_permutationAut]
  refine ⟨And.left, fun hf ↦ ⟨hf, ?_⟩⟩
  obtain ⟨e, rfl⟩ := TauCeti.mem_permutationGroup.mp hf
  rw [Submodule.map_span, Set.image_singleton,
    show (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (ι → R)) (fun _ ↦ 1) = fun _ ↦ 1
      from by ext i; simp]

/-- `TauCeti.permutationAut ⊥ ≃* Equiv.Perm ι` over any nontrivial semiring `R`. -/
noncomputable def permutationAutBotEquivPerm (R ι : Type*) [Semiring R] [Nontrivial R] :
    TauCeti.permutationAut (⊥ : Submodule R (ι → R)) ≃* Equiv.Perm ι :=
  (MulEquiv.subgroupCongr (permutationAut_bot R ι)).trans (permutationGroupEquivPerm R ι)

/-- `TauCeti.permutationAut ⊤ ≃* Equiv.Perm ι` over any nontrivial semiring `R`. -/
noncomputable def permutationAutTopEquivPerm (R ι : Type*) [Semiring R] [Nontrivial R] :
    TauCeti.permutationAut (⊤ : Submodule R (ι → R)) ≃* Equiv.Perm ι :=
  (MulEquiv.subgroupCongr (permutationAut_top R ι)).trans (permutationGroupEquivPerm R ι)

/-- `TauCeti.permutationAut (span {1}) ≃* Equiv.Perm ι` over any nontrivial semiring `R`. -/
noncomputable def permutationAutSpanConstEquivPerm (R ι : Type*) [Semiring R] [Nontrivial R] :
    TauCeti.permutationAut (Submodule.span R {fun _ : ι ↦ (1 : R)}) ≃* Equiv.Perm ι :=
  (MulEquiv.subgroupCongr (permutationAut_span_const R ι)).trans (permutationGroupEquivPerm R ι)

/-- Over a finite coordinate set and field, the coordinate-permutation subgroup of the Euclidean
dual `C.euclideanDual` coincides with `codePermSubgroup C`. -/
@[simp]
theorem codePermSubgroup_euclideanDual {K ι : Type*} [Field K] [Fintype ι]
    (C : Submodule K (ι → K)) :
    codePermSubgroup C.euclideanDual = codePermSubgroup C := by
  rw [codePermSubgroup, codePermSubgroup, TauCeti.permutationAut_euclideanDual]

end TrivialCodes

end LinearCode

/-! ### Equivariance of rational-place evaluation and Goppa code automorphisms -/

namespace TauCeti.Place

/-- `evalAtRational` respects equality of rational places. -/
theorem evalAtRational_congr {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P Q : Place k F} (hPQ : P = Q) (hP : P.degree = 1) (hQ : Q.degree = 1)
    {z : F} (hzP : z ∈ P.integers) (hzQ : z ∈ Q.integers) :
    P.evalAtRational hP ⟨z, hzP⟩ = Q.evalAtRational hQ ⟨z, hzQ⟩ := by subst hPQ; rfl

/-- Evaluating `σ z` at `σ • P` agrees with evaluating `z` at `P`. -/
@[simp]
theorem evalAtRational_smul {k F : Type*} [Field k] [Field F] [Algebra k F]
    (σ : F ≃ₐ[k] F) {P : Place k F} (hP : P.degree = 1) (hσP : (σ • P).degree = 1)
    {z : F} (hz : z ∈ P.integers) (hσz : σ z ∈ (σ • P).integers) :
    (σ • P).evalAtRational hσP ⟨σ z, hσz⟩ = P.evalAtRational hP ⟨z, hz⟩ := by
  refine ((σ • P).evalAtRational_eq_iff_valuation_sub_lt_one hσP ⟨σ z, hσz⟩ _).mpr ?_
  rw [show σ z - algebraMap k F (P.evalAtRational hP ⟨z, hz⟩) =
      σ (z - algebraMap k F (P.evalAtRational hP ⟨z, hz⟩)) by simp [AlgEquiv.commutes],
    valuation_smul_apply]
  exact P.valuation_sub_evalAtRational_lt_one hP ⟨z, hz⟩

end TauCeti.Place

namespace TauCeti.Divisor

open TauCeti.AlgebraicGeometry

section GoppaAut

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Stabilizer subgroup `Aut_{D, G}(F / k)` of `k`-automorphisms fixing both divisors `D` and `G`.
-/
def autStabilizer (D G : Divisor k F) : Subgroup (F ≃ₐ[k] F) where
  carrier := {σ : F ≃ₐ[k] F | σ • D = D ∧ σ • G = G}
  one_mem' := ⟨one_smul _ D, one_smul _ G⟩
  mul_mem' {σ τ} hσ hτ := ⟨by rw [mul_smul, hτ.1, hσ.1], by rw [mul_smul, hτ.2, hσ.2]⟩
  inv_mem' {σ} hσ := ⟨by rw [inv_smul_eq_iff, hσ.1], by rw [inv_smul_eq_iff, hσ.2]⟩

/-- Definitional characterization of `TauCeti.Divisor.autStabilizer`. -/
theorem autStabilizer_def (D G : Divisor k F) :
    (autStabilizer D G : Set (F ≃ₐ[k] F)) = {σ : F ≃ₐ[k] F | σ • D = D ∧ σ • G = G} := by
  ext σ; rfl

/-- Membership in `autStabilizer D G` means fixing both `D` and `G`. -/
@[simp, grind =]
theorem mem_autStabilizer_iff {D G : Divisor k F} {σ : F ≃ₐ[k] F} :
    σ ∈ autStabilizer D G ↔ σ • D = D ∧ σ • G = G := Iff.rfl

variable {ι : Type*} [Fintype ι]

private lemma exists_smul_eq_of_smul_goppaEvalDivisor {P : ι → Place k F}
    {σ : F ≃ₐ[k] F} (hσ : σ • goppaEvalDivisor P = goppaEvalDivisor P) (i : ι) :
    ∃ j : ι, P j = σ • P i := by
  rw [← mem_support_goppaEvalDivisor, WeilDivisor.mem_support_iff]
  have hcoeff : (goppaEvalDivisor P).coeff (σ • P i) = (goppaEvalDivisor P).coeff (P i) := by
    calc (goppaEvalDivisor P).coeff (σ • P i) = (σ • goppaEvalDivisor P).coeff (σ • P i) := by
          rw [hσ]
      _ = (goppaEvalDivisor P).coeff (σ⁻¹ • (σ • P i)) := WeilDivisor.coeff_smul _ _ _
      _ = (goppaEvalDivisor P).coeff (P i) := by rw [inv_smul_smul]
  have hpos : 1 ≤ (goppaEvalDivisor P).coeff (P i) := by
    rw [goppaEvalDivisor_def, WeilDivisor.coeff, sum_apply,
      ← WeilDivisor.coeff_ofPoint_self (P i)]
    exact Finset.single_le_sum (f := fun j : ι ↦ (WeilDivisor.ofPoint (P j)).coeff (P i))
      (fun j _ ↦ WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg (P j)) (P i))
      (Finset.mem_univ i)
  change (goppaEvalDivisor P).coeff (σ • P i) ≠ 0; omega

private noncomputable def permOfSmulGoppaEvalDivisor {P : ι → Place k F}
    (hPinj : Function.Injective P) {σ : F ≃ₐ[k] F}
    (hσ : σ • goppaEvalDivisor P = goppaEvalDivisor P) : Equiv.Perm ι where
  toFun i := Classical.choose (exists_smul_eq_of_smul_goppaEvalDivisor hσ i)
  invFun i := Classical.choose (exists_smul_eq_of_smul_goppaEvalDivisor
    (by rw [inv_smul_eq_iff, hσ] : σ⁻¹ • goppaEvalDivisor P = goppaEvalDivisor P) i)
  left_inv i := hPinj <| by
    have h1 := Classical.choose_spec (exists_smul_eq_of_smul_goppaEvalDivisor hσ i)
    have h2 := Classical.choose_spec (exists_smul_eq_of_smul_goppaEvalDivisor
      (by rw [inv_smul_eq_iff, hσ] : σ⁻¹ • goppaEvalDivisor P = goppaEvalDivisor P)
      (Classical.choose (exists_smul_eq_of_smul_goppaEvalDivisor hσ i)))
    rw [h2, h1, inv_smul_smul]
  right_inv i := hPinj <| by
    have h1 := Classical.choose_spec (exists_smul_eq_of_smul_goppaEvalDivisor
      (by rw [inv_smul_eq_iff, hσ] : σ⁻¹ • goppaEvalDivisor P = goppaEvalDivisor P) i)
    have h2 := Classical.choose_spec (exists_smul_eq_of_smul_goppaEvalDivisor hσ
      (Classical.choose (exists_smul_eq_of_smul_goppaEvalDivisor
        (by rw [inv_smul_eq_iff, hσ] : σ⁻¹ • goppaEvalDivisor P = goppaEvalDivisor P) i)))
    rw [h2, h1, smul_inv_smul]

private lemma apply_permOfSmulGoppaEvalDivisor {P : ι → Place k F}
    (hPinj : Function.Injective P) {σ : F ≃ₐ[k] F}
    (hσ : σ • goppaEvalDivisor P = goppaEvalDivisor P) (i : ι) :
    P (permOfSmulGoppaEvalDivisor hPinj hσ i) = σ • P i :=
  Classical.choose_spec (exists_smul_eq_of_smul_goppaEvalDivisor hσ i)

private lemma mem_riemannRochSpace_symm_of_smul_eq {G : Divisor k F} {σ : F ≃ₐ[k] F}
    (hG : σ • G = G) {f : F} (hf : f ∈ riemannRochSpace G) :
    σ.symm f ∈ riemannRochSpace G :=
  (mem_riemannRochSpace_smul_iff σ G (f := σ.symm f)).mp
    (by rw [σ.apply_symm_apply, hG]; exact hf)

private noncomputable def goppaCodeAutPermHom {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    autStabilizer (goppaEvalDivisor P) G →*
      LinearCode.codePermSubgroup (goppaEvalCode hP hG) where
  toFun σ := ⟨permOfSmulGoppaEvalDivisor hPinj (mem_autStabilizer_iff.mp σ.property).1, by
    refine LinearCode.mem_codePermSubgroup_of_forall_mem _ _ fun v hv ↦ ?_
    obtain ⟨f, rfl⟩ := (mem_goppaEvalCode_iff).mp hv
    have hσD := (mem_autStabilizer_iff.mp σ.property).1
    have hσG := (mem_autStabilizer_iff.mp σ.property).2
    refine (mem_goppaEvalCode_iff).mpr ⟨⟨σ.val.symm f.val,
      mem_riemannRochSpace_symm_of_smul_eq hσG f.property⟩, funext fun i ↦ ?_⟩
    rw [goppaEvalLinearMap_apply, Function.comp_apply, goppaEvalLinearMap_apply]
    have hPi := (apply_permOfSmulGoppaEvalDivisor hPinj hσD i).symm
    have hz : σ.val.symm f.val ∈ (P i).integers :=
      mem_integers_of_mem_riemannRochSpace (hG i)
          (mem_riemannRochSpace_symm_of_smul_eq hσG f.property)
    have hσz : σ.val (σ.val.symm f.val) ∈ (σ.val • P i).integers := by
      rw [σ.val.apply_symm_apply, hPi]; exact mem_integers_of_mem_riemannRochSpace (hG _) f.property
    rw [← Place.evalAtRational_smul σ.val (hP i) (by rw [hPi]; exact hP _) hz hσz]
    have hmem' : σ.val (σ.val.symm f.val) ∈ (P
        (permOfSmulGoppaEvalDivisor hPinj hσD i)).integers := by
      rw [σ.val.apply_symm_apply]; exact mem_integers_of_mem_riemannRochSpace (hG _) f.property
    exact (Place.evalAtRational_congr hPi (by rw [hPi]; exact hP _) (hP _) hσz hmem').trans
      (congrArg ((P (permOfSmulGoppaEvalDivisor hPinj hσD i)).evalAtRational (hP _))
        (Subtype.ext (σ.val.apply_symm_apply f.val)))⟩
  map_one' := Subtype.ext <| Equiv.ext fun i ↦ hPinj <| by
    simpa using apply_permOfSmulGoppaEvalDivisor hPinj (one_smul _ _) i
  map_mul' σ₁ σ₂ := Subtype.ext <| Equiv.ext fun i ↦ hPinj <| by
    rw [apply_permOfSmulGoppaEvalDivisor hPinj (mem_autStabilizer_iff.mp (σ₁ * σ₂).property).1,
      Subgroup.coe_mul, mul_smul,
      ← apply_permOfSmulGoppaEvalDivisor hPinj (mem_autStabilizer_iff.mp σ₂.property).1,
      ← apply_permOfSmulGoppaEvalDivisor hPinj (mem_autStabilizer_iff.mp σ₁.property).1]; rfl

/-- Canonical group homomorphism from the divisor stabilizer `Aut_{D_P, G}(F / k)` into the
coordinate-permutation automorphism group `TauCeti.permutationAut (goppaEvalCode hP hG)`. -/
noncomputable def goppaCodeAutHom {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    autStabilizer (goppaEvalDivisor P) G →* TauCeti.permutationAut (goppaEvalCode hP hG) :=
  (LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG)).symm.toMonoidHom.comp
    (goppaCodeAutPermHom hPinj hP hG)

/-- The coordinate permutation associated to `goppaCodeAutHom hPinj hP hG σ` sends index `i` to
the unique index `j` satisfying `P j = σ • P i`. -/
theorem goppaCodeAutHom_apply_place {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (σ : autStabilizer (goppaEvalDivisor P) G) (i : ι) :
    P ((LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG)
        (goppaCodeAutHom hPinj hP hG σ) : Equiv.Perm ι) i) = σ.val • P i := by
  rw [goppaCodeAutHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact apply_permOfSmulGoppaEvalDivisor hPinj (mem_autStabilizer_iff.mp σ.property).1 i

/-- On evaluated codewords `ev_{P, G}(f)`, `goppaCodeAutHom` acts via `f ↦ σ f`. -/
theorem goppaCodeAutHom_apply_eval {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (σ : autStabilizer (goppaEvalDivisor P) G) (f : riemannRochSpace G) :
    (goppaCodeAutHom hPinj hP hG σ : (ι → k) ≃ₗ[k] (ι → k)) (goppaEvalLinearMap hP hG f) =
      goppaEvalLinearMap hP hG ⟨σ.val f.val, by
        have hmem := (mem_riemannRochSpace_smul_iff σ.val G).mpr f.property
        rwa [(mem_autStabilizer_iff.mp σ.property).2] at hmem⟩ := by
  ext i
  rw [goppaCodeAutHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hcoe : ((((LinearCode.permutationAutEquivPerm (goppaEvalCode hP hG)).symm
      (goppaCodeAutPermHom hPinj hP hG σ) :
      TauCeti.permutationAut (goppaEvalCode hP hG)) : (ι → k) ≃ₗ[k] (ι → k))
      (goppaEvalLinearMap hP hG f)) i =
      goppaEvalLinearMap hP hG f ((goppaCodeAutPermHom hPinj hP hG σ : Equiv.Perm ι).symm i) := by
    rw [LinearCode.coe_permutationAutEquivPerm_symm]; rfl
  rw [hcoe, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  have hσD := (mem_autStabilizer_iff.mp σ.property).1
  have hevalPerm : (goppaCodeAutPermHom hPinj hP hG σ : Equiv.Perm ι) =
      permOfSmulGoppaEvalDivisor hPinj hσD := rfl
  rw [hevalPerm]
  set e := permOfSmulGoppaEvalDivisor hPinj hσD
  have hPi : σ.val • P (e.symm i) = P i := by
    rw [← apply_permOfSmulGoppaEvalDivisor hPinj hσD (e.symm i), Equiv.apply_symm_apply]
  have hz : f.val ∈ (P (e.symm i)).integers :=
      mem_integers_of_mem_riemannRochSpace (hG _) f.property
  have hσz : σ.val f.val ∈ (σ.val • P (e.symm i)).integers := by
    rw [hPi]; exact mem_integers_of_mem_riemannRochSpace (hG i) (by
      have hmem := (mem_riemannRochSpace_smul_iff σ.val G).mpr f.property
      rwa [(mem_autStabilizer_iff.mp σ.property).2] at hmem)
  rw [← Place.evalAtRational_smul σ.val (hP (e.symm i)) (by rw [hPi]; exact hP i) hz hσz]
  exact Place.evalAtRational_congr hPi (by rw [hPi]; exact hP i) (hP i) hσz _

/-- **Injectivity of `goppaCodeAutHom`** (Stichtenoth, *Algebraic Function Fields and Codes*,
Proposition 8.2.3): when `2 * genus k F + 2 < Fintype.card ι`, the induced homomorphism
`Aut_{D_P, G}(F / k) →* permutationAut (goppaEvalCode hP hG)` is injective. -/
theorem goppaCodeAutHom_injective (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hcard : 2 * genus k F + 2 < Fintype.card ι) :
    Function.Injective (goppaCodeAutHom hPinj hP hG) := by
  classical
  rw [injective_iff_map_eq_one]; intro σ hσ
  let S : Finset (Place k F) := Finset.univ.image P
  refine Subtype.ext <| TauCeti.eq_one_of_two_mul_genus_add_three_le_card hF hex (S := S)
    (fun Q hQ ↦ ?_) (by rw [Finset.card_image_of_injective _ hPinj, Finset.card_univ]; omega)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hQ
  have hfix := goppaCodeAutHom_apply_place hPinj hP hG σ i
  rw [hσ, map_one, OneMemClass.coe_one, Equiv.Perm.coe_one, id] at hfix
  exact ⟨hP i, hfix.symm⟩

end GoppaAut

/-- Reindexing the evaluation family `P : ι → Place k F` along `e.symm` for `e : Equiv.Perm ι`
transports `goppaEvalCode hP hG` by `LinearEquiv.funCongrLeft k k e.symm`. -/
theorem goppaEvalCode_comp_symm {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (e : Equiv.Perm ι) :
    goppaEvalCode (fun i ↦ hP (e.symm i)) (fun i ↦ hG (e.symm i)) =
      (goppaEvalCode hP hG).map
        (LinearEquiv.funCongrLeft k k e.symm : (ι → k) →ₗ[k] (ι → k)) := by
  ext c
  simp only [mem_goppaEvalCode_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨goppaEvalLinearMap hP hG f, ⟨f, rfl⟩, ?_⟩,
    fun ⟨_, ⟨f, rfl⟩, hc⟩ ↦ ⟨f, ?_⟩⟩
  · ext i
    rw [← hf, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  · ext i
    rw [← hc, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]

/-! ### Stichtenoth's rigidity theorem for rational algebraic-geometry codes -/

section RationalCodes

private lemma mem_goppaEvalCode_sub_ofPoint_iff {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    {Q : ι → Place k F} (hQ : ∀ i, (Q i).degree = 1)
    {D : Divisor k F} (hD : ∀ i, D.coeff (Q i) = 0) (i₀ : ι)
    (hD₀ : ∀ j : {i : ι // i ≠ i₀}, (D - WeilDivisor.ofPoint (Q i₀)).coeff (Q j.val) = 0)
    (c₀ : {i : ι // i ≠ i₀} → k) :
    c₀ ∈ goppaEvalCode (fun j : {i : ι // i ≠ i₀} ↦ hQ j.val) hD₀ ↔
      ∃ c ∈ goppaEvalCode hQ hD, c i₀ = 0 ∧ ∀ j : {i : ι // i ≠ i₀}, c j.val = c₀ j := by
  let D₀ := D - WeilDivisor.ofPoint (Q i₀)
  constructor
  · intro hc₀; obtain ⟨f, rfl⟩ := (mem_goppaEvalCode_iff).mp hc₀
    have hfD := riemannRochSpace_mono (sub_le_self D (WeilDivisor.ofPoint_nonneg _)) f.property
    refine ⟨goppaEvalLinearMap hQ hD ⟨f.val, hfD⟩, (mem_goppaEvalCode_iff).mpr ⟨⟨f.val, hfD⟩, rfl⟩,
      ?_, fun j ↦ by simp only [goppaEvalLinearMap_apply]⟩
    rw [goppaEvalLinearMap_apply, (Q i₀).evalAtRational_eq_zero_iff_valuation_lt_one (hQ i₀)]
    have hv := mem_riemannRochSpace_iff.mp f.property (Q i₀)
    rw [show D₀.coeff (Q i₀) = -1 by simp [D₀, WeilDivisor.coeff_sub, hD i₀]] at hv
    exact hv.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
  · rintro ⟨c, hc, hci₀, hcj⟩; obtain ⟨f, rfl⟩ := (mem_goppaEvalCode_iff).mp hc
    rw [goppaEvalLinearMap_apply] at hci₀
    have hfD₀ : f.val ∈ riemannRochSpace D₀ := mem_riemannRochSpace_iff.mpr fun R ↦ by
      rcases eq_or_ne R (Q i₀) with rfl | hR
      · have hlt := ((Q i₀).evalAtRational_eq_zero_iff_valuation_lt_one (hQ i₀) _).mp hci₀
        rw [show D₀.coeff (Q i₀) = -1 by simp [D₀, WeilDivisor.coeff_sub, hD i₀]]
        rcases eq_or_ne f.val 0 with hf0 | hf0
        · simp [hf0]
        · have := ((Q i₀).valuation_lt_one_iff_ord_pos hf0).mp hlt
          rw [(Q i₀).valuation_eq_exp_neg_ord hf0, WithZero.exp_le_exp]; omega
      · rw [show D₀.coeff R = D.coeff R by simp [D₀, WeilDivisor.coeff_sub, hR]]
        exact mem_riemannRochSpace_iff.mp f.property R
    exact (mem_goppaEvalCode_iff).mpr ⟨⟨f.val, hfD₀⟩, funext fun j ↦ by
      rw [goppaEvalLinearMap_apply, ← hcj j, goppaEvalLinearMap_apply]⟩

private lemma exists_ofPoint_add_eq_and_ord_eq_neg {k : Type*} [Field k]
    {E : Divisor k (RatFunc k)} (hEdeg : Divisor.degree E = 1)
    {f₀ f₁ : riemannRochSpace E} (hf₀ : f₀.val ≠ 0) (hf₁ : f₁.val ≠ 0)
    (hli : ∀ c : k, f₁.val ≠ algebraMap k (RatFunc k) c * f₀.val) :
    ∃ Q₀ Q₁ : Place k (RatFunc k), Q₀.degree = 1 ∧ Q₁.degree = 1 ∧ Q₀ ≠ Q₁ ∧
      Divisor.principal (IsFunctionField.ratFunc k) (Units.mk0 f₀.val hf₀) + E =
        WeilDivisor.ofPoint Q₀ ∧
      Divisor.principal (IsFunctionField.ratFunc k) (Units.mk0 f₁.val hf₁) + E =
        WeilDivisor.ofPoint Q₁ := by
  have hF := IsFunctionField.ratFunc k
  let u₀ := Units.mk0 f₀.val hf₀; let u₁ := Units.mk0 f₁.val hf₁
  have hnn₀ : 0 ≤ Divisor.principal hF u₀ + E := (mem_riemannRochSpace_units_iff hF).mp f₀.property
  have hnn₁ : 0 ≤ Divisor.principal hF u₁ + E := (mem_riemannRochSpace_units_iff hF).mp f₁.property
  obtain ⟨Q₀, hQ₀deg, hQ₀⟩ := Divisor.exists_eq_ofPoint_of_degree_eq_one hF hnn₀
    (by rw [Divisor.degree_add, Divisor.degree_principal, zero_add, hEdeg])
  obtain ⟨Q₁, hQ₁deg, hQ₁⟩ := Divisor.exists_eq_ofPoint_of_degree_eq_one hF hnn₁
    (by rw [Divisor.degree_add, Divisor.degree_principal, zero_add, hEdeg])
  refine ⟨Q₀, Q₁, hQ₀deg, hQ₁deg, fun heq ↦ ?_, hQ₀, hQ₁⟩
  subst heq
  obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff hF isIntegrallyClosedIn_ratFunc (u₁ / u₀)).mp
    (by rw [Divisor.principal_div, eq_sub_of_add_eq hQ₀, eq_sub_of_add_eq hQ₁, sub_self])
  exact hli c (by rw [show f₁.val = (u₁ : RatFunc k) from rfl, show f₀.val =
      (u₀ : RatFunc k) from rfl,
    hc, Units.val_div_eq_div_val, div_mul_cancel₀ _ (Units.ne_zero u₀)])

private lemma adjoin_div_eq_top_of_principal_sub {k : Type*} [Field k]
    {u : (RatFunc k)ˣ} {Q₀ Q₁ : Place k (RatFunc k)} (hQ₀ : Q₀.degree = 1) (hne : Q₀ ≠ Q₁)
    (hprinc : Divisor.principal (IsFunctionField.ratFunc k) u =
      WeilDivisor.ofPoint Q₁ - WeilDivisor.ofPoint Q₀) :
    k⟮(u : RatFunc k)⟯ = ⊤ := by
  have hF := IsFunctionField.ratFunc k
  have hordQ₀ : Q₀.ord (u : RatFunc k) = -1 := by
    rw [← Divisor.coeff_principal hF u Q₀, hprinc, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne]; ring
  have hpoles : Divisor.poles hF u = WeilDivisor.ofPoint Q₀ := by
    simpa using Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF hordQ₀ fun Q hQ ↦ by
      rw [← Divisor.coeff_principal hF u Q, hprinc, WeilDivisor.coeff_sub,
        WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero]
      exact WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg Q₁) Q
  have hdeg := Divisor.degree_poles hF u
    (Q₀.transcendental_of_ord_ne_zero (by rw [hordQ₀]; norm_num))
  rw [hpoles, Divisor.degree_ofPoint, hQ₀] at hdeg
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast hdeg.symm)

private lemma valuation_div_sub_lt_one_of_eval {k : Type*} [Field k]
    {P : Place k (RatFunc k)} (hP : P.degree = 1) {E : Divisor k (RatFunc k)}
    (hEP : E.coeff P = 0) (f₀ f₁ : riemannRochSpace E) (hf₀ : f₀.val ≠ 0) (hord0 : P.ord f₀.val = 0)
    (c : k) (hc : c =
        P.evalAtRational hP ⟨f₁.val, mem_integers_of_mem_riemannRochSpace hEP f₁.property⟩ /
      P.evalAtRational hP ⟨f₀.val, mem_integers_of_mem_riemannRochSpace hEP f₀.property⟩)
    (hne : P.evalAtRational hP ⟨f₀.val, mem_integers_of_mem_riemannRochSpace hEP f₀.property⟩ ≠ 0) :
    P.valuation (f₁.val / f₀.val - algebraMap k (RatFunc k) c) < 1 := by
  have hf₀val : P.valuation f₀.val = 1 := by
    rw [P.valuation_eq_exp_neg_ord hf₀, hord0, neg_zero, WithZero.exp_zero]
  have hdiff : P.valuation (f₁.val - algebraMap k (RatFunc k) c * f₀.val) < 1 := by
    have hres : P.evalAtRational hP
        (⟨f₁.val, mem_integers_of_mem_riemannRochSpace hEP f₁.property⟩ -
        c • ⟨f₀.val, mem_integers_of_mem_riemannRochSpace hEP f₀.property⟩) = 0 := by
      simp only [map_sub, AlgHom.map_smul_of_tower, smul_eq_mul, hc, div_mul_cancel₀ _ hne,
        sub_self]
    rw [P.evalAtRational_eq_zero_iff_valuation_lt_one hP] at hres
    simpa [Algebra.smul_def] using hres
  rw [show f₁.val / f₀.val - algebraMap k (RatFunc k) c =
      (f₁.val - algebraMap k (RatFunc k) c * f₀.val) / f₀.val by field_simp [hf₀],
    map_div₀, hf₀val, div_one]
  exact hdiff

private lemma exists_algEquiv_smul_eq_of_ratFunc_goppaEvalCode_eq_one {k ι : Type*} [Field k]
    [Fintype ι] {P P' : ι → Place k (RatFunc k)} (hPinj : Function.Injective P)
    (hP'inj : Function.Injective P') (hP : ∀ i, (P i).degree = 1)
    (hP' : ∀ i, (P' i).degree = 1) {E E' : Divisor k (RatFunc k)}
    (hE : ∀ i, E.coeff (P i) = 0) (hE' : ∀ i, E'.coeff (P' i) = 0)
    (hEdeg : Divisor.degree E = 1) (hE'deg : Divisor.degree E' = 1)
    (hcard : 4 ≤ Fintype.card ι) (hcode : goppaEvalCode hP hE = goppaEvalCode hP' hE') :
    ∃ σ : RatFunc k ≃ₐ[k] RatFunc k, ∀ i, σ • P i = P' i := by
  have hF := IsFunctionField.ratFunc k
  have _ : FiniteDimensional k (riemannRochSpace E) := finiteDimensional_riemannRochSpace hF E
  let eL := (LinearEquiv.ofInjective (goppaEvalLinearMap hP hE)
    (goppaEvalLinearMap_injective_of_degree_lt hF hPinj hP hE (by omega))).trans
    (LinearEquiv.ofEq _ _ (goppaEvalCode_def hP hE).symm)
  let eR := (LinearEquiv.ofInjective (goppaEvalLinearMap hP' hE')
    (goppaEvalLinearMap_injective_of_degree_lt hF hP'inj hP' hE' (by omega))).trans
    (LinearEquiv.ofEq _ _ (goppaEvalCode_def hP' hE').symm)
  let Φ : riemannRochSpace E ≃ₗ[k] riemannRochSpace E' :=
    (eL.trans (LinearEquiv.ofEq _ _ hcode)).trans eR.symm
  have hΦ (f : riemannRochSpace E) (i : ι) :
      goppaEvalLinearMap hP' hE' (Φ f) i = goppaEvalLinearMap hP hE f i :=
    congrFun (by simp [Φ, eR.apply_symm_apply] : (eR (Φ f) : ι → k) = (eL f : ι → k)) i
  have hdimE : Module.finrank k (riemannRochSpace E) = 2 := by
    rw [← Divisor.dim_def, Divisor.dim_ratFunc, hEdeg]; rfl
  let b : Module.Basis (Fin 2) k (riemannRochSpace E) := Module.finBasisOfFinrankEq k _ hdimE
  let f₀ := b 0; let f₁ := b 1; let g₀ := Φ f₀; let g₁ := Φ f₁
  have hf₀ : f₀.val ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
  have hf₁ : f₁.val ≠ 0 := fun h ↦ b.ne_zero 1 (Subtype.ext h)
  have hg₀ : g₀.val ≠ 0 :=
    fun h ↦ b.ne_zero 0 (Φ.injective ((Subtype.ext h).trans (map_zero Φ).symm))
  have hg₁ : g₁.val ≠ 0 :=
    fun h ↦ b.ne_zero 1 (Φ.injective ((Subtype.ext h).trans (map_zero Φ).symm))
  have hli_f : ∀ c : k, f₁.val ≠ algebraMap k (RatFunc k) c * f₀.val := fun c hc ↦ by
    have hrel : ∑ j : Fin 2, (![c, -1] j) • b j = 0 := by
      rw [Fin.sum_univ_two]; exact Subtype.ext (by simp [f₀, f₁, hc, Algebra.smul_def])
    simpa using (Fintype.linearIndependent_iff.mp b.linearIndependent ![c, -1] hrel) 1
  have hli_g : ∀ c : k, g₁.val ≠ algebraMap k (RatFunc k) c * g₀.val := fun c hc ↦ by
    have hrel : ∑ j : Fin 2, (![c, -1] j) • b j = 0 := Φ.injective <| by
      rw [map_sum, Fin.sum_univ_two]
      exact Subtype.ext (by simp [g₀, g₁, f₀, f₁, hc, Algebra.smul_def])
    simpa using (Fintype.linearIndependent_iff.mp b.linearIndependent ![c, -1] hrel) 1
  obtain ⟨Q₀, Q₁, hQ₀deg, -, hQne, hQ₀, hQ₁⟩ :=
    exists_ofPoint_add_eq_and_ord_eq_neg hEdeg hf₀ hf₁ hli_f
  obtain ⟨Q₀', Q₁', hQ₀'deg, -, hQ'ne, hQ₀', hQ₁'⟩ :=
    exists_ofPoint_add_eq_and_ord_eq_neg hE'deg hg₀ hg₁ hli_g
  let u₀ := Units.mk0 f₀.val hf₀; let u₁ := Units.mk0 f₁.val hf₁
  let v₀ := Units.mk0 g₀.val hg₀; let v₁ := Units.mk0 g₁.val hg₁
  have hu_val : ((u₁ / u₀ : (RatFunc k)ˣ) : RatFunc k) = f₁.val / f₀.val := by simp [u₀, u₁]
  have hv_val : ((v₁ / v₀ : (RatFunc k)ˣ) : RatFunc k) = g₁.val / g₀.val := by simp [v₀, v₁]
  have hu_princ : Divisor.principal hF (u₁ / u₀) =
      WeilDivisor.ofPoint Q₁ - WeilDivisor.ofPoint Q₀ := by
    have h0 : Divisor.principal hF u₀ = WeilDivisor.ofPoint Q₀ - E := eq_sub_of_add_eq hQ₀
    have h1 : Divisor.principal hF u₁ = WeilDivisor.ofPoint Q₁ - E := eq_sub_of_add_eq hQ₁
    rw [Divisor.principal_div, h1, h0]; abel
  have hv_princ : Divisor.principal hF (v₁ / v₀) =
      WeilDivisor.ofPoint Q₁' - WeilDivisor.ofPoint Q₀' := by
    have h0 : Divisor.principal hF v₀ = WeilDivisor.ofPoint Q₀' - E' := eq_sub_of_add_eq hQ₀'
    have h1 : Divisor.principal hF v₁ = WeilDivisor.ofPoint Q₁' - E' := eq_sub_of_add_eq hQ₁'
    rw [Divisor.principal_div, h1, h0]; abel
  have hψ_top := adjoin_div_eq_top_of_principal_sub hQ₀deg hQne hu_princ
  have hψ'_top := adjoin_div_eq_top_of_principal_sub hQ₀'deg hQ'ne hv_princ
  let e₁ := RatFunc.algEquivOfAdjoinEqTop hψ_top
  let e₂ := RatFunc.algEquivOfAdjoinEqTop hψ'_top
  let σ : RatFunc k ≃ₐ[k] RatFunc k := e₁.symm.trans e₂
  have hσ_psi : σ (f₁.val / f₀.val) = g₁.val / g₀.val := by
    change e₂ (e₁.symm (f₁.val / f₀.val)) = g₁.val / g₀.val
    rw [← (RatFunc.algEquivOfAdjoinEqTop_X hψ_top).trans hu_val, e₁.symm_apply_apply,
      (RatFunc.algEquivOfAdjoinEqTop_X hψ'_top).trans hv_val]
  have hσQ₀ : σ • Q₀ = Q₀' := by
    have hu : Units.map (σ : RatFunc k →* RatFunc k) (u₁ / u₀) = v₁ / v₀ :=
      Units.ext (by simp only [Units.coe_map, MonoidHom.coe_ofClass, hu_val, hv_val]; exact hσ_psi)
    have hsmul : Divisor.principal hF (v₁ / v₀) =
        WeilDivisor.ofPoint (σ • Q₁) - WeilDivisor.ofPoint (σ • Q₀) := by
      rw [← hu, Divisor.principal_smul, hu_princ, smul_sub,
        WeilDivisor.smul_ofPoint, WeilDivisor.smul_ofPoint]
    have hcoeff := congrArg (fun D : Divisor k (RatFunc k) ↦ D.coeff (σ • Q₀))
      (hv_princ.symm.trans hsmul)
    have hne' : σ • Q₀ ≠ σ • Q₁ := fun h ↦ hQne (by rw [← inv_smul_smul σ Q₀, h, inv_smul_smul])
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne hne'] at hcoeff
    by_contra hneQ
    have h1 : 0 ≤ (WeilDivisor.ofPoint Q₁').coeff (σ • Q₀) :=
      WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg Q₁') _
    rw [WeilDivisor.coeff_ofPoint_of_ne hneQ] at hcoeff; omega
  refine ⟨σ, fun i ↦ ?_⟩
  have hord_f₀ : (P i).ord f₀.val = (WeilDivisor.ofPoint Q₀).coeff (P i) := by
    have h := congrArg (fun D : Divisor k (RatFunc k) ↦ D.coeff (P i)) hQ₀
    rwa [WeilDivisor.coeff_add, Divisor.coeff_principal, hE i, add_zero] at h
  have hord_g₀ : (P' i).ord g₀.val = (WeilDivisor.ofPoint Q₀').coeff (P' i) := by
    have h := congrArg (fun D : Divisor k (RatFunc k) ↦ D.coeff (P' i)) hQ₀'
    rwa [WeilDivisor.coeff_add, Divisor.coeff_principal, hE' i, add_zero] at h
  by_cases hiQ₀ : P i = Q₀
  · have hev0' : goppaEvalLinearMap hP' hE' g₀ i = 0 := by
      rw [hΦ f₀ i, goppaEvalLinearMap_apply,
        (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i),
        (P i).valuation_lt_one_iff_ord_pos hf₀, hord_f₀, hiQ₀,
        WeilDivisor.coeff_ofPoint_self]
      omega
    rw [goppaEvalLinearMap_apply, (P' i).evalAtRational_eq_zero_iff_valuation_lt_one (hP' i),
      (P' i).valuation_lt_one_iff_ord_pos hg₀, hord_g₀] at hev0'
    have hiQ₀' : P' i = Q₀' := by
      by_contra hne; rw [WeilDivisor.coeff_ofPoint_of_ne hne] at hev0'; omega
    rw [hiQ₀, hiQ₀', hσQ₀]
  · have hev_ne : goppaEvalLinearMap hP hE f₀ i ≠ 0 := by
      rw [goppaEvalLinearMap_apply, ne_eq,
        (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i),
        (P i).valuation_lt_one_iff_ord_pos hf₀, hord_f₀,
        WeilDivisor.coeff_ofPoint_of_ne hiQ₀]
      omega
    have hev_ne' : goppaEvalLinearMap hP' hE' g₀ i ≠ 0 := (hΦ f₀ i).symm ▸ hev_ne
    have hP'neQ₀' : P' i ≠ Q₀' := fun heq ↦ hev_ne' <| by
      rw [goppaEvalLinearMap_apply, (P' i).evalAtRational_eq_zero_iff_valuation_lt_one (hP' i),
        (P' i).valuation_lt_one_iff_ord_pos hg₀, hord_g₀, heq,
        WeilDivisor.coeff_ofPoint_self]
      omega
    let c : k := goppaEvalLinearMap hP hE f₁ i / goppaEvalLinearMap hP hE f₀ i
    have hval_f := valuation_div_sub_lt_one_of_eval (hP i) (hE i) f₀ f₁ hf₀
      (by rw [hord_f₀, WeilDivisor.coeff_ofPoint_of_ne hiQ₀]) c
      (by rw [← goppaEvalLinearMap_apply (hP := hP) (hG := hE),
        ← goppaEvalLinearMap_apply (hP := hP) (hG := hE)])
      (by rw [← goppaEvalLinearMap_apply]; exact hev_ne)
    have hval_g := valuation_div_sub_lt_one_of_eval (hP' i) (hE' i) g₀ g₁ hg₀
      (by rw [hord_g₀, WeilDivisor.coeff_ofPoint_of_ne hP'neQ₀']) c
      (by rw [← goppaEvalLinearMap_apply (hP := hP') (hG := hE'),
        ← goppaEvalLinearMap_apply (hP := hP') (hG := hE'), hΦ f₁ i, hΦ f₀ i])
      (by rw [← goppaEvalLinearMap_apply]; exact hev_ne')
    have hne_g : g₁.val / g₀.val - algebraMap k (RatFunc k) c ≠ 0 := fun h0 ↦
      hli_g c (by rw [← sub_eq_zero.mp h0, div_mul_cancel₀ _ hg₀])
    have hord_g_pos := ((P' i).valuation_lt_one_iff_ord_pos hne_g).mp hval_g
    have hord_σ_pos : 0 < (σ • P i).ord (g₁.val / g₀.val - algebraMap k (RatFunc k) c) := by
      have heq : g₁.val / g₀.val - algebraMap k (RatFunc k) c =
          σ (f₁.val / f₀.val - algebraMap k (RatFunc k) c) := by rw [map_sub, hσ_psi, σ.commutes]
      rw [heq, Place.ord_smul_apply]
      have hne_f : f₁.val / f₀.val - algebraMap k (RatFunc k) c ≠ 0 := fun h0 ↦
        hne_g (by rw [heq, h0, map_zero])
      exact ((P i).valuation_lt_one_iff_ord_pos hne_f).mp hval_f
    let w := Units.mk0 (g₁.val / g₀.val - algebraMap k (RatFunc k) c) hne_g
    have hwQ₀' : Q₀'.ord (w : RatFunc k) = -1 := by
      have hordQ₀' : Q₀'.ord (g₁.val / g₀.val) = -1 := by
        rw [← hv_val, ← Divisor.coeff_principal hF (v₁ / v₀) Q₀', hv_princ, WeilDivisor.coeff_sub,
          WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQ'ne]; ring
      by_cases hc0 : c = 0
      · simp [w, hc0, hordQ₀']
      · rw [show (w : RatFunc k) = g₁.val / g₀.val + (-algebraMap k (RatFunc k) c) by
            simp [w, sub_eq_add_neg], Q₀'.ord_add_eq_min_of_ord_ne (div_ne_zero hg₁ hg₀)
            (neg_ne_zero.mpr ((map_ne_zero _).mpr hc0))
            (by rw [hordQ₀', Place.ord_neg, Place.ord_algebraMap]; omega),
          hordQ₀', Place.ord_neg, Place.ord_algebraMap]
        norm_num
    have hw_poles : Divisor.poles hF w = WeilDivisor.ofPoint Q₀' := by
      simpa using Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF hwQ₀' fun Q hQ ↦ by
        have hordQ : 0 ≤ Q.ord (g₁.val / g₀.val) := by
          rw [← hv_val, ← Divisor.coeff_principal hF (v₁ / v₀) Q, hv_princ, WeilDivisor.coeff_sub,
            WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero]
          exact WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg Q₁') Q
        exact Q.mem_integers_iff_ord_nonneg.mp (sub_mem (Q.mem_integers_iff_ord_nonneg.mpr hordQ)
          (Q.algebraMap_mem_integers c))
    obtain ⟨R, _, hR⟩ := Divisor.exists_eq_ofPoint_of_degree_eq_one hF (Divisor.zeros_nonneg hF w)
      (by rw [Divisor.degree_zeros_eq_degree_poles, hw_poles, Divisor.degree_ofPoint, hQ₀'deg,
        Nat.cast_one])
    have h1 : σ • P i = R := by
      by_contra hne
      have hpos : 0 < (WeilDivisor.ofPoint R).coeff (σ • P i) := by
        rw [← hR, Divisor.coeff_zeros, Units.val_mk0]; exact lt_max_of_lt_left hord_σ_pos
      rw [WeilDivisor.coeff_ofPoint_of_ne hne] at hpos; omega
    have h2 : P' i = R := by
      by_contra hne
      have hpos : 0 < (WeilDivisor.ofPoint R).coeff (P' i) := by
        rw [← hR, Divisor.coeff_zeros, Units.val_mk0]; exact lt_max_of_lt_left hord_g_pos
      rw [WeilDivisor.coeff_ofPoint_of_ne hne] at hpos; omega
    exact h1.trans h2.symm

/-- **Stichtenoth's rational algebraic-geometry code rigidity theorem** (H. Stichtenoth,
*On automorphisms of geometric Goppa codes*, J. Algebra 130 (1990), 113–121, Lemma 3.5): equal
functional Goppa codes on `RatFunc k` with `1 ≤ deg E = deg E' ≤ |ι| - 3` arise from a field
automorphism `σ ∈ Aut(k(x)/k)` carrying `P i` to `P' i` for every `i`. -/
theorem exists_algEquiv_smul_eq_of_ratFunc_goppaEvalCode_eq {k ι : Type*} [Field k] [Fintype ι]
    {P P' : ι → Place k (RatFunc k)} (hPinj : Function.Injective P)
    (hP'inj : Function.Injective P') (hP : ∀ i, (P i).degree = 1)
    (hP' : ∀ i, (P' i).degree = 1) {E E' : Divisor k (RatFunc k)}
    (hE : ∀ i, E.coeff (P i) = 0) (hE' : ∀ i, E'.coeff (P' i) = 0)
    (hEpos : 1 ≤ Divisor.degree E) (hdeg_eq : Divisor.degree E = Divisor.degree E')
    (hEub : Divisor.degree E ≤ (Fintype.card ι : ℤ) - 3)
    (hcode : goppaEvalCode hP hE = goppaEvalCode hP' hE') :
    ∃ σ : RatFunc k ≃ₐ[k] RatFunc k, ∀ i, σ • P i = P' i := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Divisor.degree E = n + 1 := ⟨(Divisor.degree E - 1).toNat, by omega⟩
  induction n generalizing ι P P' E E' with
  | zero =>
    rw [Nat.cast_zero, zero_add] at hn
    exact exists_algEquiv_smul_eq_of_ratFunc_goppaEvalCode_eq_one hPinj hP'inj hP hP' hE hE'
      hn (hdeg_eq.symm.trans hn) (by omega) hcode
  | succ m ih =>
    have hcard5 : 5 ≤ Fintype.card ι := by omega
    obtain ⟨i₁, -, i₂, -, hi12⟩ := Finset.one_lt_card.mp
      (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset ι).card)
    have apply_ih := fun (i₀ : ι) ↦
      let ι₀ := {i : ι // i ≠ i₀}
      let E₀ := E - WeilDivisor.ofPoint (P i₀)
      let E₀' := E' - WeilDivisor.ofPoint (P' i₀)
      have hE₀ : ∀ j : ι₀, E₀.coeff (P j.val) = 0 := fun j ↦ by
        rw [WeilDivisor.coeff_sub, hE j.val, WeilDivisor.coeff_ofPoint_of_ne
            (hPinj.ne j.property), sub_zero]
      have hE₀' : ∀ j : ι₀, E₀'.coeff (P' j.val) = 0 := fun j ↦ by
        rw [WeilDivisor.coeff_sub, hE' j.val, WeilDivisor.coeff_ofPoint_of_ne
            (hP'inj.ne j.property),
          sub_zero]
      have hE₀deg : Divisor.degree E₀ = (m : ℤ) + 1 := by
        rw [Divisor.degree_sub, Divisor.degree_ofPoint, hP i₀, hn]; push_cast; ring
      have hE₀'deg : Divisor.degree E₀' = (m : ℤ) + 1 := by
        rw [Divisor.degree_sub, Divisor.degree_ofPoint, hP' i₀, ← hdeg_eq, hn]; push_cast; ring
      have hcard₀ : (Fintype.card {i : ι // i ≠ i₀} : ℤ) = (Fintype.card ι : ℤ) - 1 := by
        have h : Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by simp
        omega
      have hcode₀ : goppaEvalCode (fun j : ι₀ ↦ hP j.val) hE₀ =
          goppaEvalCode (fun j : ι₀ ↦ hP' j.val) hE₀' := by
        ext c₀; rw [mem_goppaEvalCode_sub_ofPoint_iff hP hE i₀ hE₀ c₀,
          mem_goppaEvalCode_sub_ofPoint_iff hP' hE' i₀ hE₀' c₀, hcode]
      ih (fun a b hab ↦ Subtype.ext (hPinj hab)) (fun a b hab ↦ Subtype.ext (hP'inj hab))
        (fun j ↦ hP j.val) (fun j ↦ hP' j.val) hE₀ hE₀' (by omega)
        (hE₀deg.trans hE₀'deg.symm) (by omega) hcode₀ hE₀deg
    obtain ⟨σ₁, hσ₁⟩ := apply_ih i₁; obtain ⟨σ₂, hσ₂⟩ := apply_ih i₂
    let T : Finset ι := Finset.univ.filter fun i ↦ i ≠ i₁ ∧ i ≠ i₂
    have hTcard : 3 ≤ T.card := by
      have hsub : Finset.univ \ {i₁, i₂} ⊆ T := fun i hi ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.1, hi.2⟩
      have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset ι) {i₁, i₂}
      have hinter : (Finset.univ ∩ ({i₁, i₂} : Finset ι)).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      rw [Finset.card_univ] at hle
      exact (by omega : 3 ≤ Fintype.card ι - 2).trans
        (le_trans (by omega) (Finset.card_le_card hsub))
    have heq : σ₁ = σ₂ :=
      TauCeti.eq_of_forall_smul_eq_of_two_mul_genus_add_three_le_card (IsFunctionField.ratFunc k)
        isIntegrallyClosedIn_ratFunc (S := T.image P)
        (fun Q hQ ↦ by
          obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hQ
          obtain ⟨-, hi1, hi2⟩ := Finset.mem_filter.mp hiT
          exact ⟨hP i, by rw [hσ₁ ⟨i, hi1⟩, hσ₂ ⟨i, hi2⟩]⟩)
        (by rw [genus_ratFunc, Finset.card_image_of_injective _ hPinj]; omega)
    exact ⟨σ₁, fun i ↦ if hi : i = i₁ then hi ▸ heq ▸ hσ₂ ⟨i₁, hi12⟩ else hσ₁ ⟨i, hi⟩⟩

/-- **Finite-field affine specialization of Stichtenoth's theorem**: when `P, P'` index all finite
rational places of `RatFunc k` via `x, x' : ι ≃ k`, equality of Goppa evaluation codes with
`1 ≤ deg E = deg E' ≤ |ι| - 3` forces an affine relation `x' i = a * x i + b`. -/
theorem exists_affine_of_ratFunc_goppaEvalCode_eq {k ι : Type*} [Field k] [Fintype ι]
    {x x' : ι ≃ k} {E E' : Divisor k (RatFunc k)}
    (hE : ∀ i, E.coeff (ratFuncReedSolomonPlace x i) = 0)
    (hE' : ∀ i, E'.coeff (ratFuncReedSolomonPlace x' i) = 0)
    (hEpos : 1 ≤ Divisor.degree E) (hdeg_eq : Divisor.degree E = Divisor.degree E')
    (hEub : Divisor.degree E ≤ (Fintype.card ι : ℤ) - 3)
    (hcode : goppaEvalCode (degree_ratFuncReedSolomonPlace x) hE =
      goppaEvalCode (degree_ratFuncReedSolomonPlace x') hE') :
    ∃ (a : kˣ) (b : k), ∀ i, x' i = (a : k) * x i + b := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_smul_eq_of_ratFunc_goppaEvalCode_eq
    (ratFuncReedSolomonPlace_injective x.injective)
    (ratFuncReedSolomonPlace_injective x'.injective)
    (degree_ratFuncReedSolomonPlace x) (degree_ratFuncReedSolomonPlace x')
    hE hE' hEpos hdeg_eq hEub hcode
  have hσ_inf : σ • Place.infty k = Place.infty k := by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C (P := σ • Place.infty k)
        (by rw [Place.degree_smul, Place.degree_infty]) with h | ⟨c, hc⟩
    · exact h
    · exfalso
      have hPi : ratFuncReedSolomonPlace x' (x'.symm c) = σ • Place.infty k := by
        rw [ratFuncReedSolomonPlace_def, hc]; simp
      have hinf : ratFuncReedSolomonPlace x (x'.symm c) = Place.infty k := by
        rw [← inv_smul_smul σ (ratFuncReedSolomonPlace x (x'.symm c)),
          (hσ (x'.symm c)).trans hPi, inv_smul_smul]
      rw [ratFuncReedSolomonPlace_def] at hinf
      exact Place.adicOfIrreducible_ne_infty _ hinf
  have hpoly : ∀ (q : k[X]) (hq : Irreducible q),
      0 ≤ (Place.adicOfIrreducible hq).ord (σ.symm RatFunc.X) := fun q hq ↦ by
    have hne : σ • Place.adicOfIrreducible hq ≠ Place.infty k := fun h ↦ by
      have hinf := congrArg (fun Q : Place k (RatFunc k) ↦ σ⁻¹ • Q) (h.trans hσ_inf.symm)
      rw [inv_smul_smul, inv_smul_smul] at hinf
      exact Place.adicOfIrreducible_ne_infty hq hinf
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (σ • Place.adicOfIrreducible hq) with
      h | ⟨r, hr, hrEq⟩
    · exact absurd h hne
    · have hmem := Place.X_mem_integers_adicOfIrreducible hr
      rwa [← hrEq, Place.mem_integers_iff_ord_nonneg, Place.ord_smul] at hmem
  obtain ⟨p, hp⟩ := Place.forall_ord_adicOfIrreducible_nonneg_iff.mp hpoly
  have hp_ord : (Place.infty k).ord (σ.symm RatFunc.X) = -1 := by
    rw [← Place.ord_smul σ (Place.infty k) RatFunc.X, hσ_inf, Place.ord_infty, RatFunc.intDegree_X]
  have hp_deg : p.natDegree = 1 := by
    have hp0 : p ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hp; rw [← hp, Place.ord_zero] at hp_ord; norm_num at hp_ord
    rw [← hp, Place.ord_infty, RatFunc.intDegree_polynomial] at hp_ord; omega
  have hp_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hp_deg.le
  set a₀ := p.coeff 1; set b := p.coeff 0
  have ha₀ : p.coeff 1 ≠ 0 := by
    rw [← hp_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hp_deg)
  refine ⟨Units.mk0 a₀ ha₀, b, fun i ↦ ?_⟩
  have hord : 0 < (ratFuncReedSolomonPlace x i).ord (σ.symm (RatFunc.X - RatFunc.C (x' i))) := by
    rw [← Place.ord_smul σ (ratFuncReedSolomonPlace x i), hσ i, ratFuncReedSolomonPlace_def,
      Place.ord_adicOfIrreducible_X_sub_C_self]; omega
  have hmap : σ.symm (RatFunc.X - RatFunc.C (x' i)) =
      algebraMap k[X] (RatFunc k) (Polynomial.C a₀ * Polynomial.X + Polynomial.C (b - x' i)) := by
    rw [map_sub, show σ.symm (RatFunc.C (x' i)) = RatFunc.C (x' i) from by
      simpa only [RatFunc.algebraMap_eq_C] using σ.symm.commutes (x' i), ← hp, hp_eq]
    simp only [map_add, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X]; ring
  rw [hmap] at hord
  let Pi := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (x i))
  have hmem : algebraMap k[X] (RatFunc k)
      (Polynomial.C a₀ * Polynomial.X + Polynomial.C (b - x' i)) ∈ Pi.integers := by
    rw [Pi.mem_integers_iff_ord_nonneg]
    rw [ratFuncReedSolomonPlace_def] at hord
    dsimp only [Pi]
    omega
  have hres0 : Pi.evalAtRational (Place.degree_adicOfIrreducible_X_sub_C (x i)) ⟨_, hmem⟩ = 0 := by
    rw [Place.evalAtRational_eq_zero_iff, ← IsLocalRing.residue_eq_zero_iff,
      Pi.residue_eq_zero_iff_ord_pos (RatFunc.algebraMap_ne_zero fun h0 ↦ by
        have hcoeff1 := congrArg (fun q : k[X] ↦ q.coeff 1) h0
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero, Polynomial.coeff_zero] at hcoeff1
        exact ha₀ hcoeff1)]
    rw [ratFuncReedSolomonPlace_def] at hord; exact hord
  have hev := (Place.evalAtRational_algebraMap_polynomial_adicOfIrreducible_X_sub_C (x i)
    (Polynomial.C a₀ * Polynomial.X + Polynomial.C (b - x' i))).symm.trans hres0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Units.val_mk0] at hev ⊢
  linear_combination -hev

/-- Specialization of `exists_affine_of_ratFunc_goppaEvalCode_eq` to `ratFuncReedSolomonCode`. -/
theorem exists_affine_of_ratFuncReedSolomonCode_eq {k ι : Type*} [Field k] [Fintype ι]
    {x x' : ι ≃ k} {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℤ) ≤ (Fintype.card ι : ℤ) - 3)
    (hcode : ratFuncReedSolomonCode x m = ratFuncReedSolomonCode x' m) :
    ∃ (a : kˣ) (b : k), ∀ i, x' i = (a : k) * x i + b :=
  exists_affine_of_ratFunc_goppaEvalCode_eq
    (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace x m)
    (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace x' m)
    (by rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty]; omega) rfl
    (by rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty]; simpa using hm2)
    (by simpa only [ratFuncReedSolomonCode_def] using hcode)

end RationalCodes

end TauCeti.Divisor
