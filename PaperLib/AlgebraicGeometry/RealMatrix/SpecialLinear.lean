module

public import PaperLib.AlgebraicGeometry.RealMatrix.LinearAction
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Real and Integer Special Linear Subgroups in `GL (Fin d) ℝ`

This module develops the canonical real and integer special linear subgroups inside
`GL (Fin d) ℝ`, finite generation of `SL(ι, ℤ)`, Zariski density of `SL(d, ℤ)` in `SL(d, ℝ)`,
Zariski connectedness and absence of compact factors for `SL(d, ℝ)`, and irreducibility of the
standard, adjoint conjugation, and symmetric congruence representations of `SL(d, ℝ)`.

## Main declarations

* `RealMatrix.intToRealGL`: canonical injective embedding `GL (Fin N) ℤ →* GL (Fin N) ℝ`.
* `RealMatrix.specialLinearSubgroup`, `RealMatrix.specialLinearIntSubgroup`,
  `RealMatrix.specialLinearIntSubgroupReal`: the subgroups `SL(d, ℝ) ≤ GL (Fin d) ℝ`,
  `SL(d, ℤ) ≤ GL (Fin d) ℤ`, and `SL(d, ℤ) ≤ GL (Fin d) ℝ`, with Zariski closedness of
  `SL(d, ℝ)` (`isMatrixZariskiClosed_specialLinearSubgroup`,
  `zariskiClosureGL_specialLinearSubgroup`).
* `RealMatrix.fg_specialLinearGroup_int`, `RealMatrix.fg_specialLinearIntSubgroup`,
  `RealMatrix.fg_specialLinearIntSubgroupReal`: finite generation of `SL(ι, ℤ)` and its
  embedded images in `GL (Fin d) ℤ` and `GL (Fin d) ℝ` via unit transvections.
* `RealMatrix.zariskiClosureGL_specialLinearIntSubgroupReal`,
  `RealMatrix.borelDensityProp_specialLinearSubgroup`: Zariski density of `SL(d, ℤ)` in
  `SL(d, ℝ)`.
* `RealMatrix.isZariskiConnected_specialLinearSubgroup`,
  `RealMatrix.hasNoCompactFactors_specialLinearSubgroup`: Zariski connectedness and absence of
  compact algebraic factors for `SL(d, ℝ)`.
* `RealMatrix.isIrreducibleLinearAction_specialLinearSubgroup`,
  `RealMatrix.isStronglyIrreducible_specialLinearSubgroup`,
  `RealMatrix.isStronglyIrreducible_specialLinearIntSubgroupReal`: irreducibility and strong
  irreducibility of the standard action on `ℝ^d` (`1 ≤ d`).
* `RealMatrix.tracelessSubmodule`, `RealMatrix.eq_bot_or_eq_top_of_sl_conj_invariant`:
  irreducibility of the conjugation action of `SL(d, ℝ)` on traceless matrices (`2 ≤ d`).
* `RealMatrix.symmetricSubmodule`, `RealMatrix.eq_bot_or_eq_top_of_sl_cong_invariant`:
  irreducibility of the congruence action of `SL(d, ℝ)` on symmetric matrices (`2 ≤ d`).
* Nontriviality, infiniteness, and separation witnesses for `d ≥ 2`.
-/

@[expose] public section

namespace RealMatrix

open Matrix MvPolynomial
open scoped MatrixGroups

/-! ## Integer-to-Real GL Embedding and Special Linear Subgroups -/

section Subgroups

/-- The canonical entrywise embedding of integer invertible matrices into real invertible
matrices. -/
def intToRealGL {N : ℕ} : GL (Fin N) ℤ →* GL (Fin N) ℝ :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)

lemma intToRealGL_def {N : ℕ} :
    (intToRealGL : GL (Fin N) ℤ →* GL (Fin N) ℝ) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) := rfl

@[simp] theorem coe_intToRealGL {N : ℕ} (g : GL (Fin N) ℤ) :
    (intToRealGL g : Matrix (Fin N) (Fin N) ℝ) =
      (g : Matrix (Fin N) (Fin N) ℤ).map Int.cast := rfl

@[simp] theorem intToRealGL_apply {N : ℕ} (g : GL (Fin N) ℤ) (i j : Fin N) :
    (intToRealGL g : Matrix (Fin N) (Fin N) ℝ) i j =
      ((g : Matrix (Fin N) (Fin N) ℤ) i j : ℝ) := rfl

/-- The integer-to-real embedding `intToRealGL` is injective. -/
theorem intToRealGL_injective {N : ℕ} : Function.Injective (intToRealGL (N := N)) := by
  intro g h hgh
  exact Matrix.GeneralLinearGroup.ext fun i j ↦ Int.cast_injective <|
    congrArg (fun x : GL (Fin N) ℝ ↦ (x : Matrix (Fin N) (Fin N) ℝ) i j) hgh

/-- The real special linear group `SL(d, ℝ)` viewed as a subgroup of `GL (Fin d) ℝ`. -/
def specialLinearSubgroup (d : ℕ) : Subgroup (GL (Fin d) ℝ) :=
  (Matrix.GeneralLinearGroup.det : GL (Fin d) ℝ →* ℝˣ).ker

lemma specialLinearSubgroup_def (d : ℕ) :
    specialLinearSubgroup d = (Matrix.GeneralLinearGroup.det : GL (Fin d) ℝ →* ℝˣ).ker := rfl

/-- `specialLinearSubgroup d` equals the range of `Matrix.SpecialLinearGroup.toGL`. -/
theorem specialLinearSubgroup_eq_range_toGL (d : ℕ) :
    specialLinearSubgroup d =
      (Matrix.SpecialLinearGroup.toGL : SL(d, ℝ) →* GL (Fin d) ℝ).range :=
  Matrix.SpecialLinearGroup.range_toGL_eq_ker_det.symm

@[simp, grind =] theorem mem_specialLinearSubgroup_iff {d : ℕ} {g : GL (Fin d) ℝ} :
    g ∈ specialLinearSubgroup d ↔ (g : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
  rw [specialLinearSubgroup_def, MonoidHom.mem_ker, Units.ext_iff]; rfl

/-- Every element of `SL(d, ℝ)` maps into `specialLinearSubgroup d` under `toGL`. -/
theorem toGL_mem_specialLinearSubgroup {d : ℕ} (g : SL(d, ℝ)) :
    (g : GL (Fin d) ℝ) ∈ specialLinearSubgroup d := mem_specialLinearSubgroup_iff.2 g.property

/-- The underlying matrix set of `specialLinearSubgroup d` is the determinant-one locus. -/
theorem glMatrixSet_specialLinearSubgroup (d : ℕ) :
    glMatrixSet (specialLinearSubgroup d) = {A : Matrix (Fin d) (Fin d) ℝ | A.det = 1} := by
  ext A; rw [mem_glMatrixSet_iff]
  exact ⟨fun ⟨g, hg, hEq⟩ ↦ hEq ▸ mem_specialLinearSubgroup_iff.1 hg, fun hA ↦
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A (hA ▸ one_ne_zero),
      mem_specialLinearSubgroup_iff.2 hA, rfl⟩⟩

/-- `SL(d, ℝ)` is Zariski closed in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isMatrixZariskiClosed_specialLinearSubgroup (d : ℕ) :
    IsMatrixZariskiClosed (glMatrixSet (specialLinearSubgroup d)) := by
  rw [glMatrixSet_specialLinearSubgroup]; exact isMatrixZariskiClosed_det_eq_one

/-- `SL(d, ℝ)` equals its Zariski closure in `GL (Fin d) ℝ`. -/
@[simp] theorem zariskiClosureGL_specialLinearSubgroup (d : ℕ) :
    zariskiClosureGL (specialLinearSubgroup d) = specialLinearSubgroup d :=
  zariskiClosureGL_eq_self_of_isClosed (isMatrixZariskiClosed_specialLinearSubgroup d)

/-- The integer special linear group `SL(d, ℤ)` viewed as a subgroup of `GL (Fin d) ℤ`. -/
def specialLinearIntSubgroup (d : ℕ) : Subgroup (GL (Fin d) ℤ) :=
  (Matrix.GeneralLinearGroup.det : GL (Fin d) ℤ →* ℤˣ).ker

lemma specialLinearIntSubgroup_def (d : ℕ) :
    specialLinearIntSubgroup d = (Matrix.GeneralLinearGroup.det : GL (Fin d) ℤ →* ℤˣ).ker := rfl

/-- `specialLinearIntSubgroup d` equals the range of `Matrix.SpecialLinearGroup.toGL`. -/
theorem specialLinearIntSubgroup_eq_range_toGL (d : ℕ) :
    specialLinearIntSubgroup d =
      (Matrix.SpecialLinearGroup.toGL : SL(d, ℤ) →* GL (Fin d) ℤ).range :=
  Matrix.SpecialLinearGroup.range_toGL_eq_ker_det.symm

@[simp, grind =] theorem mem_specialLinearIntSubgroup_iff {d : ℕ} {g : GL (Fin d) ℤ} :
    g ∈ specialLinearIntSubgroup d ↔ (g : Matrix (Fin d) (Fin d) ℤ).det = 1 := by
  rw [specialLinearIntSubgroup_def, MonoidHom.mem_ker, Units.ext_iff]; rfl

/-- The integer special linear group `SL(d, ℤ)` embedded as a subgroup of `GL (Fin d) ℝ`. -/
def specialLinearIntSubgroupReal (d : ℕ) : Subgroup (GL (Fin d) ℝ) :=
  (specialLinearIntSubgroup d).map intToRealGL

lemma specialLinearIntSubgroupReal_def (d : ℕ) :
    specialLinearIntSubgroupReal d = (specialLinearIntSubgroup d).map intToRealGL := rfl

/-- Applying `intToRealGL` to `toGL g` agrees with `Matrix.SpecialLinearGroup.mapGL ℝ g`. -/
theorem intToRealGL_toGL_eq_mapGL {d : ℕ} (g : SL(d, ℤ)) :
    intToRealGL (g : GL (Fin d) ℤ) = Matrix.SpecialLinearGroup.mapGL ℝ g :=
  Matrix.GeneralLinearGroup.ext fun _ _ ↦ by simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

/-- `specialLinearIntSubgroupReal d` equals the range of `Matrix.SpecialLinearGroup.mapGL ℝ`. -/
theorem specialLinearIntSubgroupReal_eq_range_mapGL (d : ℕ) :
    specialLinearIntSubgroupReal d =
      (Matrix.SpecialLinearGroup.mapGL (n := Fin d) (R := ℤ) ℝ).range := by
  ext g
  rw [specialLinearIntSubgroupReal_def, Subgroup.mem_map, specialLinearIntSubgroup_eq_range_toGL]
  exact ⟨fun ⟨_, ⟨s, rfl⟩, h⟩ ↦ ⟨s, h ▸ (intToRealGL_toGL_eq_mapGL s).symm⟩,
    fun ⟨s, h⟩ ↦ ⟨(s : GL (Fin d) ℤ), ⟨s, rfl⟩, (intToRealGL_toGL_eq_mapGL s).trans h⟩⟩

/-- Every element of `SL(d, ℤ)` maps into `specialLinearIntSubgroupReal d` under `mapGL ℝ`. -/
theorem mapGL_mem_specialLinearIntSubgroupReal {d : ℕ} (g : SL(d, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ g ∈ specialLinearIntSubgroupReal d := by
  rw [specialLinearIntSubgroupReal_eq_range_mapGL]; exact ⟨g, rfl⟩

/-- `SL(d, ℤ)` is a subgroup of `SL(d, ℝ)` inside `GL (Fin d) ℝ`. -/
theorem specialLinearIntSubgroupReal_le_specialLinearSubgroup (d : ℕ) :
    specialLinearIntSubgroupReal d ≤ specialLinearSubgroup d := by
  intro g hg
  rw [specialLinearIntSubgroupReal_eq_range_mapGL] at hg
  obtain ⟨s, rfl⟩ := hg
  rw [specialLinearSubgroup_def, MonoidHom.mem_ker]
  exact Matrix.SpecialLinearGroup.det_mapGL s

end Subgroups

/-! ## Finite Generation of `SL(ι, ℤ)` and Zariski Density in `SL(d, ℝ)` -/

section FiniteGenerationAndDensity

/-- For any finite index type `ι`, `Matrix.SpecialLinearGroup ι ℤ` is finitely generated (by unit
elementary transvections). -/
theorem fg_specialLinearGroup_int (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Group.FG (Matrix.SpecialLinearGroup ι ℤ) := by
  let S : Finset (Matrix.SpecialLinearGroup ι ℤ) :=
    (Finset.univ.offDiag : Finset (ι × ι)).attach.image fun p ↦
      Matrix.SpecialLinearGroup.transvection (Finset.mem_offDiag.1 p.property).2.2 (1 : ℤ)
  refine Group.isMulFG_iff.2 ⟨S, eq_top_iff.2 ?_⟩
  rw [← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top, Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩
  rw [Matrix.TransvectionStruct.toSpecialLinearGroup_def]
  have hmem : Matrix.SpecialLinearGroup.transvection t.hij (1 : ℤ) ∈
      (S : Set (Matrix.SpecialLinearGroup ι ℤ)) :=
    Finset.mem_coe.2 <| Finset.mem_image.2 ⟨⟨(t.i, t.j), Finset.mem_offDiag.2
      ⟨Finset.mem_univ _, Finset.mem_univ _, t.hij⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hzpow := Subgroup.zpow_mem (Subgroup.closure (S : Set (Matrix.SpecialLinearGroup ι ℤ)))
    (Subgroup.subset_closure hmem) t.c
  simpa [Matrix.SpecialLinearGroup.transvection_zpow] using hzpow

/-- `specialLinearIntSubgroup d` is finitely generated. -/
theorem fg_specialLinearIntSubgroup (d : ℕ) : Group.FG (specialLinearIntSubgroup d) := by
  have _ : Group.FG (SL(d, ℤ)) := fg_specialLinearGroup_int (Fin d)
  rw [specialLinearIntSubgroup_def]
  exact IsMulFG.of_surjective Matrix.SpecialLinearGroup.toGLKerEquiv
    Matrix.SpecialLinearGroup.toGLKerEquiv.surjective

/-- `specialLinearIntSubgroupReal d` is finitely generated. -/
theorem fg_specialLinearIntSubgroupReal (d : ℕ) : Group.FG (specialLinearIntSubgroupReal d) := by
  have _ : Group.FG (specialLinearIntSubgroup d) := fg_specialLinearIntSubgroup d
  rw [specialLinearIntSubgroupReal_def]
  exact IsMulFG.of_surjective (intToRealGL.subgroupMap (specialLinearIntSubgroup d))
    (intToRealGL.subgroupMap_surjective (specialLinearIntSubgroup d))

private noncomputable def transvectionEvalHom {d : ℕ} (i j : Fin d) :
    MvPolynomial (Fin d × Fin d) ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C fun kl : Fin d × Fin d ↦
    if kl = (i, j) then Polynomial.X else if kl.1 = kl.2 then 1 else 0

private lemma matrixEval_transvection {d : ℕ} {i j : Fin d} (hij : i ≠ j) (s : ℝ)
    (p : MvPolynomial (Fin d × Fin d) ℝ) :
    matrixEval (Matrix.transvection i j s) p = (transvectionEvalHom i j p).eval s := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [transvectionEvalHom]
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul_X _ kl h₁ =>
    rcases kl with ⟨k, l⟩
    simp only [matrixEval_mul, matrixEval_X, map_mul, Polynomial.eval_mul, h₁,
      transvectionEvalHom, MvPolynomial.eval₂Hom_X']
    congr 1
    by_cases hkl : (k, l) = (i, j)
    · rcases Prod.mk.inj hkl with ⟨rfl, rfl⟩
      simp [Matrix.transvection, Matrix.one_apply_ne hij]
    · simp only [hkl, ↓reduceIte]
      have hne : ¬ (i = k ∧ j = l) := fun ⟨hk, hl⟩ ↦ hkl (Prod.ext hk.symm hl.symm)
      by_cases hdiag : k = l
      · subst hdiag; simp [Matrix.transvection, hne]
      · simp [Matrix.transvection, Matrix.one_apply_ne hdiag, hne, hdiag]

private lemma polynomial_eq_zero_of_eval_int_eq_zero {P : Polynomial ℝ}
    (hP : ∀ n : ℤ, P.eval (n : ℝ) = 0) : P = 0 := by
  by_contra hne
  refine (Set.infinite_range_of_injective Int.cast_injective).not_finite
    (P.roots.toFinset.finite_toSet.subset ?_)
  rintro _ ⟨n, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
  exact hP n

/-- `SL(d, ℤ)` is Zariski dense in `SL(d, ℝ)` inside `GL (Fin d) ℝ`. -/
theorem zariskiClosureGL_specialLinearIntSubgroupReal (d : ℕ) :
    zariskiClosureGL (specialLinearIntSubgroupReal d) = specialLinearSubgroup d := by
  refine le_antisymm
    (zariskiClosureGL_minimal (specialLinearIntSubgroupReal_le_specialLinearSubgroup d)
      (zariskiClosureGL_specialLinearSubgroup d)) ?_
  rw [specialLinearSubgroup_eq_range_toGL]
  rintro _ ⟨g, rfl⟩
  let H : Subgroup (SL(d, ℝ)) :=
    (zariskiClosureGL (specialLinearIntSubgroupReal d)).comap Matrix.SpecialLinearGroup.toGL
  suffices htop : H = ⊤ by exact (htop ▸ Subgroup.mem_top g : g ∈ H)
  rw [eq_top_iff, ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field,
    Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩
  rw [Matrix.TransvectionStruct.toSpecialLinearGroup_def]
  change (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection t.hij t.c)) ∈
    zariskiClosureGL (specialLinearIntSubgroupReal d)
  rw [mem_zariskiClosureGL_iff, mem_matrixZariskiClosure_iff]
  intro p hp
  have hzero : transvectionEvalHom t.i t.j p = 0 :=
    polynomial_eq_zero_of_eval_int_eq_zero fun n ↦ by
      rw [← matrixEval_transvection t.hij (n : ℝ) p]
      refine hp _ ⟨Matrix.SpecialLinearGroup.mapGL ℝ
        (Matrix.SpecialLinearGroup.transvection t.hij n),
        mapGL_mem_specialLinearIntSubgroupReal _, ?_⟩
      ext a b
      simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix,
        Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]
      split_ifs <;> simp
  change matrixEval (Matrix.transvection t.i t.j t.c) p = 0
  rw [matrixEval_transvection t.hij t.c p, hzero, Polynomial.eval_zero]

/-- `SL(d, ℤ)` satisfies `BorelDensityProp` in `SL(d, ℝ)`. -/
theorem borelDensityProp_specialLinearSubgroup (d : ℕ) :
    BorelDensityProp (specialLinearSubgroup d) (specialLinearIntSubgroupReal d) :=
  borelDensityProp_iff.2 ⟨specialLinearIntSubgroupReal_le_specialLinearSubgroup d,
    (zariskiClosureGL_specialLinearIntSubgroupReal d).ge⟩

end FiniteGenerationAndDensity

/-! ## Zariski Connectedness and Absence of Compact Factors for `SL(d, ℝ)` -/

section ConnectedAndNoCompactFactors

private lemma polynomial_eq_C_of_abs_eval_le {P : Polynomial ℝ} {C : ℝ}
    (hP : ∀ t : ℝ, |P.eval t| ≤ C) : P = Polynomial.C (P.eval 0) := by
  have hdeg : ¬ 0 < P.degree := fun hpos ↦ by
    have htend : Filter.Tendsto (fun t : ℝ ↦ ‖P.eval t‖) Filter.atTop Filter.atTop :=
      P.tendsto_norm_atTop hpos tendsto_norm_atTop_atTop
    obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.1 htend (C + 1)).exists
    exact absurd (ht.trans (by simpa [Real.norm_eq_abs] using hP t)) (by linarith)
  have hC := Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hdeg)
  have h0 : P.eval 0 = P.coeff 0 := by conv_lhs => rw [hC]; simp
  rw [h0]; exact hC

private lemma isZariskiConnected_transvection_curve {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    IsZariskiConnected (Set.range fun t : ℝ ↦ Matrix.transvection i j t) := by
  rw [isZariskiConnected_def]
  refine ⟨⟨1, 0, Matrix.transvection_zero i j⟩, fun U V hU hV hsub _ ↦ ?_⟩
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨_, ⟨a, rfl⟩, haU⟩ := Set.not_subset.1 hnot.1
  obtain ⟨_, ⟨b, rfl⟩, hbV⟩ := Set.not_subset.1 hnot.2
  have haCl : Matrix.transvection i j a ∉ matrixZariskiClosure U := hU.closure_eq.symm ▸ haU
  have hbCl : Matrix.transvection i j b ∉ matrixZariskiClosure V := hV.closure_eq.symm ▸ hbV
  rw [mem_matrixZariskiClosure_iff] at haCl hbCl; push Not at haCl hbCl
  obtain ⟨p, hpU, hpA⟩ := haCl; obtain ⟨q, hqV, hqB⟩ := hbCl
  have hP0 : transvectionEvalHom i j p ≠ 0 := fun h ↦ hpA <| by
    rw [matrixEval_transvection hij a p, h, Polynomial.eval_zero]
  have hQ0 : transvectionEvalHom i j q ≠ 0 := fun h ↦ hqB <| by
    rw [matrixEval_transvection hij b q, h, Polynomial.eval_zero]
  refine Set.infinite_univ.not_finite
    (((transvectionEvalHom i j p).roots ∪ (transvectionEvalHom i j q).roots).toFinset.finite_toSet
      |>.subset fun t _ ↦ ?_)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_union, Polynomial.mem_roots hP0,
    Polynomial.mem_roots hQ0, Polynomial.IsRoot, Polynomial.IsRoot]
  rcases hsub ⟨t, rfl⟩ with htU | htV
  · exact Or.inl ((matrixEval_transvection hij t p).symm.trans (hpU _ htU))
  · exact Or.inr ((matrixEval_transvection hij t q).symm.trans (hqV _ htV))

/-- `SL(d, ℝ)` is Zariski connected in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isZariskiConnected_specialLinearSubgroup (d : ℕ) :
    IsZariskiConnected (glMatrixSet (specialLinearSubgroup d)) := by
  rw [isZariskiConnected_def]
  refine ⟨glMatrixSet_nonempty _, fun U V hU hV hsub hdisj ↦ ?_⟩
  have hstep : ∀ {W : Set (Matrix (Fin d) (Fin d) ℝ)}, (W = U ∨ W = V) →
      (1 : Matrix (Fin d) (Fin d) ℝ) ∈ W → glMatrixSet (specialLinearSubgroup d) ⊆ W := by
    intro W hWUV h1W _ ⟨g, hg, hAg⟩; subst hAg
    let S : Subgroup (GL (Fin d) ℝ) :=
      { carrier := {y : GL (Fin d) ℝ | y ∈ specialLinearSubgroup d ∧
          ∀ k ∈ specialLinearSubgroup d, ((k : Matrix (Fin d) (Fin d) ℝ) ∈ W ↔
              ((k * y : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) ∈ W)}
        one_mem' := ⟨(specialLinearSubgroup d).one_mem, fun _ _ ↦ by simp⟩
        mul_mem' := fun {y₁ y₂} ⟨hy₁, h₁⟩ ⟨hy₂, h₂⟩ ↦
          ⟨(specialLinearSubgroup d).mul_mem hy₁ hy₂, fun k hk ↦ (h₁ k hk).trans (by
            simpa [mul_assoc] using h₂ (k * y₁) ((specialLinearSubgroup d).mul_mem hk hy₁))⟩
        inv_mem' := fun {y} ⟨hy, hy_iff⟩ ↦
          ⟨(specialLinearSubgroup d).inv_mem hy, fun k hk ↦ by
            simpa [mul_assoc] using (hy_iff (k * y⁻¹)
              ((specialLinearSubgroup d).mul_mem hk ((specialLinearSubgroup d).inv_mem hy))).symm⟩ }
    have hS : specialLinearSubgroup d ≤ S := by
      rw [specialLinearSubgroup_eq_range_toGL]; rintro _ ⟨s, rfl⟩
      have htop : S.comap Matrix.SpecialLinearGroup.toGL = ⊤ := by
        rw [eq_top_iff,
          ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field,
          Subgroup.closure_le]
        rintro _ ⟨t, rfl⟩; rw [Matrix.TransvectionStruct.toSpecialLinearGroup_def]
        refine ⟨toGL_mem_specialLinearSubgroup _, fun k hk ↦ ?_⟩
        let C : Set (Matrix (Fin d) (Fin d) ℝ) :=
          ((k : Matrix (Fin d) (Fin d) ℝ) * ·) '' (Set.range fun s : ℝ ↦
            Matrix.transvection t.i t.j s)
        have hCc : IsZariskiConnected C := (isPolyMatrixMap_mul_left _).isZariskiConnected_image
          (isZariskiConnected_transvection_curve t.hij)
        have hCsub : C ⊆ glMatrixSet (specialLinearSubgroup d) := by
          rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
          exact ⟨k * Matrix.SpecialLinearGroup.toGL
              (Matrix.SpecialLinearGroup.transvection t.hij s),
            (specialLinearSubgroup d).mul_mem hk (toGL_mem_specialLinearSubgroup _), rfl⟩
        have hdisjC := hdisj.mono (Set.inter_subset_inter_left U hCsub)
          (Set.inter_subset_inter_left V hCsub)
        have hkC : (k : Matrix (Fin d) (Fin d) ℝ) ∈ C :=
          ⟨1, ⟨0, Matrix.transvection_zero t.i t.j⟩, mul_one _⟩
        have hktC : ((k * Matrix.SpecialLinearGroup.toGL
            (Matrix.SpecialLinearGroup.transvection t.hij t.c) : GL (Fin d) ℝ) :
              Matrix (Fin d) (Fin d) ℝ) ∈ C :=
          ⟨Matrix.transvection t.i t.j t.c, ⟨t.c, rfl⟩, rfl⟩
        rw [isZariskiConnected_def] at hCc
        rcases hCc.2 U V hU hV (hCsub.trans hsub) hdisjC with hCU | hCV
        · rcases hWUV with rfl | rfl
          · exact ⟨fun _ ↦ hCU hktC, fun _ ↦ hCU hkC⟩
          · exact ⟨fun h ↦ absurd h fun hkV ↦ Set.disjoint_left.1 hdisjC ⟨hkC, hCU hkC⟩ ⟨hkC, hkV⟩,
              fun h ↦ absurd h fun hktV ↦ Set.disjoint_left.1 hdisjC ⟨hktC, hCU hktC⟩ ⟨hktC, hktV⟩⟩
        · rcases hWUV with rfl | rfl
          · exact ⟨fun h ↦ absurd h fun hkU ↦ Set.disjoint_left.1 hdisjC ⟨hkC, hkU⟩ ⟨hkC, hCV hkC⟩,
              fun h ↦ absurd h fun hktU ↦ Set.disjoint_left.1 hdisjC ⟨hktC, hktU⟩ ⟨hktC, hCV hktC⟩⟩
          · exact ⟨fun _ ↦ hCV hktC, fun _ ↦ hCV hkC⟩
      exact (htop ▸ Subgroup.mem_top s : s ∈ S.comap Matrix.SpecialLinearGroup.toGL)
    simpa using (hS hg).2 1 (specialLinearSubgroup d).one_mem |>.1 h1W
  exact (hsub ⟨1, (specialLinearSubgroup d).one_mem, rfl⟩).imp
    (hstep (Or.inl rfl)) (hstep (Or.inr rfl))

/-- `SL(d, ℝ)` has no compact algebraic factors. -/
theorem hasNoCompactFactors_specialLinearSubgroup (d : ℕ) :
    HasNoCompactFactors (specialLinearSubgroup d) := by
  rw [hasNoCompactFactors_def]; intro r ρ hρ hbdd g
  rw [isPolyGroupHom_def] at hρ; obtain ⟨_, hf, heq⟩ := hρ
  rw [isPolyMatrixMap_iff] at hf; obtain ⟨P, hP⟩ := hf
  obtain ⟨C, hC⟩ := isBounded_matrix_iff.1 hbdd
  let liftHom : SL(d, ℝ) →* specialLinearSubgroup d :=
    Matrix.SpecialLinearGroup.toGL.codRestrict (specialLinearSubgroup d)
      toGL_mem_specialLinearSubgroup
  have hker : (ρ.comp liftHom).ker = ⊤ := by
    rw [eq_top_iff,
      ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field,
      Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩; rw [Matrix.TransvectionStruct.toSpecialLinearGroup_def]
    change Matrix.SpecialLinearGroup.transvection t.hij t.c ∈ (ρ.comp liftHom).ker
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    apply Matrix.GeneralLinearGroup.ext; intro a b
    let Q : Polynomial ℝ := transvectionEvalHom t.i t.j (P a b)
    have hQ : ∀ s : ℝ, Q.eval s = (ρ (liftHom (Matrix.SpecialLinearGroup.transvection t.hij s)) :
        Matrix (Fin r) (Fin r) ℝ) a b := fun s ↦ by
      rw [heq, hP]; exact (matrixEval_transvection t.hij s (P a b)).symm
    have hconst : Q = Polynomial.C (Q.eval 0) :=
      polynomial_eq_C_of_abs_eval_le fun s ↦ by
        rw [hQ s]; exact hC _ ⟨liftHom (Matrix.SpecialLinearGroup.transvection t.hij s), rfl⟩ a b
    have hval : Q.eval t.c = Q.eval 0 := by conv_lhs => rw [hconst]; rw [Polynomial.eval_C]
    calc (ρ (liftHom (Matrix.SpecialLinearGroup.transvection t.hij t.c)) :
          Matrix (Fin r) (Fin r) ℝ) a b
        = Q.eval t.c := (hQ t.c).symm
      _ = Q.eval 0 := hval
      _ = (ρ (liftHom (Matrix.SpecialLinearGroup.transvection t.hij 0)) :
            Matrix (Fin r) (Fin r) ℝ) a b := hQ 0
      _ = (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
        rw [Matrix.SpecialLinearGroup.transvection_coeff_zero, map_one, map_one, Units.val_one]
  obtain ⟨s, hs⟩ : g.val ∈ (Matrix.SpecialLinearGroup.toGL : SL(d, ℝ) →* GL (Fin d) ℝ).range :=
    specialLinearSubgroup_eq_range_toGL d ▸ g.property
  have hs_ker : s ∈ (ρ.comp liftHom).ker := hker ▸ Subgroup.mem_top s
  rw [← (Subtype.ext hs : liftHom s = g)]
  exact hs_ker

end ConnectedAndNoCompactFactors

/-! ## Irreducibility of the Standard, Adjoint, and Symmetric Congruence Representations -/

section Representations

/-- For `1 ≤ d`, `SL(d, ℝ)` acts irreducibly on `ℝ^d`. -/
theorem isIrreducibleLinearAction_specialLinearSubgroup (d : ℕ) (hd : 1 ≤ d) :
    IsIrreducibleLinearAction (specialLinearSubgroup d) := by
  rw [isIrreducibleLinearAction_iff]
  refine ⟨by omega, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
    have hv_ex : ∃ j : Fin d, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (funext hall)
    obtain ⟨j, hvj⟩ := hv_ex
    have htv_mem : ∀ {u : Fin d → ℝ}, u ∈ W → ∀ {k l : Fin d}, k ≠ l →
        u l • Pi.single k (1 : ℝ) ∈ W := fun {u} huW {k l} hkl ↦ by
      have htv := hW (Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.transvection hkl (1 : ℝ)))
        (toGL_mem_specialLinearSubgroup _) u huW
      have hdiff : ((Matrix.SpecialLinearGroup.toGL
          (Matrix.SpecialLinearGroup.transvection hkl (1 : ℝ)) :
            Matrix (Fin d) (Fin d) ℝ) *ᵥ u) - u = u l • Pi.single k (1 : ℝ) := by
        ext m
        simp only [Pi.sub_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
          Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.one_mulVec,
          Pi.add_apply, add_sub_cancel_left]
        rw [Matrix.single_mulVec_eq, one_mul]
      exact hdiff ▸ W.sub_mem htv huW
    have hsingle_ne : ∀ k : Fin d, k ≠ j → Pi.single k (1 : ℝ) ∈ W := fun k hkj ↦ by
      simpa [hvj] using W.smul_mem (v j)⁻¹ (htv_mem hvW hkj)
    have hsingle_j : Pi.single j (1 : ℝ) ∈ W := by
      by_cases hex : ∃ k : Fin d, k ≠ j
      · obtain ⟨k, hkj⟩ := hex
        simpa using htv_mem (hsingle_ne k hkj) hkj.symm
      · push Not at hex
        have hv_eq : (v j)⁻¹ • v = Pi.single j (1 : ℝ) := by
          ext m; have hmj : m = j := hex m; subst hmj; simp [hvj]
        exact hv_eq ▸ W.smul_mem (v j)⁻¹ hvW
    have hsingle_all : ∀ k : Fin d, Pi.single k (1 : ℝ) ∈ W := fun k ↦
      if hkj : k = j then hkj ▸ hsingle_j else hsingle_ne k hkj
    rw [eq_top_iff]; intro x _
    have hx : x = ∑ k : Fin d, x k • Pi.single k (1 : ℝ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]; exact W.sum_mem fun k _ ↦ W.smul_mem (x k) (hsingle_all k)

/-- For `1 ≤ d`, `SL(d, ℝ)` is strongly irreducible on `ℝ^d`. -/
theorem isStronglyIrreducible_specialLinearSubgroup (d : ℕ) (hd : 1 ≤ d) :
    IsStronglyIrreducible (specialLinearSubgroup d) :=
  isStronglyIrreducible_of_isZariskiConnected_of_isIrreducibleLinearAction
    (by rw [zariskiClosureGL_specialLinearSubgroup]
        exact isZariskiConnected_specialLinearSubgroup d)
    (by rw [zariskiClosureGL_specialLinearSubgroup]
        exact isIrreducibleLinearAction_specialLinearSubgroup d hd)

/-- For `1 ≤ d`, `SL(d, ℤ)` is strongly irreducible on `ℝ^d`. -/
theorem isStronglyIrreducible_specialLinearIntSubgroupReal (d : ℕ) (hd : 1 ≤ d) :
    IsStronglyIrreducible (specialLinearIntSubgroupReal d) :=
  (borelDensityProp_specialLinearSubgroup d).isStronglyIrreducible
    (isZariskiConnected_specialLinearSubgroup d)
    (isIrreducibleLinearAction_specialLinearSubgroup d hd)

/-- The `R`-submodule of traceless `d × d` matrices over a commutative ring `R`. -/
def tracelessSubmodule (d : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin d) (Fin d) R) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin d) R R)

lemma tracelessSubmodule_def (d : ℕ) (R : Type*) [CommRing R] :
    tracelessSubmodule d R = LinearMap.ker (Matrix.traceLinearMap (Fin d) R R) := rfl

@[simp, grind =] theorem mem_tracelessSubmodule_iff {d : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin d) (Fin d) R} :
    A ∈ tracelessSubmodule d R ↔ A.trace = 0 := Iff.rfl

/-- Conjugation by an element of `SL(d, R)` preserves `tracelessSubmodule d R`. -/
theorem conj_mem_tracelessSubmodule {d : ℕ} {R : Type*} [CommRing R] (g : SL(d, R))
    {A : Matrix (Fin d) (Fin d) R} (hA : A ∈ tracelessSubmodule d R) :
    (g : Matrix (Fin d) (Fin d) R) * A * ((g⁻¹ : SL(d, R)) : Matrix (Fin d) (Fin d) R) ∈
      tracelessSubmodule d R := by
  rw [mem_tracelessSubmodule_iff] at hA ⊢
  rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, hA]

private lemma single_mul_mul_single {d : ℕ} (i j k l : Fin d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.single i j (1 : ℝ) * A * Matrix.single k l (1 : ℝ) =
      A j k • Matrix.single i l (1 : ℝ) := by
  ext r s
  have h1 : ∀ m, (Matrix.single i j (1 : ℝ) * A) r m = if i = r then A j m else 0 := fun m ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases hr : i = r <;> simp [hr]
    · intro b _ hbj; simp [hbj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_eq_single k]
  · rw [h1 k]; by_cases hr : i = r <;> by_cases hs : l = s <;> simp [hr, hs]
  · intro m _ hmk; simp [hmk.symm]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma matrix_eq_sum_single {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    B = ∑ p : Fin d, ∑ q : Fin d, B p q • Matrix.single p q (1 : ℝ) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro q _ hqs; simp [hqs]
    · intro h; exact absurd (Finset.mem_univ s) h
  · intro p _ hpr; exact Finset.sum_eq_zero fun q _ ↦ by simp [hpr]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma matrix_eq_offDiag_add_diag {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    B = (∑ p : Fin d, ∑ q : Fin d, if p = q then 0 else B p q • Matrix.single p q (1 : ℝ)) +
      ∑ p : Fin d, B p p • Matrix.single p p (1 : ℝ) := by
  conv_lhs => rw [matrix_eq_sum_single B]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hdp : B p p • Matrix.single p p (1 : ℝ) =
      ∑ q : Fin d, if p = q then B p p • Matrix.single p p (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp.symm]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [hdp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with hpq
  · subst hpq; simp
  · simp

private lemma extract_linear_quad {d : ℕ} {W : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    {a b c : Matrix (Fin d) (Fin d) ℝ} (ha : a ∈ W) (hp : a + b + c ∈ W) (hm : a - b + c ∈ W) :
    b ∈ W ∧ c ∈ W := by
  refine ⟨?_, ?_⟩
  · have hb : (2 : ℝ)⁻¹ • ((a + b + c) - (a - b + c)) = b := by ext r s; simp; ring
    exact hb ▸ W.smul_mem (2 : ℝ)⁻¹ (W.sub_mem hp hm)
  · have hc : (2 : ℝ)⁻¹ • (((a + b + c) + (a - b + c)) - (2 : ℝ) • a) = c := by
      ext r s; simp; ring
    exact hc ▸ W.smul_mem (2 : ℝ)⁻¹ (W.sub_mem (W.add_mem hp hm) (W.smul_mem (2 : ℝ) ha))

private lemma sl_conj_transvection_terms {d : ℕ}
    {W : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    (hW : ∀ g : SL(d, ℝ), ∀ A ∈ W,
      (g : Matrix (Fin d) (Fin d) ℝ) * A * ((g⁻¹ : SL(d, ℝ)) : Matrix (Fin d) (Fin d) ℝ) ∈ W)
    {i j : Fin d} (hij : i ≠ j) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ∈ W) :
    Matrix.single i j (1 : ℝ) * A - A * Matrix.single i j (1 : ℝ) ∈ W ∧
      A j i • Matrix.single i j (1 : ℝ) ∈ W := by
  let E : Matrix (Fin d) (Fin d) ℝ := Matrix.single i j (1 : ℝ)
  have hconj : ∀ t : ℝ, A + t • (E * A - A * E) + -(t ^ 2 • (E * A * E)) ∈ W := fun t ↦ by
    have hEq : (Matrix.SpecialLinearGroup.transvection hij t : Matrix (Fin d) (Fin d) ℝ) * A *
        (((Matrix.SpecialLinearGroup.transvection hij t)⁻¹ : SL(d, ℝ)) :
          Matrix (Fin d) (Fin d) ℝ) = A + t • (E * A - A * E) + -(t ^ 2 • (E * A * E)) := by
      rw [Matrix.SpecialLinearGroup.transvection_inv,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe,
        show Matrix.single i j t = t • E by
          ext r s; by_cases h : i = r ∧ j = s <;> simp [E, h],
        show Matrix.single i j (-t) = -(t • E) by
          ext r s; by_cases h : i = r ∧ j = s <;> simp [E, h]]
      ext r s
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
      ring
    exact hEq ▸ hW (Matrix.SpecialLinearGroup.transvection hij t) A hA
  have hp : A + (E * A - A * E) + -(E * A * E) ∈ W := by simpa using hconj 1
  have hm : A - (E * A - A * E) + -(E * A * E) ∈ W := by
    simpa only [neg_one_smul, neg_sq, one_pow, one_smul, ← sub_eq_add_neg] using hconj (-1)
  obtain ⟨hc1, hc2⟩ := extract_linear_quad hA hp hm
  refine ⟨hc1, ?_⟩
  simpa [E, single_mul_mul_single] using W.neg_mem hc2

private lemma exists_single_offDiag_mem_of_sl_conj_invariant {d : ℕ} (hd : 2 ≤ d)
    {W : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)} (hWle : W ≤ tracelessSubmodule d ℝ)
    (hW : ∀ g : SL(d, ℝ), ∀ A ∈ W,
      (g : Matrix (Fin d) (Fin d) ℝ) * A * ((g⁻¹ : SL(d, ℝ)) : Matrix (Fin d) (Fin d) ℝ) ∈ W)
    (hbot : W ≠ ⊥) :
    ∃ a b : Fin d, a ≠ b ∧ Matrix.single a b (1 : ℝ) ∈ W := by
  obtain ⟨A, hAW, hAne⟩ := (Submodule.ne_bot_iff W).1 hbot
  have hAtrace : A.trace = 0 := mem_tracelessSubmodule_iff.1 (hWle hAW)
  by_cases hoff : ∃ j i : Fin d, j ≠ i ∧ A j i ≠ 0
  · obtain ⟨j, i, hji, hAji⟩ := hoff
    exact ⟨i, j, hji.symm, by
      simpa [hAji] using W.smul_mem (A j i)⁻¹ (sl_conj_transvection_terms hW hji.symm hAW).2⟩
  · push Not at hoff
    have hdiff : ∃ i j : Fin d, A i i ≠ A j j := by
      by_contra hconst; push Not at hconst
      let i₀ : Fin d := ⟨0, by omega⟩
      have hsum : (d : ℝ) * A i₀ i₀ = 0 := by
        have htr : ∑ k : Fin d, A k k = ∑ _k : Fin d, A i₀ i₀ :=
          Finset.sum_congr rfl fun k _ ↦ hconst k i₀
        simpa [Matrix.trace, Matrix.diag] using htr.symm.trans hAtrace
      have h0 : A i₀ i₀ = 0 := (mul_eq_zero.1 hsum).resolve_left (Nat.cast_ne_zero.2 (by omega))
      exact hAne (Matrix.ext fun r s ↦
        if hrs : r = s then hrs ▸ (hconst r i₀).trans h0 else hoff r s hrs)
    obtain ⟨i, j, hij_val⟩ := hdiff
    have hij : i ≠ j := fun h ↦ hij_val (h ▸ rfl)
    have hbr := (sl_conj_transvection_terms hW hij hAW).1
    have hEq : Matrix.single i j (1 : ℝ) * A - A * Matrix.single i j (1 : ℝ) =
        (A j j - A i i) • Matrix.single i j (1 : ℝ) := by
      ext r s
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply]
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
      · by_cases hr : i = r <;> by_cases hs : j = s
        · subst hr; subst hs; simp
        · subst hr; simp [hs, hoff j s hs]
        · subst hs; simp [hr, hoff r i (Ne.symm hr)]
        · simp [hr, hs]
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hkj; simp [hkj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hne : A j j - A i i ≠ 0 := sub_ne_zero.2 hij_val.symm
    exact ⟨i, j, hij, by simpa [hEq, hne] using W.smul_mem (A j j - A i i)⁻¹ hbr⟩

/-- Irreducibility of the adjoint conjugation representation of `SL(d, ℝ)` on the space of
traceless `d × d` real matrices for `2 ≤ d`. -/
theorem eq_bot_or_eq_top_of_sl_conj_invariant (d : ℕ) (hd : 2 ≤ d)
    (W : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) (hWle : W ≤ tracelessSubmodule d ℝ)
    (hW : ∀ g : SL(d, ℝ), ∀ A ∈ W,
      (g : Matrix (Fin d) (Fin d) ℝ) * A * ((g⁻¹ : SL(d, ℝ)) : Matrix (Fin d) (Fin d) ℝ) ∈ W) :
    W = ⊥ ∨ W = tracelessSubmodule d ℝ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right; refine le_antisymm hWle ?_
    obtain ⟨a, b, hab, hEab⟩ := exists_single_offDiag_mem_of_sl_conj_invariant hd hWle hW hbot
    have hEba : Matrix.single b a (1 : ℝ) ∈ W := by
      simpa [Matrix.single_apply] using (sl_conj_transvection_terms hW hab.symm hEab).2
    have hleft : ∀ {x y z : Fin d}, x ≠ y → y ≠ z → x ≠ z →
        Matrix.single y z (1 : ℝ) ∈ W → Matrix.single x z (1 : ℝ) ∈ W :=
      fun {x y z} hxy _ hxz hyz ↦ by
        simpa [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hxz.symm] using
          (sl_conj_transvection_terms hW hxy hyz).1
    have hright : ∀ {x y z : Fin d}, x ≠ y → y ≠ z → x ≠ z →
        Matrix.single x y (1 : ℝ) ∈ W → Matrix.single x z (1 : ℝ) ∈ W :=
      fun {x y z} _ hyz hxz hxy ↦ by
        have hbr := W.neg_mem (sl_conj_transvection_terms hW hyz hxy).1
        simpa [Matrix.single_mul_single_of_ne _ _ _ _ hxz.symm, Matrix.single_mul_single_same]
          using hbr
    have hE_all : ∀ p q : Fin d, p ≠ q → Matrix.single p q (1 : ℝ) ∈ W := fun p q hpq ↦ by
      by_cases hpa : p = a
      · subst hpa
        exact if hqb : q = b then hqb ▸ hEab else hright hab (Ne.symm hqb) hpq hEab
      · by_cases hpb : p = b
        · subst hpb
          exact if hqa : q = a then hqa ▸ hEba else hright hab.symm (Ne.symm hqa) hpq hEba
        · by_cases hqa : q = a
          · subst hqa; exact hleft hpb hab.symm hpa hEba
          · by_cases hqb : q = b
            · subst hqb; exact hleft hpa hab hpb hEab
            · exact hleft hpa (Ne.symm hqa) hpq (hright hab (Ne.symm hqb) (Ne.symm hqa) hEab)
    have hdiag_diff : ∀ p q : Fin d,
        Matrix.single p p (1 : ℝ) - Matrix.single q q (1 : ℝ) ∈ W := fun p q ↦ by
      by_cases hpq : p = q
      · subst hpq; simp
      · simpa [Matrix.single_mul_single_same] using
          (sl_conj_transvection_terms hW hpq (hE_all q p (Ne.symm hpq))).1
    intro B hB
    have hBtr : ∑ p : Fin d, B p p = 0 := mem_tracelessSubmodule_iff.1 hB
    let i₀ : Fin d := ⟨0, by omega⟩
    have hdiag_eq : ∑ p : Fin d, B p p • Matrix.single p p (1 : ℝ) =
        ∑ p : Fin d, B p p • (Matrix.single p p (1 : ℝ) - Matrix.single i₀ i₀ (1 : ℝ)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hBtr, zero_smul, sub_zero]
    rw [matrix_eq_offDiag_add_diag B, hdiag_eq]
    refine W.add_mem (W.sum_mem fun p _ ↦ W.sum_mem fun q _ ↦ ?_)
      (W.sum_mem fun p _ ↦ W.smul_mem (B p p) (hdiag_diff p i₀))
    split_ifs with hpq
    · exact W.zero_mem
    · exact W.smul_mem (B p q) (hE_all p q hpq)

/-- The `R`-submodule of symmetric `d × d` matrices over a commutative ring `R`. -/
def symmetricSubmodule (d : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin d) (Fin d) R) where
  carrier := {A | Aᵀ = A}
  add_mem' {A B} hA hB := by change (A + B)ᵀ = A + B; rw [Matrix.transpose_add, hA, hB]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c A hA := by change (c • A)ᵀ = c • A; rw [Matrix.transpose_smul, hA]

lemma symmetricSubmodule_def (d : ℕ) (R : Type*) [CommRing R] :
    (symmetricSubmodule d R : Set (Matrix (Fin d) (Fin d) R)) = {A | Aᵀ = A} := rfl

@[simp, grind =] theorem mem_symmetricSubmodule_iff {d : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin d) (Fin d) R} : A ∈ symmetricSubmodule d R ↔ Aᵀ = A := Iff.rfl

/-- Congruence `A ↦ g * A * gᵀ` preserves `symmetricSubmodule d R`. -/
theorem cong_mem_symmetricSubmodule {d : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin d) (Fin d) R) {A : Matrix (Fin d) (Fin d) R}
    (hA : A ∈ symmetricSubmodule d R) : g * A * gᵀ ∈ symmetricSubmodule d R := by
  rw [mem_symmetricSubmodule_iff] at hA ⊢
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]

private lemma sl_cong_transvection_terms {d : ℕ}
    {W : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    (hW : ∀ g : SL(d, ℝ), ∀ A ∈ W,
      (g : Matrix (Fin d) (Fin d) ℝ) * A * (g : Matrix (Fin d) (Fin d) ℝ)ᵀ ∈ W)
    {i j : Fin d} (hij : i ≠ j) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ∈ W) :
    Matrix.single i j (1 : ℝ) * A + A * Matrix.single j i (1 : ℝ) ∈ W ∧
      A j j • Matrix.single i i (1 : ℝ) ∈ W := by
  let E : Matrix (Fin d) (Fin d) ℝ := Matrix.single i j (1 : ℝ)
  let Et : Matrix (Fin d) (Fin d) ℝ := Matrix.single j i (1 : ℝ)
  have hEt : Eᵀ = Et := by
    ext r s; simp [E, Et, Matrix.transpose_apply, Matrix.single_apply, and_comm]
  have hcong : ∀ t : ℝ, A + t • (E * A + A * Et) + (t ^ 2) • (E * A * Et) ∈ W := fun t ↦ by
    have hEq : (Matrix.SpecialLinearGroup.transvection hij t : Matrix (Fin d) (Fin d) ℝ) * A *
        (Matrix.SpecialLinearGroup.transvection hij t : Matrix (Fin d) (Fin d) ℝ)ᵀ =
        A + t • (E * A + A * Et) + (t ^ 2) • (E * A * Et) := by
      rw [Matrix.SpecialLinearGroup.transvection_coe,
        show Matrix.single i j t = t • E by
          ext r s; by_cases h : i = r ∧ j = s <;> simp [E, h],
        Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hEt]
      ext r s
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
      ring
    exact hEq ▸ hW (Matrix.SpecialLinearGroup.transvection hij t) A hA
  have hp : A + (E * A + A * Et) + E * A * Et ∈ W := by simpa using hcong 1
  have hm : A - (E * A + A * Et) + E * A * Et ∈ W := by
    simpa only [neg_one_smul, neg_sq, one_pow, one_smul, ← sub_eq_add_neg] using hcong (-1)
  obtain ⟨hc1, hc2⟩ := extract_linear_quad hA hp hm
  exact ⟨hc1, by simpa [E, Et, single_mul_mul_single] using hc2⟩

private lemma exists_single_diag_mem_of_sl_cong_invariant {d : ℕ} (hd : 2 ≤ d)
    {W : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)} (hWle : W ≤ symmetricSubmodule d ℝ)
    (hW : ∀ g : SL(d, ℝ), ∀ A ∈ W,
      (g : Matrix (Fin d) (Fin d) ℝ) * A * (g : Matrix (Fin d) (Fin d) ℝ)ᵀ ∈ W)
    (hbot : W ≠ ⊥) :
    ∃ i : Fin d, Matrix.single i i (1 : ℝ) ∈ W := by
  obtain ⟨A, hAW, hAne⟩ := (Submodule.ne_bot_iff W).1 hbot
  have hAsymm : Aᵀ = A := mem_symmetricSubmodule_iff.1 (hWle hAW)
  by_cases hdiag : ∃ j : Fin d, A j j ≠ 0
  · obtain ⟨j, hAjj⟩ := hdiag
    have hex : ∃ i : Fin d, i ≠ j := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by simp [hj0, Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hj0⟩
    obtain ⟨i, hij⟩ := hex
    exact ⟨i, by simpa [hAjj] using W.smul_mem (A j j)⁻¹ (sl_cong_transvection_terms hW hij hAW).2⟩
  · push Not at hdiag
    have hoff : ∃ j k : Fin d, j ≠ k ∧ A j k ≠ 0 := by
      by_contra hall; push Not at hall
      exact hAne (Matrix.ext fun r s ↦ if hrs : r = s then hrs ▸ hdiag r else hall r s hrs)
    obtain ⟨j, k, hjk, hAjk⟩ := hoff
    let B : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.single j k (1 : ℝ) * A + A * Matrix.single k j (1 : ℝ)
    have hBW : B ∈ W := (sl_cong_transvection_terms hW hjk hAW).1
    have hBjj : B j j = 2 * A j k := by
      simp only [B, Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
      · have hkj : A k j = A j k := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hAsymm j) k
        simp [hkj]; ring
      · intro m _ hmk; simp [hmk.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
      · intro m _ hmk; simp [hmk.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hBne : B j j ≠ 0 := by rw [hBjj]; exact mul_ne_zero (by norm_num) hAjk
    have hsm := W.smul_mem (B j j)⁻¹ (sl_cong_transvection_terms hW hjk.symm hBW).2
    exact ⟨k, by rwa [smul_smul, inv_mul_cancel₀ hBne, one_smul] at hsm⟩

/-- Irreducibility of the congruence representation `A ↦ g * A * gᵀ` of `SL(d, ℝ)` on the space
of symmetric `d × d` real matrices for `2 ≤ d`. -/
theorem eq_bot_or_eq_top_of_sl_cong_invariant (d : ℕ) (hd : 2 ≤ d)
    (W : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) (hWle : W ≤ symmetricSubmodule d ℝ)
    (hW : ∀ g : SL(d, ℝ), ∀ A ∈ W,
      (g : Matrix (Fin d) (Fin d) ℝ) * A * (g : Matrix (Fin d) (Fin d) ℝ)ᵀ ∈ W) :
    W = ⊥ ∨ W = symmetricSubmodule d ℝ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    refine le_antisymm hWle ?_
    obtain ⟨i₀, hi₀⟩ := exists_single_diag_mem_of_sl_cong_invariant hd hWle hW hbot
    have hE_diag : ∀ k : Fin d, Matrix.single k k (1 : ℝ) ∈ W := fun k ↦
      if hki : k = i₀ then hki ▸ hi₀
      else by simpa [Matrix.single_apply] using (sl_cong_transvection_terms hW hki hi₀).2
    have hE_off : ∀ j k : Fin d, j ≠ k →
        Matrix.single j k (1 : ℝ) + Matrix.single k j (1 : ℝ) ∈ W := fun j k hjk ↦ by
      simpa [Matrix.single_mul_single_same] using
        (sl_cong_transvection_terms hW hjk (hE_diag k)).1
    intro B hB
    have hBsymm : ∀ p q : Fin d, B q p = B p q := fun p q ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (mem_symmetricSubmodule_iff.1 hB) p) q
    have hoff_eq :
        (∑ p : Fin d, ∑ q : Fin d, if p = q then 0 else B p q • Matrix.single p q (1 : ℝ)) =
        (2 : ℝ)⁻¹ • ∑ p : Fin d, ∑ q : Fin d,
          if p = q then 0 else B p q • (Matrix.single p q (1 : ℝ) + Matrix.single q p (1 : ℝ)) := by
      have hswap :
          (∑ p : Fin d, ∑ q : Fin d, if p = q then 0 else B p q • Matrix.single p q (1 : ℝ)) =
          ∑ p : Fin d, ∑ q : Fin d, if p = q then 0 else B p q • Matrix.single q p (1 : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hpq : p = q <;> simp [hpq, Ne.symm, hBsymm p q]
      have htwo : (2 : ℝ) •
          (∑ p : Fin d, ∑ q : Fin d, if p = q then 0 else B p q • Matrix.single p q (1 : ℝ)) =
          ∑ p : Fin d, ∑ q : Fin d, if p = q then 0 else
            B p q • (Matrix.single p q (1 : ℝ) + Matrix.single q p (1 : ℝ)) := by
        rw [two_smul]; conv_lhs => rhs; rw [hswap]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp [smul_add]
      rw [← htwo, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    rw [matrix_eq_offDiag_add_diag B, hoff_eq]
    refine W.add_mem (W.smul_mem (2 : ℝ)⁻¹ (W.sum_mem fun p _ ↦ W.sum_mem fun q _ ↦ ?_))
      (W.sum_mem fun p _ ↦ W.smul_mem (B p p) (hE_diag p))
    split_ifs with hpq
    · exact W.zero_mem
    · exact W.smul_mem (B p q) (hE_off p q hpq)

end Representations

/-! ## Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- `SL(d, ℤ)` is nontrivial for `2 ≤ d`. -/
theorem nontrivial_specialLinearGroup_int {d : ℕ} (hd : 2 ≤ d) : Nontrivial (SL(d, ℤ)) := by
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨⟨Matrix.SpecialLinearGroup.transvection h01 (1 : ℤ), 1, fun h ↦ ?_⟩⟩
  have hij := congrArg
    (fun x : SL(d, ℤ) ↦ (x : Matrix (Fin d) (Fin d) ℤ) ⟨0, by omega⟩ ⟨1, by omega⟩) h
  simp [Matrix.one_apply_ne h01] at hij

/-- `specialLinearIntSubgroupReal d` is nontrivial for `2 ≤ d`. -/
theorem nontrivial_specialLinearIntSubgroupReal {d : ℕ} (hd : 2 ≤ d) :
    Nontrivial (specialLinearIntSubgroupReal d) := by
  obtain ⟨g, h, hne⟩ := nontrivial_specialLinearGroup_int hd
  exact ⟨⟨⟨Matrix.SpecialLinearGroup.mapGL ℝ g, mapGL_mem_specialLinearIntSubgroupReal g⟩,
    ⟨Matrix.SpecialLinearGroup.mapGL ℝ h, mapGL_mem_specialLinearIntSubgroupReal h⟩,
    fun heq ↦ hne (Matrix.SpecialLinearGroup.mapGL_injective (congrArg Subtype.val heq))⟩⟩

/-- `specialLinearIntSubgroupReal d` is infinite for `2 ≤ d`. -/
theorem infinite_specialLinearIntSubgroupReal {d : ℕ} (hd : 2 ≤ d) :
    Infinite (specialLinearIntSubgroupReal d) :=
  (borelDensityProp_specialLinearSubgroup d).infinite_of_nontrivial
    (nontrivial_specialLinearIntSubgroupReal hd) (isZariskiConnected_specialLinearSubgroup d)

/-- `specialLinearSubgroup d` is nontrivial for `2 ≤ d`. -/
theorem nontrivial_specialLinearSubgroup {d : ℕ} (hd : 2 ≤ d) :
    Nontrivial (specialLinearSubgroup d) := by
  obtain ⟨x, y, hxy⟩ := nontrivial_specialLinearIntSubgroupReal hd
  exact ⟨⟨⟨x.val, specialLinearIntSubgroupReal_le_specialLinearSubgroup d x.property⟩,
    ⟨y.val, specialLinearIntSubgroupReal_le_specialLinearSubgroup d y.property⟩,
    fun h ↦ hxy (Subtype.ext (congrArg (fun z : specialLinearSubgroup d ↦ z.val) h))⟩⟩

/-- For `2 ≤ d`, `SL(d, ℤ)` is a proper subgroup of `SL(d, ℝ)`. -/
theorem specialLinearIntSubgroupReal_ne_specialLinearSubgroup {d : ℕ} (hd : 2 ≤ d) :
    specialLinearIntSubgroupReal d ≠ specialLinearSubgroup d := by
  intro heq
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  let g : GL (Fin d) ℝ :=
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection h01 (1 / 2 : ℝ))
  have hgSL : g ∈ specialLinearSubgroup d := toGL_mem_specialLinearSubgroup _
  rw [← heq, specialLinearIntSubgroupReal_eq_range_mapGL] at hgSL
  obtain ⟨s, hs⟩ := hgSL
  have hij := congrArg
    (fun x : GL (Fin d) ℝ ↦ (x : Matrix (Fin d) (Fin d) ℝ) ⟨0, by omega⟩ ⟨1, by omega⟩) hs
  simp only [g, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, eq_intCast,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.add_apply, Matrix.one_apply_ne h01, Matrix.single_apply, true_and, ↓reduceIte,
    zero_add] at hij
  have h2z : (2 : ℤ) * (s : Matrix (Fin d) (Fin d) ℤ) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 :=
    Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

/-- For `2 ≤ d`, the traceless submodule is nonzero. -/
theorem tracelessSubmodule_ne_bot {d : ℕ} (hd : 2 ≤ d) : tracelessSubmodule d ℝ ≠ ⊥ := by
  intro hbot
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hmem : Matrix.single (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩ (1 : ℝ) ∈
      tracelessSubmodule d ℝ :=
    mem_tracelessSubmodule_iff.2 <| Matrix.trace_single_eq_of_ne
      (i := (⟨0, by omega⟩ : Fin d)) (j := ⟨1, by omega⟩) (c := (1 : ℝ)) h01
  rw [hbot, Submodule.mem_bot] at hmem
  have := congrFun (congrFun hmem ⟨0, by omega⟩) ⟨1, by omega⟩; simp at this

/-- For `1 ≤ d`, the traceless submodule is proper in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem tracelessSubmodule_ne_top {d : ℕ} (hd : 1 ≤ d) : tracelessSubmodule d ℝ ≠ ⊤ := by
  intro htop
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ tracelessSubmodule d ℝ := htop ▸ Submodule.mem_top
  rw [mem_tracelessSubmodule_iff, Matrix.trace_one] at h1
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact hd0 (by simpa using h1)

/-- For `1 ≤ d`, the symmetric submodule is nonzero. -/
theorem symmetricSubmodule_ne_bot {d : ℕ} (hd : 1 ≤ d) : symmetricSubmodule d ℝ ≠ ⊥ := by
  intro hbot
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ symmetricSubmodule d ℝ :=
    mem_symmetricSubmodule_iff.2 Matrix.transpose_one
  rw [hbot, Submodule.mem_bot] at h1
  have := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩; simp at this

/-- For `2 ≤ d`, the symmetric submodule is proper in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem symmetricSubmodule_ne_top {d : ℕ} (hd : 2 ≤ d) : symmetricSubmodule d ℝ ≠ ⊤ := by
  intro htop
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hmem : Matrix.single (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩ (1 : ℝ) ∈
      symmetricSubmodule d ℝ := htop ▸ Submodule.mem_top
  rw [mem_symmetricSubmodule_iff] at hmem
  have := congrFun (congrFun hmem ⟨0, by omega⟩) ⟨1, by omega⟩
  simp [Matrix.transpose_apply, h01.symm] at this

end Witnesses

end RealMatrix
