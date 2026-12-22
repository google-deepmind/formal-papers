/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.Lie.AffineLine

import PaperLib.Algebra.Lie.Reductive
import TauCeti.Algebra.Lie.InvariantForm.Positive
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# Compact Lie Algebras, Centralizers, and Orthogonal Splittings

This module develops iterative Lie generation, Lie/endomorphism centralizers and exponential
commutativity, bilinear orthogonal splittings, compact Lie algebras (`LieAlgebra.IsCompact`) with
Bourbaki's `(1) ↔ (3)` characterization, perfect subalgebras in the derived ideal, and concrete
`[Nontrivial]` witnesses (`u(Fin 2)`, `su(Fin 2)`, and `AffineLine ℝ`).

## Main declarations

* `LieSubalgebra.genSubspace`, `LieSubalgebra.iSup_genSubspace_eq_lieSpan`,
  `LieAlgebra.centralizer`, `LieAlgebra.endCentralizer`, `LieAlgebra.adCommutant`
* `LieAlgebra.endExp`, `LieAlgebra.commute_iff_forall_commute_endExp`,
  `LieAlgebra.adCommutant_eq_endCentralizer_exp`
* `LieIdeal.center_le_killingCompl_top`,
  `LinearMap.BilinForm.orthogonal_inf_orthogonal_of_isCompl`,
  `LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint_orthogonal_top`
* `LieAlgebra.IsCompact`, `LieAlgebra.isCompact_iff_hasCentralRadical_and_killingForm_nonpos`,
  `LieAlgebra.orthogonal_derivedSeries_inf_orthogonal_centralizer`,
  `LieAlgebra.isCompl_centralizer_inf_orthogonal_derivedSeries`
* `LieAlgebra.perfect_le_derivedSeries_one`, `LieAlgebra.Unitary.derivedSeries_one_u_le_su`,
  `LieAlgebra.Unitary.le_su_of_le_u_of_perfect`

## References

* Lorenzo Mattioli, Adam Sawicki, *On the universality and membership problems for quantum
  gates*, arXiv:2110.04210 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Iterative Lie subalgebra generation -/

namespace LieSubalgebra

section GenSubspace

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (X : Set L)

/-- The `i`-th stage `Wᵢ` of iterative Lie subalgebra generation from `X`: `W₀ = span X` and
`W_{i+1} = Wᵢ + [Wᵢ, Wᵢ]`. -/
def genSubspace : ℕ → Submodule R L
  | 0 => Submodule.span R X
  | i + 1 => let W := genSubspace i; W ⊔ Submodule.span R {⁅x, y⁆ | (x ∈ W) (y ∈ W)}

/-- Definitional recurrence for `LieSubalgebra.genSubspace`. -/
theorem genSubspace_def (i : ℕ) :
    genSubspace R L X i = Nat.rec (Submodule.span R X)
      (fun _ W ↦ W ⊔ Submodule.span R {⁅x, y⁆ | (x ∈ W) (y ∈ W)}) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [genSubspace, ih]

/-- Base stage `W₀ = Submodule.span R X` of iterative Lie generation. -/
@[simp, grind =] theorem genSubspace_zero : genSubspace R L X 0 = Submodule.span R X := (rfl)

/-- Recursive step `W_{i+1} = Wᵢ ⊔ span [Wᵢ, Wᵢ]` of iterative Lie generation. -/
@[simp, grind =] theorem genSubspace_succ (i : ℕ) :
    genSubspace R L X (i + 1) = genSubspace R L X i ⊔
      Submodule.span R {⁅x, y⁆ | (x ∈ genSubspace R L X i) (y ∈ genSubspace R L X i)} := (rfl)

variable {R L X}

/-- The generating set `X` is contained in the zeroth stage `genSubspace R L X 0`. -/
theorem subset_genSubspace_zero : X ⊆ genSubspace R L X 0 := by
  rw [genSubspace_zero]; exact Submodule.subset_span

/-- One-step monotonicity of `genSubspace R L X`. -/
theorem genSubspace_le_succ (i : ℕ) : genSubspace R L X i ≤ genSubspace R L X (i + 1) := by
  rw [genSubspace_succ]; exact le_sup_left

/-- Monotonicity of `genSubspace R L X` in the iteration index. -/
theorem monotone_genSubspace : Monotone (genSubspace R L X) :=
  monotone_nat_of_le_succ genSubspace_le_succ

/-- Every stage `genSubspace R L X i` lies in `(LieSubalgebra.lieSpan R L X).toSubmodule`. -/
theorem genSubspace_le_lieSpan (i : ℕ) :
    genSubspace R L X i ≤ (LieSubalgebra.lieSpan R L X).toSubmodule := by
  induction i with
  | zero => rw [genSubspace_zero]; exact LieSubalgebra.submodule_span_le_lieSpan
  | succ i ih =>
    rw [genSubspace_succ]
    refine sup_le ih (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (LieSubalgebra.lieSpan R L X).lie_mem (ih hx) (ih hy)

/-- The supremum of `genSubspace R L X` over `ℕ` equals
`(LieSubalgebra.lieSpan R L X).toSubmodule`. -/
theorem iSup_genSubspace_eq_lieSpan :
    ⨆ i : ℕ, genSubspace R L X i = (LieSubalgebra.lieSpan R L X).toSubmodule := by
  refine le_antisymm (iSup_le genSubspace_le_lieSpan) ?_
  let S : Submodule R L := ⨆ i : ℕ, genSubspace R L X i
  have hdir : Directed (· ≤ ·) (genSubspace R L X) := monotone_genSubspace.directed_le
  let S' : LieSubalgebra R L :=
    { S with
      lie_mem' := fun hx hy ↦ by
        obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hx
        obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hy
        exact Submodule.mem_iSup_of_mem (max i j + 1) (Submodule.mem_sup_right
          (Submodule.subset_span ⟨_, monotone_genSubspace (le_max_left i j) hi, _,
            monotone_genSubspace (le_max_right i j) hj, rfl⟩)) }
  exact LieSubalgebra.lieSpan_le (K := S') |>.mpr fun x hx ↦
    Submodule.mem_iSup_of_mem (p := genSubspace R L X) 0 (subset_genSubspace_zero hx)

/-- Over a Noetherian `R`-Lie algebra, `genSubspace R L X` stabilizes at
`(LieSubalgebra.lieSpan R L X).toSubmodule` after finitely many steps. -/
theorem exists_genSubspace_eq_lieSpan [IsNoetherian R L] :
    ∃ n : ℕ, ∀ i ≥ n, genSubspace R L X i = (LieSubalgebra.lieSpan R L X).toSubmodule := by
  let f : ℕ →o Submodule R L := ⟨genSubspace R L X, monotone_genSubspace⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  refine ⟨n, fun i hi ↦ ?_⟩
  change f i = _; rw [← hn i hi]
  refine le_antisymm (genSubspace_le_lieSpan n) ?_
  have hstep : genSubspace R L X (n + 1) = genSubspace R L X n := (hn (n + 1) n.le_succ).symm
  let W' : LieSubalgebra R L :=
    { genSubspace R L X n with
      lie_mem' := fun hx hy ↦ by
        rw [← hstep, genSubspace_succ]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, hx, _, hy, rfl⟩) }
  exact LieSubalgebra.lieSpan_le (K := W') |>.mpr fun x hx ↦
    monotone_genSubspace (Nat.zero_le n) (subset_genSubspace_zero hx)

end GenSubspace

end LieSubalgebra

/-! ### 2. Lie algebra and endomorphism centralizers, and exponential commutativity -/

namespace LieAlgebra

section Centralizer

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The centralizer `{x ∈ g | ∀ y ∈ X, ⁅x, y⁆ = 0}` of a subset `X` in a Lie subalgebra `g`. -/
def centralizer (g : LieSubalgebra R L) (X : Set L) : LieSubalgebra R L where
  carrier := {x : L | x ∈ g ∧ ∀ y ∈ X, ⁅x, y⁆ = 0}
  zero_mem' := ⟨g.zero_mem, fun y _ ↦ zero_lie y⟩
  add_mem' {a b} ha hb :=
    ⟨g.add_mem ha.1 hb.1, fun y hy ↦ by rw [add_lie, ha.2 y hy, hb.2 y hy, add_zero]⟩
  smul_mem' r {a} ha :=
    ⟨g.smul_mem r ha.1, fun y hy ↦ by rw [smul_lie, ha.2 y hy, smul_zero]⟩
  lie_mem' {a b} ha hb := ⟨g.lie_mem ha.1 hb.1, fun y hy ↦ by
    rw [lie_lie, ha.2 y hy, hb.2 y hy, lie_zero, lie_zero, sub_zero]⟩

/-- Definitional carrier characterization of `LieAlgebra.centralizer`. -/
theorem centralizer_def (g : LieSubalgebra R L) (X : Set L) :
    (centralizer g X : Set L) = {x : L | x ∈ g ∧ ∀ y ∈ X, ⁅x, y⁆ = 0} := (rfl)

/-- Membership in `LieAlgebra.centralizer g X`. -/
@[simp, grind =] theorem mem_centralizer_iff (g : LieSubalgebra R L) (X : Set L) {x : L} :
    x ∈ centralizer g X ↔ x ∈ g ∧ ∀ y ∈ X, ⁅x, y⁆ = 0 := (Iff.rfl)

/-- `LieAlgebra.centralizer g X` is contained in `g`. -/
theorem centralizer_le (g : LieSubalgebra R L) (X : Set L) : centralizer g X ≤ g := fun _ h ↦ h.1

/-- `LieAlgebra.centralizer g` is antitone in the subset `X`. -/
theorem centralizer_antitone (g : LieSubalgebra R L) {X Y : Set L} (h : X ⊆ Y) :
    centralizer g Y ≤ centralizer g X := fun _ hx ↦ ⟨hx.1, fun y hy ↦ hx.2 y (h hy)⟩

/-- Every central element of `L` lies in `centralizer ⊤ X`. -/
theorem center_le_centralizer (X : Set L) :
    (center R L).toLieSubalgebra ≤ centralizer (⊤ : LieSubalgebra R L) X := fun z hz ↦
  ⟨LieSubalgebra.mem_top z, fun y _ ↦ by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L z).mp hz y, neg_zero]⟩

/-- The centralizer of `Set.univ` in `⊤` is the center of `L`. -/
@[simp] theorem centralizer_top_univ :
    centralizer (⊤ : LieSubalgebra R L) Set.univ = (center R L).toLieSubalgebra := by
  ext z
  simp only [mem_centralizer_iff, LieSubalgebra.mem_top, Set.mem_univ, forall_true_left, true_and,
    LieIdeal.mem_toLieSubalgebra, LieModule.mem_maxTrivSubmodule]
  exact ⟨fun h y ↦ by rw [← lie_skew, h y, neg_zero],
    fun h y ↦ by rw [← lie_skew, h y, neg_zero]⟩

/-- The centralizer of `lieSpan R L X` equals the centralizer of `X`. -/
@[simp] theorem centralizer_lieSpan (g : LieSubalgebra R L) (X : Set L) :
    centralizer g (LieSubalgebra.lieSpan R L X : Set L) = centralizer g X := by
  refine le_antisymm (centralizer_antitone g LieSubalgebra.subset_lieSpan) fun x hx ↦
    ⟨hx.1, fun y hy ↦ ?_⟩
  induction hy using LieSubalgebra.lieSpan_induction with
  | mem z hz => exact hx.2 z hz
  | zero => exact lie_zero x
  | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [lie_smul, ha, smul_zero]
  | lie _ _ _ _ ha hb => rw [leibniz_lie, ha, hb, zero_lie, lie_zero, add_zero]

end Centralizer

section EndCentralizer

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- The Lie subalgebra of `Module.End R V` centralizing a subset `S ⊆ Module.End R V`. -/
def endCentralizer (S : Set (Module.End R V)) : LieSubalgebra R (Module.End R V) :=
  centralizer (⊤ : LieSubalgebra R (Module.End R V)) S

/-- Definitional expansion of `LieAlgebra.endCentralizer`. -/
theorem endCentralizer_def (S : Set (Module.End R V)) :
    endCentralizer R V S = centralizer (⊤ : LieSubalgebra R (Module.End R V)) S := (rfl)

/-- Membership in `LieAlgebra.endCentralizer R V S`. -/
@[simp, grind =] theorem mem_endCentralizer_iff (S : Set (Module.End R V)) {T : Module.End R V} :
    T ∈ endCentralizer R V S ↔ ∀ A ∈ S, ⁅T, A⁆ = 0 := by simp [endCentralizer_def]

/-- Commutator characterization of `LieAlgebra.endCentralizer R V S`. -/
theorem mem_endCentralizer_iff_commute (S : Set (Module.End R V)) {T : Module.End R V} :
    T ∈ endCentralizer R V S ↔ ∀ A ∈ S, Commute T A := by
  simp only [mem_endCentralizer_iff, LieRing.of_associative_ring_bracket, sub_eq_zero, Commute,
    SemiconjBy]

variable {R V}

/-- `LieAlgebra.endCentralizer R V` is antitone in `S`. -/
theorem endCentralizer_antitone {S₁ S₂ : Set (Module.End R V)} (h : S₁ ⊆ S₂) :
    endCentralizer R V S₂ ≤ endCentralizer R V S₁ := centralizer_antitone ⊤ h

/-- The centralizer in `gl(V)` of `lieSpan R (Module.End R V) S` equals the centralizer of
`S`. -/
@[simp] theorem endCentralizer_lieSpan (S : Set (Module.End R V)) :
    endCentralizer R V (LieSubalgebra.lieSpan R (Module.End R V) S : Set (Module.End R V)) =
      endCentralizer R V S := centralizer_lieSpan ⊤ S

variable (R) (L : Type*) [LieRing L] [LieAlgebra R L]

/-- The commutant `C_{gl(L)}(ad_X)` in `Module.End R L` of the adjoint operators of `X ⊆ L`. -/
def adCommutant (X : Set L) : LieSubalgebra R (Module.End R L) :=
  endCentralizer R L (LieAlgebra.ad R L '' X)

/-- Definitional expansion of `LieAlgebra.adCommutant`. -/
theorem adCommutant_def (X : Set L) :
    adCommutant R L X = endCentralizer R L (LieAlgebra.ad R L '' X) := (rfl)

/-- Membership in `LieAlgebra.adCommutant R L X`. -/
@[simp, grind =] theorem mem_adCommutant_iff (X : Set L) {T : Module.End R L} :
    T ∈ adCommutant R L X ↔ ∀ x ∈ X, ⁅T, LieAlgebra.ad R L x⁆ = 0 := by simp [adCommutant_def]

/-- Commutator characterization of `LieAlgebra.adCommutant R L X`. -/
theorem mem_adCommutant_iff_commute (X : Set L) {T : Module.End R L} :
    T ∈ adCommutant R L X ↔ ∀ x ∈ X, Commute T (LieAlgebra.ad R L x) := by
  simp only [adCommutant_def, mem_endCentralizer_iff_commute, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

variable {R L}

/-- `LieAlgebra.adCommutant R L` is antitone in `X`. -/
theorem adCommutant_antitone {X Y : Set L} (h : X ⊆ Y) :
    adCommutant R L Y ≤ adCommutant R L X := endCentralizer_antitone (Set.image_mono h)

/-- The commutant of `ad` on `lieSpan R L X` equals the commutant of `ad` on `X`. -/
@[simp] theorem adCommutant_lieSpan (X : Set L) :
    adCommutant R L (LieSubalgebra.lieSpan R L X : Set L) = adCommutant R L X := by
  refine le_antisymm (adCommutant_antitone LieSubalgebra.subset_lieSpan) fun T hT ↦ ?_
  rw [mem_adCommutant_iff_commute] at hT ⊢
  intro x hx
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem z hz => exact hT z hz
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact ha.add_right hb
  | smul _ _ _ ha => rw [map_smul]; exact ha.smul_right _
  | lie _ _ _ _ ha hb =>
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    exact (ha.mul_right hb).sub_right (hb.mul_right ha)

end EndCentralizer

end LieAlgebra

section ExponentialCommute

section FiniteEndExp

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma coe_toContinuousLinearMap_end {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (f : Module.End ℝ W) (w : W) :
    (Module.End.toContinuousLinearMap W f) w = f w := rfl

private noncomputable def modelConjAlgEquiv {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (e : E ≃ₗ[ℝ] V) : Module.End ℝ E ≃ₐ[ℝ] (V →L[ℝ] V) :=
  AlgEquiv.ofLinearEquiv (e.conj.trans (Module.End.toContinuousLinearMap V).toLinearEquiv)
    (fun f g ↦ by ext x; simp [coe_toContinuousLinearMap_end, Module.End.mul_eq_comp])

/-- The canonical exponential `endExp A : Module.End ℝ E` of an endomorphism of a
finite-dimensional real vector space, computed via `NormedSpace.exp` in a normed coordinate
model. -/
noncomputable def LieAlgebra.endExp {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A : Module.End ℝ E) : Module.End ℝ E :=
  (Module.Free.chooseBasis ℝ E).equivFun.symm.conj
    ((NormedSpace.exp ((Module.End.toContinuousLinearMap
      (Module.Free.ChooseBasisIndex ℝ E → ℝ))
        ((Module.Free.chooseBasis ℝ E).equivFun.conj A))).toLinearMap)

/-- Definitional expression for `LieAlgebra.endExp`. -/
theorem LieAlgebra.endExp_def {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : Module.End ℝ E) :
    LieAlgebra.endExp A =
      (Module.Free.chooseBasis ℝ E).equivFun.symm.conj
        ((NormedSpace.exp ((Module.End.toContinuousLinearMap
          (Module.Free.ChooseBasisIndex ℝ E → ℝ))
            ((Module.Free.chooseBasis ℝ E).equivFun.conj A))).toLinearMap) := (rfl)

/-- For any linear equivalence `e : E ≃ₗ[ℝ] V` to a finite-dimensional real normed space `V`,
`LieAlgebra.endExp A` agrees with conjugating `NormedSpace.exp` on `V →L[ℝ] V`. -/
theorem LieAlgebra.endExp_eq_conj_exp {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (e : E ≃ₗ[ℝ] V) (A : Module.End ℝ E) :
    LieAlgebra.endExp A = e.symm.conj
      ((NormedSpace.exp ((Module.End.toContinuousLinearMap V) (e.conj A))).toLinearMap) := by
  let e₀ := (Module.Free.chooseBasis ℝ E).equivFun
  let V₀ := Module.Free.ChooseBasisIndex ℝ E → ℝ
  let ψA := (e₀.symm.trans e).toContinuousLinearEquiv.conjContinuousAlgEquiv
  let ψ : (V₀ →L[ℝ] V₀) →+* (V →L[ℝ] V) := ψA.toRingEquiv.toRingHom
  let _ : NormedAlgebra ℚ (V₀ →L[ℝ] V₀) := .restrictScalars ℚ ℝ _
  let _ : Algebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  have hmap :=
    NormedSpace.map_exp ψ ψA.continuous ((Module.End.toContinuousLinearMap V₀) (e₀.conj A))
  have harg : ψ ((Module.End.toContinuousLinearMap V₀) (e₀.conj A)) =
      (Module.End.toContinuousLinearMap V) (e.conj A) := by
    ext x
    change e (e₀.symm ((Module.End.toContinuousLinearMap V₀ (e₀.conj A)) (e₀ (e.symm x)))) =
      (Module.End.toContinuousLinearMap V (e.conj A)) x
    simp [coe_toContinuousLinearMap_end]
  rw [harg] at hmap
  have hval := congrArg (fun f : V →L[ℝ] V ↦ e.symm.conj f.toLinearMap) hmap
  refine Eq.trans ?_ hval
  ext x
  change e₀.symm (NormedSpace.exp ((Module.End.toContinuousLinearMap V₀) (e₀.conj A)) (e₀ x)) =
    e.symm (e (e₀.symm (NormedSpace.exp ((Module.End.toContinuousLinearMap V₀) (e₀.conj A))
      (e₀ (e.symm (e x))))))
  simp

/-- Two endomorphisms `A, B` of a finite-dimensional real vector space commute if and only if
`A` commutes with `LieAlgebra.endExp (t • B)` for all `t : ℝ`. -/
theorem LieAlgebra.commute_iff_forall_commute_endExp {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A B : Module.End ℝ E) :
    Commute A B ↔ ∀ t : ℝ, Commute A (LieAlgebra.endExp (t • B)) := by
  let φ := modelConjAlgEquiv (Module.Free.chooseBasis ℝ E).equivFun
  have hcomm (X Y : Module.End ℝ E) : Commute X Y ↔ Commute (φ X) (φ Y) :=
    ⟨fun h ↦ h.map φ, fun h ↦ by simpa using h.map φ.symm⟩
  have hφ_exp (X : Module.End ℝ E) : φ (LieAlgebra.endExp X) = NormedSpace.exp (φ X) := by
    ext v; simp [φ, modelConjAlgEquiv, LieAlgebra.endExp, coe_toContinuousLinearMap_end]
  rw [hcomm A B, ← TauCeti.forall_commute_exp_smul_iff]
  refine forall_congr' fun t ↦ ?_
  rw [hcomm A (LieAlgebra.endExp (t • B)), hφ_exp, map_smul]

/-- For a subspace `W` of a finite-dimensional real Lie algebra `k`, the adjoint commutant
`adCommutant ℝ k W` equals the endomorphism centralizer of `exp (ad W)`. -/
theorem LieAlgebra.adCommutant_eq_endCentralizer_exp {k : Type*} [LieRing k] [LieAlgebra ℝ k]
    [FiniteDimensional ℝ k] (W : Submodule ℝ k) :
    LieAlgebra.adCommutant ℝ k (W : Set k) =
      LieAlgebra.endCentralizer ℝ k
        ((fun x : k ↦ LieAlgebra.endExp (LieAlgebra.ad ℝ k x)) '' (W : Set k)) := by
  apply LieSubalgebra.ext; intro T
  rw [LieAlgebra.mem_adCommutant_iff_commute, LieAlgebra.mem_endCentralizer_iff_commute]
  refine ⟨fun hT _ hx ↦ ?_, fun hT y hy ↦ ?_⟩
  · rcases hx with ⟨x, hx, rfl⟩
    simpa using (LieAlgebra.commute_iff_forall_commute_endExp T (LieAlgebra.ad ℝ k x)).mp
      (hT x hx) 1
  · refine (LieAlgebra.commute_iff_forall_commute_endExp T (LieAlgebra.ad ℝ k y)).mpr fun t ↦ ?_
    simpa only [map_smul] using hT _ ⟨t • y, W.smul_mem t hy, rfl⟩

end FiniteEndExp

end ExponentialCommute

/-! ### 3. Radicals, double orthogonal complements, and semidefinite splittings -/

/-- The center of any Lie algebra is contained in the radical of its Killing form. -/
theorem LieIdeal.center_le_killingCompl_top (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : LieAlgebra.center R L ≤ LieIdeal.killingCompl R L ⊤ := by
  intro z hz; rw [LieIdeal.mem_killingCompl]; intro y _
  have had : LieAlgebra.ad R L z = 0 := by
    ext w; rw [LieAlgebra.ad_apply, ← lie_skew,
      (LieModule.mem_maxTrivSubmodule R L L z).mp hz w, neg_zero, LinearMap.zero_apply]
  rw [LieModule.traceForm_comm, killingForm_apply_apply, had, LinearMap.zero_comp, map_zero]

namespace LinearMap.BilinForm

section OrthogonalAndSemidefinite

/-- For a symmetric bilinear form `B` on a finite-dimensional space `V` with `V = V^⊥ ⊕ Vbar`,
every subspace `W ≤ V` satisfies `(Vbar ⊓ W^⊥)^⊥ = V^⊥ ⊔ W`. -/
theorem orthogonal_inf_orthogonal_of_isCompl {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : LinearMap.BilinForm F V} (hB : B.IsSymm)
    {Vbar : Subspace F V} (hV : IsCompl (B.orthogonal ⊤) Vbar) (W : Subspace F V) :
    B.orthogonal (Vbar ⊓ B.orthogonal W) = B.orthogonal ⊤ ⊔ W := by
  have hrefl : B.IsRefl := hB.isRefl
  refine (Submodule.eq_of_le_of_finrank_eq (sup_le (B.orthogonal_le le_top)
    ((B.le_orthogonal_orthogonal hrefl).trans (B.orthogonal_le inf_le_right))) ?_).symm
  have hsup_top : Vbar ⊔ B.orthogonal W = ⊤ := by
    rw [eq_top_iff, ← hV.sup_eq_top]
    exact sup_le ((B.orthogonal_le (le_top : W ≤ ⊤)).trans le_sup_right) le_sup_left
  have h1 := B.finrank_add_finrank_orthogonal hrefl (Vbar ⊓ B.orthogonal W)
  have hdisj : (Vbar ⊓ B.orthogonal W) ⊓ B.orthogonal ⊤ = ⊥ :=
    eq_bot_iff.mpr fun x ⟨⟨hxV, _⟩, hxT⟩ ↦ hV.disjoint.le_bot ⟨hxT, hxV⟩
  rw [hdisj, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq Vbar (B.orthogonal W)
  rw [hsup_top, finrank_top] at h2
  have h3 := Submodule.finrank_add_eq_of_isCompl hV
  have h4 := B.finrank_add_finrank_orthogonal hrefl W
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal ⊤) W
  rw [inf_comm] at h5; omega

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For a symmetric semidefinite real bilinear form `B`, a subspace `W` is disjoint from `W^⊥`
if and only if `W` is disjoint from the radical `V^⊥`. -/
theorem disjoint_orthogonal_iff_disjoint_orthogonal_top {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) (hsemi : (∀ x : V, 0 ≤ B x x) ∨ (∀ x : V, B x x ≤ 0)) (W : Subspace ℝ V) :
    Disjoint W (B.orthogonal W) ↔ Disjoint (B.orthogonal ⊤) W := by
  refine ⟨fun h ↦ (h.mono_right (B.orthogonal_le le_top)).symm, fun h ↦ ?_⟩
  rw [Submodule.disjoint_def]; intro x hxW hxWO
  have hxx : B x x = 0 := (mem_orthogonal_iff.mp hxWO) x hxW
  have hrad : x ∈ B.orthogonal ⊤ := by
    rw [mem_orthogonal_iff]; intro y _
    rcases hsemi with hpos | hneg
    · have hsq : B y x ^ 2 ≤ 0 := by
        simpa [hxx, hB.eq x y] using B.apply_sq_le_of_symm hpos (isSymm_iff.mp hB) x y
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    · have hpos' : ∀ z : V, 0 ≤ (-B) z z := fun z ↦ neg_nonneg.mpr (hneg z)
      have hsq : (-B) y x ^ 2 ≤ 0 := by
        simpa [hxx, hB.eq x y] using (-B).apply_sq_le_of_symm hpos' (isSymm_iff.mp hB.neg) x y
      exact neg_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  exact h.le_bot ⟨hrad, hxW⟩

/-- For a symmetric semidefinite bilinear form `B` on a finite-dimensional real vector space `V`,
`V = W ⊕ W^⊥` if and only if `V^⊥ ∩ W = 0`. -/
theorem isCompl_orthogonal_iff_disjoint_orthogonal_top [FiniteDimensional ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hsemi : (∀ x : V, 0 ≤ B x x) ∨ (∀ x : V, B x x ≤ 0)) (W : Subspace ℝ V) :
    IsCompl W (B.orthogonal W) ↔ Disjoint (B.orthogonal ⊤) W := by
  rw [B.isCompl_orthogonal_iff_disjoint hB.isRefl]
  exact disjoint_orthogonal_iff_disjoint_orthogonal_top hB hsemi W

end OrthogonalAndSemidefinite

end LinearMap.BilinForm

/-! ### 4. Compact Lie algebras and Bourbaki's characterization -/

namespace LieAlgebra

/-- A real Lie algebra `L` is **compact** if it is finite-dimensional and admits a symmetric,
positive-definite, `ad`-invariant bilinear form. -/
class IsCompact (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop where
  finiteDimensional : FiniteDimensional ℝ L
  exists_posDef_lieInvariant :
    ∃ B : LinearMap.BilinForm ℝ L, B.IsSymm ∧ B.toQuadraticMap.PosDef ∧ B.lieInvariant L

attribute [instance 100] IsCompact.finiteDimensional

section CompactBasic

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Every compact Lie algebra is reductive (its solvable radical equals its center). -/
instance (priority := 100) IsCompact.instHasCentralRadical [IsCompact L] :
    HasCentralRadical ℝ L := by
  obtain ⟨B, hsymm, hpos, hinv⟩ := IsCompact.exists_posDef_lieInvariant (L := L)
  exact LinearMap.BilinForm.hasCentralRadical_of_anisotropic B hsymm.isRefl hpos.anisotropic hinv

/-- Every Lie subalgebra of a compact Lie algebra is compact. -/
instance IsCompact.subalgebra [IsCompact L] (g : LieSubalgebra ℝ L) : IsCompact g where
  finiteDimensional := Module.Finite.of_injective g.incl.toLinearMap Subtype.val_injective
  exists_posDef_lieInvariant := by
    obtain ⟨B, hsymm, hpos, hinv⟩ := IsCompact.exists_posDef_lieInvariant (L := L)
    have hpos' := (LinearMap.BilinForm.posDef_toQuadraticMap_iff B).mp hpos
    refine ⟨B.compl₁₂ g.incl.toLinearMap g.incl.toLinearMap, hsymm.compl₁₂ _, ?_,
      hinv.compl₁₂ g.incl⟩
    rw [LinearMap.BilinForm.posDef_toQuadraticMap_iff]
    exact fun x hx ↦ hpos' (g.incl x) fun h ↦ hx (Subtype.ext h)

/-- Compactness transfers along a Lie algebra equivalence over `ℝ`. -/
theorem isCompact_of_equiv {L' : Type*} [LieRing L'] [LieAlgebra ℝ L']
    [IsCompact L] (e : L ≃ₗ⁅ℝ⁆ L') : IsCompact L' where
  finiteDimensional := e.toLinearEquiv.finiteDimensional
  exists_posDef_lieInvariant := by
    obtain ⟨B, hsymm, hpos, hinv⟩ := IsCompact.exists_posDef_lieInvariant (L := L)
    have hpos' := (LinearMap.BilinForm.posDef_toQuadraticMap_iff B).mp hpos
    refine ⟨B.compl₁₂ e.symm.toLieHom.toLinearMap e.symm.toLieHom.toLinearMap,
      hsymm.compl₁₂ _, ?_, hinv.compl₁₂ e.symm.toLieHom⟩
    rw [LinearMap.BilinForm.posDef_toQuadraticMap_iff]
    exact fun x hx ↦ hpos' (e.symm x) fun h ↦ hx (e.symm.injective (h.trans (map_zero _).symm))

/-- The Killing form of a compact Lie algebra is negative semidefinite on the diagonal. -/
theorem IsCompact.killingForm_self_nonpos [IsCompact L] (x : L) : killingForm ℝ L x x ≤ 0 := by
  obtain ⟨B, hsymm, hpos, hinv⟩ := IsCompact.exists_posDef_lieInvariant (L := L)
  exact LinearMap.BilinForm.killingForm_self_nonpos_of_posDef B hsymm hpos hinv x

/-- **Bourbaki's characterization `(1) ↔ (3)`**: a finite-dimensional real Lie algebra `L` is
compact if and only if it is reductive (`HasCentralRadical ℝ L`) and its Killing form is
negative semidefinite (`∀ x, killingForm ℝ L x x ≤ 0`). -/
theorem isCompact_iff_hasCentralRadical_and_killingForm_nonpos [FiniteDimensional ℝ L] :
    IsCompact L ↔ HasCentralRadical ℝ L ∧ ∀ x : L, killingForm ℝ L x x ≤ 0 := by
  refine ⟨fun _ ↦ ⟨inferInstance, IsCompact.killingForm_self_nonpos⟩, fun ⟨_, hκ⟩ ↦ ?_⟩
  refine ⟨inferInstance, ?_⟩
  let D := derivedSeries ℝ L 1; let Z := center ℝ L
  let πD := reductiveProjDerived ℝ L; let πZ := reductiveProjCenter ℝ L
  let BD : LinearMap.BilinForm ℝ D := -(killingForm ℝ D)
  have hBD_symm : BD.IsSymm :=
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm ℝ D D)).neg
  have hBD_nonneg : ∀ d : D, 0 ≤ BD d d := fun d ↦ by
    change -(killingForm ℝ D d d) ≥ 0; rw [LieIdeal.killingForm_eq]
    exact neg_nonneg.mpr (hκ (d : L))
  have hBD_nd : BD.Nondegenerate := by
    have _ : IsKilling ℝ D := TauCeti.isKilling_derivedSeries
    exact TauCeti.BilinForm.nondegenerate_neg_iff.mpr (IsKilling.killingForm_nondegenerate ℝ D)
  have hBD_pos : BD.toQuadraticMap.PosDef := by
    rw [LinearMap.BilinForm.posDef_toQuadraticMap_iff]
    refine fun d hd ↦ lt_of_le_of_ne (hBD_nonneg d) fun h0 ↦ hd (hBD_nd.2 d fun y ↦ ?_)
    have hsq := BD.apply_sq_le_of_symm hBD_nonneg (LinearMap.BilinForm.isSymm_iff.mp hBD_symm) d y
    rw [← h0, zero_mul] at hsq
    exact hBD_symm.eq d y ▸ sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hBD_inv : BD.lieInvariant D := fun x y z ↦ by
    change -(killingForm ℝ D ⁅x, y⁆ z) = -(-(killingForm ℝ D y ⁅x, z⁆))
    rw [LieModule.traceForm_lieInvariant ℝ D D x y z]
  let bZ := Module.Free.chooseBasis ℝ Z
  let BZ : LinearMap.BilinForm ℝ Z := LinearMap.mk₂ ℝ
    (fun z₁ z₂ : Z ↦ ∑ i, bZ.equivFun z₁ i * bZ.equivFun z₂ i)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_left_comm, Finset.mul_sum])
  have hBZ_symm : BZ.IsSymm := ⟨fun z₁ z₂ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
  have hBZ_pos : BZ.toQuadraticMap.PosDef := by
    rw [LinearMap.BilinForm.posDef_toQuadraticMap_iff]
    intro z hz
    have hne : bZ.equivFun z ≠ 0 := fun h ↦ hz (bZ.equivFun.injective (h.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  let B : LinearMap.BilinForm ℝ L :=
    BD.compl₁₂ πD.toLinearMap πD.toLinearMap + BZ.compl₁₂ πZ.toLinearMap πZ.toLinearMap
  have hB_apply (x y : L) : B x y = BD (πD x) (πD y) + BZ (πZ x) (πZ y) := rfl
  refine ⟨B, ⟨fun x y ↦ by rw [hB_apply, hB_apply, hBD_symm.eq, hBZ_symm.eq]⟩, ?_, ?_⟩
  · rw [LinearMap.BilinForm.posDef_toQuadraticMap_iff]
    intro x hx; rw [hB_apply]
    by_cases hd : πD x = 0
    · have hz : πZ x ≠ 0 := fun hz ↦ hx <| by
        rw [← add_reductiveProjDerived_reductiveProjCenter ℝ L x, hd, hz]; simp
      exact add_pos_of_nonneg_of_pos (hBD_pos.nonneg _) (hBZ_pos _ hz)
    · exact add_pos_of_pos_of_nonneg (hBD_pos _ hd) (hBZ_pos.nonneg _)
  · intro x y z; rw [hB_apply, hB_apply]
    have hZ_abel : ∀ a b : Z, ⁅a, b⁆ = 0 := fun a b ↦
      Subtype.ext ((LieModule.mem_maxTrivSubmodule ℝ L L (b : L)).mp b.property (a : L))
    simp only [LieHom.map_lie, hZ_abel, map_zero, LinearMap.zero_apply, add_zero]
    rw [hBD_inv (πD x) (πD y) (πD z)]

end CompactBasic

/-- In a finite-dimensional reductive Lie algebra over a field of characteristic zero,
`((L' ∩ C_L(X)^⊥_κ)^⊥_κ) = C_L(X)` for any subset `X ⊆ L`. -/
theorem orthogonal_derivedSeries_inf_orthogonal_centralizer {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L] (X : Set L) :
    (killingForm K L).orthogonal ((derivedSeries K L 1).toSubmodule ⊓
      (killingForm K L).orthogonal (centralizer (⊤ : LieSubalgebra K L) X).toSubmodule) =
      (centralizer (⊤ : LieSubalgebra K L) X).toSubmodule := by
  have hsymm := LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L L)
  have hcompl : IsCompl ((killingForm K L).orthogonal ⊤) (derivedSeries K L 1).toSubmodule := by
    rw [← LieSubmodule.top_toSubmodule (R := K) (L := L) (M := L),
      ← LieIdeal.toSubmodule_killingCompl, TauCeti.killingCompl_top_eq_center K L]
    exact LieSubmodule.isCompl_toSubmodule.mpr (TauCeti.isCompl_center_derivedSeries K L)
  rw [LinearMap.BilinForm.orthogonal_inf_orthogonal_of_isCompl hsymm hcompl,
    ← LieSubmodule.top_toSubmodule (R := K) (L := L) (M := L),
    ← LieIdeal.toSubmodule_killingCompl, TauCeti.killingCompl_top_eq_center K L]
  exact sup_eq_right.mpr (center_le_centralizer X)

/-- For a compact Lie algebra `k` and any subset `X ⊆ k`,
`k = C_k(X) ⊕ (k' ∩ C_k(X)^⊥_κ)`. -/
theorem isCompl_centralizer_inf_orthogonal_derivedSeries (k : Type*) [LieRing k] [LieAlgebra ℝ k]
    [IsCompact k] (X : Set k) :
    IsCompl (centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule
      ((derivedSeries ℝ k 1).toSubmodule ⊓
        (killingForm ℝ k).orthogonal (centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule) := by
  let W : Submodule ℝ k := (derivedSeries ℝ k 1).toSubmodule ⊓
    (killingForm ℝ k).orthogonal (centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule
  have hdisj : Disjoint ((killingForm ℝ k).orthogonal ⊤) W := by
    rw [← LieSubmodule.top_toSubmodule (R := ℝ) (L := k) (M := k),
      ← LieIdeal.toSubmodule_killingCompl, TauCeti.killingCompl_top_eq_center ℝ k]
    exact (LieSubmodule.isCompl_toSubmodule.mpr
      (TauCeti.isCompl_center_derivedSeries ℝ k)).disjoint.mono_right inf_le_left
  have hcomplW := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint_orthogonal_top
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm ℝ k k))
    (Or.inr IsCompact.killingForm_self_nonpos) W).mpr hdisj
  rw [orthogonal_derivedSeries_inf_orthogonal_centralizer X] at hcomplW
  exact hcomplW.symm

end LieAlgebra

namespace LieAlgebra.Unitary

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Any real Lie subalgebra of `u(N)` is compact. -/
theorem isCompact_of_le_u {g : LieSubalgebra ℝ (Matrix N N ℂ)} (hg : g ≤ u N) :
    LieAlgebra.IsCompact g where
  finiteDimensional := instFiniteDimensionalSubalgebra g
  exists_posDef_lieInvariant :=
    ⟨traceFormOfLeU hg, traceFormOfLeU_symm hg, traceFormOfLeU_posDef hg,
      traceBilinForm_lieInvariant_of_le_u hg⟩

/-- `u(N)` is a compact real Lie algebra. -/
instance instIsCompactU : LieAlgebra.IsCompact (u N) := isCompact_of_le_u le_rfl

/-- `su(N)` is a compact real Lie algebra. -/
instance instIsCompactSu : LieAlgebra.IsCompact (su N) := isCompact_of_le_u (su_le_u N)

end LieAlgebra.Unitary

/-! ### 5. Perfect subalgebras in the derived ideal -/

namespace LieAlgebra

/-- Every perfect Lie subalgebra `p` of a Lie algebra `L` is contained in the derived ideal
`L' = derivedSeries R L 1`. -/
theorem perfect_le_derivedSeries_one {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (p : LieSubalgebra R L) (hp : derivedSeries R p 1 = ⊤) :
    p ≤ (derivedSeries R L 1).toLieSubalgebra := by
  intro x hx
  have hmem : (⟨x, hx⟩ : p) ∈ (derivedSeries R p 1).toSubmodule := hp ▸ LieSubmodule.mem_top _
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq] at hmem
  have hx' : x ∈ (Submodule.span R {⁅a, b⁆ | (a : p) (b : p)}).map p.incl.toLinearMap :=
    ⟨⟨x, hx⟩, hmem, rfl⟩
  rw [Submodule.map_span] at hx'
  refine (Submodule.span_le.mpr ?_) hx'
  rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

end LieAlgebra

namespace LieAlgebra.Unitary

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The derived ideal of `u(N)` is contained in `su(N)`. -/
theorem derivedSeries_one_u_le_su {N : Type*} [Fintype N] [DecidableEq N] :
    (LieAlgebra.derivedSeries ℝ (u N) 1).toSubmodule.map (u N).incl.toLinearMap ≤
      (su N).toSubmodule := by
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
    Submodule.map_span_le]
  rintro _ ⟨a, b, rfl⟩
  exact bracket_mem_su_of_mem_u a.property b.property

/-- Every perfect real Lie subalgebra of `u(N)` is contained in `su(N)`. -/
theorem le_su_of_le_u_of_perfect {N : Type*} [Fintype N] [DecidableEq N]
    {p : LieSubalgebra ℝ (Matrix N N ℂ)} (hp_le : p ≤ u N)
    (hp : LieAlgebra.derivedSeries ℝ p 1 = ⊤) : p ≤ su N := by
  let e := LieSubalgebra.equivOfLe hp_le
  have hp' : LieAlgebra.derivedSeries ℝ (p.ofLe hp_le) 1 = ⊤ := by
    have hmap := LieIdeal.derivedSeries_map_eq (f := e.toLieHom) 1 e.surjective
    rw [hp, ← LieHom.idealRange_eq_map,
      e.toLieHom.idealRange_eq_top_of_surjective e.surjective] at hmap
    exact hmap.symm
  intro x hx
  exact derivedSeries_one_u_le_su ⟨⟨x, hp_le hx⟩,
    LieAlgebra.perfect_le_derivedSeries_one (p.ofLe hp_le) hp'
      ((LieSubalgebra.mem_ofLe hp_le ⟨x, hp_le hx⟩).mpr hx), rfl⟩

/-! ### 6. Concrete `[Nontrivial]` positive and negative witnesses -/

/-- `u (Fin 2)` is non-abelian. -/
theorem not_isLieAbelian_u_fin_two : ¬IsLieAbelian (u (Fin 2)) := fun h ↦
  bracket_diagI_offDiagReal_ne_zero (congrArg Subtype.val (h.trivial
    ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩ ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩))

/-- `{diagI, offDiagReal}` generates all of `su (Fin 2)`. -/
theorem lieSpan_diagI_offDiagReal_eq_top_su :
    LieSubalgebra.lieSpan ℝ (su (Fin 2))
      {⟨diagI, diagI_mem_su⟩, ⟨offDiagReal, offDiagReal_mem_su⟩} = ⊤ := by
  let x : su (Fin 2) := ⟨diagI, diagI_mem_su⟩
  let y : su (Fin 2) := ⟨offDiagReal, offDiagReal_mem_su⟩
  let S := LieSubalgebra.lieSpan ℝ (su (Fin 2)) {x, y}
  have hx : x ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hy : y ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  refine top_unique fun A _ ↦ ?_
  let a : ℝ := ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im
  let b : ℝ := ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re
  let c : ℝ := ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im
  have hmem : a • x + b • y + (c / 2) • ⁅x, y⁆ ∈ S :=
    S.add_mem (S.add_mem (S.smul_mem a hx) (S.smul_mem b hy)) (S.smul_mem (c / 2) (S.lie_mem hx hy))
  have heq : A = a • x + b • y + (c / 2) • ⁅x, y⁆ := by
    have hre00 := diag_re_eq_zero_of_mem_u (su_le_u (Fin 2) A.property) 0
    have h11 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      eq_neg_of_add_eq_zero_right (by
        simpa [Matrix.trace, Fin.sum_univ_two] using trace_eq_zero_of_mem_su A.property)
    have h10 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) :=
      neg_eq_iff_eq_neg.mp (mem_u_iff_entry.mp (su_le_u (Fin 2) A.property) 1 0).symm
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [x, y, a, b, c, h11, h10, hre00, LieRing.of_associative_ring_bracket,
        Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
  rwa [heq]

/-- `{centralUnit (Fin 2), diagI, offDiagReal}` generates all of `u (Fin 2)`. -/
theorem lieSpan_centralUnit_diagI_offDiagReal_eq_top_u :
    LieSubalgebra.lieSpan ℝ (u (Fin 2))
      {centralUnit (Fin 2), ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩,
        ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩} = ⊤ := by
  let z := centralUnit (Fin 2)
  let x : u (Fin 2) := ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩
  let y : u (Fin 2) := ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩
  let S := LieSubalgebra.lieSpan ℝ (u (Fin 2)) {z, x, y}
  let ι : su (Fin 2) →ₗ⁅ℝ⁆ u (Fin 2) := LieSubalgebra.inclusion (su_le_u (Fin 2))
  have hsu : (⊤ : LieSubalgebra ℝ (su (Fin 2))).map ι ≤ S := by
    rw [← lieSpan_diagI_offDiagReal_eq_top_su, LieSubalgebra.map_lieSpan, LieSubalgebra.lieSpan_le]
    rintro _ ⟨w, (rfl | rfl), rfl⟩
    · exact LieSubalgebra.subset_lieSpan (Or.inr (Or.inl rfl))
    · exact LieSubalgebra.subset_lieSpan (Or.inr (Or.inr rfl))
  refine top_unique fun A _ ↦ ?_
  let A₀ : su (Fin 2) :=
      ⟨tracelessProj (A : Matrix (Fin 2) (Fin 2) ℂ), tracelessProj_mem_su A.property⟩
  let r : ℝ := (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)).im / 2
  have hsplit : A = ι A₀ + r • z := by
    apply Subtype.ext
    have htr := trace_eq_im_mul_I_of_mem_u A.property
    rw [show (A : Matrix (Fin 2) (Fin 2) ℂ) = tracelessProj (A : Matrix (Fin 2) (Fin 2) ℂ) +
      (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ) / (Fintype.card (Fin 2) : ℂ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) from (tracelessProj_add_scalar _).symm]
    congr 1; change _ = (r • (z : Matrix (Fin 2) (Fin 2) ℂ))
    rw [coe_centralUnit, ← smul_assoc, Complex.real_smul, htr, Fintype.card_fin]
    congr 1; simp only [r]; push_cast; ring
  rw [hsplit]
  exact S.add_mem (hsu ⟨A₀, LieSubalgebra.mem_top A₀, rfl⟩)
    (S.smul_mem r (LieSubalgebra.subset_lieSpan (by simp)))

private lemma center_u_fin_two_eq_span :
    (LieAlgebra.center ℝ (u (Fin 2))).toSubmodule = Submodule.span ℝ {centralUnit (Fin 2)} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (by simpa using centralUnit_mem_center))
  intro M hM
  have hcomm (Y : u (Fin 2)) : (M : Matrix (Fin 2) (Fin 2) ℂ) * Y =
      (Y : Matrix (Fin 2) (Fin 2) ℂ) * M := by
    have h0 := congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ℝ (u (Fin 2)) (u (Fin 2)) M).mp
      hM Y)
    change (Y : Matrix (Fin 2) (Fin 2) ℂ) * M - M * Y = 0 at h0; exact (sub_eq_zero.mp h0).symm
  have h01_eq := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1)
    (hcomm ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, diagI_apply] at h01_eq
  have h01 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    have hmul : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (2 * Complex.I) = 0 := by
      have h' : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (-Complex.I) =
          Complex.I * (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by simpa using h01_eq
      linear_combination -h'
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have h10 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have h := mem_u_iff_entry.mp M.property 1 0; rw [h01, star_zero, eq_comm, neg_eq_zero] at h;
        exact h
  have h11 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    have h' := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1)
      (hcomm ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, offDiagReal_apply] at h'; simpa using h'.symm
  have hre00 := diag_re_eq_zero_of_mem_u M.property 0
  have hMeq : M = (((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im : ℝ) • centralUnit (Fin 2) := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [h01, h10, h11, hre00, Complex.real_smul]
  exact hMeq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The center of `u (Fin 2)` has real dimension `1`. -/
theorem finrank_center_u_fin_two : Module.finrank ℝ (LieAlgebra.center ℝ (u (Fin 2))) = 1 := by
  change Module.finrank ℝ (LieAlgebra.center ℝ (u (Fin 2))).toSubmodule = 1
  rw [center_u_fin_two_eq_span, finrank_span_singleton (centralUnit_ne_zero (N := Fin 2))]

end LieAlgebra.Unitary

namespace LieAlgebra

/-- The two-dimensional nonabelian real Lie algebra `TauCeti.LieAlgebra.AffineLine ℝ` is not
compact. -/
theorem not_isCompact_affineLine_real :
    ¬ IsCompact (TauCeti.LieAlgebra.AffineLine ℝ) := by
  intro hc
  obtain ⟨B, hsymm, hpos, hinv⟩ := hc.exists_posDef_lieInvariant
  have hlie := hinv (TauCeti.LieAlgebra.AffineLine.dilation ℝ)
    (TauCeti.LieAlgebra.AffineLine.translation ℝ)
    (TauCeti.LieAlgebra.AffineLine.translation ℝ)
  rw [TauCeti.LieAlgebra.AffineLine.lie_dilation_translation, hsymm.eq] at hlie
  have h0 : B (TauCeti.LieAlgebra.AffineLine.translation ℝ)
      (TauCeti.LieAlgebra.AffineLine.translation ℝ) = 0 := by linarith
  exact (hpos (TauCeti.LieAlgebra.AffineLine.translation ℝ)
    (TauCeti.LieAlgebra.AffineLine.translation_ne_zero ℝ)).ne' h0

end LieAlgebra
