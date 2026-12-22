module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssociative.RotaBaxter.PreLieModule
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Alternating.Basic

import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# Dzhumadil'daev Pre-Lie Cohomology

This module constructs the Dzhumadil'daev pre-Lie cochain complex (`preLieCochain`, `dPreLie`,
`cochainComplex`, `cohomology`) of a left pre-Lie algebra `A` with coefficients in a left pre-Lie
bimodule `(theta, vartheta)` (`IsLeftPreLieModule`) over any commutative ring `R`.

To prove alternation and `dPreLie ∘ dPreLie = 0` (`dPreLie_dPreLie`) conceptually without
characteristic assumptions, we embed the pre-Lie complex into the Chevalley–Eilenberg complex of
the semidirect Lie algebra `A ⋉ A` acting on `W × W` and invoke
`TauCeti.LieModule.Cohomology.d_d`. We also provide concrete `[Nontrivial R]` separation
witnesses showing nontrivial differentials and nontrivial cohomology using the genuinely
non-associative left pre-Lie algebra `LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)`.

## Main declarations

- `LeftPreLieAlgebra.preLieCochain`, `LeftPreLieAlgebra.dPreLie`,
  `LeftPreLieAlgebra.dPreLie_zero`, `LeftPreLieAlgebra.dPreLie_one_apply`,
  `LeftPreLieAlgebra.dPreLie_succ_apply`, `LeftPreLieAlgebra.dPreLie_dPreLie`,
  `LeftPreLieAlgebra.dPreLie_comp_dPreLie`, `LeftPreLieAlgebra.cochainComplex`,
  `LeftPreLieAlgebra.cohomology`, `LeftPreLieAlgebra.nontrivial_cohomology_of_exists`:
  Dzhumadil'daev pre-Lie cochain complex and cohomology.
- `LeftPreLieAlgebra.nonAssocWitness_not_isAssociative`,
  `LeftPreLieAlgebra.nonAssocWitness_dPreLie_one_ne_zero`,
  `LeftPreLieAlgebra.nonAssocWitness_nontrivial_cohomology_one`,
  `LeftPreLieAlgebra.nonAssocWitness_nontrivial_cohomology_two`: `[Nontrivial R]` witnesses on a
  non-associative left pre-Lie algebra.

## References

* Jun Jiang, Yunhe Sheng, *Representations and cohomologies of relative Rota-Baxter Lie algebras
  and applications*, arXiv:2108.08294 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LeftPreLieAlgebra

attribute [local instance 50] LeftPreLieRing.instLieAdmissibleRing
  LeftPreLieAlgebra.instLieAdmissibleAlgebra

/-! ### 1. Dzhumadil'daev Pre-Lie Cochain Modules -/

section Cochains

/-- Degree-`n` Dzhumadil'daev pre-Lie cochains of `A` with values in `W`: `0` in degree `0`
(modeled as `Fin 0 → (A →ₗ[R] W)`), and `A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)` in degree `n + 1`. -/
abbrev preLieCochain (R A W : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid W] [Module R W] : ℕ → Type _
  | 0 => Fin 0 → (A →ₗ[R] W)
  | n + 1 => A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)

/-- Additive commutative group structure on `preLieCochain R A W n`. -/
instance (priority := 100) instAddCommGroupPreLieCochain (R A W : Type*) [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommGroup W] [Module R W] :
    ∀ n : ℕ, AddCommGroup (preLieCochain R A W n)
  | 0 => Pi.addCommGroup
  | _ + 1 => AlternatingMap.instAddCommGroup

/-- `R`-module structure on `preLieCochain R A W n`. -/
instance (priority := 100) instModulePreLieCochain (R A W : Type*) [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommGroup W] [Module R W] :
    ∀ n : ℕ, Module R (preLieCochain R A W n)
  | 0 => Pi.module _ _ _
  | _ + 1 => AlternatingMap.instModule

end Cochains

/-! ### 2. Semidirect Chevalley–Eilenberg Embedding -/

section Embedding

/-- Semidirect product Lie algebra `A ⋉ A` associated to a left pre-Lie algebra `A`. -/
@[ext]
private structure SemiDirectPreLie (A : Type*) where
  fst : A
  snd : A

namespace SemiDirectPreLie

section RingOps

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

private instance : Zero (SemiDirectPreLie A) := ⟨⟨0, 0⟩⟩

private instance : Add (SemiDirectPreLie A) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

private instance : Neg (SemiDirectPreLie A) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

private instance : Sub (SemiDirectPreLie A) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

private instance : SMul ℕ (SemiDirectPreLie A) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

private instance : SMul ℤ (SemiDirectPreLie A) := ⟨fun z x ↦ ⟨z • x.fst, z • x.snd⟩⟩

private instance : SMul R (SemiDirectPreLie A) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

private instance : Bracket (SemiDirectPreLie A) (SemiDirectPreLie A) :=
  ⟨fun x y ↦ ⟨⁅x.fst, y.fst⁆, x.fst * y.snd - y.fst * x.snd⟩⟩

@[simp] private theorem zero_fst : (0 : SemiDirectPreLie A).fst = 0 := rfl

@[simp] private theorem zero_snd : (0 : SemiDirectPreLie A).snd = 0 := rfl

@[simp] private theorem add_fst (x y : SemiDirectPreLie A) : (x + y).fst = x.fst + y.fst := rfl

@[simp] private theorem add_snd (x y : SemiDirectPreLie A) : (x + y).snd = x.snd + y.snd := rfl

@[simp] private theorem neg_fst (x : SemiDirectPreLie A) : (-x).fst = -x.fst := rfl

@[simp] private theorem neg_snd (x : SemiDirectPreLie A) : (-x).snd = -x.snd := rfl

@[simp] private theorem zsmul_fst (z : ℤ) (x : SemiDirectPreLie A) :
    (z • x).fst = z • x.fst := rfl

@[simp] private theorem zsmul_snd (z : ℤ) (x : SemiDirectPreLie A) :
    (z • x).snd = z • x.snd := rfl

@[simp] private theorem smul_fst (r : R) (x : SemiDirectPreLie A) : (r • x).fst = r • x.fst := rfl

@[simp] private theorem smul_snd (r : R) (x : SemiDirectPreLie A) : (r • x).snd = r • x.snd := rfl

@[simp] private theorem lie_fst (x y : SemiDirectPreLie A) : ⁅x, y⁆.fst = ⁅x.fst, y.fst⁆ := rfl

@[simp] private theorem lie_snd (x y : SemiDirectPreLie A) :
    ⁅x, y⁆.snd = x.fst * y.snd - y.fst * x.snd := rfl

private instance : AddCommGroup (SemiDirectPreLie A) where
  add_assoc _ _ _ := by ext <;> exact _root_.add_assoc _ _ _
  zero_add _ := by ext <;> exact _root_.zero_add _
  add_zero _ := by ext <;> exact _root_.add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' _ _ := by ext <;> simp [add_smul]
  zsmul_neg' _ _ := by ext <;> simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel _ := by ext <;> exact _root_.neg_add_cancel _
  add_comm _ _ := by ext <;> exact _root_.add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact _root_.sub_eq_add_neg _ _

private instance : Module R (SemiDirectPreLie A) where
  one_smul _ := by ext <;> exact _root_.one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact _root_.smul_zero _
  smul_add _ _ _ := by ext <;> exact _root_.smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact _root_.add_smul _ _ _
  zero_smul _ := by ext <;> exact _root_.zero_smul R _

private instance : LieRing (SemiDirectPreLie A) where
  add_lie _ _ _ := by
    ext
    · exact _root_.add_lie _ _ _
    · simp only [lie_snd, add_fst, add_snd, add_mul, mul_add]; abel
  lie_add _ _ _ := by
    ext
    · exact _root_.lie_add _ _ _
    · simp only [lie_snd, add_fst, add_snd, mul_add, add_mul]; abel
  lie_self x := by
    ext
    · exact _root_.lie_self x.fst
    · exact sub_self _
  leibniz_lie x y z := by
    ext
    · exact _root_.leibniz_lie _ _ _
    · have h₁ := LeftPreLieRing.assoc_symm x.fst y.fst z.snd
      have h₂ := LeftPreLieRing.assoc_symm x.fst z.fst y.snd
      have h₃ := LeftPreLieRing.assoc_symm y.fst z.fst x.snd
      simp only [associator_apply] at h₁ h₂ h₃
      simp only [lie_snd, lie_fst, add_snd, Ring.lie_def, mul_sub, sub_mul]
      grind

private instance : LieAlgebra R (SemiDirectPreLie A) where
  lie_smul _ _ _ := by ext <;> simp [smul_mul_assoc, mul_smul_comm, smul_sub]

private def fstLM : SemiDirectPreLie A →ₗ[R] A :=
  { toFun := fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] private theorem fstLM_apply (x : SemiDirectPreLie A) : fstLM (R := R) x = x.fst := rfl

private def diagLieHom : A →ₗ⁅R⁆ SemiDirectPreLie A where
  toFun x := ⟨x, x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by ext <;> simp [Ring.lie_def]

@[simp] private theorem diagLieHom_apply (x : A) : diagLieHom (R := R) x = ⟨x, x⟩ := rfl
end RingOps

private theorem fst_comp_update {A ι : Type*} [DecidableEq ι] (z : ι → SemiDirectPreLie A)
    (i : ι) (x : SemiDirectPreLie A) :
    SemiDirectPreLie.fst ∘ Function.update z i x =
      Function.update (SemiDirectPreLie.fst ∘ z) i x.fst := by
  ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
end SemiDirectPreLie

/-- Representation `W × W` of `SemiDirectPreLie A` attached to a left pre-Lie bimodule
`(theta, vartheta)`. -/
@[ext]
private structure SemiDirectMod {R A W : Type*} [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] [AddCommGroup W] [Module R W]
    (theta vartheta : A →ₗ[R] Module.End R W) where
  fst : W
  snd : W

namespace SemiDirectMod
attribute [local instance 200] LieRing.ofAssociativeRing
variable {R A W : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
  [AddCommGroup W] [Module R W] {theta vartheta : A →ₗ[R] Module.End R W}

private instance : Zero (SemiDirectMod theta vartheta) := ⟨⟨0, 0⟩⟩

private instance : Add (SemiDirectMod theta vartheta) :=
  ⟨fun m n ↦ ⟨m.fst + n.fst, m.snd + n.snd⟩⟩

private instance : Neg (SemiDirectMod theta vartheta) := ⟨fun m ↦ ⟨-m.fst, -m.snd⟩⟩

private instance : Sub (SemiDirectMod theta vartheta) :=
  ⟨fun m n ↦ ⟨m.fst - n.fst, m.snd - n.snd⟩⟩

private instance : SMul ℕ (SemiDirectMod theta vartheta) := ⟨fun n m ↦ ⟨n • m.fst, n • m.snd⟩⟩

private instance : SMul ℤ (SemiDirectMod theta vartheta) := ⟨fun z m ↦ ⟨z • m.fst, z • m.snd⟩⟩

private instance : SMul R (SemiDirectMod theta vartheta) := ⟨fun r m ↦ ⟨r • m.fst, r • m.snd⟩⟩

private instance : Bracket (SemiDirectPreLie A) (SemiDirectMod theta vartheta) :=
  ⟨fun x m ↦ ⟨theta x.fst m.fst - vartheta x.fst m.fst, theta x.fst m.snd - vartheta x.snd m.fst⟩⟩

@[simp] private theorem zero_snd : (0 : SemiDirectMod theta vartheta).snd = 0 := rfl

@[simp] private theorem add_fst (m n : SemiDirectMod theta vartheta) :
    (m + n).fst = m.fst + n.fst := rfl

@[simp] private theorem add_snd (m n : SemiDirectMod theta vartheta) :
    (m + n).snd = m.snd + n.snd := rfl

@[simp] private theorem neg_fst (m : SemiDirectMod theta vartheta) : (-m).fst = -m.fst := rfl

@[simp] private theorem neg_snd (m : SemiDirectMod theta vartheta) : (-m).snd = -m.snd := rfl

@[simp] private theorem zsmul_fst (z : ℤ) (m : SemiDirectMod theta vartheta) :
    (z • m).fst = z • m.fst := rfl

@[simp] private theorem zsmul_snd (z : ℤ) (m : SemiDirectMod theta vartheta) :
    (z • m).snd = z • m.snd := rfl

@[simp] private theorem smul_fst (r : R) (m : SemiDirectMod theta vartheta) :
    (r • m).fst = r • m.fst := rfl

@[simp] private theorem smul_snd (r : R) (m : SemiDirectMod theta vartheta) :
    (r • m).snd = r • m.snd := rfl

@[simp] private theorem lie_fst (x : SemiDirectPreLie A) (m : SemiDirectMod theta vartheta) :
    ⁅x, m⁆.fst = theta x.fst m.fst - vartheta x.fst m.fst := rfl

@[simp] private theorem lie_snd (x : SemiDirectPreLie A) (m : SemiDirectMod theta vartheta) :
    ⁅x, m⁆.snd = theta x.fst m.snd - vartheta x.snd m.fst := rfl

private instance : AddCommGroup (SemiDirectMod theta vartheta) where
  add_assoc _ _ _ := by ext <;> exact _root_.add_assoc _ _ _
  zero_add _ := by ext <;> exact _root_.zero_add _
  add_zero _ := by ext <;> exact _root_.add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by ext <;> simp [add_smul]
  zsmul_neg' n _ := by ext <;> simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel _ := by ext <;> exact _root_.neg_add_cancel _
  add_comm _ _ := by ext <;> exact _root_.add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact _root_.sub_eq_add_neg _ _

private instance : Module R (SemiDirectMod theta vartheta) where
  one_smul _ := by ext <;> exact _root_.one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact _root_.smul_zero _
  smul_add _ _ _ := by ext <;> exact _root_.smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact _root_.add_smul _ _ _
  zero_smul _ := by ext <;> exact _root_.zero_smul R _

private instance [h : IsLeftPreLieModule theta vartheta] :
    LieRingModule (SemiDirectPreLie A) (SemiDirectMod theta vartheta) where
  add_lie _ _ _ := by ext <;> simp <;> abel
  lie_add _ _ _ := by ext <;> simp <;> abel
  leibniz_lie x y m := by
    have hdiff := (IsLeftPreLieModule.diffLieHom theta vartheta).map_lie
      (x := x.fst) (y := y.fst)
    have hθ := h.map_lie_theta x.fst y.fst
    have hc₁ := h.compat x.fst y.snd
    have hc₂ := h.compat y.fst x.snd
    simp only [IsLeftPreLieModule.diffLieHom_apply, LieRing.of_associative_ring_bracket]
      at hdiff hθ hc₁ hc₂
    ext
    · have h1 := LinearMap.congr_fun hdiff m.fst
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at h1
      simp only [lie_fst, SemiDirectPreLie.lie_fst, add_fst, map_sub]
      grind
    · have ht := LinearMap.congr_fun hθ m.snd
      have h1 := LinearMap.congr_fun hc₁ m.fst
      have h2 := LinearMap.congr_fun hc₂ m.fst
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.comp_apply] at ht h1 h2
      simp only [lie_snd, lie_fst, SemiDirectPreLie.lie_fst, SemiDirectPreLie.lie_snd,
        add_snd, map_sub, LinearMap.sub_apply]
      grind

private instance [IsLeftPreLieModule theta vartheta] :
    LieModule R (SemiDirectPreLie A) (SemiDirectMod theta vartheta) where
  smul_lie _ _ _ := by ext <;> simp [smul_sub]
  lie_smul _ _ _ := by ext <;> simp [smul_sub]

@[simp]
private theorem sum_snd {ι : Type*} (s : Finset ι) (f : ι → SemiDirectMod theta vartheta) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction with | empty => rfl | insert a s ha ih => simp [ha, ih]

@[simp]
private theorem sum_fst {ι : Type*} (s : Finset ι) (f : ι → SemiDirectMod theta vartheta) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction with | empty => rfl | insert a s ha ih => simp [ha, ih]

private def projSub : SemiDirectMod theta vartheta →ₗ[R] W :=
  { toFun := fun m ↦ m.fst - m.snd, map_add' := fun _ _ ↦ by simp; abel
    map_smul' := fun _ _ ↦ by simp [smul_sub] }

@[simp] private theorem projSub_apply (m : SemiDirectMod theta vartheta) :
    projSub m = m.fst - m.snd := rfl

private theorem projSub_lie_diag (x : A) (m : SemiDirectMod theta vartheta) :
    projSub ⁅SemiDirectPreLie.diagLieHom (R := R) x, m⁆ = theta x (projSub m) := by
  simp [projSub, map_sub]

end SemiDirectMod

section SkewAndPhi

variable {R A W : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]

private lemma neg_one_pow_mul_eq_sub {n : ℕ} (k : Fin (n + 1)) :
    (-1 : ℤ) ^ n * (-1 : ℤ) ^ (k : ℕ) = (-1 : ℤ) ^ (n - (k : ℕ)) := by
  have hk : (k : ℕ) ≤ n := Fin.is_le k
  rw [← pow_add, show n + (k : ℕ) = (n - (k : ℕ)) + 2 * (k : ℕ) by omega, pow_add, pow_mul]; simp

private lemma neg_one_pow_add_sub {n : ℕ} (k : Fin (n + 1)) :
    (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - (k : ℕ)) = (-1 : ℤ) ^ (k : ℕ) := by
  have hk : (k : ℕ) ≤ n := Fin.is_le k
  rw [← pow_add, show n + (n - (k : ℕ)) = (k : ℕ) + 2 * (n - (k : ℕ)) by omega, pow_add,
    pow_mul]
  simp

private def evalLM (a : A) : (A →ₗ[R] W) →ₗ[R] W :=
  { toFun := fun g ↦ g a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] private theorem evalLM_apply (a : A) (g : A →ₗ[R] W) : evalLM a g = g a := rfl

private def evalFamily {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) :
    A →ₗ[R] A [⋀^Fin n]→ₗ[R] W :=
  { toFun := fun a ↦ (evalLM a).compAlternatingMap f, map_add' := fun _ _ ↦ by ext; simp
    map_smul' := fun _ _ ↦ by ext; simp }

@[simp] private theorem evalFamily_apply {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) (a : A)
    (v : Fin n → A) : evalFamily f a v = f v a := rfl

private def skew {n : ℕ} :
    (A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) →ₗ[R] (A [⋀^Fin (n + 1)]→ₗ[R] W) where
  toFun f := (-1 : ℤ) ^ n • AlternatingMap.alternatizeUncurryFin (evalFamily f)
  map_add' f₁ f₂ := by
    ext v
    simp only [add_apply, smul_apply, AlternatingMap.alternatizeUncurryFin_apply,
      evalFamily_apply, LinearMap.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    ext v
    simp only [smul_apply, AlternatingMap.alternatizeUncurryFin_apply, evalFamily_apply,
      LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm ((-1 : ℤ) ^ _) r]

private theorem skew_apply {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) (v : Fin (n + 1) → A) :
    skew f v = ∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) • f (k.removeNth v) (v k) := by
  change ((-1 : ℤ) ^ n • AlternatingMap.alternatizeUncurryFin (evalFamily f)) v = _
  rw [smul_apply, AlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalFamily_apply, smul_smul, neg_one_pow_mul_eq_sub]

end SkewAndPhi

section PhiDefs

variable {R A W : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
  [AddCommGroup W] [Module R W] (theta vartheta : A →ₗ[R] Module.End R W)

private def phiTerm {n : ℕ} (k : Fin (n + 1)) (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ SemiDirectPreLie A) W where
  toFun z := f (k.removeNth (SemiDirectPreLie.fst ∘ z)) (z k).snd
  map_update_add' := fun {inst} z i x y ↦ by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 1))
    rcases eq_or_ne i k with rfl | hik
    · simp only [SemiDirectPreLie.fst_comp_update, Fin.removeNth_update, Function.update_self,
        SemiDirectPreLie.add_snd, map_add]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      simp only [SemiDirectPreLie.fst_comp_update, Fin.removeNth_update_succAbove,
        Function.update_of_ne (Fin.succAbove_ne k j).symm, SemiDirectPreLie.add_fst,
        f.map_update_add, LinearMap.add_apply]
  map_update_smul' := fun {inst} z i r x ↦ by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 1))
    rcases eq_or_ne i k with rfl | hik
    · simp only [SemiDirectPreLie.fst_comp_update, Fin.removeNth_update, Function.update_self,
        SemiDirectPreLie.smul_snd, map_smul, RingHom.id_apply]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      simp only [SemiDirectPreLie.fst_comp_update, Fin.removeNth_update_succAbove,
        Function.update_of_ne (Fin.succAbove_ne k j).symm, SemiDirectPreLie.smul_fst,
        f.map_update_smul, LinearMap.smul_apply, RingHom.id_apply]

private def toSemiDirectModLM : W × W →ₗ[R] SemiDirectMod theta vartheta :=
  { toFun := fun p ↦ ⟨p.1, p.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def phiAlt {n : ℕ} (g : A [⋀^Fin (n + 1)]→ₗ[R] W) (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) :
    (SemiDirectPreLie A) [⋀^Fin (n + 1)]→ₗ[R] SemiDirectMod theta vartheta where
  toMultilinearMap := (toSemiDirectModLM theta vartheta).compMultilinearMap
    ((g.toMultilinearMap.compLinearMap fun _ ↦ SemiDirectPreLie.fstLM).prod
      (∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) • phiTerm k f))
  map_eq_zero_of_eq' z i j hv hij := by
    ext
    · exact g.map_eq_zero_of_eq (SemiDirectPreLie.fst ∘ z) (congrArg SemiDirectPreLie.fst hv) hij
    · change (∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) • phiTerm k f) z = 0
      simp only [sum_apply, smul_apply, phiTerm]
      have ha : (SemiDirectPreLie.fst ∘ z) i = (SemiDirectPreLie.fst ∘ z) j :=
        congrArg SemiDirectPreLie.fst hv
      have hb : (z i).snd = (z j).snd := congrArg SemiDirectPreLie.snd hv
      calc ∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) •
              f (k.removeNth (SemiDirectPreLie.fst ∘ z)) (z k).snd
        _ = (-1 : ℤ) ^ (n - (i : ℕ)) • f (i.removeNth (SemiDirectPreLie.fst ∘ z)) (z i).snd +
              (-1 : ℤ) ^ (n - (j : ℕ)) •
                f (j.removeNth (SemiDirectPreLie.fst ∘ z)) (z j).snd := by
            refine Fintype.sum_eq_add _ _ hij fun k ⟨hki, hkj⟩ ↦ ?_
            obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hki.symm
            obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hkj.symm
            have hne' : i' ≠ j' := fun h ↦ hij (hi'.symm.trans (h ▸ hj'))
            have heq' : k.removeNth (SemiDirectPreLie.fst ∘ z) i' =
                k.removeNth (SemiDirectPreLie.fst ∘ z) j' := by
              simp only [Fin.removeNth_apply, hi', hj']; exact ha
            rw [f.map_eq_zero_of_eq _ heq' hne', LinearMap.zero_apply, smul_zero]
        _ = (-1 : ℤ) ^ n •
              ((-1 : ℤ) ^ (i : ℕ) • ((evalLM (z i).snd).compAlternatingMap f)
                (i.removeNth (SemiDirectPreLie.fst ∘ z)) +
              (-1 : ℤ) ^ (j : ℕ) • ((evalLM (z i).snd).compAlternatingMap f)
                (j.removeNth (SemiDirectPreLie.fst ∘ z))) := by
            simp only [← neg_one_pow_mul_eq_sub, ← smul_smul, smul_add, hb,
              LinearMap.compAlternatingMap_apply, evalLM_apply]
        _ = 0 := by
            rw [AlternatingMap.neg_one_pow_smul_map_removeNth_add_eq_zero_of_eq _ ha hij,
              smul_zero]

private theorem phiAlt_fst {n : ℕ} (g : A [⋀^Fin (n + 1)]→ₗ[R] W)
    (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) (z : Fin (n + 1) → SemiDirectPreLie A) :
    (phiAlt theta vartheta g f z).fst = g (SemiDirectPreLie.fst ∘ z) := rfl

private theorem phiAlt_snd {n : ℕ} (g : A [⋀^Fin (n + 1)]→ₗ[R] W)
    (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) (z : Fin (n + 1) → SemiDirectPreLie A) :
    (phiAlt theta vartheta g f z).snd =
      ∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) •
        f (k.removeNth (SemiDirectPreLie.fst ∘ z)) (z k).snd := by
  change (∑ k : Fin (n + 1), (-1 : ℤ) ^ (n - (k : ℕ)) • phiTerm k f) z = _
  simp [phiTerm]

private def phiDiag {n : ℕ} :
    (A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) →ₗ[R]
      ((SemiDirectPreLie A) [⋀^Fin (n + 1)]→ₗ[R] SemiDirectMod theta vartheta) where
  toFun f := phiAlt theta vartheta (skew f) f
  map_add' f₁ f₂ := by ext z <;> simp [phiAlt_fst, phiAlt_snd, Finset.sum_add_distrib]
  map_smul' r f := by ext z <;> simp [phiAlt_fst, phiAlt_snd, Finset.smul_sum, smul_comm r]

@[simp] private theorem phiDiag_apply {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) :
    phiDiag theta vartheta f = phiAlt theta vartheta (skew f) f := rfl

end PhiDefs

end Embedding

/-! ### 3. Dzhumadil'daev Pre-Lie Differential and Cochain Complex -/

section Differential

variable {R A W : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
  [AddCommGroup W] [Module R W] (theta vartheta : A →ₗ[R] Module.End R W)

private def snocZero {A : Type*} [Zero A] {n : ℕ} (x : Fin (n + 1) → A) (y : A) :
    Fin (n + 2) → SemiDirectPreLie A :=
  Fin.snoc (α := fun _ ↦ SemiDirectPreLie A) (fun i ↦ ⟨x i, 0⟩) ⟨0, y⟩

private lemma snocZero_castSucc {A : Type*} [Zero A] {n : ℕ} (x : Fin (n + 1) → A) (y : A)
    (i : Fin (n + 1)) : snocZero x y i.castSucc = ⟨x i, 0⟩ := Fin.snoc_castSucc _ _ i

private lemma snocZero_last {A : Type*} [Zero A] {n : ℕ} (x : Fin (n + 1) → A) (y : A) :
    snocZero x y (Fin.last (n + 1)) = ⟨0, y⟩ := Fin.snoc_last _ _

private lemma snocZero_update {A : Type*} [Zero A] {n : ℕ} (x : Fin (n + 1) → A)
    (i : Fin (n + 1)) (a y : A) :
    snocZero (Function.update x i a) y = Function.update (snocZero x y) i.castSucc ⟨a, 0⟩ := by
  ext k <;> cases k using Fin.lastCases with
    | cast k =>
      rcases eq_or_ne k i with rfl | hki
      · simp [snocZero_castSucc]
      · simp [snocZero_castSucc, hki]
    | last => simp [snocZero_last, (Fin.castSucc_lt_last i).ne']

private lemma removeNth_castSucc_snoc {α : Type*} {n : ℕ} (i : Fin (n + 1)) (u : Fin (n + 1) → α)
    (a : α) :
    (i.castSucc).removeNth (Fin.snoc (α := fun _ ↦ α) u a) =
      Fin.snoc (α := fun _ ↦ α) (i.removeNth u) a := by
  ext k
  cases k using Fin.lastCases with
  | last =>
    have hlt : i.castSucc ≤ (Fin.last n).castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (Fin.is_le i)
    rw [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc _ _ hlt, Fin.succ_last, Fin.snoc_last,
      Fin.snoc_last]
  | cast k =>
    rw [Fin.removeNth_apply, Fin.snoc_castSucc, Fin.removeNth_apply]
    rcases lt_or_ge k.castSucc i with hki | hik
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hki),
        Fin.succAbove_of_castSucc_lt _ _ hki, Fin.snoc_castSucc]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hik),
        Fin.succAbove_of_le_castSucc _ _ hik, ← Fin.castSucc_succ, Fin.snoc_castSucc]

private lemma sum_triangle_castSucc {M : Type*} [AddCommMonoid M] (m : ℕ)
    (g : Fin (m + 2) → Fin (m + 2) → M) :
    (∑ i : Fin (m + 2), ∑ j ≥ i, g i j) =
      (∑ i : Fin (m + 2), g i (Fin.last (m + 1))) +
        ∑ i : Fin (m + 1), ∑ j ≥ i, g i.castSucc j.castSucc := by
  conv_lhs => rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j ≥ Fin.last (m + 1), g (Fin.last (m + 1)) j) =
      g (Fin.last (m + 1)) (Fin.last (m + 1)) := by
    have hset : Finset.Ici (Fin.last (m + 1)) = {Fin.last (m + 1)} := by ext j; simp
    simp [hset]
  have hcast : ∀ i : Fin (m + 1), (∑ j ≥ i.castSucc, g i.castSucc j) =
      g i.castSucc (Fin.last (m + 1)) + ∑ j ≥ i, g i.castSucc j.castSucc := fun i ↦ by
    have hsplit : Finset.Ici i.castSucc =
        insert (Fin.last (m + 1)) ((Finset.Ici i).map Fin.castSuccEmb) := by
      ext j; cases j using Fin.lastCases with | last => simp [Fin.le_last] | cast j => simp
    have hnot : Fin.last (m + 1) ∉ (Finset.Ici i).map Fin.castSuccEmb := by simp
    rw [hsplit, Finset.sum_insert hnot, Finset.sum_map]; rfl
  rw [hlast]
  simp_rw [hcast, Finset.sum_add_distrib]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  abel

private lemma ce_snoc_sum_one {n : ℕ}
    (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W)) (x : Fin (n + 1) → A) (y : A) :
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ⁅snocZero x y i, phiDiag theta vartheta f (i.removeNth (snocZero x y))⁆).snd =
      (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • theta (x i) (f (i.removeNth x) y)) +
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • vartheta y (f (i.removeNth x) (x i)) := by
  rw [SemiDirectMod.sum_snd, Fin.sum_univ_castSucc]
  have hlast : ((-1 : ℤ) ^ (Fin.last (n + 1) : ℕ) •
        ⁅snocZero x y (Fin.last (n + 1)),
          phiDiag theta vartheta f ((Fin.last (n + 1)).removeNth (snocZero x y))⁆).snd =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • vartheta y (f (i.removeNth x) (x i)) := by
    have hfst : SemiDirectPreLie.fst ∘ ((Fin.last (n + 1)).removeNth (snocZero x y)) = x := by
      unfold snocZero; rw [Fin.removeNth_last, Fin.init_snoc]; rfl
    have hsnd : (phiDiag theta vartheta f ((Fin.last (n + 1)).removeNth (snocZero x y))).fst =
        skew f x := by rw [phiDiag_apply, phiAlt_fst, hfst]
    rw [SemiDirectMod.zsmul_snd, snocZero_last, SemiDirectMod.lie_snd, map_zero,
      LinearMap.zero_apply, zero_sub, hsnd, Fin.val_last, smul_neg, skew_apply, map_sum,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_zsmul, smul_smul, pow_succ, mul_neg_one, neg_mul, neg_smul, neg_neg,
      neg_one_pow_add_sub]
  have hcast : ∀ i : Fin (n + 1),
      ((-1 : ℤ) ^ (i.castSucc : ℕ) •
        ⁅snocZero x y i.castSucc,
          phiDiag theta vartheta f (i.castSucc.removeNth (snocZero x y))⁆).snd =
        (-1 : ℤ) ^ (i : ℕ) • theta (x i) (f (i.removeNth x) y) := fun i ↦ by
    let sn := Fin.snoc (α := fun _ ↦ SemiDirectPreLie A) (fun k ↦ ⟨i.removeNth x k, 0⟩) ⟨0, y⟩
    have hrem : i.castSucc.removeNth (snocZero x y) = sn := by
      unfold snocZero; rw [removeNth_castSucc_snoc]; rfl
    have hsnd : (phiDiag theta vartheta f (i.castSucc.removeNth (snocZero x y))).snd =
        f (i.removeNth x) y := by
      rw [phiDiag_apply, phiAlt_snd, hrem, Fin.sum_univ_castSucc]
      have hzero : (∑ k : Fin n, (-1 : ℤ) ^ (n - (k.castSucc : ℕ)) •
          f (k.castSucc.removeNth (SemiDirectPreLie.fst ∘ sn)) (sn k.castSucc).snd) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [sn]
      have hfst : (Fin.last n).removeNth (SemiDirectPreLie.fst ∘ sn) = i.removeNth x := by
        funext r; simp [sn, Fin.removeNth_apply]
      rw [hzero, zero_add, Fin.val_last, Nat.sub_self, pow_zero, one_smul, hfst]
      dsimp only [sn]; rw [Fin.snoc_last]
    rw [SemiDirectMod.zsmul_snd, snocZero_castSucc, SemiDirectMod.lie_snd, map_zero,
      LinearMap.zero_apply, sub_zero, hsnd, Fin.val_castSucc]
  simp_rw [hcast]; rw [hlast]

private lemma ce_snoc_pair_last {n : ℕ}
    (f : A [⋀^Fin (n + 1)]→ₗ[R] (A →ₗ[R] W)) (x : Fin (n + 2) → A) (y : A)
    (i : Fin (n + 2)) :
    ((-1 : ℤ) ^ (i + Fin.last (n + 1) + 1 : ℕ) •
      phiDiag theta vartheta f (Matrix.vecCons ⁅snocZero x y i.castSucc,
        snocZero x y (Fin.last (n + 1)).succ⁆
        ((Fin.last (n + 1)).removeNth (i.castSucc.removeNth (snocZero x y))))).snd =
      -((-1 : ℤ) ^ (i : ℕ) • f (i.removeNth x) (x i * y)) := by
  have hrem : (Fin.last (n + 1)).removeNth (i.castSucc.removeNth (snocZero x y)) =
      fun r ↦ ⟨i.removeNth x r, 0⟩ := by
    unfold snocZero; rw [removeNth_castSucc_snoc, Fin.removeNth_last, Fin.init_snoc]
    ext r <;> simp [Fin.removeNth_apply]
  have hbr : ⁅snocZero x y i.castSucc, snocZero x y (Fin.last (n + 1)).succ⁆ =
      (⟨0, x i * y⟩ : SemiDirectPreLie A) := by
    rw [snocZero_castSucc, Fin.succ_last, snocZero_last]; ext <;> simp
  let s : Fin (n + 2) → SemiDirectPreLie A :=
    Matrix.vecCons (⟨0, x i * y⟩ : SemiDirectPreLie A) (fun r ↦ ⟨i.removeNth x r, 0⟩)
  rw [hrem, hbr, SemiDirectMod.zsmul_snd, phiDiag_apply, phiAlt_snd, Fin.sum_univ_succ]
  have htail : (∑ k : Fin (n + 1), (-1 : ℤ) ^ ((n + 1) - (k.succ : ℕ)) •
      f (k.succ.removeNth (SemiDirectPreLie.fst ∘ s)) (s k.succ).snd) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [s, Matrix.vecCons]
  have hzero_rem : (0 : Fin (n + 2)).removeNth (SemiDirectPreLie.fst ∘ s) = i.removeNth x := by
    funext r; simp [s, Fin.removeNth_apply, Matrix.vecCons]
  have hsign : (-1 : ℤ) ^ (i + Fin.last (n + 1) + 1 : ℕ) * (-1 : ℤ) ^ (n + 1) =
      -(-1 : ℤ) ^ (i : ℕ) := by
    rw [Fin.val_last, ← pow_add,
      show (i : ℕ) + (n + 1) + 1 + (n + 1) = (i : ℕ) + 1 + 2 * (n + 1) by omega, pow_add, pow_mul]
    simp [pow_succ]
  rw [htail, add_zero, Fin.val_zero, Nat.sub_zero, hzero_rem, Matrix.cons_val_zero,
    SemiDirectPreLie.snd, smul_smul, hsign, neg_smul]

private lemma ce_snoc_pair_cast {n : ℕ}
    (f : A [⋀^Fin (n + 1)]→ₗ[R] (A →ₗ[R] W)) (x : Fin (n + 2) → A) (y : A)
    (i j : Fin (n + 1)) :
    ((-1 : ℤ) ^ (i.castSucc + j.castSucc + 1 : ℕ) •
      phiDiag theta vartheta f (Matrix.vecCons ⁅snocZero x y i.castSucc.castSucc,
        snocZero x y j.castSucc.succ⁆
        (j.castSucc.removeNth (i.castSucc.castSucc.removeNth (snocZero x y))))).snd =
      (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        f (Matrix.vecCons ⁅x i.castSucc, x j.succ⁆ (j.removeNth (i.castSucc.removeNth x))) y := by
  have hrem : j.castSucc.removeNth (i.castSucc.castSucc.removeNth (snocZero x y)) =
      Fin.snoc (α := fun _ ↦ SemiDirectPreLie A)
        (fun r ↦ ⟨j.removeNth (i.castSucc.removeNth x) r, 0⟩) ⟨0, y⟩ := by
    unfold snocZero; rw [removeNth_castSucc_snoc, removeNth_castSucc_snoc]; rfl
  have hbr : ⁅snocZero x y i.castSucc.castSucc, snocZero x y j.castSucc.succ⁆ =
      (⟨⁅x i.castSucc, x j.succ⁆, 0⟩ : SemiDirectPreLie A) := by
    rw [snocZero_castSucc, ← Fin.castSucc_succ, snocZero_castSucc]; ext <;> simp
  let sn := Fin.snoc (α := fun _ ↦ SemiDirectPreLie A)
    (Matrix.vecCons ⟨⁅x i.castSucc, x j.succ⁆, 0⟩
      (fun r ↦ ⟨j.removeNth (i.castSucc.removeNth x) r, 0⟩)) ⟨0, y⟩
  have hvec : Matrix.vecCons (⟨⁅x i.castSucc, x j.succ⁆, 0⟩ : SemiDirectPreLie A)
      (Fin.snoc (α := fun _ ↦ SemiDirectPreLie A)
        (fun r ↦ ⟨j.removeNth (i.castSucc.removeNth x) r, 0⟩) ⟨0, y⟩) = sn :=
    Fin.cons_snoc_eq_snoc_cons _ _ _
  rw [hrem, hbr, hvec, SemiDirectMod.zsmul_snd, phiDiag_apply, phiAlt_snd, Fin.sum_univ_castSucc]
  have hzero : (∑ k : Fin (n + 1), (-1 : ℤ) ^ ((n + 1) - (k.castSucc : ℕ)) •
      f (k.castSucc.removeNth (SemiDirectPreLie.fst ∘ sn)) (sn k.castSucc).snd) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      dsimp only [sn]; rw [Fin.snoc_castSucc]; cases k using Fin.cases <;> simp [Matrix.vecCons]
  have hfst : (Fin.last (n + 1)).removeNth (SemiDirectPreLie.fst ∘ sn) =
      Matrix.vecCons ⁅x i.castSucc, x j.succ⁆ (j.removeNth (i.castSucc.removeNth x)) := by
    funext r
    simp only [Fin.removeNth_apply, Fin.succAbove_last, Function.comp_apply, sn,
      Fin.snoc_castSucc]
    cases r using Fin.cases <;> rfl
  rw [hzero, zero_add, Fin.val_last, Nat.sub_self, pow_zero, one_smul, hfst]
  dsimp only [sn]; rw [Fin.snoc_last]; rfl

private lemma dPreLieOneRaw_eq_ce [IsLeftPreLieModule theta vartheta]
    (f : A [⋀^Fin 0]→ₗ[R] (A →ₗ[R] W)) (x : Fin 1 → A) (y : A) :
    theta (x 0) (f ![] y) + vartheta y (f ![] (x 0)) - f ![] (x 0 * y) =
      (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta) 1
        (phiDiag theta vartheta f) (snocZero x y)).snd := by
  rw [TauCeti.LieModule.Cohomology.d_succ_apply, SemiDirectMod.add_snd, ce_snoc_sum_one]
  have hpair : (∑ i : Fin 1, ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
      phiDiag theta vartheta f (Matrix.vecCons ⁅snocZero x y i.castSucc, snocZero x y j.succ⁆
        (j.removeNth (i.castSucc.removeNth (snocZero x y))))).snd = -f ![] (x 0 * y) := by
    rw [SemiDirectMod.sum_snd, Fin.sum_univ_one]
    have hset : Finset.Ici (0 : Fin 1) = {0} := by ext j; fin_cases j; simp
    have hrem : (0 : Fin 1).removeNth ((0 : Fin 1).castSucc.removeNth (snocZero x y)) =
        Fin.elim0 := by funext k; exact Fin.elim0 k
    have hbr : ⁅snocZero x y (0 : Fin 1).castSucc, snocZero x y (0 : Fin 1).succ⁆ =
        (⟨0, x 0 * y⟩ : SemiDirectPreLie A) := by
      rw [snocZero_castSucc, show (0 : Fin 1).succ = Fin.last 1 from rfl, snocZero_last]
      ext <;> simp
    simp only [hset, Finset.sum_singleton, Fin.val_zero, zero_add, pow_one, neg_one_smul,
      SemiDirectMod.neg_snd]
    rw [hrem, hbr, phiDiag_apply, phiAlt_snd, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, one_smul, Fin.removeNth_zero,
      Matrix.cons_val_zero]
    rw [Subsingleton.elim (Fin.tail _) ![]]
  have hx : (0 : Fin 1).removeNth x = ![] := by funext k; exact Fin.elim0 k
  rw [hpair, sub_eq_add_neg]; simp [hx]

private def dPreLieSuccRaw {n : ℕ} (f : A [⋀^Fin (n + 1)]→ₗ[R] (A →ₗ[R] W))
    (x : Fin (n + 2) → A) (y : A) : W :=
  (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • theta (x i) (f (i.removeNth x) y)) +
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • vartheta y (f (i.removeNth x) (x i))) -
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f (i.removeNth x) (x i * y)) +
    (∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
      f (Matrix.vecCons ⁅x i.castSucc, x j.succ⁆ (j.removeNth (i.castSucc.removeNth x))) y)

private lemma dPreLieSuccRaw_eq_ce [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : A [⋀^Fin (n + 1)]→ₗ[R] (A →ₗ[R] W)) (x : Fin (n + 2) → A) (y : A) :
    dPreLieSuccRaw theta vartheta f x y =
      (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta)
        (n + 2) (phiDiag theta vartheta f) (snocZero x y)).snd := by
  rw [TauCeti.LieModule.Cohomology.d_succ_apply, SemiDirectMod.add_snd, ce_snoc_sum_one]
  have hpair : (∑ i : Fin (n + 2), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
      phiDiag theta vartheta f (Matrix.vecCons ⁅snocZero x y i.castSucc, snocZero x y j.succ⁆
        (j.removeNth (i.castSucc.removeNth (snocZero x y))))).snd =
      -(∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f (i.removeNth x) (x i * y)) +
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          f (Matrix.vecCons ⁅x i.castSucc, x j.succ⁆
            (j.removeNth (i.castSucc.removeNth x))) y := by
    simp_rw [SemiDirectMod.sum_snd]
    rw [sum_triangle_castSucc]
    simp_rw [ce_snoc_pair_last, ce_snoc_pair_cast, Finset.sum_neg_distrib]
  rw [hpair]
  simp [dPreLieSuccRaw, sub_eq_add_neg, add_assoc]

private lemma dPreLieSuccRaw_update_add [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : A [⋀^Fin (n + 1)]→ₗ[R] (A →ₗ[R] W)) (x : Fin (n + 2) → A) (i : Fin (n + 2))
    (a b y : A) :
    dPreLieSuccRaw theta vartheta f (Function.update x i (a + b)) y =
      dPreLieSuccRaw theta vartheta f (Function.update x i a) y +
        dPreLieSuccRaw theta vartheta f (Function.update x i b) y := by
  have hadd : (⟨a + b, 0⟩ : SemiDirectPreLie A) = ⟨a, 0⟩ + ⟨b, 0⟩ := by ext <;> simp
  simp_rw [dPreLieSuccRaw_eq_ce, snocZero_update, hadd]
  rw [AlternatingMap.map_update_add, SemiDirectMod.add_snd]

private lemma dPreLieSuccRaw_update_smul [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : A [⋀^Fin (n + 1)]→ₗ[R] (A →ₗ[R] W)) (x : Fin (n + 2) → A) (i : Fin (n + 2))
    (r : R) (a y : A) :
    dPreLieSuccRaw theta vartheta f (Function.update x i (r • a)) y =
      r • dPreLieSuccRaw theta vartheta f (Function.update x i a) y := by
  have hsm : (⟨r • a, 0⟩ : SemiDirectPreLie A) = r • ⟨a, 0⟩ := by ext <;> simp
  simp_rw [dPreLieSuccRaw_eq_ce, snocZero_update, hsm]
  rw [AlternatingMap.map_update_smul, SemiDirectMod.smul_snd]

private lemma dPreLieSuccRaw_map_eq_zero_of_eq [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : A [⋀^Fin (n + 1)]→ₗ[R] (A →ₗ[R] W)) (x : Fin (n + 2) → A) (i j : Fin (n + 2))
    (hv : x i = x j) (hij : i ≠ j) (y : A) :
    dPreLieSuccRaw theta vartheta f x y = 0 := by
  rw [dPreLieSuccRaw_eq_ce]
  have h := (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta)
    (n + 2) (phiDiag theta vartheta f)).map_eq_zero_of_eq (snocZero x y)
    (i := i.castSucc) (j := j.castSucc)
    (by simp [snocZero_castSucc, hv]) (Fin.castSucc_injective _ |>.ne hij)
  simpa [SemiDirectMod.zero_snd] using congrArg SemiDirectMod.snd h

/-- Dzhumadil'daev pre-Lie differential `d^n : C^n(A, W) →ₗ[R] C^{n+1}(A, W)` for a left pre-Lie
bimodule `(theta, vartheta)`. In degree `0`, `d^0 = 0`; in positive degrees, it is given by the
explicit alternating multilinear cochain formula. -/
@[no_expose] def dPreLie [IsLeftPreLieModule theta vartheta] :
    (n : ℕ) → preLieCochain R A W n →ₗ[R] preLieCochain R A W (n + 1)
  | 0 => 0
  | 1 =>
    { toFun f :=
        { toFun x :=
            { toFun y := theta (x 0) (f ![] y) + vartheta y (f ![] (x 0)) - f ![] (x 0 * y)
              map_add' y₁ y₂ := by simp [map_add, mul_add]; abel
              map_smul' r y := by simp [map_smul, mul_smul_comm, smul_add, smul_sub] }
          map_update_add' x i a b := by
            ext y; rw [Fin.eq_zero i]; simp [map_add, add_mul]; abel
          map_update_smul' x i r a := by
            ext y; rw [Fin.eq_zero i]; simp [map_smul, smul_mul_assoc, smul_add, smul_sub]
          map_eq_zero_of_eq' _ i j _ hij := absurd (Subsingleton.elim i j) hij }
      map_add' f₁ f₂ := by ext x y; simp; abel
      map_smul' r f := by ext x y; simp [smul_add, smul_sub] }
  | n + 2 =>
    { toFun f :=
        { toFun x :=
            { toFun y := dPreLieSuccRaw theta vartheta f x y
              map_add' y₁ y₂ := by
                simp only [dPreLieSuccRaw, map_add, LinearMap.add_apply, mul_add, smul_add,
                  Finset.sum_add_distrib]
                abel
              map_smul' r y := by
                simp only [dPreLieSuccRaw, map_smul, LinearMap.smul_apply, mul_smul_comm,
                  smul_comm r ((-1 : ℤ) ^ _), Finset.smul_sum, RingHom.id_apply, smul_add,
                  smul_sub] }
          map_update_add' := fun {inst} x i a b ↦ by
            obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 2))
            exact LinearMap.ext (dPreLieSuccRaw_update_add theta vartheta f x i a b)
          map_update_smul' := fun {inst} x i r a ↦ by
            obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 2))
            exact LinearMap.ext (dPreLieSuccRaw_update_smul theta vartheta f x i r a)
          map_eq_zero_of_eq' x i j hv hij :=
            LinearMap.ext (dPreLieSuccRaw_map_eq_zero_of_eq theta vartheta f x i j hv hij) }
      map_add' f₁ f₂ := by
        ext x y
        simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, LinearMap.add_apply, dPreLieSuccRaw, map_add, smul_add,
          Finset.sum_add_distrib]
        abel
      map_smul' r f := by
        ext x y
        simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, LinearMap.smul_apply, dPreLieSuccRaw, map_smul, smul_comm r ((-1 : ℤ) ^ _),
          Finset.smul_sum, RingHom.id_apply, smul_add, smul_sub] }

private theorem dPreLie_zero_priv [IsLeftPreLieModule theta vartheta] :
    dPreLie theta vartheta 0 = 0 := rfl

private theorem dPreLie_one_apply_priv [IsLeftPreLieModule theta vartheta]
    (f : preLieCochain R A W 1) (x : Fin 1 → A) (y : A) :
    dPreLie theta vartheta 1 f x y =
      theta (x 0) (f ![] y) + vartheta y (f ![] (x 0)) - f ![] (x 0 * y) := rfl

private theorem dPreLie_succ_apply_priv [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : preLieCochain R A W (n + 2)) (x : Fin (n + 2) → A) (y : A) :
    dPreLie theta vartheta (n + 2) f x y = dPreLieSuccRaw theta vartheta f x y := rfl

/-- In degree `0`, the Dzhumadil'daev pre-Lie differential vanishes identically. -/
@[simp]
theorem dPreLie_zero [IsLeftPreLieModule theta vartheta] :
    dPreLie theta vartheta 0 = 0 :=
  dPreLie_zero_priv theta vartheta

/-- Explicit evaluation formula for the degree-`1` Dzhumadil'daev pre-Lie differential. -/
theorem dPreLie_one_apply [IsLeftPreLieModule theta vartheta]
    (f : preLieCochain R A W 1) (x : Fin 1 → A) (y : A) :
    dPreLie theta vartheta 1 f x y =
      theta (x 0) (f ![] y) + vartheta y (f ![] (x 0)) - f ![] (x 0 * y) :=
  dPreLie_one_apply_priv theta vartheta f x y

/-- Explicit evaluation formula for the Dzhumadil'daev pre-Lie differential in degrees `n + 2`. -/
theorem dPreLie_succ_apply [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : preLieCochain R A W (n + 2)) (x : Fin (n + 2) → A) (y : A) :
    dPreLie theta vartheta (n + 2) f x y =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • theta (x i) (f (i.removeNth x) y)) +
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • vartheta y (f (i.removeNth x) (x i))) -
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f (i.removeNth x) (x i * y)) +
        (∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          f (Matrix.vecCons ⁅x i.castSucc, x j.succ⁆ (j.removeNth (i.castSucc.removeNth x))) y) :=
  dPreLie_succ_apply_priv theta vartheta f x y

private theorem dPreLie_apply_ce [IsLeftPreLieModule theta vartheta] :
    ∀ (n : ℕ) (f : preLieCochain R A W (n + 1)) (x : Fin (n + 1) → A) (y : A),
      dPreLie theta vartheta (n + 1) f x y =
        (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta)
          (n + 1) (phiDiag theta vartheta f) (snocZero x y)).snd
  | 0, f, x, y => by rw [dPreLie_one_apply, dPreLieOneRaw_eq_ce]
  | _ + 1, f, x, y => by rw [dPreLie_succ_apply]; exact dPreLieSuccRaw_eq_ce theta vartheta f x y

/-! ### 4. Proof of `dPreLie ∘ dPreLie = 0` via the Semidirect CE-Embedding -/

private lemma d_ce_phiDiag_fst_eq_snd_diag [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : preLieCochain R A W (n + 1)) (v : Fin (n + 2) → A) :
    (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta) (n + 1)
      (phiDiag theta vartheta f) (SemiDirectPreLie.diagLieHom (R := R) ∘ v)).fst =
    (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta) (n + 1)
      (phiDiag theta vartheta f) (SemiDirectPreLie.diagLieHom (R := R) ∘ v)).snd := by
  let u := SemiDirectPreLie.diagLieHom (R := R) ∘ v
  have hsub : SemiDirectMod.projSub
      (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta)
        (n + 1) (phiDiag theta vartheta f) u) = 0 := by
    rw [TauCeti.LieModule.Cohomology.d_succ_apply, map_add, map_sum, map_sum]
    have h0 : ∀ w : Fin (n + 1) → A, SemiDirectMod.projSub (phiDiag theta vartheta f
        (SemiDirectPreLie.diagLieHom (R := R) ∘ w)) = 0 := fun w ↦ by
      have hfst : SemiDirectPreLie.fst ∘ (SemiDirectPreLie.diagLieHom (R := R) ∘ w) = w := rfl
      rw [SemiDirectMod.projSub_apply, phiDiag_apply, phiAlt_fst, phiAlt_snd, hfst, skew_apply]
      simp [sub_self]
    have h1 : (∑ i : Fin (n + 2), SemiDirectMod.projSub
        ((-1 : ℤ) ^ (i : ℕ) • ⁅u i, phiDiag theta vartheta f (i.removeNth u)⁆)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [map_zsmul]; dsimp only [u]; rw [Function.comp_apply, SemiDirectMod.projSub_lie_diag]
        have hrem : i.removeNth (SemiDirectPreLie.diagLieHom (R := R) ∘ v) =
            SemiDirectPreLie.diagLieHom (R := R) ∘ i.removeNth v := rfl
        rw [hrem, h0, map_zero, smul_zero]
    have h2 : (∑ i : Fin (n + 1), SemiDirectMod.projSub (∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        phiDiag theta vartheta f (Matrix.vecCons ⁅u i.castSucc, u j.succ⁆
          (j.removeNth (i.castSucc.removeNth u))))) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hvec : Matrix.vecCons ⁅u i.castSucc, u j.succ⁆
          (j.removeNth (i.castSucc.removeNth u)) = SemiDirectPreLie.diagLieHom (R := R) ∘
            Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v)) := by
        funext r
        cases r using Fin.cases <;> simp [Matrix.vecCons, Fin.removeNth_apply, u, LieHom.map_lie]
      rw [map_zsmul, hvec, h0, smul_zero]
    rw [h1, h2, add_zero]
  exact sub_eq_zero.mp hsub

private lemma phiAlt_snd_eq_zero_of_two_fst_zero {n : ℕ}
    (g : A [⋀^Fin (n + 1)]→ₗ[R] W) (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W))
    (v : Fin (n + 1) → SemiDirectPreLie A) {a b : Fin (n + 1)} (hab : a ≠ b)
    (ha : (v a).fst = 0) (hb : (v b).fst = 0) :
    (phiAlt theta vartheta g f v).snd = 0 := by
  rw [phiAlt_snd]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hzero : f (k.removeNth (SemiDirectPreLie.fst ∘ v)) = 0 := by
    by_cases hka : k = a
    · subst hka; obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hab.symm
      exact f.map_coord_zero r (by simp [Fin.removeNth_apply, hr, hb])
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hka)
      exact f.map_coord_zero r (by simp [Fin.removeNth_apply, hr, ha])
  simp [hzero]

private lemma phiAlt_fst_eq_zero_of_fst_zero {n : ℕ}
    (g : A [⋀^Fin (n + 1)]→ₗ[R] W) (f : A [⋀^Fin n]→ₗ[R] (A →ₗ[R] W))
    (v : Fin (n + 1) → SemiDirectPreLie A) {a : Fin (n + 1)} (ha : (v a).fst = 0) :
    (phiAlt theta vartheta g f v).fst = 0 := by
  rw [phiAlt_fst]; exact g.map_coord_zero a (by simp [ha])

private lemma d_ce_phiDiag_snd_eq_zero_of_all_snd_zero [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : preLieCochain R A W (n + 1)) (u : Fin (n + 2) → SemiDirectPreLie A)
    (hu : ∀ i, (u i).snd = 0) :
    (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta) (n + 1)
      (phiDiag theta vartheta f) u).snd = 0 := by
  rw [TauCeti.LieModule.Cohomology.d_succ_apply, SemiDirectMod.add_snd]
  simp only [SemiDirectMod.sum_snd]
  have h1 : (∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ) •
      ⁅u i, phiDiag theta vartheta f (i.removeNth u)⁆).snd) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [SemiDirectMod.zsmul_snd, SemiDirectMod.lie_snd, hu i, map_zero, LinearMap.zero_apply,
        sub_zero, phiDiag_apply, phiAlt_snd,
        Finset.sum_eq_zero fun k _ ↦ by simp [Fin.removeNth_apply, hu]]
      simp
  have h2 : (∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, ((-1 : ℤ) ^ (i + j + 1 : ℕ) •
      phiDiag theta vartheta f (Matrix.vecCons ⁅u i.castSucc, u j.succ⁆
        (j.removeNth (i.castSucc.removeNth u)))).snd) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [SemiDirectMod.zsmul_snd, phiDiag_apply, phiAlt_snd,
        Finset.sum_eq_zero fun k _ ↦ by
          cases k using Fin.cases <;> simp [Matrix.vecCons, Fin.removeNth_apply, hu], smul_zero]
  rw [h1, h2, add_zero]

private lemma d_ce_phiDiag_snd_eq_zero_of_two_fst_zero [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : preLieCochain R A W (n + 1)) (u : Fin (n + 2) → SemiDirectPreLie A)
    {a b : Fin (n + 2)} (hab : a ≠ b) (ha : (u a).fst = 0) (hb : (u b).fst = 0) :
    (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta) (n + 1)
      (phiDiag theta vartheta f) u).snd = 0 := by
  rw [TauCeti.LieModule.Cohomology.d_succ_apply, SemiDirectMod.add_snd]
  simp only [SemiDirectMod.sum_snd]
  have h1 : (∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ) •
      ⁅u i, phiDiag theta vartheta f (i.removeNth u)⁆).snd) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [SemiDirectMod.zsmul_snd, SemiDirectMod.lie_snd]
      have hfst : (phiDiag theta vartheta f (i.removeNth u)).fst = 0 := by
        by_cases hia : i = a
        · subst hia; obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hab.symm
          exact phiAlt_fst_eq_zero_of_fst_zero theta vartheta _ _ _ (a := r)
            (by simp [Fin.removeNth_apply, hr, hb])
        · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hia)
          exact phiAlt_fst_eq_zero_of_fst_zero theta vartheta _ _ _ (a := r)
            (by simp [Fin.removeNth_apply, hr, ha])
      rw [hfst, map_zero, sub_zero]
      by_cases hia : i = a
      · subst hia; simp [ha]
      · by_cases hib : i = b
        · subst hib; simp [hb]
        · obtain ⟨r₁, hr₁⟩ := Fin.exists_succAbove_eq (Ne.symm hia)
          obtain ⟨r₂, hr₂⟩ := Fin.exists_succAbove_eq (Ne.symm hib)
          have hrne : r₁ ≠ r₂ := fun h ↦ hab (hr₁.symm.trans (h ▸ hr₂))
          rw [phiDiag_apply, phiAlt_snd_eq_zero_of_two_fst_zero theta vartheta _ _ _ hrne
            (by simp [Fin.removeNth_apply, hr₁, ha]) (by simp [Fin.removeNth_apply, hr₂, hb]),
            map_zero, smul_zero]
  have h2 : (∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, ((-1 : ℤ) ^ (i + j + 1 : ℕ) •
      phiDiag theta vartheta f (Matrix.vecCons ⁅u i.castSucc, u j.succ⁆
        (j.removeNth (i.castSucc.removeNth u)))).snd) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hij_mem ↦ ?_
    have hij_le : i ≤ j := Finset.mem_Ici.mp hij_mem
    rw [SemiDirectMod.zsmul_snd]
    let tailU := j.removeNth (i.castSucc.removeNth u)
    let v : Fin (n + 1) → SemiDirectPreLie A := Matrix.vecCons ⁅u i.castSucc, u j.succ⁆ tailU
    have hrem_mem : ∀ c : Fin (n + 2), c ≠ i.castSucc → c ≠ j.succ →
        ∃ r : Fin n, tailU r = u c ∧ i.castSucc.succAbove (j.succAbove r) = c := by
      intro c hci hcj; obtain ⟨c₁, hc₁⟩ := Fin.exists_succAbove_eq hci
      have hj_eq : i.castSucc.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij_le)
      have hc₁j : c₁ ≠ j := fun h ↦ hcj (by rw [← hc₁, h, hj_eq])
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hc₁j
      exact ⟨r, by simp [tailU, Fin.removeNth_apply, hr, hc₁], by simp [hr, hc₁]⟩
    have hv_zero : (phiDiag theta vartheta f v).snd = 0 := by
      by_cases ha_in : a = i.castSucc ∨ a = j.succ
      · by_cases hb_in : b = i.castSucc ∨ b = j.succ
        · have hbr0 : ⁅u i.castSucc, u j.succ⁆ = 0 := by
            rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl <;>
              first | exact absurd rfl hab | ext <;> simp [ha, hb]
          have hv0 : v 0 = 0 := by simpa [v] using hbr0
          have hzero := (phiDiag theta vartheta f).map_coord_zero 0 hv0
          rw [phiDiag_apply] at hzero; simp [hzero]
        · push Not at hb_in; obtain ⟨r, hr, _⟩ := hrem_mem b hb_in.1 hb_in.2
          have hbr_fst : (v 0).fst = 0 := by
            rcases ha_in with rfl | rfl <;> simp [v, Ring.lie_def, ha]
          exact phiAlt_snd_eq_zero_of_two_fst_zero theta vartheta _ _ v (Fin.succ_ne_zero r).symm
            hbr_fst (by simp [v, hr, hb])
      · push Not at ha_in; obtain ⟨r₁, hr₁, hidx₁⟩ := hrem_mem a ha_in.1 ha_in.2
        by_cases hb_in : b = i.castSucc ∨ b = j.succ
        · have hbr_fst : (v 0).fst = 0 := by
            rcases hb_in with rfl | rfl <;> simp [v, Ring.lie_def, hb]
          exact phiAlt_snd_eq_zero_of_two_fst_zero theta vartheta _ _ v (Fin.succ_ne_zero r₁).symm
            hbr_fst (by simp [v, hr₁, ha])
        · push Not at hb_in; obtain ⟨r₂, hr₂, hidx₂⟩ := hrem_mem b hb_in.1 hb_in.2
          have hr_ne : r₁.succ ≠ r₂.succ :=
            Fin.succ_injective _ |>.ne fun h ↦ hab (by rw [← hidx₁, ← hidx₂, h])
          exact phiAlt_snd_eq_zero_of_two_fst_zero theta vartheta _ _ v hr_ne
            (by simp [v, hr₁, ha]) (by simp [v, hr₂, hb])
    rw [hv_zero, smul_zero]
  rw [h1, h2, add_zero]

private lemma d_ce_phiDiag_snd_eq [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : preLieCochain R A W (n + 1)) (z : Fin (n + 2) → SemiDirectPreLie A) :
    (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta) (n + 1)
      (phiDiag theta vartheta f) z).snd =
      (phiDiag theta vartheta (dPreLie theta vartheta (n + 1) f) z).snd := by
  classical
  let ω := TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta)
    (n + 1) (phiDiag theta vartheta f)
  let zSnd : Fin (n + 2) → SemiDirectPreLie A := fun i ↦ ⟨0, (z i).snd⟩
  let zFst : Fin (n + 2) → SemiDirectPreLie A := fun i ↦ ⟨(z i).fst, 0⟩
  have hexp : ω z = ∑ s : Finset (Fin (n + 2)), ω (s.piecewise zSnd zFst) := by
    have hz : z = zSnd + zFst := by ext i <;> simp [zSnd, zFst]
    conv_lhs => rw [hz]
    exact ω.toMultilinearMap.map_add_univ zSnd zFst
  have hsum : (ω z).snd = ∑ k : Fin (n + 2),
      (ω (({k} : Finset (Fin (n + 2))).piecewise zSnd zFst)).snd := by
    rw [hexp, SemiDirectMod.sum_snd]
    have hfilter : (∑ s : Finset (Fin (n + 2)), (ω (s.piecewise zSnd zFst)).snd) =
        ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (n + 2)) ↦ s.card = 1),
          (ω (s.piecewise zSnd zFst)).snd := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro s _ hs
      have hcard : s.card ≠ 1 := by simpa using hs
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · rw [Finset.card_eq_zero.mp h0]
        exact d_ce_phiDiag_snd_eq_zero_of_all_snd_zero theta vartheta f _ (fun i ↦ by simp [zFst])
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_le_of_ne hpos hcard.symm)
        exact d_ce_phiDiag_snd_eq_zero_of_two_fst_zero theta vartheta f _ hab
          (by simp [ha, zSnd]) (by simp [hb, zSnd])
    rw [hfilter]
    refine (Finset.sum_bij (fun k _ ↦ ({k} : Finset (Fin (n + 2)))) ?_ ?_ ?_ ?_).symm
    · intro k _; simp
    · intro _ _ _ _ h; simpa using h
    · intro s hs; obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
      exact ⟨k, Finset.mem_univ k, rfl⟩
    · intro _ _; rfl
  rw [hsum, phiDiag_apply, phiAlt_snd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpiece : ({k} : Finset (Fin (n + 2))).piecewise zSnd zFst =
      k.insertNth ⟨0, (z k).snd⟩ (fun r ↦ ⟨k.removeNth (SemiDirectPreLie.fst ∘ z) r, 0⟩) := by
    ext i <;> induction i using k.succAboveCases with
      | x => simp [zSnd]
      | p r => simp [Fin.succAbove_ne, zFst, Fin.removeNth_apply]
  have hsnoc : ω (k.insertNth ⟨0, (z k).snd⟩
      (fun r ↦ ⟨k.removeNth (SemiDirectPreLie.fst ∘ z) r, 0⟩)) =
      (-1 : ℤ) ^ ((n + 1) - (k : ℕ)) •
        ω (snocZero (k.removeNth (SemiDirectPreLie.fst ∘ z)) (z k).snd) := by
    rw [ω.map_insertNth]
    have hlast : ω (snocZero (k.removeNth (SemiDirectPreLie.fst ∘ z)) (z k).snd) =
        (-1 : ℤ) ^ (n + 1) • ω (Matrix.vecCons ⟨0, (z k).snd⟩
          (fun r ↦ ⟨k.removeNth (SemiDirectPreLie.fst ∘ z) r, 0⟩)) := by
      unfold snocZero; rw [← Fin.insertNth_last']; exact ω.map_insertNth _ _ _
    have hvec : ω (Matrix.vecCons ⟨0, (z k).snd⟩
        (fun r ↦ ⟨k.removeNth (SemiDirectPreLie.fst ∘ z) r, 0⟩)) =
        (-1 : ℤ) ^ (n + 1) • ω (snocZero (k.removeNth (SemiDirectPreLie.fst ∘ z)) (z k).snd) := by
      rw [hlast, smul_smul, ← pow_add, show (n + 1) + (n + 1) = 2 * (n + 1) by omega, pow_mul]
      simp
    rw [hvec, smul_smul, mul_comm ((-1 : ℤ) ^ (k : ℕ)), neg_one_pow_mul_eq_sub]
  rw [hpiece, hsnoc, SemiDirectMod.zsmul_snd, ← dPreLie_apply_ce]

private lemma d_ce_phiDiag_fst_eq [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : preLieCochain R A W (n + 1)) (z : Fin (n + 2) → SemiDirectPreLie A) :
    (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta) (n + 1)
      (phiDiag theta vartheta f) z).fst =
      (phiDiag theta vartheta (dPreLie theta vartheta (n + 1) f) z).fst := by
  let v := SemiDirectPreLie.fst ∘ z
  let u := SemiDirectPreLie.diagLieHom (R := R) ∘ v
  have hfst_eq : (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A)
        (SemiDirectMod theta vartheta) (n + 1) (phiDiag theta vartheta f) z).fst =
      (TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A)
        (SemiDirectMod theta vartheta) (n + 1) (phiDiag theta vartheta f) u).fst := by
    rw [TauCeti.LieModule.Cohomology.d_succ_apply, TauCeti.LieModule.Cohomology.d_succ_apply,
      SemiDirectMod.add_fst, SemiDirectMod.add_fst]
    simp only [SemiDirectMod.sum_fst]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hrem : SemiDirectPreLie.fst ∘ Matrix.vecCons ⁅z i.castSucc, z j.succ⁆
        (j.removeNth (i.castSucc.removeNth z)) =
        SemiDirectPreLie.fst ∘ Matrix.vecCons ⁅u i.castSucc, u j.succ⁆
          (j.removeNth (i.castSucc.removeNth u)) := by
      ext r; cases r using Fin.cases with
      | zero => simp [Matrix.vecCons, u, v]
      | succ r => simp [Matrix.vecCons, Fin.removeNth_apply, u, v]
    simp [SemiDirectMod.zsmul_fst, phiAlt_fst, hrem]
  rw [hfst_eq, d_ce_phiDiag_fst_eq_snd_diag, d_ce_phiDiag_snd_eq]
  have hfst_u : SemiDirectPreLie.fst ∘ u = v := rfl
  rw [phiDiag_apply, phiAlt_snd, phiAlt_fst, hfst_u, skew_apply]; rfl

private lemma d_ce_phiDiag_eq [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : preLieCochain R A W (n + 1)) :
    TauCeti.LieModule.Cohomology.d R (SemiDirectPreLie A) (SemiDirectMod theta vartheta) (n + 1)
      (phiDiag theta vartheta f) = phiDiag theta vartheta (dPreLie theta vartheta (n + 1) f) := by
  ext z
  · exact d_ce_phiDiag_fst_eq theta vartheta f z
  · exact d_ce_phiDiag_snd_eq theta vartheta f z

/-- The Dzhumadil'daev pre-Lie differential squares to zero: `d^{n+1} (d^n f) = 0`. -/
theorem dPreLie_dPreLie [IsLeftPreLieModule theta vartheta] (n : ℕ)
    (f : preLieCochain R A W n) :
    dPreLie theta vartheta (n + 1) (dPreLie theta vartheta n f) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    ext x y
    rw [dPreLie_apply_ce, ← d_ce_phiDiag_eq, TauCeti.LieModule.Cohomology.d_d]
    rfl

/-- Composition form of `dPreLie_dPreLie`: `d^{n+1} ∘ₗ d^n = 0`. -/
theorem dPreLie_comp_dPreLie [IsLeftPreLieModule theta vartheta] (n : ℕ) :
    (dPreLie theta vartheta (n + 1)).comp (dPreLie theta vartheta n) = 0 :=
  LinearMap.ext (dPreLie_dPreLie theta vartheta n)

/-! ### 5. The Pre-Lie Cochain Complex and Cohomology -/

/-- The Dzhumadil'daev pre-Lie cochain complex of `A` with coefficients in the left pre-Lie
bimodule `(theta, vartheta)`, as a `CochainComplex (ModuleCat R) ℕ`. -/
noncomputable def cochainComplex [IsLeftPreLieModule theta vartheta] :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (preLieCochain R A W n))
    (fun n ↦ ModuleCat.ofHom (dPreLie theta vartheta n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, dPreLie_comp_dPreLie, ModuleCat.ofHom_zero]

/-- Degree-`n` term of `cochainComplex theta vartheta`. -/
@[simp]
theorem cochainComplex_X [IsLeftPreLieModule theta vartheta] (n : ℕ) :
    (cochainComplex theta vartheta).X n = ModuleCat.of R (preLieCochain R A W n) :=
  rfl

/-- Differential of `cochainComplex theta vartheta` from degree `n` to degree `n + 1`. -/
@[simp]
theorem cochainComplex_d_succ [IsLeftPreLieModule theta vartheta] (n : ℕ) :
    (cochainComplex theta vartheta).d n (n + 1) = ModuleCat.ofHom (dPreLie theta vartheta n) := by
  dsimp only [cochainComplex]
  simp

/-- The `n`-th Dzhumadil'daev pre-Lie cohomology module of `A` with coefficients in
`(theta, vartheta)`. -/
noncomputable abbrev cohomology [IsLeftPreLieModule theta vartheta] (n : ℕ) : ModuleCat R :=
  (cochainComplex theta vartheta).homology n

/-- Any `(n + 1)`-cocycle in `ker (dPreLie (n + 1))` not in `range (dPreLie n)` witnesses
nontriviality of `cohomology theta vartheta (n + 1)`. -/
theorem nontrivial_cohomology_of_exists [IsLeftPreLieModule theta vartheta] {n : ℕ}
    (f : preLieCochain R A W (n + 1)) (hf_ker : dPreLie theta vartheta (n + 1) f = 0)
    (hf_not_range : f ∉ LinearMap.range (dPreLie theta vartheta n)) :
    Nontrivial (cohomology theta vartheta (n + 1)) := by
  let K := cochainComplex theta vartheta
  let S' := K.sc' n (n + 1) (n + 2)
  let eHom : cohomology theta vartheta (n + 1) ≃ₗ[R] S'.moduleCatLeftHomologyData.H :=
    (K.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫
      S'.moduleCatHomologyIso).toLinearEquiv
  have hker : S'.g.hom f = 0 := by
    change K.d (n + 1) (n + 2) f = 0; rw [cochainComplex_d_succ]; exact hf_ker
  let q : LinearMap.ker S'.g.hom ⧸ LinearMap.range S'.moduleCatToCycles :=
    Submodule.Quotient.mk ⟨f, hker⟩
  have hq : q ≠ 0 := by
    rintro h0; rw [Submodule.Quotient.mk_eq_zero] at h0; obtain ⟨g, hg⟩ := h0
    apply hf_not_range; refine ⟨g, ?_⟩
    have hg1 := congrArg Subtype.val hg; change (K.d n (n + 1)) g = f at hg1
    rwa [cochainComplex_d_succ] at hg1
  have : Nontrivial S'.moduleCatLeftHomologyData.H := ⟨⟨q, 0, hq⟩⟩
  exact eHom.symm.injective.nontrivial

end Differential

/-! ### 6. Concrete `[Nontrivial R]` Separation Witnesses -/

section Witnesses

/-- Left pre-Lie ring instance on `BilinAlg (nonAssocLeftSymmMul R)`. -/
scoped instance instLeftPreLieRingNonAssocWitness {R : Type*} [CommRing R] :
    LeftPreLieRing (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) :=
  LinearMap.BilinAlg.leftPreLieRing (LinearMap.isLeftSymmetric_nonAssocLeftSymmMul R)

/-- Left pre-Lie algebra instance on `BilinAlg (nonAssocLeftSymmMul R)`. -/
scoped instance instLeftPreLieAlgebraNonAssocWitness {R : Type*} [CommRing R] :
    LeftPreLieAlgebra R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) :=
  LinearMap.BilinAlg.leftPreLieAlgebra (LinearMap.isLeftSymmetric_nonAssocLeftSymmMul R)

private def witnessG₀ (R : Type*) [CommRing R] :
    LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R) →ₗ[R]
      LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R) where
  toFun u := ⟨(0, u.val.2)⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp]
private lemma witnessG₀_val {R : Type*} [CommRing R]
    (u : LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) :
    (witnessG₀ R u).val = (0, u.val.2) := rfl

private def witnessB (R : Type*) [CommRing R] :
    LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R) →ₗ[R]
      LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R) →ₗ[R]
      LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R) where
  toFun u :=
    { toFun := fun v ↦ ⟨(0, u.val.2 * v.val.1)⟩
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc]

@[simp]
private lemma witnessB_val {R : Type*} [CommRing R]
    (u v : LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) :
    (witnessB R u v).val = (0, u.val.2 * v.val.1) := rfl

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`,
`LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)` is a genuinely non-associative left pre-Lie
algebra. -/
theorem nonAssocWitness_not_isAssociative :
    ∃ x y z : LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R),
      (x * y) * z ≠ x * (y * z) := by
  refine ⟨⟨(1, 0)⟩, ⟨(1, 0)⟩, ⟨(0, 1)⟩, fun h ↦ ?_⟩
  have heq := congrArg (fun u : LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R) ↦ u.val.2) h
  simp only [LinearMap.BilinAlg.mul_val, LinearMap.nonAssocLeftSymmMul_apply,
    mul_zero, mul_one] at heq
  exact zero_ne_one heq

/-- Over any nontrivial commutative ring `R`, the degree-`1` Dzhumadil'daev differential of
`LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)` with adjoint coefficients is nonzero. -/
theorem nonAssocWitness_dPreLie_one_ne_zero :
    dPreLie (A := LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
      (LinearMap.mul R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)))
      (LinearMap.mul R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))).flip 1 ≠ 0 := by
  let f : preLieCochain R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
      (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) 1 :=
    AlternatingMap.constOfIsEmpty R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) (Fin 0)
      (LinearMap.id : LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R) →ₗ[R]
        LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
  intro h
  have hval : (dPreLie (A := LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
      (LinearMap.mul R _) (LinearMap.mul R _).flip 1 f
      ![⟨(1, 0)⟩] ⟨(0, 1)⟩).val.2 = 0 := by rw [h]; rfl
  rw [dPreLie_one_apply] at hval
  change ((⟨(1, 0)⟩ : LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) * ⟨(0, 1)⟩ +
      ⟨(1, 0)⟩ * ⟨(0, 1)⟩ - ⟨(1, 0)⟩ * ⟨(0, 1)⟩).val.2 = 0 at hval
  rw [add_sub_cancel_right, LinearMap.BilinAlg.mul_val,
    LinearMap.nonAssocLeftSymmMul_apply, one_mul] at hval
  exact one_ne_zero hval

/-- Over any nontrivial commutative ring `R`, the degree-`1` Dzhumadil'daev pre-Lie cohomology of
`LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)` with adjoint coefficients is nontrivial. -/
theorem nonAssocWitness_nontrivial_cohomology_one :
    Nontrivial (cohomology (A := LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
      (LinearMap.mul R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)))
      (LinearMap.mul R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))).flip 1) := by
  let f₀ : preLieCochain R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
      (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) 1 :=
    AlternatingMap.constOfIsEmpty R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
      (Fin 0) (witnessG₀ R)
  refine nontrivial_cohomology_of_exists _ _ f₀ ?_ ?_
  · apply AlternatingMap.ext; intro x; apply LinearMap.ext; intro y
    rw [dPreLie_one_apply]
    ext <;> simp [f₀]
  · rintro ⟨z, hz⟩
    have h0 : f₀ = 0 := by simpa [dPreLie_zero] using hz.symm
    have hval := congrArg (fun ρ : preLieCochain R
        (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
        (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) 1 ↦ (ρ ![] ⟨(0, 1)⟩).val.2) h0
    change (witnessG₀ R ⟨(0, 1)⟩).val.2 =
      ((0 : preLieCochain R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
        (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) 1) ![] ⟨(0, 1)⟩).val.2 at hval
    simp only [witnessG₀_val, zero_apply, LinearMap.zero_apply, LinearMap.BilinAlg.zero_val,
      Prod.snd_zero] at hval
    exact one_ne_zero hval

private lemma sum_fin_zero_add_two {M : Type*} [AddCommMonoid M] (g : Fin (0 + 2) → M) :
    (∑ i : Fin (0 + 2), g i) = g 0 + g 1 :=
  Fin.sum_univ_two g

private lemma sum_fin_zero_add_one {M : Type*} [AddCommMonoid M] (g : Fin (0 + 1) → M) :
    (∑ i : Fin (0 + 1), g i) = g 0 :=
  Fin.sum_univ_one g

/-- Over any nontrivial commutative ring `R`, the degree-`2` Dzhumadil'daev pre-Lie cohomology of
`LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)` with adjoint coefficients is nontrivial. -/
theorem nonAssocWitness_nontrivial_cohomology_two :
    Nontrivial (cohomology (A := LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
      (LinearMap.mul R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)))
      (LinearMap.mul R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))).flip 2) := by
  let f₂ : preLieCochain R (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
      (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) 2 :=
    { toMultilinearMap :=
        { toFun := fun x ↦ witnessB R (x 0)
          map_update_add' := fun x i _ _ ↦ by rw [Fin.eq_zero i]; simp
          map_update_smul' := fun x i _ _ ↦ by rw [Fin.eq_zero i]; simp }
      map_eq_zero_of_eq' := fun _ i j _ hij ↦ absurd (Subsingleton.elim i j) hij }
  refine nontrivial_cohomology_of_exists _ _ f₂ ?_ ?_
  · apply AlternatingMap.ext; intro x; apply LinearMap.ext; intro y
    change dPreLie (A := LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
      (LinearMap.mul R (LinearMap.nonAssocLeftSymmMul R).BilinAlg)
      (LinearMap.mul R (LinearMap.nonAssocLeftSymmMul R).BilinAlg).flip (0 + 2) f₂ x y =
      0
    rw [dPreLie_succ_apply]
    have hIci : Finset.Ici (0 : Fin (0 + 1)) = {0} := by
      ext j; rw [Fin.eq_zero j]; simp
    rw [sum_fin_zero_add_two, sum_fin_zero_add_two, sum_fin_zero_add_two, sum_fin_zero_add_one,
      hIci, Finset.sum_singleton]
    ext
    · simp [f₂]
    · simp only [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.sub_val,
        LinearMap.BilinAlg.mul_val, LinearMap.nonAssocLeftSymmMul_apply, Prod.snd_add,
        Prod.snd_sub, Prod.snd_zero, LinearMap.BilinAlg.zero_val, Fin.val_zero, pow_zero,
        one_smul, Fin.val_one, pow_one, neg_one_smul, LinearMap.BilinAlg.neg_val, Prod.snd_neg,
        zero_add, Fin.castSucc_zero, Fin.succ_zero_eq_one, LinearMap.mul_apply',
        LinearMap.flip_apply]
      have htail : Fin.tail x 0 = x 1 := rfl
      have hrem1 : (1 : Fin 2).removeNth x 0 = x 0 := by
        rw [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt _ _ (by decide), Fin.castSucc_zero]
      simp [f₂, Ring.lie_def, htail, hrem1]
      ring
  · rintro ⟨g, hg⟩
    let e₁ : LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R) := ⟨(1, 0)⟩
    let e₂ : LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R) := ⟨(0, 1)⟩
    have hval := congrArg (fun ρ : preLieCochain R
        (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R))
        (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul R)) 2 ↦ (ρ ![e₂] e₁).val.2) hg
    rw [dPreLie_one_apply] at hval
    simp only [LinearMap.mul_apply', LinearMap.flip_apply, Matrix.cons_val_zero,
      LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
      LinearMap.nonAssocLeftSymmMul_apply, Prod.snd_sub, Prod.snd_add] at hval
    have he₂ : e₂ * e₁ = 0 := by ext <;> simp [e₁, e₂]
    rw [he₂, map_zero, LinearMap.BilinAlg.zero_val, Prod.snd_zero, sub_zero] at hval
    have h1 : e₂.val.1 = 0 := rfl
    have h2 : e₁.val.2 = 0 := rfl
    rw [h1, h2, zero_mul, mul_zero, zero_add] at hval
    have h3 : (witnessB R e₂ e₁).val.2 = 1 := by simp [e₁, e₂]
    change _ = (witnessB R e₂ e₁).val.2 at hval
    exact zero_ne_one (hval.trans h3)

end Witnesses

end LeftPreLieAlgebra
