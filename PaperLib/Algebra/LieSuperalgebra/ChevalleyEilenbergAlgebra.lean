module

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import PaperLib.Algebra.LieSuperalgebra.ExteriorPairing
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The Chevalley–Eilenberg Exterior Differential Graded Algebra

This module constructs the Chevalley–Eilenberg exterior commutative differential graded algebra on
`ExteriorAlgebra R (Module.Dual R 𝔪)` for any Lie `R`-algebra `𝔪` over a commutative ring `R`
admitting a finite totally ordered basis `b : Module.Basis ι R 𝔪`, proved under standard Lean
axioms:

1. **Degree-one coboundary and basis invariance** (`ChevalleyEilenberg.oneDiff`):
   for `α : Module.Dual R 𝔪`, `oneDiff b α ∈ ⋀[R]^2 (Module.Dual R 𝔪)` is characterized by the
   natural exterior pairing identity `⟨oneDiff b α, x ∧ y⟩ = -α ⁅x, y⁆` (`oneDiff_pairing`) and is
   therefore independent of the choice of finite ordered basis (`oneDiff_eq`).
2. **Odd graded derivation extension** (`ChevalleyEilenberg.diff`):
   lifting `α ↦ (ι α, oneDiff b α)` into a twisted square-zero jet algebra produces the unique odd
   graded derivation `diff b` extending `oneDiff b`, shifting `ℕ`- and `ℤ`-degrees by `+1`, and
   enjoying full basis invariance (`diff_eq`).
3. **Square-zero coboundary and CDGA structure** (`ChevalleyEilenberg.diff_comp_self`,
   `ChevalleyEilenberg.isDGAlgebra`, `ChevalleyEilenberg.isCommDGAlgebra`):
   evaluating `diff b` of any `2`-form against a decomposable `3`-vector (`diff_twoForm_pairing`)
   reduces `d (d (ι α)) = 0` to the Jacobi identity of `𝔪`; graded Leibniz induction then yields
   `d ∘ d = 0` and the full Koszul commutative differential graded `R`-algebra structure.
4. **Abelian vanishing characterization and non-abelian rank-two affine witness**:
   `diff b = 0 ↔ IsLieAbelian 𝔪` (`diff_eq_zero_iff_isLieAbelian`),
   `diff_ne_zero_of_not_isLieAbelian`, and an explicit rank-`2` affine Lie algebra
   (`⁅b 0, b 1⁆ = b 1`) with `diff b ≠ 0` over any nontrivial commutative ring `R`
   (`exists_rank_two_lieAlgebra_diff_ne_zero`).

## Main declarations

* `ChevalleyEilenberg.oneDiff`, `ChevalleyEilenberg.oneDiff_def`,
  `ChevalleyEilenberg.oneDiff_mem`, `ChevalleyEilenberg.oneDiff_mem_integerGrading`,
  `ChevalleyEilenberg.oneDiff_pairing`, `ChevalleyEilenberg.oneDiff_eq`.
* `ChevalleyEilenberg.diff`, `ChevalleyEilenberg.diff_one`,
  `ChevalleyEilenberg.diff_algebraMap`, `ChevalleyEilenberg.diff_ι`,
  `ChevalleyEilenberg.diff_ι_pairing`, `ChevalleyEilenberg.diff_mul`,
  `ChevalleyEilenberg.diff_mul_of_mem_exteriorPower`,
  `ChevalleyEilenberg.diff_mul_of_mem_integerGrading`, `ChevalleyEilenberg.diff_unique`,
  `ChevalleyEilenberg.diff_mem_exteriorPower`, `ChevalleyEilenberg.diff_mem`,
  `ChevalleyEilenberg.diff_eq`.
* `ChevalleyEilenberg.diff_twoForm_pairing`, `ChevalleyEilenberg.diff_diff_apply`,
  `ChevalleyEilenberg.diff_comp_self`, `ChevalleyEilenberg.isDGAlgebra`,
  `ChevalleyEilenberg.isCommDGAlgebra`.
* `ChevalleyEilenberg.oneDiff_eq_zero_of_isLieAbelian`,
  `ChevalleyEilenberg.diff_eq_zero_of_isLieAbelian`,
  `ChevalleyEilenberg.oneDiff_eq_zero_iff_isLieAbelian`,
  `ChevalleyEilenberg.diff_eq_zero_iff_isLieAbelian`,
  `ChevalleyEilenberg.diff_ne_zero_of_not_isLieAbelian`,
  `ChevalleyEilenberg.exists_rank_two_lieAlgebra_diff_ne_zero`.

## References

* Kentaro Mikami, Tadayoshi Mizutani, Hajime Sato, *Poisson-like cohomologies associated with
  some Lie superalgebras*, arXiv:2306.17409 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ExteriorAlgebra

namespace ChevalleyEilenberg

/-! ### 1. Degree-one Chevalley–Eilenberg coboundary, pairing identity, and basis invariance -/

section OneDiff

variable {R 𝔪 ι : Type*} [CommRing R] [LieRing 𝔪] [LieAlgebra R 𝔪]

/-- Degree-one Chevalley–Eilenberg coboundary `d₁ : 𝔪* →ₗ[R] ⋀• 𝔪*` sending `α` to
`∑_{i < j} (-α ⁅b i, b j⁆) • (b* i ∧ b* j)` with respect to a finite totally ordered basis `b`. -/
noncomputable def oneDiff [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) :
    Module.Dual R 𝔪 →ₗ[R] ExteriorAlgebra R (Module.Dual R 𝔪) where
  toFun α := ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
    (-α ⁅b i, b j⁆) •
      (ExteriorAlgebra.ι R (b.dualBasis i) * ExteriorAlgebra.ι R (b.dualBasis j))
  map_add' α₁ α₂ := by
    simp only [LinearMap.add_apply, neg_add, add_smul, Finset.sum_add_distrib]
  map_smul' r α := by
    simp only [LinearMap.smul_apply, smul_eq_mul, ← mul_neg, ← smul_smul, ← Finset.smul_sum,
      RingHom.id_apply]

/-- Explicit ordered-pair basis expansion of `oneDiff b α`. -/
theorem oneDiff_def [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) (α : Module.Dual R 𝔪) :
    oneDiff b α = ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
      (-α ⁅b i, b j⁆) •
        (ExteriorAlgebra.ι R (b.dualBasis i) * ExteriorAlgebra.ι R (b.dualBasis j)) := by
  rfl

/-- Every `oneDiff b α` lies in the second exterior power `⋀[R]^2 (Module.Dual R 𝔪)`. -/
theorem oneDiff_mem [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) (α : Module.Dual R 𝔪) :
    oneDiff b α ∈ ⋀[R]^2 (Module.Dual R 𝔪) := by
  rw [oneDiff_def]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ ?_
  have h2 : ExteriorAlgebra.ι R (b.dualBasis i) * ExteriorAlgebra.ι R (b.dualBasis j) =
      ExteriorAlgebra.ιMulti R 2 ![b.dualBasis i, b.dualBasis j] := by
    simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
  rw [h2]
  exact ExteriorAlgebra.ιMulti_range R 2 ⟨![b.dualBasis i, b.dualBasis j], rfl⟩

/-- Every `oneDiff b α` has integer grade `2` in `TauCeti.ExteriorAlgebra.integerGrading`. -/
theorem oneDiff_mem_integerGrading [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (α : Module.Dual R 𝔪) :
    oneDiff b α ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, TauCeti.ExteriorAlgebra.integerGrading_natCast]
  exact oneDiff_mem b α

private lemma exteriorPairing_oneDiff_basis_lt [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) (α : Module.Dual R 𝔪) {a c : ι} (hac : a < c) :
    ExteriorAlgebra.exteriorPairing R 𝔪 (oneDiff b α)
        (b.ExteriorAlgebra {a, c}) = -α ⁅b a, b c⁆ := by
  rw [oneDiff_def, map_sum, LinearMap.sum_apply, Finset.sum_eq_single a]
  · rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single c]
    · have hdual : ExteriorAlgebra.ι R (b.dualBasis a) *
          ExteriorAlgebra.ι R (b.dualBasis c) =
          b.dualBasis.ExteriorAlgebra {a, c} :=
        (TauCeti.ExteriorAlgebra.basis_pair b.dualBasis hac).symm
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hdual, ExteriorAlgebra.exteriorPairing_basis]
      simp
    · intro j hj hjc
      have haj : a < j := (Finset.mem_filter.mp hj).2
      have hdual : ExteriorAlgebra.ι R (b.dualBasis a) *
          ExteriorAlgebra.ι R (b.dualBasis j) =
          b.dualBasis.ExteriorAlgebra {a, j} :=
        (TauCeti.ExteriorAlgebra.basis_pair b.dualBasis haj).symm
      have hne : ({a, j} : Finset ι) ≠ {a, c} := by
        intro h
        have hmem : j ∈ ({a, c} : Finset ι) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact lt_irrefl _ haj
        · exact hjc rfl
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hdual, ExteriorAlgebra.exteriorPairing_basis,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · intro hc'
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hac⟩) hc'
  · intro i _ hia
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hdual : ExteriorAlgebra.ι R (b.dualBasis i) *
        ExteriorAlgebra.ι R (b.dualBasis j) =
        b.dualBasis.ExteriorAlgebra {i, j} :=
      (TauCeti.ExteriorAlgebra.basis_pair b.dualBasis hij).symm
    have hne : ({i, j} : Finset ι) ≠ {a, c} := by
      intro h
      have hmem : a ∈ ({i, j} : Finset ι) := by rw [h]; simp
      have hmem2 : c ∈ ({i, j} : Finset ι) := by rw [h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hmem2
      rcases hmem with ha1 | ha2
      · exact hia ha1.symm
      · rcases hmem2 with hc1 | hc2
        · exact lt_asymm hac (ha2 ▸ hc1 ▸ hij)
        · exact absurd (ha2.trans hc2.symm) (ne_of_lt hac)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hdual, ExteriorAlgebra.exteriorPairing_basis,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  · simp

/-- Pairing `oneDiff b α` against any decomposable `2`-vector `ι x * ι y` yields `-α ⁅x, y⁆`. -/
@[simp, grind =]
theorem oneDiff_pairing [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (α : Module.Dual R 𝔪) (x y : 𝔪) :
    ExteriorAlgebra.exteriorPairing R 𝔪 (oneDiff b α)
        (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y) = -α ⁅x, y⁆ := by
  have haux : ∀ k l : ι,
      ExteriorAlgebra.exteriorPairing R 𝔪 (oneDiff b α)
          (ExteriorAlgebra.ι R (b k) * ExteriorAlgebra.ι R (b l)) =
        -α ⁅b k, b l⁆ := by
    intro k l
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · rw [(TauCeti.ExteriorAlgebra.basis_pair b hkl).symm,
        exteriorPairing_oneDiff_basis_lt b α hkl]
    · rw [ExteriorAlgebra.ι_sq_zero, map_zero, lie_self, map_zero, neg_zero]
    · have hswap : ExteriorAlgebra.ι R (b k) * ExteriorAlgebra.ι R (b l) =
          -(ExteriorAlgebra.ι R (b l) * ExteriorAlgebra.ι R (b k)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (b k) (b l))
      rw [hswap, map_neg, (TauCeti.ExteriorAlgebra.basis_pair b hlk).symm,
        exteriorPairing_oneDiff_basis_lt b α hlk, (lie_skew (b l) (b k)).symm, map_neg, neg_neg]
  have hx : x = ∑ k : ι, b.repr x k • b k := by conv_lhs => rw [← b.sum_repr x]
  have hy : y = ∑ l : ι, b.repr y l • b l := by conv_lhs => rw [← b.sum_repr y]
  rw [hx, hy]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul, haux, sum_lie, lie_sum, smul_lie, lie_smul,
    mul_neg, Finset.sum_neg_distrib]

/-- Basis invariance of `oneDiff`: any two finite totally ordered bases `b₁` and `b₂` of `𝔪`
define the same degree-one coboundary map. -/
theorem oneDiff_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [LinearOrder ι₁]
    [Fintype ι₂] [LinearOrder ι₂]
    (b₁ : Module.Basis ι₁ R 𝔪) (b₂ : Module.Basis ι₂ R 𝔪) :
    oneDiff b₁ = oneDiff b₂ := by
  refine LinearMap.ext fun α ↦ sub_eq_zero.mp
    (ExteriorAlgebra.exteriorPairing_left_nondegenerate b₁ fun U ↦ ?_)
  have hrep : U = ∑ s : Finset ι₁, b₁.ExteriorAlgebra.repr U s • b₁.ExteriorAlgebra s := by
    simp
  rw [hrep, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  suffices h0 : ExteriorAlgebra.exteriorPairing R 𝔪 (oneDiff b₁ α - oneDiff b₂ α)
      (b₁.ExteriorAlgebra s) = 0 by
    rw [h0, mul_zero]
  by_cases hs : s.card = 2
  · have hlen : (s.sort (· ≤ ·)).length = 2 := by
      rw [s.length_sort (· ≤ ·), hs]
    rcases hlist : s.sort (· ≤ ·) with _ | ⟨i₀, _ | ⟨i₁, _ | l⟩⟩
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · rw [b₁.exteriorAlgebra_eq_prod_map_sort, hlist]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_sub,
        LinearMap.sub_apply, oneDiff_pairing, sub_self]
    · simp [hlist] at hlen
  · exact ExteriorAlgebra.exteriorPairing_of_mem_exteriorPower_ne b₁
      (Submodule.sub_mem _ (oneDiff_mem b₁ α) (oneDiff_mem b₂ α)) hs

end OneDiff

/-! ### 2. Odd graded derivation extension via the jet algebra -/

section JetAndDiff

private structure SuperDerivJet (A : Type*) where
  fst : A
  snd : A

@[ext]
private lemma SuperDerivJet.ext {A : Type*} {p q : SuperDerivJet A}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; simp_all

private def superDerivJetEquiv (A : Type*) : SuperDerivJet A ≃ A × A where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instAddCommGroupSuperDerivJet {A : Type*} [AddCommGroup A] :
    AddCommGroup (SuperDerivJet A) :=
  (superDerivJetEquiv A).addCommGroup

private instance instModuleSuperDerivJet {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] :
    Module R (SuperDerivJet A) :=
  AddEquiv.module R ⟨superDerivJetEquiv A, fun _ _ ↦ rfl⟩

@[simp]
private lemma SuperDerivJet.fst_zero {A : Type*} [AddCommGroup A] :
    (0 : SuperDerivJet A).fst = 0 := rfl

@[simp]
private lemma SuperDerivJet.snd_zero {A : Type*} [AddCommGroup A] :
    (0 : SuperDerivJet A).snd = 0 := rfl

@[simp]
private lemma SuperDerivJet.fst_add {A : Type*} [AddCommGroup A] (p q : SuperDerivJet A) :
    (p + q).fst = p.fst + q.fst := rfl

@[simp]
private lemma SuperDerivJet.snd_add {A : Type*} [AddCommGroup A] (p q : SuperDerivJet A) :
    (p + q).snd = p.snd + q.snd := rfl

@[simp]
private lemma SuperDerivJet.fst_smul {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (r : R) (p : SuperDerivJet A) :
    (r • p).fst = r • p.fst := rfl

@[simp]
private lemma SuperDerivJet.snd_smul {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (r : R) (p : SuperDerivJet A) :
    (r • p).snd = r • p.snd := rfl

private instance instMulSuperDerivJet {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    Mul (SuperDerivJet (ExteriorAlgebra R M)) where
  mul p q := ⟨p.fst * q.fst, p.snd * q.fst +
    CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) p.fst * q.snd⟩

private instance instOneSuperDerivJet {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    One (SuperDerivJet (ExteriorAlgebra R M)) where
  one := ⟨1, 0⟩

@[simp]
private lemma SuperDerivJet.fst_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p q : SuperDerivJet (ExteriorAlgebra R M)) :
    (p * q).fst = p.fst * q.fst := rfl

@[simp]
private lemma SuperDerivJet.snd_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p q : SuperDerivJet (ExteriorAlgebra R M)) :
    (p * q).snd = p.snd * q.fst +
      CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) p.fst * q.snd := rfl

@[simp]
private lemma SuperDerivJet.fst_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    (1 : SuperDerivJet (ExteriorAlgebra R M)).fst = 1 := rfl

@[simp]
private lemma SuperDerivJet.snd_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    (1 : SuperDerivJet (ExteriorAlgebra R M)).snd = 0 := rfl

private instance instRingSuperDerivJet {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    Ring (SuperDerivJet (ExteriorAlgebra R M)) where
  left_distrib a b c := by
    ext <;> simp only [SuperDerivJet.fst_mul, SuperDerivJet.snd_mul, SuperDerivJet.fst_add,
      SuperDerivJet.snd_add, mul_add]
    abel
  right_distrib a b c := by
    ext <;> simp only [SuperDerivJet.fst_mul, SuperDerivJet.snd_mul, SuperDerivJet.fst_add,
      SuperDerivJet.snd_add, add_mul, map_add]
    abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_assoc a b c := by
    ext <;> simp only [SuperDerivJet.fst_mul, SuperDerivJet.snd_mul, map_mul, mul_add, add_mul,
      mul_assoc]
    abel

private instance instAlgebraSuperDerivJet {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] :
    Algebra R (SuperDerivJet (ExteriorAlgebra R M)) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R (ExteriorAlgebra R M) r, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun r s ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun r s ↦ by ext <;> simp }
  smul := (· • ·)
  commutes' r p := by
    ext <;> simp [Algebra.commutes]
  smul_def' r p := by
    ext <;> simp [Algebra.smul_def]

variable {R 𝔪 ι : Type*} [CommRing R] [LieRing 𝔪] [LieAlgebra R 𝔪]

private lemma ι_comm_ι_mul_ι {M : Type*} [AddCommGroup M] [Module R M] (α β₁ β₂ : M) :
    (ExteriorAlgebra.ι R β₁ * ExteriorAlgebra.ι R β₂) * ExteriorAlgebra.ι R α =
      ExteriorAlgebra.ι R α * (ExteriorAlgebra.ι R β₁ * ExteriorAlgebra.ι R β₂) := by
  calc
    (ExteriorAlgebra.ι R β₁ * ExteriorAlgebra.ι R β₂) * ExteriorAlgebra.ι R α
      = ExteriorAlgebra.ι R β₁ * (ExteriorAlgebra.ι R β₂ * ExteriorAlgebra.ι R α) :=
          mul_assoc _ _ _
    _ = ExteriorAlgebra.ι R β₁ * (-(ExteriorAlgebra.ι R α * ExteriorAlgebra.ι R β₂)) := by
          rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap β₂ α)]
    _ = -((ExteriorAlgebra.ι R β₁ * ExteriorAlgebra.ι R α) * ExteriorAlgebra.ι R β₂) := by
          rw [mul_neg, mul_assoc]
    _ = -((-(ExteriorAlgebra.ι R α * ExteriorAlgebra.ι R β₁)) * ExteriorAlgebra.ι R β₂) := by
          rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap β₁ α)]
    _ = ExteriorAlgebra.ι R α * (ExteriorAlgebra.ι R β₁ * ExteriorAlgebra.ι R β₂) := by
          rw [neg_mul, neg_neg, mul_assoc]

private lemma oneDiff_mul_ι_comm [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) (α γ : Module.Dual R 𝔪) :
    oneDiff b α * ExteriorAlgebra.ι R γ = ExteriorAlgebra.ι R γ * oneDiff b α := by
  simp only [oneDiff_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ι_comm_ι_mul_ι]

private noncomputable def diffJetAlgHom [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) :
    ExteriorAlgebra R (Module.Dual R 𝔪) →ₐ[R]
      SuperDerivJet (ExteriorAlgebra R (Module.Dual R 𝔪)) :=
  ExteriorAlgebra.lift R
    ⟨{ toFun := fun α ↦ ⟨ExteriorAlgebra.ι R α, oneDiff b α⟩
       map_add' := fun α₁ α₂ ↦ by ext <;> simp
       map_smul' := fun r α ↦ by ext <;> simp },
     fun α ↦ by
       ext
       · simp
       · simp only [SuperDerivJet.snd_mul, LinearMap.coe_mk, AddHom.coe_mk]
         change oneDiff b α * ExteriorAlgebra.ι R α +
           CliffordAlgebra.involute (Q := (0 : QuadraticForm R (Module.Dual R 𝔪)))
             (ExteriorAlgebra.ι R α) * oneDiff b α = 0
         rw [CliffordAlgebra.involute_ι, neg_mul, oneDiff_mul_ι_comm b α α, add_neg_cancel]⟩

@[simp]
private lemma diffJetAlgHom_fst [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (Ω : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    (diffJetAlgHom b Ω).fst = Ω := by
  induction Ω using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; rfl
  | ι α => simp [diffJetAlgHom]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

/-- Chevalley–Eilenberg exterior differential
`d : ExteriorAlgebra R (Module.Dual R 𝔪) →ₗ[R] ExteriorAlgebra R (Module.Dual R 𝔪)` extending
`oneDiff b` as an odd graded derivation. -/
noncomputable def diff [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) :
    ExteriorAlgebra R (Module.Dual R 𝔪) →ₗ[R] ExteriorAlgebra R (Module.Dual R 𝔪) where
  toFun Ω := (diffJetAlgHom b Ω).snd
  map_add' Ω₁ Ω₂ := by simp
  map_smul' r Ω := by simp

/-- The Chevalley–Eilenberg differential vanishes on `1`. -/
@[simp, grind =]
theorem diff_one [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) :
    diff b (1 : ExteriorAlgebra R (Module.Dual R 𝔪)) = 0 := by
  simp [diff]

/-- The Chevalley–Eilenberg differential vanishes on scalar `0`-forms `algebraMap R _ r`. -/
@[simp, grind =]
theorem diff_algebraMap [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) (r : R) :
    diff b (algebraMap R (ExteriorAlgebra R (Module.Dual R 𝔪)) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, diff_one, smul_zero]

/-- On `1`-forms `ι R α`, `diff b` agrees with `oneDiff b α`. -/
@[simp, grind =]
theorem diff_ι [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) (α : Module.Dual R 𝔪) :
    diff b (ExteriorAlgebra.ι R α) = oneDiff b α := by
  simp [diff, diffJetAlgHom]

/-- Pairing `diff b (ι R α)` against `ι R x * ι R y` recovers `-α ⁅x, y⁆`. -/
theorem diff_ι_pairing [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (α : Module.Dual R 𝔪) (x y : 𝔪) :
    ExteriorAlgebra.exteriorPairing R 𝔪 (diff b (ExteriorAlgebra.ι R α))
      (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y) = -α ⁅x, y⁆ := by
  simp

/-- Odd derivation (graded Leibniz) rule for `diff b` expressed via `CliffordAlgebra.involute`. -/
theorem diff_mul [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (x y : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    diff b (x * y) =
      diff b x * y +
        CliffordAlgebra.involute (Q := (0 : QuadraticForm R (Module.Dual R 𝔪))) x * diff b y := by
  simp [diff]

/-- Graded Leibniz rule for `diff b` when the left factor `x` lies in `⋀[R]^k (Module.Dual R 𝔪)`. -/
theorem diff_mul_of_mem_exteriorPower [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    {k : ℕ} {x : ExteriorAlgebra R (Module.Dual R 𝔪)} (hx : x ∈ ⋀[R]^k (Module.Dual R 𝔪))
    (y : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    diff b (x * y) = diff b x * y + (-1 : R) ^ k • (x * diff b y) := by
  rw [diff_mul, TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hx, smul_mul_assoc]

/-- Graded Leibniz rule for `diff b` when the left factor `x` has integer grade `p`. -/
theorem diff_mul_of_mem_integerGrading [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    {p : ℤ} {x : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hx : x ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) p)
    (y : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    diff b (x * y) = diff b x * y + p.negOnePow • (x * diff b y) := by
  rw [diff_mul, TauCeti.ExteriorAlgebra.involute_of_mem_integerGrading hx, Units.smul_def,
    smul_mul_assoc, ← Units.smul_def]

/-- Uniqueness of `diff b` as an `R`-linear graded derivation of degree `+1` parity extending
`oneDiff b` on `1`-forms. -/
theorem diff_unique [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (D : ExteriorAlgebra R (Module.Dual R 𝔪) →ₗ[R] ExteriorAlgebra R (Module.Dual R 𝔪))
    (hLeib : ∀ {p : ℤ} {x : ExteriorAlgebra R (Module.Dual R 𝔪)},
      x ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) p →
      ∀ y : ExteriorAlgebra R (Module.Dual R 𝔪),
        D (x * y) = D x * y + p.negOnePow • (x * D y))
    (hι : ∀ α : Module.Dual R 𝔪, D (ExteriorAlgebra.ι R α) = oneDiff b α) :
    D = diff b := by
  have hDmul : ∀ x y : ExteriorAlgebra R (Module.Dual R 𝔪),
      D (x * y) = D x * y +
        CliffordAlgebra.involute (Q := (0 : QuadraticForm R (Module.Dual R 𝔪))) x * D y := by
    intro x y
    induction x using DirectSum.Decomposition.inductionOn
      (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪)) with
    | zero => simp
    | @homogeneous p x =>
      rw [hLeib x.property y, TauCeti.ExteriorAlgebra.involute_of_mem_integerGrading x.property,
        Units.smul_def, smul_mul_assoc, ← Units.smul_def]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [add_mul, map_add, hx₁, hx₂]
      abel
  refine LinearMap.ext fun Ω ↦ ?_
  induction Ω using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [TauCeti.map_algebraMap_of_leibniz
      (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪)) hLeib r, diff_algebraMap]
  | ι α =>
    rw [hι α, diff_ι]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
  | mul x y hx hy =>
    rw [hDmul, diff_mul, hx, hy]

/-- `diff b` maps homogeneous `k`-forms in `⋀[R]^k (Module.Dual R 𝔪)` into
`⋀[R]^(k + 1) (Module.Dual R 𝔪)`. -/
theorem diff_mem_exteriorPower [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    {k : ℕ} {Ω : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hΩ : Ω ∈ ⋀[R]^k (Module.Dual R 𝔪)) :
    diff b Ω ∈ ⋀[R]^(k + 1) (Module.Dual R 𝔪) := by
  rw [← _root_.exteriorPower.ιMulti_span_fixedDegree] at hΩ
  induction hΩ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    induction k with
    | zero =>
      simp only [ExteriorAlgebra.ιMulti_zero_apply, diff_one, zero_mem]
    | succ m ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, diff_mul, diff_ι]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := oneDiff_mem b (v 0)
        have h2 : ExteriorAlgebra.ιMulti R m (Matrix.vecTail v) ∈ ⋀[R]^m (Module.Dual R 𝔪) :=
          ExteriorAlgebra.ιMulti_range R m ⟨Matrix.vecTail v, rfl⟩
        have hm := SetLike.mul_mem_graded h1 h2
        rwa [show (2 + m : ℕ) = m + 1 + 1 by omega] at hm
      · rw [CliffordAlgebra.involute_ι, neg_mul, show (m + 1 + 1 : ℕ) = 1 + (m + 1) by omega]
        exact Submodule.neg_mem _ (SetLike.mul_mem_graded
          (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (v 0)) (ih (Matrix.vecTail v)))
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

/-- `diff b` has degree `+1` on `TauCeti.ExteriorAlgebra.integerGrading`. -/
theorem diff_mem [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    {p : ℤ} {Ω : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hΩ : Ω ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) p) :
    diff b Ω ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (p + 1) := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hp, Submodule.mem_bot] at hΩ
    subst hΩ
    simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    rw [TauCeti.ExteriorAlgebra.integerGrading_natCast] at hΩ
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      TauCeti.ExteriorAlgebra.integerGrading_natCast]
    exact diff_mem_exteriorPower b hΩ

/-- Basis invariance of the Chevalley–Eilenberg differential `diff`: any two finite totally ordered
bases `b₁` and `b₂` of `𝔪` induce the same differential on `ExteriorAlgebra R (Module.Dual R 𝔪)`. -/
theorem diff_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [LinearOrder ι₁]
    [Fintype ι₂] [LinearOrder ι₂]
    (b₁ : Module.Basis ι₁ R 𝔪) (b₂ : Module.Basis ι₂ R 𝔪) :
    diff b₁ = diff b₂ := by
  refine LinearMap.ext fun Ω ↦ ?_
  induction Ω using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι α => rw [diff_ι, diff_ι, oneDiff_eq b₁ b₂]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [diff_mul, diff_mul, hx, hy]

end JetAndDiff

/-! ### 3. Square-zero coboundary identity and commutative DG algebra structure -/

section CDGA

variable {R 𝔪 ι : Type*} [CommRing R] [LieRing 𝔪] [LieAlgebra R 𝔪]

private lemma involute_diff [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (Ω : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    CliffordAlgebra.involute (Q := (0 : QuadraticForm R (Module.Dual R 𝔪))) (diff b Ω) =
      -diff b (CliffordAlgebra.involute (Q := (0 : QuadraticForm R (Module.Dual R 𝔪))) Ω) := by
  induction Ω using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp
  | ι α =>
    simp only [diff_ι, CliffordAlgebra.involute_ι, map_neg, oneDiff_def, map_sum, map_smul,
      map_mul, neg_mul, mul_neg, neg_neg]
  | add x y hx hy =>
    simp only [map_add, hx, hy, neg_add]
  | mul x y hx hy =>
    rw [diff_mul, map_add, map_mul, map_mul, hx, hy, map_mul, diff_mul,
      CliffordAlgebra.involute_involute]
    simp only [mul_neg, neg_mul]
    abel

private lemma exteriorPairing_pair (α β : Module.Dual R 𝔪) (u v : 𝔪) :
    ExteriorAlgebra.exteriorPairing R 𝔪 (ExteriorAlgebra.ι R α * ExteriorAlgebra.ι R β)
        (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) =
      α u * β v - α v * β u := by
  simp only [ExteriorAlgebra.exteriorPairing_apply, ExteriorAlgebra.interiorContract_mul,
    ExteriorAlgebra.interiorContract_ι]
  change ExteriorAlgebra.algebraMapInv
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Module.Dual R 𝔪)))
        (Module.Dual.eval R 𝔪 v)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Module.Dual R 𝔪)))
          (Module.Dual.eval R 𝔪 u)
          (CliffordAlgebra.ι 0 α * CliffordAlgebra.ι 0 β))) = α u * β v - α v * β u
  simp only [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
    CliffordAlgebra.contractLeft_algebraMap, Module.Dual.eval_apply, sub_zero,
    mul_zero, map_sub, map_smul, smul_eq_mul, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply]

private lemma exteriorPairing_wedge_ι_triple (γ₁ γ₂ β : Module.Dual R 𝔪) (x₀ x₁ x₂ : 𝔪) :
    ExteriorAlgebra.exteriorPairing R 𝔪
        ((ExteriorAlgebra.ι R γ₁ * ExteriorAlgebra.ι R γ₂) * ExteriorAlgebra.ι R β)
        (ExteriorAlgebra.ι R x₀ * ExteriorAlgebra.ι R x₁ * ExteriorAlgebra.ι R x₂) =
      ExteriorAlgebra.exteriorPairing R 𝔪 (ExteriorAlgebra.ι R γ₁ * ExteriorAlgebra.ι R γ₂)
          (ExteriorAlgebra.ι R x₀ * ExteriorAlgebra.ι R x₁) * β x₂ -
        ExteriorAlgebra.exteriorPairing R 𝔪 (ExteriorAlgebra.ι R γ₁ * ExteriorAlgebra.ι R γ₂)
          (ExteriorAlgebra.ι R x₀ * ExteriorAlgebra.ι R x₂) * β x₁ +
        ExteriorAlgebra.exteriorPairing R 𝔪 (ExteriorAlgebra.ι R γ₁ * ExteriorAlgebra.ι R γ₂)
          (ExteriorAlgebra.ι R x₁ * ExteriorAlgebra.ι R x₂) * β x₀ := by
  rw [exteriorPairing_pair, exteriorPairing_pair, exteriorPairing_pair]
  simp only [ExteriorAlgebra.exteriorPairing_apply, mul_assoc,
    ExteriorAlgebra.interiorContract_mul, ExteriorAlgebra.interiorContract_ι]
  change ExteriorAlgebra.algebraMapInv
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Module.Dual R 𝔪)))
        (Module.Dual.eval R 𝔪 x₂)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Module.Dual R 𝔪)))
          (Module.Dual.eval R 𝔪 x₁)
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Module.Dual R 𝔪)))
            (Module.Dual.eval R 𝔪 x₀)
            (CliffordAlgebra.ι 0 γ₁ * (CliffordAlgebra.ι 0 γ₂ * CliffordAlgebra.ι 0 β))))) = _
  simp only [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
    CliffordAlgebra.contractLeft_algebraMap, Module.Dual.eval_apply, smul_zero, sub_zero,
    mul_zero, map_sub, map_smul, smul_eq_mul, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

private lemma exteriorPairing_twoForm_wedge_ι_triple (Θ : ExteriorAlgebra R (Module.Dual R 𝔪))
    (hΘ : Θ ∈ ⋀[R]^2 (Module.Dual R 𝔪))
    (β : Module.Dual R 𝔪) (x₀ x₁ x₂ : 𝔪) :
    ExteriorAlgebra.exteriorPairing R 𝔪 (Θ * ExteriorAlgebra.ι R β)
        (ExteriorAlgebra.ι R x₀ * ExteriorAlgebra.ι R x₁ * ExteriorAlgebra.ι R x₂) =
      ExteriorAlgebra.exteriorPairing R 𝔪 Θ
          (ExteriorAlgebra.ι R x₀ * ExteriorAlgebra.ι R x₁) * β x₂ -
        ExteriorAlgebra.exteriorPairing R 𝔪 Θ
          (ExteriorAlgebra.ι R x₀ * ExteriorAlgebra.ι R x₂) * β x₁ +
        ExteriorAlgebra.exteriorPairing R 𝔪 Θ
          (ExteriorAlgebra.ι R x₁ * ExteriorAlgebra.ι R x₂) * β x₀ := by
  rw [← _root_.exteriorPower.ιMulti_span_fixedDegree] at hΘ
  induction hΘ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hv : ExteriorAlgebra.ιMulti R 2 v =
        ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ι R (v 1) := by
      simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
    rw [hv, exteriorPairing_wedge_ι_triple]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]
    ring
  | smul r x _ hx =>
    simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, smul_eq_mul, hx]
    ring

/-- Degree-two Chevalley–Eilenberg coboundary evaluation formula: for any `2`-form
`Θ ∈ ⋀[R]^2 (Module.Dual R 𝔪)` and `x₀, x₁, x₂ : 𝔪`,
`⟨d Θ, x₀ ∧ x₁ ∧ x₂⟩ = -⟨Θ, ⁅x₀, x₁⁆ ∧ x₂⟩ + ⟨Θ, ⁅x₀, x₂⁆ ∧ x₁⟩ - ⟨Θ, ⁅x₁, x₂⁆ ∧ x₀⟩`. -/
theorem diff_twoForm_pairing [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    {Θ : ExteriorAlgebra R (Module.Dual R 𝔪)} (hΘ : Θ ∈ ⋀[R]^2 (Module.Dual R 𝔪))
    (x₀ x₁ x₂ : 𝔪) :
    ExteriorAlgebra.exteriorPairing R 𝔪 (diff b Θ)
        (ExteriorAlgebra.ι R x₀ * ExteriorAlgebra.ι R x₁ * ExteriorAlgebra.ι R x₂) =
      -ExteriorAlgebra.exteriorPairing R 𝔪 Θ
          (ExteriorAlgebra.ι R ⁅x₀, x₁⁆ * ExteriorAlgebra.ι R x₂) +
        ExteriorAlgebra.exteriorPairing R 𝔪 Θ
          (ExteriorAlgebra.ι R ⁅x₀, x₂⁆ * ExteriorAlgebra.ι R x₁) -
        ExteriorAlgebra.exteriorPairing R 𝔪 Θ
          (ExteriorAlgebra.ι R ⁅x₁, x₂⁆ * ExteriorAlgebra.ι R x₀) := by
  rw [← _root_.exteriorPower.ιMulti_span_fixedDegree] at hΘ
  induction hΘ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hv : ExteriorAlgebra.ιMulti R 2 v =
        ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ι R (v 1) := by
      simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
    rw [hv, diff_mul, diff_ι, diff_ι, CliffordAlgebra.involute_ι, neg_mul, map_add, map_neg,
      LinearMap.add_apply, LinearMap.neg_apply, (oneDiff_mul_ι_comm b (v 1) (v 0)).symm,
      exteriorPairing_twoForm_wedge_ι_triple _ (oneDiff_mem b (v 0)),
      exteriorPairing_twoForm_wedge_ι_triple _ (oneDiff_mem b (v 1))]
    simp only [oneDiff_pairing, exteriorPairing_pair]
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
    ring
  | smul r x _ hx =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hx]
    ring

private lemma diff_oneDiff_triple [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) (α : Module.Dual R 𝔪) (x₀ x₁ x₂ : 𝔪) :
    ExteriorAlgebra.exteriorPairing R 𝔪 (diff b (oneDiff b α))
        (ExteriorAlgebra.ι R x₀ * ExteriorAlgebra.ι R x₁ * ExteriorAlgebra.ι R x₂) = 0 := by
  rw [diff_twoForm_pairing b (oneDiff_mem b α) x₀ x₁ x₂]
  simp only [oneDiff_pairing, neg_neg]
  have hlin : α ⁅⁅x₀, x₁⁆, x₂⁆ + -α ⁅⁅x₀, x₂⁆, x₁⁆ - -α ⁅⁅x₁, x₂⁆, x₀⁆ =
      α (⁅⁅x₀, x₁⁆, x₂⁆ - ⁅⁅x₀, x₂⁆, x₁⁆ + ⁅⁅x₁, x₂⁆, x₀⁆) := by
    simp only [map_add, map_sub]
    ring
  have hjac : ⁅⁅x₀, x₁⁆, x₂⁆ - ⁅⁅x₀, x₂⁆, x₁⁆ + ⁅⁅x₁, x₂⁆, x₀⁆ = 0 := by
    have h1 := leibniz_lie x₀ x₁ x₂
    rw [(lie_skew x₀ ⁅x₁, x₂⁆).symm, (lie_skew x₁ ⁅x₀, x₂⁆).symm] at h1
    calc
      ⁅⁅x₀, x₁⁆, x₂⁆ - ⁅⁅x₀, x₂⁆, x₁⁆ + ⁅⁅x₁, x₂⁆, x₀⁆
        = (⁅⁅x₀, x₁⁆, x₂⁆ + -⁅⁅x₀, x₂⁆, x₁⁆) + ⁅⁅x₁, x₂⁆, x₀⁆ := by abel
      _ = -⁅⁅x₁, x₂⁆, x₀⁆ + ⁅⁅x₁, x₂⁆, x₀⁆ := by rw [← h1]
      _ = 0 := neg_add_cancel _
  rw [hlin, hjac, map_zero]

private lemma diff_comp_self_ι [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) (α : Module.Dual R 𝔪) :
    diff b (diff b (ExteriorAlgebra.ι R α)) = 0 := by
  rw [diff_ι]
  refine ExteriorAlgebra.exteriorPairing_left_nondegenerate b fun U ↦ ?_
  have hrep : U = ∑ s : Finset ι, b.ExteriorAlgebra.repr U s • b.ExteriorAlgebra s := by
    simp
  rw [hrep, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  suffices h : ExteriorAlgebra.exteriorPairing R 𝔪 (diff b (oneDiff b α))
      (b.ExteriorAlgebra s) = 0 by
    rw [h, mul_zero]
  by_cases hs : s.card = 3
  · have hlen : (s.sort (· ≤ ·)).length = 3 := by
      rw [s.length_sort (· ≤ ·), hs]
    rcases hlist : s.sort (· ≤ ·) with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | l⟩⟩⟩
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · rw [b.exteriorAlgebra_eq_prod_map_sort, hlist]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
      exact diff_oneDiff_triple b α (b i₀) (b i₁) (b i₂)
    · simp [hlist] at hlen
  · exact ExteriorAlgebra.exteriorPairing_of_mem_exteriorPower_ne b
      (diff_mem_exteriorPower b (oneDiff_mem b α)) hs

/-- Pointwise square-zero identity `diff b (diff b Ω) = 0` for the Chevalley–Eilenberg
differential. -/
@[simp, grind =]
theorem diff_diff_apply [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪)
    (Ω : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    diff b (diff b Ω) = 0 := by
  induction Ω using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp
  | ι α =>
    exact diff_comp_self_ι b α
  | add x y hx hy =>
    simp [hx, hy]
  | mul x y hx hy =>
    rw [diff_mul, map_add, diff_mul, diff_mul, hx, hy, zero_mul, zero_add,
      involute_diff, neg_mul]
    simp only [mul_zero, add_zero, neg_add_cancel]

/-- Operator square-zero identity `diff b ∘ₗ diff b = 0`. -/
@[simp]
theorem diff_comp_self [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) :
    diff b ∘ₗ diff b = 0 :=
  LinearMap.ext (diff_diff_apply b)

/-- `ExteriorAlgebra R (Module.Dual R 𝔪)` equipped with `TauCeti.ExteriorAlgebra.integerGrading`
and `ChevalleyEilenberg.diff b` is a differential graded `R`-algebra. -/
theorem isDGAlgebra [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) :
    TauCeti.IsDGAlgebra (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪))
      (diff b) where
  map_mem hx := diff_mem b hx
  sq_zero := diff_diff_apply b
  leibniz hx y := diff_mul_of_mem_integerGrading b hx y

private lemma mul_comm_of_mem_exteriorPower {M : Type*} [AddCommGroup M] [Module R M]
    {m n : ℕ} {a c : ExteriorAlgebra R M} (ha : a ∈ ⋀[R]^m M) (hc : c ∈ ⋀[R]^n M) :
    a * c = (-1 : R) ^ (m * n) • (c * a) := by
  rw [← _root_.exteriorPower.ιMulti_span_fixedDegree] at ha hc
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    induction hc using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      rw [TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul, Nat.mul_comm]
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => simp [mul_add, add_mul, smul_add, hy₁, hy₂]
    | smul r y _ hy => rw [mul_smul_comm, hy, smul_mul_assoc, smul_comm]
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => simp [add_mul, mul_add, smul_add, hx₁, hx₂]
  | smul r x _ hx => rw [smul_mul_assoc, hx, mul_smul_comm, smul_comm]

/-- `ExteriorAlgebra R (Module.Dual R 𝔪)` equipped with `TauCeti.ExteriorAlgebra.integerGrading`
and `ChevalleyEilenberg.diff b` is a Koszul commutative differential graded `R`-algebra. -/
theorem isCommDGAlgebra [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R 𝔪) :
    TauCeti.IsCommDGAlgebra (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪))
      (diff b) := by
  refine TauCeti.isCommDGAlgebra_iff.mpr ⟨isDGAlgebra b, fun p q a c ha hc ↦ ?_⟩
  rcases lt_or_ge p 0 with hp | hp
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hp, Submodule.mem_bot] at ha
    simp [ha]
  rcases lt_or_ge q 0 with hq | hq
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hq, Submodule.mem_bot] at hc
    simp [hc]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
  rw [TauCeti.ExteriorAlgebra.integerGrading_natCast] at ha hc
  rw [mul_comm_of_mem_exteriorPower ha hc]
  have hneg : (((((m : ℕ) : ℤ) * ((n : ℕ) : ℤ)).negOnePow : ℤ) : R) = (-1 : R) ^ (m * n) := by
    rcases Nat.even_or_odd (m * n) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hz : (m : ℤ) * (n : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hk
      rw [hz, Int.negOnePow_even _ ⟨k, rfl⟩, hk, pow_add, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, Units.val_one, Int.cast_one]
    · have hz : (m : ℤ) * (n : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      rw [hz, Int.negOnePow_odd _ ⟨k, rfl⟩, hk, pow_add, pow_mul, pow_one, neg_one_sq,
        one_pow, one_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, hneg]

end CDGA

/-! ### 4. Abelian vanishing characterization and non-abelian witnesses -/

section AbelianAndWitnesses

variable {R 𝔪 ι : Type*} [CommRing R] [LieRing 𝔪] [LieAlgebra R 𝔪]

/-- When `𝔪` is an abelian Lie algebra, `oneDiff b` vanishes identically. -/
@[simp, grind =]
theorem oneDiff_eq_zero_of_isLieAbelian [IsLieAbelian 𝔪] [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) :
    oneDiff b = 0 := by
  refine LinearMap.ext fun α ↦ ?_
  rw [oneDiff_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [trivial_lie_zero 𝔪 𝔪 (b i) (b j), map_zero, neg_zero, zero_smul]

/-- When `𝔪` is an abelian Lie algebra, the Chevalley–Eilenberg differential `diff b` vanishes
identically. -/
@[simp, grind =]
theorem diff_eq_zero_of_isLieAbelian [IsLieAbelian 𝔪] [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) :
    diff b = 0 := by
  refine LinearMap.ext fun Ω ↦ ?_
  change diff b Ω = 0
  induction Ω using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι α => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [diff_mul, hx, hy]

/-- `oneDiff b = 0` if and only if `𝔪` is an abelian Lie algebra. -/
theorem oneDiff_eq_zero_iff_isLieAbelian [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) :
    oneDiff b = 0 ↔ IsLieAbelian 𝔪 := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ oneDiff_eq_zero_of_isLieAbelian b⟩
  refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
  have hpair := congrArg
    (fun Θ ↦ ExteriorAlgebra.exteriorPairing R 𝔪 Θ
      (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y))
    (LinearMap.congr_fun h (b.coord i))
  simp only [oneDiff_pairing, LinearMap.zero_apply, map_zero, neg_eq_zero,
    Module.Basis.coord_apply] at hpair
  rw [map_zero, zero_apply]
  exact hpair

/-- **Abelian vanishing characterization**: the Chevalley–Eilenberg differential `diff b` vanishes
if and only if `𝔪` is an abelian Lie algebra. -/
theorem diff_eq_zero_iff_isLieAbelian [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) :
    diff b = 0 ↔ IsLieAbelian 𝔪 := by
  refine ⟨fun h ↦ (oneDiff_eq_zero_iff_isLieAbelian b).mp (LinearMap.ext fun α ↦ ?_),
    fun _ ↦ diff_eq_zero_of_isLieAbelian b⟩
  simpa only [diff_ι, LinearMap.zero_apply] using LinearMap.congr_fun h (ExteriorAlgebra.ι R α)

/-- For any non-abelian Lie `R`-algebra `𝔪` with finite ordered basis `b`, the Chevalley–Eilenberg
differential `diff b` is nonzero. -/
theorem diff_ne_zero_of_not_isLieAbelian [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R 𝔪) (h : ¬ IsLieAbelian 𝔪) :
    diff b ≠ 0 :=
  mt (diff_eq_zero_iff_isLieAbelian b).mp h

end AbelianAndWitnesses

section AffineWitness

private structure AffineLie2D (R : Type*) where
  fst : R
  snd : R

@[ext]
private lemma AffineLie2D.ext {R : Type*} {u v : AffineLie2D R}
    (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  cases u; cases v; simp_all

private def affineLie2DEquiv (R : Type*) : AffineLie2D R ≃ (Fin 2 → R) where
  toFun u := ![u.fst, u.snd]
  invFun f := ⟨f 0, f 1⟩
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

private instance instAddCommGroupAffineLie2D {R : Type*} [CommRing R] :
    AddCommGroup (AffineLie2D R) :=
  (affineLie2DEquiv R).addCommGroup

@[simp]
private lemma AffineLie2D.fst_zero {R : Type*} [CommRing R] :
    (0 : AffineLie2D R).fst = 0 := rfl

@[simp]
private lemma AffineLie2D.snd_zero {R : Type*} [CommRing R] :
    (0 : AffineLie2D R).snd = 0 := rfl

@[simp]
private lemma AffineLie2D.fst_add {R : Type*} [CommRing R] (u v : AffineLie2D R) :
    (u + v).fst = u.fst + v.fst := rfl

@[simp]
private lemma AffineLie2D.snd_add {R : Type*} [CommRing R] (u v : AffineLie2D R) :
    (u + v).snd = u.snd + v.snd := rfl

private instance instModuleAffineLie2D {R : Type*} [CommRing R] :
    Module R (AffineLie2D R) :=
  AddEquiv.module R ⟨affineLie2DEquiv R, fun u v ↦ by ext i; fin_cases i <;> rfl⟩

@[simp]
private lemma AffineLie2D.fst_smul {R : Type*} [CommRing R] (r : R) (u : AffineLie2D R) :
    (r • u).fst = r * u.fst := rfl

@[simp]
private lemma AffineLie2D.snd_smul {R : Type*} [CommRing R] (r : R) (u : AffineLie2D R) :
    (r • u).snd = r * u.snd := rfl

private def affineLie2DLinearEquiv (R : Type*) [CommRing R] :
    AffineLie2D R ≃ₗ[R] (Fin 2 → R) where
  toFun := affineLie2DEquiv R
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' r u := by ext i; fin_cases i <;> rfl
  invFun := (affineLie2DEquiv R).symm
  left_inv := (affineLie2DEquiv R).left_inv
  right_inv := (affineLie2DEquiv R).right_inv

private instance instBracketAffineLie2D {R : Type*} [CommRing R] :
    Bracket (AffineLie2D R) (AffineLie2D R) where
  bracket u v := ⟨0, u.fst * v.snd - u.snd * v.fst⟩

@[simp]
private lemma AffineLie2D.fst_bracket {R : Type*} [CommRing R] (u v : AffineLie2D R) :
    ⁅u, v⁆.fst = 0 := rfl

@[simp]
private lemma AffineLie2D.snd_bracket {R : Type*} [CommRing R] (u v : AffineLie2D R) :
    ⁅u, v⁆.snd = u.fst * v.snd - u.snd * v.fst := rfl

private instance instLieRingAffineLie2D {R : Type*} [CommRing R] :
    LieRing (AffineLie2D R) where
  add_lie u v w := by ext <;> simp; ring
  lie_add u v w := by ext <;> simp; ring
  lie_self u := by ext <;> simp; ring
  leibniz_lie u v w := by ext <;> simp; ring

private instance instLieAlgebraAffineLie2D {R : Type*} [CommRing R] :
    LieAlgebra R (AffineLie2D R) where
  lie_smul r u v := by ext <;> simp; ring

universe u in
/-- **Concrete rank-two affine Lie algebra witness**: over every nontrivial commutative ring `R`,
there exists a Lie `R`-algebra `𝔪` free of rank `2` with ordered basis
`b : Module.Basis (Fin 2) R 𝔪` satisfying the affine bracket relation `⁅b 0, b 1⁆ = b 1` and
having nonzero Chevalley–Eilenberg differential `diff b ≠ 0`. -/
theorem exists_rank_two_lieAlgebra_diff_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (𝔪 : Type u) (_ : LieRing 𝔪) (_ : LieAlgebra R 𝔪)
      (b : Module.Basis (Fin 2) R 𝔪),
      diff b ≠ 0 ∧ ⁅b 0, b 1⁆ = b 1 := by
  let b : Module.Basis (Fin 2) R (AffineLie2D R) :=
    (Pi.basisFun R (Fin 2)).map (affineLie2DLinearEquiv R).symm
  have hb0 : b 0 = ⟨1, 0⟩ := by
    rw [show b 0 = (affineLie2DLinearEquiv R).symm (Pi.basisFun R (Fin 2) 0) from
      Module.Basis.map_apply _ _ _, Pi.basisFun_apply]
    change ({ fst := (Pi.single 0 1 : Fin 2 → R) 0,
              snd := (Pi.single 0 1 : Fin 2 → R) 1 } : AffineLie2D R) = ⟨1, 0⟩
    ext <;> simp
  have hb1 : b 1 = ⟨0, 1⟩ := by
    rw [show b 1 = (affineLie2DLinearEquiv R).symm (Pi.basisFun R (Fin 2) 1) from
      Module.Basis.map_apply _ _ _, Pi.basisFun_apply]
    change ({ fst := (Pi.single 1 1 : Fin 2 → R) 0,
              snd := (Pi.single 1 1 : Fin 2 → R) 1 } : AffineLie2D R) = ⟨0, 1⟩
    ext <;> simp
  have hbr : ⁅b 0, b 1⁆ = b 1 := by
    rw [hb0, hb1]
    ext <;> simp
  refine ⟨AffineLie2D R, inferInstance, inferInstance, b, ?_, hbr⟩
  refine diff_ne_zero_of_not_isLieAbelian b fun hAb ↦ ?_
  have hzero : ⁅b 0, b 1⁆ = 0 := trivial_lie_zero _ _ (b 0) (b 1)
  rw [hbr, hb1] at hzero
  exact one_ne_zero (congrArg AffineLie2D.snd hzero)

end AffineWitness

end ChevalleyEilenberg

end
