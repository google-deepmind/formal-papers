module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.LieSuperalgebra.DividedPowerGrassmann

/-!
# Hamiltonian Lie Superalgebras, Symplectic Involution, and Poisson Superbracket

Equips `W_R(m, n)` and `W_R(m, n; t)` with `LieSuperalgebra` instances, develops the symplectic
involution and sign in even dimensions `(2k, 2t)`, defines `D_H` and `{·, ·}`, proves
`[D_H(f), D_H(g)] = D_H({f, g})`, and constructs `H_R(2k, 2t)`, `H̄_R(2k, 2t; t)`,
`H_R(2k, 2t; t)`, and its standard `ℤ`-grading.

## Main declarations

- `instLieSuperalgebraWittGrading`, `wittBracket_self_of_mem_zero`,
  `isGradedSubmodule_truncWittSubmodule`, `instLieSuperalgebraTruncWitt`.
- `halfShift`, `halfShiftEquiv`, `symplecticConj`, `symplecticConjEquiv`, `symplecticSign`,
  `symplecticSign_symplecticConj`.
- `hamiltonianMap`, `hamiltonianMap_mem_wittGrading`, `hamiltonianMap_eq_zero_iff`,
  `hamiltonianMap_genVar`, `hamiltonianMap_genVar_mul_symplecticConj`, `poissonBracket`,
  `wittBracket_hamiltonianMap`, `poissonBracket_skew`, `poissonBracket_jacobi`,
  `poissonLieSuperalgebra`.
- `hamiltonianSuperalgebra`, `truncHamiltonianBar`, `truncHamiltonian`,
  `truncHamiltonian_eq_map_derivedSubmodule`, `truncHamiltonianGradedPart`,
  `truncHamiltonianGradedPartSub`, `wittBracket_mem_truncHamiltonianGradedPart`.
-/

namespace LieSuperalgebra
open Superalgebra
@[expose] public section

private lemma units_smul_mul {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) ∧ a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_comm_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u : ℤˣ) (c : R) (x : M) : u • (c • x) = c • (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {F M N : Type*} [AddCommGroup M] [AddCommGroup N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma repr_one_zero_empty (R : Type*) [CommRing R] (m n : ℕ) :
    (dpGrassmannBasis R m n).repr (1 : DividedPowerGrassmann R m n) (0, ∅) = 1 := by
  rw [← dpGrassmannMonomial_zero_empty R (m := m) (n := n), dpGrassmannBasis_repr_monomial,
    Finsupp.single_eq_same]

/-! ### Part 1: Lie Superalgebra Instances on Witt and Truncated Witt Superalgebras -/

section WittLieSuperalgebra
/-- Every even element `E ∈ wittGrading R m n 0` satisfies `[E, E] = 0` over any `CommRing R`. -/
theorem wittBracket_self_of_mem_zero {R : Type*} [CommRing R] {m n : ℕ}
    {E : WittSuperalgebra R m n} (hE : E ∈ wittGrading R m n 0) : wittBracket R E E = 0 := by
  apply wittAction_injective R
  rw [wittAction_wittBracket_of_mem hE hE, map_zero, supercommutator_def,
    koszulSign_zero_left, one_smul, sub_self]

private lemma wittBracket_jacobi_left_of_mem {R : Type*} [CommRing R] {m n : ℕ} {i j k : ZMod 2}
    {E F G : WittSuperalgebra R m n} (hE : E ∈ wittGrading R m n i)
    (hF : F ∈ wittGrading R m n j) (hG : G ∈ wittGrading R m n k) :
    wittBracket R E (wittBracket R F G) = wittBracket R (wittBracket R E F) G +
      koszulSign i j • wittBracket R F (wittBracket R E G) := by
  have hcyc := congrArg (fun x ↦ koszulSign i k • x) (wittBracket_jacobi hE hF hG)
  simp only [smul_add, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at hcyc
  have h2 : (koszulSign i k * koszulSign j i) • wittBracket R F (wittBracket R G E) =
      -(koszulSign i j • wittBracket R F (wittBracket R E G)) := by
    rw [wittBracket_skew hG hE, map_neg, map_units_smul, smul_neg, smul_smul, koszulSign_comm k i,
      koszulSign_comm j i, mul_right_comm, koszulSign_mul_self, one_mul]
  have h3 : (koszulSign i k * koszulSign k j) • wittBracket R G (wittBracket R E F) =
      -wittBracket R (wittBracket R E F) G := by
    rw [wittBracket_skew hG (wittBracket_mem_grading hE hF), smul_neg, smul_smul,
      koszulSign_add_right, koszulSign_comm k i, ← mul_assoc, mul_right_comm (koszulSign i k),
      koszulSign_mul_self, one_mul, koszulSign_mul_self, one_smul]
  rw [h2, h3] at hcyc; exact eq_of_sub_eq_zero (by rw [← hcyc]; abel)

/-- The generalized Witt superalgebra `W_R(m, n)` is a Lie superalgebra over any `CommRing R`. -/
noncomputable instance instLieSuperalgebraWittGrading (R : Type*) [CommRing R] (m n : ℕ) :
    LieSuperalgebra R (wittGrading R m n) where
  bracket := wittBracket R
  bracket_mem_grading _ _ _ _ hE hF := wittBracket_mem_grading hE hF
  bracket_skew _ _ _ _ hE hF := wittBracket_skew hE hF
  bracket_jacobi _ _ _ _ G hE hF := by
    rw [← proj_zero_add_proj_one (wittGrading R m n) G]; simp only [map_add, smul_add]
    rw [wittBracket_jacobi_left_of_mem hE hF (proj_mem _ 0 G),
      wittBracket_jacobi_left_of_mem hE hF (proj_mem _ 1 G)]; abel

@[simp, grind =] theorem bracket_wittGrading (R : Type*) [CommRing R] (m n : ℕ) :
    LieSuperalgebra.bracket (wittGrading R m n) = wittBracket R := rfl

/-- `truncWittSubmodule` is a `ZMod 2`-graded submodule of `WittSuperalgebra R m n`. -/
theorem isGradedSubmodule_truncWittSubmodule {R : Type*} [CommRing R] {m n p : ℕ}
    {t_vec : Fin m → ℕ} : IsGradedSubmodule (wittGrading R m n) (truncWittSubmodule R n p t_vec) :=
  fun d _ hE ↦ proj_mem_truncWittSubmodule d hE

/-- Internal `ZMod 2` direct-sum decomposition of `truncWittSubmodule R n p t_vec`. -/
noncomputable instance instDecompositionTruncWitt (R : Type*) [CommRing R] {m : ℕ} (n p : ℕ)
    (t_vec : Fin m → ℕ) :
    DirectSum.Decomposition (subGrading (wittGrading R m n) (truncWittSubmodule R n p t_vec)) :=
  decompositionSubGrading (wittGrading R m n) isGradedSubmodule_truncWittSubmodule

/-- In prime characteristic `p`, `truncWittSubmodule R n p t_vec` is a Lie superalgebra. -/
noncomputable instance instLieSuperalgebraTruncWitt (R : Type*) [CommRing R] {m : ℕ} (n p : ℕ)
    (t_vec : Fin m → ℕ) [Fact p.Prime] [CharP R p] :
    LieSuperalgebra R (subGrading (wittGrading R m n) (truncWittSubmodule R n p t_vec)) :=
  LieSuperalgebra.subalgebra (wittGrading R m n) isGradedSubmodule_truncWittSubmodule
    fun _ hE _ hF ↦ wittBracket_mem_truncWittSubmodule hE hF

@[simp, grind =] theorem coe_bracket_truncWitt {R : Type*} [CommRing R] {m n p : ℕ}
    {t_vec : Fin m → ℕ} [Fact p.Prime] [CharP R p] (E F : ↥(truncWittSubmodule R n p t_vec)) :
    (LieSuperalgebra.bracket (subGrading (wittGrading R m n) (truncWittSubmodule R n p t_vec))
      E F : WittSuperalgebra R m n) = wittBracket R E.val F.val := rfl
end WittLieSuperalgebra

/-! ### Part 2: Symplectic Involution and Sign -/

section SymplecticInvolution
/-- Fixed-point-free involution on `Fin (2 * k)` swapping the lower and upper halves. -/
def halfShift {k : ℕ} (i : Fin (2 * k)) : Fin (2 * k) :=
  if h : i.val < k then ⟨i.val + k, by omega⟩ else ⟨i.val - k, by omega⟩

theorem halfShift_val {k : ℕ} (i : Fin (2 * k)) :
    (halfShift i).val = if i.val < k then i.val + k else i.val - k := by
  unfold halfShift; split_ifs <;> rfl

theorem halfShift_of_lt {k : ℕ} {i : Fin (2 * k)} (h : i.val < k) :
    (halfShift i).val = i.val + k := by rw [halfShift_val, ite_eq_left h]

theorem halfShift_of_ge {k : ℕ} {i : Fin (2 * k)} (h : k ≤ i.val) :
    (halfShift i).val = i.val - k := by rw [halfShift_val, ite_eq_right (by omega)]

@[simp, grind =] theorem halfShift_halfShift {k : ℕ} (i : Fin (2 * k)) :
    halfShift (halfShift i) = i := by
  apply Fin.ext; simp only [halfShift_val]; split_ifs <;> omega

theorem halfShift_ne_self {k : ℕ} (i : Fin (2 * k)) : halfShift i ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h; rw [halfShift_val] at hv; split_ifs at hv <;> omega

theorem halfShift_injective (k : ℕ) : Function.Injective (halfShift (k := k)) :=
  Function.Involutive.injective halfShift_halfShift

/-- `halfShift` bundled as an involutive permutation of `Fin (2 * k)`. -/
def halfShiftEquiv (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  ⟨halfShift, halfShift, halfShift_halfShift, halfShift_halfShift⟩

@[simp, grind =] theorem halfShiftEquiv_apply {k : ℕ} (i : Fin (2 * k)) :
    halfShiftEquiv k i = halfShift i := rfl

@[simp, grind =] theorem halfShiftEquiv_symm (k : ℕ) :
    (halfShiftEquiv k).symm = halfShiftEquiv k := rfl

/-- The symplectic involution `y ↦ y'` on `Fin (2 * k) ⊕ Fin (2 * t)`. -/
def symplecticConj {k t : ℕ} : Fin (2 * k) ⊕ Fin (2 * t) → Fin (2 * k) ⊕ Fin (2 * t) :=
  Sum.map halfShift halfShift

@[simp, grind =] theorem symplecticConj_inl {k t : ℕ} (i : Fin (2 * k)) :
    symplecticConj (t := t) (Sum.inl i) = Sum.inl (halfShift i) := rfl

@[simp, grind =] theorem symplecticConj_inr {k t : ℕ} (j : Fin (2 * t)) :
    symplecticConj (k := k) (Sum.inr j) = Sum.inr (halfShift j) := rfl

@[simp, grind =] theorem symplecticConj_symplecticConj {k t : ℕ}
    (y : Fin (2 * k) ⊕ Fin (2 * t)) : symplecticConj (symplecticConj y) = y := by cases y <;> simp

theorem symplecticConj_ne_self {k t : ℕ} (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    symplecticConj y ≠ y := by
  rcases y with i | j
  · exact fun h ↦ halfShift_ne_self i (Sum.inl.inj h)
  · exact fun h ↦ halfShift_ne_self j (Sum.inr.inj h)

theorem symplecticConj_injective (k t : ℕ) :
    Function.Injective (symplecticConj (k := k) (t := t)) :=
  Function.Involutive.injective symplecticConj_symplecticConj

@[simp, grind =] theorem varParity_symplecticConj {k t : ℕ} (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    varParity (symplecticConj y) = varParity y := by cases y <;> rfl

/-- `symplecticConj` bundled as an involutive permutation of `Fin (2 * k) ⊕ Fin (2 * t)`. -/
def symplecticConjEquiv (k t : ℕ) : Equiv.Perm (Fin (2 * k) ⊕ Fin (2 * t)) :=
  ⟨symplecticConj, symplecticConj, symplecticConj_symplecticConj, symplecticConj_symplecticConj⟩

@[simp, grind =] theorem symplecticConjEquiv_apply {k t : ℕ} (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    symplecticConjEquiv k t y = symplecticConj y := rfl

@[simp, grind =] theorem symplecticConjEquiv_symm (k t : ℕ) :
    (symplecticConjEquiv k t).symm = symplecticConjEquiv k t := rfl

/-- Symplectic sign `σ(y) ∈ R`: `1` on lower even indices, `-1` on upper even indices, and `1`
on all odd indices. -/
def symplecticSign (R : Type*) [Ring R] {k t : ℕ} : Fin (2 * k) ⊕ Fin (2 * t) → R
  | Sum.inl i => if i.val < k then 1 else -1
  | Sum.inr _ => 1

section SymplecticSignAPI
variable (R : Type*) [Ring R] {k t : ℕ}
theorem symplecticSign_inl_lt {i : Fin (2 * k)} (h : i.val < k) :
    symplecticSign R (t := t) (Sum.inl i) = 1 := ite_eq_left h

theorem symplecticSign_inl_ge {i : Fin (2 * k)} (h : k ≤ i.val) :
    symplecticSign R (t := t) (Sum.inl i) = -1 := ite_eq_right (by omega)

@[simp, grind =] theorem symplecticSign_inr (j : Fin (2 * t)) :
    symplecticSign R (k := k) (Sum.inr j) = 1 := rfl

theorem symplecticSign_eq_one_or_neg_one (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    symplecticSign R y = 1 ∨ symplecticSign R y = -1 := by
  rcases y with i | _
  · dsimp only [symplecticSign]; split_ifs <;> simp
  · exact Or.inl rfl

@[simp, grind =] theorem symplecticSign_mul_self (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    symplecticSign R y * symplecticSign R y = 1 := by
  rcases symplecticSign_eq_one_or_neg_one R y with h | h <;> simp [h]

theorem symplecticSign_inl_halfShift (i : Fin (2 * k)) :
    symplecticSign R (t := t) (Sum.inl (halfShift i)) = -symplecticSign R (t := t) (Sum.inl i) := by
  have hi := i.isLt
  by_cases h : i.val < k
  · have := halfShift_of_lt h
    rw [symplecticSign_inl_ge R (i := halfShift i) (by omega), symplecticSign_inl_lt R h]
  · have := halfShift_of_ge (by omega : k ≤ i.val)
    rw [symplecticSign_inl_lt R (i := halfShift i) (by omega),
      symplecticSign_inl_ge R (by omega), neg_neg]

/-- Fundamental sign relation `(-1)^(τ(y)) • σ(y') = -σ(y)`. -/
theorem symplecticSign_symplecticConj (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    koszulSign (varParity y) 1 • symplecticSign R (symplecticConj y) = -symplecticSign R y := by
  rcases y with i | j
  · rw [varParity_inl, koszulSign_zero_left, one_smul, symplecticConj_inl,
      symplecticSign_inl_halfShift]
  · rw [varParity_inr, koszulSign_one_one, Units.neg_smul, one_smul, symplecticConj_inr,
      symplecticSign_inr, symplecticSign_inr]

/-- Equivalent form `σ(y') = -((-1)^(τ(y)) • σ(y))`. -/
theorem symplecticSign_symplecticConj_eq (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    symplecticSign R (symplecticConj y) = -(koszulSign (varParity y) 1 • symplecticSign R y) := by
  have h := congrArg (fun r : R ↦ koszulSign (varParity y) 1 • r)
    (symplecticSign_symplecticConj R y)
  simpa only [smul_smul, koszulSign_mul_self, one_smul, smul_neg] using h

private lemma symplecticSign_smul_koszul_one {M : Type*} [AddCommGroup M] [Module R M]
    (y : Fin (2 * k) ⊕ Fin (2 * t)) (x : M) :
    symplecticSign R (symplecticConj y) • koszulSign (varParity y) 1 • x =
      -(symplecticSign R y • x) := by
  rw [← units_smul_comm_smul, ← smul_assoc, symplecticSign_symplecticConj, neg_smul]
end SymplecticSignAPI
end SymplecticInvolution

/-! ### Part 3: Hamiltonian Operator `D_H` and Poisson Superbracket -/

section HamiltonianOperator
/-- The Hamiltonian operator `D_H : Λ_R(2k, 2t) →ₗ[R] W_R(2k, 2t)` sending homogeneous
`f ∈ Λ_d` to `y ↦ σ(y') (-1)^(τ(y') d) D_{y'}(f)`. -/
noncomputable def hamiltonianMap (R : Type*) [CommRing R] {k t : ℕ} :
    DividedPowerGrassmann R (2 * k) (2 * t) →ₗ[R] WittSuperalgebra R (2 * k) (2 * t) where
  toFun f y :=
    symplecticSign R (symplecticConj y) •
      (specialDeriv R (symplecticConj y) (proj (dpGrassmannGrading R (2 * k) (2 * t)) 0 f) +
        koszulSign (varParity y) 1 •
          specialDeriv R (symplecticConj y) (proj (dpGrassmannGrading R (2 * k) (2 * t)) 1 f))
  map_add' _ _ := funext fun _ ↦ by simp only [map_add, Pi.add_apply, smul_add]; abel
  map_smul' c _ := funext fun y ↦ by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_add]
    rw [units_smul_comm_smul, smul_comm (symplecticSign R (symplecticConj y)) c,
      smul_comm (symplecticSign R (symplecticConj y)) c]

section HamiltonianMapAPI
variable {R : Type*} [CommRing R] {k t : ℕ}

private lemma specialDeriv_symplecticConj_mem {a : ZMod 2}
    {f : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) a) (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    specialDeriv R (symplecticConj y) f ∈
      dpGrassmannGrading R (2 * k) (2 * t) (a + varParity y) := by
  simpa only [varParity_symplecticConj] using
    (isSuperderivation_specialDeriv R (symplecticConj y)).map_mem hf

/-- Coordinate formula for `hamiltonianMap R f` on a homogeneous element `f ∈ Λ_d`. -/
theorem hamiltonianMap_apply_of_mem {d : ZMod 2} {f : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) d) (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    hamiltonianMap R f y =
      symplecticSign R (symplecticConj y) • koszulSign (varParity y) d •
        specialDeriv R (symplecticConj y) f := by
  dsimp only [hamiltonianMap, LinearMap.coe_mk, AddHom.coe_mk]
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [proj_of_mem_same _ hf, proj_of_mem_ne _ hf (by decide), map_zero, smul_zero, add_zero,
      koszulSign_zero_right, one_smul]
  · rw [proj_of_mem_ne _ hf (by decide), proj_of_mem_same _ hf, map_zero, zero_add]

/-- Even-coordinate formula for `hamiltonianMap R f` (valid for arbitrary `f`). -/
theorem hamiltonianMap_apply_inl (f : DividedPowerGrassmann R (2 * k) (2 * t)) (i : Fin (2 * k)) :
    hamiltonianMap R f (Sum.inl i) =
      symplecticSign R (t := t) (Sum.inl (halfShift i)) •
        specialDeriv R (Sum.inl (halfShift i)) f := by
  dsimp only [hamiltonianMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [symplecticConj_inl, varParity_inl, koszulSign_zero_left, one_smul, ← map_add,
    proj_zero_add_proj_one]

/-- Odd-coordinate formula for `hamiltonianMap R f` on a homogeneous element `f ∈ Λ_d`. -/
theorem hamiltonianMap_apply_inr_of_mem {d : ZMod 2} {f : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) d) (j : Fin (2 * t)) :
    hamiltonianMap R f (Sum.inr j) =
      koszulSign 1 d • specialDeriv R (Sum.inr (halfShift j)) f := by
  rw [hamiltonianMap_apply_of_mem hf (Sum.inr j), symplecticConj_inr, symplecticSign_inr, one_smul,
    varParity_inr]

/-- `hamiltonianMap R` is an even linear map: it sends `Λ_d` into `W_d`. -/
theorem hamiltonianMap_mem_wittGrading {d : ZMod 2} {f : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) d) :
    hamiltonianMap R f ∈ wittGrading R (2 * k) (2 * t) d :=
  mem_wittGrading_iff.mpr fun y ↦ by
    rw [hamiltonianMap_apply_of_mem hf y, Units.smul_def]
    exact Submodule.smul_mem _ _ (zsmul_mem (specialDeriv_symplecticConj_mem hf y) _)

/-- `hamiltonianMap R` commutes with homogeneous `ZMod 2`-projections. -/
theorem proj_wittGrading_hamiltonianMap (d : ZMod 2)
    (f : DividedPowerGrassmann R (2 * k) (2 * t)) :
    proj (wittGrading R (2 * k) (2 * t)) d (hamiltonianMap R f) =
      hamiltonianMap R (proj (dpGrassmannGrading R (2 * k) (2 * t)) d f) := by
  conv_lhs => rw [← proj_zero_add_proj_one (dpGrassmannGrading R (2 * k) (2 * t)) f]
  rw [map_add, map_add]
  have h0 := hamiltonianMap_mem_wittGrading (proj_mem (dpGrassmannGrading R (2 * k) (2 * t)) 0 f)
  have h1 := hamiltonianMap_mem_wittGrading (proj_mem (dpGrassmannGrading R (2 * k) (2 * t)) 1 f)
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

@[simp, grind =] theorem hamiltonianMap_one :
    hamiltonianMap R (k := k) (t := t) 1 = 0 := funext fun y ↦ by
  rw [hamiltonianMap_apply_of_mem (SetLike.GradedOne.one_mem :
    (1 : DividedPowerGrassmann R (2 * k) (2 * t)) ∈ dpGrassmannGrading R (2 * k) (2 * t) 0),
    specialDeriv_one, smul_zero, smul_zero, Pi.zero_apply]

@[grind =] theorem hamiltonianMap_algebraMap (c : R) :
    hamiltonianMap R (k := k) (t := t) (algebraMap R _ c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hamiltonianMap_one, smul_zero]

/-- Characterization of the kernel of `D_H`: `D_H(f) = 0` iff `f` is a scalar multiple of `1`. -/
theorem hamiltonianMap_eq_zero_iff {f : DividedPowerGrassmann R (2 * k) (2 * t)} :
    hamiltonianMap R f = 0 ↔ ∃ c : R, f = algebraMap R _ c := by
  refine ⟨fun hf ↦ ⟨(dpGrassmannBasis R (2 * k) (2 * t)).repr f (0, ∅), ?_⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ hamiltonianMap_algebraMap c⟩
  refine eq_algebraMap_of_forall_specialDeriv_eq_zero fun z ↦ ?_
  have hpart : ∀ d : ZMod 2,
      specialDeriv R z (proj (dpGrassmannGrading R (2 * k) (2 * t)) d f) = 0 := fun d ↦ by
    have hz := congrFun (by rw [← proj_wittGrading_hamiltonianMap d f, hf, map_zero] :
      hamiltonianMap R (proj (dpGrassmannGrading R (2 * k) (2 * t)) d f) = 0) (symplecticConj z)
    rw [hamiltonianMap_apply_of_mem (proj_mem _ d f), symplecticConj_symplecticConj,
      varParity_symplecticConj, Pi.zero_apply] at hz
    simpa only [smul_zero, smul_smul, symplecticSign_mul_self, one_smul, koszulSign_mul_self] using
      congrArg (fun x ↦ koszulSign (varParity z) d • (symplecticSign R z • x)) hz
  rw [← proj_zero_add_proj_one (dpGrassmannGrading R (2 * k) (2 * t)) f,
    map_add, hpart 0, hpart 1, add_zero]

/-- `hamiltonianMap R` is injective on elements with vanishing constant coefficient. -/
theorem hamiltonianMap_injective_on_zero_const {f : DividedPowerGrassmann R (2 * k) (2 * t)}
    (h0 : (dpGrassmannBasis R (2 * k) (2 * t)).repr f (0, ∅) = 0)
    (hf : hamiltonianMap R f = 0) : f = 0 := by
  obtain ⟨c, rfl⟩ := hamiltonianMap_eq_zero_iff.mp hf
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_apply, repr_one_zero_empty,
    smul_eq_mul, mul_one] at h0; rw [h0, map_zero]

/-- `hamiltonianMap R` maps `truncDPGrassmannSubmodule` into `truncWittSubmodule`. -/
theorem hamiltonianMap_mem_truncWittSubmodule {p : ℕ} {t_vec : Fin (2 * k) → ℕ}
    {f : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec) :
    hamiltonianMap R f ∈ truncWittSubmodule R (2 * t) p t_vec :=
  mem_truncWittSubmodule_iff.mpr fun y ↦ by
    dsimp only [hamiltonianMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (specialDeriv_mem_truncDPGrassmannSubmodule _ (proj_mem_truncDPGrassmannSubmodule 0 hf))
      (zsmul_mem (specialDeriv_mem_truncDPGrassmannSubmodule _
        (proj_mem_truncDPGrassmannSubmodule 1 hf)) _))

/-- Action of `D_H` on a coordinate generator: `D_H(x_y) = -σ(y') D_{y'}`. -/
theorem hamiltonianMap_genVar (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    hamiltonianMap R (genVar R y) = Pi.single (symplecticConj y)
      ((-symplecticSign R (symplecticConj y)) • (1 : DividedPowerGrassmann R (2 * k) (2 * t))) := by
  funext z; rw [hamiltonianMap_apply_of_mem (genVar_mem_grading y) z, specialDeriv_genVar]
  by_cases hzy : z = symplecticConj y
  · subst hzy; have hdiag : ∀ p : ZMod 2, koszulSign p p = koszulSign p 1 := by decide
    rw [symplecticConj_symplecticConj, ite_eq_left rfl, Pi.single_eq_same,
      varParity_symplecticConj, hdiag]
    simpa only [symplecticConj_symplecticConj, varParity_symplecticConj, neg_smul] using
      symplecticSign_smul_koszul_one R (symplecticConj y)
        (1 : DividedPowerGrassmann R (2 * k) (2 * t))
  · have hne : symplecticConj z ≠ y := fun h ↦ hzy (by rw [← h, symplecticConj_symplecticConj])
    rw [ite_eq_right hne, smul_zero, smul_zero, Pi.single_eq_of_ne hzy]

/-- Action of `D_H` on a symplectic pair: `D_H(x_y x_{y'}) = σ(y)(x_{y'} D_{y'} - x_y D_y)`. -/
theorem hamiltonianMap_genVar_mul_symplecticConj (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    hamiltonianMap R (genVar R y * genVar R (symplecticConj y)) = symplecticSign R y •
      (Pi.single (symplecticConj y) (genVar R (symplecticConj y)) - Pi.single y (genVar R y)) := by
  have hmem : genVar R y * genVar R (symplecticConj y) ∈ dpGrassmannGrading R (2 * k) (2 * t) 0 :=
    (show varParity y + varParity (symplecticConj y) = 0 by
      rw [varParity_symplecticConj]; exact (by decide : ∀ p : ZMod 2, p + p = 0) _) ▸
    SetLike.mul_mem_graded (genVar_mem_grading y) (genVar_mem_grading (symplecticConj y))
  funext z
  rw [hamiltonianMap_apply_of_mem hmem z, koszulSign_zero_right, one_smul,
    (isSuperderivation_specialDeriv R (symplecticConj z)).leibniz (genVar_mem_grading y),
    specialDeriv_genVar, specialDeriv_genVar, Pi.smul_apply, Pi.sub_apply]
  by_cases hz1 : z = symplecticConj y
  · subst hz1
    rw [symplecticConj_symplecticConj, ite_eq_left rfl,
      ite_eq_right (symplecticConj_ne_self y).symm, one_mul, mul_zero, smul_zero, add_zero,
      Pi.single_eq_same, Pi.single_eq_of_ne (symplecticConj_ne_self y), sub_zero]
  · by_cases hz2 : z = y
    · subst hz2; have hdiag : ∀ p : ZMod 2, koszulSign p p = koszulSign p 1 := by decide
      rw [ite_eq_right (symplecticConj_ne_self z), ite_eq_left rfl, zero_mul, zero_add, mul_one,
        Pi.single_eq_of_ne hz1, Pi.single_eq_same, zero_sub, smul_neg, varParity_symplecticConj,
        hdiag, symplecticSign_smul_koszul_one]
    · have h1 : symplecticConj z ≠ y := fun h ↦ hz1 (by rw [← h, symplecticConj_symplecticConj])
      have h2 : symplecticConj z ≠ symplecticConj y := fun h ↦ hz2 (symplecticConj_injective k t h)
      rw [ite_eq_right h1, ite_eq_right h2, zero_mul, mul_zero, smul_zero, add_zero, smul_zero,
        Pi.single_eq_of_ne hz1, Pi.single_eq_of_ne hz2, sub_self, smul_zero]
end HamiltonianMapAPI

/-- The Poisson superbracket `{f, g} = D_H(f)(g)` on `DividedPowerGrassmann R (2 * k) (2 * t)`. -/
noncomputable def poissonBracket (R : Type*) [CommRing R] {k t : ℕ} :
    DividedPowerGrassmann R (2 * k) (2 * t) →ₗ[R]
      DividedPowerGrassmann R (2 * k) (2 * t) →ₗ[R] DividedPowerGrassmann R (2 * k) (2 * t) :=
  (wittAction R).comp (hamiltonianMap R)

section PoissonBracketAPI
variable {R : Type*} [CommRing R] {k t : ℕ}
theorem poissonBracket_def (f g : DividedPowerGrassmann R (2 * k) (2 * t)) :
    poissonBracket R f g = wittAction R (hamiltonianMap R f) g := rfl

/-- Explicit sum formula for `poissonBracket R f g` when `f ∈ Λ_a`. -/
theorem poissonBracket_apply_of_mem {a : ZMod 2} {f : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) a)
    (g : DividedPowerGrassmann R (2 * k) (2 * t)) : poissonBracket R f g =
      ∑ y : Fin (2 * k) ⊕ Fin (2 * t), symplecticSign R (symplecticConj y) •
      koszulSign (varParity y) a • (specialDeriv R (symplecticConj y) f * specialDeriv R y g) := by
  rw [poissonBracket_def, wittAction_apply]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hamiltonianMap_apply_of_mem hf y, smul_mul_assoc, (units_smul_mul _ _ _).1]

/-- `poissonBracket R` is an even bilinear map: `{Λ_a, Λ_b} ⊆ Λ_{a + b}`. -/
theorem poissonBracket_mem_dpGrassmannGrading {a b : ZMod 2}
    {f g : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) a)
    (hg : g ∈ dpGrassmannGrading R (2 * k) (2 * t) b) :
    poissonBracket R f g ∈ dpGrassmannGrading R (2 * k) (2 * t) (a + b) := by
  rw [add_comm]; exact (isSuperderivation_wittAction (hamiltonianMap_mem_wittGrading hf)).map_mem hg

/-- Graded Leibniz rule for the Poisson superbracket in its second argument. -/
theorem poissonBracket_leibniz {a b : ZMod 2} {f g : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) a)
    (hg : g ∈ dpGrassmannGrading R (2 * k) (2 * t) b)
    (h : DividedPowerGrassmann R (2 * k) (2 * t)) : poissonBracket R f (g * h) =
      poissonBracket R f g * h + koszulSign a b • (g * poissonBracket R f h) :=
  (isSuperderivation_wittAction (hamiltonianMap_mem_wittGrading hf)).leibniz hg h

/-- In prime characteristic `p`, `poissonBracket R` preserves `truncDPGrassmannSubmodule`. -/
theorem poissonBracket_mem_truncDPGrassmannSubmodule {p : ℕ} {t_vec : Fin (2 * k) → ℕ}
    [Fact p.Prime] [CharP R p] {f g : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec)
    (hg : g ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec) :
    poissonBracket R f g ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec :=
  wittAction_mem_truncDPGrassmannSubmodule (hamiltonianMap_mem_truncWittSubmodule hf) hg

/-- Action of a coordinate generator under `{·, ·}`: `{x_y, g} = -σ(y') D_{y'} g`. -/
theorem poissonBracket_genVar (y : Fin (2 * k) ⊕ Fin (2 * t))
    (g : DividedPowerGrassmann R (2 * k) (2 * t)) : poissonBracket R (genVar R y) g =
      (-symplecticSign R (symplecticConj y)) • specialDeriv R (symplecticConj y) g := by
  rw [poissonBracket_def, wittAction_apply, hamiltonianMap_genVar,
    Finset.sum_eq_single (symplecticConj y)
      (fun _ _ hne ↦ by rw [Pi.single_eq_of_ne hne, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, smul_mul_assoc, one_mul]

/-- Poisson superbracket of two coordinate generators. -/
theorem poissonBracket_genVar_genVar (y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    poissonBracket R (genVar R y) (genVar R z) = if z = symplecticConj y then
      (-symplecticSign R (symplecticConj y)) • (1 : DividedPowerGrassmann R (2 * k) (2 * t))
    else 0 := by
  rw [poissonBracket_genVar, specialDeriv_genVar]
  by_cases h : z = symplecticConj y
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, smul_zero]

/-- Poisson superbracket with a symplectic pair product `x_y x_{y'}`. -/
theorem poissonBracket_genVar_mul_symplecticConj (y : Fin (2 * k) ⊕ Fin (2 * t))
    (g : DividedPowerGrassmann R (2 * k) (2 * t)) :
    poissonBracket R (genVar R y * genVar R (symplecticConj y)) g = symplecticSign R y •
      (genVar R (symplecticConj y) * specialDeriv R (symplecticConj y) g -
        genVar R y * specialDeriv R y g) := by
  rw [poissonBracket_def, wittAction_apply, hamiltonianMap_genVar_mul_symplecticConj]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_mul_assoc, sub_mul, ← Finset.smul_sum,
    Finset.sum_sub_distrib]; congr 1; congr 1 <;>
  · rw [Finset.sum_eq_single _ (fun _ _ hne ↦ by rw [Pi.single_eq_of_ne hne, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]

/-- Graded skew-symmetry of the Poisson superbracket on homogeneous elements. -/
theorem poissonBracket_skew {a b : ZMod 2} {f g : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) a)
    (hg : g ∈ dpGrassmannGrading R (2 * k) (2 * t) b) :
    poissonBracket R f g = -(koszulSign a b • poissonBracket R g f) := by
  have hsign : ∀ a b p : ZMod 2, koszulSign p a * koszulSign (a + p) (b + p) =
      koszulSign p 1 * (koszulSign a b * koszulSign p b) := by decide
  rw [poissonBracket_apply_of_mem hf g, poissonBracket_apply_of_mem hg f]
  conv_rhs => rw [← Equiv.sum_comp (symplecticConjEquiv k t)]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [IsSuperCommutative.mul_comm_koszul (specialDeriv_symplecticConj_mem hf y)
      ((isSuperderivation_specialDeriv R y).map_mem hg),
    smul_smul, hsign a b (varParity y), mul_smul, symplecticSign_smul_koszul_one,
    symplecticConjEquiv_apply, symplecticConj_symplecticConj, varParity_symplecticConj,
    mul_smul, units_smul_comm_smul]

private lemma wittBracket_hamiltonianMap_of_mem {a b : ZMod 2}
    {f g : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) a)
    (hg : g ∈ dpGrassmannGrading R (2 * k) (2 * t) b) :
    wittBracket R (hamiltonianMap R f) (hamiltonianMap R g) =
      hamiltonianMap R (poissonBracket R f g) := by
  have hs2 : ∀ a b p q : ZMod 2,
      koszulSign p (a + b) * koszulSign q a * koszulSign p (a + q) * koszulSign p q =
        koszulSign q a * koszulSign p b := by decide
  have hs1 : ∀ a b p q : ZMod 2,
      koszulSign p (a + b) * koszulSign q a * koszulSign (a + q + p) (b + q) * koszulSign p q =
        koszulSign q 1 * (koszulSign a b * (koszulSign q b * koszulSign p a)) := by decide
  funext z
  rw [wittBracket_apply_of_mem (hamiltonianMap_mem_wittGrading hf)
      (hamiltonianMap_mem_wittGrading hg) z,
    hamiltonianMap_apply_of_mem (poissonBracket_mem_dpGrassmannGrading hf hg) z,
    poissonBracket_apply_of_mem hf g, map_sum, Finset.smul_sum, Finset.smul_sum]
  simp_rw [map_smul, map_units_smul, (isSuperderivation_specialDeriv R (symplecticConj z)).leibniz
    (specialDeriv_symplecticConj_mem hf _), varParity_symplecticConj, smul_add]
  rw [Finset.sum_add_distrib, add_comm, sub_eq_add_neg]; congr 1
  · symm; rw [wittAction_apply]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hamiltonianMap_apply_of_mem hf y, hamiltonianMap_apply_of_mem hg z, map_smul,
      map_units_smul, smul_mul_assoc, mul_smul_comm, (units_smul_mul _ _ _).1,
      (units_smul_mul _ _ _).2, specialDeriv_comp_comm R (symplecticConj z) y g,
      varParity_symplecticConj, (units_smul_mul _ _ _).2]
    simp only [units_smul_comm_smul, smul_smul, ← mul_assoc]
    rw [hs2 a b (varParity z) (varParity y), mul_comm (symplecticSign R (symplecticConj z))]
  · symm; rw [wittAction_apply]; conv_rhs => rw [← Equiv.sum_comp (symplecticConjEquiv k t)]
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hDDf := specialDeriv_symplecticConj_mem (specialDeriv_symplecticConj_mem hf y) z
    have hDg := (isSuperderivation_specialDeriv R y).map_mem hg
    rw [IsSuperCommutative.mul_comm_koszul hDDf hDg,
      specialDeriv_comp_comm R (symplecticConj z) (symplecticConj y) f,
      varParity_symplecticConj, varParity_symplecticConj, (units_smul_mul _ _ _).2]
    simp only [units_smul_comm_smul, smul_smul, ← mul_assoc]
    rw [hs1 a b (varParity z) (varParity y), symplecticConjEquiv_apply,
      hamiltonianMap_apply_of_mem hg (symplecticConj y), hamiltonianMap_apply_of_mem hf z,
      symplecticConj_symplecticConj, varParity_symplecticConj, map_smul, map_units_smul,
      smul_mul_assoc, mul_smul_comm, (units_smul_mul _ _ _).1, (units_smul_mul _ _ _).2]
    simp only [units_smul_comm_smul, smul_smul]
    rw [mul_smul (symplecticSign R (symplecticConj z)), mul_smul (koszulSign (varParity y) 1),
      symplecticSign_smul_koszul_one, smul_neg, ← mul_smul, mul_comm (symplecticSign R y)]

/-- Fundamental bracket identity: `[D_H(f), D_H(g)] = D_H({f, g})` on `Λ_R(2k, 2t)`. -/
theorem wittBracket_hamiltonianMap (f g : DividedPowerGrassmann R (2 * k) (2 * t)) :
    wittBracket R (hamiltonianMap R f) (hamiltonianMap R g) =
      hamiltonianMap R (poissonBracket R f g) := by
  rw [← proj_zero_add_proj_one (dpGrassmannGrading R (2 * k) (2 * t)) f,
    ← proj_zero_add_proj_one (dpGrassmannGrading R (2 * k) (2 * t)) g]
  simp only [map_add, LinearMap.add_apply]
  rw [wittBracket_hamiltonianMap_of_mem (proj_mem _ 0 f) (proj_mem _ 0 g),
    wittBracket_hamiltonianMap_of_mem (proj_mem _ 0 f) (proj_mem _ 1 g),
    wittBracket_hamiltonianMap_of_mem (proj_mem _ 1 f) (proj_mem _ 0 g),
    wittBracket_hamiltonianMap_of_mem (proj_mem _ 1 f) (proj_mem _ 1 g)]

/-- Graded Jacobi identity for the Poisson superbracket. -/
theorem poissonBracket_jacobi {a b : ZMod 2} {f g : DividedPowerGrassmann R (2 * k) (2 * t)}
    (h : DividedPowerGrassmann R (2 * k) (2 * t))
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) a)
    (hg : g ∈ dpGrassmannGrading R (2 * k) (2 * t) b) :
    poissonBracket R f (poissonBracket R g h) =
      poissonBracket R (poissonBracket R f g) h +
        koszulSign a b • poissonBracket R g (poissonBracket R f h) := by
  have hact := LinearMap.congr_fun (wittAction_wittBracket_of_mem
    (hamiltonianMap_mem_wittGrading hf) (hamiltonianMap_mem_wittGrading hg)) h
  rw [wittBracket_hamiltonianMap, supercommutator_linearMap_apply] at hact
  exact (eq_sub_iff_add_eq.mp hact).symm
end PoissonBracketAPI

/-- Lie superalgebra structure on `DividedPowerGrassmann R (2 * k) (2 * t)` via `{·, ·}`. -/
@[instance_reducible] noncomputable def poissonLieSuperalgebra (R : Type*) [CommRing R] (k t : ℕ) :
    LieSuperalgebra R (dpGrassmannGrading R (2 * k) (2 * t)) where
  bracket := poissonBracket R
  bracket_mem_grading _ _ _ _ hf hg := poissonBracket_mem_dpGrassmannGrading hf hg
  bracket_skew _ _ _ _ hf hg := poissonBracket_skew hf hg
  bracket_jacobi _ _ _ _ h hf hg := poissonBracket_jacobi h hf hg
end HamiltonianOperator

/-! ### Part 4: Hamiltonian Superalgebras and `ℤ`-Grading -/

section HamiltonianSuperalgebras
/-- The infinite-dimensional Hamiltonian Lie superalgebra `H_R(2k, 2t) = im(D_H)`. -/
noncomputable def hamiltonianSuperalgebra (R : Type*) [CommRing R] (k t : ℕ) :
    Submodule R (WittSuperalgebra R (2 * k) (2 * t)) := LinearMap.range (hamiltonianMap R)

theorem hamiltonianSuperalgebra_def (R : Type*) [CommRing R] (k t : ℕ) :
    hamiltonianSuperalgebra R k t = LinearMap.range (hamiltonianMap R) := rfl

/-- The extended modular Hamiltonian Lie superalgebra `H̄_R(2k, 2t; t) = D_H(Λ_R(2k, 2t; t))`. -/
noncomputable def truncHamiltonianBar (R : Type*) [CommRing R] {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) : Submodule R (WittSuperalgebra R (2 * k) (2 * t)) :=
  Submodule.map (hamiltonianMap R) (truncDPGrassmannSubmodule R (2 * t) p t_vec)

theorem truncHamiltonianBar_def (R : Type*) [CommRing R] {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) : truncHamiltonianBar R t p t_vec =
      Submodule.map (hamiltonianMap R) (truncDPGrassmannSubmodule R (2 * t) p t_vec) := rfl

/-- The modular Hamiltonian Lie superalgebra `H_R(2k, 2t; t) = [H̄, H̄]`. -/
noncomputable def truncHamiltonian (R : Type*) [CommRing R] {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) : Submodule R (WittSuperalgebra R (2 * k) (2 * t)) :=
  Submodule.span R {E | ∃ A ∈ truncHamiltonianBar R t p t_vec,
    ∃ B ∈ truncHamiltonianBar R t p t_vec, wittBracket R A B = E}

theorem truncHamiltonian_def (R : Type*) [CommRing R] {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) : truncHamiltonian R t p t_vec =
      Submodule.span R {E | ∃ A ∈ truncHamiltonianBar R t p t_vec,
        ∃ B ∈ truncHamiltonianBar R t p t_vec, wittBracket R A B = E} := rfl

section HamiltonianSubAPI
variable {R : Type*} [CommRing R] {k t p : ℕ} {t_vec : Fin (2 * k) → ℕ}

@[simp, grind =] theorem mem_hamiltonianSuperalgebra_iff {E : WittSuperalgebra R (2 * k) (2 * t)} :
    E ∈ hamiltonianSuperalgebra R k t ↔ ∃ f, hamiltonianMap R f = E := Iff.rfl

theorem hamiltonianMap_mem_hamiltonianSuperalgebra (f : DividedPowerGrassmann R (2 * k) (2 * t)) :
    hamiltonianMap R f ∈ hamiltonianSuperalgebra R k t := ⟨f, rfl⟩

theorem isGradedSubmodule_hamiltonianSuperalgebra :
    IsGradedSubmodule (wittGrading R (2 * k) (2 * t)) (hamiltonianSuperalgebra R k t) := by
  rintro d _ ⟨f, rfl⟩
  exact ⟨proj (dpGrassmannGrading R (2 * k) (2 * t)) d f,
    (proj_wittGrading_hamiltonianMap d f).symm⟩

theorem wittBracket_mem_hamiltonianSuperalgebra {E F : WittSuperalgebra R (2 * k) (2 * t)}
    (hE : E ∈ hamiltonianSuperalgebra R k t) (hF : F ∈ hamiltonianSuperalgebra R k t) :
    wittBracket R E F ∈ hamiltonianSuperalgebra R k t := by
  rcases hE with ⟨f, rfl⟩; rcases hF with ⟨g, rfl⟩
  exact ⟨poissonBracket R f g, (wittBracket_hamiltonianMap f g).symm⟩

@[simp, grind =] theorem mem_truncHamiltonianBar_iff {E : WittSuperalgebra R (2 * k) (2 * t)} :
    E ∈ truncHamiltonianBar R t p t_vec ↔
      ∃ f ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec, hamiltonianMap R f = E := Iff.rfl

theorem truncHamiltonianBar_le_truncWittSubmodule :
    truncHamiltonianBar R t p t_vec ≤ truncWittSubmodule R (2 * t) p t_vec := by
  rintro _ ⟨f, hf, rfl⟩; exact hamiltonianMap_mem_truncWittSubmodule hf

theorem truncHamiltonianBar_le_hamiltonianSuperalgebra :
    truncHamiltonianBar R t p t_vec ≤ hamiltonianSuperalgebra R k t := by
  rintro _ ⟨f, _, rfl⟩; exact ⟨f, rfl⟩

theorem isGradedSubmodule_truncHamiltonianBar :
    IsGradedSubmodule (wittGrading R (2 * k) (2 * t)) (truncHamiltonianBar R t p t_vec) := by
  rintro d _ ⟨f, hf, rfl⟩
  exact ⟨proj (dpGrassmannGrading R (2 * k) (2 * t)) d f,
    proj_mem_truncDPGrassmannSubmodule d hf, (proj_wittGrading_hamiltonianMap d f).symm⟩

theorem wittBracket_mem_truncHamiltonianBar [Fact p.Prime] [CharP R p]
    {E F : WittSuperalgebra R (2 * k) (2 * t)}
    (hE : E ∈ truncHamiltonianBar R t p t_vec) (hF : F ∈ truncHamiltonianBar R t p t_vec) :
    wittBracket R E F ∈ truncHamiltonianBar R t p t_vec := by
  rcases hE with ⟨f, hf, rfl⟩; rcases hF with ⟨g, hg, rfl⟩
  exact ⟨poissonBracket R f g, poissonBracket_mem_truncDPGrassmannSubmodule hf hg,
    (wittBracket_hamiltonianMap f g).symm⟩

@[simp, grind =] theorem truncHamiltonian_le_iff
    {T : Submodule R (WittSuperalgebra R (2 * k) (2 * t))} :
    truncHamiltonian R t p t_vec ≤ T ↔
      ∀ A ∈ truncHamiltonianBar R t p t_vec, ∀ B ∈ truncHamiltonianBar R t p t_vec,
        wittBracket R A B ∈ T := by
  rw [truncHamiltonian_def, Submodule.span_le]
  exact ⟨fun h A hA B hB ↦ h ⟨A, hA, B, hB, rfl⟩, fun h _ ⟨A, hA, B, hB, hE⟩ ↦ hE ▸ h A hA B hB⟩

theorem wittBracket_mem_truncHamiltonian_of_mem_bar {A B : WittSuperalgebra R (2 * k) (2 * t)}
    (hA : A ∈ truncHamiltonianBar R t p t_vec) (hB : B ∈ truncHamiltonianBar R t p t_vec) :
    wittBracket R A B ∈ truncHamiltonian R t p t_vec :=
  Submodule.subset_span ⟨A, hA, B, hB, rfl⟩

theorem hamiltonianMap_poissonBracket_mem_truncHamiltonian
    {f g : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec)
    (hg : g ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec) :
    hamiltonianMap R (poissonBracket R f g) ∈ truncHamiltonian R t p t_vec :=
  wittBracket_hamiltonianMap f g ▸
    wittBracket_mem_truncHamiltonian_of_mem_bar ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩

theorem truncHamiltonian_le_truncHamiltonianBar [Fact p.Prime] [CharP R p] :
    truncHamiltonian R t p t_vec ≤ truncHamiltonianBar R t p t_vec :=
  truncHamiltonian_le_iff.mpr fun _ hA _ hB ↦ wittBracket_mem_truncHamiltonianBar hA hB

theorem truncHamiltonian_le_truncWittSubmodule [Fact p.Prime] [CharP R p] :
    truncHamiltonian R t p t_vec ≤ truncWittSubmodule R (2 * t) p t_vec :=
  truncHamiltonian_le_truncHamiltonianBar.trans truncHamiltonianBar_le_truncWittSubmodule

theorem isGradedSubmodule_truncHamiltonian :
    IsGradedSubmodule (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec) := by
  intro d
  change truncHamiltonian R t p t_vec ≤
    (truncHamiltonian R t p t_vec).comap (proj (wittGrading R (2 * k) (2 * t)) d)
  rw [truncHamiltonian_le_iff]; intro A hA B hB
  have hhom : ∀ i j : ZMod 2, proj (wittGrading R (2 * k) (2 * t)) d
      (wittBracket R (proj (wittGrading R (2 * k) (2 * t)) i A)
        (proj (wittGrading R (2 * k) (2 * t)) j B)) ∈ truncHamiltonian R t p t_vec := fun i j ↦ by
    have hmem := wittBracket_mem_grading (proj_mem (wittGrading R (2 * k) (2 * t)) i A)
      (proj_mem (wittGrading R (2 * k) (2 * t)) j B)
    by_cases hij : i + j = d
    · rw [proj_of_mem_same _ (hij ▸ hmem)]
      exact wittBracket_mem_truncHamiltonian_of_mem_bar
        (isGradedSubmodule_truncHamiltonianBar _ _ hA)
        (isGradedSubmodule_truncHamiltonianBar _ _ hB)
    · rw [proj_of_mem_ne _ hmem hij]; exact Submodule.zero_mem _
  rw [Submodule.mem_comap, ← proj_zero_add_proj_one (wittGrading R (2 * k) (2 * t)) A,
    ← proj_zero_add_proj_one (wittGrading R (2 * k) (2 * t)) B]
  simp only [map_add, LinearMap.add_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_) <;>
    exact hhom _ _

theorem wittBracket_mem_truncHamiltonian [Fact p.Prime] [CharP R p]
    {A B : WittSuperalgebra R (2 * k) (2 * t)}
    (hA : A ∈ truncHamiltonian R t p t_vec) (hB : B ∈ truncHamiltonian R t p t_vec) :
    wittBracket R A B ∈ truncHamiltonian R t p t_vec :=
  wittBracket_mem_truncHamiltonian_of_mem_bar
    (truncHamiltonian_le_truncHamiltonianBar hA) (truncHamiltonian_le_truncHamiltonianBar hB)
end HamiltonianSubAPI

section HamiltonianInstances
variable (R : Type*) [CommRing R]
/-- Induced `ZMod 2`-grading decomposition on the Hamiltonian Lie superalgebra `H_R(2k, 2t)`. -/
noncomputable instance instDecompositionHamiltonianSuperalgebra (k t : ℕ) :
    DirectSum.Decomposition
      (subGrading (wittGrading R (2 * k) (2 * t)) (hamiltonianSuperalgebra R k t)) :=
  decompositionSubGrading (wittGrading R (2 * k) (2 * t)) isGradedSubmodule_hamiltonianSuperalgebra

/-- Lie superalgebra structure on `H_R(2k, 2t)` inherited from `W_R(2k, 2t)`. -/
noncomputable instance instLieSuperalgebraHamiltonianSuperalgebra (k t : ℕ) :
    LieSuperalgebra R
      (subGrading (wittGrading R (2 * k) (2 * t)) (hamiltonianSuperalgebra R k t)) :=
  LieSuperalgebra.subalgebra (wittGrading R (2 * k) (2 * t))
    isGradedSubmodule_hamiltonianSuperalgebra fun _ hE _ hF ↦
      wittBracket_mem_hamiltonianSuperalgebra hE hF

/-- Induced `ZMod 2`-grading decomposition on `H̄_R(2k, 2t; t)`. -/
noncomputable instance instDecompositionTruncHamiltonianBar {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) : DirectSum.Decomposition
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonianBar R t p t_vec)) :=
  decompositionSubGrading (wittGrading R (2 * k) (2 * t)) isGradedSubmodule_truncHamiltonianBar

/-- Lie superalgebra structure on `H̄_R(2k, 2t; t)` inherited from `W_R(2k, 2t)`. -/
noncomputable instance instLieSuperalgebraTruncHamiltonianBar {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) [Fact p.Prime] [CharP R p] : LieSuperalgebra R
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonianBar R t p t_vec)) :=
  LieSuperalgebra.subalgebra (wittGrading R (2 * k) (2 * t))
    isGradedSubmodule_truncHamiltonianBar fun _ hE _ hF ↦ wittBracket_mem_truncHamiltonianBar hE hF

/-- Induced `ZMod 2`-grading decomposition on `H_R(2k, 2t; t)`. -/
noncomputable instance instDecompositionTruncHamiltonian {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) : DirectSum.Decomposition
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec)) :=
  decompositionSubGrading (wittGrading R (2 * k) (2 * t)) isGradedSubmodule_truncHamiltonian

/-- Lie superalgebra structure on `H_R(2k, 2t; t)` inherited from `W_R(2k, 2t)`. -/
noncomputable instance instLieSuperalgebraTruncHamiltonian {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) [Fact p.Prime] [CharP R p] : LieSuperalgebra R
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec)) :=
  LieSuperalgebra.subalgebra (wittGrading R (2 * k) (2 * t)) isGradedSubmodule_truncHamiltonian
    fun _ hA _ hB ↦ wittBracket_mem_truncHamiltonian hA hB
end HamiltonianInstances

section HamiltonianInstanceAPI
variable {R : Type*} [CommRing R] {k t p : ℕ} {t_vec : Fin (2 * k) → ℕ}
@[simp, grind =] theorem coe_bracket_hamiltonianSuperalgebra
    (E F : ↥(hamiltonianSuperalgebra R k t)) :
    (LieSuperalgebra.bracket (subGrading (wittGrading R (2 * k) (2 * t))
      (hamiltonianSuperalgebra R k t)) E F : WittSuperalgebra R (2 * k) (2 * t)) =
      wittBracket R E.val F.val := rfl

@[simp, grind =] theorem coe_bracket_truncHamiltonianBar [Fact p.Prime] [CharP R p]
    (E F : ↥(truncHamiltonianBar R t p t_vec)) :
    (LieSuperalgebra.bracket (subGrading (wittGrading R (2 * k) (2 * t))
      (truncHamiltonianBar R t p t_vec)) E F : WittSuperalgebra R (2 * k) (2 * t)) =
      wittBracket R E.val F.val := rfl

@[simp, grind =] theorem coe_bracket_truncHamiltonian [Fact p.Prime] [CharP R p]
    (A B : ↥(truncHamiltonian R t p t_vec)) :
    (LieSuperalgebra.bracket (subGrading (wittGrading R (2 * k) (2 * t))
      (truncHamiltonian R t p t_vec)) A B : WittSuperalgebra R (2 * k) (2 * t)) =
      wittBracket R A.val B.val := rfl

/-- `truncHamiltonian` equals the image of `derivedSubmodule` of `truncHamiltonianBar`. -/
theorem truncHamiltonian_eq_map_derivedSubmodule [Fact p.Prime] [CharP R p] :
    truncHamiltonian R t p t_vec =
      Submodule.map (truncHamiltonianBar R t p t_vec).subtype
        (derivedSubmodule
          (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonianBar R t p t_vec))) := by
  rw [truncHamiltonian_def, derivedSubmodule_def, Submodule.map_span]
  congr 1; ext E; simp only [Set.mem_ofPred_eq, Set.mem_image, Submodule.coe_subtype]
  refine ⟨fun ⟨A, hA, B, hB, hE⟩ ↦
      ⟨⟨wittBracket R A B, wittBracket_mem_truncHamiltonianBar hA hB⟩, ⟨⟨A, hA⟩, ⟨B, hB⟩, rfl⟩, hE⟩,
    fun ⟨_, ⟨⟨A, hA⟩, ⟨B, hB⟩, h1⟩, h2⟩ ↦ ⟨A, hA, B, hB, h2 ▸ congrArg Subtype.val h1⟩⟩

/-- The pullback of `truncHamiltonian` into `truncHamiltonianBar` is its `derivedSubmodule`. -/
theorem comap_truncHamiltonian_eq_derivedSubmodule [Fact p.Prime] [CharP R p] :
    (truncHamiltonian R t p t_vec).comap (truncHamiltonianBar R t p t_vec).subtype =
      derivedSubmodule
        (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonianBar R t p t_vec)) := by
  rw [truncHamiltonian_eq_map_derivedSubmodule,
    Submodule.comap_map_eq_of_injective Subtype.val_injective]
end HamiltonianInstanceAPI

/-! ### Standard `ℤ`-Grading of `H_R(2k, 2t; t)` -/

/-- The degree-`r` component `H_r = span_R {D_H(x^(α) x^u) | α truncated, |α| + |u| = r + 2}`. -/
noncomputable def truncHamiltonianGradedPart (R : Type*) [CommRing R] {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) (r : ℤ) : Submodule R (WittSuperalgebra R (2 * k) (2 * t)) :=
  Submodule.span R {E | ∃ (α : Fin (2 * k) → ℕ) (u : Finset (Fin (2 * t))),
    IsTruncMultiIndex p t_vec α ∧ ((∑ i, α i + u.card : ℕ) : ℤ) = r + 2 ∧
      hamiltonianMap R (dpGrassmannMonomial R α u) = E}

/-- The degree-`r` component pulled back to a submodule of `↥(truncHamiltonian R t p t_vec)`. -/
noncomputable def truncHamiltonianGradedPartSub (R : Type*) [CommRing R] {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) (r : ℤ) : Submodule R ↥(truncHamiltonian R t p t_vec) :=
  (truncHamiltonianGradedPart R t p t_vec r).comap (truncHamiltonian R t p t_vec).subtype

theorem truncHamiltonianGradedPart_def (R : Type*) [CommRing R] {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) (r : ℤ) : truncHamiltonianGradedPart R t p t_vec r =
      Submodule.span R {E | ∃ (α : Fin (2 * k) → ℕ) (u : Finset (Fin (2 * t))),
        IsTruncMultiIndex p t_vec α ∧ ((∑ i, α i + u.card : ℕ) : ℤ) = r + 2 ∧
          hamiltonianMap R (dpGrassmannMonomial R α u) = E} := rfl

section TruncHamiltonianGradedAPI
variable {R : Type*} [CommRing R] {k t p : ℕ} {t_vec : Fin (2 * k) → ℕ}

theorem hamiltonianMap_monomial_mem_truncHamiltonianGradedPart {α : Fin (2 * k) → ℕ}
    {u : Finset (Fin (2 * t))} {r : ℤ} (hα : IsTruncMultiIndex p t_vec α)
    (hdeg : ((∑ i, α i + u.card : ℕ) : ℤ) = r + 2) :
    hamiltonianMap R (dpGrassmannMonomial R α u) ∈ truncHamiltonianGradedPart R t p t_vec r :=
  Submodule.subset_span ⟨α, u, hα, hdeg, rfl⟩

theorem truncHamiltonianGradedPart_le_truncHamiltonianBar (r : ℤ) :
    truncHamiltonianGradedPart R t p t_vec r ≤ truncHamiltonianBar R t p t_vec := by
  rw [truncHamiltonianGradedPart_def, Submodule.span_le]; rintro _ ⟨α, u, hα, _, rfl⟩
  exact ⟨dpGrassmannMonomial R α u, dpGrassmannMonomial_mem_truncDPGrassmannSubmodule hα u, rfl⟩

theorem isGradedSubmodule_truncHamiltonianGradedPart (r : ℤ) :
    IsGradedSubmodule (wittGrading R (2 * k) (2 * t))
      (truncHamiltonianGradedPart R t p t_vec r) := by
  intro d
  change truncHamiltonianGradedPart R t p t_vec r ≤
    (truncHamiltonianGradedPart R t p t_vec r).comap (proj (wittGrading R (2 * k) (2 * t)) d)
  rw [truncHamiltonianGradedPart_def, Submodule.span_le]
  rintro _ ⟨α, u, hα, hdeg, rfl⟩; simp only [SetLike.mem_coe, Submodule.mem_comap]
  have hmem := hamiltonianMap_mem_wittGrading (dpGrassmannMonomial_mem_grading (R := R) α u)
  by_cases hu : (u.card : ZMod 2) = d
  · rw [proj_of_mem_same _ (hu ▸ hmem)]
    exact hamiltonianMap_monomial_mem_truncHamiltonianGradedPart hα hdeg
  · rw [proj_of_mem_ne _ hmem hu]; exact Submodule.zero_mem _

private lemma sum_update_sub_one {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (hpos : 0 < α i) :
    ∑ j : Fin m, Function.update α i (α i - 1) j = (∑ j : Fin m, α j) - 1 := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update α i (α i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
  rw [Function.update_self, Finset.sum_congr rfl fun j hj ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _] at h1; omega

/-- Every `truncHamiltonianGradedPart ... r` sits inside `truncWittGradedPart ... r`. -/
theorem truncHamiltonianGradedPart_le_truncWittGradedPart (r : ℤ) :
    truncHamiltonianGradedPart R t p t_vec r ≤ truncWittGradedPart R (2 * t) p t_vec r := by
  rw [truncHamiltonianGradedPart_def, Submodule.span_le]; rintro _ ⟨α, u, hα, hdeg, rfl⟩
  refine ⟨hamiltonianMap_mem_truncWittSubmodule
    (dpGrassmannMonomial_mem_truncDPGrassmannSubmodule hα u), fun y β v hne ↦ ?_⟩
  rw [hamiltonianMap_apply_of_mem (dpGrassmannMonomial_mem_grading (R := R) α u) y,
    map_smul, map_units_smul, smul_apply, smul_apply] at hne
  have hne' : (dpGrassmannBasis R (2 * k) (2 * t)).repr
      (specialDeriv R (symplecticConj y) (dpGrassmannMonomial R α u)) (β, v) ≠ 0 :=
    fun h ↦ hne (by simp [h])
  rcases hy : symplecticConj y with i | j
  · rw [hy, specialDeriv_inl_monomial] at hne'
    split_ifs at hne' with hpos
    · rw [dpGrassmannBasis_repr_monomial, Finsupp.single_apply] at hne'; split_ifs at hne' with heq
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; have := sum_update_sub_one α i hpos
        have := (Nat.succ_le_of_lt hpos).trans
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)); omega
      · exact absurd rfl hne'
    · simp at hne'
  · rw [hy, specialDeriv_inr_monomial] at hne'
    split_ifs at hne' with hju
    · rw [map_zsmul, smul_apply, dpGrassmannBasis_repr_monomial,
        Finsupp.single_apply] at hne'; split_ifs at hne' with heq
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have := Finset.card_erase_of_mem hju; have := Finset.card_pos.mpr ⟨j, hju⟩; omega
      · simp at hne'
    · simp at hne'

/-- All graded components `truncHamiltonianGradedPart R t p t_vec r` with `r < -1` vanish. -/
theorem truncHamiltonianGradedPart_eq_bot_of_lt_neg_one {r : ℤ} (hr : r < -1) :
    truncHamiltonianGradedPart R t p t_vec r = ⊥ :=
  le_bot_iff.mp <| (truncHamiltonianGradedPart_le_truncWittGradedPart r).trans
    (truncWittGradedPart_eq_bot_of_lt_neg_one hr).le

/-- The degree-`(-1)` graded component is spanned by `{D_H(x_y) | y}`. -/
theorem truncHamiltonianGradedPart_neg_one_eq_span (hp : 1 < p) (ht : ∀ i, 0 < t_vec i) :
    truncHamiltonianGradedPart R t p t_vec (-1) = Submodule.span R
      {E | ∃ y : Fin (2 * k) ⊕ Fin (2 * t), hamiltonianMap R (genVar R y) = E} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [truncHamiltonianGradedPart_def, Submodule.span_le]; rintro _ ⟨α, u, _, hdeg, rfl⟩
    by_cases hu : u.card = 0
    · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := α)
        (by omega)
      have hsingle : α = Pi.single i 1 := funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; rw [Pi.single_eq_same]
          have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega
        · rw [Pi.single_eq_of_ne hji]
          have := Finset.add_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji); omega
      rw [Finset.card_eq_zero.mp hu, hsingle]; exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : u.card = 1)
      have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
      rw [hα0]; exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
  · rintro _ ⟨y | j, rfl⟩
    · exact hamiltonianMap_monomial_mem_truncHamiltonianGradedPart
        (isTruncMultiIndex_single hp ht y) (by simp)
    · exact hamiltonianMap_monomial_mem_truncHamiltonianGradedPart
        (isTruncMultiIndex_zero p t_vec) (by simp)

private lemma hamiltonianMap_mem_truncHamiltonianGradedPart_of_repr
    {f : DividedPowerGrassmann R (2 * k) (2 * t)} {r : ℤ}
    (hf : f ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec)
    (hdeg : ∀ α u, (dpGrassmannBasis R (2 * k) (2 * t)).repr f (α, u) ≠ 0 →
      ((∑ i, α i + u.card : ℕ) : ℤ) = r + 2) :
    hamiltonianMap R f ∈ truncHamiltonianGradedPart R t p t_vec r := by
  rw [← (dpGrassmannBasis R (2 * k) (2 * t)).linearCombination_repr f,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun ⟨α, u⟩ hp ↦ ?_
  rw [map_smul, dpGrassmannBasis_apply]; have hne := Finsupp.mem_support_iff.mp hp
  exact Submodule.smul_mem _ _
    (hamiltonianMap_monomial_mem_truncHamiltonianGradedPart (hf α u hne) (hdeg α u hne))

private lemma repr_mul_monomial_degree {α₁ α₂ : Fin (2 * k) → ℕ}
    {u₁ u₂ : Finset (Fin (2 * t))} {γ : Fin (2 * k) → ℕ} {w : Finset (Fin (2 * t))}
    (hne : (dpGrassmannBasis R (2 * k) (2 * t)).repr
      (dpGrassmannMonomial R α₁ u₁ * dpGrassmannMonomial R α₂ u₂) (γ, w) ≠ 0) :
    ∑ i, γ i + w.card = (∑ i, α₁ i + u₁.card) + (∑ i, α₂ i + u₂.card) := by
  by_cases hdisj : Disjoint u₁ u₂
  · rw [dpGrassmannMonomial_mul_dpGrassmannMonomial R α₁ α₂ hdisj, Units.smul_def, map_nsmul,
      map_zsmul, smul_apply, smul_apply, dpGrassmannBasis_repr_monomial,
      Finsupp.single_apply] at hne; split_ifs at hne with heq
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [Finset.card_union_of_disjoint hdisj]; simp only [Pi.add_apply, Finset.sum_add_distrib]
      omega
    · simp at hne
  · rw [dpGrassmannMonomial_mul_of_not_disjoint R α₁ α₂ hdisj, map_zero,
      zero_apply] at hne; exact absurd rfl hne

/-- The `ℤ`-grading of `H_R(2k, 2t; t)` respects the bracket: `[H_r1, H_r2] ⊆ H_(r1+r2)`. -/
theorem wittBracket_mem_truncHamiltonianGradedPart [Fact p.Prime] [CharP R p] {r₁ r₂ : ℤ}
    {E F : WittSuperalgebra R (2 * k) (2 * t)}
    (hE : E ∈ truncHamiltonianGradedPart R t p t_vec r₁)
    (hF : F ∈ truncHamiltonianGradedPart R t p t_vec r₂) :
    wittBracket R E F ∈ truncHamiltonianGradedPart R t p t_vec (r₁ + r₂) := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simpa using add_mem h1 h2)
    (fun c _ _ h ↦ by simpa using Submodule.smul_mem _ c h) hE
  rintro _ ⟨α, u, hα, hd₁, rfl⟩
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simpa using add_mem h1 h2)
    (fun c _ _ h ↦ by simpa using Submodule.smul_mem _ c h) hF
  rintro _ ⟨β, v, hβ, hd₂, rfl⟩; rw [wittBracket_hamiltonianMap]
  refine hamiltonianMap_mem_truncHamiltonianGradedPart_of_repr
    (poissonBracket_mem_truncDPGrassmannSubmodule
      (dpGrassmannMonomial_mem_truncDPGrassmannSubmodule hα u)
      (dpGrassmannMonomial_mem_truncDPGrassmannSubmodule hβ v)) fun γ w hne ↦ ?_
  rw [poissonBracket_apply_of_mem (dpGrassmannMonomial_mem_grading (R := R) α u),
    map_sum, sum_apply] at hne
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [map_smul, map_units_smul, smul_apply, smul_apply] at hy
  have hprod : (dpGrassmannBasis R (2 * k) (2 * t)).repr
      (specialDeriv R (symplecticConj y) (dpGrassmannMonomial R α u) *
        specialDeriv R y (dpGrassmannMonomial R β v)) (γ, w) ≠ 0 := fun h ↦ hy (by simp [h])
  rcases y with i | j
  · rw [symplecticConj_inl, specialDeriv_inl_monomial, specialDeriv_inl_monomial] at hprod
    split_ifs at hprod with h1 h2
    · have hdeg := repr_mul_monomial_degree hprod
      rw [sum_update_sub_one α (halfShift i) h1, sum_update_sub_one β i h2] at hdeg
      have := (Nat.succ_le_of_lt h1).trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
      have := (Nat.succ_le_of_lt h2).trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)); omega
    all_goals simp at hprod
  · rw [symplecticConj_inr, specialDeriv_inr_monomial, specialDeriv_inr_monomial] at hprod
    split_ifs at hprod with h1 h2
    · rw [smul_mul_assoc, mul_smul_comm, map_zsmul, map_zsmul, smul_apply,
        smul_apply] at hprod
      have hdeg := repr_mul_monomial_degree (R := R) (α₁ := α) (α₂ := β)
        (u₁ := u.erase (halfShift j)) (u₂ := v.erase j) (γ := γ) (w := w)
        fun h ↦ hprod (by simp [h])
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h2] at hdeg
      have := Finset.card_pos.mpr ⟨halfShift j, h1⟩
      have := Finset.card_pos.mpr ⟨j, h2⟩; omega
    all_goals simp at hprod
end TruncHamiltonianGradedAPI
end HamiltonianSuperalgebras

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses
variable {R : Type*} [CommRing R] [Nontrivial R] {k t : ℕ}

private lemma one_ne_zero_dpGrassmann :
    (1 : DividedPowerGrassmann R (2 * k) (2 * t)) ≠ 0 := fun h ↦ one_ne_zero <| by
  have hr := congrArg (fun x ↦ (dpGrassmannBasis R (2 * k) (2 * t)).repr x (0, ∅)) h
  rwa [repr_one_zero_empty, map_zero, zero_apply] at hr

private lemma neg_symplecticSign_smul_one_ne_zero (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    (-symplecticSign R (symplecticConj y)) •
      (1 : DividedPowerGrassmann R (2 * k) (2 * t)) ≠ 0 := fun h ↦ one_ne_zero_dpGrassmann <| by
  have h1 := congrArg (fun x ↦ (-symplecticSign R (symplecticConj y)) • x) h
  simpa only [smul_smul, neg_mul_neg, symplecticSign_mul_self, one_smul, smul_zero] using h1

/-- Over any nontrivial commutative ring `R`, `D_H(x_y) ≠ 0` for every coordinate index `y`. -/
theorem hamiltonianMap_genVar_ne_zero (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    hamiltonianMap R (genVar R y) ≠ 0 := fun h ↦ neg_symplecticSign_smul_one_ne_zero y <| by
  have hz := congrFun h (symplecticConj y)
  rwa [hamiltonianMap_genVar, Pi.single_eq_same, Pi.zero_apply] at hz

/-- Over any nontrivial commutative ring `R`, `{x_y, x_{y'}} ≠ 0` for every `y`. -/
theorem exists_poissonBracket_ne_zero (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    ∃ f g : DividedPowerGrassmann R (2 * k) (2 * t), poissonBracket R f g ≠ 0 :=
  ⟨genVar R y, genVar R (symplecticConj y), fun h ↦ neg_symplecticSign_smul_one_ne_zero y <| by
    rwa [poissonBracket_genVar_genVar, ite_eq_left rfl] at h⟩

/-- Non-vacuity and non-tautology witness for `ker D_H`: both nonzero kernel elements (`1`) and
non-kernel elements (`x_y`) exist over any nontrivial commutative ring `R`. -/
theorem exists_mem_and_not_mem_ker_hamiltonianMap (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    (∃ f : DividedPowerGrassmann R (2 * k) (2 * t), f ≠ 0 ∧ hamiltonianMap R f = 0) ∧
      (∃ g : DividedPowerGrassmann R (2 * k) (2 * t), hamiltonianMap R g ≠ 0) :=
  ⟨⟨1, one_ne_zero_dpGrassmann, hamiltonianMap_one⟩, ⟨genVar R y, hamiltonianMap_genVar_ne_zero y⟩⟩
end Witnesses

end
end LieSuperalgebra
