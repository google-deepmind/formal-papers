module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection

import TauCeti.Data.Fin.Sum
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.SumRootGeneration
import TauCeti.LinearAlgebra.SymplecticGroup.BlockSucc

/-!
# Integral Symplectic Transvection Generation and Torelli Kernels

This module develops the Torelli kernel of group representations and establishes the inductive
Euclidean-algorithm generation theorem for the integral symplectic group
$\mathrm{Sp}_{2m}(\mathbb{Z})$ (`TauCeti.GLSymplecticFin m ℤ`) across all ranks $m \ge 0$:

1. **Torelli kernels**:
   - `MonoidHom.torelliSubgroup` and `TauCeti.GLSymplecticFin.torelliSubgroup`: the normal Torelli
     kernel $\mathcal{I}(\rho) = \ker(\rho) \trianglelefteq G$ of a group homomorphism
     $\rho : G \to Q$ (and of an integral symplectic representation
     $\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$), together with the first isomorphism theorem
     `MonoidHom.quotientTorelliMulEquivOfSurjective` and
     `TauCeti.GLSymplecticFin.quotientTorelliMulEquivOfSurjective` when $\rho$ is surjective.
2. **Elementary symplectic transvection generation**:
   - `TauCeti.GLSymplecticFin.elementaryTransvectionSet`: the finite set $\mathcal{S}_m$ of
     parameter-$1$ symplectic transvections along $e_i$, $f_i$ ($0 \le i < m$), and $e_i + f_j$
     ($0 \le i, j < m$, $i \ne j$), with `TauCeti.GLSymplecticFin.finite_elementaryTransvectionSet`.
   - `TauCeti.GLSymplecticFin.closure_elementaryTransvectionSet_eq_top` and
     `TauCeti.GLSymplecticFin.closure_symplecticTransvection_int_eq_top`: inductive Euclidean
     generation of $\mathrm{Sp}_{2m}(\mathbb{Z})$ by $\mathcal{S}_m$ and by all integral symplectic
     transvections $\tau_{v, c}$.
   - `TauCeti.GLSymplecticFin.surjective_iff_elementaryTransvectionSet_subset_range` and
     `TauCeti.GLSymplecticFin.quotientTorelliMulEquivOfElementaryTransvectionSetSubsetRange`:
     characterization of surjective homomorphisms $\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$ via
     realization of $\mathcal{S}_m$.

## Main declarations

* `MonoidHom.torelliSubgroup`, `MonoidHom.quotientTorelliMulEquivOfSurjective`
* `TauCeti.GLSymplecticFin.torelliSubgroup`,
  `TauCeti.GLSymplecticFin.quotientTorelliMulEquivOfSurjective`
* `TauCeti.GLSymplecticFin.elementaryTransvectionSet`,
  `TauCeti.GLSymplecticFin.finite_elementaryTransvectionSet`,
  `TauCeti.GLSymplecticFin.closure_elementaryTransvectionSet_eq_top`,
  `TauCeti.GLSymplecticFin.closure_symplecticTransvection_int_eq_top`,
  `TauCeti.GLSymplecticFin.surjective_iff_elementaryTransvectionSet_subset_range`,
  `TauCeti.GLSymplecticFin.quotientTorelliMulEquivOfElementaryTransvectionSetSubsetRange`
-/

@[expose] public section

open Matrix Finset

/-! ### 1. General and symplectic Torelli kernels -/

namespace MonoidHom

variable {G Q : Type*} [Group G] [Group Q]

/-- The **Torelli subgroup** $\mathcal{I}(\rho) = \ker(\rho) \trianglelefteq G$ of a group
homomorphism $\rho : G \to Q$. -/
def torelliSubgroup (ρ : G →* Q) : Subgroup G := ρ.ker

/-- Definitional unfolding of `MonoidHom.torelliSubgroup`. -/
lemma torelliSubgroup_def (ρ : G →* Q) : ρ.torelliSubgroup = ρ.ker := rfl

/-- Membership criterion for `MonoidHom.torelliSubgroup`. -/
@[simp, grind =]
theorem mem_torelliSubgroup_iff {ρ : G →* Q} {g : G} :
    g ∈ ρ.torelliSubgroup ↔ ρ g = 1 := Iff.rfl

/-- The Torelli subgroup of any group homomorphism is normal. -/
instance instNormalTorelliSubgroup (ρ : G →* Q) : ρ.torelliSubgroup.Normal := ρ.normal_ker

/-- First isomorphism theorem for a surjective representation $\rho : G \to Q$: the quotient modulo
the Torelli subgroup $\mathcal{I}(\rho)$ is canonically isomorphic to $Q$. -/
noncomputable def quotientTorelliMulEquivOfSurjective {ρ : G →* Q}
    (hρ : Function.Surjective ρ) : G ⧸ ρ.torelliSubgroup ≃* Q :=
  QuotientGroup.quotientKerEquivOfSurjective ρ hρ

/-- Evaluation of `MonoidHom.quotientTorelliMulEquivOfSurjective` on a coset `QuotientGroup.mk g`.
-/
@[simp]
theorem quotientTorelliMulEquivOfSurjective_mk {ρ : G →* Q} (hρ : Function.Surjective ρ) (g : G) :
    ρ.quotientTorelliMulEquivOfSurjective hρ (QuotientGroup.mk g) = ρ g := rfl

/-- Right-inverse property of `(MonoidHom.quotientTorelliMulEquivOfSurjective hρ).symm`. -/
@[simp]
theorem lift_quotientTorelliMulEquivOfSurjective_symm {ρ : G →* Q}
    (hρ : Function.Surjective ρ) (q : Q) :
    QuotientGroup.lift ρ.torelliSubgroup ρ (fun _ hx ↦ hx)
      ((ρ.quotientTorelliMulEquivOfSurjective hρ).symm q) = q :=
  (ρ.quotientTorelliMulEquivOfSurjective hρ).apply_symm_apply q

end MonoidHom

namespace TauCeti.GLSymplecticFin

/-- The **Torelli subgroup** $\mathcal{I}(\rho) = \ker(\rho) \trianglelefteq G$ of a symplectic
representation $\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$. -/
def torelliSubgroup {G : Type*} [Group G] {m : ℕ} (ρ : G →* GLSymplecticFin m ℤ) : Subgroup G :=
  ρ.ker

/-- Definitional unfolding of `GLSymplecticFin.torelliSubgroup`. -/
lemma torelliSubgroup_def {G : Type*} [Group G] {m : ℕ} (ρ : G →* GLSymplecticFin m ℤ) :
    torelliSubgroup ρ = ρ.ker := rfl

/-- Membership criterion for `GLSymplecticFin.torelliSubgroup`. -/
@[simp, grind =]
theorem mem_torelliSubgroup_iff {G : Type*} [Group G] {m : ℕ}
    {ρ : G →* GLSymplecticFin m ℤ} {g : G} :
    g ∈ torelliSubgroup ρ ↔ ρ g = 1 := Iff.rfl

/-- Compatibility with `MonoidHom.torelliSubgroup`. -/
theorem torelliSubgroup_eq_monoidHom_torelliSubgroup {G : Type*} [Group G] {m : ℕ}
    (ρ : G →* GLSymplecticFin m ℤ) : torelliSubgroup ρ = ρ.torelliSubgroup := rfl

/-- The Torelli subgroup of any symplectic representation is normal. -/
instance instNormalTorelliSubgroup {G : Type*} [Group G] {m : ℕ}
    (ρ : G →* GLSymplecticFin m ℤ) : (torelliSubgroup ρ).Normal := ρ.normal_ker

/-- First isomorphism theorem for a surjective symplectic representation
$\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$. -/
noncomputable def quotientTorelliMulEquivOfSurjective {G : Type*} [Group G] {m : ℕ}
    {ρ : G →* GLSymplecticFin m ℤ} (hρ : Function.Surjective ρ) :
    G ⧸ torelliSubgroup ρ ≃* GLSymplecticFin m ℤ :=
  QuotientGroup.quotientKerEquivOfSurjective ρ hρ

/-- Evaluation of `GLSymplecticFin.quotientTorelliMulEquivOfSurjective` on `QuotientGroup.mk g`. -/
@[simp]
theorem quotientTorelliMulEquivOfSurjective_mk {G : Type*} [Group G] {m : ℕ}
    {ρ : G →* GLSymplecticFin m ℤ} (hρ : Function.Surjective ρ) (g : G) :
    quotientTorelliMulEquivOfSurjective hρ (QuotientGroup.mk g) = ρ g := rfl

/-- Right-inverse property of `(GLSymplecticFin.quotientTorelliMulEquivOfSurjective hρ).symm`. -/
@[simp]
theorem lift_quotientTorelliMulEquivOfSurjective_symm {G : Type*} [Group G] {m : ℕ}
    {ρ : G →* GLSymplecticFin m ℤ} (hρ : Function.Surjective ρ) (A : GLSymplecticFin m ℤ) :
    QuotientGroup.lift (torelliSubgroup ρ) ρ (fun _ hx ↦ hx)
      ((quotientTorelliMulEquivOfSurjective hρ).symm A) = A :=
  (quotientTorelliMulEquivOfSurjective hρ).apply_symm_apply A

/-! ### 2. Elementary symplectic transvection generation of $\mathrm{Sp}_{2m}(\mathbb{Z})$ -/

/-- The finite set $\mathcal{S}_m \subseteq \mathrm{Sp}_{2m}(\mathbb{Z})$ of elementary
parameter-$1$ symplectic transvections along $e_i$, $f_i$ ($0 \le i < m$), and $e_i + f_j$
($0 \le i, j < m$, $i \ne j$). -/
def elementaryTransvectionSet (m : ℕ) : Set (GLSymplecticFin m ℤ) :=
  (Set.range fun i : Fin m ↦
      symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i)) 1) 1) ∪
    (Set.range fun i : Fin m ↦
      symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inr i)) 1) 1) ∪
    {g | ∃ i j : Fin m, i ≠ j ∧
      g = symplecticTransvection
        (Pi.single (finSumFinEquiv (Sum.inl i)) 1 + Pi.single (finSumFinEquiv (Sum.inr j)) 1) 1}

/-- Definitional unfolding of `elementaryTransvectionSet`. -/
lemma elementaryTransvectionSet_def (m : ℕ) :
    elementaryTransvectionSet m =
      (Set.range fun i : Fin m ↦
          symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i)) 1) 1) ∪
        (Set.range fun i : Fin m ↦
          symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inr i)) 1) 1) ∪
        {g | ∃ i j : Fin m, i ≠ j ∧
          g = symplecticTransvection
            (Pi.single (finSumFinEquiv (Sum.inl i)) 1 +
              Pi.single (finSumFinEquiv (Sum.inr j)) 1) 1} := rfl

/-- Membership characterization for `elementaryTransvectionSet m`. -/
@[grind =]
theorem mem_elementaryTransvectionSet_iff {m : ℕ} {g : GLSymplecticFin m ℤ} :
    g ∈ elementaryTransvectionSet m ↔
      (∃ i : Fin m, symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i)) 1) 1 = g) ∨
        (∃ i : Fin m, symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inr i)) 1) 1 = g) ∨
        ∃ i j : Fin m, i ≠ j ∧
          g = symplecticTransvection
            (Pi.single (finSumFinEquiv (Sum.inl i)) 1 +
              Pi.single (finSumFinEquiv (Sum.inr j)) 1) 1 := by
  simp only [elementaryTransvectionSet_def, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq,
    or_assoc]

/-- The elementary symplectic transvection set $\mathcal{S}_m$ is finite for every
$m \in \mathbb{N}$. -/
theorem finite_elementaryTransvectionSet (m : ℕ) : (elementaryTransvectionSet m).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union <|
    (Set.finite_range fun p : Fin m × Fin m ↦
      symplecticTransvection
        (Pi.single (finSumFinEquiv (Sum.inl p.1)) 1 +
          Pi.single (finSumFinEquiv (Sum.inr p.2)) 1) 1).subset
      fun _ ⟨i, j, ⟨_, hg⟩⟩ ↦ ⟨(i, j), hg.symm⟩

section IntegralGeneration

open Fin (finSumFinEquiv_inl_ne_inr finSumFinEquiv_inr_ne_inl)

private lemma coe_mulEquivGLSymplectic_symm (m : ℕ) (R : Type*) [CommRing R]
    (N : GLSymplectic (Fin m) R) :
    (((mulEquivGLSymplectic m R).symm N : GLSymplecticFin m R) : GL (Fin (m + m)) R) =
      (Equiv.reindexGL finSumFinEquiv.symm R).symm (N : GL (Fin m ⊕ Fin m) R) := by
  apply (Equiv.reindexGL finSumFinEquiv.symm R).injective
  rw [← coe_mulEquivGLSymplectic, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

private abbrev inlIdx (m : ℕ) (i : Fin m) : Fin (m + m) :=
  (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)) (Sum.inl i)

private abbrev inrIdx (m : ℕ) (i : Fin m) : Fin (m + m) :=
  (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)) (Sum.inr i)

private abbrev toMat {m : ℕ} (g : GLSymplecticFin m ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ :=
  ((g : GL (Fin (m + m)) ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)

private def act {m : ℕ} (g : GLSymplecticFin m ℤ) (v : Fin (m + m) → ℤ) : Fin (m + m) → ℤ :=
  toMat g *ᵥ v

private lemma act_one {m : ℕ} (v : Fin (m + m) → ℤ) : act (1 : GLSymplecticFin m ℤ) v = v := by
  simp [act, toMat]

private lemma act_mul {m : ℕ} (g h : GLSymplecticFin m ℤ) (v : Fin (m + m) → ℤ) :
    act (g * h) v = act g (act h v) := by simp [act, toMat, mulVec_mulVec]

private lemma single_eval {n : ℕ} (a x : Fin n) (c : ℤ) :
    c * (Pi.single a (1 : ℤ) : Fin n → ℤ) x = if x = a then c else 0 := by
  by_cases h : x = a
  · subst h; simp
  · rw [ite_eq_right h, Pi.single_eq_of_ne h, mul_zero]

private lemma posLong_act {m : ℕ} (i : Fin m) (c : ℤ) (v : Fin (m + m) → ℤ) (x : Fin (m + m)) :
    act (positiveLongRootTransvectionUnit i c) v x =
      if x = inlIdx m i then v (inlIdx m i) + c * v (inrIdx m i) else v x := by
  simp only [act, toMat, coe_positiveLongRootTransvectionUnit,
    coe_transvectionUnit_eq_one_add_single, add_mulVec, one_mulVec, Pi.add_apply,
    single_mulVec_eq, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = inlIdx m i
  · subst hx; simp [inlIdx, inrIdx]
  · rw [ite_eq_right hx, Pi.single_eq_of_ne hx, mul_zero, add_zero]

private lemma negLong_act {m : ℕ} (i : Fin m) (c : ℤ) (v : Fin (m + m) → ℤ) (x : Fin (m + m)) :
    act (negativeLongRootTransvectionUnit i c) v x =
      if x = inrIdx m i then v (inrIdx m i) + c * v (inlIdx m i) else v x := by
  simp only [act, toMat, coe_negativeLongRootTransvectionUnit,
    coe_transvectionUnit_eq_one_add_single, add_mulVec, one_mulVec, Pi.add_apply,
    single_mulVec_eq, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = inrIdx m i
  · subst hx; simp [inlIdx, inrIdx]
  · rw [ite_eq_right hx, Pi.single_eq_of_ne hx, mul_zero, add_zero]

private lemma diffShort_act {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) (v : Fin (m + m) → ℤ)
    (x : Fin (m + m)) :
    act (differenceShortRootUnit hij c) v x =
      if x = inlIdx m i then v (inlIdx m i) + c * v (inlIdx m j)
      else if x = inrIdx m j then v (inrIdx m j) - c * v (inrIdx m i)
      else v x := by
  simp only [act, toMat, coe_differenceShortRootUnit_eq_one_add_single_sub_single,
    sub_mulVec, add_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply,
    single_mulVec_eq, Pi.smul_apply, smul_eq_mul, single_eval]
  by_cases h1 : x = inlIdx m i
  · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right (finSumFinEquiv_inl_ne_inr i j), sub_zero]
  · rw [ite_eq_right h1, ite_eq_right h1, add_zero]
    by_cases h2 : x = inrIdx m j
    · subst h2; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h2, ite_eq_right h2, sub_zero]

private lemma posSumShort_act {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) (v : Fin (m + m) → ℤ)
    (x : Fin (m + m)) :
    act (positiveSumShortRootUnit hij c) v x =
      if x = inlIdx m i then v (inlIdx m i) + c * v (inrIdx m j)
      else if x = inlIdx m j then v (inlIdx m j) + c * v (inrIdx m i)
      else v x := by
  have hmat : toMat (positiveSumShortRootUnit hij c) =
      1 + Matrix.single (inlIdx m i) (inrIdx m j) c +
        Matrix.single (inlIdx m j) (inrIdx m i) c := by
    rw [toMat, coe_positiveSumShortRootUnit, Units.val_mul,
      coe_transvectionUnit_eq_one_add_single, coe_transvectionUnit_eq_one_add_single,
      Matrix.one_add_single_mul_one_add_single_of_ne (finSumFinEquiv_inl_ne_inr j j).symm]
  simp only [act, hmat, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec_eq,
    Pi.smul_apply, smul_eq_mul, single_eval]
  by_cases h1 : x = inlIdx m i
  · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right (differenceShortRoot_first_indices_ne hij), add_zero]
  · rw [ite_eq_right h1, ite_eq_right h1, add_zero]
    by_cases h2 : x = inlIdx m j
    · subst h2; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h2, ite_eq_right h2, add_zero]

private lemma transvection_zpow {m : ℕ} (v : Fin (m + m) → ℤ) (c : ℤ) :
    (symplecticTransvection v (1 : ℤ)) ^ c = symplecticTransvection v c := by
  simpa using (map_zpow (symplecticTransvectionHom v) (Multiplicative.ofAdd (1 : ℤ)) c).symm

private lemma inl_mem_closure {m : ℕ} (i : Fin m) (c : ℤ) :
    symplecticTransvection (Pi.single (inlIdx m i) 1) c ∈
      Subgroup.closure (elementaryTransvectionSet m) := by
  rw [← transvection_zpow]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))) c

private lemma inr_mem_closure {m : ℕ} (i : Fin m) (c : ℤ) :
    symplecticTransvection (Pi.single (inrIdx m i) 1) c ∈
      Subgroup.closure (elementaryTransvectionSet m) := by
  rw [← transvection_zpow]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))) c

private lemma sum_mem_closure {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) :
    symplecticTransvection (Pi.single (inlIdx m i) 1 + Pi.single (inrIdx m j) 1) c ∈
      Subgroup.closure (elementaryTransvectionSet m) := by
  rw [← transvection_zpow]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr ⟨i, j, ⟨hij, rfl⟩⟩)) c

private lemma posLong_mem_closure {m : ℕ} (i : Fin m) (c : ℤ) :
    positiveLongRootTransvectionUnit i c ∈ Subgroup.closure (elementaryTransvectionSet m) := by
  rw [positiveLongRootTransvectionUnit_eq_symplecticTransvection]; exact inl_mem_closure i (-c)

private lemma negLong_mem_closure {m : ℕ} (i : Fin m) (c : ℤ) :
    negativeLongRootTransvectionUnit i c ∈ Subgroup.closure (elementaryTransvectionSet m) := by
  rw [negativeLongRootTransvectionUnit_eq_symplecticTransvection]; exact inr_mem_closure i c

private lemma diffShort_mem_closure {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) :
    differenceShortRootUnit hij c ∈ Subgroup.closure (elementaryTransvectionSet m) := by
  rw [differenceShortRootUnit_eq_symplecticTransvection]
  exact mul_mem (mul_mem (sum_mem_closure hij c) (inl_mem_closure i (-c))) (inr_mem_closure j (-c))

private lemma posSumShort_mem_closure {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) :
    positiveSumShortRootUnit hij c ∈ Subgroup.closure (elementaryTransvectionSet m) :=
  positiveSumShortRootUnit_mem_of_difference_long _ hij c
    (diffShort_mem_closure hij 1) (posLong_mem_closure j c) (posLong_mem_closure i c)

private def planeSwap {m : ℕ} (i : Fin m) : GLSymplecticFin m ℤ :=
  positiveLongRootTransvectionUnit i 1 * negativeLongRootTransvectionUnit i (-1) *
    positiveLongRootTransvectionUnit i 1

private lemma planeSwap_mem_closure {m : ℕ} (i : Fin m) :
    planeSwap i ∈ Subgroup.closure (elementaryTransvectionSet m) :=
  mul_mem (mul_mem (posLong_mem_closure i 1) (negLong_mem_closure i (-1))) (posLong_mem_closure i 1)

private lemma planeSwap_act_inr {m : ℕ} (i : Fin m) (u : Fin (m + m) → ℤ) :
    act (planeSwap i) u (inrIdx m i) = -u (inlIdx m i) := by
  simp only [planeSwap, act_mul, posLong_act, negLong_act, ite_true,
    ite_eq_right (finSumFinEquiv_inr_ne_inl i i), ite_eq_right (finSumFinEquiv_inl_ne_inr i i)]
  ring

private lemma planeSwap_act_oth {m : ℕ} (i : Fin m) (u : Fin (m + m) → ℤ) {x : Fin (m + m)}
    (hx1 : x ≠ inlIdx m i) (hx2 : x ≠ inrIdx m i) :
    act (planeSwap i) u x = u x := by
  simp only [planeSwap, act_mul, posLong_act, negLong_act, ite_eq_right hx1, ite_eq_right hx2]

private lemma sq_planeSwap_act_single_inl {m : ℕ} (i : Fin m) :
    act (planeSwap i * planeSwap i) (Pi.single (inlIdx m i) 1) = -Pi.single (inlIdx m i) 1 := by
  ext x
  by_cases hx1 : x = inlIdx m i
  · subst hx1
    simp only [planeSwap, act_mul, posLong_act, negLong_act, ite_true,
      ite_eq_right (finSumFinEquiv_inr_ne_inl i i), ite_eq_right (finSumFinEquiv_inl_ne_inr i i),
      Pi.neg_apply, Pi.single_eq_same]
    ring
  · by_cases hx2 : x = inrIdx m i
    · subst hx2
      simp only [planeSwap, act_mul, posLong_act, negLong_act, ite_true,
        ite_eq_right (finSumFinEquiv_inr_ne_inl i i), ite_eq_right (finSumFinEquiv_inl_ne_inr i i),
        Pi.neg_apply, Pi.single_eq_of_ne (finSumFinEquiv_inr_ne_inl i i)]
      ring
    · rw [act_mul, planeSwap_act_oth i _ hx1 hx2, planeSwap_act_oth i _ hx1 hx2,
        Pi.neg_apply, Pi.single_eq_of_ne hx1, neg_zero]

private lemma clear_plane_inr {m : ℕ} (i : Fin m) (v : Fin (m + m) → ℤ) :
    ∃ h ∈ Subgroup.closure (elementaryTransvectionSet m),
      act h v (inrIdx m i) = 0 ∧
      ∀ x, x ≠ inlIdx m i → x ≠ inrIdx m i → act h v x = v x := by
  suffices ∀ (k : ℕ) (w : Fin (m + m) → ℤ), (w (inrIdx m i)).natAbs ≤ k →
      ∃ h ∈ Subgroup.closure (elementaryTransvectionSet m),
        act h w (inrIdx m i) = 0 ∧
        ∀ x, x ≠ inlIdx m i → x ≠ inrIdx m i → act h w x = w x from
    this (v (inrIdx m i)).natAbs v le_rfl
  intro k; induction k using Nat.strongRecOn with | ind k ih =>
  intro w hk
  by_cases h0 : w (inrIdx m i) = 0
  · exact ⟨1, one_mem _, by rw [act_one]; exact h0, fun _ _ _ ↦ by rw [act_one]⟩
  · let q := w (inlIdx m i) / w (inrIdx m i)
    let g1 := positiveLongRootTransvectionUnit i (-q)
    let g := planeSwap i * g1
    have hg_mem := mul_mem (planeSwap_mem_closure i) (posLong_mem_closure i (-q))
    have hw1_inl : act g1 w (inlIdx m i) = w (inlIdx m i) % w (inrIdx m i) := by
      rw [posLong_act, ite_eq_left rfl]
      linarith [(Int.mul_ediv_add_emod (w (inlIdx m i)) (w (inrIdx m i))).symm]
    have hrem : (act g w (inrIdx m i)).natAbs < k := by
      rw [act_mul, planeSwap_act_inr, hw1_inl, Int.natAbs_neg]
      have h1 := Int.emod_nonneg (w (inlIdx m i)) h0
      have h2 : w (inlIdx m i) % w (inrIdx m i) < |w (inrIdx m i)| := by
        rw [← Int.emod_abs]; exact Int.emod_lt_of_pos _ (abs_pos.mpr h0)
      exact lt_of_lt_of_le
        (by simpa only [Int.natAbs_abs] using Int.natAbs_lt_natAbs_of_nonneg_of_lt h1 h2) hk
    obtain ⟨h', hh'_mem, hh'_0, hh'_oth⟩ := ih _ hrem (act g w) le_rfl
    refine ⟨h' * g, mul_mem hh'_mem hg_mem, by rw [act_mul]; exact hh'_0, fun x hx1 hx2 ↦ ?_⟩
    rw [act_mul, hh'_oth x hx1 hx2, act_mul, planeSwap_act_oth i _ hx1 hx2,
      posLong_act, ite_eq_right hx1]

private lemma clear_all_inr {m : ℕ} (v : Fin (m + m) → ℤ) :
    ∃ h ∈ Subgroup.closure (elementaryTransvectionSet m),
      ∀ i : Fin m, act h v (inrIdx m i) = 0 := by
  suffices ∀ (s : Finset (Fin m)),
      ∃ h ∈ Subgroup.closure (elementaryTransvectionSet m),
        ∀ i ∈ s, act h v (inrIdx m i) = 0 from
    let ⟨h, hm, hs⟩ := this Finset.univ; ⟨h, hm, fun i ↦ hs i (Finset.mem_univ i)⟩
  intro s; classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | insert a s has ih =>
    obtain ⟨h1, hh1_mem, hh1_s⟩ := ih
    obtain ⟨h2, hh2_mem, hh2_a, hh2_oth⟩ := clear_plane_inr a (act h1 v)
    refine ⟨h2 * h1, mul_mem hh2_mem hh1_mem, fun i hi ↦ ?_⟩
    rw [act_mul]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hh2_a
    · rw [hh2_oth (inrIdx m i) (finSumFinEquiv_inr_ne_inl i a)
        (differenceShortRoot_second_indices_ne (fun h ↦ has (h.symm ▸ his)))]; exact hh1_s i his

private lemma diffShort_preserves_inr_zero {m : ℕ} {a b : Fin m} (hab : a ≠ b) (c : ℤ)
    {u : Fin (m + m) → ℤ} (hu : ∀ j : Fin m, u (inrIdx m j) = 0) (j : Fin m) :
    act (differenceShortRootUnit hab c) u (inrIdx m j) = 0 := by
  rw [diffShort_act, ite_eq_right (finSumFinEquiv_inr_ne_inl j a)]
  by_cases hjb : j = b
  · subst hjb; rw [ite_eq_left rfl, hu j, hu a, mul_zero, sub_zero]
  · rw [ite_eq_right (differenceShortRoot_second_indices_ne (Ne.symm hjb)), hu j]

private def inlSwap {m : ℕ} {a b : Fin m} (hab : a ≠ b) : GLSymplecticFin m ℤ :=
  differenceShortRootUnit hab 1 * differenceShortRootUnit hab.symm (-1) *
    differenceShortRootUnit hab 1

private lemma inlSwap_mem_closure {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    inlSwap hab ∈ Subgroup.closure (elementaryTransvectionSet m) :=
  mul_mem (mul_mem (diffShort_mem_closure hab 1) (diffShort_mem_closure hab.symm (-1)))
    (diffShort_mem_closure hab 1)

private lemma clear_inl_pair {m : ℕ} (i : Fin m) (v : Fin ((m + 1) + (m + 1)) → ℤ)
    (h_inr : ∀ j : Fin (m + 1), v (inrIdx (m + 1) j) = 0) :
    ∃ h ∈ Subgroup.closure (elementaryTransvectionSet (m + 1)),
      act h v (inlIdx (m + 1) i.castSucc) = 0 ∧
      (∀ j : Fin (m + 1), act h v (inrIdx (m + 1) j) = 0) ∧
      (∀ j : Fin m, j ≠ i →
        act h v (inlIdx (m + 1) j.castSucc) = v (inlIdx (m + 1) j.castSucc)) := by
  have hil : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
  suffices ∀ (k : ℕ) (w : Fin ((m + 1) + (m + 1)) → ℤ),
      (∀ j : Fin (m + 1), w (inrIdx (m + 1) j) = 0) →
      (w (inlIdx (m + 1) i.castSucc)).natAbs ≤ k →
      ∃ h ∈ Subgroup.closure (elementaryTransvectionSet (m + 1)),
        act h w (inlIdx (m + 1) i.castSucc) = 0 ∧
        (∀ j : Fin (m + 1), act h w (inrIdx (m + 1) j) = 0) ∧
        (∀ j : Fin m, j ≠ i →
          act h w (inlIdx (m + 1) j.castSucc) = w (inlIdx (m + 1) j.castSucc)) from
    this (v (inlIdx (m + 1) i.castSucc)).natAbs v h_inr le_rfl
  intro k; induction k using Nat.strongRecOn with | ind k ih =>
  intro w hwinr hk
  by_cases h0 : w (inlIdx (m + 1) i.castSucc) = 0
  · exact ⟨1, one_mem _, by rw [act_one]; exact h0,
      fun j ↦ by rw [act_one]; exact hwinr j, fun _ _ ↦ by rw [act_one]⟩
  · let q := w (inlIdx (m + 1) (Fin.last m)) / w (inlIdx (m + 1) i.castSucc)
    let g1 := differenceShortRootUnit hil.symm (-q)
    let g := inlSwap hil * g1
    have hg_mem := mul_mem (inlSwap_mem_closure hil) (diffShort_mem_closure hil.symm (-q))
    have hw1_last : act g1 w (inlIdx (m + 1) (Fin.last m)) =
        w (inlIdx (m + 1) (Fin.last m)) % w (inlIdx (m + 1) i.castSucc) := by
      rw [diffShort_act, ite_eq_left rfl]
      linarith [(Int.mul_ediv_add_emod (w (inlIdx (m + 1) (Fin.last m)))
        (w (inlIdx (m + 1) i.castSucc))).symm]
    have hg2_i : ∀ u : Fin ((m + 1) + (m + 1)) → ℤ,
        act (inlSwap hil) u (inlIdx (m + 1) i.castSucc) = u (inlIdx (m + 1) (Fin.last m)) := by
      intro u
      simp only [inlSwap, act_mul, diffShort_act, ite_true,
        ite_eq_right (differenceShortRoot_first_indices_ne hil.symm),
        ite_eq_right (differenceShortRoot_first_indices_ne hil),
        ite_eq_right (finSumFinEquiv_inl_ne_inr _ _)]
      ring
    have hg_inr : ∀ j : Fin (m + 1), act g w (inrIdx (m + 1) j) = 0 := fun j ↦ by
      simp only [g, inlSwap, act_mul]
      exact diffShort_preserves_inr_zero hil 1 (diffShort_preserves_inr_zero hil.symm (-1)
        (diffShort_preserves_inr_zero hil 1 (diffShort_preserves_inr_zero hil.symm (-q) hwinr))) j
    have hrem : (act g w (inlIdx (m + 1) i.castSucc)).natAbs < k := by
      rw [act_mul, hg2_i, hw1_last]
      have h1 := Int.emod_nonneg (w (inlIdx (m + 1) (Fin.last m))) h0
      have h2 : w (inlIdx (m + 1) (Fin.last m)) % w (inlIdx (m + 1) i.castSucc) <
          |w (inlIdx (m + 1) i.castSucc)| := by
        rw [← Int.emod_abs]; exact Int.emod_lt_of_pos _ (abs_pos.mpr h0)
      exact lt_of_lt_of_le
        (by simpa only [Int.natAbs_abs] using Int.natAbs_lt_natAbs_of_nonneg_of_lt h1 h2) hk
    obtain ⟨h', hh'_mem, hh'_0, hh'_inr, hh'_oth⟩ := ih _ hrem (act g w) hg_inr le_rfl
    refine ⟨h' * g, mul_mem hh'_mem hg_mem, by rw [act_mul]; exact hh'_0,
      fun j ↦ by rw [act_mul]; exact hh'_inr j, fun j hji ↦ ?_⟩
    have hji' := (Fin.castSucc_injective m).ne hji
    have hjl := Fin.castSucc_ne_last j
    rw [act_mul, hh'_oth j hji]
    simp only [g, g1, inlSwap, act_mul, diffShort_act,
      ite_eq_right (differenceShortRoot_first_indices_ne hji'),
      ite_eq_right (differenceShortRoot_first_indices_ne hjl),
      ite_eq_right (finSumFinEquiv_inl_ne_inr _ _)]

private lemma clear_all_inl_castSucc {m : ℕ} (v : Fin ((m + 1) + (m + 1)) → ℤ)
    (h_inr : ∀ j : Fin (m + 1), v (inrIdx (m + 1) j) = 0) :
    ∃ h ∈ Subgroup.closure (elementaryTransvectionSet (m + 1)),
      (∀ i : Fin m, act h v (inlIdx (m + 1) i.castSucc) = 0) ∧
      (∀ j : Fin (m + 1), act h v (inrIdx (m + 1) j) = 0) := by
  suffices ∀ (s : Finset (Fin m)),
      ∃ h ∈ Subgroup.closure (elementaryTransvectionSet (m + 1)),
        (∀ i ∈ s, act h v (inlIdx (m + 1) i.castSucc) = 0) ∧
        (∀ j : Fin (m + 1), act h v (inrIdx (m + 1) j) = 0) from
    let ⟨h, hm, hs, hinr⟩ := this Finset.univ
    ⟨h, hm, fun i ↦ hs i (Finset.mem_univ i), hinr⟩
  intro s; classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun _ hi ↦ absurd hi (Finset.notMem_empty _),
      fun j ↦ by rw [act_one]; exact h_inr j⟩
  | insert a s has ih =>
    obtain ⟨h1, hh1_mem, hh1_s, hh1_inr⟩ := ih
    obtain ⟨h2, hh2_mem, hh2_a, hh2_inr, hh2_oth⟩ := clear_inl_pair a (act h1 v) hh1_inr
    refine ⟨h2 * h1, mul_mem hh2_mem hh1_mem, fun i hi ↦ ?_, fun j ↦ ?_⟩
    · rw [act_mul]
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hh2_a
      · rw [hh2_oth i (fun h ↦ has (h ▸ his))]; exact hh1_s i his
    · rw [act_mul]; exact hh2_inr j

private lemma eq_one_or_neg_one_of_act_single_eq {m : ℕ} (B : GLSymplecticFin m ℤ)
    (col row : Fin (m + m)) (d : ℤ)
    (hB : ∀ x, act B (Pi.single col 1) x = if x = row then d else 0) :
    d = 1 ∨ d = -1 := by
  rw [← Int.isUnit_iff]; apply isUnit_of_dvd_one
  have hcol := congrFun (show act B⁻¹ (act B (Pi.single col 1)) = Pi.single col 1 by
    rw [← act_mul, inv_mul_cancel, act_one]) col
  rw [Pi.single_eq_same] at hcol
  rw [← hcol, act, Matrix.mulVec, dotProduct]
  refine Finset.dvd_sum fun x _ ↦ ?_
  rw [hB x]
  by_cases hxr : x = row
  · subst hxr; rw [ite_eq_left rfl]; exact dvd_mul_left d _
  · rw [ite_eq_right hxr, mul_zero]; exact dvd_zero d

private lemma exists_mem_closure_act_e_last {m : ℕ} (A : GLSymplecticFin (m + 1) ℤ) :
    ∃ h₁ ∈ Subgroup.closure (elementaryTransvectionSet (m + 1)),
      act (h₁ * A) (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) =
        Pi.single (inlIdx (m + 1) (Fin.last m)) 1 := by
  obtain ⟨ha, hha_mem, hha_inr⟩ :=
    clear_all_inr (act A (Pi.single (inlIdx (m + 1) (Fin.last m)) 1))
  obtain ⟨hb, hhb_mem, hhb_inl, hhb_inr⟩ :=
    clear_all_inl_castSucc (act (ha * A) (Pi.single (inlIdx (m + 1) (Fin.last m)) 1))
      (fun j ↦ by rw [act_mul]; exact hha_inr j)
  let h0 := hb * ha
  have hh0_mem := mul_mem hhb_mem hha_mem
  set d := act (h0 * A) (Pi.single (inlIdx (m + 1) (Fin.last m)) 1)
    (inlIdx (m + 1) (Fin.last m))
  have hd_vec : ∀ x, act (h0 * A) (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) x =
      if x = inlIdx (m + 1) (Fin.last m) then d else 0 := fun x ↦ by
    obtain ⟨y | y, rfl⟩ := finSumFinEquiv.surjective x
    · induction y using Fin.lastCases with
      | last => rw [ite_eq_left rfl]
      | cast i =>
        rw [ite_eq_right (differenceShortRoot_first_indices_ne (Fin.castSucc_ne_last i))]
        simpa only [h0, mul_assoc, act_mul] using hhb_inl i
    · rw [ite_eq_right (finSumFinEquiv_inr_ne_inl y (Fin.last m))]
      simpa only [h0, mul_assoc, act_mul] using hhb_inr y
  have hvec_eq : act (h0 * A) (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) =
      d • Pi.single (inlIdx (m + 1) (Fin.last m)) 1 := by
    ext x; rw [hd_vec x, Pi.smul_apply, smul_eq_mul, single_eval]
  rcases eq_one_or_neg_one_of_act_single_eq (h0 * A) _ _ d hd_vec with hd1 | hdm1
  · exact ⟨h0, hh0_mem, by rw [hvec_eq, hd1, one_smul]⟩
  · let w := planeSwap (Fin.last m)
    refine ⟨w * w * h0,
      mul_mem (mul_mem (planeSwap_mem_closure (Fin.last m)) (planeSwap_mem_closure (Fin.last m)))
        hh0_mem, ?_⟩
    rw [mul_assoc, act_mul, hvec_eq, hdm1, neg_one_smul]
    change toMat (w * w) *ᵥ (-Pi.single (inlIdx (m + 1) (Fin.last m)) 1) = _
    rw [mulVec_neg, ← act, sq_planeSwap_act_single_inl, neg_neg]

private lemma inl_dotProduct_JFin_mulVec {m : ℕ} (i : Fin m) (w : Fin (m + m) → ℤ) :
    Pi.single (inlIdx m i) 1 ⬝ᵥ (JFin m ℤ *ᵥ w) = -w (inrIdx m i) := by
  rw [dotProduct_mulVec]
  have hrow : Pi.single (inlIdx m i) (1 : ℤ) ᵥ* JFin m ℤ = -Pi.single (inrIdx m i) 1 := by
    ext b; obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    rw [single_one_vecMul, row_apply, JFin_eq_submatrix m ℤ, submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Pi.neg_apply, Pi.single_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]; cases b <;> simp [J, Matrix.one_apply, eq_comm]
  rw [hrow, neg_dotProduct, single_dotProduct, one_mul]

private lemma mulVec_dotProduct_JFin_mulVec {m : ℕ} (B : GLSymplecticFin m ℤ)
    (u w : Fin (m + m) → ℤ) :
    act B u ⬝ᵥ (JFin m ℤ *ᵥ act B w) = u ⬝ᵥ (JFin m ℤ *ᵥ w) := by
  have hBJ : (toMat B)ᵀ * JFin m ℤ * toMat B = JFin m ℤ := GLSymplecticFin.mem_iff'.mp B.property
  calc (toMat B *ᵥ u) ⬝ᵥ (JFin m ℤ *ᵥ (toMat B *ᵥ w))
      = (toMat B *ᵥ u) ⬝ᵥ ((JFin m ℤ * toMat B) *ᵥ w) := by rw [mulVec_mulVec]
    _ = ((toMat B *ᵥ u) ᵥ* (JFin m ℤ * toMat B)) ⬝ᵥ w := dotProduct_mulVec _ _ _
    _ = ((u ᵥ* (toMat B)ᵀ) ᵥ* (JFin m ℤ * toMat B)) ⬝ᵥ w := by rw [vecMul_transpose]
    _ = (u ᵥ* ((toMat B)ᵀ * (JFin m ℤ * toMat B))) ⬝ᵥ w := by rw [vecMul_vecMul]
    _ = (u ᵥ* JFin m ℤ) ⬝ᵥ w := by rw [← Matrix.mul_assoc, hBJ]
    _ = u ⬝ᵥ (JFin m ℤ *ᵥ w) := (dotProduct_mulVec _ _ _).symm

private lemma clear_f_last_plane {m : ℕ} (i : Fin m) (w : Fin ((m + 1) + (m + 1)) → ℤ)
    (hw_last : w (inrIdx (m + 1) (Fin.last m)) = 1) :
    ∃ h ∈ Subgroup.closure (elementaryTransvectionSet (m + 1)),
      act h (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) =
        Pi.single (inlIdx (m + 1) (Fin.last m)) 1 ∧
      act h w (inlIdx (m + 1) i.castSucc) = 0 ∧
      act h w (inrIdx (m + 1) i.castSucc) = 0 ∧
      act h w (inrIdx (m + 1) (Fin.last m)) = 1 ∧
      (∀ j : Fin m, j ≠ i →
        act h w (inlIdx (m + 1) j.castSucc) = w (inlIdx (m + 1) j.castSucc) ∧
        act h w (inrIdx (m + 1) j.castSucc) = w (inrIdx (m + 1) j.castSucc)) := by
  have hil : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
  let a := w (inlIdx (m + 1) i.castSucc)
  let b := w (inrIdx (m + 1) i.castSucc)
  let g1 := differenceShortRootUnit hil.symm b
  let g2 := positiveSumShortRootUnit hil (-a)
  refine ⟨g2 * g1, mul_mem (posSumShort_mem_closure hil (-a)) (diffShort_mem_closure hil.symm b),
    ?_, ?_, ?_, ?_, ?_⟩
  · ext x; rw [act_mul]
    have hg1 : act g1 (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) =
        Pi.single (inlIdx (m + 1) (Fin.last m)) 1 := by
      ext y; rw [diffShort_act]
      by_cases hy1 : y = inlIdx (m + 1) (Fin.last m)
      · subst hy1
        rw [ite_eq_left rfl, Pi.single_eq_same,
          Pi.single_eq_of_ne (differenceShortRoot_first_indices_ne hil), mul_zero, add_zero]
      · rw [ite_eq_right hy1]
        by_cases hy2 : y = inrIdx (m + 1) i.castSucc
        · subst hy2
          rw [ite_eq_left rfl, Pi.single_eq_of_ne (finSumFinEquiv_inr_ne_inl _ _),
            Pi.single_eq_of_ne (finSumFinEquiv_inr_ne_inl _ _), mul_zero, sub_zero]
        · rw [ite_eq_right hy2]
    rw [hg1, posSumShort_act]
    by_cases hx1 : x = inlIdx (m + 1) i.castSucc
    · subst hx1
      rw [ite_eq_left rfl, Pi.single_eq_of_ne (differenceShortRoot_first_indices_ne hil),
        Pi.single_eq_of_ne (finSumFinEquiv_inr_ne_inl _ _), mul_zero, add_zero]
    · rw [ite_eq_right hx1]
      by_cases hx2 : x = inlIdx (m + 1) (Fin.last m)
      · subst hx2
        rw [ite_eq_left rfl, Pi.single_eq_same,
          Pi.single_eq_of_ne (finSumFinEquiv_inr_ne_inl _ _), mul_zero, add_zero]
      · rw [ite_eq_right hx2]
  · rw [act_mul, posSumShort_act, ite_eq_left rfl, diffShort_act,
      ite_eq_right (differenceShortRoot_first_indices_ne hil),
      ite_eq_right (finSumFinEquiv_inl_ne_inr i.castSucc i.castSucc), diffShort_act,
      ite_eq_right (finSumFinEquiv_inr_ne_inl (Fin.last m) (Fin.last m)),
      ite_eq_right (differenceShortRoot_second_indices_ne hil), hw_last]
    dsimp [a]; ring
  · rw [act_mul, posSumShort_act, ite_eq_right (finSumFinEquiv_inr_ne_inl i.castSucc i.castSucc),
      ite_eq_right (finSumFinEquiv_inr_ne_inl i.castSucc (Fin.last m)), diffShort_act,
      ite_eq_right (finSumFinEquiv_inr_ne_inl i.castSucc (Fin.last m)), ite_eq_left rfl, hw_last]
    dsimp [b]; ring
  · rw [act_mul, posSumShort_act, ite_eq_right (finSumFinEquiv_inr_ne_inl (Fin.last m) i.castSucc),
      ite_eq_right (finSumFinEquiv_inr_ne_inl (Fin.last m) (Fin.last m)), diffShort_act,
      ite_eq_right (finSumFinEquiv_inr_ne_inl (Fin.last m) (Fin.last m)),
      ite_eq_right (differenceShortRoot_second_indices_ne hil), hw_last]
  · intro j hji
    have hji' := (Fin.castSucc_injective m).ne hji
    have hjl := Fin.castSucc_ne_last j
    exact ⟨by
      rw [act_mul, posSumShort_act, ite_eq_right (differenceShortRoot_first_indices_ne hji'),
        ite_eq_right (differenceShortRoot_first_indices_ne hjl), diffShort_act,
        ite_eq_right (differenceShortRoot_first_indices_ne hjl),
        ite_eq_right (finSumFinEquiv_inl_ne_inr j.castSucc i.castSucc)],
      by
      rw [act_mul, posSumShort_act, ite_eq_right (finSumFinEquiv_inr_ne_inl j.castSucc i.castSucc),
        ite_eq_right (finSumFinEquiv_inr_ne_inl j.castSucc (Fin.last m)), diffShort_act,
        ite_eq_right (finSumFinEquiv_inr_ne_inl j.castSucc (Fin.last m)),
        ite_eq_right (differenceShortRoot_second_indices_ne (Ne.symm hji'))]⟩

private lemma clear_all_f_last_planes {m : ℕ} (w : Fin ((m + 1) + (m + 1)) → ℤ)
    (hw_last : w (inrIdx (m + 1) (Fin.last m)) = 1) :
    ∃ h ∈ Subgroup.closure (elementaryTransvectionSet (m + 1)),
      act h (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) =
        Pi.single (inlIdx (m + 1) (Fin.last m)) 1 ∧
      act h w (inrIdx (m + 1) (Fin.last m)) = 1 ∧
      ∀ i : Fin m,
        act h w (inlIdx (m + 1) i.castSucc) = 0 ∧ act h w (inrIdx (m + 1) i.castSucc) = 0 := by
  suffices ∀ (s : Finset (Fin m)),
      ∃ h ∈ Subgroup.closure (elementaryTransvectionSet (m + 1)),
        act h (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) =
          Pi.single (inlIdx (m + 1) (Fin.last m)) 1 ∧
        act h w (inrIdx (m + 1) (Fin.last m)) = 1 ∧
        ∀ i ∈ s,
          act h w (inlIdx (m + 1) i.castSucc) = 0 ∧ act h w (inrIdx (m + 1) i.castSucc) = 0 from
    let ⟨h, hm, he, hl, hs⟩ := this Finset.univ; ⟨h, hm, he, hl, fun i ↦ hs i (Finset.mem_univ i)⟩
  intro s; classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, act_one _, by rw [act_one]; exact hw_last,
      fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | insert a s has ih =>
    obtain ⟨h1, hh1_mem, hh1_e, hh1_l, hh1_s⟩ := ih
    obtain ⟨h2, hh2_mem, hh2_e, hh2_ai, hh2_ar, hh2_l, hh2_oth⟩ :=
      clear_f_last_plane a (act h1 w) hh1_l
    refine ⟨h2 * h1, mul_mem hh2_mem hh1_mem, by rw [act_mul, hh1_e, hh2_e],
      by rw [act_mul, hh2_l], fun i hi ↦ ?_⟩
    simp only [act_mul]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ⟨hh2_ai, hh2_ar⟩
    · obtain ⟨o1, o2⟩ := hh2_oth i (fun h ↦ has (h ▸ his))
      rw [o1, o2]; exact hh1_s i his

private lemma exists_mem_closure_act_both_last {m : ℕ} (B : GLSymplecticFin (m + 1) ℤ)
    (hBe : act B (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) =
      Pi.single (inlIdx (m + 1) (Fin.last m)) 1) :
    ∃ h₂ ∈ Subgroup.closure (elementaryTransvectionSet (m + 1)),
      act (h₂ * B) (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) =
        Pi.single (inlIdx (m + 1) (Fin.last m)) 1 ∧
      act (h₂ * B) (Pi.single (inrIdx (m + 1) (Fin.last m)) 1) =
        Pi.single (inrIdx (m + 1) (Fin.last m)) 1 := by
  have hBf_last : act B (Pi.single (inrIdx (m + 1) (Fin.last m)) 1)
      (inrIdx (m + 1) (Fin.last m)) = 1 := by
    have hsymp := mulVec_dotProduct_JFin_mulVec B
      (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) (Pi.single (inrIdx (m + 1) (Fin.last m)) 1)
    rw [hBe, inl_dotProduct_JFin_mulVec, inl_dotProduct_JFin_mulVec, Pi.single_eq_same] at hsymp
    linarith
  obtain ⟨h2', hh2'_mem, hh2'_e, hh2'_l, hh2'_planes⟩ :=
    clear_all_f_last_planes (act B (Pi.single (inrIdx (m + 1) (Fin.last m)) 1)) hBf_last
  let a_last := act (h2' * B) (Pi.single (inrIdx (m + 1) (Fin.last m)) 1)
    (inlIdx (m + 1) (Fin.last m))
  let g_top := positiveLongRootTransvectionUnit (Fin.last m) (-a_last)
  refine ⟨g_top * h2', mul_mem (posLong_mem_closure (Fin.last m) (-a_last)) hh2'_mem, ?_, ?_⟩
  · rw [mul_assoc, act_mul, act_mul, hBe, hh2'_e]; ext x; rw [posLong_act]
    by_cases hx : x = inlIdx (m + 1) (Fin.last m)
    · subst hx
      rw [ite_eq_left rfl, Pi.single_eq_same,
        Pi.single_eq_of_ne (finSumFinEquiv_inr_ne_inl _ _), mul_zero, add_zero]
    · rw [ite_eq_right hx]
  · ext x; rw [mul_assoc, act_mul, posLong_act]
    obtain ⟨y | y, rfl⟩ := finSumFinEquiv.surjective x
    · induction y using Fin.lastCases with
      | last =>
        rw [ite_eq_left rfl, Pi.single_eq_of_ne (finSumFinEquiv_inl_ne_inr _ _)]
        have hl : act (h2' * B) (Pi.single (inrIdx (m + 1) (Fin.last m)) 1)
            (inrIdx (m + 1) (Fin.last m)) = 1 := by rw [act_mul]; exact hh2'_l
        rw [hl]; dsimp [a_last]; ring
      | cast i =>
        rw [ite_eq_right (differenceShortRoot_first_indices_ne (Fin.castSucc_ne_last i)),
          Pi.single_eq_of_ne (finSumFinEquiv_inl_ne_inr _ _), act_mul, (hh2'_planes i).1]
    · rw [ite_eq_right (finSumFinEquiv_inr_ne_inl y (Fin.last m))]
      induction y using Fin.lastCases with
      | last => rw [Pi.single_eq_same, act_mul, hh2'_l]
      | cast i =>
        rw [Pi.single_eq_of_ne (differenceShortRoot_second_indices_ne
          (Fin.castSucc_ne_last i).symm), act_mul, (hh2'_planes i).2]

private def blockSuccFin (m : ℕ) : GLSymplecticFin m ℤ →* GLSymplecticFin (m + 1) ℤ :=
  ((mulEquivGLSymplectic (m + 1) ℤ).symm.toMonoidHom.comp
    (GLSymplectic.mulEquivSymplecticGroup (Fin (m + 1)) ℤ).symm.toMonoidHom).comp
    ((symplecticBlockSucc m ℤ).comp
      ((GLSymplectic.mulEquivSymplecticGroup (Fin m) ℤ).toMonoidHom.comp
        (mulEquivGLSymplectic m ℤ).toMonoidHom))

private lemma coe_blockSuccFin_submatrix {m : ℕ} (g : GLSymplecticFin m ℤ) :
    (toMat (blockSuccFin m g)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.sumBlockSucc ((toMat g).submatrix finSumFinEquiv finSumFinEquiv) := by
  ext a b
  simp only [toMat, blockSuccFin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    coe_mulEquivGLSymplectic_symm, GLSymplectic.coe_mulEquivSymplecticGroup_symm_apply,
    Equiv.reindexGL_symm, Equiv.coe_reindexGL, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply, GLSymplectic.coe_ofSymplecticGroup, coe_symplecticBlockSucc,
    GLSymplectic.coe_mulEquivSymplecticGroup, coe_mulEquivGLSymplectic]

private lemma eq_of_submatrix_finSumFinEquiv {n : ℕ} {g₁ g₂ : GLSymplecticFin n ℤ}
    (h : (toMat g₁).submatrix finSumFinEquiv finSumFinEquiv =
      (toMat g₂).submatrix finSumFinEquiv finSumFinEquiv) : g₁ = g₂ := by
  apply Subtype.ext; apply Units.ext
  have h' := congrArg (fun X ↦ X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) h
  simpa [toMat, Matrix.submatrix_submatrix] using h'

private lemma exists_blockSuccFin_eq_of_act_single {m : ℕ} (C : GLSymplecticFin (m + 1) ℤ)
    (hCe : act C (Pi.single (inlIdx (m + 1) (Fin.last m)) 1) =
      Pi.single (inlIdx (m + 1) (Fin.last m)) 1)
    (hCf : act C (Pi.single (inrIdx (m + 1) (Fin.last m)) 1) =
      Pi.single (inrIdx (m + 1) (Fin.last m)) 1) :
    ∃ C₀ : GLSymplecticFin m ℤ, blockSuccFin m C₀ = C := by
  let g : Matrix.symplecticGroup (Fin (m + 1)) ℤ :=
    GLSymplectic.mulEquivSymplecticGroup (Fin (m + 1)) ℤ (mulEquivGLSymplectic (m + 1) ℤ C)
  have hg_coe : (g : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ) =
      (toMat C).submatrix finSumFinEquiv finSumFinEquiv := by simp [g, toMat, Equiv.coe_reindexGL]
  have hsingle : ∀ z : Fin (m + 1) ⊕ Fin (m + 1),
      (Pi.single z (1 : ℤ)) = (Pi.single (finSumFinEquiv z) (1 : ℤ)) ∘ finSumFinEquiv :=
    fun z ↦ funext fun y ↦ by simp [Pi.single_apply, finSumFinEquiv.injective.eq_iff]
  have hcomp : ∀ u : Fin ((m + 1) + (m + 1)) → ℤ,
      (u ∘ finSumFinEquiv) ∘ finSumFinEquiv.symm = u := fun u ↦ funext fun x ↦ by simp
  have h1 : (g : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ) *ᵥ
      Pi.single (Sum.inl (Fin.last m)) 1 = Pi.single (Sum.inl (Fin.last m)) 1 := by
    rw [hg_coe, hsingle, Matrix.submatrix_mulVec_equiv, hcomp]
    exact congrArg (· ∘ finSumFinEquiv) hCe
  have h2 : (g : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ) *ᵥ
      Pi.single (Sum.inr (Fin.last m)) 1 = Pi.single (Sum.inr (Fin.last m)) 1 := by
    rw [hg_coe, hsingle, Matrix.submatrix_mulVec_equiv, hcomp]
    exact congrArg (· ∘ finSumFinEquiv) hCf
  obtain ⟨h₀, hh₀⟩ := (exists_symplecticBlockSucc_eq_iff_mulVec_single m ℤ g).mpr ⟨h1, h2⟩
  refine ⟨(mulEquivGLSymplectic m ℤ).symm
    ((GLSymplectic.mulEquivSymplecticGroup (Fin m) ℤ).symm h₀), ?_⟩
  simp [blockSuccFin, hh₀, g]

private lemma sumBlockSucc_one_add_single {m : ℕ} (i j : Fin m ⊕ Fin m) (c : ℤ) :
    Matrix.sumBlockSucc (1 + Matrix.single i j c) =
      1 + Matrix.single ((finSuccSumFinSuccEquiv m).symm (Sum.inl i))
        ((finSuccSumFinSuccEquiv m).symm (Sum.inl j)) c := by
  have he : ∀ X Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ,
      X.submatrix (finSuccSumFinSuccEquiv m).symm (finSuccSumFinSuccEquiv m).symm =
        Y.submatrix (finSuccSumFinSuccEquiv m).symm (finSuccSumFinSuccEquiv m).symm → X = Y := by
    intro X Y h
    have := congrArg (fun Z ↦ Z.submatrix (finSuccSumFinSuccEquiv m) (finSuccSumFinSuccEquiv m)) h
    simpa [Matrix.submatrix_submatrix] using this
  apply he; rw [Matrix.sumBlockSucc_submatrix_symm]
  ext (x | x) (y | y) <;>
    simp [Matrix.single_apply, Matrix.one_apply,
      (finSuccSumFinSuccEquiv m).symm.injective.eq_iff]

private lemma submatrix_one_add_single_finSumFinEquiv {m : ℕ} (i j : Fin m ⊕ Fin m) (c : ℤ) :
    ((1 : Matrix (Fin (m + m)) (Fin (m + m)) ℤ) +
        Matrix.single (finSumFinEquiv i) (finSumFinEquiv j) c).submatrix
      finSumFinEquiv finSumFinEquiv = 1 + Matrix.single i j c := by
  ext a b; simp [Matrix.one_apply, Matrix.single_apply, finSumFinEquiv.injective.eq_iff]

private lemma blockSuccFin_inl {m : ℕ} (i : Fin m) (c : ℤ) :
    blockSuccFin m (symplecticTransvection (Pi.single (inlIdx m i) 1) c) =
      symplecticTransvection (Pi.single (inlIdx (m + 1) i.castSucc) 1) c := by
  have h1 : symplecticTransvection (Pi.single (inlIdx m i) 1) c =
      positiveLongRootTransvectionUnit i (-c) := by
    rw [positiveLongRootTransvectionUnit_eq_symplecticTransvection, neg_neg]
  have h2 : symplecticTransvection (Pi.single (inlIdx (m + 1) i.castSucc) 1) c =
      positiveLongRootTransvectionUnit i.castSucc (-c) := by
    rw [positiveLongRootTransvectionUnit_eq_symplecticTransvection, neg_neg]
  rw [h1, h2]; apply eq_of_submatrix_finSumFinEquiv
  rw [coe_blockSuccFin_submatrix, toMat, toMat, coe_positiveLongRootTransvectionUnit,
    coe_positiveLongRootTransvectionUnit, coe_transvectionUnit_eq_one_add_single,
    coe_transvectionUnit_eq_one_add_single, submatrix_one_add_single_finSumFinEquiv,
    submatrix_one_add_single_finSumFinEquiv, sumBlockSucc_one_add_single]
  simp

private lemma blockSuccFin_inr {m : ℕ} (i : Fin m) (c : ℤ) :
    blockSuccFin m (symplecticTransvection (Pi.single (inrIdx m i) 1) c) =
      symplecticTransvection (Pi.single (inrIdx (m + 1) i.castSucc) 1) c := by
  rw [← negativeLongRootTransvectionUnit_eq_symplecticTransvection,
    ← negativeLongRootTransvectionUnit_eq_symplecticTransvection]
  apply eq_of_submatrix_finSumFinEquiv
  rw [coe_blockSuccFin_submatrix, toMat, toMat, coe_negativeLongRootTransvectionUnit,
    coe_negativeLongRootTransvectionUnit, coe_transvectionUnit_eq_one_add_single,
    coe_transvectionUnit_eq_one_add_single, submatrix_one_add_single_finSumFinEquiv,
    submatrix_one_add_single_finSumFinEquiv, sumBlockSucc_one_add_single]
  simp

private lemma blockSuccFin_diffShort {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) :
    blockSuccFin m (differenceShortRootUnit hij c) =
      differenceShortRootUnit ((Fin.castSucc_injective m).ne hij) c := by
  apply eq_of_submatrix_finSumFinEquiv
  rw [coe_blockSuccFin_submatrix, toMat, toMat, coe_differenceShortRootUnit,
    coe_differenceShortRootUnit, Units.val_mul, Units.val_mul,
    coe_transvectionUnit_eq_one_add_single, coe_transvectionUnit_eq_one_add_single,
    coe_transvectionUnit_eq_one_add_single, coe_transvectionUnit_eq_one_add_single]
  have hmul1 := (Matrix.submatrix_mul_equiv
    (1 + Matrix.single (inlIdx m i) (inlIdx m j) c)
    (1 + Matrix.single (inrIdx m j) (inrIdx m i) (-c))
    finSumFinEquiv finSumFinEquiv finSumFinEquiv).symm
  have hmul2 := (Matrix.submatrix_mul_equiv
    (1 + Matrix.single (inlIdx (m + 1) i.castSucc) (inlIdx (m + 1) j.castSucc) c)
    (1 + Matrix.single (inrIdx (m + 1) j.castSucc) (inrIdx (m + 1) i.castSucc) (-c))
    finSumFinEquiv finSumFinEquiv finSumFinEquiv).symm
  rw [hmul1, hmul2,
    submatrix_one_add_single_finSumFinEquiv, submatrix_one_add_single_finSumFinEquiv,
    submatrix_one_add_single_finSumFinEquiv, submatrix_one_add_single_finSumFinEquiv,
    Matrix.sumBlockSucc_mul, sumBlockSucc_one_add_single, sumBlockSucc_one_add_single]
  simp

private lemma blockSuccFin_add_inl_inr {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) :
    blockSuccFin m (symplecticTransvection
        (Pi.single (inlIdx m i) 1 + Pi.single (inrIdx m j) 1) c) =
      symplecticTransvection
        (Pi.single (inlIdx (m + 1) i.castSucc) 1 +
          Pi.single (inrIdx (m + 1) j.castSucc) 1) c := by
  have h1 : symplecticTransvection
      (Pi.single (inlIdx m i) 1 + Pi.single (inrIdx m j) 1) c =
      differenceShortRootUnit hij c *
        (symplecticTransvection (Pi.single (inrIdx m j) 1) (-c))⁻¹ *
        (symplecticTransvection (Pi.single (inlIdx m i) 1) (-c))⁻¹ := by
    rw [differenceShortRootUnit_eq_symplecticTransvection (R := ℤ) hij c]; group
  have h2 : symplecticTransvection
      (Pi.single (inlIdx (m + 1) i.castSucc) 1 +
        Pi.single (inrIdx (m + 1) j.castSucc) 1) c =
      differenceShortRootUnit ((Fin.castSucc_injective m).ne hij) c *
        (symplecticTransvection (Pi.single (inrIdx (m + 1) j.castSucc) 1) (-c))⁻¹ *
        (symplecticTransvection (Pi.single (inlIdx (m + 1) i.castSucc) 1) (-c))⁻¹ := by
    rw [differenceShortRootUnit_eq_symplecticTransvection (R := ℤ)
      ((Fin.castSucc_injective m).ne hij) c]; group
  rw [h1, h2, map_mul, map_mul, map_inv, map_inv, blockSuccFin_diffShort,
    blockSuccFin_inr, blockSuccFin_inl]

private lemma image_elementaryTransvectionSet_subset {m : ℕ} :
    blockSuccFin m '' elementaryTransvectionSet m ⊆ elementaryTransvectionSet (m + 1) := by
  rintro _ ⟨g, hg, rfl⟩
  rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩
  · exact Or.inl (Or.inl ⟨i.castSucc, (blockSuccFin_inl i 1).symm⟩)
  · exact Or.inl (Or.inr ⟨i.castSucc, (blockSuccFin_inr i 1).symm⟩)
  · exact Or.inr ⟨i.castSucc, j.castSucc, ⟨(Fin.castSucc_injective m).ne hij,
      blockSuccFin_add_inl_inr hij 1⟩⟩

/-- **Elementary transvection generation of $\mathrm{Sp}_{2m}(\mathbb{Z})$**: for every natural
number $m \ge 0$, the integral symplectic group $\mathrm{Sp}_{2m}(\mathbb{Z})$ is generated by the
finite set $\mathcal{S}_m$ of parameter-$1$ elementary symplectic transvections. -/
theorem closure_elementaryTransvectionSet_eq_top (m : ℕ) :
    Subgroup.closure (elementaryTransvectionSet m) = ⊤ := by
  induction m with
  | zero =>
    rw [eq_top_iff]; intro A _
    have hA1 : A = 1 := by apply Subtype.ext; apply Units.ext; ext i; exact Fin.elim0 i
    rw [hA1]; exact one_mem _
  | succ m ih =>
    rw [eq_top_iff]; intro A _
    obtain ⟨h₁, hh₁_mem, hh₁_e⟩ := exists_mem_closure_act_e_last A
    obtain ⟨h₂, hh₂_mem, hh₂_e, hh₂_f⟩ := exists_mem_closure_act_both_last (h₁ * A) hh₁_e
    obtain ⟨C₀, hC₀⟩ := exists_blockSuccFin_eq_of_act_single (h₂ * (h₁ * A)) hh₂_e hh₂_f
    have hC₀_mem : C₀ ∈ Subgroup.closure (elementaryTransvectionSet m) := by
      rw [ih]; exact Subgroup.mem_top C₀
    have hmap_mem : blockSuccFin m C₀ ∈ Subgroup.closure (elementaryTransvectionSet (m + 1)) := by
      have hle : (Subgroup.closure (elementaryTransvectionSet m)).map (blockSuccFin m) ≤
          Subgroup.closure (elementaryTransvectionSet (m + 1)) := by
        rw [MonoidHom.map_closure]
        exact Subgroup.closure_mono image_elementaryTransvectionSet_subset
      exact hle (Subgroup.mem_map_of_mem (blockSuccFin m) hC₀_mem)
    rw [hC₀] at hmap_mem
    have hA_eq : A = h₁⁻¹ * (h₂⁻¹ * (h₂ * (h₁ * A))) := by group
    rw [hA_eq]; exact mul_mem (inv_mem hh₁_mem) (mul_mem (inv_mem hh₂_mem) hmap_mem)

/-- Every integral symplectic matrix $A \in \mathrm{Sp}_{2m}(\mathbb{Z})$ lies in the subgroup
generated by all integral symplectic transvections $\tau_{v, c}$ ($v \in \mathbb{Z}^{2m}$,
$c \in \mathbb{Z}$). -/
theorem closure_symplecticTransvection_int_eq_top (m : ℕ) :
    Subgroup.closure
        {g : GLSymplecticFin m ℤ | ∃ (v : Fin (m + m) → ℤ) (c : ℤ),
          g = symplecticTransvection v c} = ⊤ := by
  rw [eq_top_iff, ← closure_elementaryTransvectionSet_eq_top m]
  refine Subgroup.closure_mono fun g hg ↦ ?_
  rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, ⟨_, rfl⟩⟩ <;> exact ⟨_, 1, rfl⟩

/-- A group homomorphism $\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$ is surjective if and only if
its image contains the finite elementary transvection set $\mathcal{S}_m$. -/
theorem surjective_iff_elementaryTransvectionSet_subset_range {G : Type*} [Group G] {m : ℕ}
    (ρ : G →* GLSymplecticFin m ℤ) :
    Function.Surjective ρ ↔ elementaryTransvectionSet m ⊆ Set.range ρ := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_elementaryTransvectionSet_eq_top m,
    Subgroup.closure_le, MonoidHom.coe_range]

/-- When $\mathcal{S}_m \subseteq \mathrm{im}(\rho)$, $\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$
induces a canonical isomorphism $G / \mathcal{I}(\rho) \simeq^* \mathrm{Sp}_{2m}(\mathbb{Z})$. -/
noncomputable def quotientTorelliMulEquivOfElementaryTransvectionSetSubsetRange
    {G : Type*} [Group G] {m : ℕ} {ρ : G →* GLSymplecticFin m ℤ}
    (hS : elementaryTransvectionSet m ⊆ Set.range ρ) :
    G ⧸ torelliSubgroup ρ ≃* GLSymplecticFin m ℤ :=
  quotientTorelliMulEquivOfSurjective
    ((surjective_iff_elementaryTransvectionSet_subset_range ρ).mpr hS)

/-- Evaluation of `quotientTorelliMulEquivOfElementaryTransvectionSetSubsetRange` on
`QuotientGroup.mk g`. -/
@[simp]
theorem quotientTorelliMulEquivOfElementaryTransvectionSetSubsetRange_mk
    {G : Type*} [Group G] {m : ℕ} {ρ : G →* GLSymplecticFin m ℤ}
    (hS : elementaryTransvectionSet m ⊆ Set.range ρ) (g : G) :
    quotientTorelliMulEquivOfElementaryTransvectionSetSubsetRange hS (QuotientGroup.mk g) = ρ g :=
  rfl

end IntegralGeneration

end TauCeti.GLSymplecticFin

end
