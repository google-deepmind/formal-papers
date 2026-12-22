module
public import PaperLib.Algebra.KoszulTateResolutions.DividedPowerDerivation
public import PaperLib.Algebra.Superalgebra.Exterior
public import PaperLib.Data.Finset.KoszulSign
public import PaperLib.RingTheory.DividedPowerAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Divided-Power Grassmann Superalgebras, Special Superderivations, and Witt Superalgebras

Divided-power Grassmann superalgebras $\Lambda_R(m, n) = \Gamma_R(R^m) \otimes_R \Lambda_R(R^n)$,
truncated graded subalgebras $\Lambda_R(m, n; \underline{t})$, special superderivations $D_y$, and
generalized/truncated Witt Lie superalgebras $W_R(m, n)$ and $W_R(m, n; \underline{t})$.

## Main declarations
- `DividedPowerGrassmann`, `dpGrassmannBasis`, `dpGrassmannMonomial`, `varParity`, `genVar`,
  `dpMonomial_mul_dpMonomial`, `dpGrassmannMonomial_mul_dpGrassmannMonomial`,
  `genVar_inl_mul_dpGrassmannMonomial`, `genVar_inr_mul_dpGrassmannMonomial`, `dpGrassmannGrading`,
  `instGradedAlgebraDPGrassmannGrading`, `instIsSuperCommutativeDPGrassmannGrading`.
- `truncBound`, `IsTruncMultiIndex`, `truncDPGrassmannSubmodule`,
  `mul_mem_truncDPGrassmannSubmodule`, `proj_mem_truncDPGrassmannSubmodule`.
- `dpCoordDeriv`, `specialDeriv`, `specialDeriv_inl_monomial`, `specialDeriv_inr_monomial`,
  `specialDeriv_genVar`, `isSuperderivation_specialDeriv`, `specialDeriv_comp_comm`,
  `specialDeriv_mem_truncDPGrassmannSubmodule`, `eq_algebraMap_of_forall_specialDeriv_eq_zero`.
- `WittSuperalgebra`, `wittGrading`, `wittAction`, `wittAction_injective`,
  `isSuperderivation_wittAction`, `wittBracket`, `wittAction_wittBracket_of_mem`,
  `wittBracket_mem_grading`, `wittBracket_skew`, `wittBracket_jacobi`, `truncWittSubmodule`,
  `wittBracket_mem_truncWittSubmodule`, `truncWittGradedPart`, `truncWittGradedPart_neg_one_iff`.
-/

open scoped TensorProduct
namespace LieSuperalgebra
@[expose] public section

private lemma units_smul_mul {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) ∧ a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_comm_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u : ℤˣ) (c : R) (x : M) : u • (c • x) = c • (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Build a `ZMod 2` direct-sum decomposition from explicit homogeneous projections. -/
@[instance_reducible]
def zmod2DecompOfProj {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) (p : ∀ d, M →ₗ[R] ↥(ℳ d))
    (hsum : ∀ x, (p 0 x : M) + (p 1 x : M) = x)
    (hpart : ∀ (d k : ZMod 2) (y : ↥(ℳ d)), (p k y.val : M) = if k = d then y.val else 0) :
    DirectSum.Decomposition ℳ :=
  DirectSum.Decomposition.ofLinearMap ℳ
    ((DirectSum.lof R (ZMod 2) (fun d ↦ ↥(ℳ d)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun d ↦ ↥(ℳ d)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by simp [hsum])
    (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
      · rw [show p 0 y.val = y from Subtype.ext (by simpa using hpart 0 0 y),
          show p 1 y.val = 0 from Subtype.ext (by simpa using hpart 0 1 y), map_zero, add_zero]
      · rw [show p 0 y.val = 0 from Subtype.ext (by simpa using hpart 1 0 y),
          show p 1 y.val = y from Subtype.ext (by simpa using hpart 1 1 y), map_zero, zero_add])

/-! ### Part 1: Divided-Power Grassmann Superalgebra `Λ_R(m, n)` -/
/-- The divided-power Grassmann superalgebra `Λ_R(m, n) = Γ_R(R^m) ⊗_R Λ_R(R^n)`. -/
abbrev DividedPowerGrassmann (R : Type*) [CommRing R] (m n : ℕ) :=
  DividedPowerAlgebra R (Fin m → R) ⊗[R] ExteriorAlgebra R (Fin n → R)

/-- Canonical `R`-basis of `Λ_R(m, n)` indexed by `(Fin m → ℕ) × Finset (Fin n)`. -/
noncomputable def dpGrassmannBasis (R : Type*) [CommRing R] (m n : ℕ) :
    Module.Basis ((Fin m → ℕ) × Finset (Fin n)) R (DividedPowerGrassmann R m n) :=
  ((DividedPowerAlgebra.basis (Pi.basisFun R (Fin m))).tensorProduct
    (Pi.basisFun R (Fin n)).ExteriorAlgebra).reindex
      (Finsupp.equivFunOnFinite.prodCongr (Equiv.refl _))

/-- The basis monomial `x^(α) ⊗ θ_u` in `DividedPowerGrassmann R m n`. -/
noncomputable def dpGrassmannMonomial (R : Type*) [CommRing R] {m n : ℕ}
    (α : Fin m → ℕ) (u : Finset (Fin n)) : DividedPowerGrassmann R m n :=
  dpGrassmannBasis R m n (α, u)

/-- Parity of a coordinate index in `Fin m ⊕ Fin n`: `0` on `Fin m`, `1` on `Fin n`. -/
def varParity {m n : ℕ} : (Fin m ⊕ Fin n) → ZMod 2
  | Sum.inl _ => 0 | Sum.inr _ => 1

/-- Coordinate generators `x_i` (`Sum.inl i`) and `θ_j` (`Sum.inr j`) of `Λ_R(m, n)`. -/
noncomputable def genVar (R : Type*) [CommRing R] {m n : ℕ} :
    (Fin m ⊕ Fin n) → DividedPowerGrassmann R m n
  | Sum.inl i => dpGrassmannMonomial R (Pi.single i 1) ∅
  | Sum.inr j => dpGrassmannMonomial R 0 {j}

section BasicAPI
variable (R : Type*) [CommRing R] {m n : ℕ}
theorem dpGrassmannMonomial_def (α : Fin m → ℕ) (u : Finset (Fin n)) :
    dpGrassmannMonomial R α u = dpGrassmannBasis R m n (α, u) := rfl

@[simp, grind =] theorem dpGrassmannBasis_apply (p : (Fin m → ℕ) × Finset (Fin n)) :
    dpGrassmannBasis R m n p = dpGrassmannMonomial R p.1 p.2 := rfl

theorem dpGrassmannMonomial_eq_tmul (α : Fin m → ℕ) (u : Finset (Fin n)) :
    dpGrassmannMonomial R α u =
      DividedPowerAlgebra.dpMonomial (R := R) (Pi.basisFun R (Fin m))
        (Finsupp.equivFunOnFinite.symm α) ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra u := by
  simp [dpGrassmannMonomial, dpGrassmannBasis]

@[simp, grind =] theorem dpGrassmannBasis_repr_monomial (α : Fin m → ℕ) (u : Finset (Fin n)) :
    (dpGrassmannBasis R m n).repr (dpGrassmannMonomial R α u) = Finsupp.single (α, u) 1 := by
  rw [dpGrassmannMonomial_def, Module.Basis.repr_self]

@[simp, grind =] theorem dpGrassmannMonomial_zero_empty :
    dpGrassmannMonomial R (0 : Fin m → ℕ) (∅ : Finset (Fin n)) = 1 := by
  rw [dpGrassmannMonomial_eq_tmul, show Finsupp.equivFunOnFinite.symm (0 : Fin m → ℕ) = 0 from
      Finsupp.ext fun _ ↦ rfl, DividedPowerAlgebra.dpMonomial_zero,
    Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp; rfl

@[simp, grind =] theorem varParity_inl (i : Fin m) : varParity (n := n) (Sum.inl i) = 0 := rfl

@[simp, grind =] theorem varParity_inr (j : Fin n) : varParity (m := m) (Sum.inr j) = 1 := rfl

@[simp, grind =] theorem genVar_inl (i : Fin m) :
    genVar R (n := n) (Sum.inl i) = dpGrassmannMonomial R (Pi.single i 1) ∅ := rfl

@[simp, grind =] theorem genVar_inr (j : Fin n) :
    genVar R (m := m) (Sum.inr j) = dpGrassmannMonomial R 0 {j} := rfl

private lemma dpMonomial_eq_univ_prod (α : Fin m → ℕ) :
    DividedPowerAlgebra.dpMonomial (R := R) (Pi.basisFun R (Fin m))
        (Finsupp.equivFunOnFinite.symm α) =
      ∏ i : Fin m, DividedPowerAlgebra.dp R (α i) (Pi.basisFun R (Fin m) i) :=
  (DividedPowerAlgebra.dpMonomial_def _ _).trans <| Finset.prod_subset (Finset.subset_univ _)
    fun _ _ hi ↦ by dsimp only; rw [Finsupp.notMem_support_iff.mp hi, DividedPowerAlgebra.dp_zero]

private lemma basisEraseSign_smul {M : Type*} [AddCommGroup M] (j : Fin n) (u : Finset (Fin n))
    (x : M) :
    TauCeti.ExteriorAlgebra.basisEraseSign j u • x = Finset.koszulSign (R := ℤ) u j • x := by
  rw [Units.smul_def, TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
    Finset.koszulSign_apply]
  rcases Nat.even_or_odd (u.filter fun k ↦ k < j).card with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
    simp [hr, ← two_mul, pow_succ, pow_mul]

private lemma repr_map_eq_of_unique
    (L : DividedPowerGrassmann R m n →ₗ[R] DividedPowerGrassmann R m n)
    (f : DividedPowerGrassmann R m n) (q p₀ : (Fin m → ℕ) × Finset (Fin n)) (c : R)
    (hL : ∀ p, (dpGrassmannBasis R m n).repr (L (dpGrassmannMonomial R p.1 p.2)) q =
      if p = p₀ then c else 0) :
    (dpGrassmannBasis R m n).repr (L f) q = (dpGrassmannBasis R m n).repr f p₀ * c := by
  conv_lhs =>
    rw [← (dpGrassmannBasis R m n).linearCombination_repr f, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_sum, sum_apply]
  simp only [map_smul, smul_apply, smul_eq_mul, dpGrassmannBasis_apply, hL, mul_ite,
    mul_zero, Finset.sum_ite_eq']
  split_ifs with hmem; · rfl
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]

private lemma eq_algebraMap_of_repr_eq_zero {f : DividedPowerGrassmann R m n}
    (hf : ∀ α u, (0, (∅ : Finset (Fin n))) ≠ (α, u) → (dpGrassmannBasis R m n).repr f (α, u) = 0) :
    f = algebraMap R (DividedPowerGrassmann R m n) ((dpGrassmannBasis R m n).repr f (0, ∅)) := by
  apply (dpGrassmannBasis R m n).repr.injective; ext ⟨α, u⟩
  rw [Algebra.algebraMap_eq_smul_one, ← dpGrassmannMonomial_zero_empty R (m := m) (n := n),
    map_smul, dpGrassmannBasis_repr_monomial, smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h0 : (0, (∅ : Finset (Fin n))) = (α, u)
  · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right (Ne.symm h0), mul_zero, hf α u h0]

/-- Product law for divided-power monomials in `DividedPowerAlgebra R (Fin m → R)`. -/
theorem dpMonomial_mul_dpMonomial (α β : Fin m → ℕ) :
    DividedPowerAlgebra.dpMonomial (R := R) (Pi.basisFun R (Fin m))
          (Finsupp.equivFunOnFinite.symm α) *
        DividedPowerAlgebra.dpMonomial (R := R) (Pi.basisFun R (Fin m))
          (Finsupp.equivFunOnFinite.symm β) =
      (∏ i : Fin m, (α i + β i).choose (α i)) •
        DividedPowerAlgebra.dpMonomial (R := R) (Pi.basisFun R (Fin m))
          (Finsupp.equivFunOnFinite.symm (α + β)) := by
  simp_rw [dpMonomial_eq_univ_prod, ← Finset.prod_mul_distrib, DividedPowerAlgebra.dp_mul,
    nsmul_eq_mul, Finset.prod_mul_distrib, ← Nat.cast_prod, Pi.add_apply]

/-- Product of two monomials whose exterior index sets overlap vanishes. -/
theorem dpGrassmannMonomial_mul_of_not_disjoint (α β : Fin m → ℕ)
    {u v : Finset (Fin n)} (h : ¬ Disjoint u v) :
    dpGrassmannMonomial R α u * dpGrassmannMonomial R β v = 0 := by
  rw [dpGrassmannMonomial_eq_tmul, dpGrassmannMonomial_eq_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun R (Fin n))
      (⟨u, rfl⟩ : Set.powersetCard (Fin n) u.card) (⟨v, rfl⟩ : Set.powersetCard (Fin n) v.card) h,
    TensorProduct.tmul_zero]

/-- Product of two monomials with disjoint exterior index sets. -/
theorem dpGrassmannMonomial_mul_dpGrassmannMonomial (α β : Fin m → ℕ)
    {u v : Finset (Fin n)} (h : Disjoint u v) :
    dpGrassmannMonomial R α u * dpGrassmannMonomial R β v =
      (∏ i : Fin m, (α i + β i).choose (α i)) •
        (Set.powersetCard.permOfDisjoint (s := Set.powersetCard.ofCard (s := u) rfl)
          (t := Set.powersetCard.ofCard (s := v) rfl) h).sign •
        dpGrassmannMonomial R (α + β) (u ∪ v) := by
  let u' : Set.powersetCard (Fin n) u.card := Set.powersetCard.ofCard (s := u) rfl
  let v' : Set.powersetCard (Fin n) v.card := Set.powersetCard.ofCard (s := v) rfl
  have hex : (Pi.basisFun R (Fin n)).ExteriorAlgebra u * (Pi.basisFun R (Fin n)).ExteriorAlgebra v =
      (Set.powersetCard.permOfDisjoint (s := u') (t := v') h).sign •
        (Pi.basisFun R (Fin n)).ExteriorAlgebra (u ∪ v) := by
    simpa [u', v', Set.powersetCard.ofCard, Finset.disjUnion_eq_union] using
      ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun R (Fin n)) u' v' h
  rw [dpGrassmannMonomial_eq_tmul, dpGrassmannMonomial_eq_tmul, dpGrassmannMonomial_eq_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, dpMonomial_mul_dpMonomial, hex]
  rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (s := u') (t := v') h).sign with
    hs | hs <;>
    simp [hs, ← Nat.cast_smul_eq_nsmul R, TensorProduct.smul_tmul', TensorProduct.tmul_neg]

/-- Left multiplication of a monomial by an even generator `genVar R (Sum.inl i)`. -/
theorem genVar_inl_mul_dpGrassmannMonomial (i : Fin m) (α : Fin m → ℕ) (u : Finset (Fin n)) :
    genVar R (Sum.inl i) * dpGrassmannMonomial R α u =
      (α i + 1) • dpGrassmannMonomial R (α + Pi.single i 1) u := by
  rw [genVar_inl, dpGrassmannMonomial_eq_tmul, dpGrassmannMonomial_eq_tmul,
    dpGrassmannMonomial_eq_tmul, Algebra.TensorProduct.tmul_mul_tmul, dpMonomial_mul_dpMonomial,
    show (Pi.basisFun R (Fin n)).ExteriorAlgebra ∅ = 1 by
      rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp,
    one_mul, add_comm (Pi.single i 1) α, ← Nat.cast_smul_eq_nsmul R, TensorProduct.smul_tmul',
    Nat.cast_smul_eq_nsmul]
  congr 1; rw [Finset.prod_eq_single i (fun _ _ hki ↦ by simp [Pi.single_eq_of_ne hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [Nat.choose_one_right, add_comm]

/-- Left multiplication of a monomial by an odd generator `genVar R (Sum.inr j)`. -/
theorem genVar_inr_mul_dpGrassmannMonomial (j : Fin n) (α : Fin m → ℕ) (u : Finset (Fin n)) :
    genVar R (Sum.inr j) * dpGrassmannMonomial R α u =
      if j ∈ u then 0 else
        Finset.koszulSign (R := ℤ) u j • dpGrassmannMonomial R α (insert j u) := by
  rw [genVar_inr, dpGrassmannMonomial_eq_tmul, dpGrassmannMonomial_eq_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,
    show Finsupp.equivFunOnFinite.symm (0 : Fin m → ℕ) = 0 from Finsupp.ext fun _ ↦ rfl,
    DividedPowerAlgebra.dpMonomial_zero, one_mul, TauCeti.ExteriorAlgebra.basis_singleton,
    TauCeti.ExteriorAlgebra.ι_mul_basis]
  split_ifs; · exact TensorProduct.tmul_zero _ _
  · rw [basisEraseSign_smul, TensorProduct.tmul_smul, Finset.koszulSign_insert_self,
      dpGrassmannMonomial_eq_tmul]

/-- Every odd coordinate generator `genVar R (Sum.inr j)` squares to `0`. -/
@[grind =] theorem genVar_inr_mul_self (j : Fin n) :
    genVar R (m := m) (Sum.inr j) * genVar R (Sum.inr j) = 0 := by
  nth_rw 2 [genVar_inr]; rw [genVar_inr_mul_dpGrassmannMonomial]; simp
end BasicAPI

/-! ### `ZMod 2`-grading and supercommutativity of `Λ_R(m, n)` -/
/-- Canonical `ZMod 2`-grading on `Λ_R(m, n)`, induced by `CliffordAlgebra.evenOdd 0`. -/
noncomputable def dpGrassmannGrading (R : Type*) [CommRing R] (m n : ℕ) (d : ZMod 2) :
    Submodule R (DividedPowerGrassmann R m n) :=
  LinearMap.range (LinearMap.lTensor (DividedPowerAlgebra R (Fin m → R))
    (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin n → R)) d).subtype)

theorem dpGrassmannGrading_def (R : Type*) [CommRing R] (m n : ℕ) (d : ZMod 2) :
    dpGrassmannGrading R m n d =
      LinearMap.range (LinearMap.lTensor (DividedPowerAlgebra R (Fin m → R))
        (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin n → R)) d).subtype) := rfl

theorem tmul_mem_dpGrassmannGrading {R : Type*} [CommRing R] {m n : ℕ} {d : ZMod 2}
    (a : DividedPowerAlgebra R (Fin m → R)) {x : ExteriorAlgebra R (Fin n → R)}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin n → R)) d) :
    a ⊗ₜ[R] x ∈ dpGrassmannGrading R m n d := ⟨a ⊗ₜ[R] ⟨x, hx⟩, rfl⟩

theorem lTensor_proj_mem_dpGrassmannGrading {R : Type*} [CommRing R] {m n : ℕ} (d : ZMod 2)
    (f : DividedPowerGrassmann R m n) :
    LinearMap.lTensor (DividedPowerAlgebra R (Fin m → R))
        (Superalgebra.proj (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin n → R))) d) f ∈
      dpGrassmannGrading R m n d := by
  induction f using TensorProduct.inductionOn with
  | tmul a x => exact tmul_mem_dpGrassmannGrading a (Superalgebra.proj_mem _ d x)
  | add _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂

/-- Induction principle for homogeneous elements of `dpGrassmannGrading R m n d`. -/
theorem dpGrassmannGrading_induction {R : Type*} [CommRing R] {m n : ℕ}
    {P : ZMod 2 → DividedPowerGrassmann R m n → Prop}
    (htmul : ∀ {d} (a : DividedPowerAlgebra R (Fin m → R))
        (x : ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin n → R)) d)), P d (a ⊗ₜ[R] x.val))
    (hadd : ∀ {d} {f g : DividedPowerGrassmann R m n}, P d f → P d g → P d (f + g)) {d : ZMod 2}
    {f : DividedPowerGrassmann R m n} (hf : f ∈ dpGrassmannGrading R m n d) : P d f := by
  rcases hf with ⟨u, rfl⟩
  induction u using TensorProduct.inductionOn with
  | tmul a x => simpa only [LinearMap.lTensor_tmul, Submodule.coe_subtype] using htmul a x
  | add _ _ ih₁ ih₂ => rw [map_add]; exact hadd ih₁ ih₂

section Grading
variable (R : Type*) [CommRing R] (m n : ℕ)
/-- Internal `ZMod 2` direct-sum decomposition of `DividedPowerGrassmann R m n`. -/
noncomputable instance instDecompositionDPGrassmannGrading :
    DirectSum.Decomposition (dpGrassmannGrading R m n) :=
  zmod2DecompOfProj (dpGrassmannGrading R m n)
    (fun d ↦ (LinearMap.lTensor (DividedPowerAlgebra R (Fin m → R))
      (Superalgebra.proj (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin n → R))) d)).codRestrict
        (dpGrassmannGrading R m n d) (lTensor_proj_mem_dpGrassmannGrading d))
    (fun f ↦ by
      induction f using TensorProduct.inductionOn with
      | tmul _ _ => simp [← TensorProduct.tmul_add, Superalgebra.proj_zero_add_proj_one]
      | add _ _ ih₁ ih₂ =>
        simp only [map_add, Submodule.coe_add] at *; rw [add_add_add_comm, ih₁, ih₂])
    (fun _ k ⟨_, z, rfl⟩ ↦ by
      simp only [LinearMap.codRestrict_apply]
      induction z using TensorProduct.inductionOn with
      | tmul _ x =>
        simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype]; split_ifs with hkd
        · subst hkd; rw [Superalgebra.proj_of_mem_same _ x.property]
        · rw [Superalgebra.proj_of_mem_ne _ x.property (Ne.symm hkd), TensorProduct.tmul_zero]
      | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]; split_ifs <;> simp)

/-- `ZMod 2`-graded `R`-algebra structure on `DividedPowerGrassmann R m n`. -/
noncomputable instance instGradedAlgebraDPGrassmannGrading :
    GradedAlgebra (dpGrassmannGrading R m n) :=
  { instDecompositionDPGrassmannGrading R m n with
    one_mem := tmul_mem_dpGrassmannGrading 1 SetLike.GradedOne.one_mem
    mul_mem := fun {_ j _ g} hf hg ↦
      dpGrassmannGrading_induction (P := fun d a ↦ a * g ∈ dpGrassmannGrading R m n (d + j))
        (fun a x ↦ dpGrassmannGrading_induction
          (P := fun e b ↦ (a ⊗ₜ[R] x.val) * b ∈ dpGrassmannGrading R m n (_ + e))
          (fun b y ↦ by
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            exact tmul_mem_dpGrassmannGrading (a * b)
                (SetLike.GradedMul.mul_mem x.property y.property))
          (fun h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂) hg)
        (fun h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂) hf }

/-- `DividedPowerGrassmann R m n` equipped with `dpGrassmannGrading R m n` is supercommutative. -/
instance instIsSuperCommutativeDPGrassmannGrading :
    Superalgebra.IsSuperCommutative (dpGrassmannGrading R m n) where
  mul_comm_koszul _ j _ g hf hg :=
    dpGrassmannGrading_induction (P := fun d a ↦ a * g = Superalgebra.koszulSign d j • (g * a))
      (fun a x ↦ dpGrassmannGrading_induction
        (P := fun e b ↦ (a ⊗ₜ[R] x.val) * b = Superalgebra.koszulSign _ e • (b * (a ⊗ₜ[R] x.val)))
        (fun b y ↦ by
          simp only [Algebra.TensorProduct.tmul_mul_tmul]
          rw [mul_comm a b, Superalgebra.IsSuperCommutative.mul_comm_koszul x.property y.property,
            TensorProduct.tmul_smul]; rfl)
        (fun h₁ h₂ ↦ by rw [mul_add, add_mul, smul_add, h₁, h₂]) hg)
      (fun h₁ h₂ ↦ by rw [add_mul, mul_add, smul_add, h₁, h₂]) hf

variable {R m n}
theorem dpGrassmannMonomial_mem_grading (α : Fin m → ℕ) (u : Finset (Fin n)) :
    dpGrassmannMonomial R α u ∈ dpGrassmannGrading R m n (u.card : ZMod 2) :=
  dpGrassmannMonomial_eq_tmul R α u ▸
    tmul_mem_dpGrassmannGrading _ ((Pi.basisFun R (Fin n)).exteriorAlgebra_mem_evenOdd_card u)

theorem genVar_mem_grading (y : Fin m ⊕ Fin n) :
    genVar R y ∈ dpGrassmannGrading R m n (varParity y) := by
  cases y with
  | inl i => simpa using dpGrassmannMonomial_mem_grading (R := R) (n := n) (Pi.single i 1) ∅
  | inr j => simpa using dpGrassmannMonomial_mem_grading (R := R) (m := m) 0 {j}

@[simp, grind =] theorem repr_proj_dpGrassmannGrading (d : ZMod 2) (f : DividedPowerGrassmann R m n)
    (α : Fin m → ℕ) (u : Finset (Fin n)) :
    (dpGrassmannBasis R m n).repr (Superalgebra.proj (dpGrassmannGrading R m n) d f) (α, u) =
      if (u.card : ZMod 2) = d then (dpGrassmannBasis R m n).repr f (α, u) else 0 := by
  rw [repr_map_eq_of_unique R (Superalgebra.proj (dpGrassmannGrading R m n) d) f (α, u) (α, u)
      (if (u.card : ZMod 2) = d then 1 else 0)]
  · split_ifs <;> simp
  · intro ⟨β, v⟩; by_cases hv : (v.card : ZMod 2) = d
    · rw [Superalgebra.proj_of_mem_same _ (hv ▸ dpGrassmannMonomial_mem_grading β v),
        dpGrassmannBasis_repr_monomial, Finsupp.single_apply]
      by_cases hp : (β, v) = (α, u)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; simp [hv]
      · simp [hp, Ne.symm hp]
    · rw [Superalgebra.proj_of_mem_ne _ (dpGrassmannMonomial_mem_grading β v) hv]
      by_cases hp : (β, v) = (α, u)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; simp [hv]
      · simp [hp]

/-- Characterization of `dpGrassmannGrading R m n d` by basis-coefficient support. -/
theorem mem_dpGrassmannGrading_iff_repr {d : ZMod 2} {f : DividedPowerGrassmann R m n} :
    f ∈ dpGrassmannGrading R m n d ↔
      ∀ α u, (dpGrassmannBasis R m n).repr f (α, u) ≠ 0 → (u.card : ZMod 2) = d := by
  refine ⟨fun hf α u hne ↦ ?_, fun h ↦ ?_⟩
  · have hproj := congrArg (fun g ↦ (dpGrassmannBasis R m n).repr g (α, u))
      (Superalgebra.proj_of_mem_same (dpGrassmannGrading R m n) hf)
    rw [repr_proj_dpGrassmannGrading] at hproj
    by_contra hne_d; rw [ite_eq_right hne_d] at hproj; exact hne hproj.symm
  · rw [← (dpGrassmannBasis R m n).linearCombination_repr f, Finsupp.linearCombination_apply,
      Finsupp.sum]
    exact Submodule.sum_mem _ fun ⟨α, u⟩ hp ↦ Submodule.smul_mem _ _ <|
      (h α u (Finsupp.mem_support_iff.mp hp)) ▸ dpGrassmannMonomial_mem_grading α u
end Grading

/-! ### Part 2: Truncated Subalgebra `Λ_R(m, n; t)` -/
section Truncated
/-- Upper bound `p ^ t_vec i - 1` on the `i`-th divided-power exponent in `Λ_R(m, n; t)`. -/
def truncBound (p : ℕ) {m : ℕ} (t_vec : Fin m → ℕ) (i : Fin m) : ℕ := p ^ t_vec i - 1

theorem truncBound_def (p : ℕ) {m : ℕ} (t_vec : Fin m → ℕ) (i : Fin m) :
    truncBound p t_vec i = p ^ t_vec i - 1 := rfl

/-- Predicate asserting that `α i ≤ p ^ t_vec i - 1` for every `i : Fin m`. -/
def IsTruncMultiIndex (p : ℕ) {m : ℕ} (t_vec : Fin m → ℕ) (α : Fin m → ℕ) : Prop :=
  ∀ i, α i ≤ truncBound p t_vec i

theorem isTruncMultiIndex_def (p : ℕ) {m : ℕ} (t_vec : Fin m → ℕ) (α : Fin m → ℕ) :
    IsTruncMultiIndex p t_vec α = ∀ i, α i ≤ truncBound p t_vec i := rfl

@[simp, grind =] theorem isTruncMultiIndex_iff {p m : ℕ} {t_vec α : Fin m → ℕ} :
    IsTruncMultiIndex p t_vec α ↔ ∀ i, α i ≤ truncBound p t_vec i := Iff.rfl

theorem isTruncMultiIndex_zero (p : ℕ) {m : ℕ} (t_vec : Fin m → ℕ) :
    IsTruncMultiIndex p t_vec 0 := fun _ ↦ Nat.zero_le _

theorem isTruncMultiIndex_single {p m : ℕ} {t_vec : Fin m → ℕ}
    (hp : 1 < p) (ht : ∀ i, 0 < t_vec i) (i : Fin m) :
    IsTruncMultiIndex p t_vec (Pi.single i 1) := fun k ↦ by
  by_cases hk : k = i
  · subst hk; rw [Pi.single_eq_same, truncBound_def]
    have hpow := Nat.pow_le_pow_right (n := p) (by omega) (ht k); rw [pow_one] at hpow; omega
  · rw [Pi.single_eq_of_ne hk]; exact Nat.zero_le _

/-- The truncated `R`-submodule `Λ_R(m, n; t) ⊆ DividedPowerGrassmann R m n`. -/
noncomputable def truncDPGrassmannSubmodule (R : Type*) [CommRing R] {m : ℕ} (n p : ℕ)
    (t_vec : Fin m → ℕ) : Submodule R (DividedPowerGrassmann R m n) where
  carrier := {f | ∀ α u, (dpGrassmannBasis R m n).repr f (α, u) ≠ 0 → IsTruncMultiIndex p t_vec α}
  zero_mem' _ _ h := absurd (by simp) h
  add_mem' {f g} hf hg α u h := by
    rw [map_add, add_apply] at h
    by_cases h1 : (dpGrassmannBasis R m n).repr f (α, u) = 0
    · exact hg α u (by rwa [h1, zero_add] at h)
    · exact hf α u h1
  smul_mem' _ _ hf α u h := by
    rw [map_smul, smul_apply, smul_eq_mul] at h; exact hf α u (right_ne_zero_of_mul h)

variable {R : Type*} [CommRing R] {m n p : ℕ} {t_vec : Fin m → ℕ}
@[simp, grind =] theorem mem_truncDPGrassmannSubmodule_iff {f : DividedPowerGrassmann R m n} :
    f ∈ truncDPGrassmannSubmodule R n p t_vec ↔
      ∀ α u, (dpGrassmannBasis R m n).repr f (α, u) ≠ 0 → IsTruncMultiIndex p t_vec α := Iff.rfl

theorem dpGrassmannMonomial_mem_truncDPGrassmannSubmodule {α : Fin m → ℕ}
    (hα : IsTruncMultiIndex p t_vec α) (u : Finset (Fin n)) :
    dpGrassmannMonomial R α u ∈ truncDPGrassmannSubmodule R n p t_vec := fun _ _ hne ↦ by
  rw [dpGrassmannBasis_repr_monomial, Finsupp.single_apply] at hne
  split_ifs at hne with h; · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hα
  · exact absurd rfl hne

@[grind =] theorem dpGrassmannMonomial_mem_truncDPGrassmannSubmodule_iff [Nontrivial R]
    {α : Fin m → ℕ} {u : Finset (Fin n)} :
    dpGrassmannMonomial R α u ∈ truncDPGrassmannSubmodule R n p t_vec ↔
      IsTruncMultiIndex p t_vec α :=
  ⟨fun h ↦ h α u (by simp), fun h ↦ dpGrassmannMonomial_mem_truncDPGrassmannSubmodule h u⟩

theorem one_mem_truncDPGrassmannSubmodule :
    (1 : DividedPowerGrassmann R m n) ∈ truncDPGrassmannSubmodule R n p t_vec :=
  dpGrassmannMonomial_zero_empty R (m := m) (n := n) ▸
    dpGrassmannMonomial_mem_truncDPGrassmannSubmodule (isTruncMultiIndex_zero p t_vec) ∅

/-- In prime characteristic `p`, `truncDPGrassmannSubmodule` is closed under multiplication. -/
theorem mul_mem_truncDPGrassmannSubmodule [Fact p.Prime] [CharP R p]
    {f g : DividedPowerGrassmann R m n} (hf : f ∈ truncDPGrassmannSubmodule R n p t_vec)
    (hg : g ∈ truncDPGrassmannSubmodule R n p t_vec) :
    f * g ∈ truncDPGrassmannSubmodule R n p t_vec := by
  have hp : p.Prime := Fact.out
  rw [← (dpGrassmannBasis R m n).linearCombination_repr f,
    ← (dpGrassmannBasis R m n).linearCombination_repr g, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun ⟨α, u⟩ hαu ↦ ?_
  rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun ⟨β, v⟩ hβv ↦ ?_
  simp only [dpGrassmannBasis_apply, smul_mul_assoc, mul_smul_comm]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  by_cases hdisj : Disjoint u v
  · rw [dpGrassmannMonomial_mul_dpGrassmannMonomial R α β hdisj]
    by_cases htrunc : IsTruncMultiIndex p t_vec (α + β)
    · rw [Units.smul_def]
      exact nsmul_mem (zsmul_mem (dpGrassmannMonomial_mem_truncDPGrassmannSubmodule htrunc _) _) _
    · rw [isTruncMultiIndex_iff] at htrunc; push Not at htrunc; obtain ⟨i, hi⟩ := htrunc
      have hpos := pow_pos hp.pos (t_vec i)
      have ha : α i < p ^ t_vec i := Nat.lt_of_le_pred hpos (hf α u (by simpa using hαu) i)
      have hb : β i < p ^ t_vec i := Nat.lt_of_le_pred hpos (hg β v (by simpa using hβv) i)
      have hab : p ^ t_vec i ≤ α i + β i := by rw [truncBound_def, Pi.add_apply] at hi; omega
      have hti : 1 ≤ t_vec i := by
        by_contra h; rw [show t_vec i = 0 by omega, pow_zero] at ha hb hab; omega
      have hcarry : p ∣ (α i + β i).choose (α i) := dvd_of_emultiplicity_pos <| by
        rw [add_comm (α i), hp.emultiplicity_choose' (b := Nat.log p (β i + α i) + 1)
          (Nat.lt_succ_self _)]
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t_vec i, Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hti, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (by omega))⟩,
            by rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]⟩⟩)
      rw [← Nat.cast_smul_eq_nsmul R, (CharP.cast_eq_zero_iff R p _).mpr
        (hcarry.trans (Finset.dvd_prod_of_mem (fun k ↦ (α k + β k).choose (α k))
          (Finset.mem_univ i))), zero_smul]; exact Submodule.zero_mem _
  · rw [dpGrassmannMonomial_mul_of_not_disjoint R α β hdisj]; exact Submodule.zero_mem _

/-- `truncDPGrassmannSubmodule` is a `ZMod 2`-graded submodule of `DividedPowerGrassmann R m n`. -/
theorem proj_mem_truncDPGrassmannSubmodule (d : ZMod 2) {f : DividedPowerGrassmann R m n}
    (hf : f ∈ truncDPGrassmannSubmodule R n p t_vec) :
    Superalgebra.proj (dpGrassmannGrading R m n) d f ∈ truncDPGrassmannSubmodule R n p t_vec :=
  fun α u hne ↦ by
    rw [repr_proj_dpGrassmannGrading] at hne; split_ifs at hne; exacts [hf α u hne, absurd rfl hne]
end Truncated

/-! ### Part 3: Special Superderivations `D_y` -/
section SpecialDeriv
/-- The divided-power partial derivative `∂/∂x_i` on `DividedPowerAlgebra R (Fin m → R)`. -/
noncomputable def dpCoordDeriv (R : Type*) [CommRing R] (m : ℕ) (i : Fin m) :
    Derivation R (DividedPowerAlgebra R (Fin m → R)) (DividedPowerAlgebra R (Fin m → R)) :=
  DividedPowerAlgebra.dpDerivation
    ((Algebra.linearMap R (DividedPowerAlgebra R (Fin m → R))).comp (LinearMap.proj i))

theorem dpCoordDeriv_def (R : Type*) [CommRing R] (m : ℕ) (i : Fin m) :
    dpCoordDeriv R m i =
      DividedPowerAlgebra.dpDerivation
        ((Algebra.linearMap R (DividedPowerAlgebra R (Fin m → R))).comp (LinearMap.proj i)) := rfl

private lemma dpCoordDeriv_dp_basisFun {R : Type*} [CommRing R] {m : ℕ} (i j : Fin m) (k : ℕ) :
    dpCoordDeriv R m i (DividedPowerAlgebra.dp R k (Pi.basisFun R (Fin m) j)) =
      if i = j ∧ 0 < k then DividedPowerAlgebra.dp R (k - 1) (Pi.basisFun R (Fin m) j) else 0 := by
  cases k with
  | zero => simp [dpCoordDeriv]
  | succ k =>
    rw [dpCoordDeriv_def, DividedPowerAlgebra.dpDerivation_dp_succ]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.basisFun_apply,
      Algebra.linearMap_apply, Pi.single_apply, Nat.zero_lt_succ, and_true, Nat.add_sub_cancel]
    split_ifs <;> simp

private lemma dpCoordDeriv_dpMonomial {R : Type*} [CommRing R] {m : ℕ} (i : Fin m) (α : Fin m → ℕ) :
    dpCoordDeriv R m i (DividedPowerAlgebra.dpMonomial (R := R) (Pi.basisFun R (Fin m))
        (Finsupp.equivFunOnFinite.symm α)) =
      if 0 < α i then DividedPowerAlgebra.dpMonomial (R := R) (Pi.basisFun R (Fin m))
        (Finsupp.equivFunOnFinite.symm (Function.update α i (α i - 1))) else 0 := by
  have hzero : ∀ s : Finset (Fin m), i ∉ s →
      dpCoordDeriv R m i (∏ j ∈ s, DividedPowerAlgebra.dp R (α j) (Pi.basisFun R (Fin m) j)) = 0 :=
    fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => exact fun _ ↦ by simp
      | @insert a s has ih =>
        intro hi; have hia : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a s)
        rw [Finset.prod_insert has, Derivation.leibniz, ih fun h ↦ hi (Finset.mem_insert_of_mem h),
          dpCoordDeriv_dp_basisFun, ite_eq_right fun h ↦ hia h.1]; simp
  rw [dpMonomial_eq_univ_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Derivation.leibniz, hzero _ (Finset.notMem_erase i _), dpCoordDeriv_dp_basisFun, smul_zero,
    zero_add]; simp only [true_and]; split_ifs
  · rw [smul_eq_mul, mul_comm, dpMonomial_eq_univ_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun _ hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  · simp

/-- Special coordinate superderivation `D_y` on `DividedPowerGrassmann R m n`. -/
noncomputable def specialDeriv (R : Type*) [CommRing R] {m n : ℕ} :
    (Fin m ⊕ Fin n) → (DividedPowerGrassmann R m n →ₗ[R] DividedPowerGrassmann R m n)
  | Sum.inl i => LinearMap.rTensor (ExteriorAlgebra R (Fin n → R)) (dpCoordDeriv R m i).toLinearMap
  | Sum.inr j =>
      LinearMap.lTensor (DividedPowerAlgebra R (Fin m → R))
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R))) (LinearMap.proj j))

section SpecialDerivAPI
variable (R : Type*) [CommRing R] {m n : ℕ}
@[simp, grind =] theorem specialDeriv_inl_tmul (i : Fin m)
    (a : DividedPowerAlgebra R (Fin m → R)) (x : ExteriorAlgebra R (Fin n → R)) :
    specialDeriv R (Sum.inl i) (a ⊗ₜ[R] x) = dpCoordDeriv R m i a ⊗ₜ[R] x := rfl

@[simp, grind =] theorem specialDeriv_inr_tmul (j : Fin n)
    (a : DividedPowerAlgebra R (Fin m → R)) (x : ExteriorAlgebra R (Fin n → R)) :
    specialDeriv R (Sum.inr j) (a ⊗ₜ[R] x) =
      a ⊗ₜ[R] CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R)))
        (LinearMap.proj j) x := rfl

/-- Action of an even special superderivation `D_{inl i}` on a basis monomial. -/
theorem specialDeriv_inl_monomial (i : Fin m) (α : Fin m → ℕ) (u : Finset (Fin n)) :
    specialDeriv R (Sum.inl i) (dpGrassmannMonomial R α u) =
      if 0 < α i then dpGrassmannMonomial R (Function.update α i (α i - 1)) u else 0 := by
  rw [dpGrassmannMonomial_eq_tmul, specialDeriv_inl_tmul, dpCoordDeriv_dpMonomial]
  split_ifs; exacts [(dpGrassmannMonomial_eq_tmul R _ _).symm, TensorProduct.zero_tmul _ _]

/-- Action of an odd special superderivation `D_{inr j}` on a basis monomial. -/
theorem specialDeriv_inr_monomial (j : Fin n) (α : Fin m → ℕ) (u : Finset (Fin n)) :
    specialDeriv R (Sum.inr j) (dpGrassmannMonomial R α u) =
      if j ∈ u then Finset.koszulSign (R := ℤ) u j • dpGrassmannMonomial R α (u.erase j) else 0 :=
  by
  rw [dpGrassmannMonomial_eq_tmul, specialDeriv_inr_tmul,
    show (LinearMap.proj (R := R) j : (Fin n → R) →ₗ[R] R) = (Pi.basisFun R (Fin n)).coord j from
      LinearMap.ext fun _ ↦ rfl, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  split_ifs
  · rw [basisEraseSign_smul, TensorProduct.tmul_smul, dpGrassmannMonomial_eq_tmul]
  · exact TensorProduct.tmul_zero _ _

/-- Coordinate duality `D_y(genVar z) = δ_{y, z}`. -/
@[simp, grind =] theorem specialDeriv_genVar (y z : Fin m ⊕ Fin n) :
    specialDeriv R y (genVar R z) = if y = z then 1 else 0 := by
  rcases y with i | j <;> rcases z with k | k
  · rw [genVar_inl, specialDeriv_inl_monomial]; by_cases hik : i = k
    · subst hik; simp [show Function.update (Pi.single i 1) i 0 = (0 : Fin m → ℕ) from
        funext fun r ↦ by by_cases hr : r = i <;> simp [hr]]
    · simp [hik]
  · simp [genVar_inr, specialDeriv_inl_monomial]
  · simp [genVar_inl, specialDeriv_inr_monomial]
  · rw [genVar_inr, specialDeriv_inr_monomial]; by_cases hjk : j = k
    · subst hjk; simp [show Finset.koszulSign (R := ℤ) {j} j = 1 by
        rw [← Finset.insert_empty, Finset.koszulSign_insert_self, Finset.koszulSign_empty]]
    · simp [hjk]

/-- Each `specialDeriv R y` is a superderivation of parity `varParity y` on `Λ_R(m, n)`. -/
theorem isSuperderivation_specialDeriv (y : Fin m ⊕ Fin n) :
    Superalgebra.IsSuperderivation (dpGrassmannGrading R m n) (varParity y) (specialDeriv R y) := by
  rw [Superalgebra.isSuperderivation_iff]; cases y with
  | inl i =>
    refine ⟨LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦ dpGrassmannGrading_induction
      (P := fun d a ↦ specialDeriv R (Sum.inl i) a ∈ dpGrassmannGrading R m n (d + 0))
      (fun _ x ↦ by rw [add_zero]; exact tmul_mem_dpGrassmannGrading _ x.property)
      (fun h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂) hf, fun _ a ha b ↦ ?_⟩
    clear ha; rw [varParity_inl, Superalgebra.koszulSign_zero_left, one_smul]
    induction a using TensorProduct.inductionOn with
    | tmul c x =>
      induction b using TensorProduct.inductionOn with
      | tmul d z =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, specialDeriv_inl_tmul, Derivation.leibniz,
          smul_eq_mul, TensorProduct.add_tmul]; rw [mul_comm d (dpCoordDeriv R m i c), add_comm]
      | add _ _ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add, mul_add]; abel
    | add _ _ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul, add_mul]; abel
  | inr j =>
    have hD := Superalgebra.isSuperderivation_contractLeft (R := R) (M := Fin n → R)
      (LinearMap.proj j)
    refine ⟨LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦ dpGrassmannGrading_induction
      (P := fun d a ↦ specialDeriv R (Sum.inr j) a ∈ dpGrassmannGrading R m n (d + 1))
      (fun c x ↦ tmul_mem_dpGrassmannGrading c (hD.map_mem x.property))
      (fun h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂) hf,
      fun _ _ ha b ↦ dpGrassmannGrading_induction
        (P := fun d u ↦ specialDeriv R (Sum.inr j) (u * b) = specialDeriv R (Sum.inr j) u * b +
          Superalgebra.koszulSign 1 d • (u * specialDeriv R (Sum.inr j) b))
        (fun _ x ↦ by
          induction b using TensorProduct.inductionOn with
          | tmul _ z =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, specialDeriv_inr_tmul]
            rw [hD.leibniz x.property z, TensorProduct.tmul_add, TensorProduct.tmul_smul]; rfl
          | add _ _ ih₁ ih₂ =>
            rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add, mul_add, smul_add]; abel)
        (fun h₁ h₂ ↦ by
          rw [add_mul, map_add, h₁, h₂, map_add, add_mul, add_mul, smul_add]; abel) ha⟩

/-- Every special superderivation annihilates `1`. -/
@[simp, grind =] theorem specialDeriv_one (y : Fin m ⊕ Fin n) :
    specialDeriv R y (1 : DividedPowerGrassmann R m n) = 0 :=
  (isSuperderivation_specialDeriv R y).map_one

/-- Special superderivations supercommute with Koszul sign `(-1) ^ (varParity y * varParity z)`. -/
theorem specialDeriv_comp_comm (y z : Fin m ⊕ Fin n) (f : DividedPowerGrassmann R m n) :
    specialDeriv R y (specialDeriv R z f) =
      Superalgebra.koszulSign (varParity y) (varParity z) •
        specialDeriv R z (specialDeriv R y f) := by
  rcases y with i₁ | j₁ <;> rcases z with i₂ | j₂
  · rw [varParity_inl, Superalgebra.koszulSign_zero_left, one_smul]
    change ((specialDeriv R (Sum.inl i₁)).comp (specialDeriv R (Sum.inl i₂))) f =
      ((specialDeriv R (Sum.inl i₂)).comp (specialDeriv R (Sum.inl i₁))) f
    refine LinearMap.congr_fun ((dpGrassmannBasis R m n).ext fun ⟨α, u⟩ ↦ ?_) f
    simp only [LinearMap.comp_apply, dpGrassmannBasis_apply, specialDeriv_inl_monomial]
    by_cases h12 : i₁ = i₂; · subst h12; rfl
    · by_cases h1 : 0 < α i₁ <;> by_cases h2 : 0 < α i₂ <;>
        simp [h1, h2, h12, Ne.symm h12, specialDeriv_inl_monomial, Function.update_comm h12]
  · rw [varParity_inl, Superalgebra.koszulSign_zero_left, one_smul]
    induction f using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  · rw [varParity_inl, Superalgebra.koszulSign_zero_right, one_smul]
    induction f using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  · rw [varParity_inr, varParity_inr, Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul]
    induction f using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [specialDeriv_inr_tmul, ← TensorProduct.tmul_neg]
      exact congrArg (a ⊗ₜ[R] ·) (CliffordAlgebra.contractLeft_comm _ _ x)
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂, neg_add]
end SpecialDerivAPI

/-- Every special superderivation preserves `truncDPGrassmannSubmodule`. -/
theorem specialDeriv_mem_truncDPGrassmannSubmodule {R : Type*} [CommRing R] {m n p : ℕ}
    {t_vec : Fin m → ℕ} (y : Fin m ⊕ Fin n) {f : DividedPowerGrassmann R m n}
    (hf : f ∈ truncDPGrassmannSubmodule R n p t_vec) :
    specialDeriv R y f ∈ truncDPGrassmannSubmodule R n p t_vec := by
  rw [← (dpGrassmannBasis R m n).linearCombination_repr f, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun ⟨α, u⟩ hp ↦ ?_
  rw [map_smul, dpGrassmannBasis_apply]; refine Submodule.smul_mem _ _ ?_
  have hα := hf α u (Finsupp.mem_support_iff.mp hp); rcases y with i | j
  · rw [specialDeriv_inl_monomial]; split_ifs
    · refine dpGrassmannMonomial_mem_truncDPGrassmannSubmodule (fun k ↦ ?_) u
      by_cases hk : k = i
      · subst hk; rw [Function.update_self]; exact (Nat.sub_le _ _).trans (hα k)
      · rw [Function.update_of_ne hk]; exact hα k
    · exact Submodule.zero_mem _
  · rw [specialDeriv_inr_monomial]; split_ifs
    · exact zsmul_mem (dpGrassmannMonomial_mem_truncDPGrassmannSubmodule hα _) _
    · exact Submodule.zero_mem _

/-- An element of `Λ_R(m, n)` annihilated by all `specialDeriv R y` is a scalar multiple of `1`. -/
theorem eq_algebraMap_of_forall_specialDeriv_eq_zero {R : Type*} [CommRing R] {m n : ℕ}
    {f : DividedPowerGrassmann R m n} (hf : ∀ y, specialDeriv R y f = 0) :
    f = algebraMap R (DividedPowerGrassmann R m n) ((dpGrassmannBasis R m n).repr f (0, ∅)) := by
  refine eq_algebraMap_of_repr_eq_zero R fun α u h0 ↦ ?_
  by_cases hα : α = 0
  · subst hα
    obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp fun (hu : u = ∅) ↦ h0 (by simp [hu])
    have hks : Finset.koszulSign (R := ℤ) u j = Finset.koszulSign (R := ℤ) (u.erase j) j := by
      conv_lhs => rw [← Finset.insert_erase hj]; exact Finset.koszulSign_insert_self _ _
    have hrepr : (dpGrassmannBasis R m n).repr (specialDeriv R (Sum.inr j) f) (0, u.erase j) =
        Finset.koszulSign (R := ℤ) (u.erase j) j • (dpGrassmannBasis R m n).repr f (0, u) := by
      rw [repr_map_eq_of_unique R (specialDeriv R (Sum.inr j)) f (0, u.erase j) (0, u)
        (Finset.koszulSign (R := ℤ) (u.erase j) j • 1)]
      · rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
      · intro ⟨β, v⟩; dsimp only; rw [specialDeriv_inr_monomial]; split_ifs with hju heq heq
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rw [hks, map_zsmul, smul_apply, dpGrassmannBasis_repr_monomial,
            Finsupp.single_eq_same]
        · rw [map_zsmul, smul_apply, dpGrassmannBasis_repr_monomial, Finsupp.single_apply,
            ite_eq_right, smul_zero]
          intro hp; rcases Prod.mk.inj hp with ⟨rfl, hv⟩
          exact heq (by congr 1; rw [← Finset.insert_erase hju, ← hv, Finset.insert_erase hj])
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact absurd hj hju
        · simp
    rw [hf (Sum.inr j), map_zero, zero_apply] at hrepr
    simpa only [smul_smul, Finset.koszulSign_mul_self, one_smul, smul_zero] using
      congrArg (fun r : R ↦ Finset.koszulSign (R := ℤ) (u.erase j) j • r) hrepr.symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hα; rw [Pi.zero_apply] at hi
    set β := Function.update α i (α i - 1)
    have hrepr : (dpGrassmannBasis R m n).repr (specialDeriv R (Sum.inl i) f) (β, u) =
        (dpGrassmannBasis R m n).repr f (α, u) := by
      rw [repr_map_eq_of_unique R (specialDeriv R (Sum.inl i)) f (β, u) (α, u) 1, mul_one]
      intro ⟨γ, v⟩; dsimp only; rw [specialDeriv_inl_monomial]; split_ifs with hpos heq heq
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp [β]
      · rw [dpGrassmannBasis_repr_monomial, Finsupp.single_apply, ite_eq_right]
        intro hp; rcases Prod.mk.inj hp with ⟨hγ, rfl⟩; apply heq; congr 1; ext k
        by_cases hk : k = i
        · subst hk; have h1 := congrFun hγ k; simp only [β, Function.update_self] at h1; omega
        · simpa [β, Function.update_of_ne hk] using (congrFun hγ k).symm
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
      · simp
    rwa [hf (Sum.inl i), map_zero, zero_apply, eq_comm] at hrepr
end SpecialDeriv

/-! ### Part 4: Generalized and Truncated Witt Lie Superalgebras `W_R(m, n)` and `W_R(m, n; t)` -/

section WittSuperalgebra
/-- Generalized Witt Lie superalgebra `W_R(m, n)`, modeled as tuples `E ↦ ∑ y, E y * D_y`. -/
abbrev WittSuperalgebra (R : Type*) [CommRing R] (m n : ℕ) :=
  (Fin m ⊕ Fin n) → DividedPowerGrassmann R m n

/-- `ZMod 2`-grading on `W_R(m, n)`: `E ∈ W_d` iff `E y` has parity `d + varParity y`. -/
noncomputable def wittGrading (R : Type*) [CommRing R] (m n : ℕ) (d : ZMod 2) :
    Submodule R (WittSuperalgebra R m n) :=
  Submodule.pi Set.univ fun y ↦ dpGrassmannGrading R m n (d + varParity y)

theorem wittGrading_def (R : Type*) [CommRing R] (m n : ℕ) (d : ZMod 2) :
    wittGrading R m n d =
      Submodule.pi Set.univ fun y ↦ dpGrassmannGrading R m n (d + varParity y) := rfl

@[simp, grind =] theorem mem_wittGrading_iff {R : Type*} [CommRing R] {m n : ℕ} {d : ZMod 2}
    {E : WittSuperalgebra R m n} :
    E ∈ wittGrading R m n d ↔ ∀ y, E y ∈ dpGrassmannGrading R m n (d + varParity y) := by
  simp [wittGrading]

theorem wittProj_add_eq {R : Type*} [CommRing R] {m n : ℕ} (E : WittSuperalgebra R m n) :
    (fun y ↦ Superalgebra.proj (dpGrassmannGrading R m n) (0 + varParity y) (E y)) +
      (fun y ↦ Superalgebra.proj (dpGrassmannGrading R m n) (1 + varParity y) (E y)) = E :=
  funext fun y ↦ by
    rcases Superalgebra.eq_zero_or_eq_one (varParity y) with hp | hp
    · simp only [Pi.add_apply, hp, add_zero]; exact Superalgebra.proj_zero_add_proj_one _ (E y)
    · simp only [Pi.add_apply, hp, zero_add, show (1 : ZMod 2) + 1 = 0 by decide]
      rw [add_comm]; exact Superalgebra.proj_zero_add_proj_one _ (E y)

/-- Internal `ZMod 2` direct-sum decomposition of `WittSuperalgebra R m n`. -/
noncomputable instance instDecompositionWittGrading (R : Type*) [CommRing R] (m n : ℕ) :
    DirectSum.Decomposition (wittGrading R m n) :=
  zmod2DecompOfProj (wittGrading R m n)
    (fun d ↦
      ({ toFun := fun E y ↦ Superalgebra.proj (dpGrassmannGrading R m n) (d + varParity y) (E y)
         map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
         map_smul' := fun _ _ ↦ funext fun _ ↦ by simp } :
        WittSuperalgebra R m n →ₗ[R] WittSuperalgebra R m n).codRestrict (wittGrading R m n d)
        fun _ ↦ mem_wittGrading_iff.mpr fun _ ↦ Superalgebra.proj_mem _ _ _)
    wittProj_add_eq
    (fun _ k E ↦ funext fun y ↦ by
      have hEy := mem_wittGrading_iff.mp E.property y
      change Superalgebra.proj (dpGrassmannGrading R m n) (k + varParity y) (E.val y) = _
      split_ifs with hkd
      · subst hkd; exact Superalgebra.proj_of_mem_same _ hEy
      · exact Superalgebra.proj_of_mem_ne _ hEy fun h ↦ hkd (add_right_cancel h).symm)

@[simp, grind =] theorem proj_wittGrading_apply {R : Type*} [CommRing R] {m n : ℕ} (d : ZMod 2)
    (E : WittSuperalgebra R m n) (y : Fin m ⊕ Fin n) :
    Superalgebra.proj (wittGrading R m n) d E y =
      Superalgebra.proj (dpGrassmannGrading R m n) (d + varParity y) (E y) := by
  have hmem : ∀ k : ZMod 2,
      (fun y ↦ Superalgebra.proj (dpGrassmannGrading R m n) (k + varParity y) (E y)) ∈
        wittGrading R m n k := fun _ ↦ mem_wittGrading_iff.mpr fun _ ↦ Superalgebra.proj_mem _ _ _
  conv_lhs => rw [← wittProj_add_eq E]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
  · rw [map_add, Superalgebra.proj_of_mem_same _ (hmem 0),
      Superalgebra.proj_of_mem_ne _ (hmem 1) (by decide), add_zero]
  · rw [map_add, Superalgebra.proj_of_mem_ne _ (hmem 0) (by decide),
      Superalgebra.proj_of_mem_same _ (hmem 1), zero_add]

/-- Action of `WittSuperalgebra R m n` on `DividedPowerGrassmann R m n` as `∑ y, E y * D_y`. -/
noncomputable def wittAction (R : Type*) [CommRing R] {m n : ℕ} :
    WittSuperalgebra R m n →ₗ[R]
      (DividedPowerGrassmann R m n →ₗ[R] DividedPowerGrassmann R m n) where
  toFun E := ∑ y : Fin m ⊕ Fin n, (LinearMap.mulLeft R (E y)).comp (specialDeriv R y)
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Pi.add_apply,
      add_mul, Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [LinearMap.sum_apply, Finset.smul_sum]

@[simp, grind =] theorem wittAction_apply (R : Type*) [CommRing R] {m n : ℕ}
    (E : WittSuperalgebra R m n) (f : DividedPowerGrassmann R m n) :
    wittAction R E f = ∑ y : Fin m ⊕ Fin n, E y * specialDeriv R y f := by
  simp [wittAction, LinearMap.sum_apply]

@[grind =] theorem wittAction_genVar (R : Type*) [CommRing R] {m n : ℕ}
    (E : WittSuperalgebra R m n) (z : Fin m ⊕ Fin n) :
    wittAction R E (genVar R z) = E z := by simp [wittAction_apply, specialDeriv_genVar]

/-- The action map `wittAction R` is injective. -/
theorem wittAction_injective (R : Type*) [CommRing R] {m n : ℕ} :
    Function.Injective (wittAction R (m := m) (n := n)) := fun E₁ E₂ h ↦ funext fun z ↦ by
  rw [← wittAction_genVar R E₁ z, ← wittAction_genVar R E₂ z, h]

/-- For homogeneous `E ∈ wittGrading R m n d`, `wittAction R E` is a parity-`d` superderivation. -/
theorem isSuperderivation_wittAction {R : Type*} [CommRing R] {m n : ℕ} {d : ZMod 2}
    {E : WittSuperalgebra R m n} (hE : E ∈ wittGrading R m n d) :
    Superalgebra.IsSuperderivation (dpGrassmannGrading R m n) d (wittAction R E) := by
  have hsign : ∀ p d k : ZMod 2, Superalgebra.koszulSign p k * Superalgebra.koszulSign (d + p) k =
      Superalgebra.koszulSign d k := by decide
  have hadd : ∀ p d k : ZMod 2, d + p + (k + p) = k + d := by decide
  change Superalgebra.IsSuperderivation (dpGrassmannGrading R m n) d
    (∑ y : Fin m ⊕ Fin n, (LinearMap.mulLeft R (E y)).comp (specialDeriv R y))
  refine Finset.sum_induction _ (Superalgebra.IsSuperderivation (dpGrassmannGrading R m n) d)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) (Superalgebra.isSuperderivation_zero _ d) fun y _ ↦ ?_
  have hEy := mem_wittGrading_iff.mp hE y
  have hDy := isSuperderivation_specialDeriv R (m := m) (n := n) y
  rw [Superalgebra.isSuperderivation_iff]
  refine ⟨LinearMap.isHomogeneous_def.mpr fun k f hf ↦ ?_, fun k a ha b ↦ ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← hadd (varParity y) d k]
    exact SetLike.mul_mem_graded hEy (hDy.map_mem hf)
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hDy.leibniz ha b, mul_add]
    rw [← mul_assoc, (units_smul_mul _ _ _).2, ← mul_assoc,
      Superalgebra.IsSuperCommutative.mul_comm_koszul hEy ha, (units_smul_mul _ _ _).1,
      smul_smul, hsign (varParity y) d k]; simp only [mul_assoc]

/-- The Lie superbracket on `WittSuperalgebra R m n`, defined bilinearly via homogeneous
projections so that `[E, F]_z = E(F_z) - (-1)^{|E||F|} F(E_z)` on homogeneous elements. -/
noncomputable def wittBracket (R : Type*) [CommRing R] {m n : ℕ} :
    WittSuperalgebra R m n →ₗ[R] WittSuperalgebra R m n →ₗ[R] WittSuperalgebra R m n :=
  ∑ i : ZMod 2, ∑ j : ZMod 2, LinearMap.mk₂ R
    (fun E F z ↦ wittAction R (Superalgebra.proj (wittGrading R m n) i E)
      (Superalgebra.proj (wittGrading R m n) j F z) - Superalgebra.koszulSign i j •
        wittAction R (Superalgebra.proj (wittGrading R m n) j F)
          (Superalgebra.proj (wittGrading R m n) i E z))
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [map_add, Pi.add_apply, LinearMap.add_apply, smul_add]; abel)
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, smul_sub, units_smul_comm_smul])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [map_add, Pi.add_apply, LinearMap.add_apply, smul_add]; abel)
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, smul_sub, units_smul_comm_smul])

section WittBracketAPI
variable {R : Type*} [CommRing R] {m n : ℕ}
/-- Coordinate formula for `wittBracket R E F` on homogeneous elements `E ∈ W_i`, `F ∈ W_j`. -/
theorem wittBracket_apply_of_mem {i j : ZMod 2} {E F : WittSuperalgebra R m n}
    (hE : E ∈ wittGrading R m n i) (hF : F ∈ wittGrading R m n j) (z : Fin m ⊕ Fin n) :
    wittBracket R E F z =
      wittAction R E (F z) - Superalgebra.koszulSign i j • wittAction R F (E z) := by
  simp only [wittBracket, LinearMap.sum_apply, Finset.sum_apply, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single i (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [Superalgebra.proj_of_mem_ne _ hE hi'.symm]; simp)
    (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single j (fun _ _ hj' ↦ by rw [Superalgebra.proj_of_mem_ne _ hF hj'.symm]; simp)
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
    Superalgebra.proj_of_mem_same _ hE, Superalgebra.proj_of_mem_same _ hF]

/-- Homogeneity of the Witt Lie superbracket: `[W_i, W_j] ⊆ W_{i + j}`. -/
theorem wittBracket_mem_grading {i j : ZMod 2} {E F : WittSuperalgebra R m n}
    (hE : E ∈ wittGrading R m n i) (hF : F ∈ wittGrading R m n j) :
    wittBracket R E F ∈ wittGrading R m n (i + j) :=
  mem_wittGrading_iff.mpr fun z ↦ by
    rw [wittBracket_apply_of_mem hE hF z, Units.smul_def]
    exact Submodule.sub_mem _
      ((show j + varParity z + i = i + j + varParity z by abel) ▸
        (isSuperderivation_wittAction hE).map_mem (mem_wittGrading_iff.mp hF z))
      (zsmul_mem ((show i + varParity z + j = i + j + varParity z by abel) ▸
        (isSuperderivation_wittAction hF).map_mem (mem_wittGrading_iff.mp hE z)) _)

/-- `wittAction` intertwines `wittBracket` on homogeneous elements with `supercommutator`. -/
theorem wittAction_wittBracket_of_mem {i j : ZMod 2} {E F : WittSuperalgebra R m n}
    (hE : E ∈ wittGrading R m n i) (hF : F ∈ wittGrading R m n j) :
    wittAction R (wittBracket R E F) =
      Superalgebra.supercommutator i j (wittAction R E) (wittAction R F) := by
  have hsign : ∀ a b p q : ZMod 2, Superalgebra.koszulSign a (b + q) *
      Superalgebra.koszulSign p q * Superalgebra.koszulSign (b + q) (a + p) =
      Superalgebra.koszulSign a b * Superalgebra.koszulSign b (a + p) := by decide
  refine LinearMap.ext fun f ↦ ?_
  rw [wittAction_apply, Superalgebra.supercommutator_linearMap_apply]
  have hcomp : ∀ {a b} {A B : WittSuperalgebra R m n}, A ∈ wittGrading R m n a →
      B ∈ wittGrading R m n b → wittAction R A (wittAction R B f) =
        (∑ z, wittAction R A (B z) * specialDeriv R z f) +
          ∑ z, ∑ y, Superalgebra.koszulSign a (b + varParity z) •
            (B z * (A y * specialDeriv R y (specialDeriv R z f))) := fun {_ _ A B} hA hB ↦ by
    rw [wittAction_apply R B f, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [(isSuperderivation_wittAction hA).leibniz (mem_wittGrading_iff.mp hB z),
        wittAction_apply R A (specialDeriv R z f), Finset.mul_sum, Finset.smul_sum]
  rw [hcomp hE hF, hcomp hF hE, smul_add, Finset.smul_sum, Finset.smul_sum]
  have hdouble : ∑ z, ∑ y, Superalgebra.koszulSign i (j + varParity z) •
      (F z * (E y * specialDeriv R y (specialDeriv R z f))) =
      ∑ y, Superalgebra.koszulSign i j • ∑ z, Superalgebra.koszulSign j (i + varParity y) •
        (E y * (F z * specialDeriv R z (specialDeriv R y f))) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [specialDeriv_comp_comm R y z f, (units_smul_mul _ _ _).2, (units_smul_mul _ _ _).2,
      ← mul_assoc, Superalgebra.IsSuperCommutative.mul_comm_koszul
        (mem_wittGrading_iff.mp hF z) (mem_wittGrading_iff.mp hE y),
      (units_smul_mul _ _ _).1, mul_assoc, smul_smul, smul_smul, smul_smul, ← mul_assoc,
      hsign i j (varParity y) (varParity z)]
  rw [hdouble, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [wittBracket_apply_of_mem hE hF z, sub_mul, (units_smul_mul _ _ _).1]

/-- Graded skew-symmetry of the Witt Lie superbracket on homogeneous elements. -/
theorem wittBracket_skew {i j : ZMod 2} {E F : WittSuperalgebra R m n}
    (hE : E ∈ wittGrading R m n i) (hF : F ∈ wittGrading R m n j) :
    wittBracket R E F = -(Superalgebra.koszulSign i j • wittBracket R F E) := by
  apply wittAction_injective R
  rw [wittAction_wittBracket_of_mem hE hF, map_neg, LinearMap.map_smul_of_tower,
    wittAction_wittBracket_of_mem hF hE, Superalgebra.supercommutator_skew]

/-- Graded Jacobi identity for the Witt Lie superbracket on homogeneous elements. -/
theorem wittBracket_jacobi {i j k : ZMod 2} {E F G : WittSuperalgebra R m n}
    (hE : E ∈ wittGrading R m n i) (hF : F ∈ wittGrading R m n j)
    (hG : G ∈ wittGrading R m n k) :
    Superalgebra.koszulSign i k • wittBracket R E (wittBracket R F G) +
      Superalgebra.koszulSign j i • wittBracket R F (wittBracket R G E) +
      Superalgebra.koszulSign k j • wittBracket R G (wittBracket R E F) = 0 := by
  apply wittAction_injective R
  simp only [map_add, map_zero, LinearMap.map_smul_of_tower,
    wittAction_wittBracket_of_mem hE (wittBracket_mem_grading hF hG),
    wittAction_wittBracket_of_mem hF (wittBracket_mem_grading hG hE),
    wittAction_wittBracket_of_mem hG (wittBracket_mem_grading hE hF),
    wittAction_wittBracket_of_mem hF hG, wittAction_wittBracket_of_mem hG hE,
    wittAction_wittBracket_of_mem hE hF]
  exact Superalgebra.supercommutator_jacobi i j k (wittAction R E) (wittAction R F) (wittAction R G)
end WittBracketAPI

/-- The truncated Witt Lie superalgebra `W_R(m, n; t)` inside `WittSuperalgebra R m n`. -/
noncomputable def truncWittSubmodule (R : Type*) [CommRing R] {m : ℕ} (n p : ℕ)
    (t_vec : Fin m → ℕ) : Submodule R (WittSuperalgebra R m n) :=
  Submodule.pi Set.univ fun _ ↦ truncDPGrassmannSubmodule R n p t_vec

/-- Degree-`r` homogeneous piece (`r : ℤ`) of the standard `ℤ`-grading on `W_R(m, n; t)`. -/
noncomputable def truncWittGradedPart (R : Type*) [CommRing R] {m : ℕ} (n p : ℕ)
    (t_vec : Fin m → ℕ) (r : ℤ) : Submodule R (WittSuperalgebra R m n) where
  carrier := {E | E ∈ truncWittSubmodule R n p t_vec ∧
    ∀ y α u, (dpGrassmannBasis R m n).repr (E y) (α, u) ≠ 0 →
      ((∑ i, α i + u.card : ℕ) : ℤ) = r + 1}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ h ↦ absurd (by simp) h⟩
  add_mem' {E F} hE hF := ⟨Submodule.add_mem _ hE.1 hF.1, fun y α u h ↦ by
    rw [Pi.add_apply, map_add, add_apply] at h
    by_cases h1 : (dpGrassmannBasis R m n).repr (E y) (α, u) = 0
    · exact hF.2 y α u (by rwa [h1, zero_add] at h)
    · exact hE.2 y α u h1⟩
  smul_mem' c {E} hE := ⟨Submodule.smul_mem _ c hE.1, fun y α u h ↦ by
    rw [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul] at h
    exact hE.2 y α u (right_ne_zero_of_mul h)⟩

section TruncatedWittAPI
variable {R : Type*} [CommRing R] {m n p : ℕ} {t_vec : Fin m → ℕ}
@[simp, grind =] theorem mem_truncWittSubmodule_iff {E : WittSuperalgebra R m n} :
    E ∈ truncWittSubmodule R n p t_vec ↔ ∀ y, E y ∈ truncDPGrassmannSubmodule R n p t_vec := by
  simp [truncWittSubmodule]

/-- `truncWittSubmodule` is a `ZMod 2`-graded submodule of `WittSuperalgebra R m n`. -/
theorem proj_mem_truncWittSubmodule (d : ZMod 2) {E : WittSuperalgebra R m n}
    (hE : E ∈ truncWittSubmodule R n p t_vec) :
    Superalgebra.proj (wittGrading R m n) d E ∈ truncWittSubmodule R n p t_vec :=
  mem_truncWittSubmodule_iff.mpr fun y ↦ proj_wittGrading_apply d E y ▸
    proj_mem_truncDPGrassmannSubmodule _ (mem_truncWittSubmodule_iff.mp hE y)

/-- In prime characteristic `p`, `truncWittSubmodule` preserves `truncDPGrassmannSubmodule`. -/
theorem wittAction_mem_truncDPGrassmannSubmodule [Fact p.Prime] [CharP R p]
    {E : WittSuperalgebra R m n} (hE : E ∈ truncWittSubmodule R n p t_vec)
    {f : DividedPowerGrassmann R m n} (hf : f ∈ truncDPGrassmannSubmodule R n p t_vec) :
    wittAction R E f ∈ truncDPGrassmannSubmodule R n p t_vec :=
  wittAction_apply R E f ▸ Submodule.sum_mem _ fun y _ ↦
    mul_mem_truncDPGrassmannSubmodule (mem_truncWittSubmodule_iff.mp hE y)
      (specialDeriv_mem_truncDPGrassmannSubmodule y hf)

/-- In prime characteristic `p`, `truncWittSubmodule` is closed under `wittBracket`. -/
theorem wittBracket_mem_truncWittSubmodule [Fact p.Prime] [CharP R p]
    {E F : WittSuperalgebra R m n} (hE : E ∈ truncWittSubmodule R n p t_vec)
    (hF : F ∈ truncWittSubmodule R n p t_vec) :
    wittBracket R E F ∈ truncWittSubmodule R n p t_vec :=
  mem_truncWittSubmodule_iff.mpr fun z ↦ by
    simp only [wittBracket, LinearMap.sum_apply, Finset.sum_apply, LinearMap.mk₂_apply]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Units.smul_def]
    exact Submodule.sub_mem _
      (wittAction_mem_truncDPGrassmannSubmodule (proj_mem_truncWittSubmodule i hE)
        (mem_truncWittSubmodule_iff.mp (proj_mem_truncWittSubmodule j hF) z))
      (zsmul_mem (wittAction_mem_truncDPGrassmannSubmodule (proj_mem_truncWittSubmodule j hF)
        (mem_truncWittSubmodule_iff.mp (proj_mem_truncWittSubmodule i hE) z)) _)

@[simp, grind =] theorem mem_truncWittGradedPart_iff {r : ℤ} {E : WittSuperalgebra R m n} :
    E ∈ truncWittGradedPart R n p t_vec r ↔
      E ∈ truncWittSubmodule R n p t_vec ∧
        ∀ y α u, (dpGrassmannBasis R m n).repr (E y) (α, u) ≠ 0 →
          ((∑ i, α i + u.card : ℕ) : ℤ) = r + 1 := Iff.rfl

/-- Characterization of `W_{-1}`: `E ∈ truncWittGradedPart ... (-1)` iff every `E y` is scalar. -/
theorem truncWittGradedPart_neg_one_iff {E : WittSuperalgebra R m n} :
    E ∈ truncWittGradedPart R n p t_vec (-1) ↔
      ∀ y, E y = algebraMap R (DividedPowerGrassmann R m n)
        ((dpGrassmannBasis R m n).repr (E y) (0, ∅)) := by
  refine ⟨fun hE y ↦ eq_algebraMap_of_repr_eq_zero R fun α u h0 ↦ ?_, fun hE ↦
    ⟨mem_truncWittSubmodule_iff.mpr fun y ↦ ?_, fun y α u hne ↦ ?_⟩⟩
  · by_contra hne; have hdeg := hE.2 y α u hne
    have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <|
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
    exact h0 (by simp [hα0, Finset.card_eq_zero.mp (by omega : u.card = 0)])
  · rw [hE y, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ one_mem_truncDPGrassmannSubmodule
  · rw [hE y, Algebra.algebraMap_eq_smul_one,
      ← dpGrassmannMonomial_zero_empty R (m := m) (n := n), map_smul,
      dpGrassmannBasis_repr_monomial, smul_apply, Finsupp.single_apply] at hne
    split_ifs at hne with h0; · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; simp
    · simp at hne

/-- All graded pieces `truncWittGradedPart R n p t_vec r` with `r < -1` vanish. -/
theorem truncWittGradedPart_eq_bot_of_lt_neg_one {r : ℤ} (hr : r < -1) :
    truncWittGradedPart R n p t_vec r = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hE ↦ funext fun y ↦ (dpGrassmannBasis R m n).repr.injective <|
    Finsupp.ext fun ⟨α, u⟩ ↦ by
      rw [Pi.zero_apply, map_zero, zero_apply]; by_contra hne; have := hE.2 y α u hne; omega
end TruncatedWittAPI
end WittSuperalgebra

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Over any nontrivial commutative ring `R`, `genVar R y ≠ 0`. -/
theorem genVar_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {m n : ℕ} (y : Fin m ⊕ Fin n) :
    genVar R y ≠ 0 := fun h ↦ by
  have h1 := congrArg (specialDeriv R y) h
  rw [specialDeriv_genVar, ite_eq_left rfl, map_zero] at h1; exact one_ne_zero h1

/-- Non-vacuity and non-tautology witness for `IsTruncMultiIndex` when `1 < p` and `0 < m`. -/
theorem exists_isTruncMultiIndex_and_not {p m : ℕ} (hp : 1 < p) (hm : 0 < m) (t_vec : Fin m → ℕ) :
    (∃ α : Fin m → ℕ, IsTruncMultiIndex p t_vec α) ∧
      (∃ β : Fin m → ℕ, ¬ IsTruncMultiIndex p t_vec β) := by
  refine ⟨⟨0, isTruncMultiIndex_zero p t_vec⟩, ⟨Pi.single ⟨0, hm⟩ (p ^ t_vec ⟨0, hm⟩), fun h ↦ ?_⟩⟩
  have h0 := h ⟨0, hm⟩; rw [Pi.single_eq_same, truncBound_def] at h0
  have := pow_pos (a := p) (by omega) (t_vec ⟨0, hm⟩); omega

/-- Over any nontrivial commutative ring `R`, `wittBracket` realizes `[D_y, x_y D_y] = D_y ≠ 0`. -/
theorem exists_wittBracket_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {m n : ℕ}
    (y : Fin m ⊕ Fin n) :
    ∃ (E F : WittSuperalgebra R m n), E ∈ wittGrading R m n (varParity y) ∧
      F ∈ wittGrading R m n 0 ∧ wittBracket R E F ≠ 0 := by
  have hadd : ∀ d : ZMod 2, d + d = 0 := by decide
  have hE : (Pi.single y 1 : WittSuperalgebra R m n) ∈ wittGrading R m n (varParity y) :=
    mem_wittGrading_iff.mpr fun z ↦ by
      by_cases hz : z = y
      · subst hz; simpa [hadd] using (SetLike.GradedOne.one_mem :
          (1 : DividedPowerGrassmann R m n) ∈ dpGrassmannGrading R m n 0)
      · simp [Pi.single_eq_of_ne hz]
  have hF : (Pi.single y (genVar R y) : WittSuperalgebra R m n) ∈ wittGrading R m n 0 :=
    mem_wittGrading_iff.mpr fun z ↦ by
      by_cases hz : z = y
      · subst hz; simpa using genVar_mem_grading (R := R) z
      · simp [Pi.single_eq_of_ne hz]
  refine ⟨Pi.single y 1, Pi.single y (genVar R y), hE, hF, fun h0 ↦ ?_⟩
  have hy := congrFun h0 y
  rw [wittBracket_apply_of_mem hE hF y, Pi.single_eq_same, Pi.single_eq_same,
    wittAction_genVar, Pi.single_eq_same] at hy
  simp [wittAction_apply] at hy
end
end LieSuperalgebra
