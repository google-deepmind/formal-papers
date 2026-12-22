module

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Evolution Algebras: Foundations, Matrix Models, and Non-Associative Series

Foundational theory of non-unital automorphism groups (`NonUnitalAlgEquiv`), general
non-associative algebra substructures and nilpotency/solvability series (`NonAssocAlgebra`), and
evolution algebras with canonical matrix and digraph models (`EvolutionAlgebra`).

## Main declarations

- **Automorphism group** (`NonUnitalAlgEquiv`): `aut`, `autCongr`
- **Non-associative substructures and series** (`NonAssocAlgebra`): `annihilator`, `mulSubmodule`,
  `squareSubmodule`, `IsPerfect`, `IsNonDegenerate`, `lowerPower`, `IsNilpotent`,
  `IsNilpotentOfIndex`, `rightPower`, `IsRightNilpotent`, `derivedSeries`, `IsSolvable`,
  `principalPow`, `plenaryPow`, `IsPrincipalNil`, `IsPlenaryNil`, `upperAnnihilatingSeries`,
  `idempotents`, `idempotentsEquiv`
- **Evolution algebras and canonical models** (`EvolutionAlgebra`): `IsNaturalBasis`,
  `IsEvolutionAlgebra`, `OfMatrix`, `ofMatrixEquiv`, `ofMatrixReindexEquiv`, `stdBasis`,
  `structureMatrix`, `equivOfMatrix`, `evolutionOp`, `assocDigraph`, `matrixDigraph`,
  `isNonDegenerate_iff_forall_mul_self_ne_zero`, `squareSubmodule_eq_span_mul_self`,
  `isPerfect_iff_isUnit_structureMatrix`, `isPerfect_ofMatrix_iff_det_ne_zero`,
  `IsPerfect.isNonDegenerate`, `IsPerfect.exists_out_adj`, `IsPerfect.exists_in_adj`,
  `mem_idempotents_ofMatrix_iff`, `isPerfect_baseChange_iff`, `matrixDigraph_map_eq`
- **Canonical matrix families and nontrivial witnesses** (`EvolutionAlgebra`):
  `diagMatrix`, `cyclicMatrix`, `nilpotentPathMatrix`
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

/-! ### 1. Automorphism group of non-unital algebras -/

namespace NonUnitalAlgEquiv
section Aut
variable {R A B : Type*} [Add A] [Mul A] [SMul R A] [Add B] [Mul B] [SMul R B]

/-- The automorphism group of a non-unital `R`-algebra under reverse composition
`φ * ψ = ψ.trans φ`. -/
instance aut : Group (A ≃ₙₐ[R] A) where
  mul φ ψ := ψ.trans φ; mul_assoc _ _ _ := rfl; one := NonUnitalAlgEquiv.refl R A
  one_mul _ := ext fun _ ↦ rfl; mul_one _ := ext fun _ ↦ rfl
  inv := symm; inv_mul_cancel φ := ext <| symm_apply_apply φ

@[simp, grind =] theorem one_apply (x : A) : (1 : A ≃ₙₐ[R] A) x = x := rfl

@[simp, grind =] theorem mul_apply (φ ψ : A ≃ₙₐ[R] A) (x : A) : (φ * ψ) x = φ (ψ x) := rfl

@[simp, grind =] theorem inv_apply (φ : A ≃ₙₐ[R] A) (x : A) : (φ⁻¹) x = φ.symm x := rfl

@[simp, grind =] theorem coe_one : ⇑(1 : A ≃ₙₐ[R] A) = id := rfl

@[simp, grind =] theorem coe_mul (φ ψ : A ≃ₙₐ[R] A) : ⇑(φ * ψ) = φ ∘ ψ := rfl

@[simp, grind =] theorem coe_inv (φ : A ≃ₙₐ[R] A) : ⇑(φ⁻¹) = ⇑φ.symm := rfl

/-- Conjugation by `e : A ≃ₙₐ[R] B` induces a group isomorphism
`(A ≃ₙₐ[R] A) ≃* (B ≃ₙₐ[R] B)`. -/
def autCongr (e : A ≃ₙₐ[R] B) : (A ≃ₙₐ[R] A) ≃* (B ≃ₙₐ[R] B) where
  toFun ψ := e.symm.trans (ψ.trans e); invFun χ := e.trans (χ.trans e.symm)
  left_inv ψ := by ext a; simp [trans_apply]
  right_inv χ := by ext b; simp [trans_apply]
  map_mul' ψ χ := by ext b; simp [trans_apply]

@[simp, grind =] theorem autCongr_apply (e : A ≃ₙₐ[R] B) (ψ : A ≃ₙₐ[R] A) :
    autCongr e ψ = e.symm.trans (ψ.trans e) := rfl

@[simp, grind =] theorem autCongr_symm_apply (e : A ≃ₙₐ[R] B) (χ : B ≃ₙₐ[R] B) :
    (autCongr e).symm χ = e.trans (χ.trans e.symm) := rfl

@[simp] theorem autCongr_refl :
    autCongr (NonUnitalAlgEquiv.refl R A) = MulEquiv.refl (A ≃ₙₐ[R] A) := by ext ψ a; rfl

end Aut
end NonUnitalAlgEquiv

/-! ### 2. General non-associative algebra substructures and series -/

namespace NonAssocAlgebra

section Annihilator
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The two-sided annihilator `{x : A | ∀ y : A, x * y = 0 ∧ y * x = 0}` as an `R`-submodule. -/
def annihilator : Submodule R A where
  carrier := {x | ∀ y : A, x * y = 0 ∧ y * x = 0}
  add_mem' {a b} ha hb y :=
    ⟨by rw [add_mul, (ha y).1, (hb y).1, add_zero], by rw [mul_add, (ha y).2, (hb y).2, add_zero]⟩
  zero_mem' y := ⟨zero_mul y, mul_zero y⟩
  smul_mem' r {x} hx y :=
    ⟨by rw [smul_mul_assoc, (hx y).1, smul_zero], by rw [mul_smul_comm, (hx y).2, smul_zero]⟩

theorem annihilator_def :
    (annihilator R A : Set A) = {x : A | ∀ y : A, x * y = 0 ∧ y * x = 0} := rfl

/-- A non-associative `R`-algebra `A` is non-degenerate if its two-sided annihilator is `⊥`. -/
def IsNonDegenerate : Prop := annihilator R A = ⊥

theorem isNonDegenerate_def : IsNonDegenerate R A = (annihilator R A = ⊥) := rfl

@[simp, grind =] theorem isNonDegenerate_iff : IsNonDegenerate R A ↔ annihilator R A = ⊥ := Iff.rfl

/-- The upper annihilating series: `Ann₀(A) = ⊥` and
`Ann_{k+1}(A) = {x | ∀ y, x * y ∈ Ann_k(A) ∧ y * x ∈ Ann_k(A)}`. -/
def upperAnnihilatingSeries : ℕ → Submodule R A
  | 0 => ⊥
  | k + 1 =>
    { carrier := {x | ∀ y : A, x * y ∈ upperAnnihilatingSeries k ∧
        y * x ∈ upperAnnihilatingSeries k}
      add_mem' := fun {a b} ha hb y ↦
        ⟨by rw [add_mul]; exact (upperAnnihilatingSeries k).add_mem (ha y).1 (hb y).1,
          by rw [mul_add]; exact (upperAnnihilatingSeries k).add_mem (ha y).2 (hb y).2⟩
      zero_mem' := fun y ↦ ⟨by rw [zero_mul]; exact (upperAnnihilatingSeries k).zero_mem,
        by rw [mul_zero]; exact (upperAnnihilatingSeries k).zero_mem⟩
      smul_mem' := fun r {x} hx y ↦
        ⟨by rw [smul_mul_assoc]; exact (upperAnnihilatingSeries k).smul_mem r (hx y).1,
          by rw [mul_smul_comm]; exact (upperAnnihilatingSeries k).smul_mem r (hx y).2⟩ }

@[simp, grind =] theorem upperAnnihilatingSeries_zero :
    upperAnnihilatingSeries R A 0 = ⊥ := rfl

variable {R A} in
@[simp, grind =] theorem mem_annihilator_iff {x : A} :
    x ∈ annihilator R A ↔ ∀ y : A, x * y = 0 ∧ y * x = 0 := Iff.rfl

variable {R A} in
@[simp, grind =] theorem mem_upperAnnihilatingSeries_succ_iff (k : ℕ) (x : A) :
    x ∈ upperAnnihilatingSeries R A (k + 1) ↔
      ∀ y : A, x * y ∈ upperAnnihilatingSeries R A k ∧ y * x ∈ upperAnnihilatingSeries R A k :=
  Iff.rfl

@[simp, grind =] theorem upperAnnihilatingSeries_one :
    upperAnnihilatingSeries R A 1 = annihilator R A := by
  ext x; simp only [mem_upperAnnihilatingSeries_succ_iff, upperAnnihilatingSeries_zero,
    Submodule.mem_bot, mem_annihilator_iff]
end Annihilator

section MulSubmoduleAndSeries
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

variable {A} in
/-- The product submodule `I * J` spanned by `{x * y | x ∈ I, y ∈ J}`. -/
def mulSubmodule (I J : Submodule R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ x ∈ I, ∃ y ∈ J, z = x * y}

variable {R A} in
theorem mulSubmodule_def (I J : Submodule R A) :
    mulSubmodule R I J = Submodule.span R {z : A | ∃ x ∈ I, ∃ y ∈ J, z = x * y} := rfl

variable {R A} in
theorem mul_mem_mulSubmodule {I J : Submodule R A} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ mulSubmodule R I J := Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

variable {R A} in
@[gcongr, mono] theorem mulSubmodule_mono {I₁ I₂ J₁ J₂ : Submodule R A} (hI : I₁ ≤ I₂)
    (hJ : J₁ ≤ J₂) : mulSubmodule R I₁ J₁ ≤ mulSubmodule R I₂ J₂ :=
  Submodule.span_mono fun _ ⟨x, hx, y, hy, hz⟩ ↦ ⟨x, hI hx, y, hJ hy, hz⟩

variable {R A} in
theorem mulSubmodule_le_iff {I J K : Submodule R A} :
    mulSubmodule R I J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K := by
  rw [mulSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩, fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩

/-- The square submodule `A² = mulSubmodule R ⊤ ⊤` spanned by all products `x * y`. -/
def squareSubmodule : Submodule R A := mulSubmodule R ⊤ ⊤

theorem squareSubmodule_def : squareSubmodule R A = mulSubmodule R (⊤ : Submodule R A) ⊤ := rfl

variable {R A} in
theorem mul_mem_squareSubmodule (x y : A) : x * y ∈ squareSubmodule R A :=
  mul_mem_mulSubmodule (I := ⊤) (J := ⊤) Submodule.mem_top Submodule.mem_top

/-- A non-associative `R`-algebra `A` is perfect (idempotent) if `A² = A`. -/
def IsPerfect : Prop := squareSubmodule R A = ⊤

theorem isPerfect_def : IsPerfect R A = (squareSubmodule R A = ⊤) := rfl

@[simp, grind =] theorem isPerfect_iff : IsPerfect R A ↔ squareSubmodule R A = ⊤ := Iff.rfl

/-- The lower powers: `A^1 = A` and `A^k = ∑_{1 ≤ i < k} A^i A^{k - i}` for `k ≥ 2`
(with `lowerPower R A 0 = ⊤`). -/
def lowerPower : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 =>
      ⨆ (i : Fin (k + 1)), mulSubmodule R (lowerPower (i.val + 1)) (lowerPower (k + 1 - i.val))
termination_by n => n
decreasing_by all_goals omega

@[simp, grind =] theorem lowerPower_one : lowerPower R A 1 = ⊤ := by rw [lowerPower]

@[simp, grind =] theorem lowerPower_two : lowerPower R A 2 = squareSubmodule R A := by
  rw [lowerPower]
  simp only [Nat.reduceAdd, iSup_unique, Fin.val_eq_zero, zero_add, Nat.sub_zero,
    lowerPower_one, squareSubmodule_def]

/-- For `k ≥ 2`, `lowerPower R A k = ⨆ i ∈ Finset.Ico 1 k, A^i * A^{k - i}`. -/
theorem lowerPower_eq_iSup {k : ℕ} (hk : 2 ≤ k) :
    lowerPower R A k =
      ⨆ i ∈ Finset.Ico 1 k, mulSubmodule R (lowerPower R A i) (lowerPower R A (k - i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [lowerPower]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
  · have hi : i.val + 1 ∈ Finset.Ico 1 (m + 2) := by simp only [Finset.mem_Ico]; omega
    rw [show m + 1 - i.val = m + 2 - (i.val + 1) by omega]
    exact le_iSup₂ (f := fun j _ ↦
      mulSubmodule R (lowerPower R A j) (lowerPower R A (m + 2 - j))) (i.val + 1) hi
  · simp only [Finset.mem_Ico] at hj
    let idx : Fin (m + 1) := ⟨j - 1, by omega⟩
    rw [show m + 2 - j = m + 1 - idx.val by simp [idx]; omega,
      show j = idx.val + 1 by simp [idx]; omega]
    exact le_iSup (fun i : Fin (m + 1) ↦
      mulSubmodule R (lowerPower R A (i.val + 1)) (lowerPower R A (m + 1 - i.val))) idx

variable {R A} in
theorem mul_mem_lowerPower {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x y : A} (hx : x ∈ lowerPower R A i) (hy : y ∈ lowerPower R A j) :
    x * y ∈ lowerPower R A (i + j) := by
  rw [lowerPower_eq_iSup R A (by omega)]
  have hiMem : i ∈ Finset.Ico 1 (i + j) := by simp only [Finset.mem_Ico]; omega
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiMem ?_)
  rw [Nat.add_sub_cancel_left]; exact mul_mem_mulSubmodule hx hy

private theorem lowerPower_succ_le (n : ℕ) (hn : 1 ≤ n) :
    lowerPower R A (n + 1) ≤ lowerPower R A n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · omega
    · simp [lowerPower_one]
    · rw [lowerPower_eq_iSup R A (by omega), lowerPower_eq_iSup R A (by omega)]
      refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      by_cases hi1 : i = 1
      · subst hi1; rw [show n + 2 + 1 - 1 = n + 2 by omega]
        have hmem : 1 ∈ Finset.Ico 1 (n + 2) := by simp only [Finset.mem_Ico]; omega
        refine le_trans (mulSubmodule_mono le_rfl (ih (n + 1) (by omega) (by omega))) ?_
        rw [show n + 1 = n + 2 - 1 by omega]
        exact le_iSup₂ (f := fun j _ ↦
          mulSubmodule R (lowerPower R A j) (lowerPower R A (n + 2 - j))) 1 hmem
      · have hstep : lowerPower R A i ≤ lowerPower R A (i - 1) := by
          have := ih (i - 1) (by omega) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
        have hmem : i - 1 ∈ Finset.Ico 1 (n + 2) := by simp only [Finset.mem_Ico]; omega
        refine le_trans (mulSubmodule_mono hstep le_rfl) ?_
        rw [show n + 2 + 1 - i = n + 2 - (i - 1) by omega]
        exact le_iSup₂ (f := fun j _ ↦
          mulSubmodule R (lowerPower R A j) (lowerPower R A (n + 2 - j))) (i - 1) hmem

/-- Lower powers form a descending chain for indices `≥ 1`. -/
theorem lowerPower_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    lowerPower R A n ≤ lowerPower R A m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (lowerPower_succ_le R A (m + d) (by omega)) ih

/-- Every lower power `lowerPower R A k` is a two-sided ideal submodule of `A`. -/
theorem isTwoSidedIdealSubmodule_lowerPower (k : ℕ) :
    IsTwoSidedIdealSubmodule R (lowerPower R A k) := by
  rcases k with _ | k
  · simp [lowerPower]
  · refine ⟨fun a x hx ↦ lowerPower_antitone R A (by omega) (by omega)
        (mul_mem_lowerPower (i := 1) (j := k + 1) (by omega) (by omega) (by simp) hx),
      fun x hx a ↦ lowerPower_antitone R A (by omega) (by omega)
        (mul_mem_lowerPower (i := k + 1) (j := 1) (by omega) (by omega) hx (by simp))⟩

/-- A non-associative `R`-algebra `A` is nilpotent if `A^k = ⊥` for some `k ≥ 1`. -/
def IsNilpotent : Prop := ∃ k ≥ 1, lowerPower R A k = ⊥

theorem isNilpotent_def : IsNilpotent R A = (∃ k ≥ 1, lowerPower R A k = ⊥) := rfl

@[simp, grind =] theorem isNilpotent_iff : IsNilpotent R A ↔ ∃ k ≥ 1, lowerPower R A k = ⊥ :=
  Iff.rfl

/-- `A` is nilpotent of index `k` (`k > 1`) if `A^k = ⊥` and `A^{k - 1} ≠ ⊥`. -/
def IsNilpotentOfIndex (k : ℕ) : Prop :=
  1 < k ∧ lowerPower R A k = ⊥ ∧ lowerPower R A (k - 1) ≠ ⊥

theorem isNilpotentOfIndex_def (k : ℕ) :
    IsNilpotentOfIndex R A k = (1 < k ∧ lowerPower R A k = ⊥ ∧ lowerPower R A (k - 1) ≠ ⊥) := rfl

@[simp, grind =] theorem isNilpotentOfIndex_iff (k : ℕ) :
    IsNilpotentOfIndex R A k ↔ 1 < k ∧ lowerPower R A k = ⊥ ∧ lowerPower R A (k - 1) ≠ ⊥ := Iff.rfl

/-- Right powers: `A^{⟨1⟩} = A` and `A^{⟨k+1⟩} = A^{⟨k⟩} A` (with `rightPower R A 0 = ⊤`). -/
def rightPower : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => mulSubmodule R (rightPower (k + 1)) ⊤

@[simp, grind =] theorem rightPower_one : rightPower R A 1 = ⊤ := rfl

@[simp, grind =] theorem rightPower_succ {k : ℕ} (hk : 1 ≤ k) :
    rightPower R A (k + 1) = mulSubmodule R (rightPower R A k) ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Right powers are contained in the corresponding lower powers for all `k ≥ 1`. -/
theorem rightPower_le_lowerPower {k : ℕ} (hk : 1 ≤ k) :
    rightPower R A k ≤ lowerPower R A k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rightPower_succ R A (by omega), mulSubmodule_le_iff]
    exact fun x hx y _ ↦ mul_mem_lowerPower (by omega) (by omega) (ih hx) (by simp)

/-- A non-associative `R`-algebra `A` is right-nilpotent if `A^{⟨k⟩} = ⊥` for some `k ≥ 1`. -/
def IsRightNilpotent : Prop := ∃ k ≥ 1, rightPower R A k = ⊥

theorem isRightNilpotent_def : IsRightNilpotent R A = (∃ k ≥ 1, rightPower R A k = ⊥) := rfl

@[simp, grind =] theorem isRightNilpotent_iff :
    IsRightNilpotent R A ↔ ∃ k ≥ 1, rightPower R A k = ⊥ := Iff.rfl

variable {R A} in
/-- Every nilpotent non-associative algebra is right-nilpotent. -/
theorem IsNilpotent.isRightNilpotent (h : IsNilpotent R A) : IsRightNilpotent R A := by
  rcases h with ⟨k, hk, hbot⟩
  exact ⟨k, hk, le_bot_iff.mp (hbot ▸ rightPower_le_lowerPower R A hk)⟩

/-- The derived series: `A^{(0)} = A`, `A^{(m+1)} = (A^{(m)})²`. -/
def derivedSeries : ℕ → Submodule R A
  | 0 => ⊤
  | m + 1 => mulSubmodule R (derivedSeries m) (derivedSeries m)

@[simp, grind =] theorem derivedSeries_zero : derivedSeries R A 0 = ⊤ := rfl

@[simp, grind =] theorem derivedSeries_succ (m : ℕ) :
    derivedSeries R A (m + 1) = mulSubmodule R (derivedSeries R A m) (derivedSeries R A m) := rfl

@[grind =] theorem derivedSeries_one : derivedSeries R A 1 = squareSubmodule R A := rfl

/-- A non-associative `R`-algebra `A` is solvable if `A^{(m)} = ⊥` for some `m : ℕ`. -/
def IsSolvable : Prop := ∃ m : ℕ, derivedSeries R A m = ⊥

theorem isSolvable_def : IsSolvable R A = (∃ m : ℕ, derivedSeries R A m = ⊥) := rfl

@[simp, grind =] theorem isSolvable_iff : IsSolvable R A ↔ ∃ m : ℕ, derivedSeries R A m = ⊥ :=
  Iff.rfl

variable {R A} in
/-- An algebra admitting a nonzero idempotent cannot be solvable. -/
theorem not_isSolvable_of_isNonzeroIdempotent {u : A} (hu : IsNonzeroIdempotent u) :
    ¬ IsSolvable R A := by
  have hmem : ∀ m : ℕ, u ∈ derivedSeries R A m := fun m ↦ by
    induction m with
    | zero => exact Submodule.mem_top
    | succ m ih => rw [derivedSeries_succ, ← hu.2]; exact mul_mem_mulSubmodule ih ih
  rintro ⟨m, hm⟩; exact hu.1 ((Submodule.mem_bot R).mp (hm ▸ hmem m))

end MulSubmoduleAndSeries

section SeriesTransport
variable {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
  [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]

/-- Product submodules transport functorially along a non-unital algebra equivalence. -/
theorem mulSubmodule_map (e : A ≃ₙₐ[R] B) (I J : Submodule R A) :
    (mulSubmodule R I J).map (toLinearEquiv e).toLinearMap =
      mulSubmodule R (I.map (toLinearEquiv e).toLinearMap)
        (J.map (toLinearEquiv e).toLinearMap) := by
  rw [mulSubmodule_def, mulSubmodule_def, Submodule.map_span]; congr 1; ext b
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    toLinearEquiv_apply]
  exact ⟨fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
      ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, h ▸ map_mul e x y⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
      ⟨x * y, ⟨x, hx, y, hy, rfl⟩, h ▸ map_mul e x y⟩⟩

/-- The square submodule transports along a non-unital algebra equivalence. -/
theorem squareSubmodule_map (e : A ≃ₙₐ[R] B) :
    (squareSubmodule R A).map (toLinearEquiv e).toLinearMap = squareSubmodule R B := by
  rw [squareSubmodule_def, squareSubmodule_def, mulSubmodule_map, Submodule.map_top,
    LinearEquiv.range]

/-- Perfection is invariant under non-unital algebra equivalence. -/
theorem isPerfect_congr (e : A ≃ₙₐ[R] B) : IsPerfect R A ↔ IsPerfect R B := by
  rw [isPerfect_iff, isPerfect_iff, ← squareSubmodule_map e, Submodule.map_eq_top_iff]

/-- Lower powers transport functorially along a non-unital algebra equivalence. -/
theorem lowerPower_map (e : A ≃ₙₐ[R] B) (k : ℕ) :
    (lowerPower R A k).map (toLinearEquiv e).toLinearMap = lowerPower R B k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [lowerPower, LinearEquiv.range]
    · simp [lowerPower_one, LinearEquiv.range]
    · rw [lowerPower_eq_iSup R A (by omega), lowerPower_eq_iSup R B (by omega),
        Submodule.map_iSup]
      refine iSup_congr fun i ↦ ?_; rw [Submodule.map_iSup]
      refine iSup_congr fun hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      rw [mulSubmodule_map, ih i (by omega), ih (k + 2 - i) (by omega)]

/-- Nilpotency is invariant under non-unital algebra equivalence. -/
theorem isNilpotent_congr (e : A ≃ₙₐ[R] B) : IsNilpotent R A ↔ IsNilpotent R B := by
  simp only [isNilpotent_iff]
  exact ⟨fun ⟨k, hk, hbot⟩ ↦ ⟨k, hk, by rw [← lowerPower_map e k, hbot, Submodule.map_bot]⟩,
    fun ⟨k, hk, hbot⟩ ↦
      ⟨k, hk, by rw [← Submodule.map_eq_bot_iff (e := toLinearEquiv e), lowerPower_map e k, hbot]⟩⟩

/-- Derived series terms transport functorially along a non-unital algebra equivalence. -/
theorem derivedSeries_map (e : A ≃ₙₐ[R] B) (m : ℕ) :
    (derivedSeries R A m).map (toLinearEquiv e).toLinearMap = derivedSeries R B m := by
  induction m with
  | zero => simp [derivedSeries_zero, LinearEquiv.range]
  | succ m ih => rw [derivedSeries_succ, derivedSeries_succ, mulSubmodule_map, ih]

/-- Solvability is invariant under non-unital algebra equivalence. -/
theorem isSolvable_congr (e : A ≃ₙₐ[R] B) : IsSolvable R A ↔ IsSolvable R B := by
  simp only [isSolvable_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by rw [← derivedSeries_map e m, hm, Submodule.map_bot]⟩,
    fun ⟨m, hm⟩ ↦
      ⟨m, by rw [← Submodule.map_eq_bot_iff (e := toLinearEquiv e), derivedSeries_map e m, hm]⟩⟩
end SeriesTransport

section AnnihilatorTransport
variable {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
  [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
  [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B]

/-- The annihilator transports functorially along a non-unital algebra equivalence. -/
theorem annihilator_map (e : A ≃ₙₐ[R] B) :
    (annihilator R A).map (toLinearEquiv e).toLinearMap = annihilator R B := by
  ext b
  simp only [Submodule.mem_map, mem_annihilator_iff, LinearEquiv.coe_toLinearMap,
      toLinearEquiv_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩ y; obtain ⟨x, rfl⟩ := e.surjective y
    simp only [NonUnitalAlgEquiv.coe_toRingEquiv]
    exact ⟨by rw [← map_mul e, (ha x).1, map_zero], by rw [← map_mul e, (ha x).2, map_zero]⟩
  · intro hb; refine ⟨e.symm b, fun x ↦ ?_, e.apply_symm_apply b⟩; have h := hb (e x)
    exact ⟨e.injective (by simp only [NonUnitalAlgEquiv.coe_toRingEquiv, map_mul e,
        e.apply_symm_apply, h.1, map_zero]),
      e.injective (by simp only [NonUnitalAlgEquiv.coe_toRingEquiv, map_mul e,
        e.apply_symm_apply, h.2, map_zero])⟩

/-- Non-degeneracy is invariant under non-unital algebra equivalence. -/
theorem isNonDegenerate_congr (e : A ≃ₙₐ[R] B) : IsNonDegenerate R A ↔ IsNonDegenerate R B := by
  rw [isNonDegenerate_iff, isNonDegenerate_iff, ← annihilator_map e, Submodule.map_eq_bot_iff]

/-- The upper annihilating series transports along a non-unital algebra equivalence. -/
theorem upperAnnihilatingSeries_map (e : A ≃ₙₐ[R] B) (k : ℕ) :
    (upperAnnihilatingSeries R A k).map (toLinearEquiv e).toLinearMap =
      upperAnnihilatingSeries R B k := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext b
    simp only [Submodule.mem_map, mem_upperAnnihilatingSeries_succ_iff, LinearEquiv.coe_toLinearMap,
      toLinearEquiv_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩ y; obtain ⟨x, rfl⟩ := e.surjective y
      simp only [NonUnitalAlgEquiv.coe_toRingEquiv]; rw [← ih, ← map_mul e, ← map_mul e]
      exact ⟨Submodule.mem_map.mpr ⟨a * x, (ha x).1, rfl⟩,
        Submodule.mem_map.mpr ⟨x * a, (ha x).2, rfl⟩⟩
    · intro hb; refine ⟨e.symm b, fun x ↦ ?_, e.apply_symm_apply b⟩
      have h := hb (e x); rw [← ih] at h
      rcases Submodule.mem_map.mp h.1 with ⟨u, hu, huEq⟩
      rcases Submodule.mem_map.mp h.2 with ⟨v, hv, hvEq⟩
      exact ⟨(e.injective <| by simpa [map_mul, e.apply_symm_apply] using huEq :
          u = e.symm b * x) ▸ hu,
        (e.injective <| by simpa [map_mul, e.apply_symm_apply] using hvEq :
          v = x * e.symm b) ▸ hv⟩
end AnnihilatorTransport

/-! ### Principal powers, plenary powers, and idempotents -/

section ElementPowers
/-- Principal right-associated powers `x^1 = x`, `x^{n+1} = x^n * x`
(with `principalPow x 0 = x`). -/
def principalPow {A : Type*} [Mul A] (x : A) : ℕ → A
  | 0 => x | 1 => x | n + 2 => principalPow x (n + 1) * x

@[simp, grind =] theorem principalPow_one {A : Type*} [Mul A] (x : A) : principalPow x 1 = x := rfl

@[simp, grind =] theorem principalPow_succ {A : Type*} [Mul A] (x : A) {n : ℕ} (hn : 1 ≤ n) :
    principalPow x (n + 1) = principalPow x n * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Plenary (iterated-square) powers `x^{[1]} = x`, `x^{[n+1]} = x^{[n]} * x^{[n]}`
(with `plenaryPow x 0 = x`). -/
def plenaryPow {A : Type*} [Mul A] (x : A) : ℕ → A
  | 0 => x | 1 => x | n + 2 => plenaryPow x (n + 1) * plenaryPow x (n + 1)

@[simp, grind =] theorem plenaryPow_one {A : Type*} [Mul A] (x : A) : plenaryPow x 1 = x := rfl

@[simp, grind =] theorem plenaryPow_succ {A : Type*} [Mul A] (x : A) {n : ℕ} (hn : 1 ≤ n) :
    plenaryPow x (n + 1) = plenaryPow x n * plenaryPow x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

theorem plenaryPow_three {A : Type*} [Mul A] (x : A) : plenaryPow x 3 = (x * x) * (x * x) := rfl

/-- A magma with zero is principal-nil if every element satisfies `x^k = 0` for some `k ≥ 1`. -/
def IsPrincipalNil (A : Type*) [Mul A] [Zero A] : Prop := ∀ x : A, ∃ k ≥ 1, principalPow x k = 0

theorem isPrincipalNil_def (A : Type*) [Mul A] [Zero A] :
    IsPrincipalNil A = (∀ x : A, ∃ k ≥ 1, principalPow x k = 0) := rfl

@[simp, grind =] theorem isPrincipalNil_iff (A : Type*) [Mul A] [Zero A] :
    IsPrincipalNil A ↔ ∀ x : A, ∃ k ≥ 1, principalPow x k = 0 := Iff.rfl

/-- A magma with zero is plenary-nil if every element satisfies `x^{[m]} = 0` for some `m ≥ 1`. -/
def IsPlenaryNil (A : Type*) [Mul A] [Zero A] : Prop := ∀ x : A, ∃ m ≥ 1, plenaryPow x m = 0

theorem isPlenaryNil_def (A : Type*) [Mul A] [Zero A] :
    IsPlenaryNil A = (∀ x : A, ∃ m ≥ 1, plenaryPow x m = 0) := rfl

@[simp, grind =] theorem isPlenaryNil_iff (A : Type*) [Mul A] [Zero A] :
    IsPlenaryNil A ↔ ∀ x : A, ∃ m ≥ 1, plenaryPow x m = 0 := Iff.rfl

/-- Every principal power `principalPow x k` lies in `rightPower R A k`. -/
theorem principalPow_mem_rightPower {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] (x : A) {k : ℕ} (hk : 1 ≤ k) : principalPow x k ∈ rightPower R A k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [principalPow_succ x (by omega), rightPower_succ R A (by omega)]
    exact mul_mem_mulSubmodule ih Submodule.mem_top

/-- Every right-nilpotent algebra is principal-nil. -/
theorem IsRightNilpotent.isPrincipalNil {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (h : IsRightNilpotent R A) : IsPrincipalNil A := by
  rcases h with ⟨k, hk, hbot⟩
  exact fun x ↦ ⟨k, hk, (Submodule.mem_bot R).mp (hbot ▸ principalPow_mem_rightPower (R := R) x hk)⟩
end ElementPowers

section Idempotents
/-- The set of all idempotents `{x : A | x * x = x}` of a magma `A`. -/
def idempotents (A : Type*) [Mul A] : Set A := {x | x * x = x}

theorem idempotents_def (A : Type*) [Mul A] : idempotents A = {x : A | x * x = x} := rfl

@[simp, grind =] theorem mem_idempotents_iff {A : Type*} [Mul A] {x : A} :
    x ∈ idempotents A ↔ x * x = x := Iff.rfl

theorem zero_mem_idempotents {A : Type*} [MulZeroClass A] : (0 : A) ∈ idempotents A :=
  zero_mul 0

/-- The set of all idempotents is obtained by inserting `0` into `nonzeroIdempotents A`. -/
theorem idempotents_eq_insert_zero_nonzeroIdempotents (A : Type*) [MulZeroClass A] :
    idempotents A = insert 0 (nonzeroIdempotents A) := by
  ext x; simp only [mem_idempotents_iff, Set.mem_insert_iff, mem_nonzeroIdempotents_iff,
    isNonzeroIdempotent_iff]
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx]

/-- Transport of idempotents along a non-unital algebra equivalence. -/
def idempotentsEquiv {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) :
    idempotents A ≃ idempotents B :=
  Equiv.subtypeEquiv e.toEquiv fun x ↦ by
    change x * x = x ↔ e x * e x = e x; rw [← map_mul e, EmbeddingLike.apply_eq_iff_eq]

@[simp, grind =] theorem idempotentsEquiv_apply {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) (x : idempotents A) :
    (idempotentsEquiv e x : B) = e x.val := rfl

@[simp, grind =] theorem idempotentsEquiv_symm_apply {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) (y : idempotents B) :
    ((idempotentsEquiv e).symm y : A) = e.symm y.val := rfl
end Idempotents
end NonAssocAlgebra

/-! ### 3. Evolution algebras and canonical matrix / digraph models -/

namespace EvolutionAlgebra

section NaturalBasis
variable {ι R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- A basis `b` of `A` over `R` is a natural basis if distinct basis vectors multiply to `0`. -/
def IsNaturalBasis (b : Module.Basis ι R A) : Prop := ∀ i j : ι, i ≠ j → b i * b j = 0

theorem isNaturalBasis_def (b : Module.Basis ι R A) :
    IsNaturalBasis b = (∀ i j : ι, i ≠ j → b i * b j = 0) := rfl

@[simp, grind =] theorem isNaturalBasis_iff (b : Module.Basis ι R A) :
    IsNaturalBasis b ↔ ∀ i j : ι, i ≠ j → b i * b j = 0 := Iff.rfl

/-- Multiplication of arbitrary elements in terms of coordinates along a natural basis. -/
theorem IsNaturalBasis.mul_eq_sum_repr [IsScalarTower R A A] [SMulCommClass R A A]
    {b : Module.Basis ι R A} (hb : IsNaturalBasis b) (x y : A) :
    x * y = ∑ i ∈ (b.repr x).support, (b.repr x i * b.repr y i) • (b i * b i) := by
  have hx : x = ∑ i ∈ (b.repr x).support, b.repr x i • b i := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr x).symm
  have hy : y = ∑ j ∈ (b.repr y).support, b.repr y j • b j := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr y).symm
  conv_lhs => rw [hx, hy]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  by_cases hi : i ∈ (b.repr y).support
  · rw [Finset.sum_eq_single i]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    · intro j _ hji; rw [smul_mul_assoc, mul_smul_comm, hb i j hji.symm, smul_zero, smul_zero]
    · intro hni; exact (hni hi).elim
  · rw [show b.repr y i = 0 by simpa [Finsupp.mem_support_iff] using hi, mul_zero, zero_smul]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [smul_mul_assoc, mul_smul_comm, hb i j (fun h ↦ hi (h ▸ hj)), smul_zero, smul_zero]

/-- Any algebra admitting a natural basis is commutative. -/
theorem IsNaturalBasis.comm [IsScalarTower R A A] [SMulCommClass R A A]
    {b : Module.Basis ι R A} (hb : IsNaturalBasis b) (x y : A) : x * y = y * x := by
  classical
  have hxy : x * y = ∑ i ∈ (b.repr x).support ∪ (b.repr y).support,
      (b.repr x i * b.repr y i) • (b i * b i) := by
    rw [hb.mul_eq_sum_repr]; refine Finset.sum_subset Finset.subset_union_left fun i _ hni ↦ ?_
    simp [show b.repr x i = 0 by simpa [Finsupp.mem_support_iff] using hni]
  have hyx : y * x = ∑ i ∈ (b.repr x).support ∪ (b.repr y).support,
      (b.repr y i * b.repr x i) • (b i * b i) := by
    rw [hb.mul_eq_sum_repr]; refine Finset.sum_subset Finset.subset_union_right fun i _ hni ↦ ?_
    simp [show b.repr y i = 0 by simpa [Finsupp.mem_support_iff] using hni]
  rw [hxy, hyx]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- A natural basis transports along a non-unital algebra equivalence. -/
theorem IsNaturalBasis.map {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    {b : Module.Basis ι R A} (hb : IsNaturalBasis b) (e : A ≃ₙₐ[R] B) :
    IsNaturalBasis (b.map (NonAssocAlgebra.toLinearEquiv e)) := fun i j hij ↦ by
  simp only [Module.Basis.map_apply, NonAssocAlgebra.toLinearEquiv_apply, ← map_mul e,
    hb i j hij, map_zero]

variable (R A) in
/-- An `R`-algebra `A` is an evolution algebra if it admits a natural basis. -/
def IsEvolutionAlgebra : Prop := ∃ (s : Set A) (b : Module.Basis s R A), IsNaturalBasis b

theorem isEvolutionAlgebra_def :
    IsEvolutionAlgebra R A = ∃ (s : Set A) (b : Module.Basis s R A), IsNaturalBasis b := rfl

/-- Any natural basis indexed by an arbitrary type `ι` witnesses `IsEvolutionAlgebra R A`. -/
theorem IsEvolutionAlgebra.of_basis {ι : Type*} (b : Module.Basis ι R A) (hb : IsNaturalBasis b) :
    IsEvolutionAlgebra R A := by
  by_cases hR : Nontrivial R
  · refine ⟨Set.range b, b.reindex (Equiv.ofInjective b b.injective), fun i j hij ↦ ?_⟩
    simp only [Module.Basis.reindex_apply]
    exact hb _ _ fun heq ↦ hij ((Equiv.ofInjective b b.injective).symm.injective heq)
  · rw [not_nontrivial_iff_subsingleton] at hR
    have : Subsingleton A := Module.subsingleton R A
    exact ⟨∅, Module.Basis.empty A, fun i ↦ i.property.elim⟩

/-- An `R`-algebra is an evolution algebra iff it admits a natural basis indexed by a subset of
`A`. -/
theorem isEvolutionAlgebra_iff_exists_basis :
    IsEvolutionAlgebra R A ↔ ∃ (s : Set A) (b : Module.Basis s R A), IsNaturalBasis b := Iff.rfl

/-- Being an evolution algebra is invariant under non-unital algebra equivalence. -/
theorem isEvolutionAlgebra_congr {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    (e : A ≃ₙₐ[R] B) : IsEvolutionAlgebra R A ↔ IsEvolutionAlgebra R B :=
  ⟨fun ⟨_, _, hb⟩ ↦ IsEvolutionAlgebra.of_basis _ (hb.map e),
    fun ⟨_, _, hb⟩ ↦ IsEvolutionAlgebra.of_basis _ (hb.map e.symm)⟩
end NaturalBasis

/-! ### Canonical matrix model `EvolutionAlgebra.OfMatrix` -/

section OfMatrix
variable {ι R : Type*}

/-- The evolution algebra attached to `ω : Matrix ι ι R`, carried by `ι → R` with
multiplication `(x * y) j = ∑ i, ω i j * (x i * y i)`. -/
def OfMatrix (_ω : Matrix ι ι R) : Type _ := ι → R

/-- Pointwise additive commutative monoid structure on `OfMatrix ω`. -/
instance instAddCommMonoidOfMatrix [AddCommMonoid R] (ω : Matrix ι ι R) :
    AddCommMonoid (OfMatrix ω) := inferInstanceAs (AddCommMonoid (ι → R))

/-- Pointwise additive commutative group structure on `OfMatrix ω`. -/
instance instAddCommGroupOfMatrix [AddCommGroup R] (ω : Matrix ι ι R) :
    AddCommGroup (OfMatrix ω) := inferInstanceAs (AddCommGroup (ι → R))

/-- Coordinatewise `R`-module structure on `OfMatrix ω`. -/
instance instModuleOfMatrix [Semiring R] (ω : Matrix ι ι R) : Module R (OfMatrix ω) :=
  inferInstanceAs (Module R (ι → R))

/-- The canonical `R`-linear equivalence identifying `OfMatrix ω` with `ι → R`. -/
def ofMatrixEquiv [Semiring R] (ω : Matrix ι ι R) : OfMatrix ω ≃ₗ[R] (ι → R) :=
  LinearEquiv.refl R (ι → R)

@[simp, grind =] theorem ofMatrixEquiv_apply [Semiring R] (ω : Matrix ι ι R) (x : OfMatrix ω) :
    ofMatrixEquiv ω x = x := rfl

@[simp, grind =] theorem ofMatrixEquiv_symm_apply [Semiring R] (ω : Matrix ι ι R) (x : ι → R) :
    (ofMatrixEquiv ω).symm x = x := rfl

theorem ofMatrix_zero_apply [AddCommMonoid R] (ω : Matrix ι ι R) (i : ι) :
    (0 : OfMatrix ω) i = 0 := rfl

theorem ofMatrix_add_apply [AddCommMonoid R] (ω : Matrix ι ι R) (x y : OfMatrix ω) (i : ι) :
    (x + y) i = x i + y i := rfl

theorem ofMatrix_sub_apply [AddCommGroup R] (ω : Matrix ι ι R) (x y : OfMatrix ω) (i : ι) :
    (x - y) i = x i - y i := rfl

theorem ofMatrix_neg_apply [AddCommGroup R] (ω : Matrix ι ι R) (x : OfMatrix ω) (i : ι) :
    (-x) i = -x i := rfl

theorem ofMatrix_smul_apply [Semiring R] (ω : Matrix ι ι R) (r : R) (x : OfMatrix ω) (i : ι) :
    (r • x) i = r * x i := rfl

theorem ofMatrix_sum_apply {α : Type*} [AddCommMonoid R] (ω : Matrix ι ι R)
    (s : Finset α) (f : α → OfMatrix ω) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := Finset.sum_apply i s f

/-- Evolution multiplication `(x * y) j = ∑ i, ω i j * (x i * y i)` on `OfMatrix ω`. -/
instance instMulOfMatrix [Fintype ι] [CommSemiring R] (ω : Matrix ι ι R) : Mul (OfMatrix ω) where
  mul x y j := ∑ i : ι, ω i j * (x i * y i)

@[simp, grind =] theorem ofMatrix_mul_apply [Fintype ι] [CommSemiring R] (ω : Matrix ι ι R)
    (x y : OfMatrix ω) (j : ι) : (x * y) j = ∑ i : ι, ω i j * (x i * y i) := rfl

/-- Non-unital non-associative commutative ring structure on `OfMatrix ω`. -/
instance instNonUnitalNonAssocCommRingOfMatrix [Fintype ι] [CommRing R] (ω : Matrix ι ι R) :
    NonUnitalNonAssocCommRing (OfMatrix ω) where
  mul_comm x y := funext fun j ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (x i) (y i)]
  left_distrib x y z := funext fun j ↦ by
    change ∑ i, ω i j * (x i * (y i + z i)) =
      (∑ i, ω i j * (x i * y i)) + (∑ i, ω i j * (x i * z i))
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  right_distrib x y z := funext fun j ↦ by
    change ∑ i, ω i j * ((x i + y i) * z i) =
      (∑ i, ω i j * (x i * z i)) + (∑ i, ω i j * (y i * z i))
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  zero_mul x := funext fun j ↦ by change ∑ i, ω i j * (0 * x i) = 0; simp
  mul_zero x := funext fun j ↦ by change ∑ i, ω i j * (x i * 0) = 0; simp

/-- Left scalar-multiplication compatibility on `OfMatrix ω`. -/
instance instIsScalarTowerOfMatrix [Fintype ι] [CommRing R] (ω : Matrix ι ι R) :
    IsScalarTower R (OfMatrix ω) (OfMatrix ω) where
  smul_assoc r x y := funext fun j ↦ by
    change ∑ i, ω i j * ((r * x i) * y i) = r * ∑ i, ω i j * (x i * y i)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right scalar-multiplication commutativity on `OfMatrix ω`. -/
instance instSMulCommClassOfMatrix [Fintype ι] [CommRing R] (ω : Matrix ι ι R) :
    SMulCommClass R (OfMatrix ω) (OfMatrix ω) where
  smul_comm r x y := funext fun j ↦ by
    change r * ∑ i, ω i j * (x i * y i) = ∑ i, ω i j * (x i * (r * y i))
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Non-unital `R`-algebra isomorphism `OfMatrix ω ≃ₙₐ[R] OfMatrix (ω.submatrix e.symm e.symm)`
induced by reindexing coordinates along a bijection `e : ι ≃ κ`. -/
def ofMatrixReindexEquiv {κ : Type*} [Fintype ι] [Fintype κ] [CommRing R]
    (ω : Matrix ι ι R) (e : ι ≃ κ) :
    OfMatrix ω ≃ₙₐ[R] OfMatrix (ω.submatrix e.symm e.symm) where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  left_inv x := funext fun i ↦ congrArg x (e.symm_apply_apply i)
  right_inv y := funext fun j ↦ congrArg y (e.apply_symm_apply j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' x y := funext fun j ↦ by
    change (x * y) (e.symm j) = ∑ k : κ, ω (e.symm k) (e.symm j) * (x (e.symm k) * y (e.symm k))
    rw [ofMatrix_mul_apply]
    exact (Equiv.sum_comp e.symm fun k ↦ ω k (e.symm j) * (x k * y k)).symm

@[simp, grind =] theorem ofMatrixReindexEquiv_apply {κ : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] (ω : Matrix ι ι R) (e : ι ≃ κ) (x : OfMatrix ω) (j : κ) :
    ofMatrixReindexEquiv ω e x j = x (e.symm j) := rfl

@[simp, grind =] theorem ofMatrixReindexEquiv_symm_apply {κ : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] (ω : Matrix ι ι R) (e : ι ≃ κ)
    (y : OfMatrix (ω.submatrix e.symm e.symm)) (i : ι) :
    (ofMatrixReindexEquiv ω e).symm y i = y (e i) := rfl

/-- The standard natural basis of `OfMatrix ω`. -/
noncomputable def stdBasis [Fintype ι] [CommRing R] (ω : Matrix ι ι R) :
    Module.Basis ι R (OfMatrix ω) := (Pi.basisFun R ι).map (ofMatrixEquiv ω).symm

@[simp, grind =] theorem stdBasis_apply [Fintype ι] [DecidableEq ι] [CommRing R]
    (ω : Matrix ι ι R) (i j : ι) : stdBasis ω i j = if j = i then 1 else 0 := by
  simp only [stdBasis, Module.Basis.map_apply, ofMatrixEquiv_symm_apply, Pi.basisFun_apply,
    Pi.single_apply]

/-- The standard basis of `OfMatrix ω` is a natural basis. -/
theorem isNaturalBasis_stdBasis [Fintype ι] [CommRing R] (ω : Matrix ι ι R) :
    IsNaturalBasis (stdBasis ω) := fun i j hij ↦ funext fun _ ↦ by
  classical
  rw [ofMatrix_mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_; simp only [stdBasis_apply]
  by_cases hli : l = i
  · subst hli; simp [hij]
  · simp [hli]

/-- In `OfMatrix ω`, the square of the `i`-th standard basis vector is the `i`-th row of `ω`. -/
@[grind =] theorem stdBasis_mul_self [Fintype ι] [CommRing R]
    (ω : Matrix ι ι R) (i j : ι) : (stdBasis ω i * stdBasis ω i) j = ω i j := by
  classical
  rw [ofMatrix_mul_apply, Finset.sum_eq_single i]
  · simp
  · intro l _ hli; simp [hli]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Every `OfMatrix ω` is an evolution algebra. -/
theorem isEvolutionAlgebra_ofMatrix [Fintype ι] [CommRing R] (ω : Matrix ι ι R) :
    IsEvolutionAlgebra R (OfMatrix ω) := by
  classical
  exact IsEvolutionAlgebra.of_basis (stdBasis ω) (isNaturalBasis_stdBasis ω)

/-- The `R`-rank of `OfMatrix ω` over a strong-rank-condition ring is `Fintype.card ι`. -/
theorem finrank_ofMatrix [Fintype ι] [CommRing R] [StrongRankCondition R] (ω : Matrix ι ι R) :
    Module.finrank R (OfMatrix ω) = Fintype.card ι := by
  classical
  exact Module.finrank_eq_card_basis (stdBasis ω)
end OfMatrix

/-! ### Structure matrix, abstract isomorphism, evolution operator, and associated digraph -/

section StructureMatrix
variable {ι R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The structure matrix `ω i j = (b.repr (b i * b i)) j` of a basis `b`. -/
noncomputable def structureMatrix (b : Module.Basis ι R A) : Matrix ι ι R :=
  fun i j ↦ b.repr (b i * b i) j

theorem structureMatrix_def (b : Module.Basis ι R A) :
    structureMatrix b = fun i j ↦ b.repr (b i * b i) j := rfl

@[simp, grind =] theorem structureMatrix_apply (b : Module.Basis ι R A) (i j : ι) :
    structureMatrix b i j = b.repr (b i * b i) j := rfl

/-- The square `b i * b i` expands in terms of the `i`-th row of `structureMatrix b`. -/
theorem mul_self_eq_sum_structureMatrix [Fintype ι] (b : Module.Basis ι R A) (i : ι) :
    b i * b i = ∑ j : ι, structureMatrix b i j • b j := by simp [structureMatrix_apply]

/-- Any finite-dimensional evolution algebra with natural basis `b` is isomorphic to
`OfMatrix (structureMatrix b)`. -/
noncomputable def equivOfMatrix [Fintype ι] [IsScalarTower R A A]
    [SMulCommClass R A A] (b : Module.Basis ι R A) (hb : IsNaturalBasis b) :
    A ≃ₙₐ[R] OfMatrix (structureMatrix b) :=
  let e : A ≃ₗ[R] OfMatrix (structureMatrix b) :=
    b.equivFun.trans (ofMatrixEquiv (structureMatrix b)).symm
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' := e.map_smul,
    map_mul' := fun x y ↦ funext fun j ↦ by
      classical
      change b.repr (x * y) j = ∑ i : ι, b.repr (b i * b i) j * (b.repr x i * b.repr y i)
      rw [hb.mul_eq_sum_repr, map_sum]
      change FunLike.evalAddMonoidHom (ι →₀ R) j
          (∑ x_1 ∈ (b.repr x).support,
            b.repr (((b.repr x) x_1 * (b.repr y) x_1) • (b x_1 * b x_1))) = _
      rw [map_sum, Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [FunLike.evalAddMonoidHom_apply, map_smul, smul_apply, smul_eq_mul]; ring
      · intro i _ hni
        simp [show b.repr x i = 0 by simpa [Finsupp.mem_support_iff] using hni] }

@[simp, grind =] theorem equivOfMatrix_apply [Fintype ι] [IsScalarTower R A A]
    [SMulCommClass R A A] (b : Module.Basis ι R A) (hb : IsNaturalBasis b) (x : A) (j : ι) :
    equivOfMatrix b hb x j = b.repr x j := rfl

@[simp, grind =] theorem equivOfMatrix_basis [Fintype ι] [IsScalarTower R A A]
    [SMulCommClass R A A] (b : Module.Basis ι R A) (hb : IsNaturalBasis b) (i : ι) :
    equivOfMatrix b hb (b i) = stdBasis (structureMatrix b) i := funext fun j ↦ by
  classical
  simp [equivOfMatrix_apply, stdBasis_apply, b.repr_self, Finsupp.single_apply, eq_comm]

/-- The linear evolution operator mapping each basis vector `b i` to `b i * b i`. -/
noncomputable def evolutionOp (b : Module.Basis ι R A) : A →ₗ[R] A :=
  b.constr R fun i ↦ b i * b i

theorem evolutionOp_def (b : Module.Basis ι R A) :
    evolutionOp b = b.constr R fun i ↦ b i * b i := rfl

@[simp, grind =] theorem evolutionOp_basis (b : Module.Basis ι R A) (i : ι) :
    evolutionOp b (b i) = b i * b i := by simp [evolutionOp]

/-- The directed graph associated to a basis `b`: `i → j` iff `structureMatrix b i j ≠ 0`. -/
def assocDigraph (b : Module.Basis ι R A) : Digraph ι where Adj i j := structureMatrix b i j ≠ 0

theorem assocDigraph_def (b : Module.Basis ι R A) :
    assocDigraph b = ⟨fun i j ↦ structureMatrix b i j ≠ 0⟩ := rfl

@[simp, grind =] theorem assocDigraph_adj (b : Module.Basis ι R A) (i j : ι) :
    (assocDigraph b).Adj i j ↔ structureMatrix b i j ≠ 0 := Iff.rfl

/-- The directed graph attached to `ω : Matrix ι ι R`: `i → j` iff `ω i j ≠ 0`. -/
def matrixDigraph {ι R : Type*} [Zero R] (ω : Matrix ι ι R) : Digraph ι where Adj i j := ω i j ≠ 0

theorem matrixDigraph_def {ι R : Type*} [Zero R] (ω : Matrix ι ι R) :
    matrixDigraph ω = ⟨fun i j ↦ ω i j ≠ 0⟩ := rfl

@[simp, grind =] theorem matrixDigraph_adj {ι R : Type*} [Zero R] (ω : Matrix ι ι R) (i j : ι) :
    (matrixDigraph ω).Adj i j ↔ ω i j ≠ 0 := Iff.rfl

/-- The structure matrix of `stdBasis ω` is `ω`. -/
@[simp, grind =] theorem structureMatrix_stdBasis [Fintype ι] (ω : Matrix ι ι R) :
    structureMatrix (stdBasis ω) = ω := by
  ext i j; rw [structureMatrix_apply]
  change (stdBasis ω i * stdBasis ω i) j = ω i j; exact stdBasis_mul_self ω i j

/-- The associated digraph of the standard basis of `OfMatrix ω` equals `matrixDigraph ω`. -/
@[simp, grind =] theorem assocDigraph_stdBasis [Fintype ι] (ω : Matrix ι ι R) :
    assocDigraph (stdBasis ω) = matrixDigraph ω := by
  ext i j; rw [assocDigraph_adj, matrixDigraph_adj, structureMatrix_stdBasis]
end StructureMatrix

/-! ### Characterizations of non-degeneracy, perfection, idempotents, and base change -/

section Characterizations
/-- For a natural basis `b` of an evolution algebra over a nontrivial ring with no zero divisors,
`A` is non-degenerate if and only if every basis vector satisfies `b i * b i ≠ 0`. -/
theorem isNonDegenerate_iff_forall_mul_self_ne_zero {ι R A : Type*} [CommRing R]
    [NoZeroDivisors R] [Nontrivial R] [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (b : Module.Basis ι R A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsNonDegenerate R A ↔ ∀ i : ι, b i * b i ≠ 0 := by
  rw [NonAssocAlgebra.isNonDegenerate_iff, Submodule.eq_bot_iff]
  constructor
  · intro h i hi
    refine b.ne_zero i (h (b i) (NonAssocAlgebra.mem_annihilator_iff.mpr fun y ↦ ?_))
    have h1 : b i * y = 0 := by
      rw [hb.mul_eq_sum_repr]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [b.repr_self, hji]
    exact ⟨h1, by rw [hb.comm, h1]⟩
  · intro h x hx; rw [NonAssocAlgebra.mem_annihilator_iff] at hx
    apply b.repr.injective; ext i; rw [map_zero, zero_apply]
    have hmul : x * b i = 0 := (hx (b i)).1
    have hcalc : x * b i = b.repr x i • (b i * b i) := by
      rw [hb.mul_eq_sum_repr]
      by_cases hi : i ∈ (b.repr x).support
      · rw [Finset.sum_eq_single i]
        · simp [b.repr_self]
        · intro j _ hji; simp [b.repr_self, hji]
        · intro hni; exact (hni hi).elim
      · rw [show b.repr x i = 0 by simpa [Finsupp.mem_support_iff] using hi, zero_smul]
        exact Finset.sum_eq_zero fun j hj ↦ by
          simp [b.repr_self, show j ≠ i from fun h ↦ hi (h ▸ hj)]
    rw [hcalc] at hmul; by_contra hxi
    refine h i (b.repr.injective ?_); ext j; rw [map_zero, zero_apply]
    have h0 := congrArg (fun z ↦ b.repr z j) hmul
    simp only [map_smul, map_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      zero_apply, mul_eq_zero] at h0
    exact h0.resolve_left hxi

/-- The square submodule of an evolution algebra with natural basis `b` is spanned by the squares
`{b i * b i | i : ι}`. -/
theorem squareSubmodule_eq_span_mul_self {ι R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.squareSubmodule R A = Submodule.span R (Set.range fun i ↦ b i * b i) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦
    hi ▸ NonAssocAlgebra.mul_mem_squareSubmodule (b i) (b i))
  rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
  intro x _ y _; rw [hb.mul_eq_sum_repr]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The range of `evolutionOp b` coincides with `squareSubmodule R A` for a natural basis `b`. -/
theorem range_evolutionOp_eq_squareSubmodule {ι R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A) (hb : IsNaturalBasis b) :
    LinearMap.range (evolutionOp b) = NonAssocAlgebra.squareSubmodule R A := by
  rw [squareSubmodule_eq_span_mul_self b hb, evolutionOp_def, Module.Basis.constr_range]

/-- The matrix of `evolutionOp b` in basis `b` is the transpose of `structureMatrix b`. -/
theorem toMatrix_evolutionOp {ι R A : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] (b : Module.Basis ι R A) :
    LinearMap.toMatrix b b (evolutionOp b) = (structureMatrix b).transpose := by
  ext j i; simp [LinearMap.toMatrix_apply, evolutionOp_basis, structureMatrix_apply]

/-- A finite-dimensional evolution algebra over a field with natural basis `b` is perfect iff
its structure matrix is invertible (`IsUnit (structureMatrix b)`). -/
theorem isPerfect_iff_isUnit_structureMatrix {ι K A : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsPerfect K A ↔ IsUnit (structureMatrix b) := by
  have : FiniteDimensional K A := Module.Finite.of_basis b
  rw [NonAssocAlgebra.isPerfect_iff, ← range_evolutionOp_eq_squareSubmodule b hb,
    LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective]
  have hbi : Function.Injective (evolutionOp b) ↔ Function.Bijective (evolutionOp b) :=
    ⟨fun hi ↦ ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩, fun h ↦ h.1⟩
  rw [hbi, ← Module.End.isUnit_iff, ← LinearMap.isUnit_toMatrix_iff b, toMatrix_evolutionOp,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]

/-- `OfMatrix ω` over a field `K` is perfect if and only if `ω.det ≠ 0`. -/
theorem isPerfect_ofMatrix_iff_det_ne_zero {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (ω : Matrix ι ι K) : NonAssocAlgebra.IsPerfect K (OfMatrix ω) ↔ ω.det ≠ 0 := by
  rw [isPerfect_iff_isUnit_structureMatrix (stdBasis ω) (isNaturalBasis_stdBasis ω),
    structureMatrix_stdBasis, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Every finite-dimensional perfect evolution algebra over a field is non-degenerate. -/
theorem IsPerfect.isNonDegenerate {ι K A : Type*} [Finite ι] [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) :
    NonAssocAlgebra.IsNonDegenerate K A := by
  classical
  have := Fintype.ofFinite ι
  rw [isNonDegenerate_iff_forall_mul_self_ne_zero b hb]
  have hunit := (isPerfect_iff_isUnit_structureMatrix b hb).mp hperf
  exact fun i hi ↦ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit))
    (Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
      rw [structureMatrix_apply, hi, map_zero, zero_apply])

/-- In a finite-dimensional perfect evolution algebra, every vertex of `assocDigraph b` has at
least one outgoing arc. -/
theorem IsPerfect.exists_out_adj {ι K A : Type*} [Finite ι] [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (i : ι) : ∃ j : ι, (assocDigraph b).Adj i j := by
  classical
  have := Fintype.ofFinite ι
  have hunit := (isPerfect_iff_isUnit_structureMatrix b hb).mp hperf
  by_contra h; push Not at h; simp only [assocDigraph_adj, not_not] at h
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit))
    (Matrix.det_eq_zero_of_row_eq_zero i h)

/-- In a finite-dimensional perfect evolution algebra, every vertex of `assocDigraph b` has at
least one incoming arc. -/
theorem IsPerfect.exists_in_adj {ι K A : Type*} [Finite ι] [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (j : ι) : ∃ i : ι, (assocDigraph b).Adj i j := by
  classical
  have := Fintype.ofFinite ι
  have hunit := (isPerfect_iff_isUnit_structureMatrix b hb).mp hperf
  by_contra h; push Not at h; simp only [assocDigraph_adj, not_not] at h
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit))
    (Matrix.det_eq_zero_of_column_eq_zero j h)

/-- Coordinate characterization of idempotents in `OfMatrix ω`: `x * x = x` iff
`∀ j, x j = ∑ i, ω i j * (x i) ^ 2`. -/
theorem mem_idempotents_ofMatrix_iff {ι R : Type*} [Fintype ι] [CommRing R] (ω : Matrix ι ι R)
    (x : OfMatrix ω) :
    x ∈ NonAssocAlgebra.idempotents (OfMatrix ω) ↔
      ∀ j : ι, x j = ∑ i : ι, ω i j * (x i) ^ 2 := by
  rw [NonAssocAlgebra.mem_idempotents_iff]
  exact ⟨fun hx j ↦ by simpa only [sq] using (ofMatrix_mul_apply ω x x j ▸ congrFun hx j).symm,
    fun hx ↦ funext fun j ↦ by rw [ofMatrix_mul_apply]; simpa only [sq] using (hx j).symm⟩

/-- Perfection of `OfMatrix ω` is invariant under field extension `K →+* L`. -/
theorem isPerfect_baseChange_iff {ι K L : Type*} [Fintype ι] [Field K] [Field L]
    [Algebra K L] (ω : Matrix ι ι K) :
    NonAssocAlgebra.IsPerfect K (OfMatrix ω) ↔
      NonAssocAlgebra.IsPerfect L (OfMatrix (ω.map (algebraMap K L))) := by
  classical
  rw [isPerfect_ofMatrix_iff_det_ne_zero, isPerfect_ofMatrix_iff_det_ne_zero,
    show (ω.map (algebraMap K L)).det = algebraMap K L ω.det from ((algebraMap K L).map_det ω).symm,
    ne_eq, ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]

/-- Mapping a matrix along an injective ring homomorphism preserves `matrixDigraph`. -/
theorem matrixDigraph_map_eq {ι R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) (ω : Matrix ι ι R) :
    matrixDigraph (ω.map f) = matrixDigraph ω := by
  ext i j; simp only [matrixDigraph_adj, Matrix.map_apply, ne_eq, map_eq_zero_iff f hf]
end Characterizations

/-! ### 4. Canonical matrix constructions and non-vacuity witnesses -/

section CanonicalMatrices
/-- The identity (diagonal) structure matrix `1 : Matrix ι ι R`. -/
def diagMatrix (ι R : Type*) [DecidableEq ι] [Zero R] [One R] : Matrix ι ι R := 1

theorem diagMatrix_def (ι R : Type*) [DecidableEq ι] [Zero R] [One R] :
    diagMatrix ι R = (1 : Matrix ι ι R) := rfl

@[simp, grind =] theorem diagMatrix_apply {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (i j : ι) : diagMatrix ι R i j = if i = j then 1 else 0 := rfl

/-- The cyclic permutation matrix on `ZMod n` with `ω i (i + 1) = 1` and `0` elsewhere. -/
def cyclicMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (ZMod n) (ZMod n) R :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

theorem cyclicMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    cyclicMatrix n R = Matrix.of fun i j ↦ if j = i + 1 then 1 else 0 := rfl

@[simp, grind =] theorem cyclicMatrix_apply {n : ℕ} {R : Type*} [Zero R] [One R]
    (i j : ZMod n) : cyclicMatrix n R i j = if j = i + 1 then 1 else 0 := rfl

/-- The strictly upper-shift nilpotent path matrix on `Fin n` with `ω i j = 1` iff
`j.val = i.val + 1`. -/
def nilpotentPathMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else 0

theorem nilpotentPathMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    nilpotentPathMatrix n R = Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else 0 := rfl

@[simp, grind =] theorem nilpotentPathMatrix_apply {n : ℕ} {R : Type*} [Zero R] [One R]
    (i j : Fin n) : nilpotentPathMatrix n R i j = if j.val = i.val + 1 then 1 else 0 := rfl

/-- `OfMatrix (diagMatrix (Fin 2) ℚ)` is a nontrivial perfect evolution algebra. -/
theorem isPerfect_ofMatrix_diag_fin2_rat :
    NonAssocAlgebra.IsPerfect ℚ (OfMatrix (diagMatrix (Fin 2) ℚ)) := by
  rw [isPerfect_ofMatrix_iff_det_ne_zero, diagMatrix_def, Matrix.det_one]; exact one_ne_zero

/-- `OfMatrix (diagMatrix (Fin 2) ℚ)` is non-degenerate. -/
theorem isNonDegenerate_ofMatrix_diag_fin2_rat :
    NonAssocAlgebra.IsNonDegenerate ℚ (OfMatrix (diagMatrix (Fin 2) ℚ)) :=
  IsPerfect.isNonDegenerate (stdBasis _) (isNaturalBasis_stdBasis _)
    isPerfect_ofMatrix_diag_fin2_rat

/-- `OfMatrix (diagMatrix (Fin 2) ℚ)` is not solvable (its first basis vector is a nonzero
idempotent). -/
theorem not_isSolvable_ofMatrix_diag_fin2_rat :
    ¬ NonAssocAlgebra.IsSolvable ℚ (OfMatrix (diagMatrix (Fin 2) ℚ)) :=
  NonAssocAlgebra.not_isSolvable_of_isNonzeroIdempotent
    (u := stdBasis (diagMatrix (Fin 2) ℚ) 0) ⟨(stdBasis _).ne_zero 0, funext fun j ↦ by
      rw [stdBasis_mul_self, diagMatrix_apply, stdBasis_apply]; fin_cases j <;> simp⟩

/-- `OfMatrix (diagMatrix (Fin 2) ℚ)` is not nilpotent. -/
theorem not_isNilpotent_ofMatrix_diag_fin2_rat :
    ¬ NonAssocAlgebra.IsNilpotent ℚ (OfMatrix (diagMatrix (Fin 2) ℚ)) := by
  rintro ⟨k, hk, hbot⟩
  have hsq : stdBasis (diagMatrix (Fin 2) ℚ) 0 * stdBasis (diagMatrix (Fin 2) ℚ) 0 =
      stdBasis (diagMatrix (Fin 2) ℚ) 0 := funext fun j ↦ by
    rw [stdBasis_mul_self, diagMatrix_apply, stdBasis_apply]; fin_cases j <;> simp
  have hidem : ∀ n ≥ 1, stdBasis (diagMatrix (Fin 2) ℚ) 0 ∈
      NonAssocAlgebra.lowerPower ℚ (OfMatrix (diagMatrix (Fin 2) ℚ)) n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← hsq]; exact NonAssocAlgebra.mul_mem_lowerPower (by omega) (by omega) ih (by simp)
  exact (stdBasis _).ne_zero 0 ((Submodule.mem_bot ℚ).mp (hbot ▸ hidem k hk))

/-- `OfMatrix (nilpotentPathMatrix 2 ℚ)` is not perfect. -/
theorem not_isPerfect_ofMatrix_nilpotentPath_fin2_rat :
    ¬ NonAssocAlgebra.IsPerfect ℚ (OfMatrix (nilpotentPathMatrix 2 ℚ)) := by
  rw [isPerfect_ofMatrix_iff_det_ne_zero, not_not]
  exact Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 2) fun j ↦ by
    fin_cases j <;> simp [nilpotentPathMatrix_apply]

/-- `OfMatrix (nilpotentPathMatrix 2 ℚ)` is degenerate (`¬ IsNonDegenerate`). -/
theorem not_isNonDegenerate_ofMatrix_nilpotentPath_fin2_rat :
    ¬ NonAssocAlgebra.IsNonDegenerate ℚ (OfMatrix (nilpotentPathMatrix 2 ℚ)) := by
  rw [isNonDegenerate_iff_forall_mul_self_ne_zero (stdBasis _) (isNaturalBasis_stdBasis _)]
  push Not; refine ⟨1, funext fun j ↦ ?_⟩; rw [stdBasis_mul_self]
  change nilpotentPathMatrix 2 ℚ 1 j = 0; fin_cases j <;> simp [nilpotentPathMatrix_apply]

private theorem nilpotentPath_fin2_square_zero_coord
    (z : OfMatrix (nilpotentPathMatrix 2 ℚ))
    (hz : z ∈ NonAssocAlgebra.squareSubmodule ℚ (OfMatrix (nilpotentPathMatrix 2 ℚ))) :
    z 0 = 0 := by
  let φ : OfMatrix (nilpotentPathMatrix 2 ℚ) →ₗ[ℚ] ℚ :=
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) (0 : Fin 2)).comp
      (ofMatrixEquiv (nilpotentPathMatrix 2 ℚ)).toLinearMap
  have hle : NonAssocAlgebra.squareSubmodule ℚ (OfMatrix (nilpotentPathMatrix 2 ℚ)) ≤
      LinearMap.ker φ := by
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _; change (x * y) 0 = 0; rw [ofMatrix_mul_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by fin_cases i <;> simp [nilpotentPathMatrix_apply]
  exact hle hz

/-- `OfMatrix (nilpotentPathMatrix 2 ℚ)` is nilpotent (`A³ = ⊥`). -/
theorem isNilpotent_ofMatrix_nilpotentPath_fin2_rat :
    NonAssocAlgebra.IsNilpotent ℚ (OfMatrix (nilpotentPathMatrix 2 ℚ)) := by
  refine ⟨3, by omega, le_bot_iff.mp ?_⟩
  rw [NonAssocAlgebra.lowerPower_eq_iSup _ _ (by omega)]
  refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
  rw [NonAssocAlgebra.mulSubmodule_le_iff]
  intro x hx y hy; rw [Submodule.mem_bot]; funext j; rw [ofMatrix_mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  fin_cases l
  · rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rw [NonAssocAlgebra.lowerPower_two] at hy
      simp [nilpotentPath_fin2_square_zero_coord y hy]
    · rw [NonAssocAlgebra.lowerPower_two] at hx
      simp [nilpotentPath_fin2_square_zero_coord x hx]
  · fin_cases j <;> simp [nilpotentPathMatrix_apply]

/-- `OfMatrix (nilpotentPathMatrix 2 ℚ)` is solvable (`A^{(2)} = ⊥`). -/
theorem isSolvable_ofMatrix_nilpotentPath_fin2_rat :
    NonAssocAlgebra.IsSolvable ℚ (OfMatrix (nilpotentPathMatrix 2 ℚ)) := by
  refine ⟨2, le_bot_iff.mp ?_⟩
  rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.mulSubmodule_le_iff]
  intro x hx y _; rw [Submodule.mem_bot]; funext j; rw [ofMatrix_mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  fin_cases l
  · rw [NonAssocAlgebra.derivedSeries_one] at hx; simp [nilpotentPath_fin2_square_zero_coord x hx]
  · fin_cases j <;> simp [nilpotentPathMatrix_apply]

/-- Positive witness for `IsEvolutionAlgebra` on a nontrivial algebra (`OfMatrix` on `Fin 2`). -/
theorem isEvolutionAlgebra_ofMatrix_diag_fin2_rat :
    IsEvolutionAlgebra ℚ (OfMatrix (diagMatrix (Fin 2) ℚ)) :=
  isEvolutionAlgebra_ofMatrix (diagMatrix (Fin 2) ℚ)

/-- Negative witness for `IsEvolutionAlgebra`: the non-commutative matrix algebra
`Matrix (Fin 2) (Fin 2) ℚ` is not an evolution algebra. -/
theorem not_isEvolutionAlgebra_matrix_fin2_rat :
    ¬ IsEvolutionAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨_, b, hb⟩
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hcomm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) (hb.comm A B)
  simp [A, B, Matrix.mul_apply] at hcomm
end CanonicalMatrices
end EvolutionAlgebra
