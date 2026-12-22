module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Order-`r` Hypermatrices, Shao General Products, Kronecker Products, and Spectral Radius

Foundational Layer 3 theory for order-`r` hypermatrices (tensors) on an arbitrary index type `V`
over a scalar type `R`, modeled canonically as `Hypermatrix r V R := (Fin r → V) → R`.

## Main declarations

* `Hypermatrix`, `Hypermatrix.consIdx`, `Hypermatrix.equivCons`, `Hypermatrix.powVec`:
  order-`r` hypermatrix carrier, head-tail multi-index equivalence, and entrywise vector power.
* `Hypermatrix.IsSymmetric`, `Hypermatrix.IsNonneg`, `Hypermatrix.diagonalTensor`,
  `Hypermatrix.unitTensor`, `Hypermatrix.allOnesTensor`, `Hypermatrix.allDistinctTensor`:
  mode-permutation symmetry, entrywise nonnegativity, and canonical hypermatrices.
* `Hypermatrix.contract`, `Hypermatrix.eval`, `Hypermatrix.vecToTensor`, `Hypermatrix.generalMul`,
  `Hypermatrix.generalMulTensor`: `(r - 1)`-fold vector contraction, degree-`r` homogeneous form,
  and Shao's general tensor product.
* `Hypermatrix.kronecker`, `Hypermatrix.kroneckerVec`, `Hypermatrix.generalMulTensor_kronecker`:
  Kronecker (direct) product of hypermatrices and vectors, mixed-product law, and contractions.
* `Hypermatrix.IsEigenvector`, `Hypermatrix.IsEigenvalue`, `Hypermatrix.IsEigenvector.kronecker`,
  `Hypermatrix.IsEigenvalue.kronecker`, `Hypermatrix.toComplex`, `Hypermatrix.spectralRadius`:
  Qi–Lim eigenpairs, Kronecker eigenpair multiplicativity, complexification, and spectral radius.
* `Hypermatrix.nonnegOrthant`, `Hypermatrix.posOrthant`, `Hypermatrix.unitSphereNonneg`,
  `Hypermatrix.uniformVec`, `Hypermatrix.isCompact_unitSphereNonneg`, `Hypermatrix.continuous_eval`,
  `Hypermatrix.hasDerivAt_eval_add_smul_single`: orthants, compact nonnegative `ℓ_r` unit sphere,
  uniform sphere vector, continuity of `eval`, and exact coordinate directional derivative.

## References

* Pingzhi Yuan, Lihua You, *On the similarity of Tensors*, arXiv:1309.5189 (2013) (source
  licensed under CC BY 3.0).
-/

@[expose] public section

/-- An order-`r` hypermatrix (tensor) indexed by `V` with entries in `R`, modeled canonically as
`(Fin r → V) → R`. -/
abbrev Hypermatrix (r : ℕ) (V : Type*) (R : Type*) := (Fin r → V) → R

namespace Hypermatrix

private def permIdxEquiv {r : ℕ} {V : Type*} (σ : Equiv.Perm (Fin r)) :
    (Fin r → V) ≃ (Fin r → V) where
  toFun m := m ∘ σ
  invFun m := m ∘ σ.symm
  left_inv _ := funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ by simp

private lemma swap_mem_erase {r : ℕ} {s : Finset (Fin r)} {a b l : Fin r}
    (hb : b ∈ s) (hl : l ∈ s.erase b) : Equiv.swap a b l ∈ s.erase a := by
  rcases Finset.mem_erase.mp hl with ⟨hlb, hls⟩
  refine Finset.mem_erase.mpr ⟨fun e ↦ hlb ((Equiv.swap a b).injective
    (e.trans (Equiv.swap_apply_right a b).symm)), ?_⟩
  by_cases hla : l = a
  · subst hla; simpa using hb
  · rw [Equiv.swap_apply_of_ne_of_ne hla hlb]; exact hls

private lemma prod_erase_swap {r : ℕ} {R : Type*} [CommMonoid R]
    (s : Finset (Fin r)) (a b : Fin r) (ha : a ∈ s) (hb : b ∈ s) (f : Fin r → R) :
    ∏ l ∈ s.erase b, f (Equiv.swap a b l) = ∏ l ∈ s.erase a, f l :=
  Finset.prod_bij (fun l _ ↦ Equiv.swap a b l) (fun _ hl ↦ swap_mem_erase hb hl)
    (fun _ _ _ _ h ↦ (Equiv.swap a b).injective h)
    (fun l hl ↦ ⟨Equiv.swap a b l, by
      simpa [Equiv.swap_comm] using swap_mem_erase (a := b) (b := a) ha hl,
      Equiv.swap_apply_self a b l⟩) (fun _ _ ↦ rfl)

private lemma exists_coord_ne_zero {V R : Type*} [Zero R] {x : V → R} (hx : x ≠ 0) :
    ∃ i : V, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

/-! ### Section 1: Multi-index construction and entrywise power -/

section MultiIndex
variable {r : ℕ} {V W : Type*}

/-- Prepend a head coordinate `i : V` to a tail multi-index `m : Fin r → V`. -/
def consIdx (i : V) (m : Fin r → V) : Fin (r + 1) → V := Fin.cons i m

theorem consIdx_def (i : V) (m : Fin r → V) : consIdx i m = Fin.cons i m := rfl

@[simp, grind =] theorem consIdx_zero (i : V) (m : Fin r → V) : consIdx i m 0 = i := rfl

@[simp, grind =] theorem consIdx_succ (i : V) (m : Fin r → V) (j : Fin r) :
    consIdx i m j.succ = m j := rfl

theorem forall_consIdx_eq_iff (i : V) (m : Fin r → V) :
    (∀ j : Fin (r + 1), consIdx i m j = consIdx i m 0) ↔ ∀ j : Fin r, m j = i := by
  rw [Fin.forall_fin_succ]; simp

@[simp, grind =] theorem fst_comp_consIdx (p : V × W) (m : Fin r → V × W) :
    Prod.fst ∘ consIdx p m = consIdx p.1 (Prod.fst ∘ m) :=
  funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j

@[simp, grind =] theorem snd_comp_consIdx (p : V × W) (m : Fin r → V × W) :
    Prod.snd ∘ consIdx p m = consIdx p.2 (Prod.snd ∘ m) :=
  funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j

/-- Head-tail equivalence `(V × (Fin r → V)) ≃ (Fin (r + 1) → V)` induced by `consIdx`. -/
def equivCons : (V × (Fin r → V)) ≃ (Fin (r + 1) → V) where
  toFun p := consIdx p.1 p.2
  invFun m := (m 0, Fin.tail m)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv m := Fin.cons_self_tail m

theorem equivCons_def :
    (equivCons (r := r) (V := V) : (V × (Fin r → V)) → Fin (r + 1) → V) =
      fun p ↦ consIdx p.1 p.2 := rfl

@[simp, grind =] theorem equivCons_apply (p : V × (Fin r → V)) :
    equivCons p = consIdx p.1 p.2 := rfl

@[simp, grind =] theorem equivCons_symm_apply (m : Fin (r + 1) → V) :
    equivCons.symm m = (m 0, Fin.tail m) := rfl

end MultiIndex

section PowVec
variable {V : Type*}

/-- Entrywise `k`-th power `x^{[k]}` of a vector `x : V → R`. -/
def powVec {R : Type*} [Monoid R] (k : ℕ) (x : V → R) : V → R := fun i ↦ x i ^ k

theorem powVec_def {R : Type*} [Monoid R] (k : ℕ) (x : V → R) : powVec k x = fun i ↦ x i ^ k := rfl

@[simp, grind =] theorem powVec_apply {R : Type*} [Monoid R] (k : ℕ) (x : V → R) (i : V) :
    powVec k x i = x i ^ k := rfl

@[simp] theorem powVec_zero_exp {R : Type*} [Monoid R] (x : V → R) :
    powVec 0 x = fun _ ↦ 1 := funext fun _ ↦ by simp

@[simp] theorem powVec_one_exp {R : Type*} [Monoid R] (x : V → R) :
    powVec 1 x = x := funext fun _ ↦ by simp

theorem powVec_zero_vec {R : Type*} [MonoidWithZero R] {k : ℕ} (hk : k ≠ 0) :
    powVec k (0 : V → R) = 0 := funext fun _ ↦ by simp [zero_pow hk]

/-- Entrywise `k`-th power scales homogeneously of degree `k`: `(c • x)^{[k]} = c^k • x^{[k]}`. -/
theorem powVec_smul {R : Type*} [CommMonoid R] (k : ℕ) (c : R) (x : V → R) :
    powVec k (c • x) = (c ^ k) • powVec k x :=
  funext fun _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_pow]

end PowVec

/-! ### Section 2: Symmetry, nonnegativity, and canonical hypermatrices -/

section Symmetry
variable {r : ℕ} {V R : Type*}

/-- An order-`r` hypermatrix is symmetric if its entries are invariant under every permutation of
`Fin r`. -/
def IsSymmetric (A : Hypermatrix r V R) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (m : Fin r → V), A (m ∘ σ) = A m

theorem isSymmetric_def (A : Hypermatrix r V R) :
    A.IsSymmetric = ∀ (σ : Equiv.Perm (Fin r)) (m : Fin r → V), A (m ∘ σ) = A m := rfl

@[simp, grind =] theorem isSymmetric_iff (A : Hypermatrix r V R) :
    A.IsSymmetric ↔ ∀ (σ : Equiv.Perm (Fin r)) (m : Fin r → V), A (m ∘ σ) = A m := Iff.rfl

theorem isSymmetric_zero [Zero R] : IsSymmetric (0 : Hypermatrix r V R) := fun _ _ ↦ rfl

theorem IsSymmetric.add [Add R] {A B : Hypermatrix r V R} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) : (A + B).IsSymmetric := fun σ m ↦ congrArg₂ (· + ·) (hA σ m) (hB σ m)

theorem IsSymmetric.neg [Neg R] {A : Hypermatrix r V R} (hA : A.IsSymmetric) :
    (-A).IsSymmetric := fun σ m ↦ congrArg (-·) (hA σ m)

theorem IsSymmetric.sub [Sub R] {A B : Hypermatrix r V R} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) : (A - B).IsSymmetric := fun σ m ↦ congrArg₂ (· - ·) (hA σ m) (hB σ m)

theorem IsSymmetric.smul {S : Type*} [SMul S R] (c : S) {A : Hypermatrix r V R}
    (hA : A.IsSymmetric) : (c • A).IsSymmetric := fun σ m ↦ congrArg (c • ·) (hA σ m)

end Symmetry

section Nonnegativity
variable {r : ℕ} {V R : Type*}

/-- An order-`r` hypermatrix is entrywise nonnegative if `0 ≤ A m` for every multi-index `m`. -/
def IsNonneg [Zero R] [LE R] (A : Hypermatrix r V R) : Prop := ∀ m : Fin r → V, 0 ≤ A m

theorem isNonneg_def [Zero R] [LE R] (A : Hypermatrix r V R) :
    A.IsNonneg = ∀ m : Fin r → V, 0 ≤ A m := rfl

@[simp, grind =] theorem isNonneg_iff [Zero R] [LE R] (A : Hypermatrix r V R) :
    A.IsNonneg ↔ ∀ m : Fin r → V, 0 ≤ A m := Iff.rfl

theorem isNonneg_zero [Zero R] [Preorder R] : IsNonneg (0 : Hypermatrix r V R) := fun _ ↦ le_rfl

theorem IsNonneg.add [AddZeroClass R] [Preorder R] [AddLeftMono R] {A B : Hypermatrix r V R}
    (hA : A.IsNonneg) (hB : B.IsNonneg) : (A + B).IsNonneg := fun m ↦ add_nonneg (hA m) (hB m)

theorem IsNonneg.smul {S : Type*} [Zero S] [Preorder S] [Zero R] [Preorder R] [SMulWithZero S R]
    [PosSMulMono S R] {c : S} (hc : 0 ≤ c) {A : Hypermatrix r V R} (hA : A.IsNonneg) :
    (c • A).IsNonneg := fun m ↦ smul_nonneg hc (hA m)

end Nonnegativity

section CanonicalTensors
variable {r : ℕ} {R : Type*}

/-- Diagonal order-`r` hypermatrix with diagonal vector `d : V → R` (and `0` when `r = 0`). -/
def diagonalTensor {V : Type*} [DecidableEq V] [Zero R] (r : ℕ) (d : V → R) :
    Hypermatrix r V R := fun m ↦ if h : 0 < r then
    if ∀ j : Fin r, m j = m ⟨0, h⟩ then d (m ⟨0, h⟩) else 0 else 0

theorem diagonalTensor_def {V : Type*} [DecidableEq V] [Zero R] (r : ℕ) (d : V → R) :
    diagonalTensor r d = fun m ↦ if h : 0 < r then
      if ∀ j : Fin r, m j = m ⟨0, h⟩ then d (m ⟨0, h⟩) else 0 else 0 := rfl

@[simp, grind =] theorem diagonalTensor_apply {V : Type*} [DecidableEq V] [Zero R] (r : ℕ)
    (d : V → R) (m : Fin r → V) :
    diagonalTensor r d m = if h : 0 < r then
      if ∀ j : Fin r, m j = m ⟨0, h⟩ then d (m ⟨0, h⟩) else 0 else 0 := rfl

theorem diagonalTensor_apply_of_pos {V : Type*} [DecidableEq V] [Zero R] (hr : 0 < r) (d : V → R)
    (m : Fin r → V) :
    diagonalTensor r d m = if ∀ j : Fin r, m j = m ⟨0, hr⟩ then d (m ⟨0, hr⟩) else 0 := by
  simp [hr]

theorem diagonalTensor_const {V : Type*} [DecidableEq V] [Zero R] (hr : 0 < r) (d : V → R)
    (i : V) : diagonalTensor r d (fun _ ↦ i) = d i := by simp [hr]

theorem diagonalTensor_apply_of_ne {V : Type*} [DecidableEq V] [Zero R] (d : V → R)
    {m : Fin r → V} {j k : Fin r} (hjk : m j ≠ m k) : diagonalTensor r d m = 0 := by
  by_cases hr : 0 < r
  · simp only [diagonalTensor_apply, hr, ↓reduceDIte, ite_eq_right_iff]
    exact fun hall ↦ absurd ((hall j).trans (hall k).symm) hjk
  · simp [hr]

/-- Every diagonal hypermatrix is symmetric. -/
theorem isSymmetric_diagonalTensor {V : Type*} [DecidableEq V] [Zero R] (r : ℕ) (d : V → R) :
    (diagonalTensor r d).IsSymmetric := fun σ m ↦ by
  by_cases hr : 0 < r
  · simp only [diagonalTensor_apply_of_pos hr, Function.comp_apply]
    by_cases hall : ∀ j : Fin r, m j = m ⟨0, hr⟩
    · simp [hall]
    · have hall' : ¬ ∀ j : Fin r, m (σ j) = m (σ ⟨0, hr⟩) := fun h' ↦ hall fun j ↦ by
        simpa using (h' (σ.symm j)).trans (h' (σ.symm ⟨0, hr⟩)).symm
      simp [hall, hall']
  · simp [hr]

/-- A diagonal hypermatrix with nonnegative diagonal entries is nonnegative. -/
theorem isNonneg_diagonalTensor {V : Type*} [DecidableEq V] [Zero R] [Preorder R] (r : ℕ)
    {d : V → R} (hd : ∀ i : V, 0 ≤ d i) : (diagonalTensor r d).IsNonneg := fun m ↦ by
  by_cases hr : 0 < r
  · rw [diagonalTensor_apply_of_pos hr]; split_ifs; exacts [hd _, le_rfl]
  · simp [hr]

/-- The order-`r` unit (identity) hypermatrix `ℐ` with `1` on the main diagonal and `0` off it. -/
def unitTensor [Zero R] [One R] (r : ℕ) (V : Type*) [DecidableEq V] : Hypermatrix r V R :=
  diagonalTensor r (fun _ : V ↦ (1 : R))

theorem unitTensor_def [Zero R] [One R] (r : ℕ) (V : Type*) [DecidableEq V] :
    (unitTensor r V : Hypermatrix r V R) = diagonalTensor r (fun _ : V ↦ (1 : R)) := rfl

@[simp, grind =] theorem unitTensor_apply {V : Type*} [DecidableEq V] [Zero R] [One R] (r : ℕ)
    (m : Fin r → V) :
    (unitTensor r V : Hypermatrix r V R) m = if h : 0 < r then
      if ∀ j : Fin r, m j = m ⟨0, h⟩ then 1 else 0 else 0 := rfl

theorem unitTensor_apply_of_pos {V : Type*} [DecidableEq V] [Zero R] [One R] (hr : 0 < r)
    (m : Fin r → V) :
    (unitTensor r V : Hypermatrix r V R) m =
      if ∀ j : Fin r, m j = m ⟨0, hr⟩ then 1 else 0 := by simp [hr]

theorem isSymmetric_unitTensor [Zero R] [One R] (r : ℕ) (V : Type*) [DecidableEq V] :
    (unitTensor r V : Hypermatrix r V R).IsSymmetric := isSymmetric_diagonalTensor r _

theorem isNonneg_unitTensor [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    (r : ℕ) (V : Type*) [DecidableEq V] : (unitTensor r V : Hypermatrix r V R).IsNonneg :=
  isNonneg_diagonalTensor r fun _ ↦ zero_le_one

/-- The order-`r` all-ones hypermatrix `𝒥` with every entry equal to `1`. -/
def allOnesTensor [One R] (r : ℕ) (V : Type*) : Hypermatrix r V R := fun _ ↦ 1

theorem allOnesTensor_def [One R] (r : ℕ) (V : Type*) :
    (allOnesTensor r V : Hypermatrix r V R) = fun _ ↦ 1 := rfl

@[simp, grind =] theorem allOnesTensor_apply {V : Type*} [One R] (r : ℕ) (m : Fin r → V) :
    (allOnesTensor r V : Hypermatrix r V R) m = 1 := rfl

theorem isSymmetric_allOnesTensor [One R] (r : ℕ) (V : Type*) :
    (allOnesTensor r V : Hypermatrix r V R).IsSymmetric := fun _ _ ↦ rfl

theorem isNonneg_allOnesTensor [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    (r : ℕ) (V : Type*) :
    (allOnesTensor r V : Hypermatrix r V R).IsNonneg := fun _ ↦ zero_le_one

/-- Indicator hypermatrix `ℬ_r` on `Fin r` equal to `1` on injective multi-indices and `0` else. -/
noncomputable def allDistinctTensor [Zero R] [One R] (r : ℕ) : Hypermatrix r (Fin r) R :=
  fun m ↦ by classical exact if Function.Injective m then 1 else 0

theorem allDistinctTensor_def [Zero R] [One R] (r : ℕ) :
    (allDistinctTensor r : Hypermatrix r (Fin r) R) =
      fun m ↦ by classical exact if Function.Injective m then 1 else 0 := rfl

@[simp, grind =] theorem allDistinctTensor_apply [Zero R] [One R] (r : ℕ) (m : Fin r → Fin r) :
    (allDistinctTensor r : Hypermatrix r (Fin r) R) m =
      by classical exact if Function.Injective m then 1 else 0 := rfl

theorem allDistinctTensor_eq_one_of_injective [Zero R] [One R] {m : Fin r → Fin r}
    (hm : Function.Injective m) : (allDistinctTensor r : Hypermatrix r (Fin r) R) m = 1 := by
  simp [hm]

theorem allDistinctTensor_eq_zero_of_not_injective [Zero R] [One R] {m : Fin r → Fin r}
    (hm : ¬ Function.Injective m) : (allDistinctTensor r : Hypermatrix r (Fin r) R) m = 0 := by
  simp [hm]

/-- `allDistinctTensor r` is symmetric. -/
theorem isSymmetric_allDistinctTensor [Zero R] [One R] (r : ℕ) :
    (allDistinctTensor r : Hypermatrix r (Fin r) R).IsSymmetric := fun σ m ↦ by
  classical simp [allDistinctTensor_apply, σ.injective_comp]

theorem isNonneg_allDistinctTensor [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] (r : ℕ) :
    (allDistinctTensor r : Hypermatrix r (Fin r) R).IsNonneg := fun m ↦ by
  classical rw [allDistinctTensor_apply]; split_ifs; exacts [zero_le_one, le_rfl]

end CanonicalTensors

/-! ### Section 3: Contraction, homogeneous form, and Shao's general product -/

/-- View a vector `x : V → R` as an order-`1` hypermatrix. -/
def vecToTensor {V R : Type*} (x : V → R) : Hypermatrix 1 V R := fun m ↦ x (m 0)

theorem vecToTensor_def {V R : Type*} (x : V → R) : vecToTensor x = fun m ↦ x (m 0) := rfl

@[simp, grind =] theorem vecToTensor_apply {V R : Type*} (x : V → R) (m : Fin 1 → V) :
    vecToTensor x m = x (m 0) := rfl

section ContractionAndEval
variable {V R : Type*} [Fintype V] [CommSemiring R]

/-- The `(r - 1)`-fold vector contraction `𝒜 x^{r-1} : V → R` (`0` when `r = 0`). -/
def contract : {r : ℕ} → Hypermatrix r V R → (V → R) → (V → R)
  | 0, _, _ => 0
  | _ + 1, A, x => fun i ↦ ∑ m, A (Fin.cons i m) * ∏ j, x (m j)

theorem contract_def {r : ℕ} (A : Hypermatrix r V R) (x : V → R) :
    contract A x = match r, A with
      | 0, _ => 0
      | _ + 1, A => fun i ↦ ∑ m, A (Fin.cons i m) * ∏ j, x (m j) := by cases r <;> rfl

@[simp, grind =] theorem contract_zero_order (A : Hypermatrix 0 V R) (x : V → R) :
    contract A x = 0 := rfl

@[simp, grind =] theorem contract_apply_succ {r : ℕ} (A : Hypermatrix (r + 1) V R) (x : V → R)
    (i : V) :
    contract A x i = ∑ m : Fin r → V, A (Fin.cons i m) * ∏ j : Fin r, x (m j) := rfl

/-- Explicit `Finset.univ.erase ⟨0, hr⟩` entry formula for `contract` when `0 < r`. -/
theorem contract_apply_of_pos [DecidableEq V] {r : ℕ} (hr : 0 < r) (A : Hypermatrix r V R)
    (x : V → R) (i : V) :
    contract A x i = ∑ m : Fin r → V,
      if m ⟨0, hr⟩ = i then A m * ∏ j ∈ Finset.univ.erase ⟨0, hr⟩, x (m j) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [contract_apply_succ]; symm
  rw [← Equiv.sum_comp equivCons, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h0 : (⟨0, hr⟩ : Fin (k + 1)) = 0 := rfl
  rw [Finset.sum_eq_single i]
  · simp only [equivCons_apply, consIdx_def, h0, Fin.cons_zero, ↓reduceIte]; congr 1
    exact Finset.prod_bij (fun j _ ↦ j.pred (Finset.mem_erase.mp ‹_›).1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rw [← Fin.succ_pred j₁ (Finset.mem_erase.mp hj₁).1,
          ← Fin.succ_pred j₂ (Finset.mem_erase.mp hj₂).1, heq])
      (fun l _ ↦ ⟨l.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero l, Finset.mem_univ _⟩,
        Fin.pred_succ l⟩)
      (fun j hj ↦ (congrArg (fun t ↦ x (consIdx i m t))
        (Fin.succ_pred j (Finset.mem_erase.mp hj).1)).symm)
  · exact fun b _ hbi ↦ by simp [equivCons_apply, h0, hbi]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- The degree-`r` homogeneous form `x^T (𝒜 x) = ∑ m, A m * ∏ j, x (m j)`. -/
def eval {r : ℕ} (A : Hypermatrix r V R) (x : V → R) : R :=
  ∑ m : Fin r → V, A m * ∏ j : Fin r, x (m j)

theorem eval_def {r : ℕ} (A : Hypermatrix r V R) (x : V → R) :
    eval A x = ∑ m : Fin r → V, A m * ∏ j : Fin r, x (m j) := rfl

/-- For `1 ≤ r`, `eval A x = ∑ i, x i * contract A x i`. -/
theorem eval_eq_sum_mul_contract {r : ℕ} (hr : 1 ≤ r) (A : Hypermatrix r V R) (x : V → R) :
    eval A x = ∑ i : V, x i * contract A x i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [eval_def, ← Equiv.sum_comp equivCons]
  simp only [equivCons_apply, consIdx_def, Fintype.sum_prod_type, contract_apply_succ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

@[simp, grind =] theorem contract_zero {r : ℕ} (x : V → R) :
    contract (0 : Hypermatrix r V R) x = 0 := by cases r with | zero => rfl | succ _ => ext; simp

theorem contract_add {r : ℕ} (A B : Hypermatrix r V R) (x : V → R) :
    contract (A + B) x = contract A x + contract B x := by
  cases r with | zero => simp | succ _ => funext i; simp [add_mul, Finset.sum_add_distrib]

theorem contract_smul_left {r : ℕ} (c : R) (A : Hypermatrix r V R) (x : V → R) :
    contract (c • A) x = c • contract A x := by
  cases r with
  | zero => simp
  | succ _ =>
    funext i; simp only [contract_apply_succ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Degree-`(r - 1)` homogeneity of `contract` in the vector argument (`1 ≤ r`). -/
theorem contract_smul_right {r : ℕ} (hr : 1 ≤ r) (A : Hypermatrix r V R) (c : R) (x : V → R) :
    contract A (c • x) = (c ^ (r - 1)) • contract A x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; funext i
  simp only [Nat.add_sub_cancel, contract_apply_succ, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem eval_zero_left {r : ℕ} (x : V → R) :
    eval (0 : Hypermatrix r V R) x = 0 := by simp [eval_def]

theorem eval_zero_right {r : ℕ} (hr : 1 ≤ r) (A : Hypermatrix r V R) :
    eval A (0 : V → R) = 0 := by rw [eval_eq_sum_mul_contract hr]; simp

theorem eval_add {r : ℕ} (A B : Hypermatrix r V R) (x : V → R) :
    eval (A + B) x = eval A x + eval B x := by simp [eval_def, add_mul, Finset.sum_add_distrib]

theorem eval_smul_left {r : ℕ} (c : R) (A : Hypermatrix r V R) (x : V → R) :
    eval (c • A) x = c * eval A x := by
  simp only [eval_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Degree-`r` homogeneity of `eval` in the vector argument. -/
theorem eval_smul_right {r : ℕ} (A : Hypermatrix r V R) (c : R) (x : V → R) :
    eval A (c • x) = c ^ r * eval A x := by
  simp only [eval_def, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contracting `diagonalTensor r d` (`1 ≤ r`) with `x` at `i` gives `d i * x i ^ (r - 1)`. -/
theorem contract_diagonalTensor_apply [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (d : V → R)
    (x : V → R) (i : V) :
    contract (diagonalTensor r d) x i = d i * x i ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, contract_apply_succ, Finset.sum_eq_single (fun _ ↦ i)]
  · have hconst : (Fin.cons i (fun _ : Fin k ↦ i) : Fin (k + 1) → V) = fun _ ↦ i :=
      funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    rw [hconst, diagonalTensor_const (Nat.succ_pos k)]; simp
  · intro m _ hne
    have hnot : ¬ ∀ j : Fin (k + 1), consIdx i m j = consIdx i m ⟨0, Nat.succ_pos k⟩ := by
      have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, forall_consIdx_eq_iff]; exact fun hall ↦ hne (funext hall)
    rw [← consIdx_def, diagonalTensor_apply_of_pos (Nat.succ_pos k)]
    split_ifs with hall; exacts [absurd hall hnot, zero_mul _]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem contract_unitTensor_apply [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (x : V → R) (i : V) :
    contract (unitTensor r V) x i = x i ^ (r - 1) := by
  rw [unitTensor_def, contract_diagonalTensor_apply hr, one_mul]

theorem contract_unitTensor_one [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) :
    contract (unitTensor r V) (1 : V → R) = 1 :=
  funext fun i ↦ by simp [contract_unitTensor_apply hr]

/-- Homogeneous form of `diagonalTensor r d` (`1 ≤ r`) equals `∑ i, d i * x i ^ r`. -/
theorem eval_diagonalTensor [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (d : V → R) (x : V → R) :
    eval (diagonalTensor r d) x = ∑ i : V, d i * x i ^ r := by
  rw [eval_eq_sum_mul_contract hr]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [contract_diagonalTensor_apply hr]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; simp [pow_succ, mul_left_comm, mul_comm]

theorem eval_unitTensor [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (x : V → R) :
    eval (unitTensor r V) x = ∑ i : V, x i ^ r := by simp [unitTensor_def, eval_diagonalTensor hr]

/-- Contracting `allOnesTensor r V` (`1 ≤ r`) with `x` gives the constant `(∑ j, x j) ^ (r - 1)`. -/
theorem contract_allOnesTensor_apply {r : ℕ} (hr : 1 ≤ r) (x : V → R) (i : V) :
    contract (allOnesTensor r V) x i = (∑ j : V, x j) ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel, contract_apply_succ, allOnesTensor_apply, one_mul]
  simpa [Fintype.piFinset_univ] using (Fintype.prod_sum fun (_ : Fin k) (j : V) ↦ x j).symm

/-- Homogeneous form of `allOnesTensor r V` equals `(∑ j, x j) ^ r`. -/
theorem eval_allOnesTensor {r : ℕ} (x : V → R) :
    eval (allOnesTensor r V) x = (∑ j : V, x j) ^ r := by
  simp only [eval_def, allOnesTensor_apply, one_mul]
  simpa [Fintype.piFinset_univ] using (Fintype.prod_sum fun (_ : Fin r) (j : V) ↦ x j).symm

/-- Uncurried entry formula for Shao's general product `𝒜 ℬ` at head `i` and tail block `α`. -/
def generalMul {r k : ℕ} (A : Hypermatrix (r + 1) V R) (B : Hypermatrix (k + 1) V R)
    (i : V) (α : Fin r → Fin k → V) : R :=
  ∑ m : Fin r → V, A (Fin.cons i m) * ∏ j : Fin r, B (Fin.cons (m j) (α j))

theorem generalMul_def {r k : ℕ} (A : Hypermatrix (r + 1) V R) (B : Hypermatrix (k + 1) V R)
    (i : V) (α : Fin r → Fin k → V) :
    generalMul A B i α =
      ∑ m : Fin r → V, A (Fin.cons i m) * ∏ j : Fin r, B (Fin.cons (m j) (α j)) := rfl

/-- Shao's general product `𝒜 ℬ : Hypermatrix (r * k + 1) V R` bundled via `finProdFinEquiv`. -/
def generalMulTensor {r k : ℕ} (A : Hypermatrix (r + 1) V R) (B : Hypermatrix (k + 1) V R) :
    Hypermatrix (r * k + 1) V R :=
  fun m ↦ generalMul A B (m 0) (fun j l ↦ m (finProdFinEquiv (j, l)).succ)

theorem generalMulTensor_def {r k : ℕ} (A : Hypermatrix (r + 1) V R)
    (B : Hypermatrix (k + 1) V R) :
    generalMulTensor A B =
      fun m ↦ generalMul A B (m 0) (fun j l ↦ m (finProdFinEquiv (j, l)).succ) := rfl

@[simp, grind =] theorem generalMulTensor_apply {r k : ℕ} (A : Hypermatrix (r + 1) V R)
    (B : Hypermatrix (k + 1) V R) (m : Fin (r * k + 1) → V) :
    generalMulTensor A B m =
      generalMul A B (m 0) (fun j l ↦ m (finProdFinEquiv (j, l)).succ) := rfl

@[grind =] theorem generalMulTensor_cons {r k : ℕ} (A : Hypermatrix (r + 1) V R)
    (B : Hypermatrix (k + 1) V R) (i : V) (t : Fin (r * k) → V) :
    generalMulTensor A B (Fin.cons i t) =
      generalMul A B i (fun j l ↦ t (finProdFinEquiv (j, l))) := rfl

/-- Contracting `A` with `x` coincides with Shao's general product against `vecToTensor x`. -/
theorem generalMul_vecToTensor {r : ℕ} (A : Hypermatrix (r + 1) V R) (x : V → R) (i : V)
    (α : Fin r → Fin 0 → V) :
    generalMul A (vecToTensor x) i α = contract A x i := by
  simp [generalMul_def, contract_apply_succ]

/-- Expressing the homogeneous form `eval A x` via Shao's general product with `vecToTensor x`. -/
theorem eval_eq_sum_mul_generalMul_vecToTensor {r : ℕ} (A : Hypermatrix (r + 1) V R)
    (x : V → R) :
    eval A x = ∑ i : V, x i * generalMul A (vecToTensor x) i (fun _ ↦ Fin.elim0) := by
  rw [eval_eq_sum_mul_contract (Nat.succ_pos r)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [generalMul_vecToTensor]

end ContractionAndEval

section ContractionCommRing
variable {V R : Type*} [Fintype V] [CommRing R]

theorem contract_sub {r : ℕ} (A B : Hypermatrix r V R) (x : V → R) :
    contract (A - B) x = contract A x - contract B x := by
  cases r with | zero => simp | succ _ => funext i; simp [sub_mul, Finset.sum_sub_distrib]

theorem eval_sub {r : ℕ} (A B : Hypermatrix r V R) (x : V → R) :
    eval (A - B) x = eval A x - eval B x := by simp [eval_def, sub_mul, Finset.sum_sub_distrib]

end ContractionCommRing

section ContractionOrder
variable {V R : Type*} [Fintype V] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- Entrywise inequality `A ≤ B` implies `eval A x ≤ eval B x` on nonnegative vectors `x`. -/
theorem eval_mono {r : ℕ} {A B : Hypermatrix r V R} (hAB : ∀ m, A m ≤ B m)
    {x : V → R} (hx : ∀ i, 0 ≤ x i) : eval A x ≤ eval B x :=
  Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_right (hAB m) (Finset.prod_nonneg fun j _ ↦ hx (m j))

/-- Entrywise inequality `A ≤ B` implies `contract A x ≤ contract B x` on nonnegative `x`. -/
theorem contract_mono {r : ℕ} {A B : Hypermatrix r V R} (hAB : ∀ m, A m ≤ B m)
    {x : V → R} (hx : ∀ i, 0 ≤ x i) (i : V) : contract A x i ≤ contract B x i := by
  cases r with
  | zero => simp
  | succ _ =>
    exact Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (hAB _) (Finset.prod_nonneg fun j _ ↦ hx (m j))

theorem eval_nonneg {r : ℕ} {A : Hypermatrix r V R} (hA : A.IsNonneg)
    {x : V → R} (hx : ∀ i, 0 ≤ x i) : 0 ≤ eval A x := by
  simpa using eval_mono (A := 0) (B := A) hA hx

theorem contract_nonneg {r : ℕ} {A : Hypermatrix r V R} (hA : A.IsNonneg)
    {x : V → R} (hx : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ contract A x i := by
  simpa using contract_mono (A := 0) (B := A) hA hx i

end ContractionOrder

/-! ### Section 4: Direct / Kronecker product -/

section KroneckerBasic
variable {r : ℕ} {V W R : Type*}

/-- Direct (Kronecker) product `𝒜 ⊗ ℬ` of two order-`r` hypermatrices on `V` and `W`. -/
def kronecker [Mul R] (A : Hypermatrix r V R) (B : Hypermatrix r W R) :
    Hypermatrix r (V × W) R := fun m ↦ A (Prod.fst ∘ m) * B (Prod.snd ∘ m)

theorem kronecker_def [Mul R] (A : Hypermatrix r V R) (B : Hypermatrix r W R) :
    kronecker A B = fun m ↦ A (Prod.fst ∘ m) * B (Prod.snd ∘ m) := rfl

@[simp, grind =] theorem kronecker_apply [Mul R] (A : Hypermatrix r V R) (B : Hypermatrix r W R)
    (m : Fin r → V × W) :
    kronecker A B m = A (Prod.fst ∘ m) * B (Prod.snd ∘ m) := rfl

/-- Direct (Kronecker) product `x ⊗ y : V × W → R` of vectors `x : V → R` and `y : W → R`. -/
def kroneckerVec [Mul R] (x : V → R) (y : W → R) : V × W → R := fun p ↦ x p.1 * y p.2

theorem kroneckerVec_def [Mul R] (x : V → R) (y : W → R) :
    kroneckerVec x y = fun p ↦ x p.1 * y p.2 := rfl

@[simp, grind =] theorem kroneckerVec_apply [Mul R] (x : V → R) (y : W → R) (p : V × W) :
    kroneckerVec x y p = x p.1 * y p.2 := rfl

/-- Over `[NoZeroDivisors R]`, the Kronecker product of two nonzero vectors is nonzero. -/
theorem kroneckerVec_ne_zero [MulZeroClass R] [NoZeroDivisors R] {x : V → R} {y : W → R}
    (hx : x ≠ 0) (hy : y ≠ 0) : kroneckerVec x y ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hx; obtain ⟨j, hj⟩ := exists_coord_ne_zero hy
  exact fun h0 ↦ mul_ne_zero hi hj (congrFun h0 (i, j))

theorem IsSymmetric.kronecker [Mul R] {A : Hypermatrix r V R} {B : Hypermatrix r W R}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) : (kronecker A B).IsSymmetric :=
  fun σ m ↦ congrArg₂ (· * ·) (hA σ (Prod.fst ∘ m)) (hB σ (Prod.snd ∘ m))

theorem IsNonneg.kronecker [MulZeroClass R] [Preorder R] [PosMulMono R]
    {A : Hypermatrix r V R} {B : Hypermatrix r W R}
    (hA : A.IsNonneg) (hB : B.IsNonneg) : (kronecker A B).IsNonneg :=
  fun m ↦ mul_nonneg (hA (Prod.fst ∘ m)) (hB (Prod.snd ∘ m))

theorem powVec_kroneckerVec [CommMonoid R] (k : ℕ) (x : V → R) (y : W → R) :
    powVec k (kroneckerVec x y) = kroneckerVec (powVec k x) (powVec k y) :=
  funext fun ⟨_, _⟩ ↦ by simp [mul_pow]

theorem add_kronecker [Distrib R] (A₁ A₂ : Hypermatrix r V R) (B : Hypermatrix r W R) :
    kronecker (A₁ + A₂) B = kronecker A₁ B + kronecker A₂ B :=
  funext fun _ ↦ by simp [add_mul]

theorem kronecker_add [Distrib R] (A : Hypermatrix r V R) (B₁ B₂ : Hypermatrix r W R) :
    kronecker A (B₁ + B₂) = kronecker A B₁ + kronecker A B₂ :=
  funext fun _ ↦ by simp [mul_add]

theorem smul_kronecker {S : Type*} [Mul R] [SMul S R] [IsScalarTower S R R] (c : S)
    (A : Hypermatrix r V R) (B : Hypermatrix r W R) :
    kronecker (c • A) B = c • kronecker A B := funext fun _ ↦ by simp [smul_mul_assoc]

theorem kronecker_smul {S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R] (c : S)
    (A : Hypermatrix r V R) (B : Hypermatrix r W R) :
    kronecker A (c • B) = c • kronecker A B := funext fun _ ↦ by simp [mul_smul_comm]

theorem vecToTensor_kroneckerVec [Mul R] (x : V → R) (y : W → R) :
    vecToTensor (kroneckerVec x y) = kronecker (vecToTensor x) (vecToTensor y) := rfl

end KroneckerBasic

section KroneckerProducts
variable {V W R : Type*} [Fintype V] [Fintype W] [CommSemiring R]

/-- Mixed-product formula for Shao's uncurried general product under Kronecker products. -/
theorem generalMul_kronecker {r k : ℕ} (A₁ : Hypermatrix (r + 1) V R)
    (A₂ : Hypermatrix (r + 1) W R) (B₁ : Hypermatrix (k + 1) V R)
    (B₂ : Hypermatrix (k + 1) W R) (p : V × W) (α : Fin r → Fin k → V × W) :
    generalMul (kronecker A₁ A₂) (kronecker B₁ B₂) p α =
      generalMul A₁ B₁ p.1 (fun j ↦ Prod.fst ∘ α j) *
        generalMul A₂ B₂ p.2 (fun j ↦ Prod.snd ∘ α j) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin r) (fun _ ↦ V) (fun _ ↦ W)
  rw [generalMul_def, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [generalMul_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  have hfst : Prod.fst ∘ e.symm (m₁, m₂) = m₁ := rfl
  have hsnd : Prod.snd ∘ e.symm (m₁, m₂) = m₂ := rfl
  have hc (j : Fin r) : e.symm (m₁, m₂) j = (m₁ j, m₂ j) := rfl
  simp only [kronecker_apply, ← consIdx_def, fst_comp_consIdx, snd_comp_consIdx, hfst, hsnd, hc,
    Finset.prod_mul_distrib]
  ring

/-- Mixed-product law `(A₁ ⊗ A₂)(B₁ ⊗ B₂) = (A₁ B₁) ⊗ (A₂ B₂)` for `generalMulTensor`. -/
theorem generalMulTensor_kronecker {r k : ℕ} (A₁ : Hypermatrix (r + 1) V R)
    (A₂ : Hypermatrix (r + 1) W R) (B₁ : Hypermatrix (k + 1) V R)
    (B₂ : Hypermatrix (k + 1) W R) :
    generalMulTensor (kronecker A₁ A₂) (kronecker B₁ B₂) =
      kronecker (generalMulTensor A₁ B₁) (generalMulTensor A₂ B₂) :=
  funext fun m ↦ by
    simp only [generalMulTensor_apply, kronecker_apply, Function.comp_apply, generalMul_kronecker]
    rfl

/-- Contraction of a Kronecker product against a Kronecker vector factors as a Kronecker vector. -/
theorem contract_kronecker {r : ℕ} (A : Hypermatrix r V R) (B : Hypermatrix r W R)
    (x : V → R) (y : W → R) :
    contract (kronecker A B) (kroneckerVec x y) = kroneckerVec (contract A x) (contract B y) := by
  cases r with
  | zero => funext p; simp
  | succ _ =>
    funext p
    rw [← generalMul_vecToTensor (kronecker A B) (kroneckerVec x y) p (fun _ ↦ Fin.elim0),
      vecToTensor_kroneckerVec, generalMul_kronecker, generalMul_vecToTensor,
      generalMul_vecToTensor, kroneckerVec_apply]

/-- Homogeneous evaluation of a Kronecker product on a Kronecker vector multiplies evaluations. -/
theorem eval_kronecker {r : ℕ} (A : Hypermatrix r V R) (B : Hypermatrix r W R)
    (x : V → R) (y : W → R) :
    eval (kronecker A B) (kroneckerVec x y) = eval A x * eval B y := by
  let e := Equiv.arrowProdEquivProdArrow (Fin r) (fun _ ↦ V) (fun _ ↦ W)
  rw [eval_def, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [eval_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  have hfst : Prod.fst ∘ e.symm (m₁, m₂) = m₁ := rfl
  have hsnd : Prod.snd ∘ e.symm (m₁, m₂) = m₂ := rfl
  have hprod : (∏ j : Fin r, kroneckerVec x y (e.symm (m₁, m₂) j)) =
      (∏ j : Fin r, x (m₁ j)) * (∏ j : Fin r, y (m₂ j)) := by rw [← Finset.prod_mul_distrib]; rfl
  rw [kronecker_apply, hfst, hsnd, hprod]; ring

end KroneckerProducts

/-! ### Section 5: Eigenpairs, Kronecker eigenpair theorem, and complex spectral radius -/

section Eigenpairs
variable {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]

/-- `x : V → R` is an H-eigenvector (Qi–Lim eigenvector) of `A` with eigenvalue `μ : R` if
`x ≠ 0` and `contract A x = μ • powVec (r - 1) x`. -/
def IsEigenvector (A : Hypermatrix r V R) (μ : R) (x : V → R) : Prop :=
  x ≠ 0 ∧ contract A x = μ • powVec (r - 1) x

theorem isEigenvector_def (A : Hypermatrix r V R) (μ : R) (x : V → R) :
    A.IsEigenvector μ x = (x ≠ 0 ∧ contract A x = μ • powVec (r - 1) x) := rfl

@[simp, grind =] theorem isEigenvector_iff (A : Hypermatrix r V R) (μ : R) (x : V → R) :
    A.IsEigenvector μ x ↔ x ≠ 0 ∧ contract A x = μ • powVec (r - 1) x := Iff.rfl

/-- `μ : R` is an eigenvalue of `A` if `A` admits an eigenvector corresponding to `μ`. -/
def IsEigenvalue (A : Hypermatrix r V R) (μ : R) : Prop := ∃ x : V → R, A.IsEigenvector μ x

theorem isEigenvalue_def (A : Hypermatrix r V R) (μ : R) :
    A.IsEigenvalue μ = ∃ x : V → R, A.IsEigenvector μ x := rfl

@[simp, grind =] theorem isEigenvalue_iff (A : Hypermatrix r V R) (μ : R) :
    A.IsEigenvalue μ ↔ ∃ x : V → R, A.IsEigenvector μ x := Iff.rfl

theorem IsEigenvector.isEigenvalue {A : Hypermatrix r V R} {μ : R} {x : V → R}
    (hx : A.IsEigenvector μ x) : A.IsEigenvalue μ := ⟨x, hx⟩

/-- Scaling an eigenvector `x` of `A` (`1 ≤ r`) by a nonzero scalar preserves the eigenpair. -/
theorem IsEigenvector.smul [NoZeroDivisors R] (hr : 1 ≤ r) {A : Hypermatrix r V R} {μ c : R}
    (hc : c ≠ 0) {x : V → R} (hx : A.IsEigenvector μ x) : A.IsEigenvector μ (c • x) := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hx.1
  exact ⟨fun h0 ↦ mul_ne_zero hc hi (congrFun h0 i),
    by rw [contract_smul_right hr, hx.2, powVec_smul, smul_comm]⟩

/-- For `1 ≤ r`, any eigenvector `x` of `A` with eigenvalue `μ` satisfies
`eval A x = μ * ∑ i, x i ^ r`. -/
theorem IsEigenvector.eval_eq (hr : 1 ≤ r) {A : Hypermatrix r V R} {μ : R} {x : V → R}
    (hx : A.IsEigenvector μ x) : eval A x = μ * ∑ i : V, x i ^ r := by
  rw [eval_eq_sum_mul_contract hr, hx.2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, powVec_apply, pow_succ]; ring

end Eigenpairs

section KroneckerEigenpairs
variable {r : ℕ} {V W R : Type*} [Fintype V] [Fintype W] [CommSemiring R] [NoZeroDivisors R]

/-- **Kronecker eigenpair multiplicativity**: if `A` has eigenpair `(λ, u)` and `B` has eigenpair
`(μ, v)`, then `kronecker A B` has eigenpair `(λ * μ, kroneckerVec u v)`. -/
theorem IsEigenvector.kronecker {A : Hypermatrix r V R} {B : Hypermatrix r W R}
    {lam mu : R} {u : V → R} {v : W → R}
    (hu : A.IsEigenvector lam u) (hv : B.IsEigenvector mu v) :
    (kronecker A B).IsEigenvector (lam * mu) (kroneckerVec u v) :=
  ⟨kroneckerVec_ne_zero hu.1 hv.1, by
    rw [contract_kronecker, hu.2, hv.2, powVec_kroneckerVec]
    funext ⟨_, _⟩; simp only [kroneckerVec_apply, Pi.smul_apply, smul_eq_mul]; ring⟩

/-- **Kronecker eigenvalue multiplicativity**: the product of an eigenvalue of `A` and an
eigenvalue of `B` is an eigenvalue of `kronecker A B`. -/
theorem IsEigenvalue.kronecker {A : Hypermatrix r V R} {B : Hypermatrix r W R}
    {lam mu : R} (hA : A.IsEigenvalue lam) (hB : B.IsEigenvalue mu) :
    (kronecker A B).IsEigenvalue (lam * mu) := by
  rcases hA with ⟨u, hu⟩; rcases hB with ⟨v, hv⟩; exact ⟨kroneckerVec u v, hu.kronecker hv⟩

end KroneckerEigenpairs

section ComplexSpectralRadius
variable {r : ℕ} {V : Type*}

/-- Complexification of a real order-`r` hypermatrix `A : Hypermatrix r V ℝ`. -/
def toComplex (A : Hypermatrix r V ℝ) : Hypermatrix r V ℂ := fun m ↦ (A m : ℂ)

theorem toComplex_def (A : Hypermatrix r V ℝ) : A.toComplex = fun m ↦ (A m : ℂ) := rfl

@[simp, grind =] theorem toComplex_apply (A : Hypermatrix r V ℝ) (m : Fin r → V) :
    A.toComplex m = (A m : ℂ) := rfl

variable [Fintype V]

theorem contract_toComplex (A : Hypermatrix r V ℝ) (x : V → ℝ) (i : V) :
    contract (R := ℂ) (toComplex A) (fun j ↦ (x j : ℂ)) i = ((contract (R := ℝ) A x i) : ℂ) := by
  cases r with | zero => simp | succ _ => simp [contract_apply_succ]

/-- A real eigenpair of `A` embeds as a complex eigenpair of `toComplex A`. -/
theorem IsEigenvector.toComplex {A : Hypermatrix r V ℝ} {μ : ℝ} {x : V → ℝ}
    (hx : A.IsEigenvector μ x) :
    IsEigenvector (R := ℂ) (Hypermatrix.toComplex A) (μ : ℂ) (fun j ↦ (x j : ℂ)) :=
  ⟨fun h0 ↦ hx.1 (funext fun j ↦ Complex.ofReal_injective (congrFun h0 j)),
   funext fun i ↦ by rw [contract_toComplex, hx.2]; simp⟩

/-- Every real eigenvalue of `A` is a complex eigenvalue of `toComplex A`. -/
theorem IsEigenvalue.toComplex {A : Hypermatrix r V ℝ} {μ : ℝ} (hμ : A.IsEigenvalue μ) :
    IsEigenvalue (R := ℂ) (Hypermatrix.toComplex A) (μ : ℂ) := by
  rcases hμ with ⟨x, hx⟩; exact ⟨_, hx.toComplex⟩

/-- Complex spectral radius `ρ(𝒜) = sup { ‖μ‖ | μ ∈ σ_ℂ(𝒜) }` of a real hypermatrix `A`. -/
noncomputable def spectralRadius (A : Hypermatrix r V ℝ) : ℝ :=
  sSup { t : ℝ | ∃ μ : ℂ, IsEigenvalue (R := ℂ) (toComplex A) μ ∧ t = ‖μ‖ }

theorem spectralRadius_def (A : Hypermatrix r V ℝ) :
    A.spectralRadius =
      sSup { t : ℝ | ∃ μ : ℂ, IsEigenvalue (R := ℂ) (toComplex A) μ ∧ t = ‖μ‖ } := rfl

/-- The spectral radius of any real hypermatrix is nonnegative. -/
theorem spectralRadius_nonneg (A : Hypermatrix r V ℝ) : 0 ≤ A.spectralRadius :=
  Real.sSup_nonneg (by rintro _ ⟨μ, -, rfl⟩; exact norm_nonneg μ)

/-- Entrywise `ℓ_1` bound: if `1 ≤ r` and `z` is a complex eigenvector of `toComplex A` with
eigenvalue `μ`, then `‖μ‖ ≤ ∑ m : Fin r → V, |A m|`. -/
theorem norm_le_sum_abs_of_isEigenvector_toComplex (hr : 1 ≤ r) {A : Hypermatrix r V ℝ}
    {μ : ℂ} {z : V → ℂ} (hz : IsEigenvector (R := ℂ) (toComplex A) μ z) :
    ‖μ‖ ≤ ∑ m : Fin r → V, |A m| := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨i₁, hi₁⟩ := exists_coord_ne_zero hz.1
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ ‖z j‖) ⟨i₁, Finset.mem_univ i₁⟩
  have hpk : 0 < ‖z i₀‖ ^ k :=
    pow_pos (lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hmax i₁ (Finset.mem_univ i₁))) k
  have heq := congrFun hz.2 i₀
  simp only [Nat.add_sub_cancel, contract_apply_succ, toComplex_apply, Pi.smul_apply, smul_eq_mul,
    powVec_apply] at heq
  set S : ℝ := ∑ m : Fin k → V, |A (Fin.cons i₀ m)|
  have hnorm : ‖μ‖ * ‖z i₀‖ ^ k ≤ S * ‖z i₀‖ ^ k := by
    calc ‖μ‖ * ‖z i₀‖ ^ k = ‖μ * z i₀ ^ k‖ := by rw [norm_mul, norm_pow]
      _ = ‖∑ m : Fin k → V, (A (Fin.cons i₀ m) : ℂ) * ∏ j : Fin k, z (m j)‖ := by rw [heq]
      _ ≤ ∑ m : Fin k → V, ‖(A (Fin.cons i₀ m) : ℂ) * ∏ j : Fin k, z (m j)‖ := norm_sum_le _ _
      _ ≤ ∑ m : Fin k → V, |A (Fin.cons i₀ m)| * ‖z i₀‖ ^ k := Finset.sum_le_sum fun m _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc (∏ j : Fin k, ‖z (m j)‖) ≤ ∏ _j : Fin k, ‖z i₀‖ := by
                gcongr with j; exact hmax (m j) (Finset.mem_univ _)
            _ = ‖z i₀‖ ^ k := by simp
      _ = S * ‖z i₀‖ ^ k := (Finset.sum_mul _ _ _).symm
  have hrow : S ≤ ∑ m : Fin (k + 1) → V, |A m| := by
    rw [← Equiv.sum_comp equivCons, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun i : V ↦ ∑ m : Fin k → V, |A (equivCons (i, m))|)
      (fun i _ ↦ Finset.sum_nonneg fun m _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
  exact (le_of_mul_le_mul_right hnorm hpk).trans hrow

/-- For `1 ≤ r`, the set of moduli of complex eigenvalues of `toComplex A` is bounded above. -/
theorem bddAbove_norm_eigenvalues (hr : 1 ≤ r) (A : Hypermatrix r V ℝ) :
    BddAbove { t : ℝ | ∃ μ : ℂ, IsEigenvalue (R := ℂ) (toComplex A) μ ∧ t = ‖μ‖ } :=
  ⟨∑ m : Fin r → V, |A m|, by
    rintro _ ⟨μ, ⟨z, hz⟩, rfl⟩; exact norm_le_sum_abs_of_isEigenvector_toComplex hr hz⟩

/-- Every complex eigenvalue `μ` of `toComplex A` (`1 ≤ r`) satisfies `‖μ‖ ≤ A.spectralRadius`. -/
theorem norm_le_spectralRadius (hr : 1 ≤ r) {A : Hypermatrix r V ℝ} {μ : ℂ}
    (hμ : IsEigenvalue (R := ℂ) (toComplex A) μ) : ‖μ‖ ≤ A.spectralRadius :=
  le_csSup (bddAbove_norm_eigenvalues hr A) ⟨μ, hμ, rfl⟩

/-- Every real eigenvalue `μ` of `A` (`1 ≤ r`) satisfies `|μ| ≤ A.spectralRadius`. -/
theorem abs_le_spectralRadius (hr : 1 ≤ r) {A : Hypermatrix r V ℝ} {μ : ℝ}
    (hμ : A.IsEigenvalue μ) : |μ| ≤ A.spectralRadius := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using norm_le_spectralRadius hr hμ.toComplex

end ComplexSpectralRadius

/-! ### Section 6: Orthants, nonnegative `ℓ_r` unit sphere, continuity, and derivative -/

section OrthantsAndSphere

/-- The nonnegative orthant `ℝ₊^V = { x : V → ℝ | ∀ i, 0 ≤ x i }`. -/
def nonnegOrthant (V : Type*) : Set (V → ℝ) := { x | ∀ i : V, 0 ≤ x i }

theorem nonnegOrthant_def (V : Type*) : nonnegOrthant V = { x | ∀ i, 0 ≤ x i } := rfl

@[simp, grind =] theorem mem_nonnegOrthant {V : Type*} {x : V → ℝ} :
    x ∈ nonnegOrthant V ↔ ∀ i : V, 0 ≤ x i := Iff.rfl

/-- The strictly positive orthant `ℝ_{++}^V = { x : V → ℝ | ∀ i, 0 < x i }`. -/
def posOrthant (V : Type*) : Set (V → ℝ) := { x | ∀ i : V, 0 < x i }

theorem posOrthant_def (V : Type*) : posOrthant V = { x | ∀ i, 0 < x i } := rfl

@[simp, grind =] theorem mem_posOrthant {V : Type*} {x : V → ℝ} :
    x ∈ posOrthant V ↔ ∀ i : V, 0 < x i := Iff.rfl

theorem posOrthant_subset_nonnegOrthant (V : Type*) : posOrthant V ⊆ nonnegOrthant V :=
  fun _ hx i ↦ (hx i).le

/-- Nonnegative `ℓ_r` unit sphere `{ x : V → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ^ r = 1 }`. -/
def unitSphereNonneg (r : ℕ) (V : Type*) [Fintype V] : Set (V → ℝ) :=
  { x | (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i ^ r = 1 }

theorem unitSphereNonneg_def (r : ℕ) (V : Type*) [Fintype V] :
    unitSphereNonneg r V = { x | (∀ i, 0 ≤ x i) ∧ ∑ i : V, x i ^ r = 1 } := rfl

@[simp, grind =] theorem mem_unitSphereNonneg {r : ℕ} {V : Type*} [Fintype V] {x : V → ℝ} :
    x ∈ unitSphereNonneg r V ↔ (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i ^ r = 1 := Iff.rfl

/-- The constant vector `(|V|)^{-1/r} mathbf{1}` on `V`. -/
noncomputable def uniformVec (r : ℕ) (V : Type*) [Fintype V] : V → ℝ :=
  fun _ ↦ (Fintype.card V : ℝ) ^ (-(1 : ℝ) / (r : ℝ))

theorem uniformVec_def (r : ℕ) (V : Type*) [Fintype V] :
    uniformVec r V = fun _ ↦ (Fintype.card V : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) := rfl

@[simp, grind =] theorem uniformVec_apply (r : ℕ) (V : Type*) [Fintype V] (i : V) :
    uniformVec r V i = (Fintype.card V : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) := rfl

theorem uniformVec_mem_posOrthant {r : ℕ} {V : Type*} [Fintype V] [Nonempty V] :
    uniformVec r V ∈ posOrthant V :=
  fun _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _

/-- When `V` is nonempty and `1 ≤ r`, `uniformVec r V` lies on `unitSphereNonneg r V`. -/
theorem uniformVec_mem_unitSphereNonneg {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 1 ≤ r) : uniformVec r V ∈ unitSphereNonneg r V := by
  refine ⟨posOrthant_subset_nonnegOrthant V uniformVec_mem_posOrthant, ?_⟩
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [uniformVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Real.rpow_natCast, ← Real.rpow_mul hcard.le]
  rw [div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one,
    mul_inv_cancel₀ hcard.ne']

theorem kroneckerVec_mem_nonnegOrthant {V W : Type*} {x : V → ℝ} {y : W → ℝ}
    (hx : x ∈ nonnegOrthant V) (hy : y ∈ nonnegOrthant W) :
    kroneckerVec x y ∈ nonnegOrthant (V × W) := fun p ↦ mul_nonneg (hx p.1) (hy p.2)

theorem kroneckerVec_mem_posOrthant {V W : Type*} {x : V → ℝ} {y : W → ℝ}
    (hx : x ∈ posOrthant V) (hy : y ∈ posOrthant W) :
    kroneckerVec x y ∈ posOrthant (V × W) := fun p ↦ mul_pos (hx p.1) (hy p.2)

/-- `kroneckerVec` maps pairs on `unitSphereNonneg r` to `unitSphereNonneg r (V × W)`. -/
theorem kroneckerVec_mem_unitSphereNonneg {r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {x : V → ℝ} {y : W → ℝ}
    (hx : x ∈ unitSphereNonneg r V) (hy : y ∈ unitSphereNonneg r W) :
    kroneckerVec x y ∈ unitSphereNonneg r (V × W) := by
  refine ⟨kroneckerVec_mem_nonnegOrthant hx.1 hy.1, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [kroneckerVec_apply, mul_pow, ← Finset.mul_sum, hy.2, mul_one, hx.2]

theorem ne_zero_of_mem_unitSphereNonneg {r : ℕ} {V : Type*} [Fintype V] (hr : 1 ≤ r)
    {x : V → ℝ} (hx : x ∈ unitSphereNonneg r V) : x ≠ 0 := fun hx0 ↦ by
  have hsum := hx.2; rw [hx0] at hsum; simp [zero_pow (by omega : r ≠ 0)] at hsum

private lemma le_one_of_mem_unitSphereNonneg {r : ℕ} {V : Type*} [Fintype V] (hr : 1 ≤ r)
    {x : V → ℝ} (hx : x ∈ unitSphereNonneg r V) (i : V) : x i ≤ 1 := by
  have hpow : x i ^ r ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx.1 j) r) (Finset.mem_univ i)).trans_eq hx.2
  by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by omega : r ≠ 0)]

/-- For `1 ≤ r`, `unitSphereNonneg r V` is compact in `V → ℝ`. -/
theorem isCompact_unitSphereNonneg {r : ℕ} (hr : 1 ≤ r) (V : Type*) [Fintype V] :
    IsCompact (unitSphereNonneg r V) := by
  have hclosed : IsClosed (unitSphereNonneg r V) := by
    have hset : unitSphereNonneg r V =
        (⋂ i : V, { x : V → ℝ | 0 ≤ x i }) ∩ { x : V → ℝ | ∑ i : V, x i ^ r = 1 } := by ext; simp
    rw [hset]
    exact IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (by fun_prop) continuous_const)
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : V ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hclosed fun _ hx i _ ↦ ⟨hx.1 i, le_one_of_mem_unitSphereNonneg hr hx i⟩

/-- For `1 ≤ r` and `[Nonempty V]`, `unitSphereNonneg r V` is nonempty. -/
theorem nonempty_unitSphereNonneg {r : ℕ} (hr : 1 ≤ r) (V : Type*) [Fintype V] [Nonempty V] :
    (unitSphereNonneg r V).Nonempty := ⟨uniformVec r V, uniformVec_mem_unitSphereNonneg hr⟩

/-- Continuity of the degree-`r` homogeneous form `x ↦ eval A x` on `V → ℝ`. -/
@[fun_prop] theorem continuous_eval {r : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix r V ℝ) :
    Continuous (eval A) := by unfold eval; fun_prop

/-- Exact single-variable coordinate directional derivative of `eval A` along `Pi.single i 1`:
for symmetric `A` of order `1 ≤ r`, `d/dt|_{t = 0} eval A (x + t • e_i) = r * contract A x i`. -/
theorem hasDerivAt_eval_add_smul_single {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) {A : Hypermatrix r V ℝ} (hA : A.IsSymmetric) (x : V → ℝ) (i : V) :
    HasDerivAt (fun t : ℝ ↦ eval A (x + t • Pi.single i 1)) ((r : ℝ) * contract A x i) 0 := by
  let e : V → ℝ := Pi.single i 1
  let δ : V → ℝ := fun j ↦ if j = i then (1 : ℝ) else 0
  have hcoord (j : V) : HasDerivAt (fun t : ℝ ↦ (x + t • e) j) (δ j) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ]
    by_cases hji : j = i
    · subst hji; simpa [e] using (hasDerivAt_id (0 : ℝ)).const_add (x j)
    · simp only [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hji (1 : ℝ), mul_zero, add_zero, hji,
        ↓reduceIte, e]
      exact hasDerivAt_const 0 (x j)
  have hprod (m : Fin r → V) :
      HasDerivAt (fun t : ℝ ↦ ∏ k : Fin r, (x + t • e) (m k))
        (∑ k : Fin r, (∏ l ∈ Finset.univ.erase k, x (m l)) * δ (m k)) 0 := by
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun k (t : ℝ) ↦ (x + t • e) (m k)) (f' := fun k ↦ δ (m k)) fun k _ ↦ hcoord (m k)
  have hsum : HasDerivAt (fun t : ℝ ↦ eval A (x + t • e))
      (∑ m : Fin r → V, A m * ∑ k : Fin r, (∏ l ∈ Finset.univ.erase k, x (m l)) * δ (m k)) 0 := by
    simp only [eval_def]; exact HasDerivAt.fun_sum fun m _ ↦ (hprod m).const_mul (A m)
  refine hsum.congr_deriv ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hmode (k : Fin r) :
      (∑ m : Fin r → V, A m * ((∏ l ∈ Finset.univ.erase k, x (m l)) * δ (m k))) =
        contract A x i := by
    let σ : Equiv.Perm (Fin r) := Equiv.swap ⟨0, hr⟩ k
    rw [← Equiv.sum_comp (permIdxEquiv σ), contract_apply_of_pos hr]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hσk : (permIdxEquiv σ m) k = m ⟨0, hr⟩ := by simp [permIdxEquiv, σ]
    rw [show A (permIdxEquiv σ m) = A m from hA σ m]
    by_cases hm0 : m ⟨0, hr⟩ = i
    · have hmk : (permIdxEquiv σ m) k = i := hσk.trans hm0
      simp only [δ, hmk, hm0, ↓reduceIte, mul_one]; congr 1
      exact prod_erase_swap Finset.univ ⟨0, hr⟩ k (Finset.mem_univ _) (Finset.mem_univ _) (x ∘ m)
    · simp [δ, show (permIdxEquiv σ m) k ≠ i from fun hc ↦ hm0 (hσk.symm.trans hc), hm0]
  simp_rw [hmode]; simp [Finset.sum_const, nsmul_eq_mul]

end OrthantsAndSphere

/-! ### Section 7: Concrete `[Nontrivial]` witnesses on `Fin 2` -/

section Witnesses

/-- Asymmetric order-`2` hypermatrix on `Fin 2` with a single negative entry `-1` at `![0, 1]`. -/
def asymmNegWitness : Hypermatrix 2 (Fin 2) ℝ := fun m ↦ if m 0 = 0 ∧ m 1 = 1 then -1 else 0

theorem asymmNegWitness_def :
    asymmNegWitness = fun m : Fin 2 → Fin 2 ↦ if m 0 = 0 ∧ m 1 = 1 then (-1 : ℝ) else 0 := rfl

@[simp, grind =] theorem asymmNegWitness_apply (m : Fin 2 → Fin 2) :
    asymmNegWitness m = if m 0 = 0 ∧ m 1 = 1 then -1 else 0 := rfl

theorem not_isSymmetric_asymmNegWitness : ¬ asymmNegWitness.IsSymmetric := fun h ↦ by
  have h01 := h (Equiv.swap 0 1) ![0, 1]; norm_num [asymmNegWitness_apply] at h01

theorem not_isNonneg_asymmNegWitness : ¬ asymmNegWitness.IsNonneg := fun h ↦ by
  have h01 := h ![0, 1]; norm_num [asymmNegWitness_apply] at h01

theorem exists_isSymmetric_fin_two : ∃ A : Hypermatrix 2 (Fin 2) ℝ, A.IsSymmetric :=
  ⟨unitTensor 2 (Fin 2), isSymmetric_unitTensor 2 (Fin 2)⟩

theorem exists_not_isSymmetric_fin_two : ∃ A : Hypermatrix 2 (Fin 2) ℝ, ¬ A.IsSymmetric :=
  ⟨asymmNegWitness, not_isSymmetric_asymmNegWitness⟩

theorem exists_isNonneg_fin_two : ∃ A : Hypermatrix 2 (Fin 2) ℝ, A.IsNonneg :=
  ⟨unitTensor 2 (Fin 2), isNonneg_unitTensor 2 (Fin 2)⟩

theorem exists_not_isNonneg_fin_two : ∃ A : Hypermatrix 2 (Fin 2) ℝ, ¬ A.IsNonneg :=
  ⟨asymmNegWitness, not_isNonneg_asymmNegWitness⟩

theorem isEigenvector_diagonal_fin_two_e0 :
    (diagonalTensor 2 ![(1 : ℝ), 2]).IsEigenvector 1 ![1, 0] :=
  ⟨fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
   funext fun i ↦ by rw [contract_diagonalTensor_apply (by decide)]; fin_cases i <;> simp⟩

theorem not_isEigenvector_diagonal_fin_two_ones :
    ¬ (diagonalTensor 2 ![(1 : ℝ), 2]).IsEigenvector 1 ![1, 1] := fun h ↦ by
  have h1 := congrFun h.2 1; rw [contract_diagonalTensor_apply (by decide)] at h1; norm_num at h1

theorem not_isEigenvalue_diagonal_fin_two_three :
    ¬ (diagonalTensor 2 ![(1 : ℝ), 2]).IsEigenvalue 3 := by
  rintro ⟨x, hne, heq⟩; have h0 := congrFun heq 0; have h1 := congrFun heq 1
  rw [contract_diagonalTensor_apply (by decide)] at h0 h1
  simp only [show 2 - 1 = 1 from rfl, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul, powVec_apply] at h0 h1
  exact hne (funext fun i ↦ by fin_cases i <;> (dsimp; linarith))

theorem exists_isEigenvector_fin_two :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ) (μ : ℝ) (x : Fin 2 → ℝ), A.IsEigenvector μ x :=
  ⟨diagonalTensor 2 ![1, 2], 1, ![1, 0], isEigenvector_diagonal_fin_two_e0⟩

theorem exists_not_isEigenvector_fin_two :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ) (μ : ℝ) (x : Fin 2 → ℝ), ¬ A.IsEigenvector μ x :=
  ⟨diagonalTensor 2 ![1, 2], 1, ![1, 1], not_isEigenvector_diagonal_fin_two_ones⟩

theorem exists_isEigenvalue_fin_two :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ) (μ : ℝ), A.IsEigenvalue μ :=
  ⟨diagonalTensor 2 ![1, 2], 1, isEigenvector_diagonal_fin_two_e0.isEigenvalue⟩

theorem exists_not_isEigenvalue_fin_two :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ) (μ : ℝ), ¬ A.IsEigenvalue μ :=
  ⟨diagonalTensor 2 ![1, 2], 3, not_isEigenvalue_diagonal_fin_two_three⟩

end Witnesses

end Hypermatrix
