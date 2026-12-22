module

public import PaperLib.Combinatorics.Additive.LinearFormSidon.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Form Contractions, Single-Element Extensions, and Lacunary Sidon Sets

Contraction and translate machinery for linear forms, Nathanson's single-element extension theorem
for $\varphi$-Sidon sets, finite forbidden-extension cardinality bounds over `ℤ`, and lacunary
growth criteria for infinite integer $\varphi$-Sidon sequences, following Nathanson
(*Sidon sets for linear forms*, 2021) and Sándor--Yang--Zhou (2021).

Given a linear form with coefficients `c : ι → R` and a subset `J : Finset ι`, the contraction
`PaperLib.Finset.contractCoeff c J` restricts `c` to `J`, yielding the contracted image
`PaperLib.Set.linearFormContractImage c J A` ($\varphi_J(A)$) and translated contracted image
`PaperLib.Set.linearFormTranslate c J A b` ($\Phi_J(A, b) = \varphi_J(A) + (\sum_{j \in J^c}
c_j) b$). Nathanson's extension criterion characterizes when `insert b A` is `c`-Sidon in terms of
pairwise disjointness of the family `J ↦ PaperLib.Set.linearFormTranslate c J A b`. Under
property $N$ (`PaperLib.Finset.HasPropertyN`) over `ℤ`, each pair `J₁ ≠ J₂` produces at most
`A.card ^ (J₁.card + J₂.card)` forbidden integers `b`, leading to the
`(4^h - 2^h) |A|^{2h - 1} + |A|` forbidden-extension bound and lacunary Sidon criteria.

## Main declarations

* `PaperLib.Finset.contractCoeff`, `PaperLib.Set.linearFormContractImage`,
  `PaperLib.Set.linearFormTranslate`: restriction of `c` to `J : Finset ι`, contracted image
  $\varphi_J(A)$, and translated contracted image $\Phi_J(A, b)$, together with
  `PaperLib.Set.IsLinearFormSidon.contract`.
* `PaperLib.Set.linearFormImage_insert_eq_iUnion`,
  `PaperLib.Set.IsLinearFormSidon.pairwise_disjoint_linearFormTranslate`,
  `PaperLib.Set.isLinearFormSidon_insert_of_pairwise_disjoint`,
  `PaperLib.Set.isLinearFormSidon_insert_iff`: Nathanson's single-element decomposition and
  extension characterization for `insert b A`.
* `PaperLib.Finset.forbiddenLinearFormExtensions`,
  `PaperLib.Finset.card_forbiddenLinearFormExtensions_le`,
  `PaperLib.Finset.card_forbiddenLinearFormExtensions_lt`,
  `PaperLib.Set.finite_forbidden_linearFormSidon`,
  `PaperLib.Set.ncard_forbidden_linearFormSidon_le`,
  `PaperLib.Set.ncard_forbidden_linearFormSidon_lt`,
  `PaperLib.Finset.exists_extension_isLinearFormSidon_abs_sub_lt`: explicit finite set of
  forbidden integer extensions, its sharp cardinality bounds, and existence of valid extensions near
  any target `z`.
* `PaperLib.Nat.four_pow_mul_pow_add_lt_pow_four_mul`,
  `PaperLib.Int.four_pow_mul_pow_add_lt_pow_four_mul`: polynomial perturbation step bound
  `4^h * n^(2h - 1) + n < (n + 1)^(4h)` for `0 < h`, `0 < n`.
* `PaperLib.Set.lacunary_sup_isLinearFormSidon`,
  `PaperLib.Set.perturbation_lt_lacunary_and_infinite_isLinearFormSidon`,
  `PaperLib.Set.strictMono_and_isLinearFormSidon_range_of_lacunary`,
  `PaperLib.Set.isLinearFormSidon_range_of_lacunary`,
  `PaperLib.Set.strictMono_and_isLinearFormSidon_range_of_perturbation_lt`: lacunary and
  perturbation-tube $\varphi$-Sidon criteria for sequences `ℕ+ → ℤ`.

## References

* M. B. Nathanson, *Sidon sets for linear forms*, J. Number Theory (2021),
  `doi:10.1016/j.jnt.2021.11.011`.
* C. Sándor, Q.-H. Yang, and G.-L. Zhou, *On Sidon sets for linear forms*, J. Number Theory
  244 (2023), 266–284 (`arXiv:2112.11906`).
* Csaba Sándor, Quan-Hui Yang, Jun-Yu Zhou, *Note on a problem of Nathanson related to the
  $\varphi$-Sidon set*, arXiv:2111.15485 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

/-! ### Contractions and translated contracted images -/

namespace PaperLib.Finset

open _root_.Finset

section ContractCoeff

/-- Restrict a coefficient family `c : ι → R` to a finite subset `J : Finset ι`, viewed as a
coefficient family on the subtype `J`. -/
@[expose] def contractCoeff {ι R : Type*} (c : ι → R) (J : Finset ι) : J → R :=
  fun j ↦ c j

/-- Unfolding formula for `PaperLib.Finset.contractCoeff`. -/
theorem contractCoeff_def {ι R : Type*} (c : ι → R) (J : Finset ι) :
    contractCoeff c J = fun j : J ↦ c j :=
  rfl

/-- Evaluating `PaperLib.Finset.contractCoeff c J` at `j : J` yields `c j`. -/
@[grind =]
theorem contractCoeff_apply {ι R : Type*} (c : ι → R) (J : Finset ι) (j : J) :
    contractCoeff c J j = c j :=
  rfl

/-- Evaluating the contracted linear form on the restriction of `x : ι → V` to `J` equals
`∑ j ∈ J, c j • x j`. -/
theorem linearFormEval_contractCoeff_comp {ι R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (c : ι → R) (J : Finset ι) (x : ι → V) :
    linearFormEval (contractCoeff c J) (fun j : J ↦ x j) = ∑ j ∈ J, c j • x j := by
  rw [linearFormEval_def]
  exact sum_coe_sort J (fun j ↦ c j • x j)

end ContractCoeff

end PaperLib.Finset

namespace PaperLib.Set

open _root_.Set

section ContractImage

variable {ι R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- The contracted linear-form image $\varphi_J(A)$ of `A : Set V` along `J : Finset ι`, defined as
`PaperLib.Set.linearFormImage (PaperLib.Finset.contractCoeff c J) A`. -/
@[expose] def linearFormContractImage (c : ι → R) (J : Finset ι) (A : Set V) : Set V :=
  linearFormImage (PaperLib.Finset.contractCoeff c J) A

/-- Unfolding formula for `PaperLib.Set.linearFormContractImage`. -/
@[grind =]
theorem linearFormContractImage_def (c : ι → R) (J : Finset ι) (A : Set V) :
    linearFormContractImage c J A = linearFormImage (PaperLib.Finset.contractCoeff c J) A :=
  rfl

/-- Membership characterization for `PaperLib.Set.linearFormContractImage c J A`. -/
@[grind =]
theorem mem_linearFormContractImage_iff {c : ι → R} {J : Finset ι} {A : Set V} {v : V} :
    v ∈ linearFormContractImage c J A ↔
      ∃ x : J → V, (∀ j : J, x j ∈ A) ∧
        PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J) x = v := by
  rw [linearFormContractImage_def, mem_linearFormImage_iff]

/-- The contracted linear-form image along the empty index subset is `{0}`. -/
@[simp]
theorem linearFormContractImage_empty (c : ι → R) (A : Set V) :
    linearFormContractImage c (∅ : Finset ι) A = {0} := by
  ext v
  rw [mem_linearFormContractImage_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, _, rfl⟩
    exact PaperLib.Finset.linearFormEval_isEmpty (PaperLib.Finset.contractCoeff c ∅) x
  · rintro rfl
    exact ⟨0, fun j ↦ (_root_.Finset.notMem_empty j.val j.property).elim,
      PaperLib.Finset.linearFormEval_isEmpty (PaperLib.Finset.contractCoeff c ∅) 0⟩

/-- Over a `Fintype` index set `ι`, contracting along `Finset.univ` recovers
`PaperLib.Set.linearFormImage c A`. -/
@[simp]
theorem linearFormContractImage_univ [Fintype ι] (c : ι → R) (A : Set V) :
    linearFormContractImage c (_root_.Finset.univ : Finset ι) A = linearFormImage c A := by
  ext v
  rw [mem_linearFormContractImage_iff, mem_linearFormImage_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i ↦ x ⟨i, _root_.Finset.mem_univ i⟩,
      fun i ↦ hx ⟨i, _root_.Finset.mem_univ i⟩, ?_⟩
    exact (PaperLib.Finset.linearFormEval_contractCoeff_comp c _root_.Finset.univ
      (fun i ↦ x ⟨i, _root_.Finset.mem_univ i⟩)).symm
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun j ↦ x j.val, fun j ↦ hx j.val,
      PaperLib.Finset.linearFormEval_contractCoeff_comp c _ x⟩

end ContractImage

section ContractSidon

variable {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V] [Module R V]

private theorem linearFormEval_dite_mem [DecidableEq ι] (c : ι → R) (J : Finset ι)
    (x : J → V) (b : V) :
    PaperLib.Finset.linearFormEval c (fun i ↦ if hi : i ∈ J then x ⟨i, hi⟩ else b) =
      PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J) x +
        (∑ j ∈ Jᶜ, c j) • b := by
  rw [PaperLib.Finset.linearFormEval_def, ← _root_.Finset.sum_add_sum_compl J]
  have hJ : ∑ i ∈ J, c i • (if hi : i ∈ J then x ⟨i, hi⟩ else b) =
      PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J) x := by
    rw [PaperLib.Finset.linearFormEval_def, ← _root_.Finset.sum_attach J]
    refine _root_.Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.property, PaperLib.Finset.contractCoeff_apply]
  have hJc : ∑ i ∈ Jᶜ, c i • (if hi : i ∈ J then x ⟨i, hi⟩ else b) =
      (∑ j ∈ Jᶜ, c j) • b := by
    rw [_root_.Finset.sum_smul]
    refine _root_.Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ∉ J := _root_.Finset.mem_compl.mp hi
    simp [hi']
  rw [hJ, hJc]

/-- Hereditary property under contraction: if `A` is a `c`-Sidon set, then `A` is also a Sidon set
for every contraction `PaperLib.Finset.contractCoeff c J`. -/
theorem IsLinearFormSidon.contract {c : ι → R} {A : Set V}
    (hA : IsLinearFormSidon c A) (J : Finset ι) :
    IsLinearFormSidon (PaperLib.Finset.contractCoeff c J) A := by
  rw [isLinearFormSidon_iff]
  intro x y hx hy heq
  rcases J.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact funext fun j ↦ (_root_.Finset.notMem_empty j.val j.property).elim
  · classical
    let a₀ : V := x ⟨i₀, hi₀⟩
    have ha₀ : a₀ ∈ A := hx ⟨i₀, hi₀⟩
    let x' : ι → V := fun i ↦ if hi : i ∈ J then x ⟨i, hi⟩ else a₀
    let y' : ι → V := fun i ↦ if hi : i ∈ J then y ⟨i, hi⟩ else a₀
    have hx' : ∀ i, x' i ∈ A := fun i ↦ by
      dsimp [x']; split_ifs with hi
      · exact hx ⟨i, hi⟩
      · exact ha₀
    have hy' : ∀ i, y' i ∈ A := fun i ↦ by
      dsimp [y']; split_ifs with hi
      · exact hy ⟨i, hi⟩
      · exact ha₀
    have heq' :
        PaperLib.Finset.linearFormEval c x' = PaperLib.Finset.linearFormEval c y' := by
      dsimp [x', y']
      rw [linearFormEval_dite_mem, linearFormEval_dite_mem, heq]
    have hxy' : x' = y' := isLinearFormSidon_iff.mp hA hx' hy' heq'
    funext j
    simpa [x', y', j.property] using congr_fun hxy' j.val

end ContractSidon

section Translate

variable {ι R V : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [AddCommMonoid V] [Module R V]

/-- The translated contracted image $\Phi_J(A, b) = \varphi_J(A) + (\sum_{j \in J^c} c_j) b$,
defined as `(· + (∑ j ∈ Jᶜ, c j) • b) '' PaperLib.Set.linearFormContractImage c J A`. -/
@[expose] def linearFormTranslate (c : ι → R) (J : Finset ι) (A : Set V) (b : V) : Set V :=
  (· + (∑ j ∈ Jᶜ, c j) • b) '' linearFormContractImage c J A

/-- Unfolding formula for `PaperLib.Set.linearFormTranslate`. -/
@[grind =]
theorem linearFormTranslate_def (c : ι → R) (J : Finset ι) (A : Set V) (b : V) :
    linearFormTranslate c J A b =
      (· + (∑ j ∈ Jᶜ, c j) • b) '' linearFormContractImage c J A :=
  rfl

/-- Membership characterization for `PaperLib.Set.linearFormTranslate c J A b`. -/
@[grind =]
theorem mem_linearFormTranslate_iff {c : ι → R} {J : Finset ι} {A : Set V} {b v : V} :
    v ∈ linearFormTranslate c J A b ↔
      ∃ x : J → V, (∀ j : J, x j ∈ A) ∧
        PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J) x +
          (∑ j ∈ Jᶜ, c j) • b = v := by
  simp [linearFormTranslate_def, mem_linearFormContractImage_iff]

/-- Pointwise Minkowski sum representation of `PaperLib.Set.linearFormTranslate c J A b`. -/
theorem linearFormTranslate_eq_add_singleton (c : ι → R) (J : Finset ι) (A : Set V) (b : V) :
    linearFormTranslate c J A b = linearFormContractImage c J A + {(∑ j ∈ Jᶜ, c j) • b} := by
  rw [linearFormTranslate_def, add_singleton]

/-- For `J = ∅`, `PaperLib.Set.linearFormTranslate c ∅ A b` collapses to
`{(∑ j : ι, c j) • b}`. -/
@[simp]
theorem linearFormTranslate_empty (c : ι → R) (A : Set V) (b : V) :
    linearFormTranslate c (∅ : Finset ι) A b = {(∑ j : ι, c j) • b} := by
  rw [linearFormTranslate_def, linearFormContractImage_empty, image_singleton, zero_add,
    _root_.Finset.compl_empty]

/-- For `J = Finset.univ`, `PaperLib.Set.linearFormTranslate c Finset.univ A b` equals
`PaperLib.Set.linearFormImage c A`. -/
@[simp]
theorem linearFormTranslate_univ (c : ι → R) (A : Set V) (b : V) :
    linearFormTranslate c (_root_.Finset.univ : Finset ι) A b = linearFormImage c A := by
  rw [linearFormTranslate_def, linearFormContractImage_univ, _root_.Finset.compl_univ,
    _root_.Finset.sum_empty, zero_smul]
  simp

/-! ### Nathanson's single-element extension theorem -/

private theorem linearFormEval_split_eq_b (c : ι → R) (x : ι → V) (b : V)
    (J : Finset ι) (hJc : ∀ i ∈ Jᶜ, x i = b) :
    PaperLib.Finset.linearFormEval c x =
      PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J) (fun j : J ↦ x j) +
        (∑ j ∈ Jᶜ, c j) • b := by
  have hx : x = fun i ↦ if _ : i ∈ J then x i else b := by
    funext i
    split_ifs with hi
    · rfl
    · exact hJc i (_root_.Finset.mem_compl.mpr hi)
  conv_lhs => rw [hx]
  exact linearFormEval_dite_mem c J (fun j : J ↦ x j) b

/-- Decomposition of `PaperLib.Set.linearFormImage c (insert b A)` as the union of translated
contracted images `PaperLib.Set.linearFormTranslate c J A b` over all `J : Finset ι`. -/
theorem linearFormImage_insert_eq_iUnion (c : ι → R) (A : Set V) (b : V) :
    linearFormImage c (insert b A) = ⋃ J : Finset ι, linearFormTranslate c J A b := by
  classical
  ext v
  rw [mem_linearFormImage_iff, mem_iUnion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let J : Finset ι := _root_.Finset.univ.filter fun i ↦ x i ≠ b
    refine ⟨J, mem_linearFormTranslate_iff.mpr ⟨fun j : J ↦ x j, ?_, ?_⟩⟩
    · intro j
      have hne : x j.val ≠ b := (_root_.Finset.mem_filter.mp j.property).2
      exact (mem_insert_iff.mp (hx j.val)).resolve_left hne
    · refine (linearFormEval_split_eq_b c x b J ?_).symm
      intro i hi
      have hnot : ¬ x i ≠ b := by
        simpa [J] using _root_.Finset.mem_compl.mp hi
      exact Classical.not_not.mp hnot
  · rintro ⟨J, hv⟩
    rcases mem_linearFormTranslate_iff.mp hv with ⟨x, hx, rfl⟩
    refine ⟨fun i ↦ if hi : i ∈ J then x ⟨i, hi⟩ else b, fun i ↦ ?_,
      linearFormEval_dite_mem c J x b⟩
    dsimp only
    split_ifs with hi
    · exact mem_insert_of_mem b (hx ⟨i, hi⟩)
    · exact mem_insert b A

/-- Forward direction of Nathanson's extension theorem: if `insert b A` is `c`-Sidon and `b ∉ A`,
then the translated contracted images `PaperLib.Set.linearFormTranslate c J A b` are pairwise
disjoint across `J : Finset ι`. -/
theorem IsLinearFormSidon.pairwise_disjoint_linearFormTranslate {c : ι → R} {A : Set V} {b : V}
    (hb : b ∉ A) (hSidon : IsLinearFormSidon c (insert b A)) :
    Pairwise (Function.onFun Disjoint fun J : Finset ι ↦ linearFormTranslate c J A b) := by
  intro J₁ J₂ hJ
  refine disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  rcases mem_linearFormTranslate_iff.mp hv₁ with ⟨x₁, hx₁, heval₁⟩
  rcases mem_linearFormTranslate_iff.mp hv₂ with ⟨x₂, hx₂, heval₂⟩
  let y₁ : ι → V := fun i ↦ if hi : i ∈ J₁ then x₁ ⟨i, hi⟩ else b
  let y₂ : ι → V := fun i ↦ if hi : i ∈ J₂ then x₂ ⟨i, hi⟩ else b
  have hy₁ : ∀ i, y₁ i ∈ insert b A := fun i ↦ by
    dsimp [y₁]; split_ifs with hi
    · exact mem_insert_of_mem b (hx₁ ⟨i, hi⟩)
    · exact mem_insert b A
  have hy₂ : ∀ i, y₂ i ∈ insert b A := fun i ↦ by
    dsimp [y₂]; split_ifs with hi
    · exact mem_insert_of_mem b (hx₂ ⟨i, hi⟩)
    · exact mem_insert b A
  have heq : PaperLib.Finset.linearFormEval c y₁ = PaperLib.Finset.linearFormEval c y₂ := by
    dsimp [y₁, y₂]
    rw [linearFormEval_dite_mem, linearFormEval_dite_mem, heval₁, heval₂]
  have hy : y₁ = y₂ := isLinearFormSidon_iff.mp hSidon hy₁ hy₂ heq
  apply hJ
  ext i
  constructor <;> intro hi
  · by_contra hi₂
    have hcongr := congr_fun hy i
    simp only [y₁, y₂, hi, hi₂, ↓reduceDIte] at hcongr
    exact hb (hcongr ▸ hx₁ ⟨i, hi⟩)
  · by_contra hi₁
    have hcongr := congr_fun hy i
    simp only [y₁, y₂, hi₁, hi, ↓reduceDIte] at hcongr
    exact hb (hcongr.symm ▸ hx₂ ⟨i, hi⟩)

end Translate

section ExtensionConverse

variable {ι R V : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
  [AddCommMonoid V] [IsCancelAdd V] [Module R V]

/-- Converse direction of Nathanson's extension theorem: in a cancellative additive monoid `V`, if
`A` is `c`-Sidon and the translated contracted images `PaperLib.Set.linearFormTranslate c J A b` are
pairwise disjoint, then `insert b A` is `c`-Sidon. -/
theorem isLinearFormSidon_insert_of_pairwise_disjoint {c : ι → R} {A : Set V} {b : V}
    (hA : IsLinearFormSidon c A)
    (hdisj : Pairwise (Function.onFun Disjoint fun J : Finset ι ↦ linearFormTranslate c J A b)) :
    IsLinearFormSidon c (insert b A) := by
  classical
  rw [isLinearFormSidon_iff]
  intro x y hx hy heq
  let J₁ : Finset ι := _root_.Finset.univ.filter fun i ↦ x i ≠ b
  let J₂ : Finset ι := _root_.Finset.univ.filter fun i ↦ y i ≠ b
  have hxA : ∀ j : J₁, x j.val ∈ A := fun j ↦
    (mem_insert_iff.mp (hx j.val)).resolve_left (_root_.Finset.mem_filter.mp j.property).2
  have hyA : ∀ j : J₂, y j.val ∈ A := fun j ↦
    (mem_insert_iff.mp (hy j.val)).resolve_left (_root_.Finset.mem_filter.mp j.property).2
  have hxJc : ∀ i ∈ J₁ᶜ, x i = b := fun i hi ↦
    Classical.not_not.mp (by simpa [J₁] using _root_.Finset.mem_compl.mp hi)
  have hyJc : ∀ i ∈ J₂ᶜ, y i = b := fun i hi ↦
    Classical.not_not.mp (by simpa [J₂] using _root_.Finset.mem_compl.mp hi)
  have hv₁ : PaperLib.Finset.linearFormEval c x ∈ linearFormTranslate c J₁ A b :=
    mem_linearFormTranslate_iff.mpr
      ⟨fun j : J₁ ↦ x j.val, hxA, (linearFormEval_split_eq_b c x b J₁ hxJc).symm⟩
  have hv₂ : PaperLib.Finset.linearFormEval c x ∈ linearFormTranslate c J₂ A b := by
    rw [heq]
    exact mem_linearFormTranslate_iff.mpr
      ⟨fun j : J₂ ↦ y j.val, hyA, (linearFormEval_split_eq_b c y b J₂ hyJc).symm⟩
  have hJ_eq : J₁ = J₂ := by
    by_contra hne
    exact disjoint_left.mp (hdisj hne) hv₁ hv₂
  have heq_split :
      PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J₁) (fun j : J₁ ↦ x j.val) +
        (∑ j ∈ J₁ᶜ, c j) • b =
      PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J₁) (fun j : J₁ ↦ y j.val) +
        (∑ j ∈ J₁ᶜ, c j) • b := by
    have hyJc' : ∀ i ∈ J₁ᶜ, y i = b := hJ_eq ▸ hyJc
    rw [← linearFormEval_split_eq_b c x b J₁ hxJc,
      ← linearFormEval_split_eq_b c y b J₁ hyJc', heq]
  have hyA' : ∀ j : J₁, y j.val ∈ A := fun j ↦ hyA ⟨j.val, hJ_eq ▸ j.property⟩
  have hsub_eq : (fun j : J₁ ↦ x j.val) = (fun j : J₁ ↦ y j.val) :=
    isLinearFormSidon_iff.mp (hA.contract J₁) hxA hyA' (add_right_cancel heq_split)
  funext i
  by_cases hi : i ∈ J₁
  · exact congr_fun hsub_eq ⟨i, hi⟩
  · have hx_b : x i = b := hxJc i (_root_.Finset.mem_compl.mpr hi)
    have hy_b : y i = b := hyJc i (_root_.Finset.mem_compl.mpr (hJ_eq ▸ hi))
    rw [hx_b, hy_b]

/-- Nathanson's single-element extension theorem: for `b ∉ A` in a cancellative additive monoid
`V`, `insert b A` is `c`-Sidon if and only if `A` is `c`-Sidon and the translated contracted images
`PaperLib.Set.linearFormTranslate c J A b` are pairwise disjoint across `J : Finset ι`. -/
theorem isLinearFormSidon_insert_iff {c : ι → R} {A : Set V} {b : V} (hb : b ∉ A) :
    IsLinearFormSidon c (insert b A) ↔
      IsLinearFormSidon c A ∧
        Pairwise (Function.onFun Disjoint fun J : Finset ι ↦ linearFormTranslate c J A b) :=
  ⟨fun h ↦ ⟨h.mono (subset_insert b A), h.pairwise_disjoint_linearFormTranslate hb⟩,
    fun ⟨hA, hdisj⟩ ↦ isLinearFormSidon_insert_of_pairwise_disjoint hA hdisj⟩

end ExtensionConverse

end PaperLib.Set

/-! ### Finite forbidden-extension bounds and perturbation inequalities over `ℤ` -/

namespace PaperLib.Finset

open _root_.Finset

section ForbiddenExtensions

/-- Explicit finite superset of all integers `b : ℤ` that either already belong to `A` or cause a
translate collision `(∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j) * b = φ_{J₁}(x₁) - φ_{J₂}(x₂)` for
distinct subsets `J₁ ≠ J₂` of `Fin h`. -/
@[expose] def forbiddenLinearFormExtensions {h : ℕ} (c : Fin h → ℤ) (A : Finset ℤ) : Finset ℤ :=
  A ∪ (univ : Finset (Finset (Fin h))).offDiag.biUnion fun p ↦
    ((Fintype.piFinset fun _ : p.1 ↦ A) ×ˢ (Fintype.piFinset fun _ : p.2 ↦ A)).image
      fun q ↦ (linearFormEval (contractCoeff c p.1) q.1 -
        linearFormEval (contractCoeff c p.2) q.2) /
          (∑ j ∈ p.2ᶜ, c j - ∑ j ∈ p.1ᶜ, c j)

/-- Unfolding formula for `PaperLib.Finset.forbiddenLinearFormExtensions`. -/
theorem forbiddenLinearFormExtensions_def {h : ℕ} (c : Fin h → ℤ) (A : Finset ℤ) :
    forbiddenLinearFormExtensions c A =
      A ∪ (univ : Finset (Finset (Fin h))).offDiag.biUnion fun p ↦
        ((Fintype.piFinset fun _ : p.1 ↦ A) ×ˢ (Fintype.piFinset fun _ : p.2 ↦ A)).image
          fun q ↦ (linearFormEval (contractCoeff c p.1) q.1 -
            linearFormEval (contractCoeff c p.2) q.2) /
              (∑ j ∈ p.2ᶜ, c j - ∑ j ∈ p.1ᶜ, c j) :=
  rfl

/-- Under `PaperLib.Finset.HasPropertyN c`, if `A` is `c`-Sidon and `b : ℤ` either belongs to `A`
or fails to extend `A` as a `c`-Sidon set, then
`b ∈ PaperLib.Finset.forbiddenLinearFormExtensions c A`. -/
theorem mem_forbiddenLinearFormExtensions_of_not_isLinearFormSidon {h : ℕ} {c : Fin h → ℤ}
    (hc : HasPropertyN c) {A : Finset ℤ}
    (hSidon : PaperLib.Set.IsLinearFormSidon c (A : Set ℤ)) {b : ℤ}
    (hb : b ∈ A ∨ ¬ PaperLib.Set.IsLinearFormSidon c (insert b (A : Set ℤ))) :
    b ∈ forbiddenLinearFormExtensions c A := by
  rw [forbiddenLinearFormExtensions_def]
  rcases hb with hbA | hnotSidon
  · exact mem_union_left _ hbA
  · apply mem_union_right
    have hnot_disj :
        ¬ Pairwise (Function.onFun Disjoint fun J : Finset (Fin h) ↦
          PaperLib.Set.linearFormTranslate c J (A : Set ℤ) b) :=
      fun hdisj ↦ hnotSidon
        (PaperLib.Set.isLinearFormSidon_insert_of_pairwise_disjoint hSidon hdisj)
    unfold Pairwise Function.onFun at hnot_disj
    push Not at hnot_disj
    rcases hnot_disj with ⟨J₁, J₂, hJ, hndisj⟩
    rw [_root_.Set.not_disjoint_iff] at hndisj
    rcases hndisj with ⟨v, hv₁, hv₂⟩
    rcases PaperLib.Set.mem_linearFormTranslate_iff.mp hv₁ with ⟨x₁, hx₁, heval₁⟩
    rcases PaperLib.Set.mem_linearFormTranslate_iff.mp hv₂ with ⟨x₂, hx₂, heval₂⟩
    have hd_ne : ∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j ≠ 0 := hc.sum_compl_sub_ne_zero hJ
    have hmul :
        (∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j) * b =
          linearFormEval (contractCoeff c J₁) x₁ - linearFormEval (contractCoeff c J₂) x₂ := by
      have heq :
          linearFormEval (contractCoeff c J₁) x₁ + (∑ j ∈ J₁ᶜ, c j) * b =
          linearFormEval (contractCoeff c J₂) x₂ + (∑ j ∈ J₂ᶜ, c j) * b := by
        simpa [smul_eq_mul] using heval₁.trans heval₂.symm
      linarith
    have hb_div :
        (linearFormEval (contractCoeff c J₁) x₁ - linearFormEval (contractCoeff c J₂) x₂) /
          (∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j) = b := by
      rw [← hmul, Int.mul_ediv_cancel_left b hd_ne]
    rw [mem_biUnion]
    refine ⟨(J₁, J₂), mem_offDiag.mpr ⟨mem_univ J₁, mem_univ J₂, hJ⟩, ?_⟩
    rw [mem_image]
    exact ⟨(x₁, x₂),
      mem_product.mpr ⟨Fintype.mem_piFinset.mpr hx₁, Fintype.mem_piFinset.mpr hx₂⟩, hb_div⟩

/-- Contrapositive extension guarantee: under `PaperLib.Finset.HasPropertyN c` and
`PaperLib.Set.IsLinearFormSidon c ↑A`, every `b ∉ PaperLib.Finset.forbiddenLinearFormExtensions c A`
satisfies `b ∉ A` and extends `A` to a `c`-Sidon set `insert b ↑A`. -/
theorem notMem_and_isLinearFormSidon_insert_of_notMem_forbidden {h : ℕ} {c : Fin h → ℤ}
    (hc : HasPropertyN c) {A : Finset ℤ}
    (hSidon : PaperLib.Set.IsLinearFormSidon c (A : Set ℤ)) {b : ℤ}
    (hb : b ∉ forbiddenLinearFormExtensions c A) :
    b ∉ A ∧ PaperLib.Set.IsLinearFormSidon c (insert b (A : Set ℤ)) := by
  refine ⟨fun hbA ↦ hb (mem_forbiddenLinearFormExtensions_of_not_isLinearFormSidon hc hSidon
      (Or.inl hbA)), ?_⟩
  by_contra hnot
  exact hb (mem_forbiddenLinearFormExtensions_of_not_isLinearFormSidon hc hSidon (Or.inr hnot))

/-- Sharp cardinality bound on `PaperLib.Finset.forbiddenLinearFormExtensions c A`: for `0 < h` and
nonempty `A`, there are at most `(4 ^ h - 2 ^ h) * A.card ^ (2 * h - 1) + A.card` forbidden
integers. -/
theorem card_forbiddenLinearFormExtensions_le {h : ℕ} (hh : 0 < h) (c : Fin h → ℤ)
    {A : Finset ℤ} (hA : A.Nonempty) :
    (forbiddenLinearFormExtensions c A).card ≤
      (4 ^ h - 2 ^ h) * A.card ^ (2 * h - 1) + A.card := by
  let cand : Finset (Fin h) × Finset (Fin h) → Finset ℤ := fun p ↦
    ((Fintype.piFinset fun _ : p.1 ↦ A) ×ˢ (Fintype.piFinset fun _ : p.2 ↦ A)).image
      fun q ↦ (linearFormEval (contractCoeff c p.1) q.1 -
        linearFormEval (contractCoeff c p.2) q.2) /
          (∑ j ∈ p.2ᶜ, c j - ∑ j ∈ p.1ᶜ, c j)
  have hcardA_pos : 1 ≤ A.card := card_pos.mpr hA
  have hpair_bound : ∀ p ∈ (univ : Finset (Finset (Fin h))).offDiag,
      (cand p).card ≤ A.card ^ (2 * h - 1) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (mem_offDiag.mp hp).2.2
    have hc₁ : p.1.card ≤ h := by simpa using card_le_univ p.1
    have hc₂ : p.2.card ≤ h := by simpa using card_le_univ p.2
    have hnot_both : ¬ (p.1.card = h ∧ p.2.card = h) := by
      rintro ⟨h₁, h₂⟩
      apply hne
      have hu₁ : p.1 = univ := eq_univ_of_card p.1 (by simpa using h₁)
      have hu₂ : p.2 = univ := eq_univ_of_card p.2 (by simpa using h₂)
      exact hu₁.trans hu₂.symm
    have hsum_le : p.1.card + p.2.card ≤ 2 * h - 1 := by omega
    have hcand_le : (cand p).card ≤ A.card ^ (p.1.card + p.2.card) := by
      calc
        (cand p).card
          ≤ ((Fintype.piFinset fun _ : p.1 ↦ A) ×ˢ
              (Fintype.piFinset fun _ : p.2 ↦ A)).card :=
            card_image_le
        _ = A.card ^ p.1.card * A.card ^ p.2.card := by simp [card_product]
        _ = A.card ^ (p.1.card + p.2.card) := (pow_add A.card p.1.card p.2.card).symm
    exact hcand_le.trans (Nat.pow_le_pow_right hcardA_pos hsum_le)
  have hoffDiag_card :
      (univ : Finset (Finset (Fin h))).offDiag.card = 4 ^ h - 2 ^ h := by
    have huniv : (univ : Finset (Finset (Fin h))).card = 2 ^ h := by
      simp [Fintype.card_finset]
    have hpow : 2 ^ h * 2 ^ h = 4 ^ h := by
      calc
        2 ^ h * 2 ^ h = (2 * 2) ^ h := (Nat.mul_pow 2 2 h).symm
        _ = 4 ^ h := rfl
    rw [offDiag_card, huniv, hpow]
  have hsum_bound :
      ∑ p ∈ (univ : Finset (Finset (Fin h))).offDiag, (cand p).card ≤
        (univ : Finset (Finset (Fin h))).offDiag.card * A.card ^ (2 * h - 1) := by
    simpa using sum_le_card_nsmul _ _ (A.card ^ (2 * h - 1)) hpair_bound
  rw [forbiddenLinearFormExtensions_def]
  calc
    (A ∪ (univ : Finset (Finset (Fin h))).offDiag.biUnion cand).card
      ≤ A.card + ((univ : Finset (Finset (Fin h))).offDiag.biUnion cand).card :=
        card_union_le _ _
    _ ≤ A.card + ∑ p ∈ (univ : Finset (Finset (Fin h))).offDiag, (cand p).card :=
        Nat.add_le_add_left card_biUnion_le A.card
    _ ≤ A.card + (univ : Finset (Finset (Fin h))).offDiag.card * A.card ^ (2 * h - 1) :=
        Nat.add_le_add_left hsum_bound A.card
    _ = (4 ^ h - 2 ^ h) * A.card ^ (2 * h - 1) + A.card := by
        rw [hoffDiag_card, add_comm]

/-- Strict cardinality bound on `PaperLib.Finset.forbiddenLinearFormExtensions c A`: for `0 < h` and
nonempty `A`, `(forbiddenLinearFormExtensions c A).card < 4 ^ h * A.card ^ (2 * h - 1) + A.card`.
-/
theorem card_forbiddenLinearFormExtensions_lt {h : ℕ} (hh : 0 < h) (c : Fin h → ℤ)
    {A : Finset ℤ} (hA : A.Nonempty) :
    (forbiddenLinearFormExtensions c A).card <
      4 ^ h * A.card ^ (2 * h - 1) + A.card := by
  have hle := card_forbiddenLinearFormExtensions_le hh c hA
  have hpowA_pos : 0 < A.card ^ (2 * h - 1) := Nat.pow_pos (card_pos.mpr hA)
  have h2_pos : 0 < 2 ^ h := Nat.pow_pos (by decide)
  have h2_le_4 : 2 ^ h ≤ 4 ^ h := Nat.pow_le_pow_left (by decide) h
  have hlt_diff : 4 ^ h - 2 ^ h < 4 ^ h := Nat.sub_lt (lt_of_lt_of_le h2_pos h2_le_4) h2_pos
  have hmul_lt : (4 ^ h - 2 ^ h) * A.card ^ (2 * h - 1) < 4 ^ h * A.card ^ (2 * h - 1) :=
    Nat.mul_lt_mul_of_pos_right hlt_diff hpowA_pos
  omega

/-- Existence of a valid `c`-Sidon integer extension within distance
`4 ^ h * A.card ^ (2 * h - 1) + A.card` of any target integer `z : ℤ`. -/
theorem exists_extension_isLinearFormSidon_abs_sub_lt {h : ℕ} (hh : 0 < h) {c : Fin h → ℤ}
    (hc : HasPropertyN c) {A : Finset ℤ} (hA : A.Nonempty)
    (hSidon : PaperLib.Set.IsLinearFormSidon c (A : Set ℤ)) (z : ℤ) :
    ∃ b : ℤ, b ∉ A ∧ PaperLib.Set.IsLinearFormSidon c (insert b (A : Set ℤ)) ∧
      |b - z| < (4 ^ h * A.card ^ (2 * h - 1) + A.card : ℤ) := by
  let M : ℕ := 4 ^ h * A.card ^ (2 * h - 1) + A.card
  let S : Finset ℤ := (range M).map
    ⟨fun k : ℕ ↦ z + (k : ℤ), fun _ _ hEq ↦ Int.ofNat.inj (add_left_cancel hEq)⟩
  have hlt : (forbiddenLinearFormExtensions c A).card < S.card := by
    simpa [S, M] using card_forbiddenLinearFormExtensions_lt hh c hA
  rcases exists_mem_notMem_of_card_lt_card hlt with ⟨b, hbS, hb_notMem⟩
  rcases mem_map.mp hbS with ⟨k, hk_range, rfl⟩
  have hk_lt : k < M := mem_range.mp hk_range
  obtain ⟨hbA, hbSidon⟩ :=
    notMem_and_isLinearFormSidon_insert_of_notMem_forbidden hc hSidon hb_notMem
  refine ⟨z + (k : ℤ), hbA, hbSidon, ?_⟩
  have hsub : z + (k : ℤ) - z = (k : ℤ) := by ring
  rw [hsub, abs_of_nonneg (Nat.cast_nonneg k)]
  exact_mod_cast hk_lt

end ForbiddenExtensions

end PaperLib.Finset

namespace PaperLib.Set

open _root_.Set

section ForbiddenSetBounds

/-- Under `PaperLib.Finset.HasPropertyN c` and `PaperLib.Set.IsLinearFormSidon c ↑A`, the set of
forbidden integers `{b : ℤ | b ∈ A ∨ ¬ PaperLib.Set.IsLinearFormSidon c (insert b ↑A)}` is finite.
-/
theorem finite_forbidden_linearFormSidon {h : ℕ} {c : Fin h → ℤ}
    (hc : PaperLib.Finset.HasPropertyN c) {A : Finset ℤ}
    (hSidon : IsLinearFormSidon c (A : Set ℤ)) :
    {b : ℤ | b ∈ A ∨ ¬ IsLinearFormSidon c (insert b (A : Set ℤ))}.Finite :=
  (PaperLib.Finset.forbiddenLinearFormExtensions c A).finite_toSet.subset fun _ hb ↦
    _root_.Finset.mem_coe.mpr
      (PaperLib.Finset.mem_forbiddenLinearFormExtensions_of_not_isLinearFormSidon hc hSidon hb)

private theorem ncard_forbidden_le_card {h : ℕ} {c : Fin h → ℤ}
    (hc : PaperLib.Finset.HasPropertyN c) {A : Finset ℤ}
    (hSidon : IsLinearFormSidon c (A : Set ℤ)) :
    {b : ℤ | b ∈ A ∨ ¬ IsLinearFormSidon c (insert b (A : Set ℤ))}.ncard ≤
      (PaperLib.Finset.forbiddenLinearFormExtensions c A).card := by
  have hsub : {b : ℤ | b ∈ A ∨ ¬ IsLinearFormSidon c (insert b (A : Set ℤ))} ⊆
      (PaperLib.Finset.forbiddenLinearFormExtensions c A : Set ℤ) :=
    fun _ hb ↦ _root_.Finset.mem_coe.mpr
      (PaperLib.Finset.mem_forbiddenLinearFormExtensions_of_not_isLinearFormSidon hc hSidon hb)
  exact (ncard_le_ncard hsub
    (PaperLib.Finset.forbiddenLinearFormExtensions c A).finite_toSet).trans_eq (ncard_coe_finset _)

/-- Sharp `Set.ncard` bound on the forbidden integer set
`{b : ℤ | b ∈ A ∨ ¬ PaperLib.Set.IsLinearFormSidon c (insert b ↑A)}`. -/
theorem ncard_forbidden_linearFormSidon_le {h : ℕ} (hh : 0 < h) {c : Fin h → ℤ}
    (hc : PaperLib.Finset.HasPropertyN c) {A : Finset ℤ} (hA : A.Nonempty)
    (hSidon : IsLinearFormSidon c (A : Set ℤ)) :
    {b : ℤ | b ∈ A ∨ ¬ IsLinearFormSidon c (insert b (A : Set ℤ))}.ncard ≤
      (4 ^ h - 2 ^ h) * A.card ^ (2 * h - 1) + A.card :=
  (ncard_forbidden_le_card hc hSidon).trans
    (PaperLib.Finset.card_forbiddenLinearFormExtensions_le hh c hA)

/-- Strict `Set.ncard` bound `< 4 ^ h * A.card ^ (2 * h - 1) + A.card` on the set of forbidden
integer extensions of a nonempty finite `c`-Sidon set `A`. -/
theorem ncard_forbidden_linearFormSidon_lt {h : ℕ} (hh : 0 < h) {c : Fin h → ℤ}
    (hc : PaperLib.Finset.HasPropertyN c) {A : Finset ℤ} (hA : A.Nonempty)
    (hSidon : IsLinearFormSidon c (A : Set ℤ)) :
    {b : ℤ | b ∈ A ∨ ¬ IsLinearFormSidon c (insert b (A : Set ℤ))}.ncard <
      4 ^ h * A.card ^ (2 * h - 1) + A.card :=
  (ncard_forbidden_le_card hc hSidon).trans_lt
    (PaperLib.Finset.card_forbiddenLinearFormExtensions_lt hh c hA)

end ForbiddenSetBounds

end PaperLib.Set

namespace PaperLib.Nat

/-- Polynomial perturbation step inequality: for `0 < h` and `0 < n`,
`4 ^ h * n ^ (2 * h - 1) + n < (n + 1) ^ (4 * h)`. -/
theorem four_pow_mul_pow_add_lt_pow_four_mul {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    4 ^ h * n ^ (2 * h - 1) + n < (n + 1) ^ (4 * h) := by
  rcases eq_or_lt_of_le (_root_.Nat.succ_le_of_lt hn) with rfl | hn2
  · have h4_le : 4 ≤ 4 ^ h := by
      simpa using _root_.Nat.pow_le_pow_right (by decide : 0 < 4) hh
    have h2_eq : (1 + 1) ^ (4 * h) = 4 ^ h * 4 ^ h :=
      calc (1 + 1) ^ (4 * h) = (2 ^ 2) ^ (2 * h) := by rw [← _root_.Nat.pow_mul]; ring_nf
        _ = 4 ^ h * 4 ^ h := by rw [← _root_.Nat.pow_add]; ring_nf
    have hsq : 4 ^ h * 4 ≤ 4 ^ h * 4 ^ h := _root_.Nat.mul_le_mul_left (4 ^ h) h4_le
    rw [_root_.Nat.one_pow, mul_one, h2_eq]; omega
  · have h4_eq : 4 ^ h = 2 ^ (2 * h) := (_root_.Nat.pow_mul 2 2 h).symm
    have hlt1 : 4 ^ h < (n + 1) ^ (2 * h) :=
      h4_eq ▸ _root_.Nat.pow_lt_pow_left (by omega : 2 < n + 1) (by omega : 2 * h ≠ 0)
    have hle2 : n ^ (2 * h) ≤ (n + 1) ^ (2 * h) :=
      _root_.Nat.pow_le_pow_left (_root_.Nat.le_succ n) (2 * h)
    have hprod_lt : 4 ^ h * n ^ (2 * h) < (n + 1) ^ (4 * h) :=
      calc 4 ^ h * n ^ (2 * h) < (n + 1) ^ (2 * h) * n ^ (2 * h) :=
            _root_.Nat.mul_lt_mul_of_pos_right hlt1 (_root_.Nat.pow_pos hn)
        _ ≤ (n + 1) ^ (2 * h) * (n + 1) ^ (2 * h) := _root_.Nat.mul_le_mul_left _ hle2
        _ = (n + 1) ^ (4 * h) := by rw [← _root_.Nat.pow_add]; ring_nf
    have hpow_split : n ^ (2 * h) = n ^ (2 * h - 1) * n := by
      conv_lhs => rw [show 2 * h = (2 * h - 1) + 1 by omega]
      exact _root_.Nat.pow_succ n (2 * h - 1)
    have hmul_two_le : 4 ^ h * n ^ (2 * h - 1) * 2 ≤ 4 ^ h * n ^ (2 * h) := by
      rw [hpow_split, mul_assoc]
      exact _root_.Nat.mul_le_mul_left (4 ^ h) (_root_.Nat.mul_le_mul_left _ hn2)
    have hn_le_term : n ≤ 4 ^ h * n ^ (2 * h - 1) := by
      have hn_le_pow : n ≤ n ^ (2 * h - 1) := by
        simpa using _root_.Nat.pow_le_pow_right hn (by omega : 1 ≤ 2 * h - 1)
      have h4_le : 4 ≤ 4 ^ h := by
        simpa using _root_.Nat.pow_le_pow_right (by decide : 0 < 4) hh
      calc n = 1 * n := (one_mul n).symm
        _ ≤ 4 ^ h * n ^ (2 * h - 1) := _root_.Nat.mul_le_mul (by omega) hn_le_pow
    omega

end PaperLib.Nat

namespace PaperLib.Int

/-- Integer-cast version of `PaperLib.Nat.four_pow_mul_pow_add_lt_pow_four_mul`: for `0 < h` and
`0 < n`, `(4 : ℤ) ^ h * (n : ℤ) ^ (2 * h - 1) + (n : ℤ) < ((n : ℤ) + 1) ^ (4 * h)`. -/
theorem four_pow_mul_pow_add_lt_pow_four_mul {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    (4 : ℤ) ^ h * (n : ℤ) ^ (2 * h - 1) + (n : ℤ) < ((n : ℤ) + 1) ^ (4 * h) := by
  exact_mod_cast PaperLib.Nat.four_pow_mul_pow_add_lt_pow_four_mul hh hn

end PaperLib.Int

/-! ### Lacunary and perturbation-tube `φ`-Sidon criteria over `ℤ` -/

namespace PaperLib.Set

open _root_.Set

section Lacunary

private def pnatPrefix (a : ℕ+ → ℤ) : ℕ → Finset ℤ
  | 0 => {a 1}
  | n + 1 => insert (a ⟨n + 2, _root_.Nat.succ_pos (n + 1)⟩) (pnatPrefix a n)

private theorem pnatPrefix_zero (a : ℕ+ → ℤ) : pnatPrefix a 0 = {a 1} := rfl

private theorem pnatPrefix_succ (a : ℕ+ → ℤ) (n : ℕ) :
    pnatPrefix a (n + 1) = insert (a ⟨n + 2, _root_.Nat.succ_pos (n + 1)⟩) (pnatPrefix a n) := rfl

private theorem mem_pnatPrefix {a : ℕ+ → ℤ} {n : ℕ} {k : ℕ+} (hk : (k : ℕ) ≤ n + 1) :
    a k ∈ pnatPrefix a n := by
  induction n with
  | zero =>
    have hk_val : (k : ℕ) = 1 := by have := PNat.pos k; omega
    have hk1 : k = 1 := PNat.eq hk_val
    subst hk1
    exact _root_.Finset.mem_singleton_self (a 1)
  | succ n ih =>
    rw [pnatPrefix_succ]
    rcases eq_or_lt_of_le hk with hEq | hlt
    · have hk_eq : k = ⟨n + 2, _root_.Nat.succ_pos (n + 1)⟩ := PNat.eq hEq
      subst hk_eq
      exact _root_.Finset.mem_insert_self _ _
    · exact _root_.Finset.mem_insert_of_mem (ih (by omega))

private theorem pos_and_strictMono_of_lacunary {h : ℕ} (hh : 0 < h) {c : Fin h → ℤ}
    (hc : PaperLib.Finset.HasPropertyN c) {a : ℕ+ → ℤ} (ha1 : 0 < a 1)
    (hak : ∀ k : ℕ+, (∑ i : Fin h, |c i|) * a k < a (k + 1)) :
    (∀ k : ℕ+, 0 < a k) ∧ StrictMono a := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hC_pos : 1 ≤ ∑ i : Fin h, |c i| := hc.sum_abs_pos
  let g : ℕ → ℤ := fun n ↦ a n.succPNat
  have hg_pos : ∀ n : ℕ, 0 < g n := by
    intro n
    induction n with
    | zero =>
      have h01 : (0 : ℕ).succPNat = 1 := PNat.eq (by rw [_root_.Nat.succPNat_coe, PNat.one_coe])
      simpa [g, h01] using ha1
    | succ n ih =>
      have hsucc : n.succPNat + 1 = (n + 1).succPNat :=
        PNat.eq (by rw [PNat.add_coe, _root_.Nat.succPNat_coe, _root_.Nat.succPNat_coe]; rfl)
      have hle : g n ≤ (∑ i : Fin h, |c i|) * g n := by
        simpa using mul_le_mul_of_nonneg_right hC_pos ih.le
      have hlt : (∑ i : Fin h, |c i|) * g n < g (n + 1) := by
        simpa [g, hsucc] using hak n.succPNat
      exact lt_trans ih (lt_of_le_of_lt hle hlt)
  have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ by
    have hsucc : n.succPNat + 1 = (n + 1).succPNat :=
      PNat.eq (by rw [PNat.add_coe, _root_.Nat.succPNat_coe, _root_.Nat.succPNat_coe]; rfl)
    have hle : g n ≤ (∑ i : Fin h, |c i|) * g n := by
      simpa using mul_le_mul_of_nonneg_right hC_pos (hg_pos n).le
    have hlt : (∑ i : Fin h, |c i|) * g n < g (n + 1) := by
      simpa [g, hsucc] using hak n.succPNat
    exact lt_of_le_of_lt hle hlt
  have ha_eq_g : ∀ k : ℕ+, a k = g ((k : ℕ) - 1) := fun k ↦
    congr_arg a (PNat.eq (by rw [_root_.Nat.succPNat_coe]; have := PNat.pos k; omega)).symm
  refine ⟨fun k ↦ ha_eq_g k ▸ hg_pos ((k : ℕ) - 1), fun k₁ k₂ hk ↦ ?_⟩
  rw [ha_eq_g k₁, ha_eq_g k₂]
  have hk_nat : (k₁ : ℕ) < (k₂ : ℕ) := hk
  exact hg_mono (by have := PNat.pos k₁; omega)

private theorem pnatPrefix_bounds {a : ℕ+ → ℤ} (ha_pos : ∀ k : ℕ+, 0 < a k)
    (ha_mono : StrictMono a) (n : ℕ) :
    ∀ u ∈ pnatPrefix a n, 0 < u ∧ u ≤ a ⟨n + 1, _root_.Nat.succ_pos n⟩ := by
  induction n with
  | zero =>
    intro u hu
    rw [pnatPrefix_zero, _root_.Finset.mem_singleton] at hu
    subst hu
    exact ⟨ha_pos 1, le_rfl⟩
  | succ n ih =>
    intro u hu
    rw [pnatPrefix_succ] at hu
    rcases _root_.Finset.mem_insert.mp hu with rfl | hu'
    · exact ⟨ha_pos _, le_rfl⟩
    · obtain ⟨hu_pos, hu_le⟩ := ih u hu'
      have hlt :
          (⟨n + 1, _root_.Nat.succ_pos n⟩ : ℕ+) < ⟨n + 2, _root_.Nat.succ_pos (n + 1)⟩ :=
        _root_.Nat.lt_succ_self (n + 1)
      exact ⟨hu_pos, hu_le.trans (ha_mono hlt).le⟩

/-- Lacunary $\varphi$-Sidon criterion over `ℤ`: if `0 < h`, `c : Fin h → ℤ` satisfies
`PaperLib.Finset.HasPropertyN c`, `0 < a 1`, and `(∑ i : Fin h, |c i|) * a k < a (k + 1)` for every
`k : ℕ+`, then `a` is strictly increasing and `Set.range a` is a `c`-Sidon set. -/
theorem strictMono_and_isLinearFormSidon_range_of_lacunary {h : ℕ} (hh : 0 < h)
    {c : Fin h → ℤ} (hc : PaperLib.Finset.HasPropertyN c) {a : ℕ+ → ℤ} (ha1 : 0 < a 1)
    (hak : ∀ k : ℕ+, (∑ i : Fin h, |c i|) * a k < a (k + 1)) :
    StrictMono a ∧ IsLinearFormSidon c (range a) := by
  obtain ⟨ha_pos, ha_mono⟩ := pos_and_strictMono_of_lacunary hh hc ha1 hak
  refine ⟨ha_mono, ?_⟩
  have hprefix_sidon : ∀ n : ℕ, IsLinearFormSidon c (pnatPrefix a n : Set ℤ) := by
    intro n
    induction n with
    | zero =>
      rw [pnatPrefix_zero, _root_.Finset.coe_singleton]
      exact isLinearFormSidon_singleton c (a 1)
    | succ n ih =>
      let k_prev : ℕ+ := ⟨n + 1, _root_.Nat.succ_pos n⟩
      let k_next : ℕ+ := ⟨n + 2, _root_.Nat.succ_pos (n + 1)⟩
      have hk_succ : k_prev + 1 = k_next := PNat.eq rfl
      rw [pnatPrefix_succ, _root_.Finset.coe_insert]
      apply isLinearFormSidon_insert_of_pairwise_disjoint ih
      intro J₁ J₂ hJ
      refine disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      rcases mem_linearFormTranslate_iff.mp hv₁ with ⟨x₁, hx₁, heval₁⟩
      rcases mem_linearFormTranslate_iff.mp hv₂ with ⟨x₂, hx₂, heval₂⟩
      have hd_ne : ∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j ≠ 0 := hc.sum_compl_sub_ne_zero hJ
      have hd_abs : 1 ≤ |∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j| := _root_.Int.one_le_abs hd_ne
      let u₁ : Fin h → ℤ := fun i ↦ if hi : i ∈ J₁ then x₁ ⟨i, hi⟩ else 0
      let u₂ : Fin h → ℤ := fun i ↦ if hi : i ∈ J₂ then x₂ ⟨i, hi⟩ else 0
      have heval_u₁ :
          PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J₁) x₁ =
            ∑ i : Fin h, c i * u₁ i := by
        have hsplit := linearFormEval_dite_mem c J₁ x₁ 0
        simpa [PaperLib.Finset.linearFormEval_def, u₁, smul_eq_mul] using hsplit.symm
      have heval_u₂ :
          PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J₂) x₂ =
            ∑ i : Fin h, c i * u₂ i := by
        have hsplit := linearFormEval_dite_mem c J₂ x₂ 0
        simpa [PaperLib.Finset.linearFormEval_def, u₂, smul_eq_mul] using hsplit.symm
      have hmul_eq :
          (∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j) * a k_next =
            ∑ i : Fin h, c i * (u₁ i - u₂ i) := by
        have heq_raw :
            PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J₁) x₁ +
              (∑ j ∈ J₁ᶜ, c j) * a k_next =
            PaperLib.Finset.linearFormEval (PaperLib.Finset.contractCoeff c J₂) x₂ +
              (∑ j ∈ J₂ᶜ, c j) * a k_next := by
          simpa [k_next, smul_eq_mul] using heval₁.trans heval₂.symm
        rw [heval_u₁, heval_u₂] at heq_raw
        have hsub_sum :
            ∑ i : Fin h, c i * u₁ i - ∑ i : Fin h, c i * u₂ i =
              ∑ i : Fin h, c i * (u₁ i - u₂ i) := by
          rw [← _root_.Finset.sum_sub_distrib]
          refine _root_.Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        linarith
      have hu_diff_le : ∀ i : Fin h, |u₁ i - u₂ i| ≤ a k_prev := by
        intro i
        have hu₁_bd : 0 ≤ u₁ i ∧ u₁ i ≤ a k_prev := by
          dsimp [u₁]; split_ifs with hi
          · obtain ⟨hp, hle⟩ := pnatPrefix_bounds ha_pos ha_mono n _ (hx₁ ⟨i, hi⟩)
            exact ⟨hp.le, hle⟩
          · exact ⟨le_rfl, (ha_pos k_prev).le⟩
        have hu₂_bd : 0 ≤ u₂ i ∧ u₂ i ≤ a k_prev := by
          dsimp [u₂]; split_ifs with hi
          · obtain ⟨hp, hle⟩ := pnatPrefix_bounds ha_pos ha_mono n _ (hx₂ ⟨i, hi⟩)
            exact ⟨hp.le, hle⟩
          · exact ⟨le_rfl, (ha_pos k_prev).le⟩
        exact abs_le.mpr ⟨by omega, by omega⟩
      have hlhs_ge : a k_next ≤ |(∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j) * a k_next| := by
        rw [abs_mul, abs_of_pos (ha_pos k_next)]
        simpa using mul_le_mul_of_nonneg_right hd_abs (ha_pos k_next).le
      have hrhs_le :
          |∑ i : Fin h, c i * (u₁ i - u₂ i)| ≤ (∑ i : Fin h, |c i|) * a k_prev :=
        calc |∑ i : Fin h, c i * (u₁ i - u₂ i)|
            ≤ ∑ i : Fin h, |c i * (u₁ i - u₂ i)| := _root_.Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin h, |c i| * |u₁ i - u₂ i| :=
              _root_.Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
          _ ≤ ∑ i : Fin h, |c i| * a k_prev := _root_.Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hu_diff_le i) (abs_nonneg (c i))
          _ = (∑ i : Fin h, |c i|) * a k_prev := by
              simpa only [smul_eq_mul] using (_root_.Finset.sum_smul (f := fun i : Fin h ↦ |c i|)
                (s := _root_.Finset.univ) (x := a k_prev)).symm
      have hcontra : a k_next ≤ (∑ i : Fin h, |c i|) * a k_prev :=
        (hmul_eq ▸ hlhs_ge).trans hrhs_le
      have hlt_lac : (∑ i : Fin h, |c i|) * a k_prev < a k_next := hk_succ ▸ hak k_prev
      omega
  rw [isLinearFormSidon_iff]
  intro x y hx hy heq
  choose kx hkx using hx
  choose ky hky using hy
  let N : ℕ := ∑ i : Fin h, (kx i : ℕ) + ∑ i : Fin h, (ky i : ℕ)
  have hxN : ∀ i : Fin h, x i ∈ (pnatPrefix a N : Set ℤ) := fun i ↦ by
    rw [← hkx i, _root_.Finset.mem_coe]
    have hle : (kx i : ℕ) ≤ ∑ j : Fin h, (kx j : ℕ) :=
      _root_.Finset.single_le_sum (f := fun j : Fin h ↦ (kx j : ℕ))
        (fun _ _ ↦ _root_.Nat.zero_le _) (_root_.Finset.mem_univ i)
    exact mem_pnatPrefix (by omega)
  have hyN : ∀ i : Fin h, y i ∈ (pnatPrefix a N : Set ℤ) := fun i ↦ by
    rw [← hky i, _root_.Finset.mem_coe]
    have hle : (ky i : ℕ) ≤ ∑ j : Fin h, (ky j : ℕ) :=
      _root_.Finset.single_le_sum (f := fun j : Fin h ↦ (ky j : ℕ))
        (fun _ _ ↦ _root_.Nat.zero_le _) (_root_.Finset.mem_univ i)
    exact mem_pnatPrefix (by omega)
  exact isLinearFormSidon_iff.mp (hprefix_sidon N) hxN hyN heq

/-- Projection of `PaperLib.Set.strictMono_and_isLinearFormSidon_range_of_lacunary` onto the Sidon
conclusion `PaperLib.Set.IsLinearFormSidon c (Set.range a)`. -/
theorem isLinearFormSidon_range_of_lacunary {h : ℕ} (hh : 0 < h) {c : Fin h → ℤ}
    (hc : PaperLib.Finset.HasPropertyN c) {a : ℕ+ → ℤ} (ha1 : 0 < a 1)
    (hak : ∀ k : ℕ+, (∑ i : Fin h, |c i|) * a k < a (k + 1)) :
    IsLinearFormSidon c (range a) :=
  (strictMono_and_isLinearFormSidon_range_of_lacunary hh hc ha1 hak).2

/-- Full prefix-maximum lacunary $\varphi$-Sidon criterion: if
`0 < h`, `c : Fin h → ℤ` satisfies `PaperLib.Finset.HasPropertyN c`, `a : ℕ+ → ℤ` is positive, and
`(∑ i : Fin h, |c i|) * max_{1 ≤ j ≤ k} a j < a (k + 1)` for every `k : ℕ+`, then `a` is strictly
increasing, every prefix `a '' Set.Iic k` is `c`-Sidon, and `Set.range a` is an infinite `c`-Sidon
set. -/
theorem lacunary_sup_isLinearFormSidon {h : ℕ} (hh : 0 < h) {c : Fin h → ℤ}
    (hc : PaperLib.Finset.HasPropertyN c) {a : ℕ+ → ℤ} (ha_pos : ∀ k : ℕ+, 0 < a k)
    (ha_sup : ∀ k : ℕ+,
      (∑ i : Fin h, |c i|) *
        ((_root_.Finset.Icc 1 k).sup' ⟨1, _root_.Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩ a) <
          a (k + 1)) :
    StrictMono a ∧ (∀ k : ℕ+, IsLinearFormSidon c (a '' Iic k)) ∧
      (range a).Infinite ∧ IsLinearFormSidon c (range a) := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hC_nonneg : 0 ≤ ∑ i : Fin h, |c i| := hc.sum_abs_pos.le
  have hak : ∀ k : ℕ+, (∑ i : Fin h, |c i|) * a k < a (k + 1) := fun k ↦ by
    have hk_mem : k ∈ _root_.Finset.Icc 1 k := _root_.Finset.mem_Icc.mpr ⟨one_le, le_rfl⟩
    have hle :
        a k ≤ (_root_.Finset.Icc 1 k).sup'
          ⟨1, _root_.Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩ a :=
      _root_.Finset.le_sup' a hk_mem
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hC_nonneg) (ha_sup k)
  obtain ⟨ha_mono, hSidon⟩ :=
    strictMono_and_isLinearFormSidon_range_of_lacunary hh hc (ha_pos 1) hak
  exact ⟨ha_mono, fun k ↦ hSidon.mono (image_subset_range a (Iic k)),
    infinite_range_of_injective ha_mono.injective, hSidon⟩

/-- Full bounded-perturbation tube theorem: if `b : ℕ+ → ℤ`
satisfies `m < b 1` and `C * b k + (C + 1) * m < b (k + 1)` with `C = ∑ i : Fin h, |c i|`, then
every integer sequence `a : ℕ+ → ℤ` satisfying `|(a k : ℝ) - b k| < m₀` for `m₀ ≤ m` is positive,
satisfies the prefix-maximum lacunary inequality, is strictly increasing, and has infinite `c`-Sidon
range. -/
theorem perturbation_lt_lacunary_and_infinite_isLinearFormSidon {h : ℕ} (hh : 0 < h)
    {c : Fin h → ℤ} (hc : PaperLib.Finset.HasPropertyN c) {b : ℕ+ → ℤ} {m m₀ : ℝ}
    (hm₀_le : m₀ ≤ m) (hb1 : m < (b 1 : ℝ))
    (hbk : ∀ k : ℕ+,
      (∑ i : Fin h, |c i| : ℝ) * (b k : ℝ) + ((∑ i : Fin h, |c i| : ℝ) + 1) * m <
        (b (k + 1) : ℝ))
    {a : ℕ+ → ℤ} (hab : ∀ k : ℕ+, |(a k : ℝ) - (b k : ℝ)| < m₀) :
    (∀ k : ℕ+, 0 < a k) ∧
      (∀ k : ℕ+,
        (∑ i : Fin h, |c i|) *
          ((_root_.Finset.Icc 1 k).sup' ⟨1, _root_.Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩ a) <
            a (k + 1)) ∧
      StrictMono a ∧ (range a).Infinite ∧ IsLinearFormSidon c (range a) := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hC_pos_int : 1 ≤ ∑ i : Fin h, |c i| := hc.sum_abs_pos
  have hC_ge_one : (1 : ℝ) ≤ ((∑ i : Fin h, |c i| : ℤ) : ℝ) := by exact_mod_cast hC_pos_int
  have hC_cast : ((∑ i : Fin h, |c i| : ℤ) : ℝ) = ∑ i : Fin h, |(c i : ℝ)| := by
    have hmap :=
      _root_.map_sum (_root_.Int.castRingHom ℝ) (fun i : Fin h ↦ |c i|) _root_.Finset.univ
    simp only [_root_.Int.coe_castRingHom, _root_.Int.cast_abs] at hmap
    exact hmap
  have hm_pos : 0 < m := lt_of_le_of_lt (abs_nonneg _) (lt_of_lt_of_le (hab 1) hm₀_le)
  let gb : ℕ → ℝ := fun n ↦ (b n.succPNat : ℝ)
  have hgb_step : ∀ n : ℕ, ((∑ i : Fin h, |c i| : ℤ) : ℝ) * gb n +
      (((∑ i : Fin h, |c i| : ℤ) : ℝ) + 1) * m < gb (n + 1) := fun n ↦ by
    have hsucc : n.succPNat + 1 = (n + 1).succPNat :=
      PNat.eq (by rw [PNat.add_coe, _root_.Nat.succPNat_coe, _root_.Nat.succPNat_coe]; rfl)
    simpa [gb, hC_cast, hsucc] using hbk n.succPNat
  have hgb_gt_m : ∀ n : ℕ, m < gb n := fun n ↦ by
    induction n with
    | zero =>
      have h01 : (0 : ℕ).succPNat = 1 := PNat.eq (by rw [_root_.Nat.succPNat_coe, PNat.one_coe])
      simpa [gb, h01] using hb1
    | succ n ih => have := hgb_step n; have : 0 < gb n := lt_trans hm_pos ih; nlinarith
  have hgb_mono : StrictMono gb := strictMono_nat_of_lt_succ fun n ↦ by
    have := hgb_step n; have : 0 < gb n := lt_trans hm_pos (hgb_gt_m n); nlinarith
  have hb_eq_gb : ∀ k : ℕ+, (b k : ℝ) = gb ((k : ℕ) - 1) := fun k ↦
    congr_arg (fun t : ℕ+ ↦ (b t : ℝ))
      (PNat.eq (by rw [_root_.Nat.succPNat_coe]; have := PNat.pos k; omega)).symm
  have ha_pos : ∀ k : ℕ+, 0 < a k := fun k ↦ by
    have hlo := (abs_lt.mp (hab k)).1
    have hbm : m < (b k : ℝ) := hb_eq_gb k ▸ hgb_gt_m ((k : ℕ) - 1)
    exact_mod_cast (by linarith : (0 : ℝ) < (a k : ℝ))
  have ha_sup : ∀ k : ℕ+,
      (∑ i : Fin h, |c i|) *
        ((_root_.Finset.Icc 1 k).sup' ⟨1, _root_.Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩ a) <
          a (k + 1) := by
    intro k
    have hne : (_root_.Finset.Icc 1 k).Nonempty :=
      ⟨1, _root_.Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩
    obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := _root_.Finset.exists_mem_eq_sup' hne a
    have hbj_le_bk : (b j₀ : ℝ) ≤ (b k : ℝ) := by
      rw [hb_eq_gb j₀, hb_eq_gb k]
      have hj_nat : (j₀ : ℕ) ≤ (k : ℕ) := (_root_.Finset.mem_Icc.mp hj₀_mem).2
      exact hgb_mono.monotone (by omega)
    have haj_hi : (a j₀ : ℝ) < (b k : ℝ) + m := by have := (abs_lt.mp (hab j₀)).2; linarith
    have hak1_lo : (b (k + 1) : ℝ) - m < (a (k + 1) : ℝ) := by
      have := (abs_lt.mp (hab (k + 1))).1; linarith
    have hbk' := hC_cast.symm ▸ hbk k
    have hstep_real :
        ((∑ i : Fin h, |c i| : ℤ) : ℝ) * (((_root_.Finset.Icc 1 k).sup' hne a : ℤ) : ℝ) <
          (a (k + 1) : ℝ) := by rw [hj₀_eq]; nlinarith
    exact_mod_cast hstep_real
  obtain ⟨ha_mono, _, ha_inf, hSidon⟩ := lacunary_sup_isLinearFormSidon hh hc ha_pos ha_sup
  exact ⟨ha_pos, ha_sup, ha_mono, ha_inf, hSidon⟩

/-- Perturbation-tube lacunary $\varphi$-Sidon criterion: if `b : ℕ+ → ℤ` satisfies `m < b 1` and
`C * b k + (C + 1) * m < b (k + 1)` with `C = ∑ i : Fin h, |c i|`, then every integer sequence
`a : ℕ+ → ℤ` satisfying `|(a k : ℝ) - b k| < m₀` for `m₀ ≤ m` is strictly increasing and has
`c`-Sidon range. -/
theorem strictMono_and_isLinearFormSidon_range_of_perturbation_lt {h : ℕ} (hh : 0 < h)
    {c : Fin h → ℤ} (hc : PaperLib.Finset.HasPropertyN c) {b : ℕ+ → ℤ} {m m₀ : ℝ}
    (hm₀_le : m₀ ≤ m) (hb1 : m < (b 1 : ℝ))
    (hbk : ∀ k : ℕ+,
      (∑ i : Fin h, |c i| : ℝ) * (b k : ℝ) + ((∑ i : Fin h, |c i| : ℝ) + 1) * m <
        (b (k + 1) : ℝ))
    {a : ℕ+ → ℤ} (hab : ∀ k : ℕ+, |(a k : ℝ) - (b k : ℝ)| < m₀) :
    StrictMono a ∧ IsLinearFormSidon c (range a) := by
  have h := perturbation_lt_lacunary_and_infinite_isLinearFormSidon hh hc hm₀_le hb1 hbk hab
  exact ⟨h.2.2.1, h.2.2.2.2⟩

end Lacunary

end PaperLib.Set
