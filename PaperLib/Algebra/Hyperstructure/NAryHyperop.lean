module

public import PaperLib.Algebra.Hyperstructure.Defs

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# General $n$-ary and Heterogeneous Binary Hyperoperations

This module extends `PaperLib.Algebra.Hyperstructure.Defs` with general $n$-ary hyperoperations
on indexed families of subsets, homogeneous $n$-ary hyperoperations on a single carrier, and
heterogeneous binary hyperoperations between distinct source carriers:

1. **General $n$-ary hyperoperations (`Hyperop.IsGeneralNAryHyperop`, `Hyperop.nAryHopSet`)**:
   maps `f : (∀ i : Fin n, S i) → Set U` taking nonempty values inside `⋃ i : Fin n, S i`,
   together with setwise evaluation on `A : Fin n → Set U`, singleton recovery, empty-coordinate
   annihilation, monotonicity, range bounds, and nonemptiness preservation.
2. **Homogeneous $n$-ary hyperoperations (`Hyperop.IsTotalNAry`, `Hyperop.nAryHomogHopSet`)**:
   total $n$-ary operations `(Fin n → H) → Set H`, their setwise extensions, and canonical
   identifications with general $n$-ary hyperoperations on the constant family `fun _ ↦ Set.univ`.
3. **Heterogeneous binary hyperoperations (`Hyperop.heteroHopLeft`, `Hyperop.heteroHopRight`,
   `Hyperop.heteroHopSet`)**: element-to-set, set-to-element, and set-to-set liftings for
   `op : X → Y → Set Z`, singleton and empty laws, union-preserving reconstruction, specialization
   to homogeneous `Hyperop.hopSet`, and finite witnesses.

## Main declarations
- `Hyperop.IsGeneralNAryHyperop`, `Hyperop.nAryHopSet`, `Hyperop.nAryHopSet_singleton`,
  `Hyperop.IsGeneralNAryHyperop.nAryHopSet_nonempty`: general $n$-ary hyperoperations and
  setwise extensions.
- `Hyperop.IsTotalNAry`, `Hyperop.nAryHomogHopSet`, `Hyperop.isTotalNAry_iff_isGeneralNAryHyperop`,
  `Hyperop.nAryHomogHopSet_eq_nAryHopSet`: homogeneous $n$-ary hyperoperations and reduction to
  general $n$-ary hyperoperations.
- `Hyperop.heteroHopLeft`, `Hyperop.heteroHopRight`, `Hyperop.heteroHopSet`,
  `Hyperop.heteroHopSet_of_singleton_eq`, `Hyperop.heteroHopSet_eq_hopSet`: heterogeneous binary
  hyperoperation liftings, union-preserving reconstruction, and homogeneous specialization.
- `Hyperop.exists_isGeneralNAryHyperop_ternary`, `Hyperop.exists_heteroHop_sum_nontrivial`:
  finite witnesses for ternary general and two-sorted heterogeneous hyperoperations.

## References

* Akbar Dehghan Nezhad, Mehdi Nadjafikhah, Seyed Mohammad Moosavi Nejad, *The algebraic
  hyperstructure of elementary particles in physical theory*, arXiv:1008.0772 (2010) (source
  licensed under CC BY 3.0).
-/

public section

namespace Hyperop

/-! ### Section 1: General $n$-ary Hyperoperations -/

section GeneralNAry

/-- A general $n$-ary hyperoperation on a family of subsets `S : Fin n → Set U` assigns to each
tuple `x : ∀ i : Fin n, S i` a nonempty subset of `⋃ i : Fin n, S i`. -/
@[expose] def IsGeneralNAryHyperop {U : Type*} {n : ℕ} (S : Fin n → Set U)
    (f : (∀ i : Fin n, S i) → Set U) : Prop :=
  ∀ x : ∀ i : Fin n, S i, (f x).Nonempty ∧ f x ⊆ ⋃ i : Fin n, S i

/-- Definitional unfolding of `Hyperop.IsGeneralNAryHyperop`. -/
lemma isGeneralNAryHyperop_def {U : Type*} {n : ℕ} (S : Fin n → Set U)
    (f : (∀ i : Fin n, S i) → Set U) :
    IsGeneralNAryHyperop S f =
      ∀ x : ∀ i : Fin n, S i, (f x).Nonempty ∧ f x ⊆ ⋃ i : Fin n, S i :=
  rfl

/-- Characterization of `Hyperop.IsGeneralNAryHyperop`. -/
lemma isGeneralNAryHyperop_iff {U : Type*} {n : ℕ} {S : Fin n → Set U}
    {f : (∀ i : Fin n, S i) → Set U} :
    IsGeneralNAryHyperop S f ↔
      ∀ x : ∀ i : Fin n, S i, (f x).Nonempty ∧ f x ⊆ ⋃ i : Fin n, S i :=
  Iff.rfl

/-- Setwise evaluation `f(A₁, ..., Aₙ) = ⋃ {f(x₁, ..., xₙ) | ∀ i, xᵢ ∈ Aᵢ}` of a general
$n$-ary hyperoperation on subsets `A : Fin n → Set U`. -/
@[expose] def nAryHopSet {U : Type*} {n : ℕ} {S : Fin n → Set U}
    (f : (∀ i : Fin n, S i) → Set U) (A : Fin n → Set U) : Set U :=
  ⋃ (x : ∀ i : Fin n, S i) (_ : ∀ i : Fin n, (x i : U) ∈ A i), f x

/-- Definitional unfolding of `Hyperop.nAryHopSet`. -/
lemma nAryHopSet_def {U : Type*} {n : ℕ} {S : Fin n → Set U}
    (f : (∀ i : Fin n, S i) → Set U) (A : Fin n → Set U) :
    nAryHopSet f A = ⋃ (x : ∀ i : Fin n, S i) (_ : ∀ i : Fin n, (x i : U) ∈ A i), f x := rfl

/-- Membership characterization for `Hyperop.nAryHopSet`. -/
@[simp, grind =] lemma mem_nAryHopSet_iff {U : Type*} {n : ℕ} {S : Fin n → Set U}
    {f : (∀ i : Fin n, S i) → Set U} {A : Fin n → Set U} {z : U} :
    z ∈ nAryHopSet f A ↔ ∃ x : ∀ i : Fin n, S i, (∀ i : Fin n, (x i : U) ∈ A i) ∧ z ∈ f x := by
  simp [nAryHopSet_def]

/-- Evaluating `nAryHopSet` on singleton subsets recovers `f x`. -/
@[simp] theorem nAryHopSet_singleton {U : Type*} {n : ℕ} {S : Fin n → Set U}
    (f : (∀ i : Fin n, S i) → Set U) (x : ∀ i : Fin n, S i) :
    nAryHopSet f (fun i ↦ {(x i : U)}) = f x := by
  ext z
  simp only [mem_nAryHopSet_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hz ↦ ⟨x, fun _ ↦ rfl, hz⟩⟩
  rintro ⟨y, hy, hzy⟩
  have hyx : y = x := funext fun i ↦ Subtype.ext (hy i)
  exact hyx ▸ hzy

/-- If any coordinate subset `A i₀` is empty, `nAryHopSet f A` is empty. -/
theorem nAryHopSet_eq_empty_of_empty {U : Type*} {n : ℕ} {S : Fin n → Set U}
    (f : (∀ i : Fin n, S i) → Set U) {A : Fin n → Set U} (i₀ : Fin n) (hA : A i₀ = ∅) :
    nAryHopSet f A = ∅ := by
  ext z
  simp only [mem_nAryHopSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x hx
  exact absurd (hA ▸ hx i₀) (Set.notMem_empty _)

/-- Monotonicity of `nAryHopSet` in each coordinate subset. -/
theorem nAryHopSet_mono {U : Type*} {n : ℕ} {S : Fin n → Set U}
    (f : (∀ i : Fin n, S i) → Set U) {A B : Fin n → Set U} (hAB : ∀ i : Fin n, A i ⊆ B i) :
    nAryHopSet f A ⊆ nAryHopSet f B := fun _ hz ↦ by
  rcases mem_nAryHopSet_iff.mp hz with ⟨x, hx, hzx⟩
  exact mem_nAryHopSet_iff.mpr ⟨x, fun i ↦ hAB i (hx i), hzx⟩

/-- Range bound: `nAryHopSet f A` is contained in `⋃ i, S i` for a general $n$-ary
hyperoperation. -/
theorem IsGeneralNAryHyperop.nAryHopSet_subset {U : Type*} {n : ℕ} {S : Fin n → Set U}
    {f : (∀ i : Fin n, S i) → Set U} (hf : IsGeneralNAryHyperop S f) (A : Fin n → Set U) :
    nAryHopSet f A ⊆ ⋃ i : Fin n, S i := fun _ hz ↦ by
  rcases mem_nAryHopSet_iff.mp hz with ⟨x, _, hzx⟩
  exact (hf x).2 hzx

/-- Nonemptiness preservation: for a general $n$-ary hyperoperation `f` on `S`, the setwise
image `nAryHopSet f A` of nonempty subsets `A i ⊆ S i` is nonempty. -/
theorem IsGeneralNAryHyperop.nAryHopSet_nonempty {U : Type*} {n : ℕ} {S : Fin n → Set U}
    {f : (∀ i : Fin n, S i) → Set U} (hf : IsGeneralNAryHyperop S f) {A : Fin n → Set U}
    (hA_sub : ∀ i : Fin n, A i ⊆ S i) (hA_ne : ∀ i : Fin n, (A i).Nonempty) :
    (nAryHopSet f A).Nonempty := by
  choose a ha using hA_ne
  let x : ∀ i : Fin n, S i := fun i ↦ ⟨a i, hA_sub i (ha i)⟩
  obtain ⟨z, hz⟩ := (hf x).1
  exact ⟨z, mem_nAryHopSet_iff.mpr ⟨x, ha, hz⟩⟩

end GeneralNAry

/-! ### Section 2: Homogeneous $n$-ary Hyperoperations -/

section HomogeneousNAry

/-- A homogeneous $n$-ary hyperoperation `f : (Fin n → H) → Set H` is total if `f x` is nonempty
for every tuple `x : Fin n → H`. -/
@[expose] def IsTotalNAry {H : Type*} {n : ℕ} (f : (Fin n → H) → Set H) : Prop :=
  ∀ x : Fin n → H, (f x).Nonempty

/-- Definitional unfolding of `Hyperop.IsTotalNAry`. -/
lemma isTotalNAry_def {H : Type*} {n : ℕ} (f : (Fin n → H) → Set H) :
    IsTotalNAry f = ∀ x : Fin n → H, (f x).Nonempty := rfl

/-- Characterization of `Hyperop.IsTotalNAry`. -/
lemma isTotalNAry_iff {H : Type*} {n : ℕ} {f : (Fin n → H) → Set H} :
    IsTotalNAry f ↔ ∀ x : Fin n → H, (f x).Nonempty := Iff.rfl

/-- Setwise evaluation of a homogeneous $n$-ary hyperoperation `f : (Fin n → H) → Set H`. -/
@[expose] def nAryHomogHopSet {H : Type*} {n : ℕ} (f : (Fin n → H) → Set H)
    (A : Fin n → Set H) : Set H :=
  ⋃ (x : Fin n → H) (_ : ∀ i : Fin n, x i ∈ A i), f x

/-- Definitional unfolding of `Hyperop.nAryHomogHopSet`. -/
lemma nAryHomogHopSet_def {H : Type*} {n : ℕ} (f : (Fin n → H) → Set H)
    (A : Fin n → Set H) :
    nAryHomogHopSet f A = ⋃ (x : Fin n → H) (_ : ∀ i : Fin n, x i ∈ A i), f x := rfl

/-- Membership characterization for `Hyperop.nAryHomogHopSet`. -/
@[simp, grind =] lemma mem_nAryHomogHopSet_iff {H : Type*} {n : ℕ}
    {f : (Fin n → H) → Set H} {A : Fin n → Set H} {z : H} :
    z ∈ nAryHomogHopSet f A ↔ ∃ x : Fin n → H, (∀ i : Fin n, x i ∈ A i) ∧ z ∈ f x := by
  simp [nAryHomogHopSet_def]

/-- Evaluating `nAryHomogHopSet` on singleton subsets recovers `f x`. -/
@[simp] theorem nAryHomogHopSet_singleton {H : Type*} {n : ℕ}
    (f : (Fin n → H) → Set H) (x : Fin n → H) :
    nAryHomogHopSet f (fun i ↦ {x i}) = f x := by
  ext z
  simp only [mem_nAryHomogHopSet_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hz ↦ ⟨x, fun _ ↦ rfl, hz⟩⟩
  rintro ⟨y, hy, hzy⟩
  have hyx : y = x := funext hy
  exact hyx ▸ hzy

/-- If any coordinate subset `A i₀` is empty, `nAryHomogHopSet f A` is empty. -/
theorem nAryHomogHopSet_eq_empty_of_empty {H : Type*} {n : ℕ}
    (f : (Fin n → H) → Set H) {A : Fin n → Set H} (i₀ : Fin n) (hA : A i₀ = ∅) :
    nAryHomogHopSet f A = ∅ := by
  ext z
  simp only [mem_nAryHomogHopSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x hx
  exact absurd (hA ▸ hx i₀) (Set.notMem_empty _)

/-- Monotonicity of `nAryHomogHopSet` in each coordinate subset. -/
theorem nAryHomogHopSet_mono {H : Type*} {n : ℕ}
    (f : (Fin n → H) → Set H) {A B : Fin n → Set H} (hAB : ∀ i : Fin n, A i ⊆ B i) :
    nAryHomogHopSet f A ⊆ nAryHomogHopSet f B := fun _ hz ↦ by
  rcases mem_nAryHomogHopSet_iff.mp hz with ⟨x, hx, hzx⟩
  exact mem_nAryHomogHopSet_iff.mpr ⟨x, fun i ↦ hAB i (hx i), hzx⟩

/-- Nonemptiness preservation for a total homogeneous $n$-ary hyperoperation. -/
theorem IsTotalNAry.nAryHomogHopSet_nonempty {H : Type*} {n : ℕ}
    {f : (Fin n → H) → Set H} (hf : IsTotalNAry f) {A : Fin n → Set H}
    (hA_ne : ∀ i : Fin n, (A i).Nonempty) :
    (nAryHomogHopSet f A).Nonempty := by
  choose x hx using hA_ne
  obtain ⟨z, hz⟩ := hf x
  exact ⟨z, mem_nAryHomogHopSet_iff.mpr ⟨x, hx, hz⟩⟩

/-- For positive arity (`[NeZero n]`), a homogeneous $n$-ary hyperoperation `f` is total iff it
defines a general $n$-ary hyperoperation on the constant family `fun _ : Fin n ↦ Set.univ`. -/
theorem isTotalNAry_iff_isGeneralNAryHyperop {H : Type*} {n : ℕ} [NeZero n]
    (f : (Fin n → H) → Set H) :
    IsTotalNAry f ↔
      IsGeneralNAryHyperop (fun _ : Fin n ↦ (Set.univ : Set H))
        (fun x ↦ f (fun i ↦ (x i).val)) := by
  simp only [isTotalNAry_iff, isGeneralNAryHyperop_iff, Set.iUnion_const, Set.subset_univ,
    and_true]
  exact ⟨fun h x ↦ h _, fun h x ↦ h (fun i ↦ ⟨x i, Set.mem_univ _⟩)⟩

/-- Setwise evaluation of a homogeneous $n$-ary hyperoperation agrees with `nAryHopSet` on the
constant family `fun _ : Fin n ↦ (Set.univ : Set H)`. -/
theorem nAryHomogHopSet_eq_nAryHopSet {H : Type*} {n : ℕ} (f : (Fin n → H) → Set H)
    (A : Fin n → Set H) :
    nAryHomogHopSet f A =
      nAryHopSet (S := fun _ : Fin n ↦ (Set.univ : Set H))
        (fun x ↦ f (fun i ↦ (x i).val)) A := by
  ext z
  simp only [mem_nAryHomogHopSet_iff, mem_nAryHopSet_iff]
  exact ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨fun i ↦ ⟨x i, Set.mem_univ _⟩, hx, hzx⟩,
    fun ⟨x, hx, hzx⟩ ↦ ⟨fun i ↦ (x i).val, hx, hzx⟩⟩

end HomogeneousNAry

/-! ### Section 3: Heterogeneous Binary Hyperoperations -/

section HeterogeneousBinary
variable {X Y Z : Type*}

/-- Left element-to-set lifting `x * B = ⋃ b ∈ B, op x b` of a heterogeneous binary
hyperoperation. -/
@[expose] def heteroHopLeft (op : X → Y → Set Z) (x : X) (B : Set Y) : Set Z :=
  ⋃ b ∈ B, op x b

/-- Definitional unfolding of `Hyperop.heteroHopLeft`. -/
lemma heteroHopLeft_def (op : X → Y → Set Z) (x : X) (B : Set Y) :
    heteroHopLeft op x B = ⋃ b ∈ B, op x b := rfl

/-- Membership characterization for `Hyperop.heteroHopLeft`. -/
@[simp, grind =] lemma mem_heteroHopLeft_iff {op : X → Y → Set Z} {x : X} {B : Set Y} {z : Z} :
    z ∈ heteroHopLeft op x B ↔ ∃ b ∈ B, z ∈ op x b := by
  simp [heteroHopLeft_def]

/-- Left element-to-set lifting of `∅` is empty. -/
@[simp] lemma heteroHopLeft_empty (op : X → Y → Set Z) (x : X) :
    heteroHopLeft op x ∅ = ∅ := by
  ext z; simp

/-- Left element-to-set lifting of `{y}` recovers `op x y`. -/
@[simp] lemma heteroHopLeft_singleton (op : X → Y → Set Z) (x : X) (y : Y) :
    heteroHopLeft op x {y} = op x y := by
  ext z; simp

/-- Monotonicity of `heteroHopLeft` in the subset argument. -/
theorem heteroHopLeft_mono (op : X → Y → Set Z) (x : X) {B₁ B₂ : Set Y} (hB : B₁ ⊆ B₂) :
    heteroHopLeft op x B₁ ⊆ heteroHopLeft op x B₂ := fun _ hz ↦ by
  rcases mem_heteroHopLeft_iff.mp hz with ⟨b, hb, hzb⟩
  exact mem_heteroHopLeft_iff.mpr ⟨b, hB hb, hzb⟩

/-- Right set-to-element lifting `A * y = ⋃ a ∈ A, op a y` of a heterogeneous binary
hyperoperation. -/
@[expose] def heteroHopRight (op : X → Y → Set Z) (A : Set X) (y : Y) : Set Z :=
  ⋃ a ∈ A, op a y

/-- Definitional unfolding of `Hyperop.heteroHopRight`. -/
lemma heteroHopRight_def (op : X → Y → Set Z) (A : Set X) (y : Y) :
    heteroHopRight op A y = ⋃ a ∈ A, op a y := rfl

/-- Membership characterization for `Hyperop.heteroHopRight`. -/
@[simp, grind =] lemma mem_heteroHopRight_iff {op : X → Y → Set Z} {A : Set X} {y : Y} {z : Z} :
    z ∈ heteroHopRight op A y ↔ ∃ a ∈ A, z ∈ op a y := by
  simp [heteroHopRight_def]

/-- Right set-to-element lifting of `∅` is empty. -/
@[simp] lemma heteroHopRight_empty (op : X → Y → Set Z) (y : Y) :
    heteroHopRight op ∅ y = ∅ := by
  ext z; simp

/-- Right set-to-element lifting of `{x}` recovers `op x y`. -/
@[simp] lemma heteroHopRight_singleton (op : X → Y → Set Z) (x : X) (y : Y) :
    heteroHopRight op {x} y = op x y := by
  ext z; simp

/-- Monotonicity of `heteroHopRight` in the subset argument. -/
theorem heteroHopRight_mono (op : X → Y → Set Z) {A₁ A₂ : Set X} (hA : A₁ ⊆ A₂) (y : Y) :
    heteroHopRight op A₁ y ⊆ heteroHopRight op A₂ y := fun _ hz ↦ by
  rcases mem_heteroHopRight_iff.mp hz with ⟨a, ha, hza⟩
  exact mem_heteroHopRight_iff.mpr ⟨a, hA ha, hza⟩

/-- Setwise lifting `A ⊗ B = ⋃ a ∈ A, ⋃ b ∈ B, op a b` of a heterogeneous binary
hyperoperation. -/
@[expose] def heteroHopSet (op : X → Y → Set Z) (A : Set X) (B : Set Y) : Set Z :=
  ⋃ a ∈ A, ⋃ b ∈ B, op a b

/-- Definitional unfolding of `Hyperop.heteroHopSet`. -/
lemma heteroHopSet_def (op : X → Y → Set Z) (A : Set X) (B : Set Y) :
    heteroHopSet op A B = ⋃ a ∈ A, ⋃ b ∈ B, op a b := rfl

/-- Membership characterization for `Hyperop.heteroHopSet`. -/
@[simp, grind =] lemma mem_heteroHopSet_iff {op : X → Y → Set Z} {A : Set X} {B : Set Y} {z : Z} :
    z ∈ heteroHopSet op A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ op a b := by
  simp [heteroHopSet_def]

/-- Heterogeneous setwise lifting with a singleton `{x}` on the left reduces to
`heteroHopLeft`. -/
@[simp] lemma heteroHopSet_singleton_left (op : X → Y → Set Z) (x : X) (B : Set Y) :
    heteroHopSet op {x} B = heteroHopLeft op x B := by
  ext z; simp

/-- Heterogeneous setwise lifting with a singleton `{y}` on the right reduces to
`heteroHopRight`. -/
@[simp] lemma heteroHopSet_singleton_right (op : X → Y → Set Z) (A : Set X) (y : Y) :
    heteroHopSet op A {y} = heteroHopRight op A y := by
  ext z; simp

/-- Evaluating `heteroHopSet` on two singletons recovers `op x y`. -/
lemma heteroHopSet_singleton_singleton (op : X → Y → Set Z) (x : X) (y : Y) :
    heteroHopSet op {x} {y} = op x y := by
  ext z; simp

/-- Heterogeneous setwise lifting with `∅` on the left is empty. -/
@[simp] lemma heteroHopSet_empty_left (op : X → Y → Set Z) (B : Set Y) :
    heteroHopSet op ∅ B = ∅ := by
  ext z; simp

/-- Heterogeneous setwise lifting with `∅` on the right is empty. -/
@[simp] lemma heteroHopSet_empty_right (op : X → Y → Set Z) (A : Set X) :
    heteroHopSet op A ∅ = ∅ := by
  ext z; simp

/-- Monotonicity of `heteroHopSet` in both subset arguments. -/
theorem heteroHopSet_mono (op : X → Y → Set Z) {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    heteroHopSet op A₁ B₁ ⊆ heteroHopSet op A₂ B₂ := fun _ hz ↦ by
  rcases mem_heteroHopSet_iff.mp hz with ⟨a, ha, b, hb, hzab⟩
  exact mem_heteroHopSet_iff.mpr ⟨a, hA ha, b, hB hb, hzab⟩

/-- Nonemptiness preservation for `heteroHopSet` when `op` takes nonempty values on `A × B`. -/
theorem heteroHopSet_nonempty {op : X → Y → Set Z} {A : Set X} {B : Set Y}
    (htot : ∀ a ∈ A, ∀ b ∈ B, (op a b).Nonempty) (hA : A.Nonempty) (hB : B.Nonempty) :
    (heteroHopSet op A B).Nonempty := by
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  obtain ⟨z, hz⟩ := htot a ha b hb
  exact ⟨z, mem_heteroHopSet_iff.mpr ⟨a, ha, b, hb, hz⟩⟩

/-- Any setwise map `mul : Set X → Set Y → Set Z` distributing over arbitrary unions in both
arguments is uniquely recovered as `heteroHopSet (fun x y ↦ mul {x} {y})`. -/
theorem heteroHopSet_of_singleton_eq (mul : Set X → Set Y → Set Z)
    (hL : ∀ (A : Set X) (B : Set Y), mul A B = ⋃ a ∈ A, mul {a} B)
    (hR : ∀ (a : X) (B : Set Y), mul {a} B = ⋃ b ∈ B, mul {a} {b})
    (A : Set X) (B : Set Y) :
    heteroHopSet (fun x y ↦ mul {x} {y}) A B = mul A B := by
  rw [heteroHopSet_def, hL A B]
  refine Set.iUnion₂_congr fun a _ ↦ ?_
  exact (hR a B).symm

/-- Specialization of heterogeneous liftings to a homogeneous carrier `H` coincides with
`hopLeft`, `hopRight`, and `hopSet`. -/
theorem heteroHopSet_eq_hopSet {H : Type*} (hop : H → H → Set H) (A B : Set H) :
    heteroHopSet hop A B = hopSet hop A B := rfl

end HeterogeneousBinary

/-! ### Section 4: Nontrivial Multivalued Witnesses -/

private def ternaryWitnessFamily : Fin 3 → Set (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}

private def ternaryWitnessOp (x : ∀ i : Fin 3, ternaryWitnessFamily i) : Set (Fin 3) :=
  {(x 0).val, (x 1).val, (x 2).val}

/-- Nontrivial ternary general hyperoperation witness on `Fin 3` with genuinely multivalued
outputs and strict subset inclusion `nAryHopSet f A ⊂ Set.univ` on proper coordinate subsets. -/
theorem exists_isGeneralNAryHyperop_ternary :
    ∃ (S : Fin 3 → Set (Fin 3)) (f : (∀ i : Fin 3, S i) → Set (Fin 3)),
      IsGeneralNAryHyperop S f ∧
      (∀ i : Fin 3, (S i).Nonempty) ∧
      ∃ A : Fin 3 → Set (Fin 3),
        (∀ i : Fin 3, A i ⊆ S i) ∧ (∀ i : Fin 3, (A i).Nonempty) ∧
        (nAryHopSet f A).Nonempty ∧ (2 : Fin 3) ∉ nAryHopSet f A := by
  refine ⟨ternaryWitnessFamily, ternaryWitnessOp, ?_, ?_,
    fun i ↦ if i = 0 then {0} else if i = 1 then {1} else {0}, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨⟨(x 0).val, by simp [ternaryWitnessOp]⟩, fun z hz ↦ ?_⟩
    simp only [ternaryWitnessOp, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact Set.mem_iUnion.mpr ⟨0, (x 0).property⟩
    · exact Set.mem_iUnion.mpr ⟨1, (x 1).property⟩
    · exact Set.mem_iUnion.mpr ⟨2, (x 2).property⟩
  · intro i
    fin_cases i <;> simp [ternaryWitnessFamily]
  · intro i
    fin_cases i <;> simp [ternaryWitnessFamily]
  · intro i
    fin_cases i <;> simp
  · refine ⟨0, mem_nAryHopSet_iff.mpr
      ⟨fun i ↦ match i with
        | 0 => ⟨0, by simp [ternaryWitnessFamily]⟩
        | 1 => ⟨1, by simp [ternaryWitnessFamily]⟩
        | 2 => ⟨0, by simp [ternaryWitnessFamily]⟩,
       fun i ↦ by fin_cases i <;> simp,
       by simp [ternaryWitnessOp]⟩⟩
  · intro hmem
    rcases mem_nAryHopSet_iff.mp hmem with ⟨x, hx, h2⟩
    have hx0 : (x 0).val = 0 := by simpa using hx 0
    have hx1 : (x 1).val = 1 := by simpa using hx 1
    have hx2 : (x 2).val = 0 := by simpa using hx 2
    simp only [ternaryWitnessOp, hx0, hx1, hx2, Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    rcases h2 with h | h | h <;> exact absurd h (by decide)

private def heteroWitnessOp : Bool → Fin 3 → Set (Bool ⊕ Fin 3)
  | false, 0 => {Sum.inl false, Sum.inr 0}
  | false, 1 => {Sum.inl false, Sum.inr 1}
  | false, 2 => {Sum.inl true, Sum.inr 2}
  | true, 0 => {Sum.inl true, Sum.inr 0}
  | true, 1 => {Sum.inl true, Sum.inr 1}
  | true, 2 => {Sum.inl false, Sum.inr 2}

/-- Nontrivial two-sorted heterogeneous binary hyperoperation witness
`Bool → Fin 3 → Set (Bool ⊕ Fin 3)` taking multivalued subsets in both summands of `Bool ⊕ Fin 3`
with strict setwise image `{Sum.inl false, Sum.inr 0, Sum.inr 1}` on `{false} × {0, 1}`. -/
theorem exists_heteroHop_sum_nontrivial :
    ∃ op : Bool → Fin 3 → Set (Bool ⊕ Fin 3),
      (∀ x y, (op x y).Nonempty) ∧
      heteroHopSet op {false} {0, 1} = {Sum.inl false, Sum.inr 0, Sum.inr 1} := by
  refine ⟨heteroWitnessOp, fun x y ↦ ?_, ?_⟩
  · cases x <;> fin_cases y <;> simp [heteroWitnessOp]
  · ext z
    simp only [mem_heteroHopSet_iff, Set.mem_singleton_iff, Set.mem_insert_iff, exists_eq_left]
    rcases z with b | k
    · cases b <;> simp [heteroWitnessOp]
    · fin_cases k <;> simp [heteroWitnessOp]

end Hyperop

end
