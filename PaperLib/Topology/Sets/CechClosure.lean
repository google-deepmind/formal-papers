module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Topology.Order

import Mathlib.Algebra.Group.Pointwise.Set.Lattice
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Čech Closure Operators and Kuratowski's Closure-Topology Correspondence

This module develops Čech (pretopological) closure operators and Kuratowski (idempotent) closure
operators on the power set $\mathcal{P}(X)$ of an arbitrary type $X$, bridges idempotent closure
operators to order-theoretic `ClosureOperator (Set X)` structures, constructs the induced topology
of $\gamma$-closed sets, proves Kuratowski's order isomorphism between Kuratowski closure operators
and topologies on $X$, establishes equivariant action and translation subadditivity for Čech and
Kuratowski closure operators, and provides `[Nontrivial]` separation witnesses.

## Main declarations

- `TopologicalSpace.IsCechClosureOp`, `TopologicalSpace.IsKuratowskiClosureOp`: Čech closure
  operators ($\gamma(\emptyset) = \emptyset$, $A \subseteq \gamma(A)$,
  $\gamma(A \cup B) = \gamma(A) \cup \gamma(B)$) and Kuratowski closure operators (idempotent Čech
  closure operators) on `Set X`, with monotonicity and finite-union preservation.
- `TopologicalSpace.IsCechClosureOp.toClosureOperator`,
  `TopologicalSpace.IsKuratowskiClosureOp.toClosureOperator`: bridges from idempotent Čech and
  Kuratowski closure operators to `ClosureOperator (Set X)`.
- `TopologicalSpace.cechClosureTopology`, `TopologicalSpace.subset_closure_cechClosureTopology`,
  `TopologicalSpace.closure_cechClosureTopology_eq`,
  `TopologicalSpace.cechClosureTopology_closure`: topology of $\gamma$-closed sets
  $\{s \subseteq X \mid \gamma(s) = s\}$ and Kuratowski's closure-topology recovery identities.
- `TopologicalSpace.kuratowskiClosureOrderIso`: order isomorphism between Kuratowski closure
  operators `{γ : Set X → Set X // IsKuratowskiClosureOp γ}` ordered pointwise by inclusion and
  `TopologicalSpace X` ordered by refinement (`t₁ ≤ t₂` when `t₁` is finer than `t₂`).
- `TopologicalSpace.IsCechClosureOp.smul_subset_of_comm`,
  `TopologicalSpace.IsCechClosureOp.vadd_subset_of_comm`,
  `TopologicalSpace.IsCechClosureOp.smul_subset_comp_of_comm`,
  `TopologicalSpace.IsCechClosureOp.vadd_subset_comp_of_comm`,
  `TopologicalSpace.IsCechClosureOp.mul_subset_comp_of_comm`,
  `TopologicalSpace.IsCechClosureOp.add_subset_comp_of_comm`,
  `TopologicalSpace.IsCechClosureOp.mul_subset_of_comm`,
  `TopologicalSpace.IsCechClosureOp.add_subset_of_comm`: pointwise action and translation
  subadditivity for Čech and idempotent closure operators.
- `TopologicalSpace.exists_nontrivial_isKuratowskiClosureOp`,
  `TopologicalSpace.exists_nontrivial_isCechClosureOp_and_not_isKuratowskiClosureOp`,
  `TopologicalSpace.exists_nontrivial_not_isCechClosureOp`,
  `TopologicalSpace.exists_nontrivial_not_isKuratowskiClosureOp`: non-degenerate witnesses on `ℝ`
  and `ℤ` separating Kuratowski closure operators, Čech closure operators, and arbitrary set maps.

## References

* Manoranjan Singha, Sima Roy, *Compactness with ideals*, arXiv:2107.00050 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set
open scoped Pointwise Topology

/-! ### Čech and Kuratowski closure operators -/

section ClosureOperators

variable {X : Type*}

/-- A set operator $\gamma : \mathcal{P}(X) \to \mathcal{P}(X)$ is a **Čech closure operator**
(or pretopological closure operator) if $\gamma(\emptyset) = \emptyset$, $A \subseteq \gamma(A)$
for every $A \subseteq X$, and $\gamma(A \cup B) = \gamma(A) \cup \gamma(B)$ for all
$A, B \subseteq X$. -/
def IsCechClosureOp (γ : Set X → Set X) : Prop :=
  γ ∅ = ∅ ∧ (∀ A : Set X, A ⊆ γ A) ∧ ∀ A B : Set X, γ (A ∪ B) = γ A ∪ γ B

/-- Definitional equality unfolding `TopologicalSpace.IsCechClosureOp`. -/
lemma isCechClosureOp_def (γ : Set X → Set X) :
    IsCechClosureOp γ =
      (γ ∅ = ∅ ∧ (∀ A : Set X, A ⊆ γ A) ∧ ∀ A B : Set X, γ (A ∪ B) = γ A ∪ γ B) := rfl

/-- Unfolding iff characterization of `TopologicalSpace.IsCechClosureOp`. -/
@[grind =]
lemma isCechClosureOp_iff {γ : Set X → Set X} :
    IsCechClosureOp γ ↔
      γ ∅ = ∅ ∧ (∀ A : Set X, A ⊆ γ A) ∧ ∀ A B : Set X, γ (A ∪ B) = γ A ∪ γ B := Iff.rfl

/-- Groundedness of a Čech closure operator: $\gamma(\emptyset) = \emptyset$. -/
lemma IsCechClosureOp.empty {γ : Set X → Set X} (hγ : IsCechClosureOp γ) : γ ∅ = ∅ := hγ.1

/-- Extensivity of a Čech closure operator: $A \subseteq \gamma(A)$. -/
lemma IsCechClosureOp.subset {γ : Set X → Set X} (hγ : IsCechClosureOp γ) (A : Set X) :
    A ⊆ γ A := hγ.2.1 A

/-- Binary union additivity of a Čech closure operator:
$\gamma(A \cup B) = \gamma(A) \cup \gamma(B)$. -/
lemma IsCechClosureOp.union {γ : Set X → Set X} (hγ : IsCechClosureOp γ) (A B : Set X) :
    γ (A ∪ B) = γ A ∪ γ B := hγ.2.2 A B

/-- Every Čech closure operator on $X$ is monotone with respect to inclusion. -/
lemma IsCechClosureOp.mono {γ : Set X → Set X} (hγ : IsCechClosureOp γ) : Monotone γ :=
  fun A B h ↦ by
    have hu := hγ.union A B
    rw [union_eq_self_of_subset_left h] at hu
    exact hu ▸ subset_union_left

/-- Every Čech closure operator preserves the whole carrier: $\gamma(X) = X$. -/
lemma IsCechClosureOp.univ {γ : Set X → Set X} (hγ : IsCechClosureOp γ) :
    γ Set.univ = Set.univ :=
  univ_subset_iff.mp (hγ.subset Set.univ)

/-- Under a Čech closure operator, $\gamma(A) = \emptyset$ if and only if $A = \emptyset$. -/
lemma IsCechClosureOp.eq_empty_iff {γ : Set X → Set X} (hγ : IsCechClosureOp γ) {A : Set X} :
    γ A = ∅ ↔ A = ∅ :=
  ⟨fun h ↦ eq_empty_of_subset (hγ.subset A) h, fun h ↦ h ▸ hγ.empty⟩

/-- Under a Čech closure operator, $\gamma(A)$ is nonempty if and only if $A$ is nonempty. -/
lemma IsCechClosureOp.nonempty_iff {γ : Set X → Set X} (hγ : IsCechClosureOp γ) {A : Set X} :
    (γ A).Nonempty ↔ A.Nonempty := by
  rw [← ne_empty_iff_nonempty, ← ne_empty_iff_nonempty, not_iff_not]
  exact hγ.eq_empty_iff

/-- Binary intersection inclusion: $\gamma(A \cap B) \subseteq \gamma(A) \cap \gamma(B)$. -/
lemma IsCechClosureOp.inter_subset {γ : Set X → Set X} (hγ : IsCechClosureOp γ) (A B : Set X) :
    γ (A ∩ B) ⊆ γ A ∩ γ B :=
  subset_inter (hγ.mono inter_subset_left) (hγ.mono inter_subset_right)

/-- Every Čech closure operator commutes with `Finset`-indexed unions. -/
lemma IsCechClosureOp.biUnion_finset {ι : Type*} {γ : Set X → Set X} (hγ : IsCechClosureOp γ)
    (s : Finset ι) (f : ι → Set X) : γ (⋃ i ∈ s, f i) = ⋃ i ∈ s, γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hγ.empty]
  | insert a s _ ih => simp [hγ.union, ih]

/-- Every Čech closure operator commutes with unions indexed by a finite type or sort. -/
lemma IsCechClosureOp.iUnion_of_finite {ι : Sort*} [Finite ι] {γ : Set X → Set X}
    (hγ : IsCechClosureOp γ) (f : ι → Set X) : γ (⋃ i, f i) = ⋃ i, γ (f i) := by
  cases nonempty_fintype (PLift ι)
  have h1 : ∀ g : ι → Set X, (⋃ i, g i) = ⋃ x ∈ (Finset.univ : Finset (PLift ι)), g x.down :=
    fun g ↦ by ext y; simp [PLift.exists]
  rw [h1 f, hγ.biUnion_finset, h1 (fun i ↦ γ (f i))]

/-- Every Čech closure operator commutes with `Fin`-indexed unions. -/
lemma IsCechClosureOp.iUnion_fin {γ : Set X → Set X} (hγ : IsCechClosureOp γ) {n : ℕ}
    (f : Fin n → Set X) : γ (⋃ k, f k) = ⋃ k, γ (f k) :=
  hγ.iUnion_of_finite f

/-- A set operator $\gamma : \mathcal{P}(X) \to \mathcal{P}(X)$ is a **Kuratowski closure
operator** if it is a Čech closure operator satisfying $\gamma(\gamma(A)) = \gamma(A)$ for every
$A \subseteq X$. -/
def IsKuratowskiClosureOp (γ : Set X → Set X) : Prop :=
  IsCechClosureOp γ ∧ ∀ A : Set X, γ (γ A) = γ A

/-- Definitional equality unfolding `TopologicalSpace.IsKuratowskiClosureOp`. -/
lemma isKuratowskiClosureOp_def (γ : Set X → Set X) :
    IsKuratowskiClosureOp γ = (IsCechClosureOp γ ∧ ∀ A : Set X, γ (γ A) = γ A) := rfl

/-- Unfolding iff characterization of `TopologicalSpace.IsKuratowskiClosureOp`. -/
@[grind =]
lemma isKuratowskiClosureOp_iff {γ : Set X → Set X} :
    IsKuratowskiClosureOp γ ↔ IsCechClosureOp γ ∧ ∀ A : Set X, γ (γ A) = γ A := Iff.rfl

/-- Every Kuratowski closure operator is a Čech closure operator. -/
lemma IsKuratowskiClosureOp.isCechClosureOp {γ : Set X → Set X} (hγ : IsKuratowskiClosureOp γ) :
    IsCechClosureOp γ := hγ.1

/-- Idempotence of a Kuratowski closure operator: $\gamma(\gamma(A)) = \gamma(A)$. -/
lemma IsKuratowskiClosureOp.idempotent {γ : Set X → Set X} (hγ : IsKuratowskiClosureOp γ)
    (A : Set X) : γ (γ A) = γ A := hγ.2 A

/-- Groundedness of a Kuratowski closure operator: $\gamma(\emptyset) = \emptyset$. -/
lemma IsKuratowskiClosureOp.empty {γ : Set X → Set X} (hγ : IsKuratowskiClosureOp γ) :
    γ ∅ = ∅ := hγ.isCechClosureOp.empty

/-- Extensivity of a Kuratowski closure operator: $A \subseteq \gamma(A)$. -/
lemma IsKuratowskiClosureOp.subset {γ : Set X → Set X} (hγ : IsKuratowskiClosureOp γ)
    (A : Set X) : A ⊆ γ A := hγ.isCechClosureOp.subset A

/-- Binary union additivity of a Kuratowski closure operator. -/
lemma IsKuratowskiClosureOp.union {γ : Set X → Set X} (hγ : IsKuratowskiClosureOp γ)
    (A B : Set X) : γ (A ∪ B) = γ A ∪ γ B := hγ.isCechClosureOp.union A B

/-- Monotonicity of a Kuratowski closure operator under inclusion. -/
lemma IsKuratowskiClosureOp.mono {γ : Set X → Set X} (hγ : IsKuratowskiClosureOp γ) :
    Monotone γ := hγ.isCechClosureOp.mono

/-- Closure-minimality equivalence: $A \subseteq \gamma(B) \iff \gamma(A) \subseteq \gamma(B)$. -/
lemma IsKuratowskiClosureOp.subset_iff {γ : Set X → Set X} (hγ : IsKuratowskiClosureOp γ)
    {A B : Set X} : A ⊆ γ B ↔ γ A ⊆ γ B :=
  ⟨fun h ↦ hγ.idempotent B ▸ hγ.mono h, (hγ.subset A).trans⟩

/-- Every Čech closure operator $\gamma$ satisfying $\gamma(\gamma(A)) = \gamma(A)$ for all
$A \subseteq X$ induces an order-theoretic `ClosureOperator` on `Set X`. -/
@[simps!]
def IsCechClosureOp.toClosureOperator {γ : Set X → Set X} (hγ : IsCechClosureOp γ)
    (hidem : ∀ A : Set X, γ (γ A) = γ A) : ClosureOperator (Set X) where
  toFun := γ
  monotone' := hγ.mono
  le_closure' := hγ.subset
  idempotent' := hidem

/-- Every Kuratowski closure operator $\gamma$ on $X$ induces an order-theoretic
`ClosureOperator` on `Set X` whose closed elements are the fixed points $\gamma(A) = A$. -/
@[simps!]
def IsKuratowskiClosureOp.toClosureOperator {γ : Set X → Set X} (hγ : IsKuratowskiClosureOp γ) :
    ClosureOperator (Set X) :=
  hγ.isCechClosureOp.toClosureOperator hγ.idempotent

/-- On any type $X$, the identity operator on $\mathcal{P}(X)$ is a Čech closure operator. -/
lemma isCechClosureOp_id : IsCechClosureOp (id : Set X → Set X) :=
  ⟨rfl, fun _ ↦ Subset.rfl, fun _ _ ↦ rfl⟩

/-- On any type $X$, the identity operator on $\mathcal{P}(X)$ is a Kuratowski closure operator. -/
lemma isKuratowskiClosureOp_id : IsKuratowskiClosureOp (id : Set X → Set X) :=
  ⟨isCechClosureOp_id, fun _ ↦ rfl⟩

end ClosureOperators

/-! ### Induced topology and Kuratowski's order isomorphism -/

section InducedTopologyAndOrderIso

variable {X : Type*}

/-- In any topological space $X$, topological `closure` is a Kuratowski closure operator. -/
theorem isKuratowskiClosureOp_closure [TopologicalSpace X] :
    IsKuratowskiClosureOp (closure : Set X → Set X) :=
  ⟨⟨closure_empty, fun _ ↦ subset_closure, fun _ _ ↦ closure_union⟩, fun _ ↦ closure_closure⟩

/-- In any topological space $X$, topological `closure` is a Čech closure operator. -/
lemma isCechClosureOp_closure [TopologicalSpace X] :
    IsCechClosureOp (closure : Set X → Set X) :=
  isKuratowskiClosureOp_closure.isCechClosureOp

/-- Given a Čech closure operator $\gamma : \mathcal{P}(X) \to \mathcal{P}(X)$,
`cechClosureTopology γ hγ` is the topology on $X$ whose closed sets are the $\gamma$-closed subsets
$\{s \subseteq X \mid \gamma(s) = s\}$. -/
@[instance_reducible]
def cechClosureTopology (γ : Set X → Set X) (hγ : IsCechClosureOp γ) : TopologicalSpace X :=
  TopologicalSpace.ofClosed {s : Set X | γ s = s} hγ.empty
    (fun A hA ↦ Subset.antisymm
      (subset_sInter fun s hs ↦ hA hs ▸ hγ.mono (sInter_subset_of_mem hs))
      (hγ.subset (⋂₀ A)))
    (fun A hA B hB ↦ by simp only [mem_ofPred_eq] at hA hB ⊢; rw [hγ.union, hA, hB])

/-- Definitional equality unfolding `TopologicalSpace.cechClosureTopology`. -/
lemma cechClosureTopology_def (γ : Set X → Set X) (hγ : IsCechClosureOp γ) :
    cechClosureTopology γ hγ =
      TopologicalSpace.ofClosed {s : Set X | γ s = s} hγ.empty
        (fun A hA ↦ Subset.antisymm
          (subset_sInter fun s hs ↦ hA hs ▸ hγ.mono (sInter_subset_of_mem hs))
          (hγ.subset (⋂₀ A)))
        (fun A hA B hB ↦ by simp only [mem_ofPred_eq] at hA hB ⊢; rw [hγ.union, hA, hB]) := rfl

/-- A subset $s \subseteq X$ is open in `cechClosureTopology γ hγ` iff $\gamma(s^c) = s^c$. -/
@[simp]
lemma isOpen_cechClosureTopology_iff {γ : Set X → Set X} (hγ : IsCechClosureOp γ) (s : Set X) :
    @IsOpen X (cechClosureTopology γ hγ) s ↔ γ sᶜ = sᶜ := Iff.rfl

/-- A subset $s \subseteq X$ is closed in `cechClosureTopology γ hγ` iff $\gamma(s) = s$. -/
@[simp]
lemma isClosed_cechClosureTopology_iff {γ : Set X → Set X} (hγ : IsCechClosureOp γ) (s : Set X) :
    @IsClosed X (cechClosureTopology γ hγ) s ↔ γ s = s := by
  let _ : TopologicalSpace X := cechClosureTopology γ hγ
  rw [← isOpen_compl_iff, isOpen_cechClosureTopology_iff, compl_compl]

/-- A subset $s \subseteq X$ is closed in `cechClosureTopology γ hγ` iff $\gamma(s) \subseteq s$. -/
lemma isClosed_cechClosureTopology_iff_subset {γ : Set X → Set X} (hγ : IsCechClosureOp γ)
    (s : Set X) : @IsClosed X (cechClosureTopology γ hγ) s ↔ γ s ⊆ s := by
  rw [isClosed_cechClosureTopology_iff]
  exact ⟨fun h ↦ h.le, fun h ↦ Subset.antisymm h (hγ.subset s)⟩

/-- Pointwise dominance $\gamma_1 \le \gamma_2$ between Čech closure operators induces refinement
`cechClosureTopology γ₁ hγ₁ ≤ cechClosureTopology γ₂ hγ₂` on the induced topologies. -/
lemma cechClosureTopology_mono {γ₁ γ₂ : Set X → Set X} (hγ₁ : IsCechClosureOp γ₁)
    (hγ₂ : IsCechClosureOp γ₂) (hle : ∀ A : Set X, γ₁ A ⊆ γ₂ A) :
    cechClosureTopology γ₁ hγ₁ ≤ cechClosureTopology γ₂ hγ₂ := by
  intro U hU
  rw [isOpen_cechClosureTopology_iff] at hU ⊢
  exact Subset.antisymm ((hle Uᶜ).trans hU.le) (hγ₁.subset Uᶜ)

/-- For any Čech closure operator $\gamma$ on $X$, the $\gamma$-closure of $A \subseteq X$ is
contained in its topological closure under `cechClosureTopology γ hγ`. -/
theorem subset_closure_cechClosureTopology {γ : Set X → Set X} (hγ : IsCechClosureOp γ)
    (A : Set X) : γ A ⊆ @closure X (cechClosureTopology γ hγ) A := by
  let _ : TopologicalSpace X := cechClosureTopology γ hγ
  have hcl : IsClosed (closure A) := isClosed_closure
  rw [isClosed_cechClosureTopology_iff] at hcl
  exact hcl ▸ hγ.mono subset_closure

/-- **Kuratowski's closure-topology theorem**: if $\gamma$ is a Kuratowski closure operator on $X$,
then topological closure in `cechClosureTopology γ hγ.isCechClosureOp` coincides with $\gamma$. -/
theorem closure_cechClosureTopology_eq {γ : Set X → Set X} (hγ : IsKuratowskiClosureOp γ)
    (A : Set X) : @closure X (cechClosureTopology γ hγ.isCechClosureOp) A = γ A := by
  let _ : TopologicalSpace X := cechClosureTopology γ hγ.isCechClosureOp
  refine Subset.antisymm ?_ (subset_closure_cechClosureTopology hγ.isCechClosureOp A)
  have hclosed : IsClosed (γ A) := (isClosed_cechClosureTopology_iff hγ.isCechClosureOp _).mpr
    (hγ.idempotent A)
  exact closure_minimal (hγ.subset A) hclosed

/-- **Kuratowski's closure-topology recovery**: on any topological space $(X, t)$, the topology
`cechClosureTopology` induced by the topological closure operator of $t$ equals $t$. -/
theorem cechClosureTopology_closure (t : TopologicalSpace X) :
    cechClosureTopology (@closure X t) (@isCechClosureOp_closure X t) = t := by
  rw [TopologicalSpace.ext_iff]
  intro s
  rw [isOpen_cechClosureTopology_iff, closure_eq_iff_isClosed, isClosed_compl_iff]

/-- **Kuratowski's closure-topology order isomorphism**: Kuratowski closure operators on $X$
ordered pointwise by inclusion (`γ₁ ≤ γ₂` iff `∀ A, γ₁ A ⊆ γ₂ A`) correspond order-isomorphically
to topologies on $X$ ordered by refinement (`t₁ ≤ t₂` iff every `t₂`-open set is `t₁`-open). -/
def kuratowskiClosureOrderIso (X : Type*) :
    {γ : Set X → Set X // IsKuratowskiClosureOp γ} ≃o TopologicalSpace X where
  toFun γ := cechClosureTopology γ.val γ.property.isCechClosureOp
  invFun t := ⟨@closure X t, @isKuratowskiClosureOp_closure X t⟩
  left_inv := fun ⟨_, hγ⟩ ↦ Subtype.ext (funext (closure_cechClosureTopology_eq hγ))
  right_inv t := cechClosureTopology_closure t
  map_rel_iff' {γ₁ γ₂} := ⟨fun h A ↦ by
      simpa only [closure_cechClosureTopology_eq γ₁.property,
        closure_cechClosureTopology_eq γ₂.property] using @closure.mono X _ _ A h,
    cechClosureTopology_mono γ₁.property.isCechClosureOp γ₂.property.isCechClosureOp⟩

/-- Definitional unfolding of `TopologicalSpace.kuratowskiClosureOrderIso`. -/
lemma kuratowskiClosureOrderIso_def (X : Type*) :
    (kuratowskiClosureOrderIso X :
      {γ : Set X → Set X // IsKuratowskiClosureOp γ} → TopologicalSpace X) =
      fun γ ↦ cechClosureTopology γ.val γ.property.isCechClosureOp := rfl

/-- Forward evaluation of `TopologicalSpace.kuratowskiClosureOrderIso`. -/
@[simp]
lemma kuratowskiClosureOrderIso_apply (γ : {γ : Set X → Set X // IsKuratowskiClosureOp γ}) :
    kuratowskiClosureOrderIso X γ = cechClosureTopology γ.val γ.property.isCechClosureOp := rfl

/-- Inverse evaluation of `TopologicalSpace.kuratowskiClosureOrderIso` as a subtype element. -/
lemma kuratowskiClosureOrderIso_symm_apply (t : TopologicalSpace X) :
    (kuratowskiClosureOrderIso X).symm t = ⟨@closure X t, @isKuratowskiClosureOp_closure X t⟩ := rfl

/-- Underlying closure operator of `(TopologicalSpace.kuratowskiClosureOrderIso X).symm t`. -/
@[simp]
lemma coe_kuratowskiClosureOrderIso_symm_apply (t : TopologicalSpace X) :
    ((kuratowskiClosureOrderIso X).symm t : Set X → Set X) = @closure X t := rfl

end InducedTopologyAndOrderIso

/-! ### Pointwise action and translation subadditivity -/

section ActionAndTranslationSubadditivity

/-- For any Čech closure operator $\gamma$ on $X$ that commutes with left scalar action maps
$g \cdot (-)$ for all $g \in A$, one has $A \cdot \gamma(B) \subseteq \gamma(A \cdot B)$. -/
@[to_additive
/-- For any Čech closure operator $\gamma$ on $X$ that commutes with additive action translations
$g +ᵥ (-)$ for all $g \in A$, one has $A +ᵥ \gamma(B) \subseteq \gamma(A +ᵥ B)$. -/]
lemma IsCechClosureOp.smul_subset_of_comm {G X : Type*} [SMul G X] {γ : Set X → Set X}
    (hγ : IsCechClosureOp γ) {A : Set G} {B : Set X}
    (hcomm : ∀ g ∈ A, γ (g • B) = g • γ B) : A • γ B ⊆ γ (A • B) := by
  rw [← iUnion_smul_left_image]
  refine iUnion₂_subset fun g hg ↦ ?_
  rw [← hcomm g hg]
  refine hγ.mono ?_
  rw [← iUnion_smul_left_image]
  exact subset_biUnion_of_mem (u := fun a ↦ a • B) hg

/-- If $\gamma_X$ is a Čech closure operator on $X$, $\gamma_G$ is a set operator on $G$,
$\gamma_X(g \cdot B) = g \cdot \gamma_X(B)$ for all $g \in A$, and
$(\cdot \, x)(\gamma_G(A)) \subseteq \gamma_X((\cdot \, x)(A))$ for all $x \in \gamma_X(B)$, then
$\gamma_G(A) \cdot \gamma_X(B) \subseteq \gamma_X(\gamma_X(A \cdot B))$. -/
@[to_additive
/-- If $\gamma_X$ is a Čech closure operator on $X$, $\gamma_G$ is a set operator on $G$,
$\gamma_X(g +ᵥ B) = g +ᵥ \gamma_X(B)$ for all $g \in A$, and
$(+ᵥ \, x)(\gamma_G(A)) \subseteq \gamma_X((+ᵥ \, x)(A))$ for all $x \in \gamma_X(B)$, then
$\gamma_G(A) +ᵥ \gamma_X(B) \subseteq \gamma_X(\gamma_X(A +ᵥ B))$. -/]
lemma IsCechClosureOp.smul_subset_comp_of_comm {G X : Type*} [SMul G X] {γG : Set G → Set G}
    {γX : Set X → Set X} (hγX : IsCechClosureOp γX) {A : Set G} {B : Set X}
    (hleft : ∀ g ∈ A, γX (g • B) = g • γX B)
    (hright : ∀ x ∈ γX B, (· • x) '' γG A ⊆ γX ((· • x) '' A)) :
    γG A • γX B ⊆ γX (γX (A • B)) := by
  have h1 : A • γX B ⊆ γX (A • B) := hγX.smul_subset_of_comm hleft
  have h2 : γG A • γX B ⊆ γX (A • γX B) := by
    rw [← iUnion_smul_right_image]
    refine iUnion₂_subset fun x hx ↦ (hright x hx).trans ?_
    exact hγX.mono (by
      rw [← iUnion_smul_right_image]
      exact subset_biUnion_of_mem (u := fun b ↦ (· • b) '' A) hx)
  exact h2.trans (hγX.mono h1)

/-- For any Čech closure operator $\gamma$ on a multiplicative magma $G$ that commutes with left
and right multiplications, $\gamma(A) \cdot \gamma(B) \subseteq \gamma(\gamma(A \cdot B))$ for all
$A, B \subseteq G$. -/
@[to_additive
/-- For any Čech closure operator $\gamma$ on an additive magma $G$ that commutes with left and
right translations, $\gamma(A) + \gamma(B) \subseteq \gamma(\gamma(A + B))$ for all
$A, B \subseteq G$. -/]
lemma IsCechClosureOp.mul_subset_comp_of_comm {G : Type*} [Mul G] {γ : Set G → Set G}
    (hγ : IsCechClosureOp γ)
    (hleft : ∀ (g : G) (S : Set G), γ ((g * ·) '' S) = (g * ·) '' γ S)
    (hright : ∀ (g : G) (S : Set G), γ ((· * g) '' S) = (· * g) '' γ S)
    (A B : Set G) : γ A * γ B ⊆ γ (γ (A * B)) :=
  hγ.smul_subset_comp_of_comm (fun g _ ↦ hleft g B) fun x _ ↦ (hright x A).ge

/-- For any Čech closure operator $\gamma$ on a multiplicative magma $G$ that is idempotent and
commutes with left and right multiplications,
$\gamma(A) \cdot \gamma(B) \subseteq \gamma(A \cdot B)$ for all $A, B \subseteq G$. -/
@[to_additive
/-- For any Čech closure operator $\gamma$ on an additive magma $G$ that is idempotent and commutes
with left and right translations, $\gamma(A) + \gamma(B) \subseteq \gamma(A + B)$ for all
$A, B \subseteq G$. -/]
lemma IsCechClosureOp.mul_subset_of_comm {G : Type*} [Mul G] {γ : Set G → Set G}
    (hγ : IsCechClosureOp γ) (hidem : ∀ S : Set G, γ (γ S) = γ S)
    (hleft : ∀ (g : G) (S : Set G), γ ((g * ·) '' S) = (g * ·) '' γ S)
    (hright : ∀ (g : G) (S : Set G), γ ((· * g) '' S) = (· * g) '' γ S)
    (A B : Set G) : γ A * γ B ⊆ γ (A * B) :=
  (hγ.mul_subset_comp_of_comm hleft hright A B).trans (hidem (A * B)).le

/-- For any Kuratowski closure operator $\gamma$ on a multiplicative magma $G$ that commutes with
left and right multiplications, $\gamma(A) \cdot \gamma(B) \subseteq \gamma(A \cdot B)$ for all
$A, B \subseteq G$. -/
@[to_additive
/-- For any Kuratowski closure operator $\gamma$ on an additive magma $G$ that commutes with left
and right translations, $\gamma(A) + \gamma(B) \subseteq \gamma(A + B)$ for all
$A, B \subseteq G$. -/]
lemma IsKuratowskiClosureOp.mul_subset_of_comm {G : Type*} [Mul G] {γ : Set G → Set G}
    (hγ : IsKuratowskiClosureOp γ)
    (hleft : ∀ (g : G) (S : Set G), γ ((g * ·) '' S) = (g * ·) '' γ S)
    (hright : ∀ (g : G) (S : Set G), γ ((· * g) '' S) = (· * g) '' γ S)
    (A B : Set G) : γ A * γ B ⊆ γ (A * B) :=
  hγ.isCechClosureOp.mul_subset_of_comm hγ.idempotent hleft hright A B

end ActionAndTranslationSubadditivity

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private def intStepThickening (A : Set ℤ) : Set ℤ :=
  {k : ℤ | k ∈ A ∨ k - 1 ∈ A ∨ k + 1 ∈ A}

private lemma isCechClosureOp_intStepThickening : IsCechClosureOp intStepThickening :=
  ⟨by ext k; simp [intStepThickening], fun _ _ hk ↦ Or.inl hk, fun _ _ ↦ by
    ext k; simp only [intStepThickening, mem_ofPred_eq, mem_union]; tauto⟩

private lemma not_isKuratowskiClosureOp_intStepThickening :
    ¬ IsKuratowskiClosureOp intStepThickening := fun h ↦ by
  have h1 : (1 : ℤ) ∈ intStepThickening ({0} : Set ℤ) := by simp [intStepThickening]
  have h2 : (2 : ℤ) ∈ intStepThickening (intStepThickening ({0} : Set ℤ)) :=
    Or.inr (Or.inl (by simpa using h1))
  rw [h.idempotent] at h2
  simp [intStepThickening] at h2

/-- There exists a nontrivial carrier $X$ and a Kuratowski closure operator on $X$ distinct from
the identity operator (namely Euclidean `closure` on $\mathbb{R}$, where
$0 \in \overline{(0, 1)} \setminus (0, 1)$). -/
theorem exists_nontrivial_isKuratowskiClosureOp :
    ∃ (X : Type) (_ : Nontrivial X) (γ : Set X → Set X),
      IsKuratowskiClosureOp γ ∧ γ ≠ id := by
  refine ⟨ℝ, inferInstance, closure, isKuratowskiClosureOp_closure, fun h ↦ ?_⟩
  have hmem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  rw [h] at hmem
  exact (lt_irrefl (0 : ℝ)) hmem.1

/-- There exists a nontrivial carrier $X$ and a Čech closure operator on $X$ that is not a
Kuratowski closure operator (namely unit-step thickening on $\mathbb{Z}$). -/
theorem exists_nontrivial_isCechClosureOp_and_not_isKuratowskiClosureOp :
    ∃ (X : Type) (_ : Nontrivial X) (γ : Set X → Set X),
      IsCechClosureOp γ ∧ ¬ IsKuratowskiClosureOp γ :=
  ⟨ℤ, inferInstance, intStepThickening, isCechClosureOp_intStepThickening,
    not_isKuratowskiClosureOp_intStepThickening⟩

/-- There exists a nontrivial carrier $X$ and a set operator on $X$ that is not a Čech closure
operator (namely the constant `Set.univ` operator on $\mathbb{Z}$). -/
theorem exists_nontrivial_not_isCechClosureOp :
    ∃ (X : Type) (_ : Nontrivial X) (γ : Set X → Set X), ¬ IsCechClosureOp γ :=
  ⟨ℤ, inferInstance, fun _ ↦ univ, fun h ↦ notMem_empty 0 (h.empty ▸ mem_univ (0 : ℤ))⟩

/-- There exists a nontrivial carrier $X$ and a set operator on $X$ that is not a Kuratowski
closure operator. -/
theorem exists_nontrivial_not_isKuratowskiClosureOp :
    ∃ (X : Type) (_ : Nontrivial X) (γ : Set X → Set X), ¬ IsKuratowskiClosureOp γ :=
  ⟨ℤ, inferInstance, intStepThickening, not_isKuratowskiClosureOp_intStepThickening⟩

end Witnesses

end TopologicalSpace
