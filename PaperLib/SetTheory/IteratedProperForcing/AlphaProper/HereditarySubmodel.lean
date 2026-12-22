module

public import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection
public import PaperLib.SetTheory.IteratedProperForcing.CountableClub

import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Skolem
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Elementary Submodels of $H(\kappa)$ and Countable Submodels of $H(\omega_1)$

This module develops the theory of elementary substructures of the hereditary cardinality levels
$(H_\kappa, \in)$ and $(H_\kappa, \in, \lhd^*)$ (where $\lhd^*$ is a relation/well-ordering on
$H_\kappa$) over `ZFSet.{u}`, together with the family $\mathcal{S}$
(`ZFSet.countableElemSubmodels`) of countable elementary submodels of $(H_{\omega_1}, \in)$:

1. **First-order language $\mathcal{L}_{\in, \lhd^*}$ and carrier wrapper**:
   `FirstOrder.Language.setTheoryWO`, the inclusion `FirstOrder.Language.LHom.setTheoryToWO`,
   and the carrier wrapper `ZFSet.HCarrier κ wo` supporting `Language.setTheoryWO.Structure`
   alongside the induced `Language.setTheory`-substructure predicates `ZFSet.IsElemSubmodelIn` and
   `ZFSet.IsWOElemSubmodelIn`.
2. **Basic closure and transitivity of countable submodels of $H(\omega_1)$**:
   for any regular $\kappa \ge \aleph_0$, countable $N \prec H_\kappa$ belong to $H_\kappa$ and are
   nonempty, closed under pairs, unions, and finite ordinals; for $\kappa \ge \aleph_1$,
   $\omega \subseteq N$ and $H_{\aleph_1}$ is $0$-definable in $(H_\kappa, \in)$, so
   $N \cap H_{\aleph_1} \prec H_{\aleph_1}$ and membership $N_1 \in N_2$ projects to
   $N_1 \cap H_{\aleph_1} \in N_2 \cap H_{\aleph_1}$. Every $M \in \mathcal{S}$ is transitive
   (`ZFSet.isTransitive_of_mem_countableElemSubmodels`).
3. **Ordinal height $\delta_N = N \cap \omega_1$ and club existence**:
   `ZFSet.ordHeight` satisfies $\delta_M < \omega_1$, $\omega \le \delta_M$,
   `Order.IsSuccLimit`, $A \in B \implies \delta_A < \delta_B$ for $A, B \in \mathcal{S}$, and
   both $(H_\lambda, \in, \lhd^*)$ and $(H_{\omega_1}, \in)$ admit clubs of countable elementary
   submodels.

## Main declarations

* `FirstOrder.Language.setTheoryWORel`, `FirstOrder.Language.setTheoryWO`,
  `FirstOrder.Language.LHom.setTheoryToWO`, `ZFSet.HCarrier`, `ZFSet.HCarrier.equivSubstructure`,
  `ZFSet.HCarrier.equivSubstructure_apply`, `ZFSet.HCarrier.equivSubstructure_symm_apply`,
  `ZFSet.hereditarilySubstructure`, `ZFSet.IsElemSubmodelIn`, `ZFSet.IsWOElemSubmodelIn`,
  `ZFSet.IsWOElemSubmodelIn.isElemSubmodelIn`, `ZFSet.countableElemSubmodels`, `ZFSet.ordHeight`,
  `ZFSet.IsElemSubmodelIn.mem_hereditarilyLt`, `ZFSet.IsElemSubmodelIn.omega_subset`,
  `ZFSet.isTransitive_of_mem_countableElemSubmodels`,
  `ZFSet.IsElemSubmodelIn.hereditarilyLt_aleph_one_inter`,
  `ZFSet.IsElemSubmodelIn.inter_hereditarilyLt_aleph_one_mem_of_mem`,
  `ZFSet.exists_club_countable_isWOElemSubmodelIn`, `ZFSet.exists_isWOElemSubmodelIn_of_countable`,
  `ZFSet.exists_mem_countableElemSubmodels_of_countable`.

## References

* Mohammad Golshani, Rouholah Hoseini Naveh, *Adding Abraham clubs and $\alpha$-properness*,
  arXiv:2409.09697 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal

namespace FirstOrder.Language

/-- Relation symbols of the language $\mathcal{L}_{\in, \lhd^*}$: binary membership `mem` and
binary well-ordering relation `wo`. -/
inductive setTheoryWORel : ℕ → Type
  /-- The binary set-membership relation symbol $\dot{\in}$. -/
  | mem : setTheoryWORel 2
  /-- The binary well-ordering relation symbol $\dot{\lhd}^*$. -/
  | wo : setTheoryWORel 2
  deriving DecidableEq

/-- The purely relational first-order language $\mathcal{L}_{\in, \lhd^*}$ with binary relation
symbols `.mem` and `.wo`. -/
protected def setTheoryWO : Language.{0, 0} :=
  ⟨fun _ ↦ Empty, setTheoryWORel⟩
  deriving IsRelational

namespace setTheoryWO

/-- The binary membership symbol of `Language.setTheoryWO`. -/
abbrev memSymb : Language.setTheoryWO.Relations 2 := .mem

/-- The binary well-ordering symbol of `Language.setTheoryWO`. -/
abbrev woSymb : Language.setTheoryWO.Relations 2 := .wo

instance instFintypeRelationsTwo : Fintype (Language.setTheoryWO.Relations 2) :=
  Fintype.ofEquiv (Fin 2)
    { toFun := fun i ↦ if i = 0 then setTheoryWORel.mem else setTheoryWORel.wo
      invFun := fun | .mem => 0 | .wo => 1
      left_inv := fun i ↦ match i with | 0 => rfl | 1 => rfl
      right_inv := fun r ↦ by cases r <;> rfl }

instance instCountableSymbols : Countable Language.setTheoryWO.Symbols := by
  have hfin : Finite Language.setTheoryWO.Symbols :=
    Finite.of_equiv (Fin 2)
      { toFun := fun i ↦ if i = 0 then Sum.inr ⟨2, setTheoryWORel.mem⟩
          else Sum.inr ⟨2, setTheoryWORel.wo⟩
        invFun := fun
          | Sum.inl ⟨_, e⟩ => e.elim
          | Sum.inr ⟨n, r⟩ => match n, r with | 2, .mem => 0 | 2, .wo => 1
        left_inv := fun i ↦ match i with | 0 => rfl | 1 => rfl
        right_inv := fun
          | Sum.inl ⟨_, e⟩ => e.elim
          | Sum.inr ⟨n, r⟩ => match n, r with | 2, .mem => rfl | 2, .wo => rfl }
  exact @Finite.to_countable _ hfin

end setTheoryWO

/-- Canonical language embedding `Language.setTheory →ᴸ Language.setTheoryWO` sending `.mem` to
`.mem`. -/
def LHom.setTheoryToWO : Language.setTheory →ᴸ Language.setTheoryWO where
  onFunction := fun {_} f ↦ Empty.elim f
  onRelation {_} r := match r with | .mem => .mem

end FirstOrder.Language

namespace ZFSet

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal

/-! ### Carrier wrapper for $(H_\kappa, \in, \lhd^*)$ and elementary submodel predicates -/

section SubmodelDefs

/-- Carrier wrapper for `H_ κ` parameterized by a binary relation `wo : ↥(H_ κ) → ↥(H_ κ) → Prop`,
supporting the canonical `Language.setTheoryWO`-structure `(H_ κ, ∈, wo)`. -/
@[ext]
structure HCarrier (κ : Cardinal.{u}) (wo : ↥(H_ κ) → ↥(H_ κ) → Prop) : Type (u + 1) where
  /-- Underlying ZFC set in `H_ κ`. -/
  val : ZFSet.{u}
  /-- Membership witness `val ∈ H_ κ`. -/
  mem : val ∈ H_ κ

/-- The element of `↥(H_ κ)` underlying `x : HCarrier κ wo`. -/
def HCarrier.toMem {κ : Cardinal.{u}} {wo : ↥(H_ κ) → ↥(H_ κ) → Prop}
    (x : HCarrier κ wo) : ↥(H_ κ) :=
  ⟨x.val, x.mem⟩

/-- Canonical `Language.setTheoryWO`-structure on `HCarrier κ wo`, interpreting `.mem` as `∈` and
`.wo` as `wo`. -/
instance HCarrier.instStructureSetTheoryWO (κ : Cardinal.{u})
    (wo : ↥(H_ κ) → ↥(H_ κ) → Prop) : Language.setTheoryWO.Structure (HCarrier κ wo) where
  RelMap
    | .mem, xs => (xs 0).val ∈ (xs 1).val
    | .wo, xs => wo (xs 0).toMem (xs 1).toMem

@[simp, grind =]
theorem HCarrier.relMap_memSymb {κ : Cardinal.{u}} {wo : ↥(H_ κ) → ↥(H_ κ) → Prop}
    (xs : Fin 2 → HCarrier κ wo) :
    RelMap setTheoryWO.memSymb xs ↔ (xs 0).val ∈ (xs 1).val :=
  Iff.rfl

@[simp, grind =]
theorem HCarrier.relMap_woSymb {κ : Cardinal.{u}} {wo : ↥(H_ κ) → ↥(H_ κ) → Prop}
    (xs : Fin 2 → HCarrier κ wo) :
    RelMap setTheoryWO.woSymb xs ↔ wo (xs 0).toMem (xs 1).toMem :=
  Iff.rfl

/-- Canonical equivalence `HCarrier κ wo ≃ ↥((H_ κ).toSubstructure)` preserving `∈`. -/
def HCarrier.equivSubstructure (κ : Cardinal.{u}) (wo : ↥(H_ κ) → ↥(H_ κ) → Prop) :
    HCarrier κ wo ≃ ↥((H_ κ).toSubstructure) where
  toFun x := ⟨x.val, mem_toSubstructure_iff.mpr x.mem⟩
  invFun x := ⟨x.val, mem_toSubstructure_iff.mp x.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

@[simp, grind =]
theorem HCarrier.equivSubstructure_apply {κ : Cardinal.{u}}
    {wo : ↥(H_ κ) → ↥(H_ κ) → Prop} (x : HCarrier κ wo) :
    (HCarrier.equivSubstructure κ wo x).val = x.val :=
  rfl

@[simp, grind =]
theorem HCarrier.equivSubstructure_symm_apply {κ : Cardinal.{u}}
    {wo : ↥(H_ κ) → ↥(H_ κ) → Prop} (x : ↥((H_ κ).toSubstructure)) :
    ((HCarrier.equivSubstructure κ wo).symm x).val = x.val :=
  rfl

/-- The `Language.setTheoryWO`-substructure of `HCarrier κ wo` carved out by `N : Set ZFSet.{u}`. -/
def HCarrier.substructure (κ : Cardinal.{u}) (wo : ↥(H_ κ) → ↥(H_ κ) → Prop)
    (N : Set ZFSet.{u}) : Language.setTheoryWO.Substructure (HCarrier κ wo) where
  carrier := {x : HCarrier κ wo | x.val ∈ N}
  fun_mem {_} f := isEmptyElim f

@[simp, grind =]
theorem HCarrier.mem_substructure_iff {κ : Cardinal.{u}} {wo : ↥(H_ κ) → ↥(H_ κ) → Prop}
    {N : Set ZFSet.{u}} {x : HCarrier κ wo} :
    x ∈ HCarrier.substructure κ wo N ↔ x.val ∈ N :=
  Iff.rfl

/-- The `Language.setTheory`-substructure of `↥((H_ κ).toSubstructure)` carved out by `N`. -/
def hereditarilySubstructure (κ : Cardinal.{u}) (N : Set ZFSet.{u}) :
    Language.setTheory.Substructure ↥((H_ κ).toSubstructure) where
  carrier := {x : ↥((H_ κ).toSubstructure) | x.val ∈ N}
  fun_mem {_} f := isEmptyElim f

theorem hereditarilySubstructure_def (κ : Cardinal.{u}) (N : Set ZFSet.{u}) :
    hereditarilySubstructure κ N =
      ⟨{x : ↥((H_ κ).toSubstructure) | x.val ∈ N}, fun {_} f ↦ isEmptyElim f⟩ :=
  rfl

@[simp, grind =]
theorem mem_hereditarilySubstructure_iff {κ : Cardinal.{u}} {N : Set ZFSet.{u}}
    {x : ↥((H_ κ).toSubstructure)} :
    x ∈ hereditarilySubstructure κ N ↔ x.val ∈ N :=
  Iff.rfl

/-- `IsElemSubmodelIn κ N` asserts that `N ⊆ H_ κ` and `(N, ∈)` is an elementary
`Language.setTheory`-substructure of `(H_ κ, ∈)`. -/
def IsElemSubmodelIn (κ : Cardinal.{u}) (N : ZFSet.{u}) : Prop :=
  N ⊆ H_ κ ∧ (hereditarilySubstructure.{u} κ N).IsElementary

theorem isElemSubmodelIn_def (κ : Cardinal.{u}) (N : ZFSet.{u}) :
    IsElemSubmodelIn κ N = (N ⊆ H_ κ ∧ (hereditarilySubstructure.{u} κ N).IsElementary) :=
  rfl

@[simp, grind =]
theorem isElemSubmodelIn_iff {κ : Cardinal.{u}} {N : ZFSet.{u}} :
    IsElemSubmodelIn κ N ↔ N ⊆ H_ κ ∧ (hereditarilySubstructure.{u} κ N).IsElementary :=
  Iff.rfl

/-- `IsWOElemSubmodelIn κ wo N` asserts that `N ⊆ H_ κ` and `(N, ∈, wo)` is an elementary
`Language.setTheoryWO`-substructure of `(H_ κ, ∈, wo)`. -/
def IsWOElemSubmodelIn (κ : Cardinal.{u}) (wo : ↥(H_ κ) → ↥(H_ κ) → Prop) (N : ZFSet.{u}) :
    Prop :=
  N ⊆ H_ κ ∧ (HCarrier.substructure κ wo N).IsElementary

theorem isWOElemSubmodelIn_def (κ : Cardinal.{u}) (wo : ↥(H_ κ) → ↥(H_ κ) → Prop)
    (N : ZFSet.{u}) :
    IsWOElemSubmodelIn κ wo N =
      (N ⊆ H_ κ ∧ (HCarrier.substructure κ wo N).IsElementary) :=
  rfl

@[simp, grind =]
theorem isWOElemSubmodelIn_iff {κ : Cardinal.{u}} {wo : ↥(H_ κ) → ↥(H_ κ) → Prop}
    {N : ZFSet.{u}} :
    IsWOElemSubmodelIn κ wo N ↔ N ⊆ H_ κ ∧ (HCarrier.substructure κ wo N).IsElementary :=
  Iff.rfl

/-- `Language.setTheory`-structure isomorphism
`HCarrier κ wo ≃[Language.setTheory] ↥((H_ κ).toSubstructure)` when viewing `HCarrier κ wo` via
the reduct along `LHom.setTheoryToWO`. -/
private noncomputable def hCarrierReductEquiv (κ : Cardinal.{u})
    (wo : ↥(H_ κ) → ↥(H_ κ) → Prop) :
    let _ : Language.setTheory.Structure (HCarrier κ wo) := LHom.setTheoryToWO.reduct _
    HCarrier κ wo ≃[Language.setTheory] ↥((H_ κ).toSubstructure) :=
  let _ : Language.setTheory.Structure (HCarrier κ wo) := LHom.setTheoryToWO.reduct _
  { toEquiv := HCarrier.equivSubstructure κ wo
    map_fun' := fun {_} f ↦ isEmptyElim f
    map_rel' := fun {n} R _ ↦ by cases R; rfl }

/-- Every elementary substructure of `(H_ κ, ∈, wo)` is also an elementary substructure of
`(H_ κ, ∈)`. -/
theorem IsWOElemSubmodelIn.isElemSubmodelIn {κ : Cardinal.{u}}
    {wo : ↥(H_ κ) → ↥(H_ κ) → Prop} {N : ZFSet.{u}} (hN : IsWOElemSubmodelIn κ wo N) :
    IsElemSubmodelIn κ N := by
  refine ⟨hN.1, Substructure.isElementary_of_exists _ fun n φ x a hφ ↦ ?_⟩
  rw [Subsingleton.elim default Empty.elim] at hφ
  let _ : Language.setTheory.Structure (HCarrier κ wo) := LHom.setTheoryToWO.reduct _
  let e := hCarrierReductEquiv κ wo
  let x' : Fin n → HCarrier.substructure κ wo N := fun i ↦
    ⟨e.symm (x i).val, by dsimp [e, hCarrierReductEquiv, HCarrier.equivSubstructure]; exact
        (x i).property⟩
  let φ' : Language.setTheoryWO.BoundedFormula Empty (n + 1) :=
    LHom.setTheoryToWO.onBoundedFormula φ
  have hreal_iff : ∀ (xs : Fin n → HCarrier κ wo) (b : HCarrier κ wo),
      φ'.Realize Empty.elim (Fin.snoc xs b) ↔
        φ.Realize Empty.elim (Fin.snoc (e ∘ xs) (e b)) := by
    intro xs b
    have : LHom.setTheoryToWO.IsExpansionOn (HCarrier κ wo) :=
      ⟨fun {_} f ↦ isEmptyElim f, fun {m} r _ ↦ by cases r; rfl⟩
    rw [LHom.realize_onBoundedFormula]
    have hmap := StrongHomClass.realize_boundedFormula e φ (v := Empty.elim) (xs := Fin.snoc xs b)
    rw [Fin.comp_snoc, Subsingleton.elim (e ∘ Empty.elim) Empty.elim] at hmap
    exact hmap.symm
  have hx_eq : (e ∘ Subtype.val ∘ x') = (Subtype.val ∘ x) :=
    funext fun i ↦ e.apply_symm_apply (x i).val
  have ha' : φ'.Realize Empty.elim (Fin.snoc (Subtype.val ∘ x') (e.symm a)) := by
    rw [hreal_iff, hx_eq, e.apply_symm_apply]
    exact hφ
  let E : Language.setTheoryWO.ElementarySubstructure (HCarrier κ wo) :=
    ⟨HCarrier.substructure κ wo N, hN.2⟩
  have hexE : φ'.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ x') :=
    BoundedFormula.realize_ex.mpr ⟨e.symm a, by
      rw [Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim]
      exact ha'⟩
  obtain ⟨c, hc⟩ :=
    BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula φ'.ex Empty.elim x').mp hexE)
  have hc' := (E.subtype.map_boundedFormula φ' Empty.elim (Fin.snoc x' c)).mpr hc
  rw [Fin.comp_snoc, Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim] at hc'
  have hc_real : φ.Realize Empty.elim (Fin.snoc (Subtype.val ∘ x) (e c.val)) := by
    have hsub := (hreal_iff (Subtype.val ∘ x') c.val).mp hc'
    rwa [hx_eq] at hsub
  refine ⟨⟨e c.val, by dsimp [e, hCarrierReductEquiv, HCarrier.equivSubstructure]; exact
      c.property⟩, ?_⟩
  rw [Subsingleton.elim default Empty.elim]
  exact hc_real

end SubmodelDefs

/-! ### Bounded formulas and $0$-definability inside $(H_\kappa, \in)$ -/

section SetTheoryFormulas

private abbrev vRel {n : ℕ} (k : Fin n) : Language.setTheory.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr k)

private def fMem {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  setTheory.memSymb.boundedFormula₂ (vRel i) (vRel j)

private def fEq {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  (vRel i).bdEqual (vRel j)

private lemma realize_fMem_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fMem i j).Realize v xs ↔ (xs i).val ∈ (xs j).val := by
  simp only [fMem, BoundedFormula.realize_rel₂, vRel]
  rfl

private lemma realize_fEq_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fEq i j).Realize v xs ↔ (xs i).val = (xs j).val := by
  simp only [fEq, vRel, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    Subtype.ext_iff]

/-- Formula expressing `xs i = ∅` inside `H_ κ`. -/
private def fIsEmpty {n : ℕ} (i : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' (∼(fMem (Fin.last n) i.castSucc))

private lemma realize_fIsEmpty {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i : Fin n) :
    (fIsEmpty i).Realize v xs ↔ (xs i).val = ∅ := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsEmpty, BoundedFormula.realize_all, BoundedFormula.realize_not,
    realize_fMem_H, Fin.snoc_last, Fin.snoc_castSucc]
  have hmem : (xs i).val ∈ (H_ κ : Set ZFSet.{u}) := mem_toSubstructure_iff.mp (xs i).property
  rw [← ZFSet.IsTransitiveClass.forall_mem_notMem_iff_eq_empty (M := (H_ κ : Set ZFSet.{u})) hmem]
  exact ⟨fun h w hw ↦ h ⟨w, mem_toSubstructure_iff.mpr hw⟩,
    fun h y ↦ h y.val (mem_toSubstructure_iff.mp y.property)⟩

/-- Formula expressing `xs k = {xs i, xs j}` inside `H_ κ`. -/
private def fIsUpair {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMem (Fin.last n) k.castSucc) ⇔
    (fEq (Fin.last n) i.castSucc ⊔ fEq (Fin.last n) j.castSucc))

private lemma realize_fIsUpair {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsUpair i j k).Realize v xs ↔ (xs k).val = {(xs i).val, (xs j).val} := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsUpair, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_fMem_H, realize_fEq_H, Fin.snoc_last, Fin.snoc_castSucc]
  have h1 := ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair
    (M := (H_ κ : Set ZFSet.{u}))
    (mem_toSubstructure_iff.mp (xs i).property) (mem_toSubstructure_iff.mp (xs j).property)
    (mem_toSubstructure_iff.mp (xs k).property)
  rw [← h1]
  exact ⟨fun h w hw ↦ h ⟨w, mem_toSubstructure_iff.mpr hw⟩,
    fun h w ↦ h w.val (mem_toSubstructure_iff.mp w.property)⟩

/-- Formula expressing `xs k = ZFSet.pair (xs i) (xs j)` inside `H_ κ`. -/
private def fIsPair {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∃' ∃' ((fIsUpair i.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc) ⊓
    (fIsUpair i.castSucc.castSucc j.castSucc.castSucc (Fin.last (n + 1))) ⊓
    (fIsUpair (Fin.last n).castSucc (Fin.last (n + 1)) k.castSucc.castSucc))

private lemma realize_fIsPair {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsPair i j k).Realize v xs ↔ (xs k).val = ZFSet.pair (xs i).val (xs j).val := by
  simp only [fIsPair, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fIsUpair,
    Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hk⟩
    rw [hk, ha, hb, ZFSet.pair_eq_singleton]
    rfl
  · intro hk
    have hi : (xs i).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs i).property
    have hj : (xs j).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs j).property
    refine ⟨⟨{(xs i).val}, mem_toSubstructure_iff.mpr (singleton_mem_hereditarilyLt hκ hi)⟩,
      ⟨{(xs i).val, (xs j).val}, mem_toSubstructure_iff.mpr (upair_mem_hereditarilyLt hκ hi hj)⟩,
      ⟨?_, rfl⟩, ?_⟩
    · simp [ZFSet.pair_eq_singleton]
    · simp [hk, ZFSet.pair]

/-- Formula expressing `xs k = insert (xs i) (xs i)` (ordinal successor) inside `H_ κ`. -/
private def fIsSucc {n : ℕ} (i k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMem (Fin.last n) k.castSucc) ⇔
    (fEq (Fin.last n) i.castSucc ⊔ fMem (Fin.last n) i.castSucc))

private lemma realize_fIsSucc {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i k : Fin n) :
    (fIsSucc i k).Realize v xs ↔ (xs k).val = insert (xs i).val (xs i).val := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsSucc, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_fEq_H, realize_fMem_H, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    ext z
    rw [mem_insert_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hzH : z ∈ (H_ κ : Set ZFSet.{u}) :=
        htr.mem_of_mem (mem_toSubstructure_iff.mp (xs k).property) hz
      exact (h ⟨z, mem_toSubstructure_iff.mpr hzH⟩).1 hz
    · rcases hz with rfl | hz
      · exact (h (xs i)).2 (Or.inl rfl)
      · have hzH : z ∈ (H_ κ : Set ZFSet.{u}) :=
          htr.mem_of_mem (mem_toSubstructure_iff.mp (xs i).property) hz
        exact (h ⟨z, mem_toSubstructure_iff.mpr hzH⟩).2 (Or.inr hz)
  · rintro hk w
    rw [hk, mem_insert_iff]

/-- Formula expressing `ZFSet.IsTransitive (xs i).1` inside `H_ κ`. -/
private def fIsTrans {n : ℕ} (i : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMem (Fin.last n) i.castSucc) ⟹
    ∀' ((fMem (Fin.last (n + 1)) (Fin.last n).castSucc) ⟹
      fMem (Fin.last (n + 1)) i.castSucc.castSucc))

private lemma realize_fIsTrans {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i : Fin n) :
    (fIsTrans i).Realize v xs ↔ (xs i).val.IsTransitive := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsTrans, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_fMem_H, Fin.snoc_last, Fin.snoc_castSucc]
  rw [← ZFSet.IsTransitiveClass.forall_mem_imp_forall_mem_iff_isTransitive
    (M := (H_ κ : Set ZFSet.{u})) (mem_toSubstructure_iff.mp (xs i).property)]
  exact ⟨fun H y hy hyx w hw hwy ↦
      H ⟨y, mem_toSubstructure_iff.mpr hy⟩ hyx ⟨w, mem_toSubstructure_iff.mpr hw⟩ hwy,
    fun H y hyx w hwy ↦
      H y.val (mem_toSubstructure_iff.mp y.property) hyx w.val
          (mem_toSubstructure_iff.mp w.property) hwy⟩

/-- Formula expressing `(xs i).1.IsOrdinal` inside `H_ κ`. -/
private def fIsOrdinal {n : ℕ} (i : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  fIsTrans i ⊓
    ∀' ((fMem (Fin.last n) i.castSucc) ⟹
      ∀' ((fMem (Fin.last (n + 1)) i.castSucc.castSucc) ⟹
        ∀' ((fMem (Fin.last (n + 2)) i.castSucc.castSucc.castSucc) ⟹
          (fMem (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc ⟹
            fMem (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) ⟹
            fMem (Fin.last n).castSucc.castSucc (Fin.last (n + 2))))))

private lemma realize_fIsOrdinal {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i : Fin n) :
    (fIsOrdinal i).Realize v xs ↔ (xs i).val.IsOrdinal := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsOrdinal, BoundedFormula.realize_inf, realize_fIsTrans,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_fMem_H,
    Fin.snoc_last, Fin.snoc_castSucc]
  have h1 := ZFSet.IsTransitiveClass.relativized_isOrdinal_iff_isOrdinal
    (M := (H_ κ : Set ZFSet.{u})) (mem_toSubstructure_iff.mp (xs i).property)
  rw [ZFSet.IsTransitiveClass.forall_mem_imp_forall_mem_iff_isTransitive
    (M := (H_ κ : Set ZFSet.{u})) (mem_toSubstructure_iff.mp (xs i).property)] at h1
  rw [← h1]
  refine and_congr Iff.rfl ⟨fun H a ha hax b hb hbx c hc hcx hab hbc ↦ ?_,
    fun H a hax b hbx c hcx hab hbc ↦ ?_⟩
  · exact H ⟨a, mem_toSubstructure_iff.mpr ha⟩ hax ⟨b, mem_toSubstructure_iff.mpr hb⟩ hbx
      ⟨c, mem_toSubstructure_iff.mpr hc⟩ hcx hab hbc
  · exact H a.val (mem_toSubstructure_iff.mp a.property) hax b.val
      (mem_toSubstructure_iff.mp b.property) hbx
      c.val (mem_toSubstructure_iff.mp c.property) hcx hab hbc

/-- Formula expressing `(xs i).1 = Ordinal.omega0.toZFSet` inside `H_ κ` (the least nonzero limit
ordinal). -/
private def fIsOmega {n : ℕ} (i : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  fIsOrdinal i ⊓
    (∃' (fMem (Fin.last n) i.castSucc ⊓ fIsEmpty (Fin.last n))) ⊓
    (∀' (fMem (Fin.last n) i.castSucc ⟹
      ∃' (fMem (Fin.last (n + 1)) i.castSucc.castSucc ⊓
        fIsSucc (Fin.last n).castSucc (Fin.last (n + 1))))) ⊓
    (∀' (fMem (Fin.last n) i.castSucc ⟹
      (fIsEmpty (Fin.last n) ⊔
        ∃' (fMem (Fin.last (n + 1)) i.castSucc.castSucc ⊓
          fIsSucc (Fin.last (n + 1)) (Fin.last n).castSucc))))

private lemma realize_fIsOmega {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i : Fin n) :
    (fIsOmega i).Realize v xs ↔ (xs i).val = Ordinal.omega0.toZFSet := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  have hω_mem : Ordinal.omega0.toZFSet ∈ H_ κ := by
    rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet,
      Ordinal.card_omega0]
    exact hκ
  simp only [fIsOmega, BoundedFormula.realize_inf, realize_fIsOrdinal,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, realize_fMem_H, realize_fIsEmpty, realize_fIsSucc,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨⟨hord, ⟨z, hz, hz0⟩⟩, hsucc⟩, hstep⟩
    obtain ⟨o, ho_eq⟩ := isOrdinal_iff_mem_range_toZFSet.mp hord
    have ho_eq' : (xs i).val = o.toZFSet := ho_eq.symm
    have ho_pos : 0 < o := by
      have hz' : z.val ∈ o.toZFSet := ho_eq' ▸ hz
      obtain ⟨α, hα, hαeq⟩ := Ordinal.mem_toZFSet_iff.mp hz'
      have hα0 : α = 0 := Ordinal.toZFSet_injective (by rw [hαeq, hz0, Ordinal.toZFSet_zero])
      exact hα0 ▸ hα
    have ho_lim : Ordinal.omega0 ≤ o := by
      refine le_of_not_gt fun hlt ↦ ?_
      have hsucc_lt : ∀ k : ℕ, (k : Ordinal.{u}) < o := by
        intro k
        induction k with
        | zero => exact ho_pos
        | succ k ih =>
          have hkH : (k : Ordinal.{u}).toZFSet ∈ H_ κ :=
            htr.mem_of_mem hω_mem
              (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k))
          have hkx : (k : Ordinal.{u}).toZFSet ∈ (xs i).val :=
            ho_eq' ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr ih
          obtain ⟨s, hs, hseq⟩ :=
            hsucc ⟨(k : Ordinal.{u}).toZFSet, mem_toSubstructure_iff.mpr hkH⟩ hkx
          have hs' : s.val ∈ o.toZFSet := ho_eq' ▸ hs
          obtain ⟨β, hβo, hβeq⟩ := Ordinal.mem_toZFSet_iff.mp hs'
          have hsucc_eq : s.val = ((k + 1 : ℕ) : Ordinal.{u}).toZFSet := by
            rw [hseq, Nat.cast_add_one, Ordinal.toZFSet_add_one]
          have hk1 : ((k + 1 : ℕ) : Ordinal.{u}) = β :=
            Ordinal.toZFSet_injective (hsucc_eq.symm.trans hβeq.symm)
          exact hk1 ▸ hβo
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hlt
      exact (lt_irrefl o) (hk ▸ hsucc_lt k)
    have ho_le : o ≤ Ordinal.omega0 := by
      refine le_of_not_gt fun hlt ↦ ?_
      have hω_in : Ordinal.omega0.toZFSet ∈ (xs i).val :=
        ho_eq' ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      rcases hstep ⟨Ordinal.omega0.toZFSet, mem_toSubstructure_iff.mpr hω_mem⟩ hω_in with
        h0 | ⟨y, hy, hy_eq⟩
      · exact Ordinal.omega0_pos.ne'
          (Ordinal.toZFSet_injective (h0.trans Ordinal.toZFSet_zero.symm))
      · dsimp only at hy_eq
        have hy' : y.val ∈ o.toZFSet := ho_eq' ▸ hy
        obtain ⟨β, _, hβeq⟩ := Ordinal.mem_toZFSet_iff.mp hy'
        have hβ_succ : β + 1 = Ordinal.omega0 := by
          apply Ordinal.toZFSet_injective
          rw [Ordinal.toZFSet_add_one, hβeq, ← hy_eq]
        have hlim : Order.IsSuccLimit (Ordinal.omega0 : Ordinal.{u}) := Ordinal.isSuccLimit_omega0
        exact (hlim.add_one_lt (lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl) hβ_succ.le)).ne
          hβ_succ
    rw [ho_eq', le_antisymm ho_le ho_lim]
  · intro heq
    have h0H : (∅ : ZFSet.{u}) ∈ H_ κ := empty_mem_hereditarilyLt hκ.le
    have h0_mem : (∅ : ZFSet.{u}) ∈ (xs i).val := by
      rw [heq, ← Ordinal.toZFSet_zero]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
    refine ⟨⟨⟨heq ▸ isOrdinal_toZFSet _, ⟨⟨∅, mem_toSubstructure_iff.mpr h0H⟩, h0_mem, rfl⟩⟩,
        fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
    · rw [heq] at hy
      obtain ⟨α, hα, hαeq⟩ := Ordinal.mem_toZFSet_iff.mp hy
      have hs_lt : α + 1 < Ordinal.omega0 := Ordinal.isSuccLimit_omega0.add_one_lt hα
      have hsH : (α + 1).toZFSet ∈ H_ κ :=
        htr.mem_of_mem hω_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hs_lt)
      refine ⟨⟨(α + 1).toZFSet, mem_toSubstructure_iff.mpr hsH⟩,
        heq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hs_lt, ?_⟩
      simp [Ordinal.toZFSet_add_one, hαeq]
    · rw [heq] at hy
      obtain ⟨α, hα, hαeq⟩ := Ordinal.mem_toZFSet_iff.mp hy
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα
      cases k with
      | zero => left; simpa using hαeq.symm
      | succ k =>
        right
        have hk_lt : (k : Ordinal.{u}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 k
        have hkH : (k : Ordinal.{u}).toZFSet ∈ H_ κ :=
          htr.mem_of_mem hω_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hk_lt)
        refine ⟨⟨(k : Ordinal.{u}).toZFSet, mem_toSubstructure_iff.mpr hkH⟩,
          heq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hk_lt, ?_⟩
        rw [← hαeq, Nat.cast_add_one, Ordinal.toZFSet_add_one]

/-- Helper: if a 1-variable `Language.setTheory`-formula with parameters in `N` has a unique
witness `y` in `H_ κ`, then `y ∈ N`. -/
theorem IsElemSubmodelIn.mem_of_unique_formula {κ : Cardinal.{u}} {N : ZFSet.{u}}
    (hN : IsElemSubmodelIn κ N) {m : ℕ} (φ : Language.setTheory.BoundedFormula Empty (m + 1))
    (ps : Fin m → ZFSet.{u}) (hps : ∀ i, ps i ∈ N) {y : ZFSet.{u}} (hyH : y ∈ H_ κ)
    (hy : φ.Realize Empty.elim
      (Fin.snoc (fun i ↦ (⟨ps i, mem_toSubstructure_iff.mpr (hN.1 (hps i))⟩ :
          ↥((H_ κ).toSubstructure)))
        ⟨y, mem_toSubstructure_iff.mpr hyH⟩))
    (huniq : ∀ y' : ↥((H_ κ).toSubstructure),
      φ.Realize Empty.elim
        (Fin.snoc (fun i ↦ ⟨ps i, mem_toSubstructure_iff.mpr (hN.1 (hps i))⟩) y') →
      y' = ⟨y, mem_toSubstructure_iff.mpr hyH⟩) :
    y ∈ N := by
  let E : Language.setTheory.ElementarySubstructure ↥((H_ κ).toSubstructure) :=
    ⟨hereditarilySubstructure κ N, hN.2⟩
  let xsE : Fin m → E := fun i ↦ ⟨⟨ps i, mem_toSubstructure_iff.mpr (hN.1 (hps i))⟩, hps i⟩
  have hexE : φ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xsE) :=
    BoundedFormula.realize_ex.mpr ⟨⟨y, mem_toSubstructure_iff.mpr hyH⟩, by
      rw [Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim]
      exact hy⟩
  obtain ⟨c, hc⟩ :=
    BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula φ.ex Empty.elim xsE).mp hexE)
  have hc' := (E.subtype.map_boundedFormula φ Empty.elim (Fin.snoc xsE c)).mpr hc
  rw [Fin.comp_snoc, Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim] at hc'
  have hceq := huniq c.val hc'
  have hc_eq : c.val.val = y := congrArg Subtype.val hceq
  exact hc_eq ▸ c.property

end SetTheoryFormulas

/-! ### Basic properties, transitivity, and projection from $H(\lambda)$ to $H(\omega_1)$ -/

section BasicProperties

/-- For `κ > 0`, every elementary submodel `N ≺ H_ κ` contains `∅` and is nonempty. -/
theorem IsElemSubmodelIn.empty_mem {κ : Cardinal.{u}} (hκ : 0 < κ) {N : ZFSet.{u}}
    (hN : IsElemSubmodelIn κ N) : (∅ : ZFSet.{u}) ∈ N := by
  have h0H : (∅ : ZFSet.{u}) ∈ H_ κ := empty_mem_hereditarilyLt_iff.mpr hκ
  refine hN.mem_of_unique_formula (fIsEmpty 0) Fin.elim0 (fun i ↦ i.elim0) h0H ?_ ?_
  · rw [realize_fIsEmpty]; simp [Fin.snoc]
  · intro y' hy'
    rw [realize_fIsEmpty] at hy'
    exact Subtype.ext hy'

/-- For `κ > 0`, every elementary submodel `N ≺ H_ κ` is nonempty. -/
theorem IsElemSubmodelIn.nonempty {κ : Cardinal.{u}} (hκ : 0 < κ) {N : ZFSet.{u}}
    (hN : IsElemSubmodelIn κ N) : N.Nonempty :=
  ⟨∅, hN.empty_mem hκ⟩

/-- When `κ` is regular, any `N ⊆ H_ κ` with `N.card < κ` belongs to `H_ κ`. -/
theorem mem_hereditarilyLt_of_subset_hereditarilyLt_of_card_lt {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {N : ZFSet.{u}} (hNsub : N ⊆ H_ κ) (hNcard : N.card < κ) :
    N ∈ H_ κ := by
  rw [mem_hereditarilyLt_iff_hereditarily hκ, hereditarily_iff]
  exact ⟨hNcard, fun _ hx ↦ hereditarily_card_lt_of_mem_hereditarilyLt (hNsub hx)⟩

/-- When `κ` is regular and `ℵ₁ ≤ κ`, every countable elementary submodel `N ≺ H_ κ` belongs to
`H_ κ`. -/
theorem IsElemSubmodelIn.mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκ1 : Cardinal.aleph 1 ≤ κ) {N : ZFSet.{u}} (hN : IsElemSubmodelIn κ N)
    (hNcard : N.card ≤ ℵ₀) : N ∈ H_ κ :=
  mem_hereditarilyLt_of_subset_hereditarilyLt_of_card_lt hκ hN.1
    (hNcard.trans_lt (Cardinal.aleph0_lt_aleph_one.trans_le hκ1))

/-- For `ℵ₀ ≤ κ`, `N ≺ H_ κ` is closed under unordered pairs `{x, y}`. -/
theorem IsElemSubmodelIn.upair_mem {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {N : ZFSet.{u}} (hN : IsElemSubmodelIn κ N) {x y : ZFSet.{u}} (hx : x ∈ N) (hy : y ∈ N) :
    ({x, y} : ZFSet.{u}) ∈ N := by
  have huH : ({x, y} : ZFSet.{u}) ∈ H_ κ := upair_mem_hereditarilyLt hκ (hN.1 hx) (hN.1 hy)
  refine hN.mem_of_unique_formula (fIsUpair 0 1 2) ![x, y]
    (Fin.cases hx (Fin.cases hy fun i ↦ i.elim0)) huH ?_ ?_
  · rw [realize_fIsUpair]; simp [Fin.snoc]
  · intro z hz
    rw [realize_fIsUpair] at hz
    exact Subtype.ext hz

/-- For `ℵ₀ ≤ κ`, `N ≺ H_ κ` is closed under singletons `{x}`. -/
theorem IsElemSubmodelIn.singleton_mem {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {N : ZFSet.{u}} (hN : IsElemSubmodelIn κ N) {x : ZFSet.{u}} (hx : x ∈ N) :
    ({x} : ZFSet.{u}) ∈ N := by
  simpa [ZFSet.pair_eq_singleton] using hN.upair_mem hκ hx hx

/-- For `ℵ₀ ≤ κ`, `N ≺ H_ κ` is closed under Kuratowski ordered pairs `ZFSet.pair x y`. -/
theorem IsElemSubmodelIn.pair_mem {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {N : ZFSet.{u}} (hN : IsElemSubmodelIn κ N) {x y : ZFSet.{u}} (hx : x ∈ N) (hy : y ∈ N) :
    ZFSet.pair x y ∈ N :=
  hN.upair_mem hκ (hN.singleton_mem hκ hx) (hN.upair_mem hκ hx hy)

/-- For `ℵ₀ ≤ κ`, `N ≺ H_ κ` is closed under ordinal successor `insert x x`. -/
theorem IsElemSubmodelIn.insert_self_mem {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {N : ZFSet.{u}} (hN : IsElemSubmodelIn κ N) {x : ZFSet.{u}} (hx : x ∈ N) :
    insert x x ∈ N := by
  have hiH : insert x x ∈ H_ κ := insert_mem_hereditarilyLt hκ (hN.1 hx) (hN.1 hx)
  refine hN.mem_of_unique_formula (fIsSucc 0 1) ![x] (Fin.cases hx fun i ↦ i.elim0) hiH ?_ ?_
  · rw [realize_fIsSucc]; simp [Fin.snoc]
  · intro z hz
    rw [realize_fIsSucc] at hz
    exact Subtype.ext hz

/-- For `ℵ₀ < κ`, `Ordinal.omega0.toZFSet ∈ N` for every elementary submodel `N ≺ H_ κ`. -/
theorem IsElemSubmodelIn.omega_mem {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ)
    {N : ZFSet.{u}} (hN : IsElemSubmodelIn κ N) : Ordinal.omega0.toZFSet ∈ N := by
  have hωH : Ordinal.omega0.toZFSet ∈ H_ κ := by
    rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet,
      Ordinal.card_omega0]
    exact hκ
  refine hN.mem_of_unique_formula (fIsOmega 0) Fin.elim0 (fun i ↦ i.elim0) hωH ?_ ?_
  · rw [realize_fIsOmega hκ]; simp [Fin.snoc]
  · intro z hz
    rw [realize_fIsOmega hκ] at hz
    exact Subtype.ext hz

/-- For `ℵ₀ ≤ κ`, every finite ordinal `(n : Ordinal.{u}).toZFSet` belongs to `N ≺ H_ κ`. -/
theorem IsElemSubmodelIn.natCast_toZFSet_mem {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {N : ZFSet.{u}} (hN : IsElemSubmodelIn κ N) (n : ℕ) :
    ((n : Ordinal.{u}).toZFSet) ∈ N := by
  induction n with
  | zero =>
    simpa [Ordinal.toZFSet_zero] using hN.empty_mem (Cardinal.aleph0_pos.trans_le hκ)
  | succ n ih =>
    rw [Nat.cast_add_one, Ordinal.toZFSet_add_one]
    exact hN.insert_self_mem hκ ih

/-- For `ℵ₀ ≤ κ`, `Ordinal.omega0.toZFSet ⊆ N` for every elementary submodel `N ≺ H_ κ`. -/
theorem IsElemSubmodelIn.omega_subset {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {N : ZFSet.{u}} (hN : IsElemSubmodelIn κ N) : Ordinal.omega0.toZFSet ⊆ N := by
  intro z hz
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα
  exact hN.natCast_toZFSet_mem hκ k

end BasicProperties

/-! ### Countable elementary submodels $\mathcal{S}$ of $H(\omega_1)$ and transitivity -/

section CountableElemSubmodels

/-- Formula expressing `ZFSet.IsFunc (xs i) (xs j) (xs k)` inside `H_ κ`. -/
private def fIsFunc {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  (∀' (fMem (Fin.last n) k.castSucc ⟹
    ∃' ∃' (fMem (Fin.last (n + 1)).castSucc i.castSucc.castSucc.castSucc ⊓
      fMem (Fin.last (n + 2)) j.castSucc.castSucc.castSucc ⊓
      fIsPair (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
        (Fin.last n).castSucc.castSucc))) ⊓
  (∀' (fMem (Fin.last n) i.castSucc ⟹
    ∃' (fMem (Fin.last (n + 1)) j.castSucc.castSucc ⊓
      (∃' (fIsPair (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
          (Fin.last (n + 2)) ⊓
        fMem (Fin.last (n + 2)) k.castSucc.castSucc.castSucc)) ⊓
      ∀' ((∃' (fIsPair (Fin.last n).castSucc.castSucc.castSucc (Fin.last (n + 2)).castSucc
            (Fin.last (n + 3)) ⊓
          fMem (Fin.last (n + 3)) k.castSucc.castSucc.castSucc.castSucc)) ⟹
        fEq (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc))))

private lemma realize_fIsFunc {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsFunc i j k).Realize v xs ↔ IsFunc (xs i).val (xs j).val (xs k).val := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  have hiH : (xs i).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs i).property
  have hjH : (xs j).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs j).property
  have hkH : (xs k).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs k).property
  simp only [fIsFunc, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_fMem_H, realize_fEq_H,
    realize_fIsPair hκ, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hsub, htot⟩
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · have hpH : p ∈ H_ κ := htr.mem_of_mem hkH hp
      obtain ⟨a, b, ⟨⟨ha, hb⟩, hpeq⟩⟩ := hsub ⟨p, mem_toSubstructure_iff.mpr hpH⟩ hp
      change p = pair a.val b.val at hpeq
      exact hpeq ▸ pair_mem_prod.mpr ⟨ha, hb⟩
    · have haH : a ∈ H_ κ := htr.mem_of_mem hiH ha
      obtain ⟨b, ⟨_, c, hceq, hc⟩, huniq⟩ := htot ⟨a, mem_toSubstructure_iff.mpr haH⟩ ha
      refine ⟨b.val, by dsimp only; rw [← hceq]; exact hc, fun b' hb' ↦ ?_⟩
      have hb'H : b' ∈ H_ κ :=
        htr.mem_of_mem (htr.mem_of_mem hkH hb') (mem_insert_of_mem _ (mem_singleton.mpr rfl)) |>
          fun h ↦ htr.mem_of_mem h (mem_insert_of_mem _ (mem_singleton.mpr rfl))
      have hpairH : pair a b' ∈ H_ κ := kuratowskiPair_mem_hereditarilyLt hκ haH hb'H
      exact huniq ⟨b', mem_toSubstructure_iff.mpr hb'H⟩
        ⟨⟨pair a b', mem_toSubstructure_iff.mpr hpairH⟩, rfl, hb'⟩
  · rintro ⟨hsub, htot⟩
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, hpeq⟩ := mem_prod.mp (hsub hp)
      exact ⟨⟨a, mem_toSubstructure_iff.mpr (htr.mem_of_mem hiH ha)⟩,
        ⟨b, mem_toSubstructure_iff.mpr (htr.mem_of_mem hjH hb)⟩,
        ⟨⟨ha, hb⟩, hpeq⟩⟩
    · obtain ⟨b, hpb, hbuniq⟩ := htot a.val ha
      have hb_mem := (pair_mem_prod.mp (hsub hpb)).2
      have hbH : b ∈ H_ κ := htr.mem_of_mem hjH hb_mem
      have haH : a.val ∈ H_ κ := mem_toSubstructure_iff.mp a.property
      have hpairH : pair a.val b ∈ H_ κ := kuratowskiPair_mem_hereditarilyLt hκ haH hbH
      refine ⟨⟨b, mem_toSubstructure_iff.mpr hbH⟩,
        ⟨hb_mem, ⟨pair a.val b, mem_toSubstructure_iff.mpr hpairH⟩, rfl, hpb⟩,
        fun b' ⟨c, hceq, hcmem⟩ ↦ hbuniq b'.val (by dsimp only; rw [← hceq]; exact hcmem)⟩

/-- Formula expressing `IsZFSurjection (xs i) (xs j) (xs k)` inside `H_ κ`. -/
private def fIsSurj {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  fIsFunc i j k ⊓
    ∀' (fMem (Fin.last n) j.castSucc ⟹
      ∃' (fMem (Fin.last (n + 1)) i.castSucc.castSucc ⊓
        ∃' (fIsPair (Fin.last (n + 1)).castSucc (Fin.last n).castSucc.castSucc
            (Fin.last (n + 2)) ⊓
          fMem (Fin.last (n + 2)) k.castSucc.castSucc.castSucc)))

private lemma realize_fIsSurj {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsSurj i j k).Realize v xs ↔
      IsFunc (xs i).val (xs j).val (xs k).val ∧
        ∀ b ∈ (xs j).val, ∃ a ∈ (xs i).val, pair a b ∈ (xs k).val := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  have hiH : (xs i).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs i).property
  have hjH : (xs j).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs j).property
  simp only [fIsSurj, BoundedFormula.realize_inf, realize_fIsFunc hκ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    realize_fMem_H, realize_fIsPair hκ, Fin.snoc_last, Fin.snoc_castSucc]
  refine and_congr Iff.rfl ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · have hbH : b ∈ H_ κ := htr.mem_of_mem hjH hb
    obtain ⟨a, ha, p, hpeq, hpk⟩ := h ⟨b, mem_toSubstructure_iff.mpr hbH⟩ hb
    dsimp only at hpeq
    exact ⟨a.val, ha, hpeq ▸ hpk⟩
  · obtain ⟨a, ha, hpk⟩ := h b.val hb
    have haH : a ∈ H_ κ := htr.mem_of_mem hiH ha
    have hpH : pair a b.val ∈ H_ κ :=
      kuratowskiPair_mem_hereditarilyLt hκ haH (mem_toSubstructure_iff.mp b.property)
    exact ⟨⟨a, mem_toSubstructure_iff.mpr haH⟩, ha, ⟨pair a b.val, mem_toSubstructure_iff.mpr hpH⟩,
      rfl, hpk⟩

/-- Formula expressing `IsZFInjection (xs i) (xs j) (xs k)` inside `H_ κ`. -/
private def fIsInj {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  fIsFunc i j k ⊓
    ∀' (fMem (Fin.last n) i.castSucc ⟹
      ∀' (fMem (Fin.last (n + 1)) i.castSucc.castSucc ⟹
        ∀' (fMem (Fin.last (n + 2)) j.castSucc.castSucc.castSucc ⟹
          (∃' (fIsPair (Fin.last n).castSucc.castSucc.castSucc
              (Fin.last (n + 2)).castSucc (Fin.last (n + 3)) ⊓
            fMem (Fin.last (n + 3)) k.castSucc.castSucc.castSucc.castSucc)) ⟹
          (∃' (fIsPair (Fin.last (n + 1)).castSucc.castSucc
              (Fin.last (n + 2)).castSucc (Fin.last (n + 3)) ⊓
            fMem (Fin.last (n + 3)) k.castSucc.castSucc.castSucc.castSucc)) ⟹
          fEq (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc)))

private lemma realize_fIsInj {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsInj i j k).Realize v xs ↔ IsZFInjection (xs i).val (xs j).val (xs k).val := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  have hiH : (xs i).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs i).property
  have hjH : (xs j).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs j).property
  simp only [fIsInj, BoundedFormula.realize_inf, realize_fIsFunc hκ, isZFInjection_iff,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    realize_fMem_H, realize_fEq_H, realize_fIsPair hκ, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hfunc, hinj⟩
    refine ⟨hfunc, fun a₁ ha₁ a₂ ha₂ b hp₁ hp₂ ↦ ?_⟩
    have ha₁H : a₁ ∈ H_ κ := htr.mem_of_mem hiH ha₁
    have ha₂H : a₂ ∈ H_ κ := htr.mem_of_mem hiH ha₂
    have hb_mem : b ∈ (xs j).val := (pair_mem_prod.mp (hfunc.1 hp₁)).2
    have hbH : b ∈ H_ κ := htr.mem_of_mem hjH hb_mem
    have hp₁H : pair a₁ b ∈ H_ κ := kuratowskiPair_mem_hereditarilyLt hκ ha₁H hbH
    have hp₂H : pair a₂ b ∈ H_ κ := kuratowskiPair_mem_hereditarilyLt hκ ha₂H hbH
    exact hinj ⟨a₁, mem_toSubstructure_iff.mpr ha₁H⟩ ha₁
      ⟨a₂, mem_toSubstructure_iff.mpr ha₂H⟩ ha₂
      ⟨b, mem_toSubstructure_iff.mpr hbH⟩ hb_mem
      ⟨⟨pair a₁ b, mem_toSubstructure_iff.mpr hp₁H⟩, rfl, hp₁⟩
      ⟨⟨pair a₂ b, mem_toSubstructure_iff.mpr hp₂H⟩, rfl, hp₂⟩
  · rintro ⟨hfunc, hinj⟩
    refine ⟨hfunc, fun a₁ ha₁ a₂ ha₂ b _ ⟨p₁, hp₁eq, hp₁⟩ ⟨p₂, hp₂eq, hp₂⟩ ↦ ?_⟩
    exact hinj a₁.val ha₁ a₂.val ha₂ b.val (hp₁eq ▸ hp₁) (hp₂eq ▸ hp₂)

/-- The collection $\mathcal{S}$ of countable elementary submodels of `(H_ ℵ₁, ∈)`. -/
def countableElemSubmodels : Set ZFSet.{u} :=
  {M : ZFSet.{u} | M.card ≤ ℵ₀ ∧ IsElemSubmodelIn (Cardinal.aleph 1) M}

theorem countableElemSubmodels_def :
    countableElemSubmodels.{u} =
      {M : ZFSet.{u} | M.card ≤ ℵ₀ ∧ IsElemSubmodelIn (Cardinal.aleph 1) M} :=
  rfl

@[simp, grind =]
theorem mem_countableElemSubmodels_iff {M : ZFSet.{u}} :
    M ∈ countableElemSubmodels ↔ M.card ≤ ℵ₀ ∧ IsElemSubmodelIn (Cardinal.aleph 1) M :=
  Iff.rfl

/-- Every countable elementary submodel `M ∈ countableElemSubmodels` belongs to `H_ ℵ₁`. -/
theorem mem_hereditarilyLt_aleph_one_of_mem_countableElemSubmodels {M : ZFSet.{u}}
    (hM : M ∈ countableElemSubmodels) : M ∈ H_ (Cardinal.aleph 1) :=
  hM.2.mem_hereditarilyLt Cardinal.isRegular_aleph_one le_rfl hM.1

/-- Every countable elementary submodel `M ∈ countableElemSubmodels` is a transitive set. -/
theorem isTransitive_of_mem_countableElemSubmodels {M : ZFSet.{u}}
    (hM : M ∈ countableElemSubmodels) : M.IsTransitive := by
  classical
  obtain ⟨_, hMelem⟩ := hM
  intro x hxM y hyx
  have h1 : (Cardinal.aleph0 : Cardinal.{u}) < Cardinal.aleph 1 := Cardinal.aleph0_lt_aleph_one
  have hωM : Ordinal.omega0.toZFSet ∈ M := hMelem.omega_mem h1
  have hxH : x ∈ H_ (Cardinal.aleph 1) := hMelem.1 hxM
  have hx_cnt : (x : Set ZFSet.{u}).Countable := by
    have hcard : x.card ≤ ℵ₀ :=
      Order.lt_succ_iff.mp (Cardinal.succ_aleph0 ▸ card_lt_of_mem_hereditarilyLt hxH)
    have hmk : #↥(x : Set ZFSet.{u}) = Cardinal.lift.{u + 1, u} x.card :=
      ZFSet.cardinalMk_coe_sort
    refine Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp ?_)
    rw [hmk, ← Cardinal.lift_aleph0.{u + 1, u}]
    exact Cardinal.lift_le.mpr hcard
  have hx_ne : (x : Set ZFSet.{u}).Nonempty := ⟨y, hyx⟩
  obtain ⟨g, hg⟩ := hx_cnt.exists_eq_range hx_ne
  let f : ZFSet.{u} :=
    ZFSet.range fun n : ULift.{u} ℕ ↦ ZFSet.pair (n.down : Ordinal.{u}).toZFSet (g n.down)
  have hωH : Ordinal.omega0.toZFSet ∈ H_ (Cardinal.aleph 1) := hMelem.1 hωM
  have hf_sub : f ⊆ Ordinal.omega0.toZFSet.prod x := by
    intro z hz
    obtain ⟨⟨n⟩, rfl⟩ := mem_range.mp hz
    refine pair_mem_prod.mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), ?_⟩
    change g n ∈ (x : Set ZFSet.{u})
    rw [hg]
    exact Set.mem_range_self n
  have hfH : f ∈ H_ (Cardinal.aleph 1) :=
    mem_hereditarilyLt_of_subset hf_sub (prod_mem_hereditarilyLt h1.le hωH hxH)
  have hf_surj : IsFunc Ordinal.omega0.toZFSet x f ∧
      ∀ b ∈ x, ∃ a ∈ Ordinal.omega0.toZFSet, pair a b ∈ f := by
    refine ⟨⟨hf_sub, fun a ha ↦ ?_⟩, fun b hb ↦ ?_⟩
    · obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      refine ⟨g n, mem_range.mpr ⟨⟨n⟩, rfl⟩, fun w hw ↦ ?_⟩
      obtain ⟨⟨m⟩, hm⟩ := mem_range.mp hw
      obtain ⟨hmn, hwg⟩ := pair_injective hm
      have hmeq : m = n := Nat.cast_injective (Ordinal.toZFSet_injective hmn)
      subst hmeq
      exact hwg.symm
    · have hb_range : b ∈ Set.range g := hg ▸ hb
      obtain ⟨n, hn⟩ := hb_range
      exact ⟨(n : Ordinal.{u}).toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n),
        mem_range.mpr ⟨⟨n⟩, by simp [hn]⟩⟩
  -- Pull a surjection `f' : ω → x` into `M` by elementarity of `M ≺ H_ ℵ₁`.
  let E : Language.setTheory.ElementarySubstructure ↥((H_ (Cardinal.aleph 1)).toSubstructure) :=
    ⟨hereditarilySubstructure (Cardinal.aleph 1) M, hMelem.2⟩
  let xsE : Fin 2 → E :=
    ![⟨⟨Ordinal.omega0.toZFSet, mem_toSubstructure_iff.mpr hωH⟩, hωM⟩,
      ⟨⟨x, mem_toSubstructure_iff.mpr hxH⟩, hxM⟩]
  let ψ : Language.setTheory.BoundedFormula Empty (2 + 1) := fIsSurj 0 1 2
  have hreal : ψ.Realize Empty.elim
      (Fin.snoc (E.subtype ∘ xsE) ⟨f, mem_toSubstructure_iff.mpr hfH⟩) := by
    rw [realize_fIsSurj h1.le]
    simpa [xsE, E, Fin.snoc] using hf_surj
  have hexE : ψ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xsE) :=
    BoundedFormula.realize_ex.mpr ⟨⟨f, mem_toSubstructure_iff.mpr hfH⟩, by
      rw [Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim]
      exact hreal⟩
  obtain ⟨c, hc⟩ :=
    BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula ψ.ex Empty.elim xsE).mp hexE)
  have hc' := (E.subtype.map_boundedFormula ψ Empty.elim (Fin.snoc xsE c)).mpr hc
  rw [Fin.comp_snoc, Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim] at hc'
  rw [realize_fIsSurj h1.le] at hc'
  obtain ⟨hfunc', hsurj'⟩ := hc'
  obtain ⟨a, haω, hap⟩ := hsurj' y hyx
  have haM : a ∈ M := hMelem.omega_subset h1.le haω
  have hcM : c.val.val ∈ M := c.property
  have hyH : y ∈ H_ (Cardinal.aleph 1) :=
    ((isTransitive_hereditarilyLt (Cardinal.aleph 1)).mem_trans hyx hxH)
  let φy : Language.setTheory.BoundedFormula Empty (2 + 1) :=
    ∃' (fIsPair 0 2 3 ⊓ fMem 3 1)
  refine hMelem.mem_of_unique_formula φy ![a, c.val.val]
    (Fin.cases haM (Fin.cases hcM fun i ↦ i.elim0)) hyH ?_ ?_
  · simp only [φy, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fMem_H]
    refine ⟨⟨pair a y, mem_toSubstructure_iff.mpr
      (kuratowskiPair_mem_hereditarilyLt h1.le (hMelem.1 haM) hyH)⟩, ?_, hap⟩
    rw [realize_fIsPair h1.le]
    simp [Fin.snoc]
  · intro y' hy'
    simp only [φy, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fMem_H] at hy'
    obtain ⟨p, hpeq, hp⟩ := hy'
    rw [realize_fIsPair h1.le] at hpeq
    simp only [Fin.snoc] at hpeq hp
    exact Subtype.ext (hfunc'.2 a haω |>.unique (hpeq ▸ hp) hap)

/-- Formula expressing `xs i ∈ H_ ℵ₁` inside `H_ λ` (`ℵ₁ ≤ λ`), via the existence of a transitive
superset `T` and an injection `T → ω`. -/
private def fIsHereditarilyCountable {n : ℕ} (i : Fin n) :
    Language.setTheory.BoundedFormula Empty n :=
  ∃' (fIsTrans (Fin.last n) ⊓
    fMem i.castSucc (Fin.last n) ⊓
    ∃' (fIsOmega (Fin.last (n + 1)) ⊓
      ∃' (fIsInj (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))

private lemma realize_fIsHereditarilyCountable {κ : Cardinal.{u}} (hκ : Cardinal.aleph 1 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i : Fin n) :
    (fIsHereditarilyCountable i).Realize v xs ↔ (xs i).val ∈ H_ (Cardinal.aleph 1) := by
  have hωκ : Cardinal.aleph0 < κ := Cardinal.aleph0_lt_aleph_one.trans_le hκ
  simp only [fIsHereditarilyCountable, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fIsTrans, realize_fMem_H, realize_fIsOmega hωκ, realize_fIsInj hωκ.le,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨T, ⟨hTtr, hxT⟩, ωSet, hωeq, f, hfinj⟩
    have hsub : (xs i).val.transitiveClosure ⊆ T.val :=
      (transitiveClosure_subset_iff hTtr).mpr (hTtr.subset_of_mem hxT)
    have hcard : T.val.card ≤ ℵ₀ := by
      have h := card_le_of_isZFInjection hfinj
      rwa [hωeq, Ordinal.card_toZFSet, Ordinal.card_omega0] at h
    exact mem_hereditarilyLt_iff.mpr
      ((card_mono hsub).trans_lt (hcard.trans_lt Cardinal.aleph0_lt_aleph_one))
  · intro hx
    let T : ZFSet.{u} := ({(xs i).val} : ZFSet.{u}).transitiveClosure
    have hsing : ({(xs i).val} : ZFSet.{u}) ∈ H_ (Cardinal.aleph 1) :=
      singleton_mem_hereditarilyLt Cardinal.aleph0_lt_aleph_one.le hx
    have hT_card : T.card < Cardinal.aleph 1 := mem_hereditarilyLt_iff.mp hsing
    have hTH1 : T ∈ H_ (Cardinal.aleph 1) := by
      rw [mem_hereditarilyLt_iff, (isTransitive_transitiveClosure _).transitiveClosure_eq]
      exact hT_card
    have hTκ : T ∈ H_ κ := hereditarilyLt_mono hκ hTH1
    have hTle : T.card ≤ ℵ₀ := Order.lt_succ_iff.mp (Cardinal.succ_aleph0 ▸ hT_card)
    have hmk : Cardinal.mk T ≤ Cardinal.mk (ULift.{u + 1} ℕ) := by
      rw [ZFSet.cardinalMk_coe_sort]
      simpa using Cardinal.lift_le.{u + 1, u}.mpr hTle
    obtain ⟨g⟩ := (Cardinal.le_def _ _).mp hmk
    let f : ZFSet.{u} :=
      (T.prod Ordinal.omega0.toZFSet).sep fun p ↦
        ∃ a : T, p = ZFSet.pair a.val ((g a).down : Ordinal.{u}).toZFSet
    have hω1 : Ordinal.omega0.toZFSet ∈ H_ (Cardinal.aleph 1) := by
      rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet,
        Ordinal.card_omega0]
      exact Cardinal.aleph0_lt_aleph_one
    have hfH1 : f ∈ H_ (Cardinal.aleph 1) :=
      sep_mem_hereditarilyLt _ (prod_mem_hereditarilyLt Cardinal.aleph0_lt_aleph_one.le hTH1 hω1)
    have hfinj : IsZFInjection T Ordinal.omega0.toZFSet f := by
      refine ⟨⟨sep_subset, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b hp₁ hp₂ ↦ ?_⟩
      · refine ⟨((g ⟨a, ha⟩).down : Ordinal.{u}).toZFSet,
          mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr
            (Ordinal.natCast_lt_omega0 _)⟩, ⟨a, ha⟩, rfl⟩, fun w hw ↦ ?_⟩
        obtain ⟨_, a', ha'eq⟩ := mem_sep.mp hw
        obtain ⟨rfl, rfl⟩ := pair_injective ha'eq
        rfl
      · obtain ⟨_, a₁', ha₁'⟩ := mem_sep.mp hp₁
        obtain ⟨_, a₂', ha₂'⟩ := mem_sep.mp hp₂
        obtain ⟨rfl, hb₁⟩ := pair_injective ha₁'
        obtain ⟨rfl, hb₂⟩ := pair_injective ha₂'
        have hnat : (g a₁').down = (g a₂').down :=
          Nat.cast_injective (Ordinal.toZFSet_injective (hb₁.symm.trans hb₂))
        exact congrArg Subtype.val (g.injective (ULift.ext hnat))
    refine ⟨⟨T, mem_toSubstructure_iff.mpr hTκ⟩,
      ⟨isTransitive_transitiveClosure _, mem_transitiveClosure_of_mem (mem_singleton.mpr rfl)⟩,
      ⟨Ordinal.omega0.toZFSet, mem_toSubstructure_iff.mpr (hereditarilyLt_mono hκ hω1)⟩, rfl,
      ⟨f, mem_toSubstructure_iff.mpr (hereditarilyLt_mono hκ hfH1)⟩, hfinj⟩

/-- Relativization of a `Language.setTheory`-bounded formula to `fIsHereditarilyCountable`. -/
private def relativizeToHC :
    ∀ {k : ℕ}, Language.setTheory.BoundedFormula Empty k →
      Language.setTheory.BoundedFormula Empty k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ₁ φ₂ => (relativizeToHC φ₁).imp (relativizeToHC φ₂)
  | k, .all φ => ∀' (fIsHereditarilyCountable (Fin.last k) ⟹ relativizeToHC φ)

private lemma realize_relativizeToHC {κ : Cardinal.{u}} (hκ : Cardinal.aleph 1 ≤ κ) :
    ∀ {k : ℕ} (φ : Language.setTheory.BoundedFormula Empty k)
      (xs : Fin k → ↥((H_ (Cardinal.aleph 1)).toSubstructure)),
      φ.Realize Empty.elim xs ↔
        (relativizeToHC φ).Realize Empty.elim
          (fun i ↦ (⟨(xs i).val, mem_toSubstructure_iff.mpr
            (hereditarilyLt_mono hκ (mem_toSubstructure_iff.mp (xs i).property))⟩ :
            ↥((H_ κ).toSubstructure)))
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    cases t₁ with
    | var x₁ =>
      cases t₂ with
      | var x₂ =>
        rcases x₁ with e₁ | i₁; · exact e₁.elim
        rcases x₂ with e₂ | i₂; · exact e₂.elim
        change ((xs i₁) = (xs i₂)) ↔
          ((⟨(xs i₁).val, mem_toSubstructure_iff.mpr
            (hereditarilyLt_mono hκ (mem_toSubstructure_iff.mp (xs i₁).property))⟩ :
            ↥((H_ κ).toSubstructure)) =
           ⟨(xs i₂).val, mem_toSubstructure_iff.mpr
            (hereditarilyLt_mono hκ (mem_toSubstructure_iff.mp (xs i₂).property))⟩)
        exact ⟨fun h ↦ Subtype.ext (congrArg (fun z ↦ z.val) h),
          fun h ↦ Subtype.ext (congrArg (fun z ↦ z.val) h)⟩
      | func f _ => exact isEmptyElim f
    | func f _ => exact isEmptyElim f
  | _, .rel R ts, xs => by
    cases R
    have ht : ∀ (j : Fin 2), ∃ i : Fin _, ts j = Term.var (Sum.inr i) := fun j ↦ by
      cases ts j with
      | var x => rcases x with e | i; { exact e.elim }; { exact ⟨i, rfl⟩ }
      | func f _ => exact isEmptyElim f
    obtain ⟨i₀, hi₀⟩ := ht 0
    obtain ⟨i₁, hi₁⟩ := ht 1
    change (((ts 0).realize (Sum.elim Empty.elim xs)).val ∈
        ((ts 1).realize (Sum.elim Empty.elim xs)).val) ↔
      (((ts 0).realize (Sum.elim Empty.elim fun i ↦ (⟨(xs i).val, mem_toSubstructure_iff.mpr
          (hereditarilyLt_mono hκ (mem_toSubstructure_iff.mp (xs i).property))⟩ :
          ↥((H_ κ).toSubstructure)))).val ∈
       ((ts 1).realize (Sum.elim Empty.elim fun i ↦ (⟨(xs i).val, mem_toSubstructure_iff.mpr
          (hereditarilyLt_mono hκ (mem_toSubstructure_iff.mp (xs i).property))⟩ :
          ↥((H_ κ).toSubstructure)))).val)
    simp only [hi₀, hi₁, Term.realize_var, Sum.elim_inr]
  | _, .imp φ₁ φ₂, xs => by
    simp only [relativizeToHC, BoundedFormula.realize_imp]
    exact imp_congr (realize_relativizeToHC hκ φ₁ xs) (realize_relativizeToHC hκ φ₂ xs)
  | k, .all φ, xs => by
    simp only [relativizeToHC, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_fIsHereditarilyCountable hκ, Fin.snoc_last]
    constructor
    · intro h a ha
      have ha1 : a.val ∈ H_ (Cardinal.aleph 1) := ha
      let a1 : ↥((H_ (Cardinal.aleph 1)).toSubstructure) :=
        ⟨a.val, mem_toSubstructure_iff.mpr ha1⟩
      let xs1 : Fin (k + 1) → ↥((H_ (Cardinal.aleph 1)).toSubstructure) := Fin.snoc xs a1
      have hih := (realize_relativizeToHC hκ φ xs1).mp (h a1)
      have hvec : Fin.snoc (fun i ↦ (⟨(xs i).val, mem_toSubstructure_iff.mpr
            (hereditarilyLt_mono hκ (mem_toSubstructure_iff.mp (xs i).property))⟩ :
            ↥((H_ κ).toSubstructure))) a =
          (fun i ↦ (⟨(xs1 i).val, mem_toSubstructure_iff.mpr
            (hereditarilyLt_mono hκ (mem_toSubstructure_iff.mp (xs1 i).property))⟩ :
            ↥((H_ κ).toSubstructure))) :=
        funext (Fin.lastCases (by simp [xs1, a1]) (fun j' ↦ by simp [xs1]))
      rw [hvec]
      exact hih
    · intro h a
      have haH1 : a.val ∈ H_ (Cardinal.aleph 1) := mem_toSubstructure_iff.mp a.property
      have haκ : a.val ∈ H_ κ := hereditarilyLt_mono hκ haH1
      let aκ : ↥((H_ κ).toSubstructure) := ⟨a.val, mem_toSubstructure_iff.mpr haκ⟩
      have h1 := h aκ haH1
      let xs1 : Fin (k + 1) → ↥((H_ (Cardinal.aleph 1)).toSubstructure) := Fin.snoc xs a
      refine (realize_relativizeToHC hκ φ xs1).mpr ?_
      have hvec : Fin.snoc (fun i ↦ (⟨(xs i).val, mem_toSubstructure_iff.mpr
            (hereditarilyLt_mono hκ (mem_toSubstructure_iff.mp (xs i).property))⟩ :
            ↥((H_ κ).toSubstructure))) aκ =
          (fun i ↦ (⟨(xs1 i).val, mem_toSubstructure_iff.mpr
            (hereditarilyLt_mono hκ (mem_toSubstructure_iff.mp (xs1 i).property))⟩ :
            ↥((H_ κ).toSubstructure))) :=
        funext (Fin.lastCases (by simp [xs1, aκ]) (fun j' ↦ by simp [xs1]))
      rw [← hvec]
      exact h1

/-- For regular or arbitrary `λ ≥ ℵ₁`, intersecting an elementary substructure `N ≺ H_ λ` with
`H_ ℵ₁` produces an elementary substructure `N ∩ H_ ℵ₁ ≺ H_ ℵ₁`. -/
theorem IsElemSubmodelIn.hereditarilyLt_aleph_one_inter {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {N : ZFSet.{u}} (hN : IsElemSubmodelIn lam N) :
    IsElemSubmodelIn (Cardinal.aleph 1) (N ∩ H_ (Cardinal.aleph 1)) := by
  refine ⟨fun _ hz ↦ (mem_inter.mp hz).2,
    Substructure.isElementary_of_exists _ fun n φ x a hφ ↦ ?_⟩
  rw [Subsingleton.elim default Empty.elim] at hφ
  let E : Language.setTheory.ElementarySubstructure ↥((H_ lam).toSubstructure) :=
    ⟨hereditarilySubstructure lam N, hN.2⟩
  let ψ : Language.setTheory.BoundedFormula Empty (n + 1) :=
    fIsHereditarilyCountable (Fin.last n) ⊓ relativizeToHC φ
  let xE : Fin n → E := fun i ↦
    ⟨⟨(x i).val.val, mem_toSubstructure_iff.mpr
      (hereditarilyLt_mono hlam (mem_toSubstructure_iff.mp (x i).val.property))⟩,
      (mem_inter.mp (x i).property).1⟩
  let aκ : ↥((H_ lam).toSubstructure) :=
    ⟨a.val, mem_toSubstructure_iff.mpr (hereditarilyLt_mono hlam
        (mem_toSubstructure_iff.mp a.property))⟩
  let xs1 : Fin (n + 1) → ↥((H_ (Cardinal.aleph 1)).toSubstructure) :=
    Fin.snoc (Subtype.val ∘ x) a
  have hreal_a : ψ.Realize Empty.elim (Fin.snoc (E.subtype ∘ xE) aκ) := by
    rw [BoundedFormula.realize_inf]
    refine ⟨?_, ?_⟩
    · simp [realize_fIsHereditarilyCountable hlam, aκ, mem_toSubstructure_iff.mp a.property]
    · have h1 := (realize_relativizeToHC hlam φ xs1).mp hφ
      have hvec : Fin.snoc (E.subtype ∘ xE) aκ =
          (fun i ↦ (⟨(xs1 i).val, mem_toSubstructure_iff.mpr
            (hereditarilyLt_mono hlam (mem_toSubstructure_iff.mp (xs1 i).property))⟩ :
            ↥((H_ lam).toSubstructure))) :=
        funext (Fin.lastCases (by simp [xs1, aκ]) (fun j' ↦ by simp [xs1, xE, E]))
      rw [hvec]
      exact h1
  have hexE : ψ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xE) :=
    BoundedFormula.realize_ex.mpr ⟨aκ, by
      rw [Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim]
      exact hreal_a⟩
  obtain ⟨c, hc⟩ :=
    BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula ψ.ex Empty.elim xE).mp hexE)
  have hc' := (E.subtype.map_boundedFormula ψ Empty.elim (Fin.snoc xE c)).mpr hc
  rw [Fin.comp_snoc, Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim,
    BoundedFormula.realize_inf] at hc'
  obtain ⟨hcH1, hcφ⟩ := hc'
  rw [realize_fIsHereditarilyCountable hlam, Fin.snoc_last] at hcH1
  let c' : hereditarilySubstructure (Cardinal.aleph 1) ((N ∩ H_ (Cardinal.aleph 1) : ZFSet.{u})) :=
    ⟨⟨c.val.val, mem_toSubstructure_iff.mpr hcH1⟩, mem_inter.mpr ⟨c.property, hcH1⟩⟩
  let xs2 : Fin (n + 1) → ↥((H_ (Cardinal.aleph 1)).toSubstructure) :=
    Fin.snoc (Subtype.val ∘ x) c'.val
  refine ⟨c', ?_⟩
  rw [Subsingleton.elim default Empty.elim]
  refine (realize_relativizeToHC hlam φ xs2).mpr ?_
  have hvec : Fin.snoc (E.subtype ∘ xE) (E.subtype c) =
      (fun i ↦ (⟨(xs2 i).val, mem_toSubstructure_iff.mpr
        (hereditarilyLt_mono hlam (mem_toSubstructure_iff.mp (xs2 i).property))⟩ :
        ↥((H_ lam).toSubstructure))) :=
    funext (Fin.lastCases (by simp [xs2, c']) (fun j' ↦ by simp [xs2, xE, E]))
  rw [← hvec]
  exact hcφ

/-- If `ℵ₁ ≤ lam`, `N₁` is countable, `N₂ ≺ H_ lam`, and `N₁ ∈ N₂`,
then `N₁ ∩ H_ ℵ₁ ∈ N₂ ∩ H_ ℵ₁`. -/
theorem IsElemSubmodelIn.inter_hereditarilyLt_aleph_one_mem_of_mem {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {N₁ N₂ : ZFSet.{u}}
    (hN₁_cnt : N₁.card ≤ ℵ₀) (hN₂ : IsElemSubmodelIn lam N₂) (hmem : N₁ ∈ N₂) :
    N₁ ∩ H_ (Cardinal.aleph 1) ∈ N₂ ∩ H_ (Cardinal.aleph 1) := by
  let N₁' : ZFSet.{u} := N₁ ∩ H_ (Cardinal.aleph 1)
  have hN₁'H1 : N₁' ∈ H_ (Cardinal.aleph 1) := by
    refine mem_hereditarilyLt_of_subset_hereditarilyLt_of_card_lt Cardinal.isRegular_aleph_one
      (fun _ hz ↦ (mem_inter.mp hz).2) ?_
    exact (card_mono fun _ hz ↦ (mem_inter.mp hz).1).trans_lt
      (hN₁_cnt.trans_lt Cardinal.aleph0_lt_aleph_one)
  have hN₁'H : N₁' ∈ H_ lam := hereditarilyLt_mono hlam hN₁'H1
  let φ : Language.setTheory.BoundedFormula Empty (1 + 1) :=
    ∀' (fMem (Fin.last 2) 1 ⇔ (fMem (Fin.last 2) 0 ⊓ fIsHereditarilyCountable (Fin.last 2)))
  have hN₁'N₂ : N₁' ∈ N₂ := by
    have htr : ZFSet.IsTransitiveClass (H_ lam : Set ZFSet.{u}) :=
      (isTransitive_hereditarilyLt lam).isTransitiveClass
    refine hN₂.mem_of_unique_formula φ ![N₁] (Fin.cases hmem fun i ↦ i.elim0) hN₁'H ?_ ?_
    · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
        BoundedFormula.realize_inf, realize_fMem_H, realize_fIsHereditarilyCountable hlam,
        Fin.snoc_last]
      intro w
      exact mem_inter
    · intro y' hy'
      simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
        BoundedFormula.realize_inf, realize_fMem_H, realize_fIsHereditarilyCountable hlam,
        Fin.snoc_last] at hy'
      ext z
      constructor
      · intro hz
        have hzH : z ∈ H_ lam := htr.mem_of_mem (mem_toSubstructure_iff.mp y'.property) hz
        exact mem_inter.mpr ((hy' ⟨z, mem_toSubstructure_iff.mpr hzH⟩).1 hz)
      · intro hz
        obtain ⟨hzN₁, hzH1⟩ := mem_inter.mp hz
        exact (hy' ⟨z, mem_toSubstructure_iff.mpr (hereditarilyLt_mono hlam hzH1)⟩).2
          ⟨hzN₁, hzH1⟩
  exact mem_inter.mpr ⟨hN₁'N₂, hN₁'H1⟩

end CountableElemSubmodels

/-! ### Ordinal height $\delta_N = N \cap \omega_1$ and club existence -/

section OrdHeightAndClubs

/-- The ordinal height $\delta_N := \sup \{\alpha < \omega_1 \mid \alpha \in N\}$
of a submodel `N`. -/
noncomputable def ordHeight (N : ZFSet.{u}) : Ordinal.{u} :=
  sSup {α : Ordinal.{u} | α < (Cardinal.aleph 1).ord ∧ α.toZFSet ∈ N}

theorem ordHeight_def (N : ZFSet.{u}) :
    ordHeight N = sSup {α : Ordinal.{u} | α < (Cardinal.aleph 1).ord ∧ α.toZFSet ∈ N} :=
  rfl

/-- For any countable `N`, `ordHeight N < ω₁`. -/
theorem ordHeight_lt_omega_one_of_card_le {N : ZFSet.{u}} (hN : N.card ≤ ℵ₀) :
    ordHeight N < (Cardinal.aleph 1).ord := by
  let S : Set Ordinal.{u} := {α : Ordinal.{u} | α < (Cardinal.aleph 1).ord ∧ α.toZFSet ∈ N}
  have hS_cnt : S.Countable := by
    have hN_cnt : (N : Set ZFSet.{u}).Countable := by
      have hmk : #↥(N : Set ZFSet.{u}) = Cardinal.lift.{u + 1, u} N.card :=
        ZFSet.cardinalMk_coe_sort
      refine Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp ?_)
      rw [hmk, ← Cardinal.lift_aleph0.{u + 1, u}]
      exact Cardinal.lift_le.mpr hN
    exact (hN_cnt.preimage Ordinal.toZFSet_injective).mono fun _ h ↦ h.2
  have hω1 : (Cardinal.aleph 1 : Cardinal.{u}).ord = Ordinal.omega 1 := by
    simp [Cardinal.ord_aleph]
  obtain ⟨β, hβ, hSβ⟩ := Set.Countable.exists_lt_omega_one_forall_lt hS_cnt (r := id)
    fun _ h ↦ hω1 ▸ h.1
  rw [hω1]
  refine (csSup_le' fun α hα ↦ (hSβ α hα).le).trans_lt hβ

/-- For `M ∈ countableElemSubmodels`, `ordHeight M < ω₁`. -/
theorem ordHeight_lt_omega_one {M : ZFSet.{u}} (hM : M ∈ countableElemSubmodels) :
    ordHeight M < (Cardinal.aleph 1).ord :=
  ordHeight_lt_omega_one_of_card_le hM.1

/-- For `M ∈ countableElemSubmodels`, `α < ordHeight M ↔ α.toZFSet ∈ M`. -/
@[simp, grind =]
theorem lt_ordHeight_iff_of_mem_countableElemSubmodels {M : ZFSet.{u}}
    (hM : M ∈ countableElemSubmodels) {α : Ordinal.{u}} :
    α < ordHeight M ↔ α.toZFSet ∈ M := by
  have htr : M.IsTransitive := isTransitive_of_mem_countableElemSubmodels hM
  have hbdd : BddAbove {β : Ordinal.{u} | β < (Cardinal.aleph 1).ord ∧ β.toZFSet ∈ M} :=
    ⟨(Cardinal.aleph 1).ord, fun _ h ↦ h.1.le⟩
  have hne : {β : Ordinal.{u} | β < (Cardinal.aleph 1).ord ∧ β.toZFSet ∈ M}.Nonempty := by
    refine ⟨0, (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).bot_lt, ?_⟩
    simpa [Ordinal.toZFSet_zero] using hM.2.empty_mem (Cardinal.aleph0_pos.trans
      Cardinal.aleph0_lt_aleph_one)
  constructor
  · intro hα
    obtain ⟨β, ⟨_, hβM⟩, hαβ⟩ := (lt_csSup_iff hbdd hne).mp hα
    exact htr.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr hαβ) hβM
  · intro hαM
    have hα_lt : α < (Cardinal.aleph 1).ord := by
      have hrank := rank_lt_ord_of_mem_hereditarilyLt (hM.2.1 hαM)
      rwa [Ordinal.rank_toZFSet] at hrank
    have hs_lt : α + 1 < (Cardinal.aleph 1).ord :=
      (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).add_one_lt hα_lt
    have hsM : (α + 1).toZFSet ∈ M := by
      rw [Ordinal.toZFSet_add_one]
      exact hM.2.insert_self_mem Cardinal.aleph0_lt_aleph_one.le hαM
    exact (Order.lt_add_one_iff.mpr le_rfl).trans_le (le_csSup hbdd ⟨hs_lt, hsM⟩)

/-- For any `M ∈ countableElemSubmodels`, `ω ≤ ordHeight M`. -/
theorem omega0_le_ordHeight_of_mem_countableElemSubmodels {M : ZFSet.{u}}
    (hM : M ∈ countableElemSubmodels) : Ordinal.omega0 ≤ ordHeight M :=
  ((lt_ordHeight_iff_of_mem_countableElemSubmodels hM).mpr
    (hM.2.omega_mem Cardinal.aleph0_lt_aleph_one)).le

/-- For any `M ∈ countableElemSubmodels`, `ordHeight M` is a limit ordinal. -/
theorem isSuccLimit_ordHeight_of_mem_countableElemSubmodels {M : ZFSet.{u}}
    (hM : M ∈ countableElemSubmodels) : Order.IsSuccLimit (ordHeight M) := by
  have hpos : (0 : Ordinal.{u}) < ordHeight M :=
    Ordinal.omega0_pos.trans_le (omega0_le_ordHeight_of_mem_countableElemSubmodels hM)
  rw [Order.isSuccLimit_iff_of_orderBot]
  refine ⟨hpos.ne', Order.isSuccPrelimit_of_succ_lt fun α hα ↦ ?_⟩
  rw [lt_ordHeight_iff_of_mem_countableElemSubmodels hM] at hα ⊢
  rw [Order.succ_eq_add_one, Ordinal.toZFSet_add_one]
  exact hM.2.insert_self_mem Cardinal.aleph0_lt_aleph_one.le hα

/-- If `A, B ∈ countableElemSubmodels` and `A ∈ B`, then `(ordHeight A).toZFSet ∈ B` and
`ordHeight A < ordHeight B`. -/
theorem ordHeight_toZFSet_mem_of_mem {A B : ZFSet.{u}} (hA : A ∈ countableElemSubmodels)
    (hB : B ∈ countableElemSubmodels) (hAB : A ∈ B) :
    (ordHeight A).toZFSet ∈ B := by
  have hδH : (ordHeight A).toZFSet ∈ H_ (Cardinal.aleph 1) := by
    rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet]
    exact Cardinal.lt_ord.mp (ordHeight_lt_omega_one hA)
  let φ : Language.setTheory.BoundedFormula Empty (1 + 1) :=
    ∀' (fMem (Fin.last 2) 1 ⇔ (fMem (Fin.last 2) 0 ⊓ fIsOrdinal (Fin.last 2)))
  refine hB.2.mem_of_unique_formula φ ![A] (Fin.cases hAB fun i ↦ i.elim0) hδH ?_ ?_
  · simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, realize_fMem_H, realize_fIsOrdinal, Fin.snoc_last]
    intro w
    constructor
    · intro hw
      obtain ⟨α, hα, hαeq⟩ := Ordinal.mem_toZFSet_iff.mp hw
      rw [← hαeq]
      exact ⟨(lt_ordHeight_iff_of_mem_countableElemSubmodels hA).mp hα, isOrdinal_toZFSet α⟩
    · rintro ⟨hwA, hword⟩
      obtain ⟨α, hαeq⟩ := isOrdinal_iff_mem_range_toZFSet.mp hword
      rw [← hαeq] at hwA ⊢
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((lt_ordHeight_iff_of_mem_countableElemSubmodels hA).mpr hwA)
  · intro y' hy'
    simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, realize_fMem_H, realize_fIsOrdinal, Fin.snoc_last] at hy'
    have htr : ZFSet.IsTransitiveClass (H_ (Cardinal.aleph 1) : Set ZFSet.{u}) :=
      (isTransitive_hereditarilyLt (Cardinal.aleph 1)).isTransitiveClass
    ext z
    constructor
    · intro hz
      have hzH : z ∈ H_ (Cardinal.aleph 1) :=
        htr.mem_of_mem (mem_toSubstructure_iff.mp y'.property) hz
      obtain ⟨hzA, hzord⟩ := (hy' ⟨z, mem_toSubstructure_iff.mpr hzH⟩).1 hz
      obtain ⟨α, rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp hzord
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((lt_ordHeight_iff_of_mem_countableElemSubmodels hA).mpr hzA)
    · intro hz
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      have hαA : α.toZFSet ∈ A := (lt_ordHeight_iff_of_mem_countableElemSubmodels hA).mp hα
      exact (hy' ⟨α.toZFSet, mem_toSubstructure_iff.mpr (hA.2.1 hαA)⟩).2
        ⟨hαA, isOrdinal_toZFSet α⟩

/-- If `A, B ∈ countableElemSubmodels` and `A ∈ B`, then `ordHeight A < ordHeight B`. -/
theorem ordHeight_lt_of_mem_countableElemSubmodels {A B : ZFSet.{u}}
    (hA : A ∈ countableElemSubmodels) (hB : B ∈ countableElemSubmodels) (hAB : A ∈ B) :
    ordHeight A < ordHeight B :=
  (lt_ordHeight_iff_of_mem_countableElemSubmodels hB).mpr
    (ordHeight_toZFSet_mem_of_mem hA hB hAB)

/-- Restricting to `N ∩ H_ ℵ₁` preserves `ordHeight`. -/
@[simp]
theorem ordHeight_inter_hereditarilyLt_aleph_one (N : ZFSet.{u}) :
    ordHeight (N ∩ H_ (Cardinal.aleph 1)) = ordHeight N := by
  simp only [ordHeight_def]
  congr 1
  ext α
  refine and_congr_right fun hα ↦ ?_
  have hαH1 : α.toZFSet ∈ H_ (Cardinal.aleph 1) := by
    rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet]
    exact Cardinal.lt_ord.mp hα
  simp [hαH1]

/-- If `ℵ₁ ≤ lam` and `N ≺ H_ lam` is countable, then `α < ordHeight N ↔ α < ω₁ ∧ α.toZFSet ∈ N`. -/
theorem lt_ordHeight_iff_of_isElemSubmodelIn {lam : Cardinal.{u}} (hlam : Cardinal.aleph 1 ≤ lam)
    {N : ZFSet.{u}} (hN : IsElemSubmodelIn lam N) (hN_cnt : N.card ≤ ℵ₀) {α : Ordinal.{u}} :
    α < ordHeight N ↔ α < (Cardinal.aleph 1).ord ∧ α.toZFSet ∈ N := by
  let N' : ZFSet.{u} := N ∩ H_ (Cardinal.aleph 1)
  have hN' : N' ∈ countableElemSubmodels :=
    ⟨(card_mono fun _ hz ↦ (mem_inter.mp hz).1).trans hN_cnt,
      hN.hereditarilyLt_aleph_one_inter hlam⟩
  rw [← ordHeight_inter_hereditarilyLt_aleph_one N,
    lt_ordHeight_iff_of_mem_countableElemSubmodels hN', mem_inter]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨h2, ?_⟩⟩
  · have hrank := rank_lt_ord_of_mem_hereditarilyLt h2
    rw [Ordinal.rank_toZFSet] at hrank
    exact ⟨hrank, h1⟩
  · rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet]
    exact Cardinal.lt_ord.mp h1

/-- If `ℵ₁ ≤ lam`, `N₁, N₂ ≺ H_ lam` are countable, and `N₁ ∈ N₂`, then
`ordHeight N₁ < ordHeight N₂` and `(ordHeight N₁).toZFSet ∈ N₂`. -/
theorem ordHeight_toZFSet_mem_of_isElemSubmodelIn {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph 1 ≤ lam) {N₁ N₂ : ZFSet.{u}}
    (hN₁ : IsElemSubmodelIn lam N₁) (hN₁_cnt : N₁.card ≤ ℵ₀)
    (hN₂ : IsElemSubmodelIn lam N₂) (hN₂_cnt : N₂.card ≤ ℵ₀) (hmem : N₁ ∈ N₂) :
    (ordHeight N₁).toZFSet ∈ N₂ ∧ ordHeight N₁ < ordHeight N₂ := by
  have hN₁' : N₁ ∩ H_ (Cardinal.aleph 1) ∈ countableElemSubmodels :=
    ⟨(card_mono fun _ hz ↦ (mem_inter.mp hz).1).trans hN₁_cnt,
      hN₁.hereditarilyLt_aleph_one_inter hlam⟩
  have hN₂' : N₂ ∩ H_ (Cardinal.aleph 1) ∈ countableElemSubmodels :=
    ⟨(card_mono fun _ hz ↦ (mem_inter.mp hz).1).trans hN₂_cnt,
      hN₂.hereditarilyLt_aleph_one_inter hlam⟩
  have hinter : N₁ ∩ H_ (Cardinal.aleph 1) ∈ N₂ ∩ H_ (Cardinal.aleph 1) :=
    hN₂.inter_hereditarilyLt_aleph_one_mem_of_mem hlam hN₁_cnt hmem
  have hδ := ordHeight_toZFSet_mem_of_mem hN₁' hN₂' hinter
  rw [ordHeight_inter_hereditarilyLt_aleph_one] at hδ
  have hlt := ordHeight_lt_of_mem_countableElemSubmodels hN₁' hN₂' hinter
  rw [ordHeight_inter_hereditarilyLt_aleph_one, ordHeight_inter_hereditarilyLt_aleph_one] at hlt
  exact ⟨(mem_inter.mp hδ).1, hlt⟩

private instance instCountableBoundedFormulaWO (k : ℕ) :
    Countable (Language.setTheoryWO.BoundedFormula Empty k) :=
  Function.Injective.countable
    (f := fun φ ↦ (⟨k, φ⟩ : Σ n, Language.setTheoryWO.BoundedFormula Empty n))
    (fun _ _ h ↦ by cases h; rfl)

/-- Skolem closure club of countable elementary substructures of `(H_ κ, ∈, wo)` for any `κ > 0`. -/
theorem exists_club_countable_isWOElemSubmodelIn {κ : Cardinal.{u}} (hκ : 0 < κ)
    (wo : ↥(H_ κ) → ↥(H_ κ) → Prop) :
    ∃ 𝒞 : Set (Set.CountableSubset (HCarrier κ wo)),
      Set.CountableSubset.IsClub 𝒞 ∧
      ∀ Z ∈ 𝒞, let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
        N.card ≤ ℵ₀ ∧ IsWOElemSubmodelIn κ wo N ∧ ∀ x : HCarrier κ wo, x.val ∈ N ↔ x ∈ Z := by
  classical
  have : Nonempty (HCarrier κ wo) := ⟨⟨∅, empty_mem_hereditarilyLt_iff.mpr hκ⟩⟩
  let h : List (HCarrier κ wo) → Set.CountableSubset (HCarrier κ wo) := fun u ↦
    ⟨⋃ (n : ℕ) (hn : u.length = n),
        Set.range fun φ : Language.setTheoryWO.BoundedFormula Empty (n + 1) ↦
          Classical.epsilon fun b : HCarrier κ wo ↦
            φ.Realize default (Fin.snoc (fun i : Fin n ↦ u.get (i.cast hn.symm)) b),
      Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_range _⟩
  refine ⟨Set.CountableSubset.skolemClosedSet h, Set.CountableSubset.isClub_skolemClosedSet h,
    fun Z hZ ↦ ?_⟩
  let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
  have hmem_iff : ∀ x : HCarrier κ wo, x.val ∈ N ↔ x ∈ Z := fun x ↦
    ⟨fun h ↦ let ⟨y, hy⟩ := mem_range.mp h; (HCarrier.ext hy.symm) ▸ y.property,
     fun hx ↦ mem_range.mpr ⟨⟨x, hx⟩, rfl⟩⟩
  have hNsub : N ⊆ H_ κ := fun _ hy ↦ let ⟨x, hx⟩ := mem_range.mp hy; hx ▸ x.val.mem
  have hNcard : N.card ≤ ℵ₀ := by
    have hNset : (N : Set ZFSet.{u}) = Set.range fun x : Z ↦ x.val.val := by ext y; simp [N]
    have : Countable N := (hNset ▸ Set.countable_range fun x : Z ↦ x.val.val).to_subtype
    have hmk : #↥(N : Set ZFSet.{u}) = Cardinal.lift.{u + 1, u} N.card :=
      ZFSet.cardinalMk_coe_sort
    rw [← Cardinal.lift_le.{u + 1, u}, ← hmk, Cardinal.lift_aleph0]
    exact Cardinal.mk_le_aleph0_iff.mpr this
  have hElem : (HCarrier.substructure κ wo N).IsElementary := by
    refine Substructure.isElementary_of_exists _ fun n φ x a hφ ↦ ?_
    let u : List (HCarrier κ wo) := List.ofFn fun i : Fin n ↦ (x i).val
    have hu_len : u.length = n := List.length_ofFn
    have hu_mem : ∀ y ∈ u, y ∈ Z := fun y hy ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy; exact (hmem_iff (x i).val).mp (x i).property
    let w : HCarrier κ wo := Classical.epsilon fun b : HCarrier κ wo ↦
      φ.Realize default (Fin.snoc (fun i : Fin n ↦ u.get (i.cast hu_len.symm)) b)
    have hwZ : w ∈ Z := hZ u hu_mem (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hu_len, ⟨φ, rfl⟩⟩⟩)
    have hvec : (fun i : Fin n ↦ u.get (i.cast hu_len.symm)) = (Subtype.val ∘ x) := by
      ext i; simp [u]
    have hw_spec : φ.Realize default (Fin.snoc (Subtype.val ∘ x) w) := by
      rw [← hvec]
      exact Classical.epsilon_spec (p := fun b : HCarrier κ wo ↦
        φ.Realize default (Fin.snoc (fun i : Fin n ↦ u.get (i.cast hu_len.symm)) b))
        ⟨a, hvec ▸ hφ⟩
    exact ⟨⟨w, (hmem_iff w).mpr hwZ⟩, hw_spec⟩
  exact ⟨hNcard, ⟨hNsub, hElem⟩, hmem_iff⟩

/-- For `κ > 0` and any countable subset `S ⊆ H_ κ`, there exists a countable elementary
submodel `N ≺ (H_ κ, ∈, wo)` containing `S`. -/
theorem exists_isWOElemSubmodelIn_of_countable {κ : Cardinal.{u}} (hκ : 0 < κ)
    (wo : ↥(H_ κ) → ↥(H_ κ) → Prop) {S : Set ZFSet.{u}} (hS_cnt : S.Countable)
    (hS_sub : S ⊆ H_ κ) :
    ∃ N : ZFSet.{u}, S ⊆ N ∧ N.card ≤ ℵ₀ ∧ IsWOElemSubmodelIn κ wo N := by
  obtain ⟨𝒞, h𝒞_club, h𝒞_sub⟩ := exists_club_countable_isWOElemSubmodelIn hκ wo
  let Z₀ : Set.CountableSubset (HCarrier κ wo) :=
    ⟨{x : HCarrier κ wo | x.val ∈ S}, hS_cnt.preimage fun x y hxy ↦ HCarrier.ext hxy⟩
  obtain ⟨Z, hZ_mem, hZ₀⟩ := h𝒞_club.isCofinal Z₀
  obtain ⟨hcard, hElem, hmem_iff⟩ := h𝒞_sub Z hZ_mem
  refine ⟨ZFSet.range fun x : Z ↦ x.val.val, fun y hyS ↦ ?_, hcard, hElem⟩
  exact (hmem_iff ⟨y, hS_sub hyS⟩).mpr (hZ₀ hyS)

/-- For any countable subset `S ⊆ H_ ℵ₁`, there exists `M ∈ countableElemSubmodels` containing
`S`. -/
theorem exists_mem_countableElemSubmodels_of_countable {S : Set ZFSet.{u}}
    (hS_cnt : S.Countable) (hS_sub : S ⊆ H_ (Cardinal.aleph 1)) :
    ∃ M ∈ countableElemSubmodels, S ⊆ M := by
  obtain ⟨M, hSM, hMcard, hMelem⟩ :=
    exists_isWOElemSubmodelIn_of_countable (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)
      (fun _ _ ↦ False) hS_cnt hS_sub
  exact ⟨M, ⟨hMcard, hMelem.isElemSubmodelIn⟩, hSM⟩

end OrdHeightAndClubs

end ZFSet
