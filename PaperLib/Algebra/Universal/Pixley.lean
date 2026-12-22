module

public import PaperLib.Algebra.Universal.Modularity.Maltsev

/-!
# Congruence Permutability, Arithmetical Varieties, and the Maltsev–Pixley Theorems

This module builds on `PaperLib.Algebra.Universal.Modularity.Maltsev` to develop
congruence-permutable and arithmetical structures and classes together with Mal'cev's and Pixley's
syntactic term characterizations:

- **Congruence permutability and arithmeticity**: `IsCongruencePermutable`,
  `IsCongruencePermutableClass`, `IsArithmetical`, `IsArithmeticalClass`, congruence modularity of
  congruence-permutable structures (`IsCongruencePermutable.isCongruenceModular`), surjective
  descent, isomorphism invariance, and `isArithmeticalClass_iff_permutable_and_distributive`.
- **Mal'cev terms and Mal'cev's Congruence Permutability Theorem**: `IsMaltsevTermOn`,
  `IsMaltsevTerm`, equational persistence under `H`, `S`, `P`, and `classHSP`, congruence
  permutability from Mal'cev terms (`IsMaltsevTermOn.isCongruencePermutable`), and Mal'cev's
  equivalence `isCongruencePermutableClass_classHSP_iff` /
  `IsEquationalVariety.isCongruencePermutableClass_iff`.
- **Majority terms, Pixley terms, term bridges, and Pixley's Arithmetical Variety Theorem**:
  `IsMajorityTermOn`, `IsMajorityTerm`, `jonssonTermsOfMajority`, `IsPixleyTermOn`, `IsPixleyTerm`,
  mutual term constructions (`majorityTermOfPixley`, `pixleyTermOfMaltsevMajority`), and Pixley's
  four-way equivalence `isArithmeticalClass_classHSP_tfae` /
  `IsEquationalVariety.isArithmeticalClass_tfae`.
- **Separation and benchmark models**: congruence-permutable non-arithmetical `BoolXor` over
  `binLanguage`, congruence-distributive non-permutable `BoolLat` / `boolLatChain3` over
  `latLanguage`, and arithmetical `ULift (ZMod 2)` over `Language.ring`.

## Main declarations

- `FirstOrder.Language.IsCongruencePermutable`,
  `FirstOrder.Language.IsCongruencePermutable.isCongruenceModular`,
  `FirstOrder.Language.IsCongruencePermutableClass`, `FirstOrder.Language.IsArithmetical`,
  `FirstOrder.Language.IsArithmeticalClass`,
  `FirstOrder.Language.isArithmeticalClass_iff_permutable_and_distributive`.
- `FirstOrder.Language.IsMaltsevTermOn`, `FirstOrder.Language.IsMaltsevTerm`,
  `FirstOrder.Language.IsMaltsevTermOn.isCongruencePermutable`,
  `FirstOrder.Language.isCongruencePermutableClass_classHSP_iff`,
  `FirstOrder.Language.IsEquationalVariety.isCongruencePermutableClass_iff`.
- `FirstOrder.Language.IsMajorityTermOn`, `FirstOrder.Language.IsMajorityTerm`,
  `FirstOrder.Language.jonssonTermsOfMajority`,
  `FirstOrder.Language.IsMajorityTermOn.isJonssonTermSeqOn`,
  `FirstOrder.Language.IsMajorityTermOn.isCongruenceDistributive`,
  `FirstOrder.Language.IsPixleyTermOn`, `FirstOrder.Language.IsPixleyTerm`,
  `FirstOrder.Language.IsPixleyTermOn.isMaltsevTermOn`,
  `FirstOrder.Language.majorityTermOfPixley`,
  `FirstOrder.Language.IsPixleyTermOn.isMajorityTermOn_majorityTermOfPixley`,
  `FirstOrder.Language.IsPixleyTermOn.isArithmetical`,
  `FirstOrder.Language.pixleyTermOfMaltsevMajority`,
  `FirstOrder.Language.isPixleyTermOn_pixleyTermOfMaltsevMajority`,
  `FirstOrder.Language.isArithmeticalClass_classHSP_iff`,
  `FirstOrder.Language.isArithmeticalClass_classHSP_tfae`,
  `FirstOrder.Language.IsEquationalVariety.isArithmeticalClass_iff`,
  `FirstOrder.Language.IsEquationalVariety.isArithmeticalClass_tfae`.
- `FirstOrder.Language.boolXorMaltsevTerm`,
  `FirstOrder.Language.isCongruencePermutableClass_classHSP_boolXor`,
  `FirstOrder.Language.not_isArithmetical_boolXor_prod`,
  `FirstOrder.Language.not_isArithmeticalClass_classHSP_boolXor`,
  `FirstOrder.Language.boolLatMajorityTerm`, `FirstOrder.Language.not_isMaltsevTermOn_boolLat`,
  `FirstOrder.Language.not_isCongruencePermutableClass_classHSP_boolLat`,
  `FirstOrder.Language.boolLatChain3`,
  `FirstOrder.Language.not_isCongruencePermutable_boolLatChain3`,
  `FirstOrder.Language.boolRingPixleyTerm`, `FirstOrder.Language.isArithmetical_uliftZMod2`,
  `FirstOrder.Language.isArithmeticalClass_classHSP_uliftZMod2`.

## References

* Tekalign Regasa Ashale, Girum Aklilu Abebe, Kolluru Venkateswarlu, *Autometrized Lattice
  Ordered Monoids*, arXiv:2402.00361 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w w'

open CategoryTheory (Bundled)
open PaperLib (IsDistribLattice)

namespace FirstOrder.Language

/-! ### Congruence Permutability and Arithmetical Structures and Classes -/

section PermutableAndArithmetical
/-- An `L`-structure `M` is *congruence-permutable* if every pair of congruences on `M` permutes. -/
def IsCongruencePermutable (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ c d : L.Congruence M, c.Permutes d

/-- Definitional unfolding of `IsCongruencePermutable L M`. -/
theorem isCongruencePermutable_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsCongruencePermutable L M = ∀ c d : L.Congruence M, c.Permutes d := rfl

/-- Pointwise characterization of `IsCongruencePermutable L M`. -/
@[simp, grind =] theorem isCongruencePermutable_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : IsCongruencePermutable L M ↔ ∀ c d : L.Congruence M, c.Permutes d := Iff.rfl

/-- Every congruence-permutable `L`-structure is congruence-modular. -/
theorem IsCongruencePermutable.isCongruenceModular {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (h : IsCongruencePermutable L M) : IsCongruenceModular L M := by
  refine ⟨fun {α} β {γ} hαγ x z ⟨hsup, hxzγ⟩ ↦ ?_⟩
  obtain ⟨y, hxyα, hyzβ⟩ := (Congruence.permutes_iff_sup_eq_relComp.mp (h α β) x z).mp hsup
  exact (α ⊔ β ⊓ γ).trans (le_sup_left (a := α) hxyα)
    (le_sup_right (b := β ⊓ γ) ⟨hyzβ, γ.trans (γ.symm (hαγ hxyα)) hxzγ⟩)

private lemma relComp_swap_of_surjective {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {φ : M →[L] N} (hφ : Function.Surjective φ)
    (hM : IsCongruencePermutable L M) {c d : L.Congruence N} {u w : N} (h : c.relComp d u w) :
    d.relComp c u w := by
  rcases h with ⟨v, huv, hvw⟩
  obtain ⟨x, rfl⟩ := hφ u; obtain ⟨y, rfl⟩ := hφ v; obtain ⟨z, rfl⟩ := hφ w
  obtain ⟨y', hxy', hy'z⟩ :=
    (Congruence.permutes_iff.mp (hM (c.comap φ) (d.comap φ)) x z).mp
      ⟨y, (Congruence.comap_rel φ c).mpr huv, (Congruence.comap_rel φ d).mpr hvw⟩
  exact ⟨φ y', (Congruence.comap_rel φ d).mp hxy', (Congruence.comap_rel φ c).mp hy'z⟩

/-- Congruence permutability descends along surjective `L`-homomorphisms. -/
theorem IsCongruencePermutable.of_surjective {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {φ : M →[L] N} (hφ : Function.Surjective φ)
    (hM : IsCongruencePermutable L M) : IsCongruencePermutable L N :=
  fun c d ↦ Congruence.permutes_iff (c := c) (d := d) |>.mpr fun _ _ ↦
    ⟨relComp_swap_of_surjective hφ hM, relComp_swap_of_surjective hφ hM⟩

/-- Congruence permutability is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem Equiv.isCongruencePermutable_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsCongruencePermutable L M ↔ IsCongruencePermutable L N :=
  ⟨IsCongruencePermutable.of_surjective (φ := e.toHom) e.surjective,
   IsCongruencePermutable.of_surjective (φ := e.symm.toHom) e.symm.surjective⟩

/-- A class `K` of bundled `L`-structures is *congruence-permutable* if every `A ∈ K` is. -/
def IsCongruencePermutableClass {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, IsCongruencePermutable L A

/-- Definitional unfolding of `IsCongruencePermutableClass K`. -/
theorem isCongruencePermutableClass_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    IsCongruencePermutableClass K = ∀ A ∈ K, IsCongruencePermutable L A := rfl

/-- Pointwise characterization of `IsCongruencePermutableClass K` across members `A ∈ K`. -/
@[simp, grind =] theorem isCongruencePermutableClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    IsCongruencePermutableClass K ↔ ∀ A ∈ K, IsCongruencePermutable L A := Iff.rfl

/-- Every congruence-permutable class of `L`-structures is congruence-modular. -/
theorem IsCongruencePermutableClass.isCongruenceModularClass {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsCongruencePermutableClass K) :
    IsCongruenceModularClass K := fun A hA ↦ (hK A hA).isCongruenceModular

/-- An `L`-structure `M` is *arithmetical* if it is both congruence-permutable and
congruence-distributive. -/
def IsArithmetical (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  IsCongruencePermutable L M ∧ IsCongruenceDistributive L M

/-- Definitional unfolding of `IsArithmetical L M`. -/
theorem isArithmetical_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsArithmetical L M = (IsCongruencePermutable L M ∧ IsCongruenceDistributive L M) := rfl

/-- Conjunction characterization of `IsArithmetical L M`. -/
@[simp, grind =] theorem isArithmetical_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsArithmetical L M ↔ IsCongruencePermutable L M ∧ IsCongruenceDistributive L M := Iff.rfl

/-- Extract congruence permutability from `IsArithmetical L M`. -/
theorem IsArithmetical.isCongruencePermutable {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (h : IsArithmetical L M) : IsCongruencePermutable L M := h.1

/-- Extract congruence distributivity from `IsArithmetical L M`. -/
theorem IsArithmetical.isCongruenceDistributive {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (h : IsArithmetical L M) : IsCongruenceDistributive L M := h.2

/-- Arithmeticity descends along surjective `L`-homomorphisms. -/
theorem IsArithmetical.of_surjective {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {φ : M →[L] N} (hφ : Function.Surjective φ)
    (hM : IsArithmetical L M) : IsArithmetical L N := ⟨hM.1.of_surjective hφ, hM.2.of_surjective hφ⟩

/-- Arithmeticity is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem Equiv.isArithmetical_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : IsArithmetical L M ↔ IsArithmetical L N :=
  ⟨IsArithmetical.of_surjective (φ := e.toHom) e.surjective,
   IsArithmetical.of_surjective (φ := e.symm.toHom) e.symm.surjective⟩

/-- A class `K` of bundled `L`-structures is *arithmetical* if every `A ∈ K` is arithmetical. -/
def IsArithmeticalClass {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, IsArithmetical L A

/-- Definitional unfolding of `IsArithmeticalClass K`. -/
theorem isArithmeticalClass_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    IsArithmeticalClass K = ∀ A ∈ K, IsArithmetical L A := rfl

/-- Pointwise characterization of `IsArithmeticalClass K` across members `A ∈ K`. -/
@[simp, grind =] theorem isArithmeticalClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} : IsArithmeticalClass K ↔ ∀ A ∈ K, IsArithmetical L A :=
  Iff.rfl

/-- Class-level splitting: `IsArithmeticalClass K` holds iff `K` is both congruence-permutable and
congruence-distributive. -/
theorem isArithmeticalClass_iff_permutable_and_distributive {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    IsArithmeticalClass K ↔ IsCongruencePermutableClass K ∧ IsCongruenceDistributiveClass K :=
  ⟨fun h ↦ ⟨fun A hA ↦ (h A hA).1, fun A hA ↦ (h A hA).2⟩,
   fun ⟨hp, hd⟩ A hA ↦ ⟨hp A hA, hd A hA⟩⟩

/-- Extract `IsCongruencePermutableClass K` from `IsArithmeticalClass K`. -/
theorem IsArithmeticalClass.isCongruencePermutableClass {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsArithmeticalClass K) :
    IsCongruencePermutableClass K := fun A hA ↦ (hK A hA).1

/-- Extract `IsCongruenceDistributiveClass K` from `IsArithmeticalClass K`. -/
theorem IsArithmeticalClass.isCongruenceDistributiveClass {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsArithmeticalClass K) :
    IsCongruenceDistributiveClass K := fun A hA ↦ (hK A hA).2
end PermutableAndArithmetical

/-! ### Equational Persistence and Free-Algebra Principal Congruence Helpers -/

section TermHelpers
private lemma satisfiesEquation_relabel_two_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (t : L.Term (Fin 3)) (τ : Fin 3 → Fin 2) (r : Fin 2) :
    SatisfiesEquation M (t.relabel τ) (Term.var r) ↔
      ∀ x y : M, t.realize (![x, y] ∘ τ) = ![x, y] r := by
  have ht2 : ∀ v : Fin 2 → M, ![v 0, v 1] = v := fun v ↦ funext fun j ↦ by fin_cases j <;> rfl
  refine ⟨fun h x y ↦ ?_, fun h ↦ satisfiesEquation_iff.mpr fun v ↦ ?_⟩
  · have h₀ := satisfiesEquation_iff.mp h ![x, y]
    rwa [Term.realize_relabel, Term.realize_var] at h₀
  · rw [Term.realize_relabel, Term.realize_var, ← ht2 v]; exact h (v 0) (v 1)

private lemma forall_finEqs_of_mem_classHSP {L : Language.{u, v}} {E : Set L.FinEquation}
    {K : Set (Bundled.{w} L.Structure)} (hK : ∀ A ∈ K, ∀ e ∈ E, SatisfiesEquation A e.2.1 e.2.2)
    {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K) :
    ∀ e ∈ E, SatisfiesEquation B e.2.1 e.2.2 := fun e he ↦
  mem_modelsFinEquations_iff.mp (classHSP_subset_modelsFinEquations_finEquationalTheory K hB)
    e (mem_finEquationalTheory_iff.mpr fun A hA ↦ hK A hA e he)

private lemma comp_001 {M : Type w} (x y : M) :
    (![x, y] ∘ (![0, 0, 1] : Fin 3 → Fin 2)) = ![x, x, y] := funext fun j ↦ by fin_cases j <;> rfl

private lemma comp_011 {M : Type w} (x y : M) :
    (![x, y] ∘ (![0, 1, 1] : Fin 3 → Fin 2)) = ![x, y, y] := funext fun j ↦ by fin_cases j <;> rfl

private lemma comp_010 {M : Type w} (x y : M) :
    (![x, y] ∘ (![0, 1, 0] : Fin 3 → Fin 2)) = ![x, y, x] := funext fun j ↦ by fin_cases j <;> rfl

private lemma comp_100 {M : Type w} (x y : M) :
    (![x, y] ∘ (![1, 0, 0] : Fin 3 → Fin 2)) = ![y, x, x] := funext fun j ↦ by fin_cases j <;> rfl

private lemma comp_110 {M : Type w} (x y : M) :
    (![x, y] ∘ (![1, 1, 0] : Fin 3 → Fin 2)) = ![y, y, x] := funext fun j ↦ by fin_cases j <;> rfl

private lemma eval_of_principal_freeAlgebra {L : Language.{u, v}}
    {K : Set (Bundled.{max u w} L.Structure)} {t₀ : L.Term (ULift.{max u w} (Fin 3))}
    {i j r : Fin 3}
    (hrel : Congruence.principal (L := L)
      (FreeAlgebra.iot K (ULift.{max u w} (Fin 3)) (ULift.up i))
      (FreeAlgebra.iot K (ULift.{max u w} (Fin 3)) (ULift.up j))
      (FreeAlgebra.quotMk K (ULift.{max u w} (Fin 3)) t₀)
      (FreeAlgebra.iot K (ULift.{max u w} (Fin 3)) (ULift.up r)))
    {A : Bundled.{max u w} L.Structure} (hA : A ∈ K) {ν : Fin 3 → A} (hν : ν i = ν j) :
    (t₀.relabel ULift.down).realize ν = ν r := by
  let φ : FreeAlgebra K (ULift.{max u w} (Fin 3)) →[L] A :=
    FreeAlgebra.lift (fun _ _ ht ↦ equationalCongruence_rel.mp ht A hA) (ν ∘ ULift.down)
  have hker : Congruence.principal (L := L)
      (FreeAlgebra.iot K (ULift.{max u w} (Fin 3)) (ULift.up i))
      (FreeAlgebra.iot K (ULift.{max u w} (Fin 3)) (ULift.up j)) ≤ Congruence.ker φ :=
    Congruence.principal_le_iff.mpr <| (Congruence.ker_rel φ).mpr <| by
      simp only [φ, FreeAlgebra.lift_iot, Function.comp_apply, hν]
  simpa only [φ, FreeAlgebra.lift_quotMk, FreeAlgebra.lift_iot, Term.realize_relabel,
    Function.comp_apply] using (Congruence.ker_rel φ).mp (hker hrel)
end TermHelpers

/-! ### Mal'cev Terms and Mal'cev's Congruence Permutability Theorem -/

section MaltsevTerms
/-- A ternary term `p : L.Term (Fin 3)` is a *Mal'cev term* on `M` if `p(x, x, y) = y` and
`p(x, y, y) = x` for all `x, y : M`. -/
def IsMaltsevTermOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (p : L.Term (Fin 3)) : Prop :=
  ∀ x y : M, p.realize ![x, x, y] = y ∧ p.realize ![x, y, y] = x

/-- Definitional unfolding of `IsMaltsevTermOn L M p`. -/
theorem isMaltsevTermOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (p : L.Term (Fin 3)) :
    IsMaltsevTermOn L M p = ∀ x y : M, p.realize ![x, x, y] = y ∧ p.realize ![x, y, y] = x := rfl

/-- Equational characterization of `IsMaltsevTermOn L M p`. -/
@[simp, grind =] theorem isMaltsevTermOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {p : L.Term (Fin 3)} :
    IsMaltsevTermOn L M p ↔ ∀ x y : M, p.realize ![x, x, y] = y ∧ p.realize ![x, y, y] = x :=
  Iff.rfl

/-- `p : L.Term (Fin 3)` is a *Mal'cev term* across `K` if `IsMaltsevTermOn L A p` holds for every
`A ∈ K`. -/
def IsMaltsevTerm {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (p : L.Term (Fin 3)) : Prop := ∀ A ∈ K, IsMaltsevTermOn L A p

/-- Definitional unfolding of `IsMaltsevTerm K p`. -/
theorem isMaltsevTerm_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (p : L.Term (Fin 3)) : IsMaltsevTerm K p = ∀ A ∈ K, IsMaltsevTermOn L A p := rfl

/-- Pointwise characterization of `IsMaltsevTerm K p` across members `A ∈ K`. -/
@[simp, grind =] theorem isMaltsevTerm_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {p : L.Term (Fin 3)} :
    IsMaltsevTerm K p ↔ ∀ A ∈ K, IsMaltsevTermOn L A p := Iff.rfl

private def maltsevFinEqs {L : Language.{u, v}} (p : L.Term (Fin 3)) : Set L.FinEquation :=
  {⟨2, p.relabel ![0, 0, 1], Term.var 1⟩, ⟨2, p.relabel ![0, 1, 1], Term.var 0⟩}

private lemma isMaltsevTermOn_iff_finEqs {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {p : L.Term (Fin 3)} :
    IsMaltsevTermOn L M p ↔ ∀ e ∈ maltsevFinEqs p, SatisfiesEquation M e.2.1 e.2.2 := by
  refine ⟨fun hp e he ↦ ?_, fun h x y ↦ ⟨?_, ?_⟩⟩
  · rcases he with rfl | rfl
    · exact (satisfiesEquation_relabel_two_iff p ![0, 0, 1] 1).mpr fun x y ↦ by
        rw [comp_001]; exact (hp x y).1
    · exact (satisfiesEquation_relabel_two_iff p ![0, 1, 1] 0).mpr fun x y ↦ by
        rw [comp_011]; exact (hp x y).2
  · have h₁ := (satisfiesEquation_relabel_two_iff p ![0, 0, 1] 1).mp (h _ (.inl rfl)) x y
    rwa [comp_001] at h₁
  · have h₂ := (satisfiesEquation_relabel_two_iff p ![0, 1, 1] 0).mp (h _ (.inr rfl)) x y
    rwa [comp_011] at h₂

namespace IsMaltsevTermOn
/-- Indexed direct products preserve `IsMaltsevTermOn` coordinatewise. -/
theorem pi {L : Language.{u, v}} {ι : Type*} {M : ι → Type w} [∀ i, L.Structure (M i)]
    {p : L.Term (Fin 3)} (h : ∀ j, IsMaltsevTermOn L (M j) p) :
    IsMaltsevTermOn L (∀ j, M j) p :=
  isMaltsevTermOn_iff_finEqs.mpr fun e he ↦
    SatisfiesEquation.pi fun j ↦ isMaltsevTermOn_iff_finEqs.mp (h j) e he
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {p : L.Term (Fin 3)}
/-- `IsMaltsevTermOn` pushes forward along surjective `L`-homomorphisms. -/
theorem of_surjective {N : Type w'} [L.Structure N] {φ : M →[L] N} (hφ : Function.Surjective φ)
    (hp : IsMaltsevTermOn L M p) : IsMaltsevTermOn L N p :=
  isMaltsevTermOn_iff_finEqs.mpr fun e he ↦
    (isMaltsevTermOn_iff_finEqs.mp hp e he).of_surjective φ hφ

/-- `IsMaltsevTermOn` restricts from `M` to any `L`-substructure `S : L.Substructure M`. -/
theorem restrictSubstructure {S : L.Substructure M} (hp : IsMaltsevTermOn L M p) :
    IsMaltsevTermOn L S p :=
  isMaltsevTermOn_iff_finEqs.mpr fun e he ↦
    S.subtype.satisfiesEquation (isMaltsevTermOn_iff_finEqs.mp hp e he)

/-- Binary direct products preserve `IsMaltsevTermOn`. -/
theorem prod {N : Type w'} [L.Structure N] (hM : IsMaltsevTermOn L M p)
    (hN : IsMaltsevTermOn L N p) : IsMaltsevTermOn L (M × N) p :=
  isMaltsevTermOn_iff_finEqs.mpr fun e he ↦
    (isMaltsevTermOn_iff_finEqs.mp hM e he).prod (isMaltsevTermOn_iff_finEqs.mp hN e he)

private lemma relComp_swap (hp : IsMaltsevTermOn L M p) {c d : L.Congruence M} {x z : M}
    (h : c.relComp d x z) : d.relComp c x z := by
  rcases h with ⟨y, hxy, hyz⟩
  refine ⟨p.realize ![x, y, z], ?_, ?_⟩
  · have hd := d.realize_term_equiv p (v₁ := ![x, z, z]) (v₂ := ![x, y, z]) fun j ↦ by
      fin_cases j; exacts [d.refl x, d.symm hyz, d.refl z]
    rwa [(hp x z).2] at hd
  · have hc := c.realize_term_equiv p (v₁ := ![x, y, z]) (v₂ := ![x, x, z]) fun j ↦ by
      fin_cases j; exacts [c.refl x, c.symm hxy, c.refl z]
    rwa [(hp x z).1] at hc

/-- Every `L`-structure `M` admitting a Mal'cev term `p` is congruence-permutable. -/
theorem isCongruencePermutable (hp : IsMaltsevTermOn L M p) : IsCongruencePermutable L M :=
  fun c d ↦ Congruence.permutes_iff (c := c) (d := d) |>.mpr fun _ _ ↦
    ⟨hp.relComp_swap, hp.relComp_swap⟩
end IsMaltsevTermOn

/-- `IsMaltsevTermOn` is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem Equiv.isMaltsevTermOn_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {p : L.Term (Fin 3)} :
    IsMaltsevTermOn L M p ↔ IsMaltsevTermOn L N p :=
  ⟨IsMaltsevTermOn.of_surjective (φ := e.toHom) e.surjective,
   IsMaltsevTermOn.of_surjective (φ := e.symm.toHom) e.symm.surjective⟩

/-- Every Mal'cev term for `K` persists equationally across `classHSP K`. -/
theorem IsMaltsevTerm.isMaltsevTermOn_of_mem_classHSP {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {p : L.Term (Fin 3)} (hp : IsMaltsevTerm K p)
    {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K) : IsMaltsevTermOn L B p :=
  isMaltsevTermOn_iff_finEqs.mpr
    (forall_finEqs_of_mem_classHSP (fun A hA ↦ isMaltsevTermOn_iff_finEqs.mp (hp A hA)) hB)

/-- **Mal'cev's Congruence Permutability Theorem**: over an algebraic language `L`, `classHSP K` is
congruence-permutable if and only if `K` admits a Mal'cev term `p : L.Term (Fin 3)`. -/
theorem isCongruencePermutableClass_classHSP_iff {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) :
    IsCongruencePermutableClass (classHSP K) ↔ ∃ p : L.Term (Fin 3), IsMaltsevTerm K p := by
  refine ⟨fun hperm ↦ ?_,
    fun ⟨p, hp⟩ B hB ↦ (hp.isMaltsevTermOn_of_mem_classHSP hB).isCongruencePermutable⟩
  let V3 := ULift.{max u w} (Fin 3)
  have hF : IsCongruencePermutable L (FreeAlgebra K V3) :=
    hperm (Bundled.of (FreeAlgebra K V3)) (freeAlgebra_mem_classHSP K V3)
  let g : Fin 3 → FreeAlgebra K V3 := fun i ↦ FreeAlgebra.iot K V3 (ULift.up i)
  let α := Congruence.principal (L := L) (g 0) (g 1)
  let β := Congruence.principal (L := L) (g 1) (g 2)
  obtain ⟨w, hβw, hαw⟩ := (Congruence.permutes_iff.mp (hF α β) (g 0) (g 2)).mp
    ⟨g 1, Congruence.self_principal (g 0) (g 1), Congruence.self_principal (g 1) (g 2)⟩
  obtain ⟨p₀, hp₀⟩ := FreeAlgebra.quotMk_surjective K V3 w
  refine ⟨p₀.relabel ULift.down, fun A hA x y ↦ ⟨?_, ?_⟩⟩
  · exact eval_of_principal_freeAlgebra (i := 0) (j := 1) (r := 2) (hp₀.symm ▸ hαw) hA
      (ν := ![x, x, y]) rfl
  · exact eval_of_principal_freeAlgebra (i := 1) (j := 2) (r := 0) (hp₀.symm ▸ β.symm hβw) hA
      (ν := ![x, y, y]) rfl

/-- Mal'cev's congruence permutability characterization specialized to an equational variety `V`. -/
theorem IsEquationalVariety.isCongruencePermutableClass_iff {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    IsCongruencePermutableClass V ↔ ∃ p : L.Term (Fin 3), IsMaltsevTerm V p := by
  conv_lhs => rw [isEquationalVariety_iff_eq_classHSP.mp hV]
  exact isCongruencePermutableClass_classHSP_iff V
end MaltsevTerms

/-! ### Majority Terms, Pixley Terms, Term Bridges, and Pixley's Arithmetical Variety Theorem -/

section MajorityAndPixley
/-- A ternary term `m : L.Term (Fin 3)` is a *majority term* on `M` if `m(x, x, y) = x`,
`m(x, y, x) = x`, and `m(y, x, x) = x` for all `x, y : M`. -/
def IsMajorityTermOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m : L.Term (Fin 3)) : Prop :=
  ∀ x y : M, m.realize ![x, x, y] = x ∧ m.realize ![x, y, x] = x ∧ m.realize ![y, x, x] = x

/-- Definitional unfolding of `IsMajorityTermOn L M m`. -/
theorem isMajorityTermOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m : L.Term (Fin 3)) : IsMajorityTermOn L M m = ∀ x y : M,
      m.realize ![x, x, y] = x ∧ m.realize ![x, y, x] = x ∧ m.realize ![y, x, x] = x := rfl

/-- Equational characterization of `IsMajorityTermOn L M m`. -/
@[simp, grind =] theorem isMajorityTermOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {m : L.Term (Fin 3)} : IsMajorityTermOn L M m ↔ ∀ x y : M,
      m.realize ![x, x, y] = x ∧ m.realize ![x, y, x] = x ∧ m.realize ![y, x, x] = x := Iff.rfl

/-- `m : L.Term (Fin 3)` is a *majority term* across `K` if `IsMajorityTermOn L A m` holds for
every `A ∈ K`. -/
def IsMajorityTerm {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (m : L.Term (Fin 3)) : Prop := ∀ A ∈ K, IsMajorityTermOn L A m

/-- Definitional unfolding of `IsMajorityTerm K m`. -/
theorem isMajorityTerm_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (m : L.Term (Fin 3)) : IsMajorityTerm K m = ∀ A ∈ K, IsMajorityTermOn L A m := rfl

/-- Pointwise characterization of `IsMajorityTerm K m` across members `A ∈ K`. -/
@[simp, grind =] theorem isMajorityTerm_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {m : L.Term (Fin 3)} :
    IsMajorityTerm K m ↔ ∀ A ∈ K, IsMajorityTermOn L A m := Iff.rfl

private def majorityFinEqs {L : Language.{u, v}} (m : L.Term (Fin 3)) : Set L.FinEquation :=
  {⟨2, m.relabel ![0, 0, 1], Term.var 0⟩, ⟨2, m.relabel ![0, 1, 0], Term.var 0⟩,
   ⟨2, m.relabel ![1, 0, 0], Term.var 0⟩}

private lemma isMajorityTermOn_iff_finEqs {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {m : L.Term (Fin 3)} :
    IsMajorityTermOn L M m ↔ ∀ e ∈ majorityFinEqs m, SatisfiesEquation M e.2.1 e.2.2 := by
  refine ⟨fun hm e he ↦ ?_, fun h x y ↦ ⟨?_, ?_, ?_⟩⟩
  · rcases he with rfl | rfl | rfl
    · exact (satisfiesEquation_relabel_two_iff m ![0, 0, 1] 0).mpr fun x y ↦ by
        rw [comp_001]; exact (hm x y).1
    · exact (satisfiesEquation_relabel_two_iff m ![0, 1, 0] 0).mpr fun x y ↦ by
        rw [comp_010]; exact (hm x y).2.1
    · exact (satisfiesEquation_relabel_two_iff m ![1, 0, 0] 0).mpr fun x y ↦ by
        rw [comp_100]; exact (hm x y).2.2
  · have h₁ := (satisfiesEquation_relabel_two_iff m ![0, 0, 1] 0).mp (h _ (.inl rfl)) x y
    rwa [comp_001] at h₁
  · have h₂ := (satisfiesEquation_relabel_two_iff m ![0, 1, 0] 0).mp (h _ (.inr (.inl rfl))) x y
    rwa [comp_010] at h₂
  · have h₃ := (satisfiesEquation_relabel_two_iff m ![1, 0, 0] 0).mp (h _ (.inr (.inr rfl))) x y
    rwa [comp_100] at h₃

/-- Length-`2` Jónsson term sequence `(x₀, m(x₀, x₁, x₂), x₂)` induced by a majority term `m`. -/
def jonssonTermsOfMajority {L : Language.{u, v}} (m : L.Term (Fin 3)) : Fin 3 → L.Term (Fin 3)
  | 0 => Term.var 0
  | 1 => m
  | 2 => Term.var 2

@[simp, grind =] theorem jonssonTermsOfMajority_zero {L : Language.{u, v}} (m : L.Term (Fin 3)) :
    jonssonTermsOfMajority m 0 = Term.var 0 := rfl

@[simp, grind =] theorem jonssonTermsOfMajority_one {L : Language.{u, v}} (m : L.Term (Fin 3)) :
    jonssonTermsOfMajority m 1 = m := rfl

@[simp, grind =] theorem jonssonTermsOfMajority_two {L : Language.{u, v}} (m : L.Term (Fin 3)) :
    jonssonTermsOfMajority m 2 = Term.var 2 := rfl

namespace IsMajorityTermOn
/-- Indexed direct products preserve `IsMajorityTermOn` coordinatewise. -/
theorem pi {L : Language.{u, v}} {ι : Type*} {M : ι → Type w} [∀ i, L.Structure (M i)]
    {m : L.Term (Fin 3)} (h : ∀ j, IsMajorityTermOn L (M j) m) :
    IsMajorityTermOn L (∀ j, M j) m :=
  isMajorityTermOn_iff_finEqs.mpr fun e he ↦
    SatisfiesEquation.pi fun j ↦ isMajorityTermOn_iff_finEqs.mp (h j) e he
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {m : L.Term (Fin 3)}
/-- `IsMajorityTermOn` pushes forward along surjective `L`-homomorphisms. -/
theorem of_surjective {N : Type w'} [L.Structure N] {φ : M →[L] N} (hφ : Function.Surjective φ)
    (hm : IsMajorityTermOn L M m) : IsMajorityTermOn L N m :=
  isMajorityTermOn_iff_finEqs.mpr fun e he ↦
    (isMajorityTermOn_iff_finEqs.mp hm e he).of_surjective φ hφ

/-- `IsMajorityTermOn` restricts from `M` to any `L`-substructure `S : L.Substructure M`. -/
theorem restrictSubstructure {S : L.Substructure M} (hm : IsMajorityTermOn L M m) :
    IsMajorityTermOn L S m :=
  isMajorityTermOn_iff_finEqs.mpr fun e he ↦
    S.subtype.satisfiesEquation (isMajorityTermOn_iff_finEqs.mp hm e he)

/-- Binary direct products preserve `IsMajorityTermOn`. -/
theorem prod {N : Type w'} [L.Structure N] (hM : IsMajorityTermOn L M m)
    (hN : IsMajorityTermOn L N m) : IsMajorityTermOn L (M × N) m :=
  isMajorityTermOn_iff_finEqs.mpr fun e he ↦
    (isMajorityTermOn_iff_finEqs.mp hM e he).prod (isMajorityTermOn_iff_finEqs.mp hN e he)

/-- Every majority term `m` on `M` induces the length-`2` Jónsson sequence
`jonssonTermsOfMajority m`. -/
theorem isJonssonTermSeqOn (hm : IsMajorityTermOn L M m) :
    IsJonssonTermSeqOn L M (jonssonTermsOfMajority m) := by
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun i x y ↦ ?_, fun i hi x z ↦ ?_, fun i hi x z ↦ ?_⟩
  · fin_cases i; exacts [rfl, (hm x y).2.1, rfl]
  · fin_cases i; exacts [((hm x z).1).symm, (Nat.not_even_one hi).elim]
  · fin_cases i; exacts [(Nat.not_odd_zero hi).elim, (hm z x).2.2]

/-- Every `L`-structure `M` admitting a majority term `m` is congruence-distributive. -/
theorem isCongruenceDistributive (hm : IsMajorityTermOn L M m) : IsCongruenceDistributive L M :=
  hm.isJonssonTermSeqOn.isCongruenceDistributive
end IsMajorityTermOn

/-- `IsMajorityTermOn` is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem Equiv.isMajorityTermOn_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {m : L.Term (Fin 3)} :
    IsMajorityTermOn L M m ↔ IsMajorityTermOn L N m :=
  ⟨IsMajorityTermOn.of_surjective (φ := e.toHom) e.surjective,
   IsMajorityTermOn.of_surjective (φ := e.symm.toHom) e.symm.surjective⟩

/-- Every majority term for `K` persists equationally across `classHSP K`. -/
theorem IsMajorityTerm.isMajorityTermOn_of_mem_classHSP {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {m : L.Term (Fin 3)} (hm : IsMajorityTerm K m)
    {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K) : IsMajorityTermOn L B m :=
  isMajorityTermOn_iff_finEqs.mpr
    (forall_finEqs_of_mem_classHSP (fun A hA ↦ isMajorityTermOn_iff_finEqs.mp (hm A hA)) hB)

/-- Every majority term across `K` induces the length-`2` Jónsson term sequence across `K`. -/
theorem IsMajorityTerm.isJonssonTermSeq {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)}
    {m : L.Term (Fin 3)} (hm : IsMajorityTerm K m) :
    IsJonssonTermSeq K (jonssonTermsOfMajority m) := fun A hA ↦ (hm A hA).isJonssonTermSeqOn

/-- A ternary term `t : L.Term (Fin 3)` is a *Pixley term* on `M` if `t(x, y, y) = x`,
`t(x, y, x) = x`, and `t(y, y, x) = x` for all `x, y : M`. -/
def IsPixleyTermOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (t : L.Term (Fin 3)) : Prop :=
  ∀ x y : M, t.realize ![x, y, y] = x ∧ t.realize ![x, y, x] = x ∧ t.realize ![y, y, x] = x

/-- Definitional unfolding of `IsPixleyTermOn L M t`. -/
theorem isPixleyTermOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (t : L.Term (Fin 3)) : IsPixleyTermOn L M t = ∀ x y : M,
      t.realize ![x, y, y] = x ∧ t.realize ![x, y, x] = x ∧ t.realize ![y, y, x] = x := rfl

/-- Equational characterization of `IsPixleyTermOn L M t`. -/
@[simp, grind =] theorem isPixleyTermOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {t : L.Term (Fin 3)} : IsPixleyTermOn L M t ↔ ∀ x y : M,
      t.realize ![x, y, y] = x ∧ t.realize ![x, y, x] = x ∧ t.realize ![y, y, x] = x := Iff.rfl

/-- `t : L.Term (Fin 3)` is a *Pixley term* across `K` if `IsPixleyTermOn L A t` holds for every
`A ∈ K`. -/
def IsPixleyTerm {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (t : L.Term (Fin 3)) : Prop := ∀ A ∈ K, IsPixleyTermOn L A t

/-- Definitional unfolding of `IsPixleyTerm K t`. -/
theorem isPixleyTerm_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (t : L.Term (Fin 3)) : IsPixleyTerm K t = ∀ A ∈ K, IsPixleyTermOn L A t := rfl

/-- Pointwise characterization of `IsPixleyTerm K t` across members `A ∈ K`. -/
@[simp, grind =] theorem isPixleyTerm_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {t : L.Term (Fin 3)} :
    IsPixleyTerm K t ↔ ∀ A ∈ K, IsPixleyTermOn L A t := Iff.rfl

private def pixleyFinEqs {L : Language.{u, v}} (t : L.Term (Fin 3)) : Set L.FinEquation :=
  {⟨2, t.relabel ![0, 1, 1], Term.var 0⟩, ⟨2, t.relabel ![0, 1, 0], Term.var 0⟩,
   ⟨2, t.relabel ![1, 1, 0], Term.var 0⟩}

private lemma isPixleyTermOn_iff_finEqs {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {t : L.Term (Fin 3)} :
    IsPixleyTermOn L M t ↔ ∀ e ∈ pixleyFinEqs t, SatisfiesEquation M e.2.1 e.2.2 := by
  refine ⟨fun ht e he ↦ ?_, fun h x y ↦ ⟨?_, ?_, ?_⟩⟩
  · rcases he with rfl | rfl | rfl
    · exact (satisfiesEquation_relabel_two_iff t ![0, 1, 1] 0).mpr fun x y ↦ by
        rw [comp_011]; exact (ht x y).1
    · exact (satisfiesEquation_relabel_two_iff t ![0, 1, 0] 0).mpr fun x y ↦ by
        rw [comp_010]; exact (ht x y).2.1
    · exact (satisfiesEquation_relabel_two_iff t ![1, 1, 0] 0).mpr fun x y ↦ by
        rw [comp_110]; exact (ht x y).2.2
  · have h₁ := (satisfiesEquation_relabel_two_iff t ![0, 1, 1] 0).mp (h _ (.inl rfl)) x y
    rwa [comp_011] at h₁
  · have h₂ := (satisfiesEquation_relabel_two_iff t ![0, 1, 0] 0).mp (h _ (.inr (.inl rfl))) x y
    rwa [comp_010] at h₂
  · have h₃ := (satisfiesEquation_relabel_two_iff t ![1, 1, 0] 0).mp (h _ (.inr (.inr rfl))) x y
    rwa [comp_110] at h₃

/-- Derived majority term `t(x₀, t(x₀, x₁, x₂), x₂)` constructed from a Pixley term `t`. -/
def majorityTermOfPixley {L : Language.{u, v}} (t : L.Term (Fin 3)) : L.Term (Fin 3) :=
  t.subst ![Term.var 0, t, Term.var 2]

/-- Definitional unfolding of `majorityTermOfPixley t`. -/
theorem majorityTermOfPixley_def {L : Language.{u, v}} (t : L.Term (Fin 3)) :
    majorityTermOfPixley t = t.subst ![Term.var 0, t, Term.var 2] := rfl

@[simp, grind =] theorem realize_majorityTermOfPixley {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (t : L.Term (Fin 3)) (v : Fin 3 → M) :
    (majorityTermOfPixley t).realize v = t.realize ![v 0, t.realize v, v 2] := by
  rw [majorityTermOfPixley_def, Term.realize_subst]; congr 1; funext j; fin_cases j <;> rfl

/-- Derived Pixley term `m(x₀, p(x₀, x₁, x₂), x₂)` constructed from a Mal'cev term `p` and a
majority term `m`. -/
def pixleyTermOfMaltsevMajority {L : Language.{u, v}} (p m : L.Term (Fin 3)) : L.Term (Fin 3) :=
  m.subst ![Term.var 0, p, Term.var 2]

/-- Definitional unfolding of `pixleyTermOfMaltsevMajority p m`. -/
theorem pixleyTermOfMaltsevMajority_def {L : Language.{u, v}} (p m : L.Term (Fin 3)) :
    pixleyTermOfMaltsevMajority p m = m.subst ![Term.var 0, p, Term.var 2] := rfl

@[simp, grind =] theorem realize_pixleyTermOfMaltsevMajority {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (p m : L.Term (Fin 3)) (v : Fin 3 → M) :
    (pixleyTermOfMaltsevMajority p m).realize v = m.realize ![v 0, p.realize v, v 2] := by
  rw [pixleyTermOfMaltsevMajority_def, Term.realize_subst]; congr 1; funext j; fin_cases j <;> rfl

namespace IsPixleyTermOn
/-- Indexed direct products preserve `IsPixleyTermOn` coordinatewise. -/
theorem pi {L : Language.{u, v}} {ι : Type*} {M : ι → Type w} [∀ i, L.Structure (M i)]
    {t : L.Term (Fin 3)} (h : ∀ j, IsPixleyTermOn L (M j) t) :
    IsPixleyTermOn L (∀ j, M j) t :=
  isPixleyTermOn_iff_finEqs.mpr fun e he ↦
    SatisfiesEquation.pi fun j ↦ isPixleyTermOn_iff_finEqs.mp (h j) e he
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {t : L.Term (Fin 3)}
/-- `IsPixleyTermOn` pushes forward along surjective `L`-homomorphisms. -/
theorem of_surjective {N : Type w'} [L.Structure N] {φ : M →[L] N} (hφ : Function.Surjective φ)
    (ht : IsPixleyTermOn L M t) : IsPixleyTermOn L N t :=
  isPixleyTermOn_iff_finEqs.mpr fun e he ↦
    (isPixleyTermOn_iff_finEqs.mp ht e he).of_surjective φ hφ

/-- `IsPixleyTermOn` restricts from `M` to any `L`-substructure `S : L.Substructure M`. -/
theorem restrictSubstructure {S : L.Substructure M} (ht : IsPixleyTermOn L M t) :
    IsPixleyTermOn L S t :=
  isPixleyTermOn_iff_finEqs.mpr fun e he ↦
    S.subtype.satisfiesEquation (isPixleyTermOn_iff_finEqs.mp ht e he)

/-- Binary direct products preserve `IsPixleyTermOn`. -/
theorem prod {N : Type w'} [L.Structure N] (hM : IsPixleyTermOn L M t)
    (hN : IsPixleyTermOn L N t) : IsPixleyTermOn L (M × N) t :=
  isPixleyTermOn_iff_finEqs.mpr fun e he ↦
    (isPixleyTermOn_iff_finEqs.mp hM e he).prod (isPixleyTermOn_iff_finEqs.mp hN e he)

/-- Every Pixley term `t` on `M` is also a Mal'cev term on `M`. -/
theorem isMaltsevTermOn (ht : IsPixleyTermOn L M t) : IsMaltsevTermOn L M t :=
  fun x y ↦ ⟨(ht y x).2.2, (ht x y).1⟩

/-- For any Pixley term `t` on `M`, `majorityTermOfPixley t` is a majority term on `M`. -/
theorem isMajorityTermOn_majorityTermOfPixley (ht : IsPixleyTermOn L M t) :
    IsMajorityTermOn L M (majorityTermOfPixley t) := fun x y ↦ by
  simp only [realize_majorityTermOfPixley, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨by rw [(ht y x).2.2, (ht x y).1], (ht x _).2.1, by rw [(ht y x).1, (ht x y).2.2]⟩

/-- Every `L`-structure `M` admitting a Pixley term `t` is arithmetical. -/
theorem isArithmetical (ht : IsPixleyTermOn L M t) : IsArithmetical L M :=
  ⟨ht.isMaltsevTermOn.isCongruencePermutable,
   ht.isMajorityTermOn_majorityTermOfPixley.isCongruenceDistributive⟩
end IsPixleyTermOn

/-- `IsPixleyTermOn` is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem Equiv.isPixleyTermOn_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {t : L.Term (Fin 3)} :
    IsPixleyTermOn L M t ↔ IsPixleyTermOn L N t :=
  ⟨IsPixleyTermOn.of_surjective (φ := e.toHom) e.surjective,
   IsPixleyTermOn.of_surjective (φ := e.symm.toHom) e.symm.surjective⟩

/-- Every Pixley term for `K` persists equationally across `classHSP K`. -/
theorem IsPixleyTerm.isPixleyTermOn_of_mem_classHSP {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {t : L.Term (Fin 3)} (ht : IsPixleyTerm K t)
    {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K) : IsPixleyTermOn L B t :=
  isPixleyTermOn_iff_finEqs.mpr
    (forall_finEqs_of_mem_classHSP (fun A hA ↦ isPixleyTermOn_iff_finEqs.mp (ht A hA)) hB)

/-- Every Pixley term across `K` is a Mal'cev term across `K`. -/
theorem IsPixleyTerm.isMaltsevTerm {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)}
    {t : L.Term (Fin 3)} (ht : IsPixleyTerm K t) : IsMaltsevTerm K t :=
  fun A hA ↦ (ht A hA).isMaltsevTermOn

/-- Every Pixley term `t` across `K` yields the majority term `majorityTermOfPixley t` across
`K`. -/
theorem IsPixleyTerm.isMajorityTerm_majorityTermOfPixley {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {t : L.Term (Fin 3)} (ht : IsPixleyTerm K t) :
    IsMajorityTerm K (majorityTermOfPixley t) :=
  fun A hA ↦ (ht A hA).isMajorityTermOn_majorityTermOfPixley

/-- Combining a Mal'cev term `p` and a majority term `m` on `M` via
`pixleyTermOfMaltsevMajority p m` yields a Pixley term on `M`. -/
theorem isPixleyTermOn_pixleyTermOfMaltsevMajority {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {p m : L.Term (Fin 3)} (hp : IsMaltsevTermOn L M p)
    (hm : IsMajorityTermOn L M m) : IsPixleyTermOn L M (pixleyTermOfMaltsevMajority p m) :=
  fun x y ↦ by
    simp only [realize_pixleyTermOfMaltsevMajority, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact ⟨by rw [(hp x y).2, (hm x y).1], (hm x _).2.1, by rw [(hp y x).1, (hm x y).2.2]⟩

/-- Combining a Mal'cev term `p` and a majority term `m` across `K` yields the Pixley term
`pixleyTermOfMaltsevMajority p m` across `K`. -/
theorem isPixleyTerm_pixleyTermOfMaltsevMajority {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {p m : L.Term (Fin 3)} (hp : IsMaltsevTerm K p)
    (hm : IsMajorityTerm K m) : IsPixleyTerm K (pixleyTermOfMaltsevMajority p m) :=
  fun A hA ↦ isPixleyTermOn_pixleyTermOfMaltsevMajority (hp A hA) (hm A hA)

private lemma exists_isPixleyTerm_of_isArithmeticalClass_classHSP {L : Language.{u, v}}
    [L.IsAlgebraic] {K : Set (Bundled.{max u w} L.Structure)}
    (harith : IsArithmeticalClass (classHSP K)) : ∃ t : L.Term (Fin 3), IsPixleyTerm K t := by
  let V3 := ULift.{max u w} (Fin 3)
  have hF : IsArithmetical L (FreeAlgebra K V3) :=
    harith (Bundled.of (FreeAlgebra K V3)) (freeAlgebra_mem_classHSP K V3)
  let _ : IsDistribLattice (L.Congruence (FreeAlgebra K V3)) := hF.2
  let g : Fin 3 → FreeAlgebra K V3 := fun i ↦ FreeAlgebra.iot K V3 (ULift.up i)
  let α := Congruence.principal (L := L) (g 0) (g 1)
  let β := Congruence.principal (L := L) (g 1) (g 2)
  let γ := Congruence.principal (L := L) (g 0) (g 2)
  have h02 : ((β ⊔ α) ⊓ γ) (g 0) (g 2) :=
    ⟨(β ⊔ α).trans (le_sup_right (b := α) (Congruence.self_principal (g 0) (g 1)))
      (le_sup_left (a := β) (Congruence.self_principal (g 1) (g 2))),
     Congruence.self_principal (g 0) (g 2)⟩
  rw [IsDistribLattice.inf_sup_right] at h02
  obtain ⟨w, hβγ, hαγ⟩ :=
    (Congruence.permutes_iff_sup_eq_relComp.mp (hF.1 (β ⊓ γ) (α ⊓ γ)) (g 0) (g 2)).mp h02
  obtain ⟨t₀, ht₀⟩ := FreeAlgebra.quotMk_surjective K V3 w
  refine ⟨t₀.relabel ULift.down, fun A hA x y ↦ ⟨?_, ?_, ?_⟩⟩
  · exact eval_of_principal_freeAlgebra (i := 1) (j := 2) (r := 0)
      (ht₀.symm ▸ β.symm hβγ.1) hA (ν := ![x, y, y]) rfl
  · exact eval_of_principal_freeAlgebra (i := 0) (j := 2) (r := 0)
      (ht₀.symm ▸ γ.symm hβγ.2) hA (ν := ![x, y, x]) rfl
  · exact eval_of_principal_freeAlgebra (i := 0) (j := 1) (r := 2)
      (ht₀.symm ▸ hαγ.1) hA (ν := ![y, y, x]) rfl

/-- **Pixley's Arithmetical Variety Theorem (`classHSP` `List.TFAE` form)**: over an algebraic
language `L`, `classHSP K` is arithmetical iff `K` admits Mal'cev and Jónsson terms, iff `K` admits
Mal'cev and majority terms, iff `K` admits a single Pixley term. -/
theorem isArithmeticalClass_classHSP_tfae {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) :
    List.TFAE
      [IsArithmeticalClass (classHSP K),
       (∃ p, IsMaltsevTerm K p) ∧
         (∃ n : ℕ, ∃ d : Fin (n + 1) → L.Term (Fin 3), IsJonssonTermSeq K d),
       (∃ p, IsMaltsevTerm K p) ∧ (∃ m, IsMajorityTerm K m),
       ∃ t, IsPixleyTerm K t] := by
  tfae_have 1 → 4 := exists_isPixleyTerm_of_isArithmeticalClass_classHSP
  tfae_have 4 → 3 := fun ⟨t, ht⟩ ↦
    ⟨⟨t, ht.isMaltsevTerm⟩, ⟨majorityTermOfPixley t, ht.isMajorityTerm_majorityTermOfPixley⟩⟩
  tfae_have 3 → 2 := fun ⟨hp, m, hm⟩ ↦ ⟨hp, 2, jonssonTermsOfMajority m, hm.isJonssonTermSeq⟩
  tfae_have 2 → 1 := fun ⟨⟨p, hp⟩, ⟨n, d, hd⟩⟩ ↦
    isArithmeticalClass_iff_permutable_and_distributive.mpr
      ⟨(isCongruencePermutableClass_classHSP_iff K).mpr ⟨p, hp⟩,
       (isCongruenceDistributiveClass_classHSP_iff K).mpr ⟨n, d, hd⟩⟩
  tfae_finish

/-- **Pixley's Arithmetical Variety Theorem (`classHSP` `↔` form)**: over an algebraic language `L`,
`classHSP K` is arithmetical if and only if `K` admits a Pixley term `t : L.Term (Fin 3)`. -/
theorem isArithmeticalClass_classHSP_iff {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) :
    IsArithmeticalClass (classHSP K) ↔ ∃ t : L.Term (Fin 3), IsPixleyTerm K t :=
  (isArithmeticalClass_classHSP_tfae K).out 1 4

/-- **Pixley's Arithmetical Variety Theorem (`List.TFAE` form)** for an equational variety `V` over
an algebraic language `L`. -/
theorem IsEquationalVariety.isArithmeticalClass_tfae {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    List.TFAE
      [IsArithmeticalClass V,
       (∃ p, IsMaltsevTerm V p) ∧
         (∃ n : ℕ, ∃ d : Fin (n + 1) → L.Term (Fin 3), IsJonssonTermSeq V d),
       (∃ p, IsMaltsevTerm V p) ∧ (∃ m, IsMajorityTerm V m),
       ∃ t, IsPixleyTerm V t] := by
  have h := isArithmeticalClass_classHSP_tfae V
  rwa [← isEquationalVariety_iff_eq_classHSP.mp hV] at h

/-- **Pixley's Arithmetical Variety Theorem (`↔` form)** specialized to an equational variety
`V`. -/
theorem IsEquationalVariety.isArithmeticalClass_iff {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    IsArithmeticalClass V ↔ ∃ t : L.Term (Fin 3), IsPixleyTerm V t :=
  hV.isArithmeticalClass_tfae.out 1 4
end MajorityAndPixley

/-! ### Separation and Benchmark Witnesses -/

section SeparationWitnesses
/-- Ternary Mal'cev term `x₀ * (x₁ * x₂)` over `binLanguage` for `BoolXor`. -/
def boolXorMaltsevTerm : binLanguage.Term (Fin 3) :=
  binMulTerm (Term.var 0) (binMulTerm (Term.var 1) (Term.var 2))

/-- Definitional unfolding of `boolXorMaltsevTerm`. -/
theorem boolXorMaltsevTerm_def :
    boolXorMaltsevTerm = binMulTerm (Term.var 0) (binMulTerm (Term.var 1) (Term.var 2)) := rfl

/-- `boolXorMaltsevTerm` is a Mal'cev term on `BoolXor` over `binLanguage`. -/
theorem isMaltsevTermOn_boolXor : IsMaltsevTermOn binLanguage BoolXor boolXorMaltsevTerm :=
  fun ⟨x⟩ ⟨y⟩ ↦
    ⟨BoolXor.ext <| (by decide : ∀ a b : Bool, (a != (a != b)) = b) x y,
     BoolXor.ext <| (by decide : ∀ a b : Bool, (a != (b != b)) = a) x y⟩

/-- `BoolXor` over `binLanguage` is congruence-permutable. -/
theorem isCongruencePermutable_boolXor : IsCongruencePermutable binLanguage BoolXor :=
  isMaltsevTermOn_boolXor.isCongruencePermutable

/-- `BoolXor × BoolXor` over `binLanguage` is congruence-permutable. -/
theorem isCongruencePermutable_boolXor_prod :
    IsCongruencePermutable binLanguage (BoolXor × BoolXor) :=
  (isMaltsevTermOn_boolXor.prod isMaltsevTermOn_boolXor).isCongruencePermutable

/-- The variety `classHSP {Bundled.of BoolXor}` over `binLanguage` is congruence-permutable. -/
theorem isCongruencePermutableClass_classHSP_boolXor :
    IsCongruencePermutableClass (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) :=
  (isCongruencePermutableClass_classHSP_iff.{0, 0, 0} _).mpr
    ⟨boolXorMaltsevTerm, by rintro A rfl; exact isMaltsevTermOn_boolXor⟩

/-- `BoolXor × BoolXor` over `binLanguage` is congruence-permutable but not arithmetical. -/
theorem not_isArithmetical_boolXor_prod : ¬ IsArithmetical binLanguage (BoolXor × BoolXor) :=
  fun h ↦ not_isCongruenceDistributive_boolXor_prod h.isCongruenceDistributive

/-- The variety `classHSP {Bundled.of BoolXor}` is not arithmetical. -/
theorem not_isArithmeticalClass_classHSP_boolXor :
    ¬ IsArithmeticalClass (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) :=
  fun h ↦
    let hmem := subset_classHSP _
      (Set.mem_singleton (Bundled.of (c := binLanguage.Structure) BoolXor))
    not_isArithmetical_boolXor_prod
      (h (Bundled.of (c := binLanguage.Structure) (BoolXor × BoolXor))
        (prod_mem_classHSP hmem hmem))

/-- `BoolXor` over `binLanguage` admits no majority term. -/
theorem not_isMajorityTermOn_boolXor (m : binLanguage.Term (Fin 3)) :
    ¬ IsMajorityTermOn binLanguage BoolXor m :=
  fun hm ↦ not_isJonssonTermSeq_boolXor (jonssonTermsOfMajority m) (by
    rintro A rfl; exact hm.isJonssonTermSeqOn)

/-- `BoolXor` over `binLanguage` admits no Pixley term. -/
theorem not_isPixleyTermOn_boolXor (t : binLanguage.Term (Fin 3)) :
    ¬ IsPixleyTermOn binLanguage BoolXor t :=
  fun ht ↦ not_isMajorityTermOn_boolXor _ ht.isMajorityTermOn_majorityTermOfPixley

/-- Lattice median majority term `((x₀ ⊓ x₁) ⊔ (x₁ ⊓ x₂)) ⊔ (x₂ ⊓ x₀)` over `latLanguage`. -/
def boolLatMajorityTerm : latLanguage.Term (Fin 3) :=
  latSupTerm
    (latSupTerm (latInfTerm (Term.var 0) (Term.var 1)) (latInfTerm (Term.var 1) (Term.var 2)))
    (latInfTerm (Term.var 2) (Term.var 0))

/-- Definitional unfolding of `boolLatMajorityTerm`. -/
theorem boolLatMajorityTerm_def :
    boolLatMajorityTerm = latSupTerm
      (latSupTerm (latInfTerm (Term.var 0) (Term.var 1)) (latInfTerm (Term.var 1) (Term.var 2)))
      (latInfTerm (Term.var 2) (Term.var 0)) := rfl

/-- `boolLatMajorityTerm` is a majority term on `BoolLat` over `latLanguage`. -/
theorem isMajorityTermOn_boolLat : IsMajorityTermOn latLanguage BoolLat boolLatMajorityTerm :=
  fun ⟨x⟩ ⟨y⟩ ↦
    ⟨BoolLat.ext <| (by decide : ∀ a b : Bool, (((a && a) || (a && b)) || (b && a)) = a) x y,
     BoolLat.ext <| (by decide : ∀ a b : Bool, (((a && b) || (b && a)) || (a && a)) = a) x y,
     BoolLat.ext <| (by decide : ∀ a b : Bool, (((b && a) || (a && a)) || (a && b)) = a) x y⟩

/-- `BoolLat` over `latLanguage` is congruence-distributive via `boolLatMajorityTerm`. -/
theorem isCongruenceDistributive_boolLat : IsCongruenceDistributive latLanguage BoolLat :=
  isMajorityTermOn_boolLat.isCongruenceDistributive

private lemma boolLat_term_mono {α : Type*} (t : latLanguage.Term α) {u v : α → BoolLat}
    (huv : ∀ a, (u a).toBool = true → (v a).toBool = true) :
    (t.realize u).toBool = true → (t.realize v).toBool = true := by
  induction t with
  | var a => exact huv a
  | func f ts ih =>
    cases f
    · intro h; obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp h
      exact (Bool.and_eq_true _ _).mpr ⟨ih 0 h0, ih 1 h1⟩
    · intro h; exact ((Bool.or_eq_true _ _).mp h).elim
        (fun h0 ↦ (Bool.or_eq_true _ _).mpr (.inl (ih 0 h0)))
        (fun h1 ↦ (Bool.or_eq_true _ _).mpr (.inr (ih 1 h1)))

/-- `BoolLat` over `latLanguage` admits no Mal'cev term, as all `latLanguage`-terms are monotone. -/
theorem not_isMaltsevTermOn_boolLat (p : latLanguage.Term (Fin 3)) :
    ¬ IsMaltsevTermOn latLanguage BoolLat p := fun hp ↦ by
  let u : Fin 3 → BoolLat := ![⟨false⟩, ⟨false⟩, ⟨true⟩]
  let v : Fin 3 → BoolLat := ![⟨false⟩, ⟨true⟩, ⟨true⟩]
  have hle : (p.realize u).toBool = true → (p.realize v).toBool = true :=
    boolLat_term_mono p fun j ↦ by fin_cases j <;> decide
  rw [show p.realize u = ⟨true⟩ from (hp ⟨false⟩ ⟨true⟩).1,
      show p.realize v = ⟨false⟩ from (hp ⟨false⟩ ⟨true⟩).2] at hle
  exact Bool.false_ne_true (hle rfl)

/-- `BoolLat` over `latLanguage` admits no Pixley term. -/
theorem not_isPixleyTermOn_boolLat (t : latLanguage.Term (Fin 3)) :
    ¬ IsPixleyTermOn latLanguage BoolLat t :=
  fun ht ↦ not_isMaltsevTermOn_boolLat t ht.isMaltsevTermOn

/-- The variety `classHSP {Bundled.of BoolLat}` over `latLanguage` is not congruence-permutable. -/
theorem not_isCongruencePermutableClass_classHSP_boolLat :
    ¬ IsCongruencePermutableClass (classHSP {Bundled.of (c := latLanguage.Structure) BoolLat}) :=
  fun hperm ↦ by
    obtain ⟨p, hp⟩ := (isCongruencePermutableClass_classHSP_iff.{0, 0, 0} _).mp hperm
    exact not_isMaltsevTermOn_boolLat p (hp _ (Set.mem_singleton _))

/-- The variety `classHSP {Bundled.of BoolLat}` over `latLanguage` is not arithmetical. -/
theorem not_isArithmeticalClass_classHSP_boolLat :
    ¬ IsArithmeticalClass (classHSP {Bundled.of (c := latLanguage.Structure) BoolLat}) :=
  fun h ↦ not_isCongruencePermutableClass_classHSP_boolLat h.isCongruencePermutableClass

/-- Three-element chain sublattice `{(a, b) | a.toBool ≤ b.toBool}` inside `BoolLat × BoolLat`. -/
def boolLatChain3 : latLanguage.Substructure (BoolLat × BoolLat) where
  carrier := {q : BoolLat × BoolLat | q.1.toBool = true → q.2.toBool = true}
  fun_mem {_} f x hx := by
    cases f
    · intro h; obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp h
      exact (Bool.and_eq_true _ _).mpr ⟨hx 0 h0, hx 1 h1⟩
    · intro h; exact ((Bool.or_eq_true _ _).mp h).elim
        (fun h0 ↦ (Bool.or_eq_true _ _).mpr (.inl (hx 0 h0)))
        (fun h1 ↦ (Bool.or_eq_true _ _).mpr (.inr (hx 1 h1)))

@[simp, grind =] theorem mem_boolLatChain3_iff {q : BoolLat × BoolLat} :
    q ∈ boolLatChain3 ↔ (q.1.toBool = true → q.2.toBool = true) := Iff.rfl

/-- `boolLatChain3` over `latLanguage` is congruence-distributive. -/
theorem isCongruenceDistributive_boolLatChain3 :
    IsCongruenceDistributive latLanguage boolLatChain3 :=
  ((isMajorityTermOn_boolLat.prod isMajorityTermOn_boolLat).restrictSubstructure
    (S := boolLatChain3)).isCongruenceDistributive

/-- `boolLatChain3` over `latLanguage` is not congruence-permutable. -/
theorem not_isCongruencePermutable_boolLatChain3 :
    ¬ IsCongruencePermutable latLanguage boolLatChain3 := fun hperm ↦ by
  let c₁ := Congruence.ker ((Hom.fst latLanguage BoolLat BoolLat).comp boolLatChain3.subtype.toHom)
  let c₂ := Congruence.ker ((Hom.snd latLanguage BoolLat BoolLat).comp boolLatChain3.subtype.toHom)
  let e₀ : boolLatChain3 := ⟨(⟨false⟩, ⟨false⟩), id⟩
  let e₁ : boolLatChain3 := ⟨(⟨false⟩, ⟨true⟩), fun _ ↦ rfl⟩
  let e₂ : boolLatChain3 := ⟨(⟨true⟩, ⟨true⟩), id⟩
  obtain ⟨⟨⟨⟨a⟩, ⟨b⟩⟩, hab⟩, hc₂, hc₁⟩ :=
    (Congruence.permutes_iff.mp (hperm c₁ c₂) e₀ e₂).mp
      ⟨e₁, (Congruence.ker_rel _).mpr rfl, (Congruence.ker_rel _).mpr rfl⟩
  have hb : (⟨false⟩ : BoolLat) = ⟨b⟩ := (Congruence.ker_rel _).mp hc₂
  have ha : (⟨a⟩ : BoolLat) = ⟨true⟩ := (Congruence.ker_rel _).mp hc₁
  cases hb; cases ha; exact Bool.false_ne_true (hab rfl)

/-- `boolLatChain3` over `latLanguage` is congruence-distributive but not arithmetical. -/
theorem not_isArithmetical_boolLatChain3 : ¬ IsArithmetical latLanguage boolLatChain3 :=
  fun h ↦ not_isCongruencePermutable_boolLatChain3 h.isCongruencePermutable

/-- Local `CompatibleRing` instance equipping `ULift.{w} (ZMod 2)` with its canonical
`Language.ring` structure. -/
@[instance_reducible] local instance instCompatibleRingUliftZMod2Pixley :
    Ring.CompatibleRing (ULift.{w} (ZMod 2)) := Ring.compatibleRingOfRing (ULift.{w} (ZMod 2))

/-- Ternary Pixley term `x₀ + (x₀ + x₂) * (x₁ + x₂)` over `Language.ring` for Boolean rings. -/
def boolRingPixleyTerm : Language.ring.Term (Fin 3) :=
  Term.var 0 + (Term.var 0 + Term.var 2) * (Term.var 1 + Term.var 2)

/-- Definitional unfolding of `boolRingPixleyTerm`. -/
theorem boolRingPixleyTerm_def :
    boolRingPixleyTerm =
      Term.var 0 + (Term.var 0 + Term.var 2) * (Term.var 1 + Term.var 2) := rfl

/-- `boolRingPixleyTerm` is a Pixley term on `ULift.{w} (ZMod 2)` over `Language.ring`. -/
theorem isPixleyTermOn_uliftZMod2 :
    IsPixleyTermOn Language.ring (ULift.{w} (ZMod 2)) boolRingPixleyTerm :=
  fun ⟨x⟩ ⟨y⟩ ↦ by
    simp only [boolRingPixleyTerm, Ring.realize_add, Ring.realize_mul, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact ⟨ULift.ext <| (by decide : ∀ a b : ZMod 2, a + (a + b) * (b + b) = a) x y,
      ULift.ext <| (by decide : ∀ a b : ZMod 2, a + (a + a) * (b + a) = a) x y,
      ULift.ext <| (by decide : ∀ a b : ZMod 2, b + (b + a) * (b + a) = a) x y⟩

/-- `ULift.{w} (ZMod 2)` over `Language.ring` is arithmetical. -/
theorem isArithmetical_uliftZMod2 : IsArithmetical Language.ring (ULift.{w} (ZMod 2)) :=
  isPixleyTermOn_uliftZMod2.isArithmetical

/-- The Boolean-ring variety `classHSP {Bundled.of (ULift.{w} (ZMod 2))}` over `Language.ring` is
arithmetical. -/
theorem isArithmeticalClass_classHSP_uliftZMod2 :
    IsArithmeticalClass
      (classHSP {Bundled.of (c := Language.ring.Structure) (ULift.{w} (ZMod 2))}) :=
  (isArithmeticalClass_classHSP_iff.{0, 0, w} _).mpr
    ⟨boolRingPixleyTerm, by rintro A rfl; exact isPixleyTermOn_uliftZMod2⟩
end SeparationWitnesses
end FirstOrder.Language
