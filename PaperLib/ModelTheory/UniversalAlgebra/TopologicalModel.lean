module

public import PaperLib.ModelTheory.UniversalAlgebra.Protomodular

/-!
# Topological Models of Universal Algebras: Borceux–Clementino Regularity and Protomodularity

Topological `L`-structures `IsTopologicalStructure L M`, categorical limits and colimits in
`Variety.TopModelCat V`, and the Borceux–Clementino theorems establishing openness of congruence
quotient maps, regularity, and Bourn protomodularity for topological models of any variety over an
algebraic first-order language `L : FirstOrder.Language.{u, v}` admitting syntactic Bourn terms.

## Main declarations

- `IsTopologicalStructure`, `isTopologicalStructure_iff`, `Term.continuous_realize`,
  `Term.continuous_realize_pi`, `finestTopStruct`: continuous interpretations of function symbols
  and terms, closure under discrete/indiscrete topologies, `PUnit`, products, inducing
  homomorphisms, substructures, topology infima `sInf`, open quotient homomorphisms, and the
  finest compatible topology `finestTopStruct`.
- `Congruence.instTopologicalSpaceQuotient`, `Congruence.isOpenMap_toQuotient_of_bournTerms`,
  `Congruence.isOpenQuotientMap_toQuotient_of_bournTerms`,
  `Congruence.isTopologicalStructure_quotient_of_bournTerms`,
  `isOpenMap_of_isQuotientMap_of_bournTerms`: Borceux–Clementino openness theorem for congruence
  quotients and quotient homomorphisms under syntactic Bourn terms.
- `Variety.TopModelCat`, `TopModelCat.Hom`, `TopModelCat.of`, `TopModelCat.ofHom`,
  `TopModelCat.forgetToModelCat`, `TopModelCat.equivOfIso`, `TopModelCat.homeomorphOfIso`,
  `TopModelCat.isIso_iff_isHomeomorph`, `TopModelCat.punitObj`, `TopModelCat.isTerminalPUnitObj`,
  `TopModelCat.hasLimitsOfSize`, `TopModelCat.explicitPullbackObj`, `TopModelCat.hasCoequalizers`,
  `TopModelCat.hasInitial`, `TopModelCat.hasCoproducts`, `TopModelCat.hasColimitsOfSize`.
- `TopModelCat.isOpenMap_quotMk_of_satisfiesBournTerms`,
  `TopModelCat.isOpenQuotientMap_quotMk_of_satisfiesBournTerms`,
  `TopModelCat.isTopologicalStructure_quotient_of_satisfiesBournTerms`,
  `TopModelCat.quotientCoforkIsColimit`,
  `TopModelCat.isColimit_quotientCofork_of_satisfiesBournTerms`,
  `TopModelCat.isRegularEpi_iff_isOpenQuotientMap`,
  `TopModelCat.isRegularEpi_iff_isOpenMap_and_surjective`,
  `TopModelCat.regular_of_satisfiesBournTerms`,
  `TopModelCat.isBournProtomodular_of_satisfiesBournTerms`.
- Positive & negative witnesses: `ringVariety`, `subCancelVariety`, `emptyVariety`
  (`not_isBournProtomodular_emptyVariety_topModelCat`, `exists_not_isOpenMap_toQuotient_empty`).
-/

@[expose] public section

universe u v w w' w''

open CategoryTheory CategoryTheory.Limits FirstOrder Topology

namespace FirstOrder.Language

/-! ### Topological `L`-Structures and Term Continuity -/

section TopologicalStructure
variable {L : Language.{u, v}}

/-- A topological `L`-structure on a topological space `M`: every `n`-ary function symbol
`f : L.Functions n` acts continuously on `Fin n → M`. -/
class IsTopologicalStructure (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [TopologicalSpace M] : Prop where
  /-- Continuity of each `n`-ary function symbol interpretation. -/
  continuous_funMap : ∀ {n : ℕ} (f : L.Functions n),
    Continuous (fun x : Fin n → M ↦ Structure.funMap (L := L) f x)

/-- Characterization of `IsTopologicalStructure L M` via continuity of every `funMap`. -/
@[grind =] theorem isTopologicalStructure_iff (M : Type w) [L.Structure M] [TopologicalSpace M] :
    IsTopologicalStructure L M ↔
      ∀ {n : ℕ} (f : L.Functions n),
        Continuous (fun x : Fin n → M ↦ Structure.funMap (L := L) f x) :=
  ⟨fun h ↦ h.continuous_funMap, fun h ↦ ⟨h⟩⟩

/-- Every term `t : L.Term α` evaluates continuously along any coordinatewise-continuous family
`v : X → α → M`. -/
theorem Term.continuous_realize {α X : Type*} [TopologicalSpace X] {M : Type w} [L.Structure M]
    [TopologicalSpace M] [IsTopologicalStructure L M] (t : L.Term α) {v : X → α → M}
    (hv : ∀ a : α, Continuous (fun x : X ↦ v x a)) :
    Continuous (fun x : X ↦ t.realize (v x)) := by
  induction t with
  | var a => exact hv a
  | func f _ ih =>
    exact (IsTopologicalStructure.continuous_funMap (L := L) f).comp (continuous_pi ih)

/-- Realizing a term `t : L.Term α` is continuous on `(α → M)` with the product topology. -/
theorem Term.continuous_realize_pi {α : Type*} {M : Type w} [L.Structure M] [TopologicalSpace M]
    [IsTopologicalStructure L M] (t : L.Term α) : Continuous (fun v : α → M ↦ t.realize v) :=
  t.continuous_realize fun a ↦ continuous_apply a

/-- Any discrete `L`-structure is a topological `L`-structure (since `Fin n` is finite). -/
theorem isTopologicalStructure_of_discreteTopology (M : Type w) [L.Structure M]
    [TopologicalSpace M] [DiscreteTopology M] : IsTopologicalStructure L M :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- Any `L`-structure with the discrete topology `⊥` is a topological `L`-structure. -/
theorem isTopologicalStructure_bot (M : Type w) [L.Structure M] :
    @IsTopologicalStructure L M _ ⊥ := by
  let _ : TopologicalSpace M := ⊥; have : DiscreteTopology M := ⟨rfl⟩
  exact isTopologicalStructure_of_discreteTopology M

/-- Any `L`-structure with the indiscrete topology `⊤` is a topological `L`-structure. -/
theorem isTopologicalStructure_top (M : Type w) [L.Structure M] :
    @IsTopologicalStructure L M _ ⊤ := by
  let _ : TopologicalSpace M := ⊤; exact ⟨fun _ ↦ continuous_top⟩

/-- The terminal one-element `L`-structure `PUnit` is a topological `L`-structure. -/
instance isTopologicalStructure_punit : IsTopologicalStructure L PUnit.{w + 1} :=
  isTopologicalStructure_of_discreteTopology PUnit.{w + 1}

/-- Indexed direct products of topological `L`-structures are topological `L`-structures. -/
instance isTopologicalStructure_pi {ι : Type*} {F : ι → Type*} [∀ i, L.Structure (F i)]
    [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalStructure L (F i)] :
    IsTopologicalStructure L (∀ i, F i) where
  continuous_funMap f := continuous_pi fun i ↦
    (IsTopologicalStructure.continuous_funMap (L := L) (M := F i) f).comp
      (continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j))

section Closure
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Binary direct products of topological `L`-structures are topological `L`-structures. -/
instance isTopologicalStructure_prod [TopologicalSpace M] [TopologicalSpace N]
    [IsTopologicalStructure L M] [IsTopologicalStructure L N] :
    IsTopologicalStructure L (M × N) where
  continuous_funMap f :=
    ((IsTopologicalStructure.continuous_funMap (L := L) (M := M) f).comp
      (continuous_pi fun j ↦ continuous_fst.comp (continuous_apply j))).prodMk
    ((IsTopologicalStructure.continuous_funMap (L := L) (M := N) f).comp
      (continuous_pi fun j ↦ continuous_snd.comp (continuous_apply j)))

/-- An inducing `L`-homomorphism pulls back `IsTopologicalStructure` from its codomain. -/
theorem isTopologicalStructure_of_isInducing [TopologicalSpace N] [TopologicalSpace M]
    [IsTopologicalStructure L M] (φ : N →[L] M) (hφ : IsInducing φ) :
    IsTopologicalStructure L N where
  continuous_funMap f := by
    rw [hφ.continuous_iff]
    have hcomp : (⇑φ ∘ fun x : Fin _ → N ↦ Structure.funMap (L := L) f x) =
        (fun y : Fin _ → M ↦ Structure.funMap (L := L) f y) ∘ Pi.map (fun _ ↦ ⇑φ) :=
      funext fun x ↦ φ.map_fun f x
    rw [hcomp]
    exact (IsTopologicalStructure.continuous_funMap (L := L) f).comp
      (Continuous.piMap fun _ ↦ hφ.continuous)

/-- Equipping `N` with the topology induced by `φ : N →[L] M` yields a topological
`L`-structure. -/
theorem isTopologicalStructure_induced [tM : TopologicalSpace M] [IsTopologicalStructure L M]
    (φ : N →[L] M) : @IsTopologicalStructure L N _ (TopologicalSpace.induced φ tM) := by
  let _ : TopologicalSpace N := TopologicalSpace.induced φ tM
  exact isTopologicalStructure_of_isInducing φ ⟨rfl⟩

/-- An open quotient `L`-homomorphism pushes `IsTopologicalStructure` forward to its codomain. -/
theorem isTopologicalStructure_of_isOpenQuotientMap [TopologicalSpace M] [TopologicalSpace N]
    [IsTopologicalStructure L M] (φ : M →[L] N) (hφ : IsOpenQuotientMap φ) :
    IsTopologicalStructure L N where
  continuous_funMap {n} f := by
    have hpi : IsOpenQuotientMap (Pi.map fun _ : Fin n ↦ (⇑φ : M → N)) :=
      IsOpenQuotientMap.piMap fun _ ↦ hφ
    rw [← hpi.continuous_comp_iff]
    have hcomp : ((fun y : Fin n → N ↦ Structure.funMap (L := L) f y) ∘
        Pi.map fun _ : Fin n ↦ (⇑φ : M → N)) =
        ⇑φ ∘ fun x : Fin n → M ↦ Structure.funMap (L := L) f x :=
      funext fun x ↦ (φ.map_fun f x).symm
    rw [hcomp]; exact hφ.continuous.comp (IsTopologicalStructure.continuous_funMap (L := L) f)

end Closure

/-- Every `L`-substructure of a topological `L`-structure is a topological `L`-structure. -/
instance isTopologicalStructure_substructure {M : Type w} [L.Structure M] [TopologicalSpace M]
    [IsTopologicalStructure L M] (S : L.Substructure M) : IsTopologicalStructure L S :=
  isTopologicalStructure_induced S.subtype.toHom

/-- Arbitrary infima (`sInf`) of topologies preserve `IsTopologicalStructure`. -/
theorem isTopologicalStructure_sInf {M : Type w} [L.Structure M]
    (S : Set (TopologicalSpace M)) (hS : ∀ τ ∈ S, @IsTopologicalStructure L M _ τ) :
    @IsTopologicalStructure L M _ (sInf S) :=
  @IsTopologicalStructure.mk L M _ (sInf S) fun {n} f ↦
    (@continuous_sInf_rng (Fin n → M) M _ (@Pi.topologicalSpace _ _ fun _ ↦ sInf S) S).mpr
      fun τ hτ ↦ (@continuous_iff_le_induced (Fin n → M) M _
        (@Pi.topologicalSpace _ _ fun _ ↦ sInf S) τ).mpr <|
        (iInf_mono fun _ ↦ induced_mono (sInf_le hτ)).trans <|
          (@continuous_iff_le_induced (Fin n → M) M _ (@Pi.topologicalSpace _ _ fun _ ↦ τ) τ).mp
            (@IsTopologicalStructure.continuous_funMap L M _ τ (hS τ hτ) n f)

section FinestTopStruct
variable {ι : Type*} {X : ι → Type*} [∀ j, TopologicalSpace (X j)] {C : Type w} [L.Structure C]

/-- The finest topology on `C` making `C` a topological `L`-structure and every `g j` continuous. -/
@[instance_reducible]
def finestTopStruct (g : ∀ j, X j → C) : TopologicalSpace C :=
  sInf {τ : TopologicalSpace C |
    (∀ j, @Continuous (X j) C _ τ (g j)) ∧ @IsTopologicalStructure L C _ τ}

/-- Definitional equality for `finestTopStruct`. -/
theorem finestTopStruct_def (g : ∀ j, X j → C) :
    finestTopStruct (L := L) g = sInf {τ : TopologicalSpace C |
      (∀ j, @Continuous (X j) C _ τ (g j)) ∧ @IsTopologicalStructure L C _ τ} := rfl

/-- `finestTopStruct g` satisfies `IsTopologicalStructure L C`. -/
theorem isTopologicalStructure_finestTopStruct (g : ∀ j, X j → C) :
    @IsTopologicalStructure L C _ (finestTopStruct (L := L) g) :=
  isTopologicalStructure_sInf _ fun _ hτ ↦ hτ.2

/-- Each generating map `g j` is continuous into `(C, finestTopStruct g)`. -/
theorem continuous_finestTopStruct_map (g : ∀ j, X j → C) (j : ι) :
    @Continuous (X j) C _ (finestTopStruct (L := L) g) (g j) :=
  continuous_sInf_rng.mpr fun _ hτ ↦ hτ.1 j

/-- Universal continuity property: `φ : C →[L] D` is continuous for `finestTopStruct g` whenever
every `φ ∘ g j` is continuous. -/
theorem continuous_of_finestTopStruct {D : Type w'} [L.Structure D] [tD : TopologicalSpace D]
    [IsTopologicalStructure L D] (g : ∀ j, X j → C) (φ : C →[L] D)
    (hφ : ∀ j, Continuous (⇑φ ∘ g j)) : @Continuous C D (finestTopStruct (L := L) g) tD φ :=
  (@continuous_iff_le_induced C D φ (finestTopStruct (L := L) g) tD).mpr <|
    sInf_le ⟨fun j ↦ continuous_induced_rng.mpr (hφ j), isTopologicalStructure_induced φ⟩

/-- `finestTopStruct g ≤ τ` whenever `τ` makes `C` a topological `L`-structure and every `g j`
continuous. -/
theorem finestTopStruct_le (g : ∀ j, X j → C) {τ : TopologicalSpace C}
    (hg : ∀ j, @Continuous (X j) C _ τ (g j)) (hτ : @IsTopologicalStructure L C _ τ) :
    finestTopStruct (L := L) g ≤ τ := sInf_le ⟨hg, hτ⟩

end FinestTopStruct
end TopologicalStructure

/-! ### Quotient Topology on Congruences and Borceux–Clementino Openness -/

section CongruenceTopology
variable {L : Language.{u, v}}

namespace Congruence
variable {M : Type w} [L.Structure M] [t : TopologicalSpace M]

/-- Standard quotient (coinduced) topology on `c.Quotient` induced by `c.toQuotient`. -/
instance instTopologicalSpaceQuotient (c : L.Congruence M) : TopologicalSpace c.Quotient :=
  TopologicalSpace.coinduced c.toQuotient t

/-- The canonical projection `c.toQuotient : M → c.Quotient` is a quotient map. -/
theorem isQuotientMap_toQuotient (c : L.Congruence M) : IsQuotientMap c.toQuotient :=
  ⟨⟨rfl⟩, c.toQuotient_surjective⟩

/-- The canonical projection `c.toQuotient` is continuous. -/
theorem continuous_toQuotient (c : L.Congruence M) : Continuous c.toQuotient :=
  c.isQuotientMap_toQuotient.continuous

/-- A set in `c.Quotient` is open iff its preimage under `c.toQuotient` is open in `M`. -/
@[simp, grind =] theorem isOpen_quotient_iff (c : L.Congruence M) {U : Set c.Quotient} :
    IsOpen U ↔ IsOpen (c.toQuotient ⁻¹' U) := Iff.rfl

/-- `c.toQuotient` is an open quotient map iff it is an open map. -/
@[grind =] theorem isOpenQuotientMap_toQuotient_iff (c : L.Congruence M) :
    IsOpenQuotientMap c.toQuotient ↔ IsOpenMap c.toQuotient :=
  ⟨fun h ↦ h.isOpenMap, fun h ↦
    IsOpenQuotientMap.of_isOpenMap_isQuotientMap h c.isQuotientMap_toQuotient⟩

/-- A lifted homomorphism `c.lift φ h` is continuous iff `φ` is continuous. -/
@[grind =] theorem continuous_lift_iff {N : Type w'} [L.Structure N] [TopologicalSpace N]
    {c : L.Congruence M} (φ : M →[L] N) (h : c ≤ Congruence.ker φ) :
    Continuous (c.lift φ h) ↔ Continuous φ := c.isQuotientMap_toQuotient.continuous_iff

/-- If `c.toQuotient` is open, `c.Quotient` is a topological `L`-structure. -/
theorem isTopologicalStructure_quotient_of_isOpenMap [IsTopologicalStructure L M]
    (c : L.Congruence M) (hopen : IsOpenMap c.toQuotient) :
    IsTopologicalStructure L c.Quotient :=
  isTopologicalStructure_of_isOpenQuotientMap c.quotMk
    (c.isOpenQuotientMap_toQuotient_iff.mpr hopen)

/-- When the quotient topology makes `c.Quotient` a topological `L`-structure, it equals
`finestTopStruct` generated by `c.toQuotient`. -/
theorem finestTopStruct_eq_coinduced_of_isTopologicalStructure (c : L.Congruence M)
    (hQ : IsTopologicalStructure L c.Quotient) :
    finestTopStruct (L := L) (fun _ : PUnit.{1} ↦ c.toQuotient) =
      TopologicalSpace.coinduced c.toQuotient t :=
  le_antisymm (finestTopStruct_le _ (fun _ ↦ c.continuous_toQuotient) hQ)
    (le_sInf fun τ hτ ↦
      (@continuous_iff_coinduced_le M c.Quotient c.toQuotient t τ).mp (hτ.1 PUnit.unit))

omit t in
private theorem hom_comp_pair_top {N : Type w'} [L.Structure N] (φ : M →[L] N) (x y : M) :
    (⇑φ ∘ ![x, y]) = ![φ x, φ y] := by
  funext j; fin_cases j <;> rfl

/-- **Borceux–Clementino openness lemma**: if a topological `L`-structure `M` satisfies syntactic
Bourn terms `bt`, then `c.toQuotient` is an open map for every congruence `c`. -/
theorem isOpenMap_toQuotient_of_bournTerms [IsTopologicalStructure L M] {bt : L.BournTerms}
    (hbt : bt.HoldsIn M) (c : L.Congruence M) : IsOpenMap c.toQuotient := by
  intro U hU; rw [isOpen_quotient_iff, isOpen_iff_forall_mem_open]
  rintro y ⟨x₀, hx₀U, hx₀y⟩
  let φ : M → M := fun z ↦
    bt.recon.realize (Fin.cons z fun k : Fin bt.arity ↦ (bt.bin k).realize ![y, x₀])
  have hφ_cont : Continuous φ :=
    bt.recon.continuous_realize fun j ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) j
  have hQ : bt.HoldsIn c.Quotient := hbt.of_surjective c.quotMk c.quotMk_surjective
  have hφ_rel (z : M) : c.toQuotient (φ z) = c.toQuotient z := by
    change c.quotMk (bt.recon.realize _) = c.quotMk z
    rw [← HomClass.realize_term c.quotMk]
    have hvec : (⇑c.quotMk ∘ Fin.cons z fun k : Fin bt.arity ↦ (bt.bin k).realize ![y, x₀]) =
        Fin.cons (c.quotMk z) fun k : Fin bt.arity ↦
          (bt.bin k).realize ![c.quotMk z, c.quotMk z] := by
      funext j; refine Fin.cases rfl (fun k ↦ ?_) j
      simp only [Function.comp_apply, Fin.cons_succ]
      rw [← HomClass.realize_term c.quotMk, hom_comp_pair_top]
      have hyx : c.quotMk x₀ = c.quotMk y := hx₀y
      rw [← hyx, hQ.bin_diag k (c.quotMk x₀), (hQ.bin_diag k (c.quotMk z)).symm]
    rw [hvec, hQ.recon_eq (c.quotMk z) (c.quotMk z)]
  refine ⟨φ ⁻¹' U, fun z hz ↦ ⟨φ z, hz, hφ_rel z⟩, hU.preimage hφ_cont, ?_⟩
  change bt.recon.realize (Fin.cons y fun k : Fin bt.arity ↦ (bt.bin k).realize ![y, x₀]) ∈ U
  rwa [hbt.recon_eq y x₀]

/-- Under syntactic Bourn terms `bt.HoldsIn M`, `c.toQuotient` is an open quotient map. -/
theorem isOpenQuotientMap_toQuotient_of_bournTerms [IsTopologicalStructure L M]
    {bt : L.BournTerms} (hbt : bt.HoldsIn M) (c : L.Congruence M) :
    IsOpenQuotientMap c.toQuotient :=
  c.isOpenQuotientMap_toQuotient_iff.mpr (c.isOpenMap_toQuotient_of_bournTerms hbt)

/-- Under syntactic Bourn terms `bt.HoldsIn M`, `c.Quotient` is a topological `L`-structure. -/
theorem isTopologicalStructure_quotient_of_bournTerms [IsTopologicalStructure L M]
    {bt : L.BournTerms} (hbt : bt.HoldsIn M) (c : L.Congruence M) :
    IsTopologicalStructure L c.Quotient :=
  c.isTopologicalStructure_quotient_of_isOpenMap (c.isOpenMap_toQuotient_of_bournTerms hbt)

end Congruence

/-- Any quotient map that is a homomorphism out of a topological `L`-structure satisfying syntactic
Bourn terms is automatically an open map. -/
theorem isOpenMap_of_isQuotientMap_of_bournTerms {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [TopologicalSpace M] [TopologicalSpace N]
    [IsTopologicalStructure L M] {bt : L.BournTerms} (hbt : bt.HoldsIn M)
    (φ : M →[L] N) (hφ : IsQuotientMap φ) : IsOpenMap φ := by
  intro U hU; rw [← hφ.isOpen_preimage]
  have hsat : ⇑φ ⁻¹' (⇑φ '' U) =
      (Congruence.ker φ).toQuotient ⁻¹' ((Congruence.ker φ).toQuotient '' U) := by
    ext y; simp only [Set.mem_preimage, Set.mem_image, Congruence.toQuotient_eq_iff,
      Congruence.ker_rel]
  rw [hsat]; exact (Congruence.ker φ).isOpenMap_toQuotient_of_bournTerms hbt U hU

/-- Any quotient map that is a homomorphism out of a topological `L`-structure satisfying syntactic
Bourn terms is automatically an open quotient map. -/
theorem isOpenQuotientMap_of_isQuotientMap_of_bournTerms {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [TopologicalSpace M] [TopologicalSpace N]
    [IsTopologicalStructure L M] {bt : L.BournTerms} (hbt : bt.HoldsIn M)
    (φ : M →[L] N) (hφ : IsQuotientMap φ) : IsOpenQuotientMap φ :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap
    (isOpenMap_of_isQuotientMap_of_bournTerms hbt φ hφ) hφ

end CongruenceTopology

/-! ### Category of Topological Models (`Variety.TopModelCat`) -/

namespace Variety

/-- Category of topological models of an equational variety `V` in universe `w`. -/
structure TopModelCat {L : Language.{u, v}} (V : L.Variety) : Type (max u v (w + 1)) where
  /-- Underlying carrier type. -/
  carrier : Type w
  /-- First-order `L`-structure on `carrier`. -/
  [str : L.Structure carrier]
  /-- Topology on `carrier`. -/
  [top : TopologicalSpace carrier]
  /-- Continuity of all `L`-operations on `carrier`. -/
  [isTopStruct : IsTopologicalStructure L carrier]
  /-- Proof that `carrier` satisfies all equations of `V`. -/
  models : V.Models carrier

attribute [instance] TopModelCat.str TopModelCat.top TopModelCat.isTopStruct

namespace TopModelCat
variable {L : Language.{u, v}} {V : L.Variety}

/-- Coerce an object of `TopModelCat V` to its underlying carrier type. -/
instance : CoeSort (TopModelCat.{u, v, w} V) (Type w) := ⟨TopModelCat.carrier⟩

/-- Wrap a topological `L`-structure `M` satisfying `V.Models M` as an object of `TopModelCat V`. -/
def of (V : L.Variety) (M : Type w) [L.Structure M] [TopologicalSpace M]
    [IsTopologicalStructure L M] (hM : V.Models M) : TopModelCat.{u, v, w} V := ⟨M, hM⟩

/-- Definitional equality for `TopModelCat.of`. -/
theorem of_def (M : Type w) [L.Structure M] [TopologicalSpace M] [IsTopologicalStructure L M]
    (hM : V.Models M) : of V M hM = ⟨M, hM⟩ := rfl

/-- Carrier coercion of `TopModelCat.of`. -/
@[simp, grind =] theorem coe_of (M : Type w) [L.Structure M] [TopologicalSpace M]
    [IsTopologicalStructure L M] (hM : V.Models M) : (of V M hM : Type w) = M := rfl

/-- Bundled continuous `L`-homomorphisms in `TopModelCat V`. -/
structure Hom (A B : TopModelCat.{u, v, w} V) : Type w where
  /-- Underlying first-order `L`-homomorphism. -/
  hom : A.carrier →[L] B.carrier
  /-- Continuity of the underlying homomorphism. -/
  continuous_toFun : Continuous hom

/-- Category instance on `TopModelCat V` with continuous `L`-homomorphisms as morphisms. -/
instance instCategory : Category.{w} (TopModelCat.{u, v, w} V) where
  Hom A B := Hom A B
  id A := ⟨Language.Hom.id L A, continuous_id⟩
  comp f g := ⟨g.hom.comp f.hom, g.continuous_toFun.comp f.continuous_toFun⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

variable {A B C : TopModelCat.{u, v, w} V}

/-- Wrap a continuous `L`-homomorphism as a morphism in `TopModelCat V`. -/
def ofHom (f : A →[L] B) (hf : Continuous f) : A ⟶ B := ⟨f, hf⟩

/-- Definitional equality for `TopModelCat.ofHom`. -/
theorem ofHom_def (f : A →[L] B) (hf : Continuous f) : ofHom f hf = ⟨f, hf⟩ := rfl

/-- Underlying homomorphism of `TopModelCat.ofHom`. -/
@[simp, grind =] theorem ofHom_hom (f : A →[L] B) (hf : Continuous f) : (ofHom f hf).hom = f := rfl

/-- Identity morphism in `TopModelCat V` has underlying homomorphism `Language.Hom.id`. -/
@[simp, grind =] theorem id_hom (A : TopModelCat.{u, v, w} V) :
    (𝟙 A : A ⟶ A).hom = Language.Hom.id L A := rfl

/-- Composition in `TopModelCat V` composes underlying `L`-homomorphisms. -/
@[simp, grind =] theorem comp_hom (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Extensionality for morphisms in `TopModelCat V`. -/
@[ext] theorem hom_ext {f g : A ⟶ B} (h : ∀ x : A, f.hom x = g.hom x) : f = g := by
  cases f; cases g; congr 1; exact Language.Hom.ext h

/-- Congruence of underlying functions for equal morphisms in `TopModelCat V`. -/
theorem congr_hom {f g : A ⟶ B} (h : f = g) (x : A) : f.hom x = g.hom x := by subst h; rfl

/-- Forgetful functor `TopModelCat V ⥤ Variety.ModelCat V` forgetting the topology. -/
def forgetToModelCat (V : L.Variety) : TopModelCat.{u, v, w} V ⥤ Variety.ModelCat.{u, v, w} V where
  obj A := Variety.ModelCat.of V A A.models
  map f := Quasivariety.ModelCat.ofHom f.hom

/-- Definitional equality for `forgetToModelCat`. -/
theorem forgetToModelCat_def (V : L.Variety) :
    forgetToModelCat.{u, v, w} V =
      { obj := fun A ↦ Variety.ModelCat.of V A A.models
        map := fun f ↦ Quasivariety.ModelCat.ofHom f.hom } := rfl

/-- Object action of `forgetToModelCat V`. -/
@[simp, grind =] theorem forgetToModelCat_obj (A : TopModelCat.{u, v, w} V) :
    (forgetToModelCat V).obj A = Variety.ModelCat.of V A A.models := rfl

/-- Morphism action of `forgetToModelCat V`. -/
@[simp, grind =] theorem forgetToModelCat_map (f : A ⟶ B) :
    (forgetToModelCat V).map f = Quasivariety.ModelCat.ofHom f.hom := rfl

/-- `forgetToModelCat V` is faithful. -/
instance instFaithfulForgetToModelCat (V : L.Variety) :
    (forgetToModelCat.{u, v, w} V).Faithful where
  map_injective h := hom_ext fun x ↦ Quasivariety.ModelCat.congr_hom h x

/-- Convert a categorical isomorphism in `TopModelCat V` to an `L`-isomorphism `A ≃[L] B`. -/
def equivOfIso (e : A ≅ B) : A ≃[L] B :=
  Quasivariety.ModelCat.equivOfIso ((forgetToModelCat V).mapIso e)

/-- Definitional evaluation of `TopModelCat.equivOfIso`. -/
@[simp, grind =] theorem equivOfIso_apply (e : A ≅ B) (x : A) : equivOfIso e x = e.hom.hom x := rfl

/-- Convert a categorical isomorphism in `TopModelCat V` to a homeomorphism `A ≃ₜ B`. -/
def homeomorphOfIso (e : A ≅ B) : A ≃ₜ B where
  toFun := e.hom.hom; invFun := e.inv.hom
  left_inv x := congr_hom e.hom_inv_id x; right_inv y := congr_hom e.inv_hom_id y
  continuous_toFun := e.hom.continuous_toFun; continuous_invFun := e.inv.continuous_toFun

/-- Forward evaluation of `TopModelCat.homeomorphOfIso`. -/
@[simp, grind =] theorem homeomorphOfIso_apply (e : A ≅ B) (x : A) :
    homeomorphOfIso e x = e.hom.hom x := rfl

/-- Inverse evaluation of `TopModelCat.homeomorphOfIso`. -/
@[simp, grind =] theorem homeomorphOfIso_symm_apply (e : A ≅ B) (y : B) :
    (homeomorphOfIso e).symm y = e.inv.hom y := rfl

/-- Construct a categorical isomorphism in `TopModelCat V` from a bi-continuous `L`-isomorphism. -/
def isoOfEquiv (e : A ≃[L] B) (hf : Continuous e) (hi : Continuous e.symm) : A ≅ B where
  hom := ofHom e.toHom hf; inv := ofHom e.symm.toHom hi
  hom_inv_id := hom_ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := hom_ext fun y ↦ e.apply_symm_apply y

/-- Forward evaluation of `TopModelCat.isoOfEquiv`. -/
@[simp, grind =] theorem isoOfEquiv_hom_apply (e : A ≃[L] B) (hf : Continuous e)
    (hi : Continuous e.symm) (x : A) : (isoOfEquiv e hf hi).hom.hom x = e x := rfl

/-- Over an algebraic language `L`, a morphism in `TopModelCat V` is an isomorphism iff its
underlying map is a homeomorphism. -/
theorem isIso_iff_isHomeomorph [L.IsAlgebraic] (f : A ⟶ B) :
    IsIso f ↔ IsHomeomorph f.hom := by
  refine ⟨fun _ ↦ isHomeomorph_iff_exists_inverse.mpr
    ⟨f.continuous_toFun, (inv f).hom, fun x ↦ congr_hom (IsIso.hom_inv_id (f := f)) x,
      fun y ↦ congr_hom (IsIso.inv_hom_id (f := f)) y, (inv f).continuous_toFun⟩, fun hf ↦ ?_⟩
  obtain ⟨_, g, hgf, hfg, hg_cont⟩ := isHomeomorph_iff_exists_inverse.mp hf
  let e : A ≃[L] B :=
    { toFun := f.hom, invFun := g, left_inv := hgf, right_inv := hfg
      map_fun' := f.hom.map_fun, map_rel' := fun {_} r _ ↦ isEmptyElim r }
  exact ⟨⟨ofHom e.symm.toHom hg_cont, hom_ext hgf, hom_ext hfg⟩⟩

/-- Terminal one-element object `PUnit` in `TopModelCat V`. -/
def punitObj (V : L.Variety) : TopModelCat.{u, v, w} V :=
  of V PUnit.{w + 1} (Variety.Models.punit V)

/-- Definitional equality for `TopModelCat.punitObj`. -/
theorem punitObj_def (V : L.Variety) :
    punitObj.{u, v, w} V = of V PUnit.{w + 1} (Variety.Models.punit V) := rfl

/-- The carrier of `TopModelCat.punitObj V` is `PUnit`. -/
@[simp, grind =] theorem coe_punitObj (V : L.Variety) :
    (punitObj.{u, v, w} V : Type w) = PUnit.{w + 1} := rfl

/-- `TopModelCat.punitObj V` is a terminal object in `TopModelCat V`. -/
def isTerminalPUnitObj (V : L.Variety) : IsTerminal (punitObj.{u, v, w} V) :=
  IsTerminal.ofUniqueHom (fun A ↦ ofHom (Language.Hom.terminal L A) continuous_const)
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)

/-! ### Complete Limits and Explicit Pullbacks -/

/-- Substructure of compatible sections of a diagram `F : J ⥤ TopModelCat V`. -/
abbrev sectionsSub {J : Type w'} [Category.{w''} J] (F : J ⥤ TopModelCat.{u, v, w} V) :
    L.Substructure (∀ j : J, F.obj j) :=
  Quasivariety.ModelCat.sectionsSub (F ⋙ forgetToModelCat V)

/-- Membership characterization for `TopModelCat.sectionsSub`. -/
@[simp, grind =] theorem mem_sectionsSub {J : Type w'} [Category.{w''} J]
    (F : J ⥤ TopModelCat.{u, v, w} V) {x : ∀ j, F.obj j} :
    x ∈ sectionsSub F ↔ ∀ ⦃j k : J⦄ (f : j ⟶ k), (F.map f).hom (x j) = x k := Iff.rfl

private def limitCone {J : Type w} [Category.{w'} J] (F : J ⥤ TopModelCat.{u, v, w} V) :
    LimitCone F where
  cone :=
    { pt := of V (sectionsSub F)
        ((Variety.Models.pi fun j ↦ (F.obj j).models).substructure (sectionsSub F))
      π :=
        { app j := ofHom ((Language.Hom.proj L (fun j ↦ (F.obj j : Type w)) j).comp
            (sectionsSub F).subtype.toHom) ((continuous_apply j).comp continuous_subtypeVal)
          naturality _ _ f := hom_ext fun x ↦ (x.property f).symm } }
  isLimit :=
    { lift c := ofHom
        ⟨fun a ↦ ⟨fun j ↦ (c.π.app j).hom a, fun _ _ f ↦ congr_hom (c.w f) a⟩,
          fun op x ↦ Subtype.ext (funext fun j ↦ (c.π.app j).hom.map_fun op x),
          fun r x hr j ↦ (c.π.app j).hom.map_rel r x hr⟩
        ((continuous_pi fun j ↦ (c.π.app j).continuous_toFun).subtype_mk _)
      fac _ _ := hom_ext fun _ ↦ rfl
      uniq _ _ hm := hom_ext fun a ↦ Subtype.ext (funext fun j ↦ congr_hom (hm j) a) }

/-- `TopModelCat.{u, v, w} V` has all limits of shape `J : Type w` with `Category.{w'} J`. -/
instance hasLimitsOfSize : HasLimitsOfSize.{w', w} (TopModelCat.{u, v, w} V) where
  has_limits_of_shape _ _ := { has_limit := fun F ↦ ⟨⟨limitCone F⟩⟩ }

/-- `TopModelCat.{u, v, w} V` has all finite limits. -/
instance hasFiniteLimits : HasFiniteLimits (TopModelCat.{u, v, w} V) :=
  hasFiniteLimits_of_hasLimitsOfSize.{0, w} (TopModelCat.{u, v, w} V)

section ExplicitPullback
variable (f : A ⟶ C) (g : B ⟶ C)

/-- Explicit pullback substructure `{(a, b) : A × B | f a = g b}` for a cospan. -/
abbrev explicitPullbackSub : L.Substructure (A × B) := Hom.pullbackSub f.hom g.hom

/-- Explicit pullback object in `TopModelCat V` with subspace topology from `A × B`. -/
def explicitPullbackObj : TopModelCat.{u, v, w} V :=
  of V (explicitPullbackSub f g) ((A.models.prod B.models).substructure (explicitPullbackSub f g))

/-- Definitional equality for `TopModelCat.explicitPullbackObj`. -/
theorem explicitPullbackObj_def : explicitPullbackObj f g =
    of V (explicitPullbackSub f g)
      ((A.models.prod B.models).substructure (explicitPullbackSub f g)) := rfl

/-- Explicit first projection from `explicitPullbackObj f g` to `A`. -/
def explicitPullbackFst : explicitPullbackObj f g ⟶ A :=
  ofHom ((Language.Hom.fst L A B).comp (explicitPullbackSub f g).subtype.toHom)
    (continuous_fst.comp continuous_subtypeVal)

/-- Explicit second projection from `explicitPullbackObj f g` to `B`. -/
def explicitPullbackSnd : explicitPullbackObj f g ⟶ B :=
  ofHom ((Language.Hom.snd L A B).comp (explicitPullbackSub f g).subtype.toHom)
    (continuous_snd.comp continuous_subtypeVal)

/-- Evaluating `explicitPullbackFst f g` yields the first coordinate. -/
@[simp, grind =] theorem explicitPullbackFst_apply (p : explicitPullbackObj f g) :
    (explicitPullbackFst f g).hom p = p.val.1 := rfl

/-- Evaluating `explicitPullbackSnd f g` yields the second coordinate. -/
@[simp, grind =] theorem explicitPullbackSnd_apply (p : explicitPullbackObj f g) :
    (explicitPullbackSnd f g).hom p = p.val.2 := rfl

/-- Explicit pullback cone on `explicitPullbackObj f g`. -/
def explicitPullbackCone : PullbackCone f g :=
  PullbackCone.mk (explicitPullbackFst f g) (explicitPullbackSnd f g) (hom_ext fun p ↦ p.property)

/-- Limit proof for `explicitPullbackCone f g`. -/
def explicitPullbackIsLimit : IsLimit (explicitPullbackCone f g) :=
  PullbackCone.IsLimit.mk (W := explicitPullbackObj f g)
    (fst := explicitPullbackFst f g) (snd := explicitPullbackSnd f g)
    (hom_ext fun (p : explicitPullbackObj f g) ↦ p.property)
    (fun s ↦ ofHom
      ⟨fun a ↦ ⟨(s.fst.hom a, s.snd.hom a), congr_hom s.condition a⟩,
        fun op x ↦ Subtype.ext (Prod.ext (s.fst.hom.map_fun op x) (s.snd.hom.map_fun op x)),
        fun r x hr ↦ ⟨s.fst.hom.map_rel r x hr, s.snd.hom.map_rel r x hr⟩⟩
      ((s.fst.continuous_toFun.prodMk s.snd.continuous_toFun).subtype_mk _))
    (fun _ ↦ hom_ext fun _ ↦ rfl) (fun _ ↦ hom_ext fun _ ↦ rfl)
    (fun _ _ hm₁ hm₂ ↦ hom_ext fun a ↦ Subtype.ext (Prod.ext (congr_hom hm₁ a) (congr_hom hm₂ a)))

end ExplicitPullback

/-! ### Coequalizers, Initial Objects, Coproducts, and Colimits -/

/-- `TopModelCat.{u, v, w} V` has all coequalizers in every carrier universe `w` (via
`finestTopStruct` on the congruence quotient `c.Quotient`, without assuming Bourn terms). -/
instance hasCoequalizers (V : L.Variety) : HasCoequalizers (TopModelCat.{u, v, w} V) := by
  have : ∀ {A B : TopModelCat.{u, v, w} V} (f g : A ⟶ B), HasColimit (parallelPair f g) := by
    intro A B f g
    let c : L.Congruence B :=
      Congruence.conGen fun y₁ y₂ : B ↦ ∃ x : A, f.hom x = y₁ ∧ g.hom x = y₂
    let τ := finestTopStruct (L := L) (fun _ : PUnit.{1} ↦ (c.toQuotient : B → c.Quotient))
    let QObj : TopModelCat.{u, v, w} V :=
      @TopModelCat.mk _ V c.Quotient _ τ (isTopologicalStructure_finestTopStruct _)
        (B.models.quotient c)
    let q : B ⟶ QObj :=
      ⟨c.quotMk, continuous_finestTopStruct_map (L := L) (fun _ : PUnit.{1} ↦ c.toQuotient) .unit⟩
    have hw : f ≫ q = g ≫ q :=
      hom_ext fun x ↦ Congruence.quotMk_eq_iff.mpr (Congruence.le_conGen_of_rel ⟨x, rfl, rfl⟩)
    have hle (s : Cofork f g) : c ≤ Congruence.ker s.π.hom :=
      Congruence.conGen_le_iff.mpr fun _ _ ⟨x, hx₁, hx₂⟩ ↦ by
        rw [Congruence.ker_rel, ← hx₁, ← hx₂]; exact congr_hom s.condition x
    refine ⟨⟨⟨Cofork.ofπ (P := QObj) q hw,
      Cofork.IsColimit.mk _ (fun s ↦
        ⟨c.lift s.π.hom (hle s), continuous_of_finestTopStruct (L := L)
          (fun _ : PUnit.{1} ↦ c.toQuotient) (c.lift s.π.hom (hle s))
          fun _ ↦ s.π.continuous_toFun⟩)
        (fun _ ↦ hom_ext fun _ ↦ rfl)
        (fun _ _ hm ↦ hom_ext fun y ↦ Congruence.induction_on y fun b ↦ congr_hom hm b)⟩⟩⟩
  exact hasCoequalizers_of_hasColimit_parallelPair (TopModelCat.{u, v, w} V)

/-- Initial object in `TopModelCat.{u, v, max u w} V`: discrete free `V`-algebra on `PEmpty`. -/
def freeEmptyObj (V : L.Variety) : TopModelCat.{u, v, max u w} V :=
  @TopModelCat.mk _ V (V.toQuasivariety.freeObj PEmpty.{w + 1}) _ ⊥ (isTopologicalStructure_bot _)
    ((V.toQuasivariety_models_iff _).mp (V.toQuasivariety.freeObj PEmpty.{w + 1}).models)

/-- Definitional equality for `TopModelCat.freeEmptyObj`. -/
theorem freeEmptyObj_def (V : L.Variety) : freeEmptyObj.{u, v, w} V =
    @TopModelCat.mk _ V (V.toQuasivariety.freeObj PEmpty.{w + 1}) _ ⊥ (isTopologicalStructure_bot _)
      ((V.toQuasivariety_models_iff _).mp (V.toQuasivariety.freeObj PEmpty.{w + 1}).models) := rfl

/-- `freeEmptyObj V` is initial in `TopModelCat.{u, v, max u w} V`. -/
def isInitialFreeEmpty (V : L.Variety) : IsInitial (freeEmptyObj.{u, v, w} V) :=
  IsInitial.ofUniqueHom
    (fun A ↦ ⟨Quasivariety.freeLift (B := (forgetToModelCat V).obj A) PEmpty.elim, continuous_bot⟩)
    (fun _ _ ↦ hom_ext fun q ↦ DFunLike.congr_fun
      (Quasivariety.freeObj_hom_ext fun a ↦ PEmpty.elim a) q)

/-- `TopModelCat.{u, v, max u w} V` has an initial object. -/
instance hasInitial (V : L.Variety) : HasInitial (TopModelCat.{u, v, max u w} V) :=
  (isInitialFreeEmpty V).hasInitial

section AlgebraicColimits
variable [L.IsAlgebraic] (V : L.Variety)

/-- Underlying summand injection map into the algebraic coproduct carrier. -/
abbrev coprodInlFun {J : Type (max u w)} (A : J → TopModelCat.{u, v, max u w} V) (j : J) :
    A j → (Quasivariety.coprodCong V.toQuasivariety
      fun i ↦ (forgetToModelCat V).obj (A i)).Quotient :=
  fun x ↦ (Quasivariety.coprodInl V.toQuasivariety
    (fun i ↦ (forgetToModelCat V).obj (A i)) j).hom x

/-- Explicit topological coproduct object equipping the algebraic coproduct with
`finestTopStruct`. -/
def coprodObj {J : Type (max u w)} (A : J → TopModelCat.{u, v, max u w} V) :
    TopModelCat.{u, v, max u w} V :=
  @TopModelCat.mk _ V
    (Quasivariety.coprodCong V.toQuasivariety fun i ↦ (forgetToModelCat V).obj (A i)).Quotient _
    (finestTopStruct (L := L) (X := fun j ↦ (A j : Type (max u w))) (coprodInlFun V A))
    (isTopologicalStructure_finestTopStruct _)
    ((V.toQuasivariety_models_iff _).mp (Quasivariety.qCong_models V.toQuasivariety _))

/-- Definitional equality for `TopModelCat.coprodObj`. -/
theorem coprodObj_def {J : Type (max u w)} (A : J → TopModelCat.{u, v, max u w} V) :
    coprodObj V A = @TopModelCat.mk _ V
      (Quasivariety.coprodCong V.toQuasivariety fun i ↦ (forgetToModelCat V).obj (A i)).Quotient _
      (finestTopStruct (L := L) (X := fun j ↦ (A j : Type (max u w))) (coprodInlFun V A))
      (isTopologicalStructure_finestTopStruct _)
      ((V.toQuasivariety_models_iff _).mp (Quasivariety.qCong_models V.toQuasivariety _)) := rfl

/-- Canonical continuous coproduct injection `A j ⟶ coprodObj V A`. -/
def coprodInl {J : Type (max u w)} (A : J → TopModelCat.{u, v, max u w} V) (j : J) :
    A j ⟶ coprodObj V A :=
  ⟨(Quasivariety.coprodInl V.toQuasivariety (fun i ↦ (forgetToModelCat V).obj (A i)) j).hom,
    continuous_finestTopStruct_map (L := L) (X := fun i ↦ (A i : Type (max u w)))
      (coprodInlFun V A) j⟩

/-- Evaluating `coprodInl V A j` inserts a generator variable in the coproduct quotient. -/
@[simp, grind =] theorem coprodInl_apply {J : Type (max u w)}
    (A : J → TopModelCat.{u, v, max u w} V) (j : J) (x : A j) :
    (coprodInl V A j).hom x = (Quasivariety.coprodCong V.toQuasivariety
      (fun i ↦ (forgetToModelCat V).obj (A i))).quotMk (Term.var ⟨j, x⟩) := rfl

/-- Universal coproduct cocone over `A : J → TopModelCat.{u, v, max u w} V`. -/
def coprodColimitCocone {J : Type (max u w)} (A : J → TopModelCat.{u, v, max u w} V) :
    ColimitCocone (Discrete.functor A) where
  cocone := Cofan.mk (coprodObj V A) (coprodInl V A)
  isColimit :=
    Cofan.IsColimit.mk _
      (fun s ↦
        let algA := fun j ↦ (forgetToModelCat V).obj (A j)
        let φ : L.Term (Σ j : J, A j) →[L] s.pt := Term.evalHom fun ⟨j, x⟩ ↦ (s.ι.app ⟨j⟩).hom x
        have hle : Quasivariety.coprodCong V.toQuasivariety algA ≤ Congruence.ker φ :=
          Quasivariety.qCong_le_ker_of_models
            ((V.toQuasivariety_models_iff s.pt).mpr s.pt.models) <|
            Congruence.conGen_le_iff.mpr <| by
              rintro _ _ ⟨j, n, f, x, rfl, rfl⟩
              exact ((s.ι.app ⟨j⟩).hom.map_fun f x).symm
        let descHom : (coprodObj V A : Type (max u w)) →[L] s.pt :=
          (Quasivariety.coprodCong V.toQuasivariety algA).lift φ hle
        ⟨descHom, continuous_of_finestTopStruct (L := L)
          (X := fun j ↦ (A j : Type (max u w))) (coprodInlFun V A) descHom
          fun j ↦ (s.ι.app ⟨j⟩).continuous_toFun⟩)
      (fun _ _ ↦ hom_ext fun _ ↦ rfl)
      (fun _ _ hm ↦ hom_ext fun q ↦ DFunLike.congr_fun
        (Congruence.hom_ext (c := Quasivariety.coprodCong V.toQuasivariety
          fun i ↦ (forgetToModelCat V).obj (A i))
          (Term.hom_ext fun ⟨j, x⟩ ↦ congr_hom (hm j) x)) q)

/-- `TopModelCat.{u, v, max u w} V` has all `(max u w)`-indexed coproducts. -/
instance hasCoproducts : HasCoproducts.{max u w} (TopModelCat.{u, v, max u w} V) :=
  hasCoproducts_of_colimit_cofans (fun A ↦ (coprodColimitCocone V A).cocone)
    (fun A ↦ (coprodColimitCocone V A).isColimit)

/-- `TopModelCat.{u, v, max u w} V` has coproducts of shape `J` for any `J : Type w`. -/
instance hasCoproductsOfShape (J : Type w) :
    HasCoproductsOfShape J (TopModelCat.{u, v, max u w} V) :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})

/-- `TopModelCat.{u, v, max u w} V` has all `(max u w)`-small colimits. -/
instance hasColimitsOfSize :
    HasColimitsOfSize.{max u w, max u w} (TopModelCat.{u, v, max u w} V) :=
  has_colimits_of_hasCoequalizers_and_coproducts

/-- `TopModelCat.{u, v, max u w} V` has all finite colimits. -/
instance hasFiniteColimits : HasFiniteColimits (TopModelCat.{u, v, max u w} V) :=
  hasFiniteColimits_of_hasColimitsOfSize (TopModelCat.{u, v, max u w} V)

/-- `TopModelCat.{u, v, max u w} V` has finite coproducts. -/
instance hasFiniteCoproducts : HasFiniteCoproducts (TopModelCat.{u, v, max u w} V) :=
  hasFiniteCoproducts_of_hasCoproducts.{max u w} (TopModelCat.{u, v, max u w} V)

/-- `TopModelCat.{u, v, max u w} V` has binary coproducts. -/
instance hasBinaryCoproducts : HasBinaryCoproducts (TopModelCat.{u, v, max u w} V) :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{max u w})

end AlgebraicColimits

/-! ### Borceux–Clementino Regularity and Protomodularity -/

section BorceuxClementino
variable {bt : L.BournTerms}

/-- Under `SatisfiesBournTerms V.toQuasivariety bt`, `c.toQuotient : A → c.Quotient` is open. -/
theorem isOpenMap_quotMk_of_satisfiesBournTerms (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    (A : TopModelCat.{u, v, w} V) (c : L.Congruence A) : IsOpenMap c.toQuotient :=
  c.isOpenMap_toQuotient_of_bournTerms
    (hbt.holdsIn A ((V.toQuasivariety_models_iff A).mpr A.models))

/-- Under `SatisfiesBournTerms V.toQuasivariety bt`, `c.toQuotient` is an open quotient map. -/
theorem isOpenQuotientMap_quotMk_of_satisfiesBournTerms
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) (A : TopModelCat.{u, v, w} V)
    (c : L.Congruence A) : IsOpenQuotientMap c.toQuotient :=
  c.isOpenQuotientMap_toQuotient_of_bournTerms
    (hbt.holdsIn A ((V.toQuasivariety_models_iff A).mpr A.models))

/-- Under `SatisfiesBournTerms V.toQuasivariety bt`, `c.Quotient` is a topological `L`-structure. -/
theorem isTopologicalStructure_quotient_of_satisfiesBournTerms
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) (A : TopModelCat.{u, v, w} V)
    (c : L.Congruence A) : IsTopologicalStructure L c.Quotient :=
  c.isTopologicalStructure_quotient_of_bournTerms
    (hbt.holdsIn A ((V.toQuasivariety_models_iff A).mpr A.models))

/-- Quotient object `A / c` in `TopModelCat V` carrying the standard quotient topology. -/
def quotientObj (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    (A : TopModelCat.{u, v, w} V) (c : L.Congruence A) : TopModelCat.{u, v, w} V :=
  @of _ V c.Quotient _ _ (isTopologicalStructure_quotient_of_satisfiesBournTerms hbt A c)
    (A.models.quotient c)

/-- Definitional equality for `TopModelCat.quotientObj`. -/
theorem quotientObj_def (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    (A : TopModelCat.{u, v, w} V) (c : L.Congruence A) : quotientObj hbt A c =
      @of _ V c.Quotient _ _ (isTopologicalStructure_quotient_of_satisfiesBournTerms hbt A c)
        (A.models.quotient c) := rfl

/-- Carrier coercion of `TopModelCat.quotientObj`. -/
@[simp, grind =] theorem coe_quotientObj (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    (A : TopModelCat.{u, v, w} V) (c : L.Congruence A) :
    (quotientObj hbt A c : Type w) = c.Quotient := rfl

/-- Canonical quotient morphism `A ⟶ quotientObj hbt A c` in `TopModelCat V`. -/
def quotientMk (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    (A : TopModelCat.{u, v, w} V) (c : L.Congruence A) : A ⟶ quotientObj hbt A c :=
  ofHom c.quotMk c.continuous_toQuotient

/-- Underlying homomorphism of `TopModelCat.quotientMk`. -/
@[simp, grind =] theorem quotientMk_hom (hbt : SatisfiesBournTerms V.toQuasivariety bt)
    (A : TopModelCat.{u, v, w} V) (c : L.Congruence A) :
    (quotientMk hbt A c).hom = c.quotMk := rfl

/-- Explicit colimit witness showing `(Congruence.ker f.hom).Quotient` with its standard quotient
topology is the coequalizer of the explicit kernel pair of `f : A ⟶ B`. -/
def quotientCoforkIsColimit (hbt : SatisfiesBournTerms V.toQuasivariety bt) (f : A ⟶ B) :
    IsColimit (Cofork.ofπ (quotientMk hbt A (Congruence.ker f.hom))
      (f := explicitPullbackFst f f) (g := explicitPullbackSnd f f)
      (hom_ext fun p ↦ Congruence.quotMk_eq_iff.mpr p.property)) := by
  let c := Congruence.ker f.hom
  have hle (s : Cofork (explicitPullbackFst f f) (explicitPullbackSnd f f)) :
      c ≤ Congruence.ker s.π.hom := fun x₁ x₂ hx ↦ congr_hom s.condition ⟨(x₁, x₂), hx⟩
  refine Cofork.IsColimit.mk _
    (fun s ↦ ofHom (c.lift s.π.hom (hle s))
      ((c.continuous_lift_iff s.π.hom (hle s)).mpr s.π.continuous_toFun))
    (fun _ ↦ hom_ext fun _ ↦ rfl)
    (fun _ _ hm ↦ hom_ext fun q ↦ Congruence.induction_on q fun x ↦ congr_hom hm x)

/-- Propositional form of `quotientCoforkIsColimit`: under `SatisfiesBournTerms`, the kernel-pair
coequalizer of `f` is realized by `(Congruence.ker f.hom).Quotient` with the quotient topology. -/
theorem isColimit_quotientCofork_of_satisfiesBournTerms
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) (f : A ⟶ B) :
    Nonempty (IsColimit (Cofork.ofπ (quotientMk hbt A (Congruence.ker f.hom))
      (f := explicitPullbackFst f f) (g := explicitPullbackSnd f f)
      (hom_ext fun p ↦ Congruence.quotMk_eq_iff.mpr p.property))) :=
  ⟨quotientCoforkIsColimit hbt f⟩

private theorem isOpenQuotientMap_explicitPullbackSnd {X Y S : TopModelCat.{u, v, w} V}
    (g : Y ⟶ S) (f : X ⟶ S) (hg : IsOpenQuotientMap g.hom) :
    IsOpenQuotientMap (explicitPullbackSnd g f).hom := by
  refine ⟨fun x ↦ ?_, (explicitPullbackSnd g f).continuous_toFun, fun W hW ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hg.surjective (f.hom x); exact ⟨⟨(y, x), hy⟩, rfl⟩
  · obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hW
    rw [isOpen_iff_forall_mem_open]; rintro x ⟨⟨⟨y, x'⟩, hgx⟩, hyxU, rfl⟩
    obtain ⟨U₁, U₂, hU₁, hU₂, hyU₁, hxU₂, hU₁₂⟩ := isOpen_prod_iff.mp hU y x' hyxU
    refine ⟨U₂ ∩ f.hom ⁻¹' (g.hom '' U₁), fun z ⟨hzU₂, y', hy'U₁, hy'z⟩ ↦
      ⟨⟨(y', z), hy'z⟩, hU₁₂ ⟨hy'U₁, hzU₂⟩, rfl⟩,
      hU₂.inter ((hg.isOpenMap U₁ hU₁).preimage f.continuous_toFun), hxU₂, y, hyU₁, hgx⟩

private theorem hom_realize_closed_top {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (φ : M →[L] N) (c : L.Term Empty) : φ (c.realize Empty.elim) = c.realize Empty.elim := by
  rw [← HomClass.realize_term φ]; congr 1; funext e; exact e.elim

variable [L.IsAlgebraic]

/-- **Borceux–Clementino characterization of regular epimorphisms**: under
`SatisfiesBournTerms V.toQuasivariety bt`, `f : A ⟶ B` is a regular epimorphism iff `f.hom` is
an open quotient map. -/
theorem isRegularEpi_iff_isOpenQuotientMap
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) (f : A ⟶ B) :
    IsRegularEpi f ↔ IsOpenQuotientMap f.hom := by
  refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
  · let re := h.regularEpi.some; have : Epi f := re.epi
    let c := Congruence.ker f.hom
    let Q := quotientObj hbt A c; let q : A ⟶ Q := quotientMk hbt A c
    have hw : re.left ≫ q = re.right ≫ q :=
      hom_ext fun w ↦ Congruence.quotMk_eq_iff.mpr (congr_hom re.w w)
    let s : B ⟶ Q := re.isColimit.desc (Cofork.ofπ q hw)
    have hfs : f ≫ s = q := Cofork.IsColimit.π_desc re.isColimit
    let ι : Q ⟶ B := ofHom (Congruence.kerLift f.hom)
      ((c.continuous_lift_iff f.hom le_rfl).mpr f.continuous_toFun)
    have hqι : q ≫ ι = f := hom_ext fun _ ↦ rfl
    have hsι : s ≫ ι = 𝟙 B :=
      (cancel_epi f).mp (by rw [← Category.assoc, hfs, hqι, Category.comp_id])
    have hιs : ι ≫ s = 𝟙 Q := hom_ext fun z ↦ Congruence.induction_on z fun a ↦
      congr_hom (by rw [← Category.assoc, hqι, hfs] : q ≫ ι ≫ s = q) a
    let e : Q ≅ B := ⟨ι, s, hιs, hsι⟩
    have hcomp : (⇑f.hom : A → B) = ⇑(homeomorphOfIso e) ∘ c.toQuotient := funext fun _ ↦ rfl
    rw [hcomp]
    exact (homeomorphOfIso e).isOpenQuotientMap.comp
      (isOpenQuotientMap_quotMk_of_satisfiesBournTerms hbt A c)
  · let r₁ := explicitPullbackFst f f; let r₂ := explicitPullbackSnd f f
    let e : (Congruence.ker f.hom).Quotient ≃[L] B :=
      Congruence.quotientKerEquivOfSurjective f.hom hf.surjective
    have hker (s : Cofork r₁ r₂) : Congruence.ker f.hom ≤ Congruence.ker s.π.hom :=
      fun x₁ x₂ hx ↦ congr_hom s.condition ⟨(x₁, x₂), hx⟩
    let descAlg (s : Cofork r₁ r₂) : B →[L] s.pt :=
      ((Congruence.ker f.hom).lift s.π.hom (hker s)).comp e.symm.toHom
    have hdesc_comp (s : Cofork r₁ r₂) : (⇑(descAlg s) ∘ ⇑f.hom) = ⇑s.π.hom := by
      funext x; change (Congruence.ker f.hom).lift s.π.hom (hker s) (e.symm (f.hom x)) = s.π.hom x
      rw [Congruence.quotientKerEquivOfSurjective_symm_apply]; rfl
    let desc (s : Cofork r₁ r₂) : B ⟶ s.pt := ofHom (descAlg s)
      (hf.continuous_comp_iff.mp (by rw [hdesc_comp s]; exact s.π.continuous_toFun))
    have hfac (s : Cofork r₁ r₂) : f ≫ desc s = s.π := hom_ext fun x ↦ congr_fun (hdesc_comp s) x
    exact ⟨⟨{
      W := explicitPullbackObj f f, left := r₁, right := r₂, w := hom_ext fun p ↦ p.property
      isColimit := Cofork.IsColimit.mk _ desc hfac fun s m hm ↦ hom_ext fun b ↦ by
        obtain ⟨a, rfl⟩ := hf.surjective b
        exact (congr_hom hm a).trans (congr_hom (hfac s) a).symm }⟩⟩

/-- Under `SatisfiesBournTerms V.toQuasivariety bt`, `f : A ⟶ B` is a regular epimorphism iff
`f.hom` is both open and surjective. -/
theorem isRegularEpi_iff_isOpenMap_and_surjective
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) (f : A ⟶ B) :
    IsRegularEpi f ↔ IsOpenMap f.hom ∧ Function.Surjective f.hom :=
  (isRegularEpi_iff_isOpenQuotientMap hbt f).trans
    ⟨fun h ↦ ⟨h.isOpenMap, h.surjective⟩, fun ⟨ho, hs⟩ ↦ ⟨hs, f.continuous_toFun, ho⟩⟩

/-- **Borceux–Clementino Regularity Theorem**: if an equational variety `V` over an algebraic
language `L` satisfies syntactic Bourn terms `bt`, then `Variety.TopModelCat.{u, v, w} V` is a
regular category in every carrier universe `w`. -/
theorem regular_of_satisfiesBournTerms (hbt : SatisfiesBournTerms V.toQuasivariety bt) :
    Regular (TopModelCat.{u, v, w} V) where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback {X Y Y' S f g f' g'} sq hg := by
        rw [MorphismProperty.regularEpi_iff, isRegularEpi_iff_isOpenQuotientMap hbt] at hg ⊢
        let e : explicitPullbackObj g f ≅ Y' :=
          (explicitPullbackIsLimit g f).conePointUniqueUpToIso sq.isLimit
        have hsnd : e.hom ≫ g' = explicitPullbackSnd g f :=
          (explicitPullbackIsLimit g f).conePointUniqueUpToIso_hom_comp sq.isLimit .right
        have hcomp : (⇑g'.hom : Y' → X) =
            ⇑(explicitPullbackSnd g f).hom ∘ ⇑(homeomorphOfIso e).symm := funext fun y ↦ by
          have hy := congr_hom hsnd ((homeomorphOfIso e).symm y)
          have hid : e.hom.hom ((homeomorphOfIso e).symm y) = y :=
            (homeomorphOfIso e).apply_symm_apply y
          change g'.hom (e.hom.hom ((homeomorphOfIso e).symm y)) = _ at hy
          rwa [hid] at hy
        rw [hcomp]
        exact (isOpenQuotientMap_explicitPullbackSnd g f hg).comp
          (homeomorphOfIso e).symm.isOpenQuotientMap }

private def explicitPullbackMap {E B : TopModelCat.{u, v, w} V} (f : E ⟶ B)
    {P R : PtCat B} (u : P ⟶ R) : explicitPullbackObj P.p f ⟶ explicitPullbackObj R.p f :=
  ofHom
    ⟨fun x ↦ ⟨(u.hom.hom x.val.1, x.val.2), (congr_hom u.w_p x.val.1).trans x.property⟩,
      fun op x ↦ Subtype.ext (Prod.ext (u.hom.hom.map_fun op fun i ↦ (x i).val.1) rfl),
      fun {_} r _ _ ↦ isEmptyElim r⟩
    (((u.hom.continuous_toFun.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)

private theorem isIso_explicitPullbackMap_of_isIso_pullback {E B : TopModelCat.{u, v, w} V}
    (f : E ⟶ B) {P R : PtCat B} (u : P ⟶ R) (hu : IsIso ((PtCat.pullback f).map u)) :
    IsIso (explicitPullbackMap f u) := by
  let g : Limits.pullback P.p f ⟶ Limits.pullback R.p f :=
    pullback.lift (pullback.fst P.p f ≫ u.hom) (pullback.snd P.p f)
      (by rw [Category.assoc, u.w_p, pullback.condition])
  let eP : explicitPullbackObj P.p f ≅ Limits.pullback P.p f :=
    (explicitPullbackIsLimit P.p f).conePointUniqueUpToIso (limit.isLimit _)
  let eR : explicitPullbackObj R.p f ≅ Limits.pullback R.p f :=
    (explicitPullbackIsLimit R.p f).conePointUniqueUpToIso (limit.isLimit _)
  have hfstP : eP.hom ≫ pullback.fst P.p f = explicitPullbackFst P.p f :=
    (explicitPullbackIsLimit P.p f).conePointUniqueUpToIso_hom_comp (limit.isLimit _) .left
  have hsndP : eP.hom ≫ pullback.snd P.p f = explicitPullbackSnd P.p f :=
    (explicitPullbackIsLimit P.p f).conePointUniqueUpToIso_hom_comp (limit.isLimit _) .right
  have hfstR : eR.hom ≫ pullback.fst R.p f = explicitPullbackFst R.p f :=
    (explicitPullbackIsLimit R.p f).conePointUniqueUpToIso_hom_comp (limit.isLimit _) .left
  have hsndR : eR.hom ≫ pullback.snd R.p f = explicitPullbackSnd R.p f :=
    (explicitPullbackIsLimit R.p f).conePointUniqueUpToIso_hom_comp (limit.isLimit _) .right
  have hsq : explicitPullbackMap f u ≫ eR.hom = eP.hom ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc, hfstR, Category.assoc, pullback.lift_fst, ← Category.assoc, hfstP]
      exact hom_ext fun _ ↦ rfl
    · rw [Category.assoc, hsndR, Category.assoc, pullback.lift_snd, hsndP]
      exact hom_ext fun _ ↦ rfl
  have : IsIso g := (PtCat.isIso_iff_isIso_hom ((PtCat.pullback f).map u)).mp hu
  have h1 : explicitPullbackMap f u = eP.hom ≫ g ≫ eR.inv := by
    rw [← Category.assoc, ← hsq, Category.assoc, eR.hom_inv_id, Category.comp_id]
  rw [h1]; infer_instance

/-- **Borceux–Clementino Protomodularity Theorem**: if an equational variety `V` over an algebraic
language `L` satisfies syntactic Bourn terms `bt`, then `Variety.TopModelCat.{u, v, w} V` is
Bourn-protomodular in every carrier universe `w`. -/
theorem isBournProtomodular_of_satisfiesBournTerms
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) :
    IsBournProtomodular (TopModelCat.{u, v, w} V) := by
  intro E B f; refine ⟨fun {P R} u hu ↦ ?_⟩
  have hpb_iso : IsIso (explicitPullbackMap f u) :=
    isIso_explicitPullbackMap_of_isIso_pullback f u hu
  have hP := hbt.holdsIn P.obj ((V.toQuasivariety_models_iff P.obj).mpr P.obj.models)
  have hR := hbt.holdsIn R.obj ((V.toQuasivariety_models_iff R.obj).mpr R.obj.models)
  have hB := hbt.holdsIn B ((V.toQuasivariety_models_iff B).mpr B.models)
  let pbInv := inv (explicitPullbackMap f u)
  have hpb_inj : Function.Injective (explicitPullbackMap f u).hom :=
    ((isIso_iff_isHomeomorph (explicitPullbackMap f u)).mp hpb_iso).injective
  have hpair_mem (i : Fin bt.arity) (y : R.obj) :
      R.p.hom ((bt.bin i).realize ![R.s.hom (R.p.hom y), y]) =
        f.hom ((bt.const i).realize Empty.elim) := by
    have hy₀ : R.p.hom (R.s.hom (R.p.hom y)) = R.p.hom y := congr_hom R.sec (R.p.hom y)
    rw [hom_realize_closed_top f.hom, ← HomClass.realize_term R.p.hom,
      Congruence.hom_comp_pair_top, hy₀, hB.bin_diag i (R.p.hom y)]
  let pair (i : Fin bt.arity) (y : R.obj) : explicitPullbackObj R.p f :=
    ⟨((bt.bin i).realize ![R.s.hom (R.p.hom y), y], (bt.const i).realize Empty.elim),
      hpair_mem i y⟩
  let vFun (y : R.obj) : P.obj :=
    bt.recon.realize (Fin.cons (P.s.hom (R.p.hom y)) fun i ↦ (pbInv.hom (pair i y)).val.1)
  have hv_cont : Continuous vFun := by
    refine bt.recon.continuous_realize fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
    · exact P.s.continuous_toFun.comp R.p.continuous_toFun
    · have hbin : Continuous fun y : R.obj ↦ (bt.bin i).realize ![R.s.hom (R.p.hom y), y] :=
        (bt.bin i).continuous_realize fun k ↦ by
          fin_cases k
          · exact R.s.continuous_toFun.comp R.p.continuous_toFun
          · exact continuous_id
      exact continuous_fst.comp (continuous_subtypeVal.comp (pbInv.continuous_toFun.comp
        ((hbin.prodMk continuous_const).subtype_mk _)))
  have h_right (y : R.obj) : u.hom.hom (vFun y) = y := by
    rw [← HomClass.realize_term u.hom.hom]
    have hvec : (⇑u.hom.hom ∘ Fin.cons (P.s.hom (R.p.hom y)) fun i ↦ (pbInv.hom (pair i y)).val.1) =
        Fin.cons (R.s.hom (R.p.hom y)) fun i ↦ (bt.bin i).realize ![R.s.hom (R.p.hom y), y] := by
      funext j; refine Fin.cases (congr_hom u.w_s (R.p.hom y)) (fun i ↦ ?_) j
      simp only [Function.comp_apply, Fin.cons_succ]
      exact congrArg (fun z : explicitPullbackObj R.p f ↦ z.val.1)
        (congr_hom (IsIso.inv_hom_id (f := explicitPullbackMap f u)) (pair i y))
    rw [hvec, hR.recon_eq (R.s.hom (R.p.hom y)) y]
  have hu_inj : Function.Injective u.hom.hom := fun x₁ x₂ hux ↦ by
    have hp : P.p.hom x₁ = P.p.hom x₂ := by
      rw [← congr_hom u.w_p x₁, ← congr_hom u.w_p x₂]; exact congrArg R.p.hom hux
    have hbin (i : Fin bt.arity) :
        (bt.bin i).realize ![x₁, x₂] = (bt.const i).realize Empty.elim := by
      let cE : E := (bt.const i).realize Empty.elim
      let cP : P.obj := (bt.const i).realize Empty.elim
      let a : P.obj := (bt.bin i).realize ![x₁, x₂]
      have hpa : P.p.hom a = f.hom cE := by
        rw [hom_realize_closed_top f.hom, ← HomClass.realize_term P.p.hom,
          Congruence.hom_comp_pair_top, ← hp, hB.bin_diag i (P.p.hom x₁)]
      have hpc : P.p.hom cP = f.hom cE := by
        rw [hom_realize_closed_top P.p.hom, hom_realize_closed_top f.hom]
      have hua : u.hom.hom a = u.hom.hom cP := by
        rw [hom_realize_closed_top u.hom.hom, ← HomClass.realize_term u.hom.hom,
          Congruence.hom_comp_pair_top, ← hux, hR.bin_diag i (u.hom.hom x₁)]
      exact congrArg (fun z ↦ z.val.1)
        (hpb_inj (a₁ := ⟨(a, cE), hpa⟩) (a₂ := ⟨(cP, cE), hpc⟩) (Subtype.ext (Prod.ext hua rfl)))
    have harg : (fun i ↦ (bt.bin i).realize ![x₁, x₂]) = (fun i ↦ (bt.bin i).realize ![x₁, x₁]) :=
      funext fun i ↦ (hbin i).trans (hP.bin_diag i x₁).symm
    calc x₁ = bt.recon.realize (Fin.cons x₁ fun i ↦ (bt.bin i).realize ![x₁, x₁]) :=
          (hP.recon_eq x₁ x₁).symm
      _ = bt.recon.realize (Fin.cons x₁ fun i ↦ (bt.bin i).realize ![x₁, x₂]) := by rw [harg]
      _ = x₂ := hP.recon_eq x₁ x₂
  have h_left (x : P.obj) : vFun (u.hom.hom x) = x := hu_inj (h_right (u.hom.hom x))
  have : IsIso u.hom := (isIso_iff_isHomeomorph u.hom).mpr
    (isHomeomorph_iff_exists_inverse.mpr ⟨u.hom.continuous_toFun, vFun, h_left, h_right, hv_cont⟩)
  exact PtCat.isIso_of_isIso_hom u

end BorceuxClementino
end TopModelCat
end Variety

/-! ### Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

private theorem nontrivial_topModelCat_of_nontrivial_carrier {L : Language.{u, v}}
    {V : L.Variety} {M : Type w} [L.Structure M] [TopologicalSpace M]
    [IsTopologicalStructure L M] [Nontrivial M] (hM : V.Models M) :
    Nontrivial (Variety.TopModelCat.{u, v, w} V) := by
  refine ⟨⟨Variety.TopModelCat.punitObj V, Variety.TopModelCat.of V M hM, fun h ↦ ?_⟩⟩
  have hcar : PUnit.{w + 1} = M := congrArg Variety.TopModelCat.carrier h
  have hsub : Subsingleton M := hcar ▸ (inferInstance : Subsingleton PUnit.{w + 1})
  obtain ⟨a, b, hab⟩ := exists_pair_ne M; exact hab (hsub.elim a b)

section PositiveWitnesses

/-- Local `Language.ring`-structure instance on `ULift.{w} ℤ`. -/
local instance instRingStructULiftIntTop : Language.ring.Structure (ULift.{w} ℤ) :=
  ringStructureOfRing (ULift.{w} ℤ)

/-- Local `subZeroLanguage`-structure instance on `ULift.{w} ℤ`. -/
local instance instSubZeroULiftIntTop : subZeroLanguage.Structure (ULift.{w} ℤ) :=
  subZeroStructureOfAddCommGroup (ULift.{w} ℤ)

/-- `Variety.TopModelCat.{0, 0, w} ringVariety` is nontrivial (`PUnit` and discrete `ULift ℤ`). -/
instance instNontrivialRingVarietyTopModelCat :
    Nontrivial (Variety.TopModelCat.{0, 0, w} ringVariety) := by
  let _ : TopologicalSpace (ULift.{w} ℤ) := ⊥; have : DiscreteTopology (ULift.{w} ℤ) := ⟨rfl⟩
  have : IsTopologicalStructure Language.ring (ULift.{w} ℤ) :=
    isTopologicalStructure_of_discreteTopology (ULift.{w} ℤ)
  exact nontrivial_topModelCat_of_nontrivial_carrier (M := ULift.{w} ℤ) uliftInt_models_ringVariety

/-- `Variety.TopModelCat.{0, 0, w} ringVariety` is regular in every universe `w`. -/
theorem ringVariety_topModelCat_regular :
    Regular (Variety.TopModelCat.{0, 0, w} ringVariety) :=
  Variety.TopModelCat.regular_of_satisfiesBournTerms ringVariety_satisfiesBournTerms

/-- `Variety.TopModelCat.{0, 0, w} ringVariety` is Bourn-protomodular in every universe `w`. -/
theorem ringVariety_topModelCat_isBournProtomodular :
    IsBournProtomodular (Variety.TopModelCat.{0, 0, w} ringVariety) :=
  Variety.TopModelCat.isBournProtomodular_of_satisfiesBournTerms ringVariety_satisfiesBournTerms

/-- `Variety.TopModelCat.{0, 0, w} subCancelVariety` is nontrivial (`PUnit` and `ULift ℤ`). -/
instance instNontrivialSubCancelVarietyTopModelCat :
    Nontrivial (Variety.TopModelCat.{0, 0, w} subCancelVariety) := by
  let _ : TopologicalSpace (ULift.{w} ℤ) := ⊥; have : DiscreteTopology (ULift.{w} ℤ) := ⟨rfl⟩
  have : IsTopologicalStructure subZeroLanguage (ULift.{w} ℤ) :=
    isTopologicalStructure_of_discreteTopology (ULift.{w} ℤ)
  exact nontrivial_topModelCat_of_nontrivial_carrier (M := ULift.{w} ℤ)
    models_subCancelVariety_uliftInt

/-- `Variety.TopModelCat.{0, 0, w} subCancelVariety` is regular in every universe `w`. -/
theorem subCancelVariety_topModelCat_regular :
    Regular (Variety.TopModelCat.{0, 0, w} subCancelVariety) :=
  Variety.TopModelCat.regular_of_satisfiesBournTerms subCancelVariety_satisfiesBournTerms

/-- `Variety.TopModelCat.{0, 0, w} subCancelVariety` is Bourn-protomodular in every universe `w`. -/
theorem subCancelVariety_topModelCat_isBournProtomodular :
    IsBournProtomodular (Variety.TopModelCat.{0, 0, w} subCancelVariety) :=
  Variety.TopModelCat.isBournProtomodular_of_satisfiesBournTerms
    subCancelVariety_satisfiesBournTerms

/-- Positive non-vacuity witness: there exists a variety over `Language.ring` whose category of
topological models is nontrivial, regular, and Bourn-protomodular in every universe `w`. -/
theorem exists_nontrivial_variety_topModelCat_regular_protomodular :
    ∃ V : Language.ring.Variety,
      Nontrivial (Variety.TopModelCat.{0, 0, w} V) ∧
        Nonempty (Regular (Variety.TopModelCat.{0, 0, w} V)) ∧
        IsBournProtomodular (Variety.TopModelCat.{0, 0, w} V) :=
  ⟨ringVariety, inferInstance, ⟨ringVariety_topModelCat_regular⟩,
    ringVariety_topModelCat_isBournProtomodular⟩

end PositiveWitnesses

section NegativeWitnesses

/-- `Variety.TopModelCat.{0, 0, w} emptyVariety` is nontrivial (`PUnit` and `ULift Bool`). -/
instance instNontrivialEmptyVarietyTopModelCat :
    Nontrivial (Variety.TopModelCat.{0, 0, w} emptyVariety) := by
  let _ : Language.empty.Structure (ULift.{w} Bool) := Language.emptyStructure
  let _ : TopologicalSpace (ULift.{w} Bool) := ⊥; have : DiscreteTopology (ULift.{w} Bool) := ⟨rfl⟩
  have : IsTopologicalStructure Language.empty (ULift.{w} Bool) :=
    isTopologicalStructure_of_discreteTopology (ULift.{w} Bool)
  exact nontrivial_topModelCat_of_nontrivial_carrier (M := ULift.{w} Bool)
    fun _ he ↦ False.elim he

/-- Negative witness: `Variety.TopModelCat.{0, 0, w} emptyVariety` is NOT Bourn-protomodular in
any carrier universe `w` (pulling back `PUnit ⟶ ULift Bool` along `PEmpty ⟶ PUnit` yields an
isomorphism of empty spaces, while `PUnit ⟶ ULift Bool` is not surjective). -/
theorem not_isBournProtomodular_emptyVariety_topModelCat :
    ¬ IsBournProtomodular (Variety.TopModelCat.{0, 0, w} emptyVariety) := by
  intro hPM
  let _ : Language.empty.Structure PEmpty.{w + 1} := Language.emptyStructure
  let _ : Language.empty.Structure (ULift.{w} Bool) := Language.emptyStructure
  let E : Variety.TopModelCat.{0, 0, w} emptyVariety :=
    @Variety.TopModelCat.of _ emptyVariety PEmpty.{w + 1} _ ⊥ (isTopologicalStructure_bot _)
      fun _ he ↦ False.elim he
  let B := Variety.TopModelCat.punitObj.{0, 0, w} emptyVariety
  let RObj : Variety.TopModelCat.{0, 0, w} emptyVariety :=
    @Variety.TopModelCat.of _ emptyVariety (ULift.{w} Bool) _ ⊥ (isTopologicalStructure_bot _)
      fun _ he ↦ False.elim he
  let f : E ⟶ B := Variety.TopModelCat.ofHom
    ⟨PEmpty.elim, fun {_} f _ ↦ f.elim, fun {_} r _ ↦ r.elim⟩ continuous_bot
  let pR : RObj ⟶ B := Variety.TopModelCat.ofHom
    ⟨fun _ ↦ PUnit.unit, fun {_} f _ ↦ f.elim, fun {_} r _ ↦ r.elim⟩ continuous_const
  let sR : B ⟶ RObj := Variety.TopModelCat.ofHom
    ⟨fun _ ↦ ULift.up true, fun {_} f _ ↦ f.elim, fun {_} r _ ↦ r.elim⟩ continuous_const
  let P : PtCat B := ⟨B, 𝟙 B, 𝟙 B, Category.id_comp _⟩
  let R : PtCat B := ⟨RObj, pR, sR, Variety.TopModelCat.hom_ext fun _ ↦ rfl⟩
  let u : P ⟶ R := ⟨sR, Variety.TopModelCat.hom_ext fun _ ↦ rfl, rfl⟩
  have hpb_iso : IsIso ((PtCat.pullback f).map u) := by
    have hE_src : IsEmpty (Limits.pullback P.p f).carrier :=
      ⟨fun z ↦ ((pullback.snd P.p f).hom z).elim⟩
    have hE_tgt : IsEmpty (Limits.pullback R.p f).carrier :=
      ⟨fun z ↦ ((pullback.snd R.p f).hom z).elim⟩
    have : IsIso ((PtCat.pullback f).map u).hom :=
      (Variety.TopModelCat.isIso_iff_isHomeomorph _).mpr <|
        isHomeomorph_iff_exists_inverse.mpr
          ⟨((PtCat.pullback f).map u).hom.continuous_toFun, fun z ↦ hE_tgt.elim z,
            fun x ↦ hE_src.elim x, fun y ↦ hE_tgt.elim y, continuous_def.mpr fun _ _ ↦ by
              convert isOpen_empty
              exact Set.eq_empty_iff_forall_notMem.mpr fun z _ ↦ hE_tgt.elim z⟩
    exact PtCat.isIso_of_isIso_hom ((PtCat.pullback f).map u)
  have : (PtCat.pullback f).ReflectsIsomorphisms := hPM f
  have hu_iso : IsIso u := isIso_of_reflects_iso u (PtCat.pullback f)
  have hsurj : Function.Surjective sR.hom :=
    ((Variety.TopModelCat.isIso_iff_isHomeomorph sR).mp
      ((PtCat.isIso_iff_isIso_hom u).mp hu_iso)).surjective
  obtain ⟨_, hfalse⟩ := hsurj (ULift.up false)
  exact Bool.noConfusion (congrArg ULift.down hfalse)

/-- Sharpness witness for `Congruence.isOpenMap_toQuotient_of_bournTerms`: over `Language.empty`
(no Bourn terms), there exists a topological structure on `Fin 3` and a congruence `c` whose
canonical quotient map `c.toQuotient` is NOT open (`{1}` is open while its saturation `{0, 1}` is
not open). -/
theorem exists_not_isOpenMap_toQuotient_empty :
    ∃ (t : TopologicalSpace (Fin 3))
      (_ : @IsTopologicalStructure Language.empty (Fin 3) Language.emptyStructure t)
      (c : @Congruence Language.empty (Fin 3) Language.emptyStructure),
      ¬ @IsOpenMap (Fin 3)
        (@Congruence.Quotient Language.empty (Fin 3) Language.emptyStructure c) t
        (@Congruence.instTopologicalSpaceQuotient Language.empty (Fin 3) Language.emptyStructure
          t c)
        (@Congruence.toQuotient Language.empty (Fin 3) Language.emptyStructure c) := by
  let _ : Language.empty.Structure (Fin 3) := Language.emptyStructure
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let t : TopologicalSpace (Fin 3) :=
    { IsOpen s := (0 : Fin 3) ∉ s ∨ s = Set.univ
      isOpen_univ := Or.inr rfl
      isOpen_inter := by
        rintro s₁ s₂ (h₁ | rfl) (h₂ | rfl)
        · exact Or.inl fun h ↦ h₁ h.1
        · exact Or.inl fun h ↦ h₁ h.1
        · exact Or.inl fun h ↦ h₂ h.2
        · exact Or.inr (Set.univ_inter _)
      isOpen_sUnion := fun S hS ↦ by
        by_cases hu : Set.univ ∈ S
        · exact Or.inr (Set.eq_univ_of_subset (Set.subset_sUnion_of_mem hu) rfl)
        · exact Or.inl fun h ↦ let ⟨s, hsS, h0s⟩ := Set.mem_sUnion.mp h
            (hS s hsS).elim (fun h0 ↦ h0 h0s) (fun hsu ↦ hu (hsu ▸ hsS)) }
  let g : Fin 3 →[Language.empty] Fin 2 := ⟨![0, 0, 1], fun {_} f _ ↦ f.elim, fun {_} r _ ↦ r.elim⟩
  let c := Congruence.ker g
  refine ⟨t, ⟨fun {_} f ↦ f.elim⟩, c, fun hopen ↦ ?_⟩
  have hsat : @IsOpen (Fin 3) t (c.toQuotient ⁻¹' (c.toQuotient '' {1})) :=
    hopen {1} (Or.inl (by decide))
  rcases hsat with h0 | huniv
  · exact h0 ⟨1, rfl, Congruence.toQuotient_eq_iff.mpr (by decide : g 1 = g 0)⟩
  · have h2 : (2 : Fin 3) ∈ c.toQuotient ⁻¹' (c.toQuotient '' {1}) := by rw [huniv]; trivial
    obtain ⟨x, hx, hxc⟩ := h2; have hx1 : x = 1 := hx; subst hx1
    exact (by decide : g 1 ≠ g 2) (Congruence.toQuotient_eq_iff.mp hxc)

end NegativeWitnesses
end Witnesses

end FirstOrder.Language
