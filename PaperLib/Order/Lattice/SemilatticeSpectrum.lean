module

public import PaperLib.Order.Heyting.Subdirect
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Basic

import Mathlib.Order.Zorn

/-!
# Irreducible Filter Spectrum of a Meet-Semilattice with Top and $S$-Spaces

Topological duality foundations for meet-semilattices with top (`[SemilatticeInf A] [OrderTop A]`)
following Celani and González (*A Categorical Duality for Semilattices and Lattices*, Appl.
Categor. Struct. 28 (2020), 853–875): filter-ideal family separation, the spectrum
`Order.SemilatticeSpectrum A`, $S$-spaces `Order.SSpace`, dual meet-semilattice
`Order.SSpace.DualSemilattice`, spectral representation `Order.SemilatticeSpectrum.dualSSpace`
and `Order.SemilatticeSpectrum.betaOrderIso`, evaluation homeomorphism
`Order.SSpace.evalHomeomorph`, and bijective transport `Order.SSpace.ofBijective` (all under
standard Lean axioms).

## References

* B. Gimenez, G. Pelaitay, W. Zuluaga, *A Stone-type duality for semilattices with adjunctions*,
  arXiv:2412.02063 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Order

section FilterIdealDefs
variable {A : Type*} [SemilatticeInf A]

/-- `J : Set A` is a filter-ideal family relative to `F : Order.PFilter A`. -/
@[expose] def IsFilterIdealFamily (F : PFilter A) (J : Set A) : Prop :=
  J.Nonempty ∧ ∀ ⦃a⦄, a ∈ J → ∀ ⦃b⦄, b ∈ J → ∃ h ∈ F, ∃ c ∈ J, a ⊓ h ≤ c ∧ b ⊓ h ≤ c

/-- Definitional unfolding of `Order.IsFilterIdealFamily`. -/
theorem isFilterIdealFamily_def (F : PFilter A) (J : Set A) :
    IsFilterIdealFamily F J = (J.Nonempty ∧
      ∀ ⦃a⦄, a ∈ J → ∀ ⦃b⦄, b ∈ J → ∃ h ∈ F, ∃ c ∈ J, a ⊓ h ≤ c ∧ b ⊓ h ≤ c) := rfl

lemma isFilterIdealFamily_iff {F : PFilter A} {J : Set A} :
    IsFilterIdealFamily F J ↔ J.Nonempty ∧
      ∀ ⦃a⦄, a ∈ J → ∀ ⦃b⦄, b ∈ J → ∃ h ∈ F, ∃ c ∈ J, a ⊓ h ≤ c ∧ b ⊓ h ≤ c := Iff.rfl

end FilterIdealDefs

section FilterIdealSep
variable {A : Type*} [SemilatticeInf A] [OrderTop A]

/-- Every singleton `{a}` is a filter-ideal family relative to any order filter `F`. -/
theorem isFilterIdealFamily_singleton (F : PFilter A) (a : A) : IsFilterIdealFamily F {a} :=
  ⟨Set.singleton_nonempty a, fun _ hx _ hy ↦
    ⟨⊤, F.top_mem, a, rfl, hx ▸ inf_le_left, hy ▸ inf_le_left⟩⟩

/-- Zorn separation: a filter-ideal family `J` disjoint from `F` avoids a meet-irreducible
`P ≥ F`. -/
theorem exists_infIrred_pfilter_disjoint {F : PFilter A} {J : Set A}
    (hJ : IsFilterIdealFamily F J) (hdisj : Disjoint (F : Set A) J) :
    ∃ P : PFilter A, InfIrred P ∧ F ≤ P ∧ Disjoint (P : Set A) J := by
  let S : Set (PFilter A) := {G | F ≤ G ∧ Disjoint (G : Set A) J}
  obtain ⟨P, hFP, hmax⟩ := zorn_le_nonempty₀ S (fun c hc hchain G₀ hG₀ ↦ by
    refine ⟨PFilter.chainUnion hchain ⟨G₀, hG₀⟩, ⟨(hc hG₀).1.trans fun _ ha ↦
      (PFilter.mem_chainUnion hchain ⟨G₀, hG₀⟩).mpr ⟨G₀, hG₀, ha⟩,
      Set.disjoint_left.mpr fun a ha haJ ↦ ?_⟩,
      fun G hG _ ha ↦ (PFilter.mem_chainUnion hchain ⟨G₀, hG₀⟩).mpr ⟨G, hG, ha⟩⟩
    obtain ⟨G, hG, haG⟩ := (PFilter.mem_chainUnion hchain ⟨G₀, hG₀⟩).mp ha
    exact Set.disjoint_left.mp (hc hG).2 haG haJ) F ⟨le_rfl, hdisj⟩
  have hPdisj : Disjoint (P : Set A) J := hmax.prop.2
  have hPne : P ≠ ⊤ := fun htop ↦ let ⟨j, hj⟩ := hJ.1
    Set.disjoint_left.mp hPdisj (htop ▸ PFilter.mem_top j) hj
  refine ⟨P, ⟨fun hPmax ↦ hPne (top_unique (hPmax le_top)), fun F₁ F₂ hinf ↦ ?_⟩, hFP, hPdisj⟩
  by_contra hnot; push Not at hnot
  have hlt₁ : P < F₁ := lt_of_le_of_ne (hinf ▸ inf_le_left) hnot.1.symm
  have hlt₂ : P < F₂ := lt_of_le_of_ne (hinf ▸ inf_le_right) hnot.2.symm
  obtain ⟨a, haF₁, haJ⟩ := Set.not_disjoint_iff.mp fun hd ↦
    not_le_of_gt hlt₁ (hmax.le_of_ge ⟨hFP.trans hlt₁.le, hd⟩ hlt₁.le)
  obtain ⟨b, hbF₂, hbJ⟩ := Set.not_disjoint_iff.mp fun hd ↦
    not_le_of_gt hlt₂ (hmax.le_of_ge ⟨hFP.trans hlt₂.le, hd⟩ hlt₂.le)
  obtain ⟨h, hhF, c, hcJ, hac, hbc⟩ := hJ.2 haJ hbJ
  exact Set.disjoint_left.mp hPdisj (hinf ▸ PFilter.mem_inf.mpr
    ⟨F₁.mem_of_le hac (F₁.inf_mem haF₁ (hlt₁.le (hFP hhF))),
     F₂.mem_of_le hbc (F₂.inf_mem hbF₂ (hlt₂.le (hFP hhF)))⟩) hcJ

/-- Every order filter `F` avoiding `a` extends to a meet-irreducible `P ≥ F` avoiding `a`. -/
theorem exists_infIrred_pfilter_notMem {F : PFilter A} {a : A} (ha : a ∉ F) :
    ∃ P : PFilter A, InfIrred P ∧ F ≤ P ∧ a ∉ P := by
  obtain ⟨P, hP, hFP, hdisj⟩ := exists_infIrred_pfilter_disjoint
    (isFilterIdealFamily_singleton F a) (Set.disjoint_singleton_right.mpr ha)
  exact ⟨P, hP, hFP, Set.disjoint_singleton_right.mp hdisj⟩

/-- If `¬ a ≤ b`, there is a meet-irreducible order filter containing `a` and avoiding `b`. -/
theorem exists_infIrred_pfilter_separating {a b : A} (hab : ¬ a ≤ b) :
    ∃ P : PFilter A, InfIrred P ∧ a ∈ P ∧ b ∉ P := by
  obtain ⟨P, hP, hle, hbP⟩ := exists_infIrred_pfilter_notMem
    (F := PFilter.principal a) (fun h ↦ hab (PFilter.mem_principal.mp h))
  exact ⟨P, hP, PFilter.principal_le_iff.mp hle, hbP⟩

end FilterIdealSep

/-- The meet-irreducible order-filter spectrum of a meet-semilattice with top `A`. -/
@[expose] def SemilatticeSpectrum (A : Type u) [SemilatticeInf A] [OrderTop A] : Type u :=
  {P : PFilter A // InfIrred P}

namespace SemilatticeSpectrum

variable {A : Type u} [SemilatticeInf A] [OrderTop A]

/-- Construct a point of `Order.SemilatticeSpectrum A` from a meet-irreducible order filter. -/
@[expose] def mk (P : PFilter A) (hP : InfIrred P) : SemilatticeSpectrum A := ⟨P, hP⟩

/-- Underlying order filter of a point of `Order.SemilatticeSpectrum A`. -/
@[expose] def toPFilter (P : SemilatticeSpectrum A) : PFilter A := P.val

/-- Proof that `P.toPFilter` is meet-irreducible. -/
theorem infIrred (P : SemilatticeSpectrum A) : InfIrred P.toPFilter := P.property

/-- `SetLike` instance viewing each point `P : Order.SemilatticeSpectrum A` as a subset of `A`. -/
instance instSetLike : SetLike (SemilatticeSpectrum A) A where
  coe P := (P.val : Set A)
  coe_injective _ _ h := Subtype.ext (PFilter.ext _ _ h)

@[ext] lemma ext {P Q : SemilatticeSpectrum A} (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q := SetLike.ext h

@[simp] lemma toPFilter_mk (P : PFilter A) (hP : InfIrred P) : (mk P hP).toPFilter = P := rfl

@[simp] lemma mem_mk {P : PFilter A} {hP : InfIrred P} {a : A} : a ∈ mk P hP ↔ a ∈ P := Iff.rfl

@[simp] lemma mem_toPFilter {P : SemilatticeSpectrum A} {a : A} : a ∈ P.toPFilter ↔ a ∈ P := Iff.rfl

@[simp] lemma coe_toPFilter (P : SemilatticeSpectrum A) : (P.toPFilter : Set A) = P := rfl

/-- Equality of spectrum points reduces to equality of underlying `Order.PFilter`s. -/
theorem ext_toPFilter {P Q : SemilatticeSpectrum A} (h : P.toPFilter = Q.toPFilter) : P = Q :=
  ext fun a ↦ by simp only [← mem_toPFilter, h]

@[simp] lemma top_mem (P : SemilatticeSpectrum A) : (⊤ : A) ∈ P := P.val.top_mem

@[simp] lemma inf_mem_iff (P : SemilatticeSpectrum A) {a b : A} :
    a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P := PFilter.inf_mem_iff

/-- Upward closure of elements in a point of `Order.SemilatticeSpectrum A`. -/
theorem mem_of_le {P : SemilatticeSpectrum A} {a b : A} (hab : a ≤ b) (ha : a ∈ P) : b ∈ P :=
  P.val.mem_of_le hab ha

/-- Every point of `Order.SemilatticeSpectrum A` omits at least one element of `A`. -/
theorem exists_notMem (P : SemilatticeSpectrum A) : ∃ a : A, a ∉ P := by
  by_contra h; push Not at h
  exact P.property.ne_top (PFilter.ext _ _ (Set.eq_univ_iff_forall.mpr h))

/-- Canonical Stone-type evaluation map `beta a = {P | a ∈ P}` on `SemilatticeSpectrum A`. -/
@[expose] def beta (a : A) : Set (SemilatticeSpectrum A) := {P | a ∈ P}

/-- Definitional unfolding of `Order.SemilatticeSpectrum.beta`. -/
theorem beta_def (a : A) : beta a = {P : SemilatticeSpectrum A | a ∈ P} := rfl

@[simp] lemma mem_beta {a : A} {P : SemilatticeSpectrum A} : P ∈ beta a ↔ a ∈ P := Iff.rfl

@[simp] lemma beta_top : beta (⊤ : A) = Set.univ := Set.eq_univ_iff_forall.mpr fun P ↦ P.top_mem

@[simp] lemma beta_inf (a b : A) : beta (a ⊓ b) = beta a ∩ beta b := by ext P; simp

@[simp] lemma beta_subset_beta_iff {a b : A} : beta a ⊆ beta b ↔ a ≤ b := by
  refine ⟨fun hsub ↦ ?_, fun hab P ha ↦ P.mem_of_le hab ha⟩
  by_contra hnot
  obtain ⟨P, hP, haP, hbP⟩ := exists_infIrred_pfilter_separating hnot
  exact hbP (hsub (show mk P hP ∈ beta a from haP))

/-- Injectivity of the representation map `beta : A → Set (SemilatticeSpectrum A)`. -/
theorem beta_injective : Function.Injective (beta (A := A)) := fun _ _ h ↦
  le_antisymm (beta_subset_beta_iff.mp h.subset) (beta_subset_beta_iff.mp h.superset)

@[simp] lemma beta_eq_beta_iff {a b : A} : beta a = beta b ↔ a = b := beta_injective.eq_iff

section Topology
variable (A)
/-- Subbasic open sets `(beta a)ᶜ` defining the spectral topology on `SemilatticeSpectrum A`. -/
@[expose] def subbasicOpens : Set (Set (SemilatticeSpectrum A)) := Set.range fun a : A ↦ (beta a)ᶜ

/-- Definitional unfolding of `Order.SemilatticeSpectrum.subbasicOpens`. -/
theorem subbasicOpens_def : subbasicOpens A = Set.range fun a : A ↦ (beta a)ᶜ := rfl

@[simp] lemma mem_subbasicOpens_iff {U : Set (SemilatticeSpectrum A)} :
    U ∈ subbasicOpens A ↔ ∃ a : A, (beta a)ᶜ = U := Iff.rfl

/-- Spectral topology on `Order.SemilatticeSpectrum A`, generated by `subbasicOpens A`. -/
instance instTopologicalSpace : TopologicalSpace (SemilatticeSpectrum A) :=
  TopologicalSpace.generateFrom (subbasicOpens A)

/-- Definitional characterization of the spectral topology on `SemilatticeSpectrum A`. -/
theorem topologicalSpace_eq_generateFrom :
    (inferInstance : TopologicalSpace (SemilatticeSpectrum A)) =
      TopologicalSpace.generateFrom (subbasicOpens A) := rfl
end Topology
end SemilatticeSpectrum

/-- Family of complements `{A | ∃ U ∈ K, A = Uᶜ}` of a subbase `K` (denoted $S(X)$). -/
@[expose] def subbasicCompls {X : Type*} (K : Set (Set X)) : Set (Set X) :=
  {A | ∃ U ∈ K, A = Uᶜ}

/-- Definitional unfolding of `Order.subbasicCompls`. -/
theorem subbasicCompls_def {X : Type*} (K : Set (Set X)) :
    subbasicCompls K = {A | ∃ U ∈ K, A = Uᶜ} := rfl

@[simp] lemma mem_subbasicCompls_iff {X : Type*} {K : Set (Set X)} {A : Set X} :
    A ∈ subbasicCompls K ↔ Aᶜ ∈ K :=
  ⟨fun ⟨U, hU, hAU⟩ ↦ by simpa [hAU] using hU, fun h ↦ ⟨Aᶜ, h, (compl_compl A).symm⟩⟩

lemma compl_mem_subbasicCompls_iff {X : Type*} {K : Set (Set X)} {U : Set X} :
    Uᶜ ∈ subbasicCompls K ↔ U ∈ K := by simp

/-- Closure system `subbasicCloseds K` ($C_{\mathcal{K}}(X)$) of intersections from
`subbasicCompls K`. -/
@[expose] def subbasicCloseds {X : Type*} (K : Set (Set X)) : Set (Set X) :=
  {Y | ∃ A ⊆ subbasicCompls K, Y = ⋂₀ A}

/-- Definitional unfolding of `Order.subbasicCloseds`. -/
theorem subbasicCloseds_def {X : Type*} (K : Set (Set X)) :
    subbasicCloseds K = {Y | ∃ A ⊆ subbasicCompls K, Y = ⋂₀ A} := rfl

/-- Membership characterization of `Order.subbasicCloseds`. -/
theorem mem_subbasicCloseds_iff {X : Type*} {K : Set (Set X)} {Y : Set X} :
    Y ∈ subbasicCloseds K ↔ ∃ A ⊆ subbasicCompls K, Y = ⋂₀ A := Iff.rfl

/-- Every subbasic complement belongs to `subbasicCloseds K`. -/
theorem subbasicCompls_subset_subbasicCloseds {X : Type*} (K : Set (Set X)) :
    subbasicCompls K ⊆ subbasicCloseds K := fun A hA ↦
  ⟨{A}, Set.singleton_subset_iff.mpr hA, (Set.sInter_singleton A).symm⟩

/-- `Set.univ` belongs to `subbasicCloseds K` as the empty intersection. -/
theorem univ_mem_subbasicCloseds {X : Type*} (K : Set (Set X)) :
    Set.univ ∈ subbasicCloseds K := ⟨∅, Set.empty_subset _, Set.sInter_empty.symm⟩

/-- Any intersection of a subfamily of `subbasicCompls K` lies in `subbasicCloseds K`. -/
theorem sInter_mem_subbasicCloseds {X : Type*} {K : Set (Set X)} {A : Set (Set X)}
    (hA : A ⊆ subbasicCompls K) : ⋂₀ A ∈ subbasicCloseds K := ⟨A, hA, rfl⟩

/-- A nonempty family `Z` is a $Y$-family relative to `K` and `Y`. -/
@[expose] def IsYFamily {X : Type*} (K : Set (Set X)) (Y : Set X) (Z : Set (Set X)) : Prop :=
  Z.Nonempty ∧ ∀ ⦃A⦄, A ∈ Z → ∀ ⦃B⦄, B ∈ Z →
    ∃ H ∈ subbasicCompls K, ∃ C ∈ Z, Y ⊆ H ∧ A ∩ H ⊆ C ∧ B ∩ H ⊆ C

/-- Definitional unfolding of `Order.IsYFamily`. -/
theorem isYFamily_def {X : Type*} (K : Set (Set X)) (Y : Set X) (Z : Set (Set X)) :
    IsYFamily K Y Z = (Z.Nonempty ∧ ∀ ⦃A⦄, A ∈ Z → ∀ ⦃B⦄, B ∈ Z →
      ∃ H ∈ subbasicCompls K, ∃ C ∈ Z, Y ⊆ H ∧ A ∩ H ⊆ C ∧ B ∩ H ⊆ C) := rfl

lemma isYFamily_iff {X : Type*} {K : Set (Set X)} {Y : Set X} {Z : Set (Set X)} :
    IsYFamily K Y Z ↔ Z.Nonempty ∧ ∀ ⦃A⦄, A ∈ Z → ∀ ⦃B⦄, B ∈ Z →
      ∃ H ∈ subbasicCompls K, ∃ C ∈ Z, Y ⊆ H ∧ A ∩ H ⊆ C ∧ B ∩ H ⊆ C := Iff.rfl

/-- An $S$-space (Celani–González): a $T_0$ space with a compact-open subbase closed under
finite unions, covering `X`, and satisfying intersection separation and $Y$-family compactness. -/
structure SSpace (X : Type u) [t : TopologicalSpace X] where
  /-- Distinguished open subbase of the $S$-space. -/
  subbase : Set (Set X)
  /-- The topology `t` is generated by `subbase`. -/
  eq_generateFrom : t = TopologicalSpace.generateFrom subbase
  /-- Separation axiom $T_0$. -/
  t0 : T0Space X
  /-- The subbase covers the underlying space. -/
  sUnion_subbase : ⋃₀ subbase = Set.univ
  /-- Every subbase member is compact. -/
  isCompact_mem : ∀ ⦃U⦄, U ∈ subbase → IsCompact U
  /-- The subbase is closed under binary unions. -/
  union_mem : ∀ ⦃U V⦄, U ∈ subbase → V ∈ subbase → U ∪ V ∈ subbase
  /-- The empty set belongs to the subbase. -/
  empty_mem : ∅ ∈ subbase
  /-- Intersection separation axiom for subbasic open sets. -/
  sep_inter : ∀ ⦃U⦄, U ∈ subbase → ∀ ⦃V⦄, V ∈ subbase → ∀ ⦃x⦄, x ∈ U ∩ V →
    ∃ W ∈ subbase, ∃ D ∈ subbase, x ∉ W ∧ x ∈ D ∧ D ⊆ (U ∩ V) ∪ W
  /-- Compactness for $Y$-families. -/
  compact_yFamily : ∀ ⦃Y⦄, Y ∈ subbasicCloseds subbase →
    ∀ ⦃J : Set (Set X)⦄, J ⊆ subbasicCompls subbase → IsYFamily subbase Y J →
      (∀ A ∈ J, (Y ∩ Aᶜ).Nonempty) → (Y ∩ ⋂ A ∈ J, Aᶜ).Nonempty

namespace SSpace

section Basic
variable {X : Type u} [t : TopologicalSpace X] (S : SSpace X)
/-- Every member of `S.subbase` is open in `X`. -/
theorem isOpen_of_mem_subbase {U : Set X} (hU : U ∈ S.subbase) : IsOpen U := by
  rw [S.eq_generateFrom]; exact TopologicalSpace.isOpen_generateFrom_of_mem hU

/-- Every member of `subbasicCompls S.subbase` is closed in `X`. -/
theorem isClosed_of_mem_subbasicCompls {A : Set X} (hA : A ∈ subbasicCompls S.subbase) :
    IsClosed A := isOpen_compl_iff.mp (S.isOpen_of_mem_subbase (mem_subbasicCompls_iff.mp hA))

/-- Every member of `subbasicCloseds S.subbase` is closed in `X`. -/
theorem isClosed_of_mem_subbasicCloseds {Y : Set X} (hY : Y ∈ subbasicCloseds S.subbase) :
    IsClosed Y :=
  let ⟨_, hA, h⟩ := hY; h ▸ isClosed_sInter fun _ hB ↦ S.isClosed_of_mem_subbasicCompls (hA hB)

/-- Specialization order on an $S$-space via subbasic closed sets. -/
theorem mem_closure_singleton_iff {x y : X} :
    y ∈ closure ({x} : Set X) ↔ ∀ A ∈ subbasicCompls S.subbase, x ∈ A → y ∈ A := by
  refine ⟨fun hy A hA hxA ↦ (S.isClosed_of_mem_subbasicCompls hA).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hxA) hy, fun h ↦ ?_⟩
  rw [mem_closure_iff]; intro U hU hyU; rw [S.eq_generateFrom] at hU
  suffices x ∈ U from ⟨x, this, rfl⟩
  induction hU with
  | basic V hV => by_contra hxV; exact h Vᶜ (compl_mem_subbasicCompls_iff.mpr hV) hxV hyU
  | univ => trivial
  | inter _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ hyU.1, ih₂ hyU.2⟩
  | sUnion _ _ ih => obtain ⟨V, hVS, hyV⟩ := hyU; exact ⟨V, hVS, ih V hVS hyV⟩
end Basic

/-- The dual meet-semilattice with top `S.DualSemilattice` of subbasic complements. -/
abbrev DualSemilattice {X : Type u} [TopologicalSpace X] (S : SSpace X) : Type u :=
  {A : Set X // A ∈ subbasicCompls S.subbase}

namespace DualSemilattice
variable {X : Type u} [TopologicalSpace X] {S : SSpace X}
/-- `SetLike` instance viewing `S.DualSemilattice` as subsets of `X`. -/
instance instSetLike : SetLike S.DualSemilattice X where
  coe A := A.val
  coe_injective _ _ h := Subtype.ext h

/-- Meet-semilattice instance on `S.DualSemilattice` with binary meet given by intersection. -/
instance instSemilatticeInf : SemilatticeInf S.DualSemilattice :=
  Subtype.semilatticeInf fun A B hA hB ↦ by
    rw [mem_subbasicCompls_iff, Set.compl_inter]
    exact S.union_mem (mem_subbasicCompls_iff.mp hA) (mem_subbasicCompls_iff.mp hB)

/-- Top-element instance on `S.DualSemilattice` with `⊤` given by `Set.univ`. -/
instance instOrderTop : OrderTop S.DualSemilattice :=
  Subtype.orderTop ⟨∅, S.empty_mem, Set.compl_empty.symm⟩

@[ext] lemma ext {A B : S.DualSemilattice} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

@[simp] lemma coe_top : ((⊤ : S.DualSemilattice) : Set X) = Set.univ := rfl

@[simp] lemma coe_inf (A B : S.DualSemilattice) :
    ((A ⊓ B : S.DualSemilattice) : Set X) = (A : Set X) ∩ B := rfl

/-- Underlying set of an element in `S.DualSemilattice` belongs to `subbasicCompls S.subbase`. -/
theorem coe_mem (A : S.DualSemilattice) : (A : Set X) ∈ subbasicCompls S.subbase := A.property

/-- Order relation on `S.DualSemilattice` reduces to subset inclusion of underlying sets. -/
theorem mk_le_mk {A B : Set X} (hA : A ∈ subbasicCompls S.subbase)
    (hB : B ∈ subbasicCompls S.subbase) :
    (⟨A, hA⟩ : S.DualSemilattice) ≤ ⟨B, hB⟩ ↔ A ⊆ B := Iff.rfl

/-- Order relation on `S.DualSemilattice` as subset inclusion. -/
theorem coe_le_coe {A B : S.DualSemilattice} : A ≤ B ↔ (A : Set X) ⊆ B := Iff.rfl
end DualSemilattice
end SSpace

namespace SemilatticeSpectrum

variable {A : Type u} [SemilatticeInf A] [OrderTop A]

private def finsetGenPFilter (B : Set A) : PFilter A :=
  (IsPFilter.of_def (F := {x | ∃ s : Finset A, (∀ b ∈ s, b ∈ B) ∧ s.inf id ≤ x})
    ⟨⊤, ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
    (fun x ⟨s₁, hs₁, hx⟩ y ⟨s₂, hs₂, hy⟩ ↦ by
      classical
      exact ⟨x ⊓ y, ⟨s₁ ∪ s₂, fun b hb ↦ (Finset.mem_union.mp hb).elim (hs₁ b) (hs₂ b),
        le_inf ((Finset.inf_mono Finset.subset_union_left).trans hx)
          ((Finset.inf_mono Finset.subset_union_right).trans hy)⟩,
        inf_le_left, inf_le_right⟩)
    (fun hxy ⟨s, hs, hsx⟩ ↦ ⟨s, hs, hsx.trans hxy⟩)).toPFilter

private lemma mem_finsetGenPFilter_of_mem {B : Set A} {b : A} (hb : b ∈ B) :
    b ∈ finsetGenPFilter B := ⟨{b}, fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ hb, by simp⟩

private lemma finset_inf_mem {P : SemilatticeSpectrum A} {s : Finset A}
    (hs : ∀ b ∈ s, b ∈ P) : s.inf id ∈ P := by
  classical
  induction s using Finset.induction with
  | empty => simp [P.top_mem]
  | insert a t _ ih =>
    rw [Finset.inf_insert]
    exact P.inf_mem_iff.mpr ⟨hs a (Finset.mem_insert_self a t),
      ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)⟩

private def extendPFilterElem (P : PFilter A) (a : A) : PFilter A :=
  (IsPFilter.of_def (F := {x | ∃ p ∈ P, p ⊓ a ≤ x}) ⟨⊤, ⊤, P.top_mem, le_top⟩
    (fun x ⟨p, hp, hpx⟩ y ⟨q, hq, hqy⟩ ↦ ⟨x ⊓ y, ⟨p ⊓ q, P.inf_mem hp hq,
      le_inf ((inf_le_inf_right a inf_le_left).trans hpx)
        ((inf_le_inf_right a inf_le_right).trans hqy)⟩, inf_le_left, inf_le_right⟩)
    (fun hxy ⟨p, hp, hpx⟩ ↦ ⟨p, hp, hpx.trans hxy⟩)).toPFilter

private lemma exists_inf_extendPFilterElem_notMem {P : SemilatticeSpectrum A} {a b : A}
    (ha : a ∉ P) (hb : b ∉ P) : ∃ p ∈ P, ∃ q ∈ P, ∃ d ∉ P, p ⊓ a ≤ d ∧ q ⊓ b ≤ d := by
  have hlt : ∀ {c : A}, c ∉ P → P.toPFilter < extendPFilterElem P.toPFilter c := fun {c} hc ↦
    lt_of_le_of_ne (fun x hx ↦ ⟨x, hx, inf_le_left⟩) fun heq ↦
      hc (mem_toPFilter.mp (heq.symm ▸ show c ∈ extendPFilterElem P.toPFilter c from
        ⟨⊤, P.top_mem, inf_le_right⟩))
  have hlt₁ := hlt ha; have hlt₂ := hlt hb
  have hmeet : P.toPFilter < extendPFilterElem P.toPFilter a ⊓ extendPFilterElem P.toPFilter b :=
    lt_of_le_of_ne (le_inf hlt₁.le hlt₂.le) fun heq ↦
      (P.infIrred.2 heq.symm).elim (fun h ↦ hlt₁.ne h.symm) (fun h ↦ hlt₂.ne h.symm)
  obtain ⟨d, hd, hdP⟩ := Set.not_subset.mp fun
      (h : ((_ ⊓ _ : PFilter A) : Set A) ⊆ (P.toPFilter : Set A)) ↦ hmeet.not_ge h
  obtain ⟨⟨p, hp, hpa⟩, ⟨q, hq, hqb⟩⟩ := PFilter.mem_inf.mp hd
  exact ⟨p, hp, q, hq, d, hdP, hpa, hqb⟩

private lemma isCompact_compl_beta (a : A) : IsCompact (beta a)ᶜ := by
  refine isCompact_generateFrom (topologicalSpace_eq_generateFrom A) fun P hP hcov ↦ ?_
  have haF : a ∈ finsetGenPFilter {b | (beta b)ᶜ ∈ P} := by
    by_contra hnot
    obtain ⟨Q, hQ, hFQ, haQ⟩ := exists_infIrred_pfilter_notMem hnot
    obtain ⟨V, hVP, hQV⟩ := hcov (show mk Q hQ ∈ (beta a)ᶜ from haQ)
    obtain ⟨b, rfl⟩ := hP hVP
    exact hQV (hFQ (mem_finsetGenPFilter_of_mem (b := b) hVP))
  obtain ⟨s, hsB, hsa⟩ := haF
  classical
  refine ⟨(s : Set A).image (fun b ↦ (beta b)ᶜ), fun _ ⟨b, hb, hb'⟩ ↦ hb' ▸ hsB b hb,
    s.finite_toSet.image _, fun R hRa ↦ by_contra fun hnot ↦ hRa (R.mem_of_le hsa
      (finset_inf_mem fun b hb ↦ by_contra fun hbR ↦ hnot ⟨(beta b)ᶜ, ⟨b, hb, rfl⟩, hbR⟩))⟩

variable (A) in
/-- The canonical $S$-space structure on `Order.SemilatticeSpectrum A`. -/
def dualSSpace : SSpace (SemilatticeSpectrum A) where
  subbase := subbasicOpens A
  eq_generateFrom := rfl
  t0 := (t0Space_iff_exists_isOpen_xor_mem _).mpr fun P Q hPQ ↦ by
    have hne : (P : Set A) ≠ (Q : Set A) := fun h ↦ hPQ (SetLike.coe_injective h)
    by_cases hsub : (P : Set A) ⊆ Q
    · obtain ⟨a, haQ, haP⟩ := Set.not_subset.mp fun h ↦ hne (Set.Subset.antisymm hsub h)
      exact ⟨(beta a)ᶜ, TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩,
        Or.inl ⟨haP, not_not.mpr haQ⟩⟩
    · obtain ⟨a, haP, haQ⟩ := Set.not_subset.mp hsub
      exact ⟨(beta a)ᶜ, TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩,
        Or.inr ⟨haQ, not_not.mpr haP⟩⟩
  sUnion_subbase := Set.eq_univ_iff_forall.mpr fun P ↦
    let ⟨a, ha⟩ := P.exists_notMem; ⟨(beta a)ᶜ, ⟨a, rfl⟩, ha⟩
  isCompact_mem := fun _ ⟨a, ha⟩ ↦ ha ▸ isCompact_compl_beta a
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⊓ b, by simp⟩
  empty_mem := ⟨⊤, by simp⟩
  sep_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ P ⟨haP, hbP⟩
    obtain ⟨p, hp, q, hq, d, hdP, hpa, hqb⟩ := exists_inf_extendPFilterElem_notMem haP hbP
    refine ⟨(beta (p ⊓ q))ᶜ, ⟨p ⊓ q, rfl⟩, (beta d)ᶜ, ⟨d, rfl⟩,
      not_not.mpr (P.inf_mem_iff.mpr ⟨hp, hq⟩), hdP, fun Q hQd ↦ ?_⟩
    rw [Set.mem_union, Set.mem_inter_iff]
    by_cases hQpq : p ⊓ q ∈ Q
    · exact Or.inl ⟨fun haQ ↦ hQd (Q.mem_of_le ((inf_le_inf_right a inf_le_left).trans hpa)
        (Q.inf_mem_iff.mpr ⟨hQpq, haQ⟩)), fun hbQ ↦ hQd (Q.mem_of_le
        ((inf_le_inf_right b inf_le_right).trans hqb) (Q.inf_mem_iff.mpr ⟨hQpq, hbQ⟩))⟩
    · exact Or.inr hQpq
  compact_yFamily := fun _ ⟨𝒜, h𝒜sub, hY⟩ J hJ hYF hne ↦ by
    subst hY
    let F : PFilter A := finsetGenPFilter {b | beta b ∈ 𝒜}
    have hFY : ∀ Q : SemilatticeSpectrum A, F ≤ Q.toPFilter ↔ Q ∈ ⋂₀ 𝒜 := fun Q ↦
      ⟨fun hFQ B hB ↦ by
        obtain ⟨b, hb⟩ := mem_subbasicCompls_iff.mp (h𝒜sub hB)
        have hbB := compl_injective hb; rw [← hbB] at hB ⊢
        exact hFQ (mem_finsetGenPFilter_of_mem (b := b) hB),
      fun hQ _ ⟨_, hs, hsx⟩ ↦ Q.mem_of_le hsx (finset_inf_mem fun b hb ↦ hQ (beta b) (hs b hb))⟩
    let J_A : Set A := {a | beta a ∈ J}
    have hJA : IsFilterIdealFamily F J_A := ⟨let ⟨_, hS⟩ := hYF.1
      let ⟨a, ha⟩ := mem_subbasicCompls_iff.mp (hJ hS)
      ⟨a, by simpa [J_A, compl_injective ha] using hS⟩, fun a ha b hb ↦ by
      obtain ⟨H, hH, C, hC, hYH, haH, hbH⟩ := hYF.2 ha hb
      obtain ⟨h, hh⟩ := mem_subbasicCompls_iff.mp hH
      obtain ⟨c, hc⟩ := mem_subbasicCompls_iff.mp (hJ hC)
      have hHc := compl_injective hh; have hCc := compl_injective hc
      have hhF : h ∈ F := by_contra fun hnot ↦
        let ⟨Q, hQ, hFQ, hhQ⟩ := exists_infIrred_pfilter_notMem hnot
        hhQ (by rw [← hHc] at hYH; exact hYH ((hFY (mk Q hQ)).mp hFQ))
      exact ⟨h, hhF, c, by simpa [J_A, hCc] using hC,
        beta_subset_beta_iff.mp (by rw [beta_inf, hHc, hCc]; exact haH),
        beta_subset_beta_iff.mp (by rw [beta_inf, hHc, hCc]; exact hbH)⟩⟩
    obtain ⟨P, hP, hFP, hPdisj⟩ := exists_infIrred_pfilter_disjoint hJA
      (Set.disjoint_left.mpr fun a haF haJ ↦ let ⟨Q, hQY, hQa⟩ := hne (beta a) haJ
        hQa (((hFY Q).mpr hQY) haF))
    refine ⟨mk P hP, (hFY (mk P hP)).mp hFP, Set.mem_iInter₂.mpr fun S hS ↦ ?_⟩
    obtain ⟨a, ha⟩ := mem_subbasicCompls_iff.mp (hJ hS); have haS := compl_injective ha
    rw [← haS]; exact fun haP ↦ Set.disjoint_left.mp hPdisj haP (by simpa [J_A, haS] using hS)

variable (A) in
@[simp] lemma dualSSpace_subbase : (dualSSpace A).subbase = subbasicOpens A := by rfl

/-- Membership in `subbasicCompls (subbasicOpens A)` characterizes sets of the form `beta a`. -/
theorem mem_subbasicCompls_subbasicOpens_iff {B : Set (SemilatticeSpectrum A)} :
    B ∈ subbasicCompls (subbasicOpens A) ↔ ∃ a : A, beta a = B := by
  rw [mem_subbasicCompls_iff, mem_subbasicOpens_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, compl_injective ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha ▸ rfl⟩⟩

/-- Every `beta a` belongs to `subbasicCompls (subbasicOpens A)`. -/
theorem beta_mem_subbasicCompls (a : A) : beta a ∈ subbasicCompls (subbasicOpens A) :=
  mem_subbasicCompls_subbasicOpens_iff.mpr ⟨a, rfl⟩

variable (A)
/-- Canonical order isomorphism `A ≃o (dualSSpace A).DualSemilattice` sending `a` to `beta a`. -/
noncomputable def betaOrderIso : A ≃o (dualSSpace A).DualSemilattice where
  toFun a := ⟨beta a, by rw [dualSSpace_subbase]; exact beta_mem_subbasicCompls a⟩
  invFun U := Classical.choose (mem_subbasicCompls_subbasicOpens_iff.mp
    (dualSSpace_subbase A ▸ U.property))
  left_inv a := beta_injective <| Classical.choose_spec
    (mem_subbasicCompls_subbasicOpens_iff.mp (dualSSpace_subbase A ▸ beta_mem_subbasicCompls a))
  right_inv U := Subtype.ext (Classical.choose_spec
    (mem_subbasicCompls_subbasicOpens_iff.mp (dualSSpace_subbase A ▸ U.property)))
  map_rel_iff' := beta_subset_beta_iff

@[simp] lemma coe_betaOrderIso_apply (a : A) :
    ((betaOrderIso A a : (dualSSpace A).DualSemilattice) : Set (SemilatticeSpectrum A)) =
      beta a := by rfl

@[simp] lemma beta_betaOrderIso_symm (U : (dualSSpace A).DualSemilattice) :
    beta ((betaOrderIso A).symm U) = (U : Set (SemilatticeSpectrum A)) :=
  Classical.choose_spec (mem_subbasicCompls_subbasicOpens_iff.mp
      (dualSSpace_subbase A ▸ U.property))

/-- Forward `InfTopHom A (dualSSpace A).DualSemilattice` induced by `betaOrderIso A`. -/
noncomputable def betaInfTopHom : InfTopHom A (dualSSpace A).DualSemilattice :=
  (betaOrderIso A).toInfTopHom

/-- Inverse `InfTopHom (dualSSpace A).DualSemilattice A` induced by `(betaOrderIso A).symm`. -/
noncomputable def betaInfTopSymmHom : InfTopHom (dualSSpace A).DualSemilattice A :=
  (betaOrderIso A).symm.toInfTopHom

@[simp] lemma coe_betaInfTopHom_apply (a : A) :
    ((betaInfTopHom A a : (dualSSpace A).DualSemilattice) : Set (SemilatticeSpectrum A)) =
      beta a := by rfl

@[simp] lemma beta_betaInfTopSymmHom_apply (U : (dualSSpace A).DualSemilattice) :
    beta (betaInfTopSymmHom A U) = (U : Set (SemilatticeSpectrum A)) := beta_betaOrderIso_symm A U

@[simp] lemma betaInfTopSymmHom_betaInfTopHom (a : A) :
    betaInfTopSymmHom A (betaInfTopHom A a) = a := (betaOrderIso A).symm_apply_apply a

@[simp] lemma betaInfTopHom_betaInfTopSymmHom (U : (dualSSpace A).DualSemilattice) :
    betaInfTopHom A (betaInfTopSymmHom A U) = U := (betaOrderIso A).apply_symm_apply U

/-- Composition `betaInfTopSymmHom ∘ betaInfTopHom` equals `InfTopHom.id A`. -/
theorem betaInfTopSymmHom_comp_betaInfTopHom :
    (betaInfTopSymmHom A).comp (betaInfTopHom A) = InfTopHom.id A :=
  InfTopHom.ext (betaInfTopSymmHom_betaInfTopHom A)

/-- Composition `betaInfTopHom ∘ betaInfTopSymmHom` equals `InfTopHom.id`. -/
theorem betaInfTopHom_comp_betaInfTopSymmHom :
    (betaInfTopHom A).comp (betaInfTopSymmHom A) =
      InfTopHom.id (dualSSpace A).DualSemilattice :=
  InfTopHom.ext (betaInfTopHom_betaInfTopSymmHom A)

end SemilatticeSpectrum

namespace SSpace
variable {X : Type u} [t : TopologicalSpace X] (S : SSpace X)

private def evalPFilter (x : X) : PFilter S.DualSemilattice :=
  (IsPFilter.of_def (F := {A : S.DualSemilattice | x ∈ A})
    ⟨⊤, Set.mem_univ x⟩ (fun A hxA B hxB ↦ ⟨A ⊓ B, ⟨hxA, hxB⟩, inf_le_left, inf_le_right⟩)
    (fun hAB hxA ↦ hAB hxA)).toPFilter

/-- Evaluation point filter `H_X(x) = {A ∈ S.DualSemilattice | x ∈ A}`. -/
def evalPoint (x : X) : SemilatticeSpectrum S.DualSemilattice :=
  SemilatticeSpectrum.mk (S.evalPFilter x)
    ⟨fun hmax ↦ let ⟨U, hU, hxU⟩ : x ∈ ⋃₀ S.subbase := S.sUnion_subbase ▸ trivial
      ((hmax le_top) (PFilter.mem_top
        (⟨Uᶜ, compl_mem_subbasicCompls_iff.mpr hU⟩ : S.DualSemilattice))) hxU,
    fun F₁ F₂ hinf ↦ by
      by_contra hnot; push Not at hnot
      have hlt₁ : S.evalPFilter x < F₁ := lt_of_le_of_ne (hinf ▸ inf_le_left) hnot.1.symm
      have hlt₂ : S.evalPFilter x < F₂ := lt_of_le_of_ne (hinf ▸ inf_le_right) hnot.2.symm
      obtain ⟨A, haF₁, hxA⟩ := Set.not_subset.mp fun
          (h : (F₁ : Set S.DualSemilattice) ⊆ S.evalPFilter x) ↦ hlt₁.not_ge h
      obtain ⟨B, hbF₂, hxB⟩ := Set.not_subset.mp fun
          (h : (F₂ : Set S.DualSemilattice) ⊆ S.evalPFilter x) ↦ hlt₂.not_ge h
      obtain ⟨W, hW, D, hD, hxW, hxD, hsub⟩ :=
        S.sep_inter (mem_subbasicCompls_iff.mp A.property)
            (mem_subbasicCompls_iff.mp B.property) ⟨hxA, hxB⟩
      let Wc : S.DualSemilattice := ⟨Wᶜ, compl_mem_subbasicCompls_iff.mpr hW⟩
      let Dc : S.DualSemilattice := ⟨Dᶜ, compl_mem_subbasicCompls_iff.mpr hD⟩
      have hle₁ : A ⊓ Wc ≤ Dc := fun z ⟨hzA, hzW⟩ hzD ↦ (hsub hzD).elim (fun h ↦ h.1 hzA) hzW
      have hle₂ : B ⊓ Wc ≤ Dc := fun z ⟨hzB, hzW⟩ hzD ↦ (hsub hzD).elim (fun h ↦ h.2 hzB) hzW
      exact (show Dc ∈ S.evalPFilter x from hinf ▸ PFilter.mem_inf.mpr
        ⟨F₁.mem_of_le hle₁ (F₁.inf_mem haF₁ (hlt₁.le (show x ∉ W from hxW))),
         F₂.mem_of_le hle₂ (F₂.inf_mem hbF₂ (hlt₂.le (show x ∉ W from hxW)))⟩) hxD⟩

@[simp] lemma mem_evalPoint_iff {x : X} {A : S.DualSemilattice} :
    A ∈ S.evalPoint x ↔ x ∈ A := by change A ∈ S.evalPFilter x ↔ x ∈ A; rfl

/-- The evaluation map `S.evalPoint : X → SemilatticeSpectrum S.DualSemilattice` is injective. -/
theorem evalPoint_injective : Function.Injective S.evalPoint := fun x y hxy ↦ by
  let _ := S.t0; refine T0Space.t0 (inseparable_iff_forall_isOpen.mpr fun U hU ↦ ?_)
  rw [S.eq_generateFrom] at hU
  induction hU with
  | basic V hV =>
    have hmem : (⟨Vᶜ, compl_mem_subbasicCompls_iff.mpr hV⟩ : S.DualSemilattice) ∈ S.evalPoint x ↔
        (⟨Vᶜ, compl_mem_subbasicCompls_iff.mpr hV⟩ : S.DualSemilattice) ∈ S.evalPoint y := by
      rw [hxy]
    simpa [mem_evalPoint_iff] using not_congr hmem
  | univ => simp
  | inter _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | sUnion _ _ ih =>
    simp only [Set.mem_sUnion]; exact exists_congr fun V ↦ and_congr_right fun hV ↦ ih V hV

/-- The evaluation map `S.evalPoint : X → SemilatticeSpectrum S.DualSemilattice` is surjective. -/
theorem evalPoint_surjective : Function.Surjective S.evalPoint := by
  intro P
  let 𝒜 : Set (Set X) := {s | ∃ A ∈ P, (A : Set X) = s}
  let J : Set (Set X) := {s | ∃ B ∉ P, (B : Set X) = s}
  have hYF : IsYFamily S.subbase (⋂₀ 𝒜) J := ⟨let ⟨B, hB⟩ := P.exists_notMem
    ⟨(B : Set X), B, hB, rfl⟩, fun _ ⟨A, hA, hAs⟩ _ ⟨B, hB, hBs⟩ ↦ by
    subst hAs hBs
    obtain ⟨H₁, hH₁P, H₂, hH₂P, C, hCP, hH₁le, hH₂le⟩ :=
      SemilatticeSpectrum.exists_inf_extendPFilterElem_notMem hA hB
    exact ⟨((H₁ ⊓ H₂ : S.DualSemilattice) : Set X), (H₁ ⊓ H₂).property, (C : Set X), ⟨C, hCP, rfl⟩,
      Set.sInter_subset_of_mem ⟨H₁ ⊓ H₂, P.inf_mem_iff.mpr ⟨hH₁P, hH₂P⟩, rfl⟩,
      fun _ ⟨hxA, hxH⟩ ↦ hH₁le ⟨hxH.1, hxA⟩, fun _ ⟨hxB, hxH⟩ ↦ hH₂le ⟨hxH.2, hxB⟩⟩⟩
  have hne : ∀ s ∈ J, (⋂₀ 𝒜 ∩ sᶜ).Nonempty := fun _ ⟨B, hB, hBs⟩ ↦ by_contra fun hEmp ↦ by
    subst hBs; rw [Set.not_nonempty_iff_eq_empty] at hEmp
    let U : {A : S.DualSemilattice // A ∈ P} → Set X := fun A ↦ (A.val : Set X)ᶜ
    have hcov : (B : Set X)ᶜ ⊆ ⋃ A, U A := fun x hxB ↦ by_contra fun hnot ↦ by
      simp only [Set.mem_iUnion, not_exists, U] at hnot
      exact Set.eq_empty_iff_forall_notMem.mp hEmp x
        ⟨Set.mem_sInter.mpr fun _ ⟨A, hAP, hAeq⟩ ↦ by_contra fun hn ↦ hnot ⟨A, hAP⟩ (hAeq ▸ hn),
          hxB⟩
    obtain ⟨t, ht⟩ :=
        (S.isCompact_mem (mem_subbasicCompls_iff.mp B.property)).elim_finite_subcover U
      (fun A ↦ S.isOpen_of_mem_subbase (mem_subbasicCompls_iff.mp A.val.property)) hcov
    have hH₀P : (t.inf fun A ↦ A.val) ∈ P := by
      classical
      clear hcov ht hEmp
      induction t using Finset.induction with
      | empty => simp [P.top_mem]
      | insert a s _ ih => rw [Finset.inf_insert]; exact P.inf_mem_iff.mpr ⟨a.property, ih⟩
    exact hB (P.mem_of_le (fun x hxH₀ ↦ by_contra fun hxB ↦ by
      obtain ⟨A, hAt, hxA⟩ := Set.mem_iUnion₂.mp (ht hxB)
      exact hxA ((Finset.inf_le hAt : (t.inf fun A ↦ A.val) ≤ A.val) hxH₀)) hH₀P)
  obtain ⟨x, hxY, hxJ⟩ := S.compact_yFamily (Y := ⋂₀ 𝒜) (J := J)
    ⟨𝒜, fun _ ⟨A, _, hA⟩ ↦ hA ▸ A.property, rfl⟩ (fun _ ⟨B, _, hB⟩ ↦ hB ▸ B.property) hYF hne
  exact ⟨x, SemilatticeSpectrum.ext fun A ↦ ⟨fun hxA ↦ by_contra fun hAP ↦
    (Set.mem_iInter₂.mp hxJ (A : Set X) ⟨A, hAP, rfl⟩) (S.mem_evalPoint_iff.mp hxA),
    fun hAP ↦ S.mem_evalPoint_iff.mpr (Set.mem_sInter.mp hxY (A : Set X) ⟨A, hAP, rfl⟩)⟩⟩

/-- Bijectivity of `S.evalPoint`. -/
theorem evalPoint_bijective : Function.Bijective S.evalPoint :=
  ⟨S.evalPoint_injective, S.evalPoint_surjective⟩

/-- Evaluation homeomorphism `X ≃ₜ SemilatticeSpectrum S.DualSemilattice`. -/
noncomputable def evalHomeomorph : X ≃ₜ SemilatticeSpectrum S.DualSemilattice :=
  let e := Equiv.ofBijective S.evalPoint S.evalPoint_bijective
  { toEquiv := e
    continuous_toFun := continuous_generateFrom_iff.mpr fun _ ⟨A, hA⟩ ↦ by
      rw [← hA]; convert S.isOpen_of_mem_subbase (mem_subbasicCompls_iff.mp A.property) using 1
      ext x; exact not_congr S.mem_evalPoint_iff
    continuous_invFun := continuous_def.mpr fun U hU ↦ by
      rw [S.eq_generateFrom] at hU
      induction hU with
      | basic V hV =>
        let A : S.DualSemilattice := ⟨Vᶜ, compl_mem_subbasicCompls_iff.mpr hV⟩
        convert TopologicalSpace.isOpen_generateFrom_of_mem
          (g := SemilatticeSpectrum.subbasicOpens _) ⟨A, rfl⟩ using 1
        ext P
        have h1 : A ∈ P ↔ e.symm P ∈ Vᶜ := by
          conv_lhs => rw [(e.apply_symm_apply P).symm]
          exact S.mem_evalPoint_iff
        simpa [SemilatticeSpectrum.mem_beta] using (not_congr h1).symm
      | univ => exact isOpen_univ
      | inter _ _ _ _ ih₁ ih₂ => exact Set.preimage_inter ▸ ih₁.inter ih₂
      | sUnion _ _ ih => rw [Set.preimage_sUnion]; exact isOpen_biUnion fun V hV ↦ ih V hV }

@[simp] lemma evalHomeomorph_apply (x : X) : S.evalHomeomorph x = S.evalPoint x := by rfl

/-- Membership of `S.evalHomeomorph x` in `beta A` characterizes `x ∈ A`. -/
theorem evalHomeomorph_apply_mem_beta (x : X) (A : S.DualSemilattice) :
    S.evalHomeomorph x ∈ SemilatticeSpectrum.beta A ↔ x ∈ A := by
  rw [SemilatticeSpectrum.mem_beta, evalHomeomorph_apply, mem_evalPoint_iff]

/-- Membership characterization for `S.evalHomeomorph.symm`. -/
theorem mem_iff_evalHomeomorph_symm_mem (P : SemilatticeSpectrum S.DualSemilattice)
    (A : S.DualSemilattice) : A ∈ P ↔ S.evalHomeomorph.symm P ∈ A := by
  rw [← S.evalHomeomorph_apply_mem_beta (S.evalHomeomorph.symm P) A]; simp

private lemma evalHomeomorph_image_compl (A : S.DualSemilattice) :
    S.evalHomeomorph '' (A : Set X)ᶜ = (SemilatticeSpectrum.beta A)ᶜ := by
  ext P
  refine ⟨fun ⟨x, hx, hxP⟩ hPA ↦ hx ((S.evalHomeomorph_apply_mem_beta x A).mp (hxP ▸ hPA)),
    fun hPA ↦ ⟨S.evalHomeomorph.symm P, fun hx ↦
      hPA ((S.mem_iff_evalHomeomorph_symm_mem P A).mpr hx), S.evalHomeomorph.apply_symm_apply P⟩⟩

/-- The evaluation homeomorphism carries `S.subbase` onto `SemilatticeSpectrum.subbasicOpens`. -/
theorem image_evalHomeomorph_subbase :
    (fun V ↦ S.evalHomeomorph '' V) '' S.subbase =
      SemilatticeSpectrum.subbasicOpens S.DualSemilattice := by
  ext U
  refine ⟨fun ⟨V, hV, hVU⟩ ↦ ⟨⟨Vᶜ, compl_mem_subbasicCompls_iff.mpr hV⟩, ?_⟩,
    fun ⟨A, hA⟩ ↦ ⟨(A : Set X)ᶜ, mem_subbasicCompls_iff.mp A.property, ?_⟩⟩
  · rw [← hVU]
    simpa using (S.evalHomeomorph_image_compl ⟨Vᶜ, compl_mem_subbasicCompls_iff.mpr hV⟩).symm
  · rw [← hA]; exact S.evalHomeomorph_image_compl A

private lemma preimage_mem_subbasicCompls_iff {X₁ : Type u} {X₂ : Type v} {h : X₁ → X₂}
    (hh : Function.Bijective h) {K₁ : Set (Set X₁)} {K₂ : Set (Set X₂)}
    (hK : K₂ = (fun V ↦ h '' V) '' K₁) {B : Set X₂} :
    h ⁻¹' B ∈ subbasicCompls K₁ ↔ B ∈ subbasicCompls K₂ := by
  rw [mem_subbasicCompls_iff, mem_subbasicCompls_iff, hK]
  refine ⟨fun hV ↦ ⟨h ⁻¹' Bᶜ, hV, Set.image_preimage_eq _ hh.surjective⟩, fun ⟨V, hV, hVB⟩ ↦ ?_⟩
  rw [← Set.preimage_compl, ← hVB, Set.preimage_image_eq _ hh.injective]; exact hV

/-- Transport an `Order.SSpace` structure along any subbase-preserving bijection. -/
noncomputable def ofBijective {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [t₂ : TopologicalSpace X₂] (S₁ : SSpace X₁) (h : X₁ → X₂) (hh : Function.Bijective h)
    (K₂ : Set (Set X₂)) (ht₂ : t₂ = TopologicalSpace.generateFrom K₂)
    (hK : K₂ = (fun V ↦ h '' V) '' S₁.subbase) : SSpace X₂ :=
  let eqv := Equiv.ofBijective h hh
  let e : X₁ ≃ₜ X₂ :=
    { toEquiv := eqv
      continuous_toFun := by
        rw [ht₂, continuous_generateFrom_iff]; rintro _ hU; obtain ⟨V, hV, rfl⟩ := hK ▸ hU
        simpa [eqv, Set.preimage_image_eq V hh.injective] using S₁.isOpen_of_mem_subbase hV
      continuous_invFun := continuous_def.mpr fun V hV ↦ by
        rw [S₁.eq_generateFrom] at hV
        induction hV with
        | basic W hW =>
          have hmem : h '' W ∈ K₂ := hK ▸ ⟨W, hW, rfl⟩
          rw [ht₂]; convert TopologicalSpace.isOpen_generateFrom_of_mem hmem using 1
          ext y; refine ⟨fun hy ↦ ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
          have hyeq : eqv.symm y = x := eqv.symm_apply_eq.mpr hxy.symm; simpa [hyeq] using hx
        | univ => exact isOpen_univ
        | inter _ _ _ _ ih₁ ih₂ => exact Set.preimage_inter ▸ ih₁.inter ih₂
        | sUnion _ _ ih => rw [Set.preimage_sUnion]; exact isOpen_biUnion fun W hW ↦ ih W hW }
  { subbase := K₂, eq_generateFrom := ht₂, t0 := let _ := S₁.t0; e.symm.isEmbedding.t0Space
    sUnion_subbase := by
      ext y; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      obtain ⟨x, rfl⟩ := hh.surjective y
      obtain ⟨V, hV, hxV⟩ : x ∈ ⋃₀ S₁.subbase := S₁.sUnion_subbase ▸ trivial
      exact ⟨h '' V, hK ▸ ⟨V, hV, rfl⟩, x, hxV, rfl⟩
    isCompact_mem := fun _ hU ↦
      let ⟨_, hV, hVU⟩ := hK ▸ hU; hVU ▸ (S₁.isCompact_mem hV).image e.continuous
    union_mem := fun _ _ hU hV ↦ by
      obtain ⟨U₁, hU₁, rfl⟩ := hK ▸ hU; obtain ⟨V₁, hV₁, rfl⟩ := hK ▸ hV
      exact hK ▸ ⟨U₁ ∪ V₁, S₁.union_mem hU₁ hV₁, Set.image_union h U₁ V₁⟩
    empty_mem := hK ▸ ⟨∅, S₁.empty_mem, Set.image_empty h⟩
    sep_inter := fun _ hU _ hV _ hy ↦ by
      obtain ⟨U₁, hU₁, rfl⟩ := hK ▸ hU; obtain ⟨V₁, hV₁, rfl⟩ := hK ▸ hV
      obtain ⟨x, hxU, rfl⟩ := hy.1
      have hxV : x ∈ V₁ := let ⟨x', hx', hxx'⟩ := hy.2; (hh.injective hxx') ▸ hx'
      obtain ⟨W₁, hW₁, D₁, hD₁, hxW₁, hxD₁, hsub⟩ := S₁.sep_inter hU₁ hV₁ ⟨hxU, hxV⟩
      refine ⟨h '' W₁, hK ▸ ⟨W₁, hW₁, rfl⟩, h '' D₁, hK ▸ ⟨D₁, hD₁, rfl⟩,
        fun ⟨z, hzW, hzx⟩ ↦ hxW₁ ((hh.injective hzx) ▸ hzW), ⟨x, hxD₁, rfl⟩,
        fun _ ⟨z, hzD, hz⟩ ↦ hz ▸ (hsub hzD).elim
          (fun h12 ↦ Or.inl ⟨⟨z, h12.1, rfl⟩, ⟨z, h12.2, rfl⟩⟩) (fun hW ↦ Or.inr ⟨z, hW, rfl⟩)⟩
    compact_yFamily := fun _ ⟨𝒜, h𝒜sub, hY⟩ J hJ hYF hne ↦ by
      subst hY; let 𝒜₁ := Set.preimage h '' 𝒜; let J₁ := Set.preimage h '' J
      have hYpre : h ⁻¹' ⋂₀ 𝒜 = ⋂₀ 𝒜₁ := by ext x; simp [𝒜₁]
      have hYF₁ : IsYFamily S₁.subbase (⋂₀ 𝒜₁) J₁ := by
        refine ⟨let ⟨B, hB⟩ := hYF.1; ⟨h ⁻¹' B, B, hB, rfl⟩, ?_⟩
        rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
        obtain ⟨H, hH, C, hC, hYH, haH, hbH⟩ := hYF.2 hA hB
        exact ⟨h ⁻¹' H, (preimage_mem_subbasicCompls_iff hh hK).mpr hH, h ⁻¹' C, ⟨C, hC, rfl⟩,
          hYpre ▸ Set.preimage_mono hYH, fun _ hx ↦ haH hx, fun _ hx ↦ hbH hx⟩
      obtain ⟨x, hxY, hxJ⟩ := S₁.compact_yFamily
        ⟨𝒜₁, by rintro _ ⟨B, hB, rfl⟩; exact (preimage_mem_subbasicCompls_iff hh hK).mpr (h𝒜sub hB),
          rfl⟩ (by rintro _ ⟨B, hB, rfl⟩; exact (preimage_mem_subbasicCompls_iff hh hK).mpr (hJ hB))
        hYF₁ (by rintro _ ⟨B, hB, rfl⟩; obtain ⟨y, hyY, hyB⟩ := hne B hB
                 obtain ⟨x, rfl⟩ := hh.surjective y; exact ⟨x, hYpre ▸ hyY, hyB⟩)
      exact ⟨h x, by simpa [← hYpre] using hxY, Set.mem_iInter₂.mpr fun B hB ↦
        Set.mem_iInter₂.mp hxJ (h ⁻¹' B) ⟨B, hB, rfl⟩⟩ }

@[simp] lemma ofBijective_subbase {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [t₂ : TopologicalSpace X₂] (S₁ : SSpace X₁) (h : X₁ → X₂) (hh : Function.Bijective h)
    (K₂ : Set (Set X₂)) (ht₂ : t₂ = TopologicalSpace.generateFrom K₂)
    (hK : K₂ = (fun V ↦ h '' V) '' S₁.subbase) :
    (ofBijective S₁ h hh K₂ ht₂ hK).subbase = K₂ := by rfl

end SSpace

/-- The spectrum `Order.SemilatticeSpectrum Bool` is nonempty. -/
theorem nonempty_semilatticeSpectrum_bool : Nonempty (SemilatticeSpectrum Bool) := by
  refine ⟨SemilatticeSpectrum.mk (PFilter.principal true) ⟨fun hmax ↦ ?_, fun F₁ F₂ hinf ↦ ?_⟩⟩
  · have hmem : false ∈ PFilter.principal (true : Bool) := (hmax le_top) (PFilter.mem_top false)
    exact Bool.false_ne_true (Bool.eq_true_of_true_le (PFilter.mem_principal.mp hmem))
  · have ht₁ : true ∈ F₁ := F₁.top_mem; have ht₂ : true ∈ F₂ := F₂.top_mem
    by_cases h₁ : false ∈ F₁ <;> by_cases h₂ : false ∈ F₂
    · exact False.elim (Bool.false_ne_true (Bool.eq_true_of_true_le
        (PFilter.mem_principal.mp (hinf ▸ PFilter.mem_inf.mpr ⟨h₁, h₂⟩))))
    · right; ext b; cases b <;> simp [h₂, ht₂]
    · left; ext b; cases b <;> simp [h₁, ht₁]
    · left; ext b; cases b <;> simp [h₁, ht₁]

end Order
